---
# The review workflow of this repository (dispatch://OSSV-1268/spec, R1 and R2). It reviews each head of an outside pull
# request, answers each comment of the author, and drafts each reply to an outside issue. Compile it with gh-aw v1.4.8:
# `gh aw compile --strict review` writes review.lock.yml and .github/aw/actions-lock.json.
name: review
run-name: >-
  ${{ github.event_name == 'workflow_run' && format('Review of run {0}', github.event.workflow_run.id)
  || github.event_name == 'workflow_dispatch' && format('Pull request {0}', inputs.number)
  || github.event_name == 'issues' && format('Issue {0}', github.event.issue.number)
  || format('Comment on item {0}', github.event.issue.number) }}
on:
  workflow_run:
    workflows: [CI]
    types: [completed]
    # In GitHub's branch filters `?` matches zero or one of the character before
    # it, so `a?**` matches every branch name, as `**` does. It takes the place
    # of `['**']` with the directive `# gh-aw: ignore[workflow-run-scope]`, which
    # gh-aw v1.4.8 does not apply to a finding of the frontmatter
    # (pkg/workflow/lint/suppressions.go), so `['**']` does not compile under
    # --strict. Decision: dispatch://OSSV-1268/comment/a6fe6e24-0a99-4658-b5de-c6604ba4ffa5
    branches: ['a?**']
  issues:
    types: [opened]
  issue_comment:
    types: [created]
  workflow_dispatch:
    inputs:
      number:
        description: The number of the pull request or issue
        required: true
        type: string
  roles: all
  permissions:
    pull-requests: read
    issues: read
  steps:
    - name: Resolve the item
      id: resolve
      env:
        GH_TOKEN: ${{ github.token }}
        RUN_EVENT: ${{ github.event.workflow_run.event }}
        RUN_HEAD_SHA: ${{ github.event.workflow_run.head_sha }}
        RUN_HEAD_REPOSITORY: ${{ github.event.workflow_run.head_repository.full_name }}
        RUN_HEAD_BRANCH: ${{ github.event.workflow_run.head_branch }}
        DISPATCH_NUMBER: ${{ inputs.number }}
        ISSUE_NUMBER: ${{ github.event.issue.number }}
        COMMENT_AUTHOR: ${{ github.event.comment.user.login }}
      run: |
        # The item of this run and the task on it, read from the GitHub API with the run's own token. The run acts
        # only on main, and only for an open item whose author is no GitHub App and has no write access to this
        # repository, whoever started the run (dispatch://OSSV-1268/spec, R1). The values of the event come in through
        # env alone. A read that fails ends the step, so the run fails and posts nothing.
        set -euo pipefail
        stop() {
          echo "The run acts on nothing: $1."
          printf '%s\n' act=false task= kind= number= head= >> "$GITHUB_OUTPUT"
          exit 0
        }
        if [ "$GITHUB_REF" != refs/heads/main ]; then
          stop "it runs on $GITHUB_REF, not on refs/heads/main"
        fi
        repo=$GITHUB_REPOSITORY
        head=
        posted=false
        case $GITHUB_EVENT_NAME in
          workflow_run)
            if [ "$RUN_EVENT" != pull_request ]; then
              stop "the run of CI is of the event $RUN_EVENT, not of pull_request"
            fi
            # The run of a fork's head lists no pull request, so the item is the one open pull request into main
            # whose head commit, head repository and head branch are those of the run.
            pulls=$(gh api --paginate "repos/$repo/pulls?state=open&per_page=100" --jq '.[]')
            found=$(jq -cs --arg sha "$RUN_HEAD_SHA" --arg repository "$RUN_HEAD_REPOSITORY" \
              --arg branch "$RUN_HEAD_BRANCH" 'map(select(.base.ref == "main" and .head.sha == $sha
                and .head.repo.full_name == $repository and .head.ref == $branch))' <<< "$pulls")
            count=$(jq length <<< "$found")
            if [ "$count" != 1 ]; then
              stop "$count open pull requests into main have the head of the run"
            fi
            item=$(jq -r '.[0] | [.number, .state, .user.login, .user.type, "pull"] | @tsv' <<< "$found")
            task=review
            head=$RUN_HEAD_SHA
            ;;
          workflow_dispatch | issues | issue_comment)
            number=$ISSUE_NUMBER
            if [ "$GITHUB_EVENT_NAME" = workflow_dispatch ]; then
              number=$DISPATCH_NUMBER
            fi
            # The number goes into each endpoint, so it must be a whole number.
            if ! [[ $number =~ ^[1-9][0-9]*$ ]]; then
              echo "::error::The number of the item is not a positive whole number."
              exit 1
            fi
            item=$(gh api "repos/$repo/issues/$number" --jq \
              '[.number, .state, .user.login, .user.type, if has("pull_request") then "pull" else "issue" end] | @tsv')
            ;;
          *)
            stop "it runs on the event $GITHUB_EVENT_NAME"
            ;;
        esac
        IFS=$'\t' read -r number state author type kind <<< "$item"
        if [ "$state" != open ]; then
          stop "$kind $number is $state"
        fi
        if [ "$type" = Bot ]; then
          stop "the author of $kind $number, $author, is a GitHub App"
        fi
        if [ "$GITHUB_EVENT_NAME" = issue_comment ] && [ "$COMMENT_AUTHOR" != "$author" ]; then
          stop "the comment is not by $author, the author of $kind $number"
        fi
        # GitHub gives the permission write for the role maintain.
        permission=$(gh api "repos/$repo/collaborators/$author/permission" --jq .permission)
        case $permission in
          admin | maintain | write)
            stop "the author of $kind $number, $author, has the permission $permission"
            ;;
        esac
        if [ "$kind" = issue ] && [ "$GITHUB_EVENT_NAME" != issues ]; then
          # The first reply to an issue has posted once issue-reply.yml posted it: a comment of github-actions[bot]
          # that holds neither marker that gh-aw puts on each comment of this workflow, or a successful run of
          # issue-reply.yml titled `reply #<number>`, which only a maintainer or the OSSV controller starts, whatever
          # the reply holds (dispatch://OSSV-1268/comment/14eaff16-cae9-4b37-8ac8-01c5d2c1b1c8).
          plain=$(gh api --paginate "repos/$repo/issues/$number/comments?per_page=100" --jq '.[]
            | select(.user.login == "github-actions[bot]")
            | select((.body // "")
              | (contains("<!-- gh-aw-agentic-workflow:") or contains("<!-- gh-aw-execution:")) | not)
            | .id')
          if [ -n "$plain" ]; then
            posted=true
          else
            runs="repos/$repo/actions/workflows/issue-reply.yml/runs?status=success&per_page=100"
            titles=$(gh api --paginate "$runs" --jq '.workflow_runs[].display_title')
            if grep -Fqx -- "reply #$number" <<< "$titles"; then
              posted=true
            fi
          fi
        fi
        case $GITHUB_EVENT_NAME in
          workflow_dispatch)
            task=review
            if [ "$kind" = issue ]; then
              task=draft
              if [ "$posted" = true ]; then
                task=answer
              fi
            fi
            ;;
          issues)
            task=draft
            ;;
          issue_comment)
            if [ "$kind" = issue ] && [ "$posted" != true ]; then
              stop "the first reply to issue $number has not posted"
            fi
            task=answer
            ;;
        esac
        # The head of a pull request is the head that the API gives now, but on workflow_run, the head of the run.
        if [ "$kind" = pull ] && [ -z "$head" ]; then
          head=$(gh api "repos/$repo/pulls/$number" --jq .head.sha)
        fi
        printf '%s\n' act=true "task=$task" "kind=$kind" "number=$number" "head=$head" >> "$GITHUB_OUTPUT"
if: needs.pre_activation.outputs.act == 'true'
concurrency:
  group: review-${{ github.event.workflow_run.head_sha || github.event.issue.number || inputs.number }}
  cancel-in-progress: false
  queue: max
user-rate-limit:
  max-runs-per-window: 10
  window: 180
  events: [issues, issue_comment]
permissions:
  contents: read
  pull-requests: read
  issues: read
  actions: read
  checks: read
  id-token: write
engine:
  id: claude
  # The four ids hold the one marked stand-in FROM-OSSV-1271 until dispatch://OSSV-1271 gives the ids of this file's
  # Anthropic federation rule; check k1 refuses the stand-in. Decision:
  # dispatch://OSSV-1268/comment/14d7b72b-9a62-49be-b4bc-b00bdd0d7b07
  auth:
    type: github-oidc
    provider: anthropic
    federation-rule-id: FROM-OSSV-1271
    organization-id: FROM-OSSV-1271
    service-account-id: FROM-OSSV-1271
    workspace-id: FROM-OSSV-1271
checkout:
  pull-request: false
steps:
  # The source the model describes, for the kernel and QEMU code that comments and issues cite: stable Linux v6.18.46
  # (README.md, SCOPE.md) and QEMU 10.0.11, the version of SCOPE.md's QEMU measurements.
  - name: Gather the Linux and QEMU source
    env:
      LINUX_URL: https://github.com/gregkh/linux
      LINUX_COMMIT: 1f99e9ab748fc5c32120de9c4eca31abfe54a4d5
      QEMU_URL: https://github.com/qemu/qemu
      QEMU_COMMIT: e3ad0582fdcec5c194835b0b4e8342cdc197b5cb
    run: |
      set -euo pipefail
      out=.review
      fetch() {
        local dir=$1 url=$2 commit=$3; shift 3
        git init -q "$dir"
        git -C "$dir" fetch -q --depth 1 --filter=blob:none "$url" "$commit"
        git -C "$dir" sparse-checkout set --no-cone "$@"
        git -C "$dir" -c advice.detachedHead=false checkout -q FETCH_HEAD
        rm -rf "$dir/.git"
        find "$dir" \( -iname 'CLAUDE*.md' -o -iname 'AGENTS*.md' -o -iname .claude \) -prune -exec rm -rf {} +
      }
      fetch "$out/linux" "$LINUX_URL" "$LINUX_COMMIT" /mm/ /kernel/ /ipc/ /lib/ /arch/riscv/ /include/ /fs/ /net/ \
        /security/ /init/ /block/ /io_uring/ /drivers/char/ /drivers/tty/
      fetch "$out/qemu" "$QEMU_URL" "$QEMU_COMMIT" /linux-user/ /include/user/ /target/riscv/
      echo "Gathered $(find "$out" -type f | wc -l) files."
tools:
  github:
    min-integrity: none
    toolsets: [context, repos, issues, pull_requests, actions]
  bash: [cat, grep, ls, head, tail, wc, sort, uniq]
  cli-proxy: false
safe-outputs:
  github-token: ${{ secrets.GITHUB_TOKEN }}
  timeout-minutes: 15
  report-failure-as-issue: false
  report-issues: false
  submit-pull-request-review:
    allowed-events: [COMMENT]
    target: "*"
  create-pull-request-review-comment:
    max: 100
    target: "*"
  add-comment:
    target: "*"
    max: 1
  add-labels:
    allowed: [waits-on-author, waits-on-theorem]
    create-if-missing: true
    target: "*"
  remove-labels:
    allowed: [waits-on-author, waits-on-theorem, review-held]
    target: "*"
  scripts:
    review-verdict:
      description: Give the verdict of the review of the pull request, once for each review.
      inputs:
        verdict:
          description: "The verdict: pass, blocking or person."
          required: true
          type: string
      script: |
        return { success: true };
    issue-draft:
      description: Give the draft of the reply to the new issue, once for each draft.
      inputs:
        text:
          description: The text of the draft.
          required: true
          type: string
      script: |
        return { success: true };
jobs:
  pre-activation:
    outputs:
      act: ${{ steps.resolve.outputs.act }}
      task: ${{ steps.resolve.outputs.task }}
      kind: ${{ steps.resolve.outputs.kind }}
      number: ${{ steps.resolve.outputs.number }}
      head: ${{ steps.resolve.outputs.head }}
  withdraw:
    needs: [pre_activation, activation]
    runs-on: ubuntu-latest
    environment: post
    timeout-minutes: 10
    permissions:
      checks: read
      issues: write
    outputs:
      number: ${{ needs.pre_activation.outputs.number }}
      head: ${{ needs.pre_activation.outputs.head }}
      task: ${{ needs.pre_activation.outputs.task }}
      import_key: ${{ steps.key.outputs.import_key }}
    steps:
      - name: The steps of withdraw
        id: key
        run: |
          echo "Task custom-jobs writes the steps of this job."
          echo "import_key=false" >> "$GITHUB_OUTPUT"
  verdict:
    needs: [agent, detection, withdraw]
    runs-on: ubuntu-latest
    environment: post
    timeout-minutes: 10
    permissions:
      pull-requests: read
    steps:
      - name: The steps of verdict
        run: echo "Task custom-jobs writes the steps of this job."
  draft:
    needs: [agent, detection]
    runs-on: ubuntu-latest
    timeout-minutes: 10
    permissions:
      issues: read
    steps:
      - name: The steps of draft
        run: echo "Task custom-jobs writes the steps of this job."
---

# Review

This run has one task on one item:

- The task: `${{ needs.pre_activation.outputs.task }}` (`review`, `answer` or `draft`).
- The item: number `${{ needs.pre_activation.outputs.number }}`, a `${{ needs.pre_activation.outputs.kind }}` (`pull`
  for a pull request, `issue` for an issue).
- The head of the pull request: `${{ needs.pre_activation.outputs.head }}`. For an issue it is empty.
- The import key: `${{ needs.withdraw.outputs.import_key }}`. When this value is not `true`, the import key is absent.

Act only on that item, and on a pull request only on that head. Each tool call names that item number.

- For the task `review`, call `review_verdict` once, with the verdict `pass`, `blocking` or `person`.
- For the task `draft`, call `issue_draft` once, with the draft.
- For the task `answer`, call neither of them.

The rules of the review and of the answer are below, then the skills that they name, with their reference and example
files. Obey them.

{{#runtime-import .github/review.md}}

{{#runtime-import .github/review-answer.md}}

{{#runtime-import .github/review/skills/asd-ste100/SKILL.md}}

{{#runtime-import .github/review/skills/asd-ste100/references/writing-rules.md}}

{{#runtime-import .github/review/skills/asd-ste100/examples/before-after.md}}

{{#runtime-import .github/review/skills/ce-noslop/SKILL.md}}

{{#runtime-import .github/review/skills/ce-noslop/references/patterns.md}}

{{#runtime-import .github/review/skills/ce-noslop/references/terminology.md}}

{{#runtime-import .github/review/skills/write-to-maintainer/SKILL.md}}
