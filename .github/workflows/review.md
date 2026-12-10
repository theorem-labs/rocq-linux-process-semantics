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
        # repository, whoever started the run, and that is no pull request from a branch release/* of this repository
        # (dispatch://OSSV-1268/spec, R1). The values of the event come in through env alone. A read that fails ends
        # the step, so the run fails and posts nothing.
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
        # The head commit, head branch and head repository of a pull request, as one line of tab-separated values.
        heads='[.head.sha, .head.ref, .head.repo.full_name] | @tsv'
        pull=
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
            pull=$(jq -r ".[0] | $heads" <<< "$found")
            task=review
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
        # The head of a pull request: on workflow_run, that of the pull request with the head of the run; else the head
        # that the API gives now, from one read.
        if [ "$kind" = pull ]; then
          if [ -z "$pull" ]; then
            pull=$(gh api "repos/$repo/pulls/$number" --jq "$heads")
          fi
          IFS=$'\t' read -r head branch repository <<< "$pull"
          # An export pull request, which the publisher App opens from a branch release/* of this repository, gets no
          # review; a pull request from a fork's branch of that name does. Decision:
          # dispatch://OSSV-221/comment/547a29cb-849e-48db-8cc6-dffbf6f6376c
          if [ "$repository" = "$repo" ] && [[ $branch == release/* ]]; then
            stop "pull request $number is an export pull request, from the branch $branch of $repo"
          fi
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
  # Anthropic federation rule; check k1 of dispatch://OSSV-1268/artifact/verification-md refuses the stand-in.
  # Decision: dispatch://OSSV-1268/comment/14d7b72b-9a62-49be-b4bc-b00bdd0d7b07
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
  # Each run for an outside item starts with this job, which needs no job that runs after activation and so has no
  # detection condition; the agent needs it (dispatch://OSSV-1268/spec, R2). Its steps take event values and the
  # outputs of the jobs that it needs through env alone.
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
      import_key: ${{ steps.key.outputs.present }}
    steps:
      # On every task, with the workflow's own token and no key: the item waits on Theorem until a run whose safe
      # outputs gh-aw accepts sets the final label, so a flagged run or a run that does not end leaves it there.
      - name: Set the label waits-on-theorem
        env:
          GH_TOKEN: ${{ github.token }}
          NUMBER: ${{ needs.pre_activation.outputs.number }}
        run: |
          set -euo pipefail
          # The number goes into each endpoint, so it must be a whole number.
          if ! [[ $NUMBER =~ ^[1-9][0-9]*$ ]]; then
            echo "::error::The resolve step gave no item number."
            exit 1
          fi
          jq -n '{labels: ["waits-on-theorem"]}' \
            | gh api --method POST "repos/$GITHUB_REPOSITORY/issues/$NUMBER/labels" --input - --silent
          # GitHub answers 404 for a label that the item does not carry, and another run or a person can take
          # waits-on-author off at any time. So a 404 is no error here; each other error fails the step.
          if ! err=$(gh api --method DELETE "repos/$GITHUB_REPOSITORY/issues/$NUMBER/labels/waits-on-author" \
              --silent 2>&1); then
            grep -Fq '(HTTP 404)' <<< "$err" || { echo "$err" >&2; exit 1; }
          fi
          echo "Item $NUMBER waits on Theorem."
      # Whether the environment post holds the key of the OSS Verify App: true or false, never the key.
      - name: Whether post holds the key
        id: key
        env:
          KEY_SET: ${{ secrets.OSS_VERIFY_APP_PRIVATE_KEY != '' }}
        run: |
          set -euo pipefail
          present=false
          if [ "$KEY_SET" = true ]; then
            present=true
          fi
          echo "present=$present" >> "$GITHUB_OUTPUT"
      - name: Sign in as the OSS Verify App
        id: app
        if: steps.key.outputs.present == 'true' && needs.pre_activation.outputs.task == 'review'
        uses: actions/create-github-app-token@v3.3.0
        with:
          client-id: Iv23liAWPMahJZYsw3un
          private-key: ${{ secrets.OSS_VERIFY_APP_PRIVATE_KEY }}
          repositories: rocq-linux-process-semantics
          permission-checks: write
      # Each earlier approval of the head, a check run repo-pairs/import-approved of the App (OSS_VERIFY_APP_ID 5447700
      # of review.yml at 1f75be8) with the conclusion success, goes to neutral, so that no approval of the head stands
      # while this run reviews it. A check run of another App stays as it is. A read or a write that fails fails the
      # job, and the agent does not start.
      - name: Withdraw the earlier approvals of the head
        if: steps.key.outputs.present == 'true' && needs.pre_activation.outputs.task == 'review'
        env:
          GH_TOKEN: ${{ github.token }}
          APP_TOKEN: ${{ steps.app.outputs.token }}
          HEAD: ${{ needs.pre_activation.outputs.head }}
        run: |
          set -euo pipefail
          if ! [[ $HEAD =~ ^[0-9a-f]{40}$ ]]; then
            echo "::error::The resolve step gave no head commit."
            exit 1
          fi
          checks="repos/$GITHUB_REPOSITORY/commits/$HEAD/check-runs"
          ids=$(gh api --paginate "$checks?check_name=repo-pairs/import-approved&filter=all&per_page=100" --jq '
            .check_runs[] | select(.name == "repo-pairs/import-approved" and .app.id == 5447700
              and .conclusion == "success") | .id')
          for id in $ids; do
            jq -n --arg run "$GITHUB_RUN_ID" --arg head "$HEAD" '{conclusion: "neutral", output: {
                title: "A new review run of this head started",
                summary: "Review run \($run) of \($head) started, so this approval no longer stands."}}' \
              | GH_TOKEN=$APP_TOKEN gh api --method PATCH "repos/$GITHUB_REPOSITORY/check-runs/$id" --input - --silent
            echo "Set the check run $id to neutral."
          done
      - name: Say that post holds no key
        if: steps.key.outputs.present != 'true'
        run: |
          echo "The environment post holds no key of the OSS Verify App, so this job withdrew no approval." \
            >> "$GITHUB_STEP_SUMMARY"
  # The import check run of R2: only on a review run that detection accepted, only from the agent's output as gh-aw
  # validated it, and only with the pull request number and the head that the resolve step read from the API.
  verdict:
    needs: [agent, detection, withdraw]
    runs-on: ubuntu-latest
    environment: post
    timeout-minutes: 10
    permissions:
      pull-requests: read
    steps:
      # gh-aw's steps "Upload agent artifacts" and "Upload agent output fallback artifact" upload the output that gh-aw
      # validated, agent_output.json, with the agent's raw tool calls, safeoutputs.jsonl. No step reads the raw calls.
      # The decide step reads the output on a review run alone.
      - name: Download the agent's output
        if: needs.withdraw.outputs.task == 'review'
        uses: actions/download-artifact@v8.0.2
        with:
          pattern: "{agent,agent-output-fallback}"
          merge-multiple: true
          path: ${{ runner.temp }}/agent-output
      - name: Decide whether the head is approved for the import
        id: decide
        env:
          GH_TOKEN: ${{ github.token }}
          NUMBER: ${{ needs.withdraw.outputs.number }}
          HEAD: ${{ needs.withdraw.outputs.head }}
          TASK: ${{ needs.withdraw.outputs.task }}
        run: |
          set -euo pipefail
          # no <why>: the head is not approved for the import: say why, write record=false and end 0.
          no() {
            echo "No import check run: $1."
            echo "record=false" >> "$GITHUB_OUTPUT"
            exit 0
          }
          if [ "$TASK" != review ]; then
            no "the task is $TASK, not review"
          fi
          # The number and the head go into each endpoint and into the check run.
          if ! [[ $NUMBER =~ ^[1-9][0-9]*$ && $HEAD =~ ^[0-9a-f]{40}$ ]]; then
            echo "::error::withdraw gave no pull request number and head commit."
            exit 1
          fi
          # The verdict, from the output that gh-aw validated alone: one review_verdict item, whose verdict is pass.
          verdicts=$(jq -c '[(.items // [])[] | select(.type == "review_verdict") | .verdict]' \
            "$RUNNER_TEMP/agent-output/agent_output.json")
          count=$(jq length <<< "$verdicts")
          if [ "$count" != 1 ]; then
            no "the agent's output holds $count review_verdict items, not one"
          fi
          verdict=$(jq -r '.[0]' <<< "$verdicts")
          if [ "$verdict" != pass ]; then
            no "the verdict is $verdict, not pass"
          fi
          # The pull request and its changed files, from the GitHub API and not from the model.
          pull=$(gh api "repos/$GITHUB_REPOSITORY/pulls/$NUMBER" --jq '[.state, .head.sha, .changed_files] | @tsv')
          IFS=$'\t' read -r state sha changed <<< "$pull"
          if [ "$state" != open ]; then
            no "pull request $NUMBER is $state"
          fi
          if [ "$sha" != "$HEAD" ]; then
            no "the head of pull request $NUMBER is $sha now, not the reviewed head $HEAD"
          fi
          files=$(gh api --paginate "repos/$GITHUB_REPOSITORY/pulls/$NUMBER/files?per_page=100" \
            --jq '.[] | [.filename, .previous_filename // empty] | @json')
          listed=$(jq -s length <<< "$files")
          if [ "$listed" != "$changed" ]; then
            no "GitHub lists $listed of the $changed changed files"
          fi
          # Each changed file, and each file that a rename takes away, is a Markdown file: its name ends with .md.
          markdown=$(jq -s 'all(.[][]; endswith(".md"))' <<< "$files")
          if [ "$markdown" != true ]; then
            no "a changed file is not a Markdown file"
          fi
          echo "Pull request $NUMBER at $HEAD is approved for the import."
          echo "record=true" >> "$GITHUB_OUTPUT"
      # Whether the environment post holds the key of the OSS Verify App: true or false, never the key.
      - name: Whether post holds the key
        id: key
        env:
          KEY_SET: ${{ secrets.OSS_VERIFY_APP_PRIVATE_KEY != '' }}
        run: |
          set -euo pipefail
          present=false
          if [ "$KEY_SET" = true ]; then
            present=true
          fi
          echo "present=$present" >> "$GITHUB_OUTPUT"
      - name: Sign in as the OSS Verify App
        id: app
        if: steps.decide.outputs.record == 'true' && steps.key.outputs.present == 'true'
        uses: actions/create-github-app-token@v3.3.0
        with:
          client-id: Iv23liAWPMahJZYsw3un
          private-key: ${{ secrets.OSS_VERIFY_APP_PRIVATE_KEY }}
          repositories: rocq-linux-process-semantics
          permission-checks: write
      - name: Record the import check run
        if: steps.decide.outputs.record == 'true' && steps.key.outputs.present == 'true'
        env:
          GH_TOKEN: ${{ steps.app.outputs.token }}
          NUMBER: ${{ needs.withdraw.outputs.number }}
          HEAD: ${{ needs.withdraw.outputs.head }}
        run: |
          set -euo pipefail
          jq -n --arg number "$NUMBER" --arg head "$HEAD" '{name: "repo-pairs/import-approved", head_sha: $head,
              external_id: "\($number):\($head)", status: "completed", conclusion: "success"}' \
            | gh api --method POST "repos/$GITHUB_REPOSITORY/check-runs" --input - --silent
          echo "Recorded repo-pairs/import-approved for pull request $NUMBER on $HEAD."
      - name: Say that post holds no key
        if: steps.key.outputs.present != 'true'
        run: |
          echo "The environment post holds no key of the OSS Verify App, so this job recorded no import check run." \
            >> "$GITHUB_STEP_SUMMARY"
  # The draft of the first reply to a new issue, as an artifact that the OSSV controller reads: only on a run that
  # detection accepted, and only from the agent's output as gh-aw validated it.
  draft:
    needs: [agent, detection]
    runs-on: ubuntu-latest
    timeout-minutes: 10
    permissions:
      issues: read
    steps:
      # The same download as verdict's, on the events of a draft alone. No step reads the agent's raw tool calls,
      # safeoutputs.jsonl.
      - name: Download the agent's output
        if: github.event_name == 'issues' || github.event_name == 'workflow_dispatch'
        uses: actions/download-artifact@v8.0.2
        with:
          pattern: "{agent,agent-output-fallback}"
          merge-multiple: true
          path: ${{ runner.temp }}/agent-output
      - name: Write the draft
        id: text
        env:
          GH_TOKEN: ${{ github.token }}
          ISSUE_NUMBER: ${{ github.event.issue.number }}
          DISPATCH_NUMBER: ${{ inputs.number }}
        run: |
          set -euo pipefail
          # stop <why>: no draft: say why and end 0, with no output number.
          stop() {
            echo "No draft: $1."
            exit 0
          }
          # The number of the issue comes from the event, never from the model.
          case $GITHUB_EVENT_NAME in
            issues) number=$ISSUE_NUMBER ;;
            workflow_dispatch) number=$DISPATCH_NUMBER ;;
            *) stop "the run is of the event $GITHUB_EVENT_NAME" ;;
          esac
          # The number goes into the name of the artifact, and on workflow_dispatch into the endpoint, so it must be a
          # whole number.
          if ! [[ $number =~ ^[1-9][0-9]*$ ]]; then
            echo "::error::The number of the issue is not a positive whole number."
            exit 1
          fi
          # The item of an issues event is an issue; a workflow_dispatch can name a pull request.
          if [ "$GITHUB_EVENT_NAME" = workflow_dispatch ]; then
            pull=$(gh api "repos/$GITHUB_REPOSITORY/issues/$number" --jq 'has("pull_request")')
            if [ "$pull" != false ]; then
              stop "item $number is a pull request"
            fi
          fi
          # The draft, from the output that gh-aw validated alone: one issue_draft item.
          drafts=$(jq -c '[(.items // [])[] | select(.type == "issue_draft") | .text]' \
            "$RUNNER_TEMP/agent-output/agent_output.json")
          count=$(jq length <<< "$drafts")
          if [ "$count" != 1 ]; then
            stop "the agent's output holds $count issue_draft items, not one"
          fi
          mkdir -p "$RUNNER_TEMP/issue-draft"
          {
            printf 'issue: %s\nrun: %s\n---\n' "$number" "$GITHUB_RUN_ID"
            jq -j '.[0] | if type == "string" then . else error("the draft is not text") end' <<< "$drafts"
          } > "$RUNNER_TEMP/issue-draft/issue-draft.txt"
          echo "number=$number" >> "$GITHUB_OUTPUT"
      - name: Upload the draft
        if: steps.text.outputs.number != ''
        uses: actions/upload-artifact@v7.0.2
        with:
          name: issue-draft-${{ steps.text.outputs.number }}
          path: ${{ runner.temp }}/issue-draft/issue-draft.txt
          if-no-files-found: error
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
