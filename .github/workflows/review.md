---
# The review workflow of this repository. It reviews each head of an outside pull request, answers each comment of the
# author, and drafts each reply to an outside issue. Compile it with gh-aw v1.4.8: `gh aw compile --strict review`
# writes review.lock.yml and .github/aw/actions-lock.json, and ci.yml's job `checks` fails while they differ from what
# it writes.
name: review
# A dispatch's request_id, which `legion gh` sends once cybermonklabs/legion#9592 lands, and finds this run by after a
# lost answer, ends the title; a run with none keeps the title before it.
run-name: >-
  ${{ github.event_name == 'workflow_run' && format('Review of run {0}', github.event.workflow_run.event == 'workflow_run'
  && github.event.workflow_run.display_title || github.event.workflow_run.id)
  || github.event_name == 'workflow_dispatch' && format('Pull request {0}', inputs.number)
  || github.event_name == 'issues' && format('Issue {0}', github.event.issue.number)
  || format('Comment on item {0}', github.event.issue.number) }}${{ inputs.request_id && format(' · {0}', inputs.request_id) || '' }}
on:
  workflow_run:
    # Review start, review-start.yml, stands for the CI run of a fork's pull request, for which GitHub starts nothing
    # here. gh-aw checks its daily limit of AI Credits before a run on workflow_run, and not before a dispatched one.
    workflows: [CI, Review start]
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
      request_id:
        description: The id `legion gh` gives a dispatch, which this run's title carries; leave it empty
        type: string
        required: false
        default: ""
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
        RUN_CONCLUSION: ${{ github.event.workflow_run.conclusion }}
        RUN_TITLE: ${{ github.event.workflow_run.display_title }}
        RUN_HEAD_SHA: ${{ github.event.workflow_run.head_sha }}
        RUN_HEAD_REPOSITORY: ${{ github.event.workflow_run.head_repository.full_name }}
        RUN_HEAD_BRANCH: ${{ github.event.workflow_run.head_branch }}
        DISPATCH_NUMBER: ${{ inputs.number }}
        ISSUE_NUMBER: ${{ github.event.issue.number }}
        COMMENT_AUTHOR: ${{ github.event.comment.user.login }}
      run: |
        # The item of this run and the task on it, read from the GitHub API with the run's own token. The run acts
        # only on main, and only for an open item whose author is no GitHub App and has no write access to this
        # repository, whoever started the run, and that is no pull request into a branch other than main or from a
        # branch release/* of this repository.
        # The values of the event come in through env alone. A read that fails ends the step, so the run fails and
        # posts nothing.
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
        refs='[.base.ref, .head.sha, .head.ref, .head.repo.full_name] | @tsv'
        pull=
        head=
        posted=false
        case $GITHUB_EVENT_NAME in
          workflow_run)
            # A run of review-start.yml, the one workflow of the trigger that itself runs on workflow_run, succeeds only
            # after a CI run of a fork's pull request. Its title, which main's copy of the file sets, is the id of
            # that run, whose values take the place of its own.
            if [ "$RUN_EVENT" = workflow_run ]; then
              if [ "$RUN_CONCLUSION" != success ]; then
                stop "review-start.yml ended $RUN_CONCLUSION, so the run of CI is not of a fork's pull request"
              fi
              if ! [[ $RUN_TITLE =~ ^[1-9][0-9]*$ ]]; then
                echo "::error::The title of the run of review-start.yml is not the id of a run."
                exit 1
              fi
              run=$(gh api "repos/$repo/actions/runs/$RUN_TITLE" \
                --jq '[.event, .head_sha, .head_branch, .head_repository.full_name] | @tsv')
              IFS=$'\t' read -r RUN_EVENT RUN_HEAD_SHA RUN_HEAD_BRANCH RUN_HEAD_REPOSITORY <<< "$run"
            fi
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
            pull=$(jq -r ".[0] | $refs" <<< "$found")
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
          # issue-reply.yml titled `reply #<number>`, or `reply #<number> · <request_id>` when `legion gh` started it,
          # whatever the reply holds. Only a workflow_dispatch run on main counts: to start one takes write access, and
          # it runs main's copy of the file. A pull request, a fork's too, runs its own copy of the file on
          # pull_request, with any run-name, and GitHub lists that run under this workflow as well.
          plain=$(gh api --paginate "repos/$repo/issues/$number/comments?per_page=100" --jq '.[]
            | select(.user.login == "github-actions[bot]")
            | select((.body // "")
              | (contains("<!-- gh-aw-agentic-workflow:") or contains("<!-- gh-aw-execution:")) | not)
            | .id')
          if [ -n "$plain" ]; then
            posted=true
          else
            runs="repos/$repo/actions/workflows/issue-reply.yml/runs"
            query="status=success&event=workflow_dispatch&branch=main&per_page=100"
            titles=$(gh api --paginate "$runs?$query" --jq '.workflow_runs[].display_title')
            if grep -Eqx -- "reply #$number( · [0-9a-f]{16})?" <<< "$titles"; then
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
        # The base branch and the head of a pull request: on workflow_run, those of the pull request with the head of
        # the run; else those that the API gives now, from one read. read merges adjacent tabs, so a deleted fork's
        # empty head repository must stay the last field.
        if [ "$kind" = pull ]; then
          if [ -z "$pull" ]; then
            pull=$(gh api "repos/$repo/pulls/$number" --jq "$refs")
          fi
          IFS=$'\t' read -r base_ref head branch repository <<< "$pull"
          if [ "$base_ref" != main ]; then
            stop "pull request $number is into $base_ref, not main"
          fi
          # An export pull request, which the publisher App opens from a branch release/* of this repository, gets no
          # review; a pull request from a fork's branch of that name does.
          if [ "$repository" = "$repo" ] && [[ $branch == release/* ]]; then
            stop "pull request $number is an export pull request, from the branch $branch of $repo"
          fi
        fi
        printf '%s\n' act=true "task=$task" "kind=$kind" "number=$number" "head=$head" >> "$GITHUB_OUTPUT"
if: needs.pre_activation.outputs.act == 'true'
concurrency:
  # The reviews of forks' pull requests, which start on a successful run of review-start.yml, queue in one group: gh-aw's
  # daily limit adds up the completed runs alone, so the check before each of them holds all those before it.
  group: >-
    review-${{ github.event.workflow_run.event == 'workflow_run' && github.event.workflow_run.conclusion == 'success'
    && 'forks' || github.event.workflow_run.head_sha || github.event.issue.number || inputs.number }}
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
# The runner of the agent job, pinned by its OS version; safe-outputs.threat-detection.runs-on pins that of detection.
# gh-aw's other jobs run on ubuntu-slim.
runs-on: ubuntu-24.04
engine:
  id: claude
  auth:
    type: github-oidc
    provider: anthropic
    federation-rule-id: fdrl_01BarV7LTTiNBu93F9u7WgZu
    organization-id: 5fd73c3e-8a2c-4166-b80d-fb5ce0c1b4a6
    service-account-id: svac_01WdHTLcJPEfiPttcuLK1hGT
    workspace-id: wrkspc_01Qr1iUVcow4jdgQM7Amfks5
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
    # The gateway starts this full reference, so a failed tag alias cannot make startup resolve a mutable tag.
    version: v2.3.0@sha256:f8ee4dedc7d5c8cb32854ab91cc92a31c55a8a5510708cf8742e9f9427588ca6
    min-integrity: none
    toolsets: [context, repos, issues, pull_requests, actions]
  bash: [cat, grep, ls, head, tail, wc, sort, uniq]
  cli-proxy: false
safe-outputs:
  github-token: ${{ secrets.GITHUB_TOKEN }}
  timeout-minutes: 15
  report-failure-as-issue: false
  report-issues: false
  report-incomplete:
    create-issue: false
  threat-detection:
    runs-on: ubuntu-24.04
  # The review and its comments post on the head that the run resolved. With no commit-id, a run with no workflow_run
  # event posts them on the head at the time of the post, which can be a commit that the review did not read. Each
  # output goes to the item that the run resolved, whatever number the model names: the text of an item can ask it to
  # write on another one.
  needs: [withdraw]
  submit-pull-request-review:
    allowed-events: [COMMENT]
    target: ${{ needs.withdraw.outputs.number }}
    commit-id: ${{ needs.withdraw.outputs.head }}
  create-pull-request-review-comment:
    max: 100
    target: ${{ needs.withdraw.outputs.number }}
    commit-id: ${{ needs.withdraw.outputs.head }}
  add-comment:
    target: ${{ needs.withdraw.outputs.number }}
    max: 1
  add-labels:
    allowed: [waits-on-author, waits-on-theorem]
    create-if-missing: true
    target: ${{ needs.withdraw.outputs.number }}
  remove-labels:
    allowed: [waits-on-author, waits-on-theorem, review-held]
    target: ${{ needs.withdraw.outputs.number }}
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
  # detection condition; the agent needs it. Its steps take event values and the outputs of the jobs that it needs
  # through env alone.
  withdraw:
    needs: [pre_activation, activation]
    runs-on: ubuntu-24.04
    environment: post
    timeout-minutes: 10
    # withdraw and verdict of each run of a commit, or of an issue's number when the run has no head, share one group:
    # withdraw then comes wholly before or wholly after the verdict of another run of that commit. Each job reads the
    # head or number from a job that it needs. The name is not that of the run-level group, review-<head or number>,
    # for which a job of the run itself would wait.
    concurrency:
      group: review-state-${{ needs.pre_activation.outputs.head || needs.pre_activation.outputs.number }}
      cancel-in-progress: false
      queue: max
    # The item is an issue or a pull request. GitHub refuses a label write on a pull request without
    # pull-requests: write (HTTP 403), whatever the right on issues.
    permissions:
      checks: read
      issues: write
      pull-requests: write
    outputs:
      number: ${{ needs.pre_activation.outputs.number }}
      head: ${{ needs.pre_activation.outputs.head }}
      task: ${{ needs.pre_activation.outputs.task }}
      import_key: ${{ steps.key.outputs.present }}
      mark: ${{ steps.mark.outputs.id }}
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
      # Each earlier approval of the head, a check run repo-pairs/import-approved of the OSS Verify App (App id 5447700)
      # with the conclusion success, goes to neutral, whatever its id, so that no approval of the head stands while this
      # run reviews it. A check run of another App stays as it is. A read or a write that fails fails the job, and the
      # agent does not start.
      - name: Withdraw the earlier approvals of the head
        id: takeback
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
      # Only after the withdrawal, the mark of this run on the head: a check run repo-pairs/review-run of the OSS Verify
      # App, completed from the start, so a run that ends early leaves nothing in progress; each attempt of the job
      # makes a new one. verdict approves the head only while this mark is the App's newest mark on it, the one with
      # the highest id, so the newest review run of a head decides its approval. A job that stops before this step
      # leaves the head with no approval.
      - name: Mark this run on the head
        id: mark
        if: steps.key.outputs.present == 'true' && needs.pre_activation.outputs.task == 'review'
        env:
          GH_TOKEN: ${{ steps.app.outputs.token }}
          NUMBER: ${{ needs.pre_activation.outputs.number }}
          HEAD: ${{ needs.pre_activation.outputs.head }}
        run: |
          set -euo pipefail
          id=$(jq -n --arg number "$NUMBER" --arg head "$HEAD" --arg run "$GITHUB_RUN_ID" '{
              name: "repo-pairs/review-run", head_sha: $head, external_id: "\($number):\($head):\($run)",
              status: "completed", conclusion: "neutral", output: {title: "Review run \($run) of this head",
                summary: "The newest check run of this name decides whether its review run approves this head."}}' \
            | gh api --method POST "repos/$GITHUB_REPOSITORY/check-runs" --input - --jq .id)
          if ! [[ $id =~ ^[1-9][0-9]*$ ]]; then
            echo "::error::GitHub gave no id of the mark."
            exit 1
          fi
          echo "id=$id" >> "$GITHUB_OUTPUT"
          echo "Marked review run $GITHUB_RUN_ID of pull request $NUMBER on $HEAD with the check run $id."
      - name: Say that post holds no key
        if: steps.key.outputs.present != 'true'
        run: |
          echo "The environment post holds no key of the OSS Verify App, so this job withdrew no approval and made no" \
            "mark." >> "$GITHUB_STEP_SUMMARY"
  # The import check run: only on a review run that detection accepted, only from the agent's output as gh-aw validated
  # it, only with the pull request number and the head that the resolve step read from the API, and only while the mark
  # that withdraw made for this run is the newest mark on the head. Whether post holds the key of the OSS Verify App is
  # withdraw's output import_key, which the prompt reads too, so the job that withdraws and the job that records cannot
  # disagree on it.
  verdict:
    needs: [agent, detection, withdraw]
    runs-on: ubuntu-24.04
    environment: post
    timeout-minutes: 10
    # The group of withdraw, with the head or number from withdraw's outputs.
    concurrency:
      group: review-state-${{ needs.withdraw.outputs.head || needs.withdraw.outputs.number }}
      cancel-in-progress: false
      queue: max
    permissions:
      contents: read
      pull-requests: read
    # The jq programs of the two reads of the marks: each mark of the head as [its id, its App], and of those the newest
    # of the App that made the mark $mark, or nothing when no mark has that id. gh-aw v1.4.8 writes the values of a
    # job's env into the lock file without quotes, so neither program holds a colon and a space.
    env:
      MARKS_JQ: '.check_runs[] | select(.name == "repo-pairs/review-run") | [.id, .app.id]'
      NEWEST_MARK_JQ: >-
        (map(select(.[0] == $mark)) | first | .[1]) as $app
        | map(select($app != null and .[1] == $app) | .[0]) | max // ""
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
            # The verdict is the model's text, so the log gets it as one JSON string: a newline in it starts no line
            # of the log, where a line that starts with `::` is a workflow command.
            no "the verdict is $(jq -c '.[0]' <<< "$verdicts"), not pass"
          fi
          # The pull request, from the GitHub API and not from the model. Its base is read here too, because the pull
          # request may have been retargeted after the resolve step read it.
          pull=$(gh api "repos/$GITHUB_REPOSITORY/pulls/$NUMBER" \
            --jq '[.state, .head.sha, .base.ref, .base.sha, .changed_files] | @tsv')
          IFS=$'\t' read -r state sha base_ref base changed <<< "$pull"
          if [ "$state" != open ]; then
            no "pull request $NUMBER is $state"
          fi
          if [ "$base_ref" != main ]; then
            no "pull request $NUMBER is into $base_ref, not main"
          fi
          if [ "$sha" != "$HEAD" ]; then
            no "the head of pull request $NUMBER is $sha now, not the reviewed head $HEAD"
          fi
          if ! [[ $base =~ ^[0-9a-f]{40}$ ]]; then
            echo "::error::GitHub gave no base commit of pull request $NUMBER."
            exit 1
          fi
          # The changed files, from a read that names the reviewed head by its commit, each with the earlier path of a
          # rename. It lists at most 300 files, so a larger pull request gets no approval here.
          files=$(gh api "repos/$GITHUB_REPOSITORY/compare/$base...$HEAD" \
            --jq '(.files // [])[] | [.filename, .previous_filename // empty] | @json')
          listed=$(jq -s length <<< "$files")
          if [ "$listed" != "$changed" ]; then
            no "the comparison of $base with $HEAD lists $listed of the $changed changed files"
          fi
          # No changed file, and no file that a rename takes away, is under .github/: a change to the review's own rules
          # waits on a person.
          automation=$(jq -s 'any(.[][]; startswith(".github/"))' <<< "$files")
          if [ "$automation" != false ]; then
            no "a changed file is under .github/"
          fi
          # Each changed file, and each file that a rename takes away, is a Markdown file: its name ends with .md.
          markdown=$(jq -s 'all(.[][]; endswith(".md"))' <<< "$files")
          if [ "$markdown" != true ]; then
            no "a changed file is not a Markdown file"
          fi
          # The files are those of the head that this job records only while the pull request still has that head
          # after the list, also when its head moved away and back between the two reads.
          again=$(gh api "repos/$GITHUB_REPOSITORY/pulls/$NUMBER" --jq .head.sha)
          if [ "$again" != "$HEAD" ]; then
            no "the head of pull request $NUMBER is $again now, not the reviewed head $HEAD"
          fi
          echo "Pull request $NUMBER at $HEAD is approved for the import."
          echo "record=true" >> "$GITHUB_OUTPUT"
      - name: Sign in as the OSS Verify App
        id: app
        if: steps.decide.outputs.record == 'true' && needs.withdraw.outputs.import_key == 'true'
        uses: actions/create-github-app-token@v3.3.0
        with:
          client-id: Iv23liAWPMahJZYsw3un
          private-key: ${{ secrets.OSS_VERIFY_APP_PRIVATE_KEY }}
          repositories: rocq-linux-process-semantics
          permission-checks: write
      # The marks of the head are its check runs repo-pairs/review-run of the App that made this run's mark; a mark of
      # another App does not count. The newest has the highest id. This run approves the head only when that is its own.
      - name: Read the marks of the head before the approval
        id: newest
        if: steps.decide.outputs.record == 'true' && needs.withdraw.outputs.import_key == 'true'
        env:
          GH_TOKEN: ${{ steps.app.outputs.token }}
          HEAD: ${{ needs.withdraw.outputs.head }}
          MARK: ${{ needs.withdraw.outputs.mark }}
        run: |
          set -euo pipefail
          if ! [[ $MARK =~ ^[1-9][0-9]*$ ]]; then
            echo "::error::withdraw gave no mark of this run."
            exit 1
          fi
          checks="repos/$GITHUB_REPOSITORY/commits/$HEAD/check-runs"
          marks=$(gh api --paginate "$checks?check_name=repo-pairs/review-run&filter=all&per_page=100" --jq "$MARKS_JQ")
          newest=$(jq -rs --argjson mark "$MARK" "$NEWEST_MARK_JQ" <<< "$marks")
          if [ "$newest" != "$MARK" ]; then
            echo "No import check run: the newest mark on $HEAD is ${newest:-none}, not this run's mark $MARK."
            echo "newest=false" >> "$GITHUB_OUTPUT"
            exit 0
          fi
          echo "newest=true" >> "$GITHUB_OUTPUT"
      - name: Record the import check run
        id: record
        if: steps.newest.outputs.newest == 'true'
        env:
          GH_TOKEN: ${{ steps.app.outputs.token }}
          NUMBER: ${{ needs.withdraw.outputs.number }}
          HEAD: ${{ needs.withdraw.outputs.head }}
        run: |
          set -euo pipefail
          id=$(jq -n --arg number "$NUMBER" --arg head "$HEAD" '{name: "repo-pairs/import-approved", head_sha: $head,
              external_id: "\($number):\($head)", status: "completed", conclusion: "success"}' \
            | gh api --method POST "repos/$GITHUB_REPOSITORY/check-runs" --input - --jq .id)
          if ! [[ $id =~ ^[1-9][0-9]*$ ]]; then
            echo "::error::GitHub gave no id of the import check run."
            exit 1
          fi
          echo "id=$id" >> "$GITHUB_OUTPUT"
          echo "Recorded repo-pairs/import-approved $id for pull request $NUMBER on $HEAD."
      # The same read after the write: when a newer mark stands, this run's approval goes to neutral, as withdraw of
      # that newer run sets each earlier approval.
      - name: Read the marks of the head after the approval
        id: recheck
        if: steps.record.outputs.id != ''
        env:
          GH_TOKEN: ${{ steps.app.outputs.token }}
          HEAD: ${{ needs.withdraw.outputs.head }}
          MARK: ${{ needs.withdraw.outputs.mark }}
          APPROVAL: ${{ steps.record.outputs.id }}
        run: |
          set -euo pipefail
          checks="repos/$GITHUB_REPOSITORY/commits/$HEAD/check-runs"
          marks=$(gh api --paginate "$checks?check_name=repo-pairs/review-run&filter=all&per_page=100" --jq "$MARKS_JQ")
          newest=$(jq -rs --argjson mark "$MARK" "$NEWEST_MARK_JQ" <<< "$marks")
          if [ "$newest" = "$MARK" ]; then
            echo "The mark $MARK of this run is still the newest on $HEAD, so the approval $APPROVAL stands."
            exit 0
          fi
          jq -n --arg newest "${newest:-none}" '{conclusion: "neutral", output: {
              title: "A newer review run of this head started",
              summary: "A newer review run made the mark \($newest) on this head: this approval no longer stands."}}' \
            | gh api --method PATCH "repos/$GITHUB_REPOSITORY/check-runs/$APPROVAL" --input - --silent
          echo "Set the approval $APPROVAL to neutral: the newest mark on $HEAD is ${newest:-none}, not this run's" \
            "mark $MARK."
      - name: Say that post holds no key
        if: needs.withdraw.outputs.import_key != 'true'
        run: |
          echo "The environment post holds no key of the OSS Verify App, so this job recorded no import check run." \
            >> "$GITHUB_STEP_SUMMARY"
  # The draft of the first reply to a new issue, as an artifact that the OSSV controller reads: only on a run that
  # detection accepted, only on the task draft, and only from the agent's output as gh-aw validated it. The number of
  # the issue and the task come from the step that resolves the item, never from the event or the model. It needs
  # activation as well: gh-aw v1.4.8 puts each job that needs pre_activation and not activation before activation
  # (pkg/workflow/compiler_jobs.go, getCustomJobsDependingOnPreActivation), which for a job that needs the agent is a
  # cycle.
  draft:
    needs: [pre_activation, activation, agent, detection]
    runs-on: ubuntu-24.04
    timeout-minutes: 10
    permissions: {}
    steps:
      # The same download as verdict's, on the task draft alone. No step reads the agent's raw tool calls,
      # safeoutputs.jsonl.
      - name: Download the agent's output
        if: needs.pre_activation.outputs.task == 'draft'
        uses: actions/download-artifact@v8.0.2
        with:
          pattern: "{agent,agent-output-fallback}"
          merge-multiple: true
          path: ${{ runner.temp }}/agent-output
      - name: Write the draft
        id: text
        env:
          NUMBER: ${{ needs.pre_activation.outputs.number }}
          TASK: ${{ needs.pre_activation.outputs.task }}
        run: |
          set -euo pipefail
          stop() {
            echo "No draft: $1."
            exit 0
          }
          # The resolve step gives the task draft only for an issue, which it read from the API.
          if [ "$TASK" != draft ]; then
            stop "the task is $TASK, not draft"
          fi
          # The number goes into the name of the artifact, so it must be a whole number.
          if ! [[ $NUMBER =~ ^[1-9][0-9]*$ ]]; then
            echo "::error::The resolve step gave no issue number."
            exit 1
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
            printf 'issue: %s\nrun: %s\n---\n' "$NUMBER" "$GITHUB_RUN_ID"
            jq -j '.[0] | if type == "string" then . else error("the draft is not text") end' <<< "$drafts"
          } > "$RUNNER_TEMP/issue-draft/issue-draft.txt"
          echo "number=$NUMBER" >> "$GITHUB_OUTPUT"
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
