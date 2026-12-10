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
      run: |
        # Task resolve-step writes the body of this step. Until then it acts on nothing.
        {
          echo "act=false"
          echo "task="
          echo "kind="
          echo "number="
          echo "head="
        } >> "$GITHUB_OUTPUT"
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
