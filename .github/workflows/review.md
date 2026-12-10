---
# A probe for OSSV-1268 R8 (check k4), on the test branch legion/OSSV-1268.facts only.
# It is not the review workflow. It holds the values a branch can check: the strict
# compile of the triggers and roles of "The workflow" in dispatch://OSSV-221/spec,
# and the plain job `verdict` in the environment `post`, whose case of a `post`
# with no key .github/facts/no-key-case.sh runs.
name: review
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
        description: The number of the item to review
        required: true
        type: string
  roles: all
permissions:
  contents: read
  pull-requests: read
  issues: read
engine: claude
tools:
  github:
    min-integrity: none
  bash: false
  cli-proxy: false
safe-outputs:
  report-failure-as-issue: false
  report-issues: false
  add-comment:
    target: "*"
    max: 1
jobs:
  verdict:
    needs: [agent, detection]
    runs-on: ubuntu-latest
    environment: post
    timeout-minutes: 10
    permissions:
      checks: write
    steps:
      - name: Whether post holds the key
        id: key
        env:
          HAS_KEY: ${{ secrets.OSS_VERIFY_APP_PRIVATE_KEY != '' }}
        run: |
          if [ "$HAS_KEY" = true ]; then
            echo "present=true" >> "$GITHUB_OUTPUT"
          else
            echo "present=false" >> "$GITHUB_OUTPUT"
            echo "post holds no key: nothing is recorded" >> "$GITHUB_STEP_SUMMARY"
          fi
      - name: Record the check run
        env:
          PRESENT: ${{ steps.key.outputs.present }}
          HEAD: ${{ github.event.workflow_run.head_sha }}
          GH_TOKEN: ${{ github.token }}
        run: |
          if [ "$PRESENT" != true ]; then
            echo "post holds no key: no check run is recorded"
            exit 0
          fi
          gh api --method POST "repos/$GITHUB_REPOSITORY/check-runs" \
            -f name=repo-pairs/import-approved -f head_sha="$HEAD" \
            -f status=completed -f conclusion=success
---

# Probe

This probe tells the agent to do nothing. Call `noop` with the text "probe".
