Independent review of lana-agents/elliptic-curves PR #963 at da1b0dbfe71771bb41be3e404256ec76b2b8ddc8

## Scope
The PR branch is based on current main (3ea9245). The local `origin/main` ref was stale, so I diffed against `upstream/main`. The real diff is 7 files: `.github/workflows/lean_action_ci.yml`, `README.md` (+19 lines), and `scripts/{check_root_imports,fetch-lake-cache,lake-cache-key,lake-cache-pack,lake-cache-publish}.sh`. **No Lean code changed.** There is no sorry, axiom or native_decide, and no statement to check. Items 1 and 2 of the checklist do not apply.

## Findings
- **Port fidelity.** `lake-cache-key.sh` is byte-identical to iut's. The key is the first 12 hex of sha256(lake-manifest.json + lean-toolchain), as required. `lake-cache-pack.sh`, `lake-cache-publish.sh` and `fetch-lake-cache.sh` differ from iut only in names, the default repo (`lana-agents/elliptic-curves`) and the dropped `Comparator/` path. The publish script was not read line by line here; it differs from iut only in the release-notes name.
- **Packages.** The pack script excludes mathlib and mathlib's own dependencies. It reads them from mathlib's manifest, so it does not hard-code names. It includes `.trace` and `.hash` files, because it archives all of `.lake/build`. This repo's manifest has only mathlib and its dependencies (plausible, LeanSearchClient, importGraph, proofwidgets, aesop, Qq, batteries, Cli). The archive is therefore essentially `.lake/build` of EllipticCurves. The README says this. The dry-run CI job exercised the pack and fetch scripts on a restored cache and passed.
- **Parts.** Parts are split at 1900M, which is below the 2 GiB limit. `lake-cache-publish.sh` deletes old releases. The dry run only printed the `gh` commands. I did not trace actual deletion; only the real run on main shows it.
- **Default branch.** It is `main`, as checked with `gh repo view`. The workflow uses `refs/heads/main`.
- **Security.**
  - Top-level `permissions: contents: read`; only `lake-cache-publish` has `contents: write`. It runs only on push or workflow_dispatch on main, never on pull requests.
  - All actions are pinned by sha with version comments: checkout v7.0.1, actions/cache v6.1.0, lean-action v1.7.1.
  - The only `${{ }}` in `run:` blocks is `steps.cache.outputs.cache-matched-key`. It is derived from a hash key and is not attacker-controlled. There is no untrusted input in the shell.
- **Existing behaviour.**
  - The build still has `lint: "true"` and `build-args: "--wfail"`, with the explanatory comments.
  - lean-action's own Actions cache is replaced by an explicit restore/save of `.lake`. The save runs on main only, so other refs restore main's cache without evicting it. Before this PR, any ref's run saved lean-action's cache. This is a deliberate change and matches iut. It is reasonable, but the manager should know it is not "left byte-for-byte intact".
  - A new `import-order` job runs `check_root_imports.sh`. It was not in the stated task, but it is the same as iut's and is green. The header regex correctly matches this repo's root file, which has no blank line after the header (a fix commit exists for that).
  - iut's `branches: [main]` push filter, weekly schedule, concurrency group and long timeouts were NOT ported. `push:` still fires for every branch, as before. Everything works without them.
  - The `build` job has no timeout-minutes, so GitHub's 360-minute default applies. The build is far below that, as the green run shows.
- **CI.** All check runs on the head are green: build, import-order, changes and lake-cache-dry-run succeeded; lake-cache-verify succeeded on the pull_request run. Publish and verify are skipped on the push run, as intended.
- **Description and README.** The README section accurately describes the script. I did not see the PR description text, only the commits.

## Verifiable only after merge
- The first main push must save the cache and publish the release `lake-cache-<key>`. This covers the real publish, the upload of multi-part assets, deletion of old releases, and the `lake-cache-verify --strict` run.
- Until then, verify only exercises the "no release yet" path, which prints a notice and exits 0.
- Whether the cache saved by `build` on main is found by the publish job's `fail-on-cache-miss` restore; the dry run only used restore-keys.
- Whether a push to main that finds an exact cache hit still publishes (the save step is skipped, but publish restores that key, so it should work).

## Summary for the manager (use as PR description)
Ports the reviewed lake-cache CI of lana-agents/iut (PR #41) to this repository. After each successful build of `main`, the new `lake-cache-publish` job packs `.lake/build` (this repo depends only on Mathlib, so no other packages) and publishes it as the release `lake-cache-<key>`. The key is the first 12 hex of sha256(lake-manifest.json + lean-toolchain), and parts are split below 2 GiB. `scripts/fetch-lake-cache.sh` runs `lake exe cache get`, downloads the matching release with curl (no token) and reports the stale modules. The README gains an "For agents: fast local builds" section.

CI changes:
- Actions are pinned by sha.
- lean-action's cache is replaced by an explicit `.lake` restore/save, and only main saves.
- Only the publish job has `contents: write`.
- A dry-run job and a verify job exercise the scripts on pull requests that touch the cache machinery.
- An `import-order` job runs `check_root_imports.sh`.

No Lean code changed. The real publish, release cleanup and strict verify can only be checked after the first push to main.

VERDICT: APPROVE da1b0dbfe71771bb41be3e404256ec76b2b8ddc8
