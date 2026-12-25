# The shared build: remote cache and compiler store

Every stream builds against the same Rattle, and a bootstrap takes hours. So we share two things, both in one Google Cloud Storage bucket, `embedder-rattle-cache`:

- **The Bazel remote cache** (`bazel/` in the bucket). Bazel stores each action's outputs under a hash of its inputs, including the results of proof checks. A build that has the same inputs takes the stored results instead of checking again.
- **The compiler store** (`compiler/` in the bucket). Each compiler that CI on `main` builds, stored under its compiler key with its SHA-256, its logic key and a provenance record (commit, CI run, date, and whether it was bootstrapped from AnTT or rebuilt from an earlier compiler). `compiler/latest` names the newest. Main also marks a compiler `warm` once its run has cached every proof's result with it, and `compiler/warm/LOGIC` names the newest warm compiler for each logic key, which pull requests use ([ci.md](ci.md#warm-compilers)). `compiler/artifacts/` holds the antt and image builds that a rebuild reuses, under hashes of their inputs ([ci.md](ci.md#how-a-compiler-gets-into-ci)).

## Who may write

A result in either place passes for a checked proof or a trustworthy compiler, and nothing checks it again when it's read. Rattle's README warns about exactly this: don't share AnTT's or Bazel's cache with people or jobs that you don't trust. So:

- **Only CI on `main` writes.** Its key is a secret of the `cache-writer` environment, which only `main` may use. Pull request jobs never get it, even when they change the workflow.
- **Everyone else reads.** Laptops and pull request jobs use a key, or a Google account, that may only read.
- **Evidence is checked afresh.** A verdict that a report, a codebeamer item or a demo will cite is built with `--config=evidence`, in a fresh output base. It takes nothing from the remote cache, so every proof is checked again. For a chip's image, add `--config=proved-image`: the tool that writes the HEX file is then built by its own verdict, which proves a good part of the compiler too.

Trusting the store means trusting what was merged to `main` and the runner that built it.

## Using it on your machine

Rattle builds on x86-64 Linux only, as upstream does.

```sh
gcloud auth login && gcloud auth application-default login
bazel/compiler-store.sh fetch      # the compiler for this tree, into rattle/build/rattle
bazel/compiler-store.sh latest     # or main's newest, then: (cd rattle && ./bootstrap.sh build/rattle)
cd rattle && bazel build --config=cache //tests/programs/sift:sift
```

To use the cache by default, put `common --config=cache` in `rattle/user.bazelrc`, which git ignores. Without credentials, `--config=cache` fails at start, so leave it out when you're offline. Your Google account needs read access to the bucket.

The settings are in [`bazel/shared.bazelrc`](../bazel/shared.bazelrc). `rattle/.bazelrc` imports it, and each Bazel module under `poc/` should import it too.

## A pull request's own cache

A pull request's jobs may not write the shared cache, so before this, a pull request's next run checked again everything that its last run had checked, failed runs included, unless it landed on the same runner VM and no other build had run there since.

So each pull request also has its own space in the bucket, `bazel-pr/NUMBER/`. In its Rattle and Showcase jobs, `ci/pr_cache.py` serves Bazel a cache on localhost (`.github/actions/pr-cache`). It reads each result first from the pull request's own space and then from main's, and it stores what the job checks only in the pull request's. So:

- A pull request's later runs, on any runner, take every result that its earlier runs checked, including those of a run that failed. Bazel runs with `--keep_going`, so a failed run still checks everything that doesn't depend on what failed.
- Main never reads a pull request's space, and no pull request reads another's. Any pull request job could write another's space, since they share the key, which is acceptable while every author is trusted.
- Its entries go 14 days after they're written.

It uses the key `CACHE_PR_KEY`, which may read the bucket and write only `bazel-pr/`. Without that secret, a pull request's jobs use the reader key and keep nothing, as before. To set it up, with `PROJECT` and `OWNER/REPO` as below:

```sh
gcloud iam service-accounts create rattle-cache-pr --project=PROJECT
gcloud storage buckets add-iam-policy-binding gs://embedder-rattle-cache \
  --member=serviceAccount:rattle-cache-pr@PROJECT.iam.gserviceaccount.com --role=roles/storage.objectViewer
gcloud storage buckets add-iam-policy-binding gs://embedder-rattle-cache \
  --member=serviceAccount:rattle-cache-pr@PROJECT.iam.gserviceaccount.com --role=roles/storage.objectAdmin \
  --condition='title=pull-request-cache,expression=resource.name.startsWith("projects/_/buckets/embedder-rattle-cache/objects/bazel-pr/")'
echo '{"rule":[{"action":{"type":"Delete"},"condition":{"age":60,"matchesPrefix":["bazel/"]}},
  {"action":{"type":"Delete"},"condition":{"age":14,"matchesPrefix":["bazel-pr/"]}}]}' > lifecycle.json
gcloud storage buckets update gs://embedder-rattle-cache --lifecycle-file=lifecycle.json
gcloud iam service-accounts keys create pr.json --iam-account=rattle-cache-pr@PROJECT.iam.gserviceaccount.com
gh secret set CACHE_PR_KEY --repo OWNER/REPO < pr.json
rm pr.json lifecycle.json
```

## Setting it up

This needs a Google Cloud project with billing. Replace `PROJECT` and `OWNER/REPO` below.

```sh
gcloud storage buckets create gs://embedder-rattle-cache --project=PROJECT --location=us-central1 \
  --uniform-bucket-level-access --public-access-prevention

# Delete cache entries after 60 days. Compilers stay.
echo '{"rule":[{"action":{"type":"Delete"},"condition":{"age":60,"matchesPrefix":["bazel/"]}}]}' > lifecycle.json
gcloud storage buckets update gs://embedder-rattle-cache --lifecycle-file=lifecycle.json

# A reader for pull requests and people, and a writer for main.
gcloud iam service-accounts create rattle-cache-reader --project=PROJECT
gcloud iam service-accounts create rattle-cache-writer --project=PROJECT
gcloud storage buckets add-iam-policy-binding gs://embedder-rattle-cache \
  --member=serviceAccount:rattle-cache-reader@PROJECT.iam.gserviceaccount.com --role=roles/storage.objectViewer
gcloud storage buckets add-iam-policy-binding gs://embedder-rattle-cache \
  --member=serviceAccount:rattle-cache-writer@PROJECT.iam.gserviceaccount.com --role=roles/storage.objectAdmin
# People read with their own accounts:
gcloud storage buckets add-iam-policy-binding gs://embedder-rattle-cache \
  --member=user:SOMEONE@example.com --role=roles/storage.objectViewer

# The keys go to GitHub. The writer's goes only to the cache-writer environment, which only main may use.
gcloud iam service-accounts keys create reader.json --iam-account=rattle-cache-reader@PROJECT.iam.gserviceaccount.com
gcloud iam service-accounts keys create writer.json --iam-account=rattle-cache-writer@PROJECT.iam.gserviceaccount.com
gh secret set CACHE_READER_KEY --repo OWNER/REPO < reader.json
gh api -X PUT repos/OWNER/REPO/environments/cache-writer \
  -F 'deployment_branch_policy[protected_branches]=false' -F 'deployment_branch_policy[custom_branch_policies]=true'
gh api -X POST repos/OWNER/REPO/environments/cache-writer/deployment-branch-policies -f name=main
gh secret set CACHE_WRITER_KEY --repo OWNER/REPO --env cache-writer < writer.json
rm reader.json writer.json
```

To use another bucket name, change it in `bazel/shared.bazelrc`; the scripts read it from there. To throw away every stored compiler, bump `salt` in `bazel/compiler-key.sh`.

If a build fails because the cache lost an output that it had promised (after the lifecycle rule ran), run it again: Bazel then builds what's missing.
