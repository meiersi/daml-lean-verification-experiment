# Reference checkouts

`scripts/fetch-refs.sh` fetches shallow, read-only checkouts into `_refs/`,
which is gitignored, at the revisions pinned in `scripts/refs.tsv`. The
revisions are the ones Splice release 0.10.2 uses. These checkouts are aids
for decisions and are never built. A decision that rests on one of them cites
the file, for example `_refs/canton/community/daml-lf/spec/transaction.rst`,
and the journal entry names the checkout.

| Checkout | Revision | Why this revision | Look here for |
|---|---|---|---|
| `splice` | `0.10.2` (`e214318`) | the maintainer's pin | `token-standard/examples/splice-test-token-v1{,-test}/`, `token-standard/splice-api-token-*-v1/`, `token-standard/splice-token-standard-utils/` |
| `canton` | `v3.7.3` (`4eab7a0`) | the runtime Splice deploys (`nix/canton-sources.json`) | **the Daml-LF spec**, `community/daml-lf/spec/`: `daml-lf-2.rst` (the language, including `Numeric` and the update semantics), `transaction.rst` (transaction nodes), `contract-id.rst`; the engine under `community/daml-lf/` |
| `daml` | `internal-3.5.2` (`fe57fbe`) | the SDK Splice compiles with (`sdk-version: 3.5.2`) | the stdlib, `sdk/compiler/damlc/daml-stdlib-src/` (`DA/Internal/{Template,Interface,Assert}.daml`, `Prelude.daml`); how the compiler desugars templates and interfaces |
| `cf-docs` | HEAD on 2026-11-15 (`2bb302a`) | the maintainer asked for HEAD | **the ledger model**, `docs-main/overview/reference/ledger-model-detailed.mdx`: actions, transactions, consistency, conformance, required authorizers, well-authorization, the propose–accept examples; the shorter `docs-main/overview/learn/ledger-model.mdx` |

## Notes

- **The Daml-LF spec lives in Canton, not in Daml.** In 3.x the Daml-LF engine
  and its spec moved from the Daml repository into Canton.
  `sdk/daml-lf/` in the Daml repo now holds only version metadata. That is
  why there is no second Daml checkout at the engine version (3.7.1).
- Splice also vendors Canton sources as `canton/` (`VERSION`
  `3.7.1-SNAPSHOT`, which matches `canton_library_version = "3.7.1"`). The
  separate `canton` checkout is the deployed v3.7.3. For the LF spec and the
  ledger model the patch-level difference should not matter; if it ever
  does, compare against `_refs/splice/canton/`.
- `daml-lf-2.rst`'s version history lists 1.x and `2.dev`. Splice compiles
  with `--target=2.3`. When a mirror decision depends on a feature's LF
  version, check what that section says about the version.
