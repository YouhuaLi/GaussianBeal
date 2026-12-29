# Provenance and verification scope

The edition in this repository is extracted from the 28 December 2026 local proof. It includes the final linked variants. It does not require the original assembly tools, platform credentials, the research checkout or any project binary. The edition excludes the earlier Lean 4.34.1 proof with native evaluation.

## What was selected

The starting point was the checked module `HeleniusEndToEnd`. The extraction read import headers from the original Lean 4.36.0 objects, followed the actual search path including the joined namespace fixes, and located the corresponding sources. The resulting graph has 2,958 project modules. Every local source had the same direct imports as the corresponding object, ignoring Lean's implicit Init imports. That comparison checks module selection. Rebuilding the repository is how to check the source proofs.

* [Source manifest](audit/sources.tsv) gives the module name, hash of the distributed bytes and a historical path relative to the former assembly workspace. Only the first two columns are used by the checker. The third is an origin label.
* [Upstream comparisons](audit/upstream-sources.tsv) records the 1,346 modules matched by name to the preserved upstream registries. Of these, 1,326 have identical hashes and 20 differ. Shortened module names and other local files are listed in the source manifest. Hashes are for reproducibility and do not constitute a signature or an independent review.
* [Original classification statement](audit/route-L.json) includes historical task metadata. Its statement is compared literally with the Lean endpoint, the independent review and the original specification. No task descriptor is used as a Lean premise.

## Contributors and changes

1. [Ed Pegg Jr., The Neglected Gaussian Integers](https://mathpuzzle.com/MAA/15-Gaussian%20Numbers/Gaussians.html) records the example by Fred W. Helenius.
2. [OpenAI/math at d8a83e95](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean) is a source for the spectral inequalities, integer results, tactics and Edwards identities. The port uses results in the [Goldbach proof library](https://github.com/CGandGameEngineLearner/goldbach-proofs). The [adaptation record](audit/adaptations.json) identifies seven derived modules with reduced imports, removed unrelated components or renamed declarations.
3. [Goldbach Gaussian Beal contributors](https://www.goldbach.tech/problems/gaussian-beal/) supplied proofs for many individual cases. The assembly preserves shared lemmas under local names, redirects some imports, separates conflicting declarations, and splits some large finite certificates before rejoining their ranges. The QuarticSevenHigh batches and the QuinticSevenInner covering argument include such changes. Several local solutions are independent of the public proofs for the same statement. The submission IDs recorded in the comparison table are references to the source snapshot.
4. [KleinFull by @rtchou67](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/31495ca4d8d204958b6389e491d05c95d6683c44) supplies the final (3,4,5) exclusion. The [128 original hashes](audit/upstream.json) record the upstream files before assembly. [Namespace diff](audit/namespace.diff) shows how the three adjusted sources and three import bridges use JoinedCase18. The paths in this historical diff describe the two assembly trees. The repository contains the linked versions only.
5. The local development connects those results through [case reduction](src/GBBranches.lean), [the final sixteen fields](src/GBRemaining16.lean), [assembly](src/GaussCases16_Full.lean), [orbit and inventory](src/GBOrbit.lean) and [the endpoint](HeleniusEndToEnd.lean). The two papers have been edited to reflect this repository layout.

## Licensing

[LICENSE](LICENSE) reproduces the upstream Apache 2.0 license. See [NOTICE](NOTICE), the [Goldbach text](audit/GOLDBACH-LICENSE), the [Lean project text](audit/LEAN-LICENSE), and source headers. No separate license is granted here for the manuscripts. Mathlib and its dependencies are obtained by Lake under their own licenses.
