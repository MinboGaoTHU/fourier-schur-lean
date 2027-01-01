# Polynomial packing proof

The eight Lean sources under `Vendor/CslibFrontier/Foundations/` are adapted
from [CslibFrontier, revision ecb640a](https://github.com/cslib-community/cslib-frontier/tree/ecb640a3bf8e210e62b3006eada19b56d81df349/CslibFrontier/Foundations).
The original copyright and author headers remain in each file. See [LICENSE](LICENSE)
and the unmodified upstream [NOTICE](NOTICE). The notice also lists other parts of
the upstream project, which are outside this distribution.

The dependency root is [Tensor/Round.lean](https://github.com/cslib-community/cslib-frontier/blob/ecb640a3bf8e210e62b3006eada19b56d81df349/CslibFrontier/Foundations/LinearAlgebra/Tensor/Round.lean).
Its finite-rank theorem is specialized to the rational field in
[`NineQuarters.nine_quarters`](../FourierSchur/MatrixMultiplication/RationalRank.lean#L328).
The underlying mathematical argument is [R. Pass, *Matrix Multiplication from Polynomial Packings*, §4](https://arxiv.org/abs/2610.28627).

## Adaptation for this project

* All modules use ordinary Lean 4.33.1 imports and the `Vendor.` module prefix. The original `Cslib.Tensor` and `Lagrange` namespaces are preserved. Imports of the CslibFrontier initialization and tactic modules are removed. The dependencies consist of local mathematical definitions and proofs and the project's pinned Mathlib.
* `Tensor/Basic.lean` omits the separate lower bounds, the rank-seven characterization and scalar-restriction appendix. The proofs of the linear reindexing identities now exhibit permutations of finite summands explicitly.
* `Tensor/Degeneration.lean` distributes and normalizes finite sums using Mathlib. `Tensor/Amplify.lean` uses explicit filter cardinality lemmas. `Tensor/Separate.lean` bounds degrees with polynomial and finite-sum inequalities. The conditional rewrites use the Lean 4.33.1 names.
* `Tensor/Round.lean` expands the coercion, logarithm and exponent comparisons using Mathlib. The proof keeps the original rank target for every infinite field.
* `UPSTREAM.sha256` records the digests of unmodified source files relative to the upstream repository. The current files include local adaptations, so their digests differ.
