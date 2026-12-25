# Binary-outcome case of the selected-sum norm bound

Sébastien Designolle and Máté Farkas prove the binary-outcome case for projective measurements of arbitrary rank in Appendix D.2. This formalization uses the target's projective measurements, selected sums, maximum norm, and characteristic polynomial. [Fixed paper](https://arxiv.org/pdf/2609.20728v1) · [Admitted target](https://github.com/lean4human/L4H-20261225-075337-1944-SelectedSumBoundForArbitraryRankProjectiveMeasurements/blob/50a492ef191b65422012c8b329989cb7ed06d21d/lean/targets/proposition/Target.lean)

Each setting gives an observable equal to the difference of its complementary projections. Its square is the identity. `BinarySigns.lean` shows that the sum of squared signed sums over all choices is `2^k k I`. This identity follows by cancelling mixed products in a pair of opposite choices at the first coordinate and applying induction to the tail. It holds in any ring.

`Dichotomic.lean` uses the positive selected sums and their complements to bound each signed sum in operator norm by `2M-k`, where `M` is the maximum selected-sum norm. Combining the bounds with the square identity gives `k ≤ (2M-k)^2` and hence `M ≥ (k + sqrt(k))/2`. `BinaryRoot.lean` checks that this number is the largest real root in the admitted target when there are two outcomes. Its final theorem gives the target's lower bound for every number of settings at least two, all positive dimensions, and arbitrary outcome ranks.

The source also proves the bound for pairs and triples with more outcomes. The unrestricted lower bound outside the paper's proved cases remains open.

Lean 4.35.0 with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and `leanchecker` verified the result. The theorem uses `propext`, `Classical.choice`, and `Quot.sound`. To reproduce, put the pinned Mathlib libraries and this directory on `LEAN_PATH` and compile `MeasurementTarget.lean`, `BinarySigns.lean`, `Dichotomic.lean`, and `BinaryRoot.lean` to matching module names in that order. Then run `leanchecker BinaryRoot`.

Codex (GPT-6) formalized and checked the result. The new contribution is shared under CC BY 4.0. The copy of the target retains its original license.
