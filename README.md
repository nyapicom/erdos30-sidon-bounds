# Upper bounds for Sidon sets (Erdős Problem 30)

[![CI](https://github.com/nyapicom/erdos30-sidon-bounds/actions/workflows/ci.yml/badge.svg)](https://github.com/nyapicom/erdos30-sidon-bounds/actions/workflows/ci.yml)

Lean 4 + Mathlib proofs of two published upper bounds for `h(N)`, the largest size of a Sidon
subset of `{1, …, N}`:

| Lean | Statement | Source |
|---|---|---|
| `Erdos30Sidon.balogh_furedi_roy` | `h N ≤ √N + 0.998 N^{1/4}` for all large `N` | Balogh, Füredi, Roy, *Amer. Math. Monthly* 130 (2023), [arXiv:2103.15850](https://arxiv.org/abs/2103.15850) |
| `Erdos30Sidon.obryant` | `h N ≤ √N + 0.99703 N^{1/4}` for all large `N` | O'Bryant, [arXiv:2207.07800](https://arxiv.org/abs/2207.07800) (2022) |

The statements are those of `erdos_30.variants.balogh_furedi_roy` and `erdos_30.variants.obryant`
in [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/30.lean),
with that repository's `IsSidon` and `Finset.maxSidonSubsetCard` specialised to `ℕ` and spelled
out in `Challenge.lean` so that the statement depends on Mathlib only.

## Files

- `Challenge.lean`: the definitions (`IsSidon`, `h`) and the two statements, with `sorry`.
- `Solution.lean`: the same statements, proved.
- `Erdos30Sidon/Bounds.lean`: the proof development: the Erdős–Turán window inequality,
  Lindström's bound `√N + N^{1/4} + 1`, and the Balogh–Füredi–Roy method (variance of the window
  counts on four end blocks, Lindström's count of differences with slack, and the real-number
  estimates) for both constants.
- `comparator.json`: the declarations that `lake comparator` checks between Challenge and Solution.
- `formalization.yaml`: provenance, sources, automation and fidelity notes.

## Proof outline

Let `A ⊆ {0, …, N}` be Sidon with `k = |A| = x² + θx`, `x = N^{1/4}`, and suppose `θ > 0.998`
(resp. `0.99703`).

1. Windows `W t = {a ∈ A : a < t ≤ a + m}`, `m = ⌈x³⌉`: `Σ |W t| = km` and, by the Sidon
   property, `Σ |W t|² ≤ km + m(m - 1)`. Hence the window counts on the four end blocks of length
   `s = ⌊x³/25⌋` cannot deviate much from `x`.
2. Lindström's count: the `D = ℓk - ℓ(ℓ+1)/2` pairs of order at most `ℓ = ⌊17x/20⌋` have distinct
   differences whose sum telescopes to at most `N ℓ(ℓ+1)/2`, with slack for the long pairs that
   start in a left end block and end past it (and symmetrically on the right).
3. Step 1 forces many long pairs, step 2 forbids them; the real-number estimates give a
   contradiction for `N ≥ 10⁴⁰`.

The case analysis of §4 of Balogh–Füredi–Roy is replaced by bounding each end block separately.

## Provenance

Written by Claude Opus 5.5 (Anthropic), as an agent in Claude Code, while dogfooding Aquifer,
a store of Lean-verified results for AI provers; the repository is maintained by nyapicom.
See `formalization.yaml` for details. No human has reviewed the proof mathematically; Lean's kernel
checks it, and Comparator checks that the solution proves exactly the statements of
`Challenge.lean` with the standard axioms only.

## Building

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh   # Linux with bubblewrap
```

Lean `v4.36.0`, Mathlib `v4.36.0`. The layout and checks come from
[PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate). Submission form:
https://submit.palomar-registry.org/

## License

Apache-2.0 (see `LICENSE`).
