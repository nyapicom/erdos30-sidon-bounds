module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Erdős Problem 30: upper bounds for the largest Sidon set in `{1, …, N}`

`h N` is the largest size of a Sidon subset of `{1, …, N}` (`IsSidon`, `h` below).
Erdős and Turán showed `h N ≤ √N + O(N^{1/4})` and asked whether `h N = √N + O(1)` or even
`√N + O(N^ε)` (erdosproblems.com/30). This file states two published improvements of the
constant in front of `N^{1/4}`:

* `balogh_furedi_roy`: `h N ≤ √N + 0.998 N^{1/4}` for all sufficiently large `N`
  (J. Balogh, Z. Füredi, S. Roy, *An upper bound on the size of Sidon sets*,
  Amer. Math. Monthly 130 (2023), arXiv:2103.15850);
* `obryant`: `h N ≤ √N + 0.99703 N^{1/4}` for all sufficiently large `N`
  (K. O'Bryant, *On the size of finite Sidon sets*, arXiv:2207.07800, 2022).

The statements are those of `Erdos30.erdos_30.variants.balogh_furedi_roy` and
`Erdos30.erdos_30.variants.obryant` in google-deepmind/formal-conjectures, with that repository's
`IsSidon` and `Finset.maxSidonSubsetCard` specialised to `ℕ` and spelled out below.
-/

@[expose] public section

namespace Erdos30Sidon

/-- A set `A ⊆ ℕ` is a *Sidon set* (a `B₂` set) if all pairwise sums of its elements are distinct
apart from the coincidences forced by commutativity: `i₁ + i₂ = j₁ + j₂` with all four in `A`
implies `{i₁, i₂} = {j₁, j₂}`. -/
def IsSidon (A : Set ℕ) : Prop :=
  ∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

open Classical in
/-- `h N` is the largest size of a Sidon subset of `{1, …, N}`. -/
noncomputable def h (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).powerset.filter fun B : Finset ℕ => IsSidon (B : Set ℕ)).sup Finset.card

open Filter

/-- **Balogh–Füredi–Roy (2023).** `h N ≤ √N + 0.998 N^{1/4}` for all sufficiently large `N`. -/
theorem balogh_furedi_roy :
    ∀ᶠ N in atTop, (h N : ℝ) ≤ (N : ℝ).sqrt + (0.998 : ℝ) * (N : ℝ) ^ (4⁻¹ : ℝ) := by
  sorry

/-- **O'Bryant (2022).** `h N ≤ √N + 0.99703 N^{1/4}` for all sufficiently large `N`. -/
theorem obryant :
    ∀ᶠ N in atTop, (h N : ℝ) ≤ (N : ℝ).sqrt + (0.99703 : ℝ) * (N : ℝ) ^ (4⁻¹ : ℝ) := by
  sorry

end Erdos30Sidon
