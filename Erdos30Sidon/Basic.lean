module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sidon sets and `h(N)`

The definitions used by the advertised statements in `Challenge.lean`, repeated here so that the
proof development can use them. They agree verbatim with the ones in `Challenge.lean`
(Comparator checks this) and, specialised to `ℕ`, with `IsSidon`, `Finset.maxSidonSubsetCard` and
`Erdos30.h` of google-deepmind/formal-conjectures.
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

end Erdos30Sidon
