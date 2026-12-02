module

public import Erdos30Sidon

/-!
# Proofs of the statements in `Challenge.lean`

`h N` is attained by a Sidon set `B ⊆ {1, …, N}`; shifting it down by one gives a Sidon set in
`{0, …, N - 1}`, to which the bounds `sidon_card_le_bfr` and `sidon_card_le_obryant` of
`Erdos30Sidon.Bounds` apply for `N - 1 ≥ 10⁴⁰`.
-/

public section

namespace Erdos30Sidon

open Finset Filter

/-- `h N` is the size of some Sidon set `B ⊆ {1, …, N}`, and `B - 1` is a Sidon set in
`{0, …, N - 1}` of the same size. -/
lemma exists_sidon_shift (N : ℕ) : ∃ C : Finset ℕ, IsSidon (C : Set ℕ) ∧
    C ⊆ range (N - 1 + 1) ∧ C.card = h N := by
  classical
  have hne : ((Finset.Icc 1 N).powerset.filter fun B : Finset ℕ => IsSidon (B : Set ℕ)).Nonempty :=
    ⟨∅, by simp [IsSidon]⟩
  obtain ⟨B, hB, hBeq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  simp only [Finset.mem_filter, Finset.mem_powerset] at hB
  have hh : h N = B.card := by
    rw [h, ← hBeq]
  have h1 : ∀ a ∈ B, 1 ≤ a := fun a ha => (mem_Icc.1 (hB.1 ha)).1
  refine ⟨B.image (· - 1), isSidon_image_sub B 1 hB.2 h1, ?_, ?_⟩
  · intro c hc
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hc
    have := mem_Icc.1 (hB.1 hb)
    rw [mem_range]; omega
  · rw [hh]
    refine card_image_of_injOn fun a ha b hb e => ?_
    have := h1 a ha; have := h1 b hb; have e' : a - 1 = b - 1 := e; omega

theorem balogh_furedi_roy :
    ∀ᶠ N in atTop, (h N : ℝ) ≤ (N : ℝ).sqrt + (0.998 : ℝ) * (N : ℝ) ^ (4⁻¹ : ℝ) := by
  rw [eventually_atTop]
  refine ⟨10 ^ 40 + 1, fun N hN => ?_⟩
  obtain ⟨C, hS, hC, hcard⟩ := exists_sidon_shift N
  have key := sidon_card_le_bfr C (N - 1) hS hC (by omega)
  rw [hcard] at key
  have hle : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
  refine key.trans (add_le_add (Real.sqrt_le_sqrt hle) ?_)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle (by norm_num))
    (by norm_num)

theorem obryant :
    ∀ᶠ N in atTop, (h N : ℝ) ≤ (N : ℝ).sqrt + (0.99703 : ℝ) * (N : ℝ) ^ (4⁻¹ : ℝ) := by
  rw [eventually_atTop]
  refine ⟨10 ^ 40 + 1, fun N hN => ?_⟩
  obtain ⟨C, hS, hC, hcard⟩ := exists_sidon_shift N
  have key := sidon_card_le_obryant C (N - 1) hS hC (by omega)
  rw [hcard] at key
  have hle : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
  refine key.trans (add_le_add (Real.sqrt_le_sqrt hle) ?_)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle (by norm_num))
    (by norm_num)

end Erdos30Sidon
