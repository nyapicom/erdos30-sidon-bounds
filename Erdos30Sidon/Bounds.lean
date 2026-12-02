module

public import Erdos30Sidon.Basic
public import Mathlib

/-!
# Upper bounds for Sidon sets in an interval

Window counting (Erdős–Turán), Lindström's bound, and the method of Balogh, Füredi and Roy with
the constants of Balogh–Füredi–Roy (0.998) and O'Bryant (0.99703).

Written with Claude (Anthropic) in the Aquifer project (2026-12), from the proofs of
`erdos_30.variants.erdos_turan`, `lindstrom`, `balogh_furedi_roy` and `obryant`.
Case (iii) of §4 of Balogh–Füredi–Roy is replaced by a bound on each end block separately.
-/

public section

namespace Erdos30Sidon


/-- The windows: `sidonWindow A m t` is the set of `a ∈ A` with `a < t ≤ a + m`. -/
def sidonWindow (A : Finset ℕ) (m t : ℕ) : Finset ℕ := A.filter fun a => a < t ∧ t ≤ a + m

/-- Each element lies in exactly `m` windows: `Σ_{t < N + m + 1} |W t| = |A| m`. -/
lemma sum_card_sidonWindow (A : Finset ℕ) (N m : ℕ) (hA : A ⊆ Finset.range (N + 1)) :
    ∑ t ∈ Finset.range (N + m + 1), (sidonWindow A m t).card = A.card * m := by
  simp only [sidonWindow, Finset.card_filter]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← Finset.card_filter]
  have haN := Finset.mem_range.1 (hA ha)
  have : (Finset.range (N + m + 1)).filter (fun t => a < t ∧ t ≤ a + m) = Finset.Ioc a (a + m) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    omega
  rw [this, Nat.card_Ioc]
  omega

/-- In a Sidon set, two distinct elements in the same window are determined by their
distances to the window's right end: `Σ_t |W t| (|W t| - 1) ≤ m (m - 1)`. -/
lemma sum_offDiag_sidonWindow (A : Finset ℕ) (N m : ℕ) (hS : IsSidon (A : Set ℕ)) :
    ∑ t ∈ Finset.range (N + m + 1), (sidonWindow A m t).offDiag.card ≤ m * m - m := by
  rw [← Finset.card_sigma]
  have hcard : ((Finset.Icc 1 m).offDiag).card = m * m - m := by
    rw [Finset.offDiag_card, Nat.card_Icc]
    simp
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun x => (x.1 - x.2.1, x.1 - x.2.2)) ?_ ?_
  · rintro ⟨t, a, b⟩ hx
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_offDiag, sidonWindow, Finset.mem_filter,
      Finset.mem_Icc] at hx ⊢
    omega
  · rintro ⟨t, a, b⟩ hx ⟨t', a', b'⟩ hy e
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_offDiag, sidonWindow, Finset.mem_filter] at hx hy
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, ⟨ha, hat, hta⟩, ⟨hb, hbt, htb⟩, hab⟩ := hx
    obtain ⟨-, ⟨ha', hat', hta'⟩, ⟨hb', hbt', htb'⟩, -⟩ := hy
    have hsum : a + b' = a' + b := by omega
    rcases hS a ha a' ha' b' hb' b hb hsum with h | h
    · obtain ⟨rfl, rfl⟩ := h
      obtain rfl : t = t' := by omega
      rfl
    · exact absurd h.1 hab

/-- **Erdős–Turán inequality** (window counting with Cauchy–Schwarz). A Sidon set
`A ⊆ {0, …, N}` with `k` elements satisfies `k² m ≤ (N + m + 1)(k + m)` for every window length
`m ≥ 1`. Use it to bound the size of a Sidon set (B₂ set) by `√N + O(N^{1/4})`, choosing
`m ≈ N^{3/4}`. -/
theorem sidon_window_bound (A : Finset ℕ) (N m : ℕ) (hS : IsSidon (A : Set ℕ))
    (hA : A ⊆ Finset.range (N + 1)) (hm : 1 ≤ m) :
    A.card ^ 2 * m ≤ (N + m + 1) * (A.card + m) := by
  have h1 := sum_card_sidonWindow A N m hA
  have h2 := sum_offDiag_sidonWindow A N m hS
  have hsq : ∑ t ∈ Finset.range (N + m + 1), (sidonWindow A m t).card ^ 2 =
      ∑ t ∈ Finset.range (N + m + 1), (sidonWindow A m t).offDiag.card +
        ∑ t ∈ Finset.range (N + m + 1), (sidonWindow A m t).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.offDiag_card, sq]
    have := Nat.le_mul_self (sidonWindow A m t).card
    omega
  have hcs : (∑ t ∈ Finset.range (N + m + 1), (sidonWindow A m t).card) ^ 2 ≤
      (Finset.range (N + m + 1)).card * ∑ t ∈ Finset.range (N + m + 1), (sidonWindow A m t).card ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [h1, Finset.card_range, hsq, h1] at hcs
  refine le_of_mul_le_mul_right ?_ (show 0 < m by omega)
  calc A.card ^ 2 * m * m = (A.card * m) ^ 2 := by ring
    _ ≤ (N + m + 1) * (_ + A.card * m) := hcs
    _ ≤ (N + m + 1) * (m * m + A.card * m) := Nat.mul_le_mul_left _ (by omega)
    _ = (N + m + 1) * (A.card + m) * m := by ring

/-- The real-number step: `k² m ≤ (N + m + 1)(k + m)` with `m = ⌈N^{3/4}⌉` gives
`k ≤ √N + 5 N^{1/4}`. -/
lemma le_sqrt_add_of_window_bound (N k : ℕ) (hN : 1 ≤ N)
    (h : ∀ m : ℕ, 1 ≤ m → k ^ 2 * m ≤ (N + m + 1) * (k + m)) :
    (k : ℝ) ≤ (N : ℝ).sqrt + 5 * (N : ℝ) ^ (4⁻¹ : ℝ) := by
  set x : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ) with hxdef
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx1 : 1 ≤ x := Real.one_le_rpow hN1 (by norm_num)
  have hx4 : x ^ 4 = N := by
    have := Real.rpow_inv_natCast_pow (n := 4) (Nat.cast_nonneg N) (by norm_num)
    simpa using this
  have hsqrt : (N : ℝ).sqrt = x ^ 2 := by
    rw [← hx4, show x ^ 4 = (x ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  set m := ⌈x ^ 3⌉₊ with hmdef
  have hm1 : x ^ 3 ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < x ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ hx1
  have hmpos : 1 ≤ m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  have hk : (k : ℝ) ^ 2 * m ≤ (N + m + 1) * (k + m) := by exact_mod_cast h m hmpos
  have hm0 : (0 : ℝ) < m := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h3 : (k : ℝ) ^ 2 ≤ (x + 2) * (k + m) := by
    have hNm : (N : ℝ) ≤ x * m := by
      rw [← hx4]; nlinarith
    refine le_of_mul_le_mul_right ?_ hm0
    nlinarith
  have h4 : (k : ℝ) ^ 2 ≤ (x + 2) * (k + x ^ 3 + 1) := by nlinarith
  by_contra hcon
  push Not at hcon
  have hpos : 0 < (k : ℝ) + (x ^ 2 + 5 * x) - x - 2 := by nlinarith
  nlinarith [mul_pos (sub_pos.2 hcon) hpos]

/-- **Erdős–Turán bound for Sidon sets.** A Sidon set (B₂ set) `A ⊆ {0, …, N}` with `N ≥ 1`
has at most `√N + 5 N^{1/4}` elements. Use it for upper bounds on the largest Sidon subset of
an interval, `h(N) ≤ √N + O(N^{1/4})`. -/
theorem sidon_card_le_sqrt_add (A : Finset ℕ) (N : ℕ) (hS : IsSidon (A : Set ℕ))
    (hA : A ⊆ Finset.range (N + 1)) (hN : 1 ≤ N) :
    (A.card : ℝ) ≤ (N : ℝ).sqrt + 5 * (N : ℝ) ^ (4⁻¹ : ℝ) :=
  le_sqrt_add_of_window_bound N A.card hN fun _ hm => sidon_window_bound A N _ hS hA hm

/-- **Translating a Sidon set.** A Sidon set of naturals stays Sidon when all its elements are
shifted down by a constant `c` at most each of them (`A - c`). Use it to move a Sidon set in
`{1, …, N}` (or `{c, …}`) to one starting at `0`. -/
lemma isSidon_image_sub (A : Finset ℕ) (c : ℕ) (hS : IsSidon (A : Set ℕ)) (hc : ∀ a ∈ A, c ≤ a) :
    IsSidon ((A.image fun a => a - c : Finset ℕ) : Set ℕ) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ e
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hi₁ hj₁ hi₂ hj₂
  obtain ⟨a₁, ha₁, rfl⟩ := hi₁
  obtain ⟨b₁, hb₁, rfl⟩ := hj₁
  obtain ⟨a₂, ha₂, rfl⟩ := hi₂
  obtain ⟨b₂, hb₂, rfl⟩ := hj₂
  have := hc a₁ ha₁; have := hc b₁ hb₁; have := hc a₂ ha₂; have := hc b₂ hb₂
  rcases hS a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
  · exact Or.inr ⟨by rw [h1], by rw [h2]⟩

/-- **Erdős–Turán inequality on `{1, …, N}`.** A Sidon set `A ⊆ {1, …, N}` with `k` elements
satisfies `k² m ≤ (N + m)(k + m)` for every window length `m ≥ 1` (the `{0, …, N}` version
`sidon_window_bound` shifted by one). -/
lemma sidon_window_bound_Icc (A : Finset ℕ) (N m : ℕ) (hS : IsSidon (A : Set ℕ))
    (hA : A ⊆ Finset.Icc 1 N) (hm : 1 ≤ m) :
    A.card ^ 2 * m ≤ (N + m) * (A.card + m) := by
  have h1 : ∀ a ∈ A, 1 ≤ a := fun a ha => (Finset.mem_Icc.1 (hA ha)).1
  have hinj : Set.InjOn (fun a => a - 1) (A : Set ℕ) := fun a ha b hb e => by
    have := h1 a ha; have := h1 b hb; simp only at e; omega
  have hcard : (A.image fun a => a - 1).card = A.card := Finset.card_image_of_injOn hinj
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : A = ∅ := by
      ext a; simp only [Finset.notMem_empty, iff_false]; intro ha
      have := Finset.mem_Icc.1 (hA ha); omega
    subst this; simp
  have hsub : (A.image fun a => a - 1) ⊆ Finset.range (N - 1 + 1) := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    have := Finset.mem_Icc.1 (hA ha)
    exact Finset.mem_range.2 (by omega)
  have := Erdos30Sidon.sidon_window_bound _ (N - 1) m (isSidon_image_sub A 1 hS h1) hsub hm
  rw [hcard, show N - 1 + m + 1 = N + m by omega] at this
  exact this

/-- The real-number step of Lindström's bound: if `k² m ≤ (N + m)(k + m)` for all `m ≥ 1`, then
`k ≤ √N + N^{1/4} + 1` (take `m = ⌈N^{3/4}⌉`). -/
lemma le_sqrt_add_rpow_add_one (N k : ℕ) (hN : 1 ≤ N)
    (h : ∀ m : ℕ, 1 ≤ m → k ^ 2 * m ≤ (N + m) * (k + m)) :
    (k : ℝ) ≤ (N : ℝ).sqrt + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  set x : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ) with hxdef
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx1 : 1 ≤ x := Real.one_le_rpow hN1 (by norm_num)
  have hx4 : x ^ 4 = N := by
    have := Real.rpow_inv_natCast_pow (n := 4) (Nat.cast_nonneg N) (by norm_num)
    simpa using this
  have hsqrt : (N : ℝ).sqrt = x ^ 2 := by
    rw [← hx4, show x ^ 4 = (x ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  set m := ⌈x ^ 3⌉₊ with hmdef
  have hm1 : x ^ 3 ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < x ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ hx1
  have hmpos : 1 ≤ m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  have hk : (k : ℝ) ^ 2 * m ≤ (x ^ 4 + m) * (k + m) := by
    rw [hx4]; exact_mod_cast h m hmpos
  set B : ℝ := x ^ 2 + x + 1 with hB
  set d : ℝ := (m : ℝ) - x ^ 3 with hd
  have hmd : (m : ℝ) = x ^ 3 + d := by rw [hd]; ring
  have hd0 : 0 ≤ d := by rw [hd]; linarith
  have hd1 : d < 1 := by rw [hd]; linarith
  -- step 2: m B² ≥ (N + m)(B + m)
  have hf : (x ^ 4 + m) * (B + m) ≤ m * B ^ 2 := by
    have e : (m : ℝ) * B ^ 2 - (x ^ 4 + m) * (B + m) = x ^ 5 + d * (2 * x ^ 2 + x) - d ^ 2 := by
      rw [hmd, hB]; ring
    have : d ^ 2 ≤ d * (2 * x ^ 2 + x) := by nlinarith
    nlinarith [pow_pos (show (0 : ℝ) < x by linarith) 5]
  -- step 3
  by_contra hcon
  push Not at hcon
  have hkB : 0 < (k : ℝ) - B := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have h3 : (m : ℝ) * (k + B) ≤ x ^ 4 + m := by
    have : ((k : ℝ) - B) * (m * (k + B) - (x ^ 4 + m)) ≤ 0 := by nlinarith
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hkB (sub_pos.2 hc)]
  have h4 : 2 * x ^ 3 * B ≤ (m : ℝ) * (k + B) := by nlinarith
  have h5 : x ^ 4 + x ^ 3 + 1 < 2 * x ^ 3 * B := by
    rw [hB]; nlinarith [pow_pos (show (0 : ℝ) < x by linarith) 5, pow_pos (show (0 : ℝ) < x by linarith) 4]
  linarith

/-- **Lindström's bound for Sidon sets** (1969). A Sidon set (B₂ set) `A ⊆ {1, …, N}` has at
most `√N + N^{1/4} + 1` elements, for every `N`. Use it for the explicit upper bound
`h(N) ≤ N^{1/2} + N^{1/4} + 1` on the largest Sidon subset of `{1, …, N}`. -/
theorem sidon_card_le_sqrt_add_rpow_add_one (A : Finset ℕ) (N : ℕ) (hS : IsSidon (A : Set ℕ))
    (hA : A ⊆ Finset.Icc 1 N) :
    (A.card : ℝ) ≤ (N : ℝ).sqrt + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : A = ∅ := by simpa using hA
    subst this
    simp only [Finset.card_empty, CharP.cast_eq_zero]
    positivity
  exact le_sqrt_add_rpow_add_one N A.card hN fun m hm => sidon_window_bound_Icc A N m hS hA hm

/-! ### Balogh–Füredi–Roy and O'Bryant: `h(N) ≤ √N + 0.99703 N^{1/4}` for large `N`

For Erdős 30 `variants.balogh_furedi_roy` (constant 0.998) and `variants.obryant` (the same
argument with tighter constants reaches O'Bryant's 0.99703), after
Balogh–Füredi–Roy (Amer. Math. Monthly 130 (2023), arXiv:2103.15850), with their case (iii)
replaced by a bound on each of the four end blocks of windows. Two ingredients, each reusable:
the variance of the window counts (`sum_sq_card_sidonWindow_sub_le`, `sidon_window_blocks`) and
Lindström's count of the pairs of order `≤ ℓ` with slack for long pairs (`sidon_lindstrom_slack`).
-/

section BFR

open Finset

-- ### Windows

/-- In a Sidon set, the window counts satisfy `Σ_t |W t|² ≤ k m + m (m - 1)`. -/
lemma sum_sq_card_sidonWindow (A : Finset ℕ) (N m : ℕ) (hS : IsSidon (A : Set ℕ))
    (hA : A ⊆ range (N + 1)) :
    ∑ t ∈ range (N + m + 1), (sidonWindow A m t).card ^ 2 ≤ A.card * m + (m * m - m) := by
  have h1 := sum_card_sidonWindow A N m hA
  have h2 := sum_offDiag_sidonWindow A N m hS
  have hsq : ∑ t ∈ range (N + m + 1), (sidonWindow A m t).card ^ 2 =
      ∑ t ∈ range (N + m + 1), (sidonWindow A m t).offDiag.card +
        ∑ t ∈ range (N + m + 1), (sidonWindow A m t).card := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [offDiag_card, sq]
    have := Nat.le_mul_self (sidonWindow A m t).card
    omega
  omega

/-- **Variance of the window counts.** For a Sidon set `A ⊆ {0, …, N}`, any set `T` of windows and
any real `c`: `Σ_{t∈T} (|W t| - c)² ≤ k m + m² - 2 c k m + c² (N + m + 1)`. -/
lemma sum_sq_card_sidonWindow_sub_le (A : Finset ℕ) (N m : ℕ) (hS : IsSidon (A : Set ℕ))
    (hA : A ⊆ range (N + 1)) (T : Finset ℕ) (hT : T ⊆ range (N + m + 1)) (c : ℝ) :
    ∑ t ∈ T, (((sidonWindow A m t).card : ℝ) - c) ^ 2 ≤
      A.card * m + m * m - 2 * c * A.card * m + c ^ 2 * (N + m + 1) := by
  have h1 := sum_card_sidonWindow A N m hA
  have h2 := sum_sq_card_sidonWindow A N m hS hA
  have h1' : ∑ t ∈ range (N + m + 1), ((sidonWindow A m t).card : ℝ) = A.card * m := by
    exact_mod_cast h1
  have h2' : ∑ t ∈ range (N + m + 1), ((sidonWindow A m t).card : ℝ) ^ 2 ≤ A.card * m + m * m := by
    have : ((A.card * m + (m * m - m) : ℕ) : ℝ) ≤ A.card * m + m * m := by
      push_cast [Nat.cast_sub (Nat.le_mul_self m)]
      have : (0 : ℝ) ≤ m := by positivity
      linarith
    exact le_trans (by exact_mod_cast h2) this
  calc ∑ t ∈ T, (((sidonWindow A m t).card : ℝ) - c) ^ 2
      ≤ ∑ t ∈ range (N + m + 1), (((sidonWindow A m t).card : ℝ) - c) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hT fun _ _ _ => sq_nonneg _
    _ = ∑ t ∈ range (N + m + 1), ((sidonWindow A m t).card : ℝ) ^ 2 -
          2 * c * ∑ t ∈ range (N + m + 1), ((sidonWindow A m t).card : ℝ) +
          c ^ 2 * (N + m + 1) := by
        have e : ∀ t, (((sidonWindow A m t).card : ℝ) - c) ^ 2 =
            ((sidonWindow A m t).card : ℝ) ^ 2 - 2 * c * (sidonWindow A m t).card + c ^ 2 :=
          fun t => by ring
        simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range,
          nsmul_eq_mul]
        push_cast
        ring
    _ ≤ _ := by rw [h1']; linarith

/-- A window ending at `t ≤ m` contains every element below `t`. -/
lemma sidonWindow_of_le (A : Finset ℕ) (m t : ℕ) (ht : t ≤ m) :
    sidonWindow A m t = A.filter (· < t) := by
  ext a
  simp only [sidonWindow, mem_filter]
  constructor
  · rintro ⟨ha, h, -⟩
    exact ⟨ha, h⟩
  · rintro ⟨ha, h⟩
    exact ⟨ha, h, by omega⟩

/-- A window ending past `N` contains every element of `A ⊆ {0, …, N}` from `t - m` on. -/
lemma sidonWindow_of_gt (A : Finset ℕ) (N m t : ℕ) (hA : A ⊆ range (N + 1)) (ht : N < t) :
    sidonWindow A m t = A.filter (t - m ≤ ·) := by
  ext a
  simp only [sidonWindow, mem_filter]
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨ha, by omega⟩
  · rintro ⟨ha, h⟩
    have := mem_range.1 (hA ha)
    exact ⟨ha, by omega⟩

/-- If `y ≤ r`, then `((c - r)⁺)² ≤ (y - c)²`. -/
lemma max_sub_sq_le_of_le {y r c : ℝ} (h : y ≤ r) : max 0 (c - r) ^ 2 ≤ (y - c) ^ 2 := by
  rcases le_total 0 (c - r) with h' | h'
  · rw [max_eq_right h']; nlinarith
  · rw [max_eq_left h']; simpa using sq_nonneg (y - c)

/-- If `R ≤ y`, then `((R - c)⁺)² ≤ (y - c)²`. -/
lemma max_sub_sq_le_of_ge {y R c : ℝ} (h : R ≤ y) : max 0 (R - c) ^ 2 ≤ (y - c) ^ 2 := by
  rcases le_total 0 (R - c) with h' | h'
  · rw [max_eq_right h']; nlinarith
  · rw [max_eq_left h']; simpa using sq_nonneg (y - c)

/-- A sum over `B` of terms `≥ v` is at least `|B| v` (real-valued). -/
lemma card_mul_le_sum_of_le {B : Finset ℕ} {g : ℕ → ℝ} {v : ℝ} (h : ∀ t ∈ B, v ≤ g t) :
    (B.card : ℝ) * v ≤ ∑ t ∈ B, g t := by
  simpa [nsmul_eq_mul] using card_nsmul_le_sum B g v h

/-- **Four end blocks of windows.** With `r₁ = #{a < s}`, `R₁ = #{a < m - s}`,
`r₂ = #{a ≥ N + 1 - s}`, `R₂ = #{a ≥ N + s + 1 - m}`, the windows in the four end blocks of
length `s` give `s ((c - r₁)⁺² + (R₁ - c)⁺² + (c - r₂)⁺² + (R₂ - c)⁺²) ≤ km + m² - 2ckm + c²(N+m+1)`. -/
lemma sidon_window_blocks (A : Finset ℕ) (N m s : ℕ) (hS : IsSidon (A : Set ℕ))
    (hA : A ⊆ range (N + 1)) (hs : 2 * s < m) (hm : m ≤ N) (c : ℝ) :
    (s : ℝ) * (max 0 (c - (A.filter (· < s)).card) ^ 2 +
        max 0 (((A.filter (· < m - s)).card : ℝ) - c) ^ 2 +
        max 0 (c - (A.filter (N + 1 - s ≤ ·)).card) ^ 2 +
        max 0 (((A.filter (N + s + 1 - m ≤ ·)).card : ℝ) - c) ^ 2) ≤
      A.card * m + m * m - 2 * c * A.card * m + c ^ 2 * (N + m + 1) := by
  set g : ℕ → ℝ := fun t => (((sidonWindow A m t).card : ℝ) - c) ^ 2
  have b1 : (s : ℝ) * max 0 (c - (A.filter (· < s)).card) ^ 2 ≤ ∑ t ∈ Icc 1 s, g t := by
    have := card_mul_le_sum_of_le (B := Icc 1 s) (g := g) (v := max 0 (c - (A.filter (· < s)).card) ^ 2)
      fun t ht => by
        have ht := mem_Icc.1 ht
        refine max_sub_sq_le_of_le ?_
        rw [sidonWindow_of_le A m t (by omega)]
        exact_mod_cast card_le_card (monotone_filter_right A fun a _ (h : a < t) => by omega)
    simpa using this
  have b2 : (s : ℝ) * max 0 (((A.filter (· < m - s)).card : ℝ) - c) ^ 2 ≤
      ∑ t ∈ Ico (m - s) m, g t := by
    have := card_mul_le_sum_of_le (B := Ico (m - s) m) (g := g)
      (v := max 0 (((A.filter (· < m - s)).card : ℝ) - c) ^ 2) fun t ht => by
        have ht := mem_Ico.1 ht
        refine max_sub_sq_le_of_ge ?_
        rw [sidonWindow_of_le A m t (by omega)]
        exact_mod_cast card_le_card (monotone_filter_right A fun a _ (h : a < m - s) => by omega)
    rwa [Nat.card_Ico, show m - (m - s) = s by omega] at this
  have b3 : (s : ℝ) * max 0 (((A.filter (N + s + 1 - m ≤ ·)).card : ℝ) - c) ^ 2 ≤
      ∑ t ∈ Ioc N (N + s), g t := by
    have := card_mul_le_sum_of_le (B := Ioc N (N + s)) (g := g)
      (v := max 0 (((A.filter (N + s + 1 - m ≤ ·)).card : ℝ) - c) ^ 2) fun t ht => by
        have ht := mem_Ioc.1 ht
        refine max_sub_sq_le_of_ge ?_
        rw [sidonWindow_of_gt A N m t hA (by omega)]
        exact_mod_cast card_le_card
          (monotone_filter_right A fun a _ (h : N + s + 1 - m ≤ a) => by omega)
    rwa [Nat.card_Ioc, show N + s - N = s by omega] at this
  have b4 : (s : ℝ) * max 0 (c - (A.filter (N + 1 - s ≤ ·)).card) ^ 2 ≤
      ∑ t ∈ Ioc (N + m - s) (N + m), g t := by
    have := card_mul_le_sum_of_le (B := Ioc (N + m - s) (N + m)) (g := g)
      (v := max 0 (c - (A.filter (N + 1 - s ≤ ·)).card) ^ 2) fun t ht => by
        have ht := mem_Ioc.1 ht
        refine max_sub_sq_le_of_le ?_
        rw [sidonWindow_of_gt A N m t hA (by omega)]
        exact_mod_cast card_le_card (monotone_filter_right A fun a _ (h : t - m ≤ a) => by omega)
    rwa [Nat.card_Ioc, show N + m - (N + m - s) = s by omega] at this
  have d12 : Disjoint (Icc 1 s) (Ico (m - s) m) := by
    rw [disjoint_left]; intro t h1 h2; simp only [mem_Icc, mem_Ico] at h1 h2; omega
  have d3 : Disjoint (Icc 1 s ∪ Ico (m - s) m) (Ioc N (N + s)) := by
    rw [disjoint_left]; intro t h1 h2; simp only [mem_union, mem_Icc, mem_Ico, mem_Ioc] at h1 h2
    omega
  have d4 : Disjoint (Icc 1 s ∪ Ico (m - s) m ∪ Ioc N (N + s)) (Ioc (N + m - s) (N + m)) := by
    rw [disjoint_left]; intro t h1 h2
    simp only [mem_union, mem_Icc, mem_Ico, mem_Ioc] at h1 h2
    omega
  have hT : Icc 1 s ∪ Ico (m - s) m ∪ Ioc N (N + s) ∪ Ioc (N + m - s) (N + m) ⊆
      range (N + m + 1) := by
    intro t ht; simp only [mem_union, mem_Icc, mem_Ico, mem_Ioc] at ht; rw [mem_range]; omega
  have hsum := sum_sq_card_sidonWindow_sub_le A N m hS hA _ hT c
  rw [sum_union d4, sum_union d3, sum_union d12] at hsum
  simp only [g] at b1 b2 b3 b4
  rw [mul_add, mul_add, mul_add]
  linarith

-- ### Lindström's argument with slack

/-- `n` distinct positive integers have sum at least `1 + 2 + ⋯ + n`:
`n (n + 1) ≤ 2 Σ x`. -/
lemma card_mul_succ_le_two_mul_sum (S : Finset ℕ) (hS : ∀ x ∈ S, 1 ≤ x) :
    S.card * (S.card + 1) ≤ 2 * ∑ x ∈ S, x := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hs := ih fun x hx => hS x (Finset.mem_insert_of_mem hx)
    have h1 : 1 ≤ a := hS a (Finset.mem_insert_self a s)
    have hsub : s ⊆ Finset.Icc 1 (a - 1) := fun x hx => by
      have := hlt x hx
      have := hS x (Finset.mem_insert_of_mem hx)
      rw [Finset.mem_Icc]; omega
    have hc : s.card ≤ a - 1 := by
      simpa using Finset.card_le_card hsub
    have hca : s.card + 1 ≤ a := by omega
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    nlinarith



/-- A set of `D` distinct positive integers has sum `≥ D(D+1)/2 + Σ (d - D)⁺`. -/
lemma card_mul_succ_add_le_sum (S : Finset ℕ) (hS : ∀ d ∈ S, 1 ≤ d) :
    S.card * (S.card + 1) + 2 * ∑ d ∈ S, (d - S.card) ≤ 2 * ∑ d ∈ S, d := by
  classical
  set D := S.card with hD
  have hex : ∑ d ∈ S, (d - D) = ∑ d ∈ S.filter (D < ·), (d - D) := by
    rw [← sum_filter_add_sum_filter_not S (D < ·), sum_eq_zero (s := S.filter (¬ D < ·)) ?_,
      add_zero]
    intro d hd
    have := (mem_filter.1 hd).2
    omega
  have hbig : ∑ d ∈ S.filter (D < ·), d =
      ∑ d ∈ S.filter (D < ·), (d - D) + (S.filter (D < ·)).card * D := by
    rw [card_eq_sum_ones, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun d hd => ?_
    have := (mem_filter.1 hd).2
    omega
  have hsmall := card_mul_succ_le_two_mul_sum (S.filter (¬ D < ·))
    fun x hx => hS x (mem_filter.1 hx).1
  have hcard := card_filter_add_card_filter_not (s := S) (D < ·)
  have hsplit := sum_filter_add_sum_filter_not S (D < ·) (fun d => d)
  rw [hex, ← hsplit, hbig]
  set L := (S.filter (D < ·)).card
  set L' := (S.filter (¬ D < ·)).card
  have hLL : L ≤ L * L := Nat.le_mul_self L
  have : D * (D + 1) ≤ L' * (L' + 1) + 2 * (L * D) := by
    have hDL : D = L + L' := hcard.symm
    rw [hDL]; nlinarith
  omega

/-- The index orderPairs `(i, j)` with `i < j < k` and `j ≤ i + ℓ`. -/
def orderPairs (k ℓ : ℕ) : Finset (ℕ × ℕ) :=
  (range k ×ˢ range k).filter fun p => p.1 < p.2 ∧ p.2 ≤ p.1 + ℓ

/-- Sums over the orderPairs, by the difference `d = j - i ∈ [1, ℓ]`. -/
lemma sum_orderPairs_eq {M : Type*} [AddCommMonoid M] (k ℓ : ℕ) (g : ℕ × ℕ → M) :
    ∑ p ∈ orderPairs k ℓ, g p = ∑ d ∈ Icc 1 ℓ, ∑ i ∈ range (k - d), g (i, i + d) := by
  rw [← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.2 - p.1) (t := Icc 1 ℓ)]
  · refine sum_congr rfl fun d hd => ?_
    have hd := mem_Icc.1 hd
    refine sum_nbij' (fun p => p.1) (fun i => (i, i + d)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [orderPairs, mem_filter, mem_product, mem_range] at hp ⊢
      omega
    · intro i hi
      simp only [orderPairs, mem_filter, mem_product, mem_range] at hi ⊢
      omega
    · intro p hp
      simp only [orderPairs, mem_filter, mem_product, mem_range] at hp
      ext <;> simp; omega
    · intro i _; rfl
    · intro p hp
      simp only [orderPairs, mem_filter, mem_product, mem_range] at hp
      congr 1
      ext <;> simp; omega
  · intro p hp
    simp only [orderPairs, mem_filter, mem_product, mem_range, mem_Icc] at hp ⊢
    omega

/-- `2 Σ_{d=1}^{ℓ} (k - d) + ℓ(ℓ+1) = 2ℓk` for `ℓ ≤ k`. -/
lemma two_mul_sum_Icc_sub (k ℓ : ℕ) (hℓ : ℓ ≤ k) :
    2 * ∑ d ∈ Icc 1 ℓ, (k - d) + ℓ * (ℓ + 1) = 2 * ℓ * k := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have ih' := ih (by omega)
    rw [sum_Icc_succ_top (by omega), mul_add]
    have h3 : k - (ℓ + 1) + (ℓ + 1) = k := Nat.sub_add_cancel hℓ
    nlinarith

/-- Gauss: `2 Σ_{d=1}^{ℓ} d = ℓ(ℓ+1)`. -/
lemma two_mul_sum_Icc_id (ℓ : ℕ) : 2 * ∑ d ∈ Icc 1 ℓ, d = ℓ * (ℓ + 1) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [sum_Icc_succ_top (by omega), mul_add, ih]
    ring

/-- There are `ℓ k - ℓ(ℓ+1)/2` orderPairs of order at most `ℓ ≤ k`. -/
lemma card_orderPairs (k ℓ : ℕ) (hℓ : ℓ ≤ k) : 2 * (orderPairs k ℓ).card + ℓ * (ℓ + 1) = 2 * ℓ * k := by
  rw [card_eq_sum_ones, sum_orderPairs_eq]
  simp only [sum_const, card_range, smul_eq_mul, mul_one]
  exact two_mul_sum_Icc_sub k ℓ hℓ

/-- Telescoping with step `d`: `Σ_{i<n} (f (i + d) - f i) = Σ_{j<d} (f (n + j) - f j)`. -/
lemma sum_range_sub_shift (f : ℕ → ℕ) (hf : Monotone f) (n d : ℕ) :
    ∑ i ∈ range n, (f (i + d) - f i) = ∑ j ∈ range d, (f (n + j) - f j) := by
  have h1 : ∀ i, f (i + d) - f i = ∑ j ∈ range d, (f (i + j + 1) - f (i + j)) := fun i => by
    have := sum_range_tsub (f := fun j => f (i + j)) (fun a b hab => hf (by omega)) d
    simpa [add_assoc] using this.symm
  have h2 : ∀ j, f (n + j) - f j = ∑ i ∈ range n, (f (i + j + 1) - f (i + j)) := fun j => by
    have := sum_range_tsub (f := fun i => f (i + j)) (fun a b hab => hf (by omega)) n
    simpa [add_right_comm _ 1 j, add_comm j n] using this.symm
  simp only [h1, h2]
  exact sum_comm

/-- Telescoping: for monotone `f`, the differences over the orderPairs of order `≤ ℓ` sum to at most
`ℓ(ℓ+1)/2 · (f (k-1) - f 0)`. -/
lemma sum_orderPairs_sub_le (f : ℕ → ℕ) (hf : Monotone f) (k ℓ : ℕ) :
    2 * ∑ p ∈ orderPairs k ℓ, (f p.2 - f p.1) ≤ ℓ * (ℓ + 1) * (f (k - 1) - f 0) := by
  rw [sum_orderPairs_eq]
  have hd : ∀ d ∈ Icc 1 ℓ, ∑ i ∈ range (k - d), (f (i + d) - f i) ≤ d * (f (k - 1) - f 0) := by
    intro d _
    rw [sum_range_sub_shift f hf]
    by_cases hdk : d ≤ k
    · calc ∑ j ∈ range d, (f (k - d + j) - f j) ≤ ∑ j ∈ range d, (f (k - 1) - f 0) :=
            sum_le_sum fun j hj => by
              have := mem_range.1 hj
              exact tsub_le_tsub (hf (by omega)) (hf (Nat.zero_le _))
        _ = d * (f (k - 1) - f 0) := by simp
    · rw [Nat.sub_eq_zero_of_le (by omega)]
      simp
  calc 2 * ∑ d ∈ Icc 1 ℓ, ∑ i ∈ range (k - d), (f (i + d) - f i)
      ≤ 2 * ∑ d ∈ Icc 1 ℓ, d * (f (k - 1) - f 0) := Nat.mul_le_mul_left _ (sum_le_sum hd)
    _ = ℓ * (ℓ + 1) * (f (k - 1) - f 0) := by
      rw [← sum_mul, ← mul_assoc, two_mul_sum_Icc_id]

/-- **Lindström's inequality with slack.** For a strictly increasing Sidon sequence
`f 0 < … < f (k-1)`: `D(D+1) + 2 Σ_pairs (f j - f i - ℓk)⁺ ≤ ℓ(ℓ+1)(f (k-1) - f 0)`, `D = |orderPairs|`. -/
lemma lindstrom_slack_seq (f : ℕ → ℕ) (hf : StrictMono f) (k ℓ : ℕ) (hℓ : ℓ ≤ k)
    (hSid : ∀ i j i' j', i < k → j < k → i' < k → j' < k → f i + f j = f i' + f j' →
      (i = i' ∧ j = j') ∨ (i = j' ∧ j = i')) :
    (orderPairs k ℓ).card * ((orderPairs k ℓ).card + 1) +
        2 * ∑ p ∈ orderPairs k ℓ, (f p.2 - f p.1 - ℓ * k) ≤ ℓ * (ℓ + 1) * (f (k - 1) - f 0) := by
  have hmem : ∀ p ∈ orderPairs k ℓ, p.1 < p.2 ∧ p.2 < k := fun p hp => by
    simp only [orderPairs, mem_filter, mem_product, mem_range] at hp; omega
  have hinj : Set.InjOn (fun p : ℕ × ℕ => f p.2 - f p.1) (orderPairs k ℓ) := by
    intro p hp q hq e
    obtain ⟨hp1, hp2⟩ := hmem p hp
    obtain ⟨hq1, hq2⟩ := hmem q hq
    have fp := hf hp1
    have fq := hf hq1
    simp only at e
    have hsum : f p.2 + f q.1 = f q.2 + f p.1 := by omega
    rcases hSid p.2 q.1 q.2 p.1 hp2 (by omega) hq2 (by omega) hsum with h | h
    · exact Prod.ext h.2.symm h.1
    · omega
  set S := (orderPairs k ℓ).image fun p : ℕ × ℕ => f p.2 - f p.1
  have hcard : S.card = (orderPairs k ℓ).card := card_image_of_injOn hinj
  have hpos : ∀ d ∈ S, 1 ≤ d := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hd
    have := hf (hmem p hp).1
    omega
  have key := card_mul_succ_add_le_sum S hpos
  rw [hcard, sum_image hinj, sum_image hinj] at key
  have hD : (orderPairs k ℓ).card ≤ ℓ * k := by
    have := card_orderPairs k ℓ hℓ; nlinarith
  have hle : ∑ p ∈ orderPairs k ℓ, (f p.2 - f p.1 - ℓ * k) ≤
      ∑ p ∈ orderPairs k ℓ, (f p.2 - f p.1 - (orderPairs k ℓ).card) :=
    sum_le_sum fun p _ => by omega
  have := sum_orderPairs_sub_le f hf.monotone k ℓ
  omega

/-- The orderPairs `(i, j)` of order `≤ ℓ` with `i < r ≤ R ≤ j` number at least `q²/2`,
`q = (min(r, ℓ + r - R, k - R))⁺`. -/
lemma card_long_orderPairs (k ℓ r R : ℕ) (hrR : r ≤ R) (hRk : R ≤ k) :
    (max 0 (min (min (r : ℝ) (ℓ + r - R)) (k - R))) ^ 2 ≤
      2 * ((orderPairs k ℓ).filter fun p => p.1 < r ∧ R ≤ p.2).card := by
  set q := min (min r (ℓ + r - R)) (k - R) with hq
  have hqr : q ≤ r := le_trans (min_le_left _ _) (min_le_left _ _)
  have hqℓ : 0 < q → q + R ≤ ℓ + r := by
    have : q ≤ ℓ + r - R := le_trans (min_le_left _ _) (min_le_right _ _)
    intro hq0
    omega
  have hqk : q + R ≤ k := by
    have : q ≤ k - R := min_le_right _ _
    omega
  have hval : max 0 (min (min (r : ℝ) (ℓ + r - R)) (k - R)) = q := by
    by_cases h : R ≤ ℓ + r
    · have e : ((ℓ + r - R : ℕ) : ℝ) = ℓ + r - R := by push_cast [h]; ring
      have e2 : ((k - R : ℕ) : ℝ) = k - R := by push_cast [hRk]; ring
      have h' : (R : ℝ) ≤ ℓ + r := by exact_mod_cast h
      have hRk' : (R : ℝ) ≤ k := by exact_mod_cast hRk
      rw [hq, Nat.cast_min, Nat.cast_min, e, e2, max_eq_right]
      exact le_min (le_min (by positivity) (by linarith)) (by linarith)
    · have : q = 0 := by omega
      rw [this, Nat.cast_zero, max_eq_left]
      have : (ℓ : ℝ) + r - R < 0 := by
        have : ((ℓ + r : ℕ) : ℝ) < R := by exact_mod_cast (not_le.1 h)
        push_cast at this; linarith
      exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) this.le)
  rw [hval]
  have htri : 2 * ((range q).sigma fun t => range (t + 1)).card = q * (q + 1) := by
    rw [card_sigma]
    simp only [card_range]
    induction q with
    | zero => simp
    | succ n ih => rw [sum_range_succ, mul_add, ih]; ring
  have hinj : ((range q).sigma fun t => range (t + 1)).card ≤
      ((orderPairs k ℓ).filter fun p => p.1 < r ∧ R ≤ p.2).card := by
    refine card_le_card_of_injOn (fun x => (r - q + x.1, R + x.2)) ?_ ?_
    · rintro ⟨t, u⟩ hx
      simp only [coe_sigma, Set.mem_sigma_iff, coe_range, Set.mem_Iio] at hx
      simp only [coe_filter, orderPairs, mem_filter, mem_product, mem_range, Set.mem_ofPred_eq]
      have := hqℓ (by omega)
      omega
    · rintro ⟨t, u⟩ hx ⟨t', u'⟩ hy e
      simp only [coe_sigma, Set.mem_sigma_iff, coe_range, Set.mem_Iio] at hx hy
      simp only [Prod.mk.injEq] at e
      have : t = t' := by omega
      subst this
      have : u = u' := by omega
      subst this
      rfl
  have : (q : ℝ) ^ 2 ≤ q * (q + 1) := by nlinarith
  calc (q : ℝ) ^ 2 ≤ q * (q + 1) := this
    _ = ((q * (q + 1) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((2 * ((orderPairs k ℓ).filter fun p => p.1 < r ∧ R ≤ p.2).card : ℕ) : ℝ) := by
        exact_mod_cast (htri ▸ Nat.mul_le_mul_left 2 hinj)
    _ = _ := by push_cast; ring

/-- A finite set of naturals, listed in increasing order and continued past its end. -/
lemma exists_strictMono_enum (A : Finset ℕ) (N : ℕ) (hA : A ⊆ range (N + 1)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i < A.card, f i ∈ A) ∧ A = (range A.card).image f ∧
      f (A.card - 1) - f 0 ≤ N := by
  set k := A.card
  let e := A.orderEmbOfFin rfl
  let f : ℕ → ℕ := fun i => if h : i < k then e ⟨i, h⟩ else N + 1 + i
  have hfA : ∀ i (h : i < k), f i ∈ A := fun i h => by
    simp only [f, h, ↓reduceDIte]; exact A.orderEmbOfFin_mem rfl _
  have hfN : ∀ i (h : i < k), f i ≤ N := fun i h => by
    have := mem_range.1 (hA (hfA i h)); omega
  have hf : StrictMono f := by
    intro i j hij
    by_cases hj : j < k
    · have hi : i < k := by omega
      simp only [f, hi, hj, ↓reduceDIte]
      exact e.strictMono (Fin.mk_lt_mk.2 hij)
    · simp only [f, hj, ↓reduceDIte]
      by_cases hi : i < k
      · simp only [hi, ↓reduceDIte]; have := hfN i hi; simp only [f, hi, ↓reduceDIte] at this; omega
      · simp only [hi, ↓reduceDIte]; omega
  refine ⟨f, hf, fun i h => hfA i h, ?_, ?_⟩
  · symm
    refine eq_of_subset_of_card_le ?_ ?_
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
      exact hfA i (mem_range.1 hi)
    · rw [card_image_of_injective _ hf.injective, card_range]
  · by_cases hk : k = 0
    · rw [hk]; simp
    · have := hfN (k - 1) (by omega); omega

/-- For an increasing sequence, the indices `i < k` with `f i` in a down-set form a prefix. -/
lemma lt_card_filter_iff (f : ℕ → ℕ) (hf : StrictMono f) (k : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (hP : ∀ x y, x ≤ y → P y → P x) (i : ℕ) (hi : i < k) :
    P (f i) ↔ i < ((range k).filter fun j => P (f j)).card := by
  constructor
  · intro h
    have : range (i + 1) ⊆ (range k).filter fun j => P (f j) := by
      intro j hj
      have := mem_range.1 hj
      exact mem_filter.2 ⟨mem_range.2 (by omega), hP _ _ (hf.monotone (by omega)) h⟩
    have := card_le_card this
    rw [card_range] at this
    omega
  · intro h
    by_contra hn
    have : ((range k).filter fun j => P (f j)) ⊆ range i := by
      intro j hj
      obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
      by_contra hji
      exact hn (hP _ _ (hf.monotone (by simp at hji; omega)) hj2)
    have := card_le_card this
    rw [card_range] at this
    omega

/-- For an increasing sequence, the indices `i < k` with `f i` in an up-set form a suffix. -/
lemma sub_card_filter_le_iff (f : ℕ → ℕ) (hf : StrictMono f) (k : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (hP : ∀ x y, x ≤ y → P x → P y) (i : ℕ) (hi : i < k) :
    P (f i) ↔ k - ((range k).filter fun j => P (f j)).card ≤ i := by
  constructor
  · intro h
    have : Ico i k ⊆ (range k).filter fun j => P (f j) := by
      intro j hj
      have := mem_Ico.1 hj
      exact mem_filter.2 ⟨mem_range.2 (by omega), hP _ _ (hf.monotone (by omega)) h⟩
    have := card_le_card this
    rw [Nat.card_Ico] at this
    omega
  · intro h
    by_contra hn
    have : ((range k).filter fun j => P (f j)) ⊆ Ico (i + 1) k := by
      intro j hj
      obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
      rw [mem_Ico]
      refine ⟨?_, mem_range.1 hj1⟩
      by_contra hji
      exact hn (hP _ _ (hf.monotone (by omega)) hj2)
    have := card_le_card this
    rw [Nat.card_Ico] at this
    omega

/-- Counting `A ∩ P` through an increasing enumeration `f` of `A`. -/
lemma card_filter_image (A : Finset ℕ) (f : ℕ → ℕ) (hf : StrictMono f)
    (hAf : A = (range A.card).image f) (P : ℕ → Prop) [DecidablePred P] :
    (A.filter P).card = ((range A.card).filter fun j => P (f j)).card := by
  conv_lhs => rw [hAf]
  rw [filter_image, card_image_of_injective _ hf.injective]

/-- **Lindström with long orderPairs** for a Sidon set `A ⊆ {0, …, N}`. -/
lemma sidon_lindstrom_slack (A : Finset ℕ) (N ℓ m s : ℕ) (hS : IsSidon (A : Set ℕ))
    (hA : A ⊆ range (N + 1)) (hℓ : ℓ ≤ A.card) (hgap : ℓ * A.card + 2 * s ≤ m) (hmN : 2 * m ≤ N)
    (r₁ R₁ r₂ R₂ : ℕ) (hr₁ : (A.filter (· < s)).card = r₁) (hR₁ : (A.filter (· < m - s)).card = R₁)
    (hr₂ : (A.filter (N + 1 - s ≤ ·)).card = r₂) (hR₂ : (A.filter (N + s + 1 - m ≤ ·)).card = R₂) :
    ((ℓ : ℝ) * A.card - ℓ * (ℓ + 1) / 2) * ((ℓ : ℝ) * A.card - ℓ * (ℓ + 1) / 2 + 1) +
        (max 0 (min (min (r₁ : ℝ) (ℓ + r₁ - R₁)) (A.card - R₁)) ^ 2 +
          max 0 (min (min (r₂ : ℝ) (ℓ + r₂ - R₂)) (A.card - R₂)) ^ 2) * (m - 2 * s - ℓ * A.card) ≤
      N * ℓ * (ℓ + 1) := by
  obtain ⟨f, hf, hfA, hAf, hspan⟩ := exists_strictMono_enum A N hA
  set K := A.card with hK
  have er₁ : ∀ i < K, f i < s ↔ i < r₁ := fun i hi => by
    rw [← hr₁, card_filter_image A f hf hAf]
    exact lt_card_filter_iff f hf K (· < s) (fun x y hxy hy => by omega) i hi
  have eR₁ : ∀ i < K, f i < m - s ↔ i < R₁ := fun i hi => by
    rw [← hR₁, card_filter_image A f hf hAf]
    exact lt_card_filter_iff f hf K (· < m - s) (fun x y hxy hy => by omega) i hi
  have er₂ : ∀ i < K, N + 1 - s ≤ f i ↔ K - r₂ ≤ i := fun i hi => by
    rw [← hr₂, card_filter_image A f hf hAf]
    exact sub_card_filter_le_iff f hf K (N + 1 - s ≤ ·) (fun x y hxy hx => by omega) i hi
  have eR₂ : ∀ i < K, N + s + 1 - m ≤ f i ↔ K - R₂ ≤ i := fun i hi => by
    rw [← hR₂, card_filter_image A f hf hAf]
    exact sub_card_filter_le_iff f hf K (N + s + 1 - m ≤ ·) (fun x y hxy hx => by omega) i hi
  have hr₁R₁ : r₁ ≤ R₁ := by
    rw [← hr₁, ← hR₁]; exact card_le_card (monotone_filter_right A fun a _ (h : a < s) => by omega)
  have hR₁K : R₁ ≤ K := by rw [← hR₁]; exact card_filter_le _ _
  have hr₂R₂ : r₂ ≤ R₂ := by
    rw [← hr₂, ← hR₂]
    exact card_le_card (monotone_filter_right A fun a _ (h : N + 1 - s ≤ a) => by omega)
  have hR₂K : R₂ ≤ K := by rw [← hR₂]; exact card_filter_le _ _
  have hSid : ∀ i j i' j', i < K → j < K → i' < K → j' < K → f i + f j = f i' + f j' →
      (i = i' ∧ j = j') ∨ (i = j' ∧ j = i') := by
    intro i j i' j' hi hj hi' hj' e
    rcases hS (f i) (hfA i hi) (f i') (hfA i' hi') (f j) (hfA j hj) (f j') (hfA j' hj') e with
      h | h
    · exact Or.inl ⟨hf.injective h.1, hf.injective h.2⟩
    · exact Or.inr ⟨hf.injective h.1, hf.injective h.2⟩
  have hseq := lindstrom_slack_seq f hf K ℓ hℓ hSid
  have hcardP := card_orderPairs K ℓ hℓ
  have cL := card_long_orderPairs K ℓ r₁ R₁ hr₁R₁ hR₁K
  have cR := card_long_orderPairs K ℓ (K - R₂) (K - r₂) (by omega) (by omega)
  have hq₂ : max 0 (min (min ((K - R₂ : ℕ) : ℝ) (ℓ + (K - R₂ : ℕ) - (K - r₂ : ℕ)))
      (K - (K - r₂ : ℕ))) = max 0 (min (min (r₂ : ℝ) (ℓ + r₂ - R₂)) (K - R₂)) := by
    have e1 : ((K - R₂ : ℕ) : ℝ) = K - R₂ := by push_cast [hR₂K]; ring
    have e2 : ((K - r₂ : ℕ) : ℝ) = K - r₂ := by push_cast [le_trans hr₂R₂ hR₂K]; ring
    rw [e1, e2, show (ℓ : ℝ) + (K - R₂) - (K - r₂) = ℓ + r₂ - R₂ by ring,
      show (K : ℝ) - (K - r₂) = r₂ by ring, min_comm (min _ _) (r₂ : ℝ),
      min_comm ((K : ℝ) - R₂), ← min_assoc]
  rw [hq₂] at cR
  set P := orderPairs K ℓ
  set G := m - 2 * s - ℓ * K
  have hweight : ∀ p ∈ P, ((if p.1 < r₁ ∧ R₁ ≤ p.2 then 1 else 0) +
      (if p.1 < K - R₂ ∧ K - r₂ ≤ p.2 then 1 else 0)) * G ≤ f p.2 - f p.1 - ℓ * K := by
    intro p hp
    simp only [P, orderPairs, mem_filter, mem_product, mem_range] at hp
    obtain ⟨⟨h1, h2⟩, h12, -⟩ := hp
    have hlt := hf h12
    have a1 := er₁ p.1 h1
    have a2 := eR₁ p.2 h2
    have a3 := er₂ p.2 h2
    have a4 := eR₂ p.1 h1
    split_ifs with c1 c2 c2 <;> omega
  have hLR : ((P.filter fun p => p.1 < r₁ ∧ R₁ ≤ p.2).card +
      (P.filter fun p => p.1 < K - R₂ ∧ K - r₂ ≤ p.2).card) * G ≤
      ∑ p ∈ P, (f p.2 - f p.1 - ℓ * K) := by
    rw [card_filter, card_filter, ← sum_add_distrib, sum_mul]
    exact sum_le_sum hweight
  -- to the reals
  have hG : (G : ℝ) = m - 2 * s - ℓ * K := by
    simp only [G]
    rw [Nat.cast_sub (by omega : ℓ * K ≤ m - 2 * s), Nat.cast_sub (by omega : 2 * s ≤ m)]
    push_cast; ring
  have hD : ((P.card : ℕ) : ℝ) = ℓ * K - ℓ * (ℓ + 1) / 2 := by
    have : ((2 * P.card + ℓ * (ℓ + 1) : ℕ) : ℝ) = ((2 * ℓ * K : ℕ) : ℝ) := by rw [hcardP]
    push_cast at this
    linarith
  have hseq' : ((P.card : ℕ) : ℝ) * (P.card + 1) + 2 * ((∑ p ∈ P, (f p.2 - f p.1 - ℓ * K) : ℕ) : ℝ)
      ≤ ℓ * (ℓ + 1) * N := by
    have : ℓ * (ℓ + 1) * (f (K - 1) - f 0) ≤ ℓ * (ℓ + 1) * N := Nat.mul_le_mul_left _ hspan
    exact_mod_cast hseq.trans this
  have hLR' : (((P.filter fun p => p.1 < r₁ ∧ R₁ ≤ p.2).card : ℕ) +
      ((P.filter fun p => p.1 < K - R₂ ∧ K - r₂ ≤ p.2).card : ℕ) : ℝ) * (G : ℝ) ≤
      ((∑ p ∈ P, (f p.2 - f p.1 - ℓ * K) : ℕ) : ℝ) := by
    exact_mod_cast hLR
  have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg _
  rw [hD] at hseq'
  rw [hG] at hLR' hG0
  have hq := mul_le_mul_of_nonneg_right (add_le_add cL cR) hG0
  linarith

-- ### The real-number step and the theorem

/-- Real step 1: the window inequality with `k > x² + 0.99703 x` leaves little room for the end
blocks: `U ≤ 0.15 x²`. -/
lemma bfr_real_window (x k m s U : ℝ) (hx : 10 ^ 10 ≤ x) (hm : x ^ 3 ≤ m) (hm' : m ≤ x ^ 3 + 1)
    (hs : x ^ 3 / 25 - 1 ≤ s) (hk : x ^ 2 + 99703 / 100000 * x < k)
    (hW : s * U ≤ k * m + m * m - 2 * x * k * m + x ^ 2 * (x ^ 4 + m + 1)) :
    U ≤ 3 / 20 * x ^ 2 := by
  have hx1 : 1 ≤ x := by linarith
  have hT : (1 - 2 * x) * k + m + x ^ 2 ≤ -x ^ 3 + 297 / 50000 * x ^ 2 + x + 1 := by nlinarith
  have hB : -x ^ 3 + 297 / 50000 * x ^ 2 + x + 1 ≤ 0 := by nlinarith
  have hm0 : 0 ≤ m := by nlinarith
  have hR : k * m + m * m - 2 * x * k * m + x ^ 2 * (x ^ 4 + m + 1) ≤
      297 / 50000 * x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 := by
    have e : k * m + m * m - 2 * x * k * m + x ^ 2 * (x ^ 4 + m + 1) =
        m * ((1 - 2 * x) * k + m + x ^ 2) + x ^ 6 + x ^ 2 := by ring
    have h1 : m * ((1 - 2 * x) * k + m + x ^ 2) ≤ m * (-x ^ 3 + 297 / 50000 * x ^ 2 + x + 1) :=
      mul_le_mul_of_nonneg_left hT hm0
    have h2 : m * (-x ^ 3 + 297 / 50000 * x ^ 2 + x + 1) ≤ x ^ 3 * (-x ^ 3 + 297 / 50000 * x ^ 2 + x + 1) :=
      mul_le_mul_of_nonpos_right hm hB
    nlinarith
  by_contra hU
  push Not at hU
  have hs0 : 0 ≤ x ^ 3 / 25 - 1 := by nlinarith
  have h3 : (x ^ 3 / 25 - 1) * (3 / 20 * x ^ 2) ≤ s * U :=
    mul_le_mul hs hU.le (by positivity) (by linarith)
  have hx4 : 10 ^ 10 * x ^ 4 ≤ x ^ 5 := by
    have : 0 ≤ x ^ 4 := by positivity
    nlinarith
  have hx3 : x ^ 3 ≤ x ^ 4 := by nlinarith [pow_le_pow_right₀ hx1 (show 3 ≤ 4 by norm_num)]
  have hx2 : x ^ 2 ≤ x ^ 3 := by nlinarith [pow_le_pow_right₀ hx1 (show 2 ≤ 3 by norm_num)]
  nlinarith

/-- `q ≥ ℓ - (x - r)⁺ - (R - x)⁺` for the long-pair parameter `q = (min(r, ℓ + r - R, k - R))⁺`. -/
lemma bfr_q_ge (x k l r R : ℝ) (hl : l ≤ x) (hk : x + l ≤ k) :
    l - max 0 (x - r) - max 0 (R - x) ≤ max 0 (min (min r (l + r - R)) (k - R)) := by
  have h1 := le_max_right 0 (x - r)
  have h2 := le_max_right 0 (R - x)
  have h3 := le_max_left 0 (x - r)
  have h4 := le_max_left 0 (R - x)
  refine le_max_of_le_right (le_min (le_min ?_ ?_) ?_) <;> linarith

/-- Core of real step 2: `Q₁ ≥ ℓ - a - b`, `Q₂ ≥ ℓ - c - d`, `a² + b² + c² + d² ≤ 0.105 x²` give
`Q₁² + Q₂² ≥ 0.42 x²`. -/
lemma bfr_real_long_pairs_core (x l a b c d Q₁ Q₂ : ℝ) (hx : 10 ^ 10 ≤ x)
    (hl : 17 * x / 20 - 1 ≤ l) (q1 : l - a - b ≤ Q₁) (q2 : l - c - d ≤ Q₂)
    (hU : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ 3 / 20 * x ^ 2) :
    21 / 50 * x ^ 2 ≤ Q₁ ^ 2 + Q₂ ^ 2 := by
  have hsum : (a + b + c + d) ^ 2 ≤ 4 * (3 / 20 * x ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
      sq_nonneg (b - d), sq_nonneg (c - d)]
  have hx0 : 0 ≤ x := by linarith
  have he : a + b + c + d ≤ 31 / 40 * x := by
    by_contra h
    push Not at h
    have h0 : 0 ≤ 31 / 40 * x := by linarith
    have := mul_lt_mul'' h h h0 h0
    nlinarith
  have hq : 23 / 25 * x ≤ Q₁ + Q₂ := by linarith
  have h2 : (23 / 25 * x) ^ 2 ≤ (Q₁ + Q₂) ^ 2 := by
    have : 0 ≤ 23 / 25 * x := by linarith
    exact pow_le_pow_left₀ this hq 2
  nlinarith [sq_nonneg (Q₁ - Q₂)]

/-- Real step 2: with `U ≤ 0.15 x²`, the long orderPairs give `q₁² + q₂² ≥ 0.42 x²`. -/
lemma bfr_real_long_pairs (x k l r₁ R₁ r₂ R₂ : ℝ) (hx : 10 ^ 10 ≤ x)
    (hl : 17 * x / 20 - 1 ≤ l) (hl' : l ≤ 17 * x / 20) (hk : x ^ 2 ≤ k)
    (hU : max 0 (x - r₁) ^ 2 + max 0 (R₁ - x) ^ 2 + max 0 (x - r₂) ^ 2 + max 0 (R₂ - x) ^ 2 ≤
      3 / 20 * x ^ 2) :
    21 / 50 * x ^ 2 ≤ max 0 (min (min r₁ (l + r₁ - R₁)) (k - R₁)) ^ 2 +
      max 0 (min (min r₂ (l + r₂ - R₂)) (k - R₂)) ^ 2 := by
  have hxl : l ≤ x := by linarith
  have hxk : x + l ≤ k := by nlinarith
  exact bfr_real_long_pairs_core x l _ _ _ _ _ _ hx hl (bfr_q_ge x k l r₁ R₁ hxl hxk) (bfr_q_ge x k l r₂ R₂ hxl hxk) hU

/-- Real step 3: the long orderPairs are long, `m - 2s - ℓk ≥ 0.069 x³`. -/
lemma bfr_real_gap (x k m s l : ℝ) (hx : 10 ^ 10 ≤ x) (hm : x ^ 3 ≤ m) (hs' : s ≤ x ^ 3 / 25)
    (hl' : l ≤ 17 * x / 20) (hk0 : 0 ≤ k) (hk : k ≤ x ^ 2 + 5 * x) :
    69 / 1000 * x ^ 3 ≤ m - 2 * s - l * k := by
  have hlk : l * k ≤ 17 * x / 20 * (x ^ 2 + 5 * x) := mul_le_mul hl' hk hk0 (by positivity)
  have hx1 : 1 ≤ x := by linarith
  have hx2 : x ^ 2 ≤ x ^ 3 / 2000 := by nlinarith
  have hx3 : x ≤ x ^ 2 := by nlinarith
  nlinarith

/-- Real step 4: Lindström's count at `k > x² + 0.99703 x` leaves `x⁴ ℓ(ℓ+1) - D(D+1) ≤ 0.024 x⁵`. -/
lemma bfr_real_lindstrom (x k l : ℝ) (hx : 10 ^ 10 ≤ x) (hl : 17 * x / 20 - 1 ≤ l)
    (hl' : l ≤ 17 * x / 20) (hk : x ^ 2 + 99703 / 100000 * x < k) :
    x ^ 4 * l * (l + 1) - (l * k - l * (l + 1) / 2) * (l * k - l * (l + 1) / 2 + 1) ≤
      24 / 1000 * x ^ 5 := by
  set y := 99703 / 100000 * x - (l + 1) / 2 with hy
  have hl0 : 0 ≤ l := by linarith
  have hy0 : 572 / 1000 * x - 1 / 2 ≤ y := by rw [hy]; linarith
  have hD0 : l * (x ^ 2 + y) ≤ l * k - l * (l + 1) / 2 := by
    have : l * (x ^ 2 + 99703 / 100000 * x) ≤ l * k := mul_le_mul_of_nonneg_left hk.le hl0
    rw [hy]; nlinarith
  have hD0' : 0 ≤ l * (x ^ 2 + y) := by
    have : 0 ≤ y := by nlinarith
    positivity
  have hDD : (l * (x ^ 2 + y)) ^ 2 ≤
      (l * k - l * (l + 1) / 2) * (l * k - l * (l + 1) / 2 + 1) := by nlinarith
  have hly : 9724 / 10000 * x ^ 2 - 2 * x ≤ 2 * l * y := by nlinarith
  have hmain : x ^ 4 * l * (l + 1) - (l * (x ^ 2 + y)) ^ 2 ≤ l * x ^ 2 * (x ^ 2 - 2 * l * y) := by
    have : 0 ≤ l * (l * y ^ 2) := by positivity
    rw [hy] at this ⊢; nlinarith
  have hx1 : 1 ≤ x := by linarith
  have h5 : l * x ^ 2 * (x ^ 2 - 2 * l * y) ≤ 17 * x / 20 * x ^ 2 * (276 / 10000 * x ^ 2 + 2 * x) := by
    have hb : x ^ 2 - 2 * l * y ≤ 276 / 10000 * x ^ 2 + 2 * x := by linarith
    have hb0 : 0 ≤ 276 / 10000 * x ^ 2 + 2 * x := by positivity
    calc l * x ^ 2 * (x ^ 2 - 2 * l * y) ≤ l * x ^ 2 * (276 / 10000 * x ^ 2 + 2 * x) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ 17 * x / 20 * x ^ 2 * (276 / 10000 * x ^ 2 + 2 * x) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl' (by positivity)) hb0
  have hx4 : 10 ^ 10 * x ^ 4 ≤ x ^ 5 := by
    have : 0 ≤ x ^ 4 := by positivity
    nlinarith
  nlinarith

/-- **The real-number step of Balogh–Füredi–Roy.** `x = N^{1/4}`, `m ≈ x³`, `s ≈ x³/25`,
`ℓ ≈ 17x/20`, `c = x`; the window inequality (`hW`) and Lindström with long orderPairs (`hP`) force
`k ≤ x² + 0.99703 x` (O'Bryant's constant; the constants have slack down to about 0.9965). -/
lemma bfr_real (x k m s l r₁ R₁ r₂ R₂ : ℝ) (hx : 10 ^ 10 ≤ x)
    (hm : x ^ 3 ≤ m) (hm' : m ≤ x ^ 3 + 1) (hs : x ^ 3 / 25 - 1 ≤ s) (hs' : s ≤ x ^ 3 / 25)
    (hl : 17 * x / 20 - 1 ≤ l) (hl' : l ≤ 17 * x / 20) (hk0 : 0 ≤ k) (hk : k ≤ x ^ 2 + 5 * x)
    (hW : s * (max 0 (x - r₁) ^ 2 + max 0 (R₁ - x) ^ 2 + max 0 (x - r₂) ^ 2 + max 0 (R₂ - x) ^ 2) ≤
      k * m + m * m - 2 * x * k * m + x ^ 2 * (x ^ 4 + m + 1))
    (hP : (l * k - l * (l + 1) / 2) * (l * k - l * (l + 1) / 2 + 1) +
        (max 0 (min (min r₁ (l + r₁ - R₁)) (k - R₁)) ^ 2 +
          max 0 (min (min r₂ (l + r₂ - R₂)) (k - R₂)) ^ 2) * (m - 2 * s - l * k) ≤
      x ^ 4 * l * (l + 1)) :
    k ≤ x ^ 2 + 0.99703 * x := by
  by_contra hcon
  have hk' : x ^ 2 + 99703 / 100000 * x < k := by norm_num at hcon ⊢; linarith
  have hU := bfr_real_window x k m s _ hx hm hm' hs hk' hW
  have hQ := bfr_real_long_pairs x k l r₁ R₁ r₂ R₂ hx hl hl' (by nlinarith) hU
  have hG := bfr_real_gap x k m s l hx hm hs' hl' hk0 hk
  have hL := bfr_real_lindstrom x k l hx hl hl' hk'
  have hx5 : 0 < x ^ 5 := by positivity
  have : 21 / 50 * x ^ 2 * (69 / 1000 * x ^ 3) ≤
      (max 0 (min (min r₁ (l + r₁ - R₁)) (k - R₁)) ^ 2 +
        max 0 (min (min r₂ (l + r₂ - R₂)) (k - R₂)) ^ 2) * (m - 2 * s - l * k) :=
    mul_le_mul hQ hG (by positivity) (by positivity)
  have e : 21 / 50 * x ^ 2 * (69 / 1000 * x ^ 3) = 1449 / 50000 * x ^ 5 := by ring
  linarith

/-- **O'Bryant's bound for Sidon sets** (2022), by the method of Balogh–Füredi–Roy. A Sidon set
(B₂ set) `A ⊆ {0, …, N}` with `N ≥ 10⁴⁰` has at most `√N + 0.99703 N^{1/4}` elements. -/
theorem sidon_card_le_obryant (A : Finset ℕ) (N : ℕ) (hS : IsSidon (A : Set ℕ))
    (hA : A ⊆ range (N + 1)) (hN : 10 ^ 40 ≤ N) :
    (A.card : ℝ) ≤ (N : ℝ).sqrt + (0.99703 : ℝ) * (N : ℝ) ^ (4⁻¹ : ℝ) := by
  set k := A.card
  set x : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ) with hxdef
  have hx4 : x ^ 4 = N := by
    have := Real.rpow_inv_natCast_pow (n := 4) (Nat.cast_nonneg N) (by norm_num)
    simpa using this
  have hx0 : 0 ≤ x := by positivity
  have hsqrt : (N : ℝ).sqrt = x ^ 2 := by
    rw [← hx4, show x ^ 4 = (x ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hx : 10 ^ 10 ≤ x := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hx0 ?_
    rw [hx4]
    have : ((10 ^ 40 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    norm_num at this ⊢
    linarith
  rw [hsqrt]
  by_cases hsmall : (k : ℝ) ≤ x ^ 2 + 0.99703 * x
  · exact hsmall
  push Not at hsmall
  have hk5 : (k : ℝ) ≤ x ^ 2 + 5 * x := by
    have := sidon_card_le_sqrt_add A N hS hA (by omega)
    rwa [hsqrt] at this
  have hx3 : 0 ≤ x ^ 3 := by positivity
  set m := ⌈x ^ 3⌉₊ with hmdef
  set s := ⌊x ^ 3 / 25⌋₊ with hsdef
  set ℓ := ⌊17 * x / 20⌋₊ with hℓdef
  have hm : x ^ 3 ≤ m := Nat.le_ceil _
  have hm' : (m : ℝ) < x ^ 3 + 1 := Nat.ceil_lt_add_one hx3
  have hs : x ^ 3 / 25 - 1 ≤ s := by
    have := Nat.lt_floor_add_one (x ^ 3 / 25); linarith
  have hs' : (s : ℝ) ≤ x ^ 3 / 25 := Nat.floor_le (by positivity)
  have hl : 17 * x / 20 - 1 ≤ ℓ := by
    have := Nat.lt_floor_add_one (17 * x / 20); linarith
  have hl' : (ℓ : ℝ) ≤ 17 * x / 20 := Nat.floor_le (by positivity)
  have hx1 : 1 ≤ x := by linarith
  have hxx : x ≤ x ^ 2 := by nlinarith
  have hxxx : x ^ 2 ≤ x ^ 3 := by nlinarith
  have hx34 : 2 * x ^ 3 + 2 ≤ x ^ 4 := by nlinarith
  have hG := bfr_real_gap x k m s ℓ hx hm hs' hl' (by positivity) hk5
  have hgap : ℓ * k + 2 * s ≤ m := by
    have : (ℓ : ℝ) * k + 2 * s ≤ m := by nlinarith
    exact_mod_cast this
  have hℓk : ℓ ≤ k := by
    have : (ℓ : ℝ) ≤ k := by nlinarith
    exact_mod_cast this
  have hmN : 2 * m ≤ N := by
    have : (2 * m : ℝ) ≤ N := by rw [← hx4]; linarith
    exact_mod_cast this
  have hs2 : 2 * s < m := by
    have : (2 * s : ℝ) < m := by nlinarith
    exact_mod_cast this
  have hW := sidon_window_blocks A N m s hS hA hs2 (by omega) x
  have hP := sidon_lindstrom_slack A N ℓ m s hS hA hℓk hgap hmN _ _ _ _ rfl rfl rfl rfl
  rw [← hx4] at hW hP
  exact bfr_real x k m s ℓ _ _ _ _ hx hm hm'.le hs hs' hl hl' (by positivity) hk5 hW hP

/-- **Balogh–Füredi–Roy bound for Sidon sets** (2023). A Sidon set (B₂ set) `A ⊆ {0, …, N}` with
`N ≥ 10⁴⁰` has at most `√N + 0.998 N^{1/4}` elements (a corollary of `sidon_card_le_obryant`). -/
theorem sidon_card_le_bfr (A : Finset ℕ) (N : ℕ) (hS : IsSidon (A : Set ℕ))
    (hA : A ⊆ range (N + 1)) (hN : 10 ^ 40 ≤ N) :
    (A.card : ℝ) ≤ (N : ℝ).sqrt + (0.998 : ℝ) * (N : ℝ) ^ (4⁻¹ : ℝ) := by
  refine (sidon_card_le_obryant A N hS hA hN).trans ?_
  gcongr
  norm_num

end BFR

end Erdos30Sidon
