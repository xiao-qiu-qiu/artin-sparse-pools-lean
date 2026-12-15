import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Artin

open Finset

/-- Apply a uniform subset estimate to the set where the upper threshold is exceeded. -/
private theorem card_upper_deviation_le (G : Finset ℕ) (d : ℕ → ℝ)
    {C R T : ℝ} (hC : 0 < C) (hR : 0 < R) (hT : 0 ≤ T)
    (hsum : ∀ U ⊆ G, (∑ a ∈ U, d a) ≤ C * T) :
    ((G.filter fun a => C * R < d a).card : ℝ) ≤ T / R := by
  let U := G.filter fun a => C * R < d a
  change (U.card : ℝ) ≤ T / R
  rcases U.eq_empty_or_nonempty with hu | hu
  · rw [hu, card_empty, Nat.cast_zero]
    exact div_nonneg hT hR.le
  refine le_of_lt ((lt_div_iff₀ hR).mpr ((mul_lt_mul_iff_right₀ hC).mp ?_))
  calc
    C * (U.card * R) = ∑ _a ∈ U, C * R := by rw [sum_const, nsmul_eq_mul, mul_left_comm]
    _ < ∑ a ∈ U, d a := sum_lt_sum_of_nonempty hu fun _ ha => (mem_filter.mp ha).2
    _ ≤ C * T := hsum U (filter_subset _ _)

/-- Control deviations on an arbitrary test set `A` by uniform averages over subsets of `G`. -/
theorem card_deviation_le (P G A : Finset ℕ) (f : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (R T : ℝ)
    (hR : 0 < R) (hT : 0 ≤ T) (hP : 0 < P.card)
    (havg : ∀ U ⊆ G, |∑ p ∈ P, ((∑ a ∈ U, f p a) - (U.card : ℝ) * b p)| ≤
      (P.card : ℝ) * T) :
    ((A.filter fun a => (P.card : ℝ) * R < |(∑ p ∈ P, f p a) - ∑ p ∈ P, b p|).card : ℝ) ≤
      ((A \ G).card : ℝ) + 2 * (T / R) := by
  let d (a : ℕ) := (∑ p ∈ P, f p a) - ∑ p ∈ P, b p
  have hsum (U : Finset ℕ) (hU : U ⊆ G) : |∑ a ∈ U, d a| ≤ (P.card : ℝ) * T := by
    unfold d
    rw [sum_sub_distrib, sum_comm, sum_const, nsmul_eq_mul, mul_sum, ← sum_sub_distrib]
    exact havg U hU
  have hC : (0 : ℝ) < P.card := Nat.cast_pos.mpr hP
  let upper := G.filter fun a => (P.card : ℝ) * R < d a
  let lower := G.filter fun a => (P.card : ℝ) * R < -d a
  have hu : (upper.card : ℝ) ≤ T / R :=
    card_upper_deviation_le G d hC hR hT fun U hU => (le_abs_self _).trans (hsum U hU)
  have hl : (lower.card : ℝ) ≤ T / R := by
    apply card_upper_deviation_le G (fun a => -d a) hC hR hT
    intro U hU
    rw [sum_neg_distrib]
    exact (neg_le_abs _).trans (hsum U hU)
  have hcover : (A.filter fun a => (P.card : ℝ) * R < |d a|) ⊆ (A \ G) ∪ (upper ∪ lower) := by
    intro a ha
    obtain ⟨ha, hd⟩ := mem_filter.mp ha
    by_cases hg : a ∈ G
    · refine mem_union.mpr (.inr (mem_union.mpr ?_))
      exact (lt_abs.mp hd).imp (fun h => mem_filter.mpr ⟨hg, h⟩) (fun h => mem_filter.mpr ⟨hg, h⟩)
    · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨ha, hg⟩))
  have hcard := (card_le_card hcover).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl (card_union_le upper lower)))
  refine (Nat.cast_le.mpr hcard).trans ?_
  rw [Nat.cast_add, Nat.cast_add, two_mul]
  exact add_le_add le_rfl (add_le_add hu hl)

/-- Sum a uniform error bound off an exceptional set and a global bound on its intersection. -/
theorem abs_sum_le_of_exceptional (P B : Finset ℕ) (g : ℕ → ℝ) (Y E : ℝ)
    (hY : 0 ≤ Y) (hE : 0 ≤ E) (hall : ∀ p ∈ P, |g p| ≤ Y)
    (hoff : ∀ p ∈ P, p ∉ B → |g p| ≤ E) :
    |∑ p ∈ P, g p| ≤ (P.card : ℝ) * E + (B.card : ℝ) * Y := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← sum_inter_add_sum_sdiff P B, add_comm]
  have hgood : (∑ p ∈ P \ B, |g p|) ≤ ∑ _p ∈ P \ B, E :=
    sum_le_sum fun p hp => hoff p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
  have hbad : (∑ p ∈ P ∩ B, |g p|) ≤ ∑ _p ∈ P ∩ B, Y :=
    sum_le_sum fun p hp => hall p (mem_inter.mp hp).1
  refine (add_le_add hgood hbad).trans ?_
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) hE)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right)) hY)

end Artin
