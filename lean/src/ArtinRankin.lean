import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.PrimeCounting

namespace Artin

open Finset

private theorem rankin_prod_eq {M : Type*} [CommMonoid M] {a N : ℕ} (ha : a ≤ N)
    (w : ℕ → M) :
    (a.primeFactorsList.map w).prod = ∏ p ∈ Nat.primesLE N, w p ^ a.factorization p := by
  rw [prod_list_map_count]
  simp only [Nat.primeFactorsList_count_eq]
  apply prod_subset
  · intro p hp
    have h := List.mem_toFinset.mp hp
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_mem_primeFactorsList h).trans ha, Nat.prime_of_mem_primeFactorsList h⟩
  · intro p _ hp
    rw [← Nat.primeFactorsList_count_eq, List.count_eq_zero_of_not_mem
      (mt List.mem_toFinset.mpr hp), pow_zero]

private theorem rankin_recover {a N : ℕ} (ha : a ∈ Icc 1 N) :
    (∏ p ∈ Nat.primesLE N, p ^ a.factorization p) = a := by
  obtain ⟨ha₁, haN⟩ := mem_Icc.mp ha
  simpa only [List.map_id, id_eq, Nat.prod_primeFactorsList (Nat.ne_of_gt ha₁)] using
    (rankin_prod_eq haN id).symm

private theorem rankin_geom_le_exp (N : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 3 / 4) :
    ∑ k ∈ range N, x ^ k ≤ Real.exp (4 * x) := by
  refine le_trans ?_ (Real.add_one_le_exp _)
  apply le_of_mul_le_mul_right _ (show 0 < 1 - x by linarith)
  rw [geom_sum_mul_neg]
  exact (sub_le_self _ (pow_nonneg hx N)).trans (by
    linarith only [mul_le_mul_of_nonneg_left hx' hx])

/-- Finite Rankin bound for a weight applied to prime factors with multiplicity. -/
theorem rankin_euler_bound (N : ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ Nat.primesLE N, 0 ≤ w p ∧ w p ≤ (3 / 4 : ℝ) * p) :
    ∑ a ∈ Icc 1 N, (a.primeFactorsList.map w).prod / (a : ℝ) ≤
      Real.exp (4 * ∑ p ∈ Nat.primesLE N, w p / (p : ℝ)) := by
  have hnonneg (p : ℕ) (hp : p ∈ Nat.primesLE N) : 0 ≤ w p / (p : ℝ) :=
    div_nonneg (hw p hp).1 (Nat.cast_nonneg _)
  calc
    _ ≤ ∏ p ∈ Nat.primesLE N, ∑ k ∈ range N, (w p / (p : ℝ)) ^ k := by
      rw [prod_sum (κ := fun _ => ℕ) (Nat.primesLE N) (fun _ => range N)
        (fun p k => (w p / (p : ℝ)) ^ k)]
      -- Each a contributes at its exponent vector. All other terms are nonnegative.
      let e (a : ℕ) : ∀ p ∈ Nat.primesLE N, ℕ := fun p _ => a.factorization p
      refine sum_le_sum_of_injOn e ?_ ?_ ?_ ?_
      · intro a ha b hb hab
        rw [← rankin_recover ha, ← rankin_recover hb]
        exact prod_congr rfl fun p hp =>
          congrArg (fun k : ℕ => p ^ k) (congrFun (congrFun hab p) hp)
      · refine image_subset_iff.mpr fun a ha => mem_pi.mpr fun p _ => mem_range.mpr ?_
        obtain ⟨ha₁, haN⟩ := mem_Icc.mp ha
        exact (Nat.factorization_lt p (Nat.ne_of_gt ha₁)).trans_le haN
      · intro a ha
        rw [prod_attach _ (fun p => (w p / (p : ℝ)) ^ a.factorization p),
          rankin_prod_eq (mem_Icc.mp ha).2 w]
        simp only [div_pow, prod_div_distrib, ← Nat.cast_pow, ← Nat.cast_prod, rankin_recover ha]
        exact le_rfl
      · exact fun _ _ _ => prod_nonneg fun p _ => pow_nonneg (hnonneg p p.property) _
    _ ≤ _ := by
      rw [mul_sum, Real.exp_sum]
      refine prod_le_prod₀ (fun p hp => sum_nonneg fun _ _ => pow_nonneg (hnonneg p hp) _) ?_
      intro p hp
      exact rankin_geom_le_exp N (hnonneg p hp)
        ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.mem_primesLE.mp hp).2.pos)).mpr (hw p hp).2)

end Artin
