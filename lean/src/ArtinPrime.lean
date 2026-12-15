import ArtinCyclic
import ArtinBonferroni

namespace Artin

open Finset
open scoped Classical

noncomputable def indicator (p a : ℕ) : ℝ :=
  if IsPrimitiveRoot (a : ZMod p) (p - 1) then 1 else 0

noncomputable def density (p : ℕ) : ℝ :=
  (Nat.totient (p - 1) : ℝ) / ((p - 1 : ℕ) : ℝ)

private theorem density_eq_prod {p : ℕ} (hp : p.Prime) :
    density p = ∏ r ∈ (p - 1).primeFactors, (1 - (r : ℝ)⁻¹) := by
  have hn : ((p - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hp.one_lt).ne'
  rw [density, div_eq_iff hn, mul_comm]
  simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
    Rat.cast_inv] using congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors (p - 1))

theorem prime_error_le {p : ℕ} {U : Finset ℕ} {R : ℝ} (hp : p.Prime)
    (hU : ∀ a ∈ U, 0 < a ∧ a < p) (hR : 0 ≤ R)
    (hχ : ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 → ‖∑ a ∈ U, χ (a : ZMod p)‖ ≤ R)
    {k : ℕ} (hk : 0 < k) :
    |(∑ a ∈ U, indicator p a) - U.card * density p| ≤
      2 * U.card * (∑ r ∈ (p - 1).primeFactors, (r : ℝ)⁻¹) ^ k / k.factorial +
        2 * (((p - 1).primeFactors.card : ℝ) + 1) ^ k * R := by
  have hcount : (∑ a ∈ U, indicator p a) = ((U.filter fun a => hits p a = ∅).card : ℝ) := by
    rw [← sum_boole]
    exact sum_congr rfl fun a ha => primitiveRoot_indicator_eq hp (hU a ha).1 (hU a ha).2
  rw [hcount, density_eq_prod hp]
  refine bonferroni U (p - 1).primeFactors (hits p) (fun r => (r : ℝ)⁻¹) R
    (fun a _ => hits_subset p a) ?_ hR (fun _ hS => abs_card_filter_hits_sub_le hp hU hS hR hχ) hk
  intro r hr
  exact ⟨inv_nonneg.mpr (Nat.cast_nonneg _),
    inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.pos_of_mem_primeFactors hr))⟩

theorem prime_error_trivial (p : ℕ) (U : Finset ℕ) :
    |(∑ a ∈ U, indicator p a) - U.card * density p| ≤ U.card := by
  have h0 : 0 ≤ density p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h1 : density p ≤ 1 :=
    div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.totient_le _)) (Nat.cast_nonneg _)
  rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a ∈ U, (1 : ℝ) := by
      refine sum_le_sum fun a _ => ?_
      unfold indicator
      split
      · rw [abs_of_nonneg (sub_nonneg.mpr h1)]
        exact sub_le_self _ h0
      · rwa [zero_sub, abs_neg, abs_of_nonneg h0]
    _ = _ := by simp

end Artin
