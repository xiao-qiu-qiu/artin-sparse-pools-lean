import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Harmonic.Bounds

namespace Artin

open Finset ArithmeticFunction

/-- Invert the divisor sum of the totient, then divide by `n`. -/
private theorem totient_div_eq_sum_moebius {n : ℕ} (hn : 0 < n) :
    (n.totient : ℝ) / n = ∑ q ∈ n.divisors, (moebius q : ℝ) / q := by
  have hsum (m : ℕ) (_ : 0 < m) : (∑ d ∈ m.divisors, (d.totient : ℝ)) = m := by
    rw [← Nat.cast_sum, Nat.sum_totient]
  have hinv := (sum_eq_iff_sum_mul_moebius_eq
    (f := fun d => (d.totient : ℝ)) (g := fun m => (m : ℝ))).mp hsum n hn
  rw [← hinv, Nat.sum_divisorsAntidiagonal (fun q k => (moebius q : ℝ) * k), sum_div]
  refine sum_congr rfl fun q hq => ?_
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hq).ne'
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hq) hq0, mul_div_right_comm,
    div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]

private theorem totient_sum_eq_progressions (P : Finset ℕ) (N : ℕ)
    (hP : ∀ p ∈ P, 2 ≤ p ∧ p ≤ N) :
    (∑ p ∈ P, (Nat.totient (p - 1) : ℝ) / ((p - 1 : ℕ) : ℝ)) =
      ∑ q ∈ Icc 1 N, ((P.filter fun p => p % q = 1 % q).card : ℝ) * ((moebius q : ℝ) / q) := by
  calc
    _ = ∑ p ∈ P, ∑ q ∈ Icc 1 N, if p % q = 1 % q then (moebius q : ℝ) / q else 0 := by
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨hp2, hpN⟩ := hP p hp
      have hn : 0 < p - 1 := Nat.sub_pos_of_lt hp2
      have hdiv : (p - 1).divisors = (Icc 1 N).filter (fun q => p % q = 1 % q) := by
        ext q
        have hiff : p % q = 1 % q ↔ q ∣ p - 1 :=
          eq_comm.trans (Nat.modEq_iff_dvd' (show 1 ≤ p by omega))
        rw [mem_filter, hiff]
        constructor
        · intro hq
          exact ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hq,
            (Nat.divisor_le hq).trans ((Nat.sub_le p 1).trans hpN)⟩, Nat.dvd_of_mem_divisors hq⟩
        · exact fun h => Nat.mem_divisors.mpr ⟨h.2, hn.ne'⟩
      rw [totient_div_eq_sum_moebius hn, hdiv, sum_filter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- A uniform progression error costs at most the harmonic sum in the totient average. -/
theorem totient_sum_error_le (P : Finset ℕ) (N : ℕ) (J E : ℝ) (_hN : 1 ≤ N)
    (hP : ∀ p ∈ P, 2 ≤ p ∧ p ≤ N) (hE : 0 ≤ E)
    (hAP : ∀ q ∈ Finset.Icc 1 N,
      |((P.filter fun p => p % q = 1 % q).card : ℝ) - J / (q.totient : ℝ)| ≤ E) :
    |(∑ p ∈ P, (Nat.totient (p - 1) : ℝ) / ((p - 1 : ℕ) : ℝ)) -
      J * ∑ q ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius q : ℝ) / (q : ℝ) / (q.totient : ℝ)| ≤
      E * (1 + Real.log (N : ℝ)) := by
  have hharm : (∑ q ∈ Icc 1 N, (q : ℝ)⁻¹) ≤ 1 + Real.log (N : ℝ) := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log N
  rw [totient_sum_eq_progressions P N hP, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hharm hE))
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  have hμ : |(moebius q : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := q))
  have hw : |(moebius q : ℝ) / q| ≤ (q : ℝ)⁻¹ := by
    have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
    rw [abs_div, abs_of_nonneg hq0, ← one_div]
    exact div_le_div_of_nonneg_right hμ hq0
  rw [← mul_div_assoc J, mul_div_right_comm, ← sub_mul, abs_mul]
  exact mul_le_mul (hAP q hq) hw (abs_nonneg _) hE

end Artin
