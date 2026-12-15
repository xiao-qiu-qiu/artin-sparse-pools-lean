import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Absolute convergence and truncation of the series for Artin's constant. -/

open Finset Real

namespace Artin

-- Only the factor at 2 needs a correction in p ≤ (p - 1)².
private lemma le_twice_totient_sq (n : ℕ) : n ≤ 2 * n.totient ^ 2 := by
  have localBound (p : ℕ) (hp : p ∈ n.primeFactors) :
      p ≤ (if p = 2 then 2 else 1) * (p - 1) ^ 2 := by
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases heq : p = 2
    · subst p
      decide
    rw [ite_eq_right heq, one_mul]
    have h : 2 ≤ p - 1 := by omega
    exact (show p ≤ 2 * (p - 1) by omega).trans (by
      rw [sq]
      exact Nat.mul_le_mul_right _ h)
  have htwo : (∏ p ∈ n.primeFactors, if p = 2 then 2 else 1 : ℕ) ≤ 2 := by
    rw [prod_ite_eq' _ 2 (fun _ => 2)]
    split <;> decide
  have hprod := prod_le_prod localBound
  rw [prod_mul_distrib, prod_pow] at hprod
  let q := n / ∏ p ∈ n.primeFactors, p
  calc
    n = q * ∏ p ∈ n.primeFactors, p := (Nat.div_mul_cancel n.prod_primeFactors_dvd).symm
    _ ≤ q ^ 2 * (2 * (∏ p ∈ n.primeFactors, (p - 1)) ^ 2) :=
      Nat.mul_le_mul (Nat.le_self_pow (by decide) q) (hprod.trans (Nat.mul_le_mul_right _ htwo))
    _ = 2 * n.totient ^ 2 := by
      rw [Nat.totient_eq_div_primeFactors_mul, mul_pow]
      exact mul_left_comm _ _ _

private noncomputable def artinTerm (n : ℕ) : ℝ :=
  (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) / (n.totient : ℝ)

-- Rationalize the difference using b² - a² = 1 for consecutive square roots.
private lemma artinTerm_step {m : ℕ} (hm : 1 ≤ m) :
    |artinTerm (m + 1)| ≤ 4 / √(m : ℝ) - 4 / √((m + 1 : ℕ) : ℝ) := by
  let n := m + 1
  let a := √(m : ℝ)
  let b := √(n : ℝ)
  have hn : 0 < n := Nat.succ_pos m
  have ha : 0 < a := sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hb : 0 < b := sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hab : a ≤ b := sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_succ m))
  have hb2 : b ^ 2 = n := sq_sqrt (Nat.cast_nonneg n)
  have hgap : b ^ 2 - a ^ 2 = 1 := by
    rw [hb2, show a ^ 2 = (m : ℝ) from sq_sqrt (Nat.cast_nonneg m)]
    simp [n]
  have hbφ : b ≤ 2 * (n.totient : ℝ) := by
    have h : (n : ℝ) ≤ 2 * (n.totient : ℝ) ^ 2 := by exact_mod_cast le_twice_totient_sq n
    exact sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [h, sq_nonneg (n.totient : ℝ)]⟩
  have hμ : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  have hden : 0 < (n : ℝ) * (n.totient : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr (Nat.totient_pos.mpr hn))
  change |artinTerm n| ≤ 4 / a - 4 / b
  rw [artinTerm, div_div, abs_div, abs_of_pos hden, div_sub_div _ _ ha.ne' hb.ne',
    div_le_div_iff₀ hden (mul_pos ha hb)]
  apply le_of_mul_le_mul_right _ (add_pos ha hb)
  calc
    _ ≤ 1 * (b * b) * (4 * (n.totient : ℝ)) := by
      have hsum : a + b ≤ 4 * (n.totient : ℝ) := by linarith only [hab, hbφ]
      exact mul_le_mul (mul_le_mul hμ (mul_le_mul_of_nonneg_right hab hb.le)
        (mul_pos ha hb).le zero_le_one) hsum (add_pos ha hb).le (by positivity)
    _ = (4 * b - a * 4) * ((n : ℝ) * (n.totient : ℝ)) * (a + b) := by
      have heq : (4 * b - a * 4) * (a + b) = 4 := by nlinarith only [hgap]
      rw [← sq b, hb2, mul_right_comm (4 * b - a * 4), heq]
      ring

private lemma artinTerm_partial_tail {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    ∑ i ∈ range k, |artinTerm (i + (N + 1))| ≤ 4 / √(N : ℝ) := by
  let f (i : ℕ) := 4 / √((i + N : ℕ) : ℝ)
  calc
    _ ≤ ∑ i ∈ range k, (f i - f (i + 1)) := by
      refine sum_le_sum fun i _ => ?_
      simpa only [f, Nat.add_assoc, Nat.add_comm 1 N] using
        artinTerm_step (m := i + N) (by omega)
    _ = f 0 - f k := sum_range_sub' f k
    _ ≤ 4 / √(N : ℝ) := by
      simpa only [f, zero_add] using sub_le_self (f 0) (show 0 ≤ f k by unfold f; positivity)

theorem artin_summable :
    Summable (fun n : ℕ => (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) / (n.totient : ℝ)) := by
  change Summable artinTerm
  apply (summable_nat_add_iff 2).mp
  exact (summable_of_sum_range_le (fun i => abs_nonneg (artinTerm (i + 2)))
    (artinTerm_partial_tail (N := 1) le_rfl)).of_abs

theorem artin_tail {N : ℕ} (hN : 1 ≤ N) :
    |(∑' n : ℕ, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) / (n.totient : ℝ)) -
      ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) / (n.totient : ℝ)|
        ≤ 8 / Real.sqrt (N : ℝ) := by
  change |(∑' n, artinTerm n) - ∑ n ∈ Icc 1 N, artinTerm n| ≤ _
  have hs : Summable artinTerm := artin_summable
  have hprefix : ∑ n ∈ Icc 1 N, artinTerm n = ∑ n ∈ range (N + 1), artinTerm n := by
    rw [show Icc 1 N = Ico 1 (N + 1) by ext; simp,
      sum_Ico_eq_sub artinTerm (by omega : 1 ≤ N + 1)]
    simp [artinTerm]
  rw [hprefix, ← hs.sum_add_tsum_nat_add (N + 1), add_sub_cancel_left]
  have htail := (summable_nat_add_iff (N + 1)).mpr hs
  refine le_trans ?_ (div_le_div_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 8) (sqrt_nonneg _))
  apply le_of_tendsto htail.hasSum.tendsto_sum_nat.abs
  exact Filter.Eventually.of_forall fun k =>
    (abs_sum_le_sum_abs _ _).trans (artinTerm_partial_tail hN k)

end Artin
