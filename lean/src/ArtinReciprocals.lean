import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.PrimeCounting

/-! Elementary reciprocal bounds for primes and for the prime divisors of `p - 1`. -/

open Filter Finset Real

namespace Artin

private lemma log_eq_primeFactors_sum (n : ℕ) :
    log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log p := by
  rw [log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

private lemma one_le_twice_log {p : ℕ} (hp : p.Prime) : 1 ≤ 2 * log p := by
  have h := log_le_log (show (0 : ℝ) < 2 by norm_num)
    (show (2 : ℝ) ≤ p by exact_mod_cast hp.two_le)
  linarith only [h, one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]

private noncomputable def primeLogSum (n : ℕ) : ℝ :=
  ∑ p ∈ n.primesLE, log p * (p : ℝ)⁻¹

-- For p ≤ n, the first term of Legendre's formula is at least n / (2p).
private lemma div_le_twice_factorization {p n : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    (n : ℝ) / p ≤ 2 * (n.factorial.factorization p : ℝ) := by
  have hfloor : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (b := Nat.log p n + 2) (by omega)]
    have hmem : 1 ∈ Ico 1 (Nat.log p n + 2) := mem_Ico.mpr ⟨le_rfl, by omega⟩
    simpa only [pow_one] using
      single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) hmem
  have hpos := Nat.div_pos hpn hp.pos
  have hn : n ≤ p * (2 * n.factorial.factorization p) :=
    (Nat.lt_mul_div_succ n hp.pos).le.trans (Nat.mul_le_mul_left p (by omega))
  rw [div_le_iff₀ (Nat.cast_pos.mpr hp.pos : (0 : ℝ) < p), mul_comm _ (p : ℝ)]
  exact_mod_cast hn

private lemma primeLogSum_le (n : ℕ) : primeLogSum n ≤ 2 * log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [primeLogSum]
  have hsub : n.primesLE ⊆ n.factorial.primeFactors := by
    intro p hp
    obtain ⟨hpn, hprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primeFactors.mpr
      ⟨hprime, Nat.dvd_factorial hprime.pos hpn, Nat.factorial_ne_zero n⟩
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)
  calc
    (n : ℝ) * primeLogSum n
        ≤ 2 * ∑ p ∈ n.primesLE, (n.factorial.factorization p : ℝ) * log p := by
      rw [primeLogSum, mul_sum, mul_sum]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hpn, hprime⟩ := Nat.mem_primesLE.mp hp
      have hlog : 0 ≤ log p := log_nonneg (by exact_mod_cast hprime.one_le)
      rw [mul_left_comm, ← div_eq_mul_inv, ← mul_assoc 2, mul_comm (log _)]
      exact mul_le_mul_of_nonneg_right (div_le_twice_factorization hprime hpn) hlog
    _ ≤ 2 * log n.factorial := by
      rw [log_eq_primeFactors_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _)
        (log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    _ ≤ 2 * log ((n : ℝ) ^ n) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos n))
        (by exact_mod_cast Nat.factorial_le_pow n)
    _ = n * (2 * log n) := by rw [log_pow, mul_left_comm]

private lemma primeLogSum_nonneg (n : ℕ) : 0 ≤ primeLogSum n := by
  refine sum_nonneg fun p hp => mul_nonneg (log_nonneg ?_) (by positivity)
  exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le

-- At a new prime p the increment of 4 log (1 + primeLogSum) dominates 1/p.
private lemma prime_reciprocals_le_log_sum (n : ℕ) :
    ∑ p ∈ n.primesLE, (p : ℝ)⁻¹ ≤ 4 * log (1 + primeLogSum n) := by
  induction n with
  | zero => simp [primeLogSum]
  | succ n ih =>
    by_cases hp : (n + 1).Prime
    · have hstep : primeLogSum (n + 1) =
          log ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)⁻¹ + primeLogSum n := by
        rw [primeLogSum, Nat.primesLE_succ, ite_eq_left hp, sum_insert (Nat.notMem_primesLE n)]
        rfl
      have hprev := add_pos_of_pos_of_nonneg zero_lt_one (primeLogSum_nonneg n)
      have hnext := add_pos_of_pos_of_nonneg zero_lt_one (primeLogSum_nonneg (n + 1))
      have hlog := one_sub_inv_le_log_of_pos (div_pos hnext hprev)
      rw [inv_div, log_div hnext.ne' hprev.ne', one_sub_div hnext.ne'] at hlog
      have hbound : 1 + primeLogSum (n + 1) ≤ 4 * log ((n + 1 : ℕ) : ℝ) := by
        linarith only [one_le_twice_log hp, primeLogSum_le (n + 1)]
      have hinc : ((n + 1 : ℕ) : ℝ)⁻¹ ≤
          4 * (log (1 + primeLogSum (n + 1)) - log (1 + primeLogSum n)) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hlog (by norm_num))
        rw [← mul_div_assoc, le_div_iff₀ hnext, mul_comm]
        refine (mul_le_mul_of_nonneg_right hbound (by positivity)).trans ?_
        rw [hstep]
        exact le_of_eq (by ring)
      rw [Nat.primesLE_succ, ite_eq_left hp, sum_insert (Nat.notMem_primesLE n)]
      linarith only [ih, hinc]
    · simpa only [primeLogSum, Nat.primesLE_succ, ite_eq_right hp] using ih

/-- Uniform in every natural cutoff below the real parameter `T`. -/
theorem eventually_sum_primesLE_inv_le :
    ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, (n : ℝ) ≤ T →
      (∑ p ∈ Nat.primesLE n, (p : ℝ)⁻¹) ≤ 10 * log (log T) := by
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 2] with T hT hTT
  change 2 ≤ log (log T) at hTT
  intro n hn
  have hlog : log n ≤ log T := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simpa using (zero_le_one.trans hT)
    exact log_le_log (Nat.cast_pos.mpr hpos) hn
  have hbound : 1 + primeLogSum n ≤ 3 * log T := by
    linarith only [hT, hlog, primeLogSum_le n]
  have h := log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (primeLogSum_nonneg n)) hbound
  rw [log_mul (by norm_num) (by linarith : log T ≠ 0)] at h
  exact (prime_reciprocals_le_log_sum n).trans (by
    linarith only [h, hTT, log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)])

private lemma card_primeFactors_le_twice_log (n : ℕ) :
    (n.primeFactors.card : ℝ) ≤ 2 * log n := by
  rw [log_eq_primeFactors_sum, mul_sum]
  calc
    (n.primeFactors.card : ℝ) = ∑ _p ∈ n.primeFactors, (1 : ℝ) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun p hp => ?_
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hmem : p ∈ n.factorization.support := by rwa [Nat.support_factorization]
      have hfac : (1 : ℝ) ≤ n.factorization p := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmem)
      refine (one_le_twice_log hprime).trans ?_
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (log_nonneg (by exact_mod_cast hprime.one_le)) hfac)
        (by norm_num)

private lemma sum_primeFactors_inv_split (n : ℕ) {Y : ℝ} (hY : 0 < Y) :
    (∑ p ∈ n.primeFactors, (p : ℝ)⁻¹) ≤
      (∑ p ∈ Nat.primesLE ⌊Y⌋₊, (p : ℝ)⁻¹) + n.primeFactors.card / Y := by
  rw [← sum_filter_add_sum_filter_not n.primeFactors (fun p => (p : ℝ) ≤ Y)]
  apply add_le_add
  · apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
    intro p hp
    obtain ⟨hmem, hle⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hle, Nat.prime_of_mem_primeFactors hmem⟩
  · calc
      _ ≤ ∑ _p ∈ n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Y), Y⁻¹ :=
        sum_le_sum fun p hp => inv_anti₀ hY (le_of_not_ge (mem_filter.mp hp).2)
      _ ≤ ∑ _p ∈ n.primeFactors, Y⁻¹ :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
      _ = _ := by rw [sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Both estimates apply in particular to `n = p - 1` for primes `p ≤ 2 * X`. -/
theorem eventually_primeFactors_bounds :
    ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, (n : ℝ) ≤ 2 * X →
      (∑ p ∈ n.primeFactors, (p : ℝ)⁻¹) ≤ 20 * log (log (log X)) ∧
      (n.primeFactors.card : ℝ) + 1 ≤ exp (2 * log (log X)) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), tendsto_log_atTop.eventually_ge_atTop 5,
    tendsto_log_atTop.eventually eventually_sum_primesLE_inv_le,
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_log_atTop)).eventually_ge_atTop 1]
    with X hX hL hsum hLLL
  change 1 ≤ log (log (log X)) at hLLL
  have hpos : 0 < log X := by linarith only [hL]
  intro n hn
  have hlog : log n ≤ 1 + log X := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · rw [Nat.cast_zero, log_zero]
      positivity
    have hle := log_le_log (Nat.cast_pos.mpr h) hn
    rw [log_mul (by norm_num) hX.ne'] at hle
    linarith only [hle, log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hcard : (n.primeFactors.card : ℝ) ≤ 4 * log X := by
    linarith only [card_primeFactors_le_twice_log n, hlog, hL]
  constructor
  · have hsmall := hsum ⌊log X⌋₊ (Nat.floor_le hpos.le)
    have hlarge : (n.primeFactors.card : ℝ) / log X ≤ 4 := (div_le_iff₀ hpos).mpr hcard
    exact (sum_primeFactors_inv_split n hpos).trans (by
      linarith only [hsmall, hlarge, hLLL])
  · rw [two_mul, exp_add, exp_log hpos]
    nlinarith only [hcard, hL]

end Artin
