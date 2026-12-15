import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient

namespace Artin

open ArithmeticFunction

noncomputable def artinConstant : ℝ :=
  ∏' p : Nat.Primes, (1 - 1 / ((p.val : ℝ) * (p.val - 1)))

theorem artinConstant_eq_tsum
    (hs : Summable (fun n : ℕ => (moebius n : ℝ) / (n : ℝ) / (n.totient : ℝ))) :
    artinConstant = ∑' n : ℕ, (moebius n : ℝ) / (n : ℝ) / (n.totient : ℝ) := by
  let f (n : ℕ) : ℝ := (moebius n : ℝ) / (n : ℝ) / (n.totient : ℝ)
  have hzero : f 0 = 0 := by simp [f]
  have hone : f 1 = 1 := by simp [f]
  have hmul {m n : ℕ} (h : m.Coprime n) : f (m * n) = f m * f n := by
    simp only [f, isMultiplicative_moebius.2 h, Nat.totient_mul h, Int.cast_mul,
      Nat.cast_mul, div_mul_div_comm]
  have hnorm : Summable (fun n => ‖f n‖) := by
    simpa only [Real.norm_eq_abs] using hs.abs
  -- Only the powers p⁰ and p¹ contribute to the local factor.
  have hlocal (p : ℕ) (hp : p.Prime) :
      (∑' e : ℕ, f (p ^ e)) = 1 - 1 / ((p : ℝ) * (p - 1)) := by
    rw [tsum_eq_sum (s := {0, 1})]
    · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one, hone]
      unfold f
      rw [moebius_apply_prime hp, Nat.totient_prime hp, Nat.cast_sub hp.one_le,
        Nat.cast_one, Int.cast_neg, Int.cast_one, div_div, neg_div, ← sub_eq_add_neg]
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      unfold f
      rw [moebius_apply_prime_pow hp he.1, ite_eq_right he.2, Int.cast_zero,
        zero_div, zero_div]
  refine Eq.trans ?_ (EulerProduct.eulerProduct_tprod hone hmul hnorm hzero)
  unfold artinConstant
  exact tprod_congr fun p => (hlocal p.val p.property).symm

theorem abs_artinConstant_le_one : |artinConstant| ≤ 1 := by
  have hfactor (p : Nat.Primes) :
      1 - 1 / ((p.val : ℝ) * (p.val - 1)) ∈ Set.Icc (0 : ℝ) 1 := by
    have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
    have hd : 1 ≤ (p.val : ℝ) * (p.val - 1) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have hd0 := zero_lt_one.trans_le hd
    exact ⟨sub_nonneg.mpr ((div_le_iff₀ hd0).mpr (by simpa using hd)),
      sub_le_self _ (div_nonneg zero_le_one hd0.le)⟩
  unfold artinConstant
  rw [abs_of_nonneg (tprod_nonneg fun p => (hfactor p).1)]
  exact tprod_le_of_prod_le' le_rfl fun _ =>
    Finset.prod_le_one₀ (fun p _ => (hfactor p).1) (fun p _ => (hfactor p).2)

end Artin
