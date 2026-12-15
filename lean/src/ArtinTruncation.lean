import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Artin

open Real

/-- A single truncation order controls the factorial tail and the accumulated error. -/
theorem exists_truncation_order (B r m V : ℝ) (hB : 1 ≤ B) (hm : 1 ≤ m)
    (hlog : m = log r) (hr : 1 ≤ r) (hgrowth : 120 * m ≤ exp (m / 2))
    (hV : V = r ^ 2 / m) :
    ∃ k : ℕ, 0 < k ∧ ∀ x z : ℝ, 0 ≤ x → x ≤ 20 * m → 0 ≤ z → z ≤ exp (2 * r) →
      x ^ k / k.factorial ≤ exp (-(B * r)) ∧
      z ^ k * exp (-(600 * B * V)) ≤ exp (-(B * r)) := by
  have hB0 := zero_lt_one.trans_le hB
  have hm0 := zero_lt_one.trans_le hm
  have hr0 := zero_lt_one.trans_le hr
  have hBr : r ≤ B * r := by simpa using mul_le_mul_of_nonneg_right hB hr0.le
  have hrV : r ≤ V := by
    rw [hV, le_div_iff₀ hm0, sq]
    exact mul_le_mul_of_nonneg_left (hlog.trans_le (log_le_self hr0.le)) hr0.le
  let k := ⌈256 * B * r / m⌉₊
  have hpos : 0 < 256 * B * r / m := by positivity
  have hlo : 256 * B * r ≤ (k : ℝ) * m :=
    (div_le_iff₀ hm0).mp (Nat.le_ceil _)
  have hhi : (k : ℝ) * (2 * r) ≤ 512 * B * V + 2 * r := by
    calc
      _ ≤ (256 * B * r / m + 1) * (2 * r) :=
        mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hpos.le).le (by positivity)
      _ = _ := by rw [hV]; ring
  refine ⟨k, Nat.ceil_pos.mpr hpos, ?_⟩
  intro x z hx hx' hz hz'
  constructor
  · have hscale : x * exp (m / 2) ≤ r := by
      calc
        _ ≤ exp (m / 2) * exp (m / 2) :=
          mul_le_mul_of_nonneg_right (by linarith only [hx', hm, hgrowth]) (exp_pos _).le
        _ = r := by rw [← exp_add, add_halves, hlog, exp_log hr0]
    apply le_of_mul_le_mul_right _ (pow_pos (exp_pos (m / 2)) k)
    rw [div_mul_eq_mul_div, ← mul_pow, ← exp_nat_mul, ← exp_add]
    refine (pow_div_factorial_le_exp (x * exp (m / 2)) (mul_nonneg hx (exp_pos _).le) k).trans ?_
    exact exp_le_exp.mpr (by linarith only [hscale, hlo, hBr, hr])
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz hz' k) (exp_pos _).le).trans ?_
    rw [← exp_nat_mul, ← exp_add]
    apply exp_le_exp.mpr
    linarith only [hhi, hBr, hr, mul_le_mul_of_nonneg_left hrV hB0.le]

end Artin
