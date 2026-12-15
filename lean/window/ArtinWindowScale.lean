import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Real
namespace Artin

/-- For the short interval, even after weighting all moduli by `1/q`, a
square-root discrepancy has room for any fixed logarithmic saving. -/
theorem window_margin (C D : ℝ) (hC : 1 ≤ C) (hD : 1 ≤ D) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, X ^ (7/12 : ℝ) ≤ H →
      2 ≤ H ∧ 8 * log X * √X ≤ H ∧
      C * √X * (log X)^3 ≤ H / (8 * log X) * (log X)^(-(D+1)) := by
  have hc : 0 < C := by linarith
  have h := (isLittleO_log_rpow_rpow_atTop (D + 5) (show (0:ℝ) < 1/12 by norm_num)).bound
    (show (0:ℝ) < 1 / (8*C) by positivity)
  filter_upwards [h, eventually_ge_atTop (1:ℝ), tendsto_log_atTop.eventually_ge_atTop 1]
    with X hpow hx hl
  intro H hH
  have hx0 : 0 < X := by linarith
  have hl0 : 0 < log X := by linarith
  rw [Real.norm_of_nonneg (rpow_nonneg hl0.le _),
    Real.norm_of_nonneg (rpow_nonneg hx0.le _), one_div, ← div_eq_inv_mul,
    le_div_iff₀ (by positivity : 0 < 8*C)] at hpow
  have hsq : √X * X ^ (1/12 : ℝ) = X ^ (7/12 : ℝ) := by
    rw [sqrt_eq_rpow, ← rpow_add hx0]
    norm_num
  have hmain : √X * ((log X)^(D+5) * (8*C)) ≤ H :=
    (mul_le_mul_of_nonneg_left hpow (sqrt_nonneg X)).trans (hsq.trans_le hH)
  have hle : log X ≤ (log X)^(D+5) := by
    simpa using rpow_le_rpow_of_exponent_le hl (show (1:ℝ) ≤ D + 5 by linarith)
  have hbase : 8 * log X * √X ≤ H := by
    calc
      _ = √X * (log X * 8) := by ring
      _ ≤ √X * ((log X)^(D+5) * (8*C)) := by
        gcongr
        linarith
      _ ≤ _ := hmain
  have hs : 1 ≤ √X := one_le_sqrt.mpr hx
  refine ⟨by nlinarith [one_le_mul_of_one_le_of_one_le hl hs], hbase, ?_⟩
  rw [rpow_neg hl0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < (log X)^(D+1)),
    le_div_iff₀ (by positivity : 0 < 8 * log X)]
  rw [show D + 5 = D + 1 + (4 : ℕ) by push_cast; ring, rpow_add hl0, rpow_natCast] at hmain
  linarith only [hmain]

theorem window_arithmetic {X H C D J M Z : ℝ} (hl : 1 ≤ log X) (hD : 1 ≤ D)
    (hH : 8 * log X * √X ≤ H)
    (hmargin : C * √X * (log X)^3 ≤ H / (8 * log X) * (log X)^(-(D+1)))
    (hJ : H / (4 * log X) ≤ J)
    (hcount : |M - J| ≤ C * √X * (log X)^3)
    (hcenter : |Z| ≤ C * √X * (log X)^3) :
    X ^ (1/2 : ℝ) ≤ M ∧ |Z| ≤ M * (log X)^(-(D+1)) := by
  have hl0 : 0 < log X := by linarith
  have hH' : √X ≤ H / (8 * log X) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hsmall : H / (8 * log X) * (log X)^(-(D+1)) ≤ H / (8 * log X) :=
    mul_le_of_le_one_right ((sqrt_nonneg X).trans hH')
      (rpow_le_one_of_one_le_of_nonpos hl (by linarith))
  have hJ' : H / (4 * log X) = 2 * (H / (8 * log X)) := by field_simp; ring
  have hM : H / (8 * log X) ≤ M := by
    linarith only [(abs_le.mp hcount).1, hmargin, hsmall, hJ, hJ']
  rw [← sqrt_eq_rpow]
  exact ⟨hH'.trans hM, hcenter.trans (hmargin.trans (mul_le_mul_of_nonneg_right hM
    (rpow_nonneg hl0.le _)))⟩

end Artin
