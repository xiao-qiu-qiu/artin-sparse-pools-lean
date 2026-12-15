import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Moment order, rough-factor cutoff and their joint exponential budget. -/

noncomputable section
open Real Filter
namespace Artin

def lowerConstant (B δ : ℝ) : ℝ := 1 + 100000 * B / δ

theorem eventual_room :
    ∀ᶠ r : ℝ in atTop, 1 ≤ log r ∧ 120 * log r ≤ exp (log r / 2) ∧
      (log r)^2 ≤ r ∧ exp (log r / 2) ≤ r / 2 := by
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 1000,
      eventually_gt_atTop (0 : ℝ)] with r hm hr
  have h := pow_div_factorial_le_exp (log r / 2) (by linarith) 2
  norm_num [Nat.factorial] at h
  have h1 : 120 * log r ≤ exp (log r / 2) := by
    nlinarith [mul_nonneg (show 0 ≤ log r by linarith) (show 0 ≤ log r - 1000 by linarith)]
  have he : exp (log r / 2) * exp (log r / 2) = r := by
    rw [← exp_add, add_halves, exp_log hr]
  refine ⟨by linarith, h1, ?_, ?_⟩
  · nlinarith [mul_self_le_mul_self (show 0 ≤ log r by linarith)
      (show log r ≤ exp (log r / 2) by linarith)]
  · nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ exp (log r / 2) by linarith)
      (exp_pos (log r / 2)).le]

private theorem moment_order {X Y L r : ℝ} (hX : 2 ≤ X) (hL : L = log X)
    (hr : r = log L) (hbig : 7 ≤ L) (hy : 1 ≤ log Y) (hY : 0 < Y)
    (hYX : Y ≤ X) :
    ∃ j : ℕ, 1 ≤ j ∧ j * log Y ≤ 7 * L ∧ (j : ℝ) ≤ exp (2 * r) ∧ (2*X)^3 ≤ Y^j := by
  have hy0 : 0 < log Y := by linarith
  have hL0 : 0 < L := by linarith
  have hX0 : 0 < X := by linarith
  have hyL : log Y ≤ L := hL.symm ▸ log_le_log hY hYX
  let j := ⌈6 * L / log Y⌉₊
  have hj : 6 * L ≤ j * log Y := (div_le_iff₀ hy0).mp (Nat.le_ceil _)
  have hj' : (j : ℝ) * log Y ≤ 7 * L := by
    have hh : (j : ℝ) < 6 * L / log Y + 1 := Nat.ceil_lt_add_one (by positivity)
    have hh' := (lt_div_iff₀ hy0).mp (show (j : ℝ) - 1 < 6 * L / log Y by linarith)
    linarith
  refine ⟨j, ?_, hj', ?_, ?_⟩
  · by_contra! hz
    rw [show j = 0 by omega, Nat.cast_zero] at hj
    linarith
  · rw [hr, two_mul, exp_add, exp_log hL0]
    nlinarith [mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) j)]
  · apply (log_le_log_iff (by positivity : 0 < (2*X)^3) (by positivity : 0 < Y^j)).mp
    rw [log_pow, log_pow, log_mul (by norm_num) hX0.ne']
    push_cast
    linarith [log_le_log (by norm_num : (0:ℝ) < 2) hX]

private theorem rough_order {B δ r m V y : ℝ}
    (hB : 1 ≤ B) (hd : 0 < δ) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hm2 : m^2 ≤ r) (hv : V = r^2 / m)
    (hk : lowerConstant B δ ≤ r) (hy : lowerConstant B δ * V ≤ y) :
    ∃ W : ℕ, 128 * B * r ≤ (W : ℝ) * (if y ≤ r^3 then m/2 else 1/4) ∧
      512 * B * r * m + 2 * r * W + 1200 * B * V ≤ δ * y / 20 := by
  have hm0 : 0 < m := by linarith
  have hr0 : 0 < r := by linarith
  have hB0 : 0 < B := by linarith
  have hv0 : 0 < V := hv ▸ by positivity
  have hv' : V * m = r^2 := by rw [hv, div_mul_cancel₀ _ hm0.ne']
  have hrm : r * m ≤ V := by
    apply le_of_mul_le_mul_right _ hm0
    nlinarith [mul_le_mul_of_nonneg_left hm2 hr0.le]
  have hrv : r ≤ V := (le_mul_of_one_le_right hr0.le hm).trans hrm
  have h1 : 512 * B * r * m ≤ 512 * B * V := by
    linarith only [mul_le_mul_of_nonneg_left hrm hB0.le]
  by_cases hs : y ≤ r^3
  · rw [ite_eq_left hs]
    let W := ⌈256 * B * r / m⌉₊
    have hw : 256 * B * r ≤ (W : ℝ) * m := (div_le_iff₀ hm0).mp (Nat.le_ceil _)
    have hce : (W : ℝ) < 256 * B * r / m + 1 := Nat.ceil_lt_add_one (by positivity)
    have hW : (W : ℝ) * m ≤ 256 * B * r + m := by
      linarith [(lt_div_iff₀ hm0).mp (show (W : ℝ) - 1 < 256 * B * r / m by linarith)]
    have h2 : 2 * r * W ≤ 514 * B * V := by
      apply le_of_mul_le_mul_right _ hm0
      have hx : r * m ≤ B * r^2 := by
        have := (le_mul_of_one_le_right hv0.le hm).trans_eq hv'
        exact (hrm.trans this).trans (le_mul_of_one_le_left (sq_nonneg _) hB)
      linarith only [mul_le_mul_of_nonneg_left hW hr0.le, hx, congrArg (B * ·) hv']
    have h3 : 100000 * B * V ≤ δ * y := by
      have h := mul_le_mul_of_nonneg_left hy hd.le
      unfold lowerConstant at h
      field_simp at h
      linarith [mul_pos hd hv0]
    exact ⟨W, by linarith only [hw], by linarith only [h1,h2,h3,mul_pos hB0 hv0]⟩
  · rw [ite_eq_right hs]
    let W := ⌈512 * B * r⌉₊
    have hw : 512 * B * r ≤ (W : ℝ) := Nat.le_ceil _
    have hce : (W : ℝ) < 512 * B * r + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 2 * r * W ≤ 1026 * B * r^2 := by
      have hx : r ≤ B * r^2 := by
        nlinarith [le_mul_of_one_le_left (sq_nonneg r) hB]
      linarith only [mul_le_mul_of_nonneg_left hce.le hr0.le, hx]
    have h3 : 100000 * B * r^2 ≤ δ * y := by
      have h : 100000 * B ≤ δ * r := by
        unfold lowerConstant at hk
        linarith [(div_le_iff₀ hd).mp (show 100000 * B / δ ≤ r - 1 by linarith)]
      linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg r),
        mul_le_mul_of_nonneg_left (le_of_not_ge hs) hd.le]
    have h4 := mul_le_mul_of_nonneg_left ((le_mul_of_one_le_right hv0.le hm).trans_eq hv') hB0.le
    exact ⟨W, by linarith only [hw], by linarith only [h1,h2,h3,h4,mul_pos hB0 hv0]⟩

theorem orders {B δ X Y L r m V : ℝ} (hB : 1 ≤ B) (hd : 0 < δ)
    (hX : 2 ≤ X) (hL : L = log X) (hr : r = log L) (hbig : 7 ≤ L)
    (hr1 : 1 ≤ r) (hm : 1 ≤ m) (hm2 : m^2 ≤ r) (hv : V = r^2 / m)
    (hk : lowerConstant B δ ≤ r) (hy : lowerConstant B δ * V ≤ log Y)
    (hY : 0 < Y) (hYX : Y ≤ X) :
    ∃ j W : ℕ, 1 ≤ j ∧ (2*X)^3 ≤ Y^j ∧
      128 * B * r ≤ (W : ℝ) * (if log Y ≤ r^3 then m/2 else 1/4) ∧
      4 * (exp (512 * B * r * m) ^ j * (j : ℝ) ^ (j * W)) *
        exp (2 * j * (600 * B * V)) ≤ X ^ δ * exp (-(B*r)) := by
  have hm0 : 0 < m := by linarith
  have hr0 : 0 < r := by linarith
  have hB0 : 0 < B := by linarith
  have hK : 1 ≤ lowerConstant B δ := le_add_of_nonneg_right (by positivity)
  have hrv : r ≤ V := by
    rw [hv, le_div_iff₀ hm0]
    nlinarith [mul_le_mul_of_nonneg_left (show m ≤ r by nlinarith) hr0.le]
  have hv0 := hr0.trans_le hrv
  have hy1 := hr1.trans (hrv.trans ((le_mul_of_one_le_left hv0.le hK).trans hy))
  obtain ⟨j,hj,hj1,hj2,hj3⟩ := moment_order hX hL hr hbig hy1 hY hYX
  obtain ⟨W,hw,hpay⟩ := rough_order hB hd hr1 hm hm2 hv hk hy
  have hdL : 100000 * B * r ≤ δ * L := by
    have h : lowerConstant B δ * r ≤ L :=
      (mul_le_mul_of_nonneg_left hrv (by linarith : 0 ≤ lowerConstant B δ)).trans
        (hy.trans ((log_le_log hY hYX).trans_eq hL.symm))
    unfold lowerConstant at h
    field_simp at h
    linarith [mul_pos hd hr0]
  refine ⟨j, W, hj, hj3, hw, ?_⟩
  calc
    _ ≤ exp 3 * (exp (512 * B * r * m) ^ j * exp (2 * r) ^ (j * W)) *
        exp (2 * j * (600 * B * V)) := by
      have h4 : (4:ℝ) ≤ exp 3 := by linarith [add_one_le_exp 3]
      gcongr
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add,
        rpow_def_of_pos (by linarith : 0 < X), ← exp_add, exp_le_exp, ← hL, Nat.cast_mul]
      have hBr : 1 ≤ B*r := one_le_mul_of_one_le_of_one_le hB hr1
      linarith only [mul_le_mul_of_nonneg_left hpay (Nat.cast_nonneg (α := ℝ) j),
        mul_le_mul_of_nonneg_left hj1 hd.le, hdL, hBr]

end Artin
