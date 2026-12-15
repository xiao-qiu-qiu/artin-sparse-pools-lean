import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.PrimeCounting

open Finset Real
namespace Artin

noncomputable def primeWindow (X H : ℝ) : Finset ℕ :=
  (Ioc ⌊X⌋₊ ⌊X+H⌋₊).filter Nat.Prime

theorem primeWindow_mem {X H : ℝ} (hx : 0 ≤ X) (hh : 0 ≤ H) (p : ℕ) :
    p ∈ primeWindow X H ↔ p.Prime ∧ X < p ∧ (p:ℝ) ≤ X + H := by
  rw [primeWindow, mem_filter, mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff (by linarith), and_comm]

theorem window_endpoints {X H : ℝ} (hx : 8 ≤ X) (hH : 2 ≤ H) (hu : H ≤ X) :
    1 ≤ ⌊X⌋₊ ∧ ⌊X⌋₊ < ⌊X + H⌋₊ ∧ (⌊X + H⌋₊ : ℝ) ≤ 2 * X ∧
      H / 2 ≤ ((⌊X + H⌋₊ - ⌊X⌋₊ : ℕ) : ℝ) := by
  have ha := Nat.floor_le (by linarith : 0 ≤ X)
  have hb := Nat.lt_floor_add_one (X+H)
  have hab : ⌊X⌋₊ < ⌊X + H⌋₊ := by
    exact Nat.cast_lt.mp (by linarith : (⌊X⌋₊ : ℝ) < ⌊X+H⌋₊)
  refine ⟨Nat.le_floor (by push_cast; linarith), hab,
    (Nat.floor_le (by linarith : 0 ≤ X+H)).trans (by linarith), ?_⟩
  rw [Nat.cast_sub hab.le]
  linarith

theorem inverse_log_bounds {X H : ℝ} (hx : 8 ≤ X) (hL : 1 ≤ log X)
    (hH : 2 ≤ H) (hu : H ≤ X) :
    let J := ∑ n ∈ Ioc ⌊X⌋₊ ⌊X+H⌋₊, (log (n : ℝ))⁻¹
    H / (4 * log X) ≤ J ∧ J ≤ (⌊X+H⌋₊ : ℝ) := by
  have hx0 : 0 < X := by linarith
  have hL0 := zero_lt_one.trans_le hL
  obtain ⟨_,_,hn,hcard⟩ := window_endpoints hx hH hu
  have bounds (n : ℕ) (ha : n ∈ Ioc ⌊X⌋₊ ⌊X+H⌋₊) :
      (2 * log X)⁻¹ ≤ (log (n : ℝ))⁻¹ ∧ (log (n : ℝ))⁻¹ ≤ 1 := by
    obtain ⟨ha,hb⟩ := mem_Ioc.mp ha
    have hnx := (Nat.floor_lt hx0.le).mp ha
    have hl := hL.trans (log_le_log hx0 hnx.le)
    have hn2 : (n : ℝ) ≤ X^2 :=
      ((Nat.cast_le.mpr hb).trans hn).trans (by nlinarith)
    have hl' := log_le_log (hx0.trans hnx) hn2
    rw [log_pow] at hl'
    push_cast at hl'
    exact ⟨one_div_le_one_div_of_le (zero_lt_one.trans_le hl) hl' |>.trans_eq (one_div _)
      |>.trans' (one_div _).symm.le, inv_le_one_of_one_le₀ hl⟩
  dsimp only
  constructor
  · calc
      _ = H / 2 * (2 * log X)⁻¹ := by field_simp; ring
      _ ≤ ∑ _n ∈ Ioc ⌊X⌋₊ ⌊X+H⌋₊, (2 * log X)⁻¹ := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Ioc]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ _ := sum_le_sum fun n ha => (bounds n ha).1
  · refine (sum_le_sum (fun n ha => (bounds n ha).2)).trans ?_
    rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, mul_one]
    exact Nat.cast_le.mpr (Nat.sub_le _ _)

theorem log_upper_endpoint {X : ℝ} (hx : 8 ≤ X) {N : ℕ} (hN : 1 ≤ N)
    (hn : (N:ℝ) ≤ 2*X) : log N ≤ 2*log X := by
  have h := log_le_log (show (0:ℝ) < N by positivity)
    (show (N:ℝ) ≤ X^2 by nlinarith)
  rw [log_pow] at h
  simpa using h

theorem ap_budget {X C : ℝ} (hx : 8 ≤ X) (hl : 1 ≤ log X) (hc : 0 < C)
    {N q : ℕ} (hq : q ∈ Icc 1 N) (hn : (N:ℝ) ≤ 2*X) :
    C * √(N:ℝ) * (log (2 * (q:ℝ) * (N:ℝ)))^2 / log ((⌊X⌋₊ + 1 : ℕ):ℝ) ≤
      32 * C * √X * (log X)^2 := by
  have hx0 : 0 < X := by linarith
  obtain ⟨hq1, hqN⟩ := mem_Icc.mp hq
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq1
  have hqN' : (q:ℝ) ≤ N := Nat.cast_le.mpr hqN
  have hN' := hq'.trans hqN'
  have hbase : 1 ≤ 2 * (q:ℝ) * (N:ℝ) :=
    one_le_mul_of_one_le_of_one_le (by linarith) hN'
  have hle : 2 * (q:ℝ) * (N:ℝ) ≤ X^3 := by
    calc
      _ ≤ 2 * (2*X) * (2*X) := by gcongr; exact hqN'.trans hn
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg X)]
  have hl' := log_le_log (zero_lt_one.trans_le hbase) hle
  rw [log_pow] at hl'
  push_cast at hl'
  have hs : √(N:ℝ) ≤ 2 * √X := by
    apply (sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    rw [mul_pow, sq_sqrt hx0.le]
    linarith
  have hden : 1 ≤ log ((⌊X⌋₊ + 1 : ℕ):ℝ) :=
    hl.trans (log_le_log hx0 (Nat.lt_succ_floor X).le)
  refine (div_le_self (by positivity) hden).trans ?_
  calc
    _ ≤ C * (2 * √X) * (3 * log X)^2 := by
      have := log_nonneg hbase
      gcongr
    _ = 18 * C * √X * (log X)^2 := by ring
    _ ≤ _ := by gcongr; norm_num

end Artin
