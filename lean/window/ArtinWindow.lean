import ArtinSparsePools
import ArtinCenter

open Filter Finset Real
open scoped Classical
namespace Artin

private theorem double_saving {D L : ℝ} (hL : 2 ≤ L) :
    2 * L^(-(D+1)) ≤ L^(-D) := by
  have hl : 0 < L := by linarith
  rw [show -(D+1) = -D - 1 by ring, rpow_sub hl, rpow_one, ← mul_div_assoc,
    div_le_iff₀ hl, mul_comm]
  exact mul_le_mul_of_nonneg_left hL (rpow_nonneg hl.le _)

theorem short_window_of_ap (hpsi : CaiGrhPrimeAP.GrhPsiHyp)
    (D C ε : ℝ) (hD : 1 ≤ D) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      ∀ H : ℝ, X ^ (7/12 + ε) ≤ H → H ≤ X →
      ∀ Y : ℝ, 0 < Y →
        K * ((log (log X))^2 / log (log (log X))) ≤ log Y → Y ≤ X / 2 →
      ∀ d : ℕ, 0 < d → (d : ℝ) ≤ (log X)^C → ∀ c : ℤ,
        let P := primeWindow X H
        ((((Icc 1 ⌊Y⌋₊).filter fun a : ℕ => (a : ℤ) ≡ c [ZMOD (d : ℤ)]).filter fun a : ℕ =>
          (P.card : ℝ) * (log X)^(-D) <
            |(∑ p ∈ P, if IsPrimitiveRoot (a : ZMod p) (p - 1) then (1 : ℝ) else 0) -
              artinConstant * P.card|).card : ℝ) ≤ 11 * (Y / d) * (log X)^(-D) := by
  obtain ⟨K,hK,hs⟩ := sparse_pools (D+1) C (1/2) (by linarith) hC (by norm_num)
  refine ⟨K,hK,?_⟩
  filter_upwards [hs, center_of_progressions hpsi D hD, eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually_ge_atTop 2] with X hpool hcenter hx hl
  intro H hh hu Y hy hscl hyx d hd hd' c
  have hx0 := zero_lt_one.trans_le hx
  have hH : 0 ≤ H := (rpow_nonneg hx0.le _).trans hh
  have hwidth := (rpow_le_rpow_of_exponent_le hx (show (7/12:ℝ) ≤ 7/12 + ε by linarith)).trans hh
  obtain ⟨hm,hb⟩ := hcenter H hwidth hu
  let P := primeWindow X H
  have hp (p : ℕ) (h : p ∈ P) : p.Prime ∧ X < p ∧ (p:ℝ) ≤ 2*X := by
    obtain ⟨h₁,h₂,h₃⟩ := (primeWindow_mem hx0.le hH p).mp h
    exact ⟨h₁,h₂,by linarith⟩
  have herr := hpool Y hy hscl hyx P hp hm d hd hd' c
  have h2 := double_saving (D := D) hl
  have ht : (log X)^(-(D+1)) ≤ (log X)^(-D) :=
    rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  refine le_trans ?_ (herr.trans (mul_le_mul_of_nonneg_left ht (by positivity)))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro a ha
  obtain ⟨ha,hbad⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨ha, ?_⟩
  let t := ∑ p ∈ P, if IsPrimitiveRoot (a : ZMod p) (p - 1) then (1:ℝ) else 0
  let b := ∑ p ∈ P, (Nat.totient (p-1):ℝ) / ((p-1:ℕ):ℝ)
  change (P.card:ℝ) * (log X)^(-D) < |t - artinConstant * P.card| at hbad
  change |b - artinConstant * P.card| ≤ (P.card:ℝ) * (log X)^(-(D+1)) at hb
  change (P.card:ℝ) * (log X)^(-(D+1)) < |t - b|
  linarith only [hbad, hb, abs_sub_le t b (artinConstant * P.card),
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) P.card)]

end Artin
