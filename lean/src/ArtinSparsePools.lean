import ArtinAverage
import Mathlib.Data.Int.ModEq

/-! Average Artin theorem with a freely chosen sparse prime pool. -/

open Real Filter Finset
open scoped Classical
namespace Artin

private theorem progression_budget {Y L C D d : ℝ} (hY : 0 ≤ Y) (hL : 1 ≤ L)
    (hD : 1 ≤ D) (hd : 0 < d) (hd' : d ≤ L^C) :
    Y * exp (-((C + 2*D) * log L)) +
      2 * (5 * Y * exp (-((C + 2*D) * log L)) / L^(-D)) ≤ 11 * (Y/d) * L^(-D) := by
  have hL0 := zero_lt_one.trans_le hL
  have hpow : 0 < L^(-D) := by positivity
  have hle : L^(-D) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
  have hid : exp (-((C + 2*D) * log L)) = (L^(-D))^2 / L^C := by
    rw [rpow_def_of_pos hL0, rpow_def_of_pos hL0, sq, ← exp_add, ← exp_sub]
    congr 1
    ring
  rw [hid]
  calc
    _ = Y / L^C * L^(-D) * (L^(-D) + 10) := by field_simp; ring
    _ ≤ Y / d * L^(-D) * (1 + 10) := by gcongr
    _ = _ := by ring

/-- For all sufficiently large real `X`, the exceptional bases in every
progression have the stated bound, uniformly in the real length `Y` and
the prime pool `P`. The residue `c` is any integer. -/
theorem sparse_pools (D C δ : ℝ) (hD : 1 ≤ D) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      ∀ Y : ℝ, 0 < Y →
        K * ((log (log X))^2 / log (log (log X))) ≤ log Y → Y ≤ X / 2 →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ X < p ∧ (p : ℝ) ≤ 2 * X) →
        X^δ ≤ (P.card : ℝ) →
      ∀ d : ℕ, 0 < d → (d : ℝ) ≤ (log X)^C → ∀ c : ℤ,
        ((((Icc 1 ⌊Y⌋₊).filter fun a : ℕ => (a : ℤ) ≡ c [ZMOD (d : ℤ)]).filter fun a : ℕ =>
          (P.card : ℝ) * (log X)^(-D) <
            |(∑ p ∈ P, if IsPrimitiveRoot (a : ZMod p) (p - 1) then (1 : ℝ) else 0) -
              ∑ p ∈ P, (Nat.totient (p - 1) : ℝ) / ((p - 1 : ℕ) : ℝ)|).card : ℝ) ≤
          11 * (Y / d) * (log X)^(-D) := by
  let B := C + 2 * D
  have hB : 1 ≤ B := by unfold B; linarith
  have hB0 : 0 < B := by linarith
  refine ⟨lowerConstant B δ, by unfold lowerConstant; positivity, ?_⟩
  filter_upwards [uniform_average hB hδ, tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (0:ℝ)] with X hX hL hx
  intro Y hy hscale hYX P hp hM d hd hd' c
  obtain ⟨G,_,hdisc,havg⟩ := hX Y hy hscale hYX
  let A := (Icc 1 ⌊Y⌋₊).filter fun a : ℕ => (a : ℤ) ≡ c [ZMOD (d : ℤ)]
  have hsub : A \ G ⊆ Icc 1 ⌊Y⌋₊ \ G := by
    intro a ha
    obtain ⟨ha, hg⟩ := Finset.mem_sdiff.mp ha
    exact Finset.mem_sdiff.mpr ⟨(mem_filter.mp ha).1, hg⟩
  have hM0 : 0 < P.card := Nat.cast_pos.mp ((rpow_pos_of_pos hx δ).trans_le hM)
  have hL0 := zero_lt_one.trans_le hL
  refine (card_deviation_le P G A indicator density ((log X)^(-D))
    (5 * Y * exp (-(B * log (log X)))) (by positivity) (by positivity) hM0
    (havg P hp hM)).trans ?_
  exact (add_le_add_left ((Nat.cast_le.mpr (card_le_card hsub)).trans hdisc) _).trans
    (progression_budget hy.le hL hD (Nat.cast_pos.mpr hd) hd')

end Artin
