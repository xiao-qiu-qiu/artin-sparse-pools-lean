import ArtinProgressions
import Main

open Filter Finset Real
open scoped Classical
namespace Artin

theorem progression_input : CaiGrhPrimeAP.GrhPsiHyp :=
  progression_of_zeros LFunction_eq_zero_re

/-- The average Artin theorem for the full interval `(X, X + H]`. -/
theorem short_window (D C ε : ℝ) (hD : 1 ≤ D) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      ∀ H : ℝ, X ^ (7/12 + ε) ≤ H → H ≤ X →
      ∀ Y : ℝ, 0 < Y →
        K * ((log (log X))^2 / log (log (log X))) ≤ log Y → Y ≤ X / 2 →
      ∀ d : ℕ, 0 < d → (d : ℝ) ≤ (log X)^C → ∀ c : ℤ,
        let P := primeWindow X H
        ((((Icc 1 ⌊Y⌋₊).filter fun a : ℕ => (a : ℤ) ≡ c [ZMOD (d : ℤ)]).filter fun a : ℕ =>
          (P.card : ℝ) * (log X)^(-D) <
            |(∑ p ∈ P, if IsPrimitiveRoot (a : ZMod p) (p - 1) then (1 : ℝ) else 0) -
              artinConstant * P.card|).card : ℝ) ≤ 11 * (Y / d) * (log X)^(-D) :=
  short_window_of_ap progression_input D C ε hD hC hε

end Artin
