import ArtinWindow
import Conjectures.Goldbach.GrhProgressionError

namespace Artin

theorem progression_of_zeros
    (hz : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    CaiGrhPrimeAP.GrhPsiHyp :=
  Conjectures.Goldbach.GrhProgressionError hz

end Artin
