import ArtinOrthogonal
import ArtinMoment
import ArtinFibers

open Finset Real

namespace Artin

/-- Outside a single exceptional set, every nonprincipal character satisfies
the prescribed bound on the sum over `U`. -/
theorem exists_bad_primes (P U : Finset ℕ) (j W S : ℕ) (X Y T : ℝ)
    (hX : 0 ≤ X) (hY : 1 ≤ Y)
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ 2 * X)
    (hj : 1 ≤ j) (hN : (2 * X) ^ 3 ≤ Y ^ j)
    (hU : ∀ a ∈ U, 0 < a ∧ (a : ℝ) ≤ Y)
    (hfac : ∀ a ∈ U, ∃ s t : ℕ, a = s * t ∧ s ≤ S ∧ t.primeFactorsList.length ≤ W) :
    ∃ B : Finset ℕ,
      (B.card : ℝ) ≤ 4 * ((S : ℝ) ^ j * (j : ℝ) ^ (j * W)) * exp (2 * j * T) ∧
      ∀ p ∈ P, p ∉ B → ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 →
        ‖∑ a ∈ U, χ (a : ZMod p)‖ ≤ Y * exp (-T) := by
  classical
  let bad (p : ℕ) (χ : DirichletCharacter ℂ p) :=
    χ ≠ 1 ∧ Y * exp (-T) < ‖∑ a ∈ U, χ (a : ZMod p)‖
  let B := P.filter fun p => ∃ χ, bad p χ
  refine ⟨B, ?_, ?_⟩
  · have hB : B ⊆ P := filter_subset _ _
    have hw : ∀ p ∈ B, ∃ χ, bad p χ := fun _ h => (mem_filter.mp h).2
    choose! χ hχ using hw
    let Q := ⌊2 * X⌋₊
    let N := ⌊Y ^ j⌋₊ + 1
    have hlt : Y ^ j < (N : ℝ) := Nat.lt_succ_floor _
    have hle : (N : ℝ) ≤ 2 * Y ^ j := by
      rw [two_mul, show N = ⌊Y ^ j⌋₊ + 1 from rfl, Nat.cast_add, Nat.cast_one]
      exact add_le_add (Nat.floor_le (by positivity)) (one_le_pow₀ hY)
    have hQN : Q ^ 3 ≤ N := by
      have hQ : (Q : ℝ) ≤ 2 * X := Nat.floor_le (by positivity)
      have hpow := (pow_le_pow_left₀ (Nat.cast_nonneg _) hQ 3).trans (hN.trans hlt.le)
      exact_mod_cast hpow
    have hcard : (U.card : ℝ) ≤ Y := by
      have hsub : U ⊆ Icc 1 ⌊Y⌋₊ := fun a ha =>
        mem_Icc.mpr ⟨(hU a ha).1, Nat.le_floor (hU a ha).2⟩
      have hc : U.card ≤ ⌊Y⌋₊ := by
        simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hsub
      exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
    refine exceptional_moment χ hY (fun a ha => (hU a ha).2) hcard hlt hle ?_
      (fun p hp => (hχ p hp).2.le) ?_
    · intro n
      unfold multiplicity
      exact_mod_cast card_prod_fiber_le hj U (fun a ha => (hU a ha).1) hfac n
    · exact character_sum_sq_le B χ N Q (fun p hp => (hP p (hB hp)).1)
        (fun p hp => (hχ p hp).1) (fun p hp => Nat.le_floor (hP p (hB hp)).2) hQN
  · intro p hp hgood χ hχ
    exact le_of_not_gt fun h => hgood (mem_filter.mpr ⟨hp, χ, hχ, h⟩)

end Artin
