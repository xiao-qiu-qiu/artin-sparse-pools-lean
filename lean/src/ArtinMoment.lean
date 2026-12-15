import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The coefficients of the power of a character sum count ordered products.
Only one character per exceptional prime is used. -/

noncomputable section
open Finset Real
namespace Artin

def multiplicity (U : Finset ℕ) (j n : ℕ) : ℝ :=
  ((univ : Finset (Fin j → ↥U)).filter fun x => (∏ i, (x i : ℕ)) = n).card

private theorem tuple_mem {U : Finset ℕ} {j N : ℕ} {Y : ℝ}
    (hU : ∀ a ∈ U, (a : ℝ) ≤ Y) (hN : Y ^ j < N) :
    ∀ x ∈ (univ : Finset (Fin j → ↥U)), (∏ i, (x i : ℕ)) ∈ range N := by
  intro x _
  rw [mem_range, ← Nat.cast_lt (α := ℝ), Nat.cast_prod]
  apply lt_of_le_of_lt _ hN
  simpa using prod_le_prod₀ (s := (univ : Finset (Fin j)))
    (f := fun i => ((x i : ℕ) : ℝ)) (g := fun _ => Y)
    (fun _ _ => Nat.cast_nonneg _) (fun i _ => hU _ (x i).property)

theorem product_power {U : Finset ℕ} {j N : ℕ} {Y : ℝ}
    (hU : ∀ a ∈ U, (a : ℝ) ≤ Y) (hN : Y ^ j < N)
    {p : ℕ} (χ : DirichletCharacter ℂ p) :
    (∑ a ∈ U, χ (a : ZMod p)) ^ j =
      ∑ n ∈ range N, (multiplicity U j n : ℂ) * χ (n : ZMod p) := by
  classical
  rw [← sum_coe_sort U (fun a : ℕ => χ (a : ZMod p)), Fintype.sum_pow,
    ← sum_fiberwise_of_maps_to (tuple_mem hU hN)]
  refine sum_congr rfl fun n _ => ?_
  simp only [multiplicity, Complex.ofReal_natCast, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun x hx => ?_
  rw [← (mem_filter.mp hx).2, Nat.cast_prod, map_prod]

theorem product_energy {U : Finset ℕ} {j N : ℕ} {Y F : ℝ}
    (hU : ∀ a ∈ U, (a : ℝ) ≤ Y) (hN : Y ^ j < N)
    (hF : ∀ n, multiplicity U j n ≤ F) :
    ∑ n ∈ range N, multiplicity U j n ^ 2 ≤ F * (U.card : ℝ) ^ j := by
  have mass : ∑ n ∈ range N, multiplicity U j n = (U.card : ℝ) ^ j := by
    simpa [multiplicity, Fintype.card_fun] using
      sum_fiberwise_of_maps_to (tuple_mem hU hN) (fun _ => (1 : ℝ))
  rw [← mass, mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hF n) (Nat.cast_nonneg _)

/-- The moment length can absorb the cost of an entire common period for each
pair of distinct primes. The ceiling in the moment order loses only one unit. -/
theorem exceptional_moment {P U : Finset ℕ} {j N : ℕ} {Y F T : ℝ}
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p)
    (hY : 1 ≤ Y) (hU : ∀ a ∈ U, (a : ℝ) ≤ Y) (hcard : (U.card : ℝ) ≤ Y)
    (hN : Y ^ j < N) (hN' : (N : ℝ) ≤ 2 * Y ^ j)
    (hF : ∀ n, multiplicity U j n ≤ F)
    (hbad : ∀ p ∈ P, Y * exp (-T) ≤ ‖∑ a ∈ U, χ p (a : ZMod p)‖)
    (horth : ∀ b : ℕ → ℝ,
      ∑ p ∈ P, ‖∑ n ∈ range N, (b n : ℂ) * χ p (n : ZMod p)‖ ^ 2 ≤
        2 * (N : ℝ) * ∑ n ∈ range N, (b n) ^ 2) :
    (P.card : ℝ) ≤ 4 * F * exp (2 * j * T) := by
  have hF0 : 0 ≤ F := (Nat.cast_nonneg _).trans (hF 0)
  have hY0 : 0 < Y := by linarith
  have identity : ((Y * exp (-T)) ^ j) ^ 2 * exp (2 * j * T) = (Y ^ j) ^ 2 := by
    rw [mul_pow, mul_pow, ← exp_nat_mul, ← exp_nat_mul, mul_assoc, ← exp_add]
    push_cast
    ring_nf
    simp
  apply le_of_mul_le_mul_right _ (show 0 < ((Y * exp (-T)) ^ j) ^ 2 by positivity)
  calc
    _ = ∑ _p ∈ P, ((Y * exp (-T)) ^ j) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ P, ‖∑ n ∈ range N,
          (multiplicity U j n : ℂ) * χ p (n : ZMod p)‖ ^ 2 := by
      refine sum_le_sum fun p hp => ?_
      rw [← product_power hU hN, norm_pow]
      exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (hbad p hp) j) 2
    _ ≤ _ := horth _
    _ ≤ 2 * (2 * Y ^ j) * (F * Y ^ j) := by
      apply mul_le_mul (by gcongr) _ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      exact (product_energy hU hN hF).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard j) hF0)
    _ = 4 * F * (Y ^ j) ^ 2 := by ring
    _ = _ := by rw [← identity]; ring

end Artin
