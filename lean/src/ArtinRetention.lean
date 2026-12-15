import Mathlib.Analysis.SpecialFunctions.Log.Basic
import ArtinRankin

/-! An additive cost on prime occurrences controls both the rough part and
the size of the smooth part. Its exponential admits a finite Euler bound. -/

noncomputable section
open Finset Real
namespace Artin

def cost (r u : ℝ) (p : ℕ) : ℝ := if (p : ℝ) ≤ r then 1/4 else u

def retained (N : ℕ) (r u H : ℝ) : Finset ℕ :=
  (Icc 1 N).filter fun a => (a.primeFactorsList.map (cost r u)).sum ≤ H

private theorem split_factors {r u : ℝ} (hr : 1 ≤ r) (hu : 0 < u)
    (l : List ℕ) (hl : ∀ p ∈ l, Nat.Prime p) :
    ∃ s : ℕ, ∃ t : List ℕ, l.prod = s * t.prod ∧ (∀ p ∈ t, Nat.Prime p) ∧
      (s : ℝ) ≤ exp (4 * (l.map (cost r u)).sum * log r) ∧
      (t.length : ℝ) * u ≤ (l.map (cost r u)).sum := by
  induction l with
  | nil => exact ⟨1, [], by simp⟩
  | cons p l ih =>
    obtain ⟨s,t,hs,ht,hsize,hlength⟩ := ih (fun q hq => hl q (by simp [hq]))
    have hr0 : 0 < r := by linarith
    have hlog := log_nonneg hr
    by_cases hp : (p : ℝ) ≤ r
    · refine ⟨p*s,t,by simp [hs, mul_assoc],ht,?_,?_⟩
      · simp only [Nat.cast_mul, List.map_cons, List.sum_cons, cost, ite_eq_left hp]
        calc
          _ ≤ r * exp (4 * (l.map (cost r u)).sum * log r) :=
            mul_le_mul hp hsize (Nat.cast_nonneg _) hr0.le
          _ = _ := by
            conv_lhs => lhs; rw [← exp_log hr0]
            rw [← exp_add]
            unfold cost
            congr 1
            ring
      · rw [List.map_cons, List.sum_cons, show cost r u p = 1/4 from ite_eq_left hp]
        linarith
    · refine ⟨s,p::t,by simp [hs, mul_left_comm],?_,?_,?_⟩
      · simp only [List.forall_mem_cons]
        exact ⟨hl p (by simp), ht⟩
      · rw [List.map_cons, List.sum_cons, show cost r u p = u from ite_eq_right hp]
        exact hsize.trans (exp_le_exp.mpr (by nlinarith [mul_nonneg hu.le hlog]))
      · rw [List.map_cons, List.sum_cons, show cost r u p = u from ite_eq_right hp,
          List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith

theorem retained_factor {N W : ℕ} {r u H : ℝ} (hr : 1 ≤ r) (hu : 0 < u)
    (hW : H ≤ (W : ℝ) * u) {a : ℕ} (ha : a ∈ retained N r u H) :
    ∃ s t : ℕ, a = s * t ∧ s ≤ ⌊exp (4 * H * log r)⌋₊ ∧ t.primeFactorsList.length ≤ W := by
  obtain ⟨ha,hcost⟩ := mem_filter.mp ha
  have ha0 : a ≠ 0 := (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp ha).1)
  obtain ⟨s,t,hs,ht,hsize,hlength⟩ := split_factors hr hu a.primeFactorsList
    (fun _ hp => Nat.prime_of_mem_primeFactorsList hp)
  rw [Nat.prod_primeFactorsList ha0] at hs
  refine ⟨s, t.prod, hs, Nat.le_floor (hsize.trans (exp_le_exp.mpr ?_)), ?_⟩
  · have := log_nonneg hr
    gcongr
  · rw [← (Nat.primeFactorsList_unique rfl ht).length_eq]
    exact_mod_cast (le_of_mul_le_mul_right (hlength.trans (hcost.trans hW)) hu)

private theorem exp_sum_list (f : ℕ → ℝ) (l : List ℕ) :
    exp (l.map f).sum = (l.map fun p => exp (f p)).prod := by
  induction l with
  | nil => simp
  | cons p l ih => simp [exp_add, ih]

theorem discarded_bound {N : ℕ} {Y r u H A : ℝ}
    (hY : (N : ℝ) ≤ Y)
    (hweight : ∑ a ∈ Icc 1 N,
        (a.primeFactorsList.map fun p => exp (cost r u p)).prod / (a : ℝ) ≤ exp A) :
    (((Icc 1 N \ retained N r u H).card) : ℝ) ≤ Y * exp (A - H) := by
  have hY0 : 0 ≤ Y := (Nat.cast_nonneg _).trans hY
  let B := Icc 1 N \ retained N r u H
  let w (a : ℕ) := exp (a.primeFactorsList.map (cost r u)).sum / (a : ℝ)
  have hw : ∑ a ∈ B, w a ≤ exp A := by
    refine (sum_le_sum_of_subset_of_nonneg (sdiff_subset (t := retained N r u H))
      (fun a _ _ => show 0 ≤ w a by unfold w; positivity)).trans ?_
    simpa only [w, exp_sum_list] using hweight
  rw [exp_sub, ← mul_div_assoc, le_div_iff₀ (exp_pos H)]
  calc
    _ = ∑ _a ∈ B, exp H := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ B, Y * w a := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨ha,hbad⟩ := mem_sdiff.mp ha
      have hpos : 0 < (a : ℝ) := by exact_mod_cast (mem_Icc.mp ha).1
      have hle : (a : ℝ) ≤ Y := (Nat.cast_le.mpr (mem_Icc.mp ha).2).trans hY
      have hc : H ≤ (a.primeFactorsList.map (cost r u)).sum :=
        le_of_not_ge (fun h => hbad (mem_filter.mpr ⟨ha,h⟩))
      unfold w
      rw [← mul_div_assoc, le_div_iff₀ hpos, mul_comm (exp H)]
      exact mul_le_mul hle (exp_le_exp.mpr hc) (exp_pos _).le hY0
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hw hY0

theorem cost_weight {r u V : ℝ} (hu : 1/4 ≤ u)
    (hlarge : u = 1/4 ∨ exp u ≤ r / 2)
    {N : ℕ} (hpr : ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹ ≤ V) :
    (∀ p ∈ Nat.primesLE N, 0 ≤ exp (cost r u p) ∧ exp (cost r u p) ≤ 3/4 * (p : ℝ)) ∧
    4 * (∑ p ∈ Nat.primesLE N, exp (cost r u p) / (p : ℝ)) ≤ 4 * exp u * V := by
  have hsmall : exp (1/4) ≤ 3/2 := by
    apply (le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3/2)).mp
    have := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3/2 by norm_num)
    norm_num at this
    linarith
  constructor
  · intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    refine ⟨(exp_pos _).le, ?_⟩
    unfold cost
    split
    · linarith
    · rcases hlarge with rfl | h <;> linarith
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hpr (exp_pos _).le)
    rw [mul_sum]
    refine sum_le_sum fun p _ => ?_
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact exp_le_exp.mpr (by unfold cost; split <;> first | exact hu | exact le_rfl)

theorem discarded_le {Y r u V H D : ℝ} (hY : 0 ≤ Y) (hu : 1/4 ≤ u)
    (hlarge : u = 1/4 ∨ exp u ≤ r / 2)
    (hpr : ∑ p ∈ Nat.primesLE ⌊Y⌋₊, (p : ℝ)⁻¹ ≤ V)
    (hbudget : 4 * exp u * V ≤ H - D) :
    ((Icc 1 ⌊Y⌋₊ \ retained ⌊Y⌋₊ r u H).card : ℝ) ≤ Y * exp (-D) := by
  obtain ⟨hweight, hsum⟩ := cost_weight hu hlarge hpr
  have h := rankin_euler_bound _ _ hweight
  exact (discarded_bound (Nat.floor_le hY) h).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hY)

end Artin
