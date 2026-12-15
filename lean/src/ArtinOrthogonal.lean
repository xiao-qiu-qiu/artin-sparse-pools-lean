import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Cast.Prod
import Mathlib.Tactic.Positivity

/-! Finite near-orthogonality for one nonprincipal character per prime. -/

open Finset
open scoped ComplexConjugate

namespace Artin

private lemma norm_partial_sum_le_period {m : ℕ} (hm : 0 < m) (f : ℕ → ℂ)
    (hbound : ∀ n, ‖f n‖ ≤ 1) (hperiod : ∀ n, f (m + n) = f n)
    (hzero : ∑ n ∈ range m, f n = 0) (N : ℕ) :
    ‖∑ n ∈ range N, f n‖ ≤ (m : ℝ) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases lt_or_ge N m with hlt | hle
    · calc
        _ ≤ ∑ _n ∈ range N, (1 : ℝ) := norm_sum_le_of_le _ fun n _ => hbound n
        _ = (N : ℝ) := by simp
        _ ≤ (m : ℝ) := by exact_mod_cast hlt.le
    · obtain ⟨k, rfl⟩ := Nat.le.dest hle
      rw [sum_range_add, hzero, zero_add]
      simp_rw [hperiod]
      exact ih k (Nat.lt_add_of_pos_left hm)

private lemma character_cross_sum {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (χ : DirichletCharacter ℂ p) (ψ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ range N, χ (n : ZMod p) * conj (ψ (n : ZMod q))‖ ≤ ((p * q : ℕ) : ℝ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  refine norm_partial_sum_le_period (Nat.mul_pos hp.pos hq.pos)
    (fun n => χ (n : ZMod p) * conj (ψ (n : ZMod q))) ?_ ?_ ?_ N
  · intro n
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)).trans (χ.norm_le_one _)
  · intro n
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, mul_zero, zero_add]
  · let e := ZMod.chineseRemainder ((Nat.coprime_primes hp hq).mpr hne)
    calc
      _ = ∑ x : ZMod (p * q), χ (e x).1 * conj (ψ (e x).2) := by
        refine sum_bij' (fun n _ => (n : ZMod (p * q))) (fun x _ => x.val)
          (fun _ _ => mem_univ _) (fun x _ => mem_range.mpr x.val_lt)
          (fun _ h => ZMod.val_natCast_of_lt (mem_range.mp h))
          (fun x _ => ZMod.natCast_zmod_val x) ?_
        intro n _
        rw [map_natCast e, Prod.fst_natCast, Prod.snd_natCast]
      _ = ∑ x : ZMod p × ZMod q, χ x.1 * conj (ψ x.2) :=
        Fintype.sum_equiv e.toEquiv _ _ fun _ => rfl
      _ = 0 := by
        rw [Fintype.sum_prod_type]
        simp only [← mul_sum, ← sum_mul, MulChar.sum_eq_zero_of_ne_one hχ, zero_mul]

private lemma sum_norm_sq_eq (s : Finset ℕ) (f : ℕ → ℂ) :
    ∑ i ∈ s, ‖f i‖ ^ 2 = ‖∑ i ∈ s, f i * conj (f i)‖ := by
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum]
  exact (Complex.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)).symm

private lemma gram_expansion (P : Finset ℕ) (N : ℕ) (a : ℕ → ℂ) (v : ℕ → ℕ → ℂ) :
    ∑ n ∈ range N, ‖∑ p ∈ P, a p * v p n‖ ^ 2 =
      ‖∑ p ∈ P, ∑ q ∈ P, (a p * conj (a q)) *
        ∑ n ∈ range N, v p n * conj (v q n)‖ := by
  rw [sum_norm_sq_eq]
  congr 1
  simp only [map_sum, map_mul, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun n _ => mul_mul_mul_comm _ _ _ _

private lemma gram_bound (P : Finset ℕ) (N Q : ℕ) (v : ℕ → ℕ → ℂ)
    (hdiag : ∀ p ∈ P, ‖∑ n ∈ range N, v p n * conj (v p n)‖ ≤ (N : ℝ))
    (hoff : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      ‖∑ n ∈ range N, v p n * conj (v q n)‖ ≤ (Q : ℝ) ^ 2)
    (hsize : Q ^ 2 * P.card ≤ N) (a : ℕ → ℂ) :
    ∑ n ∈ range N, ‖∑ p ∈ P, a p * v p n‖ ^ 2 ≤
      2 * (N : ℝ) * ∑ p ∈ P, ‖a p‖ ^ 2 := by
  have hcs : (∑ p ∈ P, ‖a p‖) ^ 2 ≤ (P.card : ℝ) * ∑ p ∈ P, ‖a p‖ ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq P (fun _ => (1 : ℝ)) (fun p => ‖a p‖)
  have hsize' : (Q : ℝ) ^ 2 * P.card ≤ N := by exact_mod_cast hsize
  rw [gram_expansion]
  calc
    _ ≤ ∑ p ∈ P, ((N : ℝ) * ‖a p‖ ^ 2 + (Q : ℝ) ^ 2 * (‖a p‖ * ∑ q ∈ P, ‖a q‖)) := by
      refine norm_sum_le_of_le _ fun p hp => ?_
      calc
        _ ≤ ∑ q ∈ P, ((if p = q then (N : ℝ) * ‖a p‖ ^ 2 else 0) +
            (Q : ℝ) ^ 2 * (‖a p‖ * ‖a q‖)) := by
          refine norm_sum_le_of_le _ fun q hq => ?_
          rw [norm_mul, norm_mul, Complex.norm_conj, mul_comm]
          by_cases heq : p = q
          · subst q
            rw [ite_eq_left rfl, ← sq]
            exact le_add_of_le_of_nonneg
              (mul_le_mul_of_nonneg_right (hdiag p hp) (sq_nonneg _)) (by positivity)
          · rw [ite_eq_right heq, zero_add]
            exact mul_le_mul_of_nonneg_right (hoff p hp q hq heq) (by positivity)
        _ = _ := by rw [sum_add_distrib, sum_ite_eq, ite_eq_left hp, ← mul_sum, ← mul_sum]
    _ = (N : ℝ) * (∑ p ∈ P, ‖a p‖ ^ 2) + (Q : ℝ) ^ 2 * (∑ p ∈ P, ‖a p‖) ^ 2 := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul, ← sq]
    _ ≤ (N : ℝ) * (∑ p ∈ P, ‖a p‖ ^ 2) + (N : ℝ) * (∑ p ∈ P, ‖a p‖ ^ 2) := by
      refine add_le_add_right ?_ _
      refine (mul_le_mul_of_nonneg_left hcs (sq_nonneg (Q : ℝ))).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hsize' (sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by rw [two_mul, add_mul]

-- Test the transpose on the conjugates of the character sums themselves.
private lemma dual_bound (P : Finset ℕ) (N : ℕ) (v : ℕ → ℕ → ℂ)
    (h : ∀ a : ℕ → ℂ, ∑ n ∈ range N, ‖∑ p ∈ P, a p * v p n‖ ^ 2 ≤
      2 * (N : ℝ) * ∑ p ∈ P, ‖a p‖ ^ 2) (b : ℕ → ℂ) :
    ∑ p ∈ P, ‖∑ n ∈ range N, b n * v p n‖ ^ 2 ≤
      2 * (N : ℝ) * ∑ n ∈ range N, ‖b n‖ ^ 2 := by
  let S (p : ℕ) := ∑ n ∈ range N, b n * v p n
  let T (n : ℕ) := ∑ p ∈ P, conj (S p) * v p n
  have hT : ∑ n ∈ range N, ‖T n‖ ^ 2 ≤ 2 * (N : ℝ) * ∑ p ∈ P, ‖S p‖ ^ 2 := by
    simpa only [T, Complex.norm_conj] using h (fun p => conj (S p))
  have hsum : ∑ p ∈ P, S p * conj (S p) = ∑ n ∈ range N, b n * T n := by
    simp only [T, mul_sum]
    rw [sum_comm (s := range N)]
    refine sum_congr rfl fun p _ => ?_
    unfold S
    rw [sum_mul]
    exact sum_congr rfl fun n _ => by rw [mul_assoc, mul_comm (v p n)]
  change (∑ p ∈ P, ‖S p‖ ^ 2) ≤ _
  have hS : 0 ≤ ∑ p ∈ P, ‖S p‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rcases hS.eq_or_lt with hzero | hpos
  · rw [← hzero]
    positivity
  apply le_of_mul_le_mul_right _ hpos
  rw [← sq]
  calc
    _ ≤ (∑ n ∈ range N, ‖b n‖ * ‖T n‖) ^ 2 := by
      apply (sq_le_sq₀ hS (by positivity)).mpr
      rw [sum_norm_sq_eq, hsum]
      simpa only [norm_mul] using norm_sum_le (range N) (fun n => b n * T n)
    _ ≤ (∑ n ∈ range N, ‖b n‖ ^ 2) * ∑ n ∈ range N, ‖T n‖ ^ 2 :=
      sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (∑ n ∈ range N, ‖b n‖ ^ 2) * (2 * (N : ℝ) * ∑ p ∈ P, ‖S p‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hT (sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by rw [← mul_assoc, mul_comm _ (2 * (N : ℝ))]

/-- Finite large-sieve bound for one nonprincipal character per prime up to `Q`. -/
theorem character_sum_sq_le_complex (P : Finset ℕ) (χ : ∀ p : ℕ, DirichletCharacter ℂ p)
    (N Q : ℕ) (hp : ∀ p ∈ P, p.Prime) (hχ : ∀ p ∈ P, χ p ≠ 1)
    (hQ : ∀ p ∈ P, p ≤ Q) (hN : Q ^ 3 ≤ N) (b : ℕ → ℂ) :
    ∑ p ∈ P, ‖∑ n ∈ range N, b n * χ p (n : ZMod p)‖ ^ 2 ≤
      2 * (N : ℝ) * ∑ n ∈ range N, ‖b n‖ ^ 2 := by
  have hcard : P.card ≤ Q := by
    have hsub : P ⊆ Icc 1 Q := fun p h => mem_Icc.mpr ⟨(hp p h).pos, hQ p h⟩
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hsub
  have hsize : Q ^ 2 * P.card ≤ N :=
    (Nat.mul_le_mul_left _ hcard).trans (by simpa only [pow_succ Q 2] using hN)
  let v (p n : ℕ) := χ p (n : ZMod p)
  refine dual_bound P N v (gram_bound P N Q v ?_ ?_ hsize) b
  · intro p _
    rw [← sum_norm_sq_eq]
    calc
      _ ≤ ∑ _n ∈ range N, (1 : ℝ) := by
        refine sum_le_sum fun n _ => ?_
        exact pow_le_one₀ (norm_nonneg _) ((χ p).norm_le_one _)
      _ = (N : ℝ) := by simp
  · intro p h₁ q h₂ hne
    refine (character_cross_sum (hp p h₁) (hp q h₂) hne (χ p) (χ q) (hχ p h₁) N).trans ?_
    rw [sq]
    exact_mod_cast Nat.mul_le_mul (hQ p h₁) (hQ q h₂)

/-- Real coefficients, indexed by `0 ≤ n < N`. -/
theorem character_sum_sq_le (P : Finset ℕ) (χ : ∀ p : ℕ, DirichletCharacter ℂ p)
    (N Q : ℕ) (hp : ∀ p ∈ P, p.Prime) (hχ : ∀ p ∈ P, χ p ≠ 1)
    (hQ : ∀ p ∈ P, p ≤ Q) (hN : Q ^ 3 ≤ N) (b : ℕ → ℝ) :
    ∑ p ∈ P, ‖∑ n ∈ range N, (b n : ℂ) * χ p (n : ZMod p)‖ ^ 2 ≤
      2 * (N : ℝ) * ∑ n ∈ range N, (b n) ^ 2 := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    character_sum_sq_le_complex P χ N Q hp hχ hQ hN (fun n => (b n : ℂ))

end Artin
