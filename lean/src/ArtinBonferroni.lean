import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Ring

namespace Artin

open Finset

private noncomputable def elementary (P : Finset ℕ) (w : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ S ∈ P.powersetCard j, ∏ r ∈ S, w r

private noncomputable def alternating (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, (-1 : ℝ) ^ j * f j

private theorem elementary_insert {P : Finset ℕ} {r : ℕ} (hr : r ∉ P) (w : ℕ → ℝ) (j : ℕ) :
    elementary (insert r P) w (j + 1) =
      elementary P w (j + 1) + w r * elementary P w j := by
  have fresh {S : Finset ℕ} (hS : S ∈ P.powersetCard j) : r ∉ S :=
    fun h => hr ((mem_powersetCard.mp hS).1 h)
  have hd : Disjoint (P.powersetCard (j + 1)) ((P.powersetCard j).image (insert r)) := by
    refine disjoint_left.mpr fun S hS h => ?_
    obtain ⟨T, _, rfl⟩ := mem_image.mp h
    exact hr ((mem_powersetCard.mp hS).1 (mem_insert_self _ _))
  have hi : Set.InjOn (insert r : Finset ℕ → Finset ℕ) ↑(P.powersetCard j) := by
    intro S hS T hT he
    simpa only [erase_insert (fresh hS), erase_insert (fresh hT)] using
      congrArg (fun U : Finset ℕ => U.erase r) he
  unfold elementary
  rw [powersetCard_succ_insert hr, sum_union hd, sum_image hi, mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun _ hS => prod_insert (fresh hS))

private theorem alternating_insert {P : Finset ℕ} {r : ℕ} (hr : r ∉ P) (w : ℕ → ℝ) (k : ℕ) :
    alternating (elementary (insert r P) w) (k + 1) =
      alternating (elementary P w) (k + 1) - w r * alternating (elementary P w) k := by
  unfold alternating
  rw [sum_range_succ', sum_range_succ' (fun j => (-1 : ℝ) ^ j * elementary P w j),
    add_sub_right_comm, mul_sum, ← sum_sub_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl fun j _ => ?_) ?_
  · rw [elementary_insert hr, pow_succ]
    ring
  · simp [elementary]

/-- The error after degrees `< k` is at most the entire degree `k` term.
The case `k = 0` initializes the recursion for both parities. -/
private theorem weighted_truncation (P : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ r ∈ P, w r ∈ Set.Icc 0 1) (k : ℕ) :
    |alternating (elementary P w) k - ∏ r ∈ P, (1 - w r)| ≤ elementary P w k := by
  induction P using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [alternating, elementary]
    | succ k =>
      have he (j : ℕ) : (∅ : Finset ℕ).powersetCard (j + 1) = ∅ :=
        powersetCard_eq_empty.mpr (by simp)
      simp [alternating, sum_range_succ', elementary, he]
  | @insert r P hr ih =>
    cases k with
    | zero =>
      have hprod := prod_nonneg (s := insert r P) (f := fun p => 1 - w p)
        (fun p hp => sub_nonneg.mpr (hw p hp).2)
      simp only [alternating, range_zero, sum_empty, zero_sub, abs_neg, abs_of_nonneg hprod,
        elementary, powersetCard_zero, sum_singleton, prod_empty]
      exact prod_le_one₀ (fun p hp => sub_nonneg.mpr (hw p hp).2)
        (fun p hp => sub_le_self _ (hw p hp).1)
    | succ k =>
      have hp := fun p (h : p ∈ P) => hw p (mem_insert_of_mem h)
      have hw0 := (hw r (mem_insert_self _ _)).1
      rw [alternating_insert hr, prod_insert hr, elementary_insert hr,
        show ∀ a b c : ℝ, a - w r * b - (1 - w r) * c = (a - c) - w r * (b - c)
          from fun _ _ _ => by ring]
      refine (abs_sub _ _).trans (add_le_add (ih hp (k + 1)) ?_)
      rw [abs_mul, abs_of_nonneg hw0]
      exact mul_le_mul_of_nonneg_left (ih hp k) hw0

private theorem elementary_factorial_le (P : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ r ∈ P, 0 ≤ w r) (k : ℕ) :
    elementary P w k * k.factorial ≤ (∑ r ∈ P, w r) ^ k := by
  induction P using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [elementary]
    | succ k =>
      rw [elementary, powersetCard_eq_empty.mpr (by simp)]
      simp
  | @insert r P hr ih =>
    cases k with
    | zero => simp [elementary]
    | succ k =>
      have hp := fun p (h : p ∈ P) => hw p (mem_insert_of_mem h)
      have hw0 := hw r (mem_insert_self _ _)
      have ht := sum_nonneg hp
      have h := pow_add_mul_le_add_pow ht
        (add_nonneg (mul_nonneg zero_le_two ht) hw0) (k + 1)
      rw [elementary_insert hr, sum_insert hr, add_comm (w r), add_mul]
      rw [Nat.add_sub_cancel] at h
      refine le_trans (add_le_add (ih hp (k + 1)) ?_) h
      rw [Nat.factorial_succ, Nat.cast_mul,
        show ∀ a b c d : ℝ, a * b * (c * d) = c * (b * d) * a from fun _ _ _ _ => by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ih hp k) (Nat.cast_nonneg _)) hw0

private noncomputable def degreeCount (A P : Finset ℕ) (hits : ℕ → Finset ℕ) (j : ℕ) : ℝ :=
  ∑ S ∈ P.powersetCard j, ((A.filter fun a => S ⊆ hits a).card : ℝ)

private theorem count_truncation (A P : Finset ℕ) (hits : ℕ → Finset ℕ)
    (hhits : ∀ a ∈ A, hits a ⊆ P) (k : ℕ) :
    |alternating (degreeCount A P hits) k - ((A.filter fun a => hits a = ∅).card : ℝ)| ≤
      degreeCount A P hits k := by
  let v (a r : ℕ) : ℝ := if r ∈ hits a then 1 else 0
  have hcount (j : ℕ) : degreeCount A P hits j = ∑ a ∈ A, elementary P (v a) j := by
    unfold degreeCount elementary
    rw [sum_comm (s := A)]
    refine sum_congr rfl fun S _ => ?_
    rw [← sum_boole]
    exact sum_congr rfl fun a _ => by simp only [v, prod_boole, subset_iff]
  have hempty (a : ℕ) (ha : a ∈ A) :
      (∏ r ∈ P, (1 - v a r)) = if hits a = ∅ then 1 else 0 := by
    by_cases he : hits a = ∅
    · simp [v, he]
    · obtain ⟨r, hr⟩ := nonempty_iff_ne_empty.mpr he
      rw [ite_eq_right he]
      exact prod_eq_zero (hhits a ha hr) (by simp [v, hr])
  simp only [alternating, hcount, mul_sum, ← sum_boole]
  rw [sum_comm, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
  rw [← hempty a ha]
  exact weighted_truncation P (v a) (fun r _ => by
    by_cases hr : r ∈ hits a <;> simp [v, hr]) k

private theorem sum_powers_le (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    (∑ j ∈ range (k + 1), x ^ j) ≤ (x + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ', pow_zero, pow_succ (x + 1), mul_add, mul_one]
    simp_rw [pow_succ, ← sum_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right ih hx)
      (one_le_pow₀ (le_add_of_nonneg_left hx))

/-- Finite Bonferroni estimate for an intersection count model with uniform error `R`. -/
theorem bonferroni (A P : Finset ℕ) (hits : ℕ → Finset ℕ) (w : ℕ → ℝ) (R : ℝ)
    (hhits : ∀ a ∈ A, hits a ⊆ P) (hw : ∀ r ∈ P, w r ∈ Set.Icc 0 1) (hR : 0 ≤ R)
    (hint : ∀ S ⊆ P, |((A.filter fun a => S ⊆ hits a).card : ℝ) -
      A.card * ∏ r ∈ S, w r| ≤ R) {k : ℕ} (hk : 0 < k) :
    |((A.filter fun a => hits a = ∅).card : ℝ) - A.card * ∏ r ∈ P, (1 - w r)| ≤
      2 * A.card * (∑ r ∈ P, w r) ^ k / k.factorial + 2 * ((P.card : ℝ) + 1) ^ k * R := by
  let N : ℝ := A.card
  let n : ℝ := P.card
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hdeg (j : ℕ) :
      |degreeCount A P hits j - N * elementary P w j| ≤ n ^ j * R := by
    rw [degreeCount, elementary, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (fun S hS => hint S (mem_powersetCard.mp hS).1)).trans ?_
    rw [sum_const, nsmul_eq_mul, card_powersetCard]
    apply mul_le_mul_of_nonneg_right _ hR
    unfold n
    exact_mod_cast Nat.choose_le_pow P.card j
  have hlow : |alternating (degreeCount A P hits) k - N * alternating (elementary P w) k| ≤
      (n + 1) ^ k * R := by
    rw [alternating, alternating, mul_sum, ← sum_sub_distrib]
    have hs : (∑ j ∈ range k, n ^ j) ≤ (n + 1) ^ k := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      exact (sum_powers_le n hn m).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left hn) (Nat.le_succ m))
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hs hR))
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [mul_left_comm N, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hdeg j
  have htop : degreeCount A P hits k ≤ (n + 1) ^ k * R + N * elementary P w k := by
    apply sub_le_iff_le_add.mp
    exact (abs_le.mp (hdeg k)).2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hn (le_add_of_nonneg_right zero_le_one) k) hR)
  have hc := (count_truncation A P hits hhits k).trans htop
  rw [abs_sub_comm] at hc
  have hm : |N * alternating (elementary P w) k - N * ∏ r ∈ P, (1 - w r)| ≤
      N * elementary P w k := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hN]
    exact mul_le_mul_of_nonneg_left (weighted_truncation P w hw k) hN
  have he : elementary P w k ≤ (∑ r ∈ P, w r) ^ k / k.factorial :=
    (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos k)).mpr
      (elementary_factorial_le P w (fun r hr => (hw r hr).1) k)
  have hd := (abs_sub_le _ _ _).trans (add_le_add hc hlow)
  refine ((abs_sub_le _ _ _).trans (add_le_add hd hm)).trans ?_
  calc
    _ = 2 * N * elementary P w k + 2 * (n + 1) ^ k * R := by ring
    _ ≤ 2 * N * ((∑ r ∈ P, w r) ^ k / k.factorial) + 2 * (n + 1) ^ k * R :=
      add_le_add_left (mul_le_mul_of_nonneg_left he (mul_nonneg zero_le_two hN)) _
    _ = _ := by rw [← mul_div_assoc]

end Artin
