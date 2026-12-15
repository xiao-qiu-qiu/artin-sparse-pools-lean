import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose

namespace Artin

open Finset

/-- Assign each occurrence in a list of primes to one of the `j` coordinates. -/
private theorem prime_prod_cover (j : ℕ) (l : List ℕ) (hl : ∀ p ∈ l, Nat.Prime p) :
    ∃ T : Finset (Fin j → ℕ), T.card ≤ j ^ l.length ∧
      ∀ t : Fin j → ℕ, (∏ i, t i) = l.prod → t ∈ T := by
  classical
  induction l with
  | nil =>
    refine ⟨{fun _ => 1}, by simp, fun t ht => mem_singleton.mpr ?_⟩
    funext i
    apply Nat.eq_one_of_dvd_one
    simpa only [ht, List.prod_nil] using dvd_prod_of_mem t (mem_univ i)
  | cons p l ih =>
    have hp := hl p (List.mem_cons_self ..)
    obtain ⟨T, hcard, hcover⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    let addFactor (i : Fin j) (v : Fin j → ℕ) (k : Fin j) := (if k = i then p else 1) * v k
    refine ⟨univ.biUnion (fun i => T.image (addFactor i)), ?_, ?_⟩
    · refine (card_biUnion_le_card_mul _ _ (j ^ l.length)
        (fun _ _ => card_image_le.trans hcard)).trans ?_
      simp [pow_succ']
    · intro t ht
      rw [List.prod_cons] at ht
      have hd : p ∣ (∏ i, t i) := ⟨l.prod, ht⟩
      obtain ⟨i, _, a, ha⟩ := (hp.prime.dvd_finsetProd_iff t).mp hd
      let v (k : Fin j) := if k = i then a else t k
      have hv : addFactor i v = t := by
        funext k
        by_cases h : k = i <;> simp [addFactor, v, h, ha]
      refine mem_biUnion.mpr ⟨i, mem_univ i, mem_image.mpr ⟨v, hcover v ?_, hv⟩⟩
      apply Nat.mul_left_cancel hp.pos
      rw [← hv] at ht
      simpa only [addFactor, prod_mul_distrib, Fintype.prod_ite_eq'] using ht

private theorem primeFactorsList_length_prod_le {j W : ℕ} (t : Fin j → ℕ)
    (ht : ∀ i, t i ≠ 0) (hw : ∀ i, (t i).primeFactorsList.length ≤ W)
    (I : Finset (Fin j)) :
    (∏ i ∈ I, t i).primeFactorsList.length ≤ I.card * W := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hI : (∏ k ∈ I, t k) ≠ 0 := prod_ne_zero_iff.mpr fun k _ => ht k
    rw [prod_insert hi, (Nat.perm_primeFactorsList_mul (ht i) hI).length_eq,
      List.length_append, card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm _ W]
    exact Nat.add_le_add (hw i) ih

/-- Bound the multiplicity of a product of `j` elements split into a bounded factor
and a factor with at most `W` prime factors counted with multiplicity. -/
theorem card_prod_fiber_le {j W S : ℕ} (hj : 1 ≤ j) (U : Finset ℕ)
    (hpos : ∀ a ∈ U, 0 < a)
    (hfac : ∀ a ∈ U, ∃ s t : ℕ, a = s * t ∧ s ≤ S ∧ t.primeFactorsList.length ≤ W)
    (n : ℕ) :
    ((Finset.univ : Finset (Fin j → ↥U)).filter (fun x => (∏ i, (x i : ℕ)) = n)).card ≤
      S ^ j * j ^ (j * W) := by
  classical
  choose s t hst using fun a : ↥U => hfac a a.property
  have hstpos (a : ↥U) : 0 < s a * t a := (hst a).1 ▸ hpos a a.property
  let F := (univ : Finset (Fin j → ↥U)).filter (fun x => (∏ i, (x i : ℕ)) = n)
  let f (x : Fin j → ↥U) (i : Fin j) := s (x i)
  let g (x : Fin j → ↥U) (i : Fin j) := t (x i)
  have hcard : (F.image f).card ≤ S ^ j := by
    have hsub : F.image f ⊆ Fintype.piFinset (fun _ : Fin j => Ioc 0 S) := by
      intro b hb
      obtain ⟨x, _, rfl⟩ := mem_image.mp hb
      exact Fintype.mem_piFinset.mpr fun i =>
        mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_right (hstpos (x i)), (hst (x i)).2.1⟩
    simpa using card_le_card hsub
  have hprod (x : Fin j → ↥U) (hx : x ∈ F) : (∏ i, f x i) * (∏ i, g x i) = n := by
    rw [← prod_mul_distrib]
    exact (prod_congr rfl fun i _ => (hst (x i)).1.symm).trans (mem_filter.mp hx).2
  rw [Nat.mul_comm]
  refine (card_le_mul_card_image (f := f) F (j ^ (j * W)) ?_).trans (Nat.mul_le_mul_left _ hcard)
  intro b hb
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
  -- The representative x fixes the product of the remaining factors throughout this fiber.
  let m := ∏ i, g x i
  have hg (i : Fin j) : g x i ≠ 0 := (Nat.pos_of_mul_pos_left (hstpos (x i))).ne'
  have hm : m ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hg i
  have hlen : m.primeFactorsList.length ≤ j * W := by
    simpa only [card_fin] using
      primeFactorsList_length_prod_le (g x) hg (fun i => (hst (x i)).2.2) univ
  obtain ⟨T, hT, hcover⟩ := prime_prod_cover j m.primeFactorsList
    (fun _ hp => Nat.prime_of_mem_primeFactorsList hp)
  refine (card_le_card_of_injOn (t := T) g ?_ ?_).trans (hT.trans (Nat.pow_le_pow_right hj hlen))
  · intro y hy
    obtain ⟨hy, hf⟩ := mem_filter.mp hy
    apply hcover
    rw [Nat.prod_primeFactorsList hm]
    have hfx : (∏ i, f x i) ≠ 0 :=
      prod_ne_zero_iff.mpr fun i _ => (Nat.pos_of_mul_pos_right (hstpos (x i))).ne'
    apply Nat.mul_left_cancel (Nat.pos_of_ne_zero hfx)
    have heq := hprod y hy
    rw [hf] at heq
    exact heq.trans (hprod x hx).symm
  · intro y hy z hz heq
    have hf := (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm
    funext i
    apply Subtype.ext
    exact (hst (y i)).1.trans
      ((congrArg₂ Nat.mul (congrFun hf i) (congrFun heq i)).trans (hst (z i)).1.symm)

end Artin
