import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.Finite.Basic

namespace Artin

open Finset

/-- Prime divisors of `p - 1` for which the primitive-root test fails. -/
def hits (p a : ℕ) : Finset ℕ :=
  (p - 1).primeFactors.filter fun r => (a : ZMod p) ^ ((p - 1) / r) = 1

theorem hits_subset (p a : ℕ) : hits p a ⊆ (p - 1).primeFactors :=
  filter_subset _ _

variable {p a : ℕ} {A S : Finset ℕ} {R : ℝ}

private theorem cast_ne_zero (ha : 0 < a) (hap : a < p) : (a : ZMod p) ≠ 0 :=
  fun h => (Nat.not_dvd_of_pos_of_lt ha hap) ((ZMod.natCast_eq_zero_iff a p).mp h)

private theorem index_ne_zero {m n : ℕ} (hn : 0 < n) (hm : m ∣ n) : n / m ≠ 0 :=
  Nat.div_ne_zero_iff.mpr ⟨(Nat.pos_of_dvd_of_pos hm hn).ne', Nat.le_of_dvd hn hm⟩

private theorem hits_eq_primeFactors (hp : p.Prime) (ha : 0 < a) (hap : a < p) :
    hits p a = ((p - 1) / orderOf (a : ZMod p)).primeFactors := by
  have : Fact p.Prime := ⟨hp⟩
  have hn := Nat.sub_pos_of_lt hp.one_lt
  have ho := ZMod.orderOf_dvd_card_sub_one (cast_ne_zero ha hap)
  have hsub := Nat.primeFactors_mono (Nat.div_dvd_of_dvd ho) hn.ne'
  ext r
  by_cases hr : r ∈ (p - 1).primeFactors
  · rw [hits, mem_filter, and_iff_right hr, ← orderOf_dvd_iff_pow_eq_one,
      Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_primeFactors hr),
      Nat.mem_primeFactors_of_ne_zero (index_ne_zero hn ho),
      and_iff_right (Nat.prime_of_mem_primeFactors hr), Nat.dvd_div_iff_mul_dvd ho, mul_comm]
  · exact iff_of_false (mt (fun h => hits_subset p a h) hr) (mt (fun h => hsub h) hr)

theorem isPrimitiveRoot_iff_hits_eq_empty (hp : p.Prime) (ha : 0 < a) (hap : a < p) :
    IsPrimitiveRoot (a : ZMod p) (p - 1) ↔ hits p a = ∅ := by
  have : Fact p.Prime := ⟨hp⟩
  have hn := Nat.sub_pos_of_lt hp.one_lt
  have ho := ZMod.orderOf_dvd_card_sub_one (cast_ne_zero ha hap)
  rw [IsPrimitiveRoot.iff_orderOf, hits_eq_primeFactors hp ha hap,
    Nat.primeFactors_eq_empty, or_iff_right (index_ne_zero hn ho)]
  exact ⟨fun h => by rw [h, Nat.div_self hn], fun h => Nat.eq_of_dvd_of_div_eq_one ho h⟩

open scoped Classical in
theorem primitiveRoot_indicator_eq (hp : p.Prime) (ha : 0 < a) (hap : a < p) :
    (if IsPrimitiveRoot (a : ZMod p) (p - 1) then (1 : ℝ) else 0) =
      if hits p a = ∅ then 1 else 0 := by
  simp only [isPrimitiveRoot_iff_hits_eq_empty hp ha hap]

private theorem prod_dvd_of_subset {n : ℕ} (h : S ⊆ n.primeFactors) : (∏ r ∈ S, r) ∣ n :=
  (prod_dvd_prod_of_subset _ _ (fun r => r) h).trans (Nat.prod_primeFactors_dvd n)

private theorem subset_hits_iff (hp : p.Prime) (ha : 0 < a) (hap : a < p)
    (hS : S ⊆ (p - 1).primeFactors) :
    S ⊆ hits p a ↔ (a : ZMod p) ^ ((p - 1) / ∏ r ∈ S, r) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ho := ZMod.orderOf_dvd_card_sub_one (cast_ne_zero ha hap)
  rw [hits_eq_primeFactors hp ha hap, ← orderOf_dvd_iff_pow_eq_one,
    Nat.dvd_div_iff_mul_dvd (prod_dvd_of_subset hS), mul_comm, ← Nat.dvd_div_iff_mul_dvd ho]
  refine ⟨prod_dvd_of_subset, fun hd r hr => ?_⟩
  exact (Nat.prime_of_mem_primeFactors (hS hr)).mem_primeFactors
    ((dvd_prod_of_mem (fun r => r) hr).trans hd) (index_ne_zero (Nat.sub_pos_of_lt hp.one_lt) ho)

local instance (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n where
  prim := ⟨_, Complex.isPrimitiveRoot_exp n NeZero.out⟩
  cyc := rootsOfUnity.isCyclic ℂ n

open scoped Classical

private theorem card_characters (hp : p.Prime) :
    Nat.card (DirichletCharacter ℂ p) = p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, Nat.totient_prime hp]

/-- Exactly `k` of the characters become principal on taking the `k`th power. -/
private theorem card_principal_powers (hp : p.Prime) {k : ℕ} (hk : k ∣ p - 1) :
    (univ.filter fun χ : DirichletCharacter ℂ p => χ ^ k = 1).card = k := by
  have : Fact p.Prime := ⟨hp⟩
  let e := (DirichletCharacter.mulEquiv_units ℂ p).some.symm
  have : IsCyclic (DirichletCharacter ℂ p) := isCyclic_of_surjective e e.surjective
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  change Nat.card (powMonoidHom k : DirichletCharacter ℂ p →* DirichletCharacter ℂ p).ker = k
  rw [IsCyclic.card_powMonoidHom_ker, card_characters hp, Nat.gcd_eq_right hk]

private theorem sum_character_powers (hp : p.Prime) (hA : ∀ a ∈ A, 0 < a ∧ a < p)
    (hS : S ⊆ (p - 1).primeFactors) :
    (∑ χ : DirichletCharacter ℂ p, ∑ a ∈ A, (χ ^ ((p - 1) / ∏ r ∈ S, r)) (a : ZMod p)) =
      ((A.filter fun a => S ⊆ hits p a).card : ℂ) * ↑(p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hk := index_ne_zero (Nat.sub_pos_of_lt hp.one_lt) (prod_dvd_of_subset hS)
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun a ha => ?_
  simp only [subset_hits_iff hp (hA a ha).1 (hA a ha).2 hS, MulChar.pow_apply' _ hk,
    ← map_pow, DirichletCharacter.sum_characters_eq, Nat.totient_prime hp]

private theorem character_error (hp : p.Prime) (hA : ∀ a ∈ A, 0 < a ∧ a < p)
    (hR : 0 ≤ R) (hχ : ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 →
      ‖∑ a ∈ A, χ (a : ZMod p)‖ ≤ R) (k : ℕ) :
    ‖∑ χ : DirichletCharacter ℂ p, ((∑ a ∈ A, (χ ^ k) (a : ZMod p)) -
        if χ ^ k = 1 then (A.card : ℂ) else 0)‖ ≤ ↑(p - 1) * R := by
  have : Fact p.Prime := ⟨hp⟩
  calc
    _ ≤ ∑ _χ : DirichletCharacter ℂ p, R := by
      refine norm_sum_le_of_le _ fun χ _ => ?_
      by_cases h : χ ^ k = 1
      · rw [ite_eq_left h, h]
        have hprincipal : ∑ a ∈ A, (1 : DirichletCharacter ℂ p) (a : ZMod p) = A.card := by
          refine (sum_congr rfl (g := fun _ => (1 : ℂ)) fun a ha => ?_).trans (by simp)
          exact MulChar.one_apply (isUnit_iff_ne_zero.mpr (cast_ne_zero (hA a ha).1 (hA a ha).2))
        rwa [hprincipal, sub_self, norm_zero]
      · rw [ite_eq_right h, sub_zero]
        exact hχ _ h
    _ = _ := by rw [sum_const, card_univ, ← Nat.card_eq_fintype_card, card_characters hp,
      nsmul_eq_mul]

/-- Character orthogonality for the intersection of the tests indexed by `S`. -/
theorem abs_card_filter_hits_sub_le (hp : p.Prime) (hA : ∀ a ∈ A, 0 < a ∧ a < p)
    (hS : S ⊆ (p - 1).primeFactors) (hR : 0 ≤ R)
    (hχ : ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 → ‖∑ a ∈ A, χ (a : ZMod p)‖ ≤ R) :
    |((A.filter fun a => S ⊆ hits p a).card : ℝ) - A.card * ∏ r ∈ S, (r : ℝ)⁻¹| ≤ R := by
  have hd := prod_dvd_of_subset hS
  have hn := Nat.sub_pos_of_lt hp.one_lt
  have hn' : (0 : ℝ) < ↑(p - 1) := Nat.cast_pos.mpr hn
  have hw : (∏ r ∈ S, (r : ℝ)⁻¹) * ↑(p - 1) = (↑((p - 1) / ∏ r ∈ S, r) : ℝ) := by
    rw [prod_inv_distrib, ← Nat.cast_prod, Nat.cast_div hd, div_eq_inv_mul]
    exact (Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hd hn)).ne'
  have hbound := character_error hp hA hR hχ ((p - 1) / ∏ r ∈ S, r)
  rw [sum_sub_distrib, sum_character_powers hp hA hS, ← sum_filter, sum_const, nsmul_eq_mul,
    card_principal_powers hp (Nat.div_dvd_of_dvd hd)] at hbound
  rw [← mul_le_mul_iff_left₀ hn', ← abs_of_pos hn', ← abs_mul, abs_of_pos hn', sub_mul,
    mul_assoc, hw, mul_comm (A.card : ℝ), mul_comm R, ← Real.norm_eq_abs, ← Complex.norm_real]
  simpa only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast] using hbound

end Artin
