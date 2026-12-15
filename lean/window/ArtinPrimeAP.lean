/-
SPDX-License-Identifier: Apache-2.0
Adapted from the Open Conjecture Platform Goldbach community proofs,
commit 71fa2af495226b35f33b55969253c04cbe5df5e5,
lean/Conjectures/Goldbach/Cai2002ChenTheoremSmallPrimes19over20/GrhPrimeAP.lean,
lines 9–372. SHA-256 of the original local file (CRLF)
0d853912487ed92f3162b98f181d5371a6703b20e87a63832a9af473bf64805f.
This extract ends at grh_piIocAP_error. It uses Mathlib directly for the
logarithm estimates and keeps GrhPsiHyp as the explicit input.
-/
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient

namespace CaiGrhPrimeAP

/-! ### 1. GRH Hypothesis Interface and Chebyshev `ψ` / `θ` / `π` Definitions -/

/-- The conclusion of `Conjectures.Goldbach.GrhProgressionError` after applying GRH. -/
def GrhPsiHyp : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
    |(Finset.sum ((Finset.range (X + 1)).filter (fun k => Nat.mod k q = Nat.mod a q))
      (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (q.totient : ℝ)| ≤
      C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2

noncomputable def psiAP (q a X : ℕ) : ℝ :=
  Finset.sum ((Finset.range (X + 1)).filter (fun k => Nat.mod k q = Nat.mod a q))
    (fun k => ArithmeticFunction.vonMangoldt k)

noncomputable def thetaAP (q a X : ℕ) : ℝ :=
  Finset.sum ((Finset.range (X + 1)).filter (fun k => k.Prime ∧ Nat.mod k q = Nat.mod a q))
    (fun k => Real.log (k : ℝ))

noncomputable def piIocAP (A B q a : ℕ) : ℕ :=
  ((Finset.Ioc A B).filter (fun p => p.Prime ∧ Nat.mod p q = Nat.mod a q)).card

noncomputable def invLogSum (A B : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc A B, (Real.log (n : ℝ))⁻¹

/-! ### 2. Bound on `ψ(X; q, a) - θ(X; q, a)` -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h
  exact h

private lemma vonMangoldt_le_log_of_le {k X : ℕ} (hkX : k ≤ X) (hX : 1 ≤ X) :
    ArithmeticFunction.vonMangoldt k ≤ Real.log (X : ℝ) := by
  have h1 : ArithmeticFunction.vonMangoldt k ≤ Real.log (k : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log
  by_cases hk0 : k = 0
  · subst hk0
    simp only [ArithmeticFunction.map_zero]
    exact Real.log_nonneg (by exact_mod_cast hX)
  · exact h1.trans (Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hk0))
      (by exact_mod_cast hkX))

lemma psiAP_sub_thetaAP_bounds {q a X : ℕ} (hX : 2 ≤ X) :
    0 ≤ psiAP q a X - thetaAP q a X ∧
    psiAP q a X - thetaAP q a X ≤ 2 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  have hsplit : psiAP q a X = thetaAP q a X +
      ∑ k ∈ (Finset.range (X + 1)).filter (fun k => ¬ k.Prime ∧ Nat.mod k q = Nat.mod a q),
        ArithmeticFunction.vonMangoldt k := by
    unfold psiAP thetaAP
    have h1 := (Finset.sum_filter_add_sum_filter_not
      ((Finset.range (X + 1)).filter (fun k => Nat.mod k q = Nat.mod a q))
      Nat.Prime (fun k => ArithmeticFunction.vonMangoldt k)).symm
    have hf1 : ((Finset.range (X + 1)).filter (fun k => Nat.mod k q = Nat.mod a q)).filter Nat.Prime =
        (Finset.range (X + 1)).filter (fun k => k.Prime ∧ Nat.mod k q = Nat.mod a q) := by
      ext k; simp only [Finset.mem_filter]; tauto
    have hf2 : ((Finset.range (X + 1)).filter (fun k => Nat.mod k q = Nat.mod a q)).filter (fun k => ¬ k.Prime) =
        (Finset.range (X + 1)).filter (fun k => ¬ k.Prime ∧ Nat.mod k q = Nat.mod a q) := by
      ext k; simp only [Finset.mem_filter]; tauto
    rw [hf1, hf2] at h1
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    exact ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hk).2.1
  have hdiff_eq : psiAP q a X - thetaAP q a X =
      ∑ k ∈ (Finset.range (X + 1)).filter (fun k => ¬ k.Prime ∧ Nat.mod k q = Nat.mod a q),
        ArithmeticFunction.vonMangoldt k := by linarith
  rw [hdiff_eq]
  constructor
  · exact Finset.sum_nonneg fun k _ => ArithmeticFunction.vonMangoldt_nonneg
  · set S := (Finset.range (X + 1)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime)
    have hdrop :
        ∑ k ∈ (Finset.range (X + 1)).filter (fun k => ¬ k.Prime ∧ Nat.mod k q = Nat.mod a q),
          ArithmeticFunction.vonMangoldt k ≤
        ∑ k ∈ S, ArithmeticFunction.vonMangoldt k := by
      have h1 :
          ∑ k ∈ (Finset.range (X + 1)).filter (fun k => ¬ k.Prime ∧ Nat.mod k q = Nat.mod a q),
            ArithmeticFunction.vonMangoldt k ≤
          ∑ k ∈ (Finset.range (X + 1)).filter (fun k => ¬ k.Prime),
            ArithmeticFunction.vonMangoldt k :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => by
            rcases Finset.mem_filter.mp hk with ⟨hR, hnp, _⟩
            exact Finset.mem_filter.mpr ⟨hR, hnp⟩)
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      have h2 : ∑ k ∈ (Finset.range (X + 1)).filter (fun k => ¬ k.Prime),
            ArithmeticFunction.vonMangoldt k = ∑ k ∈ S, ArithmeticFunction.vonMangoldt k := by
        symm
        refine Finset.sum_subset (fun k hk => by
          rcases Finset.mem_filter.mp hk with ⟨hR, _, hnp⟩
          exact Finset.mem_filter.mpr ⟨hR, hnp⟩) fun k hk hnot => ?_
        have hnp : ¬ k.Prime := (Finset.mem_filter.mp hk).2
        have hR : k ∈ Finset.range (X + 1) := (Finset.mem_filter.mp hk).1
        have hnpp : ¬ IsPrimePow k := fun hpp => hnot (Finset.mem_filter.mpr ⟨hR, hpp, hnp⟩)
        exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnpp
      linarith
    set P := Finset.Icc 2 (Nat.sqrt X) ×ˢ Finset.Icc 2 (Nat.log 2 X)
    have hS_sub : S ⊆ P.image (fun pm => pm.1 ^ pm.2) := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hR, hpp, hnp⟩
      have hkX : k ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp hR)
      rw [isPrimePow_nat_iff] at hpp
      rcases hpp with ⟨p, m, hpP, hm0, rfl⟩
      have hm2 : 2 ≤ m := by
        by_contra hlt
        have hm1 : m = 1 := by omega
        subst hm1
        rw [pow_one] at hnp
        exact hnp hpP
      have hp2 : 2 ≤ p := hpP.two_le
      have hp_sq : p * p ≤ X := by
        calc p * p = p ^ 2 := (sq p).symm
          _ ≤ p ^ m := Nat.pow_le_pow_right hpP.pos hm2
          _ ≤ X := hkX
      have hp_le : p ≤ Nat.sqrt X := Nat.le_sqrt.mpr hp_sq
      have hm_le : m ≤ Nat.log 2 X := by
        refine Nat.le_log_of_pow_le (by decide : 1 < 2) ?_
        exact (Nat.pow_le_pow_left hp2 m).trans hkX
      exact Finset.mem_image.mpr ⟨(p, m), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp2, hp_le⟩, Finset.mem_Icc.mpr ⟨hm2, hm_le⟩⟩, rfl⟩
    have hScard : S.card ≤ Nat.sqrt X * Nat.log 2 X := by
      calc S.card ≤ (P.image (fun pm => pm.1 ^ pm.2)).card := Finset.card_le_card hS_sub
        _ ≤ P.card := Finset.card_image_le
        _ = (Finset.Icc 2 (Nat.sqrt X)).card * (Finset.Icc 2 (Nat.log 2 X)).card := Finset.card_product _ _
        _ ≤ Nat.sqrt X * Nat.log 2 X := by
            refine Nat.mul_le_mul ?_ ?_
            · rw [Nat.card_Icc]; omega
            · rw [Nat.card_Icc]; omega
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    have hsum_S : ∑ k ∈ S, ArithmeticFunction.vonMangoldt k ≤ (S.card : ℝ) * Real.log (X : ℝ) := by
      calc ∑ k ∈ S, ArithmeticFunction.vonMangoldt k
          ≤ ∑ _k ∈ S, Real.log (X : ℝ) := Finset.sum_le_sum fun k hk =>
              vonMangoldt_le_log_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)) (by omega)
        _ = (S.card : ℝ) * Real.log (X : ℝ) := by simp
    have hsqrt_le : ((Nat.sqrt X : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (by positivity) hXpos.le, ← Nat.cast_pow, sq]
      exact_mod_cast Nat.sqrt_le X
    have hlog2_le : ((Nat.log 2 X : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have hpow : (2 : ℝ) ^ Nat.log 2 X ≤ (X : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
      have hlog := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlog
      linarith [mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (Nat.log 2 X))]
    have hScard_R : (S.card : ℝ) ≤ 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
      calc (S.card : ℝ)
          ≤ ((Nat.sqrt X : ℕ) : ℝ) * ((Nat.log 2 X : ℕ) : ℝ) := by exact_mod_cast hScard
        _ ≤ Real.sqrt (X : ℝ) * (2 * Real.log (X : ℝ)) :=
            mul_le_mul hsqrt_le hlog2_le (by positivity) (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by ring
    calc ∑ k ∈ (Finset.range (X + 1)).filter (fun k => ¬ k.Prime ∧ Nat.mod k q = Nat.mod a q),
            ArithmeticFunction.vonMangoldt k
        ≤ ∑ k ∈ S, ArithmeticFunction.vonMangoldt k := hdrop
      _ ≤ (S.card : ℝ) * Real.log (X : ℝ) := hsum_S
      _ ≤ (2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) * Real.log (X : ℝ) :=
          mul_le_mul_of_nonneg_right hScard_R hlogX_nn
      _ = 2 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring

/-- Uniform GRH bound for `thetaAP q a n` for ALL `n ≤ B` (including `n = 0, 1`), given `2 ≤ B`. -/
theorem grh_thetaAP_error_le_of_le (hGRH : GrhPsiHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ q a B n : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ B → n ≤ B →
      |thetaAP q a n - (n : ℝ) / (q.totient : ℝ)| ≤
        C * Real.sqrt (B : ℝ) * (Real.log (2 * (q : ℝ) * (B : ℝ))) ^ 2 := by
  rcases hGRH with ⟨C₀, hC₀, hPsi⟩
  refine ⟨C₀ + 4, by linarith, fun q a B n hq hcop hB hnB => ?_⟩
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have h2qB_ge4 : (4 : ℝ) ≤ 2 * (q : ℝ) * (B : ℝ) := by nlinarith
  have hlog2qB_ge1 : (1 : ℝ) ≤ Real.log (2 * (q : ℝ) * (B : ℝ)) := by
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith [half_le_log_two]
    exact hlog4.trans (Real.log_le_log (by norm_num) h2qB_ge4)
  have hsqrtB_ge1 : (1 : ℝ) ≤ Real.sqrt (B : ℝ) := by
    rw [Real.le_sqrt zero_le_one hBpos.le]; linarith
  by_cases hn2 : 2 ≤ n
  · have hpsi := hPsi q a n hq hcop hn2
    have hdiff := psiAP_sub_thetaAP_bounds (q := q) (a := a) hn2
    have hlog_n_le : Real.log (n : ℝ) ≤ Real.log (2 * (q : ℝ) * (B : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by
        have hnR : (n : ℝ) ≤ (B : ℝ) := by exact_mod_cast hnB
        nlinarith)
    have hlog_2qn_le : Real.log (2 * (q : ℝ) * (n : ℝ)) ≤ Real.log (2 * (q : ℝ) * (B : ℝ)) :=
      Real.log_le_log (by positivity) (by
        have hnR : (n : ℝ) ≤ (B : ℝ) := by exact_mod_cast hnB
        nlinarith)
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt (B : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hnB)
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hlog2qn_nn : 0 ≤ Real.log (2 * (q : ℝ) * (n : ℝ)) :=
      Real.log_nonneg (by
        have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        nlinarith)
    have hpsi_B : |psiAP q a n - (n : ℝ) / (q.totient : ℝ)| ≤
        C₀ * Real.sqrt (B : ℝ) * (Real.log (2 * (q : ℝ) * (B : ℝ))) ^ 2 := by
      refine hpsi.trans ?_
      have hsq := pow_le_pow_left₀ hlog2qn_nn hlog_2qn_le 2
      have h1 := mul_le_mul hsqrt_le hsq (by positivity) (Real.sqrt_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left h1 hC₀.le
      linarith
    have hdiff_B : |psiAP q a n - thetaAP q a n| ≤
        2 * Real.sqrt (B : ℝ) * (Real.log (2 * (q : ℝ) * (B : ℝ))) ^ 2 := by
      rw [abs_of_nonneg hdiff.1]
      refine hdiff.2.trans ?_
      have hsq := pow_le_pow_left₀ hlogn_nn hlog_n_le 2
      have h1 := mul_le_mul hsqrt_le hsq (by positivity) (Real.sqrt_nonneg _)
      linarith
    have htri : |thetaAP q a n - (n : ℝ) / (q.totient : ℝ)| ≤
        |psiAP q a n - (n : ℝ) / (q.totient : ℝ)| + |psiAP q a n - thetaAP q a n| := by
      have heq : thetaAP q a n - (n : ℝ) / (q.totient : ℝ) =
          (psiAP q a n - (n : ℝ) / (q.totient : ℝ)) - (psiAP q a n - thetaAP q a n) := by ring
      rw [heq]
      exact abs_sub _ _
    have hpos_term : 0 ≤ Real.sqrt (B : ℝ) * (Real.log (2 * (q : ℝ) * (B : ℝ))) ^ 2 := by positivity
    linarith
  · have hn1 : n ≤ 1 := by omega
    have hth0 : thetaAP q a n = 0 := by
      unfold thetaAP
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk_lt : k < n + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hkP : k.Prime := (Finset.mem_filter.mp hk).2.1
      have := hkP.two_le
      omega
    rw [hth0, zero_sub, abs_neg]
    have hphi1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
    have hdiv_le1 : |(n : ℝ) / (q.totient : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      calc (n : ℝ) / (q.totient : ℝ) ≤ (1 : ℝ) / (1 : ℝ) :=
            div_le_div₀ zero_le_one (by exact_mod_cast hn1) zero_lt_one hphi1
        _ = 1 := div_one 1
    have hge1 : (1 : ℝ) ≤ Real.sqrt (B : ℝ) * (Real.log (2 * (q : ℝ) * (B : ℝ))) ^ 2 := by
      have hsq1 : (1 : ℝ) ≤ (Real.log (2 * (q : ℝ) * (B : ℝ))) ^ 2 := by nlinarith
      nlinarith
    nlinarith

/-! ### 3. Finite Abel Summation on `Finset.Ioc` and `π((A, B]; q, a)` Error -/

lemma abel_sum_Ioc (S w : ℕ → ℝ) (A B : ℕ) (hAB : A ≤ B) :
    ∑ n ∈ Finset.Ioc A B, (S n - S (n - 1)) * w n =
      (S B - S A) * w B + ∑ n ∈ Finset.Ioo A B, (S n - S A) * (w n - w (n + 1)) := by
  induction B, hAB using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hIoc : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot1 : k + 1 ∉ Finset.Ioc A k := by simp only [Finset.mem_Ioc]; omega
    rw [hIoc, Finset.sum_insert hnot1, ih]
    simp only [Nat.add_sub_cancel]
    by_cases hAk : A = k
    · subst hAk
      have hIoo : Finset.Ioo A (A + 1) = ∅ := by
        ext n; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
      rw [hIoo, Finset.Ioo_self, Finset.sum_empty]
      ring
    · have hIoo : Finset.Ioo A (k + 1) = insert k (Finset.Ioo A k) := by
        ext n; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
      have hnot2 : k ∉ Finset.Ioo A k := by simp only [Finset.mem_Ioo]; omega
      rw [hIoo, Finset.sum_insert hnot2]
      ring

private lemma telescope_Ioo (w : ℕ → ℝ) {A B : ℕ} (hAB : A < B) :
    w B + ∑ n ∈ Finset.Ioo A B, (w n - w (n + 1)) = w (A + 1) := by
  have hAB1 : A + 1 ≤ B := hAB
  induction B, hAB1 using Nat.le_induction with
  | base =>
    have hIoo : Finset.Ioo A (A + 1) = ∅ := by
      ext n; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
    rw [hIoo, Finset.sum_empty, add_zero]
  | succ k hk ih =>
    have hIoo : Finset.Ioo A (k + 1) = insert k (Finset.Ioo A k) := by
      ext n; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    have hnot : k ∉ Finset.Ioo A k := by simp only [Finset.mem_Ioo]; omega
    rw [hIoo, Finset.sum_insert hnot]
    linarith [ih (by omega)]

private lemma thetaAP_sub_pred (q a : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    thetaAP q a n - thetaAP q a (n - 1) =
      if n.Prime ∧ Nat.mod n q = Nat.mod a q then Real.log (n : ℝ) else 0 := by
  unfold thetaAP
  have hsub : n - 1 + 1 = n := by omega
  rw [hsub, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert (by simp)]
    ring
  · ring

/-- GRH short-interval prime progression error:
`|π((A, B]; q, a) - invLogSum A B / φ(q)| ≤ C * √B * (log(2 q B))^2 / log(A + 1)`. -/
theorem grh_piIocAP_error (hGRH : GrhPsiHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ q a A B : ℕ, 0 < q → Nat.Coprime a q → 1 ≤ A → A < B →
      |(piIocAP A B q a : ℝ) - invLogSum A B / (q.totient : ℝ)| ≤
        C * Real.sqrt (B : ℝ) * (Real.log (2 * (q : ℝ) * (B : ℝ))) ^ 2 / Real.log ((A + 1 : ℕ) : ℝ) := by
  obtain ⟨C₁, hC₁, hTh⟩ := grh_thetaAP_error_le_of_le hGRH
  refine ⟨2 * C₁, by positivity, fun q a A B hq hcop hA hAB => ?_⟩
  have hB2 : 2 ≤ B := by omega
  set E : ℝ := C₁ * Real.sqrt (B : ℝ) * (Real.log (2 * (q : ℝ) * (B : ℝ))) ^ 2
  set S : ℕ → ℝ := fun n => thetaAP q a n - (n : ℝ) / (q.totient : ℝ)
  set w : ℕ → ℝ := fun n => (Real.log (n : ℝ))⁻¹
  have hS_bd : ∀ n : ℕ, n ≤ B → |S n| ≤ E := fun n hn => hTh q a B n hq hcop hB2 hn
  have hLHS : ∑ n ∈ Finset.Ioc A B, (S n - S (n - 1)) * w n =
      (piIocAP A B q a : ℝ) - invLogSum A B / (q.totient : ℝ) := by
    have hterm : ∀ n ∈ Finset.Ioc A B,
        (S n - S (n - 1)) * w n =
          (if n.Prime ∧ Nat.mod n q = Nat.mod a q then (1 : ℝ) else 0) -
          (Real.log (n : ℝ))⁻¹ / (q.totient : ℝ) := by
      intro n hn
      have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hstep : S n - S (n - 1) =
          (if n.Prime ∧ Nat.mod n q = Nat.mod a q then Real.log (n : ℝ) else 0) -
          1 / (q.totient : ℝ) := by
        dsimp only [S]
        have h1 := thetaAP_sub_pred q a (by omega : 1 ≤ n)
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        rw [hcast, sub_div]
        linarith
      rw [hstep]
      dsimp only [w]
      split_ifs
      · rw [sub_mul, mul_inv_cancel₀ hlogn_pos.ne']; ring
      · rw [zero_sub, neg_mul, zero_sub]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    congr 1
    · unfold piIocAP
      rw [← Finset.sum_filter]
      simp
    · simp only [invLogSum, div_eq_mul_inv, Finset.sum_mul]
  rw [← hLHS, abel_sum_Ioc S w A B hAB.le]
  have hwB_nn : 0 ≤ w B := inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ B)))
  have hdiff_nn : ∀ n ∈ Finset.Ioo A B, 0 ≤ w n - w (n + 1) := by
    intro n hn
    have hn2 : 2 ≤ n := by have := (Finset.mem_Ioo.mp hn).1; omega
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hle : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast (Nat.le_succ n))
    dsimp only [w]
    linarith [inv_anti₀ hlogn hle]
  have hSA : |S A| ≤ E := hS_bd A hAB.le
  have hSB : |S B - S A| ≤ 2 * E := (abs_sub _ _).trans (by linarith [hS_bd B le_rfl, hSA])
  calc |(S B - S A) * w B + ∑ n ∈ Finset.Ioo A B, (S n - S A) * (w n - w (n + 1))|
      ≤ |(S B - S A) * w B| + |∑ n ∈ Finset.Ioo A B, (S n - S A) * (w n - w (n + 1))| :=
        abs_add_le _ _
    _ ≤ (2 * E) * w B + ∑ n ∈ Finset.Ioo A B, |(S n - S A) * (w n - w (n + 1))| := by
        refine add_le_add ?_ (Finset.abs_sum_le_sum_abs _ _)
        rw [abs_mul, abs_of_nonneg hwB_nn]
        exact mul_le_mul_of_nonneg_right hSB hwB_nn
    _ ≤ (2 * E) * w B + ∑ n ∈ Finset.Ioo A B, (2 * E) * (w n - w (n + 1)) := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun n hn => ?_)
        rw [abs_mul, abs_of_nonneg (hdiff_nn n hn)]
        have hSn : |S n - S A| ≤ 2 * E :=
          (abs_sub _ _).trans (by linarith [hS_bd n (Finset.mem_Ioo.mp hn).2.le, hSA])
        exact mul_le_mul_of_nonneg_right hSn (hdiff_nn n hn)
    _ = (2 * E) * (w B + ∑ n ∈ Finset.Ioo A B, (w n - w (n + 1))) := by
        rw [← Finset.mul_sum]; ring
    _ = (2 * E) * w (A + 1) := by rw [telescope_Ioo w hAB]
    _ = 2 * C₁ * Real.sqrt (B : ℝ) * (Real.log (2 * (q : ℝ) * (B : ℝ))) ^ 2 /
          Real.log ((A + 1 : ℕ) : ℝ) := by
        dsimp only [E, w]; ring

end CaiGrhPrimeAP
