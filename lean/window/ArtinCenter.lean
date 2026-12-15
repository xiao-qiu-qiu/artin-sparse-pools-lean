import ArtinDivisor
import ArtinEuler
import ArtinTail
import ArtinPrimeAP
import ArtinWindowScale
import ArtinWindowBounds

open Real Finset Filter CaiGrhPrimeAP
namespace Artin

private theorem center_error {N : ℕ} {P : Finset ℕ} {J E : ℝ}
    (hN : 1 ≤ N) (hP : ∀ p ∈ P, 2 ≤ p ∧ p ≤ N)
    (hJ : 0 ≤ J) (hJN : J ≤ N) (hE : 0 ≤ E)
    (hAP : ∀ q ∈ Icc 1 N,
      |((P.filter fun p => p % q = 1 % q).card : ℝ) - J / (q.totient : ℝ)| ≤ E) :
    |(P.card : ℝ) - J| ≤ E ∧
    |(∑ p ∈ P, (Nat.totient (p-1) : ℝ) / ((p-1:ℕ):ℝ)) - artinConstant * P.card| ≤
      E * (2 + log N) + 8 * √(N:ℝ) := by
  have hcount : |(P.card : ℝ) - J| ≤ E := by
    simpa [Nat.mod_one] using hAP 1 (mem_Icc.mpr ⟨le_rfl, hN⟩)
  refine ⟨hcount, ?_⟩
  let s := ∑ q ∈ Icc 1 N, (ArithmeticFunction.moebius q : ℝ) / (q : ℝ) / (q.totient : ℝ)
  have htail : |J * s - J * artinConstant| ≤ 8 * √(N:ℝ) := by
    have hpos : 0 < (N:ℝ) := by positivity
    rw [← mul_sub, abs_mul, abs_of_nonneg hJ, abs_sub_comm, artinConstant_eq_tsum artin_summable]
    refine (mul_le_mul hJN (artin_tail hN) (abs_nonneg _) hpos.le).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (sqrt_pos.mpr hpos), mul_assoc, mul_self_sqrt hpos.le]
    exact le_of_eq (mul_comm _ _)
  have hrepl : |J * artinConstant - artinConstant * P.card| ≤ E := by
    rw [mul_comm J, ← mul_sub, abs_mul, abs_sub_comm J]
    exact (mul_le_of_le_one_left (abs_nonneg _) abs_artinConstant_le_one).trans hcount
  have hd := totient_sum_error_le P N J E hN hP hE hAP
  refine (abs_sub_le _ (J*s) _).trans ((add_le_add hd
    ((abs_sub_le _ (J * artinConstant) _).trans (add_le_add htail hrepl))).trans ?_)
  exact le_of_eq (by ring)

private theorem center_cost {X C : ℝ} {N : ℕ} (hx : 8 ≤ X) (hl : 1 ≤ log X)
    (hc : 0 < C) (hN : 1 ≤ N) (hn : (N:ℝ) ≤ 2 * X) :
    let E := 32 * C * √X * (log X)^2
    let F := (128 * C + 16) * √X * (log X)^3
    E ≤ F ∧ E * (2 + log N) + 8 * √(N:ℝ) ≤ F := by
  have hx0 : 0 < X := by linarith
  have hs : √(N:ℝ) ≤ 2 * √X := by
    apply sqrt_le_iff.mpr
    rw [mul_pow, sq_sqrt hx0.le]
    exact ⟨by positivity, by linarith⟩
  have hl' : 2 + log N ≤ 4 * log X := by linarith [log_upper_endpoint hx hN hn]
  have h3 : 1 ≤ (log X)^3 := one_le_pow₀ hl
  have hpos : 0 ≤ 32 * C * √X * (log X)^2 := by positivity
  have hcost := mul_le_mul_of_nonneg_left hl' hpos
  have hpad := mul_le_mul_of_nonneg_left h3 (sqrt_nonneg X)
  dsimp only
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hpos, hpad, sqrt_nonneg X,
      mul_nonneg hpos (zero_le_one.trans hl)]
  · linarith only [hcost, hpad, hs]

/-- Uniformity in the real interval length follows from an estimate at
both integer endpoints. Only the residue class 1 is needed. -/
theorem center_of_progressions (hpsi : GrhPsiHyp) (D : ℝ) (hD : 1 ≤ D) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, X ^ (7/12 : ℝ) ≤ H → H ≤ X →
      let P := primeWindow X H
      X^(1/2:ℝ) ≤ (P.card : ℝ) ∧
      |(∑ p ∈ P, (Nat.totient (p-1):ℝ) / ((p-1:ℕ):ℝ)) - artinConstant * P.card| ≤
        (P.card : ℝ) * (log X)^(-(D+1)) := by
  obtain ⟨C,hc,hap⟩ := grh_piIocAP_error hpsi
  filter_upwards [eventually_ge_atTop (8:ℝ), tendsto_log_atTop.eventually_ge_atTop 1,
    window_margin (128*C+16) D (by linarith) hD] with X hx hl hmargin
  intro H hh hu
  obtain ⟨hH,hH',hbudget⟩ := hmargin H hh
  let A := ⌊X⌋₊
  let N := ⌊X+H⌋₊
  let P := primeWindow X H
  let J := invLogSum A N
  let E := 32 * C * √X * (log X)^2
  have hx0 : 0 < X := by linarith
  have hl0 := zero_lt_one.trans_le hl
  obtain ⟨ha,hab,hn,_⟩ := window_endpoints hx hH hu
  have hN : 1 ≤ N := ha.trans hab.le
  have hP (p : ℕ) (hp : p ∈ P) : 2 ≤ p ∧ p ≤ N :=
    ⟨(mem_filter.mp hp).2.two_le, (mem_Ioc.mp (mem_filter.mp hp).1).2⟩
  have hj : H / (4 * log X) ≤ J ∧ J ≤ N := inverse_log_bounds hx hl hH hu
  have hj0 : 0 ≤ J := (div_nonneg (by linarith : 0 ≤ H) (by positivity)).trans hj.1
  have herr (q : ℕ) (hq : q ∈ Icc 1 N) :
      |((P.filter fun p => p % q = 1 % q).card : ℝ) - J / (q.totient:ℝ)| ≤ E := by
    have h := (hap q 1 A N (mem_Icc.mp hq).1 (Nat.coprime_one_left _) ha hab).trans
      (ap_budget hx hl hc hq hn)
    have heq : (P.filter fun p => p % q = 1 % q).card = piIocAP A N q 1 := by
      unfold P primeWindow piIocAP A N
      rw [filter_filter]
      rfl
    rw [heq]
    exact h
  obtain ⟨hcount,hcenter⟩ := center_error hN hP hj0 hj.2 (by unfold E; positivity) herr
  obtain ⟨hcost,hcost'⟩ := center_cost hx hl hc hN hn
  exact window_arithmetic hl hD hH' hbudget hj.1 (hcount.trans hcost) (hcenter.trans hcost')

end Artin
