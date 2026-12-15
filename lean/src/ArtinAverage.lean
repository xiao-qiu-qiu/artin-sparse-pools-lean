import ArtinBadPrimes
import ArtinDeviation
import ArtinPrime
import ArtinSelection
import ArtinTruncation

/-! A large sieve for a test subset. The exceptional primes may depend on
the test subset. This order of quantifiers suffices for both deviation sets. -/

noncomputable section
open Finset Filter Real
namespace Artin

private theorem good_prime_estimate {B X Y : ℝ} {U : Finset ℕ} {p k : ℕ}
    (hY : 0 ≤ Y) (hcard : (U.card : ℝ) ≤ Y)
    (hp : p.Prime) (ha : ∀ a ∈ U, 0 < a ∧ a < p)
    (hb : (∑ r ∈ (p-1).primeFactors, (r:ℝ)⁻¹) ≤ 20 * log (log (log X)) ∧
      ((p-1).primeFactors.card : ℝ) + 1 ≤ exp (2 * log (log X)))
    (hk : 0 < k) (htrunc : ∀ x z : ℝ, 0 ≤ x → x ≤ 20 * log (log (log X)) →
      0 ≤ z → z ≤ exp (2 * log (log X)) →
      x ^ k / k.factorial ≤ exp (-(B * log (log X))) ∧
      z ^ k * exp (-(600 * B * scale X)) ≤ exp (-(B * log (log X))))
    (hχ : ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 →
      ‖∑ a ∈ U, χ (a : ZMod p)‖ ≤ Y * exp (-(600 * B * scale X))) :
    |(∑ a ∈ U, indicator p a) - U.card * density p| ≤
      4 * Y * exp (-(B * log (log X))) := by
  obtain ⟨ht,he⟩ := htrunc _ _ (sum_nonneg fun _ _ => by positivity) hb.1 (by positivity) hb.2
  refine (prime_error_le hp ha (by positivity) hχ hk).trans ?_
  rw [mul_div_assoc, show 4 * Y * exp (-(B * log (log X))) =
      2 * Y * exp (-(B * log (log X))) + 2 * Y * exp (-(B * log (log X))) by ring]
  apply add_le_add
  · exact mul_le_mul (by gcongr) ht (by positivity) (by positivity)
  · linarith only [mul_le_mul_of_nonneg_left he hY]

theorem uniform_average {B δ : ℝ} (hB : 1 ≤ B) (hd : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, 0 < Y → lowerConstant B δ * scale X ≤ log Y →
      Y ≤ X/2 → ∃ G : Finset ℕ, G ⊆ Icc 1 ⌊Y⌋₊ ∧
      ((Icc 1 ⌊Y⌋₊ \ G).card : ℝ) ≤ Y * exp (-(B * log (log X))) ∧
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ X < p ∧ (p : ℝ) ≤ 2*X) →
        X^δ ≤ (P.card : ℝ) → ∀ U ⊆ G,
        |∑ p ∈ P, ((∑ a ∈ U, indicator p a) - (U.card : ℝ) * density p)| ≤
          (P.card : ℝ) * (5 * Y * exp (-(B * log (log X)))) := by
  have ht : Tendsto (fun X : ℝ => log (log X)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [selection hB hd, eventually_primeFactors_bounds,
    ht.eventually eventual_room, ht.eventually_ge_atTop 1, eventually_ge_atTop (2:ℝ)]
    with X hs hf hroom hr hX
  intro Y hy hscale hYX
  have hY : 1 ≤ Y := by
    have hpos : 0 < lowerConstant B δ * scale X := by
      have h0 : 0 < B := by linarith
      have h1 : 0 < log (log (log X)) := zero_lt_one.trans_le hroom.1
      have h2 : 0 < log (log X) := zero_lt_one.trans_le hr
      unfold lowerConstant scale
      positivity
    exact (log_nonneg_iff hy).mp (hpos.le.trans hscale)
  obtain ⟨k,hk,htrunc⟩ := exists_truncation_order B _ _ (scale X) hB hroom.1 rfl hr hroom.2.1 rfl
  obtain ⟨G,j,W,S,hG,hdisc,hj,hN,hfac,hpay⟩ := hs Y hy hscale (by linarith)
  refine ⟨G,hG,hdisc,?_⟩
  intro P hp hM U hU
  have ha (a : ℕ) (ha : a ∈ U) : 0 < a ∧ (a : ℝ) ≤ Y := by
    obtain ⟨hpos,hlen⟩ := mem_Icc.mp (hG (hU ha))
    exact ⟨hpos, (Nat.cast_le.mpr hlen).trans (Nat.floor_le hy.le)⟩
  have hcard : (U.card : ℝ) ≤ Y := by
    have h : U.card ≤ ⌊Y⌋₊ := by simpa using card_le_card (hU.trans hG)
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le hy.le)
  obtain ⟨E,he,hχ⟩ := exists_bad_primes P U j W S X Y (600 * B * scale X)
    (by linarith) hY (fun p h => ⟨(hp p h).1, (hp p h).2.2⟩) hj hN ha
    (fun _ h => hfac _ (hU h))
  have hE : (E.card : ℝ) ≤ P.card * exp (-(B * log (log X))) :=
    (he.trans hpay).trans (mul_le_mul_of_nonneg_right hM (exp_pos _).le)
  let g (p : ℕ) := (∑ a ∈ U, indicator p a) - (U.card : ℝ) * density p
  have hoff (p : ℕ) (h : p ∈ P) (hgood : p ∉ E) :
      |g p| ≤ 4 * Y * exp (-(B * log (log X))) := by
    obtain ⟨hp',hlo,hhi⟩ := hp p h
    have hb := hf (p-1) ((Nat.cast_le.mpr (Nat.sub_le p 1)).trans hhi)
    refine good_prime_estimate hy.le hcard hp' ?_ hb hk htrunc (hχ p h hgood)
    intro a ha'
    obtain ⟨hpos,hlen⟩ := ha a ha'
    exact ⟨hpos, Nat.cast_lt.mp (show (a : ℝ) < p by linarith)⟩
  refine (abs_sum_le_of_exceptional P E g Y _ hy.le (by positivity)
    (fun p _ => (prime_error_trivial p U).trans hcard) hoff).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hE hy.le]

end Artin
