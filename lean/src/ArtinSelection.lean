import ArtinRetention
import ArtinReciprocals
import ArtinOrders

noncomputable section
open Real Finset Filter
namespace Artin

def scale (X : ℝ) : ℝ := (log (log X)) ^ 2 / log (log (log X))

private theorem retained_mass {B Y r m : ℝ}
    (hB : 1 ≤ B) (hr : 1 ≤ r) (hm : 1 ≤ m) (hm' : m = log r)
    (hg : 120*m ≤ exp (m/2)) (hhalf : exp (m/2) ≤ r/2)
    (hy : 0 < Y) (hshort : ∀ n : ℕ, (n : ℝ) ≤ exp (r^3) →
        ∑ p ∈ Nat.primesLE n, (p : ℝ)⁻¹ ≤ 10 * log (log (exp (r^3))))
    (hlong : ∑ p ∈ Nat.primesLE ⌊Y⌋₊, (p : ℝ)⁻¹ ≤ 10 * r) :
    ((Icc 1 ⌊Y⌋₊ \ retained ⌊Y⌋₊ r (if log Y ≤ r^3 then m/2 else 1/4)
      (128 * B * r)).card : ℝ) ≤ Y * exp (-(B*r)) := by
  have hBr : r ≤ B*r := le_mul_of_one_le_left (by linarith) hB
  split
  next hs =>
    have hlim := (Nat.floor_le hy.le).trans ((log_le_iff_le_exp hy).mp hs)
    have hpr := hshort _ hlim
    rw [log_exp, log_pow, ← hm'] at hpr
    push_cast at hpr
    apply discarded_le hy.le (by linarith) (Or.inr hhalf) hpr
    have he : exp (m/2) * exp (m/2) = r := by
      rw [← exp_add, add_halves, hm', exp_log (by linarith : 0 < r)]
    linarith only [mul_le_mul_of_nonneg_left hg (exp_pos (m/2)).le, he, hBr, hr]
  next =>
    apply discarded_le hy.le le_rfl (Or.inl rfl) hlong
    have hsmall : exp (1/4) ≤ 2 := (le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)).mp
      (by linarith [one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)])
    linarith only [mul_le_mul_of_nonneg_right hsmall (show 0 ≤ r by linarith), hBr, hr]

theorem selection {B δ : ℝ} (hB : 1 ≤ B) (hd : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, 0 < Y → lowerConstant B δ * scale X ≤ log Y → Y ≤ X →
    ∃ (G : Finset ℕ) (j W S : ℕ),
      G ⊆ Icc 1 ⌊Y⌋₊ ∧ ((Icc 1 ⌊Y⌋₊ \ G).card : ℝ) ≤ Y * exp (-(B * log (log X))) ∧
      1 ≤ j ∧ (2*X)^3 ≤ Y^j ∧
      (∀ a ∈ G, ∃ s t : ℕ, a = s * t ∧ s ≤ S ∧ t.primeFactorsList.length ≤ W) ∧
      4 * ((S : ℝ) ^ j * (j : ℝ) ^ (j * W)) * exp (2*j*(600*B*scale X)) ≤
        X ^ δ * exp (-(B * log (log X))) := by
  have ht : Tendsto (fun X : ℝ => log (log X)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  have ht' : Tendsto (fun X : ℝ => exp ((log (log X))^3)) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp ht)
  filter_upwards [eventually_ge_atTop (2:ℝ), tendsto_log_atTop.eventually_ge_atTop 7,
    ht.eventually_ge_atTop 1, ht.eventually_ge_atTop (lowerConstant B δ), ht.eventually eventual_room,
    eventually_sum_primesLE_inv_le, ht'.eventually eventually_sum_primesLE_inv_le]
    with X hX hL hr hk hroom hl hs
  intro Y hy hscale hYX
  let r := log (log X)
  let m := log r
  let u := if log Y ≤ r^3 then m/2 else 1/4
  let H := 128 * B * r
  obtain ⟨hm,hg,hm2,hhalf⟩ := hroom
  have hU : 0 < u := by unfold u m r; split <;> linarith
  obtain ⟨j,W,hj,hN,hW,hpay⟩ :=
    orders hB hd hX rfl rfl hL hr hm hm2 (show scale X = r^2 / m from rfl) hk hscale hy hYX
  refine ⟨retained ⌊Y⌋₊ r u H, j, W, ⌊exp (4 * H * log r)⌋₊,
    filter_subset _ _, ?_, hj, hN, fun _ ha => retained_factor hr hU hW ha, ?_⟩
  · exact retained_mass hB hr hm rfl hg hhalf hy hs (hl _ ((Nat.floor_le hy.le).trans hYX))
  · have hS : (⌊exp (4 * H * log r)⌋₊ : ℝ) ≤ exp (512 * B * r * m) := by
      rw [show 4 * H * log r = 512 * B * r * m by unfold H m; ring]
      exact Nat.floor_le (exp_pos _).le
    exact le_trans (by gcongr) hpay

end Artin
