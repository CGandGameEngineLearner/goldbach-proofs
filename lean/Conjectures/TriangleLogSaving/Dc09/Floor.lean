import Conjectures.TriangleLogSaving.Dc09.Caps
import Conjectures.TriangleLogSaving.Dc09.Size
import Conjectures.TriangleLogSaving.Dc09.Opt

noncomputable section
namespace Dike
open Finset Real Filter
open scoped Classical Topology
open Wdg Lanes
variable {K Z N D : ℕ} {X V d δ u : ℝ}

private theorem floorRoom (g : Region K Z N D X V d δ u) :
    0 < normC K N X ∧ (K:ℝ) ≤ u * normC K N X := by
  have hl : 1 ≤ log Z := by linarith [g.large]
  have h₁ : (K:ℝ)^2 * (log Z)^3 ≤ sg N * X := by
    calc
      _ ≤ (log Z)^2 * (log Z)^3 := by
        gcongr
        exact g.l
      _ = (log Z)^5 := by ring
      _ ≤ (log Z)^8 := pow_le_pow_right₀ hl (by decide)
      _ ≤ V := g.room
      _ ≤ X := by rw [← g.prod]; nlinarith [g.wide, g.gap]
      _ ≤ _ := le_mul_of_one_le_left g.posX.le g.one
  have h₂ : (K:ℝ)^2 ≤ normC K N X := by
    unfold normC lengthL
    rw [← g.base]
    exact (le_div_iff₀ (by positivity)).mpr h₁
  have hk : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by have := g.k; omega)
  refine ⟨lt_of_lt_of_le (by positivity) h₂, ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ g.up.le)
  nlinarith [mul_le_mul_of_nonneg_right g.roomK (Nat.cast_nonneg K)]

private theorem floorTarget (g : Region K Z N D X V d δ u) :
    opt (K*δ^2) - 51*u ≤
      pitch K^2 * K / 4 * (2 * target K (edgeN K δ) u - 100*(K:ℝ)^2) ∧
    pitch K^2 * K / 4 * (2 * target K (edgeN K δ) u - 100*(K:ℝ)^2) ≤ 1 := by
  obtain ⟨hp,he,ha,-⟩ := psize g
  obtain ⟨_,_,_,hd⟩ := sizeN g
  have hu := g.up
  have hs := g.us
  have hk : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by have := g.k; omega)
  have hH : H^2 ≤ 1 := by
    unfold H
    nlinarith [log_two_gt_d9, log_two_lt_d9]
  have hH' : pitch K^2 * (K:ℝ)^4 = H^2 := by rw [← he]; ring
  have hcost : pitch K^2 * (K:ℝ)^3 ≤ u := by
    apply le_of_mul_le_mul_right _ (show 0 < (K:ℝ) by linarith)
    linarith [show pitch K^2 * (K:ℝ)^4 ≤ 1 by rw [hH']; exact hH, g.roomK]
  have hop : opt (K*δ^2) ≤ 1 := (min_le_right _ _).trans (by linarith)
  have hmid : (1-15*u) * opt (K*δ^2) ≤
      pitch K^2 * K / 2 * ((9/13-10*u)*(K:ℝ)^3) := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith : 0 ≤ 1-15*u)).trans ?_
    rw [← hH']
    linarith only [show 0 ≤ u * pitch K^2 * (K:ℝ)^4 by positivity]
  have hend : (1-15*u) * opt (K*δ^2) ≤
      pitch K^2 * K / 2 * ((9/4-10*u)*(edgeN K δ:ℝ)^2) := by
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith : 0 ≤ 1-15*u)).trans ?_
    have hδ : 0 ≤ δ := by
      have := (sizeN g).2.2.1
      exact le_trans (by positivity) this
    have sq := pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ 1-u) hδ) hd 2
    have hnum : (1-15*u)*(9/8) ≤ (9/8-5*u)*(1-u)^2 := by
      nlinarith [show 0 ≤ u^2*(1-u) by exact mul_nonneg (sq_nonneg _) (by linarith)]
    linarith only [mul_le_mul_of_nonneg_left sq
        (show 0 ≤ (9/8-5*u)*K by exact mul_nonneg (by linarith) (Nat.cast_nonneg K)),
      mul_le_mul_of_nonneg_right hnum (show 0 ≤ (K:ℝ)*δ^2 by positivity)]
  have hlow : opt (K*δ^2)-15*u ≤ (1-15*u)*opt (K*δ^2) := by nlinarith
  unfold target
  constructor
  · rcases le_total ((9/4-10*u)*(edgeN K δ:ℝ)^2)
      ((9/13-10*u)*(K:ℝ)^3 - 20*(K:ℝ)^2) with h|h
    · rw [min_eq_left h]
      linarith only [hlow, hend, hcost, hu]
    · rw [min_eq_right h]
      linarith only [hlow, hmid, hcost, hu]
  · have h := mul_le_mul_of_nonneg_left
      (min_le_right ((9/4-10*u)*(edgeN K δ:ℝ)^2) ((9/13-10*u)*(K:ℝ)^3 - 20*(K:ℝ)^2))
      (show 0 ≤ pitch K^2 * K by positivity)
    linarith only [h, hH', hH, show 0 ≤ pitch K^2 * (K:ℝ)^3 by positivity,
      show 0 ≤ u * pitch K^2 * (K:ℝ)^4 by positivity]

theorem floorNum (g : Region K Z N D X V d δ u) :
    let k := flowAsk K N X δ u
    k ≤ (gold N).card ∧ opt (K*δ^2) - 100*u ≤ val K N k X := by
  obtain ⟨hc, hr⟩ := floorRoom g
  obtain ⟨h₁,h₂⟩ := floorTarget g
  let A := 2 * target K (edgeN K δ) u - 100*(K:ℝ)^2
  let T := pitch K^2 * K / 4 * A
  let B := (1-30*u)*(1-u)^2
  have hu := g.up
  have hs := g.us
  have hb : 0 ≤ B := mul_nonneg (by linarith) (sq_nonneg _)
  have hb' : B ≤ 1 := by
    unfold B
    exact (mul_le_of_le_one_left (sq_nonneg _) (by linarith)).trans (by nlinarith)
  have hb'' : 1-32*u ≤ B := by
    unfold B
    nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 1-u by linarith)]
  have hid : price K N X u * A * K = normC K N X * (B*T) := by
    unfold price wid B T
    ring
  change opt (K*δ^2) - 51*u ≤ T at h₁
  change T ≤ 1 at h₂
  have hk : 0 < (K:ℝ) := by have := g.k; positivity
  change ⌊price K N X u * A⌋₊ ≤ _ ∧ _ ≤ (⌊price K N X u * A⌋₊:ℝ)*K / normC K N X
  constructor
  · apply Nat.floor_le_of_le
    have hgold : normC K N X / K ≤ (gold N).card := by
      unfold normC lengthL
      rw [← g.base]
      refine le_trans (le_of_eq ?_) g.largeG
      ring
    refine le_trans ((le_div_iff₀ hk).mpr ?_) hgold
    rw [hid]
    exact mul_le_of_le_one_right hc.le ((mul_le_of_le_one_right hb h₂).trans hb')
  · apply (le_div_iff₀ hc).mpr
    have hcost : opt (K*δ^2) - 99*u ≤ B*T := by
      linarith only [h₁, hb'', hu, mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr h₂)]
    linarith only [mul_le_mul_of_nonneg_left hcost hc.le, hid, hr,
      mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (price K N X u * A)) hk]

end Dike
