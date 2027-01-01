import Conjectures.EdgePublic.FerroDisjointBlockDeficit.CutFace

noncomputable section
namespace FTOD.EndWindow

open Finset Equiv Filter
open scoped Classical

variable {r l : ℕ} {β : ℝ}

variable {a b t p : ℝ} {k : ℕ}

lemma lap_min (l : ℕ) (hb : 0 < β) (ha : 0 ≤ a) (k : ℕ) :
    Real.exp (-a * V l) ≤ lap l β a k := by
  rw [lap_av,← av_const l hb (Real.exp _)]
  refine av_mono hb fun σ => Real.exp_le_exp.mpr ?_
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ha)
  simpa only [card_univ,volume_card] using cnt_le univ k σ

lemma lap_max (l : ℕ) (hb : 0 < β) (ha : 0 ≤ a) (k : ℕ) :
    lap l β a k ≤ 1 := by
  rw [lap_av,← av_one l hb]
  exact av_mono hb fun σ =>
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (cnt_nonneg _ _ σ))

def rates (β : ℝ) (k : ℕ) : Set ℝ := {t | ∃ b : ℝ, 0 < b ∧
  ∀ᶠ r : ℕ in atTop, lap r β b k ≤ Real.exp (-b * t * (V r:ℝ))}

def floorRate (β : ℝ) (k : ℕ) := sSup (rates β k)

lemma rates_zero (hb : 0 < β) (k : ℕ) : 0 ∈ rates β k := by
  refine ⟨1,one_pos,Eventually.of_forall fun r => ?_⟩
  rw [mul_zero,zero_mul,Real.exp_zero]
  exact lap_max _ hb zero_le_one k

lemma rates_le (hb : 0 < β) {t : ℝ} (ht : t ∈ rates β k) : t ≤ 1 := by
  obtain ⟨b,hb',hr⟩ := ht
  obtain ⟨r,hr⟩ := hr.exists
  have hc := Real.exp_le_exp.mp ((lap_min _ hb hb'.le _).trans hr)
  have hd := le_of_mul_le_mul_right hc (volume_pos r)
  exact le_of_mul_le_mul_left (by linarith only [hd]) hb'

theorem floorRate_bounds (hb : 0 < β) (k : ℕ) :
    0 ≤ floorRate β k ∧ floorRate β k ≤ 1 :=
  ⟨le_csSup ⟨1, fun _ h => rates_le hb h⟩ (rates_zero hb k),
    csSup_le ⟨0,rates_zero hb k⟩ (fun _ h => rates_le hb h)⟩

theorem above_lap (hb : 0 < β) (ht : t < floorRate β k) : ∃ b : ℝ, 0 < b ∧
    ∀ᶠ r : ℕ in atTop, lap r β b k ≤ Real.exp (-b * t * (V r:ℝ)) := by
  obtain ⟨s,⟨b,hp,hr⟩,hs⟩ := exists_lt_of_lt_csSup
    (show (rates β k).Nonempty from ⟨0,rates_zero hb k⟩) ht
  refine ⟨b,hp,hr.mono fun r h => h.trans (Real.exp_le_exp.mpr ?_)⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonpos_left hs.le (neg_nonpos.mpr hp.le)) (volume_pos _).le

theorem below_lap (hb : 0 < β) (ht : floorRate β k < t) (ha : 0 < a) :
    ∃ᶠ r : ℕ in atTop, Real.exp (-a * t * (V r:ℝ)) < lap r β a k := by
  by_contra h
  have he : t ∈ rates β k :=
    ⟨a,ha,by simpa only [not_frequently,not_lt] using h⟩
  exact ht.not_ge (le_csSup ⟨1,fun _ h' => rates_le hb h'⟩ he)

lemma surface_small (β M : ℝ) (k : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ r : ℕ in atTop, loss β M k r ≤ δ * V r ∧ 1 ≤ δ * V r := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (β * price M k * 6) 1 / δ)
  filter_upwards [eventually_ge_atTop n] with r hr
  have hu := (div_lt_iff₀' hd).mp (hn.trans_le (Nat.cast_le.mpr hr))
  have hh : max (β * price M k * 6) 1 ≤ δ * ((r:ℝ)+3) := by linarith only [hd,hu]
  have hv : (V r : ℝ) = ((r:ℝ)+3)*((r:ℝ)+3)^2 := by unfold V; push_cast; ring
  rw [hv,← mul_assoc]
  constructor
  · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hh) (sq_nonneg _)
  · exact one_le_mul_of_one_le_of_one_le ((le_max_right _ _).trans hh)
      (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) r]))

lemma grid_volume (hr : r+3 ∣ l+3) : ((Axis.grid r l).card:ℝ) * V r = V l := by
  have hh : r ≤ l := Nat.le_of_add_le_add_right (Nat.le_of_dvd (by omega) hr)
  simpa only [boxSites_card hh] using (Axis.grid_tiling hr).size

theorem grid_lift (hr : r+3 ∣ l+3) (hb : 0 < β) (k : ℕ) (ha : 0 < a) :
    lap r β a k ^ (Axis.grid r l).card ≤
      lap l β a k * Real.exp (loss β a k r) ^ (Axis.grid r l).card := by
  have hh : r ≤ l := Nat.le_of_add_le_add_right (Nat.le_of_dvd (by omega) hr)
  have ht := Axis.grid_tiling hr
  have hu := patch_cover hh hb k (le_of_eq (abs_of_pos ha)) (show |(0:ℝ)| ≤ a by
    rw [abs_zero]; exact ha.le) (Axis.grid r l) (fun x => x) ht.separate
  rw [ht.cover,Zval_all,lap_zero l hb,lap_zero r hb,one_mul,mul_one] at hu
  exact hu

lemma grid_lap_min (hr : r+3 ∣ l+3) (hb : 0 < β) (ha : 0 < a)
    (hc : loss β a k r ≤ a * (p-t) * V r)
    (hl : Real.exp (-a * t * (V r:ℝ)) ≤ lap r β a k) :
    Real.exp (-a * p * (V l:ℝ)) ≤ lap l β a k := by
  apply le_of_mul_le_mul_right _ (pow_pos (Real.exp_pos (loss β a k r)) (Axis.grid r l).card)
  refine le_trans ?_ (grid_lift hr hb k ha)
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hl _)
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,Real.exp_le_exp,← grid_volume hr]
  have hd := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) (Axis.grid r l).card)
  linarith only [hd]

lemma extend_size (R r N : ℕ) : ∃ l ≥ N, R+3 ∣ l+3 ∧ r+3 ∣ l+3 := by
  let L := (N+3) * ((R+3)*(r+3))
  have hl : N+3 ≤ L := Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨L-3,by omega,?_⟩
  rw [Nat.sub_add_cancel (by omega : 3 ≤ L)]
  exact ⟨dvd_mul_of_dvd_right (dvd_mul_right _ _) _, dvd_mul_of_dvd_right (dvd_mul_left _ _) _⟩

theorem select_volume (hb : 0 < β) (ha : 0 < a) (hp : floorRate β k < p)
    (r N : ℕ) : ∃ l ≥ N, r+3 ∣ l+3 ∧
      Real.exp (-a * p * (V l:ℝ)) ≤ lap l β a k := by
  obtain ⟨t,ht,ht'⟩ := exists_between hp
  have hd : 0 < a * (p-t) := mul_pos ha (sub_pos.mpr ht')
  obtain ⟨R,hR,hC,_⟩ := ((below_lap hb ht ha).and_eventually (surface_small β a k hd)).exists
  obtain ⟨l,hN,h1,h2⟩ := extend_size R r N
  exact ⟨l,hN,h2,grid_lap_min h1 hb ha hC hR.le⟩

end FTOD.EndWindow
end
