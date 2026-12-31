import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.Crowding
import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.GreenField

noncomputable section
namespace GLim.Heat
open MeasureTheory Filter Topology Real Power

def EventuallyBelow (b : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ r < b, ∀ᶠ j in atTop, r < f j

variable {b c : ℝ} {f h : ℕ → ℝ}

lemma EventuallyBelow.of_limit (hf : Tendsto f atTop (𝓝 b))
    (hle : ∀ᶠ i in atTop, f i ≤ h i) : EventuallyBelow b h := by
  intro r hr
  filter_upwards [hf.eventually (lt_mem_nhds hr),hle] with i hi hi'
  exact lt_of_lt_of_le hi hi'

lemma EventuallyBelow.close {α : Type*} {l : Filter α} [NeBot l] {u : α → ℝ}
    (hu : Tendsto u l (𝓝 b)) (h : ∀ᶠ i in l, EventuallyBelow (u i) f) :
    EventuallyBelow b f := by
  intro r hr
  obtain ⟨i,hi,hi'⟩ := ((hu.eventually (lt_mem_nhds hr)).and h).exists
  exact hi' r hi

lemma decay_linear (hc : 0 < c) :
    Tendsto (fun t : ℝ => t * exp (-(c*t))) atTop (𝓝 0) := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop hc)).div_const c
  simp only [Function.comp_def,id,pow_one,zero_div] at h
  exact h.congr fun x => by field_simp

lemma mass_asymptotic (hc : 0 < c) :
    Tendsto (fun t : ℝ => t * mass (c*t)) atTop (𝓝 (1/(2*c))) := by
  have h := tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (show 0 < 2*c by positivity))
  have h' := ((tendsto_const_nhds (x := (1:ℝ))).sub h).div_const (2*c)
  simp only [Function.comp_def,id,sub_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  unfold mass
  rw [show -(2*c*t) = -2*(c*t) by ring]
  field_simp

def cutSize (j : ℕ) : ℝ := (j:ℝ)+1
lemma cut_pos (j : ℕ) : 0 < cutSize j := by unfold cutSize; positivity
lemma cut_large : Tendsto cutSize atTop atTop :=
  tendsto_atTop_mono (f := fun j : ℕ => (j:ℝ))
    (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

structure Samples (C : ℝ) where
  n : ℕ → ℕ
  large : Tendsto n atTop atTop
  pos : ∀ j, 0 < (n j : ℝ)
  x : ∀ j, Fin (n j) → Y
  u : ℕ → Y → ℝ
  int : ∀ j, Integrable (u j) μ
  sq : ∀ j, Integrable (fun y => u j y ^ 2) μ
  bd : ∀ j, (∫ y, u j y ^ 2 ∂μ) ≤ C
  err : ∀ j, (∫ y, |V (x j) y - u j y| ∂μ) ≤ 1/(cutSize j)^2

namespace Samples
variable {C : ℝ} (s : Samples C)

def I (c : ℝ) (j : ℕ) := kept (c*s.n j) (cutSize j) (s.x j)

lemma large' : Tendsto (fun j => (s.n j : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp s.large

lemma density (hc : 0 < c) :
    Tendsto (fun j => ((s.I c j).card:ℝ) / (s.n j:ℝ)) atTop (𝓝 1) := by
  let r (j : ℕ) := ((lost (c*s.n j) (cutSize j) (s.x j)).card:ℝ)
  have h₁ : Tendsto (fun j => r j * mass (3*(c*s.n j)/8)) atTop (𝓝 0) := by
    have hu : Tendsto (fun j => (16*C+(1/(2*(c/8)))^2)/cutSize j + 8*(1/(cutSize j)^2))
        atTop (𝓝 0) := by
      have ht := (tendsto_const_nhds (x := (16*C+(1/(2*(c/8)))^2))).div_atTop cut_large
      have hr := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp cut_large)
      simpa using ht.add (hr.const_mul 8)
    refine squeeze_zero (fun j => mul_nonneg (Nat.cast_nonneg _) (mass_nonneg
      (by have := s.pos j; positivity))) (fun j => ?_) hu
    have hn := s.pos j
    have hl := cut_pos j
    have hb : 0 < c*s.n j/8 := by positivity
    have hm : s.n j * mass (c*s.n j/8) ≤ 1/(2*(c/8)) := by
      exact (mul_le_mul_of_nonneg_left (mass_le hb) hn.le).trans_eq (by field_simp)
    refine (removed (mul_pos hc hn) hl (s.x j) (s.int j) (s.sq j)).trans
      (add_le_add (div_le_div_of_nonneg_right ?_ hl.le) (mul_le_mul_of_nonneg_left (s.err j) (by norm_num)))
    exact add_le_add (mul_le_mul_of_nonneg_left (s.bd j) (by norm_num))
      (pow_le_pow_left₀ (mul_nonneg hn.le (mass_nonneg hb)) hm _)
  have h₂ := (mass_asymptotic (show 0 < 3*c/8 by positivity)).comp s.large'
  have h₃ := h₁.div h₂ (by positivity)
  rw [zero_div] at h₃
  have h₄ := (tendsto_const_nhds (x := (1:ℝ))).sub h₃
  rw [sub_zero] at h₄
  refine h₄.congr fun j => ?_
  have hn := s.pos j
  have he : 0 < mass (3*(c*s.n j)/8) :=
    div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith [mul_pos hc hn]))) (by positivity)
  have hcard : ((s.I c j).card:ℝ) + r j = s.n j := by
    unfold r I
    exact_mod_cast split_card (c*s.n j) (cutSize j) (s.x j)
  simp only [Pi.div_apply, Function.comp_apply]
  rw [show 3*c/8*s.n j = 3*(c*s.n j)/8 by ring]
  rw [mul_div_mul_right _ _ he.ne']
  field_simp
  linarith only [hcard]

def power (c : ℝ) (j : ℕ) := ∫ w, conv (c*s.n j) (s.u j) w ^ 2 ∂μ

lemma pair_bound (hc : 0 < c) {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) (j : ℕ) :
    let n := (s.n j:ℝ)
    let I := s.I c j
    ((∑ i ∈ I, ∑ l ∈ I, g ((1+δ)*(c*n)/2) (dot (s.x j i) (s.x j l))) / n
        - n * exp (-(δ*c/2*n))) / (16*c) -
      (1/(2*c))^2/4 - 2/cutSize j ≤ s.power c j := by
  have hn := s.pos j
  have hl := cut_pos j
  have ha := mul_pos hc hn
  have h₁ := field_pair_lower ha hd hd1 (s.x j) (s.I c j)
  have h₂ := retained ha hl (s.x j) (s.int j) (s.sq j)
  have hm : s.n j * mass (c*s.n j) ≤ 1/(2*c) :=
    (mul_le_mul_of_nonneg_left (mass_le ha) hn.le).trans_eq (by field_simp)
  have hq := pow_le_pow_left₀ (mul_nonneg hn.le (mass_nonneg ha)) hm 2
  have he : 8*cutSize j * (∫ y, |V (s.x j) y - s.u j y| ∂μ) ≤ 8/cutSize j :=
    (mul_le_mul_of_nonneg_left (s.err j) (by positivity)).trans_eq (by field_simp)
  have hd' : ((s.I c j).card:ℝ)^2 ≤ (s.n j:ℝ)^2 := by
    have h : (s.I c j).card ≤ s.n j := by simpa using Finset.card_le_univ (s.I c j)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h) _
  have ht := mul_le_mul_of_nonneg_right hd' (exp_pos (-(c*s.n j)*δ/2)).le
  have hu := (div_le_div_of_nonneg_right (sub_le_sub_left ht
    (∑ i ∈ s.I c j, ∑ l ∈ s.I c j, g ((1+δ)*(c*s.n j)/2) (dot (s.x j i) (s.x j l))))
      (by positivity : 0 ≤ 4*(c*s.n j))).trans (h₁.trans h₂)
  dsimp only [power]
  rw [show -(δ*c/2*s.n j) = -(c*s.n j)*δ/2 by ring]
  have alg (z : ℝ) :
      (z / s.n j - s.n j * exp (-(c*s.n j)*δ/2)) / (16*c) =
      (z - (s.n j:ℝ)^2 * exp (-(c*s.n j)*δ/2)) / (4*(c*s.n j)) / 4 := by
    field_simp
    ring
  rw [alg]
  linarith only [hu,hq,he,show 8/cutSize j = 4*(2/cutSize j) by ring]

end Samples
end GLim.Heat
end
