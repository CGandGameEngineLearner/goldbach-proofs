import Conjectures.TriangleLogSaving.Dc06.Track

-- Adapted from our earlier DB12 cost estimates using DC05 geometry.
open Finset Real
noncomputable section
namespace Spill
open Lanes Wdg
variable {m K Z N D : ℕ} {X V d δ u : ℝ}
private theorem costRate (g : Env m K Z N D X V d δ u) :
    (log Z)^3/64 ≤ rate X V d ∧ rate X V d ≤ (log Z)^3 := by
  have hv := g.wide
  have hd := g.gap
  have hx : d ≤ X := by rw [← g.prod]; nlinarith
  have hn : 8*(N:ℝ) ≤ 9*Z := by exact_mod_cast g.zn
  have hz : X ≤ (Z:ℝ) := by linarith [g.half]
  have vl : log Z / 4 ≤ log V := by
    have hl := log_le_log (show (0:ℝ) < Z by linarith)
      (g.big.trans (pow_le_pow_left₀ (by linarith) (show V/2 ≤ V by linarith) 4))
    rw [log_pow] at hl
    norm_num at hl
    linarith
  have dl := log_le_log g.vp (show V ≤ d by linarith)
  have xl := log_le_log (show 0 < d by linarith) hx
  have zl := log_le_log (show 0 < X by linarith) hz
  have h := g.large
  unfold rate
  rw [show log Z ^ 3 / 64 = log Z/4*(log Z/4)*(log Z/4) by ring,
    show log Z ^ 3 = log Z*log Z*log Z by ring]
  have hvl : 0 ≤ log V := by linarith
  have hdl : 0 ≤ log d := by linarith
  constructor <;> gcongr <;> linarith

private theorem costPos (g : Env m K Z N D X V d δ u) :
    0 ≤ A m δ ∧ A m δ ≤ δ/m := by
  have ht := g.pos
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by have := g.mp; omega)
  have hd := mul_le_mul_of_nonneg_right hm ht
  have : 0 ≤ 1-2*δ := by linarith [g.tinyD]
  unfold A w
  exact ⟨by positivity, mul_le_of_le_one_left (by positivity) (by linarith)⟩

private theorem costWidth (g : Env m K Z N D X V d δ u)
    (i : ℕ) (hi : 1 ≤ i) (hi' : i < 2*K) :
    2048*(A m δ*B m δ) ≤ ((K/m^2 : ℕ):ℝ)*(width m K i δ * width m K (i+1) δ) := by
  have hk := g.k
  have kp : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have mm : 0 < m := by have := g.mp; omega
  have mp : (0:ℝ) < m := by exact_mod_cast mm
  have hp : 0 ≤ h K := by unfold h; positivity
  have ht := g.pos
  have hf : (K:ℝ)/(2*(m:ℝ)^2) ≤ ((K/m^2 : ℕ):ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hq := Nat.div_add_mod K (m^2)
    have hr := Nat.mod_lt K (show 0 < m^2 by positivity)
    have he : K ≤ K/m^2*(2*m^2) := by
      rw [mul_left_comm, mul_comm (K/m^2)]
      have := g.scale
      omega
    exact_mod_cast he
  have hm : (m:ℝ)*δ ≤ 1/10^11 := by
    have sc : (10:ℝ)^12*m^2 ≤ K := by exact_mod_cast g.scale
    have hn := (mul_le_mul_of_nonneg_right sc (sq_nonneg δ)).trans g.thin
    nlinarith only [hn, sq_nonneg ((m:ℝ)*δ - 1/10^11)]
  obtain ⟨ap,aw⟩ := costPos g
  have ba : 2048*(A m δ*B m δ) ≤ ((K/m^2 : ℕ):ℝ)*(A m δ*h K) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hf (mul_nonneg ap hp))
    rw [mul_left_comm _ (A m δ), mul_left_comm _ (A m δ)]
    apply mul_le_mul_of_nonneg_left _ ap
    unfold B h
    refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right aw
      (by norm_num : (0:ℝ) ≤ 2)) (by norm_num)) ?_
    field_simp
    linarith only [hm]
  have bh : 2048*(A m δ*B m δ) ≤ ((K/m^2 : ℕ):ℝ)*(h K*h K) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hf (mul_nonneg hp hp))
    unfold B h
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul aw
      (div_le_div_of_nonneg_right aw (by norm_num : (0:ℝ) ≤ 2)) (by positivity)
      (by positivity)) (by norm_num)) ?_
    field_simp
    linarith only [g.thin]
  simp only [width, show i ≠ 0 by omega, show i ≠ 2*K+1 by omega,
    show i ≠ 2*K by omega, show i+1 ≠ 0 by omega, show i+1 ≠ 1 by omega,
    show i+1 ≠ 2*K+1 by omega, or_false, false_or, ite_false]
  split_ifs
  · omega
  · exact ba
  · rwa [mul_comm (h K)]
  · exact bh

theorem cost {s t : ℕ × ℕ} (g : Route m K Z N D X V d δ u s t) {l i : ℕ}
    (hl : l < K) (hi : 1 ≤ i) (hi' : i < 2*K) (S T : Set ℕ) :
    let r := fun i => width m K i δ
    let v := fun i => mark m K s t l i V d δ
    qty m N X δ * (freq Z (r i) (v i) S - freq Z (r (i+1)) (v (i+1)) T - 1/(log Z)^3) ≤
      ((K/m^2 : ℕ):ℝ)*(fee Z N (r i) (v i) (r (i+1)) (v (i+1)) S T:ℝ)*((1+u)*rate X V d) := by
  intro r v
  obtain ⟨⟨hu,ha,ha'⟩,_⟩ := g.size l hl i (by omega)
  obtain ⟨⟨hw,hb,hb'⟩,_⟩ := g.size l hl (i+1) (by omega)
  obtain ⟨hl,hr⟩ := g.prodOK l hl i hi'.le
  have hc := arcCost g.toSite ha ha' hb hb' hu hw hl hr S T
  let z := sg N*X*(freq Z (r i) (v i) S - freq Z (r (i+1)) (v (i+1)) T - 1/(log Z)^3)
  let f : ℝ := fee Z N (r i) (v i) (r (i+1)) (v (i+1)) S T
  change z * (r i*r (i+1)) ≤ f*(32*(log Z)^3) at hc
  unfold qty
  rw [mul_right_comm]
  change z * (A m δ*B m δ) ≤ ((K/m^2 : ℕ):ℝ)*f*((1+u)*rate X V d)
  have hf : 0 ≤ f := Nat.cast_nonneg _
  have hp : 0 < log Z := by linarith [g.large]
  have hu' := g.eps
  have hd := (costRate g.toEnv).1
  have hrate : 0 ≤ rate X V d := le_trans (by positivity) hd
  rcases le_total z 0 with hz|hz
  · have ap := (costPos g.toEnv).1
    unfold B
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg hz (by positivity)) (by positivity)
  · let q := ((K/m^2 : ℕ):ℝ)
    have hq : 0 ≤ q := Nat.cast_nonneg _
    have hw' : 2048*(A m δ*B m δ) ≤ q*(r i*r (i+1)) := costWidth g.toEnv i hi hi'
    change _ ≤ q*f*((1+u)*rate X V d)
    linarith only [mul_le_mul_of_nonneg_left hw' hz, mul_le_mul_of_nonneg_left hc hq,
      mul_le_mul_of_nonneg_left hd (mul_nonneg hq hf),
      mul_nonneg (mul_nonneg (mul_nonneg hq hf) hu'.le) hrate]

end Spill
