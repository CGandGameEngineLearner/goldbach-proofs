module

public import EHP.WeightedRootEnergy
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section

open Complex Real

namespace EHP

theorem cyclic_three_sum {V : Type*} [AddCommMonoid V] (v : Fin 3 → V) (i : Fin 3) :
    v i+v (i+1)+v (i+2)=∑ j, v j := by
  fin_cases i <;> norm_num [Fin.sum_univ_three] <;> abel

theorem scaled_unit_chord (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (u v : ℂ) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    (a+b)*(‖u-v‖/2)≤‖a • u-b • v‖ := by
  have he : ‖a • u-b • v‖^2=a*b*‖u-v‖^2+(a-b)^2 := by
    rw [norm_sub_sq_real,norm_sub_sq_real,norm_smul,norm_smul,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,
      real_inner_smul_left,real_inner_smul_right,hu,hv]
    ring
  have hd := norm_sub_le u v
  rw [hu,hv] at hd
  have hs := (sq_le_sq₀ (norm_nonneg (u-v)) (by norm_num : (0:ℝ)≤2)).mpr (by linarith only [hd])
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  nlinarith only [he,mul_nonneg (sq_nonneg (a-b)) (sub_nonneg.mpr hs)]

private theorem unit_chord_balance (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (u v w : ℂ) (hu : ‖u‖=1) (hv : ‖v‖=1) (hw : ‖w‖=1)
    (h : a • u+b • v+c • w=0) :
    b*c*‖v-w‖^2=(b+c)^2-a^2 := by
  have hsum : b • v+c • w= -(a • u) := by linear_combination h
  have hsq := congrArg (fun z : ℂ => ‖z‖^2) hsum
  rw [norm_add_sq_real,norm_neg,norm_smul,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,
    abs_of_nonneg hc,real_inner_smul_left,real_inner_smul_right,hu,hv,hw] at hsq
  rw [norm_sub_sq_real,hv,hw]
  nlinarith only [hsq]

/-- Tangency of the cubic at sqrt(3)/2, with zero weights allowed. -/
private theorem weighted_third_moment {m : ℕ} (d q : Fin m → ℝ)
    (hd : ∀ i, 0≤d i) (hq : ∀ i, 0≤q i)
    (h₂ : (∑ i, d i*(q i)^2)=1) (hsum : (∑ i, d i)≤4/3) :
    Real.sqrt 3/2≤∑ i, d i*(q i)^3 := by
  let u := Real.sqrt 3/2
  have hu : 0≤u := by dsimp only [u]; positivity
  have hu₂ : u^2=3/4 := by dsimp only [u]; rw [div_pow,Real.sq_sqrt (by norm_num)]; norm_num
  have h (i) : (3*u/2)*(d i*(q i)^2)-(u^3/2)*d i ≤ d i*(q i)^3 := by
    have hpoly := mul_nonneg (sq_nonneg (q i-u)) (show 0≤q i+u/2 by linarith only [hq i,hu])
    nlinarith only [mul_nonneg (hd i) hpoly]
  have htotal := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,h₂,mul_one] at htotal
  have hc : 3*u/2-(u^3/2)*(4/3)=u := by
    linear_combination -(2*u/3)*hu₂
  change u≤_
  linarith only [htotal,hc,mul_le_mul_of_nonneg_left hsum (show 0≤u^3/2 by positivity)]

/-- Three centered weighted directions. The coefficient of each opposite
chord is nonnegative even if the three directions are collinear. -/
theorem three_direction_first_moment (r : Fin 3 → ℝ) (u : Fin 3 → ℂ)
    (hr : ∀ i, 0<r i) (hu : ∀ i, ‖u i‖=1) (hc : ∑ i, r i • u i=0) :
    let S := ∑ i, r i
    (∀ i, 0≤S-2*r i) ∧
      Real.sqrt 3/2*S≤∑ i, (S-2*r i)*(‖u (i+1)-u (i+2)‖/2) := by
  dsimp only
  let S := ∑ i, r i
  let d (i : Fin 3) := 4*r (i+1)*r (i+2)/S^2
  let q (i : Fin 3) := ‖u (i+1)-u (i+2)‖/2
  have hS : 0<S := Finset.sum_pos (fun i _ => hr i) Finset.univ_nonempty
  have hd (i) : 0≤d i := by dsimp [d]; positivity [hr (i+1),hr (i+2)]
  have hq (i) : 0≤q i := by dsimp [q]; positivity
  have hid (i : Fin 3) : d i*(q i)^2=(S-2*r i)/S := by
    have h := unit_chord_balance (r i) (r (i+1)) (r (i+2))
      (hr i).le (hr _).le (hr _).le _ _ _ (hu i) (hu _) (hu _)
      ((cyclic_three_sum (fun j => r j • u j) i).trans hc)
    have hs : S=r i+r (i+1)+r (i+2) := (cyclic_three_sum r i).symm
    dsimp only [d,q]
    field_simp [hS.ne']
    rw [hs]
    nlinarith only [h]
  have hpos (i) : 0≤S-2*r i := by
    have h := mul_nonneg (hd i) (sq_nonneg (q i))
    rw [hid] at h
    have hh := mul_nonneg h hS.le
    rwa [div_mul_cancel₀ _ hS.ne'] at hh
  have h₂ : (∑ i, d i*(q i)^2)=1 := by
    simp_rw [hid]
    rw [←Finset.sum_div,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const]
    simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    change (3*S-2*S)/S=1
    field_simp
    ring
  have htotal : (∑ i, d i)≤4/3 := by
    dsimp only [d]
    rw [←Finset.sum_div,div_le_iff₀ (sq_pos_of_pos hS)]
    simp only [S,Fin.sum_univ_three]
    norm_num
    nlinarith only [sq_nonneg (r 0-r 1),sq_nonneg (r 0-r 2),sq_nonneg (r 1-r 2)]
  have h := weighted_third_moment d q hd hq h₂ htotal
  refine ⟨hpos,?_⟩
  change Real.sqrt 3/2*S≤∑ i, (S-2*r i)*q i
  calc
    _ ≤ (∑ i, d i*(q i)^3)*S := mul_le_mul_of_nonneg_right h hS.le
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      have hi := (eq_div_iff hS.ne').mp (hid i)
      calc
        d i*(q i)^3*S = (d i*(q i)^2*S)*q i := by ring
        _ = _ := by rw [hi]

end EHP
