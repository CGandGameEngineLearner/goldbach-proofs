import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Spectral.Strip
-- SPDX-License-Identifier: Apache-2.0

/-! ### StageBranch -/

/-! The weighted Hecke equation at an arbitrary cusp with its two new labels. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
variable [NeZero N] {χ : DirichletCharacter ℂ N} {F : Motion → ℂ}
variable {p : ℕ} [Fact p.Prime] {a : ℕ → ℂ}

def GaussBranches {N : ℕ} (F : Motion → ℂ) (p : ℕ) [Fact p.Prime] (ap : ℂ)
    (γ δ ε : SL(2,ℤ)) (z w : ℂ) := ∀ g : Motion,
  (rad p:ℂ) * ap * F (deck γ * g) =
    z * F (deck δ * ((stretch (rad p) (rad_pos p))⁻¹ * g)) +
    w * ∑ b : ZMod p,
      F (deck ε * ((stretch (rad p) (rad_pos p) * up ((N:ℝ)*b.val)) * g))

lemma pick_label (hm : Automorphic χ F) (hp : ¬p ∣ N)
    (γ δ : SL(2,ℤ)) (x y : Option (ZMod p))
    (e : coset x * γ.val = δ.val * wideRep N y) :
    ∃ (δ₀ : SL(2,ℤ)) (z : ℂ), ‖z‖ = 1 ∧
      ((p:ZMod N) = 1 → δ₀ = γ ∧ z = 1) ∧
      ∀ g, badge χ x * F (deck δ * g) = z * F (deck δ₀ * g) := by
  by_cases h : (p:ZMod N) = 1
  · refine ⟨γ,1,norm_one,fun _ => ⟨rfl,rfl⟩,fun g => ?_⟩
    simpa only [map_one,badge] using hm.align_value (plate_unit hp x) (same_good h e) g
  exact ⟨δ,badge χ x,χ.unit_norm_eq_one (plate_unit hp x).unit,
    fun e => (h e).elim,fun _ => rfl⟩

theorem at_cusp (hm : Automorphic χ F) (he : AtAll χ F a) (hp : ¬p ∣ N)
    (γ : SL(2,ℤ)) :
    ∃ (δ ε : SL(2,ℤ)) (z w : ℂ), ‖z‖ = 1 ∧ ‖w‖ = 1 ∧
      ((p:ZMod N) = 1 → δ = γ ∧ ε = γ ∧ z = 1 ∧ w = 1) ∧
      GaussBranches (N:=N) F p (a p) γ δ ε z w := by
  obtain ⟨σ,β,h⟩ := branch_perm hp γ
  obtain ⟨δ,z,hz,hδ,H⟩ := pick_label hm hp _ _ _ _ (h none)
  obtain ⟨ε,w,hw,hε,J⟩ := pick_label hm hp _ _ _ _ (h (some 0))
  refine ⟨δ,ε,z,w,hz,hw,fun t => ⟨(hδ t).1,(hε t).1,(hδ t).2,(hε t).2⟩,?_⟩
  intro g
  rw [←he p hp,←Equiv.sum_comp σ,Fintype.sum_option,mul_sum]
  congr 1
  · rw [←mul_assoc,factor_motion (h none),mul_assoc,H,wide_high]
  refine sum_congr rfl fun b _ => ?_
  rw [←mul_assoc,factor_motion (h (some b)),mul_assoc,wide_low]
  have ee := hm.align_value (plate_unit hp _) (same_small hp (h (some b)) (h (some 0)))
  exact (ee _).trans (J _)

end MovingPlane.Hecke.Stage
end

/-! ### StageIntervals -/

/-! Two changes of variable for the horizontal averages and Fourier coefficients. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
variable [NeZero N] {χ : DirichletCharacter ℂ N} {F : Motion → ℂ}
variable {p : ℕ} [Fact p.Prime] {a : ℕ → ℂ}

lemma cyclic_sum (p : ℕ) [NeZero p] (f : ℕ → ℂ) :
    (∑ b : ZMod p, f b.val) = ∑ j ∈ range p, f j := by
  refine sum_bij (fun b _ => b.val) (fun b _ => mem_range.mpr b.val_lt)
    (fun _ _ _ _ e => ZMod.val_injective _ e) ?_ (fun _ _ => rfl)
  exact fun j hj => ⟨(j:ZMod p),mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hj)⟩

lemma repeated_period {f : ℝ → ℂ} {L : ℝ} (hf : Continuous f) (h : Function.Periodic f L)
    (p : ℕ) [NeZero p] :
    (∫ x in (0:ℝ)..L, f (p*x)) = ∫ x in (0:ℝ)..L, f x := by
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have H := h.intervalIntegral_add_zsmul_eq (p:ℤ) 0 (fun x y => hf.intervalIntegrable x y)
  simp only [zero_add,Int.cast_natCast,zsmul_eq_mul] at H
  rw [intervalIntegral.integral_comp_mul_left f hp,mul_zero,H,Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_natCast,←mul_assoc,inv_mul_cancel₀,one_mul]
  exact Nat.cast_ne_zero.mpr (NeZero.ne _)

lemma period_sum {f : ℝ → ℂ} (hf : Continuous f) (L : ℝ) (p : ℕ) [NeZero p] :
    (∫ x in (0:ℝ)..L, ∑ b : ZMod p, f ((L * b.val + x) / p)) =
    (p:ℂ) * ∫ x in (0:ℝ)..L, f x := by
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  let a (n : ℕ) := L*n/p
  have h (b : ZMod p) : (∫ x in (0:ℝ)..L, f ((L * b.val + x) / p)) =
      (p:ℂ) * ∫ x in a b.val..a (b.val+1), f x := by
    rw [intervalIntegral.integral_comp_add_left (fun y => f (y/p)),
      intervalIntegral.integral_comp_div f hp,Complex.real_smul,Complex.ofReal_natCast, add_zero,show a (b.val+1) = (L*b.val+L)/p by simp [a,mul_add]]
  rw [intervalIntegral.integral_finsetSum (fun b _ =>
    (show Continuous (fun x => f ((L * b.val + x) / p)) by fun_prop).intervalIntegrable _ _)]
  simp_rw [h]
  rw [←mul_sum,cyclic_sum p (fun n => ∫ x in a n..a (n+1), f x),
    intervalIntegral.sum_integral_adjacent_intervals (a:=a) (n:=p)
      (fun n _ => hf.intervalIntegrable _ _)]
  simp [a,hp]

def tower (p : ℕ) [Fact p.Prime] := stretch (rad p) (rad_pos p)

lemma tower_low (p : ℕ) [Fact p.Prime] (x : ℝ) :
    tower p * up x = up (x / p) * tower p := by
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [tower,stretch_up,rad_sq,div_mul_cancel₀ _ hp]

lemma tower_high (p : ℕ) [Fact p.Prime] (x : ℝ) :
    (tower p)⁻¹ * up x = up (p*x) * (tower p)⁻¹ := by
  apply mul_left_cancel (a:=tower p)
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [mul_inv_cancel_left,←mul_assoc,tower_low,mul_div_cancel_left₀ _ hp,mul_inv_cancel_right]

end MovingPlane.Hecke.Stage
end

/-! ### StageConstant -/

/-! The two-term recurrence for constant coefficients at the congruence cusps. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
variable [NeZero N] {χ : DirichletCharacter ℂ N} {F : Motion → ℂ}
variable {p : ℕ} [Fact p.Prime] {a : ℕ → ℂ}

def sectionFn (F : Motion → ℂ) (γ : SL(2,ℤ)) (g : Motion) (x : ℝ) :=
  F (deck γ * (up x * g))

lemma continuous_section (hc : Continuous F) (γ : SL(2,ℤ)) (g : Motion) :
    Continuous (sectionFn F γ g) := by unfold sectionFn; have := cont_up; fun_prop

def constant (N : ℕ) (F : Motion → ℂ) (γ : SL(2,ℤ)) (g : Motion) :=
  ∫ x in (0:ℝ)..N, sectionFn F γ g x

lemma constant_rep (hm : Automorphic χ F) (γ : SL(2,ℤ)) (g : Motion) :
    constant N F (rep (label N γ)) g = constant N F γ g := by
  simp only [constant,sectionFn,hm.rep_value]

lemma branch_points {γ δ ε : SL(2,ℤ)} {z w v : ℂ}
    (h : GaussBranches (N:=N) F p v γ δ ε z w) (g : Motion) (x : ℝ) :
    (rad p:ℂ)*v*sectionFn F γ g x =
      z * sectionFn F δ ((tower p)⁻¹*g) (p*x) +
      w * ∑ b : ZMod p, sectionFn F ε (tower p*g) (((N:ℝ)*b.val+x)/p) := by
  rw [sectionFn,h]
  change z * F (deck δ * ((tower p)⁻¹ * (up x * g))) +
      w * ∑ b : ZMod p, F (deck ε * ((tower p * up ((N:ℝ)*b.val)) * (up x * g))) = _
  rw [←mul_assoc (tower p)⁻¹,tower_high,mul_assoc (up _)]
  unfold sectionFn
  congr 2
  refine sum_congr rfl fun b _ => ?_
  rw [mul_assoc (tower p),←mul_assoc (up _),up_mul,←mul_assoc (tower p),tower_low,mul_assoc]

lemma branch_integrals (hm : Automorphic χ F) (hc : Continuous F)
    {γ δ ε : SL(2,ℤ)} {z w v : ℂ}
    (h : GaussBranches (N:=N) F p v γ δ ε z w) (g : Motion) :
    (rad p:ℂ) * v * constant N F γ g =
    z * constant N F δ ((tower p)⁻¹ * g) +
      w * ((p:ℂ) * constant N F ε (tower p*g)) := by
  unfold constant
  rw [←intervalIntegral.integral_const_mul]
  simp_rw [branch_points h]
  have h₁ : Continuous (fun x : ℝ => sectionFn F δ ((tower p)⁻¹*g) (p*x)) :=
    (continuous_section hc ..).comp (by fun_prop)
  have h₂ : Continuous (fun x : ℝ => ∑ b : ZMod p,
      sectionFn F ε (tower p*g) (((N:ℝ)*b.val+x)/p)) :=
    continuous_finsetSum _ fun b _ => (continuous_section hc ..).comp (by fun_prop)
  rw [intervalIntegral.integral_add ((h₁.const_mul z).intervalIntegrable ..)
    ((h₂.const_mul w).intervalIntegrable ..),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,repeated_period (continuous_section hc δ ((tower p)⁻¹*g)) (hm.period δ ((tower p)⁻¹*g)) p,
    period_sum (continuous_section hc ε (tower p*g)) (N:ℝ) p]

theorem constant_rule (hm : Automorphic χ F) (ht : Tame F) (he : AtAll χ F a)
    (hp : ¬p ∣ N) (γ : SL(2,ℤ)) :
    ∃ (δ ε : SL(2,ℤ)) (z w : ℂ), ‖z‖ = 1 ∧ ‖w‖ = 1 ∧
      ((p:ZMod N) = 1 → δ = γ ∧ ε = γ ∧ z = 1 ∧ w = 1) ∧
      ∀ g : Motion, (rad p:ℂ) * a p * constant N F γ g =
      z * constant N F δ ((tower p)⁻¹*g) + w * ((p:ℂ) * constant N F ε (tower p*g)) := by
  obtain ⟨δ,ε,z,w,hz,hw,hq,h⟩ := at_cusp hm he hp γ
  exact ⟨δ,ε,z,w,hz,hw,hq,branch_integrals hm ht.continuous h⟩

end MovingPlane.Hecke.Stage
end

/-! ### StageMax -/

/-! Maximum of the normalized constant coefficients and the two directions of the recurrence. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
variable [NeZero N] {χ : DirichletCharacter ℂ N} {F : Motion → ℂ}
variable {p : ℕ} [Fact p.Prime] {a : ℕ → ℂ}

def dil (t : ℝ) := if h : 0 < t then stretch t h else 1
lemma dil_eq {t : ℝ} (h : 0 < t) : dil t = stretch t h := dif_pos h
lemma dil_mul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : dil s * dil t = dil (s*t) := by
  rw [dil_eq hs,dil_eq ht,dil_eq (mul_pos hs ht),stretch_product]

@[simp] lemma dil_one : dil 1 = 1 := by rw [dil_eq one_pos,stretch_one]
lemma dil_inv {t : ℝ} (ht : 0 < t) : (dil t)⁻¹ = dil t⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [dil_mul ht (inv_pos.mpr ht),mul_inv_cancel₀ ht.ne',dil_one]

lemma tower_dil (p : ℕ) [Fact p.Prime] : tower p = dil (rad p) := (dil_eq (rad_pos _)).symm

def profile (N : ℕ) (F : Motion → ℂ) (g : Motion) (t : ℝ) (γ : SL(2,ℤ)) :=
  (t:ℂ) * constant N F γ (dil t * g)

theorem profile_rule (hm : Automorphic χ F) (ht : Tame F) (he : AtAll χ F a)
    (hp : ¬p ∣ N) (γ : SL(2,ℤ)) :
    ∃ (δ ε : SL(2,ℤ)) (z w : ℂ), ‖z‖ = 1 ∧ ‖w‖ = 1 ∧
      ((p:ZMod N) = 1 → δ = γ ∧ ε = γ ∧ z = 1 ∧ w = 1) ∧
      ∀ (g : Motion) (t : ℝ), 0 < t → a p * profile N F g t γ =
      z * profile N F g (t / rad p) δ + w * profile N F g (t * rad p) ε := by
  obtain ⟨δ,ε,z,w,hz,hw,hq,H⟩ := constant_rule hm ht he hp γ
  refine ⟨δ,ε,z,w,hz,hw,hq,fun g t h => ?_⟩
  have e := H (dil t * g)
  have hr := rad_pos p
  rw [tower_dil,dil_inv hr,←mul_assoc (dil _),dil_mul (inv_pos.mpr hr) h,
    inv_mul_eq_div,←mul_assoc (dil _),dil_mul hr h,mul_comm (rad p)] at e
  have heq : (rad p:ℂ)^2 = p := by exact_mod_cast rad_sq p
  simp only [profile,Complex.ofReal_div,Complex.ofReal_mul]
  have hv := rad_ne p
  rw [←heq] at e
  field_simp
  linear_combination t * e

def height (N : ℕ) [NeZero N] (F : Motion → ℂ) (g : Motion) (t : ℝ) :=
  univ.sup' univ_nonempty (fun i : Labels N => ‖profile N F g t (rep i)‖)

lemma height_hit (N : ℕ) [NeZero N] (F : Motion → ℂ) (g : Motion) (t : ℝ) :
    ∃ γ, height N F g t = ‖profile N F g t γ‖ := by
  obtain ⟨i,_,e⟩ := exists_mem_eq_sup' univ_nonempty
    (fun i : Labels N => ‖profile N F g t (rep i)‖)
  exact ⟨rep i,e⟩

lemma height_nn (N : ℕ) [NeZero N] (F : Motion → ℂ) (g : Motion) (t : ℝ) :
    0 ≤ height N F g t := by
  obtain ⟨γ,e⟩ := height_hit N F g t
  rw [e]; exact norm_nonneg _

lemma profile_le (hm : Automorphic χ F) (g : Motion) (t : ℝ) (γ : SL(2,ℤ)) :
    ‖profile N F g t γ‖ ≤ height N F g t := by
  have h := le_sup' (fun i : Labels N => ‖profile N F g t (rep i)‖)
    (mem_univ (label N γ))
  simpa only [profile,constant_rep hm,height] using h

theorem height_step (hm : Automorphic χ F) (ht : Tame F) (he : AtAll χ F a)
    (hp : ¬p ∣ N) (g : Motion) {t : ℝ} (h : 0 < t) :
    ‖a p‖ * height N F g t ≤ height N F g (t/rad p) + height N F g (t*rad p) := by
  obtain ⟨γ,eq⟩ := height_hit N F g t
  obtain ⟨δ,ε,z,w,hz,hw,_,H⟩ := profile_rule hm ht he hp γ
  rw [eq,←norm_mul,H g t h]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,hz,hw,one_mul,one_mul]
  exact add_le_add (profile_le hm ..) (profile_le hm ..)

theorem height_return (hm : Automorphic χ F) (ht : Tame F) (he : AtAll χ F a)
    (hp : ¬p ∣ N) (hq : (p:ZMod N) = 1) (g : Motion) {t : ℝ} (h : 0 < t) :
    height N F g (t*rad p) ≤ ‖a p‖ * height N F g t + height N F g (t/rad p) := by
  obtain ⟨γ,eq⟩ := height_hit N F g (t*rad p)
  obtain ⟨δ,ε,z,w,_,_,Q,H⟩ := profile_rule hm ht he hp γ
  obtain ⟨rfl,rfl,rfl,rfl⟩ := Q hq
  have h₁ := H g t h
  rw [one_mul,one_mul,add_comm,←sub_eq_iff_eq_add] at h₁
  rw [eq,←h₁]
  apply (norm_sub_le ..).trans
  rw [norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (profile_le hm ..) (norm_nonneg _)) (profile_le hm ..)

end MovingPlane.Hecke.Stage
end

/-! ### StageTame -/

/-! Uniform cusp estimates at every height from dyadic estimates at finitely many labels. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
variable [NeZero N] {χ : DirichletCharacter ℂ N} {F : Motion → ℂ}
variable {p : ℕ} [Fact p.Prime] {a : ℕ → ℂ}

lemma Tame.uniform (hm : Automorphic χ F) (ht : Tame F) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ j, Controlled (post γ j) R (C * growth j) F := by
  obtain ⟨r,hr⟩ := exists_nat_gt (max 0 R)
  have h₀ := Nat.cast_pos.mp ((le_max_left _ _).trans_lt hr)
  choose C hc h using fun i : Labels N => ht (rep i) r h₀
  have hs := sum_nonneg (s:=univ) (f:=C) (fun i _ => hc i)
  refine ⟨(∑ i, C i)+1,by positivity,fun γ j u hu => ?_⟩
  have he := h (label N γ) j u (hu.trans ((le_max_right _ _).trans hr.le))
  have hb := mul_le_mul_of_nonneg_right (show C (label N γ) ≤ (∑ i, C i)+1 from
    (single_le_sum (f:=C) (fun i _ => hc i) (mem_univ _)).trans
      (le_add_of_nonneg_right zero_le_one)) (growth_pos j).le
  simp only [post,mul_assoc (_:Motion),hm.rep_value] at he ⊢
  exact ⟨he.1.trans hb,fun a ha => (he.2 a ha).trans (mul_le_mul_of_nonneg_right hb dist_nonneg)⟩

lemma near_level {t B : ℝ} (ht : 0 < t) (hb : 2 ≤ B) (hu : t ≤ B) :
    ∃ j, 1 ≤ level j * t ∧ level j * t ≤ B := by
  by_cases h : t ≤ 1
  · obtain ⟨j,hj,hk⟩ := exists_nat_pow_near (one_le_inv_iff₀.mpr ⟨ht,h⟩)
      (show (1:ℝ) < 2 by norm_num)
    rw [←one_div] at hj hk
    refine ⟨j+1,((div_lt_iff₀ ht).mp hk).le,?_⟩
    have := (le_div_iff₀ ht).mp hj
    rw [level,pow_succ',mul_assoc]
    linarith
  · exact ⟨0,by simpa [level] using (le_of_not_ge h),by simpa [level] using hu⟩

lemma growth_bound {ε : ℝ} (he : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ j,
    growth j ≤ C * level j ^ (1+ε) := by
  obtain ⟨C,hc,h⟩ := poly_bound (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) he) 1
  refine ⟨C+1,by positivity,fun j => ?_⟩
  have heq : (2 ^ ε : ℝ)^j = level j ^ ε := by
    rw [level,←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm ε,
      Real.rpow_natCast_mul (by norm_num)]
  have hj := h j
  rw [pow_one,heq] at hj
  have hl := level_pos j
  rw [growth,Real.rpow_add hl,Real.rpow_one]
  calc
    _ ≤ C * level j ^ ε * level j := mul_le_mul_of_nonneg_right hj hl.le
    _ = C * (level j * level j ^ ε) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma dil_size {s B : ℝ} (hs : 1 ≤ s) (hb : s ≤ B) : size (dil s) ≤ 2+B := by
  have hp := zero_lt_one.trans_le hs
  simp only [size,dil_eq hp,stretch,abs_zero,add_zero,abs_of_pos hp,abs_of_pos (one_div_pos.mpr hp)]
  linarith [(div_le_iff₀ hp).mpr (show (1:ℝ) ≤ 1*s by linarith)]

lemma dil_split {t : ℝ} (ht : 0 < t) (j : ℕ) :
    dil t = floorMap j * dil (level j * t) := by
  have hj := level_pos j
  rw [floorMap,←dil_eq,dil_mul (inv_pos.mpr hj) (mul_pos hj ht),inv_mul_cancel_left₀ hj.ne']

theorem Tame.at_dil (hm : Automorphic χ F) (ht : Tame F)
    {R B ε : ℝ} (hr : 0 ≤ R) (hb : 2 ≤ B) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (γ : SL(2,ℤ)) (t : ℝ), 0 < t → t ≤ B →
      Controlled (deck γ * dil t) R (C / t ^ (1+ε)) F := by
  obtain ⟨C,hc,h⟩ := ht.uniform hm ((2+B)*R)
  obtain ⟨D,hd,H⟩ := growth_bound he
  have hp : 0 < B := by linarith
  refine ⟨C * D * B ^ (1+ε),by positivity,fun γ t h₀ h₁ u hu => ?_⟩
  obtain ⟨j,hj,hk⟩ := near_level h₀ hb h₁
  have hl := level_pos j
  have hs := h γ j (dil (level j * t) * u) ((size_submul ..).trans
    (mul_le_mul (dil_size hj hk) hu (size_nonneg _) (by positivity)))
  have H₁ : C * growth j ≤ C * D * B ^ (1+ε) / t ^ (1+ε) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ C * (D * level j ^ (1+ε)) * t ^ (1+ε) := by gcongr; exact H _
      _ = C * D * (level j * t) ^ (1+ε) := by rw [Real.mul_rpow hl.le h₀.le]; ring
      _ ≤ _ := by gcongr
  rw [dil_split h₀ j]
  simp only [post,mul_assoc (_:Motion)] at hs ⊢
  exact ⟨hs.1.trans H₁,fun a ha => (hs.2 a ha).trans (mul_le_mul_of_nonneg_right H₁ dist_nonneg)⟩

end MovingPlane.Hecke.Stage
end

/-! ### StageSlow -/

/-! The normalized constant coefficient grows slower than every inverse power at zero. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
variable [NeZero N] {χ : DirichletCharacter ℂ N} {F : Motion → ℂ}
variable {p : ℕ} [Fact p.Prime] {a : ℕ → ℂ}

lemma size_up (x : ℝ) : size (up x) = 3+|x| := by
  simp only [size,up,abs_one,abs_zero]
  ring

lemma section_at_dil (γ : SL(2,ℤ)) (F : Motion → ℂ) (g : Motion) {t : ℝ}
    (ht : 0 < t) (x : ℝ) :
    sectionFn F γ (dil t * g) x = F (deck γ * dil t * (up (x*t^2) * g)) := by
  rw [sectionFn,←mul_assoc (up x),dil_eq ht,stretch_up]
  simp only [mul_assoc]

lemma shifted_size {t B x : ℝ} (ht : 0 < t) (hb : t ≤ B) (hx : x ∈ Set.Ioc 0 (N:ℝ))
    (g : Motion) : size (up (x*t^2) * g) ≤ (3+N*B^2)*size g := by
  have h₀ := hx.1
  have hh := hx.2
  refine (size_submul ..).trans (mul_le_mul_of_nonneg_right ?_ (size_nonneg _))
  rw [size_up,abs_of_pos (by positivity : 0 < x*t^2)]
  gcongr

def Slow (M : ℝ → ℝ) := ∀ B ε : ℝ, 2 ≤ B → 0 < ε → ∃ C : ℝ, 0 < C ∧
  ∀ t : ℝ, 0 < t → t ≤ B → M t ≤ C / t ^ ε

theorem height_slow (hm : Automorphic χ F) (ht : Tame F) (g : Motion) :
    Slow (height N F g) := by
  intro B ε hb he
  have hg := size_nonneg g
  obtain ⟨C,hc,H⟩ := ht.at_dil hm
    (show 0 ≤ (3+(N:ℝ)*B^2)*size g by positivity) hb he
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  refine ⟨C * N,by positivity,fun t h₀ h₁ => ?_⟩
  obtain ⟨γ,hγ⟩ := height_hit N F g t
  rw [hγ,profile,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h₀,constant]
  have hi : ∀ x ∈ Set.uIoc (0:ℝ) N, ‖sectionFn F γ (dil t * g) x‖ ≤ C / t ^ (1+ε) := by
    rw [Set.uIoc_of_le hn.le]
    intro x hx
    rw [section_at_dil _ _ _ h₀]
    exact (H γ t h₀ h₁ _ (shifted_size h₀ h₁ hx g)).1
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const hi)
    h₀.le).trans_eq ?_
  rw [sub_zero,abs_of_pos hn,Real.rpow_add h₀,Real.rpow_one]
  field_simp

end MovingPlane.Hecke.Stage
end

/-! ### StageDrive -/

/-! A two-term recurrence and slow growth force expansion in the opposite direction. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology


variable {M : ℝ → ℝ} {z b r t : ℝ}

lemma small_power (hb : 1 < b) (hr : 1 < r) : ∃ ε : ℝ, 0 < ε ∧ b^ε < r := by
  have hp := zero_lt_one.trans hb
  have hc : Continuous (fun x : ℝ => b^x) := by fun_prop
  have h : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), b^x < r :=
    (hc.continuousAt.continuousWithinAt.eventually
      (gt_mem_nhds (by simpa only [Real.rpow_zero] using hr : b^(0:ℝ) < r)))
  exact ((show ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and h).exists

lemma push_diff (hn : ∀ x, 0 ≤ M x) (hb : 1 < b) (hr : 1 < r)
    (hs : ∀ x, 0 < x → (r+1) * M x ≤ M (x/b) + M (x*b))
    (ht : 0 < t) (n : ℕ) :
    r^n * (r*M t - M (t*b)) ≤ r * M (t/b^n) - M (t/b^n*b) := by
  have h₀ := zero_lt_one.trans hb
  have h₁ := zero_lt_one.trans hr
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := hs (t/b^n) (by positivity)
    rw [pow_succ',mul_assoc (r:ℝ),pow_succ,←div_div,div_mul_cancel₀ _ h₀.ne']
    refine (mul_le_mul_of_nonneg_left ih h₁.le).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left hi h₁.le,
      mul_le_mul_of_nonneg_right hr.le (hn (t/b^n))]

theorem push (hn : ∀ x, 0 ≤ M x) (hw : Slow M) (hb : 1 < b) (hr : 1 < r)
    (hs : ∀ x, 0 < x → (r+1) * M x ≤ M (x/b) + M (x*b))
    (ht : 0 < t) : r*M t ≤ M (t*b) := by
  have h₀ := zero_lt_one.trans hb
  have h₁ := zero_lt_one.trans hr
  obtain ⟨ε,he,hl⟩ := small_power hb hr
  obtain ⟨C,hc,H⟩ := hw (max t 2) ε (le_max_right ..) he
  have hlm : Tendsto (fun n : ℕ => r * C / t ^ ε * (b^ε/r)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=b^ε/r)
      (by positivity) ((div_lt_one h₁).mpr hl)).const_mul (r*C/t^ε)
  apply sub_nonpos.mp
  apply ge_of_tendsto' hlm
  intro n
  have hi := push_diff hn hb hr hs ht n
  have hh := H (t/b^n) (by positivity)
    ((div_le_self ht.le (one_le_pow₀ hb.le)).trans (le_max_left ..))
  apply (le_of_mul_le_mul_left _ (pow_pos h₁ n))
  refine hi.trans ((sub_le_self _ (hn _)).trans ((mul_le_mul_of_nonneg_left hh h₁.le).trans_eq ?_))
  rw [Real.div_rpow ht.le (by positivity),←Real.rpow_natCast_mul h₀.le,mul_comm (n:ℝ),
    Real.rpow_mul_natCast h₀.le,div_pow]
  field_simp

theorem push_iter (hn : ∀ x, 0 ≤ M x) (hw : Slow M) (hb : 1 < b) (hr : 1 < r)
    (hs : ∀ x, 0 < x → (r+1) * M x ≤ M (x/b) + M (x*b))
    (ht : 0 < t) (n : ℕ) : r^n * M t ≤ M (t*b^n) := by
  have h₀ := zero_lt_one.trans hb
  have h₁ := zero_lt_one.trans hr
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,pow_succ,←mul_assoc t]
    exact (mul_le_mul_of_nonneg_left ih h₁.le).trans (push hn hw hb hr hs (by positivity))

end MovingPlane.Hecke.Stage
end

/-! ### StageJump -/

/-! Transfer of expansion at one prime to a lower bound throughout a residue class. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
variable [NeZero N] {χ : DirichletCharacter ℂ N} {F : Motion → ℂ}
variable {p : ℕ} [Fact p.Prime] {a : ℕ → ℂ}

variable {M : ℝ → ℝ} {b r t : ℝ}

lemma jump_measure (hn : ∀ x, 0 ≤ M x) (hw : Slow M) (hb : 1 < b) (hr : 1 < r)
    (hs : ∀ x, 0 < x → (r+1) * M x ≤ M (x/b) + M (x*b))
    (ht : 0 < t) (ht' : 0 < M t) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ y z : ℝ, 1 ≤ y → 0 ≤ z →
      (∀ x, 0 < x → M (x*y) ≤ z * M x + M (x/y)) →
        (y^ε)^2 ≤ K * (z+y^ε) := by
  have h₀ := zero_lt_one.trans hb
  have h₁ := zero_lt_one.trans hr
  obtain ⟨δ,hd,hδ⟩ := small_power hb hr
  let ε := δ/2
  have he : 0 < ε := by unfold ε; positivity
  have heq : ε*2 = δ := by unfold ε; ring
  obtain ⟨C,hc,H⟩ := hw (max (t*b) 2) ε (le_max_right ..) he
  refine ⟨ε,C/t^ε/M t,he,by positivity,fun y z hy hz hz' => ?_⟩
  have hyp := zero_lt_one.trans_le hy
  obtain ⟨n,hj,hk⟩ := exists_nat_pow_near hy hb
  let s := t*b^(n+1)/y
  have hh : t ≤ s := (le_div_iff₀ hyp).mpr (by gcongr)
  have hhi : s ≤ max (t*b) 2 := by
    apply le_trans _ (le_max_left ..)
    apply (div_le_iff₀ hyp).mpr
    rw [pow_succ',←mul_assoc]; gcongr
  have hsp := ht.trans_le hh
  have H₁ : M s ≤ C/t^ε := (H s hsp hhi).trans
    (div_le_div_of_nonneg_left hc.le (by positivity) (Real.rpow_le_rpow ht.le hh he.le))
  have H₂ : M (s/y) ≤ C/t^ε * y^ε := by
    have Hs := H (s/y) (by positivity) ((div_le_self hsp.le hy).trans hhi)
    rw [Real.div_rpow hsp.le hyp.le,div_div_eq_mul_div,mul_div_right_comm] at Hs
    exact Hs.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hc.le (by positivity) (Real.rpow_le_rpow ht.le hh he.le))
      (by positivity))
  have H₃ : (y^ε)^2 ≤ r^(n+1) := by
    rw [←Real.rpow_mul_natCast hyp.le ε 2,Nat.cast_ofNat,heq]
    refine (Real.rpow_le_rpow hyp.le hk.le hd.le).trans ?_
    rw [←Real.rpow_natCast_mul h₀.le,mul_comm (↑(n+1:ℕ):ℝ),Real.rpow_mul_natCast h₀.le]
    gcongr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ ht').mpr
  calc
    _ ≤ r^(n+1) * M t := mul_le_mul_of_nonneg_right H₃ ht'.le
    _ ≤ M (t*b^(n+1)) := push_iter hn hw hb hr hs ht _
    _ = M (s*y) := by rw [show s*y = _ from div_mul_cancel₀ _ hyp.ne']
    _ ≤ z * M s + M (s/y) := hz' s hsp
    _ ≤ z * (C/t^ε) + C/t^ε * y^ε := add_le_add (mul_le_mul_of_nonneg_left H₁ hz) H₂
    _ = _ := by ring

lemma prime_good (p : ℕ) [Fact p.Prime] (hp : (p:ZMod N) = 1) : ¬p ∣ N :=
  (Fact.out : p.Prime).coprime_iff_not_dvd.mp ((ZMod.isUnit_iff_coprime p N).mp
    (hp.symm ▸ isUnit_one : IsUnit (p:ZMod N)))

theorem jump_primes (hm : Automorphic χ F) (ht : Tame F) (he : AtAll χ F a)
    (hp : ¬p ∣ N) (hk : 2 < ‖a p‖) (g : Motion) (ht₀ : 0 < t) (hs : 0 < height N F g t) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ q : ℕ, q.Prime → (q:ZMod N) = 1 →
      ((q:ℝ)^(ε/2))^2 ≤ 2*K^2 * (‖a q‖^2 / (q:ℝ)^ε + 1) := by
  obtain ⟨ε,K,hε,hK,H⟩ := jump_measure (height_nn N F g) (height_slow hm ht g)
    (rad_gt p) (show 1 < ‖a p‖-1 by linarith)
    (fun x h => by rw [sub_add_cancel]; exact height_step hm ht he hp g h) ht₀ hs
  refine ⟨ε,K,hε,hK,fun q hq h => ?_⟩
  letI : Fact q.Prime := ⟨hq⟩
  have hv := H (rad q) ‖a q‖ (rad_gt q).le (norm_nonneg _)
    (fun x hx => height_return hm ht he (prime_good _ h) h g hx)
  have hq' := rad_pos q
  have eq : (q:ℝ)^(ε/2) = (rad q)^ε := by
    rw [rad,Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity)]
    ring_nf
  have eq' : (q:ℝ)^ε = ((rad q)^ε)^2 := by
    rw [←eq,←Real.rpow_mul_natCast (by positivity) (ε/2) 2,Nat.cast_ofNat]
    ring_nf
  rw [eq,eq']
  have hx : 0 < (rad q)^ε := by positivity
  have h₂ := pow_le_pow_left₀ (sq_nonneg _) hv 2
  have HH : ((rad q)^ε)^2 * ((rad q)^ε)^2 ≤ 2*K^2 * (‖a q‖^2 + ((rad q)^ε)^2) := by
    nlinarith only [h₂,mul_nonneg (sq_nonneg K) (sq_nonneg (‖a q‖-(rad q)^ε))]
  field_simp
  nlinarith only [HH]

end MovingPlane.Hecke.Stage
end
