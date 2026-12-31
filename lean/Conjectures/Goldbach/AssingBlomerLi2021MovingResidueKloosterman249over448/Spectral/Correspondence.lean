import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Spectral.Forms
-- SPDX-License-Identifier: Apache-2.0

/-! ### StageFactor -/

/-! Unique left coset representatives at a prime, obtained from the first column modulo the prime. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
abbrev IMat := Matrix (Fin 2) (Fin 2) ℤ

/-- The integral double coset at a prime. These representatives agree
definitionally with the ones used in the rational adelic lift. -/
def coset {p : ℕ} (x : Option (ZMod p)) : IMat :=
  x.elim !![p, 0; 0, 1] fun b => !![1, b.val; 0, p]

@[simp] theorem det_coset {p : ℕ} (x : Option (ZMod p)) : (coset x).det = p := by
  cases x <;> simp [coset]

variable {p : ℕ} [Fact p.Prime]

lemma first_empty (M : IMat) (h : M.det = p)
    (ha : (M 0 0 : ZMod p) = 0) (hc : (M 1 0 : ZMod p) = 0) :
    ∃ γ : SL(2,ℤ), M = γ.val * coset (none : Option (ZMod p)) := by
  obtain ⟨a,e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ha
  obtain ⟨c,d⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hc
  let γ : SL(2,ℤ) := ⟨!![a,M 0 1;c,M 1 1],by
    rw [Matrix.det_fin_two_of]
    rw [Matrix.det_fin_two,e,d] at h
    apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    linear_combination h⟩
  refine ⟨γ,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coset,γ,Matrix.mul_apply,Fin.sum_univ_two,e,d,mul_comm]

lemma linear_root {a b c d : ZMod p} (h : a*d-b*c=0) (h' : ¬(a=0 ∧ c=0)) :
    ∃ x, b=a*x ∧ d=c*x := by
  by_cases ha : a = 0
  · have hc : c ≠ 0 := fun e => h' ⟨ha,e⟩
    have hb : b=0 := by simpa [ha,hc] using h
    exact ⟨d/c,by simp [ha,hb],by field_simp⟩
  exact ⟨b/a, by field_simp,by field_simp; linear_combination h⟩

lemma factor_prime (M : IMat) (h : M.det = p) :
    ∃ (x : Option (ZMod p)) (γ : SL(2,ℤ)), M = γ.val * coset x := by
  by_cases hc : (M 0 0 : ZMod p) = 0 ∧ (M 1 0 : ZMod p) = 0
  · exact ⟨none,first_empty M h hc.1 hc.2⟩
  rw [Matrix.det_fin_two] at h
  have hm := congrArg (fun z : ℤ => (z:ZMod p)) h
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self] at hm
  obtain ⟨x,b,d⟩ := linear_root hm hc
  have dv {a b : ℤ} (he : (b:ZMod p) = a*x) : (p:ℤ) ∣ b-a*x.val := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [he]
  obtain ⟨b',e⟩ := dv b
  obtain ⟨d',f⟩ := dv d
  have he : M 0 1 = M 0 0 * x.val + p*b' := by linarith
  have hf : M 1 1 = M 1 0 * x.val + p*d' := by linarith
  let γ : SL(2,ℤ) := ⟨!![M 0 0,b';M 1 0,d'],by
    rw [Matrix.det_fin_two_of]
    rw [he,hf] at h
    apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    linear_combination h⟩
  refine ⟨some x,γ,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coset,γ,Matrix.mul_apply,Fin.sum_univ_two,he,hf,mul_comm]

lemma portion_unique {x y : Option (ZMod p)} {M : IMat} (e : coset x = M * coset y) :
    x = y := by
  have a := congrArg (fun B : IMat => B 0 0) e
  have b := congrArg (fun B : IMat => B 0 1) e
  have c := congrArg (fun B : IMat => B 1 0) e
  have d := congrArg (fun B : IMat => B 1 1) e
  cases x <;> cases y <;> simp [coset,Matrix.mul_apply,Fin.sum_univ_two] at a b c d ⊢
  · rw [←c] at d
    have := congrArg (fun z : ℤ => (z : ZMod p)) d
    simp at this
  · have := congrArg (fun z : ℤ => (z : ZMod p)) a
    simp at this
  · rw [←a] at b
    have := congrArg (fun z : ℤ => (z : ZMod p)) b
    simpa using this

lemma cancel_branch {M Q : IMat} {x : Option (ZMod p)}
    (e : M * coset x = Q * coset x) : M = Q := by
  have h := congrArg (· * (coset x).adjugate) e
  simp only [mul_assoc,Matrix.mul_adjugate,det_coset,mul_smul_comm,mul_one] at h
  ext i j
  have he := congrArg (fun B : IMat => B i j) h
  exact mul_left_cancel₀ (show (p:ℤ) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero) he

lemma unique_pair {γ δ : SL(2,ℤ)} {x y : Option (ZMod p)}
    (e : γ.val * coset x = δ.val * coset y) : x = y ∧ γ = δ := by
  have h := congrArg (γ⁻¹.val * ·) e
  simp only [←mul_assoc,←Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one,one_mul] at h
  obtain rfl := portion_unique h
  exact ⟨rfl,Subtype.ext (cancel_branch e)⟩

end MovingPlane.Hecke.Stage
end

/-! ### StageDual -/

/-! Adjugation permutes the level-preserving matrices at an unramified prime. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
variable {p : ℕ} [Fact p.Prime]

abbrev Part (N p : ℕ) := Option (ZMod p) × Gamma0 N

def sheet (u : Part N p) := u.2.val.val * coset u.1

lemma sheet_det (u : Part N p) : (sheet u).det = p := by
  rw [sheet,Matrix.det_mul,det_coset,u.2.val.property,one_mul]

lemma sheet_inj : Function.Injective (sheet (N:=N) (p:=p)) := by
  rintro ⟨x,γ⟩ ⟨y,δ⟩ e
  have h := unique_pair (x:=x) (y:=y) (γ:=γ.val) (δ:=δ.val) e
  exact Prod.ext h.1 (Subtype.ext h.2)

lemma lower_col (γ : SL(2,ℤ)) (x : Option (ZMod p)) :
    (γ.val * coset x) 1 0 = γ 1 0 * coset x 0 0 := by
  cases x <;> simp [Matrix.mul_apply,Fin.sum_univ_two,coset]

lemma sheet_low (u : Part N p) : ((sheet u) 1 0 : ZMod N) = 0 := by
  rw [sheet,lower_col,Int.cast_mul,Gamma0_mem.mp u.2.property,zero_mul]

lemma plate_unit (hp : ¬p ∣ N) (x : Option (ZMod p)) :
    IsUnit ((coset x) 0 0 : ZMod N) := by
  have h : IsUnit (p:ZMod N) := (ZMod.isUnit_iff_coprime p N).mpr
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp)
  cases x <;> simp [coset,h]

lemma sheet_surj (hp : ¬p ∣ N) (M : IMat) (he : M.det = p)
    (hc : (M 1 0 : ZMod N) = 0) : ∃ u : Part N p, sheet u = M := by
  obtain ⟨x,γ,rfl⟩ := factor_prime M he
  rw [lower_col,Int.cast_mul] at hc
  have hγ : γ ∈ Gamma0 N := Gamma0_mem.mpr ((plate_unit hp x).mul_left_inj.mp
    (hc.trans (zero_mul _).symm))
  exact ⟨(x,⟨γ,hγ⟩),rfl⟩

lemma sheet_dual (hp : ¬p ∣ N) (u : Part N p) :
    ∃ v : Part N p, sheet v = (sheet u).adjugate := by
  apply sheet_surj hp
  · simpa [Matrix.det_fin_two,Matrix.adjugate_fin_two,mul_comm] using
      (show sheet u 1 1 * sheet u 0 0 - sheet u 0 1 * sheet u 1 0 = (p : ℤ) by
        rw [mul_comm (sheet u 1 1),←Matrix.det_fin_two,sheet_det])
  simp [Matrix.adjugate_fin_two,sheet_low]

def dual (hp : ¬p ∣ N) : Equiv.Perm (Part N p) :=
  let d (u : Part N p) := (sheet_dual hp u).choose
  have h (u : Part N p) : sheet (d u) = (sheet u).adjugate := (sheet_dual hp u).choose_spec
  have i : Function.Involutive d := fun u => sheet_inj (by
    rw [h,h]; ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.adjugate_fin_two])
  ⟨d,d,i,i⟩

lemma dual_eq (hp : ¬p ∣ N) (u : Part N p) :
    sheet (dual hp u) = (sheet u).adjugate := (sheet_dual hp u).choose_spec

def badge (χ : DirichletCharacter ℂ N) (x : Option (ZMod p)) : ℂ := χ ((coset x) 0 0)

lemma badge_val (χ : DirichletCharacter ℂ N) (x : Option (ZMod p)) :
    badge χ x = x.elim (χ p) 1 := by cases x <;> simp [badge,coset]

lemma sheet_weight (χ : DirichletCharacter ℂ N) (u : Part N p) :
    χ ((sheet u) 0 0) = badge χ u.1 * ink χ u.2 := by
  unfold ink
  rw [hue_swap,badge,sheet,Matrix.mul_apply,Fin.sum_univ_two]
  have h : coset u.1 1 0 = 0 := by cases u.1 <;> simp [coset]
  rw [h,mul_zero,add_zero,Int.cast_mul,map_mul,mul_comm]

lemma sheet_product (χ : DirichletCharacter ℂ N) (hp : ¬p ∣ N) (u : Part N p) :
    χ ((sheet u) 0 0) * χ ((sheet (dual hp u)) 0 0) = χ p := by
  rw [← map_mul,dual_eq,Matrix.adjugate_fin_two]
  have h := sheet_det u
  rw [Matrix.det_fin_two] at h
  have h' := congrArg (fun z : ℤ => (z:ZMod N)) h
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,sheet_low,mul_zero,sub_zero] at h'
  exact congrArg χ h'

lemma sheet_norm (χ : DirichletCharacter ℂ N) (hp : ¬p ∣ N) (u : Part N p) :
    ‖χ ((sheet u) 0 0)‖ = 1 := by
  rw [sheet_weight,norm_mul,ink,Complex.norm_conj,hue_norm,mul_one]
  exact χ.unit_norm_eq_one (plate_unit hp u.1).unit

end MovingPlane.Hecke.Stage
end

/-! ### StageScale -/

/-! The determinant normalization and the unit scalar removing the central character. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
variable {p : ℕ} [Fact p.Prime]

def rad (p : ℕ) := Real.sqrt (p : ℝ)

lemma rad_pos (p : ℕ) [Fact p.Prime] : 0 < rad p := by
  have := (Fact.out : p.Prime).pos
  unfold rad
  positivity

lemma rad_sq (p : ℕ) : rad p ^ 2 = p := Real.sq_sqrt (by positivity)

lemma rad_gt (p : ℕ) [Fact p.Prime] : 1 < rad p := by
  have h : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  nlinarith [rad_pos p,rad_sq p]

def arm (x : Option (ZMod p)) : Motion :=
  ⟨(coset x 0 0:ℝ)/rad p,(coset x 0 1:ℝ)/rad p,(coset x 1 0:ℝ)/rad p,
    (coset x 1 1:ℝ)/rad p,by
      rw [div_mul_div_comm,div_mul_div_comm,←sub_div,div_eq_iff (mul_pos (rad_pos p) (rad_pos p)).ne',
        one_mul,←sq,rad_sq]
      exact_mod_cast (Matrix.det_fin_two _).symm.trans (det_coset x)⟩

lemma arm_a (γ : SL(2,ℤ)) (x : Option (ZMod p)) :
    (deck γ * arm x).a = ((γ.val * coset x) 0 0:ℝ) / rad p := by
  simp [deck,unpack,arm,mul_a,Matrix.mul_apply,Fin.sum_univ_two,add_div,mul_div_assoc]

lemma arm_b (γ : SL(2,ℤ)) (x : Option (ZMod p)) :
    (deck γ * arm x).b = ((γ.val * coset x) 0 1:ℝ) / rad p := by
  simp [deck,unpack,arm,mul_b,Matrix.mul_apply,Fin.sum_univ_two,add_div,mul_div_assoc]

lemma arm_c (γ : SL(2,ℤ)) (x : Option (ZMod p)) :
    (deck γ * arm x).c = ((γ.val * coset x) 1 0:ℝ) / rad p := by
  simp [deck,unpack,arm,mul_c,Matrix.mul_apply,Fin.sum_univ_two,add_div,mul_div_assoc]

lemma arm_d (γ : SL(2,ℤ)) (x : Option (ZMod p)) :
    (deck γ * arm x).d = ((γ.val * coset x) 1 1:ℝ) / rad p := by
  simp [deck,unpack,arm,mul_d,Matrix.mul_apply,Fin.sum_univ_two,add_div,mul_div_assoc]

def route (u : Part N p) := turn u.2 * arm u.1

lemma route_dual (hp : ¬p ∣ N) (u : Part N p) :
    route (dual hp u) = (route u)⁻¹ := by
  have rule (v : Part N p) : (route v).a = (sheet v 0 0:ℝ) / rad p ∧
      (route v).b = (sheet v 0 1:ℝ) / rad p ∧
      (route v).c = (sheet v 1 0:ℝ) / rad p ∧
      (route v).d = (sheet v 1 1:ℝ) / rad p :=
    ⟨arm_a ..,arm_b ..,arm_c ..,arm_d ..⟩
  obtain ⟨ha,hb,hc,hd⟩ := rule (dual hp u)
  obtain ⟨a,b,c,d⟩ := rule u
  apply Motion.ext <;> simp [inv_a,inv_b,inv_c,inv_d,ha,hb,hc,hd,a,b,c,d,dual_eq,Matrix.adjugate_fin_two,neg_div]

def phaseRoot (χ : DirichletCharacter ℂ N) (p : ℕ) : ℂ :=
  (IsAlgClosed.exists_pow_nat_eq (conj (χ p)) zero_lt_two).choose

lemma phase_sq (χ : DirichletCharacter ℂ N) (p : ℕ) :
    phaseRoot χ p ^ 2 = conj (χ p) :=
  (IsAlgClosed.exists_pow_nat_eq (conj (χ p)) zero_lt_two).choose_spec

lemma good_norm (χ : DirichletCharacter ℂ N) (hp : ¬p ∣ N) : ‖χ p‖ = 1 :=
  χ.unit_norm_eq_one ((ZMod.isUnit_iff_coprime p N).mpr
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp)).unit

lemma phase_norm (χ : DirichletCharacter ℂ N) (hp : ¬p ∣ N) :
    ‖phaseRoot χ p‖ = 1 := by
  have h := congrArg norm (phase_sq χ p)
  rw [norm_pow,Complex.norm_conj,good_norm _ hp] at h
  nlinarith [norm_nonneg (phaseRoot χ p)]

lemma phase_val (χ : DirichletCharacter ℂ N) (hp : ¬p ∣ N) :
    phaseRoot χ p * χ p = conj (phaseRoot χ p) := by
  have h := congrArg (starRingEnd ℂ) (phase_sq χ p)
  rw [map_pow,starRingEnd_self_apply] at h
  rw [←h,sq,←mul_assoc,←Complex.inv_eq_conj (phase_norm χ hp),mul_inv_cancel₀,one_mul]
  exact norm_ne_zero_iff.mp (by rw [phase_norm χ hp]; norm_num)

def tint (χ : DirichletCharacter ℂ N) (u : Part N p) :=
  phaseRoot χ p * χ (sheet u 0 0)

lemma tint_dual (χ : DirichletCharacter ℂ N) (hp : ¬p ∣ N) (u : Part N p) :
    conj (tint χ (dual hp u)) = tint χ u := by
  unfold tint
  rw [map_mul,←phase_val χ hp,←sheet_product χ hp u,mul_assoc,mul_assoc,
    ←Complex.inv_eq_conj (sheet_norm χ hp _),mul_inv_cancel₀,mul_one]
  exact norm_ne_zero_iff.mp (by rw [sheet_norm χ hp]; norm_num)

end MovingPlane.Hecke.Stage
end
