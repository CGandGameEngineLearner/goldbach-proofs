import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Spectral.Fourier
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Modular
-- SPDX-License-Identifier: Apache-2.0

/-! ### StageDomain -/

/-! Reduction of a real matrix using the modular group's fundamental domain. -/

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

open UpperHalfPlane

def toG (g : Motion) : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.toGL
  (⟨!![g.a,g.b;g.c,g.d],by simpa [Matrix.det_fin_two_of] using g.det⟩ : SL(2,ℝ))

lemma toG_val (g : Motion) : (toG g).val = !![g.a,g.b;g.c,g.d] := rfl

lemma toG_det (g : Motion) : (toG g).det.val = 1 := by
  change (toG g).val.det = 1
  rw [toG_val,Matrix.det_fin_two_of]; exact g.det

lemma toG_deck (γ : SL(2,ℤ)) (g : Motion) :
    toG (deck γ * g) = (γ : GL (Fin 2) ℝ) * toG g := by
  apply Units.ext
  rw [Units.val_mul,toG_val,toG_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [deck,unpack,mul_a,mul_b,mul_c,mul_d,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.toGL]

def bottom (g : Motion) := g.c^2+g.d^2
def cross (g : Motion) := g.a*g.c+g.b*g.d

lemma bottom_pos (g : Motion) : 0 < bottom g := by
  unfold bottom
  by_cases h : g.c = 0
  · have hd : g.d ≠ 0 := by intro he; simpa [h,he] using g.det
    positivity
  positivity

lemma im_point (g : Motion) : (toG g • I).im = 1 / bottom g := by
  rw [UpperHalfPlane.im_smul_eq_div_normSq,toG_det,abs_one,one_mul]
  simp [denom,toG_val,Complex.normSq_apply,bottom,sq]
  <;> ring

lemma re_point (g : Motion) : (toG g • I).re = cross g / bottom g := by
  rw [UpperHalfPlane.re_smul,Complex.div_re]
  simp [num,denom,toG_val,Complex.normSq_apply,bottom,cross,sq]
  <;> ring

lemma reduce_point (g : Motion) : ∃ γ : SL(2,ℤ),
    bottom (deck γ * g) ≤ 2 ∧ |cross (deck γ * g)| ≤ 1 := by
  obtain ⟨γ,hγ⟩ := ModularGroup.exists_smul_mem_fd (toG g • I)
  rw [ModularGroup.sl_moeb,←mul_smul,←toG_deck] at hγ
  let u := deck γ * g
  have h₁ := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hγ
  have h₂ := hγ.2
  have hi := (toG u • I).im_pos
  have h : (1:ℝ)/2 ≤ (toG u • I).im := by
    change 3 ≤ 4 * (toG u • I).im^2 at h₁
    nlinarith
  rw [im_point] at h
  have hh := (le_div_iff₀ (bottom_pos u)).mp h
  change |(toG u • I).re| ≤ (1:ℝ)/2 at h₂
  rw [re_point,abs_div,abs_of_pos (bottom_pos u),div_le_iff₀ (bottom_pos u)] at h₂
  exact ⟨γ,by change bottom u ≤ 2; linarith,by change |cross u| ≤ 1; linarith⟩

end MovingPlane.Hecke.Stage
end

/-! ### StageFactorize -/

/-! A bounded right factor after reduction and a pointwise majorant in terms of the bottom row. -/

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

lemma square_frame (g : Motion) :
    (g.a^2+g.b^2)*bottom g = 1 + cross g ^ 2 := by
  unfold bottom cross
  linear_combination (g.a*g.d-g.b*g.c+1)*g.det

lemma compact_reduction_size {t : ℝ} {g : Motion} (ht : 0 < t) (he : t^2 = bottom g)
    (hx : |cross g| ≤ 1) : size ((dil t)⁻¹ * g) ≤ 7 := by
  have h : (t*g.a)^2 + (t*g.b)^2 ≤ 2 := by
    rw [mul_pow,mul_pow,←mul_add,he,mul_comm,square_frame]
    nlinarith [sq_abs (cross g),abs_nonneg (cross g)]
  have ha : |t*g.a| ≤ 2 := by
    nlinarith [sq_abs (t*g.a),sq_nonneg (t*g.b)]
  have hb : |t*g.b| ≤ 2 := by
    nlinarith [sq_abs (t*g.b),sq_nonneg (t*g.a)]
  unfold bottom at he
  have hc : |1/t * g.c| ≤ 1 := by
    rw [one_div,inv_mul_eq_div,abs_div,abs_of_pos ht,div_le_iff₀ ht,one_mul]
    nlinarith [sq_abs g.c,sq_nonneg g.d]
  have hd : |1/t * g.d| ≤ 1 := by
    rw [one_div,inv_mul_eq_div,abs_div,abs_of_pos ht,div_le_iff₀ ht,one_mul]
    nlinarith [sq_abs g.d,sq_nonneg g.c]
  simp only [size,dil_eq ht,stretch,mul_a,mul_b,mul_c,mul_d,inv_a,inv_b,inv_c,inv_d,
    neg_zero,zero_mul,zero_add,add_zero]
  linarith

theorem reduced (g : Motion) :
    ∃ (γ : SL(2,ℤ)) (t : ℝ) (k : Motion), 0 < t ∧ t ≤ 2 ∧ size k ≤ 7 ∧
      t^2 = bottom (deck γ * g) ∧ bottom (deck γ * g) ≤ 2 ∧ g = deck γ⁻¹ * dil t * k := by
  obtain ⟨γ,hb,hx⟩ := reduce_point g
  let v := deck γ * g
  let t := Real.sqrt (bottom v)
  have h := bottom_pos v
  have ht : 0 < t := Real.sqrt_pos.mpr h
  have he : t^2 = bottom v := Real.sq_sqrt h.le
  have hb' : bottom v ≤ 2 := hb
  refine ⟨γ,t,(dil t)⁻¹ * v,ht,by nlinarith,compact_reduction_size ht he hx,he,hb,?_⟩
  rw [map_inv,mul_assoc,mul_inv_cancel_left,show v = deck γ * g from rfl,inv_mul_cancel_left]

theorem basic_low (hm : Automorphic χ F) (ht : Tame F) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Motion, ∃ γ : SL(2,ℤ),
      bottom (deck γ * g) ≤ 2 ∧ ‖F g‖^2 ≤ C / bottom (deck γ * g) ^ (1+ε) := by
  obtain ⟨C,hc,H⟩ := ht.at_dil hm (by norm_num : (0:ℝ) ≤ 7) (le_refl 2) he
  refine ⟨C^2,by positivity,fun g => ?_⟩
  obtain ⟨γ,t,k,h₀,h₁,h₂,h₃,hb,h₄⟩ := reduced g
  have h := (H γ⁻¹ t h₀ h₁ k h₂).1
  rw [←h₄] at h
  refine ⟨γ,hb,(pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_⟩
  rw [div_pow,←h₃,←Real.rpow_mul_natCast h₀.le,←Real.rpow_natCast_mul h₀.le,mul_comm (1+ε)]

end MovingPlane.Hecke.Stage
end

/-! ### StageVariation -/

/-! Right variation bounds the oscillation at arbitrarily high cusps. -/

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

open scoped Real
variable {T ε C x : ℝ} {J n : ℕ}

lemma dist_lmul (g h k : Motion) : dist (k*g) (k*h) ≤ size k * dist g h := by
  have e (u v : Chart) : k.move u - k.move v = k.move (u-v) := by
    ext <;> simp [move] <;> ring
  rw [dist_eq,coords_mul,coords_mul,e,dist_eq]
  exact size_apply .. 

lemma dist_rmul (g h k : Motion) : dist (g*k) (h*k) ≤ 2*dist g h*size k := by
  have H := move_difference g h (coords k)
  rw [←coords_mul,←coords_mul,dist_eq_norm] at H
  rw [dist_eq]
  exact H.trans (mul_le_mul_of_nonneg_left (coords_bound _) (by positivity))

lemma dist_up (u : ℝ) : dist (up u) 1 = |u| := by
  simp [dist_eq,coords,up,Prod.norm_def,one_a,one_b,one_c,one_d]

lemma dist_conjugate {k : Motion} (hk : size k ≤ 7) (u : ℝ) :
    dist (k⁻¹ * (up u*k)) 1 ≤ 98*|u| := by
  have h := dist_lmul (up u*k) (1*k) k⁻¹
  rw [size_inv,one_mul,inv_mul_cancel] at h
  have h' := dist_rmul (up u) 1 k
  rw [one_mul,dist_up] at h'
  have hs := size_nonneg k
  calc
    _ ≤ size k * (2*|u| *size k) := h.trans (mul_le_mul_of_nonneg_left h' hs)
    _ ≤ 7 * (2*|u| *7) := by gcongr
    _ = _ := by ring

lemma Controlled.compare {u v g : Motion} {R : ℝ} (hc : 0 ≤ C)
    (h : Controlled g R C F) (hu : size u ≤ R) (hv : size v ≤ R) :
    ‖F (g*v) - F (g*u)‖ ≤ 2*C*dist (u⁻¹*v) 1 := by
  by_cases h₀ : dist (u⁻¹*v) 1 ≤ 1
  · have hd := (h u hu).2 _ h₀
    rw [mul_assoc,mul_inv_cancel_left] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
  have hb := add_le_add (h v hv).1 (h u hu).1
  rw [←two_mul] at hb
  exact ((norm_sub_le ..).trans hb).trans (le_mul_of_one_le_right (by positivity) (le_of_not_ge h₀))

theorem variation_uniform (hm : Automorphic χ F) (ht : Tame F) :
    ∃ K : ℝ, ∀ (γ : SL(2,ℤ)) (t : ℝ) (k : Motion), 0 < t → t ≤ 2 → size k ≤ 7 →
      ∀ x ∈ Set.Ioc (0:ℝ) N, ‖sectionFn F γ (dil t*k) x - F (deck γ*dil t*k)‖ ≤ K := by
  let R : ℝ := (3+N*2^2)*7
  have hR : 7 ≤ R := by unfold R; nlinarith [(Nat.cast_nonneg (α:=ℝ) N)]
  obtain ⟨C,hc,H⟩ := ht.at_dil hm (by linarith : 0 ≤ R) (le_refl 2) one_pos
  refine ⟨2*C*98*N,fun γ t k h₀ h₁ hk x hx => ?_⟩
  have hs := H γ t h₀ h₁
  norm_num only [show (1:ℝ)+1 = 2 by norm_num,Real.rpow_two] at hs
  have hu : size (up (x*t^2)*k) ≤ R :=
    (shifted_size h₀ h₁ hx _).trans (mul_le_mul_of_nonneg_left hk (by positivity))
  have hd := hs.compare (by positivity) (hk.trans hR) hu
  rw [section_at_dil _ _ _ h₀]
  have hxp := hx.1
  have hxn := hx.2
  apply hd.trans
  calc
    _ ≤ 2*(C/t^2)*(98*|x*t^2|) := mul_le_mul_of_nonneg_left (dist_conjugate hk _) (by positivity)
    _ = 2*C*98*x := by rw [abs_of_pos (by positivity : 0 < x*t^2)]; field_simp
    _ ≤ _ := by gcongr

end MovingPlane.Hecke.Stage
end

/-! ### StageRows -/

/-! Only linearly many offsets occur at each positive absolute row coordinate. -/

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

open scoped Real
variable {T ε C x : ℝ} {J n : ℕ}

def rowCost (T x a b : ℝ) := (a/T)^2 + ((a*x + b)*T)^2

lemma bottom_row (γ : SL(2,ℤ)) (x : ℝ) (hT : 0 < T) :
    bottom (deck γ * (up x * dil T)) = rowCost T x (γ 1 0) (γ 1 1) := by
  simp only [bottom,deck,MonoidHom.coe_mk,OneHom.coe_mk,unpack,up,dil_eq hT,
    stretch,mul_c,mul_d,mul_a,mul_b,rowCost]
  ring

def offsets (n : ℕ) := Icc (-(3*(n:ℤ))) (3*(n:ℤ))

lemma offset_count (hn : 1 ≤ n) : (offsets n).card ≤ 7*n := by
  rw [offsets,Int.card_Icc]
  omega

lemma row_window (hx : x ∈ Set.Icc (0:ℝ) 1) (ht : 1 ≤ T) (hJ : 2*T < J)
    (u v : ℤ) (hu : 0 < u) (h : rowCost T x u v ≤ 2) :
    (u.toNat ∈ Icc 1 J) ∧ (v ∈ offsets u.toNat) := by
  have hp := zero_lt_one.trans_le ht
  have hu' : 1 ≤ (u:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ u by omega)
  have hs : ((u:ℝ)/T)^2 + (((u:ℝ)*x + v)*T)^2 ≤ 2 := h
  have h₁ : (u:ℝ) / T ≤ 2 := by nlinarith [sq_nonneg (((u:ℝ)*x+v)*T)]
  have h₂ : |((u:ℝ)*x+v)*T| ≤ 2 := by
    nlinarith [sq_nonneg ((u:ℝ)/T),sq_abs (((u:ℝ)*x+v)*T)]
  rw [div_le_iff₀ hp] at h₁
  rw [abs_mul,abs_of_pos hp] at h₂
  have h₃ : |(u:ℝ)*x+v| ≤ 2 := (le_mul_of_one_le_right (abs_nonneg _) ht).trans h₂
  have hh := abs_le.mp h₃
  have h₄ : -(3*(u:ℝ)) ≤ v ∧ (v:ℝ) ≤ 3*(u:ℝ) := by
    constructor <;> nlinarith [hx.1,hx.2,hh.1,hh.2]
  have h₅ : -(3*u) ≤ v ∧ v ≤ 3*u := by exact_mod_cast h₄
  have h₆ : u < (J:ℤ) := by exact_mod_cast h₁.trans_lt hJ
  rw [offsets,mem_Icc,mem_Icc]
  omega

theorem row_exists (γ : SL(2,ℤ)) (hx : x ∈ Set.Icc (0:ℝ) 1) (ht : 1 ≤ T)
    (hJ : 2*T < J) (h : bottom (deck γ * (up x * dil T)) ≤ 2) :
    1 ≤ bottom (deck γ * (up x * dil T)) ∨ ∃ n ∈ Icc 1 J, ∃ v ∈ offsets n,
      bottom (deck γ * (up x * dil T)) = rowCost T x n v := by
  have hT := zero_lt_one.trans_le ht
  rw [bottom_row _ _ hT] at h ⊢
  rcases lt_trichotomy (γ 1 0) 0 with hu|hu|hu
  · right
    have e : rowCost T x (-(γ 1 0):ℤ) (-(γ 1 1):ℤ) = rowCost T x (γ 1 0) (γ 1 1) := by
      simp only [Int.cast_neg,rowCost]
      ring
    have hp := neg_pos.mpr hu
    obtain ⟨h₁,h₂⟩ := row_window hx ht hJ _ _ hp (e.le.trans h)
    exact ⟨_,h₁,_,h₂,by rw [←e,←Int.cast_natCast,Int.toNat_of_nonneg hp.le]⟩
  · left
    have hv : γ 1 1 ≠ 0 := by
      intro e
      have hd := (Matrix.det_fin_two γ.val).symm.trans γ.property
      simp [e,hu] at hd
    have h₁ : 1 ≤ |(γ 1 1:ℝ)| := by exact_mod_cast Int.one_le_abs hv
    have h₂ := one_le_mul_of_one_le_of_one_le h₁ ht
    rw [rowCost,hu,Int.cast_zero,zero_mul,zero_add,zero_div,zero_pow (by decide),zero_add,
      mul_pow,←sq_abs (γ 1 1:ℝ)]
    nlinarith [one_le_pow₀ (n:=2) h₂]
  · right
    obtain ⟨h₁,h₂⟩ := row_window hx ht hJ _ _ hu h
    exact ⟨_,h₁,_,h₂,by rw [←Int.cast_natCast,Int.toNat_of_nonneg hu.le]⟩

end MovingPlane.Hecke.Stage
end

/-! ### StageWindow -/

/-! The integral for a single primitive row is controlled by the Cauchy kernel. -/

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

open scoped Real
variable {T ε C x : ℝ} {J n : ℕ}

def rowBump (T ε : ℝ) (n : ℕ) (v : ℤ) (x : ℝ) :=
  (T^2)^(1+ε) / ((n:ℝ)^2)^(1+ε) * (1 + (T^2*x + T^2*v/n)^2)⁻¹

lemma rowBump_nn (T ε : ℝ) (n : ℕ) (v : ℤ) (x : ℝ) : 0 ≤ rowBump T ε n v x := by
  unfold rowBump
  have hp := Real.rpow_nonneg (sq_nonneg T) (1+ε)
  positivity

lemma rowBump_cont (T ε : ℝ) (n : ℕ) (v : ℤ) : Continuous (rowBump T ε n v) := by
  unfold rowBump
  fun_prop (disch := intro x; positivity)

lemma into_rowBump (ht : 0 < T) (he : 0 < ε) (hn : 1 ≤ n) (x : ℝ) (v : ℤ) :
    1 / rowCost T x n v ^ (1+ε) ≤ rowBump T ε n v x := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  let y := T^2*x + T^2*v/n
  have hh : rowCost T x n v = (n:ℝ)^2 / T^2 * (1+y^2) := by
    unfold rowCost y
    field_simp
  have hy : 1 ≤ 1+y^2 := le_add_of_nonneg_right (sq_nonneg _)
  have h₁ : 1+y^2 ≤ (1+y^2)^(1+ε) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hy
      (show (1:ℝ) ≤ 1+ε from le_add_of_nonneg_right he.le)
  rw [hh,Real.mul_rpow (by positivity) (by positivity),Real.div_rpow (by positivity) (by positivity)]
  refine (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left h₁ (by positivity))).trans_eq ?_
  change _ = (T^2)^(1+ε) / ((n:ℝ)^2)^(1+ε) * (1+y^2)⁻¹
  rw [one_div,mul_inv,inv_div]

lemma integral_bump (ht : 0 < T) (w : ℝ) :
    (∫ x in (0:ℝ)..1, (1+(T^2*x+w)^2)⁻¹) ≤ (T^2)⁻¹ * π := by
  rw [intervalIntegral.integral_comp_mul_add (fun y : ℝ => (1+y^2)⁻¹) (by positivity : T^2 ≠ 0),
    integral_inv_one_add_sq,smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [Real.arctan_lt_pi_div_two (T^2*1+w),Real.neg_pi_div_two_lt_arctan (T^2*0+w)]

lemma integral_rowBump (ht : 0 < T) (hn : 1 ≤ n) (ε : ℝ) (v : ℤ) :
    (∫ x in (0:ℝ)..1, rowBump T ε n v x) ≤ π * (T^2)^ε / (n:ℝ)^(2+2*ε) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold rowBump
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (integral_bump ht _) (by positivity)).trans_eq ?_
  have hn' : ((n:ℝ)^2)^(1+ε) = (n:ℝ)^(2+2*ε) := by
    rw [←Real.rpow_natCast_mul hp.le,Nat.cast_ofNat]
    ring_nf
  rw [hn',Real.rpow_add (sq_pos_of_pos ht),Real.rpow_one]
  field_simp

end MovingPlane.Hecke.Stage
end

/-! ### StageTally -/

/-! Summing the row bounds with a convergent p-series gives the required mean square. -/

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

open scoped Real
variable {T ε C x : ℝ} {J n : ℕ}

def tally (T ε : ℝ) (J : ℕ) (x : ℝ) :=
  1 + ∑ n ∈ Icc 1 J, ∑ v ∈ offsets n, rowBump T ε n v x

lemma tally_cont (T ε : ℝ) (J : ℕ) : Continuous (tally T ε J) := by
  unfold tally
  have hc (n : ℕ) : Continuous (fun x => ∑ v ∈ offsets n, rowBump T ε n v x) := continuous_finsetSum (offsets n) (fun v _ => rowBump_cont T ε n v)
  have hd : Continuous (fun x => ∑ n ∈ Icc 1 J, ∑ v ∈ offsets n, rowBump T ε n v x) := continuous_finsetSum (Icc 1 J) (fun n _ => hc n)
  exact continuous_const.add hd

lemma tally_major (hε : 0 < ε) (hT : 1 ≤ T) (hJ : 2*T < J) (hx : x ∈ Set.Icc (0:ℝ) 1)
    {γ : SL(2,ℤ)} (h : bottom (deck γ * (up x * dil T)) ≤ 2) :
    1 / bottom (deck γ * (up x * dil T)) ^ (1+ε) ≤ tally T ε J x := by
  have non (n : ℕ) (_ : n ∈ Icc 1 J) : 0 ≤ ∑ v ∈ offsets n, rowBump T ε n v x :=
    sum_nonneg fun _ _ => rowBump_nn ..
  rcases row_exists γ hx hT hJ h with h₀|⟨n,hn,v,hv,h₀⟩
  · exact (div_le_one_of_le₀ (Real.one_le_rpow h₀ (by positivity))
      (Real.rpow_nonneg (bottom_pos _).le _)).trans (le_add_of_nonneg_right (sum_nonneg non))
  rw [h₀]
  refine (into_rowBump (zero_lt_one.trans_le hT) hε (mem_Icc.mp hn).1 x v).trans ?_
  exact (single_le_sum (f:=fun j => rowBump T ε n j x) (fun _ _ => rowBump_nn ..) hv).trans
    ((single_le_sum non hn).trans (le_add_of_nonneg_left zero_le_one))

lemma tally_group (hT : 0 < T) (hn : 1 ≤ n) (ε : ℝ) :
    (∫ x in (0:ℝ)..1, ∑ v ∈ offsets n, rowBump T ε n v x) ≤
      7*π*(T^2)^ε * (1/(n:ℝ)^(1+2*ε)) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hk : ((offsets n).card:ℝ) ≤ 7*n := by exact_mod_cast offset_count hn
  rw [intervalIntegral.integral_finsetSum (fun _ _ => (rowBump_cont ..).intervalIntegrable ..)]
  calc
    _ ≤ ∑ _v ∈ offsets n, π * (T^2)^ε / (n:ℝ)^(2+2*ε) :=
      sum_le_sum fun v _ => integral_rowBump hT hn ε v
    _ = (offsets n).card * (π * (T^2)^ε / (n:ℝ)^(2+2*ε)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 7*n * (π * (T^2)^ε / (n:ℝ)^(2+2*ε)) := by gcongr
    _ = _ := by
      rw [show 2+2*ε = (1+2*ε)+1 by ring,Real.rpow_add_one hp.ne']
      field_simp

def multiplier (ε : ℝ) := 1 + 7*π * ∑' n : ℕ, 1/(n:ℝ)^(1+2*ε)

lemma multiplier_nonneg (ε : ℝ) : 0 ≤ multiplier ε := by
  unfold multiplier
  have h : 0 ≤ ∑' n : ℕ, 1/(n:ℝ)^(1+2*ε) := tsum_nonneg (fun _ => by positivity)
  positivity

lemma integral_tally (hT : 1 ≤ T) (hε : 0 < ε) (J : ℕ) :
    (∫ x in (0:ℝ)..1, tally T ε J x) ≤ multiplier ε * (T^2)^ε := by
  have ht := zero_lt_one.trans_le hT
  have hh : 1 ≤ (T^2)^ε := Real.one_le_rpow (one_le_pow₀ hT) hε.le
  have ha : Summable (fun n : ℕ => 1/(n:ℝ)^(1+2*ε)) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  have hc (n : ℕ) : Continuous (fun x => ∑ v ∈ offsets n, rowBump T ε n v x) := continuous_finsetSum _ (fun v _ => rowBump_cont ..)
  have hd : Continuous (fun x => ∑ n ∈ Icc 1 J, ∑ v ∈ offsets n, rowBump T ε n v x) :=
    continuous_finsetSum _ (fun n _ => hc n)
  unfold tally
  rw [intervalIntegral.integral_add intervalIntegrable_const (hd.intervalIntegrable ..),
    intervalIntegral.integral_const,sub_zero,one_smul,
    intervalIntegral.integral_finsetSum (fun n _ => (hc n).intervalIntegrable ..)]
  calc
    _ ≤ (T^2)^ε + ∑ n ∈ Icc 1 J, 7*π*(T^2)^ε * (1/(n:ℝ)^(1+2*ε)) := add_le_add hh (sum_le_sum (fun n hn => tally_group ht (mem_Icc.mp hn).1 ε))
    _ ≤ (T^2)^ε + 7*π*(T^2)^ε * ∑' n : ℕ, 1/(n:ℝ)^(1+2*ε) := by
      rw [←mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (ha.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity))
    _ = _ := by unfold multiplier; ring

theorem expanding_estimate (hm : Automorphic χ F) (ht : Tame F) : Low F := by
  intro ε hε
  obtain ⟨C,hc,H⟩ := basic_low hm ht hε
  refine ⟨C*multiplier ε,mul_nonneg hc.le (multiplier_nonneg ε),fun T hT => ?_⟩
  obtain ⟨J,hJ⟩ := exists_nat_gt (2*T)
  have hh (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      ‖horizontal F (dil T) x‖^2 ≤ C*tally T ε J x := by
    obtain ⟨γ,h₁,h₂⟩ := H (up x * dil T)
    rw [←mul_one_div] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_left (tally_major hε hT hJ hx h₁) hc.le)
  have h₁ := (continuous_horizontal ht.continuous (dil T)).norm.pow 2
  have h₂ : Continuous (fun x => C*tally T ε J x) := continuous_const.mul (tally_cont T ε J)
  refine (intervalIntegral.integral_mono_on zero_le_one (h₁.intervalIntegrable ..)
    (h₂.intervalIntegrable ..) hh).trans ?_
  rw [intervalIntegral.integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (integral_tally hT hε J) hc.le

end MovingPlane.Hecke.Stage
end

/-! ### StageBounded -/

/-! Cuspidality and boundedness for joint eigenfunctions past the critical value. -/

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

open scoped Real
variable {T ε C x : ℝ} {J n : ℕ}

lemma from_cancellation {w : ℝ → ℂ} {z : ℂ} {K : ℝ}
    (hc : Continuous w) (ha : (∫ x in (0:ℝ)..N, w x) = 0)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) N, ‖w x - z‖ ≤ K) : ‖z‖ ≤ K := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun x => w x - z)
    (a:=(0:ℝ)) (b:=N) (C:=K) (by rw [Set.uIoc_of_le hn.le]; exact hb)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable ..) intervalIntegrable_const,ha,
    zero_sub,norm_neg,intervalIntegral.integral_const,sub_zero,norm_smul,
    Real.norm_eq_abs,abs_of_pos hn,mul_comm K] at h
  exact le_of_mul_le_mul_left h hn

theorem bounded_of_cuspidal (hm : Automorphic χ F) (ht : Tame F) (h : Cuspidal N F) :
    ∃ K : ℝ, ∀ g, ‖F g‖ ≤ K := by
  obtain ⟨K,hK⟩ := variation_uniform hm ht
  refine ⟨K,fun g => ?_⟩
  obtain ⟨γ,t,k,h₀,h₁,h₂,_,_,rfl⟩ := reduced g
  exact from_cancellation (continuous_section ht.continuous γ⁻¹ (dil t*k))
    (N:=N) (h _ _) (hK γ⁻¹ t k h₀ h₁ h₂)

theorem exceptional_form (hm : Automorphic χ F) (ht : Tame F) (he : AtAll χ F a)
    (hf : F 1 ≠ F halfPoint) (hp : ¬p ∣ N) (hk : 2 < ‖a p‖) :
    Cuspidal N F ∧ ∃ K : ℝ, ∀ g, ‖F g‖ ≤ K := by
  have hs := second_moment hm ht he hf (expanding_estimate hm ht)
  have hu := cusp_of_jump hm ht he hp hk hs
  exact ⟨hu,bounded_of_cuspidal hm ht hu⟩

end MovingPlane.Hecke.Stage
end
