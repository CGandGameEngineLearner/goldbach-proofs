import Mathlib.Topology.Algebra.Group.Matrix
noncomputable section
namespace Liuxiv.GeneralLinearDeterminantSplit
open Matrix

variable {m R S : Type*} [Fintype m] [DecidableEq m] [CommRing R] [CommRing S] (i : m)

def diag (u : Rˣ) : GL m R :=
  ⟨diagonal fun j => if j = i then u.val else 1,
    diagonal fun j => if j = i then u⁻¹.val else 1,
    by rw [diagonal_mul_diagonal]; apply diagonal_eq_one.mpr; funext j; split_ifs <;> simp,
    by rw [diagonal_mul_diagonal]; apply diagonal_eq_one.mpr; funext j; split_ifs <;> simp⟩

theorem diag_val (u : Rˣ) :
    (diag i u).val = diagonal fun j => if j = i then u.val else 1 := rfl

theorem diag_mul (u v : Rˣ) : diag i (u*v) = diag i u * diag i v := by
  apply Units.ext
  rw [Units.val_mul, diag_val, diag_val, diag_val, diagonal_mul_diagonal]
  congr 1
  funext j
  split_ifs <;> simp

def lift : Rˣ →* GL m R := MonoidHom.mk' (diag i) (diag_mul i)

theorem det_lift (u : Rˣ) : GeneralLinearGroup.det (lift i u) = u := by
  apply Units.ext
  rw [GeneralLinearGroup.val_det_apply]
  change (diag i u).val.det = _
  rw [diag_val, det_diagonal]
  simp

theorem lift_injective : Function.Injective (lift i (R := R)) :=
  Function.LeftInverse.injective (g := GeneralLinearGroup.det) (det_lift i)

def retract (g : GL m R) : SpecialLinearGroup m R :=
  SpecialLinearGroup.toGLKerEquiv.symm
    ⟨g * lift i (GeneralLinearGroup.det g)⁻¹, by
      rw [MonoidHom.mem_ker,map_mul,det_lift,mul_inv_cancel]⟩

theorem incl_retract (g : GL m R) :
    SpecialLinearGroup.toGL (retract i g) = g * lift i (GeneralLinearGroup.det g)⁻¹ := by
  apply Units.ext
  rfl

theorem retract_toGL (x : SpecialLinearGroup m R) : retract i (SpecialLinearGroup.toGL x) = x := by
  apply SpecialLinearGroup.toGL_injective
  rw [incl_retract, SpecialLinearGroup.coeToGL_det, inv_one, map_one, mul_one]

theorem retract_surjective : Function.Surjective (retract i (R := R)) :=
  fun x => ⟨_, retract_toGL i x⟩

theorem retract_left (x : SpecialLinearGroup m R) (g : GL m R) :
    retract i (SpecialLinearGroup.toGL x * g) = x * retract i g := by
  apply SpecialLinearGroup.toGL_injective
  rw [incl_retract, map_mul, SpecialLinearGroup.coeToGL_det, one_mul, map_mul, incl_retract,
    mul_assoc]

theorem reconstruct (g : GL m R) :
    SpecialLinearGroup.toGL (retract i g) * lift i (GeneralLinearGroup.det g) = g := by
  rw [incl_retract, map_inv, inv_mul_cancel_right]

theorem retract_lift (a : Rˣ) : retract i (lift i a) = 1 := by
  apply SpecialLinearGroup.toGL_injective
  rw [incl_retract, det_lift, map_inv, mul_inv_cancel, map_one]

theorem retract_right (g : GL m R) (a : Rˣ) : retract i (g * lift i a) = retract i g := by
  apply SpecialLinearGroup.toGL_injective
  rw [incl_retract, incl_retract, map_mul, det_lift, show (GeneralLinearGroup.det g * a)⁻¹ =
    a⁻¹ * (GeneralLinearGroup.det g)⁻¹ by simp [mul_comm], map_mul, map_inv (lift i) a,
    ← mul_assoc, mul_inv_cancel_right]

def equiv : GL m R ≃ SpecialLinearGroup m R × Rˣ where
  toFun g := (retract i g, GeneralLinearGroup.det g)
  invFun p := SpecialLinearGroup.toGL p.1 * lift i p.2
  left_inv := reconstruct i
  right_inv p := by
    simp only [retract_right,retract_toGL,map_mul,SpecialLinearGroup.coeToGL_det,det_lift,one_mul]

theorem equiv_apply (g : GL m R) :
    equiv i g = (retract i g, GeneralLinearGroup.det g) := rfl

theorem equiv_symm (x : SpecialLinearGroup m R) (u : Rˣ) :
    (equiv i).symm (x,u) = SpecialLinearGroup.toGL x * lift i u := rfl

theorem unique (g : GL m R) (x : SpecialLinearGroup m R) (a : Rˣ) :
    SpecialLinearGroup.toGL x * lift i a = g ↔ x = retract i g ∧ a = GeneralLinearGroup.det g := by
  constructor
  · rintro rfl
    rw [retract_right, retract_toGL, map_mul, SpecialLinearGroup.coeToGL_det, one_mul, det_lift]
    exact ⟨rfl, rfl⟩
  · rintro ⟨hx, ha⟩
    rw [hx, ha]
    exact reconstruct i g

variable (φ : R →+* S)

theorem map_lift (a : Rˣ) : GeneralLinearGroup.map φ (lift i a) =
    lift i (Units.map φ.toMonoidHom a) := by
  apply Units.ext
  ext j k
  rw [GeneralLinearGroup.map_apply]
  change φ ((diag i a).val j k) = (diag i (Units.map φ.toMonoidHom a)).val j k
  rw [diag_val, diag_val, diagonal_apply, diagonal_apply]
  split_ifs <;> simp

theorem map_det (g : GL m R) : GeneralLinearGroup.det (GeneralLinearGroup.map φ g) =
    Units.map φ.toMonoidHom (GeneralLinearGroup.det g) :=
  GeneralLinearGroup.map_det φ g

theorem map_retract (g : GL m R) :
    SpecialLinearGroup.map φ (retract i g) = retract i (GeneralLinearGroup.map φ g) := by
  apply SpecialLinearGroup.toGL_injective
  have he (x : SpecialLinearGroup m R) : SpecialLinearGroup.toGL (SpecialLinearGroup.map φ x) =
      GeneralLinearGroup.map φ (SpecialLinearGroup.toGL x) := Units.ext rfl
  rw [he, incl_retract, incl_retract, map_mul, map_lift, map_det, map_inv]

section Topology

variable [TopologicalSpace R] [IsTopologicalRing R]

omit [IsTopologicalRing R] in
theorem continuous_lift : Continuous (lift i (R := R)) := by
  have hv : Continuous fun a : Rˣ => (lift i a).val := by
    apply continuous_matrix
    intro j k
    change Continuous fun a : Rˣ => (diag i a).val j k
    simp only [diag_val, diagonal_apply]
    split_ifs <;> first | exact continuous_const | exact Units.continuous_val
  apply Units.continuous_iff.mpr
  refine ⟨hv, ?_⟩
  simp_rw [← map_inv]
  have hi : Continuous (fun a : Rˣ => a⁻¹) := by
    apply Units.continuous_iff.mpr
    refine ⟨Units.continuous_coe_inv, ?_⟩
    simp only [inv_inv]
    exact Units.continuous_val
  exact hv.comp hi

theorem continuous_retract : Continuous (retract i (R := R)) := by
  apply SpecialLinearGroup.isInducing_toGL.continuous_iff.mpr
  simp only [Function.comp_def, incl_retract]
  exact continuous_id.mul ((continuous_lift i).comp GeneralLinearGroup.continuous_det.inv)

def homeo : GL m R ≃ₜ SpecialLinearGroup m R × Rˣ where
  toEquiv := equiv i
  continuous_toFun := (continuous_retract i).prodMk GeneralLinearGroup.continuous_det
  continuous_invFun := (SpecialLinearGroup.continuous_toGL.comp continuous_fst).mul
    ((continuous_lift i).comp continuous_snd)

theorem homeo_apply (g : GL m R) :
    homeo i g = (retract i g,GeneralLinearGroup.det g) := rfl

theorem homeo_symm (x : SpecialLinearGroup m R) (a : Rˣ) :
    (homeo i).symm (x,a) = SpecialLinearGroup.toGL x * lift i a := rfl

theorem open_retract : IsOpenMap (retract i (R := R)) :=
  isOpenMap_fst.comp (homeo i (R := R)).isOpenMap

theorem quotient_retract : Topology.IsQuotientMap (retract i (R := R)) :=
  (open_retract i).isQuotientMap (continuous_retract i) (retract_surjective i)

include i in
theorem open_det : IsOpenMap (GeneralLinearGroup.det : GL m R → Rˣ) :=
  isOpenMap_snd.comp (homeo i (R := R)).isOpenMap

include i in
theorem quotient_det : Topology.IsQuotientMap (GeneralLinearGroup.det : GL m R → Rˣ) :=
  (open_det i).isQuotientMap GeneralLinearGroup.continuous_det (fun u => ⟨_, det_lift i u⟩)

end Topology

end Liuxiv.GeneralLinearDeterminantSplit
end
