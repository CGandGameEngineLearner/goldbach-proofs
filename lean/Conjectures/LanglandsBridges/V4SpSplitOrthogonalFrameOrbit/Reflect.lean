import Conjectures.LanglandsBridges.V4SpSplitOrthogonalFrameOrbit.Geom

namespace SFrame
open Matrix Module
variable {F : Type} [Field F] {m : ℕ}

noncomputable abbrev B (x y : J m → F) : F := q.polarBilin x y

lemma bcomm (x y : J m → F) : B x y = B y x := QuadraticMap.polar_comm q x y

lemma qa (x y : J m → F) : q (x+y) = q x + q y + B x y := QuadraticMap.map_add q x y

lemma qs (x y : J m → F) (a : F) : q (x - a • y) = q x + a*a*q y - a* B x y := by
  rw [sub_eq_add_neg,← neg_smul,qa,q.map_smul]
  unfold B
  rw [map_smul,smul_eq_mul,smul_eq_mul]
  ring

lemma reflect (w : J m → F) (hw : q w ≠ 0) :
    ∃ g : H F m, Iso g ∧ ∀ x, g.val *ᵥ x = x - (B w x / q w) • w := by
  let e : Module.End F (J m → F) :=
    LinearMap.id - (q.polarBilin w).smulRight ((q w)⁻¹ • w)
  have he (x : J m → F) : e x = x - (B w x / q w) • w := by
    simp only [e,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smulRight_apply,
      smul_smul,div_eq_mul_inv,B]
  have hi (x : J m → F) : q (e x) = q x := by
    rw [he,qs,bcomm x w]
    field_simp
    ring
  have hinj : Function.Injective e := by
    intro x y h
    have hx (t : J m → F) : B (x-y) t = 0 := by
      change q ((x-y)+t) - q (x-y) - q t = _
      rw [← hi ((x-y)+t),← hi (x-y), map_add,map_sub,h,sub_self,zero_add,map_zero,hi]
      simp
    exact sub_eq_zero.mp (nd.1 _ hx)
  have hu : IsUnit (LinearMap.toMatrix' e) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro x y h
    apply hinj
    simpa only [LinearMap.toMatrix'_mulVec] using h
  refine ⟨hu.unit,?_,?_⟩
  · intro x
    change Q (LinearMap.toMatrix' e *ᵥ x) = _
    rw [LinearMap.toMatrix'_mulVec,← q_eq,hi,q_eq]
  · intro x
    change LinearMap.toMatrix' e *ᵥ x = _
    rw [LinearMap.toMatrix'_mulVec,he]

lemma diff (x y : J m → F) (h : q x = q y) : q (x-y) = B x (x-y) := by
  have hx : B x x = q x + q x := by
    change QuadraticMap.polar q x x = _
    rw [QuadraticMap.polar_self,two_smul]
  have e := qs x y 1
  rw [one_smul,one_mul,one_mul,one_mul,← h] at e
  rw [e]
  change _ = q.polarBilin x (x-y)
  unfold B at hx
  rw [map_sub,hx]

lemma direct (W : Submodule F (J m → F)) (x y : J m → F) (h : q x = q y)
    (ho : ∀ t ∈ W, B x t = B y t) (hxy : q (x-y) ≠ 0) :
    ∃ g : H F m, Iso g ∧ (∀ t ∈ W, g.val *ᵥ t = t) ∧ g.val *ᵥ x = y := by
  obtain ⟨g,hg,he⟩ := reflect (x-y) hxy
  refine ⟨g,hg,?_,?_⟩
  · intro t ht
    have h0 : B (x-y) t = 0 := by
      unfold B
      rw [map_sub,LinearMap.sub_apply]
      exact sub_eq_zero.mpr (ho t ht)
    rw [he,h0,zero_div,zero_smul,sub_zero]
  · rw [he,bcomm (x-y) x,← diff x y h,div_self hxy,one_smul,sub_sub_cancel]

