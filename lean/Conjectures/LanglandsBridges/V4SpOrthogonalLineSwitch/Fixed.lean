import Conjectures.LanglandsBridges.V4SpOrthogonalLineSwitch.Defs
import Conjectures.LanglandsBridges.ClassicalCayleyCommutant

namespace OL

variable {k Γ J : Type} [Field k] [Group Γ] [Fintype J] [DecidableEq J]

private theorem functional (ρ : Rep k Γ J) (hs : ss (mat ρ)) (x : J → k)
    (hx : x ≠ 0) (hfx : fixed (mat ρ) x) :
    ∃ p : (J → k) →ₗ[k] k, p x = 1 ∧ ∀ g y, p ((mat ρ g).mulVec y) = p y := by
  classical
  let U := Submodule.span k ({x} : Set (J → k))
  have hu (g : Γ) (y : J → k) (hy : y ∈ U) : (mat ρ g).mulVec y = y := by
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [Matrix.mulVec_smul, hfx]
  obtain ⟨W,hw,hc⟩ := hs U (fun g y hy => (hu g y hy).symm ▸ hy)
  let A := U.projection W hc
  obtain ⟨l,_,hl⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Submodule k (J → k)) →ₗ[k] k) (show x ∉ (⊥ : Submodule k (J → k)) by simpa using hx) 1
  have hAx : A x = x := Submodule.projection_apply_of_mem_left hc (Submodule.subset_span rfl)
  refine ⟨l.comp A, by rw [LinearMap.comp_apply,hAx,hl],?_⟩
  intro g y
  have hh : (mat ρ g).mulVec y - A y ∈ W := by
    have h := hw g _ (Submodule.sub_projection_mem hc y)
    rw [Matrix.mulVec_sub,hu g _ (Submodule.projection_apply_mem hc y)] at h
    exact h
  have hfix : A (A y) = A y :=
    Submodule.projection_apply_of_mem_left hc (Submodule.projection_apply_mem hc y)
  have hz : A ((mat ρ g).mulVec y - A y) = 0 :=
    (Submodule.projection_apply_eq_zero_iff hc).mpr hh
  rw [map_sub, hfix] at hz
  exact congrArg l (sub_eq_zero.mp hz)

theorem line [IsAlgClosed k] [CharZero k]
    (D : Matrix J J k) (ρ : Rep k Γ J) (hD : IsUnit D) (hd : D.transpose = D)
    (hs : ss (mat ρ)) (hρ : preserve D (mat ρ)) (hf : (orth D (mat ρ)).Finite)
    (hne : ∃ x, x ≠ 0 ∧ fixed (mat ρ) x) :
    ∃ x, fixed (mat ρ) x ∧ dotProduct x (D.mulVec x) = 1 ∧
      ∀ y, fixed (mat ρ) y → ∃ c : k, y = c • x := by
  classical
  obtain ⟨x,hx,hfx⟩ := hne
  obtain ⟨p,hp,hgp⟩ := functional ρ hs x hx hfx
  obtain ⟨_,hc,hn⟩ := Conjectures.LanglandsBridges.ClassicalCayleyCommutant k Γ J D ρ
    (fun _ => 1) hD (Or.inl hd)
    (fun g => by simpa only [Units.val_one,one_smul] using (hρ g).1)
    (hf.subset (fun A h => ⟨h.2,h.1⟩))
  let P (z : J → k) := LinearMap.toMatrix' (p.smulRight z)
  have he (z y : J → k) : (P z).mulVec y = p y • z := by
    unfold P
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hcm (z : J → k) (hz : fixed (mat ρ) z) (g : Γ) : Commute (P z) (mat ρ g) := by
    change P z * mat ρ g = mat ρ g * P z
    apply Matrix.ext_iff_mulVec.mpr
    intro y
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, he, he, Matrix.mulVec_smul, hz, hgp]
  have hid : P x * P x = P x := by
    apply Matrix.ext_iff_mulVec.mpr
    intro y
    rw [← Matrix.mulVec_mulVec, he, he, map_smul, hp, smul_eq_mul, mul_one]
  have hxx : (P x).mulVec x = x := by rw [he, hp, one_smul]
  have hval : dotProduct x (D.mulVec x) ≠ 0 := by
    intro hz
    apply hx (hn (P x) (hcm x hfx) hid x hxx ?_)
    intro y hy
    rw [he] at hy
    rw [← hy, Matrix.mulVec_smul, dotProduct_smul, hz, smul_zero]
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (dotProduct x (D.mulVec x))⁻¹
    (by decide : 0 < 2)
  have ha0 : a ≠ 0 := by
    intro h
    apply inv_ne_zero hval
    rw [← ha, h, zero_pow (by decide : 2 ≠ 0)]
  refine ⟨a • x, fun g => by rw [Matrix.mulVec_smul, hfx], ?_, ?_⟩
  · rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, ← sq, ha,
      smul_eq_mul, inv_mul_cancel₀ hval]
  · intro y hy
    have him := (hc (P x) (P y) (hcm x hfx) (hcm y hy)).eq
    have hxy := congrArg (fun A : Matrix J J k => A.mulVec x) him
    change (P x * P y).mulVec x = (P y * P x).mulVec x at hxy
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxx, he y, hp, one_smul, he x] at hxy
    exact ⟨p y * a⁻¹, by rw [smul_smul, mul_assoc, inv_mul_cancel₀ ha0, mul_one, hxy]⟩

end OL
