import Conjectures.LanglandsBridges.Assembly.BoundaryTest
namespace V1Assembly
set_option maxHeartbeats 3500000
variable {G : Type} [Group G]

theorem centralCharacter (Γ Ξ : Subgroup G) (b : G →* ℂˣ) (f : G → ℂ)
    (nz : f ≠ 0) (rat : ∀ γ ∈ Γ, ∀ x, f (γ*x) = f x)
    (unit : ∀ γ ∈ Γ, ‖(b γ : ℂ)‖ = 1)
    (cent : ∀ z ∈ Ξ, ∃ c : ℂˣ, ‖(c : ℂ)‖ = ‖(b z : ℂ)‖ ∧
      ∀ x, f (z*x) = (c : ℂ) * f x) :
    ∃ χ : ↥(Γ ⊔ Ξ) →* ℂˣ, (∀ t, ‖(χ t : ℂ)‖ = ‖(b t.val : ℂ)‖) ∧
      ∀ t x, f (t.val*x) = (χ t : ℂ) * f x := by
  classical
  let H : Subgroup G := {
    carrier := {z | ∃ c : ℂˣ, ‖(c : ℂ)‖ = ‖(b z : ℂ)‖ ∧ ∀ x, f (z*x) = (c : ℂ) * f x}
    one_mem' := ⟨1,by simp,by simp⟩
    mul_mem' := by
      rintro x y ⟨u,hu,a⟩ ⟨v,hv,d⟩
      refine ⟨u*v,by simp [hu,hv],fun z => ?_⟩
      rw [mul_assoc,a,d,Units.val_mul,mul_assoc]
    inv_mem' := by
      rintro x ⟨u,hu,a⟩
      refine ⟨u⁻¹,by simp [hu],fun y => ?_⟩
      have e := a (x⁻¹*y)
      rw [mul_inv_cancel_left] at e
      conv_rhs => rw [e,← mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul] }
  have h : Γ ⊔ Ξ ≤ H := sup_le (fun γ hg => ⟨1,by simp [unit γ hg],by simp [rat γ hg]⟩)
    (fun z hz => cent z hz)
  choose c hm hc using fun t : ↥(Γ ⊔ Ξ) => show ∃ c : ℂˣ, ‖(c : ℂ)‖ = ‖(b t.val : ℂ)‖ ∧
    ∀ x, f (t.val*x) = (c : ℂ) * f x from h t.property
  obtain ⟨x,hx⟩ := Function.ne_iff.mp nz
  change f x ≠ 0 at hx
  let χ : ↥(Γ ⊔ Ξ) →* ℂˣ := {
    toFun := c
    map_one' := by
      apply Units.ext
      apply mul_right_cancel₀ hx
      rw [← hc,Subgroup.coe_one,one_mul,Units.val_one,one_mul]
    map_mul' := by
      intro a b
      apply Units.ext
      apply mul_right_cancel₀ hx
      rw [← hc,Subgroup.coe_mul,mul_assoc,hc,hc,Units.val_mul,mul_assoc] }
  exact ⟨χ,hm,hc⟩
variable [TopologicalSpace G] [IsTopologicalGroup G]
def SupportMod (Δ : Subgroup G) (f : G → ℂ) : Prop :=
  ∃ C : Set G, IsCompact C ∧ ∀ x, f x ≠ 0 → ∃ t : Δ, ∃ y ∈ C, x = t.val*y

theorem finiteSupportMod (Δ J : Subgroup G) (hc : IsCompact (J : Set G))
    (f : G → ℂ) (s : Finset G)
    (h : ∀ x, f x ≠ 0 → ∃ t : Δ, ∃ y ∈ s, ∃ j ∈ J, x = t.val*y*j) :
    SupportMod Δ f := by
  refine ⟨⋃ y ∈ s, (fun j => y*j) '' (J : Set G),?_,?_⟩
  · exact s.finite_toSet.isCompact_biUnion fun y _ => hc.image (continuous_const.mul continuous_id)
  · intro x hx
    obtain ⟨t,y,hy,j,hj,e⟩ := h x hx
    exact ⟨t,y*j,Set.mem_iUnion₂.mpr ⟨y,hy,j,hj,rfl⟩,e.trans (mul_assoc ..)⟩

theorem cyclicSupport (Δ : Subgroup G) (χ : Δ →* ℂˣ) (f : G → ℂ)
    (cont : Continuous f) (law : ∀ t : Δ, ∀ x, f (t.val*x) = (χ t : ℂ) * f x)
    (sup : SupportMod Δ f) :
    ∀ y ∈ Submodule.span ℂ (Set.range (fun a => rightTranslate G a f)),
      Continuous y ∧ (∀ t : Δ, ∀ x, y (t.val*x) = (χ t : ℂ) * y x) ∧ SupportMod Δ y := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨C,hC,H⟩ := sup
    refine ⟨cont.comp (continuous_id.mul continuous_const),?_,
      (fun z => z*a⁻¹) '' C,hC.image (continuous_id.mul continuous_const),?_⟩
    · intro t z
      change f (t.val*z*a) = _ * f (z*a)
      rw [mul_assoc,law]
    · intro z hz
      obtain ⟨t,w,hw,e⟩ := H (z*a) hz
      exact ⟨t,w*a⁻¹,⟨w,hw,rfl⟩,by rw [← mul_assoc,← e,mul_inv_cancel_right]⟩
  | zero => exact ⟨continuous_const,by simp,∅,isCompact_empty,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨cx,lx,C,hC,sx⟩ := hx
    obtain ⟨cy,ly,D,hD,sy⟩ := hy
    refine ⟨cx.add cy,by simp [lx,ly,mul_add],C ∪ D,hC.union hD,?_⟩
    intro z hz
    by_cases ex : x z = 0
    · obtain ⟨t,w,hw,e⟩ := sy z (by simpa [ex] using hz)
      exact ⟨t,w,Or.inr hw,e⟩
    · obtain ⟨t,w,hw,e⟩ := sx z ex
      exact ⟨t,w,Or.inl hw,e⟩
  | smul a x _ hx =>
    obtain ⟨cx,lx,C,hC,sx⟩ := hx
    refine ⟨continuous_const.mul cx,by simp [lx,mul_left_comm],C,hC,?_⟩
    intro z hz
    exact sx z (fun e => hz (by simp [e]))
#print axioms cyclicSupport
#print axioms centralCharacter
end V1Assembly
