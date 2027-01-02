import Conjectures.LanglandsBridges.Assembly.LiuV4.SourceTwist
namespace LiuGlobalTransfer.Form
set_option maxHeartbeats 8000000
theorem twistAuto {A:Type} [Group A] [TopologicalSpace A] {rat:A→Prop} {f:A→ℂ}
    (χ:A→*ℂˣ) (lc:IsLocallyConstant χ) (hr:∀ b,rat b→χ b=1)
    (h:Automorphic rat f ⊥) : Automorphic rat (twistLinear χ f) ⊥ := by
  refine ⟨bot_le,?_,?_,?_,?_,?_⟩
  · rw [Submodule.mem_bot]
    intro e
    exact h.2.1 (by rw [Submodule.mem_bot]; exact twistInjective χ (e.trans (map_zero _).symm))
  · intro g hg a
    rw [Submodule.mem_bot] at hg ⊢
    subst g
    rfl
  · intro b hb x
    change (χ (b*x)).val * f (b*x) = (χ x).val * f x
    rw [map_mul,hr b hb,one_mul,h.2.2.2.1 b hb x]
  · intro g hg
    change g ∈ cyclic (twistLinear χ f) at hg
    rw [twistCyclic] at hg
    obtain ⟨y,hy,rfl⟩ := hg
    obtain ⟨sm,irr⟩ := h.2.2.2.2.1 y hy
    constructor
    · apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro x
      filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp lc x,
        (IsLocallyConstant.iff_eventually_eq _).mp sm x] with b hb he
      change rightReg A b y = rightReg A x y at he
      change rightReg A b (twistLinear χ y) = rightReg A x (twistLinear χ y)
      rw [twistShift,twistShift,hb,he]
    · intro ne
      have e := irr (fun h0 => ne (by rw [Submodule.mem_bot] at h0 ⊢; rw [h0,map_zero]))
      change cyclic y ⊔ ⊥ = cyclic f at e
      change cyclic (twistLinear χ y) ⊔ ⊥ = cyclic (twistLinear χ f)
      rw [sup_bot_eq] at e ⊢
      rw [twistCyclic,twistCyclic,e]
  · intro J hj
    obtain ⟨Y,fy,inc⟩ := h.2.2.2.2.2 (J ⊓ χ.ker)
      (hj.inter ((IsLocallyConstant.iff_isOpen_fiber.mp lc) 1))
    let := fy
    refine ⟨Y.map (twistLinear χ),inferInstance,?_⟩
    intro g hg fix
    change g ∈ cyclic (twistLinear χ f) at hg
    rw [twistCyclic] at hg
    obtain ⟨y,hy,rfl⟩ := hg
    exact ⟨y,inc y hy (fun a ha => (twistFixed χ a ha.2 y).mp (fix a ha.1)),rfl⟩
#print axioms twistAuto
end LiuGlobalTransfer.Form
