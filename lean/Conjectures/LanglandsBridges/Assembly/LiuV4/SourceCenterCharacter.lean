import Conjectures.LanglandsBridges.Assembly.LiuV4.SourceCenterSpace
namespace LiuGlobalTransfer.Form.Automorphic
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
variable {A : Type} [Group A] [TopologicalSpace A] {rat : A → Prop}
  {f : A → ℂ} {N : Submodule ℂ (A → ℂ)}
theorem centralScalar (h : Automorphic rat f N) (a : Subgroup.center A)
    {x : h.Space} (nx : x ≠ 0) (c : ℂ) (eq : h.rep a.val x = c • x) :
    ∀ y, h.rep a.val y = c • y := by
  let L : Subrepresentation h.rep := {
    toSubmodule := Module.End.eigenspace (h.rep a.val) c
    apply_mem_toSubmodule := by
      intro b y hy
      rw [Module.End.mem_eigenspace_iff] at hy ⊢
      rw [← mul_apply_eq_comp,← map_mul,← Subgroup.mem_center_iff.mp a.property b,
        map_mul,mul_apply_eq_comp,hy,map_smul] }
  have hx : x ∈ L := Module.End.mem_eigenspace_iff.mpr eq
  have hi := h.irreducible
  rcases hi.eq_bot_or_eq_top L with bot|top
  · rw [bot] at hx
    exact (nx hx).elim
  · intro y
    have hy : y ∈ L := by rw [top]; exact Submodule.mem_top
    exact Module.End.mem_eigenspace_iff.mp hy

theorem centralCharacter (h : Automorphic rat f N) :
    ∃ χ : Subgroup.center A →* ℂˣ, IsLocallyConstant χ ∧
      (∀ a : Subgroup.center A, rat a.val → χ a = 1) ∧
      (∀ a : Subgroup.center A, ∀ y : h.Space, h.rep a.val y = (χ a).val • y) ∧
      (∀ a : Subgroup.center A, rightReg A a.val f - (χ a).val • f ∈ N) := by
  obtain ⟨x,nx,c,hc⟩ := h.centralEigen
  have mul (a b : Subgroup.center A) : c (a*b) = c a * c b := by
    apply smul_left_injective ℂ nx
    dsimp only
    rw [← hc,Subgroup.coe_mul,map_mul,mul_apply_eq_comp,hc b,map_smul,hc a,smul_smul,mul_comm]
  have one : c 1 = 1 := by
    apply smul_left_injective ℂ nx
    dsimp only
    rw [← hc,Subgroup.coe_one,map_one,one_smul]
    rfl
  let χ := (MonoidHom.toHomUnits (⟨⟨c,one⟩,mul⟩ : Subgroup.center A →* ℂ))
  have sc (a : Subgroup.center A) (y : h.Space) : h.rep a.val y = (χ a).val • y :=
    h.centralScalar a nx (c a) (hc a) y
  refine ⟨χ,?_,?_,sc,?_⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro a
    have u := ((IsLocallyConstant.iff_eventually_eq _).mp (h.smooth x) a.val)
    filter_upwards [continuous_subtype_val.continuousAt.eventually u] with b hb
    apply Units.ext
    apply smul_left_injective ℂ nx
    dsimp only
    rw [← sc,← sc]
    exact hb
  · intro a ra
    have fix : rightReg A a.val f = f := by
      funext b
      change f (b*a.val) = _
      rw [Subgroup.mem_center_iff.mp a.property b]
      exact h.2.2.2.1 _ ra b
    apply Units.ext
    apply smul_left_injective ℂ h.nonzero
    dsimp only
    rw [← sc,Units.val_one,one_smul]
    exact Subtype.ext (congrArg N.mkQ fix)
  · intro a
    apply (Submodule.Quotient.mk_eq_zero N).mp
    change N.mkQ _ = 0
    rw [map_sub,map_smul,sub_eq_zero]
    exact congrArg Subtype.val (sc a h.vec)
#print axioms centralScalar
#print axioms centralCharacter
end
end LiuGlobalTransfer.Form.Automorphic
