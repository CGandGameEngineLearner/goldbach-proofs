import Conjectures.LanglandsBridges.Assembly.Central.Realization

open LiuSynthesis LiuAssembly
namespace LiuCentral
noncomputable section
variable {G : Type} [Group G] (Γ Z : Subgroup G) (ω : Z →* ℂˣ)

theorem centralExtension (hz : Z ≤ Subgroup.center G)
    (hw : ∀ z : Z, z.val ∈ Γ → ω z = 1) :
    ∃! χ : ↥(Γ ⊔ Z : Subgroup G) →* ℂˣ,
      ∀ (h : ↥(Γ ⊔ Z : Subgroup G)) (γ : Γ) (z : Z),
        h.val = γ.val * z.val → χ h = ω z := by
  let : Z.Normal := Subgroup.normal_of_le_center hz
  have fac (h : ↥(Γ ⊔ Z : Subgroup G)) : ∃ γ : Γ, ∃ z : Z, h.val = γ.val * z.val := by
    obtain ⟨x,hx,y,hy,e⟩ := Subgroup.mem_sup_of_normal_right.mp h.property
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,e.symm⟩
  choose u v hv using fac
  have compute (h : ↥(Γ ⊔ Z : Subgroup G)) (γ : Γ) (z : Z) (e : h.val = γ.val * z.val) :
      ω (v h) = ω z := by
    have eq : (v h * z⁻¹).val = (u h).val⁻¹ * γ.val := by
      simp only [Subgroup.coe_mul,Subgroup.coe_inv]
      calc
        _ = (u h).val⁻¹ * ((u h).val * (v h).val) * z.val⁻¹ := by group
        _ = _ := by rw [← hv h,e]; group
    have h1 := hw (v h * z⁻¹) (eq.symm ▸ Γ.mul_mem (Γ.inv_mem (u h).property) γ.property)
    rwa [map_mul,map_inv,mul_inv_eq_one] at h1
  let χ : ↥(Γ ⊔ Z : Subgroup G) →* ℂˣ :=
    { toFun := fun h => ω (v h)
      map_one' := (compute 1 1 1 (by simp)).trans (map_one ω)
      map_mul' := by
        intro a b
        rw [← map_mul]
        apply compute _ (u a * u b)
        simp only [Subgroup.coe_mul]
        rw [hv a,hv b,mul_assoc,← mul_assoc (v a).val,
          ← Subgroup.mem_center_iff.mp (hz (v a).property) (u b).val]
        group }
  refine ⟨χ,compute,?_⟩
  intro ψ hp
  exact MonoidHom.ext (fun h => hp h (u h) (v h) (hv h))

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The component has trivial rational left action and the prescribed central character.
The latter survives in every occurring quotient. -/
theorem centralSubquotient (hz : Z ≤ Subgroup.center G)
    (χ : ↥(Γ ⊔ Z : Subgroup G) →* ℂˣ)
    (hc : ∀ (h : ↥(Γ ⊔ Z : Subgroup G)) (γ : Γ) (z : Z),
        h.val = γ.val * z.val → χ h = ω z) :
    (∀ f : Forms (Γ ⊔ Z) χ, ∀ γ : Γ, ∀ g, f.val (γ.val*g) = f.val g) ∧
    ∀ (P : Type) [AddCommGroup P] [Module ℂ P] (π : Representation ℂ G P),
      Occurs (act (Γ ⊔ Z) χ) π → ∀ z : Z, ∀ x : P, π z.val x = (ω z).val • x := by
  constructor
  · intro f γ g
    let h : ↥(Γ ⊔ Z : Subgroup G) := ⟨γ.val,show γ.val ∈ Γ ⊔ Z from
      (le_sup_left : Γ ≤ Γ ⊔ Z) γ.property⟩
    have hf := f.property.1 h g
    rw [hc h γ 1 (by simp [h]),map_one,Units.val_one,one_mul] at hf
    exact hf
  intro P _ _ π ho z x
  obtain ⟨B,_,q,hq,he⟩ := ho.1
  obtain ⟨y,rfl⟩ := hq x
  have hact (f : Forms (Γ ⊔ Z) χ) : act (Γ ⊔ Z) χ z.val f = (ω z).val • f := by
    let h : ↥(Γ ⊔ Z : Subgroup G) := ⟨z.val,(le_sup_right : Z ≤ Γ ⊔ Z) z.property⟩
    refine Subtype.ext (funext fun g => ?_)
    rw [eval_act,Subgroup.mem_center_iff.mp (hz z.property) g]
    have hf := f.property.1 h g
    rw [hc h 1 z (by simp [h])] at hf
    exact hf
  rw [← he z.val y ((ω z).val • y) (hact _).symm,map_smul]

end
end LiuCentral
#print axioms LiuCentral.centralExtension
#print axioms LiuCentral.centralSubquotient
