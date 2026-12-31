import Conjectures.LanglandsBridges.Assembly.StabAssembly
namespace V1Assembly.TraceRoute

theorem periodConjugator {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (T S Δ : Subgroup H) (a : H) (ha : a ∈ Δ)
    (eq : ∀ t : H, t ∈ T ↔ a⁻¹ * t * a ∈ S) :
    ∃ p : ↥T →* ↥S, Continuous p ∧ Function.Surjective p ∧
      (∀ l ∈ Δ.comap T.subtype, p l ∈ Δ.comap S.subtype) ∧
      ∀ t, (p t).val = a⁻¹ * t.val * a := by
  let p : ↥T →* ↥S := {
    toFun := fun t => ⟨a⁻¹ * t.val * a, (eq t.val).mp t.property⟩
    map_one' := by apply Subtype.ext; simp
    map_mul' := by
      intro x y
      apply Subtype.ext
      change a⁻¹ * (x.val * y.val) * a = a⁻¹ * x.val * a * (a⁻¹ * y.val * a)
      group }
  refine ⟨p,?_,?_,?_,fun _ => rfl⟩
  · exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  · intro s
    have h : a⁻¹ * (a * s.val * a⁻¹) * a = s.val := by group
    refine ⟨⟨a * s.val * a⁻¹,(eq _).mpr ?_⟩,Subtype.ext h⟩
    rw [h]
    exact s.property
  · intro l hl
    exact Δ.mul_mem (Δ.mul_mem (Δ.inv_mem ha) (show l.val ∈ Δ from hl)) ha

#print axioms periodConjugator
end V1Assembly.TraceRoute
