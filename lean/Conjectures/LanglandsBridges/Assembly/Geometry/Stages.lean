import Conjectures.LanglandsBridges.Assembly.Geometry.ProperRoot
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace LiuRoot
variable {S X Y : Scheme.{0}} {I : Type} {U : I → X.Opens} {D : Square U}
variable (j : Y ⟶ X) (E : Square (fun i => j ⁻¹ᵁ U i))
    (ha : ∀ i, E.a i = j.app _ (D.a i))
    (hd : ∀ i k, E.d i k = j.app _ (D.d i k))

include ha hd in
theorem restrict_root (y : Root D (𝟙 X)) :
    ∃ v : Root E (𝟙 Y), ∀ i, v.x i = j.app _ (y.x i) := by
  let t := pull y j
  refine ⟨⟨fun i => t.x i, fun i => ?_, fun i k => ?_⟩, fun _ => rfl⟩
  · rw [ha]
    exact t.sq i
  · rw [hd]
    exact t.glue i k

include ha hd in
theorem stage_compatibility (f : Y ⟶ S) [IsProper f] (b : S ⟶ Y) (hb : b ≫ f = 𝟙 S)
    (w : Root E b) (a : S ⟶ Spec (.of ℂ))
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      IsReduced (pullback f s) ∧ ConnectedSpace ↥(pullback f s) ∧
        TrivialFrame E (pullback.fst f s))
    (y : Root D (𝟙 X)) (hy : ∀ i, (b ≫ j).app _ (y.x i) = w.x i)
    (x : Root E (𝟙 Y)) (hx : Over x b w) :
    ∀ i, x.x i = j.app _ (y.x i) := by
  obtain ⟨v,hv⟩ := restrict_root j E ha hd y
  have e : Over v b w := by
    refine ⟨Category.comp_id _, fun i => ?_⟩
    rw [hv]
    exact heq_of_eq (hy i)
  rw [(proper_root f b hb w a h).unique hx e]
  exact hv
end LiuRoot
#print axioms LiuRoot.stage_compatibility
