import Conjectures.LanglandsBridges.Assembly.Geometry.CanonicalRoot
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace LiuRoot
variable {S X Y : Scheme.{0}} {I : Type} {U : I → X.Opens} {D : Square U}

def ConnectedFibers (g : Y ⟶ S) : Prop :=
  ∀ (K : Type) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ S),
    PreconnectedSpace ↥(pullback g s)

theorem unique_marked (f : X ⟶ S) [IsProper f] (b : S ⟶ X) (hb : b ≫ f = 𝟙 S)
    (z : Root D b) (hf : ConnectedFibers f)
    (x : Root D (𝟙 X)) (hx : Over x b z) :
    ∃! y : Root D (𝟙 X), Over y b z := by
  apply extend_root f b z (proper_descent f b hb)
  intro K _ _ s
  refine ⟨hf K s,?_⟩
  intro t ht _
  have ex (T : Scheme.{0}) (u : T ⟶ X) : ∃ v : Root D u, Over x u v := by
    let v : Root D u := ⟨fun i => (pull x u).x i, fun i => (pull x u).sq i,
      fun i j => (pull x u).glue i j⟩
    exact ⟨v,Category.comp_id _,fun _ => HEq.rfl⟩
  obtain ⟨v,hv⟩ := ex _ (pullback.fst f s)
  have e := hx.trans (pull_over z s)
  have e' : Over x (t ≫ pullback.fst f s) (pull z s) := by rw [ht]; exact e
  refine ⟨v,ht,fun i => ?_⟩
  have hvi : (pullback.fst f s).app _ (x.x i) = v.x i := eq_of_heq (hv.2 i)
  rw [← hvi]
  exact e'.2 i

theorem dominated_root (j : Y ⟶ X) (E : Square (fun i => j ⁻¹ᵁ U i))
    (ha : ∀ i, E.a i = j.app _ (D.a i))
    (hd : ∀ i k, E.d i k = j.app _ (D.d i k))
    (f : X ⟶ S) [IsProper f] (g : Y ⟶ S) [IsProper g]
    (b : S ⟶ Y) (hb : b ≫ g = 𝟙 S) (hj : j ≫ f = g)
    (z : Root D (b ≫ j)) (w : Root E b) (hw : ∀ i, z.x i = w.x i)
    (a : S ⟶ Spec (.of ℂ)) (hf : BigFibers f) (hg : ConnectedFibers g) :
    (∃! v : Root E (𝟙 Y), Over v b w) ∧
    ∀ v : Root E (𝟙 Y), Over v b w →
      ∀ i, v.x i = j.app _ ((canonicalRoot f (b ≫ j) (by rw [Category.assoc,hj,hb]) z a hf).x i) := by
  have h : (b ≫ j) ≫ f = 𝟙 S := by rw [Category.assoc,hj,hb]
  let y := canonicalRoot f (b ≫ j) h z a hf
  obtain ⟨v,hv⟩ := restrict_root j E ha hd y
  have he : Over v b w := by
    refine ⟨Category.comp_id _,fun i => ?_⟩
    rw [hv]
    exact ((proper_big_cell f _ h z a hf).choose_spec.1.2 i).trans (heq_of_eq (hw i))
  have u := unique_marked g b hb w hg v he
  refine ⟨u,fun v' hv' => ?_⟩
  rw [u.unique hv' he]
  exact hv
end LiuRoot
#print axioms LiuRoot.dominated_root
