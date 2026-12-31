import Conjectures.LanglandsBridges.Assembly.Core.SourceSupport
import Conjectures.LanglandsBridges.Assembly.Core.SourceLift
import Conjectures.LanglandsBridges.RestrictedProductSimultaneousSphericalVector
open Conjectures.LanglandsBridges

namespace LiuSynthesis
variable {A X : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup X] [Module ℂ X]

theorem Occurs.liftCompact {G : Type} [Group G] [TopologicalSpace G]
    {ρ : Representation ℂ G A} {π : Representation ℂ G X} (h : Occurs ρ π)
    (smooth : ∀ y, IsLocallyConstant (fun g => ρ g y))
    (L : Subgroup G) (hc : IsCompact (L : Set G))
    (x : X) (hx : x ≠ 0) (hfix : ∀ g ∈ L, π g x = x) :
    ∃ y : A, y ≠ 0 ∧ (∀ g ∈ L, ρ g y = y) ∧
      ∀ a : MonoidAlgebra ℂ G, ρ.asAlgebraHom a y = 0 → π.asAlgebraHom a x = 0 := by
  obtain ⟨B,hB,q,sur,inter⟩ := h.1
  let σ := ρ.subrepresentation B (fun g _ hz => hB g _ hz)
  let cp : CompactSpace L := isCompact_iff_compactSpace.mp hc
  obtain ⟨v,hv⟩ := sur x
  have loc : IsLocallyConstant (fun g : L => σ g.val v) := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro g
    refine ⟨Subtype.val ⁻¹' {z | ρ z v.val = ρ g.val v.val},
      ((smooth v.val).isOpen_fiber _).preimage continuous_subtype_val,rfl,?_⟩
    intro a ha
    exact Subtype.ext ha
  obtain ⟨u,_,hu,fix,_⟩ := DanusCompactRestrictionLift L B X (σ.comp L.subtype)
    (π.comp L.subtype) q ⊤ v trivial (fun _ _ _ => trivial) loc
    (fun g w => inter g.val w _ rfl) (fun g => by rw [hv];exact hfix g.val g.property)
  have eq := hu.trans hv
  refine ⟨u.val,fun e => hx (by rw [← eq,show u = 0 from Subtype.ext e,map_zero]),?_,?_⟩
  · intro g hg
    exact congrArg Subtype.val (fix ⟨g,hg⟩)
  · intro a ha
    have aux (b : MonoidAlgebra ℂ G) : (σ.asAlgebraHom b u).val = ρ.asAlgebraHom b u.val ∧
        q (σ.asAlgebraHom b u) = π.asAlgebraHom b x := by
      apply b.induction_on
      · intro g
        simp only [Representation.asAlgebraHom_of]
        exact ⟨rfl,by rw [← eq];exact inter g u _ rfl⟩
      · rintro b c ⟨hb,eb⟩ ⟨hc',ec⟩
        simp [hb,eb,hc',ec]
      · rintro c b ⟨hb,eb⟩
        simp [hb,eb]
    rw [← (aux a).2,show σ.asAlgebraHom a u = 0 from Subtype.ext ((aux a).1.trans ha),map_zero]

variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))] [DecidableEq I]

omit [DecidableEq I] [∀ i, IsTopologicalGroup (G i)] [Fact (∀ i, IsOpen (K i : Set (G i)))] in
theorem compactGoodLevel (hK : ∀ i, IsCompact (K i : Set (G i))) (U : Set I) :
    IsCompact (level G K U : Set (Adeles G K)) := by
  classical
  let cp (i : I) : CompactSpace (K i) := isCompact_iff_compactSpace.mp (hK i)
  let E : (∀ i, K i) → Adeles G K :=
    RestrictedProduct.structureMap G (fun i => (K i : Set (G i))) Filter.cofinite
  have he : Continuous E := RestrictedProduct.isEmbedding_structureMap.continuous
  let p : (∀ i, K i) → (∀ i, K i) := fun u i => if i ∈ U then u i else 1
  have hp : Continuous p := by
    apply continuous_pi
    intro i
    by_cases h : i ∈ U
    · simpa [p,h] using (continuous_apply i : Continuous (fun u : ∀ i, K i => u i))
    · simp [p,h,continuous_const]
  have eq : Set.range (E ∘ p) = (level G K U : Set (Adeles G K)) := by
    ext a
    constructor
    · rintro ⟨u,rfl⟩
      refine ⟨fun i _ => (p u i).property,fun i hi => ?_⟩
      change (p u i).val = 1
      simp [p,hi]
    · intro ha
      have mem (i) : a i ∈ K i := by
        by_cases h : i ∈ U
        · exact ha.1 i h
        · rw [ha.2 i h]; exact (K i).one_mem
      refine ⟨fun i => ⟨a i,mem i⟩,?_⟩
      ext i
      change (p (fun j => ⟨a j,mem j⟩) i).val = a i
      by_cases hi : i ∈ U
      · simp [p,hi]
      · simp [p,hi,ha.2 i hi]
  rw [← eq]
  exact isCompact_range (he.comp hp)
end LiuSynthesis
#print axioms LiuSynthesis.Occurs.liftCompact
#print axioms LiuSynthesis.compactGoodLevel
