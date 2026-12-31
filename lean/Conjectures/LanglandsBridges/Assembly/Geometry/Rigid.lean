import Conjectures.LanglandsBridges.Assembly.Geometry.DominatedRoot
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace LiuRoot
variable {X Y S T : Scheme.{0}}

/-- Equality of two lifts to a finite étale scheme can be checked on a
marking when the geometric fibers of the test family are connected.
There is no properness assumption on this family. -/
theorem pointed_rigid (p : Y ⟶ X) [IsFinite p] [Etale p]
    (f : T ⟶ S) (b : S ⟶ T) (hb : b ≫ f = 𝟙 S) (hc : ConnectedFibers f)
    (u v : T ⟶ Y) (e : u ≫ p = v ≫ p) (h : b ≫ u = b ≫ v) : u = v := by
  let d := pullback.lift u v e
  have hd : b ≫ d = (b ≫ u) ≫ pullback.diagonal p := by
    apply pullback.hom_ext
    · simp [d]
    · simpa [d] using h.symm
  have H : IsClopen (Set.range (pullback.diagonal p)) :=
    ⟨(pullback.diagonal p).isClosedEmbedding.isClosed_range,
      (pullback.diagonal p).isOpenEmbedding.isOpen_range⟩
  have sub : Set.range d ⊆ Set.range (pullback.diagonal p) := by
    rintro _ ⟨x,rfl⟩
    let K := AlgebraicClosure (T.residueField x)
    let k : Spec (.of K) ⟶ T :=
      Spec.map (CommRingCat.ofHom (algebraMap (T.residueField x) K)) ≫ T.fromSpecResidueField x
    have hk : k default = x := by unfold k; rw [Scheme.Hom.comp_apply,Scheme.fromSpecResidueField_apply]
    let s := k ≫ f
    let a := pullback.lift k (𝟙 _) (by simp [s] : k ≫ f = 𝟙 _ ≫ s)
    let c := pullback.lift (s ≫ b) (𝟙 _) (by simp [hb] : (s ≫ b) ≫ f = 𝟙 _ ≫ s)
    let l := pullback.fst f s ≫ d
    have m : c ≫ l = (s ≫ b ≫ u) ≫ pullback.diagonal p := by
      rw [show c ≫ l = (s ≫ b) ≫ d by simp [l,c],Category.assoc,hd]
      simp
    have hm : l (c default) ∈ Set.range (pullback.diagonal p) := by
      rw [← Scheme.Hom.comp_apply,m,Scheme.Hom.comp_apply]
      exact ⟨_,rfl⟩
    have := hc K s
    have hall := (H.preimage l.continuous).eq_univ ⟨c default,hm⟩
    have ha : l (a default) ∈ Set.range (pullback.diagonal p) :=
      show a default ∈ l ⁻¹' Set.range (pullback.diagonal p) from hall.symm ▸ Set.mem_univ _
    rw [← Scheme.Hom.comp_apply,show a ≫ l = k ≫ d by simp [a,l],Scheme.Hom.comp_apply,hk] at ha
    exact ha
  have hl := IsOpenImmersion.lift_fac _ _ sub
  calc
    u = d ≫ pullback.fst p p := by simp [d]
    _ = d ≫ pullback.snd p p := by rw [← hl,Category.assoc,Category.assoc,
      pullback.diagonal_fst,pullback.diagonal_snd]
    _ = v := by simp [d]

theorem root_rigid {I : Type} {U : I → X.Opens} {D : Square U}
    {q : T ⟶ X} (f : T ⟶ S) (b : S ⟶ T) (hb : b ≫ f = 𝟙 S) (hc : ConnectedFibers f)
    (u v : Root D q) (h : ∀ i, b.app _ (u.x i) = b.app _ (v.x i)) : u = v := by
  obtain ⟨Y,p,x,hfin,het,uni⟩ := represent D
  obtain ⟨a,ha,_⟩ := uni _ _ u
  obtain ⟨c,hc',_⟩ := uni _ _ v
  have eq : pull u b = pull v b := root_ext h
  have ea := ha.trans (pull_over u b)
  rw [eq] at ea
  have em := (uni _ _ (pull v b)).unique ea (hc'.trans (pull_over v b))
  obtain rfl := pointed_rigid p f b hb hc a c (ha.1.trans hc'.1.symm) em
  exact over_eq ha hc'
end LiuRoot
#print axioms LiuRoot.root_rigid
