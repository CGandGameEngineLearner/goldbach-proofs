import Conjectures.LanglandsBridges.Assembly.Core.SourceLevel
open Conjectures.LanglandsBridges

namespace LiuSynthesis
variable {I A X : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup X] [Module ℂ X]
  (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))] [DecidableEq I]
  {ρ : Representation ℂ (Adeles G K) A} {π : Representation ℂ (Adeles G K) X}

def sourcePlaces (π : Representation ℂ (Adeles G K) X) : Set I :=
  {i | ∃ x : X, x ≠ 0 ∧ ∀ k ∈ K i, π (RestrictedProduct.mulSingle K i k) x = x}

omit [∀ i, IsTopologicalGroup (G i)] [Fact (∀ i, IsOpen (K i : Set (G i)))] in
theorem sourceCofinite (x : X) (hx : x ≠ 0)
    (smooth : IsLocallyConstant (fun g => π g x)) :
    ((sourcePlaces G K π)ᶜ).Finite := by
  let E : (∀ i, K i) → Adeles G K :=
    RestrictedProduct.structureMap G (fun i => (K i : Set (G i))) Filter.cofinite
  have hE : Continuous E := RestrictedProduct.isEmbedding_structureMap.continuous
  have hl := (smooth.comp_continuous hE).eventually_eq 1
  change {u : (∀ j, K j) | π (E u) x = π (E 1) x} ∈ nhds (1 : ∀ j, K j) at hl
  rw [show E 1 = 1 from rfl,map_one,nhds_pi] at hl
  obtain ⟨F,t,ht,hsub⟩ := Filter.mem_pi'.mp hl
  apply F.finite_toSet.subset
  intro i hi
  by_contra h
  apply hi
  refine ⟨x,hx,fun k hk => ?_⟩
  let a := RestrictedProduct.mulSingle K i k
  have mem (j : I) : a j ∈ K j := by
    by_cases e : j = i
    · subst j; simpa [a] using hk
    · simp [a,e]
  apply hsub (a := fun j => ⟨a j,mem j⟩)
  intro j hj
  have ne : j ≠ i := by rintro rfl;exact h hj
  change (⟨a j,mem j⟩ : K j) ∈ t j
  rw [show (⟨a j,mem j⟩ : K j) = (1 : ∀ j, K j) j from
    Subtype.ext (RestrictedProduct.mulSingle_eq_of_ne K k ne)]
  exact mem_of_mem_nhds (ht j)

theorem sourceJoint (h : Occurs ρ π) (simple : CyclicSimple π)
    (smooth : ∀ y, IsLocallyConstant (fun g => ρ g y))
    (hK : ∀ i, IsCompact (K i : Set (G i))) {x₀ : X} (hne : x₀ ≠ 0) :
    let U := sourcePlaces G K π
    (Uᶜ).Finite ∧ ∃ (x : X) (y : A), x ≠ 0 ∧ y ≠ 0 ∧
      (∀ a ∈ level G K U, π a x = x ∧ ρ a y = y) ∧
      ∀ a, ρ.asAlgebraHom a y = 0 → π.asAlgebraHom a x = 0 := by
  intro U
  let nt : Nontrivial X := ⟨x₀,0,hne⟩
  have hop : ∀ i, IsOpen (K i : Set (G i)) := Fact.out
  have eq := RestrictedProductSimultaneousSphericalVector I G K U X π
    (fun i => ⟨hop i,hK i⟩) h.2.1 simple
  rw [Subsingleton.elim (α := DecidableEq I)
    (fun i j => Classical.propDecidable (i = j)) (inferInstance : DecidableEq I)] at eq
  obtain ⟨x,hx,fix⟩ := eq.mp fun _ hi => hi
  obtain ⟨y,hy,fy,ker⟩ := h.liftCompact smooth _ (compactGoodLevel G K hK U) x hx
    (fun a ha => fix a ha.1 ha.2)
  exact ⟨sourceCofinite G K x₀ hne (h.2.1 x₀),x,y,hx,hy,
    fun a ha => ⟨fix a ha.1 ha.2,fy a ha⟩,ker⟩
end LiuSynthesis
#print axioms LiuSynthesis.sourceJoint
