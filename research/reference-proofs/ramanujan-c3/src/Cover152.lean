import SelectionConsequence151
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

abbrev ModCenter (G : Type) [Group G] := G ⧸ Subgroup.center G

def cosetPatch (K : Subgroup G) (a : G) : Set (ModCenter G) :=
  (fun g : G => (↑g : ModCenter G)) '' {g | a⁻¹*g ∈ K}

def window (K : Subgroup G) (s : Finset G) : Set (ModCenter G) := ⋃ a ∈ s, cosetPatch K a

theorem patch_open (ho : IsOpen (K : Set G)) (a : G) : IsOpen (cosetPatch K a) :=
  QuotientGroup.isOpenMap_coe (N := Subgroup.center G) _ (ho.preimage (continuous_const.mul continuous_id))

theorem cover_compact (ho : IsOpen (K : Set G)) (S : Set (ModCenter G)) (hc : IsCompact S) :
    ∃ s : Finset G, S ⊆ window K s := by
  refine hc.elim_finite_subcover (cosetPatch K) (patch_open ho) ?_
  intro q _
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  exact mem_iUnion.mpr ⟨g,g,by change g⁻¹*g ∈ K; simp,rfl⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem window_shift {s : Finset G} {g a : G} (ha : a ∈ K) :
    (↑g : ModCenter G) ∈ window K s → (↑(g*a) : ModCenter G) ∈ window K s := by
  simp only [window,mem_iUnion,cosetPatch,mem_image,mem_ofPred_eq]
  rintro ⟨b,hb,y,hy,e⟩
  refine ⟨b,hb,y*a,by rw [← mul_assoc];exact K.mul_mem hy ha,?_⟩
  change (↑y : ModCenter G) * (↑a : ModCenter G) = (↑g : ModCenter G) * ↑a
  rw [e]

#print axioms cover_compact
#print axioms window_shift
