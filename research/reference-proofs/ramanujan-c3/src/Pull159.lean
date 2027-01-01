import Tags159
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

variable {G : Type} [Group G] {F : Horosphere r N}

namespace Iw
variable (A : Iw F G)

variable [TopologicalSpace G] [IsTopologicalGroup G]
  (ho : IsOpen (A.K : Set G)) (hc : IsCompact (A.K : Set G))

include ho hc in
theorem label (g : G) : ∃ (s : Finset G) (b : F.Index → ↥s),
    Function.Injective (fun q => (b q,A.idx (A.base q*g))) := by
  obtain ⟨s,hs⟩ := A.tags ho hc g
  have h (q : F.Index) : ∃ b : ↥s, A.idx (A.base (A.idx (A.base q*g))*b.val*g⁻¹) = q := by
    obtain ⟨k,hk⟩ := A.normal (A.base q*g)
    obtain ⟨b,hb,he⟩ := hs k k.property
    exact ⟨⟨b,hb⟩,A.recover g q b _ k hk he⟩
  choose b hb using h
  refine ⟨s,b,?_⟩
  exact Function.LeftInverse.injective (g := fun p : ↥s × F.Index =>
    A.idx (A.base p.2*p.1.val*g⁻¹)) hb

include ho hc in
theorem pull_mem (g : G) (v : CountingSpace F.Index) :
    Memℓp (fun q => A.eval v (A.base q*g)) 2 := by
  obtain ⟨s,b,hb⟩ := A.label ho hc g
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hs : Summable (fun p : ↥s × F.Index => ‖v.val p.2‖ ^ (2 : ℝ≥0∞).toReal) :=
    (summable_prod_of_nonneg (fun _ => by positivity)).mpr
      ⟨fun _ => (memℓp_gen_iff hp).mp v.property,(hasSum_fintype _).summable⟩
  apply (memℓp_gen_iff hp).mpr
  simpa only [Function.comp_def,eval,norm_mul,A.unit,one_mul] using hs.comp_injective hb

#print axioms pull_mem
