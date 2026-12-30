import Isolate161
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
variable (A : Iw F G) [TopologicalSpace G] [IsTopologicalGroup G]
  (ho : IsOpen (A.K : Set G)) (hc : IsCompact (A.K : Set G))

variable [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N]
  (μ : Measure N) [μ.IsHaarMeasure] {W : Type} [Fintype W] [Group W] (P : WeylAction r W)

def CartanBound : Prop :=
  ∃ ht : Lattice r → ℕ, ∀ a, ∀ q ∈ A.double a,
    (A.twist q • P.orbitSum (A.degree q) = P.orbitSum a) ∨ ht (A.degree q) < ht a

def Symmetric : Prop :=
  ∀ a w x, A.sphericalMap μ (A.charFn ho hc a) (P.act w x) =
    A.sphericalMap μ (A.charFn ho hc a) x

theorem triangular (h : A.CartanBound P) (hs : A.Symmetric ho hc μ P) :
    P.Triangular (LinearMap.range (A.sphericalMap μ)) := by
  obtain ⟨ht,htop⟩ := h
  refine ⟨ht,?_⟩
  intro a
  let b := fun q => A.twist q • P.orbitSum (A.degree q)
  have hv : ∃ q ∈ A.cosets ho hc a, b q = P.orbitSum a := by
    refine ⟨↑(A.t a),(A.cosets_iff ho hc _ _).mpr ⟨1,A.K.one_mem,by simp⟩,?_⟩
    unfold b
    rw [(A.lead a).1,(A.lead a).2,one_smul]
  have hb : ∀ q ∈ A.cosets ho hc a, b q = P.orbitSum a ∨ b q ∈ P.lower ht a := by
    intro q hq
    rcases htop a q ((A.cosets_iff ho hc a q).mp hq) with he|hl
    · exact Or.inl he
    · exact Or.inr ((P.lower ht a).smul_mem _ (Submodule.subset_span ⟨A.degree q,hl,rfl⟩))
  obtain ⟨c,f,hc',hf,he⟩ := isolate_top _ _ b _ _ (A.mass_pos μ) hv hb
  refine ⟨c,f,hc',hf,?_⟩
  have eq : P.total (A.sphericalMap μ (A.charFn ho hc a)) =
      (Fintype.card W : ℂ) • A.sphericalMap μ (A.charFn ho hc a) := by
    funext x
    change (∑ w, A.sphericalMap μ (A.charFn ho hc a) (P.act w x)) = _
    simp [hs a]
  rw [he]
  refine ⟨(Fintype.card W : ℂ) • A.charFn ho hc a,?_⟩
  rw [map_smul,← eq,A.sum_formula,map_sum]
  exact Finset.sum_congr rfl fun q _ => by rw [map_smul,map_smul];rfl

#print axioms triangular
