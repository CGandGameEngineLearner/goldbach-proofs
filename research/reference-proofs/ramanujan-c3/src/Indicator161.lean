import Double161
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

def cosets (a : Lattice r) := (A.finite_double ho hc a).toFinset

theorem cosets_iff (a : Lattice r) (q : G ⧸ A.K) :
    q ∈ A.cosets ho hc a ↔ q ∈ A.double a := Set.Finite.mem_toFinset _

def charFn (a : Lattice r) : A.bi := by
  let s := A.cosets ho hc a
  let b : G ⧸ A.K →₀ ℂ := Finsupp.onFinset s (fun q => if q ∈ s then 1 else 0)
    (by intro q h;by_contra hn;simp [hn] at h)
  refine ⟨b,?_⟩
  intro k hk q
  have e : k • q ∈ s ↔ q ∈ s := by
    unfold s
    rw [A.cosets_iff,A.cosets_iff]
    exact ⟨fun h => by simpa using A.double_move a (A.K.inv_mem hk) h,A.double_move a hk⟩
  change (if k • q ∈ s then (1:ℂ) else 0) = if q ∈ s then 1 else 0
  simp only [e]

theorem char_apply (a : Lattice r) (q : G ⧸ A.K) :
    (A.charFn ho hc a).val q = if q ∈ A.cosets ho hc a then 1 else 0 := rfl

theorem char_support (a : Lattice r) :
    (A.charFn ho hc a).val.support = A.cosets ho hc a := by
  ext q
  rw [Finsupp.mem_support_iff,A.char_apply]
  split <;> simp_all

#print axioms char_support
