import PacketConsequence156
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

structure Contraction (N : Type) [Group N] [TopologicalSpace N] where
  U : Subgroup N
  op : IsOpen (U : Set N)
  cmp : IsCompact (U : Set N)
  T : N ≃ₜ* N
  stable : ∀ g ∈ U, T g ∈ U
  tend : ∀ g, Tendsto (fun k : ℕ => T^[k] g) atTop (𝓝 1)

namespace Contraction
variable (D : Contraction N)

def level : ℕ → Subgroup N
  | 0 => D.U
  | k+1 => (level k).comap D.T.toMulEquiv.toMonoidHom

theorem mem (k : ℕ) (g : N) : g ∈ D.level k ↔ D.T^[k] g ∈ D.U := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih => exact ih (D.T g)

theorem opened (k : ℕ) : IsOpen (D.level k : Set N) := by
  induction k with
  | zero => exact D.op
  | succ k ih => exact ih.preimage D.T.continuous

theorem compact (k : ℕ) : IsCompact (D.level k : Set N) := by
  induction k with
  | zero => exact D.cmp
  | succ k ih => exact D.T.toHomeomorph.isCompact_preimage.mpr ih

theorem increasing : Monotone (fun k => (D.level k : Set N)) := by
  apply monotone_nat_of_le_succ
  intro k g hg
  rw [SetLike.mem_coe,D.mem,Function.iterate_succ_apply']
  exact D.stable _ ((D.mem k g).mp hg)

theorem covers (S : Set N) (hs : IsCompact S) :
    ∀ᶠ k in atTop, S ⊆ (D.level k : Set N) := by
  have h : S ⊆ ⋃ k, (D.level k : Set N) := by
    intro g _
    obtain ⟨k,hk⟩ := ((D.tend g).eventually (D.op.eventually_mem D.U.one_mem)).exists
    exact mem_iUnion.mpr ⟨k,(D.mem k g).mpr hk⟩
  obtain ⟨k,hk⟩ := hs.elim_directed_cover _ D.opened h D.increasing.directed_le
  filter_upwards [eventually_ge_atTop k] with m hm
  exact hk.trans (D.increasing hm)

#print axioms covers
#print axioms compact
