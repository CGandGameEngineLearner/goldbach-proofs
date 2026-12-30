import Dominant158
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

variable {k : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k]

structure Disc (k : Type) [Field k] [TopologicalSpace k] where
  O : Subring k
  op : IsOpen (O : Set k)
  cmp : IsCompact (O : Set k)
  p : k
  nonzero : p ≠ 0
  integral : p ∈ O
  decay : Tendsto (fun n : ℕ => p ^ n) atTop (𝓝 0)

namespace Disc
variable (D : Disc k)
omit [IsTopologicalRing k] in
theorem positive_mem {d : ℤ} (hd : 0 < d) : D.p ^ d ∈ D.O := by
  rw [← Int.toNat_of_nonneg hd.le,zpow_natCast]
  exact D.O.pow_mem D.integral _

theorem positive_tend {d : ℤ} (hd : 0 < d) (x : k) :
    Tendsto (fun n : ℕ => (D.p ^ d)^n * x) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => d.toNat * n) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => Nat.le_mul_of_pos_left _ (by omega)) tendsto_id
  have ht := (D.decay.comp h).mul_const x
  have e : D.p ^ d = D.p ^ d.toNat := by rw [← zpow_natCast,Int.toNat_of_nonneg hd.le]
  rw [e]
  simpa only [Function.comp_def,pow_mul,zero_mul] using ht

#print axioms positive_mem
#print axioms positive_tend
