import Exhaust156
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N] [MeasurableSpace N]

variable [TopologicalSpace N]
structure Expansion (C : Chart r N Q E) (s : Finset I) (U : I → End ℂ E) (d : I → ℂ) where
  J : Type
  t : Finset J
  u : I → J → Lattice r
  b : I → J → Lattice r → N
  c : I → J → Q → ℂ
  w : I → J → ℂ
  value : ∀ i ∈ s, d i = ∑ j ∈ t, w i j
  weight : ∀ i ∈ s, ∀ j ∈ t, ∀ q, c i j q * C.amp (C.step (u i j) (b i j) q) = w i j * C.amp q
  act : ∀ i ∈ s, ∀ v q, C.read (U i v) q =
    ∑ j ∈ t, c i j q * C.read v (C.step (u i j) (b i j) q)

namespace Expansion
variable {C : Chart r N Q E} {s : Finset I} {U : I → End ℂ E} {d : I → ℂ}
  (D : Expansion C s U d)

omit [TopologicalSpace N] in
theorem bounded : ∃ B : ℕ, ∀ i ∈ s, ∀ j ∈ D.t, D.u i j ∈ cube r B := by
  suffices h : ∀ᶠ B in atTop, ∀ i ∈ s, ∀ j ∈ D.t, D.u i j ∈ cube r B from h.exists
  simp only [eventually_all_finset,cube_mem,eventually_all]
  intro i _ j _ a
  filter_upwards [eventually_ge_atTop (D.u i j a).natAbs] with B hB
  omega

theorem shift (X : Exhaust C) (m : ℕ) :
    ∀ᶠ k in atTop, ∀ i ∈ s,
      (∀ j ∈ D.t, C.Fits (X.H k) (moveCube r m (D.u i j))) ∧
      U i (C.packet (X.H k) (cube r m)) =
        ∑ j ∈ D.t, D.w i j • C.packet (X.H k) (moveCube r m (D.u i j)) := by
  apply (eventually_all_finset s).mpr
  intro i hi
  have h : ∀ᶠ k in atTop, ∀ j ∈ D.t, C.Fits (X.H k) (moveCube r m (D.u i j)) ∧
      ∀ a ∈ moveCube r m (D.u i j), D.b i j a ∈ X.H k :=
    (eventually_all_finset D.t).mpr fun j _ => (X.fits _).and (X.contains _ _)
  filter_upwards [h,X.fits (cube r m)] with k hk hf
  refine ⟨fun j hj => (hk j hj).1,C.inj ?_⟩
  funext q
  rw [D.act i hi,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
  exact C.read_shift (X.H k) hf (hk j hj).1 (hk j hj).2 _ _ (D.weight i hi j hj) q

#print axioms bounded
#print axioms shift
