import Hecke159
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

variable (D : A.Kernel I J)
theorem formula (i : I) (v : CountingSpace F.Index) (g : G) :
    A.eval (A.operator ho hc D i v) g =
    ∑ j ∈ D.t, D.c i j * A.eval v (g * D.g i j) := by
  obtain ⟨k,hk⟩ := A.normal g
  let z := (A.parts g).z
  let p := A.base (A.idx g)
  rw [eval,A.operator_read,← A.leftK D i v _ k,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have e : g * D.g i j = p * (k.val * D.g i j) * z.val * (1 : A.K).val := by
    change _ = _ * z.val * (1 : G)
    rw [mul_one,mul_assoc p,A.comm z,← mul_assoc,← mul_assoc]
    exact congrArg (fun a => a * D.g i j) hk
  rw [e,A.cov]
  exact mul_left_comm _ _ _

variable [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N]
  (μ : Measure N) [μ.IsHaarMeasure] [LocallyCompactSpace N]

def satake (i : I) := ∑ j ∈ D.t, D.c i j * (A.χ (A.parts (D.g i j)).z : ℂ) *
  F.factor μ (A.parts (D.g i j)).a

def spherical (s : Finset I) :
    F.SphericalSum μ s (A.operator ho hc D) (A.satake D μ) where
  J := J
  t := D.t
  u := fun i j => (A.parts (D.g i j)).a
  n := fun i j => (A.parts (D.g i j)).n
  c := fun i j => D.c i j * (A.χ (A.parts (D.g i j)).z : ℂ)
  value _ _ := rfl
  act := by
    intro i _ v q
    rw [A.operator_read]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc]
    exact congrArg (D.c i j * ·) (A.pull_read ho hc (D.g i j) v q)

#print axioms formula
#print axioms spherical
