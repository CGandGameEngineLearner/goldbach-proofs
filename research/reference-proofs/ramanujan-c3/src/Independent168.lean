import Diagonal168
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

variable [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N]
  (μ : Measure N) [μ.IsHaarMeasure]

variable {W : Type} [Group W] {P : WeylAction r W} {C : A.Chamber P}
  (T : C.Tests) (D : A.Representatives P C)

include T in
theorem off_coeff (a b : D.reps) (hne : b ≠ a) (ht : T.height b.val ≤ T.height a.val)
    (f : (SatTorus r → ℂ) →ₗ[ℂ] ℂ)
    (hf : ∀ t, f (powerFn t) = if t = a.val then 1 else 0) :
    f (A.sphericalMap μ (A.charFn ho hc b.val)) = 0 := by
  rw [A.sum_formula,map_sum]
  apply Finset.sum_eq_zero
  intro q hq
  have hn : A.degree q ≠ a.val := by
    intro he
    obtain h | h := T.descend b.val q ((A.cosets_iff ho hc _ _).mp hq)
    · rw [he] at h
      exact hne (D.unique a b _ h).1.symm
    · rw [he] at h
      exact (not_lt_of_ge ht) h
  rw [map_smul,map_smul,hf,ite_eq_right hn,smul_zero,smul_zero]
#print axioms off_coeff

include T in
theorem char_independent : LinearIndependent ℂ
    (fun a : D.reps => A.sphericalMap μ (A.charFn ho hc a.val)) := by
  apply linearIndependent_iff.mpr
  intro l hl
  by_contra hn
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image l.support (fun i : D.reps => T.height i.val)
    (Finsupp.support_nonempty_iff.mpr hn)
  obtain ⟨f,hf⟩ := coefficient_exists a.val
  have e := congrArg f hl
  rw [map_zero,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,
    Finset.sum_eq_single_of_mem a ha] at e
  · rw [map_smul,smul_eq_mul] at e
    exact (mul_ne_zero (Finsupp.mem_support_iff.mp ha) (A.diagonal_coeff ho hc μ T D a f hf)) e
  · intro b hb hne
    rw [map_smul,A.off_coeff ho hc μ T D a b hne (hmax b hb) f hf,smul_zero]
#print axioms char_independent
