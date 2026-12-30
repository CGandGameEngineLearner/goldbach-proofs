import Coefficient168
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

variable {W : Type} [Group W] (P : WeylAction r W)

structure Representatives (C : A.Chamber P) where
  reps : Set (Lattice r)
  cover : ∀ q : G ⧸ A.K, ∃ (a : reps) (z : A.Z), z.val⁻¹ • q ∈ A.double a.val
  unique : ∀ a b : reps, ∀ z, C.rep a.val z = C.rep b.val 1 → a = b ∧ A.χ z = 1


variable [TopologicalSpace G] [IsTopologicalGroup G]
  (ho : IsOpen (A.K : Set G)) (hc : IsCompact (A.K : Set G))

variable [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N]
  (μ : Measure N) [μ.IsHaarMeasure]

variable {P : WeylAction r W} {C : A.Chamber P}
  (T : C.Tests) (D : A.Representatives P C)

include T in
theorem diagonal_coeff (a : D.reps) (f : (SatTorus r → ℂ) →ₗ[ℂ] ℂ)
    (hf : ∀ b, f (powerFn b) = if b = a.val then 1 else 0) :
    f (A.sphericalMap μ (A.charFn ho hc a.val)) ≠ 0 := by
  let s := (A.cosets ho hc a.val).filter (fun q => A.degree q = a.val)
  have hi : (↑(A.t a.val) : G ⧸ A.K) ∈ s := Finset.mem_filter.mpr
    ⟨(A.cosets_iff ho hc _ _).mpr ⟨1,A.K.one_mem,by simp⟩,(A.lead _).1⟩
  have hp : 0 < ∑ q ∈ s, A.mass μ q :=
    Finset.sum_pos (fun q _ => A.mass_pos μ q) ⟨_,hi⟩
  apply ne_of_eq_of_ne _ (Complex.ofReal_ne_zero.mpr hp.ne')
  rw [A.sum_formula,map_sum,Complex.ofReal_sum]
  unfold s
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q hq
  rw [map_smul,map_smul,hf,smul_eq_mul,smul_eq_mul]
  by_cases he : A.degree q = a.val
  · obtain h | h := T.descend a.val q ((A.cosets_iff ho hc _ _).mp hq)
    · rw [he] at h
      have hz := (D.unique a a _ h).2
      rw [twist,hz,Units.val_one,ite_eq_left he,ite_eq_left he,one_mul,mul_one]
    · rw [he] at h
      exact (lt_irrefl _ h).elim
  · simp [he]
#print axioms diagonal_coeff
