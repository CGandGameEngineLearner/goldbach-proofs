import RankOneConsequence165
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

section
variable {𝕜 : Type} [NormedField 𝕜] [IsUltrametricDist 𝕜] {d : ℕ}
theorem sum_bound (f : Fin d → 𝕜) {R : ℝ} (hp : 0 ≤ R) (h : ∀ i, ‖f i‖ ≤ R) :
    ‖∑ i, f i‖ ≤ R := by
  suffices ∀ s : Finset (Fin d), ‖∑ i ∈ s, f i‖ ≤ R from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i) ih)

theorem entries_mul {B C : Matrix (Fin d) (Fin d) 𝕜} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hb : ∀ i j, ‖B i j‖ ≤ s) (hc : ∀ i j, ‖C i j‖ ≤ t) :
    ∀ i j, ‖(B*C) i j‖ ≤ s*t := by
  intro i j
  rw [Matrix.mul_apply]
  apply sum_bound _ (mul_nonneg hs ht)
  intro k
  rw [norm_mul]
  exact mul_le_mul (hb i k) (hc k j) (norm_nonneg _) hs
end

structure Gauge where
  𝕜 : Type
  [norm : NormedField 𝕜]
  [ultra : IsUltrametricDist 𝕜]
  d : ℕ
  pos : 0 < d
  ρ : G →* Matrix (Fin d) (Fin d) 𝕜
  integral : ∀ k ∈ A.K, ∀ i j, ‖ρ k i j‖ ≤ 1
  unip : ∀ n i, ρ (A.inc n) i i = 1
  q : ℝ
  large : 1 < q
  wt : Fin d → Lattice r →+ ℤ
  shift : A.Z →* Multiplicative ℤ
  diag : Lattice r → A.Z → Fin d → 𝕜
  tor : ∀ a (z : A.Z), ρ (A.t a * z.val) = Matrix.diagonal (diag a z)
  size : ∀ a z i, ‖diag a z i‖ = q ^ (wt i a + (shift z).toAdd)

#print axioms entries_mul
