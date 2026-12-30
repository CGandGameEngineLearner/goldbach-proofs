import Transform162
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
  (μ : Measure N) [μ.IsHaarMeasure] [LocallyCompactSpace N] {W : Type} [Fintype W] [Group W] (P : WeylAction r W)


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def AdjointAction (U : A.bi → End ℂ H) :=
  ∀ b, ∃ c, A.AdjointPair ho hc b c ∧ ∀ v, ⟪U b v,v⟫_ℂ = ⟪v,U c v⟫_ℂ

theorem stable_of_block (hm : P.MonomialAction) (h : A.CartanBound P)
    (hs : A.Symmetric ho hc μ P) (hl : F.Laws) (x : SatTorus r)
    {U : A.bi → End ℂ H} (ha : A.AdjointAction ho hc U)
    {v : H} (hv : v ≠ 0) (he : ∀ b, U b v = A.sphericalMap μ b x • v) : P.Stable x := by
  apply A.stable_of_eval ho hc μ P hm h hs x
  intro b
  obtain ⟨c,hc',hb⟩ := ha b
  have e := hb v
  rw [he,he,inner_smul_left,inner_smul_right] at e
  have hk : star (A.sphericalMap μ b x) = A.sphericalMap μ c x :=
    mul_right_cancel₀ (inner_self_ne_zero.mpr hv) e
  rw [A.adjoint_transform ho hc μ hl b c hc' x] at hk
  exact star_injective hk.symm

#print axioms stable_of_block
