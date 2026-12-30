import Character167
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

variable [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N]
  (μ : Measure N) [μ.IsHaarMeasure] {W : Type} [Fintype W] [Group W] (P : WeylAction r W)
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {R : A.bi → End ℂ H}

def SatakeAction (R : A.bi → End ℂ H) : Prop :=
  ∃ Φ : P.fixedRing →ₐ[ℂ] End ℂ H, ∀ b, ∃ g : P.fixedRing,
    g.val.val = A.sphericalMap μ b ∧ Φ g = R b

omit [Fintype W] in
theorem satake_commute (h : A.SatakeAction μ P R) (b c : A.bi) : Commute (R b) (R c) := by
  obtain ⟨Φ,hΦ⟩ := h
  obtain ⟨g,_,hg⟩ := hΦ b
  obtain ⟨k,_,hk⟩ := hΦ c
  rw [← hg,← hk]
  exact (Commute.all g k).map Φ

theorem eigen_point (hm : P.MonomialAction)
    (ht : P.Triangular (LinearMap.range (A.sphericalMap μ))) (h : A.SatakeAction μ P R)
    (v : H) (he : ∀ b, ∃ z : ℂ, R b v = z • v) :
    ∃ y, ∀ b, R b v = A.sphericalMap μ b y • v := by
  by_cases hv : v = 0
  · exact ⟨1,fun b => by simp [hv]⟩
  obtain ⟨Φ,hΦ⟩ := h
  have hl (f : P.fixedRing) : ∃ z : ℂ, Φ f v = z • v := by
    obtain ⟨b,hb⟩ := P.cover_fixed ht f
    obtain ⟨g,hg,hg'⟩ := hΦ b
    have hgf : g = f := Subtype.ext (Subtype.ext (hg.trans hb))
    rw [← hgf,hg']
    exact he b
  obtain ⟨l,hl'⟩ := eigen_character (B := ↥P.fixedRing) (E := H) Φ hv hl
  obtain ⟨y,hy⟩ := P.eval_fixed hm l
  refine ⟨y,fun b => ?_⟩
  obtain ⟨g,hg,hg'⟩ := hΦ b
  rw [← hg',hl',hy,hg]
#print axioms eigen_point
#print axioms satake_commute
