import Factor168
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
  (μ : Measure N) [μ.IsHaarMeasure] [LocallyCompactSpace N]

variable {W : Type} [Fintype W] [Group W] (P : WeylAction r W)
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {R : A.bi → End ℂ H}

theorem build_action (h : F.Laws) (hr : A.KernelLaws R)
    (ht : P.Triangular (LinearMap.range (A.sphericalMap μ)))
    (hs : ∀ b w x, A.sphericalMap μ b (P.act w x) = A.sphericalMap μ b x)
    (L : (SatTorus r → ℂ) →ₗ[ℂ] End ℂ H) (hl : ∀ b, L (A.sphericalMap μ b) = R b) :
    A.SatakeAction μ P R := by
  have h₁ : L 1 = 1 := by rw [← A.spherical_one μ h,hl,hr.one]
  have h₂ (u v : P.fixedRing) : L (u.val.val * v.val.val) = L u.val.val * L v.val.val := by
    obtain ⟨b,hb⟩ := P.cover_fixed ht u
    obtain ⟨c,hc⟩ := P.cover_fixed ht v
    rw [← hb,← hc,← A.spherical_mul μ h,hl,hl,hl,hr.mul]
  let Φ : P.fixedRing →ₐ[ℂ] End ℂ H :=
    { toFun := fun u => L u.val.val
      map_zero' := map_zero L
      map_one' := h₁
      map_add' := fun u v => map_add L u.val.val v.val.val
      map_mul' := h₂
      commutes' := fun c => by
        change L (algebraMap ℂ (SatTorus r → ℂ) c) = algebraMap ℂ (End ℂ H) c
        rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,map_smul,h₁] }
  refine ⟨Φ,fun b => ?_⟩
  exact ⟨⟨⟨_,A.satake_laurent μ b⟩,hs b⟩,rfl,hl b⟩
#print axioms build_action
