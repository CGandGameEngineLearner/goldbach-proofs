import Contract165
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

variable [TopologicalSpace G] [IsTopologicalGroup G]
  (ho : IsOpen (A.K : Set G)) (hc : IsCompact (A.K : Set G))

variable {W : Type} [Group W] (P : WeylAction r W)

def RootIntegral (w : W) : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
    (ν : Measure X) (p : X → G), Continuous p ∧ Nonempty (A.Radial μ ν p) ∧
    ∀ x n a, Nonempty (A.Shift μ ν p x (P.act w x) n a)

def RankOneCharts : Prop :=
  ∃ S : Set W, Subgroup.closure S = ⊤ ∧ ∀ w ∈ S, A.RootIntegral μ P w

include ho hc in
theorem root_symmetry (h : F.Laws) (hm : P.MonomialAction) (w : W)
    (hr : A.RootIntegral μ P w) (b : A.bi) :
    ∀ x, A.sphericalMap μ b (P.act w x) = A.sphericalMap μ b x := by
  obtain ⟨X,_,_,_,ν,p,hp,⟨R⟩,hs⟩ := hr
  obtain ⟨d,hd⟩ := exists_modular μ h
  have hl := A.satake_laurent μ b
  apply translated_identity (P.pull_laurent hm w hl) hl d
  intro u hu
  have hz := A.radial_contract μ ν p R hd u hu
  have hq : ‖1 - (1 - (R.q : ℂ)⁻¹)‖ ≤ 1 := by
    rw [sub_sub_cancel,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg (zero_lt_one.trans R.large).le]
    exact (inv_lt_one_of_one_lt₀ R.large).le
  have he := A.compare_transform μ ho hc ν p h hp (d*u) _ (hs (d*u)) hq hz
    (A.annuli μ ν p R h (d*u)) (A.fromBatch (fun _ : Unit => b)) ()
  rw [A.batch_transform] at he
  exact he
#print axioms root_symmetry
