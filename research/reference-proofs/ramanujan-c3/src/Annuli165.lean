import Radial165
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

variable {X : Type} [MeasurableSpace X] (ν : Measure X) (p : X → G)
variable (R : A.Radial μ ν p)

def annuli (h : F.Laws) (x : SatTorus r) :
    Shells ν (fun t => A.sectionValue μ x (p t)) (1-(R.q : ℂ)⁻¹) (R.ratio x) where
  cell := R.cell
  meas := R.meas
  sep := R.sep
  cover := R.cover
  finite := R.finite
  value n := ((R.q : ℂ)⁻¹ * R.ratio x)^n
  read n _ ht := A.radial_read μ ν p R h x n _ ht
  mass n := by
    rw [R.vol,shellMass]
    by_cases hn : n = 0
    · simp [hn]
    have hq : (R.q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans R.large).ne'
    rw [ite_eq_right hn,ite_eq_right hn,zero_add,Complex.ofReal_mul,Complex.ofReal_sub,
      Complex.ofReal_one,Complex.ofReal_inv,Complex.ofReal_pow,mul_pow,mul_assoc,
      ← mul_assoc ((R.q : ℂ)^n),← mul_pow,mul_inv_cancel₀ hq,one_pow,one_mul]
#print axioms annuli
