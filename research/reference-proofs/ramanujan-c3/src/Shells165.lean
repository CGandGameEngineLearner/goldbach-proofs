import Geometric165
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

variable {X : Type} [MeasurableSpace X] (ν : Measure X)

structure Shells (f : X → ℂ) (c z : ℂ) where
  cell : ℕ → Set X
  meas : ∀ n, MeasurableSet (cell n)
  sep : Pairwise (fun i j => Disjoint (cell i) (cell j))
  cover : (⋃ n, cell n) = univ
  finite : ∀ n, ν (cell n) ≠ ∞
  value : ℕ → ℂ
  read : ∀ n, EqOn f (fun _ => value n) (cell n)
  mass : ∀ n, (ν.real (cell n) : ℂ) * value n = shellMass c z n

theorem shells_integral {f : X → ℂ} {c z : ℂ} (S : Shells ν f c z)
    (hc : ‖1-c‖ ≤ 1) (hz : ‖z‖ < 1) :
    Integrable f ν ∧ (∫ x, f x ∂ν) ≠ 0 := by
  have hi (n) : IntegrableOn f (S.cell n) ν :=
    (integrableOn_congr_fun (S.read n) (S.meas n)).mpr (integrableOn_const (S.finite n))
  have he (n) : (∫ x in S.cell n, ‖f x‖ ∂ν) = ‖shellMass c z n‖ := by
    have h : EqOn (fun x => ‖f x‖) (fun _ => ‖S.value n‖) (S.cell n) :=
      fun x hx => congrArg norm (S.read n hx)
    rw [setIntegral_congr_fun (S.meas n) h,setIntegral_const,← S.mass,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg measureReal_nonneg,smul_eq_mul]
  have ht : IntegrableOn f (⋃ n, S.cell n) ν := by
    apply integrableOn_iUnion_of_summable_integral_norm hi
    exact (shell_series c z hz).summable.norm.congr (fun n => (he n).symm)
  have hp := integral_iUnion S.meas S.sep ht
  rw [S.cover,integrableOn_univ] at ht
  rw [S.cover,setIntegral_univ] at hp
  refine ⟨ht,?_⟩
  rw [hp]
  apply ne_of_eq_of_ne _ (shell_nonzero c z hc hz)
  apply tsum_congr
  intro n
  rw [setIntegral_congr_fun (S.meas n) (S.read n),setIntegral_const,Complex.real_smul,S.mass]
#print axioms shells_integral
