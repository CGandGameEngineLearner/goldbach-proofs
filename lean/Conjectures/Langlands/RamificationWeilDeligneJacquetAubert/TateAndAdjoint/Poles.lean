
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.Hecke

/-! Normalization, ramification and the exact exceptional locus.
The variable u belongs to the punctured plane. -/
noncomputable section
open MeasureTheory
namespace LanglandsAutomorphic.TateAndAdjoint

namespace ShellPair
variable (P : ShellPair) {z a : ℂ} {δ : ℕ}

theorem meromorphic_family (z : ℂ) (δ : ℕ) :
    MeromorphicOn (fun x => P.Z (z * x ^ δ)) Set.univ :=
  fun x _ => P.meromorphic ((MeromorphicAt.const z x).mul ((MeromorphicAt.id x).pow δ))

theorem analytic_iff (hδ : δ ≠ 0) (ha : a ≠ 0) (hq : P.Q ≠ 1) (hz : z ≠ 0) :
    AnalyticAt ℂ (fun x => P.Z (z * x ^ δ)) a ↔
    (z * a ^ δ = 1 → P.A = 0) ∧ (P.Q * (z * a ^ δ) = 1 → P.B = 0) := by
  have hd := Nat.cast_ne_zero (R := ℂ) |>.mpr hδ
  constructor
  · intro h
    have e := SimplePart.regular h.continuousAt
    constructor
    · intro h₁
      have he := (P.ordinary_residue_one hδ ha hq h₁).unique e
      exact (mul_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right hd)).resolve_left ha
    · intro h₂
      have he := (P.ordinary_residue_norm hδ ha hq h₂).unique e
      exact (mul_eq_zero.mp ((div_eq_zero_iff.mp (neg_eq_zero.mp he)).resolve_right hd)).resolve_left ha
  rintro ⟨h₁,h₂⟩
  have hreg : AnalyticAt ℂ (fun x => P.regular (z * x ^ δ)) a :=
    (P.analytic_regular (mul_ne_zero hz (pow_ne_zero δ ha))).comp
      (f := fun x => z * x ^ δ) (by fun_prop)
  have hB : AnalyticAt ℂ (fun x => P.B / (1 - P.Q * (z * x ^ δ))) a := by
    by_cases h : P.Q * (z * a ^ δ) = 1
    · simp only [h₂ h, zero_div]
      exact analyticAt_const
    have hn : 1 - P.Q * (z * a ^ δ) ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    fun_prop (disch := assumption)
  have hA : AnalyticAt ℂ (fun x => P.A / (1 - z * x ^ δ)) a := by
    by_cases h : z * a ^ δ = 1
    · simp only [h₁ h, zero_div]
      exact analyticAt_const
    have hn : 1 - z * a ^ δ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    fun_prop (disch := assumption)
  exact (hreg.add hB).sub hA
end ShellPair

namespace DegreeModel
variable {F A K : Type*} [Field F] [CommRing A] [Algebra F A] [CommGroup K]
  [TopologicalSpace K] {D : AdelicData F A} (M : DegreeModel D K)

/-- A character on the split class group is determined by its kernel
restriction and one value. -/
def compactChar (χ : Multiplicative ℤ × K →* ℂˣ) : K →* ℂ :=
  (Units.coeHom ℂ).comp (χ.comp (MonoidHom.inr _ _))

omit [TopologicalSpace K] in
theorem character (χ : Multiplicative ℤ × K →* ℂˣ) (n : ℤ) (k : K) :
    (χ (Multiplicative.ofAdd n, k) : ℂ) =
      (χ (Multiplicative.ofAdd 1, 1) : ℂ) ^ n * compactChar χ k := by
  have eq : (Multiplicative.ofAdd n, k) =
      (Multiplicative.ofAdd (1 : ℤ), (1 : K)) ^ n * (1, k) := by
    simp [Prod.ext_iff]
    change n = n • (1 : ℤ)
    simp
  rw [eq, map_mul, map_zpow, Units.val_mul, Units.val_zpow_eq_zpow_val]
  rfl

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [IsFiniteMeasure μ] [μ.IsInvInvariant] (χ : K →* ℂ)
  (hχ : Continuous χ) {f : A → ℂ} (hf : f ∈ D.S)

theorem tate_residues (ht : ∀ k, χ k = 1) {z a : ℂ} (ha : a ≠ 0) :
    let Z := fun u => (M.shells μ χ hf hχ).Z (z * u ^ M.δ)
    let vol : ℂ := μ.real Set.univ
    (z * a ^ M.δ = 1 → SimplePart Z a (a * (f 0 * vol) / M.δ)) ∧
    (M.q ^ M.δ * (z * a ^ M.δ) = 1 →
      SimplePart Z a (-(a * (D.fourier f 0 * vol) / M.δ))) := by
  dsimp only
  rw [← mean_trivial μ χ ht]
  exact ⟨fun h => (M.shells μ χ hf hχ).ordinary_residue_one M.step ha M.Q_ne_one h,
    fun h => (M.shells μ χ hf hχ).ordinary_residue_norm M.step ha M.Q_ne_one h⟩

end DegreeModel
end LanglandsAutomorphic.TateAndAdjoint

