import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.RepAuto.GL2PrincipalSeries
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.RepAuto.BlockLocal
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Normed
open MeasureTheory Measure
open scoped ENNReal Pointwise

/-! Shells of the actual local field, with unit lattice of mass one. -/
noncomputable section
open Matrix ValuativeRel IsNonarchimedeanLocalField WithZero
namespace LFInfra.RepAuto.RankOne

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

variable (F) in
def lattice : TopologicalSpace.PositiveCompacts F where
  carrier := 𝒪[F]
  isCompact' := isCompact_closedBall F 1
  interior_nonempty' := by
    rw [(Valuation.isOpen_integer (v := valuation F)).interior_eq]
    exact ⟨0, zero_mem _⟩

variable (F) in
def ball (j : ℕ) : Set F := {x | v F x ≤ exp (j : ℤ)}

def depth (x : F) : ℕ := (v F x).log.toNat

variable (F) in
def shell (j : ℕ) : Set F := {x | depth x = j}

lemma mem_ball (x : F) (j : ℕ) : x ∈ ball F j ↔ depth x ≤ j := by
  change v F x ≤ exp (j : ℤ) ↔ (v F x).log.toNat ≤ j
  by_cases h : v F x = 0
  · simp [h]
  rw [← log_le_iff_le_exp h]
  omega

lemma shell_zero : shell F 0 = (𝒪[F] : Set F) := by
  ext x
  change depth x = 0 ↔ x ∈ 𝒪[F]
  rw [← Nat.le_zero, ← mem_ball, ← integral_iff]
  simp [ball]

lemma shell_succ (j : ℕ) : shell F (j + 1) = ball F (j + 1) \ ball F j := by
  ext x
  rw [Set.mem_sdiff, mem_ball, mem_ball]
  change depth x = _ ↔ _
  omega

lemma shell_value {x : F} {j : ℕ} (hx : x ∈ shell F (j + 1)) :
    v F x = exp (↑(j + 1 : ℕ) : ℤ) := by
  change (v F x).log.toNat = j + 1 at hx
  have hn : v F x ≠ 0 := by intro h; simp [h] at hx
  rw [← exp_log hn, show (v F x).log = (↑(j + 1 : ℕ) : ℤ) by omega]

lemma cover_shells : (⋃ j, shell F j) = Set.univ :=
  Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨depth x, rfl⟩

lemma disjoint_shells : Pairwise (Function.onFun Disjoint (shell F)) :=
  fun _ _ hij => Set.disjoint_left.mpr fun _ hi hj => hij (Eq.trans (Eq.symm hi) hj)

lemma ball_lattice (p : Uniformizer F) (j : ℕ) :
    ball F j = (p.unit⁻¹ ^ j) • (𝒪[F] : Set F) := by
  rw [BlockLocal.smul_integers]
  ext x
  change v F x ≤ exp (j : ℤ) ↔ valuation F x ≤ valuation F (↑(p.unit⁻¹ ^ j) : F)
  have h : v F (↑(p.unit⁻¹ ^ j) : F) = exp (j : ℤ) := by
    rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, map_pow, map_inv₀,
      p.value, inv_exp, neg_neg, ← exp_nsmul, nsmul_eq_mul, mul_one]
  rw [← h]
  exact (valueGroupWithZeroIsoInt F).toOrderIso.le_iff_le

variable [MeasurableSpace F] [BorelSpace F]

variable (F) in
abbrev dx := addHaarMeasure (lattice F)

lemma vol_lattice : dx F (𝒪[F] : Set F) = 1 := addHaarMeasure_self (K₀ := lattice F)

lemma ball_measurable (j : ℕ) : MeasurableSet (ball F j) := by
  rw [ball_lattice (uniformizer F)]
  exact ((Valuation.isOpen_integer (v := valuation F)).smul _).measurableSet

lemma shell_measurable (j : ℕ) : MeasurableSet (shell F j) := by
  cases j with
  | zero => rw [shell_zero]; exact Valuation.isOpen_integer.measurableSet
  | succ j => rw [shell_succ]; exact (ball_measurable _).diff (ball_measurable _)

lemma vol_ball (j : ℕ) : dx F (ball F j) = (q F : ℝ≥0∞) ^ j := by
  let p := uniformizer F
  rw [ball_lattice p, ← distribHaarChar_mul, vol_lattice, mul_one, map_pow,
    map_inv, BlockLocal.haar_uniformizer p.unit p.value, inv_inv, ENNReal.coe_pow,
    ENNReal.coe_natCast]

lemma vol_shell (j : ℕ) : (dx F).real (shell F (j + 1)) =
    (1 - (q F : ℝ)⁻¹) * (q F : ℝ) ^ (j + 1) := by
  have h : ball F j ⊆ ball F (j + 1) := fun x hx =>
    (mem_ball x _).mpr (Nat.le_succ_of_le ((mem_ball x j).mp hx))
  rw [shell_succ, measureReal_sdiff h (ball_measurable _) (by rw [vol_ball]; finiteness)]
  simp only [measureReal_def, vol_ball, ENNReal.toReal_pow, ENNReal.toReal_natCast]
  have hq : (q F : ℝ) ≠ 0 := by exact_mod_cast (q_pos (F := F)).ne'
  rw [pow_succ]
  field_simp

end LFInfra.RepAuto.RankOne
