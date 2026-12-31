import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.RepAuto.GL2ShellMeasure

/-! The rank-one intertwining integral on the normalized spherical vector.
We use the Weyl representative swapping the two basis vectors. -/
noncomputable section
private lemma rzpow_neg (a : ℂˣ) (n : ℤ) : a ^ (-n) = (a ^ n)⁻¹ := zpow_neg a n
private lemma rinv_pow (a : ℂ) (n : ℕ) : a⁻¹ ^ n = (a ^ n)⁻¹ := inv_pow a n
open Matrix ValuativeRel IsNonarchimedeanLocalField WithZero
namespace LFInfra.RepAuto.RankOne

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

open MeasureTheory
open scoped ENNReal

variable (z₁ z₂ : ℂˣ)

def ratio : ℂ := (z₁ : ℂ) / z₂

def integrand (x : F) : ℂ := (spherical F z₁ z₂).val (swap F * upper x)

lemma integrand_zero {x : F} (hx : x ∈ shell F 0) : integrand z₁ z₂ x = 1 := by
  rw [shell_zero] at hx
  have h := (K F).mul_mem swap_K (upper_K (⟨x, hx⟩ : 𝒪[F]))
  have he := phi_K z₁ z₂ 1 _ h
  rw [one_mul, phi_one] at he
  exact he

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma triangularize {x : F} (hx : x ≠ 0) :
    (swap F * upper x * shear x⁻¹).val = !![-x⁻¹, 1; 0, x] := by
  change ((!![0, 1; 1, 0] : Mat F) * !![1, x; 0, 1] * !![1, 0; -x⁻¹, 1]) = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hx]

lemma weight_shell {x : F} {n : ℕ} (h : v F x = exp (n : ℤ)) :
    (weight z₁ z₂ (-x⁻¹) x : ℂ) = (q F : ℂ)⁻¹ ^ n * ratio z₁ z₂ ^ n := by
  unfold weight
  rw [Valuation.map_neg, map_inv₀, h, inv_exp, log_exp, log_exp, neg_neg,
    zpow_natCast, rzpow_neg, zpow_natCast, Units.val_mul,
    Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    Units.val_mul, Units.val_div_eq_div_val, ← rinv_pow, ← mul_pow, ← mul_pow, ← sqrtQ_sq]
  unfold ratio
  congr 1
  field_simp

theorem integrand_shell {x : F} {j : ℕ} (hx : x ∈ shell F (j + 1)) :
    integrand z₁ z₂ x = (q F : ℂ)⁻¹ ^ (j + 1) * ratio z₁ z₂ ^ (j + 1) := by
  have hv := shell_value hx
  have hn : x ≠ 0 := by intro h; rw [h, map_zero] at hv; exact exp_ne_zero hv.symm
  have hi : x⁻¹ ∈ 𝒪[F] := by
    rw [← integral_iff, map_inv₀, hv, inv_exp, ← exp_zero (M := ℤ), exp_le_exp]
    omega
  change phi z₁ z₂ (swap F * upper x) = _
  rw [← phi_K z₁ z₂ _ _ (shear_K hi),
    phi_triangular _ _ _ (by rw [triangularize hn]; rfl), triangularize hn]
  exact weight_shell _ _ hv

def radial (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (j : ℕ) : ℂ := (q F : ℂ)⁻¹ ^ j * ratio z₁ z₂ ^ j

lemma radial_eq (j : ℕ) :
    Set.EqOn (integrand z₁ z₂) (fun _ => radial z₁ z₂ F j) (shell F j) := by
  intro x hx
  cases j with
  | zero => simp [integrand_zero _ _ hx, radial]
  | succ j => exact integrand_shell _ _ hx


variable [MeasurableSpace F] [BorelSpace F]

lemma finite_shell (j : ℕ) : dx F (shell F j) ≠ ∞ := by
  have h : shell F j ⊆ ball F j := fun x hx => (mem_ball x j).mpr (le_of_eq hx)
  exact ne_top_of_le_ne_top (by rw [vol_ball]; finiteness) (measure_mono h)

lemma shell_integral (j : ℕ) :
    ∫ x in shell F j, integrand z₁ z₂ x ∂(dx F) =
    (dx F).real (shell F j) • radial z₁ z₂ F j := by
  rw [setIntegral_congr_fun (shell_measurable _) (radial_eq _ _ _), setIntegral_const]

lemma shell_integral_succ (j : ℕ) :
    ∫ x in shell F (j + 1), integrand z₁ z₂ x ∂(dx F) =
    (1 - (q F : ℂ)⁻¹) * ratio z₁ z₂ ^ (j + 1) := by
  rw [shell_integral, vol_shell, Complex.real_smul, radial]
  push_cast
  have hq : (q F : ℂ) ≠ 0 := by exact_mod_cast (q_pos (F := F)).ne'
  rw [rinv_pow]
  field_simp

lemma summable_shell (hz : ‖ratio z₁ z₂‖ < 1) :
    Summable fun j => ∫ x in shell F j, integrand z₁ z₂ x ∂(dx F) := by
  rw [← summable_nat_add_iff 1]
  simp_rw [shell_integral_succ]
  have hs : Summable fun j : ℕ => ratio z₁ z₂ ^ (j + 1) :=
    (summable_nat_add_iff (f := fun j => ratio z₁ z₂ ^ j) 1).mpr
      (summable_geometric_of_norm_lt_one hz)
  exact hs.mul_left _

theorem intertwining_integrable (hz : ‖ratio z₁ z₂‖ < 1) :
    Integrable (integrand z₁ z₂) (dx F) := by
  rw [← integrableOn_univ, ← cover_shells]
  apply integrableOn_iUnion_of_summable_integral_norm
  · intro j
    exact (integrableOn_const (finite_shell j)).congr_fun (radial_eq _ _ j).symm
      (shell_measurable j)
  · apply (summable_shell (F := F) z₁ z₂ hz).norm.congr
    intro j
    have he : Set.EqOn (fun x => ‖integrand z₁ z₂ x‖)
        (fun _ => ‖radial z₁ z₂ F j‖) (shell F j) :=
      fun _ hx => congrArg norm (radial_eq _ _ j hx)
    rw [shell_integral, norm_smul, Real.norm_of_nonneg measureReal_nonneg,
      setIntegral_congr_fun (shell_measurable j) he, setIntegral_const, smul_eq_mul]

theorem intertwining_sum (hz : ‖ratio z₁ z₂‖ < 1) :
    (∫ x : F, integrand z₁ z₂ x ∂(dx F)) =
      1 + (1 - (q F : ℂ)⁻¹) * ∑' j : ℕ, ratio z₁ z₂ ^ (j + 1) := by
  have hi : IntegrableOn (integrand z₁ z₂) (⋃ j, shell F j) (dx F) := by
    rw [cover_shells, integrableOn_univ]
    exact intertwining_integrable _ _ hz
  rw [← setIntegral_univ, ← cover_shells, integral_iUnion shell_measurable disjoint_shells hi,
    (summable_shell _ _ hz).tsum_eq_zero_add]
  have hs := (summable_nat_add_iff (f := fun j => ratio z₁ z₂ ^ j) 1).mpr
    (summable_geometric_of_norm_lt_one hz)
  simp_rw [shell_integral_succ, hs.tsum_mul_left]
  rw [shell_integral, shell_zero, measureReal_def, vol_lattice]
  simp [radial]

lemma geometric (z a : ℂ) (hz : ‖z‖ < 1) :
    1 + (1 - a) * ∑' j : ℕ, z ^ (j + 1) = (1 - a * z) / (1 - z) := by
  have hn : 1 - z ≠ 0 := sub_ne_zero.mpr (by intro h; rw [← h, norm_one] at hz; exact lt_irrefl _ hz)
  have h := (summable_geometric_of_norm_lt_one hz).tsum_eq_zero_add
  rw [tsum_geometric_of_norm_lt_one hz, pow_zero] at h
  rw [eq_sub_iff_add_eq'.mpr h.symm]
  field_simp
  ring

/-- Gindikin–Karpelevich factor at the identity, for z = z₁/z₂. -/
theorem gindikin_karpelevich (hz : ‖ratio z₁ z₂‖ < 1) :
    (∫ x : F, (spherical F z₁ z₂).val (swap F * upper x) ∂(dx F)) =
      (1 - (q F : ℂ)⁻¹ * ratio z₁ z₂) / (1 - ratio z₁ z₂) :=
  (intertwining_sum z₁ z₂ hz).trans (geometric _ _ hz)

end LFInfra.RepAuto.RankOne
