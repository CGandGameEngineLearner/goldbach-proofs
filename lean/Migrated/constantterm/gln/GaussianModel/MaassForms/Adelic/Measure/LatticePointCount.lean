-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.Adelic.Measure.SiegelReduction

noncomputable section
namespace Maass.Adelic
open Filter Topology Set
open scoped MatrixGroups Pointwise
attribute [-simp] Padic.eq_padicNorm
variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Set (G ℓ)}

namespace AdelicHaarMeasure
variable {γ δ : RationalGLUnitDet ℓ} {r s : ℕ}

def Within (r : ℕ) (γ : RationalGLUnitDet ℓ) : Prop := ∀ i j, ‖(γ.1 i j : ℚ_[ℓ])‖ ≤ ℓ ^ r

theorem Within.inv (h : Within r γ) : Within r γ⁻¹ := by
  have := mem_rationalGLUnitDet.1 γ.2
  simp_all [Within, Matrix.inv_def, Matrix.adjugate_fin_two]

theorem Within.mul (a : Within r γ) (b : Within s δ) : Within (r + s) (γ * δ) := fun i j => by
  rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Rat.cast_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
  rw [Rat.cast_mul, norm_mul, pow_add]; gcongr; exacts [a i k, b k j]

def coeff (i j k l : Fin 2) (γ : RationalGLUnitDet ℓ) : ℚ := γ.1 i j * γ⁻¹.1 k l

theorem Within.norm_coeff (h : Within r γ) (i j k l) : ‖(coeff i j k l γ : ℚ_[ℓ])‖ ≤ (ℓ ^ r) ^ 2 := by
  rw [coeff, Rat.cast_mul, norm_mul, sq]; gcongr; exacts [h i j, h.inv k l]

def seen (Y : ℝ) (γ : RationalGLUnitDet ℓ) : G ℓ := real (dilation Y) * rat γ * (real (dilation Y))⁻¹

theorem exists_coeff (i j k l : Fin 2) : ∃ f : G ℓ → 𝔸 ℓ, Continuous f ∧ ∀ Y > 0, ∀ γ,
    f (seen Y γ) = (Y ^ i.1 / Y ^ j.1 * (Y ^ k.1 / Y ^ l.1) * coeff i j k l γ, algebraMap ℚ _ (coeff i j k l γ)) := by
  have : Function.FactorsThrough (fun m : AdelicGLRationalDet ℓ => m.1.1 i j * m⁻¹.1.1 k l) cls := fun a b h => by
    obtain ⟨z, e⟩ := cls_eq_cls.1 h
    have : a⁻¹.1.1 = z • b⁻¹.1.1 := Units.inv_eq_of_mul_eq_one_right (by rw [Matrix.mul_smul, ← Matrix.smul_mul, ← e]; exact b.1.mul_inv)
    simp only [this, e, Matrix.smul_apply, smul_eq_mul]; ring
  obtain ⟨f, e⟩ := (Function.factorsThrough_iff _).1 this
  refine ⟨f, isOpenQuotientMap_cls.continuous_comp_iff.1 (e ▸ ?_), fun Y p γ => ?_⟩
  · exact ((Units.continuous_val.matrix_elem i j).mul (Units.continuous_coe_inv.matrix_elem k l)).comp continuous_subtype_val
  let d : AdelicGLRationalDet ℓ := slToAdelicGL (pairSL (dilation Y, 1))
  have a γ (i j : Fin 2) : (d * rationalToAdelicGL γ * d⁻¹).1.1 i j = (Y ^ i.1 / Y ^ j.1 * γ.1 i j, algebraMap ℚ _ (γ.1 i j)) := by
    obtain ⟨t, n, y, e⟩ := exists_dilation p
    rw [show d⁻¹ = slToAdelicGL (pairSL (dilation Y, 1)⁻¹) by rw [map_inv, map_inv]]
    simp only [d, Subgroup.coe_mul, Units.val_mul, coe_slToAdelicGL, coe_pairSL, Prod.inv_mk, inv_one, Matrix.SpecialLinearGroup.coe_inv, e]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, y] <;> field
  rw [show seen Y γ = cls (d * rationalToAdelicGL γ * d⁻¹) from rfl, ← f.comp_apply, ← e]
  dsimp only
  rw [conj_inv, ← map_inv rationalToAdelicGL, a, a, coeff, map_mul, Rat.cast_mul, Prod.mk_mul_mk, mul_mul_mul_comm]

theorem exists_int_mul {q : ℚ} (a : ‖(q : ℚ_[ℓ])‖ ≤ (ℓ ^ r) ^ 2) (N : ℕ) (b : N * algebraMap ℚ (Af ℓ) q ∈ Zhat ℓ) : ∃ n : ℤ, (ℓ ^ r) ^ 2 * (N * q) = n := by
  refine exists_int (ℓ := ℓ) ?_ (by simpa using mul_mem (pow_mem (pow_mem (natCast_mem _ ℓ) r) 2) b)
  push_cast
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Padic.norm_p, inv_pow, inv_pow]
  exact inv_mul_le_one_of_le₀ ((mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ N)).trans a) (by positivity)

theorem corner_eq_zero (h : coeff 1 0 1 0 γ = 0) : γ.1 1 0 = 0 := by
  simpa [coeff, Matrix.inv_def, Matrix.adjugate_fin_two, γ.1.det_ne_zero] using h

theorem exists_triangular (h : IsCompact K) : ∃ c : ℝ, ∀ Y γ r, seen Y γ ∈ K → Within r γ → c * ℓ ^ r < Y → γ.1 1 0 = 0 := by
  obtain ⟨f, c, e⟩ := exists_coeff (ℓ := ℓ) 1 0 1 0
  obtain ⟨C, b⟩ := h.exists_bound_of_continuousOn c.fst.continuousOn
  obtain ⟨N, z, d⟩ := exists_box_subset (h.eventually_forall_of_forall_eventually (x₀ := 0) (P := fun x g => x * (f g).2 ∈ Zhat ℓ) fun g _ =>
    (continuous_fst.mul c.snd.snd').tendsto' (0, g) 0 (zero_mul _) (isOpen_Zhat.mem_nhds (zero_mem _)))
  refine ⟨√(C * N), fun Y γ r m w l => corner_eq_zero ?_⟩
  have p : 0 < Y := lt_of_le_of_lt (by positivity) l
  have b := b _ m
  have : 0 ≤ C := (norm_nonneg _).trans b
  obtain ⟨n, k⟩ := exists_int_mul (w.norm_coeff 1 0 1 0) N (by simpa [e Y p] using d self_mem_box _ m)
  have l := pow_lt_pow_left₀ l (by positivity) two_ne_zero
  rw [mul_pow, Real.sq_sqrt (by positivity)] at l
  have b : Y * Y * |(coeff 1 0 1 0 γ : ℝ)| ≤ C := by rw [Real.norm_eq_abs] at b; simpa [e Y p] using b
  have : |(n : ℝ)| < 1 := by
    rw [← Rat.cast_intCast, ← k]; push_cast; simp only [abs_mul, abs_pow, Nat.abs_cast]
    refine lt_of_mul_lt_mul_left ?_ (sq_nonneg Y)
    linarith [mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ (ℓ ^ r) ^ 2 * N by positivity)]
  obtain rfl := Int.abs_lt_one_iff.1 (mod_cast this : |n| < 1)
  simpa [NeZero.ne ℓ, show N ≠ 0 by rintro rfl; simp at z] using k

theorem exists_le_card : ∃ K : Set (G ℓ), IsCompact K ∧ ∀ g : G ℓ, ∃ s : Finset (Γv ℓ 0), alt g ≤ s.card ∧ ∀ γ ∈ s, g * γ * g⁻¹ ∈ K := by
  obtain ⟨K, c, h⟩ := exists_reduced (ℓ := ℓ)
  refine ⟨K * (real '' (upper '' Icc 0 1) * (U ℓ 1 : Set (G ℓ))) * K⁻¹,
    (c.mul (((isCompact_Icc.image continuous_upper).image continuous_real).mul isCompact_level)).mul c.inv, fun g => ?_⟩
  obtain ⟨k, m, δ, d, e⟩ := h g
  have p := alt_gt g
  generalize alt g = Y at e p
  refine ⟨(Finset.range ⌈Y⌉₊).map ⟨fun n : ℕ => ⟨_, mul_mem (mul_mem (inv_mem d) (int_mem_Γv (upper n))) d⟩, fun a b h => ?_⟩,
    by simpa using Nat.le_ceil Y, Finset.forall_mem_map.2 fun n l => ?_⟩
  · rw [Subtype.mk.injEq, mul_left_inj, mul_right_inj, ← mul_inv_eq_one, ← map_inv, ← map_inv, ← map_mul, ← map_mul, rat_eq_one] at h
    obtain ⟨q, h⟩ := h
    rw [coe_intSLToRationalGL] at h
    simpa [neg_add_eq_zero, eq_comm (a := b)] using congr($h 0 1)
  have l := (Nat.lt_ceil.1 (Finset.mem_range.1 l)).le
  refine ⟨_, mul_mem_mul m (mul_mem_mul ⟨_, ⟨n / Y, ⟨by positivity, (div_le_one p).2 l⟩, rfl⟩, rfl⟩ (int_mem_U (upper n))), _, inv_mem_inv.2 m, ?_⟩
  have : upper (n / Y) = dilation Y * (upper (n : ℤ)).map (Int.castRingHom ℝ) * (dilation Y)⁻¹ := by
    obtain ⟨t, z, y, e⟩ := exists_dilation p
    rw [eq_mul_inv_iff_mul_eq, map_upper]
    ext i j; simp only [Matrix.SpecialLinearGroup.coe_mul, e]
    fin_cases i <;> fin_cases j <;> simp [y]; field
  change _ * k⁻¹ = g * (δ⁻¹ * rat (intSLToRationalGL (upper n)) * δ) * g⁻¹
  rw [this, map_mul, mul_assoc (real _), (commute_real_fin _ _).eq, rat_int, e, map_mul, map_inv]; group

end AdelicHaarMeasure
open AdelicHaarMeasure

end Maass.Adelic
