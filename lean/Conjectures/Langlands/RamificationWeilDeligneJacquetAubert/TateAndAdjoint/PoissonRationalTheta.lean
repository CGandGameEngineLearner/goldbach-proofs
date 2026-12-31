
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.PoissonRationalAdeles
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.Degree
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.RationalCurve

/-!
# Spherical theta and zeta on the rational function field

The restricted-product unit lattice gives the test function. Its theta sum
over k(t)ˣ is constant on each degree fibre, by the valuation bounds.
Consequently unfolding against any degree-zero measure of mass 1/(q-1)
gives exactly the rational curve zeta function.
-/

noncomputable section

namespace LanglandsAutomorphic.TateAndAdjoint.RationalCurve

open IsDedekindDomain WithZero MeasureTheory

variable {k : Type*} [Field k] [DecidableEq (RatFunc k)]

def spherical : Adeles k → ℂ := (adelicSet 0).indicator (fun _ => 1)

theorem translate_lattice (a : (Adeles k)ˣ) (x : Adeles k) :
    a.val * x ∈ adelicSet 0 ↔ x ∈ adelicSet (ideleDivisor a) := by
  have scale (r s : ℤᵐ⁰) (hr : r ≠ 0) : r * s ≤ exp (0 : ℤ) ↔ s ≤ exp (-log r) := by
    rw [exp_zero, exp_neg, exp_log hr, mul_comm, ← div_inv_eq_mul,
      div_le_iff₀ (inv_pos.mpr (lt_of_le_of_ne zero_le hr.symm)), one_mul]
  change ((∀ v : Place k, Valued.v (a.val.1 v * x.1 v) ≤ exp (0 : ℤ)) ∧
      Valued.v (a.val.2 * x.2) ≤ exp (0 : ℤ)) ↔ _
  simp only [adelicSet, Set.mem_ofPred_eq, map_mul, ideleDivisor, affine_apply,
    fun v => scale _ (Valued.v (x.1 v)) (finite_nonzero a v),
    scale _ (Valued.v x.2) (infinite_nonzero a)]

variable [Fintype k]

theorem spherical_theta (a : (Adeles k)ˣ) :
    theta (RatFunc k) spherical a =
      (Fintype.card k : ℂ) ^ ((ideleDegree a).toAdd + 1).toNat - 1 := by
  classical
  let P := {f : RatFunc k | algebraMap (RatFunc k) (Adeles k) f ∈ adelicSet (ideleDivisor a)}
  let g : RatFunc k → ℂ := P.indicator (fun _ => 1)
  let _ : Fintype P := Fintype.ofEquiv _ ((diagonalSections (ideleDivisor a)).trans
    (coefficients _).toEquiv).symm
  have hg : Summable g := summable_subtype_iff_indicator.mp (P.toFinite.summable _)
  have ht : (∑' x, g x) = (Fintype.card k : ℂ) ^ ((ideleDegree a).toAdd + 1).toNat := by
    change ∑' x, P.indicator (fun _ => (1 : ℂ)) x = _
    rw [← tsum_subtype, tsum_fintype]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card (α := P)]
    change (Nat.card {f : RatFunc k // algebraMap (RatFunc k) (Adeles k) f ∈
      adelicSet (ideleDivisor a)} : ℂ) = _
    rw [adelic_count, Nat.cast_pow]
    rfl
  have hz : g 0 = 1 := by
    apply Set.indicator_of_mem
    simp [P, adelicSet, le_of_lt exp_pos]
  rw [← ht, hg.tsum_eq_add_tsum_ite 0, hz, add_comm, add_sub_cancel_right]
  let g' (x : RatFunc k) := if x = 0 then 0 else g x
  have e : Function.Injective (fun x : (RatFunc k)ˣ => x.val) := Units.val_injective
  have hs : ∀ x ∈ Function.support g', x ∈ Set.range (fun x : (RatFunc k)ˣ => x.val) := by
    intro x hx
    have hn : x ≠ 0 := fun h => hx (by simp [g', h])
    exact ⟨Units.mk0 _ hn, rfl⟩
  rw [← e.tsum_eq (f := g') hs]
  apply tsum_congr
  intro x
  simp only [g', x.ne_zero, ↓reduceIte, g, P, spherical, Set.indicator_apply, Set.mem_ofPred_eq,
    translate_lattice]

omit [Fintype k] in
theorem lift_exists (n : ℤ) (c : (classDegree (k := k)).ker) :
    ∃ a : (Adeles k)ˣ, ideleDegree a = Multiplicative.ofAdd n ∧
      (QuotientGroup.mk a : IdeleClass k) =
        (QuotientGroup.mk (realize (k := k) (0, n)) : IdeleClass k) * c.val := by
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective c.val
  refine ⟨realize (0, n) * b, ?_, ?_⟩
  · have h : ideleDegree b = 1 := by
      change classDegree (QuotientGroup.mk b : IdeleClass k) = 1
      rw [hb]
      exact c.property
    rw [map_mul, h, mul_one]
    change Multiplicative.ofAdd (degree (ideleDivisor (realize _))) = _
    rw [ideleDivisor_realize]
    simp [degree, finiteDegree]
  · rw [← hb]
    rfl

def lift (n : ℤ) (c : (classDegree (k := k)).ker) : (Adeles k)ˣ :=
  (lift_exists n c).choose

variable [MeasurableSpace (classDegree (k := k)).ker]
  (μ : Measure (classDegree (k := k)).ker)

def sphericalCoefficient (n : ℤ) : ℂ :=
  ∫ c, theta (RatFunc k) spherical (lift n c) ∂μ

theorem coefficient_formula (n : ℤ) :
    sphericalCoefficient μ n =
      (μ.real Set.univ : ℂ) * ((Fintype.card k : ℂ) ^ (n + 1).toNat - 1) := by
  have he (c : (classDegree (k := k)).ker) : (ideleDegree (lift n c)).toAdd = n :=
    congrArg Multiplicative.toAdd (lift_exists n c).choose_spec.1
  simp only [sphericalCoefficient, spherical_theta, he, integral_const, Complex.real_smul]

theorem spherical_zeta {u : ℂ} (hu : ‖u‖ < 1) (hq : ‖(Fintype.card k : ℂ) * u‖ < 1)
    (hm : (μ.real Set.univ : ℂ) = 1 / ((Fintype.card k : ℂ) - 1)) :
    HasSum (fun n : ℤ => u ^ n * sphericalCoefficient μ n)
      (zeta (Fintype.card k) u) := by
  let q : ℂ := Fintype.card k
  have pos : HasSum (fun n : ℕ => u ^ (n : ℤ) * sphericalCoefficient μ n)
      (1 / (q - 1) * (q * (1 - q * u)⁻¹ - (1 - u)⁻¹)) := by
    refine ((((hasSum_geometric_of_norm_lt_one hq).mul_left q).sub
      (hasSum_geometric_of_norm_lt_one hu)).mul_left (1 / (q - 1))).congr_fun ?_
    intro n
    rw [coefficient_formula, hm, zpow_natCast, mul_pow,
      show ((n : ℤ) + 1).toNat = n + 1 by omega, pow_succ]
    unfold q
    ring
  have neg : HasSum (fun n : ℕ => u ^ (-(n : ℤ)) * sphericalCoefficient μ (-n))
      (sphericalCoefficient μ 0) := by
    convert hasSum_single (f := fun n : ℕ => u ^ (-(n : ℤ)) * sphericalCoefficient μ (-n))
      0 (fun n hn => ?_) using 1
    · simp
    · rw [coefficient_formula, show (-(n : ℤ) + 1).toNat = 0 by omega, pow_zero]
      ring
  have h := HasSum.of_nat_of_neg (f := fun n : ℤ => u ^ n * sphericalCoefficient μ n) pos neg
  convert h using 1
  have q1 : q - 1 ≠ 0 := sub_ne_zero.mpr (by
    unfold q
    exact_mod_cast (ne_of_gt (Fintype.one_lt_card (α := k))))
  have s₁ : 1 - u ≠ 0 := sub_ne_zero.mpr fun he => by rw [← he, norm_one] at hu; exact lt_irrefl _ hu
  have s₂ : 1 - q * u ≠ 0 := sub_ne_zero.mpr fun he => by
    change ‖q * u‖ < 1 at hq
    rw [← he, norm_one] at hq
    exact lt_irrefl _ hq
  rw [zpow_zero, one_mul, add_sub_cancel_right]
  change zeta q u = _
  unfold zeta
  rw [← div_eq_mul_inv, ← one_div (1 - u), div_sub_div _ _ s₂ s₁, div_mul_div_comm]
  rw [show q * (1 - u) - (1 - q * u) * 1 = q - 1 by ring, one_mul,
    mul_comm (1 - u)]
  field_simp

section
omit [MeasurableSpace (classDegree (k := k)).ker]

/-- The canonical lattice with mass q, i.e. the spherical dual in the
normalization determined by dt. -/
def dualSpherical (x : Adeles k) : ℂ :=
  Fintype.card k * spherical ((realize (canonical k)).val * x)

theorem dual_formula (x : Adeles k) : dualSpherical x =
    (Fintype.card k : ℂ) * (adelicSet (canonical k)).indicator (fun _ => 1) x := by
  classical
  simp only [dualSpherical, spherical, Set.indicator_apply, translate_lattice, ideleDivisor_realize]

theorem dual_theta (a : (Adeles k)ˣ) :
    theta (RatFunc k) dualSpherical a = (Fintype.card k : ℂ) *
      ((Fintype.card k : ℂ) ^ ((ideleDegree a).toAdd - 1).toNat - 1) := by
  have he : theta (RatFunc k) dualSpherical a = (Fintype.card k : ℂ) *
      theta (RatFunc k) spherical (realize (canonical k) * a) := by
    simp only [theta, dualSpherical, Units.val_mul, mul_assoc, tsum_mul_left]
  have h : (ideleDegree (realize (canonical k))).toAdd = -2 := by
    change degree (ideleDivisor (realize (canonical k))) = -2
    rw [ideleDivisor_realize]
    simp [degree, canonical, finiteDegree]
  rw [he, spherical_theta, map_mul]
  have hd : (ideleDegree (realize (canonical k)) * ideleDegree a).toAdd + 1 =
      (ideleDegree a).toAdd - 1 := by
    change (ideleDegree (realize (canonical k))).toAdd + (ideleDegree a).toAdd + 1 = _
    omega
  rw [hd]

/-- Direct Poisson check for the pair of valuation-ball indicators, including
the zero terms. This computation does not use the abstract Fourier package. -/
theorem spherical_poisson (a : (Adeles k)ˣ) :
    theta (RatFunc k) spherical a + 1 = (Fintype.card k : ℂ) ^ (ideleDegree a).toAdd *
      (theta (RatFunc k) dualSpherical a⁻¹ + Fintype.card k) := by
  let n := (ideleDegree a).toAdd
  let q := (Fintype.card k : ℂ)
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [spherical_theta, dual_theta, map_inv, sub_add_cancel]
  change q ^ (n + 1).toNat = q ^ n * (q * (q ^ (-n - 1).toNat - 1) + q)
  rw [mul_sub, mul_one, sub_add_cancel, ← mul_assoc, ← zpow_natCast, ← zpow_natCast,
    ← zpow_add_one₀ hq, ← zpow_add₀ hq]
  congr 1
  omega

end

theorem dual_coefficient (n : ℤ) :
    (∫ c, theta (RatFunc k) dualSpherical (lift n c) ∂μ) =
      (Fintype.card k : ℂ) * sphericalCoefficient μ (n - 2) := by
  have he (c : (classDegree (k := k)).ker) : (ideleDegree (lift n c)).toAdd = n :=
    congrArg Multiplicative.toAdd (lift_exists n c).choose_spec.1
  simp only [dual_theta, he, integral_const, Complex.real_smul, coefficient_formula,
    show n - 2 + 1 = n - 1 by omega]
  ring

theorem dual_spherical_zeta {u : ℂ} (hu : ‖u‖ < 1) (hq : ‖(Fintype.card k : ℂ) * u‖ < 1)
    (hu0 : u ≠ 0) (hm : (μ.real Set.univ : ℂ) = 1 / ((Fintype.card k : ℂ) - 1)) :
    HasSum (fun n : ℤ => u ^ n * ∫ c, theta (RatFunc k) dualSpherical (lift n c) ∂μ)
      (zeta (Fintype.card k) ((Fintype.card k : ℂ)⁻¹ * u⁻¹)) := by
  rw [functional_equation (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hu0]
  rw [← (Equiv.addRight (2 : ℤ)).hasSum_iff]
  refine ((spherical_zeta μ hu hq hm).mul_left ((Fintype.card k : ℂ) * u ^ 2)).congr_fun ?_
  intro n
  simp only [Function.comp_apply, Equiv.coe_addRight, dual_coefficient, add_sub_cancel_right,
    zpow_add₀ hu0, zpow_ofNat]
  ring

end LanglandsAutomorphic.TateAndAdjoint.RationalCurve
