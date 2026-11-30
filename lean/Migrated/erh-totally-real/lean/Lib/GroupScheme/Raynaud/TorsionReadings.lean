import Lib.GroupScheme.Raynaud.Cotangent
import Lib.General.NumberTheory.CarryWeight
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.Padics.Complex

/-! # Valuations on nonzero points of a Raynaud kernel

The cyclic relations determine the absolute value of every fundamental
coordinate at every nonidentity point in a normed field. The denominator
of the additive valuation is the order of the residue-field unit group.
-/

noncomputable section

namespace New.Raynaud

open Finset Module Fin.NatCast

variable {r : ℕ+} {p : ℕ} {R A K : Type*} [CommRing R] [CommRing A] [Bialgebra R A]
  [NormedField K] [Algebra R K]

/-- Iterate the fundamental equations from row `i` through `n` Frobenius steps. -/
private theorem iterate_powers (x δ : Fin r → K) (rel : ∀ i, x i ^ p = δ i * x (i + 1))
    (i : Fin r) (n : ℕ) :
    x i ^ p ^ n = (∏ k ∈ range n, δ (i + (k : Fin r)) ^ p ^ (n - 1 - k)) *
      x (i + (n : Fin r)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ p, pow_mul, ih, mul_pow, rel, ← mul_assoc, prod_range_succ, ← prod_pow]
    have hh : ∏ k ∈ range n, (δ (i + (k : Fin r)) ^ p ^ (n - 1 - k)) ^ p =
        ∏ k ∈ range n, δ (i + (k : Fin r)) ^ p ^ (n + 1 - 1 - k) := by
      apply prod_congr rfl
      intro k hk
      have hkn := mem_range.mp hk
      rw [← pow_mul, ← pow_succ, show n - 1 - k + 1 = n + 1 - 1 - k by omega]
    simp only [hh, Nat.add_sub_cancel, Nat.sub_self, pow_zero, pow_one, Nat.cast_succ, add_assoc]

/-- At a nonidentity point every fundamental coordinate is nonzero. The
algebra generator condition separates the point from the identity. Vanishing
of any coordinate propagates backwards around the entire Frobenius cycle. -/
private theorem coords_ne_zero {x : Fin r → A} {δ : Fin r → R} {p : ℕ} (hp : p ≠ 0)
    (rel : ∀ i, x i ^ p = δ i • x (i + 1))
    (gen : _root_.Raynaud.augmentationIdeal R A = Ideal.span (Set.range x))
    (f : A →ₐ[R] K) (hf : f ≠ (Algebra.ofId R K).comp (Bialgebra.counitAlgHom R A)) :
    ∀ i, f (x i) ≠ 0 := by
  have powers (i : Fin r) : f (x i) ^ p = algebraMap R K (δ i) * f (x (i + 1)) := by
    simpa only [map_pow, map_smul, Algebra.smul_def, map_mul, AlgHom.commutes] using congrArg f (rel i)
  intro i hi
  have allzero (j : Fin r) : f (x j) = 0 := by
    let n := (i - j).val
    have hj : j + (n : Fin r) = i := by simp [n]
    have hh := iterate_powers _ _ powers j n
    rw [hj, hi, mul_zero] at hh
    exact (pow_eq_zero_iff (pow_ne_zero n hp)).mp hh
  apply hf
  have kills : _root_.Raynaud.augmentationIdeal R A ≤ RingHom.ker f := by
    rw [gen, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact allzero i
  ext a
  let ε := Bialgebra.counitAlgHom R A
  have ha : a - algebraMap R A (ε a) ∈ _root_.Raynaud.augmentationIdeal R A := by
    change ε (a - algebraMap R A (ε a)) = 0
    simp
  have eq : f (a - algebraMap R A (ε a)) = 0 := kills ha
  exact sub_eq_zero.mp (by simpa [ε] using eq)

/-- The weighted finite sum is the additive valuation of the coordinate on
one full cyclic orbit. This also gives the order-two residue-field case. -/
theorem torsion_coordinate_valuation [Fact p.Prime] {x : Fin r → A} {δ : Fin r → R}
    (rel : ∀ i, x i ^ p = δ i • x (i + 1))
    (gen : _root_.Raynaud.augmentationIdeal R A = Ideal.span (Set.range x))
    (f : A →ₐ[R] K) (hf : f ≠ (Algebra.ofId R K).comp (Bialgebra.counitAlgHom R A))
    (i : Fin r) :
    f (x i) ≠ 0 ∧
    -Real.logb p ‖f (x i)‖ =
      (∑ k ∈ range r, (p : ℝ) ^ (r - 1 - k : ℕ) *
        (-Real.logb p ‖algebraMap R K (δ (i + (k : Fin r)))‖)) / ((p : ℝ) ^ (r : ℕ) - 1) := by
  have px := (Fact.out : p.Prime)
  have nz := coords_ne_zero px.ne_zero rel gen f hf
  have powRel (j : Fin r) : f (x j) ^ p = algebraMap R K (δ j) * f (x (j + 1)) := by
    simpa only [map_pow, map_smul, Algebra.smul_def, map_mul, AlgHom.commutes] using congrArg f (rel j)
  have d0 (j : Fin r) : algebraMap R K (δ j) ≠ 0 := by
    intro hz
    exact (pow_ne_zero _ (nz j)) ((powRel j).trans (by rw [hz, zero_mul]))
  have raw := iterate_powers _ _ powRel i r
  have hcycle : i + ((r : ℕ) : Fin r) = i := by simp
  rw [hcycle] at raw
  have hlogs := congrArg (fun z : K ↦ Real.logb p ‖z‖) raw
  simp only [norm_pow, norm_mul, norm_prod, Real.logb_pow, Real.logb_mul
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (d0 _)))
    (norm_ne_zero_iff.mpr (nz i))] at hlogs
  have logprod (n : ℕ) (g : ℕ → ℝ) (h : ∀ j, g j ≠ 0) :
      Real.logb p (∏ j ∈ range n, g j) = ∑ j ∈ range n, Real.logb p (g j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, sum_range_succ, Real.logb_mul (prod_ne_zero_iff.mpr fun j _ ↦ h j) (h n), ih]
  rw [logprod _ _ (fun k ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (d0 _)))] at hlogs
  simp only [Real.logb_pow, Nat.cast_pow] at hlogs
  have lower : 1 < (p : ℝ) ^ (r : ℕ) := one_lt_pow₀ (by exact_mod_cast px.one_lt) r.ne_zero
  refine ⟨nz i, (eq_div_iff (sub_ne_zero.mpr lower.ne')).mpr ?_⟩
  simp only [mul_neg, sum_neg_distrib]
  linarith only [hlogs]

/-- With rational cotangent lengths, the physical coordinate has precisely
the radius used by the native CM carry estimates. The length of row
`j + 1` is the valuation of the preceding relation coefficient `δ j`. -/
theorem torsion_coordinate_radius [Fact p.Prime] {x : Fin r → A} {δ : Fin r → R}
    (rel : ∀ i, x i ^ p = δ i • x (i + 1))
    (gen : _root_.Raynaud.augmentationIdeal R A = Ideal.span (Set.range x))
    (f : A →ₐ[R] K) (hf : f ≠ (Algebra.ofId R K).comp (Bialgebra.counitAlgHom R A))
    (b : Fin r → ℚ) (hb : ∀ j, -Real.logb p ‖algebraMap R K (δ j)‖ = b (j + 1))
    (i : Fin r) :
    -Real.logb p ‖f (x i)‖ = CarryWeight.radius p r (fun j ↦ b (j : Fin r)) i.val := by
  rw [(torsion_coordinate_valuation rel gen f hf i).2, CarryWeight.radius]
  push_cast
  congr 1
  apply sum_congr rfl
  intro k _
  rw [hb]
  congr 3
  apply Fin.ext
  simp [Fin.val_add, Nat.add_mod]

/-- The normalized valuation of a divisor of p in the valuation ring lies
in the closed unit interval. -/
theorem valuation_mem_unitInterval_of_dvd [Fact p.Prime] {a : R}
    (ha : a ∣ (p : R)) (integral : ∀ t : R, ‖algebraMap R K t‖ ≤ 1)
    (norm_p : ‖(p : K)‖ = (p : ℝ)⁻¹) :
    -Real.logb p ‖algebraMap R K a‖ ∈ Set.Icc (0 : ℝ) 1 := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨t, ht⟩ := ha
  have eq : (p : K) = algebraMap R K a * algebraMap R K t := by
    simpa only [map_natCast, map_mul] using congrArg (algebraMap R K) ht
  have lower : (p : ℝ)⁻¹ ≤ ‖algebraMap R K a‖ := by
    rw [← norm_p, eq, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (integral t)
  have h := Real.logb_le_logb_of_le hp (inv_pos.mpr (zero_lt_one.trans hp)) lower
  rw [Real.logb_inv, Real.logb_self_eq_one hp] at h
  exact ⟨neg_nonneg.mpr (Real.logb_nonpos hp (norm_nonneg _) (integral a)), by linarith⟩

/-- A nonzero element of the completed algebraic closure has the same norm
as an algebraic approximation. Its minimal polynomial makes the normalized
valuation rational. -/
theorem exists_rat_padic_valuation [Fact p.Prime] (z : ℂ_[p]) :
    ∃ b : ℚ, -Real.logb p ‖z‖ = b := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨a, ha⟩ : ∃ a : PadicAlgCl p, dist z (a : ℂ_[p]) < ‖z‖ :=
    UniformSpace.Completion.denseRange_coe.exists_dist_lt z (norm_pos_iff.mpr hz)
  have close : dist (a : ℂ_[p]) z < dist z 0 := by rw [dist_zero_right, dist_comm]; exact ha
  have same := IsUltrametricDist.dist_eq_max_of_dist_ne_dist (a : ℂ_[p]) z 0 close.ne
  rw [max_eq_right close.le, dist_zero_right, dist_zero_right, PadicComplex.norm_extends] at same
  let F := minpoly ℚ_[p] a
  have degree : F.natDegree ≠ 0 := (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral a)).ne'
  have value : ‖a‖ ^ F.natDegree = ‖F.coeff 0‖ := by
    rw [← PadicAlgCl.spectralNorm_eq, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow,
      one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) degree]
  have hn : F.coeff 0 ≠ 0 := fun h ↦
    (pow_ne_zero _ (same.trans_ne (norm_ne_zero_iff.mpr hz))) (value.trans (by rw [h, norm_zero]))
  have eq := congrArg (Real.logb p) (value.trans (Padic.norm_eq_zpow_neg_valuation hn))
  rw [Real.logb_pow, ← Real.rpow_intCast, Real.logb_rpow (zero_lt_one.trans hp) hp.ne', same] at eq
  refine ⟨(F.coeff 0).valuation / (F.natDegree : ℚ), ?_⟩
  push_cast at eq ⊢
  apply (eq_div_iff (Nat.cast_ne_zero.mpr degree)).mpr
  linarith only [eq]

/-- Over the actual geometric coefficient field the relation lengths can be
chosen rationally on all rows at once. All nonidentity points then realize
the same cyclic radii. -/
theorem exists_padic_torsion_radii [Fact p.Prime] [Algebra R ℂ_[p]]
    {x : Fin r → A} {δ : Fin r → R} (rel : ∀ i, x i ^ p = δ i • x (i + 1))
    (gen : _root_.Raynaud.augmentationIdeal R A = Ideal.span (Set.range x)) :
    ∃ b : Fin r → ℚ,
      (∀ i, -Real.logb p ‖algebraMap R ℂ_[p] (δ i)‖ = b (i + 1)) ∧
      ∀ f : A →ₐ[R] ℂ_[p], f ≠ (Algebra.ofId R ℂ_[p]).comp (Bialgebra.counitAlgHom R A) →
        ∀ i : Fin r, -Real.logb p ‖f (x i)‖ = CarryWeight.radius p r (fun j ↦ b (j : Fin r)) i.val := by
  choose b hb using fun i : Fin r ↦ exists_rat_padic_valuation (algebraMap R ℂ_[p] (δ (i - 1)))
  have h (i : Fin r) : -Real.logb p ‖algebraMap R ℂ_[p] (δ i)‖ = b (i + 1) := by
    simpa using hb (i + 1)
  exact ⟨b, h, fun f hf ↦ torsion_coordinate_radius rel gen f hf b h⟩

/-- The valuation of every nonzero fundamental coordinate is in the closed
H.1 interval, including when p = 2 or some rows have valuation zero. -/
theorem torsion_coordinate_bounds [Fact p.Prime] {x : Fin r → A} {δ : Fin r → R}
    (rel : ∀ i, x i ^ p = δ i • x (i + 1))
    (gen : _root_.Raynaud.augmentationIdeal R A = Ideal.span (Set.range x))
    (dvd : ∀ i, δ i ∣ (p : R)) (integral : ∀ t : R, ‖algebraMap R K t‖ ≤ 1)
    (norm_p : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (f : A →ₐ[R] K) (hf : f ≠ (Algebra.ofId R K).comp (Bialgebra.counitAlgHom R A))
    (i : Fin r) :
    -Real.logb p ‖f (x i)‖ ∈ Set.Icc (0 : ℝ) (1 / (p - 1 : ℝ)) := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hden := sub_pos.mpr (one_lt_pow₀ hp r.ne_zero)
  have bounds (j : Fin r) := valuation_mem_unitInterval_of_dvd (dvd j) integral norm_p
  rw [(torsion_coordinate_valuation rel gen f hf i).2]
  constructor
  · exact div_nonneg (sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (bounds _).1) hden.le
  · apply (div_le_iff₀ hden).mpr
    calc
      _ ≤ ∑ k ∈ range r, (p : ℝ) ^ (r - 1 - k : ℕ) := sum_le_sum fun k _ ↦
        mul_le_of_le_one_right (by positivity) (bounds _).2
      _ = ∑ k ∈ range r, (p : ℝ) ^ k := sum_range_reflect _ _
      _ = _ := by
        have h := geom_sum_mul (p : ℝ) (r : ℕ)
        field_simp [sub_ne_zero.mpr hp.ne']
        linarith only [h]

end New.Raynaud
