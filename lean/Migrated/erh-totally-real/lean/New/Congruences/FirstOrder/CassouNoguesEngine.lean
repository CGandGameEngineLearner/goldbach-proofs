import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# The congruence engine of the Shintani–Cassou-Noguès route to the Deligne–Ribet congruences

For the cited input `ERH.DeligneRibetInput` (`New/Congruences/FirstOrder/OddClasses.lean`): on the
elementary route (Shintani's cone decomposition, Cassou-Noguès' smoothing by a prime `𝔮` of
degree one), a smoothed partial zeta value at `s = -e` of a totally real field is a finite sum of
*regularised twisted sums* `∑_{m ∈ ℕ^d} ξ^m · P(m)`, where `ξ ≠ 1` is a root of unity of order
`N𝔮` and `P` is a polynomial (a power of a norm form on a simplicial cone). Every congruence of
Deligne–Ribet type is then an instance of one algebraic fact, proved here in one variable:

* `New.OddPart.CassouNogues.exists_numerator`: for `P : ℤ[X]` the generating series
  `∑ₘ P(m) Xᵐ` times `(1 - X) ^ (deg P + 1)` is a polynomial `F`;
* `New.OddPart.CassouNogues.dvd_coeff_of_forall_dvd_eval`: if an integer `d` divides `P(m)` for
  every `m : ℕ`, then `d` divides every coefficient of `F`;
* `New.OddPart.CassouNogues.exists_numerator_dvd`: both together;
* `New.OddPart.CassouNogues.exists_aeval_eq_mul`: hence, in any commutative ring `R` and for any
  `ξ : R`, the numerator of the regularised sum `F(ξ) / (1 - ξ) ^ (deg P + 1)` is divisible by `d`.

So the functional `P ↦ F_P(ξ) / (1 - ξ) ^ (deg P + 1)` (the regularised value of `∑ₘ ξᵐ P(m)`,
defined whenever `1 - ξ` is invertible) depends on `P` only through its values on `ℕ`, integrally:
this is the statement that it is a measure. No analysis and no number field enters.

The same in several variables (the form in which the cone sums of Shintani use it):

* `New.OddPart.CassouNogues.exists_numerator_dvd_mv`: for `P : MvPolynomial σ ℤ`, `σ` finite, the
  series `∑_{m ∈ ℕ^σ} P(m) Xᵐ` times `∏ᵢ (1 - Xᵢ) ^ (deg P + 1)` is a polynomial `F`, and every
  common divisor of the values of `P` on `ℕ^σ` divides every coefficient of `F`;
* `New.OddPart.CassouNogues.exists_aeval_eq_mul_mv`: the specialisation at any point of any ring.
-/

open Polynomial

namespace New.OddPart.CassouNogues

/-- The generating series `∑ₘ P(m) Xᵐ` of the values of an integer polynomial on `ℕ`. -/
noncomputable def genSeries (P : ℤ[X]) : PowerSeries ℤ :=
  PowerSeries.mk fun m : ℕ ↦ P.eval (m : ℤ)

lemma coeff_genSeries (P : ℤ[X]) (m : ℕ) :
    PowerSeries.coeff m (genSeries P) = P.eval (m : ℤ) :=
  PowerSeries.coeff_mk m _

lemma coeff_succ_mul_one_sub_X (φ : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (φ * (1 - PowerSeries.X)) =
      PowerSeries.coeff (n + 1) φ - PowerSeries.coeff n φ := by
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_succ_mul_X]

/-- From degree `N` on, the coefficients of `(∑ₘ P(m) Xᵐ) · (1 - X) ^ N` are the `N`-th forward
differences of `P`. -/
lemma coeff_genSeries_mul_one_sub_X_pow (P : ℤ[X]) (N i : ℕ) (hi : N ≤ i) :
    PowerSeries.coeff i (genSeries P * (1 - PowerSeries.X) ^ N) =
      ((fwdDiff (1 : ℤ))^[N] P.eval) ((i : ℤ) - (N : ℤ)) := by
  induction N generalizing i with
  | zero => simp [coeff_genSeries]
  | succ N ih =>
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have h1 : (((j + 1 : ℕ) : ℤ) - (N : ℤ)) = (((j + 1 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ)) + 1 := by
      push_cast; ring
    have h2 : ((j : ℤ) - (N : ℤ)) = (((j + 1 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ)) := by
      push_cast; ring
    rw [pow_succ, ← mul_assoc, coeff_succ_mul_one_sub_X, ih (j + 1) (by omega), ih j (by omega),
      Function.iterate_succ_apply', h1, h2]
    rfl

/-- **The numerator.** `(∑ₘ P(m) Xᵐ) · (1 - X) ^ (deg P + 1)` is a polynomial. -/
theorem exists_numerator (P : ℤ[X]) :
    ∃ F : ℤ[X], genSeries P * (1 - PowerSeries.X) ^ (P.natDegree + 1) = (F : PowerSeries ℤ) := by
  refine ⟨PowerSeries.trunc (P.natDegree + 1)
    (genSeries P * (1 - PowerSeries.X) ^ (P.natDegree + 1)), ?_⟩
  ext i
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with h
  · rfl
  · rw [coeff_genSeries_mul_one_sub_X_pow P _ i (by omega),
      Polynomial.fwdDiff_iter_degree_add_one_eq_zero]
    rfl

/-- **The congruence.** If `d` divides `P(m)` for every `m : ℕ`, then `d` divides every
coefficient of any numerator of the generating series of `P`. -/
theorem dvd_coeff_of_forall_dvd_eval (P F : ℤ[X]) (N : ℕ)
    (hF : genSeries P * (1 - PowerSeries.X) ^ N = (F : PowerSeries ℤ)) (d : ℤ)
    (hd : ∀ m : ℕ, d ∣ P.eval (m : ℤ)) (i : ℕ) : d ∣ F.coeff i := by
  rw [← Polynomial.coeff_coe, ← hF, PowerSeries.coeff_mul]
  refine Finset.dvd_sum fun p _ ↦ Dvd.dvd.mul_right ?_ _
  rw [coeff_genSeries]
  exact hd p.1

/-- The numerator exists and inherits every common divisor of the values of `P` on `ℕ`. -/
theorem exists_numerator_dvd (P : ℤ[X]) :
    ∃ F : ℤ[X], genSeries P * (1 - PowerSeries.X) ^ (P.natDegree + 1) = (F : PowerSeries ℤ) ∧
      ∀ d : ℤ, (∀ m : ℕ, d ∣ P.eval (m : ℤ)) → ∀ i : ℕ, d ∣ F.coeff i := by
  obtain ⟨F, hF⟩ := exists_numerator P
  exact ⟨F, hF, fun d hd i ↦ dvd_coeff_of_forall_dvd_eval P F _ hF d hd i⟩

/-- **Specialisation.** In any commutative ring and at any point `ξ`, the numerator of the
regularised sum `∑ₘ ξᵐ P(m) = F(ξ) / (1 - ξ) ^ (deg P + 1)` is a multiple of every common divisor
of the values of `P` on `ℕ`. -/
theorem exists_aeval_eq_mul {R : Type*} [CommRing R] (ξ : R) (P F : ℤ[X]) (N : ℕ)
    (hF : genSeries P * (1 - PowerSeries.X) ^ N = (F : PowerSeries ℤ)) (d : ℤ)
    (hd : ∀ m : ℕ, d ∣ P.eval (m : ℤ)) : ∃ y : R, Polynomial.aeval ξ F = (d : R) * y := by
  obtain ⟨G, rfl⟩ : Polynomial.C d ∣ F :=
    (Polynomial.C_dvd_iff_dvd_coeff d F).2 (dvd_coeff_of_forall_dvd_eval P F N hF d hd)
  exact ⟨Polynomial.aeval ξ G, by simp⟩

/-! ## Several variables -/

section Several

variable {σ : Type*}

/-- The generating series `∑_{m ∈ ℕ^σ} P(m) Xᵐ` of the values of an integer polynomial in several
variables on the lattice points with non-negative coordinates. -/
noncomputable def genSeriesMv (P : MvPolynomial σ ℤ) : MvPowerSeries σ ℤ :=
  fun m ↦ MvPolynomial.eval (fun i ↦ (m i : ℤ)) P

lemma coeff_genSeriesMv (P : MvPolynomial σ ℤ) (m : σ →₀ ℕ) :
    MvPowerSeries.coeff m (genSeriesMv P) = MvPolynomial.eval (fun i ↦ (m i : ℤ)) P :=
  MvPowerSeries.coeff_apply _ _

lemma coeff_add_single_mul_one_sub_X (φ : MvPowerSeries σ ℤ) (j : σ) (m : σ →₀ ℕ) :
    MvPowerSeries.coeff (m + Finsupp.single j 1) (φ * (1 - MvPowerSeries.X j)) =
      MvPowerSeries.coeff (m + Finsupp.single j 1) φ - MvPowerSeries.coeff m φ := by
  rw [mul_sub, mul_one, map_sub, MvPowerSeries.X_def, MvPowerSeries.coeff_add_mul_monomial,
    mul_one]

variable [DecidableEq σ]

/-- The restriction of `P` to the line through `c` in the direction of the variable `j`, as a
polynomial in one variable. -/
noncomputable def slice (P : MvPolynomial σ ℤ) (j : σ) (c : σ → ℤ) : ℤ[X] :=
  MvPolynomial.aeval (fun i ↦ if i = j then Polynomial.X else Polynomial.C (c i)) P

lemma eval_slice (P : MvPolynomial σ ℤ) (j : σ) (c : σ → ℤ) (t : ℤ) :
    (slice P j c).eval t = MvPolynomial.eval (Function.update c j t) P := by
  have h1 : (Polynomial.evalRingHom t).comp (algebraMap ℤ ℤ[X]) = RingHom.id ℤ :=
    RingHom.ext_int _ _
  have h2 : (fun s ↦ Polynomial.eval t (if s = j then Polynomial.X else Polynomial.C (c s))) =
      Function.update c j t := by
    funext s
    by_cases h : s = j
    · subst h; simp
    · rw [Function.update_of_ne h]
      simp [h]
  rw [slice, MvPolynomial.aeval_def, MvPolynomial.polynomial_eval_eval₂, h1, h2]
  rfl

lemma natDegree_slice_le (P : MvPolynomial σ ℤ) (j : σ) (c : σ → ℤ) :
    (slice P j c).natDegree ≤ P.totalDegree := by
  have h := MvPolynomial.aeval_natDegree_le (m := P.totalDegree) (n := 1) P le_rfl
    (fun i ↦ if i = j then Polynomial.X else Polynomial.C (c i)) (fun i ↦ by
      split_ifs
      · exact Polynomial.natDegree_X_le
      · simp)
  simpa [slice] using h

/-- In the direction of the variable `j`, from degree `N` on, the coefficients of
`(∑ₘ P(m) Xᵐ) · (1 - X_j) ^ N` are `N`-th forward differences of a slice of `P`. -/
lemma coeff_genSeriesMv_mul_one_sub_X_pow (P : MvPolynomial σ ℤ) (j : σ) (c : σ → ℤ) (N : ℕ)
    (m : σ →₀ ℕ) (hm : ∀ i, i ≠ j → (m i : ℤ) = c i) (hN : N ≤ m j) :
    MvPowerSeries.coeff m (genSeriesMv P * (1 - MvPowerSeries.X j) ^ N) =
      ((fwdDiff (1 : ℤ))^[N] (slice P j c).eval) ((m j : ℤ) - (N : ℤ)) := by
  induction N generalizing m with
  | zero =>
    simp only [pow_zero, mul_one, Function.iterate_zero, id_eq, Nat.cast_zero, sub_zero]
    have hfun : (fun i ↦ (m i : ℤ)) = Function.update c j (m j : ℤ) := by
      funext i
      by_cases h : i = j
      · subst h; simp
      · rw [Function.update_of_ne h, hm i h]
    rw [coeff_genSeriesMv, eval_slice, hfun]
  | succ N ih =>
    have hle : Finsupp.single j 1 ≤ m := Finsupp.le_def.2 fun i ↦ by
      rw [Finsupp.single_apply]
      split_ifs with h
      · subst h
        omega
      · exact Nat.zero_le _
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + Finsupp.single j 1 :=
      ⟨m - Finsupp.single j 1, (tsub_add_cancel_of_le hle).symm⟩
    have hj : (m' + Finsupp.single j 1 : σ →₀ ℕ) j = m' j + 1 := by simp
    have hm' : ∀ i, i ≠ j → (m' i : ℤ) = c i := fun i hi ↦ by
      have h := hm i hi
      rw [Finsupp.add_apply, Finsupp.single_apply] at h
      split_ifs at h with h'
      · exact absurd h' (Ne.symm hi)
      · simpa using h
    have hN' : N ≤ m' j := by rw [hj] at hN; omega
    have h1 : (((m' j + 1 : ℕ) : ℤ) - (N : ℤ)) =
        (((m' j + 1 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ)) + 1 := by
      push_cast; ring
    have h2 : ((m' j : ℤ) - (N : ℤ)) = (((m' j + 1 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ)) := by
      push_cast; ring
    rw [pow_succ, ← mul_assoc, coeff_add_single_mul_one_sub_X, ih _ hm (by rw [hj]; omega),
      ih m' hm' hN', Function.iterate_succ_apply', hj, h1, h2]
    rfl

/-- The power series `ψ` does not involve the variable `j`. -/
def AvoidsVar (j : σ) (ψ : MvPowerSeries σ ℤ) : Prop :=
  ∀ b : σ →₀ ℕ, b j ≠ 0 → MvPowerSeries.coeff b ψ = 0

lemma AvoidsVar.one (j : σ) : AvoidsVar j (1 : MvPowerSeries σ ℤ) := fun b hb ↦ by
  rw [MvPowerSeries.coeff_one]
  split_ifs with h
  · exact absurd (by rw [h]; rfl) hb
  · rfl

lemma AvoidsVar.mul {j : σ} {φ ψ : MvPowerSeries σ ℤ} (hφ : AvoidsVar j φ)
    (hψ : AvoidsVar j ψ) : AvoidsVar j (φ * ψ) := fun b hb ↦ by
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hsum : p.1 + p.2 = b := Finset.mem_antidiagonal.1 hp
  by_cases h1 : p.1 j = 0
  · have h2 : p.2 j ≠ 0 := by
      intro h2
      apply hb
      rw [← hsum, Finsupp.add_apply, h1, h2]
    rw [hψ _ h2, mul_zero]
  · rw [hφ _ h1, zero_mul]

lemma AvoidsVar.one_sub_X {i j : σ} (h : i ≠ j) :
    AvoidsVar j (1 - MvPowerSeries.X i : MvPowerSeries σ ℤ) := fun b hb ↦ by
  have h0 : b ≠ 0 := by
    rintro rfl
    exact hb rfl
  have h1 : b ≠ Finsupp.single i 1 := by
    rintro rfl
    apply hb
    rw [Finsupp.single_apply]
    split_ifs with h'
    · exact absurd h' h
    · rfl
  rw [map_sub, MvPowerSeries.coeff_one, MvPowerSeries.coeff_X]
  simp [h0, h1]

lemma AvoidsVar.pow {j : σ} {φ : MvPowerSeries σ ℤ} (hφ : AvoidsVar j φ) (N : ℕ) :
    AvoidsVar j (φ ^ N) := by
  induction N with
  | zero => simpa using AvoidsVar.one j
  | succ N ih =>
    rw [pow_succ]
    exact ih.mul hφ

lemma AvoidsVar.prod {j : σ} (S : Finset σ) (hS : j ∉ S) (N : ℕ) :
    AvoidsVar j (∏ i ∈ S, (1 - MvPowerSeries.X i : MvPowerSeries σ ℤ) ^ N) := by
  induction S using Finset.induction_on with
  | empty => simpa using AvoidsVar.one j
  | insert i S hi ih =>
    rw [Finset.prod_insert hi]
    have hij : i ≠ j := by
      rintro rfl
      exact hS (Finset.mem_insert_self _ _)
    exact ((AvoidsVar.one_sub_X hij).pow N).mul (ih fun h ↦ hS (Finset.mem_insert_of_mem h))

variable [Fintype σ]

/-- A coefficient of `(∑ₘ P(m) Xᵐ) · ∏ᵢ (1 - Xᵢ) ^ (deg P + 1)` vanishes as soon as one exponent
exceeds `deg P`. -/
lemma coeff_genSeriesMv_mul_prod_eq_zero (P : MvPolynomial σ ℤ) (m : σ →₀ ℕ) (j : σ)
    (hj : P.totalDegree + 1 ≤ m j) :
    MvPowerSeries.coeff m (genSeriesMv P *
      ∏ i, (1 - MvPowerSeries.X i : MvPowerSeries σ ℤ) ^ (P.totalDegree + 1)) = 0 := by
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i ↦ (1 - MvPowerSeries.X i : MvPowerSeries σ ℤ) ^ (P.totalDegree + 1))
    (Finset.mem_univ j), ← mul_assoc, MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hsum : p.1 + p.2 = m := Finset.mem_antidiagonal.1 hp
  by_cases h2 : p.2 j = 0
  · have h1 : P.totalDegree + 1 ≤ p.1 j := by
      have h3 : m j = p.1 j + p.2 j := by rw [← hsum, Finsupp.add_apply]
      omega
    rw [coeff_genSeriesMv_mul_one_sub_X_pow P j (fun i ↦ (p.1 i : ℤ)) _ p.1 (fun _ _ ↦ rfl) h1,
      Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
        (Nat.lt_succ_of_le (natDegree_slice_le P j _))]
    simp
  · rw [AvoidsVar.prod (Finset.univ.erase j) (Finset.notMem_erase j _) _ p.2 h2, mul_zero]

/-- **The numerator in several variables.** `(∑_{m ∈ ℕ^σ} P(m) Xᵐ) · ∏ᵢ (1 - Xᵢ) ^ (deg P + 1)`
is a polynomial, and it inherits every common divisor of the values of `P` on `ℕ^σ`. -/
theorem exists_numerator_dvd_mv (P : MvPolynomial σ ℤ) :
    ∃ F : MvPolynomial σ ℤ,
      genSeriesMv P * ∏ i, (1 - MvPowerSeries.X i : MvPowerSeries σ ℤ) ^ (P.totalDegree + 1) =
        (F : MvPowerSeries σ ℤ) ∧
      ∀ d : ℤ, (∀ m : σ →₀ ℕ, d ∣ MvPolynomial.eval (fun i ↦ (m i : ℤ)) P) →
        ∀ m : σ →₀ ℕ, d ∣ F.coeff m := by
  have hF : genSeriesMv P *
      ∏ i, (1 - MvPowerSeries.X i : MvPowerSeries σ ℤ) ^ (P.totalDegree + 1) =
      ((MvPowerSeries.trunc' ℤ (Finsupp.equivFunOnFinite.symm fun _ : σ ↦ P.totalDegree)
        (genSeriesMv P *
          ∏ i, (1 - MvPowerSeries.X i : MvPowerSeries σ ℤ) ^ (P.totalDegree + 1)) :
        MvPolynomial σ ℤ) : MvPowerSeries σ ℤ) := by
    ext m
    rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_trunc']
    split_ifs with h
    · rfl
    · obtain ⟨j, hj⟩ : ∃ j, P.totalDegree + 1 ≤ m j := by
        by_contra hcon
        exact h (Finsupp.le_def.2 fun i ↦
          Nat.lt_succ_iff.1 (lt_of_not_ge fun hge ↦ hcon ⟨i, hge⟩))
      exact coeff_genSeriesMv_mul_prod_eq_zero P m j hj
  refine ⟨_, hF, fun d hd m ↦ ?_⟩
  rw [← MvPolynomial.coeff_coe, ← hF, MvPowerSeries.coeff_mul]
  refine Finset.dvd_sum fun p _ ↦ Dvd.dvd.mul_right ?_ _
  rw [coeff_genSeriesMv]
  exact hd p.1

omit [DecidableEq σ] [Fintype σ] in
/-- **Specialisation in several variables.** At any point `ξ` of any commutative ring, the
numerator of the regularised sum `∑_{m ∈ ℕ^σ} ξᵐ P(m)` is a multiple of every common divisor of
the values of `P` on `ℕ^σ`. -/
theorem exists_aeval_eq_mul_mv {R : Type*} [CommRing R] (ξ : σ → R) (F : MvPolynomial σ ℤ)
    (d : ℤ) (hF : ∀ m : σ →₀ ℕ, d ∣ F.coeff m) :
    ∃ y : R, MvPolynomial.aeval ξ F = (d : R) * y := by
  obtain ⟨G, rfl⟩ : MvPolynomial.C d ∣ F := (MvPolynomial.C_dvd_iff_dvd_coeff d F).2 hF
  exact ⟨MvPolynomial.aeval ξ G, by simp⟩

end Several

end New.OddPart.CassouNogues
