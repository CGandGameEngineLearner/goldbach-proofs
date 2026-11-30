import Lib.GroupScheme.Tate.Evaluation
import Lib.GroupScheme.Tate.AdditiveSeries
import Lib.GroupScheme.Tate.TowerCharacter
import Mathlib

/-!
# Evaluating one group of variables of an integral series at a point (node H1.G4)

Let `K` be a complete field with an ultrametric norm and let `σ`, `τ` be finite sets of
variables. A power series is *integral* if all its coefficients have norm `≤ 1`; a *point* of
`τ` is a family `η : τ → K` with `‖η y‖ < 1` for all `y`.

For an integral series `F(x, y)` in the variables `σ ⊕ τ` and a point `η` of `τ`, this file
defines the series `F(x, η)` in the variables `σ` (`pev η F`), proves that this partial
evaluation is compatible with the ring operations, with evaluation in the remaining variables and
with substitution in each of the two groups of variables, and deduces the tower data of a
two-variable unit (`tower_of_unit`).

## Dictionary (not formalised here)

For the Poincaré function `P(x, y)` of a symmetric line on an abelian scheme, the series
`Vu(x, y) = P(x, [p] y) / P(x, y) ^ p` is an integral unit equal to `1` on both axes. The
hypothesis `hb` of `tower_of_unit`,
`Vu([p] x, y) * Vu(y, x) ^ p = Vu(x, y) ^ p * Vu([p] y, x)`, holds because both sides are
`P([p] x, [p] y) / P(x, y) ^ (p ^ 2)`. The tower of points `y m` (`[p] (y (m + 1)) = y m`,
`y 0 = 0`) lies above a point `y 1` of the kernel of `[p]`. The conclusion of `tower_of_unit` is
exactly the input of `Tate.TowerCharacter.exists_tower_character`, for the sequences
`V m = Vu(x, y m)` and `T m = Vu(y m, x)`.

## Main definitions

* `sl a F`: the coefficient of `x ^ a` in `F(x, y)`, a series in `y`.
* `pev η F`: the series `F(x, η)` in `x`.
* `swap F`: the series `F(y, x)`.

## Main results

* `sl_mul`, `pev_mul`, `pev_pow`, `pev_add`, `pev_one`: compatibility with the ring operations.
* `eval_pev`: the value of `F(x, η)` at `ξ` is the value of `F` at `(ξ, η)`.
* `pev_substLeft`: `F(S(x), y)` at `y = η` is `F(x, η)` composed with `S`.
* `pev_substRight`: `F(x, R(y))` at `y = η` is `F(x, y)` at `y = R(η)`.
* `tower_of_unit`: the tower data of a two-variable unit.
-/

open MvPowerSeries

open Tate.Evaluation

namespace Tate.PartialEvaluation

variable {K : Type*} [NormedField K] {σ τ : Type*}

/-! ### Exponents in two groups of variables -/

/-- Every exponent in the variables `σ ⊕ τ` is of the form `Finsupp.sumElim a b`. -/
theorem exists_eq_sumElim (g : σ ⊕ τ →₀ ℕ) :
    ∃ (a : σ →₀ ℕ) (b : τ →₀ ℕ), g = Finsupp.sumElim a b :=
  ⟨_, _, (Finsupp.comapDomain_sumElim_comapDomain g).symm⟩

/-- The two components of an exponent `Finsupp.sumElim a b` are determined by it. -/
theorem sumElim_injective {a a' : σ →₀ ℕ} {b b' : τ →₀ ℕ}
    (h : Finsupp.sumElim a b = Finsupp.sumElim a' b') : a = a' ∧ b = b' :=
  ⟨Finsupp.ext fun x ↦ DFunLike.congr_fun h (Sum.inl x),
    Finsupp.ext fun y ↦ DFunLike.congr_fun h (Sum.inr y)⟩

/-- The exponent `Finsupp.sumElim a b` is zero if and only if `a` and `b` are zero. -/
theorem sumElim_eq_zero_iff {a : σ →₀ ℕ} {b : τ →₀ ℕ} :
    Finsupp.sumElim a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    exact sumElim_injective (h.trans Finsupp.sumElim_zero_zero.symm)
  · rintro ⟨rfl, rfl⟩
    exact Finsupp.sumElim_zero_zero

/-- The equivalence between exponents of `σ ⊕ τ` and pairs of exponents sends
`Finsupp.sumElim a b` to `(a, b)`. -/
theorem equiv_sumElim (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumElim a b) = (a, b) :=
  Finsupp.sumFinsuppEquivProdFinsupp.apply_symm_apply (a, b)

/-! ### Part 1: slices and partial evaluation -/

/-- The coefficient of `x ^ a` in the series `F(x, y)`, a series in the variables `y`. -/
noncomputable def sl (a : σ →₀ ℕ) (F : MvPowerSeries (σ ⊕ τ) K) : MvPowerSeries τ K :=
  fun b ↦ coeff (Finsupp.sumElim a b) F

/-- The coefficient of `y ^ b` in the slice `sl a F` is the coefficient of `x ^ a y ^ b`
in `F`. -/
theorem coeff_sl (a : σ →₀ ℕ) (b : τ →₀ ℕ) (F : MvPowerSeries (σ ⊕ τ) K) :
    coeff b (sl a F) = coeff (Finsupp.sumElim a b) F :=
  rfl

/-- The series `F(x, η)` in the variables `x`: the second group of variables of `F(x, y)` is
evaluated at the point `η`. -/
noncomputable def pev (η : τ → K) (F : MvPowerSeries (σ ⊕ τ) K) : MvPowerSeries σ K :=
  fun a ↦ eval η (sl a F)

/-- The coefficient of `x ^ a` in `F(x, η)` is the value at `η` of the slice `sl a F`. -/
theorem coeff_pev (η : τ → K) (F : MvPowerSeries (σ ⊕ τ) K) (a : σ →₀ ℕ) :
    coeff a (pev η F) = eval η (sl a F) :=
  rfl

/-- The constant term of `F(x, η)` is the value at `η` of the slice `F(0, y)`. -/
theorem constantCoeff_pev (η : τ → K) (F : MvPowerSeries (σ ⊕ τ) K) :
    constantCoeff (pev η F) = eval η (sl 0 F) :=
  rfl

/-- The slices of an integral series are integral. -/
theorem norm_coeff_sl_le {F : MvPowerSeries (σ ⊕ τ) K} (hF : ∀ e, ‖coeff e F‖ ≤ 1)
    (a : σ →₀ ℕ) (b : τ →₀ ℕ) : ‖coeff b (sl a F)‖ ≤ 1 :=
  hF _

/-- If `F` is integral and `η` is a point, the series `F(x, η)` is integral. -/
theorem norm_coeff_pev_le [IsUltrametricDist K] {F : MvPowerSeries (σ ⊕ τ) K}
    (hF : ∀ e, ‖coeff e F‖ ≤ 1) {η : τ → K} (hη : ∀ y, ‖η y‖ < 1) (a : σ →₀ ℕ) :
    ‖coeff a (pev η F)‖ ≤ 1 :=
  norm_eval_le_one (norm_coeff_sl_le hF a) hη

/-- The slices of the zero series are zero. -/
theorem sl_zero (a : σ →₀ ℕ) : sl a (0 : MvPowerSeries (σ ⊕ τ) K) = 0 := by
  ext b
  rw [coeff_sl, map_zero, map_zero]

/-- The slices of a sum are the sums of the slices. -/
theorem sl_add (a : σ →₀ ℕ) (F G : MvPowerSeries (σ ⊕ τ) K) :
    sl a (F + G) = sl a F + sl a G := by
  ext b
  rw [map_add, coeff_sl, coeff_sl, coeff_sl, map_add]

/-- The slices of a constant series: the constant for `a = 0`, and zero otherwise. -/
theorem sl_C [DecidableEq σ] (a : σ →₀ ℕ) (c : K) :
    sl a (C c : MvPowerSeries (σ ⊕ τ) K) = if a = 0 then C c else 0 := by
  classical
  ext b
  rw [coeff_sl, coeff_C]
  by_cases ha : a = 0
  · rw [ite_eq_left ha, coeff_C]
    by_cases hb : b = 0
    · rw [ite_eq_left hb, ite_eq_left (sumElim_eq_zero_iff.mpr ⟨ha, hb⟩)]
    · rw [ite_eq_right hb, ite_eq_right fun h ↦ hb (sumElim_eq_zero_iff.mp h).2]
  · rw [ite_eq_right ha, ite_eq_right fun h ↦ ha (sumElim_eq_zero_iff.mp h).1, map_zero]

/-- The slices of the series `1`: the series `1` for `a = 0`, and zero otherwise. -/
theorem sl_one [DecidableEq σ] (a : σ →₀ ℕ) :
    sl a (1 : MvPowerSeries (σ ⊕ τ) K) = if a = 0 then 1 else 0 :=
  sl_C a 1

/-- The slices of a product: the slice at `a` of `F * G` is the sum, over the decompositions
`a = b + c`, of the products of the slice at `b` of `F` and the slice at `c` of `G`. -/
theorem sl_mul [DecidableEq σ] (a : σ →₀ ℕ) (F G : MvPowerSeries (σ ⊕ τ) K) :
    sl a (F * G) = ∑ bc ∈ Finset.HasAntidiagonal.antidiagonal a, sl bc.1 F * sl bc.2 G := by
  classical
  ext b
  rw [coeff_sl, coeff_mul, map_sum]
  simp only [coeff_mul, coeff_sl]
  rw [← Finset.sum_product' _ _ (fun (x : (σ →₀ ℕ) × (σ →₀ ℕ)) (y : (τ →₀ ℕ) × (τ →₀ ℕ)) ↦
    coeff (Finsupp.sumElim x.1 y.1) F * coeff (Finsupp.sumElim x.2 y.2) G)]
  refine (Finset.sum_nbij'
    (fun p : ((σ →₀ ℕ) × (σ →₀ ℕ)) × ((τ →₀ ℕ) × (τ →₀ ℕ)) ↦
      (Finsupp.sumElim p.1.1 p.2.1, Finsupp.sumElim p.1.2 p.2.2))
    (fun q : (σ ⊕ τ →₀ ℕ) × (σ ⊕ τ →₀ ℕ) ↦
      (((Finsupp.sumFinsuppEquivProdFinsupp q.1).1, (Finsupp.sumFinsuppEquivProdFinsupp q.2).1),
        ((Finsupp.sumFinsuppEquivProdFinsupp q.1).2,
          (Finsupp.sumFinsuppEquivProdFinsupp q.2).2)))
    ?_ ?_ ?_ ?_ ?_).symm
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ h
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
    rw [← Finsupp.sumElim_add, h.1, h.2]
  · rintro ⟨u, v⟩ h
    obtain ⟨u1, u2, rfl⟩ := exists_eq_sumElim u
    obtain ⟨v1, v2, rfl⟩ := exists_eq_sumElim v
    rw [Finset.HasAntidiagonal.mem_antidiagonal, ← Finsupp.sumElim_add] at h
    simp only [equiv_sumElim, Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal]
    exact sumElim_injective h
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ -
    simp only [equiv_sumElim]
  · rintro ⟨u, v⟩ -
    obtain ⟨u1, u2, rfl⟩ := exists_eq_sumElim u
    obtain ⟨v1, v2, rfl⟩ := exists_eq_sumElim v
    simp only [equiv_sumElim]
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ -
    rfl

/-- The series `0(x, η)` is zero. -/
theorem pev_zero (η : τ → K) : pev η (0 : MvPowerSeries (σ ⊕ τ) K) = 0 := by
  ext a
  rw [coeff_pev, sl_zero, eval_zero, map_zero]

/-- The series `1(x, η)` is `1`. -/
theorem pev_one (η : τ → K) : pev η (1 : MvPowerSeries (σ ⊕ τ) K) = 1 := by
  classical
  ext a
  rw [coeff_pev, sl_one, coeff_one]
  by_cases ha : a = 0
  · simp only [ite_eq_left ha, eval_one]
  · simp only [ite_eq_right ha, eval_zero]

/-- For integral series `F`, `G` and a point `η`: `(F + G)(x, η) = F(x, η) + G(x, η)`. -/
theorem pev_add [IsUltrametricDist K] [CompleteSpace K] [Finite τ] {η : τ → K}
    (hη : ∀ y, ‖η y‖ < 1) {F G : MvPowerSeries (σ ⊕ τ) K} (hF : ∀ e, ‖coeff e F‖ ≤ 1)
    (hG : ∀ e, ‖coeff e G‖ ≤ 1) : pev η (F + G) = pev η F + pev η G := by
  ext a
  rw [coeff_pev, sl_add, eval_add (norm_coeff_sl_le hF a) (norm_coeff_sl_le hG a) hη, map_add,
    coeff_pev, coeff_pev]

/-- **Partial evaluation is multiplicative.** For integral series `F`, `G` and a point `η`:
`(F * G)(x, η) = F(x, η) * G(x, η)`. -/
theorem pev_mul [IsUltrametricDist K] [CompleteSpace K] [Finite τ] {η : τ → K}
    (hη : ∀ y, ‖η y‖ < 1) {F G : MvPowerSeries (σ ⊕ τ) K} (hF : ∀ e, ‖coeff e F‖ ≤ 1)
    (hG : ∀ e, ‖coeff e G‖ ≤ 1) : pev η (F * G) = pev η F * pev η G := by
  classical
  ext a
  rw [coeff_pev, sl_mul, coeff_mul,
    eval_finset_sum (G := fun bc : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ sl bc.1 F * sl bc.2 G)
      (fun bc ↦ norm_coeff_mul_le (norm_coeff_sl_le hF bc.1) (norm_coeff_sl_le hG bc.2)) hη]
  exact Finset.sum_congr rfl fun bc _ ↦ by
    rw [eval_mul (norm_coeff_sl_le hF bc.1) (norm_coeff_sl_le hG bc.2) hη, coeff_pev, coeff_pev]

/-- For an integral series `F` and a point `η`: `(F ^ n)(x, η) = F(x, η) ^ n`. -/
theorem pev_pow [IsUltrametricDist K] [CompleteSpace K] [Finite τ] {η : τ → K}
    (hη : ∀ y, ‖η y‖ < 1) {F : MvPowerSeries (σ ⊕ τ) K} (hF : ∀ e, ‖coeff e F‖ ≤ 1) (n : ℕ) :
    pev η (F ^ n) = pev η F ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pev_one]
  | succ n ih => rw [pow_succ, pow_succ, pev_mul hη (norm_coeff_pow_le hF n) hF, ih]

/-- The term of `x ^ a y ^ b` of `F` at the point `(ξ, η)` is the term of `y ^ b` of the slice
`sl a F` at `η`, times the monomial `ξ ^ a`. -/
theorem term_sumElim (ξ : σ → K) (η : τ → K) (F : MvPowerSeries (σ ⊕ τ) K) (a : σ →₀ ℕ)
    (b : τ →₀ ℕ) :
    term (Sum.elim ξ η) F (Finsupp.sumElim a b) =
      term η (sl a F) b * a.prod fun x n ↦ ξ x ^ n := by
  rw [term, term, Finsupp.prod_sumElim, coeff_sl]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  ring

/-- **The value of a partial evaluation.** For an integral series `F` and points `ξ`, `η`, the
value at `ξ` of the series `F(x, η)` is the value of `F` at the point `(ξ, η)`. -/
theorem eval_pev [IsUltrametricDist K] [CompleteSpace K] [Finite σ] [Finite τ] {ξ : σ → K}
    (hξ : ∀ x, ‖ξ x‖ < 1) {η : τ → K} (hη : ∀ y, ‖η y‖ < 1) {F : MvPowerSeries (σ ⊕ τ) K}
    (hF : ∀ e, ‖coeff e F‖ ≤ 1) : eval ξ (pev η F) = eval (Sum.elim ξ η) F := by
  have hpt : ∀ z, ‖Sum.elim ξ η z‖ < 1 := by
    rintro (x | y)
    exacts [hξ x, hη y]
  have h0 : HasSum (fun p : (σ →₀ ℕ) × (τ →₀ ℕ) ↦
      term (Sum.elim ξ η) F (Finsupp.sumElim p.1 p.2)) (eval (Sum.elim ξ η) F) :=
    (Finsupp.sumFinsuppEquivProdFinsupp.symm.hasSum_iff).mpr (hasSum_eval hF hpt)
  refine eval_eq_of_hasSum (h0.prod_fiberwise fun a ↦ ?_)
  have h := (hasSum_eval (norm_coeff_sl_le hF a) hη).mul_right (a.prod fun x n ↦ ξ x ^ n)
  change HasSum (fun b ↦ term (Sum.elim ξ η) F (Finsupp.sumElim a b))
    (eval η (sl a F) * a.prod fun x n ↦ ξ x ^ n)
  rw [funext fun b ↦ term_sumElim ξ η F a b]
  exact h

/-! ### Renaming the variables into one of the two groups -/

/-- The coefficient of `x ^ a` in `P(x)`, regarded as a series in `(x, y)`. -/
theorem coeff_rename_inl [Finite σ] (P : MvPowerSeries σ K) (a : σ →₀ ℕ) :
    coeff (Finsupp.sumElim a (0 : τ →₀ ℕ)) (rename Sum.inl P) = coeff a P := by
  rw [← Finsupp.embDomain_inl]
  exact coeff_embDomain_rename Function.Embedding.inl P a

/-- The series `P(x)`, regarded as a series in `(x, y)`, has no monomial involving `y`. -/
theorem coeff_rename_inl_eq_zero [Finite σ] (P : MvPowerSeries σ K) (a : σ →₀ ℕ)
    {b : τ →₀ ℕ} (hb : b ≠ 0) : coeff (Finsupp.sumElim a b) (rename Sum.inl P) = 0 := by
  refine coeff_rename_eq_zero _ P ?_
  rintro ⟨c, hc⟩
  have hc' : Finsupp.sumElim c 0 = Finsupp.sumElim a b := by
    rw [← Finsupp.embDomain_inl, Finsupp.embDomain_eq_mapDomain]
    exact hc
  exact hb (sumElim_injective hc').2.symm

/-- The coefficient of `y ^ b` in `Q(y)`, regarded as a series in `(x, y)`. -/
theorem coeff_rename_inr [Finite τ] (Q : MvPowerSeries τ K) (b : τ →₀ ℕ) :
    coeff (Finsupp.sumElim (0 : σ →₀ ℕ) b) (rename Sum.inr Q) = coeff b Q := by
  rw [← Finsupp.embDomain_inr]
  exact coeff_embDomain_rename Function.Embedding.inr Q b

/-- The series `Q(y)`, regarded as a series in `(x, y)`, has no monomial involving `x`. -/
theorem coeff_rename_inr_eq_zero [Finite τ] (Q : MvPowerSeries τ K) {a : σ →₀ ℕ} (ha : a ≠ 0)
    (b : τ →₀ ℕ) : coeff (Finsupp.sumElim a b) (rename Sum.inr Q) = 0 := by
  refine coeff_rename_eq_zero _ Q ?_
  rintro ⟨c, hc⟩
  have hc' : Finsupp.sumElim 0 c = Finsupp.sumElim a b := by
    rw [← Finsupp.embDomain_inr, Finsupp.embDomain_eq_mapDomain]
    exact hc
  exact ha (sumElim_injective hc').1.symm

/-- An integral series `P(x)`, regarded as a series in `(x, y)`, is integral. -/
theorem norm_coeff_rename_inl_le [Finite σ] {P : MvPowerSeries σ K} (hP : ∀ a, ‖coeff a P‖ ≤ 1)
    (g : σ ⊕ τ →₀ ℕ) : ‖coeff g (rename Sum.inl P)‖ ≤ 1 := by
  obtain ⟨a, b, rfl⟩ := exists_eq_sumElim g
  by_cases hb : b = 0
  · subst hb
    rw [coeff_rename_inl]
    exact hP a
  · rw [coeff_rename_inl_eq_zero P a hb, norm_zero]
    exact zero_le_one

/-- An integral series `Q(y)`, regarded as a series in `(x, y)`, is integral. -/
theorem norm_coeff_rename_inr_le [Finite τ] {Q : MvPowerSeries τ K} (hQ : ∀ b, ‖coeff b Q‖ ≤ 1)
    (g : σ ⊕ τ →₀ ℕ) : ‖coeff g (rename Sum.inr Q)‖ ≤ 1 := by
  obtain ⟨a, b, rfl⟩ := exists_eq_sumElim g
  by_cases ha : a = 0
  · subst ha
    rw [coeff_rename_inr]
    exact hQ b
  · rw [coeff_rename_inr_eq_zero Q ha b, norm_zero]
    exact zero_le_one

/-- A variable is an integral series. -/
theorem norm_coeff_X_le (z : σ) (g : σ →₀ ℕ) : ‖coeff g (X z : MvPowerSeries σ K)‖ ≤ 1 := by
  classical
  rw [coeff_X]
  split_ifs
  · exact norm_one.le
  · exact norm_zero.trans_le zero_le_one

/-- The coefficient of `x ^ a y ^ b` in the product `P(x) * Q(y)` is the product of the
coefficient of `x ^ a` in `P` and the coefficient of `y ^ b` in `Q`. -/
theorem coeff_sumElim_rename_mul_rename [Finite σ] [Finite τ] (P : MvPowerSeries σ K)
    (Q : MvPowerSeries τ K) (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    coeff (Finsupp.sumElim a b) (rename Sum.inl P * rename Sum.inr Q) =
      coeff a P * coeff b Q := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (Finsupp.sumElim a 0, Finsupp.sumElim 0 b)]
  · rw [coeff_rename_inl, coeff_rename_inr]
  · rintro ⟨u, v⟩ huv hne
    obtain ⟨u1, u2, rfl⟩ := exists_eq_sumElim u
    obtain ⟨v1, v2, rfl⟩ := exists_eq_sumElim v
    rw [Finset.HasAntidiagonal.mem_antidiagonal, ← Finsupp.sumElim_add] at huv
    obtain ⟨h1, h2⟩ := sumElim_injective huv
    change coeff (Finsupp.sumElim u1 u2) _ * coeff (Finsupp.sumElim v1 v2) _ = 0
    by_cases hu : u2 = 0
    · by_cases hv : v1 = 0
      · subst hu hv
        rw [add_zero] at h1
        rw [zero_add] at h2
        subst h1 h2
        exact absurd rfl hne
      · rw [coeff_rename_inr_eq_zero Q hv, mul_zero]
    · rw [coeff_rename_inl_eq_zero P _ hu, zero_mul]
  · intro h
    refine absurd ?_ h
    rw [Finset.HasAntidiagonal.mem_antidiagonal, ← Finsupp.sumElim_add, add_zero, zero_add]

/-- A monomial in the variables is the monomial series of its exponent. -/
theorem prod_X_pow (f : σ →₀ ℕ) :
    (f.prod fun y k ↦ (X y : MvPowerSeries σ K) ^ k) = monomial f 1 := by
  rw [monomial_eq', map_one, one_mul]

/-! ### Part 2: substitution in each group of variables -/

/-- The finite set of the exponents of degree `≤ n`. -/
noncomputable def degLE [Finite σ] (n : ℕ) : Finset (σ →₀ ℕ) :=
  (Finsupp.finite_of_degree_le n).toFinset

/-- An exponent lies in `degLE n` if and only if its degree is `≤ n`. -/
theorem mem_degLE [Finite σ] {n : ℕ} {e : σ →₀ ℕ} : e ∈ degLE n ↔ e.degree ≤ n :=
  (Set.Finite.mem_toFinset _).trans Iff.rfl

/-- The coefficient of the monomial `a` in a substitution `G(S)`, for a family `S` without
constant terms, as a finite sum over the exponents of degree at most the degree of `a`. -/
theorem coeff_subst_eq_sum [Finite σ] [Finite τ] {S : τ → MvPowerSeries σ K}
    (hS0 : ∀ t, constantCoeff (S t) = 0) (G : MvPowerSeries τ K) (a : σ →₀ ℕ) :
    coeff a (G.subst S) =
      ∑ e ∈ degLE a.degree, coeff e G * coeff a (e.prod fun t k ↦ S t ^ k) := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hS0)]
  refine (finsum_eq_sum_of_support_subset _ fun e he ↦ ?_).trans
    (Finset.sum_congr rfl fun e _ ↦ smul_eq_mul _ _)
  rw [Finset.mem_coe, mem_degLE]
  by_contra hlt
  refine he ?_
  change coeff e G • coeff a (e.prod fun t k ↦ S t ^ k) = 0
  rw [coeff_finsupp_prod_eq_zero hS0 (not_le.mp hlt), smul_zero]

/-- The coefficient of `x ^ a y ^ b` in the monomial with exponent `(e, f)` in the family
`(S(x), R(y))` is the product of the coefficient of `x ^ a` in the monomial `e` in `S` and the
coefficient of `y ^ b` in the monomial `f` in `R`. -/
theorem coeff_sumElim_prod_elim {σ' τ' : Type*} [Finite σ'] [Finite τ']
    (S : σ → MvPowerSeries σ' K) (R : τ → MvPowerSeries τ' K) (e : σ →₀ ℕ) (f : τ →₀ ℕ)
    (a : σ' →₀ ℕ) (b : τ' →₀ ℕ) :
    coeff (Finsupp.sumElim a b) ((Finsupp.sumElim e f).prod fun z k ↦
      Sum.elim (fun x ↦ rename Sum.inl (S x)) (fun y ↦ rename Sum.inr (R y)) z ^ k) =
      coeff a (e.prod fun x k ↦ S x ^ k) * coeff b (f.prod fun y k ↦ R y ^ k) := by
  have h1 : (e.prod fun x k ↦ rename (Sum.inl : σ' → σ' ⊕ τ') (S x) ^ k) =
      rename (Sum.inl : σ' → σ' ⊕ τ') (e.prod fun x k ↦ S x ^ k) := by
    rw [map_finsuppProd]
    exact Finsupp.prod_congr fun x _ ↦ (map_pow _ _ _).symm
  have h2 : (f.prod fun y k ↦ rename (Sum.inr : τ' → σ' ⊕ τ') (R y) ^ k) =
      rename (Sum.inr : τ' → σ' ⊕ τ') (f.prod fun y k ↦ R y ^ k) := by
    rw [map_finsuppProd]
    exact Finsupp.prod_congr fun y _ ↦ (map_pow _ _ _).symm
  rw [Finsupp.prod_sumElim]
  change coeff (Finsupp.sumElim a b) ((e.prod fun x k ↦ rename Sum.inl (S x) ^ k) *
    (f.prod fun y k ↦ rename Sum.inr (R y) ^ k)) = _
  rw [h1, h2]
  exact coeff_sumElim_rename_mul_rename _ _ a b

/-- The coefficient of `x ^ a y ^ b` in `F(S(x), R(y))`, for families `S`, `R` without constant
terms, as a finite double sum. -/
theorem coeff_sumElim_subst {σ' τ' : Type*} [Finite σ] [Finite τ] [Finite σ'] [Finite τ']
    {S : σ → MvPowerSeries σ' K} {R : τ → MvPowerSeries τ' K}
    (hS0 : ∀ x, constantCoeff (S x) = 0) (hR0 : ∀ y, constantCoeff (R y) = 0)
    (F : MvPowerSeries (σ ⊕ τ) K) (a : σ' →₀ ℕ) (b : τ' →₀ ℕ) :
    coeff (Finsupp.sumElim a b)
      (F.subst (Sum.elim (fun x ↦ rename Sum.inl (S x)) (fun y ↦ rename Sum.inr (R y)))) =
      ∑ e ∈ degLE a.degree, ∑ f ∈ degLE b.degree, coeff (Finsupp.sumElim e f) F *
        (coeff a (e.prod fun x k ↦ S x ^ k) * coeff b (f.prod fun y k ↦ R y ^ k)) := by
  classical
  have hΘ0 : ∀ z, constantCoeff (Sum.elim (fun x ↦ rename Sum.inl (S x))
      (fun y ↦ rename Sum.inr (R y)) z : MvPowerSeries (σ' ⊕ τ') K) = 0 := by
    rintro (x | y)
    · exact (constantCoeff_rename _ _).trans (hS0 x)
    · exact (constantCoeff_rename _ _).trans (hR0 y)
  have key := coeff_sumElim_prod_elim S R
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hΘ0)]
  refine (finsum_eq_sum_of_support_subset _
    (s := (degLE a.degree ×ˢ degLE b.degree).image
      fun p : (σ →₀ ℕ) × (τ →₀ ℕ) ↦ Finsupp.sumElim p.1 p.2) ?_).trans ?_
  · intro g hg
    obtain ⟨e, f, rfl⟩ := exists_eq_sumElim g
    have hg' : coeff (Finsupp.sumElim e f) F • (coeff a (e.prod fun x k ↦ S x ^ k) *
        coeff b (f.prod fun y k ↦ R y ^ k)) ≠ 0 := by
      rw [← key e f a b]
      exact hg
    rw [Finset.coe_image, Set.mem_image]
    refine ⟨(e, f), ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_product, mem_degLE, mem_degLE]
    constructor
    · by_contra hlt
      refine hg' ?_
      rw [coeff_finsupp_prod_eq_zero hS0 (not_le.mp hlt), zero_mul, smul_zero]
    · by_contra hlt
      refine hg' ?_
      rw [coeff_finsupp_prod_eq_zero hR0 (not_le.mp hlt), mul_zero, smul_zero]
  · rw [Finset.sum_image fun p _ q _ h ↦
      Prod.ext (sumElim_injective h).1 (sumElim_injective h).2, Finset.sum_product]
    exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ by
      rw [smul_eq_mul]
      exact congrArg (coeff (Finsupp.sumElim e f) F * ·) (key e f a b)

/-- The slices of `F(S(x), y)`, for a family `S` without constant terms, are finite
combinations of the slices of `F`. -/
theorem sl_substLeft [Finite σ] [Finite τ] {S : σ → MvPowerSeries σ K}
    (hS0 : ∀ x, constantCoeff (S x) = 0) (F : MvPowerSeries (σ ⊕ τ) K) (a : σ →₀ ℕ) :
    sl a (F.subst (Sum.elim (fun x ↦ rename Sum.inl (S x)) fun y ↦ X (Sum.inr y))) =
      ∑ e ∈ degLE a.degree, C (coeff a (e.prod fun x k ↦ S x ^ k)) * sl e F := by
  classical
  have hΘ : (Sum.elim (fun x ↦ rename Sum.inl (S x)) fun y ↦ X (Sum.inr y) :
      σ ⊕ τ → MvPowerSeries (σ ⊕ τ) K) =
      Sum.elim (fun x ↦ rename Sum.inl (S x))
        fun y ↦ rename Sum.inr (X y : MvPowerSeries τ K) :=
    congrArg (Sum.elim fun x ↦ rename Sum.inl (S x))
      (funext fun y ↦ (rename_X Sum.inr y).symm)
  ext b
  rw [coeff_sl, hΘ, coeff_sumElim_subst (R := fun y ↦ (X y : MvPowerSeries τ K)) hS0
    (fun y ↦ constantCoeff_X y) F a b, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [coeff_C_mul, coeff_sl]
  simp only [prod_X_pow, coeff_monomial]
  rw [Finset.sum_eq_single b]
  · rw [ite_eq_left rfl, mul_one, mul_comm]
  · intro f _ hf
    rw [ite_eq_right (Ne.symm hf), mul_zero, mul_zero]
  · intro h
    exact absurd (mem_degLE.mpr le_rfl) h

/-- **Substitution in the first group of variables.** Let `S` be an integral family in the
variables `x` without constant terms, `F` an integral series in `(x, y)` and `η` a point. Then
the series `F(S(x), y)` at `y = η` is the series `F(x, η)` composed with `S`. -/
theorem pev_substLeft [IsUltrametricDist K] [CompleteSpace K] [Finite σ] [Finite τ]
    {S : σ → MvPowerSeries σ K} (hS : ∀ x a, ‖coeff a (S x)‖ ≤ 1)
    (hS0 : ∀ x, constantCoeff (S x) = 0) {F : MvPowerSeries (σ ⊕ τ) K}
    (hF : ∀ e, ‖coeff e F‖ ≤ 1) {η : τ → K} (hη : ∀ y, ‖η y‖ < 1) :
    pev η (F.subst (Sum.elim (fun x ↦ rename Sum.inl (S x)) fun y ↦ X (Sum.inr y))) =
      (pev η F).subst S := by
  ext a
  have hint : ∀ (e : σ →₀ ℕ) (b : τ →₀ ℕ),
      ‖coeff b (C (coeff a (e.prod fun x k ↦ S x ^ k)) * sl e F)‖ ≤ 1 := fun e b ↦ by
    rw [coeff_C_mul, norm_mul]
    exact (mul_le_mul (norm_coeff_finsupp_prod_le hS e a) (norm_coeff_sl_le hF e b)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [coeff_pev, sl_substLeft hS0, coeff_subst_eq_sum hS0, eval_finset_sum hint hη]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [eval_C_mul, coeff_pev, mul_comm]

/-- The slices of `F(x, R(y))`, for a family `R` without constant terms, are the slices of `F`
composed with `R`. -/
theorem sl_substRight [Finite σ] [Finite τ] {R : τ → MvPowerSeries τ K}
    (hR0 : ∀ y, constantCoeff (R y) = 0) (F : MvPowerSeries (σ ⊕ τ) K) (a : σ →₀ ℕ) :
    sl a (F.subst (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (R y))) =
      (sl a F).subst R := by
  classical
  have hΘ : (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (R y) :
      σ ⊕ τ → MvPowerSeries (σ ⊕ τ) K) =
      Sum.elim (fun x ↦ rename Sum.inl (X x : MvPowerSeries σ K))
        fun y ↦ rename Sum.inr (R y) :=
    congrArg (fun h ↦ Sum.elim h fun y ↦ rename Sum.inr (R y))
      (funext fun x ↦ (rename_X Sum.inl x).symm)
  ext b
  rw [coeff_sl, hΘ, coeff_sumElim_subst (S := fun x ↦ (X x : MvPowerSeries σ K))
    (fun x ↦ constantCoeff_X x) hR0 F a b, coeff_subst_eq_sum hR0, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp only [prod_X_pow, coeff_monomial]
  rw [Finset.sum_eq_single a]
  · rw [ite_eq_left rfl, one_mul, coeff_sl]
  · intro e _ he
    rw [ite_eq_right (Ne.symm he), zero_mul, mul_zero]
  · intro h
    exact absurd (mem_degLE.mpr le_rfl) h

/-- **Substitution in the second group of variables.** Let `R` be an integral family in the
variables `y` without constant terms, `F` an integral series in `(x, y)` and `η` a point. Then
the series `F(x, R(y))` at `y = η` is the series `F(x, y)` at the point `y = R(η)`. -/
theorem pev_substRight [IsUltrametricDist K] [CompleteSpace K] [Finite σ] [Finite τ]
    {R : τ → MvPowerSeries τ K} (hR : ∀ y b, ‖coeff b (R y)‖ ≤ 1)
    (hR0 : ∀ y, constantCoeff (R y) = 0) {F : MvPowerSeries (σ ⊕ τ) K}
    (hF : ∀ e, ‖coeff e F‖ ≤ 1) {η : τ → K} (hη : ∀ y, ‖η y‖ < 1) :
    pev η (F.subst (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (R y))) =
      pev (fun y ↦ eval η (R y)) F := by
  ext a
  rw [coeff_pev, coeff_pev, sl_substRight hR0, eval_subst hR hR0 (norm_coeff_sl_le hF a) hη]

/-- If `S` is an integral family without constant terms and `F` is integral, the series
`F(S(x), y)` is integral. -/
theorem norm_coeff_substLeft_le [IsUltrametricDist K] [Finite σ] [Finite τ]
    {S : σ → MvPowerSeries σ K} (hS : ∀ x a, ‖coeff a (S x)‖ ≤ 1)
    (hS0 : ∀ x, constantCoeff (S x) = 0) {F : MvPowerSeries (σ ⊕ τ) K}
    (hF : ∀ e, ‖coeff e F‖ ≤ 1) (g : σ ⊕ τ →₀ ℕ) :
    ‖coeff g (F.subst (Sum.elim (fun x ↦ rename Sum.inl (S x)) fun y ↦ X (Sum.inr y)))‖ ≤
      1 := by
  refine norm_coeff_subst_le ?_ ?_ hF g
  · rintro (x | y) m
    · exact norm_coeff_rename_inl_le (hS x) m
    · exact norm_coeff_X_le _ m
  · rintro (x | y)
    · exact (constantCoeff_rename _ _).trans (hS0 x)
    · exact constantCoeff_X _

/-- If `R` is an integral family without constant terms and `F` is integral, the series
`F(x, R(y))` is integral. -/
theorem norm_coeff_substRight_le [IsUltrametricDist K] [Finite σ] [Finite τ]
    {R : τ → MvPowerSeries τ K} (hR : ∀ y b, ‖coeff b (R y)‖ ≤ 1)
    (hR0 : ∀ y, constantCoeff (R y) = 0) {F : MvPowerSeries (σ ⊕ τ) K}
    (hF : ∀ e, ‖coeff e F‖ ≤ 1) (g : σ ⊕ τ →₀ ℕ) :
    ‖coeff g (F.subst (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (R y)))‖ ≤
      1 := by
  refine norm_coeff_subst_le ?_ ?_ hF g
  · rintro (x | y) m
    · exact norm_coeff_X_le _ m
    · exact norm_coeff_rename_inr_le (hR y) m
  · rintro (x | y)
    · exact constantCoeff_X _
    · exact (constantCoeff_rename _ _).trans (hR0 y)

/-! ### Exchanging the two groups of variables -/

/-- The series `F(y, x)`: the two groups of variables of `F(x, y)` are exchanged. -/
noncomputable def swap (F : MvPowerSeries (σ ⊕ σ) K) : MvPowerSeries (σ ⊕ σ) K :=
  rename (Equiv.sumComm σ σ) F

/-- For a finite set of variables, `swap` is the renaming of the variables along `Sum.swap`. -/
theorem swap_eq_rename [Finite σ] (F : MvPowerSeries (σ ⊕ σ) K) :
    swap F = rename Sum.swap F :=
  rfl

/-- The coefficient of `x ^ a y ^ b` in `F(y, x)` is the coefficient of `x ^ b y ^ a`
in `F`. -/
theorem coeff_swap (F : MvPowerSeries (σ ⊕ σ) K) (a b : σ →₀ ℕ) :
    coeff (Finsupp.sumElim a b) (swap F) = coeff (Finsupp.sumElim b a) F := by
  have h : Finsupp.sumElim a b =
      Finsupp.embDomain (Equiv.sumComm σ σ).toEmbedding (Finsupp.sumElim b a) := by
    rw [Finsupp.embDomain_eq_mapDomain]
    exact (Finsupp.mapDomain_swap_sumElim b a).symm
  rw [h]
  exact coeff_embDomain_rename _ F _

/-- Exchanging the variables is multiplicative. -/
theorem swap_mul (F G : MvPowerSeries (σ ⊕ σ) K) : swap (F * G) = swap F * swap G :=
  map_mul _ F G

/-- Exchanging the variables is additive. -/
theorem swap_add (F G : MvPowerSeries (σ ⊕ σ) K) : swap (F + G) = swap F + swap G :=
  map_add _ F G

/-- Exchanging the variables of the series `1` gives `1`. -/
theorem swap_one : swap (1 : MvPowerSeries (σ ⊕ σ) K) = 1 :=
  map_one _

/-- Exchanging the variables commutes with powers. -/
theorem swap_pow (F : MvPowerSeries (σ ⊕ σ) K) (n : ℕ) : swap (F ^ n) = swap F ^ n :=
  map_pow _ F n

/-- Exchanging the variables twice gives the original series. -/
theorem swap_swap (F : MvPowerSeries (σ ⊕ σ) K) : swap (swap F) = F := by
  ext g
  obtain ⟨a, b, rfl⟩ := exists_eq_sumElim g
  rw [coeff_swap, coeff_swap]

/-- If `F` is integral, so is `F(y, x)`. -/
theorem norm_coeff_swap_le {F : MvPowerSeries (σ ⊕ σ) K} (hF : ∀ e, ‖coeff e F‖ ≤ 1)
    (g : σ ⊕ σ →₀ ℕ) : ‖coeff g (swap F)‖ ≤ 1 := by
  obtain ⟨a, b, rfl⟩ := exists_eq_sumElim g
  rw [coeff_swap]
  exact hF _

/-- The slice at `a` of `F(y, x)`, coefficientwise. -/
theorem coeff_sl_swap (F : MvPowerSeries (σ ⊕ σ) K) (a b : σ →₀ ℕ) :
    coeff b (sl a (swap F)) = coeff (Finsupp.sumElim b a) F := by
  rw [coeff_sl, coeff_swap]

/-- The value of `F(y, x)` at the point `(ξ, η)` is the value of `F` at the point `(η, ξ)`. -/
theorem eval_swap (ξ η : σ → K) (F : MvPowerSeries (σ ⊕ σ) K) :
    eval (Sum.elim ξ η) (swap F) = eval (Sum.elim η ξ) F := by
  let E : (σ ⊕ σ →₀ ℕ) ≃ (σ ⊕ σ →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp.trans
    ((Equiv.prodComm _ _).trans Finsupp.sumFinsuppEquivProdFinsupp.symm)
  refine (tsum_congr fun g ↦ ?_).trans (E.tsum_eq (term (Sum.elim η ξ) F))
  obtain ⟨a, b, rfl⟩ := exists_eq_sumElim g
  have hE : E (Finsupp.sumElim a b) = Finsupp.sumElim b a := by
    change Finsupp.sumFinsuppEquivProdFinsupp.symm
      (Prod.swap (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumElim a b))) = _
    rw [equiv_sumElim]
    rfl
  rw [hE, term_sumElim, term_sumElim]
  simp only [term, coeff_sl, coeff_swap]
  ring

/-! ### Part 3: the tower data of a two-variable unit -/

/-- **The tower data of a two-variable unit.** Let `Sp` be an integral family without constant
terms and `Vu(x, y)` an integral series with `Vu(0, y) = 1`, `Vu(x, 0) = 1` and
`Vu(Sp(x), y) * Vu(y, x) ^ p = Vu(x, y) ^ p * Vu(Sp(y), x)`. Let `y m` be a tower of points:
`y 0 = 0` and `Sp(y (m + 1)) = y m`. Then the series `V m = Vu(x, y m)` and `T m = Vu(y m, x)`
are integral with constant term `1`, `T 0 = 1`,
`(V (m + 1)).subst Sp * T (m + 1) ^ p = V (m + 1) ^ p * T m`; their values at a point `ξ` are
`Vu(ξ, y m)` and `Vu(y m, ξ)`; and the linear coefficients of `V m` are the values at `y m` of
the linear slices of `Vu`. -/
theorem tower_of_unit [IsUltrametricDist K] [CompleteSpace K] [Finite σ] [DecidableEq σ]
    (p : ℕ) {Sp : σ → MvPowerSeries σ K} (hSp : ∀ i a, ‖coeff a (Sp i)‖ ≤ 1)
    (hSp0 : ∀ i, constantCoeff (Sp i) = 0) {Vu : MvPowerSeries (σ ⊕ σ) K}
    (hVu : ∀ e, ‖coeff e Vu‖ ≤ 1)
    (hVx : ∀ b : σ →₀ ℕ, coeff (Finsupp.sumElim 0 b) Vu = if b = 0 then 1 else 0)
    (hVy : ∀ a : σ →₀ ℕ, coeff (Finsupp.sumElim a 0) Vu = if a = 0 then 1 else 0)
    (hb : Vu.subst (Sum.elim (fun x ↦ rename Sum.inl (Sp x)) fun y ↦ X (Sum.inr y)) *
        swap Vu ^ p =
      Vu ^ p * (swap Vu).subst (Sum.elim (fun x ↦ X (Sum.inl x))
        fun y ↦ rename Sum.inr (Sp y)))
    {y : ℕ → σ → K} (hy : ∀ m z, ‖y m z‖ < 1) (hy0 : y 0 = 0)
    (hyS : ∀ m i, eval (y (m + 1)) (Sp i) = y m i) :
    (∀ m a, ‖coeff a (pev (y m) Vu)‖ ≤ 1) ∧ (∀ m, constantCoeff (pev (y m) Vu) = 1) ∧
      (∀ m a, ‖coeff a (pev (y m) (swap Vu))‖ ≤ 1) ∧
      (∀ m, constantCoeff (pev (y m) (swap Vu)) = 1) ∧ pev (y 0) (swap Vu) = 1 ∧
      (∀ m, (pev (y (m + 1)) Vu).subst Sp * pev (y (m + 1)) (swap Vu) ^ p =
        pev (y (m + 1)) Vu ^ p * pev (y m) (swap Vu)) ∧
      (∀ m (ξ : σ → K), (∀ z, ‖ξ z‖ < 1) →
        eval ξ (pev (y m) Vu) = eval (Sum.elim ξ (y m)) Vu ∧
          eval ξ (pev (y m) (swap Vu)) = eval (Sum.elim (y m) ξ) Vu) ∧
      ∀ m z, coeff (Finsupp.single z 1) (pev (y m) Vu) =
        eval (y m) (sl (Finsupp.single z 1) Vu) := by
  have hsw : ∀ e, ‖coeff e (swap Vu)‖ ≤ 1 := norm_coeff_swap_le hVu
  have h1 : sl 0 Vu = 1 := by
    ext b
    rw [coeff_sl, hVx, coeff_one]
  have h2 : sl 0 (swap Vu) = 1 := by
    ext b
    rw [coeff_sl_swap, hVy, coeff_one]
  refine ⟨fun m ↦ norm_coeff_pev_le hVu (hy m), fun m ↦ ?_,
    fun m ↦ norm_coeff_pev_le hsw (hy m), fun m ↦ ?_, ?_, fun m ↦ ?_, fun m ξ hξ ↦ ⟨?_, ?_⟩,
    fun m z ↦ rfl⟩
  · rw [constantCoeff_pev, h1, eval_one]
  · rw [constantCoeff_pev, h2, eval_one]
  · ext a
    rw [coeff_pev, hy0]
    refine (Tate.TowerCharacter.eval_zero_point (norm_coeff_sl_le hsw a)).trans ?_
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_sl_swap, hVx, coeff_one]
  · have hη := hy (m + 1)
    have h := congrArg (pev (y (m + 1))) hb
    rw [pev_mul hη (norm_coeff_substLeft_le hSp hSp0 hVu) (norm_coeff_pow_le hsw p),
      pev_pow hη hsw, pev_substLeft hSp hSp0 hVu hη,
      pev_mul hη (norm_coeff_pow_le hVu p) (norm_coeff_substRight_le hSp hSp0 hsw),
      pev_pow hη hVu, pev_substRight hSp hSp0 hsw hη, funext (hyS m)] at h
    exact h
  · exact eval_pev hξ (hy m) hVu
  · rw [eval_pev hξ (hy m) hsw, eval_swap]

end Tate.PartialEvaluation
