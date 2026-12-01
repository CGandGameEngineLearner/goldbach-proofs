import Lib.CM.Colmez.BaseChangeLieLattice
import Lib.CM.Colmez.ChartScale
import Lib.CM.Colmez.GluePoints
import Lib.CM.Colmez.IntegralTangentGluing
import Lib.CM.Colmez.LieLatticeSmooth
import Lib.CM.Colmez.ProductHeight
import Lib.Shimura.AbelianScheme.GenericOverlap
import Lib.Shimura.AbelianScheme.LinearModelCoefficients
import New.Derivatives.Vacuum.JointStageRealization
import New.Derivatives.Vacuum.MarkedLieLatticeIndex
import New.Derivatives.Vacuum.MarkedLieReading
import New.Derivatives.Vacuum.MarkedStageFrameDescent
import New.Derivatives.Vacuum.MarkedTangentFrameDescent
import New.Derivatives.Vacuum.MarkedTraceOneGraph
import New.Derivatives.Vacuum.StageMarkedTangentDescent
import New.Derivatives.Vacuum.StageModelFromPrincipal

/-!
# Same-Stage Canonical CM Eigenbasis, Integral Tangents & `ERH.JointStageChartData` (`EF-PLAN-002` `M-CHART`)

Supplies the `M-CHART` prerequisites of `carbon-24`'s frozen `M1` contract
`ERH.JointStageChartData P s` (`JointStageRealization.lean:333`) directly on the ONE fixed
canonical physical CM stage `ERH.canonicalCMStageOver P s K hK` (NEVER re-selecting an existential
stage!), reusing `carbon-22`'s landed `MarkedPrincipalCMStage.exists_descended_U₀_and_X₀_of_firstOrderTangent`
(`MarkedStageFrameDescent.lean:1066`):

1. **§1 — Same-Stage `ERH.canonicalCMStageOver` Free `𝓞 K`-Lie Lattice & Global CM Eigenbasis:**
   - `canonicalCMStageOver_isGroupBaseChange_between`: canonical CM-linear Cartesian projection
     between any two canonical overfields `canonicalCMStageField P s ≤ F₁ ≤ F₂`, preserving
     `chart.point`.
   - `exists_canonicalCMStageOver_free_lieLattice_and_eigenbasis`: unconditionally constructs a
     number field `K₀ ≥ ERH.canonicalCMStageField P s` (containing all `Φ τ (𝓞 (P.E s))` and all
     `P.hostEmb ρ P.rF`) and a nonzero scale profile `s_upper : P.Φ s → ℂ` such that for **every**
     number field `K ≥ K₀`, on the exact canonical stage `ERH.canonicalCMStageOver P s K _`, the
     Lie lattice is `𝓞 K`-free with exact `𝓞 K`-eigenline generators matching `s_upper`.
   - `norm_det_eigenToBasis_eq_one_of_not_dvd_discr`: for any given `G : MarkedPrincipalCMStage P s K`,
     unit determinant of the eigenbasis-to-Lie-basis matrix at every unramified prime
     `¬ (p : ℤ) ∣ NumberField.discr (P.E s)`.
2. **§2 — Arbitrary-Given-Stage Integral Tangent Matrix, Unramified/Split Unit Jacobian &
   `ERH.JointStageChartData` Assembly:**
   - `MarkedPrincipalCMStage.exists_integral_tangentMatrix_of_free_lieLattice`: for any given
     `G : MarkedPrincipalCMStage P s K` carrying a free `𝓞 K`-Lie lattice & eigenbasis and any
     global étale origin chart `(V, z)` on `G`, proves the 1st-order tangent matrix is `𝓞 K`-integral
     (giving `h_tan` AND all-prime `‖ιₚ (deriv ... 0)‖ ≤ 1`), has nonzero determinant (`hX_lin`),
     and has `p`-adic unit determinant at every unramified prime (including every completely split
     prime and every good prime).
   - `exists_jointStageChartData_of_globalEtaleChart`: constructs `C : ERH.JointStageChartData P s`
     + `ERH.JointStageTangentData P s C` + unramified/split unit Jacobian determinant directly on
     `ERH.canonicalCMStageOver P s K _` from any global affine étale origin chart `(i₀, V, z)`.
3. **§3 — Same-Stage Global Affine Étale Origin Chart Construction** (added next).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory NumberField MvPowerSeries New New.Space New.Variety New.ThetaTori
  New.MarkedFrame ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
  ERH.VacuumDescent.StageModelFromPrincipal
open scoped Topology

namespace ERH.VacuumDescent.CanonicalStageChart

/-! ## §1. Basic `awaySubring` & Partition-of-Unity Helpers -/

section CechGluing

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

/-- The localization subring `R[1/r] ⊆ K`: elements of `K` cleared by a power of `algebraMap R K r`. -/
def awaySubring (R K : Type) [CommRing R] [Field K] [Algebra R K] (r : R) : Subring K where
  carrier := {x : K | ∃ n : ℕ, algebraMap R K r ^ n * x ∈ (algebraMap R K).range}
  mul_mem' := by
    rintro x y ⟨n, a, ha⟩ ⟨m, b, hb⟩
    refine ⟨n + m, a * b, ?_⟩
    rw [map_mul, ha, hb, pow_add]
    ring
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro x y ⟨n, a, ha⟩ ⟨m, b, hb⟩
    refine ⟨n + m, r ^ m * a + r ^ n * b, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ha, hb, pow_add]
    ring
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro x ⟨n, a, ha⟩
    refine ⟨n, -a, ?_⟩
    rw [map_neg, ha, mul_neg]

lemma algebraMap_mem_awaySubring (r a : R) : algebraMap R K a ∈ awaySubring R K r :=
  ⟨0, a, by simp⟩

lemma awaySubring_le_mul_left (r s : R) : awaySubring R K r ≤ awaySubring R K (r * s) := by
  rintro x ⟨n, a, ha⟩
  refine ⟨n, s ^ n * a, ?_⟩
  rw [map_mul, map_pow, ha, map_mul, mul_pow]
  ring

lemma awaySubring_le_mul_right (r s : R) : awaySubring R K s ≤ awaySubring R K (r * s) := by
  rw [mul_comm]
  exact awaySubring_le_mul_left s r

lemma mul_pow_mem_awaySubring_of_mul {r s : R} {x : K} {N : ℕ}
    (hx : algebraMap R K (r * s) ^ N * x ∈ (algebraMap R K).range) :
    algebraMap R K s ^ N * x ∈ awaySubring R K r := by
  obtain ⟨a, ha⟩ := hx
  refine ⟨N, a, ?_⟩
  rw [ha, map_mul, mul_pow]
  ring

/-- In any commutative ring `R`, if `{f α}` generates the unit ideal, then `{f α ^ N}` also
generates the unit ideal for every `N : ℕ`. -/
lemma ideal_span_pow_eq_top {m : ℕ} {f : Fin m → R} (hf : Ideal.span (Set.range f) = ⊤) (N : ℕ) :
    Ideal.span (Set.range fun α : Fin m ↦ f α ^ N) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have hrad : (1 : R) ∈ (Ideal.span (Set.range fun α : Fin m ↦ f α ^ N)).radical := by
    have hle : Ideal.span (Set.range f) ≤ (Ideal.span (Set.range fun α : Fin m ↦ f α ^ N)).radical := by
      rw [Ideal.span_le]
      rintro _ ⟨α, rfl⟩
      exact ⟨N, Ideal.subset_span ⟨α, rfl⟩⟩
    rw [hf] at hle
    exact hle trivial
  obtain ⟨k, hk⟩ := hrad
  simpa using hk

/-- **Partition of unity:** if `Ideal.span (Set.range f) = ⊤`, then there exist `c : Fin m → R`
with `∑ α, c α * f α = 1`. -/
lemma exists_partition_of_unity {m : ℕ} {f : Fin m → R} (hf : Ideal.span (Set.range f) = ⊤) :
    ∃ c : Fin m → R, ∑ α : Fin m, c α * f α = 1 := by
  have h1 : (1 : R) ∈ Ideal.span (Set.range f) := hf.symm ▸ trivial
  rw [Ideal.mem_span_range_iff_exists_fun] at h1
  obtain ⟨c, hc⟩ := h1
  exact ⟨c, by simpa only [smul_eq_mul] using hc⟩

/-- **Additive Čech 1-cocycle splitting in `K`:** any additive 1-cocycle `c α β ∈ R[1/(f α * f β)]`
on a finite basic open cover `{D(f α)}` of `Spec R` splits as `c α β = b α - b β` with
`b α ∈ R[1/(f α)]`. -/
theorem exists_split_additive_cocycle {m : ℕ} {f : Fin m → R} (hf : Ideal.span (Set.range f) = ⊤)
    (c : Fin m → Fin m → K)
    (hc_mem : ∀ α β : Fin m, c α β ∈ awaySubring R K (f α * f β))
    (hc_coc : ∀ α β γ : Fin m, c α β + c β γ = c α γ) :
    ∃ b : Fin m → K,
      (∀ α : Fin m, b α ∈ awaySubring R K (f α)) ∧
      (∀ α β : Fin m, b α - b β = c α β) := by
  choose n_pair hn_pair using hc_mem
  let N : ℕ := Finset.univ.sup fun p : Fin m × Fin m ↦ n_pair p.1 p.2
  have hN_pair (α β : Fin m) :
      algebraMap R K (f α * f β) ^ N * c α β ∈ (algebraMap R K).range := by
    have hle : n_pair α β ≤ N := Finset.le_sup (f := fun p : Fin m × Fin m ↦ n_pair p.1 p.2)
      (Finset.mem_univ (α, β))
    obtain ⟨a, ha⟩ := hn_pair α β
    refine ⟨(f α * f β) ^ (N - n_pair α β) * a, ?_⟩
    rw [map_mul, map_pow, ha, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  obtain ⟨lam, hlam⟩ := exists_partition_of_unity (ideal_span_pow_eq_top hf N)
  let b (α : Fin m) : K := ∑ γ : Fin m, algebraMap R K (lam γ) * algebraMap R K (f γ) ^ N * c α γ
  refine ⟨b, fun α ↦ ?_, fun α β ↦ ?_⟩
  · refine Subring.sum_mem _ fun γ _ ↦ ?_
    have h1 : algebraMap R K (f γ) ^ N * c α γ ∈ awaySubring R K (f α) :=
      mul_pow_mem_awaySubring_of_mul (hN_pair α γ)
    have h2 : algebraMap R K (lam γ) ∈ awaySubring R K (f α) :=
      algebraMap_mem_awaySubring (f α) (lam γ)
    simpa only [mul_assoc] using (awaySubring R K (f α)).mul_mem h2 h1
  · have hsub (γ : Fin m) : c α γ - c β γ = c α β := by
      have h := hc_coc α β γ
      linear_combination -h
    calc b α - b β
        = ∑ γ : Fin m, algebraMap R K (lam γ) * algebraMap R K (f γ) ^ N * (c α γ - c β γ) := by
          dsimp only [b]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          ring
      _ = (∑ γ : Fin m, algebraMap R K (lam γ) * algebraMap R K (f γ) ^ N) * c α β := by
          simp_rw [hsub]
          rw [← Finset.sum_mul]
      _ = algebraMap R K (∑ γ : Fin m, lam γ * f γ ^ N) * c α β := by
          simp only [map_sum, map_mul, map_pow]
      _ = c α β := by rw [hlam, map_one, one_mul]

/-- At any `(p, ιₚ)` on a number field `K ⊆ ℂ`, a finite basic open cover `{D(f α)}` of `Spec (𝓞 K)`
has some chart `α` with `‖ιₚ (f α)‖ = 1`, so `awaySubring (𝓞 K) K (f α)` maps into `valRingCp p`. -/
theorem exists_index_norm_eq_one_and_awaySubring_le {K : IntermediateField ℚ ℂ} [NumberField K]
    {m : ℕ} {f : Fin m → 𝓞 K} (hf : Ideal.span (Set.range f) = ⊤)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ∃ α : Fin m,
      ‖ιₚ (K.val (f α : K))‖ = 1 ∧
      ∀ x ∈ awaySubring (𝓞 K) K (f α), ‖ιₚ (K.val x)‖ ≤ 1 := by
  obtain ⟨c, hc⟩ := exists_partition_of_unity hf
  have h_le (α : Fin m) : ‖ιₚ (K.val (f α : K))‖ ≤ 1 :=
    New.norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom) (f α)
  have h_ex : ∃ α : Fin m, ‖ιₚ (K.val (f α : K))‖ = 1 := by
    by_contra hall
    push Not at hall
    have hlt (α : Fin m) : ‖ιₚ (K.val (f α : K))‖ < 1 := lt_of_le_of_ne (h_le α) (hall α)
    have hterm (α : Fin m) : ‖ιₚ (K.val (algebraMap (𝓞 K) K (c α * f α)))‖ < 1 := by
      rw [map_mul, map_mul, map_mul, norm_mul]
      have hc_le : ‖ιₚ (K.val (algebraMap (𝓞 K) K (c α)))‖ ≤ 1 :=
        New.norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom) (c α)
      calc ‖ιₚ (K.val (algebraMap (𝓞 K) K (c α)))‖ * ‖ιₚ (K.val (algebraMap (𝓞 K) K (f α)))‖
          ≤ 1 * ‖ιₚ (K.val (algebraMap (𝓞 K) K (f α)))‖ :=
            mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)
        _ < 1 := by simpa using hlt α
    have h1 : (1 : ℂ_[p]) = ∑ α : Fin m, ιₚ (K.val (algebraMap (𝓞 K) K (c α * f α))) := by
      have h_eq := congrArg (fun z : 𝓞 K ↦ ιₚ (K.val (algebraMap (𝓞 K) K z))) hc
      simpa only [map_sum, map_one] using h_eq.symm
    have h_norm1 : ‖(1 : ℂ_[p])‖ = 1 := norm_one
    have h_sum_lt : ‖∑ α : Fin m, ιₚ (K.val (algebraMap (𝓞 K) K (c α * f α)))‖ < 1 := by
      have hfin : ∀ s : Finset (Fin m),
          ‖∑ α ∈ s, ιₚ (K.val (algebraMap (𝓞 K) K (c α * f α)))‖ < 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hterm a) ih)
      exact hfin Finset.univ
    rw [← h1, h_norm1] at h_sum_lt
    exact lt_irrefl 1 h_sum_lt
  obtain ⟨α, hα⟩ := h_ex
  refine ⟨α, hα, fun x hx ↦ ?_⟩
  obtain ⟨n, a, ha⟩ := hx
  have h1 : ‖ιₚ (K.val (algebraMap (𝓞 K) K (f α) ^ n * x))‖ ≤ 1 := by
    rw [← ha]
    exact New.norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom) a
  rw [map_mul, map_pow, map_mul, map_pow, norm_mul, norm_pow] at h1
  simpa only [hα, one_pow, one_mul] using h1

/-- Ring homomorphism `awaySubring (𝓞 K) K (f α) →+* valRingCp p` when `‖ιₚ (f α)‖ = 1`. -/
def awaySubringToValRingCp {K : IntermediateField ℚ ℂ} [NumberField K]
    (p : ℕ) [Fact p.Prime] [PadicPlace p] {r : 𝓞 K}
    (hr : ‖ιₚ (K.val (r : K))‖ = 1) :
    awaySubring (𝓞 K) K r →+* valRingCp p where
  toFun x := ⟨ιₚ (K.val x.1), by
    obtain ⟨n, a, ha⟩ := x.2
    have h1 : ‖ιₚ (K.val (algebraMap (𝓞 K) K r ^ n * x.1))‖ ≤ 1 := by
      rw [← ha]
      exact New.norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom) a
    rw [map_mul, map_pow, map_mul, map_pow, norm_mul, norm_pow] at h1
    exact show ‖ιₚ (K.val x.1)‖ ≤ 1 by simpa only [hr, one_pow, one_mul] using h1⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

lemma awaySubringToValRingCp_comp_subtype {K : IntermediateField ℚ ℂ} [NumberField K]
    (p : ℕ) [Fact p.Prime] [PadicPlace p] {r : 𝓞 K} (hr : ‖ιₚ (K.val (r : K))‖ = 1)
    (x : awaySubring (𝓞 K) K r) :
    (valRingCp p).subtype (awaySubringToValRingCp p hr x) = ιₚ (K.val x.1) := rfl

section FormalSeriesGluing

variable {X : Type} [Fintype X] [DecidableEq X]

omit [Fintype X] in
private lemma degree_eq_one_iff_exists_single {d : X →₀ ℕ} :
    d.degree = 1 ↔ ∃ j : X, d = Finsupp.single j 1 := by
  constructor
  · intro hd
    have hne : d.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hempty
      simp [hempty] at hd
    obtain ⟨j, hj⟩ := hne
    have hdj_pos : 1 ≤ d j := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hj)
    have hle : d j ≤ d.degree := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
    have hdj : d j = 1 := by omega
    refine ⟨j, Finsupp.ext fun i ↦ ?_⟩
    by_cases hij : i = j
    · subst hij; simp [hdj]
    · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hij)]
      by_contra hdi
      have hi : i ∈ d.support := Finsupp.mem_support_iff.2 hdi
      have hsum : d i + d j ≤ d.degree := by
        have hsub : ({i, j} : Finset X) ⊆ d.support := Finset.insert_subset hi (Finset.singleton_subset_iff.2 hj)
        calc d i + d j = ∑ x ∈ ({i, j} : Finset X), d x := by rw [Finset.sum_pair hij]
          _ ≤ ∑ x ∈ d.support, d x := Finset.sum_le_sum_of_subset hsub
      omega
  · rintro ⟨j, rfl⟩
    simp

omit [Fintype X] [DecidableEq X] in
private lemma pow_mem_orderIdeal_of_const_zero {R' : Type} [CommRing R']
    {f : MvPowerSeries X R'} (hf : constantCoeff f = 0) (k : ℕ) :
    f ^ k ∈ orderIdeal X R' k := by
  induction k with
  | zero => intro β hβ; omega
  | succ k ihk =>
    rw [pow_succ]
    exact orderIdeal_mul_le k 1 (Ideal.mul_mem_mul ihk fun β hβ ↦ by
      have hβ0 : β = 0 := (Finsupp.degree_eq_zero_iff β).1 (by omega)
      subst hβ0; rw [coeff_zero_eq_constantCoeff]; exact hf)

omit [Fintype X] [DecidableEq X] in
private lemma finsuppProd_mem_orderIdeal_of_const_zero {R' : Type} [CommRing R']
    {A : X → MvPowerSeries X R'} (hA : ∀ i, constantCoeff (A i) = 0) (α : X →₀ ℕ) :
    (α.prod fun i k ↦ (A i) ^ k) ∈ orderIdeal X R' α.degree := by
  induction α using Finsupp.induction with
  | zero => simp only [Finsupp.prod_zero_index, map_zero]; intro β hβ; omega
  | single_add i k γ hi hk ih =>
    rw [Finsupp.prod_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [pow_add]),
      Finsupp.prod_single_index (by simp), map_add, Finsupp.degree_single]
    exact orderIdeal_mul_le k γ.degree (Ideal.mul_mem_mul (pow_mem_orderIdeal_of_const_zero (hA i) k) ih)

omit [Fintype X] [DecidableEq X] in
private lemma pow_sub_X_pow_mem_orderIdeal {R' : Type} [CommRing R']
    {f : MvPowerSeries X R'} {i : X} (hf0 : constantCoeff f = 0)
    (hfsub : f - MvPowerSeries.X i ∈ orderIdeal X R' 2) (r : ℕ) :
    f ^ r - (MvPowerSeries.X i : MvPowerSeries X R') ^ r ∈ orderIdeal X R' (r + 1) := by
  induction r with
  | zero => simp
  | succ r ihr =>
    have hid : f ^ (r + 1) - (MvPowerSeries.X i) ^ (r + 1) =
        (f ^ r - (MvPowerSeries.X i) ^ r) * f +
          (MvPowerSeries.X i) ^ r * (f - MvPowerSeries.X i) := by ring
    rw [hid]
    have hf1 : f ∈ orderIdeal X R' 1 := by
      simpa using pow_mem_orderIdeal_of_const_zero hf0 1
    have hXr : (MvPowerSeries.X i : MvPowerSeries X R') ^ r ∈ orderIdeal X R' r :=
      pow_mem_orderIdeal_of_const_zero (constantCoeff_X i) r
    have ht1 : (f ^ r - (MvPowerSeries.X i) ^ r) * f ∈ orderIdeal X R' (r + 1 + 1) :=
      orderIdeal_mul_le (r + 1) 1 (Ideal.mul_mem_mul ihr hf1)
    have ht2 : (MvPowerSeries.X i) ^ r * (f - MvPowerSeries.X i) ∈ orderIdeal X R' (r + 2) :=
      orderIdeal_mul_le r 2 (Ideal.mul_mem_mul hXr hfsub)
    exact add_mem ht1 (by simpa only [Nat.add_assoc] using ht2)

omit [Fintype X] [DecidableEq X] in
private lemma finsuppProd_sub_X_mem_orderIdeal {R' : Type} [CommRing R']
    {Φ : X → MvPowerSeries X R'} (hΦ0 : ∀ i, constantCoeff (Φ i) = 0)
    (hΦsub : ∀ i, Φ i - MvPowerSeries.X i ∈ orderIdeal X R' 2) (α : X →₀ ℕ) :
    (α.prod fun i k ↦ (Φ i) ^ k) - (α.prod fun i k ↦ (MvPowerSeries.X i : MvPowerSeries X R') ^ k) ∈
      orderIdeal X R' (α.degree + 1) := by
  induction α using Finsupp.induction with
  | zero => simp
  | single_add i k γ hi hk ih =>
    rw [Finsupp.prod_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [pow_add]),
      Finsupp.prod_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [pow_add]),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      map_add, Finsupp.degree_single]
    have h_Xγ : (γ.prod fun j m ↦ (MvPowerSeries.X j : MvPowerSeries X R') ^ m) ∈
        orderIdeal X R' γ.degree :=
      finsuppProd_mem_orderIdeal_of_const_zero constantCoeff_X γ
    have h_Φk : (Φ i) ^ k ∈ orderIdeal X R' k :=
      pow_mem_orderIdeal_of_const_zero (hΦ0 i) k
    have hid : (Φ i) ^ k * (γ.prod fun j m ↦ (Φ j) ^ m) -
        (MvPowerSeries.X i) ^ k * (γ.prod fun j m ↦ (MvPowerSeries.X j) ^ m) =
        (Φ i) ^ k * ((γ.prod fun j m ↦ (Φ j) ^ m) - (γ.prod fun j m ↦ (MvPowerSeries.X j) ^ m)) +
        ((Φ i) ^ k - (MvPowerSeries.X i) ^ k) * (γ.prod fun j m ↦ (MvPowerSeries.X j) ^ m) := by
      ring
    rw [hid]
    have ht1 : (Φ i) ^ k * ((γ.prod fun j m ↦ (Φ j) ^ m) -
        (γ.prod fun j m ↦ (MvPowerSeries.X j) ^ m)) ∈ orderIdeal X R' (k + (γ.degree + 1)) :=
      orderIdeal_mul_le k (γ.degree + 1) (Ideal.mul_mem_mul h_Φk ih)
    have ht2 : ((Φ i) ^ k - (MvPowerSeries.X i) ^ k) *
        (γ.prod fun j m ↦ (MvPowerSeries.X j) ^ m) ∈ orderIdeal X R' (k + 1 + γ.degree) :=
      orderIdeal_mul_le (k + 1) γ.degree
        (Ideal.mul_mem_mul (pow_sub_X_pow_mem_orderIdeal (hΦ0 i) (hΦsub i) k) h_Xγ)
    exact add_mem (by simpa only [Nat.add_assoc] using ht1)
      (by simpa only [Nat.add_right_comm, Nat.add_assoc] using ht2)

private lemma coeff_subst_identity_linear {R' : Type} [CommRing R']
    {Φ : X → MvPowerSeries X R'}
    (hΦ0 : ∀ i, constantCoeff (Φ i) = 0)
    (hΦ1 : ∀ i j, coeff (Finsupp.single j 1) (Φ i) = if i = j then 1 else 0)
    {n : ℕ} {H : MvPowerSeries X R'} (hH : H ∈ orderIdeal X R' n) :
    H.subst Φ - H ∈ orderIdeal X R' (n + 1) := by
  have hΦ_sub (i : X) : Φ i - MvPowerSeries.X i ∈ orderIdeal X R' 2 := by
    intro d hd
    rw [map_sub]
    by_cases hd0 : d.degree = 0
    · have hdz : d = 0 := (Finsupp.degree_eq_zero_iff d).1 hd0
      subst hdz
      rw [coeff_zero_eq_constantCoeff, hΦ0 i, constantCoeff_X, sub_self]
    · have hd1 : d.degree = 1 := by omega
      obtain ⟨j, rfl⟩ := degree_eq_one_iff_exists_single.1 hd1
      rw [hΦ1 i j, coeff_X]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij, Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]
  intro d hd
  rw [map_sub]
  by_cases hdn : d.degree < n
  · have hH_d : coeff d H = 0 := hH d hdn
    rw [hH_d, sub_zero, coeff_subst (hasSubst_of_constantCoeff_zero hΦ0)]
    apply finsum_eq_zero_of_forall_eq_zero
    intro α
    by_cases hα : α.degree < n
    · rw [hH α hα, zero_smul]
    · rw [finsuppProd_mem_orderIdeal_of_const_zero hΦ0 α d (by omega), smul_zero]
  · have hdeq : d.degree = n := by omega
    rw [coeff_subst (hasSubst_of_constantCoeff_zero hΦ0)]
    have h_single (α : X →₀ ℕ) :
        coeff α H • coeff d (α.prod fun i k ↦ (Φ i) ^ k) =
          if α = d then coeff d H else 0 := by
      by_cases hα_lt : α.degree < n
      · rw [hH α hα_lt, zero_smul, ite_eq_right (by rintro rfl; omega)]
      · by_cases hα_gt : n < α.degree
        · rw [finsuppProd_mem_orderIdeal_of_const_zero hΦ0 α d (by omega), smul_zero,
            ite_eq_right (by rintro rfl; omega)]
        · have hα_eq : α.degree = n := by omega
          have h_diff_prod := finsuppProd_sub_X_mem_orderIdeal hΦ0 hΦ_sub α
          have hc_eq : coeff d (α.prod fun i k ↦ (Φ i) ^ k) =
              coeff d (α.prod fun i k ↦ (MvPowerSeries.X i : MvPowerSeries X R') ^ k) :=
            sub_eq_zero.1 (by rw [← map_sub]; exact h_diff_prod d (by omega))
          have h_mon : (α.prod fun i k ↦ (MvPowerSeries.X i : MvPowerSeries X R') ^ k) =
              monomial α (1 : R') := (MvPowerSeries.monomial_one_eq α).symm
          rw [hc_eq, h_mon, coeff_monomial]
          by_cases h : α = d
          · subst h; simp
          · simp [h, Ne.symm h]
    simp_rw [h_single]
    rw [finsum_eq_single d (f := fun α ↦ if α = d then coeff d H else 0) (fun α hα ↦ ite_eq_right hα),
      ite_eq_left rfl, sub_self]

/-- Helper: extracting the homogeneous degree-`n` part of a power series over `K`. -/
def homogPart {R' : Type} [CommRing R'] (n : ℕ) (f : MvPowerSeries X R') : MvPowerSeries X R' :=
  fun d ↦ if d.degree = n then coeff d f else 0

omit [Fintype X] [DecidableEq X] in
lemma coeff_homogPart {R' : Type} [CommRing R'] (n : ℕ) (f : MvPowerSeries X R') (d : X →₀ ℕ) :
    coeff d (homogPart n f) = if d.degree = n then coeff d f else 0 := rfl

omit [Fintype X] [DecidableEq X] in
lemma homogPart_mem_orderIdeal {R' : Type} [CommRing R'] (n : ℕ) (f : MvPowerSeries X R') :
    homogPart n f ∈ orderIdeal X R' n := by
  intro d hd
  rw [coeff_homogPart, ite_eq_right (by omega)]

omit [DecidableEq X] in
/-- Helper: coefficients of `f.subst g` lie in any subring `S ≤ K` containing the coefficients of
`f` and `g`. -/
lemma coeff_subst_mem_subring (S : Subring K) {f : MvPowerSeries X K} {g : X → MvPowerSeries X K}
    (hg0 : ∀ i, constantCoeff (g i) = 0)
    (hfS : ∀ d, coeff d f ∈ S) (hgS : ∀ i d, coeff d (g i) ∈ S) (d : X →₀ ℕ) :
    coeff d (f.subst g) ∈ S := by
  let fS : MvPowerSeries X S := fun α ↦ ⟨coeff α f, hfS α⟩
  let gS : X → MvPowerSeries X S := fun i α ↦ ⟨coeff α (g i), hgS i α⟩
  have hf_eq : fS.map S.subtype = f := by ext α; rfl
  have hg_eq (i : X) : (gS i).map S.subtype = g i := by ext α; rfl
  have hgS0 (i : X) : constantCoeff (gS i) = 0 := Subtype.ext (hg0 i)
  have hsub : (fS.subst gS).map S.subtype = f.subst g := by
    rw [map_subst (hasSubst_of_constantCoeff_zero hgS0), hf_eq]
    rfl
  rw [← hsub, coeff_map]
  exact (coeff d (fS.subst gS)).2

omit [Fintype X] [DecidableEq X] in
/-- Helper: coefficients of `f * g` lie in any subring `S ≤ K` containing those of `f` and `g`. -/
lemma coeff_mul_mem_subring (S : Subring K) {f g : MvPowerSeries X K}
    (hfS : ∀ d, coeff d f ∈ S) (hgS : ∀ d, coeff d g ∈ S) (d : X →₀ ℕ) :
    coeff d (f * g) ∈ S := by
  let fS : MvPowerSeries X S := fun α ↦ ⟨coeff α f, hfS α⟩
  let gS : MvPowerSeries X S := fun α ↦ ⟨coeff α g, hgS α⟩
  have hmul : (fS * gS).map S.subtype = f * g := by
    rw [map_mul]; rfl
  rw [← hmul, coeff_map]
  exact (coeff d (fS * gS)).2

/-- **Degree-by-degree Čech splitting of a formal coordinate 1-cocycle over `Spec R`:**
given a centered formal coordinate 1-cocycle `Φ α β : X → MvPowerSeries X K` with identity linear
part and coefficients in `awaySubring R K (f α * f β)`, constructs `Ψ α : X → MvPowerSeries X K`
with identity linear part and coefficients in `awaySubring R K (f α)` satisfying
`(Ψ α i).subst (Φ α β) = Ψ β i` to ALL orders (zero denominators!). -/
theorem exists_split_formalCoord_cocycle {m : ℕ} {f : Fin m → R} (hf : Ideal.span (Set.range f) = ⊤)
    (Φ : Fin m → Fin m → X → MvPowerSeries X K)
    (hΦ0 : ∀ α β i, constantCoeff (Φ α β i) = 0)
    (hΦ1 : ∀ α β i j, coeff (Finsupp.single j 1) (Φ α β i) = if i = j then 1 else 0)
    (hΦ_mem : ∀ α β i d, coeff d (Φ α β i) ∈ awaySubring R K (f α * f β))
    (hΦ_coc : ∀ α β γ i, (Φ α β i).subst (Φ β γ) = Φ α γ i) :
    ∃ Ψ : Fin m → X → MvPowerSeries X K,
      (∀ α i, constantCoeff (Ψ α i) = 0) ∧
      (∀ α i j, coeff (Finsupp.single j 1) (Ψ α i) = if i = j then 1 else 0) ∧
      (∀ α i d, coeff d (Ψ α i) ∈ awaySubring R K (f α)) ∧
      (∀ α β i, (Ψ α i).subst (Φ α β) = Ψ β i) := by
  -- Induction state at stage `n`: `Ψ_n` matches `Ψ_n α ∘ Φ α β ≡ Ψ_n β (mod deg n + 2)`.
  let Good (n : ℕ) (Ψ : Fin m → X → MvPowerSeries X K) : Prop :=
    (∀ α i, constantCoeff (Ψ α i) = 0) ∧
    (∀ α i j, coeff (Finsupp.single j 1) (Ψ α i) = if i = j then 1 else 0) ∧
    (∀ α i d, coeff d (Ψ α i) ∈ awaySubring R K (f α)) ∧
    (∀ α β i, (Ψ α i).subst (Φ α β) - Ψ β i ∈ orderIdeal X K (n + 2))
  -- Base case `n = 0`: `Ψ_0 α i = X i`.
  have hbase : Good 0 (fun _ i ↦ MvPowerSeries.X i) := by
    refine ⟨fun _ i ↦ constantCoeff_X i, fun _ i j ↦ ?_, fun α i d ↦ ?_, fun α β i d hd ↦ ?_⟩
    · rw [coeff_X]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij, Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]
    · rw [coeff_X]
      split_ifs
      · exact (awaySubring R K (f α)).one_mem
      · exact (awaySubring R K (f α)).zero_mem
    · rw [map_sub, subst_X (hasSubst_of_constantCoeff_zero (hΦ0 α β))]
      by_cases hd0 : d.degree = 0
      · have hdz : d = 0 := (Finsupp.degree_eq_zero_iff d).1 hd0
        subst hdz; rw [coeff_zero_eq_constantCoeff, hΦ0, constantCoeff_X, sub_self]
      · have hd1 : d.degree = 1 := by omega
        obtain ⟨j, rfl⟩ := degree_eq_one_iff_exists_single.1 hd1
        rw [hΦ1 α β i j, coeff_X]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij, Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]
  -- Inductive step: given `Good n Ψ`, produce `Ψ'` with `Good (n + 1) Ψ'` and `Ψ' - Ψ ∈ orderIdeal (n + 2)`.
  have hstep : ∀ (n : ℕ) (Ψ : Fin m → X → MvPowerSeries X K), Good n Ψ →
      ∃ Ψ' : Fin m → X → MvPowerSeries X K,
        Good (n + 1) Ψ' ∧ ∀ α i, Ψ' α i - Ψ α i ∈ orderIdeal X K (n + 2) := by
    intro n Ψ ⟨hΨ0, hΨ1, hΨ_mem, hΨ_mod⟩
    -- For each `i` and each monomial `d` of degree `n + 2`, the discrepancy is an additive 1-cocycle.
    have hc_ex (i : X) (d : X →₀ ℕ) (hd : d.degree = n + 2) :
        ∃ b : Fin m → K,
          (∀ α, b α ∈ awaySubring R K (f α)) ∧
          (∀ α β, b α - b β = coeff d ((Ψ α i).subst (Φ α β) - Ψ β i)) := by
      refine exists_split_additive_cocycle hf
        (fun α β ↦ coeff d ((Ψ α i).subst (Φ α β) - Ψ β i)) (fun α β ↦ ?_) (fun α β γ ↦ ?_)
      · rw [map_sub]
        refine (awaySubring R K (f α * f β)).sub_mem ?_ ?_
        · exact coeff_subst_mem_subring (awaySubring R K (f α * f β)) (hΦ0 α β)
            (fun e ↦ awaySubring_le_mul_left (f α) (f β) (hΨ_mem α i e))
            (fun j e ↦ hΦ_mem α β j e) d
        · exact awaySubring_le_mul_right (f α) (f β) (hΨ_mem β i d)
      · -- Cocycle identity in degree `n + 2`:
        -- `Δ_{α β} ∘ Φ_{β γ} = Δ_{α γ} - Δ_{β γ}` and `Δ_{α β} ∘ Φ_{β γ} ≡ Δ_{α β} (mod n + 3)`.
        let Δ (u v : Fin m) : MvPowerSeries X K := (Ψ u i).subst (Φ u v) - Ψ v i
        have hcomp : (Δ α β).subst (Φ β γ) = Δ α γ - Δ β γ := by
          have hs := hasSubst_of_constantCoeff_zero (hΦ0 β γ)
          dsimp only [Δ]
          rw [← substAlgHom_apply hs, map_sub, substAlgHom_apply, substAlgHom_apply,
            subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (hΦ0 α β)) hs]
          have hΦ_eq : (fun j ↦ (Φ α β j).subst (Φ β γ)) = Φ α γ := funext (hΦ_coc α β γ)
          rw [hΦ_eq]
          ring
        have hmod := coeff_subst_identity_linear (hΦ0 β γ) (hΦ1 β γ) (hΨ_mod α β i) d (by omega)
        rw [map_sub] at hmod
        have heq1 : coeff d ((Δ α β).subst (Φ β γ)) = coeff d (Δ α β) := sub_eq_zero.1 hmod
        rw [hcomp, map_sub] at heq1
        linear_combination -heq1
    let bFun (α : Fin m) (i : X) (d : X →₀ ℕ) : K :=
      if hd : d.degree = n + 2 then (hc_ex i d hd).choose α else 0
    have hb_mem (α : Fin m) (i : X) (d : X →₀ ℕ) : bFun α i d ∈ awaySubring R K (f α) := by
      dsimp only [bFun]
      split_ifs with hd
      · exact (hc_ex i d hd).choose_spec.1 α
      · exact (awaySubring R K (f α)).zero_mem
    have hb_diff (α β : Fin m) (i : X) (d : X →₀ ℕ) (hd : d.degree = n + 2) :
        bFun α i d - bFun β i d = coeff d ((Ψ α i).subst (Φ α β) - Ψ β i) := by
      simp only [bFun, dite_eq_left hd]
      exact (hc_ex i d hd).choose_spec.2 α β
    let B (α : Fin m) (i : X) : MvPowerSeries X K := fun d ↦ bFun α i d
    have hB_ord (α : Fin m) (i : X) : B α i ∈ orderIdeal X K (n + 2) := by
      intro d hd
      change bFun α i d = 0
      have hne : d.degree ≠ n + 2 := ne_of_lt hd
      simp only [bFun, dite_eq_right hne]
    let Ψ' (α : Fin m) (i : X) : MvPowerSeries X K := Ψ α i - B α i
    refine ⟨Ψ', ⟨fun α i ↦ ?_, fun α i j ↦ ?_, fun α i d ↦ ?_, fun α β i d hd ↦ ?_⟩, fun α i ↦ ?_⟩
    · rw [map_sub, hΨ0 α i, ← coeff_zero_eq_constantCoeff, hB_ord α i 0 (by simp), sub_zero]
    · rw [map_sub, hΨ1 α i j, hB_ord α i (Finsupp.single j 1) (by simp), sub_zero]
    · rw [map_sub]
      exact (awaySubring R K (f α)).sub_mem (hΨ_mem α i d) (hb_mem α i d)
    · have hs := hasSubst_of_constantCoeff_zero (hΦ0 α β)
      have h_eq : (Ψ' α i).subst (Φ α β) - Ψ' β i =
          ((Ψ α i).subst (Φ α β) - Ψ β i) - ((B α i).subst (Φ α β) - B α i) - (B α i - B β i) := by
        have hsub : (Ψ α i - B α i).subst (Φ α β) = (Ψ α i).subst (Φ α β) - (B α i).subst (Φ α β) := by
          rw [← substAlgHom_apply hs, map_sub, substAlgHom_apply, substAlgHom_apply]
        dsimp only [Ψ']
        rw [hsub]
        ring
      rw [h_eq, map_sub, map_sub]
      have hB_shift : coeff d ((B α i).subst (Φ α β) - B α i) = 0 :=
        coeff_subst_identity_linear (hΦ0 α β) (hΦ1 α β) (hB_ord α i) d hd
      rw [hB_shift, sub_zero]
      by_cases hdn : d.degree < n + 2
      · rw [hΨ_mod α β i d hdn, map_sub, hB_ord α i d hdn, hB_ord β i d hdn, sub_zero, sub_zero]
      · have hdeq : d.degree = n + 2 := by omega
        rw [map_sub]
        change coeff d ((Ψ α i).subst (Φ α β) - Ψ β i) - (bFun α i d - bFun β i d) = 0
        rw [hb_diff α β i d hdeq, sub_self]
    · have hsub_eq : Ψ' α i - Ψ α i = -B α i := by dsimp only [Ψ']; ring
      rw [hsub_eq]
      exact (orderIdeal X K (n + 2)).neg_mem (hB_ord α i)
  -- Build the sequence `seq : ℕ → {Ψ // Good n Ψ}` by recursion.
  let seq : (n : ℕ) → {Ψ : Fin m → X → MvPowerSeries X K // Good n Ψ} :=
    Nat.rec ⟨_, hbase⟩ fun n ⟨Ψ, hΨ⟩ ↦
      ⟨(hstep n Ψ hΨ).choose, (hstep n Ψ hΨ).choose_spec.1⟩
  have h_cauchy (α : Fin m) (i : X) (n : ℕ) :
      (seq (n + 1)).1 α i - (seq n).1 α i ∈ orderIdeal X K (n + 2) :=
    (hstep n (seq n).1 (seq n).2).choose_spec.2 α i
  have h_cauchy' (α : Fin m) (i : X) (n : ℕ) :
      (seq (n + 1)).1 α i - (seq n).1 α i ∈ orderIdeal X K n :=
    orderIdeal_antitone (by omega) (h_cauchy α i n)
  -- Take the coordinatewise limit using `exists_forall_sub_mem_orderIdeal`.
  choose Ψ hΨ_lim using fun (α : Fin m) (i : X) ↦
    exists_forall_sub_mem_orderIdeal (fun n ↦ (seq n).1 α i) (h_cauchy' α i)
  refine ⟨Ψ, fun α i ↦ ?_, fun α i j ↦ ?_, fun α i d ↦ ?_, fun α β i ↦ ?_⟩
  · have h1 := hΨ_lim α i 1 0 (by simp)
    rw [map_sub, coeff_zero_eq_constantCoeff, (seq 1).2.1 α i, sub_zero] at h1
    exact h1
  · have h1 := hΨ_lim α i 2 (Finsupp.single j 1) (by simp)
    rw [map_sub, (seq 2).2.2.1 α i j] at h1
    exact sub_eq_zero.1 h1
  · have h1 := hΨ_lim α i (d.degree + 1) d (Nat.lt_succ_self _)
    rw [map_sub] at h1
    rw [sub_eq_zero.1 h1]
    exact (seq (d.degree + 1)).2.2.2.1 α i d
  · refine eq_of_forall_sub_mem_orderIdeal fun n ↦ ?_
    have hdiff_sub : (Ψ α i - (seq n).1 α i).subst (Φ α β) ∈ orderIdeal X K n := by
      have h1 := coeff_subst_identity_linear (hΦ0 α β) (hΦ1 α β) (hΨ_lim α i n)
      have h2 := orderIdeal_antitone (Nat.le_succ n) h1
      have h3 := add_mem h2 (hΨ_lim α i n)
      simpa only [sub_add_cancel] using h3
    have hs := hasSubst_of_constantCoeff_zero (hΦ0 α β)
    have hsub_lin : (Ψ α i).subst (Φ α β) - ((seq n).1 α i).subst (Φ α β) ∈ orderIdeal X K n := by
      have heq : (Ψ α i - (seq n).1 α i).subst (Φ α β) =
          (Ψ α i).subst (Φ α β) - ((seq n).1 α i).subst (Φ α β) := by
        rw [← substAlgHom_apply hs, map_sub, substAlgHom_apply, substAlgHom_apply]
      rwa [heq] at hdiff_sub
    have hmid : ((seq n).1 α i).subst (Φ α β) - (seq n).1 β i ∈ orderIdeal X K n :=
      orderIdeal_antitone (by omega) ((seq n).2.2.2.2 α β i)
    have hright : (seq n).1 β i - Ψ β i ∈ orderIdeal X K n := by
      simpa only [neg_sub] using (orderIdeal X K n).neg_mem (hΨ_lim β i n)
    have htot := add_mem (add_mem hsub_lin hmid) hright
    have heq : ((Ψ α i).subst (Φ α β) - ((seq n).1 α i).subst (Φ α β)) +
        (((seq n).1 α i).subst (Φ α β) - (seq n).1 β i) +
        ((seq n).1 β i - Ψ β i) = (Ψ α i).subst (Φ α β) - Ψ β i := by ring
    rwa [heq] at htot

/-- **Two-sided formal inverse in `awaySubring R K r`:** any centered formal coordinate tuple
`Ψ : X → MvPowerSeries X K` with identity linear part and coefficients in `awaySubring R K r`
has a two-sided formal inverse `Ψ_inv` whose coefficients also lie in `awaySubring R K r`. -/
theorem exists_subst_inv_awaySubring {r : R} (Ψ : X → MvPowerSeries X K)
    (hΨ0 : ∀ i, constantCoeff (Ψ i) = 0)
    (hΨ1 : ∀ i j, coeff (Finsupp.single j 1) (Ψ i) = if i = j then 1 else 0)
    (hΨ_mem : ∀ i d, coeff d (Ψ i) ∈ awaySubring R K r) :
    ∃ Ψ_inv : X → MvPowerSeries X K,
      (∀ i, constantCoeff (Ψ_inv i) = 0) ∧
      (∀ i j, coeff (Finsupp.single j 1) (Ψ_inv i) = if i = j then 1 else 0) ∧
      (∀ i d, coeff d (Ψ_inv i) ∈ awaySubring R K r) ∧
      (∀ i, (Ψ i).subst Ψ_inv = MvPowerSeries.X i) ∧
      (∀ i, (Ψ_inv i).subst Ψ = MvPowerSeries.X i) := by
  let S := awaySubring R K r
  let ΨS : X → MvPowerSeries X S := fun i d ↦ ⟨coeff d (Ψ i), hΨ_mem i d⟩
  have hΨS0 (i : X) : constantCoeff (ΨS i) = 0 := Subtype.ext (hΨ0 i)
  have hΨS_mat : (Matrix.of fun i j : X ↦ coeff (Finsupp.single j 1) (ΨS i)) = 1 := by
    ext i j
    change coeff (Finsupp.single j 1) (Ψ i) = ((1 : Matrix X X S) i j : K)
    rw [hΨ1 i j, Matrix.one_apply]
    split_ifs <;> rfl
  have hΨS_det : IsUnit (Matrix.of fun i j : X ↦ coeff (Finsupp.single j 1) (ΨS i)).det := by
    rw [hΨS_mat, Matrix.det_one]; exact isUnit_one
  obtain ⟨GS, hGS0, hGS_right, hGS_left⟩ :=
    New.MarkedFrame.exists_subst_inv_of_isUnit_det ΨS hΨS0 hΨS_det
  let Ψ_inv (i : X) : MvPowerSeries X K := (GS i).map S.subtype
  have hΨ_eq (i : X) : (ΨS i).map S.subtype = Ψ i := by ext d; rfl
  have h_right (i : X) : (Ψ i).subst Ψ_inv = MvPowerSeries.X i := by
    have h1 := congrArg (MvPowerSeries.map S.subtype) (hGS_right i)
    rw [map_subst (hasSubst_of_constantCoeff_zero hGS0), map_X, hΨ_eq i] at h1
    exact h1
  have h_left (i : X) : (Ψ_inv i).subst Ψ = MvPowerSeries.X i := by
    have h1 := congrArg (MvPowerSeries.map S.subtype) (hGS_left i)
    rw [map_subst (hasSubst_of_constantCoeff_zero hΨS0), map_X] at h1
    simpa only [hΨ_eq] using h1
  have h_inv0 (i : X) : constantCoeff (Ψ_inv i) = 0 := by
    rw [constantCoeff_map, hGS0 i, map_zero]
  have h_inv1 (i j : X) : coeff (Finsupp.single j 1) (Ψ_inv i) = if i = j then 1 else 0 := by
    have hmod := coeff_subst_identity_linear hΨ0 hΨ1 (n := 1) (H := Ψ_inv i) (fun d hd ↦ by
      have hdz : d = 0 := (Finsupp.degree_eq_zero_iff d).1 (by omega)
      subst hdz; rw [coeff_zero_eq_constantCoeff]; exact h_inv0 i)
    have h1 := hmod (Finsupp.single j 1) (by simp)
    rw [h_left i, map_sub, coeff_X] at h1
    have h2 : coeff (Finsupp.single j 1) (Ψ_inv i) =
        if Finsupp.single j 1 = Finsupp.single i 1 then 1 else 0 := (sub_eq_zero.1 h1).symm
    rw [h2]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0), eq_comm]
  exact ⟨Ψ_inv, h_inv0, h_inv1, fun i d ↦ by rw [coeff_map]; exact (coeff d (GS i)).2, h_right, h_left⟩

omit [Fintype X] in
/-- **Degree-by-degree Čech splitting of a multiplicative unit power-series 1-cocycle over `Spec R`:**
given `w α β ∈ (MvPowerSeries X K)ˣ` with `constantCoeff (w α β) = 1`, coefficients in
`awaySubring R K (f α * f β)`, and `w α β * w β γ = w α γ`, constructs `v α : MvPowerSeries X K`
with `constantCoeff (v α) = 1`, coefficients in `awaySubring R K (f α)`, and `v α * w α β = v β`
to ALL orders (zero denominators!). -/
theorem exists_split_unitSeries_cocycle {m : ℕ} {f : Fin m → R} (hf : Ideal.span (Set.range f) = ⊤)
    (w : Fin m → Fin m → MvPowerSeries X K)
    (hw0 : ∀ α β, constantCoeff (w α β) = 1)
    (hw_mem : ∀ α β d, coeff d (w α β) ∈ awaySubring R K (f α * f β))
    (hw_coc : ∀ α β γ, w α β * w β γ = w α γ) :
    ∃ v : Fin m → MvPowerSeries X K,
      (∀ α, constantCoeff (v α) = 1) ∧
      (∀ α d, coeff d (v α) ∈ awaySubring R K (f α)) ∧
      (∀ α β, v α * w α β = v β) := by
  -- Helper: inverse of a series with `constantCoeff = 1` over any subring `S ≤ K`.
  have inv_in_subring : ∀ (S : Subring K) (u : MvPowerSeries X K),
      constantCoeff u = 1 → (∀ d, coeff d u ∈ S) →
      ∃ u_inv : MvPowerSeries X K,
        constantCoeff u_inv = 1 ∧ (∀ d, coeff d u_inv ∈ S) ∧ u * u_inv = 1 := by
    intro S u hu0 huS
    let uS : MvPowerSeries X S := fun d ↦ ⟨coeff d u, huS d⟩
    have huS_c : constantCoeff uS = 1 := Subtype.ext hu0
    have huS_unit : IsUnit uS := MvPowerSeries.isUnit_iff_constantCoeff.2 (huS_c ▸ isUnit_one)
    let uS_inv : MvPowerSeries X S := huS_unit.unit.inv
    refine ⟨uS_inv.map S.subtype, ?_, fun d ↦ by rw [coeff_map]; exact (coeff d uS_inv).2, ?_⟩
    · have hmul := congrArg (fun z : MvPowerSeries X S ↦ constantCoeff z) huS_unit.unit.val_inv
      rw [map_mul, map_one] at hmul
      rw [show huS_unit.unit.val = uS from rfl, huS_c, one_mul] at hmul
      rw [constantCoeff_map, show uS_inv = huS_unit.unit.inv from rfl, hmul, map_one]
    · have hmul := congrArg (MvPowerSeries.map S.subtype) huS_unit.unit.val_inv
      rw [map_mul, map_one] at hmul
      have hu_eq : uS.map S.subtype = u := by ext d; rfl
      simpa only [show huS_unit.unit.val = uS from rfl, hu_eq] using hmul
  let Good (n : ℕ) (v : Fin m → MvPowerSeries X K) : Prop :=
    (∀ α, constantCoeff (v α) = 1) ∧
    (∀ α d, coeff d (v α) ∈ awaySubring R K (f α)) ∧
    (∀ α β, v α * w α β - v β ∈ orderIdeal X K (n + 1))
  have hbase : Good 0 (fun _ ↦ 1) := by
    refine ⟨fun _ ↦ map_one _, fun α d ↦ ?_, fun α β d hd ↦ ?_⟩
    · rw [coeff_one]; split_ifs
      · exact (awaySubring R K (f α)).one_mem
      · exact (awaySubring R K (f α)).zero_mem
    · have hdz : d = 0 := (Finsupp.degree_eq_zero_iff d).1 (by omega)
      subst hdz
      rw [map_sub, one_mul, coeff_zero_eq_constantCoeff, hw0, map_one, sub_self]
  have hstep : ∀ (n : ℕ) (v : Fin m → MvPowerSeries X K), Good n v →
      ∃ v' : Fin m → MvPowerSeries X K,
        Good (n + 1) v' ∧ ∀ α, v' α - v α ∈ orderIdeal X K (n + 1) := by
    intro n v ⟨hv0, hv_mem, hv_mod⟩
    choose v_inv hv_inv0 hv_inv_mem hv_inv_mul using fun α ↦
      inv_in_subring (awaySubring R K (f α)) (v α) (hv0 α) (hv_mem α)
    let u (α β : Fin m) : MvPowerSeries X K := v α * w α β * v_inv β - 1
    have hu_ord (α β : Fin m) : u α β ∈ orderIdeal X K (n + 1) := by
      have hid : u α β = (v α * w α β - v β) * v_inv β := by
        dsimp only [u]; rw [sub_mul, hv_inv_mul β]
      rw [hid]
      exact (orderIdeal X K (n + 1)).mul_mem_right _ (hv_mod α β)
    have hu_mem (α β : Fin m) (d : X →₀ ℕ) : coeff d (u α β) ∈ awaySubring R K (f α * f β) := by
      dsimp only [u]
      rw [map_sub]
      refine (awaySubring R K (f α * f β)).sub_mem ?_ ?_
      · refine coeff_mul_mem_subring (awaySubring R K (f α * f β))
          (coeff_mul_mem_subring _ (fun e ↦ awaySubring_le_mul_left _ _ (hv_mem α e)) (hw_mem α β))
          (fun e ↦ awaySubring_le_mul_right _ _ (hv_inv_mem β e)) d
      · rw [coeff_one]; split_ifs
        · exact (awaySubring R K (f α * f β)).one_mem
        · exact (awaySubring R K (f α * f β)).zero_mem
    have hc_ex (d : X →₀ ℕ) (hd : d.degree = n + 1) :
        ∃ b : Fin m → K,
          (∀ α, b α ∈ awaySubring R K (f α)) ∧
          (∀ α β, b α - b β = coeff d (u α β)) := by
      refine exists_split_additive_cocycle hf (fun α β ↦ coeff d (u α β))
        (fun α β ↦ hu_mem α β d) (fun α β γ ↦ ?_)
      have hprod : (1 + u α β) * (1 + u β γ) = 1 + u α γ := by
        have h1 (a b : Fin m) : 1 + u a b = v a * w a b * v_inv b := by dsimp only [u]; ring
        rw [h1, h1, h1]
        calc v α * w α β * v_inv β * (v β * w β γ * v_inv γ)
            = v α * w α β * (v β * v_inv β) * w β γ * v_inv γ := by ring
          _ = v α * (w α β * w β γ) * v_inv γ := by rw [hv_inv_mul β]; ring
          _ = v α * w α γ * v_inv γ := by rw [hw_coc α β γ]
      have hdiff : u α β + u β γ - u α γ = -(u α β * u β γ) := by
        generalize u α β = a, u β γ = b, u α γ = c at hprod ⊢
        linear_combination hprod
      have hmul_ord : u α β * u β γ ∈ orderIdeal X K (n + 2) :=
        orderIdeal_antitone (by omega)
          (orderIdeal_mul_le (n + 1) (n + 1) (Ideal.mul_mem_mul (hu_ord α β) (hu_ord β γ)))
      have hzero := (orderIdeal X K (n + 2)).neg_mem hmul_ord d (by omega)
      rw [← hdiff, map_sub, map_add] at hzero
      exact sub_eq_zero.1 hzero
    let bFun (α : Fin m) (d : X →₀ ℕ) : K := if hd : d.degree = n + 1 then (hc_ex d hd).choose α else 0
    have hb_mem (α : Fin m) (d : X →₀ ℕ) : bFun α d ∈ awaySubring R K (f α) := by
      dsimp only [bFun]; split_ifs with hd
      · exact (hc_ex d hd).choose_spec.1 α
      · exact (awaySubring R K (f α)).zero_mem
    let B (α : Fin m) : MvPowerSeries X K := fun d ↦ bFun α d
    have hB_ord (α : Fin m) : B α ∈ orderIdeal X K (n + 1) := by
      intro d hd; change bFun α d = 0; have hne : d.degree ≠ n + 1 := ne_of_lt hd
      simp only [bFun, dite_eq_right hne]
    let v' (α : Fin m) : MvPowerSeries X K := v α * (1 - B α)
    refine ⟨v', ⟨fun α ↦ ?_, fun α d ↦ ?_, fun α β d hd ↦ ?_⟩, fun α ↦ ?_⟩
    · rw [map_mul, hv0 α, one_mul, map_sub, map_one, ← coeff_zero_eq_constantCoeff,
        hB_ord α 0 (by simp), sub_zero]
    · refine coeff_mul_mem_subring (awaySubring R K (f α)) (hv_mem α) (fun e ↦ ?_) d
      rw [map_sub]
      refine (awaySubring R K (f α)).sub_mem ?_ (hb_mem α e)
      rw [coeff_one]; split_ifs
      · exact (awaySubring R K (f α)).one_mem
      · exact (awaySubring R K (f α)).zero_mem
    · -- Compute `v' α * w α β - v' β = v β * ((1 + u α β) * (1 - B α) - (1 - B β))`!
      have hid : v' α * w α β - v' β =
          v β * (u α β - (B α - B β) - u α β * B α) := by
        dsimp only [v']
        have hvw : v α * w α β = v β * (1 + u α β) := by
          dsimp only [u]
          calc v α * w α β = v α * w α β * (v β * v_inv β) := by rw [hv_inv_mul β, mul_one]
            _ = v β * (1 + (v α * w α β * v_inv β - 1)) := by ring
        calc v α * (1 - B α) * w α β - v β * (1 - B β)
            = (v α * w α β) * (1 - B α) - v β * (1 - B β) := by ring
          _ = v β * (1 + u α β) * (1 - B α) - v β * (1 - B β) := by rw [hvw]
          _ = v β * (u α β - (B α - B β) - u α β * B α) := by ring
      have h_inner : u α β - (B α - B β) - u α β * B α ∈ orderIdeal X K (n + 2) := by
        have h_uB : u α β * B α ∈ orderIdeal X K (n + 2) :=
          orderIdeal_antitone (by omega)
            (orderIdeal_mul_le (n + 1) (n + 1) (Ideal.mul_mem_mul (hu_ord α β) (hB_ord α)))
        refine (orderIdeal X K (n + 2)).sub_mem ?_ h_uB
        intro e he
        rw [map_sub, map_sub]
        by_cases hen : e.degree < n + 1
        · have hu_e : coeff e (u α β) = 0 := hu_ord α β e hen
          dsimp only [u] at hu_e
          rw [map_sub] at hu_e
          rw [hu_e, map_sub, hB_ord α e hen, hB_ord β e hen, sub_zero, sub_zero]
        · have heeq : e.degree = n + 1 := by omega
          change coeff e (u α β) - (bFun α e - bFun β e) = 0
          simp only [bFun, dite_eq_left heeq]
          rw [(hc_ex e heeq).choose_spec.2 α β, sub_self]
      rw [hid]
      exact (orderIdeal X K (n + 2)).mul_mem_left (v β) h_inner d hd
    · have heq : v' α - v α = -(v α * B α) := by dsimp only [v']; ring
      rw [heq]
      exact (orderIdeal X K (n + 1)).neg_mem ((orderIdeal X K (n + 1)).mul_mem_left (v α) (hB_ord α))
  let seq : (n : ℕ) → {v : Fin m → MvPowerSeries X K // Good n v} :=
    Nat.rec ⟨_, hbase⟩ fun n ⟨v, hv⟩ ↦
      ⟨(hstep n v hv).choose, (hstep n v hv).choose_spec.1⟩
  have h_cauchy (α : Fin m) (n : ℕ) : (seq (n + 1)).1 α - (seq n).1 α ∈ orderIdeal X K n :=
    orderIdeal_antitone (Nat.le_succ n) ((hstep n (seq n).1 (seq n).2).choose_spec.2 α)
  choose v hv_lim using fun α : Fin m ↦
    exists_forall_sub_mem_orderIdeal (fun n ↦ (seq n).1 α) (h_cauchy α)
  refine ⟨v, fun α ↦ ?_, fun α d ↦ ?_, fun α β ↦ ?_⟩
  · have h1 := hv_lim α 1 0 (by simp)
    rw [map_sub, coeff_zero_eq_constantCoeff, (seq 1).2.1 α] at h1
    exact sub_eq_zero.1 h1
  · have h1 := hv_lim α (d.degree + 1) d (Nat.lt_succ_self _)
    rw [map_sub] at h1
    rw [sub_eq_zero.1 h1]
    exact (seq (d.degree + 1)).2.2.1 α d
  · refine eq_of_forall_sub_mem_orderIdeal fun n ↦ ?_
    have h1 : (v α - (seq n).1 α) * w α β ∈ orderIdeal X K n :=
      (orderIdeal X K n).mul_mem_right (w α β) (hv_lim α n)
    have h2 : (seq n).1 α * w α β - (seq n).1 β ∈ orderIdeal X K n :=
      orderIdeal_antitone (Nat.le_succ n) ((seq n).2.2.2 α β)
    have h3 : (seq n).1 β - v β ∈ orderIdeal X K n := by
      simpa only [neg_sub] using (orderIdeal X K n).neg_mem (hv_lim β n)
    have htot := add_mem (add_mem h1 h2) h3
    have heq : (v α - (seq n).1 α) * w α β + ((seq n).1 α * w α β - (seq n).1 β) +
        ((seq n).1 β - v β) = v α * w α β - v β := by ring
    rwa [heq] at htot

end FormalSeriesGluing

end CechGluing

/-! ## §2. Finite Affine Étale Line-Trivializing Cover & Global `𝓞 K`-Free CM Eigenbasis -/

section CoverAndEigenbasis

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- Simultaneous principalization of any finite family of nonzero ideals of `𝓞 K` (`K ⊆ ℂ`). -/
theorem exists_intermediateField_principalizing_finset_complex {ι : Type*}
    (K : IntermediateField ℚ ℂ) [NumberField K] (S : Finset ι)
    (I : ι → Ideal (𝓞 K)) (hI : ∀ i ∈ S, I i ≠ ⊥) :
    ∃ (K' : IntermediateField ℚ ℂ) (_ : NumberField K') (hKK' : K ≤ K'),
      ∀ i ∈ S, ∃ β : 𝓞 K', β ≠ 0 ∧ (I i).map (ringOfIntegersIncl hKK') = Ideal.span {β} := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨K, inferInstance, le_rfl, fun i hi ↦ (Finset.notMem_empty i hi).elim⟩
  | insert a s ha ih =>
    obtain ⟨K₁, hNF₁, hKK₁, h_princ₁⟩ := ih fun i hi ↦ hI i (Finset.mem_insert_of_mem hi)
    have hIa₁_ne : (I a).map (ringOfIntegersIncl hKK₁) ≠ ⊥ := by
      intro hbot
      have ha_ne : I a ≠ ⊥ := hI a (Finset.mem_insert_self a s)
      obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha_ne
      have h0 : ringOfIntegersIncl hKK₁ x = 0 := by
        have := Ideal.mem_map_of_mem (ringOfIntegersIncl hKK₁) hx_mem
        rwa [hbot, Ideal.mem_bot] at this
      exact hx_ne (RingOfIntegers.ext (Subtype.ext (congrArg (fun z : 𝓞 K₁ ↦ ((z : K₁) : ℂ)) h0)))
    obtain ⟨K₂, hNF₂, hK₁K₂, βa, hβa_ne, hβa_eq⟩ :=
      exists_intermediateField_principalizing_ideal K₁ ((I a).map (ringOfIntegersIncl hKK₁)) hIa₁_ne
    refine ⟨K₂, hNF₂, hKK₁.trans hK₁K₂, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | his
    · exact ⟨βa, hβa_ne, by rw [ideal_map_ringOfIntegersIncl_comp hKK₁ hK₁K₂, hβa_eq]⟩
    · obtain ⟨βi, hβi_ne, hβi_eq⟩ := h_princ₁ i his
      refine ⟨ringOfIntegersIncl hK₁K₂ βi, fun h0 ↦
        hβi_ne (RingOfIntegers.ext (Subtype.ext (congrArg (fun z : 𝓞 K₂ ↦ ((z : K₂) : ℂ)) h0))), ?_⟩
      rw [ideal_map_ringOfIntegersIncl_comp hKK₁ hK₁K₂, hβi_eq, Ideal.map_span, Set.image_singleton]

/-- Reindex an `IsEtaleChart` along an equivalence of coordinate types. -/
lemma isEtaleChart_reindex {S X : Scheme.{0}} {f : X ⟶ S} {ι₁ ι₂ : Type}
    {V : X.Opens} {z : ι₁ → Γ(X, V)} (e : ι₂ ≃ ι₁) (hz : IsEtaleChart f V z) :
    IsEtaleChart f V (fun i ↦ z (e i)) := by
  intro C D ψ hψ t y l hy hyt hl
  have hl' : ψ ∘ (l ∘ e.symm) = (fun s ↦ PointFn.ofSection s D y) ∘ z := by
    funext k
    simpa [Function.comp_def] using congrFun hl (e.symm k)
  obtain ⟨v, ⟨hv1, hv2⟩, hvu⟩ := hz y (l ∘ e.symm) hy hyt hl'
  refine ⟨v, ⟨hv1, funext fun i ↦ ?_⟩, fun w ⟨hw1, hw2⟩ ↦ hvu w ⟨hw1, funext fun k ↦ ?_⟩⟩
  · simpa [Function.comp_def] using congrFun hv2 (e i)
  · simpa [Function.comp_def] using congrFun hw2 (e.symm k)

/-- **Unconditional finite affine étale line-trivializing cover of `Spec (𝓞 K)` along the zero
section:** for any `PrincipalThetaModel K` whose abelian scheme is smooth of relative dimension
`#(P.Φ s)`, there exists a finite basic open cover `{D(f α)}` (`Ideal.span (Set.range f) = ⊤`,
`f α ≠ 0`) with affine étale charts `(V_cov α, z_cov α)` inside `D.line.opens (i_cov α)`
containing the zero section over `Localization.Away (f α)`. -/
theorem exists_affine_line_etale_cover {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (D : PrincipalThetaModel K)
    (hdim : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) D.group.hom) :
    ∃ (m : ℕ) (f : Fin m → 𝓞 K) (i_cov : Fin m → D.chart)
      (V_cov : Fin m → D.group.left.Opens)
      (z_cov : ∀ α : Fin m, P.Φ s → Γ(D.group.left, V_cov α)),
      Ideal.span (Set.range f) = ⊤ ∧
      (∀ α : Fin m, f α ≠ 0) ∧
      (∀ α : Fin m, IsAffineOpen (V_cov α)) ∧
      (∀ α : Fin m, V_cov α ≤ D.line.opens (i_cov α)) ∧
      (∀ α : Fin m, IsEtaleChart D.group.hom (V_cov α) (z_cov α)) ∧
      (∀ α : Fin m,
        LandsIn (0 : Over.mk (specMap (algebraMap (𝓞 K) (Localization.Away (f α)))) ⟶ D.group).left
          (V_cov α)) := by
  classical
  have hpoint : ∀ x : PrimeSpectrum (𝓞 K),
      ∃ (g : 𝓞 K) (i₀ : D.chart) (V : D.group.left.Opens) (z : P.Φ s → Γ(D.group.left, V)),
        g ∉ x.asIdeal ∧ IsAffineOpen V ∧ V ≤ D.line.opens i₀ ∧ IsEtaleChart D.group.hom V z ∧
        LandsIn (0 : Over.mk (specMap (algebraMap (𝓞 K) (Localization.Away g))) ⟶ D.group).left V := by
    intro x
    let pt : D.group.left := New.Arakelov.zeroSection D.group x
    have hpt_top : pt ∈ (⊤ : D.group.left.Opens) := trivial
    rw [← D.line.cover, TopologicalSpace.Opens.mem_iSup] at hpt_top
    obtain ⟨i₀, hpt_i₀⟩ := hpt_top
    obtain ⟨W, z_fin, hpt_W, hz_W⟩ := New.exists_isEtaleChart pt hdim
    obtain ⟨V, hV_aff, hpt_V, hV_sub⟩ :=
      AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (U := W ⊓ D.line.opens i₀) ⟨hpt_W, hpt_i₀⟩
    have hV_le_W : V ≤ W := hV_sub.trans inf_le_left
    have hV_le_i₀ : V ≤ D.line.opens i₀ := hV_sub.trans inf_le_right
    let eqv : P.Φ s ≃ Fin (Fintype.card (P.Φ s)) := Fintype.equivFin (P.Φ s)
    let z : P.Φ s → Γ(D.group.left, V) :=
      fun τ ↦ D.group.left.presheaf.map (homOfLE hV_le_W).op (z_fin (eqv τ))
    have hz : IsEtaleChart D.group.hom V z :=
      isEtaleChart_reindex eqv (hz_W.mono hV_le_W)
    have hx_pre : x ∈ New.Arakelov.zeroSection D.group ⁻¹ᵁ V := hpt_V
    obtain ⟨_, ⟨g, rfl⟩, hxg, hgU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        hx_pre (New.Arakelov.zeroSection D.group ⁻¹ᵁ V).isOpen
    refine ⟨g, i₀, V, z, hxg, hV_aff, hV_le_i₀, hz, ?_⟩
    rw [← New.Arakelov.comp_zeroSection]
    intro q _
    refine hgU ?_
    change g ∉ (specMap (algebraMap (𝓞 K) (Localization.Away g)) q).asIdeal
    intro hq
    have hq' : algebraMap (𝓞 K) (Localization.Away g) g ∈ q.asIdeal := hq
    exact q.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ hq' (IsLocalization.Away.algebraMap_isUnit g))
  choose g i_pt V_pt z_pt hg_notMem hV_aff hV_le hz_et h0_lands using hpoint
  have h_span : Ideal.span (Set.range g) = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    exact hg_notMem ⟨M, hM.isPrime⟩ (hle (Ideal.subset_span ⟨_, rfl⟩))
  obtain ⟨T, hT_sub, h1_mem⟩ :=
    Submodule.mem_span_finite_of_mem_span ((Ideal.eq_top_iff_one _).1 h_span)
  choose x_of hx_of using fun y : T ↦ hT_sub y.2
  let eqvT : Fin T.card ≃ T := (Finset.equivFin T).symm
  refine ⟨T.card, fun α ↦ g (x_of (eqvT α)), fun α ↦ i_pt (x_of (eqvT α)),
    fun α ↦ V_pt (x_of (eqvT α)), fun α ↦ z_pt (x_of (eqvT α)), ?_, fun α ↦ ?_,
    fun α ↦ hV_aff _, fun α ↦ hV_le _, fun α ↦ hz_et _, fun α ↦ h0_lands _⟩
  · rw [Ideal.eq_top_iff_one]
    refine Ideal.span_mono ?_ h1_mem
    intro y hy
    refine ⟨eqvT.symm ⟨y, hy⟩, ?_⟩
    simp only [Equiv.apply_symm_apply]
    exact hx_of ⟨y, hy⟩
  · intro h0
    exact hg_notMem (x_of (eqvT α)) (by rw [show g (x_of (eqvT α)) = 0 from h0]; exact zero_mem _)

/-- Extending a number field `F₀ ⊆ ℂ` to contain BOTH `Φ τ (a : P.E s)` for all `a : 𝓞 (P.E s)`,
`τ : P.Φ s` AND `P.hostEmb ρ P.rF` for all `ρ : InfinitePlace k`. -/
theorem exists_numberField_containing_cmEmbeddings_and_rF (P : Parameters k) (s : ℕ)
    (F₀ : IntermediateField ℚ ℂ) [NumberField F₀] :
    ∃ (F₁ : IntermediateField ℚ ℂ) (_ : NumberField F₁),
      F₀ ≤ F₁ ∧
      (∀ (a : 𝓞 (P.E s)) (τ : P.Φ s), Φ τ (a : P.E s) ∈ F₁) ∧
      (∀ ρ : InfinitePlace k, P.hostEmb ρ P.rF ∈ F₁) := by
  classical
  let bE := NumberField.RingOfIntegers.basis (P.E s)
  let S_cm : Finset ℂ :=
    Finset.univ.image fun p : P.Φ s × Module.Free.ChooseBasisIndex ℤ (𝓞 (P.E s)) ↦
      Φ p.1 ((bE p.2 : 𝓞 (P.E s)) : P.E s)
  let S_rF : Finset ℂ := Finset.univ.image fun ρ : InfinitePlace k ↦ P.hostEmb ρ P.rF
  let S_fin : Finset ℂ := S_cm ∪ S_rF
  have hS_alg : ∀ x ∈ S_fin, IsAlgebraic ℚ x := by
    intro x hx
    rcases Finset.mem_union.1 hx with hcm | hrF
    · rcases Finset.mem_image.1 hcm with ⟨⟨τ, j⟩, -, rfl⟩
      exact ((Algebra.IsIntegral.isIntegral (R := ℚ) ((bE j : 𝓞 (P.E s)) : P.E s)).map
        (Φ τ).toRatAlgHom).isAlgebraic
    · rcases Finset.mem_image.1 hrF with ⟨ρ, -, rfl⟩
      exact ((Algebra.IsIntegral.isIntegral (R := ℚ) P.rF).map
        (P.hostEmb ρ).toRatAlgHom).isAlgebraic
  let F₁ : IntermediateField ℚ ℂ := F₀ ⊔ IntermediateField.adjoin ℚ (S_fin : Set ℂ)
  have hNF₁ : NumberField F₁ := New.numberField_sup_adjoin_finset S_fin hS_alg
  refine ⟨F₁, hNF₁, le_sup_left, fun a τ ↦ ?_, fun ρ ↦ ?_⟩
  · have ha_eq : a = ∑ j, (bE.repr a j) • bE j := (bE.sum_repr a).symm
    have hcoe : (a : P.E s) = ∑ j, (bE.repr a j : P.E s) * ((bE j : 𝓞 (P.E s)) : P.E s) := by
      conv_lhs => rw [ha_eq]
      simp [zsmul_eq_mul]
    rw [hcoe, map_sum]
    refine F₁.sum_mem fun j _ ↦ ?_
    rw [map_mul, map_intCast]
    refine F₁.mul_mem (F₁.intCast_mem _) ?_
    exact (le_sup_right : IntermediateField.adjoin ℚ (S_fin : Set ℂ) ≤ F₁)
      (IntermediateField.subset_adjoin ℚ _
        (Finset.mem_coe.2 (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨(τ, j), Finset.mem_univ _, rfl⟩))))
  · exact (le_sup_right : IntermediateField.adjoin ℚ (S_fin : Set ℂ) ≤ F₁)
      (IntermediateField.subset_adjoin ℚ _
        (Finset.mem_coe.2 (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨ρ, Finset.mem_univ _, rfl⟩))))

/-- Clearing denominators of a finitely generated `𝓞 K`-submodule of `ι → K`. -/
private lemma exists_clear_denom_submodule {K ι : Type} [Field K] [NumberField K] [Fintype ι]
    (L : Submodule (𝓞 K) (ι → K)) (hfg : L.FG) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ ∀ v ∈ L, ∀ i : ι, algebraMap (𝓞 K) K d * v i ∈ (algebraMap (𝓞 K) K).range := by
  classical
  obtain ⟨S, hS⟩ := hfg
  have hvec (v : ι → K) : ∃ d : 𝓞 K, d ≠ 0 ∧
      ∀ i : ι, algebraMap (𝓞 K) K d * v i ∈ (algebraMap (𝓞 K) K).range := by
    have hcoord (i : ι) : ∃ a : 𝓞 K, a ≠ 0 ∧
        algebraMap (𝓞 K) K a * v i ∈ (algebraMap (𝓞 K) K).range := by
      obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (v i)
      refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.1 hd, n, ?_⟩
      have hdK : algebraMap (𝓞 K) K d ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 (mem_nonZeroDivisors_iff_ne_zero.1 hd)
      rw [← hnd, mul_div_cancel₀ _ hdK]
    choose a ha_ne ha_mem using hcoord
    refine ⟨∏ i : ι, a i, Finset.prod_ne_zero_iff.2 fun i _ ↦ ha_ne i, fun i ↦ ?_⟩
    obtain ⟨n, hn⟩ := ha_mem i
    refine ⟨(∏ j ∈ Finset.univ.erase i, a j) * n, ?_⟩
    rw [map_mul, hn, ← mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  choose d_v hd_v_ne hd_v_mem using hvec
  refine ⟨∏ v ∈ S, d_v v, Finset.prod_ne_zero_iff.2 fun v _ ↦ hd_v_ne v, fun v hv ↦ ?_⟩
  rw [← hS] at hv
  refine Submodule.span_induction (p := fun u _ ↦ ∀ i, algebraMap (𝓞 K) K (∏ w ∈ S, d_v w) * u i ∈
      (algebraMap (𝓞 K) K).range) ?_ ?_ ?_ ?_ hv
  · intro u hu i
    obtain ⟨n, hn⟩ := hd_v_mem u i
    refine ⟨(∏ w ∈ S.erase u, d_v w) * n, ?_⟩
    rw [map_mul, hn, ← mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ hu]
  · intro i; exact ⟨0, by simp⟩
  · intro u₁ u₂ _ _ h₁ h₂ i
    obtain ⟨n₁, hn₁⟩ := h₁ i
    obtain ⟨n₂, hn₂⟩ := h₂ i
    exact ⟨n₁ + n₂, by rw [map_add, hn₁, hn₂, Pi.add_apply, mul_add]⟩
  · intro c u _ hu i
    obtain ⟨n, hn⟩ := hu i
    refine ⟨c * n, ?_⟩
    rw [map_mul, hn, Pi.smul_apply, Algebra.smul_def, mul_left_comm]

/-- Extending a finite-dimensional `F₁`-linear map from a spanning `𝓞 F₁`-lattice to `ι → K`. -/
private lemma exists_splitting_functional_of_dedekind_submodule
    {F₁ : Type} [Field F₁] [NumberField F₁] {ι : Type} [Fintype ι] [DecidableEq ι]
    (L₁ : Submodule (𝓞 F₁) (ι → F₁)) (hfg : L₁.FG)
    (hspan : Submodule.span F₁ (L₁ : Set (ι → F₁)) = ⊤) (τ : ι) :
    ∃ w : ι → F₁, w τ = 1 ∧
      ∀ v ∈ L₁, Pi.single τ (∑ i : ι, w i * v i) ∈ L₁ := by
  classical
  -- Project `L₁` onto `{i // i ≠ τ} → F₁`; its image `Q` is FG torsion-free hence projective over `𝓞 F₁`.
  let ι' := {i : ι // i ≠ τ}
  let q : L₁ →ₗ[𝓞 F₁] (ι' → F₁) :=
    { toFun := fun v j ↦ v.1 j.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let Q := LinearMap.range q
  have hL₁_fin : Module.Finite (𝓞 F₁) L₁ := Module.Finite.iff_fg.2 hfg
  have hQ_fin : Module.Finite (𝓞 F₁) Q := Module.Finite.range q
  have hQ_fp : Module.FinitePresentation (𝓞 F₁) Q := Module.finitePresentation_of_finite (𝓞 F₁) Q
  have hQ_tf : Module.IsTorsionFree (𝓞 F₁) Q := inferInstance
  have hQ_proj : Module.Projective (𝓞 F₁) Q := Module.Flat.projective_of_finitePresentation
  let q_surj : L₁ →ₗ[𝓞 F₁] Q := q.rangeRestrict
  have hsurj : Function.Surjective q_surj := LinearMap.surjective_rangeRestrict q
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property q_surj LinearMap.id hsurj
  -- Define `ρ : L₁ →ₗ[𝓞 F₁] L₁`, `ρ v = v - sec (q_surj v)`; then `(ρ v).1 j = 0` for `j ≠ τ`.
  let ρ : L₁ →ₗ[𝓞 F₁] L₁ := LinearMap.id - sec.comp q_surj
  have hρ_ne (v : L₁) (j : ι) (hj : j ≠ τ) : (ρ v).1 j = 0 := by
    have hq_eq : q_surj (sec (q_surj v)) = q_surj v := by
      have := LinearMap.congr_fun hsec (q_surj v)
      simpa using this
    have hval := congrFun (congrArg Subtype.val hq_eq) ⟨j, hj⟩
    change v.1 j - (sec (q_surj v)).1 j = 0
    exact sub_eq_zero.2 hval.symm
  have hρ_single (x : F₁) (hx : Pi.single τ x ∈ L₁) : (ρ ⟨Pi.single τ x, hx⟩).1 τ = x := by
    have hq0 : q_surj ⟨Pi.single τ x, hx⟩ = 0 := by
      apply Subtype.ext
      funext ⟨j, hj⟩
      change (Pi.single τ x : ι → F₁) j = 0
      exact Pi.single_eq_of_ne (M := fun _ ↦ F₁) hj x
    change (Pi.single τ x : ι → F₁) τ - (sec (q_surj ⟨Pi.single τ x, hx⟩)).1 τ = x
    rw [hq0, map_zero, ZeroMemClass.coe_zero, Pi.zero_apply, sub_zero, Pi.single_eq_same]
  -- Pick an `F₁`-basis of `ι → F₁` consisting of vectors in `L₁` (exists since `span F₁ L₁ = ⊤`).
  have h_ex_vec (i : ι) : ∃ d : 𝓞 F₁, d ≠ 0 ∧ (Pi.single i (algebraMap (𝓞 F₁) F₁ d) : ι → F₁) ∈ L₁ := by
    have hmem : (Pi.single i (1 : F₁) : ι → F₁) ∈ Submodule.span F₁ (L₁ : Set (ι → F₁)) := by
      rw [hspan]; trivial
    rw [Finsupp.mem_span_iff_linearCombination] at hmem
    obtain ⟨c, hc⟩ := hmem
    -- Clear denominators of the finitely many coefficients `c v` (`v ∈ c.support`).
    have hclear (v : L₁) : ∃ a : 𝓞 F₁, a ≠ 0 ∧
        algebraMap (𝓞 F₁) F₁ a * c v ∈ (algebraMap (𝓞 F₁) F₁).range := by
      obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := 𝓞 F₁) (c v)
      refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.1 hd, n, ?_⟩
      have hd0 : algebraMap (𝓞 F₁) F₁ d ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F₁) F₁)).2 (mem_nonZeroDivisors_iff_ne_zero.1 hd)
      rw [← hnd, mul_div_cancel₀ _ hd0]
    choose a ha_ne ha_mem using hclear
    let D : 𝓞 F₁ := ∏ v ∈ c.support, a v
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ ↦ ha_ne v
    refine ⟨D, hD_ne, ?_⟩
    have hsum : (Pi.single i (algebraMap (𝓞 F₁) F₁ D) : ι → F₁) =
        ∑ v ∈ c.support, (algebraMap (𝓞 F₁) F₁ D * c v) • v.1 := by
      have h1 : (Pi.single i (algebraMap (𝓞 F₁) F₁ D) : ι → F₁) =
          algebraMap (𝓞 F₁) F₁ D • (Pi.single i (1 : F₁) : ι → F₁) := by
        ext j; by_cases hj : j = i <;> simp [hj]
      rw [h1, ← hc, Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [smul_smul]
    rw [hsum]
    refine L₁.sum_mem fun v hv ↦ ?_
    obtain ⟨n, hn⟩ := ha_mem v
    have hDc : algebraMap (𝓞 F₁) F₁ D * c v =
        algebraMap (𝓞 F₁) F₁ ((∏ w ∈ c.support.erase v, a w) * n) := by
      rw [map_mul, hn, ← mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ hv]
    rw [hDc]
    exact L₁.smul_mem _ v.2
  choose d_i hd_i_ne hd_i_mem using h_ex_vec
  -- Define `w : ι → F₁` by `w i = (ρ ⟨Pi.single i (d_i i), hd_i_mem i⟩).1 τ / d_i i`.
  let w (i : ι) : F₁ := (ρ ⟨Pi.single i (algebraMap (𝓞 F₁) F₁ (d_i i)), hd_i_mem i⟩).1 τ /
    algebraMap (𝓞 F₁) F₁ (d_i i)
  have hd_i_F (i : ι) : algebraMap (𝓞 F₁) F₁ (d_i i) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F₁) F₁)).2 (hd_i_ne i)
  refine ⟨w, ?_, fun v hv ↦ ?_⟩
  · dsimp only [w]
    rw [hρ_single _ (hd_i_mem τ), div_self (hd_i_F τ)]
  · -- Show `(ρ ⟨v, hv⟩).1 = Pi.single τ (∑ i, w i * v i)`.
    suffices h_eq : (ρ ⟨v, hv⟩).1 = Pi.single τ (∑ i : ι, w i * v i) by
      rw [← h_eq]; exact (ρ ⟨v, hv⟩).2
    -- Multiply by `D_all = ∏ i, d_i i` and clear denominators of `v i`.
    obtain ⟨d_v, hd_v_ne, hd_v_int⟩ := exists_clear_denom_submodule L₁ hfg
    choose n_v hn_v using fun i ↦ hd_v_int v hv i
    let D_all : 𝓞 F₁ := ∏ i : ι, d_i i
    have hD_all_F : algebraMap (𝓞 F₁) F₁ D_all ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F₁) F₁)).2
        (Finset.prod_ne_zero_iff.2 fun i _ ↦ hd_i_ne i)
    have hd_v_F : algebraMap (𝓞 F₁) F₁ d_v ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F₁) F₁)).2 hd_v_ne
    have hdecomp : (D_all * d_v) • (⟨v, hv⟩ : L₁) =
        ∑ i : ι, ((∏ j ∈ Finset.univ.erase i, d_i j) * n_v i) •
          (⟨Pi.single i (algebraMap (𝓞 F₁) F₁ (d_i i)), hd_i_mem i⟩ : L₁) := by
      apply Subtype.ext
      funext j
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        Algebra.smul_def, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      rw [map_mul, map_mul, mul_assoc, ← hn_v j]
      have hprod : algebraMap (𝓞 F₁) F₁ (∏ l ∈ Finset.univ.erase j, d_i l) *
          algebraMap (𝓞 F₁) F₁ (d_i j) = algebraMap (𝓞 F₁) F₁ D_all := by
        rw [← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
      rw [← hprod]; ring
    have hρ_apply := congrArg (fun u : L₁ ↦ (ρ u).1 τ) hdecomp
    rw [map_smul, map_sum] at hρ_apply
    simp only [SetLike.val_smul, Submodule.coe_sum, Pi.smul_apply, Finset.sum_apply,
      map_smul, Algebra.smul_def] at hρ_apply
    have hτ_eq : (ρ ⟨v, hv⟩).1 τ = ∑ i : ι, w i * v i := by
      apply mul_left_cancel₀ (mul_ne_zero hD_all_F hd_v_F)
      rw [← map_mul, hρ_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [w]
      have hprod : algebraMap (𝓞 F₁) F₁ D_all =
          algebraMap (𝓞 F₁) F₁ (∏ j ∈ Finset.univ.erase i, d_i j) * algebraMap (𝓞 F₁) F₁ (d_i i) := by
        rw [← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      rw [map_mul, map_mul, hprod, hn_v i]
      field_simp [hd_i_F i]
    funext j
    by_cases hj : j = τ
    · subst hj; rw [Pi.single_eq_same, hτ_eq]
    · rw [Pi.single_eq_of_ne hj, hρ_ne ⟨v, hv⟩ j hj]

private lemma isGroupBaseChange_cast_base {S' S : Scheme.{0}} {O : Type} [Ring O]
    {b₁ b₂ : S' ⟶ S} (hb : b₁ = b₂) {B : Over S'} {A : Over S}
    [AddObj B] [AddObj A] [ModuleObj O B] [ModuleObj O A]
    {p : (Over.map b₁).obj B ⟶ A} (hp : IsGroupBaseChange (R := O) b₁ p) :
    IsGroupBaseChange (R := O) b₂ (Over.homMk p.left (by
      have hw := p.w
      change p.left ≫ A.hom = B.hom ≫ b₁ at hw
      exact hw.trans (congrArg (B.hom ≫ ·) hb))) := by
  subst hb
  exact hp

/-- **Canonical `𝓞 (P.E s)`-linear Cartesian projection between any two overfields
`canonicalCMStageField P s ≤ F₁ ≤ F₂` of `ERH.canonicalCMStageOver`**, preserving `chart.point`.
Never re-selects a stage: connects the fixed `ERH.canonicalCMStageOver` stages directly. -/
theorem canonicalCMStageOver_isGroupBaseChange_between (P : Parameters k) (s : ℕ)
    {F₁ F₂ : IntermediateField ℚ ℂ} [NumberField F₁] [NumberField F₂]
    (hF₁ : ERH.canonicalCMStageField P s ≤ F₁) (hF₁₂ : F₁ ≤ F₂) :
    letI : Algebra F₁ F₂ := (IntermediateField.inclusion hF₁₂).toAlgebra
    let G₁ := ERH.canonicalCMStageOver P s F₁ hF₁
    let G₂ := ERH.canonicalCMStageOver P s F₂ (hF₁.trans hF₁₂)
    letI : ModuleObj (𝓞 (P.E s)) G₁.principal.group := G₁.action
    letI : ModuleObj (𝓞 (P.E s)) G₂.principal.group := G₂.action
    ∃ p_int : (Over.map (New.Arakelov.intBase F₁ F₂)).obj G₂.principal.group ⟶ G₁.principal.group,
      IsGroupBaseChange (R := 𝓞 (P.E s)) (New.Arakelov.intBase F₁ F₂) p_int ∧
      ∀ z : P.Φ s × Unit → ℂ, G₂.chart.point z ≫ p_int.left = G₁.chart.point z := by
  let : Algebra F₁ F₂ := (IntermediateField.inclusion hF₁₂).toAlgebra
  have : IsScalarTower ℚ F₁ F₂ := IsScalarTower.of_algebraMap_eq fun q ↦ Subtype.ext rfl
  let G₀ := ERH.canonicalCMStage P s
  let G₁ := ERH.canonicalCMStageOver P s F₁ hF₁
  let G₂ := ERH.canonicalCMStageOver P s F₂ (hF₁.trans hF₁₂)
  let : ModuleObj (𝓞 (P.E s)) G₀.principal.group := G₀.action
  let : ModuleObj (𝓞 (P.E s)) G₁.principal.group := G₁.action
  let : ModuleObj (𝓞 (P.E s)) G₂.principal.group := G₂.action
  obtain ⟨π₁, _, hπ₁, _, hpt₁, _⟩ := ERH.canonicalCMStageOver_chartFrame P s F₁ hF₁
  obtain ⟨π₂, _, hπ₂, _, hpt₂, _⟩ := ERH.canonicalCMStageOver_chartFrame P s F₂ (hF₁.trans hF₁₂)
  let f₁ := specMap (ringOfIntegersIncl hF₁)
  let f₂ := specMap (ringOfIntegersIncl (hF₁.trans hF₁₂))
  let f₁₂ := specMap (ringOfIntegersIncl hF₁₂)
  have hf_comp : f₁₂ ≫ f₁ = f₂ := by
    rw [← Spec.map_comp]
    rfl
  obtain ⟨u, hu, hu_fac⟩ := New.ModelDescent.factor_linear_base_change f₁₂ f₁ hf_comp hπ₂
  let c₁ := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := G₀.principal.group) f₁
  obtain ⟨e, he_lin, he_comm⟩ := New.ModelDescent.exists_linearIso_over_model c₁ hπ₁
  let p_raw : (Over.map f₁₂).obj G₂.principal.group ⟶ G₁.principal.group := u ≫ e.hom
  have hp_raw : IsGroupBaseChange (R := 𝓞 (P.E s)) f₁₂ p_raw :=
    New.ModelDescent.transport_linear_base_change hu e
  have hp_fac : p_raw.left ≫ π₁.left = π₂.left := by
    change (u.left ≫ e.hom.left) ≫ π₁.left = π₂.left
    rw [Category.assoc, show e.hom.left ≫ π₁.left = pullback.fst G₀.principal.group.hom f₁ from
      congrArg CommaMorphism.left he_comm, hu_fac]
  have hbase_eq : f₁₂ = New.Arakelov.intBase F₁ F₂ := by
    congr 1
  let p_int : (Over.map (New.Arakelov.intBase F₁ F₂)).obj G₂.principal.group ⟶ G₁.principal.group :=
    Over.homMk p_raw.left (by
      have hw := p_raw.w
      change p_raw.left ≫ G₁.principal.group.hom = G₂.principal.group.hom ≫ f₁₂ at hw
      exact hw.trans (congrArg (G₂.principal.group.hom ≫ ·) hbase_eq))
  have hp_int : IsGroupBaseChange (R := 𝓞 (P.E s)) (New.Arakelov.intBase F₁ F₂) p_int :=
    isGroupBaseChange_cast_base hbase_eq hp_raw
  refine ⟨p_int, hp_int, fun z ↦ ?_⟩
  apply hπ₁.isPullback.hom_ext
  · have h1 : (G₂.chart.point z ≫ p_raw.left) ≫ π₁.left = G₂.chart.point z ≫ (p_raw.left ≫ π₁.left) :=
      Category.assoc (f := (G₂.chart.point z : Spec (CommRingCat.of ℂ) ⟶ G₂.principal.group.left))
        (g := (p_raw.left : G₂.principal.group.left ⟶ G₁.principal.group.left))
        (h := (π₁.left : G₁.principal.group.left ⟶ G₀.principal.group.left))
    exact h1.trans ((congrArg ((G₂.chart.point z : Spec (CommRingCat.of ℂ) ⟶ G₂.principal.group.left) ≫ ·)
      hp_fac).trans ((hpt₂ z).trans (hpt₁ z).symm))
  · have h1 : (G₂.chart.point z ≫ p_raw.left) ≫ G₁.principal.group.hom =
        G₂.chart.point z ≫ (p_raw.left ≫ G₁.principal.group.hom) :=
      Category.assoc (f := (G₂.chart.point z : Spec (CommRingCat.of ℂ) ⟶ G₂.principal.group.left))
        (g := (p_raw.left : G₂.principal.group.left ⟶ G₁.principal.group.left))
        (h := G₁.principal.group.hom)
    have h2 : (G₂.chart.point z : Spec (CommRingCat.of ℂ) ⟶ G₂.principal.group.left) ≫
        (p_raw.left ≫ G₁.principal.group.hom) =
        (G₂.chart.point z : Spec (CommRingCat.of ℂ) ⟶ G₂.principal.group.left) ≫
          (G₂.principal.group.hom ≫ f₁₂) :=
      congrArg _ p_raw.w
    have h3 : (G₂.chart.point z : Spec (CommRingCat.of ℂ) ⟶ G₂.principal.group.left) ≫
        (G₂.principal.group.hom ≫ f₁₂) =
        CubicalFibreModel.complexBase F₂.val.toRingHom ≫ f₁₂ :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f₁₂) (Over.w (G₂.chart.expMap z)))
    have h4 : CubicalFibreModel.complexBase F₂.val.toRingHom ≫ f₁₂ =
        CubicalFibreModel.complexBase F₁.val.toRingHom := by
      dsimp only [f₁₂, CubicalFibreModel.complexBase, specMap]
      rw [← Spec.map_comp]
      rfl
    exact h1.trans (h2.trans (h3.trans (h4.trans (Over.w (G₁.chart.expMap z)).symm)))

/-- Helper (Part A): given a spanning FG `𝓞 F₁`-lattice `L₁ ≤ (ι → F₁)` with
`L_K = span_{𝓞 K} (inc '' L₁)` over `K ≥ F₁`, constructs an explicit global `𝓞 K`-basis `b_lat`
of `L_K` once the Steinitz ideals `J_B τ` become principal over `𝓞 K`. -/
private theorem exists_free_basis_of_baseChange
    {F₁ K : IntermediateField ℚ ℂ} [NumberField F₁] [NumberField K]
    (hF₁K : F₁ ≤ K) {ι : Type} [Fintype ι] [DecidableEq ι]
    (L₁ : Submodule (𝓞 F₁) (ι → F₁))
    (d₀ : 𝓞 F₁) (hd₀_ne : d₀ ≠ 0) (hd₀_mem : ∀ i : ι, Pi.single i (algebraMap (𝓞 F₁) F₁ d₀) ∈ L₁)
    (B_frac : Fin (Module.finrank F₁ (ι → F₁)) → FractionalIdeal (nonZeroDivisors (𝓞 F₁)) F₁)
    (e_L : L₁ ≃ₗ[𝓞 F₁] ∀ i : Fin (Module.finrank F₁ (ι → F₁)), ↥(B_frac i : Submodule (𝓞 F₁) F₁))
    (eqvΦ : ι ≃ Fin (Module.finrank F₁ (ι → F₁)))
    (a_B : ι → 𝓞 F₁) (ha_B_ne : ∀ τ, a_B τ ≠ 0)
    (J_B : ι → Ideal (𝓞 F₁)) (hJ_B_ne : ∀ τ, J_B τ ≠ ⊥)
    (hB_iff : ∀ (τ : ι) (x : F₁), x ∈ (B_frac (eqvΦ τ) : Submodule (𝓞 F₁) F₁) ↔
      ∃ y ∈ J_B τ, algebraMap (𝓞 F₁) F₁ (a_B τ) * x = algebraMap (𝓞 F₁) F₁ y)
    (d_clr : 𝓞 F₁) (hd_clr_ne : d_clr ≠ 0)
    (hd_clr_mem : ∀ v ∈ L₁, ∀ i : ι, algebraMap (𝓞 F₁) F₁ d_clr * v i ∈ (algebraMap (𝓞 F₁) F₁).range)
    (β_B : ι → 𝓞 K) (hβ_B_ne : ∀ τ, β_B τ ≠ 0)
    (hβ_B_eq : ∀ τ, (J_B τ).map (ringOfIntegersIncl hF₁K) = Ideal.span {β_B τ})
    (L_K : Submodule (𝓞 K) (ι → K))
    (hL_K_eq : L_K = Submodule.span (𝓞 K)
      ((fun c : ι → F₁ ↦ (IntermediateField.inclusion hF₁K).toRingHom ∘ c) '' (L₁ : Set (ι → F₁)))) :
    Nonempty (Module.Basis ι (𝓞 K) L_K) := by
  classical
  let inc : F₁ →+* K := (IntermediateField.inclusion hF₁K).toRingHom
  have hd₀F : algebraMap (𝓞 F₁) F₁ d₀ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F₁) F₁)).2 hd₀_ne
  let M_E : Matrix ι ι F₁ :=
    Matrix.of fun τ i ↦ (e_L ⟨Pi.single i (algebraMap (𝓞 F₁) F₁ d₀), hd₀_mem i⟩ (eqvΦ τ)).1 /
      algebraMap (𝓞 F₁) F₁ d₀
  have hME_apply (v : ι → F₁) (hv : v ∈ L₁) (τ : ι) :
      M_E.mulVec v τ = (e_L ⟨v, hv⟩ (eqvΦ τ)).1 := by
    choose n_v hn_v using fun i ↦ hd_clr_mem v hv i
    have hd_clr_F : algebraMap (𝓞 F₁) F₁ d_clr ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F₁) F₁)).2 hd_clr_ne
    have hdecomp : (d₀ * d_clr) • (⟨v, hv⟩ : L₁) =
        ∑ i : ι, n_v i • (⟨Pi.single i (algebraMap (𝓞 F₁) F₁ d₀), hd₀_mem i⟩ : L₁) := by
      apply Subtype.ext
      funext j
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        Algebra.smul_def, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      rw [map_mul, mul_assoc, ← hn_v j, mul_comm]
    have h1 : (algebraMap (𝓞 F₁) F₁ (d₀ * d_clr)) * (e_L ⟨v, hv⟩ (eqvΦ τ)).1 =
        ∑ i : ι, algebraMap (𝓞 F₁) F₁ (n_v i) *
          (e_L ⟨Pi.single i (algebraMap (𝓞 F₁) F₁ d₀), hd₀_mem i⟩ (eqvΦ τ)).1 := by
      have h0 := congrArg (fun u : L₁ ↦ (e_L.toLinearMap u (eqvΦ τ)).1) hdecomp
      rw [LinearMap.map_smul, map_sum] at h0
      simp only [Finset.sum_apply, Pi.smul_apply, Submodule.coe_sum, SetLike.val_smul,
        LinearMap.map_smul, Algebra.smul_def] at h0
      exact h0
    apply mul_left_cancel₀ (mul_ne_zero hd₀F hd_clr_F)
    rw [← map_mul, h1, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [M_E, Matrix.of_apply]
    rw [map_mul, hn_v i]
    field_simp [hd₀F]
  have hy_B_ex (τ : ι) : ∃ y : 𝓞 F₁, y ∈ J_B τ ∧ y ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot (hJ_B_ne τ)
  choose y_B hy_B_mem hy_B_ne using hy_B_ex
  have ha_B_F (τ : ι) : algebraMap (𝓞 F₁) F₁ (a_B τ) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F₁) F₁)).2 (ha_B_ne τ)
  have hy_B_F (τ : ι) : algebraMap (𝓞 F₁) F₁ (y_B τ) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F₁) F₁)).2 (hy_B_ne τ)
  have hsingle_B (τ : ι) (y : 𝓞 F₁) (hy : y ∈ J_B τ) :
      algebraMap (𝓞 F₁) F₁ y / algebraMap (𝓞 F₁) F₁ (a_B τ) ∈
        (B_frac (eqvΦ τ) : Submodule (𝓞 F₁) F₁) :=
    (hB_iff τ _).2 ⟨y, hy, mul_div_cancel₀ _ (ha_B_F τ)⟩
  let u_B (τ : ι) (y : 𝓞 F₁) (hy : y ∈ J_B τ) :
      ∀ j : Fin (Module.finrank F₁ (ι → F₁)), ↥(B_frac j : Submodule (𝓞 F₁) F₁) :=
    fun j ↦ if h : j = eqvΦ τ then
      ⟨algebraMap (𝓞 F₁) F₁ y / algebraMap (𝓞 F₁) F₁ (a_B τ), h ▸ hsingle_B τ y hy⟩
    else 0
  have hu_B_eq (τ : ι) (y : 𝓞 F₁) (hy : y ∈ J_B τ) (j : ι) :
      (u_B τ y hy (eqvΦ j)).1 =
        if j = τ then algebraMap (𝓞 F₁) F₁ y / algebraMap (𝓞 F₁) F₁ (a_B τ) else 0 := by
    dsimp only [u_B]
    by_cases hj : j = τ
    · subst hj; simp
    · have hne : eqvΦ j ≠ eqvΦ τ := fun h ↦ hj (eqvΦ.injective h)
      simp [hj, hne]
  let M_E_inv : Matrix ι ι F₁ :=
    Matrix.of fun i τ ↦ (e_L.symm (u_B τ (y_B τ) (hy_B_mem τ))).1 i /
      (algebraMap (𝓞 F₁) F₁ (y_B τ) / algebraMap (𝓞 F₁) F₁ (a_B τ))
  have hME_mul_inv : M_E * M_E_inv = 1 := by
    apply Matrix.ext
    intro τ₁ τ₂
    have hcol : (M_E * M_E_inv) τ₁ τ₂ = M_E.mulVec (fun i ↦ M_E_inv i τ₂) τ₁ := rfl
    rw [hcol]
    let scal : F₁ := algebraMap (𝓞 F₁) F₁ (y_B τ₂) / algebraMap (𝓞 F₁) F₁ (a_B τ₂)
    have hscal_ne : scal ≠ 0 := div_ne_zero (hy_B_F τ₂) (ha_B_F τ₂)
    have hvec : (fun i ↦ M_E_inv i τ₂) = scal⁻¹ • (e_L.symm (u_B τ₂ (y_B τ₂) (hy_B_mem τ₂))).1 := by
      funext i; dsimp only [M_E_inv, Matrix.of_apply, scal]; simp [div_eq_inv_mul]
    rw [hvec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      hME_apply _ (e_L.symm _).2 τ₁, e_L.apply_symm_apply, hu_B_eq τ₂ (y_B τ₂) (hy_B_mem τ₂) τ₁]
    by_cases h12 : τ₁ = τ₂
    · subst h12
      simp only [↓reduceIte, Matrix.one_apply_eq]
      exact inv_mul_cancel₀ hscal_ne
    · simp [h12]
  have hME_inv_mul : M_E_inv * M_E = 1 := mul_eq_one_comm.1 hME_mul_inv
  let M_EK : Matrix ι ι K := M_E.map inc
  let M_EK_inv : Matrix ι ι K := M_E_inv.map inc
  have hMEK_mul : M_EK * M_EK_inv = 1 := by
    rw [← Matrix.map_mul, hME_mul_inv, Matrix.map_one inc (map_zero inc) (map_one inc)]
  have hMEK_inv_mul : M_EK_inv * M_EK = 1 := by
    rw [← Matrix.map_mul, hME_inv_mul, Matrix.map_one inc (map_zero inc) (map_one inc)]
  let scale_B (τ : ι) : K :=
    algebraMap (𝓞 K) K (β_B τ) / inc (algebraMap (𝓞 F₁) F₁ (a_B τ))
  have hscale_B_ne (τ : ι) : scale_B τ ≠ 0 :=
    div_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 (hβ_B_ne τ))
      ((map_ne_zero inc).2 (ha_B_F τ))
  let b_vec (τ : ι) : ι → K := M_EK_inv.mulVec (Pi.single τ (scale_B τ))
  have hb_vec_mem (τ : ι) : b_vec τ ∈ L_K := by
    have hβ_mem : β_B τ ∈ (J_B τ).map (ringOfIntegersIncl hF₁K) := by
      rw [hβ_B_eq τ]; exact Ideal.subset_span (Set.mem_singleton _)
    have hspan_eq : (J_B τ).map (ringOfIntegersIncl hF₁K) =
        Submodule.span (𝓞 K) ((ringOfIntegersIncl hF₁K) '' (J_B τ : Set (𝓞 F₁))) := rfl
    rw [hspan_eq] at hβ_mem
    refine Submodule.span_induction (p := fun z _ ↦
        M_EK_inv.mulVec (Pi.single τ (algebraMap (𝓞 K) K z / inc (algebraMap (𝓞 F₁) F₁ (a_B τ)))) ∈ L_K)
      ?_ ?_ ?_ ?_ hβ_mem
    · rintro _ ⟨y, hy, rfl⟩
      have hvec_eq : M_EK_inv.mulVec
            (Pi.single τ (algebraMap (𝓞 K) K (ringOfIntegersIncl hF₁K y) / inc (algebraMap (𝓞 F₁) F₁ (a_B τ)))) =
          inc ∘ (e_L.symm (u_B τ y hy)).1 := by
        have h1 : M_EK.mulVec (inc ∘ (e_L.symm (u_B τ y hy)).1) =
            Pi.single τ (algebraMap (𝓞 K) K (ringOfIntegersIncl hF₁K y) / inc (algebraMap (𝓞 F₁) F₁ (a_B τ))) := by
          funext j
          have hmul : M_EK.mulVec (inc ∘ (e_L.symm (u_B τ y hy)).1) j =
              inc (M_E.mulVec (e_L.symm (u_B τ y hy)).1 j) := by
            simp only [M_EK, Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply,
              map_sum, map_mul]
          rw [hmul, hME_apply _ (e_L.symm _).2 j, e_L.apply_symm_apply, hu_B_eq τ y hy j]
          by_cases hj : j = τ
          · subst hj
            simp only [↓reduceIte, Pi.single_eq_same, map_div₀]
            rfl
          · simp [hj]
        rw [← h1, Matrix.mulVec_mulVec, hMEK_inv_mul, Matrix.one_mulVec]
      rw [hvec_eq, hL_K_eq]
      exact Submodule.subset_span ⟨(e_L.symm (u_B τ y hy)).1, (e_L.symm (u_B τ y hy)).2, rfl⟩
    · simp [L_K.zero_mem]
    · intro z₁ z₂ _ _ h₁ h₂
      have h_add : (Pi.single τ (algebraMap (𝓞 K) K (z₁ + z₂) / inc (algebraMap (𝓞 F₁) F₁ (a_B τ))) : ι → K) =
          Pi.single τ (algebraMap (𝓞 K) K z₁ / inc (algebraMap (𝓞 F₁) F₁ (a_B τ))) +
          Pi.single τ (algebraMap (𝓞 K) K z₂ / inc (algebraMap (𝓞 F₁) F₁ (a_B τ))) := by
        rw [map_add, add_div, Pi.single_add]
      rw [h_add, Matrix.mulVec_add]
      exact add_mem h₁ h₂
    · intro c z _ hz
      have h_smul : (Pi.single τ (algebraMap (𝓞 K) K (c * z) / inc (algebraMap (𝓞 F₁) F₁ (a_B τ))) : ι → K) =
          algebraMap (𝓞 K) K c •
            (Pi.single τ (algebraMap (𝓞 K) K z / inc (algebraMap (𝓞 F₁) F₁ (a_B τ))) : ι → K) := by
        ext j; by_cases hj : j = τ <;> simp [hj, map_mul, mul_div_assoc]
      rw [smul_eq_mul, h_smul, Matrix.mulVec_smul]
      exact L_K.smul_mem c hz
  have hLK_coord (v : ι → K) (hv : v ∈ L_K) (τ : ι) :
      ∃ r : 𝓞 K, M_EK.mulVec v τ = algebraMap (𝓞 K) K r * scale_B τ := by
    rw [hL_K_eq] at hv
    refine Submodule.span_induction (p := fun u _ ↦ ∃ r : 𝓞 K, M_EK.mulVec u τ = algebraMap (𝓞 K) K r * scale_B τ)
      ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨u₀, hu₀, rfl⟩
      have hmul : M_EK.mulVec (inc ∘ u₀) τ = inc (M_E.mulVec u₀ τ) := by
        simp only [M_EK, Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply,
          map_sum, map_mul]
      rw [hmul, hME_apply u₀ hu₀ τ]
      obtain ⟨y, hy_mem, hy_eq⟩ := (hB_iff τ _).1 (e_L ⟨u₀, hu₀⟩ (eqvΦ τ)).2
      have hy_span : ringOfIntegersIncl hF₁K y ∈ Ideal.span {β_B τ} := by
        rw [← hβ_B_eq τ]
        exact Ideal.mem_map_of_mem _ hy_mem
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 hy_span
      refine ⟨r, ?_⟩
      have h1 := congrArg inc hy_eq
      rw [map_mul] at h1
      have h2 : inc (algebraMap (𝓞 F₁) F₁ y) = algebraMap (𝓞 K) K (ringOfIntegersIncl hF₁K y) := rfl
      rw [h2, hr, mul_comm (β_B τ) r, map_mul] at h1
      dsimp only [scale_B]
      have haK : inc (algebraMap (𝓞 F₁) F₁ (a_B τ)) ≠ 0 := (map_ne_zero inc).2 (ha_B_F τ)
      rw [mul_div_assoc', eq_div_iff haK, mul_comm _ (inc _), h1]
    · exact ⟨0, by simp⟩
    · rintro u₁ u₂ _ _ ⟨r₁, h₁⟩ ⟨r₂, h₂⟩
      exact ⟨r₁ + r₂, by rw [Matrix.mulVec_add, Pi.add_apply, h₁, h₂, map_add, add_mul]⟩
    · rintro c u _ ⟨r, hr⟩
      refine ⟨c * r, ?_⟩
      rw [Matrix.mulVec_smul, Pi.smul_apply, hr, Algebra.smul_def, map_mul, mul_assoc]
  let b_map : (ι → 𝓞 K) →ₗ[𝓞 K] L_K :=
    { toFun := fun r ↦ ∑ τ : ι, r τ • ⟨b_vec τ, hb_vec_mem τ⟩
      map_add' := fun r₁ r₂ ↦ by
        apply Subtype.ext
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c r ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hb_map_val (r : ι → 𝓞 K) : (b_map r).1 = ∑ j : ι, r j • b_vec j := by
    change (∑ j : ι, r j • (⟨b_vec j, hb_vec_mem j⟩ : L_K)).1 = _
    simp only [Submodule.coe_sum, SetLike.val_smul]
  have hb_map_bij : Function.Bijective b_map := by
    constructor
    · intro r₁ r₂ hr
      have hmul := congrArg (fun u : L_K ↦ M_EK.mulVec u.1) hr
      funext τ
      have heval (r : ι → 𝓞 K) :
          M_EK.mulVec (b_map r).1 τ = algebraMap (𝓞 K) K (r τ) * scale_B τ := by
        rw [hb_map_val r, Matrix.mulVec_sum]
        simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, b_vec,
          Matrix.mulVec_mulVec, hMEK_mul, Matrix.one_mulVec, Algebra.smul_def, Pi.single_apply,
          mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hτ := congrFun hmul τ
      rw [heval r₁, heval r₂] at hτ
      exact IsFractionRing.injective (𝓞 K) K (mul_right_cancel₀ (hscale_B_ne τ) hτ)
    · intro ⟨v, hv⟩
      choose r hr using fun τ ↦ hLK_coord v hv τ
      refine ⟨r, Subtype.ext ?_⟩
      have h1 : M_EK.mulVec (b_map r).1 = M_EK.mulVec v := by
        funext τ
        rw [hr τ, hb_map_val r, Matrix.mulVec_sum]
        simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, b_vec,
          Matrix.mulVec_mulVec, hMEK_mul, Matrix.one_mulVec, Algebra.smul_def, Pi.single_apply,
          mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have h2 := congrArg (M_EK_inv.mulVec ·) h1
      simpa only [Matrix.mulVec_mulVec, hMEK_inv_mul, Matrix.one_mulVec] using h2
  exact ⟨(Pi.basisFun (𝓞 K) ι).map (LinearEquiv.ofBijective b_map hb_map_bij)⟩

/-- Helper (Part B): given a spanning FG `𝓞 F₁`-lattice `L₁ ≤ (ι → F₁)` with
`L_K = span_{𝓞 K} (inc '' L₁)` over `K ≥ F₁`, constructs exact `𝓞 K`-eigenline generators
`c_eig : ι → K` once the eigenline ideals `J_E τ` become principal over `𝓞 K`. -/
private theorem exists_eigenline_gen_of_baseChange
    {F₁ K : IntermediateField ℚ ℂ} [NumberField F₁] [NumberField K]
    (hF₁K : F₁ ≤ K) {ι : Type} [Fintype ι] [DecidableEq ι]
    (L₁ : Submodule (𝓞 F₁) (ι → F₁)) (hL₁_fg : L₁.FG)
    (hL₁_span : Submodule.span F₁ (L₁ : Set (ι → F₁)) = ⊤)
    (d_clr : 𝓞 F₁) (hd_clr_ne : d_clr ≠ 0)
    (hd_clr_mem : ∀ v ∈ L₁, ∀ i : ι, algebraMap (𝓞 F₁) F₁ d_clr * v i ∈ (algebraMap (𝓞 F₁) F₁).range)
    (J_E : ι → Ideal (𝓞 F₁))
    (hJ_E_iff : ∀ (τ : ι) (y : 𝓞 F₁), y ∈ J_E τ ↔
      ∃ x : F₁, Pi.single τ x ∈ L₁ ∧ algebraMap (𝓞 F₁) F₁ d_clr * x = algebraMap (𝓞 F₁) F₁ y)
    (β_E : ι → 𝓞 K) (hβ_E_ne : ∀ τ, β_E τ ≠ 0)
    (hβ_E_eq : ∀ τ, (J_E τ).map (ringOfIntegersIncl hF₁K) = Ideal.span {β_E τ})
    (L_K : Submodule (𝓞 K) (ι → K))
    (hL_K_eq : L_K = Submodule.span (𝓞 K)
      ((fun c : ι → F₁ ↦ (IntermediateField.inclusion hF₁K).toRingHom ∘ c) '' (L₁ : Set (ι → F₁)))) :
    ∃ c_eig : ι → K,
      (∀ τ, c_eig τ ≠ 0) ∧
      (∀ τ, c_eig τ = algebraMap (𝓞 K) K (β_E τ) /
        (IntermediateField.inclusion hF₁K).toRingHom (algebraMap (𝓞 F₁) F₁ d_clr)) ∧
      (∀ (τ : ι) (x : K), Pi.single τ x ∈ L_K ↔
        ∃ a : 𝓞 K, x = algebraMap (𝓞 K) K a * c_eig τ) := by
  classical
  let inc : F₁ →+* K := (IntermediateField.inclusion hF₁K).toRingHom
  have hd_clr_F : algebraMap (𝓞 F₁) F₁ d_clr ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F₁) F₁)).2 hd_clr_ne
  let c_eig (τ : ι) : K :=
    algebraMap (𝓞 K) K (β_E τ) / inc (algebraMap (𝓞 F₁) F₁ d_clr)
  have hc_eig_ne (τ : ι) : c_eig τ ≠ 0 :=
    div_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 (hβ_E_ne τ))
      ((map_ne_zero inc).2 hd_clr_F)
  have hc_eig_mem (τ : ι) : Pi.single τ (c_eig τ) ∈ L_K := by
    have hβ_mem : β_E τ ∈ (J_E τ).map (ringOfIntegersIncl hF₁K) := by
      rw [hβ_E_eq τ]; exact Ideal.subset_span (Set.mem_singleton _)
    have hspan_eq : (J_E τ).map (ringOfIntegersIncl hF₁K) =
        Submodule.span (𝓞 K) ((ringOfIntegersIncl hF₁K) '' (J_E τ : Set (𝓞 F₁))) := rfl
    rw [hspan_eq] at hβ_mem
    refine Submodule.span_induction (p := fun z _ ↦
        (Pi.single τ (algebraMap (𝓞 K) K z / inc (algebraMap (𝓞 F₁) F₁ d_clr)) : ι → K) ∈ L_K)
      ?_ ?_ ?_ ?_ hβ_mem
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx_mem, hx_eq⟩ := (hJ_E_iff τ y).1 hy
      have h_eq : (Pi.single τ (algebraMap (𝓞 K) K (ringOfIntegersIncl hF₁K y) /
            inc (algebraMap (𝓞 F₁) F₁ d_clr)) : ι → K) = inc ∘ (Pi.single τ x : ι → F₁) := by
        funext j
        by_cases hj : j = τ
        · subst hj
          simp only [Pi.single_eq_same, Function.comp_apply]
          have h1 := congrArg inc hx_eq
          rw [map_mul] at h1
          have h2 : inc (algebraMap (𝓞 F₁) F₁ y) = algebraMap (𝓞 K) K (ringOfIntegersIncl hF₁K y) := rfl
          rw [h2] at h1
          exact (div_eq_iff ((map_ne_zero inc).2 hd_clr_F)).2 (by rw [mul_comm]; exact h1.symm)
        · simp [hj]
      rw [h_eq, hL_K_eq]
      exact Submodule.subset_span ⟨Pi.single τ x, hx_mem, rfl⟩
    · simp [L_K.zero_mem]
    · intro z₁ z₂ _ _ h₁ h₂
      rw [map_add, add_div, Pi.single_add]; exact add_mem h₁ h₂
    · intro c z _ hz
      have hsm : (Pi.single τ (algebraMap (𝓞 K) K (c * z) / inc (algebraMap (𝓞 F₁) F₁ d_clr)) : ι → K) =
          c • (Pi.single τ (algebraMap (𝓞 K) K z / inc (algebraMap (𝓞 F₁) F₁ d_clr)) : ι → K) := by
        ext j; by_cases hj : j = τ <;> simp [hj, map_mul, mul_div_assoc, Algebra.smul_def]
      rw [smul_eq_mul, hsm]; exact L_K.smul_mem c hz
  refine ⟨c_eig, hc_eig_ne, fun _ ↦ rfl, fun τ x ↦ ⟨fun hx ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩⟩
  · obtain ⟨w, hwτ, hw_mem⟩ := exists_splitting_functional_of_dedekind_submodule L₁ hL₁_fg hL₁_span τ
    let c₀ : K := inc (algebraMap (𝓞 F₁) F₁ d_clr)
    let β₀ : K := algebraMap (𝓞 K) K (β_E τ)
    let φ : (ι → K) → K := fun u ↦ c₀ * ∑ i : ι, inc (w i) * u i
    have hfunc : ∀ v ∈ L_K, ∃ a : 𝓞 K, φ v = algebraMap (𝓞 K) K a * β₀ := by
      intro v hv
      rw [hL_K_eq] at hv
      refine Submodule.span_induction (p := fun u _ ↦ ∃ a : 𝓞 K, φ u = algebraMap (𝓞 K) K a * β₀)
        ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨u₀, hu₀, rfl⟩
        have hu_sing : Pi.single τ (∑ i : ι, w i * u₀ i) ∈ L₁ := hw_mem u₀ hu₀
        obtain ⟨y, hy_eq⟩ := hd_clr_mem _ hu_sing τ
        rw [Pi.single_eq_same] at hy_eq
        have hy_JE : y ∈ J_E τ := (hJ_E_iff τ y).2 ⟨∑ i : ι, w i * u₀ i, hu_sing, hy_eq.symm⟩
        have hy_span : ringOfIntegersIncl hF₁K y ∈ Ideal.span {β_E τ} := by
          rw [← hβ_E_eq τ]; exact Ideal.mem_map_of_mem _ hy_JE
        obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.1 hy_span
        refine ⟨a, ?_⟩
        have h1 := congrArg inc hy_eq.symm
        rw [map_mul, map_sum] at h1
        simp only [map_mul] at h1
        have h2 : inc (algebraMap (𝓞 F₁) F₁ y) = algebraMap (𝓞 K) K (ringOfIntegersIncl hF₁K y) := rfl
        rw [h2, ha, mul_comm (β_E τ) a, map_mul] at h1
        exact h1
      · exact ⟨0, by simp [φ]⟩
      · rintro u₁ u₂ _ _ ⟨a₁, h₁⟩ ⟨a₂, h₂⟩
        refine ⟨a₁ + a₂, ?_⟩
        dsimp only [φ] at h₁ h₂ ⊢
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, map_add, add_mul, h₁, h₂]
      · rintro c u _ ⟨a, ha⟩
        refine ⟨c * a, ?_⟩
        dsimp only [φ] at ha ⊢
        have hsum : ∑ i : ι, inc (w i) * (c • u) i =
            algebraMap (𝓞 K) K c * ∑ i : ι, inc (w i) * u i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Algebra.smul_def, mul_left_comm]
        rw [hsum, mul_left_comm, ha, map_mul, mul_assoc]
    obtain ⟨a, ha⟩ := hfunc _ hx
    refine ⟨a, ?_⟩
    have hsum_single : ∑ i : ι, inc (w i) * (Pi.single τ x : ι → K) i = x := by
      simp only [Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, hwτ, map_one, one_mul]
    dsimp only [φ, c₀, β₀] at ha
    rw [hsum_single] at ha
    dsimp only [c_eig]
    have hdK : inc (algebraMap (𝓞 F₁) F₁ d_clr) ≠ 0 := (map_ne_zero inc).2 hd_clr_F
    rw [mul_div_assoc', eq_div_iff hdK, mul_comm _ (inc _), ha]
  · rw [ha]
    have hsm : (Pi.single τ (algebraMap (𝓞 K) K a * c_eig τ) : ι → K) =
        a • (Pi.single τ (c_eig τ) : ι → K) := by
      ext j; by_cases hj : j = τ <;> simp [hj, Algebra.smul_def]
    rw [hsm]; exact L_K.smul_mem a (hc_eig_mem τ)

/-- **Unconditional same-stage `𝓞 K`-free Lie lattice and exact `𝓞 K`-eigenline basis `s_upper`**
directly on `ERH.canonicalCMStageOver P s K _` for EVERY number field `K ≥ K₀` (NEVER re-selecting
an existential stage!). Produces a single fixed `K₀ ≥ ERH.canonicalCMStageField P s` (containing
all CM embeddings `Φ τ (𝓞 (P.E s))` AND all host-imaginary parameters `P.hostEmb ρ P.rF`) and a
single nonzero scale profile `s_upper : P.Φ s → ℂ` such that for **every** finite extension
`K ≥ K₀`, on `G := ERH.canonicalCMStageOver P s K (hK₀.trans hK₀K)` there exist a diagonal CM
eigen-Lie-chart `(V_e, z_e, t_e)`, a global `𝓞 K`-basis `b_lat` of
`New.Arakelov.lieLattice G.principal.group z_e`, and exact `𝓞 K`-eigenline generators
`c_eig : P.Φ s → K` satisfying `s_upper τ = K.val (c_eig τ) * t_e τ`. -/
theorem exists_canonicalCMStageOver_free_lieLattice_and_eigenbasis (P : Parameters k) (s : ℕ) :
    ∃ (K₀ : IntermediateField ℚ ℂ) (_ : NumberField K₀) (hK₀ : ERH.canonicalCMStageField P s ≤ K₀)
      (s_upper : P.Φ s → ℂ)
      (hK₀_split : ∀ (a : 𝓞 (P.E s)) (τ : P.Φ s), Φ τ (a : P.E s) ∈ K₀),
      (∀ τ : P.Φ s, s_upper τ ≠ 0) ∧
      (∀ ρ : InfinitePlace k, P.hostEmb ρ P.rF ∈ K₀) ∧
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (hK₀K : K₀ ≤ K),
        let G := ERH.canonicalCMStageOver P s K (hK₀.trans hK₀K)
        letI : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
        letI : ModuleObj (𝓞 (P.E s)) (G.principal.model G.parallelogram).group := G.action
        ∃ (V_e : G.principal.group.left.Opens) (z_e : P.Φ s → Γ(G.principal.group.left, V_e))
          (t_e : P.Φ s → ℂ)
          (_ : Module.Basis (P.Φ s) (𝓞 K) (New.Arakelov.lieLattice G.principal.group z_e))
          (c_eig : P.Φ s → K),
          (∀ τ, t_e τ ≠ 0) ∧
          (∀ τ, c_eig τ ≠ 0) ∧
          (∀ τ, s_upper τ = K.val (c_eig τ) * t_e τ) ∧
          IsLieChart G.principal.group (New.Arakelov.genericBase K) V_e z_e
            (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦ ⟨Φ τ (a : P.E s), hK₀K (hK₀_split a τ)⟩) ∧
          (∀ i j : P.Φ s,
            fderiv ℂ (fun v : P.Φ s × Unit → ℂ ↦
                PointFn.ofSection (z_e i) (CommRingCat.of ℂ) (G.chart.expMap v).left) 0
              (Pi.single (j, ()) 1) = if i = j then (t_e j)⁻¹ else 0) ∧
          (∀ (τ : P.Φ s) (x : K),
            Pi.single τ x ∈ New.Arakelov.lieLattice G.principal.group z_e ↔
              ∃ a : 𝓞 K, x = algebraMap (𝓞 K) K a * c_eig τ) := by
  classical
  -- Step 1: Adjoin all CM embeddings `Φ τ (𝓞 (P.E s))` AND `P.hostEmb ρ P.rF` to `canonicalCMStageField`.
  let F₀ := ERH.canonicalCMStageField P s
  obtain ⟨F₁, _, hF₀F₁, hF₁_split, hF₁_rF⟩ := exists_numberField_containing_cmEmbeddings_and_rF P s F₀
  let G₁ := ERH.canonicalCMStageOver P s F₁ hF₀F₁
  have hpow₁ := ERH.canonicalCMStageOver_powers P s F₁ hF₀F₁
  let : ModuleObj (𝓞 (P.E s)) G₁.principal.group := G₁.action
  let : ModuleObj (𝓞 (P.E s)) (G₁.principal.model G₁.parallelogram).group := G₁.action
  let : ModuleObj ℤ G₁.principal.group := New.instModuleObjInt
  have hdim₁ : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) G₁.principal.group.hom :=
    hpow₁.relativeDimension
  obtain ⟨V₁, z₁, t₁, ht₁, hz₁, hder₁⟩ := G₁.exists_eigenChart_marked hpow₁ hF₁_split
  -- Step 2: Analyze `L₁ := lieLattice G₁.principal.group z₁` over `𝓞 F₁`.
  let L₁ : Submodule (𝓞 F₁) (P.Φ s → F₁) := New.Arakelov.lieLattice G₁.principal.group z₁
  have hz₁_int : IsLieChart G₁.principal.group (New.Arakelov.genericBase F₁) V₁ z₁
      (fun n : ℤ ↦ Matrix.diagonal fun τ : P.Φ s ↦ (n : F₁)) := by
    refine ⟨hz₁.1, fun C φ t' ht' ↦ ⟨(hz₁.2 ht').1, fun D ψ _ y hy ↦ ⟨fun n ↦ ?_, ((hz₁.2 ht').2 hy).2⟩⟩⟩
    have h1 := ((hz₁.2 ht').2 hy).1 (n : 𝓞 (P.E s))
    have hsm : (n : 𝓞 (P.E s)) • y = n • y := by
      rw [← Int.smul_one_eq_cast, smul_assoc, one_smul]
    rw [← hsm, h1]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.map_apply, Matrix.diagonal_apply_eq]
      have hcast : (⟨Φ i ((n : 𝓞 (P.E s)) : P.E s), hF₁_split n i⟩ : F₁) = (n : F₁) :=
        Subtype.ext (by simp)
      rw [hcast, map_intCast]
    · simp [hij]
  have hL₁_fg : L₁.FG := New.Arakelov.lieLattice_fg (O := ℤ) hdim₁ hz₁_int
  obtain ⟨d₀, hd₀_ne, hd₀_mem⟩ := New.Arakelov.exists_single_mem_lieLattice hdim₁ hz₁_int
  have hL₁_span : Submodule.span F₁ (L₁ : Set (P.Φ s → F₁)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hd₀F : algebraMap (𝓞 F₁) F₁ d₀ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F₁) F₁)).2 hd₀_ne
    have hv_eq : v = ∑ τ : P.Φ s, (v τ / algebraMap (𝓞 F₁) F₁ d₀) •
        (Pi.single τ (algebraMap (𝓞 F₁) F₁ d₀) : P.Φ s → F₁) := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact (div_mul_cancel₀ (v j) hd₀F).symm
    rw [hv_eq]
    exact Submodule.sum_mem _ fun τ _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (hd₀_mem τ))
  obtain ⟨B_frac, hB_ne, ⟨e_L⟩⟩ :=
    exists_linearEquiv_pi_fractionalIdeal_of_fg (R := 𝓞 F₁) (K := F₁) L₁ hL₁_fg hL₁_span
  let eqvΦ : P.Φ s ≃ Fin (Module.finrank F₁ (P.Φ s → F₁)) :=
    Fintype.equivOfCardEq (by simp)
  have hB_clear (τ : P.Φ s) : ∃ (a : 𝓞 F₁) (J : Ideal (𝓞 F₁)),
      a ≠ 0 ∧ J ≠ ⊥ ∧
      ∀ x : F₁, x ∈ (B_frac (eqvΦ τ) : Submodule (𝓞 F₁) F₁) ↔
        ∃ y ∈ J, algebraMap (𝓞 F₁) F₁ a * x = algebraMap (𝓞 F₁) F₁ y := by
    obtain ⟨a, ha_nzd, ha_mem⟩ := (B_frac (eqvΦ τ)).isFractional
    have ha_ne : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 ha_nzd
    let J : Ideal (𝓞 F₁) :=
      { carrier := {y : 𝓞 F₁ | ∃ x ∈ (B_frac (eqvΦ τ) : Submodule (𝓞 F₁) F₁),
          algebraMap (𝓞 F₁) F₁ a * x = algebraMap (𝓞 F₁) F₁ y}
        add_mem' := by
          rintro y₁ y₂ ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩
          exact ⟨x₁ + x₂, add_mem hx₁ hx₂, by rw [mul_add, h₁, h₂, map_add]⟩
        zero_mem' := ⟨0, zero_mem _, by simp⟩
        smul_mem' := by
          rintro r y ⟨x, hx, h⟩
          exact ⟨r • x, Submodule.smul_mem _ r hx, by
            rw [Algebra.smul_def, mul_left_comm, h, smul_eq_mul, map_mul]⟩ }
    have hJ_ne : J ≠ ⊥ := by
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (FractionalIdeal.coeToSubmodule_eq_bot.not.mpr (hB_ne (eqvΦ τ)))
      obtain ⟨y, hy⟩ := ha_mem x hx
      intro hbot
      have hy0 : y = 0 := by
        have hmem : y ∈ J := ⟨x, hx, by simpa [Algebra.smul_def] using hy.symm⟩
        rwa [hbot, Ideal.mem_bot] at hmem
      have haF : algebraMap (𝓞 F₁) F₁ a ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F₁) F₁)).2 ha_ne
      have hax : algebraMap (𝓞 F₁) F₁ a * x = 0 := by
        have := hy.symm
        rw [hy0, map_zero] at this
        simpa [Algebra.smul_def] using this
      exact hx0 ((mul_eq_zero.1 hax).resolve_left haF)
    refine ⟨a, J, ha_ne, hJ_ne, fun x ↦ ⟨fun hx ↦ ?_, fun ⟨y, ⟨x', hx', h'⟩, h⟩ ↦ ?_⟩⟩
    · obtain ⟨y, hy⟩ := ha_mem x hx
      exact ⟨y, ⟨x, hx, by simpa [Algebra.smul_def] using hy.symm⟩,
        by simpa [Algebra.smul_def] using hy.symm⟩
    · have haF : algebraMap (𝓞 F₁) F₁ a ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F₁) F₁)).2 ha_ne
      have hxx' : x = x' := mul_left_cancel₀ haF (h.trans h'.symm)
      exact hxx' ▸ hx'
  choose a_B J_B ha_B_ne hJ_B_ne hB_iff using hB_clear
  obtain ⟨d_clr, hd_clr_ne, hd_clr_mem⟩ := exists_clear_denom_submodule L₁ hL₁_fg
  let J_E (τ : P.Φ s) : Ideal (𝓞 F₁) :=
    { carrier := {y : 𝓞 F₁ | ∃ x : F₁, Pi.single τ x ∈ L₁ ∧
        algebraMap (𝓞 F₁) F₁ d_clr * x = algebraMap (𝓞 F₁) F₁ y}
      add_mem' := by
        rintro y₁ y₂ ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩
        refine ⟨x₁ + x₂, ?_, by rw [mul_add, h₁, h₂, map_add]⟩
        rw [Pi.single_add]; exact add_mem hx₁ hx₂
      zero_mem' := ⟨0, by simp, by simp⟩
      smul_mem' := by
        rintro r y ⟨x, hx, h⟩
        refine ⟨algebraMap (𝓞 F₁) F₁ r * x, ?_, by rw [smul_eq_mul, map_mul, ← h]; ring⟩
        have hsm : (Pi.single τ (algebraMap (𝓞 F₁) F₁ r * x) : P.Φ s → F₁) =
            r • (Pi.single τ x : P.Φ s → F₁) := by
          ext j; by_cases hj : j = τ <;> simp [hj, Algebra.smul_def]
        rw [hsm]; exact L₁.smul_mem r hx }
  have hJ_E_ne (τ : P.Φ s) : J_E τ ≠ ⊥ := by
    intro hbot
    have hmem : d_clr * d₀ ∈ J_E τ := ⟨algebraMap (𝓞 F₁) F₁ d₀, hd₀_mem τ, by rw [map_mul]⟩
    rw [hbot, Ideal.mem_bot] at hmem
    exact mul_ne_zero hd_clr_ne hd₀_ne hmem
  -- Step 3: Simultaneously principalize all `J_B τ` and `J_E τ` in a finite extension `K₀ ≥ F₁`.
  let I_all : P.Φ s ⊕ P.Φ s → Ideal (𝓞 F₁) := Sum.elim J_B J_E
  have hI_all_ne (u : P.Φ s ⊕ P.Φ s) (_ : u ∈ Finset.univ) : I_all u ≠ ⊥ := by
    cases u with
    | inl τ => exact hJ_B_ne τ
    | inr τ => exact hJ_E_ne τ
  obtain ⟨K₀, _, hF₁K₀, hprinc⟩ :=
    exists_intermediateField_principalizing_finset_complex F₁ Finset.univ I_all hI_all_ne
  choose β_B₀ hβ_B₀_ne hβ_B₀_eq' using fun τ ↦ hprinc (Sum.inl τ) (Finset.mem_univ _)
  choose β_E₀ hβ_E₀_ne hβ_E₀_eq' using fun τ ↦ hprinc (Sum.inr τ) (Finset.mem_univ _)
  have hd_clr_F : algebraMap (𝓞 F₁) F₁ d_clr ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F₁) F₁)).2 hd_clr_ne
  let c_eig₀ (τ : P.Φ s) : K₀ :=
    algebraMap (𝓞 K₀) K₀ (β_E₀ τ) / (IntermediateField.inclusion hF₁K₀).toRingHom (algebraMap (𝓞 F₁) F₁ d_clr)
  have hc_eig₀_ne (τ : P.Φ s) : c_eig₀ τ ≠ 0 :=
    div_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K₀) K₀)).2 (hβ_E₀_ne τ))
      ((map_ne_zero _).2 hd_clr_F)
  let s_upper (τ : P.Φ s) : ℂ := K₀.val (c_eig₀ τ) * t₁ τ
  have hs_upper (τ : P.Φ s) : s_upper τ ≠ 0 :=
    mul_ne_zero ((map_ne_zero K₀.val).2 (hc_eig₀_ne τ)) (ht₁ τ)
  have hK₀_split : ∀ (a : 𝓞 (P.E s)) (τ : P.Φ s), Φ τ (a : P.E s) ∈ K₀ :=
    fun a τ ↦ hF₁K₀ (hF₁_split a τ)
  have hK₀_rF : ∀ ρ : InfinitePlace k, P.hostEmb ρ P.rF ∈ K₀ :=
    fun ρ ↦ hF₁K₀ (hF₁_rF ρ)
  refine ⟨K₀, inferInstance, hF₀F₁.trans hF₁K₀, s_upper, hK₀_split, hs_upper, hK₀_rF, ?_⟩
  -- Step 4: Instantiate on `G := ERH.canonicalCMStageOver P s K _` for EVERY `K ≥ K₀`!
  intro K _ hK₀K
  have hF₁K : F₁ ≤ K := hF₁K₀.trans hK₀K
  let : Algebra F₁ K := (IntermediateField.inclusion hF₁K).toAlgebra
  have : IsScalarTower ℚ F₁ K := IsScalarTower.of_algebraMap_eq fun q ↦ Subtype.ext rfl
  let G := ERH.canonicalCMStageOver P s K ((hF₀F₁.trans hF₁K₀).trans hK₀K)
  let : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  let : ModuleObj (𝓞 (P.E s)) (G.principal.model G.parallelogram).group := G.action
  let : ModuleObj (𝓞 (P.E s)) (ERH.canonicalCMStageOver P s F₁ hF₀F₁).principal.group := G₁.action
  let : ModuleObj (𝓞 (P.E s)) (ERH.canonicalCMStageOver P s K ((hF₀F₁.trans hF₁K₀).trans hK₀K)).principal.group := G.action
  obtain ⟨p_int, hp_int, hproj_K⟩ := canonicalCMStageOver_isGroupBaseChange_between P s hF₀F₁ hF₁K
  have hK_split : ∀ (a : 𝓞 (P.E s)) (τ : P.Φ s), Φ τ (a : P.E s) ∈ K :=
    fun a τ ↦ hK₀K (hK₀_split a τ)
  let V_e : G.principal.group.left.Opens := p_int.left ⁻¹ᵁ V₁
  let z_e : P.Φ s → Γ(G.principal.group.left, V_e) := New.pullChart p_int z₁
  have hz_e : IsLieChart G.principal.group (New.Arakelov.genericBase K) V_e z_e
      (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦ ⟨Φ τ (a : P.E s), hK_split a τ⟩) := by
    have hz_e_raw := New.Arakelov.isLieChart_pullChart (O := 𝓞 (P.E s)) hp_int hz₁
    convert hz_e_raw using 2
    funext i j
    by_cases hij : i = j
    · subst hij; simp; rfl
    · simp [hij]
  have hder_e : ∀ i j : P.Φ s,
      fderiv ℂ (fun v : P.Φ s × Unit → ℂ ↦
          PointFn.ofSection (z_e i) (CommRingCat.of ℂ) (G.chart.expMap v).left) 0
        (Pi.single (j, ()) 1) = if i = j then (t₁ j)⁻¹ else 0 := by
    intro i j
    have h0_V_e : LandsIn (G.chart.expMap 0).left V_e := by
      have h0 := (hz_e.2 (φ := CommRingCat.ofHom K.val.toRingHom)
        (t := CubicalFibreModel.complexBase K.val.toRingHom)
        (by rw [New.Arakelov.genericBase, CubicalFibreModel.complexBase, ← Spec.map_comp,
          ← CommRingCat.ofHom_comp])).1
      rw [map_zero G.chart.expMap]
      exact h0
    have hhol_G : HolomorphicAt (fun v : P.Φ s × Unit → ℂ ↦ (G.chart.expMap v).left) 0 :=
      G.chart.holomorphic 0
    have hgerm : (fun v : P.Φ s × Unit → ℂ ↦ PointFn.ofSection (z_e i) (CommRingCat.of ℂ)
          (G.chart.expMap v).left) =ᶠ[𝓝 0]
        (fun v : P.Φ s × Unit → ℂ ↦ PointFn.ofSection (z₁ i) (CommRingCat.of ℂ)
          (G₁.chart.expMap v).left) := by
      filter_upwards [(hhol_G (PointFn.isRegularOn_ofSection (z_e i)) h0_V_e).1] with v hv
      change PointFn.ofSection (p_int.left.app V₁ (z₁ i)) _ _ = _
      rw [Scheme.Hom.app_eq_appLE, PointFn.ofSection_appLE p_int.left le_rfl (z₁ i) hv]
      exact congrArg (PointFn.ofSection (z₁ i) (CommRingCat.of ℂ)) (hproj_K v)
    rw [hgerm.fderiv_eq]
    exact hder₁ i j
  have hL_K_eq : New.Arakelov.lieLattice G.principal.group z_e = Submodule.span (𝓞 K)
      ((fun c : P.Φ s → F₁ ↦ (IntermediateField.inclusion hF₁K).toRingHom ∘ c) '' (L₁ : Set (P.Φ s → F₁))) :=
    New.Arakelov.lieLattice_baseChange (O := 𝓞 (P.E s)) hp_int hdim₁ hz₁
  let β_B (τ : P.Φ s) : 𝓞 K := ringOfIntegersIncl hK₀K (β_B₀ τ)
  let β_E (τ : P.Φ s) : 𝓞 K := ringOfIntegersIncl hK₀K (β_E₀ τ)
  have hβ_B_ne (τ : P.Φ s) : β_B τ ≠ 0 := fun h0 ↦
    hβ_B₀_ne τ (RingOfIntegers.ext (Subtype.ext (congrArg (fun z : 𝓞 K ↦ ((z : K) : ℂ)) h0)))
  have hβ_E_ne (τ : P.Φ s) : β_E τ ≠ 0 := fun h0 ↦
    hβ_E₀_ne τ (RingOfIntegers.ext (Subtype.ext (congrArg (fun z : 𝓞 K ↦ ((z : K) : ℂ)) h0)))
  have hβ_B_eq (τ : P.Φ s) : (J_B τ).map (ringOfIntegersIncl hF₁K) = Ideal.span {β_B τ} := by
    rw [ideal_map_ringOfIntegersIncl_comp hF₁K₀ hK₀K,
      show (J_B τ).map (ringOfIntegersIncl hF₁K₀) = Ideal.span {β_B₀ τ} from hβ_B₀_eq' τ,
      Ideal.map_span, Set.image_singleton]
  have hβ_E_eq (τ : P.Φ s) : (J_E τ).map (ringOfIntegersIncl hF₁K) = Ideal.span {β_E τ} := by
    rw [ideal_map_ringOfIntegersIncl_comp hF₁K₀ hK₀K,
      show (J_E τ).map (ringOfIntegersIncl hF₁K₀) = Ideal.span {β_E₀ τ} from hβ_E₀_eq' τ,
      Ideal.map_span, Set.image_singleton]
  obtain ⟨b_lat⟩ :=
    exists_free_basis_of_baseChange hF₁K L₁ d₀ hd₀_ne hd₀_mem B_frac e_L eqvΦ
      a_B ha_B_ne J_B hJ_B_ne hB_iff d_clr hd_clr_ne hd_clr_mem
      β_B hβ_B_ne hβ_B_eq (New.Arakelov.lieLattice G.principal.group z_e) hL_K_eq
  obtain ⟨c_eig, hc_eig_ne, hc_eig_eq, hc_eig_iff⟩ :=
    exists_eigenline_gen_of_baseChange hF₁K L₁ hL₁_fg hL₁_span d_clr hd_clr_ne hd_clr_mem
      J_E (fun _ _ ↦ Iff.rfl) β_E hβ_E_ne hβ_E_eq
      (New.Arakelov.lieLattice G.principal.group z_e) hL_K_eq
  have hs_eq (τ : P.Φ s) : s_upper τ = K.val (c_eig τ) * t₁ τ := by
    dsimp only [s_upper, c_eig₀]
    congr 1
    rw [hc_eig_eq τ]
    dsimp only [β_E]
    rw [map_div₀, map_div₀]
    rfl
  exact ⟨V_e, z_e, t₁, b_lat, c_eig, ht₁, hc_eig_ne, hs_eq, hz_e, hder_e, hc_eig_iff⟩

/-- **Unramified-prime unit determinant of the CM eigenbasis inside the global `𝓞 K`-Lie basis:**
for any prime `p` with `¬ (p : ℤ) ∣ NumberField.discr (P.E s)` (in particular EVERY
`SplitsCompletely (P.E s) p`), the integral matrix expressing `{Pi.single τ (c_eig τ)}` in the
global `𝓞 K`-basis `b_lat` of `lieLattice G.principal.group z_e` has `p`-adic unit determinant! -/
theorem norm_det_eigenToBasis_eq_one_of_not_dvd_discr {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : MarkedPrincipalCMStage P s K)
    (hK_split : ∀ (a : 𝓞 (P.E s)) (τ : P.Φ s), Φ τ (a : P.E s) ∈ K)
    (V_e : G.principal.group.left.Opens) (z_e : P.Φ s → Γ(G.principal.group.left, V_e))
    (hz_e : letI := G.action; IsLieChart G.principal.group (New.Arakelov.genericBase K) V_e z_e
      (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦ ⟨Φ τ (a : P.E s), hK_split a τ⟩))
    (b_lat : Module.Basis (P.Φ s) (𝓞 K) (New.Arakelov.lieLattice G.principal.group z_e))
    (c_eig : P.Φ s → K) (_hc_eig_ne : ∀ τ, c_eig τ ≠ 0)
    (hc_eig_iff : ∀ (τ : P.Φ s) (x : K),
      Pi.single τ x ∈ New.Arakelov.lieLattice G.principal.group z_e ↔
        ∃ a : 𝓞 K, x = algebraMap (𝓞 K) K a * c_eig τ)
    (p : ℕ) [hp : Fact p.Prime] [PadicPlace p]
    (hdiscr : ¬ (p : ℤ) ∣ NumberField.discr (P.E s)) :
    let hc_mem (τ : P.Φ s) : Pi.single τ (c_eig τ) ∈ New.Arakelov.lieLattice G.principal.group z_e :=
      (hc_eig_iff τ (c_eig τ)).2 ⟨1, by simp⟩
    let M_eig : Matrix (P.Φ s) (P.Φ s) (𝓞 K) :=
      Matrix.of fun i τ ↦ b_lat.repr ⟨Pi.single τ (c_eig τ), hc_mem τ⟩ i
    ‖ιₚ (K.val (algebraMap (𝓞 K) K M_eig.det))‖ = 1 := by
  classical
  intro hc_mem M_eig
  let : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  -- Extend `hK_split` to field embeddings `emb : P.Φ s → (P.E s →+* K)`.
  have hK_field (x : P.E s) (τ : P.Φ s) : Φ τ x ∈ K := by
    obtain ⟨n, d, _, hnd⟩ := IsFractionRing.div_surjective (A := 𝓞 (P.E s)) x
    rw [← hnd, map_div₀]
    exact K.div_mem (hK_split n τ) (hK_split d τ)
  let emb (τ : P.Φ s) : P.E s →+* K :=
    { toFun := fun x ↦ ⟨Φ τ x, hK_field x τ⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y ↦ Subtype.ext (map_add _ x y) }
  have hemb_inj : Function.Injective emb := by
    intro τ₁ τ₂ h
    rw [← PlaceEmbedding.mk_Φ τ₁, ← PlaceEmbedding.mk_Φ τ₂]
    congr 1
    ext x
    exact congrArg Subtype.val (RingHom.congr_fun h x)
  -- For every `τ₁ ≠ τ₂`, there exists `a : 𝓞 (P.E s)` with `‖ιₚ (Φ τ₁ a - Φ τ₂ a)‖ = 1`.
  have hdiff_unit (τ₁ τ₂ : P.Φ s) (hne : τ₁ ≠ τ₂) :
      ∃ a : 𝓞 (P.E s), ‖ιₚ (Φ τ₁ (a : P.E s) - Φ τ₂ (a : P.E s))‖ = 1 := by
    by_contra hall
    push Not at hall
    have hlt (a : 𝓞 (P.E s)) : ‖ιₚ (Φ τ₁ (a : P.E s) - Φ τ₂ (a : P.E s))‖ < 1 :=
      lt_of_le_of_ne
        (by
          rw [map_sub, sub_eq_add_neg]
          refine le_trans (IsUltrametricDist.norm_add_le_max _ _) ?_
          rw [norm_neg]
          exact max_le (New.norm_ringOfIntegers_le (ιₚ.comp (Φ τ₁)) a)
            (New.norm_ringOfIntegers_le (ιₚ.comp (Φ τ₂)) a))
        (hall a)
    let bE := NumberField.integralBasis (P.E s)
    let e : Module.Free.ChooseBasisIndex ℤ (𝓞 (P.E s)) ≃ (P.E s →ₐ[ℚ] ℂ) :=
      Fintype.equivOfCardEq (by rw [AlgHom.card ℚ (P.E s) ℂ, Module.finrank_eq_card_basis bE])
    let B := Algebra.embeddingsMatrixReindex ℚ ℂ bE e
    let M : Matrix _ _ ℂ_[p] := B.map ιₚ
    let j₁ := e.symm (Φ τ₁).toRatAlgHom
    let j₂ := e.symm (Φ τ₂).toRatAlgHom
    have hjne : j₁ ≠ j₂ := by
      intro h
      have h1 : Φ τ₁ = Φ τ₂ := congrArg AlgHom.toRingHom (e.symm.injective h)
      exact hne (by rw [← PlaceEmbedding.mk_Φ τ₁, ← PlaceEmbedding.mk_Φ τ₂, h1])
    let N := M.updateCol j₁ (fun i ↦ M i j₁ - M i j₂)
    have hdet_eq : N.det = M.det := by
      simpa [N, sub_eq_add_neg] using M.det_updateCol_add_smul_self hjne (-1)
    have hN_le (i v) : ‖N i v‖ ≤ 1 := by
      by_cases hv : v = j₁
      · subst hv
        have hcol : N i j₁ = ιₚ (Φ τ₁ ((RingOfIntegers.basis (P.E s) i : 𝓞 (P.E s)) : P.E s) -
            Φ τ₂ ((RingOfIntegers.basis (P.E s) i : 𝓞 (P.E s)) : P.E s)) := by
          simp [N, M, B, bE, j₁, j₂, Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix,
            NumberField.integralBasis_apply]
        rw [hcol]; exact (hlt _).le
      · rw [show N i v = M i v from Matrix.updateCol_ne hv]
        simpa [M, B, bE, Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix,
          NumberField.integralBasis_apply] using
          New.norm_ringOfIntegers_le (ιₚ.comp (e v).toRingHom) (RingOfIntegers.basis (P.E s) i)
    have hN_lt (i) : ‖N i j₁‖ < 1 := by
      have hcol : N i j₁ = ιₚ (Φ τ₁ ((RingOfIntegers.basis (P.E s) i : 𝓞 (P.E s)) : P.E s) -
          Φ τ₂ ((RingOfIntegers.basis (P.E s) i : 𝓞 (P.E s)) : P.E s)) := by
        simp [N, M, B, bE, j₁, j₂, Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix,
          NumberField.integralBasis_apply]
      rw [hcol]; exact hlt _
    have hdet_lt : ‖N.det‖ < 1 := by
      rw [Matrix.det_apply]
      have hterm (σ₀ : Equiv.Perm _) : ‖Equiv.Perm.sign σ₀ • ∏ i, N (σ₀ i) i‖ < 1 := by
        rw [Units.smul_def, zsmul_eq_mul, norm_mul]
        have hsign : ‖((Equiv.Perm.sign σ₀ : ℤ) : ℂ_[p])‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h | h <;> simp [h]
        rw [hsign, one_mul, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₁)]
        have hrest : ∏ i ∈ Finset.univ.erase j₁, ‖N (σ₀ i) i‖ ≤ 1 := by
          have hfin_prod : ∀ s : Finset (Module.Free.ChooseBasisIndex ℤ (𝓞 (P.E s))),
              ∏ i ∈ s, ‖N (σ₀ i) i‖ ≤ 1 := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha]
              calc ‖N (σ₀ a) a‖ * ∏ i ∈ s, ‖N (σ₀ i) i‖
                  ≤ 1 * 1 := mul_le_mul (hN_le _ _) ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
          exact hfin_prod (Finset.univ.erase j₁)
        calc ‖N (σ₀ j₁) j₁‖ * ∏ i ∈ Finset.univ.erase j₁, ‖N (σ₀ i) i‖
            ≤ ‖N (σ₀ j₁) j₁‖ * 1 := mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
          _ < 1 := by simpa using hN_lt (σ₀ j₁)
      have hfin : ∀ s : Finset (Equiv.Perm _),
          ‖∑ σ ∈ s, Equiv.Perm.sign σ • ∏ i, N (σ i) i‖ < 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hterm a) ih)
      exact hfin Finset.univ
    have hsq : M.det ^ 2 = (NumberField.discr (P.E s) : ℂ_[p]) := by
      have hd := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bE e
      rw [← NumberField.coe_discr] at hd
      change (ιₚ.mapMatrix B).det ^ 2 = _
      rw [← RingHom.map_det, ← map_pow]
      simpa using congrArg ιₚ hd.symm
    have hdiscr_lt : ‖(NumberField.discr (P.E s) : ℂ_[p])‖ < 1 := by
      rw [← hsq, norm_pow, ← hdet_eq]
      exact pow_lt_one₀ (norm_nonneg _) hdet_lt two_ne_zero
    have hdiscr_norm1 : ‖(NumberField.discr (P.E s) : ℂ_[p])‖ = 1 := by
      have hndvd_nat : ¬ p ∣ (NumberField.discr (P.E s)).natAbs := fun h ↦
        hdiscr (Int.natCast_dvd.2 h)
      have hcop : p.Coprime (NumberField.discr (P.E s)).natAbs :=
        hp.out.coprime_iff_not_dvd.2 hndvd_nat
      rcases Int.natAbs_eq (NumberField.discr (P.E s)) with h | h
      · rw [h, Int.cast_natCast]
        exact hcop.norm_natCast_eq_one ℂ_[p]
      · rw [h, Int.cast_neg, norm_neg, Int.cast_natCast]
        exact hcop.norm_natCast_eq_one ℂ_[p]
    linarith
  -- For each `τ`, build `d_τ ∈ eigenProd emb τ` with `‖ιₚ (K.val (d_τ : K))‖ = 1`.
  have hd_ex (τ : P.Φ s) : ∃ d : 𝓞 K,
      d ∈ ERH.MarkedCMTypeLattice.eigenProd emb τ ∧ ‖ιₚ (K.val (algebraMap (𝓞 K) K d))‖ = 1 := by
    choose a ha using fun τ' (h : τ' ∈ Finset.univ.erase τ) ↦
      hdiff_unit τ τ' (Finset.mem_erase.1 h).1.symm
    let factor (τ' : P.Φ s) (h : τ' ∈ Finset.univ.erase τ) : 𝓞 K :=
      RingOfIntegers.mapRingHom (emb τ) (a τ' h) - RingOfIntegers.mapRingHom (emb τ') (a τ' h)
    refine ⟨∏ τ' ∈ (Finset.univ.erase τ).attach, factor τ'.1 τ'.2, ?_, ?_⟩
    · rw [ERH.MarkedCMTypeLattice.eigenProd, ← Finset.prod_attach (Finset.univ.erase τ)]
      exact Ideal.prod_mem_prod fun τ' _ ↦
        Ideal.subset_span ⟨a τ'.1 τ'.2, rfl⟩
    · rw [map_prod, map_prod, map_prod, norm_prod]
      refine Finset.prod_eq_one fun τ' _ ↦ ?_
      change ‖ιₚ (Φ τ ((a τ'.1 τ'.2 : 𝓞 (P.E s)) : P.E s) -
        Φ τ'.1 ((a τ'.1 τ'.2 : 𝓞 (P.E s)) : P.E s))‖ = 1
      exact ha τ'.1 τ'.2
  choose d_τ hd_τ_mem hd_τ_norm using hd_ex
  -- Apply `single_mem_embOrderLattice_iff` + `lieLattice_mul_mem_of_diagonal_isLieChart` to get
  -- `d_τ * (b_lat j).1 τ = r_{τ, j} * c_eig τ`.
  have hdiag_eq : ∀ a : 𝓞 (P.E s),
      (Matrix.diagonal fun τ ↦ (⟨Φ τ (a : P.E s), hK_split a τ⟩ : K)) =
        Matrix.diagonal fun τ ↦ emb τ (a : P.E s) := fun _ ↦ rfl
  have hr_ex (τ j : P.Φ s) : ∃ r : 𝓞 K,
      algebraMap (𝓞 K) K (d_τ τ) * (b_lat j).1 τ = algebraMap (𝓞 K) K r * c_eig τ := by
    have hsing_emb : (Pi.single τ (algebraMap (𝓞 K) K (d_τ τ)) : P.Φ s → K) ∈
        ERH.MarkedCMTypeLattice.embOrderLattice emb :=
      (ERH.MarkedCMTypeLattice.single_mem_embOrderLattice_iff hemb_inj τ (d_τ τ)).2 (hd_τ_mem τ)
    have hmul_lat := ERH.MarkedCMTypeLattice.lieLattice_mul_mem_of_diagonal_isLieChart
      hz_e hdiag_eq hsing_emb (b_lat j).2
    have hmul_eq : (Pi.single τ (algebraMap (𝓞 K) K (d_τ τ)) : P.Φ s → K) * (b_lat j).1 =
        Pi.single τ (algebraMap (𝓞 K) K (d_τ τ) * (b_lat j).1 τ) := by
      funext i; by_cases hi : i = τ <;> simp [hi]
    rw [hmul_eq] at hmul_lat
    exact (hc_eig_iff τ _).1 hmul_lat
  choose r_mat hr_mat using hr_ex
  -- Assemble the integer inverse matrix `N_mat` with `M_eig * N_mat = d_all • 1` over `𝓞 K`!
  let d_all : 𝓞 K := ∏ τ : P.Φ s, d_τ τ
  let N_mat : Matrix (P.Φ s) (P.Φ s) (𝓞 K) :=
    Matrix.of fun τ j ↦ (∏ τ' ∈ Finset.univ.erase τ, d_τ τ') * r_mat τ j
  have hMN : M_eig * N_mat = d_all • (1 : Matrix (P.Φ s) (P.Φ s) (𝓞 K)) := by
    apply Matrix.ext
    intro i j
    -- Compare the `b_lat`-representations of `d_all • b_lat j` and `∑ τ, N_mat τ j • ⟨Pi.single τ (c_eig τ), _⟩`!
    have hvec_eq : (∑ τ : P.Φ s, N_mat τ j • (⟨Pi.single τ (c_eig τ), hc_mem τ⟩ :
          New.Arakelov.lieLattice G.principal.group z_e)) = d_all • b_lat j := by
      apply Subtype.ext
      funext τ
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        Algebra.smul_def, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, N_mat, Matrix.of_apply, map_mul, mul_assoc, ← hr_mat τ j]
      rw [← mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ τ)]
    have hrepr := congrArg (fun u ↦ b_lat.repr u i) hvec_eq
    rw [map_sum, map_smul, b_lat.repr_self] at hrepr
    have hsum_apply : (∑ x : P.Φ s, b_lat.repr (N_mat x j • ⟨Pi.single x (c_eig x), hc_mem x⟩)) i =
        ∑ x : P.Φ s, N_mat x j * b_lat.repr ⟨Pi.single x (c_eig x), hc_mem x⟩ i := by
      have h1 : (∑ x : P.Φ s, b_lat.repr (N_mat x j • ⟨Pi.single x (c_eig x), hc_mem x⟩)) i =
          ∑ x : P.Φ s, (b_lat.repr (N_mat x j • ⟨Pi.single x (c_eig x), hc_mem x⟩)) i := by
        induction (Finset.univ : Finset (P.Φ s)) using Finset.induction_on with
        | empty => simp
        | insert a s ha _ => simp [Finset.sum_insert ha]
      rw [h1]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply] at hrepr
    change ∑ τ : P.Φ s, b_lat.repr ⟨Pi.single τ (c_eig τ), hc_mem τ⟩ i * N_mat τ j =
      d_all * (if i = j then 1 else 0)
    rw [show (if i = j then (1 : 𝓞 K) else 0) = if j = i then 1 else 0 by
      by_cases hij : i = j <;> simp [hij, eq_comm], ← hrepr]
    refine Finset.sum_congr rfl fun τ _ ↦ mul_comm _ _
  have hdet_mul := congrArg (fun A : Matrix (P.Φ s) (P.Φ s) (𝓞 K) ↦
    ‖ιₚ (K.val (algebraMap (𝓞 K) K A.det))‖) hMN
  rw [Matrix.det_mul, map_mul, map_mul, map_mul, norm_mul,
    Matrix.det_smul, Matrix.det_one, mul_one, map_pow, map_pow, map_pow, norm_pow] at hdet_mul
  have hd_all_norm : ‖ιₚ (K.val (algebraMap (𝓞 K) K d_all))‖ = 1 := by
    simp only [d_all, map_prod, norm_prod]
    exact Finset.prod_eq_one fun τ _ ↦ hd_τ_norm τ
  rw [hd_all_norm, one_pow] at hdet_mul
  have hM_le : ‖ιₚ (K.val (algebraMap (𝓞 K) K M_eig.det))‖ ≤ 1 :=
    New.norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom) M_eig.det
  have hN_le : ‖ιₚ (K.val (algebraMap (𝓞 K) K N_mat.det))‖ ≤ 1 :=
    New.norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom) N_mat.det
  nlinarith [norm_nonneg (ιₚ (K.val (algebraMap (𝓞 K) K M_eig.det))),
    norm_nonneg (ιₚ (K.val (algebraMap (𝓞 K) K N_mat.det)))]

end CoverAndEigenbasis

/-! ## §2. Arbitrary-Given-Stage Integral Tangent Matrix, Unramified Unit Jacobian & `JointStageChartData` -/

section StageTangentAndChartData

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- Helper: `awaySubring (𝓞 K) K r` equals the range of `IsLocalization.Away.lift r ... : Localization.Away r →+* K`. -/
lemma range_awayLift_eq_awaySubring {K : Type} [Field K] [NumberField K]
    {r : 𝓞 K} (hr : r ≠ 0) :
    let hrK : IsUnit (algebraMap (𝓞 K) K r) :=
      IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 hr)
    Set.range (IsLocalization.Away.lift (S := Localization.Away r) r hrK) =
      (awaySubring (𝓞 K) K r : Set K) := by
  intro hrK
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj r y
    refine ⟨n, a, ?_⟩
    have h1 := congrArg (IsLocalization.Away.lift (S := Localization.Away r) r hrK) ha
    rw [map_mul, map_pow, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq, mul_comm] at h1
    exact h1.symm
  · rintro ⟨n, a, ha⟩
    let ρ : Localization.Away r →+* K := IsLocalization.Away.lift (S := Localization.Away r) r hrK
    let u : (Localization.Away r)ˣ := (IsLocalization.Away.algebraMap_isUnit r).unit
    refine ⟨(u⁻¹ : (Localization.Away r)ˣ) ^ n * algebraMap (𝓞 K) (Localization.Away r) a, ?_⟩
    have hmul : algebraMap (𝓞 K) K r ^ n *
        ρ ((u⁻¹ : (Localization.Away r)ˣ) ^ n * algebraMap (𝓞 K) (Localization.Away r) a) =
        algebraMap (𝓞 K) K a := by
      have h1 : algebraMap (𝓞 K) K r = ρ (u : Localization.Away r) := by
        change algebraMap (𝓞 K) K r = ρ (algebraMap (𝓞 K) (Localization.Away r) r)
        exact (IsLocalization.Away.lift_eq r hrK r).symm
      rw [h1, ← map_pow, ← map_mul, ← mul_assoc, ← mul_pow]
      change ρ ((u * u⁻¹ : (Localization.Away r)ˣ).1 ^ n * algebraMap (𝓞 K) (Localization.Away r) a) = _
      rw [mul_inv_cancel, Units.val_one, one_pow, one_mul, IsLocalization.Away.lift_eq]
    exact mul_left_cancel₀ (pow_ne_zero n hrK.ne_zero) (hmul.trans ha)

/-- Helper: relating `deriv` of a regular section along `markedExpMap` to `chartChange`. -/
private lemma deriv_ofSection_eq_chartChange {K E : Type} [Field K] [NumberField K]
    [Field E] [CMType E] [WeilData E]
    {A : Over (Spec (CommRingCat.of (𝓞 K)))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    (σ : K →+* ℂ) (e : (InfinitePlace E × Unit → ℂ) →+ (Over.mk (CubicalFibreModel.complexBase σ) ⟶ A))
    (he : HolomorphicAt (fun w ↦ (e w).left) 0)
    {V₁ V₂ : A.left.Opens} {z₁ : InfinitePlace E → Γ(A.left, V₁)}
    {z₂ : InfinitePlace E → Γ(A.left, V₂)}
    {m₁ m₂ : 𝓞 E → Matrix (InfinitePlace E) (InfinitePlace E) (CommRingCat.of K)}
    (hz₁ : IsLieChart A (New.Arakelov.genericBase K) V₁ z₁ m₁)
    (hz₂ : IsLieChart A (New.Arakelov.genericBase K) V₂ z₂ m₂)
    (v : InfinitePlace E × Unit → ℂ) (c : InfinitePlace E → K)
    (hc : ∀ i : InfinitePlace E,
      fderiv ℂ (fun w ↦ PointFn.ofSection (z₁ i) (CommRingCat.of ℂ) (e w).left) 0 v = σ (c i))
    (j : InfinitePlace E) :
    deriv (fun t : ℂ ↦ PointFn.ofSection (z₂ j) (CommRingCat.of ℂ) (e (t • v)).left) 0 =
      σ (New.Arakelov.chartChange z₂ hz₁ (New.Arakelov.genDualBase_eq K) c j) := by
  let htℂ : Spec.map ((CommRingCat.ofHom σ) ≫ CommRingCat.ofHom (TrivSqZeroExt.inlHom ℂ ℂ)) ≫
      New.Arakelov.genericBase K = New.Arakelov.fieldDualBase σ := by
    rw [New.Arakelov.fieldDualBase, Category.id_comp]
  have hch_bc := New.Arakelov.chartChange_baseChange (χ := σ) (z' := z₂) hz₁ hz₂
    (New.Arakelov.genDualBase_eq K) rfl c
  -- Build the 1-variable jet `y_ℂ : Over.mk (fieldDualBase σ) ⟶ A` of `t ↦ e (t • v)` at `0`.
  have hline : HolomorphicAt (fun t : ℂ ↦ (e (t • v)).left) 0 := by
    have hsm : AnalyticAt ℂ (fun t : ℂ ↦ t • v) 0 :=
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v).analyticAt 0
    have he' : HolomorphicAt (fun w ↦ (e w).left) ((0 : ℂ) • v) := by simpa using he
    exact he'.comp (g := fun t : ℂ ↦ t • v) (v₀ := 0) hsm
  obtain ⟨arc, harc⟩ := exists_taylorArc hline
  let trunc2 : PowerSeries ℂ →+* TrivSqZeroExt ℂ ℂ :=
    { toFun := fun f ↦ TrivSqZeroExt.inl (PowerSeries.constantCoeff f) +
        TrivSqZeroExt.inr (PowerSeries.coeff 1 f)
      map_one' := by ext <;> simp
      map_mul' := fun f g ↦ by
        ext
        · simp
        · simp [PowerSeries.coeff_one_mul]; ring
      map_zero' := by ext <;> simp
      map_add' := fun f g ↦ by ext <;> simp }
  let y_left : Spec (CommRingCat.of (TrivSqZeroExt ℂ ℂ)) ⟶ A.left := specMap trunc2 ≫ arc
  have hcomp_base : y_left ≫ A.hom = New.Arakelov.fieldDualBase σ := by
    have harc_base : arc ≫ A.hom = specMap (PowerSeries.C (R := ℂ)) ≫ CubicalFibreModel.complexBase σ := by
      have harc_A : IsTaylorArc (fun _ : ℂ ↦ CubicalFibreModel.complexBase σ) (arc ≫ A.hom) := by
        have h1 := harc.comp A.hom
        have hfun : (fun t : ℂ ↦ (e (t • v)).left ≫ A.hom) = fun _ ↦ CubicalFibreModel.complexBase σ :=
          funext fun t ↦ Over.w (e (t • v))
        rwa [hfun] at h1
      refine PointFn.point_eq_of_ofSection_eq (isAffineOpen_top (Spec (CommRingCat.of (𝓞 K))))
        landsIn_top landsIn_top fun s_top ↦ ?_
      have h1 := (harc_A ⊤ _ (PointFn.isRegularOn_ofSection s_top) landsIn_top).2
      rw [h1, taylorAtZero_const]
      exact (PointFn.isRegularOn_ofSection s_top (CommRingCat.ofHom (PowerSeries.C (R := ℂ)))
        (CubicalFibreModel.complexBase σ) landsIn_top).symm
    change (specMap trunc2 ≫ arc) ≫ A.hom = _
    rw [Category.assoc, harc_base, ← Category.assoc, CubicalFibreModel.complexBase,
      New.Arakelov.fieldDualBase, New.Arakelov.genericBase, Category.id_comp,
      specMap, specMap, specMap, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r; ext <;> simp [trunc2]
  let y : Over.mk (New.Arakelov.fieldDualBase σ) ⟶ A := Over.homMk y_left hcomp_base
  have hy_inf : IsInfinitesimal (New.Arakelov.dualFst ℂ) y := by
    have hf : (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom.comp trunc2 = PowerSeries.constantCoeff := by
      ext f; simp [trunc2]
    have h0_left : (e ((0 : ℂ) • v)).left = (0 : Over.mk (CubicalFibreModel.complexBase σ) ⟶ A).left := by
      rw [zero_smul, map_zero]
    have hbase_fst : Spec.map (New.Arakelov.dualFst ℂ) ≫ New.Arakelov.fieldDualBase σ =
        CubicalFibreModel.complexBase σ := by
      rw [New.Arakelov.fieldDualBase, CubicalFibreModel.complexBase, New.Arakelov.genericBase,
        Category.id_comp, specMap, ← Spec.map_comp, ← Spec.map_comp]
      congr 1
    apply Over.OverMorphism.ext
    change Spec.map (New.Arakelov.dualFst ℂ) ≫ (specMap trunc2 ≫ arc) =
      (0 : Over.mk (Spec.map (New.Arakelov.dualFst ℂ) ≫ New.Arakelov.fieldDualBase σ) ⟶ A).left
    rw [← Category.assoc, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hf, harc.at_zero,
      h0_left, ← New.Arakelov.comp_zeroSection, ← New.Arakelov.comp_zeroSection, hbase_fst]
  have hcoords_of {V : A.left.Opens} (s_sec : Γ(A.left, V))
      (h0V : LandsIn (0 : Over.mk (CubicalFibreModel.complexBase σ) ⟶ A).left V) :
      (New.tangentCoords (fun _ : Unit ↦ s_sec) y ()).snd =
        deriv (fun t : ℂ ↦ PointFn.ofSection s_sec (CommRingCat.of ℂ) (e (t • v)).left) 0 := by
    have h0_e : LandsIn (e ((0 : ℂ) • v)).left V := by rw [zero_smul, map_zero]; exact h0V
    have ha := harc V _ (PointFn.isRegularOn_ofSection s_sec) h0_e
    have hval : PointFn.ofSection s_sec (CommRingCat.of (TrivSqZeroExt ℂ ℂ)) y.left =
        trunc2 (PointFn.ofSection s_sec (CommRingCat.of (PowerSeries ℂ)) arc) :=
      PointFn.isRegularOn_ofSection s_sec (CommRingCat.ofHom trunc2) arc ha.1
    have h0_val : (PointFn.ofSection s_sec (CommRingCat.of (TrivSqZeroExt ℂ ℂ))
        (0 : Over.mk (New.Arakelov.fieldDualBase σ) ⟶ A).left).snd = 0 := by
      have h0_comp : (0 : Over.mk (New.Arakelov.fieldDualBase σ) ⟶ A).left =
          specMap (TrivSqZeroExt.inlHom ℂ ℂ) ≫
            (0 : Over.mk (CubicalFibreModel.complexBase σ) ⟶ A).left := by
        have hbw : specMap (TrivSqZeroExt.inlHom ℂ ℂ) ≫ CubicalFibreModel.complexBase σ =
            New.Arakelov.fieldDualBase σ := by
          rw [New.Arakelov.fieldDualBase, CubicalFibreModel.complexBase, New.Arakelov.genericBase,
            Category.id_comp, specMap, specMap, ← Spec.map_comp, ← Spec.map_comp]
          congr 1
        rw [← New.Arakelov.comp_zeroSection, ← New.Arakelov.comp_zeroSection, ← Category.assoc, hbw]
      rw [h0_comp, PointFn.isRegularOn_ofSection s_sec (CommRingCat.ofHom (TrivSqZeroExt.inlHom ℂ ℂ)) _ h0V]
      simp
    change (PointFn.ofSection s_sec _ y.left - PointFn.ofSection s_sec _ _).snd = _
    rw [TrivSqZeroExt.snd_sub, h0_val, sub_zero, hval, ha.2]
    simp [trunc2, taylorAtZero, PowerSeries.coeff_mk]
  have hy_eq : y = New.Arakelov.tangentOf hz₁ htℂ (σ ∘ c) := by
    refine (New.Arakelov.existsUnique_tangent hz₁ htℂ (σ ∘ c)).unique ⟨hy_inf, fun i ↦ ?_⟩
      ⟨New.Arakelov.isInfinitesimal_tangentOf hz₁ htℂ _, New.Arakelov.snd_tangentCoords_tangentOf hz₁ htℂ _⟩
    have h0V₁ : LandsIn (0 : Over.mk (CubicalFibreModel.complexBase σ) ⟶ A).left V₁ :=
      hz₁.zero_landsIn (φ := CommRingCat.ofHom σ)
        (by rw [New.Arakelov.genericBase, CubicalFibreModel.complexBase, ← Spec.map_comp,
          ← CommRingCat.ofHom_comp])
    have h1 := hcoords_of (z₁ i) h0V₁
    have hchain : deriv (fun t : ℂ ↦ PointFn.ofSection (z₁ i) (CommRingCat.of ℂ) (e (t • v)).left) 0 =
        fderiv ℂ (fun w ↦ PointFn.ofSection (z₁ i) (CommRingCat.of ℂ) (e w).left) 0 v := by
      have h0e : LandsIn ((fun w ↦ (e w).left) 0) V₁ := by
        change LandsIn (e 0).left V₁; rw [map_zero]; exact h0V₁
      have hdiff : DifferentiableAt ℂ (fun w ↦ PointFn.ofSection (z₁ i) (CommRingCat.of ℂ) (e w).left) 0 :=
        (he (PointFn.isRegularOn_ofSection (z₁ i)) h0e).2.differentiableAt
      let L_sm : ℂ →L[ℂ] (InfinitePlace E × Unit → ℂ) :=
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v
      have hcomp := (show HasFDerivAt (fun w ↦ PointFn.ofSection (z₁ i) (CommRingCat.of ℂ) (e w).left) _ (L_sm 0)
        from by simpa [L_sm] using hdiff.hasFDerivAt).comp 0 (L_sm.hasFDerivAt (x := 0))
      have hd := hcomp.hasDerivAt.deriv
      have hfn : ((fun w ↦ PointFn.ofSection (z₁ i) (CommRingCat.of ℂ) (e w).left) ∘ ⇑L_sm) =
          fun t : ℂ ↦ PointFn.ofSection (z₁ i) (CommRingCat.of ℂ) (e (t • v)).left := rfl
      rw [hfn] at hd
      simpa [L_sm, ContinuousLinearMap.comp_apply] using hd
    exact h1.trans (hchain.trans (hc i))
  have h0V₂ : LandsIn (0 : Over.mk (CubicalFibreModel.complexBase σ) ⟶ A).left V₂ :=
    hz₂.zero_landsIn (φ := CommRingCat.ofHom σ)
      (by rw [New.Arakelov.genericBase, CubicalFibreModel.complexBase, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp])
  have h2 := hcoords_of (z₂ j) h0V₂
  rw [← h2, hy_eq]
  change (New.Arakelov.chartChange z₂ hz₁ htℂ (σ ∘ c)) j = σ _
  exact congrFun hch_bc j

/-- Helper: constructs the invertible `awaySubring (𝓞 K) K f_α` chart-change matrices `M_α, M_α_inv`
and `IsLieChart` structure on a local affine étale chart `(V_α, z_α)` containing `0` over
`Localization.Away f_α`. -/
private theorem exists_local_chartChange_matrix_awaySubring {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K]
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))} [ModuleObj (𝓞 (P.E s)) M.group]
    (hdim : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) M.group.hom)
    (hK_split : ∀ (a : 𝓞 (P.E s)) (τ : P.Φ s), Φ τ (a : P.E s) ∈ K)
    (V_e : M.group.left.Opens) (z_e : P.Φ s → Γ(M.group.left, V_e))
    (hz_e : IsLieChart M.group (New.Arakelov.genericBase K) V_e z_e
      (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦ ⟨Φ τ (a : P.E s), hK_split a τ⟩))
    (b_lat : Module.Basis (P.Φ s) (𝓞 K) (New.Arakelov.lieLattice M.group z_e))
    (c_eig : P.Φ s → K) (hc_eig_ne : ∀ τ, c_eig τ ≠ 0)
    (hc_mem : ∀ τ : P.Φ s, Pi.single τ (c_eig τ) ∈ New.Arakelov.lieLattice M.group z_e)
    (f_α : 𝓞 K) (hf_ne : f_α ≠ 0)
    (V_α : M.group.left.Opens)
    (z_α : P.Φ s → Γ(M.group.left, V_α))
    (hz_α : IsEtaleChart M.group.hom V_α z_α)
    (h0_α : LandsIn (0 : Over.mk (specMap (algebraMap (𝓞 K) (Localization.Away f_α))) ⟶
      M.group).left V_α) :
    let M_eig : Matrix (P.Φ s) (P.Φ s) (𝓞 K) :=
      Matrix.of fun i τ ↦ b_lat.repr ⟨Pi.single τ (c_eig τ), hc_mem τ⟩ i
    ∃ (m_α : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (CommRingCat.of K)),
      IsLieChart M.group (New.Arakelov.genericBase K) V_α z_α m_α ∧
      ∃ (M_α M_α_inv : Matrix (P.Φ s) (P.Φ s) K),
      M_α * M_α_inv = 1 ∧ M_α_inv * M_α = 1 ∧
      (∀ i j, M_α i j ∈ awaySubring (𝓞 K) K f_α) ∧
      (∀ i j, M_α_inv i j ∈ awaySubring (𝓞 K) K f_α) ∧
      (∀ τ j : P.Φ s,
        New.Arakelov.chartChange z_α hz_e (New.Arakelov.genDualBase_eq K) (Pi.single τ (c_eig τ)) j =
          (M_α * M_eig.map (algebraMap (𝓞 K) K)) j τ) ∧
      (∀ (j : P.Φ s) (y : Over.mk (New.Arakelov.intDualBase K) ⟶ M.group)
        (_ : New.Arakelov.IsIntegralTangent M.group y)
        (_ : New.Arakelov.lieCoords M.group z_e y = (b_lat j).1) (i : P.Φ s),
        let hrK : IsUnit (algebraMap (𝓞 K) K f_α) :=
          IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 hf_ne)
        let ρ_α : Localization.Away f_α →+* K := IsLocalization.Away.lift (S := Localization.Away f_α) f_α hrK
        ρ_α ((New.tangentCoords z_α
          (New.Arakelov.dualRestrict (algebraMap (𝓞 K) (Localization.Away f_α)) rfl y) i).snd) =
          M_α i j) := by
  classical
  intro M_eig
  let R_α := Localization.Away f_α
  let hrK : IsUnit (algebraMap (𝓞 K) K f_α) :=
    IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 hf_ne)
  let ρ_α : R_α →+* K := IsLocalization.Away.lift (S := R_α) f_α hrK
  have hρ_comp : ρ_α.comp (algebraMap (𝓞 K) R_α) = algebraMap (𝓞 K) K :=
    IsLocalization.Away.lift_comp f_α hrK
  have hbase_α : specMap ρ_α ≫ specMap (algebraMap (𝓞 K) R_α) = New.Arakelov.genericBase K := by
    rw [New.Arakelov.genericBase, specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hρ_comp]
  have h0_K : LandsIn (specMap (algebraMap (𝓞 K) K) ≫ (0 : 𝟙_ _ ⟶ M.group).left) V_α := by
    have h0_eq : (0 : Over.mk (New.Arakelov.genericBase K) ⟶ M.group).left =
        specMap (algebraMap (𝓞 K) K) ≫ (0 : 𝟙_ _ ⟶ M.group).left :=
      (New.Arakelov.comp_zeroSection (New.Arakelov.genericBase K)).symm
    have h0_comp : specMap ρ_α ≫ (0 : Over.mk (specMap (algebraMap (𝓞 K) R_α)) ⟶ M.group).left =
        (0 : Over.mk (New.Arakelov.genericBase K) ⟶ M.group).left := by
      rw [← New.Arakelov.comp_zeroSection, ← New.Arakelov.comp_zeroSection, ← Category.assoc, hbase_α]
    rw [← h0_eq, ← h0_comp]
    exact h0_α.comp _
  let eqv : P.Φ s ≃ Fin (Fintype.card (P.Φ s)) := Fintype.equivFin (P.Φ s)
  have hz_fin : IsEtaleChart M.group.hom V_α (fun k ↦ z_α (eqv.symm k)) :=
    isEtaleChart_reindex eqv.symm hz_α
  obtain ⟨m_fin, hm_fin⟩ := hz_fin.exists_isLieChart_on_base (O := 𝓞 (P.E s))
    (New.Arakelov.genericBase K) (by rw [← New.Arakelov.comp_zeroSection]; exact h0_K)
  have hlie_fin := hm_fin (φ := 𝟙 (CommRingCat.of K)) (by rw [Spec.map_id, Category.id_comp])
  let m_α : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (CommRingCat.of K) :=
    fun a i j ↦ m_fin a (eqv i) (eqv j)
  have hz_α_lie : IsLieChart M.group (New.Arakelov.genericBase K) V_α z_α m_α := by
    refine ⟨hz_α, fun C φ t' ht' ↦ ⟨hlie_fin.zero_landsIn ht', fun D ψ _ y hy ↦ ⟨fun a ↦ ?_, fun x hx ↦ ?_⟩⟩⟩
    · funext τ
      have h1 := congrFun (hlie_fin.tangentCoords_smul ht' hy a) (eqv τ)
      have htc_eq (w : Over.mk t' ⟶ M.group) (k : Fin (Fintype.card (P.Φ s))) :
          New.tangentCoords (fun l ↦ z_α (eqv.symm l)) w k = New.tangentCoords z_α w (eqv.symm k) := rfl
      rw [htc_eq, Equiv.symm_apply_apply] at h1
      rw [h1]
      change ∑ k : Fin (Fintype.card (P.Φ s)),
          φ.hom (m_fin a (eqv τ) k) * New.tangentCoords (fun l ↦ z_α (eqv.symm l)) y k =
        ∑ j : P.Φ s, φ.hom (m_fin a (eqv τ) (eqv j)) * New.tangentCoords z_α y j
      exact (Equiv.sum_comp eqv (fun k ↦ φ.hom (m_fin a (eqv τ) k) *
        New.tangentCoords (fun l ↦ z_α (eqv.symm l)) y k)).symm.trans
        (Finset.sum_congr rfl fun j _ ↦ by rw [htc_eq, Equiv.symm_apply_apply])
    · funext τ
      have h1 := congrFun (hlie_fin.tangentCoords_add ht' hy hx) (eqv τ)
      have htc_eq (w : Over.mk t' ⟶ M.group) (k : Fin (Fintype.card (P.Φ s))) :
          New.tangentCoords (fun l ↦ z_α (eqv.symm l)) w k = New.tangentCoords z_α w (eqv.symm k) := rfl
      simpa only [Pi.add_apply, htc_eq, Equiv.symm_apply_apply] using h1
  let chE : (P.Φ s → K) ≃ₗ[K] (P.Φ s → K) :=
    New.Arakelov.chartChangeEquiv z_α hz_e hz_α_lie (New.Arakelov.genDualBase_eq K)
  let B_mat : Matrix (P.Φ s) (P.Φ s) K := Matrix.of fun i j ↦ (b_lat j).1 i
  have hB_mul_Meig : B_mat * M_eig.map (algebraMap (𝓞 K) K) = Matrix.diagonal c_eig := by
    apply Matrix.ext
    intro i τ
    have hsum : ∑ j : P.Φ s, b_lat.repr ⟨Pi.single τ (c_eig τ), hc_mem τ⟩ j • b_lat j =
        ⟨Pi.single τ (c_eig τ), hc_mem τ⟩ := b_lat.sum_repr _
    have hval := congrFun (congrArg Subtype.val hsum) i
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      Algebra.smul_def, Pi.single_apply] at hval
    change ∑ j : P.Φ s, (b_lat j).1 i * algebraMap (𝓞 K) K (M_eig j τ) = Matrix.diagonal c_eig i τ
    rw [Matrix.diagonal_apply]
    have hsw : ∑ j : P.Φ s, (b_lat j).1 i * algebraMap (𝓞 K) K (M_eig j τ) =
        ∑ j : P.Φ s, algebraMap (𝓞 K) K (b_lat.repr ⟨Pi.single τ (c_eig τ), hc_mem τ⟩ j) * (b_lat j).1 i :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hsw, hval]
    by_cases h : i = τ
    · subst h; simp
    · simp [h]
  have hdet_B : B_mat.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hB_mul_Meig
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_diagonal] at h1
    exact Finset.prod_ne_zero_iff.2 (fun τ _ ↦ hc_eig_ne τ) h1.symm
  let chMat : Matrix (P.Φ s) (P.Φ s) K := LinearMap.toMatrix' chE.toLinearMap
  have hdet_ch : chMat.det ≠ 0 := by
    have hu : IsUnit chMat := LinearMap.isUnit_toMatrix'_iff.2 ((Module.End.isUnit_iff _).2 chE.bijective)
    exact (Matrix.isUnit_iff_isUnit_det chMat).1 hu |>.ne_zero
  let M_α : Matrix (P.Φ s) (P.Φ s) K := chMat * B_mat
  have hdet_M : M_α.det ≠ 0 := by
    rw [Matrix.det_mul]; exact mul_ne_zero hdet_ch hdet_B
  let M_α_inv : Matrix (P.Φ s) (P.Φ s) K := M_α⁻¹
  have hM_mul_inv : M_α * M_α_inv = 1 := Matrix.mul_nonsing_inv M_α (isUnit_iff_ne_zero.2 hdet_M)
  have hM_inv_mul : M_α_inv * M_α = 1 := Matrix.nonsing_inv_mul M_α (isUnit_iff_ne_zero.2 hdet_M)
  have hM_col (j i : P.Φ s) : M_α i j = chE (b_lat j).1 i := by
    change (chMat * B_mat) i j = _
    have h1 : (chMat * B_mat) i j = chMat.mulVec (fun r ↦ B_mat r j) i := rfl
    rw [h1, LinearMap.toMatrix'_mulVec]
    rfl
  have h0_dual_α : LandsIn (0 : Over.mk (New.Arakelov.algDualBase K R_α) ⟶ M.group).left V_α := by
    have hcomp : New.Arakelov.algDualBase K R_α =
        specMap (TrivSqZeroExt.inlHom R_α R_α) ≫ specMap (algebraMap (𝓞 K) R_α) := by
      rw [New.Arakelov.algDualBase, New.Arakelov.intDualBase, specMap, specMap, ← Spec.map_comp,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r; ext <;> simp [New.Arakelov.dualMap]
    rw [← New.Arakelov.comp_zeroSection, hcomp, Category.assoc, New.Arakelov.comp_zeroSection]
    exact h0_α.comp _
  have hM_eval (j : P.Φ s) (y : Over.mk (New.Arakelov.intDualBase K) ⟶ M.group)
      (hy : New.Arakelov.IsIntegralTangent M.group y)
      (hy_coords : New.Arakelov.lieCoords M.group z_e y = (b_lat j).1) (i : P.Φ s) :
      ρ_α ((New.tangentCoords z_α
        (New.Arakelov.dualRestrict (algebraMap (𝓞 K) R_α) rfl y) i).snd) = M_α i j := by
    rw [hM_col j i]
    have hy_α : IsInfinitesimal (New.Arakelov.dualFst R_α)
        (New.Arakelov.dualRestrict (algebraMap (𝓞 K) R_α) (rfl : _ = New.Arakelov.algDualBase K R_α) y) :=
      New.Arakelov.isInfinitesimal_dualRestrict _ _ hy
    have hgen_eq : New.Arakelov.genericTangent M.group y =
        New.Arakelov.dualRestrict ρ_α (New.Arakelov.algDualBase_comp_of ρ_α hρ_comp)
          (New.Arakelov.dualRestrict (algebraMap (𝓞 K) R_α) rfl y) := by
      have h1 : Spec.map (CommRingCat.ofHom (New.Arakelov.dualMap (ρ_α.comp (algebraMap (𝓞 K) R_α)))) ≫
          New.Arakelov.intDualBase K = New.Arakelov.genDualBase K := by
        rw [hρ_comp]; rfl
      rw [New.Arakelov.dualRestrict_dualRestrict _ _ rfl (New.Arakelov.algDualBase_comp_of ρ_α hρ_comp) h1]
      exact New.Arakelov.dualRestrict_eq_of_eq hρ_comp.symm rfl h1 y
    have hcoords := congrFun (New.Arakelov.tangentCoords_dualRestrict (z := z_α) ρ_α
      (New.Arakelov.algDualBase_comp_of ρ_α hρ_comp) h0_dual_α hy_α) i
    change ρ_α _ = New.Arakelov.chartChange z_α hz_e (New.Arakelov.genDualBase_eq K) (b_lat j).1 i
    rw [← hy_coords, ← New.Arakelov.lieCoords_eq_chartChange z_α hz_e hy]
    simp only [New.Arakelov.lieCoords]
    rw [hgen_eq, hcoords, Function.comp_apply, New.Arakelov.snd_dualMap]
  have hM_mem (i j : P.Φ s) : M_α i j ∈ awaySubring (𝓞 K) K f_α := by
    rw [← SetLike.mem_coe, ← range_awayLift_eq_awaySubring hf_ne]
    obtain ⟨y, hy, hy_coords⟩ := (New.Arakelov.mem_lieLattice_iff M.group z_e hz_e).1 (b_lat j).2
    exact ⟨(New.tangentCoords z_α (New.Arakelov.dualRestrict (algebraMap (𝓞 K) R_α) rfl y) i).snd,
      hM_eval j y hy hy_coords i⟩
  have hM_inv_mem (i j : P.Φ s) : M_α_inv i j ∈ awaySubring (𝓞 K) K f_α := by
    obtain ⟨J_cov, _, g_cov, ρ_cov, W_cov, w_cov, m_cov, hc_cov⟩ :=
      New.Arakelov.exists_isChartCover (O := 𝓞 (P.E s)) (A := M.group) hdim
    obtain ⟨y₀, hy₀_inf, hy₀_coords⟩ :=
      (hz_α.existsUnique_tangentCoords_eq h0_dual_α (New.isSqZeroExt_fstHom (R := R_α) (M := R_α))
        (fun l ↦ (TrivSqZeroExt.inr ((Pi.single j (1 : R_α) : P.Φ s → R_α) l) : TrivSqZeroExt R_α R_α))
        (fun l ↦ TrivSqZeroExt.fst_inr (R := R_α) (M := R_α) ((Pi.single j (1 : R_α) : P.Φ s → R_α) l))).exists
    let x_vec : P.Φ s → K := chE.symm (Pi.single j (1 : K))
    have hy₀_eq : New.Arakelov.dualRestrict ρ_α (New.Arakelov.algDualBase_comp_of ρ_α hρ_comp) y₀ =
        New.Arakelov.tangentOf hz_e (New.Arakelov.genDualBase_eq K) x_vec := by
      refine (New.Arakelov.existsUnique_tangent hz_α_lie (New.Arakelov.genDualBase_eq K)
        (Pi.single j (1 : K))).unique
        ⟨New.Arakelov.isInfinitesimal_dualRestrict _ _ hy₀_inf, fun l ↦ ?_⟩
        ⟨New.Arakelov.isInfinitesimal_tangentOf hz_e (New.Arakelov.genDualBase_eq K) x_vec, fun l ↦ ?_⟩
      · rw [New.Arakelov.tangentCoords_dualRestrict (z := z_α) ρ_α
          (New.Arakelov.algDualBase_comp_of ρ_α hρ_comp) h0_dual_α hy₀_inf,
          Function.comp_apply, hy₀_coords, New.Arakelov.snd_dualMap, TrivSqZeroExt.snd_inr]
        by_cases hlj : l = j <;> simp [hlj]
      · exact congrFun (chE.apply_symm_apply (Pi.single j (1 : K))) l
    obtain ⟨N, hN_mem⟩ := New.Arakelov.exists_pow_smul_mem_lieLattice hc_cov hz_e f_α ρ_α hρ_comp
      hy₀_inf hy₀_eq
    refine ⟨N, b_lat.repr ⟨(algebraMap (𝓞 K) K (f_α ^ N)) • x_vec, hN_mem⟩ i, ?_⟩
    have hsum_eq : B_mat.mulVec (fun r ↦ algebraMap (𝓞 K) K
        (b_lat.repr ⟨(algebraMap (𝓞 K) K (f_α ^ N)) • x_vec, hN_mem⟩ r)) =
        (algebraMap (𝓞 K) K (f_α ^ N)) • x_vec := by
      have htot := b_lat.sum_repr ⟨(algebraMap (𝓞 K) K (f_α ^ N)) • x_vec, hN_mem⟩
      funext l
      have hv := congrFun (congrArg Subtype.val htot) l
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply] at hv
      change ∑ r : P.Φ s, (b_lat r).1 l * _ = _
      rw [Pi.smul_apply, ← hv]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      exact (mul_comm _ _).trans (Algebra.smul_def _ _).symm
    have hM_mul : M_α.mulVec (fun r ↦ algebraMap (𝓞 K) K
        (b_lat.repr ⟨(algebraMap (𝓞 K) K (f_α ^ N)) • x_vec, hN_mem⟩ r)) =
        (algebraMap (𝓞 K) K (f_α ^ N)) • Pi.single j (1 : K) := by
      dsimp only [M_α]
      rw [← Matrix.mulVec_mulVec, hsum_eq, Matrix.mulVec_smul, LinearMap.toMatrix'_mulVec]
      exact congrArg ((algebraMap (𝓞 K) K (f_α ^ N)) • ·) (chE.apply_symm_apply _)
    have hinv_apply := congrArg (fun u ↦ M_α_inv.mulVec u i) hM_mul
    rw [Matrix.mulVec_mulVec, hM_inv_mul, Matrix.one_mulVec, Matrix.mulVec_smul,
      Pi.smul_apply, smul_eq_mul] at hinv_apply
    have hcol_inv : M_α_inv.mulVec (Pi.single j (1 : K)) i = M_α_inv i j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hpow_eq : algebraMap (𝓞 K) K (f_α ^ N) = algebraMap (𝓞 K) K f_α ^ N := map_pow _ _ _
    rw [← hpow_eq, ← hcol_inv]
    exact hinv_apply
  have hch_eig (τ j : P.Φ s) :
      New.Arakelov.chartChange z_α hz_e (New.Arakelov.genDualBase_eq K) (Pi.single τ (c_eig τ)) j =
        (M_α * M_eig.map (algebraMap (𝓞 K) K)) j τ := by
    have hvec : (Pi.single τ (c_eig τ) : P.Φ s → K) =
        B_mat.mulVec (fun r ↦ algebraMap (𝓞 K) K (M_eig r τ)) := by
      funext l
      have h1 := congrFun (congrFun hB_mul_Meig l) τ
      change (B_mat.mulVec (fun r ↦ algebraMap (𝓞 K) K (M_eig r τ))) l = Matrix.diagonal c_eig l τ at h1
      rw [h1, Matrix.diagonal_apply]
      by_cases h : l = τ
      · subst h; simp
      · simp [h]
    change chE.toLinearMap (Pi.single τ (c_eig τ)) j = _
    rw [hvec, ← LinearMap.toMatrix'_mulVec chE.toLinearMap, Matrix.mulVec_mulVec]
    rfl
  exact ⟨m_α, hz_α_lie, M_α, M_α_inv, hM_mul_inv, hM_inv_mul, hM_mem, hM_inv_mem, hch_eig, hM_eval⟩

/-- **Arbitrary-given-stage integral tangent matrix & unramified/split unit Jacobian determinant:**
for ANY given `G : MarkedPrincipalCMStage P s K` carrying a free `𝓞 K`-Lie lattice & CM eigenbasis
`(V_e, z_e, t_e, b_lat, c_eig)` and ANY global étale origin chart `(V, z, hz, h0_V)` on `G`:
1. The first-order tangent derivatives along `s_upper τ := K.val (c_eig τ) * t_e τ` are given by an
   **`𝓞 K`-integral matrix** `M_tan : Matrix (P.Φ s) (P.Φ s) (𝓞 K)` (supplying `h_tan : deriv ... ∈ K`
   AND all-prime integrality `∀ p, ‖ιₚ (deriv ... 0)‖ ≤ 1`!);
2. `M_tan.det ≠ 0` (supplying `hX_lin`!);
3. For every prime `p` with `¬ (p : ℤ) ∣ NumberField.discr (P.E s)` (in particular EVERY
   `SplitsCompletely (P.E s) p` and EVERY good prime `¬ p ∣ P.q₁ s`),
   `‖ιₚ (K.val (algebraMap (𝓞 K) K M_tan.det))‖ = 1`! -/
theorem _root_.ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.exists_integral_tangentMatrix_of_free_lieLattice
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : MarkedPrincipalCMStage P s K)
    (hK_split : ∀ (a : 𝓞 (P.E s)) (τ : P.Φ s), Φ τ (a : P.E s) ∈ K)
    (V_e : G.principal.group.left.Opens) (z_e : P.Φ s → Γ(G.principal.group.left, V_e))
    (t_e : P.Φ s → ℂ) (ht_e : ∀ τ, t_e τ ≠ 0)
    (hz_e : letI := G.action; IsLieChart G.principal.group (New.Arakelov.genericBase K) V_e z_e
      (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦ ⟨Φ τ (a : P.E s), hK_split a τ⟩))
    (hder_e : ∀ i j : P.Φ s,
      fderiv ℂ (fun v : P.Φ s × Unit → ℂ ↦
          PointFn.ofSection (z_e i) (CommRingCat.of ℂ) (G.chart.expMap v).left) 0
        (Pi.single (j, ()) 1) = if i = j then (t_e j)⁻¹ else 0)
    (b_lat : Module.Basis (P.Φ s) (𝓞 K) (New.Arakelov.lieLattice G.principal.group z_e))
    (c_eig : P.Φ s → K) (hc_eig_ne : ∀ τ, c_eig τ ≠ 0)
    (hc_eig_iff : ∀ (τ : P.Φ s) (x : K),
      Pi.single τ x ∈ New.Arakelov.lieLattice G.principal.group z_e ↔
        ∃ a : 𝓞 K, x = algebraMap (𝓞 K) K a * c_eig τ)
    (V : G.principal.group.left.Opens)
    (z : P.Φ s → Γ(G.principal.group.left, V))
    (hz : IsEtaleChart G.principal.group.hom V z)
    (h0_V : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left V) :
    let s_upper : P.Φ s → ℂ := fun τ ↦ K.val (c_eig τ) * t_e τ
    ∃ M_tan : Matrix (P.Φ s) (P.Φ s) (𝓞 K),
      M_tan.det ≠ 0 ∧
      (∀ τ j : P.Φ s,
        deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
            (G.chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 =
          K.val (algebraMap (𝓞 K) K (M_tan j τ))) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ¬ (p : ℤ) ∣ NumberField.discr (P.E s) →
        ‖ιₚ (K.val (algebraMap (𝓞 K) K M_tan.det))‖ = 1) := by
  classical
  intro s_upper
  let : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  let : ModuleObj (𝓞 (P.E s)) (G.principal.model G.parallelogram).group := G.action
  have hdim : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) G.principal.group.hom :=
    (G.hasMarkedThetaPowers P s).relativeDimension
  have hc_mem (τ : P.Φ s) : Pi.single τ (c_eig τ) ∈ New.Arakelov.lieLattice G.principal.group z_e :=
    (hc_eig_iff τ (c_eig τ)).2 ⟨1, by simp⟩
  let M_eig : Matrix (P.Φ s) (P.Φ s) (𝓞 K) :=
    Matrix.of fun i τ ↦ b_lat.repr ⟨Pi.single τ (c_eig τ), hc_mem τ⟩ i
  have h0_one : LandsIn (0 : Over.mk (specMap (algebraMap (𝓞 K) (Localization.Away (1 : 𝓞 K)))) ⟶
      G.principal.group).left V := by
    rw [← New.Arakelov.comp_zeroSection]
    exact h0_V.comp _
  obtain ⟨m_z, hz_lie, M_1, M_1_inv, hM_mul_inv, hM_inv_mul, hM_mem, hM_inv_mem, hch_eig, -⟩ :=
    exists_local_chartChange_matrix_awaySubring (M := G.principal.model G.parallelogram) hdim
      hK_split V_e z_e hz_e b_lat c_eig hc_eig_ne hc_mem (1 : 𝓞 K) one_ne_zero V z hz h0_one
  have hmem_one (x : K) (hx : x ∈ awaySubring (𝓞 K) K (1 : 𝓞 K)) :
      ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = x := by
    obtain ⟨n, a, ha⟩ := hx
    exact ⟨a, by simpa using ha⟩
  choose M_int hM_int using fun i j ↦ hmem_one (M_1 i j) (hM_mem i j)
  choose M_int_inv hM_int_inv using fun i j ↦ hmem_one (M_1_inv i j) (hM_inv_mem i j)
  let A_int : Matrix (P.Φ s) (P.Φ s) (𝓞 K) := Matrix.of M_int
  let A_int_inv : Matrix (P.Φ s) (P.Φ s) (𝓞 K) := Matrix.of M_int_inv
  have hA_map : A_int.map (algebraMap (𝓞 K) K) = M_1 := by
    apply Matrix.ext; intro i j; exact hM_int i j
  have hA_inv_map : A_int_inv.map (algebraMap (𝓞 K) K) = M_1_inv := by
    apply Matrix.ext; intro i j; exact hM_int_inv i j
  have hA_mul_inv : A_int * A_int_inv = 1 := by
    apply Matrix.ext; intro i j
    apply IsFractionRing.injective (𝓞 K) K
    have h1 := congrFun (congrFun hM_mul_inv i) j
    rw [← hA_map, ← hA_inv_map, ← Matrix.map_mul] at h1
    simpa [Matrix.one_apply] using h1
  have hdet_A_unit : IsUnit A_int.det :=
    isUnit_iff_exists_inv.2 ⟨A_int_inv.det, by rw [← Matrix.det_mul, hA_mul_inv, Matrix.det_one]⟩
  let M_tan : Matrix (P.Φ s) (P.Φ s) (𝓞 K) := A_int * M_eig
  have hM_eig_det_ne : M_eig.det ≠ 0 := by
    intro h0
    let B_mat : Matrix (P.Φ s) (P.Φ s) K := Matrix.of fun i j ↦ (b_lat j).1 i
    have hB_mul : B_mat * M_eig.map (algebraMap (𝓞 K) K) = Matrix.diagonal c_eig := by
      apply Matrix.ext; intro i τ
      have hsum : ∑ j : P.Φ s, b_lat.repr ⟨Pi.single τ (c_eig τ), hc_mem τ⟩ j • b_lat j =
          ⟨Pi.single τ (c_eig τ), hc_mem τ⟩ := b_lat.sum_repr _
      have hval := congrFun (congrArg Subtype.val hsum) i
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        Algebra.smul_def, Pi.single_apply] at hval
      change ∑ j : P.Φ s, (b_lat j).1 i * algebraMap (𝓞 K) K (M_eig j τ) = Matrix.diagonal c_eig i τ
      rw [Matrix.diagonal_apply]
      have hsw : ∑ j : P.Φ s, (b_lat j).1 i * algebraMap (𝓞 K) K (M_eig j τ) =
          ∑ j : P.Φ s, algebraMap (𝓞 K) K (b_lat.repr ⟨Pi.single τ (c_eig τ), hc_mem τ⟩ j) * (b_lat j).1 i :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hsw, hval]
      by_cases h : i = τ
      · subst h; simp
      · simp [h]
    have hdet := congrArg Matrix.det hB_mul
    rw [Matrix.det_mul, Matrix.det_diagonal] at hdet
    have hmap_det : (M_eig.map (algebraMap (𝓞 K) K)).det = algebraMap (𝓞 K) K M_eig.det :=
      (RingHom.map_det (algebraMap (𝓞 K) K) M_eig).symm
    rw [hmap_det, h0, map_zero, mul_zero] at hdet
    exact Finset.prod_ne_zero_iff.2 (fun τ _ ↦ hc_eig_ne τ) hdet.symm
  have hdet_tan_ne : M_tan.det ≠ 0 := by
    dsimp only [M_tan]
    rw [Matrix.det_mul]
    exact mul_ne_zero hdet_A_unit.ne_zero hM_eig_det_ne
  refine ⟨M_tan, hdet_tan_ne, fun τ j ↦ ?_, fun p _ _ hdiscr ↦ ?_⟩
  · let v_τ : P.Φ s × Unit → ℂ := Pi.single (τ, ()) (s_upper τ)
    have hpath (c : ℂ) : (fun y : P.Φ s × Unit ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)) =
        c • v_τ := by
      ext ⟨i, ⟨⟩⟩
      by_cases hi : i = τ
      · subst hi; simp [v_τ, mul_comm]
      · simp [v_τ, hi]
    simp_rw [hpath]
    have h_fderiv (i : P.Φ s) :
        fderiv ℂ (fun w ↦ PointFn.ofSection (z_e i) (CommRingCat.of ℂ) (G.chart.expMap w).left) 0 v_τ =
          K.val ((Pi.single τ (c_eig τ) : P.Φ s → K) i) := by
      have hv_sm : v_τ = s_upper τ • Pi.single (τ, ()) (1 : ℂ) := by
        ext ⟨l, ⟨⟩⟩; by_cases hl : l = τ <;> simp [v_τ, hl]
      rw [hv_sm, map_smul, smul_eq_mul, hder_e i τ]
      by_cases hi : i = τ
      · subst hi
        simp only [↓reduceIte, Pi.single_eq_same, s_upper]
        field_simp [ht_e i]
      · simp [hi]
    have hder_eq := deriv_ofSection_eq_chartChange K.val.toRingHom G.chart.expMap
      (G.chart.holomorphic 0) hz_e hz_lie v_τ (Pi.single τ (c_eig τ)) h_fderiv j
    refine hder_eq.trans ?_
    rw [hch_eig τ j, ← hA_map, ← Matrix.map_mul]
    rfl
  · dsimp only [M_tan]
    rw [Matrix.det_mul, map_mul, map_mul, map_mul, norm_mul]
    have hA_norm : ‖ιₚ (K.val (algebraMap (𝓞 K) K A_int.det))‖ = 1 := by
      have h1 : ‖ιₚ (K.val (algebraMap (𝓞 K) K A_int.det))‖ ≤ 1 :=
        New.norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom) A_int.det
      have h2 : ‖ιₚ (K.val (algebraMap (𝓞 K) K A_int_inv.det))‖ ≤ 1 :=
        New.norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom) A_int_inv.det
      have hprod : ‖ιₚ (K.val (algebraMap (𝓞 K) K A_int.det))‖ *
          ‖ιₚ (K.val (algebraMap (𝓞 K) K A_int_inv.det))‖ = 1 := by
        rw [← norm_mul, ← map_mul, ← map_mul, ← map_mul, ← Matrix.det_mul, hA_mul_inv,
          Matrix.det_one, map_one, map_one, map_one, norm_one]
      nlinarith [norm_nonneg (ιₚ (K.val (algebraMap (𝓞 K) K A_int.det))),
        norm_nonneg (ιₚ (K.val (algebraMap (𝓞 K) K A_int_inv.det)))]
    rw [hA_norm, one_mul]
    exact norm_det_eigenToBasis_eq_one_of_not_dvd_discr G hK_split V_e z_e hz_e b_lat c_eig
      hc_eig_ne hc_eig_iff p hdiscr

/-- **Same-stage `ERH.JointStageChartData` + `ERH.JointStageTangentData` + unramified/split unit
Jacobian determinant from ANY global affine étale origin chart on `ERH.canonicalCMStageOver`:**
combines our unconditional same-stage eigenbasis `exists_canonicalCMStageOver_free_lieLattice_and_eigenbasis`
with `carbon-22`'s landed `MarkedPrincipalCMStage.exists_descended_U₀_and_X₀_of_firstOrderTangent`
(`MarkedStageFrameDescent.lean:1066`). -/
theorem exists_jointStageChartData_of_globalEtaleChart (P : Parameters k) (s : ℕ) :
    ∃ (K₀ : IntermediateField ℚ ℂ) (_ : NumberField K₀) (hK₀ : ERH.canonicalCMStageField P s ≤ K₀)
      (s_upper : P.Φ s → ℂ),
      (∀ τ : P.Φ s, s_upper τ ≠ 0) ∧
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (hK₀K : K₀ ≤ K),
        let G := ERH.canonicalCMStageOver P s K (hK₀.trans hK₀K)
        ∀ (i₀ : G.principal.chart) (V : G.principal.group.left.Opens)
          (_ : IsAffineOpen V) (_ : V ≤ G.principal.line.opens i₀)
          (z : P.Φ s → Γ(G.principal.group.left, V)) (_ : IsEtaleChart G.principal.group.hom V z)
          (_ : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left V),
          ∃ C : ERH.JointStageChartData P s,
            C.chartField = K ∧
            C.s_upper = s_upper ∧
            ERH.JointStageTangentData P s C ∧
            (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ τ' : P.Φ s),
              ‖ιₚ (C.chartField.val (coeff (Finsupp.single τ' 1) (C.X₀ τ)))‖ ≤ 1) ∧
            (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
              ¬ (p : ℤ) ∣ NumberField.discr (P.E s) →
              ‖ιₚ (C.chartField.val (Matrix.of fun τ τ' : P.Φ s ↦
                coeff (Finsupp.single τ' 1) (C.X₀ τ)).det)‖ = 1) := by
  obtain ⟨K₀, _, hK₀, s_upper, hK₀_split, hs_upper, hK₀_rF, hstage⟩ :=
    exists_canonicalCMStageOver_free_lieLattice_and_eigenbasis P s
  refine ⟨K₀, inferInstance, hK₀, s_upper, hs_upper, fun K _ hK₀K ↦ ?_⟩
  intro G i₀ V hV hV_le z hz h0_V
  obtain ⟨V_e, z_e, t_e, b_lat, c_eig, ht_e, hc_eig_ne, hs_eq, hz_e, hder_e, hc_eig_iff⟩ :=
    hstage K hK₀K
  have hs_fun : s_upper = fun τ ↦ K.val (c_eig τ) * t_e τ := funext hs_eq
  obtain ⟨M_tan, hM_det_ne, hM_deriv, hM_det_norm⟩ :=
    G.exists_integral_tangentMatrix_of_free_lieLattice (fun a τ ↦ hK₀K (hK₀_split a τ))
      V_e z_e t_e ht_e hz_e hder_e b_lat c_eig hc_eig_ne hc_eig_iff V z hz h0_V
  have h_tan (τ j : P.Φ s) :
      deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
        (G.chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 ∈ K := by
    rw [hs_fun, hM_deriv τ j]
    exact (algebraMap (𝓞 K) K (M_tan j τ)).2
  have h_rF_K (ρ : InfinitePlace k) : P.hostEmb ρ P.rF ∈ K := hK₀K (hK₀_rF ρ)
  obtain ⟨U₀, X₀, hU₀_one, hU₀_reads, hX₀, hX₀_reads, hX₀_lin_eq⟩ :=
    G.exists_descended_U₀_and_X₀_of_firstOrderTangent s_upper i₀ hV hV_le z hz (h0_V.comp _)
      h_tan h_rF_K
  have hX₀_coeff (τ τ' : P.Φ s) :
      coeff (Finsupp.single τ' 1) (X₀ τ) = algebraMap (𝓞 K) K (M_tan τ τ') := by
    apply K.val.injective
    change K.val (coeff (Finsupp.single τ' 1) (X₀ τ)) = K.val (algebraMap (𝓞 K) K (M_tan τ τ'))
    rw [hX₀_lin_eq τ τ', hs_fun, hM_deriv τ' τ]
  have hX_mat : (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)) =
      M_tan.map (algebraMap (𝓞 K) K) := by
    apply Matrix.ext; intro τ τ'; exact hX₀_coeff τ τ'
  have hX_det_eq : (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det =
      algebraMap (𝓞 K) K M_tan.det := by
    rw [hX_mat]
    exact (RingHom.map_det (algebraMap (𝓞 K) K) M_tan).symm
  have hX_lin : IsUnit (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det := by
    rw [hX_det_eq]
    exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 hM_det_ne)
  let C : ERH.JointStageChartData P s :=
    { chartField := K
      chartField_nf := inferInstance
      le_chartField := hK₀.trans hK₀K
      s_upper := s_upper
      hs_upper := hs_upper
      i₀ := i₀
      V := V
      hV := hV
      hV_le := hV_le
      z := z
      hz := hz
      h0_V := h0_V
      U₀ := U₀
      hU₀_one := hU₀_one
      hU₀_reads := hU₀_reads
      X₀ := X₀
      hX₀ := hX₀
      hX_lin := hX_lin
      hX₀_reads := hX₀_reads }
  have hall_int (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ τ' : P.Φ s) :
      ‖ιₚ (C.chartField.val (coeff (Finsupp.single τ' 1) (C.X₀ τ)))‖ ≤ 1 := by
    change ‖ιₚ (K.val (coeff (Finsupp.single τ' 1) (X₀ τ)))‖ ≤ 1
    rw [hX₀_coeff τ τ']
    exact New.norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom) (M_tan τ τ')
  refine ⟨C, rfl, rfl, ⟨fun p _ _ _ τ τ' ↦ hall_int p τ τ'⟩, hall_int, fun p _ _ hdiscr ↦ ?_⟩
  change ‖ιₚ (K.val (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det)‖ = 1
  rw [hX_det_eq]
  exact hM_det_norm p hdiscr

end StageTangentAndChartData

/-! ## §3. Same-Stage Global Affine Étale Origin Chart Construction (`M-CHART` Item (1)) -/

section GlobalOriginEtaleChart

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Localized basic-open shrinking inside any open containing `0` over `D(f)`:**
given an affine open `W` of `A / Spec R` containing the entire zero section `0 : Spec R ⟶ A`,
and any open `U` containing the zero section over `Localization.Away f`, there exist `n : ℕ` and
`h ∈ Γ(A, W)` with `0*(h) = f ^ n` and `A.left.basicOpen h ≤ U`. -/
theorem exists_basicOpen_le_of_isAffineOpen_landsIn_away
    {R : Type} [CommRing R] {A : Over (Spec (CommRingCat.of R))} [AddObj A]
    {W : A.left.Opens} (hW : IsAffineOpen W)
    (h0_W : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ A).left W)
    {U : A.left.Opens} (f : R)
    (h0_U : LandsIn (0 : Over.mk (specMap (algebraMap R (Localization.Away f))) ⟶ A).left U) :
    ∃ (n : ℕ) (h : Γ(A.left, W)),
      PointFn.ofSection h (CommRingCat.of R) (0 : Over.mk (𝟙 _) ⟶ A).left = f ^ n ∧
      A.left.basicOpen h ≤ U := by
  classical
  let zeroR : Spec (CommRingCat.of R) ⟶ A.left := (0 : Over.mk (𝟙 _) ⟶ A).left
  let π : Γ(A.left, W) →+* R := (PointFn.evalSection zeroR h0_W).hom
  have hπ_eq (b : Γ(A.left, W)) : π b = PointFn.ofSection b (CommRingCat.of R) zeroR :=
    (PointFn.ofSection_eq h0_W b).symm
  have hπ_surj : Function.Surjective π := by
    intro r
    refine ⟨A.left.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (New.baseSection A r), ?_⟩
    rw [hπ_eq, PointFn.ofSection_map (s := New.baseSection A r) (homOfLE le_top).op h0_W]
    have h0w : zeroR ≫ A.hom = Spec.map (𝟙 (CommRingCat.of R)) := by
      rw [Spec.map_id]; exact Over.w (0 : Over.mk (𝟙 _) ⟶ A)
    exact New.ofSection_baseSection r zeroR h0w
  let S : Set Γ(A.left, W) := {h : Γ(A.left, W) | A.left.basicOpen h ≤ W ⊓ U}
  let I : Ideal Γ(A.left, W) := Ideal.span S
  have hI_le : ∀ g ∈ I, A.left.basicOpen g ≤ W ⊓ U := by
    intro g hg
    refine Submodule.span_induction (p := fun b _ ↦ A.left.basicOpen b ≤ W ⊓ U) ?_ ?_ ?_ ?_ hg
    · intro h hh; exact hh
    · intro x hx
      have h0 : A.left.basicOpen (0 : Γ(A.left, W)) = ⊥ := Scheme.basicOpen_zero _ _
      rw [h0] at hx
      exact hx.elim
    · intro b₁ b₂ _ _ h₁ h₂ x hx
      by_cases hx₁ : x ∈ A.left.basicOpen b₁
      · exact h₁ hx₁
      · by_cases hx₂ : x ∈ A.left.basicOpen b₂
        · exact h₂ hx₂
        · exfalso
          have hxW : x ∈ W := A.left.basicOpen_le (b₁ + b₂) hx
          have hgerm := (A.left.mem_basicOpen (b₁ + b₂) x hxW).1 hx
          rw [map_add] at hgerm
          have hm₁ : A.left.presheaf.germ W x hxW b₁ ∈ IsLocalRing.maximalIdeal _ :=
            (IsLocalRing.mem_maximalIdeal _).2 (fun hu ↦
              hx₁ ((A.left.mem_basicOpen b₁ x hxW).2 hu))
          have hm₂ : A.left.presheaf.germ W x hxW b₂ ∈ IsLocalRing.maximalIdeal _ :=
            (IsLocalRing.mem_maximalIdeal _).2 (fun hu ↦
              hx₂ ((A.left.mem_basicOpen b₂ x hxW).2 hu))
          exact (IsLocalRing.mem_maximalIdeal _).1 (add_mem hm₁ hm₂) hgerm
    · intro r b _ hb x hx
      rw [smul_eq_mul, Scheme.basicOpen_mul] at hx
      exact hb hx.2
  have hf_rad : f ∈ (I.map π).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨hIP, hP_prime⟩
    by_contra hfP
    let q : PrimeSpectrum R := ⟨P, hP_prime⟩
    have hr := PrimeSpectrum.localization_away_comap_range (Localization.Away f) f
    obtain ⟨q', hq'⟩ := (eq_iff_iff.mp congr(q ∈ $hr)).mpr hfP
    have h0f_eq : specMap (algebraMap R (Localization.Away f)) ≫ zeroR =
        (0 : Over.mk (specMap (algebraMap R (Localization.Away f))) ⟶ A).left := by
      have h1 : (Over.homMk (specMap (algebraMap R (Localization.Away f)))
          (Category.comp_id _) :
          Over.mk (specMap (algebraMap R (Localization.Away f))) ⟶ Over.mk (𝟙 _)) ≫
          (0 : Over.mk (𝟙 _) ⟶ A) = 0 := AddMonObj.comp_zero _
      exact congrArg CommaMorphism.left h1
    have hq_W : zeroR q ∈ W := h0_W trivial
    have hq_U : zeroR q ∈ U := by
      have h1 : (specMap (algebraMap R (Localization.Away f)) ≫ zeroR) q' ∈ U :=
        h0f_eq.symm ▸ h0_U trivial
      change zeroR (specMap (algebraMap R (Localization.Away f)) q') ∈ U at h1
      have h2 : specMap (algebraMap R (Localization.Away f)) q' = q := hq'
      rwa [h2] at h1
    obtain ⟨h, hh_le, hh_mem⟩ :=
      IsAffineOpen.exists_basicOpen_le hW (V := W ⊓ U) ⟨zeroR q, hq_W, hq_U⟩ hq_W
    have hh_S : h ∈ S := hh_le
    have hh_P : π h ∈ P := hIP (Ideal.mem_map_of_mem π (Ideal.subset_span hh_S))
    have h_not_P : π h ∉ P := by
      have hres : LandsIn (Spec.map (CommRingCat.ofHom (algebraMap R P.ResidueField)) ≫ zeroR)
          (A.left.basicOpen h) := by
        intro z _
        have hz : (Spec.map (CommRingCat.ofHom (algebraMap R P.ResidueField))) z = q := by
          apply PrimeSpectrum.ext
          have hker : RingHom.ker (algebraMap R P.ResidueField) = P :=
            Ideal.ker_algebraMap_residueField P
          have hz0 : z.asIdeal = ⊥ := eq_bot_iff.2 fun a ha ↦ by_contra fun ha0 ↦
            z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha (isUnit_iff_ne_zero.2 ha0))
          change Ideal.comap (algebraMap R P.ResidueField) z.asIdeal = P
          rw [hz0, ← RingHom.ker_eq_comap_bot, hker]
        change zeroR (Spec.map (CommRingCat.ofHom (algebraMap R P.ResidueField)) z) ∈ A.left.basicOpen h
        rw [hz]
        exact hh_mem
      have hunit := (PointFn.landsIn_basicOpen (h0_W.comp _) h).1 hres
      rw [PointFn.isRegularOn_ofSection h (CommRingCat.ofHom (algebraMap R P.ResidueField)) zeroR h0_W,
        ← hπ_eq] at hunit
      intro hmem
      have hzero : algebraMap R P.ResidueField (π h) = 0 :=
        RingHom.mem_ker.1 (by rwa [Ideal.ker_algebraMap_residueField])
      change IsUnit (algebraMap R P.ResidueField (π h)) at hunit
      rw [hzero] at hunit
      exact not_isUnit_zero hunit
    exact h_not_P hh_P
  obtain ⟨n, hn⟩ := hf_rad
  have hmap_eq : (I.map π : Set R) = π '' (I : Set Γ(A.left, W)) :=
    Ideal.map_eq_image_of_surjective π hπ_surj
  have hn_img : f ^ n ∈ π '' (I : Set Γ(A.left, W)) := hmap_eq ▸ hn
  obtain ⟨h, hhI, hπh⟩ := hn_img
  exact ⟨n, h, (hπ_eq h).symm.trans hπh, (hI_le h hhI).trans inf_le_right⟩

/-- **Global basic-open shrinking inside any open containing `0` over `Spec R`:**
given an affine open `W` of `A / Spec R` containing the entire zero section `0 : Spec R ⟶ A`,
and any open `U` containing the entire zero section, there exists `g ∈ Γ(A, W)` with `0*(g) = 1`,
`IsAffineOpen (A.left.basicOpen g)`, `A.left.basicOpen g ≤ U`, and `LandsIn 0.left (A.left.basicOpen g)`. -/
theorem exists_basicOpen_le_of_isAffineOpen_landsIn_zero
    {R : Type} [CommRing R] {A : Over (Spec (CommRingCat.of R))} [AddObj A]
    {W : A.left.Opens} (hW : IsAffineOpen W)
    (h0_W : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ A).left W)
    {U : A.left.Opens}
    (h0_U : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ A).left U) :
    ∃ g : Γ(A.left, W),
      PointFn.ofSection g (CommRingCat.of R) (0 : Over.mk (𝟙 _) ⟶ A).left = 1 ∧
      IsAffineOpen (A.left.basicOpen g) ∧
      A.left.basicOpen g ≤ U ∧
      LandsIn (0 : Over.mk (𝟙 _) ⟶ A).left (A.left.basicOpen g) := by
  have h0_one : LandsIn (0 : Over.mk (specMap (algebraMap R (Localization.Away (1 : R)))) ⟶ A).left U := by
    have h1 : specMap (algebraMap R (Localization.Away (1 : R))) ≫
        (0 : Over.mk (𝟙 _) ⟶ A).left =
        (0 : Over.mk (specMap (algebraMap R (Localization.Away (1 : R)))) ⟶ A).left := by
      have h : (Over.homMk (specMap (algebraMap R (Localization.Away (1 : R)))) (Category.comp_id _) :
          Over.mk (specMap (algebraMap R (Localization.Away (1 : R)))) ⟶ Over.mk (𝟙 _)) ≫
          (0 : Over.mk (𝟙 _) ⟶ A) = 0 := AddMonObj.comp_zero _
      exact congrArg CommaMorphism.left h
    rw [← h1]
    exact h0_U.comp _
  obtain ⟨n, g, hg1, hg_le⟩ :=
    exists_basicOpen_le_of_isAffineOpen_landsIn_away hW h0_W (1 : R) h0_one
  rw [one_pow] at hg1
  refine ⟨g, hg1, hW.basicOpen g, hg_le, (PointFn.landsIn_basicOpen h0_W g).2 (by rw [hg1]; exact isUnit_one)⟩

/-- Helper: lifting a finite unit-ideal generating family along a square-zero extension preserves
generating the unit ideal. -/
private lemma ideal_span_lift_eq_top_of_isSqZeroExt {C D : CommRingCat} {ψ : C ⟶ D}
    [hψ : IsSqZeroExt ψ] {m : ℕ} {r : Fin m → D} {r_lift : Fin m → C}
    (hspan : Ideal.span (Set.range r) = ⊤) (hlift : ∀ k, ψ (r_lift k) = r k) :
    Ideal.span (Set.range r_lift) = ⊤ := by
  by_contra hne
  obtain ⟨M, hM_max, hle⟩ := Ideal.exists_le_maximal _ hne
  have hker_le : RingHom.ker ψ.hom ≤ M := by
    intro a ha
    have ha2 : a ^ 2 = 0 := by rw [sq]; exact hψ.mul_eq_zero ha ha
    exact hM_max.isPrime.mem_of_pow_mem 2 (ha2.symm ▸ M.zero_mem)
  have hmap_ne : M.map ψ.hom ≠ ⊤ := by
    intro htop
    have h1 : (1 : D) ∈ (M.map ψ.hom : Set D) := htop.symm ▸ trivial
    rw [Ideal.map_eq_image_of_surjective ψ.hom hψ.coe_surjective] at h1
    obtain ⟨c, hcM, hc1⟩ := h1
    have hsub : c - 1 ∈ RingHom.ker ψ.hom := by
      change ψ.hom (c - 1) = 0; rw [map_sub, hc1, map_one, sub_self]
    have h1M : (1 : C) ∈ M := by
      have := sub_mem hcM (hker_le hsub)
      simpa using this
    exact hM_max.ne_top (Ideal.eq_top_of_isUnit_mem M h1M isUnit_one)
  have htop_le : Ideal.span (Set.range r) ≤ M.map ψ.hom := by
    rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    rw [← hlift k]
    exact Ideal.mem_map_of_mem ψ.hom (hle (Ideal.subset_span ⟨k, rfl⟩))
  rw [hspan] at htop_le
  exact hmap_ne (top_le_iff.1 htop_le)

/-- Helper: localization map `Localization.Away a →+* Localization.Away (ψ a)` induced by `ψ : C ⟶ D`. -/
private def awayMapOfHom {C D : CommRingCat} (ψ : C ⟶ D) (a : C) :
    Localization.Away a →+* Localization.Away (ψ a) :=
  IsLocalization.Away.lift (S := Localization.Away a) a
    (by
      change IsUnit (((algebraMap D (Localization.Away (ψ a))).comp ψ.hom) a)
      exact IsLocalization.Away.algebraMap_isUnit (ψ a))

private lemma awayMapOfHom_comp {C D : CommRingCat} (ψ : C ⟶ D) (a : C) :
    (awayMapOfHom ψ a).comp (algebraMap C (Localization.Away a)) =
      (algebraMap D (Localization.Away (ψ a))).comp ψ.hom :=
  IsLocalization.Away.lift_comp a _

private lemma isSqZeroExt_awayMapOfHom {C D : CommRingCat} (ψ : C ⟶ D) [hψ : IsSqZeroExt ψ] (a : C) :
    IsSqZeroExt (CommRingCat.ofHom (awayMapOfHom ψ a)) where
  coe_surjective := by
    intro y
    obtain ⟨n, d, hd⟩ := IsLocalization.Away.surj (ψ a) y
    obtain ⟨c, rfl⟩ := hψ.coe_surjective d
    let u : (Localization.Away a)ˣ := (IsLocalization.Away.algebraMap_isUnit a).unit
    refine ⟨(u⁻¹ : (Localization.Away a)ˣ) ^ n * algebraMap C (Localization.Away a) c, ?_⟩
    have hmul : algebraMap D (Localization.Away (ψ a)) (ψ a) ^ n *
        awayMapOfHom ψ a ((u⁻¹ : (Localization.Away a)ˣ) ^ n * algebraMap C (Localization.Away a) c) =
        algebraMap D (Localization.Away (ψ a)) (ψ c) := by
      have ha_eq : algebraMap D (Localization.Away (ψ a)) (ψ a) =
          awayMapOfHom ψ a (u : Localization.Away a) := by
        have h := RingHom.congr_fun (awayMapOfHom_comp ψ a) a
        exact h.symm
      rw [ha_eq, ← map_pow, ← map_mul, ← mul_assoc, ← mul_pow]
      change awayMapOfHom ψ a ((u * u⁻¹ : (Localization.Away a)ˣ).1 ^ n *
        algebraMap C (Localization.Away a) c) = _
      rw [mul_inv_cancel, Units.val_one, one_pow, one_mul]
      exact RingHom.congr_fun (awayMapOfHom_comp ψ a) c
    have hu : IsUnit (algebraMap D (Localization.Away (ψ a)) (ψ a) ^ n) :=
      (IsLocalization.Away.algebraMap_isUnit (ψ a)).pow n
    exact hu.mul_left_cancel (hmul.trans (by rw [mul_comm]; exact hd.symm))
  mul_eq_zero := by
    intro x y hx hy
    change awayMapOfHom ψ a x = 0 at hx
    change awayMapOfHom ψ a y = 0 at hy
    obtain ⟨n, c₁, hc₁⟩ := IsLocalization.Away.surj a x
    obtain ⟨m, c₂, hc₂⟩ := IsLocalization.Away.surj a y
    have hψc₁ : algebraMap D (Localization.Away (ψ a)) (ψ c₁) = 0 := by
      have h := congrArg (awayMapOfHom ψ a) hc₁
      rw [map_mul, hx, zero_mul] at h
      have hc := RingHom.congr_fun (awayMapOfHom_comp ψ a) c₁
      exact hc.symm.trans h.symm
    have hψc₂ : algebraMap D (Localization.Away (ψ a)) (ψ c₂) = 0 := by
      have h := congrArg (awayMapOfHom ψ a) hc₂
      rw [map_mul, hy, zero_mul] at h
      have hc := RingHom.congr_fun (awayMapOfHom_comp ψ a) c₂
      exact hc.symm.trans h.symm
    obtain ⟨⟨_, p, rfl⟩, hp⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (ψ a)) _ _).1 hψc₁
    obtain ⟨⟨_, q, rfl⟩, hq⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (ψ a)) _ _).1 hψc₂
    have h1 : ψ (a ^ p * c₁) = 0 := by rw [map_mul, map_pow]; exact hp
    have h2 : ψ (a ^ q * c₂) = 0 := by rw [map_mul, map_pow]; exact hq
    have hprod0 : (a ^ p * c₁) * (a ^ q * c₂) = 0 := hψ.mul_eq_zero h1 h2
    have hunit : IsUnit (algebraMap C (Localization.Away a) a ^ (p + q + n + m)) :=
      (IsLocalization.Away.algebraMap_isUnit a).pow _
    apply hunit.mul_left_cancel
    rw [mul_zero]
    have hxy : algebraMap C (Localization.Away a) a ^ (p + q + n + m) * (x * y) =
        algebraMap C (Localization.Away a) ((a ^ p * c₁) * (a ^ q * c₂)) := by
      rw [map_mul, map_mul, map_mul, map_pow, map_pow, ← hc₁, ← hc₂]
      ring
    rw [hxy, hprod0, map_zero]

/-- **Open-cover locality of `IsEtaleChart`:** if `{U j}` is an open cover of an open `V` and
`z : ι → Γ(X, V)` restricts to an `IsEtaleChart` on every `U j`, then `z` is an `IsEtaleChart` on `V`. -/
theorem isEtaleChart_of_openCover {S X : Scheme.{0}} {f : X ⟶ S} {ι : Type}
    {V : X.Opens} (z : ι → Γ(X, V))
    {J : Type} (U : J → X.Opens) (hUV : ∀ j, U j ≤ V)
    (hcov : V ≤ ⨆ j, U j)
    (hz : ∀ j, IsEtaleChart f (U j) (fun i ↦ X.presheaf.map (homOfLE (hUV j)).op (z i))) :
    IsEtaleChart f V z := by
  classical
  intro C D ψ hψ t x l hx hxt hl
  -- Cover `Spec D` by finitely many basic opens `D(r k)` on which `x` lands in `U (j k)`.
  have hpt : ∀ q : PrimeSpectrum D, ∃ (r : D) (j : J), r ∉ q.asIdeal ∧
      LandsIn (specMap (algebraMap D (Localization.Away r)) ≫ x) (U j) := by
    intro q
    have hxq : x q ∈ ⨆ j, U j := hcov (hx trivial)
    rw [TopologicalSpace.Opens.mem_iSup] at hxq
    obtain ⟨j, hxj⟩ := hxq
    have hq_pre : q ∈ x ⁻¹ᵁ U j := hxj
    obtain ⟨_, ⟨r, rfl⟩, hrq, hrU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hq_pre (x ⁻¹ᵁ U j).isOpen
    refine ⟨r, j, hrq, fun p _ ↦ ?_⟩
    refine hrU ?_
    change r ∉ (specMap (algebraMap D (Localization.Away r)) p).asIdeal
    intro hrp
    exact p.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ hrp (IsLocalization.Away.algebraMap_isUnit r))
  choose r_pt j_pt hr_notMem hland_pt using hpt
  have hspan_all : Ideal.span (Set.range r_pt) = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    exact hr_notMem ⟨M, hM.isPrime⟩ (hle (Ideal.subset_span ⟨_, rfl⟩))
  obtain ⟨T, hT_sub, h1_mem⟩ :=
    Submodule.mem_span_finite_of_mem_span ((Ideal.eq_top_iff_one _).1 hspan_all)
  choose q_of hq_of using fun y : T ↦ hT_sub y.2
  let eqvT : Fin T.card ≃ T := (Finset.equivFin T).symm
  let r : Fin T.card → D := fun k ↦ r_pt (q_of (eqvT k))
  let j_k : Fin T.card → J := fun k ↦ j_pt (q_of (eqvT k))
  have hr_span : Ideal.span (Set.range r) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    refine Ideal.span_mono ?_ h1_mem
    intro y hy
    refine ⟨eqvT.symm ⟨y, hy⟩, ?_⟩
    simp only [r, Equiv.apply_symm_apply]
    exact hq_of ⟨y, hy⟩
  have hx_land (k : Fin T.card) :
      LandsIn (specMap (algebraMap D (Localization.Away (r k))) ≫ x) (U (j_k k)) :=
    hland_pt (q_of (eqvT k))
  -- Lift `r k ∈ D` to `r_lift k ∈ C` along `ψ`.
  choose r_lift hr_lift using fun k : Fin T.card ↦ hψ.coe_surjective (r k)
  have hrl_span : Ideal.span (Set.range r_lift) = ⊤ :=
    ideal_span_lift_eq_top_of_isSqZeroExt hr_span hr_lift
  -- Build local unique lifts `y_k` over `Localization.Away (r_lift k)`.
  let C_loc (k : Fin T.card) := Localization.Away (r_lift k)
  let D_loc (k : Fin T.card) := Localization.Away (ψ (r_lift k))
  let ψ_loc (k : Fin T.card) : CommRingCat.of (C_loc k) ⟶ CommRingCat.of (D_loc k) :=
    CommRingCat.ofHom (awayMapOfHom ψ (r_lift k))
  have hψ_loc (k : Fin T.card) : IsSqZeroExt (ψ_loc k) := isSqZeroExt_awayMapOfHom ψ (r_lift k)
  have hx_land' (k : Fin T.card) :
      LandsIn (specMap (algebraMap D (D_loc k)) ≫ x) (U (j_k k)) := by
    have heq : ψ (r_lift k) = r k := hr_lift k
    dsimp only [D_loc]; rw [heq]; exact hx_land k
  have hsq_loc (k : Fin T.card) :
      Spec.map (ψ_loc k) ≫ specMap (algebraMap C (C_loc k)) =
        specMap (algebraMap D (D_loc k)) ≫ Spec.map ψ := by
    rw [specMap, specMap, ← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext
    exact awayMapOfHom_comp ψ (r_lift k)
  have hlocal (k : Fin T.card) :
      ∃! y : Over.mk (specMap (algebraMap C (C_loc k)) ≫ t) ⟶ Over.mk f,
        Spec.map (ψ_loc k) ≫ y.left = specMap (algebraMap D (D_loc k)) ≫ x ∧
        (fun s ↦ PointFn.ofSection s (CommRingCat.of (C_loc k)) y.left) ∘
            (fun i ↦ X.presheaf.map (homOfLE (hUV (j_k k))).op (z i)) =
          fun i ↦ algebraMap C (C_loc k) (l i) := by
    let : IsSqZeroExt (ψ_loc k) := hψ_loc k
    refine hz (j_k k) (ψ := ψ_loc k) (specMap (algebraMap D (D_loc k)) ≫ x)
      (fun i ↦ algebraMap C (C_loc k) (l i)) (hx_land' k) ?_ ?_
    · rw [Category.assoc, hxt, ← Category.assoc, ← hsq_loc k, Category.assoc]
    · funext i
      simp only [Function.comp_apply]
      have h1 : (ψ_loc k) (algebraMap C (C_loc k) (l i)) = algebraMap D (D_loc k) (ψ (l i)) :=
        RingHom.congr_fun (awayMapOfHom_comp ψ (r_lift k)) (l i)
      have hli : ψ (l i) = PointFn.ofSection (z i) D x := congrFun hl i
      rw [h1, hli, PointFn.ofSection_map (s := z i) (homOfLE (hUV (j_k k))).op (hx_land' k)]
      exact (PointFn.isRegularOn_ofSection (z i) (CommRingCat.ofHom (algebraMap D (D_loc k))) x hx).symm
  choose y_k hy_k_spec hy_k_uniq using hlocal
  -- Helper: given any `E_C → E_D` square-zero lifting `k`, uniqueness on `U (j_k k)` forces agreement.
  have hcompat (k₁ k₂ : Fin T.card) (E : CommRingCat)
      (a : CommRingCat.of (C_loc k₁) ⟶ E) (b : CommRingCat.of (C_loc k₂) ⟶ E)
      (hab : CommRingCat.ofHom (algebraMap C (C_loc k₁)) ≫ a =
        CommRingCat.ofHom (algebraMap C (C_loc k₂)) ≫ b) :
      Spec.map a ≫ (y_k k₁).left = Spec.map b ≫ (y_k k₂).left := by
    let C₁₂ := Localization.Away (r_lift k₁ * r_lift k₂)
    let D₁₂ := Localization.Away (ψ (r_lift k₁ * r_lift k₂))
    let ψ₁₂ : CommRingCat.of C₁₂ ⟶ CommRingCat.of D₁₂ :=
      CommRingCat.ofHom (awayMapOfHom ψ (r_lift k₁ * r_lift k₂))
    let : IsSqZeroExt ψ₁₂ := isSqZeroExt_awayMapOfHom ψ (r_lift k₁ * r_lift k₂)
    have hu₁₂ : IsUnit (algebraMap C C₁₂ (r_lift k₁ * r_lift k₂)) :=
      IsLocalization.Away.algebraMap_isUnit _
    have hu₁ : IsUnit (algebraMap C C₁₂ (r_lift k₁)) := by
      rw [map_mul] at hu₁₂; exact isUnit_of_mul_isUnit_left hu₁₂
    have hu₂ : IsUnit (algebraMap C C₁₂ (r_lift k₂)) := by
      rw [map_mul] at hu₁₂; exact isUnit_of_mul_isUnit_right hu₁₂
    let α₁ : C_loc k₁ →+* C₁₂ := IsLocalization.Away.lift (r_lift k₁) hu₁
    let α₂ : C_loc k₂ →+* C₁₂ := IsLocalization.Away.lift (r_lift k₂) hu₂
    have hα₁ : α₁.comp (algebraMap C (C_loc k₁)) = algebraMap C C₁₂ :=
      IsLocalization.Away.lift_comp _ hu₁
    have hα₂ : α₂.comp (algebraMap C (C_loc k₂)) = algebraMap C C₁₂ :=
      IsLocalization.Away.lift_comp _ hu₂
    have hψ_mul : ψ (r_lift k₁ * r_lift k₂) = ψ (r_lift k₁) * ψ (r_lift k₂) := map_mul ψ.hom _ _
    have hd₁₂_mul : IsUnit (algebraMap D D₁₂ (ψ (r_lift k₁)) * algebraMap D D₁₂ (ψ (r_lift k₂))) := by
      rw [← map_mul, ← hψ_mul]
      exact IsLocalization.Away.algebraMap_isUnit (S := D₁₂) (ψ (r_lift k₁ * r_lift k₂))
    have hd₁ : IsUnit (algebraMap D D₁₂ (ψ (r_lift k₁))) := isUnit_of_mul_isUnit_left hd₁₂_mul
    have hd₂ : IsUnit (algebraMap D D₁₂ (ψ (r_lift k₂))) := isUnit_of_mul_isUnit_right hd₁₂_mul
    let β₁ : D_loc k₁ →+* D₁₂ := IsLocalization.Away.lift (ψ (r_lift k₁)) hd₁
    let β₂ : D_loc k₂ →+* D₁₂ := IsLocalization.Away.lift (ψ (r_lift k₂)) hd₂
    have hβ₁ : β₁.comp (algebraMap D (D_loc k₁)) = algebraMap D D₁₂ :=
      IsLocalization.Away.lift_comp _ hd₁
    have hβ₂ : β₂.comp (algebraMap D (D_loc k₂)) = algebraMap D D₁₂ :=
      IsLocalization.Away.lift_comp _ hd₂
    have hcomm₁ : (awayMapOfHom ψ (r_lift k₁ * r_lift k₂)).comp α₁ = β₁.comp (awayMapOfHom ψ (r_lift k₁)) :=
      IsLocalization.ringHom_ext (Submonoid.powers (r_lift k₁)) (by
        rw [RingHom.comp_assoc, hα₁, awayMapOfHom_comp, RingHom.comp_assoc, awayMapOfHom_comp,
          ← RingHom.comp_assoc, hβ₁])
    have hcomm₂ : (awayMapOfHom ψ (r_lift k₁ * r_lift k₂)).comp α₂ = β₂.comp (awayMapOfHom ψ (r_lift k₂)) :=
      IsLocalization.ringHom_ext (Submonoid.powers (r_lift k₂)) (by
        rw [RingHom.comp_assoc, hα₂, awayMapOfHom_comp, RingHom.comp_assoc, awayMapOfHom_comp,
          ← RingHom.comp_assoc, hβ₂])
    have hx₁₂_land : LandsIn (specMap (algebraMap D D₁₂) ≫ x) (U (j_k k₁)) := by
      have h1 : specMap β₁ ≫ specMap (algebraMap D (D_loc k₁)) ≫ x = specMap (algebraMap D D₁₂) ≫ x := by
        rw [← Category.assoc, specMap, specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hβ₁]
      rw [← h1]
      exact (hx_land' k₁).comp _
    have hy_agree : specMap α₁ ≫ (y_k k₁).left = specMap α₂ ≫ (y_k k₂).left := by
      have hsq₁₂ : Spec.map ψ₁₂ ≫ specMap (algebraMap C C₁₂) =
          specMap (algebraMap D D₁₂) ≫ Spec.map ψ := by
        rw [specMap, specMap, ← Spec.map_comp, ← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext
        exact awayMapOfHom_comp ψ (r_lift k₁ * r_lift k₂)
      have hbase₁ : (specMap α₁ ≫ (y_k k₁).left) ≫ f = specMap (algebraMap C C₁₂) ≫ t := by
        rw [Category.assoc, show (y_k k₁).left ≫ f = specMap (algebraMap C (C_loc k₁)) ≫ t from Over.w (y_k k₁),
          ← Category.assoc, specMap, specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hα₁]
      have hbase₂ : (specMap α₂ ≫ (y_k k₂).left) ≫ f = specMap (algebraMap C C₁₂) ≫ t := by
        rw [Category.assoc, show (y_k k₂).left ≫ f = specMap (algebraMap C (C_loc k₂)) ≫ t from Over.w (y_k k₂),
          ← Category.assoc, specMap, specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hα₂]
      let m₁ : Over.mk (specMap (algebraMap C C₁₂) ≫ t) ⟶ Over.mk f := Over.homMk _ hbase₁
      let m₂ : Over.mk (specMap (algebraMap C C₁₂) ≫ t) ⟶ Over.mk f := Over.homMk _ hbase₂
      have hm_eq : m₁ = m₂ := by
        refine (hz (j_k k₁) (ψ := ψ₁₂) (specMap (algebraMap D D₁₂) ≫ x)
          (fun i ↦ algebraMap C C₁₂ (l i))
          hx₁₂_land (by rw [Category.assoc, hxt, ← Category.assoc, ← hsq₁₂, Category.assoc])
          (funext fun i ↦ by
            simp only [Function.comp_apply]
            have h1 : ψ₁₂ (algebraMap C C₁₂ (l i)) = algebraMap D D₁₂ (ψ (l i)) :=
              RingHom.congr_fun (awayMapOfHom_comp ψ (r_lift k₁ * r_lift k₂)) (l i)
            have hli : ψ (l i) = PointFn.ofSection (z i) D x := congrFun hl i
            rw [h1, hli, PointFn.ofSection_map (s := z i) (homOfLE (hUV (j_k k₁))).op hx₁₂_land]
            exact (PointFn.isRegularOn_ofSection (z i) (CommRingCat.ofHom (algebraMap D D₁₂)) x hx).symm)).unique
          ⟨?_, ?_⟩ ⟨?_, ?_⟩
        · change Spec.map ψ₁₂ ≫ specMap α₁ ≫ (y_k k₁).left = _
          rw [← Category.assoc, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomm₁,
            CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, (hy_k_spec k₁).1,
            ← Category.assoc, specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hβ₁]
        · funext i
          simp only [Function.comp_apply]
          have hy₁U : LandsIn (y_k k₁).left (U (j_k k₁)) :=
            (hψ_loc k₁).landsIn_of_comp ((hy_k_spec k₁).1.symm ▸ hx_land' k₁)
          change PointFn.ofSection _ (CommRingCat.of C₁₂) (specMap α₁ ≫ (y_k k₁).left) = _
          have hsp : PointFn.ofSection (X.presheaf.map (homOfLE (hUV (j_k k₁))).op (z i))
              (CommRingCat.of (C_loc k₁)) (y_k k₁).left = algebraMap C (C_loc k₁) (l i) :=
            congrFun (hy_k_spec k₁).2 i
          rw [PointFn.isRegularOn_ofSection _ (CommRingCat.ofHom α₁) (y_k k₁).left hy₁U, hsp]
          exact RingHom.congr_fun hα₁ (l i)
        · change Spec.map ψ₁₂ ≫ specMap α₂ ≫ (y_k k₂).left = _
          rw [← Category.assoc, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomm₂,
            CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, (hy_k_spec k₂).1,
            ← Category.assoc, specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hβ₂]
        · funext i
          simp only [Function.comp_apply]
          have hm₂U : LandsIn m₂.left (U (j_k k₁)) :=
            (isSqZeroExt_awayMapOfHom ψ (r_lift k₁ * r_lift k₂)).landsIn_of_comp (by
              have hred : Spec.map ψ₁₂ ≫ m₂.left = specMap (algebraMap D D₁₂) ≫ x := by
                change Spec.map ψ₁₂ ≫ specMap α₂ ≫ (y_k k₂).left = _
                rw [← Category.assoc, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomm₂,
                  CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, (hy_k_spec k₂).1,
                  ← Category.assoc, specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hβ₂]
              rwa [hred])
          have hy₂U : LandsIn (y_k k₂).left (U (j_k k₂)) :=
            (hψ_loc k₂).landsIn_of_comp ((hy_k_spec k₂).1.symm ▸ hx_land' k₂)
          rw [PointFn.ofSection_map (s := z i) (homOfLE (hUV (j_k k₁))).op hm₂U]
          change PointFn.ofSection (z i) _ (specMap α₂ ≫ (y_k k₂).left) = _
          have hsp : PointFn.ofSection (X.presheaf.map (homOfLE (hUV (j_k k₂))).op (z i))
              (CommRingCat.of (C_loc k₂)) (y_k k₂).left = algebraMap C (C_loc k₂) (l i) :=
            congrFun (hy_k_spec k₂).2 i
          rw [PointFn.isRegularOn_ofSection (z i) (CommRingCat.ofHom α₂) (y_k k₂).left (hy₂U.mono (hUV (j_k k₂))),
            ← PointFn.ofSection_map (s := z i) (homOfLE (hUV (j_k k₂))).op hy₂U, hsp]
          exact RingHom.congr_fun hα₂ (l i)
      exact congrArg CommaMorphism.left hm_eq
    -- Now factor `a` and `b` through `C₁₂`.
    let c_hom : C →+* E := a.hom.comp (algebraMap C (C_loc k₁))
    have hc_eq : c_hom = b.hom.comp (algebraMap C (C_loc k₂)) := congrArg CommRingCat.Hom.hom hab
    have hcu₁ : IsUnit (c_hom (r_lift k₁)) :=
      (IsLocalization.Away.algebraMap_isUnit (r_lift k₁)).map a.hom
    have hcu₂ : IsUnit (c_hom (r_lift k₂)) := by
      rw [hc_eq]; exact (IsLocalization.Away.algebraMap_isUnit (r_lift k₂)).map b.hom
    have hcu : IsUnit (c_hom (r_lift k₁ * r_lift k₂)) := by rw [map_mul]; exact hcu₁.mul hcu₂
    let lam : C₁₂ →+* E := IsLocalization.Away.lift (r_lift k₁ * r_lift k₂) hcu
    have hlam : lam.comp (algebraMap C C₁₂) = c_hom := IsLocalization.Away.lift_comp _ hcu
    have hlam_a : lam.comp α₁ = a.hom :=
      IsLocalization.ringHom_ext (Submonoid.powers (r_lift k₁))
        (by rw [RingHom.comp_assoc, hα₁, hlam])
    have hlam_b : lam.comp α₂ = b.hom :=
      IsLocalization.ringHom_ext (Submonoid.powers (r_lift k₂))
        (by rw [RingHom.comp_assoc, hα₂, hlam, hc_eq])
    have ha_eq : a = CommRingCat.ofHom α₁ ≫ CommRingCat.ofHom lam := by
      rw [← CommRingCat.ofHom_comp, hlam_a]; rfl
    have hb_eq : b = CommRingCat.ofHom α₂ ≫ CommRingCat.ofHom lam := by
      rw [← CommRingCat.ofHom_comp, hlam_b]; rfl
    rw [ha_eq, hb_eq, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc]
    exact congrArg (Spec.map (CommRingCat.ofHom lam) ≫ ·) hy_agree
  -- Glue the local lifts `y_k` to a global lift `Y₀ : Spec C ⟶ X`.
  obtain ⟨Y₀, hY₀_eq, hY₀_uniq⟩ := New.exists_unique_point_of_span_eq_top r_lift C_loc X hrl_span
    (fun k ↦ (y_k k).left) hcompat
  have hY₀_base : Y₀ ≫ f = t := by
    refine New.Arakelov.point_ext_of_span_eq_top r_lift hrl_span C_loc fun k ↦ ?_
    rw [← Category.assoc, hY₀_eq k]
    exact Over.w (y_k k)
  let Y : Over.mk t ⟶ Over.mk f := Over.homMk Y₀ hY₀_base
  have hY_red : Spec.map ψ ≫ Y.left = x := by
    have hψr_span : Ideal.span (Set.range fun k ↦ ψ (r_lift k)) = ⊤ := by
      have hfun : (fun k ↦ ψ (r_lift k)) = r := funext hr_lift
      rw [hfun]; exact hr_span
    refine New.Arakelov.point_ext_of_span_eq_top (fun k ↦ ψ (r_lift k)) hψr_span D_loc fun k ↦ ?_
    change specMap (algebraMap D (D_loc k)) ≫ Spec.map ψ ≫ Y₀ =
      specMap (algebraMap D (D_loc k)) ≫ x
    rw [← Category.assoc, ← hsq_loc k, Category.assoc, hY₀_eq k, (hy_k_spec k).1]
  have hY_V : LandsIn Y.left V := hψ.landsIn_of_comp (hY_red.symm ▸ hx)
  have hY_coords : (fun s ↦ PointFn.ofSection s C Y.left) ∘ z = l := by
    funext i
    have hinj (u v : C) (h : ∀ k, algebraMap C (C_loc k) u = algebraMap C (C_loc k) v) : u = v := by
      have hzero (k : Fin T.card) : algebraMap C (C_loc k) (u - v) = 0 := by rw [map_sub, h k, sub_self]
      have hkill (k : Fin T.card) : ∃ n : ℕ, r_lift k ^ n * (u - v) = 0 := by
        obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (r_lift k)) _ _).1 (hzero k)
        exact ⟨n, hn⟩
      choose nk hnk using hkill
      let N : ℕ := Finset.univ.sup nk
      obtain ⟨c, hc⟩ := exists_partition_of_unity (ideal_span_pow_eq_top hrl_span N)
      have h0 : (1 : C) * (u - v) = 0 := by
        rw [← hc, Finset.sum_mul]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hle : nk k ≤ N := Finset.le_sup (Finset.mem_univ k)
        calc c k * r_lift k ^ N * (u - v)
            = c k * r_lift k ^ (N - nk k) * (r_lift k ^ nk k * (u - v)) := by
              rw [mul_assoc, mul_assoc, ← mul_assoc (r_lift k ^ _), ← pow_add, Nat.sub_add_cancel hle]
          _ = 0 := by rw [hnk k, mul_zero]
      exact sub_eq_zero.1 (by rwa [one_mul] at h0)
    refine hinj _ _ fun k ↦ ?_
    have hyU : LandsIn (y_k k).left (U (j_k k)) :=
      (hψ_loc k).landsIn_of_comp ((hy_k_spec k).1.symm ▸ hx_land' k)
    have hreg := PointFn.isRegularOn_ofSection (z i) (CommRingCat.ofHom (algebraMap C (C_loc k))) Y₀ hY_V
    have hreg' : algebraMap C (C_loc k) (PointFn.ofSection (z i) C Y₀) =
        PointFn.ofSection (z i) (CommRingCat.of (C_loc k)) ((y_k k).left) := by
      rw [← hY₀_eq k]; exact hreg.symm
    change algebraMap C (C_loc k) (PointFn.ofSection (z i) C Y₀) = algebraMap C (C_loc k) (l i)
    rw [hreg', ← PointFn.ofSection_map (s := z i) (homOfLE (hUV (j_k k))).op hyU]
    exact congrFun (hy_k_spec k).2 i
  refine ⟨Y, ⟨hY_red, hY_coords⟩, fun Y' ⟨hY'_red, hY'_coords⟩ ↦ ?_⟩
  apply Over.OverMorphism.ext
  refine hY₀_uniq Y'.left fun k ↦ ?_
  have hY'_V : LandsIn Y'.left V := hψ.landsIn_of_comp (hY'_red.symm ▸ hx)
  have hbase : (specMap (algebraMap C (C_loc k)) ≫ Y'.left) ≫ f =
      specMap (algebraMap C (C_loc k)) ≫ t := by
    rw [Category.assoc, show Y'.left ≫ f = t from Over.w Y']
  let Y'_k : Over.mk (specMap (algebraMap C (C_loc k)) ≫ t) ⟶ Over.mk f := Over.homMk _ hbase
  have hred_k : Spec.map (ψ_loc k) ≫ Y'_k.left = specMap (algebraMap D (D_loc k)) ≫ x := by
    change Spec.map (ψ_loc k) ≫ specMap (algebraMap C (C_loc k)) ≫ Y'.left = _
    rw [← Category.assoc, hsq_loc k, Category.assoc, hY'_red]
  have hY'_k_U : LandsIn Y'_k.left (U (j_k k)) := (hψ_loc k).landsIn_of_comp (hred_k.symm ▸ hx_land' k)
  have hEq := hy_k_uniq k Y'_k ⟨hred_k, funext fun i ↦ by
    simp only [Function.comp_apply]
    rw [PointFn.ofSection_map (s := z i) (homOfLE (hUV (j_k k))).op hY'_k_U]
    have hreg := PointFn.isRegularOn_ofSection (z i) (CommRingCat.ofHom (algebraMap C (C_loc k))) Y'.left hY'_V
    have hval : PointFn.ofSection (z i) C Y'.left = l i := congrFun hY'_coords i
    exact hreg.trans (congrArg (algebraMap C (C_loc k)) hval)⟩
  exact congrArg CommaMorphism.left hEq

/-- **Jacobian criterion for `IsEtaleChart` on an affine open `U` over `Spec R`:**
if `w : ι → Γ(X, U)` is an `IsEtaleChart` on an affine open `U`, then for ANY `z : ι → Γ(X, U)`
there is a Jacobian matrix `J : Matrix ι ι Γ(X, U)` such that:
1. For any square-zero extension `ψ : C → D` and any two `C`-points `y₁, y₂` reducing to the same
   `D`-point in `U`, `z(y₂) - z(y₁) = J(y₁) *ᵥ (w(y₂) - w(y₁))`;
2. `z` is an `IsEtaleChart` on `X.basicOpen J.det`. -/
theorem isEtaleChart_of_jacobian_isUnit {R : Type} [CommRing R] {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of R)} {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : X.Opens} (hU : IsAffineOpen U)
    {w : ι → Γ(X, U)} (hw : IsEtaleChart f U w)
    (z : ι → Γ(X, U)) :
    ∃ J : Matrix ι ι Γ(X, U),
      (∀ ⦃C D : CommRingCat⦄ ⦃ψ : C ⟶ D⦄ [IsSqZeroExt ψ] ⦃t : Spec C ⟶ Spec (CommRingCat.of R)⦄
        (y₁ y₂ : Over.mk t ⟶ Over.mk f),
        Spec.map ψ ≫ y₁.left = Spec.map ψ ≫ y₂.left →
        LandsIn (Spec.map ψ ≫ y₁.left) U →
        ∀ i : ι,
          PointFn.ofSection (z i) C y₂.left - PointFn.ofSection (z i) C y₁.left =
            ∑ j : ι, PointFn.ofSection (J i j) C y₁.left *
              (PointFn.ofSection (w j) C y₂.left - PointFn.ofSection (w j) C y₁.left)) ∧
      IsEtaleChart f (X.basicOpen J.det)
        (fun i ↦ X.presheaf.map (homOfLE (X.basicOpen_le J.det)).op (z i)) := by
  classical
  let B : CommRingCat := Γ(X, U)
  let x_id : Spec B ⟶ X := hU.fromSpec
  have hx_id_U : LandsIn x_id U := by
    have h := landsIn_fromSpec hU (𝟙 (Spec Γ(X, U)))
    rwa [Category.id_comp] at h
  have hof_id (b : B) : PointFn.ofSection b B x_id = b := by
    have h := PointFn.ofSection_map_fromSpec hU b (𝟙 Γ(X, U))
    rwa [Spec.map_id, Category.id_comp] at h
  -- Universal partial derivatives `der j : B → B` via square-zero lifts of `x_id` to `B[ε]`.
  let ψ_univ : CommRingCat.of (TrivSqZeroExt B B) ⟶ B :=
    CommRingCat.ofHom (TrivSqZeroExt.fstHom B B B).toRingHom
  let t_univ : Spec (CommRingCat.of (TrivSqZeroExt B B)) ⟶ Spec (CommRingCat.of R) :=
    specMap (TrivSqZeroExt.inlHom B B) ≫ (x_id ≫ f)
  have h_univ_lift (j : ι) :
      ∃! y : Over.mk t_univ ⟶ Over.mk f,
        Spec.map ψ_univ ≫ y.left = x_id ∧
        (fun s ↦ PointFn.ofSection s (CommRingCat.of (TrivSqZeroExt B B)) y.left) ∘ w =
          fun k ↦ TrivSqZeroExt.inl (w k) + TrivSqZeroExt.inr (if k = j then (1 : B) else 0) := by
    refine hw x_id (fun k ↦ TrivSqZeroExt.inl (w k) + TrivSqZeroExt.inr (if k = j then (1 : B) else 0))
      hx_id_U ?_ ?_
    · dsimp only [t_univ]
      rw [← Category.assoc, specMap, ← Spec.map_comp]
      have hcomp : CommRingCat.ofHom (TrivSqZeroExt.inlHom B B) ≫ ψ_univ = 𝟙 B := by
        apply CommRingCat.hom_ext; apply RingHom.ext; intro b; rfl
      rw [hcomp, show Spec.map (𝟙 B) = 𝟙 (Spec B) from Scheme.Spec.map_id _, Category.id_comp]
    · funext k
      change (TrivSqZeroExt.inl (w k) + TrivSqZeroExt.inr (if k = j then (1 : B) else 0) :
        TrivSqZeroExt B B).fst = PointFn.ofSection (w k) B x_id
      rw [hof_id, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
  choose y_univ hy_univ_spec hy_univ_uniq using h_univ_lift
  have hy_univ_U (j : ι) : LandsIn (y_univ j).left U :=
    (New.isSqZeroExt_fstHom (R := B) (M := B)).landsIn_of_comp ((hy_univ_spec j).1.symm ▸ hx_id_U)
  let δ (j : ι) : B →+* TrivSqZeroExt B B := (PointFn.evalSection (y_univ j).left (hy_univ_U j)).hom
  have hδ_eq (j : ι) (b : B) : δ j b = PointFn.ofSection b _ (y_univ j).left :=
    (PointFn.ofSection_eq (hy_univ_U j) b).symm
  have hδ_fst (j : ι) (b : B) : (δ j b).fst = b := by
    have h1 := PointFn.isRegularOn_ofSection b ψ_univ (y_univ j).left (hy_univ_U j)
    rw [(hy_univ_spec j).1, hof_id, ← hδ_eq j b] at h1
    exact h1.symm
  let der (j : ι) (b : B) : B := (δ j b).snd
  have hder_add (j : ι) (a b : B) : der j (a + b) = der j a + der j b := by
    dsimp only [der]; rw [map_add, TrivSqZeroExt.snd_add]
  have hder_mul (j : ι) (a b : B) : der j (a * b) = a * der j b + b * der j a := by
    dsimp only [der]
    rw [map_mul, TrivSqZeroExt.snd_mul, hδ_fst j a, hδ_fst j b]
    simp only [smul_eq_mul, op_smul_eq_mul]
    ring
  have hder_one (j : ι) : der j 1 = 0 := by dsimp only [der]; rw [map_one]; exact TrivSqZeroExt.snd_one
  have hder_w (j k : ι) : der j (w k) = if k = j then 1 else 0 := by
    dsimp only [der]
    have hk : PointFn.ofSection (w k) (CommRingCat.of (TrivSqZeroExt B B)) (y_univ j).left =
        TrivSqZeroExt.inl (w k) + TrivSqZeroExt.inr (if k = j then (1 : B) else 0) :=
      congrFun (hy_univ_spec j).2 k
    rw [hδ_eq j (w k), hk]
    by_cases hkj : k = j <;> simp [hkj]
  let α : CommRingCat.of R ⟶ B := Spec.preimage (x_id ≫ f)
  have hα_spec : Spec.map α = x_id ≫ f := Spec.map_preimage _
  have hder_base (j : ι) (r : R) : der j (α r) = 0 := by
    have h1 : Spec.map (α ≫ CommRingCat.ofHom (δ j)) = Spec.map (α ≫ CommRingCat.ofHom (TrivSqZeroExt.inlHom B B)) := by
      rw [Spec.map_comp, Spec.map_comp, hα_spec, ← Category.assoc]
      have hy_fac : Spec.map (CommRingCat.ofHom (δ j)) ≫ x_id = (y_univ j).left :=
        PointFn.map_evalSection_fromSpec hU (hy_univ_U j)
      rw [hy_fac, show (y_univ j).left ≫ f = t_univ from Over.w (y_univ j)]
    have h2 : α ≫ CommRingCat.ofHom (δ j) = α ≫ CommRingCat.ofHom (TrivSqZeroExt.inlHom B B) :=
      Spec.map_injective h1
    have h3 := congrArg (fun φ : CommRingCat.of R ⟶ CommRingCat.of (TrivSqZeroExt B B) ↦ (φ r).snd) h2
    simpa [der] using h3
  let J : Matrix ι ι B := Matrix.of fun i j ↦ der j (z i)
  -- Step 1: 1st-order Taylor identity for any square-zero lift pair `y₁, y₂`.
  have htaylor : ∀ ⦃C D : CommRingCat⦄ ⦃ψ : C ⟶ D⦄ [IsSqZeroExt ψ]
      ⦃t : Spec C ⟶ Spec (CommRingCat.of R)⦄ (y₁ y₂ : Over.mk t ⟶ Over.mk f),
      Spec.map ψ ≫ y₁.left = Spec.map ψ ≫ y₂.left →
      LandsIn (Spec.map ψ ≫ y₁.left) U →
      ∀ i : ι,
        PointFn.ofSection (z i) C y₂.left - PointFn.ofSection (z i) C y₁.left =
          ∑ j : ι, PointFn.ofSection (J i j) C y₁.left *
            (PointFn.ofSection (w j) C y₂.left - PointFn.ofSection (w j) C y₁.left) := by
    intro C D ψ hψ t y₁ y₂ hred hxU i
    have hy₁U : LandsIn y₁.left U := hψ.landsIn_of_comp hxU
    have hy₂U : LandsIn y₂.left U := hψ.landsIn_of_comp (hred ▸ hxU)
    let ρ₁ : B →+* C := (PointFn.evalSection y₁.left hy₁U).hom
    let ρ₂ : B →+* C := (PointFn.evalSection y₂.left hy₂U).hom
    have hρ₁_eq (b : B) : ρ₁ b = PointFn.ofSection b C y₁.left := (PointFn.ofSection_eq hy₁U b).symm
    have hρ₂_eq (b : B) : ρ₂ b = PointFn.ofSection b C y₂.left := (PointFn.ofSection_eq hy₂U b).symm
    let Δ (j : ι) : C := ρ₂ (w j) - ρ₁ (w j)
    have hΔ_ker (j : ι) : ψ (Δ j) = 0 := by
      dsimp only [Δ]
      rw [map_sub, hρ₁_eq, hρ₂_eq,
        ← PointFn.isRegularOn_ofSection (w j) ψ y₁.left hy₁U,
        ← PointFn.isRegularOn_ofSection (w j) ψ y₂.left hy₂U, hred, sub_self]
    let ρ' : B →+* C :=
      { toFun := fun b ↦ ρ₁ b + ∑ j : ι, ρ₁ (der j b) * Δ j
        map_one' := by simp [hder_one]
        map_zero' := by
          have hder0 (j : ι) : der j 0 = 0 := by dsimp only [der]; rw [map_zero]; rfl
          simp [hder0]
        map_add' := fun a b ↦ by
          simp only [map_add, hder_add, add_mul, Finset.sum_add_distrib]
          ring
        map_mul' := fun a b ↦ by
          have hcross : (∑ j : ι, ρ₁ (der j a) * Δ j) * (∑ k : ι, ρ₁ (der k b) * Δ k) = 0 := by
            rw [Finset.sum_mul]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            have h0 : Δ j * Δ k = 0 := hψ.mul_eq_zero (hΔ_ker j) (hΔ_ker k)
            calc ρ₁ (der j a) * Δ j * (ρ₁ (der k b) * Δ k)
                = (ρ₁ (der j a) * ρ₁ (der k b)) * (Δ j * Δ k) := by ring
              _ = 0 := by rw [h0, mul_zero]
          rw [map_mul]
          calc ρ₁ a * ρ₁ b + ∑ j : ι, ρ₁ (der j (a * b)) * Δ j
              = ρ₁ a * ρ₁ b + ∑ j : ι, (ρ₁ a * (ρ₁ (der j b) * Δ j) + ρ₁ b * (ρ₁ (der j a) * Δ j)) := by
                congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [hder_mul, map_add, map_mul, map_mul]; ring
            _ = ρ₁ a * ρ₁ b + ρ₁ a * (∑ j : ι, ρ₁ (der j b) * Δ j) +
                ρ₁ b * (∑ j : ι, ρ₁ (der j a) * Δ j) +
                (∑ j : ι, ρ₁ (der j a) * Δ j) * (∑ k : ι, ρ₁ (der k b) * Δ k) := by
                rw [hcross, add_zero, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                ring
            _ = (ρ₁ a + ∑ j : ι, ρ₁ (der j a) * Δ j) * (ρ₁ b + ∑ j : ι, ρ₁ (der j b) * Δ j) := by ring }
    let ρ'_hom : Γ(X, U) ⟶ C := CommRingCat.ofHom ρ'
    have hρ'_base : Spec.map ρ'_hom ≫ x_id ≫ f = t := by
      have h1 : Spec.map (CommRingCat.ofHom ρ₁) ≫ x_id = y₁.left :=
        PointFn.map_evalSection_fromSpec hU hy₁U
      have h2 : α ≫ ρ'_hom = α ≫ CommRingCat.ofHom ρ₁ := by
        apply CommRingCat.hom_ext; apply RingHom.ext; intro r
        change ρ₁ (α r) + ∑ j : ι, ρ₁ (der j (α r)) * Δ j = ρ₁ (α r)
        simp [hder_base]
      rw [← hα_spec, ← Spec.map_comp, h2, Spec.map_comp, hα_spec, ← Category.assoc, h1,
        show y₁.left ≫ f = t from Over.w y₁]
    let y' : Over.mk t ⟶ Over.mk f := Over.homMk (Spec.map ρ'_hom ≫ x_id)
      (by rw [Category.assoc]; exact hρ'_base)
    have hy'_red : Spec.map ψ ≫ y'.left = Spec.map ψ ≫ y₁.left := by
      have h1 : Spec.map (CommRingCat.ofHom ρ₁) ≫ x_id = y₁.left :=
        PointFn.map_evalSection_fromSpec hU hy₁U
      have h2 : ρ'_hom ≫ ψ = CommRingCat.ofHom ρ₁ ≫ ψ := by
        apply CommRingCat.hom_ext; apply RingHom.ext; intro b
        change ψ (ρ₁ b + ∑ j : ι, ρ₁ (der j b) * Δ j) = ψ (ρ₁ b)
        simp [map_add, map_sum, map_mul, hΔ_ker]
      change Spec.map ψ ≫ Spec.map ρ'_hom ≫ x_id = _
      rw [← Category.assoc, ← Spec.map_comp, h2, Spec.map_comp, Category.assoc, h1]
    have hy'_w : (fun s ↦ PointFn.ofSection s C y'.left) ∘ w =
        (fun s ↦ PointFn.ofSection s C y₂.left) ∘ w := by
      funext k
      simp only [Function.comp_apply]
      have hof := PointFn.ofSection_map_fromSpec hU (w k) ρ'_hom
      change PointFn.ofSection (w k) C (Spec.map ρ'_hom ≫ x_id) = _
      rw [hof, ← hρ₂_eq]
      change ρ₁ (w k) + ∑ j : ι, ρ₁ (der j (w k)) * Δ j = ρ₂ (w k)
      simp only [hder_w, apply_ite ρ₁, map_one, map_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Δ, add_sub_cancel]
    have hy'_eq : y' = y₂ :=
      (hw (Spec.map ψ ≫ y₁.left) ((fun s ↦ PointFn.ofSection s C y₂.left) ∘ w) hxU
        (by rw [Category.assoc, show y₁.left ≫ f = t from Over.w y₁])
        (funext fun k ↦ by
          simp only [Function.comp_apply]
          rw [← PointFn.isRegularOn_ofSection (w k) ψ y₂.left hy₂U, hred])).unique
        ⟨hy'_red, hy'_w⟩ ⟨hred.symm, rfl⟩
    have hval := congrArg (fun y : Over.mk t ⟶ Over.mk f ↦ PointFn.ofSection (z i) C y.left) hy'_eq
    change PointFn.ofSection (z i) C (Spec.map ρ'_hom ≫ x_id) =
      PointFn.ofSection (z i) C y₂.left at hval
    rw [PointFn.ofSection_map_fromSpec hU (z i) ρ'_hom, ← hρ₂_eq] at hval
    change ρ₁ (z i) + ∑ j : ι, ρ₁ (der j (z i)) * Δ j = ρ₂ (z i) at hval
    rw [← hρ₂_eq, ← hρ₁_eq, ← hval, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [Δ]; rw [hρ₁_eq, hρ₂_eq, hρ₁_eq]; rfl
  -- Step 2: `z` is an `IsEtaleChart` on `X.basicOpen J.det`.
  refine ⟨J, htaylor, fun C D ψ hψ t x l hx hxt hl ↦ ?_⟩
  have hxU : LandsIn x U := hx.mono (X.basicOpen_le J.det)
  -- Pick one lift `y₁` of `x` using `hw`.
  choose lw₀ hlw₀ using fun j : ι ↦ hψ.coe_surjective (PointFn.ofSection (w j) D x)
  obtain ⟨y₁, ⟨hy₁_red, hy₁_w⟩, -⟩ := hw x lw₀ hxU hxt (funext hlw₀)
  have hy₁_bas : LandsIn y₁.left (X.basicOpen J.det) := hψ.landsIn_of_comp (hy₁_red.symm ▸ hx)
  have hy₁_U : LandsIn y₁.left U := hy₁_bas.mono (X.basicOpen_le J.det)
  let ev₁ : B →+* C := (PointFn.evalSection y₁.left hy₁_U).hom
  have hev₁ (b : B) : ev₁ b = PointFn.ofSection b C y₁.left := (PointFn.ofSection_eq hy₁_U b).symm
  let M : Matrix ι ι C := J.map ev₁
  have hM_det_unit : IsUnit M.det := by
    have h1 : M.det = ev₁ J.det := (RingHom.map_det ev₁ J).symm
    rw [h1, hev₁]
    exact (PointFn.landsIn_basicOpen hy₁_U J.det).1 hy₁_bas
  let M_inv : Matrix ι ι C := M⁻¹
  have hM_mul_inv : M * M_inv = 1 := Matrix.mul_nonsing_inv M hM_det_unit
  have hM_inv_mul : M_inv * M = 1 := Matrix.nonsing_inv_mul M hM_det_unit
  let Δ_z : ι → C := fun i ↦ l i - PointFn.ofSection (z i) C y₁.left
  have hΔ_z_ker (i : ι) : ψ (Δ_z i) = 0 := by
    dsimp only [Δ_z]
    have hli : ψ (l i) = PointFn.ofSection (X.presheaf.map (homOfLE (X.basicOpen_le J.det)).op (z i)) D x :=
      congrFun hl i
    rw [map_sub, hli, PointFn.ofSection_map (s := z i) (homOfLE (X.basicOpen_le J.det)).op hx,
      ← PointFn.isRegularOn_ofSection (z i) ψ y₁.left hy₁_U, hy₁_red, sub_self]
  let Δ_w : ι → C := M_inv.mulVec Δ_z
  have hΔ_w_ker (j : ι) : ψ (Δ_w j) = 0 := by
    simp only [Δ_w, Matrix.mulVec, dotProduct, map_sum, map_mul, hΔ_z_ker, mul_zero, Finset.sum_const_zero]
  let lw₂ : ι → C := fun j ↦ PointFn.ofSection (w j) C y₁.left + Δ_w j
  have hlw₂ : ψ ∘ lw₂ = (fun s ↦ PointFn.ofSection s D x) ∘ w := by
    funext j
    simp only [Function.comp_apply, lw₂, map_add, hΔ_w_ker, add_zero,
      ← PointFn.isRegularOn_ofSection (w j) ψ y₁.left hy₁_U, hy₁_red]
  obtain ⟨y₂, ⟨hy₂_red, hy₂_w⟩, hy₂_uniq⟩ := hw x lw₂ hxU hxt hlw₂
  have hy₂_bas : LandsIn y₂.left (X.basicOpen J.det) := hψ.landsIn_of_comp (hy₂_red.symm ▸ hx)
  refine ⟨y₂, ⟨hy₂_red, funext fun i ↦ ?_⟩, fun y' ⟨hy'_red, hy'_z⟩ ↦ ?_⟩
  · simp only [Function.comp_apply]
    rw [PointFn.ofSection_map (s := z i) (homOfLE (X.basicOpen_le J.det)).op hy₂_bas]
    have hdiff := htaylor y₁ y₂ (hy₁_red.trans hy₂_red.symm) (hy₁_red.symm ▸ hxU) i
    have hw_diff (j : ι) : PointFn.ofSection (w j) C y₂.left - PointFn.ofSection (w j) C y₁.left = Δ_w j := by
      have h := congrFun hy₂_w j
      simp only [Function.comp_apply, lw₂] at h
      rw [h, add_sub_cancel_left]
    simp_rw [hw_diff] at hdiff
    have hMΔ : (∑ j : ι, PointFn.ofSection (J i j) C y₁.left * Δ_w j) = Δ_z i := by
      have h1 : (∑ j : ι, PointFn.ofSection (J i j) C y₁.left * Δ_w j) =
          ∑ j : ι, ev₁ (J i j) * Δ_w j := Finset.sum_congr rfl fun j _ ↦ by rw [hev₁]
      rw [h1]
      change (M.mulVec (M_inv.mulVec Δ_z)) i = Δ_z i
      rw [Matrix.mulVec_mulVec, hM_mul_inv, Matrix.one_mulVec]
    rw [hMΔ] at hdiff
    dsimp only [Δ_z] at hdiff
    linear_combination hdiff
  · refine hy₂_uniq y' ⟨hy'_red, funext fun j ↦ ?_⟩
    have hy'_bas : LandsIn y'.left (X.basicOpen J.det) := hψ.landsIn_of_comp (hy'_red.symm ▸ hx)
    have hdiff (i : ι) :
        ∑ k : ι, ev₁ (J i k) * (PointFn.ofSection (w k) C y'.left - PointFn.ofSection (w k) C y₁.left) =
          Δ_z i := by
      have h1 := (htaylor y₁ y' (hy₁_red.trans hy'_red.symm) (hy₁_red.symm ▸ hxU) i).symm
      have h2 := congrFun hy'_z i
      simp only [Function.comp_apply] at h2
      rw [PointFn.ofSection_map (s := z i) (homOfLE (X.basicOpen_le J.det)).op hy'_bas] at h2
      simpa only [hev₁, Δ_z, h2] using h1
    have hvec : M.mulVec (fun k ↦ PointFn.ofSection (w k) C y'.left - PointFn.ofSection (w k) C y₁.left) =
        Δ_z := funext hdiff
    have hsol := congrFun (congrArg (M_inv.mulVec ·) hvec) j
    rw [Matrix.mulVec_mulVec, hM_inv_mul, Matrix.one_mulVec] at hsol
    change PointFn.ofSection (w j) C y'.left = PointFn.ofSection (w j) C y₁.left + Δ_w j
    linear_combination hsol

/-- **Same-stage global affine étale origin chart (`M-CHART` Item (1)):**
for ANY given `G : MarkedPrincipalCMStage P s K` carrying a free `𝓞 K`-Lie lattice & CM eigenbasis
`(V_e, z_e, b_lat, c_eig)`, given:
1. a line chart index `i₀ : G.principal.chart` containing the entire integral zero section
   (`h0_i₀ : LandsIn 0.left (G.principal.line.opens i₀)`, matching Option (b)
   `ERH.canonicalCMStageOver_originIdx`), AND
2. an affine open `W₀` containing the entire integral zero section (`hW₀`, `h0_W₀`),
constructs a SINGLE global affine étale origin chart `(V, z)` on THAT EXACT SAME `G` with:
- `IsAffineOpen V`,
- `V ≤ G.principal.line.opens i₀`,
- `IsEtaleChart G.principal.group.hom V z`,
- `LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left V`. -/
theorem _root_.ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.exists_global_affine_etale_originChart
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : MarkedPrincipalCMStage P s K)
    (hK_split : ∀ (a : 𝓞 (P.E s)) (τ : P.Φ s), Φ τ (a : P.E s) ∈ K)
    (V_e : G.principal.group.left.Opens) (z_e : P.Φ s → Γ(G.principal.group.left, V_e))
    (hz_e : letI := G.action; IsLieChart G.principal.group (New.Arakelov.genericBase K) V_e z_e
      (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦ ⟨Φ τ (a : P.E s), hK_split a τ⟩))
    (b_lat : Module.Basis (P.Φ s) (𝓞 K) (New.Arakelov.lieLattice G.principal.group z_e))
    (c_eig : P.Φ s → K) (hc_eig_ne : ∀ τ, c_eig τ ≠ 0)
    (hc_eig_iff : ∀ (τ : P.Φ s) (x : K),
      Pi.single τ x ∈ New.Arakelov.lieLattice G.principal.group z_e ↔
        ∃ a : 𝓞 K, x = algebraMap (𝓞 K) K a * c_eig τ)
    (i₀ : G.principal.chart)
    (h0_i₀ : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left
      (G.principal.line.opens i₀))
    (W₀ : G.principal.group.left.Opens) (hW₀ : IsAffineOpen W₀)
    (h0_W₀ : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left W₀) :
    ∃ (V : G.principal.group.left.Opens) (z : P.Φ s → Γ(G.principal.group.left, V)),
      IsAffineOpen V ∧
      V ≤ G.principal.line.opens i₀ ∧
      IsEtaleChart G.principal.group.hom V z ∧
      LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left V := by
  classical
  let A := G.principal.group
  let : ModuleObj (𝓞 (P.E s)) A := G.action
  let : ModuleObj (𝓞 (P.E s)) (G.principal.model G.parallelogram).group := G.action
  have hdim : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) A.hom :=
    (G.hasMarkedThetaPowers P s).relativeDimension
  have hc_mem (τ : P.Φ s) : Pi.single τ (c_eig τ) ∈ New.Arakelov.lieLattice A z_e :=
    (hc_eig_iff τ (c_eig τ)).2 ⟨1, by simp⟩
  -- Step 1: Shrink `W₀` to an affine basic open `W₁ ≤ G.principal.line.opens i₀` containing `0`.
  obtain ⟨g₀, -, hW₁, hW₁_le, h0_W₁⟩ :=
    exists_basicOpen_le_of_isAffineOpen_landsIn_zero hW₀ h0_W₀ h0_i₀
  let W₁ : A.left.Opens := A.left.basicOpen g₀
  let B := Γ(A.left, W₁)
  let zeroR : Spec (CommRingCat.of (𝓞 K)) ⟶ A.left := (0 : Over.mk (𝟙 _) ⟶ A).left
  let π : B →+* 𝓞 K := (PointFn.evalSection zeroR h0_W₁).hom
  have hπ_eq (b : B) : π b = PointFn.ofSection b (CommRingCat.of (𝓞 K)) zeroR :=
    (PointFn.ofSection_eq h0_W₁ b).symm
  let ι_base : 𝓞 K →+* B :=
    (A.left.presheaf.map (homOfLE (le_top : W₁ ≤ ⊤)).op).hom.comp
      (A.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv.hom)
  have hι_eval (r : 𝓞 K) {C : CommRingCat} (x : Spec C ⟶ A.left) {χ : CommRingCat.of (𝓞 K) ⟶ C}
      (hx : x ≫ A.hom = Spec.map χ) (hxW₁ : LandsIn x W₁) :
      PointFn.ofSection (ι_base r) C x = χ r := by
    change PointFn.ofSection (A.left.presheaf.map (homOfLE le_top).op (New.baseSection A r)) C x = _
    rw [PointFn.ofSection_map (s := New.baseSection A r) (homOfLE le_top).op hxW₁]
    exact New.ofSection_baseSection r x hx
  -- Step 2: Integral tangent vectors `Y j` representing the global `𝓞 K`-basis `b_lat j`.
  have hY_ex (j : P.Φ s) : ∃ Y : Over.mk (New.Arakelov.intDualBase K) ⟶ A,
      New.Arakelov.IsIntegralTangent A Y ∧ New.Arakelov.lieCoords A z_e Y = (b_lat j).1 :=
    (New.Arakelov.mem_lieLattice_iff A z_e hz_e).1 (b_lat j).2
  choose Y hY_int hY_coords using hY_ex
  have hY_W₁ (j : P.Φ s) : LandsIn (Y j).left W₁ :=
    (New.isSqZeroExt_fstHom (R := 𝓞 K) (M := 𝓞 K)).landsIn_of_comp (by
      rw [(hY_int j).map_comp_left]
      have h0_eq : (0 : Over.mk (Spec.map (New.Arakelov.dualFst (𝓞 K)) ≫ New.Arakelov.intDualBase K) ⟶ A).left =
          zeroR := by
        have hbase : Spec.map (New.Arakelov.dualFst (𝓞 K)) ≫ New.Arakelov.intDualBase K = 𝟙 _ := by
          rw [New.Arakelov.intDualBase, New.Arakelov.dualFst, ← Spec.map_comp]
          have h1 : CommRingCat.ofHom (TrivSqZeroExt.inlHom (𝓞 K) (𝓞 K)) ≫
              CommRingCat.ofHom (TrivSqZeroExt.fstHom (𝓞 K) (𝓞 K) (𝓞 K)).toRingHom =
              𝟙 (CommRingCat.of (𝓞 K)) := by
            apply CommRingCat.hom_ext; apply RingHom.ext; intro r; rfl
          rw [h1, Spec.map_id]
        rw [← New.Arakelov.comp_zeroSection, hbase, Category.id_comp]
      rw [h0_eq]; exact h0_W₁)
  let tanEval (b : B) (j : P.Φ s) : 𝓞 K :=
    (PointFn.ofSection b (CommRingCat.of (TrivSqZeroExt (𝓞 K) (𝓞 K))) (Y j).left).snd
  have htanEval_add (a b : B) (j : P.Φ s) : tanEval (a + b) j = tanEval a j + tanEval b j := by
    dsimp only [tanEval]
    rw [PointFn.ofSection_eq (hY_W₁ j), map_add, TrivSqZeroExt.snd_add,
      ← PointFn.ofSection_eq (hY_W₁ j), ← PointFn.ofSection_eq (hY_W₁ j)]
  have htanEval_zero (j : P.Φ s) : tanEval 0 j = 0 := by
    dsimp only [tanEval]
    rw [PointFn.ofSection_eq (hY_W₁ j), map_zero]; rfl
  have htanEval_sum {ι' : Type} (s' : Finset ι') (g : ι' → B) (j : P.Φ s) :
      tanEval (∑ x ∈ s', g x) j = ∑ x ∈ s', tanEval (g x) j := by
    induction s' using Finset.induction_on with
    | empty => simp [htanEval_zero]
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, htanEval_add, ih]
  have htanEval_base_mul (r : 𝓞 K) (b : B) (j : P.Φ s) :
      tanEval (ι_base r * b) j = r * tanEval b j := by
    dsimp only [tanEval]
    rw [PointFn.ofSection_eq (hY_W₁ j), map_mul, ← PointFn.ofSection_eq (hY_W₁ j),
      ← PointFn.ofSection_eq (hY_W₁ j),
      hι_eval r (Y j).left (Over.w (Y j)) (hY_W₁ j)]
    change (TrivSqZeroExt.inl r * PointFn.ofSection b _ (Y j).left).snd = _
    rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl]
    simp [smul_eq_mul]
  -- Step 3: Finite affine étale cover `(f, V_cov, z_cov)` of `Spec (𝓞 K)` along `0`.
  obtain ⟨m, f, i_cov, V_cov, z_cov, hf_span, hf_ne, -, -, hz_cov, h0_cov⟩ :=
    exists_affine_line_etale_cover (P := P) (s := s) G.principal hdim
  -- Step 4: On each piece `α`, build local sections `w_α i ∈ B` with `tanEval (w_α i) j = f α ^ P_α * δ_{ij}`
  -- AND record the local basic open `U_α = A.left.basicOpen h_α ≤ V_cov α` containing `0_α`.
  have hpiece (α : Fin m) :
      ∃ (h_α : B) (n_α P_α : ℕ) (w_α : P.Φ s → B),
        π h_α = f α ^ n_α ∧
        A.left.basicOpen h_α ≤ V_cov α ∧
        (∀ i j : P.Φ s, tanEval (w_α i) j = f α ^ P_α * (if i = j then 1 else 0)) ∧
        (∃ (M_α M_α_inv : Matrix (P.Φ s) (P.Φ s) K),
          M_α * M_α_inv = 1 ∧ M_α_inv * M_α = 1 ∧
          (∀ i j, M_α i j ∈ awaySubring (𝓞 K) K (f α)) ∧
          (∀ i j, M_α_inv i j ∈ awaySubring (𝓞 K) K (f α)) ∧
          ∀ j i : P.Φ s,
            let hrK : IsUnit (algebraMap (𝓞 K) K (f α)) :=
              IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 (hf_ne α))
            let ρ_α : Localization.Away (f α) →+* K :=
              IsLocalization.Away.lift (S := Localization.Away (f α)) (f α) hrK
            ρ_α ((New.tangentCoords (z_cov α)
              (New.Arakelov.dualRestrict (algebraMap (𝓞 K) (Localization.Away (f α))) rfl (Y j)) i).snd) =
              M_α i j) := by
    let R_α := Localization.Away (f α)
    let hrK : IsUnit (algebraMap (𝓞 K) K (f α)) :=
      IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 (hf_ne α))
    let ρ_α : R_α →+* K := IsLocalization.Away.lift (S := R_α) (f α) hrK
    have hρ_comp : ρ_α.comp (algebraMap (𝓞 K) R_α) = algebraMap (𝓞 K) K :=
      IsLocalization.Away.lift_comp (f α) hrK
    obtain ⟨-, -, M_α, M_α_inv, hM_mul, hM_inv, hM_mem, hM_inv_mem, -, hM_eval⟩ :=
      exists_local_chartChange_matrix_awaySubring (M := G.principal.model G.parallelogram) hdim
        hK_split V_e z_e hz_e b_lat c_eig hc_eig_ne hc_mem (f α) (hf_ne α)
        (V_cov α) (z_cov α) (hz_cov α) (h0_cov α)
    obtain ⟨n_α, h_α, hh_π, hh_le⟩ :=
      exists_basicOpen_le_of_isAffineOpen_landsIn_away hW₁ h0_W₁ (f α) (h0_cov α)
    let U_α : A.left.Opens := A.left.basicOpen h_α
    have hU_le_W₁ : U_α ≤ W₁ := A.left.basicOpen_le h_α
    have hU_le_V : U_α ≤ V_cov α := hh_le
    let zero_α : Spec (CommRingCat.of R_α) ⟶ A.left :=
      (0 : Over.mk (specMap (algebraMap (𝓞 K) R_α)) ⟶ A).left
    have h0_α_W₁ : LandsIn zero_α W₁ := by
      dsimp only [zero_α]; rw [← New.Arakelov.comp_zeroSection]; exact h0_W₁.comp _
    have h0_α_U : LandsIn zero_α U_α := by
      refine (PointFn.landsIn_basicOpen h0_α_W₁ h_α).2 ?_
      dsimp only [zero_α]
      rw [← New.Arakelov.comp_zeroSection,
        PointFn.isRegularOn_ofSection h_α (CommRingCat.ofHom (algebraMap (𝓞 K) R_α)) zeroR h0_W₁,
        hh_π, map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (f α)).pow n_α
    -- Center `z_cov α l` at `zero_α` after clearing denominators by `f α ^ r_α`.
    let c_l (l : P.Φ s) : R_α := PointFn.ofSection (z_cov α l) (CommRingCat.of R_α) zero_α
    have hcl_clear (l : P.Φ s) : ∃ (r : ℕ) (a : 𝓞 K),
        c_l l * algebraMap (𝓞 K) R_α (f α) ^ r = algebraMap (𝓞 K) R_α a :=
      IsLocalization.Away.surj (f α) (c_l l)
    choose r_l a_l ha_l using hcl_clear
    let r_α : ℕ := Finset.univ.sup r_l
    let a_α (l : P.Φ s) : 𝓞 K := f α ^ (r_α - r_l l) * a_l l
    have ha_α (l : P.Φ s) :
        algebraMap (𝓞 K) R_α (f α ^ r_α) * c_l l = algebraMap (𝓞 K) R_α (a_α l) := by
      have hle : r_l l ≤ r_α := Finset.le_sup (Finset.mem_univ l)
      dsimp only [a_α]
      rw [map_mul, ← ha_l l, map_pow, map_pow, mul_comm (c_l l), ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel hle, mul_comm]
    let resW : B →+* Γ(A.left, U_α) := (A.left.presheaf.map (homOfLE hU_le_W₁).op).hom
    let resV : Γ(A.left, V_cov α) →+* Γ(A.left, U_α) := (A.left.presheaf.map (homOfLE hU_le_V).op).hom
    let z'_α (l : P.Φ s) : Γ(A.left, U_α) :=
      resW (ι_base (f α ^ r_α)) * resV (z_cov α l) - resW (ι_base (a_α l))
    -- Clear `h_α`-denominators of `z'_α l` into `B = Γ(A.left, W₁)`.
    have hu_clear (l : P.Φ s) : ∃ (k : ℕ) (u : B),
        z'_α l * resW h_α ^ k = resW u := by
      obtain ⟨⟨u, ⟨_, ⟨k, rfl⟩⟩⟩, hu⟩ :=
        @IsLocalization.surj B _ (Submonoid.powers h_α) Γ(A.left, U_α) _
          resW.toAlgebra (hW₁.isLocalization_basicOpen h_α) (z'_α l)
      exact ⟨k, u, by change z'_α l * resW (h_α ^ k) = resW u at hu; rwa [map_pow] at hu⟩
    let k_l (l : P.Φ s) : ℕ := (hu_clear l).choose
    let u_l (l : P.Φ s) : B := (hu_clear l).choose_spec.choose
    have hu_l (l : P.Φ s) : z'_α l * resW h_α ^ k_l l = resW (u_l l) :=
      (hu_clear l).choose_spec.choose_spec
    let k_α : ℕ := Finset.univ.sup k_l
    let u_α (l : P.Φ s) : B := h_α ^ (k_α - k_l l) * u_l l
    have hu_α (l : P.Φ s) : resW (u_α l) = resW h_α ^ k_α * z'_α l := by
      have hle : k_l l ≤ k_α := Finset.le_sup (Finset.mem_univ l)
      dsimp only [u_α]
      rw [map_mul, map_pow, ← hu_l l]
      calc resW h_α ^ (k_α - k_l l) * (z'_α l * resW h_α ^ k_l l)
          = (resW h_α ^ (k_α - k_l l) * resW h_α ^ k_l l) * z'_α l := by ring
        _ = resW h_α ^ k_α * z'_α l := by rw [← pow_add, Nat.sub_add_cancel hle]
    -- Compute `algebraMap (𝓞 K) K (tanEval (u_α l) j)`.
    have hbf_α : Spec.map (New.Arakelov.dualFst R_α) ≫ New.Arakelov.algDualBase K R_α =
        specMap (algebraMap (𝓞 K) R_α) := by
      rw [New.Arakelov.algDualBase, New.Arakelov.intDualBase, New.Arakelov.dualFst, specMap,
        ← Spec.map_comp, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
      simp [New.Arakelov.dualMap]
    have hY_α_U (j : P.Φ s) :
        LandsIn (New.Arakelov.dualRestrict (algebraMap (𝓞 K) R_α)
          (rfl : _ = New.Arakelov.algDualBase K R_α) (Y j)).left U_α := by
      refine (New.isSqZeroExt_fstHom (R := R_α) (M := R_α)).landsIn_of_comp ?_
      rw [(New.Arakelov.isInfinitesimal_dualRestrict _ _ (hY_int j)).map_comp_left]
      rw [← New.Arakelov.comp_zeroSection, hbf_α, New.Arakelov.comp_zeroSection]
      exact h0_α_U
    have hu_tan (l j : P.Φ s) :
        algebraMap (𝓞 K) K (tanEval (u_α l) j) =
          algebraMap (𝓞 K) K (f α ^ (n_α * k_α + r_α)) * M_α l j := by
      let Y_α := New.Arakelov.dualRestrict (algebraMap (𝓞 K) R_α)
        (rfl : _ = New.Arakelov.algDualBase K R_α) (Y j)
      have hY_α_W₁ : LandsIn Y_α.left W₁ := (hY_α_U j).mono hU_le_W₁
      have hY_α_V : LandsIn Y_α.left (V_cov α) := (hY_α_U j).mono hU_le_V
      let evU : Γ(A.left, U_α) →+* TrivSqZeroExt R_α R_α :=
        (PointFn.evalSection Y_α.left (hY_α_U j)).hom
      have hevU_eq (s_u : Γ(A.left, U_α)) : evU s_u = PointFn.ofSection s_u _ Y_α.left :=
        (PointFn.ofSection_eq (hY_α_U j) s_u).symm
      have hevW (b : B) : evU (resW b) = PointFn.ofSection b _ Y_α.left := by
        rw [hevU_eq]; exact PointFn.ofSection_map (s := b) (homOfLE hU_le_W₁).op (hY_α_U j)
      have hevV (s_v : Γ(A.left, V_cov α)) : evU (resV s_v) = PointFn.ofSection s_v _ Y_α.left := by
        rw [hevU_eq]; exact PointFn.ofSection_map (s := s_v) (homOfLE hU_le_V).op (hY_α_U j)
      have hevW_dual (b : B) :
          PointFn.ofSection b (CommRingCat.of (TrivSqZeroExt R_α R_α)) Y_α.left =
            New.Arakelov.dualMap (algebraMap (𝓞 K) R_α)
              (PointFn.ofSection b (CommRingCat.of (TrivSqZeroExt (𝓞 K) (𝓞 K))) (Y j).left) := by
        exact PointFn.isRegularOn_ofSection b
          (CommRingCat.ofHom (New.Arakelov.dualMap (algebraMap (𝓞 K) R_α))) (Y j).left (hY_W₁ j)
      have hbase_Y_α : Y_α.left ≫ A.hom = Spec.map (CommRingCat.ofHom
          ((TrivSqZeroExt.inlHom R_α R_α).comp (algebraMap (𝓞 K) R_α))) := by
        rw [show Y_α.left ≫ A.hom = New.Arakelov.algDualBase K R_α from Over.w Y_α,
          New.Arakelov.algDualBase, New.Arakelov.intDualBase, ← Spec.map_comp,
          ← CommRingCat.ofHom_comp]
        congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r; ext <;> simp [New.Arakelov.dualMap]
      have hι_Y_α (r : 𝓞 K) :
          PointFn.ofSection (ι_base r) (CommRingCat.of (TrivSqZeroExt R_α R_α)) Y_α.left =
            TrivSqZeroExt.inl (algebraMap (𝓞 K) R_α r) :=
        hι_eval r Y_α.left hbase_Y_α hY_α_W₁
      have hred_Y_α : Spec.map (New.Arakelov.dualFst R_α) ≫ Y_α.left = zero_α := by
        rw [(New.Arakelov.isInfinitesimal_dualRestrict _ _ (hY_int j)).map_comp_left]
        rw [← New.Arakelov.comp_zeroSection, hbf_α, New.Arakelov.comp_zeroSection]
      have hh_fst : (PointFn.ofSection h_α (CommRingCat.of (TrivSqZeroExt R_α R_α)) Y_α.left).fst =
          algebraMap (𝓞 K) R_α (f α ^ n_α) := by
        have h1 := PointFn.isRegularOn_ofSection h_α (New.Arakelov.dualFst R_α) Y_α.left hY_α_W₁
        rw [hred_Y_α] at h1
        dsimp only [zero_α] at h1
        rw [← New.Arakelov.comp_zeroSection,
          PointFn.isRegularOn_ofSection h_α (CommRingCat.ofHom (algebraMap (𝓞 K) R_α)) zeroR h0_W₁,
          hh_π] at h1
        exact h1.symm
      have hz_fst : (PointFn.ofSection (z_cov α l) (CommRingCat.of (TrivSqZeroExt R_α R_α)) Y_α.left).fst =
          c_l l := by
        have h1 := PointFn.isRegularOn_ofSection (z_cov α l) (New.Arakelov.dualFst R_α) Y_α.left hY_α_V
        rw [hred_Y_α] at h1
        exact h1.symm
      have h0_dual_snd : (PointFn.ofSection (z_cov α l) (CommRingCat.of (TrivSqZeroExt R_α R_α))
          (0 : Over.mk (New.Arakelov.algDualBase K R_α) ⟶ A).left).snd = 0 := by
        have hcomp : New.Arakelov.algDualBase K R_α =
            specMap (TrivSqZeroExt.inlHom R_α R_α) ≫ specMap (algebraMap (𝓞 K) R_α) := by
          rw [New.Arakelov.algDualBase, New.Arakelov.intDualBase, specMap, specMap, ← Spec.map_comp,
            ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
          congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r; ext <;> simp [New.Arakelov.dualMap]
        rw [← New.Arakelov.comp_zeroSection, hcomp, Category.assoc, New.Arakelov.comp_zeroSection,
          PointFn.isRegularOn_ofSection (z_cov α l) (CommRingCat.ofHom (TrivSqZeroExt.inlHom R_α R_α))
            zero_α (h0_cov α)]
        simp
      have hz'_fst : (evU (z'_α l)).fst = 0 := by
        dsimp only [z'_α]
        rw [map_sub, map_mul, hevW, hevW, hevV, hι_Y_α, hι_Y_α, TrivSqZeroExt.fst_sub,
          TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inl, hz_fst, ha_α l, sub_self]
      have hz'_snd : (evU (z'_α l)).snd =
          algebraMap (𝓞 K) R_α (f α ^ r_α) * (New.tangentCoords (z_cov α) Y_α l).snd := by
        dsimp only [z'_α]
        rw [map_sub, map_mul, hevW, hevW, hevV, hι_Y_α, hι_Y_α, TrivSqZeroExt.snd_sub,
          TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inl,
          sub_zero]
        simp only [smul_eq_mul, op_smul_eq_mul, zero_mul, add_zero, New.tangentCoords,
          TrivSqZeroExt.snd_sub, h0_dual_snd, sub_zero]
      have h_eq := congrArg (fun x ↦ (evU x).snd) (hu_α l)
      rw [hevW (u_α l), hevW_dual, New.Arakelov.snd_dualMap, evU.map_mul, evU.map_pow, hevW h_α,
        TrivSqZeroExt.snd_mul, hz'_fst, hz'_snd, TrivSqZeroExt.fst_pow, hh_fst] at h_eq
      simp only [smul_eq_mul, op_smul_eq_mul, mul_zero, add_zero] at h_eq
      have hρ_alg (x : 𝓞 K) : ρ_α (algebraMap (𝓞 K) R_α x) = algebraMap (𝓞 K) K x :=
        RingHom.congr_fun hρ_comp x
      have hM_val : ρ_α ((New.tangentCoords (z_cov α) Y_α l).snd) = M_α l j :=
        hM_eval j (Y j) (hY_int j) (hY_coords j) l
      have hρ := congrArg ρ_α h_eq
      rw [hρ_alg, ρ_α.map_mul, ρ_α.map_mul, ρ_α.map_pow, hρ_alg, hρ_alg, hM_val] at hρ
      rw [hρ, pow_add, pow_mul, map_mul, map_pow, map_pow, map_pow, map_pow, mul_assoc]
    -- Clear denominators of `M_α_inv` by `f α ^ L_α`.
    have hinv_clear (p : P.Φ s × P.Φ s) :
        ∃ (n : ℕ) (a : 𝓞 K), algebraMap (𝓞 K) K (f α) ^ n * M_α_inv p.1 p.2 = algebraMap (𝓞 K) K a := by
      obtain ⟨n, a, ha⟩ := hM_inv_mem p.1 p.2
      exact ⟨n, a, ha.symm⟩
    let L_ij (p : P.Φ s × P.Φ s) : ℕ := (hinv_clear p).choose
    let a_inv (p : P.Φ s × P.Φ s) : 𝓞 K := (hinv_clear p).choose_spec.choose
    have ha_inv (p : P.Φ s × P.Φ s) :
        algebraMap (𝓞 K) K (f α) ^ L_ij p * M_α_inv p.1 p.2 = algebraMap (𝓞 K) K (a_inv p) :=
      (hinv_clear p).choose_spec.choose_spec
    let L_α : ℕ := Finset.univ.sup L_ij
    let N_α (i l : P.Φ s) : 𝓞 K := f α ^ (L_α - L_ij (i, l)) * a_inv (i, l)
    have hN_α (i l : P.Φ s) :
        algebraMap (𝓞 K) K (N_α i l) = algebraMap (𝓞 K) K (f α ^ L_α) * M_α_inv i l := by
      have hle : L_ij (i, l) ≤ L_α := Finset.le_sup (Finset.mem_univ (i, l))
      dsimp only [N_α]
      rw [map_mul, ← ha_inv (i, l), map_pow, map_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    let w_α (i : P.Φ s) : B := ∑ l : P.Φ s, ι_base (N_α i l) * u_α l
    refine ⟨h_α, n_α, n_α * k_α + r_α + L_α, w_α, (hπ_eq h_α).trans hh_π, hh_le,
      fun i j ↦ ?_, M_α, M_α_inv, hM_mul, hM_inv, hM_mem, hM_inv_mem, fun j i ↦
        hM_eval j (Y j) (hY_int j) (hY_coords j) i⟩
    apply IsFractionRing.injective (𝓞 K) K
    dsimp only [w_α]
    rw [htanEval_sum, map_sum]
    have hterm (l : P.Φ s) :
        algebraMap (𝓞 K) K (tanEval (ι_base (N_α i l) * u_α l) j) =
          algebraMap (𝓞 K) K (f α ^ (n_α * k_α + r_α + L_α)) * (M_α_inv i l * M_α l j) := by
      rw [htanEval_base_mul, map_mul, hN_α i l, hu_tan l j]
      rw [pow_add (f α) (n_α * k_α + r_α) L_α, map_mul]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hprod : (∑ l : P.Φ s, M_α_inv i l * M_α l j) = if i = j then 1 else 0 := by
      have h := congrFun (congrFun hM_inv i) j
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    rw [hprod, map_mul]
    by_cases hij : i = j <;> simp [hij]
  choose h_α n_α P_α w_α hh_π hh_le hw_tan hM_pack using hpiece
  -- Step 5: Glue `w_α` using a partition of unity into `z_glob : P.Φ s → B` with `tanEval (z_glob i) j = δ_{ij}`.
  let P_max : ℕ := Finset.univ.sup P_α
  obtain ⟨c_pu, hc_pu⟩ := exists_partition_of_unity (ideal_span_pow_eq_top hf_span P_max)
  let z_glob (i : P.Φ s) : B :=
    ∑ α : Fin m, ι_base (c_pu α * f α ^ (P_max - P_α α)) * w_α α i
  have hz_glob_tan (i j : P.Φ s) : tanEval (z_glob i) j = if i = j then 1 else 0 := by
    dsimp only [z_glob]
    rw [htanEval_sum]
    have hterm (α : Fin m) :
        tanEval (ι_base (c_pu α * f α ^ (P_max - P_α α)) * w_α α i) j =
          (c_pu α * f α ^ P_max) * (if i = j then 1 else 0) := by
      have hle : P_α α ≤ P_max := Finset.le_sup (Finset.mem_univ α)
      rw [htanEval_base_mul, hw_tan α i j]
      calc c_pu α * f α ^ (P_max - P_α α) * (f α ^ P_α α * if i = j then 1 else 0)
          = c_pu α * (f α ^ (P_max - P_α α) * f α ^ P_α α) * (if i = j then 1 else 0) := by ring
        _ = (c_pu α * f α ^ P_max) * (if i = j then 1 else 0) := by rw [← pow_add, Nat.sub_add_cancel hle]
    simp_rw [hterm, ← Finset.sum_mul, hc_pu, one_mul]
  -- Step 6: On each `U_α = A.left.basicOpen (h_α α) ≤ V_cov α`, apply `isEtaleChart_of_jacobian_isUnit`
  -- to see `z_glob` is étale on `A.left.basicOpen J_α.det` containing `0_α`.
  have hpiece_etale (α : Fin m) :
      ∃ (U'_α : A.left.Opens) (hU'_le : U'_α ≤ W₁),
        LandsIn (0 : Over.mk (specMap (algebraMap (𝓞 K) (Localization.Away (f α)))) ⟶ A).left U'_α ∧
        IsEtaleChart A.hom U'_α (fun i ↦ A.left.presheaf.map (homOfLE hU'_le).op (z_glob i)) := by
    let U_α : A.left.Opens := A.left.basicOpen (h_α α)
    have hU_le_W₁ : U_α ≤ W₁ := A.left.basicOpen_le (h_α α)
    have hU_le_V : U_α ≤ V_cov α := hh_le α
    have hU_aff : IsAffineOpen U_α := hW₁.basicOpen (h_α α)
    let w_loc : P.Φ s → Γ(A.left, U_α) := fun i ↦ A.left.presheaf.map (homOfLE hU_le_V).op (z_cov α i)
    let z_loc : P.Φ s → Γ(A.left, U_α) := fun i ↦ A.left.presheaf.map (homOfLE hU_le_W₁).op (z_glob i)
    have hw_loc : IsEtaleChart A.hom U_α w_loc := (hz_cov α).mono hU_le_V
    obtain ⟨J_α, hJ_tay, hJ_et⟩ := isEtaleChart_of_jacobian_isUnit hU_aff hw_loc z_loc
    let U'_α : A.left.Opens := A.left.basicOpen J_α.det
    have hU'_le_U : U'_α ≤ U_α := A.left.basicOpen_le J_α.det
    have hU'_le_W₁ : U'_α ≤ W₁ := hU'_le_U.trans hU_le_W₁
    refine ⟨U'_α, hU'_le_W₁, ?_, ?_⟩
    · -- Show `J_α.det` is a unit at `0_α`!
      let R_α := Localization.Away (f α)
      let hrK : IsUnit (algebraMap (𝓞 K) K (f α)) :=
        IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 (hf_ne α))
      let ρ_α : R_α →+* K := IsLocalization.Away.lift (S := R_α) (f α) hrK
      have hρ_comp : ρ_α.comp (algebraMap (𝓞 K) R_α) = algebraMap (𝓞 K) K :=
        IsLocalization.Away.lift_comp (f α) hrK
      have hρ_inj : Function.Injective ρ_α :=
        New.Arakelov.injective_of_comp_algebraMap (Submonoid.powers (f α)) ρ_α
          (by rw [hρ_comp]; exact IsFractionRing.injective (𝓞 K) K)
      let zero_α : Spec (CommRingCat.of R_α) ⟶ A.left :=
        (0 : Over.mk (specMap (algebraMap (𝓞 K) R_α)) ⟶ A).left
      have h0_α_W₁ : LandsIn zero_α W₁ := by
        dsimp only [zero_α]; rw [← New.Arakelov.comp_zeroSection]; exact h0_W₁.comp _
      have h0_α_U : LandsIn zero_α U_α := by
        refine (PointFn.landsIn_basicOpen h0_α_W₁ (h_α α)).2 ?_
        dsimp only [zero_α]
        rw [← New.Arakelov.comp_zeroSection,
          PointFn.isRegularOn_ofSection (h_α α) (CommRingCat.ofHom (algebraMap (𝓞 K) R_α)) zeroR h0_W₁,
          ← hπ_eq, hh_π α, map_pow]
        exact (IsLocalization.Away.algebraMap_isUnit (f α)).pow (n_α α)
      refine (PointFn.landsIn_basicOpen h0_α_U J_α.det).2 ?_
      obtain ⟨M_α, M_α_inv, hM_mul, hM_inv, hM_mem, -, hM_eval⟩ := hM_pack α
      let J0 : Matrix (P.Φ s) (P.Φ s) R_α :=
        Matrix.of fun i l ↦ PointFn.ofSection (J_α i l) (CommRingCat.of R_α) zero_α
      have hJ0_det : PointFn.ofSection J_α.det (CommRingCat.of R_α) zero_α = J0.det := by
        let ev0 : Γ(A.left, U_α) →+* R_α := (PointFn.evalSection zero_α h0_α_U).hom
        have hev0 (s_u : Γ(A.left, U_α)) : ev0 s_u = PointFn.ofSection s_u (CommRingCat.of R_α) zero_α :=
          (PointFn.ofSection_eq h0_α_U s_u).symm
        have hmat : J0 = J_α.map ev0 := by apply Matrix.ext; intro i l; exact (hev0 (J_α i l)).symm
        rw [hmat, ← hev0 J_α.det]
        exact RingHom.map_det ev0 J_α
      have hJ0_mul : J0.map ρ_α * M_α = 1 := by
        apply Matrix.ext; intro i j
        let Y_α := New.Arakelov.dualRestrict (algebraMap (𝓞 K) R_α)
          (rfl : _ = New.Arakelov.algDualBase K R_α) (Y j)
        let Z_α : Over.mk (New.Arakelov.algDualBase K R_α) ⟶ A := 0
        have hred_eq : Spec.map (New.Arakelov.dualFst R_α) ≫ Z_α.left =
            Spec.map (New.Arakelov.dualFst R_α) ≫ Y_α.left := by
          rw [(New.Arakelov.isInfinitesimal_dualRestrict _ _ (hY_int j)).map_comp_left]
          have h0_red : IsInfinitesimal (New.Arakelov.dualFst R_α) Z_α := by
            simp [IsInfinitesimal, Z_α]
          exact h0_red.map_comp_left
        have hbf : Spec.map (New.Arakelov.dualFst R_α) ≫ New.Arakelov.algDualBase K R_α =
            specMap (algebraMap (𝓞 K) R_α) := by
          rw [New.Arakelov.algDualBase, New.Arakelov.intDualBase, New.Arakelov.dualFst, specMap,
            ← Spec.map_comp, ← Spec.map_comp]
          congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
          simp [New.Arakelov.dualMap]
        have hZ_red_U : LandsIn (Spec.map (New.Arakelov.dualFst R_α) ≫ Z_α.left) U_α := by
          have h0_red : IsInfinitesimal (New.Arakelov.dualFst R_α) Z_α := by simp [IsInfinitesimal, Z_α]
          rw [h0_red.map_comp_left, ← New.Arakelov.comp_zeroSection, hbf, New.Arakelov.comp_zeroSection]
          exact h0_α_U
        have hZ_U : LandsIn Z_α.left U_α :=
          (New.isSqZeroExt_fstHom (R := R_α) (M := R_α)).landsIn_of_comp hZ_red_U
        have hY_U : LandsIn Y_α.left U_α :=
          (New.isSqZeroExt_fstHom (R := R_α) (M := R_α)).landsIn_of_comp (hred_eq ▸ hZ_red_U)
        have hcomp_inl : Z_α.left = specMap (TrivSqZeroExt.inlHom R_α R_α) ≫ zero_α := by
          have hcomp : New.Arakelov.algDualBase K R_α =
              specMap (TrivSqZeroExt.inlHom R_α R_α) ≫ specMap (algebraMap (𝓞 K) R_α) := by
            rw [New.Arakelov.algDualBase, New.Arakelov.intDualBase, specMap, specMap, ← Spec.map_comp,
              ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
            congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r; ext <;> simp [New.Arakelov.dualMap]
          change (0 : Over.mk (New.Arakelov.algDualBase K R_α) ⟶ A).left = _
          rw [← New.Arakelov.comp_zeroSection, hcomp, Category.assoc, New.Arakelov.comp_zeroSection]
        have htay := congrArg TrivSqZeroExt.snd
          (hJ_tay (ψ := New.Arakelov.dualFst R_α) (Over.homMk Z_α.left (Over.w Z_α))
            (Over.homMk Y_α.left (Over.w Y_α)) hred_eq hZ_red_U i)
        simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_sum] at htay
        have hZ_z_snd : (PointFn.ofSection (z_loc i) _ Z_α.left).snd = 0 := by
          rw [hcomp_inl, PointFn.isRegularOn_ofSection (z_loc i)
            (CommRingCat.ofHom (TrivSqZeroExt.inlHom R_α R_α)) zero_α h0_α_U]
          simp
        have hY_z_snd : (PointFn.ofSection (z_loc i) _ Y_α.left).snd =
            algebraMap (𝓞 K) R_α (if i = j then 1 else 0) := by
          rw [PointFn.ofSection_map (s := z_glob i) (homOfLE hU_le_W₁).op hY_U]
          change (PointFn.ofSection (z_glob i) _
            (Spec.map (CommRingCat.ofHom (New.Arakelov.dualMap (algebraMap (𝓞 K) R_α))) ≫ (Y j).left)).snd = _
          rw [PointFn.isRegularOn_ofSection (z_glob i)
            (CommRingCat.ofHom (New.Arakelov.dualMap (algebraMap (𝓞 K) R_α))) (Y j).left (hY_W₁ j)]
          change (New.Arakelov.dualMap (algebraMap (𝓞 K) R_α)
            (PointFn.ofSection (z_glob i) _ (Y j).left)).snd = _
          rw [New.Arakelov.snd_dualMap]
          exact congrArg (algebraMap (𝓞 K) R_α) (hz_glob_tan i j)
        have hterm (l : P.Φ s) :
            (PointFn.ofSection (J_α i l) _ Z_α.left *
              (PointFn.ofSection (w_loc l) _ Y_α.left - PointFn.ofSection (w_loc l) _ Z_α.left)).snd =
            J0 i l * (New.tangentCoords (z_cov α) Y_α l).snd := by
          have hJ_Z : PointFn.ofSection (J_α i l) (CommRingCat.of (TrivSqZeroExt R_α R_α)) Z_α.left =
              TrivSqZeroExt.inl (J0 i l) := by
            rw [hcomp_inl, PointFn.isRegularOn_ofSection (J_α i l)
              (CommRingCat.ofHom (TrivSqZeroExt.inlHom R_α R_α)) zero_α h0_α_U]
            rfl
          rw [hJ_Z, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl]
          simp only [smul_eq_mul, op_smul_eq_mul, zero_mul, add_zero]
          congr 1
          rw [PointFn.ofSection_map (s := z_cov α l) (homOfLE hU_le_V).op hY_U,
            PointFn.ofSection_map (s := z_cov α l) (homOfLE hU_le_V).op hZ_U]
          rfl
        change (PointFn.ofSection (z_loc i) (CommRingCat.of (TrivSqZeroExt R_α R_α)) Y_α.left).snd -
            (PointFn.ofSection (z_loc i) (CommRingCat.of (TrivSqZeroExt R_α R_α)) Z_α.left).snd =
          ∑ l : P.Φ s, (PointFn.ofSection (J_α i l) (CommRingCat.of (TrivSqZeroExt R_α R_α)) Z_α.left *
            (PointFn.ofSection (w_loc l) (CommRingCat.of (TrivSqZeroExt R_α R_α)) Y_α.left -
              PointFn.ofSection (w_loc l) (CommRingCat.of (TrivSqZeroExt R_α R_α)) Z_α.left)).snd at htay
        rw [hZ_z_snd, hY_z_snd, sub_zero] at htay
        have htay' : algebraMap (𝓞 K) R_α (if i = j then 1 else 0) =
            ∑ l : P.Φ s, J0 i l * (New.tangentCoords (z_cov α) Y_α l).snd :=
          htay.trans (Finset.sum_congr rfl fun l _ ↦ hterm l)
        have hρ_alg (x : 𝓞 K) : ρ_α (algebraMap (𝓞 K) R_α x) = algebraMap (𝓞 K) K x :=
          RingHom.congr_fun hρ_comp x
        have hρ_eq := congrArg ρ_α htay'
        rw [hρ_alg, map_sum] at hρ_eq
        change (∑ l : P.Φ s, ρ_α (J0 i l) * M_α l j) = (1 : Matrix (P.Φ s) (P.Φ s) K) i j
        have hsum_eq : (∑ l : P.Φ s, ρ_α (J0 i l) * M_α l j) =
            ∑ l : P.Φ s, ρ_α (J0 i l * (New.tangentCoords (z_cov α) Y_α l).snd) :=
          Finset.sum_congr rfl fun l _ ↦ by rw [map_mul, hM_eval j l]
        have hgoal : (∑ l : P.Φ s, ρ_α (J0 i l) * M_α l j) = if i = j then 1 else 0 := by
          rw [hsum_eq, ← hρ_eq]
          by_cases hij : i = j <;> simp [hij]
        exact hgoal.trans (Matrix.one_apply (i := i) (j := j)).symm
      -- Pull back `M_α` into `Matrix (P.Φ s) (P.Φ s) R_α` to exhibit the inverse of `J0.det` in `R_α`!
      have hM_in_range (i l : P.Φ s) : ∃ r : R_α, ρ_α r = M_α i l := by
        have h := hM_mem i l
        rw [← SetLike.mem_coe, ← range_awayLift_eq_awaySubring (hf_ne α)] at h
        exact h
      choose M_R hM_R using hM_in_range
      let MR : Matrix (P.Φ s) (P.Φ s) R_α := Matrix.of M_R
      have hMR_map : MR.map ρ_α = M_α := by apply Matrix.ext; intro i l; exact hM_R i l
      have hdet_prod : J0.det * MR.det = 1 := by
        apply hρ_inj
        rw [map_mul, map_one, RingHom.map_det ρ_α J0, RingHom.map_det ρ_α MR, ← Matrix.det_mul]
        change (J0.map ρ_α * MR.map ρ_α).det = 1
        rw [hMR_map, hJ0_mul, Matrix.det_one]
      rw [hJ0_det]
      exact isUnit_iff_exists_inv.2 ⟨MR.det, hdet_prod⟩
    · -- Transport `hJ_et` along `presheaf.map_comp`!
      have hfun : (fun i ↦ A.left.presheaf.map (homOfLE hU'_le_W₁).op (z_glob i)) =
          fun i ↦ A.left.presheaf.map (homOfLE hU'_le_U).op (z_loc i) := by
        funext i
        dsimp only [z_loc]
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        rfl
      rw [hfun]
      exact hJ_et
  choose U'_α hU'_le h0_U' hU'_et using hpiece_etale
  -- Step 7: Let `E := ⨆ α, U'_α ≤ W₁`, shrink `W₁` to `V := A.left.basicOpen g ≤ E`, and conclude via `isEtaleChart_of_openCover`!
  let E : A.left.Opens := ⨆ α : Fin m, U'_α α
  have h0_E : LandsIn zeroR E := by
    intro q _
    have hq_ex : ∃ α : Fin m, f α ∉ q.asIdeal := by
      by_contra! hall
      exact q.isPrime.ne_top (by rwa [← top_le_iff, ← hf_span, Ideal.span_le, Set.range_subset_iff])
    obtain ⟨α, hα⟩ := hq_ex
    have hr := PrimeSpectrum.localization_away_comap_range (Localization.Away (f α)) (f α)
    obtain ⟨q', hq'⟩ := (eq_iff_iff.mp congr(q ∈ $hr)).mpr hα
    have hq_U' : zeroR q ∈ U'_α α := by
      have h1 : (specMap (algebraMap (𝓞 K) (Localization.Away (f α))) ≫ zeroR) q' ∈ U'_α α := by
        rw [New.Arakelov.comp_zeroSection]; exact h0_U' α trivial
      change zeroR (specMap (algebraMap (𝓞 K) (Localization.Away (f α))) q') ∈ U'_α α at h1
      have h2 : specMap (algebraMap (𝓞 K) (Localization.Away (f α))) q' = q := hq'
      rwa [h2] at h1
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨α, hq_U'⟩
  obtain ⟨g, -, hV_aff, hV_le_E, h0_V⟩ :=
    exists_basicOpen_le_of_isAffineOpen_landsIn_zero hW₁ h0_W₁ h0_E
  let V : A.left.Opens := A.left.basicOpen g
  have hV_le_W₁ : V ≤ W₁ := A.left.basicOpen_le g
  let z : P.Φ s → Γ(A.left, V) := fun i ↦ A.left.presheaf.map (homOfLE hV_le_W₁).op (z_glob i)
  refine ⟨V, z, hV_aff, hV_le_W₁.trans hW₁_le, ?_, h0_V⟩
  refine isEtaleChart_of_openCover z (fun α : Fin m ↦ V ⊓ U'_α α) (fun _ ↦ inf_le_left)
    (fun x hx ↦ by
      obtain ⟨α, hα⟩ := TopologicalSpace.Opens.mem_iSup.1 (hV_le_E hx)
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨α, hx, hα⟩)
    (fun α ↦ ?_)
  have hfun : (fun i ↦ A.left.presheaf.map (homOfLE (inf_le_left : V ⊓ U'_α α ≤ V)).op (z i)) =
      fun i ↦ A.left.presheaf.map (homOfLE (inf_le_right : V ⊓ U'_α α ≤ U'_α α)).op
        (A.left.presheaf.map (homOfLE (hU'_le α)).op (z_glob i)) := by
    funext i
    dsimp only [z]
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
    rfl
  rw [hfun]
  exact (hU'_et α).mono inf_le_right

/-- **Grand `M-CHART` + `M-TANGENT` + Unramified/Split Unit Jacobian Assembly on `ERH.canonicalCMStageOver`:**
from ONLY:
- a line chart index `i₀` containing the entire integral zero section (`h0_i₀`, matching Option (b)
  `ERH.canonicalCMStageOver_originIdx`), AND
- an affine open `W₀` containing the entire integral zero section (`hW₀`, `h0_W₀`),
on `G := ERH.canonicalCMStageOver P s K _` for ANY `K ≥ K₀`, unconditionally constructs:
1. **`C : ERH.JointStageChartData P s`** (ALL fields, on `ERH.canonicalCMStageOver P s K _`,
   NEVER re-selecting a stage!),
2. **`ERH.JointStageTangentData P s C`** (in fact ALL-PRIME integrality!), AND
3. **Unramified/split-prime unit Jacobian determinant:**
   `∀ p, ¬ (p : ℤ) ∣ NumberField.discr (P.E s) → ‖ιₚ (C.chartField.val (det (coeff_1 C.X₀)))‖ = 1`! -/
theorem exists_jointStageChartData_of_originIdx_and_affineOpen (P : Parameters k) (s : ℕ) :
    ∃ (K₀ : IntermediateField ℚ ℂ) (_ : NumberField K₀) (hK₀ : ERH.canonicalCMStageField P s ≤ K₀)
      (s_upper : P.Φ s → ℂ),
      (∀ τ : P.Φ s, s_upper τ ≠ 0) ∧
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (hK₀K : K₀ ≤ K),
        let G := ERH.canonicalCMStageOver P s K (hK₀.trans hK₀K)
        ∀ (i₀ : G.principal.chart)
          (_ : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left
            (G.principal.line.opens i₀))
          (W₀ : G.principal.group.left.Opens) (_ : IsAffineOpen W₀)
          (_ : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left W₀),
          ∃ C : ERH.JointStageChartData P s,
            C.chartField = K ∧
            C.s_upper = s_upper ∧
            ERH.JointStageTangentData P s C ∧
            (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ τ' : P.Φ s),
              ‖ιₚ (C.chartField.val (coeff (Finsupp.single τ' 1) (C.X₀ τ)))‖ ≤ 1) ∧
            (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
              ¬ (p : ℤ) ∣ NumberField.discr (P.E s) →
              ‖ιₚ (C.chartField.val (Matrix.of fun τ τ' : P.Φ s ↦
                coeff (Finsupp.single τ' 1) (C.X₀ τ)).det)‖ = 1) := by
  obtain ⟨K₀, _, hK₀, s_upper, hK₀_split, hs_upper, hK₀_rF, hstage⟩ :=
    exists_canonicalCMStageOver_free_lieLattice_and_eigenbasis P s
  refine ⟨K₀, inferInstance, hK₀, s_upper, hs_upper, fun K _ hK₀K ↦ ?_⟩
  intro G i₀ h0_i₀ W₀ hW₀ h0_W₀
  obtain ⟨V_e, z_e, t_e, b_lat, c_eig, ht_e, hc_eig_ne, hs_eq, hz_e, hder_e, hc_eig_iff⟩ :=
    hstage K hK₀K
  obtain ⟨V, z, hV, hV_le, hz, h0_V⟩ :=
    G.exists_global_affine_etale_originChart (fun a τ ↦ hK₀K (hK₀_split a τ))
      V_e z_e hz_e b_lat c_eig hc_eig_ne hc_eig_iff i₀ h0_i₀ W₀ hW₀ h0_W₀
  have hs_fun : s_upper = fun τ ↦ K.val (c_eig τ) * t_e τ := funext hs_eq
  obtain ⟨M_tan, hM_det_ne, hM_deriv, hM_det_norm⟩ :=
    G.exists_integral_tangentMatrix_of_free_lieLattice (fun a τ ↦ hK₀K (hK₀_split a τ))
      V_e z_e t_e ht_e hz_e hder_e b_lat c_eig hc_eig_ne hc_eig_iff V z hz h0_V
  have h_tan (τ j : P.Φ s) :
      deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
        (G.chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 ∈ K := by
    rw [hs_fun, hM_deriv τ j]
    exact (algebraMap (𝓞 K) K (M_tan j τ)).2
  have h_rF_K (ρ : InfinitePlace k) : P.hostEmb ρ P.rF ∈ K := hK₀K (hK₀_rF ρ)
  obtain ⟨U₀, X₀, hU₀_one, hU₀_reads, hX₀, hX₀_reads, hX₀_lin_eq⟩ :=
    G.exists_descended_U₀_and_X₀_of_firstOrderTangent s_upper i₀ hV hV_le z hz (h0_V.comp _)
      h_tan h_rF_K
  have hX₀_coeff (τ τ' : P.Φ s) :
      coeff (Finsupp.single τ' 1) (X₀ τ) = algebraMap (𝓞 K) K (M_tan τ τ') := by
    apply K.val.injective
    change K.val (coeff (Finsupp.single τ' 1) (X₀ τ)) = K.val (algebraMap (𝓞 K) K (M_tan τ τ'))
    rw [hX₀_lin_eq τ τ', hs_fun, hM_deriv τ' τ]
  have hX_mat : (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)) =
      M_tan.map (algebraMap (𝓞 K) K) := by
    apply Matrix.ext; intro τ τ'; exact hX₀_coeff τ τ'
  have hX_det_eq : (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det =
      algebraMap (𝓞 K) K M_tan.det := by
    rw [hX_mat]
    exact (RingHom.map_det (algebraMap (𝓞 K) K) M_tan).symm
  have hX_lin : IsUnit (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det := by
    rw [hX_det_eq]
    exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 hM_det_ne)
  let C : ERH.JointStageChartData P s :=
    { chartField := K
      chartField_nf := inferInstance
      le_chartField := hK₀.trans hK₀K
      s_upper := s_upper
      hs_upper := hs_upper
      i₀ := i₀
      V := V
      hV := hV
      hV_le := hV_le
      z := z
      hz := hz
      h0_V := h0_V
      U₀ := U₀
      hU₀_one := hU₀_one
      hU₀_reads := hU₀_reads
      X₀ := X₀
      hX₀ := hX₀
      hX_lin := hX_lin
      hX₀_reads := hX₀_reads }
  have hall_int (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ τ' : P.Φ s) :
      ‖ιₚ (C.chartField.val (coeff (Finsupp.single τ' 1) (C.X₀ τ)))‖ ≤ 1 := by
    change ‖ιₚ (K.val (coeff (Finsupp.single τ' 1) (X₀ τ)))‖ ≤ 1
    rw [hX₀_coeff τ τ']
    exact New.norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom) (M_tan τ τ')
  refine ⟨C, rfl, rfl, ⟨fun p _ _ _ τ τ' ↦ hall_int p τ τ'⟩, hall_int, fun p _ _ hdiscr ↦ ?_⟩
  change ‖ιₚ (K.val (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det)‖ = 1
  rw [hX_det_eq]
  exact hM_det_norm p hdiscr

/-- **Direct `ERH.JointStageRealization.exists_ofFactory` caller on `ERH.canonicalCMStageOver`:**
exercises `carbon-24`'s `ERH.JointStageRealization.exists_ofFactory` (`JointStageRealization.lean:455`)
directly on the `C : ERH.JointStageChartData P s` and `T : ERH.JointStageTangentData P s C`
constructed by `exists_jointStageChartData_of_originIdx_and_affineOpen`, leaving explicit residual
inputs `(i₀, h0_i₀)` (Option (b) `canonicalCMStageOver_originIdx`, landing from `carbon-27`),
`(W₀, hW₀, h0_W₀)` (affine neighborhood of the integral zero section), and
`L : ERH.JointStageSplitLevelData P s C` (`M-SPLIT-LEVEL`). -/
theorem exists_jointStageRealization_of_originIdx_and_affineOpen (P : Parameters k) (s : ℕ) :
    ∃ (K₀ : IntermediateField ℚ ℂ) (_ : NumberField K₀) (hK₀ : ERH.canonicalCMStageField P s ≤ K₀)
      (s_upper : P.Φ s → ℂ),
      (∀ τ : P.Φ s, s_upper τ ≠ 0) ∧
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (hK₀K : K₀ ≤ K),
        let G := ERH.canonicalCMStageOver P s K (hK₀.trans hK₀K)
        ∀ (i₀ : G.principal.chart)
          (_ : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left
            (G.principal.line.opens i₀))
          (W₀ : G.principal.group.left.Opens) (_ : IsAffineOpen W₀)
          (_ : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left W₀),
          ∃ C : ERH.JointStageChartData P s,
            C.chartField = K ∧
            C.s_upper = s_upper ∧
            ERH.JointStageTangentData P s C ∧
            (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
              ¬ (p : ℤ) ∣ NumberField.discr (P.E s) →
              ‖ιₚ (C.chartField.val (Matrix.of fun τ τ' : P.Φ s ↦
                coeff (Finsupp.single τ' 1) (C.X₀ τ)).det)‖ = 1) ∧
            (ERH.JointStageSplitLevelData P s C →
              ∃ R : ERH.JointStageRealization P s,
                R.chartField = K ∧
                R.model.a = C.principalScalar ∧
                R.model.s_upper = s_upper) := by
  obtain ⟨K₀, _, hK₀, s_upper, hs_upper, hbuild⟩ :=
    exists_jointStageChartData_of_originIdx_and_affineOpen P s
  refine ⟨K₀, inferInstance, hK₀, s_upper, hs_upper, fun K _ hK₀K i₀ h0_i₀ W₀ hW₀ h0_W₀ ↦ ?_⟩
  obtain ⟨C, hCK, hCs, hT, -, hdet⟩ := hbuild K hK₀K i₀ h0_i₀ W₀ hW₀ h0_W₀
  refine ⟨C, hCK, hCs, hT, hdet, fun hL ↦ ?_⟩
  obtain ⟨R, selection⟩ := ERH.JointStageRealization.exists_ofFactory C hT hL
  exact ⟨R, selection.chartField_eq.trans hCK, selection.readings.1, selection.readings.2.1.trans hCs⟩

/-- **Zero-chart-index `ERH.JointStageChartData` + `ERH.JointStageTangentData` + unramified/split
unit Jacobian determinant on `ERH.canonicalCMStageOver`:**
instantiates `carbon-27`'s unconditional `ERH.canonicalCMStageOver_originIdx` and
`ERH.canonicalCMStageOver_originIdx_landsIn` directly, leaving ONLY ONE bare affine open
`(W₀, hW₀, h0_W₀)` containing the integral zero section as the remaining geometric input for
ALL of `ERH.JointStageChartData P s` + `ERH.JointStageTangentData P s C`! -/
theorem exists_jointStageChartData_of_affineOpen (P : Parameters k) (s : ℕ) :
    ∃ (K₀ : IntermediateField ℚ ℂ) (_ : NumberField K₀) (hK₀ : ERH.canonicalCMStageField P s ≤ K₀)
      (s_upper : P.Φ s → ℂ),
      (∀ τ : P.Φ s, s_upper τ ≠ 0) ∧
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (hK₀K : K₀ ≤ K),
        let G := ERH.canonicalCMStageOver P s K (hK₀.trans hK₀K)
        ∀ (W₀ : G.principal.group.left.Opens) (_ : IsAffineOpen W₀)
          (_ : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left W₀),
          ∃ C : ERH.JointStageChartData P s,
            C.chartField = K ∧
            C.s_upper = s_upper ∧
            ERH.JointStageTangentData P s C ∧
            (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ τ' : P.Φ s),
              ‖ιₚ (C.chartField.val (coeff (Finsupp.single τ' 1) (C.X₀ τ)))‖ ≤ 1) ∧
            (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
              ¬ (p : ℤ) ∣ NumberField.discr (P.E s) →
              ‖ιₚ (C.chartField.val (Matrix.of fun τ τ' : P.Φ s ↦
                coeff (Finsupp.single τ' 1) (C.X₀ τ)).det)‖ = 1) := by
  obtain ⟨K₀, _, hK₀, s_upper, hs_upper, hbuild⟩ :=
    exists_jointStageChartData_of_originIdx_and_affineOpen P s
  exact ⟨K₀, inferInstance, hK₀, s_upper, hs_upper, fun K _ hK₀K W₀ hW₀ h0_W₀ ↦
    hbuild K hK₀K (ERH.canonicalCMStageOver_originIdx P s K (hK₀.trans hK₀K))
      (ERH.canonicalCMStageOver_originIdx_landsIn P s K (hK₀.trans hK₀K)) W₀ hW₀ h0_W₀⟩

/-- **Zero-chart-index direct `ERH.JointStageRealization.exists_ofFactory` caller on
`ERH.canonicalCMStageOver`:** instantiates `ERH.canonicalCMStageOver_originIdx` and
`ERH.canonicalCMStageOver_originIdx_landsIn` directly, leaving ONLY `(W₀, hW₀, h0_W₀)` (affine
neighborhood of the integral zero section) and `L : ERH.JointStageSplitLevelData P s C`
(`M-SPLIT-LEVEL`) as explicit residual premises! -/
theorem exists_jointStageRealization_of_affineOpen (P : Parameters k) (s : ℕ) :
    ∃ (K₀ : IntermediateField ℚ ℂ) (_ : NumberField K₀) (hK₀ : ERH.canonicalCMStageField P s ≤ K₀)
      (s_upper : P.Φ s → ℂ),
      (∀ τ : P.Φ s, s_upper τ ≠ 0) ∧
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (hK₀K : K₀ ≤ K),
        let G := ERH.canonicalCMStageOver P s K (hK₀.trans hK₀K)
        ∀ (W₀ : G.principal.group.left.Opens) (_ : IsAffineOpen W₀)
          (_ : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left W₀),
          ∃ C : ERH.JointStageChartData P s,
            C.chartField = K ∧
            C.s_upper = s_upper ∧
            ERH.JointStageTangentData P s C ∧
            (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
              ¬ (p : ℤ) ∣ NumberField.discr (P.E s) →
              ‖ιₚ (C.chartField.val (Matrix.of fun τ τ' : P.Φ s ↦
                coeff (Finsupp.single τ' 1) (C.X₀ τ)).det)‖ = 1) ∧
            (ERH.JointStageSplitLevelData P s C →
              ∃ R : ERH.JointStageRealization P s,
                R.chartField = K ∧
                R.model.a = C.principalScalar ∧
                R.model.s_upper = s_upper) := by
  obtain ⟨K₀, _, hK₀, s_upper, hs_upper, hbuild⟩ :=
    exists_jointStageRealization_of_originIdx_and_affineOpen P s
  exact ⟨K₀, inferInstance, hK₀, s_upper, hs_upper, fun K _ hK₀K W₀ hW₀ h0_W₀ ↦
    hbuild K hK₀K (ERH.canonicalCMStageOver_originIdx P s K (hK₀.trans hK₀K))
      (ERH.canonicalCMStageOver_originIdx_landsIn P s K (hK₀.trans hK₀K)) W₀ hW₀ h0_W₀⟩

end GlobalOriginEtaleChart

/-! ## §4. All-Prime 1D Column Primitivity & Affine Origin Neighborhood from `HasProjEmbedding` -/

section ProjectiveAffineOrigin

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **All-prime 1D column primitivity of the CM eigenbasis inside any global `𝓞 K`-Lie basis:**
for EVERY prime `p` (including ramified primes and `p = 2`!) and EVERY `τ : P.Φ s`, column `τ` of
`M_eig` (and therefore of `M_tan = A_int * M_eig` for any `A_int ∈ GL_g(𝓞 K)`) contains at least
one `p`-adic unit entry! Directly supplies `hprim` for `carbon-2` (`HasCMCartierBounds`) and
`carbon-5` (`HasPrimitiveJointAxesAt`). -/
theorem exists_norm_eigenToBasis_col_eq_one_all_primes {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : MarkedPrincipalCMStage P s K)
    (V_e : G.principal.group.left.Opens) (z_e : P.Φ s → Γ(G.principal.group.left, V_e))
    (b_lat : Module.Basis (P.Φ s) (𝓞 K) (New.Arakelov.lieLattice G.principal.group z_e))
    (c_eig : P.Φ s → K) (hc_eig_ne : ∀ τ, c_eig τ ≠ 0)
    (hc_eig_iff : ∀ (τ : P.Φ s) (x : K),
      Pi.single τ x ∈ New.Arakelov.lieLattice G.principal.group z_e ↔
        ∃ a : 𝓞 K, x = algebraMap (𝓞 K) K a * c_eig τ)
    (p : ℕ) [hp : Fact p.Prime] [PadicPlace p] (τ : P.Φ s) :
    let hc_mem (τ' : P.Φ s) : Pi.single τ' (c_eig τ') ∈ New.Arakelov.lieLattice G.principal.group z_e :=
      (hc_eig_iff τ' (c_eig τ')).2 ⟨1, by simp⟩
    let M_eig : Matrix (P.Φ s) (P.Φ s) (𝓞 K) :=
      Matrix.of fun i τ' ↦ b_lat.repr ⟨Pi.single τ' (c_eig τ'), hc_mem τ'⟩ i
    ∃ i : P.Φ s, ‖ιₚ (K.val (algebraMap (𝓞 K) K (M_eig i τ)))‖ = 1 := by
  classical
  intro hc_mem M_eig
  by_contra hall
  push Not at hall
  have hlt (i : P.Φ s) : ‖ιₚ (K.val (algebraMap (𝓞 K) K (M_eig i τ)))‖ < 1 :=
    lt_of_le_of_ne (New.norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom) (M_eig i τ)) (hall i)
  let 𝔓 : Ideal (𝓞 K) :=
    { carrier := {a : 𝓞 K | ‖ιₚ (K.val (algebraMap (𝓞 K) K a))‖ < 1}
      add_mem' := fun {a b} ha hb ↦ by
        change ‖ιₚ (K.val (algebraMap (𝓞 K) K (a + b)))‖ < 1
        rw [map_add, map_add, map_add]
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
      zero_mem' := by change ‖ιₚ (K.val (algebraMap (𝓞 K) K 0))‖ < 1; simp
      smul_mem' := fun r {a} ha ↦ by
        change ‖ιₚ (K.val (algebraMap (𝓞 K) K (r * a)))‖ < 1
        rw [map_mul, map_mul, map_mul, norm_mul]
        calc ‖ιₚ (K.val (algebraMap (𝓞 K) K r))‖ * ‖ιₚ (K.val (algebraMap (𝓞 K) K a))‖
            ≤ 1 * ‖ιₚ (K.val (algebraMap (𝓞 K) K a))‖ :=
              mul_le_mul_of_nonneg_right (New.norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom) r)
                (norm_nonneg _)
          _ < 1 := by simpa using ha }
  have h𝔓_ne_bot : 𝔓 ≠ ⊥ := by
    intro hbot
    have hp_mem : (p : 𝓞 K) ∈ 𝔓 := by
      change ‖ιₚ (K.val (algebraMap (𝓞 K) K (p : 𝓞 K)))‖ < 1
      have hcast : ιₚ (K.val (algebraMap (𝓞 K) K (p : 𝓞 K))) = (p : ℂ_[p]) := by simp
      rw [hcast]
      exact norm_p_lt_one (F := ℂ_[p])
    rw [hbot, Ideal.mem_bot] at hp_mem
    have hp0 : (p : ℂ) = 0 := by
      have := congrArg (fun a : 𝓞 K ↦ K.val (algebraMap (𝓞 K) K a)) hp_mem
      simpa using this
    exact hp.out.ne_zero (Nat.cast_eq_zero.1 hp0)
  have h𝔓_ne_top : 𝔓 ≠ ⊤ := by
    intro htop
    have h1 : (1 : 𝓞 K) ∈ 𝔓 := htop.symm ▸ trivial
    change ‖ιₚ (K.val (algebraMap (𝓞 K) K 1))‖ < 1 at h1
    simp at h1
  let J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K := (𝔓 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
  have hJ_ne : J ≠ 0 := by
    intro h0
    exact h𝔓_ne_bot (FractionalIdeal.coeIdeal_eq_zero.1 h0)
  have hnot_le : ¬ (J⁻¹ ≤ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) := by
    intro hle
    have hmul : (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≤ J := by
      calc (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
          = J⁻¹ * J := (inv_mul_cancel₀ hJ_ne).symm
        _ ≤ 1 * J := mul_le_mul_left hle J
        _ = J := one_mul J
    have h1_mem : (1 : K) ∈ (J : Submodule (𝓞 K) K) :=
      hmul ((FractionalIdeal.mem_one_iff (nonZeroDivisors (𝓞 K))).2 ⟨1, map_one _⟩)
    obtain ⟨a, ha𝔓, ha1⟩ := (FractionalIdeal.mem_coeIdeal _).1 h1_mem
    have ha_eq : a = 1 := IsFractionRing.injective (𝓞 K) K (ha1.trans (map_one _).symm)
    exact h𝔓_ne_top (Ideal.eq_top_of_isUnit_mem 𝔓 (ha_eq ▸ ha𝔓) isUnit_one)
  obtain ⟨y, hy_inv, hy_not_one⟩ : ∃ y : K, y ∈ J⁻¹ ∧ y ∉ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    by_contra! hall_le
    exact hnot_le fun x hx ↦ hall_le x hx
  have hr_ex (i : P.Φ s) : ∃ r : 𝓞 K, algebraMap (𝓞 K) K r = y * algebraMap (𝓞 K) K (M_eig i τ) := by
    have hmem_mul : y * algebraMap (𝓞 K) K (M_eig i τ) ∈ (J⁻¹ * J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
      FractionalIdeal.mul_mem_mul hy_inv ((FractionalIdeal.mem_coeIdeal _).2 ⟨M_eig i τ, hlt i, rfl⟩)
    rw [inv_mul_cancel₀ hJ_ne, FractionalIdeal.mem_one_iff] at hmem_mul
    exact hmem_mul
  choose r hr using hr_ex
  have hmem_lat : Pi.single τ (y * c_eig τ) ∈ New.Arakelov.lieLattice G.principal.group z_e := by
    have hsum : (∑ i : P.Φ s, r i • (b_lat i : New.Arakelov.lieLattice G.principal.group z_e)).1 =
        Pi.single τ (y * c_eig τ) := by
      have hrepr : ∑ i : P.Φ s, M_eig i τ • (b_lat i : New.Arakelov.lieLattice G.principal.group z_e) =
          ⟨Pi.single τ (c_eig τ), hc_mem τ⟩ := b_lat.sum_repr _
      have hval := congrArg Subtype.val hrepr
      funext j
      have hj := congrFun hval j
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        Algebra.smul_def] at hj ⊢
      calc ∑ i : P.Φ s, algebraMap (𝓞 K) K (r i) * (b_lat i).1 j
          = ∑ i : P.Φ s, y * (algebraMap (𝓞 K) K (M_eig i τ) * (b_lat i).1 j) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hr i, mul_assoc]
        _ = y * ∑ i : P.Φ s, algebraMap (𝓞 K) K (M_eig i τ) * (b_lat i).1 j := (Finset.mul_sum ..).symm
        _ = y * (Pi.single τ (c_eig τ) : P.Φ s → K) j := by rw [hj]
        _ = (Pi.single τ (y * c_eig τ) : P.Φ s → K) j := by
          by_cases h : j = τ <;> simp [h]
    rw [← hsum]
    exact (∑ i : P.Φ s, r i • (b_lat i : New.Arakelov.lieLattice G.principal.group z_e)).2
  obtain ⟨a, ha⟩ := (hc_eig_iff τ (y * c_eig τ)).1 hmem_lat
  have hy_eq : y = algebraMap (𝓞 K) K a := mul_right_cancel₀ (hc_eig_ne τ) ha
  exact hy_not_one ((FractionalIdeal.mem_one_iff (nonZeroDivisors (𝓞 K))).2 ⟨a, hy_eq.symm⟩)

/-- **Every line bundle on `Spec (𝓞 K)` becomes trivial after a finite field extension `K' ≥ K`:**
for any number field `K ⊆ ℂ` and any `M : LineBundle (Spec (CommRingCat.of (𝓞 K))) J`, there is a
finite extension `K' ≥ K` over which `M.pull (specMap (ringOfIntegersIncl hKK'))` admits a global
frame `r` (equivalently `picClass = 0`). -/
theorem exists_overfield_isFrame_lineBundle_spec {K : IntermediateField ℚ ℂ} [NumberField K]
    {J : Type} (M : LineBundle (Spec (CommRingCat.of (𝓞 K))) J) :
    ∃ (K' : IntermediateField ℚ ℂ) (_ : NumberField K') (hKK' : K ≤ K')
      (r : J → PointFn (Spec (CommRingCat.of (𝓞 K')))),
      (M.pull (specMap (ringOfIntegersIncl hKK'))).IsFrame r := by
  classical
  -- Step 1: Cover `Spec (𝓞 K)` by finitely many `D(g α)` landing in `M.opens (j α)`.
  have hpt : ∀ q : PrimeSpectrum (𝓞 K), ∃ (g : 𝓞 K) (j : J), g ∉ q.asIdeal ∧
      LandsIn (specMap (algebraMap (𝓞 K) (Localization.Away g))) (M.opens j) := by
    intro q
    have hq_top : q ∈ (⊤ : (Spec (CommRingCat.of (𝓞 K))).Opens) := trivial
    have hq_i : q ∈ ⨆ j : J, M.opens j := M.cover.symm ▸ hq_top
    obtain ⟨j, hqj⟩ := TopologicalSpace.Opens.mem_iSup.1 hq_i
    obtain ⟨_, ⟨g, rfl⟩, hgq, hgU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hqj (M.opens j).isOpen
    refine ⟨g, j, hgq, fun p _ ↦ ?_⟩
    refine hgU ?_
    change g ∉ (specMap (algebraMap (𝓞 K) (Localization.Away g)) p).asIdeal
    intro hgp
    exact p.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ hgp (IsLocalization.Away.algebraMap_isUnit g))
  choose g_pt j_pt hg_notMem hland_pt using hpt
  have hspan_all : Ideal.span (Set.range g_pt) = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    exact hg_notMem ⟨P, hP.isPrime⟩ (hle (Ideal.subset_span ⟨_, rfl⟩))
  obtain ⟨T, hT_sub, h1_mem⟩ :=
    Submodule.mem_span_finite_of_mem_span ((Ideal.eq_top_iff_one _).1 hspan_all)
  choose q_of hq_of using fun y : T ↦ hT_sub y.2
  let eqvT : Fin T.card ≃ T := (Finset.equivFin T).symm
  let g : Fin T.card → 𝓞 K := fun α ↦ g_pt (q_of (eqvT α))
  let j_cov : Fin T.card → J := fun α ↦ j_pt (q_of (eqvT α))
  have hg_span : Ideal.span (Set.range g) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    refine Ideal.span_mono ?_ h1_mem
    intro y hy
    refine ⟨eqvT.symm ⟨y, hy⟩, ?_⟩
    simp only [g, Equiv.apply_symm_apply]
    exact hq_of ⟨y, hy⟩
  have hg_ne (α : Fin T.card) : g α ≠ 0 := fun h0 ↦
    hg_notMem (q_of (eqvT α)) (by rw [show g_pt (q_of (eqvT α)) = 0 from h0]; exact zero_mem _)
  have hg_land (α : Fin T.card) :
      LandsIn (specMap (algebraMap (𝓞 K) (Localization.Away (g α)))) (M.opens (j_cov α)) :=
    hland_pt (q_of (eqvT α))
  -- Step 2: Build the fractional-ideal submodule `L_M ⊆ K` of global rational frames of `M`.
  let ηK : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (𝓞 K)) :=
    specMap (algebraMap (𝓞 K) K)
  obtain ⟨i₀, hi₀⟩ := M.exists_landsIn ηK
  have hg_K (α : Fin T.card) : LandsIn ηK (M.opens (j_cov α)) := by
    let hrK : IsUnit (algebraMap (𝓞 K) K (g α)) :=
      IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 (hg_ne α))
    let ρ_α : Localization.Away (g α) →+* K := IsLocalization.Away.lift (g α) hrK
    have hcomp : specMap ρ_α ≫ specMap (algebraMap (𝓞 K) (Localization.Away (g α))) = ηK := by
      rw [specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, IsLocalization.Away.lift_comp]
    rw [← hcomp]
    exact (hg_land α).comp _
  let u (α : Fin T.card) : K := M.transition (j_cov α) i₀ (CommRingCat.of K) ηK
  have hu_ne (α : Fin T.card) : u α ≠ 0 := (M.isUnit_transition (hg_K α) hi₀).ne_zero
  have hu_ratio (α β : Fin T.card) :
      u α / u β ∈ awaySubring (𝓞 K) K (g α * g β) := by
    have hgb_ne : g α * g β ≠ 0 := mul_ne_zero (hg_ne α) (hg_ne β)
    let R_ab := Localization.Away (g α * g β)
    let hr_ab : IsUnit (algebraMap (𝓞 K) K (g α * g β)) :=
      IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 hgb_ne)
    let ρ_ab : R_ab →+* K := IsLocalization.Away.lift (g α * g β) hr_ab
    have hcomp_ab : specMap ρ_ab ≫ specMap (algebraMap (𝓞 K) R_ab) = ηK := by
      rw [specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, IsLocalization.Away.lift_comp]
    have hu_ab : IsUnit (algebraMap (𝓞 K) R_ab (g α) * algebraMap (𝓞 K) R_ab (g β)) := by
      rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (S := R_ab) (g α * g β)
    have hu_a : IsUnit (algebraMap (𝓞 K) R_ab (g α)) := isUnit_of_mul_isUnit_left hu_ab
    have hu_b : IsUnit (algebraMap (𝓞 K) R_ab (g β)) := isUnit_of_mul_isUnit_right hu_ab
    have hland_a : LandsIn (specMap (algebraMap (𝓞 K) R_ab)) (M.opens (j_cov α)) := by
      have hc : specMap (IsLocalization.Away.lift (g α) hu_a) ≫
          specMap (algebraMap (𝓞 K) (Localization.Away (g α))) = specMap (algebraMap (𝓞 K) R_ab) := by
        rw [specMap, specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, IsLocalization.Away.lift_comp]
      rw [← hc]; exact (hg_land α).comp _
    have hland_b : LandsIn (specMap (algebraMap (𝓞 K) R_ab)) (M.opens (j_cov β)) := by
      have hc : specMap (IsLocalization.Away.lift (g β) hu_b) ≫
          specMap (algebraMap (𝓞 K) (Localization.Away (g β))) = specMap (algebraMap (𝓞 K) R_ab) := by
        rw [specMap, specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, IsLocalization.Away.lift_comp]
      rw [← hc]; exact (hg_land β).comp _
    rw [← SetLike.mem_coe, ← range_awayLift_eq_awaySubring hgb_ne]
    refine ⟨M.transition (j_cov α) (j_cov β) (CommRingCat.of R_ab) (specMap (algebraMap (𝓞 K) R_ab)), ?_⟩
    have hreg := M.regular (j_cov α) (j_cov β) (CommRingCat.ofHom ρ_ab)
      (specMap (algebraMap (𝓞 K) R_ab)) (landsIn_inf.2 ⟨hland_a, hland_b⟩)
    rw [hcomp_ab] at hreg
    have hreg' : ρ_ab (M.transition (j_cov α) (j_cov β) (CommRingCat.of R_ab)
        (specMap (algebraMap (𝓞 K) R_ab))) = M.transition (j_cov α) (j_cov β) (CommRingCat.of K) ηK :=
      hreg.symm
    have hcoc := M.transition_trans (j_cov α) (j_cov β) i₀ (CommRingCat.of K) ηK (hg_K α) (hg_K β) hi₀
    change M.transition (j_cov α) (j_cov β) (CommRingCat.of K) ηK * u β = u α at hcoc
    rw [hreg']
    exact (eq_div_iff (hu_ne β)).2 hcoc
  let L_M : Submodule (𝓞 K) K :=
    { carrier := {x : K | ∀ α : Fin T.card, x * u α ∈ awaySubring (𝓞 K) K (g α)}
      add_mem' := fun {x y} hx hy α ↦ by
        rw [add_mul]; exact (awaySubring (𝓞 K) K (g α)).add_mem (hx α) (hy α)
      zero_mem' := fun α ↦ by simp
      smul_mem' := fun r {x} hx α ↦ by
        rw [Algebra.smul_def, mul_assoc]
        exact (awaySubring (𝓞 K) K (g α)).mul_mem (algebraMap_mem_awaySubring _ _) (hx α) }
  -- Clear denominators of `u α` and `(u α)⁻¹` to obtain `d₀ ≠ 0` (`d₀ ∈ L_M`) and `d_clr ≠ 0` clearing `L_M`.
  have hclear_u (α : Fin T.card) : ∃ d : 𝓞 K, d ≠ 0 ∧ algebraMap (𝓞 K) K d * u α ∈ (algebraMap (𝓞 K) K).range := by
    obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (u α)
    have hd_ne : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 hd
    have hdK : algebraMap (𝓞 K) K d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 hd_ne
    exact ⟨d, hd_ne, n, by rw [← hnd, mul_div_cancel₀ _ hdK]⟩
  choose d_u hd_u_ne hd_u_mem using hclear_u
  let d₀ : 𝓞 K := ∏ α : Fin T.card, d_u α
  have hd₀_ne : d₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun α _ ↦ hd_u_ne α
  have hd₀_mem : algebraMap (𝓞 K) K d₀ ∈ L_M := by
    intro α
    obtain ⟨n, hn⟩ := hd_u_mem α
    have hprod : algebraMap (𝓞 K) K d₀ * u α =
        algebraMap (𝓞 K) K ((∏ β ∈ Finset.univ.erase α, d_u β) * n) := by
      rw [map_mul, hn, ← mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ α)]
    rw [hprod]
    exact algebraMap_mem_awaySubring _ _
  have hclear_uinv (α : Fin T.card) :
      ∃ d : 𝓞 K, d ≠ 0 ∧ algebraMap (𝓞 K) K d * (u α)⁻¹ ∈ (algebraMap (𝓞 K) K).range := by
    obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (u α)⁻¹
    have hd_ne : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 hd
    have hdK : algebraMap (𝓞 K) K d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 hd_ne
    exact ⟨d, hd_ne, n, by rw [← hnd, mul_div_cancel₀ _ hdK]⟩
  choose d_ui hd_ui_ne hd_ui_mem using hclear_uinv
  let d_clr : 𝓞 K := ∏ α : Fin T.card, d_ui α
  have hd_clr_ne : d_clr ≠ 0 := Finset.prod_ne_zero_iff.2 fun α _ ↦ hd_ui_ne α
  have hd_clr_K : algebraMap (𝓞 K) K d_clr ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 hd_clr_ne
  have hd_clr_mem (x : K) (hx : x ∈ L_M) :
      algebraMap (𝓞 K) K d_clr * x ∈ (algebraMap (𝓞 K) K).range := by
    have haw (α : Fin T.card) : algebraMap (𝓞 K) K d_clr * x ∈ awaySubring (𝓞 K) K (g α) := by
      obtain ⟨n, hn⟩ := hd_ui_mem α
      have heq : algebraMap (𝓞 K) K d_clr * x =
          algebraMap (𝓞 K) K ((∏ β ∈ Finset.univ.erase α, d_ui β) * n) * (x * u α) := by
        rw [map_mul, hn]
        have hprod : algebraMap (𝓞 K) K (∏ β ∈ Finset.univ.erase α, d_ui β) *
            algebraMap (𝓞 K) K (d_ui α) = algebraMap (𝓞 K) K d_clr := by
          rw [← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ α)]
        rw [← hprod]
        field_simp [hu_ne α]
      rw [heq]
      exact (awaySubring (𝓞 K) K (g α)).mul_mem (algebraMap_mem_awaySubring _ _) (hx α)
    choose n_a b_a hb_a using haw
    let N : ℕ := Finset.univ.sup n_a
    obtain ⟨c_pu, hc_pu⟩ := exists_partition_of_unity (ideal_span_pow_eq_top hg_span N)
    refine ⟨∑ α : Fin T.card, c_pu α * g α ^ (N - n_a α) * b_a α, ?_⟩
    rw [map_sum]
    calc ∑ α : Fin T.card, algebraMap (𝓞 K) K (c_pu α * g α ^ (N - n_a α) * b_a α)
        = ∑ α : Fin T.card, algebraMap (𝓞 K) K (c_pu α) * algebraMap (𝓞 K) K (g α) ^ N *
            (algebraMap (𝓞 K) K d_clr * x) := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          have hle : n_a α ≤ N := Finset.le_sup (Finset.mem_univ α)
          rw [map_mul, map_mul, map_pow, hb_a α]
          calc algebraMap (𝓞 K) K (c_pu α) * algebraMap (𝓞 K) K (g α) ^ (N - n_a α) *
                (algebraMap (𝓞 K) K (g α) ^ n_a α * (algebraMap (𝓞 K) K d_clr * x))
              = algebraMap (𝓞 K) K (c_pu α) *
                  (algebraMap (𝓞 K) K (g α) ^ (N - n_a α) * algebraMap (𝓞 K) K (g α) ^ n_a α) *
                  (algebraMap (𝓞 K) K d_clr * x) := by ring
            _ = _ := by rw [← pow_add, Nat.sub_add_cancel hle]
      _ = (∑ α : Fin T.card, algebraMap (𝓞 K) K (c_pu α) * algebraMap (𝓞 K) K (g α) ^ N) *
            (algebraMap (𝓞 K) K d_clr * x) := (Finset.sum_mul ..).symm
      _ = algebraMap (𝓞 K) K (∑ α : Fin T.card, c_pu α * g α ^ N) * (algebraMap (𝓞 K) K d_clr * x) := by
          simp only [map_sum, map_mul, map_pow]
      _ = algebraMap (𝓞 K) K d_clr * x := by rw [hc_pu, map_one, one_mul]
  -- Step 3: Principalize `I_M` in a finite extension `K' ≥ K` and construct the global frame `r`!
  let I_M : Ideal (𝓞 K) :=
    { carrier := {y : 𝓞 K | ∃ x ∈ L_M, algebraMap (𝓞 K) K d_clr * x = algebraMap (𝓞 K) K y}
      add_mem' := by
        rintro y₁ y₂ ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩
        exact ⟨x₁ + x₂, L_M.add_mem hx₁ hx₂, by rw [mul_add, h₁, h₂, map_add]⟩
      zero_mem' := ⟨0, L_M.zero_mem, by simp⟩
      smul_mem' := by
        rintro r y ⟨x, hx, h⟩
        exact ⟨r • x, L_M.smul_mem r hx, by rw [Algebra.smul_def, mul_left_comm, h, smul_eq_mul, map_mul]⟩ }
  have hI_ne : I_M ≠ ⊥ := by
    intro hbot
    have hmem : d_clr * d₀ ∈ I_M := ⟨algebraMap (𝓞 K) K d₀, hd₀_mem, by rw [map_mul]⟩
    rw [hbot, Ideal.mem_bot] at hmem
    exact mul_ne_zero hd_clr_ne hd₀_ne hmem
  obtain ⟨K', _, hKK', β, hβ_ne, hβ_eq⟩ := exists_intermediateField_principalizing_ideal K I_M hI_ne
  let inc : K →+* K' := (IntermediateField.inclusion hKK').toRingHom
  let inc' : 𝓞 K →+* 𝓞 K' := ringOfIntegersIncl hKK'
  have hinc_alg (a : 𝓞 K) : inc (algebraMap (𝓞 K) K a) = algebraMap (𝓞 K') K' (inc' a) := rfl
  let x₀ : K' := algebraMap (𝓞 K') K' β / inc (algebraMap (𝓞 K) K d_clr)
  have hx₀_ne : x₀ ≠ 0 :=
    div_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K') K')).2 hβ_ne)
      ((map_ne_zero inc).2 hd_clr_K)
  have hg'_ne (α : Fin T.card) : inc' (g α) ≠ 0 := fun h0 ↦
    hg_ne α (RingOfIntegers.ext (Subtype.ext (congrArg (fun z : 𝓞 K' ↦ ((z : K') : ℂ)) h0)))
  have hg'_span : Ideal.span (Set.range fun α : Fin T.card ↦ inc' (g α)) = ⊤ := by
    have h := congrArg (Ideal.map inc') hg_span
    rw [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at h
    exact h
  -- Both `x₀ * inc (u α)` and `(x₀ * inc (u α))⁻¹` lie in `awaySubring (𝓞 K') K' (inc' (g α))`!
  have hx₀_mem (α : Fin T.card) : x₀ * inc (u α) ∈ awaySubring (𝓞 K') K' (inc' (g α)) := by
    have hβ_mem : β ∈ I_M.map inc' := by rw [hβ_eq]; exact Ideal.subset_span (Set.mem_singleton _)
    have hspan_eq : I_M.map inc' = Submodule.span (𝓞 K') (inc' '' (I_M : Set (𝓞 K))) := rfl
    rw [hspan_eq] at hβ_mem
    refine Submodule.span_induction (p := fun z _ ↦
        (algebraMap (𝓞 K') K' z / inc (algebraMap (𝓞 K) K d_clr)) * inc (u α) ∈
          awaySubring (𝓞 K') K' (inc' (g α))) ?_ ?_ ?_ ?_ hβ_mem
    · rintro _ ⟨y, ⟨x, hxL, hxy⟩, rfl⟩
      have hxeq : algebraMap (𝓞 K') K' (inc' y) / inc (algebraMap (𝓞 K) K d_clr) = inc x := by
        rw [div_eq_iff ((map_ne_zero inc).2 hd_clr_K), ← hinc_alg, ← map_mul, mul_comm x, hxy]
      rw [hxeq, ← map_mul]
      obtain ⟨n, a, ha⟩ := hxL α
      refine ⟨n, inc' a, ?_⟩
      have h1 := congrArg inc ha
      rw [map_mul, map_pow, hinc_alg, hinc_alg] at h1
      exact h1
    · simp
    · intro z₁ z₂ _ _ h₁ h₂
      rw [map_add, add_div, add_mul]
      exact (awaySubring (𝓞 K') K' (inc' (g α))).add_mem h₁ h₂
    · intro c z _ hz
      rw [smul_eq_mul, map_mul, mul_div_assoc, mul_assoc]
      exact (awaySubring (𝓞 K') K' (inc' (g α))).mul_mem (algebraMap_mem_awaySubring _ _) hz
  have hx₀_inv_mem (α : Fin T.card) : (x₀ * inc (u α))⁻¹ ∈ awaySubring (𝓞 K') K' (inc' (g α)) := by
    -- Show `g α ^ N / u α ∈ L_M` for large `N`, so `d_clr * g α ^ N / u α ∈ I_M` -> multiple of `β`!
    have hrat_clear (γ : Fin T.card) :
        ∃ n : ℕ, algebraMap (𝓞 K) K (g α) ^ n * (u γ / u α) ∈ awaySubring (𝓞 K) K (g γ) := by
      obtain ⟨n, a, ha⟩ := hu_ratio γ α
      refine ⟨n, n, a, ?_⟩
      rw [← mul_assoc, ← mul_pow, ← map_mul]
      exact ha
    choose n_γ hn_γ using hrat_clear
    let N : ℕ := Finset.univ.sup n_γ
    let y_α : K := algebraMap (𝓞 K) K (g α) ^ N / u α
    have hy_α_mem : y_α ∈ L_M := by
      intro γ
      have hle : n_γ γ ≤ N := Finset.le_sup (Finset.mem_univ γ)
      have heq : y_α * u γ = algebraMap (𝓞 K) K (g α ^ (N - n_γ γ)) *
          (algebraMap (𝓞 K) K (g α) ^ n_γ γ * (u γ / u α)) := by
        dsimp only [y_α]
        rw [map_pow]
        calc algebraMap (𝓞 K) K (g α) ^ N / u α * u γ
            = (algebraMap (𝓞 K) K (g α) ^ (N - n_γ γ) * algebraMap (𝓞 K) K (g α) ^ n_γ γ) * (u γ / u α) := by
              rw [← pow_add, Nat.sub_add_cancel hle]; ring
          _ = _ := by ring
      rw [heq]
      exact (awaySubring (𝓞 K) K (g γ)).mul_mem (algebraMap_mem_awaySubring _ _) (hn_γ γ)
    obtain ⟨m_y, hm_y⟩ := hd_clr_mem y_α hy_α_mem
    have hm_y_IM : m_y ∈ I_M := ⟨y_α, hy_α_mem, hm_y.symm⟩
    have hm_span : inc' m_y ∈ Ideal.span {β} := by
      rw [← hβ_eq]; exact Ideal.mem_map_of_mem inc' hm_y_IM
    obtain ⟨a_α, ha_α⟩ := Ideal.mem_span_singleton.1 hm_span
    refine ⟨N, a_α, ?_⟩
    have h1 := congrArg inc hm_y.symm
    rw [map_mul, hinc_alg, hinc_alg, ha_α, map_mul] at h1
    dsimp only [x₀, y_α] at h1 ⊢
    rw [map_div₀, map_pow, hinc_alg] at h1
    have hβK : algebraMap (𝓞 K') K' β ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K') K')).2 hβ_ne
    have hdK' : inc (algebraMap (𝓞 K) K d_clr) ≠ 0 := (map_ne_zero inc).2 hd_clr_K
    have huK' : inc (u α) ≠ 0 := (map_ne_zero inc).2 (hu_ne α)
    rw [mul_inv, inv_div, hinc_alg d_clr]
    have hdK'' : algebraMap (𝓞 K') K' (inc' d_clr) ≠ 0 := by rwa [← hinc_alg]
    field_simp [hβK, hdK'', huK'] at h1 ⊢
    linear_combination h1.symm
  -- Step 4: Construct the global frame `r : J → PointFn (Spec (of (𝓞 K')))` of `M' := M.pull (specMap inc')`!
  let M' : LineBundle (Spec (CommRingCat.of (𝓞 K'))) J := M.pull (specMap inc')
  let R'_α (α : Fin T.card) := Localization.Away (inc' (g α))
  let hr'_α (α : Fin T.card) : IsUnit (algebraMap (𝓞 K') K' (inc' (g α))) :=
    IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K') K')).2 (hg'_ne α))
  let ρ'_α (α : Fin T.card) : R'_α α →+* K' := IsLocalization.Away.lift (inc' (g α)) (hr'_α α)
  have hρ'_inj (α : Fin T.card) : Function.Injective (ρ'_α α) :=
    New.Arakelov.injective_of_comp_algebraMap (Submonoid.powers (inc' (g α))) (ρ'_α α)
      (by rw [IsLocalization.Away.lift_comp]; exact IsFractionRing.injective (𝓞 K') K')
  have hρ'_surj_mem (α : Fin T.card) : ∃ v : (R'_α α)ˣ, ρ'_α α v.1 = x₀ * inc (u α) := by
    have h1 := hx₀_mem α
    have h2 := hx₀_inv_mem α
    rw [← SetLike.mem_coe, ← range_awayLift_eq_awaySubring (hg'_ne α)] at h1 h2
    obtain ⟨v₁, hv₁⟩ := h1
    obtain ⟨v₂, hv₂⟩ := h2
    have hmul : v₁ * v₂ = 1 := hρ'_inj α (by
      rw [map_mul, hv₁, hv₂, mul_inv_cancel₀ (mul_ne_zero hx₀_ne ((map_ne_zero inc).2 (hu_ne α))), map_one])
    exact ⟨⟨v₁, v₂, hmul, mul_comm v₁ v₂ ▸ hmul⟩, hv₁⟩
  choose v_α hv_α using hρ'_surj_mem
  have hg'_land (α : Fin T.card) :
      LandsIn (specMap (algebraMap (𝓞 K') (R'_α α))) (M'.opens (j_cov α)) := by
    refine landsIn_preimage.2 ?_
    let lift_g : Localization.Away (g α) →+* R'_α α :=
      IsLocalization.Away.lift (g α) (by
        change IsUnit ((algebraMap (𝓞 K') (R'_α α)).comp inc' (g α))
        exact IsLocalization.Away.algebraMap_isUnit (inc' (g α)))
    have hcomp : specMap (algebraMap (𝓞 K') (R'_α α)) ≫ specMap inc' =
        specMap lift_g ≫ specMap (algebraMap (𝓞 K) (Localization.Away (g α))) := by
      rw [specMap, specMap, specMap, specMap, ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, IsLocalization.Away.lift_comp]
    rw [hcomp]
    exact (hg_land α).comp _
  -- Build a section `s_j` of `M'` on each `M'.opens j` by gluing the local units `v_α * M'.transition j (j_cov α)`
  -- along the partition of unity of `inc' (g α)`!
  -- Actually, even simpler: on `Spec (of (𝓞 K'))`, `M'.opens j` is covered by `D(inc' (g α)) ∩ M'.opens j`
  -- so for any `C`-point `t` landing in `M'.opens j`, the local values in `C_{t*(inc' (g α))}` glue uniquely in `C`!
  have hval_glue (j : J) {C : CommRingCat} (t : Spec C ⟶ Spec (CommRingCat.of (𝓞 K')))
      (ht : LandsIn t (M'.opens j)) :
      ∃! c : C, ∀ α : Fin T.card,
        let χ : CommRingCat.of (𝓞 K') ⟶ C := Spec.preimage t
        let C_α := Localization.Away (χ (inc' (g α)))
        let φ_α : R'_α α →+* C_α := IsLocalization.Away.lift (inc' (g α))
          (by change IsUnit (((algebraMap C C_α).comp χ.hom) (inc' (g α)))
              exact IsLocalization.Away.algebraMap_isUnit (S := C_α) (χ (inc' (g α))))
        algebraMap C C_α c =
          φ_α (v_α α).1 * M'.transition j (j_cov α) (CommRingCat.of C_α)
            (specMap (algebraMap C C_α) ≫ t) := by
    let χ : CommRingCat.of (𝓞 K') ⟶ C := Spec.preimage t
    have hχ_spec : Spec.map χ = t := Spec.map_preimage t
    let h_el (α : Fin T.card) : C := χ (inc' (g α))
    have hh_span : Ideal.span (Set.range h_el) = ⊤ := by
      have h := congrArg (Ideal.map χ.hom) hg'_span
      rw [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at h
      exact h
    let C_α (α : Fin T.card) := Localization.Away (h_el α)
    let φ_α (α : Fin T.card) : R'_α α →+* C_α α :=
      IsLocalization.Away.lift (inc' (g α))
        (by change IsUnit (((algebraMap C (C_α α)).comp χ.hom) (inc' (g α)))
            exact IsLocalization.Away.algebraMap_isUnit (S := C_α α) (h_el α))
    have hφ_comp (α : Fin T.card) :
        specMap (algebraMap C (C_α α)) ≫ t =
          specMap (φ_α α) ≫ specMap (algebraMap (𝓞 K') (R'_α α)) := by
      rw [← hχ_spec, specMap, specMap, specMap, ← Spec.map_comp, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext
      change (algebraMap C (C_α α)).comp χ.hom = (φ_α α).comp (algebraMap (𝓞 K') (R'_α α))
      exact (IsLocalization.Away.lift_comp (S := R'_α α) (inc' (g α)) _).symm
    have ht_α_jcov (α : Fin T.card) :
        LandsIn (specMap (algebraMap C (C_α α)) ≫ t) (M'.opens (j_cov α)) := by
      rw [hφ_comp α]; exact (hg'_land α).comp _
    let loc (α : Fin T.card) : C_α α :=
      φ_α α (v_α α).1 * M'.transition j (j_cov α) (CommRingCat.of (C_α α))
        (specMap (algebraMap C (C_α α)) ≫ t)
    -- Agreement of `loc α` and `loc β` in `C_{h_el α * h_el β}`!
    have hagree (α β : Fin T.card) :
        let C_ab := Localization.Away (h_el α * h_el β)
        let uab : IsUnit (algebraMap C C_ab (h_el α) * algebraMap C C_ab (h_el β)) :=
          (map_mul (algebraMap C C_ab) (h_el α) (h_el β)) ▸
            IsLocalization.Away.algebraMap_isUnit (S := C_ab) (h_el α * h_el β)
        let ua : IsUnit (algebraMap C C_ab (h_el α)) := isUnit_of_mul_isUnit_left uab
        let ub : IsUnit (algebraMap C C_ab (h_el β)) := isUnit_of_mul_isUnit_right uab
        IsLocalization.Away.lift (h_el α) ua (loc α) = IsLocalization.Away.lift (h_el β) ub (loc β) := by
      intro C_ab uab ua ub
      let ia : C_α α →+* C_ab := IsLocalization.Away.lift (h_el α) ua
      let ib : C_α β →+* C_ab := IsLocalization.Away.lift (h_el β) ub
      have hia : ia.comp (algebraMap C (C_α α)) = algebraMap C C_ab := IsLocalization.Away.lift_comp _ ua
      have hib : ib.comp (algebraMap C (C_α β)) = algebraMap C C_ab := IsLocalization.Away.lift_comp _ ub
      -- Compare `v_α α` and `v_α β * M'.transition (j_cov α) (j_cov β)` in `R'_{g α * g β}`!
      let R'_ab := Localization.Away (inc' (g α * g β))
      have hu'_ab : IsUnit (algebraMap (𝓞 K') R'_ab (inc' (g α)) * algebraMap (𝓞 K') R'_ab (inc' (g β))) := by
        have h := IsLocalization.Away.algebraMap_isUnit (S := R'_ab) (inc' (g α * g β))
        have hmul : algebraMap (𝓞 K') R'_ab (inc' (g α * g β)) =
            algebraMap (𝓞 K') R'_ab (inc' (g α)) * algebraMap (𝓞 K') R'_ab (inc' (g β)) :=
          (congrArg (algebraMap (𝓞 K') R'_ab) (map_mul inc' (g α) (g β))).trans
            (map_mul (algebraMap (𝓞 K') R'_ab) (inc' (g α)) (inc' (g β)))
        exact hmul ▸ h
      have hu'_a : IsUnit (algebraMap (𝓞 K') R'_ab (inc' (g α))) := isUnit_of_mul_isUnit_left hu'_ab
      have hu'_b : IsUnit (algebraMap (𝓞 K') R'_ab (inc' (g β))) := isUnit_of_mul_isUnit_right hu'_ab
      let ja : R'_α α →+* R'_ab := IsLocalization.Away.lift (inc' (g α)) hu'_a
      let jb : R'_α β →+* R'_ab := IsLocalization.Away.lift (inc' (g β)) hu'_b
      have hρ_ab_u : IsUnit (algebraMap (𝓞 K') K' (inc' (g α * g β))) :=
        IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K') K')).2
          (by rw [map_mul]; exact mul_ne_zero (hg'_ne α) (hg'_ne β)))
      let ρ'_ab : R'_ab →+* K' := IsLocalization.Away.lift (inc' (g α * g β)) hρ_ab_u
      have hρ'_ab_inj : Function.Injective ρ'_ab :=
        New.Arakelov.injective_of_comp_algebraMap (Submonoid.powers (inc' (g α * g β))) ρ'_ab
          (by rw [IsLocalization.Away.lift_comp]; exact IsFractionRing.injective (𝓞 K') K')
      have hja_ρ : ρ'_ab.comp ja = ρ'_α α :=
        IsLocalization.ringHom_ext (Submonoid.powers (inc' (g α)))
          (by rw [RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp,
            IsLocalization.Away.lift_comp])
      have hjb_ρ : ρ'_ab.comp jb = ρ'_α β :=
        IsLocalization.ringHom_ext (Submonoid.powers (inc' (g β)))
          (by rw [RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp,
            IsLocalization.Away.lift_comp])
      have hland'_a : LandsIn (specMap (algebraMap (𝓞 K') R'_ab)) (M'.opens (j_cov α)) := by
        have hc : specMap ja ≫ specMap (algebraMap (𝓞 K') (R'_α α)) = specMap (algebraMap (𝓞 K') R'_ab) := by
          rw [specMap, specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, IsLocalization.Away.lift_comp]
        rw [← hc]; exact (hg'_land α).comp _
      have hland'_b : LandsIn (specMap (algebraMap (𝓞 K') R'_ab)) (M'.opens (j_cov β)) := by
        have hc : specMap jb ≫ specMap (algebraMap (𝓞 K') (R'_α β)) = specMap (algebraMap (𝓞 K') R'_ab) := by
          rw [specMap, specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, IsLocalization.Away.lift_comp]
        rw [← hc]; exact (hg'_land β).comp _
      have hv_rel : ja (v_α α).1 =
          jb (v_α β).1 * M'.transition (j_cov α) (j_cov β) (CommRingCat.of R'_ab)
            (specMap (algebraMap (𝓞 K') R'_ab)) := by
        apply hρ'_ab_inj
        rw [ρ'_ab.map_mul]
        have h1 : ρ'_ab (ja (v_α α).1) = x₀ * inc (u α) := (RingHom.congr_fun hja_ρ _).trans (hv_α α)
        have h2 : ρ'_ab (jb (v_α β).1) = x₀ * inc (u β) := (RingHom.congr_fun hjb_ρ _).trans (hv_α β)
        have hreg := M'.regular (j_cov α) (j_cov β) (CommRingCat.ofHom ρ'_ab)
          (specMap (algebraMap (𝓞 K') R'_ab)) (landsIn_inf.2 ⟨hland'_a, hland'_b⟩)
        have hcomp_K' : specMap ρ'_ab ≫ specMap (algebraMap (𝓞 K') R'_ab) ≫ specMap inc' =
            specMap inc ≫ ηK := by
          rw [specMap, specMap, specMap, specMap, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp,
            ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
          congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro a
          change ρ'_ab (algebraMap (𝓞 K') R'_ab (inc' a)) = inc (algebraMap (𝓞 K) K a)
          rw [IsLocalization.Away.lift_eq]; rfl
        have htr_K' : M'.transition (j_cov α) (j_cov β) (CommRingCat.of K')
            (specMap ρ'_ab ≫ specMap (algebraMap (𝓞 K') R'_ab)) = inc (u α) / inc (u β) := by
          change M.transition (j_cov α) (j_cov β) (CommRingCat.of K')
            ((specMap ρ'_ab ≫ specMap (algebraMap (𝓞 K') R'_ab)) ≫ specMap inc') = _
          rw [Category.assoc, hcomp_K',
            M.regular (j_cov α) (j_cov β) (CommRingCat.ofHom inc) ηK
              (landsIn_inf.2 ⟨hg_K α, hg_K β⟩)]
          have hcoc := M.transition_trans (j_cov α) (j_cov β) i₀ (CommRingCat.of K) ηK (hg_K α) (hg_K β) hi₀
          change M.transition (j_cov α) (j_cov β) (CommRingCat.of K) ηK * u β = u α at hcoc
          have hcoc' := congrArg inc hcoc
          rw [map_mul] at hcoc'
          exact (eq_div_iff ((map_ne_zero inc).2 (hu_ne β))).2 hcoc'
        have hreg' : ρ'_ab (M'.transition (j_cov α) (j_cov β) (CommRingCat.of R'_ab)
            (specMap (algebraMap (𝓞 K') R'_ab))) = M'.transition (j_cov α) (j_cov β) (CommRingCat.of K')
              (specMap ρ'_ab ≫ specMap (algebraMap (𝓞 K') R'_ab)) := hreg.symm
        rw [h1, h2, hreg', htr_K']
        field_simp [(map_ne_zero inc).2 (hu_ne β)]
      -- Push `hv_rel` along `φ_ab : R'_ab →+* C_ab`!
      let φ_ab : R'_ab →+* C_ab := IsLocalization.Away.lift (inc' (g α * g β)) (by
        change IsUnit (((algebraMap C C_ab).comp χ.hom) (inc' (g α * g β)))
        rw [RingHom.comp_apply, map_mul, map_mul]
        exact IsLocalization.Away.algebraMap_isUnit (S := C_ab) (h_el α * h_el β))
      have hφ_ab_a : φ_ab.comp ja = ia.comp (φ_α α) :=
        IsLocalization.ringHom_ext (Submonoid.powers (inc' (g α))) (by
          rw [RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp,
            RingHom.comp_assoc, IsLocalization.Away.lift_comp, ← RingHom.comp_assoc, hia])
      have hφ_ab_b : φ_ab.comp jb = ib.comp (φ_α β) :=
        IsLocalization.ringHom_ext (Submonoid.powers (inc' (g β))) (by
          rw [RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp,
            RingHom.comp_assoc, IsLocalization.Away.lift_comp, ← RingHom.comp_assoc, hib])
      have hcomp_Cab : specMap (algebraMap C C_ab) ≫ t =
          specMap φ_ab ≫ specMap (algebraMap (𝓞 K') R'_ab) := by
        rw [← hχ_spec, specMap, specMap, specMap, ← Spec.map_comp, ← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext
        change (algebraMap C C_ab).comp χ.hom = φ_ab.comp (algebraMap (𝓞 K') R'_ab)
        exact (IsLocalization.Away.lift_comp (S := R'_ab) (inc' (g α * g β)) _).symm
      have hcomp_ia : specMap ia ≫ specMap (algebraMap C (C_α α)) ≫ t = specMap (algebraMap C C_ab) ≫ t := by
        rw [← Category.assoc, specMap, specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hia]
      have hcomp_ib : specMap ib ≫ specMap (algebraMap C (C_α β)) ≫ t = specMap (algebraMap C C_ab) ≫ t := by
        rw [← Category.assoc, specMap, specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hib]
      have ht_ab_j : LandsIn (specMap (algebraMap C C_ab) ≫ t) (M'.opens j) := ht.comp _
      have ht_ab_a : LandsIn (specMap (algebraMap C C_ab) ≫ t) (M'.opens (j_cov α)) := by
        rw [hcomp_Cab]; exact hland'_a.comp _
      have ht_ab_b : LandsIn (specMap (algebraMap C C_ab) ≫ t) (M'.opens (j_cov β)) := by
        rw [hcomp_Cab]; exact hland'_b.comp _
      have hv_C := congrArg φ_ab hv_rel
      have hφ_ja : φ_ab (ja (v_α α).1) = ia (φ_α α (v_α α).1) := RingHom.congr_fun hφ_ab_a (v_α α).1
      have hφ_jb : φ_ab (jb (v_α β).1) = ib (φ_α β (v_α β).1) := RingHom.congr_fun hφ_ab_b (v_α β).1
      have hreg_φ : φ_ab (M'.transition (j_cov α) (j_cov β) (CommRingCat.of R'_ab)
            (specMap (algebraMap (𝓞 K') R'_ab))) =
          M'.transition (j_cov α) (j_cov β) (CommRingCat.of C_ab)
            (specMap (algebraMap C C_ab) ≫ t) := by
        rw [hcomp_Cab]
        exact (M'.regular (j_cov α) (j_cov β) (CommRingCat.ofHom φ_ab)
          (specMap (algebraMap (𝓞 K') R'_ab)) (landsIn_inf.2 ⟨hland'_a, hland'_b⟩)).symm
      rw [φ_ab.map_mul, hφ_ja, hφ_jb, hreg_φ] at hv_C
      have hreg_ia : ia (M'.transition j (j_cov α) (CommRingCat.of (C_α α))
            (specMap (algebraMap C (C_α α)) ≫ t)) =
          M'.transition j (j_cov α) (CommRingCat.of C_ab) (specMap (algebraMap C C_ab) ≫ t) := by
        rw [← hcomp_ia]
        exact (M'.regular j (j_cov α) (CommRingCat.ofHom ia) _
          (landsIn_inf.2 ⟨ht.comp _, ht_α_jcov α⟩)).symm
      have hreg_ib : ib (M'.transition j (j_cov β) (CommRingCat.of (C_α β))
            (specMap (algebraMap C (C_α β)) ≫ t)) =
          M'.transition j (j_cov β) (CommRingCat.of C_ab) (specMap (algebraMap C C_ab) ≫ t) := by
        rw [← hcomp_ib]
        exact (M'.regular j (j_cov β) (CommRingCat.ofHom ib) _
          (landsIn_inf.2 ⟨ht.comp _, ht_α_jcov β⟩)).symm
      change ia (loc α) = ib (loc β)
      dsimp only [loc]
      rw [ia.map_mul, ib.map_mul, hreg_ia, hreg_ib, hv_C, mul_assoc,
        mul_comm (M'.transition (j_cov α) (j_cov β) _ _),
        M'.transition_trans j (j_cov α) (j_cov β) (CommRingCat.of C_ab) _ ht_ab_j ht_ab_a ht_ab_b]
    -- Clear denominators of `loc α` and glue using a partition of unity on `h_el α`!
    have hsurj (α : Fin T.card) : ∃ (n : ℕ) (a : C), loc α * algebraMap C (C_α α) (h_el α) ^ n =
        algebraMap C (C_α α) a := IsLocalization.Away.surj (h_el α) (loc α)
    choose n_loc a_loc ha_loc using hsurj
    -- Also for each pair `(α, β)`, `h_el α ^ N * a_loc β = h_el β ^ N * a_loc α` after multiplying by `(h_el α * h_el β)^M`.
    have hpair_kill (p : Fin T.card × Fin T.card) :
        ∃ M : ℕ, (h_el p.1 * h_el p.2) ^ M *
          (h_el p.1 ^ n_loc p.1 * a_loc p.2 - h_el p.2 ^ n_loc p.2 * a_loc p.1) = 0 := by
      let C_ab := Localization.Away (h_el p.1 * h_el p.2)
      have uab : IsUnit (algebraMap C C_ab (h_el p.1) * algebraMap C C_ab (h_el p.2)) :=
        (map_mul (algebraMap C C_ab) (h_el p.1) (h_el p.2)) ▸
          IsLocalization.Away.algebraMap_isUnit (S := C_ab) (h_el p.1 * h_el p.2)
      have ua : IsUnit (algebraMap C C_ab (h_el p.1)) := isUnit_of_mul_isUnit_left uab
      have ub : IsUnit (algebraMap C C_ab (h_el p.2)) := isUnit_of_mul_isUnit_right uab
      have hzero : algebraMap C C_ab (h_el p.1 ^ n_loc p.1 * a_loc p.2 - h_el p.2 ^ n_loc p.2 * a_loc p.1) = 0 := by
        rw [map_sub, map_mul, map_mul, map_pow, map_pow]
        have ha1 := congrArg (IsLocalization.Away.lift (h_el p.1) ua) (ha_loc p.1)
        have ha2 := congrArg (IsLocalization.Away.lift (h_el p.2) ub) (ha_loc p.2)
        rw [map_mul, map_pow, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at ha1 ha2
        rw [← ha1, ← ha2, hagree p.1 p.2]
        ring
      obtain ⟨⟨_, M, rfl⟩, hM⟩ :=
        (IsLocalization.map_eq_zero_iff (Submonoid.powers (h_el p.1 * h_el p.2)) C_ab _).1 hzero
      exact ⟨M, hM⟩
    choose M_pair hM_pair using hpair_kill
    let N_loc : ℕ := Finset.univ.sup n_loc + Finset.univ.sup M_pair
    let a'_loc (α : Fin T.card) : C := h_el α ^ (N_loc - n_loc α) * a_loc α
    have hcompat_a (α β : Fin T.card) : h_el α ^ N_loc * a'_loc β = h_el β ^ N_loc * a'_loc α := by
      have hle_n1 : n_loc α ≤ Finset.univ.sup n_loc := Finset.le_sup (Finset.mem_univ α)
      have hle_n2 : n_loc β ≤ Finset.univ.sup n_loc := Finset.le_sup (Finset.mem_univ β)
      have hle_M : M_pair (α, β) ≤ Finset.univ.sup M_pair := Finset.le_sup (Finset.mem_univ (α, β))
      have hM_sup := hM_pair (α, β)
      have hN1 : N_loc - n_loc α = (Finset.univ.sup n_loc - n_loc α) + Finset.univ.sup M_pair := by omega
      have hN2 : N_loc - n_loc β = (Finset.univ.sup n_loc - n_loc β) + Finset.univ.sup M_pair := by omega
      apply sub_eq_zero.1
      have hfac : h_el α ^ N_loc * a'_loc β - h_el β ^ N_loc * a'_loc α =
          (h_el α ^ (Finset.univ.sup n_loc - n_loc α) * h_el β ^ (Finset.univ.sup n_loc - n_loc β) *
            (h_el α * h_el β) ^ (Finset.univ.sup M_pair - M_pair (α, β))) *
          ((h_el α * h_el β) ^ M_pair (α, β) *
            (h_el α ^ n_loc α * a_loc β - h_el β ^ n_loc β * a_loc α)) := by
        dsimp only [a'_loc]
        have h1 : h_el α ^ N_loc = h_el α ^ n_loc α * h_el α ^ (Finset.univ.sup n_loc - n_loc α) *
            h_el α ^ (Finset.univ.sup M_pair - M_pair (α, β)) * h_el α ^ M_pair (α, β) := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have h2 : h_el β ^ N_loc = h_el β ^ n_loc β * h_el β ^ (Finset.univ.sup n_loc - n_loc β) *
            h_el β ^ (Finset.univ.sup M_pair - M_pair (α, β)) * h_el β ^ M_pair (α, β) := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have h3 : h_el α ^ (N_loc - n_loc α) = h_el α ^ (Finset.univ.sup n_loc - n_loc α) *
            h_el α ^ (Finset.univ.sup M_pair - M_pair (α, β)) * h_el α ^ M_pair (α, β) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have h4 : h_el β ^ (N_loc - n_loc β) = h_el β ^ (Finset.univ.sup n_loc - n_loc β) *
            h_el β ^ (Finset.univ.sup M_pair - M_pair (α, β)) * h_el β ^ M_pair (α, β) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [h1, h2, h3, h4, mul_pow, mul_pow]
        ring
      rw [hfac, hM_sup, mul_zero]
    obtain ⟨c_pu, hc_pu⟩ := exists_partition_of_unity (ideal_span_pow_eq_top hh_span N_loc)
    let c_glued : C := ∑ β : Fin T.card, c_pu β * a'_loc β
    have hc_glued_eq (α : Fin T.card) : algebraMap C (C_α α) c_glued = loc α := by
      have hmul_C : h_el α ^ N_loc * c_glued = a'_loc α := by
        dsimp only [c_glued]
        rw [Finset.mul_sum]
        calc ∑ β : Fin T.card, h_el α ^ N_loc * (c_pu β * a'_loc β)
            = ∑ β : Fin T.card, c_pu β * (h_el α ^ N_loc * a'_loc β) :=
              Finset.sum_congr rfl fun β _ ↦ by ring
          _ = ∑ β : Fin T.card, c_pu β * (h_el β ^ N_loc * a'_loc α) :=
              Finset.sum_congr rfl fun β _ ↦ by rw [hcompat_a α β]
          _ = (∑ β : Fin T.card, c_pu β * h_el β ^ N_loc) * a'_loc α := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun β _ ↦ (mul_assoc _ _ _).symm
          _ = a'_loc α := by rw [hc_pu, one_mul]
      have hu : IsUnit (algebraMap C (C_α α) (h_el α) ^ N_loc) :=
        (IsLocalization.Away.algebraMap_isUnit (h_el α)).pow N_loc
      apply hu.mul_left_cancel
      conv_lhs => rw [← map_pow, ← map_mul, hmul_C]
      dsimp only [a'_loc]
      rw [map_mul, map_pow, ← ha_loc α]
      have hle : n_loc α ≤ N_loc := (Finset.le_sup (Finset.mem_univ α)).trans (Nat.le_add_right _ _)
      calc algebraMap C (C_α α) (h_el α) ^ (N_loc - n_loc α) *
            (loc α * algebraMap C (C_α α) (h_el α) ^ n_loc α)
          = (algebraMap C (C_α α) (h_el α) ^ (N_loc - n_loc α) *
              algebraMap C (C_α α) (h_el α) ^ n_loc α) * loc α := by ring
        _ = algebraMap C (C_α α) (h_el α) ^ N_loc * loc α := by rw [← pow_add, Nat.sub_add_cancel hle]
    refine ⟨c_glued, hc_glued_eq, fun c' hc' ↦ ?_⟩
    have hdiff (α : Fin T.card) : algebraMap C (C_α α) (c' - c_glued) = 0 := by
      rw [map_sub, hc' α, hc_glued_eq α, sub_self]
    have hkill (α : Fin T.card) : ∃ n : ℕ, h_el α ^ n * (c' - c_glued) = 0 := by
      obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
        (IsLocalization.map_eq_zero_iff (Submonoid.powers (h_el α)) (C_α α) _).1 (hdiff α)
      exact ⟨n, hn⟩
    choose nk hnk using hkill
    let N_u : ℕ := Finset.univ.sup nk
    obtain ⟨d_pu, hd_pu⟩ := exists_partition_of_unity (ideal_span_pow_eq_top hh_span N_u)
    have h0 : (1 : C) * (c' - c_glued) = 0 := by
      rw [← hd_pu, Finset.sum_mul]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      have hle : nk α ≤ N_u := Finset.le_sup (Finset.mem_univ α)
      calc d_pu α * h_el α ^ N_u * (c' - c_glued)
          = d_pu α * h_el α ^ (N_u - nk α) * (h_el α ^ nk α * (c' - c_glued)) := by
            rw [mul_assoc, mul_assoc, ← mul_assoc (h_el α ^ _), ← pow_add, Nat.sub_add_cancel hle]
        _ = 0 := by rw [hnk α, mul_zero]
    exact sub_eq_zero.1 (by rwa [one_mul] at h0)
  let r : J → PointFn (Spec (CommRingCat.of (𝓞 K'))) :=
    fun j C t ↦ if ht : LandsIn t (M'.opens j) then (hval_glue j t ht).choose else 0
  have hr_spec (j : J) {C : CommRingCat} (t : Spec C ⟶ Spec (CommRingCat.of (𝓞 K')))
      (ht : LandsIn t (M'.opens j)) (α : Fin T.card) :
      let χ : CommRingCat.of (𝓞 K') ⟶ C := Spec.preimage t
      let C_α := Localization.Away (χ (inc' (g α)))
      let φ_α : R'_α α →+* C_α := IsLocalization.Away.lift (inc' (g α))
        (by change IsUnit (((algebraMap C C_α).comp χ.hom) (inc' (g α)))
            exact IsLocalization.Away.algebraMap_isUnit (S := C_α) (χ (inc' (g α))))
      algebraMap C C_α (r j C t) =
        φ_α (v_α α).1 * M'.transition j (j_cov α) (CommRingCat.of C_α)
          (specMap (algebraMap C C_α) ≫ t) := by
    simp only [r, dite_eq_left ht]
    exact (hval_glue j t ht).choose_spec.1 α
  refine ⟨K', inferInstance, hKK', r, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · -- Regularity of `r j` on `M'.opens j`.
    intro j A B ψ t ht
    refine ((hval_glue j (Spec.map ψ ≫ t) (ht.comp _)).unique (fun α ↦ ?_)
      (hr_spec j (Spec.map ψ ≫ t) (ht.comp _))).symm
    let χA : CommRingCat.of (𝓞 K') ⟶ A := Spec.preimage t
    let χB : CommRingCat.of (𝓞 K') ⟶ B := Spec.preimage (Spec.map ψ ≫ t)
    have hχB : χB = χA ≫ ψ := Spec.map_injective (by
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage])
    let A_α := Localization.Away (χA (inc' (g α)))
    let B_α := Localization.Away (χB (inc' (g α)))
    let ψ_α : A_α →+* B_α := IsLocalization.Away.lift (χA (inc' (g α))) (by
      change IsUnit (((algebraMap B B_α).comp ψ.hom) (χA (inc' (g α))))
      have heq : ψ (χA (inc' (g α))) = χB (inc' (g α)) := by rw [hχB]; rfl
      rw [RingHom.comp_apply, heq]
      exact IsLocalization.Away.algebraMap_isUnit (S := B_α) (χB (inc' (g α))))
    have hψ_comp : ψ_α.comp (algebraMap A A_α) = (algebraMap B B_α).comp ψ.hom :=
      IsLocalization.Away.lift_comp _ _
    have hφ_comp : ψ_α.comp (IsLocalization.Away.lift (S := R'_α α) (inc' (g α)) (by
        change IsUnit (((algebraMap A A_α).comp χA.hom) (inc' (g α)))
        exact IsLocalization.Away.algebraMap_isUnit (S := A_α) (χA (inc' (g α))))) =
        IsLocalization.Away.lift (S := R'_α α) (inc' (g α)) (by
          change IsUnit (((algebraMap B B_α).comp χB.hom) (inc' (g α)))
          exact IsLocalization.Away.algebraMap_isUnit (S := B_α) (χB (inc' (g α)))) :=
      IsLocalization.ringHom_ext (Submonoid.powers (inc' (g α))) (by
        rw [RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp,
          ← RingHom.comp_assoc, hψ_comp]
        apply RingHom.ext; intro x
        change algebraMap B B_α (ψ (χA x)) = algebraMap B B_α (χB x)
        congr 1; rw [hχB]; rfl)
    have hbase_sq : specMap ψ_α ≫ specMap (algebraMap A A_α) ≫ t =
        specMap (algebraMap B B_α) ≫ Spec.map ψ ≫ t := by
      rw [← Category.assoc, ← Category.assoc, specMap, specMap, specMap, ← Spec.map_comp,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ_comp]; rfl
    have htA_jcov : LandsIn (specMap (algebraMap A A_α) ≫ t) (M'.opens (j_cov α)) := by
      let φA : R'_α α →+* A_α := IsLocalization.Away.lift (S := R'_α α) (inc' (g α)) (by
        change IsUnit (((algebraMap A A_α).comp χA.hom) (inc' (g α)))
        exact IsLocalization.Away.algebraMap_isUnit (S := A_α) (χA (inc' (g α))))
      have hc : specMap (algebraMap A A_α) ≫ t =
          specMap φA ≫ specMap (algebraMap (𝓞 K') (R'_α α)) := by
        rw [← Spec.map_preimage t, specMap, specMap, specMap, ← Spec.map_comp, ← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext
        change (algebraMap A A_α).comp χA.hom = φA.comp (algebraMap (𝓞 K') (R'_α α))
        exact (IsLocalization.Away.lift_comp (S := R'_α α) (inc' (g α)) _).symm
      rw [hc]; exact (hg'_land α).comp _
    have h1 := congrArg ψ_α (hr_spec j t ht α)
    have h1_lhs : ψ_α (algebraMap A A_α (r j A t)) = algebraMap B B_α (ψ (r j A t)) :=
      RingHom.congr_fun hψ_comp (r j A t)
    have h1_phi : ψ_α ((IsLocalization.Away.lift (S := R'_α α) (inc' (g α)) (by
        change IsUnit (((algebraMap A A_α).comp χA.hom) (inc' (g α)))
        exact IsLocalization.Away.algebraMap_isUnit (S := A_α) (χA (inc' (g α))))) (v_α α).1) =
        (IsLocalization.Away.lift (S := R'_α α) (inc' (g α)) (by
          change IsUnit (((algebraMap B B_α).comp χB.hom) (inc' (g α)))
          exact IsLocalization.Away.algebraMap_isUnit (S := B_α) (χB (inc' (g α))))) (v_α α).1 :=
      RingHom.congr_fun hφ_comp (v_α α).1
    have h1_reg : ψ_α (M'.transition j (j_cov α) (CommRingCat.of A_α)
          (specMap (algebraMap A A_α) ≫ t)) =
        M'.transition j (j_cov α) (CommRingCat.of B_α)
          (specMap (algebraMap B B_α) ≫ Spec.map ψ ≫ t) := by
      rw [← hbase_sq]
      exact (M'.regular j (j_cov α) (CommRingCat.ofHom ψ_α) _
        (landsIn_inf.2 ⟨ht.comp _, htA_jcov⟩)).symm
    change ψ_α (algebraMap A A_α (r j A t)) =
      ψ_α ((IsLocalization.Away.lift (S := R'_α α) (inc' (g α)) _) (v_α α).1 *
        M'.transition j (j_cov α) (CommRingCat.of A_α) (specMap (algebraMap A A_α) ≫ t)) at h1
    rw [h1_lhs, ψ_α.map_mul, h1_phi, h1_reg] at h1
    exact h1
  · -- Cocycle identity `r i = M'.transition i j * r j`.
    intro i j C t hi hj
    refine (hval_glue i t hi).unique (hr_spec i t hi) (fun α ↦ ?_)
    dsimp only
    let χ : CommRingCat.of (𝓞 K') ⟶ C := Spec.preimage t
    let C_α := Localization.Away (χ (inc' (g α)))
    have ht_α_jcov : LandsIn (specMap (algebraMap C C_α) ≫ t) (M'.opens (j_cov α)) := by
      let φC : R'_α α →+* C_α := IsLocalization.Away.lift (S := R'_α α) (inc' (g α)) (by
        change IsUnit (((algebraMap C C_α).comp χ.hom) (inc' (g α)))
        exact IsLocalization.Away.algebraMap_isUnit (S := C_α) (χ (inc' (g α))))
      have hc : specMap (algebraMap C C_α) ≫ t =
          specMap φC ≫ specMap (algebraMap (𝓞 K') (R'_α α)) := by
        rw [← Spec.map_preimage t, specMap, specMap, specMap, ← Spec.map_comp, ← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext
        change (algebraMap C C_α).comp χ.hom = φC.comp (algebraMap (𝓞 K') (R'_α α))
        exact (IsLocalization.Away.lift_comp (S := R'_α α) (inc' (g α)) _).symm
      rw [hc]; exact (hg'_land α).comp _
    have hreg_ij : algebraMap C C_α (M'.transition i j C t) =
        M'.transition i j (CommRingCat.of C_α) (specMap (algebraMap C C_α) ≫ t) :=
      (M'.regular i j (CommRingCat.ofHom (algebraMap C C_α)) t (landsIn_inf.2 ⟨hi, hj⟩)).symm
    change algebraMap C C_α (M'.transition i j C t * r j C t) = _
    rw [map_mul, hr_spec j t hj α, hreg_ij, mul_left_comm,
      M'.transition_trans i j (j_cov α) (CommRingCat.of C_α) _ (hi.comp _) (hj.comp _) ht_α_jcov]
  · -- Every `r j C t` is a unit on `M'.opens j` (check on each localization `C_α`!).
    intro j C t ht
    let χ : CommRingCat.of (𝓞 K') ⟶ C := Spec.preimage t
    let h_el (α : Fin T.card) : C := χ (inc' (g α))
    have hh_span : Ideal.span (Set.range h_el) = ⊤ := by
      have h := congrArg (Ideal.map χ.hom) hg'_span
      rw [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at h
      exact h
    by_contra hnu
    obtain ⟨P, hP_max, hmemP⟩ := Ideal.exists_le_maximal (Ideal.span {r j C t})
      (Ideal.span_singleton_ne_top hnu)
    have hrP : r j C t ∈ P := hmemP (Ideal.subset_span (Set.mem_singleton _))
    have hα_ex : ∃ α : Fin T.card, h_el α ∉ P := by
      by_contra! hall
      exact hP_max.ne_top (by rwa [← top_le_iff, ← hh_span, Ideal.span_le, Set.range_subset_iff])
    obtain ⟨α, hα⟩ := hα_ex
    let C_α := Localization.Away (h_el α)
    have hunit_α : IsUnit (algebraMap C C_α (r j C t)) := by
      rw [hr_spec j t ht α]
      have ht_α_jcov : LandsIn (specMap (algebraMap C C_α) ≫ t) (M'.opens (j_cov α)) := by
        let φC : R'_α α →+* C_α := IsLocalization.Away.lift (S := R'_α α) (inc' (g α)) (by
          change IsUnit (((algebraMap C C_α).comp χ.hom) (inc' (g α)))
          exact IsLocalization.Away.algebraMap_isUnit (S := C_α) (h_el α))
        have hc : specMap (algebraMap C C_α) ≫ t =
            specMap φC ≫ specMap (algebraMap (𝓞 K') (R'_α α)) := by
          rw [← Spec.map_preimage t, specMap, specMap, specMap, ← Spec.map_comp, ← Spec.map_comp]
          congr 1; apply CommRingCat.hom_ext
          change (algebraMap C C_α).comp χ.hom = φC.comp (algebraMap (𝓞 K') (R'_α α))
          exact (IsLocalization.Away.lift_comp (S := R'_α α) (inc' (g α)) _).symm
        rw [hc]; exact (hg'_land α).comp _
      exact ((v_α α).isUnit.map _).mul (M'.isUnit_transition (ht.comp _) ht_α_jcov)
    have hP_map_ne : P.map (algebraMap C C_α) ≠ ⊤ := by
      intro htop
      have h1 : (1 : C_α) ∈ P.map (algebraMap C C_α) := htop.symm ▸ trivial
      rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (h_el α)) C_α] at h1
      obtain ⟨⟨a, s⟩, ha_eq⟩ := h1
      obtain ⟨n, hn⟩ := s.2
      have ha_eq' : algebraMap C C_α a.1 = algebraMap C C_α (h_el α ^ n) := by
        have h := ha_eq.symm
        rw [one_mul] at h
        simpa [hn] using h
      have hkill : algebraMap C C_α (a.1 - h_el α ^ n) = 0 := by rw [map_sub, ha_eq', sub_self]
      obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
        (IsLocalization.map_eq_zero_iff (Submonoid.powers (h_el α)) C_α _).1 hkill
      have hpow_P : h_el α ^ (m + n) ∈ P := by
        have heq : h_el α ^ (m + n) = h_el α ^ m * a.1 - h_el α ^ m * (a.1 - h_el α ^ n) := by
          rw [pow_add]; ring
        rw [heq, hm, sub_zero]
        exact P.mul_mem_left _ a.2
      exact hα (hP_max.isPrime.mem_of_pow_mem (m + n) hpow_P)
    exact hP_map_ne (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hrP) hunit_α)

/-- **Hyperplane complement in `ℙ^ι_R` is affine (`U_H ≅ Spec (R[X_j] / (∑ a_j X_j - 1))`):**
for ANY commutative ring `R`, finite index type `ι`, and linear form `a : ι → R`, the
non-vanishing open `U_H` of `∑ j, a j * X j` in `P := ProjSpace ι ⨯ Spec (of R)` is affine,
and satisfies the exact universal non-vanishing characterization on every `N.opens i`
(where `N := (hyperplaneBundle ι).pull fst`). -/
private def hyperplaneQuotRing {R ι : Type} [CommRing R] [Fintype ι] (a : ι → R) : Type :=
  MvPolynomial ι R ⧸ Ideal.span {∑ j : ι, MvPolynomial.C (a j) * MvPolynomial.X j - 1}

private noncomputable instance instCommRingHyperplaneQuotRing
    {R ι : Type} [CommRing R] [Fintype ι] (a : ι → R) :
    CommRing (hyperplaneQuotRing a) :=
  inferInstanceAs (CommRing (MvPolynomial ι R ⧸
    Ideal.span {∑ j : ι, MvPolynomial.C (a j) * MvPolynomial.X j - 1}))

private noncomputable def hyperplaneQuotMk {R ι : Type} [CommRing R] [Fintype ι] (a : ι → R) :
    MvPolynomial ι R →+* hyperplaneQuotRing a :=
  Ideal.Quotient.mk (Ideal.span {∑ j : ι, MvPolynomial.C (a j) * MvPolynomial.X j - 1})

private lemma hyperplaneQuotRing_sum {R ι : Type} [CommRing R] [Fintype ι] (a : ι → R) :
    ∑ j : ι, hyperplaneQuotMk a (MvPolynomial.C (a j)) * hyperplaneQuotMk a (MvPolynomial.X j) = 1 := by
  have h0 : hyperplaneQuotMk a (∑ j : ι, MvPolynomial.C (a j) * MvPolynomial.X j - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))
  rw [map_sub, map_sum, map_one] at h0
  simpa only [map_mul] using sub_eq_zero.1 h0

private noncomputable def hyperplaneQuotLift {R ι S : Type} [CommRing R] [Fintype ι] [CommRing S]
    (a : ι → R) (rMap : R →+* S) (y : ι → S) (hy : ∑ j : ι, rMap (a j) * y j = 1) :
    hyperplaneQuotRing a →+* S :=
  Ideal.Quotient.lift (Ideal.span {∑ j : ι, MvPolynomial.C (a j) * MvPolynomial.X j - 1})
    (MvPolynomial.eval₂Hom rMap y) fun p hp ↦ by
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rw [map_mul, map_sub, map_sum, map_one]
      have h0 : ∑ j : ι, (MvPolynomial.eval₂Hom rMap y) (MvPolynomial.C (a j) * MvPolynomial.X j) - 1 = 0 := by
        simp only [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', hy, sub_self]
      rw [h0, zero_mul]

private lemma hyperplaneQuotLift_C {R ι S : Type} [CommRing R] [Fintype ι] [CommRing S]
    (a : ι → R) (rMap : R →+* S) (y : ι → S) (hy : ∑ j : ι, rMap (a j) * y j = 1) (r : R) :
    hyperplaneQuotLift a rMap y hy (hyperplaneQuotMk a (MvPolynomial.C r)) = rMap r := by
  change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ _) = _
  rw [Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_C]

private lemma hyperplaneQuotLift_X {R ι S : Type} [CommRing R] [Fintype ι] [CommRing S]
    (a : ι → R) (rMap : R →+* S) (y : ι → S) (hy : ∑ j : ι, rMap (a j) * y j = 1) (j : ι) :
    hyperplaneQuotLift a rMap y hy (hyperplaneQuotMk a (MvPolynomial.X j)) = y j := by
  change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ _) = _
  rw [Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_X']

private lemma hyperplaneQuotRing_ringHom_ext {R ι S : Type} [CommRing R] [Fintype ι] [CommRing S]
    (a : ι → R) {f g : hyperplaneQuotRing a →+* S}
    (hC : ∀ r : R, f (hyperplaneQuotMk a (MvPolynomial.C r)) = g (hyperplaneQuotMk a (MvPolynomial.C r)))
    (hX : ∀ j : ι, f (hyperplaneQuotMk a (MvPolynomial.X j)) = g (hyperplaneQuotMk a (MvPolynomial.X j))) :
    f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext hC hX

/-- **Hyperplane complement in `ℙ^ι_R` is affine (`U_H ≅ Spec (R[X_j] / (∑ a_j X_j - 1))`):**
for ANY commutative ring `R`, finite index type `ι`, and linear form `a : ι → R`, the
non-vanishing open `U_H` of `∑ j, a j * X j` in `P := ProjSpace ι ⨯ Spec (of R)` is affine,
and satisfies the exact universal non-vanishing characterization on every `N.opens i`
(where `N := (hyperplaneBundle ι).pull fst`). -/
theorem isAffineOpen_hyperplaneComplement {R ι : Type} [CommRing R] [Fintype ι] (a : ι → R) :
    let S := Spec (CommRingCat.of R)
    let P := ProjSpace ι ⨯ S
    let N : LineBundle P ι := (ProjSpace.hyperplaneBundle ι).pull Limits.prod.fst
    ∃ U_H : P.Opens,
      IsAffineOpen U_H ∧
      (∀ {A : CommRingCat} (t : Spec A ⟶ P) (i : ι),
        LandsIn t U_H → LandsIn t (N.opens i) →
          IsUnit (∑ j : ι, (Spec.preimage (t ≫ Limits.prod.snd)).hom (a j) * N.transition i j A t)) ∧
      (∀ {A : CommRingCat} (t : Spec A ⟶ P),
        (∀ (B : CommRingCat) (u : Spec B ⟶ Spec A) (i : ι),
          LandsIn (u ≫ t) (N.opens i) →
            IsUnit (∑ j : ι, (Spec.preimage ((u ≫ t) ≫ Limits.prod.snd)).hom (a j) *
              N.transition i j B (u ≫ t))) →
        LandsIn t U_H) := by
  classical
  intro S P N
  have hN : N.IsProjEmbedding Limits.prod.snd := New.isProjEmbedding_projSpace
  let s_H : ι → PointFn P := fun i A t ↦
    ∑ j : ι, (Spec.preimage (t ≫ Limits.prod.snd)).hom (a j) * N.transition i j A t
  have hs_H : N.IsSection s_H := by
    refine ⟨fun i A B φ t ht ↦ ?_, fun i k A t hi hk ↦ ?_⟩
    · dsimp only [s_H]
      have hpre : Spec.preimage ((Spec.map φ ≫ t) ≫ Limits.prod.snd) =
          Spec.preimage (t ≫ Limits.prod.snd) ≫ φ := Spec.map_injective (by
        rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Category.assoc])
      rw [hpre, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, hN.isLinearSystem.isRegularOn_transition i j φ t ht]
      rfl
    · dsimp only [s_H]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have htr : N.transition i j A t = N.transition i k A t * N.transition k j A t :=
        (hN.isLinearSystem.isSection j).2 i k A t hi hk
      rw [htr]
      ring
  choose b hb using fun i ↦ (hs_H.1 i).exists_ofSection
  let U_H : P.Opens := ⨆ i : ι, P.basicOpen (b i)
  have hlands_mp {A : CommRingCat} (t : Spec A ⟶ P) (i : ι)
      (ht : LandsIn t U_H) (hi : LandsIn t (N.opens i)) : IsUnit (s_H i A t) := by
    rw [← hb i A t hi, ← PointFn.landsIn_basicOpen hi]
    intro x hx
    let y : P := t x
    have hres (W : P.Opens) : LandsIn (P.fromSpecResidueField y) W ↔ y ∈ W :=
      landsIn_iff_mem.trans
        ((congrArg (fun z : P ↦ z ∈ W) (P.fromSpecResidueField_apply y _)).to_iff)
    have yi : LandsIn (P.fromSpecResidueField y) (N.opens i) := (hres _).2 (hi hx)
    obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.1 (show y ∈ U_H from ht hx)
    have yl : LandsIn (P.fromSpecResidueField y) (P.basicOpen (b l)) := (hres _).2 hl
    have yl' : LandsIn (P.fromSpecResidueField y) (N.opens l) := yl.mono (P.basicOpen_le _)
    have hu : IsUnit (s_H l _ (P.fromSpecResidueField y)) := by
      rw [← hb l _ _ yl']; exact (PointFn.landsIn_basicOpen yl' (b l)).1 yl
    apply (hres (P.basicOpen (b i))).1
    apply (PointFn.landsIn_basicOpen yi (b i)).2
    rw [hb i _ _ yi, hs_H.2 i l _ _ yi yl']
    exact (N.isUnit_transition yi yl').mul hu
  have hlands_mpr {A : CommRingCat} (t : Spec A ⟶ P)
      (hall : ∀ (B : CommRingCat) (u : Spec B ⟶ Spec A) (i : ι),
        LandsIn (u ≫ t) (N.opens i) → IsUnit (s_H i B (u ≫ t))) :
      LandsIn t U_H := by
    refine le_of_cover (N.pull t).isOpenCover fun i B u hu _ ↦ ?_
    have hut : LandsIn (u ≫ t) (N.opens i) := landsIn_preimage.1 hu
    refine landsIn_preimage.2 (LandsIn.mono ?_ (le_iSup (fun j : ι ↦ P.basicOpen (b j)) i))
    refine (PointFn.landsIn_basicOpen hut (b i)).2 ?_
    rw [hb i B (u ≫ t) hut]
    exact hall B u i hut
  -- Use the opaque helper ring `R_H := hyperplaneQuotRing a` so typeclass search stays instant!
  let R_H := hyperplaneQuotRing a
  let algR : R →+* R_H := (hyperplaneQuotMk a).comp MvPolynomial.C
  let u_H (j : ι) : R_H := hyperplaneQuotMk a (MvPolynomial.X j)
  have hu_sum : ∑ j : ι, algR (a j) * u_H j = 1 := hyperplaneQuotRing_sum a
  let L₁ : LineBundle (Spec (CommRingCat.of R_H)) Unit := LineBundle.one
  have hs_u (j : ι) :
      L₁.IsSection (fun _ : Unit ↦ PointFn.ofSection ((Scheme.ΓSpecIso (CommRingCat.of R_H)).inv (u_H j))) :=
    ⟨fun _ ↦ PointFn.isRegularOn_ofSection _, fun _ _ _ _ _ _ ↦ (one_mul _).symm⟩
  have hof_spec {C B : CommRingCat} (r : C) (t : Spec B ⟶ Spec C) :
      PointFn.ofSection ((Scheme.ΓSpecIso C).inv r) B t = (Spec.preimage t).hom r := by
    conv_lhs => rw [← Spec.map_preimage t]
    exact PointFn.ofSection_ΓSpecIso_inv (Spec.preimage t) r
  obtain ⟨C_cov, hC_cov⟩ := LineBundle.exists_landsIn_opens_iff_isUnit (L := L₁)
    (𝟙 (Spec (CommRingCat.of R_H))) hs_u (fun _ K_f _ t _ ↦ by
      by_contra! hall
      let φK : R_H →+* K_f := (Spec.preimage (t ≫ 𝟙 _)).hom
      have h1 : φK (1 : R_H) = 0 := by
        rw [← hu_sum, map_sum φK]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [map_mul φK]
        have hj0 : φK (u_H j) = 0 := by
          have h := hall j
          rwa [hof_spec (u_H j) (t ≫ 𝟙 _)] at h
        rw [hj0, mul_zero]
      rw [map_one φK] at h1
      exact one_ne_zero h1)
  obtain ⟨f₀, hf₀⟩ := LineBundle.exists_hom_isHomogeneousCoords_of_cover (L := L₁) hs_u C_cov
    (fun ht ↦ (hC_cov.1 ht).1) (fun ht ↦ (hC_cov.1 ht).2)
  let f : Spec (CommRingCat.of R_H) ⟶ P := Limits.prod.lift f₀ (specMap algR)
  have hf_fst : f ≫ Limits.prod.fst = f₀ := Limits.prod.lift_fst _ _
  have hf_snd : f ≫ Limits.prod.snd = specMap algR := Limits.prod.lift_snd _ _
  have hf₀_coords {B : CommRingCat} (t : Spec B ⟶ Spec (CommRingCat.of R_H)) :
      (ProjSpace.hyperplaneBundle ι).IsHomogeneousCoords (t ≫ f₀)
        (fun j : ι ↦ (Spec.preimage t).hom (u_H j)) := by
    refine LineBundle.IsHomogeneousCoords.intro (fun j ↦ ?_) (fun j l hj ↦ ?_)
    · constructor
      · intro hj_land
        by_contra hnu
        obtain ⟨P_max, hP_max, hleP⟩ :=
          Ideal.exists_le_maximal (Ideal.span {(Spec.preimage t).hom (u_H j)})
            (Ideal.span_singleton_ne_top hnu)
        let : P_max.IsMaximal := hP_max
        let κP := B ⧸ P_max
        let : Field κP := Ideal.Quotient.field P_max
        let πP : B →+* κP := Ideal.Quotient.mk P_max
        let tP : Spec (CommRingCat.of κP) ⟶ Spec (CommRingCat.of R_H) := specMap πP ≫ t
        obtain ⟨a_c, ha_c⟩ := C_cov.exists_landsIn tP
        have hc := hf₀ a_c (CommRingCat.of κP) tP ha_c
        have hu_eq : (fun k : ι ↦ PointFn.ofSection ((Scheme.ΓSpecIso (CommRingCat.of R_H)).inv (u_H k))
              (CommRingCat.of κP) tP) =
            fun k : ι ↦ (Spec.preimage tP).hom (u_H k) := funext fun k ↦ hof_spec (u_H k) tP
        rw [hu_eq] at hc
        have hunitP : IsUnit ((Spec.preimage tP).hom (u_H j)) :=
          (hc.landsIn_iff_isUnit j).1 (by dsimp only [tP]; rw [Category.assoc]; exact hj_land.comp _)
        have hpreP : (Spec.preimage tP).hom = πP.comp (Spec.preimage t).hom := by
          have h : Spec.preimage tP = Spec.preimage t ≫ CommRingCat.ofHom πP := Spec.map_injective (by
            rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage])
          rw [h]; rfl
        have hmemP : (Spec.preimage t).hom (u_H j) ∈ P_max :=
          hleP (Ideal.subset_span (Set.mem_singleton _))
        have hzP : (Spec.preimage tP).hom (u_H j) = 0 := by
          rw [hpreP, RingHom.comp_apply]
          exact Ideal.Quotient.eq_zero_iff_mem.2 hmemP
        rw [hzP] at hunitP
        exact not_isUnit_zero hunitP
      · intro hj_u
        have htC : LandsIn t (C_cov.opens ((), j)) := hC_cov.2 ⟨landsIn_top, by rwa [hof_spec (u_H j) t]⟩
        have hc := hf₀ ((), j) B t htC
        exact (hc.landsIn_iff_isUnit j).2 (by rwa [hof_spec (u_H j) t])
    · have htC : LandsIn t (C_cov.opens ((), j)) := hC_cov.2 ⟨landsIn_top, by rwa [hof_spec (u_H j) t]⟩
      have hc := hf₀ ((), j) B t htC
      have htr := hc.transition_eq_mul_inverse (by rwa [hof_spec (u_H j) t]) l
      rwa [hof_spec (u_H l) t, hof_spec (u_H j) t] at htr
  have hf_coords {B : CommRingCat} (t : Spec B ⟶ Spec (CommRingCat.of R_H)) :
      N.IsHomogeneousCoords (t ≫ f) (fun j : ι ↦ (Spec.preimage t).hom (u_H j)) := by
    rw [show N = (ProjSpace.hyperplaneBundle ι).pull Limits.prod.fst from rfl,
      LineBundle.IsHomogeneousCoords.pull_iff, Category.assoc, hf_fst]
    exact hf₀_coords t
  have hs_H_comp_f {B : CommRingCat} (u : Spec B ⟶ Spec (CommRingCat.of R_H)) (i : ι)
      (hi : LandsIn (u ≫ f) (N.opens i)) :
      s_H i B (u ≫ f) = Ring.inverse ((Spec.preimage u).hom (u_H i)) := by
    have hc := hf_coords u
    have hu_i : IsUnit ((Spec.preimage u).hom (u_H i)) := (hc.landsIn_iff_isUnit i).1 hi
    have hpre_u : Spec.preimage ((u ≫ f) ≫ Limits.prod.snd) =
        CommRingCat.ofHom algR ≫ Spec.preimage u := Spec.map_injective (by
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Category.assoc, hf_snd])
    dsimp only [s_H]
    rw [hpre_u]
    calc ∑ j : ι, (CommRingCat.ofHom algR ≫ Spec.preimage u).hom (a j) * N.transition i j B (u ≫ f)
        = ∑ j : ι, (Spec.preimage u).hom (algR (a j)) *
            ((Spec.preimage u).hom (u_H j) * Ring.inverse ((Spec.preimage u).hom (u_H i))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hc.transition_eq_mul_inverse hu_i j]; rfl
      _ = (∑ j : ι, (Spec.preimage u).hom (algR (a j) * u_H j)) *
            Ring.inverse ((Spec.preimage u).hom (u_H i)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, mul_assoc]
      _ = (Spec.preimage u).hom (∑ j : ι, algR (a j) * u_H j) *
            Ring.inverse ((Spec.preimage u).hom (u_H i)) := by rw [map_sum]
      _ = Ring.inverse ((Spec.preimage u).hom (u_H i)) := by rw [hu_sum, map_one, one_mul]
  have hf_UH : LandsIn f U_H := hlands_mpr f fun B u i hi ↦ by
    rw [hs_H_comp_f u i hi]
    exact (((hf_coords u).landsIn_iff_isUnit i).1 hi).ringInverse
  let f' : Spec (CommRingCat.of R_H) ⟶ U_H :=
    IsOpenImmersion.lift U_H.ι f (by
      rw [U_H.range_ι]; rintro _ ⟨x, rfl⟩; exact hf_UH (TopologicalSpace.Opens.mem_top x))
  have hf'_fac : f' ≫ U_H.ι = f := IsOpenImmersion.lift_fac ..
  have hs_frame : (N.pull U_H.ι).IsFrame (fun i ↦ (s_H i).pull U_H.ι) :=
    ⟨hs_H.pull U_H.ι, fun i A t ht ↦
      hlands_mp (t ≫ U_H.ι) i (by simp [LandsIn]) (landsIn_preimage.1 ht)⟩
  have hy_ex (j : ι) : ∃ y : Γ(U_H, ⊤),
      ∀ (i : ι) (A : CommRingCat) (t : Spec A ⟶ U_H), LandsIn (t ≫ U_H.ι) (N.opens i) →
        N.transition i j A (t ≫ U_H.ι) = PointFn.ofSection y A t * s_H i A (t ≫ U_H.ι) := by
    obtain ⟨y, hy⟩ := hs_frame.exists_eq_mul ((hN.isLinearSystem.isSection j).pull U_H.ι)
    exact ⟨y, fun i A t hi ↦ hy i A t (landsIn_preimage.2 hi)⟩
  choose y hy using hy_ex
  let rMap : R →+* Γ(U_H, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (U_H.ι ≫ Limits.prod.snd).appTop).hom
  have hrMap_val (r : R) (A : CommRingCat) (t : Spec A ⟶ U_H) :
      PointFn.ofSection (rMap r) A t = (Spec.preimage (t ≫ U_H.ι ≫ Limits.prod.snd)).hom r := by
    change PointFn.ofSection ((U_H.ι ≫ Limits.prod.snd).appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) A t = _
    rw [PointFn.ofSection_appTop]
    exact hof_spec r (t ≫ U_H.ι ≫ Limits.prod.snd)
  have hsec_ext_UH (c₁ c₂ : Γ(U_H, ⊤))
      (heq : ∀ (i : ι) (A : CommRingCat) (t : Spec A ⟶ U_H),
        LandsIn (t ≫ U_H.ι) (N.opens i) → PointFn.ofSection c₁ A t = PointFn.ofSection c₂ A t) :
      c₁ = c₂ := by
    refine TopCat.Presheaf.section_ext U_H.toScheme.sheaf ⊤ c₁ c₂ fun x hx ↦ ?_
    obtain ⟨i, hi⟩ := (N.pull U_H.ι).exists_landsIn (U_H.toScheme.fromSpecStalk x)
    have h1 := heq i _ (U_H.toScheme.fromSpecStalk x) (landsIn_preimage.1 hi)
    rwa [PointFn.ofSection_fromSpecStalk hx c₁, PointFn.ofSection_fromSpecStalk hx c₂] at h1
  have hy_sum : ∑ j : ι, rMap (a j) * y j = 1 := by
    refine hsec_ext_UH _ _ fun i A t hi ↦ ?_
    have hu : IsUnit (s_H i A (t ≫ U_H.ι)) := hs_frame.2 i A t (landsIn_preimage.2 hi)
    apply hu.mul_right_cancel
    rw [PointFn.ofSection_eq landsIn_top, map_sum, Finset.sum_mul]
    calc ∑ j : ι, PointFn.evalSection t landsIn_top (rMap (a j) * y j) * s_H i A (t ≫ U_H.ι)
        = ∑ j : ι, (Spec.preimage (t ≫ U_H.ι ≫ Limits.prod.snd)).hom (a j) *
            (PointFn.ofSection (y j) A t * s_H i A (t ≫ U_H.ι)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_mul, ← PointFn.ofSection_eq landsIn_top (rMap (a j)),
            ← PointFn.ofSection_eq landsIn_top (y j), hrMap_val (a j) A t, mul_assoc]
      _ = ∑ j : ι, (Spec.preimage (t ≫ U_H.ι ≫ Limits.prod.snd)).hom (a j) *
            N.transition i j A (t ≫ U_H.ι) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← hy j i A t hi]
      _ = s_H i A (t ≫ U_H.ι) := by simp only [s_H, Category.assoc]
      _ = PointFn.ofSection (1 : Γ(U_H, ⊤)) A t * s_H i A (t ≫ U_H.ι) := by
          rw [PointFn.ofSection_eq landsIn_top, map_one, one_mul]
  let ψ : R_H →+* Γ(U_H, ⊤) := hyperplaneQuotLift a rMap y hy_sum
  have hψ_alg (r : R) : ψ (algR r) = rMap r := hyperplaneQuotLift_C a rMap y hy_sum r
  have hψ_u (j : ι) : ψ (u_H j) = y j := hyperplaneQuotLift_X a rMap y hy_sum j
  let g' : U_H.toScheme ⟶ Spec (CommRingCat.of R_H) :=
    U_H.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ)
  have hpre_g' {A : CommRingCat} (t : Spec A ⟶ U_H) (r : R_H) :
      (Spec.preimage (t ≫ g')).hom r = PointFn.ofSection (ψ r) A t := by
    let ev : Γ(U_H.toScheme, ⊤) ⟶ A := PointFn.evalSection t landsIn_top
    have hcomp : t ≫ g' = Spec.map (CommRingCat.ofHom ψ ≫ ev) := by
      dsimp only [g']
      rw [← Category.assoc, Spec.map_comp]
      congr 1
      rw [Scheme.toSpecΓ_naturality t]
      dsimp only [ev, PointFn.evalSection]
      rw [Spec.map_comp]
      change (Spec A).toSpecΓ ≫ Spec.map t.appTop =
        Spec.map (Scheme.ΓSpecIso A).hom ≫ Spec.map (t.appLE ⊤ ⊤ landsIn_top)
      have htop : t.appLE ⊤ ⊤ landsIn_top = t.appTop := by
        simp [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      rw [htop]
      congr 1
      have hspec : (Spec A).toSpecΓ = Spec.map (Scheme.ΓSpecIso A).hom := by
        rw [← Spec.map_preimage (Spec A).toSpecΓ]
        congr 1
        have hnat := Scheme.ΓSpecIso_naturality (Spec.preimage (Spec A).toSpecΓ)
        rw [Spec.map_preimage, Scheme.toSpecΓ_appTop] at hnat
        exact (cancel_epi (Scheme.ΓSpecIso Γ(Spec A, ⊤)).hom).1 hnat.symm
      exact hspec
    rw [hcomp, Spec.preimage_map]
    change ev (ψ r) = _
    exact (PointFn.ofSection_eq landsIn_top (ψ r)).symm
  have hfg : f' ≫ g' = 𝟙 (Spec (CommRingCat.of R_H)) := by
    rw [← Spec.map_preimage (f' ≫ g'), ← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    refine hyperplaneQuotRing_ringHom_ext a (fun r ↦ ?_) (fun j ↦ ?_)
    · change (Spec.preimage (f' ≫ g')).hom (algR r) = algR r
      rw [hpre_g' f' (algR r), hψ_alg r, hrMap_val r _ f', ← Category.assoc, hf'_fac, hf_snd,
        specMap, Spec.preimage_map]
      rfl
    · change (Spec.preimage (f' ≫ g')).hom (u_H j) = u_H j
      rw [hpre_g' f' (u_H j), hψ_u j]
      have hsec_eq : f'.appTop (y j) = (Scheme.ΓSpecIso (CommRingCat.of R_H)).inv (u_H j) := by
        refine TopCat.Presheaf.section_ext (Spec (CommRingCat.of R_H)).sheaf ⊤ _ _ fun x hx ↦ ?_
        let sx := (Spec (CommRingCat.of R_H)).fromSpecStalk x
        obtain ⟨a_c, ha_c⟩ := C_cov.exists_landsIn sx
        have hi_land : LandsIn (sx ≫ f) (N.opens a_c.2) :=
          ((hf_coords sx).landsIn_iff_isUnit a_c.2).2 (by rw [← hof_spec (u_H a_c.2) sx]; exact (hC_cov.1 ha_c).2)
        have hu_i : IsUnit ((Spec.preimage sx).hom (u_H a_c.2)) :=
          ((hf_coords sx).landsIn_iff_isUnit a_c.2).1 hi_land
        have h1 : PointFn.ofSection (f'.appTop (y j)) _ sx = PointFn.ofSection (y j) _ (sx ≫ f') :=
          PointFn.ofSection_appTop f' (y j) _ sx
        have h2 : PointFn.ofSection (y j) _ (sx ≫ f') * s_H a_c.2 _ (sx ≫ f) =
            N.transition a_c.2 j _ (sx ≫ f) := by
          have h := hy j a_c.2 _ (sx ≫ f') (by rwa [Category.assoc, hf'_fac])
          rw [Category.assoc, hf'_fac] at h
          exact h.symm
        rw [hs_H_comp_f sx a_c.2 hi_land, (hf_coords sx).transition_eq_mul_inverse hu_i j] at h2
        have h3 := hu_i.ringInverse.mul_right_cancel h2
        rw [← h1, ← hof_spec (u_H j) sx] at h3
        rwa [PointFn.ofSection_fromSpecStalk hx, PointFn.ofSection_fromSpecStalk hx] at h3
      have hval := PointFn.ofSection_appTop f' (y j) (CommRingCat.of R_H) (𝟙 (Spec (CommRingCat.of R_H)))
      rw [Category.id_comp, hsec_eq,
        hof_spec (C := CommRingCat.of R_H) (u_H j) (𝟙 (Spec (CommRingCat.of R_H)))] at hval
      have hid : Spec.preimage (𝟙 (Spec (CommRingCat.of R_H))) = 𝟙 (CommRingCat.of R_H) :=
        Spec.map_injective (by rw [Spec.map_preimage, Spec.map_id])
      rw [hid] at hval
      exact hval.symm
  have hgf : g' ≫ f' = 𝟙 U_H.toScheme := by
    apply (cancel_mono U_H.ι).1
    rw [Category.assoc, hf'_fac, Category.id_comp]
    refine hom_ext_of_cover (N.pull U_H.ι) fun i A t ht ↦ ?_
    have hi : LandsIn (t ≫ U_H.ι) (N.opens i) := landsIn_preimage.1 ht
    have hbase : (t ≫ g' ≫ f) ≫ Limits.prod.snd = (t ≫ U_H.ι) ≫ Limits.prod.snd := by
      rw [Category.assoc, Category.assoc, hf_snd, Category.assoc]
      have hL : t ≫ g' ≫ specMap algR = Spec.map (CommRingCat.ofHom algR ≫ Spec.preimage (t ≫ g')) := by
        rw [Spec.map_comp, Spec.map_preimage, Category.assoc]; rfl
      change t ≫ g' ≫ specMap algR = t ≫ U_H.ι ≫ Limits.prod.snd
      rw [hL, ← Spec.map_preimage (t ≫ U_H.ι ≫ Limits.prod.snd)]
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
      change (Spec.preimage (t ≫ g')).hom (algR r) = _
      rw [hpre_g' t (algR r), hψ_alg r, hrMap_val r A t]
    have hcoords_L : N.IsHomogeneousCoords (t ≫ g' ≫ f) (fun j : ι ↦ PointFn.ofSection (y j) A t) := by
      have hc := hf_coords (t ≫ g')
      rw [Category.assoc] at hc
      have hfun : (fun j : ι ↦ (Spec.preimage (t ≫ g')).hom (u_H j)) =
          fun j : ι ↦ PointFn.ofSection (y j) A t :=
        funext fun j ↦ by rw [hpre_g' t (u_H j), hψ_u j]
      rwa [hfun] at hc
    have hcoords_R : N.IsHomogeneousCoords (t ≫ U_H.ι) (fun j : ι ↦ PointFn.ofSection (y j) A t) := by
      have hc0 := hN.isLinearSystem.isHomogeneousCoords_transition hi
      have hu : IsUnit (s_H i A (t ≫ U_H.ι)) := hs_frame.2 i A t ht
      have hsc : (fun j : ι ↦ PointFn.ofSection (y j) A t) =
          Ring.inverse (s_H i A (t ≫ U_H.ι)) • (fun j : ι ↦ N.transition i j A (t ≫ U_H.ι)) := by
        funext j
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hy j i A t hi, mul_left_comm, Ring.inverse_mul_cancel _ hu, mul_one]
      rw [hsc]
      exact hc0.smul hu.ringInverse
    exact (hN.eq_of_isHomogeneousCoords hbase.symm hcoords_R hcoords_L ⟨i, hi⟩).symm
  have : IsIso g' := ⟨f', hgf, hfg⟩
  exact ⟨U_H, isAffine_of_isAffineHom g', hlands_mp, hlands_mpr⟩

/-- **Global affine origin open from ANY projective embedding over `Spec (𝓞 K)` (abstract abelian
scheme version):** given any `A / Spec (𝓞 K)` (`[AddObj A]`) and ANY `N : LineBundle A.left ι`
(`[Finite ι]`) with `hN : N.IsProjEmbedding A.hom`, there exists a finite number-field extension
`K' ≥ K` such that on the base-changed scheme `A' := A ×_{Spec (𝓞 K)} Spec (𝓞 K')`, there is an
affine open `W₀ : A'.left.Opens` containing the ENTIRE integral zero section
`0 : Spec (𝓞 K') ⟶ A'` (`IsAffineOpen W₀ ∧ LandsIn 0.left W₀`)! -/
theorem exists_overfield_affineOpen_containing_zero_of_isProjEmbedding
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (A : Over (Spec (CommRingCat.of (𝓞 K)))) [AddObj A]
    {ι : Type} [Finite ι] {N : LineBundle A.left ι} (hN : N.IsProjEmbedding A.hom) :
    ∃ (K' : IntermediateField ℚ ℂ) (_ : NumberField K') (hKK' : K ≤ K'),
      let b := specMap (ringOfIntegersIncl hKK')
      let A' := (Over.pullback b).obj A
      ∃ W₀ : A'.left.Opens,
        IsAffineOpen W₀ ∧
        LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K')))) ⟶ A').left W₀ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let o : Spec (CommRingCat.of (𝓞 K)) ⟶ A.left :=
    (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ A).left
  obtain ⟨K', _, hKK', r, hr⟩ := exists_overfield_isFrame_lineBundle_spec (N.pull o)
  let b : Spec (CommRingCat.of (𝓞 K')) ⟶ Spec (CommRingCat.of (𝓞 K)) :=
    specMap (ringOfIntegersIncl hKK')
  let A' := (Over.pullback b).obj A
  let p : (Over.map b).obj A' ⟶ A := (Over.mapPullbackAdj b).counit.app A
  have hpb : IsPullback p.left A'.hom A.hom b := IsPullback.of_hasPullback A.hom b
  let N' : LineBundle A'.left ι := N.pull p.left
  have hN' : N'.IsProjEmbedding A'.hom := hN.of_isPullback hpb
  let o' : Spec (CommRingCat.of (𝓞 K')) ⟶ A'.left :=
    (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K')))) ⟶ A').left
  have ho'_comp : o' ≫ p.left = b ≫ o := by
    have hbc : IsGroupBaseChange (R := ℤ) b p :=
      New.Variety.isGroupBaseChange_counit (O := ℤ) b (A := A)
    have hz := hbc.push_zero (u := 𝟙 (Spec (CommRingCat.of (𝓞 K')))) (w := b) (Category.id_comp b)
    exact (congrArg Over.Hom.left hz).trans rfl
  have hr' : (N'.pull o').IsFrame r := by
    dsimp only [N']
    rwa [← LineBundle.pull_comp, ho'_comp, LineBundle.pull_comp]
  -- Express each linear-system coordinate section `N'.transition _ j` along `o'` in terms of the global frame `r`!
  have hc_ex (j : ι) : ∃ c : 𝓞 K',
      ∀ (i : ι) (B : CommRingCat) (t : Spec B ⟶ Spec (CommRingCat.of (𝓞 K'))),
        LandsIn (t ≫ o') (N'.opens i) →
          N'.transition i j B (t ≫ o') = (Spec.preimage t).hom c * r i B t := by
    obtain ⟨cΓ, hcΓ⟩ := hr'.exists_eq_mul ((hN'.isLinearSystem.isSection j).pull o')
    let c : 𝓞 K' := (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K'))).hom cΓ
    refine ⟨c, fun i B t hi ↦ ?_⟩
    have h1 := hcΓ i B t (landsIn_preimage.2 hi)
    have h2 : PointFn.ofSection cΓ B t = (Spec.preimage t).hom c := by
      have hinv : cΓ = (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K'))).inv c := by
        dsimp only [c]; rw [Iso.hom_inv_id_apply]
      rw [hinv]
      conv_lhs => rw [← Spec.map_preimage t]
      exact PointFn.ofSection_ΓSpecIso_inv (Spec.preimage t) c
    simpa only [PointFn.pull, Pi.mul_apply, h2] using h1
  choose c hc using hc_ex
  -- `Ideal.span (Set.range c) = ⊤` because at every maximal ideal `P` of `𝓞 K'`, `o'(P)` lands in some `N'.opens i`!
  have hc_span : Ideal.span (Set.range c) = ⊤ := by
    by_contra hne
    obtain ⟨P, hP_max, hleP⟩ := Ideal.exists_le_maximal _ hne
    let : P.IsMaximal := hP_max
    let κP := 𝓞 K' ⧸ P
    let : Field κP := Ideal.Quotient.field P
    let πP : 𝓞 K' →+* κP := Ideal.Quotient.mk P
    obtain ⟨i, hi⟩ := N'.exists_landsIn (specMap πP ≫ o')
    have h1 := hc i i (CommRingCat.of κP) (specMap πP) hi
    rw [N'.transition_self i (CommRingCat.of κP) (specMap πP ≫ o') hi] at h1
    have hpre : (Spec.preimage (specMap πP)).hom = πP := by rw [specMap, Spec.preimage_map]; rfl
    rw [hpre] at h1
    have hcP : c i ∈ P := hleP (Ideal.subset_span ⟨i, rfl⟩)
    have hzero : πP (c i) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hcP
    rw [hzero, zero_mul] at h1
    exact one_ne_zero h1
  -- Partition of unity `∑ j, a j * c j = 1` in `𝓞 K'`!
  have ha_ex : ∃ a : ι → 𝓞 K', ∑ j : ι, a j * c j = 1 := by
    have h1 : (1 : 𝓞 K') ∈ Ideal.span (Set.range c) := hc_span.symm ▸ trivial
    rw [Ideal.mem_span_range_iff_exists_fun] at h1
    obtain ⟨a, ha⟩ := h1
    exact ⟨a, by simpa only [smul_eq_mul] using ha⟩
  obtain ⟨a, ha_sum⟩ := ha_ex
  -- Pull back the affine hyperplane complement `U_H ⊆ ProjSpace ι ⨯ Spec (𝓞 K')` along `j : A' ⟶ ProjSpace ι ⨯ Spec (𝓞 K')`!
  obtain ⟨j_emb, hj_closed, hj_snd, hj_pull⟩ := hN'.exists_isClosedImmersion
  obtain ⟨U_H, hU_H_aff, -, hU_H_mpr⟩ := isAffineOpen_hyperplaneComplement a
  let W₀ : A'.left.Opens := j_emb ⁻¹ᵁ U_H
  have hW₀_aff : IsAffineOpen W₀ := hU_H_aff.preimage j_emb
  have h0_W₀ : LandsIn o' W₀ := by
    refine landsIn_preimage.2 (hU_H_mpr (o' ≫ j_emb) fun B u i hi ↦ ?_)
    have h_based : o' ≫ A'.hom = 𝟙 _ := (0 : Over.mk (𝟙 _) ⟶ A').w
    have hpre_snd : Spec.preimage ((u ≫ o' ≫ j_emb) ≫ Limits.prod.snd) = Spec.preimage u := by
      rw [Category.assoc, Category.assoc, hj_snd, h_based, Category.comp_id]
    have hi_N' : LandsIn (u ≫ o') (N'.opens i) := by
      rw [← hj_pull]; exact landsIn_preimage.2 (by rwa [Category.assoc])
    have htr_eq (k : ι) :
        ((ProjSpace.hyperplaneBundle ι).pull Limits.prod.fst).transition i k B (u ≫ o' ≫ j_emb) =
          N'.transition i k B (u ≫ o') := by
      rw [← hj_pull]; change _ = ((ProjSpace.hyperplaneBundle ι).pull Limits.prod.fst).transition i k B ((u ≫ o') ≫ j_emb)
      rw [Category.assoc]
    have hsum :
        ∑ k : ι, (Spec.preimage ((u ≫ o' ≫ j_emb) ≫ Limits.prod.snd)).hom (a k) *
          ((ProjSpace.hyperplaneBundle ι).pull Limits.prod.fst).transition i k B (u ≫ o' ≫ j_emb) =
        r i B u := by
      rw [hpre_snd]
      calc ∑ k : ι, (Spec.preimage u).hom (a k) *
              ((ProjSpace.hyperplaneBundle ι).pull Limits.prod.fst).transition i k B (u ≫ o' ≫ j_emb)
          = ∑ k : ι, (Spec.preimage u).hom (a k) * ((Spec.preimage u).hom (c k) * r i B u) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [htr_eq k, hc k i B u hi_N']
        _ = (∑ k : ι, (Spec.preimage u).hom (a k * c k)) * r i B u := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, mul_assoc]
        _ = (Spec.preimage u).hom (∑ k : ι, a k * c k) * r i B u := by rw [map_sum]
        _ = r i B u := by rw [ha_sum, map_one, one_mul]
    rw [hsum]
    exact hr'.2 i B u (landsIn_preimage.2 hi_N')
  exact ⟨K', inferInstance, hKK', W₀, hW₀_aff, h0_W₀⟩

/-- **Global affine origin open on `ERH.canonicalCMStageOver` from ANY projective embedding over
`Spec (𝓞 K)`:** given ANY `K ≥ ERH.canonicalCMStageField P s` and ANY projective embedding
`hN : N.IsProjEmbedding (ERH.canonicalCMStageOver P s K hK).principal.group.hom`, produces a finite
extension `K' ≥ K` and an affine open `W₀` of `(ERH.canonicalCMStageOver P s K' _).principal.group`
containing the ENTIRE integral zero section (`IsAffineOpen W₀ ∧ LandsIn 0.left W₀`)! -/
theorem exists_affineOpen_containing_zero_of_isProjEmbedding
    (P : Parameters k) (s : ℕ)
    {K : IntermediateField ℚ ℂ} [NumberField K] (hK : ERH.canonicalCMStageField P s ≤ K)
    {ι : Type} [Finite ι]
    {N : LineBundle (ERH.canonicalCMStageOver P s K hK).principal.group.left ι}
    (hN : N.IsProjEmbedding (ERH.canonicalCMStageOver P s K hK).principal.group.hom) :
    ∃ (K' : IntermediateField ℚ ℂ) (_ : NumberField K') (hKK' : K ≤ K'),
      let G' := ERH.canonicalCMStageOver P s K' (hK.trans hKK')
      ∃ W₀ : G'.principal.group.left.Opens,
        IsAffineOpen W₀ ∧
        LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K')))) ⟶ G'.principal.group).left W₀ := by
  let G := ERH.canonicalCMStageOver P s K hK
  obtain ⟨K', _, hKK', W_pb, hW_pb_aff, h0_W_pb⟩ :=
    exists_overfield_affineOpen_containing_zero_of_isProjEmbedding G.principal.group hN
  let G' := ERH.canonicalCMStageOver P s K' (hK.trans hKK')
  let b := specMap (ringOfIntegersIncl hKK')
  let : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  let : ModuleObj (𝓞 (P.E s)) G'.principal.group := G'.action
  obtain ⟨p, hp, -⟩ := canonicalCMStageOver_isGroupBaseChange_between P s hK hKK'
  let A' := (Over.pullback b).obj G.principal.group
  let c_pb : (Over.map b).obj A' ⟶ G.principal.group := (Over.mapPullbackAdj b).counit.app G.principal.group
  have hpb_A' : IsPullback c_pb.left A'.hom G.principal.group.hom b :=
    IsPullback.of_hasPullback G.principal.group.hom b
  let e_left : G'.principal.group.left ⟶ A'.left := hpb_A'.lift p.left G'.principal.group.hom hp.isPullback.w
  have he_fst : e_left ≫ c_pb.left = p.left := hpb_A'.lift_fst ..
  have he_snd : e_left ≫ A'.hom = G'.principal.group.hom := hpb_A'.lift_snd ..
  have he_iso : IsIso e_left := by
    let e_inv : A'.left ⟶ G'.principal.group.left := hp.isPullback.lift c_pb.left A'.hom hpb_A'.w
    have he_inv_fst : e_inv ≫ p.left = c_pb.left := hp.isPullback.lift_fst ..
    have he_inv_snd : e_inv ≫ G'.principal.group.hom = A'.hom := hp.isPullback.lift_snd ..
    refine ⟨e_inv, ?_, ?_⟩
    · apply hp.isPullback.hom_ext
      · rw [Category.assoc, he_inv_fst, he_fst, Category.id_comp]
      · rw [Category.assoc, he_inv_snd, he_snd, Category.id_comp]
    · apply hpb_A'.hom_ext
      · rw [Category.assoc, he_fst, he_inv_fst, Category.id_comp]
      · rw [Category.assoc, he_snd, he_inv_snd, Category.id_comp]
  have he_zero : (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K')))) ⟶ G'.principal.group).left ≫ e_left =
      (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K')))) ⟶ A').left := by
    have h1 : (0 : Over.mk (𝟙 _) ⟶ G'.principal.group).left ≫ p.left =
        b ≫ (0 : Over.mk (𝟙 _) ⟶ G.principal.group).left :=
      (congrArg Over.Hom.left (hp.push_zero (u := 𝟙 _) (w := b) (Category.id_comp b))).trans rfl
    have h2 : (0 : Over.mk (𝟙 _) ⟶ A').left ≫ c_pb.left =
        b ≫ (0 : Over.mk (𝟙 _) ⟶ G.principal.group).left := by
      let : ModuleObj ℤ G.principal.group := New.instModuleObjInt
      have hbc_A' : IsGroupBaseChange (R := ℤ) b c_pb :=
        New.Variety.isGroupBaseChange_counit (O := ℤ) b (A := G.principal.group)
      exact (congrArg Over.Hom.left (hbc_A'.push_zero (u := 𝟙 _) (w := b) (Category.id_comp b))).trans rfl
    apply hpb_A'.hom_ext
    · rw [Category.assoc, he_fst, h1, h2]
    · rw [Category.assoc, he_snd, (0 : Over.mk (𝟙 _) ⟶ G'.principal.group).w,
        (0 : Over.mk (𝟙 _) ⟶ A').w]
  let W₀ : G'.principal.group.left.Opens := e_left ⁻¹ᵁ W_pb
  have : IsAffineHom e_left := inferInstance
  refine ⟨K', inferInstance, hKK', W₀, hW_pb_aff.preimage e_left, ?_⟩
  exact landsIn_preimage.2 (by rw [he_zero]; exact h0_W_pb)

/-! ### §4C. All-Prime 1D Column Primitivity on `M_tan` & `C.X₀`, Automatic `SplitUnitAt`, & End-to-End Assemblies -/

/-- **All-prime 1D column primitivity + all-prime integrality + unramified/split unit Jacobian det
on `M_tan`:** propagates `exists_norm_eigenToBasis_col_eq_one_all_primes` through `A_int ∈ GL_g(𝓞 K)`
(`M_tan = A_int * M_eig`, `A_int_inv * A_int = 1`) to prove that for EVERY prime `p` (including
ramified primes and `p = 2`!), EVERY `[PadicPlace p]`, and EVERY `τ : P.Φ s`,
`∃ j : P.Φ s, ‖ιₚ (K.val (algebraMap (𝓞 K) K (M_tan j τ)))‖ = 1`! -/
theorem _root_.ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.exists_integral_primitive_tangentMatrix_of_free_lieLattice
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : MarkedPrincipalCMStage P s K)
    (hK_split : ∀ (a : 𝓞 (P.E s)) (τ : P.Φ s), Φ τ (a : P.E s) ∈ K)
    (V_e : G.principal.group.left.Opens) (z_e : P.Φ s → Γ(G.principal.group.left, V_e))
    (t_e : P.Φ s → ℂ) (ht_e : ∀ τ, t_e τ ≠ 0)
    (hz_e : letI := G.action; IsLieChart G.principal.group (New.Arakelov.genericBase K) V_e z_e
      (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦ ⟨Φ τ (a : P.E s), hK_split a τ⟩))
    (hder_e : ∀ i j : P.Φ s,
      fderiv ℂ (fun v : P.Φ s × Unit → ℂ ↦
          PointFn.ofSection (z_e i) (CommRingCat.of ℂ) (G.chart.expMap v).left) 0
        (Pi.single (j, ()) 1) = if i = j then (t_e j)⁻¹ else 0)
    (b_lat : Module.Basis (P.Φ s) (𝓞 K) (New.Arakelov.lieLattice G.principal.group z_e))
    (c_eig : P.Φ s → K) (hc_eig_ne : ∀ τ, c_eig τ ≠ 0)
    (hc_eig_iff : ∀ (τ : P.Φ s) (x : K),
      Pi.single τ x ∈ New.Arakelov.lieLattice G.principal.group z_e ↔
        ∃ a : 𝓞 K, x = algebraMap (𝓞 K) K a * c_eig τ)
    (V : G.principal.group.left.Opens)
    (z : P.Φ s → Γ(G.principal.group.left, V))
    (hz : IsEtaleChart G.principal.group.hom V z)
    (h0_V : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left V) :
    let s_upper : P.Φ s → ℂ := fun τ ↦ K.val (c_eig τ) * t_e τ
    ∃ M_tan : Matrix (P.Φ s) (P.Φ s) (𝓞 K),
      M_tan.det ≠ 0 ∧
      (∀ τ j : P.Φ s,
        deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
            (G.chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 =
          K.val (algebraMap (𝓞 K) K (M_tan j τ))) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
        ∃ j : P.Φ s, ‖ιₚ (K.val (algebraMap (𝓞 K) K (M_tan j τ)))‖ = 1) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ¬ (p : ℤ) ∣ NumberField.discr (P.E s) →
        ‖ιₚ (K.val (algebraMap (𝓞 K) K M_tan.det))‖ = 1) := by
  classical
  intro s_upper
  let : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  let : ModuleObj (𝓞 (P.E s)) (G.principal.model G.parallelogram).group := G.action
  have hdim : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) G.principal.group.hom :=
    (G.hasMarkedThetaPowers P s).relativeDimension
  have hc_mem (τ : P.Φ s) : Pi.single τ (c_eig τ) ∈ New.Arakelov.lieLattice G.principal.group z_e :=
    (hc_eig_iff τ (c_eig τ)).2 ⟨1, by simp⟩
  let M_eig : Matrix (P.Φ s) (P.Φ s) (𝓞 K) :=
    Matrix.of fun i τ ↦ b_lat.repr ⟨Pi.single τ (c_eig τ), hc_mem τ⟩ i
  have h0_one : LandsIn (0 : Over.mk (specMap (algebraMap (𝓞 K) (Localization.Away (1 : 𝓞 K)))) ⟶
      G.principal.group).left V := by
    rw [← New.Arakelov.comp_zeroSection]
    exact h0_V.comp _
  obtain ⟨m_z, hz_lie, M_1, M_1_inv, hM_mul_inv, hM_inv_mul, hM_mem, hM_inv_mem, hch_eig, -⟩ :=
    exists_local_chartChange_matrix_awaySubring (M := G.principal.model G.parallelogram) hdim
      hK_split V_e z_e hz_e b_lat c_eig hc_eig_ne hc_mem (1 : 𝓞 K) one_ne_zero V z hz h0_one
  have hmem_one (x : K) (hx : x ∈ awaySubring (𝓞 K) K (1 : 𝓞 K)) :
      ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = x := by
    obtain ⟨n, a, ha⟩ := hx
    exact ⟨a, by simpa using ha⟩
  choose M_int hM_int using fun i j ↦ hmem_one (M_1 i j) (hM_mem i j)
  choose M_int_inv hM_int_inv using fun i j ↦ hmem_one (M_1_inv i j) (hM_inv_mem i j)
  let A_int : Matrix (P.Φ s) (P.Φ s) (𝓞 K) := Matrix.of M_int
  let A_int_inv : Matrix (P.Φ s) (P.Φ s) (𝓞 K) := Matrix.of M_int_inv
  have hA_map : A_int.map (algebraMap (𝓞 K) K) = M_1 := by
    apply Matrix.ext; intro i j; exact hM_int i j
  have hA_inv_map : A_int_inv.map (algebraMap (𝓞 K) K) = M_1_inv := by
    apply Matrix.ext; intro i j; exact hM_int_inv i j
  have hA_mul_inv : A_int * A_int_inv = 1 := by
    apply Matrix.ext; intro i j
    apply IsFractionRing.injective (𝓞 K) K
    have h1 := congrFun (congrFun hM_mul_inv i) j
    rw [← hA_map, ← hA_inv_map, ← Matrix.map_mul] at h1
    simpa [Matrix.one_apply] using h1
  have hA_inv_mul : A_int_inv * A_int = 1 := by
    apply Matrix.ext; intro i j
    apply IsFractionRing.injective (𝓞 K) K
    have h1 := congrFun (congrFun hM_inv_mul i) j
    rw [← hA_map, ← hA_inv_map, ← Matrix.map_mul] at h1
    simpa [Matrix.one_apply] using h1
  let M_tan : Matrix (P.Φ s) (P.Φ s) (𝓞 K) := A_int * M_eig
  have hdet_A_unit : IsUnit A_int.det :=
    isUnit_iff_exists_inv.2 ⟨A_int_inv.det, by rw [← Matrix.det_mul, hA_mul_inv, Matrix.det_one]⟩
  have hM_eig_det_ne : M_eig.det ≠ 0 := by
    intro h0
    let B_mat : Matrix (P.Φ s) (P.Φ s) K := Matrix.of fun i j ↦ (b_lat j).1 i
    have hB_mul : B_mat * M_eig.map (algebraMap (𝓞 K) K) = Matrix.diagonal c_eig := by
      apply Matrix.ext; intro i τ
      have hsum : ∑ j : P.Φ s, b_lat.repr ⟨Pi.single τ (c_eig τ), hc_mem τ⟩ j • b_lat j =
          ⟨Pi.single τ (c_eig τ), hc_mem τ⟩ := b_lat.sum_repr _
      have hval := congrFun (congrArg Subtype.val hsum) i
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        Algebra.smul_def, Pi.single_apply] at hval
      change ∑ j : P.Φ s, (b_lat j).1 i * algebraMap (𝓞 K) K (M_eig j τ) = Matrix.diagonal c_eig i τ
      rw [Matrix.diagonal_apply]
      have hsw : ∑ j : P.Φ s, (b_lat j).1 i * algebraMap (𝓞 K) K (M_eig j τ) =
          ∑ j : P.Φ s, algebraMap (𝓞 K) K (b_lat.repr ⟨Pi.single τ (c_eig τ), hc_mem τ⟩ j) * (b_lat j).1 i :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hsw, hval]
      by_cases h : i = τ
      · subst h; simp
      · simp [h]
    have hdet := congrArg Matrix.det hB_mul
    rw [Matrix.det_mul, Matrix.det_diagonal] at hdet
    have hmap_det : (M_eig.map (algebraMap (𝓞 K) K)).det = algebraMap (𝓞 K) K M_eig.det :=
      (RingHom.map_det (algebraMap (𝓞 K) K) M_eig).symm
    rw [hmap_det, h0, map_zero, mul_zero] at hdet
    exact Finset.prod_ne_zero_iff.2 (fun τ _ ↦ hc_eig_ne τ) hdet.symm
  have hdet_tan_ne : M_tan.det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hdet_A_unit.ne_zero hM_eig_det_ne
  have hderiv (τ j : P.Φ s) :
      deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
          (G.chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 =
        K.val (algebraMap (𝓞 K) K (M_tan j τ)) := by
    let v_τ : P.Φ s × Unit → ℂ := Pi.single (τ, ()) (s_upper τ)
    have hpath (c : ℂ) : (fun y : P.Φ s × Unit ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)) =
        c • v_τ := by
      ext ⟨i, ⟨⟩⟩
      by_cases hi : i = τ
      · subst hi; simp [v_τ, mul_comm]
      · simp [v_τ, hi]
    simp_rw [hpath]
    have h_fderiv (i : P.Φ s) :
        fderiv ℂ (fun w ↦ PointFn.ofSection (z_e i) (CommRingCat.of ℂ) (G.chart.expMap w).left) 0 v_τ =
          K.val ((Pi.single τ (c_eig τ) : P.Φ s → K) i) := by
      have hv_sm : v_τ = s_upper τ • Pi.single (τ, ()) (1 : ℂ) := by
        ext ⟨l, ⟨⟩⟩; by_cases hl : l = τ <;> simp [v_τ, hl]
      rw [hv_sm, map_smul, smul_eq_mul, hder_e i τ]
      by_cases hi : i = τ
      · subst hi
        simp only [↓reduceIte, Pi.single_eq_same, s_upper]
        field_simp [ht_e i]
      · simp [hi]
    have hder_eq := deriv_ofSection_eq_chartChange K.val.toRingHom G.chart.expMap
      (G.chart.holomorphic 0) hz_e hz_lie v_τ (Pi.single τ (c_eig τ)) h_fderiv j
    refine hder_eq.trans ?_
    rw [hch_eig τ j, ← hA_map, ← Matrix.map_mul]
    rfl
  -- All-prime 1D column primitivity of `M_tan = A_int * M_eig`!
  have hprim_tan (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s) :
      ∃ j : P.Φ s, ‖ιₚ (K.val (algebraMap (𝓞 K) K (M_tan j τ)))‖ = 1 := by
    obtain ⟨i₀, hi₀⟩ := exists_norm_eigenToBasis_col_eq_one_all_primes G V_e z_e
      b_lat c_eig hc_eig_ne hc_eig_iff p τ
    by_contra! hlt_all
    have hlt_strict (j : P.Φ s) : ‖ιₚ (K.val (algebraMap (𝓞 K) K (M_tan j τ)))‖ < 1 :=
      lt_of_le_of_ne (New.norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom) (M_tan j τ)) (hlt_all j)
    have hMeig_eq : M_eig i₀ τ = ∑ j : P.Φ s, A_int_inv i₀ j * M_tan j τ := by
      have h := congrFun (congrFun (show A_int_inv * M_tan = M_eig by
        dsimp only [M_tan]; rw [← Matrix.mul_assoc, hA_inv_mul, Matrix.one_mul]) i₀) τ
      exact h.symm
    have hnorm_lt : ‖ιₚ (K.val (algebraMap (𝓞 K) K (M_eig i₀ τ)))‖ < 1 := by
      rw [hMeig_eq, map_sum, map_sum, map_sum]
      have hterm_lt (j : P.Φ s) :
          ‖ιₚ (K.val (algebraMap (𝓞 K) K (A_int_inv i₀ j * M_tan j τ)))‖ < 1 := by
        rw [map_mul, map_mul, map_mul, norm_mul]
        calc ‖ιₚ (K.val (algebraMap (𝓞 K) K (A_int_inv i₀ j)))‖ *
                ‖ιₚ (K.val (algebraMap (𝓞 K) K (M_tan j τ)))‖
            ≤ 1 * ‖ιₚ (K.val (algebraMap (𝓞 K) K (M_tan j τ)))‖ :=
              mul_le_mul_of_nonneg_right
                (New.norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom) (A_int_inv i₀ j))
                (norm_nonneg _)
          _ < 1 := by rw [one_mul]; exact hlt_strict j
      have hsum_lt (S : Finset (P.Φ s)) :
          ‖∑ j ∈ S, ιₚ (K.val (algebraMap (𝓞 K) K (A_int_inv i₀ j * M_tan j τ)))‖ < 1 := by
        induction S using Finset.induction_on with
        | empty => simp
        | insert j S hj ih =>
          rw [Finset.sum_insert hj]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hterm_lt j) ih)
      exact hsum_lt Finset.univ
    exact hnorm_lt.ne hi₀
  have hdet_norm (p : ℕ) [Fact p.Prime] [PadicPlace p]
      (hdiscr : ¬ (p : ℤ) ∣ NumberField.discr (P.E s)) :
      ‖ιₚ (K.val (algebraMap (𝓞 K) K M_tan.det))‖ = 1 := by
    have hA_norm : ‖ιₚ (K.val (algebraMap (𝓞 K) K A_int.det))‖ = 1 := by
      have h1 : ‖ιₚ (K.val (algebraMap (𝓞 K) K A_int.det))‖ ≤ 1 :=
        New.norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom) A_int.det
      have h2 : ‖ιₚ (K.val (algebraMap (𝓞 K) K A_int_inv.det))‖ ≤ 1 :=
        New.norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom) A_int_inv.det
      have hprod : ‖ιₚ (K.val (algebraMap (𝓞 K) K A_int.det))‖ *
          ‖ιₚ (K.val (algebraMap (𝓞 K) K A_int_inv.det))‖ = 1 := by
        rw [← norm_mul, ← map_mul, ← map_mul, ← map_mul, ← Matrix.det_mul, hA_mul_inv,
          Matrix.det_one, map_one, map_one, map_one, norm_one]
      nlinarith [norm_nonneg (ιₚ (K.val (algebraMap (𝓞 K) K A_int.det))),
        norm_nonneg (ιₚ (K.val (algebraMap (𝓞 K) K A_int_inv.det)))]
    have hMeig_norm :=
      norm_det_eigenToBasis_eq_one_of_not_dvd_discr G hK_split V_e z_e hz_e b_lat c_eig
        hc_eig_ne hc_eig_iff p hdiscr
    change ‖ιₚ (K.val (algebraMap (𝓞 K) K (A_int * M_eig).det))‖ = 1
    rw [Matrix.det_mul, map_mul, map_mul, map_mul, norm_mul, hA_norm, one_mul]
    exact hMeig_norm
  exact ⟨M_tan, hdet_tan_ne, hderiv, hprim_tan, hdet_norm⟩

/-- **All-prime 1D-column-primitive `ERH.JointStageChartData` from ONE affine origin open `W₀`:**
upgrades `exists_jointStageChartData_of_affineOpen` to ALSO export all-prime 1D column primitivity
`∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s), ∃ i : P.Φ s, ‖ιₚ (C.chartField.val (coeff (Finsupp.single τ 1) (C.X₀ i)))‖ = 1`
(every prime `p`, including ramified primes and `p = 2`!), directly supplying `h_int_p` + `h_prim_p`
for `HasPrimitiveJointAxesAt` (`C-DIV-GOOD`, `C-HEIGHT-SUM`, `C-HEIGHT-SCALE`, `C-CONJ`, `C-LOWER-H1`)! -/
theorem exists_jointStageChartData_of_affineOpen_primitive (P : Parameters k) (s : ℕ) :
    ∃ (K₀ : IntermediateField ℚ ℂ) (_ : NumberField K₀) (hK₀ : ERH.canonicalCMStageField P s ≤ K₀)
      (s_upper : P.Φ s → ℂ),
      (∀ τ : P.Φ s, s_upper τ ≠ 0) ∧
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (hK₀K : K₀ ≤ K),
        let G := ERH.canonicalCMStageOver P s K (hK₀.trans hK₀K)
        ∀ (W₀ : G.principal.group.left.Opens) (_ : IsAffineOpen W₀)
          (_ : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left W₀),
          ∃ C : ERH.JointStageChartData P s,
            C.chartField = K ∧
            C.s_upper = s_upper ∧
            ERH.JointStageTangentData P s C ∧
            (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
              ‖ιₚ (C.chartField.val (coeff (Finsupp.single τ 1) (C.X₀ i)))‖ ≤ 1) ∧
            (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
              ∃ i : P.Φ s, ‖ιₚ (C.chartField.val (coeff (Finsupp.single τ 1) (C.X₀ i)))‖ = 1) ∧
            (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
              ¬ (p : ℤ) ∣ NumberField.discr (P.E s) →
              ‖ιₚ (C.chartField.val (Matrix.of fun τ τ' : P.Φ s ↦
                coeff (Finsupp.single τ' 1) (C.X₀ τ)).det)‖ = 1) := by
  obtain ⟨K₀, _, hK₀, s_upper, hK₀_split, hs_upper, hK₀_rF, hstage⟩ :=
    exists_canonicalCMStageOver_free_lieLattice_and_eigenbasis P s
  refine ⟨K₀, inferInstance, hK₀, s_upper, hs_upper, fun K _ hK₀K ↦ ?_⟩
  intro G W₀ hW₀ h0_W₀
  let i₀ := ERH.canonicalCMStageOver_originIdx P s K (hK₀.trans hK₀K)
  have h0_i₀ := ERH.canonicalCMStageOver_originIdx_landsIn P s K (hK₀.trans hK₀K)
  obtain ⟨V_e, z_e, t_e, b_lat, c_eig, ht_e, hc_eig_ne, hs_eq, hz_e, hder_e, hc_eig_iff⟩ :=
    hstage K hK₀K
  obtain ⟨V, z, hV, hV_le, hz, h0_V⟩ :=
    G.exists_global_affine_etale_originChart (fun a τ ↦ hK₀K (hK₀_split a τ))
      V_e z_e hz_e b_lat c_eig hc_eig_ne hc_eig_iff i₀ h0_i₀ W₀ hW₀ h0_W₀
  have hs_fun : s_upper = fun τ ↦ K.val (c_eig τ) * t_e τ := funext hs_eq
  obtain ⟨M_tan, hM_det_ne, hM_deriv, hM_prim, hM_det_norm⟩ :=
    G.exists_integral_primitive_tangentMatrix_of_free_lieLattice (fun a τ ↦ hK₀K (hK₀_split a τ))
      V_e z_e t_e ht_e hz_e hder_e b_lat c_eig hc_eig_ne hc_eig_iff V z hz h0_V
  have h_tan (τ j : P.Φ s) :
      deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
        (G.chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 ∈ K := by
    rw [hs_fun, hM_deriv τ j]
    exact (algebraMap (𝓞 K) K (M_tan j τ)).2
  have h_rF_K (ρ : InfinitePlace k) : P.hostEmb ρ P.rF ∈ K := hK₀K (hK₀_rF ρ)
  obtain ⟨U₀, X₀, hU₀_one, hU₀_reads, hX₀, hX₀_reads, hX₀_lin_eq⟩ :=
    G.exists_descended_U₀_and_X₀_of_firstOrderTangent s_upper i₀ hV hV_le z hz (h0_V.comp _)
      h_tan h_rF_K
  have hX₀_coeff (i τ : P.Φ s) :
      coeff (Finsupp.single τ 1) (X₀ i) = algebraMap (𝓞 K) K (M_tan i τ) := by
    apply K.val.injective
    change K.val (coeff (Finsupp.single τ 1) (X₀ i)) = K.val (algebraMap (𝓞 K) K (M_tan i τ))
    rw [hX₀_lin_eq i τ, hs_fun, hM_deriv τ i]
  have hX_mat : (Matrix.of fun i τ : P.Φ s ↦ coeff (Finsupp.single τ 1) (X₀ i)) =
      M_tan.map (algebraMap (𝓞 K) K) := by
    apply Matrix.ext; intro i τ; exact hX₀_coeff i τ
  have hX_det_eq : (Matrix.of fun i τ : P.Φ s ↦ coeff (Finsupp.single τ 1) (X₀ i)).det =
      algebraMap (𝓞 K) K M_tan.det := by
    rw [hX_mat]
    exact (RingHom.map_det (algebraMap (𝓞 K) K) M_tan).symm
  have hX_lin : IsUnit (Matrix.of fun i τ : P.Φ s ↦ coeff (Finsupp.single τ 1) (X₀ i)).det := by
    rw [hX_det_eq]
    exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 hM_det_ne)
  let C : ERH.JointStageChartData P s :=
    { chartField := K
      chartField_nf := inferInstance
      le_chartField := hK₀.trans hK₀K
      s_upper := s_upper
      hs_upper := hs_upper
      i₀ := i₀
      V := V
      hV := hV
      hV_le := hV_le
      z := z
      hz := hz
      h0_V := h0_V
      U₀ := U₀
      hU₀_one := hU₀_one
      hU₀_reads := hU₀_reads
      X₀ := X₀
      hX₀ := hX₀
      hX_lin := hX_lin
      hX₀_reads := hX₀_reads }
  have hall_int (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s) :
      ‖ιₚ (C.chartField.val (coeff (Finsupp.single τ 1) (C.X₀ i)))‖ ≤ 1 := by
    change ‖ιₚ (K.val (coeff (Finsupp.single τ 1) (X₀ i)))‖ ≤ 1
    rw [hX₀_coeff i τ]
    exact New.norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom) (M_tan i τ)
  have hall_prim (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s) :
      ∃ i : P.Φ s, ‖ιₚ (C.chartField.val (coeff (Finsupp.single τ 1) (C.X₀ i)))‖ = 1 := by
    obtain ⟨i, hi⟩ := hM_prim p τ
    refine ⟨i, ?_⟩
    change ‖ιₚ (K.val (coeff (Finsupp.single τ 1) (X₀ i)))‖ = 1
    rwa [hX₀_coeff i τ]
  refine ⟨C, rfl, rfl, ⟨fun p _ _ _ i τ ↦ hall_int p i τ⟩, hall_int, hall_prim, fun p _ _ hdiscr ↦ ?_⟩
  change ‖ιₚ (K.val (Matrix.of fun i τ : P.Φ s ↦ coeff (Finsupp.single τ 1) (X₀ i)).det)‖ = 1
  rw [hX_det_eq]
  exact hM_det_norm p hdiscr

/-- **ZERO-`W₀` all-prime-primitive `ERH.JointStageChartData` from ANY projective embedding over
`Spec (𝓞 K)`:** given ANY `K ≥ K₀` and ANY projective embedding
`hN : N.IsProjEmbedding (ERH.canonicalCMStageOver P s K _).principal.group.hom`, produces a finite
extension `K' ≥ K` and constructs on `ERH.canonicalCMStageOver P s K' _`:
1. `C : ERH.JointStageChartData P s` (ZERO `W₀`, ZERO `i₀`, ZERO `V/z`, ZERO `U₀/X₀`, ZERO `M_tan`!),
2. `ERH.JointStageTangentData P s C`,
3. All-prime integrality AND **all-prime 1D column primitivity** on `C.X₀` (every prime `p`,
   including ramified primes and `p = 2`!),
4. Unramified/split-prime unit Jacobian determinant! -/
theorem exists_jointStageChartData_of_isProjEmbedding (P : Parameters k) (s : ℕ) :
    ∃ (K₀ : IntermediateField ℚ ℂ) (_ : NumberField K₀) (hK₀ : ERH.canonicalCMStageField P s ≤ K₀)
      (s_upper : P.Φ s → ℂ),
      (∀ τ : P.Φ s, s_upper τ ≠ 0) ∧
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (hK₀K : K₀ ≤ K)
        {ι : Type} [Finite ι]
        {N : LineBundle (ERH.canonicalCMStageOver P s K (hK₀.trans hK₀K)).principal.group.left ι},
        N.IsProjEmbedding (ERH.canonicalCMStageOver P s K (hK₀.trans hK₀K)).principal.group.hom →
          ∃ (K' : IntermediateField ℚ ℂ) (_ : NumberField K') (_ : K ≤ K')
            (C : ERH.JointStageChartData P s),
            C.chartField = K' ∧
            C.s_upper = s_upper ∧
            ERH.JointStageTangentData P s C ∧
            (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
              ‖ιₚ (C.chartField.val (coeff (Finsupp.single τ 1) (C.X₀ i)))‖ ≤ 1) ∧
            (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
              ∃ i : P.Φ s, ‖ιₚ (C.chartField.val (coeff (Finsupp.single τ 1) (C.X₀ i)))‖ = 1) ∧
            (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
              ¬ (p : ℤ) ∣ NumberField.discr (P.E s) →
              ‖ιₚ (C.chartField.val (Matrix.of fun τ τ' : P.Φ s ↦
                coeff (Finsupp.single τ' 1) (C.X₀ τ)).det)‖ = 1) := by
  obtain ⟨K₀, _, hK₀, s_upper, hs_upper, hbuild⟩ :=
    exists_jointStageChartData_of_affineOpen_primitive P s
  refine ⟨K₀, inferInstance, hK₀, s_upper, hs_upper, fun K _ hK₀K ι _ N hN ↦ ?_⟩
  obtain ⟨K', _, hKK', W₀, hW₀, h0_W₀⟩ :=
    exists_affineOpen_containing_zero_of_isProjEmbedding P s (hK₀.trans hK₀K) hN
  obtain ⟨C, hCK', hCs, hT, hint, hprim, hdet⟩ := hbuild K' (hK₀K.trans hKK') W₀ hW₀ h0_W₀
  exact ⟨K', inferInstance, hKK', C, hCK', hCs, hT, hint, hprim, hdet⟩

/-- **Automatic `ERH.SplitUnitAt` on ANY `C : ERH.JointStageChartData P s` from
`HasTameProjectiveReading` + split-prime unit Jacobian det:** discharges Clause 1 (`split_unit`) of
`ERH.JointStageSplitLevelData P s C` automatically via
`New.StageMarkedDescent.exists_etaleStageChart_of_tameProjectiveReading` and
`New.StageMarkedDescent.splitUnitAt_of_clearedThetaChart_splitsCompletely` (ZERO `h_deg2`, ZERO
`OrdinaryFrameChart`)! -/
theorem exists_jointStageSplitUnit_of_tameProjectiveReading {P : Parameters k} {s : ℕ}
    (C : ERH.JointStageChartData P s)
    (h_tan_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p →
      ∀ i τ : P.Φ s, ‖ιₚ (C.chartField.val (coeff (Finsupp.single τ 1) (C.X₀ i)))‖ ≤ 1)
    (h_det_split : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p →
      ‖ιₚ (C.chartField.val (Matrix.of fun τ τ' : P.Φ s ↦
        coeff (Finsupp.single τ' 1) (C.X₀ τ)).det)‖ = 1)
    (h_tame : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → C.stage.principal.HasTameProjectiveReading p)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hspl : SplitsCompletely (P.E s) p) :
    ERH.SplitUnitAt (ιₚ.comp C.chartField.val.toRingHom) C.U₀ C.X₀ := by
  let _ : NumberField C.chartField := C.chartField_nf
  let G := C.stage
  let D := G.principal
  let _ : ModuleObj (𝓞 (P.E s)) D.group := G.action
  let powers := ERH.canonicalCMStageOver_powers P s C.chartField C.le_chartField
  have hcm := ERH.canonicalCMStageOver_uniformisation_cm P s C.chartField C.le_chartField
  obtain ⟨O, κ, ι, _, _, _, A, _, _, Up, Lp, q, f, C_cl, Vp, zp, β, hf_eq, hparam_eq, hchart,
    h0_Vp, hC_Vp, hI_Vp, hc, hi, hΛ, hpar_p, he, hq, hadj_F, -, h0_N, hI_f', hI_const⟩ :=
    New.StageMarkedDescent.exists_etaleStageChart_of_tameProjectiveReading D G.parallelogram
      G.uniformisation G.lattice hcm
      (fun b _ x y ↦ D.rosati_of_markedThetaPowers P s G.uniformisation G.lattice powers hcm b x y)
      G.divisor C.s_upper C.i₀ C.V C.hV C.hV_le C.z C.hz C.h0_V C.U₀ C.hU₀_one C.hU₀_reads
      C.X₀ C.hX₀_reads (h_tame p hspl) (fun τ j ↦ h_tan_int p hspl j τ)
  have h_end (b : 𝓞 (P.E s)) (H : MvPowerSeries (P.Φ s × Unit) (valRingCp p)) :
      ∃ H' : MvPowerSeries (P.Φ s × Unit) (valRingCp p),
        rescale (fun x : P.Φ s × Unit ↦ ιₚ (Φ x.1 (b : P.E s)))
            ((seriesToCp H).subst C_cl.point.param) =
          (seriesToCp H').subst C_cl.point.param := by
    obtain ⟨E_b, -, -, hE_b⟩ :=
      New.StageThetaUpper.exists_formalEndLaw_of_etaleChart he zp h0_Vp β C_cl.point hc hi
        hC_Vp hI_Vp hchart b
    exact ⟨H.subst E_b, hE_b H⟩
  exact New.StageMarkedDescent.splitUnitAt_of_clearedThetaChart_splitsCompletely C.hU₀_one C.hX_lin
    C_cl hf_eq hparam_eq hc hi hΛ hpar_p he hspl hq h0_N β hI_f' hI_const hadj_F h_end
    (h_det_split p hspl)

/-- **End-to-end `ERH.JointStageRealization` + all-prime 1D column primitivity on `R.model.X`
(discharging `W₀`, `i₀`, `V/z`, `U₀/X₀`, `JointStageTangentData`, AND `split_unit`!):**
from ANY `hN : N.IsProjEmbedding G.principal.group.hom` + `h_tame` (at split primes) + ONLY
`oneCopy_level_lower`, constructs `R : ERH.JointStageRealization P s` with:
- all-prime integrality `h_int_p` on `R.model.X`, AND
- **all-prime 1D column primitivity `h_prim_p` on `R.model.X`** (every prime `p`, including
  ramified primes and `p = 2`, feeding `HasPrimitiveJointAxesAt R` directly!)! -/
theorem exists_jointStageRealization_of_isProjEmbedding_and_oneCopyLower (P : Parameters k) (s : ℕ) :
    ∃ (K₀ : IntermediateField ℚ ℂ) (_ : NumberField K₀) (hK₀ : ERH.canonicalCMStageField P s ≤ K₀)
      (s_upper : P.Φ s → ℂ),
      (∀ τ : P.Φ s, s_upper τ ≠ 0) ∧
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (hK₀K : K₀ ≤ K)
        {ι : Type} [Finite ι]
        {N : LineBundle (ERH.canonicalCMStageOver P s K (hK₀.trans hK₀K)).principal.group.left ι},
        N.IsProjEmbedding (ERH.canonicalCMStageOver P s K (hK₀.trans hK₀K)).principal.group.hom →
          ∃ (K' : IntermediateField ℚ ℂ) (_ : NumberField K') (_ : K ≤ K')
            (C : ERH.JointStageChartData P s),
            C.chartField = K' ∧
            C.s_upper = s_upper ∧
            ERH.JointStageTangentData P s C ∧
            ((∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
              SplitsCompletely (P.E s) p → C.stage.principal.HasTameProjectiveReading p) →
            (∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
              {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
              SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
              β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
              Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
              ∀ 𝔪 : Modulus (P.E s),
                𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
              ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
              ∀ c_v : ℂ_[p], ‖c_v‖ = 1 →
                let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
                let marks : P.Φ s → ℂ :=
                  fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * C.s_upper τ
                let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
                ∀ α : JetModuleCriterion.JetIdx (P.Φ s) d,
                  (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc d (monomial α.1 (1 : ℂ_[p])) ∈
                    Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
                      JetModuleCriterion.jetTrunc d (rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                        ((C.principalScalar • W₁.jetSeriesPi marks
                            (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                              (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)))) →
            ∃ R : ERH.JointStageRealization P s,
              R.chartField = K' ∧
              R.model.a = C.principalScalar ∧
              R.model.s_upper = s_upper ∧
              (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
                ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ ≤ 1) ∧
              (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
                ∃ i : P.Φ s, ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ = 1)) := by
  obtain ⟨K₀, _, hK₀, s_upper, hs_upper, hbuild⟩ :=
    exists_jointStageChartData_of_isProjEmbedding P s
  refine ⟨K₀, inferInstance, hK₀, s_upper, hs_upper, fun K _ hK₀K ι _ N hN ↦ ?_⟩
  obtain ⟨K', _, hKK', C, hCK', hCs, hT, hint, hprim, hdet⟩ := hbuild K hK₀K hN
  refine ⟨K', inferInstance, hKK', C, hCK', hCs, hT, fun htame honeCopy ↦ ?_⟩
  have hsplit : ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → ERH.SplitUnitAt (ιₚ.comp C.chartField.val.toRingHom) C.U₀ C.X₀ :=
    fun {p} _ _ hspl ↦ exists_jointStageSplitUnit_of_tameProjectiveReading C
      (fun q _ _ _ i τ ↦ hint q i τ)
      (fun q hqp _ hq ↦ hdet q (by
        refine (NumberField.not_dvd_discr_iff_forall_mem (P.E s) (𝓞 (P.E s))
          (Nat.prime_iff_prime_int.mp hqp.out)).mpr fun 𝔮 h𝔮 hq𝔮 ↦ ?_
        have hq𝔮' : (q : 𝓞 (P.E s)) ∈ 𝔮 := by simpa using hq𝔮
        let w : FinPlace (P.E s) := ⟨𝔮, h𝔮, fun he ↦ by
          rw [he, Ideal.mem_bot] at hq𝔮'
          exact hqp.out.ne_zero (Nat.cast_eq_zero.mp hq𝔮')⟩
        exact Ideal.ramificationIdx_eq_one_iff.mp (hq.ramificationIdx_eq_one (w := w) hq𝔮')))
      htame hspl
  obtain ⟨R, selection⟩ := ERH.JointStageRealization.exists_ofFactory C hT ⟨hsplit, honeCopy⟩
  obtain ⟨hRa, hRs, -, hRX⟩ := selection.readings
  have hRX_coeff (i τ : P.Φ s) :
      R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)) =
        C.chartField.val (coeff (Finsupp.single τ 1) (C.X₀ i)) := by
    have h := congrArg (coeff (Finsupp.single τ 1)) (hRX i)
    rw [coeff_map, coeff_map] at h
    exact h
  refine ⟨R, selection.chartField_eq.trans hCK', hRa, hRs.trans hCs, fun p _ _ i τ ↦ ?_, fun p _ _ τ ↦ ?_⟩
  · rw [hRX_coeff i τ]; exact hint p i τ
  · obtain ⟨i, hi⟩ := hprim p τ
    exact ⟨i, by rwa [hRX_coeff i τ]⟩

/-- **End-to-end `ERH.JointStageRealization` + all-prime 1D column primitivity on `R.model.X`
from ONE bare affine open `W₀` (discharging `i₀`, `V/z`, `U₀/X₀`, `JointStageTangentData`, AND
`split_unit`!):** companion to `exists_jointStageRealization_of_isProjEmbedding_and_oneCopyLower`
taking `(W₀, hW₀, h0_W₀)` directly (matching `carbon-22` / `M-NORMALIZE`), producing
`R : ERH.JointStageRealization P s` with all-prime `h_int_p` + `h_prim_p` on `R.model.X` (feeding
`HasPrimitiveJointAxesAt R` directly on the single realization `R`, zero rescaling!). -/
theorem exists_jointStageRealization_of_affineOpen_and_oneCopyLower (P : Parameters k) (s : ℕ) :
    ∃ (K₀ : IntermediateField ℚ ℂ) (_ : NumberField K₀) (hK₀ : ERH.canonicalCMStageField P s ≤ K₀)
      (s_upper : P.Φ s → ℂ),
      (∀ τ : P.Φ s, s_upper τ ≠ 0) ∧
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (hK₀K : K₀ ≤ K),
        let G := ERH.canonicalCMStageOver P s K (hK₀.trans hK₀K)
        ∀ (W₀ : G.principal.group.left.Opens) (_ : IsAffineOpen W₀)
          (_ : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left W₀),
          ∃ C : ERH.JointStageChartData P s,
            C.chartField = K ∧
            C.s_upper = s_upper ∧
            ERH.JointStageTangentData P s C ∧
            ((∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
              SplitsCompletely (P.E s) p → C.stage.principal.HasTameProjectiveReading p) →
            (∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
              {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
              SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
              β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
              Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
              ∀ 𝔪 : Modulus (P.E s),
                𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
              ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
              ∀ c_v : ℂ_[p], ‖c_v‖ = 1 →
                let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
                let marks : P.Φ s → ℂ :=
                  fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * C.s_upper τ
                let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
                ∀ α : JetModuleCriterion.JetIdx (P.Φ s) d,
                  (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc d (monomial α.1 (1 : ℂ_[p])) ∈
                    Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
                      JetModuleCriterion.jetTrunc d (rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                        ((C.principalScalar • W₁.jetSeriesPi marks
                            (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                              (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)))) →
            ∃ R : ERH.JointStageRealization P s,
              R.chartField = K ∧
              R.model.a = C.principalScalar ∧
              R.model.s_upper = s_upper ∧
              (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
                ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ ≤ 1) ∧
              (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
                ∃ i : P.Φ s, ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ = 1)) := by
  obtain ⟨K₀, _, hK₀, s_upper, hs_upper, hbuild⟩ :=
    exists_jointStageChartData_of_affineOpen_primitive P s
  refine ⟨K₀, inferInstance, hK₀, s_upper, hs_upper, fun K _ hK₀K W₀ hW₀ h0_W₀ ↦ ?_⟩
  obtain ⟨C, hCK, hCs, hT, hint, hprim, hdet⟩ := hbuild K hK₀K W₀ hW₀ h0_W₀
  refine ⟨C, hCK, hCs, hT, fun htame honeCopy ↦ ?_⟩
  have hsplit : ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → ERH.SplitUnitAt (ιₚ.comp C.chartField.val.toRingHom) C.U₀ C.X₀ :=
    fun {p} _ _ hspl ↦ exists_jointStageSplitUnit_of_tameProjectiveReading C
      (fun q _ _ _ i τ ↦ hint q i τ)
      (fun q hqp _ hq ↦ hdet q (by
        refine (NumberField.not_dvd_discr_iff_forall_mem (P.E s) (𝓞 (P.E s))
          (Nat.prime_iff_prime_int.mp hqp.out)).mpr fun 𝔮 h𝔮 hq𝔮 ↦ ?_
        have hq𝔮' : (q : 𝓞 (P.E s)) ∈ 𝔮 := by simpa using hq𝔮
        let w : FinPlace (P.E s) := ⟨𝔮, h𝔮, fun he ↦ by
          rw [he, Ideal.mem_bot] at hq𝔮'
          exact hqp.out.ne_zero (Nat.cast_eq_zero.mp hq𝔮')⟩
        exact Ideal.ramificationIdx_eq_one_iff.mp (hq.ramificationIdx_eq_one (w := w) hq𝔮')))
      htame hspl
  obtain ⟨R, selection⟩ := ERH.JointStageRealization.exists_ofFactory C hT ⟨hsplit, honeCopy⟩
  obtain ⟨hRa, hRs, -, hRX⟩ := selection.readings
  have hRX_coeff (i τ : P.Φ s) :
      R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)) =
        C.chartField.val (coeff (Finsupp.single τ 1) (C.X₀ i)) := by
    have h := congrArg (coeff (Finsupp.single τ 1)) (hRX i)
    rw [coeff_map, coeff_map] at h
    exact h
  refine ⟨R, selection.chartField_eq.trans hCK, hRa, hRs.trans hCs, fun p _ _ i τ ↦ ?_, fun p _ _ τ ↦ ?_⟩
  · rw [hRX_coeff i τ]; exact hint p i τ
  · obtain ⟨i, hi⟩ := hprim p τ
    exact ⟨i, by rwa [hRX_coeff i τ]⟩

/-! ### §4D. Direct `ERH.HasPrimitiveMarkedAxes` Unification (`carbon-8` §5 + `carbon-24` ONE-SCALE)

Wires `carbon-8`'s landed `ERH.exists_primitiveMarkedAxes_on_canonicalCMStageOver`,
`ERH.JointStageChartData.exists_with_tangentData_of_globalEtaleChart_and_primitiveAxes`, and
`ERH.JointStageRealization.exists_ofFactory_of_hasPrimitiveMarkedAxes` directly onto our
`exists_global_affine_etale_originChart` and `exists_jointStageSplitUnit_of_tameProjectiveReading`,
producing ONE single `R : ERH.JointStageRealization P s` carrying `ERH.HasPrimitiveMarkedAxes`,
`R.modelStage.HasIntegralMarkedTangents` (`D2`), all-prime entry integrality & 1D column
primitivity (`HasPrimitiveJointAxesAt R`), and unramified/split unit Jacobian det by construction! -/

/-- **`M-CHART` + `M-TANGENT` (`ERH.HasPrimitiveMarkedAxes`) unification from ONE affine origin
open `W₀`:** fixes ONE number field `K₁ ≥ canonicalCMStageField P s` and ONE nonzero scale
`s_upper : P.Φ s → ℂ` such that for EVERY `K ≥ K₁` and ANY affine open `(W₀, hW₀, h0_W₀)` on
`ERH.canonicalCMStageOver P s K _`, constructs `C : ERH.JointStageChartData P s` carrying BOTH
`ERH.HasPrimitiveMarkedAxes C.stage C.s_upper` AND `ERH.JointStageTangentData P s C`! -/
theorem exists_jointStageChartData_with_primitiveAxes_of_affineOpen (P : Parameters k) (s : ℕ) :
    ∃ (K₁ : IntermediateField ℚ ℂ) (_ : NumberField K₁) (hK₁ : ERH.canonicalCMStageField P s ≤ K₁)
      (s_upper : P.Φ s → ℂ),
      (∀ τ : P.Φ s, s_upper τ ≠ 0) ∧
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (hK₁K : K₁ ≤ K),
        let G := ERH.canonicalCMStageOver P s K (hK₁.trans hK₁K)
        ∀ (W₀ : G.principal.group.left.Opens) (_ : IsAffineOpen W₀)
          (_ : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left W₀),
          ∃ C : ERH.JointStageChartData P s,
            C.chartField = K ∧
            C.s_upper = s_upper ∧
            ERH.HasPrimitiveMarkedAxes C.stage C.s_upper ∧
            ERH.JointStageTangentData P s C := by
  obtain ⟨L, hL_nf, hFL, -, hL_rF, hL_prim⟩ :=
    ERH.exists_primitiveMarkedAxes_on_canonicalCMStageOver P s
  let : NumberField L := hL_nf
  obtain ⟨s_upper, hs_upper, hprim_L⟩ := hL_prim L le_rfl
  obtain ⟨K₀, hK₀_nf, hK₀, _, hK₀_split, -, -, hstage⟩ :=
    exists_canonicalCMStageOver_free_lieLattice_and_eigenbasis P s
  let : NumberField K₀ := hK₀_nf
  let K₁ : IntermediateField ℚ ℂ := L ⊔ K₀
  have hK₁_nf : NumberField K₁ :=
    { to_finiteDimensional := IntermediateField.finiteDimensional_sup L K₀ }
  have hFK₁ : ERH.canonicalCMStageField P s ≤ K₁ := hFL.trans le_sup_left
  refine ⟨K₁, hK₁_nf, hFK₁, s_upper, hs_upper, fun K _ hK₁K ↦ ?_⟩
  intro G W₀ hW₀ h0_W₀
  have hLK : L ≤ K := le_sup_left.trans hK₁K
  have hK₀K : K₀ ≤ K := le_sup_right.trans hK₁K
  have hprim_K : ERH.HasPrimitiveMarkedAxes G s_upper :=
    hprim_L.of_canonicalCMStageOver_le hFL hLK
  let i₀ := ERH.canonicalCMStageOver_originIdx P s K (hFK₁.trans hK₁K)
  have h0_i₀ := ERH.canonicalCMStageOver_originIdx_landsIn P s K (hFK₁.trans hK₁K)
  obtain ⟨V_e, z_e, _, b_lat, c_eig, -, hc_eig_ne, -, hz_e, -, hc_eig_iff⟩ := hstage K hK₀K
  obtain ⟨V, z, hV, hV_le, hz, h0_V⟩ :=
    G.exists_global_affine_etale_originChart (fun a τ ↦ hK₀K (hK₀_split a τ))
      V_e z_e hz_e b_lat c_eig hc_eig_ne hc_eig_iff i₀ h0_i₀ W₀ hW₀ h0_W₀
  exact ERH.JointStageChartData.exists_with_tangentData_of_globalEtaleChart_and_primitiveAxes
    K (hFK₁.trans hK₁K) (fun ρ ↦ hLK (hL_rF ρ)) s_upper hs_upper hprim_K
    i₀ V hV hV_le z hz h0_V

/-- **ZERO-`W₀` `M-CHART` + `M-TANGENT` (`ERH.HasPrimitiveMarkedAxes`) unification from ANY
projective embedding `hN : N.IsProjEmbedding` over `Spec (𝓞 K)`.** -/
theorem exists_jointStageChartData_with_primitiveAxes_of_isProjEmbedding (P : Parameters k) (s : ℕ) :
    ∃ (K₁ : IntermediateField ℚ ℂ) (_ : NumberField K₁) (hK₁ : ERH.canonicalCMStageField P s ≤ K₁)
      (s_upper : P.Φ s → ℂ),
      (∀ τ : P.Φ s, s_upper τ ≠ 0) ∧
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (hK₁K : K₁ ≤ K)
        {ι : Type} [Finite ι]
        {N : LineBundle (ERH.canonicalCMStageOver P s K (hK₁.trans hK₁K)).principal.group.left ι},
        N.IsProjEmbedding (ERH.canonicalCMStageOver P s K (hK₁.trans hK₁K)).principal.group.hom →
          ∃ (K' : IntermediateField ℚ ℂ) (_ : NumberField K') (_ : K ≤ K')
            (C : ERH.JointStageChartData P s),
            C.chartField = K' ∧
            C.s_upper = s_upper ∧
            ERH.HasPrimitiveMarkedAxes C.stage C.s_upper ∧
            ERH.JointStageTangentData P s C := by
  obtain ⟨K₁, hK₁_nf, hK₁, s_upper, hs_upper, hbuild⟩ :=
    exists_jointStageChartData_with_primitiveAxes_of_affineOpen P s
  let : NumberField K₁ := hK₁_nf
  refine ⟨K₁, hK₁_nf, hK₁, s_upper, hs_upper, fun K _ hK₁K ι _ N hN ↦ ?_⟩
  obtain ⟨K', hK'_nf, hKK', W₀, hW₀, h0_W₀⟩ :=
    exists_affineOpen_containing_zero_of_isProjEmbedding P s (hK₁.trans hK₁K) hN
  let : NumberField K' := hK'_nf
  obtain ⟨C, hCK', hCs, hprim_C, hT⟩ := hbuild K' (hK₁K.trans hKK') W₀ hW₀ h0_W₀
  exact ⟨K', hK'_nf, hKK', C, hCK', hCs, hprim_C, hT⟩

/-- **ONE-SCALE `ERH.JointStageRealization.exists_ofFactory_of_hasPrimitiveMarkedAxes` caller from
ONE bare affine open `W₀`:** discharges `i₀`, `V/z`, `U₀/X₀`, `JointStageTangentData`, AND
`split_unit` (from `HasTameProjectiveReading` at split primes), returning ONE single
`R : ERH.JointStageRealization P s` carrying `ERH.HasPrimitiveMarkedAxes R.chartStage R.model.s_upper`,
`R.modelStage.HasIntegralMarkedTangents` (`D2`), all-prime `h_int_p` & `h_prim_p` (`HasPrimitiveJointAxesAt`),
and unramified-prime unit Jacobian determinant by construction! -/
theorem exists_jointStageRealization_with_primitiveAxes_of_affineOpen_and_oneCopyLower
    (P : Parameters k) (s : ℕ) :
    ∃ (K₁ : IntermediateField ℚ ℂ) (_ : NumberField K₁) (hK₁ : ERH.canonicalCMStageField P s ≤ K₁)
      (s_upper : P.Φ s → ℂ),
      (∀ τ : P.Φ s, s_upper τ ≠ 0) ∧
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (hK₁K : K₁ ≤ K),
        let G := ERH.canonicalCMStageOver P s K (hK₁.trans hK₁K)
        ∀ (W₀ : G.principal.group.left.Opens) (_ : IsAffineOpen W₀)
          (_ : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left W₀),
          ∃ C : ERH.JointStageChartData P s,
            C.chartField = K ∧
            C.s_upper = s_upper ∧
            ERH.HasPrimitiveMarkedAxes C.stage C.s_upper ∧
            ERH.JointStageTangentData P s C ∧
            ((∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
              SplitsCompletely (P.E s) p → C.stage.principal.HasTameProjectiveReading p) →
            (∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
              {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
              SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
              β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
              Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
              ∀ 𝔪 : Modulus (P.E s),
                𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
              ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
              ∀ c_v : ℂ_[p], ‖c_v‖ = 1 →
                let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
                let marks : P.Φ s → ℂ :=
                  fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * C.s_upper τ
                let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
                ∀ α : JetModuleCriterion.JetIdx (P.Φ s) d,
                  (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc d (monomial α.1 (1 : ℂ_[p])) ∈
                    Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
                      JetModuleCriterion.jetTrunc d (rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                        ((C.principalScalar • W₁.jetSeriesPi marks
                            (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                              (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)))) →
            ∃ R : ERH.JointStageRealization P s,
              R.chartField = K ∧
              R.model.a = C.principalScalar ∧
              R.model.s_upper = s_upper ∧
              ERH.HasPrimitiveMarkedAxes R.chartStage R.model.s_upper ∧
              R.modelStage.HasIntegralMarkedTangents (T := R.model) ∧
              (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
                ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ ≤ 1) ∧
              (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
                ∃ i : P.Φ s, ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ = 1) ∧
              (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
                ¬ (p : ℤ) ∣ NumberField.discr (P.E s) →
                ‖(ιₚ.comp R.model.K.val.toRingHom)
                  (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (R.model.X τ)).det‖ = 1)) := by
  obtain ⟨K₁, hK₁_nf, hK₁, s_upper, hs_upper, hbuild⟩ :=
    exists_jointStageChartData_with_primitiveAxes_of_affineOpen P s
  let : NumberField K₁ := hK₁_nf
  refine ⟨K₁, hK₁_nf, hK₁, s_upper, hs_upper, fun K _ hK₁K W₀ hW₀ h0_W₀ ↦ ?_⟩
  obtain ⟨C, hCK, hCs, hprim_C, hT⟩ := hbuild K hK₁K W₀ hW₀ h0_W₀
  refine ⟨C, hCK, hCs, hprim_C, hT, fun htame honeCopy ↦ ?_⟩
  have h_tan_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p →
      ∀ i τ : P.Φ s, ‖ιₚ (C.chartField.val (coeff (Finsupp.single τ 1) (C.X₀ i)))‖ ≤ 1 := by
    intro p _ _ _ i τ
    obtain ⟨M_int, hM_eq, -, -, -⟩ := hprim_C.exists_integral_jacobian_and_unit_det C.hz C.h0_V
    have hce : C.chartField.val (coeff (Finsupp.single τ 1) (C.X₀ i)) =
        C.chartField.val (algebraMap (𝓞 C.chartField) C.chartField (M_int i τ)) :=
      (C.coeff_linear_X₀_eq_deriv i τ).trans (hM_eq i τ).symm
    rw [hce]
    exact New.norm_ringOfIntegers_le (ιₚ.comp C.chartField.val.toRingHom) (M_int i τ)
  have hsplit : ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → ERH.SplitUnitAt (ιₚ.comp C.chartField.val.toRingHom) C.U₀ C.X₀ :=
    fun {p} _ _ hspl ↦ exists_jointStageSplitUnit_of_tameProjectiveReading C h_tan_int
      (fun q _ _ hq ↦ C.norm_det_jacobian_eq_one_of_splitsCompletely hprim_C hq) htame hspl
  obtain ⟨R, hRK, hRa, hRs, hprim_R, hD2, hint, hprim_col, hdet⟩ :=
    ERH.JointStageRealization.exists_ofFactory_of_hasPrimitiveMarkedAxes C hprim_C ⟨hsplit, honeCopy⟩
  exact ⟨R, hRK.trans hCK, hRa, hRs.trans hCs, hprim_R, hD2, hint, hprim_col, hdet⟩

end ProjectiveAffineOrigin

end ERH.VacuumDescent.CanonicalStageChart

