import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.ProbFoundations
import Conjectures.Erdos.P585.HoffmanRounding
import Conjectures.Erdos.P585.Conc43
import Conjectures.Erdos.P585.SpectralBridge
import Conjectures.Erdos.P585.Lemma51

/-!
# Section 5 Lemma 5.2 (Signed Sums) for Erdos Problem 585 (`2612.05410v1`)

This module proves **Section 5, Lemma 5.2 (`lemma52_main : Lemma52Statement`, fully unconditional)**:
for a bounded zero-mean locally dependent random vector `z` satisfying `|rwOp H z x| ≤ b`
deterministically, with high probability (`failure prob < δ`), every indicator function `f` of a
vertex subset `S : Finset V` satisfies
`|degInner H f (rwOp H z)| ≤ C_52 * b * Real.log D * dirichletEnergy H f + T^(-10) * degNormSq H f`
with an absolute constant `C_52 = 3200`.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators

/-! ## Section 1: Elementary Operator, `L²`-Minkowski, and Analytic Helpers -/

/-- Random-walk averaging operator `K44.rwOp H` bundled as an `ℝ`-linear map. -/
noncomputable def rwOpLinear {V : Type} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun := rwOp H
  map_add' f g := by
    ext x
    simp only [Pi.add_apply, rwOp_eq_rwStep_sum, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, rwOp_eq_rwStep_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring

/-- `((rwOpLinear H)^[i]) z x = ∑ v, Spec.rwPow H i x v * z v`. -/
lemma rwOpLinear_iterate_apply {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (i : ℕ) (z : V → ℝ) (x : V) :
    (((rwOpLinear H)^[i]) z) x = ∑ v : V, Spec.rwPow H i x v * z v := by
  induction i generalizing x with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    simp_rw [rwPow_zero]
    simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    change rwOp H (((rwOpLinear H)^[i]) z) x = _
    rw [rwOp_eq_rwStep_sum]
    simp_rw [ih, Finset.mul_sum, rwPow_succ, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by ring

/-- Pointwise `L∞` contraction of `Spec.rwPow H i` for `i ≥ 1` under `|rwOp H z x| ≤ b`. -/
lemma abs_rwPow_sum_le_of_one_step {V : Type} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hdeg : ∀ v : V, 0 < H.degree v)
    (z : V → ℝ) {b : ℝ} (_hb : 0 ≤ b) (h1 : ∀ x : V, |rwOp H z x| ≤ b) :
    ∀ (i : ℕ), 1 ≤ i → ∀ x : V, |∑ v : V, Spec.rwPow H i x v * z v| ≤ b := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro x
    have heq : ∑ v : V, Spec.rwPow H 1 x v * z v = rwOp H z x := by
      rw [rwOp_eq_rwStep_sum]
      refine Finset.sum_congr rfl fun v _ => by rw [rwPow_one]
    rw [heq]
    exact h1 x
  | succ k hk ih =>
    intro x
    have hsplit :
        ∑ v : V, Spec.rwPow H (k + 1) x v * z v =
          ∑ u : V, Spec.rwStep H x u * ∑ v : V, Spec.rwPow H k u v * z v := by
      simp_rw [rwPow_succ, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [hsplit]
    calc |∑ u : V, Spec.rwStep H x u * ∑ v : V, Spec.rwPow H k u v * z v|
        ≤ ∑ u : V, |Spec.rwStep H x u * ∑ v : V, Spec.rwPow H k u v * z v| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u : V, Spec.rwStep H x u * b := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [abs_mul, abs_of_nonneg (rwStep_nonneg H x u)]
          exact mul_le_mul_of_nonneg_left (ih u) (rwStep_nonneg H x u)
      _ = (∑ u : V, Spec.rwStep H x u) * b := (Finset.sum_mul _ _ _).symm
      _ = b := by rw [rwStep_row_sum_eq_one H hdeg x, one_mul]

/-- Pointwise `L∞` contraction of `Spec.rwPow H i` under `|z v| ≤ B`. -/
lemma abs_rwPow_sum_le_of_sup {V : Type} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hdeg : ∀ v : V, 0 < H.degree v)
    (z : V → ℝ) {B : ℝ} (hB : ∀ v : V, |z v| ≤ B) (i : ℕ) (x : V) :
    |∑ v : V, Spec.rwPow H i x v * z v| ≤ B := by
  calc |∑ v : V, Spec.rwPow H i x v * z v|
      ≤ ∑ v : V, |Spec.rwPow H i x v * z v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v : V, Spec.rwPow H i x v * B := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [abs_mul, abs_of_nonneg (rwPow_nonneg H i x v)]
        exact mul_le_mul_of_nonneg_left (hB v) (rwPow_nonneg H i x v)
    _ = (∑ v : V, Spec.rwPow H i x v) * B := (Finset.sum_mul _ _ _).symm
    _ = B := by rw [rwPow_row_sum_eq_one H hdeg i x, one_mul]

/-- Cauchy-Schwarz inequality for expectation on a `FinProbSpace`. -/
lemma expect_mul_le_sqrt_mul_sqrt {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FinProbSpace Ω) (u v : Ω → ℝ) :
    P.expect (fun ω => u ω * v ω) ≤
      Real.sqrt (P.expect (fun ω => (u ω) ^ 2)) *
        Real.sqrt (P.expect (fun ω => (v ω) ^ 2)) := by
  have h1 : P.expect (fun ω => u ω * v ω) =
      ∑ ω : Ω, (Real.sqrt (P.w ω) * u ω) * (Real.sqrt (P.w ω) * v ω) := by
    unfold FinProbSpace.expect
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hsq : Real.sqrt (P.w ω) * Real.sqrt (P.w ω) = P.w ω :=
      Real.mul_self_sqrt (P.w_nonneg ω)
    calc P.w ω * (u ω * v ω) = (Real.sqrt (P.w ω) * Real.sqrt (P.w ω)) * (u ω * v ω) := by rw [hsq]
      _ = (Real.sqrt (P.w ω) * u ω) * (Real.sqrt (P.w ω) * v ω) := by ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω)
    (fun ω => Real.sqrt (P.w ω) * u ω) (fun ω => Real.sqrt (P.w ω) * v ω)
  have hu_eq : ∑ ω : Ω, (Real.sqrt (P.w ω) * u ω) ^ 2 = P.expect (fun ω => (u ω) ^ 2) := by
    unfold FinProbSpace.expect
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_pow, Real.sq_sqrt (P.w_nonneg ω)]
  have hv_eq : ∑ ω : Ω, (Real.sqrt (P.w ω) * v ω) ^ 2 = P.expect (fun ω => (v ω) ^ 2) := by
    unfold FinProbSpace.expect
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_pow, Real.sq_sqrt (P.w_nonneg ω)]
  rw [h1]
  rw [hu_eq, hv_eq] at hCS
  have hu_nn : 0 ≤ P.expect (fun ω => (u ω) ^ 2) := P.expect_nonneg fun _ => sq_nonneg _
  have hv_nn : 0 ≤ P.expect (fun ω => (v ω) ^ 2) := P.expect_nonneg fun _ => sq_nonneg _
  have hrhs_nn : 0 ≤ Real.sqrt (P.expect (fun ω => (u ω) ^ 2)) *
      Real.sqrt (P.expect (fun ω => (v ω) ^ 2)) := by positivity
  have hsq_le :
      (∑ ω : Ω, (Real.sqrt (P.w ω) * u ω) * (Real.sqrt (P.w ω) * v ω)) ^ 2 ≤
        (Real.sqrt (P.expect (fun ω => (u ω) ^ 2)) *
          Real.sqrt (P.expect (fun ω => (v ω) ^ 2))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hu_nn, Real.sq_sqrt hv_nn]
    exact hCS
  exact le_of_sq_le_sq hsq_le hrhs_nn

/-- `L²` Minkowski triangle inequality on a `FinProbSpace`:
`E[(∑_{i ∈ S} f_i)²] ≤ (∑_{i ∈ S} √(E[f_i²]))²`. -/
lemma expect_sum_sq_le_sq_sum_sqrt {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FinProbSpace Ω) (S : Finset ι) (f : ι → Ω → ℝ) :
    P.expect (fun ω => (∑ i ∈ S, f i ω) ^ 2) ≤
      (∑ i ∈ S, Real.sqrt (P.expect (fun ω => (f i ω) ^ 2))) ^ 2 := by
  have hexp : ∀ ω : Ω, (∑ i ∈ S, f i ω) ^ 2 = ∑ i ∈ S, ∑ k ∈ S, f i ω * f k ω := fun ω => by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  simp_rw [hexp, P.expect_sum]
  have hrhs :
      (∑ i ∈ S, Real.sqrt (P.expect (fun ω => (f i ω) ^ 2))) ^ 2 =
        ∑ i ∈ S, ∑ k ∈ S,
          Real.sqrt (P.expect (fun ω => (f i ω) ^ 2)) *
            Real.sqrt (P.expect (fun ω => (f k ω) ^ 2)) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  rw [hrhs]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
    expect_mul_le_sqrt_mul_sqrt P (f i) (f k)

/-- Elementary geometric series bound `∑_{k < n} (1/2)^k ≤ 2`. -/
lemma sum_geom_half_le_two (n : ℕ) :
    ∑ k ∈ Finset.range n, ((1 / 2 : ℝ) ^ k) ≤ 2 := by
  have hformula : ∀ m : ℕ, ∑ k ∈ Finset.range m, ((1 / 2 : ℝ) ^ k) = 2 - 2 * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hformula]
  have hnn : 0 ≤ 2 * (1 / 2 : ℝ) ^ n := by positivity
  linarith

/-- Elementary inequality `(Real.log T)² ≤ 4 * T` for `T ≥ 1`. -/
lemma log_sq_le_four_mul {T : ℝ} (hT : 1 ≤ T) : (Real.log T) ^ 2 ≤ 4 * T := by
  have hT_pos : 0 < T := by linarith
  have hs_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg hT
  have hlog_eq : Real.log T = 2 * Real.log (Real.sqrt T) := by
    have hsq : (Real.sqrt T) ^ 2 = T := Real.sq_sqrt hT_pos.le
    conv_lhs => rw [← hsq]
    rw [Real.log_pow]
    ring
  have hlog_s : Real.log (Real.sqrt T) ≤ Real.sqrt T := by
    linarith [Real.log_le_sub_one_of_pos hs_pos]
  have hlog_le : Real.log T ≤ 2 * Real.sqrt T := by linarith
  have hsq := pow_le_pow_left₀ hlog_nn hlog_le 2
  calc (Real.log T) ^ 2 ≤ (2 * Real.sqrt T) ^ 2 := hsq
    _ = 4 * (Real.sqrt T) ^ 2 := by ring
    _ = 4 * T := by rw [Real.sq_sqrt hT_pos.le]

/-- Degree-weighted inner product with `(I - P) y` equals the directed-edge Laplacian pairing. -/
lemma degInner_sub_rwOp_eq_laplacian {V : Type} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hdeg : ∀ x : V, 0 < H.degree x)
    (φ y : V → ℝ) :
    degInner H φ (fun x => y x - rwOp H y x) =
      ∑ x : V, φ x * ∑ u ∈ H.neighborFinset x, (y x - y u) := by
  unfold degInner rwOp
  refine Finset.sum_congr rfl fun x _ => ?_
  have hd_ne : (H.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg x).ne'
  have hsub :
      (H.degree x : ℝ) * (y x - (∑ u ∈ H.neighborFinset x, y u) / (H.degree x : ℝ)) =
        ∑ u ∈ H.neighborFinset x, (y x - y u) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
      nsmul_eq_mul]
    field_simp [hd_ne]
  calc (H.degree x : ℝ) * φ x * (y x - (∑ u ∈ H.neighborFinset x, y u) / (H.degree x : ℝ))
      = φ x * ((H.degree x : ℝ) * (y x - (∑ u ∈ H.neighborFinset x, y u) / (H.degree x : ℝ))) := by
        ring
    _ = φ x * ∑ u ∈ H.neighborFinset x, (y x - y u) := by rw [hsub]

/-! ## Section 2: Unconditional Section 5 Lemma 5.2 (`lemma52_main`) -/

open Classical in
/-- **Section 5, Lemma 5.2 Statement** (signed sums for all indicator functions `f = 1_S`). -/
def Lemma52Statement : Prop :=
  ∃ C_52 : ℝ, 0 < C_52 ∧
    ∀ (c_deg C_deg ν C_P : ℝ) (r : ℕ),
      0 < c_deg → c_deg ≤ C_deg → 0 < ν → ν < 1 / 4 → 0 < C_P → 1 ≤ r →
      ∃ D₀ : ℝ, 64 ≤ D₀ ∧
        ∀ (D δ : ℝ), D₀ ≤ D → 0 < δ → δ ≤ 1 →
          ∃ (M_g T₀ : ℝ), 0 < M_g ∧ 2 ≤ T₀ ∧
            ∀ (T b : ℝ), T₀ ≤ T → D ^ (-(1 / 10 : ℝ)) ≤ b → b ≤ 1 →
              ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
                (H : SimpleGraph V) [DecidableRel H.Adj]
                (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
                (bp : BlockPartition H L R r)
                {Ω₀ : V → Type} [∀ u, Fintype (Ω₀ u)] [∀ u, DecidableEq (Ω₀ u)]
                (Q : ∀ u, FinProbSpace (Ω₀ u))
                (supp : V → Finset V)
                (z : V → (∀ u, Ω₀ u) → ℝ),
                (Fintype.card V : ℝ) ≤ Real.exp T →
                bp.SatisfiesCycleCond (Nat.ceil (M_g * Real.log T)) →
                (∀ x : V, c_deg * D ≤ (H.degree x : ℝ) ∧ (H.degree x : ℝ) ≤ C_deg * D) →
                ConditionP H C_P T →
                (∀ x : V, ((Finset.univ.filter (fun y : V =>
                  y ≠ x ∧ (supp x ∩ supp y).Nonempty)).card : ℝ) ≤ D ^ (30 : ℕ)) →
                (∀ x ω₁ ω₂, (∀ u ∈ supp x, ω₁ u = ω₂ u) → z x ω₁ = z x ω₂) →
                (∀ x, (FinProbSpace.pi Q).expect (z x) = 0) →
                (∀ x ω, |z x ω| ≤ 4) →
                (∀ ω x, |rwOp H (fun v => z v ω) x| ≤ b) →
                (FinProbSpace.pi Q).prob (Finset.univ.filter (fun ω =>
                  ∃ S : Finset V,
                    let f : V → ℝ := fun v => if v ∈ S then 1 else 0
                    C_52 * b * Real.log D * dirichletEnergy H f +
                      T ^ (-10 : ℤ) * degNormSq H f <
                      |degInner H f (rwOp H (fun v => z v ω))|)) < δ

/-- Deterministic assembly step of Lemma 5.2 (Section 5, p. 7): given the `P^j z` sup-norm
bound and the local-Dirichlet bound for `y = ∑_{i=1}^{j-1} P^i z`, every indicator `f = 1_S`
satisfies `|⟨f, P z⟩_d| ≤ 3200 * b * ln D * E(f) + T^(-10) * ‖f‖_d²`. -/
private lemma lemma52_deterministic_assembly {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hdeg_pos : ∀ x : V, 0 < H.degree x)
    {ν D T b : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 4)
    (hD_pos : 0 < D) (hlogD_ge1 : 1 ≤ Real.log D)
    (hT_pos : 0 < T) (hT1 : 1 ≤ T) (hTD : D ≤ T)
    (hb_pos : 0 < b) (hDinv_le_b : D⁻¹ ≤ b)
    {j : ℕ} (hj_ge1 : 1 ≤ j)
    (zω : V → ℝ)
    (hPz_abs : ∀ x : V, |rwOp H zω x| ≤ b)
    (hPj_le : ∀ x : V, |∑ v : V, Spec.rwPow H j x v * zω v| ≤ T ^ (-10 : ℤ))
    (hy2_loc : ∀ g ∈ Spec.spectralSubspace H ν,
      ∑ x : V, (∑ i ∈ Finset.Ico 1 j, ∑ v : V, Spec.rwPow H i x v * zω v) ^ 2 *
        localDirichlet H x g ≤
        22001 * b ^ 2 * (Real.log D) ^ 2 * dirichletEnergy H g)
    (S : Finset V) :
    let f : V → ℝ := fun v => if v ∈ S then 1 else 0
    |degInner H f (rwOp H zω)| ≤
      3200 * b * Real.log D * dirichletEnergy H f + T ^ (-10 : ℤ) * degNormSq H f := by
  intro f
  have hf01 : ∀ v : V, f v ∈ ({0, 1} : Set ℝ) := fun v => by
    simp only [f, Set.mem_insert_iff, Set.mem_singleton_iff]
    split_ifs <;> simp
  obtain ⟨g, h, hdecomp, hgL, _, hg_dir, hh_dir, hh_norm⟩ :=
    spectral_decomp_bounds H hdeg_pos hν0 (by linarith) f
  let φg : V → ℝ := fun x => smoothStep (g x)
  let yω : V → ℝ := fun x => ∑ i ∈ Finset.Ico 1 j, ∑ v : V, Spec.rwPow H i x v * zω v
  have hyω_eq : yω = ∑ i ∈ Finset.Ico 1 j, ((rwOpLinear H)^[i]) zω := by
    ext x
    simp only [yω, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => (rwOpLinear_iterate_apply H i zω x).symm
  have htele := linear_operator_telescoping (rwOpLinear H) zω hj_ge1
  dsimp only at htele
  rw [← hyω_eq] at htele
  have hsplit_inner :
      degInner H f (rwOp H zω) =
        degInner H (fun x => f x - φg x) (rwOp H zω) +
        degInner H φg (fun x => yω x - rwOp H yω x) +
        degInner H φg (((rwOpLinear H)^[j]) zω) := by
    unfold degInner
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have htx := congrFun htele x
    change rwOp H zω x = (yω x - rwOp H yω x) + (((rwOpLinear H)^[j]) zω) x at htx
    rw [htx]
    ring
  have hT1_term : |degInner H (fun x => f x - φg x) (rwOp H zω)| ≤
      6 * b * Real.log D * dirichletEnergy H f := by
    calc |degInner H (fun x => f x - φg x) (rwOp H zω)|
        ≤ ∑ x : V, |(H.degree x : ℝ) * (f x - φg x) * rwOp H zω x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : V, (H.degree x : ℝ) * (3 * (h x) ^ 2) * b := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_sub_comm]
          have happrox : |φg x - f x| ≤ 3 * (h x) ^ 2 := by
            have h1 := smoothStep_approx_indicator (hf01 x) (g x)
            have hgf : (g x - f x) ^ 2 = (h x) ^ 2 := by
              have : g x - f x = -h x := by linarith [hdecomp x]
              rw [this, neg_sq]
            rwa [hgf] at h1
          have hmul1 := mul_le_mul_of_nonneg_left happrox (Nat.cast_nonneg (H.degree x))
          exact mul_le_mul hmul1 (hPz_abs x) (abs_nonneg _) (by positivity)
      _ = 3 * b * degNormSq H h := by
          rw [degNormSq_eq_sum_sq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ 6 * b * dirichletEnergy H f := by
          have h1 : degNormSq H h ≤ 2 * dirichletEnergy H f := by linarith only [hh_norm, hh_dir]
          nlinarith only [h1, hb_pos]
      _ ≤ 6 * b * Real.log D * dirichletEnergy H f :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hlogD_ge1, hb_pos])
            (dirichletEnergy_nonneg H f)
  have hT2_term : |degInner H φg (fun x => yω x - rwOp H yω x)| ≤
      3120 * b * Real.log D * dirichletEnergy H f := by
    rw [degInner_sub_rwOp_eq_laplacian H hdeg_pos φg yω]
    have hlap := lemma52_smoothStep_laplacian_bound H f g h yω hf01 hdecomp
    have hA : ∑ x : V, (yω x) ^ 2 * localEnergy H g x ≤
        22001 * b ^ 2 * (Real.log D) ^ 2 * dirichletEnergy H f :=
      le_trans (hy2_loc g hgL) (mul_le_mul_of_nonneg_left hg_dir (by positivity))
    have hB : degreeNormSq H h + totalEnergy H g ≤ 3 * dirichletEnergy H f := by
      have h1 : degreeNormSq H h = degNormSq H h := (degNormSq_eq_sum_sq H h).symm
      have h2 : totalEnergy H g = dirichletEnergy H g := rfl
      rw [h1, h2]
      linarith only [hh_norm, hh_dir, hg_dir]
    have hE_nn := dirichletEnergy_nonneg H f
    have hprod_sqrt :
        Real.sqrt (22001 * b ^ 2 * (Real.log D) ^ 2 * dirichletEnergy H f) *
          Real.sqrt (3 * dirichletEnergy H f) ≤
          260 * b * Real.log D * dirichletEnergy H f := by
      rw [← Real.sqrt_mul (by positivity)]
      have hrew :
          22001 * b ^ 2 * (Real.log D) ^ 2 * dirichletEnergy H f * (3 * dirichletEnergy H f) ≤
            (260 * b * Real.log D * dirichletEnergy H f) ^ 2 := by
        have hnn : 0 ≤ b ^ 2 * (Real.log D) ^ 2 * (dirichletEnergy H f) ^ 2 := by positivity
        nlinarith only [hnn]
      exact le_trans (Real.sqrt_le_sqrt hrew) (by rw [Real.sqrt_sq (by positivity)])
    have hcomb :
        12 * Real.sqrt (∑ x : V, (yω x) ^ 2 * localEnergy H g x) *
          Real.sqrt (degreeNormSq H h + totalEnergy H g) ≤
          12 * (260 * b * Real.log D * dirichletEnergy H f) := by
      have hmul := mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hstep := le_trans hmul hprod_sqrt
      linarith only [hstep]
    calc |∑ x : V, φg x * ∑ u ∈ H.neighborFinset x, (yω x - yω u)|
        ≤ 12 * Real.sqrt (∑ x : V, (yω x) ^ 2 * localEnergy H g x) *
            Real.sqrt (degreeNormSq H h + totalEnergy H g) := hlap
      _ ≤ 12 * (260 * b * Real.log D * dirichletEnergy H f) := hcomb
      _ = 3120 * b * Real.log D * dirichletEnergy H f := by ring
  have hT3_term : |degInner H φg (((rwOpLinear H)^[j]) zω)| ≤
      6 * b * Real.log D * dirichletEnergy H f + T ^ (-10 : ℤ) * degNormSq H f := by
    have hpt : ∀ x : V, |φg x| ≤ (f x) ^ 2 + 3 * (h x) ^ 2 := by
      intro x
      rw [abs_of_nonneg (smoothStep_mem_Icc (g x)).1]
      have happrox : |φg x - f x| ≤ 3 * (h x) ^ 2 := by
        have h1 := smoothStep_approx_indicator (hf01 x) (g x)
        have hgf : (g x - f x) ^ 2 = (h x) ^ 2 := by
          have : g x - f x = -h x := by linarith [hdecomp x]
          rw [this, neg_sq]
        rwa [hgf] at h1
      have hfsq : f x = (f x) ^ 2 := by
        have h01 : f x = 0 ∨ f x = 1 := by simpa using hf01 x
        rcases h01 with h0 | h0 <;> simp [h0]
      linarith only [(abs_le.mp happrox).2, hfsq]
    have hPj_T10 : ∀ x : V, |(((rwOpLinear H)^[j]) zω) x| ≤ T ^ (-10 : ℤ) := fun x => by
      rw [rwOpLinear_iterate_apply]
      exact hPj_le x
    have hT10_le_b : T ^ (-10 : ℤ) ≤ b * Real.log D := by
      have h1 : T ^ (-10 : ℤ) ≤ T⁻¹ := by
        have hTz : T ^ (-10 : ℤ) = (T ^ (10 : ℕ))⁻¹ := by
          rw [zpow_neg]
          norm_cast
        rw [hTz]
        exact inv_anti₀ hT_pos (by
          have : T ^ 1 ≤ T ^ 10 := pow_le_pow_right₀ hT1 (by norm_num)
          simpa using this)
      have h2 : T⁻¹ ≤ D⁻¹ := inv_anti₀ hD_pos hTD
      have h3 : b ≤ b * Real.log D := by nlinarith only [hb_pos, hlogD_ge1]
      linarith only [h1, h2, hDinv_le_b, h3]
    calc |degInner H φg (((rwOpLinear H)^[j]) zω)|
        ≤ ∑ x : V, |(H.degree x : ℝ) * φg x * (((rwOpLinear H)^[j]) zω) x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : V, (H.degree x : ℝ) * ((f x) ^ 2 + 3 * (h x) ^ 2) * T ^ (-10 : ℤ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have hmul1 := mul_le_mul_of_nonneg_left (hpt x) (Nat.cast_nonneg (H.degree x))
          exact mul_le_mul hmul1 (hPj_T10 x) (abs_nonneg _) (by positivity)
      _ = T ^ (-10 : ℤ) * degNormSq H f + 3 * T ^ (-10 : ℤ) * degNormSq H h := by
          rw [degNormSq_eq_sum_sq, degNormSq_eq_sum_sq, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ T ^ (-10 : ℤ) * degNormSq H f + 6 * T ^ (-10 : ℤ) * dirichletEnergy H f := by
          have h1 : degNormSq H h ≤ 2 * dirichletEnergy H f := by linarith only [hh_norm, hh_dir]
          have hT10_nn : 0 ≤ T ^ (-10 : ℤ) := by positivity
          nlinarith only [h1, hT10_nn]
      _ ≤ 6 * b * Real.log D * dirichletEnergy H f + T ^ (-10 : ℤ) * degNormSq H f := by
          have hE_nn := dirichletEnergy_nonneg H f
          nlinarith only [hT10_le_b, hE_nn]
  rw [hsplit_inner]
  have htri1 := abs_add_le
    (degInner H (fun x => f x - φg x) (rwOp H zω) +
      degInner H φg (fun x => yω x - rwOp H yω x))
    (degInner H φg (((rwOpLinear H)^[j]) zω))
  have htri2 := abs_add_le
    (degInner H (fun x => f x - φg x) (rwOp H zω))
    (degInner H φg (fun x => yω x - rwOp H yω x))
  have hbl_nn : 0 ≤ b * Real.log D * dirichletEnergy H f :=
    mul_nonneg (mul_nonneg hb_pos.le (by linarith)) (dirichletEnergy_nonneg H f)
  linarith only [htri1, htri2, hT1_term, hT2_term, hT3_term, hbl_nn]

open Classical in
/-- **Section 5, Lemma 5.2 (`lemma52_main`)** — fully unconditional! -/
theorem lemma52_main : Lemma52Statement := by
  classical
  refine ⟨3200, by norm_num, ?_⟩
  intro c_deg C_deg ν C_P r hc_pos hc_le hν0 hν1 hCP hr1
  have hC_deg_pos : 0 < C_deg := lt_of_lt_of_le hc_pos hc_le
  -- Choose `D₀ ≥ 64` so that the Eq (4.1) contraction factor `Λ` satisfies
  -- `Λ ≤ min (exp (-20)) (ν² * exp (-1))` and `32 * (C_deg / c_deg) ≤ D`.
  let m_Λ : ℝ := min (Real.exp (-20)) (ν ^ 2 * Real.exp (-1))
  have hm_Λ_pos : 0 < m_Λ := lt_min (Real.exp_pos _) (mul_pos (sq_pos_of_pos hν0) (Real.exp_pos _))
  let D₀ : ℝ := max 64 (max (32 * (C_deg / c_deg) + 1)
    (4 * (r : ℝ) * C_deg / (m_Λ * c_deg) ^ 2 + 1))
  refine ⟨D₀, le_max_left _ _, ?_⟩
  intro D δ hD_ge hδ_pos hδ_le
  have hD64 : 64 ≤ D := le_trans (le_max_left _ _) hD_ge
  have hD_pos : 0 < D := by linarith
  have hD1 : 1 ≤ D := by linarith
  have hlogD_ge1 : 1 ≤ Real.log D := by
    have hexp1 : Real.exp 1 ≤ D := by
      have h3 := Real.exp_one_lt_d9
      linarith
    have := Real.log_le_log (Real.exp_pos 1) hexp1
    rwa [Real.log_exp] at this
  have hlogD_pos : 0 < Real.log D := by linarith
  -- Contraction factor `Λ = 2 √(r C_deg D) / (c_deg D)` satisfies `Λ ≤ m_Λ`.
  let Λ : ℝ := 2 * Real.sqrt ((r : ℝ) * C_deg * D) / (c_deg * D)
  have hΛ_nn : 0 ≤ Λ := by positivity
  have hΛ_le_m : Λ ≤ m_Λ := by
    have hD_thr : 4 * (r : ℝ) * C_deg / (m_Λ * c_deg) ^ 2 ≤ D := by
      have h1 : 4 * (r : ℝ) * C_deg / (m_Λ * c_deg) ^ 2 + 1 ≤ D :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD_ge
      linarith
    have hsq_den : 0 < (m_Λ * c_deg) ^ 2 := sq_pos_of_pos (mul_pos hm_Λ_pos hc_pos)
    have hmul : 4 * (r : ℝ) * C_deg ≤ D * (m_Λ * c_deg) ^ 2 := by
      have h := (div_le_iff₀ hsq_den).mp hD_thr
      linarith
    have hsq_le : Λ ^ 2 ≤ m_Λ ^ 2 := by
      have hrCD_nn : 0 ≤ (r : ℝ) * C_deg * D := by positivity
      have hcd_ne : c_deg * D ≠ 0 := ne_of_gt (mul_pos hc_pos hD_pos)
      have hΛ2 : Λ ^ 2 = 4 * (r : ℝ) * C_deg * D / (c_deg * D) ^ 2 := by
        simp only [Λ]
        rw [div_pow, mul_pow, Real.sq_sqrt hrCD_nn]
        ring
      rw [hΛ2, div_le_iff₀ (sq_pos_of_pos (mul_pos hc_pos hD_pos))]
      have hmulD := mul_le_mul_of_nonneg_right hmul hD_pos.le
      nlinarith only [hmulD]
    exact le_of_sq_le_sq hsq_le hm_Λ_pos.le
  have hΛ_exp20 : Λ ≤ Real.exp (-20) := le_trans hΛ_le_m (min_le_left _ _)
  have hΛ_nu : Λ ≤ ν ^ 2 * Real.exp (-1) := le_trans hΛ_le_m (min_le_right _ _)
  have hΛ_exp1 : Λ ≤ Real.exp (-1) := by
    have hnu2_le : ν ^ 2 ≤ 1 := by nlinarith only [hν0, hν1]
    have hmul := mul_le_mul_of_nonneg_right hnu2_le (Real.exp_pos (-1)).le
    linarith only [hΛ_nu, hmul]
  have hΛ_quarter : Λ ≤ 1 / 4 := by
    have hexp_le : Real.exp (-20) ≤ 1 / 4 := by
      rw [Real.exp_neg]
      have h1 : (4 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
      have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 4) h1
      norm_num at h2 ⊢
      exact h2
    exact le_trans hΛ_exp20 hexp_le
  -- Degree and dependency-graph parameters depending ONLY on `D, c_deg, C_deg, C_P, δ`.
  let Δ_H : ℕ := Nat.floor (C_deg * D)
  let Δ_z : ℕ := Nat.floor (D ^ (30 : ℕ))
  let C_z : ℕ := Δ_z + 1
  have hCz_pos : 0 < C_z := Nat.succ_pos Δ_z
  have hCz_r_pos : (0 : ℝ) < (C_z : ℝ) := Nat.cast_pos.mpr hCz_pos
  have hCz_le : (C_z : ℝ) ≤ 2 * D ^ (30 : ℕ) := by
    have hfl : (Δ_z : ℝ) ≤ D ^ (30 : ℕ) := Nat.floor_le (by positivity)
    have h1 : (1 : ℝ) ≤ D ^ (30 : ℕ) := one_le_pow₀ hD1
    push_cast [C_z]
    linarith
  let L_H : ℝ := Real.log ((Δ_H + 1 : ℕ) : ℝ)
  have hLH_nn : 0 ≤ L_H := by
    refine Real.log_nonneg ?_
    exact_mod_cast Nat.succ_pos Δ_H
  let a_y : ℕ := Nat.ceil (200 * L_H) + 2
  let M_g : ℝ := max 300 (4 * ((2 * a_y + 10 : ℕ) : ℝ) + 4)
  have hMg_pos : 0 < M_g := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 300) (le_max_left _ _)
  let T_bern : ℝ :=
    2 * (22000 * (Real.log D) ^ 2 + 1) * ((a_y : ℝ) + 3 + max 0 (Real.log (2 / δ)))
  let T_hoeff : ℝ :=
    32 * (C_deg / c_deg) * ((C_z : ℝ) ^ 2) * (3 + max 0 (Real.log (4 * (C_z : ℝ) / δ)))
  let T_loc : ℝ := 64 * C_P * (C_deg / c_deg) * (102 ^ 2 * 4)
  let T_dep : ℝ := 2 * (C_z : ℝ) * Real.exp (2 * L_H)
  let T₀ : ℝ := max (max 3 D) (max (max T_bern T_hoeff) (max T_loc T_dep))
  refine ⟨M_g, T₀, hMg_pos, le_trans (by norm_num : (2 : ℝ) ≤ 3)
    (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro T b hT_ge hb_lo hb_hi V _ _ _ H _ L R _ _ bp Ω₀ _ _ Q supp z
    hV_exp hcyc hdeg_bounds hP hdep_z hz_supp hz_mean hz_abs hPz_abs
  have hT3 : 3 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT_ge
  have hT2 : 2 ≤ T := by linarith
  have hTD : D ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT_ge
  have hT_pos : 0 < T := by linarith
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have hexp1 : Real.exp 1 ≤ T := by
      have h3 := Real.exp_one_lt_d9
      linarith
    have := Real.log_le_log (Real.exp_pos 1) hexp1
    rwa [Real.log_exp] at this
  have hlogT_pos : 0 < Real.log T := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le (Real.rpow_pos_of_pos hD_pos _) hb_lo
  have hDinv_le_bsq : D⁻¹ ≤ b ^ 2 := by
    have h1 : D ^ (-1 : ℝ) ≤ D ^ (-(1 / 5 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    have h2 : D ^ (-(1 / 5 : ℝ)) = (D ^ (-(1 / 10 : ℝ))) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]
      congr 1
      norm_num
    have h3 : (D ^ (-(1 / 10 : ℝ))) ^ 2 ≤ b ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hD_pos.le _) hb_lo 2
    rw [Real.rpow_neg_one] at h1
    linarith only [h1, h2, h3]
  have hDinv_le_b : D⁻¹ ≤ b := by
    have h1 : D ^ (-1 : ℝ) ≤ D ^ (-(1 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    exact le_trans h1 hb_lo
  have hdeg_pos : ∀ x : V, 0 < H.degree x := fun x =>
    Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hc_pos hD_pos) (hdeg_bounds x).1)
  have hdeg_le_ΔH : ∀ x : V, H.degree x ≤ Δ_H := fun x =>
    Nat.le_floor (hdeg_bounds x).2
  -- Walk length `j = ⌈100 ln T⌉` and truncated Green function `y x ω = ∑_{i=1}^{j-1} (P^i z)_x`.
  let j : ℕ := Nat.ceil (100 * Real.log T)
  have hj_ge1 : 1 ≤ j := by
    have h1 : (0 : ℝ) < 100 * Real.log T := by linarith
    exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr h1)
  have hj_le : (j : ℝ) ≤ 100 * Real.log T + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hj_le101 : (j : ℝ) ≤ 101 * Real.log T := by linarith
  have h2j1_le_g0 : 2 * j + 1 ≤ Nat.ceil (M_g * Real.log T) := by
    have h1 : ((2 * j + 1 : ℕ) : ℝ) ≤ 300 * Real.log T := by
      push_cast
      linarith
    have h2 : 300 * Real.log T ≤ M_g * Real.log T :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hlogT_pos.le
    have h3 : ((2 * j + 1 : ℕ) : ℝ) ≤ (Nat.ceil (M_g * Real.log T) : ℝ) :=
      le_trans (le_trans h1 h2) (Nat.le_ceil _)
    exact_mod_cast h3
  -- Greedy coloring of the dependency graph of `z`.
  let depG_z : SimpleGraph V :=
    { Adj := fun x y => x ≠ y ∧ (supp x ∩ supp y).Nonempty
      symm := ⟨fun _ _ ⟨hne, hne'⟩ => ⟨hne.symm, by rwa [Finset.inter_comm]⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hdeg_dep_z : ∀ x : V, depG_z.degree x ≤ Δ_z := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have heq : depG_z.neighborFinset x =
        Finset.univ.filter (fun y : V => y ≠ x ∧ (supp x ∩ supp y).Nonempty) := by
      ext y
      simp [SimpleGraph.mem_neighborFinset, depG_z, ne_comm]
    rw [heq]
    exact Nat.le_floor (hdep_z x)
  obtain ⟨cls_z, hcls_z⟩ := greedy_coloring_of_maxDegree_le depG_z hdeg_dep_z
  have hcls_z_disj : ∀ c : Fin C_z, ∀ u v : V,
      cls_z u = c → cls_z v = c → u ≠ v → Disjoint (supp u) (supp v) := by
    intro c u v hu hv hne
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
    intro hne_inter
    exact hcls_z u v ⟨hne, hne_inter⟩ (hu.trans hv.symm)
  -- =========================================================================
  -- EVENT 1: `‖P^j z‖_∞ ≤ T^(-10)` via greedy coloring + Hoeffding (`prob < δ/2`)
  -- =========================================================================
  let bad1 : Finset (∀ u, Ω₀ u) :=
    Finset.univ.filter (fun ω => ∃ x : V, T ^ (-10 : ℤ) < |∑ v : V, Spec.rwPow H j x v * z v ω|)
  have hbad1_prob : (FinProbSpace.pi Q).prob bad1 < δ / 2 := by
    let s_h : ℝ := T ^ (-10 : ℤ) / (C_z : ℝ)
    have hs_h_pos : 0 < s_h := by positivity
    let subBad : V → Fin C_z → Finset (∀ u, Ω₀ u) := fun x c =>
      let Sc : Finset V := Finset.univ.filter (fun v : V => cls_z v = c)
      Finset.univ.filter (fun ω => s_h ≤ |∑ v : Sc, Spec.rwPow H j x v.1 * z v.1 ω|)
    have hbad1_sub : bad1 ⊆ Finset.univ.biUnion (fun x : V =>
        Finset.univ.biUnion (fun c : Fin C_z => subBad x c)) := by
      intro ω hω
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hω).2
      by_contra hnot
      have hall : ∀ c : Fin C_z,
          |∑ v : Finset.univ.filter (fun v : V => cls_z v = c),
            Spec.rwPow H j x v.1 * z v.1 ω| < s_h := by
        intro c
        by_contra hge
        push Not at hge
        apply hnot
        exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x,
          Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c,
            Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hge⟩⟩⟩
      have hpart :
          ∑ v : V, Spec.rwPow H j x v * z v ω =
            ∑ c : Fin C_z, ∑ v : Finset.univ.filter (fun v : V => cls_z v = c),
              Spec.rwPow H j x v.1 * z v.1 ω := by
        have hfib := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := cls_z) (fun _ _ => Finset.mem_univ _)
          (f := fun v => Spec.rwPow H j x v * z v ω)).symm
        rw [hfib]
        refine Finset.sum_congr rfl fun c _ =>
          (Finset.sum_coe_sort _ (fun v => Spec.rwPow H j x v * z v ω)).symm
      have htri : |∑ v : V, Spec.rwPow H j x v * z v ω| ≤
          ∑ c : Fin C_z, |∑ v : Finset.univ.filter (fun v : V => cls_z v = c),
            Spec.rwPow H j x v.1 * z v.1 ω| := by
        rw [hpart]
        exact Finset.abs_sum_le_sum_abs _ _
      have hsum_le :
          ∑ c : Fin C_z, |∑ v : Finset.univ.filter (fun v : V => cls_z v = c),
            Spec.rwPow H j x v.1 * z v.1 ω| ≤ T ^ (-10 : ℤ) := by
        calc ∑ c : Fin C_z, |∑ v : Finset.univ.filter (fun v : V => cls_z v = c),
              Spec.rwPow H j x v.1 * z v.1 ω|
            ≤ ∑ _c : Fin C_z, s_h := Finset.sum_le_sum fun c _ => (hall c).le
          _ = (C_z : ℝ) * s_h := by simp
          _ = T ^ (-10 : ℤ) := mul_div_cancel₀ _ (ne_of_gt hCz_r_pos)
      linarith only [hx, htri, hsum_le]
    have hper : ∀ (x : V) (c : Fin C_z),
        (FinProbSpace.pi Q).prob (subBad x c) < δ / (2 * (Fintype.card V : ℝ) * (C_z : ℝ)) := by
      intro x c
      let Sc : Finset V := Finset.univ.filter (fun v : V => cls_z v = c)
      let Xc : Sc → (∀ u, Ω₀ u) → ℝ := fun v ω => Spec.rwPow H j x v.1 * z v.1 ω
      let ac : Sc → ℝ := fun v => -4 * Spec.rwPow H j x v.1
      let bc : Sc → ℝ := fun v => 4 * Spec.rwPow H j x v.1
      have hmean_Xc : ∀ v : Sc, (FinProbSpace.pi Q).expect (Xc v) = 0 := fun v => by
        dsimp only [Xc]
        rw [FinProbSpace.expect_smul, hz_mean v.1, mul_zero]
      have hdenom_eq : ∑ v : Sc, (bc v - ac v) ^ 2 =
          64 * ∑ v : Sc, (Spec.rwPow H j x v.1) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by simp only [ac, bc]; ring
      have hdenom_nn : 0 ≤ ∑ v : Sc, (bc v - ac v) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      rcases eq_or_lt_of_le hdenom_nn with hden0 | hden_pos
      · have hzero : ∀ v : Sc, Spec.rwPow H j x v.1 = 0 := by
          have hsum0 : ∑ v : Sc, (Spec.rwPow H j x v.1) ^ 2 = 0 := by linarith only [hdenom_eq, hden0]
          intro v
          have hsq0 : (Spec.rwPow H j x v.1) ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 v (Finset.mem_univ v)
          exact sq_eq_zero_iff.mp hsq0
        have hemp : subBad x c = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro ω _
          have hsum0 : ∑ v : Sc, Spec.rwPow H j x v.1 * z v.1 ω = 0 :=
            Finset.sum_eq_zero fun v _ => by rw [hzero v, zero_mul]
          rw [hsum0, abs_zero]
          linarith only [hs_h_pos]
        rw [hemp, FinProbSpace.prob_empty]
        positivity
      · have hind_Xc : (FinProbSpace.pi Q).MutuallyIndep Xc := by
          refine pi_mutuallyIndep_of_disjoint_support Q (fun v : Sc => supp v.1) Xc ?_ ?_
          · intro u v huv
            exact hcls_z_disj c u.1 v.1 (Finset.mem_filter.mp u.2).2
              (Finset.mem_filter.mp v.2).2 (fun h => huv (Subtype.ext h))
          · intro v ω₁ ω₂ heq
            simp only [Xc, hz_supp v.1 ω₁ ω₂ heq]
        have hhoeff := hoeffding_ineq_abs (FinProbSpace.pi Q) Xc ac bc
          (fun v ω => by
            have h1 := (abs_le.mp (hz_abs v.1 ω)).1
            have hp := rwPow_nonneg H j x v.1
            dsimp only [Xc, ac]
            nlinarith only [h1, hp])
          (fun v ω => by
            have h1 := (abs_le.mp (hz_abs v.1 ω)).2
            have hp := rwPow_nonneg H j x v.1
            dsimp only [Xc, bc]
            nlinarith only [h1, hp])
          hind_Xc hs_h_pos.le
        have hsub_eq :
            Finset.univ.filter (fun ω => s_h ≤ |∑ v : Sc, (Xc v ω - (FinProbSpace.pi Q).expect (Xc v))|) =
              subBad x c := by
          ext ω
          simp only [subBad, Finset.mem_filter, Finset.mem_univ, true_and, hmean_Xc, sub_zero, Xc, Sc]
        rw [hsub_eq] at hhoeff
        -- Upper bound `denom ≤ 64 * (C_deg / c_deg) * (T ^ 2000)⁻¹`.
        have hdenom_le : ∑ v : Sc, (bc v - ac v) ^ 2 ≤
            64 * (C_deg / c_deg) * (T ^ (2000 : ℕ))⁻¹ := by
          rw [hdenom_eq]
          have hsub_sum : ∑ v : Sc, (Spec.rwPow H j x v.1) ^ 2 ≤
              ∑ v : V, (Spec.rwPow H j x v) ^ 2 := by
            rw [Finset.sum_coe_sort Sc (fun v => (Spec.rwPow H j x v) ^ 2)]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Sc) fun _ _ _ => sq_nonneg _
          have h41 := eq41_rwPow_sq_sum_le bp hr1 hcyc hc_pos hc_le hD_pos
            (fun v => (hdeg_bounds v).1) (fun v => (hdeg_bounds v).2) j h2j1_le_g0 x
          have hΛj : Λ ^ j ≤ (T ^ (2000 : ℕ))⁻¹ := by
            have h1 : Λ ^ j ≤ (Real.exp (-20)) ^ j := pow_le_pow_left₀ hΛ_nn hΛ_exp20 j
            rw [← Real.exp_nat_mul] at h1
            have h2 : (j : ℝ) * (-20) ≤ -(2000 : ℝ) * Real.log T := by
              have hj_ge : 100 * Real.log T ≤ (j : ℝ) := Nat.le_ceil _
              linarith
            have h3 : Real.exp (-(2000 : ℝ) * Real.log T) = (T ^ (2000 : ℕ))⁻¹ := by
              rw [neg_mul, Real.exp_neg, show (2000 : ℝ) * Real.log T = ((2000 : ℕ) : ℝ) * Real.log T by norm_num,
                Real.exp_nat_mul, Real.exp_log hT_pos]
            exact le_trans h1 (by rw [← h3]; exact Real.exp_le_exp.mpr h2)
          have hcomb : ∑ v : Sc, (Spec.rwPow H j x v.1) ^ 2 ≤
              (C_deg / c_deg) * (T ^ (2000 : ℕ))⁻¹ :=
            le_trans (le_trans hsub_sum h41)
              (mul_le_mul_of_nonneg_left hΛj (by positivity))
          linarith only [hcomb]
        -- Lower bound `2 * s_h² / denom ≥ 2 * T + Real.log (4 * C_z / δ) + 1`.
        have hexp_ge : 2 * T + Real.log (4 * (C_z : ℝ) / δ) + 1 ≤
            2 * s_h ^ 2 / ∑ v : Sc, (bc v - ac v) ^ 2 := by
          have hT_hoeff : T_hoeff ≤ T :=
            le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
              (le_trans (le_max_right _ _) hT_ge)
          have hK_pos : 0 < 32 * (C_deg / c_deg) * (C_z : ℝ) ^ 2 := by positivity
          have hdiv1 :
              2 * s_h ^ 2 / (64 * (C_deg / c_deg) * (T ^ (2000 : ℕ))⁻¹) ≤
                2 * s_h ^ 2 / ∑ v : Sc, (bc v - ac v) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hdenom_le
          have hsimp :
              2 * s_h ^ 2 / (64 * (C_deg / c_deg) * (T ^ (2000 : ℕ))⁻¹) =
                T ^ (1980 : ℕ) / (32 * (C_deg / c_deg) * (C_z : ℝ) ^ 2) := by
            have hTz : T ^ (-10 : ℤ) = (T ^ (10 : ℕ))⁻¹ := by
              rw [zpow_neg]
              norm_cast
            have hTpow : T ^ (2000 : ℕ) = T ^ (20 : ℕ) * T ^ (1980 : ℕ) := by rw [← pow_add]
            have hT20 : (T ^ (10 : ℕ)) ^ 2 = T ^ (20 : ℕ) := by rw [← pow_mul]
            simp only [s_h, hTz, div_pow, inv_pow, hT20, hTpow]
            field_simp [ne_of_gt hT_pos, ne_of_gt hCz_r_pos, ne_of_gt hc_pos, ne_of_gt hC_deg_pos]
            ring
          have hT1980 : T ^ 2 ≤ T ^ (1980 : ℕ) := by
            exact pow_le_pow_right₀ (by linarith) (by norm_num)
          have hT2_div :
              T * (3 + max 0 (Real.log (4 * (C_z : ℝ) / δ))) ≤
                T ^ 2 / (32 * (C_deg / c_deg) * (C_z : ℝ) ^ 2) := by
            rw [le_div_iff₀ hK_pos]
            have h1 := mul_le_mul_of_nonneg_left hT_hoeff hT_pos.le
            dsimp only [T_hoeff] at h1
            nlinarith only [h1]
          have hlin : 2 * T + Real.log (4 * (C_z : ℝ) / δ) + 1 ≤
              T * (3 + max 0 (Real.log (4 * (C_z : ℝ) / δ))) := by
            have hmax1 : Real.log (4 * (C_z : ℝ) / δ) ≤ max 0 (Real.log (4 * (C_z : ℝ) / δ)) :=
              le_max_right _ _
            have hmax0 : 0 ≤ max 0 (Real.log (4 * (C_z : ℝ) / δ)) := le_max_left _ _
            nlinarith only [hT2, hmax1, hmax0]
          have hstep2 : T ^ 2 / (32 * (C_deg / c_deg) * (C_z : ℝ) ^ 2) ≤
              T ^ (1980 : ℕ) / (32 * (C_deg / c_deg) * (C_z : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right hT1980 hK_pos.le
          linarith only [hdiv1, hsimp, hT2_div, hlin, hstep2]
        have hneg : -2 * s_h ^ 2 / ∑ v : Sc, (bc v - ac v) ^ 2 ≤
            -(2 * T + Real.log (4 * (C_z : ℝ) / δ) + 1) := by
          have hrew : -2 * s_h ^ 2 / ∑ v : Sc, (bc v - ac v) ^ 2 =
              -(2 * s_h ^ 2 / ∑ v : Sc, (bc v - ac v) ^ 2) := by ring
          rw [hrew]
          linarith only [hexp_ge]
        have htail :
            2 * Real.exp (-(2 * T + Real.log (4 * (C_z : ℝ) / δ) + 1)) <
              δ / (2 * (Fintype.card V : ℝ) * (C_z : ℝ)) := by
          have harg_pos : 0 < 4 * (C_z : ℝ) / δ := by positivity
          have hexp_eq :
              Real.exp (-(2 * T + Real.log (4 * (C_z : ℝ) / δ) + 1)) =
                Real.exp (-T) * Real.exp (-T) * (δ / (4 * (C_z : ℝ))) * Real.exp (-1) := by
            have hrew : -(2 * T + Real.log (4 * (C_z : ℝ) / δ) + 1) =
                (-T) + (-T) + (-Real.log (4 * (C_z : ℝ) / δ)) + (-1) := by ring
            have h3 : Real.exp (-Real.log (4 * (C_z : ℝ) / δ)) = δ / (4 * (C_z : ℝ)) := by
              rw [Real.exp_neg, Real.exp_log harg_pos, inv_div]
            rw [hrew, Real.exp_add, Real.exp_add, Real.exp_add, h3]
          rw [hexp_eq]
          have hVinv : Real.exp (-T) ≤ (Fintype.card V : ℝ)⁻¹ := by
            rw [Real.exp_neg]
            exact inv_anti₀ hVpos hV_exp
          have hsmall : Real.exp (-T) * Real.exp (-1) < 1 := by
            rw [← Real.exp_add]
            exact Real.exp_lt_one_iff.mpr (by linarith)
          have hstep1 :
              2 * (Real.exp (-T) * Real.exp (-T) * (δ / (4 * (C_z : ℝ))) * Real.exp (-1)) =
                Real.exp (-T) * (δ / (2 * (C_z : ℝ))) * (Real.exp (-T) * Real.exp (-1)) := by ring
          rw [hstep1]
          have hpos_mid : 0 < Real.exp (-T) * (δ / (2 * (C_z : ℝ))) := by positivity
          have hlt1 :
              Real.exp (-T) * (δ / (2 * (C_z : ℝ))) * (Real.exp (-T) * Real.exp (-1)) <
                Real.exp (-T) * (δ / (2 * (C_z : ℝ))) * 1 :=
            mul_lt_mul_of_pos_left hsmall hpos_mid
          have hle2 :
              Real.exp (-T) * (δ / (2 * (C_z : ℝ))) ≤
                (Fintype.card V : ℝ)⁻¹ * (δ / (2 * (C_z : ℝ))) :=
            mul_le_mul_of_nonneg_right hVinv (by positivity)
          have hrew2 : (Fintype.card V : ℝ)⁻¹ * (δ / (2 * (C_z : ℝ))) =
              δ / (2 * (Fintype.card V : ℝ) * (C_z : ℝ)) := by
            field_simp [ne_of_gt hVpos, ne_of_gt hCz_r_pos]
          linarith only [hlt1, hle2, hrew2]
        exact lt_of_le_of_lt (le_trans hhoeff (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr hneg) (by norm_num))) htail
    calc (FinProbSpace.pi Q).prob bad1
        ≤ (FinProbSpace.pi Q).prob (Finset.univ.biUnion (fun x : V =>
            Finset.univ.biUnion (fun c : Fin C_z => subBad x c))) :=
          (FinProbSpace.pi Q).prob_mono hbad1_sub
      _ ≤ ∑ x : V, (FinProbSpace.pi Q).prob
            (Finset.univ.biUnion (fun c : Fin C_z => subBad x c)) :=
          (FinProbSpace.pi Q).prob_biUnion_le _ _
      _ ≤ ∑ x : V, ∑ c : Fin C_z, (FinProbSpace.pi Q).prob (subBad x c) :=
          Finset.sum_le_sum fun x _ => (FinProbSpace.pi Q).prob_biUnion_le _ _
      _ < ∑ _x : V, ∑ _c : Fin C_z, (δ / (2 * (Fintype.card V : ℝ) * (C_z : ℝ))) := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ => ?_
          exact Finset.sum_lt_sum_of_nonempty
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hCz_pos⟩⟩) fun c _ => hper x c
      _ = δ / 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hVne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          field_simp [hVne, ne_of_gt hCz_r_pos]
  -- =========================================================================
  -- EVENT 2: `∑_x y_x² E_x(g) ≤ 22001 * b² * (ln D)² * E(g)` via `conc43_localDirichlet`
  -- =========================================================================
  let y : V → (∀ u, Ω₀ u) → ℝ := fun x ω =>
    ∑ i ∈ Finset.Ico 1 j, ∑ v : V, Spec.rwPow H i x v * z v ω
  -- Support of `y x`: union of `supp v` over `v ∈ ballFinset H x j`.
  let Ysupp : V → Finset V := fun x => (Spec.ballFinset H x j).biUnion supp
  have hy_supp : ∀ x ω₁ ω₂, (∀ u ∈ Ysupp x, ω₁ u = ω₂ u) → y x ω₁ = y x ω₂ := by
    intro x ω₁ ω₂ heq
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ Spec.ballFinset H x j
    · congr 1
      exact hz_supp v ω₁ ω₂ fun u hu => heq u (Finset.mem_biUnion.mpr ⟨v, hv, hu⟩)
    · have hv_i : v ∉ Spec.ballFinset H x i := by
        intro hmem
        apply hv
        simp only [Spec.ballFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
        exact ⟨hmem.1, le_trans hmem.2 (Finset.mem_Ico.mp hi).2.le⟩
      rw [rwPow_eq_zero_of_notMem_ball H i x v hv_i, zero_mul, zero_mul]
  -- Dependency degree of `Ysupp`.
  let Δ_y : ℕ := C_z * (Δ_H + 1) ^ (2 * j)
  have hdep_y : ∀ x : V,
      (Finset.univ.filter (fun u : V => u ≠ x ∧ (Ysupp x ∩ Ysupp u).Nonempty)).card ≤ Δ_y := by
    intro x
    let depNb : V → Finset V := fun v =>
      insert v (Finset.univ.filter (fun w : V => w ≠ v ∧ (supp v ∩ supp w).Nonempty))
    have hdepNb_card : ∀ v : V, (depNb v).card ≤ C_z := fun v => by
      have h1 : (depNb v).card ≤ 1 + (Finset.univ.filter
          (fun w : V => w ≠ v ∧ (supp v ∩ supp w).Nonempty)).card :=
        le_trans (Finset.card_insert_le _ _) (by omega)
      have h2 : (Finset.univ.filter
          (fun w : V => w ≠ v ∧ (supp v ∩ supp w).Nonempty)).card ≤ Δ_z :=
        Nat.le_floor (hdep_z v)
      omega
    have hsub :
        Finset.univ.filter (fun u : V => u ≠ x ∧ (Ysupp x ∩ Ysupp u).Nonempty) ⊆
          (Spec.ballFinset H x j).biUnion (fun v₁ =>
            (depNb v₁).biUnion (fun v₂ => Spec.ballFinset H v₂ j)) := by
      intro u hu
      obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hu).2.2
      rw [Finset.mem_inter] at hw
      obtain ⟨v₁, hv₁, hw₁⟩ := Finset.mem_biUnion.mp hw.1
      obtain ⟨v₂, hv₂, hw₂⟩ := Finset.mem_biUnion.mp hw.2
      have hv₂_dep : v₂ ∈ depNb v₁ := by
        by_cases h12 : v₂ = v₁
        · subst h12; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨Finset.mem_univ v₂, h12, ⟨w, Finset.mem_inter.mpr ⟨hw₁, hw₂⟩⟩⟩)
      have hu_ball : u ∈ Spec.ballFinset H v₂ j := by
        simp only [Spec.ballFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv₂ ⊢
        exact ⟨hv₂.1.symm, by rw [SimpleGraph.dist_comm]; exact hv₂.2⟩
      exact Finset.mem_biUnion.mpr ⟨v₁, hv₁, Finset.mem_biUnion.mpr ⟨v₂, hv₂_dep, hu_ball⟩⟩
    calc (Finset.univ.filter (fun u : V => u ≠ x ∧ (Ysupp x ∩ Ysupp u).Nonempty)).card
        ≤ ((Spec.ballFinset H x j).biUnion (fun v₁ =>
            (depNb v₁).biUnion (fun v₂ => Spec.ballFinset H v₂ j))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ v₁ ∈ Spec.ballFinset H x j,
            ((depNb v₁).biUnion (fun v₂ => Spec.ballFinset H v₂ j)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ v₁ ∈ Spec.ballFinset H x j, ∑ v₂ ∈ depNb v₁, (Spec.ballFinset H v₂ j).card :=
          Finset.sum_le_sum fun v₁ _ => Finset.card_biUnion_le
      _ ≤ ∑ _v₁ ∈ Spec.ballFinset H x j, ∑ _v₂ ∈ depNb _v₁, (Δ_H + 1) ^ j :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun v₂ _ =>
            ballFinset_card_le H hdeg_le_ΔH v₂ j
      _ ≤ ∑ _v₁ ∈ Spec.ballFinset H x j, C_z * (Δ_H + 1) ^ j := by
          refine Finset.sum_le_sum fun v₁ _ => ?_
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (hdepNb_card v₁)
      _ = (Spec.ballFinset H x j).card * (C_z * (Δ_H + 1) ^ j) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (Δ_H + 1) ^ j * (C_z * (Δ_H + 1) ^ j) :=
          Nat.mul_le_mul_right _ (ballFinset_card_le H hdeg_le_ΔH x j)
      _ = Δ_y := by
          simp only [Δ_y, two_mul, pow_add]
          ring
  -- Bound `(Δ_y + 1 : ℝ) ≤ T ^ a_y`.
  have hΔy_le_Ta : ((Δ_y + 1 : ℕ) : ℝ) ≤ T ^ a_y := by
    have hΔy_pos : 1 ≤ Δ_y := by
      have h1 : 1 ≤ (Δ_H + 1) ^ (2 * j) := Nat.one_le_pow _ _ (Nat.succ_pos Δ_H)
      exact Nat.mul_le_mul hCz_pos h1
    have hle2 : ((Δ_y + 1 : ℕ) : ℝ) ≤ 2 * (Δ_y : ℝ) := by
      have : Δ_y + 1 ≤ 2 * Δ_y := by omega
      exact_mod_cast this
    have hpow_exp : (((Δ_H + 1 : ℕ) : ℝ) ^ (2 * j)) ≤
        Real.exp (2 * L_H) * T ^ (Nat.ceil (200 * L_H)) := by
      have hbase_pos : (0 : ℝ) < ((Δ_H + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos Δ_H)
      have heq1 : (((Δ_H + 1 : ℕ) : ℝ) ^ (2 * j)) = Real.exp (((2 * j : ℕ) : ℝ) * L_H) := by
        rw [Real.exp_nat_mul, Real.exp_log hbase_pos]
      have harg : ((2 * j : ℕ) : ℝ) * L_H ≤ 2 * L_H + ((Nat.ceil (200 * L_H) : ℕ) : ℝ) * Real.log T := by
        have h2j : ((2 * j : ℕ) : ℝ) ≤ 200 * Real.log T + 2 := by
          push_cast; linarith only [hj_le]
        have hceil : 200 * L_H ≤ ((Nat.ceil (200 * L_H) : ℕ) : ℝ) := Nat.le_ceil _
        have h1 : ((2 * j : ℕ) : ℝ) * L_H ≤ (200 * Real.log T + 2) * L_H :=
          mul_le_mul_of_nonneg_right h2j hLH_nn
        have h2 : (200 * L_H) * Real.log T ≤ ((Nat.ceil (200 * L_H) : ℕ) : ℝ) * Real.log T :=
          mul_le_mul_of_nonneg_right hceil hlogT_pos.le
        linarith only [h1, h2]
      rw [heq1]
      calc Real.exp (((2 * j : ℕ) : ℝ) * L_H)
          ≤ Real.exp (2 * L_H + ((Nat.ceil (200 * L_H) : ℕ) : ℝ) * Real.log T) :=
            Real.exp_le_exp.mpr harg
        _ = Real.exp (2 * L_H) * Real.exp (((Nat.ceil (200 * L_H) : ℕ) : ℝ) * Real.log T) :=
            Real.exp_add _ _
        _ = Real.exp (2 * L_H) * T ^ (Nat.ceil (200 * L_H)) := by
            rw [Real.exp_nat_mul, Real.exp_log hT_pos]
    have hT_dep : T_dep ≤ T :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) hT_ge)
    calc ((Δ_y + 1 : ℕ) : ℝ) ≤ 2 * (Δ_y : ℝ) := hle2
      _ = 2 * (C_z : ℝ) * (((Δ_H + 1 : ℕ) : ℝ) ^ (2 * j)) := by
          simp only [Δ_y]; push_cast; ring
      _ ≤ 2 * (C_z : ℝ) * (Real.exp (2 * L_H) * T ^ (Nat.ceil (200 * L_H))) :=
          mul_le_mul_of_nonneg_left hpow_exp (by positivity)
      _ = T_dep * T ^ (Nat.ceil (200 * L_H)) := by simp only [T_dep]; ring
      _ ≤ T * T ^ (Nat.ceil (200 * L_H)) :=
          mul_le_mul_of_nonneg_right hT_dep (pow_nonneg hT_pos.le _)
      _ ≤ T ^ 2 * T ^ (Nat.ceil (200 * L_H)) :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hT2]) (pow_nonneg hT_pos.le _)
      _ = T ^ a_y := by
          simp only [a_y]
          rw [← pow_add, add_comm]
  -- Second moment bound: `∀ x, E[(y x)²] ≤ 11000 * b² * (Real.log D)²`.
  have hy_second_moment : ∀ x : V,
      (FinProbSpace.pi Q).expect (fun ω => (y x ω) ^ 2) ≤
        11000 * b ^ 2 * (Real.log D) ^ 2 := by
    intro x
    let U : ℕ → (∀ u, Ω₀ u) → ℝ := fun i ω => ∑ v : V, Spec.rwPow H i x v * z v ω
    have hmink := expect_sum_sq_le_sq_sum_sqrt (FinProbSpace.pi Q) (Finset.Ico 1 j) U
    let i₀ : ℕ := Nat.ceil (100 * Real.log D)
    have hsplit_sum :
        ∑ i ∈ Finset.Ico 1 j, Real.sqrt ((FinProbSpace.pi Q).expect (fun ω => (U i ω) ^ 2)) =
          (∑ i ∈ (Finset.Ico 1 j).filter (· < i₀),
            Real.sqrt ((FinProbSpace.pi Q).expect (fun ω => (U i ω) ^ 2))) +
          (∑ i ∈ (Finset.Ico 1 j).filter (fun i => ¬ i < i₀),
            Real.sqrt ((FinProbSpace.pi Q).expect (fun ω => (U i ω) ^ 2))) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 j) (· < i₀) _).symm
    -- Short walks `1 ≤ i < i₀`: deterministic `|U i ω| ≤ b`.
    have hshort :
        ∑ i ∈ (Finset.Ico 1 j).filter (· < i₀),
          Real.sqrt ((FinProbSpace.pi Q).expect (fun ω => (U i ω) ^ 2)) ≤
          100 * b * Real.log D := by
      have hterm : ∀ i ∈ (Finset.Ico 1 j).filter (· < i₀),
          Real.sqrt ((FinProbSpace.pi Q).expect (fun ω => (U i ω) ^ 2)) ≤ b := by
        intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1
        have hsq : (FinProbSpace.pi Q).expect (fun ω => (U i ω) ^ 2) ≤ b ^ 2 := by
          calc (FinProbSpace.pi Q).expect (fun ω => (U i ω) ^ 2)
              ≤ (FinProbSpace.pi Q).expect (fun _ => b ^ 2) := by
                refine (FinProbSpace.pi Q).expect_mono fun ω => ?_
                have h1 := abs_rwPow_sum_le_of_one_step H hdeg_pos (fun v => z v ω)
                  hb_pos.le (hPz_abs ω) i hi1 x
                have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
                rwa [sq_abs] at h2
            _ = b ^ 2 := (FinProbSpace.pi Q).expect_const _
        exact le_trans (Real.sqrt_le_sqrt hsq) (by rw [Real.sqrt_sq hb_pos.le])
      have hsub_ico : (Finset.Ico 1 j).filter (· < i₀) ⊆ Finset.Ico 1 i₀ := by
        intro i hi
        rw [Finset.mem_filter, Finset.mem_Ico] at hi
        exact Finset.mem_Ico.mpr ⟨hi.1.1, hi.2⟩
      have hcard_le : (((Finset.Ico 1 j).filter (· < i₀)).card : ℝ) ≤ 100 * Real.log D := by
        have h1 : ((Finset.Ico 1 j).filter (· < i₀)).card ≤ i₀ - 1 := by
          simpa [Nat.card_Ico] using Finset.card_le_card hsub_ico
        have hi0_pos : 1 ≤ i₀ := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by linarith))
        have h2 : (i₀ - 1 : ℝ) < 100 * Real.log D := by
          have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 100 * Real.log D)
          linarith
        have hcast : ((i₀ - 1 : ℕ) : ℝ) = (i₀ : ℝ) - 1 := Nat.cast_sub hi0_pos
        have h1r : (((Finset.Ico 1 j).filter (· < i₀)).card : ℝ) ≤ ((i₀ - 1 : ℕ) : ℝ) := by
          exact_mod_cast h1
        linarith only [h1r, hcast, h2]
      calc ∑ i ∈ (Finset.Ico 1 j).filter (· < i₀),
            Real.sqrt ((FinProbSpace.pi Q).expect (fun ω => (U i ω) ^ 2))
          ≤ ∑ _i ∈ (Finset.Ico 1 j).filter (· < i₀), b := Finset.sum_le_sum hterm
        _ = (((Finset.Ico 1 j).filter (· < i₀)).card : ℝ) * b := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (100 * Real.log D) * b := mul_le_mul_of_nonneg_right hcard_le hb_pos.le
        _ = 100 * b * Real.log D := by ring
    -- Long walks `i₀ ≤ i < j`: covariance cancellation within each independent color class.
    have hlong :
        ∑ i ∈ (Finset.Ico 1 j).filter (fun i => ¬ i < i₀),
          Real.sqrt ((FinProbSpace.pi Q).expect (fun ω => (U i ω) ^ 2)) ≤
          2 * b * Real.log D := by
      have hterm : ∀ i ∈ (Finset.Ico 1 j).filter (fun i => ¬ i < i₀),
          Real.sqrt ((FinProbSpace.pi Q).expect (fun ω => (U i ω) ^ 2)) ≤
            b * (1 / 2 : ℝ) ^ (i - i₀) := by
        intro i hi
        have hi_lt : i < j := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2
        have hi_ge : i₀ ≤ i := Nat.le_of_not_lt (Finset.mem_filter.mp hi).2
        have h2i1 : 2 * i + 1 ≤ Nat.ceil (M_g * Real.log T) :=
          le_trans (by omega) h2j1_le_g0
        -- Split `U i ω` by color classes `c : Fin C_z` and apply Cauchy-Schwarz over `c`.
        have hUi_sq : ∀ ω, (U i ω) ^ 2 ≤ (C_z : ℝ) * ∑ c : Fin C_z,
            (∑ v ∈ Finset.univ.filter (fun v : V => cls_z v = c),
              Spec.rwPow H i x v * z v ω) ^ 2 := by
          intro ω
          have hpart : U i ω = ∑ c : Fin C_z,
              ∑ v ∈ Finset.univ.filter (fun v : V => cls_z v = c),
                Spec.rwPow H i x v * z v ω :=
            (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
              (g := cls_z) (fun _ _ => Finset.mem_univ _)
              (f := fun v => Spec.rwPow H i x v * z v ω)).symm
          rw [hpart]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin C_z))
            (fun _ => (1 : ℝ))
            (fun c => ∑ v ∈ Finset.univ.filter (fun v : V => cls_z v = c),
              Spec.rwPow H i x v * z v ω)
          simpa using hcs
        have hcls_var : ∀ c : Fin C_z,
            (FinProbSpace.pi Q).expect (fun ω =>
              (∑ v ∈ Finset.univ.filter (fun v : V => cls_z v = c),
                Spec.rwPow H i x v * z v ω) ^ 2) ≤
              16 * ∑ v ∈ Finset.univ.filter (fun v : V => cls_z v = c),
                (Spec.rwPow H i x v) ^ 2 := by
          intro c
          let Sc := Finset.univ.filter (fun v : V => cls_z v = c)
          change (FinProbSpace.pi Q).expect (fun ω =>
            (∑ v ∈ Sc, Spec.rwPow H i x v * z v ω) ^ 2) ≤
            16 * ∑ v ∈ Sc, (Spec.rwPow H i x v) ^ 2
          have hexp : ∀ ω, (∑ v ∈ Sc, Spec.rwPow H i x v * z v ω) ^ 2 =
              ∑ u ∈ Sc, ∑ v ∈ Sc,
                (Spec.rwPow H i x u * Spec.rwPow H i x v) * (z u ω * z v ω) := fun ω => by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by ring
          simp_rw [hexp, FinProbSpace.expect_sum, FinProbSpace.expect_smul]
          have hdiag : ∀ u ∈ Sc,
              ∑ v ∈ Sc, (Spec.rwPow H i x u * Spec.rwPow H i x v) *
                (FinProbSpace.pi Q).expect (fun ω => z u ω * z v ω) =
              (Spec.rwPow H i x u) ^ 2 *
                (FinProbSpace.pi Q).expect (fun ω => (z u ω) ^ 2) := by
            intro u hu
            rw [Finset.sum_eq_single u]
            · congr 1
              · ring
              · congr 1
                ext ω
                ring
            · intro v hv hvu
              have hdisj := hcls_z_disj c u v (Finset.mem_filter.mp hu).2
                (Finset.mem_filter.mp hv).2 hvu.symm
              rw [FinProbSpace.pi_expect_mul_of_disjoint_support Q hdisj (hz_supp u) (hz_supp v),
                hz_mean u, zero_mul, mul_zero]
            · intro h; exact absurd hu h
          rw [Finset.sum_congr rfl hdiag, Finset.mul_sum]
          refine Finset.sum_le_sum fun u _ => ?_
          have hzsq : (FinProbSpace.pi Q).expect (fun ω => (z u ω) ^ 2) ≤ 16 := by
            calc (FinProbSpace.pi Q).expect (fun ω => (z u ω) ^ 2)
                ≤ (FinProbSpace.pi Q).expect (fun _ => (16 : ℝ)) := by
                  refine (FinProbSpace.pi Q).expect_mono fun ω => ?_
                  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hz_abs u ω) 2
                  rw [sq_abs] at h1
                  linarith only [h1]
              _ = 16 := (FinProbSpace.pi Q).expect_const _
          have hmul := mul_le_mul_of_nonneg_left hzsq (sq_nonneg (Spec.rwPow H i x u))
          linarith only [hmul]
        have hEU2 : (FinProbSpace.pi Q).expect (fun ω => (U i ω) ^ 2) ≤
            16 * (C_z : ℝ) * (C_deg / c_deg) * Λ ^ i := by
          have hsum_all :
              ∑ c : Fin C_z, ∑ v ∈ Finset.univ.filter (fun v : V => cls_z v = c),
                (Spec.rwPow H i x v) ^ 2 = ∑ v : V, (Spec.rwPow H i x v) ^ 2 :=
            Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
              (g := cls_z) (fun _ _ => Finset.mem_univ _) (f := fun v => (Spec.rwPow H i x v) ^ 2)
          have h41 := eq41_rwPow_sq_sum_le bp hr1 hcyc hc_pos hc_le hD_pos
            (fun v => (hdeg_bounds v).1) (fun v => (hdeg_bounds v).2) i h2i1 x
          calc (FinProbSpace.pi Q).expect (fun ω => (U i ω) ^ 2)
              ≤ (FinProbSpace.pi Q).expect (fun ω => (C_z : ℝ) * ∑ c : Fin C_z,
                  (∑ v ∈ Finset.univ.filter (fun v : V => cls_z v = c),
                    Spec.rwPow H i x v * z v ω) ^ 2) := (FinProbSpace.pi Q).expect_mono hUi_sq
            _ = (C_z : ℝ) * ∑ c : Fin C_z, (FinProbSpace.pi Q).expect (fun ω =>
                  (∑ v ∈ Finset.univ.filter (fun v : V => cls_z v = c),
                    Spec.rwPow H i x v * z v ω) ^ 2) := by
                rw [FinProbSpace.expect_smul, FinProbSpace.expect_sum]
            _ ≤ (C_z : ℝ) * ∑ c : Fin C_z, 16 *
                  ∑ v ∈ Finset.univ.filter (fun v : V => cls_z v = c),
                    (Spec.rwPow H i x v) ^ 2 :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hcls_var c) hCz_r_pos.le
            _ = 16 * (C_z : ℝ) * ∑ v : V, (Spec.rwPow H i x v) ^ 2 := by
                rw [← Finset.mul_sum, hsum_all]; ring
            _ ≤ 16 * (C_z : ℝ) * ((C_deg / c_deg) * Λ ^ i) :=
                mul_le_mul_of_nonneg_left h41 (by positivity)
            _ = 16 * (C_z : ℝ) * (C_deg / c_deg) * Λ ^ i := by ring
        have hΛi_split : Λ ^ i = Λ ^ i₀ * Λ ^ (i - i₀) := by
          rw [← pow_add, Nat.add_sub_of_le hi_ge]
        have hΛi0 : Λ ^ i₀ ≤ (D ^ (100 : ℕ))⁻¹ := by
          have h1 : Λ ^ i₀ ≤ (Real.exp (-1)) ^ i₀ := pow_le_pow_left₀ hΛ_nn hΛ_exp1 i₀
          rw [← Real.exp_nat_mul] at h1
          have h2 : (i₀ : ℝ) * (-1) ≤ -(100 : ℝ) * Real.log D := by
            have := Nat.le_ceil (100 * Real.log D)
            linarith
          have h3 : Real.exp (-(100 : ℝ) * Real.log D) = (D ^ (100 : ℕ))⁻¹ := by
            rw [neg_mul, Real.exp_neg,
              show (100 : ℝ) * Real.log D = ((100 : ℕ) : ℝ) * Real.log D by norm_num,
              Real.exp_nat_mul, Real.exp_log hD_pos]
          exact le_trans h1 (by rw [← h3]; exact Real.exp_le_exp.mpr h2)
        have hpref_le : 16 * (C_z : ℝ) * (C_deg / c_deg) * Λ ^ i₀ ≤ b ^ 2 := by
          have hD_thr : 32 * (C_deg / c_deg) ≤ D := by
            have h1 : 32 * (C_deg / c_deg) + 1 ≤ D :=
              le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD_ge
            linarith
          have hDpow : D ^ (32 : ℕ) ≤ D ^ (100 : ℕ) := pow_le_pow_right₀ hD1 (by norm_num)
          have h1 : 16 * (C_z : ℝ) * (C_deg / c_deg) ≤ D ^ (31 : ℕ) := by
            have hC_div_nn : 0 ≤ C_deg / c_deg := by positivity
            have h2 : 16 * (C_z : ℝ) * (C_deg / c_deg) ≤ 32 * (C_deg / c_deg) * D ^ (30 : ℕ) := by
              nlinarith only [hCz_le, hC_div_nn]
            have h3 : 32 * (C_deg / c_deg) * D ^ (30 : ℕ) ≤ D * D ^ (30 : ℕ) :=
              mul_le_mul_of_nonneg_right hD_thr (by positivity)
            have h4 : D * D ^ (30 : ℕ) = D ^ (31 : ℕ) := by ring
            linarith only [h2, h3, h4]
          have h2 : D ^ (31 : ℕ) * (D ^ (100 : ℕ))⁻¹ ≤ D⁻¹ := by
            have hinv : (D ^ (100 : ℕ))⁻¹ ≤ (D ^ (32 : ℕ))⁻¹ :=
              inv_anti₀ (pow_pos hD_pos _) hDpow
            have hmul := mul_le_mul_of_nonneg_left hinv (pow_nonneg hD_pos.le (31 : ℕ))
            have heq : D ^ (31 : ℕ) * (D ^ (32 : ℕ))⁻¹ = D⁻¹ := by
              have h32 : D ^ (32 : ℕ) = D ^ (31 : ℕ) * D := by rw [pow_succ]
              rw [h32]
              field_simp [ne_of_gt hD_pos]
            rwa [heq] at hmul
          calc 16 * (C_z : ℝ) * (C_deg / c_deg) * Λ ^ i₀
              ≤ D ^ (31 : ℕ) * (D ^ (100 : ℕ))⁻¹ :=
                mul_le_mul h1 hΛi0 (pow_nonneg hΛ_nn _) (by positivity)
            _ ≤ D⁻¹ := h2
            _ ≤ b ^ 2 := hDinv_le_bsq
        have hΛ_rem : Λ ^ (i - i₀) ≤ ((1 / 2 : ℝ) ^ (i - i₀)) ^ 2 := by
          have h1 : Λ ^ (i - i₀) ≤ (1 / 4 : ℝ) ^ (i - i₀) :=
            pow_le_pow_left₀ hΛ_nn hΛ_quarter (i - i₀)
          have h2 : (1 / 4 : ℝ) ^ (i - i₀) = ((1 / 2 : ℝ) ^ (i - i₀)) ^ 2 := by
            rw [← pow_mul, mul_comm, pow_mul]
            norm_num
          rwa [h2] at h1
        have hsq_bound : (FinProbSpace.pi Q).expect (fun ω => (U i ω) ^ 2) ≤
            (b * (1 / 2 : ℝ) ^ (i - i₀)) ^ 2 := by
          rw [hΛi_split] at hEU2
          have h1 : 16 * (C_z : ℝ) * (C_deg / c_deg) * (Λ ^ i₀ * Λ ^ (i - i₀)) =
              (16 * (C_z : ℝ) * (C_deg / c_deg) * Λ ^ i₀) * Λ ^ (i - i₀) := by ring
          rw [h1] at hEU2
          have h2 : (16 * (C_z : ℝ) * (C_deg / c_deg) * Λ ^ i₀) * Λ ^ (i - i₀) ≤
              b ^ 2 * ((1 / 2 : ℝ) ^ (i - i₀)) ^ 2 :=
            mul_le_mul hpref_le hΛ_rem (pow_nonneg hΛ_nn _) (sq_nonneg b)
          have h3 : b ^ 2 * ((1 / 2 : ℝ) ^ (i - i₀)) ^ 2 = (b * (1 / 2 : ℝ) ^ (i - i₀)) ^ 2 := by
            ring
          linarith only [hEU2, h2, h3]
        exact le_trans (Real.sqrt_le_sqrt hsq_bound)
          (by rw [Real.sqrt_sq (by positivity)])
      have hgeom : ∑ i ∈ (Finset.Ico 1 j).filter (fun i => ¬ i < i₀),
          b * (1 / 2 : ℝ) ^ (i - i₀) ≤ 2 * b := by
        rw [← Finset.mul_sum]
        have hsum_le :
            ∑ i ∈ (Finset.Ico 1 j).filter (fun i => ¬ i < i₀), (1 / 2 : ℝ) ^ (i - i₀) ≤
              ∑ k ∈ Finset.range j, (1 / 2 : ℝ) ^ k := by
          have himg :
              ∑ i ∈ (Finset.Ico 1 j).filter (fun i => ¬ i < i₀), (1 / 2 : ℝ) ^ (i - i₀) =
                ∑ k ∈ ((Finset.Ico 1 j).filter (fun i => ¬ i < i₀)).image (fun i => i - i₀),
                  (1 / 2 : ℝ) ^ k := by
            refine (Finset.sum_image ?_).symm
            intro a ha b' hb' heq
            dsimp only at heq
            have ha' : i₀ ≤ a := Nat.le_of_not_lt (Finset.mem_filter.mp ha).2
            have hb'' : i₀ ≤ b' := Nat.le_of_not_lt (Finset.mem_filter.mp hb').2
            omega
          rw [himg]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro k hk
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
          have hij : i < j := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2
          exact Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Nat.sub_le i i₀) hij)
        have hle2 := le_trans hsum_le (sum_geom_half_le_two j)
        have hmul := mul_le_mul_of_nonneg_left hle2 hb_pos.le
        linarith only [hmul]
      have h1 := le_trans (Finset.sum_le_sum hterm) hgeom
      have h2 : 2 * b ≤ 2 * b * Real.log D := by nlinarith only [hb_pos, hlogD_ge1]
      linarith only [h1, h2]
    have htot_sqrt :
        ∑ i ∈ Finset.Ico 1 j, Real.sqrt ((FinProbSpace.pi Q).expect (fun ω => (U i ω) ^ 2)) ≤
          102 * b * Real.log D := by
      linarith only [hsplit_sum, hshort, hlong]
    have hnn_sum : 0 ≤ ∑ i ∈ Finset.Ico 1 j,
        Real.sqrt ((FinProbSpace.pi Q).expect (fun ω => (U i ω) ^ 2)) :=
      Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have hsq := pow_le_pow_left₀ hnn_sum htot_sqrt 2
    have hnum : (102 * b * Real.log D) ^ 2 ≤ 11000 * b ^ 2 * (Real.log D) ^ 2 := by
      have hnn : 0 ≤ b ^ 2 * (Real.log D) ^ 2 := by positivity
      nlinarith only [hnn]
    exact le_trans hmink (le_trans hsq hnum)
  -- Local energy bound `y_x² * E_x(g) ≤ (T ^ (2 a_y + 6))⁻¹ * E(g)` via `eq42_localDirichlet_on_subset`.
  let k_loc : ℕ := (2 * a_y + 10) * Nat.ceil (Real.log T)
  have h2kloc1 : 2 * k_loc + 1 ≤ Nat.ceil (M_g * Real.log T) := by
    have hceil_le : (Nat.ceil (Real.log T) : ℝ) ≤ 2 * Real.log T := by
      have := Nat.ceil_lt_add_one hlogT_pos.le
      linarith only [this, hlogT_ge1]
    have h1 : ((2 * k_loc + 1 : ℕ) : ℝ) ≤ (4 * ((2 * a_y + 10 : ℕ) : ℝ) + 4) * Real.log T := by
      simp only [k_loc]
      push_cast
      have ha_nn : (0 : ℝ) ≤ ((2 * a_y + 10 : ℕ) : ℝ) := by positivity
      nlinarith only [hceil_le, hlogT_ge1, ha_nn]
    have h2 : (4 * ((2 * a_y + 10 : ℕ) : ℝ) + 4) * Real.log T ≤ M_g * Real.log T :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hlogT_pos.le
    have h3 : ((2 * k_loc + 1 : ℕ) : ℝ) ≤ (Nat.ceil (M_g * Real.log T) : ℝ) :=
      le_trans (le_trans h1 h2) (Nat.le_ceil _)
    exact_mod_cast h3
  let M_y : ℝ := (T ^ (2 * a_y + 6))⁻¹
  have hMy_pos : 0 < M_y := by positivity
  have hMy_bound : ∀ x ω, ∀ g ∈ Spec.spectralSubspace H ν,
      (y x ω) ^ 2 * localDirichlet H x g ≤ M_y * dirichletEnergy H g := by
    intro x ω g hgL
    have hy_abs : |y x ω| ≤ 4 * (j : ℝ) := by
      calc |y x ω| ≤ ∑ i ∈ Finset.Ico 1 j, |∑ v : V, Spec.rwPow H i x v * z v ω| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.Ico 1 j, (4 : ℝ) :=
            Finset.sum_le_sum fun i _ => abs_rwPow_sum_le_of_sup H hdeg_pos (fun v => z v ω)
              (fun v => hz_abs v ω) i x
        _ = ((Finset.Ico 1 j).card : ℝ) * 4 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (j : ℝ) * 4 := by
            have hle : (Finset.Ico 1 j).card ≤ j := by simp [Nat.card_Ico]
            have hler : ((Finset.Ico 1 j).card : ℝ) ≤ (j : ℝ) := by exact_mod_cast hle
            linarith only [hler]
        _ = 4 * (j : ℝ) := by ring
    have hy_sq : (y x ω) ^ 2 ≤ 16 * (j : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hy_abs 2
      rw [sq_abs] at h1
      linarith only [h1]
    have hβ_mass : Spec.rwMassLe H k_loc {x}
        ((C_deg / c_deg) * ν ^ (2 * k_loc) * Real.exp (-(k_loc : ℝ))) := by
      intro u
      simp only [Spec.rwMass, Finset.sum_singleton]
      have h41 := eq41_rwPow_le_of_cycleCond bp hr1 hcyc hc_pos hc_le hD_pos
        (fun v => (hdeg_bounds v).1) (fun v => (hdeg_bounds v).2) k_loc h2kloc1 u x
      have hpow : Λ ^ k_loc ≤ ν ^ (2 * k_loc) * Real.exp (-(k_loc : ℝ)) := by
        have h1 : Λ ^ k_loc ≤ (ν ^ 2 * Real.exp (-1)) ^ k_loc :=
          pow_le_pow_left₀ hΛ_nn hΛ_nu k_loc
        rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul] at h1
        simpa [mul_neg, mul_one] using h1
      have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ C_deg / c_deg)
      linarith only [h41, hmul]
    have h42 := eq42_localDirichlet_on_subset H hdeg_pos hν0 hCP.le hP hgL hβ_mass
    simp only [Finset.sum_singleton] at h42
    have hcancel_nu : ν ^ (2 * k_loc) * ν ^ (-(2 * (k_loc : ℤ))) = 1 := by
      have hne : ν ≠ 0 := ne_of_gt hν0
      have hpow : ν ^ (2 * k_loc) = ν ^ (2 * (k_loc : ℤ)) := by
        rw [← zpow_natCast]
        norm_cast
      rw [hpow, ← zpow_add₀ hne, add_neg_cancel, zpow_zero]
    have h42_simp : localDirichlet H x g ≤
        4 * C_P * (C_deg / c_deg) * T ^ 2 * Real.exp (-(k_loc : ℝ)) * dirichletEnergy H g := by
      have heq :
          4 * C_P * T ^ 2 * ((C_deg / c_deg) * ν ^ (2 * k_loc) * Real.exp (-(k_loc : ℝ))) *
            ν ^ (-(2 * (k_loc : ℤ))) * dirichletEnergy H g =
          4 * C_P * (C_deg / c_deg) * T ^ 2 * Real.exp (-(k_loc : ℝ)) *
            (ν ^ (2 * k_loc) * ν ^ (-(2 * (k_loc : ℤ)))) * dirichletEnergy H g := by ring
      rw [heq, hcancel_nu, mul_one] at h42
      exact h42
    have hexp_kloc : Real.exp (-(k_loc : ℝ)) ≤ (T ^ (2 * a_y + 10))⁻¹ := by
      have hk_ge : ((2 * a_y + 10 : ℕ) : ℝ) * Real.log T ≤ (k_loc : ℝ) := by
        simp only [k_loc]
        push_cast
        exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
      have heq : Real.exp (-(((2 * a_y + 10 : ℕ) : ℝ) * Real.log T)) = (T ^ (2 * a_y + 10))⁻¹ := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hT_pos]
      rw [← heq]
      exact Real.exp_le_exp.mpr (neg_le_neg hk_ge)
    have hcoef_le :
        16 * (j : ℝ) ^ 2 * (4 * C_P * (C_deg / c_deg) * T ^ 2 * (T ^ (2 * a_y + 10))⁻¹) ≤ M_y := by
      have hT_loc : T_loc ≤ T :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
          (le_trans (le_max_right _ _) hT_ge)
      have hj2 : (j : ℝ) ^ 2 ≤ 102 ^ 2 * 4 * T := by
        have h1 : (j : ℝ) ≤ 102 * Real.log T := by linarith only [hj_le101, hlogT_pos]
        have h2 := pow_le_pow_left₀ (Nat.cast_nonneg j) h1 2
        have h3 := log_sq_le_four_mul (by linarith : (1 : ℝ) ≤ T)
        nlinarith only [h2, h3]
      have hnum : 64 * C_P * (C_deg / c_deg) * (j : ℝ) ^ 2 ≤ T ^ 2 := by
        have h1 : 64 * C_P * (C_deg / c_deg) * (j : ℝ) ^ 2 ≤ T_loc * T := by
          dsimp only [T_loc]
          have hcoef_nn : 0 ≤ 64 * C_P * (C_deg / c_deg) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hj2 hcoef_nn
          linarith only [hmul]
        nlinarith only [h1, hT_loc, hT_pos]
      have hpow_split : T ^ (2 * a_y + 10) = T ^ 4 * T ^ (2 * a_y + 6) := by
        rw [← pow_add]
        congr 1
        omega
      have hrew :
          16 * (j : ℝ) ^ 2 * (4 * C_P * (C_deg / c_deg) * T ^ 2 * (T ^ (2 * a_y + 10))⁻¹) =
            (64 * C_P * (C_deg / c_deg) * (j : ℝ) ^ 2) * (T ^ 2 * (T ^ (2 * a_y + 10))⁻¹) := by
        ring
      rw [hrew]
      have hstep :
          (64 * C_P * (C_deg / c_deg) * (j : ℝ) ^ 2) * (T ^ 2 * (T ^ (2 * a_y + 10))⁻¹) ≤
            T ^ 2 * (T ^ 2 * (T ^ (2 * a_y + 10))⁻¹) :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
      have hEq : T ^ 2 * (T ^ 2 * (T ^ (2 * a_y + 10))⁻¹) = M_y := by
        simp only [M_y, hpow_split]
        field_simp [ne_of_gt hT_pos]
      rwa [hEq] at hstep
    have hloc_le : localDirichlet H x g ≤
        4 * C_P * (C_deg / c_deg) * T ^ 2 * (T ^ (2 * a_y + 10))⁻¹ * dirichletEnergy H g := by
      refine le_trans h42_simp ?_
      have h1 : 4 * C_P * (C_deg / c_deg) * T ^ 2 * Real.exp (-(k_loc : ℝ)) ≤
          4 * C_P * (C_deg / c_deg) * T ^ 2 * (T ^ (2 * a_y + 10))⁻¹ :=
        mul_le_mul_of_nonneg_left hexp_kloc (by positivity)
      exact mul_le_mul_of_nonneg_right h1 (dirichletEnergy_nonneg H g)
    calc (y x ω) ^ 2 * localDirichlet H x g
        ≤ (16 * (j : ℝ) ^ 2) *
            (4 * C_P * (C_deg / c_deg) * T ^ 2 * (T ^ (2 * a_y + 10))⁻¹ * dirichletEnergy H g) :=
          mul_le_mul hy_sq hloc_le (localDirichlet_nonneg H x g) (by positivity)
      _ = (16 * (j : ℝ) ^ 2 * (4 * C_P * (C_deg / c_deg) * T ^ 2 * (T ^ (2 * a_y + 10))⁻¹)) *
            dirichletEnergy H g := by ring
      _ ≤ M_y * dirichletEnergy H g :=
          mul_le_mul_of_nonneg_right hcoef_le (dirichletEnergy_nonneg H g)
  -- Apply `conc43_localDirichlet` + `bernstein_tail_43_lt` to `a x ω = (y x ω)²`.
  let bad2 : Finset (∀ u, Ω₀ u) :=
    Finset.univ.filter (fun ω =>
      ∃ g ∈ Spec.spectralSubspace H ν,
        T⁻¹ * dirichletEnergy H g <
          |∑ x : V, ((y x ω) ^ 2 - (FinProbSpace.pi Q).expect (fun ω' => (y x ω') ^ 2)) *
            localDirichlet H x g|)
  have hbad2_prob : (FinProbSpace.pi Q).prob bad2 < δ / 2 := by
    let C_mean : ℝ := 22000 * b ^ 2 * (Real.log D) ^ 2
    have hmean_y : ∀ g ∈ Spec.spectralSubspace H ν,
        ∑ x : V, (FinProbSpace.pi Q).expect (fun ω' => (y x ω') ^ 2) * localDirichlet H x g ≤
          C_mean * dirichletEnergy H g := by
      intro g _
      calc ∑ x : V, (FinProbSpace.pi Q).expect (fun ω' => (y x ω') ^ 2) * localDirichlet H x g
          ≤ ∑ x : V, (11000 * b ^ 2 * (Real.log D) ^ 2) * localDirichlet H x g :=
            Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_right (hy_second_moment x) (localDirichlet_nonneg H x g)
        _ = (11000 * b ^ 2 * (Real.log D) ^ 2) * ∑ x : V, localDirichlet H x g :=
            (Finset.mul_sum _ _ _).symm
        _ = C_mean * dirichletEnergy H g := by
            unfold dirichletEnergy
            simp only [C_mean]
            ring
    have h43 := conc43_localDirichlet H (Spec.spectralSubspace H ν) hP hdeg_pos Q Ysupp
      hdep_y (fun x ω => (y x ω) ^ 2) (fun _ _ => sq_nonneg _)
      (fun x ω₁ ω₂ heq => by rw [hy_supp x ω₁ ω₂ heq])
      hMy_pos (by positivity) (inv_pos.mpr hT_pos) hMy_bound hmean_y
    have hMy_T : M_y * T ^ (2 * a_y + 6) ≤ 1 := by
      simp only [M_y]
      rw [inv_mul_cancel₀ (pow_pos hT_pos _).ne']
    have hT_bern_le :
        2 * (C_mean + 1) * ((a_y : ℝ) + 3 + max 0 (Real.log ((1 : ℕ) / (δ / 2)))) ≤ T := by
      have h1 : T_bern ≤ T :=
        le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
          (le_trans (le_max_right _ _) hT_ge)
      have hCm_le : C_mean ≤ 22000 * (Real.log D) ^ 2 := by
        have hb2 : b ^ 2 ≤ 1 := by nlinarith only [hb_pos, hb_hi]
        have hnn : 0 ≤ 22000 * (Real.log D) ^ 2 := by positivity
        nlinarith only [hb2, hnn]
      have harg_eq : ((1 : ℕ) : ℝ) / (δ / 2) = 2 / δ := by ring
      rw [harg_eq]
      have hfac_nn : 0 ≤ (a_y : ℝ) + 3 + max 0 (Real.log (2 / δ)) := by
        have := le_max_left (0 : ℝ) (Real.log (2 / δ))
        positivity
      have hle_bern :
          2 * (C_mean + 1) * ((a_y : ℝ) + 3 + max 0 (Real.log (2 / δ))) ≤ T_bern :=
        mul_le_mul_of_nonneg_right (by linarith only [hCm_le]) hfac_nn
      exact le_trans hle_bern h1
    have htail := bernstein_tail_43_lt hT2 (Nat.succ_pos Δ_y) Nat.one_pos hV_exp hΔy_le_Ta
      hMy_pos hMy_T (by positivity) (by positivity : 0 < δ / 2) hT_bern_le
    simp only [Nat.cast_one, one_mul] at htail
    exact lt_of_le_of_lt h43 htail
  -- =========================================================================
  -- STEP 5: DETERMINISTIC ASSEMBLY ON GOOD OUTCOMES `ω ∉ bad1 ∪ bad2`
  -- =========================================================================
  have htarget_sub :
      Finset.univ.filter (fun ω =>
        ∃ S : Finset V,
          let f : V → ℝ := fun v => if v ∈ S then 1 else 0
          3200 * b * Real.log D * dirichletEnergy H f +
            T ^ (-10 : ℤ) * degNormSq H f <
            |degInner H f (rwOp H (fun v => z v ω))|) ⊆ bad1 ∪ bad2 := by
    intro ω hω
    by_contra hnot
    have hnot1 : ω ∉ bad1 := fun h => hnot (Finset.mem_union_left _ h)
    have hnot2 : ω ∉ bad2 := fun h => hnot (Finset.mem_union_right _ h)
    have hPj_le : ∀ x : V, |∑ v : V, Spec.rwPow H j x v * z v ω| ≤ T ^ (-10 : ℤ) := by
      intro x
      by_contra hgt
      push Not at hgt
      exact hnot1 (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, ⟨x, hgt⟩⟩)
    have hy2_loc : ∀ g ∈ Spec.spectralSubspace H ν,
        ∑ x : V, (y x ω) ^ 2 * localDirichlet H x g ≤
          22001 * b ^ 2 * (Real.log D) ^ 2 * dirichletEnergy H g := by
      intro g hgL
      have hdev :
          |∑ x : V, ((y x ω) ^ 2 - (FinProbSpace.pi Q).expect (fun ω' => (y x ω') ^ 2)) *
            localDirichlet H x g| ≤ T⁻¹ * dirichletEnergy H g := by
        by_contra hgt
        push Not at hgt
        exact hnot2 (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, ⟨g, hgL, hgt⟩⟩)
      have hmean_g :
          ∑ x : V, (FinProbSpace.pi Q).expect (fun ω' => (y x ω') ^ 2) * localDirichlet H x g ≤
            22000 * b ^ 2 * (Real.log D) ^ 2 * dirichletEnergy H g := by
        calc ∑ x : V, (FinProbSpace.pi Q).expect (fun ω' => (y x ω') ^ 2) * localDirichlet H x g
            ≤ ∑ x : V, (11000 * b ^ 2 * (Real.log D) ^ 2) * localDirichlet H x g :=
              Finset.sum_le_sum fun x _ =>
                mul_le_mul_of_nonneg_right (hy_second_moment x) (localDirichlet_nonneg H x g)
          _ = (11000 * b ^ 2 * (Real.log D) ^ 2) * ∑ x : V, localDirichlet H x g :=
              (Finset.mul_sum _ _ _).symm
          _ = 22000 * b ^ 2 * (Real.log D) ^ 2 * dirichletEnergy H g := by
              unfold dirichletEnergy; ring
      have hTinv_le : T⁻¹ ≤ b ^ 2 * (Real.log D) ^ 2 := by
        have h1 : T⁻¹ ≤ D⁻¹ := inv_anti₀ hD_pos hTD
        have h2 : 1 ≤ (Real.log D) ^ 2 := by nlinarith only [hlogD_ge1]
        have h3 : T⁻¹ ≤ b ^ 2 := le_trans h1 hDinv_le_bsq
        have h4 : b ^ 2 ≤ b ^ 2 * (Real.log D) ^ 2 :=
          le_mul_of_one_le_right (sq_nonneg b) h2
        linarith only [h3, h4]
      have hsplit_g :
          ∑ x : V, (y x ω) ^ 2 * localDirichlet H x g =
            (∑ x : V, (FinProbSpace.pi Q).expect (fun ω' => (y x ω') ^ 2) * localDirichlet H x g) +
            ∑ x : V, ((y x ω) ^ 2 - (FinProbSpace.pi Q).expect (fun ω' => (y x ω') ^ 2)) *
              localDirichlet H x g := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      have hup := (abs_le.mp hdev).2
      have hE_nn := dirichletEnergy_nonneg H g
      have hTinv_E : T⁻¹ * dirichletEnergy H g ≤ b ^ 2 * (Real.log D) ^ 2 * dirichletEnergy H g :=
        mul_le_mul_of_nonneg_right hTinv_le hE_nn
      linarith only [hsplit_g, hmean_g, hup, hTinv_E]
    obtain ⟨S, hS_bad⟩ := (Finset.mem_filter.mp hω).2
    have htotal := lemma52_deterministic_assembly H hdeg_pos hν0 hν1 hD_pos hlogD_ge1
      hT_pos (by linarith) hTD hb_pos hDinv_le_b hj_ge1 (fun v => z v ω) (hPz_abs ω)
      hPj_le hy2_loc S
    exact absurd hS_bad (not_lt.mpr htotal)
  calc (FinProbSpace.pi Q).prob (Finset.univ.filter (fun ω =>
        ∃ S : Finset V,
          let f : V → ℝ := fun v => if v ∈ S then 1 else 0
          3200 * b * Real.log D * dirichletEnergy H f +
            T ^ (-10 : ℤ) * degNormSq H f <
            |degInner H f (rwOp H (fun v => z v ω))|))
      ≤ (FinProbSpace.pi Q).prob (bad1 ∪ bad2) := (FinProbSpace.pi Q).prob_mono htarget_sub
    _ ≤ (FinProbSpace.pi Q).prob bad1 + (FinProbSpace.pi Q).prob bad2 :=
        (FinProbSpace.pi Q).prob_union_le bad1 bad2
    _ < δ / 2 + δ / 2 := add_lt_add hbad1_prob hbad2_prob
    _ = δ := add_halves δ

end Conjectures.Erdos.P585
