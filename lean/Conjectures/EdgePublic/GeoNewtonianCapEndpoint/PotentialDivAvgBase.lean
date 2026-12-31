import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonianBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernelAbs
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.FirstVariation

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernel
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernelAbs
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.FirstVariation

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgBase

/-! ### Section 1: Pullback Short-Range Kernel and Grid Covering Geometry -/

/-- Pullback of the short-range sphere first-variation kernel onto microscopic chart coordinates. -/
def K_chart_short (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) (R L : ℝ) (w : Ed d → Ed d)
    (u v : Ed d) : ℝ :=
  if u = v then 0 else
    (shortKDeriv ((d : ℝ) - 1) L ‖eaMicro d hd U R u - eaMicro d hd U R v‖ /
      ‖eaMicro d hd U R u - eaMicro d hd U R v‖) *
    inner ℝ (eaMicro d hd U R u - eaMicro d hd U R v)
      (fderiv ℝ (eaMicro d hd U R) u (w u) - fderiv ℝ (eaMicro d hd U R) v (w v))

/-- Symmetry of the pullback short-range kernel `K_chart_short`. -/
lemma K_chart_short_symm (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) (R L : ℝ) (w : Ed d → Ed d)
    (u v : Ed d) :
    K_chart_short d hd U R L w u v = K_chart_short d hd U R L w v u := by
  unfold K_chart_short
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := Ne.symm huv
    simp only [huv, hvu, ite_false]
    rw [norm_sub_rev (eaMicro d hd U R u) (eaMicro d hd U R v),
      ← neg_sub (eaMicro d hd U R v) (eaMicro d hd U R u),
      ← neg_sub (fderiv ℝ (eaMicro d hd U R) v (w v)) (fderiv ℝ (eaMicro d hd U R) u (w u)),
      inner_neg_neg]

/-- Lattice corner `k • W` in `Ed d`. -/
def latCorner (d : ℕ) (W : ℝ) (k : Fin d → ℤ) : Ed d :=
  WithLp.toLp 2 (fun i : Fin d => (k i : ℝ) * W)

/-- Grid box `D_k = boxSet d (latCorner d W k) W`. -/
def gridBox (d : ℕ) (W : ℝ) (k : Fin d → ℤ) : Set (Ed d) :=
  boxSet d (latCorner d W k) W

/-- Finite grid index set `[-K_g, K_g)^d ∩ ℤ^d`. -/
def gridFinset (d : ℕ) (K_g : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Ico (-(K_g : ℤ)) (K_g : ℤ))

/-- Big cube `Q_big = [-K_g * W, K_g * W)^d`. -/
def gridUnion (d : ℕ) (W : ℝ) (K_g : ℕ) : Set (Ed d) :=
  boxSet d (WithLp.toLp 2 (fun _ : Fin d => -((K_g : ℝ) * W))) (2 * (K_g : ℝ) * W)

lemma gridFinset_card (d K_g : ℕ) : (gridFinset d K_g).card = (2 * K_g) ^ d := by
  unfold gridFinset
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Ico]
  congr 1; omega

lemma mem_gridBox_iff (d : ℕ) (W : ℝ) (k : Fin d → ℤ) (u : Ed d) :
    u ∈ gridBox d W k ↔ ∀ i : Fin d, (k i : ℝ) * W ≤ u.ofLp i ∧ u.ofLp i < ((k i : ℝ) + 1) * W := by
  unfold gridBox boxSet latCorner
  constructor <;> intro h i
  · have hi := h i; exact ⟨hi.1, by linarith only [hi.2]⟩
  · have hi := h i; exact ⟨hi.1, by linarith only [hi.2]⟩

lemma mem_gridUnion_iff (d : ℕ) (W : ℝ) (K_g : ℕ) (u : Ed d) :
    u ∈ gridUnion d W K_g ↔ ∀ i : Fin d, -((K_g : ℝ) * W) ≤ u.ofLp i ∧ u.ofLp i < (K_g : ℝ) * W := by
  unfold gridUnion boxSet
  constructor <;> intro h i
  · have hi := h i; exact ⟨hi.1, by linarith only [hi.2]⟩
  · have hi := h i; exact ⟨hi.1, by linarith only [hi.2]⟩

lemma gridBox_pairwiseDisjoint (d : ℕ) {W : ℝ} (hW : 0 < W) :
    Pairwise (fun k l : Fin d → ℤ => Disjoint (gridBox d W k) (gridBox d W l)) := by
  intro k l hkl
  rw [Set.disjoint_left]
  intro u huk hul
  apply hkl; ext i
  have hk := (mem_gridBox_iff d W k u).mp huk i
  have hl := (mem_gridBox_iff d W l u).mp hul i
  have h1 : (k i : ℝ) < (l i : ℝ) + 1 := by
    nlinarith [hk.1, hl.2, hW]
  have h2 : (l i : ℝ) < (k i : ℝ) + 1 := by
    nlinarith [hl.1, hk.2, hW]
  have h1z : k i < l i + 1 := by exact_mod_cast h1
  have h2z : l i < k i + 1 := by exact_mod_cast h2
  omega

lemma gridUnion_eq_biUnion (d : ℕ) {W : ℝ} (hW : 0 < W) (K_g : ℕ) :
    gridUnion d W K_g = ⋃ k ∈ gridFinset d K_g, gridBox d W k := by
  ext u
  simp only [mem_gridUnion_iff, Set.mem_iUnion, mem_gridBox_iff]
  constructor
  · intro hu
    let k : Fin d → ℤ := fun i => Int.floor (u.ofLp i / W)
    refine ⟨k, ?_, fun i => ?_⟩
    · simp only [gridFinset, Fintype.mem_piFinset, Finset.mem_Ico]
      intro i
      have hi := hu i
      have hlo : -((K_g : ℤ) : ℝ) ≤ u.ofLp i / W := by
        rw [le_div_iff₀ hW]; push_cast; linarith only [hi.1]
      have hhi : u.ofLp i / W < ((K_g : ℤ) : ℝ) := by
        rw [div_lt_iff₀ hW]; push_cast; linarith only [hi.2]
      exact ⟨Int.le_floor.mpr hlo, Int.floor_lt.mpr hhi⟩
    · have hfl := Int.floor_le (u.ofLp i / W)
      have hlt := Int.lt_floor_add_one (u.ofLp i / W)
      exact ⟨(le_div_iff₀ hW).mp hfl, (div_lt_iff₀ hW).mp hlt⟩
  · rintro ⟨k, hk, huk⟩ i
    simp only [gridFinset, Fintype.mem_piFinset, Finset.mem_Ico] at hk
    have hki := hk i
    have hlo : -((K_g : ℝ)) ≤ (k i : ℝ) := by exact_mod_cast hki.1
    have hhi : ((k i : ℝ) + 1) ≤ (K_g : ℝ) := by exact_mod_cast (by omega : k i + 1 ≤ (K_g : ℤ))
    have hu := huk i
    exact ⟨by nlinarith [hlo, hu.1, hW], by nlinarith [hhi, hu.2, hW]⟩

lemma norm_boxCenter_gridBox_le (d : ℕ) {W : ℝ} (hW : 0 < W) {K_g : ℕ}
    {k : Fin d → ℤ} (hk : k ∈ gridFinset d K_g) :
    ‖boxCenter d (latCorner d W k) W‖ ≤ (d : ℝ) * ((K_g : ℝ) * W) := by
  have hmem : boxCenter d (latCorner d W k) W ∈ gridUnion d W K_g := by
    rw [gridUnion_eq_biUnion d hW K_g]
    refine Set.mem_iUnion₂.mpr ⟨k, hk, ?_⟩
    intro i; unfold boxCenter latCorner
    exact ⟨by linarith only [hW], by linarith only [hW]⟩
  have hcoord : ∀ i : Fin d, |(boxCenter d (latCorner d W k) W).ofLp i| ≤ (K_g : ℝ) * W := fun i => by
    have hi := (mem_gridUnion_iff d W K_g _).mp hmem i
    exact abs_le.mpr ⟨hi.1, hi.2.le⟩
  have hsq : ‖boxCenter d (latCorner d W k) W‖ ^ 2 ≤ ((d : ℝ) * ((K_g : ℝ) * W)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖(boxCenter d (latCorner d W k) W).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin d, ((K_g : ℝ) * W) ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = (d : ℝ) * ((K_g : ℝ) * W) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (d : ℝ) ^ 2 * ((K_g : ℝ) * W) ^ 2 := by
          by_cases hd0 : d = 0
          · subst hd0; simp
          · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hd0)
            have hle : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = ((d : ℝ) * ((K_g : ℝ) * W)) ^ 2 := by ring
  nlinarith [norm_nonneg (boxCenter d (latCorner d W k) W), mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (mul_nonneg (Nat.cast_nonneg (α := ℝ) K_g) hW.le)]

/-! ### Section 2: Small-Scale `T < T_0` Bound and Divergence Riemann Sum Bound -/

/-- Support of `w` in `[-T, T]^d` implies support in `ball 0 ((d : ℝ) * T)` and `EqualAreaDiv.eucDiv d w` support. -/
lemma supp_of_coord_supp {d : ℕ} (hd : 1 ≤ d) {T : ℝ} (hT : 0 < T)
    {w : Ed d → Ed d} (hw_supp : ∀ u : Ed d, (∃ i : Fin d, T ≤ |u.ofLp i|) → w u = 0) :
    (∀ u : Ed d, (d : ℝ) * T ≤ ‖u‖ → w u = 0) ∧
    (∀ u : Ed d, (∃ i : Fin d, T < |u.ofLp i|) → EqualAreaDiv.eucDiv d w u = 0) ∧
    HasCompactSupport w := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hrad : ∀ u : Ed d, (d : ℝ) * T ≤ ‖u‖ → w u = 0 := fun u hu => by
    apply hw_supp u
    by_contra h
    push Not at h
    have hsq : ‖u‖ ^ 2 < ((d : ℝ) * T) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ i : Fin d, ‖u.ofLp i‖ ^ 2 < ∑ _i : Fin d, T ^ 2 :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i _ => by
          rw [Real.norm_eq_abs]; exact pow_lt_pow_left₀ (h i) (abs_nonneg _) two_ne_zero
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have hle : (d : ℝ) * T ^ 2 ≤ ((d : ℝ) * T) ^ 2 := by nlinarith [sq_nonneg T]
      linarith only [hsum, hle]
    nlinarith [norm_nonneg u, mul_nonneg (by linarith only [hd1] : (0 : ℝ) ≤ d) hT.le]
  have hdiv0 : ∀ u : Ed d, (∃ i : Fin d, T < |u.ofLp i|) → EqualAreaDiv.eucDiv d w u = 0 := fun u ⟨i, hi⟩ => by
    have hev : w =ᶠ[𝓝 u] 0 := by
      have hopen : IsOpen {v : Ed d | T < |v.ofLp i|} :=
        isOpen_lt continuous_const ((EuclideanSpace.proj i).continuous.abs)
      exact Filter.eventually_of_mem (hopen.mem_nhds hi) fun v hv => hw_supp v ⟨i, hv.le⟩
    unfold EqualAreaDiv.eucDiv
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hev.fderiv_eq]
    change ((fderiv ℝ (fun _ : Ed d => (0 : Ed d)) u) (EuclideanSpace.single j 1)).ofLp j = 0
    rw [fderiv_const_apply]
    simp
  have hcs : HasCompactSupport w := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Ed d) ((d : ℝ) * T)) ?_
    intro u hu
    rw [Function.mem_support] at hu
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    exact hu (hrad u hgt.le)
  exact ⟨hrad, hdiv0, hcs⟩

/-- Integral over a finite pairwise-disjoint measurable `biUnion` splits as the sum of set integrals. -/
lemma integral_biUnion_finset_aux {α ι : Type*} [MeasurableSpace α] [DecidableEq ι] {μ : Measure α}
    (s : Finset ι) {f : ι → Set α} {g : α → ℝ}
    (hm : ∀ i ∈ s, MeasurableSet (f i))
    (hdj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j))
    (hi : ∀ i ∈ s, IntegrableOn g (f i) μ) :
    ∫ x in ⋃ i ∈ s, f i, g x ∂μ = ∑ i ∈ s, ∫ x in f i, g x ∂μ := by
  have hmain : IntegrableOn g (⋃ i ∈ s, f i) μ ∧
      ∫ x in ⋃ i ∈ s, f i, g x ∂μ = ∑ i ∈ s, ∫ x in f i, g x ∂μ := by
    induction s using Finset.induction_on with
    | empty => simp [integrableOn_empty]
    | @insert a t ha ih =>
      have hdj_a : Disjoint (f a) (⋃ i ∈ t, f i) :=
        Set.disjoint_iUnion₂_right.mpr fun i hi_t =>
          hdj a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi_t) (fun heq => ha (heq ▸ hi_t))
      have hm_t : MeasurableSet (⋃ i ∈ t, f i) :=
        MeasurableSet.biUnion t.countable_toSet fun i hi_t => hm i (Finset.mem_insert_of_mem hi_t)
      have hih := ih
        (fun i hi_t => hm i (Finset.mem_insert_of_mem hi_t))
        (fun i hi_t j hj_t hij => hdj i (Finset.mem_insert_of_mem hi_t) j (Finset.mem_insert_of_mem hj_t) hij)
        (fun i hi_t => hi i (Finset.mem_insert_of_mem hi_t))
      have hunion : (⋃ i ∈ insert a t, f i) = f a ∪ ⋃ i ∈ t, f i := by ext x; simp
      refine ⟨by rw [hunion]; exact (hi a (Finset.mem_insert_self a t)).union hih.1, ?_⟩
      rw [hunion, setIntegral_union hdj_a hm_t (hi a (Finset.mem_insert_self a t)) hih.1,
        Finset.sum_insert ha, hih.2]
  exact hmain.2

/-- Small-scale `1 ≤ T < T_0` bound for `DivAvgHyp` directly via `NewtonianBase.local_L1_F_bound`. -/
theorem div_avg_small_T (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_sm > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) {T B : ℝ}, 1 ≤ T → (d : ℝ) * T ≤ R_scale d N / 16 → 0 ≤ B →
        ∀ {w : Ed d → Ed d}, ContDiff ℝ (⊤ : ℕ∞) w →
          (∀ u : Ed d, (∃ i : Fin d, T ≤ |u.ofLp i|) → w u = 0) →
          (∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ B) →
          |∫ u : Ed d, (R_scale d N ^ (-((d : ℝ) - 1)) *
            (U_full d N x (eaUnitSphere d hd U ((R_scale d N)⁻¹ • u)).1 - (N : ℝ))) *
            EqualAreaDiv.eucDiv d w u ∂volume| ≤ C_sm * B * T ^ d := by
  obtain ⟨C_L1, hCL1_pos, hCL1⟩ := local_L1_F_bound hd
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hρ_pos : 0 < ρ_sph d := ρ_sph_pos d
  let C_sm : ℝ := ((d : ℝ) / ρ_sph d) * C_L1 * ((2 * (d : ℝ)) ^ d + 2 * (d : ℝ))
  refine ⟨C_sm, by positivity, fun {N} hN {x} hx U {T B} hT1 hdTR hB {w} _hw hw_supp hw1 => ?_⟩
  let R : ℝ := R_scale d N
  have hR_pos : 0 < R := R_scale_pos (by omega)
  have hT_pos : 0 < T := by linarith only [hT1]
  have hsupp := supp_of_coord_supp (by omega : 1 ≤ d) hT_pos hw_supp
  let S : Set (Ed d) := Metric.closedBall 0 ((d : ℝ) * T)
  have hSm : MeasurableSet S := measurableSet_closedBall
  have hS_sub : S ⊆ Metric.ball 0 (R / 2) := fun u hu => by
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    rw [Metric.mem_ball, dist_zero_right]; linarith only [hu, hdTR, hR_pos]
  let F_fl : Ed d → ℝ := fun u =>
    R ^ (-((d : ℝ) - 1)) * (U_full d N x (eaUnitSphere d hd U (R⁻¹ • u)).1 - (N : ℝ))
  have hdiv_bd : ∀ u : Ed d, |EqualAreaDiv.eucDiv d w u| ≤ (d : ℝ) * B := fun u => by
    unfold EqualAreaDiv.eucDiv
    calc |∑ i : Fin d, (fderiv ℝ w u (EuclideanSpace.single i 1)).ofLp i|
        ≤ ∑ i : Fin d, |(fderiv ℝ w u (EuclideanSpace.single i 1)).ofLp i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, B := Finset.sum_le_sum fun i _ => by
          have h1 : |(fderiv ℝ w u (EuclideanSpace.single i 1)).ofLp i| ≤ ‖fderiv ℝ w u (EuclideanSpace.single i 1)‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (fderiv ℝ w u (EuclideanSpace.single i 1)) i
          have h2 : ‖fderiv ℝ w u (EuclideanSpace.single i 1)‖ ≤ ‖fderiv ℝ w u‖ * ‖(EuclideanSpace.single i (1 : ℝ) : Ed d)‖ :=
            (fderiv ℝ w u).le_opNorm _
          have h3 : ‖(EuclideanSpace.single i (1 : ℝ) : Ed d)‖ = 1 := by
            simp [EuclideanSpace.single, PiLp.norm_single]
          rw [h3, mul_one] at h2
          exact h1.trans (h2.trans (hw1 u))
      _ = (d : ℝ) * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdiv_out : ∀ u : Ed d, u ∉ S → EqualAreaDiv.eucDiv d w u = 0 := fun u hu => by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hu
    apply hsupp.2.1 u
    by_contra h; push Not at h
    have hsq : ‖u‖ ^ 2 ≤ ((d : ℝ) * T) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin d, ‖u.ofLp i‖ ^ 2 ≤ ∑ _i : Fin d, T ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
        _ = (d : ℝ) * T ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ((d : ℝ) * T) ^ 2 := by
            have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
            nlinarith [sq_nonneg T]
    have hgt : ((d : ℝ) * T) ^ 2 < ‖u‖ ^ 2 := pow_lt_pow_left₀ hu (by positivity) two_ne_zero
    linarith only [hsq, hgt]
  have hint_eq : ∫ u : Ed d, F_fl u * EqualAreaDiv.eucDiv d w u ∂volume = ∫ u in S, F_fl u * EqualAreaDiv.eucDiv d w u ∂volume := by
    rw [← integral_indicator hSm]
    congr 1; ext u
    by_cases hu : u ∈ S
    · simp [Set.indicator_of_mem hu]
    · simp [Set.indicator_of_notMem hu, hdiv_out u hu]
  rw [hint_eq]
  -- Pull back `|F_fl u|` to the sphere cap `‖y - z0‖ ≤ 2 d T / R`
  let z0 : Sphere d := eaUnitSphere d hd U 0
  let r_cap : ℝ := 2 * ((d : ℝ) * T) / R
  have hrcap_pos : 0 < r_cap := by positivity
  let A_sph : Set (Sphere d) :=
    (Subtype.val : Sphere d → E d) ⁻¹' (eaUnit d hd U '' ((fun u : Ed d => R⁻¹ • u) '' S))
  let Cap : Set (Sphere d) := {y : Sphere d | ‖y.1 - z0.1‖ ≤ r_cap}
  have hA_sub_Cap : A_sph ⊆ Cap := by
    rintro y ⟨v, ⟨u, huS, rfl⟩, hy⟩
    rw [Metric.mem_closedBall, dist_zero_right] at huS
    have hv_norm : ‖R⁻¹ • u‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
      calc R⁻¹ * ‖u‖ ≤ R⁻¹ * (R / 16) := mul_le_mul_of_nonneg_left (huS.trans hdTR) (inv_nonneg.mpr hR_pos.le)
        _ = 1 / 16 := by field_simp [hR_pos.ne']
        _ ≤ 1 / 2 := by norm_num
    have hbi := (eaUnit_bilipschitz d hd U (Metric.mem_closedBall_self (by norm_num))
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hv_norm)).2
    have hz0_val : z0.1 = eaUnit d hd U 0 := eaUnitSphere_val_of_le d hd U (by simp)
    change ‖y.1 - z0.1‖ ≤ r_cap
    rw [← hy, hz0_val, norm_sub_rev]
    calc ‖eaUnit d hd U 0 - eaUnit d hd U (R⁻¹ • u)‖
        ≤ 2 * ‖(0 : Ed d) - R⁻¹ • u‖ := hbi
      _ = 2 * (R⁻¹ * ‖u‖) := by rw [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
      _ ≤ 2 * (R⁻¹ * ((d : ℝ) * T)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huS (inv_nonneg.mpr hR_pos.le)) zero_le_two
      _ = r_cap := by dsimp only [r_cap]; ring
  let f_abs : E d → ℝ := fun y => |U_full d N x y - (N : ℝ)|
  have hf_meas : Measurable (fun y : Sphere d => f_abs y.1) := by
    refine (Measurable.sub ?_ measurable_const).abs
    change Measurable (fun y : Sphere d => ∑ j : Fin N, ‖y.1 - (x j).1‖ ^ (-((d : ℝ) - 1)))
    refine Finset.measurable_sum Finset.univ fun j _ => ?_
    exact ((continuous_subtype_val.sub continuous_const).norm.measurable).pow_const (-((d : ℝ) - 1))
  have hF_fl_eq : ∀ u ∈ S, |F_fl u| = R ^ (-((d : ℝ) - 1)) * f_abs (eaUnit d hd U (R⁻¹ • u)) := fun u hu => by
    have hu_le : ‖R⁻¹ • u‖ ≤ 1 / 2 := by
      have hu' : ‖u‖ < R / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hS_sub hu
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
      calc R⁻¹ * ‖u‖ ≤ R⁻¹ * (R / 2) := mul_le_mul_of_nonneg_left hu'.le (inv_nonneg.mpr hR_pos.le)
        _ = 1 / 2 := by field_simp [hR_pos.ne']
    dsimp only [F_fl, f_abs]
    rw [eaUnitSphere_val_of_le d hd U hu_le, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hR_pos _)]
  have hpull := integral_eaMicro_eq_sigma d N hd (by omega) U hSm hS_sub (f := f_abs)
    hf_meas.aestronglyMeasurable.restrict
  have hint_Cap_le := hCL1 hN hx z0 hrcap_pos
  have hCap_int : IntegrableOn (fun y : Sphere d => f_abs y.1) Cap (σ d) := by
    have hF_int : Integrable (fun y : Sphere d => U_full d N x y.1 - (N : ℝ)) (σ d) :=
      (integrable_finsetSum Finset.univ fun j _ =>
        (newton_shell_inner hd (x := (x j).1) (by rw [norm_sphere_val (x j)])).1.congr
          (Eventually.of_forall fun y => by dsimp only; rw [norm_sub_rev])).sub (integrable_const (N : ℝ))
    exact hF_int.abs.integrableOn
  have hA_le_Cap : ∫ y in A_sph, f_abs y.1 ∂(σ d) ≤ ∫ y in Cap, f_abs y.1 ∂(σ d) :=
    setIntegral_mono_set hCap_int (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall hA_sub_Cap)
  have hf_S_int : IntegrableOn (fun u => f_abs (eaUnit d hd U (R⁻¹ • u))) S volume := by
    have hds_neg : -((d : ℝ) - 1) < 0 := by
      have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hN_int : IntegrableOn (fun _ : Ed d => (N : ℝ)) S volume :=
      integrableOn_const (measure_closedBall_lt_top.ne)
    have hsum_int : IntegrableOn (fun u : Ed d => ∑ j : Fin N, ‖eaUnit d hd U (R⁻¹ • u) - (x j).1‖ ^ (-((d : ℝ) - 1))) S volume := by
      refine integrable_finsetSum Finset.univ fun j _ => ?_
      by_cases hj : ∃ u_j : Ed d, ‖u_j‖ ≤ 3 / 8 * R ∧ eaUnit d hd U (R⁻¹ • u_j) = (x j).1
      · rcases hj with ⟨u_j, huj_le, huj_eq⟩
        have hdom : ∀ u ∈ S, ‖‖eaUnit d hd U (R⁻¹ • u) - (x j).1‖ ^ (-((d : ℝ) - 1))‖ ≤
            (2 * R) ^ ((d : ℝ) - 1) * ‖u - u_j‖ ^ (-((d : ℝ) - 1)) := fun u hu => by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          by_cases hu_eq : u = u_j
          · subst hu_eq; rw [huj_eq, sub_self, sub_self, norm_zero, Real.zero_rpow hds_neg.ne]
            exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (norm_nonneg _) _)
          · have hbi : (1 / 2 : ℝ) * ‖R⁻¹ • u - R⁻¹ • u_j‖ ≤ ‖eaUnit d hd U (R⁻¹ • u) - (x j).1‖ := by
              rw [← huj_eq]
              have hu_le : ‖R⁻¹ • u‖ ≤ 1 / 2 := by
                have hu0 : ‖u‖ ≤ (d : ℝ) * T := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hu
                have hu' : ‖u‖ ≤ R / 16 := hu0.trans hdTR
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
                calc R⁻¹ * ‖u‖ ≤ R⁻¹ * (R / 16) := mul_le_mul_of_nonneg_left hu' (inv_nonneg.mpr hR_pos.le)
                  _ = 1 / 16 := by field_simp [hR_pos.ne']
                  _ ≤ 1 / 2 := by norm_num
              have huj' : ‖R⁻¹ • u_j‖ ≤ 1 / 2 := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
                calc R⁻¹ * ‖u_j‖ ≤ R⁻¹ * (3 / 8 * R) := mul_le_mul_of_nonneg_left huj_le (inv_nonneg.mpr hR_pos.le)
                  _ = 3 / 8 := by field_simp [hR_pos.ne']
                  _ ≤ 1 / 2 := by norm_num
              exact (eaUnit_bilipschitz d hd U (by simpa [Metric.mem_closedBall, dist_zero_right] using hu_le)
                (by simpa [Metric.mem_closedBall, dist_zero_right] using huj')).1
            have hdiff : (1 / 2 : ℝ) * ‖R⁻¹ • u - R⁻¹ • u_j‖ = (2 * R)⁻¹ * ‖u - u_j‖ := by
              rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos), mul_inv]; ring
            rw [hdiff] at hbi
            have hpos : 0 < (2 * R)⁻¹ * ‖u - u_j‖ := mul_pos (inv_pos.mpr (by positivity)) (norm_pos_iff.mpr (sub_ne_zero.mpr hu_eq))
            have hrp := Real.rpow_le_rpow_of_nonpos hpos hbi hds_neg.le
            have hinv_eq : ((2 * R)⁻¹ : ℝ) ^ (-((d : ℝ) - 1)) = (2 * R) ^ ((d : ℝ) - 1) := by
              rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
            rw [Real.mul_rpow (inv_nonneg.mpr (by positivity)) (norm_nonneg _), hinv_eq] at hrp
            exact hrp
        have hkern_int : IntegrableOn (fun u : Ed d => (2 * R) ^ ((d : ℝ) - 1) * ‖u - u_j‖ ^ (-((d : ℝ) - 1))) S volume := by
          obtain ⟨_, _, hgi⟩ := integrable_and_integral_rpow_neg_gauss d hd (by norm_num : (0 : ℝ) < 1)
          have hint_g := (hgi (L := 1) one_pos).1
          have hS_bd : ∃ M_g > 0, ∀ u ∈ S, ‖u - u_j‖ ≤ M_g := ⟨(d : ℝ) * T + ‖u_j‖ + 1, by positivity, fun u hu => by
            have hu' : ‖u‖ ≤ (d : ℝ) * T := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hu
            calc ‖u - u_j‖ ≤ ‖u‖ + ‖u_j‖ := norm_sub_le u u_j
              _ ≤ (d : ℝ) * T + ‖u_j‖ + 1 := by linarith⟩
          rcases hS_bd with ⟨M_g, _hMg_pos, hMg⟩
          have hshift_int : Integrable (fun u : Ed d => Real.exp (M_g ^ 2) * (‖u - u_j‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖u - u_j‖ ^ 2) / (1 * 1 ^ 2)))) volume :=
            (hint_g.comp_sub_right u_j).const_mul _
          refine (hshift_int.integrableOn.const_mul ((2 * R) ^ ((d : ℝ) - 1))).mono' ?_ ?_
          · exact (((continuous_id.sub continuous_const).norm.measurable.pow_const (-((d : ℝ) - 1))).const_mul _).aestronglyMeasurable.restrict
          · filter_upwards [ae_restrict_mem hSm] with u hu
            rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (norm_nonneg _) _))]
            have hexp1 : (1 : ℝ) ≤ Real.exp (M_g ^ 2) * Real.exp (-(‖u - u_j‖ ^ 2) / (1 * 1 ^ 2)) := by
              rw [← Real.exp_add]; refine Real.one_le_exp ?_
              have hsq := pow_le_pow_left₀ (norm_nonneg _) (hMg u hu) 2
              simp only [one_pow, mul_one, div_one]; linarith
            have hnn : 0 ≤ (2 * R) ^ ((d : ℝ) - 1) * ‖u - u_j‖ ^ (-((d : ℝ) - 1)) := by positivity
            calc (2 * R) ^ ((d : ℝ) - 1) * ‖u - u_j‖ ^ (-((d : ℝ) - 1))
                ≤ ((2 * R) ^ ((d : ℝ) - 1) * ‖u - u_j‖ ^ (-((d : ℝ) - 1))) *
                    (Real.exp (M_g ^ 2) * Real.exp (-(‖u - u_j‖ ^ 2) / (1 * 1 ^ 2))) :=
                  le_mul_of_one_le_right hnn hexp1
              _ = _ := by ring
        refine hkern_int.mono' ?_ ?_
        · have hcont : ContinuousOn (fun u : Ed d => eaUnit d hd U (R⁻¹ • u)) S :=
            ((eaUnit_contDiffOn d hd U).continuousOn.comp (continuous_const_smul R⁻¹).continuousOn
              fun u hu => by
                have hu' : ‖u‖ < R / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hS_sub hu
                rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
                calc R⁻¹ * ‖u‖ < R⁻¹ * (R / 2) := mul_lt_mul_of_pos_left hu' (inv_pos.mpr hR_pos)
                  _ = 1 / 2 := by field_simp [hR_pos.ne']
                  _ < 3 / 4 := by norm_num)
          exact (((hcont.sub continuousOn_const).norm.aemeasurable hSm).pow_const (-((d : ℝ) - 1))).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem hSm] with u hu; exact hdom u hu
      · have hdist_lo : ∀ u ∈ S, (1 / 16 : ℝ) ≤ ‖eaUnit d hd U (R⁻¹ • u) - (x j).1‖ := fun u hu => by
          by_contra hlt; push Not at hlt
          have hu_le : ‖R⁻¹ • u‖ ≤ 1 / 16 := by
            have hu0 : ‖u‖ ≤ (d : ℝ) * T := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hu
            have hu' : ‖u‖ ≤ R / 16 := hu0.trans hdTR
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
            calc R⁻¹ * ‖u‖ ≤ R⁻¹ * (R / 16) := mul_le_mul_of_nonneg_left hu' (inv_nonneg.mpr hR_pos.le)
              _ = 1 / 16 := by field_simp [hR_pos.ne']
          have hdist_e0 : ‖U.symm (x j).1 - (e0 d).1‖ < 1 / 4 := by
            have h0 : ‖eaChart0 d hd (R⁻¹ • u) - (e0 d).1‖ ≤ 2 * (1 / 16 : ℝ) := by
              have hb := (eaChart0_bilipschitz d hd (R⁻¹ • u)
                (by simpa [Metric.mem_closedBall, dist_zero_right] using hu_le.trans (by norm_num))
                (0 : Ed d) (Metric.mem_closedBall_self (by norm_num))).2
              rw [sub_zero, eaChart0_zero] at hb
              change ‖eaChart0 d hd (R⁻¹ • u) - (e0 d).1‖ ≤ 2 * ‖R⁻¹ • u‖ at hb
              linarith only [hb, hu_le]
            have h2 : ‖U.symm (x j).1 - eaChart0 d hd (R⁻¹ • u)‖ < 1 / 16 := by
              have heq : ‖U.symm (x j).1 - eaChart0 d hd (R⁻¹ • u)‖ = ‖(x j).1 - eaUnit d hd U (R⁻¹ • u)‖ := by
                rw [← U.norm_map (U.symm (x j).1 - eaChart0 d hd (R⁻¹ • u)), map_sub, U.apply_symm_apply]; rfl
              rw [heq, norm_sub_rev]; exact hlt
            calc ‖U.symm (x j).1 - (e0 d).1‖
                ≤ ‖U.symm (x j).1 - eaChart0 d hd (R⁻¹ • u)‖ + ‖eaChart0 d hd (R⁻¹ • u) - (e0 d).1‖ :=
                  norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ < 1 / 16 + 1 / 8 := by linarith
              _ < 1 / 4 := by norm_num
          have hxj_norm : ‖U.symm (x j).1‖ = 1 := by rw [U.symm.norm_map]; exact norm_sphere_val (x j)
          let v_j : Ed d := eaChart0Inv d hd (U.symm (x j).1)
          have hinv := eaChart0_eaChart0Inv d hd hxj_norm (by simpa [e0] using hdist_e0.le)
          have hvj_le : ‖v_j‖ ≤ 3 / 8 := by
            have h0 : ‖U.symm (x j).1 - eaChart0 d hd (R⁻¹ • u)‖ < 1 / 16 := by
              have heq : ‖U.symm (x j).1 - eaChart0 d hd (R⁻¹ • u)‖ = ‖(x j).1 - eaUnit d hd U (R⁻¹ • u)‖ := by
                rw [← U.norm_map, map_sub, U.apply_symm_apply]; rfl
              rw [heq, norm_sub_rev]; exact hlt
            have hbi := (eaChart0_bilipschitz d hd v_j
              (by simpa [Metric.mem_closedBall, dist_zero_right] using hinv.2)
              (R⁻¹ • u) (by simpa [Metric.mem_closedBall, dist_zero_right] using hu_le.trans (by norm_num))).1
            rw [hinv.1] at hbi
            have hdiff : ‖v_j - R⁻¹ • u‖ ≤ 1 / 8 := by linarith
            calc ‖v_j‖ ≤ ‖v_j - R⁻¹ • u‖ + ‖R⁻¹ • u‖ := by simpa [sub_add_cancel] using norm_add_le (v_j - R⁻¹ • u) (R⁻¹ • u)
              _ ≤ 1 / 8 + 1 / 16 := by linarith
              _ ≤ 3 / 8 := by norm_num
          apply hj
          refine ⟨R • v_j, ?_, ?_⟩
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]; nlinarith [hvj_le]
          · unfold eaUnit; rw [inv_smul_smul₀ hR_pos.ne', hinv.1, U.apply_symm_apply]
        refine (integrableOn_const (C := (1 / 16 : ℝ) ^ (-((d : ℝ) - 1))) measure_closedBall_lt_top.ne).mono' ?_ ?_
        · have hcont : ContinuousOn (fun u : Ed d => eaUnit d hd U (R⁻¹ • u)) S :=
            ((eaUnit_contDiffOn d hd U).continuousOn.comp (continuous_const_smul R⁻¹).continuousOn
              fun u hu => by
                have hu' : ‖u‖ < R / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hS_sub hu
                rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
                calc R⁻¹ * ‖u‖ < R⁻¹ * (R / 2) := mul_lt_mul_of_pos_left hu' (inv_pos.mpr hR_pos)
                  _ = 1 / 2 := by field_simp [hR_pos.ne']
                  _ < 3 / 4 := by norm_num)
          exact (((hcont.sub continuousOn_const).norm.aemeasurable hSm).pow_const (-((d : ℝ) - 1))).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem hSm] with u hu
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow_of_nonpos (by norm_num) (hdist_lo u hu) hds_neg.le
    exact (hsum_int.sub hN_int).abs
  -- Bound the integral
  have hbound_int : |∫ u in S, F_fl u * EqualAreaDiv.eucDiv d w u ∂volume| ≤
      ((d : ℝ) * B) * (R ^ (-((d : ℝ) - 1)) * ∫ u in S, f_abs (eaUnit d hd U (R⁻¹ • u)) ∂volume) := by
    calc |∫ u in S, F_fl u * EqualAreaDiv.eucDiv d w u ∂volume|
        ≤ ∫ u in S, |F_fl u * EqualAreaDiv.eucDiv d w u| ∂volume := abs_integral_le_integral_abs
      _ ≤ ∫ u in S, (((d : ℝ) * B) * R ^ (-((d : ℝ) - 1))) * f_abs (eaUnit d hd U (R⁻¹ • u)) ∂volume := by
          refine setIntegral_mono_on ?_ (hf_S_int.const_mul _) hSm fun u hu => ?_
          · exact ((hf_S_int.const_mul (((d : ℝ) * B) * R ^ (-((d : ℝ) - 1)))).mono'
              (by
                have hF_m : AEStronglyMeasurable F_fl (volume.restrict S) := by
                  have hcont_ea : ContinuousOn (fun u : Ed d => eaUnit d hd U (R⁻¹ • u)) S :=
                    ((eaUnit_contDiffOn d hd U).continuousOn.comp (continuous_const_smul R⁻¹).continuousOn
                      fun u hu => by
                        have hu' : ‖u‖ < R / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hS_sub hu
                        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
                        calc R⁻¹ * ‖u‖ < R⁻¹ * (R / 2) := mul_lt_mul_of_pos_left hu' (inv_pos.mpr hR_pos)
                          _ = 1 / 2 := by field_simp [hR_pos.ne']
                          _ < 3 / 4 := by norm_num)
                  have heq : EqOn F_fl (fun u => R ^ (-((d : ℝ) - 1)) * (U_full d N x (eaUnit d hd U (R⁻¹ • u)) - (N : ℝ))) S := fun u hu => by
                    have hu_le : ‖R⁻¹ • u‖ ≤ 1 / 2 := by
                      have hu' : ‖u‖ < R / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hS_sub hu
                      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
                      calc R⁻¹ * ‖u‖ ≤ R⁻¹ * (R / 2) := mul_le_mul_of_nonneg_left hu'.le (inv_nonneg.mpr hR_pos.le)
                        _ = 1 / 2 := by field_simp [hR_pos.ne']
                    dsimp only [F_fl]; rw [eaUnitSphere_val_of_le d hd U hu_le]
                  have hU_m : AEMeasurable (fun u : Ed d => U_full d N x (eaUnit d hd U (R⁻¹ • u))) (volume.restrict S) := by
                    unfold U_full; exact Finset.aemeasurable_fun_sum Finset.univ fun j _ =>
                      ((hcont_ea.sub continuousOn_const).norm.aemeasurable hSm).pow_const (-((d : ℝ) - 1))
                  exact (((hU_m.sub aemeasurable_const).const_mul _).aestronglyMeasurable).congr
                    ((ae_restrict_mem hSm).mono fun u hu => (heq hu).symm)
                have hdiv_m : AEStronglyMeasurable (EqualAreaDiv.eucDiv d w) (volume.restrict S) := by
                  have hcont_div : Continuous (EqualAreaDiv.eucDiv d w) := by
                    unfold EqualAreaDiv.eucDiv
                    exact continuous_finset_sum_aux (fun i =>
                      (EuclideanSpace.proj i).continuous.comp
                        ((_hw.continuous_fderiv (WithTop.coe_ne_zero.mpr (by decide))).clm_apply continuous_const)) Finset.univ
                  exact hcont_div.aestronglyMeasurable.restrict
                exact hF_m.mul hdiv_m)
              (by
                filter_upwards [ae_restrict_mem hSm] with u hu
                rw [Real.norm_eq_abs, abs_mul, hF_fl_eq u hu]
                calc R ^ (-((d : ℝ) - 1)) * f_abs (eaUnit d hd U (R⁻¹ • u)) * |EqualAreaDiv.eucDiv d w u|
                    ≤ R ^ (-((d : ℝ) - 1)) * f_abs (eaUnit d hd U (R⁻¹ • u)) * ((d : ℝ) * B) :=
                      mul_le_mul_of_nonneg_left (hdiv_bd u) (mul_nonneg (Real.rpow_nonneg hR_pos.le _) (abs_nonneg _))
                  _ = ((d : ℝ) * B * R ^ (-((d : ℝ) - 1))) * f_abs (eaUnit d hd U (R⁻¹ • u)) := by ring)).abs
          · rw [abs_mul, hF_fl_eq u hu]
            calc R ^ (-((d : ℝ) - 1)) * f_abs (eaUnit d hd U (R⁻¹ • u)) * |EqualAreaDiv.eucDiv d w u|
                ≤ R ^ (-((d : ℝ) - 1)) * f_abs (eaUnit d hd U (R⁻¹ • u)) * ((d : ℝ) * B) :=
                  mul_le_mul_of_nonneg_left (hdiv_bd u) (mul_nonneg (Real.rpow_nonneg hR_pos.le _) (abs_nonneg _))
              _ = ((d : ℝ) * B * R ^ (-((d : ℝ) - 1))) * f_abs (eaUnit d hd U (R⁻¹ • u)) := by ring
      _ = ((d : ℝ) * B) * (R ^ (-((d : ℝ) - 1)) * ∫ u in S, f_abs (eaUnit d hd U (R⁻¹ • u)) ∂volume) := by
          rw [integral_const_mul]; ring
  have hint_S_le : ∫ u in S, f_abs (eaUnit d hd U (R⁻¹ • u)) ∂volume ≤
      ((N : ℝ) / ρ_sph d) * (C_L1 * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) * r_cap ^ d + r_cap)) := by
    have h1 : ρ_sph d * ∫ u in S, f_abs (eaUnit d hd U (R⁻¹ • u)) ∂volume ≤
        (N : ℝ) * (C_L1 * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) * r_cap ^ d + r_cap)) := by
      rw [hpull]
      exact mul_le_mul_of_nonneg_left (hA_le_Cap.trans hint_Cap_le) (Nat.cast_nonneg N)
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ_pos]; linarith only [h1]
  have hR_cancel : (N : ℝ) * R ^ (-((d : ℝ) - 1)) * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) * r_cap ^ d + r_cap) ≤
      ((2 * (d : ℝ)) ^ d + 2 * (d : ℝ)) * T ^ d := by
    have hRd : R ^ d = (N : ℝ) := R_scale_pow_d (by omega) (by omega)
    have hRs : R ^ (-((d : ℝ) - 1)) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) = 1 := by
      rw [R_scale_rpow_neg_s hd (by omega)]
      exact inv_mul_cancel₀ (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _).ne'
    have hterm1 : (N : ℝ) * R ^ (-((d : ℝ) - 1)) * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) * r_cap ^ d) = (2 * (d : ℝ)) ^ d * T ^ d := by
      have h1 : (N : ℝ) * R ^ (-((d : ℝ) - 1)) * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) * r_cap ^ d) =
          (R ^ (-((d : ℝ) - 1)) * (N : ℝ) ^ (1 - 1 / (d : ℝ))) * ((N : ℝ) * r_cap ^ d) := by ring
      rw [h1, hRs, one_mul]
      dsimp only [r_cap]
      rw [div_pow, ← hRd, mul_pow, mul_pow, mul_pow (2 : ℝ) (d : ℝ) d]
      field_simp [(pow_pos hR_pos d).ne']
    have hterm2 : (N : ℝ) * R ^ (-((d : ℝ) - 1)) * r_cap ≤ (2 * (d : ℝ)) * T ^ d := by
      have hEq : (N : ℝ) * R ^ (-((d : ℝ) - 1)) * r_cap = (2 * (d : ℝ)) * T := by
        have hRpow : R ^ (-((d : ℝ) - 1)) * R ^ d = R := by
          rw [← Real.rpow_natCast R d, ← Real.rpow_add hR_pos,
            show -((d : ℝ) - 1) + (d : ℝ) = 1 by ring, Real.rpow_one]
        dsimp only [r_cap]
        rw [← hRd]
        calc R ^ d * R ^ (-((d : ℝ) - 1)) * (2 * ((d : ℝ) * T) / R)
            = (R ^ (-((d : ℝ) - 1)) * R ^ d) * (2 * ((d : ℝ) * T) / R) := by ring
          _ = R * (2 * ((d : ℝ) * T) / R) := by rw [hRpow]
          _ = 2 * (d : ℝ) * T := by field_simp [hR_pos.ne']
      rw [hEq]
      have hT_le_Td : T ≤ T ^ d := by
        have := pow_le_pow_right₀ hT1 (by omega : 1 ≤ d); simpa using this
      exact mul_le_mul_of_nonneg_left hT_le_Td (by positivity)
    linarith only [hterm1, hterm2]
  calc |∫ u in S, F_fl u * EqualAreaDiv.eucDiv d w u ∂volume|
      ≤ ((d : ℝ) * B) * (R ^ (-((d : ℝ) - 1)) *
          (((N : ℝ) / ρ_sph d) * (C_L1 * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) * r_cap ^ d + r_cap)))) :=
        hbound_int.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_S_le (Real.rpow_nonneg hR_pos.le _)) (by positivity))
    _ = ((d : ℝ) / ρ_sph d) * C_L1 * B *
          ((N : ℝ) * R ^ (-((d : ℝ) - 1)) * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) * r_cap ^ d + r_cap)) := by ring
    _ ≤ ((d : ℝ) / ρ_sph d) * C_L1 * B * (((2 * (d : ℝ)) ^ d + 2 * (d : ℝ)) * T ^ d) :=
        mul_le_mul_of_nonneg_left hR_cancel (by positivity)
    _ = C_sm * B * T ^ d := by dsimp only [C_sm]; ring

/-- Riemann sum cancellation for `EqualAreaDiv.eucDiv d w` over the grid `{D_k}_{k ∈ G}` using
`EqualAreaDiv.EqualAreaDiv.integral_eucDiv_eq_zero`. -/
theorem riemann_sum_eucDiv_bound {d : ℕ} (hd : 2 ≤ d) {T W B : ℝ} (hT : 0 < T) (hW : 0 < W) (hB : 0 ≤ B)
    (K_g : ℕ) (hKW : T ≤ (K_g : ℝ) * W)
    {w : Ed d → Ed d} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hw_supp : ∀ u : Ed d, (∃ i : Fin d, T ≤ |u.ofLp i|) → w u = 0)
    (hw2 : ∀ u : Ed d, ‖iteratedFDeriv ℝ 2 w u‖ ≤ B / T) :
    |∑ k ∈ gridFinset d K_g, W ^ d * EqualAreaDiv.eucDiv d w (boxCenter d (latCorner d W k) W)| ≤
      (d : ℝ) ^ 2 * (2 * (K_g : ℝ) * W) ^ d * B * (W / T) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsupp := supp_of_coord_supp (by omega : 1 ≤ d) hT hw_supp
  -- `∫ EqualAreaDiv.eucDiv d w = 0` over `Ed d`, hence over `gridUnion d W K_g`
  have hint_zero : ∫ u : Ed d, EqualAreaDiv.eucDiv d w u ∂volume = 0 :=
    EqualAreaDiv.integral_eucDiv_eq_zero d (by omega) (hw.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))) hsupp.2.2
  have hdiv_out : ∀ u : Ed d, u ∉ gridUnion d W K_g → EqualAreaDiv.eucDiv d w u = 0 := fun u hu => by
    rw [mem_gridUnion_iff] at hu; push Not at hu
    rcases hu with ⟨i, hi⟩
    by_cases h1 : u.ofLp i < -((K_g : ℝ) * W)
    · exact hsupp.2.1 u ⟨i, by rw [abs_of_neg (by linarith only [h1, hKW, hT])]; linarith only [h1, hKW]⟩
    · have h2 : (K_g : ℝ) * W ≤ u.ofLp i := hi (not_lt.mp h1)
      -- Wait: if `u.ofLp i = (K_g : ℝ) * W` and `T = K_g * W`, `EqualAreaDiv.eucDiv` might be at boundary `T`!
      -- Use continuity of `EqualAreaDiv.eucDiv d w` + `EqualAreaDiv.eucDiv d w = 0` on `{v | T < |v_i|}` => `EqualAreaDiv.eucDiv d w = 0` at `|u_i| = T` too!
      have hT_le : T ≤ |u.ofLp i| := by rw [abs_of_nonneg (by linarith only [h2, hKW, hT])]; linarith only [h2, hKW]
      have hcont_div : Continuous (EqualAreaDiv.eucDiv d w) := by
        unfold EqualAreaDiv.eucDiv
        exact continuous_finset_sum_aux (fun j =>
          (EuclideanSpace.proj j).continuous.comp
            ((hw.continuous_fderiv (WithTop.coe_ne_zero.mpr (by decide))).clm_apply continuous_const)) Finset.univ
      have hseq : Tendsto (fun n : ℕ => u + (((n : ℝ) + 1)⁻¹ : ℝ) • (EuclideanSpace.single i (1 : ℝ) : Ed d))
          atTop (𝓝 u) := by
        have h0 : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hadd := (tendsto_const_nhds (x := u)).add
          (h0.smul (tendsto_const_nhds (x := (EuclideanSpace.single i (1 : ℝ) : Ed d))))
        simpa [zero_smul, add_zero] using hadd
      have hvals : ∀ n : ℕ, EqualAreaDiv.eucDiv d w (u + (((n : ℝ) + 1)⁻¹ : ℝ) • (EuclideanSpace.single i (1 : ℝ) : Ed d)) = 0 := fun n => by
        apply hsupp.2.1; refine ⟨i, ?_⟩
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
        have hc : (u + (((n : ℝ) + 1)⁻¹ : ℝ) • (EuclideanSpace.single i (1 : ℝ) : Ed d)).ofLp i = u.ofLp i + ((n : ℝ) + 1)⁻¹ := by
          simp [EuclideanSpace.single]
        rw [hc, abs_of_pos (by linarith only [h2, hKW, hT, hpos])]; linarith only [h2, hKW, hpos]
      have hcomp : Tendsto (fun n : ℕ => (0 : ℝ)) atTop (𝓝 (EqualAreaDiv.eucDiv d w u)) := by
        simpa [Function.comp_def, hvals] using (hcont_div.tendsto u).comp hseq
      exact tendsto_nhds_unique hcomp tendsto_const_nhds
  have hQ_m : MeasurableSet (gridUnion d W K_g) := measurableSet_boxSet d _ _
  have hint_Q : ∫ u in gridUnion d W K_g, EqualAreaDiv.eucDiv d w u ∂volume = 0 := by
    rw [← integral_indicator hQ_m]
    have hfun : (gridUnion d W K_g).indicator (EqualAreaDiv.eucDiv d w) = EqualAreaDiv.eucDiv d w := by
      ext u; by_cases hu : u ∈ gridUnion d W K_g
      · simp [Set.indicator_of_mem hu]
      · simp [Set.indicator_of_notMem hu, hdiv_out u hu]
    rw [hfun, hint_zero]
  -- Continuity & integrability of `EqualAreaDiv.eucDiv d w`
  have hcont_div : Continuous (EqualAreaDiv.eucDiv d w) := by
    unfold EqualAreaDiv.eucDiv
    exact continuous_finset_sum_aux (fun j =>
      (EuclideanSpace.proj j).continuous.comp
        ((hw.continuous_fderiv (WithTop.coe_ne_zero.mpr (by decide))).clm_apply continuous_const)) Finset.univ
  have hint_box : ∀ k ∈ gridFinset d K_g, IntegrableOn (EqualAreaDiv.eucDiv d w) (gridBox d W k) volume := fun k _ => by
    refine (hcont_div.continuousOn.integrableOn_compact
      (isCompact_closedBall (boxCenter d (latCorner d W k) W) ((d : ℝ) * W))).mono_set ?_
    exact boxSet_subset_closedBall d (latCorner d W k) hW.le
  have hsum_int : (∑ k ∈ gridFinset d K_g, ∫ u in gridBox d W k, EqualAreaDiv.eucDiv d w u ∂volume) = 0 := by
    rw [← integral_biUnion_finset_aux (f := gridBox d W) (gridFinset d K_g) (fun k _ => measurableSet_boxSet d _ _)
      (fun k _ l _ hkl => gridBox_pairwiseDisjoint d hW hkl) hint_box, ← gridUnion_eq_biUnion d hW K_g, hint_Q]
  -- Lipschitz bound on `EqualAreaDiv.eucDiv d w`: `|EqualAreaDiv.eucDiv d w zc - EqualAreaDiv.eucDiv d w u| ≤ d * (B / T) * ‖zc - u‖`
  have hdiv_lip : ∀ u v : Ed d, |EqualAreaDiv.eucDiv d w u - EqualAreaDiv.eucDiv d w v| ≤ (d : ℝ) * (B / T) * ‖u - v‖ := fun u v => by
    have hfd_bd : ∀ z : Ed d, ‖fderiv ℝ (fderiv ℝ w) z‖ ≤ B / T := fun z => by
      have heq : ‖iteratedFDeriv ℝ 2 w z‖ = ‖fderiv ℝ (fderiv ℝ w) z‖ := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
      rw [← heq]; exact hw2 z
    have hfd_diff : ∀ z : Ed d, DifferentiableAt ℝ (fderiv ℝ w) z := fun z =>
      ((hw.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).fderiv_right (by norm_num)).differentiable one_ne_zero z
    have hmvt : ‖fderiv ℝ w u - fderiv ℝ w v‖ ≤ (B / T) * ‖u - v‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hfd_diff z) (fun z _ => hfd_bd z)
        convex_univ (mem_univ v) (mem_univ u)
    unfold EqualAreaDiv.eucDiv
    rw [← Finset.sum_sub_distrib]
    calc |∑ i : Fin d, ((fderiv ℝ w u (EuclideanSpace.single i 1)).ofLp i - (fderiv ℝ w v (EuclideanSpace.single i 1)).ofLp i)|
        ≤ ∑ i : Fin d, |((fderiv ℝ w u - fderiv ℝ w v) (EuclideanSpace.single i 1)).ofLp i| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_); rfl
      _ ≤ ∑ _i : Fin d, (B / T) * ‖u - v‖ := Finset.sum_le_sum fun i _ => by
          have h1 : |((fderiv ℝ w u - fderiv ℝ w v) (EuclideanSpace.single i 1)).ofLp i| ≤
              ‖(fderiv ℝ w u - fderiv ℝ w v) (EuclideanSpace.single i 1)‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((fderiv ℝ w u - fderiv ℝ w v) (EuclideanSpace.single i 1)) i
          have h2 : ‖(fderiv ℝ w u - fderiv ℝ w v) (EuclideanSpace.single i 1)‖ ≤
              ‖fderiv ℝ w u - fderiv ℝ w v‖ * ‖(EuclideanSpace.single i (1 : ℝ) : Ed d)‖ :=
            (fderiv ℝ w u - fderiv ℝ w v).le_opNorm _
          have h3 : ‖(EuclideanSpace.single i (1 : ℝ) : Ed d)‖ = 1 := by
            simp [EuclideanSpace.single, PiLp.norm_single]
          rw [h3, mul_one] at h2
          exact h1.trans (h2.trans hmvt)
      _ = (d : ℝ) * (B / T) * ‖u - v‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Subtract `hsum_int` and bound each box
  have hdiff_eq : (∑ k ∈ gridFinset d K_g, W ^ d * EqualAreaDiv.eucDiv d w (boxCenter d (latCorner d W k) W)) =
      ∑ k ∈ gridFinset d K_g, ∫ u in gridBox d W k, (EqualAreaDiv.eucDiv d w (boxCenter d (latCorner d W k) W) - EqualAreaDiv.eucDiv d w u) ∂volume := by
    rw [← sub_zero (∑ k ∈ gridFinset d K_g, W ^ d * EqualAreaDiv.eucDiv d w (boxCenter d (latCorner d W k) W)),
      ← hsum_int, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hfin : volume (gridBox d W k) ≠ ⊤ := by
      unfold gridBox; rw [volume_boxSet_ennreal d _ hW.le]; exact ENNReal.ofReal_ne_top
    rw [integral_sub (integrableOn_const hfin) (hint_box k hk), setIntegral_const, smul_eq_mul,
      Measure.real, gridBox, volume_boxSet d _ hW.le]
  rw [hdiff_eq]
  calc |∑ k ∈ gridFinset d K_g, ∫ u in gridBox d W k, (EqualAreaDiv.eucDiv d w (boxCenter d (latCorner d W k) W) - EqualAreaDiv.eucDiv d w u) ∂volume|
      ≤ ∑ k ∈ gridFinset d K_g, |∫ u in gridBox d W k, (EqualAreaDiv.eucDiv d w (boxCenter d (latCorner d W k) W) - EqualAreaDiv.eucDiv d w u) ∂volume| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ gridFinset d K_g, (d : ℝ) ^ 2 * B * (W / T) * W ^ d := Finset.sum_le_sum fun k hk => by
        have hfin : volume (gridBox d W k) ≠ ⊤ := by
          unfold gridBox; rw [volume_boxSet_ennreal d _ hW.le]; exact ENNReal.ofReal_ne_top
        calc |∫ u in gridBox d W k, (EqualAreaDiv.eucDiv d w (boxCenter d (latCorner d W k) W) - EqualAreaDiv.eucDiv d w u) ∂volume|
            ≤ ∫ u in gridBox d W k, |EqualAreaDiv.eucDiv d w (boxCenter d (latCorner d W k) W) - EqualAreaDiv.eucDiv d w u| ∂volume :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _u in gridBox d W k, ((d : ℝ) ^ 2 * B * (W / T)) ∂volume := by
              refine setIntegral_mono_on ((integrableOn_const hfin).sub (hint_box k hk)).abs
                (integrableOn_const hfin) (measurableSet_boxSet d _ _) fun u hu => ?_
              have hdist : ‖boxCenter d (latCorner d W k) W - u‖ ≤ (d : ℝ) * W := by
                rw [norm_sub_rev]
                simpa [Metric.mem_closedBall, dist_eq_norm] using boxSet_subset_closedBall d (latCorner d W k) hW.le hu
              calc |EqualAreaDiv.eucDiv d w (boxCenter d (latCorner d W k) W) - EqualAreaDiv.eucDiv d w u|
                  ≤ (d : ℝ) * (B / T) * ‖boxCenter d (latCorner d W k) W - u‖ := hdiv_lip _ _
                _ ≤ (d : ℝ) * (B / T) * ((d : ℝ) * W) := mul_le_mul_of_nonneg_left hdist (by positivity)
                _ = (d : ℝ) ^ 2 * B * (W / T) := by ring
          _ = (d : ℝ) ^ 2 * B * (W / T) * W ^ d := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, gridBox, volume_boxSet d _ hW.le]; ring
    _ = (d : ℝ) ^ 2 * (2 * (K_g : ℝ) * W) ^ d * B * (W / T) := by
        rw [Finset.sum_const, gridFinset_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
        calc ((2 * (K_g : ℝ)) ^ d) * ((d : ℝ) ^ 2 * B * (W / T) * W ^ d)
            = (d : ℝ) ^ 2 * ((2 * (K_g : ℝ)) ^ d * W ^ d) * B * (W / T) := by ring
          _ = (d : ℝ) ^ 2 * (2 * (K_g : ℝ) * W) ^ d * B * (W / T) := by rw [← mul_pow]


end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgBase
