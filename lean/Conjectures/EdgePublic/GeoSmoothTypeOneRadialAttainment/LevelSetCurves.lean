import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.DefsAndWitness

/-!
  Regular level-set curves, Green's theorem on sublevel sets, and Tonelli coarea formula
  for a `C^2` function `g : ℝ × ℝ → ℝ` on an open disk `ball2 R` whose value exceeds `c`
  on the boundary circle `sphere2 R`.
-/

noncomputable section
namespace GeoSmoothTypeOne

open MeasureTheory Set Filter Topology Real
open scoped BigOperators Classical ENNReal

/-! ### Basic geometry of level sets -/

def ball2 (R : ℝ) : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < R ^ 2}
def closedBall2 (R : ℝ) : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2}
def sublevel2 (g : ℝ × ℝ → ℝ) (R c : ℝ) : Set (ℝ × ℝ) := {p ∈ ball2 R | g p < c}
def levelSet2 (g : ℝ × ℝ → ℝ) (R c : ℝ) : Set (ℝ × ℝ) := {p ∈ ball2 R | g p = c}

def gradGx (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ g p (1, 0)
def gradGy (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ g p (0, 1)
def gradG (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (gradGx g p, gradGy g p)
def normGradG (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := √(gradGx g p ^ 2 + gradGy g p ^ 2)
def tangG (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-gradGy g p / normGradG g p, gradGx g p / normGradG g p)

lemma isOpen_ball2 (R : ℝ) : IsOpen (ball2 R) :=
  isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

lemma isClosed_closedBall2 (R : ℝ) : IsClosed (closedBall2 R) :=
  isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

lemma isCompact_closedBall2 (R : ℝ) : IsCompact (closedBall2 R) := by
  refine (isCompact_closedBall (0 : ℝ × ℝ) |R|).of_isClosed_subset (isClosed_closedBall2 R) ?_
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  have hp' : p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 := hp
  have h1 : p.1 ^ 2 ≤ |R| ^ 2 := by rw [sq_abs]; linarith [sq_nonneg p.2]
  have h2 : p.2 ^ 2 ≤ |R| ^ 2 := by rw [sq_abs]; linarith [sq_nonneg p.1]
  exact max_le (by rw [Real.norm_eq_abs]; exact le_of_sq_le_sq (by simpa [sq_abs] using h1) (abs_nonneg R))
    (by rw [Real.norm_eq_abs]; exact le_of_sq_le_sq (by simpa [sq_abs] using h2) (abs_nonneg R))

lemma isCompact_levelSet2 {g : ℝ × ℝ → ℝ} (hg : Continuous g) {R c : ℝ}
    (hbd : ∀ p ∈ closedBall2 R, p.1 ^ 2 + p.2 ^ 2 = R ^ 2 → c < g p) :
    IsCompact (levelSet2 g R c) := by
  have heq : levelSet2 g R c = {p ∈ closedBall2 R | g p = c} := by
    ext p; constructor
    · rintro ⟨hp, hgp⟩; exact ⟨show p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 from le_of_lt hp, hgp⟩
    · rintro ⟨hp, hgp⟩
      have hp' : p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 := hp
      refine ⟨lt_of_le_of_ne hp' fun h => ?_, hgp⟩
      linarith [hbd p hp h]
  rw [heq]
  exact (isCompact_closedBall2 R).of_isClosed_subset
    ((isClosed_closedBall2 R).inter (isClosed_eq hg continuous_const)) fun _ h => h.1

lemma fderiv_apply_eq_gradG {g : ℝ × ℝ → ℝ} (p v : ℝ × ℝ) :
    fderiv ℝ g p v = gradGx g p * v.1 + gradGy g p * v.2 := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul, gradGx, gradGy]; ring

lemma normGradG_pos_of_fderiv_ne_zero {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h : fderiv ℝ g p ≠ 0) : 0 < normGradG g p := by
  unfold normGradG
  refine Real.sqrt_pos.mpr ?_
  by_contra hle; push Not at hle
  have hx : gradGx g p = 0 := by nlinarith [sq_nonneg (gradGx g p), sq_nonneg (gradGy g p)]
  have hy : gradGy g p = 0 := by nlinarith [sq_nonneg (gradGx g p), sq_nonneg (gradGy g p)]
  apply h; apply ContinuousLinearMap.ext; intro v; simp [fderiv_apply_eq_gradG, hx, hy]

lemma normGradG_sq (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    normGradG g p ^ 2 = gradGx g p ^ 2 + gradGy g p ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma tangG_euclid_norm {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : 0 < normGradG g p) :
    (tangG g p).1 ^ 2 + (tangG g p).2 ^ 2 = 1 := by
  unfold tangG
  have hne : normGradG g p ≠ 0 := h.ne'
  field_simp [hne]; linarith [normGradG_sq g p]

lemma tangG_dot_gradG (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    gradGx g p * (tangG g p).1 + gradGy g p * (tangG g p).2 = 0 := by
  unfold tangG; ring

lemma contDiff_gradGx {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) : ContDiff ℝ 1 (gradGx g) :=
  (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp (hg.fderiv_right (by norm_num))

lemma contDiff_gradGy {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) : ContDiff ℝ 1 (gradGy g) :=
  (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp (hg.fderiv_right (by norm_num))

lemma contDiffAt_tangG {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) {p : ℝ × ℝ}
    (hp : 0 < normGradG g p) : ContDiffAt ℝ 1 (tangG g) p := by
  have hx : ContDiffAt ℝ 1 (gradGx g) p := (contDiff_gradGx hg).contDiffAt
  have hy : ContDiffAt ℝ 1 (gradGy g) p := (contDiff_gradGy hg).contDiffAt
  have hsq : ContDiffAt ℝ 1 (fun q => gradGx g q ^ 2 + gradGy g q ^ 2) p := (hx.pow 2).add (hy.pow 2)
  have hpos : gradGx g p ^ 2 + gradGy g p ^ 2 ≠ 0 := by
    have := normGradG_sq g p; nlinarith
  have hn : ContDiffAt ℝ 1 (normGradG g) p := hsq.sqrt hpos
  exact (hy.neg.div hn hp.ne').prodMk (hx.div hn hp.ne')

/-! ### Smooth 1D/2D bump functions and compactly supported partition of unity -/

private def bumpUnit (t : ℝ) : ℝ :=
  if |t| < 1 then Real.exp (-1 / (1 - t ^ 2)) else 0

private lemma contDiff_exp_inv : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => if 0 < u then Real.exp (-1 / u) else 0) :=
  by
    have h : ContDiff ℝ (⊤ : ℕ∞) expNegInvGlue := expNegInvGlue.contDiff
    have heq : (fun u : ℝ => if 0 < u then Real.exp (-1 / u) else 0) = expNegInvGlue := by
      funext u; unfold expNegInvGlue
      split_ifs with h1 h2
      · linarith
      · congr 1; ring
      · rfl
      · linarith
    rwa [heq]

private lemma bumpUnit_contDiff : ContDiff ℝ (⊤ : ℕ∞) bumpUnit := by
  have heq : bumpUnit = fun t => (if 0 < 1 - t ^ 2 then Real.exp (-1 / (1 - t ^ 2)) else 0) := by
    funext t; unfold bumpUnit
    have hiff : |t| < 1 ↔ 0 < 1 - t ^ 2 := by
      constructor
      · intro h; nlinarith [sq_abs t, abs_nonneg t]
      · intro h; nlinarith [sq_abs t, abs_nonneg t]
    by_cases h : |t| < 1
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  rw [heq]
  exact contDiff_exp_inv.comp (contDiff_const.sub (contDiff_id.pow 2))

private lemma bumpUnit_nonneg (t : ℝ) : 0 ≤ bumpUnit t := by
  unfold bumpUnit; split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

private lemma bumpUnit_pos_iff (t : ℝ) : 0 < bumpUnit t ↔ |t| < 1 := by
  unfold bumpUnit; split_ifs with h
  · exact ⟨fun _ => h, fun _ => Real.exp_pos _⟩
  · exact ⟨fun h0 => (lt_irrefl _ h0).elim, fun ht => (h ht).elim⟩

private def boxBump (c : ℝ × ℝ) (r : ℝ) (p : ℝ × ℝ) : ℝ :=
  bumpUnit ((p.1 - c.1) / r) * bumpUnit ((p.2 - c.2) / r)

private lemma boxBump_contDiff (c : ℝ × ℝ) (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (boxBump c r) :=
  (bumpUnit_contDiff.comp ((contDiff_fst.sub contDiff_const).div_const r)).mul
    (bumpUnit_contDiff.comp ((contDiff_snd.sub contDiff_const).div_const r))

private lemma boxBump_nonneg (c : ℝ × ℝ) (r : ℝ) (p : ℝ × ℝ) : 0 ≤ boxBump c r p :=
  mul_nonneg (bumpUnit_nonneg _) (bumpUnit_nonneg _)

private lemma boxBump_pos_iff (c : ℝ × ℝ) {r : ℝ} (hr : 0 < r) (p : ℝ × ℝ) :
    0 < boxBump c r p ↔ p ∈ Ioo (c.1 - r) (c.1 + r) ×ˢ Ioo (c.2 - r) (c.2 + r) := by
  unfold boxBump
  constructor
  · intro hp
    have h1 : 0 < bumpUnit ((p.1 - c.1) / r) := by
      by_contra h; push Not at h
      linarith [mul_nonpos_of_nonpos_of_nonneg h (bumpUnit_nonneg ((p.2 - c.2) / r))]
    have h2 : 0 < bumpUnit ((p.2 - c.2) / r) := by
      by_contra h; push Not at h
      linarith [mul_nonpos_of_nonneg_of_nonpos (bumpUnit_nonneg ((p.1 - c.1) / r)) h]
    rw [bumpUnit_pos_iff, abs_div, abs_of_pos hr, div_lt_one hr] at h1 h2
    exact ⟨⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩,
           ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h2).2]⟩⟩
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    refine mul_pos ?_ ?_
    · rw [bumpUnit_pos_iff, abs_div, abs_of_pos hr, div_lt_one hr]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · rw [bumpUnit_pos_iff, abs_div, abs_of_pos hr, div_lt_one hr]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma boxBump_zero_of_not_mem (c : ℝ × ℝ) {r : ℝ} (hr : 0 < r) {p : ℝ × ℝ}
    (hp : p ∉ Ioo (c.1 - r) (c.1 + r) ×ˢ Ioo (c.2 - r) (c.2 + r)) : boxBump c r p = 0 :=
  le_antisymm (le_of_not_gt fun h => hp ((boxBump_pos_iff c hr p).mp h)) (boxBump_nonneg c r p)

/-- Explicit smooth partition of unity on a compact set `K ⊆ ℝ × ℝ` subordinate to a family of open sets. -/
lemma exists_box_pou {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {U : ℝ × ℝ → Set (ℝ × ℝ)} (hU_open : ∀ p ∈ K, IsOpen (U p)) (hU_mem : ∀ p ∈ K, p ∈ U p) :
    ∃ (M : ℕ) (ctr : Fin M → ℝ × ℝ) (rad : Fin M → ℝ) (ρ : Fin M → ℝ × ℝ → ℝ),
      (∀ j, 0 < rad j) ∧
      (∀ j, Icc ((ctr j).1 - rad j) ((ctr j).1 + rad j) ×ˢ
            Icc ((ctr j).2 - rad j) ((ctr j).2 + rad j) ⊆ U (ctr j)) ∧
      (∀ j, ctr j ∈ K) ∧
      (∃ W : Set (ℝ × ℝ), IsOpen W ∧ K ⊆ W ∧
        (∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (ρ j) W) ∧
        (∀ j p, p ∈ W → 0 ≤ ρ j p) ∧
        (∀ j p, p ∈ W → p ∉ Ioo ((ctr j).1 - rad j) ((ctr j).1 + rad j) ×ˢ
            Ioo ((ctr j).2 - rad j) ((ctr j).2 + rad j) → ρ j p = 0) ∧
        (∀ p ∈ W, ∑ j : Fin M, ρ j p = 1)) := by
  have hbox : ∀ p : K, ∃ r : ℝ, 0 < r ∧
      Icc (p.1.1 - r) (p.1.1 + r) ×ˢ Icc (p.1.2 - r) (p.1.2 + r) ⊆ U p.1 := fun p => by
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (hU_open p.1 p.2) p.1 (hU_mem p.1 p.2)
    refine ⟨δ / 2, by linarith, fun q hq => hsub ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by rw [Real.dist_eq]; exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩) (half_lt_self hδ),
           by rw [Real.dist_eq]; exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩) (half_lt_self hδ)⟩
  choose r hr_pos hr_sub using hbox
  let B : K → Set (ℝ × ℝ) := fun p =>
    Ioo (p.1.1 - r p) (p.1.1 + r p) ×ˢ Ioo (p.1.2 - r p) (p.1.2 + r p)
  have hB_open : ∀ p : K, IsOpen (B p) := fun _ => isOpen_Ioo.prod isOpen_Ioo
  have hB_mem : ∀ p : K, p.1 ∈ B p := fun p => ⟨⟨by linarith [hr_pos p], by linarith [hr_pos p]⟩,
    ⟨by linarith [hr_pos p], by linarith [hr_pos p]⟩⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover B hB_open (fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hB_mem ⟨p, hp⟩⟩)
  let e := t.equivFin
  let M := t.card
  let ctr : Fin M → ℝ × ℝ := fun j => (e.symm j).1.1
  let rad : Fin M → ℝ := fun j => r (e.symm j).1
  let W : Set (ℝ × ℝ) := ⋃ j : Fin M, Ioo ((ctr j).1 - rad j) ((ctr j).1 + rad j) ×ˢ
      Ioo ((ctr j).2 - rad j) ((ctr j).2 + rad j)
  let S : ℝ × ℝ → ℝ := fun p => ∑ j : Fin M, boxBump (ctr j) (rad j) p
  let ρ : Fin M → ℝ × ℝ → ℝ := fun j p => boxBump (ctr j) (rad j) p / S p
  have hS_pos : ∀ p ∈ W, 0 < S p := fun p hp => by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
    exact lt_of_lt_of_le ((boxBump_pos_iff (ctr j) (hr_pos (e.symm j).1) p).mpr hj)
      (Finset.single_le_sum (fun i _ => boxBump_nonneg (ctr i) (rad i) p) (Finset.mem_univ j))
  refine ⟨M, ctr, rad, ρ, fun j => hr_pos _, fun j => hr_sub _, fun j => (e.symm j).1.2,
    W, isOpen_iUnion fun _ => isOpen_Ioo.prod isOpen_Ioo, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hqt, hpq⟩ := Set.mem_iUnion₂.mp (ht hp)
    refine Set.mem_iUnion.mpr ⟨e ⟨q, hqt⟩, ?_⟩
    simpa [ctr, rad, B] using hpq
  · intro j
    have hS_cd : ContDiff ℝ (⊤ : ℕ∞) S := ContDiff.sum fun i _ => boxBump_contDiff (ctr i) (rad i)
    intro p hp
    exact ((boxBump_contDiff (ctr j) (rad j)).contDiffAt.div hS_cd.contDiffAt (hS_pos p hp).ne').contDiffWithinAt
  · intro j p hp; exact div_nonneg (boxBump_nonneg _ _ _) (hS_pos p hp).le
  · intro j p _ hp; dsimp [ρ]; rw [boxBump_zero_of_not_mem _ (hr_pos _) hp, zero_div]
  · intro p hp; dsimp [ρ]; rw [← Finset.sum_div]; exact div_self (hS_pos p hp).ne'

/-! ### Local implicit-function graph charts for `g = c` -/

lemma local_chart_y {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) {p₀ : ℝ × ℝ}
    (hgy : gradGy g p₀ ≠ 0) :
    ∃ (x₁ x₂ y₁ y₂ c₁ c₂ : ℝ) (h2 : ℝ → ℝ → ℝ),
      x₁ < p₀.1 ∧ p₀.1 < x₂ ∧ y₁ < p₀.2 ∧ p₀.2 < y₂ ∧ c₁ < g p₀ ∧ g p₀ < c₂ ∧
      (∀ x ∈ Ioo x₁ x₂, ∀ t ∈ Ioo c₁ c₂,
        h2 x t ∈ Ioo y₁ y₂ ∧ g (x, h2 x t) = t ∧
        gradGy g (x, h2 x t) ≠ 0 ∧ (0 < gradGy g p₀ ↔ 0 < gradGy g (x, h2 x t)) ∧
        ContDiffAt ℝ 2 (fun q : ℝ × ℝ => h2 q.1 q.2) (x, t) ∧
        HasDerivAt (fun u => h2 u t) (-gradGx g (x, h2 x t) / gradGy g (x, h2 x t)) x ∧
        HasDerivAt (fun v => h2 x v) (1 / gradGy g (x, h2 x t)) t) ∧
      (∀ p ∈ Ioo x₁ x₂ ×ˢ Ioo y₁ y₂, g p ∈ Ioo c₁ c₂ → p.2 = h2 p.1 (g p)) := by
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, g p)
  have hΦ_cd : ContDiff ℝ 2 Φ := contDiff_fst.prodMk hg
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ g p₀)
  have hL_inj : Function.Injective L := by
    intro v w hvw
    have h1 : v.1 = w.1 := by simpa [L] using congr_arg Prod.fst hvw
    have h2 : fderiv ℝ g p₀ (v - w) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr (by simpa [L] using congr_arg Prod.snd hvw)
    rw [fderiv_apply_eq_gradG] at h2
    simp only [Prod.fst_sub, Prod.snd_sub, h1, sub_self, mul_zero, zero_add] at h2
    exact Prod.ext h1 (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hgy))
  let eL : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofBijective L.toLinearMap ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩)
  have hΦ_fderiv : fderiv ℝ Φ p₀ = (eL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p₀)).prodMk
      ((hg.differentiable (by norm_num)).differentiableAt.hasFDerivAt)).fderiv
  have hΦ_hd : HasStrictFDerivAt Φ (eL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p₀ :=
    (hΦ_cd.hasStrictFDerivAt (by norm_num)).congr_fderiv hΦ_fderiv
  let φ := hΦ_hd.toOpenPartialHomeomorph Φ
  have hp₀_src : p₀ ∈ φ.source := hΦ_hd.mem_toOpenPartialHomeomorph_source
  have hφ_p₀ : φ p₀ = (p₀.1, g p₀) := rfl
  have hsame_sign_open : IsOpen {p : ℝ × ℝ | gradGy g p ≠ 0 ∧ (0 < gradGy g p₀ ↔ 0 < gradGy g p)} := by
    have hc : Continuous (gradGy g) := (contDiff_gradGy hg).continuous
    by_cases hp : 0 < gradGy g p₀
    · have heq : {p : ℝ × ℝ | gradGy g p ≠ 0 ∧ (0 < gradGy g p₀ ↔ 0 < gradGy g p)} = gradGy g ⁻¹' Ioi 0 := by
        ext p; simp only [mem_ofPred_eq, mem_preimage, mem_Ioi, hp, true_iff]
        exact ⟨fun h => h.2, fun h => ⟨h.ne', h⟩⟩
      rw [heq]; exact isOpen_Ioi.preimage hc
    · have hn : gradGy g p₀ < 0 := lt_of_le_of_ne (le_of_not_gt hp) hgy
      have heq : {p : ℝ × ℝ | gradGy g p ≠ 0 ∧ (0 < gradGy g p₀ ↔ 0 < gradGy g p)} = gradGy g ⁻¹' Iio 0 := by
        ext p; simp only [mem_ofPred_eq, mem_preimage, mem_Iio, hp, false_iff]
        constructor
        · rintro ⟨hne, hng⟩; exact lt_of_le_of_ne (le_of_not_gt hng) hne
        · intro hlt; exact ⟨hlt.ne, not_lt.mpr hlt.le⟩
      rw [heq]; exact isOpen_Iio.preimage hc
  have hsrc_ok : p₀ ∈ φ.source ∩ {p | gradGy g p ≠ 0 ∧ (0 < gradGy g p₀ ↔ 0 < gradGy g p)} :=
    ⟨hp₀_src, hgy, Iff.rfl⟩
  have hU_open : IsOpen (φ.source ∩ {p | gradGy g p ≠ 0 ∧ (0 < gradGy g p₀ ↔ 0 < gradGy g p)}) :=
    φ.open_source.inter hsame_sign_open
  obtain ⟨δy, hδy, hδy_sub⟩ := Metric.isOpen_iff.mp hU_open p₀ hsrc_ok
  let U0 : Set (ℝ × ℝ) := Ioo (p₀.1 - δy / 2) (p₀.1 + δy / 2) ×ˢ Ioo (p₀.2 - δy / 2) (p₀.2 + δy / 2)
  have hU0_sub : U0 ⊆ φ.source ∩ {p | gradGy g p ≠ 0 ∧ (0 < gradGy g p₀ ↔ 0 < gradGy g p)} := fun p hp =>
    hδy_sub (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
             by rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩)
  have hT_open : IsOpen (φ.target ∩ φ.symm ⁻¹' U0) :=
    φ.continuousOn_symm.isOpen_inter_preimage φ.open_target (isOpen_Ioo.prod isOpen_Ioo)
  have hT_mem : (p₀.1, g p₀) ∈ φ.target ∩ φ.symm ⁻¹' U0 :=
    ⟨hφ_p₀ ▸ φ.map_source hp₀_src, by
      change φ.symm (p₀.1, g p₀) ∈ U0; rw [← hφ_p₀, φ.left_inv hp₀_src]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  obtain ⟨δt, hδt, hδt_sub⟩ := Metric.isOpen_iff.mp hT_open (p₀.1, g p₀) hT_mem
  let δx := min δt δy
  let x₁ := p₀.1 - δx / 2; let x₂ := p₀.1 + δx / 2
  let y₁ := p₀.2 - δy / 2; let y₂ := p₀.2 + δy / 2
  let c₁ := g p₀ - δt / 2; let c₂ := g p₀ + δt / 2
  have hδx_pos : 0 < δx := lt_min hδt hδy
  let h2 : ℝ → ℝ → ℝ := fun x t => (φ.symm (x, t)).2
  refine ⟨x₁, x₂, y₁, y₂, c₁, c₂, h2, by dsimp [x₁]; linarith, by dsimp [x₂]; linarith,
    by dsimp [y₁]; linarith, by dsimp [y₂]; linarith,
    by dsimp [c₁]; linarith, by dsimp [c₂]; linarith, ?_, ?_⟩
  · intro x hx t ht
    have hmem_T : (x, t) ∈ φ.target ∩ φ.symm ⁻¹' U0 := hδt_sub (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by rw [Real.dist_eq]; dsimp [x₁, x₂] at hx; exact abs_lt.mpr ⟨by linarith [hx.1, min_le_left δt δy], by linarith [hx.2, min_le_left δt δy]⟩,
             by rw [Real.dist_eq]; dsimp [c₁, c₂] at ht; exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)
    let p := φ.symm (x, t)
    have hp_U0 : p ∈ U0 := hmem_T.2
    have ⟨hp_src, hpgy, hpsign⟩ := hU0_sub hp_U0
    have hΦp : φ p = (x, t) := φ.right_inv hmem_T.1
    have hp1 : p.1 = x := congr_arg Prod.fst hΦp
    have hgp : g p = t := congr_arg Prod.snd hΦp
    have hp_eq : (x, h2 x t) = p := Prod.ext hp1.symm rfl
    have hsymm_cd : ContDiffAt ℝ 2 φ.symm (x, t) := by
      let Lp : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ g p)
      have hLp_inj : Function.Injective Lp := by
        intro v w hvw
        have h1 : v.1 = w.1 := by simpa [Lp] using congr_arg Prod.fst hvw
        have h2' : fderiv ℝ g p (v - w) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr (by simpa [Lp] using congr_arg Prod.snd hvw)
        rw [fderiv_apply_eq_gradG] at h2'
        simp only [Prod.fst_sub, Prod.snd_sub, h1, sub_self, mul_zero, zero_add] at h2'
        exact Prod.ext h1 (sub_eq_zero.mp ((mul_eq_zero.mp h2').resolve_left hpgy))
      let eLp : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := LinearEquiv.toContinuousLinearEquiv
        (LinearEquiv.ofBijective Lp.toLinearMap ⟨hLp_inj, LinearMap.injective_iff_surjective.mp hLp_inj⟩)
      have hΦp_fderiv : fderiv ℝ Φ p = (eLp : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).prodMk
          ((hg.differentiable (by norm_num)).differentiableAt.hasFDerivAt)).fderiv
      have hs : HasStrictFDerivAt Φ (eLp : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p :=
        (hΦ_cd.hasStrictFDerivAt (by norm_num)).congr_fderiv hΦp_fderiv
      have hinv := (hΦ_cd.contDiffAt : ContDiffAt ℝ 2 Φ p).to_localInverse (f' := eLp) hs.hasFDerivAt (by norm_num)
      have hev : φ.symm =ᶠ[nhds (x, t)] hs.localInverse Φ eLp p := by
        have hev_s : ∀ᶠ q in nhds (x, t), φ.symm q ∈ (hs.toOpenPartialHomeomorph Φ).source :=
          (φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds hmem_T.1)).eventually
            ((hs.toOpenPartialHomeomorph Φ).open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source)
        filter_upwards [φ.open_target.mem_nhds hmem_T.1, hev_s] with q hq hqs
        have h1 : Φ (φ.symm q) = q := φ.right_inv hq
        have h2' := (hs.toOpenPartialHomeomorph Φ).left_inv hqs
        change (hs.toOpenPartialHomeomorph Φ).symm (Φ (φ.symm q)) = φ.symm q at h2'
        rw [h1] at h2'; exact h2'.symm
      have hΦp_eq : Φ p = (x, t) := hΦp
      rw [hΦp_eq] at hinv; exact hinv.congr_of_eventuallyEq hev
    have hh2_cd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => h2 q.1 q.2) (x, t) :=
      contDiffAt_snd.comp (x, t) hsymm_cd
    have hdx_d : HasDerivAt (fun u => h2 u t) (deriv (fun u => h2 u t) x) x :=
      ((hh2_cd.comp (g := fun q : ℝ × ℝ => h2 q.1 q.2) x
        (contDiffAt_id.prodMk contDiffAt_const : ContDiffAt ℝ 2 (fun u => (u, t)) x)).differentiableAt (by norm_num)).hasDerivAt
    have hdt_d : HasDerivAt (fun v => h2 x v) (deriv (fun v => h2 x v) t) t :=
      ((hh2_cd.comp (g := fun q : ℝ × ℝ => h2 q.1 q.2) t
        (contDiffAt_const.prodMk contDiffAt_id : ContDiffAt ℝ 2 (fun v => (x, v)) t)).differentiableAt (by norm_num)).hasDerivAt
    have hdx_eq : deriv (fun u => h2 u t) x = -gradGx g (x, h2 x t) / gradGy g (x, h2 x t) := by
      have hev : (fun u => g (u, h2 u t)) =ᶠ[nhds x] fun _ => t := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
        have hm : (u, t) ∈ φ.target ∩ φ.symm ⁻¹' U0 := hδt_sub (by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          exact ⟨by rw [Real.dist_eq]; dsimp [x₁, x₂] at hu; exact abs_lt.mpr ⟨by linarith [hu.1, min_le_left δt δy], by linarith [hu.2, min_le_left δt δy]⟩,
                 by rw [Real.dist_eq]; dsimp [c₁, c₂] at ht; exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)
        have hΦu := φ.right_inv hm.1
        have hp1u : (φ.symm (u, t)).1 = u := congr_arg Prod.fst hΦu
        have hgpu : g (φ.symm (u, t)) = t := congr_arg Prod.snd hΦu
        rwa [show (φ.symm (u, t)) = (u, h2 u t) from Prod.ext hp1u rfl] at hgpu
      have hc := ((hg.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk hdx_d)
      have h0 : HasDerivAt (fun u => g (u, h2 u t)) 0 x := (hasDerivAt_const x t).congr_of_eventuallyEq hev
      have heq0 := hc.unique h0
      rw [fderiv_apply_eq_gradG] at heq0
      dsimp only [id_eq] at heq0
      have hne : gradGy g (x, h2 x t) ≠ 0 := by rwa [hp_eq]
      field_simp [hne]; linarith
    have hdt_eq : deriv (fun v => h2 x v) t = 1 / gradGy g (x, h2 x t) := by
      have hev : (fun v => g (x, h2 x v)) =ᶠ[nhds t] id := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with v hv
        have hm : (x, v) ∈ φ.target ∩ φ.symm ⁻¹' U0 := hδt_sub (by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          exact ⟨by rw [Real.dist_eq]; dsimp [x₁, x₂] at hx; exact abs_lt.mpr ⟨by linarith [hx.1, min_le_left δt δy], by linarith [hx.2, min_le_left δt δy]⟩,
                 by rw [Real.dist_eq]; dsimp [c₁, c₂] at hv; exact abs_lt.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩)
        have hΦv := φ.right_inv hm.1
        have hp1v : (φ.symm (x, v)).1 = x := congr_arg Prod.fst hΦv
        have hgpv : g (φ.symm (x, v)) = v := congr_arg Prod.snd hΦv
        rwa [show (φ.symm (x, v)) = (x, h2 x v) from Prod.ext hp1v rfl] at hgpv
      have hc := ((hg.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_const t x).prodMk hdt_d)
      have h1 := hc.unique ((hasDerivAt_id t).congr_of_eventuallyEq hev)
      rw [fderiv_apply_eq_gradG] at h1
      dsimp only at h1
      have hne : gradGy g (x, h2 x t) ≠ 0 := by rwa [hp_eq]
      field_simp [hne]; linarith
    refine ⟨hp_U0.2, by rwa [hp_eq], by rwa [hp_eq], by rwa [hp_eq], hh2_cd, ?_, ?_⟩
    · rwa [← hdx_eq]
    · rwa [← hdt_eq]
  · intro p hp _
    have hp_U0 : p ∈ U0 := ⟨⟨by dsimp [x₁] at hp; linarith [hp.1.1, min_le_right δt δy],
      by dsimp [x₂] at hp; linarith [hp.1.2, min_le_right δt δy]⟩, hp.2⟩
    have hp_src : p ∈ φ.source := (hU0_sub hp_U0).1
    have hli : φ.symm (φ p) = p := φ.left_inv hp_src
    exact (congr_arg Prod.snd hli).symm

/-- Swap-coordinate version of `local_chart_y` when `gradGx g p₀ ≠ 0`. -/
lemma local_chart_x {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) {p₀ : ℝ × ℝ}
    (hgx : gradGx g p₀ ≠ 0) :
    ∃ (x₁ x₂ y₁ y₂ c₁ c₂ : ℝ) (h2 : ℝ → ℝ → ℝ),
      x₁ < p₀.1 ∧ p₀.1 < x₂ ∧ y₁ < p₀.2 ∧ p₀.2 < y₂ ∧ c₁ < g p₀ ∧ g p₀ < c₂ ∧
      (∀ y ∈ Ioo y₁ y₂, ∀ t ∈ Ioo c₁ c₂,
        h2 y t ∈ Ioo x₁ x₂ ∧ g (h2 y t, y) = t ∧
        gradGx g (h2 y t, y) ≠ 0 ∧ (0 < gradGx g p₀ ↔ 0 < gradGx g (h2 y t, y)) ∧
        ContDiffAt ℝ 2 (fun q : ℝ × ℝ => h2 q.1 q.2) (y, t) ∧
        HasDerivAt (fun u => h2 u t) (-gradGy g (h2 y t, y) / gradGx g (h2 y t, y)) y ∧
        HasDerivAt (fun v => h2 y v) (1 / gradGx g (h2 y t, y)) t) ∧
      (∀ p ∈ Ioo x₁ x₂ ×ˢ Ioo y₁ y₂, g p ∈ Ioo c₁ c₂ → p.1 = h2 p.2 (g p)) := by
  let gs : ℝ × ℝ → ℝ := fun q => g q.swap
  have hgs : ContDiff ℝ 2 gs := hg.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff
  have hgx_eq : ∀ q : ℝ × ℝ, gradGy gs q = gradGx g q.swap := fun q => by
    unfold gradGy gradGx
    have hd : HasFDerivAt gs (fderiv ℝ g q.swap ∘L (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) q :=
      ((hg.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp q
        (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasFDerivAt
    rw [hd.fderiv]; rfl
  have hgy_eq : ∀ q : ℝ × ℝ, gradGx gs q = gradGy g q.swap := fun q => by
    unfold gradGy gradGx
    have hd : HasFDerivAt gs (fderiv ℝ g q.swap ∘L (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) q :=
      ((hg.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp q
        (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasFDerivAt
    rw [hd.fderiv]; rfl
  obtain ⟨y₁, y₂, x₁, x₂, c₁, c₂, h2, hy1, hy2, hx1, hx2, hc1, hc2, hprop, huniq⟩ :=
    local_chart_y hgs (p₀ := p₀.swap) (by rw [hgx_eq]; simpa using hgx)
  refine ⟨x₁, x₂, y₁, y₂, c₁, c₂, h2, hx1, hx2, hy1, hy2, hc1, hc2, ?_, ?_⟩
  · intro y hy t ht
    obtain ⟨h1, h2', h3, h4, h5, h6, h7⟩ := hprop y hy t ht
    rw [hgx_eq, hgy_eq] at h6; rw [hgx_eq] at h3 h4 h7
    exact ⟨h1, h2', by simpa using h3, by simpa [hgx_eq] using h4, h5, by simpa using h6, by simpa using h7⟩
  · intro p ⟨hpx, hpy⟩ hgp
    exact huniq p.swap ⟨hpy, hpx⟩ hgp

/-! ### Global unit-speed periodic curves covering `levelSet2 g R c` -/

private lemma local_flow_from_chart_y {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) {R c : ℝ}
    {p₀ : ℝ × ℝ} (hp₀_B : p₀ ∈ ball2 R) (hp₀_c : g p₀ = c) (hgy : gradGy g p₀ ≠ 0) :
    ∃ (ε : ℝ) (γ : ℝ → ℝ × ℝ), 0 < ε ∧ γ 0 = p₀ ∧
      (∀ s ∈ Ioo (-ε) ε, γ s ∈ levelSet2 g R c ∧ HasDerivAt γ (tangG g (γ s)) s ∧
        ContDiffAt ℝ 2 γ s) ∧
      (∀ s₁ ∈ Ioo (-ε) ε, ∀ s₂ ∈ Ioo (-ε) ε, γ s₁ = γ s₂ → s₁ = s₂) ∧
      (∀ ε' ∈ Ioo 0 ε, ∃ U : Set (ℝ × ℝ), IsOpen U ∧ p₀ ∈ U ∧ U ∩ levelSet2 g R c ⊆ γ '' Ioo (-ε') ε') := by
  obtain ⟨x₁, x₂, y₁, y₂, c₁, c₂, h2, hx1, hx2, hy1, hy2, hc1, hc2, hprop, huniq⟩ :=
    local_chart_y hg hgy
  rw [hp₀_c] at hc1 hc2
  have hc_mem : c ∈ Ioo c₁ c₂ := ⟨hc1, hc2⟩
  let h : ℝ → ℝ := fun x => h2 x c
  -- Shrink `(x₁, x₂)` so `(x, h x) ∈ ball2 R`
  have hcont_h : ∀ x ∈ Ioo x₁ x₂, ContinuousAt h x := fun x hx =>
    (((hprop x hx c hc_mem).2.2.2.2.1).comp x (contDiffAt_id.prodMk contDiffAt_const) : ContDiffAt ℝ 2 h x).continuousAt
  have hhp₀ : h p₀.1 = p₀.2 := by
    have := huniq p₀ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ (by rwa [hp₀_c]); rw [hp₀_c] at this; exact this.symm
  have hopen_x : IsOpen {x ∈ Ioo x₁ x₂ | (x, h x) ∈ ball2 R} := by
    rw [Metric.isOpen_iff]; rintro x ⟨hx, hxb⟩
    have hc : ContinuousAt (fun u => (u, h u)) x := continuousAt_id.prodMk (hcont_h x hx)
    have h1 : ∀ᶠ u in nhds x, u ∈ Ioo x₁ x₂ := isOpen_Ioo.mem_nhds hx
    have h2' : ∀ᶠ u in nhds x, (u, h u) ∈ ball2 R := hc.eventually ((isOpen_ball2 R).mem_nhds hxb)
    exact Metric.mem_nhds_iff.mp (h1.and h2')
  obtain ⟨δx, hδx, hδx_sub⟩ := Metric.isOpen_iff.mp hopen_x p₀.1 ⟨⟨hx1, hx2⟩, by rwa [hhp₀]⟩
  let a := p₀.1 - δx / 2; let b := p₀.1 + δx / 2
  have hab_sub : Icc a b ⊆ {x ∈ Ioo x₁ x₂ | (x, h x) ∈ ball2 R} := fun x hx =>
    hδx_sub (by rw [Metric.mem_ball, Real.dist_eq]; dsimp [a, b] at hx; exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩) (half_lt_self hδx))
  -- Arc-length function `σ(x) = -sgn(gradGy p₀) * ∫_{p₀.1}^x √(1 + h'(t)^2) dt`
  let sgn : ℝ := if 0 < gradGy g p₀ then -1 else 1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  let spd : ℝ → ℝ := fun x => √(1 + (-gradGx g (x, h x) / gradGy g (x, h x)) ^ 2)
  have hspd_eq : ∀ x ∈ Icc a b, spd x = normGradG g (x, h x) / |gradGy g (x, h x)| := fun x hx => by
    have hgy_x : gradGy g (x, h x) ≠ 0 := (hprop x (hab_sub hx).1 c hc_mem).2.2.1
    dsimp [spd, normGradG]
    rw [show 1 + (-gradGx g (x, h x) / gradGy g (x, h x)) ^ 2 =
        (gradGx g (x, h x) ^ 2 + gradGy g (x, h x) ^ 2) / gradGy g (x, h x) ^ 2 by field_simp [hgy_x]; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs]
  have hspd_cd : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 spd x := fun x hx => by
    have hhx := (hprop x (hab_sub hx).1 c hc_mem)
    have hpair : ContDiffAt ℝ 2 (fun u => (u, h u)) x :=
      contDiffAt_id.prodMk (hhx.2.2.2.2.1.comp x (contDiffAt_id.prodMk contDiffAt_const))
    have hgx_c : ContDiffAt ℝ 1 (fun u => gradGx g (u, h u)) x :=
      (contDiff_gradGx hg).contDiffAt.comp x (hpair.of_le (by norm_num))
    have hgy_c : ContDiffAt ℝ 1 (fun u => gradGy g (u, h u)) x :=
      (contDiff_gradGy hg).contDiffAt.comp x (hpair.of_le (by norm_num))
    exact (contDiffAt_const.add ((hgx_c.neg.div hgy_c hhx.2.2.1).pow 2)).sqrt
      (by change 1 + (-gradGx g (x, h x) / gradGy g (x, h x)) ^ 2 ≠ 0; linarith [sq_nonneg (-gradGx g (x, h x) / gradGy g (x, h x))])
  have hspd_pos : ∀ x ∈ Icc a b, 1 ≤ spd x := fun x _ => by
    dsimp [spd]; exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg (-gradGx g (x, h x) / gradGy g (x, h x))])
  have hp₀_ab : p₀.1 ∈ Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hc_spd : ContinuousOn spd (Icc a b) := fun u hu => (hspd_cd u hu).continuousAt.continuousWithinAt
  have hI_ab : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, IntervalIntegrable spd volume u v := fun u hu v hv =>
    (hc_spd.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  let σ : ℝ → ℝ := fun x => sgn * ∫ t in p₀.1..x, spd t
  have hσ_deriv : ∀ x ∈ Ioo a b, HasDerivAt σ (sgn * spd x) x := fun x hx => by
    have h1 : HasDerivAt (fun y => ∫ t in p₀.1..y, spd t) (spd x) x :=
      intervalIntegral.integral_hasDerivAt_right
        (hI_ab p₀.1 (Ioo_subset_Icc_self hp₀_ab) x (Ioo_subset_Icc_self hx))
        ⟨Icc a b, Icc_mem_nhds hx.1 hx.2, hc_spd.aestronglyMeasurable measurableSet_Icc⟩
        (hc_spd.continuousAt (Icc_mem_nhds hx.1 hx.2))
    exact h1.const_mul sgn
  have hσ_cd : ∀ x ∈ Ioo a b, ContDiffAt ℝ 2 σ x := fun x hx => by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num]
    rw [contDiffAt_succ_iff_hasFDerivAt (n := (1 : ℕ))]
    refine ⟨fun u => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (sgn * spd u),
      ⟨Ioo a b, isOpen_Ioo.mem_nhds hx, fun u hu => (hσ_deriv u hu).hasFDerivAt⟩, ?_⟩
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).contDiff.contDiffAt.comp x
      (contDiffAt_const.mul (hspd_cd x (Ioo_subset_Icc_self hx)))
  have hσ_inj : Set.InjOn σ (Ioo a b) := by
    intro u hu v hv huv
    by_contra hne
    wlog hlt : u < v generalizing u v
    · exact this (u := v) hv (v := u) hu huv.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    have hpos_int : 0 < ∫ t in u..v, spd t := by
      have h1 : v - u ≤ ∫ t in u..v, spd t := by
        rw [show v - u = ∫ _t in u..v, (1 : ℝ) by simp]
        exact intervalIntegral.integral_mono_on hlt.le intervalIntegrable_const
          (hI_ab u (Ioo_subset_Icc_self hu) v (Ioo_subset_Icc_self hv))
          fun t ht => hspd_pos t (Icc_subset_Icc hu.1.le hv.2.le ht)
      linarith
    have hdiff : σ v - σ u = sgn * ∫ t in u..v, spd t := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hI_ab p₀.1 (Ioo_subset_Icc_self hp₀_ab) u (Ioo_subset_Icc_self hu))
        (hI_ab u (Ioo_subset_Icc_self hu) v (Ioo_subset_Icc_self hv))
      dsimp only [σ]; rw [← hadd]; ring
    have : sgn * ∫ t in u..v, spd t = 0 := by linarith
    have hsgn_ne : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
    exact hpos_int.ne' ((mul_eq_zero.mp this).resolve_left hsgn_ne)
  have hσ_sd : HasStrictDerivAt σ (sgn * spd p₀.1) p₀.1 :=
    (hσ_cd p₀.1 hp₀_ab).hasStrictFDerivAt (hσ_deriv p₀.1 hp₀_ab).hasFDerivAt (by norm_num) |>
      fun hs => hasStrictDerivAt_iff_hasStrictFDerivAt.mpr (by simpa using hs)
  have hσ_ne : sgn * spd p₀.1 ≠ 0 :=
    mul_ne_zero (by dsimp [sgn]; split_ifs <;> norm_num) (by linarith [hspd_pos p₀.1 (Ioo_subset_Icc_self hp₀_ab)])
  let eσ : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (sgn * spd p₀.1) hσ_ne)
  have hσ_sf : HasStrictFDerivAt σ (eσ : ℝ →L[ℝ] ℝ) p₀.1 := by
    have hs := (hσ_cd p₀.1 hp₀_ab).hasStrictFDerivAt (hσ_deriv p₀.1 hp₀_ab).hasFDerivAt (by norm_num)
    exact hs.congr_fderiv (ContinuousLinearMap.ext fun t => by
      rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0])
  let ψ := hσ_sf.toOpenPartialHomeomorph σ
  have h0_tgt : (0 : ℝ) ∈ ψ.target := by
    have : σ p₀.1 = 0 := by simp [σ]
    rw [← this]; exact ψ.map_source hσ_sf.mem_toOpenPartialHomeomorph_source
  have hT_open : IsOpen (ψ.target ∩ ψ.symm ⁻¹' Ioo a b) :=
    ψ.continuousOn_symm.isOpen_inter_preimage ψ.open_target isOpen_Ioo
  obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp hT_open 0
    ⟨h0_tgt, by change ψ.symm 0 ∈ Ioo a b; rw [show (0 : ℝ) = ψ p₀.1 by simp [ψ, σ], ψ.left_inv hσ_sf.mem_toOpenPartialHomeomorph_source]; exact hp₀_ab⟩
  let γ : ℝ → ℝ × ℝ := fun s => (ψ.symm s, h (ψ.symm s))
  refine ⟨ε, γ, hε, ?_, ?_, ?_, ?_⟩
  · dsimp [γ]; rw [show (0 : ℝ) = ψ p₀.1 by simp [ψ, σ], ψ.left_inv hσ_sf.mem_toOpenPartialHomeomorph_source, hhp₀]
  · intro s hs
    have hs_T : s ∈ ψ.target ∩ ψ.symm ⁻¹' Ioo a b := hε_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact abs_lt.mpr hs)
    let x := ψ.symm s
    have hx_ab : x ∈ Ioo a b := hs_T.2
    have hx_prop := hprop x (hab_sub (Ioo_subset_Icc_self hx_ab)).1 c hc_mem
    have hσx_ne : sgn * spd x ≠ 0 :=
      mul_ne_zero (by dsimp [sgn]; split_ifs <;> norm_num) (by linarith [hspd_pos x (Ioo_subset_Icc_self hx_ab)])
    have hψ_inv_cd : ContDiffAt ℝ 2 ψ.symm s := by
      let eσx : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (sgn * spd x) hσx_ne)
      have hsx : HasStrictFDerivAt σ (eσx : ℝ →L[ℝ] ℝ) x := by
        have hs' := (hσ_cd x hx_ab).hasStrictFDerivAt (hσ_deriv x hx_ab).hasFDerivAt (by norm_num)
        exact hs'.congr_fderiv (ContinuousLinearMap.ext fun t => by
          rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
            ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0])
      have hinv := (hσ_cd x hx_ab).to_localInverse (f' := eσx) hsx.hasFDerivAt (by norm_num)
      have hev : ψ.symm =ᶠ[nhds s] (hsx.toOpenPartialHomeomorph σ).symm := by
        have hev_s : ∀ᶠ t in nhds s, ψ.symm t ∈ (hsx.toOpenPartialHomeomorph σ).source :=
          (ψ.continuousOn_symm.continuousAt (ψ.open_target.mem_nhds hs_T.1)).eventually
            ((hsx.toOpenPartialHomeomorph σ).open_source.mem_nhds hsx.mem_toOpenPartialHomeomorph_source)
        filter_upwards [ψ.open_target.mem_nhds hs_T.1, hev_s] with t ht hts
        have h1 : σ (ψ.symm t) = t := ψ.right_inv ht
        have h2' := (hsx.toOpenPartialHomeomorph σ).left_inv hts
        change (hsx.toOpenPartialHomeomorph σ).symm (σ (ψ.symm t)) = ψ.symm t at h2'
        rw [h1] at h2'; exact h2'.symm
      have hσx_eq : σ x = s := ψ.right_inv hs_T.1
      rw [hσx_eq] at hinv; exact hinv.congr_of_eventuallyEq hev
    have hγ_cd : ContDiffAt ℝ 2 γ s := by
      have hh_x : ContDiffAt ℝ 2 h x := hx_prop.2.2.2.2.1.comp x (contDiffAt_id.prodMk contDiffAt_const)
      exact hψ_inv_cd.prodMk (by simpa [Function.comp_def] using hh_x.comp s hψ_inv_cd)
    have hψ_d : HasDerivAt ψ.symm (1 / (sgn * spd x)) s := by
      have h1 : HasDerivAt (fun t => σ (ψ.symm t)) 1 s :=
        (hasDerivAt_id s).congr_of_eventuallyEq (by filter_upwards [ψ.open_target.mem_nhds hs_T.1] with t ht; exact ψ.right_inv ht)
      have h2' := (hσ_deriv x hx_ab).comp s ((hψ_inv_cd.differentiableAt (by norm_num)).hasDerivAt)
      have heq1 := h2'.unique h1
      have hder_eq : deriv ψ.symm s = 1 / (sgn * spd x) := by
        rw [one_div]; exact eq_inv_of_mul_eq_one_right heq1
      exact ((hψ_inv_cd.differentiableAt (by norm_num)).hasDerivAt).congr_deriv hder_eq
    have hγ_d : HasDerivAt γ (tangG g (x, h x)) s := by
      have hd_h : HasDerivAt (fun t => h (ψ.symm t)) ((-gradGx g (x, h x) / gradGy g (x, h x)) * (1 / (sgn * spd x))) s := by
        simpa [Function.comp_def] using (show HasDerivAt h (-gradGx g (x, h x) / gradGy g (x, h x)) x from hx_prop.2.2.2.2.2.1).comp s hψ_d
      refine (hψ_d.prodMk hd_h).congr_deriv ?_
      have hsp : spd x = normGradG g (x, h x) / |gradGy g (x, h x)| := hspd_eq x (Ioo_subset_Icc_self hx_ab)
      have hgy_ne : gradGy g (x, h x) ≠ 0 := hx_prop.2.2.1
      have hng_ne : normGradG g (x, h x) ≠ 0 :=
        (normGradG_pos_of_fderiv_ne_zero fun h0 => hgy_ne (by simp [gradGy, h0])).ne'
      have hsign_eq : sgn * |gradGy g (x, h x)| = -gradGy g (x, h x) := by
        dsimp only [sgn]; by_cases hp : 0 < gradGy g p₀
        · rw [ite_eq_left hp, abs_of_pos (hx_prop.2.2.2.1.mp hp)]; ring
        · rw [ite_eq_right hp, abs_of_neg (lt_of_le_of_ne (le_of_not_gt fun hpos => hp (hx_prop.2.2.2.1.mpr hpos)) hgy_ne)]; ring
      have hinv_ss : 1 / (sgn * spd x) = -gradGy g (x, h x) / normGradG g (x, h x) := by
        rw [hsp]
        have hsgn_ne : sgn ≠ 0 := by dsimp only [sgn]; split_ifs <;> norm_num
        have habs_ne : |gradGy g (x, h x)| ≠ 0 := abs_ne_zero.mpr hgy_ne
        have hgy_sq : gradGy g (x, h x) ^ 2 = |gradGy g (x, h x)| ^ 2 := (sq_abs _).symm
        field_simp [hng_ne, hsgn_ne, habs_ne]
        calc |gradGy g (x, h x)| = sgn ^ 2 * |gradGy g (x, h x)| := by rw [hsgn_sq, one_mul]
          _ = sgn * (sgn * |gradGy g (x, h x)|) := by ring
          _ = sgn * (-gradGy g (x, h x)) := by rw [hsign_eq]
          _ = -(sgn * gradGy g (x, h x)) := by ring
      rw [hinv_ss]; unfold tangG; apply Prod.ext
      · rfl
      · dsimp only; field_simp [hgy_ne, hng_ne]
    exact ⟨⟨(hab_sub (Ioo_subset_Icc_self hx_ab)).2, hx_prop.2.1⟩, hγ_d, hγ_cd⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    have hx_eq : ψ.symm s₁ = ψ.symm s₂ := congr_arg Prod.fst heq
    have h1 : s₁ = σ (ψ.symm s₁) := (ψ.right_inv (hε_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact abs_lt.mpr hs₁)).1).symm
    have h2' : s₂ = σ (ψ.symm s₂) := (ψ.right_inv (hε_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact abs_lt.mpr hs₂)).1).symm
    rw [h1, h2', hx_eq]
  · intro ε' hε'
    let Wx : Set ℝ := (ψ.source ∩ ψ ⁻¹' Ioo (-ε') ε') ∩ Ioo a b
    have hWx_open : IsOpen Wx :=
      (ψ.continuousOn.isOpen_inter_preimage ψ.open_source isOpen_Ioo).inter isOpen_Ioo
    have hWx_mem : p₀.1 ∈ Wx := ⟨⟨hσ_sf.mem_toOpenPartialHomeomorph_source,
      by change σ p₀.1 ∈ Ioo (-ε') ε'; simp [σ, hε'.1]⟩, hp₀_ab⟩
    obtain ⟨δu, hδu, hδu_sub⟩ := Metric.isOpen_iff.mp hWx_open p₀.1 hWx_mem
    let U : Set (ℝ × ℝ) := Ioo (p₀.1 - δu / 2) (p₀.1 + δu / 2) ×ˢ Ioo y₁ y₂
    refine ⟨U, isOpen_Ioo.prod isOpen_Ioo, ⟨⟨by linarith, by linarith⟩, ⟨hy1, hy2⟩⟩, ?_⟩
    rintro p ⟨⟨hpx, hpy⟩, ⟨_, hgp⟩⟩
    have hpx_Wx : p.1 ∈ Wx := hδu_sub (by rw [Metric.mem_ball, Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [hpx.1], by linarith [hpx.2]⟩)
    have hp_x12 : p.1 ∈ Ioo x₁ x₂ := (hab_sub (Ioo_subset_Icc_self hpx_Wx.2)).1
    have hp2 : p.2 = h p.1 := by have := huniq p ⟨hp_x12, hpy⟩ (by rwa [hgp]); rwa [hgp] at this
    refine ⟨σ p.1, hpx_Wx.1.2, ?_⟩
    dsimp [γ]; rw [show ψ.symm (σ p.1) = p.1 from ψ.left_inv hpx_Wx.1.1, ← hp2]

private lemma local_flow_from_chart {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) {R c : ℝ}
    {p₀ : ℝ × ℝ} (hp₀_B : p₀ ∈ ball2 R) (hp₀_c : g p₀ = c) (hreg : fderiv ℝ g p₀ ≠ 0) :
    ∃ (ε : ℝ) (γ : ℝ → ℝ × ℝ), 0 < ε ∧ γ 0 = p₀ ∧
      (∀ s ∈ Ioo (-ε) ε, γ s ∈ levelSet2 g R c ∧ HasDerivAt γ (tangG g (γ s)) s ∧
        ContDiffAt ℝ 2 γ s) ∧
      (∀ s₁ ∈ Ioo (-ε) ε, ∀ s₂ ∈ Ioo (-ε) ε, γ s₁ = γ s₂ → s₁ = s₂) ∧
      (∀ ε' ∈ Ioo 0 ε, ∃ U : Set (ℝ × ℝ), IsOpen U ∧ p₀ ∈ U ∧ U ∩ levelSet2 g R c ⊆ γ '' Ioo (-ε') ε') := by
  by_cases hgy : gradGy g p₀ ≠ 0
  · exact local_flow_from_chart_y hg hp₀_B hp₀_c hgy
  · push Not at hgy
    have hgx : gradGx g p₀ ≠ 0 := by
      intro h0; apply hreg; apply ContinuousLinearMap.ext; intro v; simp [fderiv_apply_eq_gradG, h0, hgy]
    let gs : ℝ × ℝ → ℝ := fun q => g q.swap
    have hgs : ContDiff ℝ 2 gs := hg.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff
    have hgx_eq : ∀ q : ℝ × ℝ, gradGy gs q = gradGx g q.swap := fun q => by
      unfold gradGy gradGx
      have hd : HasFDerivAt gs (fderiv ℝ g q.swap ∘L (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) q :=
        ((hg.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp q
          (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasFDerivAt
      rw [hd.fderiv]; rfl
    have hgy_eq : ∀ q : ℝ × ℝ, gradGx gs q = gradGy g q.swap := fun q => by
      unfold gradGy gradGx
      have hd : HasFDerivAt gs (fderiv ℝ g q.swap ∘L (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) q :=
        ((hg.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp q
          (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasFDerivAt
      rw [hd.fderiv]; rfl
    obtain ⟨ε, γs, hε, h0, hprop, hinj, hU_all⟩ :=
      local_flow_from_chart_y hgs (R := R) (p₀ := p₀.swap) (by dsimp [ball2] at hp₀_B ⊢; linarith)
        hp₀_c (by rw [hgx_eq]; simpa using hgx)
    let γ : ℝ → ℝ × ℝ := fun s => (γs (-s)).swap
    refine ⟨ε, γ, hε, by simp [γ, h0], ?_, ?_, ?_⟩
    · intro s hs
      have hns : -s ∈ Ioo (-ε) ε := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      obtain ⟨hmem, hder, hcd⟩ := hprop (-s) hns
      have hmem' : γ s ∈ levelSet2 g R c := ⟨by have hb : (γs (-s)).1 ^ 2 + (γs (-s)).2 ^ 2 < R ^ 2 := hmem.1; dsimp [ball2, γ]; linarith, hmem.2⟩
      have hder' : HasDerivAt γ (tangG g (γ s)) s := by
        have h1 : HasDerivAt (fun t => γs (-t)) (-tangG gs (γs (-s))) s :=
          (hder.scomp s (hasDerivAt_neg s)).congr_deriv (neg_one_smul _ _)
        have h2 : HasDerivAt (fun t => (γs (-t)).swap) (-(tangG gs (γs (-s))).swap) s :=
          ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h1).congr_deriv (by ext <;> simp)
        refine h2.congr_deriv ?_
        have hng : normGradG gs (γs (-s)) = normGradG g (γ s) := by
          unfold normGradG; rw [hgx_eq, hgy_eq]; dsimp [γ]; congr 1; ring
        unfold tangG; rw [hng, hgx_eq, hgy_eq]; ext <;> simp [γ] <;> ring
      have hcd' : ContDiffAt ℝ 2 γ s :=
        (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff.contDiffAt.comp s (hcd.comp s contDiffAt_id.neg)
      exact ⟨hmem', hder', hcd'⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      have := hinj (-s₁) ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩
        (-s₂) ⟨by linarith [hs₂.2], by linarith [hs₂.1]⟩ (congr_arg Prod.swap heq)
      linarith
    · intro ε' hε'
      obtain ⟨U, hUo, hUm, hUs⟩ := hU_all ε' hε'
      refine ⟨Prod.swap ⁻¹' U, hUo.preimage continuous_swap, hUm, ?_⟩
      rintro p ⟨hpU, hpB, hpg⟩
      have hpB' : p.1 ^ 2 + p.2 ^ 2 < R ^ 2 := hpB
      obtain ⟨s, hs, hse⟩ := hUs ⟨hpU, by dsimp [ball2]; linarith, hpg⟩
      exact ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by dsimp [γ]; rw [neg_neg, hse]; simp⟩

/-- Uniqueness of unit-speed level-set integral curves on any interval containing `0`. -/
private lemma flow_unique {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) {R c : ℝ}
    (hbd : ∀ p ∈ closedBall2 R, p.1 ^ 2 + p.2 ^ 2 = R ^ 2 → c < g p)
    (hreg : ∀ p ∈ levelSet2 g R c, fderiv ℝ g p ≠ 0)
    {γ₁ γ₂ : ℝ → ℝ × ℝ} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (h0 : γ₁ 0 = γ₂ 0)
    (h1 : ∀ s ∈ Icc a b, γ₁ s ∈ levelSet2 g R c ∧ HasDerivAt γ₁ (tangG g (γ₁ s)) s)
    (h2 : ∀ s ∈ Icc a b, γ₂ s ∈ levelSet2 g R c ∧ HasDerivAt γ₂ (tangG g (γ₂ s)) s) :
    ∀ s ∈ Icc a b, γ₁ s = γ₂ s := by
  have hK : IsCompact (levelSet2 g R c) := isCompact_levelSet2 hg.continuous hbd
  -- `tangG g` is Lipschitz on compact `levelSet2 g R c` (cover by small balls where `‖D(tangG)‖` is bounded)
  have hlip : ∃ L : NNReal, LipschitzOnWith L (tangG g) (levelSet2 g R c) := by
    have hloc : ∀ p : levelSet2 g R c, ∃ (r : ℝ) (C : ℝ), 0 < r ∧ 0 ≤ C ∧
        ∀ x ∈ Metric.ball p.1 r, ∀ y ∈ Metric.ball p.1 r, ‖tangG g x - tangG g y‖ ≤ C * ‖x - y‖ := by
      intro p
      have hcd := contDiffAt_tangG hg (normGradG_pos_of_fderiv_ne_zero (hreg p.1 p.2))
      have hcd_nhds : ∀ᶠ q in nhds p.1, ContDiffAt ℝ 1 (tangG g) q := hcd.eventually (by norm_num)
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff_ball.mp hcd_nhds
      have hf_cont : ContinuousAt (fderiv ℝ (tangG g)) p.1 := hcd.continuousAt_fderiv (by norm_num)
      obtain ⟨δ2, hδ2, hδ2_sub⟩ := Metric.continuousAt_iff.mp hf_cont 1 one_pos
      let r := min (δ / 2) (δ2 / 2)
      let C := ‖fderiv ℝ (tangG g) p.1‖ + 1
      refine ⟨r, C, lt_min (by linarith) (by linarith), by positivity, fun x hx y hy => ?_⟩
      refine (convex_ball p.1 r).norm_image_sub_le_of_norm_fderiv_le
        (fun q hq => (hδ_sub q (Metric.ball_subset_ball (le_trans (min_le_left _ _) (by linarith)) hq)).differentiableAt (by norm_num))
        (fun q hq => by
          have hd := hδ2_sub (Metric.ball_subset_ball (le_trans (min_le_right _ _) (by linarith)) hq)
          have := norm_sub_norm_le (fderiv ℝ (tangG g) q) (fderiv ℝ (tangG g) p.1)
          rw [dist_eq_norm] at hd; linarith) hy hx
    choose r C hr_pos hC_nn hC_bd using hloc
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun p : levelSet2 g R c => Metric.ball p.1 (r p / 2))
      (fun _ => Metric.isOpen_ball)
      (fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (by linarith [hr_pos ⟨p, hp⟩])⟩)
    by_cases hne : t.Nonempty
    · let rmin : ℝ := t.inf' hne (fun p => r p / 2)
      let Cmax : ℝ := t.sup' hne C
      have hrmin_pos : 0 < rmin := (Finset.lt_inf'_iff hne).mpr fun p _ => by linarith [hr_pos p]
      have hCmax_nn : 0 ≤ Cmax := le_trans (hC_nn hne.choose) (Finset.le_sup' C hne.choose_spec)
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn fun p hp =>
        (contDiffAt_tangG hg (normGradG_pos_of_fderiv_ne_zero (hreg p hp))).continuousAt.continuousWithinAt
      let Lr : ℝ := max Cmax (2 * max B 0 / rmin)
      let Lnn : NNReal := ⟨Lr, le_trans hCmax_nn (le_max_left _ _)⟩
      refine ⟨Lnn, fun x hx y hy => ?_⟩
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ENNReal.coe_nnreal_eq Lnn,
        show (Lnn : ℝ) = Lr from rfl, ← ENNReal.ofReal_mul (le_trans hCmax_nn (le_max_left _ _))]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hclose : ‖x - y‖ < rmin
      · obtain ⟨p, hpt, hxp⟩ := Set.mem_iUnion₂.mp (ht hx)
        have hxp' : x ∈ Metric.ball p.1 (r p) := Metric.ball_subset_ball (by linarith [hr_pos p]) hxp
        have hyp' : y ∈ Metric.ball p.1 (r p) := by
          rw [Metric.mem_ball, dist_eq_norm] at hxp ⊢
          have hrp : rmin ≤ r p / 2 := Finset.inf'_le _ hpt
          calc ‖y - p.1‖ = ‖(x - p.1) - (x - y)‖ := by congr 1; abel
            _ ≤ ‖x - p.1‖ + ‖x - y‖ := norm_sub_le _ _
            _ < r p / 2 + r p / 2 := by linarith
            _ = r p := by ring
        calc ‖tangG g x - tangG g y‖ ≤ C p * ‖x - y‖ := hC_bd p x hxp' y hyp'
          _ ≤ Cmax * ‖x - y‖ := mul_le_mul_of_nonneg_right (Finset.le_sup' C hpt) (norm_nonneg _)
          _ ≤ Lr * ‖x - y‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      · push Not at hclose
        have hbx : ‖tangG g x‖ ≤ max B 0 := (hB x hx).trans (le_max_left _ _)
        have hby : ‖tangG g y‖ ≤ max B 0 := (hB y hy).trans (le_max_left _ _)
        calc ‖tangG g x - tangG g y‖ ≤ ‖tangG g x‖ + ‖tangG g y‖ := norm_sub_le _ _
          _ ≤ 2 * max B 0 := by linarith
          _ = (2 * max B 0 / rmin) * rmin := by field_simp [hrmin_pos.ne']
          _ ≤ (2 * max B 0 / rmin) * ‖x - y‖ := mul_le_mul_of_nonneg_left hclose (by positivity)
          _ ≤ Lr * ‖x - y‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
      refine ⟨0, fun x hx => ?_⟩
      exfalso; simpa using ht hx
  obtain ⟨L, hL⟩ := hlip
  intro s hs
  cases le_total 0 s with
  | inl h0s =>
    have h := ODE_solution_unique_of_mem_Icc_right (v := fun _ p => tangG g p) (s := fun _ => levelSet2 g R c)
      (K := L) (a := 0) (b := b) (fun _ _ => hL)
      (fun t ht => (h1 t ⟨le_trans ha ht.1, ht.2⟩).2.continuousAt.continuousWithinAt)
      (fun t ht => (h1 t ⟨le_trans ha ht.1, ht.2.le⟩).2.hasDerivWithinAt)
      (fun t ht => (h1 t ⟨le_trans ha ht.1, ht.2.le⟩).1)
      (fun t ht => (h2 t ⟨le_trans ha ht.1, ht.2⟩).2.continuousAt.continuousWithinAt)
      (fun t ht => (h2 t ⟨le_trans ha ht.1, ht.2.le⟩).2.hasDerivWithinAt)
      (fun t ht => (h2 t ⟨le_trans ha ht.1, ht.2.le⟩).1) h0
    exact h ⟨h0s, hs.2⟩
  | inr hs0 =>
    have hneg_lip : ∀ x ∈ levelSet2 g R c, ∀ y ∈ levelSet2 g R c, edist (-tangG g x) (-tangG g y) ≤ L * edist x y :=
      fun x hx y hy => by simpa [edist_neg_neg] using hL hx hy
    have h1_neg : ∀ t ∈ Icc 0 (-a), HasDerivAt (fun u => γ₁ (-u)) (-tangG g (γ₁ (-t))) t := fun t ht =>
      ((h1 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2.scomp t (hasDerivAt_neg t)).congr_deriv (neg_one_smul _ _)
    have h2_neg : ∀ t ∈ Icc 0 (-a), HasDerivAt (fun u => γ₂ (-u)) (-tangG g (γ₂ (-t))) t := fun t ht =>
      ((h2 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2.scomp t (hasDerivAt_neg t)).congr_deriv (neg_one_smul _ _)
    have h := ODE_solution_unique_of_mem_Icc_right (v := fun _ p => -tangG g p) (s := fun _ => levelSet2 g R c)
      (K := L) (a := 0) (b := -a)
      (f := fun t => γ₁ (-t)) (g := fun t => γ₂ (-t))
      (fun _ _ => hneg_lip)
      (fun t ht => (h1_neg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h1_neg t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
      (fun t ht => (h1 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).1)
      (fun t ht => (h2_neg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h2_neg t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
      (fun t ht => (h2 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).1)
      (by simpa using h0)
    have hres := h (show -s ∈ Icc 0 (-a) from ⟨by linarith only [hs0], by linarith only [hs.1]⟩)
    simpa [neg_neg] using hres

private lemma hasDerivAt_sub_const_shift {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {s c : ℝ}
    (hf : HasDerivAt f v (s - c)) : HasDerivAt (fun t : ℝ => f (t - c)) v s := by
  have hc := hf.scomp s ((hasDerivAt_id s).sub_const c)
  simpa [Function.comp_def, one_smul] using hc

private lemma hasDerivAt_add_const_shift {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {s c : ℝ}
    (hf : HasDerivAt f v (c + s)) : HasDerivAt (fun t : ℝ => f (c + t)) v s := by
  have hc := hf.scomp s ((hasDerivAt_id s).const_add c)
  simpa [Function.comp_def, one_smul] using hc

/-- Cover `levelSet2 g R c` by finitely many disjoint `C^2` unit-speed periodic closed curves. -/
theorem exists_levelSet_curves {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) {R c : ℝ}
    (hbd : ∀ p ∈ closedBall2 R, p.1 ^ 2 + p.2 ^ 2 = R ^ 2 → c < g p)
    (hreg : ∀ p ∈ levelSet2 g R c, fderiv ℝ g p ≠ 0) :
    ∃ (m : ℕ) (L : Fin m → ℝ) (γ : Fin m → ℝ → ℝ × ℝ),
      (∀ k, 0 < L k) ∧
      (∀ k, ContDiff ℝ 2 (γ k)) ∧
      (∀ k s, γ k (s + L k) = γ k s) ∧
      (∀ k s, γ k s ∈ levelSet2 g R c) ∧
      (∀ k s, HasDerivAt (γ k) (tangG g (γ k s)) s) ∧
      (∀ k s₁ s₂, s₁ ∈ Ico 0 (L k) → s₂ ∈ Ico 0 (L k) → γ k s₁ = γ k s₂ → s₁ = s₂) ∧
      (∀ k₁ k₂ s₁ s₂, γ k₁ s₁ = γ k₂ s₂ → k₁ = k₂) ∧
      (⋃ k : Fin m, γ k '' Ico 0 (L k)) = levelSet2 g R c := by
  have hK := isCompact_levelSet2 hg.continuous hbd
  by_cases hne_K : (levelSet2 g R c).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hne_K
    refine ⟨0, Fin.elim0, Fin.elim0, fun k => Fin.elim0 k, fun k => Fin.elim0 k,
      fun k => Fin.elim0 k, fun k => Fin.elim0 k, fun k => Fin.elim0 k, fun k => Fin.elim0 k,
      fun k₁ => Fin.elim0 k₁, by simp [hne_K]⟩
  -- Step 1: Uniform local flow time `ε₀ > 0` across compact `levelSet2 g R c`
  choose εp γp hεp_pos hγp_0 hγp_prop hγp_inj hUp_all using
    fun p : levelSet2 g R c => local_flow_from_chart hg p.2.1 p.2.2 (hreg p.1 p.2)
  choose Up hUp_open hUp_mem hUp_sub using fun p : levelSet2 g R c =>
    hUp_all p (εp p / 2) ⟨by linarith [hεp_pos p], by linarith [hεp_pos p]⟩
  obtain ⟨tc, htc⟩ := hK.elim_finite_subcover Up (fun p => hUp_open p)
    (fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hUp_mem ⟨p, hp⟩⟩)
  have htc_ne : tc.Nonempty := by
    obtain ⟨p, hp⟩ := hne_K; obtain ⟨q, hqt, _⟩ := Set.mem_iUnion₂.mp (htc hp); exact ⟨q, hqt⟩
  let ε₀ : ℝ := tc.inf' htc_ne (fun q => εp q / 2)
  let εmax : ℝ := tc.sup' htc_ne εp
  have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff htc_ne).mpr fun q _ => by linarith [hεp_pos q]
  have hεmax_pos : 0 < εmax := lt_of_lt_of_le (hεp_pos htc_ne.choose) (Finset.le_sup' εp htc_ne.choose_spec)
  -- For every `p ∈ levelSet2`, there is a local flow `σp` on `(-ε₀, ε₀)`
  have hstep : ∀ p ∈ levelSet2 g R c, ∃ σ : ℝ → ℝ × ℝ, σ 0 = p ∧
      (∀ s ∈ Ioo (-ε₀) ε₀, σ s ∈ levelSet2 g R c ∧ HasDerivAt σ (tangG g (σ s)) s ∧ ContDiffAt ℝ 2 σ s) ∧
      (∀ s₁ ∈ Ioo (-ε₀) ε₀, ∀ s₂ ∈ Ioo (-ε₀) ε₀, σ s₁ = σ s₂ → s₁ = s₂) := by
    intro p hp
    obtain ⟨q, hqt, hpU⟩ := Set.mem_iUnion₂.mp (htc hp)
    obtain ⟨s₀, hs₀, hs₀_eq⟩ := hUp_sub q ⟨hpU, hp⟩
    have hε₀_le : ε₀ ≤ εp q / 2 := Finset.inf'_le _ hqt
    refine ⟨fun t => γp q (s₀ + t), by simpa using hs₀_eq, ?_, ?_⟩
    · intro t ht
      have hst : s₀ + t ∈ Ioo (-(εp q)) (εp q) := ⟨by linarith [hs₀.1, ht.1], by linarith [hs₀.2, ht.2]⟩
      obtain ⟨h1, h2, h3⟩ := hγp_prop q (s₀ + t) hst
      have h2' : HasDerivAt (fun u => γp q (s₀ + u)) (tangG g (γp q (s₀ + t))) t := by
        simpa [Function.comp_def, one_smul] using h2.scomp t ((hasDerivAt_id t).const_add s₀)
      exact ⟨h1, h2', h3.comp t (contDiffAt_const.add contDiffAt_id)⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 := hγp_inj q (s₀ + t₁) ⟨by linarith [hs₀.1, ht₁.1], by linarith [hs₀.2, ht₁.2]⟩
        (s₀ + t₂) ⟨by linarith [hs₀.1, ht₂.1], by linarith [hs₀.2, ht₂.2]⟩ heq
      linarith
  -- Step 2: Globalize by advancing in steps of `δ := ε₀ / 2`!
  let δ : ℝ := ε₀ / 2
  have hδ_pos : 0 < δ := half_pos hε₀_pos
  have hex_nat : ∀ p ∈ levelSet2 g R c, ∀ N : ℕ, ∃ Γ : ℝ → ℝ × ℝ, Γ 0 = p ∧
      ∀ s ∈ Ioo (-(N + 1 : ℝ) * δ) ((N + 1 : ℝ) * δ),
        Γ s ∈ levelSet2 g R c ∧ HasDerivAt Γ (tangG g (Γ s)) s ∧ ContDiffAt ℝ 2 Γ s := by
    intro p hp N
    induction N with
    | zero =>
      obtain ⟨σ, h0, hpr, _⟩ := hstep p hp
      refine ⟨σ, h0, fun s hs => hpr s ⟨by dsimp [δ] at hs; linarith only [hs.1, hε₀_pos], by dsimp [δ] at hs; linarith only [hs.2, hε₀_pos]⟩⟩
    | succ N ih =>
      obtain ⟨Γ, h0, hpr⟩ := ih
      have hN_nn : 0 ≤ (N : ℝ) * δ := mul_nonneg (Nat.cast_nonneg N) hδ_pos.le
      have hN_pos : 0 < (N + 1 : ℝ) * δ := by positivity
      have hpR : Γ ((N : ℝ) * δ + δ / 2) ∈ levelSet2 g R c := (hpr _ ⟨by linarith only [hN_nn, hδ_pos], by linarith only [hδ_pos]⟩).1
      have hpL : Γ (-((N : ℝ) * δ + δ / 2)) ∈ levelSet2 g R c := (hpr _ ⟨by linarith only [hδ_pos], by linarith only [hN_nn, hδ_pos]⟩).1
      obtain ⟨σR, hσR0, hσR, _⟩ := hstep _ hpR
      obtain ⟨σL, hσL0, hσL, _⟩ := hstep _ hpL
      let cR : ℝ := (N : ℝ) * δ + δ / 2
      let cL : ℝ := -cR
      have hcR_def : cR = (N : ℝ) * δ + δ / 2 := rfl
      have hcL_def : cL = -cR := rfl
      have hδ_eq : ε₀ = 2 * δ := by dsimp [δ]; ring
      let Γ' : ℝ → ℝ × ℝ := fun s =>
        if s < -(N + 1 : ℝ) * δ + δ / 2 then σL (s - cL)
        else if (N + 1 : ℝ) * δ - δ / 2 < s then σR (s - cR)
        else Γ s
      have hagreeR : ∀ s ∈ Icc (cR - δ / 4) ((N + 1 : ℝ) * δ - δ / 4), σR (s - cR) = Γ s := by
        intro s hs
        have := flow_unique hg hbd hreg (a := -(δ / 4)) (b := δ / 4) (by linarith only [hδ_pos]) (by linarith only [hδ_pos])
          (γ₁ := fun t => σR t) (γ₂ := fun t => Γ (cR + t))
          (by rw [add_zero]; exact hσR0)
          (fun t ht => ⟨(hσR t ⟨by linarith only [ht.1, hδ_pos, hδ_eq], by linarith only [ht.2, hδ_pos, hδ_eq]⟩).1,
            (hσR t ⟨by linarith only [ht.1, hδ_pos, hδ_eq], by linarith only [ht.2, hδ_pos, hδ_eq]⟩).2.1⟩)
          (fun t ht =>
            have hpt := hpr (cR + t) ⟨by linarith only [ht.1, hN_nn, hδ_pos, hcR_def], by linarith only [ht.2, hδ_pos, hcR_def]⟩
            ⟨hpt.1, hasDerivAt_add_const_shift hpt.2.1⟩)
          (s - cR) ⟨by linarith only [hs.1], by linarith only [hs.2, hcR_def]⟩
        simpa [add_sub_cancel] using this
      have hagreeL : ∀ s ∈ Icc (-(N + 1 : ℝ) * δ + δ / 4) (cL + δ / 4), σL (s - cL) = Γ s := by
        intro s hs
        have := flow_unique hg hbd hreg (a := -(δ / 4)) (b := δ / 4) (by linarith only [hδ_pos]) (by linarith only [hδ_pos])
          (γ₁ := fun t => σL t) (γ₂ := fun t => Γ (cL + t))
          (by rw [add_zero]; exact hσL0)
          (fun t ht => ⟨(hσL t ⟨by linarith only [ht.1, hδ_pos, hδ_eq], by linarith only [ht.2, hδ_pos, hδ_eq]⟩).1,
            (hσL t ⟨by linarith only [ht.1, hδ_pos, hδ_eq], by linarith only [ht.2, hδ_pos, hδ_eq]⟩).2.1⟩)
          (fun t ht =>
            have hpt := hpr (cL + t) ⟨by linarith only [ht.1, hδ_pos, hcL_def, hcR_def], by linarith only [ht.2, hN_nn, hδ_pos, hcL_def, hcR_def]⟩
            ⟨hpt.1, hasDerivAt_add_const_shift hpt.2.1⟩)
          (s - cL) ⟨by linarith only [hs.1, hcL_def, hcR_def], by linarith only [hs.2]⟩
        simpa [add_sub_cancel] using this
      refine ⟨Γ', ?_, ?_⟩
      · dsimp only [Γ']
        rw [ite_eq_right (by linarith only [hN_nn, hδ_pos] : ¬(0 < -(N + 1 : ℝ) * δ + δ / 2)),
            ite_eq_right (by linarith only [hN_nn, hδ_pos] : ¬((N + 1 : ℝ) * δ - δ / 2 < 0)), h0]
      · intro s hs
        by_cases hL : s < cL + δ / 4
        · have hev : Γ' =ᶠ[nhds s] fun t => σL (t - cL) := by
            filter_upwards [(isOpen_Ioo (a := -((N + 1 : ℕ) + 1 : ℝ) * δ) (b := cL + δ / 4)).mem_nhds ⟨hs.1, hL⟩] with t ht
            dsimp only [Γ']; split_ifs with ha hb
            · rfl
            · exfalso; linarith only [ht.2, hb, hcL_def, hcR_def, hN_nn, hδ_pos]
            · push Not at ha; exact (hagreeL t ⟨by linarith only [ha, hδ_pos], ht.2.le⟩).symm
          have ht_in : s - cL ∈ Ioo (-ε₀) ε₀ :=
            ⟨by push_cast at hs; linarith only [hs.1, hcL_def, hcR_def, hδ_eq, hδ_pos], by linarith only [hL, hδ_eq, hδ_pos]⟩
          obtain ⟨h1, h2, h3⟩ := hσL (s - cL) ht_in
          have hd_s : HasDerivAt (fun t => σL (t - cL)) (tangG g (σL (s - cL))) s :=
            hasDerivAt_sub_const_shift h2
          have hd' : HasDerivAt Γ' (tangG g (σL (s - cL))) s := hd_s.congr_of_eventuallyEq hev
          have hcd_s : ContDiffAt ℝ 2 (fun t => σL (t - cL)) s :=
            h3.comp s (contDiffAt_id.sub contDiffAt_const)
          refine ⟨by rw [hev.eq_of_nhds]; exact h1, by rwa [hev.eq_of_nhds], hcd_s.congr_of_eventuallyEq hev⟩
        · by_cases hR : cR - δ / 4 < s
          · have hev : Γ' =ᶠ[nhds s] fun t => σR (t - cR) := by
              filter_upwards [(isOpen_Ioo (a := cR - δ / 4) (b := ((N + 1 : ℕ) + 1 : ℝ) * δ)).mem_nhds ⟨hR, hs.2⟩] with t ht
              dsimp only [Γ']; split_ifs with ha hb
              · exfalso; linarith only [ht.1, ha, hcR_def, hN_nn, hδ_pos]
              · rfl
              · push Not at hb; exact (hagreeR t ⟨ht.1.le, by linarith only [hb, hδ_pos]⟩).symm
            have ht_in : s - cR ∈ Ioo (-ε₀) ε₀ :=
              ⟨by linarith only [hR, hδ_eq, hδ_pos], by push_cast at hs; linarith only [hs.2, hcR_def, hδ_eq, hδ_pos]⟩
            obtain ⟨h1, h2, h3⟩ := hσR (s - cR) ht_in
            have hd_s : HasDerivAt (fun t => σR (t - cR)) (tangG g (σR (s - cR))) s :=
              hasDerivAt_sub_const_shift h2
            have hd' : HasDerivAt Γ' (tangG g (σR (s - cR))) s := hd_s.congr_of_eventuallyEq hev
            have hcd_s : ContDiffAt ℝ 2 (fun t => σR (t - cR)) s :=
              h3.comp s (contDiffAt_id.sub contDiffAt_const)
            refine ⟨by rw [hev.eq_of_nhds]; exact h1, by rwa [hev.eq_of_nhds], hcd_s.congr_of_eventuallyEq hev⟩
          · push Not at hL hR
            have hev : Γ' =ᶠ[nhds s] Γ := by
              filter_upwards [(isOpen_Ioo (a := cL) (b := cR)).mem_nhds
                ⟨by linarith only [hL, hδ_pos], by linarith only [hR, hδ_pos]⟩] with t ht
              dsimp only [Γ']
              rw [ite_eq_right (by linarith only [ht.1, hcL_def, hcR_def] : ¬(t < -(N + 1 : ℝ) * δ + δ / 2)),
                  ite_eq_right (by linarith only [ht.2, hcR_def] : ¬((N + 1 : ℝ) * δ - δ / 2 < t))]
            have ht_in : s ∈ Ioo (-(N + 1 : ℝ) * δ) ((N + 1 : ℝ) * δ) :=
              ⟨by linarith only [hL, hcL_def, hcR_def, hδ_pos], by linarith only [hR, hcR_def, hδ_pos]⟩
            obtain ⟨h1, h2, h3⟩ := hpr s ht_in
            have hd' : HasDerivAt Γ' (tangG g (Γ s)) s := h2.congr_of_eventuallyEq hev
            refine ⟨by rw [hev.eq_of_nhds]; exact h1, by rwa [hev.eq_of_nhds],
              h3.congr_of_eventuallyEq hev⟩
  -- Build global `flow p : ℝ → ℝ × ℝ` by choosing `N = ⌈|s| / δ⌉₊ + 1`!
  let flowOf : ∀ p ∈ levelSet2 g R c, ℝ → ℝ × ℝ := fun p hp s =>
    let N := ⌈|s| / δ⌉₊ + 1
    (hex_nat p hp N).choose s
  have hflow_congr : ∀ {x y : ℝ × ℝ} (hx : x ∈ levelSet2 g R c) (hy : y ∈ levelSet2 g R c)
      (_ : x = y) (t : ℝ), flowOf x hx t = flowOf y hy t := by
    rintro x y hx hy rfl t; rfl
  have hflow_spec : ∀ p (hp : p ∈ levelSet2 g R c),
      flowOf p hp 0 = p ∧
      ∀ s : ℝ, flowOf p hp s ∈ levelSet2 g R c ∧ HasDerivAt (flowOf p hp) (tangG g (flowOf p hp s)) s ∧
        ContDiffAt ℝ 2 (flowOf p hp) s := by
    intro p hp
    have hcons : ∀ N₁ N₂ : ℕ, N₁ ≤ N₂ → ∀ s ∈ Ioo (-(N₁ + 1 : ℝ) * δ) ((N₁ + 1 : ℝ) * δ),
        (hex_nat p hp N₁).choose s = (hex_nat p hp N₂).choose s := by
      intro N₁ N₂ hle s hs
      have h1 := (hex_nat p hp N₁).choose_spec
      have h2 := (hex_nat p hp N₂).choose_spec
      have habs : |s| < ((N₁ : ℝ) + 1) * δ := abs_lt.mpr ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
      let M := (|s| + ((N₁ : ℝ) + 1) * δ) / 2
      have hM_lt : M < ((N₁ : ℝ) + 1) * δ := by dsimp only [M]; linarith only [habs]
      have hM_nn : 0 ≤ M := by dsimp only [M]; linarith only [abs_nonneg s, habs]
      have hN_le : ((N₁ : ℝ) + 1) * δ ≤ ((N₂ : ℝ) + 1) * δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hle 1) hδ_pos.le
      have hM_le2 : M < ((N₂ : ℝ) + 1) * δ := lt_of_lt_of_le hM_lt hN_le
      exact flow_unique hg hbd hreg (a := -M) (b := M) (by linarith only [hM_nn]) hM_nn
        (h1.1.trans h2.1.symm)
        (fun t ht => ⟨(h1.2 t ⟨by linarith only [ht.1, hM_lt], by linarith only [ht.2, hM_lt]⟩).1,
          (h1.2 t ⟨by linarith only [ht.1, hM_lt], by linarith only [ht.2, hM_lt]⟩).2.1⟩)
        (fun t ht => ⟨(h2.2 t ⟨by linarith only [ht.1, hM_le2], by linarith only [ht.2, hM_le2]⟩).1,
          (h2.2 t ⟨by linarith only [ht.1, hM_le2], by linarith only [ht.2, hM_le2]⟩).2.1⟩)
        s (abs_le.mp (by dsimp only [M]; linarith only [habs]))
    refine ⟨?_, fun s => ?_⟩
    · dsimp only [flowOf]
      have h0N : ⌈|(0 : ℝ)| / δ⌉₊ + 1 = 1 := by simp
      rw [h0N]; exact (hex_nat p hp 1).choose_spec.1
    let N₀ := ⌈|s| / δ⌉₊ + 1
    have hlt : |s| < ((N₀ : ℝ) + 1) * δ := by
      have h1 : |s| / δ ≤ (⌈|s| / δ⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : |s| ≤ (⌈|s| / δ⌉₊ : ℝ) * δ := (div_le_iff₀ hδ_pos).mp h1
      dsimp only [N₀]; push_cast; linarith only [h2, hδ_pos]
    have hs_in0 : s ∈ Ioo (-((N₀ : ℝ) + 1) * δ) (((N₀ : ℝ) + 1) * δ) :=
      ⟨by linarith only [(abs_lt.mp hlt).1], by linarith only [(abs_lt.mp hlt).2]⟩
    have hev : flowOf p hp =ᶠ[nhds s] (hex_nat p hp N₀).choose := by
      filter_upwards [(isOpen_Ioo (a := -((N₀ : ℝ) + 1) * δ) (b := ((N₀ : ℝ) + 1) * δ)).mem_nhds hs_in0] with t ht
      have hNt : ⌈|t| / δ⌉₊ + 1 ≤ max (⌈|t| / δ⌉₊ + 1) N₀ := le_max_left _ _
      have hN0 : N₀ ≤ max (⌈|t| / δ⌉₊ + 1) N₀ := le_max_right _ _
      have ht_in1 : t ∈ Ioo (-((⌈|t| / δ⌉₊ + 1 : ℕ) + 1 : ℝ) * δ) (((⌈|t| / δ⌉₊ + 1 : ℕ) + 1 : ℝ) * δ) := by
        have h1 : |t| ≤ (⌈|t| / δ⌉₊ : ℝ) * δ := (div_le_iff₀ hδ_pos).mp (Nat.le_ceil _)
        have h2 : |t| < ((⌈|t| / δ⌉₊ + 1 : ℕ) + 1 : ℝ) * δ := by push_cast; linarith only [h1, hδ_pos]
        exact ⟨by linarith only [(abs_lt.mp h2).1], by linarith only [(abs_lt.mp h2).2]⟩
      exact (hcons _ _ hNt t ht_in1).trans (hcons _ _ hN0 t ht).symm
    obtain ⟨h1, h2, h3⟩ := (hex_nat p hp N₀).choose_spec.2 s hs_in0
    exact ⟨by rw [hev.eq_of_nhds]; exact h1,
      h2.congr_of_eventuallyEq hev |> fun hh => by rwa [hev.eq_of_nhds],
      h3.congr_of_eventuallyEq hev⟩
  -- Semigroup property from `flow_unique`
  have hsemigroup : ∀ p (hp : p ∈ levelSet2 g R c) (s t : ℝ),
      flowOf p hp (s + t) = flowOf (flowOf p hp s) ((hflow_spec p hp).2 s).1 t := by
    intro p hp s t
    let q := flowOf p hp s
    have hq := ((hflow_spec p hp).2 s).1
    exact flow_unique hg hbd hreg (a := min t 0) (b := max t 0) (min_le_right _ _) (le_max_right _ _)
      (by simp [q, (hflow_spec q hq).1])
      (fun u _ => ⟨((hflow_spec p hp).2 (s + u)).1, hasDerivAt_add_const_shift ((hflow_spec p hp).2 (s + u)).2.1⟩)
      (fun u _ => ⟨((hflow_spec q hq).2 u).1, ((hflow_spec q hq).2 u).2.1⟩)
      t ⟨min_le_left _ _, le_max_left _ _⟩
  -- Step 3: Every orbit is periodic with minimal period `L_p ≥ ε₀`!
  have horbit_per : ∀ p (hp : p ∈ levelSet2 g R c), ∃ Lp : ℝ, ε₀ ≤ Lp ∧
      (∀ s, flowOf p hp (s + Lp) = flowOf p hp s) ∧
      (∀ s₁ s₂, s₁ ∈ Ico 0 Lp → s₂ ∈ Ico 0 Lp → flowOf p hp s₁ = flowOf p hp s₂ → s₁ = s₂) := by
    intro p hp
    let T : ℝ := 2 * εmax
    have hT_pos : 0 < T := by positivity
    -- Pigeonhole on `tc.card + 1` points into `tc`!
    let idx : Fin (tc.card + 1) → tc := fun k => by
      have hk := ((hflow_spec p hp).2 ((k : ℝ) * T)).1
      have hmem := Set.mem_iUnion₂.mp (htc hk)
      exact ⟨hmem.choose, hmem.choose_spec.1⟩
    have hcard : Fintype.card tc < Fintype.card (Fin (tc.card + 1)) := by
      simp [Fintype.card_coe]
    obtain ⟨k₁, k₂, hne_k, heq_idx⟩ := Fintype.exists_ne_map_eq_of_card_lt idx hcard
    wlog hlt_k : k₁ < k₂ generalizing k₁ k₂
    · exact this k₂ k₁ hne_k.symm heq_idx.symm (lt_of_le_of_ne (le_of_not_gt hlt_k) hne_k.symm)
    let q : levelSet2 g R c := (idx k₁).1
    have hq_mem : q ∈ tc := (idx k₁).2
    have hk1_U : flowOf p hp ((k₁ : ℝ) * T) ∈ Up q := by
      have hk := ((hflow_spec p hp).2 ((k₁ : ℝ) * T)).1
      exact (Set.mem_iUnion₂.mp (htc hk)).choose_spec.2
    have hk2_U : flowOf p hp ((k₂ : ℝ) * T) ∈ Up q := by
      have hk := ((hflow_spec p hp).2 ((k₂ : ℝ) * T)).1
      have hch := (Set.mem_iUnion₂.mp (htc hk)).choose_spec.2
      have heq_q : (Set.mem_iUnion₂.mp (htc hk)).choose = q := congr_arg Subtype.val heq_idx.symm
      rwa [heq_q] at hch
    obtain ⟨s₁, hs₁, hs₁_eq⟩ := hUp_sub q ⟨hk1_U, ((hflow_spec p hp).2 _).1⟩
    obtain ⟨s₂, hs₂, hs₂_eq⟩ := hUp_sub q ⟨hk2_U, ((hflow_spec p hp).2 _).1⟩
    have hmatch : ∀ (k : ℕ) (sk : ℝ), sk ∈ Ioo (-(εp q / 2)) (εp q / 2) →
        γp q sk = flowOf p hp ((k : ℝ) * T) →
        ∀ t ∈ Icc (-(εp q / 2)) (εp q / 2), flowOf p hp ((k : ℝ) * T + t) = γp q (sk + t) := by
      intro k sk hsk heq t ht
      exact flow_unique hg hbd hreg (a := -(εp q / 2)) (b := εp q / 2) (by linarith [hεp_pos q]) (by linarith [hεp_pos q])
        (by simpa using heq.symm)
        (fun u _ => ⟨((hflow_spec p hp).2 ((k : ℝ) * T + u)).1,
          hasDerivAt_add_const_shift ((hflow_spec p hp).2 ((k : ℝ) * T + u)).2.1⟩)
        (fun u hu => ⟨(hγp_prop q (sk + u) ⟨by linarith [hsk.1, hu.1], by linarith [hsk.2, hu.2]⟩).1,
          hasDerivAt_add_const_shift (hγp_prop q (sk + u) ⟨by linarith [hsk.1, hu.1], by linarith [hsk.2, hu.2]⟩).2.1⟩)
        t ht
    have heq_ret : flowOf p hp ((k₂ : ℝ) * T + (s₁ - s₂)) = flowOf p hp ((k₁ : ℝ) * T) := by
      have h1 := hmatch k₁ s₁ hs₁ hs₁_eq (-s₁) ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩
      have h2 := hmatch k₂ s₂ hs₂ hs₂_eq (-s₂) ⟨by linarith [hs₂.2], by linarith [hs₂.1]⟩
      simp only [add_neg_cancel] at h1 h2
      have heq_q' : flowOf p hp ((k₂ : ℝ) * T - s₂) = flowOf p hp ((k₁ : ℝ) * T - s₁) := by
        rw [show (k₂ : ℝ) * T - s₂ = (k₂ : ℝ) * T + -s₂ by ring, h2,
            show (k₁ : ℝ) * T - s₁ = (k₁ : ℝ) * T + -s₁ by ring, h1]
      have hsh := hsemigroup p hp ((k₂ : ℝ) * T - s₂) s₁
      rw [show (k₂ : ℝ) * T - s₂ + s₁ = (k₂ : ℝ) * T + (s₁ - s₂) by ring,
          hflow_congr (((hflow_spec p hp).2 _).1) (((hflow_spec p hp).2 _).1) heq_q' s₁,
          ← hsemigroup p hp ((k₁ : ℝ) * T - s₁) s₁, sub_add_cancel] at hsh
      exact hsh
    let P_pos : ℝ := ((k₂ : ℝ) - (k₁ : ℝ)) * T + (s₁ - s₂)
    have hP_pos : 0 < P_pos := by
      have hk_diff : (1 : ℝ) ≤ (k₂ : ℝ) - (k₁ : ℝ) := by
        have hlt_n : k₁.1 + 1 ≤ k₂.1 := hlt_k
        have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt_n
        linarith
      have hε_le : εp q ≤ εmax := Finset.le_sup' εp hq_mem
      dsimp [P_pos, T]; nlinarith [hs₁.1, hs₂.2, hεmax_pos]
    have hper_P : flowOf p hp P_pos = p := by
      have h2 : (k₁ : ℝ) * T + P_pos = (k₂ : ℝ) * T + (s₁ - s₂) := by dsimp [P_pos]; ring
      have hcancel : ∀ x y : ℝ, flowOf p hp (x + y) = flowOf p hp x → flowOf p hp y = p := by
        intro x y hxy
        have hm := hsemigroup p hp (x + y) (-x)
        rw [hflow_congr (((hflow_spec p hp).2 _).1) (((hflow_spec p hp).2 _).1) hxy (-x),
            ← hsemigroup p hp x (-x), add_neg_cancel, (hflow_spec p hp).1] at hm
        rw [show x + y + -x = y by ring] at hm
        exact hm
      exact hcancel ((k₁ : ℝ) * T) P_pos (by rw [h2, heq_ret])
    -- Minimal positive period `Lp = sInf S`
    let S : Set ℝ := {L | 0 < L ∧ flowOf p hp L = p}
    have hS_ne : S.Nonempty := ⟨P_pos, hP_pos, hper_P⟩
    have hmin_lb : ∀ L ∈ S, ε₀ ≤ L := by
      intro L ⟨hLp, hLeq⟩
      by_contra hlt; push Not at hlt
      obtain ⟨σ, hσ0, hσp, hσi⟩ := hstep p hp
      have heq_σ : ∀ t ∈ Icc 0 L, flowOf p hp t = σ t :=
        flow_unique hg hbd hreg le_rfl hLp.le ((hflow_spec p hp).1.trans hσ0.symm)
          (fun u _ => ⟨((hflow_spec p hp).2 u).1, ((hflow_spec p hp).2 u).2.1⟩)
          (fun u hu => ⟨(hσp u ⟨by linarith [hu.1], by linarith [hu.2]⟩).1,
            (hσp u ⟨by linarith [hu.1], by linarith [hu.2]⟩).2.1⟩)
      have := hσi L ⟨by linarith, hlt⟩ 0 ⟨by linarith, hε₀_pos⟩ (by rw [← heq_σ L ⟨hLp.le, le_rfl⟩, hLeq, hσ0])
      linarith
    let Lp := sInf S
    have hLp_ge : ε₀ ≤ Lp := le_csInf hS_ne hmin_lb
    have hLp_eq : flowOf p hp Lp = p := by
      have hcl : Lp ∈ closure S := csInf_mem_closure hS_ne ⟨0, fun (x : ℝ) (hx : x ∈ S) => hx.1.le⟩
      have hcont : Continuous (flowOf p hp) := continuous_iff_continuousAt.mpr fun s => ((hflow_spec p hp).2 s).2.1.continuousAt
      exact (isClosed_eq hcont continuous_const).closure_subset_iff.mpr (fun (x : ℝ) (hx : x ∈ S) => hx.2) hcl
    refine ⟨Lp, hLp_ge, ?_, ?_⟩
    · intro s; rw [add_comm s Lp, hsemigroup p hp Lp s, hflow_congr (((hflow_spec p hp).2 Lp).1) hp hLp_eq s]
    · intro s₁ s₂ hs₁ hs₂ heq
      by_contra hne
      wlog hlt : s₁ < s₂ generalizing s₁ s₂
      · exact this s₂ s₁ hs₂ hs₁ heq.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
      have hdiff_eq : flowOf p hp (s₂ - s₁) = p := by
        have hm := hsemigroup p hp (s₁ + (s₂ - s₁)) (-s₁)
        rw [add_sub_cancel] at hm
        rw [hflow_congr (((hflow_spec p hp).2 s₂).1) (((hflow_spec p hp).2 s₁).1) heq.symm (-s₁),
            ← hsemigroup p hp s₁ (-s₁), add_neg_cancel, (hflow_spec p hp).1] at hm
        rw [show s₂ + -s₁ = s₂ - s₁ by ring] at hm
        exact hm
      have : Lp ≤ s₂ - s₁ := csInf_le ⟨0, fun (x : ℝ) (hx : x ∈ S) => hx.1.le⟩ ⟨by linarith, hdiff_eq⟩
      linarith [hs₁.1, hs₂.2]
  -- Step 4: Cover `levelSet2 g R c` by finitely many open orbits!
  let orb : levelSet2 g R c → Set (ℝ × ℝ) := fun p => Set.range (flowOf p.1 p.2)
  have horb_open : ∀ p : levelSet2 g R c, ∃ O : Set (ℝ × ℝ), IsOpen O ∧ O ∩ levelSet2 g R c = orb p := by
    intro p
    have hloc_o : ∀ x ∈ orb p, ∃ U : Set (ℝ × ℝ), IsOpen U ∧ x ∈ U ∧ U ∩ levelSet2 g R c ⊆ orb p := by
      rintro x ⟨s, rfl⟩
      have hx : flowOf p.1 p.2 s ∈ levelSet2 g R c := ((hflow_spec p.1 p.2).2 s).1
      obtain ⟨q, hqt, hxU⟩ := Set.mem_iUnion₂.mp (htc hx)
      obtain ⟨s₀, hs₀, hs₀_eq⟩ := hUp_sub q ⟨hxU, hx⟩
      refine ⟨Up q, hUp_open q, hxU, ?_⟩
      rintro y ⟨hyU, hyK⟩
      obtain ⟨t, ht, ht_eq⟩ := hUp_sub q ⟨hyU, hyK⟩
      refine ⟨s + (t - s₀), ?_⟩
      have hagree := flow_unique hg hbd hreg (a := -(εp q / 2)) (b := εp q / 2)
        (by linarith [hεp_pos q]) (by linarith [hεp_pos q])
        (γ₁ := fun u => flowOf p.1 p.2 (s - s₀ + u)) (γ₂ := fun u => γp q u)
        (by
          have := flow_unique hg hbd hreg (a := min (-s₀) 0) (b := max (-s₀) 0) (min_le_right _ _) (le_max_right _ _)
            (γ₁ := fun u => flowOf p.1 p.2 (s + u)) (γ₂ := fun u => γp q (s₀ + u))
            (by simpa using hs₀_eq.symm)
            (fun u _ => ⟨((hflow_spec p.1 p.2).2 (s + u)).1,
              hasDerivAt_add_const_shift ((hflow_spec p.1 p.2).2 (s + u)).2.1⟩)
            (fun u hu =>
              have hu_in : s₀ + u ∈ Ioo (-(εp q)) (εp q) :=
                ⟨by linarith only [hs₀.1, hu.1, min_le_left (-s₀) 0, min_le_right (-s₀) 0, le_min (by linarith only [hs₀.2] : -(εp q / 2) ≤ -s₀) (by linarith only [hεp_pos q] : -(εp q / 2) ≤ 0), hεp_pos q],
                 by linarith only [hs₀.2, hu.2, max_le (by linarith only [hs₀.1] : -s₀ ≤ εp q / 2) (by linarith only [hεp_pos q] : 0 ≤ εp q / 2), hεp_pos q]⟩
              ⟨(hγp_prop q (s₀ + u) hu_in).1, hasDerivAt_add_const_shift (hγp_prop q (s₀ + u) hu_in).2.1⟩)
            (-s₀) ⟨min_le_left _ _, le_max_left _ _⟩
          simpa [sub_eq_add_neg] using this)
        (fun u _ => ⟨((hflow_spec p.1 p.2).2 (s - s₀ + u)).1,
          hasDerivAt_add_const_shift ((hflow_spec p.1 p.2).2 (s - s₀ + u)).2.1⟩)
        (fun u hu => ⟨(hγp_prop q u ⟨by linarith only [hu.1, hεp_pos q], by linarith only [hu.2, hεp_pos q]⟩).1,
          (hγp_prop q u ⟨by linarith only [hu.1, hεp_pos q], by linarith only [hu.2, hεp_pos q]⟩).2.1⟩)
        t ⟨ht.1.le, ht.2.le⟩
      rw [show s + (t - s₀) = s - s₀ + t by ring, hagree, ht_eq]
    choose U hUo hUm hUs using fun x : orb p => hloc_o x.1 x.2
    refine ⟨⋃ x : orb p, U x, isOpen_iUnion hUo, ?_⟩
    ext y; constructor
    · rintro ⟨hyU, hyK⟩; obtain ⟨x, hxU⟩ := Set.mem_iUnion.mp hyU; exact hUs x ⟨hxU, hyK⟩
    · intro hy; refine ⟨Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hUm ⟨y, hy⟩⟩, ?_⟩
      obtain ⟨s, rfl⟩ := hy; exact ((hflow_spec p.1 p.2).2 s).1
  choose Op hOp_open hOp_eq using horb_open
  obtain ⟨tf, htf⟩ := hK.elim_finite_subcover Op hOp_open
    (fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, by
      have : p ∈ orb ⟨p, hp⟩ := ⟨0, (hflow_spec p hp).1⟩
      rw [← hOp_eq ⟨p, hp⟩] at this; exact this.1⟩)
  -- Deduplicate orbits to make them pairwise disjoint!
  let orbEq : levelSet2 g R c → levelSet2 g R c → Prop := fun p q => orb p = orb q
  have horb_disj_or_eq : ∀ p q : levelSet2 g R c, orb p = orb q ∨ Disjoint (orb p) (orb q) := by
    intro p q; by_cases h : (orb p ∩ orb q).Nonempty
    · left; obtain ⟨x, ⟨s, hs⟩, ⟨t, ht⟩⟩ := h
      ext y; constructor
      · rintro ⟨u, rfl⟩
        refine ⟨t + (u - s), ?_⟩
        rw [hsemigroup q.1 q.2 t (u - s),
            hflow_congr (((hflow_spec q.1 q.2).2 t).1) (((hflow_spec p.1 p.2).2 s).1) (ht.trans hs.symm) (u - s),
            ← hsemigroup p.1 p.2 s (u - s), add_sub_cancel]
      · rintro ⟨u, rfl⟩
        refine ⟨s + (u - t), ?_⟩
        rw [hsemigroup p.1 p.2 s (u - t),
            hflow_congr (((hflow_spec p.1 p.2).2 s).1) (((hflow_spec q.1 q.2).2 t).1) (hs.trans ht.symm) (u - t),
            ← hsemigroup q.1 q.2 t (u - t), add_sub_cancel]
    · right; exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h)
  -- Pick one representative per distinct orbit in `tf`
  let orbitsFin : Finset (Set (ℝ × ℝ)) := tf.image orb
  let m := orbitsFin.card
  let e := orbitsFin.equivFin
  have hrep : ∀ k : Fin m, ∃ p : levelSet2 g R c, orb p = (e.symm k).1 := fun k => by
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (e.symm k).2; exact ⟨p, hp⟩
  choose rep hrep_eq using hrep
  choose L hL_ge hL_per hL_inj using fun k : Fin m => horbit_per (rep k).1 (rep k).2
  let γ : Fin m → ℝ → ℝ × ℝ := fun k => flowOf (rep k).1 (rep k).2
  refine ⟨m, L, γ, fun k => lt_of_lt_of_le hε₀_pos (hL_ge k),
    fun k => contDiff_iff_contDiffAt.mpr fun s => ((hflow_spec (rep k).1 (rep k).2).2 s).2.2,
    hL_per, fun k s => ((hflow_spec (rep k).1 (rep k).2).2 s).1,
    fun k s => ((hflow_spec (rep k).1 (rep k).2).2 s).2.1,
    hL_inj, ?_, ?_⟩
  · intro k₁ k₂ s₁ s₂ heq
    have hnd : ¬Disjoint (orb (rep k₁)) (orb (rep k₂)) :=
      Set.not_disjoint_iff.mpr ⟨γ k₁ s₁, ⟨s₁, rfl⟩, ⟨s₂, heq.symm⟩⟩
    have horb_e := (horb_disj_or_eq (rep k₁) (rep k₂)).resolve_right hnd
    rw [hrep_eq k₁, hrep_eq k₂] at horb_e
    exact e.symm.injective (Subtype.ext horb_e)
  · ext x; constructor
    · intro hx; obtain ⟨k, s, _, rfl⟩ := Set.mem_iUnion.mp hx
      exact ((hflow_spec (rep k).1 (rep k).2).2 s).1
    · intro hx
      obtain ⟨p, hpt, hxO⟩ := Set.mem_iUnion₂.mp (htf hx)
      have hx_orb : x ∈ orb p := by rw [← hOp_eq p]; exact ⟨hxO, hx⟩
      let k := e ⟨orb p, Finset.mem_image_of_mem orb hpt⟩
      have hx_rep : x ∈ orb (rep k) := by rw [hrep_eq k]; simpa [k] using hx_orb
      obtain ⟨s, rfl⟩ := hx_rep
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      let r : ℝ := s - ⌊s / L k⌋ * L k
      have hLk : 0 < L k := lt_of_lt_of_le hε₀_pos (hL_ge k)
      have hr_mem : r ∈ Ico 0 (L k) :=
        ⟨by have := Int.floor_le (s / L k); nlinarith [(le_div_iff₀ hLk).mp this],
         by have := Int.lt_floor_add_one (s / L k); nlinarith [(div_lt_iff₀ hLk).mp this]⟩
      have hper_z : ∀ z : ℤ, ∀ t : ℝ, γ k (t + (z : ℝ) * L k) = γ k t := fun z => by
        induction z using Int.induction_on with
        | zero => intro t; simp
        | succ n ih =>
          intro t; push_cast
          rw [show t + ((n : ℝ) + 1) * L k = (t + (n : ℝ) * L k) + L k by ring]
          exact (hL_per k (t + (n : ℝ) * L k)).trans (ih t)
        | pred n ih =>
          intro t; push_cast
          have hp := hL_per k (t + (-(n : ℝ) - 1) * L k)
          rw [show t + (-(n : ℝ) - 1) * L k + L k = t + -(n : ℝ) * L k by ring] at hp
          exact hp.symm.trans (ih t)
      exact ⟨r, hr_mem, by have := hper_z ⌊s / L k⌋ r; simpa [r] using this.symm⟩

end GeoSmoothTypeOne
