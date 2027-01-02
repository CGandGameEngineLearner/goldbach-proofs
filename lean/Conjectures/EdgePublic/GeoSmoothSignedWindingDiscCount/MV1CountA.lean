import Mathlib
import Conjectures.EdgePublic.GeoSmoothSignedWindingDiscCount.MV1NoArc
import Conjectures.EdgePublic.GeoSmoothSignedWindingDiscCount.MV1Branch
import Conjectures.EdgePublic.GeoSmoothSignedWindingDiscCount.MV1Boot

open MeasureTheory Filter Topology Real
open scoped ContDiff BigOperators

namespace GeoMV1

open GeoFreeBdy

private lemma mv1_iterD_dy_eq (p q : ℕ) (f : ℂ → ℝ) :
    iterD p q (dy f) = iterD p (q + 1) f := by
  induction p generalizing q with
  | zero =>
    induction q with
    | zero => rfl
    | succ q ih => exact congrArg dy ih
  | succ p ih => exact congrArg dx (ih q)

private lemma mv1_iterD_zero_fn (p q : ℕ) :
    iterD p q (fun _ => (0 : ℝ)) = fun _ => 0 := by
  induction p generalizing q with
  | zero =>
    induction q with
    | zero => rfl
    | succ q ih =>
      funext z; change dy (iterD 0 q (fun _ => (0 : ℝ))) z = 0
      rw [ih]; unfold dy; simp
  | succ p ih =>
    funext z; change dx (iterD p q (fun _ => (0 : ℝ))) z = 0
    rw [ih]; unfold dx; simp

private lemma mv1_iterD_sum {ι : Type*} (s : Finset ι) (p q : ℕ) (f : ι → ℂ → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ sm (f i)) (z : ℂ) :
    iterD p q (fun w => ∑ i ∈ s, f i w) z = ∑ i ∈ s, iterD p q (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using congrFun (mv1_iterD_zero_fn p q) z
  | @insert a t hat ih =>
    have ha : ContDiff ℝ sm (f a) := hf a (Finset.mem_insert_self a t)
    have ht : ContDiff ℝ sm (fun w => ∑ i ∈ t, f i w) :=
      ContDiff.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun w => ∑ i ∈ insert a t, f i w) = fun w => f a w + ∑ i ∈ t, f i w :=
      funext fun w => Finset.sum_insert hat
    rw [heq, congrFun (iterD_add p q ha ht) z, Finset.sum_insert hat,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma mv1_tendsto_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma mv1_tendsto_prod {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n => ∏ i ∈ s, f i n) atTop (𝓝 (∏ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a t hat ih =>
    simp_rw [Finset.prod_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### `MV3`: Simplex-operator `C^j` bounds and interpolant coefficient convergence -/

lemma simpOpAxis_abs_le (j : ℕ) {g : ℂ → ℝ} (hg : ContDiff ℝ sm g)
    {r M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ p q : ℕ, p + q = j → ∀ w ∈ Metric.closedBall (0 : ℂ) r, |iterD p q g w| ≤ M)
    (z : Fin (j + 1) → ℂ) (hz : ∀ i, z i ∈ Metric.closedBall (0 : ℂ) r)
    (s : Fin j → Bool) :
    |simpOpAxis j g z s| ≤ M := by
  induction j generalizing g with
  | zero =>
    unfold simpOpAxis
    simpa [iterD] using hbd 0 0 rfl (z 0) (hz 0)
  | succ j ih =>
    unfold simpOpAxis
    have hcd : ContDiff ℝ sm (if s (Fin.last j) then dy g else dx g) := by
      split_ifs; exact contDiff_dy hg; exact contDiff_dx hg
    have hbd' : ∀ p q : ℕ, p + q = j → ∀ w ∈ Metric.closedBall (0 : ℂ) r,
        |iterD p q (if s (Fin.last j) then dy g else dx g) w| ≤ M := fun p q hpq w hw => by
      split_ifs
      · rw [mv1_iterD_dy_eq p q g]
        exact hbd p (q + 1) (by omega) w hw
      · rw [← iterD_dx_comm p q hg]
        exact hbd (p + 1) q (by omega) w hw
    have hpt : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        ‖t ^ j * simpOpAxis j (if s (Fin.last j) then dy g else dx g)
          (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ) (fun i => s i.castSucc)‖ ≤ M := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have ht_pow : t ^ j ≤ 1 := pow_le_one₀ ht.1 ht.2
      have hconv : ∀ i : Fin (j + 1),
          (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ ∈ Metric.closedBall (0 : ℂ) r := fun i => by
        rw [Metric.mem_closedBall, dist_zero_right]
        have h0 : ‖z 0‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz 0
        have hi : ‖z i.succ‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz i.succ
        calc ‖(1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ‖
            ≤ ‖(1 - (t : ℂ)) * z 0‖ + ‖(t : ℂ) * z i.succ‖ := norm_add_le _ _
          _ = (1 - t) * ‖z 0‖ + t * ‖z i.succ‖ := by
              rw [norm_mul, norm_mul, show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
                Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
          _ ≤ (1 - t) * r + t * r := by nlinarith [ht.1, ht.2]
          _ = r := by ring
      have hsub := ih hcd hbd' _ hconv (fun i => s i.castSucc)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht.1 j)]
      calc t ^ j * |simpOpAxis j _ _ _| ≤ 1 * M :=
            mul_le_mul ht_pow hsub (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    rw [← Real.norm_eq_abs]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => hpt t (Set.uIoc_subset_uIcc ht))
    simpa using this

lemma simpOpAxis_linear (j : ℕ) {f g : ℂ → ℝ} (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g)
    (a b : ℝ) (z : Fin (j + 1) → ℂ) (s : Fin j → Bool) :
    simpOpAxis j (fun w => a * f w + b * g w) z s =
      a * simpOpAxis j f z s + b * simpOpAxis j g z s := by
  induction j generalizing f g with
  | zero => simp [simpOpAxis]
  | succ j ih =>
    unfold simpOpAxis
    have hdf : ContDiff ℝ sm (if s (Fin.last j) then dy f else dx f) := by
      split_ifs; exact contDiff_dy hf; exact contDiff_dx hf
    have hdg : ContDiff ℝ sm (if s (Fin.last j) then dy g else dx g) := by
      split_ifs; exact contDiff_dy hg; exact contDiff_dx hg
    have hd_lin : (if s (Fin.last j) then dy (fun w => a * f w + b * g w) else dx (fun w => a * f w + b * g w)) =
        fun w => a * (if s (Fin.last j) then dy f else dx f) w + b * (if s (Fin.last j) then dy g else dx g) w := by
      funext w; split_ifs
      · rw [dy_add (contDiff_const.mul hf) (contDiff_const.mul hg) w, dy_const_mul a hf w, dy_const_mul b hg w]
      · rw [dx_add (contDiff_const.mul hf) (contDiff_const.mul hg) w, dx_const_mul a hf w, dx_const_mul b hg w]
    simp_rw [hd_lin, ih hdf hdg, mul_add, mul_left_comm (_ ^ j)]
    have hci : ∀ (h : ℂ → ℝ), ContDiff ℝ sm h →
        IntervalIntegrable (fun t : ℝ => t ^ j *
          simpOpAxis j h (fun i => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ) (fun i => s i.castSucc)) volume 0 1 :=
      fun h hh => by
        refine (Continuous.intervalIntegrable ?_ 0 1)
        have hmap : Continuous (fun t : ℝ => fun i : Fin (j + 1) => (1 - (t : ℂ)) * z 0 + (t : ℂ) * z i.succ) :=
          continuous_pi fun i => ((continuous_const.sub Complex.continuous_ofReal).mul continuous_const).add
            (Complex.continuous_ofReal.mul continuous_const)
        exact (continuous_pow j).mul ((simpOpAxis_cont j hh _).comp hmap)
    rw [intervalIntegral.integral_add ((hci _ hdf).const_mul a) ((hci _ hdg).const_mul b),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

lemma simpOpAxis_tendsto {j : ℕ} {f : ℕ → ℂ → ℝ} {f₀ : ℂ → ℝ}
    (hf : ∀ n, ContDiff ℝ sm (f n)) (hf₀ : ContDiff ℝ sm f₀)
    (hconv : ∀ p q : ℕ, p + q ≤ j → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∀ w ∈ Metric.closedBall (0 : ℂ) 1, |iterD p q (f n) w - iterD p q f₀ w| ≤ ε)
    {z : ℕ → Fin (j + 1) → ℂ} (hz : ∀ i, Tendsto (fun n => z n i) atTop (𝓝 0))
    (s : Fin j → Bool) :
    Tendsto (fun n => simpOpAxis j (f n) (z n) s) atTop (𝓝 (simpOpAxis j f₀ (fun _ => 0) s)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hcont := simpOpAxis_cont j hf₀ s
  have hz_all : Tendsto z atTop (𝓝 (fun _ => (0 : ℂ))) := tendsto_pi_nhds.mpr hz
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp (hcont.tendsto _ |>.comp hz_all) (ε / 2) (half_pos hε)
  have hbd_ev : ∀ p q : ℕ, ∃ N : ℕ, p + q = j → ∀ n ≥ N, ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      |iterD p q (fun y => f n y - f₀ y) w| ≤ ε / 2 := fun p q => by
    by_cases hpq : p + q = j
    · obtain ⟨N, hN⟩ := hconv p q hpq.le (ε / 2) (half_pos hε)
      exact ⟨N, fun _ n hn w hw => by rw [congrFun (iterD_sub p q (hf n) hf₀) w]; exact hN n hn w hw⟩
    · exact ⟨0, fun h => absurd h hpq⟩
  choose Np hNp using hbd_ev
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp
    (eventually_all.mpr fun i : Fin (j + 1) =>
      (hz i).eventually (Metric.closedBall_mem_nhds (0 : ℂ) one_pos))
  let Nmax := max (max N1 N2)
    (Finset.sup (Finset.range (j + 1) ×ˢ Finset.range (j + 1)) fun pq => Np pq.1 pq.2)
  refine ⟨Nmax, fun n hn => ?_⟩
  have h1 := hN1 n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
  have hz_b : ∀ i, z n i ∈ Metric.closedBall (0 : ℂ) 1 :=
    hN2 n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  have hsub_eq : simpOpAxis j (f n) (z n) s - simpOpAxis j f₀ (z n) s =
      simpOpAxis j (fun y => f n y - f₀ y) (z n) s := by
    have := simpOpAxis_linear j (hf n) hf₀ 1 (-1) (z n) s
    simpa [sub_eq_add_neg] using this.symm
  have h2 : |simpOpAxis j (f n) (z n) s - simpOpAxis j f₀ (z n) s| ≤ ε / 2 := by
    rw [hsub_eq]
    refine simpOpAxis_abs_le j ((hf n).sub hf₀) (half_pos hε).le (fun p q hpq w hw => ?_) (z n) hz_b s
    have hmem : (p, q) ∈ Finset.range (j + 1) ×ˢ Finset.range (j + 1) :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    have hleN : Np p q ≤ n := le_trans (Finset.le_sup (f := fun pq : ℕ × ℕ => Np pq.1 pq.2) hmem)
      (le_trans (le_max_right _ _) hn)
    exact hNp p q hpq n hleN w hw
  rw [Real.dist_eq] at h1 ⊢
  rw [Function.comp_apply] at h1
  calc |simpOpAxis j (f n) (z n) s - simpOpAxis j f₀ (fun _ => 0) s|
      ≤ |simpOpAxis j (f n) (z n) s - simpOpAxis j f₀ (z n) s| +
        |simpOpAxis j f₀ (z n) s - simpOpAxis j f₀ (fun _ => 0) s| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- Coefficients of `∏_{i : Fin j} ((if s i then w.im else w.re) - (if s i then (a i).im else (a i).re))`
    inside `PolyIdx N → ℝ` (for `j < N`). -/
private noncomputable def linProdCoeffs {N : ℕ} (j : ℕ) (hj : j < N)
    (s : Fin j → Bool) (a : Fin j → ℂ) : PolyIdx N → ℝ :=
  fun idx =>
    ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin j) =>
        (S.filter fun i => !s i).card = idx.val.1.val ∧
        (S.filter fun i => s i).card = idx.val.2.val),
      ∏ i ∈ (Finset.univ \ S), -(if s i then (a i).im else (a i).re)

lemma evalPoly2D_linProdCoeffs {N : ℕ} (j : ℕ) (hj : j < N)
    (s : Fin j → Bool) (a : Fin j → ℂ) (w : ℂ) :
    evalPoly2D (linProdCoeffs j hj s a) w =
      ∏ i : Fin j, ((if s i then w.im else w.re) - (if s i then (a i).im else (a i).re)) := by
  have hexp : ∏ i : Fin j, ((if s i then w.im else w.re) - (if s i then (a i).im else (a i).re)) =
      ∑ S ∈ (Finset.univ : Finset (Fin j)).powerset,
        (∏ i ∈ S, (if s i then w.im else w.re)) *
        (∏ i ∈ Finset.univ \ S, -(if s i then (a i).im else (a i).re)) := by
    rw [show (∏ i : Fin j, ((if s i then w.im else w.re) - (if s i then (a i).im else (a i).re))) =
      ∏ i : Fin j, ((if s i then w.im else w.re) + -(if s i then (a i).im else (a i).re)) from
      Finset.prod_congr rfl fun _ _ => by ring, Finset.prod_add]
  rw [hexp]; unfold evalPoly2D linProdCoeffs
  simp_rw [Finset.sum_mul]
  rw [show (∑ idx : PolyIdx N, ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin j) =>
        (S.filter fun i => !s i).card = idx.val.1.val ∧ (S.filter fun i => s i).card = idx.val.2.val),
        (∏ i ∈ Finset.univ \ S, -(if s i then (a i).im else (a i).re)) * w.re ^ idx.val.1.val * w.im ^ idx.val.2.val) =
      ∑ S ∈ (Finset.univ : Finset (Fin j)).powerset,
        (∏ i ∈ Finset.univ \ S, -(if s i then (a i).im else (a i).re)) *
        w.re ^ (S.filter fun i => !s i).card * w.im ^ (S.filter fun i => s i).card by
    have hmem : ∀ S ∈ (Finset.univ : Finset (Fin j)).powerset,
        ∃! idx : PolyIdx N,
          (S.filter fun i => !s i).card = idx.val.1.val ∧
          (S.filter fun i => s i).card = idx.val.2.val := fun S _ => by
      have hp : (S.filter fun i => !s i).card ≤ S.card := Finset.card_filter_le _ _
      have hq : (S.filter fun i => s i).card ≤ S.card := Finset.card_filter_le _ _
      have hsum : (S.filter fun i => !s i).card + (S.filter fun i => s i).card = S.card := by
        have hf_eq : (S.filter fun i => !s i) = (S.filter fun i => ¬(s i = true)) :=
          Finset.filter_congr fun i _ => by cases s i <;> simp
        rw [hf_eq, add_comm]
        exact Finset.card_filter_add_card_filter_not (s := S) (p := fun i => s i = true)
      have hS_le : S.card ≤ j := (Finset.card_le_univ S).trans_eq (Fintype.card_fin j)
      refine ⟨⟨(⟨(S.filter fun i => !s i).card, by omega⟩, ⟨(S.filter fun i => s i).card, by omega⟩), by dsimp only; omega⟩,
        ⟨rfl, rfl⟩, fun idx ⟨h1, h2⟩ => Subtype.ext (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))⟩
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (s := (Finset.univ : Finset (PolyIdx N)).sigma fun idx =>
        Finset.univ.powerset.filter (fun S : Finset (Fin j) =>
          (S.filter fun i => !s i).card = idx.val.1.val ∧ (S.filter fun i => s i).card = idx.val.2.val))
      (t := (Finset.univ : Finset (Fin j)).powerset)
      (fun p _ => p.2)
      (fun p hp => (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).1)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        have e1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2
        have e2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2
        have hidx : p₁.1 = p₂.1 := Subtype.ext (Prod.ext
          (Fin.ext (by rw [← e1.1, heq, e2.1])) (Fin.ext (by rw [← e1.2, heq, e2.2])))
        exact Sigma.ext hidx (heq_of_eq heq))
      (fun S hS => by
        obtain ⟨idx, hidx, _⟩ := hmem S hS
        exact ⟨⟨idx, S⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ idx, Finset.mem_filter.mpr ⟨hS, hidx⟩⟩, rfl⟩)
      (fun p hp => by
        have h := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
        rw [h.1, h.2])]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hp : ∏ i ∈ S, (if s i then w.im else w.re) =
      w.re ^ (S.filter fun i => !s i).card * w.im ^ (S.filter fun i => s i).card := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun i => s i = true)]
    have h1 : ∏ i ∈ S.filter (fun i => s i = true), (if s i then w.im else w.re) =
        w.im ^ (S.filter fun i => s i).card := by
      calc _ = ∏ _i ∈ S.filter (fun i => s i = true), w.im :=
            Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
        _ = w.im ^ (S.filter fun i => s i).card := Finset.prod_const w.im
    have h2 : ∏ i ∈ S.filter (fun i => ¬(s i = true)), (if s i then w.im else w.re) =
        w.re ^ (S.filter fun i => !s i).card := by
      have hf_eq : S.filter (fun i => ¬(s i = true)) = S.filter (fun i => !s i) :=
        Finset.filter_congr fun i _ => by cases s i <;> simp
      rw [hf_eq]
      calc _ = ∏ _i ∈ S.filter (fun i => !s i), w.re :=
            Finset.prod_congr rfl fun i hi => by
              have := (Finset.mem_filter.mp hi).2; cases h : s i <;> simp_all
        _ = w.re ^ (S.filter fun i => !s i).card := Finset.prod_const w.re
    rw [h1, h2, mul_comm]
  rw [hp]; ring

lemma linProdCoeffs_tendsto_zero {N : ℕ} (j : ℕ) (hj : j < N)
    (s : Fin j → Bool) {a : ℕ → Fin j → ℂ} (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 0)) :
    Tendsto (fun n => linProdCoeffs j hj s (a n)) atTop (𝓝 (linProdCoeffs j hj s (fun _ => 0))) := by
  refine tendsto_pi_nhds.mpr fun idx => ?_
  unfold linProdCoeffs
  refine mv1_tendsto_sum _ fun S _ => mv1_tendsto_prod _ fun i _ => ?_
  split_ifs
  · simpa using (Complex.continuous_im.continuousAt.tendsto.comp (ha i)).neg
  · simpa using (Complex.continuous_re.continuousAt.tendsto.comp (ha i)).neg

/-- Uniqueness of degree `< N` bivariate polynomial coefficients. -/
lemma polyCoeff_eq_taylor {N : ℕ} {c : PolyIdx N → ℝ} {f : ℂ → ℝ} (hf : ContDiff ℝ sm f)
    (heq : ∀ w : ℂ, evalPoly2D c w = f w) : c = taylorCoeff2D N f := by
  funext idx
  have hiter_mon : ∀ (p q a b : ℕ),
      iterD p q (fun w : ℂ => w.re ^ a * w.im ^ b) 0 =
        if p = a ∧ q = b then (a.factorial : ℝ) * (b.factorial : ℝ) else 0 := by
    intro p q a b
    have hdx_p : ∀ k m : ℕ, iterD k 0 (fun w : ℂ => w.re ^ m) 0 =
        if k = m then (m.factorial : ℝ) else 0 := fun k m => by
      have h1 : ∀ k m : ℕ, iterD k 0 (fun w : ℂ => w.re ^ m) =
          fun w => (Nat.descFactorial m k : ℝ) * w.re ^ (m - k) := by
        intro k; induction k with
        | zero => intro m; funext w; simp [iterD]
        | succ k ih =>
          intro m; funext w; change dx (iterD k 0 (fun w : ℂ => w.re ^ m)) w = _
          rw [ih m]
          by_cases hkm : k < m
          · have hd : HasDerivAt (fun t : ℝ => (Nat.descFactorial m k : ℝ) * (w.re + t) ^ (m - k))
                ((Nat.descFactorial m k : ℝ) * ((m - k : ℕ) : ℝ) * (w.re + 0) ^ (m - k - 1)) 0 := by
              have h := (((hasDerivAt_id (0 : ℝ)).const_add w.re).pow (m - k)).const_mul (Nat.descFactorial m k : ℝ)
              exact h.congr_deriv (by simp only [id, add_zero]; ring)
            have hval : dx (fun w : ℂ => (Nat.descFactorial m k : ℝ) * w.re ^ (m - k)) w =
                (Nat.descFactorial m k : ℝ) * ((m - k : ℕ) : ℝ) * w.re ^ (m - k - 1) := by
              unfold dx; rw [show (fun t : ℝ => (Nat.descFactorial m k : ℝ) * (w + (t : ℂ)).re ^ (m - k)) =
                fun t : ℝ => (Nat.descFactorial m k : ℝ) * (w.re + t) ^ (m - k) from funext fun _ => by simp]
              simpa using hd.deriv
            rw [hval, show m - k - 1 = m - (k + 1) by omega, Nat.descFactorial_succ]; push_cast; ring
          · have h0 : m - k = 0 := by omega
            have h1' : Nat.descFactorial m (k + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
            rw [h0, h1']; simp [dx]
      rw [h1 k m]; by_cases h : k = m
      · subst h; simp [Nat.descFactorial_self]
      · simp only [h, ↓reduceIte]
        by_cases hlt : k < m
        · rw [Complex.zero_re, zero_pow (by omega : m - k ≠ 0), mul_zero]
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp
    have hsep : ∀ (g h : ℂ → ℝ), ContDiff ℝ sm g → ContDiff ℝ sm h →
        (∀ w, dx h w = 0) → (∀ w, dy g w = 0) →
        iterD p q (fun w => g w * h w) 0 = iterD p 0 g 0 * iterD 0 q h 0 := fun g h hg hh hdh hdg => by
      clear * - hg hh hdh hdg
      have hiter_q0 : ∀ k : ℕ, iterD 0 k (fun w => g w * h w) = fun w => g w * iterD 0 k h w := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk =>
          funext w; change dy (iterD 0 k (fun w => g w * h w)) w = g w * dy (iterD 0 k h) w
          rw [ihk, dy_mul' hg (contDiff_iterD 0 k hh) w, hdg w, zero_mul, zero_add]
      have hiter_p : ∀ k : ℕ, iterD k q (fun w => g w * h w) = fun w => iterD k 0 g w * iterD 0 q h w := by
        intro k; induction k with
        | zero => exact hiter_q0 q
        | succ k ihk =>
          funext w; change dx (iterD k q (fun w => g w * h w)) w = dx (iterD k 0 g) w * iterD 0 q h w
          rw [ihk, dx_mul' (contDiff_iterD k 0 hg) (contDiff_iterD 0 q hh) w,
              show dx (iterD 0 q h) w = 0 by
                rw [show dx (iterD 0 q h) = iterD 1 q h from rfl, iterD_dx_comm 0 q hh, funext hdh]
                exact congrFun (mv1_iterD_zero_fn 0 q) w,
              mul_zero, add_zero]
      exact congrFun (hiter_p p) 0
    have hdy_p : ∀ k m : ℕ, iterD 0 k (fun w : ℂ => w.im ^ m) 0 =
        if k = m then (m.factorial : ℝ) else 0 := fun k m => by
      have h1 : ∀ k m : ℕ, iterD 0 k (fun w : ℂ => w.im ^ m) =
          fun w => (Nat.descFactorial m k : ℝ) * w.im ^ (m - k) := by
        intro k; induction k with
        | zero => intro m; funext w; simp [iterD]
        | succ k ih =>
          intro m; funext w; change dy (iterD 0 k (fun w : ℂ => w.im ^ m)) w = _
          rw [ih m]
          by_cases hkm : k < m
          · have hd : HasDerivAt (fun t : ℝ => (Nat.descFactorial m k : ℝ) * (w.im + t) ^ (m - k))
                ((Nat.descFactorial m k : ℝ) * ((m - k : ℕ) : ℝ) * (w.im + 0) ^ (m - k - 1)) 0 := by
              have h := (((hasDerivAt_id (0 : ℝ)).const_add w.im).pow (m - k)).const_mul (Nat.descFactorial m k : ℝ)
              exact h.congr_deriv (by simp only [id, add_zero]; ring)
            have hval : dy (fun w : ℂ => (Nat.descFactorial m k : ℝ) * w.im ^ (m - k)) w =
                (Nat.descFactorial m k : ℝ) * ((m - k : ℕ) : ℝ) * w.im ^ (m - k - 1) := by
              unfold dy; rw [show (fun t : ℝ => (Nat.descFactorial m k : ℝ) * (w + Complex.I * (t : ℂ)).im ^ (m - k)) =
                fun t : ℝ => (Nat.descFactorial m k : ℝ) * (w.im + t) ^ (m - k) from funext fun _ => by simp]
              simpa using hd.deriv
            rw [hval, show m - k - 1 = m - (k + 1) by omega, Nat.descFactorial_succ]; push_cast; ring
          · have h0 : m - k = 0 := by omega
            have h1' : Nat.descFactorial m (k + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
            rw [h0, h1']; simp [dy]
      rw [h1 k m]; by_cases h : k = m
      · subst h; simp [Nat.descFactorial_self]
      · simp only [h, ↓reduceIte]
        by_cases hlt : k < m
        · rw [Complex.zero_im, zero_pow (by omega : m - k ≠ 0), mul_zero]
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp
    rw [hsep (fun w => w.re ^ a) (fun w => w.im ^ b)
      (Complex.reCLM.contDiff.pow a) (Complex.imCLM.contDiff.pow b)
      (fun w => by unfold dx; simp)
      (fun w => by unfold dy; simp),
      hdx_p p a, hdy_p q b]
    by_cases h1 : p = a <;> by_cases h2 : q = b <;> simp [h1, h2]
  have hid := congrArg (fun g => iterD idx.val.1.val idx.val.2.val g 0) (funext heq)
  unfold evalPoly2D at hid
  rw [mv1_iterD_sum Finset.univ idx.val.1.val idx.val.2.val
    (fun j w => c j * w.re ^ j.val.1.val * w.im ^ j.val.2.val)
    (fun j _ => (contDiff_const.mul (Complex.reCLM.contDiff.pow j.val.1.val)).mul
      (Complex.imCLM.contDiff.pow j.val.2.val)) 0] at hid
  have hsum_eq : ∑ j : PolyIdx N,
      iterD idx.val.1.val idx.val.2.val
        (fun w => c j * w.re ^ j.val.1.val * w.im ^ j.val.2.val) 0 =
      c idx * ((idx.val.1.val.factorial : ℝ) * (idx.val.2.val.factorial : ℝ)) := by
    rw [Finset.sum_eq_single idx]
    · have hcd_m : ContDiff ℝ sm (fun w : ℂ => w.re ^ idx.val.1.val * w.im ^ idx.val.2.val) :=
        (Complex.reCLM.contDiff.pow _).mul (Complex.imCLM.contDiff.pow _)
      rw [show (fun w : ℂ => c idx * w.re ^ idx.val.1.val * w.im ^ idx.val.2.val) =
        fun w => c idx * (w.re ^ idx.val.1.val * w.im ^ idx.val.2.val) from funext fun _ => by ring,
        congrFun (iterD_const_mul _ _ _ hcd_m) 0, hiter_mon]; simp
    · intro j _ hjne
      have hcd_m : ContDiff ℝ sm (fun w : ℂ => w.re ^ j.val.1.val * w.im ^ j.val.2.val) :=
        (Complex.reCLM.contDiff.pow _).mul (Complex.imCLM.contDiff.pow _)
      rw [show (fun w : ℂ => c j * w.re ^ j.val.1.val * w.im ^ j.val.2.val) =
        fun w => c j * (w.re ^ j.val.1.val * w.im ^ j.val.2.val) from funext fun _ => by ring,
        congrFun (iterD_const_mul _ _ _ hcd_m) 0, hiter_mon]
      have : ¬(idx.val.1.val = j.val.1.val ∧ idx.val.2.val = j.val.2.val) := fun ⟨h1, h2⟩ =>
        hjne (Subtype.ext (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)))
      simp [this]
    · intro h; exact absurd (Finset.mem_univ idx) h
  rw [hsum_eq] at hid
  unfold taylorCoeff2D
  have hf_pos : (0 : ℝ) < (idx.val.1.val.factorial : ℝ) * (idx.val.2.val.factorial : ℝ) := by positivity
  rw [← hid, mul_div_cancel_right₀ _ hf_pos.ne']

/-- Newton–Hermite–Genocchi interpolant coefficient sequence converges to `taylorCoeff2D N f₀`. -/
lemma mv3_interp_coeffs_limit {N : ℕ}
    {f : ℕ → ℂ → ℝ} {f₀ : ℂ → ℝ} (hf : ∀ n, ContDiff ℝ sm (f n)) (hf₀ : ContDiff ℝ sm f₀)
    (hconv : ∀ p q : ℕ, p + q < N → ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M,
      ∀ w ∈ Metric.closedBall (0 : ℂ) 1, |iterD p q (f n) w - iterD p q f₀ w| ≤ ε)
    {z : ℕ → Fin N → ℂ} (hz : ∀ i, Tendsto (fun n => z n i) atTop (𝓝 0)) :
    ∃ c : ℕ → PolyIdx N → ℝ,
      (∀ n (k : Fin N), evalPoly2D (c n) (z n k) = f n (z n k)) ∧
      Tendsto c atTop (𝓝 (taylorCoeff2D N f₀)) := by
  let c : ℕ → PolyIdx N → ℝ := fun n idx =>
    ∑ j : Fin N, ∑ s : Fin j.val → Bool,
      simpOpAxis j.val (f n) (fun i => z n ⟨i.val, by omega⟩) s *
      linProdCoeffs j.val j.isLt s (fun i => z n ⟨i.val, by omega⟩) idx
  refine ⟨c, fun n k => ?_, ?_⟩
  · have hev : evalPoly2D (c n) (z n k) =
        ∑ j : Fin N, simpOp j.val (f n) (fun i => z n ⟨i.val, by omega⟩)
          (fun i => z n k - z n ⟨i.val, by omega⟩) := by
      unfold evalPoly2D c
      calc _ = ∑ j : Fin N, ∑ s : Fin j.val → Bool,
              simpOpAxis j.val (f n) (fun i => z n ⟨i.val, by omega⟩) s *
              evalPoly2D (linProdCoeffs j.val j.isLt s (fun i => z n ⟨i.val, by omega⟩)) (z n k) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm (f := fun (idx : PolyIdx N) (j : Fin N) =>
              ∑ s : Fin j.val → Bool, simpOpAxis j.val (f n) (fun i => z n ⟨i.val, by omega⟩) s *
                linProdCoeffs j.val j.isLt s (fun i => z n ⟨i.val, by omega⟩) idx *
                (z n k).re ^ idx.val.1.val * (z n k).im ^ idx.val.2.val)]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            unfold evalPoly2D; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun idx _ => by ring
        _ = _ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [simpOp_eq_sum_axis j.val (hf n)]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [evalPoly2D_linProdCoeffs]; rw [mul_comm]; congr 1
            refine Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
    rw [hev, simpOp_interp_eq_at_node N (hf n) (z n) k]
  · let c₀ : PolyIdx N → ℝ := fun idx =>
      ∑ j : Fin N, ∑ s : Fin j.val → Bool,
        simpOpAxis j.val f₀ (fun _ => 0) s *
        linProdCoeffs j.val j.isLt s (fun _ => 0) idx
    have hlim : Tendsto c atTop (𝓝 c₀) :=
      tendsto_pi_nhds.mpr fun idx => mv1_tendsto_sum _ fun j _ => mv1_tendsto_sum _ fun s _ =>
        (simpOpAxis_tendsto hf hf₀ (fun p q hpq => hconv p q (by omega))
          (fun i => hz ⟨i.val, by omega⟩) s).mul
          ((tendsto_pi_nhds.mp (linProdCoeffs_tendsto_zero j.val j.isLt s
            (fun i => hz ⟨i.val, by omega⟩))) idx)
    have hc0_eq : c₀ = taylorCoeff2D N f₀ := by
      have hP_cd : ContDiff ℝ sm (evalPoly2D (taylorCoeff2D N f₀)) := by
        unfold evalPoly2D
        exact ContDiff.sum fun idx _ =>
          (contDiff_const.mul (Complex.reCLM.contDiff.pow _)).mul (Complex.imCLM.contDiff.pow _)
      have h1 := polyCoeff_eq_taylor (c := c₀) hP_cd fun w => by
        calc evalPoly2D c₀ w
            = ∑ j : Fin N, simpOp j.val f₀ (fun _ => 0) (fun _ => w) := by
              unfold evalPoly2D c₀
              calc ∑ idx : PolyIdx N, (∑ j : Fin N, ∑ s : Fin j.val → Bool,
                      simpOpAxis j.val f₀ (fun _ => 0) s * linProdCoeffs j.val j.isLt s (fun _ => 0) idx) *
                      w.re ^ idx.val.1.val * w.im ^ idx.val.2.val
                  = ∑ j : Fin N, ∑ s : Fin j.val → Bool,
                      ∑ idx : PolyIdx N, simpOpAxis j.val f₀ (fun _ => 0) s *
                        linProdCoeffs j.val j.isLt s (fun _ => 0) idx *
                        w.re ^ idx.val.1.val * w.im ^ idx.val.2.val := by
                    simp_rw [Finset.sum_mul]
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
                _ = ∑ j : Fin N, simpOp j.val f₀ (fun _ => 0) (fun _ => w) := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [simpOp_eq_sum_axis j.val hf₀]
                    refine Finset.sum_congr rfl fun s _ => ?_
                    have hev := evalPoly2D_linProdCoeffs j.val j.isLt s (fun _ => 0) w
                    simp only [Complex.zero_re, Complex.zero_im, ite_self, sub_zero] at hev
                    rw [mul_comm, ← hev]
                    unfold evalPoly2D; rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun idx _ => by ring
          _ = evalPoly2D (taylorCoeff2D N f₀) w := (evalPoly2D_taylor_eq N hf₀ w).symm
      have h2 := polyCoeff_eq_taylor (c := taylorCoeff2D N f₀) hP_cd (fun _ => rfl)
      exact h1.trans h2.symm
    rw [← hc0_eq]; exact hlim

/-- Standard finite Gram–Schmidt orthonormalization in `ι → ℝ`. -/
lemma gram_schmidt_exists {ι : Type*} [Fintype ι] {N : ℕ}
    (v : Fin N → ι → ℝ) (hli : LinearIndependent ℝ v) :
    ∃ e : Fin N → ι → ℝ,
      (∀ i j : Fin N, ∑ x : ι, e i x * e j x = if i = j then 1 else 0) ∧
      (∀ i : Fin N, e i ∈ Submodule.span ℝ (Set.range v)) := by
  let dot : (ι → ℝ) → (ι → ℝ) → ℝ := fun a b => ∑ x : ι, a x * b x
  have hdot_sym : ∀ a b, dot a b = dot b a := fun a b => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hdot_nn : ∀ a, 0 ≤ dot a a := fun a => Finset.sum_nonneg fun x _ => mul_self_nonneg _
  have hdot_eq0 : ∀ a, dot a a = 0 ↔ a = 0 := fun a => by
    constructor
    · intro h; funext x
      have hx : a x * a x = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => mul_self_nonneg (a y)).mp h x (Finset.mem_univ x)
      exact mul_self_eq_zero.mp hx
    · rintro rfl; simp [dot]
  have hdot_add_l : ∀ a b c, dot (a + b) c = dot a c + dot b c := fun a b c => by
    simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hdot_smul_l : ∀ (t : ℝ) a b, dot (t • a) b = t * dot a b := fun t a b => by
    simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  induction N with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ N ih =>
    have hli' : LinearIndependent ℝ (fun i : Fin N => v i.castSucc) :=
      hli.comp Fin.castSucc (Fin.castSucc_injective N)
    obtain ⟨e', horth', hspan'⟩ := ih _ hli'
    let w : ι → ℝ := v (Fin.last N) - ∑ i : Fin N, (dot (v (Fin.last N)) (e' i)) • e' i
    have hw_orth : ∀ j : Fin N, dot w (e' j) = 0 := fun j => by
      dsimp [w]; rw [sub_eq_add_neg, hdot_add_l, show -∑ i : Fin N, dot (v (Fin.last N)) (e' i) • e' i =
        (-1 : ℝ) • ∑ i : Fin N, dot (v (Fin.last N)) (e' i) • e' i by simp, hdot_smul_l]
      have hs : dot (∑ i : Fin N, dot (v (Fin.last N)) (e' i) • e' i) (e' j) =
          dot (v (Fin.last N)) (e' j) := by
        dsimp [dot]; simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm, Finset.sum_eq_single j]
        · rw [show (∑ x : ι, ∑ y : ι, v (Fin.last N) y * e' j y * e' j x * e' j x) =
              (∑ y : ι, v (Fin.last N) y * e' j y) * ∑ x : ι, e' j x * e' j x by
                rw [Finset.sum_comm]; rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring]
          have := horth' j j; simp only [↓reduceIte] at this; rw [this, mul_one]
        · intro i _ hij
          rw [show (∑ x : ι, ∑ y : ι, v (Fin.last N) y * e' i y * e' i x * e' j x) =
              (∑ y : ι, v (Fin.last N) y * e' i y) * ∑ x : ι, e' i x * e' j x by
                rw [Finset.sum_comm]; rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring]
          have := horth' i j; simp only [hij, ↓reduceIte] at this; rw [this, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hs]; ring
    have hw_span : w ∈ Submodule.span ℝ (Set.range v) := by
      refine Submodule.sub_mem _ (Submodule.subset_span ⟨Fin.last N, rfl⟩) ?_
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.castSucc, rfl⟩) (hspan' i)
    have hw_ne : w ≠ 0 := fun hw0 => by
      have hv_in : v (Fin.last N) ∈ Submodule.span ℝ (v '' Set.range Fin.castSucc) := by
        have heq : v (Fin.last N) = ∑ i : Fin N, dot (v (Fin.last N)) (e' i) • e' i :=
          sub_eq_zero.mp hw0
        rw [heq]; refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
        have hrange : Set.range (fun j : Fin N => v j.castSucc) = v '' Set.range Fin.castSucc := by
          ext y; constructor
          · rintro ⟨j, rfl⟩; exact ⟨j.castSucc, ⟨j, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, rfl⟩
        exact hrange ▸ hspan' i
      exact hli.notMem_span_image (s := Set.range Fin.castSucc) (x := Fin.last N)
        (by rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj) hv_in
    have hdot_pos : 0 < dot w w :=
      lt_of_le_of_ne (hdot_nn w) (fun h => hw_ne ((hdot_eq0 w).mp h.symm))
    have hnorm_pos : 0 < Real.sqrt (dot w w) := Real.sqrt_pos.mpr hdot_pos
    let e_last : ι → ℝ := (Real.sqrt (dot w w))⁻¹ • w
    let e : Fin (N + 1) → ι → ℝ := Fin.snoc e' e_last
    refine ⟨e, fun i j => ?_, fun i => ?_⟩
    · refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [e, Fin.snoc_last, ↓reduceIte, e_last, Pi.smul_apply, smul_eq_mul]
        calc ∑ x : ι, (Real.sqrt (dot w w))⁻¹ * w x * ((Real.sqrt (dot w w))⁻¹ * w x)
            = ((Real.sqrt (dot w w))⁻¹) ^ 2 * dot w w := by
              dsimp [dot]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = 1 := by rw [inv_pow, Real.sq_sqrt hdot_pos.le, inv_mul_cancel₀ hdot_pos.ne']
      · simp only [e, Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_ne_last j').symm, ↓reduceIte, e_last]
        change dot ((Real.sqrt (dot w w))⁻¹ • w) (e' j') = 0
        rw [hdot_smul_l, hw_orth j', mul_zero]
      · simp only [e, Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_ne_last i', ↓reduceIte, e_last]
        change dot (e' i') ((Real.sqrt (dot w w))⁻¹ • w) = 0
        rw [hdot_sym, hdot_smul_l, hw_orth i', mul_zero]
      · simp only [e, Fin.snoc_castSucc, Fin.castSucc_inj]
        exact horth' i' j'
    · refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [e, Fin.snoc_last, e_last]; exact Submodule.smul_mem _ _ hw_span
      · simp only [e, Fin.snoc_castSucc]
        exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.castSucc, rfl⟩) (hspan' i')

/-- Power-series factorization of a nonzero real-analytic function vanishing at `0`. -/
lemma analyticAt_eq_pow_mul_ne_zero {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0)
    (hg0 : g 0 = 0) (hne : ¬(∀ᶠ x in 𝓝 (0 : ℝ), g x = 0)) :
    ∃ (k : ℕ) (w : ℝ → ℝ), 1 ≤ k ∧ AnalyticAt ℝ w 0 ∧ w 0 ≠ 0 ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), g x = x ^ k * w x := by
  obtain ⟨p, rp, hp⟩ := hg
  have hex : ∃ n : ℕ, p.coeff n ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne
    have h0 : p = 0 := by ext n; simp [hall n]
    filter_upwards [hp.eventually_hasSum] with x hx
    rw [h0] at hx; simpa using hx.unique hasSum_zero
  set k := Nat.find hex
  have hk_ne : p.coeff k ≠ 0 := Nat.find_spec hex
  have hk_min : ∀ n < k, p.coeff n = 0 := fun n hn => by
    by_contra h; exact Nat.find_min hex hn h
  have hk1 : 1 ≤ k := by
    by_contra h; have hk0 : k = 0 := by omega
    have h0 : g 0 = p.coeff 0 := by
      have := hp.hasSum (y := 0) (by rw [Metric.mem_eball, edist_zero_right]; simpa using hp.r_pos)
      rw [zero_add] at this
      have hts := this.tsum_eq
      rw [tsum_eq_single 0 (fun n hn => by
        have hmul := (p n).map_smul_univ (fun _ : Fin n => (0 : ℝ)) (fun _ => (1 : ℝ))
        simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          zero_pow hn, zero_mul] at hmul
        exact hmul)] at hts
      have hp0 : p 0 (fun _ => 0) = p.coeff 0 := by
        unfold FormalMultilinearSeries.coeff; congr 1; funext i; exact Fin.elim0 i
      exact hts.symm.trans hp0
    rw [hk0] at hk_ne; exact hk_ne (h0.symm.trans hg0)
  -- Build shifted power series `q = ofScalars ℝ (fun n => p.coeff (n + k))` with positive radius!
  obtain ⟨r, hr_pos, hr_lt⟩ := exists_between hp.r_pos
  have hr_r : 0 < r.toReal := ENNReal.toReal_pos hr_pos.ne' (ne_top_of_lt hr_lt)
  have hr_rad : (r.toNNReal : ENNReal) < p.radius := by
    rw [ENNReal.coe_toNNReal (ne_top_of_lt hr_lt)]
    exact lt_of_lt_of_le hr_lt hp.r_le
  have hq_bd : ∀ n : ℕ, ‖p.coeff (n + k)‖ * r.toReal ^ n ≤ (r.toReal ^ k)⁻¹ * (∑' m : ℕ, ‖p.coeff m‖ * r.toReal ^ m) := by
    intro n
    have hs : Summable (fun m : ℕ => ‖p.coeff m‖ * r.toReal ^ m) := by
      have hsp := p.summable_norm_mul_pow hr_rad
      refine hsp.congr fun m => ?_
      change ‖p m‖ * r.toReal ^ m = ‖p.coeff m‖ * r.toReal ^ m
      congr 1; unfold FormalMultilinearSeries.coeff
      exact le_antisymm
        (ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => by
          have hv : v = fun i : Fin m => v i • (1 : ℝ) := funext fun _ => by simp
          rw [hv, (p m).map_smul_univ]; simp only [Real.norm_eq_abs, smul_eq_mul, mul_one, norm_mul]
          rw [show |∏ i : Fin m, v i| = ∏ i : Fin m, |v i| by rw [← Real.norm_eq_abs, norm_prod]; rfl,
              mul_comm]
          exact le_of_eq (by congr 1))
        (by
          have := ContinuousMultilinearMap.le_opNorm (p m) (fun _ : Fin m => (1 : ℝ))
          change |(p m) (fun _ : Fin m => (1 : ℝ))| ≤ ‖p m‖
          simpa only [Real.norm_eq_abs, norm_one, Finset.prod_const_one, mul_one] using this)
    have hterm : ‖p.coeff (n + k)‖ * r.toReal ^ (n + k) ≤ ∑' m : ℕ, ‖p.coeff m‖ * r.toReal ^ m :=
      Summable.le_tsum hs (n + k) (fun m _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr_r.le m))
    rw [pow_add, ← mul_assoc] at hterm
    have hpos_k : 0 < r.toReal ^ k := pow_pos hr_r k
    calc ‖p.coeff (n + k)‖ * r.toReal ^ n
        = (r.toReal ^ k)⁻¹ * (‖p.coeff (n + k)‖ * r.toReal ^ n * r.toReal ^ k) := by
          field_simp [hpos_k.ne']
      _ ≤ (r.toReal ^ k)⁻¹ * ∑' m : ℕ, ‖p.coeff m‖ * r.toReal ^ m :=
          mul_le_mul_of_nonneg_left hterm (inv_nonneg.mpr hpos_k.le)
  let q : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ (fun n => p.coeff (n + k))
  let w : ℝ → ℝ := fun x => ∑' n : ℕ, x ^ n * p.coeff (n + k)
  set C_q : ℝ := (r.toReal ^ k)⁻¹ * ∑' m : ℕ, ‖p.coeff m‖ * r.toReal ^ m
  have hq_norm : ∀ n : ℕ, ‖q n‖ ≤ C_q * (r.toReal⁻¹) ^ n := fun n => by
    have h1 : ‖q n‖ ≤ ‖p.coeff (n + k)‖ :=
      ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => by
        simp only [q, FormalMultilinearSeries.ofScalars, smul_apply,
          ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,
          List.prod_ofFn]
        rw [show |∏ i : Fin n, v i| = ∏ i : Fin n, |v i| by rw [← Real.norm_eq_abs, norm_prod]; rfl]
    calc ‖q n‖ ≤ ‖p.coeff (n + k)‖ := h1
      _ ≤ C_q * (r.toReal⁻¹) ^ n := by
          rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hr_r n)]
          exact hq_bd n
  have hle_rad : r ≤ q.radius := by
    have h1 : (r.toNNReal : ENNReal) ≤ q.radius := by
      refine q.le_radius_of_bound C_q (r := r.toNNReal) fun n => ?_
      have h2 := mul_le_mul_of_nonneg_right (hq_norm n) (pow_nonneg hr_r.le n)
      calc ‖q n‖ * (r.toNNReal : ℝ) ^ n
          ≤ C_q * (r.toReal⁻¹) ^ n * r.toReal ^ n := h2
        _ = C_q := by rw [inv_pow, mul_assoc, inv_mul_cancel₀ (pow_pos hr_r n).ne', mul_one]
    rwa [ENNReal.coe_toNNReal (ne_top_of_lt hr_lt)] at h1
  have hq_hs : HasFPowerSeriesAt w q 0 := by
    refine ⟨r, ⟨hle_rad, hr_pos, fun {y} hy => ?_⟩⟩
    have hyn : ‖y‖ < r.toReal := by
      rw [Metric.mem_eball, edist_zero_right] at hy
      have htr := (ENNReal.toReal_lt_toReal eNorm_ne_top (ne_top_of_lt hr_lt)).mpr hy
      simpa [eNorm_eq_nnNorm] using htr
    have hratio_lt : ‖y‖ * r.toReal⁻¹ < 1 := by
      rw [mul_inv_lt_iff₀ hr_r, one_mul]; exact hyn
    have hs : Summable (fun n : ℕ => q n (fun _ => y)) :=
      Summable.of_norm_bounded (g := fun n => C_q * (‖y‖ * r.toReal⁻¹) ^ n)
        ((summable_geometric_of_lt_one (by positivity) hratio_lt).mul_left C_q) fun n => by
        calc ‖q n (fun _ => y)‖ ≤ ‖q n‖ * ‖y‖ ^ n := by
              simpa using ContinuousMultilinearMap.le_opNorm (q n) (fun _ => y)
          _ ≤ (C_q * (r.toReal⁻¹) ^ n) * ‖y‖ ^ n :=
              mul_le_mul_of_nonneg_right (hq_norm n) (pow_nonneg (norm_nonneg _) n)
          _ = C_q * (‖y‖ * r.toReal⁻¹) ^ n := by rw [mul_pow]; ring
    rw [zero_add]
    have hterm_eq : (fun n : ℕ => q n (fun _ => y)) = fun n => y ^ n * p.coeff (n + k) :=
      funext fun n => by simp [q, smul_eq_mul]
    rw [hterm_eq]; exact (hterm_eq ▸ hs).hasSum
  have hw_an : AnalyticAt ℝ w 0 := ⟨q, hq_hs⟩
  have hw0 : w 0 ≠ 0 := by
    have : w 0 = p.coeff k := by
      dsimp [w]; rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]; simp
    rwa [this]
  refine ⟨k, w, hk1, hw_an, hw0, ?_⟩
  have hp_ev : ∀ n : ℕ, ∀ x : ℝ, p n (fun _ => x) = x ^ n * p.coeff n := fun n x => by
    have h := (p n).map_smul_univ (fun _ : Fin n => x) (fun _ => (1 : ℝ))
    have heq : (fun _ : Fin n => x • (1 : ℝ)) = fun _ => x := funext fun _ => by simp
    rw [heq, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    exact h
  filter_upwards [hp.eventually_hasSum, hq_hs.eventually_hasSum] with x hpx hqx
  have hgx : g x = ∑' n : ℕ, x ^ n * p.coeff n := by
    rw [zero_add] at hpx
    have heq : (fun n : ℕ => p n (fun _ => x)) = fun n => x ^ n * p.coeff n := funext (hp_ev · x)
    rw [heq] at hpx; exact hpx.tsum_eq.symm
  have hsp : ∑' n : ℕ, x ^ n * p.coeff n = ∑' n : ℕ, x ^ (n + k) * p.coeff (n + k) := by
    have hs_p : Summable (fun n : ℕ => x ^ n * p.coeff n) := by
      rw [zero_add] at hpx
      have heq : (fun n : ℕ => p n (fun _ => x)) = fun n => x ^ n * p.coeff n := funext (hp_ev · x)
      exact (heq ▸ hpx).summable
    have hsplit := hs_p.sum_add_tsum_nat_add k
    have hhead : ∑ i ∈ Finset.range k, x ^ i * p.coeff i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hk_min i (Finset.mem_range.mp hi), mul_zero]
    rw [hhead, zero_add] at hsplit; exact hsplit.symm
  rw [hgx, hsp]
  dsimp [w]; rw [← tsum_mul_left]
  exact tsum_congr fun n => by rw [pow_add]; ring

/-! ### Gauge invariance of `IsPlanarLocalMin` and `C^∞` convergence -/

lemma planarDens_const_mul (b : ℝ) {c : ℂ} (hc : ‖c‖ = 1) (w : ℂ → ℂ) (hw : ContDiff ℝ sm w) (z : ℂ) :
    planarDens b (fun y => c * w y) z = planarDens b w z := by
  have hdx : dxc (fun y => c * w y) z = c * dxc w z := by
    unfold dxc
    have hl : HasDerivAt (fun s : ℝ => z + (s : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add z
    have := ((diff_of_sm hw (z + ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl).const_mul c
    rw [Complex.ofReal_zero, add_zero, ← deriv_x_eq_fderiv (diff_of_sm hw z)] at this
    exact this.deriv
  have hdy : dyc (fun y => c * w y) z = c * dyc w z := by
    unfold dyc
    have hl : HasDerivAt (fun s : ℝ => z + Complex.I * (s : ℂ)) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).const_add z
    have := ((diff_of_sm hw (z + Complex.I * ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl).const_mul c
    rw [Complex.ofReal_zero, mul_zero, add_zero, ← deriv_y_eq_fderiv (diff_of_sm hw z)] at this
    exact this.deriv
  unfold planarDens covX0 covY0
  rw [hdx, hdy, show c * dxc w z - Complex.I * (A0x z : ℂ) * (c * w z) = c * (dxc w z - Complex.I * (A0x z : ℂ) * w z) by ring,
      show c * dyc w z - Complex.I * (A0y z : ℂ) * (c * w z) = c * (dyc w z - Complex.I * (A0y z : ℂ) * w z) by ring]
  simp only [norm_mul, hc, one_mul]

lemma isPlanarLocalMin_const_mul {b : ℝ} {c : ℂ} (hc : ‖c‖ = 1) {u : ℂ → ℂ}
    (hmin : IsPlanarLocalMin b u) : IsPlanarLocalMin b (fun z => c * u z) := by
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hci : ‖c⁻¹‖ = 1 := by rw [norm_inv, hc, inv_one]
  refine ⟨contDiff_const.mul hmin.1, fun R hR w hw hbc => ?_⟩
  have h1 := hmin.2 R hR (fun z => c⁻¹ * w z) (contDiff_const.mul hw) fun z hz => by
    rw [hbc z hz, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
  have heqL : ∫ z in Metric.ball 0 R, planarDens b (fun y => c * u y) z =
      ∫ z in Metric.ball 0 R, planarDens b u z :=
    setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => planarDens_const_mul b hc u hmin.1 z
  have heqR : ∫ z in Metric.ball 0 R, planarDens b w z =
      ∫ z in Metric.ball 0 R, planarDens b (fun y => c⁻¹ * w y) z :=
    setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => (planarDens_const_mul b hci w hw z).symm
  rw [heqL, heqR]; exact h1

lemma planarDens_magRot (b θ : ℝ) (w : ℂ → ℂ) (hw : ContDiff ℝ sm w) (z : ℂ) :
    planarDens b (magRot θ w) z = planarDens b w (Complex.exp (Complex.I * (θ : ℂ)) * z) := by
  set e : ℂ := Complex.exp (Complex.I * (θ : ℂ)) with he_def
  have he_norm : ‖e‖ = 1 := by
    rw [he_def, show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
  have hd_dir : ∀ v : ℂ, deriv (fun t : ℝ => w (e * z + (t : ℂ) * v)) 0 =
      v.re * dxc w (e * z) + v.im * dyc w (e * z) := fun v => by
    have hlin : HasDerivAt (fun t : ℝ => e * z + (t : ℂ) * v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v).const_add (e * z)
    have hfd := (diff_of_sm hw (e * z + ((0 : ℝ) : ℂ) * v)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlin
    rw [Complex.ofReal_zero, zero_mul, add_zero] at hfd
    have hfd' : deriv (fun t : ℝ => w (e * z + (t : ℂ) * v)) 0 = fderiv ℝ w (e * z) v := hfd.deriv
    rw [hfd']
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    rw [← deriv_x_eq_fderiv (diff_of_sm hw (e * z)), ← deriv_y_eq_fderiv (diff_of_sm hw (e * z))]
    rfl
  have hdx_r : dxc (magRot θ w) z = e.re * dxc w (e * z) + e.im * dyc w (e * z) := by
    have h1 := hd_dir e
    have heq : (fun t : ℝ => magRot θ w (z + (t : ℂ))) = fun t : ℝ => w (e * z + (t : ℂ) * e) :=
      funext fun t => by dsimp [magRot]; rw [← he_def]; congr 1; ring
    change deriv (fun t : ℝ => magRot θ w (z + (t : ℂ))) 0 = _
    rw [heq, h1]
  have hdy_r : dyc (magRot θ w) z = -e.im * dxc w (e * z) + e.re * dyc w (e * z) := by
    have h1 := hd_dir (e * Complex.I)
    have heq : (fun t : ℝ => magRot θ w (z + Complex.I * (t : ℂ))) =
        fun t : ℝ => w (e * z + (t : ℂ) * (e * Complex.I)) :=
      funext fun t => by dsimp [magRot]; rw [← he_def]; congr 1; ring
    change deriv (fun t : ℝ => magRot θ w (z + Complex.I * (t : ℂ))) 0 = _
    rw [heq, h1]; simp [Complex.mul_re, Complex.mul_im]
  have he_sq : e.re ^ 2 + e.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) he_norm
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow] at this
    linarith
  have he_sqC : (e.re : ℂ) ^ 2 + (e.im : ℂ) ^ 2 = 1 := by
    have h : ((e.re ^ 2 + e.im ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := congrArg Complex.ofReal he_sq
    simpa using h
  have hcx : covX0 (magRot θ w) z = (e.re : ℂ) * covX0 w (e * z) + (e.im : ℂ) * covY0 w (e * z) := by
    change dxc (magRot θ w) z - Complex.I * (A0x z : ℂ) * magRot θ w z = _
    rw [hdx_r]; unfold covX0 covY0 A0x A0y magRot; rw [← he_def]
    simp only [Complex.mul_re, Complex.mul_im]; push_cast
    linear_combination -Complex.I * (z.im : ℂ) * w (e * z) * (1 / 2) * he_sqC
  have hcy : covY0 (magRot θ w) z = -(e.im : ℂ) * covX0 w (e * z) + (e.re : ℂ) * covY0 w (e * z) := by
    change dyc (magRot θ w) z - Complex.I * (A0y z : ℂ) * magRot θ w z = _
    rw [hdy_r]; unfold covX0 covY0 A0x A0y magRot; rw [← he_def]
    simp only [Complex.mul_re, Complex.mul_im]; push_cast
    linear_combination -Complex.I * (z.re : ℂ) * w (e * z) * (-1 / 2) * he_sqC
  have hkin : ‖covX0 (magRot θ w) z‖ ^ 2 + ‖covY0 (magRot θ w) z‖ ^ 2 =
      ‖covX0 w (e * z)‖ ^ 2 + ‖covY0 w (e * z)‖ ^ 2 := by
    rw [hcx, hcy]; simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination ((covX0 w (e * z)).re ^ 2 + (covX0 w (e * z)).im ^ 2 +
      (covY0 w (e * z)).re ^ 2 + (covY0 w (e * z)).im ^ 2) * he_sq
  unfold planarDens; rw [hkin]; rfl

lemma isPlanarLocalMin_magRot {b : ℝ} (θ : ℝ) {u : ℂ → ℂ}
    (hmin : IsPlanarLocalMin b u) : IsPlanarLocalMin b (magRot θ u) := by
  set e : ℂ := Complex.exp (Complex.I * (θ : ℂ)) with he_def
  have he_norm : ‖e‖ = 1 := by
    rw [he_def, show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
  have he_ne : e ≠ 0 := Complex.exp_ne_zero _
  have hch_gen : ∀ (R : ℝ) (g : ℂ → ℝ),
      ∫ z in Metric.ball (0 : ℂ) R, g (e * z) = ∫ y in Metric.ball (0 : ℂ) R, g y := fun R g => by
    let L : ℂ →ₗ[ℝ] ℂ := LinearMap.mulLeft ℝ e
    have hinj : Set.InjOn (fun z : ℂ => e * z) (Metric.ball 0 R) := fun a _ b _ h => mul_left_cancel₀ he_ne h
    have hfderiv : ∀ z ∈ Metric.ball (0 : ℂ) R,
        HasFDerivWithinAt (fun w : ℂ => e * w) (ContinuousLinearMap.mulLeftRight ℝ ℂ e 1) (Metric.ball 0 R) z :=
      fun z _ => (ContinuousLinearMap.mulLeftRight ℝ ℂ e 1).hasFDerivAt.hasFDerivWithinAt.congr
        (fun w _ => by simp [ContinuousLinearMap.mulLeftRight_apply]) (by simp [ContinuousLinearMap.mulLeftRight_apply])
    have hdet : |(ContinuousLinearMap.mulLeftRight ℝ ℂ e 1).toLinearMap.det| = 1 := by
      rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, ContinuousLinearMap.mulLeftRight_apply, Complex.basisOneI,
        Complex.mul_re, Complex.mul_im]
      have hsq : e.re ^ 2 + e.im ^ 2 = 1 := by
        have := congrArg (· ^ 2) he_norm
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow] at this; linarith
      rw [show e.re * e.re + e.im * e.im = e.re ^ 2 + e.im ^ 2 by ring, hsq, abs_one]
    have him : (fun z : ℂ => e * z) '' Metric.ball (0 : ℂ) R = Metric.ball (0 : ℂ) R := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩; simpa [Metric.mem_ball, dist_zero_right, norm_mul, he_norm] using hz
      · intro hy; exact ⟨e⁻¹ * y, by simpa [Metric.mem_ball, dist_zero_right, norm_mul, norm_inv, he_norm] using hy,
          by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ he_ne, one_mul]⟩
    have h := integral_image_eq_integral_abs_det_fderiv_smul volume Metric.isOpen_ball.measurableSet hfderiv hinj g
    rw [him] at h
    exact (setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by rw [hdet, one_smul]).trans h.symm
  refine ⟨hmin.1.comp (contDiff_const.mul contDiff_id), fun R hR w hw hbc => ?_⟩
  have hinv_eq : ∀ z, magRot (-θ) (magRot θ u) z = u z := fun z => by
    dsimp [magRot]; congr 1
    rw [← mul_assoc, ← Complex.exp_add]; push_cast
    rw [show Complex.I * (θ : ℂ) + Complex.I * -(θ : ℂ) = 0 by ring, Complex.exp_zero, one_mul]
  have he_inv_norm : ‖Complex.exp (-(Complex.I * (θ : ℂ)))‖ = 1 := by
    rw [show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have h1 := hmin.2 R hR (magRot (-θ) w) (hw.comp (contDiff_const.mul contDiff_id)) fun z hz => by
    dsimp [magRot]
    have hz' : Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) * z ∉ Metric.ball (0 : ℂ) R := by
      simpa [Metric.mem_ball, dist_zero_right, norm_mul, he_inv_norm] using hz
    rw [hbc _ hz']
    simpa [magRot] using hinv_eq z
  have hch : ∀ f : ℂ → ℂ, ContDiff ℝ sm f →
      ∫ z in Metric.ball 0 R, planarDens b (magRot θ f) z =
      ∫ z in Metric.ball 0 R, planarDens b f z := fun f hf =>
    (setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => planarDens_magRot b θ f hf z).trans
      (hch_gen R (planarDens b f))
  rw [hch u hmin.1, show ∫ z in Metric.ball 0 R, planarDens b w z =
    ∫ z in Metric.ball 0 R, planarDens b (magRot θ (magRot (-θ) w)) z from
    setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => by
      congr 1; funext y; dsimp [magRot]; congr 1; rw [← mul_assoc, ← Complex.exp_add]; push_cast
      rw [show Complex.I * -(θ : ℂ) + Complex.I * (θ : ℂ) = 0 by ring, Complex.exp_zero, one_mul],
    hch (magRot (-θ) w) (hw.comp (contDiff_const.mul contDiff_id))]
  exact h1

lemma planarDens_magTrans (b : ℝ) (z₀ : ℂ) (w : ℂ → ℂ) (hw : ContDiff ℝ sm w) (z : ℂ) :
    planarDens b (magTrans z₀ w) z = planarDens b w (z₀ + z) := by
  let φ : ℂ → ℝ := fun y => -(z₀.re * y.im - z₀.im * y.re) / 2
  have hφ_cd : ContDiff ℝ sm φ :=
    (((contDiff_const.mul Complex.imCLM.contDiff).sub
      (contDiff_const.mul Complex.reCLM.contDiff)).neg).div_const 2
  have hφ_x : dx φ z = z₀.im / 2 := by
    have h1 : HasDerivAt (fun t : ℝ => -(z₀.re * z.im - z₀.im * (z.re + t)) / 2) (z₀.im / 2) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_add z.re).const_mul z₀.im).const_sub (z₀.re * z.im)).neg.div_const 2
        |>.congr_deriv (by ring)
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun t => by dsimp [φ]; simp)).deriv
  have hφ_y : dy φ z = -z₀.re / 2 := by
    have h1 : HasDerivAt (fun t : ℝ => -(z₀.re * (z.im + t) - z₀.im * z.re) / 2) (-z₀.re / 2) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_add z.im).const_mul z₀.re).sub_const (z₀.im * z.re)).neg.div_const 2
        |>.congr_deriv (by ring)
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun t => by dsimp [φ]; simp)).deriv
  have hdx_m : dxc (magTrans z₀ w) z = Complex.exp (Complex.I * (φ z : ℂ)) *
      (dxc w (z₀ + z) + Complex.I * ((z₀.im / 2 : ℝ) : ℂ) * w (z₀ + z)) := by
    have hφx : HasDerivAt (fun s : ℝ => φ (z + (s : ℂ))) (dx φ z) 0 := by simpa using hasDerivAt_x hφ_cd z 0
    have he := (hφx.ofReal_comp.const_mul Complex.I).cexp
    have hl : HasDerivAt (fun s : ℝ => (z₀ + z) + (s : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add (z₀ + z)
    have hu := (diff_of_sm hw ((z₀ + z) + ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
    rw [Complex.ofReal_zero, add_zero] at hu
    have h1 := (he.mul hu).deriv
    have heq_f : (fun s : ℝ => magTrans z₀ w (z + (s : ℂ))) =
      ((fun x : ℝ => Complex.exp (Complex.I * (φ (z + (x : ℂ)) : ℂ))) * (w ∘ fun s : ℝ => z₀ + z + (s : ℂ))) :=
      funext fun s => by
        dsimp [magTrans, φ]
        rw [show -Complex.I * (((z₀.re * (z.im + 0) - z₀.im * (z.re + s)) / 2 : ℝ) : ℂ) =
            Complex.I * ((-(z₀.re * (z.im + 0) - z₀.im * (z.re + s)) / 2 : ℝ) : ℂ) by push_cast; ring,
            ← add_assoc]
    change deriv (fun s : ℝ => magTrans z₀ w (z + (s : ℂ))) 0 = _
    rw [heq_f, h1, hφ_x, ← deriv_x_eq_fderiv (diff_of_sm hw (z₀ + z))]
    simp only [Function.comp_apply, Complex.ofReal_zero, add_zero]
    unfold dxc; push_cast; ring
  have hdy_m : dyc (magTrans z₀ w) z = Complex.exp (Complex.I * (φ z : ℂ)) *
      (dyc w (z₀ + z) + Complex.I * ((-z₀.re / 2 : ℝ) : ℂ) * w (z₀ + z)) := by
    have hφy : HasDerivAt (fun s : ℝ => φ (z + Complex.I * (s : ℂ))) (dy φ z) 0 := by simpa using hasDerivAt_y hφ_cd z 0
    have he := (hφy.ofReal_comp.const_mul Complex.I).cexp
    have hl : HasDerivAt (fun s : ℝ => (z₀ + z) + Complex.I * (s : ℂ)) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).const_add (z₀ + z)
    have hu := (diff_of_sm hw ((z₀ + z) + Complex.I * ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
    rw [Complex.ofReal_zero, mul_zero, add_zero] at hu
    have h1 := (he.mul hu).deriv
    have heq_f : (fun s : ℝ => magTrans z₀ w (z + Complex.I * (s : ℂ))) =
      ((fun x : ℝ => Complex.exp (Complex.I * (φ (z + Complex.I * (x : ℂ)) : ℂ))) * (w ∘ fun s : ℝ => z₀ + z + Complex.I * (s : ℂ))) :=
      funext fun s => by
        dsimp [magTrans, φ]
        have h1 : -Complex.I * (((z₀.re * (z.im + (Complex.I * (s : ℂ)).im) - z₀.im * (z.re + (Complex.I * (s : ℂ)).re)) / 2 : ℝ) : ℂ) =
            Complex.I * ((-(z₀.re * (z.im + (Complex.I * (s : ℂ)).im) - z₀.im * (z.re + (Complex.I * (s : ℂ)).re)) / 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [h1, ← add_assoc]
    change deriv (fun s : ℝ => magTrans z₀ w (z + Complex.I * (s : ℂ))) 0 = _
    rw [heq_f, h1, hφ_y, ← deriv_y_eq_fderiv (diff_of_sm hw (z₀ + z))]
    simp only [Function.comp_apply, Complex.ofReal_zero, mul_zero, add_zero]
    unfold dyc; push_cast; ring
  have hcx : covX0 (magTrans z₀ w) z = Complex.exp (Complex.I * (φ z : ℂ)) * covX0 w (z₀ + z) := by
    unfold covX0 A0x; rw [hdx_m]; dsimp [magTrans, φ]; push_cast; ring
  have hcy : covY0 (magTrans z₀ w) z = Complex.exp (Complex.I * (φ z : ℂ)) * covY0 w (z₀ + z) := by
    unfold covY0 A0y; rw [hdy_m]; dsimp [magTrans, φ]; push_cast; ring
  unfold planarDens; rw [hcx, hcy]
  dsimp [magTrans]
  have hnorm_e : ‖Complex.exp (-Complex.I * (((z₀.re * z.im - z₀.im * z.re) / 2 : ℝ) : ℂ))‖ = 1 := by
    rw [show -Complex.I * (((z₀.re * z.im - z₀.im * z.re) / 2 : ℝ) : ℂ) =
      ((-(z₀.re * z.im - z₀.im * z.re) / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  simp only [norm_mul, Complex.norm_exp_I_mul_ofReal, hnorm_e, one_mul]

private lemma mv1_planarDens_ball_split {b : ℝ} {z₀ : ℂ} {R R' : ℝ}
    (hsub_R' : Metric.ball z₀ R ⊆ Metric.ball (0 : ℂ) R')
    (f : ℂ → ℂ) (hf : ContDiff ℝ sm f) :
    ∫ y in Metric.ball 0 R', planarDens b f y =
    (∫ y in Metric.ball z₀ R, planarDens b f y) +
    (∫ y in Metric.ball 0 R' \ Metric.ball z₀ R, planarDens b f y) := by
  have hcx_c : Continuous (covX0 f) := (cont_of_sm (contDiff_dxc hf)).sub
    (((Complex.continuous_ofReal.comp (Complex.continuous_im.neg.div_const 2)).const_mul Complex.I).mul hf.continuous)
  have hcy_c : Continuous (covY0 f) := (cont_of_sm (contDiff_dyc hf)).sub
    (((Complex.continuous_ofReal.comp (Complex.continuous_re.div_const 2)).const_mul Complex.I).mul hf.continuous)
  have hpd_c : Continuous (planarDens b f) :=
    (((continuous_norm.comp hcx_c |>.pow 2).add (continuous_norm.comp hcy_c |>.pow 2)).const_mul b).add
      ((((continuous_const (y := (1 : ℝ))).sub ((continuous_norm.comp hf.continuous).pow 2)).pow 2).div_const 2)
  have hi : IntegrableOn (planarDens b f) (Metric.ball 0 R') :=
    (hpd_c.continuousOn.integrableOn_compact (isCompact_closedBall 0 R')).mono_set Metric.ball_subset_closedBall
  conv_lhs => rw [(Set.union_sdiff_cancel hsub_R').symm]
  exact setIntegral_union disjoint_sdiff_self_right (measurableSet_ball.diff measurableSet_ball)
    (hi.mono_set hsub_R') (hi.mono_set Set.sdiff_subset)

private lemma mv1_magTrans_tail_eq {b R R' : ℝ} (hR : 0 < R) {z₀ : ℂ}
    {u w' : ℂ → ℂ} (hu_cd : ContDiff ℝ sm u) (hw'_cd : ContDiff ℝ sm w')
    (hw'_out : ∀ y, y ∉ Metric.ball z₀ R → w' y = u y) :
    ∫ y in Metric.ball 0 R' \ Metric.ball z₀ R, planarDens b w' y =
    ∫ y in Metric.ball 0 R' \ Metric.ball z₀ R, planarDens b u y :=
  setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun y hy => by
    have hout : y ∉ Metric.closedBall z₀ R ∨ ‖y - z₀‖ = R := by
      by_cases h : R < ‖y - z₀‖; exact Or.inl (by simpa [Metric.mem_closedBall, dist_eq_norm] using h)
      exact Or.inr (le_antisymm (not_lt.mp h) (not_lt.mp (by simpa [Metric.mem_ball, dist_eq_norm] using hy.2)))
    have hdiff_eq : dxc w' y = dxc u y ∧ dyc w' y = dyc u y := by
      rcases hout with hgt | heq
      · have hev : w' =ᶠ[𝓝 y] u :=
          Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hgt) fun x hx =>
            hw'_out x fun hm => hx (Metric.ball_subset_closedBall hm)
        have hcx : ContinuousAt (fun t : ℝ => y + (t : ℂ)) 0 := continuousAt_const.add Complex.continuous_ofReal.continuousAt
        have hevx : ∀ᶠ v in 𝓝 (y + ((0 : ℝ) : ℂ)), w' v = u v := by rwa [Complex.ofReal_zero, add_zero]
        have htx : (fun t : ℝ => w' (y + (t : ℂ))) =ᶠ[𝓝 0] fun t => u (y + (t : ℂ)) := hcx.tendsto.eventually hevx
        have hcy : ContinuousAt (fun t : ℝ => y + Complex.I * (t : ℂ)) 0 :=
          continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
        have hevy : ∀ᶠ v in 𝓝 (y + Complex.I * ((0 : ℝ) : ℂ)), w' v = u v := by rwa [Complex.ofReal_zero, mul_zero, add_zero]
        have hty : (fun t : ℝ => w' (y + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun t => u (y + Complex.I * (t : ℂ)) := hcy.tendsto.eventually hevy
        exact ⟨htx.deriv_eq, hty.deriv_eq⟩
      · have hlim_d : ∀ (g : ℂ → ℂ), Continuous g → (∀ x, R < ‖x - z₀‖ → g x = 0) → g y = 0 := fun g hg h0 => by
          by_contra hnz
          obtain ⟨δ, hδ, hbd⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := y)) _ (norm_pos_iff.mpr hnz)
          set x := z₀ + (((R + δ / 2) / R : ℝ) : ℂ) * (y - z₀)
          have hxd : dist x y < δ := by
            rw [dist_eq_norm, show x - y = ((δ / 2 / R : ℝ) : ℂ) * (y - z₀) by
                dsimp [x]; have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'; push_cast; field_simp [hRc]; ring,
                norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), heq]
            field_simp [hR.ne']; linarith
          have hxgt : R < ‖x - z₀‖ := by
            rw [show x - z₀ = (((R + δ / 2) / R : ℝ) : ℂ) * (y - z₀) by dsimp [x]; ring,
                norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), heq]
            field_simp [hR.ne']; linarith
          have := hbd hxd; rw [h0 x hxgt, dist_zero_left] at this; linarith
        constructor
        · exact sub_eq_zero.mp (hlim_d (fun x => dxc w' x - dxc u x)
            ((cont_of_sm (contDiff_dxc hw'_cd)).sub (cont_of_sm (contDiff_dxc hu_cd))) fun x hx => by
              have hev : w' =ᶠ[𝓝 x] u := Filter.eventually_of_mem
                (Metric.isClosed_closedBall.isOpen_compl.mem_nhds (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx))
                fun v hv => hw'_out v fun hm => hv (Metric.ball_subset_closedBall hm)
              have hcx : ContinuousAt (fun t : ℝ => x + (t : ℂ)) 0 := continuousAt_const.add Complex.continuous_ofReal.continuousAt
              have hevx : ∀ᶠ v in 𝓝 (x + ((0 : ℝ) : ℂ)), w' v = u v := by rwa [Complex.ofReal_zero, add_zero]
              have htx : (fun t : ℝ => w' (x + (t : ℂ))) =ᶠ[𝓝 0] fun t => u (x + (t : ℂ)) := hcx.tendsto.eventually hevx
              exact sub_eq_zero.mpr htx.deriv_eq)
        · exact sub_eq_zero.mp (hlim_d (fun x => dyc w' x - dyc u x)
            ((cont_of_sm (contDiff_dyc hw'_cd)).sub (cont_of_sm (contDiff_dyc hu_cd))) fun x hx => by
              have hev : w' =ᶠ[𝓝 x] u := Filter.eventually_of_mem
                (Metric.isClosed_closedBall.isOpen_compl.mem_nhds (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx))
                fun v hv => hw'_out v fun hm => hv (Metric.ball_subset_closedBall hm)
              have hcy : ContinuousAt (fun t : ℝ => x + Complex.I * (t : ℂ)) 0 :=
                continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
              have hevy : ∀ᶠ v in 𝓝 (x + Complex.I * ((0 : ℝ) : ℂ)), w' v = u v := by rwa [Complex.ofReal_zero, mul_zero, add_zero]
              have hty : (fun t : ℝ => w' (x + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun t => u (x + Complex.I * (t : ℂ)) := hcy.tendsto.eventually hevy
              exact sub_eq_zero.mpr hty.deriv_eq)
    unfold planarDens covX0 covY0; rw [hdiff_eq.1, hdiff_eq.2, hw'_out y hy.2]

private lemma mv1_magTrans_integral_eq {b R : ℝ} (z₀ : ℂ) (f : ℂ → ℂ) (hf : ContDiff ℝ sm f) :
    ∫ z in Metric.ball (0 : ℂ) R, planarDens b (magTrans z₀ f) z =
    ∫ y in Metric.ball z₀ R, planarDens b f y := by
  have hmp : MeasurePreserving (fun z : ℂ => z₀ + z) volume volume := measurePreserving_add_left volume z₀
  have him : (fun z : ℂ => z₀ + z) '' Metric.ball (0 : ℂ) R = Metric.ball z₀ R := by
    ext y; simp [Metric.mem_ball, dist_eq_norm]
  have h1 := hmp.setIntegral_image_emb (measurableEmbedding_addLeft z₀) (planarDens b f) (Metric.ball 0 R)
  rw [him] at h1
  exact (setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ => planarDens_magTrans b z₀ f hf z).trans h1.symm

lemma isPlanarLocalMin_magTrans {b : ℝ} (z₀ : ℂ) {u : ℂ → ℂ}
    (hmin : IsPlanarLocalMin b u) : IsPlanarLocalMin b (magTrans z₀ u) := by
  have hcd_sub : ContDiff ℝ sm (fun y : ℂ => y - z₀) := contDiff_id.sub contDiff_const
  have hcd_add : ContDiff ℝ sm (fun y : ℂ => z₀ + y) := contDiff_const.add contDiff_id
  have hφ_cd : ContDiff ℝ sm (fun y : ℂ => -(z₀.re * y.im - z₀.im * y.re) / 2) :=
    (((contDiff_const.mul Complex.imCLM.contDiff).sub
      (contDiff_const.mul Complex.reCLM.contDiff)).neg).div_const 2
  have hexp_cd : ContDiff ℝ sm (fun y : ℂ =>
      Complex.exp (-Complex.I * (((z₀.re * y.im - z₀.im * y.re) / 2 : ℝ) : ℂ))) := by
    have h1 : ContDiff ℝ sm (fun y : ℂ => (-Complex.I) * ((((z₀.re * y.im - z₀.im * y.re) / 2 : ℝ)) : ℂ)) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (((contDiff_const.mul Complex.imCLM.contDiff).sub
          (contDiff_const.mul Complex.reCLM.contDiff)).div_const 2))
    exact Complex.contDiff_exp.comp h1
  have hu_cd' : ContDiff ℝ sm (magTrans z₀ u) := hexp_cd.mul (hmin.1.comp hcd_add)
  refine ⟨hu_cd', fun R hR w hw hbc => ?_⟩
  let w' : ℂ → ℂ := fun y => Complex.exp (Complex.I * (((z₀.re * (y - z₀).im - z₀.im * (y - z₀).re) / 2 : ℝ) : ℂ)) * w (y - z₀)
  have hφ'_cd : ContDiff ℝ sm (fun y : ℂ => (z₀.re * (y - z₀).im - z₀.im * (y - z₀).re) / 2) :=
    (((contDiff_const.mul (Complex.imCLM.contDiff.comp hcd_sub)).sub
      (contDiff_const.mul (Complex.reCLM.contDiff.comp hcd_sub))).div_const 2)
  have hexp'_cd : ContDiff ℝ sm (fun y : ℂ =>
      Complex.exp (Complex.I * (((z₀.re * (y - z₀).im - z₀.im * (y - z₀).re) / 2 : ℝ) : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hφ'_cd))
  have hw'_cd : ContDiff ℝ sm w' := hexp'_cd.mul (hw.comp hcd_sub)
  have hw'_eq_mt : ∀ z, magTrans z₀ w' z = w z := fun z => by
    dsimp [magTrans, w']; rw [add_sub_cancel_left, ← mul_assoc, ← Complex.exp_add]
    rw [show -Complex.I * (((z₀.re * z.im - z₀.im * z.re) / 2 : ℝ) : ℂ) +
        Complex.I * (((z₀.re * z.im - z₀.im * (z₀.re + z.re - z₀.re)) / 2 : ℝ) : ℂ) = 0 by push_cast; ring,
        Complex.exp_zero, one_mul, add_sub_cancel_left]
  have hw'_out : ∀ y, y ∉ Metric.ball z₀ R → w' y = u y := fun y hy => by
    have h1 := hbc (y - z₀) (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
    dsimp [w']; rw [h1]; dsimp [magTrans]; rw [← mul_assoc, ← Complex.exp_add]
    rw [show Complex.I * (((z₀.re * (y.im - z₀.im) - z₀.im * (y.re - z₀.re)) / 2 : ℝ) : ℂ) +
        -Complex.I * (((z₀.re * (y.im - z₀.im) - z₀.im * (y.re - z₀.re)) / 2 : ℝ) : ℂ) = 0 by ring,
        Complex.exp_zero, one_mul, add_sub_cancel]
  set R' := ‖z₀‖ + R + 1
  have hsub_R' : Metric.ball z₀ R ⊆ Metric.ball (0 : ℂ) R' := fun y hy => by
    rw [Metric.mem_ball, dist_zero_right]
    have := dist_triangle y z₀ 0; simp only [dist_zero_right] at this
    rw [Metric.mem_ball] at hy; dsimp [R']; linarith
  have hmin_big := hmin.2 R' (by positivity) w' hw'_cd fun y hy => hw'_out y fun hm => hy (hsub_R' hm)
  rw [mv1_planarDens_ball_split hsub_R' u hmin.1, mv1_planarDens_ball_split hsub_R' w' hw'_cd,
      mv1_magTrans_tail_eq hR hmin.1 hw'_cd hw'_out] at hmin_big
  have hle : ∫ y in Metric.ball z₀ R, planarDens b u y ≤ ∫ y in Metric.ball z₀ R, planarDens b w' y := by linarith
  rw [mv1_magTrans_integral_eq z₀ u hmin.1, show w = magTrans z₀ w' from (funext hw'_eq_mt).symm,
      mv1_magTrans_integral_eq z₀ w' hw'_cd]
  exact hle

/-- Uniform `C^k` convergence of products on `closedBall 0 R`. -/
lemma iterD_mul_conv {N : ℕ} {R : ℝ} {f g : ℕ → ℂ → ℝ} {f₀ g₀ : ℂ → ℝ}
    (hf : ∀ n, ContDiff ℝ sm (f n)) (hg : ∀ n, ContDiff ℝ sm (g n))
    (hf₀ : ContDiff ℝ sm f₀) (hg₀ : ContDiff ℝ sm g₀)
    (hfc : ∀ p q : ℕ, p + q ≤ N → ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M,
      ∀ w ∈ Metric.closedBall (0 : ℂ) R, |iterD p q (f n) w - iterD p q f₀ w| ≤ ε)
    (hgc : ∀ p q : ℕ, p + q ≤ N → ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M,
      ∀ w ∈ Metric.closedBall (0 : ℂ) R, |iterD p q (g n) w - iterD p q g₀ w| ≤ ε) :
    ∀ p q : ℕ, p + q ≤ N → ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M,
      ∀ w ∈ Metric.closedBall (0 : ℂ) R,
        |iterD p q (fun y => f n y * g n y) w - iterD p q (fun y => f₀ y * g₀ y) w| ≤ ε := by
  intro p q hpq ε hε
  have hbd_f : ∃ Bf : ℝ, 1 ≤ Bf ∧ ∀ i j : ℕ, i ≤ p → j ≤ q →
      ∀ w ∈ Metric.closedBall (0 : ℂ) R, |iterD i j f₀ w| ≤ Bf := by
    choose b hb using fun ij : Fin (p + 1) × Fin (q + 1) =>
      (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
        (cont_of_sm (contDiff_iterD ij.1.val ij.2.val hf₀)).continuousOn
    refine ⟨1 + ∑ ij : Fin (p + 1) × Fin (q + 1), max (b ij) 0,
      by linarith [Finset.sum_nonneg (s := Finset.univ) fun ij _ => le_max_right (b ij) 0],
      fun i j hi hj w hw => ?_⟩
    have h1 := hb (⟨i, by omega⟩, ⟨j, by omega⟩) w hw; rw [Real.norm_eq_abs] at h1
    have h2 : max (b (⟨i, by omega⟩, ⟨j, by omega⟩)) 0 ≤ ∑ ij, max (b ij) 0 :=
      Finset.single_le_sum (fun ij _ => le_max_right (b ij) 0) (Finset.mem_univ _)
    linarith [le_max_left (b (⟨i, by omega⟩, ⟨j, by omega⟩)) 0]
  have hbd_g : ∃ Bg : ℝ, 1 ≤ Bg ∧ ∀ i j : ℕ, i ≤ p → j ≤ q →
      ∀ w ∈ Metric.closedBall (0 : ℂ) R, |iterD i j g₀ w| ≤ Bg := by
    choose b hb using fun ij : Fin (p + 1) × Fin (q + 1) =>
      (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
        (cont_of_sm (contDiff_iterD ij.1.val ij.2.val hg₀)).continuousOn
    refine ⟨1 + ∑ ij : Fin (p + 1) × Fin (q + 1), max (b ij) 0,
      by linarith [Finset.sum_nonneg (s := Finset.univ) fun ij _ => le_max_right (b ij) 0],
      fun i j hi hj w hw => ?_⟩
    have h1 := hb (⟨i, by omega⟩, ⟨j, by omega⟩) w hw; rw [Real.norm_eq_abs] at h1
    have h2 : max (b (⟨i, by omega⟩, ⟨j, by omega⟩)) 0 ≤ ∑ ij, max (b ij) 0 :=
      Finset.single_le_sum (fun ij _ => le_max_right (b ij) 0) (Finset.mem_univ _)
    linarith [le_max_left (b (⟨i, by omega⟩, ⟨j, by omega⟩)) 0]
  obtain ⟨Bf, hBf1, hBf⟩ := hbd_f
  obtain ⟨Bg, hBg1, hBg⟩ := hbd_g
  set S_ch : ℝ := (2 : ℝ) ^ (p + q) + 1
  set δ : ℝ := min 1 (ε / (S_ch * (Bf + Bg + 1)))
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_bd : S_ch * δ * (Bf + Bg + 1) ≤ ε := by
    have hpos_d : 0 < S_ch * (Bf + Bg + 1) := by positivity
    have hmr : δ ≤ ε / (S_ch * (Bf + Bg + 1)) := min_le_right 1 _
    have := (le_div_iff₀ hpos_d).mp hmr
    nlinarith
  choose Mf hMf using fun ij : Fin (p + 1) × Fin (q + 1) =>
    hfc ij.1.val ij.2.val (by omega) δ hδ_pos
  choose Mg hMg using fun ij : Fin (p + 1) × Fin (q + 1) =>
    hgc ij.1.val ij.2.val (by omega) δ hδ_pos
  refine ⟨max (Finset.univ.sup Mf) (Finset.univ.sup Mg), fun n hn w hw => ?_⟩
  rw [iterD_mul p q (hf n) (hg n) w, iterD_mul p q hf₀ hg₀ w, ← Finset.sum_sub_distrib]
  calc |∑ i ∈ Finset.range (p + 1), (∑ j ∈ Finset.range (q + 1),
          (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) * iterD i j (f n) w * iterD (p - i) (q - j) (g n) w -
        ∑ j ∈ Finset.range (q + 1),
          (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) * iterD i j f₀ w * iterD (p - i) (q - j) g₀ w)|
      ≤ ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
          (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) * (δ * (Bf + Bg + 1)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        have hi_le : i ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hj_le : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have ef := hMf (⟨i, by omega⟩, ⟨j, by omega⟩) n (le_trans (Finset.le_sup (Finset.mem_univ _)) (le_trans (le_max_left _ _) hn)) w hw
        have eg := hMg (⟨p - i, by omega⟩, ⟨q - j, by omega⟩) n (le_trans (Finset.le_sup (Finset.mem_univ _)) (le_trans (le_max_right _ _) hn)) w hw
        have hbf := hBf i j hi_le hj_le w hw
        have hbg := hBg (p - i) (q - j) (by omega) (by omega) w hw
        have hfn_bd : |iterD i j (f n) w| ≤ Bf + 1 := by linarith [(abs_sub_abs_le_abs_sub (iterD i j (f n) w) (iterD i j f₀ w)).trans ef]
        have hsub : |(Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) * iterD i j (f n) w * iterD (p - i) (q - j) (g n) w -
            (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) * iterD i j f₀ w * iterD (p - i) (q - j) g₀ w| =
            (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) *
            |iterD i j (f n) w * (iterD (p - i) (q - j) (g n) w - iterD (p - i) (q - j) g₀ w) +
             (iterD i j (f n) w - iterD i j f₀ w) * iterD (p - i) (q - j) g₀ w| := by
          rw [show (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) * iterD i j (f n) w * iterD (p - i) (q - j) (g n) w -
              (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) * iterD i j f₀ w * iterD (p - i) (q - j) g₀ w =
              ((Nat.choose p i : ℝ) * (Nat.choose q j : ℝ)) *
              (iterD i j (f n) w * (iterD (p - i) (q - j) (g n) w - iterD (p - i) (q - j) g₀ w) +
               (iterD i j (f n) w - iterD i j f₀ w) * iterD (p - i) (q - j) g₀ w) by ring,
              abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
        rw [hsub]; refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        nlinarith [abs_nonneg (iterD i j (f n) w), abs_nonneg (iterD (p - i) (q - j) g₀ w)]
    _ = (2 : ℝ) ^ (p + q) * (δ * (Bf + Bg + 1)) := by
        have hfact : ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
            (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) * (δ * (Bf + Bg + 1)) =
            (∑ i ∈ Finset.range (p + 1), (Nat.choose p i : ℝ)) *
            (∑ j ∈ Finset.range (q + 1), (Nat.choose q j : ℝ)) * (δ * (Bf + Bg + 1)) := by
          rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hfact, show ∑ i ∈ Finset.range (p + 1), (Nat.choose p i : ℝ) = (2 : ℝ) ^ p by exact_mod_cast Nat.sum_range_choose p,
            show ∑ j ∈ Finset.range (q + 1), (Nat.choose q j : ℝ) = (2 : ℝ) ^ q by exact_mod_cast Nat.sum_range_choose q,
            pow_add]
    _ ≤ S_ch * δ * (Bf + Bg + 1) := by dsimp [S_ch]; nlinarith [mul_nonneg hδ_pos.le (by linarith : 0 ≤ Bf + Bg + 1)]
    _ ≤ ε := hδ_bd

/-- `iterD` of rotated function `z ↦ f (e * z)` expressed as finite linear combination of `iterD f (e * z)`. -/
lemma iterD_rot_conv {N : ℕ} {R : ℝ} (θ : ℝ) {f : ℕ → ℂ → ℝ} {f₀ : ℂ → ℝ}
    (hf : ∀ n, ContDiff ℝ sm (f n)) (hf₀ : ContDiff ℝ sm f₀)
    (hfc : ∀ p q : ℕ, p + q ≤ N → ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M,
      ∀ w ∈ Metric.closedBall (0 : ℂ) R, |iterD p q (f n) w - iterD p q f₀ w| ≤ ε) :
    ∀ p q : ℕ, p + q ≤ N → ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M,
      ∀ w ∈ Metric.closedBall (0 : ℂ) R,
        |iterD p q (fun z => f n (Complex.exp (Complex.I * (θ : ℂ)) * z)) w -
         iterD p q (fun z => f₀ (Complex.exp (Complex.I * (θ : ℂ)) * z)) w| ≤ ε := by
  set e : ℂ := Complex.exp (Complex.I * (θ : ℂ)) with he_def
  have he_norm : ‖e‖ = 1 := by
    rw [he_def, show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
  have hdx_r : ∀ g : ℂ → ℝ, ContDiff ℝ sm g →
      dx (fun z => g (e * z)) = fun z => e.re * dx g (e * z) + e.im * dy g (e * z) := fun g hg =>
    funext fun z => by
      have hlin : HasDerivAt (fun t : ℝ => e * z + (t : ℂ) * e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const e).const_add (e * z)
      have hfd := (diff_of_sm hg (e * z + ((0 : ℝ) : ℂ) * e)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlin
      rw [Complex.ofReal_zero, zero_mul, add_zero] at hfd
      have heq : (fun t : ℝ => g (e * (z + (t : ℂ)))) = fun t : ℝ => g (e * z + (t : ℂ) * e) :=
        funext fun t => by congr 1; ring
      change deriv (fun t : ℝ => g (e * (z + (t : ℂ)))) 0 = _
      rw [heq, show deriv (fun t : ℝ => g (e * z + (t : ℂ) * e)) 0 = fderiv ℝ g (e * z) e from hfd.deriv,
        show fderiv ℝ g (e * z) e = fderiv ℝ g (e * z) (e.re • (1 : ℂ) + e.im • Complex.I) from
          congrArg _ (by apply Complex.ext <;> simp),
        map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ← dx_eq_fderiv (diff_of_sm hg (e * z)), ← dy_eq_fderiv (diff_of_sm hg (e * z))]
  have hdy_r : ∀ g : ℂ → ℝ, ContDiff ℝ sm g →
      dy (fun z => g (e * z)) = fun z => -e.im * dx g (e * z) + e.re * dy g (e * z) := fun g hg =>
    funext fun z => by
      have hlin : HasDerivAt (fun t : ℝ => e * z + (t : ℂ) * (e * Complex.I)) (e * Complex.I) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (e * Complex.I)).const_add (e * z)
      have hfd := (diff_of_sm hg (e * z + ((0 : ℝ) : ℂ) * (e * Complex.I))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlin
      rw [Complex.ofReal_zero, zero_mul, add_zero] at hfd
      have heq : (fun t : ℝ => g (e * (z + Complex.I * (t : ℂ)))) = fun t : ℝ => g (e * z + (t : ℂ) * (e * Complex.I)) :=
        funext fun t => by congr 1; ring
      change deriv (fun t : ℝ => g (e * (z + Complex.I * (t : ℂ)))) 0 = _
      rw [heq, show deriv (fun t : ℝ => g (e * z + (t : ℂ) * (e * Complex.I))) 0 = fderiv ℝ g (e * z) (e * Complex.I) from hfd.deriv,
        show e * Complex.I = (-e.im) • (1 : ℂ) + e.re • Complex.I by apply Complex.ext <;> simp,
        map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ← dx_eq_fderiv (diff_of_sm hg (e * z)), ← dy_eq_fderiv (diff_of_sm hg (e * z))]
  have hind : ∀ k : ℕ, k ≤ N → ∀ p q : ℕ, p + q = k →
      ∀ (g₁ g₂ : ℂ → ℝ), ContDiff ℝ sm g₁ → ContDiff ℝ sm g₂ →
      ∀ ε > 0, (∀ p' q' : ℕ, p' + q' = k → ∀ w ∈ Metric.closedBall (0 : ℂ) R, |iterD p' q' (fun z => g₁ z - g₂ z) w| ≤ ε / (2 : ℝ) ^ k) →
      ∀ w ∈ Metric.closedBall (0 : ℂ) R,
        |iterD p q (fun z => g₁ (e * z)) w - iterD p q (fun z => g₂ (e * z)) w| ≤ ε := by
    intro k hk; induction k with
    | zero =>
      intro p q hpq g₁ g₂ _ _ ε _ hbd w hw
      have hp : p = 0 := by omega
      have hq : q = 0 := by omega
      subst hp; subst hq
      have h := hbd 0 0 rfl (e * w) (by simpa [Metric.mem_closedBall, dist_zero_right, norm_mul, he_norm] using hw)
      simpa [iterD] using h
    | succ k ih =>
      intro p q hpq g₁ g₂ hg₁ hg₂ ε hε hbd w hw
      have he_r : |e.re| ≤ 1 := (Complex.abs_re_le_norm e).trans_eq he_norm
      have he_i : |e.im| ≤ 1 := (Complex.abs_im_le_norm e).trans_eq he_norm
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q =>
          have hdy_s : ∀ g : ℂ → ℝ, ContDiff ℝ sm g →
              iterD 0 (q + 1) (fun z => g (e * z)) w =
              -e.im * iterD 0 q (fun z => dx g (e * z)) w + e.re * iterD 0 q (fun z => dy g (e * z)) w := fun g hg => by
            have hcdx : ContDiff ℝ sm (fun z => dx g (e * z)) := (contDiff_dx hg).comp (contDiff_const.mul contDiff_id)
            have hcdy : ContDiff ℝ sm (fun z => dy g (e * z)) := (contDiff_dy hg).comp (contDiff_const.mul contDiff_id)
            rw [show iterD 0 (q + 1) (fun z => g (e * z)) = iterD 0 q (dy (fun z => g (e * z))) from (mv1_iterD_dy_eq 0 q _).symm,
                hdy_r g hg,
                congrFun (iterD_add 0 q (contDiff_const.mul hcdx) (contDiff_const.mul hcdy)) w,
                congrFun (iterD_const_mul 0 q (-e.im) hcdx) w,
                congrFun (iterD_const_mul 0 q e.re hcdy) w]
          rw [hdy_s g₁ hg₁, hdy_s g₂ hg₂,
              show (-e.im * iterD 0 q (fun z => dx g₁ (e * z)) w + e.re * iterD 0 q (fun z => dy g₁ (e * z)) w) -
                   (-e.im * iterD 0 q (fun z => dx g₂ (e * z)) w + e.re * iterD 0 q (fun z => dy g₂ (e * z)) w) =
                   -e.im * (iterD 0 q (fun z => dx g₁ (e * z)) w - iterD 0 q (fun z => dx g₂ (e * z)) w) +
                    e.re * (iterD 0 q (fun z => dy g₁ (e * z)) w - iterD 0 q (fun z => dy g₂ (e * z)) w) by ring]
          have h1 := ih (by omega) 0 q (by omega) (dx g₁) (dx g₂) (contDiff_dx hg₁) (contDiff_dx hg₂) (ε / 2) (half_pos hε)
            (fun p' q' hpq' y hy => by
              rw [show (fun z => dx g₁ z - dx g₂ z) = dx (fun z => g₁ z - g₂ z) from funext fun z => (dx_sub hg₁ hg₂ z).symm,
                  ← iterD_dx_comm p' q' (hg₁.sub hg₂)]
              exact (hbd (p' + 1) q' (by omega) y hy).trans_eq (by rw [pow_succ]; ring)) w hw
          have h2 := ih (by omega) 0 q (by omega) (dy g₁) (dy g₂) (contDiff_dy hg₁) (contDiff_dy hg₂) (ε / 2) (half_pos hε)
            (fun p' q' hpq' y hy => by
              rw [show (fun z => dy g₁ z - dy g₂ z) = dy (fun z => g₁ z - g₂ z) from funext fun z => (dy_sub hg₁ hg₂ z).symm,
                  mv1_iterD_dy_eq p' q']
              exact (hbd p' (q' + 1) (by omega) y hy).trans_eq (by rw [pow_succ]; ring)) w hw
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_neg]
          nlinarith [abs_nonneg (iterD 0 q (fun z => dx g₁ (e * z)) w - iterD 0 q (fun z => dx g₂ (e * z)) w),
                     abs_nonneg (iterD 0 q (fun z => dy g₁ (e * z)) w - iterD 0 q (fun z => dy g₂ (e * z)) w)]
      | succ p =>
        have hdx_s : ∀ g : ℂ → ℝ, ContDiff ℝ sm g →
            iterD (p + 1) q (fun z => g (e * z)) w =
            e.re * iterD p q (fun z => dx g (e * z)) w + e.im * iterD p q (fun z => dy g (e * z)) w := fun g hg => by
          have hcdx : ContDiff ℝ sm (fun z => dx g (e * z)) := (contDiff_dx hg).comp (contDiff_const.mul contDiff_id)
          have hcdy : ContDiff ℝ sm (fun z => dy g (e * z)) := (contDiff_dy hg).comp (contDiff_const.mul contDiff_id)
          have hcdg : ContDiff ℝ sm (fun z => g (e * z)) := hg.comp (contDiff_const.mul contDiff_id)
          rw [iterD_dx_comm p q hcdg, hdx_r g hg,
              congrFun (iterD_add p q (contDiff_const.mul hcdx) (contDiff_const.mul hcdy)) w,
              congrFun (iterD_const_mul p q e.re hcdx) w,
              congrFun (iterD_const_mul p q e.im hcdy) w]
        rw [hdx_s g₁ hg₁, hdx_s g₂ hg₂,
            show (e.re * iterD p q (fun z => dx g₁ (e * z)) w + e.im * iterD p q (fun z => dy g₁ (e * z)) w) -
                 (e.re * iterD p q (fun z => dx g₂ (e * z)) w + e.im * iterD p q (fun z => dy g₂ (e * z)) w) =
                 e.re * (iterD p q (fun z => dx g₁ (e * z)) w - iterD p q (fun z => dx g₂ (e * z)) w) +
                 e.im * (iterD p q (fun z => dy g₁ (e * z)) w - iterD p q (fun z => dy g₂ (e * z)) w) by ring]
        have h1 := ih (by omega) p q (by omega) (dx g₁) (dx g₂) (contDiff_dx hg₁) (contDiff_dx hg₂) (ε / 2) (half_pos hε)
          (fun p' q' hpq' y hy => by
            rw [show (fun z => dx g₁ z - dx g₂ z) = dx (fun z => g₁ z - g₂ z) from funext fun z => (dx_sub hg₁ hg₂ z).symm,
                ← iterD_dx_comm p' q' (hg₁.sub hg₂)]
            exact (hbd (p' + 1) q' (by omega) y hy).trans_eq (by rw [pow_succ]; ring)) w hw
        have h2 := ih (by omega) p q (by omega) (dy g₁) (dy g₂) (contDiff_dy hg₁) (contDiff_dy hg₂) (ε / 2) (half_pos hε)
          (fun p' q' hpq' y hy => by
            rw [show (fun z => dy g₁ z - dy g₂ z) = dy (fun z => g₁ z - g₂ z) from funext fun z => (dy_sub hg₁ hg₂ z).symm,
                mv1_iterD_dy_eq p' q']
            exact (hbd p' (q' + 1) (by omega) y hy).trans_eq (by rw [pow_succ]; ring)) w hw
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
        nlinarith [abs_nonneg (iterD p q (fun z => dx g₁ (e * z)) w - iterD p q (fun z => dx g₂ (e * z)) w),
                   abs_nonneg (iterD p q (fun z => dy g₁ (e * z)) w - iterD p q (fun z => dy g₂ (e * z)) w)]
  intro p q hpq ε hε
  refine ⟨Finset.univ.sup fun pq' : Fin (p + q + 1) × Fin (p + q + 1) =>
    (if h : pq'.1.val + pq'.2.val = p + q then (hfc pq'.1.val pq'.2.val (by omega) (ε / (2 : ℝ) ^ (p + q)) (by positivity)).choose else 0),
    fun n hn w hw => hind (p + q) hpq p q rfl (f n) f₀ (hf n) hf₀ ε hε (fun p' q' hpq' y hy => by
      have hm : (⟨p', by omega⟩, ⟨q', by omega⟩) ∈ (Finset.univ : Finset (Fin (p + q + 1) × Fin (p + q + 1))) := Finset.mem_univ _
      have hle := le_trans (Finset.le_sup (f := fun pq' : Fin (p + q + 1) × Fin (p + q + 1) =>
        if h : pq'.1.val + pq'.2.val = p + q then (hfc pq'.1.val pq'.2.val (by omega) (ε / (2 : ℝ) ^ (p + q)) (by positivity)).choose else 0) hm) hn
      rw [dite_eq_left hpq'] at hle
      rw [congrFun (iterD_sub p' q' (hf n) hf₀) y]
      exact (hfc p' q' (by omega) (ε / (2 : ℝ) ^ (p + q)) (by positivity)).choose_spec n hle y hy) w hw⟩

/- Main `MV3` zero-clustering exclusion: if `W_n → ustar` in `C^∞` around `0` where `ustar 0 = 0`,
   there exists `N_*` and `r_* > 0` such that eventually `W_n` has `< N_*` zeros in `closedBall 0 r_*`. -/

end GeoMV1
