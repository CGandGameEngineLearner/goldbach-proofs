import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelCube
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelTensorHeight
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelTensorPrice
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelTensorPrice2
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelTensorPriceMask
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B05
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B09
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HwAssembled

/-!
Coarse module `B10` for `Conjectures.Bsd.UpperFlatsBarrierOfEucV1`
(`L-bsd-upper-flats-barrier-of-euc-v1`).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI.NumberTheory.HeckeWeil.T.Cube.Micro
  OAI.NumberTheory.HeckeWeil.T.Cube.MicroConclusion
  OAI.NumberTheory.HeckeWeil.T.Cube.Pins
  OAI.NumberTheory.HeckeWeil.T.Cube.Proof
  OAI.NumberTheory.HeckeWeil.T.Coffer.Stock
  OAI.NumberTheory.HeckeWeil.T.Coffer.Boiler
  OAI.NumberTheory.HeckeWeil.T.Coffer.Finance
  OAI.NumberTheory.HeckeWeil.T.Coffer.Short
  OAI.NumberTheory.HeckeWeil.T.Coffer.Close
  OAI.NumberTheory.HeckeWeil.T.Exact.Exists
  OAI.NumberTheory.HeckeWeil.T.Parity.Tilt
  OAI.NumberTheory.HeckeWeil.T.Parity.Sublinear
  OAI.NumberTheory.HeckeWeil.T.Parity.Grid
-/


/-! ### OAI.NumberTheory.HeckeWeil.T.Cube.Micro -/
noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Finset CAT
open scoped Classical BigOperators RealInnerProductSpace unitInterval

variable {ι : Type} [Fintype ι]

/-- A mesh with distant tips, large domain, good axiswise Lipschitz bounds,
and coarse distance control relative to tips. -/
structure Frame (v : ι → E) (r b : Batch) (t : ℝ) (X : Type) [MetricSpace X] where
  m : ℕ
  m_le : m ≤ N r b
  twice : N r b ≤ 2 * m
  g : (ι → ℕ) → X
  F : ι → X
  tol : r.h ≤ t
  axis : ∀ x ∈ grid ι m, ∀ i,
    (N r b : ℝ) * dist (g x) (g (x + step i 1)) ≤ ‖v i‖ + t
  geo : ∀ x ∈ box ι m, ∀ i,
    |dist (g x) (F i) - dist (pos v (N r b) x) ((r.n : ℝ) • v i)| ≤ t
  span : ∀ i j, r.h * dist (F i) (F j) ≤ dist (v i) (v j) + t

namespace Frame

variable {v : ι → E} {r b : Batch} {t : ℝ} {X : Type} [MetricSpace X]
variable (D : Frame v r b t X) {x : ι → ℕ} (i j : ι)

include D in
lemma tol_pos : 0 < t := r.hpos.trans_le D.tol

lemma m_pos : 0 < D.m := by
  have := D.twice
  have := N_pos r b
  omega

/-- Upper bound on scaled distance to tip. -/
def reach (v : ι → E) (i : ι) (t : ℝ) : ℝ :=
  ‖v i‖ + t * extent v + t * t

/-- Potential-vs-trend error. -/
def err (v : ι → E) (i : ι) (t : ℝ) : ℝ :=
  t * (reach v i t + reach v i t) + t * (extent v) ^ 2

/-- Potential measuring progress to tip. -/
def pot (i : ι) (x : ι → ℕ) : ℝ :=
  r.h * dist (D.g x) (D.F i) ^ 2

-- Include a constant to absorb the large offset.
/-- Affine approximation to potential on box. -/
def trend (v : ι → E) (r b : Batch) (i : ι) (x : ι → ℕ) : ℝ :=
  r.h * ‖(r.n : ℝ) • v i‖ ^ 2 - 2 * ⟪pos v (N r b) x, v i⟫

lemma reach_and_pot (hx : x ∈ box ι D.m) :
    r.h * dist (D.g x) (D.F i) ≤ reach v i t ∧
    |D.pot i x - trend v r b i x| ≤ err v i t := by
  let u := pos v (N r b) x
  let a := dist u ((r.n : ℝ) • v i)
  let d := dist (D.g x) (D.F i)
  have ha : 0 ≤ a := dist_nonneg
  have hd : 0 ≤ d := dist_nonneg
  have ht := D.tol_pos
  have hr := r.hpos
  have diff : |d - a| ≤ t := D.geo _ hx i
  have hu : ‖u‖ ≤ extent v :=
    norm_pos_self v (N_pos ..) (mem_box.mpr fun k => (mem_box.mp hx k).trans D.m_le)
  have ha' : r.h * a ≤ ‖v i‖ + t * extent v := by
    have h : a ≤ ‖u‖ + r.n * ‖v i‖ := by
      rw [← Real.norm_of_nonneg (show 0 ≤ (r.n : ℝ) from r.pos_real.le), ← norm_smul]
      exact dist_le_norm_add_norm ..
    have e : r.h * ‖u‖ ≤ t * extent v :=
      mul_le_mul D.tol hu (norm_nonneg _) ht.le
    linear_combination e + r.h * h + ‖v i‖ * r.n_mul_h
  have ha'' : r.h * a ≤ reach v i t :=
    ha'.trans (le_add_of_nonneg_right (by positivity))
  have hd' : r.h * d ≤ reach v i t := by
    have e : r.h * (d - a) ≤ t * t :=
      (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) diff) hr.le).trans
        (mul_le_mul_of_nonneg_right D.tol ht.le)
    unfold reach
    linear_combination e + ha'
  refine ⟨hd', ?_⟩
  refine (abs_sub_le _ (r.h * a ^ 2) _).trans (add_le_add ?_ ?_)
  · change |r.h * d ^ 2 - _| ≤ _
    rw [show r.h * d ^ 2 - r.h * a ^ 2 = (d - a) * (r.h * d + r.h * a) by ring,
      abs_mul, abs_of_nonneg (show 0 ≤ r.h * d + r.h * a by positivity)]
    exact mul_le_mul diff (add_le_add hd' ha'') (by positivity) ht.le
  · have e : r.h * a ^ 2 - trend v r b i x = r.h * ‖u‖ ^ 2 := by
      unfold a trend
      rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_right]
      linear_combination -2 * ⟪u, v i⟫ * r.n_mul_h
    rw [e, abs_of_nonneg (by positivity)]
    exact mul_le_mul D.tol (pow_le_pow_left₀ (norm_nonneg _) hu 2) (by positivity) ht.le

/-- Scaled progress towards `F j` in step `i`. -/
def progress (i j : ι) (x : ι → ℕ) : ℝ :=
  N r b * (D.pot j x - D.pot j (x + step i 1))

lemma mean_progress :
    |(𝔼 x ∈ grid ι D.m, D.progress i j x) - 2 * ⟪v i, v j⟫| ≤ 4 * err v j t := by
  rw [← expect_const (grid_nonempty (ι := ι) D.m_pos) (2 * _), ← expect_sub_distrib]
  refine Eq.trans_le ?_ (expect_derivative_bound D.m_pos D.twice i
    (f := fun x => D.pot j x - trend v r b j x)
    (fun _ hx => (D.reach_and_pot _ hx).2))
  congr 1
  apply expect_congr rfl
  intro x _
  unfold progress trend
  rw [pos_add, pos_step, inner_add_left, real_inner_smul_left, Nat.cast_one]
  have hN : (N r b : ℝ) ≠ 0 := by exact_mod_cast (N_pos ..).ne'
  linear_combination 2 * ⟪v i, v j⟫ * (mul_inv_cancel₀ hN)

open Cube.Frame (time n_mul_time)

variable [Space X]

/-- Replacement sites: points on reference chords. -/
def y (x : ι → ℕ) (i : ι) : X := chord (D.g x) (D.F i) (time r b)

/-- Loss from replacement (scaled displacement). -/
def loss (x : ι → ℕ) (i : ι) : ℝ :=
  N r b * dist (D.g (x + step i 1)) (D.y x i)

lemma loss_nonneg (x : ι → ℕ) (i : ι) : 0 ≤ D.loss x i := by unfold loss; positivity

/-- Pairwise distances, scaled back up. -/
def pair (x : ι → ℕ) (i j : ι) : ℝ :=
  N r b * dist (D.y x i) (D.y x j)

lemma pair_nonneg (x : ι → ℕ) (i j : ι) : 0 ≤ D.pair x i j := by unfold pair; positivity

lemma pair_le (x : ι → ℕ) (i j : ι) :
    D.pair x i j ≤ dist (v i) (v j) + t := by
  apply le_trans _ (D.span ..)
  rw [← n_mul_time r b, mul_assoc]
  exact mul_le_mul_of_nonneg_left (dist_chord_tip ..) (by positivity)

/-- Deterministic replacement estimate. Compare to the opposite tip
of the distant chord; write the result in terms of progress. -/
lemma loss_step (hx : x ∈ grid ι D.m) :
    D.loss x i ^ 2 + D.progress i i x ≤ (‖v i‖ + t) ^ 2 + (reach v i t) ^ 2 := by
  have ha := pow_le_pow_left₀ (by positivity) (D.axis _ hx i) 2
  rw [dist_comm] at ha
  have hr := (D.reach_and_pot i (grid_box hx)).1
  rw [← n_mul_time r b] at hr
  have ht := (time r b).property.1
  have hb := pow_le_pow_left₀ (by positivity) hr 2
  have hc : 0 ≤ ((time r b) : ℝ) *
      (N r b * dist (D.g (x + step i 1)) (D.g x)) ^ 2 := by positivity
  unfold loss y progress pot
  rw [← n_mul_time r b]
  linear_combination (N r b : ℝ) ^ 2 *
    cn (D.g x) (D.F i) (time r b) (D.g (x + step i 1)) + ha + hb + hc

/-- Mean replacement loss bound. -/
def lossBound (v : ι → E) (i : ι) (t : ℝ) : ℝ :=
  Real.sqrt ((‖v i‖ + t) ^ 2 + (reach v i t) ^ 2 - 2 * ‖v i‖ ^ 2 + 4 * err v i t)

lemma loss_avg : (𝔼 x ∈ grid ι D.m, D.loss x i) ≤ lossBound v i t := by
  have ne := grid_nonempty (ι := ι) D.m_pos
  have h := expect_mul_sq_le_sq_mul_sq (grid ι D.m)
    (fun x => D.loss x i) (fun _ => 1)
  simp only [mul_one, one_pow, expect_const ne] at h
  refine Real.le_sqrt_of_sq_le (h.trans ?_)
  have hl := expect_le ne (fun x hx => D.loss_step i hx)
  rw [expect_add_distrib] at hl
  have hp := (abs_le.mp (D.mean_progress i i)).1
  rw [real_inner_self_eq_norm_sq] at hp
  linear_combination hl + hp

/-- Polarized progress towards tips. -/
def skew (i j : ι) (x : ι → ℕ) : ℝ :=
  D.progress i i x + D.progress j j x - D.progress i j x - D.progress j i x

omit [Space X] in
lemma skew_avg :
    2 * dist (v i) (v j) ^ 2 - 8 * (err v i t + err v j t) ≤ 𝔼 x ∈ grid ι D.m, D.skew i j x := by
  simp only [skew, expect_sub_distrib, expect_add_distrib]
  rw [dist_eq_norm, norm_sub_sq_real]
  have ii := (abs_le.mp (D.mean_progress i i)).1
  have jj := (abs_le.mp (D.mean_progress j j)).1
  have ij := (abs_le.mp (D.mean_progress i j)).2
  have ji := (abs_le.mp (D.mean_progress j i)).2
  rw [real_inner_self_eq_norm_sq] at ii jj
  rw [real_inner_comm] at ji
  linear_combination ii + jj + ij + ji

lemma skew_le (x : ι → ℕ) :
    D.skew i j x / 2 ≤ (D.loss x i + D.pair x i j + D.loss x j) * (dist (v i) (v j) + t) := by
  let a := D.g (x + step i 1)
  let c := D.g (x + step j 1)
  have he : D.skew i j x / 2 =
      N r b * r.h * cross a c (D.F i) (D.F j) := by
    unfold skew progress pot cross a c
    ring
  have ht := D.tol_pos
  have hr := r.hpos
  calc
    _ ≤ N r b * r.h * (dist a c * dist (D.F i) (D.F j)) :=
      he.trans_le (mul_le_mul_of_nonneg_left (cross_le ..) (by positivity))
    _ = (N r b * dist a c) * (r.h * dist (D.F i) (D.F j)) := by ring
    _ ≤ _ := by
      refine mul_le_mul ?_ (D.span ..) (by positivity) ?_
      · unfold loss pair
        simp only [← mul_add]
        exact mul_le_mul_of_nonneg_left
          ((dist_triangle_right a c (D.y x j)).trans
            (add_le_add_left (dist_triangle a (D.y x i) (D.y x j)) _)) (by positivity)
      · unfold loss pair; positivity

/-- Mean squared discrepancy bound. -/
def pairBound (v : ι → E) (i j : ι) (t : ℝ) : ℝ :=
  let d := dist (v i) (v j)
  (d + t) ^ 2 - d ^ 2 + 2 * t * (d + t) + 2 * (d + t) * (lossBound v i t + lossBound v j t) +
    8 * (err v i t + err v j t)

lemma pair_avg :
    (𝔼 x ∈ grid ι D.m, (D.pair x i j - dist (v i) (v j)) ^ 2) ≤ pairBound v i j t := by
  have ht := D.tol_pos
  let d := dist (v i) (v j)
  have pt (x : ι → ℕ) (_ : x ∈ grid ι D.m) :
      (D.pair x i j - d) ^ 2 + D.skew i j x ≤
      ((d + t) ^ 2 + d ^ 2 + 2 * t * (d + t)) + 2 * (d + t) * (D.loss x i + D.loss x j) := by
    dsimp [d]
    have h := D.pair_le x i j
    linear_combination 2 * D.skew_le i j x +
      pow_le_pow_left₀ (D.pair_nonneg ..) h 2 + 2 * t * h
  have h := expect_le_expect pt
  rw [expect_add_distrib, expect_add_distrib, expect_const (grid_nonempty D.m_pos),
    ← mul_expect, expect_add_distrib] at h
  dsimp only [d] at h
  dsimp only [pairBound]
  linear_combination h + D.skew_avg i j +
    2 * (dist (v i) (v j) + t) * D.loss_avg i + 2 * (dist (v i) (v j) + t) * D.loss_avg j

/-- Geometric error budget for the stencil at x. -/
def bill (x : ι → ℕ) : ℝ :=
  (∑ i, D.loss x i) + ∑ i, ∑ j, (D.pair x i j - dist (v i) (v j)) ^ 2

lemma loss_le_bill (x : ι → ℕ) : (∑ i, D.loss x i) ≤ D.bill x := by
  unfold bill
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

lemma bill_nonneg (x : ι → ℕ) : 0 ≤ D.bill x :=
  (sum_nonneg fun _ _ => D.loss_nonneg ..).trans (D.loss_le_bill x)

lemma pair_le_bill (x : ι → ℕ) (i j : ι) :
    (D.pair x i j - dist (v i) (v j)) ^ 2 ≤ D.bill x := by
  unfold bill
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => D.loss_nonneg ..) ?_
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))
  exact single_le_sum (f := fun k => (D.pair x i k - dist (v i) (v k)) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ j)

/-- Mean bill bound. -/
def billBound (v : ι → E) (t : ℝ) : ℝ :=
  (∑ i, lossBound v i t) + ∑ i, ∑ j, pairBound v i j t

lemma bill_avg : (𝔼 x ∈ grid ι D.m, D.bill x) ≤ billBound v t := by
  simp only [bill, expect_add_distrib, expect_sum_comm]
  exact add_le_add (sum_le_sum fun _ _ => D.loss_avg _)
    (sum_le_sum fun _ _ => sum_le_sum fun _ _ => D.pair_avg ..)

omit [InnerProductSpace ℝ E]

lemma continuous_billBound (v : ι → E) : Continuous (billBound v) := by
  unfold billBound pairBound lossBound err reach
  fun_prop

lemma billBound_zero (v : ι → E) : billBound v 0 = 0 := by
  have herr (i : ι) : err v i 0 = 0 := by simp [err]
  have hl (i : ι) : lossBound v i 0 = 0 := by
    unfold lossBound
    rw [herr]
    unfold reach
    convert Real.sqrt_zero using 1
    congr 1; ring
  simp [billBound, pairBound, herr, hl]

end Frame

end ErhDzBsd.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid

/-! ### OAI.NumberTheory.HeckeWeil.T.Cube.MicroConclusion -/
noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Finset CAT
open scoped Classical BigOperators RealInnerProductSpace unitInterval

variable {ι : Type} [Fintype ι]

/-! ### Constructing frames given anchor data -/

section Setup

variable {X : Type} [MetricSpace X] {r b : Batch} {v : ι → E}

/-- Frame tolerance budget. -/
def tol (v : ι → E) (C h : ℝ) : ℝ :=
  h * (2 * C + 2 + 4 * extent v)

/-- Anchor and reference sites almost have their intended distances.
Ask for high precision to have plenty of control of the finest anchor increments. -/
def Net (v : ι → E) (A : Boundary ι r → X) : Prop :=
  ∀ a b, |dist (A a) (A b) - dist (refPos r v a) (refPos r v b)| ≤ r.h ^ 3

variable {A : Boundary ι r → X}

lemma Net.bound (h : Net v A) (a b) :
    dist (A a) (A b) ≤ dist (refPos r v a) (refPos r v b) + r.h ^ 3 :=
  sub_le_iff_le_add'.mp (abs_le.mp (h a b)).2

omit [InnerProductSpace ℝ E] in
lemma le_tol {C : ℝ} (hc : 0 ≤ C) (v : ι → E) (r : Batch) :
    r.h ≤ tol v C r.h := by
  have hw := extent_nonneg v
  exact le_mul_of_one_le_right r.hpos.le (by linarith)

private lemma Net.frame_aux [Space X] (h : Net v A) {m l : ℕ}
    (hm : m ≤ N r b) (hm2 : N r b ≤ 2 * m)
    (hl : ∃ k : ℕ, l = 2 ^ k)
    (hd : ∃ d, l = d * b.n)
    (pad : m + l ≤ N r b + b.n)
    (vlo : r.h ^ 2 ≤ (l : ℝ) / (N r b))
    (vhi : (l : ℝ) / (N r b) ≤ r.h)
    {C : ℝ} (hc : 0 ≤ C) {f : Mesh ι X}
    (hf : ∀ x ∈ box ι (m + l),
      dist (f x) (A (mark r b x)) ≤ (l / (N r b) : ℝ) * (C * r.h)) :
    ∃ D : Frame v r b (tol v C r.h) X,
      D.m = m ∧ D.F = A ∘ far r ∧ Smooth l f D.g := by
  have hn : (0 : ℝ) < N r b := by exact_mod_cast N_pos ..
  let q := (l : ℝ) / N r b
  have hq : 0 ≤ q := (sq_nonneg _).trans vlo
  have hr := r.hpos
  have hw := extent_nonneg v
  have er (x) (hx : x ∈ box ι (m + l)) :
      refPos r v (mark r b x) = pos v r.side (cell b.n x) := by
    apply ref_anchor
    apply cell_box b.pos
    rw [Nat.add_mul, Nat.one_mul]
    exact mem_box.mpr fun i => (mem_box.mp hx i).trans pad
  have hax : Axis m (N r b) (fun i => ‖v i‖ + tol v C r.h) (fun _ => l) f := by
    obtain ⟨d, he⟩ := hd
    have hqd : q = (d : ℝ) / r.side := by
      rw [show q = (l : ℝ) / N r b from rfl, he, N, Nat.cast_mul, Nat.cast_mul,
        mul_div_mul_right _ _ b.pos_real.ne']
    intro i x hx
    let y := x + step i l
    have hy : y ∈ box ι (m + l) := mem_box.mpr hx
    have hx0 : x ∈ box ι (m + l) :=
      mem_box.mpr fun j => (Nat.le_add_right ..).trans (hx j)
    suffices hxy : dist (f x) (f y) ≤ q * (‖v i‖ + tol v C r.h) by
      calc
        _ ≤ (N r b : ℝ) * (q * (‖v i‖ + tol v C r.h)) :=
          mul_le_mul_of_nonneg_left hxy hn.le
        _ = _ := by rw [← mul_assoc, show q = (l : ℝ) / N r b from rfl, mul_div_cancel₀ _ hn.ne']
    have hh := h.bound (mark r b x) (mark r b y)
    have ey : cell b.n y = cell b.n x + step i d := by
      unfold y
      rw [he, cell_step b.pos]
    rw [er _ hx0, er _ hy, ey, dist_pos_step, ← hqd] at hh
    refine (dist_triangle4 _ (A (mark r b x)) (A (mark r b y)) _).trans ?_
    rw [dist_comm _ (f y)]
    unfold tol
    have slack : 0 ≤ q * r.h * (1 + 4 * extent v) := by positivity
    change ∀ x ∈ _, _ ≤ q * _ at hf
    change _ ≤ q at vlo
    linear_combination hf x hx0 + hh + hf y hy + r.h * vlo + slack
  obtain ⟨g, hg, hs⟩ := smooth hl hax
  refine ⟨⟨m, hm, hm2, g, A ∘ far r, le_tol hc .., hg.fine, ?_, ?_⟩, rfl, rfl, hs⟩
  · intro x hx i
    have hx' : x ∈ box ι (m + l) :=
      mem_box.mpr fun j => (mem_box.mp hx j).trans (Nat.le_add_right ..)
    have ha z (hz : z ∈ box ι (m + l)) :
        dist (refPos r v (mark r b z)) (pos v (N r b) z) ≤ r.h * extent v := by
      rw [er z hz]
      refine (cell_dist b.pos v r.side z).trans ?_
      rw [r.inv_side]
      exact mul_le_mul_of_nonneg_right r.sq_le hw
    have hg0 : dist (g x) (A (mark r b x)) ≤ r.h * (C + 1 + 3 * extent v) := by
      refine hs (fun g => dist (g x) (A (mark r b x)) ≤ _) (fun y hy => ?_)
        (fun u v hu hv => Geoconvex.closedBall _ _ hu hv halfTime)
      have hz := box_add hx hy
      apply (dist_triangle _ (A (mark r b (x + y))) _).trans
      rw [dist_comm _ (A (mark r b x))]
      have dz := ha _ hz
      rw [dist_comm] at dz
      have hxy := dist_triangle4 (refPos r v (mark r b x)) (pos v (N r b) x)
        (pos v (N r b) (x + y)) (refPos r v (mark r b (x + y)))
      linear_combination hf _ hz + (C * r.h) * (vhi.trans r.h_le) +
        h.bound (mark r b x) (mark r b (x + y)) + r.cube_le +
        hxy + ha _ hx' + dz + dist_pos_add v x hy (N r b) + (extent v) * vhi
    calc
      _ ≤ r.h * (C + 1 + 3 * extent v) + (r.h ^ 3 + r.h * extent v) := by
        refine (abs_sub_le _ (dist (A (mark r b x)) (A (far r i))) _).trans (add_le_add
          ((abs_dist_sub_le ..).trans hg0) ?_)
        exact (abs_sub_le _ (dist (refPos r v (mark r b x)) (refPos r v (far r i))) _).trans
          (add_le_add (h ..) ((abs_dist_sub_le ..).trans (ha _ hx')))
      _ ≤ _ := by unfold tol; linear_combination r.cube_le + r.h * hc
  · intro i j
    refine (mul_le_mul_of_nonneg_left (h.bound (far r i) (far r j)) hr.le).trans ?_
    simp only [far, refPos, dist_smul₀, Real.norm_of_nonneg r.pos_real.le]
    rw [mul_add, ← mul_assoc, mul_comm r.h (r.n : ℝ), r.n_mul_h, one_mul]
    exact add_le_add le_rfl
      ((mul_le_of_le_one_right hr.le (r.cube_le.trans r.h_le)).trans (le_tol hc ..))

/-- Frame for the lower price estimate. The field of hidden sites of
a putative bad extension lands close to the anchors; smooth with
a step through many cells to rectify microscopic distances.
-/
lemma Net.lower [Space X] (h : Net v A)
    {C : ℝ} (hc : 0 ≤ C) {f : Mesh ι X}
    (hf : ∀ x ∈ box ι (N r b),
      dist (f x) (A (mark r b x)) ≤ r.h ^ 2 * C) :
    ∃ D : Frame v r b (tol v C r.h) X,
      D.m = core r b ∧ D.F = A ∘ far r ∧ Smooth (L r b) f D.g := by
  refine h.frame_aux (core_le ..) (core_twice ..) (L_pow ..)
    ⟨r.n, rfl⟩ (by rw [core_L]; omega) (by rw [L_div_N]; exact r.sq_le)
    (L_div_N ..).le hc ?_
  rw [core_L, L_div_N]
  exact fun x hx => (hf x hx).trans_eq (by ring)

/-- Frame for the upper price estimate. Interpolate directly on the
anchors by smoothing with a step of one cell. -/
lemma Net.upper [Space X] (h : Net v A) (b : Batch)
    {C : ℝ} (hc : 0 ≤ C) :
    ∃ D : Frame v r b (tol v C r.h) X,
      D.m = N r b ∧ D.F = A ∘ far r ∧ Smooth b.n (A ∘ mark r b) D.g := by
  refine h.frame_aux le_rfl (by omega) b.pow ⟨1, (one_mul _).symm⟩ le_rfl
    (cell_div_N ..).ge ((cell_div_N ..).trans_le r.sq_le) hc ?_
  intro x _
  rw [Function.comp_apply, dist_self]
  have := r.hpos
  positivity

end Setup

end ErhDzBsd.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid

/-! ### OAI.NumberTheory.HeckeWeil.T.Cube.Pins -/
noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Tensor TensorPrice Finset Filter Topology
open Geodesic (Geometry)
open scoped Classical

variable {K ι : Type} [Field K] [Fintype ι] {r b : Batch}

namespace Challenge

variable (c : Challenge (E := E) K ι)

/-- Challenge reference price. -/
def price : Price K ι := c.H.pull c.v

/-- Boundary reference price. -/
def ref (r) := c.H.pull (refPos r c.v)

/-- Boundary price close to reference tests. -/
structure Near (p : Price K (Boundary ι r)) : Prop where
  pairs (i j) : |p.d i j - dist (refPos r c.v i) (refPos r c.v j)| ≤ r.h ^ 3
  estimate : |baseline p - baseline (c.ref r)| ≤ 1 / 8
  remote (W) : W ∈ c.L → r.h * p.pull (far r) W ≤ c.price W + c.η

lemma ref_remote [Laws] [Geometry K] (r) (W) :
    r.h * (c.ref r).pull (far r) W = c.price W := by
  rw [ref, ← Price.pull_comp]
  have e : refPos r c.v ∘ far r = fun i => (r.n : ℝ) • c.v i := rfl
  rw [e, c.base.homog.place r.pos_real.le, ← mul_assoc, mul_comm r.h,
    r.n_mul_h, one_mul, price]

private lemma eventually_abs {A : Type*} [TopologicalSpace A] (x : A) {f : A → ℝ}
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, |f y - f x| ≤ ε :=
  (hf.tendsto x).eventually (Metric.closedBall_mem_nhds _ hε)

lemma nhds [Laws] [Geometry K] (r) : ∀ᶠ p in 𝓝 (c.ref r), c.Near p := by
  have hp : ∀ᶠ p in 𝓝 (c.ref r), ∀ i j,
      |p.d i j - dist (refPos r c.v i) (refPos r c.v j)| ≤ r.h ^ 3 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    rw [← c.base.dist, ← Price.d_pull]
    exact eventually_abs _ (Price.continuous_d i j) (pow_pos r.hpos _)
  have h : ∀ᶠ p in 𝓝 (c.ref r), ∀ W ∈ c.L, r.h * p.pull (far r) W ≤ c.price W + c.η := by
    refine (eventually_all_finset _).mpr fun W _ => ?_
    have cont : Continuous (fun p : Price K (Boundary ι r) => r.h * p.pull (far r) W) :=
      continuous_const.mul (Price.continuous_eval _)
    exact (cont.tendsto _).eventually
      (ge_mem_nhds (by rw [c.ref_remote]; exact lt_add_of_pos_right _ c.pos))
  filter_upwards [hp, eventually_abs (c.ref r) continuous_baseline (ε := 1 / 8) (by norm_num), h]
    with p hp' hb h'
  exact ⟨hp', hb, h'⟩

/-- Outline from this challenge and coarse mesh. -/
abbrev outline [Nontrivial E] [Laws] [Geometry K] (r : Batch) : Outline c.H where
  B := Boundary ι r
  b := refPos r c.v
  unit := ⟨_, _, ref_unit ..⟩
  U := {p | c.Near p}
  nhds := c.nhds r
  β := baseline (c.ref r)
  nonneg := baseline_nonneg _
  C := budget ι r

/-- Coefficient of allowed distance to designated anchor, in bin units. -/
def allowance : ℝ :=
  Fintype.card (Corner ι) * (extent c.v + 1) + c.price c.T

omit [InnerProductSpace ℝ E] in
lemma allowance_nonneg : 0 ≤ c.allowance := by
  have := extent_nonneg c.v
  have := c.price.nonneg c.T
  unfold allowance; positivity

variable {c}

lemma Near.pins_bound [Laws] {p : Price K (Boundary ι r)} (h : c.Near p) (i) :
    p.width (pins i) ≤ r.h ^ 2 * (Fintype.card (Corner ι) * (extent c.v + 1)) := by
  refine (Laws.width_star p _ (anchor r i.val)).trans ?_
  calc
    _ ≤ ∑ _ : Corner ι, (r.h ^ 2 * extent c.v + r.h ^ 2) := by
      apply sum_le_sum
      intro z _
      refine (sub_le_iff_le_add'.mp (abs_le.mp (h.pairs _ _)).2).trans ?_
      exact add_le_add (ref_pins c.v i z)
        (pow_le_pow_of_le_one r.hpos.le r.h_le (by decide : 2 ≤ 3))
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

lemma Near.close [Laws] {q : Price K (Sites ι r b)} (h : c.Near (q.pull Sum.inl))
    (low : q (scaffold K ι r b).obj ≤
      J ι r b * (baseline (q.pull Sum.inl) + c.price c.T)) (x : Hidden ι r b) :
    q.d (.inr x) (.inl (mark r b x.val)) ≤ r.h ^ 2 * c.allowance := by
  let i : Cell ι r := ⟨_, cell_box b.pos x.2⟩
  have w : q.width (span b i) ≤ r.h ^ 2 * c.allowance := by
    rw [allowance, mul_add]
    exact (sub_le_iff_le_add'.mp (width_gap q low i)).trans (add_le_add (h.pins_bound _) le_rfl)
  change q.d _ (.inl (anchor r i.val)) ≤ _
  rw [← pins_zero]
  exact (Laws.d_width q (span b i) (.inr ⟨x, rfl⟩) (.inl boxZero)).trans w

lemma Near.net {X : Type} [MetricSpace X] {p : Price K X} (e : p.d = dist)
    {A : Boundary ι r → X} (h : c.Near (p.pull A)) : Net c.v A := by
  intro a b
  rw [← e, ← Price.d_pull]
  exact h.pairs ..

end Challenge

end ErhDzBsd.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid

/-! ### OAI.NumberTheory.HeckeWeil.T.Cube.Proof -/
namespace ErhDzBsd.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Tensor TensorPrice CAT Finset Filter Topology
open Geodesic (Geometry)
open scoped Classical BigOperators

namespace Challenge

variable {K ι : Type} [Field K] [Fintype ι]

/-- Requirements on coefficient A and coarse grid r. -/
structure Ready (c : Challenge (E := E) K ι) (A : ℝ) (r : Batch) : Prop where
  nn : 0 ≤ A
  motion {X : Type} (p : Price K X) (f g : ι → X) {W} :
    W ∈ c.L → p.pull f W ≤ p.pull g W + (∑ i, p.d (f i) (g i)) * A
  pay : c.price c.T ≤ c.η ^ 2 * A
  small : Frame.billBound c.v (tol c.v c.allowance r.h) * A ≤ 1 / 4
  core :
    c.price c.T - 3 / 4 ≤ (1 - r.h) ^ Fintype.card ι * (c.price c.T - 1 / 2)

omit [InnerProductSpace ℝ E] in
lemma prep [Laws] (c : Challenge (E := E) K ι) : ∃ A r, Ready c A r := by
  choose m nn move using fun W : Obj K ι => obj_motion W
  let A := max (∑ W ∈ c.L, m W) (c.price c.T / c.η ^ 2)
  let fee h := Frame.billBound c.v (tol c.v c.allowance h) * A
  let floor h := ((1 : ℝ) - h) ^ Fintype.card ι * (c.price c.T - 1 / 2)
  have f₀ : fee 0 = 0 := by simp [fee, tol, Frame.billBound_zero]
  have hi : c.price c.T - 3 / 4 < floor 0 := by simp [floor]; norm_num
  have lim (f : ℝ → ℝ) (hf : Continuous f) :
      Tendsto (fun k => f (Batch.of k).h) atTop (𝓝 (f 0)) :=
    (hf.tendsto _).comp Batch.tendsto_h
  obtain ⟨k, hs, hc⟩ := (((lim fee (by
    unfold fee tol
    exact ((Frame.continuous_billBound c.v).comp (continuous_id.mul continuous_const)).mul continuous_const)).eventually
    (ge_mem_nhds (show fee 0 < 1 / 4 by rw [f₀]; norm_num))).and
    ((lim floor (by unfold floor; fun_prop)).eventually (le_mem_nhds hi))).exists
  refine ⟨A, Batch.of k, ⟨?_, ?_, ?_, hs, hc⟩⟩
  · exact (sum_nonneg (fun W _ => nn W)).trans (le_max_left ..)
  · intro X p f g W hW
    exact (move W p f g).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((single_le_sum (fun x _ => nn x) hW).trans (le_max_left ..))
      (sum_nonneg fun _ _ => p.d_nonneg ..)))
  · rw [← div_le_iff₀' (pow_pos c.pos _)]
    exact le_max_right ..

variable [Laws] [Geometry K] {c : Challenge (E := E) K ι} {A : ℝ} {r b : Batch}

/-- Microscopic prices on a regularized stencil, with small mean error. -/
lemma Ready.frame (ok : Ready c A r)
    {X : Type} [MetricSpace X] [Space X] {p : Price K X} (e : p.d = dist)
    {a : Boundary ι r → X} (near : c.Near (p.pull a))
    (D : Frame c.v r b (tol c.v c.allowance r.h) X)
    (hF : D.F = a ∘ far r) :
    ∃ err : (ι → ℕ) → ℝ, (∀ x, 0 ≤ err x) ∧
      (𝔼 x ∈ grid ι D.m, err x) ≤ 1 / 2 ∧
      ∀ x,
        c.price c.T ≤ N r b * p.pull (stencil D.g x) c.T + err x ∧
        ∀ W ∈ c.L, N r b * p.pull (stencil D.g x) W ≤ c.price W + err x := by
  refine ⟨fun x => 1 / 4 + D.bill x * A, fun x => add_nonneg (by norm_num)
    (mul_nonneg (D.bill_nonneg x) ok.nn), ?_, ?_⟩
  · rw [expect_add_distrib, expect_const (grid_nonempty D.m_pos), ← expect_mul]
    have := (mul_le_mul_of_nonneg_right D.bill_avg ok.nn).trans ok.small
    linarith only [this]
  intro x
  let q := p.scale (N r b) (by positivity)
  let f := stencil D.g x
  let g := D.y x
  -- Price upper bounds for the chord positions.
  have up W (hW : W ∈ c.L) : q.pull g W ≤ c.price W + c.η := by
    have t := Geodesic.chord p e (fun _ => D.g x) D.F (Cube.Frame.time r b) W
    rw [show p.pull (fun _ => D.g x) W = 0 from Laws.colocate .., mul_zero, zero_add] at t
    refine (mul_le_mul_of_nonneg_left t (show (0 : ℝ) ≤ N r b by positivity)).trans ?_
    rw [← mul_assoc, Cube.Frame.n_mul_time, hF, Price.pull_comp]
    exact near.remote _ hW
  have d i j : q.d i j = N r b * dist i j := by rw [← e]; rfl
  have bill : (∑ i, q.d (f i) (g i)) * A ≤ D.bill x * A := by
    simp_rw [d]
    exact mul_le_mul_of_nonneg_right (D.loss_le_bill x) ok.nn
  constructor
  · change c.price c.T ≤ q.pull f c.T + _
    rcases le_total (D.bill x) (c.η ^ 2) with small | big
    · -- The scaled-back chord configuration passes the finite test.
      have l : c.price c.T - 1 / 8 ≤ q.pull g c.T := by
        refine c.cert _ (fun i j => ?_) up
        rw [Price.d_pull, d]
        exact le_of_sq_le_sq (by rw [sq_abs]; exact (D.pair_le_bill x i j).trans small) c.pos.le
      have h := ok.motion q g f c.target
      simp_rw [show ∀ i, q.d (g i) (f i) = q.d (f i) (g i)
        from fun _ => (Geometry.wirelaws q).comm ..] at h
      linarith only [bill, l, h]
    · -- Outlier; charge the entire target.
      linarith only [ok.pay.trans (mul_le_mul_of_nonneg_right big ok.nn),
        (q.pull f).nonneg c.T]
  · intro W hW
    change q.pull f W ≤ _
    linarith only [ok.motion q f g hW, up W hW, c.le, bill]

variable [Nonempty ι]

omit [Laws] in
lemma tiles_real (r b : Batch) :
    (#(grid ι (N r b)) : ℝ) = N r b * (J ι r b : ℝ) := by
  rw [← Fintype.card_coe]
  exact_mod_cast tiles (ι := ι) r b

omit [Laws] in
lemma core_real (r b : Batch) :
    (#(grid ι (Cube.core r b)) : ℝ) =
      N r b * (J ι r b : ℝ) * (1 - r.h) ^ Fintype.card ι := by
  rw [← tiles_real, card_grid, card_grid, Nat.cast_pow, Nat.cast_pow,
    ← mul_pow, ← core_div_N r b, mul_div_cancel₀ _ (by exact_mod_cast (N_pos ..).ne')]

omit [Nonempty ι] in
lemma hull (q : Price K (Sites ι r b)) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Space X) (p : Price K X)
      (a : Boundary ι r → X) (f : Mesh ι X),
      p.d = dist ∧ p.pull (fill b a f) = q := by
  obtain ⟨X, _, _, p, t, e, h⟩ := Geodesic.realize q
  let a := t ∘ Sum.inl
  let f x := t (.inr (clip _ x))
  refine ⟨X, inferInstance, inferInstance, p, a, f, e, ?_⟩
  have eq : fill b a f = t := by
    ext i
    cases i with
    | inl => rfl
    | inr x =>
      change t (.inr (clip _ x.val)) = _
      rw [clip_val]
  rwa [eq]

/-- Tile lower bound given moderate scaffold excess. -/
lemma Ready.tile_bound (ok : Ready c A r) (q : Price K (Sites ι r b))
    (h : c.Near (q.pull Sum.inl))
    (cheap : q (scaffold K ι r b).obj ≤
      J ι r b * (baseline (q.pull Sum.inl) + c.price c.T)) :
    J ι r b * (c.price c.T - 3 / 4) ≤
      ∑ x : Tile ι r b, q ((device K ι r b).place x c.T) := by
  obtain ⟨X, _, _, p, a, f, e, rfl⟩ := hull q
  have near : c.Near (p.pull a) := by rwa [boundary_fill] at h
  have close : ∀ x ∈ box ι (N r b),
      dist (f x) (a (mark r b x)) ≤ r.h ^ 2 * c.allowance := by
    intro x hx
    have t := h.close cheap (⟨x, hx⟩ : Hidden ι r b)
    rw [Price.d_pull, e] at t
    exact t
  obtain ⟨D, hm, hF, smooth⟩ := (near.net e).lower c.allowance_nonneg close
  obtain ⟨err, _, avg, good⟩ := ok.frame e near D hF
  let price x := p.pull (stencil D.g x) c.T
  have lo : c.price c.T - 1 / 2 ≤ N r b * 𝔼 x ∈ grid ι D.m, price x := by
    have hl := expect_le_expect (s := grid ι D.m) (fun x _ => (good x).1)
    rw [expect_const (grid_nonempty D.m_pos), expect_add_distrib, ← mul_expect] at hl
    exact sub_le_iff_le_add.mpr (hl.trans (add_le_add le_rfl avg))
  calc
    _ ≤ J ι r b * ((1 - r.h) ^ Fintype.card ι * (N r b * 𝔼 x ∈ grid ι D.m, price x)) :=
      mul_le_mul_of_nonneg_left (ok.core.trans
        (mul_le_mul_of_nonneg_left lo (pow_nonneg (sub_nonneg.mpr r.h_le) _))) (by positivity)
    _ = ∑ x ∈ grid ι D.m, price x := by
      rw [← card_mul_expect, hm, core_real]
      ring
    _ ≤ ∑ x ∈ grid ι (N r b), p.pull (stencil f x) c.T :=
      smooth.sum e (by rw [hm, core_L]) c.T
    _ = _ := by
      rw [← sum_attach]
      exact sum_congr rfl fun x _ => (tile_fill p a f x c.T).symm

lemma Ready.lower (ok : Ready c A r) (q : Price K (Sites ι r b))
    (h : c.Near (q.pull Sum.inl)) :
    J ι r b * (baseline (c.ref r) + c.price c.T - 1) ≤
      q (scaffold K ι r b).obj + ∑ x : Tile ι r b, q ((device K ι r b).place x c.T) := by
  have est := (abs_le.mp h.estimate).1
  rcases le_total (q (scaffold K ι r b).obj)
      (J ι r b * (baseline (q.pull Sum.inl) + c.price c.T)) with cheap | expensive
  · refine le_trans ?_ (add_le_add (expense_ge q) (ok.tile_bound q h cheap))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [est]) (by positivity)
  · refine le_add_of_le_of_nonneg (le_trans ?_ expensive) (sum_nonneg fun _ _ => q.nonneg _)
    exact mul_le_mul_of_nonneg_left (by linarith only [est]) (by positivity)

lemma Ready.good [Nontrivial E] (ok : Ready c A r) (b) :
    Good (c.outline r) c.v c.T c.L (device K ι r b) where
  sparse := sparse ..
  rough f p := rough f p
  lower := ok.lower
  upper := by
    intro B' _ f q h
    change Boundary ι r → B' at f
    change c.Near (q.pull f) at h
    have : Nonempty B' := ⟨f (anchor r 0)⟩
    obtain ⟨X, _, _, p, k, e, rfl⟩ := Geodesic.realize q
    rw [← Price.pull_comp] at h
    obtain ⟨D, hm, hF, smooth⟩ := (h.net e).upper b c.allowance_nonneg
    obtain ⟨err, nn, avg, good⟩ := ok.frame e h D hF
    let F : B' ⊕ Hidden ι r b → X := Sum.elim k (fun x => D.g x.val)
    refine ⟨p.pull F, (Price.pull_comp ..).symm, ?_⟩
    have eq : (p.pull F).pull (Sum.map f id) = p.pull (fill b (k ∘ f) D.g) := by
      rw [← Price.pull_comp]
      congr 1
      funext i
      cases i <;> rfl
    rw [eq]
    refine ⟨?_, fun x : Tile ι r b => err x.val, fun x => nn _, ?_, ?_⟩
    · refine (smooth.expense e).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      change _ ≤ baseline (c.ref r) + 1
      linarith only [(abs_le.mp h.estimate).2]
    · refine le_trans (sum_attach (grid ι (N r b)) err).le ?_
      change _ ≤ (N r b : ℝ) * (J ι r b : ℝ)
      rw [← tiles_real, ← hm, ← card_mul_expect]
      exact mul_le_of_le_one_right (by positivity) (avg.trans (by norm_num))
    · intro x W hW
      rw [tile_fill]
      exact (good x.val).2 W hW

lemma wins [Nontrivial E] (c : Challenge (E := E) K ι) : c.Won := by
  obtain ⟨_, r, ok⟩ := prep c
  refine ⟨c.outline r, fun t => ?_⟩
  obtain ⟨b, hb⟩ := Batch.exists_ge t
  exact ⟨device K ι r b, hb.trans (n_le_N ..), ok.good b⟩

end Challenge

theorem square [Nontrivial E] {K : Type} [Field K] [Laws] [Geometry K]
    {H : Price K E} (h : Base H) : Square H :=
  reduction Challenge.wins h

end ErhDzBsd.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid

/-! ### OAI.NumberTheory.HeckeWeil.T.Coffer.Stock -/
/-!
# Stock up

Through batching, we cash a finite alphabet of bonds:
words become liquid, at per-copy mass and overhead losses
as small as desired, with payouts from a finitely generated
inventory. Then take the nonnegative weight cut.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

open Tensor TensorPrice
open scoped Classical
open Filter Multiplicative

/-- A payout token: length, object and weight. -/
abbrev Token (K S : Type) [Field K] :=
  (Multiplicative ℕ × Obj K S) × Multiplicative ℤ

variable {K S : Type} [Field K] {I : Type*}

/-- Issue a token. -/
abbrev issue (n : ℕ) (x : Obj K S) (j : ℤ) : Token K S :=
  ((ofAdd n, x), ofAdd j)

/-- Tokens meeting the price cut; only unit object at zero length. -/
def Policy.bank (P : Policy K S I) (b : I → ℝ) : Submonoid (Token K S) where
  carrier := {t | P.within (fun i => toAdd t.1.1 * b i) t.1.2 (toAdd t.2) ∧
    (toAdd t.1.1 = 0 → t.1.2 = 1)}
  one_mem' := by
    refine ⟨fun i => ?_, fun _ => rfl⟩
    change P.price i 1 + _ ≤ _
    simp
  mul_mem' := by
    rintro ⟨⟨n, x⟩, j⟩ ⟨⟨m, y⟩, k⟩ ⟨h, hx⟩ ⟨g, hy⟩
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, Int.cast_add, Nat.cast_add]
      linarith only [h i, g i, (P.price i).mul_le x y]
    · change toAdd (n * m) = 0 → x * y = 1
      rw [toAdd_mul]
      intro e
      rcases Nat.add_eq_zero_iff.mp e with ⟨a, b⟩
      exact (congrArg₂ (· * ·) (hx a) (hy b)).trans (one_mul _)

/-- Payouts from an inventory, at a given length. -/
def issues (M : Submonoid (Token K S)) (n : ℕ) : Accept K S :=
  fun x j => issue n x j ∈ M

variable [NumberField K] [Ports K]

private def reserve (P : Policy K S I) (b : I → ℝ)
    (s : Set (Token K S)) : Submonoid (Token K S) :=
  Submonoid.closure (s ∩ P.bank b)

private def Cashable (P : Policy K S I) (b : I → ℝ) (a δ : ℝ)
    (t : Multiplicative ℕ × Obj K S) (s : Set (Token K S)) (c : ℝ) : Prop :=
  let n := toAdd t.1
  Liquid t.2 (n * a + (n * δ + c)) (n * δ + c) (issues (reserve P b s) n)

private lemma batch (P : Policy K S I) (b : I → ℝ) (a δ : ℝ) :
    Batch (Cashable P b a δ) where
  mono h hs le := by
    unfold Cashable at *
    exact h.mono (by gcongr) (by gcongr)
      (fun _ _ hx => Submonoid.closure_mono (Set.inter_subset_inter_left _ hs) hx)
  one := by
    simp only [Cashable, Prod.snd_one, Prod.fst_one, toAdd_one, Nat.cast_zero,
      zero_mul, add_zero]
    exact Liquid.one (Submonoid.one_mem _)
  mul hx hy := by
    simp only [Cashable, Prod.snd_mul, Prod.fst_mul, toAdd_mul, Nat.cast_add, add_mul] at *
    rw [add_add_add_comm (_ * δ), add_add_add_comm (_ * a)]
    exact hx.mul hy (fun _ _ _ _ hr hs _ => Submonoid.mul_mem _ hr hs)

variable {P : Policy K S I} {b : I → ℝ} {a δ : ℝ}

private lemma cash {n : ℕ} {x : Obj K S} {e c : ℝ}
    (hn : 0 < n)
    (h : Liquid x (n * a + e) e (P.within (fun i => n * b i)))
    (le : e ≤ n * δ + c) :
    ∃ s, s.Finite ∧ Cashable P b a δ (ofAdd n, x) s c := by
  have key : ∀ᶠ s : Finset (Token K S) in atTop,
      Liquid x (n * a + e) e (issues (reserve P b s) n) := by
    apply h.finite_mono
    intro y j _ hy
    filter_upwards [eventually_finset_mem_atTop (issue n y j)] with s hs
    exact Submonoid.subset_closure ⟨hs, hy, fun z => (hn.ne' z).elim⟩
  obtain ⟨s, hs⟩ := key.exists
  exact ⟨s, s.finite_toSet, hs.mono (add_le_add_right le _) le (fun _ _ => id)⟩

/-- Uniform inventory funding words at the stated liquidity, up to
a per-unit charge δ and a constant charge. -/
theorem stock [Finite S] {A : Alpha K S} (hf : A.Finite)
    (hb : ∀ n x, (n, x) ∈ A → Bond P x (n * a) (fun i => n * b i))
    (hd : 0 < δ) :
    ∃ M : Submonoid (Token K S), M.FG ∧ M ≤ P.bank b ∧
      ∃ c : ℝ, ∀ n, ∀ x ∈ Words A n,
        Liquid x (n * a + (n * δ + c)) (n * δ + c) (issues M n) := by
  refine (fun H => ?_) ((batch P b a δ).uniformly
    (Alpha.generators_finite hf) ?_ ?_)
  · obtain ⟨s, fs, c, g⟩ := H
    refine ⟨reserve P b s, ?_,
      Submonoid.closure_le.mpr Set.inter_subset_right,
      c, fun n x hx => g (ofAdd n, x) (words_iff.mp hx)⟩
    have f := fs.inter_of_left (P.bank b)
    let gen : Finset (reserve P b s) :=
      insert ⟨1, one_mem _⟩ (f.toFinset.subtype (· ∈ reserve P b s))
    refine ⟨gen, ?_⟩
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    induction hx using Submonoid.closure_induction with
    | mem y hy =>
      exact Subsemigroup.subset_closure (Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (by simpa [f.mem_toFinset] using hy)))
    | one =>
      exact Subsemigroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    | mul _ _ _ _ ih1 ih2 =>
      exact Subsemigroup.mul_mem _ (ih1 trivial) (ih2 trivial)
  · rintro _ ⟨⟨n, x⟩, ⟨hx, hn⟩, rfl⟩
    obtain ⟨c, h⟩ := (hb n x hx).liquid
    obtain ⟨s, fs, g⟩ := cash (δ := δ) (c := c) hn h
      (le_add_of_nonneg_left (by positivity))
    exact ⟨s, fs, c, g⟩
  · rintro _ ⟨⟨n, x⟩, ⟨hx, hn⟩, rfl⟩
    change 0 < n at hn
    obtain ⟨m, hm, h⟩ := (hb n x hx).liquid_pow
      (by positivity : (0 : ℝ) < n * δ)
    simp only [← mul_assoc (m : ℝ), ← Nat.cast_mul] at h
    obtain ⟨s, fs, g⟩ := cash (δ := δ) (c := 0) (Nat.mul_pos hm hn) h
      (by rw [Nat.cast_mul, add_zero]; exact le_of_eq (by ring))
    refine ⟨s, fs, m, hm, ?_⟩
    have eq : (ofAdd n, x) ^ m = (ofAdd (m * n), x ^ m) :=
      Prod.ext (ofAdd_nsmul m n).symm rfl
    rw [eq]
    exact g

omit [NumberField K] [Ports K] in
/-- Nonnegative-weight payouts from the stock have a uniform finite
alphabet at the target prices. -/
theorem withdraw {M : Submonoid (Token K S)}
    (fg : M.FG) (ok : M ≤ P.bank b) :
    ∃ B : Alpha K S, B.Finite ∧
      (∀ n x, (n, x) ∈ B → ∀ i, P.price i x ≤ n * b i) ∧
      ∀ n x j, issues M n x j → 0 ≤ j → x ∈ Words B n := by
  let w : Token K S →* _ := MonoidHom.snd _ _
  obtain ⟨s, hs⟩ := fg_cut w fg
  let s' : Set (Token K S) := Subtype.val '' (s : Set (cut w M))
  let B : Alpha K S := (fun t => (toAdd t.1.1, t.1.2)) '' s'
  have good (t) (ht : t ∈ s') :
      t ∈ P.bank b ∧ 0 ≤ toAdd t.2 := by
    obtain ⟨⟨t', ht'⟩, _, rfl⟩ := ht
    exact ⟨ok ht'.1, ht'.2⟩
  refine ⟨B, (s.finite_toSet.image Subtype.val).image _, ?_, ?_⟩
  · rintro n x ⟨t, ht, e⟩ i
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨⟨h, _⟩, pos⟩ := good t ht
    refine le_trans ?_ (h i)
    exact le_add_of_nonneg_right (mul_nonneg (P.nonneg _) (by exact_mod_cast pos))
  · have all (t : cut w M) : t.val.1.2 ∈ Words B (toAdd t.val.1.1) := by
      have hm : t ∈ (⊤ : Subsemigroup (cut w M)) := trivial
      rw [← hs] at hm
      induction hm using Subsemigroup.closure_induction with
      | mem u hu =>
        have hu' : u.val ∈ s' := ⟨u, hu, rfl⟩
        rcases Nat.eq_zero_or_pos (toAdd u.val.1.1) with hz | hp
        · rw [(good u.val hu').1.2 hz, hz]; exact word_one
        · exact word_single ⟨u.val, hu', rfl⟩ hp
      | mul _ _ _ _ h k => exact word_mul h k
    exact fun n x j h hj => all ⟨issue n x j, h, hj⟩

/-- Cash a funded ticket using a single finite alphabet (uniform as
power varies), with small overhead rate. -/
theorem redeem [Finite S] {A : Alpha K S} (hf : A.Finite)
    (hb : ∀ n x, (n, x) ∈ A → Bond P x (n * a) (fun i => n * b i))
    (r : Raw K S) {c ε : ℝ} (hc : 0 < c) (he : 0 < ε)
    (room : a + ε / 2 + c + 2 * bits r.X ≤ 0) :
    ∃ B : Alpha K S, B.Finite ∧
      (∀ n x, (n, x) ∈ B → ∀ i, P.price i x ≤ n * b i) ∧
      ∀ᶠ n in atTop,
        DualBound (Words A n) (c * n) (ε / 2 * n) (r.obj ^ n) →
        DualBound (Words B n) (c * n) (ε * n) (r.obj ^ n) := by
  have hd : 0 < ε / 8 := by positivity
  obtain ⟨M, fg, ok, d, stock⟩ := stock hf hb hd
  obtain ⟨B, fb, cheap, bank⟩ := withdraw fg ok
  refine ⟨B, fb, cheap, ?_⟩
  have large (x : ℝ) : ∀ᶠ n : ℕ in atTop, x < n * (ε / 8) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hd).eventually (eventually_gt_atTop _)
  filter_upwards [large (-d), large (d + bits (Till K))] with n h1 h2
  let := Fintype.ofFinite r.X
  rw [← r.power_obj]
  intro t
  apply Tests.ticket (L := r.lay.pow n) (t := tpow r.val n)
  rw [show ε * n = ε / 2 * n + ε / 2 * n by ring]
  refine (t _ _ _ rfl).trans (fun w hw => ?_)
  have g := stock n _ hw (r.lay.pow n) w rfl
  refine (g.exit (by linarith only [h1])
    (mul_nonneg hc.le (Nat.cast_nonneg n)) ?_
    (fun y j hy _ hj => bank n y j hy hj)).mono
    Set.Subset.rfl le_rfl ?_
  · rw [bits_fun, Nat.card_fin]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) room,
      h2, bits_nonneg (Till K)]
  · linarith only [h2, bits_nonneg (Till K)]

end ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

/-! ### OAI.NumberTheory.HeckeWeil.T.Coffer.Boiler -/
/-!
# An engine for buying
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

open Tensor TensorPrice
open scoped Classical

variable {K S T : Type} [Field K] [NumberField K] [Ports K] {I : Type*}

open Filter
open scoped Pointwise

/-- Bonds uniformly across a menu. -/
def Fund (P : Policy K S I) (U : Set (Obj K S)) (a : ℝ) (b : I → ℝ) : Prop :=
  ∀ x ∈ U, Bond P x a b

namespace Fund

variable {P : Policy K S I} {U V : Set (Obj K S)}
variable {a a' : ℝ} {b b' : I → ℝ}

lemma singleton {x : Obj K S} (h : Bond P x a b) : Fund P {x} a b := by
  rintro _ rfl
  exact h

lemma mono (h : Fund P U a b) (ha : a ≤ a') (hb : ∀ i, b i ≤ b' i) :
    Fund P U a' b' :=
  fun _ hx => (h _ hx).mono ha hb

lemma mul (h : Fund P U a b) (k : Fund P V a' b') :
    Fund P (U * V) (a + a') (fun i => b i + b' i) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact (h _ hx).mul (k _ hy)

lemma pow (h : Fund P U a b) (n : ℕ) :
    Fund P (U ^ n) (n * a) (fun i => n * b i) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact singleton Bond.one
  | succ n ih =>
    simp only [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

private lemma pad {x : Obj K S} {J : ℕ}
    (hj : 0 < J) (h : Fund P U (J * a) (fun i => J * b i))
    (buy : AsymptoticSpan (x ^ J) U) (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ A : Alpha K S, A.Finite ∧
      (∀ n y, (n, y) ∈ A → Bond P y (n * a) (fun i => n * b i)) ∧
      ∀ᶠ n in atTop,
        DualBound (Words A (J * n)) (c * (J * n : ℕ)) (ε * (J * n : ℕ)) (x ^ (J * n)) := by
  obtain ⟨B, fb, hb, yes⟩ := buy (c * J) (ε * J) (by positivity)
  refine ⟨TensorPrice.pad J B, fb.image _, ?_, yes.mono ?_⟩
  · rintro n y ⟨⟨m, z⟩, hz, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨w, hw, rel⟩ := hb hz
    simp only [Nat.mul_comm J, Nat.cast_mul, mul_assoc]
    exact (h.pow m w hw).res rel
  · intro n t
    rw [pow_mul, Nat.cast_mul, ← mul_assoc, ← mul_assoc ε]
    exact t.mono (words_pad hj) le_rfl le_rfl

end Fund

/-- Engine principle. It suffices to finance a purchase with
sufficiently negative mass per unit. In that financing we may
add hidden sites and choose extensions and slopes.

We ask that all powers of the requested menu be finite; this is
automatic if the menu is finite. -/
theorem engine [Laws] [Finite S] [Nonempty S]
    (x : Obj K S) (V : Set (Obj K S)) (b : Price K S → ℝ)
    (live : Live V) (finite : ∀ n : ℕ, (V ^ n).Finite)
    (budget : ∀ i, ∃ y ∈ V, b i ≤ i y)
    (finance : ∀ a : ℝ,
      ∃ (J : ℕ) (_ : 0 < J),
      ∃ (T : Type) (_ : Finite T) (f : S → T) (_ : Function.Injective f),
      ∃ (P : Policy K T (Price K S)) (_ : ∀ i, (P.price i).pull f = i),
      ∃ (U : Set (Obj K T)), Fund P U (J * a) (fun i => J * b i) ∧
        AsymptoticSpan ((Obj.map f x) ^ J) U) :
    AsymptoticSpan x V := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  apply TensorPrice.splice _ _ live
  intro c hc ε he
  let a := -(ε / 2 + c + 2 * bits r.X)
  obtain ⟨J, hj, T, _, f, hf, P, ext, U, fund, buy⟩ := finance a
  obtain ⟨g, hg⟩ := hf.hasLeftInverse
  obtain ⟨A, fa, hb, tickets⟩ := Fund.pad hj fund buy c (half_pos he)
  have room : a + ε / 2 + c + 2 * bits r.X ≤ 0 := by unfold a; linarith only
  obtain ⟨B, fb, cheap, upgrade⟩ := redeem fa hb (r.map f) hc he room
  refine ⟨J, hj, B.pre f, Alpha.finite_pre fb hg, fun m y hy _ => ?_, ?_⟩
  · refine buy_of_prices _ _ (finite m) (live.pow m) (fun i => ?_)
    obtain ⟨z, hz, low⟩ := budget i
    have hi : i y ≤ m * b i :=
      (congrArg (fun q : Price K S => q y) (ext i)).symm.trans_le
        (cheap m (Obj.map f y) hy i)
    exact ⟨z ^ m, Set.pow_mem_pow hz, hi.trans (by rw [i.pow]; gcongr)⟩
  · have tend : Tendsto (J * ·) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hj) tendsto_id
    filter_upwards [tickets, tend.eventually upgrade] with n t u
    apply DualBound.word_unmap hg
    rw [map_pow]
    exact u t

end ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

/-! ### OAI.NumberTheory.HeckeWeil.T.Coffer.Finance -/
/-!
# Finance a transaction

It suffices to finance a covering menu by price comparison after arbitrary site maps.
We absorb powers, spectators and restrictions, to apply the engine.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

open Tensor TensorPrice
open scoped Pointwise Classical

variable {K S : Type} [Field K] [NumberField K] [Ports K]

/-- Finance a lower target via an upper budget at arbitrarily
negative mass, via an extended menu. -/
def Facility (lo hi : Price K S → ℝ) : Prop :=
  ∀ a : ℝ,
    ∃ (J : ℕ) (_ : 0 < J),
    ∃ (T : Type) (_ : Finite T) (i : S → T) (_ : Function.Injective i),
    ∃ (P : Policy K T (Price K S)) (_ : ∀ p, (P.price p).pull i = p),
    ∃ U : Menu K T, Fund P U (J * a) (fun p => J * hi p) ∧
      ∀ q : Price K T, J * lo (q.pull i) ≤ q.pay U

/-- Finance one menu within another's price budget. -/
def Finance (D Y : Menu K S) : Prop :=
  Facility (fun p => p.pay D) (fun p => p.pay Y)

universe u

/-- Crude finance of a menu, with no discount. -/
theorem crude (d : Menu K S) :
    ∃ a, ∀ {T} {I : Type u} (P : Policy K T I) (i : S → T),
      Fund P (Menu.map i d) a (fun p => ((P.price p).pull i).pay d) := by
  choose mass h using fun x : d => Bond.crude.{u} x.val
  obtain ⟨y, hy⟩ := Finite.exists_max mass
  refine ⟨mass y, fun P i => ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (h ⟨x, hx⟩ P i).mono (hy _) (fun p => ((P.price p).pull i).le_pay hx)

namespace Finance

variable {D Y : Menu K S}

lemma pow (h : Finance D Y) {n : ℕ} (hn : 0 < n) :
    Finance (D ^ n) (Y ^ n) := by
  intro a
  obtain ⟨J, hj, T, ft, i, hi, P, ext, U, fund, low⟩ := h (a / n)
  refine ⟨J, hj, T, ft, i, hi, P, ext, U ^ n, (fund.pow n).mono ?_ ?_, fun q => ?_⟩
  · rw [mul_left_comm, mul_div_cancel₀ _ (by positivity)]
  · intro p
    dsimp only
    rw [mul_left_comm, p.pay_pow]
  · dsimp only
    rw [Price.pay_pow, q.pay_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (low q) (Nat.cast_nonneg _)

lemma credit (s : Menu K S)
    (h : Facility (fun p => p.pay D - p.pay s) (fun p => p.pay Y - p.pay s)) :
    Finance D Y := by
  obtain ⟨b, crude⟩ := crude.{1} s
  intro a
  obtain ⟨J, hj, T, ft, i, hi, P, ext, U, fund, low⟩ := h (a - b)
  refine ⟨J, hj, T, ft, i, hi, P, ext, (Menu.map i s) ^ J * U,
    (((crude P i).pow J).mul fund).mono (by linarith only) ?_, fun q => ?_⟩
  · intro p
    rw [ext]
    linarith only
  · rw [q.pay_mul, q.pay_pow, ← q.pay_pull]
    linarith only [low q]

lemma spectator (h : Finance D Y) (s : Menu K S) :
    Finance (s * D) (s * Y) := by
  apply credit s
  simpa only [Finance, Price.pay_mul, add_sub_cancel_left] using h

variable [Laws]

lemma buy [Finite S] [Nonempty S] (h : Finance D Y)
    {x z : Obj K S} (hx : x ∈ D) (rel : x.Res z) :
    AsymptoticSpan z Y := by
  apply engine z Y (fun p => p.pay Y) Y.live (Menu.finite_pow Y.finite)
  · intro p
    obtain ⟨y, hy, _, eq⟩ := p.pay_achieve Y
    exact ⟨y, hy, eq.le⟩
  · intro a
    obtain ⟨J, hj, T, ft, i, hi, P, ext, U, fund, low⟩ := h a
    have : Nonempty T := Nonempty.map i inferInstance
    refine ⟨J, hj, T, ft, i, hi, P, ext, U, fund,
      buy_of_prices _ _ U.finite U.live (fun q => ?_)⟩
    obtain ⟨y, hy, _, eq⟩ := q.pay_achieve U
    refine ⟨y, hy, le_trans ?_ ((low q).trans eq.le)⟩
    rw [q.pow, ← q.pull_apply]
    exact mul_le_mul_of_nonneg_left (((q.pull i).res rel).trans
      ((q.pull i).le_pay hx)) (Nat.cast_nonneg _)

lemma tx (h : ∀ {T} [Finite T] [Nonempty T] (f : S → T),
    Finance (Menu.map f D) (Menu.map f Y)) :
    AsymptoticOrder (D : Set (Obj K S)) Y := by
  intro T ft nt f m x hx s z rel
  rcases Nat.eq_zero_or_pos m with rfl | pos
  · rw [pow_zero] at hx ⊢
    exact AsymptoticSpan.res ⟨_, Set.mul_mem_mul (Set.mem_singleton _) hx, rel⟩
  by_cases hz : z = 0
  · rw [hz]
    exact AsymptoticSpan.zero _
  have hs := left_ne_zero_of_mul (rel.ne hz)
  exact (((h f).pow pos).spectator (Menu.single s hs)).buy
    (Menu.mul_mem (Menu.mem_single hs |>.mpr rfl) hx) rel

end Finance

end ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

/-! ### OAI.NumberTheory.HeckeWeil.T.Coffer.Short -/
/-!
# No tile discount

The square estimates, the boundary coupons, and transaction
finance give a short-selling contradiction if there's a discount.
This proves the height obstruction on all finite sets of sites.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

open Tensor TensorPrice Cube.FlatGrid
open Cube (Device)

variable {Flat : Type} [NormedAddCommGroup Flat]
open scoped Classical

variable {K S B : Type} [Field K]

private lemma bond_sparse [NumberField K] [Ports K] (r : Raw K S)
    (ind : ∀ x, r.val x = 0 ∨ r.val x = 1) {n : ℕ}
    (sp : (Function.support r.val).ncard ≤ 2 ^ n)
    {I : Type*} (P : Policy K S I) :
    Bond P r.obj n (fun i => P.price i r.obj) := by
  let := Fintype.ofFinite r.X
  have solid : IntegralEntries r.val := by
    intro x
    rcases ind x with h | h
    · rw [h]; exact isIntegral_zero
    · rw [h]; exact isIntegral_one
  refine Bond.of_fits (L := r.lay) solid ?_
  intro t
  cases t with
  | inl =>
    exact fun x => (Small.of_int (solid x)).mono (by positivity)
  | inr σ =>
    rw [Set.ncard_eq_toFinset_card] at sp
    let s := (Function.support r.val).toFinite.toFinset
    calc
      ∑ x, ‖σ.embedding (r.val x)‖ ^ 2
        = ∑ x ∈ s, ‖σ.embedding (r.val x)‖ ^ 2 := by
          refine (Finset.sum_subset (Finset.subset_univ s) ?_).symm
          intro x _ hx
          simp [s] at hx
          simp [hx]
      _ ≤ ∑ _x ∈ s, (1 : ℝ) := Finset.sum_le_sum (fun x _ => by
        rcases ind x with h | h <;> simp [h])
      _ ≤ (2 : ℝ) ^ (n : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Real.rpow_natCast]
        exact_mod_cast sp
      _ ≤ _ := by
        rw [sq]
        exact le_mul_of_one_le_right (by positivity)
          (Real.one_le_rpow (by norm_num) (Nat.cast_nonneg _))

private def grid (d : Device K S B) (z : Obj K S) : Obj K (B ⊕ d.X) :=
  d.scaffold.obj * ∏ i, d.place i z

private lemma placed {d : Device K S B} {z : Obj K S} (hz : z ≠ 0) (i) :
    d.place i z ≠ 0 := by simpa [Device.place] using hz

private lemma grid_live (d : Device K S B) {z : Obj K S} (hz : z ≠ 0) :
    grid d z ≠ 0 :=
  mul_ne_zero d.live (Finset.prod_ne_zero_iff.mpr fun i _ => placed hz i)

private lemma grid_price (d : Device K S B) {z : Obj K S} (hz : z ≠ 0)
    (q : Price K (B ⊕ d.X)) :
    q (grid d z) = q d.scaffold.obj + ∑ i, q (d.place i z) := by
  have live := grid_live d hz
  unfold grid at *
  rw [q.mul d.live (right_ne_zero_of_mul live),
    q.prod _ _ (fun i _ => placed hz i)]

section Square
variable {H : Price K Flat} {w : Outline H} {s : S → Flat}
  {z : Obj K S} {L : Finset (Obj K S)} {d : Device K S w.B}
  {D C Y : Menu K w.B}

private lemma lower (h : Good w s z L d) (hz : z ≠ 0)
    (q : Price K (w.B ⊕ d.X))
    (off : BoundaryBound w.U (w.β + H.pull s z) w.C D C Y (q.pull Sum.inl)) :
    d.J * ((q.pull Sum.inl).pay D - (q.pull Sum.inl).pay C) ≤
      q (grid d z) := by
  rcases off with ⟨t, ht, mem, low, _⟩ | ⟨low, _⟩
  · have g := h.lower (q.scale t ht.le) mem
    rw [← grid_price d hz, q.scale_apply] at g
    apply (mul_le_mul_iff_right₀ ht).mp
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (by linarith only [low]) (Nat.cast_nonneg _)).trans g
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (sub_nonpos.mpr low)).trans (q.nonneg _)

private lemma rates {I : Type} [Fintype I] {N J : ℕ}
    (card : Fintype.card I = N * J) (npos : 0 < N)
    {t : ℝ} (ht : 0 < t)
    {e : I → ℝ} (he : (∑ i, e i) ≤ (N : ℝ) * J)
    (x : ℝ) :
    t * ∑ i, (t⁻¹ * (N : ℝ)⁻¹ * (x - 20) + 2 * (t⁻¹ * (N : ℝ)⁻¹ * e i)) ≤
      J * (x - 18) := by
  have np : (0 : ℝ) < N := by positivity
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card,
    nsmul_eq_mul, Nat.cast_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    _ ≤ t * ((N : ℝ) * J * (t⁻¹ * (N : ℝ)⁻¹ * (x - 20)) +
        2 * (t⁻¹ * (N : ℝ)⁻¹ * (N * J))) := by gcongr
    _ = _ := by
      rw [show (N : ℝ) * J * (t⁻¹ * (N : ℝ)⁻¹ * (x - 20)) +
          2 * (t⁻¹ * (N : ℝ)⁻¹ * (N * J)) =
          t⁻¹ * ((N : ℝ) * (N : ℝ)⁻¹ * (J * (x - 18))) by ring,
        mul_inv_cancel₀ np.ne', one_mul, mul_inv_cancel_left₀ ht.ne']

/-- Upper estimate / budget of an extending price.
Its pullback is tested on scaffold and placements.
The scale and error here are already in the units needed
for the tile discount lemma. -/
private lemma upper (h : Good w s z L d)
    [Finite B] (f : w.B → B) (p : Price K B)
    (off : BoundaryBound w.U (w.β + H.pull s z) w.C D C Y (p.pull f)) :
    ∃ (q' : Price K (B ⊕ d.X)) (scale : ℝ) (err : d.Tile → ℝ),
      q'.pull Sum.inl = p ∧ 0 ≤ scale ∧
      let q := q'.pull (Sum.map f id)
      (∀ i, ∀ x ∈ L, q (d.place i x) ≤ scale * H.pull s x + err i) ∧
      q d.scaffold.obj +
        ∑ i, (scale * (H.pull s z - 20) + 2 * err i) ≤
          d.J * ((p.pull f).pay Y - (p.pull f).pay C) := by
  have jp : (0 : ℝ) ≤ d.J := Nat.cast_nonneg _
  rcases off with ⟨t, ht, mem, _, yield⟩ | ⟨_, yield⟩
  · obtain ⟨q', ext, sp, e, _, he, low⟩ := h.upper f (p.scale t ht.le) mem
    let q := q'.pull (Sum.map f id)
    refine ⟨q'.scale t⁻¹ (by positivity), t⁻¹ * (d.N : ℝ)⁻¹,
      (fun i => t⁻¹ * (d.N : ℝ)⁻¹ * e i), ?_, by positivity, ?_⟩
    · change (q'.pull Sum.inl).scale t⁻¹ (by positivity) = p
      rw [ext]
      refine Price.ext fun _ => ?_
      rw [Price.scale_apply, Price.scale_apply, inv_mul_cancel_left₀ ht.ne']
    dsimp only
    constructor
    · intro i x hx
      change t⁻¹ * q (d.place i x) ≤ _
      rw [← mul_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((le_inv_mul_iff₀ (by exact_mod_cast d.Npos)).mpr (low i x hx))
        (by positivity)
    · change t⁻¹ * q d.scaffold.obj + _ ≤ _
      apply (mul_le_mul_iff_right₀ ht).mp
      rw [mul_add, mul_inv_cancel_left₀ ht.ne']
      refine (add_le_add sp (rates d.card d.Npos ht he _)).trans ?_
      rw [← mul_add, mul_left_comm t]
      exact mul_le_mul_of_nonneg_left (by linarith only [yield]) jp
  · obtain ⟨q', ext, sp, low⟩ := h.rough f p
    refine ⟨q', 0, (fun _ => 0), ext, le_rfl, ?_⟩
    dsimp only
    refine ⟨fun i x _ => by rw [low, zero_mul, add_zero], ?_⟩
    simp only [zero_mul, mul_zero, add_zero, Finset.sum_const_zero]
    rw [Price.width_pull, Function.comp_id] at yield
    refine sp.trans ?_
    rw [mul_comm (w.C : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [yield]) jp

end Square

variable [NumberField K] [Ports K]
variable {H : Price K Flat} {w : Outline H} {s : S → Flat}
  {D C Y : Menu K w.B}

private lemma grid_finance (sale : Discount (H.pull s))
    (supply : ∀ t : ℕ, ∃ d, t ≤ d.N ∧ Good w s sale.tile sale.tests d)
    (off : ∀ p, BoundaryBound w.U (w.β + H.pull s sale.tile) w.C D C Y p)
    [Finite B] (f : w.B → B) :
    Finance (Menu.map f D) (Menu.map f Y) := by
  apply Finance.credit (Menu.map f C)
  intro a
  obtain ⟨n, hn⟩ := exists_nat_gt ((w.C : ℝ) - a)
  obtain ⟨d, nd, h⟩ := supply n
  have ha : (w.C : ℝ) - d.N ≤ a :=
    sub_le_comm.mp (hn.le.trans (Nat.cast_le.mpr nd))
  let F := Sum.map f (id : d.X → d.X)
  choose q scale err ext nn track hi using
    fun p => upper h f p (off (p.pull f))
  let P : Policy K (B ⊕ d.X) (Price K B) :=
    ⟨q, (fun p => scale p * sale.slope),
      fun p => mul_nonneg (nn p) sale.nonneg⟩
  have live : Obj.map F (grid d sale.tile) ≠ 0 := by
    simpa using grid_live d sale.live
  refine ⟨d.J, d.Jpos, _, inferInstance, Sum.inl, Sum.inl_injective, P, ext,
    Menu.single _ live, Fund.singleton ?_, fun q' => ?_⟩
  · have tiles (i : d.Tile) :
        Bond P (Obj.map F (d.place i sale.tile)) (-1)
          (fun p => scale p * (H.pull s sale.tile - 20) + 2 * err p i) := by
      rw [Device.place, Obj.map_map]
      apply sale.bond _ P scale (fun p => err p i) nn (fun _ => rfl)
      intro p x hx
      rw [← Obj.map_map]
      exact track p i x hx
    have scaf : Bond P (Obj.map F d.scaffold.obj) ↑(w.C * d.J : ℕ)
        (fun p => (P.price p) (Obj.map F d.scaffold.obj)) :=
      bond_sparse (d.scaffold.map F) d.indicator h.sparse P
    rw [grid, map_mul, map_prod]
    refine (scaf.mul (Bond.prod _ _ _ _ (fun i _ => tiles i))).mono ?_ (fun p => ?_)
    · rw [Finset.sum_const, Finset.card_univ, d.card, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_mul]
      linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg d.J)]
    · dsimp only
      rw [← p.pay_pull, ← p.pay_pull]
      exact hi p
  · dsimp only
    rw [q'.pay_single, ← Price.pay_pull, ← Price.pay_pull]
    have eq : (q'.pull Sum.inl).pull f = (q'.pull F).pull Sum.inl := by
      rw [← q'.pull_comp, ← q'.pull_comp]
      rfl
    rw [eq]
    exact lower h sale.live (q'.pull F) (off _)

/-- The fence on all finite arrangements from a square price. -/
theorem fence_square [Laws] (H : Price K Flat) (metric : H.d = dist)
    (sq : Square H) [Finite S] [Nonempty S] (s : S → Flat) :
    Fence K S (H.pull s) := by
  apply fence_of_no_discount
  intro sale
  obtain ⟨w, supply⟩ := sq s sale.tile sale.tests
  obtain ⟨a, b, unit⟩ := w.unit
  have one : (H.pull w.b).d a b = 1 := by rw [H.d_pull, metric, unit]
  obtain ⟨D, C, Y, gap, off⟩ := coupons _ one w.nhds
    (add_nonneg w.nonneg ((H.pull s).nonneg sale.tile)) w.C
  apply gap.not_ge
  apply Price.pay_tx
  apply Finance.tx
  intro T _ _ f
  exact grid_finance sale supply off f

end ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

/-! ### OAI.NumberTheory.HeckeWeil.T.Coffer.Close -/
namespace ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

open Tensor TensorPrice Cube.FlatGrid

variable {E : Type}

section
variable [Nonempty E]

theorem fence_flat {K} [Field K] [NumberField K] [Ports K] (H : Price K E)
    (h : ∀ {S} [Finite S] [Nonempty S] (f : S → E), Fence K S (H.pull f)) :
    Fence K E H := by
  intro X tX L v hn hv a ha δ hd fail
  -- As in Tensor/Flat/Complete
  classical
  let A := insert (Classical.ofNonempty : E) L.supp
  have : Finite A := (L.finite_supp.insert _).to_subtype
  have : Nonempty A := ⟨⟨_, Set.mem_insert _ _⟩⟩
  let f : A → E := Subtype.val
  obtain ⟨g, hg⟩ := (Subtype.val_injective (p := fun x => x ∈ A)).hasLeftInverse
  have eg (x : E) (hx : x ∈ L.supp) : f (g x) = x :=
    congrArg f (hg ⟨x, .inr hx⟩)
  let M := L.map g
  have e : M.map f = L := by
    rw [← Layout.map_comp]
    exact (L.map_congr (g := id) (fun x => eg x)).trans L.map_id
  apply h f M v hn hv a ha δ hd
  have eq : H.pull f (Raw.of M v).obj = H (Raw.of L v).obj := by rw [← e]; rfl
  apply fail.mono
  intro n g₀
  have en : (M.pow n).map f = L.pow n := by
    simp only [Layout.pow, Layout.map_pi, e]
  intro t
  obtain ⟨w, hw, g⟩ := g₀ t
  refine ⟨w, hw, ?_⟩
  rw [eq]
  intro nz
  have mapnz : Obj.map f (Raw.of (M.pow n) (tpow v n - w)).obj ≠ 0 := by
    simpa using nz
  rw [← en] at g
  exact g mapnz

end

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

theorem exists_fence [Laws] (K : Type) [Field K] [NumberField K]
    (seed : ∃ h : Price ℚ E, h.d = dist) :
    ∃ H : Price K E, H.d = dist ∧ Homog H ∧ ∀ [Ports K], Fence K E H := by
  obtain ⟨u, hu⟩ := seed
  obtain ⟨q, g⟩ := extend_field (Rat.castHom K) u
  let := Cube.Geodesic.geometry (Classical.arbitrary (K →+* ℂ))
  obtain ⟨H, h⟩ := base ⟨q, (extended_d _ u q g).trans hu⟩
  exact ⟨H, h.dist, h.homog, by intro; exact fence_flat H (fence_square H h.dist (square h))⟩

end ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

/-! ### OAI.NumberTheory.HeckeWeil.T.Exact.Exists -/
/-!
# Existence of an anchor
-/

noncomputable section


namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor Arith
open Filter
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

open ErhDzBsd.NumberTheory.Transcendence.Schanuel
open TensorHeight.PlaceGrid

private lemma fits [Ports K] {X : Type} [Fintype X]
    {t : ℝ} (ht : 0 < t) (w : Till K) (k : Coeff (listed w).val) (D : X → K) (b : ℝ)
    (h : (k.tariff ht).mass (k.emb ∘ D) ≤ ↑b) :
    Fits w D (b / (t * Real.log 2)) := by
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C := k.tariff ht
  rw [Tariff.mass, C.charge_le (C.F_nonneg _)] at h
  change C.F (k.emb ∘ D) ≤ Real.exp (t⁻¹ * b) at h
  rw [show Real.exp (t⁻¹ * b) = (2 : ℝ) ^ (b / (t * Real.log 2)) by
      rw [Real.rpow_def_of_pos (by norm_num)]
      congr 1
      field_simp] at h
  rcases w with v | σ
  · intro x
    change (listed (.inl v)).val.abv (D x) ≤ _
    rw [← k.isom]
    exact (C.le_F (k.emb ∘ D) x).trans h
  · rw [Tariff.F, Tariff.magnitude, ite_eq_left (show C.arch from rfl),
      finsum_eq_sum_of_fintype] at h
    change Real.sqrt (∑ x, ‖k.emb (D x)‖ ^ 2) ≤ _ at h
    simp_rw [k.isom] at h
    rw [Fits]
    simp_rw [σ.norm_embedding_eq]
    exact (Real.sqrt_le_iff.mp h).2

open TensorPrice (Raw Obj)

variable (K) in
theorem anchor_exists [Nontrivial E] (seed : ∃ p : TensorPrice.Price ℚ E, p.d = dist) :
    ∃ H : ExactPrice E K, Anchor H := by
  have := Conjectures.Bsd.UpperFlatsBarrierOfEucV1.hwAssembled
  obtain ⟨p, hd, hp, fence⟩ := exists_fence K seed
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Convert.exactPrice p hd hp, ?_, ?_⟩
  · intro I X _ L T f g
    simp_rw [Convert.real]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (Convert.subadd p hd hp _ _ (Raw.of L T).obj) l.le
  intro k t ht X _ L T ne hi s hs b δ pos h
  let := Fintype.ofFinite X
  let : Ports K := ⟨s, hs⟩
  by_contra! lo
  let a (w : Till K) := b (listed w) / (t * Real.log 2)
  have ha : tax a < 0 := by
    change ∑ v ∈ ports K, _ < 0 at lo
    rw [← Finset.sum_attach, Finset.attach_eq_univ, ← listed.sum_comp] at lo
    rw [tax_neg_iff]
    simpa only [a, ← mul_div_assoc, ← Finset.sum_div, toll] using!
      div_neg_of_neg_of_pos lo (mul_pos ht l)
  apply fence L T ne hi a ha _ (div_pos pos l)
  apply h.mono
  intro n hn w
  obtain ⟨Z, hz, hu⟩ := hn _ (listed w).property
  refine ⟨tpow T n - Z, ?_, ?_⟩
  · dsimp only [a]
    rw [← mul_div_assoc]
    exact fits ht w _ _ _ hu
  rw [sub_sub_cancel]
  intro nz
  rw [Convert.real] at hz
  change Convert.v p _ Z ≤ _ at hz
  rwa [Convert.v_eq _ (mt Raw.obj_zero.mpr nz), WithBot.coe_le_coe,
    ← le_div_iff₀ l, mul_div_assoc, sub_div, mul_div_cancel_right₀ _ l.ne'] at hz

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

/-! ### OAI.NumberTheory.HeckeWeil.T.Parity.Tilt -/
/-!
# Algebraic slope comparison by tilting
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open Filter Topology
open scoped Classical

variable {G : Type*} [AddCommGroup G]

/-- Sublinear with positive homogeneity tested on naturals only. -/
structure Sublinear (f : G → ℝ) : Prop where
  add (x y) : f (x + y) ≤ f x + f y
  smul (n : ℕ) (x) : f (n • x) = n * f x

namespace Sublinear

variable {f : G → ℝ}

lemma zero (h : Sublinear f) : f 0 = 0 := by simpa using h.smul 0 0

lemma sum {I : Type*} (h : Sublinear f) (s : Finset I) (g : I → G) :
    f (∑ i ∈ s, g i) ≤ ∑ i ∈ s, f (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h.add ..).trans (add_le_add le_rfl ih)

/-- Derivative at `v` in direction `x`, via translation to infinity. -/
def tilt (f : G → ℝ) (v x : G) :=
  ⨅ n : ℕ, (f (x + n • v) - n * f v)

variable (h : Sublinear f)
include h

lemma lim (v x : G) :
    Tendsto (fun n : ℕ => f (x + n • v) - n * f v) atTop (𝓝 (tilt f v x)) := by
  apply tendsto_atTop_ciInf
  · refine antitone_nat_of_succ_le fun n => ?_
    rw [succ_nsmul, ← add_assoc, Nat.cast_add, Nat.cast_one]
    linarith only [h.add (x + n • v) v]
  · refine ⟨-f (-x), Set.forall_mem_range.mpr fun n => ?_⟩
    have g := h.add (-x) (x + n • v)
    rw [neg_add_cancel_left, h.smul] at g
    linarith only [g]

lemma tilt_zero (v : G) : tilt f v 0 = 0 := by simp [tilt, h.smul]

lemma tilt_sublinear (v : G) : Sublinear (tilt f v) where
  add x y := by
    refine le_of_tendsto_of_tendsto' ((h.lim v (x + y)).comp (tendsto_atTop_mono
      (g := fun n => n + n) (f := id) (fun _ => Nat.le_add_right ..) tendsto_id))
      ((h.lim v x).add (h.lim v y)) fun n => ?_
    dsimp
    rw [add_nsmul, add_add_add_comm, Nat.cast_add]
    linarith only [h.add (x + n • v) (y + n • v)]
  smul m x := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [h.tilt_zero]
    refine tendsto_nhds_unique ((h.lim v (m • x)).comp (tendsto_atTop_mono
      (g := fun n => m * n) (f := id) (fun n => Nat.le_mul_of_pos_left n hm) tendsto_id))
      (((h.lim v x).const_mul (m : ℝ)).congr (fun n => ?_))
    simp only [Function.comp_apply, Nat.cast_mul, mul_smul, ← smul_add, h.smul]
    ring

lemma tilt_add (v z : G) : tilt f v (z + v) = tilt f v z + f v := by
  refine tendsto_nhds_unique (h.lim _ _) ((((h.lim v z).comp (tendsto_add_atTop_nat 1)).add
    (tendsto_const_nhds (x := f v))).congr (fun n => ?_))
  simp only [Function.comp_apply, succ_nsmul', add_assoc, Nat.cast_add, Nat.cast_one]
  ring

lemma tilt_twice (v w : G) : tilt (tilt f v) w v = f v := by
  have g (n : ℕ) := h.tilt_add v (n • w)
  rw [tilt]
  simp [add_comm v, g, (h.tilt_sublinear v).smul]

variable {I : Type*} {s : Finset I} {x : I → G} {b : ℝ}

lemma tilt_slope (hf : ∀ z, ∑ i ∈ s, (f z - f (z - x i)) ≤ b) (v z) :
    ∑ i ∈ s, (tilt f v z - tilt f v (z - x i)) ≤ b := by
  refine le_of_tendsto' (tendsto_finsetSum s (fun i _ => (h.lim v z).sub (h.lim v _))) fun n => ?_
  simp only [sub_sub_sub_cancel_right, sub_add_eq_add_sub]
  exact hf _

/-- A discrete difference inequality in several directions bounds already the slope at
the sum of directions. -/
lemma slope (hf : ∀ z, ∑ i ∈ s, (f z - f (z - x i)) ≤ b) :
    f (∑ i ∈ s, x i) ≤ b := by
  induction s using Finset.induction_on generalizing f b with
  | empty => simpa [h.zero] using hf 0
  | insert i s hi ih =>
    let y := ∑ j ∈ insert i s, x j
    rw [← h.tilt_twice _ (x i)]
    change tilt (tilt f y) (x i) (∑ j ∈ insert i s, x j) ≤ _
    rw [Finset.sum_insert hi, add_comm (x i), (h.tilt_sublinear y).tilt_add, ← le_sub_iff_add_le]
    refine ih ((h.tilt_sublinear y).tilt_sublinear _) fun z => ?_
    have g := (h.tilt_sublinear y).tilt_slope (h.tilt_slope hf y) (x i) z
    have k := (h.tilt_sublinear y).tilt_add (x i) (z - x i)
    rw [sub_add_cancel] at k
    rw [Finset.sum_insert hi] at g
    linarith only [g, k]

end Sublinear

variable {I : Type*} [Finite I] {J : I → Type*} [∀ i, Fintype (J i)]

/-- Fix all groups at base points `z`, perturb wires just in group `i`. -/
def focus (x : ∀ i, J i → G) (z : I → G) (i : I) : ∀ b, J b → G :=
  fun b j => if b = i then z b - x b j else z b

/-- Lower bound assuming single-group perturbations recover sums of values of `δ`. -/
lemma sublinear_groups {f : (∀ i, J i → G) → ℝ} {δ : (I → G) → ℝ}
    (hf : Sublinear f) (hd : Sublinear δ)
    (rot : ∀ (x : ∀ i, J i → G) (z : I → G) (i : I),
      f (focus x z i) = ∑ j, δ (z - Pi.single i (x i j))) (x : ∀ i, J i → G) :
    δ (fun i => ∑ j, x i j) ≤ f x := by
  let := Fintype.ofFinite I
  let g (p : Sigma J) : I → G := Pi.single p.1 (x p.1 p.2)
  have eq : ∑ p, g p = (fun i => ∑ j, x i j) := by
    rw [Fintype.sum_sigma]
    funext i
    simp [g, Pi.single_apply]
  rw [← eq]
  refine hd.slope (fun z => ?_)
  let t : ∀ i, J i → G := fun i _ => z i
  have e (i : I) : (∑ _ : J i, δ z) = f t := by
    rw [show t = focus (0 : ∀ i, J i → G) z i by funext; simp [focus, t], rot]
    simp
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_sub_distrib, g, e, ← rot, Finset.sum_const, nsmul_eq_mul, ← hf.smul]
  rw [sub_le_iff_le_add]
  refine le_trans ?_ (add_le_add le_rfl (hf.sum _ _))
  refine le_trans ?_ (hf.add ..)
  refine (congrArg f ?_).le
  funext i j
  have q (k : I) : focus x z k i j = z i - if i = k then x i j else 0 := by
    by_cases h : i = k <;> simp [focus, h]
  simp [t, q, Finset.sum_sub_distrib]

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

/-! ### OAI.NumberTheory.HeckeWeil.T.Parity.Sublinear -/
/-!
# Exact price sublinearity
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

namespace ExactPrice

variable (H : ExactPrice E K) {I X : Type} [Finite X]

/-- Sparse exact quote (with 0 default). -/
def heightReal (V : View E X) (T : X → K) :=
  (H.book.vval V T).unbotD 0

lemma coe_heightReal {V : View E X} (hv : V.Separates) {T : X → K} (hT : T ≠ 0) :
    ↑(H.heightReal V T) = H.book.vval V T := by
  rw [heightReal]
  generalize hh : H.book.vval V T = b
  cases b with
  | bot => exact (H.rules.vval_ne hv hT hh).elim
  | coe => rfl

lemma transl_height (V : View E X) (T : X → K) (e : E) :
    H.heightReal (V.map (· + e)) T = H.heightReal V T := by
  rw [heightReal, H.rules.vval_map]
  exact congrArg (WithBot.unbotD 0) (H.transl _ _ e)

lemma hom_height (V : View E X) (T : X → K) {r : ℝ} (hr : 0 < r) :
    H.heightReal (V.map (r • ·)) T = r * H.heightReal V T := by
  rw [heightReal, H.rules.vval_map]
  change (H.val (V.layout.map _) (V.expand T)).unbotD 0 =
    r * (H.val V.layout (V.expand T)).unbotD 0
  rw [H.hom _ _ hr]
  cases H.val V.layout (V.expand T) <;> simp [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe]

lemma height_zero (V : View I X) (T : X → K) :
    H.heightReal (V.map 0) T = 0 := by
  have h := H.hom_height (V.map 0) T (r := 2) (by norm_num)
  rw [View.map_map, show (fun x : E => (2 : ℝ) • x) ∘ (0 : I → E) = 0 by ext; simp] at h
  linarith

lemma height_ghz [Nonempty X] {s : Finset E} (hs : s.Nonempty) :
    H.heightReal (ghzView s X) 1 = width s * Real.log (Nat.card X) := by
  change (H.book.ghz s X).unbotD 0 = _
  rw [H.rules.ghz_eq hs, (H.split hs).rate H.rules]
  simp

lemma height_sublinear [NumberField K] (ha : Anchor H) (V : View I X) (T : X → K) :
    Sublinear (fun x => H.heightReal (V.map x) T) where
  add x y := by
    simp only [heightReal, H.rules.vval_map]
    exact ha.subadd _ _ x y
  smul n x := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [H.height_zero]
    rw [← H.hom_height _ _ (by positivity), View.map_map]
    congr 2; ext; simp [Nat.cast_smul_eq_nsmul]

end ExactPrice

namespace Parity

variable {I B Z : Type} [Fintype I] [Finite B] [Finite Z]
variable {J : I → Type} [∀ i, Fintype (J i)]
variable (H : ExactPrice E K) (r : ∀ i, Z ≃ (J i → B))

/-- Read independent bit coordinates within each of I coordinate systems. -/
def wires : View (Sigma J) Z where
  rel a x y := r a.1 x a.2 = r a.1 y a.2
  equivalence _ := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  fin := Set.toFinite _

/-- Wires in all systems, placed. -/
def wired (x : ∀ i, J i → E) : View E Z :=
  (wires r).map (fun a => x a.1 a.2)

omit [Finite B] [Finite Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] in
lemma rel_wired (x : ∀ i, J i → E) (a z z') :
    (wired r x).rel a z z' ↔ ∀ i j, x i j = a → r i z j = r i z' j := by
  simp [wired, wires, Sigma.forall]

/-- One tag known everywhere. -/
def tags (I B : Type) [Fintype I] : View I B where
  rel _ := Eq
  equivalence _ := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  fin := Set.toFinite _

omit [Finite B] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] in
lemma tags_map [DecidableEq E] (x : I → E) :
    (tags I B).map x = ghzView (Finset.univ.image x) B := by
  refine View.ext fun _ _ _ => ?_
  simp [tags, ghzView]

variable [Nonempty I] [Nonempty B]

lemma rotation (x : ∀ i, J i → E) (z : I → E) (i : I) :
    H.heightReal (wired r (focus x z i)) 1 =
      ∑ j, H.heightReal ((tags I B).map (z - Pi.single i (x i j))) 1 := by
  let V (j : J i) := (tags I B).map (z - Pi.single i (x i j))
  have rel (a b c) :
      (wired r (focus x z i)).rel a b c ↔ (View.pi V).rel a (r i b) (r i c) := by
    rw [rel_wired]
    simp only [View.rel_pi, V, View.rel_map, tags, Pi.sub_apply]
    constructor
    · intro h j k hk
      by_cases he : k = i
      · subst k
        apply h
        simpa [focus] using hk
      · have bc : b = c := (r k).injective (funext fun j => h k j (by simpa [focus, he] using hk))
        exact bc ▸ rfl
    · intro h k j hj
      by_cases he : k = i
      · subst k
        exact h j i (by simpa [focus] using hj)
      · have bc : b = c := (r i).injective (funext fun j => h j k (by simpa [focus, he] using hj))
        exact bc ▸ rfl
  have sep (j) : (V j).Separates := by
    rw [show V j = _ from tags_map _]
    exact ghz_sep (Finset.univ_nonempty.image _)
  rw [ExactPrice.heightReal, H.rules.vval_iso (U := tpi fun _ => 1) (r i) rel (by simp),
    H.rules.vval_pi]
  simp_rw [← H.coe_heightReal (sep _) one_ne_zero]
  rw [← WithBot.coe_sum]
  rfl

variable [NumberField K]

/-- Readout lower bound by price at summed positions. -/
lemma readout (ha : Anchor H) (x : ∀ i, J i → E) :
    H.heightReal ((tags I B).map (fun i => ∑ j, x i j)) 1 ≤
      H.heightReal (wired r x) 1 := by
  refine sublinear_groups (f := fun y => H.heightReal (wired r y) 1) ?_
    (H.height_sublinear ha (tags I B) 1) (rotation H r) x
  let g (x : ∀ i, J i → E) (a : Sigma J) := x a.1 a.2
  have k := H.height_sublinear ha (wires r) 1
  exact ⟨fun x y => k.add (g x) (g y), fun n x => k.smul n (g x)⟩

omit [Finite B] [Nonempty B] [Finite Z] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma wired_sep (x : ∀ i, J i → E) : (wired r x).Separates := by
  obtain ⟨i⟩ := ‹Nonempty I›
  intro b c h
  exact (r i).injective (funext fun j => (rel_wired ..).mp (h _) i j rfl)

lemma wired_bound (ha : Anchor H) [DecidableEq E] (z : I → E)
    (x : ∀ i, J i → E) (m : ℕ) (v : E) (hx : ∀ i, ∑ j, x i j = m • z i + v) :
    ↑(m * (width (Finset.univ.image z) * Real.log (Nat.card B))) ≤
      H.book.vval (wired r x) 1 := by
  have : Nonempty Z := (r Classical.ofNonempty).nonempty
  rw [← H.coe_heightReal (wired_sep r x) one_ne_zero, WithBot.coe_le_coe]
  refine le_trans ?_ (readout H r ha x)
  rw [show (fun i => ∑ j, x i j) = (· + v) ∘ (m • z) by ext; exact hx _,
    ← View.map_map, H.transl_height, (H.height_sublinear ha (tags I B) 1).smul m z,
    tags_map, H.height_ghz (Finset.univ_nonempty.image _)]

end Parity

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

/-! ### OAI.NumberTheory.HeckeWeil.T.Parity.Grid -/
/-!
# The parity-check grid
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open scoped Classical

namespace Parity

variable {I : Type} [Fintype I] {n : ℕ}

/-- Points of a box. -/
abbrev Cell (I : Type) (n : ℕ) := I → Fin n

/-- Origin touching check y via bit i. -/
def touch (i : I) (y : Cell I n) (j : I) : Fin (n + 1) :=
  if j = i then (y j).castSucc else (y j).succ

/-- Origins not touching checks (in direction `i`). -/
abbrev Free (n : ℕ) (i : I) : Type :=
  ↥(Set.range (touch (n := n) i))ᶜ

/-- Binary field. -/
abbrev Bit := ZMod 2

/-- One bit per direction at each origin. -/
abbrev Grid (I : Type) (n : ℕ) := Cell I (n + 1) → I → Bit

/-- One bit per origin. -/
abbrev Word (I : Type) (n : ℕ) := Cell I (n + 1) → Bit

/-- One bit per check. -/
abbrev Syndrome (I : Type) (n : ℕ) := Cell I n → Bit

/-- Evaluate checks. -/
def checks (g : Grid I n) (y : Cell I n) : Bit :=
  ∑ i, g (touch i y) i

/-- Repeat a word in every direction. -/
def repeatBit (b : Word I n) : Grid I n := fun o _ => b o

/-- Syndrome on words. -/
def parity (b : Word I n) := checks (repeatBit b)

/-- Words with zero syndrome. -/
abbrev Code (I : Type) [Fintype I] (n : ℕ) := {b : Word I n // parity b = 0}

lemma checks_zero : checks (0 : Grid I n) = 0 := by ext; simp [checks]

lemma checks_add (g h : Grid I n) : checks (g + h) = checks g + checks h := by
  ext; simp [checks, Finset.sum_add_distrib]

omit [Fintype I] in
lemma touch_inj (i : I) : Function.Injective (touch (n := n) i) := by
  intro a b h
  funext j
  by_cases e : j = i <;> simpa [touch, e] using congrFun h j

/-- Partition into checked and free. -/
def freeSplit (i : I) : Cell I n ⊕ Free n i ≃ Cell I (n + 1) :=
  (Equiv.sumCongr (Equiv.ofInjective _ (touch_inj i)) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl _)

lemma word_ext (i : I) {b c : Word I n} (hp : parity b = parity c)
    (hf : ∀ o : Free n i, b o = c o) : b = c := by
  funext o
  induction k : n - (o i).val using Nat.strong_induction_on generalizing o with
  | ind k ih =>
    by_cases h : o ∈ Set.range (touch i)
    · obtain ⟨y, rfl⟩ := h
      have e := congrFun hp y
      simp only [parity, checks, repeatBit] at e
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun j => c (touch j y)) (Finset.mem_univ i)] at e
      refine add_right_cancel (e.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => ?_)))
      symm
      refine ih _ ?_ _ rfl
      have hj := (Finset.mem_erase.mp hj).1.symm
      simp [touch, hj] at *
      omega
    · exact hf ⟨o, h⟩

lemma word_bij (i : I) : Function.Bijective
    (fun b : Word I n => (parity b, fun o : Free n i => b o)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun b c h => word_ext i (Prod.mk.inj h).1 (congrFun (Prod.mk.inj h).2), ?_⟩
  simp only [Word, Fintype.card_prod, Fintype.card_fun,
    ← Fintype.card_congr (freeSplit (n := n) i), Fintype.card_sum, pow_add]

/-- Free bit readout parametrizes code. -/
def free (i : I) : Code I n ≃ (Free n i → Bit) :=
  Equiv.ofBijective (fun b o => b.val o) (by
    constructor
    · intro b c h
      exact Subtype.ext (word_ext i (b.property.trans c.property.symm) (congrFun h))
    · intro f
      obtain ⟨b, h⟩ := (word_bij i).surjective (0, f)
      exact ⟨⟨b, (Prod.mk.inj h).1⟩, (Prod.mk.inj h).2⟩)

lemma parity_surj [Nonempty I] :
    Function.Surjective (parity : Word I n → Syndrome I n) := by
  intro y
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨b, h⟩ := (word_bij i).surjective (y, 0)
  exact ⟨b, (Prod.mk.inj h).1⟩

variable {E : Type} [AddCommGroup E] (x : I → E)

/-- Position offset of an origin. -/
def loc (o : Cell I (n + 1)) : E := ∑ i, (o i).val • x i

/-- Position of check. -/
def checkLoc (y : Cell I n) := loc x (fun i => (y i).succ)

lemma loc_touch (i : I) (y : Cell I n) :
    x i + loc x (touch i y) = checkLoc x y := by
  rw [checkLoc, loc, loc, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => (y j).succ.val • x j) (Finset.mem_univ i),
    ← add_assoc]
  refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun j hj => ?_)
  · simp [touch, succ_nsmul']
  · simp [touch, (Finset.mem_erase.mp hj).1]

lemma sum_free (i : I) :
    ∑ o : Free n i, (x i + loc x o.val) = Nat.card (Cell I (n + 1)) • x i +
      ((∑ o : Cell I (n + 1), loc x o) - ∑ y : Cell I n, checkLoc x y) := by
  rw [← add_sub_assoc, eq_sub_iff_add_eq', Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.sum_const, ← Finset.sum_add_distrib, ← (freeSplit (n := n) i).sum_comp,
    Fintype.sum_sum_type]
  simp_rw [← loc_touch x i]
  rfl

end Parity

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
