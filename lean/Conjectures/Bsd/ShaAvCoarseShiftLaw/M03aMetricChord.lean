import Conjectures.Bsd.ShaAvCoarseShiftLaw.M01WorldSlack
import Conjectures.Bsd.ShaAvCoarseShiftLaw.M02PvLine

/-!
Size, peak, chordal, affine, contraction, product, gap, polynomial Lipschitz,
and mixed-difference lemmas for Conjectures.Bsd.ShaAvCoarseShiftLaw.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaAV/Metric/{Size,Chord,Aff,Complete,Product,Group,Poly,Mixed}.lean
  OAI/NumberTheory/ShaAV/Disc/Eval.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseShiftLaw

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV

/-! ## Wedge and Pluecker inequalities -/

namespace W

@[simp] lemma wedge_self (w : World) {ι : Type*} (x : ι → ℂ) : w.wedge x x = 0 := by
  change w.sup (fun p : ι × ι => x p.1 * x p.2 - x p.2 * x p.1) = 0
  have : (fun p : ι × ι => x p.1 * x p.2 - x p.2 * x p.1) = 0 :=
    funext fun p => by simp [mul_comm]
  rw [this, sup_zero]

lemma wedge_nonneg (w : World) {ι : Type*} [Finite ι] (x y : ι → ℂ) : 0 ≤ w.wedge x y :=
  sup_nonneg w _

lemma le_wedge (w : World) {ι : Type*} [Finite ι] (x y : ι → ℂ) (i j : ι) :
    w.v (x i * y j - x j * y i) ≤ w.wedge x y :=
  le_sup w (fun p : ι × ι => x p.1 * y p.2 - x p.2 * y p.1) (i, j)

lemma wedge_eq_zero (w : World) {ι : Type*} [Finite ι] (x y : ι → ℂ) :
    w.wedge x y = 0 ↔ ∀ i j, x i * y j = x j * y i := by
  change w.sup (fun p : ι × ι => x p.1 * y p.2 - x p.2 * y p.1) = 0 ↔ _
  rw [sup_eq_zero]
  simp [funext_iff, sub_eq_zero]

@[simp] lemma wedge_smul_left (w : World) {ι : Type*} [Finite ι] (a : ℂ) (x y : ι → ℂ) :
    w.wedge (a • x) y = w.v a * w.wedge x y := by
  change w.sup _ = w.v a * w.sup _
  rw [← sup_smul]
  congr 1
  funext p
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

@[simp] lemma wedge_smul_right (w : World) {ι : Type*} [Finite ι] (a : ℂ) (x y : ι → ℂ) :
    w.wedge x (a • y) = w.v a * w.wedge x y := by
  rw [wedge_comm, wedge_smul_left, wedge_comm]

lemma wedge_le (w : World) {ι : Type*} [Finite ι] (x y : ι → ℂ) :
    w.wedge x y ≤ w.loss 2 * w.sup x * w.sup y := by
  have hl : 0 ≤ w.loss 2 := loss_nonneg w (by norm_num)
  refine sup_le w (mul_nonneg (mul_nonneg hl (sup_nonneg w x)) (sup_nonneg w y)) ?_
  rintro ⟨i, j⟩
  refine (v_sub w (x i * y j) (x j * y i)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) hl
  · rw [map_mul]; exact mul_le_mul (le_sup w x i) (le_sup w y j) (w.v.nonneg _) (sup_nonneg w x)
  · rw [map_mul, mul_comm (w.v (x j))]
    rw [mul_comm (w.sup x)]
    exact mul_le_mul (le_sup w y i) (le_sup w x j) (w.v.nonneg _) (sup_nonneg w y)

lemma wedge_le_sub (w : World) {ι : Type*} [Finite ι] (x y : ι → ℂ) :
    w.wedge x y ≤ w.loss 2 * w.sup (x - y) * w.sup y := by
  have h : w.wedge x y = w.wedge (x - y) y := by
    apply sup_congr
    intro p
    simp only [Pi.sub_apply]
    congr 1; ring
  rw [h]
  exact wedge_le w _ _

lemma sup_sub_le_wedge (w : World) {ι : Type*} [Finite ι] (x y : ι → ℂ) (i : ι) :
    w.sup (y i • x - x i • y) ≤ w.wedge x y := by
  refine sup_le w (wedge_nonneg w _ _) fun j => ?_
  simpa [mul_comm] using le_wedge w x y j i

lemma sub_le_wedge (w : World) {ι : Type*} [Finite ι] {x y : ι → ℂ} {i : ι}
    (hx : x i = 1) (hy : y i = 1) :
    w.sup (x - y) ≤ w.wedge x y := by
  simpa [hx, hy] using sup_sub_le_wedge w x y i

lemma wedge_triangle (w : World) {ι : Type*} [Finite ι] (x y z : ι → ℂ) :
    w.wedge x z * w.sup y ≤ w.loss 2 ^ 2 *
      max (w.wedge x y * w.sup z) (w.wedge y z * w.sup x) := by
  cases isEmpty_or_nonempty ι
  · simp only [sup_of_isEmpty, mul_zero, max_self, le_refl]
  obtain ⟨k, hk⟩ := exists_eq_sup w y
  obtain ⟨⟨i, j⟩, hij⟩ := exists_eq_sup w
    (fun p : ι × ι => x p.1 * z p.2 - x p.2 * z p.1)
  change w.v (x i * z j - x j * z i) = w.wedge x z at hij
  rw [← hk, ← hij, ← map_mul]
  have hid : (x i * z j - x j * z i) * y k =
      (x i * y k - x k * y i) * z j - (x j * y k - x k * y j) * z i +
        (y i * z j - y j * z i) * x k := by ring
  rw [hid]
  have hl : 0 ≤ w.loss 2 := loss_nonneg w (by norm_num)
  have h1l : 1 ≤ w.loss 2 := by cases w <;> norm_num [World.loss]
  set M := max (w.wedge x y * w.sup z) (w.wedge y z * w.sup x)
  have hM : 0 ≤ M := le_max_of_le_left (mul_nonneg (wedge_nonneg w _ _) (sup_nonneg w _))
  refine (v_add w _ _).trans ?_
  rw [sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) hl
  · refine (v_sub w _ _).trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) hl)
    · rw [map_mul]
      exact (mul_le_mul (le_wedge w x y i k) (le_sup w z j) (w.v.nonneg _) (wedge_nonneg w _ _)).trans
        (le_max_left _ _)
    · rw [map_mul]
      exact (mul_le_mul (le_wedge w x y j k) (le_sup w z i) (w.v.nonneg _) (wedge_nonneg w _ _)).trans
        (le_max_left _ _)
  · refine le_trans ?_ (le_mul_of_one_le_left hM h1l)
    rw [map_mul]
    exact (mul_le_mul (le_wedge w y z i j) (le_sup w x k) (w.v.nonneg _) (wedge_nonneg w _ _)).trans
      (le_max_right _ _)

/-! ## Polynomial evaluation and Lipschitz bounds -/

lemma v_prod_le (w : World) {ι : Type*} (s : Finset ι) {B : ℝ} {x : ι → ℂ}
    (hx : ∀ i ∈ s, w.v (x i) ≤ B) :
    w.v (∏ i ∈ s, x i) ≤ B ^ s.card := by
  rw [map_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => w.v.nonneg _) hx

private lemma loss_mono (w : World) : Monotone w.loss := by
  intro a b h; cases w <;> simp [World.loss, h]

private lemma add_step (w : World) {R : ℝ} {u v : ℂ} {n : ℝ}
    (hu : w.v u ≤ R) (hv : w.v v ≤ w.loss n * R) :
    w.v (u + v) ≤ w.loss (n + 1) * R := by
  cases w with
  | inf e =>
    rw [loss_inf, add_mul, one_mul, add_comm (_ * _)]
    exact ((World.inf e).v.add_le _ _).trans (add_le_add hu hv)
  | fin e =>
    rw [loss_fin, one_mul] at hv ⊢
    exact (Ultra.na u v).trans (max_le hu hv)

lemma v_prod_sub_le (w : World) {ι : Type*} (s : Finset ι) {B D : ℝ} (hD : 0 ≤ D)
    {x y : ι → ℂ}
    (hx : ∀ i ∈ s, w.v (x i) ≤ B) (hy : ∀ i ∈ s, w.v (y i) ≤ B)
    (hxy : ∀ i ∈ s, w.v (x i - y i) ≤ D) :
    w.v ((∏ i ∈ s, x i) - ∏ i ∈ s, y i) ≤ w.loss s.card * B ^ (s.card - 1) * D := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using mul_nonneg (loss_nonneg w (show (0 : ℝ) ≤ 0 from le_rfl)) hD
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hx hy hxy
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have hl1 : w.loss 1 = 1 := by cases w <;> rfl
      simpa [hl1] using hxy.1
    rw [show (x i * ∏ j ∈ s, x j) - (y i * ∏ j ∈ s, y j) =
        (x i - y i) * (∏ j ∈ s, x j) + y i * ((∏ j ∈ s, x j) - ∏ j ∈ s, y j) by ring,
      mul_assoc]
    have hB0 : 0 ≤ B := (w.v.nonneg _).trans hx.1
    refine add_step w ?_ ?_
    · rw [map_mul, mul_comm (B ^ s.card) D]
      exact mul_le_mul hxy.1 (v_prod_le w s hx.2) (w.v.nonneg _) hD
    · have he : B ^ s.card = B * B ^ (s.card - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hs.card_pos]
      rw [map_mul, he]
      calc w.v (y i) * w.v ((∏ j ∈ s, x j) - ∏ j ∈ s, y j)
          ≤ B * (w.loss s.card * B ^ (s.card - 1) * D) :=
            mul_le_mul hy.1 (ih hx.2 hy.2 hxy.2) (w.v.nonneg _) hB0
        _ = w.loss s.card * (B * B ^ (s.card - 1) * D) := by ring

lemma v_monomial_sub_le (w : World) {ι : Type*} (d : ι →₀ ℕ) {B D : ℝ} (hD : 0 ≤ D)
    {x y : ι → ℂ}
    (hx : ∀ i, w.v (x i) ≤ B) (hy : ∀ i, w.v (y i) ≤ B)
    (hxy : ∀ i, w.v (x i - y i) ≤ D) :
    w.v ((∏ i ∈ d.support, x i ^ d i) - ∏ i ∈ d.support, y i ^ d i) ≤
      w.loss d.degree * B ^ (d.degree - 1) * D := by
  simpa [Finset.prod_sigma, Finsupp.degree_apply] using
    v_prod_sub_le w (d.support.sigma fun i => Finset.range (d i)) hD
      (x := fun p => x p.1) (y := fun p => y p.1)
      (fun _ _ => hx _) (fun _ _ => hy _) (fun _ _ => hxy _)

lemma v_eval_sub_le (w : World) {ι : Type*} (P : MvPolynomial ι ℂ) {B C D : ℝ}
    (hB : 1 ≤ B) (hD : 0 ≤ D) (hc : ∀ d, w.v (P.coeff d) ≤ C) {x y : ι → ℂ}
    (hx : ∀ i, w.v (x i) ≤ B) (hy : ∀ i, w.v (y i) ≤ B)
    (hxy : ∀ i, w.v (x i - y i) ≤ D) :
    w.v (P.eval x - P.eval y) ≤
      w.loss P.support.card * C * w.loss P.totalDegree * B ^ (P.totalDegree - 1) * D := by
  have hC : 0 ≤ C := (w.v.nonneg _).trans (hc 0)
  have h0 : 0 ≤ w.loss (P.totalDegree : ℝ) := loss_nonneg w (Nat.cast_nonneg _)
  have hM : 0 ≤ w.loss (P.totalDegree : ℝ) * B ^ (P.totalDegree - 1) := by positivity
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, ← Finset.sum_sub_distrib]
  refine (W.v_sum w _ _ (r := C * (w.loss P.totalDegree * B ^ (P.totalDegree - 1) * D))
    (by positivity) fun d hd => ?_).trans_eq (by ring)
  rw [← mul_sub, map_mul]
  have he : d.degree ≤ P.totalDegree := MvPolynomial.le_totalDegree hd
  have hbd : w.loss d.degree * B ^ (d.degree - 1) ≤ w.loss P.totalDegree * B ^ (P.totalDegree - 1) :=
    mul_le_mul (loss_mono w (by exact_mod_cast he))
      (pow_le_pow_right₀ hB (Nat.sub_le_sub_right he _)) (by positivity) h0
  exact mul_le_mul (hc d) ((v_monomial_sub_le w d hD hx hy hxy).trans
    (mul_le_mul_of_nonneg_right hbd hD)) (w.v.nonneg _) hC

end W

/-! ## PV Size, Peak, Chord, Affine, Product, Contraction -/

namespace PVX

variable (X : PV) (w : World)

lemma le_size (x : X.pts) (i : X.ι) : w.v (X.coord x i) ≤ X.size w x :=
  W.le_sup w (X.coord x) i

lemma one_le_size (x : X.pts) : 1 ≤ X.size w x := by
  obtain ⟨i, hi, _⟩ := X.normalized x
  simpa [hi] using le_size X w x i

lemma size_pos (x : X.pts) : 0 < X.size w x :=
  zero_lt_one.trans_le (one_le_size X w x)

lemma exists_peak (x : X.pts) : ∃ i, X.Peak w x i :=
  have : Nonempty X.ι := ⟨X.lead x⟩
  W.exists_eq_sup w (X.coord x)

lemma peak_ne {X : PV} {w : World} {x : X.pts} {i : X.ι} (h : X.Peak w x i) :
    X.coord x i ≠ 0 := by
  intro hz
  have := size_pos X w x
  rw [← h, hz, map_zero] at this
  exact lt_irrefl 0 this

lemma chord_comm (x y : X.pts) : X.chord w x y = X.chord w y x := by
  unfold PV.chord
  rw [W.wedge_comm, mul_comm]

@[simp] lemma chord_self (x : X.pts) : X.chord w x x = 0 := by
  simp [PV.chord]

lemma chord_nonneg (x y : X.pts) : 0 ≤ X.chord w x y :=
  div_nonneg (W.wedge_nonneg w _ _) (mul_pos (size_pos X w x) (size_pos X w y)).le

lemma wedge_coord (x y : X.pts) :
    w.wedge (X.coord x) (X.coord y) = X.chord w x y * X.size w x * X.size w y := by
  unfold PV.chord
  have hx := (size_pos X w x).ne'
  have hy := (size_pos X w y).ne'
  field_simp

@[simp] lemma chord_eq_zero {x y : X.pts} : X.chord w x y = 0 ↔ x = y := by
  constructor
  · intro h
    have hw : w.wedge (X.coord x) (X.coord y) = 0 := by simp [wedge_coord, h]
    exact ext X ((W.wedge_eq_zero w _ _).mp hw)
  · rintro rfl; exact chord_self X w x

lemma chord_le (x y : X.pts) : X.chord w x y ≤ w.loss 2 := by
  unfold PV.chord
  rw [div_le_iff₀ (mul_pos (size_pos X w x) (size_pos X w y))]
  exact (W.wedge_le w (X.coord x) (X.coord y)).trans_eq (by change w.loss 2 * X.size w x * X.size w y = _; ring)

lemma chord_triangle (x y z : X.pts) :
    X.chord w x z ≤ w.loss 2 ^ 2 * max (X.chord w x y) (X.chord w y z) := by
  have hx := size_pos X w x
  have hy := size_pos X w y
  have hz := size_pos X w z
  have h := W.wedge_triangle w (X.coord x) (X.coord y) (X.coord z)
  rw [wedge_coord, wedge_coord, wedge_coord] at h
  have hxyz : 0 < X.size w x * X.size w y * X.size w z := by positivity
  have h1 : X.chord w x z * (X.size w x * X.size w y * X.size w z) ≤
      w.loss 2 ^ 2 * max (X.chord w x y) (X.chord w y z) *
        (X.size w x * X.size w y * X.size w z) := by
    calc X.chord w x z * (X.size w x * X.size w y * X.size w z)
        = X.chord w x z * X.size w x * X.size w z * X.size w y := by ring
      _ ≤ w.loss 2 ^ 2 * max (X.chord w x y * X.size w x * X.size w y * X.size w z)
                             (X.chord w y z * X.size w y * X.size w z * X.size w x) := h
      _ = w.loss 2 ^ 2 * (max (X.chord w x y) (X.chord w y z) *
            (X.size w x * X.size w y * X.size w z)) := by
            congr 1
            rw [mul_assoc (X.chord w x y), mul_assoc (X.chord w x y),
                mul_assoc (X.chord w y z), mul_assoc (X.chord w y z)]
            have e1 : X.chord w x y * (X.size w x * X.size w y * X.size w z) =
                X.chord w x y * (X.size w x * X.size w y * X.size w z) := rfl
            have e2 : X.size w y * X.size w z * X.size w x = X.size w x * X.size w y * X.size w z := by ring
            rw [e2, max_mul_of_nonneg _ _ hxyz.le]
      _ = w.loss 2 ^ 2 * max (X.chord w x y) (X.chord w y z) *
            (X.size w x * X.size w y * X.size w z) := by ring
  exact le_of_mul_le_mul_right h1 hxyz

lemma chord_triangle_ultra [Ultra w.v] (x y z : X.pts) :
    X.chord w x z ≤ max (X.chord w x y) (X.chord w y z) := by
  simpa [W.loss_ultra] using chord_triangle X w x y z

lemma minor_le_chord (x y : X.pts) (i j : X.ι) :
    w.v (X.coord x i * X.coord y j - X.coord x j * X.coord y i) ≤
      X.chord w x y * X.size w x * X.size w y := by
  rw [← wedge_coord]; exact W.le_wedge w _ _ _ _

lemma wedge_rep (x y : X.pts) (a b : ℂ) :
    w.wedge (a • X.coord x) (b • X.coord y) =
      X.chord w x y * w.sup (a • X.coord x) * w.sup (b • X.coord y) := by
  rw [W.wedge_smul_left, W.wedge_smul_right, wedge_coord,
    W.sup_smul, W.sup_smul]
  change _ = X.chord w x y * (w.v a * X.size w x) * (w.v b * X.size w y)
  ring

lemma chord_le_sub (x y : X.pts) (a b : ℂ) :
    X.chord w x y * w.sup (a • X.coord x) ≤
      w.loss 2 * w.sup (a • X.coord x - b • X.coord y) := by
  rcases eq_or_ne b 0 with rfl | hb
  · rw [zero_smul, sub_zero]
    have hcl := chord_le X w x y
    exact mul_le_mul_of_nonneg_right hcl (W.sup_nonneg w _)
  have hby : 0 < w.sup (b • X.coord y) := by
    rw [W.sup_smul]
    exact mul_pos (w.v.pos hb) (size_pos X w y)
  exact le_of_mul_le_mul_right (by rw [← wedge_rep]; exact W.wedge_le_sub w _ _) hby

lemma coord_le_chord (x y : X.pts) (i : X.ι) :
    w.v (X.coord x i) / X.size w x ≤
      w.loss 2 * max (X.chord w x y) (w.v (X.coord y i) / X.size w y) := by
  obtain ⟨j, hj⟩ := exists_peak X w y
  have h := W.v_add w
    (X.coord x i * X.coord y j - X.coord x j * X.coord y i)
    (X.coord x j * X.coord y i)
  rw [sub_add_cancel] at h
  have hpos : 0 < X.size w x * X.size w y := mul_pos (size_pos X w x) (size_pos X w y)
  have hl : 0 ≤ w.loss 2 := W.loss_nonneg w (by norm_num)
  have hm : w.v (X.coord x i) * X.size w y ≤
      w.loss 2 * max (X.chord w x y * (X.size w x * X.size w y))
                     (w.v (X.coord y i) * X.size w x) := by
    calc w.v (X.coord x i) * X.size w y
        = w.v (X.coord x i * X.coord y j) := by rw [map_mul, hj]
      _ ≤ w.loss 2 * max (w.v (X.coord x i * X.coord y j - X.coord x j * X.coord y i))
                         (w.v (X.coord x j * X.coord y i)) := h
      _ ≤ w.loss 2 * max (X.chord w x y * (X.size w x * X.size w y))
                         (w.v (X.coord y i) * X.size w x) := by
          refine mul_le_mul_of_nonneg_left (max_le_max ?_ ?_) hl
          · simpa [mul_assoc] using minor_le_chord X w x y i j
          · rw [map_mul, mul_comm]
            exact mul_le_mul_of_nonneg_left (le_size X w x j) (w.v.nonneg _)
  have hd := div_le_div_of_nonneg_right hm hpos.le
  have hsx := (size_pos X w x).ne'
  have hsy := (size_pos X w y).ne'
  calc w.v (X.coord x i) / X.size w x
      = (w.v (X.coord x i) * X.size w y) / (X.size w x * X.size w y) := by field_simp
    _ ≤ w.loss 2 * max (X.chord w x y * (X.size w x * X.size w y))
                       (w.v (X.coord y i) * X.size w x) / (X.size w x * X.size w y) := hd
    _ = w.loss 2 * max (X.chord w x y) (w.v (X.coord y i) / X.size w y) := by
        rw [mul_div_assoc, ← max_div_div_right hpos.le]
        congr 2
        · field_simp
        · field_simp

lemma peak_of_chord_lt_one {X : PV} {w : World} [Ultra w.v] {x y : X.pts} {i : X.ι}
    (hx : X.Peak w x i) (h : X.chord w x y < 1) : X.Peak w y i := by
  have h1 := coord_le_chord X w x y i
  rw [W.loss_ultra, one_mul, hx, div_self (size_pos X w x).ne'] at h1
  have hge : 1 ≤ w.v (X.coord y i) / X.size w y := by
    rcases le_max_iff.mp h1 with hh | hh
    · linarith
    · exact hh
  have hle : w.v (X.coord y i) / X.size w y ≤ 1 :=
    (div_le_one (size_pos X w y)).mpr (le_size X w y i)
  exact (div_eq_one_iff_eq (size_pos X w y).ne').mp (le_antisymm hle hge)

/-! ## Affine patch comparisons -/

lemma aff_eq_inv_smul (x : X.pts) (i : X.ι) :
    aff X x i = (X.coord x i)⁻¹ • X.coord x :=
  funext fun _ => div_eq_inv_mul _ _

lemma sup_aff (x : X.pts) (i : X.ι) :
    w.sup (aff X x i) = X.size w x / w.v (X.coord x i) := by
  rw [aff_eq_inv_smul, W.sup_smul, map_inv₀, div_eq_inv_mul]
  rfl

lemma peak_iff_sup_aff (x : X.pts) (i : X.ι) :
    X.Peak w x i ↔ w.sup (aff X x i) = 1 := by
  rw [sup_aff]
  constructor
  · intro h; rw [PV.Peak] at h; rw [h, div_self (size_pos X w x).ne']
  · intro h
    by_cases h0 : w.v (X.coord x i) = 0
    · simp [h0] at h
    exact ((div_eq_one_iff_eq h0).mp h).symm

lemma wedge_aff (x y : X.pts) (i j : X.ι) :
    w.wedge (aff X x i) (aff X y j) =
      X.chord w x y * w.sup (aff X x i) * w.sup (aff X y j) := by
  rw [aff_eq_inv_smul, aff_eq_inv_smul, wedge_rep]

lemma aff_sub_le {x y : X.pts} {i : X.ι} (hx : X.coord x i ≠ 0) (hy : X.coord y i ≠ 0) :
    w.sup (aff X x i - aff X y i) ≤
      X.chord w x y * w.sup (aff X x i) * w.sup (aff X y i) := by
  rw [← wedge_aff]
  exact W.sub_le_wedge w (i := i) (div_self hx) (div_self hy)

lemma chord_le_aff {x : X.pts} {i : X.ι} (hx : X.coord x i ≠ 0) (y : X.pts) :
    X.chord w x y ≤ w.loss 2 * w.sup (aff X x i - aff X y i) := by
  have h1 : 1 ≤ w.sup (aff X x i) := by
    rw [sup_aff]
    exact (one_le_div (w.v.pos hx)).mpr (le_size X w x i)
  have h2 := chord_le_sub X w x y (X.coord x i)⁻¹ (X.coord y i)⁻¹
  rw [← aff_eq_inv_smul, ← aff_eq_inv_smul] at h2
  exact (le_mul_of_one_le_right (chord_nonneg X w x y) h1).trans h2

lemma peak_aff_le {X : PV} {w : World} {x : X.pts} {i : X.ι} (hx : X.Peak w x i) (j : X.ι) :
    w.v (aff X x i j) ≤ 1 := by
  change w.v (X.coord x j / X.coord x i) ≤ 1
  rw [map_div₀, hx]
  exact (div_le_one (size_pos X w x)).mpr (le_size X w x j)

lemma peak_aff_sub_eq {X : PV} {w : World} [Ultra w.v] {x y : X.pts} {i : X.ι}
    (hx : X.Peak w x i) (hy : X.Peak w y i) :
    w.sup (aff X x i - aff X y i) = X.chord w x y := by
  apply le_antisymm
  · have := aff_sub_le X w (peak_ne hx) (peak_ne hy)
    rwa [(peak_iff_sup_aff X w x i).mp hx, (peak_iff_sup_aff X w y i).mp hy, mul_one, mul_one] at this
  · simpa [W.loss_ultra] using chord_le_aff X w (peak_ne hx) y

/-! ## Product chord and alignment -/

lemma exists_align (x y : X.pts) :
    ∃ c : ℂ, w.v c * X.size w y ≤ X.size w x ∧
      w.sup (X.coord x - c • X.coord y) ≤ X.chord w x y * X.size w x := by
  obtain ⟨i, hi⟩ := exists_peak X w y
  let c := X.coord x i / X.coord y i
  have hvc : w.v c * X.size w y = w.v (X.coord x i) := by
    rw [show c = X.coord x i / X.coord y i from rfl, map_div₀, hi,
      div_mul_cancel₀ _ (size_pos X w y).ne']
  refine ⟨c, hvc.le.trans (le_size X w x i), ?_⟩
  have e : X.coord y i • (X.coord x - c • X.coord y) =
      X.coord y i • X.coord x - X.coord x i • X.coord y := by
    rw [smul_sub, smul_smul, show X.coord y i * c = X.coord x i from
      mul_div_cancel₀ _ (peak_ne hi)]
  have h := W.sup_sub_le_wedge w (X.coord x) (X.coord y) i
  rw [← e, W.sup_smul, hi, wedge_coord] at h
  exact le_of_mul_le_mul_left (by linarith) (size_pos X w y)

lemma size_prod (Y : PV) (p : X.pts × Y.pts) :
    (X.prod Y).size w p = X.size w p.1 * Y.size w p.2 := by
  apply le_antisymm
  · refine W.sup_le w (mul_nonneg (size_pos X w p.1).le (size_pos Y w p.2).le) fun k => ?_
    obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective k
    change w.v (X.coord p.1 i * Y.coord p.2 j) ≤ _
    rw [map_mul]
    exact mul_le_mul (le_size X w p.1 i) (le_size Y w p.2 j) (w.v.nonneg _) (size_pos X w p.1).le
  · obtain ⟨i, hi⟩ := exists_peak X w p.1
    obtain ⟨j, hj⟩ := exists_peak Y w p.2
    have h := le_size (X.prod Y) w p (toLex (i, j))
    change w.v (X.coord p.1 i * Y.coord p.2 j) ≤ _ at h
    rwa [map_mul, hi, hj] at h

lemma chord_prod_le (Y : PV) (p q : X.pts × Y.pts) :
    (X.prod Y).chord w p q ≤ w.loss 2 * max (X.chord w p.1 q.1) (Y.chord w p.2 q.2) := by
  have hp1 := size_pos X w p.1
  have hp2 := size_pos Y w p.2
  have hq1 := size_pos X w q.1
  have hq2 := size_pos Y w q.2
  have hl := W.loss_nonneg w (show (0 : ℝ) ≤ 2 by norm_num)
  change w.wedge ((X.prod Y).coord p) ((X.prod Y).coord q) /
    ((X.prod Y).size w p * (X.prod Y).size w q) ≤ _
  rw [size_prod, size_prod, div_le_iff₀ (by positivity)]
  refine W.sup_le w (by
    have hm : 0 ≤ max (X.chord w p.1 q.1) (Y.chord w p.2 q.2) :=
      le_max_of_le_left (chord_nonneg X w p.1 q.1)
    positivity) ?_
  rintro ⟨s, t⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective s
  obtain ⟨⟨k, l⟩, rfl⟩ := toLex.surjective t
  have e : X.coord p.1 i * Y.coord p.2 j * (X.coord q.1 k * Y.coord q.2 l) -
      X.coord p.1 k * Y.coord p.2 l * (X.coord q.1 i * Y.coord q.2 j) =
    (X.coord p.1 i * X.coord q.1 k - X.coord p.1 k * X.coord q.1 i) *
      (Y.coord p.2 j * Y.coord q.2 l) +
    (Y.coord p.2 j * Y.coord q.2 l - Y.coord p.2 l * Y.coord q.2 j) *
      (X.coord q.1 i * X.coord p.1 k) := by ring
  change w.v (X.coord p.1 i * Y.coord p.2 j * (X.coord q.1 k * Y.coord q.2 l) -
    X.coord p.1 k * Y.coord p.2 l * (X.coord q.1 i * Y.coord q.2 j)) ≤ _
  rw [e]
  refine (W.v_add w _ _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) hl
  · rw [map_mul, map_mul]
    have h1 := mul_le_mul (minor_le_chord X w p.1 q.1 i k)
      (mul_le_mul (le_size Y w p.2 j) (le_size Y w q.2 l) (w.v.nonneg _) hp2.le)
      (by positivity) (by have := chord_nonneg X w p.1 q.1; positivity)
    exact h1.trans (by
      have hm : X.chord w p.1 q.1 ≤ max (X.chord w p.1 q.1) (Y.chord w p.2 q.2) := le_max_left _ _
      calc X.chord w p.1 q.1 * X.size w p.1 * X.size w q.1 * (Y.size w p.2 * Y.size w q.2)
          = X.chord w p.1 q.1 * (X.size w p.1 * Y.size w p.2 * (X.size w q.1 * Y.size w q.2)) := by ring
        _ ≤ max (X.chord w p.1 q.1) (Y.chord w p.2 q.2) *
              (X.size w p.1 * Y.size w p.2 * (X.size w q.1 * Y.size w q.2)) :=
            mul_le_mul_of_nonneg_right hm (by positivity))
  · rw [map_mul, map_mul]
    have h1 := mul_le_mul (minor_le_chord Y w p.2 q.2 j l)
      (mul_le_mul (le_size X w q.1 i) (le_size X w p.1 k) (w.v.nonneg _) hq1.le)
      (by positivity) (by have := chord_nonneg Y w p.2 q.2; positivity)
    exact h1.trans (by
      have hm : Y.chord w p.2 q.2 ≤ max (X.chord w p.1 q.1) (Y.chord w p.2 q.2) := le_max_right _ _
      calc Y.chord w p.2 q.2 * Y.size w p.2 * Y.size w q.2 * (X.size w q.1 * X.size w p.1)
          = Y.chord w p.2 q.2 * (X.size w p.1 * Y.size w p.2 * (X.size w q.1 * Y.size w q.2)) := by ring
        _ ≤ max (X.chord w p.1 q.1) (Y.chord w p.2 q.2) *
              (X.size w p.1 * Y.size w p.2 * (X.size w q.1 * Y.size w q.2)) :=
            mul_le_mul_of_nonneg_right hm (by positivity))

lemma le_chord_prod (Y : PV) (p q : X.pts × Y.pts) :
    max (X.chord w p.1 q.1) (Y.chord w p.2 q.2) ≤ w.loss 2 * (X.prod Y).chord w p q := by
  obtain ⟨c, -, hc⟩ := exists_align (X.prod Y) w p q
  rw [size_prod] at hc
  apply max_le
  · obtain ⟨j, hj⟩ := exists_peak Y w p.2
    have h : w.sup (Y.coord p.2 j • X.coord p.1 - (c * Y.coord q.2 j) • X.coord q.1) ≤
        w.sup ((X.prod Y).coord p - c • (X.prod Y).coord q) := by
      refine W.sup_le w (W.sup_nonneg w _) fun i => ?_
      refine le_trans ?_ (W.le_sup w _ (toLex (i, j)))
      change w.v (Y.coord p.2 j * X.coord p.1 i - c * Y.coord q.2 j * X.coord q.1 i) ≤
             w.v (X.coord p.1 i * Y.coord p.2 j - c * (X.coord q.1 i * Y.coord q.2 j))
      exact le_of_eq (congrArg _ (by ring))
    have hcl := chord_le_sub X w p.1 q.1 (Y.coord p.2 j) (c * Y.coord q.2 j)
    rw [W.sup_smul, hj] at hcl
    have hh : X.chord w p.1 q.1 * (Y.size w p.2 * X.size w p.1) ≤
        w.loss 2 * ((X.prod Y).chord w p q * (X.size w p.1 * Y.size w p.2)) :=
      hcl.trans (mul_le_mul_of_nonneg_left (h.trans hc) (W.loss_nonneg w (by norm_num)))
    exact le_of_mul_le_mul_right (by linarith) (mul_pos (size_pos X w p.1) (size_pos Y w p.2))
  · obtain ⟨i, hi⟩ := exists_peak X w p.1
    have h : w.sup (X.coord p.1 i • Y.coord p.2 - (c * X.coord q.1 i) • Y.coord q.2) ≤
        w.sup ((X.prod Y).coord p - c • (X.prod Y).coord q) := by
      refine W.sup_le w (W.sup_nonneg w _) fun j => ?_
      refine le_trans ?_ (W.le_sup w _ (toLex (i, j)))
      change w.v (X.coord p.1 i * Y.coord p.2 j - c * X.coord q.1 i * Y.coord q.2 j) ≤
             w.v (X.coord p.1 i * Y.coord p.2 j - c * (X.coord q.1 i * Y.coord q.2 j))
      exact le_of_eq (congrArg _ (by ring))
    have hcl := chord_le_sub Y w p.2 q.2 (X.coord p.1 i) (c * X.coord q.1 i)
    rw [W.sup_smul, hi] at hcl
    have hh : Y.chord w p.2 q.2 * (X.size w p.1 * Y.size w p.2) ≤
        w.loss 2 * ((X.prod Y).chord w p q * (X.size w p.1 * Y.size w p.2)) :=
      hcl.trans (mul_le_mul_of_nonneg_left (h.trans hc) (W.loss_nonneg w (by norm_num)))
    exact le_of_mul_le_mul_right (by linarith) (mul_pos (size_pos X w p.1) (size_pos Y w p.2))

/-! ## Completeness and contraction principle -/

private lemma closed_aff {F : Type*} [NontriviallyNormedField F]
    (e : ℂ ≃+* F) (i : X.ι) :
    IsClosed ((fun x => e ∘ aff X x i) '' {x : X.pts | X.coord x i ≠ 0}) := by
  apply isClosed_of_closure_subset
  intro z hz
  let u := e.symm ∘ z
  have he : e ∘ u = z := funext fun j => e.apply_symm_apply _
  have hi : u i = 1 := by
    apply e.injective
    rw [map_one, show e (u i) = z i from congrFun he _]
    exact closure_minimal (t := {z : X.ι → F | z i = 1})
      (by rintro _ ⟨x, hx, rfl⟩; simpa [aff] using congrArg e (div_self hx))
      (isClosed_eq (show Continuous (fun z : X.ι → F => z i) from continuous_apply i) continuous_const) hz
  have hn : u ≠ 0 := by intro h; simp [h] at hi
  have hv (d : ℕ) (P : MvPolynomial X.ι ℂ) (hd : P.IsHomogeneous d)
      (hp : ∀ x : X.pts, P.eval (X.coord x) = 0) : P.eval u = 0 := by
    apply e.injective
    change e.toRingHom _ = e.toRingHom _
    rw [MvPolynomial.map_eval, map_zero, show e.toRingHom ∘ u = z from he]
    refine closure_minimal (t := {z | (P.map e.toRingHom).eval z = 0}) ?_
      (isClosed_eq (MvPolynomial.continuous_eval _) continuous_const) hz
    rintro _ ⟨x, -, rfl⟩
    change (P.map e.toRingHom).eval (e.toRingHom ∘ aff X x i) = 0
    rw [← MvPolynomial.map_eval, aff_eq_inv_smul, eval_smul hd, hp, mul_zero, map_zero]
  obtain ⟨x, c, hx⟩ := cut_smul X hn hv
  rw [hx, Pi.smul_apply, smul_eq_mul] at hi
  have hxi : X.coord x i ≠ 0 := by intro h; simp [h] at hi
  refine ⟨x, hxi, ?_⟩
  have hu : aff X x i = u := by
    rw [hx, aff_eq_inv_smul, ← inv_eq_of_mul_eq_one_left hi]
  change e ∘ aff X x i = z
  rw [hu, he]

private lemma cp_dist {p : Nat.Primes} (e : ℂ ≃+* Cp p) (i : X.ι) (x y : X.pts) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    dist (e ∘ aff X x i) (e ∘ aff X y i) = (World.fin e).sup (aff X x i - aff X y i) := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  rw [dist_eq_norm, show e ∘ aff X x i - e ∘ aff X y i =
    e ∘ (aff X x i - aff X y i) from funext fun j => (map_sub e _ _).symm]
  generalize aff X x i - aff X y i = z
  exact le_antisymm
    ((pi_norm_le_iff_of_nonneg (W.sup_nonneg (World.fin e) z)).mpr fun j => W.le_sup (World.fin e) z j)
    (W.sup_le (World.fin e) (norm_nonneg _) fun j => norm_le_pi_norm (e ∘ z) j)

private lemma complete_ball [Ultra w.v] (a : X.pts) {r : ℝ} (hr : r < 1) :
    ∃ _ : MetricSpace {x : X.pts // X.chord w x a ≤ r},
      CompleteSpace {x : X.pts // X.chord w x a ≤ r} ∧
      ∀ x y : {x : X.pts // X.chord w x a ≤ r}, dist x y = X.chord w x.val y.val := by
  cases w with
  | inf g => exact (W.not_ultra g inferInstance).elim
  | @fin p e =>
    letI : Fact p.val.Prime := ⟨p.property⟩
    let w' := World.fin e
    let B := {x : X.pts // X.chord w' x a ≤ r}
    obtain ⟨i, hi⟩ := exists_peak X w' a
    have hp (x : B) : X.Peak w' x.val i :=
      peak_of_chord_lt_one hi (by rw [chord_comm]; exact x.property.trans_lt hr)
    let f (x : B) := e ∘ aff X x.val i
    have hd (x y : B) : dist (f x) (f y) = X.chord w' x.val y.val :=
      (cp_dist X e i x.val y.val).trans (peak_aff_sub_eq (hp x) (hp y))
    have hinj : Function.Injective f := fun x y h =>
      Subtype.ext ((chord_eq_zero X w').mp (by rw [← hd, h, dist_self]))
    letI : MetricSpace B := MetricSpace.induced f hinj inferInstance
    have hiso : Isometry f := Isometry.of_dist_eq fun _ _ => rfl
    refine ⟨inferInstanceAs (MetricSpace B), hiso.isUniformInducing.completeSpace ?_, hd⟩
    have hrge : Set.range f =
        (fun x => e ∘ aff X x i) '' {x : X.pts | X.coord x i ≠ 0} ∩
        Metric.closedBall (e ∘ aff X a i) r := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨⟨x.val, peak_ne (hp x), rfl⟩, ?_⟩
        exact Metric.mem_closedBall.mpr
          (((cp_dist X e i x.val a).trans (peak_aff_sub_eq (hp x) hi)).le.trans x.property)
      · rintro ⟨⟨x, hx, rfl⟩, he⟩
        have h : w'.sup (aff X x i - aff X a i) ≤ r :=
          (cp_dist X e i x a).ge.trans (Metric.mem_closedBall.mp he)
        have hch : X.chord w' x a ≤ r := by
          have := chord_le_aff X w' hx a
          rw [show w'.loss 2 = 1 from W.loss_fin e 2, one_mul] at this
          exact this.trans h
        exact ⟨⟨x, hch⟩, rfl⟩
    rw [hrge]
    exact ((closed_aff X e i).inter Metric.isClosed_closedBall).isComplete

lemma chord_fixedPoint [Ultra w.v] (a : X.pts)
    {r K : ℝ} (_hr0 : 0 ≤ r) (hr : r < 1) (hK0 : 0 ≤ K) (hK : K < 1)
    (f : X.pts → X.pts)
    (hf : ∀ x, X.chord w x a ≤ r → X.chord w (f x) a ≤ r)
    (hc : ∀ x y, X.chord w x a ≤ r → X.chord w y a ≤ r →
      X.chord w (f x) (f y) ≤ K * X.chord w x y) :
    ∃ x, X.chord w x a ≤ r ∧ f x = x := by
  obtain ⟨_, _, hd⟩ := complete_ball X w a hr
  let B := {x : X.pts // X.chord w x a ≤ r}
  have : Nonempty B := ⟨⟨a, by simpa⟩⟩
  let g (x : B) : B := ⟨f x.val, hf _ x.property⟩
  have hg : ContractingWith ⟨K, hK0⟩ g :=
    ⟨hK, LipschitzWith.of_dist_le_mul fun x y => by
      rw [hd, hd]; exact hc _ _ x.property y.property⟩
  exact ⟨_, (ContractingWith.fixedPoint g hg).property,
    congrArg Subtype.val hg.fixedPoint_isFixedPt⟩

end PVX

/-! ## Mixed differences in an ultrametric field -/

namespace Mixed

abbrev Quad := Bool × Bool → ℂ

def diff (f : Quad) : ℂ :=
  f (true, true) - f (true, false) - f (false, true) + f (false, false)

structure Small (w : World) (r : ℝ) (f : Quad) : Prop where
  base (p : Bool × Bool) : w.v (f p) ≤ 1
  close (p : Bool × Bool) : w.v (f p - f (false, false)) ≤ r

structure Flat (w : World) (r : ℝ) (f : Quad) : Prop extends Small w r f where
  mixed : w.v (diff f) ≤ r ^ 2

private lemma ultra_max2 {w : World} [Ultra w.v] {a b : ℂ} {B : ℝ}
    (ha : w.v a ≤ B) (hb : w.v b ≤ B) : w.v (a + b) ≤ B :=
  (Ultra.na a b).trans (max_le ha hb)

private lemma ultra_sub2 {w : World} [Ultra w.v] {a b : ℂ} {B : ℝ}
    (ha : w.v a ≤ B) (hb : w.v b ≤ B) : w.v (a - b) ≤ B := by
  rw [sub_eq_add_neg]; exact ultra_max2 ha (by rwa [w.v.map_neg])

lemma flat_const {w : World} {r : ℝ} (hr : 0 ≤ r) {a : ℂ} (ha : w.v a ≤ 1) :
    Flat w r (fun _ => a) :=
  ⟨⟨fun _ => ha, fun _ => by simpa⟩, by simpa [diff] using sq_nonneg r⟩

lemma Flat.add {w : World} [Ultra w.v] {r : ℝ} {f g : Quad}
    (hf : Flat w r f) (hg : Flat w r g) : Flat w r (f + g) where
  base p := ultra_max2 (hf.base p) (hg.base p)
  close p := by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact ultra_max2 (hf.close p) (hg.close p)
  mixed := by
    rw [show diff (f + g) = diff f + diff g by unfold diff; simp only [Pi.add_apply]; ring]
    exact ultra_max2 hf.mixed hg.mixed

lemma Small.leibniz {w : World} [Ultra w.v] {r : ℝ} {f g : Quad}
    (hf : Small w r f) (hg : Small w r g) :
    w.v (diff (f * g) - f (false, false) * diff g - g (false, false) * diff f) ≤ r ^ 2 := by
  let h p := (f p - f (false, false)) * (g p - g (false, false))
  have hh (p : Bool × Bool) : w.v (h p) ≤ r ^ 2 := by
    change w.v ((f p - f (false, false)) * (g p - g (false, false))) ≤ r ^ 2
    rw [map_mul, sq]
    exact mul_le_mul (hf.close p) (hg.close p) (w.v.nonneg _) ((w.v.nonneg _).trans (hf.close p))
  rw [show diff (f * g) - f (false, false) * diff g - g (false, false) * diff f =
    h (true, true) - h (true, false) - h (false, true) by
      simp only [diff, Pi.mul_apply, h]; ring]
  exact ultra_sub2 (ultra_sub2 (hh (true, true)) (hh (true, false))) (hh (false, true))

lemma Flat.mul {w : World} [Ultra w.v] {r : ℝ} {f g : Quad}
    (hf : Flat w r f) (hg : Flat w r g) : Flat w r (f * g) where
  base p := by
    rw [Pi.mul_apply, map_mul]
    calc w.v (f p) * w.v (g p) ≤ 1 * 1 :=
          mul_le_mul (hf.base p) (hg.base p) (w.v.nonneg _) zero_le_one
      _ = 1 := one_mul 1
  close p := by
    rw [Pi.mul_apply, Pi.mul_apply,
      show f p * g p - f (false, false) * g (false, false) =
        (f p - f (false, false)) * g p + f (false, false) * (g p - g (false, false)) by ring]
    refine ultra_max2 ?_ ?_
    · rw [map_mul]
      calc w.v (f p - f (false, false)) * w.v (g p)
          ≤ r * 1 := mul_le_mul (hf.close p) (hg.base p) (w.v.nonneg _) ((w.v.nonneg _).trans (hf.close p))
        _ = r := mul_one r
    · rw [map_mul]
      calc w.v (f (false, false)) * w.v (g p - g (false, false))
          ≤ 1 * r := mul_le_mul (hf.base (false, false)) (hg.close p) (w.v.nonneg _) zero_le_one
        _ = r := one_mul r
  mixed := by
    have hl := hf.toSmall.leibniz hg.toSmall
    have h1 : w.v (f (false, false) * diff g) ≤ r ^ 2 := by
      rw [map_mul]
      calc w.v (f (false, false)) * w.v (diff g)
          ≤ 1 * r ^ 2 := mul_le_mul (hf.base (false, false)) hg.mixed (w.v.nonneg _) zero_le_one
        _ = r ^ 2 := one_mul _
    have h2 : w.v (g (false, false) * diff f) ≤ r ^ 2 := by
      rw [map_mul]
      calc w.v (g (false, false)) * w.v (diff f)
          ≤ 1 * r ^ 2 := mul_le_mul (hg.base (false, false)) hf.mixed (w.v.nonneg _) zero_le_one
        _ = r ^ 2 := one_mul _
    have he : diff (f * g) =
        (diff (f * g) - f (false, false) * diff g - g (false, false) * diff f) +
          f (false, false) * diff g + g (false, false) * diff f := by ring
    rw [he]
    exact ultra_max2 (ultra_max2 hl h1) h2

lemma Small.cancel {w : World} [Ultra w.v] {r : ℝ} {f g : Quad}
    (hf : Small w r f) (hg : Flat w r g) (hu : w.v (g (false, false)) = 1)
    (h : Flat w r (f * g)) : Flat w r f := by
  refine ⟨hf, ?_⟩
  have hl := hf.leibniz hg.toSmall
  have h1 : w.v (f (false, false) * diff g) ≤ r ^ 2 := by
    rw [map_mul]
    calc w.v (f (false, false)) * w.v (diff g)
        ≤ 1 * r ^ 2 := mul_le_mul (hf.base (false, false)) hg.mixed (w.v.nonneg _) zero_le_one
      _ = r ^ 2 := one_mul _
  have he : g (false, false) * diff f =
      diff (f * g) - f (false, false) * diff g -
        (diff (f * g) - f (false, false) * diff g - g (false, false) * diff f) := by ring
  have hmul : w.v (g (false, false) * diff f) ≤ r ^ 2 := by
    rw [he]
    exact ultra_sub2 (ultra_sub2 h.mixed h1) hl
  rwa [map_mul, hu, one_mul] at hmul

private def quadSubsemiring (w : World) [Ultra w.v] {r : ℝ} (hr : 0 ≤ r) : Subsemiring Quad :=
  { carrier := {f | Flat w r f}, mul_mem' := Flat.mul, one_mem' := flat_const hr (a := 1) (by simp), add_mem' := Flat.add, zero_mem' := flat_const hr (a := 0) (by simp) }

lemma flat_eval {w : World} [Ultra w.v] {r : ℝ} (hr : 0 ≤ r) {ι : Type*}
    (P : MvPolynomial ι ℂ) (hc : ∀ d, w.v (P.coeff d) ≤ 1)
    (x : Bool × Bool → ι → ℂ) (hx : ∀ i, Flat w r (fun p => x p i)) :
    Flat w r (fun p => P.eval (x p)) := by
  let S := quadSubsemiring w hr
  let v i : Quad := fun p => x p i
  let a d : Quad := fun _ => P.coeff d
  have he : (fun p => P.eval (x p)) =
      ∑ d ∈ P.support, a d * ∏ i ∈ d.support, v i ^ d i := by
    funext p
    simp [MvPolynomial.eval_eq, a, v]
  rw [he]
  exact S.sum_mem fun d _ => S.mul_mem (flat_const hr (hc d))
    (S.prod_mem fun i _ => S.pow_mem (hx i) _)

end Mixed

/-! ## Invariant gap distance -/

namespace AVX

open PVX

variable (X : AV) (w : World)

def gap (x y : X.pts) : ℝ := ⨆ z : X.pts, X.chord w (x + z) (y + z)

lemma gap_le {x y : X.pts} {r : ℝ} (h : ∀ z : X.pts, X.chord w (x + z) (y + z) ≤ r) :
    gap X w x y ≤ r := ciSup_le h

lemma le_gap (x y z : X.pts) : X.chord w (x + z) (y + z) ≤ gap X w x y :=
  le_ciSup (f := fun z => X.chord w (x + z) (y + z))
    ⟨w.loss 2, by rintro _ ⟨z, rfl⟩; exact chord_le X.toPV w _ _⟩ z

lemma chord_le_gap (x y : X.pts) : X.chord w x y ≤ gap X w x y := by
  simpa using le_gap X w x y 0

lemma gap_nonneg (x y : X.pts) : 0 ≤ gap X w x y :=
  (chord_nonneg X.toPV w x y).trans (chord_le_gap X w x y)

lemma gap_comm (x y : X.pts) : gap X w x y = gap X w y x :=
  iSup_congr fun _ => chord_comm X.toPV w _ _

@[simp] lemma gap_add_right (x y z : X.pts) : gap X w (x + z) (y + z) = gap X w x y := by
  apply le_antisymm
  · refine gap_le X w fun u => ?_
    rw [add_assoc, add_assoc]
    exact le_gap X w x y _
  · refine gap_le X w fun u => ?_
    simpa [add_assoc] using le_gap X w (x + z) (y + z) (-z + u)

@[simp] lemma gap_sub_zero (x y : X.pts) : gap X w (x - y) 0 = gap X w x y := by
  rw [← gap_add_right X w _ _ y, sub_add_cancel, zero_add]

lemma gap_eq {x y z t : X.pts} (h : x - y = z - t) : gap X w x y = gap X w z t := by
  rw [← gap_sub_zero, h, gap_sub_zero]

@[simp] lemma gap_neg (x y : X.pts) : gap X w (-x) (-y) = gap X w x y := by
  rw [gap_comm]
  exact gap_eq X w (by abel)

lemma gap_triangle [Ultra w.v] (x y z : X.pts) :
    gap X w x z ≤ max (gap X w x y) (gap X w y z) :=
  gap_le X w fun u => (chord_triangle_ultra X.toPV w _ (y + u) _).trans
    (max_le_max (le_gap X w x y u) (le_gap X w y z u))

lemma gap_add [Ultra w.v] (x y z t : X.pts) :
    gap X w (x + y) (z + t) ≤ max (gap X w x z) (gap X w y t) := by
  have h1 := gap_triangle X w (x + y) (z + y) (z + t)
  have h2 : gap X w (z + y) (z + t) = gap X w y t := by
    rw [add_comm z y, add_comm z t, gap_add_right]
  rwa [gap_add_right, h2] at h1

lemma gap_sub [Ultra w.v] (x y z t : X.pts) :
    gap X w (x - y) (z - t) ≤ max (gap X w x z) (gap X w y t) := by
  simpa only [sub_eq_add_neg, gap_neg] using gap_add X w x (-y) z (-t)

lemma gap_nsmul [Ultra w.v] (n : ℕ) (x y : X.pts) :
    gap X w (n • x) (n • y) ≤ gap X w x y := by
  induction n with
  | zero =>
    simp only [zero_smul]
    have h0 : gap X w 0 0 = 0 := by
      refine le_antisymm (gap_le X w fun z => ?_) (gap_nonneg X w 0 0)
      rw [chord_self]
    rw [h0]
    exact gap_nonneg X w x y
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    exact (gap_add X w _ _ _ _).trans (max_le ih le_rfl)

lemma gap_zsmul [Ultra w.v] (n : ℤ) (x y : X.pts) :
    gap X w (n • x) (n • y) ≤ gap X w x y := by
  cases n with
  | ofNat m => simpa using gap_nsmul X w m x y
  | negSucc m =>
    rw [negSucc_zsmul, negSucc_zsmul, gap_neg]
    exact gap_nsmul X w _ _ _

end AVX

end Conjectures.Bsd.ShaAvCoarseShiftLaw
