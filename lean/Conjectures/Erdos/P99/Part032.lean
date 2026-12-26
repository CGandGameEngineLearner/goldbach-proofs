import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part008
import Conjectures.Erdos.P99.Part030
import Conjectures.Erdos.P99.Part031

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- E99Hoop.Wave.Mirror
open scoped EuclideanGeometry
open Real
namespace E99Hoop
noncomputable section
def mirX (v : R2d) : R2d := !₂[v 0, -v 1]
@[simp] theorem mirX_zero_coord (v : R2d) : mirX v 0 = v 0 := rfl
@[simp] theorem mirX_one_coord (v : R2d) : mirX v 1 = -v 1 := rfl
theorem mirX_add (v w : R2d) : mirX (v + w) = mirX v + mirX w := by
  apply ext2 <;> simp <;> ring
theorem mirX_sub (v w : R2d) : mirX (v - w) = mirX v - mirX w := by
  apply ext2 <;> simp <;> ring
theorem mirX_smul (c : ℝ) (v : R2d) : mirX (c • v) = c • mirX v := by
  apply ext2 <;> simp
theorem inner_mirX (v w : R2d) : inner ℝ v (mirX w) = inner ℝ (mirX v) w := by
  simp only [inner_eq, mirX_zero_coord, mirX_one_coord]; ring
theorem norm_mirX (v : R2d) : ‖mirX v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq, mirX_zero_coord, mirX_one_coord, neg_sq]
theorem dist_mirX (v w : R2d) : dist (mirX v) (mirX w) = dist v w := by
  rw [dist_eq_norm, dist_eq_norm, ← mirX_sub, norm_mirX]
theorem J_mirX (v : R2d) : J (mirX v) = -mirX (J v) := by
  apply ext2 <;> simp
theorem cross_mirX (v w : R2d) : cross (mirX v) (mirX w) = -cross v w := by
  simp only [cross, mirX_zero_coord, mirX_one_coord]; ring
theorem stepL_mirX (v : R2d) : stepL (mirX v) = mirX (stepR v) := by
  rw [stepL, stepR, norm_mirX, J_mirX, mirX_sub, mirX_smul, mirX_smul]
  module
theorem stepR_mirX (v : R2d) : stepR (mirX v) = mirX (stepL v) := by
  rw [stepL, stepR, norm_mirX, J_mirX, mirX_add, mirX_smul, mirX_smul]
  module
theorem rowTerm_flip (n h c s : ℝ) : rowTerm n (-h) c (-s) = -rowTerm n h c s := by
  simp only [rowTerm, mul_neg, neg_mul, neg_neg]
  ring
theorem rowTerm_neg_wave (n h c s : ℝ) : rowTerm (-n) (-h) c s = -rowTerm n h c s := by
  simp only [rowTerm, mul_neg, neg_mul, Real.cos_neg, sinc_neg]
  ring
theorem polK_neg_wave (k u : R2d) : polK (-k) u = -polK k u := by
  simp only [polK, inner_neg_left, rowTerm_neg_wave]
  ring
theorem polK_mirX (k u : R2d) : polK k (mirX u) = -polK (mirX k) u := by
  have key : ∀ a b : ℝ, mirX (e a) = -e b → ∀ k u : R2d,
      rowTerm (inner ℝ k (e a)) (inner ℝ k (J (e a))) (inner ℝ (mirX u) (e a)) (inner ℝ (mirX u) (J (e a))) =
        -rowTerm (inner ℝ (mirX k) (e b)) (inner ℝ (mirX k) (J (e b))) (inner ℝ u (e b)) (inner ℝ u (J (e b))) := by
    intro a b hab k u
    have h1 : e a = -mirX (e b) := by
      apply ext2
      · have := congrFun (congrArg WithLp.ofLp hab) 0
        simpa using this
      · have := congrFun (congrArg WithLp.ofLp hab) 1
        simp at this ⊢
        exact this
    have h2 : J (e a) = mirX (J (e b)) := by rw [h1, J_neg, J_mirX, neg_neg]
    rw [h2, h1, inner_neg_right, inner_neg_right]
    have h3 : ∀ v w : R2d, inner ℝ (mirX (mirX v)) w = inner ℝ v w := by
      intro v w
      simp only [inner_eq, mirX_zero_coord, mirX_one_coord, neg_neg]
    simp only [inner_mirX, h3]
    simp only [rowTerm, mul_neg, neg_mul, Real.cos_neg, sinc_neg, neg_neg, ← sub_eq_add_neg, sub_neg_eq_add]
    ring
  have h0 : rowTerm (inner ℝ k (e 0)) (inner ℝ k (J (e 0))) (inner ℝ (mirX u) (e 0)) (inner ℝ (mirX u) (J (e 0))) =
      -rowTerm (inner ℝ (mirX k) (e 0)) (inner ℝ (mirX k) (J (e 0))) (inner ℝ u (e 0)) (inner ℝ u (J (e 0))) := by
    rw [← rowTerm_flip]
    congr 1 <;> simp [inner_eq]
  have e120 : mirX (e (π / 3)) = -e (π / 3 + π / 3) := by
    have := e_add_two_pi_div_three 0
    rw [zero_add] at this
    rw [this]
    apply ext2
    · simp only [mirX_zero_coord, PiLp.neg_apply, PiLp.sub_apply, e_zero_coord, Real.cos_zero, Real.cos_pi_div_three]; norm_num
    · simp only [mirX_one_coord, PiLp.neg_apply, PiLp.sub_apply, e_one_coord, Real.sin_zero, sub_zero]
  have e60 : mirX (e (π / 3 + π / 3)) = -e (π / 3) := by
    have := e_add_two_pi_div_three 0
    rw [zero_add] at this
    rw [this]
    apply ext2
    · simp only [mirX_zero_coord, PiLp.neg_apply, PiLp.sub_apply, e_zero_coord, Real.cos_zero, Real.cos_pi_div_three]; norm_num
    · simp only [mirX_one_coord, PiLp.neg_apply, PiLp.sub_apply, e_one_coord, Real.sin_zero, sub_zero]
  rw [polK, polK, h0, key _ _ e120, key _ _ e60]
  ring
namespace WaveCoef
def mir (w : WaveCoef) : WaveCoef where
  p := w.p
  q := w.p - w.q
  c := w.c
  deg := w.deg
  α j := -w.α j
  β := w.β
def conjNeg (w : WaveCoef) : WaveCoef where
  p := -w.p
  q := -w.q
  c := -(starRingEnd ℂ) w.c
  deg := w.deg
  α j := -(starRingEnd ℂ) (w.α j)
  β j := -(starRingEnd ℂ) (w.β j)
def negNeg (w : WaveCoef) : WaveCoef where
  p := -w.p
  q := -w.q
  c := -w.c
  deg := w.deg
  α j := -w.α j
  β j := -w.β j
def negC (w : WaveCoef) : WaveCoef where
  p := w.p
  q := w.q
  c := -w.c
  deg := w.deg
  α j := -w.α j
  β j := -w.β j
variable (w : WaveCoef)
theorem phi_negC (p q : R2d) : w.negC.phi p q = -w.phi p q := by
  have hk : w.negC.k = w.k := rfl
  have h1 : ∀ u, w.negC.W u = -w.W u := by
    intro u
    have h2 : w.negC.trigU u = -w.trigU u := by
      rw [trigU, trigU, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [negC]
      ring
    rw [W, W, h2, hk]
    simp only [negC]
    ring
  have h3 : w.negC.shape (q - p) = -w.shape (q - p) := by
    rw [shape, shape, h1, h1, hk]
    ring
  have h4 : ∀ z, w.negC.E z = w.E z := fun z => by rw [E, E, hk]
  rw [phi, phi, h3, h4, neg_mul, Complex.neg_re]
theorem k_mir : w.mir.k = mirX w.k := by
  apply ext2
  · simp [k, mir]
  · simp [k, mir]; ring
theorem k_conjNeg : w.conjNeg.k = -w.k := by
  apply ext2
  · simp [k, conjNeg]
  · simp [k, conjNeg]; ring
theorem k_negNeg : w.negNeg.k = -w.k := by
  apply ext2
  · simp [k, negNeg]
  · simp [k, negNeg]; ring
theorem trigU_mir (u : R2d) : w.trigU (mirX u) = -w.mir.trigU u := by
  have h : ∀ n : ℕ, (⟨(mirX u) 0, (mirX u) 1⟩ : ℂ) ^ n = (starRingEnd ℂ) ((⟨u 0, u 1⟩ : ℂ) ^ n) := by
    intro n
    rw [map_pow]
    rfl
  rw [trigU, trigU, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h, Complex.conj_re, Complex.conj_im]
  simp only [mir]
  push_cast
  ring
theorem trigU_conjNeg (u : R2d) : w.conjNeg.trigU u = -(starRingEnd ℂ) (w.trigU u) := by
  rw [trigU, trigU, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [conjNeg, map_add, map_mul, Complex.conj_ofReal]
  ring
theorem trigU_negNeg (u : R2d) : w.negNeg.trigU u = -w.trigU u := by
  rw [trigU, trigU, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [negNeg]
  ring
theorem W_mir (u : R2d) : w.W (mirX u) = -w.mir.W u := by
  rw [W, W, polK_mirX, trigU_mir, k_mir, inner_mirX]
  simp only [mir]
  push_cast
  ring
theorem W_conjNeg (u : R2d) : w.conjNeg.W u = (starRingEnd ℂ) (w.W u) := by
  rw [W, W, k_conjNeg, polK_neg_wave, trigU_conjNeg, inner_neg_left, mul_neg, Real.sin_neg, map_add, map_mul, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal]
  simp only [conjNeg]
  push_cast
  ring
theorem W_negNeg (u : R2d) : w.negNeg.W u = w.W u := by
  rw [W, W, k_negNeg, polK_neg_wave, trigU_negNeg, inner_neg_left, mul_neg, Real.sin_neg]
  simp only [negNeg]
  push_cast
  ring
theorem E_mir (z : R2d) : w.E (mirX z) = w.mir.E z := by rw [E, E, k_mir, inner_mirX]
theorem E_conjNeg (z : R2d) : w.conjNeg.E z = (starRingEnd ℂ) (w.E z) := by
  rw [E, E, k_conjNeg, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, inner_neg_left]
  congr 1
  push_cast
  ring
theorem phi_mirX (p q : R2d) : w.phi (mirX p) (mirX q) = -w.mir.phi p q := by
  have h : w.shape (mirX q - mirX p) = -w.mir.shape (q - p) := by
    rw [← mirX_sub, shape, shape, stepL_mirX, stepR_mirX, W_mir, W_mir, inner_mirX, inner_mirX, k_mir]
    ring
  rw [phi, phi, h, ← mirX_add, ← mirX_smul, E_mir, neg_mul, Complex.neg_re]
theorem phi_conjNeg (p q : R2d) : w.conjNeg.phi p q = w.phi p q := by
  have h : w.conjNeg.shape (q - p) = (starRingEnd ℂ) (w.shape (q - p)) := by
    rw [shape, shape, W_conjNeg, W_conjNeg, k_conjNeg, inner_neg_left, inner_neg_left, mul_neg, mul_neg, Real.cos_neg, Real.cos_neg,
      map_add, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  rw [phi, phi, h, E_conjNeg, ← map_mul, Complex.conj_re]
theorem phi_neg_neg (p q : R2d) : w.phi (-p) (-q) = -w.negNeg.phi p q := by
  have h : w.shape (-q - -p) = -w.negNeg.shape (q - p) := by
    rw [show -q - -p = -(q - p) by abel, shape_neg, shape, shape, W_negNeg, W_negNeg, k_negNeg, inner_neg_left, inner_neg_left, mul_neg,
      mul_neg, Real.cos_neg, Real.cos_neg]
  have h2 : w.E ((1 / 2 : ℝ) • (-p + -q)) = w.negNeg.E ((1 / 2 : ℝ) • (p + q)) := by
    rw [E, E, k_negNeg, show (1 / 2 : ℝ) • (-p + -q) = -((1 / 2 : ℝ) • (p + q)) by module, inner_neg_right, inner_neg_left]
  rw [phi, phi, h, h2, neg_mul, Complex.neg_re]
end WaveCoef
deriving instance DecidableEq for IntWave
namespace IntWave
def mirA (r : IntWave) : IntWave := ⟨r.p, r.p - r.q, r.c, r.α.map fun x => (-x.1, -x.2), r.β⟩
def mirR (r : IntWave) : IntWave := ⟨-r.p, r.q - r.p, r.c, r.α.map fun x => (-x.1, -x.2), r.β⟩
def cn (r : IntWave) : IntWave := ⟨-r.p, -r.q, (-r.c.1, r.c.2), r.α.map fun x => (-x.1, x.2), r.β.map fun x => (-x.1, x.2)⟩
theorem coef20_neg (x : ℤ × ℤ) : coef20 (-x.1, -x.2) = -coef20 x := by
  apply Complex.ext <;> simp [coef20] <;> ring
theorem coef20_cn (x : ℤ × ℤ) : coef20 (-x.1, x.2) = -(starRingEnd ℂ) (coef20 x) := by
  apply Complex.ext <;> simp [coef20] <;> ring
theorem getD_map (l : List (ℤ × ℤ)) (f : ℤ × ℤ → ℤ × ℤ) (hf : f (0, 0) = (0, 0)) (j : ℕ) :
    (l.map f).getD j (0, 0) = f (l.getD j (0, 0)) := by
  have h := List.getD_map l (0, 0) f (n := j)
  rwa [hf] at h
theorem waveCoef_ext {v w : WaveCoef} (h1 : v.p = w.p) (h2 : v.q = w.q) (h3 : v.c = w.c) (h4 : v.deg = w.deg) (h5 : ∀ j, v.α j = w.α j)
    (h6 : ∀ j, v.β j = w.β j) : v = w := by
  cases v
  cases w
  simp only [WaveCoef.mk.injEq]
  exact ⟨h1, h2, h3, h4, funext h5, funext h6⟩
theorem toCoef_mirA (r : IntWave) : r.mirA.toCoef = r.toCoef.mir := by
  refine waveCoef_ext rfl rfl rfl (by simp [toCoef, mirA, WaveCoef.mir]) (fun j => ?_) fun j => rfl
  simp only [toCoef, mirA, WaveCoef.mir]
  rw [getD_map _ _ (by simp), coef20_neg]
theorem toCoef_cn (r : IntWave) : r.cn.toCoef = r.toCoef.conjNeg := by
  refine waveCoef_ext rfl rfl ?_ (by simp [toCoef, cn, WaveCoef.conjNeg]) (fun j => ?_) fun j => ?_
  · simp only [toCoef, cn, WaveCoef.conjNeg]
    rw [coef20_cn]
  · simp only [toCoef, cn, WaveCoef.conjNeg]
    rw [getD_map _ _ (by simp), coef20_cn]
  · simp only [toCoef, cn, WaveCoef.conjNeg]
    rw [getD_map _ _ (by simp), coef20_cn]
theorem phi_mirA (r : IntWave) (p q : R2d) : r.toCoef.phi (mirX p) (mirX q) = -r.mirA.toCoef.phi p q := by
  rw [WaveCoef.phi_mirX, toCoef_mirA]
theorem phi_cn (r : IntWave) (p q : R2d) : r.cn.toCoef.phi p q = r.toCoef.phi p q := by
  rw [toCoef_cn, WaveCoef.phi_conjNeg]
theorem phi_mirR (r : IntWave) (p q : R2d) : r.toCoef.phi (-mirX p) (-mirX q) = -r.mirR.toCoef.phi p q := by
  have h : r.toCoef.negNeg.mir = r.mirR.toCoef.negC := by
    refine waveCoef_ext rfl ?_ rfl (by simp [toCoef, mirR, WaveCoef.mir, WaveCoef.negNeg, WaveCoef.negC]) (fun j => ?_) fun j => rfl
    · simp only [toCoef, mirR, WaveCoef.mir, WaveCoef.negNeg, WaveCoef.negC]
      ring
    · simp only [toCoef, mirR, WaveCoef.mir, WaveCoef.negNeg, WaveCoef.negC]
      rw [getD_map _ _ (by simp), coef20_neg]
  rw [WaveCoef.phi_neg_neg, WaveCoef.phi_mirX, h, WaveCoef.phi_negC, neg_neg]
end IntWave
theorem table_mirror (T : List IntWave) (M : IntWave → IntWave) (σ : R2d → R2d)
    (hM : ∀ r p q, (IntWave.toCoef r).phi (σ p) (σ q) = -(M r).toCoef.phi p q)
    (hT : T.Perm (T.map fun r => if M r ∈ T then M r else (M r).cn)) (p q : R2d) :
    tablePhi (T.map IntWave.toCoef) (σ p) (σ q) = -tablePhi (T.map IntWave.toCoef) p q := by
  have h1 : ∀ x y, tablePhi (T.map IntWave.toCoef) x y = (T.map fun r => r.toCoef.phi x y).sum := by
    intro x y
    rw [tablePhi, List.map_map]
    rfl
  have h2 : (T.map fun r => r.toCoef.phi p q).sum = (T.map fun r => (M r).toCoef.phi p q).sum := by
    rw [(hT.map fun r => r.toCoef.phi p q).sum_eq, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    simp only [Function.comp_apply]
    split_ifs
    · rfl
    · exact IntWave.phi_cn _ p q
  have h3 : ∀ l : List IntWave, (l.map fun r => -(M r).toCoef.phi p q).sum = -(l.map fun r => (M r).toCoef.phi p q).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  rw [h1, h1, h2, ← h3]
  simp only [hM]
theorem phiA_mirror (p q : R2d) : phiA (mirX p) (mirX q) = -phiA p q :=
  table_mirror tableA IntWave.mirA mirX IntWave.phi_mirA (by decide) p q
theorem phiR_mirror (p q : R2d) : phiR (-mirX p) (-mirX q) = -phiR p q :=
  table_mirror tableR IntWave.mirR (fun v => -mirX v) IntWave.phi_mirR (by decide) p q
theorem sin_lt_sin_of_add_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) (h : a + b < π) : Real.sin a < Real.sin b := by
  have h1 : Real.sin b - Real.sin a = 2 * Real.sin ((b - a) / 2) * Real.cos ((b + a) / 2) := Real.sin_sub_sin b a
  have h2 : 0 < Real.sin ((b - a) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h3 : 0 < Real.cos ((b + a) / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have : 0 < 2 * Real.sin ((b - a) / 2) * Real.cos ((b + a) / 2) := by positivity
  linarith
theorem condC_of_sorted_sides {Φ : R2d → R2d → ℝ} (hodd : ∀ p q, Φ q p = -Φ p q) (σ : R2d → R2d) (hd : ∀ p q, dist (σ p) (σ q) = dist p q)
    (hc : ∀ p q r, cross (σ q - σ p) (σ r - σ p) = -cross (q - p) (r - p)) (hσ : ∀ p q, Φ (σ p) (σ q) = -Φ p q)
    (h : ∀ p q r, Admissible p q r → Ccw p q r → dist q r ≤ dist r p → dist r p ≤ dist p q → Φ p q + Φ q r + Φ r p ≤ ex p q r) :
    CondC Φ := by
  have h1 : ∀ p q r, Admissible p q r → Ccw p q r → dist q r ≤ dist p q → dist r p ≤ dist p q → Φ p q + Φ q r + Φ r p ≤ ex p q r := by
    intro p q r ha hw l1 l2
    rcases le_total (dist q r) (dist r p) with l | l
    · exact h p q r ha hw l l2
    · have hw' : Ccw (σ q) (σ p) (σ r) := by
        rw [Ccw, hc, cross_rotate q p r |>.symm, cross_swap, neg_neg]
        rw [Ccw] at hw
        rw [cross_swap, ← cross_rotate] at hw
        simp only [cross, PiLp.sub_apply] at hw ⊢
        linarith
      have h2 := h (σ q) (σ p) (σ r) (ha.flip.rotate.rotate.map σ hd) hw' (by rw [hd, hd, dist_comm p r, dist_comm r q]; exact l)
        (by rw [hd, hd, dist_comm r q, dist_comm q p]; exact l1)
      rw [hσ, hσ, hσ, ex_isometry σ hd] at h2
      have e1 : ex q p r = ex p q r := by rw [← ex_rotate, ex_flip]
      rw [e1, hodd p q, hodd r p, hodd q r] at h2
      linarith
  intro p q r ha hw
  rcases le_total (dist q r) (dist p q) with l1 | l1
  · rcases le_total (dist r p) (dist p q) with l2 | l2
    · exact h1 p q r ha hw l1 l2
    · have h2 := h1 r p q ha.rotate.rotate hw.rotate.rotate l2 (l1.trans l2)
      rw [ex_rotate, ex_rotate] at h2
      linarith
  · rcases le_total (dist r p) (dist q r) with l2 | l2
    · have h2 := h1 q r p ha.rotate hw.rotate l2 l1
      rw [ex_rotate] at h2
      linarith
    · have h2 := h1 r p q ha.rotate.rotate hw.rotate.rotate (l1.trans l2) l2
      rw [ex_rotate, ex_rotate] at h2
      linarith
theorem condC_of_sorted {Φ : R2d → R2d → ℝ} (hodd : ∀ p q, Φ q p = -Φ p q) (hper : ∀ v ∈ latVec 0, ∀ p q, Φ (v + p) (v + q) = Φ p q)
    (σ : R2d → R2d) (hd : ∀ p q, dist (σ p) (σ q) = dist p q)
    (hc : ∀ p q r, cross (σ q - σ p) (σ r - σ p) = -cross (q - p) (r - p)) (hσ : ∀ p q, Φ (σ p) (σ q) = -Φ p q)
    (h : ∀ x y ω α A₁ A₂ A₃ : ℝ, 0 ≤ x → x < 1 → 0 ≤ y → y < 1 → 0 < ω → ω ≤ 2 * π → AngleShape α A₁ A₂ A₃ → A₁ ≤ A₂ → A₂ ≤ A₃ →
      circSum Φ (x • e 0 + y • e (π / 3)) ω α A₁ A₃ ≤ 2 * circR α ^ 2 * (Real.sin A₁ * Real.sin A₂ * Real.sin A₃) - √3 / 4) : CondC Φ := by
  refine condC_of_sorted_sides hodd σ hd hc hσ fun p q r ha hw l1 l2 => ?_
  obtain ⟨O, ω, α, A₁, A₂, A₃, w1, w2, hs, rfl, rfl, rfl⟩ := exists_angleShape ha hw 0
  rw [zero_add] at w2
  obtain ⟨-, k0, hR, -, -, s1, s2, s3⟩ := hs.basic
  have hpos : 0 < α := lt_of_lt_of_le (by positivity) hs.1
  have hs' := hs
  obtain ⟨-, a1, a2, a3, hsum⟩ := hs'
  have d1 := dist_circle O hR.le ω (a := A₃) (by linarith)
  have d2 := dist_circle O hR.le (ω + 2 * A₃) (a := A₁) (by linarith)
  have d3 := dist_circle O hR.le (ω + 2 * A₃ + 2 * A₁) (a := A₂) (by linarith)
  rw [show ω + 2 * A₃ + 2 * A₁ + 2 * A₂ = ω + 2 * π by linarith, e_add_two_pi] at d3
  rw [d2, d3] at l1
  rw [d1, d3] at l2
  have h2R : 0 < 2 * circR α := by linarith
  have s12 : A₁ ≤ A₂ := by
    by_contra hlt
    exact absurd (le_of_mul_le_mul_left l1 h2R) (not_le.2 (sin_lt_sin_of_add_lt (by linarith) (not_le.1 hlt) (by linarith)))
  have s23 : A₂ ≤ A₃ := by
    by_contra hlt
    exact absurd (le_of_mul_le_mul_left l2 h2R) (not_le.2 (sin_lt_sin_of_add_lt (by linarith) (not_le.1 hlt) (by linarith)))
  rw [(hs.triangle O ω).2.2]
  obtain ⟨v, hv, x, y, x0, x1, y0, y1, rfl⟩ := exists_latVec_cell O
  simp only [add_assoc v, hper v hv]
  exact h x y ω α A₁ A₂ A₃ x0 x1 y0 y1 w1 w2 hs s12 s23
theorem tablePhi_odd (ws : List WaveCoef) (p q : R2d) : tablePhi ws q p = -tablePhi ws p q := by
  obtain ⟨C, hC⟩ := exists_preWave_table ws
  exact hC.odd p q
def SortedCert (Φ : R2d → R2d → ℝ) : Prop :=
  ∀ x y ω α A₁ A₂ A₃ : ℝ, 0 ≤ x → x < 1 → 0 ≤ y → y < 1 → 0 < ω → ω ≤ 2 * π → AngleShape α A₁ A₂ A₃ → A₁ ≤ A₂ → A₂ ≤ A₃ →
    circSum Φ (x • e 0 + y • e (π / 3)) ω α A₁ A₃ ≤ 2 * circR α ^ 2 * (Real.sin A₁ * Real.sin A₂ * Real.sin A₃) - √3 / 4
theorem condC_A_of_sorted (h : SortedCert phiA) : CondC phiA :=
  condC_of_sorted (tablePhi_odd _) (fun _ hv => tablePhi_add_lat _ hv) mirX dist_mirX
    (fun p q r => by rw [← mirX_sub, ← mirX_sub, cross_mirX]) phiA_mirror h
theorem condC_R_of_sorted (h : SortedCert phiR) : CondC phiR :=
  condC_of_sorted (tablePhi_odd _) (fun _ hv => tablePhi_add_lat _ hv) (fun v => -mirX v)
    (fun p q => by rw [dist_neg_neg, dist_mirX])
    (fun p q r => by
      rw [← cross_mirX, mirX_sub, mirX_sub]
      simp only [cross, PiLp.sub_apply, PiLp.neg_apply]
      ring) phiR_mirror h
end
end E99Hoop
end

section -- E99Hoop.Slim.S05.Pair
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S05
noncomputable section
theorem wavesR_of (T : List WaveCoef) (pR : ℝ) (hP : tableP T = pR • e (π / 2)) (hC : CondC (tablePhi T)) :
    ∃ C : ℝ, ∀ (θ : ℝ) (o : R2d) (j : ℤ),
      Wave θ o (turnPhi (θ + j * (π / 3)) o (tablePhi T)) (pR • e (θ + j * (π / 3) + π / 2)) C := by
  obtain ⟨C, hT⟩ := exists_preWave_table T
  refine ⟨C, fun θ o j => Wave.turn_sixty j ?_⟩
  have h := hT.toWave hC (θ + j * (π / 3)) o
  rwa [hP, rot_smul, rot_e, add_comm (π / 2)] at h
theorem wavesA_of (T : List WaveCoef) (pA : ℝ) (hP : tableP T = pA • e 0) (hC : CondC (tablePhi T)) :
    ∃ C : ℝ, ∀ (θ : ℝ) (o : R2d) (j : ℤ),
      Wave θ o (turnPhi (θ + j * (π / 3)) o (tablePhi T)) (pA • e (θ + j * (π / 3))) C := by
  obtain ⟨C, hT⟩ := exists_preWave_table T
  refine ⟨C, fun θ o j => Wave.turn_sixty j ?_⟩
  have h := hT.toWave hC (θ + j * (π / 3)) o
  rwa [hP, rot_smul, rot_e, zero_add] at h
theorem twelve_of {pA pR b d₀ : ℝ} (hA : 0 ≤ pA) (hR : 0 ≤ pR) (h0 : 0 ≤ d₀) (h6 : d₀ ≤ π / 6)
    (hbA : b ≤ pA * (1 - d₀ ^ 2 / 2)) (hbR : b ≤ pR * (1 - (π / 6 - d₀) ^ 2 / 2)) (x : ℝ) :
    (∃ j : ℤ, b ≤ pA * Real.cos (j * (π / 3) - x)) ∨ ∃ j : ℤ, b ≤ pR * Real.cos (j * (π / 3) + π / 2 - x) := by
  obtain ⟨n, hn⟩ := E99Hoop.exists_near x
  have hd6 := tiltDist_le_pi_div_six x 0
  have hd0 := tiltDist_nonneg x 0
  generalize tiltDist x 0 = d at *
  rcases le_total d d₀ with hd | hd
  · left
    refine ⟨n, ?_⟩
    rw [show (n : ℝ) * (π / 3) - x = -(x - n * (π / 3)) by ring, Real.cos_neg, ← Real.cos_abs, hn]
    have h1 := Real.one_sub_sq_div_two_le_cos (x := d)
    have h2 : 1 - d₀ ^ 2 / 2 ≤ Real.cos d := by nlinarith [mul_nonneg (sub_nonneg.2 hd) (add_nonneg h0 hd0)]
    exact hbA.trans (mul_le_mul_of_nonneg_left h2 hA)
  · right
    have h1 := Real.one_sub_sq_div_two_le_cos (x := π / 6 - d)
    have h2 : 1 - (π / 6 - d₀) ^ 2 / 2 ≤ Real.cos (π / 6 - d) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hd) (add_nonneg (sub_nonneg.2 hd6) (sub_nonneg.2 h6))]
    have h3 : b ≤ pR * Real.cos (π / 6 - d) := hbR.trans (mul_le_mul_of_nonneg_left h2 hR)
    rcases abs_cases (x - n * (π / 3)) with ⟨h, -⟩ | ⟨h, -⟩
    · refine ⟨n - 1, ?_⟩
      rw [show ((n - 1 : ℤ) : ℝ) * (π / 3) + π / 2 - x = π / 6 - d by push_cast; linarith]
      exact h3
    · refine ⟨n - 2, ?_⟩
      rw [show ((n - 2 : ℤ) : ℝ) * (π / 3) + π / 2 - x = -(π / 6 - d) by push_cast; linarith, Real.cos_neg]
      exact h3
theorem existsWave_of_pair (TR TA : List WaveCoef) (pR pA b : ℝ) (hPR : tableP TR = pR • e (π / 2)) (hPA : tableP TA = pA • e 0)
    (h12 : ∀ x : ℝ, (∃ j : ℤ, b ≤ pA * Real.cos (j * (π / 3) - x)) ∨ ∃ j : ℤ, b ≤ pR * Real.cos (j * (π / 3) + π / 2 - x))
    (hR : CondC (tablePhi TR)) (hA : CondC (tablePhi TA)) : ExistsWave b := by
  obtain ⟨C, hC⟩ := wavesR_of TR pR hPR hR
  obtain ⟨D, hD⟩ := wavesA_of TA pA hPA hA
  refine ⟨max C D, fun θ o ν hν => ?_⟩
  obtain ⟨φ, -, rfl⟩ := exists_e_eq hν
  rcases h12 (φ - θ) with ⟨j, hj⟩ | ⟨j, hj⟩
  · refine ⟨_, _, (hD θ o j).mono (le_max_right _ _), ?_⟩
    rw [real_inner_smul_left, inner_e_e, show θ + j * (π / 3) - φ = j * (π / 3) - (φ - θ) by ring]
    exact hj
  · refine ⟨_, _, (hC θ o j).mono (le_max_left _ _), ?_⟩
    rw [real_inner_smul_left, inner_e_e, show θ + j * (π / 3) + π / 2 - φ = j * (π / 3) + π / 2 - (φ - θ) by ring]
    exact hj
theorem existsWave_of_pair_split (TR TA : List WaveCoef) {pR pA b d₀ : ℝ} (hPR : tableP TR = pR • e (π / 2))
    (hPA : tableP TA = pA • e 0) (hA0 : 0 ≤ pA) (hR0 : 0 ≤ pR) (h0 : 0 ≤ d₀) (h6 : d₀ ≤ π / 6)
    (hbA : b ≤ pA * (1 - d₀ ^ 2 / 2)) (hbR : b ≤ pR * (1 - (π / 6 - d₀) ^ 2 / 2))
    (hR : CondC (tablePhi TR)) (hA : CondC (tablePhi TA)) : ExistsWave b :=
  existsWave_of_pair TR TA pR pA b hPR hPA (twelve_of hA0 hR0 h0 h6 hbA hbR) hR hA
theorem existsWave_old (hR : CondC phiR) (hA : CondC phiA) : ExistsWave 0.2044 :=
  existsWave_of_pair _ _ pR pA 0.2044 tableP_R tableP_A twelve_directions hR hA
end
end E99Hoop.Slim.S05
end

section -- Erdos99Lean.Coarea
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem sym2_exists_iff (P : R2d → Prop) (p q : R2d) :
    (∃ x ∈ s(p, q), P x) ↔ P p ∨ P q := by
  constructor
  · rintro ⟨x, hx, hPx⟩
    rcases Sym2.mem_iff.1 hx with h | h
    · rw [h] at hPx
      exact Or.inl hPx
    · rw [h] at hPx
      exact Or.inr hPx
  · rintro (h | h)
    · exact ⟨p, Sym2.mem_mk_left p q, h⟩
    · exact ⟨q, Sym2.mem_mk_right p q, h⟩
noncomputable def sublevelCore (A : Finset R2d) (φ : R2d → ℝ) (r : ℝ) : Finset R2d :=
  (core A).filter (fun v => φ v < r)
noncomputable def superlevelCore (A : Finset R2d) (φ : R2d → ℝ) (r : ℝ) : Finset R2d :=
  (core A).filter (fun v => r < φ v)
noncomputable def touchedEdges (A : Finset R2d) (φ : R2d → ℝ) (a b : ℝ) : Finset (Sym2 R2d) :=
  (unitEdges A).filter (fun e => (∃ x ∈ e, φ x < b) ∧ ∃ x ∈ e, a < φ x)
def leaveSet (φ : R2d → ℝ) (e : Sym2 R2d) : Set ℝ :=
  {r | (∃ x ∈ e, φ x < r) ∧ ∃ x ∈ e, r ≤ φ x}
theorem mem_sublevelCore (A : Finset R2d) (φ : R2d → ℝ) (r : ℝ) (v : R2d) :
    v ∈ sublevelCore A φ r ↔ v ∈ core A ∧ φ v < r := by
  unfold sublevelCore
  rw [Finset.mem_filter]
theorem mem_superlevelCore (A : Finset R2d) (φ : R2d → ℝ) (r : ℝ) (v : R2d) :
    v ∈ superlevelCore A φ r ↔ v ∈ core A ∧ r < φ v := by
  unfold superlevelCore
  rw [Finset.mem_filter]
theorem mk_mem_touchedEdges (A : Finset R2d) (φ : R2d → ℝ) (a b : ℝ) (p q : R2d) :
    s(p, q) ∈ touchedEdges A φ a b ↔
      (p ∈ A ∧ q ∈ A ∧ dist p q = 1) ∧ (φ p < b ∨ φ q < b) ∧ (a < φ p ∨ a < φ q) := by
  unfold touchedEdges
  simp only [Finset.mem_filter, mk_mem_unitEdges, sym2_exists_iff]
theorem leaveSet_mk (φ : R2d → ℝ) (p q : R2d) :
    leaveSet φ s(p, q) = Set.Ioc (min (φ p) (φ q)) (max (φ p) (φ q)) := by
  ext r
  simp only [leaveSet, Set.mem_ofPred_eq, sym2_exists_iff, Set.mem_Ioc, min_lt_iff, le_max_iff]
theorem measurableSet_leaveSet (φ : R2d → ℝ) (e : Sym2 R2d) : MeasurableSet (leaveSet φ e) := by
  induction e using Sym2.ind with
  | _ p q =>
    rw [leaveSet_mk]
    exact measurableSet_Ioc
theorem intervalIntegrable_leaveSet (φ : R2d → ℝ) (e : Sym2 R2d) (a b : ℝ) :
    IntervalIntegrable ((leaveSet φ e).indicator (fun _ => (1 : ℝ))) MeasureTheory.volume a b :=
  ⟨(MeasureTheory.integrable_const (1 : ℝ)).indicator (measurableSet_leaveSet φ e),
    (MeasureTheory.integrable_const (1 : ℝ)).indicator (measurableSet_leaveSet φ e)⟩
theorem mem_edgesLeaving_sublevelCore (A : Finset R2d) (φ : R2d → ℝ) (r : ℝ) (e : Sym2 R2d) :
    e ∈ edgesLeaving A (sublevelCore A φ r) ↔ e ∈ unitEdges A ∧ r ∈ leaveSet φ e := by
  constructor
  · intro he
    have heU := edgesLeaving_subset A _ he
    obtain ⟨p, q, rfl, hp, hq, hpq⟩ := exists_rep_of_mem_unitEdges A e heU
    refine ⟨heU, ?_⟩
    rw [leaveSet_mk, Set.mem_Ioc, min_lt_iff, le_max_iff]
    rcases ((mk_mem_edgesLeaving A _ p q).1 he).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [mem_sublevelCore] at h1 h2
      have hqC : q ∈ core A := (mem_core A q).2 ⟨hq, p, hp, by rw [dist_comm]; exact hpq⟩
      exact ⟨Or.inl h1.2, Or.inr (not_lt.1 fun h => h2 ⟨hqC, h⟩)⟩
    · rw [mem_sublevelCore] at h1 h2
      have hpC : p ∈ core A := (mem_core A p).2 ⟨hp, q, hq, hpq⟩
      exact ⟨Or.inr h2.2, Or.inl (not_lt.1 fun h => h1 ⟨hpC, h⟩)⟩
  · rintro ⟨heU, hr⟩
    obtain ⟨p, q, rfl, hp, hq, hpq⟩ := exists_rep_of_mem_unitEdges A e heU
    have hpC : p ∈ core A := (mem_core A p).2 ⟨hp, q, hq, hpq⟩
    have hqC : q ∈ core A := (mem_core A q).2 ⟨hq, p, hp, by rw [dist_comm]; exact hpq⟩
    rw [leaveSet_mk, Set.mem_Ioc, min_lt_iff, le_max_iff] at hr
    rw [mk_mem_edgesLeaving, mem_sublevelCore, mem_sublevelCore]
    refine ⟨⟨hp, hq, hpq⟩, ?_⟩
    rcases hr with ⟨h1 | h1, h2 | h2⟩
    · exact absurd h2 (not_le.2 h1)
    · exact Or.inl ⟨⟨hpC, h1⟩, fun h => absurd h.2 (not_lt.2 h2)⟩
    · exact Or.inr ⟨fun h => absurd h.2 (not_lt.2 h2), ⟨hqC, h1⟩⟩
    · exact absurd h2 (not_le.2 h1)
theorem card_edgesLeaving_sublevelCore (A : Finset R2d) (φ : R2d → ℝ) (r : ℝ) :
    ((edgesLeaving A (sublevelCore A φ r)).card : ℝ) =
      ∑ e ∈ unitEdges A, (leaveSet φ e).indicator (fun _ => (1 : ℝ)) r := by
  have hset : edgesLeaving A (sublevelCore A φ r) = (unitEdges A).filter (fun e => r ∈ leaveSet φ e) := by
    ext e
    rw [mem_edgesLeaving_sublevelCore, Finset.mem_filter]
  rw [hset, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Set.indicator_apply]
theorem integral_indicator_Ioc_le (x y a b : ℝ) (hab : a ≤ b) (hxy : |x - y| ≤ 1) :
    ∫ r in a..b, (Set.Ioc (min x y) (max x y)).indicator (fun _ => (1 : ℝ)) r ≤
      if (x < b ∨ y < b) ∧ (a < x ∨ a < y) then 1 else 0 := by
  rw [intervalIntegral.integral_of_le hab,
    MeasureTheory.integral_indicator_const (1 : ℝ) measurableSet_Ioc, smul_eq_mul, mul_one,
    MeasureTheory.measureReal_restrict_apply measurableSet_Ioc]
  split_ifs with h
  · have hlen : max x y - min x y ≤ 1 := by
      rcases le_total x y with hle | hle
      · rw [max_eq_right hle, min_eq_left hle]
        rw [abs_sub_comm] at hxy
        linarith [le_abs_self (y - x)]
      · rw [max_eq_left hle, min_eq_right hle]
        linarith [le_abs_self (x - y)]
    calc MeasureTheory.volume.real (Set.Ioc (min x y) (max x y) ∩ Set.Ioc a b)
        ≤ MeasureTheory.volume.real (Set.Ioc (min x y) (max x y)) :=
          MeasureTheory.measureReal_mono Set.inter_subset_left
            (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      _ = max (max x y - min x y) 0 := Real.volume_real_Ioc
      _ ≤ 1 := max_le hlen zero_le_one
  · have he : Set.Ioc (min x y) (max x y) ∩ Set.Ioc a b = ∅ := by
      ext r
      rw [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact absurd ⟨min_lt_iff.1 (lt_of_lt_of_le h1 h4), lt_max_iff.1 (lt_of_lt_of_le h3 h2)⟩ h
      · intro hr
        exact absurd hr (Set.notMem_empty r)
    rw [he, MeasureTheory.measureReal_empty]
theorem coarea_sublevel (A : Finset R2d) (φ : R2d → ℝ) (hφ : LipschitzWith 1 φ) (a b : ℝ) :
    ∫ r in a..b, ((edgesLeaving A (sublevelCore A φ r)).card : ℝ) ≤
      ((touchedEdges A φ a b).card : ℝ) := by
  rcases le_or_gt a b with hab | hab
  · simp only [card_edgesLeaving_sublevelCore]
    rw [intervalIntegral.integral_finsetSum (fun e _ => intervalIntegrable_leaveSet φ e a b)]
    unfold touchedEdges
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum (fun e he => ?_)
    obtain ⟨p, q, rfl, -, -, hpq⟩ := exists_rep_of_mem_unitEdges A e he
    rw [leaveSet_mk]
    simp only [sym2_exists_iff]
    have hlip : |φ p - φ q| ≤ 1 := by
      have h := hφ.dist_le_mul p q
      rw [NNReal.coe_one, one_mul, hpq, Real.dist_eq] at h
      exact h
    exact integral_indicator_Ioc_le (φ p) (φ q) a b hab hlip
  · rw [intervalIntegral.integral_symm b a]
    have h0 : 0 ≤ ∫ r in b..a, ((edgesLeaving A (sublevelCore A φ r)).card : ℝ) :=
      intervalIntegral.integral_nonneg hab.le (fun r _ => Nat.cast_nonneg _)
    have h1 : (0 : ℝ) ≤ ((touchedEdges A φ a b).card : ℝ) := Nat.cast_nonneg _
    linarith
theorem superlevelCore_eq (A : Finset R2d) (φ : R2d → ℝ) (r : ℝ) :
    superlevelCore A φ r = sublevelCore A (fun x => -φ x) (-r) := by
  ext v
  rw [mem_superlevelCore, mem_sublevelCore, neg_lt_neg_iff]
theorem touchedEdges_neg (A : Finset R2d) (φ : R2d → ℝ) (a b : ℝ) :
    touchedEdges A (fun x => -φ x) (-b) (-a) = touchedEdges A φ a b := by
  ext e
  unfold touchedEdges
  rw [Finset.mem_filter, Finset.mem_filter]
  refine and_congr_right (fun _ => ?_)
  constructor
  · rintro ⟨⟨x, hx, h1⟩, ⟨y, hy, h2⟩⟩
    exact ⟨⟨y, hy, neg_lt_neg_iff.1 h2⟩, ⟨x, hx, neg_lt_neg_iff.1 h1⟩⟩
  · rintro ⟨⟨x, hx, h1⟩, ⟨y, hy, h2⟩⟩
    exact ⟨⟨y, hy, neg_lt_neg_iff.2 h2⟩, ⟨x, hx, neg_lt_neg_iff.2 h1⟩⟩
theorem coarea_superlevel (A : Finset R2d) (φ : R2d → ℝ) (hφ : LipschitzWith 1 φ) (a b : ℝ) :
    ∫ r in a..b, ((edgesLeaving A (superlevelCore A φ r)).card : ℝ) ≤
      ((touchedEdges A φ a b).card : ℝ) := by
  have hneg : LipschitzWith 1 (fun x => -φ x) := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [dist_neg_neg]
    exact hφ.dist_le_mul x y
  have key := coarea_sublevel A (fun x => -φ x) hneg (-b) (-a)
  rw [touchedEdges_neg] at key
  have hcomp : (∫ r in a..b, ((edgesLeaving A (sublevelCore A (fun x => -φ x) (-r))).card : ℝ)) =
      ∫ s in -b..-a, ((edgesLeaving A (sublevelCore A (fun x => -φ x) s)).card : ℝ) :=
    intervalIntegral.integral_comp_neg
      (f := fun s => ((edgesLeaving A (sublevelCore A (fun x => -φ x) s)).card : ℝ))
  simp only [superlevelCore_eq]
  rw [hcomp]
  exact key
theorem card_touchedEdges_le (A : Finset R2d) (φ : R2d → ℝ) (a b : ℝ) :
    (touchedEdges A φ a b).card ≤ (unitEdges A).card :=
  Finset.card_le_card (Finset.filter_subset _ _)
theorem coarea_sublevel_le_card (A : Finset R2d) (φ : R2d → ℝ) (hφ : LipschitzWith 1 φ)
    (a b : ℝ) :
    ∫ r in a..b, ((edgesLeaving A (sublevelCore A φ r)).card : ℝ) ≤ ((unitEdges A).card : ℝ) :=
  (coarea_sublevel A φ hφ a b).trans (by exact_mod_cast card_touchedEdges_le A φ a b)
end Erdos99Lean
end

section -- Erdos99Lean.M1
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
def IsPinned (A : Finset R2d) : Prop :=
  ∀ v : R2d → R2d, (∀ p ∈ diamPoints A, v p = 0) →
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ inner ℝ (p - q) (v p - v q)) →
    ∀ x ∈ core A, v x = 0
theorem IsLexMinimalOptimum.isPinned {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A) :
    IsPinned A := by
  have hc : E99.ContactMinimal.IsContactMinimal n A :=
    (isLexMinimalOptimum_iff_isContactMinimal n A).1 hA
  intro v hH hunit x hx
  rw [core_eq_skeleton] at hx
  exact E99.Skeleton.pinned_locking hc v
    (fun p hp q hq hpq => hH p ((mem_diamPoints A p).2 ⟨hp, q, hq, hpq⟩)) hunit x hx
theorem sub_patch_count_of_isPinned {A : Finset R2d} (hA : IsPinned A) (S : Finset R2d)
    (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    2 * S.card + 1 ≤ (edgesWithin A S).card + (edgesLeaving A S).card := by
  rw [← card_edgesMeeting]
  obtain ⟨L, hL1, hL0⟩ := E99.StrictStress.exists_extension (ι := S) (M := R2d) S id
  have hrow : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → (p ∈ S ∨ q ∈ S) →
      s(p, q) ∈ edgesMeeting A S :=
    fun p hp q hq hpq hor => (mk_mem_edgesMeeting A S p q).2 ⟨⟨hp, hq, hpq⟩, hor⟩
  have hlock : ∀ u : S → R2d,
      (∀ e ∈ edgesMeeting A S, 0 ≤ (E99.Skeleton.edgeFunSym e).comp L u) → u = 0 := by
    intro u hu
    have h0 : ∀ x ∈ core A, L u x = 0 := by
      refine hA (L u) (fun p hp => hL0 u p (fun h => hST p h hp)) (fun p hp q hq hpq => ?_)
      by_cases hor : p ∈ S ∨ q ∈ S
      · have h := hu _ (hrow p hp q hq hpq hor)
        rw [LinearMap.comp_apply, E99.Skeleton.edgeFunSym_mk] at h
        exact h
      · have hp' : p ∉ S := fun h => hor (Or.inl h)
        have hq' : q ∉ S := fun h => hor (Or.inr h)
        rw [hL0 u p hp', hL0 u q hq', sub_self, inner_zero_right]
    funext i
    have h := h0 i.1 (hSC i.2)
    rw [hL1 u i.1 i.2] at h
    exact h
  obtain ⟨μ, hμpos, hμsum⟩ := E99.StrictStress.stiemke_pointwise (edgesMeeting A S)
    (fun e => (E99.Skeleton.edgeFunSym e).comp L)
    (fun u hu e _ => by rw [hlock u hu, map_zero])
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨hx₀A, y₀, hy₀, hxy₀⟩ := (mem_core A x₀).1 (hSC hx₀)
  have he₀ : s(x₀, y₀) ∈ edgesMeeting A S := hrow x₀ hx₀A y₀ hy₀ hxy₀ (Or.inl hx₀)
  have hcount := E99.StrictStress.finrank_add_one_le_of_relation (edgesMeeting A S)
    (fun e => (E99.Skeleton.edgeFunSym e).comp L) μ
    (0 : (S → R2d) →ₗ[ℝ] (Fin 0 → ℝ))
    (fun u hu _ => hlock u fun e he => (hu e he).ge) he₀ (hμpos _ he₀).ne' hμsum
  rw [E99.StrictStress.finrank_fun_plane, Module.finrank_fin_fun, Nat.card_eq_fintype_card,
    Fintype.card_coe] at hcount
  omega
theorem degree_of_count (A S : Finset R2d) (hS : S ⊆ A)
    (h : 2 * S.card + 1 ≤ (edgesWithin A S).card + (edgesLeaving A S).card) :
    (edgesWithin A S).card + 2 * S.card + 1 ≤ ∑ p ∈ S, unitDegree A p := by
  rw [sum_unitDegree A S hS]
  omega
theorem cyclomatic_of_count (A S : Finset R2d) (hS : S ⊆ A)
    (h : 2 * S.card + 1 ≤ (edgesWithin A S).card + (edgesLeaving A S).card) :
    ((edgesWithin A S).card : ℤ) - (S.card : ℤ) + 1 ≤ ∑ p ∈ S, ((unitDegree A p : ℤ) - 3) := by
  have h1 := degree_of_count A S hS h
  have h2 : ∑ p ∈ S, ((unitDegree A p : ℤ) - 3) =
      ((∑ p ∈ S, unitDegree A p : ℕ) : ℤ) - 3 * (S.card : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_sum]
    ring
  have h3 : (((edgesWithin A S).card + 2 * S.card + 1 : ℕ) : ℤ) ≤
      ((∑ p ∈ S, unitDegree A p : ℕ) : ℤ) := Int.ofNat_le.2 h1
  rw [h2]
  push_cast at h3 ⊢
  linarith
theorem sub_patch_count {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A) (S : Finset R2d)
    (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    2 * S.card + 1 ≤ (edgesWithin A S).card + (edgesLeaving A S).card :=
  sub_patch_count_of_isPinned hA.isPinned S hne hSC hST
theorem sub_patch_count_ordered {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    4 * S.card + 2 ≤ (pairsWithin A S).card + 2 * (pairsLeaving A S).card := by
  have h := sub_patch_count hA S hne hSC hST
  rw [card_pairsWithin, card_pairsLeaving]
  omega
theorem sub_patch_count_degree {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    (edgesWithin A S).card + 2 * S.card + 1 ≤ ∑ p ∈ S, unitDegree A p :=
  degree_of_count A S (fun _ hp => core_subset A (hSC hp)) (sub_patch_count hA S hne hSC hST)
theorem sub_patch_count_boundary {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    4 * S.card + 2 ≤ ∑ p ∈ S, unitDegree A p + (edgesLeaving A S).card := by
  have h := sub_patch_count hA S hne hSC hST
  rw [sum_unitDegree A S (fun _ hp => core_subset A (hSC hp))]
  omega
theorem sub_patch_count_cyclomatic {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    ((edgesWithin A S).card : ℤ) - (S.card : ℤ) + 1 ≤ ∑ p ∈ S, ((unitDegree A p : ℤ) - 3) :=
  cyclomatic_of_count A S (fun _ hp => core_subset A (hSC hp)) (sub_patch_count hA S hne hSC hST)
end Erdos99Lean
end

section -- Erdos99Lean.HingeCone
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem eq_smul_of_inner_rot90_eq_zero {u z : R2d} (hu : u ≠ 0) (h : inner ℝ z (rot90 u) = 0) :
    z = ((z 0 * u 0 + z 1 * u 1) / (u 0 ^ 2 + u 1 ^ 2)) • u := by
  have hpos : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
    intro h0
    apply hu
    have h0' : u 0 ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (u 1)]) (sq_nonneg _)
    have h1' : u 1 ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (u 0)]) (sq_nonneg _)
    rw [pow_eq_zero_iff two_ne_zero] at h0' h1'
    ext i
    fin_cases i
    · simpa using h0'
    · simpa using h1'
  rw [E99.Skeleton.inner_eq_coord, rot90_apply_zero, rot90_apply_one] at h
  ext i
  fin_cases i
  · show z 0 = ((z 0 * u 0 + z 1 * u 1) / (u 0 ^ 2 + u 1 ^ 2)) * u 0
    rw [div_mul_eq_mul_div, eq_div_iff hpos]
    linear_combination (-(u 1)) * h
  · show z 1 = ((z 0 * u 0 + z 1 * u 1) / (u 0 ^ 2 + u 1 ^ 2)) * u 1
    rw [div_mul_eq_mul_div, eq_div_iff hpos]
    linear_combination (u 0) * h
theorem eq_of_antipodal_diam {A : Finset R2d} {t1 t1' t2 t2' : R2d} (h1 : t1 ∈ A) (h1' : t1' ∈ A)
    (h2 : t2 ∈ A) (h2' : t2' ∈ A) (hd1 : dist t1 t1' = Metric.diam (A : Set R2d))
    (hx : t1 - t1' = -(t2 - t2')) : t1 = t2' := by
  have ht2 : t2 = t2' - (t1 - t1') := by
    rw [hx]
    abel
  have e1 : t1 - t2 = (t1 - t1') + (t1 - t2') := by
    rw [ht2]
    abel
  have e2 : t1' - t2' = (t1 - t2') - (t1 - t1') := by abel
  have s1 : ‖(t1 - t1') + (t1 - t2')‖ ≤ Metric.diam (A : Set R2d) := by
    rw [← e1, ← dist_eq_norm]
    exact dist_le_diam A t1 t2 h1 h2
  have s2 : ‖(t1 - t2') - (t1 - t1')‖ ≤ Metric.diam (A : Set R2d) := by
    rw [← e2, ← dist_eq_norm]
    exact dist_le_diam A t1' t2' h1' h2'
  have hp : ‖t1 - t1'‖ = Metric.diam (A : Set R2d) := by
    rw [← dist_eq_norm]
    exact hd1
  have hpar : ‖(t1 - t1') + (t1 - t2')‖ ^ 2 + ‖(t1 - t2') - (t1 - t1')‖ ^ 2 =
      2 * ‖t1 - t1'‖ ^ 2 + 2 * ‖t1 - t2'‖ ^ 2 := by
    rw [norm_add_sq_real (t1 - t1') (t1 - t2'), norm_sub_sq_real (t1 - t2') (t1 - t1'),
      real_inner_comm (t1 - t1') (t1 - t2')]
    ring
  have q1 : ‖(t1 - t1') + (t1 - t2')‖ ^ 2 ≤ Metric.diam (A : Set R2d) ^ 2 := by
    nlinarith [norm_nonneg ((t1 - t1') + (t1 - t2'))]
  have q2 : ‖(t1 - t2') - (t1 - t1')‖ ^ 2 ≤ Metric.diam (A : Set R2d) ^ 2 := by
    nlinarith [norm_nonneg ((t1 - t2') - (t1 - t1'))]
  rw [hp] at hpar
  have hq : ‖t1 - t2'‖ ^ 2 ≤ 0 := by linarith
  have hq0 : ‖t1 - t2'‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (t1 - t2')]) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 hq0)
theorem cone_of_two_sides {A H : Finset R2d} (hHA : H ⊆ A) {u : R2d} (hu0 : u ≠ 0)
    (hD : 0 < Metric.diam (A : Set R2d))
    (hc1 : ∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set R2d) ∧
      0 ≤ inner ℝ (t - t') (rot90 u))
    (hc2 : ∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set R2d) ∧
      inner ℝ (t - t') (rot90 u) ≤ 0) :
    ∃ t1 ∈ H, ∃ t1' ∈ A, t1' ∉ H ∧ dist t1 t1' = Metric.diam (A : Set R2d) ∧
    ∃ t2 ∈ H, ∃ t2' ∈ A, t2' ∉ H ∧ dist t2 t2' = Metric.diam (A : Set R2d) ∧
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a • (t1 - t1') + b • (t2 - t2') ≠ 0 ∧
      ∃ c : ℝ, a • (t1 - t1') + b • (t2 - t2') = c • u := by
  obtain ⟨t1, ht1, t1', ht1', ht1'H, hd1, hi1⟩ := hc1
  obtain ⟨t2, ht2, t2', ht2', ht2'H, hd2, hi2⟩ := hc2
  have hx1 : t1 - t1' ≠ 0 := by
    intro h
    rw [dist_eq_norm, h, norm_zero] at hd1
    linarith
  refine ⟨t1, ht1, t1', ht1', ht1'H, hd1, t2, ht2, t2', ht2', ht2'H, hd2, ?_⟩
  by_cases hab : inner ℝ (t2 - t2') (rot90 u) = 0 ∧ inner ℝ (t1 - t1') (rot90 u) = 0
  · refine ⟨1, 0, zero_le_one, le_refl 0, ?_, ?_⟩
    · rw [one_smul, zero_smul, add_zero]
      exact hx1
    · refine ⟨_, eq_smul_of_inner_rot90_eq_zero hu0 ?_⟩
      rw [one_smul, zero_smul, add_zero]
      exact hab.2
  · refine ⟨-inner ℝ (t2 - t2') (rot90 u), inner ℝ (t1 - t1') (rot90 u), by linarith, hi1, ?_, ?_⟩
    · intro hz
      have hn : ‖(-inner ℝ (t2 - t2') (rot90 u)) • (t1 - t1')‖ =
          ‖(inner ℝ (t1 - t1') (rot90 u)) • (t2 - t2')‖ := by
        rw [eq_neg_of_add_eq_zero_left hz, norm_neg]
      have hna : 0 ≤ -inner ℝ (t2 - t2') (rot90 u) := by linarith
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hna,
        abs_of_nonneg hi1, ← dist_eq_norm, ← dist_eq_norm, hd1, hd2] at hn
      have hab' : -inner ℝ (t2 - t2') (rot90 u) = inner ℝ (t1 - t1') (rot90 u) :=
        mul_right_cancel₀ (ne_of_gt hD) hn
      rw [hab', ← smul_add] at hz
      rcases smul_eq_zero.1 hz with h0 | h0
      · apply hab
        constructor <;> linarith
      · have hx : t1 - t1' = -(t2 - t2') := eq_neg_of_add_eq_zero_left h0
        have he := eq_of_antipodal_diam (hHA ht1) ht1' (hHA ht2) ht2' hd1 hx
        exact ht2'H (he ▸ ht1)
    · refine ⟨_, eq_smul_of_inner_rot90_eq_zero hu0 ?_⟩
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      ring
theorem IsMinimalOptimum.hinge_core {n : ℕ} {A : Finset R2d} (hA : IsMinimalOptimum n A)
    {H : Finset R2d} (hHA : H ⊆ A) {u : R2d}
    (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) (σ : ℝ) (hσ : σ ≠ 0) :
    ¬ ∀ t ∈ H, ∀ t' ∈ A, t' ∉ H → dist t t' = Metric.diam (A : Set R2d) →
        σ * inner ℝ (t - t') (rot90 u) < 0 := by
  intro hall
  obtain ⟨hT, hU⟩ := (isMinimalOptimum_iff_factory n A).1 hA
  obtain ⟨hu0, p, hp, q, hq, hqH, hpq, -⟩ := exists_rung_ne hcut hrung
  have hcu : inner ℝ u (σ • rot90 u) = 0 := by
    rw [inner_smul_right, inner_rot90_self, mul_zero]
  have hunit : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 →
      0 ≤ inner ℝ (x - y) (cutVel H (σ • rot90 u) x - cutVel H (σ • rot90 u) y) :=
    fun x hx y hy hxy => (cutVel_inner_unit hcut hcu x hx y hy hxy).ge
  have hdiam : ∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set R2d) →
      cutVel H (σ • rot90 u) x = cutVel H (σ • rot90 u) y ∨
        inner ℝ (x - y) (cutVel H (σ • rot90 u) x - cutVel H (σ • rot90 u) y) < 0 := by
    intro x hx y hy hxy
    by_cases hxH : x ∈ H <;> by_cases hyH : y ∈ H
    · left
      rw [cutVel_of_mem hxH, cutVel_of_mem hyH]
    · right
      have h := hall x hxH y hy hyH hxy
      rw [cutVel_of_mem hxH, cutVel_of_not_mem hyH, sub_zero, inner_smul_right]
      exact h
    · right
      have h := hall y hyH x hx hxH (by rw [dist_comm]; exact hxy)
      rw [cutVel_of_not_mem hxH, cutVel_of_mem hyH, zero_sub, inner_neg_right, inner_smul_right,
        ← neg_sub y x, inner_neg_left, mul_neg, neg_neg]
      exact h
    · left
      rw [cutVel_of_not_mem hxH, cutVel_of_not_mem hyH]
  have key := E99.ContactMinimal.perturbation_of_unit_min hT hU (cutVel H (σ • rot90 u)) hunit
    hdiam p (hHA hp) q hq hpq
  rw [cutVel_of_mem hp, cutVel_of_not_mem hqH] at key
  exact smul_ne_zero hσ (rot90_ne_zero hu0) key
theorem IsMinimalOptimum.hinge {n : ℕ} {A : Finset R2d} (hA : IsMinimalOptimum n A)
    {H : Finset R2d} (hHA : H ⊆ A) {u : R2d}
    (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) :
    (∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set R2d) ∧
        0 ≤ inner ℝ (t - t') (rot90 u)) ∧
    (∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set R2d) ∧
        inner ℝ (t - t') (rot90 u) ≤ 0) := by
  constructor
  · by_contra hno
    push Not at hno
    apply hA.hinge_core hHA hcut hrung 1 one_ne_zero
    intro t ht t' ht' ht'H hd
    rw [one_mul]
    exact hno t ht t' ht' ht'H hd
  · by_contra hno
    push Not at hno
    apply hA.hinge_core hHA hcut hrung (-1) (by norm_num)
    intro t ht t' ht' ht'H hd
    have h := hno t ht t' ht' ht'H hd
    linarith
theorem IsMinimalOptimum.hinge_cone {n : ℕ} {A : Finset R2d} (hA : IsMinimalOptimum n A)
    {H : Finset R2d} (hHA : H ⊆ A) {u : R2d}
    (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) :
    ∃ t1 ∈ H, ∃ t1' ∈ A, t1' ∉ H ∧ dist t1 t1' = Metric.diam (A : Set R2d) ∧
    ∃ t2 ∈ H, ∃ t2' ∈ A, t2' ∉ H ∧ dist t2 t2' = Metric.diam (A : Set R2d) ∧
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a • (t1 - t1') + b • (t2 - t2') ≠ 0 ∧
      ∃ c : ℝ, a • (t1 - t1') + b • (t2 - t2') = c • u :=
  cone_of_two_sides hHA (exists_rung_ne hcut hrung).1
    (lt_of_lt_of_le one_pos (one_le_diam A hA.1.2.1)) (hA.hinge hHA hcut hrung).1
    (hA.hinge hHA hcut hrung).2
theorem IsLexMinimalOptimum.hinge_cone {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A)
    {H : Finset R2d} (hHA : H ⊆ A) {u : R2d}
    (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) :
    ∃ t1 ∈ H, ∃ t1' ∈ A, t1' ∉ H ∧ dist t1 t1' = Metric.diam (A : Set R2d) ∧
    ∃ t2 ∈ H, ∃ t2' ∈ A, t2' ∉ H ∧ dist t2 t2' = Metric.diam (A : Set R2d) ∧
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a • (t1 - t1') + b • (t2 - t2') ≠ 0 ∧
      ∃ c : ℝ, a • (t1 - t1') + b • (t2 - t2') = c • u :=
  cone_of_two_sides hHA (exists_rung_ne hcut hrung).1
    (lt_of_lt_of_le one_pos (one_le_diam A hA.1.1.2.1)) (hA.hinge hHA hcut hrung).1
    (hA.hinge hHA hcut hrung).2
end Erdos99Lean
end

section -- E99Hoop.Dens.Count
open MeasureTheory Metric Set Filter Topology
namespace E99Hoop.Dens
universe u
variable {ι : Type u} {G : Set Pl} {m : Measure Pl} {E : ι → Set Pl} {g : ι → Pl → Pl} {C₁ : ℝ}
lemma PairAt.hasSum_inner {x : Pl} {i j : ι} (h : PairAt m E g x i j) (V : ι → Pl) :
    HasSum (fun l => inner ℝ (V l) (g l x)) (inner ℝ (V i - V j) (g i x)) := by
  classical
  have h1 : ∑ l ∈ ({i, j} : Finset ι), inner ℝ (V l) (g l x) = inner ℝ (V i - V j) (g i x) := by
    rw [Finset.sum_pair h.ne, h.opp, inner_neg_right, inner_sub_left]
    ring
  rw [← h1]
  refine hasSum_sum_of_ne_finset_zero fun l hl => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  rw [h.other l hl.1 hl.2, inner_zero_right]
theorem count_density [Countable ι] [IsFiniteMeasure m] (hgm : ∀ i, Measurable (g i))
    (hb : ∀ᵐ x ∂m, ∀ I : Finset ι, ∑ i ∈ I, ‖g i x‖ ≤ C₁)
    (hp : ∀ᵐ x ∂m, (∀ i, g i x = 0) ∨ ∃ i j, PairAt m E g x i j)
    {V : ι → Pl → Pl} (hV : ∀ i, Continuous (V i)) {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ∀ i, ∀ᵐ x ∂m, ‖V i x‖ ≤ Λ)
    {φ : Pl → ℝ} (hφ : Integrable φ m) (h0 : ∀ x, 0 ≤ φ x) {q : ℝ} (hq : 0 ≤ q)
    (hVq : ∀ᵐ x ∂m, ∀ i j, PairAt m E g x i j → inner ℝ (V i x - V j x) (g i x) ≤ q) :
    ∃ S, HasSum (fun i => ∫ x, φ x * inner ℝ (V i x) (g i x) ∂m) S ∧ S ≤ q * ∫ x, φ x ∂m := by
  have hΛ' : ∀ᵐ x ∂m, ∀ i, ‖V i x‖ ≤ Λ := ae_all_iff.2 hΛ
  let F : ι → Pl → ℝ := fun i x => φ x * inner ℝ (V i x) (g i x)
  have hFm : ∀ i, AEStronglyMeasurable (F i) m := fun i =>
    hφ.1.mul ((hV i).aestronglyMeasurable.inner (hgm i).aestronglyMeasurable)
  have hpt : ∀ᵐ x ∂m, ∀ I : Finset ι, ∑ i ∈ I, ‖F i x‖ ≤ Λ * C₁ * φ x := by
    filter_upwards [hb, hΛ'] with x h1 h2 I
    have h3 : ∀ i ∈ I, ‖F i x‖ ≤ φ x * Λ * ‖g i x‖ := by
      intro i _
      simp only [F]
      rw [norm_mul, Real.norm_of_nonneg (h0 x), mul_assoc]
      refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (h0 x)
      exact mul_le_mul_of_nonneg_right (h2 i) (norm_nonneg _)
    calc ∑ i ∈ I, ‖F i x‖ ≤ ∑ i ∈ I, φ x * Λ * ‖g i x‖ := Finset.sum_le_sum h3
      _ = φ x * Λ * ∑ i ∈ I, ‖g i x‖ := by rw [Finset.mul_sum]
      _ ≤ φ x * Λ * C₁ := mul_le_mul_of_nonneg_left (h1 I) (mul_nonneg (h0 x) hΛ0)
      _ = _ := by ring
  have hFi : ∀ i, Integrable (F i) m := fun i => by
    refine (hφ.const_mul (Λ * C₁)).mono' (hFm i) ?_
    filter_upwards [hpt] with x hx
    simpa using hx {i}
  have hsum : Summable fun i => ∫ x, ‖F i x‖ ∂m := by
    refine summable_of_sum_le (c := Λ * C₁ * ∫ x, φ x ∂m) (fun i => integral_nonneg fun x => norm_nonneg _) fun I => ?_
    rw [← integral_finsetSum I fun i _ => (hFi i).norm, ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum I fun i _ => (hFi i).norm) (hφ.const_mul _) ?_
    filter_upwards [hpt] with x hx using hx I
  refine ⟨_, hasSum_integral_of_summable_integral_norm hFi hsum, ?_⟩
  rw [← integral_const_mul]
  have hle : ∀ᵐ x ∂m, ∑' i, F i x ≤ q * φ x := by
    filter_upwards [hp, hVq] with x h1 h2
    rcases h1 with h1 | ⟨i, j, h1⟩
    · have : ∀ i, F i x = 0 := fun i => by simp only [F, h1 i, inner_zero_right, mul_zero]
      simp only [this, tsum_zero]
      exact mul_nonneg hq (h0 x)
    · rw [((h1.hasSum_inner fun i => V i x).mul_left (φ x)).tsum_eq, mul_comm]
      exact mul_le_mul_of_nonneg_right (h2 i j h1) (h0 x)
  by_cases hi : Integrable (fun x => ∑' i, F i x) m
  · exact integral_mono_ae hi (hφ.const_mul q) hle
  · rw [integral_undef hi]
    exact integral_nonneg fun x => mul_nonneg hq (h0 x)
theorem count_density_abs [Countable ι] [IsFiniteMeasure m] (hgm : ∀ i, Measurable (g i))
    (hb : ∀ᵐ x ∂m, ∀ I : Finset ι, ∑ i ∈ I, ‖g i x‖ ≤ C₁)
    (hp : ∀ᵐ x ∂m, (∀ i, g i x = 0) ∨ ∃ i j, PairAt m E g x i j)
    {V : ι → Pl → Pl} (hV : ∀ i, Continuous (V i)) {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ∀ i, ∀ᵐ x ∂m, ‖V i x‖ ≤ Λ)
    {φ : Pl → ℝ} (hφ : Integrable φ m) (h0 : ∀ x, 0 ≤ φ x) {κ b : ℝ} (hκ : 0 ≤ κ) (hb0 : 0 < b)
    (hVκ : ∀ᵐ x ∂m, ∀ i j, ‖V i x - V j x‖ ≤ κ) (hgb : ∀ᵐ x ∂m, ∀ i, ‖g i x‖ ≤ 1 / b) :
    ∃ S, HasSum (fun i => ∫ x, φ x * inner ℝ (V i x) (g i x) ∂m) S ∧ |S| ≤ κ / b * ∫ x, φ x ∂m := by
  have hq : 0 ≤ κ / b := by positivity
  have hin : ∀ᵐ x ∂m, ∀ i j, |inner ℝ (V i x - V j x) (g i x)| ≤ κ / b := by
    filter_upwards [hVκ, hgb] with x h1 h2 i j
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul (h1 i j) (h2 i) (norm_nonneg _) hκ).trans (le_of_eq ?_))
    ring
  obtain ⟨S, h1, h2⟩ := count_density hgm hb hp hV hΛ0 hΛ hφ h0 hq
    (by filter_upwards [hin] with x h i j _ using (le_abs_self _).trans (h i j))
  obtain ⟨S', h3, h4⟩ := count_density (V := fun i x => -V i x) hgm hb hp (fun i => (hV i).neg) hΛ0
    (fun i => by simpa using hΛ i) hφ h0 hq
    (by
      filter_upwards [hin] with x h i j _
      rw [show -V i x - -V j x = -(V i x - V j x) by abel, inner_neg_left]
      exact (neg_le_abs _).trans (h i j))
  have h5 : S' = -S := by
    refine h3.unique ?_
    refine h1.neg.congr_fun fun i => ?_
    simp only [inner_neg_left, mul_neg]
    exact integral_neg _
  exact ⟨S, h1, abs_le.2 ⟨by linarith, h2⟩⟩
theorem count [Countable ι] [IsFiniteMeasure m] (hC₁ : 0 ≤ C₁) (hg : IsDensity G m E C₁ g) (hmG : ∀ᵐ x ∂m, x ∈ G)
    (hp : ∀ᵐ x ∂m, x ∈ G → (∀ i, g i x = 0) ∨ ∃ i j, PairAt m E g x i j)
    {V : ι → Pl → Pl} (hV : ∀ i, ContDiff ℝ 1 (V i)) {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ∀ i, ∀ x ∈ G, ‖V i x‖ ≤ Λ)
    {φ : Pl → ℝ} (hφ : IsTest G φ) (h0 : ∀ x, 0 ≤ φ x) {κ b : ℝ} (hκ : 0 ≤ κ) (hb0 : 0 < b)
    (hVκ : ∀ i j, ∀ x ∈ G, ‖V i x - V j x‖ ≤ κ) (hgb : ∀ᵐ x ∂m, ∀ i, ‖g i x‖ ≤ 1 / b) :
    ∃ S, HasSum (fun i => ∫ z in E i, divg (fun z => φ z • V i z) z) S ∧ |S| ≤ κ / b * ∫ x, φ x ∂m := by
  have hbd : ∀ᵐ x ∂m, ∀ I : Finset ι, ∑ i ∈ I, ‖g i x‖ ≤ C₁ := by
    filter_upwards [hg.bound] with x hx I
    exact (hx I).trans (mul_le_of_le_one_right hC₁ (ind_le_one _ _))
  obtain ⟨S, h1, h2⟩ := count_density_abs hg.meas hbd (by filter_upwards [hp, hmG] with x h h' using h h')
    (fun i => (hV i).continuous) hΛ0 (fun i => by filter_upwards [hmG] with x h using hΛ i x h) (hφ.integrable m) h0 hκ hb0
    (by filter_upwards [hmG] with x h i j using hVκ i j x h) hgb
  refine ⟨S, h1.congr_fun fun i => ?_, h2⟩
  have hs : tsupport (fun z => φ z • V i z) ⊆ G := (tsupport_smul_subset_left φ (V i)).trans hφ.supp
  refine (flux_field (P := fun z => φ z • V i z) (hg.int i) (hg.flux i) (hφ.smooth.smul (hV i)) hφ.compact.smul_right hs).trans ?_
  exact integral_congr_ae (ae_of_all _ fun z => real_inner_smul_left _ _ _)
end E99Hoop.Dens
end

section -- E99Hoop.Lattice.Step
open Real
namespace E99Hoop.Lat
noncomputable section
theorem exists_scale {B κ R N : ℝ} (hB : 0 < B) (hκ : 0 < κ) (hR : 1 ≤ B * κ * R) (hN : 1 ≤ N) (h : 300 * B * (2 * N) * κ ≤ 1) :
    ∃ m : ℕ, 1 ≤ m ∧ N ≤ m ∧ 300 * (m : ℝ) ≤ R ∧ (m : ℝ) ^ 2 * κ ≤ R / B ∧ R ≤ 360000 * B * κ * (m : ℝ) ^ 2 := by
  have hBκ : 0 < B * κ := by positivity
  have hR0 : 0 < R := by
    by_contra h0
    have := mul_nonneg hBκ.le (neg_nonneg.2 (not_lt.1 h0))
    linarith
  set x := √(R / (90000 * B * κ)) with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = R / (90000 * B * κ) := Real.sq_sqrt (by positivity)
  have hx2' : 90000 * B * κ * x ^ 2 = R := by rw [hx2]; field_simp
  have h1 : 300 * x ≤ R := by
    refine abs_le_of_sq_le_sq' ?_ hR0.le |>.2
    have : R * (90000 * x ^ 2) ≤ R * R ^ 2 := by
      calc R * (90000 * x ^ 2) ≤ (B * κ * R) * (90000 * x ^ 2) * R := by
            have := mul_le_mul_of_nonneg_right hR (show 0 ≤ (90000 * x ^ 2) * R by positivity)
            linarith
        _ = (90000 * B * κ * x ^ 2) * R * R := by ring
        _ = R * R ^ 2 := by rw [hx2']; ring
    have := le_of_mul_le_mul_left this hR0
    linarith
  have h2 : 2 * N ≤ x := by
    refine abs_le_of_sq_le_sq' ?_ hx0 |>.2
    have a1 : (300 * B * (2 * N) * κ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h
    have a2 : (B * κ) * (90000 * (B * κ) * (2 * N) ^ 2) ≤ (B * κ) * (90000 * (B * κ) * x ^ 2) := by
      have : 90000 * (B * κ) * x ^ 2 = R := by linarith
      rw [this]
      calc _ = (300 * B * (2 * N) * κ) ^ 2 := by ring
        _ ≤ 1 := a1
        _ ≤ _ := hR
    have a3 := le_of_mul_le_mul_left a2 hBκ
    exact le_of_mul_le_mul_left a3 (by positivity)
  have h3 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have h4 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have h5 : x / 2 ≤ ⌊x⌋₊ := by linarith
  have h6 : N ≤ ⌊x⌋₊ := by linarith
  refine ⟨⌊x⌋₊, ?_, h6, by linarith, ?_, ?_⟩
  · have : (1 : ℝ) ≤ ⌊x⌋₊ := hN.trans h6
    exact_mod_cast this
  · have : (⌊x⌋₊ : ℝ) ^ 2 ≤ x ^ 2 := by gcongr
    calc (⌊x⌋₊ : ℝ) ^ 2 * κ ≤ x ^ 2 * κ := by gcongr
      _ = R / B / 90000 := by rw [hx2]; field_simp
      _ ≤ R / B := div_le_self (by positivity) (by norm_num)
  · have : (x / 2) ^ 2 ≤ (⌊x⌋₊ : ℝ) ^ 2 := by gcongr
    calc R = 360000 * B * κ * (x / 2) ^ 2 := by rw [← hx2']; ring
      _ ≤ _ := by gcongr
theorem shiftLE_of_step {W : G → ℂ} {r K : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K) (i : Fin 3) (h : L1 (act (X i) W - W) r ≤ K) (t : ℕ) : ShiftLE W r i t (r * K) := by
  by_cases ht : (t : ℝ) ≤ r
  · have h1 : Dh W r ((1 : ℤ) • E i) ≤ K := by
      refine le_trans ?_ h
      rw [Dh, L1]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => norm_nonneg _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [one_smul, Pi.sub_apply, act_X]
    have h2 := Dh_nat_mul (by norm_num) h1 t
    rw [mul_one] at h2
    rw [shiftLE_iff]
    exact h2.trans (mul_le_mul_of_nonneg_right ht hK)
  · have : (HX r).filter (fun n => n + t • E i ∈ HX r) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun n hn hn' => ht ?_
      rw [mem_HX] at hn hn'
      have h1 := hN_add (n + t • E i) (-n)
      rw [hN_neg, add_neg_cancel_comm, hN_smul_E] at h1
      have h2 : (2 : ℝ) * t ≤ hN (n + t • E i) + hN n := by exact_mod_cast h1
      linarith
    rw [ShiftLE, this, Finset.sum_empty]
    positivity
theorem act_KK_const {m : ℕ} (hm : 1 ≤ m) : act (KK m) (fun _ => 1) = fun _ => 1 := by
  have hm' : (m : ℂ) ≠ 0 := by
    have : m ≠ 0 := by omega
    exact_mod_cast this
  have h : ∀ j, act (avg m j) (fun _ => 1) = fun _ => 1 := by
    intro j
    funext n
    rw [act_avg]
    simp [hm']
  rw [act_KK, h, h, h, h, h, h]
theorem abs_step : ∃ ε₀ > 0, ∀ B : ℝ, 1 ≤ B → ∃ C κ₀ : ℝ, 0 ≤ C ∧ 0 < κ₀ ∧ ∀ κ R : ℝ, 0 < κ → κ ≤ κ₀ → 1 ≤ B * κ * R →
    ∀ (δ : G → ℝ) (u : Fin 3 → G → ℂ) (μ : G → ℝ), WaveData (6 / 5 * R) δ u μ → ∑ n ∈ HX (6 / 5 * R), μ n ≤ κ ^ 2 * R →
    (∀ i, ∑ n ∈ HX R, ‖wv δ u i n - 1‖ ≤ ε₀ * R ^ 2) →
    ∃ (l : ℝ) (c : Fin 3 → ℂ), (∀ i, ‖c i‖ = 1) ∧ c 0 * c 1 * c 2 = 1 ∧ |l| * R ≤ 1 / 100 ∧
      ∀ i, ∑ n ∈ HX (105 / 100 * R), ‖wv δ u i n - plane l c i n‖ ≤ C * (κ * R ^ 2) := by
  obtain ⟨ε₀, hε₀, C', R₁, c₁, N, hC', hc₁, hreset⟩ := reset
  obtain ⟨C1, hC1, hKK⟩ := L1_KK_sub
  obtain ⟨C2, hC2, hWs⟩ := L1_W_step
  refine ⟨ε₀, hε₀, fun B hB => ?_⟩
  have hB0 : 0 < B := by linarith
  set C3 : ℝ := 2 * C2 * (476100 * B + 1) + C1 with hC3
  have hC30 : 0 ≤ C3 := by positivity
  set Q : ℝ := B * |R₁| + 400 * B + C3 / c₁ + 300 * B * (2 * (|N| + 1)) + 1 with hQ
  have q1 : 0 ≤ B * |R₁| := by positivity
  have q2 : 0 ≤ 400 * B := by positivity
  have q3 : 0 ≤ C3 / c₁ := by positivity
  have q4 : 0 ≤ 300 * B * (2 * (|N| + 1)) := by positivity
  have hQ0 : 0 < Q := by positivity
  refine ⟨C' * C3, 1 / Q, by positivity, by positivity, fun κ R hκ hκ0 hR δ u μ hW hM hone => ?_⟩
  have hκQ : κ * Q ≤ 1 := by
    rw [le_div_iff₀ hQ0] at hκ0
    exact hκ0
  have use : ∀ q : ℝ, q ≤ Q → κ * q ≤ 1 := fun q hq => (mul_le_mul_of_nonneg_left hq hκ.le).trans hκQ
  have u1 := use (B * |R₁|) (by linarith)
  have u2 := use (400 * B) (by linarith)
  have u3 := use (C3 / c₁) (by linarith)
  have u4 := use (300 * B * (2 * (|N| + 1))) (by linarith)
  have u5 := use 1 (by linarith)
  have hBκ : 0 < B * κ := by positivity
  have hRR : R₁ ≤ R := by
    refine (le_abs_self _).trans (le_of_mul_le_mul_left ?_ hBκ)
    linarith
  have hR400 : 400 ≤ R := by
    refine le_of_mul_le_mul_left ?_ hBκ
    linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨m, hm1, hmN, hmR, hm2, hm3⟩ := exists_scale hB0 hκ hR (N := |N| + 1) (by linarith [abs_nonneg N]) (by linarith)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm1
  set M := ∑ n ∈ HX (6 / 5 * R), μ n with hMdef
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun n _ => hW.nonneg n
  have hRad : 115 / 100 * R + 12 * m + 4 ≤ 6 / 5 * R := by linarith
  set W : Fin 3 → G → ℂ := fun i => act (KK m) (wv δ u i) with hWdef
  have t1 : ∀ i, L1 (act (X i) (W i) - W i) (115 / 100 * R) ≤ C2 * (476100 * B + 1) * (κ * R) := by
    intro i
    refine (hWs hW i m (115 / 100 * R) hm1 (by linarith) hRad).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC2
    have a1 : (115 / 100 * R) ^ 2 / (m : ℝ) ^ 2 ≤ 476100 * B * (κ * R) := by
      rw [div_le_iff₀ (by positivity)]
      calc (115 / 100 * R) ^ 2 = 13225 / 10000 * R * R := by ring
        _ ≤ 13225 / 10000 * R * (360000 * B * κ * (m : ℝ) ^ 2) := by gcongr
        _ = _ := by ring
    have a2 : κ ^ 2 * R ≤ κ * R := by
      have : κ ^ 2 ≤ κ := by nlinarith
      gcongr
    linarith
  have t2 : ∀ i, L1 (W i - fun n => fm m (δ n) * wv δ u i n) (115 / 100 * R) ≤ C1 * (κ * R ^ 2) := by
    intro i
    refine (hKK hW i m (115 / 100 * R) hm1 (by linarith)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC1
    have a1 : (m : ℝ) ^ 2 * κ ≤ R := hm2.trans (div_le_self hR0.le hB)
    calc (m : ℝ) ^ 2 * M ≤ (m : ℝ) ^ 2 * (κ ^ 2 * R) := by gcongr
      _ = ((m : ℝ) ^ 2 * κ) * (κ * R) := by ring
      _ ≤ R * (κ * R) := by gcongr
      _ = κ * R ^ 2 := by ring
  have b0 : 0 ≤ κ * R ^ 2 := by positivity
  obtain ⟨l, c, h1, h2, h3, h4⟩ := hreset R (C3 * (κ * R ^ 2)) m δ u W hRR (by linarith) (by positivity) (by
      have : κ * C3 ≤ c₁ := by
        rw [mul_div_assoc', div_le_one hc₁] at u3
        exact u3
      calc C3 * (κ * R ^ 2) = (κ * C3) * R ^ 2 := by ring
        _ ≤ c₁ * R ^ 2 := by gcongr) hm1 (by linarith [le_abs_self N]) hW.unit hW.prod
    (fun i t => (shiftLE_of_step (by positivity) (by positivity) i (t1 i) t).mono le_rfl (by
      have a1 : 0 ≤ C2 * (476100 * B + 1) * (κ * R ^ 2) := by positivity
      have a2 : 0 ≤ C1 * (κ * R ^ 2) := by positivity
      rw [hC3]
      calc 115 / 100 * R * (C2 * (476100 * B + 1) * (κ * R)) = 115 / 100 * (C2 * (476100 * B + 1) * (κ * R ^ 2)) := by ring
        _ ≤ _ := by linarith))
    (fun i => (t2 i).trans (by
      rw [hC3]
      refine mul_le_mul_of_nonneg_right ?_ b0
      have : 0 ≤ 2 * C2 * (476100 * B + 1) := by positivity
      linarith))
    (fun i => by
      have a1 : ∀ n, W i n - 1 = act (KK m) (wv δ u i - fun _ => 1) n := by
        intro n
        rw [act_sub_right, act_KK_const hm1]
        rfl
      simp only [a1]
      refine (L1_act_KK hm1 (wv δ u i - fun _ => 1) (9 / 10 * R)).trans ((L1_mono _ (s := R) (by linarith)).trans ?_)
      exact hone i)
  exact ⟨l, c, h1, h2, h3, fun i => (h4 i).trans (le_of_eq (by ring))⟩
end
end E99Hoop.Lat
end

section -- E99Hoop.Wave.Cert
open scoped EuclideanGeometry
open Real
namespace E99Hoop
noncomputable section
namespace WaveCoef
variable (w : WaveCoef)
def chord (α A ψ : ℝ) : ℂ := w.shape ((2 * (circR α * Real.sin A)) • e (ψ + π / 2)) * w.E ((circR α * Real.cos A) • e ψ)
theorem phi_chord (O : R2d) (α ω A : ℝ) :
    w.phi (O + circR α • e ω) (O + circR α • e (ω + 2 * A)) = (w.chord α A (ω + A) * w.E O).re := by
  rw [phi_shift, chord]
  congr 4
  · apply ext2
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_add_pi_div_two]
      rw [show ω + 2 * A = (ω + A) + A by ring, show Real.cos ω = Real.cos ((ω + A) - A) by ring_nf, Real.cos_add (ω + A), Real.cos_sub (ω + A)]
      ring
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add_pi_div_two]
      rw [show ω + 2 * A = (ω + A) + A by ring, show Real.sin ω = Real.sin ((ω + A) - A) by ring_nf, Real.sin_add (ω + A), Real.sin_sub (ω + A)]
      ring
  · apply ext2
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord]
      rw [show ω + 2 * A = (ω + A) + A by ring, show Real.cos ω = Real.cos ((ω + A) - A) by ring_nf, Real.cos_add (ω + A), Real.cos_sub (ω + A)]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord]
      rw [show ω + 2 * A = (ω + A) + A by ring, show Real.sin ω = Real.sin ((ω + A) - A) by ring_nf, Real.sin_add (ω + A), Real.sin_sub (ω + A)]
      ring
theorem chord_eq (α A ψ : ℝ) {B : ℝ} (h0 : 0 ≤ B) (h1 : B < π / 2) (hB : Real.cos B = circR α * Real.sin A) :
    w.chord α A ψ = (w.W (e (ψ + π / 2 + B)) * Real.cos (π * inner ℝ w.k (e (ψ + π / 2 - B))) +
      w.W (e (ψ + π / 2 - B)) * Real.cos (π * inner ℝ w.k (e (ψ + π / 2 + B)))) * w.E ((circR α * Real.cos A) • e ψ) := by
  rw [chord, ← hB, w.shape_two_cos _ h0 h1]
theorem circSum_phi (O : R2d) (ω α A₁ A₂ A₃ : ℝ) (hs : A₁ + A₂ + A₃ = π) : circSum w.phi O ω α A₁ A₃ =
    ((w.chord α A₃ (ω + A₃) + w.chord α A₁ (ω + 2 * A₃ + A₁) + w.chord α A₂ (ω + 2 * A₃ + 2 * A₁ + A₂)) * w.E O).re := by
  have h := w.phi_chord O α (ω + 2 * A₃ + 2 * A₁) A₂
  rw [show ω + 2 * A₃ + 2 * A₁ + 2 * A₂ = ω + 2 * π by linarith, e_add_two_pi] at h
  rw [circSum, w.phi_chord, w.phi_chord, h, add_mul, add_mul, Complex.add_re, Complex.add_re]
theorem E_cell (x y : ℝ) : w.E (x • e 0 + y • e (π / 3)) = Complex.exp ((2 * π * (w.p * x + w.q * y) : ℝ) * Complex.I) := by
  rw [E, inner_add_right, inner_smul_right, inner_smul_right, k_e_zero, k_e_sixty]
  congr 3
  ring
theorem norm_e_sub_e_le (s t : ℝ) : ‖e s - e t‖ ≤ |s - t| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, norm_sq_eq]
  simp only [PiLp.sub_apply, e_zero_coord, e_one_coord]
  have h1 := Real.one_sub_sq_div_two_le_cos (x := s - t)
  rw [Real.cos_sub] at h1
  nlinarith [Real.sin_sq_add_cos_sq s, Real.sin_sq_add_cos_sq t]
theorem norm_W_e_le (t : ℝ) : ‖w.W (e t)‖ ≤ π * ‖w.k‖ * ‖w.c‖ + w.coefA := by
  have hpi := Real.pi_pos
  have hA := w.coefA_nonneg
  by_cases ht : Real.sin (3 * t) = 0
  · rw [W_row w ht, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hpi]
    have h1 := Real.abs_cos_le_one (π * inner ℝ w.k (e t))
    have h2 : |inner ℝ w.k (J (e t))| ≤ ‖w.k‖ := by
      have := abs_real_inner_le_norm w.k (J (e t))
      rwa [norm_J, norm_e, mul_one] at this
    have h3 : |Real.cos (π * inner ℝ w.k (e t))| * (π * |inner ℝ w.k (J (e t))|) ≤ 1 * (π * ‖w.k‖) :=
      mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hpi.le) (by positivity) zero_le_one
    have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg w.c)
    linarith
  · have hd : 0 < tiltDist t 0 := by
      refine lt_of_le_of_ne (tiltDist_nonneg _ _) fun h => ht ?_
      have := (abs_sin_cos_near t).1
      rw [← h, mul_zero, Real.sin_zero] at this
      exact abs_eq_zero.1 this
    obtain ⟨n, hn⟩ := exists_near t
    have hrow : Real.sin (π * inner ℝ w.k (e (n * (π / 3)))) = 0 := by
      have h5 := sin_three_int n
      rw [zero_add] at h5
      exact sin_pi_inner_row w.k_mem h5
    have hs : |Real.sin (π * inner ℝ w.k (e t))| ≤ π * ‖w.k‖ * tiltDist t 0 := by
      have h6 := Real.abs_sin_sub_sin_le (π * inner ℝ w.k (e t)) (π * inner ℝ w.k (e (n * (π / 3))))
      rw [hrow, sub_zero, ← mul_sub, ← inner_sub_right, abs_mul, abs_of_pos hpi] at h6
      refine h6.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) hpi.le
      rw [← hn]
      exact norm_e_sub_e_le _ _
    rw [W_e w ht, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (w.norm_kappa_le' t) (abs_nonneg _)).trans ?_
    rw [add_mul]
    refine add_le_add ?_ (mul_le_of_le_one_right hA (Real.abs_sin_le_one _))
    calc ‖w.c‖ * |cot3 t| * |Real.sin (π * inner ℝ w.k (e t))|
        ≤ ‖w.c‖ * (1 / tiltDist t 0) * (π * ‖w.k‖ * tiltDist t 0) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (abs_cot3_le hd) (norm_nonneg _)) hs (abs_nonneg _) (by positivity)
      _ = π * ‖w.k‖ * ‖w.c‖ := by field_simp
end WaveCoef
theorem circSum_eq (ws : List WaveCoef) (O : R2d) (ω α A₁ A₂ A₃ : ℝ) (hs : A₁ + A₂ + A₃ = π) : circSum (tablePhi ws) O ω α A₁ A₃ =
    (ws.map fun w => ((w.chord α A₃ (ω + A₃) + w.chord α A₁ (ω + 2 * A₃ + A₁) + w.chord α A₂ (ω + 2 * A₃ + 2 * A₁ + A₂)) *
      w.E O).re).sum := by
  have h : circSum (tablePhi ws) O ω α A₁ A₃ = (ws.map fun w => circSum w.phi O ω α A₁ A₃).sum := by
    simp only [circSum, tablePhi]
    exact sum_map_add3 ws _ _ _
  rw [h]
  exact congrArg List.sum (List.map_congr_left fun w _ => w.circSum_phi O ω α A₁ A₂ A₃ hs)
theorem existsWave_of_sortedCert (hR : SortedCert phiR) (hA : SortedCert phiA) : ExistsWave 0.2044 :=
  existsWave_of_condC (condC_R_of_sorted hR) (condC_A_of_sorted hA)
theorem sortedCert_of_condC {Φ : R2d → R2d → ℝ} (h : CondC Φ) : SortedCert Φ :=
  fun _ _ ω α A₁ A₂ A₃ _ _ _ _ _ _ hs _ _ => (condC_iff_circle Φ).1 h _ ω α A₁ A₂ A₃ hs
theorem angleShape_zero : AngleShape (π / 3) (π / 3) (π / 3) (π / 3) ∧ AngleShape (π / 6) (π / 6) (π / 6) (2 * π / 3) := by
  have := Real.pi_pos
  constructor <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
end
end E99Hoop
end

section -- Erdos99Lean.NF
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
def UnitChain (A : Finset R2d) (x y : R2d) : Prop :=
  Relation.ReflTransGen (fun a b : R2d => a ∈ core A ∧ b ∈ core A ∧ dist a b = 1) x y
theorem UnitChain.refl (A : Finset R2d) (x : R2d) : UnitChain A x x := by
  unfold UnitChain
  exact Relation.ReflTransGen.refl
theorem UnitChain.tail {A : Finset R2d} {x y z : R2d} (h : UnitChain A x y) (hy : y ∈ core A)
    (hz : z ∈ core A) (hd : dist y z = 1) : UnitChain A x z := by
  unfold UnitChain at h ⊢
  exact Relation.ReflTransGen.tail h ⟨hy, hz, hd⟩
theorem UnitChain.eq_of_forall_unit {A : Finset R2d} {x y : R2d} (h : UnitChain A x y)
    (v : R2d → R2d) (hv : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → v p = v q) : v x = v y := by
  unfold UnitChain at h
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    exact ih.trans (hv _ (core_subset A hstep.1) _ (core_subset A hstep.2.1) hstep.2.2)
noncomputable def unitComponent (A : Finset R2d) (x : R2d) : Finset R2d :=
  (core A).filter (fun y => UnitChain A x y)
theorem mem_unitComponent (A : Finset R2d) (x y : R2d) :
    y ∈ unitComponent A x ↔ y ∈ core A ∧ UnitChain A x y := by
  unfold unitComponent
  exact Finset.mem_filter
theorem IsNormalForm.not_in_closed_half_plane {A : Finset R2d} (hA : IsNormalForm A) (p : R2d)
    (hp : p ∈ core A) (hpd : p ∉ diamPoints A) (w : R2d) (hw : w ≠ 0) :
    ∃ q ∈ A, dist p q = 1 ∧ 0 < inner ℝ (q - p) w := by
  by_contra hcon
  have hcon' : ∀ q ∈ A, dist p q = 1 → inner ℝ (q - p) w ≤ 0 := by
    intro q hq hpq
    by_contra hneg
    exact hcon ⟨q, hq, hpq, not_le.mp hneg⟩
  obtain ⟨hpA, q₀, hq₀, hpq₀⟩ := (mem_core A p).1 hp
  obtain ⟨v, hvp, hv0⟩ : ∃ v : R2d → R2d, v p = w ∧ ∀ x, x ≠ p → v x = 0 :=
    ⟨fun x => if x = p then w else 0, if_pos rfl, fun x hx => if_neg hx⟩
  have hunit : ∀ a ∈ A, ∀ b ∈ A, dist a b = 1 → 0 ≤ inner ℝ (a - b) (v a - v b) := by
    intro a ha b hb hab
    by_cases hap : a = p
    · by_cases hbp : b = p
      · have h0 : v a - v b = 0 := by rw [hap, hbp, sub_self]
        rw [h0, inner_zero_right]
      · have h1 := hcon' b hb (by rw [← hap]; exact hab)
        have h2 : inner ℝ (p - b) w = - inner ℝ (b - p) w := by
          rw [← inner_neg_left, neg_sub]
        rw [hap, hvp, hv0 b hbp, sub_zero, h2]
        linarith
    · by_cases hbp : b = p
      · have h1 := hcon' a ha (by rw [dist_comm, ← hbp]; exact hab)
        rw [hbp, hvp, hv0 a hap, zero_sub, inner_neg_right]
        linarith
      · rw [hv0 a hap, hv0 b hbp, sub_self, inner_zero_right]
  have hdiam : ∀ a ∈ A, ∀ b ∈ A, dist a b = Metric.diam (A : Set R2d) → v a = v b := by
    intro a ha b hb hab
    have hap : a ≠ p := by
      intro h
      rw [h] at hab
      exact hpd ((mem_diamPoints A p).2 ⟨hpA, b, hb, hab⟩)
    have hbp : b ≠ p := by
      intro h
      rw [h, dist_comm] at hab
      exact hpd ((mem_diamPoints A p).2 ⟨hpA, a, ha, hab⟩)
    rw [hv0 a hap, hv0 b hbp]
  have hv := hA v hunit hdiam p hpA q₀ hq₀ hpq₀
  have hq₀p : q₀ ≠ p := by
    intro h
    rw [h, dist_self] at hpq₀
    exact zero_ne_one hpq₀
  rw [hvp, hv0 q₀ hq₀p] at hv
  exact hw hv
theorem IsNormalForm.exists_three_unit_neighbours {A : Finset R2d} (hA : IsNormalForm A)
    (p : R2d) (hp : p ∈ core A) (hpd : p ∉ diamPoints A) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      dist p a = 1 ∧ dist p b = 1 ∧ dist p c = 1 := by
  obtain ⟨-, a, ha, hpa⟩ := (mem_core A p).1 hp
  have hne : a - p ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h, dist_self] at hpa
    exact zero_ne_one hpa
  obtain ⟨w, hw, hperp⟩ := E99.ContactMinimal.exists_perp hne
  obtain ⟨b, hb, hpb, hbpos⟩ := hA.not_in_closed_half_plane p hp hpd w hw
  obtain ⟨c, hc, hpc, hcpos⟩ :=
    hA.not_in_closed_half_plane p hp hpd (-w) (neg_ne_zero.mpr hw)
  rw [inner_neg_right] at hcpos
  refine ⟨a, ha, b, hb, c, hc, ?_, ?_, ?_, hpa, hpb, hpc⟩
  · intro h
    rw [← h, hperp] at hbpos
    exact lt_irrefl 0 hbpos
  · intro h
    rw [← h, hperp] at hcpos
    linarith
  · intro h
    rw [h] at hbpos
    linarith
theorem IsNormalForm.three_le_unitDegree {A : Finset R2d} (hA : IsNormalForm A)
    (p : R2d) (hp : p ∈ core A) (hpd : p ∉ diamPoints A) : 3 ≤ unitDegree A p := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hpa, hpb, hpc⟩ :=
    hA.exists_three_unit_neighbours p hp hpd
  unfold unitDegree
  exact Finset.two_lt_card.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hpa⟩,
    b, Finset.mem_filter.mpr ⟨hb, hpb⟩, c, Finset.mem_filter.mpr ⟨hc, hpc⟩, hab, hac, hbc⟩
theorem IsNormalForm.diamPoint_of_extremePoint_component {A : Finset R2d} (hA : IsNormalForm A)
    (x t : R2d) (ht : t ∈ unitComponent A x)
    (hext : t ∈ Set.extremePoints ℝ (convexHull ℝ (unitComponent A x : Set R2d))) :
    t ∈ diamPoints A := by
  obtain ⟨htC, htchain⟩ := (mem_unitComponent A x t).1 ht
  by_contra htd
  have hfr : t ∈ frontier (convexHull ℝ ((unitComponent A x : Finset R2d) : Set R2d)) :=
    ⟨subset_closure hext.1, fun hi =>
      Set.disjoint_left.mp (disjoint_interior_extremePoints _) hi hext⟩
  obtain ⟨w, hw, hsupp⟩ := E99.Skeleton.exists_support_of_mem_frontier hfr
  obtain ⟨q, hq, htq, hpos⟩ := hA.not_in_closed_half_plane t htC htd w hw
  have htA : t ∈ A := core_subset A htC
  have hqC : q ∈ core A := (mem_core A q).2 ⟨hq, t, htA, by rw [dist_comm]; exact htq⟩
  have hqK : q ∈ unitComponent A x :=
    (mem_unitComponent A x q).2 ⟨hqC, htchain.tail htC hqC htq⟩
  exact absurd (hsupp q hqK) (not_le.mpr hpos)
theorem extremePoint_component_of_diamPoint (A : Finset R2d) (x t : R2d)
    (ht : t ∈ unitComponent A x) (htd : t ∈ diamPoints A) :
    t ∈ Set.extremePoints ℝ (convexHull ℝ (unitComponent A x : Set R2d)) := by
  obtain ⟨htC, -⟩ := (mem_unitComponent A x t).1 ht
  obtain ⟨htA, q, hq, htq⟩ := (mem_core A t).1 htC
  obtain ⟨-, b, hb, htb⟩ := (mem_diamPoints A t).1 htd
  have hne : t ≠ b := by
    intro h
    have h1 := dist_le_diam A t q htA hq
    rw [h, dist_self] at htb
    rw [htq, ← htb] at h1
    exact absurd h1 (by norm_num)
  have hextA : t ∈ Set.extremePoints ℝ (convexHull ℝ (A : Set R2d)) :=
    E99.Skeleton.mem_extremePoints_of_dist_eq_diam htA hb htb hne
  have hsub : convexHull ℝ (unitComponent A x : Set R2d) ⊆ convexHull ℝ (A : Set R2d) :=
    convexHull_mono (fun y hy => core_subset A ((mem_unitComponent A x y).1 hy).1)
  exact inter_extremePoints_subset_extremePoints_of_subset hsub
    ⟨subset_convexHull ℝ _ (Finset.mem_coe.2 ht), hextA⟩
theorem IsNormalForm.mem_diamPoints_iff_extremePoint_component {A : Finset R2d}
    (hA : IsNormalForm A) (x t : R2d) (ht : t ∈ unitComponent A x) :
    t ∈ diamPoints A ↔
      t ∈ Set.extremePoints ℝ (convexHull ℝ (unitComponent A x : Set R2d)) :=
  ⟨fun htd => extremePoint_component_of_diamPoint A x t ht htd,
    fun hext => hA.diamPoint_of_extremePoint_component x t ht hext⟩
theorem IsNormalForm.exists_chain_to_diamPoint {A : Finset R2d} (hA : IsNormalForm A) (x : R2d)
    (hx : x ∈ core A) : ∃ t ∈ diamPoints A, UnitChain A x t := by
  have hxK : x ∈ unitComponent A x := (mem_unitComponent A x x).2 ⟨hx, UnitChain.refl A x⟩
  have hcomp : IsCompact (convexHull ℝ (unitComponent A x : Set R2d)) :=
    (unitComponent A x).finite_toSet.isCompact_convexHull ℝ
  obtain ⟨t, ht⟩ := hcomp.extremePoints_nonempty
    ⟨x, subset_convexHull ℝ _ (Finset.mem_coe.2 hxK)⟩
  have htK : t ∈ unitComponent A x := Finset.mem_coe.1 (extremePoints_convexHull_subset ht)
  exact ⟨t, hA.diamPoint_of_extremePoint_component x t htK ht,
    ((mem_unitComponent A x t).1 htK).2⟩
theorem IsNormalForm.isPinned {A : Finset R2d} (hA : IsNormalForm A) : IsPinned A := by
  intro v hH hunit x hx
  have hv := hA v hunit (fun p hp q hq hpq => by
    rw [hH p ((mem_diamPoints A p).2 ⟨hp, q, hq, hpq⟩),
      hH q ((mem_diamPoints A q).2 ⟨hq, p, hp, by rw [dist_comm]; exact hpq⟩)])
  obtain ⟨t, ht, hchain⟩ := hA.exists_chain_to_diamPoint x hx
  rw [hchain.eq_of_forall_unit v hv]
  exact hH t ht
theorem IsNormalForm.sub_patch_count {A : Finset R2d} (hA : IsNormalForm A) (S : Finset R2d)
    (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    2 * S.card + 1 ≤ (edgesWithin A S).card + (edgesLeaving A S).card :=
  sub_patch_count_of_isPinned hA.isPinned S hne hSC hST
theorem IsNormalForm.sub_patch_count_degree {A : Finset R2d} (hA : IsNormalForm A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    (edgesWithin A S).card + 2 * S.card + 1 ≤ ∑ p ∈ S, unitDegree A p :=
  degree_of_count A S (fun _ hp => core_subset A (hSC hp)) (hA.sub_patch_count S hne hSC hST)
theorem IsNormalForm.sub_patch_count_cyclomatic {A : Finset R2d} (hA : IsNormalForm A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    ((edgesWithin A S).card : ℤ) - (S.card : ℤ) + 1 ≤ ∑ p ∈ S, ((unitDegree A p : ℤ) - 3) :=
  cyclomatic_of_count A S (fun _ hp => core_subset A (hSC hp))
    (hA.sub_patch_count S hne hSC hST)
theorem IsMinimalOptimum.sub_patch_count {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    2 * S.card + 1 ≤ (edgesWithin A S).card + (edgesLeaving A S).card :=
  h.isNormalForm.sub_patch_count S hne hSC hST
theorem IsMinimalOptimum.sub_patch_count_cyclomatic {n : ℕ} {A : Finset R2d}
    (h : IsMinimalOptimum n A) (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A)
    (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    ((edgesWithin A S).card : ℤ) - (S.card : ℤ) + 1 ≤ ∑ p ∈ S, ((unitDegree A p : ℤ) - 3) :=
  h.isNormalForm.sub_patch_count_cyclomatic S hne hSC hST
end Erdos99Lean
end

section -- Erdos99Lean.HingePM
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem cutVel_inner_unit_pm {A H : Finset R2d} {u c : R2d}
    (hpm : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u ∨ p - q = -u)
    (hc : inner ℝ u c = 0) :
    ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → inner ℝ (p - q) (cutVel H c p - cutVel H c q) = 0 := by
  have hc' : ∀ w : R2d, (w = u ∨ w = -u) → inner ℝ w c = 0 := by
    rintro w (rfl | rfl)
    · exact hc
    · rw [inner_neg_left, hc, neg_zero]
  intro p hp q hq hpq
  by_cases hpH : p ∈ H <;> by_cases hqH : q ∈ H
  · rw [cutVel_of_mem hpH, cutVel_of_mem hqH, sub_self, inner_zero_right]
  · rw [cutVel_of_mem hpH, cutVel_of_not_mem hqH, sub_zero]
    exact hc' _ (hpm p hpH q hq hqH hpq)
  · have h := hc' _ (hpm q hqH p hp hpH (by rw [dist_comm]; exact hpq))
    have e : p - q = -(q - p) := (neg_sub q p).symm
    rw [cutVel_of_not_mem hpH, cutVel_of_mem hqH, zero_sub, inner_neg_right, e, inner_neg_left, h,
      neg_zero, neg_zero]
  · rw [cutVel_of_not_mem hpH, cutVel_of_not_mem hqH, sub_self, inner_zero_right]
theorem exists_rung_ne_pm {A H : Finset R2d} {u : R2d}
    (hpm : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u ∨ p - q = -u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) : u ≠ 0 := by
  obtain ⟨p, hp, q, hq, hqH, hpq⟩ := hrung
  intro h0
  have hpq0 : p - q = 0 := by
    rcases hpm p hp q hq hqH hpq with h | h
    · rw [h, h0]
    · rw [h, h0, neg_zero]
  rw [sub_eq_zero] at hpq0
  rw [hpq0, dist_self] at hpq
  exact zero_ne_one hpq
theorem cutVel_diam_of_neg {A H : Finset R2d} {c : R2d}
    (hall : ∀ t ∈ H, ∀ t' ∈ A, t' ∉ H → dist t t' = Metric.diam (A : Set R2d) →
      inner ℝ (t - t') c < 0) :
    ∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set R2d) →
      cutVel H c x = cutVel H c y ∨ inner ℝ (x - y) (cutVel H c x - cutVel H c y) < 0 := by
  intro x hx y hy hxy
  by_cases hxH : x ∈ H <;> by_cases hyH : y ∈ H
  · left
    rw [cutVel_of_mem hxH, cutVel_of_mem hyH]
  · right
    rw [cutVel_of_mem hxH, cutVel_of_not_mem hyH, sub_zero]
    exact hall x hxH y hy hyH hxy
  · right
    have h := hall y hyH x hx hxH (by rw [dist_comm]; exact hxy)
    rw [cutVel_of_not_mem hxH, cutVel_of_mem hyH, zero_sub, inner_neg_right, ← neg_sub y x,
      inner_neg_left, neg_neg]
    exact h
  · left
    rw [cutVel_of_not_mem hxH, cutVel_of_not_mem hyH]
theorem hpm_of_hcut {A H : Finset R2d} {u : R2d}
    (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u) :
    ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u ∨ p - q = -u :=
  fun p hp q hq hqH hpq => Or.inl (hcut p hp q hq hqH hpq)
theorem IsNormalForm.exists_diam_cross_pm {A H : Finset R2d} (hA : IsNormalForm A) (hHA : H ⊆ A)
    {u : R2d} (hpm : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u ∨ p - q = -u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) :
    ∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set R2d) := by
  by_contra hno
  push Not at hno
  have hu0 := exists_rung_ne_pm hpm hrung
  obtain ⟨p, hp, q, hq, hqH, hpq⟩ := hrung
  have hunit : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 →
      0 ≤ inner ℝ (x - y) (cutVel H (rot90 u) x - cutVel H (rot90 u) y) :=
    fun x hx y hy hxy => (cutVel_inner_unit_pm hpm (inner_rot90_self u) x hx y hy hxy).ge
  have hdiam : ∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set R2d) →
      cutVel H (rot90 u) x = cutVel H (rot90 u) y := by
    intro x hx y hy hxy
    by_cases hxH : x ∈ H <;> by_cases hyH : y ∈ H
    · rw [cutVel_of_mem hxH, cutVel_of_mem hyH]
    · exact (hno x hxH y hy hyH hxy).elim
    · exact (hno y hyH x hx hxH (by rw [dist_comm]; exact hxy)).elim
    · rw [cutVel_of_not_mem hxH, cutVel_of_not_mem hyH]
  have key := hA (cutVel H (rot90 u)) hunit hdiam p (hHA hp) q hq hpq
  rw [cutVel_of_mem hp, cutVel_of_not_mem hqH] at key
  exact rot90_ne_zero hu0 key
theorem IsMinimalOptimum.hinge_pm_core {n : ℕ} {A : Finset R2d} (hA : IsMinimalOptimum n A)
    {H : Finset R2d} (hHA : H ⊆ A) {u : R2d}
    (hpm : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u ∨ p - q = -u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) (σ : ℝ) (hσ : σ ≠ 0) :
    ¬ ∀ t ∈ H, ∀ t' ∈ A, t' ∉ H → dist t t' = Metric.diam (A : Set R2d) →
        σ * inner ℝ (t - t') (rot90 u) < 0 := by
  intro hall
  obtain ⟨hT, hU⟩ := (isMinimalOptimum_iff_factory n A).1 hA
  have hu0 := exists_rung_ne_pm hpm hrung
  obtain ⟨p, hp, q, hq, hqH, hpq⟩ := hrung
  have hcu : inner ℝ u (σ • rot90 u) = 0 := by
    rw [inner_smul_right, inner_rot90_self, mul_zero]
  have hunit : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 →
      0 ≤ inner ℝ (x - y) (cutVel H (σ • rot90 u) x - cutVel H (σ • rot90 u) y) :=
    fun x hx y hy hxy => (cutVel_inner_unit_pm hpm hcu x hx y hy hxy).ge
  have hneg : ∀ t ∈ H, ∀ t' ∈ A, t' ∉ H → dist t t' = Metric.diam (A : Set R2d) →
      inner ℝ (t - t') (σ • rot90 u) < 0 := by
    intro t ht t' ht' ht'H hd
    rw [inner_smul_right]
    exact hall t ht t' ht' ht'H hd
  have key := E99.ContactMinimal.perturbation_of_unit_min hT hU (cutVel H (σ • rot90 u)) hunit
    (cutVel_diam_of_neg hneg) p (hHA hp) q hq hpq
  rw [cutVel_of_mem hp, cutVel_of_not_mem hqH] at key
  exact smul_ne_zero hσ (rot90_ne_zero hu0) key
theorem IsMinimalOptimum.hinge_pm {n : ℕ} {A : Finset R2d} (hA : IsMinimalOptimum n A)
    {H : Finset R2d} (hHA : H ⊆ A) {u : R2d}
    (hpm : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u ∨ p - q = -u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) :
    (∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set R2d) ∧
        0 ≤ inner ℝ (t - t') (rot90 u)) ∧
    (∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set R2d) ∧
        inner ℝ (t - t') (rot90 u) ≤ 0) := by
  constructor
  · by_contra hno
    push Not at hno
    apply hA.hinge_pm_core hHA hpm hrung 1 one_ne_zero
    intro t ht t' ht' ht'H hd
    rw [one_mul]
    exact hno t ht t' ht' ht'H hd
  · by_contra hno
    push Not at hno
    apply hA.hinge_pm_core hHA hpm hrung (-1) (by norm_num)
    intro t ht t' ht' ht'H hd
    have h := hno t ht t' ht' ht'H hd
    linarith
theorem IsLexMinimalOptimum.hinge_pm {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A)
    {H : Finset R2d} (hHA : H ⊆ A) {u : R2d}
    (hpm : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u ∨ p - q = -u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) :
    (∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set R2d) ∧
        0 ≤ inner ℝ (t - t') (rot90 u)) ∧
    (∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set R2d) ∧
        inner ℝ (t - t') (rot90 u) ≤ 0) :=
  hA.1.hinge_pm hHA hpm hrung
theorem IsMinimalOptimum.hinge_cone_pm {n : ℕ} {A : Finset R2d} (hA : IsMinimalOptimum n A)
    {H : Finset R2d} (hHA : H ⊆ A) {u : R2d}
    (hpm : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u ∨ p - q = -u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) :
    ∃ t1 ∈ H, ∃ t1' ∈ A, t1' ∉ H ∧ dist t1 t1' = Metric.diam (A : Set R2d) ∧
    ∃ t2 ∈ H, ∃ t2' ∈ A, t2' ∉ H ∧ dist t2 t2' = Metric.diam (A : Set R2d) ∧
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a • (t1 - t1') + b • (t2 - t2') ≠ 0 ∧
      ∃ c : ℝ, a • (t1 - t1') + b • (t2 - t2') = c • u :=
  cone_of_two_sides hHA (exists_rung_ne_pm hpm hrung)
    (lt_of_lt_of_le one_pos (one_le_diam A hA.1.2.1)) (hA.hinge_pm hHA hpm hrung).1
    (hA.hinge_pm hHA hpm hrung).2
theorem IsLexMinimalOptimum.hinge_cone_pm {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A)
    {H : Finset R2d} (hHA : H ⊆ A) {u : R2d}
    (hpm : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u ∨ p - q = -u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) :
    ∃ t1 ∈ H, ∃ t1' ∈ A, t1' ∉ H ∧ dist t1 t1' = Metric.diam (A : Set R2d) ∧
    ∃ t2 ∈ H, ∃ t2' ∈ A, t2' ∉ H ∧ dist t2 t2' = Metric.diam (A : Set R2d) ∧
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a • (t1 - t1') + b • (t2 - t2') ≠ 0 ∧
      ∃ c : ℝ, a • (t1 - t1') + b • (t2 - t2') = c • u :=
  hA.1.hinge_cone_pm hHA hpm hrung
noncomputable def rotAngle (θ : ℝ) (e : R2d) : R2d :=
  WithLp.toLp 2 ![Real.cos θ * e 0 - Real.sin θ * e 1, Real.sin θ * e 0 + Real.cos θ * e 1]
theorem rotAngle_apply_zero (θ : ℝ) (e : R2d) :
    rotAngle θ e 0 = Real.cos θ * e 0 - Real.sin θ * e 1 := by simp [rotAngle]
theorem rotAngle_apply_one (θ : ℝ) (e : R2d) :
    rotAngle θ e 1 = Real.sin θ * e 0 + Real.cos θ * e 1 := by simp [rotAngle]
theorem norm_sq_coord (x : R2d) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, E99.Skeleton.inner_eq_coord]
  ring
theorem norm_rotAngle (θ : ℝ) (e : R2d) : ‖rotAngle θ e‖ = ‖e‖ := by
  have h : ‖rotAngle θ e‖ ^ 2 = ‖e‖ ^ 2 := by
    rw [norm_sq_coord, norm_sq_coord, rotAngle_apply_zero, rotAngle_apply_one]
    linear_combination (e 0 ^ 2 + e 1 ^ 2) * Real.cos_sq_add_sin_sq θ
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
theorem dist_rotAngle_le (θ : ℝ) {e : R2d} (he : ‖e‖ = 1) : dist (rotAngle θ e) e ≤ |θ| := by
  have he2 : e 0 ^ 2 + e 1 ^ 2 = 1 := by rw [← norm_sq_coord, he]; norm_num
  have hc := Real.one_sub_sq_div_two_le_cos (x := θ)
  have h : dist (rotAngle θ e) e ^ 2 ≤ θ ^ 2 := by
    rw [dist_eq_norm, norm_sq_coord]
    have s0 : (rotAngle θ e - e) 0 = rotAngle θ e 0 - e 0 := rfl
    have s1 : (rotAngle θ e - e) 1 = rotAngle θ e 1 - e 1 := rfl
    rw [s0, s1, rotAngle_apply_zero, rotAngle_apply_one]
    have : (Real.cos θ * e 0 - Real.sin θ * e 1 - e 0) ^ 2 +
        (Real.sin θ * e 0 + Real.cos θ * e 1 - e 1) ^ 2 = 2 - 2 * Real.cos θ := by
      linear_combination (e 0 ^ 2 + e 1 ^ 2) * Real.cos_sq_add_sin_sq θ +
        2 * (1 - Real.cos θ) * he2
    rw [this]
    linarith
  rw [← sq_abs θ] at h
  exact (pow_le_pow_iff_left₀ dist_nonneg (abs_nonneg θ) two_ne_zero).1 h
theorem cutMove_unit_of_norm {A H : Finset R2d} {u w : R2d}
    (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u) (hw : ‖w‖ = ‖u‖) :
    ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 →
      dist (cutMove H (w - u) p) (cutMove H (w - u) q) = 1 := by
  intro p hp q hq hpq
  rcases dist_cutMove_cases H (w - u) p q with ⟨hpH, hqH, h⟩ | ⟨hpH, hqH, h⟩ | ⟨_, h⟩
  · have e := hcut p hpH q hq hqH hpq
    have hw' : p - q + (w - u) = w := by rw [e]; abel
    rw [h, hw', hw, ← e, ← dist_eq_norm]
    exact hpq
  · have hqp : dist q p = 1 := by rw [dist_comm]; exact hpq
    have e := hcut q hqH p hp hpH hqp
    have hw' : q - p + (w - u) = w := by rw [e]; abel
    rw [h, hw', hw, ← e, ← dist_eq_norm]
    exact hqp
  · rw [h]
    exact hpq
theorem unit_kept_all_theta {A H : Finset R2d} {u : R2d}
    (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u) (θ : ℝ) :
    ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 →
      dist (cutMove H (rotAngle θ u - u) p) (cutMove H (rotAngle θ u - u) q) = 1 :=
  cutMove_unit_of_norm hcut (norm_rotAngle θ u)
theorem lemma2_one_cut {A H : Finset R2d} (hA : Erdos99.HasMinDist1 A) (hHA : H ⊆ A) {u : R2d}
    (hu : ‖u‖ = 1) (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u) :
    (∀ θ : ℝ, ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 →
      dist (cutMove H (rotAngle θ u - u) p) (cutMove H (rotAngle θ u - u) q) = 1) ∧
    ∃ θ₀ > 0, ∀ θ : ℝ, |θ| < θ₀ →
      (A.image (cutMove H (rotAngle θ u - u))).card = A.card ∧
      (∀ p ∈ A, ∀ q ∈ A,
        dist (cutMove H (rotAngle θ u - u) p) (cutMove H (rotAngle θ u - u) q) = 1 ↔
          dist p q = 1) ∧
      Erdos99.HasMinDist1 (A.image (cutMove H (rotAngle θ u - u))) ∧
      (∀ p ∈ A, ∀ q ∈ A, dist p q < Metric.diam (A : Set R2d) →
        dist (cutMove H (rotAngle θ u - u) p) (cutMove H (rotAngle θ u - u) q) <
          Metric.diam (A : Set R2d)) := by
  refine ⟨fun θ => unit_kept_all_theta hcut θ, ?_⟩
  obtain ⟨δ, hδ, h⟩ := exists_flex hHA (fun p hp q hq hne => hA.1 p hp q hq hne) hcut
  refine ⟨δ, hδ, fun θ hθ => ?_⟩
  obtain ⟨hinj, hsep', hiff, hlt, -⟩ :=
    h (rotAngle θ u) (by rw [norm_rotAngle, hu]) (lt_of_le_of_lt (dist_rotAngle_le θ hu) hθ)
  refine ⟨Finset.card_image_of_injOn hinj, hiff, ⟨?_, ?_⟩, hlt⟩
  · intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    exact hsep' p hp q hq (fun hpq => hxy (by rw [hpq]))
  · obtain ⟨p, hp, q, hq, hpq⟩ := hA.2
    exact ⟨_, Finset.mem_image_of_mem _ hp, _, Finset.mem_image_of_mem _ hq, (hiff p hp q hq).2 hpq⟩
end Erdos99Lean
end

section -- E99Hoop.Dens.Rim
open MeasureTheory Metric Set Filter Topology
namespace E99Hoop.Dens
universe u
structure IsRim (G G' : Set Pl) (σ : Measure Pl) (n : Pl → Pl) (c₀ : ℝ) : Prop where
  isOpen : IsOpen G
  isOpen' : IsOpen G'
  sub : G ⊆ G'
  null : volume (G' ∩ frontier G) = 0
  conc : σ (G' ∩ frontier G)ᶜ = 0
  meas : Measurable n
  norm : ∀ᵐ x ∂σ, ‖n x‖ = 1
  low : ∀ p ∈ G' ∩ frontier G, ∀ ρ, 0 < ρ → closedBall p ρ ⊆ G' → c₀ * ρ ≤ σ.real (closedBall p ρ)
  green : ∀ φ v, IsTest G' φ → ∫ z in G, fderiv ℝ φ z v = ∫ z, φ z * inner ℝ v (n z) ∂σ
def withOut {ι : Type u} (G G' : Set Pl) (E : ι → Set Pl) : Option ι → Set Pl
  | none => G' \ closure G
  | some i => E i
lemma ae_eq_zero_of_tests {G : Set Pl} {μ : Measure Pl} [IsFiniteMeasure μ] (hG : IsOpen G) {h : Pl → Pl} (hh : Integrable h μ)
    (h1 : ∀ φ : Pl → ℝ, IsTest G φ → ∀ v : Pl, ∫ z, φ z * inner ℝ v (h z) ∂μ = 0) : ∀ᵐ x ∂μ, x ∈ G → h x = 0 := by
  refine IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hG (hh.locallyIntegrable.locallyIntegrableOn _) ?_
  intro φ hφs hφc hφG
  have hφ : IsTest G φ := ⟨hφs.of_le (by exact_mod_cast le_top), hφc, hφG⟩
  obtain ⟨M, hM⟩ := hφ.compact.exists_bound_of_continuous hφ.cont
  have hi : Integrable (fun z => φ z • h z) μ := hh.bdd_smul M hφ.cont.aestronglyMeasurable (ae_of_all _ hM)
  refine ext_inner_left ℝ fun v => ?_
  rw [inner_zero_right, ← integral_inner hi v, ← h1 φ hφ v]
  exact integral_congr_ae (ae_of_all _ fun z => real_inner_smul_right _ _ _)
section
variable {ι : Type u} {G G' : Set Pl} {m σ : Measure Pl} {E : ι → Set Pl} {n : Pl → Pl} {c₀ C : ℝ}
lemma frontier_eq (hG : IsOpen G) : frontier G = closure G \ G := hG.frontier_eq
lemma withOut_isPartition (hR : IsRim G G' σ n c₀) (hE : IsPartition G E) : IsPartition G' (withOut G G' E) where
  meas := by
    rintro (_ | i)
    · exact hR.isOpen'.measurableSet.diff isClosed_closure.measurableSet
    · exact hE.meas i
  disj := by
    have h1 : ∀ i, Disjoint (G' \ closure G) (E i) := fun i =>
      Set.disjoint_left.2 fun z hz hzi => hz.2 (subset_closure (hE.sub i hzi))
    rintro (_ | i) (_ | j) hij
    · exact absurd rfl hij
    · exact h1 j
    · exact (h1 i).symm
    · exact hE.disj fun h => hij (h ▸ rfl)
  sub := by
    rintro (_ | i)
    · exact sdiff_subset
    · exact (hE.sub i).trans hR.sub
  cover := by
    refine measure_mono_null ?_ (measure_union_null hE.cover hR.null)
    rintro z ⟨hz, hz2⟩
    simp only [mem_iUnion, not_exists] at hz2
    by_cases hzG : z ∈ G
    · refine Or.inl ⟨hzG, fun h => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hz2 (some i) hi
    · refine Or.inr ⟨hz, ?_⟩
      rw [frontier_eq hR.isOpen]
      exact ⟨by_contra fun h => hz2 none ⟨hz, h⟩, hzG⟩
lemma withOut_isoFour [IsFiniteMeasure m] [IsFiniteMeasure σ] (hc₀ : 0 < c₀) (hR : IsRim G G' σ n c₀) (hiso : Iso G m E C)
    (hC : 0 ≤ C) : IsoFour G' (m.restrict G + σ) (withOut G G' E) (C + Real.pi / c₀ ^ 2) := by
  have hpi := Real.pi_pos
  intro x r hr hG'
  set M := (m.restrict G + σ).real (closedBall x (4 * r)) with hM
  have hMadd : M = (m.restrict G).real (closedBall x (4 * r)) + σ.real (closedBall x (4 * r)) := measureReal_add_apply
  have hm0 : 0 ≤ (m.restrict G).real (closedBall x (4 * r)) := measureReal_nonneg
  have hs0 : 0 ≤ σ.real (closedBall x (4 * r)) := measureReal_nonneg
  have hsub : closedBall x (2 * r) ⊆ closedBall x (4 * r) := closedBall_subset_closedBall (by linarith)
  have hk : 0 ≤ Real.pi / c₀ ^ 2 := by positivity
  by_cases hmeet : (closedBall x (2 * r) ∩ frontier G).Nonempty
  · obtain ⟨p, hp, hpf⟩ := hmeet
    refine ⟨none, ?_⟩
    have h1 : closedBall p (2 * r) ⊆ closedBall x (4 * r) :=
      closedBall_subset_closedBall' (by have := mem_closedBall.1 hp; linarith)
    have h2 := (hR.low p ⟨hG' (hsub hp), hpf⟩ (2 * r) (by linarith) (h1.trans hG')).trans (measureReal_mono h1)
    have h3 : c₀ * r ≤ M := by nlinarith [mul_pos hc₀ hr]
    have h4 : volume.real (ball x r \ withOut G G' E none) ≤ Real.pi * r ^ 2 := by
      rw [← volume_real_ball x hr.le]
      exact measureReal_mono sdiff_subset measure_ball_lt_top.ne
    refine h4.trans ?_
    have h5 : (c₀ * r) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
    have h6 : Real.pi * r ^ 2 = Real.pi / c₀ ^ 2 * (c₀ * r) ^ 2 := by field_simp
    rw [h6, add_mul]
    have := mul_le_mul_of_nonneg_left h5 hk
    have h7 : 0 ≤ C * M ^ 2 := by positivity
    linarith
  · have hdis : ∀ z ∈ closedBall x (2 * r), z ∉ frontier G := fun z hz hzf => hmeet ⟨z, hz, hzf⟩
    have hconn : IsPreconnected (closedBall x (2 * r)) := (convex_closedBall x _).isPreconnected
    by_cases hin : (closedBall x (2 * r) ∩ G).Nonempty
    · have hsubG : closedBall x (2 * r) ⊆ G := by
        by_contra hnot
        obtain ⟨z, hz, hzG⟩ := Set.not_subset.1 hnot
        have hcov : closedBall x (2 * r) ⊆ G ∪ (closure G)ᶜ := by
          intro w hw
          by_contra h1
          simp only [mem_union, not_or, mem_compl_iff, not_not] at h1
          refine hdis w hw ?_
          rw [frontier_eq hR.isOpen]
          exact ⟨h1.2, h1.1⟩
        obtain ⟨w, -, hw1, hw2⟩ := hconn G (closure G)ᶜ hR.isOpen isClosed_closure.isOpen_compl hcov hin
          ⟨z, hz, (hcov hz).resolve_left hzG⟩
        exact hw2 (subset_closure hw1)
      obtain ⟨i, hi⟩ := hiso x r hr hsubG
      refine ⟨some i, hi.trans ?_⟩
      have h1 : m.real (closedBall x (2 * r)) ≤ M := by
        have h2 : m.real (closedBall x (2 * r)) = (m.restrict G).real (closedBall x (2 * r)) := by
          rw [measureReal_restrict_apply isClosed_closedBall.measurableSet, inter_eq_self_of_subset_left hsubG]
        rw [h2, hMadd]
        have := measureReal_mono (μ := m.restrict G) hsub
        linarith
      have h3 := pow_le_pow_left₀ measureReal_nonneg h1 2
      have h4 : 0 ≤ Real.pi / c₀ ^ 2 * M ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h3 hC]
    · refine ⟨none, ?_⟩
      have h1 : ball x r \ withOut G G' E none = ∅ := by
        refine sdiff_eq_empty.2 fun z hz => ?_
        have hz2 : z ∈ closedBall x (2 * r) := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hz
        refine ⟨hG' (hsub hz2), fun hcl => hdis z hz2 ?_⟩
        rw [frontier_eq hR.isOpen]
        exact ⟨hcl, fun hzG => hin ⟨z, hz2, hzG⟩⟩
      rw [h1, measureReal_empty]
      positivity
end
structure TraceAt {ι : Type u} (G : Set Pl) (μ : Measure Pl) (E : ι → Set Pl) (g : ι → Pl → Pl) (x ν : Pl) (i : ι) : Prop where
  dens : g i x = ν
  other : ∀ l, l ≠ i → g l x = 0
  flat : FlatAt μ x ν
  half : FillsHalf (E i) x (-ν)
  fills : Tendsto (fun r : ℝ => volume.real ((G ∩ ball x r) \ E i) / r ^ 2) (𝓝[>] 0) (𝓝 0)
structure RimStructure {ι : Type u} (G G' : Set Pl) (m σ : Measure Pl) (n : Pl → Pl) (E : ι → Set Pl) (C₁ : ℝ) (g : ι → Pl → Pl) :
    Prop where
  meas : ∀ i, Measurable (g i)
  int : ∀ i, Integrable (g i) (m.restrict G + σ)
  bound : ∀ᵐ x ∂(m.restrict G + σ), ∀ I : Finset ι, ∑ i ∈ I, ‖g i x‖ ≤ C₁
  pair : ∀ᵐ x ∂(m.restrict G), (∀ i, g i x = 0) ∨ ∃ i j, PairAt (m.restrict G) E g x i j
  trace : ∀ᵐ x ∂σ, ∃ i, TraceAt G (m.restrict G + σ) E g x (n x) i
  flux : ∀ i, ∀ P : Pl → Pl, ContDiff ℝ 1 P → HasCompactSupport P → tsupport P ⊆ G' →
    ∫ z in E i, divg P z = ∫ z, inner ℝ (P z) (g i z) ∂(m.restrict G) + ∫ z in {z | g i z = n z}, inner ℝ (P z) (n z) ∂σ
theorem rim_structure (C : ℝ) (hC : 0 ≤ C) {c₀ : ℝ} (hc₀ : 0 < c₀) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧
    ∀ {ι : Type u} [Countable ι] {G G' : Set Pl} {m σ : Measure Pl} [IsFiniteMeasure m] [IsFiniteMeasure σ] {n : Pl → Pl}
      {E : ι → Set Pl}, IsRim G G' σ n c₀ → IsPartition G E → Iso G m E C →
      ∃ g : ι → Pl → Pl, RimStructure G G' m σ n E C₁ g := by
  obtain ⟨C₂, hC₂, h2⟩ := iso_of_isoFour.{u} (C + Real.pi / c₀ ^ 2) (by have := Real.pi_pos; positivity)
  obtain ⟨C₁, hC₁, h3⟩ := pair_of_iso.{u} C₂ hC₂
  refine ⟨C₁, hC₁, ?_⟩
  intro ι _ G G' m σ _ _ n E hR hE hiso
  have hE' := withOut_isPartition hR hE
  obtain ⟨g', hg', hfl, hpair⟩ := h3 hR.isOpen' hE' (h2 hE' (withOut_isoFour hc₀ hR hiso hC))
  set μ := m.restrict G + σ with hμ
  have hGm := hR.isOpen.measurableSet
  have hfm : MeasurableSet (frontier G) := isClosed_frontier.measurableSet
  have hGf : ∀ z ∈ G, z ∉ frontier G := fun z hz h => by
    rw [frontier_eq hR.isOpen] at h
    exact h.2 hz
  have hσR : ∀ᵐ z ∂σ, z ∈ G' ∩ frontier G := by
    have := measure_eq_zero_iff_ae_notMem.1 hR.conc
    filter_upwards [this] with z hz using not_not.1 hz
  have hmG : ∀ᵐ z ∂(m.restrict G), z ∈ G := ae_restrict_mem hGm
  have hae : ∀ {p : Pl → Prop}, (∀ᵐ x ∂μ, p x) → (∀ᵐ x ∂(m.restrict G), p x) ∧ ∀ᵐ x ∂σ, p x := fun h => ae_add_measure_iff.1 h
  let N : Pl → Pl := (frontier G).indicator fun z => -n z
  have hNm : Measurable N := hR.meas.neg.indicator hfm
  have hNi : Integrable N μ := by
    refine (integrable_const (1 : ℝ)).mono' hNm.aestronglyMeasurable (ae_add_measure_iff.2 ⟨?_, ?_⟩)
    · filter_upwards [hmG] with z hz
      simp only [N, indicator_of_notMem (hGf z hz), norm_zero, zero_le_one]
    · filter_upwards [hσR, hR.norm] with z hz h1
      simp only [N, indicator_of_mem hz.2, norm_neg, h1, le_refl]
  have hout : ∀ᵐ x ∂μ, x ∈ G' → g' none x = N x := by
    have key : ∀ᵐ x ∂μ, x ∈ G' → g' none x - N x = 0 := by
      refine ae_eq_zero_of_tests hR.isOpen' ((hg'.int none).sub hNi) fun φ hφ v => ?_
      obtain ⟨M, hM⟩ := hφ.compact.exists_bound_of_continuous hφ.cont
      have hi1 : ∀ {f : Pl → Pl}, Integrable f μ → Integrable (fun z => φ z * inner ℝ v (f z)) μ := fun hf =>
        (hf.const_inner v).bdd_mul hφ.cont.aestronglyMeasurable (ae_of_all _ hM)
      simp only [inner_sub_right, mul_sub]
      rw [integral_sub (hi1 (hg'.int none)) (hi1 hNi), ← hg'.flux none φ v hφ]
      have e1 : ∫ z, φ z * inner ℝ v (N z) ∂μ = - ∫ z, φ z * inner ℝ v (n z) ∂σ := by
        have hi2 := hi1 hNi
        rw [hμ] at hi2 ⊢
        rw [integral_add_measure hi2.left_of_add_measure hi2.right_of_add_measure, ← integral_neg]
        have e2 : ∫ z, φ z * inner ℝ v (N z) ∂(m.restrict G) = 0 := by
          refine (integral_congr_ae ?_).trans (integral_zero _ _)
          filter_upwards [hmG] with z hz
          simp only [N, indicator_of_notMem (hGf z hz), inner_zero_right, mul_zero]
        rw [e2, zero_add]
        refine integral_congr_ae ?_
        filter_upwards [hσR] with z hz
        simp only [N, indicator_of_mem hz.2, inner_neg_right, mul_neg]
      have e3 : ∫ z in withOut G G' E none, fderiv ℝ φ z v = - ∫ z in G, fderiv ℝ φ z v := by
        have hi := hφ.integrable_fderiv_apply v
        have e4 := integral_add_compl hGm hi
        rw [integral_fderiv_eq_zero hφ v] at e4
        have e5 : ∫ z in Gᶜ, fderiv ℝ φ z v = ∫ z in withOut G G' E none, fderiv ℝ φ z v := by
          rw [← integral_indicator hGm.compl, ← integral_indicator (hE'.meas none)]
          refine integral_congr_ae ?_
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 hR.null] with z hz
          by_cases h5 : z ∈ G' \ closure G
          · rw [indicator_of_mem (show z ∈ Gᶜ from fun h => h5.2 (subset_closure h)), indicator_of_mem (show z ∈ withOut G G' E none from h5)]
          · rw [indicator_of_notMem (show z ∉ withOut G G' E none from h5)]
            by_cases h6 : z ∈ G'
            · have h7 : z ∈ G := by
                by_contra h8
                refine hz ⟨h6, ?_⟩
                rw [frontier_eq hR.isOpen]
                exact ⟨by_contra fun h9 => h5 ⟨h6, h9⟩, h8⟩
              rw [indicator_of_notMem (show z ∉ Gᶜ from fun h => h h7)]
            · rw [indicator_of_mem (show z ∈ Gᶜ from fun h => h6 (hR.sub h)), hφ.fderiv_eq_zero h6]
              rfl
        rw [e5] at e4
        linarith
      rw [e1, e3, hR.green φ v hφ]
      ring
    filter_upwards [key] with x hx hxG using sub_eq_zero.1 (hx hxG)
  let g : ι → Pl → Pl := fun i => g' (some i)
  have hbound : ∀ᵐ x ∂μ, ∀ I : Finset ι, ∑ i ∈ I, ‖g i x‖ ≤ C₁ := by
    filter_upwards [hg'.bound] with x hx I
    have h1 := hx (I.map Function.Embedding.some)
    rw [Finset.sum_map] at h1
    exact h1.trans (mul_le_of_le_one_right hC₁ (ind_le_one _ _))
  have hin : ∀ᵐ x ∂(m.restrict G), (∀ i, g i x = 0) ∨ ∃ i j, PairAt (m.restrict G) E g x i j := by
    filter_upwards [hmG, (hae hpair).1, (hae hout).1] with x hx h1 h2
    have h3 : g' none x = 0 := by
      rw [h2 (hR.sub hx)]
      exact indicator_of_notMem (hGf x hx) _
    rcases h1 (hR.sub hx) with h4 | ⟨k, l, h4⟩
    · exact Or.inl fun i => h4 (some i)
    right
    have hl0 : g' l x ≠ 0 := by
      rw [h4.opp]
      exact neg_ne_zero.2 h4.ne_zero
    obtain ⟨i, rfl⟩ : ∃ i, k = some i := by
      cases k with
      | none => exact absurd h3 h4.ne_zero
      | some i => exact ⟨i, rfl⟩
    obtain ⟨j, rfl⟩ : ∃ j, l = some j := by
      cases l with
      | none => exact absurd h3 hl0
      | some j => exact ⟨j, rfl⟩
    obtain ⟨ε, hε, hεG⟩ := Metric.isOpen_iff.1 hR.isOpen x hx
    have hσ0 : ∀ S ⊆ ball x ε, σ S = 0 := fun S hS =>
      measure_mono_null (fun z hz => show z ∈ (G' ∩ frontier G)ᶜ from fun h => hGf z (hεG (hS hz)) h.2) hR.conc
    have hsame : ∀ S ⊆ ball x ε, μ.real S = (m.restrict G).real S := fun S hS => by
      rw [hμ, measureReal_def, Measure.add_apply, hσ0 S hS, add_zero, measureReal_def]
    have hball : ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall x r ⊆ ball x ε :=
      ev_iff.2 ⟨ε / 2, by positivity, fun r _ h => closedBall_subset_ball (by linarith)⟩
    refine ⟨i, j, fun h => h4.ne (h ▸ rfl), h4.ne_zero, h4.opp, fun a h5 h6 => h4.other _ (fun h => h5 (Option.some.inj h))
      (fun h => h6 (Option.some.inj h)), ⟨?_, fun h hh => ?_⟩, h4.fills_left, h4.fills_right⟩
    · refine h4.flat.dens.congr' ?_
      filter_upwards [hball] with r hr
      rw [hsame _ hr]
    · refine (h4.flat.off h hh).congr' ?_
      filter_upwards [hball] with r hr
      rw [hsame _ ((sep_subset _ _).trans hr)]
  have hrim : ∀ᵐ x ∂σ, ∃ i, TraceAt G μ E g x (n x) i := by
    filter_upwards [hσR, hR.norm, (hae hpair).2, (hae hout).2] with x hx hn h1 h2
    have h3 : g' none x = -n x := by
      rw [h2 hx.1]
      exact indicator_of_mem hx.2 _
    have hn0 : n x ≠ 0 := norm_pos_iff.1 (by rw [hn]; exact one_pos)
    have h30 : g' none x ≠ 0 := by
      rw [h3]
      exact neg_ne_zero.2 hn0
    have hpr : ∃ i : ι, g' (some i) x = n x ∧ (∀ l : ι, l ≠ i → g' (some l) x = 0) ∧ FlatAt μ x (n x) ∧ FillsHalf (E i) x (-n x) ∧
        FillsHalf (G' \ closure G) x (n x) := by
      have hflat : FlatAt μ x (-n x) → FlatAt μ x (n x) := by
        intro h
        refine ⟨by simpa using h.dens, fun k hk => ?_⟩
        have := h.off k hk
        simpa only [norm_neg, smul_neg, inner_neg_right, abs_neg] using this
      rcases h1 hx.1 with h4 | ⟨k, l, h4⟩
      · exact absurd (h4 none) h30
      cases k with
      | none =>
        cases l with
        | none => exact absurd rfl h4.ne
        | some i =>
          have h5 := h4.opp
          rw [h3, neg_neg] at h5
          have h6 := h4.fills_left
          have h7 := h4.fills_right
          have h8 := h4.flat
          rw [h3] at h7 h8
          rw [h3, neg_neg] at h6
          exact ⟨i, h5, fun a ha => h4.other _ (by simp) (fun h => ha (Option.some.inj h)), hflat h8, h7, h6⟩
      | some i =>
        cases l with
        | none =>
          have h5 : g' (some i) x = n x := by
            have := h4.opp
            rw [h3] at this
            exact (neg_injective this).symm
          have h6 := h4.fills_left
          have h7 := h4.fills_right
          have h8 := h4.flat
          rw [h5] at h6 h7 h8
          exact ⟨i, h5, fun a ha => h4.other _ (fun h => ha (Option.some.inj h)) (by simp), h8, h6, h7⟩
        | some j => exact absurd (h4.other none (by simp) (by simp)) h30
    obtain ⟨i, a1, a2, a3, a4, a5⟩ := hpr
    refine ⟨i, a1, a2, a3, a4, ?_⟩
    obtain ⟨τ, hτ⟩ := exists_frame hn
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [self_mem_nhdsWithin, fillsHalf_iff.1 a4 (ε / 4) (by positivity), fillsHalf_iff.1 a5 (ε / 4) (by positivity)]
      with r hr b1 b2
    have hr : 0 < r := hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
    have hsub : (G ∩ ball x r) \ E i ⊆ (({z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) (-n x)} \ E i) ∪
        ({z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) (n x)} \ (G' \ closure G))) ∪
        {z | z ∈ ball x r ∧ |inner ℝ (z - x) (n x)| ≤ 0} := by
      rintro z ⟨⟨hzG, hzb⟩, hzE⟩
      rcases lt_trichotomy (inner ℝ (z - x) (n x)) 0 with h | h | h
      · exact Or.inl (Or.inl ⟨⟨hzb, by rw [inner_neg_right]; linarith⟩, hzE⟩)
      · exact Or.inr ⟨hzb, by rw [h, abs_zero]⟩
      · exact Or.inl (Or.inr ⟨⟨hzb, h⟩, fun h' => h'.2 (subset_closure hzG)⟩)
    have hfin : volume ((({z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) (-n x)} \ E i) ∪
        ({z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) (n x)} \ (G' \ closure G))) ∪
        {z | z ∈ ball x r ∧ |inner ℝ (z - x) (n x)| ≤ 0}) ≠ ⊤ :=
      ((measure_mono (union_subset (union_subset (fun z (hz : z ∈ {z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) (-n x)} \ E i) => hz.1.1) fun z (hz : z ∈ {z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) (n x)} \ (G' \ closure G)) => hz.1.1) fun z (hz : z ∈ {z | z ∈ ball x r ∧ |inner ℝ (z - x) (n x)| ≤ 0}) => hz.1)).trans_lt
        (measure_ball_lt_top (x := x) (r := r))).ne
    have c1 := measureReal_mono hsub hfin
    have c2 := measureReal_union_le (μ := (volume : Measure Pl)) (({z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) (-n x)} \ E i) ∪
        ({z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) (n x)} \ (G' \ closure G))) {z | z ∈ ball x r ∧ |inner ℝ (z - x) (n x)| ≤ 0}
    have c3 := measureReal_union_le (μ := (volume : Measure Pl)) ({z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) (-n x)} \ E i)
        ({z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) (n x)} \ (G' \ closure G))
    have c4 := hτ.strip_le x hr.le le_rfl
    rw [mul_zero] at c4
    have : 0 < ε * r ^ 2 := by positivity
    linarith
  refine ⟨g, fun i => hg'.meas _, fun i => hg'.int _, hbound, hin, hrim, fun i P hP hPc hPG => ?_⟩
  have hKm : MeasurableSet {z | g i z = n z} := measurableSet_eq_fun (hg'.meas _) hR.meas
  have hPi : Integrable (fun z => inner ℝ (P z) (g i z)) μ := by
    obtain ⟨M, hM⟩ := hPc.exists_bound_of_continuous hP.continuous
    refine ((hg'.int (some i)).norm.const_mul M).mono'
      (hP.continuous.aestronglyMeasurable.inner (hg'.meas (some i)).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _))
  have e1 := hfl (some i) P hP hPc hPG
  rw [hμ] at hPi
  have e2 : ∫ z, inner ℝ (P z) (g i z) ∂(m.restrict G + σ) =
      ∫ z, inner ℝ (P z) (g i z) ∂(m.restrict G) + ∫ z, inner ℝ (P z) (g i z) ∂σ :=
    integral_add_measure hPi.left_of_add_measure hPi.right_of_add_measure
  refine e1.trans (e2.trans ?_)
  congr 1
  rw [← integral_indicator hKm]
  refine integral_congr_ae ?_
  filter_upwards [hrim, hR.norm] with z hz hn
  obtain ⟨j, hj⟩ := hz
  by_cases hij : i = j
  · subst hij
    rw [indicator_of_mem (show z ∈ {z | g i z = n z} from hj.dens), hj.dens]
  · have h0 := hj.other i hij
    have hn0 : n z ≠ 0 := norm_pos_iff.1 (by rw [hn]; exact one_pos)
    rw [indicator_of_notMem (show z ∉ {z | g i z = n z} from fun h => hn0 ((show g i z = n z from h).symm.trans h0)), h0,
      inner_zero_right]
end E99Hoop.Dens
end
