import Mathlib
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.Delaunay
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.LowGaussian
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.Perturb
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.EulerArea
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepNearest
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepTrace
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepUnfoldGeom
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepUnfoldStar
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepUnfold
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepShellWt
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepShellsPack

/-!
  Multi-shell lattice unfolding lower bound (LB6, LB7, LB9) and steep-Gaussian
  Mellin integral lower bound on `[V, ∞)`.
  Follows EDGE-Public D1/paper.md sections LB6, LB7, and LB9.
-/

noncomputable section
namespace GeoSmoothMellin

open GeoCD Real MeasureTheory Set
open scoped BigOperators Classical
open GeoCD.VertexStar (D)

/-! ### 1. Cyclic face actions and iterated `mulZTri` equivariance -/

def posFace {n : ℕ} (x : Fin n → X) (i j k : Fin n) : Prop :=
  face x i j k ∧ 0 < D (x i) (x j) (x k)

def triFace {n : ℕ} (φ : ℤ × ℤ → Fin n) (t : ℤ × ℤ × Bool) : Fin n × Fin n × Fin n :=
  (φ (triVerts t).1, φ (triVerts t).2.1, φ (triVerts t).2.2)

def cycFace {n : ℕ} (T : Fin n × Fin n × Fin n) : Fin n × Fin n × Fin n :=
  (T.2.1, T.2.2, T.1)

lemma cycFace_iter_three {n : ℕ} (T : Fin n × Fin n × Fin n) :
    (cycFace^[3]) T = T := by
  rcases T with ⟨i, j, k⟩; rfl

lemma posFace_cycFace {n : ℕ} {x : Fin n → X} {T : Fin n × Fin n × Fin n}
    (h : posFace x T.1 T.2.1 T.2.2) :
    posFace x (cycFace T).1 (cycFace T).2.1 (cycFace T).2.2 :=
  ⟨h.1.cycle, by rw [← GeoCD.VertexStar.cyclic]; exact h.2⟩

lemma posFace_cycFace_iter {n : ℕ} {x : Fin n → X} (m : ℕ) {T : Fin n × Fin n × Fin n}
    (h : posFace x T.1 T.2.1 T.2.2) :
    posFace x ((cycFace^[m]) T).1 ((cycFace^[m]) T).2.1 ((cycFace^[m]) T).2.2 := by
  induction m with
  | zero => exact h
  | succ m ih => rw [Function.iterate_succ_apply']; exact posFace_cycFace ih

lemma posFace_distinct {n : ℕ} {x : Fin n → X} {q Q : ℝ} (hx : net q Q n x) (hQ : Q < H n)
    {i j k : Fin n} (h : face x i j k) : i ≠ j ∧ j ≠ k ∧ k ≠ i := by
  have hd := h.det_ne hx hQ
  refine ⟨fun e => hd ?_, fun e => hd ?_, fun e => hd ?_⟩
  · subst e; change D (x i) (x i) (x k) = 0; rw [GeoCD.VertexStar.flip]; simp [D, dotProduct, cross_apply, Fin.sum_univ_succ]; ring
  · subst e; change D (x i) (x j) (x j) = 0; simp [D, dotProduct, cross_apply, Fin.sum_univ_succ]; ring
  · subst e; change D (x k) (x j) (x k) = 0; simp [D, dotProduct, cross_apply, Fin.sum_univ_succ]; ring

lemma mulZ_iter_zero (r : ℕ) : (mulZ^[r]) (0, 0) = (0, 0) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih]; rfl

lemma mulZTri_false (a c : ℤ) : mulZTri (a, c, false) = (-c - 1, a + c + 1, true) := rfl
lemma mulZTri_true (a c : ℤ) : mulZTri (a, c, true) = (-c - 1, a + c, false) := rfl

lemma mulZTri_iter_bool (k : ℕ) (t : ℤ × ℤ × Bool) :
    ((mulZTri^[k]) t).2.2 = if k % 2 = 0 then t.2.2 else !t.2.2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hflip : ∀ u : ℤ × ℤ × Bool, (mulZTri u).2.2 = !u.2.2 := fun ⟨_, _, fl⟩ => by cases fl <;> rfl
    rw [hflip, ih]
    by_cases h : k % 2 = 0
    · simp only [h, ite_true, show (k + 1) % 2 ≠ 0 by omega, ite_false]
    · simp only [h, ite_false, show (k + 1) % 2 = 0 by omega, ite_true, Bool.not_not]

lemma rm_mod3 (fl : Bool) (m : Fin 3) : (((if fl then 0 else 3) + 4 * m.val) % 6) % 3 = m.val := by
  rcases m with ⟨mv, hm⟩
  interval_cases mv <;> cases fl <;> simp

lemma mulZTri_iter_six (t : ℤ × ℤ × Bool) : (mulZTri^[6]) t = t := by
  rcases t with ⟨a, c, up⟩; cases up
  · change mulZTri (mulZTri (mulZTri (mulZTri (mulZTri (mulZTri (a, c, false)))))) = (a, c, false)
    rw [mulZTri_false, mulZTri_true, mulZTri_false, mulZTri_true, mulZTri_false, mulZTri_true]
    exact Prod.ext (by ring) (Prod.ext (by ring) rfl)
  · change mulZTri (mulZTri (mulZTri (mulZTri (mulZTri (mulZTri (a, c, true)))))) = (a, c, true)
    rw [mulZTri_true, mulZTri_false, mulZTri_true, mulZTri_false, mulZTri_true, mulZTri_false]
    exact Prod.ext (by ring) (Prod.ext (by ring) rfl)

lemma mulZ_iter_mod6 (r : ℕ) (p : ℤ × ℤ) : (mulZ^[r % 6]) p = (mulZ^[r]) p := by
  have h : ∀ q : ℕ, (mulZ^[6 * q]) p = p := fun q => by
    induction q with
    | zero => rfl
    | succ q ih => rw [show 6 * (q + 1) = 6 + 6 * q by ring, Function.iterate_add_apply, ih, mulZ_iter_six]
  have hd := Nat.div_add_mod r 6
  conv_rhs => rw [← hd, add_comm, Function.iterate_add_apply, h]

lemma mulZTri_iter_mod6 (r : ℕ) (t : ℤ × ℤ × Bool) : (mulZTri^[r % 6]) t = (mulZTri^[r]) t := by
  have h : ∀ q : ℕ, (mulZTri^[6 * q]) t = t := fun q => by
    induction q with
    | zero => rfl
    | succ q ih => rw [show 6 * (q + 1) = 6 + 6 * q by ring, Function.iterate_add_apply, ih, mulZTri_iter_six]
  have hd := Nat.div_add_mod r 6
  conv_rhs => rw [← hd, add_comm, Function.iterate_add_apply, h]

lemma mulZ_iter_add_six_sub (r : Fin 6) (p : ℤ × ℤ) : (mulZ^[r.val]) ((mulZ^[6 - r.val]) p) = p := by
  rw [← Function.iterate_add_apply, show r.val + (6 - r.val) = 6 by omega, mulZ_iter_six]

lemma mulZTri_iter_add_six_sub (r : Fin 6) (t : ℤ × ℤ × Bool) : (mulZTri^[r.val]) ((mulZTri^[6 - r.val]) t) = t := by
  rw [← Function.iterate_add_apply, show r.val + (6 - r.val) = 6 by omega, mulZTri_iter_six]

lemma quadZ_mulZ_iter (r : ℕ) (w : ℤ × ℤ) : quadZ ((mulZ^[r]) w) = quadZ w := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', quadZ_mulZ, ih]

lemma segWt_mulZ_iter (r : ℕ) (w : ℤ × ℤ) (t : ℤ × ℤ × Bool) :
    segWt ((mulZ^[r]) w) ((mulZTri^[r]) t) = segWt w t := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', segWt_mulZ, ih]

lemma triQuadC_mulZ_iter {n : ℕ} (x : Fin n → X) (r : ℕ) (φ1 φ2 : ℤ × ℤ → Fin n)
    (t : ℤ × ℤ × Bool) (w : ℤ × ℤ)
    (h1 : φ2 ((mulZ^[r]) (triVerts t).1) = φ1 (triVerts t).1)
    (h2 : φ2 ((mulZ^[r]) (triVerts t).2.1) = φ1 (triVerts t).2.1)
    (h3 : φ2 ((mulZ^[r]) (triVerts t).2.2) = φ1 (triVerts t).2.2) :
    triQuadC x φ2 ((mulZTri^[r]) t) ((mulZ^[r]) w) = triQuadC x φ1 t w := by
  induction r generalizing φ2 with
  | zero =>
    unfold triQuadC; simp only [Function.iterate_zero_apply] at h1 h2 h3 ⊢; rw [h1, h2, h3]
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    let φm : ℤ × ℤ → Fin n := fun q => φ2 (mulZ q)
    have hstep := triQuadC_mulZ x φm φ2 ((mulZTri^[r]) t) ((mulZ^[r]) w) rfl rfl rfl
    rw [hstep]
    exact ih φm
      (by dsimp [φm]; rw [show mulZ ((mulZ^[r]) (triVerts t).1) = (mulZ^[r + 1]) (triVerts t).1 from
        (Function.iterate_succ_apply' mulZ r _).symm]; exact h1)
      (by dsimp [φm]; rw [show mulZ ((mulZ^[r]) (triVerts t).2.1) = (mulZ^[r + 1]) (triVerts t).2.1 from
        (Function.iterate_succ_apply' mulZ r _).symm]; exact h2)
      (by dsimp [φm]; rw [show mulZ ((mulZ^[r]) (triVerts t).2.2) = (mulZ^[r + 1]) (triVerts t).2.2 from
        (Function.iterate_succ_apply' mulZ r _).symm]; exact h3)

lemma tri_unit_step (t : ℤ × ℤ × Bool) :
    let u : ℤ × ℤ := if t.2.2 then (1, 0) else (-1, 0)
    (triVerts t).2.1 = (triVerts t).1 + u ∧ (triVerts t).2.2 = (triVerts t).1 + mulZ u := by
  rcases t with ⟨a, c, up⟩; cases up
  · simp only [triVerts, mulZ, Bool.false_eq_true, ite_false]
    exact ⟨Prod.ext (by simp only [Prod.fst_add]; omega) (by simp only [Prod.snd_add]; omega),
           Prod.ext (by simp only [Prod.fst_add]; omega) (by simp only [Prod.snd_add]; omega)⟩
  · simp only [triVerts, mulZ, ite_true]
    exact ⟨Prod.ext rfl (by simp only [Prod.snd_add]; omega),
           Prod.ext (by simp only [Prod.fst_add]; omega) rfl⟩

lemma triVerts_mulZTri_iter (r : ℕ) (t : ℤ × ℤ × Bool) :
    let v := triVerts t
    let w := triVerts ((mulZTri^[r]) t)
    (r % 3 = 0 → w = ((mulZ^[r]) v.1, (mulZ^[r]) v.2.1, (mulZ^[r]) v.2.2)) ∧
    (r % 3 = 1 → w = ((mulZ^[r]) v.2.1, (mulZ^[r]) v.2.2, (mulZ^[r]) v.1)) ∧
    (r % 3 = 2 → w = ((mulZ^[r]) v.2.2, (mulZ^[r]) v.1, (mulZ^[r]) v.2.1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hv := mulZTri_verts ((mulZTri^[r]) t)
    have hmod : (r + 1) % 3 = (r % 3 + 1) % 3 := by omega
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have h2 : r % 3 = 2 := by omega
      have hp := ih.2.2 h2
      rw [Function.iterate_succ_apply']
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        simp only [hv.1, hv.2.1, hv.2.2, hp, Function.iterate_succ_apply']
    · have h0 : r % 3 = 0 := by omega
      have hp := ih.1 h0
      rw [Function.iterate_succ_apply']
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        simp only [hv.1, hv.2.1, hv.2.2, hp, Function.iterate_succ_apply']
    · have h1 : r % 3 = 1 := by omega
      have hp := ih.2.1 h1
      rw [Function.iterate_succ_apply']
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        simp only [hv.1, hv.2.1, hv.2.2, hp, Function.iterate_succ_apply']

lemma triFace_mulZTri_iter {n : ℕ} (r : ℕ) (φ1 φ2 : ℤ × ℤ → Fin n) (t : ℤ × ℤ × Bool)
    (h1 : φ2 ((mulZ^[r]) (triVerts t).1) = φ1 (triVerts t).1)
    (h2 : φ2 ((mulZ^[r]) (triVerts t).2.1) = φ1 (triVerts t).2.1)
    (h3 : φ2 ((mulZ^[r]) (triVerts t).2.2) = φ1 (triVerts t).2.2) :
    triFace φ2 ((mulZTri^[r]) t) = (cycFace^[r % 3]) (triFace φ1 t) := by
  have hv := triVerts_mulZTri_iter r t
  have hr : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases hr with hm | hm | hm
  · rw [triFace, hv.1 hm, hm, h1, h2, h3]; rfl
  · rw [triFace, hv.2.1 hm, hm, h1, h2, h3]; rfl
  · rw [triFace, hv.2.2 hm, hm, h1, h2, h3]; rfl

lemma triVerts_inj_of_eq {t1 t2 : ℤ × ℤ × Bool} (h : triVerts t1 = triVerts t2) : t1 = t2 := by
  rcases t1 with ⟨a1, c1, u1⟩; rcases t2 with ⟨a2, c2, u2⟩
  cases u1 <;> cases u2 <;> simp only [triVerts, Bool.false_eq_true, ite_true, ite_false, Prod.mk.injEq] at h
  · rcases h with ⟨⟨h1, h2⟩, _, _⟩
    exact Prod.ext (by change a1 + 1 = a2 + 1 at h1; change a1 = a2; omega)
      (Prod.ext (by change c1 + 1 = c2 + 1 at h2; change c1 = c2; omega) rfl)
  · exfalso; rcases h with ⟨⟨h1, h2⟩, ⟨h3, h4⟩, _⟩; omega
  · exfalso; rcases h with ⟨⟨h1, h2⟩, ⟨h3, h4⟩, _⟩; omega
  · rcases h with ⟨⟨h1, h2⟩, _, _⟩; exact Prod.ext h1 (Prod.ext h2 rfl)

lemma tri_shift_of_verts {t1 t2 : ℤ × ℤ × Bool} (p : ℤ × ℤ)
    (h : triVerts t1 = ((triVerts t2).1 + p, (triVerts t2).2.1 + p, (triVerts t2).2.2 + p)) :
    t1 = shiftTri p t2 := by
  apply triVerts_inj_of_eq
  have hs := shiftTri_verts p t2
  exact h.trans (Prod.ext hs.1.symm (Prod.ext hs.2.1.symm hs.2.2.symm))

/-! ### 2. `touchSet`, order-3 rotation `rotPW`, and exact good-face identity -/

def touchSet (s : ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (hexBall (s + 1) ×ˢ shellSet s).filter
    (fun pw => 0 < segWt pw.2 (shiftTri (-pw.1) (0, 0, true)))

def rotPW (pw : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((mulZ^[2]) pw.1 + (1, 0), (mulZ^[2]) pw.2)

lemma tri_rot2_shift (p : ℤ × ℤ) :
    (mulZTri^[2]) (shiftTri (-p) (0, 0, true)) = shiftTri (-((mulZ^[2]) p + (1, 0))) (0, 0, true) := by
  apply tri_shift_of_verts
  have hv := (triVerts_mulZTri_iter 2 (shiftTri (-p) (0, 0, true))).2.2 (by decide)
  rw [hv]
  simp only [shiftTri, triVerts, ite_true, Function.iterate_succ_apply', Function.iterate_zero_apply, mulZ]
  exact Prod.ext (Prod.ext (by dsimp; omega) (by dsimp; omega))
    (Prod.ext (Prod.ext (by dsimp; omega) (by dsimp; omega))
              (Prod.ext (by dsimp; omega) (by dsimp; omega)))

lemma rotPW_segWt (pw : (ℤ × ℤ) × (ℤ × ℤ)) :
    segWt (rotPW pw).2 (shiftTri (-(rotPW pw).1) (0, 0, true)) =
      segWt pw.2 (shiftTri (-pw.1) (0, 0, true)) := by
  dsimp only [rotPW]; rw [← tri_rot2_shift]; exact segWt_mulZ_iter 2 pw.2 _

lemma rotPW_iter3 (pw : (ℤ × ℤ) × (ℤ × ℤ)) : rotPW (rotPW (rotPW pw)) = pw := by
  rcases pw with ⟨⟨p1, p2⟩, ⟨w1, w2⟩⟩
  simp only [rotPW, Function.iterate_succ_apply', Function.iterate_zero_apply, mulZ]
  exact Prod.ext (Prod.ext (by dsimp; omega) (by dsimp; omega))
    (Prod.ext (by dsimp; omega) (by dsimp; omega))

lemma rotPW_mem_touchSet {s : ℕ} {pw : (ℤ × ℤ) × (ℤ × ℤ)} (h : pw ∈ touchSet s) :
    rotPW pw ∈ touchSet s := by
  simp only [touchSet, Finset.mem_filter, Finset.mem_product, mem_hexBall_iff, mem_shellSet_iff] at h ⊢
  have hwt : 0 < segWt (rotPW pw).2 (shiftTri (-(rotPW pw).1) (0, 0, true)) := by
    rw [rotPW_segWt]; exact h.2
  have hsupp := (segWt_support hwt).1
  have hnorm_p : hexNorm (rotPW pw).1 = hexNorm (triVerts (shiftTri (-(rotPW pw).1) (0, 0, true))).1 := by
    simp only [triVerts, shiftTri, ite_true, zero_add]
    exact (hexNorm_neg _).symm
  have hwq : quadZ (rotPW pw).2 = s := by dsimp only [rotPW]; rw [quadZ_mulZ_iter]; exact h.1.2
  have hwn : hexNorm (rotPW pw).2 ≤ s := by rw [← hwq]; exact hexNorm_le_quadZ _
  exact ⟨⟨by rw [hnorm_p]; omega, hwq⟩, hwt⟩

lemma touchSet_wt_sum_le {s : ℕ} (hs : 1 ≤ s) :
    ∑ pw ∈ touchSet s, segWt pw.2 (shiftTri (-pw.1) (0, 0, true)) ≤ 100 * (s : ℝ) := by
  have h1 : ∑ pw ∈ touchSet s, segWt pw.2 (shiftTri (-pw.1) (0, 0, true)) ≤
      ∑ w ∈ shellSet s, ∑ p ∈ hexBall (s + 1), segWt w (shiftTri (-p) (0, 0, true)) := by
    calc _ ≤ ∑ pw ∈ hexBall (s + 1) ×ˢ shellSet s, segWt pw.2 (shiftTri (-pw.1) (0, 0, true)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => segWt_nonneg _ _
      _ = ∑ p ∈ hexBall (s + 1), ∑ w ∈ shellSet s, segWt w (shiftTri (-p) (0, 0, true)) := Finset.sum_product _ _ _
      _ = _ := Finset.sum_comm
  have hinner : ∀ w ∈ shellSet s,
      ∑ p ∈ hexBall (s + 1), segWt w (shiftTri (-p) (0, 0, true)) ≤ 1 := fun w hw => by
    have hwn : w ≠ (0, 0) := fun h => by
      have := mem_shellSet_iff.mp hw; rw [h, (quadZ_zero_iff (0, 0)).mpr rfl] at this; omega
    let S := (hexBall (s + 1)).image (fun p => shiftTri (-p) (0, 0, true)) ∪ triBox (s + 2)
    have hsum_img : ∑ p ∈ hexBall (s + 1), segWt w (shiftTri (-p) (0, 0, true)) =
        ∑ t ∈ (hexBall (s + 1)).image (fun p => shiftTri (-p) (0, 0, true)), segWt w t := by
      rw [Finset.sum_image]
      intro p1 _ p2 _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg (fun t => t.2.1) heq
      dsimp only [shiftTri, Prod.fst_neg, Prod.snd_neg] at h1 h2
      exact Prod.ext (by omega) (by omega)
    rw [hsum_img]
    have hle : ∑ t ∈ (hexBall (s + 1)).image (fun p => shiftTri (-p) (0, 0, true)), segWt w t ≤ ∑ t ∈ S, segWt w t :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun t _ _ => segWt_nonneg w t
    have htot := segWt_sum_eq_one hwn S fun t hpos => Finset.mem_union_right _ (by
      have hsp := segWt_support hpos
      have hwh : hexNorm w ≤ s := by
        have := mem_shellSet_iff.mp hw; rw [← this]; exact hexNorm_le_quadZ w
      have h1' : hexNorm (triVerts t).1 ≤ s + 1 := by omega
      rcases t with ⟨a, c, up⟩; cases up <;>
        (simp only [triVerts, triBox, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
           Finset.mem_singleton, Bool.false_eq_true, ite_true, ite_false, true_or, or_true, and_true] at h1' ⊢
         unfold hexNorm at h1'
         exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩))
    linarith only [hle, htot]
  calc _ ≤ ∑ w ∈ shellSet s, (1 : ℝ) := h1.trans (Finset.sum_le_sum hinner)
    _ = ((shellSet s).card : ℝ) := by simp
    _ ≤ 100 * (s : ℝ) := by exact_mod_cast shellSet_card_tight hs

lemma mem_triBox_of_segWt_pos {s : ℕ} {w : ℤ × ℤ} {t : ℤ × ℤ × Bool}
    (hw : w ∈ shellSet s) (hpos : 0 < segWt w t) : t ∈ triBox (s + 2) := by
  have hsp := segWt_support hpos
  have hwh : hexNorm w ≤ s := by have := mem_shellSet_iff.mp hw; rw [← this]; exact hexNorm_le_quadZ w
  have h1 : hexNorm (triVerts t).1 ≤ s + 1 := by omega
  rcases t with ⟨a, c, up⟩; cases up <;>
    (simp only [triVerts, triBox, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
       Finset.mem_singleton, Bool.false_eq_true, ite_true, ite_false, true_or, or_true, and_true] at h1 ⊢
     unfold hexNorm at h1
     exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)

/-- Exact trace sum symmetry: ordered positive faces carry exactly half the total trace sum. -/
lemma triTrace_swap {n : ℕ} (x : Fin n → X) (i j k : Fin n) :
    triTrace x i k j = triTrace x i j k := by
  unfold triTrace; rw [edgeLen_symm x k j, edgeLen_symm x i k, edgeLen_symm x j i]; ring

lemma triTrace_cycle {n : ℕ} (x : Fin n → X) (i j k : Fin n) :
    triTrace x j k i = triTrace x i j k := by
  unfold triTrace; ring

lemma posFace_trace_sum_eq {n : ℕ} {x : Fin n → X} {q Q : ℝ} (hx : net q Q n x) (hQ : Q < H n) :
    2 * ∑ T : Fin n × Fin n × Fin n, (if posFace x T.1 T.2.1 T.2.2 then triTrace x T.1 T.2.1 T.2.2 else 0) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if face x i j k then triTrace x i j k else 0 := by
  have hneg_eq : ∑ T : Fin n × Fin n × Fin n,
        (if face x T.1 T.2.1 T.2.2 ∧ D (x T.1) (x T.2.1) (x T.2.2) < 0 then triTrace x T.1 T.2.1 T.2.2 else 0) =
      ∑ T : Fin n × Fin n × Fin n, (if posFace x T.1 T.2.1 T.2.2 then triTrace x T.1 T.2.1 T.2.2 else 0) := by
    refine Finset.sum_bij (fun T _ => (T.1, T.2.2, T.2.1)) (fun _ _ => Finset.mem_univ _)
      (fun ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1))
      (fun ⟨a, b, c⟩ _ => ⟨(a, c, b), Finset.mem_univ _, rfl⟩) fun ⟨i, j, k⟩ _ => ?_
    have hiff : (face x i j k ∧ D (x i) (x j) (x k) < 0) ↔ posFace x i k j := by
      constructor
      · intro ⟨hf, hd⟩; exact ⟨hf.swap, by rw [GeoCD.VertexStar.flip]; linarith only [hd]⟩
      · intro ⟨hf, hd⟩; exact ⟨hf.swap, by rw [GeoCD.VertexStar.flip] at hd; linarith only [hd]⟩
    simp only [hiff, triTrace_swap]
  have hsplit : ∑ T : Fin n × Fin n × Fin n, (if face x T.1 T.2.1 T.2.2 then triTrace x T.1 T.2.1 T.2.2 else 0) =
      (∑ T : Fin n × Fin n × Fin n, (if posFace x T.1 T.2.1 T.2.2 then triTrace x T.1 T.2.1 T.2.2 else 0)) +
      (∑ T : Fin n × Fin n × Fin n,
        (if face x T.1 T.2.1 T.2.2 ∧ D (x T.1) (x T.2.1) (x T.2.2) < 0 then triTrace x T.1 T.2.1 T.2.2 else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨i, j, k⟩ _ => ?_
    by_cases hf : face x i j k
    · have hne : D (x i) (x j) (x k) ≠ 0 := hf.det_ne hx hQ
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hnp : ¬ posFace x i j k := fun ⟨_, hp⟩ => hlt.asymm hp
        simp [hf, hlt, hnp]
      · have hp : posFace x i j k := ⟨hf, hgt⟩
        have hnn : ¬ D (x i) (x j) (x k) < 0 := hgt.not_gt
        simp [hf, hnn, hp]
    · simp [hf, posFace]
  have hrhs : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (if face x i j k then triTrace x i j k else 0) =
      ∑ T : Fin n × Fin n × Fin n, (if face x T.1 T.2.1 T.2.2 then triTrace x T.1 T.2.1 T.2.2 else 0) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => (Fintype.sum_prod_type (fun jk : Fin n × Fin n =>
      if face x i jk.1 jk.2 then triTrace x i jk.1 jk.2 else 0)).symm
  rw [hrhs, hsplit, hneg_eq]; ring

/-- Key exact identity: for each shell `s ≥ 3`, summing `segWt * triQuadC` over all good
    unfolded triangles whose face lies in `GoodPos` equals `(1/6) * s * A_s` times the trace sum
    over `GoodPos`. -/
lemma good_shell_trace_eq {n : ℕ} {x : Fin n → X} {q Q : ℝ} {s : ℕ}
    (hx : net q Q n x) (hn : 3 ≤ n) (hQ0 : 0 ≤ Q) (hQ : Q < H n) (hH : 200 ≤ H n) (h4 : noFour x)
    (hs : 3 ≤ s)
    (hR_hi : 1.01 * (1.07 * ((3 * s + 3 : ℕ) : ℝ)) + 4 ≤ H n / 30)
    (j₀ : Fin n → Fin n)
    (_hdeg_j0 : ∀ i : Fin n, ¬ badBall n x (1.01 * (1.07 * ((3 * s + 3 : ℕ) : ℝ)) + 4) i → edge x i (j₀ i))
    (Uc : ∀ i : Fin n, ¬ badBall n x (1.01 * (1.07 * ((3 * s + 3 : ℕ) : ℝ)) + 4) i →
      LocalUnfold x i (j₀ i) (3 * s + 3))
    (hUcR : ∀ i hi, (Uc i hi).R = (1.07 * ((3 * s + 3 : ℕ) : ℝ)) / 1.01) :
    let M : ℕ := 3 * s + 3
    let D_s : ℝ := 1.01 * (1.07 * (M : ℝ)) + 4
    let E_s : ℝ := D_s + 1.01 * ((s : ℝ) + 1) + 2 * Q + 1
    let IsSet : Finset (Fin n) := Finset.univ.filter (fun i => ¬ badBall n x D_s i)
    let GoodPos : Finset (Fin n × Fin n × Fin n) :=
      Finset.univ.filter (fun T => posFace x T.1 T.2.1 T.2.2 ∧
        ¬ badBall n x E_s T.1 ∧ ¬ badBall n x E_s T.2.1 ∧ ¬ badBall n x E_s T.2.2)
    let GoodTri : Finset (Fin n × (ℤ × ℤ) × (ℤ × ℤ × Bool)) :=
      (IsSet ×ˢ shellSet s ×ˢ triBox (s + 2)).filter fun awt =>
        0 < segWt awt.2.1 awt.2.2 ∧
        ∃ h : ¬ badBall n x D_s awt.1, triFace (Uc awt.1 h).φ awt.2.2 ∈ GoodPos
    let A_s : ℝ := ∑ pw ∈ touchSet s, segWt pw.2 (shiftTri (-pw.1) (0, 0, true))
    3 * (∑ awt ∈ GoodTri,
        if h : ¬ badBall n x D_s awt.1 then
          segWt awt.2.1 awt.2.2 * triQuadC x (Uc awt.1 h).φ awt.2.2 awt.2.1
        else 0) =
      (1 / 2 : ℝ) * (s : ℝ) * A_s * ∑ T ∈ GoodPos, triTrace x T.1 T.2.1 T.2.2 := by
  intro M D_s E_s IsSet GoodPos GoodTri A_s
  have hHp : 0 < H n := by linarith only [hH]
  have hM_pos : 2 ≤ M := by omega
  have hDE : D_s ≤ E_s := by dsimp [E_s]; linarith only [hQ0, Nat.cast_nonneg (α := ℝ) s]
  -- Canonical unfolding `UT T` rooted at `(T.1, T.2.1)` for every `T ∈ GoodPos`!
  have hUT_ex : ∀ T ∈ GoodPos, ∃ U : LocalUnfold x T.1 T.2.1 M, U.R = (1.07 * (M : ℝ)) / 1.01 := fun T hT => by
    have hf := (Finset.mem_filter.mp hT).2
    have he := hf.1.1.edge hx hQ h4
    have hnb : ¬ badBall n x D_s T.1 := fun hb => hf.2.1 (badBall_mono hDE hb)
    exact exists_unfold_of_not_badBall hx hn hQ0 hQ hH h4 hM_pos hR_hi he hnb
  let UT : ∀ T : Fin n × Fin n × Fin n, T ∈ GoodPos → LocalUnfold x T.1 T.2.1 M :=
    fun T hT => Classical.choose (hUT_ex T hT)
  have hUTR : ∀ T hT, (UT T hT).R = (1.07 * (M : ℝ)) / 1.01 := fun T hT => Classical.choose_spec (hUT_ex T hT)
  have hdeg_R : ∀ i : Fin n, ¬ badBall n x D_s i →
      ∀ a : Fin n, H n * chord (x i) (x a) < (1.07 * (M : ℝ)) / 1.01 →
        (Finset.univ.filter (edge x a)).card = 6 := fun i hnb a ha => by
    have hR_le : (1.07 * (M : ℝ)) / 1.01 ≤ D_s := by
      have : (1.07 * (M : ℝ)) / 1.01 ≤ 1.07 * (M : ℝ) := div_le_self (by positivity) (by norm_num)
      dsimp [D_s]; linarith only [this, show 0 ≤ 1.07 * (M : ℝ) by positivity]
    refine good_vertex_deg_six hx hn hQ (by linarith only [hH]) h4 a fun j k hf => ?_
    have hnb_aj : ¬ badEdge x a j := fun hb => hnb ⟨a, j, hf.edge hx hQ h4, by linarith only [ha, hR_le], hb⟩
    have hnb_ak : ¬ badEdge x a k := fun hb => hnb ⟨a, k, hf.swap.edge hx hQ h4, by linarith only [ha, hR_le], hb⟩
    have haj_le : H n * chord (x a) (x j) ≤ 1.01 := by
      have hl : |edgeLen x a j - 1| ≤ 1 / 100 := not_lt.mp fun hlt => hnb_aj ⟨hf.edge hx hQ h4, hlt⟩
      dsimp [edgeLen] at hl; linarith only [(abs_le.mp hl).2]
    have hnb_jk : ¬ badEdge x j k := fun hb => hnb ⟨j, k, hf.cycle.edge hx hQ h4, by
      have htri := mul_le_mul_of_nonneg_left (chord_triangle (x i) (x a) (x j)) hHp.le
      rw [mul_add] at htri
      have hR_m : (1.07 * (M : ℝ)) / 1.01 + 1.01 ≤ D_s := by
        have : (1.07 * (M : ℝ)) / 1.01 ≤ 1.07 * (M : ℝ) := div_le_self (by positivity) (by norm_num)
        dsimp [D_s]; linarith only [this, show 0 ≤ 1.07 * (M : ℝ) by positivity]
      linarith only [htri, ha, haj_le, hR_m], hb⟩
    exact ⟨hnb_aj, hnb_ak, hnb_jk⟩
  -- Check `UT.φ (0, 0) = T.1`, `UT.φ (1, 0) = T.2.1`, `UT.φ (0, 1) = T.2.2`.
  have hUT_01 : ∀ T hT, (UT T hT).φ (0, 1) = T.2.2 := fun T hT => by
    have hf := (Finset.mem_filter.mp hT).2.1
    have h0n : hexNorm (0, 0) = 0 := by simp [hexNorm]
    have h1n : hexNorm (1, 0) = 1 := by simp [hexNorm]
    have h01n : hexNorm (0, 1) = 1 := by simp [hexNorm]
    have hfp := (UT T hT).φ_face_pos (0, 0) (1, 0) (by omega) (by change hexNorm (1, 0) ≤ M; omega)
      (by change hexNorm (0, 1) ≤ M; omega) (by simp [U6])
    rw [(UT T hT).φ_zero,
      show (0, 0) + mulZ (1, 0) = (0, 1) by decide,
      show ((0 : ℤ), (0 : ℤ)) + (1, 0) = (1, 0) by decide,
      (UT T hT).φ_one] at hfp
    have hnb : ¬ badBall n x D_s T.1 := fun hb => (Finset.mem_filter.mp hT).2.2.1 (badBall_mono hDE hb)
    have ha0 : H n * chord (x T.1) (x T.1) < (UT T hT).R := by
      rw [hUTR T hT]; simp only [chord, sub_self, sq, mul_zero, Finset.sum_const_zero, Real.sqrt_zero, mul_zero]; positivity
    have ha0' : H n * chord (x T.1) (x T.1) < (1.07 * (M : ℝ)) / 1.01 := by rwa [← hUTR T hT]
    have hr1 := (UT T hT).star_rot T.1 T.2.1 T.2.2 ha0 hf.1 hf.2
    have hr2 := (UT T hT).star_rot T.1 T.2.1 ((UT T hT).φ (0, 1)) ha0 hfp.1 hfp.2
    exact uniq_nbr_of_star hx hQ h4 (hdeg_R T.1 hnb T.1 ha0')
      (fun c hc => (UT T hT).star_mem T.1 c ha0 hc)
      (fun c d hfc hdc => (UT T hT).star_rot T.1 c d ha0 hfc hdc)
      (hfp.1.swap.edge hx hQ h4) (hf.1.swap.edge hx hQ h4) (hr2.trans hr1.symm)
  -- Helper: `GoodPos` is closed under `cycFace`.
  have hGood_cyc : ∀ T ∈ GoodPos, cycFace T ∈ GoodPos := fun T hT => by
    simp only [GoodPos, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    exact ⟨posFace_cycFace hT.1, hT.2.2.1, hT.2.2.2, hT.2.1⟩
  have hGood_cyc_iter : ∀ m : ℕ, ∀ T ∈ GoodPos, (cycFace^[m]) T ∈ GoodPos := fun m T hT => by
    induction m with
    | zero => exact hT
    | succ m ih => rw [Function.iterate_succ_apply']; exact hGood_cyc _ ih
  -- Step A: Prove exact 3-to-1 bijection between `GoodTri ×ˢ Fin 3` and `GoodPos ×ˢ touchSet s`!
  let Φ : (Fin n × (ℤ × ℤ) × (ℤ × ℤ × Bool)) × Fin 3 → (Fin n × Fin n × Fin n) × ((ℤ × ℤ) × (ℤ × ℤ)) :=
    fun ⟨⟨a, w', t'⟩, m⟩ =>
      if h : ¬ badBall n x D_s a then
        let T₀ := triFace (Uc a h).φ t'
        let v := triVerts t'
        let rm : ℕ := ((if t'.2.2 then 0 else 3) + 4 * m.val) % 6
        let vm : ℤ × ℤ := if m.val = 0 then v.1 else if m.val = 1 then v.2.1 else v.2.2
        ((cycFace^[m.val]) T₀, (-((mulZ^[rm]) vm), (mulZ^[rm]) w'))
      else ((⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩), ((0, 0), (0, 0)))
  have htri_rm : ∀ (t' : ℤ × ℤ × Bool) (m : Fin 3),
      let v := triVerts t'
      let rm : ℕ := ((if t'.2.2 then 0 else 3) + 4 * m.val) % 6
      let vm : ℤ × ℤ := if m.val = 0 then v.1 else if m.val = 1 then v.2.1 else v.2.2
      (mulZTri^[rm]) t' = shiftTri ((mulZ^[rm]) vm) (0, 0, true) := by
    rintro ⟨a', c', up'⟩ ⟨m, hm⟩
    have hm' : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    apply tri_shift_of_verts
    cases up' <;> rcases hm' with rfl | rfl | rfl
    · rw [show ((if (a', c', false).2.2 = true then 0 else 3) + 4 * (⟨0, hm⟩ : Fin 3).val) % 6 = 3 from rfl,
          show (if (⟨0, hm⟩ : Fin 3).val = 0 then (triVerts (a', c', false)).1 else if (⟨0, hm⟩ : Fin 3).val = 1 then (triVerts (a', c', false)).2.1 else (triVerts (a', c', false)).2.2) = (a' + 1, c' + 1) from rfl]
      change triVerts (mulZTri (mulZTri (mulZTri (a', c', false)))) =
        ((triVerts (0, 0, true)).1 + mulZ (mulZ (mulZ (a' + 1, c' + 1))),
         (triVerts (0, 0, true)).2.1 + mulZ (mulZ (mulZ (a' + 1, c' + 1))),
         (triVerts (0, 0, true)).2.2 + mulZ (mulZ (mulZ (a' + 1, c' + 1))))
      rw [mulZTri_false, mulZTri_true, mulZTri_false]
      simp only [triVerts, mulZ, ite_true, Prod.add_def]
      exact Prod.ext (Prod.ext (by ring) (by ring)) (Prod.ext (Prod.ext (by ring) (by ring)) (Prod.ext (by ring) (by ring)))
    · rw [show ((if (a', c', false).2.2 = true then 0 else 3) + 4 * (⟨1, hm⟩ : Fin 3).val) % 6 = 1 by simp,
          show (if (⟨1, hm⟩ : Fin 3).val = 0 then (triVerts (a', c', false)).1 else if (⟨1, hm⟩ : Fin 3).val = 1 then (triVerts (a', c', false)).2.1 else (triVerts (a', c', false)).2.2) = (a', c' + 1) from rfl]
      change triVerts (mulZTri (a', c', false)) =
        ((triVerts (0, 0, true)).1 + mulZ (a', c' + 1),
         (triVerts (0, 0, true)).2.1 + mulZ (a', c' + 1),
         (triVerts (0, 0, true)).2.2 + mulZ (a', c' + 1))
      rw [mulZTri_false]
      simp only [triVerts, mulZ, ite_true, Prod.add_def]
      exact Prod.ext (Prod.ext (by ring) (by ring)) (Prod.ext (Prod.ext (by ring) (by ring)) (Prod.ext (by ring) (by ring)))
    · rw [show ((if (a', c', false).2.2 = true then 0 else 3) + 4 * (⟨2, hm⟩ : Fin 3).val) % 6 = 5 by simp,
          show (if (⟨2, hm⟩ : Fin 3).val = 0 then (triVerts (a', c', false)).1 else if (⟨2, hm⟩ : Fin 3).val = 1 then (triVerts (a', c', false)).2.1 else (triVerts (a', c', false)).2.2) = (a' + 1, c') from rfl]
      change triVerts (mulZTri (mulZTri (mulZTri (mulZTri (mulZTri (a', c', false)))))) =
        ((triVerts (0, 0, true)).1 + mulZ (mulZ (mulZ (mulZ (mulZ (a' + 1, c'))))),
         (triVerts (0, 0, true)).2.1 + mulZ (mulZ (mulZ (mulZ (mulZ (a' + 1, c'))))),
         (triVerts (0, 0, true)).2.2 + mulZ (mulZ (mulZ (mulZ (mulZ (a' + 1, c'))))))
      rw [mulZTri_false, mulZTri_true, mulZTri_false, mulZTri_true, mulZTri_false]
      simp only [triVerts, mulZ, ite_true, Prod.add_def]
      exact Prod.ext (Prod.ext (by ring) (by ring)) (Prod.ext (Prod.ext (by ring) (by ring)) (Prod.ext (by ring) (by ring)))
    · rw [show ((if (a', c', true).2.2 = true then 0 else 3) + 4 * (⟨0, hm⟩ : Fin 3).val) % 6 = 0 from rfl,
          show (if (⟨0, hm⟩ : Fin 3).val = 0 then (triVerts (a', c', true)).1 else if (⟨0, hm⟩ : Fin 3).val = 1 then (triVerts (a', c', true)).2.1 else (triVerts (a', c', true)).2.2) = (a', c') from rfl]
      change triVerts (a', c', true) =
        ((triVerts (0, 0, true)).1 + (a', c'),
         (triVerts (0, 0, true)).2.1 + (a', c'),
         (triVerts (0, 0, true)).2.2 + (a', c'))
      simp only [triVerts, ite_true, Prod.add_def]
      exact Prod.ext (Prod.ext (by ring) (by ring)) (Prod.ext (Prod.ext (by ring) (by ring)) (Prod.ext (by ring) (by ring)))
    · rw [show ((if (a', c', true).2.2 = true then 0 else 3) + 4 * (⟨1, hm⟩ : Fin 3).val) % 6 = 4 from rfl,
          show (if (⟨1, hm⟩ : Fin 3).val = 0 then (triVerts (a', c', true)).1 else if (⟨1, hm⟩ : Fin 3).val = 1 then (triVerts (a', c', true)).2.1 else (triVerts (a', c', true)).2.2) = (a' + 1, c') from rfl]
      change triVerts (mulZTri (mulZTri (mulZTri (mulZTri (a', c', true))))) =
        ((triVerts (0, 0, true)).1 + mulZ (mulZ (mulZ (mulZ (a' + 1, c')))),
         (triVerts (0, 0, true)).2.1 + mulZ (mulZ (mulZ (mulZ (a' + 1, c')))),
         (triVerts (0, 0, true)).2.2 + mulZ (mulZ (mulZ (mulZ (a' + 1, c')))))
      rw [mulZTri_true, mulZTri_false, mulZTri_true, mulZTri_false]
      simp only [triVerts, mulZ, ite_true, Prod.add_def]
      exact Prod.ext (Prod.ext (by ring) (by ring)) (Prod.ext (Prod.ext (by ring) (by ring)) (Prod.ext (by ring) (by ring)))
    · rw [show ((if (a', c', true).2.2 = true then 0 else 3) + 4 * (⟨2, hm⟩ : Fin 3).val) % 6 = 2 by simp,
          show (if (⟨2, hm⟩ : Fin 3).val = 0 then (triVerts (a', c', true)).1 else if (⟨2, hm⟩ : Fin 3).val = 1 then (triVerts (a', c', true)).2.1 else (triVerts (a', c', true)).2.2) = (a', c' + 1) from rfl]
      change triVerts (mulZTri (mulZTri (a', c', true))) =
        ((triVerts (0, 0, true)).1 + mulZ (mulZ (a', c' + 1)),
         (triVerts (0, 0, true)).2.1 + mulZ (mulZ (a', c' + 1)),
         (triVerts (0, 0, true)).2.2 + mulZ (mulZ (a', c' + 1)))
      rw [mulZTri_true, mulZTri_false]
      simp only [triVerts, mulZ, ite_true, Prod.add_def]
      exact Prod.ext (Prod.ext (by ring) (by ring)) (Prod.ext (Prod.ext (by ring) (by ring)) (Prod.ext (by ring) (by ring)))
  -- Core equivariance lemma relating `Uc a ha` and `UT (cycFace^m T₀) _`:
  have hPhi_eqv : ∀ awt ∈ GoodTri, ∀ (m : Fin 3),
      let a := awt.1; let w' := awt.2.1; let t' := awt.2.2
      let rm : ℕ := ((if t'.2.2 then 0 else 3) + 4 * m.val) % 6
      let vm : ℤ × ℤ := if m.val = 0 then (triVerts t').1 else if m.val = 1 then (triVerts t').2.1 else (triVerts t').2.2
      let pm : ℤ × ℤ := -((mulZ^[rm]) vm)
      ∃ (ha : ¬ badBall n x D_s a) (hTm : (cycFace^[m.val]) (triFace (Uc a ha).φ t') ∈ GoodPos),
        ∀ q : ℤ × ℤ, hexNorm q ≤ s + 1 →
          (Uc a ha).φ q = (UT _ hTm).φ (pm + (mulZ^[rm]) q) := by
    intro ⟨a, w', t'⟩ hawt m
    simp only [GoodTri, Finset.mem_filter, Finset.mem_product] at hawt
    obtain ⟨⟨_, hw', _⟩, hwt, ha, hT0⟩ := hawt
    have hTm := hGood_cyc_iter m.val _ hT0
    refine ⟨ha, hTm, ?_⟩
    set T₀ := triFace (Uc a ha).φ t'
    set Tm := (cycFace^[m.val]) T₀
    set rm : ℕ := ((if t'.2.2 then 0 else 3) + 4 * m.val) % 6
    set vm : ℤ × ℤ := if m.val = 0 then (triVerts t').1 else if m.val = 1 then (triVerts t').2.1 else (triVerts t').2.2
    set pm : ℤ × ℤ := -((mulZ^[rm]) vm)
    set r_inv : ℕ := (6 - rm) % 6
    have hsp := segWt_support hwt
    have hwn : hexNorm w' ≤ s := by have := mem_shellSet_iff.mp hw'; rw [← this]; exact hexNorm_le_quadZ w'
    have hvm_le : hexNorm vm ≤ s + 1 := by
      dsimp [vm]; split_ifs <;> omega
    have hpm_le : hexNorm pm ≤ s + 1 := by dsimp [pm]; rw [hexNorm_neg, hexNorm_iterate_mulZ]; exact hvm_le
    have hrm_spec := htri_rm t' m
    have hrm_mod : rm % 3 = m.val := rm_mod3 t'.2.2 m
    have hcancel : ∀ z : ℤ × ℤ, (mulZ^[r_inv]) ((mulZ^[rm]) z) = z := fun z => by
      rw [← Function.iterate_add_apply, ← mulZ_iter_mod6,
        show (r_inv + rm) % 6 = 0 by dsimp [r_inv]; omega]; rfl
    have hTm_verts : (UT Tm hTm).φ (0, 0) = (Uc a ha).φ vm ∧
        (UT Tm hTm).φ (1, 0) = (Uc a ha).φ (vm + (mulZ^[r_inv]) (1, 0)) := by
      have h0 : (UT Tm hTm).φ (0, 0) = Tm.1 := (UT Tm hTm).φ_zero
      have h1 : (UT Tm hTm).φ (1, 0) = Tm.2.1 := (UT Tm hTm).φ_one
      rw [h0, h1]
      have hrm_pair : (mulZ^[r_inv]) (1, 0) =
          (if m.val = 0 then (triVerts t').2.1 else if m.val = 1 then (triVerts t').2.2 else (triVerts t').1) - vm := by
        have h2' := congrArg (fun z => (mulZ^[r_inv]) (triVerts z).2.1) hrm_spec
        have hvt := triVerts_mulZTri_iter rm t'
        have hsnd : (triVerts ((mulZTri^[rm]) t')).2.1 =
            (mulZ^[rm]) (if m.val = 0 then (triVerts t').2.1 else if m.val = 1 then (triVerts t').2.2 else (triVerts t').1) := by
          rcases m with ⟨mv, hmv⟩
          have hmc : mv = 0 ∨ mv = 1 ∨ mv = 2 := by omega
          rcases hmc with rfl | rfl | rfl
          · rw [hvt.1 hrm_mod]; rfl
          · rw [hvt.2.1 hrm_mod]; rfl
          · rw [hvt.2.2 hrm_mod]; rfl
        rw [hsnd, hcancel] at h2'
        have hsh : (triVerts (shiftTri ((mulZ^[rm]) vm) (0, 0, true))).2.1 = (mulZ^[rm]) vm + (1, 0) := by
          simp only [triVerts, shiftTri, ite_true]
          exact Prod.ext (by simp [Prod.fst_add]) (by simp [Prod.snd_add])
        rw [hsh, mulZ_iter_add, hcancel] at h2'
        rw [h2']; exact Prod.ext (by simp) (by simp)
      rw [hrm_pair, add_sub_cancel]
      rcases m with ⟨mv, hmv⟩
      have hmc : mv = 0 ∨ mv = 1 ∨ mv = 2 := by omega
      rcases hmc with rfl | rfl | rfl <;> simp [Tm, T₀, cycFace, triFace, vm]
    have hnb_Tm : ¬ badBall n x D_s Tm.1 := fun hb => (Finset.mem_filter.mp hTm).2.2.1 (badBall_mono hDE hb)
    have hinv_eq : ∀ q : ℤ × ℤ, hexNorm q ≤ 2 * s + 2 →
        (UT Tm hTm).φ q = (Uc a ha).φ (vm + (mulZ^[r_inv]) q) := fun q hq =>
      (unfold_equivariant hx hQ h4 (Uc a ha) (UT Tm hTm)
        (fun b hb => hdeg_R a ha b (by rwa [← hUcR a ha]))
        (fun b hb => hdeg_R Tm.1 hnb_Tm b (by rwa [← hUTR Tm hTm]))
        (p := vm) (r := r_inv) (K := 2 * s + 2)
        (fun t ht => by
          have := hexNorm_add_le vm ((mulZ^[r_inv]) t)
          rw [hexNorm_iterate_mulZ] at this; omega)
        (by omega) (by omega) hTm_verts.1
        (by
          have h1n : hexNorm (1, 0) = 1 := by simp [hexNorm]
          have he10 := (Uc a ha).φ_starR vm ((mulZ^[r_inv]) (1, 0)) (by omega)
            (by have := hexNorm_add_le vm ((mulZ^[r_inv]) (1, 0))
                rw [hexNorm_iterate_mulZ] at this; omega)
            (mulZ_iter_mem_U6 r_inv (by simp [U6]))
          rw [hTm_verts.1, hTm_verts.2]; exact he10)).1 q hq
    intro q hq
    have hq_norm : hexNorm (pm + (mulZ^[rm]) q) ≤ 2 * s + 2 := by
      have := hexNorm_add_le pm ((mulZ^[rm]) q)
      rw [hexNorm_iterate_mulZ] at this; omega
    have heq := hinv_eq (pm + (mulZ^[rm]) q) hq_norm
    rw [mulZ_iter_add, hcancel, show (mulZ^[r_inv]) pm = -vm by
      dsimp [pm]; rw [mulZ_iter_neg, hcancel]] at heq
    have hsum0 : vm + (-vm + q) = q := Prod.ext (by simp) (by simp)
    rw [hsum0] at heq; exact heq.symm
  -- Step 1: Sum equality via `Finset.sum_bij` on `GoodTri ×ˢ Fin 3` → `GoodPos ×ˢ touchSet s`!
  have hbij : ∑ x3 ∈ GoodTri ×ˢ (Finset.univ : Finset (Fin 3)),
        (if h : ¬ badBall n x D_s x3.1.1 then
          segWt x3.1.2.1 x3.1.2.2 * triQuadC x (Uc x3.1.1 h).φ x3.1.2.2 x3.1.2.1
        else 0) =
      ∑ Tpw ∈ GoodPos ×ˢ touchSet s,
        segWt Tpw.2.2 (shiftTri (-Tpw.2.1) (0, 0, true)) *
          quadC x Tpw.1.1 Tpw.1.2.1 Tpw.1.2.2 Tpw.2.2 := by
    refine Finset.sum_bij (fun x3 _ => Φ x3) ?_ ?_ ?_ ?_
    · rintro ⟨⟨a, w', t'⟩, m⟩ hx3
      have hawt := (Finset.mem_product.mp hx3).1
      obtain ⟨ha, hTm, _⟩ := hPhi_eqv (a, w', t') hawt m
      simp only [GoodTri, Finset.mem_filter, Finset.mem_product] at hawt
      obtain ⟨⟨_, hw', _⟩, hwt, _, _⟩ := hawt
      have hsp := segWt_support hwt
      set rm : ℕ := ((if t'.2.2 then 0 else 3) + 4 * m.val) % 6
      set vm : ℤ × ℤ := if m.val = 0 then (triVerts t').1 else if m.val = 1 then (triVerts t').2.1 else (triVerts t').2.2
      have hwn : hexNorm w' ≤ s := by have := mem_shellSet_iff.mp hw'; rw [← this]; exact hexNorm_le_quadZ w'
      have hvm_le : hexNorm vm ≤ s + 1 := by rcases hsp with ⟨h1, h2, h3⟩; dsimp [vm]; split_ifs <;> omega
      have hpm_le : hexNorm (-((mulZ^[rm]) vm)) ≤ s + 1 := by rw [hexNorm_neg, hexNorm_iterate_mulZ]; exact hvm_le
      have hwt_m : segWt ((mulZ^[rm]) w') (shiftTri (-(-((mulZ^[rm]) vm))) (0, 0, true)) = segWt w' t' := by
        rw [neg_neg, ← htri_rm t' m]; exact segWt_mulZ_iter rm w' t'
      have hq_m : quadZ ((mulZ^[rm]) w') = s := by
        rw [quadZ_mulZ_iter]; exact mem_shellSet_iff.mp hw'
      refine Finset.mem_product.mpr ⟨by dsimp [Φ]; rw [dite_eq_left ha]; exact hTm, ?_⟩
      dsimp [Φ]; rw [dite_eq_left ha]
      simp only [touchSet, Finset.mem_filter, Finset.mem_product, mem_hexBall_iff, mem_shellSet_iff]
      exact ⟨⟨hpm_le, hq_m⟩, hwt_m.symm ▸ hwt⟩
    · rintro ⟨⟨a1, w1, t1⟩, m1⟩ hx1 ⟨⟨a2, w2, t2⟩, m2⟩ hx2 hΦ
      have ha1_m := (Finset.mem_product.mp hx1).1
      have ha2_m := (Finset.mem_product.mp hx2).1
      obtain ⟨ha1, hTm1, heqv1⟩ := hPhi_eqv (a1, w1, t1) ha1_m m1
      obtain ⟨ha2, hTm2, heqv2⟩ := hPhi_eqv (a2, w2, t2) ha2_m m2
      dsimp only [Φ] at hΦ; rw [dite_eq_left ha1, dite_eq_left ha2] at hΦ
      simp only [Prod.mk.injEq] at hΦ
      obtain ⟨hTeq, hpeq, hweq⟩ := hΦ
      set rm1 : ℕ := ((if t1.2.2 then 0 else 3) + 4 * m1.val) % 6
      set rm2 : ℕ := ((if t2.2.2 then 0 else 3) + 4 * m2.val) % 6
      set vm1 : ℤ × ℤ := if m1.val = 0 then (triVerts t1).1 else if m1.val = 1 then (triVerts t1).2.1 else (triVerts t1).2.2
      set vm2 : ℤ × ℤ := if m2.val = 0 then (triVerts t2).1 else if m2.val = 1 then (triVerts t2).2.1 else (triVerts t2).2.2
      have ha_eq : a1 = a2 := by
        have h1 := heqv1 (0, 0) (by simp [hexNorm])
        have h2 := heqv2 (0, 0) (by simp [hexNorm])
        rw [(Uc a1 ha1).φ_zero, mulZ_iter_zero, show -((mulZ^[rm1]) vm1) + (0, 0) = -((mulZ^[rm1]) vm1) from Prod.ext (add_zero _) (add_zero _)] at h1
        rw [(Uc a2 ha2).φ_zero, mulZ_iter_zero, show -((mulZ^[rm2]) vm2) + (0, 0) = -((mulZ^[rm2]) vm2) from Prod.ext (add_zero _) (add_zero _)] at h2
        rw [h1, h2]
        generalize cycFace^[↑m1] (triFace (Uc a1 ha1).φ t1) = T1 at hTeq hTm1
        generalize cycFace^[↑m2] (triFace (Uc a2 ha2).φ t2) = T2 at hTeq hTm2
        subst hTeq
        exact congrArg (UT T1 hTm1).φ hpeq
      subst ha_eq
      have hvm1_le : hexNorm vm1 ≤ s + 1 := by
        have hsp := segWt_support ((Finset.mem_filter.mp ha1_m).2.1)
        have hwn : hexNorm w1 ≤ s := by
          have := mem_shellSet_iff.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ha1_m).1).2).1
          rw [← this]; exact hexNorm_le_quadZ w1
        dsimp only at hsp; rcases hsp with ⟨h1, h2, h3⟩; dsimp [vm1]; split_ifs <;> omega
      have hvm2_le : hexNorm vm2 ≤ s + 1 := by
        have hsp := segWt_support ((Finset.mem_filter.mp ha2_m).2.1)
        have hwn : hexNorm w2 ≤ s := by
          have := mem_shellSet_iff.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ha2_m).1).2).1
          rw [← this]; exact hexNorm_le_quadZ w2
        dsimp only at hsp; rcases hsp with ⟨h1, h2, h3⟩; dsimp [vm2]; split_ifs <;> omega
      have hvm_eq : vm1 = vm2 := by
        have h1 := heqv1 vm1 hvm1_le
        have h2 := heqv2 vm2 hvm2_le
        rw [show -((mulZ^[rm1]) vm1) + (mulZ^[rm1]) vm1 = (0, 0) from Prod.ext (neg_add_cancel _) (neg_add_cancel _), (UT _ hTm1).φ_zero] at h1
        rw [show -((mulZ^[rm2]) vm2) + (mulZ^[rm2]) vm2 = (0, 0) from Prod.ext (neg_add_cancel _) (neg_add_cancel _), (UT _ hTm2).φ_zero] at h2
        exact (Uc a1 ha1).φ_inj vm1 vm2 (by omega) (by omega) (h1.trans (hTeq.symm ▸ h2.symm))
      have hrm_eq : rm1 = rm2 := by
        set u1 : ℤ × ℤ := (mulZ^[(6 - rm1) % 6]) (1, 0)
        set u2 : ℤ × ℤ := (mulZ^[(6 - rm2) % 6]) (1, 0)
        have h1u : hexNorm u1 = 1 := by rw [hexNorm_iterate_mulZ]; simp [hexNorm]
        have h2u : hexNorm u2 = 1 := by rw [hexNorm_iterate_mulZ]; simp [hexNorm]
        have h1_le : hexNorm (vm1 + u1) ≤ s + 2 := (hexNorm_add_le _ _).trans (by omega)
        have h2_le : hexNorm (vm2 + u2) ≤ s + 2 := (hexNorm_add_le _ _).trans (by omega)
        have h_c1 : (mulZ^[rm1]) u1 = (1, 0) := by
          dsimp [u1]; rw [← Function.iterate_add_apply, ← mulZ_iter_mod6, show (rm1 + (6 - rm1) % 6) % 6 = 0 by dsimp [rm1]; omega]; rfl
        have h_c2 : (mulZ^[rm2]) u2 = (1, 0) := by
          dsimp [u2]; rw [← Function.iterate_add_apply, ← mulZ_iter_mod6, show (rm2 + (6 - rm2) % 6) % 6 = 0 by dsimp [rm2]; omega]; rfl
        have h1 := (UT _ hTm1).φ_one
        have h2 := (UT _ hTm2).φ_one
        have hnext_mem : ∀ (t' : ℤ × ℤ × Bool) (m : Fin 3),
            let rm := ((if t'.2.2 then 0 else 3) + 4 * m.val) % 6
            let vm := if m.val = 0 then (triVerts t').1 else if m.val = 1 then (triVerts t').2.1 else (triVerts t').2.2
            vm + (mulZ^[(6 - rm) % 6]) (1, 0) ∈ ({(triVerts t').1, (triVerts t').2.1, (triVerts t').2.2} : Set (ℤ × ℤ)) := by
          rintro ⟨a', c', up'⟩ ⟨mv, hmv⟩
          have hmc : mv = 0 ∨ mv = 1 ∨ mv = 2 := by omega
          cases up' <;> rcases hmc with rfl | rfl | rfl
          · right; left; simp [triVerts, mulZ]
          · right; right; simp [triVerts, mulZ]
          · left; simp [triVerts, mulZ]
          · right; left; simp [triVerts]
          · right; right; simp [triVerts, mulZ, Function.iterate_succ_apply']
          · left; simp [triVerts, mulZ, Function.iterate_succ_apply']
        have hv1_next : vm1 + u1 ∈ ({(triVerts t1).1, (triVerts t1).2.1, (triVerts t1).2.2} : Set (ℤ × ℤ)) :=
          hnext_mem t1 m1
        have hq1_eq : (Uc a1 ha1).φ (vm1 + u1) = ((cycFace^[m1.val]) (triFace (Uc a1 ha1).φ t1)).2.1 := by
          have := heqv1 (vm1 + u1) (by
            have hsp := segWt_support ((Finset.mem_filter.mp ha1_m).2.1)
            have hwn : hexNorm w1 ≤ s := by
              have := mem_shellSet_iff.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ha1_m).1).2).1
              rw [← this]; exact hexNorm_le_quadZ w1
            dsimp only at hsp; rcases hv1_next with hv | hv | hv <;> rw [hv] <;> omega)
          rw [mulZ_iter_add, h_c1, show -((mulZ^[rm1]) vm1) + ((mulZ^[rm1]) vm1 + (1, 0)) = (1, 0) from Prod.ext (by simp) (by simp), h1] at this
          exact this
        have hv2_next : vm2 + u2 ∈ ({(triVerts t2).1, (triVerts t2).2.1, (triVerts t2).2.2} : Set (ℤ × ℤ)) :=
          hnext_mem t2 m2
        have hq2_eq : (Uc a1 ha1).φ (vm2 + u2) = ((cycFace^[m2.val]) (triFace (Uc a1 ha1).φ t2)).2.1 := by
          have := heqv2 (vm2 + u2) (by
            have hsp := segWt_support ((Finset.mem_filter.mp ha2_m).2.1)
            have hwn : hexNorm w2 ≤ s := by
              have := mem_shellSet_iff.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ha2_m).1).2).1
              rw [← this]; exact hexNorm_le_quadZ w2
            dsimp only at hsp; rcases hv2_next with hv | hv | hv <;> rw [hv] <;> omega)
          rw [mulZ_iter_add, h_c2, show -((mulZ^[rm2]) vm2) + ((mulZ^[rm2]) vm2 + (1, 0)) = (1, 0) from Prod.ext (by simp) (by simp), h2] at this
          exact this
        have hu_eq : u1 = u2 := by
          have := (Uc a1 ha1).φ_inj (vm1 + u1) (vm2 + u2) (by omega) (by omega) (hq1_eq.trans (by rw [hTeq, ← hq2_eq]))
          rw [hvm_eq] at this; exact add_left_cancel this
        have hfin : (⟨(6 - rm1) % 6, by omega⟩ : Fin 6) = ⟨(6 - rm2) % 6, by omega⟩ :=
          mulZ_iter_inj_fin6 (by simp [U6]) hu_eq
        have h6 := congrArg Fin.val hfin; dsimp only [rm1, rm2] at h6 ⊢; omega
      have ht_eq : t1 = t2 := by
        have h10 : (mulZTri^[rm1]) t1 = shiftTri ((mulZ^[rm1]) vm1) (0, 0, true) := htri_rm t1 m1
        have h20 : (mulZTri^[rm2]) t2 = shiftTri ((mulZ^[rm2]) vm2) (0, 0, true) := htri_rm t2 m2
        have heq_s : (mulZTri^[rm1]) t1 = (mulZTri^[rm1]) t2 := by
          rw [h10, hrm_eq, h20, hvm_eq]
        have heq' := congrArg (fun t => (mulZTri^[6 - rm1]) t) heq_s
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
          show 6 - rm1 + rm1 = 6 by dsimp [rm1]; omega, mulZTri_iter_six, mulZTri_iter_six] at heq'
        exact heq'
      have hw_eq : w1 = w2 := by
        change (mulZ^[rm1]) w1 = (mulZ^[rm2]) w2 at hweq
        rw [hrm_eq] at hweq
        have heq' := congrArg (fun w => (mulZ^[6 - rm2]) w) hweq
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
          show 6 - rm2 + rm2 = 6 by dsimp [rm2]; omega, mulZ_iter_six, mulZ_iter_six] at heq'
        exact heq'
      have hm_eq : m1 = m2 := by
        have hmod1 : rm1 % 3 = m1.val := rm_mod3 t1.2.2 m1
        have hmod2 : rm2 % 3 = m2.val := rm_mod3 t2.2.2 m2
        exact Fin.ext (by rw [← hmod1, hrm_eq, hmod2])
      exact Prod.ext (Prod.ext rfl (Prod.ext hw_eq ht_eq)) hm_eq
    · rintro ⟨T, p, w⟩ hTpw
      obtain ⟨hT, hpw⟩ := Finset.mem_product.mp hTpw
      simp only [touchSet, Finset.mem_filter, Finset.mem_product, mem_hexBall_iff, mem_shellSet_iff] at hpw
      obtain ⟨⟨hp_le, hw_q⟩, hwt⟩ := hpw
      have hnb_T : ¬ badBall n x D_s T.1 := fun hb => (Finset.mem_filter.mp hT).2.2.1 (badBall_mono hDE hb)
      have hgood_T : ∀ u v : Fin n, edge x u v → H n * chord (x T.1) (x u) < (UT T hT).R → ¬ badEdge x u v := by
        intro u v he hch hb
        apply hnb_T; refine ⟨u, v, he, ?_, hb⟩
        rw [hUTR T hT] at hch
        have : (1.07 * (M : ℝ)) / 1.01 ≤ D_s := by
          have := div_le_self (by positivity : 0 ≤ 1.07 * (M : ℝ)) (by norm_num : (1 : ℝ) ≤ 1.01)
          dsimp [D_s]; linarith only [this]
        linarith only [hch, this]
      set a := (UT T hT).φ p
      have hch_ia : H n * chord (x T.1) (x a) ≤ 1.01 * ((s : ℝ) + 1) := by
        have := unfold_chord_le (UT T hT) hHp hgood_T p (by omega)
        exact this.trans (by gcongr; exact_mod_cast hp_le)
      have ha : ¬ badBall n x D_s a := fun ⟨u, v, he, hch, hb⟩ => by
        apply (Finset.mem_filter.mp hT).2.2.1
        refine ⟨u, v, he, ?_, hb⟩
        have htri := mul_le_mul_of_nonneg_left (chord_triangle (x T.1) (x a) (x u)) hHp.le
        dsimp [E_s]; linarith only [htri, hch_ia, hch, hQ0]
      have h1_mem : H n * chord (x T.1) (x a) < (UT T hT).R := (UT T hT).φ_mem p (by omega)
      have h1_a : H n * chord (x a) (x ((Uc a ha).φ (1, 0))) < (Uc a ha).R := (Uc a ha).φ_mem (1, 0) (by change 1 ≤ M; omega)
      have he_a : edge x a ((Uc a ha).φ (1, 0)) := by
        simpa [(Uc a ha).φ_zero] using (Uc a ha).φ_edge (0, 0) (1, 0) (by change 0 ≤ M; omega) (by change 1 ≤ M; omega) (by simp [U6])
      obtain ⟨r, hr⟩ := exists_mulZ_iter_of_U6 ((UT T hT).star_mem a _ h1_mem he_a)
      let ri : ℕ := 6 - r.val
      let w' : ℤ × ℤ := (mulZ^[ri]) w
      let t' : ℤ × ℤ × Bool := (mulZTri^[ri]) (shiftTri (-p) (0, 0, true))
      let m : Fin 3 := ⟨r.val % 3, by omega⟩
      have hw'_q : quadZ w' = s := by dsimp [w']; rw [quadZ_mulZ_iter]; exact hw_q
      have hwt' : 0 < segWt w' t' := by dsimp [w', t']; rw [segWt_mulZ_iter]; exact hwt
      have heqv_a : ∀ q : ℤ × ℤ, hexNorm q ≤ s + 1 → (Uc a ha).φ q = (UT T hT).φ (p + (mulZ^[r.val]) q) :=
        (unfold_equivariant hx hQ h4 (UT T hT) (Uc a ha)
          (fun b hb => hdeg_R T.1 hnb_T b (hUTR T hT ▸ hb))
          (fun b hb => hdeg_R a ha b (hUcR a ha ▸ hb))
          (p := p) (r := r.val) (K := s + 1)
          (fun t ht => by
            have := hexNorm_add_le p ((mulZ^[r.val]) t)
            rw [hexNorm_iterate_mulZ] at this; omega)
          (by omega) (by omega) (Uc a ha).φ_zero (by rw [(Uc a ha).φ_zero]; exact hr.symm)).1
      have hT0_eq : triFace (Uc a ha).φ t' = (cycFace^[ri % 3]) T := by
        have hsp_p := segWt_support hwt
        have hwn_p : hexNorm w ≤ s := by rw [← hw_q]; exact hexNorm_le_quadZ w
        have heq_v : ∀ v : ℤ × ℤ, hexNorm v ≤ s + 1 →
            (Uc a ha).φ ((mulZ^[ri]) v) = (UT T hT).φ (p + v) := fun v hv => by
          have h1 := heqv_a ((mulZ^[ri]) v) (by rw [hexNorm_iterate_mulZ]; exact hv)
          rw [show (mulZ^[r.val]) ((mulZ^[ri]) v) = v from mulZ_iter_add_six_sub r v] at h1
          exact h1
        have htf0 : triFace (fun q => (UT T hT).φ (p + q)) (shiftTri (-p) (0, 0, true)) = T := by
          simp only [triFace, triVerts, shiftTri, ite_true, zero_add]
          rw [show p + -p = (0, 0) from Prod.ext (add_neg_cancel _) (add_neg_cancel _),
              show p + ((-p).1 + 1, (-p).2) = (1, 0) from Prod.ext (by simp) (by simp),
              show p + ((-p).1, (-p).2 + 1) = (0, 1) from Prod.ext (by simp) (by simp),
              (UT T hT).φ_zero, (UT T hT).φ_one, hUT_01 T hT]
        have hstep' := triFace_mulZTri_iter ri (fun q => (UT T hT).φ (p + q)) (Uc a ha).φ
          (shiftTri (-p) (0, 0, true))
          (heq_v _ (by omega)) (heq_v _ (by omega)) (heq_v _ (by omega))
        rw [hstep', htf0]
      have hrm_eq : ((if t'.2.2 then 0 else 3) + 4 * m.val) % 6 = r.val := by
        have hup : t'.2.2 = (if ri % 2 = 0 then true else false) := mulZTri_iter_bool ri (shiftTri (-p) (0, 0, true))
        rcases r with ⟨rv, hrv⟩
        have hc : rv = 0 ∨ rv = 1 ∨ rv = 2 ∨ rv = 3 ∨ rv = 4 ∨ rv = 5 := by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp only [ri, m] at hup ⊢; simp [hup])
      have hmem : ((a, w', t'), m) ∈ GoodTri ×ˢ (Finset.univ : Finset (Fin 3)) := by
        refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ m⟩
        simp only [GoodTri, Finset.mem_filter, Finset.mem_product, IsSet, mem_shellSet_iff, Finset.mem_univ, true_and]
        exact ⟨⟨ha, hw'_q, mem_triBox_of_segWt_pos (mem_shellSet_iff.mpr hw'_q) hwt'⟩, hwt', ha,
          by rw [hT0_eq]; exact hGood_cyc_iter _ T hT⟩
      refine ⟨((a, w', t'), m), hmem, ?_⟩
      dsimp only [Φ]; rw [dite_eq_left ha]
      have hcyc_back : (cycFace^[m.val]) (triFace (Uc a ha).φ t') = T := by
        rw [hT0_eq, ← Function.iterate_add_apply]
        have h3 : (m.val + ri % 3) % 3 = 0 := by dsimp [m, ri]; omega
        rw [show m.val + ri % 3 = 3 * ((m.val + ri % 3) / 3) by omega]
        induction (m.val + ri % 3) / 3 with | zero => rfl | succ k ih =>
          rw [show 3 * (k + 1) = 3 + 3 * k by ring, Function.iterate_add_apply, ih, cycFace_iter_three]
      have hw_back : (mulZ^[r.val]) w' = w := mulZ_iter_add_six_sub r w
      have ht_back : shiftTri ((mulZ^[r.val]) (if m.val = 0 then (triVerts t').1 else if m.val = 1 then (triVerts t').2.1 else (triVerts t').2.2)) (0, 0, true) =
          shiftTri (-p) (0, 0, true) := by
        rw [← hrm_eq, ← htri_rm t' m, hrm_eq]; exact mulZTri_iter_add_six_sub r _
      have hp_back : -((mulZ^[r.val]) (if m.val = 0 then (triVerts t').1 else if m.val = 1 then (triVerts t').2.1 else (triVerts t').2.2)) = p := by
        have h1 := congrArg Prod.fst ht_back
        have h2 := congrArg (fun t => t.2.1) ht_back
        dsimp only [shiftTri] at h1 h2
        simp only [zero_add] at h1 h2
        exact Prod.ext (by rw [Prod.fst_neg, h1, Prod.fst_neg, neg_neg]) (by rw [Prod.snd_neg, h2, Prod.snd_neg, neg_neg])
      rw [hcyc_back, hrm_eq, hp_back, hw_back]
    · rintro ⟨⟨a, w', t'⟩, m⟩ hx3
      have hawt := (Finset.mem_product.mp hx3).1
      obtain ⟨ha, hTm, heqv⟩ := hPhi_eqv (a, w', t') hawt m
      dsimp only [Φ]
      rw [dite_eq_left ha, dite_eq_left ha]
      set rm : ℕ := ((if t'.2.2 then 0 else 3) + 4 * m.val) % 6
      set vm : ℤ × ℤ := if m.val = 0 then (triVerts t').1 else if m.val = 1 then (triVerts t').2.1 else (triVerts t').2.2
      have hwt_eq : segWt ((mulZ^[rm]) w') (shiftTri (-(-((mulZ^[rm]) vm))) (0, 0, true)) = segWt w' t' := by
        rw [neg_neg, ← htri_rm t' m]; exact segWt_mulZ_iter rm w' t'
      rw [hwt_eq]; congr 1
      have hqc_eq : quadC x ((cycFace^[m.val]) (triFace (Uc a ha).φ t')).1
            ((cycFace^[m.val]) (triFace (Uc a ha).φ t')).2.1
            ((cycFace^[m.val]) (triFace (Uc a ha).φ t')).2.2 ((mulZ^[rm]) w') =
          triQuadC x (Uc a ha).φ t' w' := by
        have hrm_mod : rm % 3 = m.val := rm_mod3 t'.2.2 m
        have hcancel : ∀ z : ℤ × ℤ, (mulZ^[(6 - rm) % 6]) ((mulZ^[rm]) z) = z := fun z => by
          rw [← Function.iterate_add_apply, ← mulZ_iter_mod6, show ((6 - rm) % 6 + rm) % 6 = 0 by dsimp [rm]; omega]; rfl
        have hstep := triQuadC_mulZ_iter x rm (Uc a ha).φ (fun q => (Uc a ha).φ ((mulZ^[(6 - rm) % 6]) q)) t' w'
          (congrArg (Uc a ha).φ (hcancel _))
          (congrArg (Uc a ha).φ (hcancel _))
          (congrArg (Uc a ha).φ (hcancel _))
        rw [← hstep]; unfold triQuadC
        have hvt := triVerts_mulZTri_iter rm t'
        rcases m with ⟨mv, hmv⟩
        have hmc : mv = 0 ∨ mv = 1 ∨ mv = 2 := by omega
        rcases hmc with rfl | rfl | rfl
        · rw [hvt.1 hrm_mod]; simp only [hcancel, Function.iterate_zero_apply, triFace]
        · rw [hvt.2.1 hrm_mod]; simp only [hcancel, Function.iterate_one, cycFace, triFace]
        · rw [hvt.2.2 hrm_mod]; simp only [hcancel, Function.iterate_succ_apply', Function.iterate_zero_apply, cycFace, triFace]
      exact hqc_eq.symm
  -- Step 2: LHS of `hbij` is `3 * ∑ awt ∈ GoodTri, ...`!
  have hlhs : ∑ x3 ∈ GoodTri ×ˢ (Finset.univ : Finset (Fin 3)),
        (if h : ¬ badBall n x D_s x3.1.1 then
          segWt x3.1.2.1 x3.1.2.2 * triQuadC x (Uc x3.1.1 h).φ x3.1.2.2 x3.1.2.1
        else 0) =
      3 * ∑ awt ∈ GoodTri,
        if h : ¬ badBall n x D_s awt.1 then
          segWt awt.2.1 awt.2.2 * triQuadC x (Uc awt.1 h).φ awt.2.2 awt.2.1
        else 0 := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun awt _ => ?_
    dsimp only
    rw [Fin.sum_univ_three]; ring
  -- Step 3: RHS of `hbij` is `(1/2) * s * A_s * ∑ T ∈ GoodPos, triTrace` via `rotPW` + `quadC_cyclic_sum`!
  have hrhs : 3 * ∑ Tpw ∈ GoodPos ×ˢ touchSet s,
        segWt Tpw.2.2 (shiftTri (-Tpw.2.1) (0, 0, true)) *
          quadC x Tpw.1.1 Tpw.1.2.1 Tpw.1.2.2 Tpw.2.2 =
      (3 / 2 : ℝ) * (s : ℝ) * A_s * ∑ T ∈ GoodPos, triTrace x T.1 T.2.1 T.2.2 := by
    have hrot_sum : ∀ k : ℕ, ∑ Tpw ∈ GoodPos ×ˢ touchSet s,
          segWt Tpw.2.2 (shiftTri (-Tpw.2.1) (0, 0, true)) *
            quadC x Tpw.1.1 Tpw.1.2.1 Tpw.1.2.2 Tpw.2.2 =
        ∑ Tpw ∈ GoodPos ×ˢ touchSet s,
          segWt Tpw.2.2 (shiftTri (-Tpw.2.1) (0, 0, true)) *
            quadC x ((cycFace^[k]) Tpw.1).1 ((cycFace^[k]) Tpw.1).2.1 ((cycFace^[k]) Tpw.1).2.2
              ((mulZ^[2 * k]) Tpw.2.2) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [ih]
        symm
        refine Finset.sum_bij (fun ⟨T, pw⟩ _ => (cycFace T, rotPW pw))
          (fun ⟨T, pw⟩ h => Finset.mem_product.mpr ⟨hGood_cyc T (Finset.mem_product.mp h).1,
            rotPW_mem_touchSet (Finset.mem_product.mp h).2⟩)
          (fun ⟨T1, pw1⟩ _ ⟨T2, pw2⟩ _ h => by
            simp only [Prod.mk.injEq] at h
            have hT : T1 = T2 := by
              have := congrArg (fun T => cycFace (cycFace T)) h.1
              simpa [cycFace] using this
            have hpw : pw1 = pw2 := by
              have := congrArg (fun pw => rotPW (rotPW pw)) h.2
              simpa [rotPW_iter3] using this
            exact Prod.ext hT hpw)
          (fun ⟨T, pw⟩ h => ⟨(cycFace (cycFace T), rotPW (rotPW pw)),
            Finset.mem_product.mpr ⟨hGood_cyc _ (hGood_cyc _ (Finset.mem_product.mp h).1),
              rotPW_mem_touchSet (rotPW_mem_touchSet (Finset.mem_product.mp h).2)⟩,
            by simp only [Prod.mk.injEq, rotPW_iter3, and_true]; rcases T with ⟨i, j, k⟩; rfl⟩)
          fun ⟨T, pw⟩ _ => by
            have hsw : segWt (rotPW pw).2 (shiftTri (-(rotPW pw).1) (0, 0, true)) =
                segWt pw.2 (shiftTri (-pw.1) (0, 0, true)) := rotPW_segWt pw
            dsimp only [rotPW] at hsw ⊢
            rw [hsw]
            have hTc : (cycFace^[k]) (cycFace T) = (cycFace^[k + 1]) T :=
              (Function.iterate_succ_apply cycFace k T).symm
            have hwc : (mulZ^[2 * k]) ((mulZ^[2]) pw.2) = (mulZ^[2 * (k + 1)]) pw.2 := by
              rw [show 2 * (k + 1) = 2 * k + 2 by ring, Function.iterate_add_apply]
            rw [hTc, hwc]
    have h3 := congrArg₂ (· + ·) (hrot_sum 1) (hrot_sum 2)
    have hsum3 : 3 * ∑ Tpw ∈ GoodPos ×ˢ touchSet s,
          segWt Tpw.2.2 (shiftTri (-Tpw.2.1) (0, 0, true)) *
            quadC x Tpw.1.1 Tpw.1.2.1 Tpw.1.2.2 Tpw.2.2 =
        ∑ Tpw ∈ GoodPos ×ˢ touchSet s,
          segWt Tpw.2.2 (shiftTri (-Tpw.2.1) (0, 0, true)) *
            ((3 / 2 : ℝ) * (s : ℝ) * triTrace x Tpw.1.1 Tpw.1.2.1 Tpw.1.2.2) := by
      calc _ = (∑ Tpw ∈ GoodPos ×ˢ touchSet s,
                segWt Tpw.2.2 (shiftTri (-Tpw.2.1) (0, 0, true)) *
                  quadC x Tpw.1.1 Tpw.1.2.1 Tpw.1.2.2 Tpw.2.2) +
              (∑ Tpw ∈ GoodPos ×ˢ touchSet s,
                segWt Tpw.2.2 (shiftTri (-Tpw.2.1) (0, 0, true)) *
                  quadC x ((cycFace^[1]) Tpw.1).1 ((cycFace^[1]) Tpw.1).2.1 ((cycFace^[1]) Tpw.1).2.2
                    ((mulZ^[2 * 1]) Tpw.2.2)) +
              (∑ Tpw ∈ GoodPos ×ˢ touchSet s,
                segWt Tpw.2.2 (shiftTri (-Tpw.2.1) (0, 0, true)) *
                  quadC x ((cycFace^[2]) Tpw.1).1 ((cycFace^[2]) Tpw.1).2.1 ((cycFace^[2]) Tpw.1).2.2
                    ((mulZ^[2 * 2]) Tpw.2.2)) := by linarith only [hrot_sum 1, hrot_sum 2]
        _ = ∑ Tpw ∈ GoodPos ×ˢ touchSet s,
              segWt Tpw.2.2 (shiftTri (-Tpw.2.1) (0, 0, true)) *
                (quadC x Tpw.1.1 Tpw.1.2.1 Tpw.1.2.2 Tpw.2.2 +
                 quadC x Tpw.1.2.1 Tpw.1.2.2 Tpw.1.1 (mulZ (mulZ Tpw.2.2)) +
                 quadC x Tpw.1.2.2 Tpw.1.1 Tpw.1.2.1 (mulZ (mulZ (mulZ (mulZ Tpw.2.2))))) := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun ⟨⟨i, j, k⟩, pw⟩ _ => by
                simp only [cycFace, Function.iterate_succ_apply', Function.iterate_zero_apply]; ring
        _ = _ := by
              refine Finset.sum_congr rfl fun ⟨⟨i, j, k⟩, pw⟩ hTpw => ?_
              have hwq := mem_shellSet_iff.mp (Finset.mem_product.mp
                (Finset.mem_filter.mp (Finset.mem_product.mp hTpw).2).1).2
              rw [quadC_cyclic_sum, hwq]
    rw [hsum3, Finset.sum_product]
    calc ∑ T ∈ GoodPos, ∑ pw ∈ touchSet s,
            segWt pw.2 (shiftTri (-pw.1) (0, 0, true)) *
              ((3 / 2 : ℝ) * (s : ℝ) * triTrace x T.1 T.2.1 T.2.2)
        = ∑ T ∈ GoodPos, (∑ pw ∈ touchSet s, segWt pw.2 (shiftTri (-pw.1) (0, 0, true))) *
            ((3 / 2 : ℝ) * (s : ℝ) * triTrace x T.1 T.2.1 T.2.2) :=
          Finset.sum_congr rfl fun T _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ T ∈ GoodPos, ((3 / 2 : ℝ) * (s : ℝ) * A_s) * triTrace x T.1 T.2.1 T.2.2 :=
          Finset.sum_congr rfl fun T _ => by dsimp [A_s]; ring
      _ = (3 / 2 : ℝ) * (s : ℝ) * A_s * ∑ T ∈ GoodPos, triTrace x T.1 T.2.1 T.2.2 :=
          (Finset.mul_sum _ _ _).symm
  linarith only [hbij, hlhs, hrhs]


end GeoSmoothMellin
