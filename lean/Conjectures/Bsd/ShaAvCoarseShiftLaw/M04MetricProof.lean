import Conjectures.Bsd.ShaAvCoarseShiftLaw.M03bMetricDistortion

/-!
Unconditional proof of MetricKit (existence of canonical adelic metrics for
every Standard Algebraic abelian variety) wired directly onto
Conjectures.Bsd.ShaAvCoarseV1.SAV.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaAV/Metric/{Input,FirstOrder,Weight,Proof}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseShiftLaw

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open PVX AVX Mixed

namespace MetricBuild

/-! ## Raw metric input (Metric.Input) -/

def mulRatio (X : AV) (w : World) (n : ℤ) (x : X.pts) : ℝ :=
  w.v (X.normer n x) * X.toPV.size w (n • x) / X.toPV.size w x ^ (n.natAbs ^ 2)

def addRatio (X : AV) (w : World) (x y : X.pts) : ℝ :=
  w.v (X.para x y) * (X.toPV.size w (x + y) * X.toPV.size w (x - y)) /
    (X.toPV.size w x * X.toPV.size w y) ^ 2

structure MetricInput (X : AV) (w : World) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  dupBounds (x : X.pts) : C⁻¹ ≤ mulRatio X w 2 x ∧ mulRatio X w 2 x ≤ C
  mulBounds (n : ℤ) : ∃ b : ℝ, 1 ≤ b ∧ ∀ x, b⁻¹ ≤ mulRatio X w n x ∧ mulRatio X w n x ≤ b
  addBounds (x y : X.pts) : C⁻¹ ≤ addRatio X w x y ∧ addRatio X w x y ≤ C
  const [Ultra w.v] (x y : X.pts) : X.toPV.chord w x y < C⁻¹ →
    mulRatio X w 2 x = mulRatio X w 2 y
  dup (i : X.ι) (d : X.ι →₀ ℕ) : w.v ((X.dup i).coeff d) ≤ C
  addPoly (i j : X.ι) (d : (X.toPV.prod X.toPV).ι →₀ ℕ) : w.v ((X.addPoly i j).coeff d) ≤ C
  add (x y x' y' : X.pts) :
    X.toPV.chord w (x + y) (x' + y') ≤ C * max (X.toPV.chord w x x') (X.toPV.chord w y y')

lemma exists_metricInput (X : AV) [X.Standard] [X.Algebraic] :
    ∃ c : Slack, ∀ w, MetricInput X w (c.toFun w) := by
  have hXalg : X.toPV.Defined alg := fun _ hg => (Gal.av_defined_alg X hg).toStable
  have hmul_alg (n : ℤ) (i : X.ι) (d : X.ι →₀ ℕ) : (X.mulPoly n i).coeff d ∈ alg := by
    refine Gal.mem_iff_fixed.mpr fun g hg => ?_
    change g.toRingHom _ = _
    rw [← MvPolynomial.coeff_map, mulPoly_map X (Gal.av_defined_alg X hg)]
  have hadd_alg (i j : X.ι) (d : (X.toPV.prod X.toPV).ι →₀ ℕ) : (X.addPoly i j).coeff d ∈ alg := by
    refine Gal.mem_iff_fixed.mpr fun g hg => ?_
    change g.toRingHom _ = _
    rw [← MvPolynomial.coeff_map, addPoly_map X (Gal.av_defined_alg X hg)]
  choose cm hm using fun n : ℤ =>
    exists_distortion X.toPV X.toPV (n.natAbs ^ 2) (n • ·) (X.normer n) (X.mulPoly n)
      hXalg (normer_ne_zero X n)
      (mulPoly_homogeneous X n) (mulPoly_eval X n)
      (hmul_alg n)
  obtain ⟨ca, ha⟩ := exists_distortion (X.toPV.prod X.toPV) (X.toPV.prod X.toPV) 2
    (fun p => (p.1 + p.2, p.1 - p.2)) (fun p => X.para p.1 p.2)
    (fun i => X.addPoly (ofLex i).1 (ofLex i).2)
    (defined_prod hXalg hXalg)
    (fun p => para_ne_zero X p.1 p.2)
    (fun _ => addPoly_homogeneous X _ _)
    (fun p i => (addPoly_eval X p.1 p.2 _ _).trans (mul_assoc _ _ _))
    (fun _ => hadd_alg _ _)
  let c := Sl.mul (Sl.mul (cm 2) ca) (Sl.pow (Sl.arch 2) 2)
  refine ⟨c, fun w => ?_⟩
  have h1m : 1 ≤ (cm 2).toFun w := Sl.one_le _ w
  have h1a : 1 ≤ ca.toFun w := Sl.one_le _ w
  have h1l : 1 ≤ (Sl.arch 2).toFun w := Sl.one_le_arch w 2
  have hc_eq : c.toFun w = (cm 2).toFun w * ca.toFun w * (Sl.arch 2).toFun w ^ 2 := rfl
  have hcm : (cm 2).toFun w ≤ c.toFun w := by
    rw [hc_eq]
    have hsq : 1 ≤ (Sl.arch 2).toFun w ^ 2 := one_le_pow₀ h1l
    calc (cm 2).toFun w
        ≤ (cm 2).toFun w * ca.toFun w := le_mul_of_one_le_right (Sl.nonneg _ _) h1a
      _ ≤ (cm 2).toFun w * ca.toFun w * (Sl.arch 2).toFun w ^ 2 :=
          le_mul_of_one_le_right (by positivity) hsq
  have hca : ca.toFun w ≤ c.toFun w := by
    rw [hc_eq]
    have hsq : 1 ≤ (Sl.arch 2).toFun w ^ 2 := one_le_pow₀ h1l
    calc ca.toFun w
        ≤ (cm 2).toFun w * ca.toFun w := le_mul_of_one_le_left (Sl.nonneg _ _) h1m
      _ ≤ (cm 2).toFun w * ca.toFun w * (Sl.arch 2).toFun w ^ 2 :=
          le_mul_of_one_le_right (by positivity) hsq
  refine ⟨Sl.one_le c w, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨(inv_anti₀ (Sl.pos (cm 2) w) hcm).trans ((hm 2 w).1.lower x),
      ((hm 2 w).1.upper x).trans hcm⟩
  · exact fun n => ⟨_, Sl.one_le (cm n) w, fun x =>
      ⟨(hm n w).1.lower x, (hm n w).1.upper x⟩⟩
  · intro x y
    have hl := (ha w).1.lower (x, y)
    have hu := (ha w).1.upper (x, y)
    rw [size_prod, size_prod] at hl hu
    exact ⟨(inv_anti₀ (Sl.pos ca w) hca).trans hl, hu.trans hca⟩
  · intro _ x y h
    exact (hm 2 w).1.const x y (h.trans_le (inv_anti₀ (Sl.pos (cm 2) w) hcm))
  · exact fun i d => ((hm 2 w).2 i d).trans hcm
  · exact fun i j d => ((ha w).2 (toLex (i, j)) d).trans hca
  · intro x y x' y'
    have hch := (ha w).1.chord (x, y) (x', y')
    have hp := le_chord_prod X.toPV w X.toPV (x + y, x - y) (x' + y', x' - y')
    have hq := chord_prod_le X.toPV w X.toPV (x, y) (x', y')
    have hmax : max (X.toPV.chord w (x + y) (x' + y')) (X.toPV.chord w (x - y) (x' - y')) ≤
        w.loss 2 * (ca.toFun w * (w.loss 2 * max (X.toPV.chord w x x') (X.toPV.chord w y y'))) :=
      hp.trans (mul_le_mul_of_nonneg_left
        (hch.trans (mul_le_mul_of_nonneg_left hq (Sl.nonneg ca w)))
        (W.loss_nonneg w (by norm_num)))
    have hl := Sl.loss_le_arch w 2
    have hM : 0 ≤ max (X.toPV.chord w x x') (X.toPV.chord w y y') :=
      le_max_of_le_left (chord_nonneg X.toPV w x x')
    have hl0 := W.loss_nonneg w (show (0 : ℝ) ≤ 2 by norm_num)
    calc X.toPV.chord w (x + y) (x' + y')
        ≤ max (X.toPV.chord w (x + y) (x' + y')) (X.toPV.chord w (x - y) (x' - y')) := le_max_left _ _
      _ ≤ w.loss 2 * (ca.toFun w * (w.loss 2 * max (X.toPV.chord w x x') (X.toPV.chord w y y'))) := hmax
      _ = ca.toFun w * w.loss 2 ^ 2 * max (X.toPV.chord w x x') (X.toPV.chord w y y') := by ring
      _ ≤ c.toFun w * max (X.toPV.chord w x x') (X.toPV.chord w y y') := by
          rw [hc_eq]
          refine mul_le_mul_of_nonneg_right ?_ hM
          have hsq : w.loss 2 ^ 2 ≤ (Sl.arch 2).toFun w ^ 2 :=
            pow_le_pow_left₀ hl0 hl 2
          calc ca.toFun w * w.loss 2 ^ 2
              ≤ ca.toFun w * (Sl.arch 2).toFun w ^ 2 := mul_le_mul_of_nonneg_left hsq (Sl.nonneg _ _)
            _ ≤ (cm 2).toFun w * (ca.toFun w * (Sl.arch 2).toFun w ^ 2) :=
                le_mul_of_one_le_left (by positivity) h1m
            _ = (cm 2).toFun w * ca.toFun w * (Sl.arch 2).toFun w ^ 2 := by ring

lemma gap_le_of_input {X : AV} {w : World} {C : ℝ} (h : MetricInput X w C) (x y : X.pts) :
    gap X w x y ≤ C * X.toPV.chord w x y :=
  gap_le X w fun z => by simpa [max_eq_left (chord_nonneg X.toPV w x y)] using h.add x z y z

lemma gap_eq_of_input_one {X : AV} {w : World} (h : MetricInput X w 1) (x y : X.pts) :
    gap X w x y = X.toPV.chord w x y :=
  le_antisymm (by simpa using gap_le_of_input h x y) (chord_le_gap X w x y)

/-! ## First-order estimates at good places (Metric.FirstOrder) -/

private lemma size_zero {X : AV} [X.Standard] {w : World} (h : MetricInput X w 1) :
    X.toPV.size w 0 = 1 := by
  have e := h.dupBounds 0
  rw [mulRatio, normer_zero X, smul_zero, map_one, one_mul,
    show (2 : ℤ).natAbs ^ 2 = 4 from rfl] at e
  have hs := size_pos X.toPV w 0
  have heq : X.toPV.size w 0 / X.toPV.size w 0 ^ 4 = 1 :=
    le_antisymm e.2 (by simpa only [inv_one] using e.1)
  rw [div_eq_one_iff_eq (pow_ne_zero 4 hs.ne')] at heq
  nlinarith [sq_nonneg (X.toPV.size w 0 - 1), one_le_size X.toPV w 0]

private abbrev i0 (X : AV) : X.ι := X.toPV.lead 0

private lemma peak_zero {X : AV} [X.Standard] {w : World} (h : MetricInput X w 1) :
    X.toPV.Peak w 0 (i0 X) := by
  simp [PV.Peak, i0, size_zero h]

private lemma peak_of_lt {X : AV} [X.Standard] {w : World} [Ultra w.v]
    (h : MetricInput X w 1) {x : X.pts} (hx : X.toPV.chord w x 0 < 1) :
    X.toPV.Peak w x (i0 X) :=
  peak_of_chord_lt_one (peak_zero h) (by rwa [chord_comm])

private lemma chord_nsmul_zero_le {X : AV} {w : World} [Ultra w.v]
    (h : MetricInput X w 1) (n : ℕ) (x : X.pts) :
    X.toPV.chord w (n • x) 0 ≤ X.toPV.chord w x 0 := by
  simpa [gap_eq_of_input_one h] using gap_nsmul X w n x 0

private lemma small_aff {X : AV} [X.Standard] {w : World} [Ultra w.v]
    (h : MetricInput X w 1) {r : ℝ} (hr : r < 1) (x : Bool × Bool → X.pts)
    (hx : ∀ p, X.toPV.chord w (x p) 0 ≤ r) (hx0 : x (false, false) = 0) (k : X.ι) :
    Small w r (fun p => aff X.toPV (x p) (i0 X) k) where
  base p := peak_aff_le (peak_of_lt h ((hx p).trans_lt hr)) k
  close p := by
    rw [hx0]
    have he := peak_aff_sub_eq (peak_of_lt h ((hx p).trans_lt hr)) (peak_zero h)
    exact (W.le_sup w (aff X.toPV (x p) (i0 X) - aff X.toPV 0 (i0 X)) k).trans (he.le.trans (hx p))

private lemma flat_add {X : AV} [X.Standard] {w : World} [Ultra w.v]
    (h : MetricInput X w 1) {r : ℝ} (hr : r < 1) (x y : Bool × Bool → X.pts)
    (hx : ∀ p, X.toPV.chord w (x p) 0 ≤ r) (hy : ∀ p, X.toPV.chord w (y p) 0 ≤ r)
    (hx0 : x (false, false) = 0) (hy0 : y (false, false) = 0)
    (fx : ∀ k, Flat w r (fun p => aff X.toPV (x p) (i0 X) k))
    (fy : ∀ k, Flat w r (fun p => aff X.toPV (y p) (i0 X) k)) (k : X.ι) :
    Flat w r (fun p => aff X.toPV (x p + y p) (i0 X) k) := by
  have hr0 : 0 ≤ r := (chord_nonneg X.toPV w _ _).trans (hx (false, false))
  have hs (p) : X.toPV.chord w (x p + y p) 0 ≤ r := by
    have e := h.add (x p) (y p) 0 0
    rw [add_zero, one_mul] at e
    exact e.trans (max_le (hx p) (hy p))
  let c p := (X.coord (x p) (i0 X))⁻¹ * (X.coord (y p) (i0 X))⁻¹
  let z p := c p • (X.toPV.prod X.toPV).coord (x p, y p)
  have hz (j) : Flat w r (fun p => z p j) := by
    obtain ⟨⟨j, l⟩, rfl⟩ := toLex.surjective j
    have e : (fun p => z p (toLex (j, l))) =
        (fun p => aff X.toPV (x p) (i0 X) j) * (fun p => aff X.toPV (y p) (i0 X) l) := by
      funext p
      change c p * (X.coord (x p) j * X.coord (y p) l) = aff _ _ _ _ * aff _ _ _ _
      unfold c aff; ring
    rw [e]; exact (fx j).mul (fy l)
  let g (j : X.ι) : Quad := fun p => (X.addPoly j (i0 X)).eval (z p)
  have fg j : Flat w r (g j) := flat_eval hr0 _ (h.addPoly j (i0 X)) z hz
  have eg j p : g j p =
      c p ^ 2 * (X.para (x p) (y p) *
        X.coord (x p + y p) j * X.coord (x p - y p) (i0 X)) := by
    dsimp only [g, z]
    rw [eval_smul (addPoly_homogeneous X _ _), addPoly_eval X]
  have hu : w.v (g (i0 X) (false, false)) = 1 := by
    simp [eg, c, i0, hx0, hy0, para_zero_right X]
  refine (small_aff h hr (fun p => x p + y p) hs (by simp [hx0, hy0]) k).cancel
    (fg (i0 X)) hu ?_
  have e : (fun p => aff X.toPV (x p + y p) (i0 X) k) * g (i0 X) = g k := by
    funext p
    have hn := peak_ne (peak_of_lt h ((hs p).trans_lt hr))
    rw [Pi.mul_apply, eg, eg, aff]
    field_simp
  rw [e]
  exact fg k

private abbrev disp (X : AV) (x : X.pts) := aff X.toPV x (i0 X) - aff X.toPV 0 (i0 X)

private lemma disp_norm {X : AV} [X.Standard] {w : World} [Ultra w.v]
    (h : MetricInput X w 1) {x : X.pts} (hx : X.toPV.chord w x 0 < 1) :
    w.sup (disp X x) = X.toPV.chord w x 0 :=
  peak_aff_sub_eq (peak_of_lt h hx) (peak_zero h)

private lemma disp_add {X : AV} [X.Standard] {w : World} [Ultra w.v]
    (h : MetricInput X w 1) {r : ℝ} (hr : r < 1) {x y : X.pts}
    (hx : X.toPV.chord w x 0 ≤ r) (hy : X.toPV.chord w y 0 ≤ r) :
    w.sup (disp X (x + y) - (disp X x + disp X y)) ≤ r ^ 2 := by
  refine W.sup_le w (sq_nonneg _) fun k => ?_
  let u (p : Bool × Bool) := if p.1 then x else 0
  let v (p : Bool × Bool) := if p.2 then y else 0
  have hu (p) : X.toPV.chord w (u p) 0 ≤ r := by unfold u; split; exact hx; simpa using (chord_nonneg X.toPV w x 0).trans hx
  have hv (p) : X.toPV.chord w (v p) 0 ≤ r := by unfold v; split; exact hy; simpa using (chord_nonneg X.toPV w x 0).trans hx
  have fu (l) : Flat w r (fun p => aff X.toPV (u p) (i0 X) l) :=
    ⟨small_aff h hr u hu rfl l, by simpa [diff, u] using sq_nonneg r⟩
  have fv (l) : Flat w r (fun p => aff X.toPV (v p) (i0 X) l) :=
    ⟨small_aff h hr v hv rfl l, by simpa [diff, v] using sq_nonneg r⟩
  refine le_trans ?_ (flat_add h hr u v hu hv rfl rfl fu fv k).mixed
  apply le_of_eq
  congr 1
  simp [disp, diff, u, v]
  ring

private lemma disp_nsmul {X : AV} [X.Standard] {w : World} [Ultra w.v]
    (h : MetricInput X w 1) (n : ℕ) {x : X.pts} (hx : X.toPV.chord w x 0 < 1) :
    w.sup (disp X (n • x) - (n : ℂ) • disp X x) ≤ X.toPV.chord w x 0 ^ 2 := by
  induction n with
  | zero => simpa [disp] using sq_nonneg (X.toPV.chord w x 0)
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_smul, one_smul,
      show ∀ a b c d : X.ι → ℂ, a - (b + c) = (a - (d + c)) + (d - b) by intros; abel]
    exact (W.sup_add_ultra w _ _).trans
      (max_le (disp_add h hx (chord_nsmul_zero_le h n x) le_rfl) ih)

private lemma chord_nsmul_zero {X : AV} [X.Standard] {w : World} [Ultra w.v]
    (h : MetricInput X w 1) (n : ℕ) (hn : w.v n = 1) {x : X.pts} (hx : X.toPV.chord w x 0 < 1) :
    X.toPV.chord w (n • x) 0 = X.toPV.chord w x 0 := by
  have hd := disp_nsmul h n hx
  have h1 := disp_norm h hx
  have h2 := disp_norm h ((chord_nsmul_zero_le h n x).trans_lt hx)
  rcases eq_or_lt_of_le (chord_nonneg X.toPV w x 0) with he | hp
  · have hx0 : x = 0 := (chord_eq_zero X.toPV w).mp he.symm
    simp [hx0]
  · have hlt : w.sup (disp X (n • x) - (n : ℂ) • disp X x) < w.sup ((n : ℂ) • disp X x) := by
      rw [W.sup_smul, hn, one_mul, h1]
      exact hd.trans_lt (by nlinarith)
    have heq := W.sup_eq_of_sub_lt w hlt
    rw [W.sup_smul, hn, one_mul, h1, h2] at heq
    exact heq

private lemma chord_nsmul_zero_contraction {X : AV} [X.Standard] {w : World} [Ultra w.v]
    (h : MetricInput X w 1) (n : ℕ) {x : X.pts} (hx : X.toPV.chord w x 0 < 1) :
    X.toPV.chord w (n • x) 0 ≤ max (w.v n) (X.toPV.chord w x 0) * X.toPV.chord w x 0 := by
  have hd := disp_nsmul h n hx
  have h1 := disp_norm h hx
  have h2 := disp_norm h ((chord_nsmul_zero_le h n x).trans_lt hx)
  have htri : w.sup (disp X (n • x)) ≤
      max (w.sup (disp X (n • x) - (n : ℂ) • disp X x)) (w.sup ((n : ℂ) • disp X x)) := by
    simpa using W.sup_add_ultra w (disp X (n • x) - (n : ℂ) • disp X x) ((n : ℂ) • disp X x)
  rw [h2, W.sup_smul, h1] at htri
  refine htri.trans (max_le ?_ ?_)
  · exact hd.trans (by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (chord_nonneg X.toPV w x 0))
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (chord_nonneg X.toPV w x 0)

/-! ## Weight construction (Metric.Weight) -/

private lemma fourth_fix {α : Type*} {C : ℝ} (hC : 1 ≤ C)
    (s : α → α) (d : α → ℝ) (hd : ∀ x, C⁻¹ ≤ d x ∧ d x ≤ C) :
    ∃ f : α → ℝ, (∀ x, C⁻¹ ≤ f x ∧ f x ≤ C) ∧ ∀ x, d x * f x ^ 4 = f (s x) := by
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hinv_le : C⁻¹ ≤ C := (inv_le_one_of_one_le₀ hC).trans hC
  let I := Set.Icc C⁻¹ C
  have hmem (a b : ℝ) (ha : C⁻¹ ≤ a ∧ a ≤ C) (hb : C⁻¹ ≤ b ∧ b ≤ C) :
      C⁻¹ ≤ √(√(a / b)) ∧ √(√(a / b)) ≤ C := by
    have hbpos : 0 < b := (inv_pos.mpr hCp).trans_le hb.1
    have hlo : (C⁻¹) ^ 2 ≤ a / b := by
      have : C⁻¹ / C ≤ a / b := div_le_div₀ ((inv_pos.mpr hCp).le.trans ha.1) ha.1 hbpos hb.2
      rwa [show C⁻¹ / C = (C⁻¹) ^ 2 by ring] at this
    have hhi : a / b ≤ C ^ 2 := by
      have : a / b ≤ C / C⁻¹ := div_le_div₀ hCp.le ha.2 (inv_pos.mpr hCp) hb.1
      rwa [show C / C⁻¹ = C ^ 2 by field_simp] at this
    have hs1 : C⁻¹ ≤ √(a / b) := by
      rw [← Real.sqrt_sq (inv_nonneg.mpr hCp.le)]
      exact Real.sqrt_le_sqrt hlo
    have hs2 : √(a / b) ≤ C := by
      rw [← Real.sqrt_sq hCp.le]
      exact Real.sqrt_le_sqrt hhi
    have hlo' : (C⁻¹) ^ 2 ≤ √(a / b) := by
      have : (C⁻¹) ^ 2 ≤ C⁻¹ := by nlinarith [inv_le_one_of_one_le₀ hC, inv_nonneg.mpr hCp.le]
      linarith
    have hhi' : √(a / b) ≤ C ^ 2 := by nlinarith
    constructor
    · rw [← Real.sqrt_sq (inv_nonneg.mpr hCp.le)]
      exact Real.sqrt_le_sqrt hlo'
    · rw [← Real.sqrt_sq hCp.le]
      exact Real.sqrt_le_sqrt hhi'
  let F : (α → I) →o (α → I) :=
    { toFun := fun f x => ⟨√(√((f (s x)).val / d x)), hmem _ _ (f (s x)).property (hd x)⟩
      monotone' := fun _ _ h x =>
        Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
          (div_le_div_of_nonneg_right (h (s x)) ((inv_pos.mpr hCp).trans_le (hd x).1).le)) }
  haveI : Fact (C⁻¹ ≤ C) := ⟨hinv_le⟩
  let f := OrderHom.lfp F
  refine ⟨fun x => (f x).val, fun x => (f x).property, fun x => ?_⟩
  have e : √(√((f (s x)).val / d x)) = (f x).val :=
    congrArg Subtype.val (congrFun F.map_lfp x)
  have hdpos : 0 < d x := (inv_pos.mpr hCp).trans_le (hd x).1
  have hq0 : 0 ≤ (f (s x)).val / d x :=
    div_nonneg ((inv_pos.mpr hCp).trans_le (f (s x)).property.1).le hdpos.le
  have h4 : (f x).val ^ 4 = (f (s x)).val / d x := by
    rw [← e]
    calc (√(√((f (s x)).val / d x))) ^ 4
        = ((√(√((f (s x)).val / d x))) ^ 2) ^ 2 := by ring
      _ = (√((f (s x)).val / d x)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = (f (s x)).val / d x := Real.sq_sqrt hq0
  rw [h4, mul_div_cancel₀ _ hdpos.ne']

private lemma fourth_rigid {α : Type*} (s : α → α) (f : α → ℝ) (B : ℝ)
    (hB : 0 < B) (hb : ∀ x, B⁻¹ ≤ f x ∧ f x ≤ B) (hs : ∀ x, f (s x) = f x ^ 4)
    (x : α) : f x = 1 := by
  have aux (g : α → ℝ) (hu : ∀ x, g x ≤ B) (he : ∀ x, g (s x) = g x ^ 4) : g x ≤ 1 := by
    by_contra! h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B h
    have hi (m : ℕ) : g (s^[m] x) = g x ^ (4 ^ m) := by
      induction m with
      | zero => simp
      | succ m ih => rw [Function.iterate_succ_apply', he, ih, ← pow_mul, ← pow_succ]
    apply (hu (s^[n] x)).not_gt
    rw [hi]
    exact hn.trans_le (pow_le_pow_right₀ h.le (Nat.lt_pow_self (by decide : 1 < 4)).le)
  have hf := aux f (fun x => (hb x).2) hs
  have hi : (f x)⁻¹ ≤ 1 := aux (fun x => (f x)⁻¹)
    (fun y => by
      have hpy : 0 < f y := (inv_pos.mpr hB).trans_le (hb y).1
      have := inv_anti₀ (inv_pos.mpr hB) (hb y).1
      rwa [inv_inv] at this)
    (fun y => by rw [hs, inv_pow])
  have hpx : 0 < f x := (inv_pos.mpr hB).trans_le (hb x).1
  have hge : 1 ≤ f x := by
    have := mul_le_mul_of_nonneg_right hi hpx.le
    rwa [inv_mul_cancel₀ hpx.ne', one_mul] at this
  exact le_antisymm hf hge

private structure DupWeight (X : AV) (w : World) (C : ℝ) (wt : X.pts → ℝ) : Prop where
  one_le : 1 ≤ C
  bound (x : X.pts) : C⁻¹ ≤ wt x * X.toPV.size w x ∧ wt x * X.toPV.size w x ≤ C
  dup (x : X.pts) : w.v (X.normer 2 x) * wt x ^ 4 = wt ((2 : ℤ) • x)

private lemma exists_dupWeight {X : AV} {w : World} {C : ℝ} (h : MetricInput X w C) :
    ∃ wt, DupWeight X w C wt := by
  obtain ⟨f, hb, hf⟩ := fourth_fix h.one_le ((2 : ℤ) • ·) (mulRatio X w 2) h.dupBounds
  refine ⟨fun x => f x / X.toPV.size w x, h.one_le, fun x => ?_, fun x => ?_⟩
  · rw [div_mul_cancel₀ _ (size_pos X.toPV w x).ne']; exact hb x
  · have e := hf x
    rw [mulRatio, show (2 : ℤ).natAbs ^ 2 = 4 from rfl] at e
    have hs1 := (size_pos X.toPV w x).ne'
    have hs2 := (size_pos X.toPV w ((2 : ℤ) • x)).ne'
    have hmul : w.v (X.normer 2 x) * f x ^ 4 / X.toPV.size w x ^ 4 =
        f ((2 : ℤ) • x) / X.toPV.size w ((2 : ℤ) • x) := by
      have : w.v (X.normer 2 x) * X.toPV.size w ((2 : ℤ) • x) / X.toPV.size w x ^ 4 * f x ^ 4 =
          f ((2 : ℤ) • x) := e
      field_simp at this ⊢
      linarith
    simpa [div_pow, mul_div_assoc] using hmul

private lemma dup_pos {X : AV} {w : World} {C : ℝ} {wt : X.pts → ℝ}
    (H : DupWeight X w C wt) (x : X.pts) : 0 < wt x := by
  have hC : 0 < C := zero_lt_one.trans_le H.one_le
  have hmul : 0 < wt x * X.toPV.size w x := (inv_pos.mpr hC).trans_le (H.bound x).1
  exact pos_of_mul_pos_left hmul (size_pos X.toPV w x).le

private lemma dup_corr {X : AV} {w : World} {C : ℝ} {wt : X.pts → ℝ}
    (H : DupWeight X w C wt) (x : X.pts) :
    mulRatio X w 2 x * (wt x * X.toPV.size w x) ^ 4 =
      wt ((2 : ℤ) • x) * X.toPV.size w ((2 : ℤ) • x) := by
  rw [mulRatio, show (2 : ℤ).natAbs ^ 2 = 4 from rfl, mul_pow]
  have hs := (size_pos X.toPV w x).ne'
  rw [show w.v (X.normer 2 x) * X.toPV.size w ((2 : ℤ) • x) / X.toPV.size w x ^ 4 *
        (wt x ^ 4 * X.toPV.size w x ^ 4) =
        (w.v (X.normer 2 x) * wt x ^ 4) * X.toPV.size w ((2 : ℤ) • x) by field_simp,
      H.dup x]

private lemma dup_const {X : AV} {w : World} {C : ℝ} {wt : X.pts → ℝ}
    (H : DupWeight X w C wt) (h : MetricInput X w C) [Ultra w.v] {x y : X.pts}
    (hc : X.toPV.chord w x y < (C ^ 2)⁻¹) :
    wt x * X.toPV.size w x = wt y * X.toPV.size w y := by
  have hC : 0 < C := zero_lt_one.trans_le H.one_le
  let A := {p : X.pts × X.pts // gap X w p.1 p.2 < C⁻¹}
  let s (p : A) : A :=
    ⟨((2 : ℤ) • p.val.1, (2 : ℤ) • p.val.2), (gap_zsmul X w 2 _ _).trans_lt p.property⟩
  have hxy : gap X w x y < C⁻¹ := by
    calc gap X w x y ≤ C * X.toPV.chord w x y := gap_le_of_input h x y
      _ < C * (C ^ 2)⁻¹ := mul_lt_mul_of_pos_left hc hC
      _ = C⁻¹ := by field_simp
  apply (div_eq_one_iff_eq (mul_pos (dup_pos H y) (size_pos X.toPV w y)).ne').mp
  refine fourth_rigid s
    (fun p => wt p.val.1 * X.toPV.size w p.val.1 / (wt p.val.2 * X.toPV.size w p.val.2))
    (C ^ 2) (pow_pos hC 2) ?_ ?_ ⟨(x, y), hxy⟩
  · rintro ⟨⟨x', y'⟩, -⟩
    have hx' := H.bound x'
    have hy' := H.bound y'
    have hpy : 0 < wt y' * X.toPV.size w y' := (inv_pos.mpr hC).trans_le hy'.1
    constructor
    · change (C ^ 2)⁻¹ ≤ _ / _
      rw [show (C ^ 2)⁻¹ = C⁻¹ / C by ring]
      exact div_le_div₀ ((inv_pos.mpr hC).le.trans hx'.1) hx'.1 hpy hy'.2
    · change _ / _ ≤ C ^ 2
      rw [show C ^ 2 = C / C⁻¹ by field_simp]
      exact div_le_div₀ hC.le hx'.2 (inv_pos.mpr hC) hy'.1
  · rintro ⟨⟨x', y'⟩, hp⟩
    have he := h.const x' y' ((chord_le_gap X w x' y').trans_lt hp)
    change wt ((2 : ℤ) • x') * X.toPV.size w ((2 : ℤ) • x') /
        (wt ((2 : ℤ) • y') * X.toPV.size w ((2 : ℤ) • y')) = _
    rw [← dup_corr H x', ← dup_corr H y', he, div_pow]
    have hpos_m : 0 < mulRatio X w 2 y' := (inv_pos.mpr hC).trans_le (h.dupBounds y').1
    rw [mul_div_mul_left _ _ hpos_m.ne']

private lemma dup_zero {X : AV} [X.Standard] {w : World} {C : ℝ} {wt : X.pts → ℝ}
    (H : DupWeight X w C wt) : wt 0 = 1 := by
  have e := H.dup 0
  rw [normer_zero X, smul_zero, map_one, one_mul] at e
  have hp := dup_pos H 0
  have heq : wt 0 ^ 3 = 1 := by
    apply mul_right_cancel₀ hp.ne'
    simpa [pow_succ] using e
  nlinarith [sq_nonneg (wt 0 - 1)]

private lemma dup_para {X : AV} [X.Standard] {w : World} {C : ℝ} {wt : X.pts → ℝ}
    (H : DupWeight X w C wt) (h : MetricInput X w C) (x y : X.pts) :
    w.v (X.para x y) * wt x ^ 2 * wt y ^ 2 = wt (x + y) * wt (x - y) := by
  have hC : 0 < C := zero_lt_one.trans_le H.one_le
  apply (div_eq_one_iff_eq (mul_pos (dup_pos H _) (dup_pos H _)).ne').mp
  refine fourth_rigid (fun p : X.pts × X.pts => ((2 : ℤ) • p.1, (2 : ℤ) • p.2))
    (fun p => w.v (X.para p.1 p.2) * wt p.1 ^ 2 * wt p.2 ^ 2 /
      (wt (p.1 + p.2) * wt (p.1 - p.2)))
    (C ^ 7) (pow_pos hC 7) ?_ ?_ (x, y)
  · rintro ⟨a, b⟩
    have hb := h.addBounds a b
    have ha := H.bound a
    have hb' := H.bound b
    have hab := H.bound (a + b)
    have ham := H.bound (a - b)
    have hs_pos : 0 < X.toPV.size w a * X.toPV.size w b := mul_pos (size_pos X.toPV w a) (size_pos X.toPV w b)
    have hs'_pos : 0 < X.toPV.size w (a + b) * X.toPV.size w (a - b) :=
      mul_pos (size_pos X.toPV w (a + b)) (size_pos X.toPV w (a - b))
    have hpa : 0 < wt a * X.toPV.size w a := mul_pos (dup_pos H a) (size_pos X.toPV w a)
    have hpb : 0 < wt b * X.toPV.size w b := mul_pos (dup_pos H b) (size_pos X.toPV w b)
    have hpab : 0 < wt (a + b) * X.toPV.size w (a + b) := mul_pos (dup_pos H (a + b)) (size_pos X.toPV w (a + b))
    have hpam : 0 < wt (a - b) * X.toPV.size w (a - b) := mul_pos (dup_pos H (a - b)) (size_pos X.toPV w (a - b))
    have hs1 := (size_pos X.toPV w a).ne'
    have hs2 := (size_pos X.toPV w b).ne'
    have hs3 := (size_pos X.toPV w (a + b)).ne'
    have hs4 := (size_pos X.toPV w (a - b)).ne'
    have hw3 := (dup_pos H (a + b)).ne'
    have hw4 := (dup_pos H (a - b)).ne'
    have hwt_eq : w.v (X.para a b) * wt a ^ 2 * wt b ^ 2 / (wt (a + b) * wt (a - b)) =
        addRatio X w a b * ((wt a * X.toPV.size w a) ^ 2 * (wt b * X.toPV.size w b) ^ 2) /
          ((wt (a + b) * X.toPV.size w (a + b)) * (wt (a - b) * X.toPV.size w (a - b))) := by
      unfold addRatio; field_simp
    rw [hwt_eq]
    have hp_num : 0 < (wt a * X.toPV.size w a) ^ 2 * (wt b * X.toPV.size w b) ^ 2 := by positivity
    have hp_den : 0 < (wt (a + b) * X.toPV.size w (a + b)) * (wt (a - b) * X.toPV.size w (a - b)) := by positivity
    constructor
    · have hlo_num : C⁻¹ ^ 4 ≤ (wt a * X.toPV.size w a) ^ 2 * (wt b * X.toPV.size w b) ^ 2 := by
        have h1 : C⁻¹ ^ 2 ≤ (wt a * X.toPV.size w a) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hC.le) ha.1 2
        have h2 : C⁻¹ ^ 2 ≤ (wt b * X.toPV.size w b) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hC.le) hb'.1 2
        calc C⁻¹ ^ 4 = C⁻¹ ^ 2 * C⁻¹ ^ 2 := by ring
          _ ≤ _ := mul_le_mul h1 h2 (by positivity) (by positivity)
      have hhi_den : (wt (a + b) * X.toPV.size w (a + b)) * (wt (a - b) * X.toPV.size w (a - b)) ≤ C ^ 2 := by
        calc _ ≤ C * C := mul_le_mul hab.2 ham.2 (by positivity) hC.le
          _ = C ^ 2 := by ring
      have h1 : C⁻¹ ^ 5 ≤ addRatio X w a b * ((wt a * X.toPV.size w a) ^ 2 * (wt b * X.toPV.size w b) ^ 2) := by
        calc C⁻¹ ^ 5 = C⁻¹ * C⁻¹ ^ 4 := by ring
          _ ≤ _ := mul_le_mul hb.1 hlo_num (by positivity) ((inv_nonneg.mpr hC.le).trans hb.1)
      have h2 := div_le_div₀ (mul_nonneg ((inv_nonneg.mpr hC.le).trans hb.1) hp_num.le) h1 hp_den hhi_den
      rwa [show C⁻¹ ^ 5 / C ^ 2 = (C ^ 7)⁻¹ by field_simp] at h2
    · have hhi_num : (wt a * X.toPV.size w a) ^ 2 * (wt b * X.toPV.size w b) ^ 2 ≤ C ^ 4 := by
        have h1 : (wt a * X.toPV.size w a) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ hpa.le ha.2 2
        have h2 : (wt b * X.toPV.size w b) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ hpb.le hb'.2 2
        calc _ ≤ C ^ 2 * C ^ 2 := mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = C ^ 4 := by ring
      have hlo_den : C⁻¹ ^ 2 ≤ (wt (a + b) * X.toPV.size w (a + b)) * (wt (a - b) * X.toPV.size w (a - b)) := by
        calc C⁻¹ ^ 2 = C⁻¹ * C⁻¹ := by ring
          _ ≤ _ := mul_le_mul hab.1 ham.1 (by positivity) hpab.le
      have h1 : addRatio X w a b * ((wt a * X.toPV.size w a) ^ 2 * (wt b * X.toPV.size w b) ^ 2) ≤ C ^ 5 := by
        calc _ ≤ C * C ^ 4 := mul_le_mul hb.2 hhi_num hp_num.le hC.le
          _ = C ^ 5 := by ring
      have h2 := div_le_div₀ (by positivity) h1 (by positivity) hlo_den
      rwa [show C ^ 5 / C⁻¹ ^ 2 = C ^ 7 by field_simp] at h2
  · rintro ⟨a, b⟩
    simp only [← smul_add, ← smul_sub]
    have e := congrArg w.v (para_zsmul X 2 a b)
    rw [show (2 : ℤ).natAbs ^ 2 = 4 from rfl] at e
    simp only [map_mul, map_pow] at e
    have hda := H.dup a
    have hdb := H.dup b
    have hdab := H.dup (a + b)
    have hdam := H.dup (a - b)
    have hp1 := (dup_pos H (a + b)).ne'
    have hp2 := (dup_pos H (a - b)).ne'
    have hp3 := (dup_pos H ((2 : ℤ) • (a + b))).ne'
    have hp4 := (dup_pos H ((2 : ℤ) • (a - b))).ne'
    have hn1 := w.v.pos (normer_ne_zero X 2 (a + b))
    have hn2 := w.v.pos (normer_ne_zero X 2 (a - b))
    rw [← hda, ← hdb, ← hdab, ← hdam]
    field_simp
    linear_combination (wt a ^ 8 * wt b ^ 8) * e

private lemma dup_normer {X : AV} [X.Standard] {w : World} {C : ℝ} {wt : X.pts → ℝ}
    (H : DupWeight X w C wt) (h : MetricInput X w C) (n : ℤ) (x : X.pts) :
    w.v (X.normer n x) * wt x ^ (n.natAbs ^ 2) = wt (n • x) := by
  obtain ⟨b, hb, he⟩ := h.mulBounds n
  let d := n.natAbs ^ 2
  have hC : 0 < C := zero_lt_one.trans_le H.one_le
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  apply (div_eq_one_iff_eq (dup_pos H _).ne').mp
  refine fourth_rigid ((2 : ℤ) • ·)
    (fun x => w.v (X.normer n x) * wt x ^ d / wt (n • x))
    (b * C ^ d * C) (by positivity) ?_ ?_ x
  · intro y
    have hy := he y
    have hby := H.bound y
    have hbn := H.bound (n • y)
    have hpy : 0 < wt y * X.toPV.size w y := mul_pos (dup_pos H y) (size_pos X.toPV w y)
    have hpn : 0 < wt (n • y) * X.toPV.size w (n • y) := mul_pos (dup_pos H (n • y)) (size_pos X.toPV w (n • y))
    have hsy := (size_pos X.toPV w y).ne'
    have hsn := (size_pos X.toPV w (n • y)).ne'
    have hwn := (dup_pos H (n • y)).ne'
    have heq : w.v (X.normer n y) * wt y ^ d / wt (n • y) =
        mulRatio X w n y * (wt y * X.toPV.size w y) ^ d / (wt (n • y) * X.toPV.size w (n • y)) := by
      unfold mulRatio; change _ = _ / X.toPV.size w y ^ d * _ / _; field_simp; ring
    rw [heq]
    have hpd : 0 < (wt y * X.toPV.size w y) ^ d := pow_pos hpy d
    constructor
    · have hl := pow_le_pow_left₀ (inv_nonneg.mpr hC.le) hby.1 d
      rw [inv_pow] at hl
      have h1 : b⁻¹ * (C ^ d)⁻¹ ≤ mulRatio X w n y * (wt y * X.toPV.size w y) ^ d :=
        mul_le_mul hy.1 hl (by positivity) ((inv_nonneg.mpr hb0.le).trans hy.1)
      have h2 := div_le_div₀ (mul_nonneg ((inv_nonneg.mpr hb0.le).trans hy.1) (pow_nonneg hpy.le d)) h1 hpn hbn.2
      rwa [show b⁻¹ * (C ^ d)⁻¹ / C = (b * C ^ d * C)⁻¹ by field_simp] at h2
    · have hu := pow_le_pow_left₀ hpy.le hby.2 d
      have h1 : mulRatio X w n y * (wt y * X.toPV.size w y) ^ d ≤ b * C ^ d :=
        mul_le_mul hy.2 hu hpd.le hb0.le
      have h2 := div_le_div₀ (by positivity) h1 (inv_pos.mpr hC) hbn.1
      rwa [show b * C ^ d / C⁻¹ = b * C ^ d * C by field_simp] at h2
  · intro y
    have e := congrArg (fun m => w.v (X.normer m y)) (mul_comm n 2)
    simp only [normer_mul X, show (2 : ℤ).natAbs ^ 2 = 4 from rfl, map_mul, map_pow] at e
    rw [smul_comm n, ← H.dup y, ← H.dup (n • y)]
    have hp1 := (dup_pos H (n • y)).ne'
    have hn1 := (w.v.pos (normer_ne_zero X 2 (n • y))).ne'
    rw [div_pow]
    field_simp
    symm
    calc w.v (X.normer 2 (n • y)) * w.v (X.normer n y) ^ 4 * (wt y ^ d) ^ 4
        = (w.v (X.normer 2 (n • y)) * w.v (X.normer n y) ^ 4) * wt y ^ (4 * d) := by
          rw [← pow_mul, mul_comm d 4]
      _ = (w.v (X.normer n ((2 : ℤ) • y)) * w.v (X.normer 2 y) ^ d) * wt y ^ (4 * d) := by rw [e]
      _ = w.v (X.normer n ((2 : ℤ) • y)) * (w.v (X.normer 2 y) * wt y ^ 4) ^ d := by
          rw [mul_pow, ← pow_mul]; ring

/-! ## Proof of MetricKit -/

private lemma approx_inv (w : World) [Ultra w.v] (n : ℕ) (hn : w.v n = 1) :
    ∃ a m : ℕ, n * a = m + 1 ∧ w.v m < 1 := by
  cases w with
  | inf g => exact (W.not_ultra g inferInstance).elim
  | @fin p e =>
    letI : Fact p.val.Prime := ⟨p.property⟩
    have hnd := (W.v_nat_unit e n).mp hn
    have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => hnd (h.symm ▸ dvd_zero _)
    have hpow := Nat.ModEq.pow_totient (p.property.coprime_iff_not_dvd.mpr hnd).symm
    have ht := Nat.totient_pos.mpr p.property.pos
    have hm := pow_pos hn0 p.val.totient
    refine ⟨n ^ (p.val.totient - 1), n ^ p.val.totient - 1, ?_, ?_⟩
    · rw [← pow_succ', Nat.sub_add_cancel ht, Nat.sub_add_cancel hm]
    · have hd := (Nat.modEq_iff_dvd' hm).mp hpow.symm
      refine lt_of_le_of_ne (W.ultra_nat _ _) ?_
      exact fun h => (W.v_nat_unit e _).mp h (by exact_mod_cast hd)

private lemma surj_of_input {X : AV} [X.Standard] {w : World} [Ultra w.v]
    (h : MetricInput X w 1) (n : ℕ) (hn : w.v n = 1) (x : X.pts)
    (hx : X.toPV.chord w x 0 < 1) :
    ∃ y : X.pts, X.toPV.chord w y 0 < 1 ∧ n • y = x := by
  obtain ⟨a, m, ha, hm⟩ := approx_inv w n hn
  let r := X.toPV.chord w x 0
  let f (y : X.pts) := x - m • y
  have hf y (hy : X.toPV.chord w y 0 ≤ r) : X.toPV.chord w (f y) 0 ≤ r := by
    have he := gap_sub X w x (m • y) 0 0
    simp only [sub_zero, gap_eq_of_input_one h] at he
    exact he.trans (max_le le_rfl ((chord_nsmul_zero_le h m y).trans hy))
  have hc y z (hy : X.toPV.chord w y 0 ≤ r) (hz : X.toPV.chord w z 0 ≤ r) :
      X.toPV.chord w (f y) (f z) ≤ max (w.v m) r * X.toPV.chord w y z := by
    have ed : X.toPV.chord w (y - z) 0 = X.toPV.chord w y z := by
      rw [← gap_eq_of_input_one h, gap_sub_zero, gap_eq_of_input_one h]
    have hr : X.toPV.chord w (y - z) 0 ≤ r := by
      rw [ed]
      exact (chord_triangle_ultra X.toPV w y 0 z).trans
        (max_le hy ((chord_comm X.toPV w 0 z).le.trans hz))
    rw [chord_comm, ← gap_eq_of_input_one h,
      gap_eq X w (show f z - f y = m • (y - z) - 0 by unfold f; rw [smul_sub]; abel),
      gap_eq_of_input_one h]
    have hc1 := chord_nsmul_zero_contraction h m (hr.trans_lt hx)
    rw [ed] at hc1 hr
    exact hc1.trans (mul_le_mul_of_nonneg_right (max_le_max_left (w.v m) hr)
      (chord_nonneg X.toPV w y z))
  obtain ⟨y, hy, he⟩ := chord_fixedPoint X.toPV w 0 (chord_nonneg X.toPV w x 0) hx
    (le_max_of_le_left (w.v.nonneg _)) (max_lt hm hx) f hf hc
  refine ⟨a • y, (chord_nsmul_zero_le h a y).trans_lt (hy.trans_lt hx), ?_⟩
  rw [← mul_smul, ha, add_smul, one_smul, add_comm]
  exact (sub_eq_iff_eq_add.mp he).symm

private lemma finish_input {X : AV} [X.Standard] {w : World} {C : ℝ}
    (h : MetricInput X w C) : ∃ wt, X.MetricLaws w (C ^ 2) wt := by
  obtain ⟨wt, H⟩ := exists_dupWeight h
  have hC : C ≤ C ^ 2 := by nlinarith [h.one_le]
  have h1 (h' : C ^ 2 = 1) : MetricInput X w 1 := by
    have hCeq : C = 1 := by nlinarith [h.one_le]
    rwa [hCeq] at h
  exact ⟨wt, {
    one_le := h.one_le.trans hC
    pos := dup_pos H
    zero := dup_zero H
    upper x := (H.bound x).2.trans hC
    lower x := (inv_anti₀ (zero_lt_one.trans_le h.one_le) hC).trans (H.bound x).1
    normer := dup_normer H h
    para := dup_para H h
    const := fun _ _ => dup_const H h
    dup i d := (h.dup i d).trans hC
    addPoly i j d := (h.addPoly i j d).trans hC
    add x y a b := (h.add x y a b).trans
      (mul_le_mul_of_nonneg_right hC (le_max_of_le_left (chord_nonneg X.toPV w x a)))
    nsmul := fun h' n hn _ => chord_nsmul_zero (h1 h') n hn
    surj := fun h' => surj_of_input (h1 h')
  }⟩

theorem metricKit_uncond : MetricKit where
  exists_laws X _ _ := by
    obtain ⟨c, h⟩ := exists_metricInput X
    exact ⟨Sl.pow c 2, fun w => finish_input (h w)⟩

end MetricBuild

end Conjectures.Bsd.ShaAvCoarseShiftLaw
