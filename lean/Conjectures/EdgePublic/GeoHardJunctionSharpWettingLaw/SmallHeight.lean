import Mathlib
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.Defs

/-!
  Small-height finite-chain boundary value problem (V08 section 2):
  `L(v, w)`, strong convexity and upper quadratic bound, existence/uniqueness/interiority
  of `finMin a b m` and `finE a b m`, Euler-Lagrange equation, Green-kernel bounds for
  the tridiagonal Hessian, exponential decay `|v_i| <= C(|a| q^i + |b| q^{m-i})`,
  differentiability of `finMin` and `finE`, `-d_{12} E_m >= 1/(3^m - 3^{-m})`,
  and `(U13)` `d_{22} E_n(a, c) = 1/2 + O(n q^{2n} + c^2)`.
-/

namespace GeoHardJunction

open Filter Topology

/-! ### Enlarged box, edge Lagrangian `L`, derivatives, and strong convexity -/

noncomputable def δ₁ : ℝ := 1 / 16

noncomputable def kFun (t : ℝ) : ℝ := (3 : ℝ) / 8 / ((1 - t ^ 2) * rr t)

noncomputable def gFun (t : ℝ) : ℝ := t / rr t

noncomputable def fNonlin (t : ℝ) : ℝ := gFun t - t

noncomputable def edgeL (v w : ℝ) : ℝ :=
  (v ^ 2 + w ^ 2) / 2 + (3 : ℝ) / 8 * (rr (v + w) - 1)

noncomputable def edgeL0 (v w : ℝ) : ℝ :=
  (v ^ 2 + w ^ 2) / 2 - (3 : ℝ) / 16 * (v + w) ^ 2

noncomputable def dL1 (v w : ℝ) : ℝ := v - (3 : ℝ) / 8 * gFun (v + w)

noncomputable def dL2 (v w : ℝ) : ℝ := w - (3 : ℝ) / 8 * gFun (v + w)

lemma δ₀_lt_δ₁ : δ₀ < δ₁ := by unfold δ₀ δ₁; norm_num

lemma δ₀_pos : 0 < δ₀ := by unfold δ₀; norm_num

lemma δ₁_pos : 0 < δ₁ := by unfold δ₁; norm_num

lemma rr_pos_of_abs_le {t : ℝ} (ht : |t| ≤ 1 / 8) : 0 < rr t :=
  Real.sqrt_pos.mpr (by nlinarith only [sq_abs t, abs_nonneg t, ht])

lemma rr_ge_of_abs_le {t : ℝ} (ht : |t| ≤ 1 / 8) : 99 / 100 ≤ rr t := by
  have h1 : (99 / 100 : ℝ) ^ 2 ≤ 1 - t ^ 2 := by nlinarith only [sq_abs t, abs_nonneg t, ht]
  exact (Real.le_sqrt (by norm_num) (by nlinarith only [sq_abs t, abs_nonneg t, ht])).mpr h1

lemma rr_le_one (t : ℝ) : rr t ≤ 1 :=
  Real.sqrt_le_one.mpr (by linarith [sq_nonneg t])

lemma kFun_bounds {t : ℝ} (ht : |t| ≤ 1 / 8) :
    (3 : ℝ) / 8 ≤ kFun t ∧ kFun t ≤ 2 / 5 ∧ kFun t - 3 / 8 ≤ (3 / 5) * t ^ 2 := by
  have hpos1 : 0 < 1 - t ^ 2 := by nlinarith only [sq_abs t, abs_nonneg t, ht]
  have hrr_pos : 0 < rr t := rr_pos_of_abs_le ht
  have hrr_lo : 99 / 100 ≤ rr t := rr_ge_of_abs_le ht
  have hden_pos : 0 < (1 - t ^ 2) * rr t := mul_pos hpos1 hrr_pos
  have hden_le1 : (1 - t ^ 2) * rr t ≤ 1 := by
    nlinarith only [hpos1, hrr_pos, rr_le_one t, sq_nonneg t]
  have hden_lo : (63 / 64 : ℝ) * (99 / 100) ≤ (1 - t ^ 2) * rr t := by
    have h1 : 63 / 64 ≤ 1 - t ^ 2 := by nlinarith only [sq_abs t, abs_nonneg t, ht]
    nlinarith only [h1, hrr_lo]
  have hlo : (3 : ℝ) / 8 ≤ kFun t := by
    unfold kFun; rw [le_div_iff₀ hden_pos]; linarith
  have hhi : kFun t ≤ 2 / 5 := by
    unfold kFun; rw [div_le_iff₀ hden_pos]; nlinarith only [hden_lo]
  have hquad : kFun t - 3 / 8 ≤ (3 / 5) * t ^ 2 := by
    unfold kFun
    have ht2 : t ^ 2 ≤ 1 / 64 := by nlinarith only [sq_abs t, abs_nonneg t, ht]
    have ht4 : t ^ 4 ≤ (1 / 64 : ℝ) ^ 2 := by nlinarith only [ht2, sq_nonneg t]
    have h1 : 1 - (1 - t ^ 2) * rr t ≤ (3 / 2) * t ^ 2 := by
      have hrr_lb : 1 - t ^ 2 / 2 - t ^ 4 / 2 ≤ rr t := by
        have hnn : 0 ≤ 1 - t ^ 2 / 2 - t ^ 4 / 2 := by nlinarith only [ht2, ht4]
        rw [← Real.sqrt_sq hnn]; unfold rr; apply Real.sqrt_le_sqrt
        have hid : (1 - t ^ 2) - (1 - t ^ 2 / 2 - t ^ 4 / 2) ^ 2 =
            t ^ 4 * (3 / 4 - t ^ 2 / 2 - t ^ 4 / 4) := by ring
        have hfac : 0 ≤ 3 / 4 - t ^ 2 / 2 - t ^ 4 / 4 := by nlinarith only [ht2, ht4]
        nlinarith only [hid, hfac, sq_nonneg (t ^ 2)]
      have hmul : (1 - t ^ 2) * (1 - t ^ 2 / 2 - t ^ 4 / 2) ≤ (1 - t ^ 2) * rr t :=
        mul_le_mul_of_nonneg_left hrr_lb hpos1.le
      nlinarith only [hmul, sq_nonneg (t ^ 3)]
    have h2 : (3 / 8 : ℝ) / ((1 - t ^ 2) * rr t) - 3 / 8 =
        (3 / 8) * (1 - (1 - t ^ 2) * rr t) / ((1 - t ^ 2) * rr t) := by
      field_simp [hden_pos.ne']
    rw [h2, div_le_iff₀ hden_pos]
    nlinarith only [h1, hden_lo, sq_nonneg t]
  exact ⟨hlo, hhi, hquad⟩

lemma hasDerivAt_rr {t : ℝ} (ht : |t| < 1) : HasDerivAt rr (-t / rr t) t := by
  have hpos : 0 < 1 - t ^ 2 := by nlinarith only [sq_abs t, abs_nonneg t, ht]
  have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).sqrt hpos.ne'
  have h2 : HasDerivAt rr ((0 - (2 : ℕ) * t ^ (2 - 1)) / (2 * √(1 - t ^ 2))) t := h1
  exact h2.congr_deriv (by unfold rr; norm_num; ring)

lemma hasDerivAt_gFun {t : ℝ} (ht : |t| < 1) :
    HasDerivAt gFun (1 / ((1 - t ^ 2) * rr t)) t := by
  have hpos : 0 < 1 - t ^ 2 := by nlinarith only [sq_abs t, abs_nonneg t, ht]
  have hrr_ne : rr t ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have h1 := (hasDerivAt_id t).div (hasDerivAt_rr ht) hrr_ne
  refine h1.congr_deriv ?_
  have hsq : rr t ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hpos.le
  simp only [id_eq]
  field_simp [hrr_ne, hpos.ne']; rw [hsq]; ring

lemma hasDerivAt_three_eighths_gFun {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (fun s => (3 : ℝ) / 8 * gFun s) (kFun t) t := by
  exact ((hasDerivAt_gFun ht).const_mul ((3 : ℝ) / 8)).congr_deriv (by unfold kFun; ring)

lemma hasDerivAt_fNonlin {t : ℝ} (ht : |t| < 1) :
    HasDerivAt fNonlin (1 / ((1 - t ^ 2) * rr t) - 1) t :=
  (hasDerivAt_gFun ht).sub (hasDerivAt_id t)

lemma fNonlin_zero : fNonlin 0 = 0 := by simp [fNonlin, gFun, rr_zero]

lemma fNonlin_neg (t : ℝ) : fNonlin (-t) = -fNonlin t := by
  simp [fNonlin, gFun, rr_neg]; ring

lemma fNonlin_mono : MonotoneOn fNonlin (Set.Icc (-(1 / 8) : ℝ) (1 / 8)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
  · intro t ht
    exact (hasDerivAt_fNonlin (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])).continuousAt.continuousWithinAt
  · intro t ht
    have ht' := interior_subset ht
    exact (hasDerivAt_fNonlin (by rw [abs_lt]; constructor <;> linarith [ht'.1, ht'.2])).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' := interior_subset ht
    have hab : |t| ≤ 1 / 8 := abs_le.mpr ht'
    rw [(hasDerivAt_fNonlin (by linarith)).deriv]
    have hk := (kFun_bounds hab).1
    unfold kFun at hk
    rw [show (3 : ℝ) / 8 / ((1 - t ^ 2) * rr t) = (3 / 8) * (1 / ((1 - t ^ 2) * rr t)) by ring] at hk
    linarith

lemma fNonlin_abs_le {t : ℝ} (ht : |t| ≤ 1 / 8) : |fNonlin t| ≤ (3 / 5) * |t| ^ 3 := by
  have haux : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 8 → 0 ≤ fNonlin s ∧ fNonlin s ≤ (3 / 5) * s ^ 3 := by
    intro s hs0 hs1
    constructor
    · rw [← fNonlin_zero]
      exact fNonlin_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith, hs1⟩ hs0
    · let ψ : ℝ → ℝ := fun u => (3 / 5) * u ^ 3 - fNonlin u
      have hψd : ∀ u ∈ Set.Icc (0 : ℝ) s,
          HasDerivAt ψ ((9 / 5) * u ^ 2 - (1 / ((1 - u ^ 2) * rr u) - 1)) u := by
        intro u hu
        have h1 := ((hasDerivAt_pow 3 u).const_mul ((3 : ℝ) / 5)).sub
          (hasDerivAt_fNonlin (by rw [abs_of_nonneg hu.1]; linarith [hu.2]))
        convert h1 using 1; ring
      have hψnn : ∀ u ∈ Set.Icc (0 : ℝ) s, 0 ≤ (9 / 5) * u ^ 2 - (1 / ((1 - u ^ 2) * rr u) - 1) := by
        intro u hu
        have hkq := (kFun_bounds (by rw [abs_of_nonneg hu.1]; linarith [hu.2])).2.2
        unfold kFun at hkq
        have hrew : (3 : ℝ) / 8 / ((1 - u ^ 2) * rr u) = (3 / 8) * (1 / ((1 - u ^ 2) * rr u)) := by ring
        rw [hrew] at hkq; nlinarith only [hkq]
      have hmono : ψ 0 ≤ ψ s := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
        (fun u hu => (hψd u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hψd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by rw [(hψd u (interior_subset hu)).deriv]; exact hψnn u (interior_subset hu))
        (Set.left_mem_Icc.mpr hs0) (Set.right_mem_Icc.mpr hs0) hs0
      dsimp [ψ] at hmono; rw [fNonlin_zero] at hmono; linarith
  rcases le_or_gt 0 t with h | h
  · have := haux t h (by rwa [abs_of_nonneg h] at ht)
    rw [abs_of_nonneg this.1, abs_of_nonneg h]; exact this.2
  · have hres := haux (-t) (by linarith) (by rwa [abs_of_neg h] at ht)
    rw [fNonlin_neg] at hres
    rw [abs_of_nonpos (by linarith [hres.1]), abs_of_neg h]; exact hres.2

lemma gFun_diff_bounds {s t : ℝ} (hs : |s| ≤ 1 / 8) (ht : |t| ≤ 1 / 8) :
    |gFun s - gFun t| ≤ (16 / 15) * |s - t| ∧
    |gFun s - gFun t - (8 / 3) * kFun t * (s - t)| ≤ (1 / 2) * (s - t) ^ 2 := by
  have hk_range : ∀ u ∈ Set.Icc (-(1 / 8) : ℝ) (1 / 8),
      1 ≤ 1 / ((1 - u ^ 2) * rr u) ∧ 1 / ((1 - u ^ 2) * rr u) ≤ 16 / 15 := by
    intro u hu
    have hk := kFun_bounds (abs_le.mpr hu)
    unfold kFun at hk
    have hrew : (3 : ℝ) / 8 / ((1 - u ^ 2) * rr u) = (3 / 8) * (1 / ((1 - u ^ 2) * rr u)) := by ring
    rw [hrew] at hk; exact ⟨by linarith, by linarith⟩
  have h1 : |gFun s - gFun t| ≤ (16 / 15) * |s - t| := by
    have haux : ∀ a b : ℝ, -(1 / 8) ≤ a → a ≤ b → b ≤ 1 / 8 →
        gFun b - gFun a ≤ (16 / 15) * (b - a) ∧ 0 ≤ gFun b - gFun a := by
      intro a b ha hab hb
      have hd : ∀ u ∈ Set.Icc a b, HasDerivAt gFun (1 / ((1 - u ^ 2) * rr u)) u :=
        fun u hu => hasDerivAt_gFun (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2])
      constructor
      · let f1 : ℝ → ℝ := fun x => (16 / 15 : ℝ) * x - gFun x
        have hf1d : ∀ u ∈ Set.Icc a b, HasDerivAt f1 (16 / 15 - 1 / ((1 - u ^ 2) * rr u)) u := by
          intro u hu
          exact (((hasDerivAt_id u).const_mul (16 / 15)).sub (hd u hu)).congr_deriv (by ring)
        have hmono : f1 a ≤ f1 b :=
          monotoneOn_of_deriv_nonneg (convex_Icc a b)
            (fun u hu => (hf1d u hu).continuousAt.continuousWithinAt)
            (fun u hu => (hf1d u (interior_subset hu)).differentiableAt.differentiableWithinAt)
            (fun u hu => by
              have hu' := interior_subset hu
              rw [(hf1d u hu').deriv]; linarith [(hk_range u ⟨by linarith [hu'.1], by linarith [hu'.2]⟩).2])
            (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
        dsimp [f1] at hmono; linarith
      · have hmono : gFun a ≤ gFun b := monotoneOn_of_deriv_nonneg (convex_Icc a b)
          (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
          (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            have hu' := interior_subset hu
            rw [(hd u hu').deriv]; linarith [(hk_range u ⟨by linarith [hu'.1], by linarith [hu'.2]⟩).1])
          (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
        linarith
    rcases le_or_gt t s with h | h
    · have := haux t s (abs_le.mp ht).1 h (abs_le.mp hs).2
      rw [abs_of_nonneg this.2, abs_of_nonneg (by linarith)]; exact this.1
    · have := haux s t (abs_le.mp hs).1 h.le (abs_le.mp ht).2
      rw [show gFun s - gFun t = -(gFun t - gFun s) by ring, abs_neg, abs_of_nonneg this.2,
        show s - t = -(t - s) by ring, abs_neg, abs_of_nonneg (by linarith)]
      exact this.1
  have h2 : |gFun s - gFun t - (8 / 3) * kFun t * (s - t)| ≤ (1 / 2) * (s - t) ^ 2 := by
    have hdk : ∀ u ∈ Set.Icc (-(1 / 8) : ℝ) (1 / 8),
        HasDerivAt (fun x => (8 / 3 : ℝ) * kFun x) (3 * u / ((1 - u ^ 2) ^ 2 * rr u)) u := by
      intro u hu
      have hab : |u| ≤ 1 / 8 := abs_le.mpr hu
      have hpos : 0 < 1 - u ^ 2 := by nlinarith only [sq_abs u, abs_nonneg u, hab]
      have hrr_pos : 0 < rr u := rr_pos_of_abs_le hab
      have hden_d : HasDerivAt (fun x => (1 - x ^ 2) * rr x) (-3 * u * rr u) u := by
        have h1 := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u)).mul
          (hasDerivAt_rr (by linarith))
        have h2 : HasDerivAt (fun x => (1 - x ^ 2) * rr x)
            ((0 - (2 : ℕ) * u ^ (2 - 1)) * rr u + (1 - u ^ 2) * (-u / rr u)) u := h1
        refine h2.congr_deriv ?_
        have hsq : rr u ^ 2 = 1 - u ^ 2 := Real.sq_sqrt hpos.le
        field_simp [hrr_pos.ne']; norm_num; rw [hsq]; ring
      have hinv := (hasDerivAt_const u (1 : ℝ)).div hden_d (mul_pos hpos hrr_pos).ne'
      have hrew : (fun x => (8 / 3 : ℝ) * kFun x) = fun x => 1 / ((1 - x ^ 2) * rr x) := by
        ext x; unfold kFun; ring
      rw [hrew]; refine hinv.congr_deriv ?_
      have hsq : rr u ^ 2 = 1 - u ^ 2 := Real.sq_sqrt hpos.le
      field_simp [hpos.ne', hrr_pos.ne']; ring
    have hklip : ∀ u ∈ Set.Icc (-(1 / 8) : ℝ) (1 / 8),
        |(8 / 3 : ℝ) * kFun u - (8 / 3) * kFun t| ≤ |u - t| := by
      intro u hu
      have haux : ∀ a b : ℝ, -(1 / 8) ≤ a → a ≤ b → b ≤ 1 / 8 →
          |(8 / 3 : ℝ) * kFun b - (8 / 3) * kFun a| ≤ b - a := by
        intro a b ha hab hb
        have hbd : ∀ x ∈ Set.Icc a b, |3 * x / ((1 - x ^ 2) ^ 2 * rr x)| ≤ 1 := by
          intro x hx
          have habx : |x| ≤ 1 / 8 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hpos : 0 < 1 - x ^ 2 := by nlinarith only [sq_abs x, abs_nonneg x, habx]
          have hrr_lo : 99 / 100 ≤ rr x := rr_ge_of_abs_le habx
          have hden_lo : 9 / 10 ≤ (1 - x ^ 2) ^ 2 * rr x := by
            have h1 : 63 / 64 ≤ 1 - x ^ 2 := by nlinarith only [sq_abs x, abs_nonneg x, habx]
            nlinarith only [h1, hrr_lo]
          rw [abs_div, abs_of_pos (by positivity : 0 < (1 - x ^ 2) ^ 2 * rr x),
            div_le_one (by positivity), abs_mul, show |(3 : ℝ)| = 3 by norm_num]
          linarith
        let fU : ℝ → ℝ := fun x => x - (8 / 3 : ℝ) * kFun x
        have hfUd : ∀ x ∈ Set.Icc a b, HasDerivAt fU (1 - 3 * x / ((1 - x ^ 2) ^ 2 * rr x)) x :=
          fun x hx => (hasDerivAt_id x).sub (hdk x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        have hU : (8 / 3 : ℝ) * kFun b - (8 / 3) * kFun a ≤ b - a := by
          have hm : fU a ≤ fU b := monotoneOn_of_deriv_nonneg (convex_Icc a b)
            (fun x hx => (hfUd x hx).continuousAt.continuousWithinAt)
            (fun x hx => (hfUd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
            (fun x hx => by
              have hx' := interior_subset hx
              rw [(hfUd x hx').deriv]; linarith [(abs_le.mp (hbd x hx')).2])
            (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
          dsimp [fU] at hm; linarith
        let fL : ℝ → ℝ := fun x => (8 / 3 : ℝ) * kFun x + x
        have hfLd : ∀ x ∈ Set.Icc a b, HasDerivAt fL (3 * x / ((1 - x ^ 2) ^ 2 * rr x) + 1) x :=
          fun x hx => (hdk x ⟨by linarith [hx.1], by linarith [hx.2]⟩).add (hasDerivAt_id x)
        have hL : -(b - a) ≤ (8 / 3 : ℝ) * kFun b - (8 / 3) * kFun a := by
          have hm : fL a ≤ fL b := monotoneOn_of_deriv_nonneg (convex_Icc a b)
            (fun x hx => (hfLd x hx).continuousAt.continuousWithinAt)
            (fun x hx => (hfLd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
            (fun x hx => by
              have hx' := interior_subset hx
              rw [(hfLd x hx').deriv]; linarith [(abs_le.mp (hbd x hx')).1])
            (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
          dsimp [fL] at hm; linarith
        exact abs_le.mpr ⟨hL, hU⟩
      rcases le_or_gt t u with h | h
      · have hb := haux t u (abs_le.mp ht).1 h hu.2
        rwa [abs_of_nonneg (by linarith : 0 ≤ u - t)]
      · have hb := haux u t hu.1 h.le (abs_le.mp ht).2
        rw [abs_sub_comm u t, abs_of_nonneg (by linarith : 0 ≤ t - u), abs_sub_comm]
        exact hb
    let φ : ℝ → ℝ := fun u => gFun u - gFun t - (8 / 3) * kFun t * (u - t)
    have hφd : ∀ u ∈ Set.Icc (-(1 / 8) : ℝ) (1 / 8),
        HasDerivAt φ ((8 / 3) * kFun u - (8 / 3) * kFun t) u := by
      intro u hu
      have h1 := ((hasDerivAt_gFun (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2])).sub_const (gFun t)).sub
        (((hasDerivAt_id u).sub_const t).const_mul ((8 / 3) * kFun t))
      exact h1.congr_deriv (by unfold kFun; ring)
    have hφt : φ t = 0 := by simp [φ]
    by_cases hts : t ≤ s
    · let pU : ℝ → ℝ := fun u => (1 / 2 : ℝ) * (u - t) ^ 2 - φ u
      have hpUd : ∀ u ∈ Set.Icc t s, HasDerivAt pU ((u - t) - ((8 / 3) * kFun u - (8 / 3) * kFun t)) u :=
        fun u hu => ((((hasDerivAt_id u).sub_const t).pow 2).const_mul (1 / 2 : ℝ) |>.sub
          (hφd u ⟨by linarith [(abs_le.mp ht).1, hu.1], by linarith [(abs_le.mp hs).2, hu.2]⟩)).congr_deriv
          (by simp only [id_eq]; ring)
      have hU : φ s ≤ (1 / 2) * (s - t) ^ 2 := by
        have hm : pU t ≤ pU s := monotoneOn_of_deriv_nonneg (convex_Icc t s)
          (fun u hu => (hpUd u hu).continuousAt.continuousWithinAt)
          (fun u hu => (hpUd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            have hu' := interior_subset hu
            rw [(hpUd u hu').deriv]
            have hk := hklip u ⟨by linarith [(abs_le.mp ht).1, hu'.1], by linarith [(abs_le.mp hs).2, hu'.2]⟩
            rw [abs_of_nonneg (by linarith [hu'.1] : 0 ≤ u - t)] at hk; linarith [(abs_le.mp hk).2])
          (Set.left_mem_Icc.mpr hts) (Set.right_mem_Icc.mpr hts) hts
        dsimp [pU] at hm; rw [hφt] at hm; norm_num at hm; linarith
      let pL : ℝ → ℝ := fun u => φ u + (1 / 2 : ℝ) * (u - t) ^ 2
      have hpLd : ∀ u ∈ Set.Icc t s, HasDerivAt pL (((8 / 3) * kFun u - (8 / 3) * kFun t) + (u - t)) u :=
        fun u hu => ((hφd u ⟨by linarith [(abs_le.mp ht).1, hu.1], by linarith [(abs_le.mp hs).2, hu.2]⟩).add
          ((((hasDerivAt_id u).sub_const t).pow 2).const_mul (1 / 2 : ℝ))).congr_deriv
          (by simp only [id_eq]; ring)
      have hL : -((1 / 2) * (s - t) ^ 2) ≤ φ s := by
        have hm : pL t ≤ pL s := monotoneOn_of_deriv_nonneg (convex_Icc t s)
          (fun u hu => (hpLd u hu).continuousAt.continuousWithinAt)
          (fun u hu => (hpLd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            have hu' := interior_subset hu
            rw [(hpLd u hu').deriv]
            have hk := hklip u ⟨by linarith [(abs_le.mp ht).1, hu'.1], by linarith [(abs_le.mp hs).2, hu'.2]⟩
            rw [abs_of_nonneg (by linarith [hu'.1] : 0 ≤ u - t)] at hk; linarith [(abs_le.mp hk).1])
          (Set.left_mem_Icc.mpr hts) (Set.right_mem_Icc.mpr hts) hts
        dsimp [pL] at hm; rw [hφt] at hm; norm_num at hm; linarith
      exact abs_le.mpr ⟨hL, hU⟩
    · have hst : s ≤ t := (not_le.mp hts).le
      let pU : ℝ → ℝ := fun u => φ u - (1 / 2 : ℝ) * (t - u) ^ 2
      have hpUd : ∀ u ∈ Set.Icc s t, HasDerivAt pU (((8 / 3) * kFun u - (8 / 3) * kFun t) + (t - u)) u :=
        fun u hu => ((hφd u ⟨by linarith [(abs_le.mp hs).1, hu.1], by linarith [(abs_le.mp ht).2, hu.2]⟩).sub
          ((((hasDerivAt_const u t).sub (hasDerivAt_id u)).pow 2).const_mul (1 / 2 : ℝ))).congr_deriv
          (by simp only [Pi.sub_apply, id_eq]; ring)
      have hU : φ s ≤ (1 / 2) * (t - s) ^ 2 := by
        have hm : pU s ≤ pU t := monotoneOn_of_deriv_nonneg (convex_Icc s t)
          (fun u hu => (hpUd u hu).continuousAt.continuousWithinAt)
          (fun u hu => (hpUd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            have hu' := interior_subset hu
            rw [(hpUd u hu').deriv]
            have hk := hklip u ⟨by linarith [(abs_le.mp hs).1, hu'.1], by linarith [(abs_le.mp ht).2, hu'.2]⟩
            rw [abs_sub_comm u t, abs_of_nonneg (by linarith [hu'.2] : 0 ≤ t - u)] at hk
            linarith [(abs_le.mp hk).1])
          (Set.left_mem_Icc.mpr hst) (Set.right_mem_Icc.mpr hst) hst
        dsimp [pU] at hm; rw [hφt] at hm; norm_num at hm; linarith
      let pL : ℝ → ℝ := fun u => -(1 / 2 : ℝ) * (t - u) ^ 2 - φ u
      have hpLd : ∀ u ∈ Set.Icc s t, HasDerivAt pL ((t - u) - ((8 / 3) * kFun u - (8 / 3) * kFun t)) u :=
        fun u hu => (((((hasDerivAt_const u t).sub (hasDerivAt_id u)).pow 2).const_mul (-(1 / 2 : ℝ))).sub
          (hφd u ⟨by linarith [(abs_le.mp hs).1, hu.1], by linarith [(abs_le.mp ht).2, hu.2]⟩)).congr_deriv
          (by simp only [Pi.sub_apply, id_eq]; ring)
      have hL : -((1 / 2) * (t - s) ^ 2) ≤ φ s := by
        have hm : pL s ≤ pL t := monotoneOn_of_deriv_nonneg (convex_Icc s t)
          (fun u hu => (hpLd u hu).continuousAt.continuousWithinAt)
          (fun u hu => (hpLd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            have hu' := interior_subset hu
            rw [(hpLd u hu').deriv]
            have hk := hklip u ⟨by linarith [(abs_le.mp hs).1, hu'.1], by linarith [(abs_le.mp ht).2, hu'.2]⟩
            rw [abs_sub_comm u t, abs_of_nonneg (by linarith [hu'.2] : 0 ≤ t - u)] at hk
            linarith [(abs_le.mp hk).2])
          (Set.left_mem_Icc.mpr hst) (Set.right_mem_Icc.mpr hst) hst
        dsimp [pL] at hm; rw [hφt] at hm; norm_num at hm; linarith
      have hsq_eq : (t - s) ^ 2 = (s - t) ^ 2 := by ring
      rw [← hsq_eq]; exact abs_le.mpr ⟨hL, hU⟩
  exact ⟨h1, h2⟩

private lemma edgeL_line_phi_deriv {v1 w1 dv dw s : ℝ}
    (hab : |v1 + s * dv + (w1 + s * dw)| < 1) :
    HasDerivAt (fun t => edgeL (v1 + t * dv) (w1 + t * dw) - edgeL v1 w1 -
        t * (dL1 v1 w1 * dv + dL2 v1 w1 * dw))
      ((dL1 (v1 + s * dv) (w1 + s * dw) - dL1 v1 w1) * dv +
       (dL2 (v1 + s * dv) (w1 + s * dw) - dL2 v1 w1) * dw) s := by
  have hv_d : HasDerivAt (fun t => v1 + t * dv) dv s :=
    (((hasDerivAt_id s).mul_const dv).const_add v1).congr_deriv (by ring)
  have hw_d : HasDerivAt (fun t => w1 + t * dw) dw s :=
    (((hasDerivAt_id s).mul_const dw).const_add w1).congr_deriv (by ring)
  have hrr_d := (hasDerivAt_rr hab).comp s (hv_d.add hw_d)
  have hL_d := (((hv_d.pow 2).add (hw_d.pow 2)).div_const 2).add
    ((hrr_d.sub_const 1).const_mul ((3 : ℝ) / 8))
  have hres := (hL_d.sub_const (edgeL v1 w1)).sub
    ((hasDerivAt_id s).mul_const (dL1 v1 w1 * dv + dL2 v1 w1 * dw))
  exact hres.congr_deriv (by dsimp [dL1, dL2, gFun]; ring)

private lemma edgeL_line_phi'_deriv {v1 w1 dv dw s : ℝ}
    (hab : |v1 + s * dv + (w1 + s * dw)| < 1) :
    HasDerivAt (fun t => (dL1 (v1 + t * dv) (w1 + t * dw) - dL1 v1 w1) * dv +
        (dL2 (v1 + t * dv) (w1 + t * dw) - dL2 v1 w1) * dw)
      (dv ^ 2 + dw ^ 2 - kFun (v1 + s * dv + (w1 + s * dw)) * (dv + dw) ^ 2) s := by
  have hv_d : HasDerivAt (fun t => v1 + t * dv) dv s :=
    (((hasDerivAt_id s).mul_const dv).const_add v1).congr_deriv (by ring)
  have hw_d : HasDerivAt (fun t => w1 + t * dw) dw s :=
    (((hasDerivAt_id s).mul_const dw).const_add w1).congr_deriv (by ring)
  have hg_d := (hasDerivAt_three_eighths_gFun hab).comp s (hv_d.add hw_d)
  have hd1_d := ((hv_d.sub hg_d).sub_const (dL1 v1 w1)).mul_const dv
  have hd2_d := ((hw_d.sub hg_d).sub_const (dL2 v1 w1)).mul_const dw
  exact (hd1_d.add hd2_d).congr_deriv (by ring)

lemma edgeL_strong_convex {v1 w1 v2 w2 : ℝ}
    (hv1 : |v1| ≤ δ₁) (hw1 : |w1| ≤ δ₁) (hv2 : |v2| ≤ δ₁) (hw2 : |w2| ≤ δ₁) :
    (1 / 10 : ℝ) * ((v2 - v1) ^ 2 + (w2 - w1) ^ 2) ≤
      edgeL v2 w2 - edgeL v1 w1 - dL1 v1 w1 * (v2 - v1) - dL2 v1 w1 * (w2 - w1) ∧
    edgeL v2 w2 - edgeL v1 w1 - dL1 v1 w1 * (v2 - v1) - dL2 v1 w1 * (w2 - w1) ≤
      (1 / 2 : ℝ) * ((v2 - v1) ^ 2 + (w2 - w1) ^ 2) := by
  set dv := v2 - v1
  set dw := w2 - w1
  let φ : ℝ → ℝ := fun s =>
    edgeL (v1 + s * dv) (w1 + s * dw) - edgeL v1 w1 -
      s * (dL1 v1 w1 * dv + dL2 v1 w1 * dw)
  let φ' : ℝ → ℝ := fun s =>
    (dL1 (v1 + s * dv) (w1 + s * dw) - dL1 v1 w1) * dv +
    (dL2 (v1 + s * dv) (w1 + s * dw) - dL2 v1 w1) * dw
  have hsum_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, |v1 + s * dv + (w1 + s * dw)| ≤ 1 / 8 := by
    intro s hs
    have h1 : |v1 + s * dv| ≤ δ₁ := by
      rw [show v1 + s * dv = (1 - s) * v1 + s * v2 by dsimp [dv]; ring]
      exact (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1]
        nlinarith only [hv1, hv2, hs.1, hs.2])
    have h2 : |w1 + s * dw| ≤ δ₁ := by
      rw [show w1 + s * dw = (1 - s) * w1 + s * w2 by dsimp [dw]; ring]
      exact (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1]
        nlinarith only [hw1, hw2, hs.1, hs.2])
    exact (abs_add_le _ _).trans (by unfold δ₁ at *; linarith)
  have hφd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s :=
    fun s hs => edgeL_line_phi_deriv ((hsum_bd s hs).trans_lt (by norm_num))
  have hφ'd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ' (dv ^ 2 + dw ^ 2 - kFun (v1 + s * dv + (w1 + s * dw)) * (dv + dw) ^ 2) s :=
    fun s hs => edgeL_line_phi'_deriv ((hsum_bd s hs).trans_lt (by norm_num))
  have hq_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (1 / 5 : ℝ) * (dv ^ 2 + dw ^ 2) ≤ dv ^ 2 + dw ^ 2 - kFun (v1 + s * dv + (w1 + s * dw)) * (dv + dw) ^ 2 ∧
      dv ^ 2 + dw ^ 2 - kFun (v1 + s * dv + (w1 + s * dw)) * (dv + dw) ^ 2 ≤ dv ^ 2 + dw ^ 2 := by
    intro s hs
    have hk := kFun_bounds (hsum_bd s hs)
    constructor <;> nlinarith only [hk.1, hk.2.1, sq_nonneg (dv - dw), sq_nonneg (dv + dw)]
  have hφ'0 : φ' 0 = 0 := by simp [φ']
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = edgeL v2 w2 - edgeL v1 w1 - dL1 v1 w1 * dv - dL2 v1 w1 * dw := by
    dsimp [φ, dv, dw]; ring
  constructor
  · have hlin : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 / 5 : ℝ) * (dv ^ 2 + dw ^ 2) * s ≤ φ' s := by
      intro s hs
      let g : ℝ → ℝ := fun t => φ' t - (1 / 5 : ℝ) * (dv ^ 2 + dw ^ 2) * t
      have hgd : ∀ t ∈ Set.Icc 0 s, HasDerivAt g (dv ^ 2 + dw ^ 2 - kFun (v1 + t * dv + (w1 + t * dw)) * (dv + dw) ^ 2 - (1 / 5) * (dv ^ 2 + dw ^ 2)) t :=
        fun t ht => (hφ'd t ⟨ht.1, ht.2.trans hs.2⟩).sub (((hasDerivAt_id t).const_mul ((1 / 5) * (dv ^ 2 + dw ^ 2))).congr_deriv (by ring))
      have hm : g 0 ≤ g s := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
        (fun t ht => (hgd t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hgd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hgd t (interior_subset ht)).deriv]; linarith [(hq_bd t ⟨(interior_subset ht).1, (interior_subset ht).2.trans hs.2⟩).1])
        (Set.left_mem_Icc.mpr hs.1) (Set.right_mem_Icc.mpr hs.1) hs.1
      dsimp [g] at hm; rw [hφ'0] at hm; linarith
    let h : ℝ → ℝ := fun s => φ s - (1 / 10 : ℝ) * (dv ^ 2 + dw ^ 2) * s ^ 2
    have hhd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (φ' s - (1 / 5 : ℝ) * (dv ^ 2 + dw ^ 2) * s) s :=
      fun s hs => (hφd s hs).sub (((hasDerivAt_pow 2 s).const_mul ((1 / 10 : ℝ) * (dv ^ 2 + dw ^ 2))).congr_deriv (by ring))
    have hm : h 0 ≤ h 1 := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s hs => (hhd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hhd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hhd s (interior_subset hs)).deriv]; linarith [hlin s (interior_subset hs)])
      (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num)) (by norm_num)
    dsimp [h] at hm; rw [hφ0, hφ1] at hm; norm_num at hm; linarith
  · have hlin : ∀ s ∈ Set.Icc (0 : ℝ) 1, φ' s ≤ (dv ^ 2 + dw ^ 2) * s := by
      intro s hs
      let g : ℝ → ℝ := fun t => (dv ^ 2 + dw ^ 2) * t - φ' t
      have hgd : ∀ t ∈ Set.Icc 0 s, HasDerivAt g ((dv ^ 2 + dw ^ 2) - (dv ^ 2 + dw ^ 2 - kFun (v1 + t * dv + (w1 + t * dw)) * (dv + dw) ^ 2)) t :=
        fun t ht => (((hasDerivAt_id t).const_mul (dv ^ 2 + dw ^ 2)).congr_deriv (by ring)).sub (hφ'd t ⟨ht.1, ht.2.trans hs.2⟩)
      have hm : g 0 ≤ g s := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
        (fun t ht => (hgd t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hgd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hgd t (interior_subset ht)).deriv]; linarith [(hq_bd t ⟨(interior_subset ht).1, (interior_subset ht).2.trans hs.2⟩).2])
        (Set.left_mem_Icc.mpr hs.1) (Set.right_mem_Icc.mpr hs.1) hs.1
      dsimp [g] at hm; rw [hφ'0] at hm; linarith
    let h : ℝ → ℝ := fun s => (1 / 2 : ℝ) * (dv ^ 2 + dw ^ 2) * s ^ 2 - φ s
    have hhd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h ((dv ^ 2 + dw ^ 2) * s - φ' s) s :=
      fun s hs => (((hasDerivAt_pow 2 s).const_mul ((1 / 2 : ℝ) * (dv ^ 2 + dw ^ 2))).congr_deriv (by ring)).sub (hφd s hs)
    have hm : h 0 ≤ h 1 := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s hs => (hhd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hhd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hhd s (interior_subset hs)).deriv]; linarith [hlin s (interior_subset hs)])
      (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num)) (by norm_num)
    dsimp [h] at hm; rw [hφ0, hφ1] at hm; norm_num at hm; linarith

lemma edgeL_bounds {v w : ℝ} (hv : |v| ≤ δ₁) (hw : |w| ≤ δ₁) :
    (1 / 10 : ℝ) * (v ^ 2 + w ^ 2) ≤ edgeL v w ∧ edgeL v w ≤ (1 / 2 : ℝ) * (v ^ 2 + w ^ 2) := by
  have h := edgeL_strong_convex (by rw [abs_zero]; exact δ₁_pos.le) (by rw [abs_zero]; exact δ₁_pos.le) hv hw
  have h0 : edgeL 0 0 = 0 := by simp [edgeL, rr_zero]
  have h1 : dL1 0 0 = 0 := by simp [dL1, gFun, rr_zero]
  have h2 : dL2 0 0 = 0 := by simp [dL2, gFun, rr_zero]
  simpa [h0, h1, h2] using h

lemma edgeL_le_edgeL0 {v w : ℝ} (h1 : (v + w) ^ 2 ≤ 2) : edgeL v w ≤ edgeL0 v w := by
  unfold edgeL edgeL0
  have h : rr (v + w) ≤ 1 - (v + w) ^ 2 / 2 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - (v + w) ^ 2 / 2)]
    unfold rr; apply Real.sqrt_le_sqrt; nlinarith only [sq_nonneg ((v + w) ^ 2)]
  linarith

lemma edgeL_zero_right_le {a : ℝ} (ha : |a| ≤ δ₁) : edgeL a 0 ≤ (5 / 16 : ℝ) * a ^ 2 := by
  have h1 : rr a ≤ 1 - a ^ 2 / 2 := by
    have hnn : 0 ≤ 1 - a ^ 2 / 2 := by unfold δ₁ at ha; nlinarith only [sq_abs a, abs_nonneg a, ha]
    rw [← Real.sqrt_sq hnn]; unfold rr; apply Real.sqrt_le_sqrt; nlinarith only [sq_nonneg (a ^ 2)]
  unfold edgeL; rw [add_zero]; linarith

lemma edgeL_continuous : Continuous (fun p : ℝ × ℝ => edgeL p.1 p.2) := by
  unfold edgeL rr
  exact (((continuous_fst.pow 2).add (continuous_snd.pow 2)).div_const 2).add
    (((Real.continuous_sqrt.comp (continuous_const.sub ((continuous_fst.add continuous_snd).pow 2))).sub
      continuous_const).const_mul ((3 : ℝ) / 8))

/-! ### Finite-chain energy, minimizer `finMin`, Euler-Lagrange, and tridiagonal system -/

noncomputable def finF (m : ℕ) (v : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i : Fin m, edgeL (v i.castSucc) (v i.succ)

def finAdm (δ a b : ℝ) (m : ℕ) : Set (Fin (m + 1) → ℝ) :=
  {v | v 0 = a ∧ v (Fin.last m) = b ∧ ∀ i, |v i| ≤ δ}

lemma finAdm_compact (δ a b : ℝ) (m : ℕ) : IsCompact (finAdm δ a b m) := by
  have hB : IsCompact (Set.pi Set.univ fun _ : Fin (m + 1) => Set.Icc (-δ) δ) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hB.of_isClosed_subset ?_ (fun v hv i _ => abs_le.mp (hv.2.2 i))
  have hc : ∀ i : Fin (m + 1), Continuous (fun v : Fin (m + 1) → ℝ => v i) := continuous_apply
  have c1 : IsClosed {v : Fin (m + 1) → ℝ | v 0 = a} := isClosed_eq (hc 0) continuous_const
  have c2 : IsClosed {v : Fin (m + 1) → ℝ | v (Fin.last m) = b} := isClosed_eq (hc (Fin.last m)) continuous_const
  have c3 : IsClosed {v : Fin (m + 1) → ℝ | ∀ i, |v i| ≤ δ} := by
    simp only [Set.ofPred_forall]; exact isClosed_iInter fun i => isClosed_le (hc i).abs continuous_const
  exact c1.inter (c2.inter c3)

lemma finAdm_nonempty {δ a b : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : |a| ≤ δ) (hb : |b| ≤ δ) :
    (finAdm δ a b m).Nonempty := by
  refine ⟨fun i => if i = 0 then a else if i = Fin.last m then b else 0, ?_, ?_, ?_⟩
  · simp
  · have hne : (Fin.last m : Fin (m + 1)) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this; omega
    simp [hne]
  · intro i; dsimp only; split_ifs; exact ha; exact hb; rw [abs_zero]; exact (abs_nonneg a).trans ha

private lemma continuous_sum_fin {α β : Type*} [TopologicalSpace α] (s : Finset β)
    {f : β → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma finF_continuous (m : ℕ) : Continuous (finF m) := by
  unfold finF edgeL rr; fun_prop

lemma finF_strong_convex {m : ℕ} {v w : Fin (m + 1) → ℝ}
    (hv : ∀ i, |v i| ≤ δ₁) (hw : ∀ i, |w i| ≤ δ₁) :
    (1 / 10 : ℝ) * ∑ i : Fin m, ((w i.castSucc - v i.castSucc) ^ 2 + (w i.succ - v i.succ) ^ 2) ≤
      finF m w - finF m v -
        ∑ i : Fin m, (dL1 (v i.castSucc) (v i.succ) * (w i.castSucc - v i.castSucc) +
          dL2 (v i.castSucc) (v i.succ) * (w i.succ - v i.succ)) ∧
    finF m w - finF m v -
        ∑ i : Fin m, (dL1 (v i.castSucc) (v i.succ) * (w i.castSucc - v i.castSucc) +
          dL2 (v i.castSucc) (v i.succ) * (w i.succ - v i.succ)) ≤
      (1 / 2 : ℝ) * ∑ i : Fin m, ((w i.castSucc - v i.castSucc) ^ 2 + (w i.succ - v i.succ) ^ 2) := by
  have hdiff : finF m w - finF m v -
      ∑ i : Fin m, (dL1 (v i.castSucc) (v i.succ) * (w i.castSucc - v i.castSucc) +
        dL2 (v i.castSucc) (v i.succ) * (w i.succ - v i.succ)) =
      ∑ i : Fin m, (edgeL (w i.castSucc) (w i.succ) - edgeL (v i.castSucc) (v i.succ) -
        dL1 (v i.castSucc) (v i.succ) * (w i.castSucc - v i.castSucc) -
        dL2 (v i.castSucc) (v i.succ) * (w i.succ - v i.succ)) := by
    unfold finF; simp only [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdiff, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (edgeL_strong_convex (hv _) (hv _) (hw _) (hw _)).1,
         Finset.sum_le_sum fun i _ => (edgeL_strong_convex (hv _) (hv _) (hw _) (hw _)).2⟩

private lemma sum_fin_castSucc {m : ℕ} (f : Fin m → ℝ) :
    ∑ i : Fin m, f i = ∑ j : Fin (m + 1), if h : j.val < m then f ⟨j.val, h⟩ else 0 := by
  rw [Fin.sum_univ_castSucc]; simp [Fin.is_lt]

private lemma sum_fin_succ {m : ℕ} (f : Fin m → ℝ) :
    ∑ i : Fin m, f i = ∑ j : Fin (m + 1), if h : 0 < j.val then f ⟨j.val - 1, by omega⟩ else 0 := by
  rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add,
    Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel, Fin.eta]

lemma finF_linear_sum_eq {m : ℕ} (v d : Fin (m + 1) → ℝ) (hd0 : d 0 = 0) (hdm : d (Fin.last m) = 0) :
    ∑ i : Fin m, (dL1 (v i.castSucc) (v i.succ) * d i.castSucc +
      dL2 (v i.castSucc) (v i.succ) * d i.succ) =
    ∑ j : Fin (m + 1), (if h : 0 < j.val ∧ j.val < m then
      (2 * v j - (3 / 8) * (gFun (v ⟨j.val - 1, by omega⟩ + v j) +
        gFun (v j + v ⟨j.val + 1, by omega⟩))) * d j
      else 0) := by
  have hsplit : ∑ i : Fin m, (dL1 (v i.castSucc) (v i.succ) * d i.castSucc +
      dL2 (v i.castSucc) (v i.succ) * d i.succ) =
      (∑ i : Fin m, dL1 (v i.castSucc) (v i.succ) * d i.castSucc) +
      (∑ i : Fin m, dL2 (v i.castSucc) (v i.succ) * d i.succ) := Finset.sum_add_distrib
  have h1 := sum_fin_castSucc (fun i : Fin m => dL1 (v i.castSucc) (v i.succ) * d i.castSucc)
  have h2 := sum_fin_succ (fun i : Fin m => dL2 (v i.castSucc) (v i.succ) * d i.succ)
  rw [hsplit, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj0 : j.val = 0
  · have : j = 0 := Fin.ext hj0; subst this; simp [hd0]
  · by_cases hjm : j.val = m
    · have : j = Fin.last m := Fin.ext hjm; subst this
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_add, and_false]
      split_ifs with h0
      · have hs : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m := Fin.ext (by dsimp; omega)
        rw [hs, hdm, mul_zero]
      · rfl
    · have h0 : 0 < j.val := by omega
      have hm : j.val < m := by omega
      simp only [h0, hm, and_self, ↓reduceDIte, dL1, dL2]
      have hc1 : (⟨j.val, hm⟩ : Fin m).castSucc = j := Fin.ext rfl
      have hs1 : (⟨j.val, hm⟩ : Fin m).succ = ⟨j.val + 1, by omega⟩ := Fin.ext rfl
      have hc2 : (⟨j.val - 1, by omega⟩ : Fin m).castSucc = ⟨j.val - 1, by omega⟩ := Fin.ext rfl
      have hs2 : (⟨j.val - 1, by omega⟩ : Fin m).succ = j := Fin.ext (by dsimp; omega)
      rw [hc1, hs1, hc2, hs2]; ring

lemma fin_exists_unique_min {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : |a| ≤ δ₁) (hb : |b| ≤ δ₁) :
    ∃! v : Fin (m + 1) → ℝ, v ∈ finAdm δ₁ a b m ∧ IsMinOn (finF m) (finAdm δ₁ a b m) v := by
  obtain ⟨v, hv, hmin⟩ := (finAdm_compact δ₁ a b m).exists_isMinOn
    (finAdm_nonempty hm ha hb) (finF_continuous m).continuousOn
  refine ⟨v, ⟨hv, hmin⟩, fun w ⟨hw, hwmin⟩ => ?_⟩
  have hEL : ∀ (j : Fin (m + 1)) (hj0 : 0 < j.val) (hjm : j.val < m),
      2 * v j - (3 / 8) * (gFun (v ⟨j.val - 1, by omega⟩ + v j) +
        gFun (v j + v ⟨j.val + 1, by omega⟩)) = 0 := by
    intro j hj0 hjm
    set grad := 2 * v j - (3 / 8) * (gFun (v ⟨j.val - 1, by omega⟩ + v j) +
      gFun (v j + v ⟨j.val + 1, by omega⟩))
    have hgrad_bd : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
        (v j = sgn * δ₁ → 0 ≤ sgn * grad) := by
      intro sgn hsgn hvj
      have hg_bd : ∀ t : ℝ, |t| ≤ 1 / 8 → |(3 / 8 : ℝ) * gFun t| ≤ (2 / 5) * |t| := by
        intro t ht
        have := (gFun_diff_bounds ht (by simp : |(0 : ℝ)| ≤ 1 / 8)).1
        rw [show gFun 0 = 0 by simp [gFun, rr_zero], sub_zero, sub_zero] at this
        rw [abs_mul, show |(3 / 8 : ℝ)| = 3 / 8 by norm_num]; linarith
      have hg1 := hg_bd (v ⟨j.val - 1, by omega⟩ + v j)
        ((abs_add_le _ _).trans (by unfold δ₁ at *; linarith [hv.2.2 ⟨j.val - 1, by omega⟩, hv.2.2 j]))
      have hg2 := hg_bd (v j + v ⟨j.val + 1, by omega⟩)
        ((abs_add_le _ _).trans (by unfold δ₁ at *; linarith [hv.2.2 j, hv.2.2 ⟨j.val + 1, by omega⟩]))
      have hb1 : |(3 / 8 : ℝ) * gFun (v ⟨j.val - 1, by omega⟩ + v j)| ≤ (4 / 5) * δ₁ := by
        calc _ ≤ (2 / 5) * |v ⟨j.val - 1, by omega⟩ + v j| := hg1
          _ ≤ (2 / 5) * (|v ⟨j.val - 1, by omega⟩| + |v j|) := by gcongr; exact abs_add_le _ _
          _ ≤ (2 / 5) * (δ₁ + δ₁) := by gcongr; exact hv.2.2 _; exact hv.2.2 _
          _ = (4 / 5) * δ₁ := by ring
      have hb2 : |(3 / 8 : ℝ) * gFun (v j + v ⟨j.val + 1, by omega⟩)| ≤ (4 / 5) * δ₁ := by
        calc _ ≤ (2 / 5) * |v j + v ⟨j.val + 1, by omega⟩| := hg2
          _ ≤ (2 / 5) * (|v j| + |v ⟨j.val + 1, by omega⟩|) := by gcongr; exact abs_add_le _ _
          _ ≤ (2 / 5) * (δ₁ + δ₁) := by gcongr; exact hv.2.2 _; exact hv.2.2 _
          _ = (4 / 5) * δ₁ := by ring
      have hge1 := (abs_le.mp hb1).1; have hle1 := (abs_le.mp hb1).2
      have hge2 := (abs_le.mp hb2).1; have hle2 := (abs_le.mp hb2).2
      rcases hsgn with rfl | rfl
      · simp only [one_mul] at hvj ⊢; dsimp [grad]; rw [hvj] at hge1 hle1 hge2 hle2 ⊢
        rw [mul_add]; linarith [hge1, hle1, hge2, hle2, δ₁_pos]
      · simp only [neg_one_mul] at hvj ⊢; dsimp [grad]; rw [hvj] at hge1 hle1 hge2 hle2 ⊢
        rw [mul_add]; linarith [hge1, hle1, hge2, hle2, δ₁_pos]
    have hstep : ∀ t : ℝ, (∀ i, |Function.update v j (v j + t) i| ≤ δ₁) →
        0 ≤ grad * t + t ^ 2 := by
      intro t ht
      let v' := Function.update v j (v j + t)
      have hmem : v' ∈ finAdm δ₁ a b m := by
        refine ⟨?_, ?_, ht⟩
        · dsimp [v']; rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)]; exact hv.1
        · dsimp [v']; rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)]; exact hv.2.1
      have hsc := (finF_strong_convex hv.2.2 hmem.2.2).2
      have hlin := finF_linear_sum_eq v (fun k => v' k - v k)
        (by rw [hmem.1, hv.1, sub_self]) (by rw [hmem.2.1, hv.2.1, sub_self])
      have hlin_eq : ∑ k : Fin (m + 1), (if h : 0 < k.val ∧ k.val < m then
          (2 * v k - (3 / 8) * (gFun (v ⟨k.val - 1, by omega⟩ + v k) +
            gFun (v k + v ⟨k.val + 1, by omega⟩))) * (v' k - v k) else 0) = grad * t := by
        rw [Finset.sum_eq_single j]
        · simp [hj0, hjm, v', grad]
        · intro k _ hk; simp [v', Function.update_of_ne hk]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hsq_eq : ∑ i : Fin m, ((v' i.castSucc - v i.castSucc) ^ 2 + (v' i.succ - v i.succ) ^ 2) = 2 * t ^ 2 := by
        have hs1 : ∑ i : Fin m, (v' i.castSucc - v i.castSucc) ^ 2 = t ^ 2 := by
          rw [Finset.sum_eq_single ⟨j.val, hjm⟩]
          · simp [v', show (⟨j.val, hjm⟩ : Fin m).castSucc = j from Fin.ext rfl]
          · intro i _ hi
            have hne : i.castSucc ≠ j := fun h => hi (Fin.ext (by simpa using congrArg Fin.val h))
            simp [v', Function.update_of_ne hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hs2 : ∑ i : Fin m, (v' i.succ - v i.succ) ^ 2 = t ^ 2 := by
          rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
          · simp [v', show (⟨j.val - 1, by omega⟩ : Fin m).succ = j from Fin.ext (by dsimp; omega)]
          · intro i _ hi
            have hne : i.succ ≠ j := fun h => hi (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))
            simp [v', Function.update_of_ne hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [Finset.sum_add_distrib, hs1, hs2]; ring
      have hle : finF m v ≤ finF m v' := hmin hmem
      linarith
    have hneg_ok : v j > -δ₁ → grad ≤ 0 := by
      intro hgt; by_contra hpos; push Not at hpos
      set t := -min ((v j + δ₁) / 2) (grad / 2)
      have ht_neg : t < 0 := by dsimp [t]; linarith [lt_min (by linarith : 0 < (v j + δ₁) / 2) (by linarith : 0 < grad / 2)]
      have hbd : ∀ i, |Function.update v j (v j + t) i| ≤ δ₁ := by
        intro i; by_cases hi : i = j
        · rw [hi, Function.update_self]
          have h1 : -t ≤ v j + δ₁ := by dsimp [t]; linarith [min_le_left ((v j + δ₁) / 2) (grad / 2)]
          rw [abs_le]; constructor <;> linarith [(abs_le.mp (hv.2.2 j)).2]
        · rw [Function.update_of_ne hi]; exact hv.2.2 i
      have := hstep t hbd
      have h2 : -t ≤ grad / 2 := by dsimp [t]; linarith [min_le_right ((v j + δ₁) / 2) (grad / 2)]
      nlinarith only [this, ht_neg, hpos, h2]
    have hpos_ok : v j < δ₁ → 0 ≤ grad := by
      intro hlt; by_contra hneg; push Not at hneg
      set t := min ((δ₁ - v j) / 2) (-grad / 2)
      have ht_pos : 0 < t := lt_min (by linarith) (by linarith)
      have hbd : ∀ i, |Function.update v j (v j + t) i| ≤ δ₁ := by
        intro i; by_cases hi : i = j
        · rw [hi, Function.update_self]
          have h1 : t ≤ δ₁ - v j := by dsimp [t]; linarith [min_le_left ((δ₁ - v j) / 2) (-grad / 2)]
          rw [abs_le]; constructor <;> linarith [(abs_le.mp (hv.2.2 j)).1]
        · rw [Function.update_of_ne hi]; exact hv.2.2 i
      have := hstep t hbd
      have h2 : t ≤ -grad / 2 := min_le_right _ _
      nlinarith only [this, ht_pos, hneg, h2]
    by_cases htop : v j = δ₁
    · have h1 := hgrad_bd 1 (Or.inl rfl) (by simpa using htop)
      have h2 := hneg_ok (by linarith [δ₁_pos])
      linarith
    · by_cases hbot : v j = -δ₁
      · have h1 := hgrad_bd (-1) (Or.inr rfl) (by simpa using hbot)
        have h2 := hpos_ok (by linarith [δ₁_pos])
        linarith
      · have h1 := hpos_ok (lt_of_le_of_ne (abs_le.mp (hv.2.2 j)).2 htop)
        have h2 := hneg_ok (lt_of_le_of_ne (abs_le.mp (hv.2.2 j)).1 (Ne.symm hbot))
        linarith
  have hsc := (finF_strong_convex hv.2.2 hw.2.2).1
  have hlin := finF_linear_sum_eq v (fun k => w k - v k)
    (by rw [hw.1, hv.1, sub_self]) (by rw [hw.2.1, hv.2.1, sub_self])
  have hlin0 : ∑ k : Fin (m + 1), (if h : 0 < k.val ∧ k.val < m then
      (2 * v k - (3 / 8) * (gFun (v ⟨k.val - 1, by omega⟩ + v k) +
        gFun (v k + v ⟨k.val + 1, by omega⟩))) * (w k - v k) else 0) = 0 :=
    Finset.sum_eq_zero fun k _ => by split_ifs with hk; rw [hEL k hk.1 hk.2, zero_mul]; rfl
  have heq_F : finF m w = finF m v := le_antisymm (hwmin hv) (hmin hw)
  have hsum0 : ∑ i : Fin m, ((w i.castSucc - v i.castSucc) ^ 2 + (w i.succ - v i.succ) ^ 2) = 0 := by
    have hnn : 0 ≤ ∑ i : Fin m, ((w i.castSucc - v i.castSucc) ^ 2 + (w i.succ - v i.succ) ^ 2) :=
      Finset.sum_nonneg fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  funext i
  by_cases hi : i.val = m
  · have : i = Fin.last m := Fin.ext hi; rw [this, hw.2.1, hv.2.1]
  · have hmem := Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => add_nonneg (sq_nonneg (w j.castSucc - v j.castSucc)) (sq_nonneg (w j.succ - v j.succ)))
      |>.mp hsum0 ⟨i.val, by omega⟩ (Finset.mem_univ _)
    have hc_eq : (⟨i.val, by omega⟩ : Fin m).castSucc = i := Fin.ext rfl
    rw [hc_eq] at hmem
    have : w i - v i = 0 := by nlinarith only [hmem, sq_nonneg (w i - v i), sq_nonneg (w (⟨i.val, by omega⟩ : Fin m).succ - v (⟨i.val, by omega⟩ : Fin m).succ)]
    linarith

noncomputable def finMin (a b : ℝ) (m : ℕ) : Fin (m + 1) → ℝ :=
  if h : 1 ≤ m ∧ |a| ≤ δ₁ ∧ |b| ≤ δ₁ then
    Classical.choose (fin_exists_unique_min h.1 h.2.1 h.2.2)
  else fun _ => 0

noncomputable def finE (a b : ℝ) (m : ℕ) : ℝ := finF m (finMin a b m)

lemma finMin_spec {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : |a| ≤ δ₁) (hb : |b| ≤ δ₁) :
    finMin a b m ∈ finAdm δ₁ a b m ∧ IsMinOn (finF m) (finAdm δ₁ a b m) (finMin a b m) := by
  unfold finMin; rw [dite_eq_left ⟨hm, ha, hb⟩]
  exact (Classical.choose_spec (fin_exists_unique_min hm ha hb)).1

lemma finMin_eq_of_min {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : |a| ≤ δ₁) (hb : |b| ≤ δ₁)
    {w : Fin (m + 1) → ℝ} (hw : w ∈ finAdm δ₁ a b m) (hmin : IsMinOn (finF m) (finAdm δ₁ a b m) w) :
    w = finMin a b m := by
  unfold finMin; rw [dite_eq_left ⟨hm, ha, hb⟩]
  exact (Classical.choose_spec (fin_exists_unique_min hm ha hb)).2 w ⟨hw, hmin⟩

lemma finMin_EL {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : |a| ≤ δ₁) (hb : |b| ≤ δ₁)
    (j : Fin (m + 1)) (hj0 : 0 < j.val) (hjm : j.val < m) :
    2 * finMin a b m j - (3 / 8) *
      (gFun (finMin a b m ⟨j.val - 1, by omega⟩ + finMin a b m j) +
       gFun (finMin a b m j + finMin a b m ⟨j.val + 1, by omega⟩)) = 0 := by
  obtain ⟨hv, hmin⟩ := finMin_spec hm ha hb
  set v := finMin a b m
  set grad := 2 * v j - (3 / 8) *
    (gFun (v ⟨j.val - 1, by omega⟩ + v j) + gFun (v j + v ⟨j.val + 1, by omega⟩))
  have hg_bd : ∀ t : ℝ, |t| ≤ 1 / 8 → |(3 / 8 : ℝ) * gFun t| ≤ (2 / 5) * |t| := by
    intro t ht
    have := (gFun_diff_bounds ht (by simp : |(0 : ℝ)| ≤ 1 / 8)).1
    rw [show gFun 0 = 0 by simp [gFun, rr_zero], sub_zero, sub_zero] at this
    rw [abs_mul, show |(3 / 8 : ℝ)| = 3 / 8 by norm_num]; linarith
  have hstep : ∀ t : ℝ, (∀ i, |Function.update v j (v j + t) i| ≤ δ₁) → 0 ≤ grad * t + t ^ 2 := by
    intro t ht
    let v' := Function.update v j (v j + t)
    have hmem : v' ∈ finAdm δ₁ a b m := ⟨by
      dsimp [v']; rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)]; exact hv.1,
      by dsimp [v']; rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)]; exact hv.2.1, ht⟩
    have hsc := (finF_strong_convex hv.2.2 hmem.2.2).2
    have hlin := finF_linear_sum_eq v (fun k => v' k - v k)
      (by rw [hmem.1, hv.1, sub_self]) (by rw [hmem.2.1, hv.2.1, sub_self])
    have hlin_eq : ∑ k : Fin (m + 1), (if h : 0 < k.val ∧ k.val < m then
        (2 * v k - (3 / 8) * (gFun (v ⟨k.val - 1, by omega⟩ + v k) +
          gFun (v k + v ⟨k.val + 1, by omega⟩))) * (v' k - v k) else 0) = grad * t := by
      rw [Finset.sum_eq_single j]
      · simp [hj0, hjm, v', grad]
      · intro k _ hk; simp [v', Function.update_of_ne hk]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hsq_eq : ∑ i : Fin m, ((v' i.castSucc - v i.castSucc) ^ 2 + (v' i.succ - v i.succ) ^ 2) = 2 * t ^ 2 := by
      have hs1 : ∑ i : Fin m, (v' i.castSucc - v i.castSucc) ^ 2 = t ^ 2 := by
        rw [Finset.sum_eq_single ⟨j.val, hjm⟩]
        · simp [v', show (⟨j.val, hjm⟩ : Fin m).castSucc = j from Fin.ext rfl]
        · intro i _ hi
          have hne : i.castSucc ≠ j := fun h => hi (Fin.ext (by simpa using congrArg Fin.val h))
          simp [v', Function.update_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hs2 : ∑ i : Fin m, (v' i.succ - v i.succ) ^ 2 = t ^ 2 := by
        rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
        · simp [v', show (⟨j.val - 1, by omega⟩ : Fin m).succ = j from Fin.ext (by dsimp; omega)]
        · intro i _ hi
          have hne : i.succ ≠ j := fun h => hi (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))
          simp [v', Function.update_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_add_distrib, hs1, hs2]; ring
    have hle : finF m v ≤ finF m v' := hmin hmem
    rw [hlin, hlin_eq, hsq_eq] at hsc
    linarith only [hsc, hle]
  have hb1 := hg_bd (v ⟨j.val - 1, by omega⟩ + v j)
    ((abs_add_le _ _).trans (by unfold δ₁ at *; linarith [hv.2.2 ⟨j.val - 1, by omega⟩, hv.2.2 j]))
  have hb2 := hg_bd (v j + v ⟨j.val + 1, by omega⟩)
    ((abs_add_le _ _).trans (by unfold δ₁ at *; linarith [hv.2.2 j, hv.2.2 ⟨j.val + 1, by omega⟩]))
  have hb1' : |(3 / 8 : ℝ) * gFun (v ⟨j.val - 1, by omega⟩ + v j)| ≤ (4 / 5) * δ₁ := by
    calc _ ≤ (2 / 5) * |v ⟨j.val - 1, by omega⟩ + v j| := hb1
      _ ≤ (2 / 5) * (δ₁ + δ₁) := by gcongr; exact (abs_add_le _ _).trans (add_le_add (hv.2.2 _) (hv.2.2 _))
      _ = (4 / 5) * δ₁ := by ring
  have hb2' : |(3 / 8 : ℝ) * gFun (v j + v ⟨j.val + 1, by omega⟩)| ≤ (4 / 5) * δ₁ := by
    calc _ ≤ (2 / 5) * |v j + v ⟨j.val + 1, by omega⟩| := hb2
      _ ≤ (2 / 5) * (δ₁ + δ₁) := by gcongr; exact (abs_add_le _ _).trans (add_le_add (hv.2.2 _) (hv.2.2 _))
      _ = (4 / 5) * δ₁ := by ring
  have hneg_ok : -δ₁ < v j → grad ≤ 0 := by
    intro hgt; by_contra hpos; push Not at hpos
    set t := -min ((v j + δ₁) / 2) (grad / 2)
    have ht_neg : t < 0 := by dsimp [t]; linarith [lt_min (by linarith : 0 < (v j + δ₁) / 2) (by linarith : 0 < grad / 2)]
    have hbd : ∀ i, |Function.update v j (v j + t) i| ≤ δ₁ := fun i => by
      by_cases hi : i = j
      · rw [hi, Function.update_self, abs_le]
        constructor <;> linarith [min_le_left ((v j + δ₁) / 2) (grad / 2), (abs_le.mp (hv.2.2 j)).2]
      · rw [Function.update_of_ne hi]; exact hv.2.2 i
    nlinarith only [hstep t hbd, ht_neg, hpos, min_le_right ((v j + δ₁) / 2) (grad / 2)]
  have hpos_ok : v j < δ₁ → 0 ≤ grad := by
    intro hlt; by_contra hneg; push Not at hneg
    set t := min ((δ₁ - v j) / 2) (-grad / 2)
    have ht_pos : 0 < t := lt_min (by linarith) (by linarith)
    have hbd : ∀ i, |Function.update v j (v j + t) i| ≤ δ₁ := fun i => by
      by_cases hi : i = j
      · rw [hi, Function.update_self, abs_le]
        constructor <;> linarith [min_le_left ((δ₁ - v j) / 2) (-grad / 2), (abs_le.mp (hv.2.2 j)).1]
      · rw [Function.update_of_ne hi]; exact hv.2.2 i
    nlinarith only [hstep t hbd, ht_pos, hneg, min_le_right ((δ₁ - v j) / 2) (-grad / 2)]
  by_cases htop : v j = δ₁
  · have := hneg_ok (by linarith [δ₁_pos]); dsimp [grad] at this; rw [htop] at this hb1' hb2'
    rw [mul_add] at this; linarith [(abs_le.mp hb1').2, (abs_le.mp hb2').2, δ₁_pos]
  · by_cases hbot : v j = -δ₁
    · have := hpos_ok (by linarith [δ₁_pos]); dsimp [grad] at this; rw [hbot] at this hb1' hb2'
      rw [mul_add] at this; linarith [(abs_le.mp hb1').1, (abs_le.mp hb2').1, δ₁_pos]
    · exact le_antisymm (hneg_ok (lt_of_le_of_ne (abs_le.mp (hv.2.2 j)).1 (Ne.symm hbot)))
        (hpos_ok (lt_of_le_of_ne (abs_le.mp (hv.2.2 j)).2 htop))

lemma finMin_interior_margin {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : |a| ≤ δ₁) (hb : |b| ≤ δ₁)
    (j : Fin (m + 1)) (hj0 : 0 < j.val) (hjm : j.val < m) :
    |finMin a b m j| ≤ (2 / 3) * δ₁ := by
  have hEL := finMin_EL hm ha hb j hj0 hjm
  have hv := (finMin_spec hm ha hb).1.2.2
  have hg_bd : ∀ t : ℝ, |t| ≤ 1 / 8 → |(3 / 8 : ℝ) * gFun t| ≤ (2 / 5) * |t| := by
    intro t ht
    have := (gFun_diff_bounds ht (by simp : |(0 : ℝ)| ≤ 1 / 8)).1
    rw [show gFun 0 = 0 by simp [gFun, rr_zero], sub_zero, sub_zero] at this
    rw [abs_mul, show |(3 / 8 : ℝ)| = 3 / 8 by norm_num]; linarith
  have h1 := hg_bd (finMin a b m ⟨j.val - 1, by omega⟩ + finMin a b m j)
    ((abs_add_le _ _).trans (by unfold δ₁ at *; linarith [hv ⟨j.val - 1, by omega⟩, hv j]))
  have h2 := hg_bd (finMin a b m j + finMin a b m ⟨j.val + 1, by omega⟩)
    ((abs_add_le _ _).trans (by unfold δ₁ at *; linarith [hv j, hv ⟨j.val + 1, by omega⟩]))
  have hsum : 2 * |finMin a b m j| ≤
      (2 / 5) * (|finMin a b m ⟨j.val - 1, by omega⟩| + |finMin a b m j|) +
      (2 / 5) * (|finMin a b m j| + |finMin a b m ⟨j.val + 1, by omega⟩|) := by
    have heq : 2 * finMin a b m j =
        (3 / 8) * gFun (finMin a b m ⟨j.val - 1, by omega⟩ + finMin a b m j) +
        (3 / 8) * gFun (finMin a b m j + finMin a b m ⟨j.val + 1, by omega⟩) := by linarith
    have hab := congrArg abs heq
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at hab
    have htri := abs_add_le ((3 / 8) * gFun (finMin a b m ⟨j.val - 1, by omega⟩ + finMin a b m j))
      ((3 / 8) * gFun (finMin a b m j + finMin a b m ⟨j.val + 1, by omega⟩))
    have ht1 := abs_add_le (finMin a b m ⟨j.val - 1, by omega⟩) (finMin a b m j)
    have ht2 := abs_add_le (finMin a b m j) (finMin a b m ⟨j.val + 1, by omega⟩)
    linarith
  linarith [hv ⟨j.val - 1, by omega⟩, hv ⟨j.val + 1, by omega⟩]

lemma finMin_neg {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : |a| ≤ δ₁) (hb : |b| ≤ δ₁) :
    finMin (-a) (-b) m = fun i => -finMin a b m i := by
  have hspec := finMin_spec hm ha hb
  have hev : ∀ v : Fin (m + 1) → ℝ, finF m (fun i => -v i) = finF m v := fun v =>
    Finset.sum_congr rfl fun i _ => by unfold edgeL; simp only [neg_sq, show -v i.castSucc + -v i.succ = -(v i.castSucc + v i.succ) by ring, rr_neg]
  symm
  refine finMin_eq_of_min hm (by rwa [abs_neg]) (by rwa [abs_neg])
    ⟨by simp [hspec.1.1], by simp [hspec.1.2.1], fun i => by simpa using hspec.1.2.2 i⟩
    (fun w hw => ?_)
  have hw' : (fun i => -w i) ∈ finAdm δ₁ a b m :=
    ⟨by simp [hw.1], by simp [hw.2.1], fun i => by simpa using hw.2.2 i⟩
  change finF m (fun i => -finMin a b m i) ≤ finF m w
  rw [hev, ← hev w]; exact hspec.2 hw'

lemma finMin_rev {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : |a| ≤ δ₁) (hb : |b| ≤ δ₁) :
    finMin b a m = fun i => finMin a b m i.rev := by
  have hspec := finMin_spec hm ha hb
  have hrev : ∀ v : Fin (m + 1) → ℝ, finF m (fun i => v i.rev) = finF m v := fun v => by
    unfold finF
    refine Finset.sum_bij (fun i _ => i.rev) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro x _ y _ h; exact Fin.rev_injective h
    · intro y _; exact ⟨y.rev, Finset.mem_univ _, Fin.rev_rev y⟩
    · intro i _
      change edgeL (v i.castSucc.rev) (v i.succ.rev) = edgeL (v i.rev.castSucc) (v i.rev.succ)
      rw [Fin.rev_castSucc, Fin.rev_succ]
      unfold edgeL; rw [add_comm (v i.rev.succ) (v i.rev.castSucc), add_comm (v i.rev.succ ^ 2)]
  symm
  refine finMin_eq_of_min hm hb ha
    ⟨by simp [hspec.1.2.1], by simp [hspec.1.1], fun i => hspec.1.2.2 i.rev⟩
    (fun w hw => ?_)
  have hw' : (fun i => w i.rev) ∈ finAdm δ₁ a b m :=
    ⟨by simp [hw.2.1], by simp [hw.1], fun i => hw.2.2 i.rev⟩
  change finF m (fun i => finMin a b m i.rev) ≤ finF m w
  rw [hrev, ← hrev w]; exact hspec.2 hw'

lemma finE_neg {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : |a| ≤ δ₁) (hb : |b| ≤ δ₁) :
    finE (-a) (-b) m = finE a b m := by
  unfold finE; rw [finMin_neg hm ha hb]
  exact Finset.sum_congr rfl fun i _ => by
    unfold edgeL; simp only [neg_sq, show -finMin a b m i.castSucc + -finMin a b m i.succ =
      -(finMin a b m i.castSucc + finMin a b m i.succ) by ring, rr_neg]

lemma finE_rev {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : |a| ≤ δ₁) (hb : |b| ≤ δ₁) :
    finE b a m = finE a b m := by
  unfold finE; rw [finMin_rev hm ha hb]
  refine Finset.sum_bij (fun i _ => i.rev) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.rev_injective h) (fun y _ => ⟨y.rev, Finset.mem_univ _, Fin.rev_rev y⟩) ?_
  intro i _; dsimp only; rw [Fin.rev_castSucc, Fin.rev_succ]
  unfold edgeL; rw [add_comm (finMin a b m i.rev.succ) (finMin a b m i.rev.castSucc)]
  rw [add_comm (finMin a b m i.rev.succ ^ 2)]

lemma finMin_energy_sum_le {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : |a| ≤ δ₁) (hb : |b| ≤ δ₁) :
    finE a b m ≤ (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) ∧
    ∑ i : Fin m, (finMin a b m i.castSucc + finMin a b m i.succ) ^ 2 ≤ 10 * (a ^ 2 + b ^ 2) ∧
    ∑ i : Fin m, (kFun (finMin a b m i.castSucc + finMin a b m i.succ) - 3 / 8) ≤
      6 * (a ^ 2 + b ^ 2) := by
  have hspec := finMin_spec hm ha hb
  have hE_le : finE a b m ≤ (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) := by
    by_cases hm1 : m = 1
    · subst hm1
      have h0 : finMin a b 1 0 = a := hspec.1.1
      have h1 : finMin a b 1 (Fin.last 1) = b := hspec.1.2.1
      unfold finE finF
      rw [Fin.sum_univ_one]
      change edgeL (finMin a b 1 0) (finMin a b 1 (Fin.last 1)) ≤ _
      rw [h0, h1]
      exact (edgeL_bounds ha hb).2
    · have hm2 : 2 ≤ m := by omega
      let y : Fin (m + 1) → ℝ := fun i => if i = 0 then a else if i = Fin.last m then b else 0
      have hym : y ∈ finAdm δ₁ a b m := by
        refine ⟨by simp [y], by simp [y, show (Fin.last m : Fin (m + 1)) ≠ 0 from fun h => by
          have := congrArg Fin.val h; simp at this; omega], fun i => ?_⟩
        dsimp [y]; split_ifs; exact ha; exact hb; rw [abs_zero]; exact δ₁_pos.le
      have hFy : finF m y = edgeL a 0 + edgeL 0 b := by
        unfold finF
        have h0_ne : (⟨0, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        calc ∑ i : Fin m, edgeL (y i.castSucc) (y i.succ)
            = edgeL (y (⟨0, by omega⟩ : Fin m).castSucc) (y (⟨0, by omega⟩ : Fin m).succ) +
              edgeL (y (⟨m - 1, by omega⟩ : Fin m).castSucc) (y (⟨m - 1, by omega⟩ : Fin m).succ) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin m)),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0_ne.symm, Finset.mem_univ _⟩)]
              have hz : ∑ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin m)).erase ⟨m - 1, by omega⟩,
                  edgeL (y i.castSucc) (y i.succ) = 0 := by
                refine Finset.sum_eq_zero fun i hi => ?_
                simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
                have h1 : i.val ≠ m - 1 := fun h => hi.1 (Fin.ext h)
                have h2 : i.val ≠ 0 := fun h => hi.2 (Fin.ext h)
                have hy1 : y i.castSucc = 0 := by
                  dsimp [y]; rw [ite_eq_right (show i.castSucc ≠ 0 from fun h => h2 (by simpa using congrArg Fin.val h)),
                    ite_eq_right (show i.castSucc ≠ Fin.last m from fun h => by have := congrArg Fin.val h; simp at this; omega)]
                have hy2 : y i.succ = 0 := by
                  dsimp [y]; split_ifs with h_b
                  · exfalso; have := congrArg Fin.val h_b; simp at this; omega
                  · rfl
                rw [hy1, hy2]; simp [edgeL, rr_zero]
              linarith
          _ = edgeL a 0 + edgeL 0 b := by
              have ha1 : y (⟨0, by omega⟩ : Fin m).castSucc = a := by simp [y]
              have ha2 : y (⟨0, by omega⟩ : Fin m).succ = 0 := by
                dsimp [y]; split_ifs with h_b
                · exfalso; have := congrArg Fin.val h_b; simp at this; omega
                · rfl
              have hb1 : y (⟨m - 1, by omega⟩ : Fin m).castSucc = 0 := by
                dsimp [y]; split_ifs with h_a h_b
                · exfalso; have := congrArg Fin.val h_a; simp at this; omega
                · exfalso; have := congrArg Fin.val h_b; simp at this; omega
                · rfl
              have hb2 : y (⟨m - 1, by omega⟩ : Fin m).succ = b := by
                have heq : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m := Fin.ext (by dsimp; omega)
                rw [heq]; simp [y, show (Fin.last m : Fin (m + 1)) ≠ 0 from fun h => by
                  have := congrArg Fin.val h; simp at this; omega]
              rw [ha1, ha2, hb1, hb2]
      have hL1 := edgeL_zero_right_le ha
      have hL2 : edgeL 0 b ≤ (5 / 16 : ℝ) * b ^ 2 := by
        have := edgeL_zero_right_le hb
        unfold edgeL at this ⊢; rwa [add_comm (0 ^ 2), add_comm (0 : ℝ)]
      have hm_le : finE a b m ≤ finF m y := hspec.2 hym
      linarith [sq_nonneg a, sq_nonneg b]
  have hsq : ∑ i : Fin m, (finMin a b m i.castSucc + finMin a b m i.succ) ^ 2 ≤
      10 * (a ^ 2 + b ^ 2) := by
    have hlb : ∑ i : Fin m, (1 / 20 : ℝ) * (finMin a b m i.castSucc + finMin a b m i.succ) ^ 2 ≤ finE a b m := by
      unfold finE finF
      refine Finset.sum_le_sum fun i _ => ?_
      have hb' := (edgeL_bounds (hspec.1.2.2 i.castSucc) (hspec.1.2.2 i.succ)).1
      nlinarith only [hb', sq_nonneg (finMin a b m i.castSucc - finMin a b m i.succ)]
    rw [← Finset.mul_sum] at hlb; linarith
  have hk : ∑ i : Fin m, (kFun (finMin a b m i.castSucc + finMin a b m i.succ) - 3 / 8) ≤
      6 * (a ^ 2 + b ^ 2) := by
    calc _ ≤ ∑ i : Fin m, (3 / 5 : ℝ) * (finMin a b m i.castSucc + finMin a b m i.succ) ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            (kFun_bounds ((abs_add_le _ _).trans (by unfold δ₁ at *; linarith [hspec.1.2.2 i.castSucc, hspec.1.2.2 i.succ]))).2.2
      _ = (3 / 5 : ℝ) * ∑ i : Fin m, (finMin a b m i.castSucc + finMin a b m i.succ) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ 6 * (a ^ 2 + b ^ 2) := by linarith
  exact ⟨hE_le, hsq, hk⟩

/-! ### Constant-coefficient tridiagonal operator `T0`, Green kernel, and `T(k)` -/

noncomputable def p0 : ℝ := 3 / 8

noncomputable def triApply {m : ℕ} (k : Fin m → ℝ) (w : Fin (m + 1) → ℝ) (j : Fin (m + 1)) : ℝ :=
  if h : 0 < j.val ∧ j.val < m then
    2 * w j - k ⟨j.val - 1, by omega⟩ * (w ⟨j.val - 1, by omega⟩ + w j) -
      k ⟨j.val, h.2⟩ * (w j + w ⟨j.val + 1, by omega⟩)
  else 0

lemma triApply_quad {m : ℕ} (k : Fin m → ℝ) (w : Fin (m + 1) → ℝ)
    (hw0 : w 0 = 0) (hwm : w (Fin.last m) = 0) :
    ∑ j : Fin (m + 1), w j * triApply k w j =
      ∑ i : Fin m, (w i.castSucc ^ 2 + w i.succ ^ 2 - k i * (w i.castSucc + w i.succ) ^ 2) := by
  have h1 : ∑ i : Fin m, w i.castSucc ^ 2 =
      ∑ j : Fin (m + 1), (if j.val < m then w j ^ 2 else 0) := by
    rw [← Finset.sum_filter]
    exact Finset.sum_bij (fun i _ => i.castSucc) (fun i _ => by simp [i.isLt])
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                      exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  have h2 : ∑ i : Fin m, w i.succ ^ 2 =
      ∑ j : Fin (m + 1), (if 0 < j.val then w j ^ 2 else 0) := by
    rw [← Finset.sum_filter]
    exact Finset.sum_bij (fun i _ => i.succ) (fun i _ => by simp)
      (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun j hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                      exact ⟨⟨j.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun _ _ => rfl)
  have h3 : ∑ i : Fin m, k i * (w i.castSucc + w i.succ) ^ 2 =
      ∑ j : Fin (m + 1),
        ((if h : j.val < m then k ⟨j.val, h⟩ * w j * (w j + w ⟨j.val + 1, by omega⟩) else 0) +
         (if h : 0 < j.val then k ⟨j.val - 1, by omega⟩ * w j * (w ⟨j.val - 1, by omega⟩ + w j) else 0)) := by
    rw [Finset.sum_add_distrib]
    have ha : ∑ i : Fin m, k i * w i.castSucc * (w i.castSucc + w i.succ) =
        ∑ j : Fin (m + 1), (if h : j.val < m then k ⟨j.val, h⟩ * w j * (w j + w ⟨j.val + 1, by omega⟩) else 0) :=
      sum_fin_castSucc (fun i : Fin m => k i * w i.castSucc * (w i.castSucc + w i.succ))
    have hb : ∑ i : Fin m, k i * w i.succ * (w i.castSucc + w i.succ) =
        ∑ j : Fin (m + 1), (if h : 0 < j.val then k ⟨j.val - 1, by omega⟩ * w j * (w ⟨j.val - 1, by omega⟩ + w j) else 0) := by
      have h0 := sum_fin_succ (fun i : Fin m => k i * w i.succ * (w i.castSucc + w i.succ))
      refine h0.trans (Finset.sum_congr rfl fun j _ => ?_)
      split_ifs with hj
      · have hs : (⟨j.val - 1, by omega⟩ : Fin m).succ = j := Fin.ext (by dsimp; omega)
        have hc : (⟨j.val - 1, by omega⟩ : Fin m).castSucc = ⟨j.val - 1, by omega⟩ := Fin.ext rfl
        rw [hs, hc]
      · rfl
    rw [← ha, ← hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj0 : j.val = 0
  · have : j = 0 := Fin.ext hj0; subst this; simp [triApply, hw0]
  · by_cases hjm : j.val = m
    · have : j = Fin.last m := Fin.ext hjm; subst this; simp [triApply, hwm]
    · have h0 : 0 < j.val := by omega
      have hm : j.val < m := by omega
      simp only [triApply, h0, hm, and_self, ↓reduceDIte, ↓reduceIte]; ring

lemma triApply_coercive {m : ℕ} {k : Fin m → ℝ} (hk_lo : ∀ i, 3 / 8 ≤ k i) (hk_hi : ∀ i, k i ≤ 2 / 5)
    {w : Fin (m + 1) → ℝ} (hw0 : w 0 = 0) (hwm : w (Fin.last m) = 0) :
    (1 / 5 : ℝ) * ∑ i : Fin m, (w i.castSucc ^ 2 + w i.succ ^ 2) ≤
      ∑ j : Fin (m + 1), w j * triApply k w j ∧
    (1 / 5 : ℝ) * ∑ j : Fin (m + 1), w j ^ 2 ≤
      ∑ j : Fin (m + 1), w j * triApply k w j := by
  have h1 : (1 / 5 : ℝ) * ∑ i : Fin m, (w i.castSucc ^ 2 + w i.succ ^ 2) ≤
      ∑ j : Fin (m + 1), w j * triApply k w j := by
    rw [triApply_quad k w hw0 hwm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      nlinarith only [hk_lo i, hk_hi i, sq_nonneg (w i.castSucc - w i.succ), sq_nonneg (w i.castSucc + w i.succ)]
  have h2 : ∑ j : Fin (m + 1), w j ^ 2 ≤ ∑ i : Fin m, (w i.castSucc ^ 2 + w i.succ ^ 2) := by
    have ha : ∑ j : Fin (m + 1), (if j.val < m then w j ^ 2 else 0) = ∑ i : Fin m, w i.castSucc ^ 2 := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_bij (fun i _ => i.castSucc) (fun i _ => by simp [i.isLt])
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                        exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)).symm
    have hsum : ∑ j : Fin (m + 1), w j ^ 2 = ∑ j : Fin (m + 1), (if j.val < m then w j ^ 2 else 0) :=
      Finset.sum_congr rfl fun j _ => by
        by_cases hm : j.val < m
        · simp [hm]
        · have : j = Fin.last m := Fin.ext (show j.val = m by omega); subst this; simp [hwm]
    rw [hsum, ha, Finset.sum_add_distrib]
    linarith [Finset.sum_nonneg (s := Finset.univ) (f := fun i : Fin m => w i.succ ^ 2) (fun i _ => sq_nonneg _)]
  exact ⟨h1, by linarith⟩

lemma triApply_nonneg_of_rhs_nonneg {m : ℕ} {k : Fin m → ℝ}
    (hk_lo : ∀ i, 3 / 8 ≤ k i) (hk_hi : ∀ i, k i ≤ 2 / 5)
    {w : Fin (m + 1) → ℝ} (hw0 : 0 ≤ w 0) (hwm : 0 ≤ w (Fin.last m))
    (hrhs : ∀ j : Fin (m + 1), 0 < j.val → j.val < m → 0 ≤ triApply k w j) :
    ∀ j : Fin (m + 1), 0 ≤ w j := by
  by_contra hneg; push Not at hneg
  obtain ⟨j0, _, hmin⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  obtain ⟨j1, hj1⟩ := hneg
  have hlt0 : w j0 < 0 := lt_of_le_of_lt (hmin j1 (Finset.mem_univ _)) hj1
  have hj0_pos : 0 < j0.val := by
    by_contra h; have : j0 = 0 := Fin.ext (show j0.val = 0 by omega); rw [this] at hlt0; linarith
  have hj0_lt : j0.val < m := by
    by_contra h; have : j0 = Fin.last m := Fin.ext (show j0.val = m by omega); rw [this] at hlt0; linarith
  have hval := hrhs j0 hj0_pos hj0_lt
  unfold triApply at hval; rw [dite_eq_left ⟨hj0_pos, hj0_lt⟩] at hval
  have hprev : w j0 ≤ w ⟨j0.val - 1, by omega⟩ := hmin _ (Finset.mem_univ _)
  have hnext : w j0 ≤ w ⟨j0.val + 1, by omega⟩ := hmin _ (Finset.mem_univ _)
  nlinarith only [hval, hlt0, hprev, hnext, hk_lo ⟨j0.val - 1, by omega⟩, hk_hi ⟨j0.val - 1, by omega⟩,
    hk_lo ⟨j0.val, hj0_lt⟩, hk_hi ⟨j0.val, hj0_lt⟩]

/-- Exact Green kernel of `T0` on `{0, ..., m}` with zero boundary conditions. -/
noncomputable def green0 (m : ℕ) (i j : ℕ) : ℝ :=
  let a := min i j
  let b := max i j
  ((3 : ℝ) ^ (a : ℤ) - (3 : ℝ) ^ (-(a : ℤ))) *
    ((3 : ℝ) ^ ((m - b : ℕ) : ℤ) - (3 : ℝ) ^ (-((m - b : ℕ) : ℤ))) /
    ((3 : ℝ) ^ (m : ℤ) - (3 : ℝ) ^ (-(m : ℤ)))

lemma green0_nonneg {m i j : ℕ} (hm : 1 ≤ m) (hi : i ≤ m) (hj : j ≤ m) :
    0 ≤ green0 m i j := by
  unfold green0; dsimp only
  have hpow : ∀ n : ℕ, 0 ≤ (3 : ℝ) ^ (n : ℤ) - (3 : ℝ) ^ (-(n : ℤ)) := fun n => by
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ (n : ℤ) := one_le_zpow₀ (by norm_num) (by omega)
    have h2 : (3 : ℝ) ^ (-(n : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    linarith
  have hden : 0 < (3 : ℝ) ^ (m : ℤ) - (3 : ℝ) ^ (-(m : ℤ)) := by
    have h1 : (1 : ℝ) < (3 : ℝ) ^ (m : ℤ) := one_lt_zpow₀ (by norm_num) (by omega)
    have h2 : (3 : ℝ) ^ (-(m : ℤ)) < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by omega)
    linarith
  exact div_nonneg (mul_nonneg (hpow _) (hpow _)) hden.le

lemma green0_le_qPow {m i j : ℕ} (hm : 1 ≤ m) (hi : i ≤ m) (hj : j ≤ m) :
    green0 m i j ≤ qPow (if i ≤ j then j - i else i - j) := by
  unfold green0 qPow; dsimp only
  have hden_pos : 0 < (3 : ℝ) ^ (m : ℤ) - (3 : ℝ) ^ (-(m : ℤ)) := by
    have h1 : (1 : ℝ) < (3 : ℝ) ^ (m : ℤ) := one_lt_zpow₀ (by norm_num) (by omega)
    have h2 : (3 : ℝ) ^ (-(m : ℤ)) < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by omega)
    linarith
  rw [div_le_iff₀ hden_pos]
  set a := min i j
  set b := max i j
  have hba : (if i ≤ j then j - i else i - j) = b - a := by dsimp [a, b]; split_ifs <;> omega
  have hm_eq : (m : ℤ) = (a : ℤ) + ((b - a : ℕ) : ℤ) + ((m - b : ℕ) : ℤ) := by omega
  rw [hba]
  have hid : ((3 : ℝ) ^ (-(b - a : ℕ) : ℤ)) * ((3 : ℝ) ^ (m : ℤ) - (3 : ℝ) ^ (-(m : ℤ))) -
      ((3 : ℝ) ^ (a : ℤ) - (3 : ℝ) ^ (-(a : ℤ))) *
        ((3 : ℝ) ^ ((m - b : ℕ) : ℤ) - (3 : ℝ) ^ (-((m - b : ℕ) : ℤ))) =
      ((3 : ℝ) ^ (a : ℤ) - (3 : ℝ) ^ (-(a : ℤ))) * (3 : ℝ) ^ (-((m - b : ℕ) : ℤ)) +
      (3 : ℝ) ^ (-(a : ℤ)) * ((3 : ℝ) ^ ((m - b : ℕ) : ℤ) - (3 : ℝ) ^ (-((m - b : ℕ) : ℤ))) +
      (3 : ℝ) ^ (-(a : ℤ) - ((m - b : ℕ) : ℤ)) * (1 - (3 : ℝ) ^ (-2 * ((b - a : ℕ) : ℤ))) := by
    have h1 : (3 : ℝ) ^ (-((b - a : ℕ) : ℤ)) * (3 : ℝ) ^ (m : ℤ) =
        (3 : ℝ) ^ (a : ℤ) * (3 : ℝ) ^ ((m - b : ℕ) : ℤ) := by
      rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; congr 1; omega
    have h2 : (3 : ℝ) ^ (-((b - a : ℕ) : ℤ)) * (3 : ℝ) ^ (-(m : ℤ)) =
        (3 : ℝ) ^ (-(a : ℤ) - ((m - b : ℕ) : ℤ)) * (3 : ℝ) ^ (-2 * ((b - a : ℕ) : ℤ)) := by
      rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; congr 1; omega
    have h3 : (3 : ℝ) ^ (-(a : ℤ)) * (3 : ℝ) ^ (-((m - b : ℕ) : ℤ)) =
        (3 : ℝ) ^ (-(a : ℤ) - ((m - b : ℕ) : ℤ)) := by
      rw [← zpow_add₀ (by norm_num)]; congr 1
    calc _ = (3 : ℝ) ^ (-(b - a : ℕ) : ℤ) * (3 : ℝ) ^ (m : ℤ) -
            (3 : ℝ) ^ (-(b - a : ℕ) : ℤ) * (3 : ℝ) ^ (-(m : ℤ)) -
            ((3 : ℝ) ^ (a : ℤ) * (3 : ℝ) ^ ((m - b : ℕ) : ℤ) -
              (3 : ℝ) ^ (a : ℤ) * (3 : ℝ) ^ (-((m - b : ℕ) : ℤ)) -
              (3 : ℝ) ^ (-(a : ℤ)) * (3 : ℝ) ^ ((m - b : ℕ) : ℤ) +
              (3 : ℝ) ^ (-(a : ℤ)) * (3 : ℝ) ^ (-((m - b : ℕ) : ℤ))) := by ring
      _ = _ := by rw [h1, h2, ← h3]; ring
  have hnn : ∀ n : ℕ, 0 ≤ (3 : ℝ) ^ (n : ℤ) - (3 : ℝ) ^ (-(n : ℤ)) := fun n => by
    linarith [one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 3) (show (0 : ℤ) ≤ n by omega),
      zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 3) (show -(n : ℤ) ≤ 0 by omega)]
  have h1 := mul_nonneg (hnn a) (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-((m - b : ℕ) : ℤ)))
  have h2 := mul_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-(a : ℤ))) (hnn (m - b))
  have h3 := mul_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-(a : ℤ) - ((m - b : ℕ) : ℤ)))
    (show 0 ≤ 1 - (3 : ℝ) ^ (-2 * ((b - a : ℕ) : ℤ)) by
      linarith [zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 3) (show -2 * ((b - a : ℕ) : ℤ) ≤ 0 by omega)])
  have hq_eq : (3 : ℝ) ^ (-((b - a : ℕ) : ℤ)) = (3 : ℝ) ^ (-(b - a : ℕ) : ℤ) := rfl
  linarith

lemma green0_symm (m i j : ℕ) : green0 m i j = green0 m j i := by
  unfold green0; simp only [min_comm, max_comm]

lemma triApply_green0 {m : ℕ} (hm : 1 ≤ m) (r : Fin (m + 1)) (hr0 : 0 < r.val) (hrm : r.val < m)
    (j : Fin (m + 1)) (hj0 : 0 < j.val) (hjm : j.val < m) :
    triApply (fun _ : Fin m => p0) (fun i => green0 m i.val r.val) j = if j = r then 1 else 0 := by
  unfold triApply; rw [dif_pos ⟨hj0, hjm⟩]
  have hden_ne : (3 : ℝ) ^ (m : ℤ) - (3 : ℝ) ^ (-(m : ℤ)) ≠ 0 := by
    have h1 : (1 : ℝ) < (3 : ℝ) ^ (m : ℤ) := one_lt_zpow₀ (by norm_num) (by omega)
    have h2 : (3 : ℝ) ^ (-(m : ℤ)) < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by omega)
    linarith
  have hrec : ∀ n : ℤ, (10 / 3 : ℝ) * ((3 : ℝ) ^ n - (3 : ℝ) ^ (-n)) =
      ((3 : ℝ) ^ (n - 1) - (3 : ℝ) ^ (-(n - 1))) + ((3 : ℝ) ^ (n + 1) - (3 : ℝ) ^ (-(n + 1))) := by
    intro n
    have hp1 : (3 : ℝ) ^ (n - 1) = (3 : ℝ) ^ n / 3 := by rw [zpow_sub₀ (by norm_num)]; norm_num
    have hp2 : (3 : ℝ) ^ (n + 1) = (3 : ℝ) ^ n * 3 := by rw [zpow_add₀ (by norm_num)]; norm_num
    have hn1 : (3 : ℝ) ^ (-(n - 1)) = (3 : ℝ) ^ (-n) * 3 := by
      rw [show -(n - 1) = -n + 1 by ring, zpow_add₀ (by norm_num)]; norm_num
    have hn2 : (3 : ℝ) ^ (-(n + 1)) = (3 : ℝ) ^ (-n) / 3 := by
      rw [show -(n + 1) = -n - 1 by ring, zpow_sub₀ (by norm_num)]; norm_num
    rw [hp1, hp2, hn1, hn2]; ring
  have hsimp : 2 * green0 m j.val r.val - p0 * (green0 m (j.val - 1) r.val + green0 m j.val r.val) -
      p0 * (green0 m j.val r.val + green0 m (j.val + 1) r.val) =
      p0 * ((10 / 3 : ℝ) * green0 m j.val r.val - green0 m (j.val - 1) r.val - green0 m (j.val + 1) r.val) := by
    unfold p0; ring
  change 2 * green0 m j.val r.val - p0 * (green0 m (j.val - 1) r.val + green0 m j.val r.val) -
      p0 * (green0 m j.val r.val + green0 m (j.val + 1) r.val) = _
  rw [hsimp]
  by_cases hlt : j.val < r.val
  · rw [if_neg (fun h => by subst h; omega)]
    unfold green0; dsimp only
    rw [min_eq_left hlt.le, max_eq_right hlt.le,
      min_eq_left (by omega : j.val - 1 ≤ r.val), max_eq_right (by omega : j.val - 1 ≤ r.val),
      min_eq_left (by omega : j.val + 1 ≤ r.val), max_eq_right (by omega : j.val + 1 ≤ r.val)]
    have hr := hrec (j.val : ℤ)
    rw [show (j.val : ℤ) - 1 = ((j.val - 1 : ℕ) : ℤ) by omega,
        show (j.val : ℤ) + 1 = ((j.val + 1 : ℕ) : ℤ) by omega] at hr
    field_simp [hden_ne]
    have hz : 10 * ((3 : ℝ) ^ (j.val : ℤ) - (3 : ℝ) ^ (-(j.val : ℤ))) -
        3 * ((3 : ℝ) ^ ((j.val - 1 : ℕ) : ℤ) - (3 : ℝ) ^ (-((j.val - 1 : ℕ) : ℤ))) -
        3 * ((3 : ℝ) ^ ((j.val + 1 : ℕ) : ℤ) - (3 : ℝ) ^ (-((j.val + 1 : ℕ) : ℤ))) = 0 := by
      linarith only [hr]
    rw [show p0 * ((3 : ℝ) ^ ((m - r.val : ℕ) : ℤ) - (3 : ℝ) ^ (-((m - r.val : ℕ) : ℤ))) *
        (10 * ((3 : ℝ) ^ (j.val : ℤ) - (3 : ℝ) ^ (-(j.val : ℤ))) -
         3 * ((3 : ℝ) ^ ((j.val - 1 : ℕ) : ℤ) - (3 : ℝ) ^ (-((j.val - 1 : ℕ) : ℤ))) -
         3 * ((3 : ℝ) ^ ((j.val + 1 : ℕ) : ℤ) - (3 : ℝ) ^ (-((j.val + 1 : ℕ) : ℤ)))) =
        p0 * ((3 : ℝ) ^ ((m - r.val : ℕ) : ℤ) - (3 : ℝ) ^ (-((m - r.val : ℕ) : ℤ))) * 0 by rw [hz]]; ring
  · by_cases hgt : r.val < j.val
    · rw [ite_eq_right (fun h => by subst h; omega)]
      unfold green0; dsimp only
      rw [min_eq_right hgt.le, max_eq_left hgt.le,
        min_eq_right (by omega : r.val ≤ j.val - 1), max_eq_left (by omega : r.val ≤ j.val - 1),
        min_eq_right (by omega : r.val ≤ j.val + 1), max_eq_left (by omega : r.val ≤ j.val + 1)]
      have hr := hrec ((m - j.val : ℕ) : ℤ)
      rw [show ((m - j.val : ℕ) : ℤ) - 1 = ((m - (j.val + 1) : ℕ) : ℤ) by omega,
          show ((m - j.val : ℕ) : ℤ) + 1 = ((m - (j.val - 1) : ℕ) : ℤ) by omega] at hr
      field_simp [hden_ne]
      have hz : 10 * ((3 : ℝ) ^ ((m - j.val : ℕ) : ℤ) - (3 : ℝ) ^ (-((m - j.val : ℕ) : ℤ))) -
          3 * ((3 : ℝ) ^ ((m - (j.val + 1) : ℕ) : ℤ) - (3 : ℝ) ^ (-((m - (j.val + 1) : ℕ) : ℤ))) -
          3 * ((3 : ℝ) ^ ((m - (j.val - 1) : ℕ) : ℤ) - (3 : ℝ) ^ (-((m - (j.val - 1) : ℕ) : ℤ))) = 0 := by
        linarith only [hr]
      have hz' : 10 * ((3 : ℝ) ^ ((m - j.val : ℕ) : ℤ) - (3 : ℝ) ^ (-((m - j.val : ℕ) : ℤ))) -
          3 * ((3 : ℝ) ^ ((m - (j.val - 1) : ℕ) : ℤ) - (3 : ℝ) ^ (-((m - (j.val - 1) : ℕ) : ℤ))) -
          3 * ((3 : ℝ) ^ ((m - (j.val + 1) : ℕ) : ℤ) - (3 : ℝ) ^ (-((m - (j.val + 1) : ℕ) : ℤ))) = 0 := by
        linarith only [hz]
      rw [hz']; ring
    · have heq : j = r := Fin.ext (by omega)
      subst heq; rw [ite_eq_left rfl]
      unfold green0; dsimp only
      rw [min_self, max_self,
        min_eq_left (by omega : j.val - 1 ≤ j.val), max_eq_right (by omega : j.val - 1 ≤ j.val),
        min_eq_right (by omega : j.val ≤ j.val + 1), max_eq_left (by omega : j.val ≤ j.val + 1)]
      have hr := hrec (j.val : ℤ)
      have hsub1 : (3 : ℝ) ^ (((m - (j.val + 1) : ℕ) : ℤ)) = (3 : ℝ) ^ ((m - j.val : ℕ) : ℤ) / 3 := by
        rw [show ((m - (j.val + 1) : ℕ) : ℤ) = ((m - j.val : ℕ) : ℤ) - 1 by omega, zpow_sub₀ (by norm_num)]; norm_num
      have hsub2 : (3 : ℝ) ^ (-((m - (j.val + 1) : ℕ) : ℤ)) = (3 : ℝ) ^ (-((m - j.val : ℕ) : ℤ)) * 3 := by
        rw [show -((m - (j.val + 1) : ℕ) : ℤ) = -((m - j.val : ℕ) : ℤ) + 1 by omega, zpow_add₀ (by norm_num)]; norm_num
      have hadd1 : (3 : ℝ) ^ ((j.val - 1 : ℕ) : ℤ) = (3 : ℝ) ^ (j.val : ℤ) / 3 := by
        rw [show ((j.val - 1 : ℕ) : ℤ) = (j.val : ℤ) - 1 by omega, zpow_sub₀ (by norm_num)]; norm_num
      have hadd2 : (3 : ℝ) ^ (-((j.val - 1 : ℕ) : ℤ)) = (3 : ℝ) ^ (-(j.val : ℤ)) * 3 := by
        rw [show -((j.val - 1 : ℕ) : ℤ) = -(j.val : ℤ) + 1 by omega, zpow_add₀ (by norm_num)]; norm_num
      have hprod1 : (3 : ℝ) ^ (j.val : ℤ) * (3 : ℝ) ^ ((m - j.val : ℕ) : ℤ) = (3 : ℝ) ^ (m : ℤ) := by
        rw [← zpow_add₀ (by norm_num)]; congr 1; omega
      have hprod2 : (3 : ℝ) ^ (-(j.val : ℤ)) * (3 : ℝ) ^ (-((m - j.val : ℕ) : ℤ)) = (3 : ℝ) ^ (-(m : ℤ)) := by
        rw [← zpow_add₀ (by norm_num)]; congr 1; omega
      have hprod3 : (3 : ℝ) ^ (j.val : ℤ) * (3 : ℝ) ^ (-((m - j.val : ℕ) : ℤ)) =
          (3 : ℝ) ^ (j.val : ℤ) * (3 : ℝ) ^ (-((m - j.val : ℕ) : ℤ)) := rfl
      rw [hsub1, hsub2, hadd1, hadd2]; unfold p0; field_simp [hden_ne]
      nlinarith only [hprod1, hprod2]

lemma triApply_inv0_rep {m : ℕ} (hm : 1 ≤ m) {w : Fin (m + 1) → ℝ}
    (hw0 : w 0 = 0) (hwm : w (Fin.last m) = 0) (j : Fin (m + 1)) :
    w j = ∑ r : Fin (m + 1), green0 m j.val r.val * triApply (fun _ : Fin m => p0) w r := by
  let diff : Fin (m + 1) → ℝ := fun i =>
    w i - ∑ r : Fin (m + 1), green0 m i.val r.val * triApply (fun _ : Fin m => p0) w r
  have hg0 : ∀ r : Fin (m + 1), green0 m 0 r.val = 0 := fun r => by unfold green0; simp
  have hgm : ∀ r : Fin (m + 1), green0 m m r.val = 0 := fun r => by
    unfold green0; dsimp only; rw [max_eq_left (Nat.le_of_lt_succ r.isLt)]; simp
  have hd0 : diff 0 = 0 := by simp [diff, hw0, hg0]
  have hdm : diff (Fin.last m) = 0 := by simp [diff, hwm, hgm]
  have hTd : ∀ i : Fin (m + 1), 0 < i.val → i.val < m →
      triApply (fun _ : Fin m => p0) diff i = 0 := by
    intro i hi0 him
    have hlin : triApply (fun _ : Fin m => p0)
        (fun x => ∑ r : Fin (m + 1), green0 m x.val r.val * triApply (fun _ : Fin m => p0) w r) i =
        ∑ r : Fin (m + 1), triApply (fun _ : Fin m => p0) (fun x => green0 m x.val r.val) i *
          triApply (fun _ : Fin m => p0) w r := by
      have hterm : ∀ r : Fin (m + 1),
          triApply (fun _ : Fin m => p0) (fun x => green0 m x.val r.val) i *
            triApply (fun _ : Fin m => p0) w r =
          2 * (green0 m i.val r.val * triApply (fun _ : Fin m => p0) w r) -
          p0 * (green0 m (i.val - 1) r.val * triApply (fun _ : Fin m => p0) w r +
                green0 m i.val r.val * triApply (fun _ : Fin m => p0) w r) -
          p0 * (green0 m i.val r.val * triApply (fun _ : Fin m => p0) w r +
                green0 m (i.val + 1) r.val * triApply (fun _ : Fin m => p0) w r) := fun r => by
        unfold triApply; rw [dite_eq_left ⟨hi0, him⟩]; ring
      symm
      rw [Finset.sum_congr rfl fun r _ => hterm r]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      unfold triApply; rw [dite_eq_left ⟨hi0, him⟩]
    have hsub : triApply (fun _ : Fin m => p0) diff i =
        triApply (fun _ : Fin m => p0) w i -
        triApply (fun _ : Fin m => p0)
          (fun x => ∑ r : Fin (m + 1), green0 m x.val r.val * triApply (fun _ : Fin m => p0) w r) i := by
      let g : Fin (m + 1) → ℝ := fun x => ∑ r : Fin (m + 1), green0 m x.val r.val * triApply (fun _ : Fin m => p0) w r
      change triApply (fun _ : Fin m => p0) (fun x => w x - g x) i =
        triApply (fun _ : Fin m => p0) w i - triApply (fun _ : Fin m => p0) g i
      unfold triApply; rw [dite_eq_left ⟨hi0, him⟩, dite_eq_left ⟨hi0, him⟩, dite_eq_left ⟨hi0, him⟩]; ring
    rw [hsub, hlin]
    have hsum : ∑ r : Fin (m + 1), triApply (fun _ : Fin m => p0) (fun x => green0 m x.val r.val) i *
        triApply (fun _ : Fin m => p0) w r = triApply (fun _ : Fin m => p0) w i := by
      rw [Finset.sum_eq_single i]
      · rw [triApply_green0 hm i hi0 him i hi0 him, ite_eq_left rfl, one_mul]
      · intro r _ hri
        by_cases hr0 : r.val = 0
        · have : r = 0 := Fin.ext hr0; subst this; simp [triApply]
        · by_cases hrm : r.val = m
          · have : r = Fin.last m := Fin.ext hrm; subst this; simp [triApply]
          · rw [triApply_green0 hm r (by omega) (by omega) i hi0 him, ite_eq_right hri.symm, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    linarith
  have hcoerc := (triApply_coercive (k := fun _ : Fin m => p0)
    (fun _ => by unfold p0; norm_num) (fun _ => by unfold p0; norm_num) hd0 hdm).2
  have hzero : ∑ i : Fin (m + 1), diff i * triApply (fun _ : Fin m => p0) diff i = 0 :=
    Finset.sum_eq_zero fun i _ => by
      by_cases h : 0 < i.val ∧ i.val < m
      · rw [hTd i h.1 h.2, mul_zero]
      · unfold triApply; rw [dif_neg h, mul_zero]
  have hsq0 : ∑ i : Fin (m + 1), diff i ^ 2 = 0 := by
    have hnn := Finset.sum_nonneg (s := Finset.univ) (f := fun i : Fin (m + 1) => diff i ^ 2) (fun _ _ => sq_nonneg _)
    linarith
  have hd_j := Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (diff i)) |>.mp hsq0 j (Finset.mem_univ j)
  have : diff j = 0 := by nlinarith only [hd_j, sq_nonneg (diff j)]
  dsimp [diff] at this; linarith

lemma triApply_solve_exists_unique {m : ℕ} (hm : 1 ≤ m) {k : Fin m → ℝ}
    (hk_lo : ∀ i, 3 / 8 ≤ k i) (hk_hi : ∀ i, k i ≤ 2 / 5)
    (rhs : Fin (m + 1) → ℝ) (bL bR : ℝ) :
    ∃! w : Fin (m + 1) → ℝ, w 0 = bL ∧ w (Fin.last m) = bR ∧
      ∀ j : Fin (m + 1), 0 < j.val → j.val < m → triApply k w j = rhs j := by
  let S : Type := {v : Fin (m + 1) → ℝ // v 0 = 0 ∧ v (Fin.last m) = 0}
  -- Solve by minimizing quadratic energy `Q(w) = 1/2 * ∑ (w_i^2 + w_{i+1}^2 - k_i (w_i+w_{i+1})^2) - ∑ rhs_j * w_j`
  -- on the closed ball (coercivity gives a global minimizer on a compact ball!).
  let Q : (Fin (m + 1) → ℝ) → ℝ := fun w =>
    (1 / 2 : ℝ) * ∑ i : Fin m, (w i.castSucc ^ 2 + w i.succ ^ 2 - k i * (w i.castSucc + w i.succ) ^ 2) -
      ∑ j : Fin (m + 1), (if 0 < j.val ∧ j.val < m then rhs j * w j else 0)
  have hQ_cont : Continuous Q := by
    dsimp [Q]
    refine (continuous_const.mul (continuous_sum_fin _ fun i _ =>
      (((continuous_apply i.castSucc).pow 2).add ((continuous_apply i.succ).pow 2)).sub
        (continuous_const.mul (((continuous_apply i.castSucc).add (continuous_apply i.succ)).pow 2)))).sub
      (continuous_sum_fin _ fun j _ => by split_ifs; exact continuous_const.mul (continuous_apply j); exact continuous_const)
  let base : Fin (m + 1) → ℝ := fun j => if j = 0 then bL else if j = Fin.last m then bR else 0
  set C0 := 20 * (|Q base| + 1) + 100 * ∑ j : Fin (m + 1), |rhs j| ^ 2 + 10 * (bL ^ 2 + bR ^ 2) + 1
  set R := Real.sqrt (C0) + 1
  let K : Set (Fin (m + 1) → ℝ) :=
    {w | w 0 = bL ∧ w (Fin.last m) = bR ∧ ∀ j, |w j| ≤ R}
  have hK_comp : IsCompact K := by
    refine (isCompact_univ_pi fun _ : Fin (m + 1) => isCompact_Icc (a := -R) (b := R)).of_isClosed_subset ?_
      (fun w hw j _ => abs_le.mp (hw.2.2 j))
    have hc1 : IsClosed {w : Fin (m + 1) → ℝ | w 0 = bL} := isClosed_eq (continuous_apply 0) continuous_const
    have hc2 : IsClosed {w : Fin (m + 1) → ℝ | w (Fin.last m) = bR} := isClosed_eq (continuous_apply (Fin.last m)) continuous_const
    have hc3 : IsClosed {w : Fin (m + 1) → ℝ | ∀ j, |w j| ≤ R} := by
      have : {w : Fin (m + 1) → ℝ | ∀ j, |w j| ≤ R} = ⋂ j : Fin (m + 1), {w : Fin (m + 1) → ℝ | |w j| ≤ R} := by
        ext w; simp
      rw [this]; exact isClosed_iInter fun j => isClosed_le (continuous_apply j).abs continuous_const
    exact hc1.inter (hc2.inter hc3)
  have hbase_mem : base ∈ K := by
    have hm0 : m ≠ 0 := by omega
    refine ⟨by simp [base], by
      have hne : (Fin.last m : Fin (m + 1)) ≠ 0 := fun h => hm0 (by simpa using congrArg Fin.val h)
      simp [base, hne], fun j => ?_⟩
    dsimp [base]; split_ifs
    · have : bL ^ 2 ≤ C0 := by
        dsimp only [C0]; linarith [abs_nonneg (Q base), sq_nonneg bL, sq_nonneg bR,
          Finset.sum_nonneg (s := Finset.univ) (f := fun j : Fin (m + 1) => |rhs j| ^ 2) (fun _ _ => sq_nonneg _)]
      nlinarith only [this, Real.sq_sqrt (by linarith [sq_nonneg bL] : 0 ≤ C0), Real.sqrt_nonneg C0, sq_abs bL, abs_nonneg bL]
    · have : bR ^ 2 ≤ C0 := by
        dsimp only [C0]; linarith [abs_nonneg (Q base), sq_nonneg bL, sq_nonneg bR,
          Finset.sum_nonneg (s := Finset.univ) (f := fun j : Fin (m + 1) => |rhs j| ^ 2) (fun _ _ => sq_nonneg _)]
      nlinarith only [this, Real.sq_sqrt (by linarith [sq_nonneg bR] : 0 ≤ C0), Real.sqrt_nonneg C0, sq_abs bR, abs_nonneg bR]
    · rw [abs_zero]; positivity
  obtain ⟨w, hwK, hwmin⟩ := hK_comp.exists_isMinOn ⟨base, hbase_mem⟩ hQ_cont.continuousOn
  have hw_strict : ∀ j : Fin (m + 1), 0 < j.val → j.val < m → |w j| < R := by
    intro j hj0 hjm
    have hQle : Q w ≤ Q base := hwmin hbase_mem
    have hlb1 : (1 / 10 : ℝ) * ∑ i : Fin m, (w i.castSucc ^ 2 + w i.succ ^ 2) ≤
        (1 / 2 : ℝ) * ∑ i : Fin m, (w i.castSucc ^ 2 + w i.succ ^ 2 - k i * (w i.castSucc + w i.succ) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        nlinarith only [hk_lo i, hk_hi i, sq_nonneg (w i.castSucc - w i.succ), sq_nonneg (w i.castSucc + w i.succ)]
    have hlb2 : w j ^ 2 ≤ ∑ i : Fin m, (w i.castSucc ^ 2 + w i.succ ^ 2) := by
      have : w j ^ 2 = w (⟨j.val, hjm⟩ : Fin m).castSucc ^ 2 := rfl
      rw [this]
      calc w (⟨j.val, hjm⟩ : Fin m).castSucc ^ 2
          ≤ w (⟨j.val, hjm⟩ : Fin m).castSucc ^ 2 + w (⟨j.val, hjm⟩ : Fin m).succ ^ 2 := by linarith [sq_nonneg (w (⟨j.val, hjm⟩ : Fin m).succ)]
        _ ≤ ∑ i : Fin m, (w i.castSucc ^ 2 + w i.succ ^ 2) :=
            Finset.single_le_sum (f := fun i : Fin m => w i.castSucc ^ 2 + w i.succ ^ 2)
              (fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ _)
    have hcs : ∑ t : Fin (m + 1), (if 0 < t.val ∧ t.val < m then rhs t * w t else 0) ≤
        ∑ t : Fin (m + 1), (5 * |rhs t| ^ 2 + (1 / 20 : ℝ) * w t ^ 2) :=
      Finset.sum_le_sum fun t _ => by
        split_ifs
        · nlinarith only [sq_nonneg (10 * |rhs t| - |w t|),
            le_abs_self (rhs t * w t), abs_mul (rhs t) (w t), sq_abs (rhs t), sq_abs (w t)]
        · positivity
    have hsumw : ∑ t : Fin (m + 1), w t ^ 2 ≤ bR ^ 2 + ∑ i : Fin m, (w i.castSucc ^ 2 + w i.succ ^ 2) := by
      have ha : ∑ t : Fin (m + 1), (if t.val < m then w t ^ 2 else 0) = ∑ i : Fin m, w i.castSucc ^ 2 :=
        (sum_fin_castSucc (fun i : Fin m => w i.castSucc ^ 2)).symm.trans (Finset.sum_congr rfl fun t _ => by
          by_cases h : t.val < m <;> simp [h])
      have hb : ∑ t : Fin (m + 1), w t ^ 2 ≤
          bR ^ 2 + ∑ t : Fin (m + 1), (if t.val < m then w t ^ 2 else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last m)), hwK.2.1]
        refine add_le_add le_rfl ?_
        calc ∑ t ∈ Finset.univ.erase (Fin.last m), w t ^ 2
            = ∑ t ∈ Finset.univ.erase (Fin.last m), (if t.val < m then w t ^ 2 else 0) :=
              Finset.sum_congr rfl fun t ht => by
                simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ht
                rw [ite_eq_left (by have : t.val ≠ m := fun h => ht (Fin.ext h); omega)]
          _ ≤ ∑ t : Fin (m + 1), (if t.val < m then w t ^ 2 else 0) :=
              Finset.sum_le_univ_sum_of_nonneg fun t => by split_ifs; exact sq_nonneg _; norm_num
      rw [ha] at hb
      rw [Finset.sum_add_distrib]
      linarith [Finset.sum_nonneg (s := Finset.univ) (f := fun i : Fin m => w i.succ ^ 2) (fun _ _ => sq_nonneg _)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hcs
    have hQeq : (1 / 20 : ℝ) * w j ^ 2 ≤ Q base + 5 * ∑ t : Fin (m + 1), |rhs t| ^ 2 + (1 / 20) * bR ^ 2 := by
      have hQle' : (1 / 2 : ℝ) * ∑ i : Fin m, (w i.castSucc ^ 2 + w i.succ ^ 2 - k i * (w i.castSucc + w i.succ) ^ 2) -
          ∑ t : Fin (m + 1), (if 0 < t.val ∧ t.val < m then rhs t * w t else 0) ≤ Q base := hQle
      have h1 : (1 / 10 : ℝ) * ∑ i : Fin m, (w i.castSucc ^ 2 + w i.succ ^ 2) -
          (5 * ∑ t : Fin (m + 1), |rhs t| ^ 2 + (1 / 20 : ℝ) * ∑ t : Fin (m + 1), w t ^ 2) ≤ Q base := by
        linarith only [hQle', hlb1, hcs]
      have h2 : (1 / 20 : ℝ) * ∑ i : Fin m, (w i.castSucc ^ 2 + w i.succ ^ 2) ≤
          Q base + 5 * ∑ t : Fin (m + 1), |rhs t| ^ 2 + (1 / 20 : ℝ) * bR ^ 2 := by
        linarith only [h1, hsumw]
      linarith only [h2, hlb2]
    have hw_lt : w j ^ 2 < R ^ 2 := by
      have hC0 : w j ^ 2 ≤ C0 := by
        have h20 : w j ^ 2 ≤ 20 * Q base + 100 * ∑ t : Fin (m + 1), |rhs t| ^ 2 + bR ^ 2 := by
          linarith only [hQeq]
        dsimp only [C0]
        linarith [h20, le_abs_self (Q base), sq_nonneg bL, sq_nonneg bR,
          Finset.sum_nonneg (s := Finset.univ) (f := fun t : Fin (m + 1) => |rhs t| ^ 2) (fun _ _ => sq_nonneg _)]
      have hC0_nn : 0 ≤ C0 := by linarith [sq_nonneg (w j)]
      dsimp [R]; nlinarith only [hC0, Real.sq_sqrt hC0_nn, Real.sqrt_nonneg C0]
    nlinarith only [hw_lt, sq_abs (w j), abs_nonneg (w j), show 0 < R by dsimp [R]; positivity]
  have hEL : ∀ j : Fin (m + 1), 0 < j.val → j.val < m → triApply k w j = rhs j := by
    intro j hj0 hjm
    set δ := R - |w j|
    have hδ : 0 < δ := sub_pos.mpr (hw_strict j hj0 hjm)
    have hquad : ∀ t : ℝ, |t| ≤ δ → 0 ≤ (triApply k w j - rhs j) * t + t ^ 2 := by
      intro t ht
      let w' := Function.update w j (w j + t)
      have hw'K : w' ∈ K := ⟨by
        dsimp [w']; rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)]; exact hwK.1,
        by dsimp [w']; rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)]; exact hwK.2.1,
        fun i => by
          by_cases hi : i = j
          · subst hi; simp only [w', Function.update_self]
            exact (abs_add_le _ _).trans (by dsimp [δ] at ht; linarith)
          · simp only [w', Function.update_of_ne hi]; exact hwK.2.2 i⟩
      have hdiff : Q w' - Q w = (triApply k w j - rhs j) * t + (1 - (k ⟨j.val - 1, by omega⟩ + k ⟨j.val, hjm⟩) / 2) * t ^ 2 := by
        dsimp [Q]
        have hs_rhs : ∑ x : Fin (m + 1), (if 0 < x.val ∧ x.val < m then rhs x * w' x else 0) -
            ∑ x : Fin (m + 1), (if 0 < x.val ∧ x.val < m then rhs x * w x else 0) = rhs j * t := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
          · simp [hj0, hjm, w']; ring
          · intro x _ hx; simp [w', Function.update_of_ne hx]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        have hdiff_F : ∑ i : Fin m, (w' i.castSucc ^ 2 + w' i.succ ^ 2 - k i * (w' i.castSucc + w' i.succ) ^ 2) -
            ∑ i : Fin m, (w i.castSucc ^ 2 + w i.succ ^ 2 - k i * (w i.castSucc + w i.succ) ^ 2) =
            2 * (2 * w j - k ⟨j.val - 1, by omega⟩ * (w ⟨j.val - 1, by omega⟩ + w j) -
              k ⟨j.val, hjm⟩ * (w j + w ⟨j.val + 1, by omega⟩)) * t +
            (2 - k ⟨j.val - 1, by omega⟩ - k ⟨j.val, hjm⟩) * t ^ 2 := by
          rw [← Finset.sum_sub_distrib]
          have hne_i : (⟨j.val - 1, by omega⟩ : Fin m) ≠ ⟨j.val, hjm⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j.val - 1, by omega⟩ : Fin m)),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_i.symm, Finset.mem_univ (⟨j.val, hjm⟩ : Fin m)⟩)]
          have hz : ∑ i ∈ (Finset.univ.erase (⟨j.val - 1, by omega⟩ : Fin m)).erase ⟨j.val, hjm⟩,
              ((w' i.castSucc ^ 2 + w' i.succ ^ 2 - k i * (w' i.castSucc + w' i.succ) ^ 2) -
               (w i.castSucc ^ 2 + w i.succ ^ 2 - k i * (w i.castSucc + w i.succ) ^ 2)) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
            have h1 : i.castSucc ≠ j := fun h => hi.1 (Fin.ext (by simpa using congrArg Fin.val h))
            have h2 : i.succ ≠ j := fun h => hi.2 (Fin.ext (by
              have hv := congrArg Fin.val h; change i.val + 1 = j.val at hv
              change i.val = j.val - 1; omega))
            simp [w', Function.update_of_ne h1, Function.update_of_ne h2]
          have h1s : (⟨j.val - 1, by omega⟩ : Fin m).succ = j := Fin.ext (by dsimp; omega)
          have h1c : (⟨j.val - 1, by omega⟩ : Fin m).castSucc ≠ j := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have h1cv : (⟨j.val - 1, by omega⟩ : Fin m).castSucc = ⟨j.val - 1, by omega⟩ := Fin.ext rfl
          have h2c : (⟨j.val, hjm⟩ : Fin m).castSucc = j := Fin.ext rfl
          have h2s : (⟨j.val, hjm⟩ : Fin m).succ ≠ j := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have h2sv : (⟨j.val, hjm⟩ : Fin m).succ = ⟨j.val + 1, by omega⟩ := Fin.ext rfl
          rw [hz, h1s, h2c, add_zero]
          simp only [w', Function.update_self]
          rw [Function.update_of_ne h1c, Function.update_of_ne h2s, h1cv, h2sv]
          ring
        unfold triApply; rw [dite_eq_left ⟨hj0, hjm⟩]; linarith
      have hle : Q w ≤ Q w' := hwmin hw'K
      nlinarith only [hle, hdiff, hk_lo ⟨j.val - 1, by omega⟩, hk_lo ⟨j.val, hjm⟩, hk_hi ⟨j.val - 1, by omega⟩, hk_hi ⟨j.val, hjm⟩, sq_nonneg t]
    set g := triApply k w j - rhs j
    by_contra hne
    rcases lt_or_gt_of_ne hne with hn | hp
    · set t := min δ (-g / 2)
      have ht_pos : 0 < t := lt_min hδ (by linarith)
      nlinarith only [hquad t (by rw [abs_of_pos ht_pos]; exact min_le_left _ _),
        ht_pos, min_le_right δ (-g / 2), hn]
    · set t := -min δ (g / 2)
      have ht_neg : t < 0 := by dsimp [t]; linarith [lt_min hδ (by linarith : 0 < g / 2)]
      nlinarith only [hquad t (by rw [abs_of_neg ht_neg]; dsimp [t]; linarith [min_le_left δ (g / 2)]),
        ht_neg, min_le_right δ (g / 2), hp]
  refine ⟨w, ⟨hwK.1, hwK.2.1, hEL⟩, fun w' ⟨hw'0, hw'm, hEL'⟩ => ?_⟩
  let d : Fin (m + 1) → ℝ := fun i => w' i - w i
  have hd0 : d 0 = 0 := by simp [d, hw'0, hwK.1]
  have hdm : d (Fin.last m) = 0 := by simp [d, hw'm, hwK.2.1]
  have hTd : ∀ i : Fin (m + 1), 0 < i.val → i.val < m → triApply k d i = 0 := by
    intro i hi0 him
    have : triApply k d i = triApply k w' i - triApply k w i := by
      unfold triApply; rw [dite_eq_left ⟨hi0, him⟩, dite_eq_left ⟨hi0, him⟩, dite_eq_left ⟨hi0, him⟩]
      dsimp [d]; ring
    rw [this, hEL' i hi0 him, hEL i hi0 him, sub_self]
  have hcoerc := (triApply_coercive hk_lo hk_hi hd0 hdm).2
  have hzero : ∑ i : Fin (m + 1), d i * triApply k d i = 0 :=
    Finset.sum_eq_zero fun i _ => by
      by_cases h : 0 < i.val ∧ i.val < m
      · rw [hTd i h.1 h.2, mul_zero]
      · unfold triApply; rw [dif_neg h, mul_zero]
  have hsq0 : ∑ i : Fin (m + 1), d i ^ 2 = 0 := by
    have := Finset.sum_nonneg (s := Finset.univ) (f := fun i : Fin (m + 1) => d i ^ 2) (fun _ _ => sq_nonneg _)
    linarith
  funext i
  have hi0 := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (d j)) |>.mp hsq0 i (Finset.mem_univ i)
  have : d i = 0 := by nlinarith only [hi0, sq_nonneg (d i)]
  dsimp [d] at this; linarith

/-! ### Exact constant-coefficient solution `w0`, comparison bounds, and exponential decay -/

noncomputable def w0Sol (m : ℕ) (i : ℕ) : ℝ :=
  ((3 : ℝ) ^ (i : ℤ) - (3 : ℝ) ^ (-(i : ℤ))) / ((3 : ℝ) ^ (m : ℤ) - (3 : ℝ) ^ (-(m : ℤ)))

lemma w0Sol_bounds {m i : ℕ} (hm : 1 ≤ m) (hi : i ≤ m) :
    0 ≤ w0Sol m i ∧ w0Sol m i ≤ qPow (m - i) := by
  unfold w0Sol qPow
  have hden : 0 < (3 : ℝ) ^ (m : ℤ) - (3 : ℝ) ^ (-(m : ℤ)) := by
    linarith [one_lt_zpow₀ (by norm_num : (1 : ℝ) < 3) (show (0 : ℤ) < m by omega),
      zpow_lt_one_of_neg₀ (by norm_num : (1 : ℝ) < 3) (show -(m : ℤ) < 0 by omega)]
  constructor
  · exact div_nonneg (by linarith [one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 3) (show (0 : ℤ) ≤ i by omega),
      zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 3) (show -(i : ℤ) ≤ 0 by omega)]) hden.le
  · rw [div_le_iff₀ hden]
    have h1 : (3 : ℝ) ^ (-((m - i : ℕ) : ℤ)) * (3 : ℝ) ^ (m : ℤ) = (3 : ℝ) ^ (i : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; congr 1; omega
    have h2 : (3 : ℝ) ^ (-((m - i : ℕ) : ℤ)) * (3 : ℝ) ^ (-(m : ℤ)) ≤ (3 : ℝ) ^ (-(i : ℤ)) := by
      rw [← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega)
    rw [show (3 : ℝ) ^ (-((m - i : ℕ) : ℤ)) * ((3 : ℝ) ^ (m : ℤ) - (3 : ℝ) ^ (-(m : ℤ))) =
        (3 : ℝ) ^ (-((m - i : ℕ) : ℤ)) * (3 : ℝ) ^ (m : ℤ) -
        (3 : ℝ) ^ (-((m - i : ℕ) : ℤ)) * (3 : ℝ) ^ (-(m : ℤ)) by ring, h1]
    linarith [zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show -((m - i : ℕ) : ℤ) - m ≤ -(i : ℤ) by omega)]

lemma triApply_w0Sol {m : ℕ} (hm : 1 ≤ m) (j : Fin (m + 1)) (hj0 : 0 < j.val) (hjm : j.val < m) :
    triApply (fun _ : Fin m => p0) (fun i => w0Sol m i.val) j = 0 := by
  unfold triApply; rw [dite_eq_left ⟨hj0, hjm⟩]; dsimp only [w0Sol, p0]
  have hp1 : (3 : ℝ) ^ ((j.val - 1 : ℕ) : ℤ) = (3 : ℝ) ^ (j.val : ℤ) / 3 := by
    rw [show ((j.val - 1 : ℕ) : ℤ) = (j.val : ℤ) - 1 by omega, zpow_sub₀ (by norm_num)]; norm_num
  have hp2 : (3 : ℝ) ^ ((j.val + 1 : ℕ) : ℤ) = (3 : ℝ) ^ (j.val : ℤ) * 3 := by
    rw [show ((j.val + 1 : ℕ) : ℤ) = (j.val : ℤ) + 1 by omega, zpow_add₀ (by norm_num)]; norm_num
  have hn1 : (3 : ℝ) ^ (-((j.val - 1 : ℕ) : ℤ)) = (3 : ℝ) ^ (-(j.val : ℤ)) * 3 := by
    rw [show -((j.val - 1 : ℕ) : ℤ) = -(j.val : ℤ) + 1 by omega, zpow_add₀ (by norm_num)]; norm_num
  have hn2 : (3 : ℝ) ^ (-((j.val + 1 : ℕ) : ℤ)) = (3 : ℝ) ^ (-(j.val : ℤ)) / 3 := by
    rw [show -((j.val + 1 : ℕ) : ℤ) = -(j.val : ℤ) - 1 by omega, zpow_sub₀ (by norm_num)]; norm_num
  rw [hp1, hp2, hn1, hn2]; ring

/-- Bounds on the solution `w` of `T(k) w = 0, w 0 = 0, w m = 1` when `∑ (k_i - p0) ≤ 3/32`. -/
lemma tri_green_col_bounds {m : ℕ} (hm : 1 ≤ m) {k : Fin m → ℝ}
    (hk_lo : ∀ i, 3 / 8 ≤ k i) (hk_hi : ∀ i, k i ≤ 2 / 5)
    (hsum_k : ∑ i : Fin m, (k i - p0) ≤ 3 / 32)
    {w : Fin (m + 1) → ℝ} (hw0 : w 0 = 0) (hwm : w (Fin.last m) = 1)
    (hTw : ∀ j : Fin (m + 1), 0 < j.val → j.val < m → triApply k w j = 0) :
    (∀ j : Fin (m + 1), w0Sol m j.val ≤ w j ∧ w j ≤ 2 * qPow (m - j.val)) ∧
    |w ⟨m - 1, by omega⟩ - w0Sol m (m - 1)| ≤
      16 * ∑ r : Fin m, (k r - p0) * (qPow (m - 1 - r.val)) * (2 * qPow (m - r.val)) := by
  have hden_pos : 0 < (3 : ℝ) ^ (m : ℤ) - (3 : ℝ) ^ (-(m : ℤ)) := by
    linarith [one_lt_zpow₀ (by norm_num : (1 : ℝ) < 3) (show (0 : ℤ) < m by omega),
      zpow_lt_one_of_neg₀ (by norm_num : (1 : ℝ) < 3) (show -(m : ℤ) < 0 by omega)]
  have hw_nn : ∀ j : Fin (m + 1), 0 ≤ w j :=
    triApply_nonneg_of_rhs_nonneg hk_lo hk_hi (by linarith) (by linarith)
      (fun j hj0 hjm => by rw [hTw j hj0 hjm])
  let diff : Fin (m + 1) → ℝ := fun j => w j - w0Sol m j.val
  have hd0 : diff 0 = 0 := by simp [diff, hw0, w0Sol]
  have hdm : diff (Fin.last m) = 0 := by
    dsimp [diff]; rw [hwm]; simp only [w0Sol, Fin.val_last]
    rw [zpow_natCast, zpow_neg, zpow_natCast]
    have hne : (3 : ℝ) ^ m - ((3 : ℝ) ^ m)⁻¹ ≠ 0 := by
      have h1 : (1 : ℝ) < (3 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (by omega)
      have h2 : ((3 : ℝ) ^ m)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
      linarith
    rw [div_self hne, sub_self]
  have hT0d : ∀ (j : Fin (m + 1)) (hj0 : 0 < j.val) (hjm : j.val < m),
      triApply (fun _ : Fin m => p0) diff j =
        (k ⟨j.val - 1, by omega⟩ - p0) * (w ⟨j.val - 1, by omega⟩ + w j) +
        (k ⟨j.val, hjm⟩ - p0) * (w j + w ⟨j.val + 1, by omega⟩) := by
    intro j hj0 hjm
    have h1 := hTw j hj0 hjm
    have h2 := triApply_w0Sol hm j hj0 hjm
    unfold triApply at h1 h2 ⊢; rw [dif_pos ⟨hj0, hjm⟩] at h1 h2 ⊢
    dsimp [diff]; linarith
  have hT0d_nn : ∀ j : Fin (m + 1), 0 < j.val → j.val < m →
      0 ≤ triApply (fun _ : Fin m => p0) diff j := by
    intro j hj0 hjm; rw [hT0d j hj0 hjm]
    exact add_nonneg
      (mul_nonneg (by unfold p0; linarith [hk_lo ⟨j.val - 1, by omega⟩]) (add_nonneg (hw_nn _) (hw_nn _)))
      (mul_nonneg (by unfold p0; linarith [hk_lo ⟨j.val, hjm⟩]) (add_nonneg (hw_nn _) (hw_nn _)))
  have hge : ∀ j : Fin (m + 1), w0Sol m j.val ≤ w j := by
    intro j
    have := triApply_nonneg_of_rhs_nonneg (k := fun _ : Fin m => p0)
      (fun _ => by unfold p0; norm_num) (fun _ => by unfold p0; norm_num)
      (by rw [hd0]) (by rw [hdm]) hT0d_nn j
    dsimp [diff] at this; linarith
  have hrep : ∀ j : Fin (m + 1),
      diff j = ∑ r : Fin m, (k r - p0) * (w r.castSucc + w r.succ) *
        (green0 m j.val r.val + green0 m j.val (r.val + 1)) := by
    intro j
    rw [triApply_inv0_rep hm hd0 hdm j]
    have hsum_split : ∑ s : Fin (m + 1), green0 m j.val s.val * triApply (fun _ : Fin m => p0) diff s =
        (∑ s : Fin (m + 1), (if h : 0 < s.val ∧ s.val < m then
          green0 m j.val s.val * ((k ⟨s.val - 1, by omega⟩ - p0) * (w ⟨s.val - 1, by omega⟩ + w s)) else 0)) +
        (∑ s : Fin (m + 1), (if h : 0 < s.val ∧ s.val < m then
          green0 m j.val s.val * ((k ⟨s.val, h.2⟩ - p0) * (w s + w ⟨s.val + 1, by omega⟩)) else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h : 0 < s.val ∧ s.val < m
      · rw [dif_pos h, dif_pos h, hT0d s h.1 h.2]; ring
      · rw [dif_neg h, dif_neg h]; unfold triApply; rw [dif_neg h]; ring
    rw [hsum_split]
    have hg0_m : ∀ i : ℕ, green0 m i m = 0 := fun i => by
      unfold green0; dsimp only; by_cases hi : i ≤ m
      · rw [max_eq_right hi]; simp
      · simp
    have hg0_0 : ∀ i : ℕ, green0 m i 0 = 0 := fun i => by unfold green0; simp
    have hs1' : ∑ s : Fin (m + 1), (if h : 0 < s.val ∧ s.val < m then
          green0 m j.val s.val * ((k ⟨s.val - 1, by omega⟩ - p0) * (w ⟨s.val - 1, by omega⟩ + w s)) else 0) =
        ∑ r : Fin m, (k r - p0) * (w r.castSucc + w r.succ) * green0 m j.val (r.val + 1) := by
      have ha : ∑ s : Fin (m + 1), (if h : 0 < s.val ∧ s.val < m then
          green0 m j.val s.val * ((k ⟨s.val - 1, by omega⟩ - p0) * (w ⟨s.val - 1, by omega⟩ + w s)) else 0) =
        ∑ s : Fin (m + 1), (if h : 0 < s.val then
          green0 m j.val s.val * ((k ⟨s.val - 1, by omega⟩ - p0) * (w ⟨s.val - 1, by omega⟩ + w s)) else 0) :=
        Finset.sum_congr rfl fun s _ => by
          by_cases h0 : 0 < s.val
          · by_cases hm' : s.val < m
            · simp [h0, hm']
            · have hs_m : s.val = m := by omega
              simp [h0, hm', hs_m, hg0_m]
          · simp [h0]
      rw [ha]
      have hrew_r : ∑ r : Fin m, (k r - p0) * (w r.castSucc + w r.succ) * green0 m j.val (r.val + 1) =
          ∑ s : Fin (m + 1), (if h : 0 < s.val then
            green0 m j.val s.val * ((k ⟨s.val - 1, by omega⟩ - p0) * (w ⟨s.val - 1, by omega⟩ + w s)) else 0) := by
        rw [sum_fin_succ]
        refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs with hs
        · simp only [Fin.val_succ, Fin.eta]
          have hc : (⟨s.val - 1, by omega⟩ : Fin m).castSucc = ⟨s.val - 1, by omega⟩ := Fin.ext rfl
          have hsc : (⟨s.val - 1, by omega⟩ : Fin m).succ = s := Fin.ext (by dsimp; omega)
          rw [hc, hsc, show s.val - 1 + 1 = s.val by omega]; ring
        · rfl
      exact hrew_r.symm
    have hs2' : ∑ s : Fin (m + 1), (if h : 0 < s.val ∧ s.val < m then
          green0 m j.val s.val * ((k ⟨s.val, h.2⟩ - p0) * (w s + w ⟨s.val + 1, by omega⟩)) else 0) =
        ∑ r : Fin m, (k r - p0) * (w r.castSucc + w r.succ) * green0 m j.val r.val := by
      have ha : ∑ s : Fin (m + 1), (if h : 0 < s.val ∧ s.val < m then
          green0 m j.val s.val * ((k ⟨s.val, h.2⟩ - p0) * (w s + w ⟨s.val + 1, by omega⟩)) else 0) =
        ∑ s : Fin (m + 1), (if h : s.val < m then
          green0 m j.val s.val * ((k ⟨s.val, h⟩ - p0) * (w s + w ⟨s.val + 1, by omega⟩)) else 0) :=
        Finset.sum_congr rfl fun s _ => by
          by_cases hm' : s.val < m
          · by_cases h0 : 0 < s.val
            · simp [h0, hm']
            · have hs0 : s.val = 0 := by omega
              simp [h0, hm', hs0, hg0_0]
          · simp [hm']
      rw [ha]
      have hrew_r : ∑ r : Fin m, (k r - p0) * (w r.castSucc + w r.succ) * green0 m j.val r.val =
          ∑ s : Fin (m + 1), (if h : s.val < m then
            green0 m j.val s.val * ((k ⟨s.val, h⟩ - p0) * (w s + w ⟨s.val + 1, by omega⟩)) else 0) := by
        rw [sum_fin_castSucc]
        refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs with hs
        · have hc : (⟨s.val, hs⟩ : Fin m).castSucc = s := Fin.ext rfl
          have hsc : (⟨s.val, hs⟩ : Fin m).succ = ⟨s.val + 1, by omega⟩ := Fin.ext rfl
          rw [hc, hsc]; ring
        · rfl
      exact hrew_r.symm
    rw [hs1', hs2', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  -- Maximum weighted norm `M = max_j (w j / qPow (m - j))`!
  have hq_pos : ∀ n : ℕ, 0 < qPow n := fun n => zpow_pos (by norm_num) _
  obtain ⟨jM, _, hjM_max⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin (m + 1) => w j / qPow (m - j.val)) Finset.univ_nonempty
  set M := w jM / qPow (m - jM.val)
  have hw_le_M : ∀ j : Fin (m + 1), w j ≤ M * qPow (m - j.val) := fun j =>
    (div_le_iff₀ (hq_pos _)).mp (hjM_max j (Finset.mem_univ j))
  have hM_le2 : M ≤ 2 := by
    have hstep : w jM ≤ qPow (m - jM.val) + (16 / 3 : ℝ) * (∑ r : Fin m, (k r - p0)) * M * qPow (m - jM.val) := by
      have hw_eq : w jM = w0Sol m jM.val + diff jM := by dsimp [diff]; ring
      rw [hw_eq, hrep jM]
      have hw0_le := (w0Sol_bounds hm (by omega : jM.val ≤ m)).2
      have hterm : ∀ r : Fin m,
          (k r - p0) * (w r.castSucc + w r.succ) * (green0 m jM.val r.val + green0 m jM.val (r.val + 1)) ≤
          (16 / 3 : ℝ) * (k r - p0) * M * qPow (m - jM.val) := by
        intro r
        have hkr_nn : 0 ≤ k r - p0 := by unfold p0; linarith [hk_lo r]
        have hwr_le : w r.castSucc + w r.succ ≤ (4 / 3 : ℝ) * M * qPow (m - (r.val + 1)) := by
          have h1 := hw_le_M r.castSucc
          have h2 := hw_le_M r.succ
          have hq_rel : qPow (m - r.val) = (1 / 3 : ℝ) * qPow (m - (r.val + 1)) := by
            unfold qPow; rw [show -((m - r.val : ℕ) : ℤ) = -((m - (r.val + 1) : ℕ) : ℤ) - 1 by omega,
              zpow_sub₀ (by norm_num)]; norm_num; ring
          simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
          rw [hq_rel] at h1; linarith
        have hgr_le : green0 m jM.val r.val + green0 m jM.val (r.val + 1) ≤
            4 * qPow (if jM.val ≤ r.val + 1 then (r.val + 1) - jM.val else jM.val - (r.val + 1)) := by
          have g1 := green0_le_qPow hm (by omega : jM.val ≤ m) (by omega : r.val ≤ m)
          have g2 := green0_le_qPow hm (by omega : jM.val ≤ m) (by omega : r.val + 1 ≤ m)
          have hq_cmp : qPow (if jM.val ≤ r.val then r.val - jM.val else jM.val - r.val) ≤
              3 * qPow (if jM.val ≤ r.val + 1 then (r.val + 1) - jM.val else jM.val - (r.val + 1)) := by
            unfold qPow
            have hidx : -((if jM.val ≤ r.val then r.val - jM.val else jM.val - r.val : ℕ) : ℤ) ≤
                -((if jM.val ≤ r.val + 1 then (r.val + 1) - jM.val else jM.val - (r.val + 1) : ℕ) : ℤ) + 1 := by
              split_ifs <;> omega
            calc _ ≤ (3 : ℝ) ^ (-((if jM.val ≤ r.val + 1 then (r.val + 1) - jM.val else jM.val - (r.val + 1) : ℕ) : ℤ) + 1) :=
                  zpow_le_zpow_right₀ (by norm_num) hidx
              _ = 3 * _ := by rw [zpow_add₀ (by norm_num)]; norm_num; ring
          linarith
        have hq_prod : qPow (m - (r.val + 1)) *
            qPow (if jM.val ≤ r.val + 1 then (r.val + 1) - jM.val else jM.val - (r.val + 1)) ≤
            qPow (m - jM.val) := by
          unfold qPow; rw [← zpow_add₀ (by norm_num)]
          exact zpow_le_zpow_right₀ (by norm_num) (by split_ifs <;> omega)
        have hM_nn : 0 ≤ M := div_nonneg (hw_nn jM) (hq_pos _).le
        have hg_nn : 0 ≤ green0 m jM.val r.val + green0 m jM.val (r.val + 1) := by
          exact add_nonneg (green0_nonneg hm (by omega) (by omega)) (green0_nonneg hm (by omega) (by omega))
        calc _ ≤ (k r - p0) * ((4 / 3 : ℝ) * M * qPow (m - (r.val + 1))) *
                (4 * qPow (if jM.val ≤ r.val + 1 then (r.val + 1) - jM.val else jM.val - (r.val + 1))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hwr_le hkr_nn) hgr_le hg_nn
                (mul_nonneg hkr_nn (mul_nonneg (mul_nonneg (by norm_num) hM_nn) (hq_pos _).le))
          _ = (16 / 3 : ℝ) * (k r - p0) * M *
                (qPow (m - (r.val + 1)) *
                  qPow (if jM.val ≤ r.val + 1 then (r.val + 1) - jM.val else jM.val - (r.val + 1))) := by ring
          _ ≤ (16 / 3 : ℝ) * (k r - p0) * M * qPow (m - jM.val) :=
              mul_le_mul_of_nonneg_left hq_prod (mul_nonneg (mul_nonneg (by norm_num) hkr_nn) hM_nn)
      have hsum_le := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hterm r
      have hrew : ∑ r : Fin m, (16 / 3 : ℝ) * (k r - p0) * M * qPow (m - jM.val) =
          (16 / 3 : ℝ) * (∑ r : Fin m, (k r - p0)) * M * qPow (m - jM.val) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      linarith
    have hdiv : M ≤ 1 + (16 / 3 : ℝ) * (∑ r : Fin m, (k r - p0)) * M := by
      have := (div_le_iff₀ (hq_pos (m - jM.val))).mpr (by linarith : w jM ≤ (1 + (16 / 3 : ℝ) * (∑ r : Fin m, (k r - p0)) * M) * qPow (m - jM.val))
      exact this
    have hM_nn : 0 ≤ M := div_nonneg (hw_nn jM) (hq_pos _).le
    nlinarith only [hdiv, hsum_k, hM_nn]
  have hub : ∀ j : Fin (m + 1), w j ≤ 2 * qPow (m - j.val) := fun j =>
    (hw_le_M j).trans (mul_le_mul_of_nonneg_right hM_le2 (hq_pos _).le)
  refine ⟨fun j => ⟨hge j, hub j⟩, ?_⟩
  have hdiff_nn : 0 ≤ diff ⟨m - 1, by omega⟩ := sub_nonneg.mpr (hge ⟨m - 1, by omega⟩)
  rw [abs_of_nonneg hdiff_nn, hrep ⟨m - 1, by omega⟩, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  have hkr_nn : 0 ≤ k r - p0 := by unfold p0; linarith [hk_lo r]
  have hwr_le : w r.castSucc + w r.succ ≤ (4 / 3 : ℝ) * (2 * qPow (m - (r.val + 1))) := by
    have h1 := hub r.castSucc; have h2 := hub r.succ
    have hq_rel : qPow (m - r.val) = (1 / 3 : ℝ) * qPow (m - (r.val + 1)) := by
      unfold qPow; rw [show -((m - r.val : ℕ) : ℤ) = -((m - (r.val + 1) : ℕ) : ℤ) - 1 by omega,
        zpow_sub₀ (by norm_num)]; norm_num; ring
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; rw [hq_rel] at h1; linarith
  have hgr_le : green0 m (m - 1) r.val + green0 m (m - 1) (r.val + 1) ≤ 4 * qPow (m - 1 - r.val) := by
    have g1 := green0_le_qPow hm (by omega : m - 1 ≤ m) (by omega : r.val ≤ m)
    have g2 := green0_le_qPow hm (by omega : m - 1 ≤ m) (by omega : r.val + 1 ≤ m)
    have h1 : (if m - 1 ≤ r.val then r.val - (m - 1) else m - 1 - r.val) = m - 1 - r.val := by
      split_ifs <;> omega
    rw [h1] at g1
    have hq2 : qPow (if m - 1 ≤ r.val + 1 then r.val + 1 - (m - 1) else m - 1 - (r.val + 1)) ≤
        3 * qPow (m - 1 - r.val) := by
      unfold qPow
      calc _ ≤ (3 : ℝ) ^ (-((m - 1 - r.val : ℕ) : ℤ) + 1) :=
            zpow_le_zpow_right₀ (by norm_num) (by split_ifs <;> omega)
        _ = 3 * _ := by rw [zpow_add₀ (by norm_num)]; norm_num; ring
    linarith
  have hg_nn : 0 ≤ green0 m (m - 1) r.val + green0 m (m - 1) (r.val + 1) := by
    exact add_nonneg (green0_nonneg hm (by omega) (by omega)) (green0_nonneg hm (by omega) (by omega))
  calc _ ≤ (k r - p0) * ((4 / 3 : ℝ) * (2 * qPow (m - (r.val + 1)))) * (4 * qPow (m - 1 - r.val)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hwr_le hkr_nn) hgr_le hg_nn
          (mul_nonneg hkr_nn (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (hq_pos _).le)))
    _ = 16 * ((k r - p0) * qPow (m - 1 - r.val) * (2 * qPow (m - r.val))) := by
        have : qPow (m - (r.val + 1)) = 3 * qPow (m - r.val) := by
          unfold qPow; rw [show -((m - (r.val + 1) : ℕ) : ℤ) = -((m - r.val : ℕ) : ℤ) + 1 by omega,
            zpow_add₀ (by norm_num)]; norm_num; ring
        rw [this]; ring

end GeoHardJunction
