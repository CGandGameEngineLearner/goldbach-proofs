import Mathlib
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.Delaunay
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.LowGaussian
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.Perturb
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.EulerArea
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepTrace
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepUnfoldGeom
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepUnfoldStar

/-!
  Discrete radial-sweep unfolding on good Delaunay balls (LB5).
  Uses GeoCD.net.star and good_vertex_deg_six with an elementary
  gnomonic radial-sweep invariant (zero Jordan-curve or homotopy machinery).
  Follows EDGE-Public D1/paper.md section LB5.
-/

noncomputable section
namespace GeoSmoothMellin

open GeoCD Real
open scoped BigOperators Classical Matrix
open GeoCD.VertexStar (D)

structure LocalUnfold {n : ℕ} (x : Fin n → X) (i₀ j₀ : Fin n) (M : ℕ) where
  φ : ℤ × ℤ → Fin n
  unfold : Fin n → ℤ × ℤ
  starR : Fin n → Fin n → ℤ × ℤ
  R : ℝ
  φ_zero : φ (0, 0) = i₀
  φ_one : φ (1, 0) = j₀
  φ_mem : ∀ p, hexNorm p ≤ M → H n * chord (x i₀) (x (φ p)) < R
  unfold_φ : ∀ p, hexNorm p ≤ M → unfold (φ p) = p
  φ_inj : ∀ p q, hexNorm p ≤ M → hexNorm q ≤ M → φ p = φ q → p = q
  φ_edge : ∀ p u, hexNorm p ≤ M → hexNorm (p + u) ≤ M → u ∈ U6 → edge x (φ p) (φ (p + u))
  φ_starR : ∀ p u, hexNorm p ≤ M → hexNorm (p + u) ≤ M → u ∈ U6 → starR (φ p) (φ (p + u)) = u
  φ_face_pos : ∀ p u, hexNorm p ≤ M → hexNorm (p + u) ≤ M → hexNorm (p + mulZ u) ≤ M → u ∈ U6 →
    face x (φ p) (φ (p + u)) (φ (p + mulZ u)) ∧
      0 < D (x (φ p)) (x (φ (p + u))) (x (φ (p + mulZ u)))
  star_mem : ∀ a b, H n * chord (x i₀) (x a) < R → edge x a b → starR a b ∈ U6
  star_rot : ∀ a b c, H n * chord (x i₀) (x a) < R → face x a b c → 0 < D (x a) (x b) (x c) →
    starR a c = mulZ (starR a b)
  star_step : ∀ a b, H n * chord (x i₀) (x a) < R → H n * chord (x i₀) (x b) < R → edge x a b →
    unfold b = unfold a + starR a b ∧ starR b a = -starR a b

private lemma dot_symm_X (u v : X) : dot u v = dot v u := by
  unfold dot; simp only [Fin.sum_univ_three]; ring

private lemma eq_of_chord_zero {u v : X} (h : chord u v ≤ 0) : u = v :=
  eq_of_chord_eq_zero (le_antisymm h (chord_nonneg u v))

private lemma gnom_vin_chord {n : ℕ} {x : Fin n → X} {i₀ v : Fin n} {e1 e2 : X} {R : ℝ}
    (ha : sphere (x i₀)) (he1 : sphere e1) (he2 : sphere e2)
    (h12 : dot e1 e2 = 0) (h1a : dot e1 (x i₀) = 0) (h2a : dot e2 (x i₀) = 0)
    (hv_sph : sphere (x v)) (hHp : 0 < H n) (hR_lo : 2 ≤ R) (hRH : R / H n ≤ 1 / 30)
    (hpos : 0 < dot (x v) (x i₀))
    (hlt : ‖(⟨H n * (dot (x v) e1 / dot (x v) (x i₀)),
              H n * (dot (x v) e2 / dot (x v) (x i₀))⟩ : ℂ)‖ < R) :
    H n * chord (x i₀) (x v) ≤ 1.006 * R := by
  let g : ℂ := ⟨H n * (dot (x v) e1 / dot (x v) (x i₀)), H n * (dot (x v) e2 / dot (x v) (x i₀))⟩
  have hp := parseval_frame ha he1 he2 h12 h1a h2a (u := x v)
  rw [show dot (x v) (x v) = 1 from hv_sph] at hp
  have hns : ‖g‖ ^ 2 = H n ^ 2 * (dot (x v) e1 ^ 2 + dot (x v) e2 ^ 2) / dot (x v) (x i₀) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [g]; field_simp [hpos.ne']
  have htan_sq : dot (x v) e1 ^ 2 + dot (x v) e2 ^ 2 = 1 - dot (x v) (x i₀) ^ 2 := by linarith only [hp]
  have hfrac : (1 - dot (x v) (x i₀) ^ 2) / dot (x v) (x i₀) ^ 2 < (R / H n) ^ 2 := by
    rw [div_lt_iff₀ (sq_pos_of_pos hpos)]
    have hlt2 : ‖g‖ ^ 2 < R ^ 2 := pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide)
    rw [hns, htan_sq, div_lt_iff₀ (sq_pos_of_pos hpos)] at hlt2
    rw [div_pow, div_mul_eq_mul_div, lt_div_iff₀ (sq_pos_of_pos hHp)]
    linarith only [hlt2]
  have hinv_sq : 1 / dot (x v) (x i₀) ^ 2 < 1 + (R / H n) ^ 2 := by
    have : (1 - dot (x v) (x i₀) ^ 2) / dot (x v) (x i₀) ^ 2 = 1 / dot (x v) (x i₀) ^ 2 - 1 := by
      field_simp [hpos.ne']
    linarith only [hfrac, this]
  have hdot_lo : 1 / (1 + (R / H n) ^ 2) < dot (x v) (x i₀) ^ 2 := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (sq_pos_of_pos hpos)] at hinv_sq
    linarith only [hinv_sq]
  have hch_sq : (H n * chord (x i₀) (x v)) ^ 2 = 2 * H n ^ 2 * (1 - dot (x v) (x i₀)) := by
    rw [mul_pow, chord_sq_sphere ha hv_sph, dot_symm_X (x i₀) (x v)]; ring
  have h1_d : 1 - dot (x v) (x i₀) = (1 - dot (x v) (x i₀) ^ 2) / (1 + dot (x v) (x i₀)) := by
    field_simp [(by linarith only [hpos] : 1 + dot (x v) (x i₀) ≠ 0)]; ring
  have h1_sq : 1 - dot (x v) (x i₀) ^ 2 < (R / H n) ^ 2 := by
    have hd_le1 : dot (x v) (x i₀) ^ 2 ≤ 1 := by
      nlinarith only [htan_sq, sq_nonneg (dot (x v) e1), sq_nonneg (dot (x v) e2)]
    rw [div_lt_iff₀ (sq_pos_of_pos hpos)] at hfrac
    nlinarith only [hfrac, hd_le1]
  have hden_lo : 1.99 < 1 + dot (x v) (x i₀) := by
    have h1 : (0.99 : ℝ) ^ 2 < 1 / (1 + (1 / 30 : ℝ) ^ 2) := by norm_num
    have h2 : 1 / (1 + (1 / 30 : ℝ) ^ 2) ≤ 1 / (1 + (R / H n) ^ 2) :=
      one_div_le_one_div_of_le (by positivity)
        (by nlinarith only [hRH, div_nonneg (by linarith only [hR_lo] : 0 ≤ R) hHp.le])
    nlinarith only [h1, h2, hdot_lo, hpos]
  have hch_bd : (H n * chord (x i₀) (x v)) ^ 2 ≤ (1.006 * R) ^ 2 := by
    rw [hch_sq, h1_d]
    have h1 : (1 - dot (x v) (x i₀) ^ 2) / (1 + dot (x v) (x i₀)) ≤ (R / H n) ^ 2 / 1.99 :=
      calc _ ≤ (R / H n) ^ 2 / (1 + dot (x v) (x i₀)) :=
            div_le_div_of_nonneg_right h1_sq.le (by linarith only [hpos])
        _ ≤ (R / H n) ^ 2 / 1.99 :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hden_lo.le
    calc 2 * H n ^ 2 * ((1 - dot (x v) (x i₀) ^ 2) / (1 + dot (x v) (x i₀)))
        ≤ 2 * H n ^ 2 * ((R / H n) ^ 2 / 1.99) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 / 1.99) * R ^ 2 := by field_simp [hHp.ne']
      _ ≤ (1.006 * R) ^ 2 := by nlinarith only [sq_nonneg R]
  nlinarith only [hch_bd, hHp, chord_nonneg (x i₀) (x v), hR_lo]

private lemma cone_sum_ab {d0 d1 : ℂ} {α β : ℝ} {p : ℂ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hrep : p = (α : ℂ) * d0 + (β : ℂ) * d1)
    (hn0 : 0.98 ≤ ‖d0‖) (hn1 : 0.98 ≤ ‖d1‖) (hdt : 0.42 < dt2 d0 d1) :
    0.68 * (α + β) ^ 2 ≤ ‖p‖ ^ 2 := by
  have hsq_p : ‖p‖ ^ 2 = α ^ 2 * ‖d0‖ ^ 2 + β ^ 2 * ‖d1‖ ^ 2 + 2 * α * β * dt2 d0 d1 := by
    have := congrArg (fun z : ℂ => ‖z‖ ^ 2) hrep
    rw [norm_add_sq_2d] at this
    have ha1 : ‖(α : ℂ) * d0‖ ^ 2 = α ^ 2 * ‖d0‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα, mul_pow]
    have hb1 : ‖(β : ℂ) * d1‖ ^ 2 = β ^ 2 * ‖d1‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ, mul_pow]
    have hd1 : dt2 ((α : ℂ) * d0) ((β : ℂ) * d1) = α * β * dt2 d0 d1 := by
      unfold dt2; simp [Complex.mul_re, Complex.mul_im]; ring
    linarith only [this, ha1, hb1, hd1]
  have h1 : α ^ 2 * (0.98 : ℝ) ^ 2 ≤ α ^ 2 * ‖d0‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hn0 2) (sq_nonneg α)
  have h2 : β ^ 2 * (0.98 : ℝ) ^ 2 ≤ β ^ 2 * ‖d1‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hn1 2) (sq_nonneg β)
  have h3 : (2 * α * β) * 0.42 ≤ 2 * α * β * dt2 d0 d1 :=
    mul_le_mul_of_nonneg_left hdt.le (by positivity)
  nlinarith only [hsq_p, h1, h2, h3, sq_nonneg (α - β)]

private lemma small_adj_i0_aux {n : ℕ} {x : Fin n → X} {q Q R : ℝ} {i₀ v : Fin n}
    {e1 e2 : X} {G : X → ℂ} {w : ZMod 6 → Fin n}
    (hx : net q Q n x) (_hQ0 : 0 ≤ Q) (hQ : Q < H n) (hHp : 0 < H n) (hR_lo : 2 ≤ R)
    (he1 : sphere e1) (he2 : sphere e2) (h12 : dot e1 e2 = 0) (h1a : dot e1 (x i₀) = 0) (h2a : dot e2 (x i₀) = 0)
    (hG_def : ∀ y, G y = ⟨H n * (dot y e1 / dot y (x i₀)), H n * (dot y e2 / dot y (x i₀))⟩)
    (hG_i0 : G (x i₀) = 0)
    (hgood : ∀ u u' : Fin n, edge x u u' → H n * chord (x i₀) (x u) ≤ (1.01 : ℝ) * R + 4 → ¬ badEdge x u u')
    (hew : ∀ t, edge x i₀ (w t))
    (hfw : ∀ t, face x i₀ (w t) (w (t + 1)) ∧ 0 < D (x i₀) (x (w t)) (x (w (t + 1))))
    (hpw : ∀ t, 0 < dot (x (w t)) (x i₀))
    (hdn : ∀ t, 0.98 ≤ ‖G (x (w t)) - G (x i₀)‖ ∧ ‖G (x (w t)) - G (x i₀)‖ ≤ 1.02)
    (htr : ∀ t, 0.42 < dt2 (G (x (w t)) - G (x i₀)) (G (x (w (t + 1))) - G (x i₀)) ∧
      dt2 (G (x (w t)) - G (x i₀)) (G (x (w (t + 1))) - G (x i₀)) < 0.60 ∧
      0.76 < cr2 (G (x (w t)) - G (x i₀)) (G (x (w (t + 1))) - G (x i₀)) ∧
      cr2 (G (x (w t)) - G (x i₀)) (G (x (w (t + 1))) - G (x i₀)) < 1.05)
    (hsk : ∀ t, 0.60 < cr2 (G (x (w t)) - G (x i₀)) (G (x (w (t + 2))) - G (x i₀)))
    (hpos_v : 0 < dot (x v) (x i₀)) (hne : v ≠ i₀) (hbig : ‖G (x v)‖ < 0.70) :
    edge x i₀ v := by
  have hd_eq : ∀ t, G (x (w t)) - G (x i₀) = G (x (w t)) := fun t => by rw [hG_i0, sub_zero]
  obtain ⟨t, α, β, hα, hβ, hrep⟩ := six_sector_cover (fun t => G (x (w t)))
    (fun t => by rw [← hd_eq t, ← hd_eq (t + 1)]; linarith only [(htr t).2.2.1])
    (fun t => by rw [← hd_eq t, ← hd_eq (t + 2)]; linarith only [hsk t]) (G (x v))
  have hsum_ab : 0.68 * (α + β) ^ 2 ≤ ‖G (x v)‖ ^ 2 :=
    cone_sum_ab hα hβ hrep (by rw [← hd_eq t]; exact (hdn t).1)
      (by rw [← hd_eq (t + 1)]; exact (hdn (t + 1)).1)
      (by rw [← hd_eq t, ← hd_eq (t + 1)]; exact (htr t).1)
  have hlt1 : α + β < 1 := by
    have hsq : ‖G (x v)‖ ^ 2 < 0.70 ^ 2 := pow_lt_pow_left₀ hbig (norm_nonneg _) (by decide)
    have h0 : (0.70 : ℝ) ^ 2 < 0.68 * 1 ^ 2 := by norm_num
    nlinarith only [hsum_ab, hsq, h0, hα, hβ]
  by_cases hvw : v = w t ∨ v = w (t + 1)
  · rcases hvw with rfl | rfl
    · exact hew t
    · exact hew (t + 1)
  · exfalso
    obtain ⟨z, r, hz, hzi, hza, hzb, hzl, _, hrb, _⟩ := (hfw t).1.radius_bound hx
    have hγ : 0 < 1 - α - β := by linarith only [hlt1]
    let c0 := (1 - α - β) * dot (x v) (x i₀)
    let c1 := α * dot (x v) (x i₀) / dot (x (w t)) (x i₀)
    let c2 := β * dot (x v) (x i₀) / dot (x (w (t + 1))) (x i₀)
    have hp1 : 0 < dot (x (w t)) (x i₀) := hpw t
    have hp2 : 0 < dot (x (w (t + 1))) (x i₀) := hpw (t + 1)
    have hcomb : x v = c0 • x i₀ + c1 • x (w t) + c2 • x (w (t + 1)) := by
      let w0 := x v - (c0 • x i₀ + c1 • x (w t) + c2 • x (w (t + 1)))
      have h0_eq : dot w0 (x i₀) = 0 := by
        have hsub : dot w0 (x i₀) =
            dot (x v) (x i₀) - (c0 * dot (x i₀) (x i₀) + c1 * dot (x (w t)) (x i₀) + c2 * dot (x (w (t + 1))) (x i₀)) := by
          simp only [w0, dot, Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hsub, show dot (x i₀) (x i₀) = 1 from hx.1.1 i₀]
        dsimp only [c0, c1, c2]; field_simp [hp1.ne', hp2.ne']; ring
      rw [hG_def (x v), hG_def (x (w t)), hG_def (x (w (t + 1)))] at hrep
      have hre := congrArg Complex.re hrep
      have him := congrArg Complex.im hrep
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hre him
      have h1_eq : dot w0 e1 = 0 := by
        have ho : dot (x i₀) e1 = 0 := by rw [dot_symm_X]; exact h1a
        have hsub : dot w0 e1 = dot (x v) e1 - (c0 * dot (x i₀) e1 + c1 * dot (x (w t)) e1 + c2 * dot (x (w (t + 1))) e1) := by
          simp only [w0, dot, Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hsub, ho]; dsimp only [c1, c2]
        have hcancel := mul_left_cancel₀ hHp.ne' (show H n * (dot (x v) e1 / dot (x v) (x i₀)) =
          H n * (α * (dot (x (w t)) e1 / dot (x (w t)) (x i₀)) + β * (dot (x (w (t + 1))) e1 / dot (x (w (t + 1))) (x i₀))) by
          linarith only [hre])
        field_simp [hpos_v.ne', hp1.ne', hp2.ne'] at hcancel ⊢; linarith only [hcancel]
      have h2_eq : dot w0 e2 = 0 := by
        have ho : dot (x i₀) e2 = 0 := by rw [dot_symm_X]; exact h2a
        have hsub : dot w0 e2 = dot (x v) e2 - (c0 * dot (x i₀) e2 + c1 * dot (x (w t)) e2 + c2 * dot (x (w (t + 1))) e2) := by
          simp only [w0, dot, Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hsub, ho]; dsimp only [c1, c2]
        have hcancel := mul_left_cancel₀ hHp.ne' (show H n * (dot (x v) e2 / dot (x v) (x i₀)) =
          H n * (α * (dot (x (w t)) e2 / dot (x (w t)) (x i₀)) + β * (dot (x (w (t + 1))) e2 / dot (x (w (t + 1))) (x i₀))) by
          linarith only [him])
        field_simp [hpos_v.ne', hp1.ne', hp2.ne'] at hcancel ⊢; linarith only [hcancel]
      have hw0 : dot w0 w0 = 0 := by
        rw [← parseval_frame (hx.1.1 i₀) he1 he2 h12 h1a h2a (u := w0), h1_eq, h2_eq, h0_eq]; ring
      exact sub_eq_zero.mp (by
        have h0s : w0 0 ^ 2 + w0 1 ^ 2 + w0 2 ^ 2 = 0 := by
          simp only [dot, Fin.sum_univ_three] at hw0; linarith only [hw0]
        have h00 : w0 0 = 0 := by nlinarith only [h0s, sq_nonneg (w0 0), sq_nonneg (w0 1), sq_nonneg (w0 2)]
        have h01 : w0 1 = 0 := by nlinarith only [h0s, sq_nonneg (w0 0), sq_nonneg (w0 1), sq_nonneg (w0 2)]
        have h02 : w0 2 = 0 := by nlinarith only [h0s, sq_nonneg (w0 0), sq_nonneg (w0 1), sq_nonneg (w0 2)]
        ext l; fin_cases l
        · exact h00
        · exact h01
        · exact h02)
    have hc0 : 0 < c0 := mul_pos hγ hpos_v
    have hc1 : 0 ≤ c1 := div_nonneg (mul_nonneg hα hpos_v.le) hp1.le
    have hc2 : 0 ≤ c2 := div_nonneg (mul_nonneg hβ hpos_v.le) hp2.le
    have hne_c12 : 0 < c1 + c2 := by
      by_contra h0; push Not at h0
      have h10 : c1 = 0 := by linarith only [hc1, hc2, h0]
      have h20 : c2 = 0 := by linarith only [hc1, hc2, h0]
      rw [h10, h20] at hcomb; simp only [zero_smul, add_zero] at hcomb
      have hc01 : c0 = 1 := by
        have := congrArg (fun y => dot y y) hcomb
        rw [show dot (x v) (x v) = 1 from hx.1.1 v] at this
        have hi := hx.1.1 i₀; simp only [sphere, dot, Fin.sum_univ_three] at hi
        simp only [dot, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul] at this
        have hsq : c0 ^ 2 = 1 := by
          have : c0 ^ 2 * (x i₀ 0 * x i₀ 0 + x i₀ 1 * x i₀ 1 + x i₀ 2 * x i₀ 2) = 1 := by
            linarith only [this]
          rw [hi, mul_one] at this; exact this
        nlinarith only [hsq, hc0]
      rw [hc01, one_smul] at hcomb; exact hne (hx.1.2 hcomb)
    have hsum_gt : 1 < c0 + c1 + c2 := by
      let S := c0 + c1 + c2
      have hS_pos : 0 < S := by linarith only [hc0, hc1, hc2]
      have hlt_dot : ∀ s : ZMod 6, dot (x (w s)) (x i₀) < 1 := fun s => by
        have hsq := chord_sq_sphere (hx.1.1 i₀) (hx.1.1 (w s))
        have hnb := hgood i₀ (w s) (hew s) (by simp [chord]; linarith only [hR_lo])
        have hl : |edgeLen x i₀ (w s) - 1| ≤ 1 / 100 := not_lt.mp fun hlt => hnb ⟨hew s, hlt⟩
        have hp : 0 < chord (x i₀) (x (w s)) := by dsimp [edgeLen] at hl; nlinarith only [(abs_le.mp hl).1, hHp]
        rw [dot_symm_X (x i₀) (x (w s))] at hsq
        nlinarith only [hsq, hp]
      have hdab : dot (x (w t)) (x (w (t + 1))) ≤ 1 := by
        have hsq := chord_sq_sphere (hx.1.1 (w t)) (hx.1.1 (w (t + 1)))
        nlinarith only [hsq, sq_nonneg (chord (x (w t)) (x (w (t + 1))))]
      have hdot_eq : dot (x v) (x v) =
          c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + 2 * c0 * c1 * dot (x (w t)) (x i₀) +
            2 * c0 * c2 * dot (x (w (t + 1))) (x i₀) + 2 * c1 * c2 * dot (x (w t)) (x (w (t + 1))) := by
        have hi0 : dot (x i₀) (x i₀) = 1 := hx.1.1 i₀
        have hi1 : dot (x (w t)) (x (w t)) = 1 := hx.1.1 (w t)
        have hi2 : dot (x (w (t + 1))) (x (w (t + 1))) = 1 := hx.1.1 (w (t + 1))
        conv_lhs => rw [hcomb]
        simp only [dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi0 hi1 hi2 ⊢
        linear_combination c0 ^ 2 * hi0 + c1 ^ 2 * hi1 + c2 ^ 2 * hi2
      have ht12 : 2 * c1 * c2 * dot (x (w t)) (x (w (t + 1))) ≤ 2 * c1 * c2 :=
        mul_le_of_le_one_right (by positivity) hdab
      have ht0 : 2 * c0 * c1 * dot (x (w t)) (x i₀) + 2 * c0 * c2 * dot (x (w (t + 1))) (x i₀) <
          2 * c0 * c1 + 2 * c0 * c2 := by
        rcases lt_or_eq_of_le hc1 with h1p | h1z
        · linarith only [mul_lt_mul_of_pos_left (hlt_dot t) (show 0 < 2 * c0 * c1 by positivity),
            mul_le_mul_of_nonneg_left (hlt_dot (t + 1)).le (show 0 ≤ 2 * c0 * c2 by positivity)]
        · have h2p : 0 < c2 := by linarith only [h1z, hne_c12]
          linarith only [mul_le_mul_of_nonneg_left (hlt_dot t).le (show 0 ≤ 2 * c0 * c1 by positivity),
            mul_lt_mul_of_pos_left (hlt_dot (t + 1)) (show 0 < 2 * c0 * c2 by positivity)]
      have hS2 : 1 < S ^ 2 := by
        rw [show dot (x v) (x v) = 1 from hx.1.1 v] at hdot_eq
        nlinarith only [hdot_eq, ht12, ht0]
      nlinarith only [hS2, hS_pos]
    have hdot_z : dot z (x v) = (c0 + c1 + c2) * r := by
      conv_lhs => rw [hcomb]
      simp only [dot, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hzi hza hzb ⊢
      linear_combination c0 * hzi + c1 * hza + c2 * hzb
    have hr_pos : 0 < r := by
      obtain ⟨l, hl⟩ := hx.2.2 z hz
      have hlt1 : chord z (x l) < 1 := by nlinarith only [hl, hQ, hHp]
      have hsq := chord_sq_sphere hz (hx.1.1 l)
      have hpos_d : 0 < dot z (x l) := by nlinarith only [hsq, hlt1, chord_nonneg z (x l)]
      linarith only [hpos_d, hzl l]
    exact (show r < dot z (x v) by rw [hdot_z]; nlinarith only [hsum_gt, hr_pos]).not_ge (hzl v)

private lemma in_nonempty_big {p : ℂ} {dv : ZMod 6 → ℂ}
    (hbig : 0.70 ≤ ‖p‖)
    (hdn : ∀ t, 0.98 ≤ ‖dv t‖ ∧ ‖dv t‖ ≤ 1.02)
    (htr : ∀ t, 0.42 < dt2 (dv t) (dv (t + 1)) ∧ dt2 (dv t) (dv (t + 1)) < 0.60 ∧
      0.76 < cr2 (dv t) (dv (t + 1)) ∧ cr2 (dv t) (dv (t + 1)) < 1.05)
    (hsk : ∀ t, 0.60 < cr2 (dv t) (dv (t + 2))) :
    ∃ t : ZMod 6, ‖p + dv t‖ < ‖p‖ := by
  obtain ⟨t, α, β, hα, hβ, hrep⟩ := six_sector_cover dv
    (fun t => by linarith only [(htr t).2.2.1])
    (fun t => by linarith only [hsk t]) (-p)
  have hsum_ab : 0.68 * (α + β) ^ 2 ≤ ‖p‖ ^ 2 := by
    have := cone_sum_ab hα hβ hrep (hdn t).1 (hdn (t + 1)).1 (htr t).1
    rwa [norm_neg] at this
  have hsum_le : α + β ≤ ‖p‖ / 0.82 := by
    have : (0.82 * (α + β)) ^ 2 ≤ ‖p‖ ^ 2 := by nlinarith only [hsum_ab, sq_nonneg (α + β)]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 0.82)]
    nlinarith only [this, hα, hβ, norm_nonneg p]
  have hdot_p : ‖p‖ ^ 2 = α * dt2 (-p) (dv t) + β * dt2 (-p) (dv (t + 1)) := by
    have h1 : dt2 (-p) ((α : ℂ) * dv t + (β : ℂ) * dv (t + 1)) = ‖p‖ ^ 2 := by
      rw [← hrep, dt2_self, norm_neg]
    rw [dt2_add_right, dt2_smul_right, dt2_smul_right] at h1
    linarith only [h1]
  have hmax : 0.82 * ‖p‖ ≤ dt2 (-p) (dv t) ∨ 0.82 * ‖p‖ ≤ dt2 (-p) (dv (t + 1)) := by
    by_contra hlt; push Not at hlt
    have hpos_ab : 0 < α + β := by
      by_contra hle; push Not at hle
      have ha0 : α = 0 := by linarith only [hα, hβ, hle]
      have hb0 : β = 0 := by linarith only [hα, hβ, hle]
      rw [ha0, hb0] at hrep; simp only [Complex.ofReal_zero, zero_mul, add_zero] at hrep
      have : ‖p‖ = 0 := by rw [← norm_neg, hrep, norm_zero]
      linarith only [hbig, this]
    have h1 : ‖p‖ ^ 2 < (α + β) * (0.82 * ‖p‖) := by
      have ha := mul_le_mul_of_nonneg_left hlt.1.le hα
      have hb := mul_le_mul_of_nonneg_left hlt.2.le hβ
      rcases lt_or_eq_of_le hα with hap | haz
      · linarith only [hdot_p, mul_lt_mul_of_pos_left hlt.1 hap, hb]
      · have hbp : 0 < β := by linarith only [haz, hpos_ab]
        linarith only [hdot_p, ha, mul_lt_mul_of_pos_left hlt.2 hbp]
    have h2 : (α + β) * (0.82 * ‖p‖) ≤ ‖p‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hsum_le (by positivity : 0 ≤ 0.82 * ‖p‖)
      calc _ ≤ ‖p‖ / 0.82 * (0.82 * ‖p‖) := this
        _ = ‖p‖ ^ 2 := by ring
    linarith only [h1, h2]
  have hcheck : ∀ s : ZMod 6, 0.82 * ‖p‖ ≤ dt2 (-p) (dv s) → ‖p + dv s‖ < ‖p‖ := fun s hs => by
    have hns := norm_add_sq_2d p (dv s)
    have hneg : dt2 p (dv s) = -dt2 (-p) (dv s) := by unfold dt2; simp; ring
    have hds : ‖dv s‖ ^ 2 ≤ 1.02 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hdn s).2 2
    have hlt_sq : ‖p + dv s‖ ^ 2 < ‖p‖ ^ 2 := by nlinarith only [hns, hneg, hs, hds, hbig]
    nlinarith only [hlt_sq, norm_nonneg (p + dv s), norm_nonneg p]
  rcases hmax with h | h
  · exact ⟨t, hcheck t h⟩
  · exact ⟨t + 1, hcheck (t + 1) h⟩

private lemma in_contig_gnom {p : ℂ} {dv : ZMod 6 → ℂ}
    (hdn : ∀ t, 0.98 ≤ ‖dv t‖ ∧ ‖dv t‖ ≤ 1.02)
    (htr : ∀ t, 0.42 < dt2 (dv t) (dv (t + 1)) ∧ dt2 (dv t) (dv (t + 1)) < 0.60 ∧
      0.76 < cr2 (dv t) (dv (t + 1)) ∧ cr2 (dv t) (dv (t + 1)) < 1.05)
    (hsk : ∀ t, 0.60 < cr2 (dv t) (dv (t + 2)))
    (t1 t2 : ZMod 6) (ht1 : ‖p + dv t1‖ < ‖p‖) (ht2 : ‖p + dv t2‖ < ‖p‖) :
    (∀ k : ℕ, k ≤ (t2 - t1).val → ‖p + dv (t1 + k)‖ < ‖p‖) ∨
    (∀ k : ℕ, k ≤ (t1 - t2).val → ‖p + dv (t2 + k)‖ < ‖p‖) := by
  let P : ZMod 6 → Prop := fun t => ‖p + dv t‖ < ‖p‖
  have hP_iff : ∀ t, P t ↔ 2 * dt2 p (dv t) + ‖dv t‖ ^ 2 < 0 := fun t => by
    have hns := norm_add_sq_2d p (dv t)
    constructor
    · intro h; have : ‖p + dv t‖ ^ 2 < ‖p‖ ^ 2 := pow_lt_pow_left₀ h (norm_nonneg _) (by decide); linarith only [hns, this]
    · intro h; nlinarith only [hns, h, norm_nonneg (p + dv t), norm_nonneg p]
  have hlin_of : ∀ (a b c : ℂ),
      cr2 a c * (2 * dt2 p b) = cr2 a b * (2 * dt2 p c) + cr2 b c * (2 * dt2 p a) := fun a b c => by
    have hdt := congrArg (fun z : ℂ => dt2 (2 * p) z) (cr2_cramer a b c)
    unfold dt2 at hdt ⊢
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, add_zero] at hdt
    linarith only [hdt]
  have hstep_pos : ∀ (a b c : ℂ),
      2 * dt2 p a + ‖a‖ ^ 2 < 0 → 2 * dt2 p c + ‖c‖ ^ 2 < 0 →
      0.76 < cr2 a b → 0.60 < cr2 b c → 0 < cr2 a c →
      0.98 ≤ ‖a‖ → ‖b‖ ≤ 1.02 → 0.98 ≤ ‖c‖ → ‖a‖ ≤ 1.02 → ‖c‖ ≤ 1.02 →
      2 * dt2 p b + ‖b‖ ^ 2 < 0 :=
    fun a b c ha hc hα hβ hγ hna hnb hnc hna2 hnc2 => by
      have hlin := hlin_of a b c
      have hγ_le : cr2 a c ≤ 1.02 ^ 2 := by
        have hl := lagrange_2d a c
        nlinarith only [hl, pow_le_pow_left₀ (norm_nonneg _) hna2 2,
          pow_le_pow_left₀ (norm_nonneg _) hnc2 2, hγ, sq_nonneg (dt2 a c)]
      have hn0 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.98) hna 2
      have hn1 := pow_le_pow_left₀ (norm_nonneg _) hnb 2
      have hn2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.98) hnc 2
      have hmul : cr2 a c * (2 * dt2 p b + ‖b‖ ^ 2) < 0 := by
        nlinarith only [hlin, ha, hc, hα, hβ, hγ, hγ_le, hn0, hn1, hn2]
      exact (mul_neg_iff.mp hmul).resolve_right (fun ⟨hn, _⟩ => hn.not_gt hγ) |>.2
  have hgap2 : ∀ t : ZMod 6, P t → P (t + 2) → P (t + 1) := fun t h0 h2 => by
    rw [hP_iff] at h0 h2 ⊢
    exact hstep_pos (dv t) (dv (t + 1)) (dv (t + 2)) h0 h2 (htr t).2.2.1
      (by have := (htr (t + 1)).2.2.1; rw [show t + 1 + 1 = t + 2 by ring] at this; linarith only [this])
      (by linarith only [hsk t]) (hdn t).1 (hdn (t + 1)).2 (hdn (t + 2)).1 (hdn t).2 (hdn (t + 2)).2
  have hgap3 : ∀ t : ZMod 6, P t → P (t + 3) → P (t + 1) ∨ P (t + 4) := fun t h0 h3 => by
    rw [hP_iff] at h0 h3
    have hsk1 : 0.60 < cr2 (dv (t + 1)) (dv (t + 3)) := by
      have := hsk (t + 1); rw [show t + 1 + 2 = t + 3 by ring] at this; exact this
    have hsk4 : 0.60 < cr2 (dv (t + 4)) (dv t) := by
      have := hsk (t + 4); rw [show t + 4 + 2 = t by rw [add_assoc]; change t + (6 : ZMod 6) = t; rw [show (6 : ZMod 6) = 0 by decide, add_zero]] at this; exact this
    by_cases hγ : 0 < cr2 (dv t) (dv (t + 3))
    · left; rw [hP_iff]
      exact hstep_pos (dv t) (dv (t + 1)) (dv (t + 3)) h0 h3 (htr t).2.2.1 hsk1 hγ
        (hdn t).1 (hdn (t + 1)).2 (hdn (t + 3)).1 (hdn t).2 (hdn (t + 3)).2
    · by_cases hγ' : cr2 (dv t) (dv (t + 3)) < 0
      · right; rw [hP_iff]
        have hpos : 0 < cr2 (dv (t + 3)) (dv t) := by rw [cr2_anticomm]; linarith only [hγ']
        have hα : 0.76 < cr2 (dv (t + 3)) (dv (t + 4)) := by
          have := (htr (t + 3)).2.2.1; rw [show t + 3 + 1 = t + 4 by ring] at this; exact this
        exact hstep_pos (dv (t + 3)) (dv (t + 4)) (dv t) h3 h0 hα hsk4 hpos
          (hdn (t + 3)).1 (hdn (t + 4)).2 (hdn t).1 (hdn (t + 3)).2 (hdn t).2
      · exfalso
        have heq0 : cr2 (dv t) (dv (t + 3)) = 0 := le_antisymm (not_lt.mp hγ) (not_lt.mp hγ')
        have hlin := hlin_of (dv t) (dv (t + 1)) (dv (t + 3))
        rw [heq0, zero_mul] at hlin
        have hn0 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.98) (hdn t).1 2
        have hn3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.98) (hdn (t + 3)).1 2
        nlinarith only [hlin, h0, h3, (htr t).2.2.1, hsk1, hn0, hn3]
  have hcase : ∀ d : ℕ, d = (t2 - t1).val →
      (∀ k : ℕ, k ≤ d → P (t1 + k)) ∨ (∀ k : ℕ, k ≤ (t1 - t2).val → P (t2 + k)) := by
    intro d hd
    have hfin : d < 6 := hd ▸ ZMod.val_lt _
    have hsub : t2 - t1 = (d : ZMod 6) := by rw [hd]; exact (ZMod.natCast_zmod_val (t2 - t1)).symm
    interval_cases d
    · left; intro k hk; have hk0 : k = 0 := by omega
      subst hk0; simpa using ht1
    · left; intro k hk
      have he : t1 + 1 = t2 := by have : t2 - t1 = 1 := hsub; linear_combination -this
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · simpa using ht1
      · simpa [he] using ht2
    · left; intro k hk
      have he : t1 + 2 = t2 := by have : t2 - t1 = 2 := hsub; linear_combination -this
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · simpa using ht1
      · exact hgap2 t1 ht1 (by rw [he]; exact ht2)
      · simpa [he] using ht2
    · have he : t1 + 3 = t2 := by have : t2 - t1 = 3 := hsub; linear_combination -this
      have hd' : (t1 - t2).val = 3 := by
        have : t1 - t2 = 3 := by rw [← he, show t1 - (t1 + 3) = (-3 : ZMod 6) by ring]; decide
        rw [this]; decide
      rcases hgap3 t1 ht1 (by rw [he]; exact ht2) with h1 | h4'
      · left; intro k hk
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
        · simpa using ht1
        · simpa using h1
        · have := hgap2 (t1 + 1) h1 (by rw [show t1 + 1 + 2 = t2 by rw [← he]; ring]; exact ht2)
          simpa [show t1 + 1 + 1 = t1 + (2 : ℕ) by ring] using this
        · simpa [he] using ht2
      · right; rw [hd']; intro k hk
        have h4'' : P (t2 + 1) := by simpa [show t2 + 1 = t1 + 4 by rw [← he]; ring] using h4'
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
        · simpa using ht2
        · simpa using h4''
        · have := hgap2 (t2 + 1) h4'' (by rw [show t2 + 1 + 2 = t1 by rw [← he, add_assoc, add_assoc]; change t1 + (6 : ZMod 6) = t1; rw [show (6 : ZMod 6) = 0 by decide, add_zero]]; exact ht1)
          simpa [show t2 + 1 + 1 = t2 + (2 : ℕ) by ring] using this
        · have : t2 + (3 : ℕ) = t1 := by rw [← he, add_assoc]; change t1 + (6 : ZMod 6) = t1; rw [show (6 : ZMod 6) = 0 by decide, add_zero]
          rw [this]; exact ht1
    · right
      have he : t2 + 2 = t1 := by have : t2 - t1 = 4 := hsub; rw [show (2 : ZMod 6) = -4 by decide]; linear_combination this
      have hd' : (t1 - t2).val = 2 := by
        have : t1 - t2 = 2 := by rw [← he]; ring
        rw [this]; decide
      rw [hd']; intro k hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · simpa using ht2
      · exact hgap2 t2 ht2 (by rw [he]; exact ht1)
      · simpa [he] using ht1
    · right
      have he : t2 + 1 = t1 := by have : t2 - t1 = 5 := hsub; rw [show (1 : ZMod 6) = -5 by decide]; linear_combination this
      have hd' : (t1 - t2).val = 1 := by
        have : t1 - t2 = 1 := by rw [← he]; ring
        rw [this]; decide
      rw [hd']; intro k hk
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · simpa using ht2
      · simpa [he] using ht1
  exact hcase _ rfl

private lemma same_layer_big_in {p : ℂ} {dv : ZMod 6 → ℂ} {tv : ZMod 6}
    (hbig : 0.70 ≤ ‖p‖) (heq_norm : ‖p + dv tv‖ = ‖p‖)
    (hdn : ∀ t, 0.98 ≤ ‖dv t‖ ∧ ‖dv t‖ ≤ 1.02)
    (htr : ∀ t, 0.42 < dt2 (dv t) (dv (t + 1)) ∧ dt2 (dv t) (dv (t + 1)) < 0.60 ∧
      0.76 < cr2 (dv t) (dv (t + 1)) ∧ cr2 (dv t) (dv (t + 1)) < 1.05) :
    ∃ t : ZMod 6, (t = tv - 1 ∨ t = tv + 1) ∧ ‖p + dv t‖ < ‖p‖ := by
  let d0 := dv tv; let d1 := dv (tv + 1); let dm := dv (tv - 1)
  have hp_dot : 2 * dt2 p d0 + ‖d0‖ ^ 2 = 0 := by
    have hns := norm_add_sq_2d p d0; rw [heq_norm] at hns; linarith only [hns]
  have hd_sym : 0.98 ≤ ‖d0‖ := (hdn tv).1
  have h0_sq : 0 < ‖d0‖ ^ 2 := sq_pos_of_pos (lt_of_lt_of_le (by norm_num) hd_sym)
  have h2d_decomp : ∀ q1 : ℂ, ‖d0‖ ^ 2 * dt2 p q1 = dt2 p d0 * dt2 d0 q1 + cr2 d0 p * cr2 d0 q1 := fun q1 => by
    rw [← dt2_self d0]; unfold dt2 cr2; ring
  have hcr_sq : (0.47 * ‖d0‖ ^ 2) ^ 2 ≤ cr2 d0 p ^ 2 := by
    have hl := lagrange_2d d0 p
    have hdt_eq : dt2 d0 p = -‖d0‖ ^ 2 / 2 := by rw [dt2_comm]; linarith only [hp_dot]
    have h1 : ‖d0‖ ^ 2 ≤ 1.02 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hdn tv).2 2
    have h2 : 0.70 ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hbig 2
    rw [hdt_eq] at hl
    have : ‖d0‖ ^ 2 * (‖p‖ ^ 2 - ‖d0‖ ^ 2 / 4) = cr2 d0 p ^ 2 := by linarith only [hl]
    rw [← this]; nlinarith only [h1, h2, h0_sq]
  have hα1 : 0.76 < cr2 d0 d1 := (htr tv).2.2.1
  have hα2 : 0.76 < cr2 dm d0 := by
    have := (htr (tv - 1)).2.2.1; rw [show tv - 1 + 1 = tv by ring] at this; exact this
  by_cases hsign : 0 ≤ cr2 d0 p
  · have hcr_ge : 0.47 * ‖d0‖ ^ 2 ≤ cr2 d0 p := by nlinarith only [hcr_sq, hsign, sq_nonneg ‖d0‖]
    have hdt0m : 0.42 < dt2 d0 dm := by
      rw [dt2_comm]; have := (htr (tv - 1)).1; rw [show tv - 1 + 1 = tv by ring] at this; exact this
    have hcr0m : cr2 d0 dm < -0.76 := by rw [cr2_anticomm]; linarith only [hα2]
    have hnm_sq : ‖dm‖ ^ 2 ≤ 1.02 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hdn (tv - 1)).2 2
    have hlt : ‖d0‖ ^ 2 * (2 * dt2 p dm + ‖dm‖ ^ 2) < 0 := by
      nlinarith only [h2d_decomp dm, hp_dot, hdt0m, hcr0m, hcr_ge, hnm_sq, h0_sq]
    have hres := (mul_neg_iff.mp hlt).resolve_right (fun ⟨hn, _⟩ => hn.not_gt h0_sq) |>.2
    refine ⟨tv - 1, Or.inl rfl, ?_⟩
    have hns := norm_add_sq_2d p dm
    nlinarith only [hns, hres, norm_nonneg (p + dm), norm_nonneg p]
  · push Not at hsign
    have hcr_le : cr2 d0 p ≤ -0.47 * ‖d0‖ ^ 2 := by nlinarith only [hcr_sq, hsign, sq_nonneg ‖d0‖]
    have hdt01 : 0.42 < dt2 d0 d1 := (htr tv).1
    have hn1_sq : ‖d1‖ ^ 2 ≤ 1.02 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hdn (tv + 1)).2 2
    have hlt : ‖d0‖ ^ 2 * (2 * dt2 p d1 + ‖d1‖ ^ 2) < 0 := by
      nlinarith only [h2d_decomp d1, hp_dot, hdt01, hα1, hcr_le, hn1_sq, h0_sq]
    have hres := (mul_neg_iff.mp hlt).resolve_right (fun ⟨hn, _⟩ => hn.not_gt h0_sq) |>.2
    refine ⟨tv + 1, Or.inr rfl, ?_⟩
    have hns := norm_add_sq_2d p d1
    nlinarith only [hns, hres, norm_nonneg (p + d1), norm_nonneg p]

private lemma six_cycle_adj_of_dist {g : ZMod 6 → ℂ} {tu tv0 : ZMod 6}
    (hne : tu ≠ tv0) (hguv : ‖g tv0 - g tu‖ ≤ 1.02)
    (hdn0 : ∀ t, 0.98 ≤ ‖g t‖ ∧ ‖g t‖ ≤ 1.02)
    (htr0 : ∀ t, 0.42 < dt2 (g t) (g (t + 1)) ∧ dt2 (g t) (g (t + 1)) < 0.60 ∧
      0.76 < cr2 (g t) (g (t + 1)) ∧ cr2 (g t) (g (t + 1)) < 1.05)
    (hsk0 : ∀ t, 0.60 < cr2 (g t) (g (t + 2))) :
    tv0 = tu + 1 ∨ tu = tv0 + 1 := by
  have hdt_skip : ∀ s : ZMod 6, dt2 (g s) (g (s + 2)) < 0 := fun s => by
    have hns0 : 0 < ‖g (s + 1)‖ ^ 2 := sq_pos_of_pos (lt_of_lt_of_le (by norm_num) (hdn0 (s + 1)).1)
    have hid : ‖g (s + 1)‖ ^ 2 * dt2 (g s) (g (s + 2)) =
        dt2 (g s) (g (s + 1)) * dt2 (g (s + 1)) (g (s + 2)) -
        cr2 (g s) (g (s + 1)) * cr2 (g (s + 1)) (g (s + 2)) := by
      rw [← dt2_self (g (s + 1))]; unfold dt2 cr2; ring
    have h01 := htr0 s
    have h12' := htr0 (s + 1); rw [show s + 1 + 1 = s + 2 by ring] at h12'
    have hneg : ‖g (s + 1)‖ ^ 2 * dt2 (g s) (g (s + 2)) < 0 := by
      nlinarith only [hid, h01.1, h01.2.1, h01.2.2.1, h12'.1, h12'.2.1, h12'.2.2.1]
    exact (mul_neg_iff.mp hneg).resolve_right (fun ⟨hn, _⟩ => hn.not_gt hns0) |>.2
  have hdt_opp : ∀ s : ZMod 6, dt2 (g s) (g (s + 3)) < 0 := fun s => by
    have hns1 : 0 < ‖g (s + 1)‖ ^ 2 := sq_pos_of_pos (lt_of_lt_of_le (by norm_num) (hdn0 (s + 1)).1)
    have hid : ‖g (s + 1)‖ ^ 2 * dt2 (g s) (g (s + 3)) =
        dt2 (g s) (g (s + 1)) * dt2 (g (s + 1)) (g (s + 3)) -
        cr2 (g s) (g (s + 1)) * cr2 (g (s + 1)) (g (s + 3)) := by
      rw [← dt2_self (g (s + 1))]; unfold dt2 cr2; ring
    have h01 := htr0 s
    have hd13 : dt2 (g (s + 1)) (g (s + 3)) < 0 := by
      have := hdt_skip (s + 1); rw [show s + 1 + 2 = s + 3 by ring] at this; exact this
    have hc13 : 0.60 < cr2 (g (s + 1)) (g (s + 3)) := by
      have := hsk0 (s + 1); rw [show s + 1 + 2 = s + 3 by ring] at this; exact this
    have hneg : ‖g (s + 1)‖ ^ 2 * dt2 (g s) (g (s + 3)) < 0 := by
      nlinarith only [hid, h01.1, h01.2.2.1, hd13, hc13]
    exact (mul_neg_iff.mp hneg).resolve_right (fun ⟨hn, _⟩ => hn.not_gt hns1) |>.2
  have hfar_pair : ∀ s k : ZMod 6, dt2 (g s) (g k) < 0 → 1.02 < ‖g k - g s‖ := fun s k hlt => by
    have hns := norm_sub_sq_2d (g k) (g s)
    rw [dt2_comm] at hlt
    nlinarith only [hns, hlt, (hdn0 s).1, (hdn0 k).1, norm_nonneg (g k - g s)]
  have hd := (tv0 - tu).val_lt
  have hnz : (tv0 - tu).val ≠ 0 := fun h =>
    hne (sub_eq_zero.mp (ZMod.val_injective 6 (by simpa using h))).symm
  have heq_t : tv0 = tu + ((tv0 - tu).val : ZMod 6) := by simp
  rcases (by omega : (tv0 - tu).val = 1 ∨ (tv0 - tu).val = 2 ∨ (tv0 - tu).val = 3 ∨
      (tv0 - tu).val = 4 ∨ (tv0 - tu).val = 5) with h1 | h2 | h3 | h4' | h5
  · left; rw [heq_t, h1]; rfl
  · exfalso; rw [heq_t, h2] at hguv; linarith only [hguv, hfar_pair tu (tu + 2) (hdt_skip tu)]
  · exfalso; rw [heq_t, h3] at hguv; linarith only [hguv, hfar_pair tu (tu + 3) (hdt_opp tu)]
  · exfalso; rw [heq_t, h4', norm_sub_rev] at hguv
    have hlt := hdt_skip (tu + 4)
    rw [show tu + 4 + 2 = tu by rw [add_assoc]; change tu + (6 : ZMod 6) = tu; rw [show (6 : ZMod 6) = 0 by decide, add_zero]] at hlt
    linarith only [hguv, hfar_pair (tu + 4) tu hlt]
  · right; rw [heq_t, h5, add_assoc, show ((5 : ℕ) : ZMod 6) + 1 = 0 by decide, add_zero]

/-- Main unfolding existence theorem: every good root ball of radius `1.01 * R + 4`
    (with `1.01 * R + 4 ≤ H n / 30` and `1.06 * M < R`) admits a `LocalUnfold` with
    injective inverse branch `φ` on `hexBall M`. -/
theorem exists_local_unfold {n : ℕ} {x : Fin n → X} {q Q R : ℝ} {M : ℕ}
    (hx : net q Q n x) (hn : 3 ≤ n) (hQ0 : 0 ≤ Q) (hQ : Q < H n) (hH : 200 ≤ H n) (h4 : noFour x)
    (i₀ j₀ : Fin n) (he0 : edge x i₀ j₀)
    (hR_lo : 2 ≤ R) (hR_hi : (1.01 : ℝ) * R + 4 ≤ H n / 30)
    (hM_pos : 1 ≤ M) (hM : (1.06 : ℝ) * (M : ℝ) < R)
    (hgood : ∀ u v : Fin n, edge x u v → H n * chord (x i₀) (x u) ≤ (1.01 : ℝ) * R + 4 → ¬ badEdge x u v) :
    ∃ U : LocalUnfold x i₀ j₀ M, U.R = R / 1.01 := by
  have hHp : 0 < H n := by linarith only [hH]
  have hH10 : 10 ≤ H n := by linarith only [hH]
  have hRH : R / H n ≤ 1 / 30 := by rw [div_le_iff₀ hHp]; linarith only [hR_hi, hR_lo]
  have hi0_ch : H n * chord (x i₀) (x i₀) ≤ (1.01 : ℝ) * R + 2 := by simp [chord]; linarith only [hR_lo]
  obtain ⟨e1, e2, he1, he2, h12, h1a, h2a, hD⟩ := exists_orth_frame (x i₀) (hx.1.1 i₀)
  let G : X → ℂ := fun y => ⟨H n * (dot y e1 / dot y (x i₀)), H n * (dot y e2 / dot y (x i₀))⟩
  have hG_i0 : G (x i₀) = 0 := by
    have h1 : dot (x i₀) e1 = 0 := by rw [dot_symm_X]; exact h1a
    have h2 : dot (x i₀) e2 = 0 := by rw [dot_symm_X]; exact h2a
    apply Complex.ext <;> simp [G, h1, h2]
  let Vin : Fin n → Prop := fun v => 0 < dot (x v) (x i₀) ∧ ‖G (x v)‖ < R
  have hVin_chord : ∀ v, Vin v → H n * chord (x i₀) (x v) ≤ 1.006 * R := fun v ⟨hpos, hlt⟩ =>
    gnom_vin_chord (hx.1.1 i₀) he1 he2 h12 h1a h2a (hx.1.1 v) hHp hR_lo hRH hpos hlt
  have hVin_le_R2 : ∀ v, Vin v → H n * chord (x i₀) (x v) ≤ (1.01 : ℝ) * R + 2 := fun v hv => by
    linarith only [hVin_chord v hv, hR_lo]
  have hdeg6 : ∀ v, H n * chord (x i₀) (x v) ≤ (1.01 : ℝ) * R + 2 →
      (Finset.univ.filter (edge x v)).card = 6 := fun v hv => by
    refine good_vertex_deg_six hx hn hQ hH10 h4 v fun j k hf => ?_
    have he_vj := hf.edge hx hQ h4
    have he_vk := hf.swap.edge hx hQ h4
    have he_jk := hf.cycle.edge hx hQ h4
    have hnb_vj := hgood v j he_vj (by linarith only [hv])
    have hnb_vk := hgood v k he_vk (by linarith only [hv])
    have hlj : edgeLen x v j ≤ 1 + 1 / 100 := by
      have h : |edgeLen x v j - 1| ≤ 1 / 100 := not_lt.mp fun hlt => hnb_vj ⟨he_vj, hlt⟩
      linarith only [(abs_le.mp h).2]
    have hj_ch : H n * chord (x i₀) (x j) ≤ (1.01 : ℝ) * R + 4 := by
      have := mul_le_mul_of_nonneg_left (chord_triangle (x i₀) (x v) (x j)) hHp.le
      dsimp only [edgeLen] at hlj; linarith only [this, hv, hlj]
    exact ⟨hnb_vj, hnb_vk, hgood j k he_jk hj_ch⟩
  have hedge_G : ∀ u v, H n * chord (x i₀) (x u) ≤ (1.01 : ℝ) * R + 2 → edge x u v →
      0 < dot (x u) (x i₀) ∧ 0 < dot (x v) (x i₀) ∧
      0.98 ≤ ‖G (x v) - G (x u)‖ ∧ ‖G (x v) - G (x u)‖ ≤ 1.02 := fun u v hu he => by
    have hnb := hgood u v he (by linarith only [hu])
    have hl : |edgeLen x u v - 1| ≤ 1 / 100 := not_lt.mp fun hlt => hnb ⟨he, hlt⟩
    have hlo : 0.99 ≤ H n * chord (x u) (x v) := by dsimp [edgeLen] at hl; linarith only [(abs_le.mp hl).1]
    have hhi : H n * chord (x u) (x v) ≤ 1.01 := by dsimp [edgeLen] at hl; linarith only [(abs_le.mp hl).2]
    have hv_ch : H n * chord (x i₀) (x v) ≤ (1.01 : ℝ) * R + 3.01 := by
      have := mul_le_mul_of_nonneg_left (chord_triangle (x i₀) (x u) (x v)) hHp.le
      linarith only [this, hu, hhi]
    obtain ⟨hpu, hpv, hg_lo, hg_hi⟩ := gnom_dist_bounds (hx.1.1 i₀) he1 he2 h12 h1a h2a hHp
      (hx.1.1 u) (hx.1.1 v) (by linarith only [hu, hR_hi]) (by linarith only [hv_ch, hR_hi])
    change 0.995 * _ ≤ ‖G (x u) - G (x v)‖ at hg_lo
    change ‖G (x u) - G (x v)‖ ≤ 1.005 * _ at hg_hi
    rw [norm_sub_rev] at hg_lo hg_hi
    exact ⟨hpu, hpv, by linarith only [hg_lo, hlo], by linarith only [hg_hi, hhi]⟩
  have hcyc_gnom : ∀ v, H n * chord (x i₀) (x v) ≤ (1.01 : ℝ) * R + 2 →
      ∀ w : ZMod 6 → Fin n,
        (∀ t, edge x v (w t)) →
        (∀ t, face x v (w t) (w (t + 1)) ∧ 0 < D (x v) (x (w t)) (x (w (t + 1)))) →
        let dv : ZMod 6 → ℂ := fun t => G (x (w t)) - G (x v)
        (∀ t, 0.98 ≤ ‖dv t‖ ∧ ‖dv t‖ ≤ 1.02) ∧
        (∀ t, 0.42 < dt2 (dv t) (dv (t + 1)) ∧ dt2 (dv t) (dv (t + 1)) < 0.60 ∧
          0.76 < cr2 (dv t) (dv (t + 1)) ∧ cr2 (dv t) (dv (t + 1)) < 1.05) ∧
        (∀ t, 0.60 < cr2 (dv t) (dv (t + 2))) := fun v hv w hew hfw => by
    have hbd := fun t => hedge_G v (w t) hv (hew t)
    have hwt_ch : ∀ t, H n * chord (x i₀) (x (w t)) ≤ (1.01 : ℝ) * R + 3.01 := fun t => by
      have hnb := hgood v (w t) (hew t) (by linarith only [hv])
      have hl : |edgeLen x v (w t) - 1| ≤ 1 / 100 := not_lt.mp fun hlt => hnb ⟨hew t, hlt⟩
      have hhi : H n * chord (x v) (x (w t)) ≤ 1.01 := by dsimp [edgeLen] at hl; linarith only [(abs_le.mp hl).2]
      have := mul_le_mul_of_nonneg_left (chord_triangle (x i₀) (x v) (x (w t))) hHp.le
      linarith only [this, hv, hhi]
    have htri : ∀ t, 0.42 < dt2 (G (x (w t)) - G (x v)) (G (x (w (t + 1))) - G (x v)) ∧
        dt2 (G (x (w t)) - G (x v)) (G (x (w (t + 1))) - G (x v)) < 0.60 ∧
        0.76 < cr2 (G (x (w t)) - G (x v)) (G (x (w (t + 1))) - G (x v)) ∧
        cr2 (G (x (w t)) - G (x v)) (G (x (w (t + 1))) - G (x v)) < 1.05 := fun t => by
      have he_12 := (hfw t).1.cycle.edge hx hQ h4
      have hnb_12 := hgood (w t) (w (t + 1)) he_12 (by linarith only [hwt_ch t])
      have hl_12 : |edgeLen x (w t) (w (t + 1)) - 1| ≤ 1 / 100 :=
        not_lt.mp fun hlt => hnb_12 ⟨he_12, hlt⟩
      obtain ⟨_, _, hg12_lo, hg12_hi⟩ := gnom_dist_bounds (hx.1.1 i₀) he1 he2 h12 h1a h2a hHp
        (hx.1.1 (w t)) (hx.1.1 (w (t + 1))) (by linarith only [hwt_ch t, hR_hi]) (by linarith only [hwt_ch (t + 1), hR_hi])
      change 0.995 * _ ≤ ‖G (x (w t)) - G (x (w (t + 1)))‖ at hg12_lo
      change ‖G (x (w t)) - G (x (w (t + 1)))‖ ≤ 1.005 * _ at hg12_hi
      have hcr_pos : 0 < cr2 (G (x (w t)) - G (x v)) (G (x (w (t + 1))) - G (x v)) :=
        (gnom_det_eq_pos hHp hD (hbd t).1 (hbd t).2.1 (hbd (t + 1)).2.1).mp (hfw t).2
      have hsub_eq : (G (x (w t)) - G (x v)) - (G (x (w (t + 1))) - G (x v)) = G (x (w t)) - G (x (w (t + 1))) := by ring
      have h12lo : 0.99 ≤ H n * chord (x (w t)) (x (w (t + 1))) := by dsimp [edgeLen] at hl_12; linarith only [(abs_le.mp hl_12).1]
      have h12hi : H n * chord (x (w t)) (x (w (t + 1))) ≤ 1.01 := by dsimp [edgeLen] at hl_12; linarith only [(abs_le.mp hl_12).2]
      exact gnom_tri_bounds (hbd t).2.2.1 (hbd t).2.2.2 (hbd (t + 1)).2.2.1 (hbd (t + 1)).2.2.2
        (by rw [hsub_eq]; linarith only [hg12_lo, h12lo]) (by rw [hsub_eq]; linarith only [hg12_hi, h12hi]) hcr_pos
    refine ⟨fun t => (hbd t).2.2, htri, fun t => ?_⟩
    have hid := cr2_mul_norm_sq (G (x (w t)) - G (x v)) (G (x (w (t + 1))) - G (x v)) (G (x (w (t + 2))) - G (x v))
    have ht0 := htri t
    have ht1 := htri (t + 1); rw [show t + 1 + 1 = t + 2 by ring] at ht1
    have hns1 := pow_le_pow_left₀ (norm_nonneg _) (hbd (t + 1)).2.2.2 2
    nlinarith only [hid, ht0.1, ht0.2.2.1, ht1.1, ht1.2.2.1, hns1]
  have hsmall_adj_i0 : ∀ v, Vin v → v ≠ i₀ → ‖G (x v)‖ < 0.70 → edge x i₀ v := fun v hvv hne hbig => by
    obtain ⟨w, hew, _, hfw, _⟩ := star_cycle_of_deg6 hx hQ h4 i₀ (hdeg6 i₀ hi0_ch)
    obtain ⟨hdn, htr, hsk⟩ := hcyc_gnom i₀ hi0_ch w hew hfw
    exact small_adj_i0_aux hx hQ0 hQ hHp hR_lo he1 he2 h12 h1a h2a (fun _ => rfl) hG_i0 hgood
      hew hfw (fun t => (hedge_G i₀ (w t) hi0_ch (hew t)).2.1) hdn htr hsk hvv.1 hne hbig
  have hG_pos_of_ne : ∀ u, Vin u → u ≠ i₀ → 0 < ‖G (x u)‖ := fun u hu hne => by
    have hne_ch := chord_pos_of_ne (fun h => hne (hx.1.2 h))
    rw [chord_symm] at hne_ch
    obtain ⟨_, _, hgl, _⟩ := gnom_dist_bounds (hx.1.1 i₀) he1 he2 h12 h1a h2a hHp
      (hx.1.1 i₀) (hx.1.1 u) (by linarith only [hi0_ch, hR_hi]) (by linarith only [hVin_le_R2 u hu, hR_hi])
    change 0.995 * _ ≤ ‖G (x i₀) - G (x u)‖ at hgl
    rw [hG_i0, zero_sub, norm_neg] at hgl
    have hprod : 0 < H n * chord (x i₀) (x u) := mul_pos hHp hne_ch
    linarith only [hgl, hprod]
  have hIN_nonempty : ∀ v, Vin v → v ≠ i₀ → ∃ u, edge x v u ∧ ‖G (x u)‖ < ‖G (x v)‖ := fun v hvv hne => by
    by_cases hbig : 0.70 ≤ ‖G (x v)‖
    · have hv_ch := hVin_le_R2 v hvv
      obtain ⟨w, hew, _, hfw, _⟩ := star_cycle_of_deg6 hx hQ h4 v (hdeg6 v hv_ch)
      obtain ⟨hdn, htr, hsk⟩ := hcyc_gnom v hv_ch w hew hfw
      obtain ⟨t, ht⟩ := in_nonempty_big (p := G (x v)) hbig hdn htr hsk
      exact ⟨w t, hew t, by simpa using ht⟩
    · push Not at hbig
      exact ⟨i₀, (hsmall_adj_i0 v hvv hne hbig).symm, by rw [hG_i0, norm_zero]; exact hG_pos_of_ne v hvv hne⟩
  have hIN_contig : ∀ v, Vin v → ∀ w : ZMod 6 → Fin n,
      (∀ t, edge x v (w t)) →
      (∀ t, face x v (w t) (w (t + 1)) ∧ 0 < D (x v) (x (w t)) (x (w (t + 1)))) →
      ∀ t1 t2 : ZMod 6, ‖G (x (w t1))‖ < ‖G (x v)‖ → ‖G (x (w t2))‖ < ‖G (x v)‖ →
        (∀ k : ℕ, k ≤ (t2 - t1).val → ‖G (x (w (t1 + k)))‖ < ‖G (x v)‖) ∨
        (∀ k : ℕ, k ≤ (t1 - t2).val → ‖G (x (w (t2 + k)))‖ < ‖G (x v)‖) := fun v hvv w hew hfw t1 t2 ht1 ht2 => by
    obtain ⟨hdn, htr, hsk⟩ := hcyc_gnom v (hVin_le_R2 v hvv) w hew hfw
    simpa using in_contig_gnom (p := G (x v)) hdn htr hsk t1 t2 (by simpa using ht1) (by simpa using ht2)
  -- Radial-sweep induction on rank = #{u ∈ Vin | ‖G u‖ < ‖G v‖}
  let Vset : Finset (Fin n) := Finset.univ.filter Vin
  let rk : Fin n → ℕ := fun v => (Vset.filter (fun u => ‖G (x u)‖ < ‖G (x v)‖)).card
  have hrk_i0 : rk i₀ = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun u _ => by
      rw [hG_i0, norm_zero]; exact not_lt.mpr (norm_nonneg _))
  have hrk_lt : ∀ u v, Vin u → Vin v → ‖G (x u)‖ < ‖G (x v)‖ → rk u < rk v := fun u v hu hv hlt =>
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun w hw => by simp only [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, lt_trans hw.2 hlt⟩,
       fun heq => by
         have hm : u ∈ Vset.filter (fun w => ‖G (x w)‖ < ‖G (x v)‖) :=
           Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, hlt⟩
         rw [← heq] at hm; exact (Finset.mem_filter.mp hm).2.false⟩)
  have hbuild : ∀ m : ℕ, ∃ (uf : Fin n → ℤ × ℤ) (rf : Fin n → Fin n → ℤ × ℤ),
      uf i₀ = (0, 0) ∧ rf i₀ j₀ = (1, 0) ∧
      (∀ v, Vin v → rk v ≤ m →
        (∀ j, edge x v j → rf v j ∈ U6) ∧
        (∀ j k, face x v j k → 0 < D (x v) (x j) (x k) → rf v k = mulZ (rf v j))) ∧
      (∀ u v, Vin u → Vin v → rk u ≤ m → rk v ≤ m → edge x u v →
        uf v = uf u + rf u v ∧ rf v u = -rf u v) := by
    intro m
    induction m with
    | zero =>
      obtain ⟨r0, hr0_j, hr0_m, hr0_rot⟩ :=
        star_align_of_deg6 hx hQ h4 i₀ j₀ (hdeg6 i₀ hi0_ch) he0 (by simp [U6] : ((1, 0) : ℤ × ℤ) ∈ U6)
      have hrk0 : ∀ v, Vin v → rk v ≤ 0 → v = i₀ := fun v hvv hle => by
        by_contra hne
        obtain ⟨u, heu, hlt⟩ := hIN_nonempty v hvv hne
        have hu_vin : Vin u := ⟨(hedge_G v u (hVin_le_R2 v hvv) heu).2.1, lt_trans hlt hvv.2⟩
        have hmem : u ∈ Vset.filter (fun w => ‖G (x w)‖ < ‖G (x v)‖) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_vin⟩, hlt⟩
        have hpos_rk : 0 < rk v := Finset.card_pos.mpr ⟨u, hmem⟩
        omega
      refine ⟨fun _ => (0, 0), fun _ => r0, rfl, hr0_j, fun v hvv hle => ?_, fun u v hu hv hlu hlv he => ?_⟩
      · rw [hrk0 v hvv hle]; exact ⟨hr0_m, hr0_rot⟩
      · rw [hrk0 u hu hlu, hrk0 v hv hlv] at he; exact absurd rfl he.1
    | succ m ih =>
      obtain ⟨uf, rf, huf0, hrf0, hstar, hcompat⟩ := ih
      have hlayer : ∀ v, Vin v → rk v = m + 1 →
          ∃ (uv : ℤ × ℤ) (rv : Fin n → ℤ × ℤ),
            (∀ j, edge x v j → rv j ∈ U6) ∧
            (∀ j k, face x v j k → 0 < D (x v) (x j) (x k) → rv k = mulZ (rv j)) ∧
            (∀ u, Vin u → ‖G (x u)‖ < ‖G (x v)‖ → edge x u v →
              uv = uf u + rf u v ∧ rv u = -rf u v) := fun v hvv hrv => by
        have hne : v ≠ i₀ := fun h => by subst h; omega
        have hv_ch := hVin_le_R2 v hvv
        obtain ⟨w, hew, hsurj, hfw, _⟩ := star_cycle_of_deg6 hx hQ h4 v (hdeg6 v hv_ch)
        have hlt_rk : ∀ u, edge x v u → ‖G (x u)‖ < ‖G (x v)‖ → Vin u ∧ rk u ≤ m := fun u he hlt => by
          have huv : Vin u := ⟨(hedge_G v u hv_ch he).2.1, lt_trans hlt hvv.2⟩
          exact ⟨huv, by have := hrk_lt u v huv hvv hlt; omega⟩
        have hstep_adj : ∀ t : ZMod 6, ‖G (x (w t))‖ < ‖G (x v)‖ → ‖G (x (w (t + 1)))‖ < ‖G (x v)‖ →
            uf (w t) + rf (w t) v = uf (w (t + 1)) + rf (w (t + 1)) v := fun t ht0 ht1 => by
          obtain ⟨hv0, hr0⟩ := hlt_rk (w t) (hew t) ht0
          obtain ⟨hv1, hr1⟩ := hlt_rk (w (t + 1)) (hew (t + 1)) ht1
          have hp : 0 < D (x (w t)) (x (w (t + 1))) (x v) := by rw [← GeoCD.VertexStar.cyclic]; exact (hfw t).2
          have hc01 := hcompat (w t) (w (t + 1)) hv0 hv1 hr0 hr1 ((hfw t).1.cycle.edge hx hQ h4)
          exact face_compat_Z (hfw t).1.cycle hp (hstar _ hv0 hr0).2 (hstar _ hv1 hr1).2 hc01.1 hc01.2
        have hrev_pair : ∀ (t : ZMod 6) (rv : Fin n → ℤ × ℤ),
            (∀ j k, face x v j k → 0 < D (x v) (x j) (x k) → rv k = mulZ (rv j)) →
            ‖G (x (w t))‖ < ‖G (x v)‖ → ‖G (x (w (t + 1)))‖ < ‖G (x v)‖ →
            (rv (w t) = -rf (w t) v ↔ rv (w (t + 1)) = -rf (w (t + 1)) v) := fun t rv hrotv ht0 ht1 => by
          obtain ⟨hv0, hr0⟩ := hlt_rk (w t) (hew t) ht0
          obtain ⟨hv1, hr1⟩ := hlt_rk (w (t + 1)) (hew (t + 1)) ht1
          have hf := (hfw t).1
          have hc01 := hcompat (w t) (w (t + 1)) hv0 hv1 hr0 hr1 (hf.cycle.edge hx hQ h4)
          have h1 : rv (w (t + 1)) = mulZ (rv (w t)) := hrotv _ _ hf (hfw t).2
          have hpa : 0 < D (x (w t)) (x (w (t + 1))) (x v) := by rw [← GeoCD.VertexStar.cyclic]; exact (hfw t).2
          have h2 : rf (w t) v = mulZ (rf (w t) (w (t + 1))) := (hstar _ hv0 hr0).2 _ _ hf.cycle hpa
          have hpb : 0 < D (x (w (t + 1))) (x v) (x (w t)) := by
            rw [← GeoCD.VertexStar.cyclic, ← GeoCD.VertexStar.cyclic]; exact (hfw t).2
          have h3 : rf (w (t + 1)) (w t) = mulZ (rf (w (t + 1)) v) := (hstar _ hv1 hr1).2 _ _ hf.cycle.cycle hpb
          have h4' : rf (w (t + 1)) v = mulZ (rf (w t) v) := by
            rw [← mulZ_five_mulZ (rf (w (t + 1)) v), h3.symm.trans hc01.2, h2]
            apply Prod.ext <;> simp [Function.iterate_succ_apply, mulZ]
          constructor
          · intro hrt; rw [h1, hrt, h4', mulZ_neg]
          · intro hrt
            apply mulZ_iter_injective 1 (by decide)
            change mulZ (rv (w t)) = mulZ (-rf (w t) v)
            rw [← h1, hrt, h4', mulZ_neg]
        obtain ⟨u0, heu0, hlt0⟩ := hIN_nonempty v hvv hne
        obtain ⟨t0, ht0⟩ := hsurj u0 heu0; subst ht0
        obtain ⟨hv0, hr0⟩ := hlt_rk (w t0) (hew t0) hlt0
        have hmem_neg : -rf (w t0) v ∈ U6 := neg_mem_U6 ((hstar _ hv0 hr0).1 v (hew t0).symm)
        obtain ⟨rv, hrv_t0, hrv_m, hrv_rot⟩ :=
          star_align_of_deg6 hx hQ h4 v (w t0) (hdeg6 v hv_ch) (hew t0) hmem_neg
        refine ⟨uf (w t0) + rf (w t0) v, rv, hrv_m, hrv_rot, fun u _ hlt he => ?_⟩
        obtain ⟨t1, ht1⟩ := hsurj u he.symm; subst ht1
        have hwalk : ∀ (a : ZMod 6) (k : ℕ),
            (∀ j : ℕ, j ≤ k → ‖G (x (w (a + j)))‖ < ‖G (x v)‖) →
            uf (w (a + k)) + rf (w (a + k)) v = uf (w a) + rf (w a) v ∧
            (rv (w a) = -rf (w a) v ↔ rv (w (a + k)) = -rf (w (a + k)) v) := fun a k hks => by
          induction k with
          | zero => simp
          | succ k ihk =>
            obtain ⟨h1, h2⟩ := ihk fun j hj => hks j (Nat.le_succ_of_le hj)
            have hka : ‖G (x (w (a + k)))‖ < ‖G (x v)‖ := hks k (Nat.le_succ k)
            have hkb : ‖G (x (w (a + k + 1)))‖ < ‖G (x v)‖ := by simpa [add_assoc] using hks (k + 1) le_rfl
            have hs := hstep_adj (a + k) hka hkb
            have hrp := hrev_pair (a + k) rv hrv_rot hka hkb
            rw [show a + ↑(k + 1) = a + ↑k + 1 by push_cast; ring]
            exact ⟨by rw [← hs, h1], h2.trans hrp⟩
        rcases hIN_contig v hvv w hew hfw t0 t1 hlt0 hlt with hl | hr
        · obtain ⟨h1, h2⟩ := hwalk t0 (t1 - t0).val hl
          have heq : t0 + ((t1 - t0).val : ZMod 6) = t1 := by simp
          rw [heq] at h1 h2; exact ⟨h1.symm, h2.mp hrv_t0⟩
        · obtain ⟨h1, h2⟩ := hwalk t1 (t0 - t1).val hr
          have heq : t1 + ((t0 - t1).val : ZMod 6) = t0 := by simp
          rw [heq] at h1 h2; exact ⟨h1, h2.mpr hrv_t0⟩
      let uf' : Fin n → ℤ × ℤ := fun v =>
        if h : Vin v ∧ rk v = m + 1 then Classical.choose (hlayer v h.1 h.2) else uf v
      let rf' : Fin n → Fin n → ℤ × ℤ := fun v =>
        if h : Vin v ∧ rk v = m + 1 then
          Classical.choose (Classical.choose_spec (hlayer v h.1 h.2)) else rf v
      have hlayer_spec : ∀ v (hv : Vin v) (hr : rk v = m + 1),
          (∀ j, edge x v j → rf' v j ∈ U6) ∧
          (∀ j k, face x v j k → 0 < D (x v) (x j) (x k) → rf' v k = mulZ (rf' v j)) ∧
          (∀ u, Vin u → ‖G (x u)‖ < ‖G (x v)‖ → edge x u v →
            uf' v = uf u + rf u v ∧ rf' u v = rf u v ∧ rf' v u = -rf u v) := fun v hv hr => by
        have hspec := Classical.choose_spec (Classical.choose_spec (hlayer v hv hr))
        refine ⟨fun j hj => by dsimp only [rf']; rw [dite_eq_left ⟨hv, hr⟩]; exact hspec.1 j hj,
          fun j k hf hp => by dsimp only [rf']; rw [dite_eq_left ⟨hv, hr⟩]; exact hspec.2.1 j k hf hp,
          fun u hu hlt he => by
            have hne_rk : rk u ≠ m + 1 := by have := hrk_lt u v hu hv hlt; omega
            have ht := hspec.2.2 u hu hlt he
            exact ⟨by dsimp only [uf']; rw [dite_eq_left ⟨hv, hr⟩]; exact ht.1,
              by dsimp only [rf']; rw [dite_eq_right (fun h => hne_rk h.2)],
              by dsimp only [rf']; rw [dite_eq_left ⟨hv, hr⟩]; exact ht.2⟩⟩
      refine ⟨uf', rf', ?_, ?_, ?_, ?_⟩
      · dsimp only [uf']; rw [dite_eq_right (by omega)]; exact huf0
      · dsimp only [rf']; rw [dite_eq_right (by omega)]; exact hrf0
      · intro v hv hle
        by_cases heq : rk v = m + 1
        · exact ⟨(hlayer_spec v hv heq).1, (hlayer_spec v hv heq).2.1⟩
        · dsimp only [rf']; rw [dite_eq_right (fun h => heq h.2)]; exact hstar v hv (by omega)
      · intro u v hu hv hlu hlv he
        by_cases hu_new : rk u = m + 1 <;> by_cases hv_new : rk v = m + 1
        · have heq_norm : ‖G (x u)‖ = ‖G (x v)‖ := by
            rcases lt_trichotomy ‖G (x u)‖ ‖G (x v)‖ with hlt | heq | hgt
            · have := hrk_lt u v hu hv hlt; omega
            · exact heq
            · have := hrk_lt v u hv hu hgt; omega
          have hne_u : u ≠ i₀ := fun h => by subst h; omega
          have hu_ch := hVin_le_R2 u hu
          obtain ⟨w, hew, hsurj, hfw, _⟩ := star_cycle_of_deg6 hx hQ h4 u (hdeg6 u hu_ch)
          obtain ⟨tv, htv⟩ := hsurj v he
          have hex_c : ∃ t : ZMod 6, (t = tv - 1 ∨ t = tv + 1) ∧ ‖G (x (w t))‖ < ‖G (x u)‖ := by
            obtain ⟨hdn, htr, _⟩ := hcyc_gnom u hu_ch w hew hfw
            by_cases hbig_u : 0.70 ≤ ‖G (x u)‖
            · have heq_tv : ‖G (x u) + (G (x (w tv)) - G (x u))‖ = ‖G (x u)‖ := by
                rw [add_sub_cancel, htv, heq_norm]
              obtain ⟨t, ht1, ht2⟩ := same_layer_big_in (p := G (x u)) (dv := fun s => G (x (w s)) - G (x u))
                hbig_u heq_tv hdn htr
              exact ⟨t, ht1, by rwa [add_sub_cancel] at ht2⟩
            · push Not at hbig_u
              have hne_v : v ≠ i₀ := fun h => by
                subst h; rw [hG_i0, norm_zero] at heq_norm
                linarith only [heq_norm, hG_pos_of_ne u hu hne_u]
              have he_i0_u := hsmall_adj_i0 u hu hne_u hbig_u
              have he_i0_v := hsmall_adj_i0 v hv hne_v (by rwa [← heq_norm])
              obtain ⟨w0, hew0, hsurj0, hfw0, _⟩ := star_cycle_of_deg6 hx hQ h4 i₀ (hdeg6 i₀ hi0_ch)
              obtain ⟨hdn0, htr0, hsk0⟩ := hcyc_gnom i₀ hi0_ch w0 hew0 hfw0
              obtain ⟨tu, htu⟩ := hsurj0 u he_i0_u
              obtain ⟨tv0, htv0⟩ := hsurj0 v he_i0_v
              have hne_t : tu ≠ tv0 := fun h => he.1 (by rw [← htu, ← htv0, h])
              have hguv : ‖G (x (w0 tv0)) - G (x (w0 tu))‖ ≤ 1.02 := by
                rw [htu, htv0]; exact (hedge_G u v hu_ch he).2.2.2
              have hadj_uv := six_cycle_adj_of_dist (g := fun t => G (x (w0 t))) hne_t hguv
                (by simpa [hG_i0] using hdn0) (by simpa [hG_i0] using htr0) (by simpa [hG_i0] using hsk0)
              have hf_i0 : face x u v i₀ ∨ face x v u i₀ := by
                rcases hadj_uv with h | h
                · left; have := (hfw0 tu).1; rw [htu, ← h, htv0] at this; exact this.cycle
                · right; have := (hfw0 tv0).1; rw [htv0, ← h, htu] at this; exact this.cycle
              obtain ⟨a, b, _, _, _, hall⟩ := he.exactly_two hx hQ h4
              have hfa : face x u (w (tv - 1)) v := by
                have := (hfw (tv - 1)).1; rw [show tv - 1 + 1 = tv by ring, htv] at this; exact this
              have hfb : face x u v (w (tv + 1)) := by
                have := (hfw tv).1; rw [htv] at this; exact this
              have hne_pm : w (tv - 1) ≠ w (tv + 1) := fun h => by
                have hd1 := (hfw (tv - 1)).2; have hd2 := (hfw tv).2
                rw [show tv - 1 + 1 = tv by ring, htv] at hd1; rw [htv] at hd2
                rw [h, GeoCD.VertexStar.flip] at hd1; linarith only [hd1, hd2]
              have hmem_pm : ∀ c, face x u v c → c = w (tv - 1) ∨ c = w (tv + 1) := fun c hc => by
                rcases (hall (w (tv - 1))).mp hfa.swap with h1' | h1' <;>
                rcases (hall (w (tv + 1))).mp hfb with h2' | h2'
                · exact absurd (h1'.trans h2'.symm) hne_pm
                · exact ((hall c).mp hc).imp (fun hc' => hc'.trans h1'.symm) (fun hc' => hc'.trans h2'.symm)
                · exact (((hall c).mp hc).imp (fun hc' => hc'.trans h2'.symm) (fun hc' => hc'.trans h1'.symm)).symm
                · exact absurd (h1'.trans h2'.symm) hne_pm
              have hne_i : i₀ = w (tv - 1) ∨ i₀ = w (tv + 1) := by
                rcases hf_i0 with hf | hf
                · exact hmem_pm i₀ hf
                · exact hmem_pm i₀ hf.cycle.swap
              rcases hne_i with h | h
              · exact ⟨tv - 1, Or.inl rfl, by rw [← h, hG_i0, norm_zero]; exact hG_pos_of_ne u hu hne_u⟩
              · exact ⟨tv + 1, Or.inr rfl, by rw [← h, hG_i0, norm_zero]; exact hG_pos_of_ne u hu hne_u⟩
          obtain ⟨t, ht_eq, htc_lt⟩ := hex_c
          have hc_vin : Vin (w t) := ⟨(hedge_G u (w t) hu_ch (hew t)).2.1, lt_trans htc_lt hu.2⟩
          have hc_rk : rk (w t) ≤ m := by have := hrk_lt (w t) u hc_vin hu htc_lt; omega
          have hvc_lt : ‖G (x (w t))‖ < ‖G (x v)‖ := by rwa [← heq_norm]
          have hfc : face x (w t) u v ∧ 0 < D (x (w t)) (x u) (x v) ∨
              face x (w t) v u ∧ 0 < D (x (w t)) (x v) (x u) := by
            rcases ht_eq with rfl | rfl
            · right; have hf := hfw (tv - 1); rw [show tv - 1 + 1 = tv by ring, htv] at hf
              exact ⟨hf.1.cycle, by rw [← GeoCD.VertexStar.cyclic]; exact hf.2⟩
            · left; have hf := hfw tv; rw [htv] at hf
              exact ⟨hf.1.cycle.cycle, by rw [← GeoCD.VertexStar.cyclic, ← GeoCD.VertexStar.cyclic]; exact hf.2⟩
          have hsp_u := hlayer_spec u hu hu_new
          have hsp_v := hlayer_spec v hv hv_new
          rcases hfc with ⟨hf, hp⟩ | ⟨hf, hp⟩
          · have hsu := hsp_u.2.2 (w t) hc_vin htc_lt (hew t).symm
            have hsv := hsp_v.2.2 (w t) hc_vin hvc_lt (hf.swap.edge hx hQ h4)
            have hrot_c := (hstar (w t) hc_vin hc_rk).2 u v hf hp
            have hrot_u := hsp_u.2.1 v (w t) hf.cycle (by rw [← GeoCD.VertexStar.cyclic]; exact hp)
            have hrot_v := hsp_v.2.1 (w t) u hf.cycle.cycle (by rw [← GeoCD.VertexStar.cyclic, ← GeoCD.VertexStar.cyclic]; exact hp)
            have hru_v : rf' u v = mulZ (rf (w t) u) - rf (w t) u := by
              rw [← mulZ_five_mulZ (rf' u v), ← hrot_u, hsu.2.2]
              exact Prod.ext (by simp [Function.iterate_succ_apply, mulZ]; ring)
                (by simp [Function.iterate_succ_apply, mulZ])
            have hrv_u : rf' v u = -rf' u v := by
              rw [hrot_v, hsv.2.2, hrot_c, hru_v]
              exact Prod.ext (by simp [mulZ]) (by simp [mulZ])
            exact ⟨by rw [hsv.1, hsu.1, hru_v, hrot_c]; exact Prod.ext (by simp [mulZ]) (by simp [mulZ]), hrv_u⟩
          · have hsu := hsp_u.2.2 (w t) hc_vin htc_lt (hew t).symm
            have hsv := hsp_v.2.2 (w t) hc_vin hvc_lt (hf.edge hx hQ h4)
            have hrot_c := (hstar (w t) hc_vin hc_rk).2 v u hf hp
            have hrot_v := hsp_v.2.1 u (w t) hf.cycle (by rw [← GeoCD.VertexStar.cyclic]; exact hp)
            have hrot_u := hsp_u.2.1 (w t) v hf.cycle.cycle (by rw [← GeoCD.VertexStar.cyclic, ← GeoCD.VertexStar.cyclic]; exact hp)
            have hrv_u : rf' v u = mulZ (rf (w t) v) - rf (w t) v := by
              rw [← mulZ_five_mulZ (rf' v u), ← hrot_v, hsv.2.2]
              exact Prod.ext (by simp [Function.iterate_succ_apply, mulZ]; ring)
                (by simp [Function.iterate_succ_apply, mulZ])
            have hru_v : rf' u v = -rf' v u := by
              rw [hrot_u, hsu.2.2, hrot_c, hrv_u]
              exact Prod.ext (by simp [mulZ]) (by simp [mulZ])
            exact ⟨by rw [hsv.1, hsu.1, hru_v, hrv_u, hrot_c]; exact Prod.ext (by simp [mulZ]) (by simp [mulZ]),
              by rw [hru_v, neg_neg]⟩
        · have hlt : ‖G (x v)‖ < ‖G (x u)‖ := by
            rcases lt_trichotomy ‖G (x v)‖ ‖G (x u)‖ with hlt | heq | hgt
            · exact hlt
            · exfalso; have : rk v = rk u := by simp only [rk, heq]
              omega
            · exfalso; have := hrk_lt u v hu hv hgt; omega
          have hsp := (hlayer_spec u hu hu_new).2.2 v hv hlt he.symm
          have hufv : uf' v = uf v := by dsimp only [uf']; rw [dite_eq_right (fun h => hv_new h.2)]
          rw [hsp.1, hufv, hsp.2.1, hsp.2.2]; exact ⟨by ext <;> simp, by rw [neg_neg]⟩
        · have hlt : ‖G (x u)‖ < ‖G (x v)‖ := by
            rcases lt_trichotomy ‖G (x u)‖ ‖G (x v)‖ with hlt | heq | hgt
            · exact hlt
            · exfalso; have : rk u = rk v := by simp only [rk, heq]
              omega
            · exfalso; have := hrk_lt v u hv hu hgt; omega
          have hsp := (hlayer_spec v hv hv_new).2.2 u hu hlt he
          have hufu : uf' u = uf u := by dsimp only [uf']; rw [dite_eq_right (fun h => hu_new h.2)]
          rw [hsp.1, hufu, hsp.2.1, hsp.2.2]; exact ⟨rfl, rfl⟩
        · have hufu : uf' u = uf u := by dsimp only [uf']; rw [dite_eq_right (fun h => hu_new h.2)]
          have hufv : uf' v = uf v := by dsimp only [uf']; rw [dite_eq_right (fun h => hv_new h.2)]
          have hrfu : rf' u = rf u := by dsimp only [rf']; rw [dite_eq_right (fun h => hu_new h.2)]
          have hrfv : rf' v = rf v := by dsimp only [rf']; rw [dite_eq_right (fun h => hv_new h.2)]
          rw [hufu, hufv, hrfu, hrfv]; exact hcompat u v hu hv (by omega) (by omega) he
  obtain ⟨uf, rf, huf0, hrf0, hstar, hcompat⟩ := hbuild n
  have hrk_le : ∀ v, rk v ≤ n := fun v =>
    (Finset.card_le_card (Finset.filter_subset _ _)).trans
      ((Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp))
  have hex_nbr : ∀ a, Vin a → ∀ u ∈ U6, ∃ b, edge x a b ∧ rf a b = u := fun a ha u hu =>
    hex_nbr_of_star hx hQ h4 (hdeg6 a (hVin_le_R2 a ha)) (hstar a ha (hrk_le a)).1 (hstar a ha (hrk_le a)).2 hu
  have huniq_nbr : ∀ a b1 b2, Vin a → edge x a b1 → edge x a b2 → rf a b1 = rf a b2 → b1 = b2 :=
    fun a b1 b2 ha hb1 hb2 heq =>
      uniq_nbr_of_star hx hQ h4 (hdeg6 a (hVin_le_R2 a ha)) (hstar a ha (hrk_le a)).1 (hstar a ha (hrk_le a)).2 hb1 hb2 heq
  have hvin_of_R : ∀ a, H n * chord (x i₀) (x a) < R / 1.01 → Vin a := fun a ha => by
    have hR_pos : 0 < R := by linarith only [hR_lo]
    have hch_R : H n * chord (x i₀) (x a) ≤ H n / 30 := by
      have : R / 1.01 ≤ R := div_le_self hR_pos.le (by norm_num)
      nlinarith only [ha, this, hR_hi, hR_pos]
    obtain ⟨_, hpa, _, hg_hi⟩ := gnom_dist_bounds (hx.1.1 i₀) he1 he2 h12 h1a h2a hHp
      (hx.1.1 i₀) (hx.1.1 a) (by linarith only [hi0_ch, hR_hi]) hch_R
    change ‖G (x i₀) - G (x a)‖ ≤ 1.005 * _ at hg_hi
    rw [hG_i0, zero_sub, norm_neg] at hg_hi
    have h1 : 1.01 * (H n * chord (x i₀) (x a)) < R := by
      have := mul_lt_mul_of_pos_left ha (by norm_num : (0 : ℝ) < 1.01)
      field_simp at this ⊢; linarith only [this]
    have hnn : 0 ≤ H n * chord (x i₀) (x a) := mul_nonneg hHp.le (chord_nonneg _ _)
    exact ⟨hpa, by nlinarith only [hg_hi, h1, hnn]⟩
  -- Construct inverse branch φ on hexBall M by induction on k = 0..M
  have hphi_build : ∀ k : ℕ, k ≤ M →
      ∃ φ : ℤ × ℤ → Fin n,
        φ (0, 0) = i₀ ∧ (1 ≤ k → φ (1, 0) = j₀) ∧
        (∀ p, hexNorm p ≤ k → H n * chord (x i₀) (x (φ p)) ≤ 1.01 * (hexNorm p : ℝ)) ∧
        (∀ p, hexNorm p ≤ k → Vin (φ p)) ∧
        (∀ p, hexNorm p ≤ k → uf (φ p) = p) ∧
        (∀ p u, hexNorm p ≤ k → hexNorm (p + u) ≤ k → u ∈ U6 →
          edge x (φ p) (φ (p + u)) ∧ rf (φ p) (φ (p + u)) = u) := by
    intro k hkM
    induction k with
    | zero =>
      refine ⟨fun _ => i₀, rfl, fun h => by omega, ?_, ?_, ?_, ?_⟩
      · intro p _; simp only [chord, sub_self, sq, mul_zero, Finset.sum_const_zero, Real.sqrt_zero]; positivity
      · intro p _; exact ⟨by rw [show dot (x i₀) (x i₀) = 1 from hx.1.1 i₀]; norm_num, by rw [hG_i0, norm_zero]; linarith only [hR_lo]⟩
      · intro p hp; rw [hexNorm_zero_iff.mp (Nat.eq_zero_of_le_zero hp)]; exact huf0
      · intro p u hp hpu hu
        have hp0 := hexNorm_zero_iff.mp (Nat.eq_zero_of_le_zero hp)
        have hpu0 := hexNorm_zero_iff.mp (Nat.eq_zero_of_le_zero hpu)
        rw [hp0] at hpu0; change (0, 0) + u = (0, 0) at hpu0; simp at hpu0
        have := mem_U6_iff_hexNorm_one.mp hu; rw [hpu0] at this; simp [hexNorm] at this
    | succ k ih =>
      obtain ⟨φ, hφ0, hφ1, hφch, hφvin, hφuf, hφed⟩ := ih (Nat.le_of_succ_le hkM)
      have hnew_pt : ∀ p, hexNorm p = k + 1 →
          ∃ v : Fin n, Vin v ∧ H n * chord (x i₀) (x v) ≤ 1.01 * ((k + 1 : ℕ) : ℝ) ∧ uf v = p ∧
            (∀ u ∈ U6, hexNorm (p - u) = k → edge x (φ (p - u)) v ∧ rf (φ (p - u)) v = u) := fun p hp => by
        have hne0 : p ≠ (0, 0) := fun h => by rw [h] at hp; simp [hexNorm] at hp
        obtain ⟨u0, hu0, hpred0⟩ := hexNorm_exists_pred hne0
        have hq0 : hexNorm (p - u0) = k := by omega
        have hvin0 := hφvin (p - u0) hq0.le
        obtain ⟨v, hev, hrv⟩ := hex_nbr (φ (p - u0)) hvin0 u0 hu0
        have hch_v : H n * chord (x i₀) (x v) ≤ 1.01 * ((k + 1 : ℕ) : ℝ) := by
          have hqch := hφch (p - u0) hq0.le
          have hnb := hgood (φ (p - u0)) v hev (by
            have hk_le : (1.06 : ℝ) * (k : ℝ) < R := lt_of_le_of_lt (by gcongr; exact_mod_cast (by omega : k ≤ M)) hM
            rw [hq0] at hqch; linarith only [hqch, hk_le, hR_lo])
          have hl : |edgeLen x (φ (p - u0)) v - 1| ≤ 1 / 100 := not_lt.mp fun hlt => hnb ⟨hev, hlt⟩
          have hhi : H n * chord (x (φ (p - u0))) (x v) ≤ 1.01 := by dsimp [edgeLen] at hl; linarith only [(abs_le.mp hl).2]
          have htri := mul_le_mul_of_nonneg_left (chord_triangle (x i₀) (x (φ (p - u0))) (x v)) hHp.le
          rw [hq0] at hqch; push_cast; linarith only [htri, hqch, hhi]
        have hvin_v : Vin v := hvin_of_R v (by
          have hle : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
          have hk_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 1.01)]
          nlinarith only [hch_v, hle, hM, hk_nn])
        have huf_v : uf v = p := by
          have hc := (hcompat (φ (p - u0)) v hvin0 hvin_v (hrk_le _) (hrk_le _) hev).1
          rw [hc, hφuf (p - u0) hq0.le, hrv]; ext <;> simp
        refine ⟨v, hvin_v, hch_v, huf_v, fun u hu hq => ?_⟩
        by_cases heu : u = u0
        · subst heu; exact ⟨hev, hrv⟩
        · have hadj := hexNorm_two_preds_adj hu0 hu (Ne.symm heu) (by omega) (by omega)
          have hdiff_eq : (p - u) - (p - u0) = u0 - u := by ext <;> simp
          have hu_sub : u0 - u ∈ U6 := hdiff_eq ▸ hadj
          have h1 := hφed (p - u0) (u0 - u) hq0.le (by rw [← hdiff_eq, add_sub_cancel]; exact hq.le) hu_sub
          have hsum_pq : (p - u0) + (u0 - u) = p - u := by ext <;> simp
          rw [hsum_pq] at h1
          have hq_vin := hφvin (p - u) hq.le
          have hrev01 := (hcompat (φ (p - u0)) (φ (p - u)) hvin0 hq_vin (hrk_le _) (hrk_le _) h1.1).2
          rcases pred_unit_orient hu0 hu hu_sub with hcase | hcase
          · obtain ⟨w'', hfw'', hpw''⟩ := (h1.1.opposite hx hQ).2
            change D (x (φ (p - u0))) (x (φ (p - u))) (x w'') < 0 at hpw''
            have hrot_neg := (hstar _ hvin0 (hrk_le _)).2 w'' (φ (p - u)) hfw''.swap
              (by rw [GeoCD.VertexStar.flip]; linarith only [hpw''])
            have hmw'' : rf (φ (p - u0)) w'' = u0 := by
              apply mulZ_iter_injective 1 (by decide)
              change mulZ (rf (φ (p - u0)) w'') = mulZ u0
              rw [← hrot_neg, h1.2, hcase]
            have hweq := huniq_nbr (φ (p - u0)) w'' v hvin0 (hfw''.swap.edge hx hQ h4) hev (hmw''.trans hrv.symm)
            rw [hweq] at hfw'' hpw''
            have hpb : 0 < D (x (φ (p - u))) (x (φ (p - u0))) (x v) := by
              rw [GeoCD.VertexStar.flip, GeoCD.VertexStar.cyclic, GeoCD.VertexStar.cyclic]
              linarith only [hpw'']
            have hrot_q := (hstar _ hq_vin (hrk_le _)).2 (φ (p - u0)) v hfw''.swap.cycle.cycle hpb
            refine ⟨hfw''.cycle.edge hx hQ h4, ?_⟩
            rw [hrot_q, hrev01, h1.2, hcase]
            have hu_eq : u = u0 - mulZ u0 := by rw [← hcase]; ext <;> simp
            rw [hu_eq]; exact Prod.ext (by simp [mulZ]) (by simp [mulZ])
          · obtain ⟨w', hfw', hpw'⟩ := (h1.1.opposite hx hQ).1
            have hrw' : rf (φ (p - u0)) w' = u0 := by
              rw [(hstar _ hvin0 (hrk_le _)).2 _ _ hfw' hpw', h1.2, ← hcase]
            have hweq := huniq_nbr (φ (p - u0)) w' v hvin0 (hfw'.swap.edge hx hQ h4) hev (hrw'.trans hrv.symm)
            rw [hweq] at hfw' hpw'
            have hpb : 0 < D (x (φ (p - u))) (x v) (x (φ (p - u0))) := by
              rw [← GeoCD.VertexStar.cyclic]; exact hpw'
            have hrot_q := (hstar _ hq_vin (hrk_le _)).2 v (φ (p - u0)) hfw'.cycle hpb
            refine ⟨hfw'.cycle.edge hx hQ h4, ?_⟩
            rw [← mulZ_five_mulZ (rf (φ (p - u)) v), ← hrot_q, hrev01, h1.2]
            have hm5 : mulZ^[5] (-(u0 - u)) = mulZ (u0 - u) - (u0 - u) := by
              ext <;> simp [Function.iterate_succ_apply, mulZ] <;> ring
            rw [hm5, ← hcase]; ext <;> simp
      let φ' : ℤ × ℤ → Fin n := fun p =>
        if h : hexNorm p = k + 1 then Classical.choose (hnew_pt p h) else φ p
      have hφ'_old : ∀ p, hexNorm p ≤ k → φ' p = φ p := fun p hp => dite_eq_right (by omega)
      refine ⟨φ', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hφ'_old (0, 0) (by change 0 ≤ k; omega)]; exact hφ0
      · intro hk1
        by_cases hk0 : k = 0
        · subst hk0
          have h1n : hexNorm (1, 0) = 1 := by decide
          have h10 := (Classical.choose_spec (hnew_pt (1, 0) h1n)).2.2.2 (1, 0) (by simp [U6]) (by decide)
          have h10' : edge x i₀ (Classical.choose (hnew_pt (1, 0) h1n)) ∧
              rf i₀ (Classical.choose (hnew_pt (1, 0) h1n)) = (1, 0) := by
            have heq0 : φ ((1, 0) - (1, 0)) = i₀ := by
              calc φ ((1, 0) - (1, 0)) = φ (0, 0) := congrArg φ (by decide)
                _ = i₀ := hφ0
            rwa [heq0] at h10
          have hφ'1 : φ' (1, 0) = Classical.choose (hnew_pt (1, 0) h1n) := dite_eq_left h1n
          rw [hφ'1]
          exact huniq_nbr i₀ _ j₀ (hφ0 ▸ hφvin (0, 0) (by decide)) h10'.1 he0 (h10'.2.trans hrf0.symm)
        · rw [hφ'_old (1, 0) (by change 1 ≤ k; omega)]; exact hφ1 (by omega)
      · intro p hp
        by_cases heq : hexNorm p = k + 1
        · dsimp only [φ']; rw [dite_eq_left heq, heq]; exact (Classical.choose_spec (hnew_pt p heq)).2.1
        · rw [hφ'_old p (by omega)]; exact hφch p (by omega)
      · intro p hp
        by_cases heq : hexNorm p = k + 1
        · dsimp only [φ']; rw [dite_eq_left heq]; exact (Classical.choose_spec (hnew_pt p heq)).1
        · rw [hφ'_old p (by omega)]; exact hφvin p (by omega)
      · intro p hp
        by_cases heq : hexNorm p = k + 1
        · dsimp only [φ']; rw [dite_eq_left heq]; exact (Classical.choose_spec (hnew_pt p heq)).2.2.1
        · rw [hφ'_old p (by omega)]; exact hφuf p (by omega)
      · intro p u hp hpu hu
        by_cases hp_new : hexNorm p = k + 1 <;> by_cases hpu_new : hexNorm (p + u) = k + 1
        · obtain ⟨q, hqk, hpq, hpuq⟩ := hex_common_pred hp_new hpu_new hu
          have h1 := (Classical.choose_spec (hnew_pt p hp_new)).2.2.2 (p - q) hpq (by simpa [sub_sub_cancel] using hqk)
          have h2 := (Classical.choose_spec (hnew_pt (p + u) hpu_new)).2.2.2 ((p + u) - q) hpuq (by simpa [sub_sub_cancel] using hqk)
          rw [show φ' p = Classical.choose (hnew_pt p hp_new) from dite_eq_left hp_new,
              show φ' (p + u) = Classical.choose (hnew_pt (p + u) hpu_new) from dite_eq_left hpu_new]
          rw [sub_sub_cancel] at h1 h2
          have hq_vin := hφvin q hqk.le
          have hp_vin := (Classical.choose_spec (hnew_pt p hp_new)).1
          have hrev_qp := (hcompat (φ q) _ hq_vin hp_vin (hrk_le _) (hrk_le _) h1.1).2
          have hsub_ac : ((p + u) - q) - (p - q) = u := by ext <;> simp
          rcases tri_unit_orient hpq hpuq (hsub_ac.symm ▸ hu) with hd | hd
          · obtain ⟨w', hfw', hpw'⟩ := (h1.1.opposite hx hQ).1
            have hrw' := (hstar _ hq_vin (hrk_le _)).2 _ _ hfw' hpw'
            rw [h1.2, ← hd] at hrw'
            have heq := huniq_nbr (φ q) w' _ hq_vin (hfw'.swap.edge hx hQ h4) h2.1 (hrw'.trans h2.2.symm)
            rw [heq] at hfw' hpw'
            have hrot_p := (hstar _ hp_vin (hrk_le _)).2 _ (φ q) hfw'.cycle (by rw [← GeoCD.VertexStar.cyclic]; exact hpw')
            refine ⟨hfw'.cycle.edge hx hQ h4, ?_⟩
            rw [← mulZ_five_mulZ (rf _ _), ← hrot_p, hrev_qp, h1.2]
            have hm5 : mulZ^[5] (-(p - q)) = mulZ (p - q) - (p - q) := by
              ext <;> simp [Function.iterate_succ_apply, mulZ] <;> ring
            rw [hm5, ← hd, hsub_ac]
          · obtain ⟨w', hfw', hpw'⟩ := (h2.1.opposite hx hQ).1
            have hrw' := (hstar _ hq_vin (hrk_le _)).2 _ _ hfw' hpw'
            rw [h2.2, ← hd] at hrw'
            have heq := huniq_nbr (φ q) w' _ hq_vin (hfw'.swap.edge hx hQ h4) h1.1 (hrw'.trans h1.2.symm)
            rw [heq] at hfw' hpw'
            have hrot_p := (hstar _ hp_vin (hrk_le _)).2 (φ q) _ hfw'.cycle.cycle (by
              rw [← GeoCD.VertexStar.cyclic, ← GeoCD.VertexStar.cyclic]; exact hpw')
            refine ⟨hfw'.cycle.cycle.swap.edge hx hQ h4, ?_⟩
            rw [hrot_p, hrev_qp, h1.2, hd]
            have hmz2 : mulZ (-(mulZ (p + u - q))) = (p + u - q) - mulZ (p + u - q) := by
              ext <;> simp [mulZ] <;> ring
            rw [hmz2, ← hd, hsub_ac]
        · have htr1 : hexNorm p ≤ hexNorm (p + u) + 1 := by
            have := hexNorm_sub_le (p + u) u; rwa [add_sub_cancel_right, mem_U6_iff_hexNorm_one.mp hu] at this
          have hq : hexNorm (p - (-u)) = k := by rw [sub_neg_eq_add]; omega
          have h1 := (Classical.choose_spec (hnew_pt p hp_new)).2.2.2 (-u) (neg_mem_U6 hu) hq
          rw [sub_neg_eq_add] at h1
          rw [show φ' p = Classical.choose (hnew_pt p hp_new) from dite_eq_left hp_new, hφ'_old (p + u) (by omega)]
          have hrev := (hcompat (φ (p + u)) _ (hφvin (p + u) (by omega))
            (Classical.choose_spec (hnew_pt p hp_new)).1 (hrk_le _) (hrk_le _) h1.1).2
          exact ⟨h1.1.symm, by rw [hrev, h1.2, neg_neg]⟩
        · have htr2 : hexNorm (p + u) ≤ hexNorm p + 1 := by
            have := hexNorm_add_le p u; rwa [mem_U6_iff_hexNorm_one.mp hu] at this
          have h1 := (Classical.choose_spec (hnew_pt (p + u) hpu_new)).2.2.2 u hu
            (by simpa [add_sub_cancel_right] using (by omega : hexNorm p = k))
          rw [add_sub_cancel_right] at h1
          rw [hφ'_old p (by omega), show φ' (p + u) = Classical.choose (hnew_pt (p + u) hpu_new) from dite_eq_left hpu_new]
          exact h1
        · rw [hφ'_old p (by omega), hφ'_old (p + u) (by omega)]; exact hφed p u (by omega) (by omega) hu
  obtain ⟨φ, hφ0, hφ1, hφch, hφvin, hφuf, hφed⟩ := hphi_build M le_rfl
  refine ⟨⟨φ, uf, rf, R / 1.01, hφ0, hφ1 hM_pos,
    fun p hp => by
      have hch := hφch p hp; have hle : (hexNorm p : ℝ) ≤ (M : ℝ) := by exact_mod_cast hp
      have h1 : 1.01 * (H n * chord (x i₀) (x (φ p))) < R := by nlinarith only [hch, hle, hM]
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 1.01)]; linarith only [h1],
    hφuf,
    fun p q hp hq heq => by rw [← hφuf p hp, ← hφuf q hq, heq],
    fun p u hp hpu hu => (hφed p u hp hpu hu).1,
    fun p u hp hpu hu => (hφed p u hp hpu hu).2,
    fun p u hp hpu hpm hu => by
      have he1' := hφed p u hp hpu hu
      have he2' := hφed p (mulZ u) hp hpm (mulZ_mem_U6 hu)
      obtain ⟨w', hfw', hpw'⟩ := (he1'.1.opposite hx hQ).1
      have hrw' := (hstar _ (hφvin p hp) (hrk_le _)).2 _ _ hfw' hpw'
      rw [he1'.2] at hrw'
      have heq := huniq_nbr (φ p) w' (φ (p + mulZ u)) (hφvin p hp) (hfw'.swap.edge hx hQ h4) he2'.1 (hrw'.trans he2'.2.symm)
      rw [heq] at hfw' hpw'
      exact ⟨hfw', hpw'⟩,
    fun a b ha he => (hstar a (hvin_of_R a ha) (hrk_le a)).1 b he,
    fun a b c ha hf hp => (hstar a (hvin_of_R a ha) (hrk_le a)).2 b c hf hp,
    fun a b ha hb he => hcompat a b (hvin_of_R a ha) (hvin_of_R b hb) (hrk_le a) (hrk_le b) he⟩, rfl⟩

end GeoSmoothMellin
