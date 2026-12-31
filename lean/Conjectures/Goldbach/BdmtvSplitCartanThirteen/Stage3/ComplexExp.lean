import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexConnected
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexExpCore

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 3 (Complex Abel-Jacobi Exponential: Surjectivity, Bounded Cover & Canonical Package)

Completes `complexExp : (Fin 3 → ℂ) →+ Stage2.Pic0 ℂ` (re-exporting all definitions and theorems
from `Stage3/ComplexExpCore.lean`):
1. Degree-1 place surjectivity over `ℂ` (`placeDeg_eq_one_complex`, `exists_ptPlace_complex`)
   and effective degree-3 reduction `exists_three_jEmb_eq`.
2. Local cubic-pencil / chart neighborhood theorem `exists_local_exp_diff_nhds` around every
   `p ∈ qfSphere`, combining algebraic simple-zero derivatives, `holo_implicit_param`,
   and `Stage2.noncollinear_deg3_ne_zero`.
3. Global surjectivity and uniform bounded covering radius `complexExp_bounded_cover` via
   `qfSphere_clopen_invariant_eq_empty_or_univ` and `qfSphere_isCompact`.
4. Canonical packaged exports `canonCharts`, `canonAbelData`, `complexExp_canon`,
   `complexExp_canon_eq_divOfT`, `complexExp_canon_ajLoc`, `complexExp_canon_discrete_ker`,
   `complexExp_canon_bounded_cover`, and `complexExp_canon_surjective`.
-/

open Polynomial Set Filter Topology MeasureTheory
open scoped Classical Interval

namespace BdmtvSplitCartan13.Stage3

/-! ## 4. Surjectivity and Bounded Covering Radius (`complexExp_bounded_cover`) -/

/-- Every place of `Q_f / ℂ` has degree `1` (since `ℂ` is algebraically closed). -/
theorem placeDeg_eq_one_complex (v : Stage2.Place ℂ) : Stage2.placeDeg v = 1 := by
  cases v with
  | inr p => rfl
  | inl w =>
    have hmax : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
    have hfin : Module.Finite ℂ (Stage2.QfAffRing ℂ ⧸ w.asIdeal) :=
      Stage2.qfAffRing_quot_finite w.asIdeal
    let _ : Field (Stage2.QfAffRing ℂ ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    have hint : Algebra.IsIntegral ℂ (Stage2.QfAffRing ℂ ⧸ w.asIdeal) :=
      Algebra.IsIntegral.of_finite ℂ _
    have hsurj : Function.Surjective (algebraMap ℂ (Stage2.QfAffRing ℂ ⧸ w.asIdeal)) := by
      intro x
      let p : ℂ[X] := minpoly ℂ x
      have hp_irr : Irreducible p := minpoly.irreducible (hint.isIntegral x)
      have hp_mon : p.Monic := minpoly.monic (hint.isIntegral x)
      have hp_deg : 0 < p.natDegree := minpoly.natDegree_pos (hint.isIntegral x)
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p (Polynomial.natDegree_pos_iff_degree_pos.mp hp_deg).ne'
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hc
      have hq_unit : IsUnit q := by
        rcases hp_irr.isUnit_or_isUnit hq with hlin | hqu
        · exfalso
          have h0 := Polynomial.natDegree_eq_zero_of_isUnit hlin
          simp at h0
        · exact hqu
      have hq_deg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_unit
      have hq_lc : q.leadingCoeff = 1 := by
        have hlc := congrArg Polynomial.leadingCoeff hq
        rw [hp_mon.leadingCoeff, Polynomial.leadingCoeff_mul,
          (Polynomial.monic_X_sub_C c).leadingCoeff, one_mul] at hlc
        exact hlc.symm
      have hq1 : q = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
        have : q.coeff 0 = 1 := by rw [← hq_deg]; exact hq_lc
        rw [this, map_one]
      have hp_lin : p = Polynomial.X - Polynomial.C c := by rw [hq, hq1, mul_one]
      have haev := minpoly.aeval ℂ x
      change Polynomial.aeval x p = 0 at haev
      rw [hp_lin, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at haev
      exact ⟨c, (sub_eq_zero.mp haev).symm⟩
    let e : ℂ ≃ₗ[ℂ] (Stage2.QfAffRing ℂ ⧸ w.asIdeal) :=
      LinearEquiv.ofBijective (Algebra.linearMap ℂ (Stage2.QfAffRing ℂ ⧸ w.asIdeal))
        ⟨(algebraMap ℂ (Stage2.QfAffRing ℂ ⧸ w.asIdeal)).injective, hsurj⟩
    change Module.finrank ℂ (Stage2.QfAffRing ℂ ⧸ w.asIdeal) = 1
    rw [← e.finrank_eq, Module.finrank_self]

theorem exists_ptPlace_complex (v : Stage2.Place ℂ) :
    ∃ P : Stage2.QfPoint ℂ, Stage2.ptPlace P = v :=
  Stage2.exists_ptPlace_of_placeDeg_eq_one (placeDeg_eq_one_complex v)

/-- Every `x : Stage2.Pic0 ℂ` is a sum of three Abel-Jacobi images `jEmb Q₁ + jEmb Q₂ + jEmb Q₃`. -/
theorem exists_three_jEmb_eq (x : Stage2.Pic0 ℂ) :
    ∃ Q₁ Q₂ Q₃ : Stage2.QfPoint ℂ,
      x = Stage2.jEmb Q₁ + Stage2.jEmb Q₂ + Stage2.jEmb Q₃ := by
  obtain ⟨E, hE_nn, hE_deg, hx⟩ := Stage2.exists_eff_deg3_rep x
  have hdecomp : ∀ (n : ℕ) (D : Stage2.Div ℂ), 0 ≤ D → Stage2.degDiv D = n →
      ∃ f : Fin n → Stage2.QfPoint ℂ, D = ∑ i : Fin n, Finsupp.single (Stage2.ptPlace (f i)) 1 := by
    intro n
    induction n with
    | zero =>
      intro D hD hdeg
      refine ⟨Fin.elim0, ?_⟩
      simp [Stage2.degDiv_eq_zero_of_nonneg hD hdeg]
    | succ k ih =>
      intro D hD hdeg
      have hDne : D ≠ 0 := by
        rintro rfl; simp only [map_zero, Nat.cast_add, Nat.cast_one] at hdeg; omega
      have hex : ∃ v : Stage2.Place ℂ, 0 < D v := by
        by_contra hall; push Not at hall
        exact hDne (Finsupp.ext fun v => le_antisymm (hall v) (hD v))
      obtain ⟨v, hv⟩ := hex
      obtain ⟨P, rfl⟩ := exists_ptPlace_complex v
      let D' : Stage2.Div ℂ := D - Finsupp.single (Stage2.ptPlace P) 1
      have hD'_nn : 0 ≤ D' := fun u => by
        simp only [D', Finsupp.zero_apply, Finsupp.sub_apply, Finsupp.single_apply]
        have hDu : (0 : ℤ) ≤ D u := hD u
        split_ifs with hu
        · subst hu; omega
        · omega
      have hD'_deg : Stage2.degDiv D' = k := by
        simp only [D', map_sub, hdeg, Stage2.degDiv_single, Stage2.placeDeg_ptPlace]
        omega
      obtain ⟨f', hf'⟩ := ih D' hD'_nn hD'_deg
      refine ⟨Fin.cons P f', ?_⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [← hf']
      dsimp only [D']; abel
  obtain ⟨f, hf⟩ := hdecomp 3 E hE_nn hE_deg
  refine ⟨f 0, f 1, f 2, ?_⟩
  rw [hx, Stage2.jEmb, Stage2.jEmb, Stage2.jEmb, ← Stage2.mkPic0_add, ← Stage2.mkPic0_add]
  apply mkPic0_congr
  rw [hf, Fin.sum_univ_three]
  module

lemma qfSphere_ne_zero {p : Fin 3 → ℂ} (hp : p ∈ qfSphere) :
    p 0 ≠ 0 ∨ p 1 ≠ 0 ∨ p 2 ≠ 0 := by
  by_contra h
  push Not at h
  have h1 := hp.1
  rw [h.1, h.2.1, h.2.2] at h1
  norm_num at h1

/-- Projective point on `Q_f(ℂ)` of a unit-sphere representative `p ∈ qfSphere`. -/
noncomputable def ptOfSphere (p : Fin 3 → ℂ) (hp : p ∈ qfSphere) : Stage2.QfPoint ℂ :=
  Stage2.mkPt (p 0) (p 1) (p 2) (qfSphere_ne_zero hp) hp.2

lemma smul_mem_qfSphere {p : Fin 3 → ℂ} (hp : p ∈ qfSphere) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ζ • p ∈ qfSphere := by
  refine ⟨?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, hζ, one_mul]
    exact hp.1
  · simp only [Pi.smul_apply, smul_eq_mul]
    have hhom : qfPoly (ζ * p 0) (ζ * p 1) (ζ * p 2) = ζ ^ 4 * qfPoly (p 0) (p 1) (p 2) := by
      unfold qfPoly; ring
    rw [hhom, hp.2, mul_zero]

lemma ptOfSphere_smul {p : Fin 3 → ℂ} (hp : p ∈ qfSphere) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ptOfSphere (ζ • p) (smul_mem_qfSphere hp hζ) = ptOfSphere p hp := by
  have hζ0 : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζ; norm_num at hζ
  unfold ptOfSphere
  rw [Stage2.mkPt_eq_iff]
  exact ⟨ζ, hζ0, rfl, rfl, rfl⟩

/-- Finite subspace avoidance over the infinite field `ℂ`. -/
private lemma exists_mem_not_mem_finset_subspaces {E : Type*} [AddCommGroup E] [Module ℂ E]
    (s : Finset (Submodule ℂ E)) (hs : ∀ W ∈ s, W ≠ ⊤) :
    ∃ x : E, ∀ W ∈ s, x ∉ W := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert W s hWs ih =>
    have hs' : ∀ U ∈ s, U ≠ ⊤ := fun U hU => hs U (Finset.mem_insert_of_mem hU)
    have hWtop : W ≠ ⊤ := hs W (Finset.mem_insert_self W s)
    obtain ⟨x, hx⟩ := ih hs'
    by_cases hxW : x ∈ W
    · have hex_y : ∃ y : E, y ∉ W := by
        by_contra hall; push Not at hall
        exact hWtop (eq_top_iff.mpr fun y _ => hall y)
      obtain ⟨y, hy⟩ := hex_y
      have hbad_fin : ∀ U ∈ s, ({ c : ℂ | x + c • y ∈ U }).Finite := by
        intro U hU
        by_cases hne : ({ c : ℂ | x + c • y ∈ U }).Nonempty
        · obtain ⟨c₀, hc₀⟩ := hne
          refine (Set.finite_singleton c₀).subset ?_
          intro c hc
          rw [Set.mem_singleton_iff]
          by_contra hne_c
          have hsub : (c - c₀) • y ∈ U := by
            have h1 := U.sub_mem hc hc₀
            have h2 : (x + c • y) - (x + c₀ • y) = (c - c₀) • y := by
              rw [sub_smul]; abel
            rwa [h2] at h1
          have hyU : y ∈ U := by
            have := U.smul_mem (c - c₀)⁻¹ hsub
            rwa [inv_smul_smul₀ (sub_ne_zero.mpr hne_c)] at this
          have hxU : x ∈ U := by
            have := U.sub_mem hc₀ (U.smul_mem c₀ hyU)
            simpa using this
          exact hx U hU hxU
        · rw [Set.not_nonempty_iff_eq_empty.mp hne]
          exact Set.finite_empty
      have hall_fin : ({ (0 : ℂ) } ∪ ⋃ U ∈ s, { c : ℂ | x + c • y ∈ U }).Finite :=
        (Set.finite_singleton 0).union (s.finite_toSet.biUnion hbad_fin)
      have hinf : (Set.univ : Set ℂ).Infinite := Set.infinite_univ
      obtain ⟨c, _, hc_not⟩ := (hinf.sdiff hall_fin).nonempty
      have hc0 : c ≠ 0 := fun h => hc_not (Or.inl h)
      refine ⟨x + c • y, fun U hU => ?_⟩
      rcases Finset.mem_insert.mp hU with hUW | hUs
      · subst hUW
        intro hmem
        have hcy : c • y ∈ U := by
          have := U.sub_mem hmem hxW; simpa using this
        have hyW : y ∈ U := by
          have := U.smul_mem c⁻¹ hcy
          rwa [inv_smul_smul₀ hc0] at this
        exact hy hyW
      · intro hmem
        exact hc_not (Or.inr (Set.mem_biUnion hUs hmem))
    · exact ⟨x, fun U hU => by
        rcases Finset.mem_insert.mp hU with rfl | hUs
        · exact hxW
        · exact hx U hUs⟩

/-- Chain rule for `t ↦ evalV3 c (f t) (g t) (h t)`. -/
private lemma hasDerivAt_evalV3_comp (c : Fin 10 → ℂ) {f g h : ℂ → ℂ} {f' g' h' t : ℂ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s => evalV3 c (f s) (g s) (h s))
      (evalV3Dx c (f t) (g t) (h t) * f' + evalV3Dy c (f t) (g t) (h t) * g' +
        evalV3Dz c (f t) (g t) (h t) * h') t := by
  unfold evalV3 evalV3Dx evalV3Dy evalV3Dz
  have hd := ((((((((((hh.pow 3).const_mul (c 0)).add
    (((hg.const_mul (c 1)).mul (hh.pow 2)))).add
    (((hg.pow 2).const_mul (c 2)).mul hh)).add
    ((hg.pow 3).const_mul (c 3))).add
    ((hf.const_mul (c 4)).mul (hh.pow 2))).add
    (((hf.const_mul (c 5)).mul hg).mul hh)).add
    ((hf.const_mul (c 6)).mul (hg.pow 2))).add
    (((hf.pow 2).const_mul (c 7)).mul hh)).add
    (((hf.pow 2).const_mul (c 8)).mul hg)).add
    ((hf.pow 3).const_mul (c 9))
  exact hd.congr_deriv (by simp only [Pi.pow_apply, Pi.mul_apply]; ring)

/-- Helper: `divHom 3 H hH` having exact multiplicity `1` at `P₀, P₁, P₄` implies
`deriv (fun t => evalV 3 H (C.γ j t)) 0 ≠ 0` for `j = 0, 1, 2`. -/
private lemma simple_zero_deriv_gamma_ne_zero (C : CanonicalCharts) (H : Stage2.V 3 ℂ)
    (hH : H ≠ 0) (j : Fin 3)
    (hmult : Stage2.divHom 3 H hH (Stage2.ptPlace (match j with
      | 0 => Stage2.P0_pt ℂ | 1 => Stage2.P1_pt ℂ | 2 => P4_pt_C)) = 1) :
    deriv (fun t => evalV3 (fromV3 H) (C.γ j t 0) (C.γ j t 1) (C.γ j t 2)) 0 ≠ 0 := by
  set c := fromV3 H
  have hHc : toV3 c = H := toV3_fromV3 H
  have hpow_ord : ∀ (s : LaurentSeries ℂ) (n : ℕ), s ≠ 0 → (s ^ n).order = n * s.order := by
    intro s n hs
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, HahnSeries.order_mul (pow_ne_zero k hs) hs, ih]; push_cast; ring
  have hw0' : HasDerivAt C.w₀ 0 0 :=
    ((C.hw0_sm.differentiableOn (by simp)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self C.hr₀))).hasDerivAt.congr_deriv C.hw0_d0
  have hw1' : HasDerivAt C.w₁ 0 0 :=
    ((C.hw1_sm.differentiableOn (by simp)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self C.hr₀))).hasDerivAt.congr_deriv C.hw1_d0
  have hw2' : HasDerivAt C.w₂ 2 0 :=
    ((C.hw2_sm.differentiableOn (by simp)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self C.hr₀))).hasDerivAt.congr_deriv C.hw2_d0
  have hid0 : HasDerivAt (fun t : ℂ => t) 1 0 := hasDerivAt_id 0
  match j with
  | 0 =>
    dsimp only at hmult
    have hd := hasDerivAt_evalV3_comp c (hasDerivAt_const 0 (1 : ℂ)) hid0 hw0'
    have hderiv_eq : deriv (fun t => evalV3 c (C.γ 0 t 0) (C.γ 0 t 1) (C.γ 0 t 2)) 0 = c 8 := by
      change deriv (fun t => evalV3 c 1 t (C.w₀ t)) 0 = c 8
      rw [hd.deriv, C.hw0_0]
      simp [evalV3Dy]
    rw [hderiv_eq]
    intro hc8
    have hpos0 : 0 < Stage2.divHom 3 H hH (Stage2.ptPlace (Stage2.P0_pt ℂ)) := by omega
    have hev0 : evalV3 c 1 0 0 = 0 := by
      rw [evalV3_fromV3]
      exact (Stage2.divHom_ptPlace_pos_iff 3 H hH 1 0 0 (Or.inl one_ne_zero)
        (by unfold qfPoly; ring)).mp hpos0
    have hc9 : c 9 = 0 := by simpa [evalV3] using hev0
    have hord_ge : (-4 : ℤ) ≤ (Stage2.infEmb ℂ .P0 (Stage2.toFuncField 3 H)).order := by
      have hne_s : Stage2.infEmb ℂ .P0 (Stage2.toFuncField 3 H) ≠ 0 := fun h0 =>
        (Stage2.toFuncFieldUnit 3 H hH).ne_zero (Stage2.infEmb_injective ℂ .P0 (by rwa [map_zero]))
      by_contra hlt
      push Not at hlt
      set k := (Stage2.infEmb ℂ .P0 (Stage2.toFuncField 3 H)).order
      have hcoeff_ne : (Stage2.infEmb ℂ .P0 (Stage2.toFuncField 3 H)).coeff k ≠ 0 :=
        HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hne_s).symm
      apply hcoeff_ne
      rw [Stage2.infEmb_toFuncField, HahnSeries.coeff_sum]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm_big : 2 * m.1.1 + m.1.2.1 ≥ 5
      · have hsum := m.2.1
        have hcase : m = mon3ToRed 8 ∨ m = mon3ToRed 9 := by
          rcases m with ⟨⟨a, b, d⟩, hm⟩
          dsimp only at hsum hm_big
          have hle : a ≤ 3 ∧ b ≤ 3 ∧ d ≤ 3 := by omega
          rcases hle with ⟨ha, hb, hd'⟩
          interval_cases a <;> interval_cases b <;> interval_cases d <;>
            first | omega | (left; rfl) | (right; rfl)
        rcases hcase with rfl | rfl
        · have : H (mon3ToRed 8) = 0 := hc8
          simp [this]
        · have : H (mon3ToRed 9) = 0 := hc9
          simp [this]
      · rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]
        have hord := (Stage2.infEmb_mon_order_P0 ℂ m.1.1 m.1.2.1).1
        rw [HahnSeries.coeff_eq_zero_of_lt_order (by rw [hord]; omega), mul_zero]
    rw [Stage2.ptPlace_P0, Stage2.divHom, Finsupp.add_apply, Stage2.divFuncRaw_apply,
      Finsupp.smul_apply, Stage2.H_Z_apply_P0, nsmul_eq_mul] at hmult
    change (Stage2.infEmb ℂ .P0 (Stage2.toFuncField 3 H)).order + 3 * 2 = 1 at hmult
    omega
  | 1 =>
    dsimp only at hmult
    have hd := hasDerivAt_evalV3_comp c hw1' (hasDerivAt_const 0 (1 : ℂ)) hid0
    have hderiv_eq : deriv (fun t => evalV3 c (C.γ 1 t 0) (C.γ 1 t 1) (C.γ 1 t 2)) 0 = c 2 := by
      change deriv (fun t => evalV3 c (C.w₁ t) 1 t) 0 = c 2
      rw [hd.deriv, C.hw1_0]
      simp [evalV3Dz]
    rw [hderiv_eq]
    intro hc2
    have hpos1 : 0 < Stage2.divHom 3 H hH (Stage2.ptPlace (Stage2.P1_pt ℂ)) := by omega
    have hev1 : evalV3 c 0 1 0 = 0 := by
      rw [evalV3_fromV3]
      exact (Stage2.divHom_ptPlace_pos_iff 3 H hH 0 1 0 (Or.inr (Or.inl one_ne_zero))
        (by unfold qfPoly; ring)).mp hpos1
    have hc3 : c 3 = 0 := by simpa [evalV3] using hev1
    have hne_a : Stage2.infAlpha ℂ .P1 ≠ 0 := by
      intro h; have := Stage2.infAlpha_order_P1 ℂ; rw [h, HahnSeries.order_zero] at this; omega
    have hne_t : Stage2.laurentTInv ℂ ≠ 0 := by
      intro h; exact (one_ne_zero : (1 : ℂ) ≠ 0) (by
        simpa [Stage2.laurentTInv] using congrArg (fun s : LaurentSeries ℂ => s.coeff (-1)) h)
    have hord_ge : (-1 : ℤ) ≤ (Stage2.infEmb ℂ .P1 (Stage2.toFuncField 3 H)).order := by
      have hne_s : Stage2.infEmb ℂ .P1 (Stage2.toFuncField 3 H) ≠ 0 := fun h0 =>
        (Stage2.toFuncFieldUnit 3 H hH).ne_zero (Stage2.infEmb_injective ℂ .P1 (by rwa [map_zero]))
      by_contra hlt
      push Not at hlt
      set k := (Stage2.infEmb ℂ .P1 (Stage2.toFuncField 3 H)).order
      have hcoeff_ne : (Stage2.infEmb ℂ .P1 (Stage2.toFuncField 3 H)).coeff k ≠ 0 :=
        HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hne_s).symm
      apply hcoeff_ne
      rw [Stage2.infEmb_toFuncField, HahnSeries.coeff_sum]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm_low : (m.1.1 : ℤ) - (m.1.2.1 : ℤ) ≤ -2
      · have hsum := m.2.1
        have hcase : m = mon3ToRed 2 ∨ m = mon3ToRed 3 := by
          rcases m with ⟨⟨a, b, d⟩, hm⟩
          dsimp only at hsum hm_low
          have hle : a ≤ 3 ∧ b ≤ 3 ∧ d ≤ 3 := by omega
          rcases hle with ⟨ha, hb, hd'⟩
          interval_cases a <;> interval_cases b <;> interval_cases d <;>
            first | omega | (left; rfl) | (right; rfl)
        rcases hcase with rfl | rfl
        · have : H (mon3ToRed 2) = 0 := hc2
          simp [this]
        · have : H (mon3ToRed 3) = 0 := hc3
          simp [this]
      · rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]
        have hord : ((Stage2.infAlpha ℂ .P1) ^ m.1.1 * (Stage2.laurentTInv ℂ) ^ m.1.2.1).order =
            (m.1.1 : ℤ) - (m.1.2.1 : ℤ) := by
          rw [HahnSeries.order_mul (pow_ne_zero _ hne_a) (pow_ne_zero _ hne_t),
            hpow_ord _ _ hne_a, hpow_ord _ _ hne_t, Stage2.infAlpha_order_P1, Stage2.laurentTInv,
            HahnSeries.order_single (a := (-1 : ℤ)) (r := (1 : ℂ)) one_ne_zero]
          ring
        rw [HahnSeries.coeff_eq_zero_of_lt_order (by rw [hord]; omega), mul_zero]
    rw [Stage2.ptPlace_P1, Stage2.divHom, Finsupp.add_apply, Stage2.divFuncRaw_apply,
      Finsupp.smul_apply, Stage2.H_Z_apply_P1, nsmul_eq_mul] at hmult
    change (Stage2.infEmb ℂ .P1 (Stage2.toFuncField 3 H)).order + 3 * 1 = 1 at hmult
    omega
  | 2 =>
    dsimp only at hmult
    have h1p : HasDerivAt (fun t : ℂ => 1 + t) 1 0 := hid0.const_add 1
    have hd := hasDerivAt_evalV3_comp c (hasDerivAt_const 0 (1 : ℂ)) h1p hw2'
    have hderiv_eq : deriv (fun t => evalV3 c (C.γ 2 t 0) (C.γ 2 t 1) (C.γ 2 t 2)) 0 =
        evalV3Dy c 1 1 1 + 2 * evalV3Dz c 1 1 1 := by
      change deriv (fun t => evalV3 c 1 (1 + t) (C.w₂ t)) 0 = _
      rw [hd.deriv, add_zero, C.hw2_0]; ring
    rw [hderiv_eq]
    intro hd0
    have hQ4 : qfPoly (1 : ℂ) 1 1 = 0 := by unfold qfPoly; ring
    have hpos4 : 0 < Stage2.divHom 3 H hH (Stage2.ptPlace P4_pt_C) := by omega
    have hev4 : evalV3 c 1 1 1 = 0 := by
      rw [evalV3_fromV3]
      exact (Stage2.divHom_ptPlace_pos_iff 3 H hH 1 1 1 (Or.inl one_ne_zero) hQ4).mp hpos4
    have heuler : evalV3Dx c 1 1 1 + evalV3Dy c 1 1 1 + evalV3Dz c 1 1 1 = 3 * evalV3 c 1 1 1 := by
      unfold evalV3 evalV3Dx evalV3Dy evalV3Dz; ring
    have hlin0 : 2 * evalV3Dx c 1 1 1 + evalV3Dy c 1 1 1 = 0 := by
      linear_combination 2 * heuler - hd0 + 6 * hev4
    let w := Stage2.affPtSpectrum (1 : ℂ) 1 hQ4
    have hpt4 : Stage2.ptPlace P4_pt_C = Stage2.Place.fin w := by
      have h1 : P4_pt_C = Stage2.mkAffPt (1 : ℂ) 1 hQ4 := rfl
      rw [h1, Stage2.ptPlace_mkAffPt]
    let φ : ℂ →+* Stage2.QfAffRing ℂ := algebraMap ℂ (Stage2.QfAffRing ℂ)
    let u : Stage2.QfAffRing ℂ := Stage2.affX ℂ - 1
    let v : Stage2.QfAffRing ℂ := Stage2.affY ℂ - 1
    have hu_mem : u ∈ w.asIdeal := by
      change Stage2.evAffPt (1 : ℂ) 1 hQ4 (Stage2.affX ℂ - 1) = 0
      rw [map_sub, Stage2.evAffPt_affX, map_one, sub_self]
    have hv_mem : v ∈ w.asIdeal := by
      change Stage2.evAffPt (1 : ℂ) 1 hQ4 (Stage2.affY ℂ - 1) = 0
      rw [map_sub, Stage2.evAffPt_affY, map_one, sub_self]
    have hu2 : u * u ∈ w.asIdeal ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul hu_mem hu_mem
    have huv : u * v ∈ w.asIdeal ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul hu_mem hv_mem
    have hv2 : v * v ∈ w.asIdeal ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul hv_mem hv_mem
    have hrel_u2v : u - 2 * v ∈ w.asIdeal ^ 2 := by
      have hQ0 : qfPoly (1 + u) (1 + v) 1 = 0 := by
        have hx : 1 + u = Stage2.affX ℂ := by dsimp [u]; ring
        have hy : 1 + v = Stage2.affY ℂ := by dsimp [v]; ring
        rw [hx, hy]; exact Stage2.qfPoly_affX_affY ℂ
      have hid : u - 2 * v = (u * u) * (-1 + u - 2 * v - v ^ 2) +
          (u * v) * (1 + v + v ^ 2) + (v * v) * (3 + v) - qfPoly (1 + u) (1 + v) 1 := by
        unfold qfPoly; ring
      rw [hid, hQ0, sub_zero]
      exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ hu2)
        (Ideal.mul_mem_right _ _ huv)) (Ideal.mul_mem_right _ _ hv2)
    have hAff_eq : Stage2.toAffFunc 3 H =
        φ (c 0) + φ (c 1) * (1 + v) + φ (c 2) * (1 + v) ^ 2 + φ (c 3) * (1 + v) ^ 3 +
        φ (c 4) * (1 + u) + φ (c 5) * (1 + u) * (1 + v) + φ (c 6) * (1 + u) * (1 + v) ^ 2 +
        φ (c 7) * (1 + u) ^ 2 + φ (c 8) * (1 + u) ^ 2 * (1 + v) + φ (c 9) * (1 + u) ^ 3 := by
      rw [← hHc, Stage2.toAffFunc_apply, ← Equiv.sum_comp mon3Equiv, fin10_sum_expand]
      have hx : Stage2.affX ℂ = 1 + u := by dsimp [u]; ring
      have hy : Stage2.affY ℂ = 1 + v := by dsimp [v]; ring
      simp only [mon3Equiv, Equiv.coe_fn_mk, toV3, mon3ToRed, redToMon3,
        pow_zero, pow_one, mul_one, one_mul, Algebra.smul_def, hx, hy]
      dsimp only [φ]
      ring
    have hH_mem2 : Stage2.toAffFunc 3 H ∈ w.asIdeal ^ 2 := by
      have htaylor : Stage2.toAffFunc 3 H =
          φ (evalV3 c 1 1 1) + φ (evalV3Dx c 1 1 1) * (u - 2 * v) +
          φ (2 * evalV3Dx c 1 1 1 + evalV3Dy c 1 1 1) * v +
          (u * u) * (φ (c 7 + c 8 + 3 * c 9) + φ (c 8) * v + φ (c 9) * u) +
          (u * v) * (φ (c 5 + 2 * c 6 + 2 * c 8) + φ (c 6) * v) +
          (v * v) * (φ (c 2 + 3 * c 3 + c 6) + φ (c 3) * v) := by
        rw [hAff_eq]
        simp only [evalV3, evalV3Dx, evalV3Dy, map_add, map_mul, map_ofNat, one_pow, mul_one]
        ring
      rw [htaylor, hev4, hlin0, map_zero, zero_add, zero_mul, add_zero]
      exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _
        (Ideal.mul_mem_left _ _ hrel_u2v) (Ideal.mul_mem_right _ _ hu2))
        (Ideal.mul_mem_right _ _ huv)) (Ideal.mul_mem_right _ _ hv2)
    have ha_ne : Stage2.toAffFunc 3 H ≠ 0 :=
      fun h0 => hH (Stage2.toAffFunc_injective 3 (by rwa [map_zero]))
    have heq_u : Stage2.toFuncFieldUnit 3 H hH =
        Units.mk0 (algebraMap (Stage2.QfAffRing ℂ) (Stage2.QfFuncField ℂ) (Stage2.toAffFunc 3 H))
          (fun h0 => ha_ne (Stage2.affToFuncField_injective ℂ (by rwa [map_zero]))) := by
      ext; rfl
    rw [hpt4, Stage2.divHom, Finsupp.add_apply, Stage2.divFuncRaw_apply, Finsupp.smul_apply,
      Stage2.H_Z_apply_fin, smul_zero, add_zero, heq_u, Stage2.ordAt_fin_algebraMap w ha_ne] at hmult
    have hfin : FiniteMultiplicity w.asIdeal (Ideal.span ({Stage2.toAffFunc 3 H} : Set (Stage2.QfAffRing ℂ))) :=
      FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp ha_ne)
    have hge2 : 2 ≤ multiplicity w.asIdeal (Ideal.span ({Stage2.toAffFunc 3 H} : Set (Stage2.QfAffRing ℂ))) :=
      (hfin.pow_dvd_iff_le_multiplicity).mp
        (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (w.asIdeal ^ 2)).mpr hH_mem2))
    omega

/-- Two nonzero triples in `ℂ³` are NOT projectively equal iff some `2 × 2` minor is nonzero. -/
private lemma not_projEq_iff_minor_ne_zero {a b : Fin 3 → ℂ}
    (ha : a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0) (hb : b 0 ≠ 0 ∨ b 1 ≠ 0 ∨ b 2 ≠ 0) :
    ¬ ProjEq (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) ↔
      (a 0 * b 1 - a 1 * b 0 ≠ 0 ∨ a 0 * b 2 - a 2 * b 0 ≠ 0 ∨ a 1 * b 2 - a 2 * b 1 ≠ 0) := by
  constructor
  · intro hnp
    by_contra hall; push Not at hall
    rcases hall with ⟨h01, h02, h12⟩
    apply hnp
    rcases hb with hb0 | hb1 | hb2
    · have ha0 : a 0 ≠ 0 := by
        intro ha0; rcases ha with h | h | h
        · exact h ha0
        · rw [ha0, zero_mul, zero_sub, neg_eq_zero] at h01
          exact (mul_ne_zero h hb0) h01
        · rw [ha0, zero_mul, zero_sub, neg_eq_zero] at h02
          exact (mul_ne_zero h hb0) h02
      refine ⟨a 0 / b 0, div_ne_zero ha0 hb0, by field_simp [hb0], ?_, ?_⟩
      · field_simp [hb0]; linear_combination -h01
      · field_simp [hb0]; linear_combination -h02
    · have ha1 : a 1 ≠ 0 := by
        intro ha1; rcases ha with h | h | h
        · rw [ha1, zero_mul, sub_zero] at h01; exact (mul_ne_zero h hb1) h01
        · exact h ha1
        · rw [ha1, zero_mul, zero_sub, neg_eq_zero] at h12; exact (mul_ne_zero h hb1) h12
      refine ⟨a 1 / b 1, div_ne_zero ha1 hb1, ?_, by field_simp [hb1], ?_⟩
      · field_simp [hb1]; linear_combination h01
      · field_simp [hb1]; linear_combination -h12
    · have ha2 : a 2 ≠ 0 := by
        intro ha2; rcases ha with h | h | h
        · rw [ha2, zero_mul, sub_zero] at h02; exact (mul_ne_zero h hb2) h02
        · rw [ha2, zero_mul, sub_zero] at h12; exact (mul_ne_zero h hb2) h12
        · exact h ha2
      refine ⟨a 2 / b 2, div_ne_zero ha2 hb2, ?_, ?_, by field_simp [hb2]⟩
      · field_simp [hb2]; linear_combination h02
      · field_simp [hb2]; linear_combination h12
  · rintro hmin ⟨c, _, hx, hy, hz⟩
    rcases hmin with h | h | h
    · apply h; rw [hx, hy]; ring
    · apply h; rw [hx, hz]; ring
    · apply h; rw [hy, hz]; ring

/-- Openness of projective distinctness in `(Fin 3 → ℂ) × (Fin 3 → ℂ)`. -/
private lemma isOpen_minor_ne_zero :
    IsOpen { pq : (Fin 3 → ℂ) × (Fin 3 → ℂ) |
      pq.1 0 * pq.2 1 - pq.1 1 * pq.2 0 ≠ 0 ∨
      pq.1 0 * pq.2 2 - pq.1 2 * pq.2 0 ≠ 0 ∨
      pq.1 1 * pq.2 2 - pq.1 2 * pq.2 1 ≠ 0 } := by
  have h1 : IsOpen { pq : (Fin 3 → ℂ) × (Fin 3 → ℂ) | pq.1 0 * pq.2 1 - pq.1 1 * pq.2 0 ≠ 0 } :=
    isOpen_ne.preimage (by fun_prop)
  have h2 : IsOpen { pq : (Fin 3 → ℂ) × (Fin 3 → ℂ) | pq.1 0 * pq.2 2 - pq.1 2 * pq.2 0 ≠ 0 } :=
    isOpen_ne.preimage (by fun_prop)
  have h3 : IsOpen { pq : (Fin 3 → ℂ) × (Fin 3 → ℂ) | pq.1 1 * pq.2 2 - pq.1 2 * pq.2 1 ≠ 0 } :=
    isOpen_ne.preimage (by fun_prop)
  exact h1.union (h2.union h3)

/-- Local uniqueness of the 3 canonical chart branches `C.w₀, C.w₁, C.w₂` around `0`. -/
private lemma chart_local_uniqueness (C : CanonicalCharts) :
    (∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ r ≤ C.r₀ ∧
      ∀ t w' : ℂ, ‖t‖ < r → ‖w'‖ < δ → qfPoly 1 t w' = 0 → w' = C.w₀ t) ∧
    (∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ r ≤ C.r₀ ∧
      ∀ t w' : ℂ, ‖t‖ < r → ‖w'‖ < δ → qfPoly w' 1 t = 0 → w' = C.w₁ t) ∧
    (∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ r ≤ C.r₀ ∧
      ∀ t w' : ℂ, ‖t‖ < r → ‖w' - 1‖ < δ → qfPoly 1 (1 + t) w' = 0 → w' = C.w₂ t) := by
  have hQ_x1_sm : ContDiff ℂ (⊤ : ℕ∞) (fun q : ℂ × ℂ => qfPoly 1 q.1 q.2) :=
    contDiff_qfPoly_comp contDiff_const contDiff_fst contDiff_snd
  have hQ_y1_sm : ContDiff ℂ (⊤ : ℕ∞) (fun q : ℂ × ℂ => qfPoly q.2 1 q.1) :=
    contDiff_qfPoly_comp contDiff_snd contDiff_const contDiff_fst
  have hfd_x1 : ∀ p : ℂ × ℂ, HasFDerivAt (fun q : ℂ × ℂ => qfPoly 1 q.1 q.2)
      (qfDy 1 p.1 p.2 • ContinuousLinearMap.fst ℂ ℂ ℂ +
       qfDz 1 p.1 p.2 • ContinuousLinearMap.snd ℂ ℂ ℂ) p := fun p => by
    unfold qfPoly qfDy qfDz; simp only [one_pow, mul_one, one_mul]
    have h1 : HasFDerivAt (fun q : ℂ × ℂ => q.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) p := hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : ℂ × ℂ => q.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) p := hasFDerivAt_snd
    have hd := (((((((h2.sub (h1.pow 2)).sub ((hasFDerivAt_const (3 : ℂ) p).mul (h2.pow 2))).add
      (h1.pow 3)).add (((hasFDerivAt_const (2 : ℂ) p).mul h1).mul (h2.pow 2))).add
      (h2.pow 3)).add ((h1.pow 2).mul (h2.pow 2))).sub
      (((hasFDerivAt_const (3 : ℂ) p).mul h1).mul (h2.pow 3))).add (h2.pow 4)
    convert hd using 1; ext <;> (simp; ring)
  have hfd_y1 : ∀ p : ℂ × ℂ, HasFDerivAt (fun q : ℂ × ℂ => qfPoly q.2 1 q.1)
      (qfDz p.2 1 p.1 • ContinuousLinearMap.fst ℂ ℂ ℂ +
       qfDx p.2 1 p.1 • ContinuousLinearMap.snd ℂ ℂ ℂ) p := fun p => by
    unfold qfPoly qfDz qfDx; simp only [one_pow, mul_one, one_mul]
    have h1 : HasFDerivAt (fun q : ℂ × ℂ => q.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) p := hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : ℂ × ℂ => q.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) p := hasFDerivAt_snd
    have hd := (((((((((h2.pow 3).mul h1).sub (h2.pow 2)).sub
      (((hasFDerivAt_const (3 : ℂ) p).mul (h2.pow 2)).mul (h1.pow 2))).add h2).add
      (((hasFDerivAt_const (2 : ℂ) p).mul h2).mul (h1.pow 2))).add (h2.mul (h1.pow 3))).add
      (h1.pow 2)).sub ((hasFDerivAt_const (3 : ℂ) p).mul (h1.pow 3))).add (h1.pow 4)
    convert hd using 1; ext <;> (simp; ring)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨r1, δ1, w, hr1, hδ1, _, _, huniq, _, _⟩ :=
      holo_implicit_branch (fun q => qfPoly 1 q.1 q.2) (fun q => qfDy 1 q.1 q.2)
        (fun q => qfDz 1 q.1 q.2) 0 0 hQ_x1_sm hfd_x1 (by norm_num [qfPoly]) (by norm_num [qfDz])
    have hc0 : ContinuousAt C.w₀ 0 :=
      C.hw0_sm.continuousOn.continuousAt (Metric.ball_mem_nhds 0 C.hr₀)
    obtain ⟨r2, hr2, hr2_sub⟩ := Metric.mem_nhds_iff.mp
      ((hc0.norm).preimage_mem_nhds (Iio_mem_nhds (show ‖C.w₀ 0‖ < δ1 by rw [C.hw0_0, norm_zero]; exact hδ1)))
    let r := min (min r1 r2) C.r₀
    refine ⟨r, δ1, lt_min (lt_min hr1 hr2) C.hr₀, hδ1, min_le_right _ _, fun t w' ht hw' hQ => ?_⟩
    have ht1 : t ∈ Metric.ball 0 r1 := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_left _ _))
    have ht2 : t ∈ Metric.ball 0 r2 := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_right _ _))
    have ht0 : t ∈ Metric.ball 0 C.r₀ := by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le ht (min_le_right _ _)
    have h1 := huniq t ht1 w' (by simpa using hw') hQ
    have h2 := huniq t ht1 (C.w₀ t) (by simpa using hr2_sub ht2) (C.hw0_on t ht0).1
    exact h1.trans h2.symm
  · obtain ⟨r1, δ1, w, hr1, hδ1, _, _, huniq, _, _⟩ :=
      holo_implicit_branch (fun q => qfPoly q.2 1 q.1) (fun q => qfDz q.2 1 q.1)
        (fun q => qfDx q.2 1 q.1) 0 0 hQ_y1_sm hfd_y1 (by norm_num [qfPoly]) (by norm_num [qfDx])
    have hc1 : ContinuousAt C.w₁ 0 :=
      C.hw1_sm.continuousOn.continuousAt (Metric.ball_mem_nhds 0 C.hr₀)
    obtain ⟨r2, hr2, hr2_sub⟩ := Metric.mem_nhds_iff.mp
      ((hc1.norm).preimage_mem_nhds (Iio_mem_nhds (show ‖C.w₁ 0‖ < δ1 by rw [C.hw1_0, norm_zero]; exact hδ1)))
    let r := min (min r1 r2) C.r₀
    refine ⟨r, δ1, lt_min (lt_min hr1 hr2) C.hr₀, hδ1, min_le_right _ _, fun t w' ht hw' hQ => ?_⟩
    have ht1 : t ∈ Metric.ball 0 r1 := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_left _ _))
    have ht2 : t ∈ Metric.ball 0 r2 := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_right _ _))
    have ht0 : t ∈ Metric.ball 0 C.r₀ := by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le ht (min_le_right _ _)
    have h1 := huniq t ht1 w' (by simpa using hw') hQ
    have h2 := huniq t ht1 (C.w₁ t) (by simpa using hr2_sub ht2) (C.hw1_on t ht0).1
    exact h1.trans h2.symm
  · obtain ⟨r1, δ1, w, hr1, hδ1, _, _, huniq, _, _⟩ :=
      holo_implicit_branch (fun q => qfPoly 1 q.1 q.2) (fun q => qfDy 1 q.1 q.2)
        (fun q => qfDz 1 q.1 q.2) 1 1 hQ_x1_sm hfd_x1 (by norm_num [qfPoly]) (by norm_num [qfDz])
    have hc2 : ContinuousAt C.w₂ 0 :=
      C.hw2_sm.continuousOn.continuousAt (Metric.ball_mem_nhds 0 C.hr₀)
    obtain ⟨r2, hr2, hr2_sub⟩ := Metric.mem_nhds_iff.mp
      (((hc2.sub continuousAt_const).norm).preimage_mem_nhds
        (Iio_mem_nhds (show ‖C.w₂ 0 - 1‖ < δ1 by rw [C.hw2_0, sub_self, norm_zero]; exact hδ1)))
    let r := min (min r1 r2) C.r₀
    refine ⟨r, δ1, lt_min (lt_min hr1 hr2) C.hr₀, hδ1, min_le_right _ _, fun t w' ht hw' hQ => ?_⟩
    have ht1 : 1 + t ∈ Metric.ball 1 r1 := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_left _ _))
    have ht2 : t ∈ Metric.ball 0 r2 := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_right _ _))
    have ht0 : t ∈ Metric.ball 0 C.r₀ := by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le ht (min_le_right _ _)
    have h1 := huniq (1 + t) ht1 w' hw' hQ
    have h2 := huniq (1 + t) ht1 (C.w₂ t) (hr2_sub ht2) (C.hw2_on t ht0).1
    exact h1.trans h2.symm

/-- Smoothness of `evalV3` composed with maps on any normed `ℂ`-space. -/
private lemma contDiffOn_evalV3_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : Fin 10 → ℂ) {f g h : E → ℂ} {s : Set E} {n : WithTop ℕ∞}
    (hf : ContDiffOn ℂ n f s) (hg : ContDiffOn ℂ n g s) (hh : ContDiffOn ℂ n h s) :
    ContDiffOn ℂ n (fun q => evalV3 c (f q) (g q) (h q)) s := by
  unfold evalV3
  exact (((((((((contDiffOn_const.mul (hh.pow 3)).add
    ((contDiffOn_const.mul hg).mul (hh.pow 2))).add
    ((contDiffOn_const.mul (hg.pow 2)).mul hh)).add
    (contDiffOn_const.mul (hg.pow 3))).add
    ((contDiffOn_const.mul hf).mul (hh.pow 2))).add
    (((contDiffOn_const.mul hf).mul hg).mul hh)).add
    ((contDiffOn_const.mul hf).mul (hg.pow 2))).add
    ((contDiffOn_const.mul (hf.pow 2)).mul hh)).add
    ((contDiffOn_const.mul (hf.pow 2)).mul hg)).add
    (contDiffOn_const.mul (hf.pow 3))

set_option maxHeartbeats 1200000 in
/-- **Local Pencil / Chart Neighborhood Theorem**: around EVERY point `p ∈ qfSphere`, there is
an open neighborhood `U` in `ℂ³` such that for all `q ∈ qfSphere ∩ U`,
`jEmb (ptOfSphere q) - jEmb (ptOfSphere p) = complexExp C A w` for some `w ∈ B(0, A.ε₁)`. -/
theorem exists_local_exp_diff_nhds (C : CanonicalCharts) (A : AbelAdditionData C)
    (p : Fin 3 → ℂ) (hp : p ∈ qfSphere) :
    ∃ U : Set (Fin 3 → ℂ), IsOpen U ∧ p ∈ U ∧
      ∀ q (hq : q ∈ qfSphere), q ∈ U →
        ∃ w ∈ Metric.ball (0 : Fin 3 → ℂ) A.ε₁,
          Stage2.jEmb (ptOfSphere q hq) - Stage2.jEmb (ptOfSphere p hp) = complexExp C A w := by
  let P : Stage2.QfPoint ℂ := ptOfSphere p hp
  have haj_cont0 : ContinuousAt C.ajLoc 0 :=
    (C.ajLoc_hasFDerivAt (fun _ => Metric.mem_ball_self C.hr₀)).continuousAt
  have haj0 : C.ajLoc 0 = 0 := by ext i; simp [CanonicalCharts.ajLoc, holoInt_zero]
  have haj_nhds : { t : Fin 3 → ℂ | C.ajLoc t ∈ Metric.ball (0 : Fin 3 → ℂ) A.ε₁ } ∈ 𝓝 (0 : Fin 3 → ℂ) :=
    haj_cont0.preimage_mem_nhds (by rw [haj0]; exact Metric.ball_mem_nhds 0 A.hε₁_pos)
  obtain ⟨r_aj, hr_aj, hr_aj_sub⟩ := Metric.mem_nhds_iff.mp haj_nhds
  by_cases hbase : P = Stage2.P0_pt ℂ ∨ P = Stage2.P1_pt ℂ ∨ P = P4_pt_C
  · obtain ⟨⟨ru0, δu0, hru0, hδu0, hru0_le, huniq0⟩,
            ⟨ru1, δu1, hru1, hδu1, hru1_le, huniq1⟩,
            ⟨ru2, δu2, hru2, hδu2, hru2_le, huniq2⟩⟩ := chart_local_uniqueness C
    rcases hbase with hP0 | hP1 | hP4
    · -- P = P₀ = (1 : 0 : 0)
      have hproj : ProjEq (p 0) (p 1) (p 2) 1 0 0 := Stage2.mkPt_eq_iff.mp hP0
      rcases hproj with ⟨cp, hcp, hp0, hp1, hp2⟩
      simp only [mul_one, mul_zero] at hp0 hp1 hp2
      have hp0_ne : p 0 ≠ 0 := hp0.symm ▸ hcp
      let r := min ru0 r_aj
      have hr : 0 < r := lt_min hru0 hr_aj
      let U : Set (Fin 3 → ℂ) :=
        { q | q 0 ≠ 0 ∧ ‖q 1 / q 0‖ < r ∧ ‖q 2 / q 0‖ < δu0 }
      have hU_open : IsOpen U := by
        have h1 : IsOpen { q : Fin 3 → ℂ | q 0 ≠ 0 ∧ ‖q 1 / q 0‖ < r } := by
          rw [Metric.isOpen_iff]; intro q ⟨hq0, hq1⟩
          have hc : ContinuousAt (fun x : Fin 3 → ℂ => ‖x 1 / x 0‖) q :=
            ((continuousAt_apply 1 q).div (continuousAt_apply 0 q) hq0).norm
          exact Metric.mem_nhds_iff.mp (Filter.inter_mem
            ((continuousAt_apply 0 q).preimage_mem_nhds (isOpen_ne.mem_nhds hq0))
            (hc.preimage_mem_nhds (Iio_mem_nhds hq1)))
        have h2 : IsOpen { q : Fin 3 → ℂ | q 0 ≠ 0 ∧ ‖q 2 / q 0‖ < δu0 } := by
          rw [Metric.isOpen_iff]; intro q ⟨hq0, hq2⟩
          have hc : ContinuousAt (fun x : Fin 3 → ℂ => ‖x 2 / x 0‖) q :=
            ((continuousAt_apply 2 q).div (continuousAt_apply 0 q) hq0).norm
          exact Metric.mem_nhds_iff.mp (Filter.inter_mem
            ((continuousAt_apply 0 q).preimage_mem_nhds (isOpen_ne.mem_nhds hq0))
            (hc.preimage_mem_nhds (Iio_mem_nhds hq2)))
        have hEq : U = { q : Fin 3 → ℂ | q 0 ≠ 0 ∧ ‖q 1 / q 0‖ < r } ∩
            { q : Fin 3 → ℂ | q 0 ≠ 0 ∧ ‖q 2 / q 0‖ < δu0 } := by ext q; simp [U]; tauto
        rw [hEq]; exact h1.inter h2
      have hpU : p ∈ U := ⟨hp0_ne, by simp [hp1, hr], by simp [hp2, hδu0]⟩
      refine ⟨U, hU_open, hpU, fun q hq ⟨hq0, hqt, hqw⟩ => ?_⟩
      let s := q 1 / q 0
      have hs_ru : ‖s‖ < ru0 := lt_of_lt_of_le hqt (min_le_left _ _)
      have hs_aj : ‖s‖ < r_aj := lt_of_lt_of_le hqt (min_le_right _ _)
      have hs_r0 : s ∈ Metric.ball 0 C.r₀ := by
        rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hs_ru hru0_le
      have hQ1 : qfPoly 1 s (q 2 / q 0) = 0 := by
        have hhom : qfPoly ((q 0)⁻¹ * q 0) ((q 0)⁻¹ * q 1) ((q 0)⁻¹ * q 2) =
            (q 0)⁻¹ ^ 4 * qfPoly (q 0) (q 1) (q 2) := by unfold qfPoly; ring
        rw [hq.2, mul_zero, inv_mul_cancel₀ hq0] at hhom
        have h1 : (q 0)⁻¹ * q 1 = s := by dsimp [s]; field_simp [hq0]
        have h2 : (q 0)⁻¹ * q 2 = q 2 / q 0 := by field_simp [hq0]
        rwa [h1, h2] at hhom
      have hw_eq : q 2 / q 0 = C.w₀ s := huniq0 s (q 2 / q 0) hs_ru hqw hQ1
      have hq_pt : ptOfSphere q hq = gammaPt C 0 s hs_r0 := by
        unfold ptOfSphere gammaPt ptOfVec
        rw [Stage2.mkPt_eq_iff]
        refine ⟨q 0, hq0, by simp [CanonicalCharts.γ],
          by simp [CanonicalCharts.γ, s, mul_div_cancel₀ _ hq0],
          by simp [CanonicalCharts.γ, ← hw_eq, mul_div_cancel₀ _ hq0]⟩
      let tv : Fin 3 → ℂ := Pi.single (M := fun _ : Fin 3 => ℂ) 0 s
      have htv_aj : tv ∈ Metric.ball (0 : Fin 3 → ℂ) r_aj := by
        rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr_aj]
        intro j; fin_cases j <;> simp [tv, hs_aj, hr_aj]
      have hw_mem : C.ajLoc tv ∈ Metric.ball (0 : Fin 3 → ℂ) A.ε₁ := hr_aj_sub htv_aj
      refine ⟨C.ajLoc tv, hw_mem, ?_⟩
      rw [complexExp_ajLoc C A tv (fun j => by fin_cases j <;> simp [tv, hs_r0, Metric.mem_ball_self C.hr₀]) hw_mem,
        divOfT_single_0 C hs_r0, hq_pt, show ptOfSphere p hp = Stage2.P0_pt ℂ from hP0]
    · -- P = P₁ = (0 : 1 : 0)
      have hproj : ProjEq (p 0) (p 1) (p 2) 0 1 0 := Stage2.mkPt_eq_iff.mp hP1
      rcases hproj with ⟨cp, hcp, hp0, hp1, hp2⟩
      simp only [mul_one, mul_zero] at hp0 hp1 hp2
      have hp1_ne : p 1 ≠ 0 := hp1.symm ▸ hcp
      let r := min ru1 r_aj
      have hr : 0 < r := lt_min hru1 hr_aj
      let U : Set (Fin 3 → ℂ) :=
        { q | q 1 ≠ 0 ∧ ‖q 2 / q 1‖ < r ∧ ‖q 0 / q 1‖ < δu1 }
      have hU_open : IsOpen U := by
        have h1 : IsOpen { q : Fin 3 → ℂ | q 1 ≠ 0 ∧ ‖q 2 / q 1‖ < r } := by
          rw [Metric.isOpen_iff]; intro q ⟨hq1, hq2⟩
          have hc : ContinuousAt (fun x : Fin 3 → ℂ => ‖x 2 / x 1‖) q :=
            ((continuousAt_apply 2 q).div (continuousAt_apply 1 q) hq1).norm
          exact Metric.mem_nhds_iff.mp (Filter.inter_mem
            ((continuousAt_apply 1 q).preimage_mem_nhds (isOpen_ne.mem_nhds hq1))
            (hc.preimage_mem_nhds (Iio_mem_nhds hq2)))
        have h2 : IsOpen { q : Fin 3 → ℂ | q 1 ≠ 0 ∧ ‖q 0 / q 1‖ < δu1 } := by
          rw [Metric.isOpen_iff]; intro q ⟨hq1, hq0⟩
          have hc : ContinuousAt (fun x : Fin 3 → ℂ => ‖x 0 / x 1‖) q :=
            ((continuousAt_apply 0 q).div (continuousAt_apply 1 q) hq1).norm
          exact Metric.mem_nhds_iff.mp (Filter.inter_mem
            ((continuousAt_apply 1 q).preimage_mem_nhds (isOpen_ne.mem_nhds hq1))
            (hc.preimage_mem_nhds (Iio_mem_nhds hq0)))
        have hEq : U = { q : Fin 3 → ℂ | q 1 ≠ 0 ∧ ‖q 2 / q 1‖ < r } ∩
            { q : Fin 3 → ℂ | q 1 ≠ 0 ∧ ‖q 0 / q 1‖ < δu1 } := by ext q; simp [U]; tauto
        rw [hEq]; exact h1.inter h2
      have hpU : p ∈ U := ⟨hp1_ne, by simp [hp2, hr], by simp [hp0, hδu1]⟩
      refine ⟨U, hU_open, hpU, fun q hq ⟨hq1, hqt, hqw⟩ => ?_⟩
      let s := q 2 / q 1
      have hs_ru : ‖s‖ < ru1 := lt_of_lt_of_le hqt (min_le_left _ _)
      have hs_aj : ‖s‖ < r_aj := lt_of_lt_of_le hqt (min_le_right _ _)
      have hs_r0 : s ∈ Metric.ball 0 C.r₀ := by
        rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hs_ru hru1_le
      have hQ1 : qfPoly (q 0 / q 1) 1 s = 0 := by
        have hhom : qfPoly ((q 1)⁻¹ * q 0) ((q 1)⁻¹ * q 1) ((q 1)⁻¹ * q 2) =
            (q 1)⁻¹ ^ 4 * qfPoly (q 0) (q 1) (q 2) := by unfold qfPoly; ring
        rw [hq.2, mul_zero, inv_mul_cancel₀ hq1] at hhom
        have h1 : (q 1)⁻¹ * q 0 = q 0 / q 1 := by field_simp [hq1]
        have h2 : (q 1)⁻¹ * q 2 = s := by dsimp [s]; field_simp [hq1]
        rwa [h1, h2] at hhom
      have hw_eq : q 0 / q 1 = C.w₁ s := huniq1 s (q 0 / q 1) hs_ru hqw hQ1
      have hq_pt : ptOfSphere q hq = gammaPt C 1 s hs_r0 := by
        unfold ptOfSphere gammaPt ptOfVec
        rw [Stage2.mkPt_eq_iff]
        refine ⟨q 1, hq1, by simp [CanonicalCharts.γ, ← hw_eq, mul_div_cancel₀ _ hq1],
          by simp [CanonicalCharts.γ],
          by simp [CanonicalCharts.γ, s, mul_div_cancel₀ _ hq1]⟩
      let tv : Fin 3 → ℂ := Pi.single (M := fun _ : Fin 3 => ℂ) 1 s
      have htv_aj : tv ∈ Metric.ball (0 : Fin 3 → ℂ) r_aj := by
        rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr_aj]
        intro j; fin_cases j <;> simp [tv, hs_aj, hr_aj]
      have hw_mem : C.ajLoc tv ∈ Metric.ball (0 : Fin 3 → ℂ) A.ε₁ := hr_aj_sub htv_aj
      refine ⟨C.ajLoc tv, hw_mem, ?_⟩
      rw [complexExp_ajLoc C A tv (fun j => by fin_cases j <;> simp [tv, hs_r0, Metric.mem_ball_self C.hr₀]) hw_mem,
        divOfT_single_1 C hs_r0, hq_pt, show ptOfSphere p hp = Stage2.P1_pt ℂ from hP1]
    · -- P = P₄ = (1 : 1 : 1)
      have hproj : ProjEq (p 0) (p 1) (p 2) 1 1 1 := Stage2.mkPt_eq_iff.mp hP4
      rcases hproj with ⟨cp, hcp, hp0, hp1, hp2⟩
      simp only [mul_one] at hp0 hp1 hp2
      have hp0_ne : p 0 ≠ 0 := hp0.symm ▸ hcp
      let r := min ru2 r_aj
      have hr : 0 < r := lt_min hru2 hr_aj
      let U : Set (Fin 3 → ℂ) :=
        { q | q 0 ≠ 0 ∧ ‖q 1 / q 0 - 1‖ < r ∧ ‖q 2 / q 0 - 1‖ < δu2 }
      have hU_open : IsOpen U := by
        have h1 : IsOpen { q : Fin 3 → ℂ | q 0 ≠ 0 ∧ ‖q 1 / q 0 - 1‖ < r } := by
          rw [Metric.isOpen_iff]; intro q ⟨hq0, hq1⟩
          have hc : ContinuousAt (fun x : Fin 3 → ℂ => ‖x 1 / x 0 - 1‖) q :=
            (((continuousAt_apply 1 q).div (continuousAt_apply 0 q) hq0).sub continuousAt_const).norm
          exact Metric.mem_nhds_iff.mp (Filter.inter_mem
            ((continuousAt_apply 0 q).preimage_mem_nhds (isOpen_ne.mem_nhds hq0))
            (hc.preimage_mem_nhds (Iio_mem_nhds hq1)))
        have h2 : IsOpen { q : Fin 3 → ℂ | q 0 ≠ 0 ∧ ‖q 2 / q 0 - 1‖ < δu2 } := by
          rw [Metric.isOpen_iff]; intro q ⟨hq0, hq2⟩
          have hc : ContinuousAt (fun x : Fin 3 → ℂ => ‖x 2 / x 0 - 1‖) q :=
            (((continuousAt_apply 2 q).div (continuousAt_apply 0 q) hq0).sub continuousAt_const).norm
          exact Metric.mem_nhds_iff.mp (Filter.inter_mem
            ((continuousAt_apply 0 q).preimage_mem_nhds (isOpen_ne.mem_nhds hq0))
            (hc.preimage_mem_nhds (Iio_mem_nhds hq2)))
        have hEq : U = { q : Fin 3 → ℂ | q 0 ≠ 0 ∧ ‖q 1 / q 0 - 1‖ < r } ∩
            { q : Fin 3 → ℂ | q 0 ≠ 0 ∧ ‖q 2 / q 0 - 1‖ < δu2 } := by ext q; simp [U]; tauto
        rw [hEq]; exact h1.inter h2
      have hpU : p ∈ U := ⟨hp0_ne, by simp [hp0, hp1, div_self hcp, hr],
        by simp [hp0, hp2, div_self hcp, hδu2]⟩
      refine ⟨U, hU_open, hpU, fun q hq ⟨hq0, hqt, hqw⟩ => ?_⟩
      let s := q 1 / q 0 - 1
      have hs_ru : ‖s‖ < ru2 := lt_of_lt_of_le hqt (min_le_left _ _)
      have hs_aj : ‖s‖ < r_aj := lt_of_lt_of_le hqt (min_le_right _ _)
      have hs_r0 : s ∈ Metric.ball 0 C.r₀ := by
        rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hs_ru hru2_le
      have h1s : 1 + s = q 1 / q 0 := by dsimp [s]; ring
      have hQ1 : qfPoly 1 (1 + s) (q 2 / q 0) = 0 := by
        have hhom : qfPoly ((q 0)⁻¹ * q 0) ((q 0)⁻¹ * q 1) ((q 0)⁻¹ * q 2) =
            (q 0)⁻¹ ^ 4 * qfPoly (q 0) (q 1) (q 2) := by unfold qfPoly; ring
        rw [hq.2, mul_zero, inv_mul_cancel₀ hq0] at hhom
        have h1 : (q 0)⁻¹ * q 1 = 1 + s := by rw [h1s]; field_simp [hq0]
        have h2 : (q 0)⁻¹ * q 2 = q 2 / q 0 := by field_simp [hq0]
        rwa [h1, h2] at hhom
      have hw_eq : q 2 / q 0 = C.w₂ s := huniq2 s (q 2 / q 0) hs_ru hqw hQ1
      have hq_pt : ptOfSphere q hq = gammaPt C 2 s hs_r0 := by
        unfold ptOfSphere gammaPt ptOfVec
        rw [Stage2.mkPt_eq_iff]
        refine ⟨q 0, hq0, by simp [CanonicalCharts.γ],
          by simp [CanonicalCharts.γ, h1s, mul_div_cancel₀ _ hq0],
          by simp [CanonicalCharts.γ, ← hw_eq, mul_div_cancel₀ _ hq0]⟩
      let tv : Fin 3 → ℂ := Pi.single (M := fun _ : Fin 3 => ℂ) 2 s
      have htv_aj : tv ∈ Metric.ball (0 : Fin 3 → ℂ) r_aj := by
        rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr_aj]
        intro j; fin_cases j <;> simp [tv, hs_aj, hr_aj]
      have hw_mem : C.ajLoc tv ∈ Metric.ball (0 : Fin 3 → ℂ) A.ε₁ := hr_aj_sub htv_aj
      refine ⟨C.ajLoc tv, hw_mem, ?_⟩
      rw [complexExp_ajLoc C A tv (fun j => by fin_cases j <;> simp [tv, hs_r0, Metric.mem_ball_self C.hr₀]) hw_mem,
        divOfT_single_2 C hs_r0, hq_pt, show ptOfSphere p hp = P4_pt_C from hP4]
  · -- Case 2: P ∉ {P₀, P₁, P₄} — cubic pencil!
    push Not at hbase
    rcases hbase with ⟨hP_ne0, hP_ne1, hP_ne4⟩
    have h01 : Stage2.P0_pt ℂ ≠ Stage2.P1_pt ℂ := fun h => by
      rcases Stage2.mkPt_eq_iff.mp h with ⟨c, _, hx, _, _⟩; simp at hx
    have h04 : Stage2.P0_pt ℂ ≠ P4_pt_C := fun h => by
      rcases Stage2.mkPt_eq_iff.mp h with ⟨c, _, hx, hy, _⟩; simp at hx hy; exact one_ne_zero (hx.trans hy.symm)
    have h14 : Stage2.P1_pt ℂ ≠ P4_pt_C := fun h => by
      rcases Stage2.mkPt_eq_iff.mp h with ⟨c, _, hx, hy, _⟩; simp at hx hy; exact one_ne_zero (hy.trans hx.symm)
    -- Step 1: pick H₀ ∈ homSpace 3 (P + P₀ + P₁ + P₄) vanishing simply at all 4 points
    let B0 : Stage2.Div ℂ :=
      Finsupp.single (Stage2.ptPlace P) 1 +
      Finsupp.single (Stage2.ptPlace (Stage2.P0_pt ℂ)) 1 +
      Finsupp.single (Stage2.ptPlace (Stage2.P1_pt ℂ)) 1 +
      Finsupp.single (Stage2.ptPlace P4_pt_C) 1
    have hB0_nn : 0 ≤ B0 := fun v => by
      simp only [B0, Finsupp.zero_apply, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> omega
    have hB0_deg : Stage2.degDiv B0 = 4 := by
      simp [B0, Stage2.degDiv_single, Stage2.placeDeg_ptPlace]
    have hdim_B0 : Module.finrank ℂ (Stage2.homSpace 3 B0) = 6 := by
      rw [Stage2.finrank_homSpace_eq 3 hB0_nn (by rw [hB0_deg]; norm_num), hB0_deg]; norm_num
    let subAt (Q : Stage2.QfPoint ℂ) : Submodule ℂ (Stage2.homSpace 3 B0) :=
      (Stage2.homSpace 3 (B0 + Finsupp.single (Stage2.ptPlace Q) 1)).comap
        (Stage2.homSpace 3 B0).subtype
    have hsub_ne_top : ∀ Q : Stage2.QfPoint ℂ, subAt Q ≠ ⊤ := by
      intro Q htop
      have hle : Stage2.homSpace 3 B0 ≤ Stage2.homSpace 3 (B0 + Finsupp.single (Stage2.ptPlace Q) 1) := by
        intro v hv
        have : (⟨v, hv⟩ : Stage2.homSpace 3 B0) ∈ subAt Q := by rw [htop]; trivial
        exact this
      have hnnQ : 0 ≤ B0 + Finsupp.single (Stage2.ptPlace Q) 1 := fun v => by
        have h1 := hB0_nn v
        simp only [Finsupp.zero_apply, Finsupp.add_apply, Finsupp.single_apply] at h1 ⊢
        split_ifs <;> omega
      have hdegQ : Stage2.degDiv (B0 + Finsupp.single (Stage2.ptPlace Q) 1) = 5 := by
        rw [map_add, hB0_deg, Stage2.degDiv_single, Stage2.placeDeg_ptPlace]; norm_num
      have hdimQ : Module.finrank ℂ (Stage2.homSpace 3 (B0 + Finsupp.single (Stage2.ptPlace Q) 1)) = 5 := by
        rw [Stage2.finrank_homSpace_eq 3 hnnQ (by rw [hdegQ]; norm_num), hdegQ]; norm_num
      have hmono := Submodule.finrank_mono hle
      omega
    let S4 : Finset (Submodule ℂ (Stage2.homSpace 3 B0)) :=
      {subAt P, subAt (Stage2.P0_pt ℂ), subAt (Stage2.P1_pt ℂ), subAt P4_pt_C}
    obtain ⟨⟨H0, hH0_mem⟩, hH0_avoid⟩ := exists_mem_not_mem_finset_subspaces S4 (by
      intro W hW
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hW
      rcases hW with rfl | rfl | rfl | rfl <;> exact hsub_ne_top _)
    have hH0_ne : H0 ≠ 0 := by
      rintro rfl
      exact hH0_avoid (subAt P) (by simp [S4]) (Stage2.homSpace 3 _).zero_mem
    have hB0_le : B0 ≤ Stage2.divHom 3 H0 hH0_ne := hH0_mem hH0_ne
    have hmult_one : ∀ Q ∈ ({P, Stage2.P0_pt ℂ, Stage2.P1_pt ℂ, P4_pt_C} : Finset (Stage2.QfPoint ℂ)),
        B0 (Stage2.ptPlace Q) = 1 → Stage2.divHom 3 H0 hH0_ne (Stage2.ptPlace Q) = 1 := by
      intro Q hQ hBQ
      have hnot : H0 ∉ Stage2.homSpace 3 (B0 + Finsupp.single (Stage2.ptPlace Q) 1) := by
        apply hH0_avoid (subAt Q)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
        rcases hQ with rfl | rfl | rfl | rfl <;> simp [S4]
      have hge1 : 1 ≤ Stage2.divHom 3 H0 hH0_ne (Stage2.ptPlace Q) := by
        have := hB0_le (Stage2.ptPlace Q); omega
      by_contra hne1
      apply hnot
      intro _ v
      have hbv := hB0_le v
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      split_ifs with hv
      · subst hv; omega
      · omega
    have hB0_P : B0 (Stage2.ptPlace P) = 1 := by
      simp [B0, Stage2.ptPlace_injective ℂ |>.eq_iff, Ne.symm hP_ne0, Ne.symm hP_ne1, Ne.symm hP_ne4]
    have hB0_0 : B0 (Stage2.ptPlace (Stage2.P0_pt ℂ)) = 1 := by
      simp [B0, Stage2.ptPlace_injective ℂ |>.eq_iff, hP_ne0, Ne.symm h01, Ne.symm h04]
    have hB0_1 : B0 (Stage2.ptPlace (Stage2.P1_pt ℂ)) = 1 := by
      simp [B0, Stage2.ptPlace_injective ℂ |>.eq_iff, hP_ne1, h01, Ne.symm h14]
    have hB0_4 : B0 (Stage2.ptPlace P4_pt_C) = 1 := by
      simp [B0, Stage2.ptPlace_injective ℂ |>.eq_iff, hP_ne4, h04, h14]
    have hH0_mP : Stage2.divHom 3 H0 hH0_ne (Stage2.ptPlace P) = 1 := hmult_one P (by simp) hB0_P
    have hH0_m0 : Stage2.divHom 3 H0 hH0_ne (Stage2.ptPlace (Stage2.P0_pt ℂ)) = 1 := hmult_one _ (by simp) hB0_0
    have hH0_m1 : Stage2.divHom 3 H0 hH0_ne (Stage2.ptPlace (Stage2.P1_pt ℂ)) = 1 := hmult_one _ (by simp) hB0_1
    have hH0_m4 : Stage2.divHom 3 H0 hH0_ne (Stage2.ptPlace P4_pt_C) = 1 := hmult_one _ (by simp) hB0_4
    -- Residual divisor R = divHom 3 H0 - B0 of degree 8, disjoint from {P, P₀, P₁, P₄}
    let R : Stage2.Div ℂ := Stage2.divHom 3 H0 hH0_ne - B0
    have hR_nn : 0 ≤ R := sub_nonneg.mpr hB0_le
    have hR_deg : Stage2.degDiv R = 8 := by
      rw [show R = Stage2.divHom 3 H0 hH0_ne - B0 from rfl, map_sub, Stage2.degDiv_divHom, hB0_deg]; norm_num
    have hR_P : R (Stage2.ptPlace P) = 0 := by simp [R, hH0_mP, hB0_P]
    have hR_0 : R (Stage2.ptPlace (Stage2.P0_pt ℂ)) = 0 := by simp [R, hH0_m0, hB0_0]
    have hR_1 : R (Stage2.ptPlace (Stage2.P1_pt ℂ)) = 0 := by simp [R, hH0_m1, hB0_1]
    have hR_4 : R (Stage2.ptPlace P4_pt_C) = 0 := by simp [R, hH0_m4, hB0_4]
    -- Step 2: pick H₁ ∈ homSpace 3 R not a scalar multiple of H₀, and show evalV 3 H₁ p ≠ 0
    have hdim_R : 2 ≤ Module.finrank ℂ (Stage2.homSpace 3 R) := by
      have hge := Stage2.finrank_homSpace_ge 3 (by omega) hR_nn
      rw [hR_deg] at hge; omega
    have hH0_R : H0 ∈ Stage2.homSpace 3 R := fun _ v => by
      have hv := hB0_nn v; simp only [R, Finsupp.sub_apply, Finsupp.zero_apply] at hv ⊢; omega
    let spanH0 : Submodule ℂ (Stage2.homSpace 3 R) := Submodule.span ℂ {⟨H0, hH0_R⟩}
    have hspan_ne_top : spanH0 ≠ ⊤ := by
      intro htop
      have h1 : Module.finrank ℂ spanH0 = 1 :=
        finrank_span_singleton (show (⟨H0, hH0_R⟩ : Stage2.homSpace 3 R) ≠ 0 from
          fun h => hH0_ne (congrArg Subtype.val h))
      rw [htop, finrank_top] at h1; omega
    have hex_H1 : ∃ H1 ∈ Stage2.homSpace 3 R, ∀ c : ℂ, H1 ≠ c • H0 := by
      have hex : ∃ x : Stage2.homSpace 3 R, x ∉ spanH0 := by
        by_contra hall; push Not at hall
        exact hspan_ne_top (eq_top_iff.mpr fun x _ => hall x)
      obtain ⟨⟨H1, hH1_R⟩, hnot⟩ := hex
      refine ⟨H1, hH1_R, fun c hc => hnot ?_⟩
      rw [Submodule.mem_span_singleton]
      exact ⟨c, Subtype.ext hc.symm⟩
    obtain ⟨H1, hH1_R, hH1_ind⟩ := hex_H1
    have hH1_ne : H1 ≠ 0 := fun h0 => hH1_ind 0 (by simp [h0])
    have hH1_p_ne : Stage2.evalV 3 H1 (p 0) (p 1) (p 2) ≠ 0 := by
      intro h0
      have hposP : 0 < Stage2.divHom 3 H1 hH1_ne (Stage2.ptPlace P) :=
        (Stage2.divHom_ptPlace_pos_iff 3 H1 hH1_ne (p 0) (p 1) (p 2) (qfSphere_ne_zero hp) hp.2).mpr h0
      have hRP_le : R + Finsupp.single (Stage2.ptPlace P) 1 ≤ Stage2.divHom 3 H1 hH1_ne := by
        intro v
        have hRv := hH1_R hH1_ne v
        simp only [Finsupp.add_apply, Finsupp.single_apply]
        split_ifs with hv
        · subst hv; rw [hR_P]; omega
        · omega
      let E1 : Stage2.Div ℂ :=
        Finsupp.single (Stage2.ptPlace (Stage2.P0_pt ℂ)) 1 +
        Finsupp.single (Stage2.ptPlace (Stage2.P1_pt ℂ)) 1 +
        Finsupp.single (Stage2.ptPlace P4_pt_C) 1
      have hE1_nn : 0 ≤ E1 := fun v => by
        simp only [E1, Finsupp.zero_apply, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs <;> omega
      have hE1_deg : Stage2.degDiv E1 = 3 := by
        simp [E1, Stage2.degDiv_single, Stage2.placeDeg_ptPlace]
      let f : Stage2.QfFuncField ℂ := Stage2.toFuncField 3 H1 / Stage2.toFuncField 3 H0
      have hf_mem : f ∈ Stage2.rrSpace E1 := by
        intro hf0 v
        have hu : Units.mk0 f hf0 =
            Stage2.toFuncFieldUnit 3 H1 hH1_ne / Stage2.toFuncFieldUnit 3 H0 hH0_ne := by
          ext; rfl
        rw [hu, Stage2.ordAt_div]
        have h1 := hRP_le v
        have hdiff_v : Stage2.divHom 3 H1 hH1_ne v - Stage2.divHom 3 H0 hH0_ne v =
            Stage2.ordAt v (Stage2.toFuncFieldUnit 3 H1 hH1_ne) -
            Stage2.ordAt v (Stage2.toFuncFieldUnit 3 H0 hH0_ne) := by
          simp [Stage2.divHom]
        have hB0_split : B0 = Finsupp.single (Stage2.ptPlace P) 1 + E1 := by
          simp only [B0, E1]; abel
        have hH0_eq : Stage2.divHom 3 H0 hH0_ne = (R + Finsupp.single (Stage2.ptPlace P) 1) + E1 := by
          rw [add_assoc, ← hB0_split]; simp only [R]; abel
        have hv_eq := congrFun (congrArg DFunLike.coe hH0_eq) v
        simp only [Finsupp.add_apply] at hv_eq h1
        omega
      have hf_nc : ¬ ∃ c : ℂ, algebraMap ℂ (Stage2.QfFuncField ℂ) c = f := by
        rintro ⟨c, hc⟩
        have hH0_ff : Stage2.toFuncField 3 H0 ≠ 0 := (Stage2.toFuncFieldUnit 3 H0 hH0_ne).ne_zero
        have heq : Stage2.toFuncField 3 H1 = Stage2.toFuncField 3 (c • H0) := by
          rw [map_smul, Algebra.smul_def, hc]
          exact (div_mul_cancel₀ _ hH0_ff).symm
        exact hH1_ind c (Stage2.toFuncField_injective 3 heq)
      obtain ⟨_, L, hLne, hLmem⟩ :=
        Stage2.exists_nonzero_homSpace_one_of_nonconst_rrSpace hE1_nn (le_of_eq hE1_deg) hf_mem hf_nc
      rw [homSpace_one_P0P1P4_eq_bot] at hLmem
      exact hLne hLmem
    -- Step 3: build the pencil G_j (q, t) = evalV3 (c_q q) (C.γ j t) and apply holo_implicit_param
    let c0v : Fin 10 → ℂ := fromV3 H0
    let c1v : Fin 10 → ℂ := fromV3 H1
    let α : ℂ := evalV3 c1v (p 0) (p 1) (p 2)
    have hα_ne : α ≠ 0 := by dsimp [α, c1v]; rwa [evalV3_fromV3]
    have hH0_p0 : evalV3 c0v (p 0) (p 1) (p 2) = 0 := by
      dsimp [c0v]; rw [evalV3_fromV3]
      have hposP : 0 < Stage2.divHom 3 H0 hH0_ne (Stage2.ptPlace P) := by omega
      exact (Stage2.divHom_ptPlace_pos_iff 3 H0 hH0_ne (p 0) (p 1) (p 2)
        (qfSphere_ne_zero hp) hp.2).mp hposP
    let cq : (Fin 3 → ℂ) → Fin 10 → ℂ := fun q =>
      evalV3 c1v (q 0) (q 1) (q 2) • c0v - evalV3 c0v (q 0) (q 1) (q 2) • c1v
    have hG_branch : ∀ j : Fin 3,
        ∃ (rj : ℝ) (sj : (Fin 3 → ℂ) → ℂ), 0 < rj ∧ sj p = 0 ∧ ContinuousAt sj p ∧
          ∀ q ∈ Metric.ball p rj,
            sj q ∈ Metric.ball 0 C.r₀ ∧
            evalV3 (cq q) (C.γ j (sj q) 0) (C.γ j (sj q) 1) (C.γ j (sj q) 2) = 0 := by
      intro j
      let Gj : (Fin 3 → ℂ) × ℂ → ℂ := fun qt =>
        evalV3 (cq qt.1) (C.γ j qt.2 0) (C.γ j qt.2 1) (C.γ j qt.2 2)
      have hGj_eq : Gj = fun qt =>
          evalV3 c1v (qt.1 0) (qt.1 1) (qt.1 2) * evalV3 c0v (C.γ j qt.2 0) (C.γ j qt.2 1) (C.γ j qt.2 2) -
          evalV3 c0v (qt.1 0) (qt.1 1) (qt.1 2) * evalV3 c1v (C.γ j qt.2 0) (C.γ j qt.2 1) (C.γ j qt.2 2) := by
        ext ⟨q, t⟩
        simp only [Gj, cq, evalV3_eq_sum_mon3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      have hcd_q : ∀ c : Fin 10 → ℂ,
          ContDiffOn ℂ (1 : ℕ∞) (fun qt : (Fin 3 → ℂ) × ℂ => evalV3 c (qt.1 0) (qt.1 1) (qt.1 2))
            (Set.univ ×ˢ Metric.ball 0 C.r₀) := fun c => by
        have hq0 : ContDiff ℂ (1 : ℕ∞) (fun qt : (Fin 3 → ℂ) × ℂ => qt.1 0) :=
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).comp
            (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) ℂ)).contDiff
        have hq1 : ContDiff ℂ (1 : ℕ∞) (fun qt : (Fin 3 → ℂ) × ℂ => qt.1 1) :=
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 1).comp
            (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) ℂ)).contDiff
        have hq2 : ContDiff ℂ (1 : ℕ∞) (fun qt : (Fin 3 → ℂ) × ℂ => qt.1 2) :=
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 2).comp
            (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) ℂ)).contDiff
        exact contDiffOn_evalV3_gen c hq0.contDiffOn hq1.contDiffOn hq2.contDiffOn
      have hcd_t : ∀ c : Fin 10 → ℂ,
          ContDiffOn ℂ (1 : ℕ∞) (fun qt : (Fin 3 → ℂ) × ℂ => evalV3 c (C.γ j qt.2 0) (C.γ j qt.2 1) (C.γ j qt.2 2))
            (Set.univ ×ˢ Metric.ball 0 C.r₀) := fun c => by
        have h1 : ContDiffOn ℂ (1 : ℕ∞) (fun t => evalV3 c (C.γ j t 0) (C.γ j t 1) (C.γ j t 2))
            (Metric.ball 0 C.r₀) :=
          contDiffOn_evalV3_comp c ((C.γ_smooth j 0).of_le (by simp))
            ((C.γ_smooth j 1).of_le (by simp)) ((C.γ_smooth j 2).of_le (by simp))
        exact h1.comp contDiffOn_snd fun qt hqt => hqt.2
      have hGj_cd : ContDiffOn ℂ (1 : ℕ∞) Gj (Set.univ ×ˢ Metric.ball 0 C.r₀) := by
        rw [hGj_eq]
        exact ((hcd_q c1v).mul (hcd_t c0v)).sub ((hcd_q c0v).mul (hcd_t c1v))
      have hGj_at : ContDiffAt ℂ (1 : ℕ∞) Gj (p, 0) :=
        hGj_cd.contDiffAt ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨trivial, Metric.mem_ball_self C.hr₀⟩)
      let Ltot : ((Fin 3 → ℂ) × ℂ) →L[ℂ] ℂ := fderiv ℂ Gj (p, 0)
      have hLtot : HasStrictFDerivAt Gj Ltot (p, 0) :=
        hGj_at.hasStrictFDerivAt (hGj_at.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
      let Lp : (Fin 3 → ℂ) →L[ℂ] ℂ := Ltot.comp (ContinuousLinearMap.inl ℂ (Fin 3 → ℂ) ℂ)
      let cj : ℂ := Ltot (0, 1)
      have hLtot_eq : Ltot = Lp.comp (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) ℂ) +
          cj • ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) ℂ := by
        apply ContinuousLinearMap.ext; rintro ⟨dq, dt⟩
        have hsplit : (dq, dt) = (dq, (0 : ℂ)) + dt • ((0 : Fin 3 → ℂ), (1 : ℂ)) := by
          ext <;> simp
        conv_lhs => rw [hsplit, map_add, map_smul]
        simp [Lp, cj, smul_eq_mul, mul_comm]
      rw [hLtot_eq] at hLtot
      have hcj_eq : cj = α * deriv (fun t => evalV3 c0v (C.γ j t 0) (C.γ j t 1) (C.γ j t 2)) 0 := by
        have hline : HasDerivAt (fun t : ℂ => (p, t)) ((0 : Fin 3 → ℂ), (1 : ℂ)) 0 :=
          (hasDerivAt_const 0 p).prodMk (hasDerivAt_id 0)
        have hcomp : HasDerivAt (fun t : ℂ => Gj (p, t)) cj 0 := by
          have h := hLtot.hasFDerivAt.comp_hasDerivAt 0 hline
          refine h.congr_deriv ?_
          have h00 : ((0 : Fin 3 → ℂ), (0 : ℂ)) = 0 := rfl
          simp [Lp, cj, h00]
        have hGj_p : (fun t : ℂ => Gj (p, t)) =
            fun t => α * evalV3 c0v (C.γ j t 0) (C.γ j t 1) (C.γ j t 2) := by
          ext t; rw [hGj_eq]; simp [α, hH0_p0]
        rw [hGj_p] at hcomp
        have hcd0 : ContDiffOn ℂ (1 : ℕ∞) (fun t => evalV3 c0v (C.γ j t 0) (C.γ j t 1) (C.γ j t 2))
            (Metric.ball 0 C.r₀) :=
          contDiffOn_evalV3_comp c0v ((C.γ_smooth j 0).of_le (by simp))
            ((C.γ_smooth j 1).of_le (by simp)) ((C.γ_smooth j 2).of_le (by simp))
        have hdiff0 : DifferentiableAt ℂ (fun t => evalV3 c0v (C.γ j t 0) (C.γ j t 1) (C.γ j t 2)) 0 :=
          (hcd0.differentiableOn one_ne_zero).differentiableAt (Metric.ball_mem_nhds 0 C.hr₀)
        exact (hcomp.unique (hdiff0.hasDerivAt.const_mul α))
      have hH0_mbase : ∀ k : Fin 3, Stage2.divHom 3 H0 hH0_ne
          (Stage2.ptPlace (gammaPt C k 0 (Metric.mem_ball_self C.hr₀))) = 1 := fun k =>
        match k with
        | 0 => by rw [gammaPt_zero_0]; exact hH0_m0
        | 1 => by rw [gammaPt_zero_1]; exact hH0_m1
        | 2 => by rw [gammaPt_zero_2]; exact hH0_m4
      have hcj_ne : cj ≠ 0 := by
        rw [hcj_eq]
        refine mul_ne_zero hα_ne (simple_zero_deriv_gamma_ne_zero C H0 hH0_ne j ?_)
        match j with
        | 0 => exact hH0_m0
        | 1 => exact hH0_m1
        | 2 => exact hH0_m4
      have hGj0 : Gj (p, 0) = 0 := by
        rw [hGj_eq]; dsimp only; rw [hH0_p0, zero_mul, sub_zero]
        have h0j : evalV3 c0v (C.γ j 0 0) (C.γ j 0 1) (C.γ j 0 2) = 0 := by
          dsimp [c0v]; rw [evalV3_fromV3]
          have hpos : 0 < Stage2.divHom 3 H0 hH0_ne (Stage2.ptPlace (gammaPt C j 0 (Metric.mem_ball_self C.hr₀))) := by
            rw [hH0_mbase j]; omega
          exact (Stage2.divHom_ptPlace_pos_iff 3 H0 hH0_ne _ _ _ (gamma_ne_zero C j 0)
            (gamma_on_Qf C j (Metric.mem_ball_self C.hr₀))).mp hpos
        rw [h0j, mul_zero]
      obtain ⟨r1, _, sj, hr1, _, hsj0, hsj_p, _, hsj_strict, _⟩ :=
        holo_implicit_param Gj p 0 Lp cj hLtot hGj0 hcj_ne
      have hsj_cont : ContinuousAt sj p := hsj_strict.continuousAt
      obtain ⟨r2, hr2, hr2_sub⟩ := Metric.mem_nhds_iff.mp
        (hsj_cont.preimage_mem_nhds (by rw [hsj0]; exact Metric.ball_mem_nhds 0 C.hr₀))
      refine ⟨min r1 r2, sj, lt_min hr1 hr2, hsj0, hsj_cont, fun q hq =>
        ⟨hr2_sub (Metric.ball_subset_ball (min_le_right _ _) hq),
         (hsj_p q (Metric.ball_subset_ball (min_le_left _ _) hq)).1⟩⟩
    choose rj sj hrj hsj0 hsj_cont hsj_prop using hG_branch
    let s : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun q j => sj j q
    have hs_cont : ContinuousAt s p := continuousAt_pi.mpr hsj_cont
    have hs_p0 : s p = 0 := by ext j; exact hsj0 j
    -- Step 4: collect all open neighborhood conditions at p!
    have h_rj : { q | ∀ j : Fin 3, q ∈ Metric.ball p (rj j) } ∈ 𝓝 p := by
      have hset : { q | ∀ j : Fin 3, q ∈ Metric.ball p (rj j) } =
          Metric.ball p (rj 0) ∩ (Metric.ball p (rj 1) ∩ Metric.ball p (rj 2)) := by
        ext q
        constructor
        · intro h; exact ⟨h 0, h 1, h 2⟩
        · rintro ⟨h0, h1, h2⟩ j; fin_cases j <;> assumption
      rw [hset]
      exact Filter.inter_mem (Metric.ball_mem_nhds p (hrj 0))
        (Filter.inter_mem (Metric.ball_mem_nhds p (hrj 1)) (Metric.ball_mem_nhds p (hrj 2)))
    have h_c1_ne : { q : Fin 3 → ℂ | evalV3 c1v (q 0) (q 1) (q 2) ≠ 0 } ∈ 𝓝 p := by
      have hc : Continuous (fun q : Fin 3 → ℂ => evalV3 c1v (q 0) (q 1) (q 2)) := by
        unfold evalV3; fun_prop
      exact hc.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hα_ne)
    have h_aj : { q | C.ajLoc (s q) ∈ Metric.ball (0 : Fin 3 → ℂ) A.ε₁ } ∈ 𝓝 p := by
      change s ⁻¹' { t : Fin 3 → ℂ | C.ajLoc t ∈ Metric.ball (0 : Fin 3 → ℂ) A.ε₁ } ∈ 𝓝 p
      exact hs_cont.preimage_mem_nhds (by rw [hs_p0]; exact haj_nhds)
    have hrep_place : ∀ v : Stage2.Place ℂ, ∃ a : Fin 3 → ℂ,
        ∃ ha : (a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0), ∃ hQ : qfPoly (a 0) (a 1) (a 2) = 0,
          Stage2.ptPlace (Stage2.mkPt (a 0) (a 1) (a 2) ha hQ) = v := fun v => by
      obtain ⟨Q, hQv⟩ := exists_ptPlace_complex v
      refine Quotient.inductionOn Q (fun t ht => ?_) hQv
      exact ⟨![t.x, t.y, t.z], t.hne, t.hQ, ht⟩
    choose aR haR_nz haR_Q haR_pl using hrep_place
    have h_q_notR : { q : Fin 3 → ℂ | ∀ v ∈ R.support,
        q 0 * aR v 1 - q 1 * aR v 0 ≠ 0 ∨
        q 0 * aR v 2 - q 2 * aR v 0 ≠ 0 ∨
        q 1 * aR v 2 - q 2 * aR v 1 ≠ 0 } ∈ 𝓝 p := by
      have hfin : ∀ v ∈ R.support, { q : Fin 3 → ℂ |
          q 0 * aR v 1 - q 1 * aR v 0 ≠ 0 ∨
          q 0 * aR v 2 - q 2 * aR v 0 ≠ 0 ∨
          q 1 * aR v 2 - q 2 * aR v 1 ≠ 0 } ∈ 𝓝 p := by
        intro v hv
        have hnp : ¬ ProjEq (p 0) (p 1) (p 2) (aR v 0) (aR v 1) (aR v 2) := by
          intro hpe
          have hpt : P = Stage2.mkPt (aR v 0) (aR v 1) (aR v 2) (haR_nz v) (haR_Q v) :=
            Stage2.mkPt_eq_iff.mpr hpe
          have hpl : Stage2.ptPlace P = v := by rw [hpt]; exact haR_pl v
          have := Finsupp.mem_support_iff.mp hv
          rw [← hpl, hR_P] at this; exact this rfl
        have hmin := (not_projEq_iff_minor_ne_zero (qfSphere_ne_zero hp) (haR_nz v)).mp hnp
        exact (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds
          (isOpen_minor_ne_zero.mem_nhds hmin)
      exact Filter.mem_of_superset ((Filter.biInter_finset_mem R.support).mpr hfin)
        fun q hq v hv => by simp only [Set.mem_iInter] at hq; exact hq v hv
    have hγs_cont : ∀ j : Fin 3, ContinuousAt (fun q => C.γ j (s q j)) p := fun j => by
      rw [continuousAt_pi]; intro i
      exact ContinuousAt.comp (g := fun t => C.γ j t i) (f := fun q => sj j q)
        (by rw [hsj0 j]; exact (C.γ_smooth j i).continuousOn.continuousAt (Metric.ball_mem_nhds 0 C.hr₀))
        (hsj_cont j)
    have hR_base : ∀ j : Fin 3, R (Stage2.ptPlace (gammaPt C j 0 (Metric.mem_ball_self C.hr₀))) = 0 :=
      fun j => match j with
        | 0 => by rw [gammaPt_zero_0]; exact hR_0
        | 1 => by rw [gammaPt_zero_1]; exact hR_1
        | 2 => by rw [gammaPt_zero_2]; exact hR_4
    have hP_ne_base : ∀ j : Fin 3, P ≠ gammaPt C j 0 (Metric.mem_ball_self C.hr₀) :=
      fun j => match j with
        | 0 => by rw [gammaPt_zero_0]; exact hP_ne0
        | 1 => by rw [gammaPt_zero_1]; exact hP_ne1
        | 2 => by rw [gammaPt_zero_2]; exact hP_ne4
    have h_γ_notR : ∀ j : Fin 3, { q : Fin 3 → ℂ | ∀ v ∈ R.support,
        C.γ j (s q j) 0 * aR v 1 - C.γ j (s q j) 1 * aR v 0 ≠ 0 ∨
        C.γ j (s q j) 0 * aR v 2 - C.γ j (s q j) 2 * aR v 0 ≠ 0 ∨
        C.γ j (s q j) 1 * aR v 2 - C.γ j (s q j) 2 * aR v 1 ≠ 0 } ∈ 𝓝 p := by
      intro j
      have hfin : ∀ v ∈ R.support, { q : Fin 3 → ℂ |
          C.γ j (s q j) 0 * aR v 1 - C.γ j (s q j) 1 * aR v 0 ≠ 0 ∨
          C.γ j (s q j) 0 * aR v 2 - C.γ j (s q j) 2 * aR v 0 ≠ 0 ∨
          C.γ j (s q j) 1 * aR v 2 - C.γ j (s q j) 2 * aR v 1 ≠ 0 } ∈ 𝓝 p := by
        intro v hv
        have hnp : ¬ ProjEq (C.γ j 0 0) (C.γ j 0 1) (C.γ j 0 2) (aR v 0) (aR v 1) (aR v 2) := by
          intro hpe
          have hpt : gammaPt C j 0 (Metric.mem_ball_self C.hr₀) =
              Stage2.mkPt (aR v 0) (aR v 1) (aR v 2) (haR_nz v) (haR_Q v) :=
            Stage2.mkPt_eq_iff.mpr hpe
          have hpl : Stage2.ptPlace (gammaPt C j 0 (Metric.mem_ball_self C.hr₀)) = v := by
            rw [hpt]; exact haR_pl v
          have hne0 := Finsupp.mem_support_iff.mp hv
          rw [← hpl] at hne0
          exact hne0 (hR_base j)
        have hmin := (not_projEq_iff_minor_ne_zero (gamma_ne_zero C j 0) (haR_nz v)).mp hnp
        exact ((hγs_cont j).prodMk continuousAt_const).preimage_mem_nhds
          (isOpen_minor_ne_zero.mem_nhds (by simpa [s, hsj0 j] using hmin))
      exact Filter.mem_of_superset ((Filter.biInter_finset_mem R.support).mpr hfin)
        fun q hq v hv => by simp only [Set.mem_iInter] at hq; exact hq v hv
    have h_q_notγ : ∀ j : Fin 3, { q : Fin 3 → ℂ |
        q 0 * C.γ j (s q j) 1 - q 1 * C.γ j (s q j) 0 ≠ 0 ∨
        q 0 * C.γ j (s q j) 2 - q 2 * C.γ j (s q j) 0 ≠ 0 ∨
        q 1 * C.γ j (s q j) 2 - q 2 * C.γ j (s q j) 1 ≠ 0 } ∈ 𝓝 p := by
      intro j
      have hnp : ¬ ProjEq (p 0) (p 1) (p 2) (C.γ j 0 0) (C.γ j 0 1) (C.γ j 0 2) := by
        intro hpe
        exact hP_ne_base j (Stage2.mkPt_eq_iff.mpr hpe)
      have hmin := (not_projEq_iff_minor_ne_zero (qfSphere_ne_zero hp) (gamma_ne_zero C j 0)).mp hnp
      exact (continuousAt_id.prodMk (hγs_cont j)).preimage_mem_nhds
        (isOpen_minor_ne_zero.mem_nhds (by simpa [s, hsj0 j] using hmin))
    have hall_nhds := Filter.inter_mem h_rj (Filter.inter_mem h_c1_ne (Filter.inter_mem h_aj
      (Filter.inter_mem h_q_notR
        (Filter.inter_mem (Filter.inter_mem (h_γ_notR 0) (Filter.inter_mem (h_γ_notR 1) (h_γ_notR 2)))
          (Filter.inter_mem (h_q_notγ 0) (Filter.inter_mem (h_q_notγ 1) (h_q_notγ 2)))))))
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp hall_nhds
    refine ⟨Metric.ball p ρ, Metric.isOpen_ball, Metric.mem_ball_self hρ, fun q hq hqU => ?_⟩
    have hm := hρ_sub hqU
    have hq_rj : ∀ j : Fin 3, q ∈ Metric.ball p (rj j) := hm.1
    have hq_c1 : evalV3 c1v (q 0) (q 1) (q 2) ≠ 0 := hm.2.1
    have hq_aj : C.ajLoc (s q) ∈ Metric.ball (0 : Fin 3 → ℂ) A.ε₁ := hm.2.2.1
    have hq_notR := hm.2.2.2.1
    have hγ_notR : ∀ j : Fin 3, ∀ v ∈ R.support,
        C.γ j (s q j) 0 * aR v 1 - C.γ j (s q j) 1 * aR v 0 ≠ 0 ∨
        C.γ j (s q j) 0 * aR v 2 - C.γ j (s q j) 2 * aR v 0 ≠ 0 ∨
        C.γ j (s q j) 1 * aR v 2 - C.γ j (s q j) 2 * aR v 1 ≠ 0 := fun j => by
      fin_cases j
      · exact hm.2.2.2.2.1.1
      · exact hm.2.2.2.2.1.2.1
      · exact hm.2.2.2.2.1.2.2
    have hq_notγ : ∀ j : Fin 3,
        q 0 * C.γ j (s q j) 1 - q 1 * C.γ j (s q j) 0 ≠ 0 ∨
        q 0 * C.γ j (s q j) 2 - q 2 * C.γ j (s q j) 0 ≠ 0 ∨
        q 1 * C.γ j (s q j) 2 - q 2 * C.γ j (s q j) 1 ≠ 0 := fun j => by
      fin_cases j
      · exact hm.2.2.2.2.2.1
      · exact hm.2.2.2.2.2.2.1
      · exact hm.2.2.2.2.2.2.2
    have hsq_r0 : ∀ j : Fin 3, s q j ∈ Metric.ball 0 C.r₀ := fun j => (hsj_prop j q (hq_rj j)).1
    let Hq : Stage2.V 3 ℂ := toV3 (cq q)
    have hHq_eq : Hq = evalV3 c1v (q 0) (q 1) (q 2) • H0 - evalV3 c0v (q 0) (q 1) (q 2) • H1 := by
      simp only [Hq, cq, toV3_sub, toV3_smul, c0v, c1v, toV3_fromV3]
    have hHq_ne : Hq ≠ 0 := by
      intro h0
      rw [hHq_eq, sub_eq_zero] at h0
      have hc0_ne : evalV3 c0v (q 0) (q 1) (q 2) ≠ 0 := by
        intro hc0; rw [hc0, zero_smul] at h0
        exact hH0_ne ((smul_eq_zero.mp h0).resolve_left hq_c1)
      exact hH1_ind (evalV3 c1v (q 0) (q 1) (q 2) / evalV3 c0v (q 0) (q 1) (q 2)) (by
        have h1 := congrArg ((evalV3 c0v (q 0) (q 1) (q 2))⁻¹ • ·) h0.symm
        rw [inv_smul_smul₀ hc0_ne, smul_smul, inv_mul_eq_div] at h1
        exact h1)
    have hHq_R : R ≤ Stage2.divHom 3 Hq hHq_ne := by
      have hmem : Hq ∈ Stage2.homSpace 3 R := by
        rw [hHq_eq]
        exact (Stage2.homSpace 3 R).sub_mem ((Stage2.homSpace 3 R).smul_mem _ hH0_R)
          ((Stage2.homSpace 3 R).smul_mem _ hH1_R)
      exact hmem hHq_ne
    have hHq_q0 : Stage2.evalV 3 Hq (q 0) (q 1) (q 2) = 0 := by
      dsimp only [Hq]
      rw [evalV_toV3]
      unfold cq evalV3
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hHq_γ0 : ∀ j : Fin 3,
        Stage2.evalV 3 Hq (C.γ j (s q j) 0) (C.γ j (s q j) 1) (C.γ j (s q j) 2) = 0 := fun j => by
      dsimp only [Hq]; rw [evalV_toV3]; exact (hsj_prop j q (hq_rj j)).2
    let Q := ptOfSphere q hq
    let Gpt : Fin 3 → Stage2.QfPoint ℂ := fun j => gammaPt C j (s q j) (hsq_r0 j)
    have hRQ0 : R (Stage2.ptPlace Q) = 0 := by
      by_contra hne0
      have hv : Stage2.ptPlace Q ∈ R.support := Finsupp.mem_support_iff.mpr hne0
      have hpe : ProjEq (q 0) (q 1) (q 2) (aR (Stage2.ptPlace Q) 0)
          (aR (Stage2.ptPlace Q) 1) (aR (Stage2.ptPlace Q) 2) :=
        Stage2.mkPt_eq_iff.mp (Stage2.ptPlace_injective ℂ (haR_pl (Stage2.ptPlace Q)).symm)
      exact (not_projEq_iff_minor_ne_zero (qfSphere_ne_zero hq) (haR_nz _)).mpr (hq_notR _ hv) hpe
    have hRγ0 : ∀ j : Fin 3, R (Stage2.ptPlace (Gpt j)) = 0 := fun j => by
      by_contra hne0
      have hv : Stage2.ptPlace (Gpt j) ∈ R.support := Finsupp.mem_support_iff.mpr hne0
      have hpe : ProjEq (C.γ j (s q j) 0) (C.γ j (s q j) 1) (C.γ j (s q j) 2)
          (aR (Stage2.ptPlace (Gpt j)) 0) (aR (Stage2.ptPlace (Gpt j)) 1)
          (aR (Stage2.ptPlace (Gpt j)) 2) :=
        Stage2.mkPt_eq_iff.mp (Stage2.ptPlace_injective ℂ (haR_pl (Stage2.ptPlace (Gpt j))).symm)
      exact (not_projEq_iff_minor_ne_zero (gamma_ne_zero C j (s q j)) (haR_nz _)).mpr
        (hγ_notR j _ hv) hpe
    have hQ_ne_γ : ∀ j : Fin 3, Stage2.ptPlace Q ≠ Stage2.ptPlace (Gpt j) := fun j hEq => by
      have hpe : ProjEq (q 0) (q 1) (q 2) (C.γ j (s q j) 0) (C.γ j (s q j) 1) (C.γ j (s q j) 2) :=
        Stage2.mkPt_eq_iff.mp (Stage2.ptPlace_injective ℂ hEq)
      exact (not_projEq_iff_minor_ne_zero (qfSphere_ne_zero hq) (gamma_ne_zero C j (s q j))).mpr
        (hq_notγ j) hpe
    have hγ_disj' : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → Stage2.ptPlace (Gpt j₁) ≠ Stage2.ptPlace (Gpt j₂) := by
      intro j₁ j₂ hne hEq
      have hpe : ProjEq (C.γ j₁ (s q j₁) 0) (C.γ j₁ (s q j₁) 1) (C.γ j₁ (s q j₁) 2)
          (C.γ j₂ (s q j₂) 0) (C.γ j₂ (s q j₂) 1) (C.γ j₂ (s q j₂) 2) :=
        Stage2.mkPt_eq_iff.mp (Stage2.ptPlace_injective ℂ hEq)
      rcases hpe with ⟨c, _, hx, hy, hz⟩
      have hdet := C.hdet_noncol (s q) hsq_r0
      apply hdet
      rw [Matrix.det_fin_three]
      match j₁, j₂ with
      | 0, 0 => exact absurd rfl hne
      | 1, 1 => exact absurd rfl hne
      | 2, 2 => exact absurd rfl hne
      | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 =>
        simp only [CanonicalCharts.γ] at hx hy hz
        simp only [Matrix.of_apply]
        rw [hx, hy, hz]; ring
    let Dq : Stage2.Div ℂ :=
      R + Finsupp.single (Stage2.ptPlace Q) 1 +
      Finsupp.single (Stage2.ptPlace (Gpt 0)) 1 +
      Finsupp.single (Stage2.ptPlace (Gpt 1)) 1 +
      Finsupp.single (Stage2.ptPlace (Gpt 2)) 1
    have hDq_le : Dq ≤ Stage2.divHom 3 Hq hHq_ne := by
      intro v
      have hRv := hHq_R v
      have hposQ : 0 < Stage2.divHom 3 Hq hHq_ne (Stage2.ptPlace Q) :=
        (Stage2.divHom_ptPlace_pos_iff 3 Hq hHq_ne (q 0) (q 1) (q 2) (qfSphere_ne_zero hq) hq.2).mpr hHq_q0
      have hposγ : ∀ j : Fin 3, 0 < Stage2.divHom 3 Hq hHq_ne (Stage2.ptPlace (Gpt j)) := fun j =>
        (Stage2.divHom_ptPlace_pos_iff 3 Hq hHq_ne _ _ _ (gamma_ne_zero C j (s q j))
          (gamma_on_Qf C j (hsq_r0 j))).mpr (hHq_γ0 j)
      by_cases hvQ : v = Stage2.ptPlace Q
      · subst hvQ
        simp only [Dq, Finsupp.add_apply, hRQ0, zero_add, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (hQ_ne_γ 0),
          Finsupp.single_eq_of_ne (hQ_ne_γ 1),
          Finsupp.single_eq_of_ne (hQ_ne_γ 2), add_zero]
        omega
      · by_cases hv0 : v = Stage2.ptPlace (Gpt 0)
        · subst hv0
          simp only [Dq, Finsupp.add_apply, hRγ0 0, zero_add, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (hQ_ne_γ 0).symm,
            Finsupp.single_eq_of_ne (hγ_disj' 0 1 (by decide)),
            Finsupp.single_eq_of_ne (hγ_disj' 0 2 (by decide)), add_zero]
          have := hposγ 0; omega
        · by_cases hv1 : v = Stage2.ptPlace (Gpt 1)
          · subst hv1
            simp only [Dq, Finsupp.add_apply, hRγ0 1, zero_add, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (hQ_ne_γ 1).symm,
              Finsupp.single_eq_of_ne (hγ_disj' 0 1 (by decide)).symm,
              Finsupp.single_eq_of_ne (hγ_disj' 1 2 (by decide)), add_zero]
            have := hposγ 1; omega
          · by_cases hv2 : v = Stage2.ptPlace (Gpt 2)
            · subst hv2
              simp only [Dq, Finsupp.add_apply, hRγ0 2, zero_add, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (hQ_ne_γ 2).symm,
                Finsupp.single_eq_of_ne (hγ_disj' 0 2 (by decide)).symm,
                Finsupp.single_eq_of_ne (hγ_disj' 1 2 (by decide)).symm, add_zero]
              have := hposγ 2; omega
            · simp only [Dq, Finsupp.add_apply,
                Finsupp.single_eq_of_ne hvQ,
                Finsupp.single_eq_of_ne hv0,
                Finsupp.single_eq_of_ne hv1,
                Finsupp.single_eq_of_ne hv2, add_zero]
              exact hRv
    have hDq_deg : Stage2.degDiv Dq = 12 := by
      simp only [Dq, map_add, hR_deg, Stage2.degDiv_single, Stage2.placeDeg_ptPlace]; norm_num
    have hDq_eq : Dq = Stage2.divHom 3 Hq hHq_ne :=
      Stage2.eq_of_le_of_degDiv_eq hDq_le (by rw [hDq_deg, Stage2.degDiv_divHom]; norm_num)
    have hprin := Stage2.divHom_sub_mem_Prin 3 Hq H0 hHq_ne hH0_ne
    have hdiff_div : Stage2.divHom 3 Hq hHq_ne - Stage2.divHom 3 H0 hH0_ne =
        ((Finsupp.single (Stage2.ptPlace Q) 1 - Finsupp.single (Stage2.Place.inf .P0) 1) -
         (Finsupp.single (Stage2.ptPlace P) 1 - Finsupp.single (Stage2.Place.inf .P0) 1)) +
        ((Finsupp.single (Stage2.ptPlace (Gpt 0)) 1 +
          Finsupp.single (Stage2.ptPlace (Gpt 1)) 1 +
          Finsupp.single (Stage2.ptPlace (Gpt 2)) 1) -
         (Finsupp.single (Stage2.ptPlace (Stage2.P0_pt ℂ)) 1 +
          Finsupp.single (Stage2.ptPlace (Stage2.P1_pt ℂ)) 1 +
          Finsupp.single (Stage2.ptPlace P4_pt_C) 1)) := by
      rw [← hDq_eq]
      have hH0_sp : Stage2.divHom 3 H0 hH0_ne = R + B0 := by simp only [R]; abel
      rw [hH0_sp]
      simp only [Dq, B0]; abel
    have hsum_zero : (Stage2.jEmb Q - Stage2.jEmb P) + divOfT C (s q) hsq_r0 = 0 := by
      rw [Stage2.jEmb, Stage2.jEmb, divOfT_eq_mkPic0, ← Stage2.mkPic0_sub, ← Stage2.mkPic0_add]
      exact (mkPic0_congr hdiff_div.symm).trans hprin
    have hw_ball : -C.ajLoc (s q) ∈ Metric.ball (0 : Fin 3 → ℂ) A.ε₁ := by
      simpa [Metric.mem_ball, dist_zero_right] using hq_aj
    refine ⟨-C.ajLoc (s q), hw_ball, ?_⟩
    rw [map_neg, complexExp_ajLoc C A (s q) hsq_r0 hq_aj]
    exact eq_neg_of_add_eq_zero_left hsum_zero

/-- Uniform bounded covering radius for all single-point images `jEmb P` (`P : QfPoint ℂ`). -/
theorem complexExp_jEmb_bounded_cover (C : CanonicalCharts) (A : AbelAdditionData C) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ P : Stage2.QfPoint ℂ,
      ∃ v : Fin 3 → ℂ, ‖v‖ ≤ R₀ ∧ complexExp C A v = Stage2.jEmb P := by
  have hloc : ∀ p : qfSphere,
      ∃ U : Set (Fin 3 → ℂ), IsOpen U ∧ p.1 ∈ U ∧
        ∀ q (hq : q ∈ qfSphere), q ∈ U →
          ∃ w ∈ Metric.ball (0 : Fin 3 → ℂ) A.ε₁,
            Stage2.jEmb (ptOfSphere q hq) - Stage2.jEmb (ptOfSphere p.1 p.2) = complexExp C A w :=
    fun p => exists_local_exp_diff_nhds C A p.1 p.2
  choose U hU_open hU_mem hU_diff using hloc
  let Scov : Set (Fin 3 → ℂ) :=
    { p : Fin 3 → ℂ | ∃ hp : p ∈ qfSphere, Stage2.jEmb (ptOfSphere p hp) ∈ Set.range (complexExp C A) }
  have hScov_sub : Scov ⊆ qfSphere := fun _ ⟨hp, _⟩ => hp
  have hScov_open : ∃ O : Set (Fin 3 → ℂ), IsOpen O ∧ Scov = qfSphere ∩ O := by
    refine ⟨⋃ p : qfSphere, if p.1 ∈ Scov then U p else ∅,
      isOpen_iUnion fun p => by by_cases hp : p.1 ∈ Scov <;> simp [hp, hU_open p, isOpen_empty], ?_⟩
    ext q
    constructor
    · rintro ⟨hq, hrg⟩
      refine ⟨hq, Set.mem_iUnion.mpr ⟨⟨q, hq⟩, ?_⟩⟩
      have hqS : q ∈ Scov := ⟨hq, hrg⟩
      simpa [hqS] using hU_mem ⟨q, hq⟩
    · rintro ⟨hq, hmem⟩
      rcases Set.mem_iUnion.mp hmem with ⟨p, hpU⟩
      by_cases hpS : p.1 ∈ Scov
      · simp only [hpS, ↓reduceIte] at hpU
        obtain ⟨_, vp, hvp⟩ := hpS
        obtain ⟨w, _, hw⟩ := hU_diff p q hq hpU
        refine ⟨hq, vp + w, ?_⟩
        rw [map_add, hvp, ← hw]; abel
      · simp only [hpS, ↓reduceIte] at hpU; exact hpU.elim
  have hScov_closed : ∃ Cl : Set (Fin 3 → ℂ), IsClosed Cl ∧ Scov = qfSphere ∩ Cl := by
    let O' : Set (Fin 3 → ℂ) := ⋃ p : qfSphere, if p.1 ∉ Scov then U p else ∅
    have hO'_open : IsOpen O' :=
      isOpen_iUnion fun p => by by_cases hp : p.1 ∉ Scov <;> simp [hp, hU_open p, isOpen_empty]
    refine ⟨O'ᶜ, hO'_open.isClosed_compl, ?_⟩
    ext q
    constructor
    · intro hqS
      refine ⟨hScov_sub hqS, fun hqO' => ?_⟩
      rcases Set.mem_iUnion.mp hqO' with ⟨p, hpU⟩
      by_cases hpS : p.1 ∈ Scov
      · simp only [hpS, not_true_eq_false, ↓reduceIte] at hpU; exact hpU.elim
      · simp only [hpS, not_false_eq_true, ↓reduceIte] at hpU
        obtain ⟨hq, vq, hvq⟩ := hqS
        obtain ⟨w, _, hw⟩ := hU_diff p q hq hpU
        apply hpS
        refine ⟨p.2, vq - w, ?_⟩
        rw [map_sub, hvq, ← hw]; abel
    · rintro ⟨hq, hnotO'⟩
      by_contra hq_not
      apply hnotO'
      refine Set.mem_iUnion.mpr ⟨⟨q, hq⟩, ?_⟩
      simpa [hq_not] using hU_mem ⟨q, hq⟩
  have hScov_inv : ∀ p ∈ Scov, ∀ ζ : ℂ, ‖ζ‖ = 1 → ζ • p ∈ Scov := by
    rintro p ⟨hp, v, hv⟩ ζ hζ
    refine ⟨smul_mem_qfSphere hp hζ, v, ?_⟩
    rw [ptOfSphere_smul hp hζ, hv]
  have hP0_mem : (![1, 0, 0] : Fin 3 → ℂ) ∈ Scov := by
    have hP0_sph : (![1, 0, 0] : Fin 3 → ℂ) ∈ qfSphere := ⟨by norm_num, by unfold qfPoly; norm_num⟩
    refine ⟨hP0_sph, 0, ?_⟩
    have hpt : ptOfSphere ![1, 0, 0] hP0_sph = Stage2.P0_pt ℂ := rfl
    rw [hpt, Stage2.jEmb_P0, map_zero]
  have hScov_all : Scov = qfSphere := by
    rcases qfSphere_clopen_invariant_eq_empty_or_univ hScov_sub hScov_open hScov_closed hScov_inv with h0 | hall
    · rw [h0] at hP0_mem; exact hP0_mem.elim
    · exact hall
  have hv_ex : ∀ p : qfSphere, ∃ v : Fin 3 → ℂ, complexExp C A v = Stage2.jEmb (ptOfSphere p.1 p.2) := by
    intro p
    have hpS : p.1 ∈ Scov := hScov_all.symm ▸ p.2
    obtain ⟨_, v, hv⟩ := hpS
    exact ⟨v, hv⟩
  choose vp hvp using hv_ex
  have hcov : qfSphere ⊆ ⋃ p : qfSphere, U p := fun q hq =>
    Set.mem_iUnion.mpr ⟨⟨q, hq⟩, hU_mem ⟨q, hq⟩⟩
  obtain ⟨t, ht_cov⟩ := qfSphere_isCompact.elim_finite_subcover U hU_open hcov
  let R₀ : ℝ := ∑ p ∈ t, (‖vp p‖ + A.ε₁)
  have hR0_nn : 0 ≤ R₀ := Finset.sum_nonneg fun p _ => by linarith [norm_nonneg (vp p), A.hε₁_pos]
  refine ⟨R₀, hR0_nn, fun P => ?_⟩
  have hex_q : ∃ q : Fin 3 → ℂ, ∃ hq : q ∈ qfSphere, ptOfSphere q hq = P := by
    refine Quotient.inductionOn P fun x => ?_
    let s : ℝ := ‖x.x‖ ^ 2 + ‖x.y‖ ^ 2 + ‖x.z‖ ^ 2
    have hs_pos : 0 < s := by
      rcases x.hne with h | h | h
      · have := norm_pos_iff.mpr h; dsimp [s]; nlinarith [sq_nonneg ‖x.y‖, sq_nonneg ‖x.z‖]
      · have := norm_pos_iff.mpr h; dsimp [s]; nlinarith [sq_nonneg ‖x.x‖, sq_nonneg ‖x.z‖]
      · have := norm_pos_iff.mpr h; dsimp [s]; nlinarith [sq_nonneg ‖x.x‖, sq_nonneg ‖x.y‖]
    let c : ℂ := ((Real.sqrt s)⁻¹ : ℝ)
    have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hs_pos).ne')
    let q : Fin 3 → ℂ := ![c * x.x, c * x.y, c * x.z]
    have hq_sph : q ∈ qfSphere := by
      refine ⟨?_, ?_⟩
      · simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          norm_mul, c, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hs_pos)), mul_pow, inv_pow,
          Real.sq_sqrt hs_pos.le]
        have : s⁻¹ * ‖x.x‖ ^ 2 + s⁻¹ * ‖x.y‖ ^ 2 + s⁻¹ * ‖x.z‖ ^ 2 = s⁻¹ * s := by dsimp [s]; ring
        rw [this, inv_mul_cancel₀ hs_pos.ne']
      · simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hhom : qfPoly (c * x.x) (c * x.y) (c * x.z) = c ^ 4 * qfPoly x.x x.y x.z := by
          unfold qfPoly; ring
        rw [hhom, x.hQ, mul_zero]
    refine ⟨q, hq_sph, ?_⟩
    unfold ptOfSphere
    exact Quotient.sound ⟨c, hc_ne, rfl, rfl, rfl⟩
  obtain ⟨q, hq, hqP⟩ := hex_q
  have hmem := ht_cov hq
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨p, hpt, hqUp⟩ := hmem
  obtain ⟨w, hw_ball, hw_eq⟩ := hU_diff p q hq hqUp
  refine ⟨vp p + w, ?_, ?_⟩
  · have hwn : ‖w‖ < A.ε₁ := by simpa [Metric.mem_ball, dist_zero_right] using hw_ball
    have hle1 : ‖vp p + w‖ ≤ ‖vp p‖ + A.ε₁ := le_trans (norm_add_le _ _) (by linarith)
    have hle2 : ‖vp p‖ + A.ε₁ ≤ R₀ :=
      Finset.single_le_sum (f := fun p' => ‖vp p'‖ + A.ε₁)
        (fun p' _ => by linarith [norm_nonneg (vp p'), A.hε₁_pos]) hpt
    exact le_trans hle1 hle2
  · rw [map_add, hvp p, ← hw_eq, hqP]; abel

/-- **Bounded Covering Radius Theorem for `complexExp`**: there exists `R ≥ 0` such that
every class `x : Stage2.Pic0 ℂ` has a preimage `v : Fin 3 → ℂ` with `‖v‖ ≤ R`. -/
theorem complexExp_bounded_cover (C : CanonicalCharts) (A : AbelAdditionData C) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : Stage2.Pic0 ℂ, ∃ v : Fin 3 → ℂ, ‖v‖ ≤ R ∧ complexExp C A v = x := by
  obtain ⟨R₀, hR0, hcov0⟩ := complexExp_jEmb_bounded_cover C A
  refine ⟨3 * R₀, by linarith, fun x => ?_⟩
  obtain ⟨Q₁, Q₂, Q₃, rfl⟩ := exists_three_jEmb_eq x
  obtain ⟨v₁, hv₁, he₁⟩ := hcov0 Q₁
  obtain ⟨v₂, hv₂, he₂⟩ := hcov0 Q₂
  obtain ⟨v₃, hv₃, he₃⟩ := hcov0 Q₃
  refine ⟨v₁ + v₂ + v₃, ?_, ?_⟩
  · have h1 := norm_add_le (v₁ + v₂) v₃
    have h2 := norm_add_le v₁ v₂
    linarith
  · rw [map_add, map_add, he₁, he₂, he₃]

theorem complexExp_surjective (C : CanonicalCharts) (A : AbelAdditionData C) :
    Function.Surjective (complexExp C A) := fun x => by
  obtain ⟨_, _, hcov⟩ := complexExp_bounded_cover C A
  obtain ⟨v, _, hv⟩ := hcov x
  exact ⟨v, hv⟩

/-! ## 5. Canonical Packaged Exports for `Stage3/ComplexAbelJacobi.lean` -/

/-- Canonical choice of `CanonicalCharts` around `(P₀, P₁, P₄)`. -/
noncomputable def canonCharts : CanonicalCharts :=
  Classical.choice exists_canonicalCharts

/-- Canonical choice of `AbelAdditionData canonCharts`. -/
noncomputable def canonAbelData : AbelAdditionData canonCharts :=
  Classical.choice (exists_abelAdditionData canonCharts)

/-- Canonical complex Abel-Jacobi exponential homomorphism `ℂ³ →+ Pic0 ℂ`. -/
noncomputable def complexExp_canon : (Fin 3 → ℂ) →+ Stage2.Pic0 ℂ :=
  complexExp canonCharts canonAbelData

theorem complexExp_canon_eq_divOfT {v : Fin 3 → ℂ}
    (hv : v ∈ Metric.ball (0 : Fin 3 → ℂ) canonAbelData.ε₁) :
    complexExp_canon v =
      divOfT canonCharts (canonCharts.ajInv v) (fun j => canonCharts.hajInv_ball v
        (Metric.ball_subset_ball (by linarith [canonAbelData.hε₁_pos, canonAbelData.hε₁_le]) hv) j) :=
  complexExp_eq_divOfT canonCharts canonAbelData hv

theorem complexExp_canon_ajLoc (t : Fin 3 → ℂ)
    (ht : ∀ j, t j ∈ Metric.ball 0 canonCharts.r₀)
    (hm : canonCharts.ajLoc t ∈ Metric.ball (0 : Fin 3 → ℂ) canonAbelData.ε₁) :
    complexExp_canon (canonCharts.ajLoc t) = divOfT canonCharts t ht :=
  complexExp_ajLoc canonCharts canonAbelData t ht hm

theorem complexExp_canon_discrete_ker :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Fin 3 → ℂ, complexExp_canon v = 0 → ‖v‖ < δ → v = 0 :=
  complexExp_discrete_ker canonCharts canonAbelData

theorem complexExp_canon_bounded_cover :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : Stage2.Pic0 ℂ, ∃ v : Fin 3 → ℂ, ‖v‖ ≤ R ∧ complexExp_canon v = x :=
  complexExp_bounded_cover canonCharts canonAbelData

theorem complexExp_canon_surjective :
    Function.Surjective complexExp_canon :=
  complexExp_surjective canonCharts canonAbelData

end BdmtvSplitCartan13.Stage3
