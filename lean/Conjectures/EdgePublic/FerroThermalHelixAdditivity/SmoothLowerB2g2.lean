import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothLowerB2g

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy
open FerroSpinGap hiding R X tip V card_X R_pos V_eq_R_pow

/-!
Window lower bound Case B2, Part 7b:
`site_block_proj_W_lower` assembling `site_hopf_bounds` and the `SmoothLowerB2g` helpers.
-/

namespace FerroHelix

section LowerB2g2

private lemma b2g2_swap_comm_eq {α : Type*} [d1 : DecidableEq α] [d2 : DecidableEq α] (a b w : α) :
    @Equiv.swap α d1 a b w = @Equiv.swap α d2 b a w := by
  by_cases h1 : w = a
  · subst h1; by_cases h2 : w = b <;> simp [Equiv.swap_apply_def, h2]
  · by_cases h2 : w = b <;> simp [Equiv.swap_apply_def, h1, h2]

private lemma b2g2_hcross_edge_le {l m z r K p : ℕ}
    (hzm : z * m + r = l + 3) (hm1 : 1 ≤ m) (hz64 : 64 ≤ z)
    (deg : Fin z × Fin z × Fin z → ℕ)
    (hdeg_le : ∀ j, deg j ≤ K)
    (hk_fit : 2 * K + 1 ≤ m ^ 3)
    {x C0 εh δct : ℝ} (hx0 : 0 ≤ x) (hx_hi : x ≤ 1 / 2)
    (hεh : 0 < εh) (hεh1 : εh ≤ 1 / 4) (hδct : 0 < δct) (hδct1 : δct ≤ 1 / 4)
    (φ : ∀ j : Fin z × Fin z × Fin z, Finset (X (rectBox (fun _ => m))) → ℝ)
    (hsupp : ∀ j S, S.card ≠ deg j → φ j S = 0)
    (hmass_pos : ∀ j, 0 < ∑ S, φ j S ^ 2)
    (e : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l))
    (q : ℝ × ℝ × ℝ)
    (hv_half : vNorm q.1 q.2.1 ≤ 1 / 2)
    (hschur : 4 * (K : ℝ) * (m : ℝ) ^ 3 * vNorm q.1 q.2.1 ^ 2 ≤ δct ^ 2)
    (hP1_2m : (1 + 4 * (m : ℝ) ^ 3 * vNorm q.1 q.2.1 ^ 2) ^ (2 * K) ≤ (1 + 4 * (m : ℝ) ^ 3 * (C0 / Real.sqrt (V (torus l) : ℝ)) ^ 2) ^ (2 * K))
    (htw_e : ‖ωSite l e.1 - ωSite l (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e)‖ ^ 2 = 2 * (if e.2 = 0 then FerroSpinGap.gap l else 0))
    (hgap_nn : 0 ≤ FerroSpinGap.gap l) (hsmall_gap : FerroSpinGap.gap l ≤ 1 / 2)
    (hcoeff_bd : (1 + εh) ^ 4 / (1 - εh) ^ 4 ≤ 1 + 12 * εh)
    (hpoly_lo : ∀ y : X (torus l), 1 - εh ≤ ‖polyF x (ωSite l y) q.1 q.2.1 q.2.2‖) :
    let toX : Fin z × Fin z × Fin z → X (rectBox (fun _ => m)) → X (torus l) :=
      fun ⟨j0, j1, j2⟩ u t =>
        (((if t = 0 then j0.val else if t = 1 then j1.val else j2.val) * m + (u t).val : ℕ) : ZMod (l + 3))
    let P := mkSlabPartGen l m z r hzm hm1 (by omega) deg (fun j => by have := hdeg_le j; omega)
    let φ_all : ∀ i : P.Idx, Finset (P.site i) → ℝ := fun i => match i with
      | Sum.inl j => φ j
      | Sum.inr _ => fun S => if S = ∅ then 1 else 0
    let ψ : CState l := P.prodState (fun i =>
      actSiteAll (fun a => rotMat x (ωSite l (P.equiv ⟨i, a⟩))) (fun S => (φ_all i S : ℂ)))
    let mB : Fin z × Fin z × Fin z → ℝ := fun j => ∑ S, φ j S ^ 2
    let mTot : ℝ := ∏ j, mB j
    let Fcube : Fin z × Fin z × Fin z → ℝ → ℝ → ℝ → ℂ := fun j α β γ =>
      let φRj := actSiteAll (fun u => rotMat x (ωSite l (toX j u))) (fun S => (φ j S : ℂ))
      cinnerB φRj (actAllB (su2 α β γ) φRj)
    let Rem := {y : X (torus l) // ∃ t : Fin 3, z * m ≤ (y t).val}
    let Frem : ℝ → ℝ → ℝ → ℂ := fun α β γ => ∏ y : Rem, polyF x (ωSite l y.1) α β γ
    let Gall : ℝ → ℝ → ℝ → ℂ := fun α β γ =>
      (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) * (∏ j, Fcube j α β γ) * Frem α β γ
    let Vn : ℝ := (V (torus l) : ℝ)
    let t : ℝ := x * (1 - x) * FerroSpinGap.gap l
    let gE : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l) → ℝ → ℝ → ℝ → ℂ := fun e α β γ =>
      (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
        ((1 / 2 : ℂ) * (cinner ψ (actAll (su2 α β γ) ψ) -
          cinner ψ (actAll (su2 α β γ) (swapState e.1 (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) ψ))))
    let tE : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l) → ℝ := fun e =>
      if e.2 = 0 then t else 0
    let occAt : ∀ (j : Fin z × Fin z × Fin z) (u : X (rectBox (fun _ => m))), ℝ := fun j u =>
      ∑ S ∈ Finset.univ.filter (fun S : Finset (X (rectBox (fun _ => m))) => u ∈ S), φ j S ^ 2
    let P1 : ℝ := (1 + 4 * (m : ℝ) ^ 3 * (C0 / Real.sqrt Vn) ^ 2) ^ (2 * K)
    ‖star (su2 q.1 q.2.1 q.2.2 0 0)‖ ^ (V (torus l) - 2 * p) *
      (∏ y : X (torus l), ‖polyF x (ωSite l y) q.1 q.2.1 q.2.2‖) * mTot * P1 ≤
      (1 + εh) ^ 2 * (Gall q.1 q.2.1 q.2.2).re →
    ‖(∏ j, Fcube j q.1 q.2.1 q.2.2) * Frem q.1 q.2.1 q.2.2‖ ≤
      (1 + εh) * (∏ y : X (torus l), ‖polyF x (ωSite l y) q.1 q.2.1 q.2.2‖) * mTot →
    (∀ j, (1 - εh) * (∏ u : X (rectBox (fun _ => m)), ‖polyF x (ωSite l (toX j u)) q.1 q.2.1 q.2.2‖) * mB j ≤
        ‖Fcube j q.1 q.2.1 q.2.2‖) →
    ∀ (i1' i2' : P.Idx) (hne' : i1' ≠ i2') (u1' : P.site i1') (u2' : P.site i2'),
      P.equiv ⟨i1', u1'⟩ = e.1 ∧ P.equiv ⟨i2', u2'⟩ = Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e ∨
      P.equiv ⟨i1', u1'⟩ = Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e ∧ P.equiv ⟨i2', u2'⟩ = e.1 →
      let mFn : P.Idx → ℝ := fun i => match i with | Sum.inl j => mB j | Sum.inr _ => 1
      let oFn : ∀ i : P.Idx, P.site i → ℝ := fun i u => match i, u with | Sum.inl j, u => occAt j u | Sum.inr _, _ => 0
      ‖gE e q.1 q.2.1 q.2.2‖ ≤
        (1 + 12 * εh) * ((1 + 3 * δct) * (tE e + (1 / 2 : ℝ) * (oFn i1' u1' / mFn i1' + oFn i2' u2' / mFn i2'))) * (Gall q.1 q.2.1 q.2.2).re := by
  intro toX P φ_all ψ mB mTot Fcube Rem Frem Gall Vn t gE tE occAt P1 hcoeff_fac hFprod_hi hFcube_lo i1' i2' hne' u1' u2' hpair mFn oFn
  let m1' : ℝ := mFn i1'
  let m2' : ℝ := mFn i2'
  let o1' : ℝ := oFn i1' u1'
  let o2' : ℝ := oFn i2' u2'
  letI : ∀ i : P.Idx, Fintype (P.site i) := P.fintypeSite
  letI : ∀ i : P.Idx, DecidableEq (P.site i) := P.decEqSite
  letI : ∀ j : Fin z × Fin z × Fin z, Fintype (P.site (Sum.inl j)) :=
    fun _ => (inferInstance : Fintype (X (rectBox (fun _ => m))))
  letI : ∀ j : Fin z × Fin z × Fin z, DecidableEq (P.site (Sum.inl j)) :=
    fun _ => (inferInstance : DecidableEq (X (rectBox (fun _ => m))))
  letI : ∀ y : {y : X (torus l) // ∃ t : Fin 3, z * m ≤ (y t).val}, Fintype (P.site (Sum.inr y)) :=
    fun _ => (inferInstance : Fintype Unit)
  letI : ∀ y : {y : X (torus l) // ∃ t : Fin 3, z * m ≤ (y t).val}, DecidableEq (P.site (Sum.inr y)) :=
    fun _ => (inferInstance : DecidableEq Unit)
  let φR : ∀ i : P.Idx, Finset (P.site i) → ℂ := fun i =>
    actSiteAll (fun a => rotMat x (ωSite l (P.equiv ⟨i, a⟩))) (fun S => (φ_all i S : ℂ))
  let U1' := {u : P.site i1' // u ≠ u1'}
  let U2' := {u : P.site i2' // u ≠ u2'}
  have hx1' : x ≤ 1 := hx_hi.trans (by norm_num)
  have h1e_pos : 0 < 1 - εh := by linarith
  have hpf_pos : ∀ y : X (torus l), 0 < ‖polyF x (ωSite l y) q.1 q.2.1 q.2.2‖ :=
    fun y => lt_of_lt_of_le h1e_pos (hpoly_lo y)
  have hm_pos : ∀ j, 0 < mB j := hmass_pos
  have hmTot_pos : 0 < mTot := Finset.prod_pos fun j _ => hm_pos j
  have hgap_e_nn : 0 ≤ (if e.2 = 0 then FerroSpinGap.gap l else 0) := by split_ifs <;> linarith
  have hgap_e_half : (if e.2 = 0 then FerroSpinGap.gap l else 0) ≤ 1 / 2 := by split_ifs <;> linarith
  have hcard_cube : ∀ j : Fin z × Fin z × Fin z, Fintype.card (P.site (Sum.inl j)) = m ^ 3 := fun _ => by
    change Fintype.card (Fin 3 → Fin m) = m ^ 3
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hFcube_eq : ∀ j α β γ, cinnerB (φR (Sum.inl j)) (actAllB (su2 α β γ) (φR (Sum.inl j))) = Fcube j α β γ :=
    fun _ _ _ _ => rfl
  have hFcube_pos : ∀ j, 0 < ‖Fcube j q.1 q.2.1 q.2.2‖ := fun j =>
    lt_of_lt_of_le (mul_pos (mul_pos h1e_pos (Finset.prod_pos fun _ _ => hpf_pos _)) (hm_pos j)) (hFcube_lo j)
  have hrem_eq_pf : ∀ y : Rem, ‖cinnerB (φR (Sum.inr y)) (actAllB (su2 q.1 q.2.1 q.2.2) (φR (Sum.inr y)))‖ =
      ‖polyF x (ωSite l y.1) q.1 q.2.1 q.2.2‖ := fun y => by
    have h1 : φR (Sum.inr y) = actSiteAll (fun _ : Unit => rotMat x (ωSite l y.1)) (fun S : Finset Unit => if S = ∅ then 1 else 0) := by
      dsimp only [φR, φ_all]
      refine congrArg (actSiteAll (fun _ : Unit => rotMat x (ωSite l y.1))) (funext fun S => ?_)
      by_cases hS : S = ∅
      · rw [ite_eq_left hS]; change (1 : ℂ) = if S = ∅ then 1 else 0; rw [ite_eq_left hS]
      · rw [ite_eq_right hS]; change (0 : ℂ) = if S = ∅ then 1 else 0; rw [ite_eq_right hS]
    exact congrArg norm ((congrArg₂ cinnerB h1 (congrArg (actAllB (su2 q.1 q.2.1 q.2.2)) h1)).trans
      (rem_site_quad_eq_polyF hx0 hx1' (ωSite_norm l y.1) q.1 q.2.1 q.2.2))
  have hrem_prod_eq : ∏ y : Rem, ‖cinnerB (φR (Sum.inr y)) (actAllB (su2 q.1 q.2.1 q.2.2) (φR (Sum.inr y)))‖ =
      ‖Frem q.1 q.2.1 q.2.2‖ := by
    dsimp [Frem]; rw [norm_prod]; exact Finset.prod_congr rfl fun y _ => hrem_eq_pf y
  have hprod_all_norm : ∏ i : P.Idx, ‖cinnerB (φR i) (actAllB (su2 q.1 q.2.1 q.2.2) (φR i))‖ =
      ‖(∏ j, Fcube j q.1 q.2.1 q.2.2) * Frem q.1 q.2.1 q.2.2‖ := by
    let f : P.Idx → ℝ := fun i => ‖cinnerB (φR i) (actAllB (su2 q.1 q.2.1 q.2.2) (φR i))‖
    have hsp : (∏ i : P.Idx, f i) = (∏ j : Fin z × Fin z × Fin z, f (Sum.inl j)) * (∏ y : Rem, f (Sum.inr y)) :=
      Fintype.prod_sum_type f
    change (∏ i : P.Idx, f i) = _
    rw [hsp, show (∏ y : Rem, f (Sum.inr y)) = ‖Frem q.1 q.2.1 q.2.2‖ from hrem_prod_eq, norm_mul]
    congr 1; rw [norm_prod]
    exact Finset.prod_congr rfl fun j _ => congrArg norm (hFcube_eq j q.1 q.2.1 q.2.2)
  have hGall_nn : 0 ≤ (Gall q.1 q.2.1 q.2.2).re := by
    have hP1_pos : 0 < P1 := pow_pos (by positivity) _
    have hnn : 0 ≤ ‖star (su2 q.1 q.2.1 q.2.2 0 0)‖ ^ (V (torus l) - 2 * p) *
        (∏ y : X (torus l), ‖polyF x (ωSite l y) q.1 q.2.1 q.2.2‖) * mTot * P1 := by
      exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)) hmTot_pos.le) hP1_pos.le
    have h1ep : 0 < (1 + εh) ^ 2 := by positivity
    nlinarith only [hcoeff_fac, hnn, h1ep]
  have hrat_frac := fun a ha => b2g_hrat_frac hεh hεh1 hcoeff_bd hGall_nn a ha
  have hsw_pair : swapState e.1 (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) ψ =
      swapState (P.equiv ⟨i1', u1'⟩) (P.equiv ⟨i2', u2'⟩) ψ := by
    rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
    · rw [ha, hb]; funext A; dsimp only [swapState]
      exact congrArg ψ (Finset.image_congr fun w _ => b2g2_swap_comm_eq _ _ w)
  have htw_pair : ‖ωSite l (P.equiv ⟨i1', u1'⟩) - ωSite l (P.equiv ⟨i2', u2'⟩)‖ ^ 2 =
      2 * (if e.2 = 0 then FerroSpinGap.gap l else 0) := by
    rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]; exact htw_e
    · rw [ha, hb, norm_sub_rev]; exact htw_e
  have hcross_eq := cinner_cross_swap_eq P i1' i2' hne' u1' u2' hx0 hx1' (ωSite l) (ωSite_norm l) φ_all q.1 q.2.1 q.2.2
  have hker := cross_edge_kernel_le u1' u2' hx0 hx_hi (fun u => ωSite l (P.equiv ⟨i1', u⟩)) (fun _ => ωSite_norm l _)
    (fun u => ωSite l (P.equiv ⟨i2', u⟩)) (fun _ => ωSite_norm l _)
    (α := q.1) (β := q.2.1) (γ := q.2.2)
    (k1 := P.deg i1') (k2 := P.deg i2') (K := K) (M := m ^ 3)
    (by cases i1' with | inl j => exact hdeg_le j | inr _ => exact Nat.zero_le _)
    (by cases i2' with | inl j => exact hdeg_le j | inr _ => exact Nat.zero_le _)
    (by cases i1' with | inl j => exact (hcard_cube j).le | inr _ => change Fintype.card Unit ≤ m ^ 3; simp; exact pow_pos (by omega : 0 < m) 3)
    (by cases i2' with | inl j => exact (hcard_cube j).le | inr _ => change Fintype.card Unit ≤ m ^ 3; simp; exact pow_pos (by omega : 0 < m) 3)
    (φ_all i1')
    (by intro S hS; cases i1' with | inl j => exact hsupp j S hS | inr _ => dsimp only [φ_all]; rw [ite_eq_right (fun h => hS (by rw [h]; exact Finset.card_empty))])
    (φ_all i2')
    (by intro S hS; cases i2' with | inl j => exact hsupp j S hS | inr _ => dsimp only [φ_all]; rw [ite_eq_right (fun h => hS (by rw [h]; exact Finset.card_empty))])
    hv_half hδct hδct1 hgap_e_nn hgap_e_half (by push_cast; exact hschur) htw_pair
  have hm1_eq : (∑ S : Finset (P.site i1'), φ_all i1' S ^ 2) = m1' := by
    cases i1' with | inl _ => rfl | inr _ => simp [φ_all, m1', mFn]
  have hm2_eq : (∑ S : Finset (P.site i2'), φ_all i2' S ^ 2) = m2' := by
    cases i2' with | inl _ => rfl | inr _ => simp [φ_all, m2', mFn]
  have ho1_eq : (∑ S ∈ Finset.univ.filter (fun S : Finset (P.site i1') => u1' ∈ S), φ_all i1' S ^ 2) = o1' := by
    cases i1' with
    | inl _ => rfl
    | inr _ => exact Finset.sum_eq_zero fun S hS => by simp [φ_all, Finset.ne_empty_of_mem (Finset.mem_filter.mp hS).2]
  have ho2_eq : (∑ S ∈ Finset.univ.filter (fun S : Finset (P.site i2') => u2' ∈ S), φ_all i2' S ^ 2) = o2' := by
    cases i2' with
    | inl _ => rfl
    | inr _ => exact Finset.sum_eq_zero fun S hS => by simp [φ_all, Finset.ne_empty_of_mem (Finset.mem_filter.mp hS).2]
  have hm1_pos : 0 < m1' := by cases i1' with | inl j => exact hm_pos j | inr _ => norm_num [m1', mFn]
  have hm2_pos : 0 < m2' := by cases i2' with | inl j => exact hm_pos j | inr _ => norm_num [m2', mFn]
  let mFn : P.Idx → ℝ := fun i => match i with | Sum.inl j => mB j | Sum.inr _ => 1
  have hblk_lo : ∀ (i' : P.Idx) (u' : P.site i'),
      (1 - εh) ^ 2 * (∏ a : P.site i', ‖polyF x (ωSite l (P.equiv ⟨i', a⟩)) q.1 q.2.1 q.2.2‖) * mFn i' ≤
      ‖@cinnerB (P.site i') (P.fintypeSite i') (φR i')
          (@actAllB (P.site i') (P.fintypeSite i') (P.decEqSite i') (su2 q.1 q.2.1 q.2.2) (φR i'))‖ *
        ‖polyF x (ωSite l (P.equiv ⟨i', u'⟩)) q.1 q.2.1 q.2.2‖ := fun i' => by
    cases i' with
    | inl j =>
      intro u'
      have hF' : ‖@cinnerB (P.site (Sum.inl j)) (P.fintypeSite (Sum.inl j)) (φR (Sum.inl j))
          (@actAllB (P.site (Sum.inl j)) (P.fintypeSite (Sum.inl j)) (P.decEqSite (Sum.inl j)) (su2 q.1 q.2.1 q.2.2) (φR (Sum.inl j)))‖ =
          ‖Fcube j q.1 q.2.1 q.2.2‖ := congrArg norm (by convert hFcube_eq j q.1 q.2.1 q.2.2)
      rw [hF']
      have h1 := mul_le_mul (hFcube_lo j) (hpoly_lo (P.equiv ⟨Sum.inl j, u'⟩)) h1e_pos.le (hFcube_pos j).le
      have hLHS : ((1 - εh) ^ 2 * (∏ a : P.site (Sum.inl j), ‖polyF x (ωSite l (P.equiv ⟨Sum.inl j, a⟩)) q.1 q.2.1 q.2.2‖)) * mFn (Sum.inl j) =
          ((1 - εh) * (∏ a : X (rectBox (fun _ => m)), ‖polyF x (ωSite l (toX j a)) q.1 q.2.1 q.2.2‖) * mB j) * (1 - εh) := by
        have hp_eq : (@Finset.prod (P.site (Sum.inl j)) ℝ _ (@Finset.univ _ (P.fintypeSite (Sum.inl j)))
            (fun a => ‖polyF x (ωSite l (P.equiv ⟨Sum.inl j, a⟩)) q.1 q.2.1 q.2.2‖)) =
            ∏ a : X (rectBox (fun _ => m)), ‖polyF x (ωSite l (toX j a)) q.1 q.2.1 q.2.2‖ :=
          Finset.prod_congr (by ext a; exact ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩) fun _ _ => rfl
        change ((1 - εh) ^ 2 * (@Finset.prod (P.site (Sum.inl j)) ℝ _ (@Finset.univ _ (P.fintypeSite (Sum.inl j)))
            (fun a => ‖polyF x (ωSite l (P.equiv ⟨Sum.inl j, a⟩)) q.1 q.2.1 q.2.2‖))) * mB j = _
        rw [hp_eq]; ring
      exact hLHS.le.trans h1
    | inr y =>
      intro u'
      have hp1 : (@Finset.prod (P.site (Sum.inr y)) ℝ _ (@Finset.univ _ (P.fintypeSite (Sum.inr y)))
          (fun a => ‖polyF x (ωSite l (P.equiv ⟨Sum.inr y, a⟩)) q.1 q.2.1 q.2.2‖)) =
          ‖polyF x (ωSite l y.1) q.1 q.2.1 q.2.2‖ :=
        Finset.prod_eq_single (a := (() : Unit))
          (fun b _ hb => absurd (show b = () by cases b; rfl) hb)
          (fun h => absurd (@Finset.mem_univ _ (P.fintypeSite (Sum.inr y)) _) h)
      have hR' : ‖@cinnerB (P.site (Sum.inr y)) (P.fintypeSite (Sum.inr y)) (φR (Sum.inr y))
          (@actAllB (P.site (Sum.inr y)) (P.fintypeSite (Sum.inr y)) (P.decEqSite (Sum.inr y)) (su2 q.1 q.2.1 q.2.2) (φR (Sum.inr y)))‖ =
          ‖polyF x (ωSite l y.1) q.1 q.2.1 q.2.2‖ := by convert hrem_eq_pf y
      rw [hR', hp1]
      change (1 - εh) ^ 2 * ‖polyF x (ωSite l y.1) q.1 q.2.1 q.2.2‖ * 1 ≤ _
      rw [mul_one]
      have h1 := mul_le_mul_of_nonneg_left (hpoly_lo (P.equiv ⟨Sum.inr y, u'⟩)) (hpf_pos y.1).le
      have h2 : (1 - εh) ^ 2 ≤ 1 - εh := by nlinarith only [hεh, hεh1]
      have h3 := mul_le_mul_of_nonneg_right h2 (hpf_pos y.1).le
      linarith only [h1, h3]
  have hrest_fac : (∏ i ∈ (Finset.univ.erase i1').erase i2', ‖cinnerB (φR i) (actAllB (su2 q.1 q.2.1 q.2.2) (φR i))‖) *
      (∏ u : U1', ‖polyF x (ωSite l (P.equiv ⟨i1', u.1⟩)) q.1 q.2.1 q.2.2‖) *
      (∏ u : U2', ‖polyF x (ωSite l (P.equiv ⟨i2', u.1⟩)) q.1 q.2.1 q.2.2‖) * m1' * m2' ≤
      ((1 + εh) / (1 - εh) ^ 4) * (∏ y : X (torus l), ‖polyF x (ωSite l y) q.1 q.2.1 q.2.2‖) * mTot := by
    have hres := b2g_cross_rest_fac (site := P.site)
      (fun i => ‖@cinnerB (P.site i) (P.fintypeSite i) (φR i)
        (@actAllB (P.site i) (P.fintypeSite i) (P.decEqSite i) (su2 q.1 q.2.1 q.2.2) (φR i))‖) (fun _ => norm_nonneg _)
      (fun i a => ‖polyF x (ωSite l (P.equiv ⟨i, a⟩)) q.1 q.2.1 q.2.2‖) (fun _ _ => hpf_pos _)
      mFn
      (fun i => by cases i with | inl j => exact hm_pos j | inr _ => norm_num [mFn])
      i1' i2' hne' u1' u2' hεh hεh1 (hblk_lo i1' u1') (hblk_lo i2' u2')
      (by rw [hprod_all_norm]; exact hFprod_hi)
    have hm1_r : mFn i1' = m1' := by cases i1' <;> rfl
    have hm2_r : mFn i2' = m2' := by cases i2' <;> rfl
    rwa [hm1_r, hm2_r] at hres
  dsimp [gE]; rw [hsw_pair, hcross_eq, norm_mul, norm_mul, norm_prod, norm_pow, ← Complex.star_def]
  have hterm_eq : tE e * m1' * m2' + (1 / 2 : ℝ) * (o1' * m2' + o2' * m1') =
      m1' * m2' * (tE e + (1 / 2 : ℝ) * (o1' / m1' + o2' / m2')) := by field_simp [hm1_pos.ne', hm2_pos.ne']
  have hker' : ‖∑ r1, ∑ r2, ∑ s1, ∑ s2, _‖ ≤ _ := hker
  rw [hm1_eq, hm2_eq, ho1_eq, ho2_eq,
    show x * (1 - x) * (if e.2 = 0 then FerroSpinGap.gap l else 0) = tE e by dsimp [tE, t]; split_ifs <;> ring,
    hterm_eq] at hker'
  have ht_nn : 0 ≤ t := mul_nonneg (mul_nonneg hx0 (by linarith)) hgap_nn
  have htE_nn : 0 ≤ tE e := by dsimp [tE]; split_ifs <;> linarith
  have ho1_nn : 0 ≤ o1' := by cases i1' with | inl _ => exact Finset.sum_nonneg fun _ _ => sq_nonneg _ | inr _ => exact le_rfl
  have ho2_nn : 0 ≤ o2' := by cases i2' with | inl _ => exact Finset.sum_nonneg fun _ _ => sq_nonneg _ | inr _ => exact le_rfl
  have hnn_k : 0 ≤ (1 + 3 * δct) * (tE e + (1 / 2 : ℝ) * (o1' / m1' + o2' / m2')) := by positivity
  have hstep1 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hker'
      (Finset.prod_nonneg (s := (Finset.univ.erase i1').erase i2') fun i _ =>
        norm_nonneg (cinnerB (φR i) (actAllB (su2 q.1 q.2.1 q.2.2) (φR i)))))
    (pow_nonneg (norm_nonneg (star (su2 q.1 q.2.1 q.2.2 0 0))) (V (torus l) - 2 * p))
  refine hstep1.trans ?_
  have hstep2 : (∏ i ∈ (Finset.univ.erase i1').erase i2', ‖cinnerB (φR i) (actAllB (su2 q.1 q.2.1 q.2.2) (φR i))‖) *
        ((∏ u : U1', ‖polyF x (ωSite l (P.equiv ⟨i1', u.1⟩)) q.1 q.2.1 q.2.2‖) *
         (∏ u : U2', ‖polyF x (ωSite l (P.equiv ⟨i2', u.1⟩)) q.1 q.2.1 q.2.2‖) *
         (1 + 4 * ((m ^ 3 : ℕ) : ℝ) * vNorm q.1 q.2.1 ^ 2) ^ (2 * K) *
         ((1 + 3 * δct) * (m1' * m2' * (tE e + (1 / 2 : ℝ) * (o1' / m1' + o2' / m2'))))) ≤
      ((1 + εh) / (1 - εh) ^ 4) * (∏ y : X (torus l), ‖polyF x (ωSite l y) q.1 q.2.1 q.2.2‖) * mTot * P1 *
        ((1 + 3 * δct) * (tE e + (1 / 2 : ℝ) * (o1' / m1' + o2' / m2'))) := by
    have ha := mul_le_mul hrest_fac (show (1 + 4 * ((m ^ 3 : ℕ) : ℝ) * vNorm q.1 q.2.1 ^ 2) ^ (2 * K) ≤ P1 by push_cast; exact hP1_2m)
      (by positivity) (by positivity)
    have hb := mul_le_mul_of_nonneg_right ha hnn_k
    linarith only [hb]
  have hstep3 := mul_le_mul_of_nonneg_left hstep2
    (pow_nonneg (norm_nonneg (star (su2 q.1 q.2.1 q.2.2 0 0))) (V (torus l) - 2 * p))
  refine hstep3.trans ?_
  calc ‖star (su2 q.1 q.2.1 q.2.2 0 0)‖ ^ (V (torus l) - 2 * p) *
        (((1 + εh) / (1 - εh) ^ 4) * (∏ y : X (torus l), ‖polyF x (ωSite l y) q.1 q.2.1 q.2.2‖) * mTot * P1 *
          ((1 + 3 * δct) * (tE e + (1 / 2 : ℝ) * (o1' / m1' + o2' / m2'))))
      = (1 + εh) / (1 - εh) ^ 4 * (‖star (su2 q.1 q.2.1 q.2.2 0 0)‖ ^ (V (torus l) - 2 * p) *
          (∏ y : X (torus l), ‖polyF x (ωSite l y) q.1 q.2.1 q.2.2‖) * mTot * P1 *
          ((1 + 3 * δct) * (tE e + (1 / 2 : ℝ) * (o1' / m1' + o2' / m2')))) := by ring
    _ ≤ (1 + εh) / (1 - εh) ^ 4 * ((1 + εh) ^ 2 * (Gall q.1 q.2.1 q.2.2).re *
          ((1 + 3 * δct) * (tE e + (1 / 2 : ℝ) * (o1' / m1' + o2' / m2')))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoeff_fac hnn_k) (by positivity)
    _ ≤ _ := hrat_frac _ hnn_k

private lemma b2g2_hge_ball {l m z r K p : ℕ}
    (hzm : z * m + r = l + 3) (hm1 : 1 ≤ m) (hz64 : 64 ≤ z)
    (deg : Fin z × Fin z × Fin z → ℕ)
    (hdeg_le : ∀ j, deg j ≤ K)
    (hk_fit : 2 * K + 1 ≤ m ^ 3)
    {x C0 εh δct : ℝ} (hx0 : 0 ≤ x) (hx_hi : x ≤ 1 / 2)
    (hεh : 0 < εh) (hεh1 : εh ≤ 1 / 4) (hδct : 0 < δct) (hδct1 : δct ≤ 1 / 4)
    (hsmall_schur : 4 * (K : ℝ) * (m : ℝ) ^ 3 * (C0 / Real.sqrt (V (torus l) : ℝ)) ^ 2 ≤ δct ^ 2)
    (hsmall_P1 : (1 + 4 * (m : ℝ) ^ 3 * (C0 / Real.sqrt (V (torus l) : ℝ)) ^ 2) ^ (2 * K) ≤ 1 + εh)
    (hsmall_inv : (1 + εh) ^ 4 / (1 - εh) ^ 4 ≤ 1 + 12 * εh)
    (hsmall_gap : FerroSpinGap.gap l ≤ 1 / 2)
    (hC0_le4 : C0 / Real.sqrt (V (torus l) : ℝ) ≤ εh / 16)
    (φ : ∀ j : Fin z × Fin z × Fin z, Finset (X (rectBox (fun _ => m))) → ℝ)
    (hsupp : ∀ j S, S.card ≠ deg j → φ j S = 0)
    (hmass_pos : ∀ j, 0 < ∑ S, φ j S ^ 2) :
    let toX : Fin z × Fin z × Fin z → X (rectBox (fun _ => m)) → X (torus l) :=
      fun ⟨j0, j1, j2⟩ u t =>
        (((if t = 0 then j0.val else if t = 1 then j1.val else j2.val) * m + (u t).val : ℕ) : ZMod (l + 3))
    let P := mkSlabPartGen l m z r hzm hm1 (by omega) deg (fun j => by have := hdeg_le j; omega)
    let φ_all : ∀ i : P.Idx, Finset (P.site i) → ℝ := fun i => match i with
      | Sum.inl j => φ j
      | Sum.inr _ => fun S => if S = ∅ then 1 else 0
    let ψ : CState l := P.prodState (fun i =>
      actSiteAll (fun a => rotMat x (ωSite l (P.equiv ⟨i, a⟩))) (fun S => (φ_all i S : ℂ)))
    let mB : Fin z × Fin z × Fin z → ℝ := fun j => ∑ S, φ j S ^ 2
    let mTot : ℝ := ∏ j, mB j
    let Fcube : Fin z × Fin z × Fin z → ℝ → ℝ → ℝ → ℂ := fun j α β γ =>
      let φRj := actSiteAll (fun u => rotMat x (ωSite l (toX j u))) (fun S => (φ j S : ℂ))
      cinnerB φRj (actAllB (su2 α β γ) φRj)
    let Rem := {y : X (torus l) // ∃ t : Fin 3, z * m ≤ (y t).val}
    let Frem : ℝ → ℝ → ℝ → ℂ := fun α β γ => ∏ y : Rem, polyF x (ωSite l y.1) α β γ
    let Gall : ℝ → ℝ → ℝ → ℂ := fun α β γ =>
      (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) * (∏ j, Fcube j α β γ) * Frem α β γ
    let Vn : ℝ := (V (torus l) : ℝ)
    let t : ℝ := x * (1 - x) * FerroSpinGap.gap l
    let dom := Set.Ioc (0 : ℝ) (Real.pi / 2) ×ˢ (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi))
    let Bset : Set (ℝ × ℝ × ℝ) := {q | vNorm q.1 q.2.1 ≤ C0 / Real.sqrt Vn}
    let gE : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l) → ℝ → ℝ → ℝ → ℂ := fun e α β γ =>
      (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
        ((1 / 2 : ℂ) * (cinner ψ (actAll (su2 α β γ) ψ) -
          cinner ψ (actAll (su2 α β γ) (swapState e.1 (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) ψ))))
    let tE : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l) → ℝ := fun e =>
      if e.2 = 0 then t else 0
    let occAt : ∀ (j : Fin z × Fin z × Fin z) (u : X (rectBox (fun _ => m))), ℝ := fun j u =>
      ∑ S ∈ Finset.univ.filter (fun S : Finset (X (rectBox (fun _ => m))) => u ∈ S), φ j S ^ 2
    let K_e : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l) → ℝ := fun e =>
      match P.equiv.symm e.1, P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) with
      | ⟨Sum.inl j1, u1⟩, ⟨Sum.inl j2, u2⟩ =>
        if j1 = j2 then
          ((1 + 4 * δct) * ((1 / 4 : ℝ) * P.edgeIntEnergy φ_all (Sum.inl j1) e) +
            (1 + 2 * δct) * (tE e * mB j1) +
            10 * δct⁻¹ * (tE e * (occAt j1 u1 + occAt j1 u2))) / mB j1
        else
          (1 + 3 * δct) * (tE e + (1 / 2 : ℝ) * (occAt j1 u1 / mB j1 + occAt j2 u2 / mB j2))
      | ⟨Sum.inl j1, u1⟩, ⟨Sum.inr _, _⟩ => (1 + 3 * δct) * (tE e + (1 / 2 : ℝ) * (occAt j1 u1 / mB j1))
      | ⟨Sum.inr _, _⟩, ⟨Sum.inl j2, u2⟩ => (1 + 3 * δct) * (tE e + (1 / 2 : ℝ) * (occAt j2 u2 / mB j2))
      | ⟨Sum.inr _, _⟩, ⟨Sum.inr _, _⟩ => (1 + 3 * δct) * tE e
    (∀ q ∈ dom, q ∈ Bset →
      ‖star (su2 q.1 q.2.1 q.2.2 0 0)‖ ^ (V (torus l) - 2 * p) *
        (∏ y : X (torus l), ‖polyF x (ωSite l y) q.1 q.2.1 q.2.2‖) * mTot ≤
        (1 + εh) * (Gall q.1 q.2.1 q.2.2).re ∧
      ‖(∏ j, Fcube j q.1 q.2.1 q.2.2) * Frem q.1 q.2.1 q.2.2‖ ≤
        (1 + εh) * (∏ y : X (torus l), ‖polyF x (ωSite l y) q.1 q.2.1 q.2.2‖) * mTot ∧
      (∀ j, (1 - εh) * (∏ u : X (rectBox (fun _ => m)), ‖polyF x (ωSite l (toX j u)) q.1 q.2.1 q.2.2‖) * mB j ≤
          ‖Fcube j q.1 q.2.1 q.2.2‖ ∧
        ‖Fcube j q.1 q.2.1 q.2.2‖ ≤
          (1 + εh) * (∏ u : X (rectBox (fun _ => m)), ‖polyF x (ωSite l (toX j u)) q.1 q.2.1 q.2.2‖) * mB j) ∧
      (∀ y : X (torus l), 1 - εh ≤ ‖polyF x (ωSite l y) q.1 q.2.1 q.2.2‖)) →
    ∀ e, ∀ q ∈ dom, q ∈ Bset →
      (gE e q.1 q.2.1 q.2.2).re ≤ (1 + 12 * εh) * K_e e * (Gall q.1 q.2.1 q.2.2).re := by
  intro toX P φ_all ψ mB mTot Fcube Rem Frem Gall Vn t dom Bset gE tE occAt K_e hball
  letI : ∀ i : P.Idx, Fintype (P.site i) := P.fintypeSite
  letI : ∀ i : P.Idx, DecidableEq (P.site i) := P.decEqSite
  letI : ∀ j : Fin z × Fin z × Fin z, Fintype (P.site (Sum.inl j)) :=
    fun _ => (inferInstance : Fintype (X (rectBox (fun _ => m))))
  letI : ∀ j : Fin z × Fin z × Fin z, DecidableEq (P.site (Sum.inl j)) :=
    fun _ => (inferInstance : DecidableEq (X (rectBox (fun _ => m))))
  letI : ∀ y : {y : X (torus l) // ∃ t : Fin 3, z * m ≤ (y t).val}, Fintype (P.site (Sum.inr y)) :=
    fun _ => (inferInstance : Fintype Unit)
  letI : ∀ y : {y : X (torus l) // ∃ t : Fin 3, z * m ≤ (y t).val}, DecidableEq (P.site (Sum.inr y)) :=
    fun _ => (inferInstance : DecidableEq Unit)
  let φR : ∀ i : P.Idx, Finset (P.site i) → ℂ := fun i =>
    actSiteAll (fun a => rotMat x (ωSite l (P.equiv ⟨i, a⟩))) (fun S => (φ_all i S : ℂ))
  let P1 : ℝ := (1 + 4 * (m : ℝ) ^ 3 * (C0 / Real.sqrt Vn) ^ 2) ^ (2 * K)
  have hx1' : x ≤ 1 := hx_hi.trans (by norm_num)
  have hm_pos : ∀ j, 0 < mB j := hmass_pos
  have hmTot_pos : 0 < mTot := Finset.prod_pos fun j _ => hm_pos j
  have hgap_nn : 0 ≤ FerroSpinGap.gap l := by
    unfold FerroSpinGap.gap; linarith only [Real.cos_le_one (2 * Real.pi / FerroSpinGap.R l)]
  have hcard_cube : ∀ j : Fin z × Fin z × Fin z, Fintype.card (P.site (Sum.inl j)) = m ^ 3 := fun _ => by
    change Fintype.card (X (rectBox (fun _ => m))) = m ^ 3
    change Fintype.card (Fin 3 → Fin m) = m ^ 3
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hFcube_eq : ∀ j α β γ, cinnerB (φR (Sum.inl j)) (actAllB (su2 α β γ) (φR (Sum.inl j))) = Fcube j α β γ :=
    fun _ _ _ _ => rfl
  intro e q hdom hq
  obtain ⟨hG_lo, hFprod_hi, hFcube_bd, hpoly_lo⟩ := hball q hdom hq
  have hv_le : vNorm q.1 q.2.1 ≤ C0 / Real.sqrt Vn := hq
  have hv_half : vNorm q.1 q.2.1 ≤ 1 / 2 := hv_le.trans (hC0_le4.trans (by linarith))
  have hschur : 4 * (K : ℝ) * (m : ℝ) ^ 3 * vNorm q.1 q.2.1 ^ 2 ≤ δct ^ 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (vNorm_nonneg _ _) hv_le 2)
      (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg K)) (pow_nonneg (Nat.cast_nonneg m) 3))).trans hsmall_schur
  have hP1_le : P1 ≤ 1 + εh := hsmall_P1
  have hP1_m : (1 + 4 * (m : ℝ) ^ 3 * vNorm q.1 q.2.1 ^ 2) ^ K ≤ P1 := by
    have h1 : 1 + 4 * (m : ℝ) ^ 3 * vNorm q.1 q.2.1 ^ 2 ≤ 1 + 4 * (m : ℝ) ^ 3 * (C0 / Real.sqrt Vn) ^ 2 := by
      have := pow_le_pow_left₀ (vNorm_nonneg _ _) hv_le 2; gcongr
    have hge1 : (1 : ℝ) ≤ 1 + 4 * (m : ℝ) ^ 3 * (C0 / Real.sqrt Vn) ^ 2 :=
      le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg m) 3)) (sq_nonneg _))
    exact (pow_le_pow_left₀ (by positivity) h1 K).trans (pow_le_pow_right₀ hge1 (by omega))
  have hP1_2m : (1 + 4 * (m : ℝ) ^ 3 * vNorm q.1 q.2.1 ^ 2) ^ (2 * K) ≤ P1 :=
    pow_le_pow_left₀ (by positivity) (by have := pow_le_pow_left₀ (vNorm_nonneg _ _) hv_le 2; gcongr) (2 * K)
  have hGall_nn : 0 ≤ (Gall q.1 q.2.1 q.2.2).re := by
    have hnn : 0 ≤ ‖star (su2 q.1 q.2.1 q.2.2 0 0)‖ ^ (V (torus l) - 2 * p) *
        (∏ y : X (torus l), ‖polyF x (ωSite l y) q.1 q.2.1 q.2.2‖) * mTot :=
      mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => norm_nonneg _)) hmTot_pos.le
    nlinarith only [hG_lo, hnn, hεh]
  have h1e_pos : 0 < 1 - εh := by linarith
  have hpf_pos : ∀ y : X (torus l), 0 < ‖polyF x (ωSite l y) q.1 q.2.1 q.2.2‖ :=
    fun y => lt_of_lt_of_le h1e_pos (hpoly_lo y)
  have htw_e : ‖ωSite l e.1 - ωSite l (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e)‖ ^ 2 =
      2 * (if e.2 = 0 then FerroSpinGap.gap l else 0) :=
    (ωSite_edge_tw_sq e).trans (by split_ifs <;> ring)
  have hgap_e_nn : 0 ≤ (if e.2 = 0 then FerroSpinGap.gap l else 0) := by split_ifs <;> linarith
  have hgap_e_half : (if e.2 = 0 then FerroSpinGap.gap l else 0) ≤ 1 / 2 := by split_ifs <;> linarith
  have hqst_e := b2g_hqst_e hx0 hx1' hgap_nn hsmall_gap e
  have hcoeff_bd : (1 + εh) ^ 4 / (1 - εh) ^ 4 ≤ 1 + 12 * εh := hsmall_inv
  refine (Complex.re_le_norm _).trans ?_
  cases h1 : P.equiv.symm e.1 with | mk i1 u1 =>
  cases h2 : P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) with | mk i2 u2 =>
  have he1 : P.equiv ⟨i1, u1⟩ = e.1 := by rw [← h1, Equiv.apply_symm_apply]
  have he2 : P.equiv ⟨i2, u2⟩ = Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e := by rw [← h2, Equiv.apply_symm_apply]
  have hfac_cube_poly : ∀ (j : Fin z × Fin z × Fin z) (u : X (rectBox (fun _ => m))),
      (∏ a : {a : X (rectBox (fun _ => m)) // a ≠ u}, ‖polyF x (ωSite l (toX j a.1)) q.1 q.2.1 q.2.2‖) =
      (∏ a : X (rectBox (fun _ => m)), ‖polyF x (ωSite l (toX j a)) q.1 q.2.1 q.2.2‖) /
        ‖polyF x (ωSite l (toX j u)) q.1 q.2.1 q.2.2‖ := fun j u => by
    rw [eq_div_iff (hpf_pos _).ne', ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u), mul_comm]
    congr 1; exact Finset.prod_bij (fun a _ => a.1) (fun a _ => Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, (Finset.mem_erase.mp ha).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  have hfac_cube_poly2 := fun (j : Fin z × Fin z × Fin z) (u v : X (rectBox (fun _ => m))) (huv : u ≠ v) =>
    b2g_fac_cube_poly2 (fun a : X (rectBox (fun _ => m)) => ‖polyF x (ωSite l (toX j a)) q.1 q.2.1 q.2.2‖)
      (fun a => hpf_pos (toX j a)) u v huv
  have hpoly_all : (∏ j : Fin z × Fin z × Fin z, ∏ a : X (rectBox (fun _ => m)), ‖polyF x (ωSite l (toX j a)) q.1 q.2.1 q.2.2‖) *
      ‖Frem q.1 q.2.1 q.2.2‖ = ∏ y : X (torus l), ‖polyF x (ωSite l y) q.1 q.2.1 q.2.2‖ := by
    dsimp [Frem]; rw [norm_prod, ← Equiv.prod_comp P.equiv, Fintype.prod_sigma]
    refine (congrArg₂ (· * ·) rfl ?_).trans
      (Fintype.prod_sum_type (fun i : P.Idx => ∏ a : P.site i, ‖polyF x (ωSite l (P.equiv ⟨i, a⟩)) q.1 q.2.1 q.2.2‖)).symm
    refine Finset.prod_congr rfl fun y _ => ?_
    have h1 : (∏ a : P.site (Sum.inr y), ‖polyF x (ωSite l (P.equiv ⟨Sum.inr y, a⟩)) q.1 q.2.1 q.2.2‖) =
        ‖polyF x (ωSite l y.1) q.1 q.2.1 q.2.2‖ :=
      Finset.prod_eq_single (a := (() : Unit))
        (fun b _ hb => absurd (show b = () by cases b; rfl) hb)
        (fun h => absurd (Finset.mem_univ _) h)
    exact h1.symm
  have hne_end := b2g_hne_end e
  have hcoeff_fac : ‖star (su2 q.1 q.2.1 q.2.2 0 0)‖ ^ (V (torus l) - 2 * p) *
      (∏ y : X (torus l), ‖polyF x (ωSite l y) q.1 q.2.1 q.2.2‖) * mTot * P1 ≤
      (1 + εh) ^ 2 * (Gall q.1 q.2.1 q.2.2).re := by
    calc _ ≤ ((1 + εh) * (Gall q.1 q.2.1 q.2.2).re) * (1 + εh) :=
          mul_le_mul hG_lo hP1_le (by positivity) (by positivity)
      _ = (1 + εh) ^ 2 * (Gall q.1 q.2.1 q.2.2).re := by ring
  have hrat_frac := fun a ha => b2g_hrat_frac hεh hεh1 hcoeff_bd hGall_nn a ha
  have hrem_eq_pf : ∀ y : Rem, ‖cinnerB (φR (Sum.inr y)) (actAllB (su2 q.1 q.2.1 q.2.2) (φR (Sum.inr y)))‖ =
      ‖polyF x (ωSite l y.1) q.1 q.2.1 q.2.2‖ := fun y => by
    have h1 : φR (Sum.inr y) = actSiteAll (fun _ : Unit => rotMat x (ωSite l y.1)) (fun S : Finset Unit => if S = ∅ then 1 else 0) := by
      dsimp only [φR, φ_all]
      refine congrArg (actSiteAll (fun _ : Unit => rotMat x (ωSite l y.1))) (funext fun S => ?_)
      by_cases hS : S = ∅
      · rw [ite_eq_left hS]; change (1 : ℂ) = if S = ∅ then 1 else 0; rw [ite_eq_left hS]
      · rw [ite_eq_right hS]; change (0 : ℂ) = if S = ∅ then 1 else 0; rw [ite_eq_right hS]
    exact congrArg norm ((congrArg₂ cinnerB h1 (congrArg (actAllB (su2 q.1 q.2.1 q.2.2)) h1)).trans
      (rem_site_quad_eq_polyF hx0 hx1' (ωSite_norm l y.1) q.1 q.2.1 q.2.2))
  have hrem_prod_eq : ∏ y : Rem, ‖cinnerB (φR (Sum.inr y)) (actAllB (su2 q.1 q.2.1 q.2.2) (φR (Sum.inr y)))‖ =
      ‖Frem q.1 q.2.1 q.2.2‖ := by
    dsimp [Frem]; rw [norm_prod]; exact Finset.prod_congr rfl fun y _ => hrem_eq_pf y
  have hFcube_lo : ∀ j, (1 - εh) * (∏ a : X (rectBox (fun _ => m)), ‖polyF x (ωSite l (toX j a)) q.1 q.2.1 q.2.2‖) * mB j ≤
      ‖Fcube j q.1 q.2.1 q.2.2‖ := fun j => (hFcube_bd j).1
  have hFcube_pos : ∀ j, 0 < ‖Fcube j q.1 q.2.1 q.2.2‖ := fun j =>
    lt_of_lt_of_le (mul_pos (mul_pos h1e_pos (Finset.prod_pos fun _ _ => hpf_pos _)) (hm_pos j)) (hFcube_lo j)
  have hprod_all_norm : ∏ i : P.Idx, ‖cinnerB (φR i) (actAllB (su2 q.1 q.2.1 q.2.2) (φR i))‖ =
      ‖(∏ j, Fcube j q.1 q.2.1 q.2.2) * Frem q.1 q.2.1 q.2.2‖ := by
    let f : P.Idx → ℝ := fun i => ‖cinnerB (φR i) (actAllB (su2 q.1 q.2.1 q.2.2) (φR i))‖
    have hsp : (∏ i : P.Idx, f i) = (∏ j : Fin z × Fin z × Fin z, f (Sum.inl j)) * (∏ y : Rem, f (Sum.inr y)) :=
      Fintype.prod_sum_type f
    change (∏ i : P.Idx, f i) = _
    rw [hsp, show (∏ y : Rem, f (Sum.inr y)) = ‖Frem q.1 q.2.1 q.2.2‖ from hrem_prod_eq, norm_mul]
    congr 1; rw [norm_prod]
    exact Finset.prod_congr rfl fun j _ => congrArg norm (hFcube_eq j q.1 q.2.1 q.2.2)
  have hcross_gen :=
    b2g2_hcross_edge_le hzm hm1 hz64 deg hdeg_le hk_fit hx0 hx_hi hεh hεh1 hδct hδct1 φ hsupp hmass_pos
      e q hv_half hschur hP1_2m htw_e hgap_nn hsmall_gap hcoeff_bd hpoly_lo hcoeff_fac hFprod_hi hFcube_lo
  have hKe_eq : ∀ (a1 a2 : P.Idx) (b1 : P.site a1) (b2 : P.site a2),
      P.equiv.symm e.1 = ⟨a1, b1⟩ → P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) = ⟨a2, b2⟩ →
      K_e e = match a1, a2, b1, b2 with
        | Sum.inl j1, Sum.inl j2, u1, u2 =>
          if j1 = j2 then
            ((1 + 4 * δct) * ((1 / 4 : ℝ) * P.edgeIntEnergy φ_all (Sum.inl j1) e) +
              (1 + 2 * δct) * (tE e * mB j1) +
              10 * δct⁻¹ * (tE e * (occAt j1 u1 + occAt j1 u2))) / mB j1
          else (1 + 3 * δct) * (tE e + (1 / 2 : ℝ) * (occAt j1 u1 / mB j1 + occAt j2 u2 / mB j2))
        | Sum.inl j1, Sum.inr _, u1, _ => (1 + 3 * δct) * (tE e + (1 / 2 : ℝ) * (occAt j1 u1 / mB j1))
        | Sum.inr _, Sum.inl j2, _, u2 => (1 + 3 * δct) * (tE e + (1 / 2 : ℝ) * (occAt j2 u2 / mB j2))
        | Sum.inr _, Sum.inr _, _, _ => (1 + 3 * δct) * tE e := fun a1 a2 b1 b2 ha1 ha2 => by
    cases a1 <;> cases a2 <;> simp only [K_e, ha1, ha2]
  rw [hKe_eq i1 i2 u1 u2 h1 h2]
  cases i1 <;> cases i2
  · rename_i j1 j2
    by_cases hj : j1 = j2
    · subst hj; simp only [ite_true]
      have h12 : u1 ≠ u2 := fun hu => hne_end (by rw [← he1, ← he2, hu])
      have hsw_eq : swapState e.1 (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) ψ =
          swapState (P.equiv ⟨Sum.inl j1, u1⟩) (P.equiv ⟨Sum.inl j1, u2⟩) ψ := by rw [he1, he2]
      have htw_j : ‖ωSite l (toX j1 u1) - ωSite l (toX j1 u2)‖ ^ 2 = 2 * (if e.2 = 0 then FerroSpinGap.gap l else 0) := by
        change ‖ωSite l (P.equiv ⟨Sum.inl j1, u1⟩) - ωSite l (P.equiv ⟨Sum.inl j1, u2⟩)‖ ^ 2 = _
        rw [he1, he2]; exact htw_e
      have hker := intra_edge_kernel_le u1 u2 h12 hx0 hx_hi (fun u => ωSite l (toX j1 u)) (fun _ => ωSite_norm l _)
        (α := q.1) (β := q.2.1) (γ := q.2.2) (sin2v := if e.2 = 0 then FerroSpinGap.gap l else 0)
        (hdeg_le j1) (φ j1) (hsupp j1) hv_half hδct hδct1 hgap_e_nn hgap_e_half
        (by rw [show Fintype.card (P.site (Sum.inl j1)) = m ^ 3 from hcard_cube j1]; push_cast; exact hschur)
        htw_j (by
          have h1w : ωSite l (toX j1 u1) = ωSite l e.1 := congrArg (ωSite l) he1
          have h2w : ωSite l (toX j1 u2) = ωSite l (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) := congrArg (ωSite l) he2
          rw [h1w, h2w]; exact hqst_e)
      rw [show Fintype.card (P.site (Sum.inl j1)) = m ^ 3 from hcard_cube j1] at hker
      have heInt_eq : (∑ S : Finset (X (rectBox (fun _ => m))), (φ j1 (S.image (Equiv.swap u1 u2)) - φ j1 S) ^ 2) =
          P.edgeIntEnergy φ_all (Sum.inl j1) e := (P.edgeIntEnergy_eq φ_all (Sum.inl j1) e u1 u2 h1 h2).symm
      have ht_eq : x * (1 - x) * (if e.2 = 0 then FerroSpinGap.gap l else 0) = tE e := by dsimp [tE, t]; split_ifs <;> ring
      dsimp only at hker
      rw [ht_eq] at hker
      have heInt_ker : (∑ S : Finset (X (rectBox (fun _ => m))), (φ j1 (S.image (Equiv.swap u1 u2)) - φ j1 S) ^ 2) =
          P.edgeIntEnergy φ_all (Sum.inl j1) e := by
        rw [P.edgeIntEnergy_eq φ_all (Sum.inl j1) e u1 u2 h1 h2]
        exact Finset.sum_congr (by ext S; exact ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩) fun S _ => rfl
      have hker2 : ‖(1 / 2 : ℂ) *
            (cinnerB (actSiteAll (fun u => rotMat x (ωSite l (toX j1 u))) fun S => ↑(φ j1 S))
                (actAllB (su2 q.1 q.2.1 q.2.2) (actSiteAll (fun u => rotMat x (ωSite l (toX j1 u))) fun S => ↑(φ j1 S))) -
              cinnerB (actSiteAll (fun u => rotMat x (ωSite l (toX j1 u))) fun S => ↑(φ j1 S))
                (actAllB (su2 q.1 q.2.1 q.2.2)
                  (swapStateB u1 u2 (actSiteAll (fun u => rotMat x (ωSite l (toX j1 u))) fun S => ↑(φ j1 S)))))‖ ≤
          (∏ u : {u : X (rectBox (fun _ => m)) // u ≠ u1 ∧ u ≠ u2}, ‖polyF x (ωSite l (toX j1 u.1)) q.1 q.2.1 q.2.2‖) *
            (1 + 4 * ((m ^ 3 : ℕ) : ℝ) * vNorm q.1 q.2.1 ^ 2) ^ K *
            ((1 + 4 * δct) * (P.edgeIntEnergy φ_all (Sum.inl j1) e / 4) +
              (1 + 2 * δct) * (tE e * mB j1) + 10 * δct⁻¹ * (tE e * (occAt j1 u1 + occAt j1 u2))) := by
        refine hker.trans_eq (congrArg₂ (fun a b : ℝ => a * b) (congrArg (fun p : ℝ => p * (1 + 4 * ((m ^ 3 : ℕ) : ℝ) * vNorm q.1 q.2.1 ^ 2) ^ K) ?_) ?_)
        · exact Finset.prod_bij (fun u _ => u) (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => h) (fun u _ => ⟨u, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
        · refine congrArg₂ (fun a b : ℝ => a + b) (congrArg₂ (fun a b : ℝ => a + b) ?_ ?_) ?_
          · refine congrArg (fun z => (1 + 4 * δct) * (z / 4)) ?_
            rw [P.edgeIntEnergy_eq φ_all (Sum.inl j1) e u1 u2 h1 h2]
            exact Fintype.sum_equiv (Equiv.refl (Finset (X (rectBox (fun _ => m))))) _ _ fun S => by
              change (φ j1 (S.image _) - φ j1 S) ^ 2 = (φ j1 (S.image _) - φ j1 S) ^ 2
              congr 3
          · exact congrArg (fun z => (1 + 2 * δct) * (tE e * z))
              (Fintype.sum_equiv (Equiv.refl (Finset (X (rectBox (fun _ => m))))) _ _ fun _ => rfl)
          · refine congrArg (fun z => 10 * δct⁻¹ * (tE e * z)) (congrArg₂ (· + ·) ?_ ?_) <;>
            · dsimp only [occAt]; rw [Finset.sum_filter, Finset.sum_filter]
              exact Fintype.sum_equiv (Equiv.refl (Finset (X (rectBox (fun _ => m))))) _ _ fun _ => rfl
      clear hker; rename' hker2 => hker
      set Kval := ((1 + 4 * δct) * ((1 / 4 : ℝ) * P.edgeIntEnergy φ_all (Sum.inl j1) e) +
        (1 + 2 * δct) * (tE e * mB j1) + 10 * δct⁻¹ * (tE e * (occAt j1 u1 + occAt j1 u2))) / mB j1
      have hKval_nn : 0 ≤ Kval := div_nonneg (by
        have ht_nn : 0 ≤ t := mul_nonneg (mul_nonneg hx0 (by linarith)) hgap_nn
        have : 0 ≤ P.edgeIntEnergy φ_all (Sum.inl j1) e := by rw [← heInt_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        have : 0 ≤ tE e := by dsimp [tE]; split_ifs <;> linarith
        have : 0 ≤ occAt j1 u1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have : 0 ≤ occAt j1 u2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have := hm_pos j1; positivity) (hm_pos j1).le
      let U' := {u : X (rectBox (fun _ => m)) // u ≠ u1 ∧ u ≠ u2}
      have hrest_fac : (∏ i ∈ Finset.univ.erase (Sum.inl j1 : P.Idx),
          ‖@cinnerB (P.site i) (P.fintypeSite i) (φR i)
            (@actAllB (P.site i) (P.fintypeSite i) (P.decEqSite i) (su2 q.1 q.2.1 q.2.2) (φR i))‖) *
          (∏ u : U', ‖polyF x (ωSite l (toX j1 u.1)) q.1 q.2.1 q.2.2‖) * mB j1 ≤
          ((1 + εh) / (1 - εh) ^ 3) * (∏ y : X (torus l), ‖polyF x (ωSite l y) q.1 q.2.1 q.2.2‖) * mTot := by
        let blkN : P.Idx → ℝ := fun i => ‖@cinnerB (P.site i) (P.fintypeSite i) (φR i)
          (@actAllB (P.site i) (P.fintypeSite i) (P.decEqSite i) (su2 q.1 q.2.1 q.2.2) (φR i))‖
        have hblk_j1 : (1 - εh) * (∏ a : X (rectBox (fun _ => m)), ‖polyF x (ωSite l (toX j1 a)) q.1 q.2.1 q.2.2‖) * mB j1 ≤
            blkN (Sum.inl j1) := by
          have hF' : blkN (Sum.inl j1) = ‖Fcube j1 q.1 q.2.1 q.2.2‖ :=
            congrArg norm (by convert hFcube_eq j1 q.1 q.2.1 q.2.2)
          rw [hF']; exact hFcube_lo j1
        have hprod_le : (∏ i : P.Idx, blkN i) ≤
            (1 + εh) * (∏ y : X (torus l), ‖polyF x (ωSite l y) q.1 q.2.1 q.2.2‖) * mTot := by
          have hp : (∏ i : P.Idx, blkN i) = ∏ i : P.Idx, ‖cinnerB (φR i) (actAllB (su2 q.1 q.2.1 q.2.2) (φR i))‖ :=
            Finset.prod_congr rfl fun i _ => rfl
          rw [hp, hprod_all_norm]; exact hFprod_hi
        have hres := b2g_hintra_rest_fac blkN (fun _ => norm_nonneg _) (Sum.inl j1)
          (fun a : X (rectBox (fun _ => m)) => ‖polyF x (ωSite l (toX j1 a)) q.1 q.2.1 q.2.2‖) (fun a => hpf_pos (toX j1 a))
          u1 u2 h12 hεh hεh1 (hm_pos j1) hblk_j1
          (hpoly_lo (toX j1 u1)) (hpoly_lo (toX j1 u2)) hprod_le
        refine le_of_eq_of_le ?_ hres
        refine congrArg (fun z : ℝ => z * mB j1) (congrArg₂ (fun a b : ℝ => a * b) ?_ ?_)
        · exact Finset.prod_congr (by
            ext i; constructor
            · intro hi; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1, Finset.mem_univ _⟩
            · intro hi; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1, Finset.mem_univ _⟩) fun _ _ => rfl
        · exact Finset.prod_bij (fun u _ => u) (fun _ _ => by simp) (fun _ _ _ _ h => h) (fun u _ => ⟨u, by simp, rfl⟩) (fun _ _ => rfl)
      have hfrac34 : (1 + εh) / (1 - εh) ^ 3 ≤ (1 + εh) / (1 - εh) ^ 4 :=
        div_le_div_of_nonneg_left (by linarith) (pow_pos h1e_pos 4)
          (pow_le_pow_of_le_one h1e_pos.le (by linarith) (by decide : 3 ≤ 4))
      dsimp [gE]; rw [hsw_eq, cinner_intra_swap_eq P (Sum.inl j1) u1 u2 (su2 q.1 q.2.1 q.2.2) φR,
        norm_mul, norm_mul, norm_prod, norm_pow, ← Complex.star_def]
      have hK_eq : (1 + 4 * δct) * (P.edgeIntEnergy φ_all (Sum.inl j1) e / 4) +
          (1 + 2 * δct) * (tE e * mB j1) + 10 * δct⁻¹ * (tE e * (occAt j1 u1 + occAt j1 u2)) = mB j1 * Kval := by
        dsimp [Kval]; field_simp [(hm_pos j1).ne']
      rw [hK_eq] at hker
      have hs1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hker
          (Finset.prod_nonneg (s := Finset.univ.erase (Sum.inl j1 : P.Idx)) fun i _ =>
            norm_nonneg (@cinnerB (P.site i) (P.fintypeSite i) (φR i)
              (@actAllB (P.site i) (P.fintypeSite i) (P.decEqSite i) (su2 q.1 q.2.1 q.2.2) (φR i)))))
        (pow_nonneg (norm_nonneg (star (su2 q.1 q.2.1 q.2.2 0 0))) (V (torus l) - 2 * p))
      refine hs1.trans ?_
      have hs2 : (∏ i ∈ Finset.univ.erase (Sum.inl j1 : P.Idx),
          ‖@cinnerB (P.site i) (P.fintypeSite i) (φR i)
            (@actAllB (P.site i) (P.fintypeSite i) (P.decEqSite i) (su2 q.1 q.2.1 q.2.2) (φR i))‖) *
            ((∏ u : U', ‖polyF x (ωSite l (toX j1 u.1)) q.1 q.2.1 q.2.2‖) *
              (1 + 4 * ((m ^ 3 : ℕ) : ℝ) * vNorm q.1 q.2.1 ^ 2) ^ K * (mB j1 * Kval)) ≤
          ((1 + εh) / (1 - εh) ^ 3) * (∏ y : X (torus l), ‖polyF x (ωSite l y) q.1 q.2.1 q.2.2‖) * mTot * P1 * Kval := by
        have h1 := mul_le_mul hrest_fac (show (1 + 4 * ((m ^ 3 : ℕ) : ℝ) * vNorm q.1 q.2.1 ^ 2) ^ K ≤ P1 by push_cast; exact hP1_m)
          (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 hKval_nn
        linarith only [h2]
      refine (mul_le_mul_of_nonneg_left hs2 (pow_nonneg (norm_nonneg (star (su2 q.1 q.2.1 q.2.2 0 0))) (V (torus l) - 2 * p))).trans ?_
      have h1 := mul_le_mul_of_nonneg_right hfrac34 (by positivity : 0 ≤ ‖star (su2 q.1 q.2.1 q.2.2 0 0)‖ ^ (V (torus l) - 2 * p) *
        (∏ y : X (torus l), ‖polyF x (ωSite l y) q.1 q.2.1 q.2.2‖) * mTot * P1 * Kval)
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoeff_fac hKval_nn) (by positivity : 0 ≤ (1 + εh) / (1 - εh) ^ 4)
      exact (by linarith only [h1, h2] : _ ≤ (1 + εh) / (1 - εh) ^ 4 * ((1 + εh) ^ 2 * (Gall q.1 q.2.1 q.2.2).re * Kval)).trans
        (hrat_frac Kval hKval_nn)
    · simp only [hj, ite_false]
      exact hcross_gen (Sum.inl j1) (Sum.inl j2) (fun h => hj (Sum.inl.inj h)) u1 u2 (Or.inl ⟨he1, he2⟩)
  · rename_i j1 y2
    simpa only [zero_div, add_zero] using hcross_gen (Sum.inl j1) (Sum.inr y2) (fun h => by cases h) u1 u2 (Or.inl ⟨he1, he2⟩)
  · rename_i y1 j2
    simpa only [zero_div, zero_add] using hcross_gen (Sum.inr y1) (Sum.inl j2) (fun h => by cases h) u1 u2 (Or.inl ⟨he1, he2⟩)
  · rename_i y1 y2
    have hne' : (Sum.inr y1 : P.Idx) ≠ Sum.inr y2 := fun h => by
      have hy : y1 = y2 := Sum.inr.inj h; subst hy
      exact hne_end (by rw [← he1, ← he2, show u1 = u2 by cases u1; cases u2; rfl])
    simpa only [zero_div, add_zero, mul_zero] using hcross_gen (Sum.inr y1) (Sum.inr y2) hne' u1 u2 (Or.inl ⟨he1, he2⟩)

private lemma b2g2_hge_tail {l m z r K p : ℕ}
    (hzm : z * m + r = l + 3) (hm1 : 1 ≤ m) (hz64 : 64 ≤ z)
    (deg : Fin z × Fin z × Fin z → ℕ) (hdeg_le : ∀ j, deg j ≤ K) (hk_fit : 2 * K + 1 ≤ m ^ 3)
    {x c0 C0 : ℝ} (hc0 : 0 < c0) (hx0 : 0 ≤ x) (hx1' : x ≤ 1)
    (φ : ∀ j : Fin z × Fin z × Fin z, Finset (X (rectBox (fun _ => m))) → ℝ)
    (hmass_pos : ∀ j, 0 < ∑ S, φ j S ^ 2)
    (hVp : 0 < (V (torus l) : ℝ)) :
    let toX : Fin z × Fin z × Fin z → X (rectBox (fun _ => m)) → X (torus l) :=
      fun ⟨j0, j1, j2⟩ u t =>
        (((if t = 0 then j0.val else if t = 1 then j1.val else j2.val) * m + (u t).val : ℕ) : ZMod (l + 3))
    let P := mkSlabPartGen l m z r hzm hm1 (by omega) deg (fun j => by have := hdeg_le j; omega)
    let φ_all : ∀ i : P.Idx, Finset (P.site i) → ℝ := fun i => match i with
      | Sum.inl j => φ j
      | Sum.inr _ => fun S => if S = ∅ then 1 else 0
    let ψ : CState l := P.prodState (fun i =>
      actSiteAll (fun a => rotMat x (ωSite l (P.equiv ⟨i, a⟩))) (fun S => (φ_all i S : ℂ)))
    let mB : Fin z × Fin z × Fin z → ℝ := fun j => ∑ S, φ j S ^ 2
    let mTot : ℝ := ∏ j, mB j
    let Fcube : Fin z × Fin z × Fin z → ℝ → ℝ → ℝ → ℂ := fun j α β γ =>
      let φRj := actSiteAll (fun u => rotMat x (ωSite l (toX j u))) (fun S => (φ j S : ℂ))
      cinnerB φRj (actAllB (su2 α β γ) φRj)
    let Rem := {y : X (torus l) // ∃ t : Fin 3, z * m ≤ (y t).val}
    let Frem : ℝ → ℝ → ℝ → ℂ := fun α β γ => ∏ y : Rem, polyF x (ωSite l y.1) α β γ
    let Vn : ℝ := (V (torus l) : ℝ)
    let Bset : Set (ℝ × ℝ × ℝ) := {q | vNorm q.1 q.2.1 ≤ C0 / Real.sqrt Vn}
    let gE : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l) → ℝ → ℝ → ℝ → ℂ := fun e α β γ =>
      (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
        ((1 / 2 : ℂ) * (cinner ψ (actAll (su2 α β γ) ψ) -
          cinner ψ (actAll (su2 α β γ) (swapState e.1 (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) ψ))))
    (∀ α β γ, C0 / Real.sqrt Vn ≤ vNorm α β →
      ‖(∏ j, Fcube j α β γ) * Frem α β γ‖ ≤
        Real.exp (-(c0 / 2048) * Vn * vNorm α β ^ 2) * mTot) →
    (∀ (Sc : Finset (Fin z × Fin z × Fin z)), Sc.card ≤ 2 →
      ∀ α β γ, C0 / Real.sqrt Vn ≤ vNorm α β →
        (∏ j ∈ Finset.univ \ Sc, ‖Fcube j α β γ‖) ≤
          Real.exp (-(c0 / 2048 / 2) * Vn * vNorm α β ^ 2) * ∏ j ∈ Finset.univ \ Sc, mB j) →
    (∀ α β γ, cinner ψ (actAll (su2 α β γ) ψ) = (∏ j, Fcube j α β γ) * Frem α β γ) →
    ∀ e, ∀ q ∈ Bsetᶜ,
      ‖gE e q.1 q.2.1 q.2.2‖ ≤ Real.exp (-(c0 / 2048 / 2) * Vn * vNorm q.1 q.2.1 ^ 2) * mTot := by
  intro toX P φ_all ψ mB mTot Fcube Rem Frem Vn Bset gE hdec1 hdec2 hc_ψ
  letI : ∀ i : P.Idx, Fintype (P.site i) := P.fintypeSite
  letI : ∀ i : P.Idx, DecidableEq (P.site i) := P.decEqSite
  letI : ∀ j : Fin z × Fin z × Fin z, Fintype (P.site (Sum.inl j)) :=
    fun _ => (inferInstance : Fintype (X (rectBox (fun _ => m))))
  letI : ∀ j : Fin z × Fin z × Fin z, DecidableEq (P.site (Sum.inl j)) :=
    fun _ => (inferInstance : DecidableEq (X (rectBox (fun _ => m))))
  letI : ∀ y : {y : X (torus l) // ∃ t : Fin 3, z * m ≤ (y t).val}, Fintype (P.site (Sum.inr y)) :=
    fun _ => (inferInstance : Fintype Unit)
  letI : ∀ y : {y : X (torus l) // ∃ t : Fin 3, z * m ≤ (y t).val}, DecidableEq (P.site (Sum.inr y)) :=
    fun _ => (inferInstance : DecidableEq Unit)
  let φR : ∀ i : P.Idx, Finset (P.site i) → ℂ := fun i =>
    actSiteAll (fun a => rotMat x (ωSite l (P.equiv ⟨i, a⟩))) (fun S => (φ_all i S : ℂ))
  have hm_pos : ∀ j, 0 < mB j := hmass_pos
  have hmTot_pos : 0 < mTot := Finset.prod_pos fun j _ => hm_pos j
  have hFcube_eq : ∀ j α β γ, cinnerB (φR (Sum.inl j)) (actAllB (su2 α β γ) (φR (Sum.inl j))) = Fcube j α β γ :=
    fun _ _ _ _ => rfl
  have hsu_le1 : ∀ α β γ : ℝ, ‖star (su2 α β γ 0 0)‖ ^ (V (torus l) - 2 * p) ≤ 1 := fun α β γ =>
    pow_le_one₀ (norm_nonneg _) (by
      rw [norm_star]; have h00 := congrFun (congrFun (su2_unitary α β γ) 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h00
      simp only [Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h00
      have hre := congrArg Complex.re h00
      simp only [Complex.add_re, Complex.one_re, Complex.star_def, mul_comm _ (su2 α β γ _ _),
        Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hre
      nlinarith only [hre, norm_nonneg (su2 α β γ 0 0), sq_nonneg ‖su2 α β γ 1 0‖])
  have hnorm_φR : ∀ i : P.Idx, (cinnerB (φR i) (φR i)).re = match i with | Sum.inl j => mB j | Sum.inr _ => 1 := fun i => by
    have hu := actSiteAll_cinnerB (fun a => rotMat x (ωSite l (P.equiv ⟨i, a⟩)))
      (fun a => rotMat_unitary hx0 hx1' (ωSite_norm l _)) (fun S => (φ_all i S : ℂ)) (fun S => (φ_all i S : ℂ))
    dsimp [φR]; rw [hu]; unfold cinnerB; rw [Complex.re_sum]
    cases i with
    | inl j => exact Finset.sum_congr rfl fun S _ => by simp [φ_all, Complex.mul_re, sq]
    | inr _ =>
      rw [Finset.sum_eq_single ∅]
      · simp [φ_all]
      · intro S _ hS; simp [φ_all, hS]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hrem_le1 : ∀ (y : Rem) (α β γ : ℝ), ‖cinnerB (φR (Sum.inr y)) (actAllB (su2 α β γ) (φR (Sum.inr y)))‖ ≤ 1 :=
    fun y α β γ => by
      have h1 : φR (Sum.inr y) = actSiteAll (fun _ : Unit => rotMat x (ωSite l y.1)) (fun S : Finset Unit => if S = ∅ then 1 else 0) := by
        dsimp only [φR, φ_all]
        refine congrArg (actSiteAll (fun _ : Unit => rotMat x (ωSite l y.1))) (funext fun S => ?_)
        by_cases hS : S = ∅
        · rw [ite_eq_left hS]; change (1 : ℂ) = if S = ∅ then 1 else 0; rw [ite_eq_left hS]
        · rw [ite_eq_right hS]; change (0 : ℂ) = if S = ∅ then 1 else 0; rw [ite_eq_right hS]
      have hsame : cinnerB (φR (Sum.inr y)) (actAllB (su2 α β γ) (φR (Sum.inr y))) = polyF x (ωSite l y.1) α β γ :=
        (congrArg₂ cinnerB h1 (congrArg (actAllB (su2 α β γ)) h1)).trans
          (rem_site_quad_eq_polyF hx0 hx1' (ωSite_norm l y.1) α β γ)
      rw [hsame]; exact polyF_norm_le_one x hx0 hx1' (ωSite l y.1) (ωSite_norm l y.1) α β γ
  intro e q hq
  have hv_ge : C0 / Real.sqrt Vn ≤ vNorm q.1 q.2.1 := le_of_not_ge (by simpa [Bset] using hq)
  set g := su2 q.1 q.2.1 q.2.2
  have hd1 : ‖cinner ψ (actAll g ψ)‖ ≤ Real.exp (-(c0 / 2048 / 2) * Vn * vNorm q.1 q.2.1 ^ 2) * mTot := by
    rw [hc_ψ]
    refine (hdec1 q.1 q.2.1 q.2.2 hv_ge).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hmTot_pos.le)
    have hnn : 0 ≤ (c0 / 2048 / 2) * Vn * vNorm q.1 q.2.1 ^ 2 := mul_nonneg (mul_nonneg (by positivity) hVp.le) (sq_nonneg _)
    linarith only [hnn]
  cases h1 : P.equiv.symm e.1 with | mk i1 u1 =>
  cases h2 : P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) with | mk i2 u2 =>
  have he1 : P.equiv ⟨i1, u1⟩ = e.1 := by rw [← h1, Equiv.apply_symm_apply]
  have he2 : P.equiv ⟨i2, u2⟩ = Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e := by rw [← h2, Equiv.apply_symm_apply]
  let Sc : Finset (Fin z × Fin z × Fin z) :=
    (match i1 with | Sum.inl j => {j} | Sum.inr _ => ∅) ∪ (match i2 with | Sum.inl j => {j} | Sum.inr _ => ∅)
  have hSc_card : Sc.card ≤ 2 := (Finset.card_union_le _ _).trans (by cases i1 <;> cases i2 <;> simp)
  let Sidx : Finset P.Idx := {i1, i2}
  have hmem_Sc : ∀ j : Fin z × Fin z × Fin z, Sum.inl j ∈ Sidx ↔ j ∈ Sc := fun j => by
    change Sum.inl j ∈ ({i1, i2} : Finset P.Idx) ↔ j ∈ Sc
    cases i1 <;> cases i2 <;>
      exact (Finset.mem_insert.trans (or_congr Iff.rfl Finset.mem_singleton)).trans (by simp [Sc])
  have hsw_le : ‖cinner ψ (actAll g (swapState e.1 (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) ψ))‖ ≤
      Real.exp (-(c0 / 2048 / 2) * Vn * vNorm q.1 q.2.1 ^ 2) * mTot := by
    rw [← he1, ← he2]
    refine (cinner_swap_tail_le P i1 i2 u1 u2 g (su2_unitary q.1 q.2.1 q.2.2) φR).trans ?_
    have hpr1 : (∏ i ∈ Finset.univ \ Sidx, ‖cinnerB (φR i) (actAllB g (φR i))‖) ≤
        ∏ j ∈ Finset.univ \ Sc, ‖Fcube j q.1 q.2.1 q.2.2‖ := by
      let T1 : Finset P.Idx := (Finset.univ \ Sidx).filter fun i => i matches Sum.inl _
      let T2 : Finset P.Idx := (Finset.univ \ Sidx).filter fun i => !(i matches Sum.inl _)
      have hdisj : Disjoint T1 T2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
      have hun : T1 ∪ T2 = Finset.univ \ Sidx := by ext i; simp only [T1, T2, Finset.mem_union, Finset.mem_filter]; cases i <;> simp
      rw [← hun, Finset.prod_union hdisj]
      have hT2 : ∏ i ∈ T2, ‖cinnerB (φR i) (actAllB g (φR i))‖ ≤ 1 := by
        have hmem : ∀ i ∈ T2, ‖cinnerB (φR i) (actAllB g (φR i))‖ ≤ 1 := fun i hi => by
          cases i with
          | inl _ => exfalso; exact absurd (Finset.mem_filter.mp hi).2 (by simp)
          | inr y => exact hrem_le1 y q.1 q.2.1 q.2.2
        have hle : ∀ s : Finset P.Idx, (∀ i ∈ s, ‖cinnerB (φR i) (actAllB g (φR i))‖ ≤ 1) →
            ∏ i ∈ s, ‖cinnerB (φR i) (actAllB g (φR i))‖ ≤ 1 := fun s hs => by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha]
            exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _)
              (hs a (Finset.mem_insert_self a s))).trans (ih fun i hi => hs i (Finset.mem_insert_of_mem hi))
        exact hle T2 hmem
      have hT1 : ∏ i ∈ T1, ‖cinnerB (φR i) (actAllB g (φR i))‖ = ∏ j ∈ Finset.univ \ Sc, ‖Fcube j q.1 q.2.1 q.2.2‖ :=
        Finset.prod_bij (fun i hi => match i with | Sum.inl j => j | Sum.inr _ => absurd (Finset.mem_filter.mp hi).2 (by simp))
          (fun i hi => by
            cases i with
            | inl j => exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, mt (hmem_Sc j).mpr (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2⟩
            | inr _ => exfalso; exact absurd (Finset.mem_filter.mp hi).2 (by simp))
          (fun a ha b hb he => by
            cases a with
            | inr _ => exfalso; exact absurd (Finset.mem_filter.mp ha).2 (by simp)
            | inl aj => cases b with
              | inr _ => exfalso; exact absurd (Finset.mem_filter.mp hb).2 (by simp)
              | inl bj => exact congrArg Sum.inl he)
          (fun j hj => ⟨Sum.inl j, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, mt (hmem_Sc j).mp (Finset.mem_sdiff.mp hj).2⟩, rfl⟩, rfl⟩)
          (fun i hi => by
            cases i with
            | inl j => exact congrArg norm (hFcube_eq j q.1 q.2.1 q.2.2)
            | inr _ => exfalso; exact absurd (Finset.mem_filter.mp hi).2 (by simp))
      exact (mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => norm_nonneg _) hT2).trans_eq hT1
    have hpr2 : (∏ i ∈ Sidx, (cinnerB (φR i) (φR i)).re) = ∏ j ∈ Sc, mB j := by
      let T1 : Finset P.Idx := Sidx.filter fun i => i matches Sum.inl _
      let T2 : Finset P.Idx := Sidx.filter fun i => !(i matches Sum.inl _)
      have hdisj : Disjoint T1 T2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
      have hun : T1 ∪ T2 = Sidx := by ext i; simp only [T1, T2, Finset.mem_union, Finset.mem_filter]; cases i <;> simp
      rw [← hun, Finset.prod_union hdisj]
      have hT2 : ∏ i ∈ T2, (cinnerB (φR i) (φR i)).re = 1 :=
        Finset.prod_eq_one fun i hi => by
          cases i with
          | inl _ => exfalso; exact absurd (Finset.mem_filter.mp hi).2 (by simp)
          | inr y => exact hnorm_φR (Sum.inr y)
      rw [hT2, mul_one]
      exact Finset.prod_bij (fun i hi => match i with | Sum.inl j => j | Sum.inr _ => absurd (Finset.mem_filter.mp hi).2 (by simp))
        (fun i hi => by cases i with | inl j => exact (hmem_Sc j).mp (Finset.mem_filter.mp hi).1 | inr _ => exfalso; exact absurd (Finset.mem_filter.mp hi).2 (by simp))
        (fun a ha b hb he => by
          cases a with
          | inr _ => exfalso; exact absurd (Finset.mem_filter.mp ha).2 (by simp)
          | inl aj => cases b with
            | inr _ => exfalso; exact absurd (Finset.mem_filter.mp hb).2 (by simp)
            | inl bj => exact congrArg Sum.inl he)
        (fun j hj => ⟨Sum.inl j, Finset.mem_filter.mpr ⟨(hmem_Sc j).mpr hj, rfl⟩, rfl⟩)
        (fun i hi => by cases i with | inl j => exact hnorm_φR (Sum.inl j) | inr _ => exfalso; exact absurd (Finset.mem_filter.mp hi).2 (by simp))
    rw [hpr2]
    calc (∏ i ∈ Finset.univ \ Sidx, ‖cinnerB (φR i) (actAllB g (φR i))‖) * ∏ j ∈ Sc, mB j
        ≤ (∏ j ∈ Finset.univ \ Sc, ‖Fcube j q.1 q.2.1 q.2.2‖) * ∏ j ∈ Sc, mB j :=
          mul_le_mul_of_nonneg_right hpr1 (Finset.prod_nonneg fun j _ => (hm_pos j).le)
      _ ≤ (Real.exp (-(c0 / 2048 / 2) * Vn * vNorm q.1 q.2.1 ^ 2) * ∏ j ∈ Finset.univ \ Sc, mB j) * ∏ j ∈ Sc, mB j :=
          mul_le_mul_of_nonneg_right (hdec2 Sc hSc_card q.1 q.2.1 q.2.2 hv_ge) (Finset.prod_nonneg fun j _ => (hm_pos j).le)
      _ = Real.exp (-(c0 / 2048 / 2) * Vn * vNorm q.1 q.2.1 ^ 2) * mTot := by
          rw [mul_assoc, Finset.prod_sdiff (Finset.subset_univ Sc)]
  dsimp [gE]; rw [norm_mul, norm_mul, norm_pow, ← Complex.star_def]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hhalf]
  have hsub : ‖cinner ψ (actAll g ψ) - cinner ψ (actAll g (swapState e.1 (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) ψ))‖ ≤
      2 * (Real.exp (-(c0 / 2048 / 2) * Vn * vNorm q.1 q.2.1 ^ 2) * mTot) :=
    (norm_sub_le _ _).trans (by linarith only [hd1, hsw_le])
  have := mul_le_mul (hsu_le1 q.1 q.2.1 q.2.2) (mul_le_mul_of_nonneg_left hsub (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (by positivity) (by norm_num)
  linarith only [this]

/-- Exact norm and energy bound for the smoothly twisted `mkSlabPartGen` family using `site_hopf_bounds`,
`intra_edge_kernel_le`, `cross_edge_kernel_le`, and `cinner_cross_swap_eq`. -/
theorem site_block_proj_W_lower {l m z r : ℕ}
    (hzm : z * m + r = l + 3) (hm1 : 1 ≤ m) (hz64 : 64 ≤ z) (hrm : r ≤ m)
    (hstep : 2 * Real.pi * (m : ℝ) / (l + 3 : ℝ) ≤ 1 / 16)
    (hvol_half : (V (torus l) : ℝ) ≤ 2 * (z : ℝ) ^ 3 * (m : ℝ) ^ 3)
    {K : ℕ} (deg : Fin z × Fin z × Fin z → ℕ)
    (hdeg_le : ∀ j, deg j ≤ K)
    (hdeg_indep : ∀ j0 j1 j2, deg (j0, j1, j2) = deg (⟨0, by omega⟩, j1, j2))
    (hk_fit : 2 * K + 1 ≤ m ^ 3)
    {x c0 : ℝ} (hc0 : 0 < c0) (hx_lo : c0 ≤ x) (hx_hi : x ≤ 1 / 2)
    {p : ℕ} (h2p : 2 * p ≤ V (torus l))
    (hk_eq : ((V (torus l) - 2 * p : ℕ) : ℝ) = ((V (torus l) - 2 * ∑ j, deg j : ℕ) : ℝ) * (1 - 2 * x))
    (h2d_le : 2 * ∑ j, deg j ≤ V (torus l))
    (h2d_le_p : ∑ j, deg j ≤ p)
    {C0 εh δct : ℝ} (hεh : 0 < εh) (hεh1 : εh ≤ 1 / 4) (hδct : 0 < δct) (hδct1 : δct ≤ 1 / 4)
    (hC0_lo : 1000 / (c0 / 2048) ≤ C0)
    (hC0_log : 32 * Real.log (V (torus l) : ℝ) ≤ (c0 / 2048) * C0 ^ 2)
    (hm3_big : 4 * (K : ℝ) + 4096 * (K : ℝ) / c0 + (16 / c0) * ((K : ℝ) * Real.log ((m : ℝ) ^ 3) + 1) ≤ (m : ℝ) ^ 3)
    (hC0_def : ∀ A1 C1 : ℝ,
      C1 = max 1 ((256 * ((K : ℝ) + 1) / c0) ^ 2) →
      A1 = 8 * (K : ℝ) * (1 + 4 * (K : ℝ) * (1 + 4 * C1) ^ K) →
      (z : ℝ) ^ 3 * A1 * (2 * Real.pi * (m : ℝ) / R l) *
        (C0 / Real.sqrt (V (torus l) : ℝ) + (m : ℝ) ^ 3 * (C0 / Real.sqrt (V (torus l) : ℝ)) ^ 2) ≤ εh / 8 ∧
      2 * Real.pi * A1 ≤ (c0 / 1024) * (m : ℝ) ^ 2 * R l * (C0 / Real.sqrt (V (torus l) : ℝ)) ∧
      2 * Real.pi * A1 * ((m : ℝ) / R l) ≤ c0 / 1024 ∧
      8 * (K : ℝ) * (z : ℝ) ^ 2 * (C0 / Real.sqrt (V (torus l) : ℝ)) ≤ εh / 16 ∧
      2 * (V (torus l) : ℝ) * (4 * C0 / Real.sqrt (V (torus l) : ℝ)) ^ 3 / 3 ≤ εh / 16 ∧
      C0 / Real.sqrt (V (torus l) : ℝ) ≤ εh / 16 ∧
      1 / (2 * Real.sqrt (V (torus l) : ℝ)) ≤ C0 / Real.sqrt (V (torus l) : ℝ) ∧
      (m : ℝ) ^ 3 * (C0 / Real.sqrt (V (torus l) : ℝ)) ^ 2 ≤ C1 ∧
      16 * (K : ℝ) * C0 ^ 2 / (m : ℝ) ^ 3 ≤ εh)
    (hV_big : (10 ^ 16 : ℝ) / c0 ^ 4 ≤ (V (torus l) : ℝ))
    (hsmall_schur : 4 * (K : ℝ) * (m : ℝ) ^ 3 * (C0 / Real.sqrt (V (torus l) : ℝ)) ^ 2 ≤ δct ^ 2)
    (hsmall_K_m3 : ((K : ℝ) + 1) / (m : ℝ) ^ 3 ≤ δct ^ 2)
    (hsmall_P1 : (1 + 4 * (m : ℝ) ^ 3 * (C0 / Real.sqrt (V (torus l) : ℝ)) ^ 2) ^ (2 * K) ≤ 1 + εh)
    (hsmall_tail : 16 * (V (torus l) : ℝ) ^ 2 * (1 / (4000 * (V (torus l) : ℝ) ^ 4 * Real.sqrt (V (torus l) : ℝ))) ≤
      εh * (1 / (400 * (V (torus l) : ℝ) * Real.sqrt (V (torus l) : ℝ))))
    (hsmall_inv : (1 + εh) ^ 4 / (1 - εh) ^ 4 ≤ 1 + 12 * εh)
    (hsmall_gap : FerroSpinGap.gap l ≤ 1 / 2)
    (hsmall_BV : 1 ≤ x * (1 - x) * FerroSpinGap.gap l * (V (torus l) : ℝ))
    (φ : ∀ j : Fin z × Fin z × Fin z, Finset (X (rectBox (fun _ => m))) → ℝ)
    (hsupp : ∀ j S, S.card ≠ deg j → φ j S = 0)
    (htop : ∀ j, LpB (fun S => (φ j S : ℂ)) = 0)
    (hmass_pos : ∀ j, 0 < ∑ S, φ j S ^ 2) :
    let toX : Fin z × Fin z × Fin z → X (rectBox (fun _ => m)) → X (torus l) :=
      fun ⟨j0, j1, j2⟩ u t =>
        (((if t = 0 then j0.val else if t = 1 then j1.val else j2.val) * m + (u t).val : ℕ) : ZMod (l + 3))
    let P := mkSlabPartGen l m z r hzm hm1 (by omega) deg (fun j => by have := hdeg_le j; omega)
    let φ_all : ∀ i : P.Idx, Finset (P.site i) → ℝ := fun i => match i with
      | Sum.inl j => φ j
      | Sum.inr _ => fun S => if S = ∅ then 1 else 0
    let ψ : CState l := P.prodState (fun i =>
      actSiteAll (fun a => rotMat x (ωSite l (P.equiv ⟨i, a⟩))) (fun S => (φ_all i S : ℂ)))
    let mB : Fin z × Fin z × Fin z → ℝ := fun j => ∑ S, φ j S ^ 2
    let mTot : ℝ := ∏ j, mB j
    let Ecr := Finset.univ.filter (fun e : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l) =>
      (P.equiv.symm e.1).1 ≠ (P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e)).1)
    let dB : Fin z × Fin z × Fin z → ℝ := fun j =>
      (1 / 2 : ℝ) * ∑ e ∈ Ecr,
        ∑ S ∈ Finset.univ.filter (fun S : Finset (X (rectBox (fun _ => m))) =>
          (∃ a, toX j a = e.1 ∧ a ∈ S) ∨
          (∃ a, toX j a = Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e ∧ a ∈ S)),
          φ j S ^ 2
    mTot / (400 * (V (torus l) : ℝ) * Real.sqrt (V (torus l) : ℝ)) ≤ cnormSq (projS l p ψ) ∧
    (hFormC (projS l p ψ) / cnormSq (projS l p ψ) ≤
      (1 + 20 * εh + 100 * δct) *
        ((∑ j, ((1 / 4 : ℝ) * ∑ e : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l),
            P.edgeIntEnergy φ_all (Sum.inl j) e + dB j) / mB j) +
          x * (1 - x) * FerroSpinGap.gap l * (V (torus l) : ℝ))) := by
  intro toX P φ_all ψ mB mTot Ecr dB
  letI : ∀ i : P.Idx, Fintype (P.site i) := P.fintypeSite
  letI : ∀ i : P.Idx, DecidableEq (P.site i) := P.decEqSite
  letI : ∀ j : Fin z × Fin z × Fin z, Fintype (P.site (Sum.inl j)) :=
    fun _ => (inferInstance : Fintype (X (rectBox (fun _ => m))))
  letI : ∀ j : Fin z × Fin z × Fin z, DecidableEq (P.site (Sum.inl j)) :=
    fun _ => (inferInstance : DecidableEq (X (rectBox (fun _ => m))))
  letI : ∀ y : {y : X (torus l) // ∃ t : Fin 3, z * m ≤ (y t).val}, Fintype (P.site (Sum.inr y)) :=
    fun _ => (inferInstance : Fintype Unit)
  letI : ∀ y : {y : X (torus l) // ∃ t : Fin 3, z * m ≤ (y t).val}, DecidableEq (P.site (Sum.inr y)) :=
    fun _ => (inferInstance : DecidableEq Unit)
  obtain ⟨hdec1, hdec2, hIg_lo, hball, htail⟩ :=
    site_hopf_bounds hzm hm1 hz64 hrm hstep hvol_half deg hdeg_le hdeg_indep hk_fit
      hc0 hx_lo hx_hi h2p hk_eq h2d_le h2d_le_p hεh hεh1 hC0_lo hC0_log hm3_big hC0_def hV_big
      φ hsupp htop hmass_pos
  let Rem := {y : X (torus l) // ∃ t : Fin 3, z * m ≤ (y t).val}
  let φR : ∀ i : P.Idx, Finset (P.site i) → ℂ := fun i =>
    actSiteAll (fun a => rotMat x (ωSite l (P.equiv ⟨i, a⟩))) (fun S => (φ_all i S : ℂ))
  let Fcube : Fin z × Fin z × Fin z → ℝ → ℝ → ℝ → ℂ := fun j α β γ =>
    let φRj := actSiteAll (fun u => rotMat x (ωSite l (toX j u))) (fun S => (φ j S : ℂ))
    cinnerB φRj (actAllB (su2 α β γ) φRj)
  let Frem : ℝ → ℝ → ℝ → ℂ := fun α β γ => ∏ y : Rem, polyF x (ωSite l y.1) α β γ
  let Gall : ℝ → ℝ → ℝ → ℂ := fun α β γ =>
    (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) * (∏ j, Fcube j α β γ) * Frem α β γ
  have hFcube_eq : ∀ j α β γ, cinnerB (φR (Sum.inl j)) (actAllB (su2 α β γ) (φR (Sum.inl j))) = Fcube j α β γ := by
    intro j α β γ
    dsimp only [φR, Fcube, φ_all]
    rfl
  set Ig : ℝ := (hopfInt Gall).re
  set Vn : ℝ := (V (torus l) : ℝ)
  set t : ℝ := x * (1 - x) * FerroSpinGap.gap l
  set dom := Set.Ioc (0 : ℝ) (Real.pi / 2) ×ˢ (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi))
  set Bset : Set (ℝ × ℝ × ℝ) := {q | vNorm q.1 q.2.1 ≤ C0 / Real.sqrt Vn}
  set tailI : ℝ := 1 / (4000 * Vn ^ 4 * Real.sqrt Vn)
  have hx0 : 0 ≤ x := hc0.le.trans hx_lo
  have hx1' : x ≤ 1 := hx_hi.trans (by norm_num)
  have hVp : 0 < Vn := lt_of_lt_of_le (by positivity) hV_big
  have hV1 : (1 : ℝ) ≤ Vn := le_trans (by
    have h1 : (1 : ℝ) ≤ (V (torus l) : ℝ) := by
      have : 0 < V (torus l) := by rw [V]; exact pow_pos (by omega) 3
      exact_mod_cast this
    exact h1) le_rfl
  have hm_pos : ∀ j, 0 < mB j := hmass_pos
  have hmTot_pos : 0 < mTot := Finset.prod_pos fun j _ => hm_pos j
  have hIg_pos : 0 < Ig :=
    lt_of_lt_of_le (div_pos hmTot_pos (mul_pos (mul_pos (by norm_num) hVp) (Real.sqrt_pos.mpr hVp))) hIg_lo
  have hgap_nn : 0 ≤ FerroSpinGap.gap l := by
    unfold FerroSpinGap.gap; linarith only [Real.cos_le_one (2 * Real.pi / FerroSpinGap.R l)]
  have ht_nn : 0 ≤ t :=
    mul_nonneg (mul_nonneg hx0 (sub_nonneg.mpr hx1')) hgap_nn
  have hlgμ_pos : 0 < lgμ := by unfold lgμ; positivity
  have hlgμ_le1 : lgμ ≤ 1 := by
    unfold lgμ; rw [div_le_one (by positivity)]
    nlinarith only [Real.pi_gt_three]
  have hC0_le4 : C0 / Real.sqrt Vn ≤ εh / 16 := (hC0_def _ _ rfl rfl).2.2.2.2.2.1
  have hcard_cube : ∀ j : Fin z × Fin z × Fin z, Fintype.card (P.site (Sum.inl j)) = m ^ 3 := fun _ => by
    change Fintype.card (X (rectBox (fun _ => m))) = m ^ 3
    rw [Conjectures.EdgePublic.FerroSingleDeficitEntropy.card_X]; simp [V, rectBox]
  have hFrem_eq : ∀ α β γ, ∏ y : Rem, cinnerB (φR (Sum.inr y)) (actAllB (su2 α β γ) (φR (Sum.inr y))) = Frem α β γ :=
    fun α β γ => Finset.prod_congr rfl fun y _ => by
      have h1 : φR (Sum.inr y) = actSiteAll (fun _ : Unit => rotMat x (ωSite l y.1)) (fun S : Finset Unit => if S = ∅ then 1 else 0) := by
        dsimp only [φR, φ_all]
        refine congrArg (actSiteAll (fun _ : Unit => rotMat x (ωSite l y.1))) (funext fun S => ?_)
        by_cases hS : S = ∅
        · rw [ite_eq_left hS]; change (1 : ℂ) = if S = ∅ then 1 else 0; rw [ite_eq_left hS]
        · rw [ite_eq_right hS]; change (0 : ℂ) = if S = ∅ then 1 else 0; rw [ite_eq_right hS]
      exact (congrArg₂ cinnerB h1 (congrArg (actAllB (su2 α β γ)) h1)).trans
        (rem_site_quad_eq_polyF hx0 hx1' (ωSite_norm l y.1) α β γ)
  have hc_ψ : ∀ α β γ, cinner ψ (actAll (su2 α β γ) ψ) = (∏ j, Fcube j α β γ) * Frem α β γ := fun α β γ => by
    rw [cinner_prodState_actAll_eq]
    have hsp := Fintype.prod_sum_type (fun i : P.Idx => cinnerB (φR i) (actAllB (su2 α β γ) (φR i)))
    have hinl : ∏ j : Fin z × Fin z × Fin z, cinnerB (φR (Sum.inl j)) (actAllB (su2 α β γ) (φR (Sum.inl j))) =
        ∏ j, Fcube j α β γ := Finset.prod_congr rfl fun j _ => hFcube_eq j α β γ
    exact hsp.trans (congrArg₂ (· * ·) hinl (hFrem_eq α β γ))
  have hneg_cancel : (-1 : ℂ) ^ (V (torus l) - 2 * p) * (-1 : ℂ) ^ (V (torus l)) = 1 := by
    rw [← pow_add, show V (torus l) - 2 * p + V (torus l) = 2 * (V (torus l) - p) by omega,
      pow_mul]; norm_num
  have hcont_cinner : ∀ (u v : CState l), Continuous (fun q : ℝ × ℝ × ℝ =>
      (star (su2 q.1 q.2.1 q.2.2 0 0)) ^ (V (torus l) - 2 * p) * cinner u (actAll (su2 q.1 q.2.1 q.2.2) v)) :=
    b2g_cont_cinner (p := p)
  -- (1) Norm lower bound via `cnormSq_projS_eq`.
  have hcnorm_eq : cnormSq (projS l p ψ) = ((V (torus l) - 2 * p + 1 : ℕ) : ℝ) * Ig := by
    rw [cnormSq_projS_eq h2p ψ]
    exact congrArg (fun f => ((V (torus l) - 2 * p + 1 : ℕ) : ℝ) * (hopfInt f).re)
      (funext fun α => funext fun β => funext fun γ => by rw [hc_ψ]; dsimp [Gall]; ring)
  have hnorm_lo : mTot / (400 * Vn * Real.sqrt Vn) ≤ cnormSq (projS l p ψ) := by
    rw [hcnorm_eq]
    have hfac1 : (1 : ℝ) ≤ ((V (torus l) - 2 * p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    exact hIg_lo.trans (le_mul_of_one_le_left hIg_pos.le hfac1)
  -- (2) Energy upper bound via `hFormC_projS_eq` and `hopfInt_eq_lgvol3`.
  have hGall_lg : Ig = lgμ * ∫ q, Real.sin (2 * q.1) * (Gall q.1 q.2.1 q.2.2).re ∂lgvol3 := by
    have hGeq : Gall = fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) * cinner ψ (actAll (su2 α β γ) ψ) := by
      funext α β γ; rw [hc_ψ]; dsimp [Gall]; ring
    rw [show Ig = (hopfInt Gall).re from rfl, hGeq]
    refine hopfInt_eq_lgvol3 _ (hcont_cinner ψ ψ) ?_ ?_ ?_
    · intro α β γ; obtain ⟨hs, _, _⟩ := su2_shift_sym α β γ
      rw [hs, actAll_neg]; unfold cinner
      rw [Matrix.neg_apply, star_neg, neg_eq_neg_one_mul (star (su2 α β γ 0 0)), mul_pow]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show (∑ A : Finset (FerroSpinGap.X l), star (ψ A) * ((-1 : ℂ) ^ V (torus l) * actAll (su2 α β γ) ψ A)) =
          (-1 : ℂ) ^ V (torus l) * ∑ A : Finset (FerroSpinGap.X l), star (ψ A) * actAll (su2 α β γ) ψ A by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
      linear_combination (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
        (∑ A : Finset (FerroSpinGap.X l), star (ψ A) * actAll (su2 α β γ) ψ A) * hneg_cancel
    · intro α β γ; rw [(su2_shift_sym α β γ).2.1]
    · intro α β γ; rw [(su2_shift_sym α β γ).2.2]
  let gE : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l) → ℝ → ℝ → ℝ → ℂ := fun e α β γ =>
    (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
      ((1 / 2 : ℂ) * (cinner ψ (actAll (su2 α β γ) ψ) -
        cinner ψ (actAll (su2 α β γ) (swapState e.1 (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) ψ))))
  have hForm_eq : hFormC (projS l p ψ) =
      ((V (torus l) - 2 * p + 1 : ℕ) : ℝ) * ∑ e : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l),
        lgμ * ∫ q, Real.sin (2 * q.1) * (gE e q.1 q.2.1 q.2.2).re ∂lgvol3 :=
    b2g_hForm_eq h2p ψ
  -- Helper: integrability on `lgvol3` of any continuous function on `ℝ × ℝ × ℝ`.
  have hres_lg : lgvol3 = MeasureTheory.volume.restrict dom := by
    unfold lgvol3
    rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict]
    rfl
  have hlg_meas : ∀ {f : ℝ × ℝ × ℝ → ℝ}, Continuous f → MeasureTheory.Integrable f lgvol3 := by
    intro f hf
    let Kbox : Set (ℝ × ℝ × ℝ) := Set.Icc 0 (Real.pi / 2) ×ˢ (Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Set.Icc 0 (2 * Real.pi))
    have hKc : IsCompact Kbox := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hdom_sub : dom ⊆ Kbox := Set.prod_mono Set.Ioc_subset_Icc_self (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [hres_lg]
    exact (hf.continuousOn.integrableOn_compact hKc).mono_set hdom_sub
  have hBset_meas : MeasurableSet Bset := isClosed_le (by
    unfold vNorm; fun_prop) continuous_const |>.measurableSet
  have hsin_nn : ∀ᵐ q ∂lgvol3, 0 ≤ Real.sin (2 * q.1) := by
    rw [hres_lg]
    refine (MeasureTheory.ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))).mono ?_
    intro q hq; exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hq.1.1]) (by linarith [hq.1.2])
  have hdom_ae : ∀ᵐ q ∂lgvol3, q ∈ dom := by
    rw [hres_lg]; exact MeasureTheory.ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))
  have hsu_le1 : ∀ α β γ : ℝ, ‖star (su2 α β γ 0 0)‖ ^ (V (torus l) - 2 * p) ≤ 1 := fun α β γ =>
    pow_le_one₀ (norm_nonneg _) (by
      rw [norm_star]; have h00 := congrFun (congrFun (su2_unitary α β γ) 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h00
      simp only [Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h00
      have hre := congrArg Complex.re h00
      simp only [Complex.add_re, Complex.one_re, Complex.star_def, mul_comm _ (su2 α β γ _ _),
        Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hre
      nlinarith only [hre, norm_nonneg (su2 α β γ 0 0), sq_nonneg ‖su2 α β γ 1 0‖])
  have hge_tail := b2g2_hge_tail (p := p) hzm hm1 hz64 deg hdeg_le hk_fit hc0 hx0 hx1' φ hmass_pos hVp hdec1 hdec2 hc_ψ
  have hc_e_all : ∀ e, Continuous (fun q : ℝ × ℝ × ℝ => Real.sin (2 * q.1) * (gE e q.1 q.2.1 q.2.2).re) := fun e => by
    have hc_ci : ∀ u : CState l, Continuous (fun q : ℝ × ℝ × ℝ => (star (su2 q.1 q.2.1 q.2.2 0 0)) ^ (V (torus l) - 2 * p) * cinner ψ (actAll (su2 q.1 q.2.1 q.2.2) u)) :=
      fun u => b2g_cont_cinner (p := p) ψ u
    have hc_g : Continuous (fun q : ℝ × ℝ × ℝ => gE e q.1 q.2.1 q.2.2) :=
      (((hc_ci ψ).sub (hc_ci (swapState e.1 (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) ψ))).const_mul (1 / 2 : ℂ)).congr fun q => by
        change (1 / 2 : ℂ) * (_ - _) = _ * ((1 / 2 : ℂ) * (_ - _)); rw [← mul_sub, mul_left_comm]
    exact (Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul (Complex.continuous_re.comp hc_g)
  have hc_G_all : Continuous (fun q : ℝ × ℝ × ℝ => Real.sin (2 * q.1) * (Gall q.1 q.2.1 q.2.2).re) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul (Complex.continuous_re.comp
      ((hcont_cinner ψ ψ).congr fun q => by rw [hc_ψ]; dsimp [Gall]; ring))
  have htail_I_bd : ∀ e, lgμ * ∫ q in Bsetᶜ, Real.sin (2 * q.1) * (gE e q.1 q.2.1 q.2.2).re ∂lgvol3 ≤ mTot * tailI := fun e => by
    have hc_e := hc_e_all e
    have hc_exp : Continuous (fun q : ℝ × ℝ × ℝ => Real.sin (2 * q.1) * (Real.exp (-(c0 / 2048 / 2) * Vn * vNorm q.1 q.2.1 ^ 2) * mTot)) := by
      unfold vNorm; fun_prop
    have hle_int : ∫ q in Bsetᶜ, Real.sin (2 * q.1) * (gE e q.1 q.2.1 q.2.2).re ∂lgvol3 ≤
        mTot * ∫ q in Bsetᶜ, Real.sin (2 * q.1) * Real.exp (-(c0 / 2048 / 2) * Vn * vNorm q.1 q.2.1 ^ 2) ∂lgvol3 := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono_ae (hlg_meas hc_e).integrableOn
        ((hlg_meas hc_exp).integrableOn.congr_fun (fun q _ => by ring) hBset_meas.compl) ?_
      filter_upwards [MeasureTheory.ae_restrict_of_ae hsin_nn, MeasureTheory.ae_restrict_mem hBset_meas.compl] with q hsn hq
      have hre : (gE e q.1 q.2.1 q.2.2).re ≤ Real.exp (-(c0 / 2048 / 2) * Vn * vNorm q.1 q.2.1 ^ 2) * mTot :=
        (Complex.re_le_norm _).trans (hge_tail e q hq)
      nlinarith only [hsn, hre]
    have hnn_int : 0 ≤ mTot * tailI := mul_nonneg hmTot_pos.le (by positivity)
    exact (mul_le_mul_of_nonneg_left (hle_int.trans (mul_le_mul_of_nonneg_left htail hmTot_pos.le)) hlgμ_pos.le).trans
      (mul_le_of_le_one_left hnn_int hlgμ_le1)
  -- (3) Combine `Bset` and `Bsetᶜ` bounds for `Ig`.
  have hBset_Ig : lgμ * ∫ q in Bset, Real.sin (2 * q.1) * (Gall q.1 q.2.1 q.2.2).re ∂lgvol3 ≤
      (1 + εh / (16 * Vn ^ 2)) * Ig := by
    have hc_G := hc_G_all
    have hc_exp : Continuous (fun q : ℝ × ℝ × ℝ => Real.sin (2 * q.1) * (Real.exp (-(c0 / 2048 / 2) * Vn * vNorm q.1 q.2.1 ^ 2) * mTot)) := by
      unfold vNorm; fun_prop
    have hsplit := MeasureTheory.integral_add_compl hBset_meas (hlg_meas hc_G)
    have hneg_bd : ∫ q in Bsetᶜ, Real.sin (2 * q.1) * (-(Gall q.1 q.2.1 q.2.2).re) ∂lgvol3 ≤
        mTot * tailI := by
      have h1 : ∫ q in Bsetᶜ, Real.sin (2 * q.1) * (-(Gall q.1 q.2.1 q.2.2).re) ∂lgvol3 ≤
          mTot * ∫ q in Bsetᶜ, Real.sin (2 * q.1) * Real.exp (-(c0 / 2048 / 2) * Vn * vNorm q.1 q.2.1 ^ 2) ∂lgvol3 := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_mono_ae ((hlg_meas hc_G).neg.integrableOn.congr_fun (fun q _ => by dsimp only [Pi.neg_apply]; ring) hBset_meas.compl)
          ((hlg_meas hc_exp).integrableOn.congr_fun (fun q _ => by ring) hBset_meas.compl) ?_
        filter_upwards [MeasureTheory.ae_restrict_of_ae hsin_nn, MeasureTheory.ae_restrict_mem hBset_meas.compl] with q hsn hq
        have hv_ge : C0 / Real.sqrt Vn ≤ vNorm q.1 q.2.1 := le_of_not_ge (by simpa [Bset] using hq)
        have hGn : -(Gall q.1 q.2.1 q.2.2).re ≤ ‖Gall q.1 q.2.1 q.2.2‖ := by
          have := Complex.abs_re_le_norm (Gall q.1 q.2.1 q.2.2); linarith [neg_le_abs (Gall q.1 q.2.1 q.2.2).re]
        have hGbd : ‖Gall q.1 q.2.1 q.2.2‖ ≤ Real.exp (-(c0 / 2048 / 2) * Vn * vNorm q.1 q.2.1 ^ 2) * mTot := by
          dsimp [Gall]; rw [mul_assoc, norm_mul, norm_pow]
          refine (mul_le_mul (hsu_le1 q.1 q.2.1 q.2.2) (hdec1 q.1 q.2.1 q.2.2 hv_ge) (norm_nonneg _) (by norm_num)).trans ?_
          rw [one_mul]; refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hmTot_pos.le
          have hnn : 0 ≤ (c0 / 2048 / 2) * Vn * vNorm q.1 q.2.1 ^ 2 := mul_nonneg (mul_nonneg (by positivity) hVp.le) (sq_nonneg _)
          linarith only [hnn]
        nlinarith only [hsn, hGn, hGbd]
      exact h1.trans (mul_le_mul_of_nonneg_left htail hmTot_pos.le)
    have htail_Ig : mTot * tailI ≤ (εh / (16 * Vn ^ 2)) * Ig := by
      have h1 : tailI ≤ (εh / (16 * Vn ^ 2)) * (1 / (400 * Vn * Real.sqrt Vn)) := by
        rw [show εh / (16 * Vn ^ 2) * (1 / (400 * Vn * Real.sqrt Vn)) =
            εh * (1 / (400 * Vn * Real.sqrt Vn)) / (16 * Vn ^ 2) by ring, le_div_iff₀ (by positivity)]
        linarith only [hsmall_tail]
      calc mTot * tailI ≤ mTot * ((εh / (16 * Vn ^ 2)) * (1 / (400 * Vn * Real.sqrt Vn))) :=
            mul_le_mul_of_nonneg_left h1 hmTot_pos.le
        _ = (εh / (16 * Vn ^ 2)) * (mTot / (400 * Vn * Real.sqrt Vn)) := by ring
        _ ≤ (εh / (16 * Vn ^ 2)) * Ig := mul_le_mul_of_nonneg_left hIg_lo (by positivity)
    have hB_eq : ∫ q in Bset, Real.sin (2 * q.1) * (Gall q.1 q.2.1 q.2.2).re ∂lgvol3 =
        (∫ q, Real.sin (2 * q.1) * (Gall q.1 q.2.1 q.2.2).re ∂lgvol3) +
        ∫ q in Bsetᶜ, Real.sin (2 * q.1) * (-(Gall q.1 q.2.1 q.2.2).re) ∂lgvol3 := by
      have : ∫ q in Bsetᶜ, Real.sin (2 * q.1) * (-(Gall q.1 q.2.1 q.2.2).re) ∂lgvol3 =
          -∫ q in Bsetᶜ, Real.sin (2 * q.1) * (Gall q.1 q.2.1 q.2.2).re ∂lgvol3 := by
        rw [← MeasureTheory.integral_neg]; exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ => by ring)
      linarith only [hsplit, this]
    rw [hB_eq, mul_add, ← hGall_lg]
    have := mul_le_of_le_one_left (mul_nonneg hmTot_pos.le (by positivity : 0 ≤ tailI)) hlgμ_le1
    linarith only [mul_le_mul_of_nonneg_left hneg_bd hlgμ_pos.le, this, htail_Ig]
  -- (4) Define exact per-edge weight `K_e` and bound `‖gE e q‖ ≤ (1 + 12 * εh) * K_e * (Gall q).re` on `dom ∩ Bset`.
  let tE : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l) → ℝ := fun e =>
    if e.2 = 0 then t else 0
  let occAt : ∀ (j : Fin z × Fin z × Fin z) (u : X (rectBox (fun _ => m))), ℝ := fun j u =>
    ∑ S ∈ Finset.univ.filter (fun S : Finset (X (rectBox (fun _ => m))) => u ∈ S), φ j S ^ 2
  let P1 : ℝ := (1 + 4 * (m : ℝ) ^ 3 * (C0 / Real.sqrt Vn) ^ 2) ^ (2 * K)
  let K_e : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l) → ℝ := fun e =>
    match P.equiv.symm e.1, P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) with
    | ⟨Sum.inl j1, u1⟩, ⟨Sum.inl j2, u2⟩ =>
      if j1 = j2 then
        ((1 + 4 * δct) * ((1 / 4 : ℝ) * P.edgeIntEnergy φ_all (Sum.inl j1) e) +
          (1 + 2 * δct) * (tE e * mB j1) +
          10 * δct⁻¹ * (tE e * (occAt j1 u1 + occAt j1 u2))) / mB j1
      else
        (1 + 3 * δct) * (tE e + (1 / 2 : ℝ) * (occAt j1 u1 / mB j1 + occAt j2 u2 / mB j2))
    | ⟨Sum.inl j1, u1⟩, ⟨Sum.inr _, _⟩ => (1 + 3 * δct) * (tE e + (1 / 2 : ℝ) * (occAt j1 u1 / mB j1))
    | ⟨Sum.inr _, _⟩, ⟨Sum.inl j2, u2⟩ => (1 + 3 * δct) * (tE e + (1 / 2 : ℝ) * (occAt j2 u2 / mB j2))
    | ⟨Sum.inr _, _⟩, ⟨Sum.inr _, _⟩ => (1 + 3 * δct) * tE e
  have hK_nn : ∀ e, 0 ≤ K_e e := fun e => by
    have htE : 0 ≤ tE e := by dsimp [tE]; split_ifs <;> linarith
    have ho : ∀ j u, 0 ≤ occAt j u := fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have heI : ∀ j, 0 ≤ P.edgeIntEnergy φ_all (Sum.inl j) e := fun j => by
      cases h1 : P.equiv.symm e.1 with | mk a1 b1 =>
      cases h2 : P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) with | mk a2 b2 =>
      by_cases hj : a1 = Sum.inl j ∧ a2 = Sum.inl j
      · rcases hj with ⟨rfl, rfl⟩
        rw [P.edgeIntEnergy_eq φ_all _ e b1 b2 h1 h2]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      · rw [P.edgeIntEnergy_ne φ_all (Sum.inl j) e (by rw [h1, h2]; exact hj)]
    have hK_eq_m : ∀ (i1 i2 : P.Idx) (u1 : P.site i1) (u2 : P.site i2),
        P.equiv.symm e.1 = ⟨i1, u1⟩ → P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) = ⟨i2, u2⟩ →
        0 ≤ K_e e := fun i1 i2 u1 u2 h1 h2 => by
      cases i1 <;> cases i2 <;> simp only [K_e, h1, h2]
      · rename_i j1 j2
        by_cases hj : j1 = j2
        · subst hj; simp only [ite_true]
          have := heI j1; have := ho j1 u1; have := ho j1 u2; have := hm_pos j1
          have h1d : 0 ≤ 1 + 4 * δct := by linarith
          have h2d : 0 ≤ 1 + 2 * δct := by linarith
          have h3d : 0 ≤ 10 * δct⁻¹ := by positivity
          exact div_nonneg (by positivity) (hm_pos j1).le
        · simp only [hj, ite_false]
          exact mul_nonneg (by linarith) (add_nonneg htE (mul_nonneg (by norm_num)
            (add_nonneg (div_nonneg (ho j1 u1) (hm_pos j1).le) (div_nonneg (ho j2 u2) (hm_pos j2).le))))
      · rename_i j1 _
        exact mul_nonneg (by linarith) (add_nonneg htE (mul_nonneg (by norm_num)
          (div_nonneg (ho j1 u1) (hm_pos j1).le)))
      · rename_i _ j2
        exact mul_nonneg (by linarith) (add_nonneg htE (mul_nonneg (by norm_num)
          (div_nonneg (ho j2 u2) (hm_pos j2).le)))
      · exact mul_nonneg (by linarith) htE
    cases h1 : P.equiv.symm e.1 with | mk i1 u1 =>
    cases h2 : P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) with | mk i2 u2 =>
    exact hK_eq_m i1 i2 u1 u2 h1 h2
  have hge_ball : ∀ e, ∀ q ∈ dom, q ∈ Bset →
      (gE e q.1 q.2.1 q.2.2).re ≤ (1 + 12 * εh) * K_e e * (Gall q.1 q.2.1 q.2.2).re := by
    have hgb := b2g2_hge_ball (p := p) hzm hm1 hz64 deg hdeg_le hk_fit hx0 hx_hi hεh hεh1 hδct hδct1
      hsmall_schur hsmall_P1 hsmall_inv hsmall_gap hC0_le4 φ hsupp hmass_pos hball
    intro e q hdom hq
    have h := hgb e q hdom hq
    refine le_of_eq_of_le (by dsimp only [gE, ψ, φ_all, P]) (le_of_le_of_eq h ?_)
    refine congrArg₂ (fun a b : ℝ => a * b) (congrArg (fun k : ℝ => (1 + 12 * εh) * k) ?_) (by dsimp only [Gall, Fcube, Frem, toX, Rem])
    dsimp only [K_e, tE, t, occAt, mB, φ_all, P]
    cases h1 : (mkSlabPartGen l m z r hzm hm1 (by omega) deg (fun j => by have := hdeg_le j; omega)).equiv.symm e.1 with | mk i1 u1 =>
    cases h2 : (mkSlabPartGen l m z r hzm hm1 (by omega) deg (fun j => by have := hdeg_le j; omega)).equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) with | mk i2 u2 =>
    cases i1 <;> cases i2 <;> simp only []
  -- (5) Sum over all `e : E (torus l)`.
  let E_int : ℝ := ∑ j, ((1 / 4 : ℝ) * ∑ e : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l),
      P.edgeIntEnergy φ_all (Sum.inl j) e + dB j) / mB j
  have hK_sum : ∑ e : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l), K_e e ≤
      (1 + 23 * δct) * (E_int + t * Vn) := by
    have hks := b2g_hK_sum hzm hm1 (by omega : 2 ≤ z) deg hdeg_le hk_fit hδct ht_nn hsmall_K_m3 φ hsupp hmass_pos
    refine le_of_eq_of_le ?_ (le_of_le_of_eq hks ?_)
    · refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [K_e, tE, t, occAt, mB, φ_all, P]
      cases h1 : (mkSlabPartGen l m z r hzm hm1 (by omega) deg (fun j => by have := hdeg_le j; omega)).equiv.symm e.1 with | mk i1 u1 =>
      cases h2 : (mkSlabPartGen l m z r hzm hm1 (by omega) deg (fun j => by have := hdeg_le j; omega)).equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) with | mk i2 u2 =>
      cases i1 <;> cases i2 <;> simp only [Finset.sum_filter]
      · rename_i j1 j2
        by_cases hj : j1 = j2
        · simp only [hj, ite_true]
          refine congrArg₂ (fun a b : ℝ => a / b)
            (congrArg₂ (fun a b : ℝ => a + b)
              (congrArg₂ (fun a b : ℝ => a + b) rfl
                (congrArg (fun z : ℝ => (1 + 2 * δct) * (_ * z))
                  (Fintype.sum_equiv (Equiv.refl (Finset (X (rectBox (fun _ => m))))) _ _ fun _ => rfl)))
              (congrArg (fun z : ℝ => 10 * δct⁻¹ * (_ * z))
                (congrArg₂ (fun a b : ℝ => a + b)
                  (Fintype.sum_equiv (Equiv.refl (Finset (X (rectBox (fun _ => m))))) _ _ fun _ => rfl)
                  (Fintype.sum_equiv (Equiv.refl (Finset (X (rectBox (fun _ => m))))) _ _ fun _ => rfl))))
            (Fintype.sum_equiv (Equiv.refl (Finset (X (rectBox (fun _ => m))))) _ _ fun _ => rfl)
        · simp only [hj, ite_false]
    · dsimp only [E_int, dB, Ecr, toX, mB, φ_all, P, Vn]
      simp only [Finset.sum_filter]
      refine congrArg (fun s : ℝ => (1 + 23 * δct) * (s + t * (V (torus l) : ℝ))) ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      refine congrArg₂ (fun a b : ℝ => a / b)
        (congrArg₂ (fun a b : ℝ => a + b) rfl
          (congrArg (fun z : ℝ => (1 / 2 : ℝ) * z)
            (Finset.sum_congr rfl fun e _ => by
              split_ifs
              · exact Fintype.sum_equiv (Equiv.refl (Finset (X (rectBox (fun _ => m))))) _ _ fun _ => rfl
              · rfl)))
        (Fintype.sum_equiv (Equiv.refl (Finset (X (rectBox (fun _ => m))))) _ _ fun _ => rfl)
  have hrat_bd : (∑ e : Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l),
      lgμ * ∫ q, Real.sin (2 * q.1) * (gE e q.1 q.2.1 q.2.2).re ∂lgvol3) ≤
      (1 + 20 * εh + 100 * δct) * (E_int + t * Vn) * Ig := by
    have hE_nn : 0 ≤ E_int := Finset.sum_nonneg fun j _ => div_nonneg (by
      have h1 : 0 ≤ ∑ e, P.edgeIntEnergy φ_all (Sum.inl j) e := Finset.sum_nonneg fun e _ => by
        cases h1 : P.equiv.symm e.1 with | mk a1 b1 => cases h2 : P.equiv.symm (Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e) with | mk a2 b2 =>
        by_cases hj : a1 = Sum.inl j ∧ a2 = Sum.inl j
        · rcases hj with ⟨rfl, rfl⟩; rw [P.edgeIntEnergy_eq φ_all _ e b1 b2 h1 h2]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        · rw [P.edgeIntEnergy_ne φ_all (Sum.inl j) e (by rw [h1, h2]; exact hj)]
      have h2 : 0 ≤ dB j := by dsimp [dB]; positivity
      linarith) (hm_pos j).le
    have hper_e : ∀ e, lgμ * ∫ q, Real.sin (2 * q.1) * (gE e q.1 q.2.1 q.2.2).re ∂lgvol3 ≤
        (1 + 12 * εh) * (1 + εh / (16 * Vn ^ 2)) * K_e e * Ig + mTot * tailI := fun e => by
      have hc_e := hc_e_all e
      have hc_G := hc_G_all
      rw [← MeasureTheory.integral_add_compl hBset_meas (hlg_meas hc_e), mul_add]
      have hB_le : ∫ q in Bset, Real.sin (2 * q.1) * (gE e q.1 q.2.1 q.2.2).re ∂lgvol3 ≤
          (1 + 12 * εh) * K_e e * ∫ q in Bset, Real.sin (2 * q.1) * (Gall q.1 q.2.1 q.2.2).re ∂lgvol3 := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_mono_ae (hlg_meas hc_e).integrableOn
          (((hlg_meas hc_G).const_mul ((1 + 12 * εh) * K_e e)).integrableOn.congr_fun (fun q _ => by ring) hBset_meas) ?_
        filter_upwards [MeasureTheory.ae_restrict_of_ae hsin_nn, MeasureTheory.ae_restrict_of_ae hdom_ae,
          MeasureTheory.ae_restrict_mem hBset_meas] with q hsn hdm hqb
        nlinarith only [hsn, hge_ball e q hdm hqb]
      have h1 := mul_le_mul_of_nonneg_left hB_le hlgμ_pos.le
      have h2 := mul_le_mul_of_nonneg_left hBset_Ig (by have := hK_nn e; positivity : 0 ≤ (1 + 12 * εh) * K_e e)
      linarith only [h1, h2, htail_I_bd e]
    have hcard_E : (Fintype.card (Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l)) : ℝ) ≤ 16 * Vn ^ 2 := by
      have hc : Fintype.card (Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l)) = 3 * V (torus l) := by
        change Fintype.card (X (torus l) × Fin 3) = _
        rw [Fintype.card_prod, Conjectures.EdgePublic.FerroSingleDeficitEntropy.card_X, Fintype.card_fin, mul_comm]
      rw [hc]; push_cast; nlinarith only [hV1]
    have htail_tot : (Fintype.card (Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l)) : ℝ) * (mTot * tailI) ≤
        εh * (t * Vn) * Ig := by
      calc _ ≤ 16 * Vn ^ 2 * (mTot * tailI) := mul_le_mul_of_nonneg_right hcard_E (by positivity)
        _ = mTot * (16 * Vn ^ 2 * tailI) := by ring
        _ ≤ mTot * (εh * (1 / (400 * Vn * Real.sqrt Vn))) := mul_le_mul_of_nonneg_left hsmall_tail hmTot_pos.le
        _ = εh * (mTot / (400 * Vn * Real.sqrt Vn)) := by ring
        _ ≤ εh * Ig := mul_le_mul_of_nonneg_left hIg_lo hεh.le
        _ ≤ εh * (t * Vn) * Ig := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall_BV hεh.le) hIg_pos.le
            linarith only [this]
    have hsum := Finset.sum_le_sum
      (s := (Finset.univ : Finset (Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l))))
      fun e _ => hper_e e
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul] at hsum
    have hKpull : (∑ i, (1 + 12 * εh) * (1 + εh / (16 * Vn ^ 2)) * K_e i) =
        (1 + 12 * εh) * (1 + εh / (16 * Vn ^ 2)) * ∑ e, K_e e := (Finset.mul_sum _ _ _).symm
    rw [hKpull] at hsum
    have hcoef : (1 + 12 * εh) * (1 + εh / (16 * Vn ^ 2)) * (1 + 23 * δct) + εh ≤ 1 + 20 * εh + 100 * δct := by
      have h16 : εh / (16 * Vn ^ 2) ≤ εh / 16 := div_le_div_of_nonneg_left hεh.le (by norm_num) (by nlinarith only [hV1])
      have h1 : (1 + 12 * εh) * (1 + εh / (16 * Vn ^ 2)) ≤ 1 + (49 / 4 : ℝ) * εh := by
        have := mul_le_mul_of_nonneg_left (show 1 + εh / (16 * Vn ^ 2) ≤ 1 + εh / 16 by linarith) (by linarith : 0 ≤ 1 + 12 * εh)
        nlinarith only [this, hεh, hεh1]
      have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 + 23 * δct)
      nlinarith only [h2, hεh, hεh1, hδct, hδct1]
    have hmain := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_sum (by positivity : 0 ≤ (1 + 12 * εh) * (1 + εh / (16 * Vn ^ 2)))) hIg_pos.le
    have htail_le : εh * (t * Vn) * Ig ≤ εh * (E_int + t * Vn) * Ig :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hE_nn) hεh.le) hIg_pos.le
    have hcoef_mul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (add_nonneg hE_nn (mul_nonneg ht_nn hVp.le))) hIg_pos.le
    linarith only [hsum, hmain, htail_tot, htail_le, hcoef_mul]
  refine ⟨hnorm_lo, ?_⟩
  rw [hForm_eq, hcnorm_eq]
  have hfac_pos : (0 : ℝ) < ((V (torus l) - 2 * p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  rw [mul_div_mul_left _ _ hfac_pos.ne', div_le_iff₀ hIg_pos]
  exact hrat_bd

end LowerB2g2

end FerroHelix
