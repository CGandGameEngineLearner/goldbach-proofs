import Mathlib
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.BridgeDefs

/-
Exact energy upper bound on the unforced same-cycle probability (p_s <= 1/3)
and elementary marginal/continuity lemmas for unforcedLaw1 and unforcedLaw2_gap.
-/

noncomputable section

namespace FerroBridge

open Finset BigOperators Filter Topology
open scoped Classical Matrix

/-- Exact same-cycle probability under unforcedLaw1. -/
def sameCycleProb (l : ℕ) (B : ℝ) : ℝ :=
  ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
    if π.SameCycle (r 0) (r 1) then unforcedLaw1 l B π r else 0

lemma cooling_wt_eq_p0 (l : ℕ) (t : ℝ) (σ : Equiv.Perm (X l)) :
    Cooling.wt (step (l := l)) t σ = p0 l t σ := by
  unfold Cooling.wt FSM.ww FSM.totf p0 bg tot
  rw [card_E l]
  have h1 : -(((3 * V l : ℕ) : ℝ)) * t / 2 = -3 * (V l : ℝ) * t / 2 := by
    push_cast
    ring
  rw [h1]
  rfl

lemma trace_mg_trn_empty (l : ℕ) (σ : Equiv.Perm (X l)) :
    Matrix.trace (Cooling.mg_trn (∅ : Finset (Fin 2)) σ) = wt0 σ := by
  rw [Matrix.trace, wt0_eq_tilt, Cooling.tilt_eq]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [Matrix.diag_apply, Cooling.mg_trn, Cooling.phaseG]

lemma sameCycle_conj_iff {l : ℕ} (γ π : Equiv.Perm (X l)) (x y : X l) :
    (γ⁻¹ * π * γ).SameCycle x y ↔ π.SameCycle (γ x) (γ y) := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hconj : (γ⁻¹ * π * γ) ^ k = γ⁻¹ * π ^ k * γ := by
      simpa only [inv_inv] using (conj_zpow : (γ⁻¹ * π * γ⁻¹⁻¹) ^ k = γ⁻¹ * π ^ k * γ⁻¹⁻¹)
    rw [hconj, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at hk
    have h := congrArg γ hk
    simpa [Equiv.Perm.inv_def] using h
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hconj : (γ⁻¹ * π * γ) ^ k = γ⁻¹ * π ^ k * γ := by
      simpa only [inv_inv] using (conj_zpow : (γ⁻¹ * π * γ⁻¹⁻¹) ^ k = γ⁻¹ * π ^ k * γ⁻¹⁻¹)
    rw [hconj, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hk]
    simp [Equiv.Perm.inv_def]

lemma sameCycleProb_eq (l : ℕ) (B : ℝ) :
    sameCycleProb l B =
      (1 / (bg l B wt0 * (Fintype.card (E l) : ℝ))) *
        ∑ e : E l, ∑ σ : Equiv.Perm (X l),
          if σ.SameCycle e.1 (tip e) then p0 l B σ * wt0 σ else 0 := by
  unfold sameCycleProb unforcedLaw1
  have h1 : ∀ π : Equiv.Perm (X l),
      (∑ r : Fin 2 → X l,
        if π.SameCycle (r 0) (r 1) then
          (wt0 π / (bg l B wt0 * (Fintype.card (Equiv.Perm (X l)) : ℝ) *
            (Fintype.card (E l) : ℝ))) *
          ∑ e : E l, ∑ γ : Equiv.Perm (X l),
            if γ e.1 = r 0 ∧ γ (tip e) = r 1 then p0 l B (γ⁻¹ * π * γ) else 0
        else 0) =
      (1 / (bg l B wt0 * (Fintype.card (Equiv.Perm (X l)) : ℝ) *
        (Fintype.card (E l) : ℝ))) *
      ∑ e : E l, ∑ γ : Equiv.Perm (X l),
        if π.SameCycle (γ e.1) (γ (tip e)) then p0 l B (γ⁻¹ * π * γ) * wt0 π else 0 := by
    intro π
    have hrew : ∀ r : Fin 2 → X l,
        (if π.SameCycle (r 0) (r 1) then
          (wt0 π / (bg l B wt0 * (Fintype.card (Equiv.Perm (X l)) : ℝ) *
            (Fintype.card (E l) : ℝ))) *
          ∑ e : E l, ∑ γ : Equiv.Perm (X l),
            if γ e.1 = r 0 ∧ γ (tip e) = r 1 then p0 l B (γ⁻¹ * π * γ) else 0
        else 0) =
        (1 / (bg l B wt0 * (Fintype.card (Equiv.Perm (X l)) : ℝ) *
          (Fintype.card (E l) : ℝ))) *
        ∑ e : E l, ∑ γ : Equiv.Perm (X l),
          if γ e.1 = r 0 ∧ γ (tip e) = r 1 ∧ π.SameCycle (r 0) (r 1)
          then p0 l B (γ⁻¹ * π * γ) * wt0 π else 0 := by
      intro r
      by_cases hsc : π.SameCycle (r 0) (r 1)
      · simp only [hsc, ite_true, and_true]
        rw [div_eq_mul_inv, one_div, mul_comm (wt0 π), mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ => ?_
        split_ifs <;> ring
      · simp only [hsc, ite_false, and_false, Finset.sum_const_zero, mul_zero]
    simp_rw [hrew, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.sum_eq_single ![γ e.1, γ (tip e)]]
    · simp
    · intro r _ hr
      rw [ite_eq_right_iff]
      rintro ⟨h0, h1', _⟩
      exfalso
      apply hr
      funext i
      match i with
      | ⟨0, _⟩ => exact h0.symm
      | ⟨1, _⟩ => exact h1'.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ e : E l,
      (∑ π : Equiv.Perm (X l), ∑ γ : Equiv.Perm (X l),
        if π.SameCycle (γ e.1) (γ (tip e)) then p0 l B (γ⁻¹ * π * γ) * wt0 π else 0) =
      (Fintype.card (Equiv.Perm (X l)) : ℝ) *
        ∑ σ : Equiv.Perm (X l), if σ.SameCycle e.1 (tip e) then p0 l B σ * wt0 σ else 0 := by
    intro e
    rw [Finset.sum_comm]
    have hinner : ∀ γ : Equiv.Perm (X l),
        (∑ π : Equiv.Perm (X l),
          if π.SameCycle (γ e.1) (γ (tip e)) then p0 l B (γ⁻¹ * π * γ) * wt0 π else 0) =
        ∑ σ : Equiv.Perm (X l), if σ.SameCycle e.1 (tip e) then p0 l B σ * wt0 σ else 0 := by
      intro γ
      let eqv : Equiv.Perm (X l) ≃ Equiv.Perm (X l) :=
        { toFun := fun π => γ⁻¹ * π * γ
          invFun := fun σ => γ * σ * γ⁻¹
          left_inv := fun π => by
            dsimp only
            simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
          right_inv := fun σ => by
            dsimp only
            simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] }
      refine Fintype.sum_equiv eqv _ _ fun π => ?_
      dsimp only [eqv, Equiv.coe_fn_mk]
      have hwt : wt0 (γ⁻¹ * π * γ) = wt0 π := by
        simpa only [inv_inv] using wt0_conj γ⁻¹ π
      exact ite_congr (propext (sameCycle_conj_iff γ π e.1 (tip e)).symm)
        (fun _ => by rw [hwt]) (fun _ => rfl)
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [h2, ← Finset.mul_sum]
  have hS : (Fintype.card (Equiv.Perm (X l)) : ℝ) ≠ 0 := by positivity
  field_simp [hS]

/-- Positive semidefiniteness of the ferromagnetic generator yields p_s <= 1/3 for all B >= 0. -/
theorem sameCycleProb_le_one_third (l : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    sameCycleProb l B ≤ 1 / 3 := by
  let M : Matrix (X l → Fin 2) (X l → Fin 2) ℝ :=
    Cooling.mg_sg (∅ : Finset (Fin 2)) (step (l := l))
  let H : Matrix (X l → Fin 2) (X l → Fin 2) ℝ := FDD.hk M (B / 2)
  let Em : Matrix (X l → Fin 2) (X l → Fin 2) ℝ := FDD.hk M B
  have hM_symm : Mᵀ = M := Cooling.mg_sg_tr ∅ step (fun e => ⟨e.1, tip e, rfl⟩)
  have hH_symm : Hᵀ = H := FDD.hk_transpose M hM_symm (B / 2)
  have hE_eq : Em = H * H := by
    have hadd : B / 2 + B / 2 = B := by ring
    conv_lhs => rw [show Em = FDD.hk M (B / 2 + B / 2) by rw [hadd]]
    exact FDD.hk_plus M (B / 2) (B / 2)
  have hTr_nonneg : 0 ≤ Matrix.trace (M * Em) := by
    rw [hE_eq, ← Matrix.mul_assoc, Matrix.trace_mul_comm (M * H) H]
    rw [Matrix.trace]
    refine Finset.sum_nonneg fun v _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    have hvec : (∑ w : X l → Fin 2, H v w * ∑ u : X l → Fin 2, M w u * H u v) =
        (fun w => H w v) ⬝ᵥ (M *ᵥ (fun w => H w v)) := by
      unfold dotProduct Matrix.mulVec dotProduct
      refine Finset.sum_congr rfl fun w _ => ?_
      have hvw : H v w = H w v := FDD.hk_symm M hM_symm (B / 2) v w
      rw [hvw]
    rw [hvec]
    exact Cooling.mg_sg_psd (∅ : Finset (Fin 2)) (step (l := l)) (fun w => H w v)
  have hEm_expand : Em = ∑ σ : Equiv.Perm (X l), p0 l B σ • Cooling.mg_trn (∅ : Finset (Fin 2)) σ := by
    ext w v
    simp only [Em, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Cooling.mg_sg_heat]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [cooling_wt_eq_p0]
  have hTr_Em : Matrix.trace Em = bg l B wt0 := by
    rw [hEm_expand, Matrix.trace_sum, bg_eq_sum_p0]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Matrix.trace_smul, smul_eq_mul, trace_mg_trn_empty]
  have hTr_step : ∀ e : E l,
      Matrix.trace (Cooling.mg_trn (∅ : Finset (Fin 2)) (step e) * Em) =
        ∑ σ : Equiv.Perm (X l),
          p0 l B σ * wt0 σ * (if σ.SameCycle e.1 (tip e) then (2 : ℝ) else 1 / 2) := by
    intro e
    rw [hEm_expand, Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Cooling.mg_trn_mul, trace_mg_trn_empty]
    have hconj : wt0 (step e * σ) = wt0 (σ * step e) := by
      have heq : step e * (σ * step e) * (step e)⁻¹ = step e * σ := by group
      rw [← heq, wt0_conj]
    rw [hconj]
    have hswap := cycCount_mul_swap σ (tip_ne_fst e).symm
    by_cases hsc : σ.SameCycle e.1 (tip e)
    · rw [ite_eq_left hsc, wt0_eq_two_pow_cyc, wt0_eq_two_pow_cyc]
      have hc : cycCount (σ * step e) = cycCount σ + 1 := hswap.1 hsc
      rw [hc, pow_succ]
      ring
    · rw [ite_eq_right hsc, wt0_eq_two_pow_cyc, wt0_eq_two_pow_cyc]
      have hc : cycCount (σ * step e) + 1 = cycCount σ := hswap.2 hsc
      have hpow : (2 : ℝ) ^ (cycCount σ) = (2 : ℝ) ^ (cycCount (σ * step e)) * 2 := by
        rw [← pow_succ, hc]
      rw [hpow]
      ring
  have hsum_step :
      (∑ e : E l, Matrix.trace (Cooling.mg_trn (∅ : Finset (Fin 2)) (step e) * Em)) =
        (Fintype.card (E l) : ℝ) * bg l B wt0 * ((3 / 2 : ℝ) * sameCycleProb l B + 1 / 2) := by
    simp_rw [hTr_step]
    have hsplit : ∀ e : E l,
        (∑ σ : Equiv.Perm (X l),
          p0 l B σ * wt0 σ * (if σ.SameCycle e.1 (tip e) then (2 : ℝ) else 1 / 2)) =
        (3 / 2 : ℝ) * (∑ σ : Equiv.Perm (X l),
          if σ.SameCycle e.1 (tip e) then p0 l B σ * wt0 σ else 0) +
        (1 / 2 : ℝ) * bg l B wt0 := by
      intro e
      rw [bg_eq_sum_p0, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [sameCycleProb_eq]
    have hbg : bg l B wt0 ≠ 0 := (bg_wt0_pos l hB).ne'
    have hE : (Fintype.card (E l) : ℝ) ≠ 0 := (card_E_pos l).ne'
    field_simp [hbg, hE]
  have hTr_val :
      Matrix.trace (M * Em) =
        ((Fintype.card (E l) : ℝ) / 2) * bg l B wt0 * ((1 / 2 : ℝ) - (3 / 2 : ℝ) * sameCycleProb l B) := by
    have hM_mul : M * Em =
        ((Fintype.card (E l) : ℝ) / 2) • Em -
          (1 / 2 : ℝ) • ∑ e : E l, Cooling.mg_trn (∅ : Finset (Fin 2)) (step e) * Em := by
      simp only [M, Cooling.mg_sg, sub_mul, Matrix.smul_mul, one_mul, Finset.sum_mul]
    rw [hM_mul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sum,
      smul_eq_mul, smul_eq_mul, hTr_Em, hsum_step]
    ring
  rw [hTr_val] at hTr_nonneg
  have hpos : 0 < ((Fintype.card (E l) : ℝ) / 2) * bg l B wt0 :=
    mul_pos (half_pos (card_E_pos l)) (bg_wt0_pos l hB)
  have hfactor : 0 ≤ (1 / 2 : ℝ) - (3 / 2 : ℝ) * sameCycleProb l B :=
    nonneg_of_mul_nonneg_right hTr_nonneg hpos
  linarith

/-! ### Continuity and marginal identities for unforced laws -/

lemma continuous_p0 (l : ℕ) (σ : Equiv.Perm (X l)) :
    Continuous (fun t : ℝ => p0 l t σ) := by
  have hfun : (fun t : ℝ => p0 l t σ) =
      fun t : ℝ => Real.exp (-3 * (V l : ℝ) * t / 2) * FDD.hk (permAdj l) (-(t / 2)) 1 σ :=
    funext fun t => p0_eq_hk l t σ
  rw [hfun]
  refine (Real.continuous_exp.comp (by fun_prop)).mul ?_
  have hhk : Continuous (fun s : ℝ => FDD.hk (permAdj l) s 1 σ) :=
    continuous_iff_continuousAt.mpr fun s => (FDD.hk_deriv (permAdj l) s 1 σ).continuousAt
  exact hhk.comp (by fun_prop)

private lemma continuous_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t => ∑ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      funext t; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma continuous_unforcedLaw2_gap (l : ℕ) (B : ℝ) (π : Equiv.Perm (X l)) (r : Fin 4 → X l) :
    Continuous (fun Δ : ℝ => unforcedLaw2_gap l B Δ π r) := by
  unfold unforcedLaw2_gap
  refine continuous_const.mul ?_
  refine continuous_sum_aux _ _ fun e₁ _ => continuous_sum_aux _ _ fun e₂ _ =>
    continuous_sum_aux _ _ fun A₂ _ => continuous_sum_aux _ _ fun γ _ => ?_
  by_cases h : γ e₁.1 = r 0 ∧ γ (tip e₁) = r 1 ∧ γ (A₂⁻¹ e₂.1) = r 2 ∧ γ (A₂⁻¹ (tip e₂)) = r 3
  · simp only [h]
    exact (continuous_p0 l A₂).mul ((continuous_p0 l (γ⁻¹ * π * γ * A₂⁻¹)).comp (continuous_const.sub continuous_id))
  · simp only [h, ite_false]
    exact continuous_const

lemma unforcedLaw1_eq_zero_of_eq (l : ℕ) (B : ℝ) (π : Equiv.Perm (X l))
    (r : Fin 2 → X l) (heq : r 0 = r 1) :
    unforcedLaw1 l B π r = 0 := by
  unfold unforcedLaw1
  have hzero : ∀ (e : E l) (γ : Equiv.Perm (X l)),
      (if γ e.1 = r 0 ∧ γ (tip e) = r 1 then p0 l B (γ⁻¹ * π * γ) else 0) = 0 := by
    intro e γ
    rw [ite_eq_right_iff]
    rintro ⟨h0, h1⟩
    exfalso
    exact (tip_ne_fst e).symm (γ.injective (h0.trans (heq.trans h1.symm)))
  simp [hzero]

lemma edge_fst_card (l : ℕ) (z : X l) :
    (Finset.univ.filter (fun e : E l => e.1 = z)).card = 3 := by
  let eqv : Fin 3 ≃ {e : E l // e.1 = z} :=
    { toFun := fun d => ⟨(z, d), rfl⟩
      invFun := fun e => e.1.2
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨x, d⟩, hx⟩ => by
        dsimp only at hx
        subst hx
        rfl }
  rw [← Fintype.card_subtype, ← Fintype.card_congr eqv, Fintype.card_fin]

lemma edge_tip_card (l : ℕ) (z : X l) :
    (Finset.univ.filter (fun e : E l => tip e = z)).card = 3 := by
  let back : Fin 3 → X l := fun d i => z i - if i = d then 1 else 0
  have htip : ∀ d : Fin 3, tip (back d, d) = z := by
    intro d
    funext i
    simp only [tip, back]
    split_ifs <;> ring
  let eqv : Fin 3 ≃ {e : E l // tip e = z} :=
    { toFun := fun d => ⟨(back d, d), htip d⟩
      invFun := fun e => e.1.2
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨x, d⟩, hx⟩ => by
        apply Subtype.ext
        apply Prod.ext
        · funext i
          have hi := congrFun hx i
          simp only [tip] at hi
          simp only [back, ← hi]
          split_ifs <;> ring
        · rfl }
  rw [← Fintype.card_subtype, ← Fintype.card_congr eqv, Fintype.card_fin]

lemma sum_edges_fst_indicator (l : ℕ) (f : X l → ℝ) :
    (∑ e : E l, f e.1) = 3 * ∑ x : X l, f x := by
  change (∑ e : X l × Fin 3, f e.1) = 3 * ∑ x : X l, f x
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    ← Finset.mul_sum]

lemma sum_edges_tip_indicator (l : ℕ) (f : X l → ℝ) :
    (∑ e : E l, f (tip e)) = 3 * ∑ x : X l, f x := by
  change (∑ e : X l × Fin 3, f (tip e)) = 3 * ∑ x : X l, f x
  rw [Fintype.sum_prod_type_right]
  have hdir : ∀ d : Fin 3, (∑ x : X l, f (tip (x, d))) = ∑ x : X l, f x := by
    intro d
    let shift : X l ≃ X l :=
      { toFun := fun x => tip (x, d)
        invFun := fun y i => y i - if i = d then 1 else 0
        left_inv := fun x => by
          funext i; simp only [tip]; split_ifs <;> ring
        right_inv := fun y => by
          funext i; simp only [tip]; split_ifs <;> ring }
    exact Fintype.sum_equiv shift _ _ (fun _ => rfl)
  simp_rw [hdir]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

lemma unforcedLaw1_marginal_endpoint (l : ℕ) (B : ℝ) (idx : Fin 2)
    (g : Equiv.Perm (X l) → X l → ℝ)
    (hg_conj : ∀ γ σ x, g (γ * σ * γ⁻¹) (γ x) = g σ x) :
    (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l, unforcedLaw1 l B π r * g π (r idx)) =
      av0 l B (fun σ => (1 / (V l : ℝ)) * ∑ x : X l, g σ x) := by
  unfold unforcedLaw1 av0
  let pick : E l → X l := fun e => if idx = 0 then e.1 else tip e
  have hpick : ∀ (e : E l) (γ : Equiv.Perm (X l)),
      (![γ e.1, γ (tip e)] : Fin 2 → X l) idx = γ (pick e) := by
    intro e γ
    fin_cases idx <;> simp [pick]
  have h1 : ∀ π : Equiv.Perm (X l),
      (∑ r : Fin 2 → X l,
        ((wt0 π / (bg l B wt0 * (Fintype.card (Equiv.Perm (X l)) : ℝ) *
          (Fintype.card (E l) : ℝ))) *
          ∑ e : E l, ∑ γ : Equiv.Perm (X l),
            if γ e.1 = r 0 ∧ γ (tip e) = r 1 then p0 l B (γ⁻¹ * π * γ) else 0) *
        g π (r idx)) =
      (1 / (bg l B wt0 * (Fintype.card (Equiv.Perm (X l)) : ℝ) *
        (Fintype.card (E l) : ℝ))) *
      ∑ e : E l, ∑ γ : Equiv.Perm (X l),
        p0 l B (γ⁻¹ * π * γ) * wt0 π * g π (γ (pick e)) := by
    intro π
    have hrew : ∀ r : Fin 2 → X l,
        ((wt0 π / (bg l B wt0 * (Fintype.card (Equiv.Perm (X l)) : ℝ) *
          (Fintype.card (E l) : ℝ))) *
          ∑ e : E l, ∑ γ : Equiv.Perm (X l),
            if γ e.1 = r 0 ∧ γ (tip e) = r 1 then p0 l B (γ⁻¹ * π * γ) else 0) *
        g π (r idx) =
        (1 / (bg l B wt0 * (Fintype.card (Equiv.Perm (X l)) : ℝ) *
          (Fintype.card (E l) : ℝ))) *
        ∑ e : E l, ∑ γ : Equiv.Perm (X l),
          if γ e.1 = r 0 ∧ γ (tip e) = r 1
          then p0 l B (γ⁻¹ * π * γ) * wt0 π * g π (r idx) else 0 := by
      intro r
      rw [div_eq_mul_inv, one_div, mul_assoc, mul_comm (wt0 π), mul_assoc,
        Finset.sum_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      split_ifs <;> ring
    simp_rw [hrew, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.sum_eq_single ![γ e.1, γ (tip e)]]
    · simp [hpick e γ]
    · intro r _ hr
      rw [ite_eq_right_iff]
      rintro ⟨h0, h1'⟩
      exfalso
      apply hr
      funext i
      match i with
      | ⟨0, _⟩ => exact h0.symm
      | ⟨1, _⟩ => exact h1'.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ e : E l,
      (∑ π : Equiv.Perm (X l), ∑ γ : Equiv.Perm (X l),
        p0 l B (γ⁻¹ * π * γ) * wt0 π * g π (γ (pick e))) =
      (Fintype.card (Equiv.Perm (X l)) : ℝ) *
        ∑ σ : Equiv.Perm (X l), p0 l B σ * wt0 σ * g σ (pick e) := by
    intro e
    rw [Finset.sum_comm]
    have hinner : ∀ γ : Equiv.Perm (X l),
        (∑ π : Equiv.Perm (X l), p0 l B (γ⁻¹ * π * γ) * wt0 π * g π (γ (pick e))) =
        ∑ σ : Equiv.Perm (X l), p0 l B σ * wt0 σ * g σ (pick e) := by
      intro γ
      let eqv : Equiv.Perm (X l) ≃ Equiv.Perm (X l) :=
        { toFun := fun π => γ⁻¹ * π * γ
          invFun := fun σ => γ * σ * γ⁻¹
          left_inv := fun π => by
            dsimp only
            simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
          right_inv := fun σ => by
            dsimp only
            simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] }
      refine Fintype.sum_equiv eqv _ _ fun π => ?_
      dsimp only [eqv, Equiv.coe_fn_mk]
      have hwt : wt0 (γ⁻¹ * π * γ) = wt0 π := by
        simpa only [inv_inv] using wt0_conj γ⁻¹ π
      have hg : g (γ⁻¹ * π * γ) (pick e) = g π (γ (pick e)) := by
        have h1 := hg_conj γ⁻¹ π (γ (pick e))
        rw [inv_inv] at h1
        have h2 : γ⁻¹ (γ (pick e)) = pick e := Equiv.symm_apply_apply γ (pick e)
        rw [h2] at h1
        exact h1
      rw [hwt, hg]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [h2, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hedge : ∀ σ : Equiv.Perm (X l),
      (∑ e : E l, p0 l B σ * wt0 σ * g σ (pick e)) =
      3 * (p0 l B σ * wt0 σ * ∑ x : X l, g σ x) := by
    intro σ
    rw [← Finset.mul_sum]
    have hsum : (∑ e : E l, g σ (pick e)) = 3 * ∑ x : X l, g σ x := by
      fin_cases idx
      · simpa [pick] using sum_edges_fst_indicator l (g σ)
      · simpa [pick] using sum_edges_tip_indicator l (g σ)
    rw [hsum]
    ring
  simp_rw [hedge, ← Finset.mul_sum]
  rw [bg_eq_sum_p0 l B (fun σ => wt0 σ * ((1 / (V l : ℝ)) * ∑ x : X l, g σ x)),
    card_E l]
  have hS : (Fintype.card (Equiv.Perm (X l)) : ℝ) ≠ 0 := by positivity
  have hV : (V l : ℝ) ≠ 0 := by exact_mod_cast (V_pos l).ne'
  have hrhs : (∑ σ : Equiv.Perm (X l), p0 l B σ * (wt0 σ * (1 / (V l : ℝ) * ∑ x : X l, g σ x))) =
      (1 / (V l : ℝ)) * ∑ σ : Equiv.Perm (X l), p0 l B σ * wt0 σ * ∑ x : X l, g σ x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by ring
  rw [hrhs]
  push_cast
  field_simp [hS, hV]

lemma unforcedLaw1_shortCycle_endpoint (l M : ℕ) (B : ℝ) (idx : Fin 2) :
    (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
      if len π (r idx) ≤ M then unforcedLaw1 l B π r else 0) =
    av0 l B (shortCycleMass l M) := by
  have hrew : (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
      if len π (r idx) ≤ M then unforcedLaw1 l B π r else 0) =
      ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        unforcedLaw1 l B π r * (if len π (r idx) ≤ M then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> ring
  rw [hrew]
  exact unforcedLaw1_marginal_endpoint l B idx
    (fun σ x => if len σ x ≤ M then (1 : ℝ) else 0)
    (fun γ σ x => by rw [len_conj])

/-- Exact cross-pair collision probability under unforcedLaw2_gap is identically 1 / V l. -/
lemma unforcedLaw2_gap_cross_prob (l : ℕ) {B : ℝ} (hB : 0 ≤ B) (Δ : ℝ)
    (i j : Fin 2) (g : Equiv.Perm (X l) → Equiv.Perm (X l))
    (hg_conj : ∀ γ σ, g (γ * σ * γ⁻¹) = γ * g σ * γ⁻¹) :
    (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
      if (g π) (r (Fin.castAdd 2 i)) = r (Fin.natAdd 2 j)
      then unforcedLaw2_gap l B Δ π r else 0) =
    1 / (V l : ℝ) := by
  unfold unforcedLaw2_gap
  let pick1 : E l → X l := fun e => if i = 0 then e.1 else tip e
  let pick2 : E l → X l := fun e => if j = 0 then e.1 else tip e
  have hpick1 : ∀ (e₁ e₂ : E l) (A₂ γ : Equiv.Perm (X l)),
      (![γ e₁.1, γ (tip e₁), γ (A₂⁻¹ e₂.1), γ (A₂⁻¹ (tip e₂))] : Fin 4 → X l) (Fin.castAdd 2 i) =
      γ (pick1 e₁) := by
    intro e₁ e₂ A₂ γ
    fin_cases i <;> simp [pick1]
  have hpick2 : ∀ (e₁ e₂ : E l) (A₂ γ : Equiv.Perm (X l)),
      (![γ e₁.1, γ (tip e₁), γ (A₂⁻¹ e₂.1), γ (A₂⁻¹ (tip e₂))] : Fin 4 → X l) (Fin.natAdd 2 j) =
      γ (A₂⁻¹ (pick2 e₂)) := by
    intro e₁ e₂ A₂ γ
    fin_cases j <;> simp [pick2]
  have h1 : ∀ π : Equiv.Perm (X l),
      (∑ r : Fin 4 → X l,
        if (g π) (r (Fin.castAdd 2 i)) = r (Fin.natAdd 2 j) then
          (wt0 π / (bg l B wt0 * (Fintype.card (Equiv.Perm (X l)) : ℝ) *
            ((Fintype.card (E l) : ℝ) ^ 2))) *
          ∑ e₁ : E l, ∑ e₂ : E l, ∑ A₂ : Equiv.Perm (X l), ∑ γ : Equiv.Perm (X l),
            if γ e₁.1 = r 0 ∧ γ (tip e₁) = r 1 ∧ γ (A₂⁻¹ e₂.1) = r 2 ∧ γ (A₂⁻¹ (tip e₂)) = r 3
            then p0 l Δ A₂ * p0 l (B - Δ) (γ⁻¹ * π * γ * A₂⁻¹) else 0
        else 0) =
      (1 / (bg l B wt0 * (Fintype.card (Equiv.Perm (X l)) : ℝ) *
        ((Fintype.card (E l) : ℝ) ^ 2))) *
      ∑ e₁ : E l, ∑ e₂ : E l, ∑ A₂ : Equiv.Perm (X l), ∑ γ : Equiv.Perm (X l),
        if (g π) (γ (pick1 e₁)) = γ (A₂⁻¹ (pick2 e₂))
        then p0 l Δ A₂ * p0 l (B - Δ) (γ⁻¹ * π * γ * A₂⁻¹) * wt0 π else 0 := by
    intro π
    have hrew : ∀ r : Fin 4 → X l,
        (if (g π) (r (Fin.castAdd 2 i)) = r (Fin.natAdd 2 j) then
          (wt0 π / (bg l B wt0 * (Fintype.card (Equiv.Perm (X l)) : ℝ) *
            ((Fintype.card (E l) : ℝ) ^ 2))) *
          ∑ e₁ : E l, ∑ e₂ : E l, ∑ A₂ : Equiv.Perm (X l), ∑ γ : Equiv.Perm (X l),
            if γ e₁.1 = r 0 ∧ γ (tip e₁) = r 1 ∧ γ (A₂⁻¹ e₂.1) = r 2 ∧ γ (A₂⁻¹ (tip e₂)) = r 3
            then p0 l Δ A₂ * p0 l (B - Δ) (γ⁻¹ * π * γ * A₂⁻¹) else 0
        else 0) =
        (1 / (bg l B wt0 * (Fintype.card (Equiv.Perm (X l)) : ℝ) *
          ((Fintype.card (E l) : ℝ) ^ 2))) *
        ∑ e₁ : E l, ∑ e₂ : E l, ∑ A₂ : Equiv.Perm (X l), ∑ γ : Equiv.Perm (X l),
          if (γ e₁.1 = r 0 ∧ γ (tip e₁) = r 1 ∧ γ (A₂⁻¹ e₂.1) = r 2 ∧ γ (A₂⁻¹ (tip e₂)) = r 3) ∧
             (g π) (r (Fin.castAdd 2 i)) = r (Fin.natAdd 2 j)
          then p0 l Δ A₂ * p0 l (B - Δ) (γ⁻¹ * π * γ * A₂⁻¹) * wt0 π else 0 := by
      intro r
      by_cases hcond : (g π) (r (Fin.castAdd 2 i)) = r (Fin.natAdd 2 j)
      · simp only [hcond, ite_true, and_true]
        rw [div_eq_mul_inv, one_div, mul_comm (wt0 π), mul_assoc]
        congr 1
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ =>
          Finset.sum_congr rfl fun A₂ _ => Finset.sum_congr rfl fun γ _ => ?_
        split_ifs <;> ring
      · simp only [hcond, ite_false, and_false, Finset.sum_const_zero, mul_zero]
    simp_rw [hrew, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.sum_eq_single ![γ e₁.1, γ (tip e₁), γ (A₂⁻¹ e₂.1), γ (A₂⁻¹ (tip e₂))]]
    · rw [hpick1, hpick2]
      simp
    · intro r _ hr
      rw [ite_eq_right_iff]
      rintro ⟨⟨h0, h1', h2', h3'⟩, _⟩
      exfalso
      apply hr
      funext k
      match k with
      | ⟨0, _⟩ => exact h0.symm
      | ⟨1, _⟩ => exact h1'.symm
      | ⟨2, _⟩ => exact h2'.symm
      | ⟨3, _⟩ => exact h3'.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1, ← Finset.mul_sum]
  -- Move π innermost and change variables σ = γ⁻¹ * π * γ
  have hswap :
      (∑ π : Equiv.Perm (X l), ∑ e₁ : E l, ∑ e₂ : E l, ∑ A₂ : Equiv.Perm (X l), ∑ γ : Equiv.Perm (X l),
        if (g π) (γ (pick1 e₁)) = γ (A₂⁻¹ (pick2 e₂))
        then p0 l Δ A₂ * p0 l (B - Δ) (γ⁻¹ * π * γ * A₂⁻¹) * wt0 π else 0) =
      (Fintype.card (Equiv.Perm (X l)) : ℝ) *
        ∑ e₁ : E l, ∑ A₂ : Equiv.Perm (X l), ∑ σ : Equiv.Perm (X l), ∑ e₂ : E l,
          if pick2 e₂ = A₂ ((g σ) (pick1 e₁))
          then p0 l Δ A₂ * p0 l (B - Δ) (σ * A₂⁻¹) * wt0 σ else 0 := by
    rw [Finset.sum_comm]
    have he1 : ∀ e₁ : E l,
        (∑ π : Equiv.Perm (X l), ∑ e₂ : E l, ∑ A₂ : Equiv.Perm (X l), ∑ γ : Equiv.Perm (X l),
          if (g π) (γ (pick1 e₁)) = γ (A₂⁻¹ (pick2 e₂))
          then p0 l Δ A₂ * p0 l (B - Δ) (γ⁻¹ * π * γ * A₂⁻¹) * wt0 π else 0) =
        (Fintype.card (Equiv.Perm (X l)) : ℝ) *
          ∑ A₂ : Equiv.Perm (X l), ∑ σ : Equiv.Perm (X l), ∑ e₂ : E l,
            if pick2 e₂ = A₂ ((g σ) (pick1 e₁))
            then p0 l Δ A₂ * p0 l (B - Δ) (σ * A₂⁻¹) * wt0 σ else 0 := by
      intro e₁
      rw [Finset.sum_comm]
      have he2 : ∀ e₂ : E l,
          (∑ π : Equiv.Perm (X l), ∑ A₂ : Equiv.Perm (X l), ∑ γ : Equiv.Perm (X l),
            if (g π) (γ (pick1 e₁)) = γ (A₂⁻¹ (pick2 e₂))
            then p0 l Δ A₂ * p0 l (B - Δ) (γ⁻¹ * π * γ * A₂⁻¹) * wt0 π else 0) =
          (Fintype.card (Equiv.Perm (X l)) : ℝ) *
            ∑ A₂ : Equiv.Perm (X l), ∑ σ : Equiv.Perm (X l),
              if pick2 e₂ = A₂ ((g σ) (pick1 e₁))
              then p0 l Δ A₂ * p0 l (B - Δ) (σ * A₂⁻¹) * wt0 σ else 0 := by
        intro e₂
        rw [Finset.sum_comm]
        have hA2 : ∀ A₂ : Equiv.Perm (X l),
            (∑ π : Equiv.Perm (X l), ∑ γ : Equiv.Perm (X l),
              if (g π) (γ (pick1 e₁)) = γ (A₂⁻¹ (pick2 e₂))
              then p0 l Δ A₂ * p0 l (B - Δ) (γ⁻¹ * π * γ * A₂⁻¹) * wt0 π else 0) =
            (Fintype.card (Equiv.Perm (X l)) : ℝ) *
              ∑ σ : Equiv.Perm (X l),
                if pick2 e₂ = A₂ ((g σ) (pick1 e₁))
                then p0 l Δ A₂ * p0 l (B - Δ) (σ * A₂⁻¹) * wt0 σ else 0 := by
          intro A₂
          rw [Finset.sum_comm]
          have hγ : ∀ γ : Equiv.Perm (X l),
              (∑ π : Equiv.Perm (X l),
                if (g π) (γ (pick1 e₁)) = γ (A₂⁻¹ (pick2 e₂))
                then p0 l Δ A₂ * p0 l (B - Δ) (γ⁻¹ * π * γ * A₂⁻¹) * wt0 π else 0) =
              ∑ σ : Equiv.Perm (X l),
                if pick2 e₂ = A₂ ((g σ) (pick1 e₁))
                then p0 l Δ A₂ * p0 l (B - Δ) (σ * A₂⁻¹) * wt0 σ else 0 := by
            intro γ
            let eqv : Equiv.Perm (X l) ≃ Equiv.Perm (X l) :=
              { toFun := fun π => γ⁻¹ * π * γ
                invFun := fun σ => γ * σ * γ⁻¹
                left_inv := fun π => by
                  dsimp only
                  simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
                right_inv := fun σ => by
                  dsimp only
                  simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] }
            refine Fintype.sum_equiv eqv _ _ fun π => ?_
            dsimp only [eqv, Equiv.coe_fn_mk]
            have hwt : wt0 (γ⁻¹ * π * γ) = wt0 π := by
              simpa only [inv_inv] using wt0_conj γ⁻¹ π
            have hcond :
                ((g π) (γ (pick1 e₁)) = γ (A₂⁻¹ (pick2 e₂))) ↔
                (pick2 e₂ = A₂ ((g (γ⁻¹ * π * γ)) (pick1 e₁))) := by
              have hgc : g (γ⁻¹ * π * γ) = γ⁻¹ * g π * γ := by
                simpa only [inv_inv] using hg_conj γ⁻¹ π
              rw [hgc, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
              constructor
              · intro h
                rw [h]
                simp [Equiv.Perm.inv_def]
              · intro h
                rw [h]
                simp [Equiv.Perm.inv_def]
            rw [hwt]
            exact ite_congr (propext hcond) (fun _ => rfl) (fun _ => rfl)
          simp_rw [hγ]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp_rw [hA2, ← Finset.mul_sum]
      simp_rw [he2, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A₂ _ => Finset.sum_comm
    simp_rw [he1, ← Finset.mul_sum]
  rw [hswap]
  have hinner_e2 : ∀ (e₁ : E l) (A₂ σ : Equiv.Perm (X l)),
      (∑ e₂ : E l, if pick2 e₂ = A₂ ((g σ) (pick1 e₁))
        then p0 l Δ A₂ * p0 l (B - Δ) (σ * A₂⁻¹) * wt0 σ else 0) =
      3 * (p0 l Δ A₂ * p0 l (B - Δ) (σ * A₂⁻¹) * wt0 σ) := by
    intro e₁ A₂ σ
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun e₂ : E l => pick2 e₂ = A₂ ((g σ) (pick1 e₁)))).card = 3 := by
      fin_cases j
      · simpa [pick2] using edge_fst_card l (A₂ ((g σ) (pick1 e₁)))
      · simpa [pick2] using edge_tip_card l (A₂ ((g σ) (pick1 e₁)))
    rw [hcard, Nat.cast_ofNat]
  simp_rw [hinner_e2, ← Finset.mul_sum]
  have hsum_A2 : ∀ _e₁ : E l,
      (∑ A₂ : Equiv.Perm (X l), ∑ σ : Equiv.Perm (X l),
        p0 l Δ A₂ * p0 l (B - Δ) (σ * A₂⁻¹) * wt0 σ) =
      bg l B wt0 := by
    intro _e₁
    rw [Finset.sum_comm, bg_eq_sum_p0]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_mul]
    have hp := p0_add_left l Δ (B - Δ) σ
    rw [show Δ + (B - Δ) = B by ring] at hp
    rw [← hp]
  rw [Finset.sum_congr rfl fun e₁ _ => hsum_A2 e₁]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_E l]
  have hbg : bg l B wt0 ≠ 0 := (bg_wt0_pos l hB).ne'
  have hS : (Fintype.card (Equiv.Perm (X l)) : ℝ) ≠ 0 := by positivity
  have hV : (V l : ℝ) ≠ 0 := by exact_mod_cast (V_pos l).ne'
  push_cast
  field_simp [hbg, hS, hV]

end FerroBridge
