import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.LayeredNetwork
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ClockCoupling

/-!
# Two-Point Clock Coupling, Joint Return Bound, and Set Decompositions

This module provides:
1. Exact soft-pin marginalization on `Tor d L`:
   - `cfgProb_nextPin_pair_eq_edgeExp`: exact formula for `cfgProb (nextPinV (s₀, x₀) = (s₀, y₀))`
     with `T₀ = {x₀, y₀}` in terms of `hitTime`.
   - `cfgProb_pair_blockedEAt_ge_edgeExp`: lower bound `edgeExp ((1 - q)^(ℓ(x₀) + ℓ(y₀))) ≤ cfgProb ({x₀, y₀} ⊆ blockedEAt s₀)`.
2. `exists_box_orbit_coupling`: reusable finite-horizon coupling between the continuous-time
   interchange system `(Ω, μ, bells, π)` and `edgeTorusPerm hL hd (disc ω)` on `cubeZ 0 R_init`.
3. `exists_two_point_hit_coupling`: couples `cfgProb (nextPinV (s₀, redT x) = (s₀, redT y))` to
   the continuous-time first-hitting probability `P(∃ k > 0, first-hit {x, y} from x is y)`.
4. `prob_both_not_free_le`: deduces `P(¬free x ∧ ¬free y) ≤ C₁^2 * β^(-d)` from the two-point
   return-rate bound `returnRate s₀ {redT x, redT y} ≤ C₁ * β^(-d/2)`.
5. Exact algebraic set decompositions (`sep_eq_decomp`, `hit_sub_same_le_both`) and translation-shifted
   single-point coupling (`exists_shifted_clock_coupling_params`).
-/

namespace TothOCW

open scoped BigOperators
open MeasureTheory
open Classical

noncomputable section

/-! ## Section 1: Exact Soft-Pin Marginalizations for Two-Point Events -/

/-- First positive hitting time of a finset `T₀` from `x₀ ∈ T₀` under a permutation `π` of a finite type. -/
def hitTime {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) (T₀ : Finset α) (x₀ : α) : ℕ :=
  ((List.range (Fintype.card α + 1)).filter (fun k =>
    decide (0 < k ∧ ((π : α → α)^[k]) x₀ ∈ T₀))).headD (Fintype.card α)

lemma hitTime_spec {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α)
    (T₀ : Finset α) {x₀ : α} (hx₀ : x₀ ∈ T₀) :
    0 < hitTime π T₀ x₀ ∧ hitTime π T₀ x₀ ≤ Fintype.card α ∧
    ((π : α → α)^[hitTime π T₀ x₀]) x₀ ∈ T₀ ∧
    ∀ k, 0 < k → ((π : α → α)^[k]) x₀ ∈ T₀ → hitTime π T₀ x₀ ≤ k := by
  set n := Fintype.card α
  obtain ⟨hc1, hc2, hc3, _⟩ := cycleLen_spec π x₀
  set p := fun k => decide (0 < k ∧ ((π : α → α)^[k]) x₀ ∈ T₀)
  set l := (List.range (n + 1)).filter p
  have hm : ∀ k, k ∈ l ↔ k ≤ n ∧ 0 < k ∧ ((π : α → α)^[k]) x₀ ∈ T₀ := by
    intro k; simp [l, p]
  have hmem0 : cycleLen π x₀ ∈ l := (hm _).mpr ⟨hc2, hc1, hc3.symm ▸ hx₀⟩
  have hpw : l.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hh : hitTime π T₀ x₀ ∈ l ∧ ∀ k ∈ l, hitTime π T₀ x₀ ≤ k := by
    change l.headD n ∈ l ∧ ∀ t ∈ l, l.headD n ≤ t
    generalize l = L at hmem0 hpw ⊢
    cases L with
    | nil => simp at hmem0
    | cons a as =>
      simp only [List.headD_cons, List.mem_cons, true_or, true_and]
      rintro b (rfl | hb)
      · exact le_rfl
      · exact ((List.pairwise_cons.mp hpw).1 b hb).le
  obtain ⟨h1, h2, h3⟩ := (hm _).mp hh.1
  refine ⟨h2, h1, h3, fun k hk heq => ?_⟩
  by_cases hkn : k ≤ n
  · exact hh.2 k ((hm k).mpr ⟨hkn, hk, heq⟩)
  · omega

private lemma sum_pinMass_all_false {d L : ℕ} [NeZero L] (q : ℝ) (C : Finset (Tor d L)) :
    (∑ ωp : Tor d L → Bool,
      if ∀ y ∈ C, ωp y = false then (∏ y : Tor d L, if ωp y then q else 1 - q) else 0) =
    (1 - q) ^ C.card := by
  let g : Tor d L → Bool → ℝ := fun y b =>
    if y ∈ C then (if b = false then 1 - q else 0) else (if b then q else 1 - q)
  trans ∑ ωp : Tor d L → Bool, ∏ y : Tor d L, g y (ωp y)
  · apply Finset.sum_congr rfl; intro ωp _
    by_cases hall : ∀ y ∈ C, ωp y = false
    · rw [ite_eq_left_iff.mpr (fun h => absurd hall h)]
      apply Finset.prod_congr rfl; intro y _
      by_cases hy : y ∈ C
      · simp [g, hy, hall y hy]
      · simp [g, hy]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hall)]
      push Not at hall; obtain ⟨y₀, hy₀C, hy₀ne⟩ := hall
      symm; apply Finset.prod_eq_zero (Finset.mem_univ y₀)
      simp [g, hy₀C, hy₀ne]
  · rw [← Fintype.prod_sum]
    have hfact : ∀ y : Tor d L, (∑ b : Bool, g y b) = if y ∈ C then 1 - q else 1 := by
      intro y; simp only [Fintype.sum_bool, g]
      by_cases hy : y ∈ C
      · simp [hy]
      · simp [hy]
    simp_rw [hfact]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1; exact congrArg Finset.card (by ext y; simp)

lemma integrable_and_integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (μ : Measure Ω) (S : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ S, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ S, f i ω) μ ∧
      ∫ ω, (∑ i ∈ S, f i ω) ∂μ = ∑ i ∈ S, ∫ ω, f i ω ∂μ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hfa := hf a (Finset.mem_insert_self a S)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfn : (fun ω => ∑ i ∈ insert a S, f i ω) = fun ω => f a ω + ∑ i ∈ S, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [hfn, Finset.sum_insert ha]
    exact ⟨hfa.add hih.1, (integral_add hfa hih.1).trans (by rw [hih.2])⟩

private lemma cfgMass_mkSwCfg {d L N : ℕ} [NeZero L] {hd : 0 < d} (β q : ℝ)
    (ωe : EdgeCfg d L N hd) (ωp : Tor d L → Bool) :
    cfgMass β q (mkSwCfg ωe ωp) =
      edgeMass β ωe * (∏ y : Tor d L, if ωp y then q else 1 - q) := by
  unfold cfgMass edgeMass mkSwCfg
  rw [Fintype.prod_sum_type]
  rfl

/-- Exact soft-pin marginalization for `nextPinV (s₀, x₀) = (s₀, y₀)` with `T₀ = {x₀, y₀}`. -/
theorem cfgProb_nextPin_pair_eq_edgeExp {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (hN : 0 < N) (β q : ℝ) (x₀ y₀ : Tor d L) :
    let s₀ : Fin (numLayers d N) := ⟨0, numLayers_pos hd hN⟩
    let T₀ : Finset (Tor d L) := {x₀, y₀}
    let P := softPins d L N ∪ testPins s₀ T₀
    cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => nextPinV hL hd hN P ω (Sum.inl (s₀, x₀)) = Sum.inl (s₀, y₀)) =
    ∑ ωe : EdgeCfg d L N hd, edgeMass β ωe *
      (if ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[hitTime (edgeTorusPerm hL hd ωe) T₀ x₀]) x₀ = y₀
       then (1 - q) ^ hitTime (edgeTorusPerm hL hd ωe) T₀ x₀ else 0) := by
  intro s₀ T₀ P
  let S := numLayers d N
  have hS : 0 < S := numLayers_pos hd hN
  have hx₀T : x₀ ∈ T₀ := Finset.mem_insert_self x₀ {y₀}
  have hiff : ∀ ω : SwCfg d L N hd,
      nextPinV hL hd hN P ω (Sum.inl (s₀, x₀)) = Sum.inl (s₀, y₀) ↔
        ((torusPerm hL hd ω : Tor d L → Tor d L)^[hitTime (torusPerm hL hd ω) T₀ x₀]) x₀ = y₀ ∧
        ∀ j < hitTime (torusPerm hL hd ω) T₀ x₀,
          ω (Sum.inr (((torusPerm hL hd ω : Tor d L → Tor d L)^[j + 1]) x₀)) = false := by
    intro ω
    set π := torusPerm hL hd ω
    set τ := hitTime π T₀ x₀
    obtain ⟨hτpos, _, hτmem, hτmin⟩ := hitTime_spec π T₀ hx₀T
    have hvP : (Sum.inl (s₀, x₀) : VNet d L N) ∈ P :=
      Finset.mem_union_right (softPins d L N) (Finset.mem_image.mpr ⟨x₀, hx₀T, rfl⟩)
    obtain ⟨hhpos, _, hhmem, hhmin⟩ := hitStep_spec hL hd hN P ω hvP
    have hstep : ∀ k : ℕ,
        (∀ j < k, ω (Sum.inr (((π : Tor d L → Tor d L)^[j + 1]) x₀)) = false) →
        ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[k * (S + 1)]) (Sum.inl (s₀, x₀)) =
          Sum.inl (s₀, ((π : Tor d L → Tor d L)^[k]) x₀) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hall
        have hprev := ih (fun j hj => hall j (Nat.lt_succ_of_lt hj))
        rw [Nat.succ_mul, add_comm (k * (S + 1)) (S + 1), Function.iterate_add_apply, hprev,
          Function.iterate_succ_apply', netPerm_period_from_zero, netPerm_from_seam_false]
        have hk := hall k (Nat.lt_succ_self k)
        rw [Function.iterate_succ_apply'] at hk
        simp [hk, Function.iterate_succ_apply', s₀, π]
    have hno_before : ∀ (k : ℕ), k ≤ τ →
        (∀ j < k, ω (Sum.inr (((π : Tor d L → Tor d L)^[j + 1]) x₀)) = false) →
        ∀ m, 0 < m → m < k * (S + 1) →
          ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[m]) (Sum.inl (s₀, x₀)) ∉ P := by
      intro k hkτ hall m hm1 hm2
      set qm := m / (S + 1)
      set rm := m % (S + 1)
      have hdiv : m = rm + qm * (S + 1) := by dsimp only [qm, rm]; linarith [Nat.div_add_mod m (S + 1)]
      have hrm : rm < S + 1 := Nat.mod_lt m (by omega)
      have hqm : qm < k := by nlinarith
      rw [hdiv, Function.iterate_add_apply, hstep qm (fun j hj => hall j (hj.trans hqm))]
      by_cases hr0 : rm = 0
      · rw [hr0, Function.iterate_zero_apply]
        have hqmpos : 0 < qm := by nlinarith
        have hnotT : ((π : Tor d L → Tor d L)^[qm]) x₀ ∉ T₀ := by
          intro hmem; have := hτmin qm hqmpos hmem; omega
        simp [P, softPins, testPins, hnotT]
      · by_cases hlt : rm < S
        · rw [netPerm_iterate_inl hL hd hN ω 0 rm (by omega)]
          simp [P, softPins, testPins, s₀, Fin.ext_iff, Ne.symm hr0]
        · have hreq : rm = S := by omega
          rw [hreq, netPerm_period_from_zero]
          simp [P, softPins, testPins]
    constructor
    · intro hhit
      have hall : ∀ j < τ, ω (Sum.inr (((π : Tor d L → Tor d L)^[j + 1]) x₀)) = false := by
        by_contra hnot; push Not at hnot
        have hex : ∃ j < τ, ω (Sum.inr (((π : Tor d L → Tor d L)^[j + 1]) x₀)) = true := by
          obtain ⟨j, hj, hne⟩ := hnot; exact ⟨j, hj, Bool.eq_true_of_not_eq_false hne⟩
        let j₀ := Nat.find hex
        have hj₀ := Nat.find_spec hex
        have hbefore : ∀ j < j₀, ω (Sum.inr (((π : Tor d L → Tor d L)^[j + 1]) x₀)) = false := by
          intro j hj; by_contra hne
          exact Nat.find_min hex hj ⟨hj.trans hj₀.1, Bool.eq_true_of_not_eq_false hne⟩
        have hhitE : ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[j₀ * (S + 1) + S + 1])
            (Sum.inl (s₀, x₀)) ∈ softPins d L N := by
          rw [show j₀ * (S + 1) + S + 1 = (S + 1) + j₀ * (S + 1) by omega,
            Function.iterate_add_apply, hstep j₀ hbefore, Function.iterate_succ_apply',
            netPerm_period_from_zero, netPerm_from_seam_false]
          have ht : ω (Sum.inr ((torusPerm hL hd ω) (((π : Tor d L → Tor d L)^[j₀]) x₀))) = true := by
            have h := hj₀.2; rw [Function.iterate_succ_apply'] at h; exact h
          rw [ht]; simp only [ite_true]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
        have hnoT : ∀ m, 0 < m → m < j₀ * (S + 1) + S + 1 →
            ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[m]) (Sum.inl (s₀, x₀)) ∉ P := by
          intro m hm1 hm2
          by_cases hlt : m < j₀ * (S + 1)
          · exact hno_before j₀ (by omega) hbefore m hm1 hlt
          · set rm := m - j₀ * (S + 1)
            have hdiv : m = rm + j₀ * (S + 1) := by omega
            have hrm : rm < S + 1 := by omega
            rw [hdiv, Function.iterate_add_apply, hstep j₀ hbefore]
            by_cases hr0 : rm = 0
            · rw [hr0, Function.iterate_zero_apply]
              have hj0pos : 0 < j₀ := by nlinarith
              have hnotT : ((π : Tor d L → Tor d L)^[j₀]) x₀ ∉ T₀ := by
                intro hmem; have := hτmin j₀ hj0pos hmem; omega
              simp [P, softPins, testPins, hnotT]
            · by_cases hltS : rm < S
              · rw [netPerm_iterate_inl hL hd hN ω 0 rm (by omega)]
                simp [P, softPins, testPins, s₀, Fin.ext_iff, Ne.symm hr0]
              · have hreq : rm = S := by omega
                rw [hreq, netPerm_period_from_zero]; simp [P, softPins, testPins]
        have hhit_eq : hitStep hL hd hN P ω (Sum.inl (s₀, x₀)) = j₀ * (S + 1) + S + 1 := by
          apply le_antisymm
          · exact hhmin _ (by omega) (Finset.mem_union_left _ hhitE)
          · by_contra hlt; push Not at hlt; exact hnoT _ hhpos hlt hhmem
        have hbad : nextPinV hL hd hN P ω (Sum.inl (s₀, x₀)) ∈ softPins d L N := by
          unfold nextPinV; rw [hhit_eq]; exact hhitE
        rw [hhit] at hbad; simp [softPins] at hbad
      have hhitT : ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[τ * (S + 1)])
          (Sum.inl (s₀, x₀)) ∈ P := by
        rw [hstep τ hall]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hτmem, rfl⟩)
      have hhit_eq : hitStep hL hd hN P ω (Sum.inl (s₀, x₀)) = τ * (S + 1) := by
        apply le_antisymm
        · exact hhmin _ (Nat.mul_pos hτpos (by omega)) hhitT
        · by_contra hlt; push Not at hlt; exact hno_before τ le_rfl hall _ hhpos hlt hhmem
      have hval : nextPinV hL hd hN P ω (Sum.inl (s₀, x₀)) =
          Sum.inl (s₀, ((π : Tor d L → Tor d L)^[τ]) x₀) := by
        unfold nextPinV; rw [hhit_eq, hstep τ hall]
      rw [hval] at hhit
      exact ⟨by simpa using hhit, hall⟩
    · rintro ⟨hy_eq, hall⟩
      have hhitT : ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[τ * (S + 1)])
          (Sum.inl (s₀, x₀)) ∈ P := by
        rw [hstep τ hall]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hτmem, rfl⟩)
      have hhit_eq : hitStep hL hd hN P ω (Sum.inl (s₀, x₀)) = τ * (S + 1) := by
        apply le_antisymm
        · exact hhmin _ (Nat.mul_pos hτpos (by omega)) hhitT
        · by_contra hlt; push Not at hlt; exact hno_before τ le_rfl hall _ hhpos hlt hhmem
      unfold nextPinV; rw [hhit_eq, hstep τ hall, hy_eq]
  unfold cfgProb
  let eSplit : EdgeCfg d L N hd × (Tor d L → Bool) ≃ SwCfg d L N hd :=
    (Equiv.sumArrowEquivProdArrow _ _ _).symm
  rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro ωe _
  set π := edgeTorusPerm hL hd ωe
  set τ := hitTime π T₀ x₀
  obtain ⟨_, _, _, hτmin⟩ := hitTime_spec π T₀ hx₀T
  let orbF : Fin τ → Tor d L := fun j => ((π : Tor d L → Tor d L)^[j.val + 1]) x₀
  have horb_inj : Function.Injective orbF := by
    intro a b hab; by_contra hne
    have aux : ∀ i j : Fin τ, i.val < j.val → orbF i = orbF j → False := by
      intro i j hij heq
      have hdiff : ((π : Tor d L → Tor d L)^[j.val - i.val]) x₀ = x₀ := by
        apply π.injective.iterate (i.val + 1)
        rw [← Function.iterate_add_apply, show i.val + 1 + (j.val - i.val) = j.val + 1 by omega]
        exact heq.symm
      have := hτmin (j.val - i.val) (by omega) (hdiff.symm ▸ hx₀T)
      omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact aux a b h hab
    · exact aux b a h hab.symm
  let C : Finset (Tor d L) := Finset.univ.image orbF
  have hCcard : C.card = τ := by rw [Finset.card_image_of_injective _ horb_inj, Finset.card_fin]
  have hCcond : ∀ ωp : Tor d L → Bool,
      (∀ j < τ, ωp (((π : Tor d L → Tor d L)^[j + 1]) x₀) = false) ↔ ∀ z ∈ C, ωp z = false := by
    intro ωp; constructor
    · intro h z hz; rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩; exact h j.val j.isLt
    · intro h j hj; exact h _ (Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
  by_cases hy : ((π : Tor d L → Tor d L)^[τ]) x₀ = y₀
  · simp only [hy, ite_true]
    have hrew : ∀ ωp : Tor d L → Bool,
        (if nextPinV hL hd hN P (eSplit (ωe, ωp)) (Sum.inl (s₀, x₀)) = Sum.inl (s₀, y₀)
         then cfgMass β q (eSplit (ωe, ωp)) else 0) =
        edgeMass β ωe * (if ∀ z ∈ C, ωp z = false then ∏ z : Tor d L, if ωp z then q else 1 - q else 0) := by
      intro ωp
      have heq_cfg : eSplit (ωe, ωp) = mkSwCfg ωe ωp := rfl
      rw [heq_cfg, cfgMass_mkSwCfg]
      have hπeq : torusPerm hL hd (mkSwCfg ωe ωp) = π := torusPerm_mkSwCfg hL hd ωe ωp (fun _ => false)
      have hc : (nextPinV hL hd hN P (mkSwCfg ωe ωp) (Sum.inl (s₀, x₀)) = Sum.inl (s₀, y₀)) ↔
          ∀ z ∈ C, ωp z = false := by
        rw [hiff, hπeq]
        change ((π : Tor d L → Tor d L)^[τ]) x₀ = y₀ ∧
          (∀ j < τ, ωp (((π : Tor d L → Tor d L)^[j + 1]) x₀) = false) ↔ ∀ z ∈ C, ωp z = false
        rw [← hCcond]; simp only [hy, true_and]
      by_cases h : ∀ z ∈ C, ωp z = false
      · rw [ite_eq_left_iff.mpr (fun hn => absurd (hc.mpr h) hn), ite_eq_left_iff.mpr (fun hn => absurd h hn)]
      · rw [ite_eq_right_iff.mpr (fun ht => absurd (hc.mp ht) h), ite_eq_right_iff.mpr (fun ht => absurd ht h), mul_zero]
    trans ∑ ωp : Tor d L → Bool,
        edgeMass β ωe * (if ∀ z ∈ C, ωp z = false then ∏ z : Tor d L, if ωp z then q else 1 - q else 0)
    · exact Finset.sum_congr rfl (fun ωp _ => by convert hrew ωp)
    · rw [← Finset.mul_sum, sum_pinMass_all_false, hCcard]
  · simp only [hy, ite_false, mul_zero]
    apply Finset.sum_eq_zero; intro ωp _
    have heq_cfg : eSplit (ωe, ωp) = mkSwCfg ωe ωp := rfl
    rw [heq_cfg]
    have hπeq : torusPerm hL hd (mkSwCfg ωe ωp) = π := torusPerm_mkSwCfg hL hd ωe ωp (fun _ => false)
    have hnot : ¬ nextPinV hL hd hN P (mkSwCfg ωe ωp) (Sum.inl (s₀, x₀)) = Sum.inl (s₀, y₀) := by
      rw [hiff, hπeq]; exact fun h => hy h.1
    simp [hnot]

/-- Lower bound on `cfgProb ({x₀, y₀} ⊆ blockedEAt s₀)` by the edge expectation of
`(1 - q)^(cycleLen x₀ + cycleLen y₀)`. -/
theorem cfgProb_pair_blockedEAt_ge_edgeExp {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (hN : 0 < N) {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x₀ y₀ : Tor d L) :
    let s₀ : Fin (numLayers d N) := ⟨0, numLayers_pos hd hN⟩
    ∑ ωe : EdgeCfg d L N hd, edgeMass β ωe *
        (1 - q) ^ (cycleLen (edgeTorusPerm hL hd ωe) x₀ + cycleLen (edgeTorusPerm hL hd ωe) y₀) ≤
      cfgProb (L := L) (N := N) (hd := hd) β q
        (fun ω => ({x₀, y₀} : Finset (Tor d L)) ⊆ blockedEAt hL hd hN s₀ ω) := by
  intro s₀
  let S := numLayers d N
  have hS : 0 < S := numLayers_pos hd hN
  -- Sufficient condition for `z ∈ blockedEAt s₀ ω`: all soft pins on the cycle of `z` are `false`!
  have hsuff : ∀ (ω : SwCfg d L N hd) (z : Tor d L),
      (∀ j < cycleLen (torusPerm hL hd ω) z,
        ω (Sum.inr (((torusPerm hL hd ω : Tor d L → Tor d L)^[j + 1]) z)) = false) →
      z ∈ blockedEAt hL hd hN s₀ ω := by
    intro ω z hall
    set π := torusPerm hL hd ω
    set ℓ := cycleLen π z
    obtain ⟨hℓpos, _, hℓeq, _⟩ := cycleLen_spec π z
    have hpow_per : ∀ m : ℕ, ((π : Tor d L → Tor d L)^[m]) z = ((π : Tor d L → Tor d L)^[m % ℓ]) z := by
      intro m
      have hdiv : m = m % ℓ + ℓ * (m / ℓ) := by linarith [Nat.div_add_mod m ℓ]
      have hmul : ∀ q : ℕ, ((π : Tor d L → Tor d L)^[ℓ * q]) z = z := by
        intro q; induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, Function.iterate_add_apply, hℓeq, ih]
      conv_lhs => rw [hdiv, Function.iterate_add_apply, hmul (m / ℓ)]
    have hall_all : ∀ k : ℕ, ω (Sum.inr (((π : Tor d L → Tor d L)^[k + 1]) z)) = false := by
      intro k
      have h1 : ((π : Tor d L → Tor d L)^[k + 1]) z = ((π : Tor d L → Tor d L)^[k % ℓ + 1]) z := by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hpow_per k]
      rw [h1]; exact hall (k % ℓ) (Nat.mod_lt k hℓpos)
    have hstep : ∀ k : ℕ,
        ((netPerm hL hd hN ω : VNet d L N → VNet d L N)^[k * (S + 1)]) (Sum.inl (s₀, z)) =
          Sum.inl (s₀, ((π : Tor d L → Tor d L)^[k]) z) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul, add_comm (k * (S + 1)) (S + 1), Function.iterate_add_apply, ih,
          Function.iterate_succ_apply', netPerm_period_from_zero, netPerm_from_seam_false]
        have hk := hall_all k; rw [Function.iterate_succ_apply'] at hk
        simp [hk, Function.iterate_succ_apply', s₀, π]
    simp only [blockedEAt, blockedAtLayer, blockedSet, Finset.mem_filter, Finset.mem_univ, true_and]
    intro m
    set qm := m / (S + 1)
    set rm := m % (S + 1)
    have hdiv : m = rm + qm * (S + 1) := by dsimp only [qm, rm]; linarith [Nat.div_add_mod m (S + 1)]
    have hrm : rm < S + 1 := Nat.mod_lt m (by omega)
    rw [hdiv, Function.iterate_add_apply, hstep qm]
    by_cases hlt : rm < S
    · rw [netPerm_iterate_inl hL hd hN ω 0 rm (by omega)]; simp [softPins]
    · have hreq : rm = S := by omega
      rw [hreq, netPerm_period_from_zero]; simp [softPins]
  unfold cfgProb
  let eSplit : EdgeCfg d L N hd × (Tor d L → Bool) ≃ SwCfg d L N hd :=
    (Equiv.sumArrowEquivProdArrow _ _ _).symm
  rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
  apply Finset.sum_le_sum; intro ωe _
  set π := edgeTorusPerm hL hd ωe
  let Cx : Finset (Tor d L) := (Finset.range (cycleLen π x₀)).image (fun j => ((π : Tor d L → Tor d L)^[j + 1]) x₀)
  let Cy : Finset (Tor d L) := (Finset.range (cycleLen π y₀)).image (fun j => ((π : Tor d L → Tor d L)^[j + 1]) y₀)
  let C : Finset (Tor d L) := Cx ∪ Cy
  have hCcard : C.card ≤ cycleLen π x₀ + cycleLen π y₀ := by
    calc C.card ≤ Cx.card + Cy.card := Finset.card_union_le Cx Cy
      _ ≤ (Finset.range (cycleLen π x₀)).card + (Finset.range (cycleLen π y₀)).card :=
          sum_mono_pair Finset.card_image_le Finset.card_image_le
      _ = cycleLen π x₀ + cycleLen π y₀ := by simp
  have hem_nn : 0 ≤ edgeMass β ωe := by
    unfold edgeMass; apply Finset.prod_nonneg; intro e _
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hexp_pos : 0 < Real.exp (-β / (N : ℝ)) := Real.exp_pos _
    have hexp_le1 : Real.exp (-β / (N : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_div]; have := div_pos hβ hNpos; linarith)
    unfold pEdge; split_ifs <;> linarith
  have hpow_le : (1 - q) ^ (cycleLen π x₀ + cycleLen π y₀) ≤ (1 - q) ^ C.card :=
    pow_le_pow_of_le_one (by linarith) (by linarith) hCcard
  dsimp only
  calc edgeMass β ωe * (1 - q) ^ (cycleLen π x₀ + cycleLen π y₀)
      ≤ edgeMass β ωe * (1 - q) ^ C.card := mul_le_mul_of_nonneg_left hpow_le hem_nn
    _ = ∑ ωp : Tor d L → Bool,
          edgeMass β ωe * (if ∀ z ∈ C, ωp z = false then ∏ z : Tor d L, if ωp z then q else 1 - q else 0) := by
        rw [← Finset.mul_sum, sum_pinMass_all_false]
    _ ≤ ∑ ωp : Tor d L → Bool,
          if ({x₀, y₀} : Finset (Tor d L)) ⊆ blockedEAt hL hd hN s₀ (eSplit (ωe, ωp))
          then cfgMass β q (eSplit (ωe, ωp)) else 0 := by
        apply Finset.sum_le_sum; intro ωp _
        have heq_cfg : eSplit (ωe, ωp) = mkSwCfg ωe ωp := rfl
        rw [heq_cfg, cfgMass_mkSwCfg]
        have hπeq : torusPerm hL hd (mkSwCfg ωe ωp) = π := torusPerm_mkSwCfg hL hd ωe ωp (fun _ => false)
        have hpm_nn : 0 ≤ ∏ z : Tor d L, if ωp z then q else 1 - q :=
          Finset.prod_nonneg (fun z _ => by split_ifs <;> linarith)
        by_cases hall : ∀ z ∈ C, ωp z = false
        · have hsub : ({x₀, y₀} : Finset (Tor d L)) ⊆ blockedEAt hL hd hN s₀ (mkSwCfg ωe ωp) := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · apply hsuff; rw [hπeq]; intro j hj
              exact hall _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩))
            · rw [Finset.mem_singleton] at hz'; subst hz'
              apply hsuff; rw [hπeq]; intro j hj
              exact hall _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩))
          rw [ite_eq_left_iff.mpr (fun h => absurd hall h), ite_eq_left_iff.mpr (fun h => absurd hsub h)]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hall), mul_zero]
          split_ifs <;> [exact mul_nonneg hem_nn hpm_nn; exact le_rfl]
    _ = ∑ ωp : Tor d L → Bool,
          @ite ℝ ({x₀, y₀} ⊆ blockedEAt hL hd hN s₀ (eSplit (ωe, ωp))) (Classical.propDecidable _)
            (cfgMass β q (eSplit (ωe, ωp))) 0 :=
        Finset.sum_congr rfl (fun ωp _ => by congr 1)

/-! ## Section 2: Reusable Multi-Site Box Orbit Coupling -/

/-- For any initial box radius `R_init`, horizon `K₁`, and error tolerance `δ₀ > 0`, produces
`T_sub, R_sub ≥ 1` and `R_box = R_init + K₁ * T_sub * R_sub` such that for every even `L` with
`2 * (R_box + 2) < L` and every sufficiently large `N`, the discretized clock configuration
`disc : Ω → EdgeCfg d L N hd` has exact law `edgeMass β` and its torus permutation agrees with
`orbit ω j z` for ALL `z ∈ cubeZ 0 R_init` and ALL `j ≤ K₁` outside a measurable bad set of
probability `≤ δ₀`. -/
theorem exists_box_orbit_coupling {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (bells : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ)
    (hbells_ran : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hcount_m : ∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card))
    (hcount_law : ∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ))
    (hπdef : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      μ {ω | ¬ (∀ x y, π t ω x = y ↔
        (∃ a : ℝ, a ≤ t ∧
          Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
            p.1 < r.1 ∧
            (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
            ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) (0, x) (a, y) ∧
          ∀ e, touchesZ e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0)
    (R_init K₁ : ℕ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    let orbit := fun ω k (x : Fin d → ℤ) => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k x
    ∃ (T_sub R_sub : ℕ), 1 ≤ T_sub ∧ 1 ≤ R_sub ∧
      ∀ {L : ℕ} [NeZero L] (hL : Even L), 2 * (R_init + K₁ * T_sub * R_sub + 2) < L →
        ∃ N_coup : ℝ, 1 ≤ N_coup ∧
          ∀ {N : ℕ} (hN : 0 < N), N_coup ≤ (N : ℝ) →
            let disc : Ω → EdgeCfg d L N hd := fun ω e =>
              decide (0 < ((bells (edgeOfSw e) ω).filter (fun u =>
                (roundOf e.1.1 : ℝ) * (β / (N : ℝ)) < u ∧
                u ≤ ((roundOf e.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ)))).card)
            (∀ ωe : EdgeCfg d L N hd,
              MeasurableSet {ω | disc ω = ωe} ∧ (μ {ω | disc ω = ωe}).toReal = edgeMass β ωe) ∧
            ∃ (G_pi BadMeas : Set Ω),
              μ G_piᶜ = 0 ∧ MeasurableSet BadMeas ∧ (μ BadMeas).toReal ≤ δ₀ ∧
              ∀ ω, ω ∈ G_pi → ω ∉ BadMeas → ∀ z ∈ cubeZ (0 : Fin d → ℤ) R_init, ∀ j : ℕ, j ≤ K₁ →
                orbit ω j z ∈ cubeZ (0 : Fin d → ℤ) (R_init + j * T_sub * R_sub) ∧
                redT (L := L) (orbit ω j z) = ((edgeTorusPerm hL hd (disc ω) : Tor d L → Tor d L)^[j]) (redT z) ∧
                (j < K₁ → ∀ r : ℕ, ∀ hr : r ≤ N,
                  let v := π ((r : ℝ) * (β / (N : ℝ))) ω (orbit ω j z)
                  v ∈ cubeZ (0 : Fin d → ℤ) (R_init + (j + 1) * T_sub * R_sub) ∧
                  redT (L := L) v = segPerm hL hd (mkSwCfg (disc ω) (fun _ => false)) 0 (2 * d * r)
                    (by unfold numLayers; nlinarith) (redT (L := L) (orbit ω j z))) := by
  intro orbit
  let X := Fin d → ℤ
  let E := X × Fin d
  let count : E → ℝ → ℝ → Ω → ℕ := fun e s t ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
  let step : Ω → (ℝ × X) → (ℝ × X) → Prop := fun ω p r =>
    p.1 < r.1 ∧
    (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))
  let T_sub : ℕ := max 1 (Nat.ceil (8 * (d : ℝ) * β))
  have hTsub_pos : 0 < T_sub := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let h_sub : ℝ := β / (T_sub : ℝ)
  have hhsub_pos : 0 < h_sub := div_pos hβ (Nat.cast_pos.mpr hTsub_pos)
  have hhsub_le : h_sub ≤ 1 / (8 * (d : ℝ)) := by
    have hTge : 8 * (d : ℝ) * β ≤ (T_sub : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [T_sub]; exact_mod_cast le_max_right 1 (Nat.ceil (8 * (d : ℝ) * β)))
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hTsub_pos) (by positivity)]
    nlinarith
  have hRsub_ex : ∃ R_sub : ℕ, 1 ≤ R_sub ∧
      (T_sub : ℝ) * ((2 * (R_init + K₁ * T_sub * R_sub) + 1 : ℕ) : ℝ) ^ d * (1 / 4 : ℝ) ^ R_sub ≤ δ₀ / 2 := by
    have htend : Filter.Tendsto (fun R : ℕ => ((R : ℝ) ^ d) / (4 : ℝ) ^ R) Filter.atTop (nhds 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 4)
    let C_rad : ℝ := (T_sub : ℝ) * (2 * (R_init : ℝ) + 2 * (K₁ : ℝ) * (T_sub : ℝ) + 1) ^ d
    have hCrad_pos : 0 < C_rad := by positivity
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨R₀, hR₀⟩ := htend ((δ₀ / 2) / C_rad) (by positivity)
    let R_sub := max 1 R₀
    refine ⟨R_sub, le_max_left _ _, ?_⟩
    have hR1 : (1 : ℝ) ≤ (R_sub : ℝ) := by exact_mod_cast le_max_left 1 R₀
    have hrad : ((2 * (R_init + K₁ * T_sub * R_sub) + 1 : ℕ) : ℝ) ≤
        (2 * (R_init : ℝ) + 2 * (K₁ : ℝ) * (T_sub : ℝ) + 1) * (R_sub : ℝ) := by
      push_cast; nlinarith
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hrad d
    rw [mul_pow] at hpow
    have hR_t := hR₀ R_sub (le_max_right 1 R₀)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hR_t
    have hdiv_eq : ((R_sub : ℝ) ^ d) * (1 / 4 : ℝ) ^ R_sub = ((R_sub : ℝ) ^ d) / (4 : ℝ) ^ R_sub := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    calc (T_sub : ℝ) * ((2 * (R_init + K₁ * T_sub * R_sub) + 1 : ℕ) : ℝ) ^ d * (1 / 4 : ℝ) ^ R_sub
        ≤ (T_sub : ℝ) * ((2 * (R_init : ℝ) + 2 * (K₁ : ℝ) * (T_sub : ℝ) + 1) ^ d * (R_sub : ℝ) ^ d) *
            (1 / 4 : ℝ) ^ R_sub :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) (by positivity)
      _ = C_rad * (((R_sub : ℝ) ^ d) / (4 : ℝ) ^ R_sub) := by rw [← hdiv_eq]; unfold C_rad; ring
      _ ≤ C_rad * ((δ₀ / 2) / C_rad) := mul_le_mul_of_nonneg_left hR_t.le hCrad_pos.le
      _ = δ₀ / 2 := mul_div_cancel₀ _ hCrad_pos.ne'
  obtain ⟨R_sub, hRsub1, hDisp_err⟩ := hRsub_ex
  refine ⟨T_sub, R_sub, hTsub_pos, hRsub1, ?_⟩
  let R_box : ℕ := R_init + K₁ * T_sub * R_sub
  intro L _ hL hRL_strict
  let N_coup : ℝ := max 1 (2 * ((2 * R_box + 3 : ℕ) : ℝ) ^ d * 4 * (d : ℝ) ^ 2 * β ^ 2 / δ₀)
  refine ⟨N_coup, le_max_left _ _, ?_⟩
  intro N hN hN_ge
  have h1bell_err : ((2 * R_box + 3 : ℕ) : ℝ) ^ d * 4 * (d : ℝ) ^ 2 * β ^ 2 / (N : ℝ) ≤ δ₀ / 2 := by
    have hN1 : 2 * ((2 * R_box + 3 : ℕ) : ℝ) ^ d * 4 * (d : ℝ) ^ 2 * β ^ 2 / δ₀ ≤ (N : ℝ) :=
      (le_max_right _ _).trans hN_ge
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [div_le_div_iff₀ hNpos (by norm_num)]
    have hmul := (div_le_iff₀ hδ₀).mp hN1
    linarith
  let sliceA : EdgeSw d L N hd → ℝ := fun e => (roundOf e.1.1 : ℝ) * (β / (N : ℝ))
  let sliceB : EdgeSw d L N hd → ℝ := fun e => ((roundOf e.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ))
  let disc : Ω → EdgeCfg d L N hd := fun ω e => decide (0 < count (edgeOfSw e) (sliceA e) (sliceB e) ω)
  have hdisc_all : ∀ ωe : EdgeCfg d L N hd,
      MeasurableSet {ω | disc ω = ωe} ∧ (μ {ω | disc ω = ωe}).toReal = edgeMass β ωe := by
    intro ωe
    have hset : {ω | disc ω = ωe} =
        {ω | ∀ e ∈ (Finset.univ : Finset (EdgeSw d L N hd)),
          (0 < count (edgeOfSw e) (sliceA e) (sliceB e) ω) ↔ ωe e = true} := by
      ext ω; simp only [Set.mem_ofPred_eq, Finset.mem_univ, true_implies, disc]
      constructor
      · intro h e; rw [← h]; simp
      · intro h; funext e; have he := h e; cases hω : ωe e <;> simp_all
    constructor
    · rw [hset]
      have hset' : {ω | ∀ e ∈ (Finset.univ : Finset (EdgeSw d L N hd)),
            (0 < count (edgeOfSw e) (sliceA e) (sliceB e) ω) ↔ ωe e = true} =
          ⋂ e ∈ (Finset.univ : Finset (EdgeSw d L N hd)),
            if ωe e = true then (fun ω => count (edgeOfSw e) (sliceA e) (sliceB e) ω) ⁻¹' {k | 0 < k}
            else (fun ω => count (edgeOfSw e) (sliceA e) (sliceB e) ω) ⁻¹' {0} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        refine forall₂_congr (fun e _ => ?_)
        cases hω : ωe e <;> simp [Nat.pos_iff_ne_zero]
      rw [hset']
      exact Finset.measurableSet_biInter _ (fun e _ => by
        split_ifs <;> exact hcount_m _ _ _ (MeasurableSet.of_discrete))
    · rw [hset]
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hstep_pos : 0 < β / (N : ℝ) := div_pos hβ hNpos
      have hlaw := prob_count_bool_eq_prod μ bells hcount_m hcount_law
        (Finset.univ : Finset (EdgeSw d L N hd)) edgeOfSw sliceA sliceB (β / (N : ℝ))
        (fun e _ => by
          have hr_lt := roundOf_lt hd e.1.1
          refine ⟨by dsimp only [sliceA]; positivity, ?_, ?_, ?_⟩
          · dsimp only [sliceA, sliceB]; push_cast; nlinarith
          · dsimp only [sliceB]
            have hr1 : ((roundOf e.1.1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hr_lt
            calc ((roundOf e.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ))
                ≤ (N : ℝ) * (β / (N : ℝ)) := mul_le_mul_of_nonneg_right hr1 hstep_pos.le
              _ = β := mul_div_cancel₀ β hNpos.ne'
          · dsimp only [sliceA, sliceB]; push_cast; ring)
        (fun e₁ _ e₂ _ hne heq => by
          have hrne := edgeOfSw_roundOf_ne hne heq
          rcases lt_or_gt_of_ne hrne with hlt | hgt
          · left; dsimp only [sliceA, sliceB]
            have : ((roundOf e₁.1.1 + 1 : ℕ) : ℝ) ≤ (roundOf e₂.1.1 : ℝ) := by exact_mod_cast hlt
            exact mul_le_mul_of_nonneg_right this hstep_pos.le
          · right; dsimp only [sliceA, sliceB]
            have : ((roundOf e₂.1.1 + 1 : ℕ) : ℝ) ≤ (roundOf e₁.1.1 : ℝ) := by exact_mod_cast hgt
            exact mul_le_mul_of_nonneg_right this hstep_pos.le)
        (fun e => ωe e)
      rw [hlaw]; unfold edgeMass; apply Finset.prod_congr rfl; intro e _
      cases ωe e <;> simp [pEdge, neg_div]
  refine ⟨hdisc_all, ?_⟩
  let agrees := fun (ω : Ω) (t : ℝ) => ∀ x y, π t ω x = y ↔
    (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0, x) (a, y) ∧
      ∀ e, touchesZ e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a)
  let G_pi : Set Ω := {ω | agrees ω β ∧ ∀ r : ℕ, r ≤ N → agrees ω ((r : ℝ) * (β / (N : ℝ)))}
  have hGpi_zero : μ G_piᶜ = 0 := by
    change μ {ω | ¬ (agrees ω β ∧ ∀ r : ℕ, r ≤ N → agrees ω ((r : ℝ) * (β / (N : ℝ))))} = 0
    rw [← ae_iff]
    refine Filter.Eventually.and (ae_iff.mpr (hπdef β hβ.le le_rfl)) ?_
    rw [ae_all_iff]
    intro r
    by_cases hr : r ≤ N
    · simp only [hr, forall_const]
      have hle : (r : ℝ) * (β / (N : ℝ)) ≤ β := by
        calc (r : ℝ) * (β / (N : ℝ)) ≤ (N : ℝ) * (β / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)
          _ = β := mul_div_cancel₀ β (Nat.cast_ne_zero.mpr hN.ne')
      exact ae_iff.mpr (hπdef _ (by positivity) hle)
    · exact Filter.Eventually.of_forall fun _ hr' => (hr hr').elim
  let BadDisp : Set Ω := ⋃ (t : Fin T_sub), ⋃ x ∈ cubeZ (0 : Fin d → ℤ) R_box,
    ⋃ dirs : Fin R_sub → Fin d × Bool,
      if Function.Injective (pathOf x dirs) then
        {ω | ∀ i : Fin R_sub, 0 < count (pathEdge x dirs i) ((t.val : ℝ) * h_sub) (((t.val + 1 : ℕ) : ℝ) * h_sub) ω}
      else ∅
  have hBadDisp_meas : MeasurableSet BadDisp := by
    apply MeasurableSet.iUnion; intro t
    apply Finset.measurableSet_biUnion; intro x _
    apply MeasurableSet.iUnion; intro dirs
    split_ifs
    · have heq : {ω | ∀ i : Fin R_sub, 0 < count (pathEdge x dirs i) ((t.val : ℝ) * h_sub) (((t.val + 1 : ℕ) : ℝ) * h_sub) ω} =
          ⋂ i : Fin R_sub, (fun ω => count (pathEdge x dirs i) ((t.val : ℝ) * h_sub) (((t.val + 1 : ℕ) : ℝ) * h_sub) ω) ⁻¹' {k | 0 < k} := by
        ext ω; simp
      rw [heq]; exact MeasurableSet.iInter (fun i => hcount_m _ _ _ MeasurableSet.of_discrete)
    · exact MeasurableSet.empty
  have hBadDisp_prob : (μ BadDisp).toReal ≤ δ₀ / 2 := by
    have hterm : ∀ t : Fin T_sub, ∀ x ∈ cubeZ (0 : Fin d → ℤ) R_box,
        (μ (⋃ dirs : Fin R_sub → Fin d × Bool,
          if Function.Injective (pathOf x dirs) then
            {ω | ∀ i : Fin R_sub, 0 < count (pathEdge x dirs i) ((t.val : ℝ) * h_sub) (((t.val + 1 : ℕ) : ℝ) * h_sub) ω}
          else ∅)).toReal ≤ (1 / 4 : ℝ) ^ R_sub := by
      intro t x _
      have ha0 : 0 ≤ (t.val : ℝ) * h_sub := by positivity
      have hab : (t.val : ℝ) * h_sub < ((t.val + 1 : ℕ) : ℝ) * h_sub := by push_cast; nlinarith
      have hbβ : ((t.val + 1 : ℕ) : ℝ) * h_sub ≤ β := by
        have ht1 : ((t.val + 1 : ℕ) : ℝ) ≤ (T_sub : ℝ) := by exact_mod_cast t.isLt
        calc ((t.val + 1 : ℕ) : ℝ) * h_sub ≤ (T_sub : ℝ) * h_sub := mul_le_mul_of_nonneg_right ht1 hhsub_pos.le
          _ = β := mul_div_cancel₀ β (Nat.cast_ne_zero.mpr hTsub_pos.ne')
      have hba : ((t.val + 1 : ℕ) : ℝ) * h_sub - (t.val : ℝ) * h_sub = h_sub := by push_cast; ring
      have hdir_le : ∀ dirs : Fin R_sub → Fin d × Bool,
          (μ (if Function.Injective (pathOf x dirs) then
            {ω | ∀ i : Fin R_sub, 0 < count (pathEdge x dirs i) ((t.val : ℝ) * h_sub) (((t.val + 1 : ℕ) : ℝ) * h_sub) ω}
          else ∅)).toReal ≤ h_sub ^ R_sub := by
        intro dirs
        by_cases hinj : Function.Injective (pathOf x dirs)
        · simp only [hinj, ite_true]
          have hedge_inj := pathEdge_injective_of_pathOf_injective x dirs hinj
          have hset_eq : {ω | ∀ i : Fin R_sub, 0 < count (pathEdge x dirs i) ((t.val : ℝ) * h_sub) (((t.val + 1 : ℕ) : ℝ) * h_sub) ω} =
              {ω | ∀ i ∈ (Finset.univ : Finset (Fin R_sub)),
                (0 < count (pathEdge x dirs i) ((t.val : ℝ) * h_sub) (((t.val + 1 : ℕ) : ℝ) * h_sub) ω) ↔ true = true} := by
            ext ω; simp
          rw [hset_eq, prob_count_bool_eq_prod μ bells hcount_m hcount_law
            (Finset.univ : Finset (Fin R_sub)) (pathEdge x dirs)
            (fun _ => (t.val : ℝ) * h_sub) (fun _ => ((t.val + 1 : ℕ) : ℝ) * h_sub) h_sub
            (fun _ _ => ⟨ha0, hab, hbβ, hba⟩)
            (fun i _ j _ hne heq => absurd (hedge_inj heq) hne)
            (fun _ => true)]
          simp only [ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have h1e : 1 - Real.exp (-h_sub) ≤ h_sub := by linarith [Real.add_one_le_exp (-h_sub)]
          exact pow_le_pow_left₀ (by linarith [Real.exp_le_one_iff.mpr (show -h_sub ≤ 0 by linarith)]) h1e R_sub
        · simp only [hinj, ite_false, measure_empty, ENNReal.toReal_zero]; positivity
      have hu1 := measure_iUnion_fintype_le μ (fun dirs : Fin R_sub → Fin d × Bool =>
        if Function.Injective (pathOf x dirs) then
          {ω | ∀ i : Fin R_sub, 0 < count (pathEdge x dirs i) ((t.val : ℝ) * h_sub) (((t.val + 1 : ℕ) : ℝ) * h_sub) ω}
        else ∅)
      have hreal : (μ (⋃ dirs : Fin R_sub → Fin d × Bool,
          if Function.Injective (pathOf x dirs) then
            {ω | ∀ i : Fin R_sub, 0 < count (pathEdge x dirs i) ((t.val : ℝ) * h_sub) (((t.val + 1 : ℕ) : ℝ) * h_sub) ω}
          else ∅)).toReal ≤
          ∑ dirs : Fin R_sub → Fin d × Bool, (μ (if Function.Injective (pathOf x dirs) then
            {ω | ∀ i : Fin R_sub, 0 < count (pathEdge x dirs i) ((t.val : ℝ) * h_sub) (((t.val + 1 : ℕ) : ℝ) * h_sub) ω}
          else ∅)).toReal := by
        rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _)]
        exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top μ _)) hu1
      refine hreal.trans ?_
      calc ∑ dirs : Fin R_sub → Fin d × Bool, _
          ≤ ∑ _dirs : Fin R_sub → Fin d × Bool, h_sub ^ R_sub := Finset.sum_le_sum (fun dirs _ => hdir_le dirs)
        _ = ((2 * d : ℕ) : ℝ) ^ R_sub * h_sub ^ R_sub := by
            simp [Fintype.card_prod, Nat.mul_comm]
        _ = (2 * (d : ℝ) * h_sub) ^ R_sub := by rw [← mul_pow]; push_cast; ring
        _ ≤ (1 / 4 : ℝ) ^ R_sub := by
            apply pow_le_pow_left₀ (by positivity)
            have : 2 * (d : ℝ) * h_sub ≤ 2 * (d : ℝ) * (1 / (8 * (d : ℝ))) :=
              mul_le_mul_of_nonneg_left hhsub_le (by positivity)
            have hcancel : 2 * (d : ℝ) * (1 / (8 * (d : ℝ))) = 1 / 4 := by
              have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'; field_simp; ring
            linarith
    have hu_outer : μ BadDisp ≤ ∑ t : Fin T_sub, ∑ x ∈ cubeZ (0 : Fin d → ℤ) R_box,
        μ (⋃ dirs : Fin R_sub → Fin d × Bool,
          if Function.Injective (pathOf x dirs) then
            {ω | ∀ i : Fin R_sub, 0 < count (pathEdge x dirs i) ((t.val : ℝ) * h_sub) (((t.val + 1 : ℕ) : ℝ) * h_sub) ω}
          else ∅) :=
      (measure_iUnion_fintype_le μ _).trans (Finset.sum_le_sum (fun t _ => measure_biUnion_finset_le _ _))
    have hreal : (μ BadDisp).toReal ≤ ∑ t : Fin T_sub, ∑ x ∈ cubeZ (0 : Fin d → ℤ) R_box,
        (μ (⋃ dirs : Fin R_sub → Fin d × Bool,
          if Function.Injective (pathOf x dirs) then
            {ω | ∀ i : Fin R_sub, 0 < count (pathEdge x dirs i) ((t.val : ℝ) * h_sub) (((t.val + 1 : ℕ) : ℝ) * h_sub) ω}
          else ∅)).toReal := by
      have hrew : ∀ t : Fin T_sub, (∑ x ∈ cubeZ (0 : Fin d → ℤ) R_box,
          (μ (⋃ dirs : Fin R_sub → Fin d × Bool,
            if Function.Injective (pathOf x dirs) then
              {ω | ∀ i : Fin R_sub, 0 < count (pathEdge x dirs i) ((t.val : ℝ) * h_sub) (((t.val + 1 : ℕ) : ℝ) * h_sub) ω}
            else ∅)).toReal) =
          (∑ x ∈ cubeZ (0 : Fin d → ℤ) R_box,
            μ (⋃ dirs : Fin R_sub → Fin d × Bool,
              if Function.Injective (pathOf x dirs) then
                {ω | ∀ i : Fin R_sub, 0 < count (pathEdge x dirs i) ((t.val : ℝ) * h_sub) (((t.val + 1 : ℕ) : ℝ) * h_sub) ω}
              else ∅)).toReal := fun t => (ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _)).symm
      simp_rw [hrew]
      rw [← ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top μ _))]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top μ _))) hu_outer
    refine hreal.trans ?_
    calc ∑ t : Fin T_sub, ∑ x ∈ cubeZ (0 : Fin d → ℤ) R_box, _
        ≤ ∑ _t : Fin T_sub, ∑ _x ∈ cubeZ (0 : Fin d → ℤ) R_box, (1 / 4 : ℝ) ^ R_sub :=
          Finset.sum_le_sum (fun t _ => Finset.sum_le_sum (fun x hx => hterm t x hx))
      _ = (T_sub : ℝ) * ((cubeZ (0 : Fin d → ℤ) R_box).card : ℝ) * (1 / 4 : ℝ) ^ R_sub := by
          simp [mul_assoc]
      _ = (T_sub : ℝ) * ((2 * R_box + 1 : ℕ) : ℝ) ^ d * (1 / 4 : ℝ) ^ R_sub := by
          rw [card_cubeZ]; push_cast; ring
      _ ≤ δ₀ / 2 := hDisp_err
  let Bad1Bell : Set Ω := ⋃ x ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1), ⋃ r : Fin N,
    {ω | 2 ≤ ∑ k : Fin (2 * d), count (incEdge hd x k) ((r.val : ℝ) * (β / (N : ℝ))) (((r.val + 1 : ℕ) : ℝ) * (β / (N : ℝ))) ω}
  have hBad1Bell_meas : MeasurableSet Bad1Bell := by
    apply Finset.measurableSet_biUnion; intro x _
    apply MeasurableSet.iUnion; intro r
    have hm : Measurable (fun ω => ∑ k : Fin (2 * d),
        count (incEdge hd x k) ((r.val : ℝ) * (β / (N : ℝ))) (((r.val + 1 : ℕ) : ℝ) * (β / (N : ℝ))) ω) :=
      Finset.measurable_sum _ (fun k _ => hcount_m _ _ _)
    exact hm (MeasurableSet.of_discrete (s := Set.Ici 2))
  have hBad1Bell_prob : (μ Bad1Bell).toReal ≤ δ₀ / 2 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hterm : ∀ x ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1), ∀ r : Fin N,
        (μ {ω | 2 ≤ ∑ k : Fin (2 * d),
          count (incEdge hd x k) ((r.val : ℝ) * (β / (N : ℝ))) (((r.val + 1 : ℕ) : ℝ) * (β / (N : ℝ))) ω}).toReal ≤
        4 * (d : ℝ) ^ 2 * (β / (N : ℝ)) ^ 2 := by
      intro x _ r
      have ha0 : 0 ≤ (r.val : ℝ) * (β / (N : ℝ)) := by positivity
      have hab : (r.val : ℝ) * (β / (N : ℝ)) < ((r.val + 1 : ℕ) : ℝ) * (β / (N : ℝ)) := by
        push_cast; nlinarith [div_pos hβ hNpos]
      have hbβ : ((r.val + 1 : ℕ) : ℝ) * (β / (N : ℝ)) ≤ β := by
        have hr1 : ((r.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast r.isLt
        calc ((r.val + 1 : ℕ) : ℝ) * (β / (N : ℝ)) ≤ (N : ℝ) * (β / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right hr1 (div_pos hβ hNpos).le
          _ = β := mul_div_cancel₀ β hNpos.ne'
      have hba : ((r.val + 1 : ℕ) : ℝ) * (β / (N : ℝ)) - (r.val : ℝ) * (β / (N : ℝ)) = β / (N : ℝ) := by
        push_cast; ring
      have hb := (badSlice_prob_le hd Ω μ bells hcount_m hcount_law x ⟨ha0, hab, hbβ⟩).2
      rw [hba] at hb
      have hset : {ω | 2 ≤ ∑ k : Fin (2 * d), count (incEdge hd x k) ((r.val : ℝ) * (β / (N : ℝ)))
          (((r.val + 1 : ℕ) : ℝ) * (β / (N : ℝ))) ω} =
          {ω | ¬ ∑ k : Fin (2 * d), count (incEdge hd x k) ((r.val : ℝ) * (β / (N : ℝ)))
          (((r.val + 1 : ℕ) : ℝ) * (β / (N : ℝ))) ω ≤ 1} := by
        ext ω; simp only [Set.mem_ofPred_eq]; omega
      rw [hset]; exact hb
    have hu : μ Bad1Bell ≤ ∑ x ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1), ∑ r : Fin N,
        μ {ω | 2 ≤ ∑ k : Fin (2 * d),
          count (incEdge hd x k) ((r.val : ℝ) * (β / (N : ℝ))) (((r.val + 1 : ℕ) : ℝ) * (β / (N : ℝ))) ω} :=
      (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum (fun x _ => measure_iUnion_fintype_le μ _))
    have hreal : (μ Bad1Bell).toReal ≤ ∑ x ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1), ∑ r : Fin N,
        (μ {ω | 2 ≤ ∑ k : Fin (2 * d),
          count (incEdge hd x k) ((r.val : ℝ) * (β / (N : ℝ))) (((r.val + 1 : ℕ) : ℝ) * (β / (N : ℝ))) ω}).toReal := by
      have hrew : ∀ x ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1), (∑ r : Fin N,
          (μ {ω | 2 ≤ ∑ k : Fin (2 * d),
            count (incEdge hd x k) ((r.val : ℝ) * (β / (N : ℝ))) (((r.val + 1 : ℕ) : ℝ) * (β / (N : ℝ))) ω}).toReal) =
          (∑ r : Fin N, μ {ω | 2 ≤ ∑ k : Fin (2 * d),
            count (incEdge hd x k) ((r.val : ℝ) * (β / (N : ℝ))) (((r.val + 1 : ℕ) : ℝ) * (β / (N : ℝ))) ω}).toReal :=
        fun x _ => (ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _)).symm
      rw [Finset.sum_congr rfl hrew, ← ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top μ _))]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top μ _))) hu
    refine hreal.trans ?_
    calc ∑ x ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1), ∑ r : Fin N, _
        ≤ ∑ _x ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1), ∑ _r : Fin N, (4 * (d : ℝ) ^ 2 * (β / (N : ℝ)) ^ 2) :=
          Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun r _ => hterm x hx r))
      _ = ((cubeZ (0 : Fin d → ℤ) (R_box + 1)).card : ℝ) * (N : ℝ) * (4 * (d : ℝ) ^ 2 * (β / (N : ℝ)) ^ 2) := by
          simp [mul_assoc]
      _ = ((2 * R_box + 3 : ℕ) : ℝ) ^ d * 4 * (d : ℝ) ^ 2 * β ^ 2 / (N : ℝ) := by
          rw [card_cubeZ, show 2 * (R_box + 1) + 1 = 2 * R_box + 3 by omega]
          have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
          push_cast; field_simp
      _ ≤ δ₀ / 2 := h1bell_err
  let BadMeas : Set Ω := BadDisp ∪ Bad1Bell
  refine ⟨G_pi, BadMeas, hGpi_zero, hBadDisp_meas.union hBad1Bell_meas, ?_, ?_⟩
  · have hu := measure_union_le (μ := μ) BadDisp Bad1Bell
    have hreal : (μ BadMeas).toReal ≤ (μ BadDisp).toReal + (μ Bad1Bell).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) hu
    linarith [hreal, hBadDisp_prob, hBad1Bell_prob]
  · intro ω hGpi hnotBad z hz j hj
    have hnotDisp : ω ∉ BadDisp := fun h => hnotBad (Or.inl h)
    have hnot1Bell : ω ∉ Bad1Bell := fun h => hnotBad (Or.inr h)
    have hno_path : ∀ (t : Fin T_sub) (x : Fin d → ℤ), x ∈ cubeZ (0 : Fin d → ℤ) R_box →
        ∀ dirs : Fin R_sub → Fin d × Bool, Function.Injective (pathOf x dirs) →
          ¬ ∀ i : Fin R_sub, 0 < ((bells (pathEdge x dirs i) ω).filter
            (fun u => (t.val : ℝ) * (β / (T_sub : ℝ)) < u ∧ u ≤ ((t.val + 1 : ℕ) : ℝ) * (β / (T_sub : ℝ)))).card := by
      intro t x hx dirs hinj hall
      apply hnotDisp
      rw [Set.mem_iUnion]; refine ⟨t, ?_⟩
      rw [Set.mem_iUnion]; refine ⟨x, ?_⟩
      rw [Set.mem_iUnion]; refine ⟨hx, ?_⟩
      rw [Set.mem_iUnion]; refine ⟨dirs, ?_⟩
      simp only [hinj, ite_true, Set.mem_ofPred_eq]
      exact hall
    have hdisp : ∀ (R : ℕ), R + T_sub * R_sub ≤ R_box → ∀ x₀ ∈ cubeZ (0 : Fin d → ℤ) R,
        ∀ (a : ℝ) (y : Fin d → ℤ), a ≤ β →
        Relation.ReflTransGen (step ω) (0, x₀) (a, y) → y ∈ cubeZ (0 : Fin d → ℤ) (R + T_sub * R_sub) :=
      fun _ hRle _ hx₀ _ _ haβ hrt =>
        det_displacement_bound hβ hTsub_pos hRsub1 (fun e => bells e ω) hno_path hRle hx₀ haβ hrt
    have h1bell : ∀ x ∈ cubeZ (0 : Fin d → ℤ) (R_box + 1), ∀ r : Fin N,
        (∑ k : Fin (2 * d), count (incEdge hd x k) ((r.val : ℝ) * (β / (N : ℝ))) (((r.val + 1 : ℕ) : ℝ) * (β / (N : ℝ))) ω) ≤ 1 := by
      intro x hx r
      by_contra hgt; push Not at hgt
      apply hnot1Bell
      rw [Set.mem_iUnion]; refine ⟨x, ?_⟩
      rw [Set.mem_iUnion]; refine ⟨hx, ?_⟩
      rw [Set.mem_iUnion]; refine ⟨r, ?_⟩
      exact hgt
    have hwhole : orbit ω j z ∈ cubeZ (0 : Fin d → ℤ) (R_init + j * T_sub * R_sub) ∧
        redT (L := L) (orbit ω j z) = ((edgeTorusPerm hL hd (disc ω) : Tor d L → Tor d L)^[j]) (redT z) := by
      induction j with
      | zero => simpa [orbit] using hz
      | succ j ih =>
        obtain ⟨hmem_j, hred_j⟩ := ih (by omega)
        have hRle : (R_init + j * T_sub * R_sub) + T_sub * R_sub ≤ R_box := by
          dsimp only [R_box]
          have h1 : (j + 1) * T_sub * R_sub ≤ K₁ * T_sub * R_sub :=
            Nat.mul_le_mul_right R_sub (Nat.mul_le_mul_right T_sub hj)
          have h2 : (j + 1) * T_sub * R_sub = j * T_sub * R_sub + T_sub * R_sub := by ring
          omega
        obtain ⟨⟨a_N, x_N, haN_le, hrt_N, hq_N, hxN_mem, hxN_red⟩, _⟩ :=
          det_period_agree hL hd hN hRL_strict hβ (fun e => bells e ω) (fun e u hu => hbells_ran e ω u hu)
            hdisp h1bell hRle hmem_j
        have hpi_eq : π β ω (orbit ω j z) = x_N := (hGpi.1 (orbit ω j z) x_N).mpr ⟨a_N, haN_le, hrt_N, hq_N⟩
        have horb_succ : orbit ω (j + 1) z = x_N := by
          rw [show orbit ω (j + 1) z = π β ω (orbit ω j z) from Function.iterate_succ_apply' _ j z, hpi_eq]
        rw [horb_succ]
        have hrad_eq : R_init + (j + 1) * T_sub * R_sub = R_init + j * T_sub * R_sub + T_sub * R_sub := by ring
        refine ⟨hrad_eq ▸ hxN_mem, ?_⟩
        rw [Function.iterate_succ_apply', ← hred_j]; exact hxN_red
    refine ⟨hwhole.1, hwhole.2, ?_⟩
    intro hj' r hr v
    have hrad : R_init + j * T_sub * R_sub + T_sub * R_sub = R_init + (j + 1) * T_sub * R_sub := by ring
    have hRle : (R_init + j * T_sub * R_sub) + T_sub * R_sub ≤ R_box := by
      rw [hrad]
      unfold R_box
      gcongr <;> omega
    obtain ⟨a, w, ha, hrt, hq, hw, he⟩ :=
      (det_period_agree hL hd hN hRL_strict hβ (fun e => bells e ω)
        (fun e u hu => hbells_ran e ω u hu) hdisp h1bell hRle hwhole.1).2 r hr
    have hv : v = w := (hGpi.2 r hr _ w).mpr ⟨a, ha, hrt, hq⟩
    rw [hv, ← hrad]
    exact ⟨hw, he⟩

/-! ## Section 3: Two-Point Hitting Coupling & Simultaneous Finite-Orbit Bound -/

/-- Continuous-time first-hit event from `x` to `y` relative to `{x, y}`: there exists `k > 0`
with `orbit ω k x = y` and `orbit ω m x ∉ {x, y}` for all `0 < m < k`. -/
def hitPairEvent {d : ℕ} {Ω : Type} (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ)) (β : ℝ)
    (x y : Fin d → ℤ) (ω : Ω) : Prop :=
  let orbit := fun k z => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k z
  ∃ k : ℕ, 0 < k ∧ orbit k x = y ∧ ∀ m, 0 < m → m < k → orbit m x ≠ x ∧ orbit m x ≠ y

private lemma measurable_orbit_at {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ)) (hπm : ∀ t x, Measurable (fun ω => π t ω x))
    (β : ℝ) (k : ℕ) (x : Fin d → ℤ) :
    Measurable (fun ω => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k x) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    intro S hS
    have heq : (fun ω => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) (k + 1) x) ⁻¹' S =
        ⋃ z : Fin d → ℤ, ((fun ω => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k x) ⁻¹' {z} ∩
          (fun ω => π β ω z) ⁻¹' S) := by
      ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · intro h; refine ⟨Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k x, rfl, ?_⟩
        simpa [Function.iterate_succ_apply'] using h
      · rintro ⟨z, hz, hπ⟩; simpa [Function.iterate_succ_apply', hz] using hπ
    rw [heq]
    exact MeasurableSet.iUnion (fun z => (ih (MeasurableSet.singleton z)).inter (hπm β z hS))

set_option maxHeartbeats 800000 in
/-- Two-point hitting coupling: for any `x ≠ y`, `δ > 0`, `q_max ∈ (0, 1)`, produces `q ∈ (0, q_max]`
and `L_coup` such that for every even `L ≥ L_coup` and every sufficiently large `N`,
`|cfgProb (nextPinV (s₀, redT x) = (s₀, redT y)) - (μ {hitPairEvent π β x y}).toReal| ≤ δ`. -/
theorem exists_two_point_hit_coupling {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (bells : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ)
    (hbells_ran : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hcount_m : ∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card))
    (hcount_law : ∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ))
    (hπm : ∀ t x, Measurable (fun ω => π t ω x))
    (hπdef : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      μ {ω | ¬ (∀ x y, π t ω x = y ↔
        (∃ a : ℝ, a ≤ t ∧
          Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
            p.1 < r.1 ∧
            (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
            ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) (0, x) (a, y) ∧
          ∀ e, touchesZ e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0)
    (x y : Fin d → ℤ) {δ q_max : ℝ} (hδ : 0 < δ) (hq_max0 : 0 < q_max) (hq_max1 : q_max < 1) :
    ∃ (q L_coup : ℝ), 0 < q ∧ q ≤ q_max ∧ 100 ≤ L_coup ∧
      ∀ {L : ℕ} [NeZero L] (hL : Even L), L_coup ≤ (L : ℝ) →
        ∃ N_coup : ℝ, 1 ≤ N_coup ∧
          ∀ {N : ℕ} (hN : 0 < N), N_coup ≤ (N : ℝ) →
            let s₀ : Fin (numLayers d N) := ⟨0, numLayers_pos hd hN⟩
            let T₀ : Finset (Tor d L) := {redT x, redT y}
            |cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
                nextPinV hL hd hN (softPins d L N ∪ testPins s₀ T₀) ω
                  (Sum.inl (s₀, redT x)) = Sum.inl (s₀, redT y)) -
              (μ {ω | hitPairEvent π β x y ω}).toReal| ≤ δ := by
  let orbit := fun ω k z => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k z
  let Aset : ℕ → Set Ω := fun k =>
    {ω | orbit ω (k + 1) x = y ∧ ∀ m, 0 < m → m < k + 1 → orbit ω m x ≠ x ∧ orbit ω m x ≠ y}
  have hA_meas : ∀ k : ℕ, MeasurableSet (Aset k) := by
    intro k
    have heq : Aset k = ((fun ω => orbit ω (k + 1) x) ⁻¹' {y}) ∩
        ⋂ m ∈ Finset.Icc 1 k, (((fun ω => orbit ω m x) ⁻¹' {x})ᶜ ∩ ((fun ω => orbit ω m x) ⁻¹' {y})ᶜ) := by
      ext ω; simp only [Aset, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_iInter, Finset.mem_Icc, Set.mem_compl_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun m hm => h2 m hm.1 (by omega)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun m hm1 hm2 => h2 m ⟨hm1, by omega⟩⟩
    rw [heq]
    exact (measurable_orbit_at π hπm β (k + 1) x (MeasurableSet.singleton y)).inter
      (Finset.measurableSet_biInter _ (fun m _ =>
        ((measurable_orbit_at π hπm β m x (MeasurableSet.singleton x)).compl).inter
          ((measurable_orbit_at π hπm β m x (MeasurableSet.singleton y)).compl)))
  have hA_disj : Pairwise (Function.onFun Disjoint Aset) := by
    intro a b hab; rw [Function.onFun, Set.disjoint_left]; intro ω ha hb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact (hb.2 (a + 1) (by omega) (by omega)).2 ha.1
    · exact (ha.2 (b + 1) (by omega) (by omega)).2 hb.1
  have hhit_eq : {ω | hitPairEvent π β x y ω} = ⋃ k : ℕ, Aset k := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, hitPairEvent, Aset]
    constructor
    · rintro ⟨k, hk0, hky, hmin⟩
      exact ⟨k - 1, by rwa [show k - 1 + 1 = k by omega], fun m hm1 hm2 => hmin m hm1 (by omega)⟩
    · rintro ⟨k, h1, h2⟩; exact ⟨k + 1, by omega, h1, h2⟩
  have hhit_meas : MeasurableSet {ω | hitPairEvent π β x y ω} :=
    hhit_eq ▸ MeasurableSet.iUnion hA_meas
  let p_hit : ℝ := (μ {ω | hitPairEvent π β x y ω}).toReal
  have htsum_A : HasSum (fun k : ℕ => (μ (Aset k)).toReal) p_hit := by
    dsimp only [p_hit]; rw [hhit_eq, measure_iUnion hA_disj hA_meas]
    have hne : (∑' k : ℕ, μ (Aset k)) ≠ ⊤ := by
      rw [← measure_iUnion hA_disj hA_meas]; exact measure_ne_top μ _
    rw [ENNReal.tsum_toReal_eq (fun k => measure_ne_top μ _)]
    exact ENNReal.hasSum_toReal hne
  obtain ⟨K₀, hK0_tail⟩ : ∃ K₀ : ℕ, p_hit - ∑ k ∈ Finset.range K₀, (μ (Aset k)).toReal ≤ δ / 5 := by
    have htend := htsum_A.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨K₀, hK₀⟩ := htend (δ / 5) (by linarith)
    refine ⟨K₀, ?_⟩
    have h := hK₀ K₀ le_rfl; rw [Real.dist_eq, abs_lt] at h; linarith
  let q : ℝ := min q_max (δ / (5 * ((K₀ : ℝ) + 1)))
  have hq0 : 0 < q := lt_min hq_max0 (by positivity)
  have hq_le_max : q ≤ q_max := min_le_left _ _
  have hq1 : q < 1 := lt_of_le_of_lt hq_le_max hq_max1
  have hK0q : (K₀ : ℝ) * q ≤ δ / 5 := by
    have hq_le2 : q ≤ δ / (5 * ((K₀ : ℝ) + 1)) := min_le_right _ _
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 5 * ((K₀ : ℝ) + 1))).mp hq_le2
    nlinarith [hq0]
  obtain ⟨K₁, hK0_le_K1, hK1_pow⟩ : ∃ K₁ : ℕ, K₀ ≤ K₁ ∧ (1 - q) ^ K₁ ≤ δ / 5 := by
    have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 1 - q by linarith) (show 1 - q < 1 by linarith)
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨M, hM⟩ := htend (δ / 5) (by linarith)
    refine ⟨max K₀ M, le_max_left _ _, ?_⟩
    have h := hM (max K₀ M) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by linarith) _)] at h; exact h.le
  -- Initial radius `R_init` containing both `x` and `y`:
  let R_init : ℕ := Finset.univ.sup (fun i : Fin d => max (x i).natAbs (y i).natAbs)
  have hx_init : x ∈ cubeZ (0 : Fin d → ℤ) R_init := by
    rw [mem_cubeZ_zero_iff]; intro i
    have hle : (x i).natAbs ≤ R_init :=
      (le_max_left _ _).trans (Finset.le_sup (f := fun j : Fin d => max (x j).natAbs (y j).natAbs) (Finset.mem_univ i))
    omega
  have hy_init : y ∈ cubeZ (0 : Fin d → ℤ) R_init := by
    rw [mem_cubeZ_zero_iff]; intro i
    have hle : (y i).natAbs ≤ R_init :=
      (le_max_right _ _).trans (Finset.le_sup (f := fun j : Fin d => max (x j).natAbs (y j).natAbs) (Finset.mem_univ i))
    omega
  obtain ⟨T_sub, R_sub, hTsub1, hRsub1, hBox⟩ :=
    exists_box_orbit_coupling hd hβ Ω μ bells hbells_ran hcount_m hcount_law π hπdef R_init K₁ (by linarith : 0 < 2 * (δ / 5))
  let R_box : ℕ := R_init + K₁ * T_sub * R_sub
  let L_coup : ℝ := max 100 ((2 * (R_box + 3) : ℕ) : ℝ)
  refine ⟨q, L_coup, hq0, hq_le_max, le_max_left _ _, ?_⟩
  intro L _ hL hL_ge
  have hRL_strict : 2 * (R_box + 2) < L := by
    have h1 : ((2 * (R_box + 3) : ℕ) : ℝ) ≤ (L : ℝ) := (le_max_right _ _).trans hL_ge
    have h2 : 2 * (R_box + 3) ≤ L := by exact_mod_cast h1
    omega
  obtain ⟨N_coup, hNcoup1, hBoxN⟩ := hBox hL hRL_strict
  refine ⟨N_coup, hNcoup1, ?_⟩
  intro N hN hN_ge s₀ T₀
  obtain ⟨hdisc_all, G_pi, BadMeas, hGpi_zero, hBad_meas, hBad_prob, horb_agree⟩ := hBoxN hN hN_ge
  let disc : Ω → EdgeCfg d L N hd := fun ω e =>
    decide (0 < ((bells (edgeOfSw e) ω).filter (fun u =>
      (roundOf e.1.1 : ℝ) * (β / (N : ℝ)) < u ∧
      u ≤ ((roundOf e.1.1 + 1 : ℕ) : ℝ) * (β / (N : ℝ)))).card)
  let f_disc : Ω → ℝ := fun ω =>
    let σ := edgeTorusPerm hL hd (disc ω)
    let τ := hitTime σ T₀ (redT x)
    if ((σ : Tor d L → Tor d L)^[τ]) (redT x) = redT y then (1 - q) ^ τ else 0
  let g_ind : Ω → ℝ := fun ω => if hitPairEvent π β x y ω then (1 : ℝ) else 0
  let TailA : Set Ω := {ω | hitPairEvent π β x y ω ∧ ∀ k ∈ Finset.range K₀, ω ∉ Aset k}
  have hTailA_meas : MeasurableSet TailA := by
    have heq : TailA = {ω | hitPairEvent π β x y ω} \ ⋃ k ∈ Finset.range K₀, Aset k := by
      ext ω; simp [TailA]
    rw [heq]; exact hhit_meas.diff (Finset.measurableSet_biUnion _ (fun k _ => hA_meas k))
  have hTailA_prob : (μ TailA).toReal ≤ δ / 5 := by
    have hdisj_sub : Disjoint TailA (⋃ k ∈ Finset.range K₀, Aset k) := by
      rw [Set.disjoint_left]; intro ω h1 h2
      rw [Set.mem_iUnion] at h2; obtain ⟨k, hk⟩ := h2
      rw [Set.mem_iUnion] at hk; obtain ⟨hkr, hka⟩ := hk
      exact h1.2 k hkr hka
    have hunion_eq : TailA ∪ (⋃ k ∈ Finset.range K₀, Aset k) = {ω | hitPairEvent π β x y ω} := by
      ext ω; simp only [Set.mem_union, TailA, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro (h | ⟨k, _, hka⟩)
        · exact h.1
        · have hmem : ω ∈ ⋃ i, Aset i := Set.mem_iUnion.mpr ⟨k, hka⟩
          rw [← hhit_eq] at hmem; exact hmem
      · intro hh
        by_cases hex : ∃ k ∈ Finset.range K₀, ω ∈ Aset k
        · obtain ⟨k, hk, hka⟩ := hex; exact Or.inr ⟨k, hk, hka⟩
        · left; push Not at hex; exact ⟨hh, hex⟩
    have hsum_range : (μ (⋃ k ∈ Finset.range K₀, Aset k)).toReal =
        ∑ k ∈ Finset.range K₀, (μ (Aset k)).toReal := by
      rw [measure_biUnion_finset (fun a _ b _ h => hA_disj h) (fun k _ => hA_meas k),
        ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _)]
    have hadd : (μ TailA).toReal + (μ (⋃ k ∈ Finset.range K₀, Aset k)).toReal = p_hit := by
      dsimp only [p_hit]
      rw [← hunion_eq, measure_union hdisj_sub (Finset.measurableSet_biUnion _ (fun k _ => hA_meas k)),
        ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
    linarith only [hadd, hsum_range, hK0_tail]
  -- Pointwise comparison `|f_disc ω - g_ind ω|` on `G_pi`:
  have hpt_fg : ∀ ω : Ω, ω ∈ G_pi → |f_disc ω - g_ind ω| ≤
      (if ω ∈ BadMeas then (1 : ℝ) else 0) +
      (if ω ∈ TailA then (1 : ℝ) else 0) +
      (K₀ : ℝ) * q + (1 - q) ^ K₁ := by
    intro ω hωpi
    have h1q0 : 0 ≤ 1 - q := by linarith
    have h1q1 : 1 - q ≤ 1 := by linarith
    have hf01 : 0 ≤ f_disc ω ∧ f_disc ω ≤ 1 := by
      dsimp only [f_disc]; split_ifs <;> [exact ⟨pow_nonneg h1q0 _, pow_le_one₀ h1q0 h1q1⟩; exact ⟨le_rfl, zero_le_one⟩]
    have hg01 : 0 ≤ g_ind ω ∧ g_ind ω ≤ 1 := by
      dsimp only [g_ind]; split_ifs <;> constructor <;> norm_num
    have hdiff1 : |f_disc ω - g_ind ω| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith only [hf01.1, hf01.2, hg01.1, hg01.2]
    have hnn1 : 0 ≤ (if ω ∈ BadMeas then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have hnn2 : 0 ≤ (if ω ∈ TailA then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have hnn3 : 0 ≤ (K₀ : ℝ) * q := by positivity
    have hnn4 : 0 ≤ (1 - q) ^ K₁ := pow_nonneg h1q0 _
    by_cases hbad : ω ∈ BadMeas
    · simp only [hbad, ite_true]; linarith only [hdiff1, hnn2, hnn3, hnn4]
    · by_cases htail : ω ∈ TailA
      · simp only [htail, ite_true]; linarith only [hdiff1, hnn1, hnn3, hnn4]
      · set σ := edgeTorusPerm hL hd (disc ω)
        set τ := hitTime σ T₀ (redT x)
        have hxT : redT (L := L) x ∈ T₀ := Finset.mem_insert_self _ _
        obtain ⟨hτpos, _, hτmem, hτmin⟩ := hitTime_spec σ T₀ hxT
        have hbox_sub : ∀ m, m ≤ K₁ → orbit ω m x ∈ cubeZ (0 : Fin d → ℤ) R_box := by
          intro m hm
          have h1 := (horb_agree ω hωpi hbad x hx_init m hm).1
          dsimp only [orbit] at h1 ⊢
          rw [mem_cubeZ_zero_iff] at h1 ⊢; intro i; have ⟨ha, hb⟩ := h1 i
          have hle : R_init + m * T_sub * R_sub ≤ R_box := by
            dsimp only [R_box]; exact sum_mono_pair le_rfl (Nat.mul_le_mul_right R_sub (Nat.mul_le_mul_right T_sub hm))
          omega
        have hx_box : x ∈ cubeZ (0 : Fin d → ℤ) R_box := by
          have hle : R_init ≤ R_box := Nat.le_add_right _ _
          rw [mem_cubeZ_zero_iff] at hx_init ⊢; intro i; have ⟨ha, hb⟩ := hx_init i; omega
        have hy_box : y ∈ cubeZ (0 : Fin d → ℤ) R_box := by
          have hle : R_init ≤ R_box := Nat.le_add_right _ _
          rw [mem_cubeZ_zero_iff] at hy_init ⊢; intro i; have ⟨ha, hb⟩ := hy_init i; omega
        have hRL_box : 2 * R_box < L := by dsimp only [R_box] at hRL_strict ⊢; omega
        by_cases hhit : hitPairEvent π β x y ω
        · have hex : ∃ k ∈ Finset.range K₀, ω ∈ Aset k := by
            by_contra h; push Not at h; exact htail ⟨hhit, h⟩
          obtain ⟨k, hk_lt, hkA⟩ := hex
          rw [Finset.mem_range] at hk_lt
          have hτ_eq : τ = k + 1 := by
            apply le_antisymm
            · apply hτmin (k + 1) (by omega)
              have hag : redT (L := L) (orbit ω (k + 1) x) = ((σ : Tor d L → Tor d L)^[k + 1]) (redT x) :=
                (horb_agree ω hωpi hbad x hx_init (k + 1) (by omega)).2.1
              rw [hkA.1] at hag; rw [← hag]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            · by_contra hlt; push Not at hlt
              have hag : redT (L := L) (orbit ω τ x) = ((σ : Tor d L → Tor d L)^[τ]) (redT x) :=
                (horb_agree ω hωpi hbad x hx_init τ (by omega)).2.1
              rw [← hag] at hτmem
              rcases Finset.mem_insert.mp hτmem with hredx | hredy
              · exact (hkA.2 τ hτpos hlt).1 (redT_inj_on_cubeZ hRL_box (hbox_sub τ (by omega)) hx_box hredx)
              · rw [Finset.mem_singleton] at hredy
                exact (hkA.2 τ hτpos hlt).2 (redT_inj_on_cubeZ hRL_box (hbox_sub τ (by omega)) hy_box hredy)
          have hσy : ((σ : Tor d L → Tor d L)^[τ]) (redT x) = redT y := by
            have hag : redT (L := L) (orbit ω (k + 1) x) = ((σ : Tor d L → Tor d L)^[k + 1]) (redT x) :=
              (horb_agree ω hωpi hbad x hx_init (k + 1) (by omega)).2.1
            rw [hτ_eq, ← hag, hkA.1]
          have hf_eq : f_disc ω = (1 - q) ^ (k + 1) := by
            change (if ((σ : Tor d L → Tor d L)^[τ]) (redT x) = redT y then (1 - q) ^ τ else 0) = _
            rw [hσy, hτ_eq]; simp
          have hg_eq : g_ind ω = 1 := by dsimp only [g_ind]; simp [hhit]
          rw [hf_eq, hg_eq, abs_of_nonpos (by linarith [pow_le_one₀ h1q0 h1q1 (n := k + 1)]), neg_sub]
          have hbern : 1 - (1 - q) ^ (k + 1) ≤ ((k + 1 : ℕ) : ℝ) * q := by
            clear * - hq0 hq1
            induction (k + 1) with
            | zero => simp
            | succ m ih =>
              push_cast
              have hpm : (1 - q) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
              rw [pow_succ]; nlinarith
          have hk1_le : ((k + 1 : ℕ) : ℝ) * q ≤ (K₀ : ℝ) * q :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hk_lt) hq0.le
          linarith only [hbern, hk1_le, hnn1, hnn2, hnn4]
        · have hg_eq : g_ind ω = 0 := by dsimp only [g_ind]; simp [hhit]
          rw [hg_eq, sub_zero, abs_of_nonneg hf01.1]
          by_cases hσy : ((σ : Tor d L → Tor d L)^[τ]) (redT x) = redT y
          · have hτ_ge : K₁ < τ := by
              by_contra hle; push Not at hle
              have hag : redT (L := L) (orbit ω τ x) = ((σ : Tor d L → Tor d L)^[τ]) (redT x) :=
                (horb_agree ω hωpi hbad x hx_init τ hle).2.1
              rw [hσy] at hag
              have hy_eq : orbit ω τ x = y := redT_inj_on_cubeZ hRL_box (hbox_sub τ hle) hy_box hag
              have hmin : ∀ m, 0 < m → m < τ → orbit ω m x ≠ x ∧ orbit ω m x ≠ y := by
                intro m hm1 hm2; constructor
                · intro hmx
                  have hm_ag : redT (L := L) (orbit ω m x) = ((σ : Tor d L → Tor d L)^[m]) (redT x) :=
                    (horb_agree ω hωpi hbad x hx_init m (by omega)).2.1
                  rw [hmx] at hm_ag
                  have := hτmin m hm1 (hm_ag ▸ hxT); omega
                · intro hmy
                  have hm_ag : redT (L := L) (orbit ω m x) = ((σ : Tor d L → Tor d L)^[m]) (redT x) :=
                    (horb_agree ω hωpi hbad x hx_init m (by omega)).2.1
                  rw [hmy] at hm_ag
                  have := hτmin m hm1 (hm_ag ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)); omega
              exact hhit ⟨τ, hτpos, hy_eq, hmin⟩
            have hf_eq : f_disc ω = (1 - q) ^ τ := by
              change (if ((σ : Tor d L → Tor d L)^[τ]) (redT x) = redT y then (1 - q) ^ τ else 0) = _
              simp [hσy]
            rw [hf_eq]
            have hpow : (1 - q) ^ τ ≤ (1 - q) ^ K₁ := pow_le_pow_of_le_one h1q0 h1q1 (by omega)
            linarith only [hpow, hnn1, hnn2, hnn3]
          · have hf_eq : f_disc ω = 0 := by
              change (if ((σ : Tor d L → Tor d L)^[τ]) (redT x) = redT y then (1 - q) ^ τ else 0) = _
              simp [hσy]
            rw [hf_eq]; linarith only [hnn1, hnn2, hnn3, hnn4]
  -- Integrate `f_disc`, `g_ind`, and `hpt_fg`:
  let cVal : EdgeCfg d L N hd → ℝ := fun ωe =>
    if ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[hitTime (edgeTorusPerm hL hd ωe) T₀ (redT x)]) (redT x) = redT y
    then (1 - q) ^ hitTime (edgeTorusPerm hL hd ωe) T₀ (redT x) else 0
  have hf_sum : f_disc = fun ω => ∑ ωe : EdgeCfg d L N hd,
      Set.indicator {ω' | disc ω' = ωe} (fun _ => cVal ωe) ω := by
    funext ω
    rw [Finset.sum_eq_single (disc ω) (fun ωe _ hne => Set.indicator_of_notMem (by simp [Ne.symm hne]) _)
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Set.indicator_of_mem (by simp)]
  have hf_pair := integrable_and_integral_finset_sum μ Finset.univ
    (fun ωe ω => Set.indicator {ω' | disc ω' = ωe} (fun _ => cVal ωe) ω)
    (fun ωe _ => (integrable_const _).indicator (hdisc_all ωe).1)
  have hf_int : Integrable f_disc μ := hf_sum.symm ▸ hf_pair.1
  have hf_int_eq : ∫ ω, f_disc ω ∂μ =
      cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
        nextPinV hL hd hN (softPins d L N ∪ testPins s₀ T₀) ω
          (Sum.inl (s₀, redT x)) = Sum.inl (s₀, redT y)) := by
    rw [cfgProb_nextPin_pair_eq_edgeExp, hf_sum, hf_pair.2]
    apply Finset.sum_congr rfl; intro ωe _
    rw [integral_indicator_const _ (hdisc_all ωe).1, smul_eq_mul, Measure.real, (hdisc_all ωe).2]
  have hg_ind_eq : g_ind = Set.indicator {ω | hitPairEvent π β x y ω} (fun _ => (1 : ℝ)) := by
    funext ω; unfold g_ind Set.indicator; by_cases h : hitPairEvent π β x y ω <;> simp [h]
  have hg_int : Integrable g_ind μ := by rw [hg_ind_eq]; exact (integrable_const _).indicator hhit_meas
  have hg_int_val : ∫ ω, g_ind ω ∂μ = p_hit := by
    rw [hg_ind_eq, integral_indicator_const _ hhit_meas, smul_eq_mul, mul_one]; rfl
  let rhs : Ω → ℝ := fun ω =>
    Set.indicator BadMeas (fun _ => (1 : ℝ)) ω +
    Set.indicator TailA (fun _ => (1 : ℝ)) ω +
    ((K₀ : ℝ) * q + (1 - q) ^ K₁)
  have hrhs_int : Integrable rhs μ :=
    (((integrable_const _).indicator hBad_meas).add ((integrable_const _).indicator hTailA_meas)).add
      (integrable_const _)
  have hae : ∀ᵐ ω ∂μ, |f_disc ω - g_ind ω| ≤ rhs ω := by
    have hmem : ∀ᵐ ω ∂μ, ω ∈ G_pi := by rwa [ae_iff]
    filter_upwards [hmem] with ω hω
    have h := hpt_fg ω hω
    have h1 : (if ω ∈ BadMeas then (1 : ℝ) else 0) = Set.indicator BadMeas (fun _ => (1 : ℝ)) ω := by
      unfold Set.indicator; split_ifs <;> rfl
    have h2 : (if ω ∈ TailA then (1 : ℝ) else 0) = Set.indicator TailA (fun _ => (1 : ℝ)) ω := by
      unfold Set.indicator; split_ifs <;> rfl
    dsimp only [rhs]; linarith only [h, h1, h2]
  have hrhs_val : ∫ ω, rhs ω ∂μ = (μ BadMeas).toReal + (μ TailA).toReal + ((K₀ : ℝ) * q + (1 - q) ^ K₁) := by
    have h12 : Integrable (fun ω => BadMeas.indicator (fun _ => (1 : ℝ)) ω + TailA.indicator (fun _ => (1 : ℝ)) ω) μ :=
      ((integrable_const (1 : ℝ)).indicator hBad_meas).add ((integrable_const (1 : ℝ)).indicator hTailA_meas)
    have h1 := integral_add h12 (integrable_const ((K₀ : ℝ) * q + (1 - q) ^ K₁))
    have h2 := integral_add ((integrable_const (μ := μ) (1 : ℝ)).indicator hBad_meas)
      ((integrable_const (μ := μ) (1 : ℝ)).indicator hTailA_meas)
    change ∫ ω, ((BadMeas.indicator (fun _ => (1 : ℝ)) ω + TailA.indicator (fun _ => (1 : ℝ)) ω) +
      ((K₀ : ℝ) * q + (1 - q) ^ K₁)) ∂μ = _
    rw [h1, h2, integral_indicator_const _ hBad_meas, integral_indicator_const _ hTailA_meas,
      integral_const, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      Measure.real, Measure.real, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  calc |cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
          nextPinV hL hd hN (softPins d L N ∪ testPins s₀ T₀) ω
            (Sum.inl (s₀, redT x)) = Sum.inl (s₀, redT y)) - p_hit|
      = |(∫ ω, f_disc ω ∂μ) - (∫ ω, g_ind ω ∂μ)| := by rw [hf_int_eq, hg_int_val]
    _ = |∫ ω, (f_disc ω - g_ind ω) ∂μ| := by rw [integral_sub hf_int hg_int]
    _ ≤ ∫ ω, |f_disc ω - g_ind ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, rhs ω ∂μ := integral_mono_ae (hf_int.sub hg_int).abs hrhs_int hae
    _ = (μ BadMeas).toReal + (μ TailA).toReal + ((K₀ : ℝ) * q + (1 - q) ^ K₁) := hrhs_val
    _ ≤ 2 * (δ / 5) + δ / 5 + (δ / 5 + δ / 5) := by linarith only [hBad_prob, hTailA_prob, hK0q, hK1_pow]
    _ = δ := by ring

/-- Joint finite-orbit upper bound `P(¬free x ∧ ¬free y) ≤ C₁^2 * β^(-d)` deduced from the
finite-torus two-point return-rate bound `returnRate s₀ {redT x, redT y} ≤ C₁ * β^(-d/2)`. -/
theorem prob_both_not_free_le {d : ℕ} (hd : 0 < d) {β C₁ : ℝ} (hβ : 0 < β) (_hC₁ : 0 < C₁)
    (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (bells : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ)
    (hbells_ran : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hcount_m : ∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card))
    (hcount_law : ∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ))
    (hπm : ∀ t x, Measurable (fun ω => π t ω x))
    (hπdef : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      μ {ω | ¬ (∀ x y, π t ω x = y ↔
        (∃ a : ℝ, a ≤ t ∧
          Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
            p.1 < r.1 ∧
            (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
            ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) (0, x) (a, y) ∧
          ∀ e, touchesZ e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0)
    (hRet_fam : ∀ {q : ℝ}, 0 < q → q < 1 →
      ∃ L₀ : ℝ, 100 ≤ L₀ ∧ ∀ {L : ℕ} [NeZero L] (hL : Even L), L₀ ≤ (L : ℝ) →
        ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ {N : ℕ} (hN : 0 < N), 6 ∣ N → N₀ ≤ (N : ℝ) →
          ∀ (T : Finset (Tor d L)), T.Nonempty → T.card ≤ 2 →
            returnRate hL hd hN β q ⟨0, numLayers_pos hd hN⟩ T ≤ C₁ * β ^ (-(d : ℝ) / 2))
    (x y : Fin d → ℤ) (hxy : x ≠ y) :
    let orbit := fun ω k z => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k z
    let free := fun ω z => ∀ k : ℕ, 0 < k → orbit ω k z ≠ z
    (μ {ω | ¬ free ω x ∧ ¬ free ω y}).toReal ≤ C₁ ^ 2 * β ^ (-(d : ℝ)) := by
  intro orbit free
  -- It suffices to prove `≤ C₁^2 * β^(-d) + δ` for every `δ > 0`!
  apply le_of_forall_pos_le_add; intro δ hδ
  let Bset : ℕ → Set Ω := fun K =>
    {ω | (∃ k, 1 ≤ k ∧ k ≤ K ∧ orbit ω k x = x) ∧ (∃ k, 1 ≤ k ∧ k ≤ K ∧ orbit ω k y = y)}
  have hB_meas : ∀ K : ℕ, MeasurableSet (Bset K) := by
    intro K
    have heq : Bset K = (⋃ k ∈ Finset.Icc 1 K, (fun ω => orbit ω k x) ⁻¹' {x}) ∩
        (⋃ k ∈ Finset.Icc 1 K, (fun ω => orbit ω k y) ⁻¹' {y}) := by
      ext ω; simp [Bset, and_assoc]
    rw [heq]
    exact (Finset.measurableSet_biUnion _ (fun k _ => measurable_orbit_at π hπm β k x (MeasurableSet.singleton x))).inter
      (Finset.measurableSet_biUnion _ (fun k _ => measurable_orbit_at π hπm β k y (MeasurableSet.singleton y)))
  have hB_mono : Monotone Bset := by
    intro a b hab ω ⟨⟨kx, h1, h2, h3⟩, ⟨ky, h4, h5, h6⟩⟩
    exact ⟨⟨kx, h1, h2.trans hab, h3⟩, ⟨ky, h4, h5.trans hab, h6⟩⟩
  have hB_union : (⋃ K : ℕ, Bset K) = {ω | ¬ free ω x ∧ ¬ free ω y} := by
    ext ω; simp only [Set.mem_iUnion, Bset, Set.mem_ofPred_eq, free, not_forall, not_not]
    constructor
    · rintro ⟨K, ⟨kx, h1, _, h3⟩, ⟨ky, h4, _, h6⟩⟩
      exact ⟨⟨kx, h1, h3⟩, ⟨ky, h4, h6⟩⟩
    · rintro ⟨⟨kx, h1, h3⟩, ⟨ky, h4, h6⟩⟩
      exact ⟨max kx ky, ⟨kx, h1, le_max_left _ _, h3⟩, ⟨ky, h4, le_max_right _ _, h6⟩⟩
  have hlim : Filter.Tendsto (fun K : ℕ => (μ (Bset K)).toReal) Filter.atTop
      (nhds (μ {ω | ¬ free ω x ∧ ¬ free ω y}).toReal) := by
    rw [← hB_union]
    have h1 := tendsto_measure_iUnion_atTop (μ := μ) hB_mono
    exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp h1
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨K₀, hK₀⟩ := hlim (δ / 3) (by linarith)
  have hK0_bd : (μ {ω | ¬ free ω x ∧ ¬ free ω y}).toReal - (μ (Bset K₀)).toReal ≤ δ / 3 := by
    have h := hK₀ K₀ le_rfl; rw [Real.dist_eq, abs_lt] at h; linarith
  -- Pick `q` small so `2 * K₀ * q ≤ δ / 3`, then `L` large even, then `N` large with `6 ∣ N`:
  let q : ℝ := min (1 / 2) (δ / (6 * ((K₀ : ℝ) + 1)))
  have hq0 : 0 < q := lt_min (by norm_num) (by positivity)
  have hq1 : q < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h2K0q : 2 * (K₀ : ℝ) * q ≤ δ / 3 := by
    have hq_le : q ≤ δ / (6 * ((K₀ : ℝ) + 1)) := min_le_right _ _
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * ((K₀ : ℝ) + 1))).mp hq_le
    nlinarith [hq0]
  obtain ⟨L₀_ret, _, hRetL⟩ := hRet_fam hq0 hq1
  let R_init : ℕ := Finset.univ.sup (fun i : Fin d => max (x i).natAbs (y i).natAbs)
  have hx_init : x ∈ cubeZ (0 : Fin d → ℤ) R_init := by
    rw [mem_cubeZ_zero_iff]; intro i
    have hle : (x i).natAbs ≤ R_init :=
      (le_max_left _ _).trans (Finset.le_sup (f := fun j : Fin d => max (x j).natAbs (y j).natAbs) (Finset.mem_univ i))
    omega
  have hy_init : y ∈ cubeZ (0 : Fin d → ℤ) R_init := by
    rw [mem_cubeZ_zero_iff]; intro i
    have hle : (y i).natAbs ≤ R_init :=
      (le_max_right _ _).trans (Finset.le_sup (f := fun j : Fin d => max (x j).natAbs (y j).natAbs) (Finset.mem_univ i))
    omega
  obtain ⟨T_sub, R_sub, _, _, hBox⟩ :=
    exists_box_orbit_coupling hd hβ Ω μ bells hbells_ran hcount_m hcount_law π hπdef R_init K₀ (by linarith : 0 < δ / 3)
  let R_box : ℕ := R_init + K₀ * T_sub * R_sub
  let L_val : ℕ := 2 * (max (Nat.ceil L₀_ret) (R_box + 3))
  have hL_even : Even L_val := ⟨_, by dsimp only [L_val]; ring⟩
  have hL_pos : 0 < L_val := by dsimp only [L_val]; omega
  have : NeZero L_val := ⟨hL_pos.ne'⟩
  have hL_ret : L₀_ret ≤ (L_val : ℝ) := by
    have h1 : Nat.ceil L₀_ret ≤ L_val := by dsimp only [L_val]; omega
    exact (Nat.le_ceil L₀_ret).trans (by exact_mod_cast h1)
  have hRL_strict : 2 * (R_box + 2) < L_val := by dsimp only [L_val]; omega
  obtain ⟨N₀_ret, _, hRetN⟩ := hRetL hL_even hL_ret
  obtain ⟨N_coup, _, hBoxN⟩ := hBox hL_even hRL_strict
  let N_val : ℕ := 6 * (max 1 (max (Nat.ceil N₀_ret) (Nat.ceil N_coup)))
  have hN_pos : 0 < N_val := by dsimp only [N_val]; omega
  have hN6 : 6 ∣ N_val := ⟨_, rfl⟩
  have hN_ret : N₀_ret ≤ (N_val : ℝ) := by
    have h1 : Nat.ceil N₀_ret ≤ N_val := by dsimp only [N_val]; omega
    exact (Nat.le_ceil N₀_ret).trans (by exact_mod_cast h1)
  have hN_coup : N_coup ≤ (N_val : ℝ) := by
    have h1 : Nat.ceil N_coup ≤ N_val := by dsimp only [N_val]; omega
    exact (Nat.le_ceil N_coup).trans (by exact_mod_cast h1)
  obtain ⟨hdisc_all, G_pi, BadMeas, hGpi_zero, hBad_meas, hBad_prob, horb_agree⟩ := hBoxN hN_pos hN_coup
  let s₀ : Fin (numLayers d N_val) := ⟨0, numLayers_pos hd hN_pos⟩
  let T₀ : Finset (Tor d L_val) := {redT x, redT y}
  have hred_ne : redT (L := L_val) x ≠ redT (L := L_val) y := by
    intro h
    have hRL0 : 2 * R_init < L_val := by dsimp only [R_box] at hRL_strict; omega
    exact hxy (redT_inj_on_cubeZ hRL0 hx_init hy_init h)
  have hT₀_card : T₀.card = 2 := Finset.card_pair hred_ne
  have hRet_bd := hRetN hN_pos hN6 hN_ret T₀ (Finset.insert_nonempty _ _) (by omega)
  have hBlk_bd : cfgProb (L := L_val) (N := N_val) (hd := hd) β q
      (fun ω => T₀ ⊆ blockedEAt hL_even hd hN_pos s₀ ω) ≤ C₁ ^ 2 * β ^ (-(d : ℝ)) := by
    have h1 := cfgProb_blockedEAt_le_returnRate_pow hL_even hd hN_pos hβ hq0.le hq1.le T₀
      (Finset.insert_nonempty _ _)
    rw [hT₀_card] at h1
    have hr_nn := returnRate_nonneg hL_even hd hN_pos hβ hq0.le hq1.le s₀ T₀
    refine h1.trans ((pow_le_pow_left₀ hr_nn hRet_bd 2).trans_eq ?_)
    rw [mul_pow, ← Real.rpow_natCast (β ^ (-(d : ℝ) / 2)) 2, ← Real.rpow_mul hβ.le]
    congr 2; push_cast; ring
  have hedge_le : ∑ ωe : EdgeCfg d L_val N_val hd, edgeMass β ωe *
      (1 - q) ^ (cycleLen (edgeTorusPerm hL_even hd ωe) (redT x) +
        cycleLen (edgeTorusPerm hL_even hd ωe) (redT y)) ≤ C₁ ^ 2 * β ^ (-(d : ℝ)) :=
    (cfgProb_pair_blockedEAt_ge_edgeExp hL_even hd hN_pos hβ hq0.le hq1.le (redT x) (redT y)).trans hBlk_bd
  -- Compare `μ (Bset K₀)` against `f_edge ω = (1 - q)^(ℓ(x) + ℓ(y))`:
  let disc : Ω → EdgeCfg d L_val N_val hd := fun ω e =>
    decide (0 < ((bells (edgeOfSw e) ω).filter (fun u =>
      (roundOf e.1.1 : ℝ) * (β / (N_val : ℝ)) < u ∧
      u ≤ ((roundOf e.1.1 + 1 : ℕ) : ℝ) * (β / (N_val : ℝ)))).card)
  let f_edge : Ω → ℝ := fun ω =>
    (1 - q) ^ (cycleLen (edgeTorusPerm hL_even hd (disc ω)) (redT x) +
      cycleLen (edgeTorusPerm hL_even hd (disc ω)) (redT y))
  let cValE : EdgeCfg d L_val N_val hd → ℝ := fun ωe =>
    (1 - q) ^ (cycleLen (edgeTorusPerm hL_even hd ωe) (redT x) +
      cycleLen (edgeTorusPerm hL_even hd ωe) (redT y))
  have hf_sumE : f_edge = fun ω => ∑ ωe : EdgeCfg d L_val N_val hd,
      Set.indicator {ω' | disc ω' = ωe} (fun _ => cValE ωe) ω := by
    funext ω
    rw [Finset.sum_eq_single (disc ω) (fun ωe _ hne => Set.indicator_of_notMem (by simp [Ne.symm hne]) _)
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Set.indicator_of_mem (by simp)]
  have hf_pairE := integrable_and_integral_finset_sum μ Finset.univ
    (fun ωe ω => Set.indicator {ω' | disc ω' = ωe} (fun _ => cValE ωe) ω)
    (fun ωe _ => (integrable_const _).indicator (hdisc_all ωe).1)
  have hf_int : Integrable f_edge μ := hf_sumE.symm ▸ hf_pairE.1
  have hf_int_eq : ∫ ω, f_edge ω ∂μ =
      ∑ ωe : EdgeCfg d L_val N_val hd, edgeMass β ωe *
        (1 - q) ^ (cycleLen (edgeTorusPerm hL_even hd ωe) (redT x) +
          cycleLen (edgeTorusPerm hL_even hd ωe) (redT y)) := by
    rw [hf_sumE, hf_pairE.2]
    apply Finset.sum_congr rfl; intro ωe _
    rw [integral_indicator_const _ (hdisc_all ωe).1, smul_eq_mul, Measure.real, (hdisc_all ωe).2]
  have hpt : ∀ ω ∈ G_pi,
      Set.indicator (Bset K₀) (fun _ => (1 : ℝ)) ω ≤
        f_edge ω + Set.indicator BadMeas (fun _ => (1 : ℝ)) ω + 2 * (K₀ : ℝ) * q := by
    intro ω hωpi
    have hf_nn : 0 ≤ f_edge ω := pow_nonneg (by linarith) _
    have hq_nn : 0 ≤ 2 * (K₀ : ℝ) * q := by positivity
    by_cases hbad : ω ∈ BadMeas
    · rw [Set.indicator_of_mem hbad]
      have h1 : Set.indicator (Bset K₀) (fun _ => (1 : ℝ)) ω ≤ 1 := by
        unfold Set.indicator; split_ifs <;> norm_num
      linarith only [h1, hf_nn, hq_nn]
    · rw [Set.indicator_of_notMem hbad, add_zero]
      by_cases hB : ω ∈ Bset K₀
      · rw [Set.indicator_of_mem hB]
        obtain ⟨⟨kx, hkx1, hkxK, hkx_eq⟩, ⟨ky, hky1, hkyK, hky_eq⟩⟩ := hB
        set σ := edgeTorusPerm hL_even hd (disc ω)
        have hℓx : cycleLen σ (redT x) ≤ K₀ := by
          have hag : redT (L := L_val) (orbit ω kx x) = ((σ : Tor d L_val → Tor d L_val)^[kx]) (redT x) :=
            (horb_agree ω hωpi hbad x hx_init kx hkxK).2.1
          rw [hkx_eq] at hag
          exact ((cycleLen_spec σ (redT x)).2.2.2 kx hkx1 hag.symm).trans hkxK
        have hℓy : cycleLen σ (redT y) ≤ K₀ := by
          have hag : redT (L := L_val) (orbit ω ky y) = ((σ : Tor d L_val → Tor d L_val)^[ky]) (redT y) :=
            (horb_agree ω hωpi hbad y hy_init ky hkyK).2.1
          rw [hky_eq] at hag
          exact ((cycleLen_spec σ (redT y)).2.2.2 ky hky1 hag.symm).trans hkyK
        have hpow : (1 - q) ^ (2 * K₀) ≤ f_edge ω := by
          have hsum_ℓ : cycleLen σ (redT x) + cycleLen σ (redT y) ≤ 2 * K₀ := by omega
          exact pow_le_pow_of_le_one (by linarith) (by linarith) hsum_ℓ
        have hbern : 1 - (1 - q) ^ (2 * K₀) ≤ ((2 * K₀ : ℕ) : ℝ) * q := by
          clear * - hq0 hq1
          induction (2 * K₀) with
          | zero => simp
          | succ m ih =>
            push_cast
            have hpm : (1 - q) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
            rw [pow_succ]; nlinarith
        have hcast : ((2 * K₀ : ℕ) : ℝ) * q = 2 * (K₀ : ℝ) * q := by push_cast; ring
        linarith only [hpow, hbern, hcast]
      · rw [Set.indicator_of_notMem hB]; linarith only [hf_nn, hq_nn]
  have hae : ∀ᵐ ω ∂μ, Set.indicator (Bset K₀) (fun _ => (1 : ℝ)) ω ≤
      f_edge ω + Set.indicator BadMeas (fun _ => (1 : ℝ)) ω + 2 * (K₀ : ℝ) * q := by
    have hmem : ∀ᵐ ω ∂μ, ω ∈ G_pi := by rwa [ae_iff]
    filter_upwards [hmem] with ω hω using hpt ω hω
  have hint_le : ∫ ω, Set.indicator (Bset K₀) (fun _ => (1 : ℝ)) ω ∂μ ≤
      ∫ ω, (f_edge ω + Set.indicator BadMeas (fun _ => (1 : ℝ)) ω + 2 * (K₀ : ℝ) * q) ∂μ :=
    integral_mono_ae ((integrable_const _).indicator (hB_meas K₀))
      ((hf_int.add ((integrable_const _).indicator hBad_meas)).add (integrable_const _)) hae
  have hRHS_val : ∫ ω, (f_edge ω + Set.indicator BadMeas (fun _ => (1 : ℝ)) ω + 2 * (K₀ : ℝ) * q) ∂μ =
      (∫ ω, f_edge ω ∂μ) + (μ BadMeas).toReal + 2 * (K₀ : ℝ) * q := by
    have h12 : Integrable (fun ω => f_edge ω + Set.indicator BadMeas (fun _ => (1 : ℝ)) ω) μ :=
      hf_int.add ((integrable_const _).indicator hBad_meas)
    have h1 := integral_add h12 (integrable_const (2 * (K₀ : ℝ) * q))
    have h2 := integral_add hf_int ((integrable_const (1 : ℝ)).indicator hBad_meas)
    change ∫ ω, ((f_edge ω + Set.indicator BadMeas (fun _ => (1 : ℝ)) ω) + 2 * (K₀ : ℝ) * q) ∂μ = _
    rw [h1, h2, integral_indicator_const _ hBad_meas, integral_const,
      smul_eq_mul, smul_eq_mul, mul_one, Measure.real, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  rw [integral_indicator_const _ (hB_meas K₀), smul_eq_mul, mul_one, Measure.real, hRHS_val, hf_int_eq] at hint_le
  linarith only [hK0_bd, hint_le, hedge_le, hBad_prob, h2K0q]

/-! ## Section 4: Exact Set-Decomposition Identities & Shifted Single-Point Coupling -/

/-- Exact set-decomposition identity for `sep x y` when `x ≠ y`:
`sep x y = 1 - P(¬free x) - P(¬free y) - same x y - same y x + P(¬free x ∧ ¬free y)`. -/
theorem sep_eq_decomp {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ))
    (hπm : ∀ t x, Measurable (fun ω => π t ω x))
    (β : ℝ) {x y : Fin d → ℤ} (hxy : x ≠ y) :
    let orbit := fun ω k z => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k z
    let free := fun ω z => ∀ k : ℕ, 0 < k → orbit ω k z ≠ z
    let same := fun u v => (μ {ω | free ω u ∧ ∃ n : ℕ, 0 < n ∧ orbit ω n u = v}).toReal
    let sep := (μ {ω | free ω x ∧ free ω y ∧ ∀ n k : ℕ, orbit ω n x ≠ orbit ω k y}).toReal
    sep = 1 - (μ {ω | ¬ free ω x}).toReal - (μ {ω | ¬ free ω y}).toReal -
      same x y - same y x + (μ {ω | ¬ free ω x ∧ ¬ free ω y}).toReal := by
  intro orbit free same sep
  have hfree_m : ∀ z : Fin d → ℤ, MeasurableSet {ω | free ω z} := by
    intro z
    have heq : {ω | free ω z} = ⋂ k : ℕ, ((fun ω => orbit ω (k + 1) z) ⁻¹' {z})ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, free, Set.mem_iInter, Set.mem_compl_iff,
        Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h k; exact h (k + 1) (by omega)
      · intro h k hk; rw [show k = (k - 1) + 1 by omega]; exact h (k - 1)
    rw [heq]; exact MeasurableSet.iInter (fun k => (measurable_orbit_at π hπm β (k + 1) z (MeasurableSet.singleton z)).compl)
  have hsame_m : ∀ u v : Fin d → ℤ, MeasurableSet {ω | free ω u ∧ ∃ n : ℕ, 0 < n ∧ orbit ω n u = v} := by
    intro u v
    have heq : {ω | free ω u ∧ ∃ n : ℕ, 0 < n ∧ orbit ω n u = v} =
        {ω | free ω u} ∩ ⋃ k : ℕ, (fun ω => orbit ω (k + 1) u) ⁻¹' {v} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hf, n, hn, heq⟩; exact ⟨hf, n - 1, by rwa [show n - 1 + 1 = n by omega]⟩
      · rintro ⟨hf, k, heq⟩; exact ⟨hf, k + 1, by omega, heq⟩
    rw [heq]; exact (hfree_m u).inter (MeasurableSet.iUnion (fun k => measurable_orbit_at π hπm β (k + 1) u (MeasurableSet.singleton v)))
  have hsep_m : MeasurableSet {ω | free ω x ∧ free ω y ∧ ∀ n k : ℕ, orbit ω n x ≠ orbit ω k y} := by
    have heq : {ω | free ω x ∧ free ω y ∧ ∀ n k : ℕ, orbit ω n x ≠ orbit ω k y} =
        {ω | free ω x} ∩ {ω | free ω y} ∩
          ⋂ n : ℕ, ⋂ k : ℕ, (⋃ z : Fin d → ℤ, ((fun ω => orbit ω n x) ⁻¹' {z} ∩ (fun ω => orbit ω k y) ⁻¹' {z}))ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
        Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩; refine ⟨⟨h1, h2⟩, fun n k => ?_⟩
        rintro ⟨z, hz1, hz2⟩; exact h3 n k (hz1.trans hz2.symm)
      · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨h1, h2, fun n k heq => h3 n k ⟨orbit ω n x, rfl, heq.symm⟩⟩
    rw [heq]
    exact ((hfree_m x).inter (hfree_m y)).inter (MeasurableSet.iInter (fun n => MeasurableSet.iInter (fun k =>
      (MeasurableSet.iUnion (fun z => (measurable_orbit_at π hπm β n x (MeasurableSet.singleton z)).inter
        (measurable_orbit_at π hπm β k y (MeasurableSet.singleton z)))).compl)))
  -- Key bijection facts:
  -- 1. `E_sep`, `E_same_xy`, `E_same_yx` are pairwise disjoint and their union is `{free x ∧ free y}`!
  let E_sep := {ω | free ω x ∧ free ω y ∧ ∀ n k : ℕ, orbit ω n x ≠ orbit ω k y}
  let E_xy := {ω | free ω x ∧ ∃ n : ℕ, 0 < n ∧ orbit ω n x = y}
  let E_yx := {ω | free ω y ∧ ∃ n : ℕ, 0 < n ∧ orbit ω n y = x}
  have hxy_sub_fy : ∀ ω ∈ E_xy, free ω y := by
    rintro ω ⟨hfx, n, _, hnx⟩ k hk hky
    have h1 : orbit ω (n + k) x = orbit ω n x := by
      have : orbit ω (n + k) x = orbit ω k (orbit ω n x) := by
        dsimp only [orbit]; rw [add_comm, Function.iterate_add_apply]
      rw [this, hnx, hky]
    have h2 : orbit ω k x = x := (π β ω).injective.iterate n (by
      dsimp only [orbit] at h1 ⊢; rwa [← Function.iterate_add_apply])
    exact hfx k hk h2
  have hyx_sub_fx : ∀ ω ∈ E_yx, free ω x := by
    rintro ω ⟨hfy, n, _, hny⟩ k hk hkx
    have h1 : orbit ω (n + k) y = orbit ω n y := by
      have : orbit ω (n + k) y = orbit ω k (orbit ω n y) := by
        dsimp only [orbit]; rw [add_comm, Function.iterate_add_apply]
      rw [this, hny, hkx]
    have h2 : orbit ω k y = y := (π β ω).injective.iterate n (by
      dsimp only [orbit] at h1 ⊢; rwa [← Function.iterate_add_apply])
    exact hfy k hk h2
  have hdisj_sep_xy : Disjoint E_sep E_xy := by
    rw [Set.disjoint_left]; rintro ω ⟨_, _, hdisj⟩ ⟨_, n, _, hnx⟩
    exact hdisj n 0 hnx
  have hdisj_sep_yx : Disjoint E_sep E_yx := by
    rw [Set.disjoint_left]; rintro ω ⟨_, _, hdisj⟩ ⟨_, n, _, hny⟩
    exact hdisj 0 n hny.symm
  have hdisj_xy_yx : Disjoint E_xy E_yx := by
    rw [Set.disjoint_left]; rintro ω ⟨hfx, n, hn, hnx⟩ ⟨_, m, hm, hmy⟩
    have h1 : orbit ω (m + n) x = x := by
      dsimp only [orbit] at hnx hmy ⊢; rw [Function.iterate_add_apply, hnx, hmy]
    exact hfx (m + n) (by omega) h1
  have hunion_free : E_sep ∪ E_xy ∪ E_yx = {ω | free ω x ∧ free ω y} := by
    ext ω; constructor
    · rintro ((h | h) | h)
      · exact ⟨h.1, h.2.1⟩
      · exact ⟨h.1, hxy_sub_fy ω h⟩
      · exact ⟨hyx_sub_fx ω h, h.1⟩
    · rintro ⟨hfx, hfy⟩
      by_cases hall : ∀ n k : ℕ, orbit ω n x ≠ orbit ω k y
      · exact Or.inl (Or.inl ⟨hfx, hfy, hall⟩)
      · push Not at hall; obtain ⟨n, k, hnk⟩ := hall
        rcases lt_trichotomy n k with hlt | rfl | hgt
        · right; refine ⟨hfy, k - n, by omega, (π β ω).injective.iterate n ?_⟩
          dsimp only [orbit] at hnk ⊢
          rw [← Function.iterate_add_apply, show n + (k - n) = k by omega]; exact hnk.symm
        · exfalso; exact hxy ((π β ω).injective.iterate n hnk)
        · left; right; refine ⟨hfx, n - k, by omega, (π β ω).injective.iterate k ?_⟩
          dsimp only [orbit] at hnk ⊢
          rw [← Function.iterate_add_apply, show k + (n - k) = n by omega]; exact hnk
  have hmeas_free : (μ {ω | free ω x ∧ free ω y}).toReal = sep + same x y + same y x := by
    rw [← hunion_free, measure_union (Disjoint.union_left hdisj_sep_yx hdisj_xy_yx) (hsame_m y x),
      measure_union hdisj_sep_xy (hsame_m x y),
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) (measure_ne_top μ _),
      ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
  -- Inclusion-exclusion for `{free x ∧ free y} = ({¬free x} ∪ {¬free y})ᶜ`:
  have hcompl_eq : ({ω | ¬ free ω x} ∪ {ω | ¬ free ω y})ᶜ = {ω | free ω x ∧ free ω y} := by
    ext ω; simp
  have hcompl_sum : (μ ({ω | ¬ free ω x} ∪ {ω | ¬ free ω y})).toReal +
      (μ {ω | free ω x ∧ free ω y}).toReal = 1 := by
    have hm1 : MeasurableSet ({ω | ¬ free ω x} ∪ {ω | ¬ free ω y}) :=
      (hfree_m x).compl.union (hfree_m y).compl
    have hu := measure_add_measure_compl hm1 (μ := μ)
    rw [hcompl_eq, measure_univ] at hu
    rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), hu, ENNReal.toReal_one]
  have hie : (μ ({ω | ¬ free ω x} ∪ {ω | ¬ free ω y})).toReal +
      (μ {ω | ¬ free ω x ∧ ¬ free ω y}).toReal =
      (μ {ω | ¬ free ω x}).toReal + (μ {ω | ¬ free ω y}).toReal := by
    have h1 := measure_union_add_inter (μ := μ) {ω | ¬ free ω x} ((hfree_m y).compl)
    have h2 : {ω | ¬ free ω x} ∩ {ω | ¬ free ω y} = {ω | ¬ free ω x ∧ ¬ free ω y} := rfl
    change μ ({ω | ¬ free ω x} ∪ {ω | ¬ free ω y}) + μ ({ω | ¬ free ω x} ∩ {ω | ¬ free ω y}) =
      μ {ω | ¬ free ω x} + μ {ω | ¬ free ω y} at h1
    rw [h2] at h1
    rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
      ← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), h1]
  linarith only [hmeas_free, hcompl_sum, hie]

/-- Difference between `hitPairEvent π β x y` and `same x y` is bounded by `P(¬free x ∧ ¬free y)`. -/
theorem hit_sub_same_le_both {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ))
    (hπm : ∀ t x, Measurable (fun ω => π t ω x))
    (β : ℝ) {x y : Fin d → ℤ} :
    let orbit := fun ω k z => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k z
    let free := fun ω z => ∀ k : ℕ, 0 < k → orbit ω k z ≠ z
    let same := (μ {ω | free ω x ∧ ∃ n : ℕ, 0 < n ∧ orbit ω n x = y}).toReal
    let hit := (μ {ω | hitPairEvent π β x y ω}).toReal
    0 ≤ hit - same ∧ hit - same ≤ (μ {ω | ¬ free ω x ∧ ¬ free ω y}).toReal := by
  intro orbit free same hit
  let E_same := {ω | free ω x ∧ ∃ n : ℕ, 0 < n ∧ orbit ω n x = y}
  let E_hit := {ω | hitPairEvent π β x y ω}
  let E_both := {ω | ¬ free ω x ∧ ¬ free ω y}
  have hsame_sub : E_same ⊆ E_hit := by
    rintro ω ⟨hfx, n, hn, hny⟩
    have hex : ∃ k : ℕ, 0 < k ∧ orbit ω k x = y := ⟨n, hn, hny⟩
    let k₀ := Nat.find hex
    have hk₀ := Nat.find_spec hex
    refine ⟨k₀, hk₀.1, hk₀.2, fun m hm1 hm2 => ⟨hfx m hm1, ?_⟩⟩
    intro hmy; exact Nat.find_min hex hm2 ⟨hm1, hmy⟩
  have hdiff_sub : E_hit \ E_same ⊆ E_both := by
    rintro ω ⟨⟨k, hk0, hky, _⟩, hnot_same⟩
    have hnot_fx : ¬ free ω x := fun hfx => hnot_same ⟨hfx, k, hk0, hky⟩
    refine ⟨hnot_fx, ?_⟩
    intro hfy; apply hnot_fx
    intro m hm hmx
    have h1 : orbit ω (m + k) x = orbit ω k x := by
      dsimp only [orbit] at hmx ⊢; rw [add_comm, Function.iterate_add_apply, hmx]
    have h2 : orbit ω m y = y := by
      rw [← hky]; dsimp only [orbit] at h1 ⊢
      rwa [Function.iterate_add_apply] at h1
    exact hfy m hm h2
  have hsame_meas : MeasurableSet E_same := by
    have hfree_m : MeasurableSet {ω | free ω x} := by
      have heq : {ω | free ω x} = ⋂ k : ℕ, ((fun ω => orbit ω (k + 1) x) ⁻¹' {x})ᶜ := by
        ext ω; simp only [Set.mem_ofPred_eq, free, Set.mem_iInter, Set.mem_compl_iff,
          Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro h k; exact h (k + 1) (by omega)
        · intro h k hk; rw [show k = (k - 1) + 1 by omega]; exact h (k - 1)
      rw [heq]; exact MeasurableSet.iInter (fun k => (measurable_orbit_at π hπm β (k + 1) x (MeasurableSet.singleton x)).compl)
    have heq : E_same = {ω | free ω x} ∩ ⋃ k : ℕ, (fun ω => orbit ω (k + 1) x) ⁻¹' {y} := by
      ext ω; simp only [E_same, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hf, n, hn, heq⟩; exact ⟨hf, n - 1, by rwa [show n - 1 + 1 = n by omega]⟩
      · rintro ⟨hf, k, heq⟩; exact ⟨hf, k + 1, by omega, heq⟩
    rw [heq]; exact hfree_m.inter (MeasurableSet.iUnion (fun k => measurable_orbit_at π hπm β (k + 1) x (MeasurableSet.singleton y)))
  have hsplit : E_hit = E_same ∪ (E_hit \ E_same) := (Set.union_sdiff_cancel hsame_sub).symm
  have hadd : (μ E_same).toReal + (μ (E_hit \ E_same)).toReal = (μ E_hit).toReal := by
    have hdisj : Disjoint E_same (E_hit \ E_same) := disjoint_sdiff_self_right
    have hmeas_union : μ E_hit = μ E_same + μ (E_hit \ E_same) := by
      conv_lhs => rw [hsplit]
      rw [measure_union' hdisj hsame_meas]
    rw [hmeas_union, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
  have hle_both : (μ (E_hit \ E_same)).toReal ≤ (μ E_both).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hdiff_sub)
  constructor <;> linarith only [hadd, hle_both, ENNReal.toReal_nonneg (a := μ (E_hit \ E_same))]

/-- Translation-shifted single-point clock coupling for ANY site `x : Fin d → ℤ`. -/
theorem exists_shifted_clock_coupling_params {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (bells : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ)
    (hbells_ran : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hcount_m : ∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card))
    (hcount_law : ∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ))
    (hπm : ∀ t z, Measurable (fun ω => π t ω z))
    (hπdef : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      μ {ω | ¬ (∀ u v, π t ω u = v ↔
        (∃ a : ℝ, a ≤ t ∧
          Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
            p.1 < r.1 ∧
            (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
            ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) (0, u) (a, v) ∧
          ∀ e, touchesZ e v → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0)
    (x : Fin d → ℤ) {δ q_max : ℝ} (hδ : 0 < δ) (hq_max0 : 0 < q_max) (hq_max1 : q_max < 1) :
    let orbit := fun ω k (z : Fin d → ℤ) => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k z
    let free := fun ω (z : Fin d → ℤ) => ∀ k : ℕ, 0 < k → orbit ω k z ≠ z
    ∃ (q L_coup : ℝ), 0 < q ∧ q ≤ q_max ∧ 100 ≤ L_coup ∧
      ∀ {L : ℕ} [NeZero L] (hL : Even L), L_coup ≤ (L : ℝ) →
        ∃ N_coup : ℝ, 1 ≤ N_coup ∧
          ∀ {N : ℕ} (hN : 0 < N), N_coup ≤ (N : ℝ) →
            |returnRate (L := L) (N := N) hL hd hN β q ⟨0, numLayers_pos hd hN⟩ {0} -
              (1 - (μ {ω | free ω x}).toReal)| ≤ δ := by
  intro orbit free
  let bellsS : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ := fun e ω => bells (e.1 + x, e.2) ω
  let πS : ℝ → Ω → Equiv.Perm (Fin d → ℤ) := fun t ω =>
    (Equiv.addRight x).trans ((π t ω).trans (Equiv.addRight (-x)))
  have htip_shift : ∀ e : (Fin d → ℤ) × Fin d, tipZ (e.1 + x, e.2) = tipZ e + x := by
    intro e; ext i; simp only [tipZ, Pi.add_apply]; split_ifs <;> ring
  have htouch_shift : ∀ e z, touchesZ e z ↔ touchesZ (e.1 + x, e.2) (z + x) := by
    intro e z; simp only [touchesZ, htip_shift]
    constructor
    · rintro (h | h)
      · left; rw [h]
      · right; rw [h]
    · rintro (h | h)
      · left; exact add_right_cancel h
      · right; exact add_right_cancel h
  have hbellsS_ran : ∀ e ω, ∀ u ∈ bellsS e ω, 0 < u ∧ u ≤ β := fun e ω u hu => hbells_ran _ ω u hu
  have hcountS_m : ∀ e s t, Measurable (fun ω => ((bellsS e ω).filter (fun u => s < u ∧ u ≤ t)).card) :=
    fun e s t => hcount_m _ s t
  have hcountS_law : ∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bellsS (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)) := by
    intro n edge a b k hab hdisj
    exact hcount_law n (fun i => ((edge i).1 + x, (edge i).2)) a b k hab (fun i j hij heq => by
      have ⟨h1, h2⟩ := Prod.mk.inj heq
      exact hdisj i j hij (Prod.ext (add_right_cancel h1) h2))
  have hπSm : ∀ t z, Measurable (fun ω => πS t ω z) := by
    intro t z
    have heq : (fun ω => πS t ω z) = (fun w => w + (-x)) ∘ (fun ω => π t ω (z + x)) := rfl
    rw [heq]; exact measurable_of_countable _ |>.comp (hπm t (z + x))
  have hπSdef : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      μ {ω | ¬ (∀ u v, πS t ω u = v ↔
        (∃ a : ℝ, a ≤ t ∧
          Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
            p.1 < r.1 ∧
            (∀ e, touchesZ e p.2 → ∀ u ∈ bellsS e ω, p.1 < u → u < r.1 → False) ∧
            ∃ e, r.1 ∈ bellsS e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) (0, u) (a, v) ∧
          ∀ e, touchesZ e v → ∀ u ∈ bellsS e ω, u ≤ t → u ≤ a))} = 0 := by
    intro t ht0 htβ
    refine measure_mono_null (fun ω hnot => ?_) (hπdef t ht0 htβ)
    intro hgood; apply hnot; intro u v
    have hstep_iff : ∀ p r : ℝ × (Fin d → ℤ),
        (p.1 < r.1 ∧
          (∀ e, touchesZ e p.2 → ∀ u ∈ bellsS e ω, p.1 < u → u < r.1 → False) ∧
          ∃ e, r.1 ∈ bellsS e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) ↔
        ((p.1, p.2 + x).1 < (r.1, r.2 + x).1 ∧
          (∀ e, touchesZ e (p.1, p.2 + x).2 → ∀ u ∈ bells e ω, (p.1, p.2 + x).1 < u → u < (r.1, r.2 + x).1 → False) ∧
          ∃ e, (r.1, r.2 + x).1 ∈ bells e ω ∧ (((p.1, p.2 + x).2 = e.1 ∧ (r.1, r.2 + x).2 = tipZ e) ∨
            ((p.1, p.2 + x).2 = tipZ e ∧ (r.1, r.2 + x).2 = e.1))) := by
      intro p r; constructor
      · rintro ⟨h1, h2, e, he1, he2⟩
        refine ⟨h1, fun e' hte' w hw hlt1 hlt2 => ?_, (e.1 + x, e.2), he1, ?_⟩
        · have hte0 : touchesZ (e'.1 - x, e'.2) p.2 := (htouch_shift (e'.1 - x, e'.2) p.2).mpr (by simpa using hte')
          exact h2 (e'.1 - x, e'.2) hte0 w (by simpa [bellsS] using hw) hlt1 hlt2
        · rcases he2 with ⟨hp, hr⟩ | ⟨hp, hr⟩
          · left; exact ⟨by simp [hp], by simp [hr, htip_shift]⟩
          · right; exact ⟨by simp [hp, htip_shift], by simp [hr]⟩
      · rintro ⟨h1, h2, e, he1, he2⟩
        refine ⟨h1, fun e' hte' w hw hlt1 hlt2 => h2 (e'.1 + x, e'.2) ((htouch_shift e' p.2).mp hte') w hw hlt1 hlt2,
          (e.1 - x, e.2), by simpa [bellsS] using he1, ?_⟩
        have htip_sub : tipZ (e.1 - x, e.2) + x = tipZ e := by
          rw [← htip_shift]; simp
        rcases he2 with ⟨hp, hr⟩ | ⟨hp, hr⟩
        · left; exact ⟨by rw [← hp]; simp, add_right_cancel (by rw [htip_sub, ← hr])⟩
        · right; exact ⟨add_right_cancel (by rw [htip_sub, ← hp]), by rw [← hr]; simp⟩
    have hrt_iff : ∀ a : ℝ,
        Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
          p.1 < r.1 ∧
          (∀ e, touchesZ e p.2 → ∀ u ∈ bellsS e ω, p.1 < u → u < r.1 → False) ∧
          ∃ e, r.1 ∈ bellsS e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) (0, u) (a, v) ↔
        Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
          p.1 < r.1 ∧
          (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
          ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) (0, u + x) (a, v + x) := by
      intro a; constructor
      · intro h
        have aux : ∀ p q : ℝ × (Fin d → ℤ),
            Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
              p.1 < r.1 ∧
              (∀ e, touchesZ e p.2 → ∀ u ∈ bellsS e ω, p.1 < u → u < r.1 → False) ∧
              ∃ e, r.1 ∈ bellsS e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) p q →
            Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
              p.1 < r.1 ∧
              (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
              ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1)))
              (p.1, p.2 + x) (q.1, q.2 + x) := by
          intro p q hpq; induction hpq with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih => exact ih.tail ((hstep_iff _ _).mp hstep)
        exact aux (0, u) (a, v) h
      · intro h
        have aux : ∀ p q : ℝ × (Fin d → ℤ),
            Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
              p.1 < r.1 ∧
              (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
              ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) p q →
            Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
              p.1 < r.1 ∧
              (∀ e, touchesZ e p.2 → ∀ u ∈ bellsS e ω, p.1 < u → u < r.1 → False) ∧
              ∃ e, r.1 ∈ bellsS e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1)))
              (p.1, p.2 - x) (q.1, q.2 - x) := by
          intro p q hpq; induction hpq with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih =>
            refine ih.tail ((hstep_iff _ _).mpr ?_); simpa using hstep
        simpa using aux (0, u + x) (a, v + x) h
    have hπ_iff : πS t ω u = v ↔ π t ω (u + x) = v + x := by
      change π t ω (u + x) + (-x) = v ↔ π t ω (u + x) = v + x
      rw [← sub_eq_add_neg, sub_eq_iff_eq_add]
    rw [hπ_iff, hgood (u + x) (v + x)]
    refine exists_congr (fun a => and_congr_right (fun _ => and_congr (hrt_iff a).symm ?_))
    constructor
    · intro h e hte w hw hwt
      exact h (e.1 + x, e.2) ((htouch_shift e v).mp hte) w hw hwt
    · intro h e hte w hw hwt
      have hte0 : touchesZ (e.1 - x, e.2) v := (htouch_shift (e.1 - x, e.2) v).mpr (by simpa using hte)
      exact h (e.1 - x, e.2) hte0 w (by simpa [bellsS] using hw) hwt
  have horb_shift : ∀ ω k, Nat.iterate (πS β ω : (Fin d → ℤ) → (Fin d → ℤ)) k 0 + x = orbit ω k x := by
    intro ω k; induction k with
    | zero => simp [orbit]
    | succ k ih =>
      rw [Function.iterate_succ_apply', show orbit ω (k + 1) x = π β ω (orbit ω k x) from Function.iterate_succ_apply' _ k x, ← ih]
      change π β ω (Nat.iterate (πS β ω : (Fin d → ℤ) → (Fin d → ℤ)) k 0 + x) + (-x) + x = _
      rw [neg_add_cancel_right]
  have hfree_eq : {ω | ∀ k : ℕ, 0 < k → Nat.iterate (πS β ω : (Fin d → ℤ) → (Fin d → ℤ)) k 0 ≠ 0} =
      {ω | free ω x} := by
    ext ω; simp only [Set.mem_ofPred_eq, free]
    refine forall₂_congr (fun k _ => ?_)
    have h := horb_shift ω k
    constructor
    · intro hne heq; apply hne; apply add_right_cancel (b := x); rw [h, heq, zero_add]
    · intro hne heq; apply hne; rw [← h, heq, zero_add]
  have hres := exists_clock_coupling_params hd hβ Ω μ bellsS hbellsS_ran hcountS_m hcountS_law
    πS hπSm hπSdef hδ hq_max0 hq_max1
  simpa only [hfree_eq] using hres

end
end TothOCW
