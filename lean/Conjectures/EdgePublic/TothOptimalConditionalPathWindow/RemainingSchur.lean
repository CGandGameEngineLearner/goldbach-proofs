import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingSwitches
import Conjectures.EdgePublic.TothExteriorMinorsAndNextPinKernel
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.DiscreteHeat
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingOperator

namespace TothOCW

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section


namespace GoodTraj

variable {d L N j : ℕ} [NeZero L] {hL : Even L} {hd : 0 < d} {hN : 0 < N}
variable {x y : Tor d L} {M' K_jump : ℕ}

/-! ## Section 2: Unified Exposure Schur Complement Identity `(6)` -/

set_option maxHeartbeats 700000 in
/-- Wrapper around `TothExteriorMinorsAndNextPinKernel` aligning `Decidable` instances. -/
private lemma rem_schur_clean {p q m : ℕ}
    (fixed : Fin m → Equiv.Perm (Fin p ⊕ Fin q))
    (last : Equiv.Perm (Fin p ⊕ Fin q))
    (a b : Fin m → Fin p ⊕ Fin q) (prob : Fin m → ℝ)
    (hab : ∀ j, a j ≠ b j) (hprob : ∀ j, 0 ≤ prob j ∧ prob j ≤ 1)
    (net : (Fin m → Bool) → Equiv.Perm (Fin p ⊕ Fin q))
    (mass : (Fin m → Bool) → ℝ)
    (good : (Fin m → Bool) → Prop)
    (hnet : ∀ ω, net ω = ((List.finRange m).map
      (fun j => fixed j * (if ω j then Equiv.swap (a j) (b j) else 1))).prod * last)
    (hmass : ∀ ω, mass ω = ∏ j, if ω j then prob j else 1 - prob j)
    (hgood : ∀ ω, good ω ↔ ∀ v : Fin p ⊕ Fin q, ∃ k ∈ Finset.range (p + q + 1),
      ∃ i : Fin p, ((net ω : _ → _)^[k]) v = Sum.inl i)
    (M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)
    (hM : ∀ i j, M i j = ∑ ω, mass ω * (if net ω j = i then 1 else 0))
    (Z : ℝ) (hZ : Z = ∑ ω, if good ω then mass ω else 0) (hZpos : 0 < Z) :
    let A : Matrix (Fin p) (Fin p) ℝ := fun i j => M (Sum.inl i) (Sum.inl j)
    let B : Matrix (Fin p) (Fin q) ℝ := fun i j => M (Sum.inl i) (Sum.inr j)
    let C : Matrix (Fin q) (Fin p) ℝ := fun i j => M (Sum.inr i) (Sum.inl j)
    let Q : Matrix (Fin q) (Fin q) ℝ := fun i j => M (Sum.inr i) (Sum.inr j)
    let H := A + B * (1 - Q)⁻¹ * C
    0 < Matrix.det (1 - Q) ∧
    ∀ iy ix : Fin p,
      Z * H iy ix = ∑ ω, if good ω then mass ω *
        (if ((net ω : _ → _)^[
          ((List.range (p + q + 1)).filter (fun k => decide (0 < k ∧ ∃ i : Fin p,
            ((net ω : _ → _)^[k]) (Sum.inl ix) = Sum.inl i))).headD (p + q)])
          (Sum.inl ix) = Sum.inl iy then 1 else 0) else 0 := by
  intro A B C Q H
  obtain ⟨_, _, hSchur⟩ := Conjectures.EdgePublic.TothExteriorMinorsAndNextPinKernel
    p q m fixed last a b prob hab hprob
  set net0 : (Fin m → Bool) → Equiv.Perm (Fin p ⊕ Fin q) := fun ω =>
    ((List.finRange m).map (fun j => fixed j * (if ω j then Equiv.swap (a j) (b j) else 1))).prod * last
  set mass0 : (Fin m → Bool) → ℝ := fun ω => ∏ j, if ω j then prob j else 1 - prob j
  set good0 : (Fin m → Bool) → Prop := fun ω => ∀ v : Fin p ⊕ Fin q,
    ∃ k ∈ Finset.range (p + q + 1), ∃ i : Fin p, ((fun z => net0 ω z)^[k]) v = Sum.inl i
  set Z0 : ℝ := ∑ ω : Fin m → Bool, if good0 ω then mass0 ω else 0
  set M0 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
    ∑ ω : Fin m → Bool, mass0 ω • (fun i j => if net0 ω j = i then (1 : ℝ) else 0)
  have hmat_sum_apply : ∀ (α ι : Type) [Fintype α] (c : α → ℝ) (F : α → Matrix ι ι ℝ) (i j : ι),
      (∑ a, c a • F a) i j = ∑ a, c a * F a i j := by
    intro α ι _ c F i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hZ0_eq : Z = Z0 := by
    rw [hZ]
    apply Finset.sum_congr rfl
    intro ω _
    refine ite_eq_ite_of_iff ((hgood ω).trans (by
      have hfn : (net ω : _ → _) = (fun z => net0 ω z) := funext fun z => by simp [net0, hnet ω]
      simp only [good0, hfn]))
      (fun _ => hmass ω) (fun _ => rfl)
  have hM0_eq : M = M0 := by
    ext i j
    rw [hM i j]
    have hm_ev := hmat_sum_apply (Fin m → Bool) (Fin p ⊕ Fin q) mass0
      (fun ω : Fin m → Bool => ((fun a b => if net0 ω b = a then (1 : ℝ) else 0) : Matrix _ _ ℝ)) i j
    rw [show M0 i j = _ from hm_ev]
    apply Finset.sum_congr rfl
    intro ω _
    rw [hmass ω]
    congr 1
    exact ite_eq_ite_of_iff (by rw [hnet ω]) (fun _ => rfl) (fun _ => rfl)
  have hZ0_pos : 0 < Z0 := hZ0_eq ▸ hZpos
  obtain ⟨_, hdet0, _, _, hSH0, _⟩ := hSchur hZ0_pos
  let A0 : Matrix (Fin p) (Fin p) ℝ := fun i j => M0 (Sum.inl i) (Sum.inl j)
  let B0 : Matrix (Fin p) (Fin q) ℝ := fun i j => M0 (Sum.inl i) (Sum.inr j)
  let C0 : Matrix (Fin q) (Fin p) ℝ := fun i j => M0 (Sum.inr i) (Sum.inl j)
  let Q0 : Matrix (Fin q) (Fin q) ℝ := fun i j => M0 (Sum.inr i) (Sum.inr j)
  have hQ0_eq : Q = Q0 := by
    ext i j; exact congrFun (congrFun hM0_eq (Sum.inr i)) (Sum.inr j)
  have hH0_eq : H = A0 + B0 * (1 - Q0)⁻¹ * C0 := by
    dsimp only [H, A, B, C, Q, A0, B0, C0, Q0]; rw [hM0_eq]
  refine ⟨hQ0_eq.symm ▸ hdet0, ?_⟩
  intro iy ix
  have hentry := congrFun (congrFun hSH0 iy) ix
  have hsh_ev := hmat_sum_apply (Fin m → Bool) (Fin p)
    (fun ω : Fin m → Bool => if good0 ω then mass0 ω / Z0 else 0)
    (fun ω : Fin m → Bool => ((fun i j : Fin p =>
      if ((fun z => net0 ω z)^[
        ((List.range (p + q + 1)).filter (fun k => decide (0 < k ∧ ∃ i' : Fin p,
          ((fun z => net0 ω z)^[k]) (Sum.inl j) = Sum.inl i'))).headD (p + q)])
        (Sum.inl j) = Sum.inl i then (1 : ℝ) else 0) : Matrix (Fin p) (Fin p) ℝ)) iy ix
  have hentry' : (∑ a : Fin m → Bool,
      (if good0 a then mass0 a / Z0 else 0) *
        if ((fun z => net0 a z)^[
          ((List.range (p + q + 1)).filter (fun k => decide (0 < k ∧ ∃ i' : Fin p,
            ((fun z => net0 a z)^[k]) (Sum.inl ix) = Sum.inl i'))).headD (p + q)])
          (Sum.inl ix) = Sum.inl iy then (1 : ℝ) else 0) = (A0 + B0 * (1 - Q0)⁻¹ * C0) iy ix :=
    hsh_ev.symm.trans hentry
  rw [hH0_eq, ← hentry', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  have hfn : (net ω : _ → _) = (fun z => net0 ω z) := funext fun z => by simp [net0, hnet ω]
  have hgd : good0 ω ↔ good ω := ((hgood ω).trans (by simp only [good0, hfn])).symm
  change Z * ((if good0 ω then mass0 ω / Z0 else 0) * _) = _
  rw [ite_eq_ite_of_iff (dQ := Classical.propDecidable _) hgd (fun _ => rfl) (fun _ => rfl)]
  by_cases hg : good ω
  · simp only [hg, ite_true]
    rw [← hZ0_eq, show mass0 ω = mass ω from (hmass ω).symm]
    have hZne : Z ≠ 0 := hZpos.ne'
    have hmul : Z * (mass ω / Z) = mass ω := mul_div_cancel₀ _ hZne
    rw [← mul_assoc, hmul]
    congr 1
    have hfilt : (List.range (p + q + 1)).filter (fun k =>
        decide (0 < k ∧ ∃ i : Fin p, ((fun z => net0 ω z)^[k]) (Sum.inl ix) = Sum.inl i)) =
        (List.range (p + q + 1)).filter (fun k =>
          decide (0 < k ∧ ∃ i : Fin p, ((net ω : _ → _)^[k]) (Sum.inl ix) = Sum.inl i)) := by
      congr 1; funext k
      exact decide_eq_decide.mpr (by rw [← hfn])
    exact ite_eq_ite_of_iff (by rw [hfilt, ← hfn]) (fun _ => rfl) (fun _ => rfl)
  · simp [hg]

set_option maxHeartbeats 700000 in
private lemma remBlockedSet_disjoint_P (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (σ : Equiv.Perm (Tor d L)) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    {v : VNet d L N} (hv : v ∈ P) : v ∉ remBlockedSet hL hd hN σ P ω := by
  simp only [remBlockedSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not]
  exact ⟨0, by simpa using hv⟩

set_option maxHeartbeats 700000 in
private lemma remHitStep_spec (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (σ : Equiv.Perm (Tor d L)) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    {v : VNet d L N} (hv : v ∈ P) :
    0 < remHitStep hL hd hN σ P ω v ∧
    remHitStep hL hd hN σ P ω v ≤ Fintype.card (VNet d L N) ∧
    ((remNetPerm hL hd hN σ ω : VNet d L N → VNet d L N)^[remHitStep hL hd hN σ P ω v]) v ∈ P ∧
    ∀ m, 0 < m → ((remNetPerm hL hd hN σ ω : VNet d L N → VNet d L N)^[m]) v ∈ P →
      remHitStep hL hd hN σ P ω v ≤ m := by
  obtain ⟨hc1, hc2, hc3, _⟩ := cycleLen_spec (remNetPerm hL hd hN σ ω) v
  have hex : ∃ k : ℕ, 0 < k ∧ ((remNetPerm hL hd hN σ ω : VNet d L N → VNet d L N)^[k]) v ∈ P :=
    ⟨cycleLen (remNetPerm hL hd hN σ ω) v, hc1, by rw [hc3]; exact hv⟩
  have hdef : remHitStep hL hd hN σ P ω v = Nat.find hex := dif_pos hex
  rw [hdef]
  have hsp := Nat.find_spec hex
  refine ⟨hsp.1, (Nat.find_min' hex ⟨hc1, by rw [hc3]; exact hv⟩).trans hc2, hsp.2,
    fun m hm1 hm2 => Nat.find_min' hex ⟨hm1, hm2⟩⟩

set_option maxHeartbeats 700000 in
private lemma remSwOfVertex_swap_self (hL : Even L) (hd : 0 < d) (v : VNet d L N) :
    let jv := swOfVertex hL hd v
    swOfVertex hL hd (Equiv.swap (portA jv) (portB jv) v) = jv := by
  intro jv
  have hinj := ports_injective (L := L) (N := N) hL hd
  rcases vertex_is_port hL hd v with h1 | h1
  · rw [h1, Equiv.swap_apply_left]
    rcases vertex_is_port hL hd (portB jv) with hq | hq
    · exact (congrArg Prod.fst (hinj (a₁ := (jv, true)) (a₂ := (_, false)) hq)).symm
    · exact (congrArg Prod.fst (hinj (a₁ := (jv, true)) (a₂ := (_, true)) hq)).symm
  · rw [h1, Equiv.swap_apply_right]
    rcases vertex_is_port hL hd (portA jv) with hq | hq
    · exact (congrArg Prod.fst (hinj (a₁ := (jv, false)) (a₂ := (_, false)) hq)).symm
    · exact (congrArg Prod.fst (hinj (a₁ := (jv, false)) (a₂ := (_, true)) hq)).symm

set_option maxHeartbeats 700000 in
private lemma rem_sw_lift {α δ ι : Type} [DecidableEq α] [DecidableEq δ] (e : α → δ) (he : Function.Injective e)
    (a b : ι → α) (u : ι → Bool) (l : List ι) (z : α) :
    e (((l.map (fun k => if u k then Equiv.swap (a k) (b k) else 1)).prod : Equiv.Perm α) z) =
      ((l.map (fun k => if u k then Equiv.swap (e (a k)) (e (b k)) else 1)).prod : Equiv.Perm δ) (e z) := by
  induction l with
  | nil => rfl
  | cons k tl ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, List.map_cons, List.prod_cons,
      Equiv.Perm.mul_apply, ← ih]
    cases u k
    · rfl
    · simp only [ite_true, Equiv.swap_apply_def, he.eq_iff, apply_ite e]

set_option maxHeartbeats 700000 in
private lemma rem_prod_fixed_first {α : Type*} [Monoid α] (m : ℕ) (b : α) (g : Fin m → α) :
    ((List.finRange m).map (fun k => (if k.val = 0 then b else 1) * g k)).prod *
      (if m = 0 then b else 1) =
    b * ((List.finRange m).map g).prod := by
  cases m with
  | zero => simp
  | succ m' =>
    simp only [Nat.succ_ne_zero, ite_false, mul_one, List.finRange_succ, List.map_cons,
      Fin.val_zero, ite_true, List.map_map, Function.comp_def, Fin.val_succ, one_mul,
      List.prod_cons, mul_assoc]

set_option maxHeartbeats 700000 in
private lemma rem_free_iff (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    (σ : Equiv.Perm (Tor d L)) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (s : Fin (numLayers d N)) (z : Tor d L) :
    let u := mate (layerM hd s) z
    let B := γ.occAt s ∪ remBlockedAtLayer hL hd hN σ P s ω
    (Sum.inl (edgeSwOf hL hd s z) : SwIdx d L N hd) ∈
      γ.freeSw \ usedSw (remBlockedSet hL hd hN σ P ω) ↔ ¬ (z ∈ B ∨ u ∈ B) := by
  intro u B
  let i : SwIdx d L N hd := Sum.inl (edgeSwOf hL hd s z)
  have hi : i ∈ usedSw (remBlockedSet hL hd hN σ P ω) ↔
      z ∈ remBlockedAtLayer hL hd hN σ P s ω ∨ u ∈ remBlockedAtLayer hL hd hN σ P s ω := by
    simp only [usedSw, remBlockedAtLayer, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases ha : isAnchor (layerM hd s) z = true
    · simp [i, edgeSwOf, ha, portA, portB, u, mate]
    · simp [i, edgeSwOf, ha, portA, portB, u, mate, stepT_prevT] <;> exact or_comm
  have hf : i ∈ γ.fixedSw ↔ z ∈ γ.occAt s ∨ u ∈ γ.occAt s := by
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · obtain ⟨e, he, heq⟩ := Finset.mem_image.mp h
        obtain ⟨⟨a,t⟩, _, rfl⟩ := Finset.mem_image.mp he
        have he' : edgeSwOf hL hd t (γ.pos a t.castSucc) = edgeSwOf hL hd s z := Sum.inl.inj heq
        have ht := layer_eq_of_edgeSw_eq he'
        subst t
        rcases edgeSw_eq_cases he' with e | e
        · exact Or.inl (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, e.symm⟩)
        · exact Or.inr (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, e.symm⟩)
      · obtain ⟨_,_,h⟩ := Finset.mem_image.mp h
        unfold i at h
        cases h
    · rintro (h|h) <;> obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h <;>
        refine Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨γ.fixedEdgeOf a s, Finset.mem_image.mpr ⟨(a,s), Finset.mem_univ _, rfl⟩, ?_⟩)
      · unfold fixedEdgeOf; rw [ha] <;> rfl
      · unfold fixedEdgeOf; rw [ha]; exact congrArg Sum.inl (edgeSwOf_mate hL hd s z)
  change i ∈ _ ↔ _
  simp only [freeSw, Finset.mem_sdiff, Finset.mem_univ, true_and, hi, hf, B, Finset.mem_union]
  tauto

set_option maxHeartbeats 2450000 in
/-- Fiber identity on the remaining network: on any exposure fiber `remExposureOf ω = remExposureOf ω₀`
with `γ.isRemCfg ω₀`, the conditional sum of next-pin return probabilities over `z ∈ T₀` equals
`Z * ipT (remU ω₀ *ᵥ etaT T₀) (remKilledF ω₀)`. -/
theorem rem_fiber_return_eq_ip_Uf (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (killY : Bool)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s_l : Fin (numLayers d N)) (T₀ : Finset (Tor d L))
    (hT_disj_base : Disjoint (testPins s_l T₀) (if killY then γ.step1BasePins else softPins d L N))
    (ω₀ : SwCfg d L N hd) (hω₀ : γ.isRemCfg ω₀) :
    let σ := Equiv.swap x y
    let P := γ.remPinP killY s_l T₀
    let Z := γ.remProb β q (fun ω => remExposureOf hL hd hN σ P ω = remExposureOf hL hd hN σ P ω₀)
    (∑ z ∈ T₀, γ.remProb β q (fun ω =>
      remExposureOf hL hd hN σ P ω = remExposureOf hL hd hN σ P ω₀ ∧
      remNextPinV hL hd hN σ P ω (Sum.inl (s_l, z)) ∈ testPins s_l T₀)) =
    Z * ipT (γ.remU killY β q s_l T₀ ω₀ *ᵥ etaT T₀) (γ.remKilledF killY hβ hq0 hq1 s_l T₀ ω₀) := by
  intro σ P Z
  have hSpos : 0 < numLayers d N := numLayers_pos hd hN
  set B₀ := remBlockedSet hL hd hN σ P ω₀
  set J₀ := usedSw B₀
  set Jfix := J₀ ∪ γ.fixedSw
  set freeRem : Finset (SwIdx d L N hd) := γ.freeSw \ J₀
  have hfreeRem_iff : ∀ i : SwIdx d L N hd, i ∈ freeRem ↔ i ∉ Jfix := fun i => by
    simp only [freeRem, Jfix, freeSw, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_union, not_or]; tauto
  set HoleV := {v : VNet d L N // v ∉ B₀}
  set Qset : Finset (VNet d L N) := (Finset.univ \ B₀) \ P
  set pC := P.card; set qC := Qset.card; set mF := freeRem.card
  set eqP : {v : VNet d L N // v ∈ P} ≃ Fin pC := Fintype.equivFinOfCardEq (Fintype.card_coe P)
  set eqQ : {v : VNet d L N // v ∈ Qset} ≃ Fin qC := Fintype.equivFinOfCardEq (Fintype.card_coe Qset)
  set eqFree : {i : SwIdx d L N hd // i ∈ freeRem} ≃ Fin mF :=
    Fintype.equivFinOfCardEq (Fintype.card_coe freeRem)
  have hpin_not_B0 : ∀ {v}, v ∈ P → v ∉ B₀ := fun hv => remBlockedSet_disjoint_P hL hd hN σ P ω₀ hv
  set eqVH : HoleV ≃ Fin pC ⊕ Fin qC :=
    { toFun := fun v =>
        if hv : v.1 ∈ P then Sum.inl (eqP ⟨v.1, hv⟩)
        else Sum.inr (eqQ ⟨v.1, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, v.2⟩, hv⟩⟩)
      invFun := fun z => match z with
        | Sum.inl i => ⟨(eqP.symm i).1, hpin_not_B0 (eqP.symm i).2⟩
        | Sum.inr k => ⟨(eqQ.symm k).1, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (eqQ.symm k).2).1).2⟩
      left_inv := fun v => by by_cases hv : v.1 ∈ P <;> simp [hv]
      right_inv := fun z => by
        cases z with
        | inl i => simp [(eqP.symm i).2]
        | inr k => simp [(Finset.mem_sdiff.mp (eqQ.symm k).2).2] }
  -- Extension of free-remaining switches `ωf : Fin mF → Bool` keeping `J₀ ∪ γ.fixedSw` frozen to `ω₀`:
  let extRem (ωf : Fin mF → Bool) : SwCfg d L N hd :=
    fun i => if hi : i ∈ freeRem then ωf (eqFree ⟨i, hi⟩) else ω₀ i
  have hextRem_isRem : ∀ ωf, γ.isRemCfg (extRem ωf) := fun ωf => by
    constructor
    · intro a s
      have hnot : (Sum.inl (γ.fixedEdgeOf a s) : SwIdx d L N hd) ∉ freeRem := by
        rw [hfreeRem_iff]; intro h; apply h; apply Finset.mem_union_right
        simp [fixedSw, fixedEdges]
      simp [extRem, hnot, hω₀.1 a s]
    · intro z hz
      have hnot : (Sum.inr z : SwIdx d L N hd) ∉ freeRem := by
        rw [hfreeRem_iff]; intro h; apply h; apply Finset.mem_union_right; simp [fixedSw, hz]
      simp [extRem, hnot, hω₀.2 z hz]
  have hnet_on_B0 : ∀ (ωf : Fin mF → Bool) {v : VNet d L N}, v ∈ B₀ →
      remNetPerm hL hd hN σ (extRem ωf) v = remNetPerm hL hd hN σ ω₀ v := by
    intro ωf v hv; simp only [remNetPerm, Equiv.Perm.mul_apply]; congr 1
    rw [← swAtom_self_eq_swPerm, ← swAtom_self_eq_swPerm]
    have hjnot : swOfVertex hL hd v ∉ freeRem := by
      rw [hfreeRem_iff]; intro h; apply h; apply Finset.mem_union_left
      simp only [J₀, usedSw, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases vertex_is_port hL hd v with hp | hp <;> [exact Or.inl (hp ▸ hv); exact Or.inr (hp ▸ hv)]
    simp [swAtom, extRem, hjnot]
  let baseFull : Equiv.Perm (VNet d L N) := remNetPerm hL hd hN σ (extRem (fun _ => false))
  have hbase_mem_B0 : ∀ v, baseFull v ∈ B₀ ↔ v ∈ B₀ := by
    intro v
    have himg : ∀ w ∈ B₀, baseFull w ∈ B₀ := fun w hw => by
      rw [show baseFull w = remNetPerm hL hd hN σ ω₀ w from hnet_on_B0 (fun _ => false) hw]
      exact (remBlockedSet_inv hL hd hN σ P ω₀ w).mpr hw
    have heq : B₀.image baseFull = B₀ := Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr himg) (by rw [Finset.card_image_of_injective _ baseFull.injective])
    constructor
    · intro hbv; rw [← heq] at hbv
      rcases Finset.mem_image.mp hbv with ⟨w, hw, hwv⟩; exact baseFull.injective hwv ▸ hw
    · exact himg v
  let baseVH : Equiv.Perm HoleV :=
    { toFun := fun v => ⟨baseFull v.1, (hbase_mem_B0 v.1).not.mpr v.2⟩
      invFun := fun v => ⟨baseFull.symm v.1, fun h => v.2 (by simpa using (hbase_mem_B0 (baseFull.symm v.1)).mpr h)⟩
      left_inv := fun v => Subtype.ext (baseFull.symm_apply_apply v.1)
      right_inv := fun v => Subtype.ext (baseFull.apply_symm_apply v.1) }
  let baseH : Equiv.Perm (Fin pC ⊕ Fin qC) := eqVH.permCongr baseVH
  have hfree_portA : ∀ i : {i // i ∈ freeRem}, portA i.1 ∉ B₀ := fun i h =>
    (Finset.mem_sdiff.mp i.2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
  have hfree_portB : ∀ i : {i // i ∈ freeRem}, portB i.1 ∉ B₀ := fun i h =>
    (Finset.mem_sdiff.mp i.2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)
  let aH : Fin mF → Fin pC ⊕ Fin qC := fun k => eqVH ⟨portA (eqFree.symm k).1, hfree_portA _⟩
  let bH : Fin mF → Fin pC ⊕ Fin qC := fun k => eqVH ⟨portB (eqFree.symm k).1, hfree_portB _⟩
  let probH : Fin mF → ℝ := fun k => swProb β q (eqFree.symm k).1
  let fixedH : Fin mF → Equiv.Perm (Fin pC ⊕ Fin qC) := fun k => if k.val = 0 then baseH else 1
  let lastH : Equiv.Perm (Fin pC ⊕ Fin qC) := if mF = 0 then baseH else 1
  let netH : (Fin mF → Bool) → Equiv.Perm (Fin pC ⊕ Fin qC) := fun ωf =>
    ((List.finRange mF).map (fun k => fixedH k * (if ωf k then Equiv.swap (aH k) (bH k) else 1))).prod * lastH
  let massH : (Fin mF → Bool) → ℝ := fun ωf => ∏ k : Fin mF, if ωf k then probH k else 1 - probH k
  let goodH : (Fin mF → Bool) → Prop := fun ωf => ∀ z : Fin pC ⊕ Fin qC,
    ∃ k ∈ Finset.range (pC + qC + 1), ∃ i : Fin pC, ((netH ωf : _ → _)^[k]) z = Sum.inl i
  let MH : Matrix (Fin pC ⊕ Fin qC) (Fin pC ⊕ Fin qC) ℝ :=
    Matrix.of fun i j => ∑ ωf : Fin mF → Bool, massH ωf * (if netH ωf j = i then (1 : ℝ) else 0)
  -- `netH ωf` matches `remNetPerm σ (extRem ωf)` on `HoleV`:
  have hnetH_eq : ∀ (ωf : Fin mF → Bool) (v : HoleV),
      (eqVH.symm (netH ωf (eqVH v))).1 = remNetPerm hL hd hN σ (extRem ωf) v.1 := by
    intro ωf v
    have hprod : netH ωf = baseH * ((List.finRange mF).map (fun k =>
        if ωf k then Equiv.swap (aH k) (bH k) else 1)).prod :=
      rem_prod_fixed_first mF baseH (fun k => if ωf k then Equiv.swap (aH k) (bH k) else 1)
    let idx : Fin mF → SwIdx d L N hd := fun i => (eqFree.symm i).1
    let l := (List.finRange mF).map idx
    have hi : Function.Injective idx := fun _ _ h => eqFree.symm.injective (Subtype.ext h)
    have hm : ∀ i, i ∈ l ↔ i ∈ freeRem := by
      intro i
      constructor
      · intro h; obtain ⟨k,_,rfl⟩ := List.mem_map.mp h; exact (eqFree.symm k).2
      · intro h
        exact List.mem_map.mpr ⟨eqFree ⟨i,h⟩, List.mem_finRange _, by simp [idx]⟩
    have hp := switch_product_base hL hd (extRem (fun _ => false)) (extRem ωf) l
      ((List.nodup_finRange mF).map hi)
      (fun i h => by simp [extRem, (hm i).mp h])
      (fun i h => by simp [extRem, mt (hm i).mpr h])
    let e : Fin pC ⊕ Fin qC → VNet d L N := fun z => (eqVH.symm z).1
    have he : Function.Injective e := fun _ _ h => eqVH.symm.injective (Subtype.ext h)
    have hs : (l.map (swAtom (extRem ωf))) = (List.finRange mF).map (fun i =>
          if ωf i then Equiv.swap (e (aH i)) (e (bH i)) else 1) := by
      unfold l; rw [List.map_map]; apply List.map_congr_left; intro i _
      simp [idx, swAtom, extRem, (eqFree.symm i).2, e, aH, bH]
    have hbase : ∀ z, e (baseH z) = baseFull (e z) := by
      intro z
      simp [e,baseH,Equiv.permCongr_apply,baseVH]
    change e (netH ωf (eqVH v)) = _
    rw [hprod, Equiv.Perm.mul_apply, hbase]
    erw [rem_sw_lift e he aH bH ωf (List.finRange mF) (eqVH v), ← hs]
    have hev : e (eqVH v) = v.1 := by simp [e]
    rw [hev, ← Equiv.Perm.mul_apply]
    unfold baseFull remNetPerm
    rw [mul_assoc, hp]
  have hnetH_iter : ∀ (ωf : Fin mF → Bool) (k : ℕ) (v : HoleV),
      (eqVH.symm (((netH ωf : _ → _)^[k]) (eqVH v))).1 =
      ((remNetPerm hL hd hN σ (extRem ωf) : _ → _)^[k]) v.1 := by
    intro ωf k v; induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      set z := ((netH ωf : _ → _)^[k]) (eqVH v)
      have hz : z = eqVH (eqVH.symm z) := (eqVH.apply_symm_apply z).symm
      rw [hz, hnetH_eq, ih]
  -- `goodH ωf ↔ remExposureOf (extRem ωf) = remExposureOf ω₀`:
  have hgoodH_iff : ∀ ωf, goodH ωf ↔
      remExposureOf hL hd hN σ P (extRem ωf) = remExposureOf hL hd hN σ P ω₀ := by
    intro ωf; set ω := extRem ωf
    have hsub : B₀ ⊆ remBlockedSet hL hd hN σ P ω := by
      intro v hv; simp only [remBlockedSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have hit : ∀ k, ((remNetPerm hL hd hN σ ω : _ → _)^[k]) v =
          ((remNetPerm hL hd hN σ ω₀ : _ → _)^[k]) v ∧
          ((remNetPerm hL hd hN σ ω₀ : _ → _)^[k]) v ∈ B₀ := by
        intro k; induction k with
        | zero => exact ⟨rfl, hv⟩
        | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
          exact ⟨hnet_on_B0 ωf ih.2, (remBlockedSet_inv hL hd hN σ P ω₀ _).mpr ih.2⟩
      intro k; rw [(hit k).1]; exact (Finset.mem_filter.mp hv).2 k
    have hall_iff : (∀ v : HoleV, ∃ k : ℕ, ((remNetPerm hL hd hN σ ω : _ → _)^[k]) v.1 ∈ P) ↔
        remExposureOf hL hd hN σ P ω = remExposureOf hL hd hN σ P ω₀ := by
      constructor
      · intro hall
        have hB : remBlockedSet hL hd hN σ P ω = B₀ := Finset.Subset.antisymm (fun v hv => by
          by_contra hnot; obtain ⟨k, hk⟩ := hall ⟨v, hnot⟩; exact (Finset.mem_filter.mp hv).2 k hk) hsub
        unfold remExposureOf; rw [hB]; refine Prod.ext rfl (Finset.image_congr fun i hi => ?_)
        have hnf : i ∉ freeRem := fun hf => (Finset.mem_sdiff.mp hf).2 hi
        simp [ω, extRem, hnf]
      · intro hexp v
        have hB : remBlockedSet hL hd hN σ P ω = B₀ := congrArg Prod.fst hexp
        have hv : v.1 ∉ remBlockedSet hL hd hN σ P ω := hB.symm ▸ v.2
        simp only [remBlockedSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hv
        exact hv
    rw [← hall_iff]; constructor
    · intro hg v; obtain ⟨k, _, i, hi⟩ := hg (eqVH v)
      refine ⟨k, ?_⟩; rw [← hnetH_iter ωf k v, hi]; exact (eqP.symm i).2
    · intro hall z; obtain ⟨v, rfl⟩ := eqVH.surjective z; obtain ⟨k, hk⟩ := hall v
      obtain ⟨hpos, hle, hcy, _⟩ := cycleLen_spec (netH ωf) (eqVH v)
      set ℓ := cycleLen (netH ωf) (eqVH v)
      have hmod : ((netH ωf : _ → _)^[k]) (eqVH v) = ((netH ωf : _ → _)^[k % ℓ]) (eqVH v) := by
        have hper : ∀ m, ((netH ωf : _ → _)^[m * ℓ]) (eqVH v) = eqVH v := fun m => by
          induction m with
          | zero => simp
          | succ m ih => rw [Nat.succ_mul, Function.iterate_add_apply, hcy, ih]
        conv_lhs => rw [show k = k % ℓ + (k / ℓ) * ℓ by rw [mul_comm (k / ℓ), add_comm, Nat.div_add_mod],
          Function.iterate_add_apply, hper]
      have hcard_sum : Fintype.card (Fin pC ⊕ Fin qC) = pC + qC := by simp
      refine ⟨k % ℓ, Finset.mem_range.mpr (lt_of_lt_of_le (Nat.mod_lt k hpos)
        (Nat.le_succ_of_le (hcard_sum ▸ hle))), ?_⟩
      set w := eqVH.symm (((netH ωf : _ → _)^[k % ℓ]) (eqVH v))
      have hmem : w.1 ∈ P := by dsimp only [w]; rw [← hmod, hnetH_iter]; exact hk
      refine ⟨eqP ⟨w.1, hmem⟩, ?_⟩
      have hw : ((netH ωf : _ → _)^[k % ℓ]) (eqVH v) = eqVH w := (eqVH.apply_symm_apply _).symm
      rw [hw]; simp [eqVH, hmem]
  -- Fiber factorization under `remMass`:
  set massUsed : ℝ := ∏ i ∈ γ.freeSw ∩ J₀, if ω₀ i then swProb β q i else 1 - swProb β q i
  have hfiber_sum : ∀ F : SwCfg d L N hd → ℝ,
      (∑ ω : SwCfg d L N hd,
        if remExposureOf hL hd hN σ P ω = remExposureOf hL hd hN σ P ω₀ then γ.remMass β q ω * F ω else 0) =
      massUsed * ∑ ωf : Fin mF → Bool, if goodH ωf then massH ωf * F (extRem ωf) else 0 := by
    intro F
    have hmass_ext : ∀ ωf, γ.remMass β q (extRem ωf) = massUsed * massH ωf := fun ωf => by
      unfold remMass; simp only [hextRem_isRem ωf, ite_true]
      have hpart : γ.freeSw = (γ.freeSw ∩ J₀) ∪ freeRem := by
        ext i; simp only [freeRem, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hdisj : Disjoint (γ.freeSw ∩ J₀) freeRem := Finset.disjoint_left.mpr (fun i h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)
      rw [hpart, Finset.prod_union hdisj]; congr 1
      · apply Finset.prod_congr rfl; intro i hi
        have hnf : i ∉ freeRem := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hi).2
        simp [extRem, hnf]
      · unfold massH; rw [← Finset.prod_coe_sort]
        exact Fintype.prod_equiv eqFree _ _ (fun i => by simp [extRem, i.2, probH])
    rw [Finset.mul_sum]
    have hbij : (∑ ω ∈ Finset.univ.filter (fun ω : SwCfg d L N hd =>
          γ.isRemCfg ω ∧ remExposureOf hL hd hN σ P ω = remExposureOf hL hd hN σ P ω₀),
          γ.remMass β q ω * F ω) =
        ∑ ωf ∈ Finset.univ.filter goodH, massUsed * (massH ωf * F (extRem ωf)) := by
      refine Finset.sum_bij (fun ω _ => fun k => ω (eqFree.symm k).1) ?_ ?_ ?_ ?_
      · intro ω hω
        have hrem := (Finset.mem_filter.mp hω).2.1
        have hexp := (Finset.mem_filter.mp hω).2.2
        have heq_ext : extRem (fun k => ω (eqFree.symm k).1) = ω := by
          funext i; by_cases hi : i ∈ freeRem
          · simp [extRem, hi]
          · simp only [extRem, hi, dite_false]
            rw [hfreeRem_iff] at hi; push Not at hi
            rcases Finset.mem_union.mp hi with hi0 | hifix
            · have hbits : (usedSw B₀).image (fun j => (j, ω₀ j)) =
                  (usedSw (remBlockedSet hL hd hN σ P ω)).image (fun j => (j, ω j)) :=
                (congrArg Prod.snd hexp).symm
              have hmem : (i, ω₀ i) ∈ (usedSw (remBlockedSet hL hd hN σ P ω)).image (fun j => (j, ω j)) :=
                hbits ▸ Finset.mem_image.mpr ⟨i, hi0, rfl⟩
              rcases Finset.mem_image.mp hmem with ⟨j', _, hj'⟩
              injection hj' with h1' h2'; subst j'; exact h2'.symm
            · simp only [fixedSw, Finset.mem_union, Finset.mem_image] at hifix
              rcases hifix with ⟨e, he, rfl⟩ | ⟨z, hz, rfl⟩
              · rcases Finset.mem_image.mp he with ⟨⟨a, s⟩, _, rfl⟩
                exact (hω₀.1 a s).trans (hrem.1 a s).symm
              · exact (hω₀.2 z hz).trans (hrem.2 z hz).symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hgoodH_iff _).mpr (by rw [heq_ext]; exact hexp)⟩
      · intro ω₁ h1 ω₂ h2 heq
        have hrem1 := (Finset.mem_filter.mp h1).2.1; have hexp1 := (Finset.mem_filter.mp h1).2.2
        have hrem2 := (Finset.mem_filter.mp h2).2.1; have hexp2 := (Finset.mem_filter.mp h2).2.2
        have heq_ext : ∀ ω, γ.isRemCfg ω → remExposureOf hL hd hN σ P ω = remExposureOf hL hd hN σ P ω₀ →
            extRem (fun k => ω (eqFree.symm k).1) = ω := by
          intro ω hrem hexp; funext i; by_cases hi : i ∈ freeRem
          · simp [extRem, hi]
          · simp only [extRem, hi, dite_false]
            rw [hfreeRem_iff] at hi; push Not at hi
            rcases Finset.mem_union.mp hi with hi0 | hifix
            · have hbits : (usedSw B₀).image (fun j => (j, ω₀ j)) =
                  (usedSw (remBlockedSet hL hd hN σ P ω)).image (fun j => (j, ω j)) :=
                (congrArg Prod.snd hexp).symm
              have hmem : (i, ω₀ i) ∈ (usedSw (remBlockedSet hL hd hN σ P ω)).image (fun j => (j, ω j)) :=
                hbits ▸ Finset.mem_image.mpr ⟨i, hi0, rfl⟩
              rcases Finset.mem_image.mp hmem with ⟨j', _, hj'⟩
              injection hj' with h1' h2'; subst j'; exact h2'.symm
            · simp only [fixedSw, Finset.mem_union, Finset.mem_image] at hifix
              rcases hifix with ⟨e, he, rfl⟩ | ⟨z, hz, rfl⟩
              · rcases Finset.mem_image.mp he with ⟨⟨a, s⟩, _, rfl⟩
                exact (hω₀.1 a s).trans (hrem.1 a s).symm
              · exact (hω₀.2 z hz).trans (hrem.2 z hz).symm
        rw [← heq_ext ω₁ hrem1 hexp1, ← heq_ext ω₂ hrem2 hexp2, heq]
      · intro ωf hωf
        refine ⟨extRem ωf, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hextRem_isRem ωf,
          (hgoodH_iff ωf).mp (Finset.mem_filter.mp hωf).2⟩, ?_⟩
        funext k; simp [extRem, (eqFree.symm k).2]
      · intro ω hω
        have hrem := (Finset.mem_filter.mp hω).2.1; have hexp := (Finset.mem_filter.mp hω).2.2
        have heq_ext : extRem (fun k => ω (eqFree.symm k).1) = ω := by
          funext i; by_cases hi : i ∈ freeRem
          · simp [extRem, hi]
          · simp only [extRem, hi, dite_false]
            rw [hfreeRem_iff] at hi; push Not at hi
            rcases Finset.mem_union.mp hi with hi0 | hifix
            · have hbits : (usedSw B₀).image (fun j => (j, ω₀ j)) =
                  (usedSw (remBlockedSet hL hd hN σ P ω)).image (fun j => (j, ω j)) :=
                (congrArg Prod.snd hexp).symm
              have hmem : (i, ω₀ i) ∈ (usedSw (remBlockedSet hL hd hN σ P ω)).image (fun j => (j, ω j)) :=
                hbits ▸ Finset.mem_image.mpr ⟨i, hi0, rfl⟩
              rcases Finset.mem_image.mp hmem with ⟨j', _, hj'⟩
              injection hj' with h1' h2'; subst j'; exact h2'.symm
            · simp only [fixedSw, Finset.mem_union, Finset.mem_image] at hifix
              rcases hifix with ⟨e, he, rfl⟩ | ⟨z, hz, rfl⟩
              · rcases Finset.mem_image.mp he with ⟨⟨a, s⟩, _, rfl⟩
                exact (hω₀.1 a s).trans (hrem.1 a s).symm
              · exact (hω₀.2 z hz).trans (hrem.2 z hz).symm
        conv_lhs => rw [← heq_ext]
        exact (congrArg (fun t => t * F (extRem (fun k => ω (eqFree.symm k).1)))
          (hmass_ext (fun k => ω (eqFree.symm k).1))).trans (mul_assoc _ _ _)
    calc (∑ ω : SwCfg d L N hd, if remExposureOf hL hd hN σ P ω = remExposureOf hL hd hN σ P ω₀ then γ.remMass β q ω * F ω else 0)
        = ∑ ω ∈ Finset.univ.filter (fun ω : SwCfg d L N hd =>
            γ.isRemCfg ω ∧ remExposureOf hL hd hN σ P ω = remExposureOf hL hd hN σ P ω₀),
            γ.remMass β q ω * F ω := by
          rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro ω _
          by_cases hrem : γ.isRemCfg ω
          · simp [hrem]
          · simp [remMass, hrem]
      _ = ∑ ωf ∈ Finset.univ.filter goodH, massUsed * (massH ωf * F (extRem ωf)) := hbij
      _ = ∑ ωf : Fin mF → Bool, massUsed * (if goodH ωf then massH ωf * F (extRem ωf) else 0) := by
          rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro ωf _; split_ifs <;> ring
  -- Apply `rem_schur_clean` to obtain `0 < det (1 - QH)` and fiber next-pin formula:
  let AH : Matrix (Fin pC) (Fin pC) ℝ := fun i k => MH (Sum.inl i) (Sum.inl k)
  let BH : Matrix (Fin pC) (Fin qC) ℝ := fun i k => MH (Sum.inl i) (Sum.inr k)
  let CH : Matrix (Fin qC) (Fin pC) ℝ := fun i k => MH (Sum.inr i) (Sum.inl k)
  let QH : Matrix (Fin qC) (Fin qC) ℝ := fun i k => MH (Sum.inr i) (Sum.inr k)
  let HH := AH + BH * (1 - QH)⁻¹ * CH
  set ZH : ℝ := ∑ ωf : Fin mF → Bool, if goodH ωf then massH ωf else 0
  have hZH_pos : 0 < ZH := by
    let ωf₀ : Fin mF → Bool := fun k => ω₀ (eqFree.symm k).1
    have hext0 : extRem ωf₀ = ω₀ := by
      funext i; by_cases hi : i ∈ freeRem <;> simp [extRem, hi, ωf₀]
    have hg0 : goodH ωf₀ := (hgoodH_iff ωf₀).mpr (by rw [hext0])
    have hm0 : 0 < massH ωf₀ := Finset.prod_pos fun k _ => by
      cases h : (eqFree.symm k).1 with
      | inl _ => cases ωf₀ k <;> simp [probH, swProb, h] <;> [linarith only [pEdge_lt_one (β := β) (N := N)]; exact pEdge_pos hβ hN]
      | inr _ => cases ωf₀ k <;> simp [probH, swProb, h] <;> linarith only [hq0,hq1]
    refine lt_of_lt_of_le hm0 ?_
    calc massH ωf₀ = (if goodH ωf₀ then massH ωf₀ else 0) := by simp [hg0]
      _ ≤ ZH := Finset.single_le_sum (f := fun ωf => if goodH ωf then massH ωf else 0) (fun ωf _ => by
          split_ifs
          · exact Finset.prod_nonneg (fun k _ => by
              have h := swProb_mem_Icc (L := L) hβ hN hq0.le hq1.le (eqFree.symm k).1
              cases ωf k <;> simp [probH] <;> linarith only [h.1,h.2])
          · exact le_rfl) (Finset.mem_univ ωf₀)
  obtain ⟨hdetPos, hZH_HH⟩ := rem_schur_clean fixedH lastH aH bH probH
    (fun k h => portA_ne_portB hL hd _ (Subtype.ext_iff.mp (eqVH.injective h)))
    (fun k => swProb_mem_Icc hβ hN hq0.le hq1.le (eqFree.symm k).1)
    netH massH goodH (fun _ => rfl) (fun _ => rfl) (fun _ => Iff.rfl)
    MH (fun _ _ => rfl) ZH (by
      unfold ZH
      apply Finset.sum_congr rfl
      intro ω _
      by_cases hg : goodH ω <;> simp [hg]) hZH_pos
  have hZ_eq : Z = massUsed * ZH := by
    have h1 := hfiber_sum (fun _ => 1); simp only [mul_one] at h1
    rw [← h1]; unfold Z remProb; apply Finset.sum_congr rfl; intro ω _; split_ifs <;> rfl
  -- Evaluate `MH` columns directly (exact analogue of `matMH_col_eval`):
  have hMH_col : ∀ (v u : HoleV),
      MH (eqVH u) (eqVH v) =
      let jv := swOfVertex hL hd v.1
      if jv ∈ freeRem then
        (1 - swProb β q jv) * (if remBasePerm hd hN σ v.1 = u.1 then 1 else 0) +
        swProb β q jv * (if remBasePerm hd hN σ (Equiv.swap (portA jv) (portB jv) v.1) = u.1 then 1 else 0)
      else
        if baseFull v.1 = u.1 then 1 else 0 := by
    intro v u; set jv := swOfVertex hL hd v.1
    have hsum_mass : ∑ ωf : Fin mF → Bool, massH ωf = 1 := by
      unfold massH
      rw [← Fintype.prod_sum (fun (k : Fin mF) (b : Bool) => if b then probH k else 1 - probH k)]
      exact Finset.prod_eq_one (fun _ _ => by simp [Fintype.sum_bool])
    have hnet_eq : ∀ ωf, (netH ωf (eqVH v) = eqVH u) ↔ remNetPerm hL hd hN σ (extRem ωf) v.1 = u.1 := fun ωf => by
      rw [← hnetH_eq ωf v]; constructor
      · intro h; rw [h, Equiv.symm_apply_apply]
      · intro h; exact eqVH.symm.injective (Subtype.ext (by rw [Equiv.symm_apply_apply]; exact h))
    by_cases hj : jv ∈ freeRem
    · simp only [hj, ite_true]
      set kv : Fin mF := eqFree ⟨jv, hj⟩
      let eKv : Bool × ({k : Fin mF // k ≠ kv} → Bool) ≃ (Fin mF → Bool) :=
        { toFun := fun p k => if hk : k = kv then p.1 else p.2 ⟨k, hk⟩
          invFun := fun f => (f kv, fun k => f k.1)
          left_inv := fun ⟨b, f⟩ => Prod.ext (by simp) (by funext ⟨k, hk⟩; simp [hk])
          right_inv := fun f => by funext k; by_cases hk : k = kv <;> simp [hk] }
      have hbit_eq : ∀ (b : Bool) (f : {k : Fin mF // k ≠ kv} → Bool),
          extRem (eKv (b, f)) jv = b := fun b f => by simp [extRem, hj, eKv, kv]
      have hrem_step : ∀ ωf, remNetPerm hL hd hN σ (extRem ωf) v.1 =
          remBasePerm hd hN σ (if extRem ωf jv then Equiv.swap (portA jv) (portB jv) v.1 else v.1) := fun ωf => by
        simp only [remNetPerm, Equiv.Perm.mul_apply]; congr 1
        rw [← swAtom_self_eq_swPerm]; unfold swAtom; split_ifs <;> rfl
      have hmass_split : ∀ (b : Bool) (f : {k : Fin mF // k ≠ kv} → Bool),
          massH (eKv (b, f)) = (if b then swProb β q jv else 1 - swProb β q jv) *
            ∏ k : {k : Fin mF // k ≠ kv}, if f k then probH k.1 else 1 - probH k.1 := by
        intro b f; unfold massH
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kv)]
        congr 1
        · simp [eKv, probH, kv]
        · rw [← Finset.prod_coe_sort]
          let eErase : {k : Fin mF // k ∈ Finset.univ.erase kv} ≃ {k : Fin mF // k ≠ kv} :=
            Equiv.subtypeEquivRight (fun k => by simp)
          exact Fintype.prod_equiv eErase _ _ (fun k => by
            have hne : k.1 ≠ kv := (Finset.mem_erase.mp k.2).1
            exact ite_eq_ite_of_iff (by dsimp only [eErase, Equiv.subtypeEquivRight_apply]; simp [eKv, hne])
              (fun _ => rfl) (fun _ => rfl))
      have hrest_sum : ∑ f : {k : Fin mF // k ≠ kv} → Bool,
          ∏ k : {k : Fin mF // k ≠ kv}, (if f k then probH k.1 else 1 - probH k.1) = 1 := by
        rw [← Fintype.prod_sum (fun (k : {k : Fin mF // k ≠ kv}) (b : Bool) => if b then probH k.1 else 1 - probH k.1)]
        exact Finset.prod_eq_one (fun _ _ => by simp [Fintype.sum_bool])
      change ∑ ωf : Fin mF → Bool, massH ωf * (if netH ωf (eqVH v) = eqVH u then (1 : ℝ) else 0) = _
      rw [← Equiv.sum_comp eKv, Fintype.sum_prod_type, Fintype.sum_bool]
      have hT : ∀ f, massH (eKv (true, f)) * (if netH (eKv (true, f)) (eqVH v) = eqVH u then (1 : ℝ) else 0) =
          (swProb β q jv * (if remBasePerm hd hN σ (Equiv.swap (portA jv) (portB jv) v.1) = u.1 then 1 else 0)) *
            ∏ k : {k : Fin mF // k ≠ kv}, if f k then probH k.1 else 1 - probH k.1 := by
        intro f; rw [hmass_split]
        simp only [hnet_eq, hrem_step, hbit_eq, ite_true, Bool.false_eq_true, ite_false]
        ring
      have hF : ∀ f, massH (eKv (false, f)) * (if netH (eKv (false, f)) (eqVH v) = eqVH u then (1 : ℝ) else 0) =
          ((1 - swProb β q jv) * (if remBasePerm hd hN σ v.1 = u.1 then 1 else 0)) *
            ∏ k : {k : Fin mF // k ≠ kv}, if f k then probH k.1 else 1 - probH k.1 := by
        intro f; rw [hmass_split]
        simp only [hnet_eq, hrem_step, hbit_eq, ite_true, Bool.false_eq_true, ite_false]
        ring
      simp_rw [hT, hF, ← Finset.mul_sum, hrest_sum, mul_one]; ring
    · simp only [hj, ite_false]
      have hconst : ∀ ωf, remNetPerm hL hd hN σ (extRem ωf) v.1 = baseFull v.1 := fun ωf => by
        simp only [baseFull, remNetPerm, Equiv.Perm.mul_apply]; congr 1
        rw [← swAtom_self_eq_swPerm, ← swAtom_self_eq_swPerm]; simp [swAtom, extRem, hj, jv]
      change ∑ ωf : Fin mF → Bool, massH ωf * (if netH ωf (eqVH v) = eqVH u then (1 : ℝ) else 0) = _
      have hterm : ∀ ωf, massH ωf * (if netH ωf (eqVH v) = eqVH u then (1 : ℝ) else 0) =
          massH ωf * (if baseFull v.1 = u.1 then 1 else 0) := fun ωf => by
        congr 1; exact ite_eq_ite_of_iff ((hnet_eq ωf).trans (by rw [hconst ωf])) (fun _ => rfl) (fun _ => rfl)
      simp_rw [hterm, ← Finset.sum_mul, hsum_mass, one_mul]
  -- Construct harmonic extension `wFull` on `HoleV` from `f := remKilledF`:
  set f := γ.remKilledF killY hβ hq0 hq1 s_l T₀ ω₀
  obtain ⟨_, _, hfT, hfoff, _⟩ := γ.remKilledF_spec killY hβ hq0 hq1 s_l T₀ ω₀
  let bwd : Fin (numLayers d N) → ℕ → (Tor d L → ℝ) → Tor d L → ℝ := fun a k v =>
    (γ.remSegMatSeq β P ω₀ (cycLayer a) k)ᵀ *ᵥ v
  let wLayer : Fin (numLayers d N) → Tor d L → ℝ := fun s =>
    if s.val ≤ s_l.val then bwd s (s_l.val - s.val) f
    else bwd s (numLayers d N - s.val) ((γ.remSeamMat killY q)ᵀ *ᵥ (bwd ⟨0, hSpos⟩ s_l.val f))
  let wFull : HoleV → ℝ := fun v => match v.1 with
    | Sum.inl (s, z) => if killY = true ∧ s.val = 0 ∧ z = y then 0 else wLayer s z
    | Sum.inr (z, false) =>
      if z ∈ γ.vRem ∧ ¬ (killY = true ∧ z = y) then (1 - q) * wLayer ⟨0, hSpos⟩ z else 0
    | Sum.inr (_, true) => 0
  -- One-step backward recurrence for `wLayer`:
  have hwLayer_step : ∀ (s : Fin (numLayers d N)) (z : Tor d L),
      ((γ.remLayerMat β P ω₀ s)ᵀ *ᵥ (fun w =>
        if hlt : s.val + 1 < numLayers d N then wLayer ⟨s.val + 1, hlt⟩ w
        else ((γ.remSeamMat killY q)ᵀ *ᵥ (wLayer ⟨0, hSpos⟩)) w)) z =
      if s = s_l then ((γ.remU killY β q s_l T₀ ω₀)ᵀ *ᵥ f) z else wLayer s z := by
    intro s z
    have hbwd_step : ∀ (a : Fin (numLayers d N)) (k : ℕ) (v : Tor d L → ℝ),
        bwd a (k + 1) v = (γ.remLayerMat β P ω₀ a)ᵀ *ᵥ (bwd (nextLayer a) k v) := fun a k v => by
      dsimp only [bwd]; rw [γ.remSegMatSeq_shift_one, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
    have hw0_eq : wLayer ⟨0, hSpos⟩ = bwd ⟨0, hSpos⟩ s_l.val f := by simp only [wLayer, Nat.zero_le, ite_true, Nat.sub_zero]
    rcases eq_or_ne s s_l with rfl | hs
    · rw [if_pos rfl]
      have htarget : (fun w => if hlt : s.val + 1 < numLayers d N then wLayer ⟨s.val + 1, hlt⟩ w
          else ((γ.remSeamMat killY q)ᵀ *ᵥ (wLayer ⟨0, hSpos⟩)) w) =
          bwd (nextLayer s) (numLayers d N - (s.val + 1)) ((γ.remSeamMat killY q)ᵀ *ᵥ (bwd ⟨0, hSpos⟩ s.val f)) := by
        funext w; by_cases hlt : s.val + 1 < numLayers d N
        · have hnotle : ¬ (s.val + 1 ≤ s.val) := by omega
          have hnx : nextLayer s = ⟨s.val + 1, hlt⟩ := by simp [nextLayer, hlt]
          simp only [dif_pos hlt, wLayer, if_neg hnotle, hnx]
        · have hsub0 : numLayers d N - (s.val + 1) = 0 := by have := s.isLt; omega
          simp [hlt, hw0_eq, hsub0, bwd, remSegMatSeq]
      rw [htarget, ← hbwd_step, show numLayers d N - (s.val + 1) + 1 = numLayers d N - s.val by have := s.isLt; omega]
      unfold remU bwd; simp only [P, Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    · simp only [hs, ite_false]
      by_cases hle : s.val ≤ s_l.val
      · have hlt_sl : s.val < s_l.val := by have : s.val ≠ s_l.val := fun h => hs (Fin.ext h); omega
        have hltS : s.val + 1 < numLayers d N := lt_of_le_of_lt hlt_sl s_l.isLt
        have hnx : nextLayer s = ⟨s.val + 1, hltS⟩ := by simp [nextLayer, hltS]
        have htarget : (fun w => if hlt : s.val + 1 < numLayers d N then wLayer ⟨s.val + 1, hlt⟩ w
            else ((γ.remSeamMat killY q)ᵀ *ᵥ (wLayer ⟨0, hSpos⟩)) w) =
            bwd (nextLayer s) (s_l.val - (s.val + 1)) f := by
          funext w; simp only [dif_pos hltS, wLayer, if_pos (show s.val + 1 ≤ s_l.val by omega), hnx]
        rw [htarget, ← hbwd_step, show s_l.val - (s.val + 1) + 1 = s_l.val - s.val by omega]
        simp only [wLayer, hle, ite_true, ite_false]
      · by_cases hltS : s.val + 1 < numLayers d N
        · have hnx : nextLayer s = ⟨s.val + 1, hltS⟩ := by simp [nextLayer, hltS]
          have htarget : (fun w => if hlt : s.val + 1 < numLayers d N then wLayer ⟨s.val + 1, hlt⟩ w
              else ((γ.remSeamMat killY q)ᵀ *ᵥ (wLayer ⟨0, hSpos⟩)) w) =
              bwd (nextLayer s) (numLayers d N - (s.val + 1))
                ((γ.remSeamMat killY q)ᵀ *ᵥ (bwd ⟨0, hSpos⟩ s_l.val f)) := by
            funext w; simp only [dif_pos hltS, wLayer, if_neg (show ¬ (s.val + 1 ≤ s_l.val) by omega), hnx]
          rw [htarget, ← hbwd_step, show numLayers d N - (s.val + 1) + 1 = numLayers d N - s.val by omega]
          simp only [wLayer, hle, ite_true, ite_false]
        · have hsub1 : numLayers d N - s.val = 1 := by have := s.isLt; omega
          have htarget : (fun w => if hlt : s.val + 1 < numLayers d N then wLayer ⟨s.val + 1, hlt⟩ w
              else ((γ.remSeamMat killY q)ᵀ *ᵥ (wLayer ⟨0, hSpos⟩)) w) =
              bwd (nextLayer s) 0 ((γ.remSeamMat killY q)ᵀ *ᵥ (bwd ⟨0, hSpos⟩ s_l.val f)) := by
            funext w; simp [hltS, hw0_eq, bwd, remSegMatSeq]
          rw [htarget, ← hbwd_step]; simp only [wLayer, hle, ite_false, hsub1]
  -- Evaluate `∑ u, MH (eqVH u) (eqVH v) * wFull u` for interior `Sum.inl (s, z)` and seam `Sum.inr (z, false)`:
  have hsum_single : ∀ (w : HoleV),
      (∑ u : HoleV, (if w.1 = u.1 then (1 : ℝ) else 0) * wFull u) = wFull w := fun w => by
    rw [Finset.sum_eq_single w]
    · simp
    · intro u _ hne; simp [show w.1 ≠ u.1 from fun h => hne (Subtype.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ w) h
  have hMH_wFull_inl : ∀ (s : Fin (numLayers d N)) (z : Tor d L) (hv : (Sum.inl (s, z) : VNet d L N) ∉ B₀),
      (∑ u : HoleV, MH (eqVH u) (eqVH ⟨Sum.inl (s, z), hv⟩) * wFull u) =
      if s = s_l then ((γ.remU killY β q s_l T₀ ω₀)ᵀ *ᵥ f) z else wLayer s z := by
    intro s z hv
    rw [← hwLayer_step s z]
    set v : HoleV := ⟨Sum.inl (s, z), hv⟩
    set target : Tor d L → ℝ := fun w =>
      if hlt : s.val + 1 < numLayers d N then wLayer ⟨s.val + 1, hlt⟩ w
      else ((γ.remSeamMat killY q)ᵀ *ᵥ (wLayer ⟨0, hSpos⟩)) w
    have hbase_w : ∀ (w : Tor d L) (hw : remBasePerm hd hN σ (Sum.inl (s, w)) ∉ B₀),
        wFull ⟨remBasePerm hd hN σ (Sum.inl (s, w)), hw⟩ = target w := by
      intro w hw; simp only [wFull, remBasePerm, Equiv.coe_fn_mk, target]
      by_cases hlt : s.val + 1 < numLayers d N
      · simp [hlt]
      · simp only [hlt, dite_false]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        rw [Finset.sum_eq_single (σ w)]
        · simp only [remSeamMat, σ, and_true, ite_mul, zero_mul]
        · intro a _ hne; dsimp only [σ] at hne; simp [remSeamMat, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    set jv := swOfVertex hL hd v.1
    set mz := mate (layerM hd s) z
    set Bs := γ.occAt s ∪ remBlockedAtLayer hL hd hN σ P s ω₀
    have hjv_free_iff : jv ∈ freeRem ↔ ¬ (z ∈ Bs ∨ mz ∈ Bs) :=
      rem_free_iff γ σ P ω₀ s z
    simp_rw [hMH_col v]
    have hRHS_sum : ((γ.remLayerMat β P ω₀ s)ᵀ *ᵥ target) z =
        ∑ w : Tor d L, γ.remLayerMat β P ω₀ s w z * target w := rfl
    by_cases hj : jv ∈ freeRem
    · have hnotB : ¬ (z ∈ Bs ∨ mz ∈ Bs) := hjv_free_iff.mp hj
      dsimp only [Bs, mz, σ] at hnotB
      have hswap_v : Equiv.swap (portA jv) (portB jv) v.1 = Sum.inl (s, mz) := by
        change Equiv.swap (portA (Sum.inl (edgeSwOf hL hd s z)))
          (portB (Sum.inl (edgeSwOf hL hd s z))) (Sum.inl (s, z)) = Sum.inl (s, mz)
        by_cases ha : isAnchor (layerM hd s) z = true
        · simp [edgeSwOf, ha, portA, portB, mz, mate]
        · simp [edgeSwOf, ha, portA, portB, mz, mate, stepT_prevT]
      have hbase_v : remBasePerm hd hN σ v.1 ∉ B₀ := by
        have hsw : remBasePerm hd hN σ v.1 = baseFull v.1 := by
          simp only [baseFull, remNetPerm, Equiv.Perm.mul_apply]; congr 1
          rw [← swAtom_self_eq_swPerm]; simp [swAtom, extRem, hj, jv]
        rw [hsw]; exact (hbase_mem_B0 v.1).not.mpr v.2
      have hbase_sw : remBasePerm hd hN σ (Equiv.swap (portA jv) (portB jv) v.1) ∉ B₀ := by
        have hv' : Equiv.swap (portA jv) (portB jv) v.1 ∉ B₀ := by
          rcases vertex_is_port hL hd v.1 with h1 | h1
          · rw [h1, Equiv.swap_apply_left]; exact hfree_portB ⟨jv, hj⟩
          · rw [h1, Equiv.swap_apply_right]; exact hfree_portA ⟨jv, hj⟩
        have hsw : remBasePerm hd hN σ (Equiv.swap (portA jv) (portB jv) v.1) =
            baseFull (Equiv.swap (portA jv) (portB jv) v.1) := by
          simp only [baseFull, remNetPerm, Equiv.Perm.mul_apply]; congr 1
          rw [← swAtom_self_eq_swPerm, remSwOfVertex_swap_self]; simp [swAtom, extRem, hj, jv]
        rw [hsw]; exact (hbase_mem_B0 _).not.mpr hv'
      simp only [show swOfVertex hL hd v.1 = jv from rfl, hj, ite_true]
      simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum_single ⟨remBasePerm hd hN σ v.1, hbase_v⟩,
          hsum_single ⟨remBasePerm hd hN σ (Equiv.swap (portA jv) (portB jv) v.1), hbase_sw⟩,
          hbase_w z hbase_v]
      have hw2 : wFull ⟨remBasePerm hd hN σ (Equiv.swap (portA jv) (portB jv) v.1), hbase_sw⟩ = target mz := by
        have h1 := hbase_w mz (hswap_v ▸ hbase_sw)
        convert h1 using 2; exact Subtype.ext (congrArg (remBasePerm hd hN σ) hswap_v)
      rw [hw2, hRHS_sum]
      have hswp : swProb β q jv = pEdge β N := rfl
      rw [hswp]; symm
      have hne : z ≠ mz := (mate_ne hL (layerM hd s) z).symm
      rw [← Finset.sum_subset (s₁ := {z, mz}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne]; unfold remLayerMat
        simp only [if_neg hnotB, if_neg hne.symm, ite_true]
        rw [if_pos (show mz = mate (layerM hd s) z from rfl)]
      · intro w _ hw; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        have hw' : w ≠ mate (layerM hd s) z := hw.2
        unfold remLayerMat; simp only [if_neg hnotB, if_neg hw.1, if_neg hw', zero_mul]
    · have hinB : z ∈ Bs ∨ mz ∈ Bs := by by_contra h; exact hj (hjv_free_iff.mpr h)
      dsimp only [Bs, mz, σ] at hinB
      have hbase_eq : baseFull v.1 = remBasePerm hd hN σ (Sum.inl (s, layerPerm hL hd ω₀ s z)) := by
        simp only [baseFull, remNetPerm, Equiv.Perm.mul_apply]; congr 1
        rw [← swAtom_self_eq_swPerm]
        have hbit : extRem (fun _ => false) jv = ω₀ jv := by simp [extRem, hj]
        change swAtom (extRem (fun _ => false)) jv (Sum.inl (s, z)) = _
        have : swAtom (extRem (fun _ => false)) jv (Sum.inl (s, z)) = swAtom ω₀ jv (Sum.inl (s, z)) := by
          unfold swAtom; rw [hbit]
        rw [this]; exact swAtom_self_eq_swPerm hL hd ω₀ (Sum.inl (s, z))
      simp only [show swOfVertex hL hd v.1 = jv from rfl, hj, ite_false]
      rw [hsum_single ⟨baseFull v.1, (hbase_mem_B0 v.1).not.mpr v.2⟩]
      have hw_eq : wFull ⟨baseFull v.1, (hbase_mem_B0 v.1).not.mpr v.2⟩ = target (layerPerm hL hd ω₀ s z) := by
        have h1 := hbase_w (layerPerm hL hd ω₀ s z) (hbase_eq ▸ (hbase_mem_B0 v.1).not.mpr v.2)
        convert h1 using 2; exact Subtype.ext hbase_eq
      rw [hw_eq, hRHS_sum]; symm
      rw [Finset.sum_eq_single (layerPerm hL hd ω₀ s z)]
      · unfold remLayerMat; simp only [if_pos hinB]; simp
      · intro w _ hne; unfold remLayerMat; simp only [if_pos hinB, if_neg hne, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hMH_wFull_seam : ∀ (z : Tor d L) (hv : (Sum.inr (z, false) : VNet d L N) ∉ B₀),
      (∑ u : HoleV, MH (eqVH u) (eqVH ⟨Sum.inr (z, false), hv⟩) * wFull u) =
      wFull ⟨Sum.inr (z, false), hv⟩ := by
    intro z hv; set v : HoleV := ⟨Sum.inr (z, false), hv⟩
    simp_rw [hMH_col v]
    have hnot_J0 : (Sum.inr z : SwIdx d L N hd) ∉ J₀ := by
      intro h; rcases (Finset.mem_filter.mp h).2 with h1 | h2
      · exact hv h1
      · apply hpin_not_B0 (v := Sum.inr (z, true))
        · apply Finset.mem_union_left; cases killY
          · exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩)
        · exact h2
    by_cases hz_vrem : z ∈ γ.vRem
    · have hjfree : (Sum.inr z : SwIdx d L N hd) ∈ freeRem := by
        rw [hfreeRem_iff]; intro h; rcases Finset.mem_union.mp h with h1 | h2
        · exact hnot_J0 h1
        · simp only [fixedSw, Finset.mem_union, Finset.mem_image] at h2
          rcases h2 with ⟨_, _, hc⟩ | ⟨z', hz', heq⟩
          · cases hc
          · exact (Finset.mem_sdiff.mp hz_vrem).2 ((Sum.inr.inj heq) ▸ hz')
      have hbase_v : remBasePerm hd hN σ (Sum.inr (z, false)) ∉ B₀ := by
        have hsw : remBasePerm hd hN σ (Sum.inr (z, false)) = baseFull (Sum.inr (z, false)) := by
          simp only [baseFull, remNetPerm, Equiv.Perm.mul_apply]; congr 1
          rw [← swAtom_self_eq_swPerm]; simp [swAtom, extRem, hjfree, swOfVertex]
        rw [hsw]; exact (hbase_mem_B0 _).not.mpr hv
      have hbase_sw : remBasePerm hd hN σ (Sum.inr (z, true)) ∉ B₀ := hpin_not_B0 (by
        apply Finset.mem_union_left; cases killY
        · exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩))
      have hswap_eq : Equiv.swap (portA (Sum.inr z : SwIdx d L N hd)) (portB (Sum.inr z : SwIdx d L N hd)) v.1 =
          Sum.inr (z, true) := by simp [v, portA, portB]
      simp only [show swOfVertex hL hd v.1 = Sum.inr z from rfl, hjfree, ite_true, hswap_eq]
      simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum_single ⟨remBasePerm hd hN σ (Sum.inr (z, false)), hbase_v⟩,
          hsum_single ⟨remBasePerm hd hN σ (Sum.inr (z, true)), hbase_sw⟩]
      have hswq : swProb (N := N) (hd := hd) β q (Sum.inr z : SwIdx d L N hd) = q := rfl
      rw [hswq]
      by_cases hy : killY = true ∧ z = y <;>
        simp only [v, remBasePerm, Equiv.coe_fn_mk, wFull, mul_zero, add_zero, hz_vrem,
          true_and, hy, not_true_eq_false, not_false_eq_true, and_false, ite_true, ite_false]
    · have hz_occ : z ∈ γ.occAfter := by simp [vRem] at hz_vrem; exact hz_vrem
      have hjnot : (Sum.inr z : SwIdx d L N hd) ∉ freeRem := by
        rw [hfreeRem_iff]; intro h; apply h; apply Finset.mem_union_right; simp [fixedSw, hz_occ]
      have hbase_eq : baseFull (Sum.inr (z, false)) = Sum.inr (z, true) := by
        simp only [baseFull, remNetPerm, Equiv.Perm.mul_apply, swPerm, Equiv.coe_fn_mk]
        have hbit : extRem (fun _ => false) (Sum.inr z) = true := by simp [extRem, hjnot, hω₀.2 z hz_occ]
        simp [hbit, remBasePerm]
      simp only [show swOfVertex hL hd v.1 = Sum.inr z from rfl, hjnot, ite_false]
      rw [hsum_single ⟨baseFull v.1, (hbase_mem_B0 v.1).not.mpr v.2⟩]
      have h0 : wFull ⟨baseFull v.1, (hbase_mem_B0 v.1).not.mpr v.2⟩ = 0 := by
        have h1 : (⟨baseFull v.1, (hbase_mem_B0 v.1).not.mpr v.2⟩ : HoleV).1 = Sum.inr (z, true) := hbase_eq
        unfold wFull; rw [h1]
      rw [h0]; simp [wFull, v, hz_vrem]
  -- Solve `indT ᵥ* BH + wQ ᵥ* QH = wQ` and identify `(indT ᵥ* HH) iz = (remUᵀ *ᵥ f) z`:
  let indT : Fin pC → ℝ := fun i => if (eqP.symm i).1 ∈ testPins s_l T₀ then 1 else 0
  let wQ : Fin qC → ℝ := fun k => wFull (eqVH.symm (Sum.inr k))
  have hwP : ∀ i : Fin pC, wFull (eqVH.symm (Sum.inl i)) = indT i := by
    intro i; change wFull ⟨(eqP.symm i).1, hpin_not_B0 (eqP.symm i).2⟩ = indT i
    rcases Finset.mem_union.mp (eqP.symm i).2 with hbase | hT
    · have hnotT : (eqP.symm i).1 ∉ testPins s_l T₀ :=
        Finset.disjoint_right.mp hT_disj_base hbase
      simp only [indT, hnotT, ite_false]
      by_cases hky : killY = false
      · simp only [hky, Bool.false_eq_true, ite_false] at hbase
        rcases Finset.mem_image.mp hbase with ⟨z, _, hz⟩; simp [wFull, ← hz]
      · have hky : killY = true := Bool.eq_true_of_not_eq_false hky
        simp only [hky, ite_true, step1BasePins, Finset.mem_union, Finset.mem_singleton] at hbase
        rcases hbase with hsoft | hy0
        · rcases Finset.mem_image.mp hsoft with ⟨z, _, hz⟩; simp [wFull, ← hz]
        · simp [wFull, hy0, hky]
    · rcases Finset.mem_image.mp hT with ⟨z, hz, heq⟩
      have hnot_ky : ¬ (killY = true ∧ s_l.val = 0 ∧ z = y) := by
        rintro ⟨hky, hs0, hzy⟩; subst z
        have hmem_base : (Sum.inl (s_l, y) : VNet d L N) ∈ (if killY then γ.step1BasePins else softPins d L N) := by
          simp only [hky, ite_true, step1BasePins, Finset.mem_union, Finset.mem_singleton]
          right; congr 2; exact Fin.ext hs0
        exact Finset.disjoint_left.mp hT_disj_base (Finset.mem_image.mpr ⟨y,hz,rfl⟩) hmem_base
      simp only [indT, if_pos hT]
      simp only [wFull, ← heq, hnot_ky, ite_false, wLayer, le_refl, Nat.sub_self,
        bwd, remSegMatSeq, Matrix.transpose_one, Matrix.one_mulVec]
      exact hfT z hz
  have hHarmQ : indT ᵥ* BH + wQ ᵥ* QH = wQ := by
    funext k
    set vk : HoleV := eqVH.symm (Sum.inr k)
    have hvk_notP : vk.1 ∉ P := (Finset.mem_sdiff.mp (eqQ.symm k).2).2
    have hsplit : (indT ᵥ* BH + wQ ᵥ* QH) k = ∑ u : HoleV, MH (eqVH u) (Sum.inr k) * wFull u := by
      simp only [Pi.add_apply, Matrix.vecMul, dotProduct]
      rw [← Equiv.sum_comp eqVH.symm (fun u => MH (eqVH u) (Sum.inr k) * wFull u), Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) ?_ ?_
      · apply Finset.sum_congr rfl; intro i _
        exact (mul_comm _ _).trans (congrArg₂ (· * ·)
          (congrArg (fun a => MH a (Sum.inr k)) (eqVH.apply_symm_apply (Sum.inl i)).symm) (hwP i).symm)
      · apply Finset.sum_congr rfl; intro r _
        exact (mul_comm _ _).trans (congrArg (· * wFull (eqVH.symm (Sum.inr r)))
          (congrArg (fun a => MH a (Sum.inr k)) (eqVH.apply_symm_apply (Sum.inr r)).symm))
    rw [hsplit]
    cases hv1 : vk.1 with
    | inl sz =>
      rcases sz with ⟨s, z⟩
      have hveq : vk = ⟨Sum.inl (s, z), hv1 ▸ vk.2⟩ := Subtype.ext hv1
      have harg : (Sum.inr k : Fin pC ⊕ Fin qC) = eqVH ⟨Sum.inl (s, z), hv1 ▸ vk.2⟩ :=
        (eqVH.apply_symm_apply (Sum.inr k)).symm.trans (congrArg eqVH hveq)
      have hsum_eq : (∑ u : HoleV, MH (eqVH u) (Sum.inr k) * wFull u) =
          ∑ u : HoleV, MH (eqVH u) (eqVH ⟨Sum.inl (s, z), hv1 ▸ vk.2⟩) * wFull u :=
        Finset.sum_congr rfl (fun u _ => congrArg (· * _) (congrArg (MH _) harg))
      rw [hsum_eq, hMH_wFull_inl]
      have hnot_ky : ¬ (killY = true ∧ s.val = 0 ∧ z = y) := by
        rintro ⟨hky, hs0, hzy⟩; subst z
        apply hvk_notP; rw [hv1]; apply Finset.mem_union_left
        simp only [hky, ite_true, step1BasePins, Finset.mem_union, Finset.mem_singleton]
        right; congr 2; exact Fin.ext hs0
      rcases eq_or_ne s s_l with rfl | hs
      · have hznot : z ∉ T₀ := fun hz =>
          hvk_notP (hv1.symm ▸ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, hz, rfl⟩))
        rw [if_pos rfl]; rw [← hfoff z hznot]
        change f z = wFull vk; rw [hveq]
        simp [wFull, hnot_ky, wLayer, bwd, remSegMatSeq]
      · simp only [hs, ite_false]
        change wLayer s z = wFull vk; rw [hveq]; simp [wFull, hnot_ky]
    | inr zb =>
      rcases zb with ⟨z, b⟩; cases b with
      | false =>
        have hveq : vk = ⟨Sum.inr (z, false), hv1 ▸ vk.2⟩ := Subtype.ext hv1
        have harg : (Sum.inr k : Fin pC ⊕ Fin qC) = eqVH ⟨Sum.inr (z, false), hv1 ▸ vk.2⟩ :=
          (eqVH.apply_symm_apply (Sum.inr k)).symm.trans (congrArg eqVH hveq)
        have hsum_eq : (∑ u : HoleV, MH (eqVH u) (Sum.inr k) * wFull u) =
            ∑ u : HoleV, MH (eqVH u) (eqVH ⟨Sum.inr (z, false), hv1 ▸ vk.2⟩) * wFull u :=
          Finset.sum_congr rfl (fun u _ => congrArg (· * _) (congrArg (MH _) harg))
        rw [hsum_eq, hMH_wFull_seam]; exact congrArg wFull hveq.symm
      | true =>
        exfalso; apply hvk_notP; rw [hv1]; apply Finset.mem_union_left
        cases killY
        · exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩)
  have hwQ_sol : wQ = indT ᵥ* (BH * (1 - QH)⁻¹) := by
    have hsub : wQ ᵥ* (1 - QH) = indT ᵥ* BH := by
      rw [Matrix.vecMul_sub, Matrix.vecMul_one]
      have h := congrArg (fun v => v - wQ ᵥ* QH) hHarmQ.symm
      simpa [add_sub_cancel_right] using h
    calc wQ = wQ ᵥ* 1 := (Matrix.vecMul_one wQ).symm
      _ = wQ ᵥ* ((1 - QH) * (1 - QH)⁻¹) := by rw [Matrix.mul_nonsing_inv (1 - QH) (isUnit_iff_ne_zero.mpr hdetPos.ne')]
      _ = (wQ ᵥ* (1 - QH)) ᵥ* (1 - QH)⁻¹ := (Matrix.vecMul_vecMul _ _ _).symm
      _ = (indT ᵥ* BH) ᵥ* (1 - QH)⁻¹ := by rw [hsub]
      _ = indT ᵥ* (BH * (1 - QH)⁻¹) := Matrix.vecMul_vecMul _ _ _
  have hindT_HH : ∀ (z : Tor d L) (hz : z ∈ T₀),
      let iz := eqP ⟨Sum.inl (s_l, z), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, hz, rfl⟩)⟩
      (indT ᵥ* HH) iz = ((γ.remU killY β q s_l T₀ ω₀)ᵀ *ᵥ f) z := by
    intro z hz iz
    rw [show (indT ᵥ* HH) iz = (indT ᵥ* AH + wQ ᵥ* CH) iz by
      dsimp only [HH]; rw [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, ← hwQ_sol]]
    set vz : HoleV := eqVH.symm (Sum.inl iz)
    have hvz1 : vz.1 = Sum.inl (s_l, z) := by simp [vz, eqVH, iz]
    have hsplit : (indT ᵥ* AH + wQ ᵥ* CH) iz = ∑ u : HoleV, MH (eqVH u) (Sum.inl iz) * wFull u := by
      simp only [Pi.add_apply, Matrix.vecMul, dotProduct]
      rw [← Equiv.sum_comp eqVH.symm (fun u => MH (eqVH u) (Sum.inl iz) * wFull u), Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) ?_ ?_
      · apply Finset.sum_congr rfl; intro i _
        exact (mul_comm _ _).trans (congrArg₂ (· * ·)
          (congrArg (fun a => MH a (Sum.inl iz)) (eqVH.apply_symm_apply (Sum.inl i)).symm) (hwP i).symm)
      · apply Finset.sum_congr rfl; intro r _
        exact (mul_comm _ _).trans (congrArg (· * wFull (eqVH.symm (Sum.inr r)))
          (congrArg (fun a => MH a (Sum.inl iz)) (eqVH.apply_symm_apply (Sum.inr r)).symm))
    rw [hsplit]
    have harg : (Sum.inl iz : Fin pC ⊕ Fin qC) = eqVH ⟨Sum.inl (s_l, z), hvz1 ▸ vz.2⟩ :=
      (eqVH.apply_symm_apply (Sum.inl iz)).symm.trans (congrArg eqVH (Subtype.ext hvz1))
    have hsum_eq : (∑ u : HoleV, MH (eqVH u) (Sum.inl iz) * wFull u) =
        ∑ u : HoleV, MH (eqVH u) (eqVH ⟨Sum.inl (s_l, z), hvz1 ▸ vz.2⟩) * wFull u :=
      Finset.sum_congr rfl (fun u _ => congrArg (· * _) (congrArg (MH _) harg))
    rw [hsum_eq, hMH_wFull_inl]; simp
  -- Connect fiber next-pin probabilities to `Z * HH`:
  have hnext_eq_HH : ∀ (z w : Tor d L) (hz : z ∈ T₀) (hw : w ∈ T₀),
      let iz := eqP ⟨Sum.inl (s_l, z), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, hz, rfl⟩)⟩
      let iw := eqP ⟨Sum.inl (s_l, w), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩)⟩
      γ.remProb β q (fun ω => remExposureOf hL hd hN σ P ω = remExposureOf hL hd hN σ P ω₀ ∧
        remNextPinV hL hd hN σ P ω (Sum.inl (s_l, z)) = Sum.inl (s_l, w)) = Z * HH iw iz := by
    intro z w hz hw iz iw
    have hLHS : γ.remProb β q (fun ω => remExposureOf hL hd hN σ P ω = remExposureOf hL hd hN σ P ω₀ ∧
        remNextPinV hL hd hN σ P ω (Sum.inl (s_l, z)) = Sum.inl (s_l, w)) =
        massUsed * ∑ ωf : Fin mF → Bool, if goodH ωf then massH ωf *
          (if remNextPinV hL hd hN σ P (extRem ωf) (Sum.inl (s_l, z)) = Sum.inl (s_l, w) then 1 else 0)
        else 0 := by
      have hf := hfiber_sum (fun ω => if remNextPinV hL hd hN σ P ω (Sum.inl (s_l, z)) = Sum.inl (s_l, w) then 1 else 0)
      rw [← hf]; unfold remProb; apply Finset.sum_congr rfl; intro ω _
      by_cases h1 : remExposureOf hL hd hN σ P ω = remExposureOf hL hd hN σ P ω₀ <;>
        by_cases h2 : remNextPinV hL hd hN σ P ω (Sum.inl (s_l, z)) = Sum.inl (s_l, w) <;> simp [h1, h2]
    rw [hLHS, hZ_eq, mul_assoc]; congr 1; rw [hZH_HH iw iz]
    apply Finset.sum_congr rfl; intro ωf _
    by_cases hg : goodH ωf
    · simp only [hg, ite_true]; congr 1
      have hzP : (Sum.inl (s_l, z) : VNet d L N) ∈ P :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
      set vz : HoleV := ⟨Sum.inl (s_l, z), hpin_not_B0 hzP⟩
      have hvz_eq : eqVH vz = Sum.inl iz := by simp [eqVH, vz, hzP, iz]
      have hiff_hit : ∀ k : ℕ, (∃ i, ((netH ωf : _ → _)^[k]) (Sum.inl iz) = Sum.inl i) ↔
          ((remNetPerm hL hd hN σ (extRem ωf) : _ → _)^[k]) (Sum.inl (s_l, z)) ∈ P := fun k => by
        rw [← hvz_eq, ← hnetH_iter ωf k vz]
        cases ((netH ωf : _ → _)^[k]) (eqVH vz) with
        | inl i => simp [eqVH, (eqP.symm i).2]
        | inr r => simp [eqVH, (Finset.mem_sdiff.mp (eqQ.symm r).2).2]
      set l1 := (List.range (pC + qC + 1)).filter (fun k => decide (0 < k ∧ ∃ i : Fin pC,
        ((netH ωf : _ → _)^[k]) (Sum.inl iz) = Sum.inl i))
      set k1 := l1.headD (pC + qC)
      set k2 := remHitStep hL hd hN σ P (extRem ωf) (Sum.inl (s_l, z))
      have hk_eq : k1 = k2 := by
        have h2spec := remHitStep_spec hL hd hN σ P (extRem ωf) hzP
        obtain ⟨hc1, hc2, hc3, _⟩ := cycleLen_spec (netH ωf) (Sum.inl iz)
        have hcard_sum : Fintype.card (Fin pC ⊕ Fin qC) = pC + qC := by simp
        have hm1 : ∀ k, k ∈ l1 ↔ k ≤ pC + qC ∧ 0 < k ∧ ∃ i, ((netH ωf : _ → _)^[k]) (Sum.inl iz) = Sum.inl i :=
          fun k => by simp [l1]
        have hmem_cy : cycleLen (netH ωf) (Sum.inl iz) ∈ l1 := (hm1 _).mpr ⟨hcard_sum ▸ hc2, hc1, iz, hc3⟩
        have hpw : l1.Pairwise (· < ·) := List.pairwise_lt_range.filter _
        have hk1_sp : k1 ∈ l1 ∧ ∀ k ∈ l1, k1 ≤ k := by
          change l1.headD _ ∈ l1 ∧ ∀ t ∈ l1, l1.headD _ ≤ t
          generalize l1 = L at hmem_cy hpw ⊢
          cases L with
          | nil => simp at hmem_cy
          | cons a as =>
            simp only [List.headD_cons, List.mem_cons, true_or, true_and]
            rintro b (rfl | hb) <;> [exact le_rfl; exact ((List.pairwise_cons.mp hpw).1 b hb).le]
        obtain ⟨_, hk1_pos, hk1_hit⟩ := (hm1 k1).mp hk1_sp.1
        apply le_antisymm
        · by_cases hle : k2 ≤ pC + qC
          · exact hk1_sp.2 k2 ((hm1 k2).mpr ⟨hle, h2spec.1, (hiff_hit k2).mpr h2spec.2.2.1⟩)
          · have hck1 : k1 ≤ pC + qC := ((hm1 k1).mp hk1_sp.1).1; omega
        · exact h2spec.2.2.2 k1 hk1_pos ((hiff_hit k1).mp hk1_hit)
      have hval_iff : remNextPinV hL hd hN σ P (extRem ωf) (Sum.inl (s_l, z)) = Sum.inl (s_l, w) ↔
          ((netH ωf : _ → _)^[k1]) (Sum.inl iz) = Sum.inl iw := by
        change ((remNetPerm hL hd hN σ (extRem ωf) : _ → _)^[k2]) (Sum.inl (s_l, z)) = Sum.inl (s_l, w) ↔ _
        rw [← hk_eq, ← hvz_eq, ← hnetH_iter ωf k1 vz]
        constructor
        · intro h; exact eqVH.symm.injective (Subtype.ext (by simpa [eqVH, iw] using h))
        · intro h; rw [h]; simp [eqVH, iw]
      exact ite_eq_ite_of_iff hval_iff (fun _ => rfl) (fun _ => rfl)
    · simp [hg]
  -- Assemble the sum over `z ∈ T₀`:
  have hLHS_sum : (∑ z ∈ T₀, γ.remProb β q (fun ω =>
      remExposureOf hL hd hN σ P ω = remExposureOf hL hd hN σ P ω₀ ∧
      remNextPinV hL hd hN σ P ω (Sum.inl (s_l, z)) ∈ testPins s_l T₀)) =
      ∑ z ∈ T₀, Z * ((γ.remU killY β q s_l T₀ ω₀)ᵀ *ᵥ f) z := by
    apply Finset.sum_congr rfl; intro z hz
    rw [← hindT_HH z hz]
    have hsplit : γ.remProb β q (fun ω =>
        remExposureOf hL hd hN σ P ω = remExposureOf hL hd hN σ P ω₀ ∧
        remNextPinV hL hd hN σ P ω (Sum.inl (s_l, z)) ∈ testPins s_l T₀) =
        ∑ w ∈ T₀, γ.remProb β q (fun ω =>
          remExposureOf hL hd hN σ P ω = remExposureOf hL hd hN σ P ω₀ ∧
          remNextPinV hL hd hN σ P ω (Sum.inl (s_l, z)) = Sum.inl (s_l, w)) := by
      unfold remProb; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro ω _
      by_cases h1 : remExposureOf hL hd hN σ P ω = remExposureOf hL hd hN σ P ω₀
      · by_cases h2 : remNextPinV hL hd hN σ P ω (Sum.inl (s_l, z)) ∈ testPins s_l T₀
        · rcases Finset.mem_image.mp h2 with ⟨w₀, hw₀, heq⟩
          rw [Finset.sum_eq_single w₀]
          · simp [h1, h2, heq]
          · intro w _ hne
            have hne' : remNextPinV hL hd hN σ P ω (Sum.inl (s_l, z)) ≠ Sum.inl (s_l, w) := by
              rw [← heq]; intro h; injection h with h'; exact hne (Prod.mk.inj h').2.symm
            simp [hne']
          · intro h; exact absurd hw₀ h
        · simp only [h1, h2, and_false, ite_false]; symm; apply Finset.sum_eq_zero; intro w hw
          have hne : remNextPinV hL hd hN σ P ω (Sum.inl (s_l, z)) ≠ Sum.inl (s_l, w) :=
            fun h => h2 (h ▸ Finset.mem_image.mpr ⟨w, hw, rfl⟩)
          simp [hne]
      · simp [h1]
    rw [hsplit]
    set iz := eqP ⟨Sum.inl (s_l, z), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, hz, rfl⟩)⟩
    have hsum_w : (∑ w ∈ T₀, γ.remProb β q (fun ω =>
        remExposureOf hL hd hN σ P ω = remExposureOf hL hd hN σ P ω₀ ∧
        remNextPinV hL hd hN σ P ω (Sum.inl (s_l, z)) = Sum.inl (s_l, w))) =
        Z * ∑ w ∈ T₀.attach, HH (eqP ⟨Sum.inl (s_l, w.1),
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w.1, w.2, rfl⟩)⟩) iz := by
      rw [Finset.mul_sum, ← Finset.sum_attach T₀]; apply Finset.sum_congr rfl; intro w _
      exact hnext_eq_HH z w.1 hz w.2
    rw [hsum_w]; congr 1
    simp only [Matrix.vecMul, dotProduct]
    rw [← Equiv.sum_comp eqP (fun i => indT i * HH i iz)]
    have hterm : ∀ i : {v : VNet d L N // v ∈ P}, indT (eqP i) * HH (eqP i) iz =
        if i.1 ∈ testPins s_l T₀ then HH (eqP i) iz else 0 := fun i => by simp [indT]
    simp_rw [hterm, ← Finset.sum_filter]
    refine Finset.sum_nbij (fun w => ⟨Sum.inl (s_l, w.1),
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w.1, w.2, rfl⟩)⟩) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro w _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨w.1, w.2, rfl⟩⟩
    · intro a _ b _ h; have h1 := congrArg Subtype.val h; injection h1 with h2
      exact Subtype.ext (Prod.mk.inj h2).2
    · intro i hi; rcases Finset.mem_image.mp (Finset.mem_filter.mp hi).2 with ⟨w, hw, heq⟩
      exact ⟨⟨w, hw⟩, Finset.mem_attach _ _, Subtype.ext heq⟩
  rw [hLHS_sum, ← Finset.mul_sum]; congr 1
  rw [ipT_mulVec]; unfold ipT etaT; symm
  have hfilt : (Finset.univ.filter (fun z : Tor d L => z ∈ T₀)) = T₀ := by ext z; simp
  simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, hfilt]

set_option maxHeartbeats 700000 in
/-- Master Unified Section 2 Energy Identity `(6)` for the Remaining Network (covers BOTH Step 1 & Step 2!). -/
theorem rem_energy_identity_eq6 (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (killY : Bool)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s_l : Fin (numLayers d N)) (T₀ : Finset (Tor d L))
    (hT_disj_base : Disjoint (testPins s_l T₀) (if killY then γ.step1BasePins else softPins d L N)) :
    let σ := Equiv.swap x y
    let P := γ.remPinP killY s_l T₀
    (∑ z ∈ T₀, γ.remProb β q (fun ω =>
      remNextPinV hL hd hN σ P ω (Sum.inl (s_l, z)) ∈ testPins s_l T₀)) =
    γ.remExp β q (fun ω => ipT (γ.remU killY β q s_l T₀ ω *ᵥ etaT T₀) (etaT T₀)) +
    γ.remExp β q (fun ω => ipT (γ.remU killY β q s_l T₀ ω *ᵥ etaT T₀)
      (γ.remKilledF killY hβ hq0 hq1 s_l T₀ ω - etaT T₀)) +
    γ.remExp β q (fun ω => ipT ((γ.remU killY β q s_l T₀ ω)ᵀ *ᵥ etaT T₀)
      (γ.remKilledF killY hβ hq0 hq1 s_l T₀ ω - etaT T₀)) -
    γ.remExp β q (fun ω => remDirichlet (γ.remU killY β q s_l T₀ ω)
      (γ.remKilledF killY hβ hq0 hq1 s_l T₀ ω - etaT T₀)) := by
  intro σ P
  set EImg := (Finset.univ.filter (fun ω => γ.isRemCfg ω)).image (remExposureOf hL hd hN σ P)
  have hLHS : (∑ z ∈ T₀, γ.remProb β q (fun ω =>
      remNextPinV hL hd hN σ P ω (Sum.inl (s_l, z)) ∈ testPins s_l T₀)) =
      ∑ e ∈ EImg, ∑ z ∈ T₀, γ.remProb β q (fun ω =>
        remExposureOf hL hd hN σ P ω = e ∧
        remNextPinV hL hd hN σ P ω (Sum.inl (s_l, z)) ∈ testPins s_l T₀) := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro z _
    unfold remProb; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro ω _
    by_cases hrem : γ.isRemCfg ω
    · rw [Finset.sum_eq_single (remExposureOf hL hd hN σ P ω)]
      · by_cases h : remNextPinV hL hd hN σ P ω (Sum.inl (s_l, z)) ∈ testPins s_l T₀ <;> simp [h]
      · intro e _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_image.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrem⟩, rfl⟩) h
    · simp only [remMass, hrem, ite_false, ite_self]; symm
      exact Finset.sum_eq_zero (fun _ _ => by simp)
  have hRHS_ip : γ.remExp β q (fun ω =>
      ipT (γ.remU killY β q s_l T₀ ω *ᵥ etaT T₀) (γ.remKilledF killY hβ hq0 hq1 s_l T₀ ω)) =
      ∑ e ∈ EImg, ∑ ω : SwCfg d L N hd,
        if remExposureOf hL hd hN σ P ω = e then
          γ.remMass β q ω * ipT (γ.remU killY β q s_l T₀ ω *ᵥ etaT T₀)
            (γ.remKilledF killY hβ hq0 hq1 s_l T₀ ω)
        else 0 := by
    unfold remExp; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro ω _
    by_cases hrem : γ.isRemCfg ω
    · rw [Finset.sum_eq_single (remExposureOf hL hd hN σ P ω)]
      · simp
      · intro e _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_image.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrem⟩, rfl⟩) h
    · simp only [remMass, hrem, ite_false, zero_mul]; symm
      exact Finset.sum_eq_zero (fun _ _ => by simp)
  have hmain : (∑ z ∈ T₀, γ.remProb β q (fun ω =>
      remNextPinV hL hd hN σ P ω (Sum.inl (s_l, z)) ∈ testPins s_l T₀)) =
      γ.remExp β q (fun ω => ipT (γ.remU killY β q s_l T₀ ω *ᵥ etaT T₀)
        (γ.remKilledF killY hβ hq0 hq1 s_l T₀ ω)) := by
    rw [hLHS, hRHS_ip]; apply Finset.sum_congr rfl; intro e he
    rcases Finset.mem_image.mp he with ⟨ω₀, hω₀f, rfl⟩
    have hω₀ := (Finset.mem_filter.mp hω₀f).2
    rw [γ.rem_fiber_return_eq_ip_Uf killY hβ hq0 hq1 s_l T₀ hT_disj_base ω₀ hω₀]
    unfold remProb; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro ω _
    by_cases hrem : γ.isRemCfg ω
    · by_cases hexp : remExposureOf hL hd hN σ P ω = remExposureOf hL hd hN σ P ω₀
      · obtain ⟨hU, hf⟩ := γ.remU_and_killedF_eq_of_exposure killY hβ hq0 hq1 s_l T₀ hrem hω₀ hexp
        dsimp only [σ, P] at hexp ⊢
        simp [hexp, hU, hf]
      · dsimp only [σ, P] at hexp ⊢
        simp [hexp]
    · simp [remMass, hrem]
  rw [hmain]; unfold remExp
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro ω _
  have heq6 := (γ.remKilledF_spec killY hβ hq0 hq1 s_l T₀ ω).2.2.2.2
  linarith only [congrArg (γ.remMass β q ω * ·) heq6]

end GoodTraj

end
end TothOCW
