import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingSwitches

namespace TothOCW
open Finset BigOperators Matrix
open scoped Classical Matrix
noncomputable section

namespace GoodTraj

variable {d L N j : ℕ} [NeZero L] {hL : Even L} {hd : 0 < d} {hN : 0 < N}
variable {x y : Tor d L} {M' K_jump : ℕ}

set_option maxHeartbeats 700000 in
/-- Step 1 simultaneous avoidance bound `(5)` for ANY slice `s_l` and nonempty `F ⊆ Tor d L`
(no time-shift invariance needed!). -/
theorem remProb_blocked_le_returnRateStep1_pow (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s_l : Fin (numLayers d N)) (F : Finset (Tor d L)) (hF : F.Nonempty) :
    γ.remProb β q (fun ω => F ⊆ γ.remBlockedEAt s_l ω) ≤
      (γ.remReturnRateStep1 β q s_l F) ^ F.card := by
  set σ := Equiv.swap x y
  -- If `F` hits the permanent pin `(0, y)` (at `s_l = 0`) or `occAt γ s_l`, the LHS is 0!
  by_cases hhit_base : ∃ z ∈ F, Sum.inl (s_l, z) ∈ γ.step1BasePins
  · have hzero : γ.remProb β q (fun ω => F ⊆ γ.remBlockedEAt s_l ω) = 0 := by
      unfold remProb; apply Finset.sum_eq_zero; intro ω _
      have hnot : ¬ (F ⊆ γ.remBlockedEAt s_l ω) := by
        intro hsub; rcases hhit_base with ⟨z, hzF, hzP⟩
        have hzblk := (Finset.mem_filter.mp (Finset.mem_filter.mp (hsub hzF)).2).2 0
        simpa using hzblk hzP
      simp [hnot]
    rw [hzero]
    exact pow_nonneg (div_nonneg (Finset.sum_nonneg (fun z _ => γ.remProb_nonneg hβ hq0 hq1 _))
      (Nat.cast_nonneg _)) _
  push Not at hhit_base
  -- Apply `TothSwitchPathEntropyAndAvoidance` directly to the free switches `γ.freeSw`!
  set nV := Fintype.card (VNet d L N)
  set nSw := γ.freeSw.card
  set eV : VNet d L N ≃ Fin nV := Fintype.equivFin (VNet d L N)
  set eSw : γ.freeSw ≃ Fin nSw := Fintype.equivFinOfCardEq (Fintype.card_coe γ.freeSw)
  -- Fixed base permutation = `remBasePerm σ * swPerm (extendFree (fun _ => false))`:
  set ω_base : SwCfg d L N hd := γ.extendFree (fun _ => false)
  set baseV : Equiv.Perm (VNet d L N) := remNetPerm hL hd hN σ ω_base
  set baseF : Equiv.Perm (Fin nV) := eV.permCongr baseV
  set aF : Fin nSw → Fin nV := fun i => eV (portA (eSw.symm i).1)
  set bF : Fin nSw → Fin nV := fun i => eV (portB (eSw.symm i).1)
  set pF : Fin nSw → ℝ := fun i => swProb β q (eSw.symm i).1
  set Pfull : Finset (VNet d L N) := γ.step1BasePins ∪ testPins s_l F
  set PF : Finset (Fin nV) := Pfull.map eV.toEmbedding
  set TF : Finset (Fin nV) := (testPins s_l F).map eV.toEmbedding
  have hinj : Function.Injective (fun z : Fin nSw × Bool => if z.2 then bF z.1 else aF z.1) := by
    rintro ⟨j₁, c₁⟩ ⟨j₂, c₂⟩ h
    have h' : (fun z : SwIdx d L N hd × Bool => if z.2 then portB z.1 else portA z.1)
        ((eSw.symm j₁).1, c₁) =
        (fun z : SwIdx d L N hd × Bool => if z.2 then portB z.1 else portA z.1)
        ((eSw.symm j₂).1, c₂) := by
      apply eV.injective; cases c₁ <;> cases c₂ <;> simpa [aF, bF] using h
    have hpair := ports_injective (L := L) (N := N) hL hd h'
    exact Prod.ext (eSw.symm.injective (Subtype.ext (congrArg Prod.fst hpair))) (Prod.mk.inj hpair).2
  have hpF : ∀ i, 0 ≤ pF i ∧ pF i ≤ 1 := fun i => swProb_mem_Icc hβ hN hq0 hq1 (eSw.symm i).1
  have hsub : TF ⊆ PF := Finset.map_subset_map.mpr Finset.subset_union_right
  have hmain := Conjectures.EdgePublic.TothSwitchPathEntropyAndAvoidance
    nV nSw baseF aF bF pF PF TF hinj hpF hsub
  obtain ⟨_, _, _, _, hAvoid, hBound⟩ := hmain
  -- Connect `u : Fin nSw → Bool` with `ω = extendFree (u ∘ eSw)`:
  let cfgOf (u : Fin nSw → Bool) : SwCfg d L N hd := γ.extendFree (fun i => u (eSw i))
  have hperm_swap : ∀ (v₁ v₂ : VNet d L N),
      eV.permCongr (Equiv.swap v₁ v₂) = Equiv.swap (eV v₁) (eV v₂) := by
    intro v₁ v₂; ext z; obtain ⟨w, rfl⟩ := eV.surjective z
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.swap_apply_def]
    by_cases h1 : w = v₁
    · subst h1; simp
    · by_cases h2 : w = v₂
      · subst h2; simp [h1, eV.injective.ne h1]
      · simp [h1, h2, eV.injective.ne h1, eV.injective.ne h2]
  have hperm_prod : ∀ (ls : List (Equiv.Perm (VNet d L N))),
      eV.permCongr ls.prod = (ls.map eV.permCongr).prod := by
    intro ls; induction ls with
    | nil => ext z; simp
    | cons f tl ih => simp [Equiv.permCongr_mul, ih]
  have hsw_diff : ∀ u : Fin nSw → Bool,
      swPerm hL hd ω_base *
        ((List.finRange nSw).map (fun i =>
          if u i then Equiv.swap (portA (eSw.symm i).1) (portB (eSw.symm i).1) else 1)).prod =
      swPerm hL hd (cfgOf u) := by
    intro u
    let idx : Fin nSw → SwIdx d L N hd := fun i => (eSw.symm i).1
    let l := (List.finRange nSw).map idx
    have hi : Function.Injective idx := fun _ _ h => eSw.symm.injective (Subtype.ext h)
    have hm : ∀ i, i ∈ l ↔ i ∈ γ.freeSw := by
      intro i
      constructor
      · intro h; obtain ⟨k,_,rfl⟩ := List.mem_map.mp h; exact (eSw.symm k).2
      · intro h
        exact List.mem_map.mpr ⟨eSw ⟨i,h⟩, List.mem_finRange _, by simp [idx]⟩
    have hp := switch_product_base hL hd ω_base (cfgOf u) l ((List.nodup_finRange nSw).map hi)
      (fun i h => by simp [ω_base, extendFree, (hm i).mp h])
      (fun i h => by simp [ω_base, cfgOf, extendFree, mt (hm i).mpr h])
    have hs : (l.map (swAtom (cfgOf u))) = (List.finRange nSw).map (fun i =>
          if u i then Equiv.swap (portA (eSw.symm i).1) (portB (eSw.symm i).1) else 1) := by
      unfold l; rw [List.map_map]; apply List.map_congr_left; intro i _
      simp [idx, swAtom, cfgOf, extendFree, (eSw.symm i).2]
    rwa [hs] at hp
  have hnet : ∀ u : Fin nSw → Bool,
      baseF * ((List.finRange nSw).map (fun i => if u i then Equiv.swap (aF i) (bF i) else 1)).prod =
      eV.permCongr (remNetPerm hL hd hN σ (cfgOf u)) := by
    intro u
    have hmap : (List.finRange nSw).map (fun i => if u i then Equiv.swap (aF i) (bF i) else 1) =
        ((List.finRange nSw).map (fun i =>
          if u i then Equiv.swap (portA (eSw.symm i).1) (portB (eSw.symm i).1) else 1)).map eV.permCongr := by
      rw [List.map_map]; apply List.map_congr_left; intro i _
      dsimp only [Function.comp_apply, aF, bF]
      split_ifs
      · exact (hperm_swap _ _).symm
      · ext z; simp
    rw [hmap, ← hperm_prod, ← Equiv.permCongr_mul]
    congr 1; unfold baseV remNetPerm; rw [mul_assoc, hsw_diff u]
  -- Match LHS probability with `avoidProb` and RHS average with `remReturnRateStep1`:
  have hmass_eq : ∀ u : Fin nSw → Bool,
      (∏ i : Fin nSw, if u i then pF i else 1 - pF i) = γ.remMass β q (cfgOf u) := by
    intro u
    have hrem := γ.isRemCfg_extendFree (fun i => u (eSw i))
    simp only [remMass, cfgOf, hrem, ite_true]
    rw [← Finset.prod_coe_sort γ.freeSw]
    symm; refine Fintype.prod_equiv eSw _ _ (fun i => ?_)
    have heq : (eSw.symm (eSw i)).1 = i.1 := by simp
    simp [extendFree, i.2, pF, heq]
  have hsum_rem : ∀ g : SwCfg d L N hd → ℝ,
      (∑ ω : SwCfg d L N hd, γ.remMass β q ω * g ω) =
      ∑ u : Fin nSw → Bool, (∏ i : Fin nSw, if u i then pF i else 1 - pF i) * g (cfgOf u) := by
    intro g
    rw [← Finset.sum_filter_of_ne (p := fun ω => γ.isRemCfg ω) (fun ω _ hne => by
      by_contra hn; exact hne (by simp [remMass, hn]))]
    refine Finset.sum_bij (fun ω _ => fun i : Fin nSw => ω (eSw.symm i).1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ω₁ h1 ω₂ h2 heq
      rw [← γ.extendFree_eq_of_isRemCfg (Finset.mem_filter.mp h1).2,
          ← γ.extendFree_eq_of_isRemCfg (Finset.mem_filter.mp h2).2]
      congr 1; funext i
      have h := congrFun heq (eSw i); simpa using h
    · intro u _
      refine ⟨cfgOf u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, γ.isRemCfg_extendFree _⟩, ?_⟩
      funext i; simp [cfgOf, extendFree, (eSw.symm i).2]
    · intro ω hω
      have hcfg : cfgOf (fun i => ω (eSw.symm i).1) = ω := by
        simpa [cfgOf] using γ.extendFree_eq_of_isRemCfg (Finset.mem_filter.mp hω).2
      rw [hmass_eq, hcfg]
  have hTF_card : TF.card = F.card := by
    rw [Finset.card_map, testPins, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2)]
  -- Match LHS (`F ⊆ remBlockedEAt s_l`) with `∀ v ∈ TF, ∀ k, perm^[k] v ∉ PF \ TF`:
  have hlhs_eq : γ.remProb β q (fun ω => F ⊆ γ.remBlockedEAt s_l ω) =
      ∑ u : Fin nSw → Bool,
        if ∀ v ∈ TF, ∀ k : ℕ,
            ((⇑(baseF * ((List.finRange nSw).map (fun i => if u i then Equiv.swap (aF i) (bF i) else 1)).prod))^[k]) v ∉ PF \ TF

        then ∏ i : Fin nSw, if u i then pF i else 1 - pF i else 0 := by
    have h1 : γ.remProb β q (fun ω => F ⊆ γ.remBlockedEAt s_l ω) =
        ∑ ω : SwCfg d L N hd, γ.remMass β q ω * (if F ⊆ γ.remBlockedEAt s_l ω then (1 : ℝ) else 0) := by
      unfold remProb; apply Finset.sum_congr rfl; intro ω _; split_ifs <;> ring
    rw [h1, hsum_rem]
    apply Finset.sum_congr rfl; intro u _
    have hiff : (F ⊆ γ.remBlockedEAt s_l (cfgOf u)) ↔
        ∀ v ∈ TF, ∀ k : ℕ,
          ((⇑(baseF * ((List.finRange nSw).map (fun i => if u i then Equiv.swap (aF i) (bF i) else 1)).prod))^[k]) v ∉ PF \ TF := by

      rw [hnet u]
      have hdisj_TF : Disjoint γ.step1BasePins (testPins s_l F) := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        rcases Finset.mem_image.mp hv2 with ⟨z, hzF, rfl⟩
        exact hhit_base z hzF hv1
      have hsdiff : PF \ TF = γ.step1BasePins.map eV.toEmbedding := by
        ext w; simp only [PF, TF, Pfull, Finset.mem_sdiff, Finset.mem_map, Finset.mem_union]
        constructor
        · rintro ⟨⟨v, hv1 | hv2, rfl⟩, hnot⟩
          · exact ⟨v, hv1, rfl⟩
          · exact absurd ⟨v, hv2, rfl⟩ hnot
        · rintro ⟨v, hv1, rfl⟩
          refine ⟨⟨v, Or.inl hv1, rfl⟩, ?_⟩
          rintro ⟨v', hv2, heq⟩
          exact Finset.disjoint_left.mp hdisj_TF hv1 (eV.injective heq ▸ hv2)
      rw [hsdiff]
      constructor
      · intro hsub v hvTF k hmem
        rcases Finset.mem_map.mp hvTF with ⟨v₀, hv₀, rfl⟩
        rcases Finset.mem_image.mp hv₀ with ⟨z, hzF, rfl⟩
        rcases Finset.mem_map.mp hmem with ⟨w, hw, hw_eq⟩
        simp only [Equiv.coe_toEmbedding] at hw_eq
        rw [perm_conj_iterate eV (remNetPerm hL hd hN σ (cfgOf u)) k] at hw_eq
        have heq_w : ((remNetPerm hL hd hN σ (cfgOf u) : VNet d L N → VNet d L N)^[k]) (Sum.inl (s_l, z)) = w :=
          eV.injective hw_eq.symm
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hsub hzF)).2).2 k (heq_w ▸ hw)
      · intro hall z hzF
        rw [remBlockedEAt, remBlockedAtLayer, remBlockedSet]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hmem => ?_⟩⟩
        have hvTF : eV (Sum.inl (s_l, z)) ∈ TF :=
          Finset.mem_map.mpr ⟨Sum.inl (s_l, z), Finset.mem_image.mpr ⟨z, hzF, rfl⟩, rfl⟩
        apply hall _ hvTF k
        rw [perm_conj_iterate eV]
        exact Finset.mem_map.mpr ⟨_, hmem, rfl⟩
    by_cases hc : F ⊆ γ.remBlockedEAt s_l (cfgOf u)
    · rw [if_pos hc, if_pos (hiff.mp hc), mul_one]
    · rw [if_neg hc, if_neg (hiff.not.mp hc), mul_zero]
  -- Match RHS (`remReturnRateStep1`) with `TothSwitchPathEntropyAndAvoidance`'s average next-pin-in-TF rate:
  have hrhs_eq : (∑ v ∈ TF, ∑ u : Fin nSw → Bool,
        if (let perm := baseF * ((List.finRange nSw).map (fun i => if u i then Equiv.swap (aF i) (bF i) else 1)).prod
            let h := ((List.range (nV+1)).filter (fun k => decide (0 < k ∧ ((perm : Fin nV → Fin nV)^[k]) v ∈ PF))).headD nV
            ((perm : Fin nV → Fin nV)^[h]) v ∈ TF)
        then ∏ i : Fin nSw, if u i then pF i else 1 - pF i else 0) / (TF.card : ℝ) =
      γ.remReturnRateStep1 β q s_l F := by
    rw [hTF_card, remReturnRateStep1]; congr 1
    rw [Finset.sum_map, testPins, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2)]
    apply Finset.sum_congr rfl; intro z hzF
    have h1 : γ.remProb β q (fun ω =>
        remNextPinV hL hd hN σ Pfull ω (Sum.inl (s_l, z)) ∈ testPins s_l F) =
        ∑ ω : SwCfg d L N hd, γ.remMass β q ω *
          (if remNextPinV hL hd hN σ Pfull ω (Sum.inl (s_l, z)) ∈ testPins s_l F then (1 : ℝ) else 0) := by
      unfold remProb; apply Finset.sum_congr rfl; intro ω _; split_ifs <;> ring
    refine Eq.trans ?_ h1.symm
    rw [hsum_rem]
    apply Finset.sum_congr rfl; intro u _
    have hstep_eq : (let perm := baseF * ((List.finRange nSw).map (fun i => if u i then Equiv.swap (aF i) (bF i) else 1)).prod
        let h := ((List.range (nV+1)).filter (fun k => decide (0 < k ∧ ((perm : Fin nV → Fin nV)^[k]) (eV (Sum.inl (s_l, z))) ∈ PF))).headD nV
        ((perm : Fin nV → Fin nV)^[h]) (eV (Sum.inl (s_l, z))) ∈ TF) ↔
        remNextPinV hL hd hN σ Pfull (cfgOf u) (Sum.inl (s_l, z)) ∈ testPins s_l F := by
      dsimp only; rw [hnet u]
      have hiff_k : ∀ k : ℕ,
          (((eV.permCongr (remNetPerm hL hd hN σ (cfgOf u)) : Fin nV → Fin nV)^[k])
            (eV (Sum.inl (s_l, z))) ∈ PF) ↔
          (((remNetPerm hL hd hN σ (cfgOf u) : VNet d L N → VNet d L N)^[k]) (Sum.inl (s_l, z)) ∈ Pfull) := by
        intro k; rw [perm_conj_iterate eV]
        simp only [PF, Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨w, hw, heq⟩ => eV.injective heq ▸ hw, fun h => ⟨_, h, rfl⟩⟩
      have hhit_eq : ((List.range (nV+1)).filter (fun k => decide (0 < k ∧
          ((eV.permCongr (remNetPerm hL hd hN σ (cfgOf u)) : Fin nV → Fin nV)^[k])
              (eV (Sum.inl (s_l, z))) ∈ PF))).headD nV =
          remHitStep hL hd hN σ Pfull (cfgOf u) (Sum.inl (s_l, z)) := by
        let v : VNet d L N := Sum.inl (s_l,z)
        let g := remNetPerm hL hd hN σ (cfgOf u)
        have hv : v ∈ Pfull := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z,hzF,rfl⟩)
        obtain ⟨hc1,hc2,hc3,_⟩ := cycleLen_spec g v
        have hex : ∃ k : ℕ, 0 < k ∧ ((g : _ → _)^[k]) v ∈ Pfull :=
          ⟨cycleLen g v,hc1,by rw [hc3]; exact hv⟩
        let l := (List.range (nV+1)).filter (fun k => decide (0 < k ∧
          ((eV.permCongr g : Fin nV → Fin nV)^[k]) (eV v) ∈ PF))
        have hm : ∀ k, k ∈ l ↔ k ≤ nV ∧ 0 < k ∧ ((g : _ → _)^[k]) v ∈ Pfull := by
          intro k; simp [l,g,v,hiff_k]
        have hmem0 : cycleLen g v ∈ l := (hm _).mpr ⟨hc2,hc1,by rw [hc3]; exact hv⟩
        have hpw : l.Pairwise (· < ·) := List.pairwise_lt_range.filter _
        have hh : l.headD nV ∈ l ∧ ∀ t ∈ l, l.headD nV ≤ t := by
          generalize l = Ls at hmem0 hpw ⊢
          cases Ls with
          | nil => simp at hmem0
          | cons a as =>
            simp only [List.headD_cons, List.mem_cons, true_or, true_and]
            rintro b (rfl | hb)
            · exact le_rfl
            · exact ((List.pairwise_cons.mp hpw).1 b hb).le
        unfold remHitStep
        rw [dif_pos hex]
        refine le_antisymm (hh.2 _ ((hm _).mpr ⟨?_,Nat.find_spec hex⟩))
          (Nat.find_min' hex ((hm _).mp hh.1).2)
        exact (Nat.find_min' hex ((hm _).mp hmem0).2).trans hc2
      rw [hhit_eq, perm_conj_iterate eV]
      simp only [TF, remNextPinV, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨w, hw, heq⟩ => eV.injective heq ▸ hw, fun h => ⟨_, h, rfl⟩⟩
    simp only [Equiv.coe_toEmbedding]
    dsimp only at hstep_eq
    by_cases hc : remNextPinV hL hd hN σ Pfull (cfgOf u) (Sum.inl (s_l, z)) ∈ testPins s_l F
    · rw [if_pos hc, if_pos (hstep_eq.mpr hc), mul_one]
    · rw [if_neg hc, if_neg (hstep_eq.not.mpr hc), mul_zero]
  rw [hlhs_eq, ← hrhs_eq, ← hTF_card]
  have hT : TF.Nonempty := Finset.card_pos.mp (hTF_card.symm ▸ Finset.card_pos.mpr hF)
  have hb := hBound hT
  refine le_trans ?_ hb
  apply Finset.sum_le_sum
  intro u _
  exact le_of_eq (ite_eq_ite_of_iff (hAvoid u) (fun _ => rfl) (fun _ => rfl))

set_option maxHeartbeats 700000 in
/-- Continuity of `q ↦ remProb γ β q (F ⊆ remBlockedEAt s_l)` on `ℝ`. -/
lemma remProb_blocked_continuous (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    (β : ℝ) (s_l : Fin (numLayers d N)) (F : Finset (Tor d L)) :
    Continuous (fun q : ℝ => γ.remProb β q (fun ω => F ⊆ γ.remBlockedEAt s_l ω)) := by
  unfold remProb remMass
  refine continuous_finsetSum _ (fun ω _ => ?_)
  by_cases h1 : F ⊆ γ.remBlockedEAt s_l ω
  · simp only [h1, ite_true]
    by_cases h2 : γ.isRemCfg ω
    · simp only [h2, ite_true]
      refine continuous_finsetProd _ (fun i _ => ?_)
      cases i with
      | inl e => simp [swProb]; exact continuous_const
      | inr z =>
        simp only [swProb]
        split_ifs
        · exact continuous_id
        · exact continuous_const.sub continuous_id
    · simp only [h2, ite_false]; exact continuous_const
  · simp only [h1, ite_false]; exact continuous_const

set_option maxHeartbeats 700000 in
/-- At `q = 1`, every soft pin fires almost surely, so `remProb γ β 1 (F ⊆ remBlockedEAt s_l) = 0`. -/
lemma remProb_blocked_at_one (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    (β : ℝ) (s_l : Fin (numLayers d N)) {F : Finset (Tor d L)} (hF : F.Nonempty) :
    γ.remProb β 1 (fun ω => F ⊆ γ.remBlockedEAt s_l ω) = 0 := by
  unfold remProb; apply Finset.sum_eq_zero; intro ω _
  by_cases hsub : F ⊆ γ.remBlockedEAt s_l ω
  · simp only [hsub, ite_true]
    by_cases hrem : γ.isRemCfg ω
    · obtain ⟨z₀, hz₀F⟩ := hF
      have hzblk := (Finset.mem_filter.mp (Finset.mem_filter.mp (hsub hz₀F)).2).2
      -- Advance from `(s_l, z₀)` to the seam in `numLayers d N - s_l.val` steps:
      set σ := Equiv.swap x y
      set u₀ := (segPerm hL hd ω 0 s_l.val (by omega)).symm z₀
      have hto_s : ((remNetPerm hL hd hN σ ω : VNet d L N → VNet d L N)^[s_l.val])
          (Sum.inl (⟨0, numLayers_pos hd hN⟩, u₀)) = Sum.inl (s_l, z₀) := by
        have h := remNetPerm_iterate_inl hL hd hN σ ω s_l.val s_l.isLt u₀
        unfold u₀ at h; rw [Equiv.apply_symm_apply] at h; exact h
      have hto_seam : ((remNetPerm hL hd hN σ ω : VNet d L N → VNet d L N)^[numLayers d N - s_l.val])
          (Sum.inl (s_l, z₀)) = Sum.inr (remPeriodPerm hL hd hN σ ω u₀, false) := by
        rw [← hto_s, ← Function.iterate_add_apply, show numLayers d N - s_l.val + s_l.val = numLayers d N by omega]
        exact remNetPerm_period_from_zero hL hd hN σ ω u₀
      set w₀ := remPeriodPerm hL hd hN σ ω u₀
      have hw_false : ω (Sum.inr w₀) = false := by
        by_contra hne
        have ht : ω (Sum.inr w₀) = true := Bool.eq_true_of_not_eq_false hne
        have hhit : ((remNetPerm hL hd hN σ ω : VNet d L N → VNet d L N)^[numLayers d N - s_l.val + 1])
            (Sum.inl (s_l, z₀)) = Sum.inr (w₀, true) := by
          rw [Function.iterate_succ_apply', hto_seam, remNetPerm_from_seam_false, ht]; rfl
        exact hzblk (numLayers d N - s_l.val + 1)
          (hhit ▸ Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w₀, Finset.mem_univ _, rfl⟩))
      -- Since `ω (Sum.inr w₀) = false` and `isRemCfg ω`, `w₀ ∉ occAfter γ`, so `Sum.inr w₀ ∈ freeSw γ`!
      have hw_free : (Sum.inr w₀ : SwIdx d L N hd) ∈ γ.freeSw := by
        have hno : w₀ ∉ γ.occAfter := fun hw => by have := hrem.2 w₀ hw; simp [hw_false] at this
        simp [freeSw, fixedSw, hno]
      unfold remMass; simp only [hrem, ite_true]
      exact Finset.prod_eq_zero hw_free (by simp [hw_false, swProb])
    · simp [remMass, hrem]
  · simp [hsub]

end GoodTraj

end
end TothOCW
