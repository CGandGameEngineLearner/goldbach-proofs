import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingNetworkBase

namespace TothOCW
open Finset BigOperators Matrix
open scoped Classical Matrix
noncomputable section

namespace GoodTraj

variable {d L N j : ℕ} [NeZero L] {hL : Even L} {hd : 0 < d} {hN : 0 < N}
variable {x y : Tor d L} {M' K_jump : ℕ}

set_option maxHeartbeats 700000 in
/-- Step 2 exact cycle-survival identity:
`remReturnRateStep2 γ β q = remExp γ β q (fun ω => (1 - q) ^ cycleLen (remPeriodPerm (Equiv.swap x y) ω) y)`. -/
theorem remReturnRateStep2_eq_cycle_exp (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β q : ℝ) :
    γ.remReturnRateStep2 β q =
      γ.remExp β q (fun ω => (1 - q) ^ cycleLen (remPeriodPerm hL hd hN (Equiv.swap x y) ω) y) := by
  set σ := Equiv.swap x y
  let s₀ : Fin (numLayers d N) := ⟨0, numLayers_pos hd hN⟩
  let S := numLayers d N
  have hS : 0 < S := numLayers_pos hd hN
  -- Characterize `remNextPinV step1BasePins ω (inl (s₀, y)) = inl (s₀, y)` on `isRemCfg ω`:
  have hiff : ∀ ω : SwCfg d L N hd, γ.isRemCfg ω →
      (remNextPinV hL hd hN σ γ.step1BasePins ω (Sum.inl (s₀, y)) = Sum.inl (s₀, y) ↔
        ∀ k < cycleLen (remPeriodPerm hL hd hN σ ω) y,
          ω (Sum.inr (((remPeriodPerm hL hd hN σ ω : Tor d L → Tor d L)^[k + 1]) y)) = false) := by
    intro ω _hω
    set πr := remPeriodPerm hL hd hN σ ω
    set ℓ := cycleLen πr y
    obtain ⟨hℓpos, _, hℓeq, hℓmin⟩ := cycleLen_spec πr y
    have hyP : (Sum.inl (s₀, y) : VNet d L N) ∈ γ.step1BasePins :=
      by simp [step1BasePins, s₀]
    have hex_hit : ∃ k : ℕ, 0 < k ∧
        ((remNetPerm hL hd hN σ ω : VNet d L N → VNet d L N)^[k]) (Sum.inl (s₀, y)) ∈ γ.step1BasePins := by
      -- Every finite permutation returns to its starting point `v ∈ P` in positive steps:
      obtain ⟨hp, _, he, _⟩ := cycleLen_spec (remNetPerm hL hd hN σ ω) (Sum.inl (s₀,y))
      exact ⟨_, hp, by rw [he]; exact hyP⟩
    have hhpos : 0 < remHitStep hL hd hN σ γ.step1BasePins ω (Sum.inl (s₀, y)) := by
      unfold remHitStep; rw [dif_pos hex_hit]; exact (Nat.find_spec hex_hit).1
    have hhmem : remNextPinV hL hd hN σ γ.step1BasePins ω (Sum.inl (s₀, y)) ∈ γ.step1BasePins := by
      unfold remNextPinV remHitStep; rw [dif_pos hex_hit]; exact (Nat.find_spec hex_hit).2
    have hhmin : ∀ m, 0 < m → m < remHitStep hL hd hN σ γ.step1BasePins ω (Sum.inl (s₀, y)) →
        ((remNetPerm hL hd hN σ ω : VNet d L N → VNet d L N)^[m]) (Sum.inl (s₀, y)) ∉ γ.step1BasePins := by
      intro m hm0 hmlt; unfold remHitStep at hmlt; rw [dif_pos hex_hit] at hmlt
      exact fun h => Nat.find_min hex_hit hmlt ⟨hm0, h⟩
    have hstep : ∀ k : ℕ,
        (∀ m < k, ω (Sum.inr (((πr : Tor d L → Tor d L)^[m + 1]) y)) = false) →
        ((remNetPerm hL hd hN σ ω : VNet d L N → VNet d L N)^[k * (S + 1)]) (Sum.inl (s₀, y)) =
          Sum.inl (s₀, ((πr : Tor d L → Tor d L)^[k]) y) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hall
        rw [Nat.succ_mul, add_comm (k * (S + 1)) (S + 1), Function.iterate_add_apply,
          ih (fun m hm => hall m (Nat.lt_succ_of_lt hm)),
          Function.iterate_succ_apply', remNetPerm_period_from_zero, remNetPerm_from_seam_false]
        have hk := hall k (Nat.lt_succ_self k)
        rw [Function.iterate_succ_apply'] at hk
        change ω (Sum.inr (remPeriodPerm hL hd hN σ ω _)) = false at hk
        simp only [hk, Bool.false_eq_true, ite_false, Function.iterate_succ_apply']
        <;> rfl
    constructor
    · intro hhit
      by_contra hnot; push Not at hnot
      have hex : ∃ m < ℓ, ω (Sum.inr (((πr : Tor d L → Tor d L)^[m + 1]) y)) = true := by
        obtain ⟨m, hm, hne⟩ := hnot; exact ⟨m, hm, Bool.eq_true_of_not_eq_false hne⟩
      let m₀ := Nat.find hex
      have hm₀ : m₀ < ℓ ∧ ω (Sum.inr (((πr : Tor d L → Tor d L)^[m₀ + 1]) y)) = true := Nat.find_spec hex
      have hbef : ∀ m < m₀, ω (Sum.inr (((πr : Tor d L → Tor d L)^[m + 1]) y)) = false := by
        intro m hm; by_contra hne
        exact Nat.find_min hex hm ⟨hm.trans hm₀.1, Bool.eq_true_of_not_eq_false hne⟩
      have hsoft_hit : ((remNetPerm hL hd hN σ ω : VNet d L N → VNet d L N)^[m₀ * (S + 1) + S + 1])
          (Sum.inl (s₀, y)) = Sum.inr (((πr : Tor d L → Tor d L)^[m₀ + 1]) y, true) := by
        rw [show m₀ * (S + 1) + S + 1 = (S + 1) + m₀ * (S + 1) by omega,
          Function.iterate_add_apply, hstep m₀ hbef, Function.iterate_succ_apply',
          remNetPerm_period_from_zero, remNetPerm_from_seam_false]
        have ht := hm₀.2; rw [Function.iterate_succ_apply'] at ht
        change ω (Sum.inr (remPeriodPerm hL hd hN σ ω _)) = true at ht
        simp only [ht, ite_true, Function.iterate_succ_apply']
        <;> rfl
      have hno_earlier : ∀ r, 0 < r → r < m₀ * (S + 1) + S + 1 →
          ((remNetPerm hL hd hN σ ω : VNet d L N → VNet d L N)^[r]) (Sum.inl (s₀, y)) ∉ γ.step1BasePins := by
        intro r hr0 hrlt
        set qm := r / (S + 1); set rm := r % (S + 1)
        have hdiv : qm * (S + 1) + rm = r := by rw [mul_comm]; exact Nat.div_add_mod r (S + 1)
        have hqm_le : qm ≤ m₀ := by
          apply Nat.le_of_lt_succ
          apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos S)).mpr
          rw [Nat.succ_mul]; omega
        have hrm_lt : rm < S + 1 := Nat.mod_lt r (by omega)
        rw [← hdiv, add_comm (qm * (S + 1)) rm, Function.iterate_add_apply,
          hstep qm (fun m hm => hbef m (by omega))]
        by_cases hrm0 : rm = 0
        · rw [hrm0, Function.iterate_zero_apply]
          have hqm0 : 0 < qm := Nat.pos_of_ne_zero (fun hz => by simp [hz,hrm0] at hdiv; omega)
          have hne_y : ((πr : Tor d L → Tor d L)^[qm]) y ≠ y := fun he => by have := hℓmin qm hqm0 he; omega
          simp [step1BasePins, softPins, hne_y]
        · by_cases hrmS : rm < S
          · rw [remNetPerm_iterate_inl hL hd hN σ ω rm hrmS]
            have hne_s0 : (⟨rm, hrmS⟩ : Fin S) ≠ s₀ := fun h => hrm0 (congrArg Fin.val h)
            simp [step1BasePins, softPins, hne_s0,hrm0]
          · have hrm_eq : rm = S := by omega
            rw [hrm_eq, remNetPerm_period_from_zero]
            simp [step1BasePins, softPins]
      have hhs_eq : remHitStep hL hd hN σ γ.step1BasePins ω (Sum.inl (s₀, y)) = m₀ * (S + 1) + S + 1 := by
        apply le_antisymm
        · by_contra hgt; push Not at hgt
          exact hhmin _ (by omega) hgt (hsoft_hit ▸ Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
        · by_contra hlt; push Not at hlt
          exact hno_earlier _ hhpos hlt hhmem
      unfold remNextPinV at hhit; rw [hhs_eq, hsoft_hit] at hhit; cases hhit
    · intro hall
      have hret : ((remNetPerm hL hd hN σ ω : VNet d L N → VNet d L N)^[ℓ * (S + 1)]) (Sum.inl (s₀, y)) =
          Sum.inl (s₀, y) := by rw [hstep ℓ hall, hℓeq]
      have hno_earlier : ∀ r, 0 < r → r < ℓ * (S + 1) →
          ((remNetPerm hL hd hN σ ω : VNet d L N → VNet d L N)^[r]) (Sum.inl (s₀, y)) ∉ γ.step1BasePins := by
        intro r hr0 hrlt
        set qm := r / (S + 1); set rm := r % (S + 1)
        have hdiv : qm * (S + 1) + rm = r := by rw [mul_comm]; exact Nat.div_add_mod r (S + 1)
        have hqm_lt : qm < ℓ := (Nat.div_lt_iff_lt_mul (Nat.succ_pos S)).mpr hrlt
        have hrm_lt : rm < S + 1 := Nat.mod_lt r (by omega)
        rw [← hdiv, add_comm (qm * (S + 1)) rm, Function.iterate_add_apply,
          hstep qm (fun m hm => hall m (hm.trans hqm_lt))]
        by_cases hrm0 : rm = 0
        · rw [hrm0, Function.iterate_zero_apply]
          have hqm0 : 0 < qm := Nat.pos_of_ne_zero (fun hz => by simp [hz,hrm0] at hdiv; omega)
          have hne_y : ((πr : Tor d L → Tor d L)^[qm]) y ≠ y := fun he => by have := hℓmin qm hqm0 he; omega
          simp [step1BasePins, softPins, hne_y]
        · by_cases hrmS : rm < S
          · rw [remNetPerm_iterate_inl hL hd hN σ ω rm hrmS]
            have hne_s0 : (⟨rm, hrmS⟩ : Fin S) ≠ s₀ := fun h => hrm0 (congrArg Fin.val h)
            simp [step1BasePins, softPins, hne_s0,hrm0]
          · have hrm_eq : rm = S := by omega
            rw [hrm_eq, remNetPerm_period_from_zero]
            simp [step1BasePins, softPins]
      have hhs_eq : remHitStep hL hd hN σ γ.step1BasePins ω (Sum.inl (s₀, y)) = ℓ * (S + 1) := by
        apply le_antisymm
        · by_contra hgt; push Not at hgt; exact hhmin _ (Nat.mul_pos hℓpos (Nat.succ_pos S)) hgt (by rw [hret]; exact hyP)
        · by_contra hlt; push Not at hlt; exact hno_earlier _ hhpos hlt hhmem
      unfold remNextPinV; rw [hhs_eq, hret]
  -- Now sum out the free soft-pin bits on `vRem γ` for each fixed edge configuration `ωe`:
  unfold remReturnRateStep2 remProb remExp remMass
  let eSw : SwCfg d L N hd ≃ EdgeCfg d L N hd × (Tor d L → Bool) :=
    { toFun := fun ω => (fun e => ω (Sum.inl e), fun z => ω (Sum.inr z))
      invFun := fun p => mkSwCfg p.1 p.2
      left_inv := fun ω => by funext i; cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [← Equiv.sum_comp eSw.symm, ← Equiv.sum_comp eSw.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro ωe _
  have hfree_split : γ.freeSw = (Finset.univ \ γ.fixedEdges).image Sum.inl ∪ γ.vRem.image Sum.inr := by
    ext i; cases i with
    | inl e => simp [freeSw, fixedSw]
    | inr z => simp [freeSw, fixedSw, vRem]
  have hfree_disj : Disjoint ((Finset.univ \ γ.fixedEdges).image Sum.inl) (γ.vRem.image Sum.inr) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
  by_cases hr : γ.realizes (mkSwCfg ωe (fun _ => true))
  · set πr := remPeriodPerm hL hd hN σ (mkSwCfg ωe (fun _ => true))
    set ℓ := cycleLen πr y
    set we : ℝ := ∏ e ∈ Finset.univ \ γ.fixedEdges, if ωe e then pEdge β N else 1 - pEdge β N
    have hπr_eq : ∀ ωp : Tor d L → Bool, remPeriodPerm hL hd hN σ (mkSwCfg ωe ωp) = πr := by
      intro ωp; unfold πr remPeriodPerm; rw [torusPerm_mkSwCfg hL hd ωe ωp (fun _ => true)]
    have hprod_split : ∀ ωp : Tor d L → Bool,
        (∏ i ∈ γ.freeSw, if mkSwCfg ωe ωp i then swProb β q i else 1 - swProb β q i) =
        we * ∏ z ∈ γ.vRem, if ωp z then q else 1 - q := by
      intro ωp; rw [hfree_split, Finset.prod_union hfree_disj,
        Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h),
        Finset.prod_image (fun _ _ _ _ h => Sum.inr.inj h)]; rfl
    -- Orbit set `O = {πr^[k+1] y | k < ℓ} ⊆ vRem γ` has exact cardinality `ℓ`:
    let O : Finset (Tor d L) := (Finset.range ℓ).image (fun k => ((πr : Tor d L → Tor d L)^[k + 1]) y)
    have hO_sub : O ⊆ γ.vRem := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
      have hiter : ∀ m, ((πr : Tor d L → Tor d L)^[m]) y ∈ γ.vRem := by
        intro m; induction m with
        | zero => simpa using γ.y_mem_vRem
        | succ m ih => rw [Function.iterate_succ_apply']; exact (γ.remPeriodPerm_cycle_eq hr).2.1 _ ih
      exact hiter (k + 1)
    have hO_card : O.card = ℓ := by
      obtain ⟨hℓpos, _, hℓeq, hℓmin⟩ := cycleLen_spec πr y
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : ((πr : Tor d L → Tor d L)^[b - a]) y = y := by
          have h2 := congrArg (fun v => ((πr.symm : Tor d L → Tor d L)^[a + 1]) v) heq
          have hinv : ∀ m v, ((πr.symm : Tor d L → Tor d L)^[m]) (((πr : Tor d L → Tor d L)^[m]) v) = v := by
            intro m; induction m with
            | zero => intro v; rfl
            | succ m ih => intro v; rw [Function.iterate_succ_apply (⇑πr.symm), Function.iterate_succ_apply' (⇑πr), Equiv.symm_apply_apply, ih]
          rw [hinv] at h2
          rw [show b + 1 = (a + 1) + (b - a) by omega, Function.iterate_add_apply (⇑πr), hinv] at h2
          exact h2.symm
        have := hℓmin (b - a) (by omega) h1; omega
      · have h1 : ((πr : Tor d L → Tor d L)^[a - b]) y = y := by
          have h2 := congrArg (fun v => ((πr.symm : Tor d L → Tor d L)^[b + 1]) v) heq
          have hinv : ∀ m v, ((πr.symm : Tor d L → Tor d L)^[m]) (((πr : Tor d L → Tor d L)^[m]) v) = v := by
            intro m; induction m with
            | zero => intro v; rfl
            | succ m ih => intro v; rw [Function.iterate_succ_apply (⇑πr.symm), Function.iterate_succ_apply' (⇑πr), Equiv.symm_apply_apply, ih]
          rw [hinv] at h2
          rw [show a + 1 = (b + 1) + (a - b) by omega, Function.iterate_add_apply (⇑πr), hinv] at h2
          exact h2
        have := hℓmin (a - b) (by omega) h1; omega
    -- Sum over `ωp` on LHS = `we * (1 - q)^ℓ` and on RHS = `we * (1 - q)^ℓ`:
    have hlhs_p : (∑ ωp : Tor d L → Bool,
        if remNextPinV hL hd hN σ γ.step1BasePins (mkSwCfg ωe ωp) (Sum.inl (s₀, y)) = Sum.inl (s₀, y) then
          if γ.isRemCfg (mkSwCfg ωe ωp) then
            ∏ i ∈ γ.freeSw, if mkSwCfg ωe ωp i then swProb β q i else 1 - swProb β q i
          else 0
        else 0) = we * (1 - q) ^ ℓ := by
      have hterm : ∀ ωp : Tor d L → Bool,
          (if remNextPinV hL hd hN σ γ.step1BasePins (mkSwCfg ωe ωp) (Sum.inl (s₀, y)) = Sum.inl (s₀, y) then
            if γ.isRemCfg (mkSwCfg ωe ωp) then
              ∏ i ∈ γ.freeSw, if mkSwCfg ωe ωp i then swProb β q i else 1 - swProb β q i
            else 0
          else 0) =
          we * (if (∀ z ∈ γ.occAfter, ωp z = true) ∧ (∀ z ∈ O, ωp z = false) then
            ∏ z ∈ γ.vRem, if ωp z then q else 1 - q else 0) := by
        intro ωp
        by_cases hocc : ∀ z ∈ γ.occAfter, ωp z = true
        · have hrem : γ.isRemCfg (mkSwCfg ωe ωp) := ⟨hr, hocc⟩
          have hi := hiff (mkSwCfg ωe ωp) hrem
          have hO_iff : (∀ k < ℓ, ωp (((πr : Tor d L → Tor d L)^[k + 1]) y) = false) ↔ ∀ z ∈ O, ωp z = false := by
            constructor
            · intro h z hz; rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩; exact h k (Finset.mem_range.mp hk)
            · intro h k hk; exact h _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
          rw [hπr_eq] at hi
          rw [if_pos hrem, hprod_split]
          by_cases hO : ∀ z ∈ O, ωp z = false
          · rw [if_pos (hi.mpr (hO_iff.mpr hO)), if_pos (And.intro hocc hO)]
          · rw [if_neg (hi.not.mpr (hO_iff.not.mpr hO)), if_neg (fun h => hO h.2),mul_zero]
        · have hnr : ¬ γ.isRemCfg (mkSwCfg ωe ωp) := fun h => hocc h.2
          simp [hnr, hocc]
      simp_rw [hterm, ← Finset.mul_sum]; congr 1
      -- Factor `∏_{z ∈ vRem} = (∏_{z ∈ O} (1-q)) * (∏_{z ∈ vRem \ O} ...)`, summing over free bits on `vRem \ O`:
      set Rset : Finset (Tor d L) := γ.vRem \ O
      have hbij : ∑ ωp : Tor d L → Bool,
          (if (∀ z ∈ γ.occAfter, ωp z = true) ∧ (∀ z ∈ O, ωp z = false) then
            ∏ z ∈ γ.vRem, if ωp z then q else 1 - q else 0) =
          ∑ u : Rset → Bool, (1 - q) ^ ℓ * ∏ z : Rset, if u z then q else 1 - q := by
        rw [← Finset.sum_filter_of_ne (p := fun ωp : Tor d L → Bool => (∀ z ∈ γ.occAfter, ωp z = true) ∧ (∀ z ∈ O, ωp z = false))
          (fun _ _ hne => by by_contra hn; exact hne (by simp [hn]))]
        let eP : (Rset → Bool) → (Tor d L → Bool) := fun u z =>
          if hz : z ∈ Rset then u ⟨z, hz⟩ else if z ∈ γ.occAfter then true else false
        refine Finset.sum_bij (fun ωp _ => fun z : Rset => ωp z.1) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro ω₁ h1 ω₂ h2 heq
          funext z
          have hc1 := (Finset.mem_filter.mp h1).2; have hc2 := (Finset.mem_filter.mp h2).2
          by_cases hz1 : z ∈ γ.occAfter
          · rw [hc1.1 z hz1, hc2.1 z hz1]
          · by_cases hz2 : z ∈ O
            · rw [hc1.2 z hz2, hc2.2 z hz2]
            · exact congrFun heq ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz1⟩, hz2⟩⟩
        · intro u _
          refine ⟨eP u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun z hz => ?_, fun z hz => ?_⟩⟩, ?_⟩
          · have : z ∉ Rset := by simp [Rset, vRem, hz]
            simp [eP, this, hz]
          · have h1 : z ∉ Rset := by simp [Rset, hz]
            have h2 : z ∉ γ.occAfter := (Finset.mem_sdiff.mp (hO_sub hz)).2
            simp [eP, h1, h2]
          · funext z; simp [eP, z.2]
        · intro ωp hωp
          have hc := (Finset.mem_filter.mp hωp).2
          rw [if_pos hc, ← Finset.prod_sdiff hO_sub, mul_comm]
          have hpo : (∏ z ∈ O, if ωp z then q else 1 - q) = (1-q)^ℓ := by
            calc _ = ∏ _z ∈ O, (1-q) := by
                    apply Finset.prod_congr rfl; intro z hz; simp [hc.2 z hz]
                 _ = _ := by rw [Finset.prod_const,hO_card]
          rw [hpo, Finset.prod_coe_sort Rset (fun z => if ωp z then q else 1-q)]




      rw [hbij, ← Finset.mul_sum, ← Fintype.prod_sum (fun (_ : Rset) (b : Bool) => if b then q else 1 - q)]
      have h1 : (∏ _z : Rset, ∑ b : Bool, if b then q else 1 - q) = 1 :=
        Finset.prod_eq_one (fun _ _ => by simp [Fintype.sum_bool])
      rw [h1, mul_one]
    have hrhs_p : (∑ ωp : Tor d L → Bool,
        (if γ.isRemCfg (mkSwCfg ωe ωp) then
          ∏ i ∈ γ.freeSw, if mkSwCfg ωe ωp i then swProb β q i else 1 - swProb β q i
        else 0) * (1 - q) ^ cycleLen (remPeriodPerm hL hd hN σ (mkSwCfg ωe ωp)) y) = we * (1 - q) ^ ℓ := by
      have hterm : ∀ ωp : Tor d L → Bool,
          (if γ.isRemCfg (mkSwCfg ωe ωp) then
            ∏ i ∈ γ.freeSw, if mkSwCfg ωe ωp i then swProb β q i else 1 - swProb β q i
          else 0) * (1 - q) ^ cycleLen (remPeriodPerm hL hd hN σ (mkSwCfg ωe ωp)) y =
          (we * (1 - q) ^ ℓ) * (if ∀ z ∈ γ.occAfter, ωp z = true then
            ∏ z ∈ γ.vRem, if ωp z then q else 1 - q else 0) := by
        intro ωp; rw [hπr_eq]
        by_cases hocc : ∀ z ∈ γ.occAfter, ωp z = true
        · have hrem : γ.isRemCfg (mkSwCfg ωe ωp) := ⟨hr, hocc⟩
          rw [if_pos hrem, hprod_split, if_pos hocc]; dsimp only [ℓ]; ring
        · have hnr : ¬ γ.isRemCfg (mkSwCfg ωe ωp) := fun h => hocc h.2
          simp [hnr, hocc]
      simp_rw [hterm, ← Finset.mul_sum]
      have hpin1 : ∑ ωp : Tor d L → Bool,
          (if ∀ z ∈ γ.occAfter, ωp z = true then ∏ z ∈ γ.vRem, if ωp z then q else 1 - q else 0) = 1 := by
        rw [← Finset.sum_filter_of_ne (p := fun ωp : Tor d L → Bool => ∀ z ∈ γ.occAfter, ωp z = true)
          (fun _ _ hne => by by_contra hn; exact hne (by simp [hn]))]
        let eP : (γ.vRem → Bool) → (Tor d L → Bool) := fun u z => if hz : z ∈ γ.vRem then u ⟨z, hz⟩ else true
        have hbij : ∑ ωp ∈ Finset.univ.filter (fun ωp : Tor d L → Bool => ∀ z ∈ γ.occAfter, ωp z = true),
            (if ∀ z ∈ γ.occAfter, ωp z = true then ∏ z ∈ γ.vRem, if ωp z then q else 1 - q else 0) =
            ∑ u : γ.vRem → Bool, ∏ z : γ.vRem, if u z then q else 1 - q := by
          refine Finset.sum_bij (fun ωp _ => fun z : γ.vRem => ωp z.1) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro ω₁ h1 ω₂ h2 heq; funext z
            by_cases hz : z ∈ γ.occAfter
            · rw [(Finset.mem_filter.mp h1).2 z hz, (Finset.mem_filter.mp h2).2 z hz]
            · exact congrFun heq ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩⟩
          · intro u _
            refine ⟨eP u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz => by
              have : z ∉ γ.vRem := by simp [vRem, hz]
              simp [eP, this]⟩, by funext z; simp [eP, z.2]⟩
          · intro ωp hωp; rw [if_pos (Finset.mem_filter.mp hωp).2]
            exact (Finset.prod_coe_sort γ.vRem (fun z => if ωp z then q else 1-q)).symm
        rw [hbij, ← Fintype.prod_sum (fun (_ : γ.vRem) (b : Bool) => if b then q else 1 - q)]
        apply Finset.prod_eq_one; intro _ _; simp [Fintype.sum_bool]
      rw [hpin1, mul_one]
    simp only [eSw, Equiv.coe_fn_symm_mk]
    exact hlhs_p.trans hrhs_p.symm
  · simp only [eSw, Equiv.coe_fn_symm_mk]
    have hzero : ∀ ωp : Tor d L → Bool, ¬ γ.isRemCfg (mkSwCfg ωe ωp) := fun ωp h => hr h.1
    simp [hzero]

end GoodTraj

end
end TothOCW
