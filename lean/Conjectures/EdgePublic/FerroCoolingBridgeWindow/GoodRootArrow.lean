import Mathlib
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.BridgeDefs

/-
Arrow-graph inclusion-exclusion lemma for good roots (Ch. 23, section 5):
Any stab(r)-conjugation-invariant function in VPerm l K depends only on the
short cycle counts (shortCycleCount l k · : k ≤ K) on goodRoots K.
-/

noncomputable section

namespace FerroBridge

open Finset BigOperators
open scoped Classical

/-! ### Short-cycle count and mass basic properties -/

lemma shortCycleCount_conj {l k : ℕ} (γ σ : Equiv.Perm (X l)) :
    shortCycleCount l k (γ * σ * γ⁻¹) = shortCycleCount l k σ := by
  unfold shortCycleCount
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ite_false]
    congr 1
    refine Finset.card_bij (fun x _ => γ⁻¹ x) ?_ ?_ ?_
    · intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 := len_conj γ σ (γ⁻¹ x)
      have h2 : γ (γ⁻¹ x) = x := by simp
      rw [h2] at h1
      exact h1.symm.trans (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h
      exact γ⁻¹.injective h
    · intro y hy
      refine ⟨γ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      rw [len_conj]
      exact (Finset.mem_filter.mp hy).2

lemma shortCycleMass_conj {l M : ℕ} (γ σ : Equiv.Perm (X l)) :
    shortCycleMass l M (γ * σ * γ⁻¹) = shortCycleMass l M σ := by
  unfold shortCycleMass
  congr 1
  refine Fintype.sum_equiv γ.symm _ _ fun x => ?_
  have h1 := len_conj γ σ (γ.symm x)
  simp only [Equiv.apply_symm_apply] at h1
  rw [h1]

lemma card_len_eq {l k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (X l)) :
    (Finset.univ.filter (fun x : X l => len σ x = k)).card = k * shortCycleCount l k σ := by
  unfold shortCycleCount
  have hk0 : k ≠ 0 := hk.ne'
  simp only [hk0, ite_false]
  let S : Finset (X l) := Finset.univ.filter (fun x : X l => len σ x = k)
  let orb : X l → Finset (X l) := fun x => Finset.univ.filter (fun y : X l => σ.SameCycle x y)
  have horb_eq : ∀ x y : X l, orb x = orb y ↔ σ.SameCycle x y := by
    intro x y
    constructor
    · intro h
      have hy : y ∈ orb y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl σ y⟩
      rw [← h] at hy
      exact (Finset.mem_filter.mp hy).2
    · intro h
      ext z
      simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hxz => h.symm.trans hxz, fun hyz => h.trans hyz⟩
  have hdvd : k ∣ S.card := by
    have hpart : S.card = ∑ C ∈ S.image orb, (S.filter (fun x => orb x = C)).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
        (fun x hx => Finset.mem_image_of_mem orb hx)]
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [Finset.card_eq_sum_ones]
    rw [hpart]
    refine Finset.dvd_sum fun C hC => ?_
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hC
    have hx0len : len σ x0 = k := (Finset.mem_filter.mp hx0).2
    have hfilt : S.filter (fun x => orb x = orb x0) = orb x0 := by
      ext y
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, horb_eq]
      constructor
      · intro h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.symm⟩
      · intro hy
        have hsc : σ.SameCycle x0 y := (Finset.mem_filter.mp hy).2
        have hcy : orb y = orb x0 := (horb_eq y x0).mpr hsc.symm
        have hly : len σ y = k := by
          rw [← sameCycle_card_eq_len σ y]
          change (orb y).card = k
          rw [hcy]
          change (Finset.univ.filter (fun z : X l => σ.SameCycle x0 z)).card = k
          rw [sameCycle_card_eq_len, hx0len]
        exact ⟨hly, hsc.symm⟩
    rw [hfilt]
    change k ∣ (Finset.univ.filter (fun y : X l => σ.SameCycle x0 y)).card
    rw [sameCycle_card_eq_len, hx0len]
  exact (Nat.mul_div_cancel' hdvd).symm

lemma shortCycleMass_eq_sum_shortCycleCount (l M : ℕ) (σ : Equiv.Perm (X l)) :
    shortCycleMass l M σ =
      (1 / (V l : ℝ)) * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * (shortCycleCount l k σ : ℝ) := by
  unfold shortCycleMass
  congr 1
  have h1 : (∑ x : X l, if len σ x ≤ M then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun x : X l => len σ x ≤ M)).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h1]
  have hnat : (Finset.univ.filter (fun x : X l => len σ x ≤ M)).card =
      ∑ k ∈ Finset.Icc 1 M, k * shortCycleCount l k σ := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 M)
      (g := fun x : X l => len σ x) (fun x hx =>
        Finset.mem_Icc.mpr ⟨len_pos σ x, (Finset.mem_filter.mp hx).2⟩)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
    have hk_le : k ≤ M := (Finset.mem_Icc.mp hk).2
    have hfilt : (Finset.univ.filter (fun x : X l => len σ x ≤ M)).filter (fun x => len σ x = k) =
        Finset.univ.filter (fun x : X l => len σ x = k) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hk_le, h⟩⟩
    rw [hfilt, ← Finset.card_eq_sum_ones, card_len_eq hk_pos σ]
  rw [hnat]
  push_cast
  rfl

lemma shortCycleMass_congr {l M : ℕ} {π₁ π₂ : Equiv.Perm (X l)}
    (h : ∀ k ≤ M, shortCycleCount l k π₁ = shortCycleCount l k π₂) :
    shortCycleMass l M π₁ = shortCycleMass l M π₂ := by
  rw [shortCycleMass_eq_sum_shortCycleCount, shortCycleMass_eq_sum_shortCycleCount]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h k (Finset.mem_Icc.mp hk).2]

lemma card_len_dvd {l D : ℕ} (hD : 0 < D) (σ : Equiv.Perm (X l)) :
    (Finset.univ.filter (fun x : X l => len σ x ∣ D)).card =
      ∑ k ∈ D.divisors, k * shortCycleCount l k σ := by
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (t := D.divisors)
    (g := fun x : X l => len σ x) (fun x hx =>
      Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hx).2, hD.ne'⟩)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkdvd : k ∣ D := (Nat.mem_divisors.mp hk).1
  have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkdvd hD
  have hfilt : (Finset.univ.filter (fun x : X l => len σ x ∣ D)).filter (fun x => len σ x = k) =
      Finset.univ.filter (fun x : X l => len σ x = k) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hkdvd, h⟩⟩
  rw [hfilt, ← Finset.card_eq_sum_ones, card_len_eq hk_pos σ]

private lemma perm_pow_apply_eq_iterate {α : Type*} (σ : Equiv.Perm α) (n : ℕ) (x : α) :
    (σ ^ n) x = (⇑σ)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']

lemma zpow_apply_eq_self_iff {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l) (m : ℤ) :
    (σ ^ m) x = x ↔ len σ x ∣ m.natAbs := by
  have hnat : ∀ n : ℕ, (σ ^ n) x = x ↔ len σ x ∣ n := fun n => by
    rw [len_eq_minimalPeriod, perm_pow_apply_eq_iterate]
    exact Function.isPeriodicPt_iff_minimalPeriod_dvd
  cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.natAbs_natCast]
    exact hnat n
  | negSucc n =>
    have h1 : (σ ^ Int.negSucc n) x = x ↔ (σ ^ (n + 1)) x = x := by
      rw [zpow_negSucc]
      constructor
      · intro h
        have := congrArg (⇑(σ ^ (n + 1))) h
        simpa using this.symm
      · intro h
        have := congrArg (⇑(σ ^ (n + 1))⁻¹) h
        simpa using this.symm
    rw [h1, Int.natAbs_negSucc]
    exact hnat (n + 1)

lemma goodRoots_zpow_iff {l b : ℕ} {K : ℕ} {π : Equiv.Perm (X l)} {r_val : Fin b → X l}
    (hgood : goodRoots K π r_val) {i j : Fin b} {m : ℤ} (hm : m.natAbs ≤ 2 * K) :
    (π ^ m) (r_val i) = r_val j ↔ m = 0 ∧ i = j := by
  constructor
  · intro h
    cases m with
    | ofNat n =>
      simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.natAbs_natCast] at h hm
      by_cases hn : n = 0
      · subst hn
        simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at h
        exact ⟨rfl, hgood.1 h⟩
      · exfalso
        exact hgood.2 i j n (Nat.pos_of_ne_zero hn) hm h
    | negSucc n =>
      simp only [zpow_negSucc, Int.natAbs_negSucc] at h hm
      exfalso
      have h' : (π ^ (n + 1)) (r_val j) = r_val i := by
        have := congrArg (⇑(π ^ (n + 1))) h
        simpa using this.symm
      exact hgood.2 j i (n + 1) (Nat.succ_pos n) hm h'
  · rintro ⟨rfl, rfl⟩
    simp

/-! ### Spanning tree potential and discrete intermediate value theorem -/

private lemma eqvGen_cross_cut {U : Type*} [DecidableEq U]
    (E : Finset (U × U)) (S : Finset U) {x y : U}
    (hxy : Relation.EqvGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) x y)
    (hx : x ∈ S) (hy : y ∉ S) :
    ∃ e ∈ E, (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.2 ∈ S ∧ e.1 ∉ S) := by
  by_contra hnone
  push Not at hnone
  have hiff : ∀ u v : U, Relation.EqvGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) u v →
      (u ∈ S ↔ v ∈ S) := by
    intro u v huv
    induction huv with
    | rel a b h =>
      rcases h with hab | hba
      · have h1 := hnone (a, b) hab
        tauto
      · have h1 := hnone (b, a) hba
        tauto
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact hy ((hiff x y hxy).mp hx)

private lemma exists_tree_potential {U : Type*} [DecidableEq U]
    (C : Finset U) (E_C : Finset (U × U))
    (hC_ne : C.Nonempty)
    (hE_mem : ∀ e ∈ E_C, e.1 ∈ C ∧ e.2 ∈ C)
    (hconn : ∀ u ∈ C, ∀ v ∈ C,
      Relation.EqvGen (fun a b => (a, b) ∈ E_C ∨ (b, a) ∈ E_C) u v) :
    ∃ (T : Finset (U × U)) (δ : U → ℤ),
      T ⊆ E_C ∧
      T.card + 1 = C.card ∧
      (∀ e ∈ T, δ e.2 = δ e.1 + 1) ∧
      (∀ u ∈ C, ∀ v ∈ C,
        Relation.EqvGen (fun a b => (a, b) ∈ T ∨ (b, a) ∈ T) u v) := by
  have hstep : ∀ d : ℕ, ∀ (S : Finset U) (T : Finset (U × U)) (δ : U → ℤ),
      S ⊆ C → S.Nonempty → C.card - S.card = d →
      T ⊆ E_C →
      (∀ e ∈ T, e.1 ∈ S ∧ e.2 ∈ S) →
      T.card + 1 = S.card →
      (∀ e ∈ T, δ e.2 = δ e.1 + 1) →
      (∀ u ∈ S, ∀ v ∈ S, Relation.EqvGen (fun a b => (a, b) ∈ T ∨ (b, a) ∈ T) u v) →
      ∃ (T' : Finset (U × U)) (δ' : U → ℤ),
        T' ⊆ E_C ∧
        T'.card + 1 = C.card ∧
        (∀ e ∈ T', δ' e.2 = δ' e.1 + 1) ∧
        (∀ u ∈ C, ∀ v ∈ C,
          Relation.EqvGen (fun a b => (a, b) ∈ T' ∨ (b, a) ∈ T') u v) := by
    intro d
    induction d with
    | zero =>
      intro S T δ hSC _ hd hTE _ hTcard hδ hTconn
      have hcard_eq : S.card = C.card := by
        have hle : S.card ≤ C.card := Finset.card_le_card hSC
        omega
      have hSC_eq : S = C := Finset.eq_of_subset_of_card_le hSC hcard_eq.ge
      subst hSC_eq
      exact ⟨T, δ, hTE, hTcard, hδ, hTconn⟩
    | succ d ih =>
      intro S T δ hSC hSne hd hTE hTmem hTcard hδ hTconn
      have hlt : S.card < C.card := by
        have hle : S.card ≤ C.card := Finset.card_le_card hSC
        omega
      obtain ⟨w, hwC, hwS⟩ : ∃ w ∈ C, w ∉ S := by
        by_contra h
        push Not at h
        exact not_lt_of_ge (Finset.card_le_card h) hlt
      obtain ⟨s0, hs0⟩ := hSne
      obtain ⟨e, heE, hcut⟩ := eqvGen_cross_cut E_C S (hconn s0 (hSC hs0) w hwC) hs0 hwS
      have hgen_sub : ∀ {T₁ T₂ : Finset (U × U)}, T₁ ⊆ T₂ →
          ∀ {u v : U}, Relation.EqvGen (fun a b => (a, b) ∈ T₁ ∨ (b, a) ∈ T₁) u v →
          Relation.EqvGen (fun a b => (a, b) ∈ T₂ ∨ (b, a) ∈ T₂) u v := by
        intro T₁ T₂ hsub u v huv
        induction huv with
        | rel a b h => exact Relation.EqvGen.rel a b (h.imp (fun h1 => hsub h1) (fun h2 => hsub h2))
        | refl a => exact Relation.EqvGen.refl a
        | symm a b _ h' => exact Relation.EqvGen.symm a b h'
        | trans a b c _ _ h1 h2 => exact Relation.EqvGen.trans a b c h1 h2
      rcases hcut with ⟨he1, he2⟩ | ⟨he2, he1⟩
      · let S' := insert e.2 S
        let T' := insert e T
        let δ' := Function.update δ e.2 (δ e.1 + 1)
        have he_notT : e ∉ T := fun h => he2 (hTmem e h).2
        have hS'C : S' ⊆ C := Finset.insert_subset (hE_mem e heE).2 hSC
        have hS'card : S'.card = S.card + 1 := Finset.card_insert_of_notMem he2
        have hT'card : T'.card = T.card + 1 := Finset.card_insert_of_notMem he_notT
        have hsubT : T ⊆ T' := Finset.subset_insert e T
        refine ih S' T' δ' hS'C ⟨e.2, Finset.mem_insert_self _ _⟩ (by omega)
          (Finset.insert_subset heE hTE) ?_ (by omega) ?_ ?_
        · intro e' he'
          rcases Finset.mem_insert.mp he' with rfl | he'T
          · exact ⟨Finset.mem_insert_of_mem he1, Finset.mem_insert_self _ _⟩
          · exact ⟨Finset.mem_insert_of_mem (hTmem e' he'T).1,
                   Finset.mem_insert_of_mem (hTmem e' he'T).2⟩
        · intro e' he'
          rcases Finset.mem_insert.mp he' with he'eq | he'T
          · rw [he'eq]
            have hne : e.1 ≠ e.2 := fun h => he2 (h ▸ he1)
            simp [δ', hne]
          · have hne1 : e'.1 ≠ e.2 := fun h => he2 (h ▸ (hTmem e' he'T).1)
            have hne2 : e'.2 ≠ e.2 := fun h => he2 (h ▸ (hTmem e' he'T).2)
            simp [δ', hne1, hne2, hδ e' he'T]
        · have he_rel : Relation.EqvGen (fun a b => (a, b) ∈ T' ∨ (b, a) ∈ T') e.1 e.2 :=
            Relation.EqvGen.rel e.1 e.2 (Or.inl (Finset.mem_insert_self e T))
          intro u hu v hv
          rcases Finset.mem_insert.mp hu with rfl | huS <;>
            rcases Finset.mem_insert.mp hv with rfl | hvS
          · exact Relation.EqvGen.refl _
          · exact Relation.EqvGen.trans _ e.1 _ (Relation.EqvGen.symm _ _ he_rel)
              (hgen_sub hsubT (hTconn e.1 he1 v hvS))
          · exact Relation.EqvGen.trans u e.1 _
              (hgen_sub hsubT (hTconn u huS e.1 he1)) he_rel
          · exact hgen_sub hsubT (hTconn u huS v hvS)
      · let S' := insert e.1 S
        let T' := insert e T
        let δ' := Function.update δ e.1 (δ e.2 - 1)
        have he_notT : e ∉ T := fun h => he1 (hTmem e h).1
        have hS'C : S' ⊆ C := Finset.insert_subset (hE_mem e heE).1 hSC
        have hS'card : S'.card = S.card + 1 := Finset.card_insert_of_notMem he1
        have hT'card : T'.card = T.card + 1 := Finset.card_insert_of_notMem he_notT
        have hsubT : T ⊆ T' := Finset.subset_insert e T
        refine ih S' T' δ' hS'C ⟨e.1, Finset.mem_insert_self _ _⟩ (by omega)
          (Finset.insert_subset heE hTE) ?_ (by omega) ?_ ?_
        · intro e' he'
          rcases Finset.mem_insert.mp he' with rfl | he'T
          · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem he2⟩
          · exact ⟨Finset.mem_insert_of_mem (hTmem e' he'T).1,
                   Finset.mem_insert_of_mem (hTmem e' he'T).2⟩
        · intro e' he'
          rcases Finset.mem_insert.mp he' with he'eq | he'T
          · rw [he'eq]
            have hne : e.2 ≠ e.1 := fun h => he1 (h ▸ he2)
            simp [δ', hne]
          · have hne1 : e'.1 ≠ e.1 := fun h => he1 (h ▸ (hTmem e' he'T).1)
            have hne2 : e'.2 ≠ e.1 := fun h => he1 (h ▸ (hTmem e' he'T).2)
            simp [δ', hne1, hne2, hδ e' he'T]
        · have he_rel : Relation.EqvGen (fun a b => (a, b) ∈ T' ∨ (b, a) ∈ T') e.2 e.1 :=
            Relation.EqvGen.rel e.2 e.1 (Or.inr (Finset.mem_insert_self e T))
          intro u hu v hv
          rcases Finset.mem_insert.mp hu with rfl | huS <;>
            rcases Finset.mem_insert.mp hv with rfl | hvS
          · exact Relation.EqvGen.refl _
          · exact Relation.EqvGen.trans _ e.2 _ (Relation.EqvGen.symm _ _ he_rel)
              (hgen_sub hsubT (hTconn e.2 he2 v hvS))
          · exact Relation.EqvGen.trans u e.2 _
              (hgen_sub hsubT (hTconn u huS e.2 he2)) he_rel
          · exact hgen_sub hsubT (hTconn u huS v hvS)
  obtain ⟨c0, hc0⟩ := hC_ne
  exact hstep (C.card - ({c0} : Finset U).card) {c0} ∅ (fun _ => 0)
    (Finset.singleton_subset_iff.mpr hc0) (Finset.singleton_nonempty c0) rfl
    (Finset.empty_subset _) (fun _ h => absurd h (Finset.notMem_empty _))
    (by simp) (fun _ h => absurd h (Finset.notMem_empty _))
    (fun u hu v hv => by
      rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
      exact Relation.EqvGen.refl c0)

private lemma eqvGen_mem_iff {U : Type*}
    {C : Finset U} {T : Finset (U × U)}
    (hTmem : ∀ e ∈ T, e.1 ∈ C ∧ e.2 ∈ C)
    {u v : U} (huv : Relation.EqvGen (fun a b => (a, b) ∈ T ∨ (b, a) ∈ T) u v) :
    u ∈ C ↔ v ∈ C := by
  induction huv with
  | rel a b h =>
    rcases h with hab | hba
    · exact ⟨fun _ => (hTmem (a, b) hab).2, fun _ => (hTmem (a, b) hab).1⟩
    · exact ⟨fun _ => (hTmem (b, a) hba).1, fun _ => (hTmem (b, a) hba).2⟩
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma hom_eq_zpow_of_tree {l : ℕ} {U : Type*}
    {T : Finset (U × U)} {δ : U → ℤ} (hδ : ∀ e ∈ T, δ e.2 = δ e.1 + 1)
    {π : Equiv.Perm (X l)} {φ : U → X l} (hφ : ∀ e ∈ T, π (φ e.1) = φ e.2)
    {u v : U} (huv : Relation.EqvGen (fun a b => (a, b) ∈ T ∨ (b, a) ∈ T) u v) :
    φ v = (π ^ (δ v - δ u)) (φ u) := by
  induction huv with
  | rel a b h =>
    rcases h with hab | hba
    · have hd : δ b - δ a = 1 := by linarith [hδ (a, b) hab]
      rw [hd, zpow_one]
      exact (hφ (a, b) hab).symm
    · have hd : δ b - δ a = -1 := by linarith [hδ (b, a) hba]
      rw [hd, zpow_neg_one]
      have h1 := congrArg (⇑π⁻¹) (hφ (b, a) hba)
      simpa using h1
  | refl a =>
    simp
  | symm a b _ ih =>
    have h1 := congrArg (⇑(π ^ (δ a - δ b))) ih
    rw [← Equiv.Perm.mul_apply, ← zpow_add] at h1
    have h0 : (δ a - δ b) + (δ b - δ a) = 0 := by ring
    rw [h0, zpow_zero, Equiv.Perm.coe_one, id_eq] at h1
    exact h1.symm
  | trans a b c _ _ ih1 ih2 =>
    rw [ih2, ih1, ← Equiv.Perm.mul_apply, ← zpow_add]
    have h0 : (δ c - δ b) + (δ b - δ a) = δ c - δ a := by ring
    rw [h0]

private lemma discrete_ivt_of_tree {U : Type*}
    {C : Finset U} {T : Finset (U × U)} {δ : U → ℤ}
    (hTmem : ∀ e ∈ T, e.1 ∈ C ∧ e.2 ∈ C)
    (hδ : ∀ e ∈ T, δ e.2 = δ e.1 + 1)
    {u v : U} (huv : Relation.EqvGen (fun a b => (a, b) ∈ T ∨ (b, a) ∈ T) u v) :
    u ∈ C → ∀ k : ℤ, ((δ u ≤ k ∧ k ≤ δ v) ∨ (δ v ≤ k ∧ k ≤ δ u)) → ∃ w ∈ C, δ w = k := by
  induction huv with
  | rel a b h =>
    intro _ k hk
    rcases h with hab | hba
    · have hd := hδ (a, b) hab
      dsimp only at hd
      have hmem := hTmem (a, b) hab
      have : k = δ a ∨ k = δ b := by omega
      rcases this with rfl | rfl
      · exact ⟨a, hmem.1, rfl⟩
      · exact ⟨b, hmem.2, rfl⟩
    · have hd := hδ (b, a) hba
      dsimp only at hd
      have hmem := hTmem (b, a) hba
      have : k = δ a ∨ k = δ b := by omega
      rcases this with rfl | rfl
      · exact ⟨a, hmem.2, rfl⟩
      · exact ⟨b, hmem.1, rfl⟩
  | refl a =>
    intro ha k hk
    have : k = δ a := by omega
    exact ⟨a, ha, this.symm⟩
  | symm a b hab ih =>
    intro hb k hk
    have ha : a ∈ C := (eqvGen_mem_iff hTmem hab).mpr hb
    exact ih ha k hk.symm
  | trans a b c hab hbc ih1 ih2 =>
    intro ha k hk
    have hb : b ∈ C := (eqvGen_mem_iff hTmem hab).mp ha
    by_cases h1 : (δ a ≤ k ∧ k ≤ δ b) ∨ (δ b ≤ k ∧ k ≤ δ a)
    · exact ih1 ha k h1
    · exact ih2 hb k (by omega)

private lemma tree_potential_diff_le {U : Type*} [DecidableEq U]
    {C : Finset U} {T : Finset (U × U)} {δ : U → ℤ}
    (hTmem : ∀ e ∈ T, e.1 ∈ C ∧ e.2 ∈ C)
    (hTcard : T.card + 1 = C.card)
    (hδ : ∀ e ∈ T, δ e.2 = δ e.1 + 1)
    (hconn : ∀ u ∈ C, ∀ v ∈ C, Relation.EqvGen (fun a b => (a, b) ∈ T ∨ (b, a) ∈ T) u v)
    {u v : U} (hu : u ∈ C) (hv : v ∈ C) :
    (δ u - δ v).natAbs ≤ T.card := by
  have hle_order : ∀ a ∈ C, ∀ b ∈ C, δ a ≤ δ b → (δ b - δ a).natAbs ≤ T.card := by
    intro a ha b hb hab
    have hsub : Finset.Icc (δ a) (δ b) ⊆ C.image δ := by
      intro k hk
      obtain ⟨w, hwC, hwk⟩ := discrete_ivt_of_tree hTmem hδ (hconn a ha b hb) ha k
        (Or.inl (Finset.mem_Icc.mp hk))
      exact Finset.mem_image.mpr ⟨w, hwC, hwk⟩
    have hcard_le : (Finset.Icc (δ a) (δ b)).card ≤ (C.image δ).card := Finset.card_le_card hsub
    have himg_le : (C.image δ).card ≤ C.card := Finset.card_image_le
    have hicc : (Finset.Icc (δ a) (δ b)).card = (δ b - δ a).natAbs + 1 := by
      rw [Int.card_Icc]
      omega
    omega
  rcases le_total (δ u) (δ v) with huv | hvu
  · have h1 := hle_order u hu v hv huv
    rwa [show (δ v - δ u).natAbs = (δ u - δ v).natAbs by omega] at h1
  · exact hle_order v hv u hu hvu

private lemma tree_potential_edge_le {U : Type*} [DecidableEq U]
    {C : Finset U} {E_C T : Finset (U × U)} {δ : U → ℤ}
    (hTE : T ⊆ E_C)
    (hE_mem : ∀ e ∈ E_C, e.1 ∈ C ∧ e.2 ∈ C)
    (hTcard : T.card + 1 = C.card)
    (hδ : ∀ e ∈ T, δ e.2 = δ e.1 + 1)
    (hconn : ∀ u ∈ C, ∀ v ∈ C, Relation.EqvGen (fun a b => (a, b) ∈ T ∨ (b, a) ∈ T) u v)
    {e : U × U} (he : e ∈ E_C) :
    (δ e.1 + 1 - δ e.2).natAbs ≤ E_C.card := by
  by_cases heT : e ∈ T
  · have h0 : δ e.1 + 1 - δ e.2 = 0 := by linarith [hδ e heT]
    rw [h0]
    exact Nat.zero_le _
  · have hsub : insert e T ⊆ E_C := Finset.insert_subset he hTE
    have hcard : T.card + 1 ≤ E_C.card := by
      have := Finset.card_le_card hsub
      rwa [Finset.card_insert_of_notMem heT] at this
    have hdiff := tree_potential_diff_le (fun e' he' => hE_mem e' (hTE he'))
      hTcard hδ hconn (hE_mem e he).1 (hE_mem e he).2
    omega

/-! ### Component-wise and full homomorphism count invariance -/

private def CompHom {l b n : ℕ} (C : Finset (Fin n)) (E_C : Finset (Fin n × Fin n))
    (ρ : Fin b → Fin n) (r_val : Fin b → X l) (π : Equiv.Perm (X l)) :
    Finset ({u : Fin n // u ∈ C} → X l) :=
  Finset.univ.filter fun φ =>
    (∀ i : Fin b, ∀ h : ρ i ∈ C, φ ⟨ρ i, h⟩ = r_val i) ∧
    (∀ e ∈ E_C, ∀ (h1 : e.1 ∈ C) (h2 : e.2 ∈ C), π (φ ⟨e.1, h1⟩) = φ ⟨e.2, h2⟩)

private lemma compHom_card_eq {l b n : ℕ} (K : ℕ) (r_val : Fin b → X l)
    (π₁ π₂ : Equiv.Perm (X l))
    (hgood₁ : goodRoots K π₁ r_val) (hgood₂ : goodRoots K π₂ r_val)
    (hcyc : ∀ k ≤ K, shortCycleCount l k π₁ = shortCycleCount l k π₂)
    (C : Finset (Fin n)) (E_C : Finset (Fin n × Fin n)) (ρ : Fin b → Fin n)
    (hC_ne : C.Nonempty)
    (hE_mem : ∀ e ∈ E_C, e.1 ∈ C ∧ e.2 ∈ C)
    (hE_card : E_C.card ≤ K)
    (hconn : ∀ u ∈ C, ∀ v ∈ C,
      Relation.EqvGen (fun a b => (a, b) ∈ E_C ∨ (b, a) ∈ E_C) u v) :
    (CompHom C E_C ρ r_val π₁).card = (CompHom C E_C ρ r_val π₂).card := by
  obtain ⟨T, δ, hTE, hTcard, hδ, hTconn⟩ := exists_tree_potential C E_C hC_ne hE_mem hconn
  have hTmem : ∀ e ∈ T, e.1 ∈ C ∧ e.2 ∈ C := fun e he => hE_mem e (hTE he)
  have hTleK : T.card ≤ K := (Finset.card_le_card hTE).trans hE_card
  have hdiff_le : ∀ u ∈ C, ∀ v ∈ C, (δ u - δ v).natAbs ≤ K := fun u hu v hv =>
    (tree_potential_diff_le hTmem hTcard hδ hTconn hu hv).trans hTleK
  have hedge_le : ∀ e ∈ E_C, (δ e.1 + 1 - δ e.2).natAbs ≤ K := fun e he =>
    (tree_potential_edge_le hTE hE_mem hTcard hδ hTconn he).trans hE_card
  have hphi_tree : ∀ (π : Equiv.Perm (X l)) (φ : {u : Fin n // u ∈ C} → X l),
      φ ∈ CompHom C E_C ρ r_val π →
      ∀ u (hu : u ∈ C) v (hv : v ∈ C), φ ⟨v, hv⟩ = (π ^ (δ v - δ u)) (φ ⟨u, hu⟩) := by
    intro π φ hφ u hu v hv
    have hE_φ := (Finset.mem_filter.mp hφ).2.2
    let φ' : Fin n → X l := fun w => if hw : w ∈ C then φ ⟨w, hw⟩ else φ ⟨u, hu⟩
    have hφ'_T : ∀ e ∈ T, π (φ' e.1) = φ' e.2 := by
      intro e he
      have h1 := (hTmem e he).1
      have h2 := (hTmem e he).2
      simp only [φ', h1, h2, dite_true]
      exact hE_φ e (hTE he) h1 h2
    have hres := hom_eq_zpow_of_tree hδ hφ'_T (hTconn u hu v hv)
    simpa only [φ', hu, hv, dite_true] using hres
  let I_C : Finset (Fin b) := Finset.univ.filter (fun i : Fin b => ρ i ∈ C)
  by_cases hI2 : 2 ≤ I_C.card
  · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < I_C.card)
    have hiC : ρ i ∈ C := (Finset.mem_filter.mp hi).2
    have hjC : ρ j ∈ C := (Finset.mem_filter.mp hj).2
    have hempty : ∀ (π : Equiv.Perm (X l)), goodRoots K π r_val →
        CompHom C E_C ρ r_val π = ∅ := by
      intro π hgood
      rw [Finset.eq_empty_iff_forall_notMem]
      intro φ hφ
      have hroots := (Finset.mem_filter.mp hφ).2.1
      have hrel := hphi_tree π φ hφ (ρ j) hjC (ρ i) hiC
      rw [hroots i hiC, hroots j hjC] at hrel
      have hm : (δ (ρ i) - δ (ρ j)).natAbs ≤ 2 * K := by
        have := hdiff_le (ρ i) hiC (ρ j) hjC; omega
      have hcontra := (goodRoots_zpow_iff hgood hm).mp hrel.symm
      exact hij hcontra.2.symm
    rw [hempty π₁ hgood₁, hempty π₂ hgood₂]
  · by_cases hI1 : I_C.card = 1
    · obtain ⟨i0, hi0_eq⟩ := Finset.card_eq_one.mp hI1
      have hi0C : ρ i0 ∈ C := by
        have : i0 ∈ I_C := by rw [hi0_eq]; exact Finset.mem_singleton_self i0
        exact (Finset.mem_filter.mp this).2
      have hi0_uniq : ∀ i : Fin b, ρ i ∈ C → i = i0 := by
        intro i hi
        have : i ∈ I_C := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [hi0_eq] at this
        exact Finset.mem_singleton.mp this
      by_cases hall0 : ∀ e ∈ E_C, δ e.1 + 1 - δ e.2 = 0
      · have hcard1 : ∀ (π : Equiv.Perm (X l)), (CompHom C E_C ρ r_val π).card = 1 := by
          intro π
          let φ0 : {u : Fin n // u ∈ C} → X l := fun u => (π ^ (δ u.1 - δ (ρ i0))) (r_val i0)
          have hset : CompHom C E_C ρ r_val π = {φ0} := by
            ext φ
            simp only [Finset.mem_singleton]
            constructor
            · intro hφ
              funext ⟨u, hu⟩
              have hrel := hphi_tree π φ hφ (ρ i0) hi0C u hu
              have hroot := (Finset.mem_filter.mp hφ).2.1 i0 hi0C
              rw [hroot] at hrel
              exact hrel
            · rintro rfl
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
              · intro i hi
                have := hi0_uniq i hi
                subst this
                simp [φ0]
              · intro e he h1 h2
                simp only [φ0]
                have hz : δ e.1 + 1 - δ e.2 = 0 := hall0 e he
                have hstep : 1 + (δ e.1 - δ (ρ i0)) = δ e.2 - δ (ρ i0) := by omega
                have hmul : π ((π ^ (δ e.1 - δ (ρ i0))) (r_val i0)) =
                    (π ^ (1 + (δ e.1 - δ (ρ i0)))) (r_val i0) := by
                  rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]
                rw [hmul, hstep]
          rw [hset, Finset.card_singleton]
        rw [hcard1 π₁, hcard1 π₂]
      · push Not at hall0
        obtain ⟨e0, he0, hne0⟩ := hall0
        have hempty : ∀ (π : Equiv.Perm (X l)), goodRoots K π r_val →
            CompHom C E_C ρ r_val π = ∅ := by
          intro π hgood
          rw [Finset.eq_empty_iff_forall_notMem]
          intro φ hφ
          have h1 := (hE_mem e0 he0).1
          have h2 := (hE_mem e0 he0).2
          have hroot := (Finset.mem_filter.mp hφ).2.1 i0 hi0C
          have heq := (Finset.mem_filter.mp hφ).2.2 e0 he0 h1 h2
          have hr1 := hphi_tree π φ hφ (ρ i0) hi0C e0.1 h1
          have hr2 := hphi_tree π φ hφ (ρ i0) hi0C e0.2 h2
          rw [hroot] at hr1 hr2
          rw [hr1, hr2] at heq
          have hfix : (π ^ (δ e0.1 + 1 - δ e0.2)) (r_val i0) = r_val i0 := by
            have hstep := congrArg (⇑(π ^ (-(δ e0.2 - δ (ρ i0))))) heq
            have hl : (π ^ (-(δ e0.2 - δ (ρ i0)))) (π ((π ^ (δ e0.1 - δ (ρ i0))) (r_val i0))) =
                (π ^ (δ e0.1 + 1 - δ e0.2)) (r_val i0) := by
              have : π ((π ^ (δ e0.1 - δ (ρ i0))) (r_val i0)) =
                  (π ^ (1 + (δ e0.1 - δ (ρ i0)))) (r_val i0) := by
                rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]
              rw [this, ← Equiv.Perm.mul_apply, ← zpow_add]
              congr 2; ring
            have hr : (π ^ (-(δ e0.2 - δ (ρ i0)))) ((π ^ (δ e0.2 - δ (ρ i0))) (r_val i0)) =
                r_val i0 := by
              rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]
              rfl
            rw [hl, hr] at hstep
            exact hstep
          have hm : (δ e0.1 + 1 - δ e0.2).natAbs ≤ 2 * K := by
            have := hedge_le e0 he0; omega
          have h0 := (goodRoots_zpow_iff hgood hm).mp hfix
          exact hne0 h0.1
        rw [hempty π₁ hgood₁, hempty π₂ hgood₂]
    · have hI0 : ∀ i : Fin b, ρ i ∉ C := by
        have hc0 : I_C.card = 0 := by omega
        intro i hi
        have : i ∈ I_C := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        exact absurd (Finset.card_eq_zero.mp hc0 ▸ this) (Finset.notMem_empty i)
      obtain ⟨c0, hc0⟩ := hC_ne
      let D : ℕ := E_C.gcd (fun e => (δ e.1 + 1 - δ e.2).natAbs)
      have hcard_eq : ∀ (π : Equiv.Perm (X l)),
          (CompHom C E_C ρ r_val π).card =
            (Finset.univ.filter (fun x0 : X l => len π x0 ∣ D)).card := by
        intro π
        refine Finset.card_bij (fun φ _ => φ ⟨c0, hc0⟩) ?_ ?_ ?_
        · intro φ hφ
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.dvd_gcd fun e he => ?_⟩
          rw [← zpow_apply_eq_self_iff]
          have h1 := (hE_mem e he).1
          have h2 := (hE_mem e he).2
          have heq := (Finset.mem_filter.mp hφ).2.2 e he h1 h2
          have hr1 := hphi_tree π φ hφ c0 hc0 e.1 h1
          have hr2 := hphi_tree π φ hφ c0 hc0 e.2 h2
          rw [hr1, hr2] at heq
          have hstep := congrArg (⇑(π ^ (-(δ e.2 - δ c0)))) heq
          have hl : (π ^ (-(δ e.2 - δ c0))) (π ((π ^ (δ e.1 - δ c0)) (φ ⟨c0, hc0⟩))) =
              (π ^ (δ e.1 + 1 - δ e.2)) (φ ⟨c0, hc0⟩) := by
            have : π ((π ^ (δ e.1 - δ c0)) (φ ⟨c0, hc0⟩)) =
                (π ^ (1 + (δ e.1 - δ c0))) (φ ⟨c0, hc0⟩) := by
              rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]
            rw [this, ← Equiv.Perm.mul_apply, ← zpow_add]
            congr 2; ring
          have hr : (π ^ (-(δ e.2 - δ c0))) ((π ^ (δ e.2 - δ c0)) (φ ⟨c0, hc0⟩)) =
              φ ⟨c0, hc0⟩ := by
            rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]
            rfl
          rw [hl, hr] at hstep
          exact hstep
        · intro φ₁ hφ₁ φ₂ hφ₂ hval
          funext ⟨u, hu⟩
          rw [hphi_tree π φ₁ hφ₁ c0 hc0 u hu, hphi_tree π φ₂ hφ₂ c0 hc0 u hu, hval]
        · intro x0 hx0
          have hdvd : len π x0 ∣ D := (Finset.mem_filter.mp hx0).2
          refine ⟨fun u => (π ^ (δ u.1 - δ c0)) x0, ?_, by simp⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro i hi; exact absurd hi (hI0 i)
          · intro e he h1 h2
            have he_dvd : len π x0 ∣ (δ e.1 + 1 - δ e.2).natAbs :=
              dvd_trans hdvd (Finset.gcd_dvd he)
            have hfix : (π ^ (δ e.1 + 1 - δ e.2)) x0 = x0 :=
              (zpow_apply_eq_self_iff π x0 _).mpr he_dvd
            have hstep : π ((π ^ (δ e.1 - δ c0)) x0) =
                (π ^ (δ e.2 - δ c0)) ((π ^ (δ e.1 + 1 - δ e.2)) x0) := by
              have hL : π ((π ^ (δ e.1 - δ c0)) x0) = (π ^ (1 + (δ e.1 - δ c0))) x0 := by
                rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]
              have hR : (π ^ (δ e.2 - δ c0)) ((π ^ (δ e.1 + 1 - δ e.2)) x0) =
                  (π ^ ((δ e.2 - δ c0) + (δ e.1 + 1 - δ e.2))) x0 := by
                rw [← Equiv.Perm.mul_apply, ← zpow_add]
              rw [hL, hR]
              congr 2; ring
            rw [hstep, hfix]
      rw [hcard_eq π₁, hcard_eq π₂]
      by_cases hD0 : D = 0
      · simp [hD0]
      · have hDpos : 0 < D := Nat.pos_of_ne_zero hD0
        have hDleK : D ≤ K := by
          have hex : ∃ e ∈ E_C, (δ e.1 + 1 - δ e.2).natAbs ≠ 0 := by
            by_contra hall
            push Not at hall
            have : D = 0 := Finset.gcd_eq_zero_iff.mpr hall
            exact hD0 this
          obtain ⟨e0, he0, hne0⟩ := hex
          exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hne0)
            (Finset.gcd_dvd (f := fun e => (δ e.1 + 1 - δ e.2).natAbs) he0)).trans
            (hedge_le e0 he0)
        rw [card_len_dvd hDpos π₁, card_len_dvd hDpos π₂]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkle : k ≤ K := (Nat.le_of_dvd hDpos (Nat.mem_divisors.mp hk).1).trans hDleK
        rw [hcyc k hkle]

private def FullHom {l b n : ℕ} (E : Finset (Fin n × Fin n)) (ρ : Fin b → Fin n)
    (r_val : Fin b → X l) (π : Equiv.Perm (X l)) : Finset (Fin n → X l) :=
  Finset.univ.filter fun φ =>
    (∀ i : Fin b, φ (ρ i) = r_val i) ∧ (∀ e ∈ E, π (φ e.1) = φ e.2)

private lemma fullHom_card_eq {l b n : ℕ} (K : ℕ) (r_val : Fin b → X l)
    (π₁ π₂ : Equiv.Perm (X l))
    (hgood₁ : goodRoots K π₁ r_val) (hgood₂ : goodRoots K π₂ r_val)
    (hcyc : ∀ k ≤ K, shortCycleCount l k π₁ = shortCycleCount l k π₂)
    (E : Finset (Fin n × Fin n)) (ρ : Fin b → Fin n) (hE_card : E.card ≤ K) :
    (FullHom E ρ r_val π₁).card = (FullHom E ρ r_val π₂).card := by
  let adj : Fin n → Fin n → Prop := fun a b => (a, b) ∈ E ∨ (b, a) ∈ E
  let comp : Fin n → Finset (Fin n) := fun u =>
    Finset.univ.filter (fun v : Fin n => Relation.EqvGen adj u v)
  let Comps : Finset (Finset (Fin n)) := Finset.univ.image comp
  let E_C : Finset (Fin n) → Finset (Fin n × Fin n) := fun C => E.filter (fun e => e.1 ∈ C)
  have hmem_self : ∀ u : Fin n, u ∈ comp u := fun u =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, Relation.EqvGen.refl u⟩
  have hcomp_eq : ∀ u v : Fin n, comp u = comp v ↔ Relation.EqvGen adj u v := by
    intro u v
    constructor
    · intro h
      have hv : v ∈ comp v := hmem_self v
      rw [← h] at hv
      exact (Finset.mem_filter.mp hv).2
    · intro h
      ext w
      simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun huw => Relation.EqvGen.trans v u w (Relation.EqvGen.symm u v h) huw,
             fun hvw => Relation.EqvGen.trans u v w h hvw⟩
  have hcomp_of_mem : ∀ C ∈ Comps, ∀ u ∈ C, comp u = C := by
    intro C hC u hu
    obtain ⟨u0, _, rfl⟩ := Finset.mem_image.mp hC
    exact (hcomp_eq u u0).mpr (Relation.EqvGen.symm u0 u (Finset.mem_filter.mp hu).2)
  have hEC_mem : ∀ C ∈ Comps, ∀ e ∈ E_C C, e.1 ∈ C ∧ e.2 ∈ C := by
    intro C hC e he
    obtain ⟨heE, he1⟩ := Finset.mem_filter.mp he
    obtain ⟨u0, _, rfl⟩ := Finset.mem_image.mp hC
    refine ⟨he1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact Relation.EqvGen.trans u0 e.1 e.2 (Finset.mem_filter.mp he1).2
      (Relation.EqvGen.rel e.1 e.2 (Or.inl heE))
  have hEC_conn : ∀ C ∈ Comps, ∀ u ∈ C, ∀ v ∈ C,
      Relation.EqvGen (fun a b => (a, b) ∈ E_C C ∨ (b, a) ∈ E_C C) u v := by
    intro C hC u hu v hv
    have hrel : Relation.EqvGen adj u v := by
      obtain ⟨u0, _, rfl⟩ := Finset.mem_image.mp hC
      exact Relation.EqvGen.trans u u0 v
        (Relation.EqvGen.symm u0 u (Finset.mem_filter.mp hu).2)
        (Finset.mem_filter.mp hv).2
    have hmem_pres : ∀ a b : Fin n, Relation.EqvGen adj a b → (a ∈ C ↔ b ∈ C) := by
      intro a b hab
      obtain ⟨u0, _, rfl⟩ := Finset.mem_image.mp hC
      simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h1 => Relation.EqvGen.trans u0 a b h1 hab,
             fun h2 => Relation.EqvGen.trans u0 b a h2 (Relation.EqvGen.symm a b hab)⟩
    have hlift : ∀ a b : Fin n, Relation.EqvGen adj a b → a ∈ C →
        Relation.EqvGen (fun p q => (p, q) ∈ E_C C ∨ (q, p) ∈ E_C C) a b := by
      intro a b hab
      induction hab with
      | rel x y hxy =>
        intro hx
        rcases hxy with h1 | h2
        · exact Relation.EqvGen.rel x y (Or.inl (Finset.mem_filter.mpr ⟨h1, hx⟩))
        · have hy : y ∈ C := (hmem_pres x y (Relation.EqvGen.rel x y (Or.inr h2))).mp hx
          exact Relation.EqvGen.rel x y (Or.inr (Finset.mem_filter.mpr ⟨h2, hy⟩))
      | refl x => intro _; exact Relation.EqvGen.refl x
      | symm x y hxy ih =>
        intro hy
        have hx : x ∈ C := (hmem_pres x y hxy).mpr hy
        exact Relation.EqvGen.symm x y (ih hx)
      | trans x y z hxy hyz ih1 ih2 =>
        intro hx
        have hy : y ∈ C := (hmem_pres x y hxy).mp hx
        exact Relation.EqvGen.trans x y z (ih1 hx) (ih2 hy)
    exact hlift u v hrel hu
  have hprod : ∀ (π : Equiv.Perm (X l)),
      (FullHom E ρ r_val π).card =
        ∏ C : {C // C ∈ Comps}, (CompHom C.1 (E_C C.1) ρ r_val π).card := by
    intro π
    let eqv : {φ // φ ∈ FullHom E ρ r_val π} ≃
        ∀ C : {C // C ∈ Comps}, {ψ // ψ ∈ CompHom C.1 (E_C C.1) ρ r_val π} :=
      { toFun := fun ⟨φ, hφ⟩ C =>
          ⟨fun u => φ u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun i hi => (Finset.mem_filter.mp hφ).2.1 i,
            fun e he _ _ => (Finset.mem_filter.mp hφ).2.2 e (Finset.mem_filter.mp he).1⟩⟩
        invFun := fun F =>
          ⟨fun u => (F ⟨comp u, Finset.mem_image_of_mem comp (Finset.mem_univ u)⟩).1
              ⟨u, hmem_self u⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun i => (Finset.mem_filter.mp
              (F ⟨comp (ρ i), Finset.mem_image_of_mem comp (Finset.mem_univ _)⟩).2).2.1
                i (hmem_self (ρ i)),
            fun e he => by
              have hceq : comp e.1 = comp e.2 :=
                (hcomp_eq e.1 e.2).mpr (Relation.EqvGen.rel e.1 e.2 (Or.inl he))
              have hsubeq : (⟨comp e.1, Finset.mem_image_of_mem comp (Finset.mem_univ e.1)⟩ :
                  {C // C ∈ Comps}) =
                  ⟨comp e.2, Finset.mem_image_of_mem comp (Finset.mem_univ e.2)⟩ :=
                Subtype.ext hceq
              have he2 : e.2 ∈ comp e.1 := by rw [hceq]; exact hmem_self e.2
              have hstep := (Finset.mem_filter.mp
                (F ⟨comp e.1, Finset.mem_image_of_mem comp (Finset.mem_univ e.1)⟩).2).2.2
                  e (Finset.mem_filter.mpr ⟨he, hmem_self e.1⟩) (hmem_self e.1) he2
              have hcast : ∀ (C₁ C₂ : {C // C ∈ Comps}) (h : C₁ = C₂)
                  (w : Fin n) (hw1 : w ∈ C₁.1) (hw2 : w ∈ C₂.1),
                  (F C₁).1 ⟨w, hw1⟩ = (F C₂).1 ⟨w, hw2⟩ := by
                intro C₁ C₂ h w hw1 hw2; subst h; rfl
              rw [hstep]
              exact hcast _ _ hsubeq e.2 he2 (hmem_self e.2)⟩⟩
        left_inv := fun ⟨φ, _⟩ => by
          apply Subtype.ext; funext u; rfl
        right_inv := fun F => by
          funext C
          apply Subtype.ext; funext ⟨u, hu⟩
          have hsubeq : (⟨comp u, Finset.mem_image_of_mem comp (Finset.mem_univ u)⟩ :
              {C // C ∈ Comps}) = C := Subtype.ext (hcomp_of_mem C.1 C.2 u hu)
          have hcast : ∀ (C₁ C₂ : {C // C ∈ Comps}) (h : C₁ = C₂)
              (w : Fin n) (hw1 : w ∈ C₁.1) (hw2 : w ∈ C₂.1),
              (F C₁).1 ⟨w, hw1⟩ = (F C₂).1 ⟨w, hw2⟩ := by
            intro C₁ C₂ h w hw1 hw2; subst h; rfl
          exact hcast _ _ hsubeq u (hmem_self u) hu }
    rw [← Fintype.card_coe (FullHom E ρ r_val π), Fintype.card_congr eqv, Fintype.card_pi]
    refine Finset.prod_congr rfl fun C _ => Fintype.card_coe _
  rw [hprod π₁, hprod π₂]
  refine Finset.prod_congr rfl fun C _ => ?_
  obtain ⟨u0, _, hu0⟩ := Finset.mem_image.mp C.2
  have hCne : C.1.Nonempty := ⟨u0, hu0 ▸ hmem_self u0⟩
  exact compHom_card_eq K r_val π₁ π₂ hgood₁ hgood₂ hcyc C.1 (E_C C.1) ρ
    hCne (hEC_mem C.1 C.2) ((Finset.card_filter_le _ _).trans hE_card) (hEC_conn C.1 C.2)

/-! ### Injective homomorphism count invariance by strong induction -/

private def InjHom {l b n : ℕ} (E : Finset (Fin n × Fin n)) (ρ : Fin b → Fin n)
    (r_val : Fin b → X l) (π : Equiv.Perm (X l)) : Finset (Fin n → X l) :=
  Finset.univ.filter fun φ =>
    Function.Injective φ ∧ (∀ i : Fin b, φ (ρ i) = r_val i) ∧ (∀ e ∈ E, π (φ e.1) = φ e.2)

private lemma injHom_card_eq {l b : ℕ} (K : ℕ) (r_val : Fin b → X l)
    (π₁ π₂ : Equiv.Perm (X l))
    (hgood₁ : goodRoots K π₁ r_val) (hgood₂ : goodRoots K π₂ r_val)
    (hcyc : ∀ k ≤ K, shortCycleCount l k π₁ = shortCycleCount l k π₂) :
    ∀ (n : ℕ) (E : Finset (Fin n × Fin n)) (ρ : Fin b → Fin n),
      E.card ≤ K →
      (InjHom E ρ r_val π₁).card = (InjHom E ρ r_val π₂).card := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E ρ hE_card
    let kerRel : (Fin n → X l) → (Fin n → Fin n → Bool) := fun φ u v => decide (φ u = φ v)
    let idRel : Fin n → Fin n → Bool := fun u v => decide (u = v)
    let EqRels : Finset (Fin n → Fin n → Bool) :=
      Finset.univ.filter fun R => Equivalence (fun u v => R u v = true)
    have hid_mem : idRel ∈ EqRels := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      refine ⟨fun u => by simp [idRel], fun {u v} h => ?_, fun {u v w} h1 h2 => ?_⟩
      · simp only [idRel, decide_eq_true_eq] at h ⊢; exact h.symm
      · simp only [idRel, decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2
    have hsplit : ∀ (π : Equiv.Perm (X l)),
        (FullHom E ρ r_val π).card =
          (InjHom E ρ r_val π).card +
            ∑ R ∈ EqRels.erase idRel, ((FullHom E ρ r_val π).filter (fun φ => kerRel φ = R)).card := by
      intro π
      have hpart : (FullHom E ρ r_val π).card =
          ∑ R ∈ EqRels, ((FullHom E ρ r_val π).filter (fun φ => kerRel φ = R)).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (t := EqRels) (g := kerRel)]
        · refine Finset.sum_congr rfl fun R _ => by rw [Finset.card_eq_sum_ones]
        · intro φ _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          refine ⟨fun u => by simp [kerRel], fun {u v} h => ?_, fun {u v w} h1 h2 => ?_⟩
          · simp only [kerRel, decide_eq_true_eq] at h ⊢; exact h.symm
          · simp only [kerRel, decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2
      rw [hpart, ← Finset.add_sum_erase EqRels _ hid_mem]
      congr 1
      have hfilt_id : (FullHom E ρ r_val π).filter (fun φ => kerRel φ = idRel) =
          InjHom E ρ r_val π := by
        ext φ
        simp only [FullHom, InjHom, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨h1, h2⟩, hker⟩
          refine ⟨fun u v huv => ?_, h1, h2⟩
          have huv' : kerRel φ u v = idRel u v := congrFun (congrFun hker u) v
          simp only [kerRel, idRel, huv, decide_true] at huv'
          exact of_decide_eq_true huv'.symm
        · rintro ⟨hinj, h1, h2⟩
          refine ⟨⟨h1, h2⟩, ?_⟩
          funext u v
          simp only [kerRel, idRel]
          exact decide_eq_decide.mpr ⟨fun h => hinj h, fun h => congrArg φ h⟩
      rw [hfilt_id]
    have hfull := fullHom_card_eq K r_val π₁ π₂ hgood₁ hgood₂ hcyc E ρ hE_card
    rw [hsplit π₁, hsplit π₂] at hfull
    have hsum_eq :
        ∑ R ∈ EqRels.erase idRel, ((FullHom E ρ r_val π₁).filter (fun φ => kerRel φ = R)).card =
        ∑ R ∈ EqRels.erase idRel, ((FullHom E ρ r_val π₂).filter (fun φ => kerRel φ = R)).card := by
      refine Finset.sum_congr rfl fun R hR => ?_
      have hRne : R ≠ idRel := (Finset.mem_erase.mp hR).1
      have hReqv : Equivalence (fun u v => R u v = true) :=
        (Finset.mem_filter.mp (Finset.mem_erase.mp hR).2).2
      let S_R : Setoid (Fin n) := ⟨fun u v => R u v = true, hReqv⟩
      let m : ℕ := Fintype.card (Quotient S_R)
      let eqvQ : Quotient S_R ≃ Fin m := Fintype.equivFin (Quotient S_R)
      let q : Fin n → Fin m := fun u => eqvQ (Quotient.mk S_R u)
      have hq_iff : ∀ u v : Fin n, q u = q v ↔ R u v = true := fun u v => by
        simp only [q, Equiv.apply_eq_iff_eq, Quotient.eq]
        rfl
      have hq_surj : Function.Surjective q := eqvQ.surjective.comp Quotient.mk_surjective
      have hq_not_inj : ¬ Function.Injective q := by
        intro hinj
        apply hRne
        funext u v
        by_cases h : R u v = true
        · have huv : u = v := hinj ((hq_iff u v).mpr h)
          simp [idRel, huv, hReqv.1 v]
        · have hne : u ≠ v := fun huv => h (huv ▸ hReqv.1 u)
          have hfalse : R u v = false := Bool.eq_false_iff.mpr h
          simp [idRel, hfalse, hne]
      have hmltn : m < n := by
        have hle : m ≤ n := by
          have := Fintype.card_le_of_surjective q hq_surj
          simpa using this
        rcases eq_or_lt_of_le hle with hmeq | hlt
        · exfalso
          let e' : Fin m ≃ Fin n := Fintype.equivOfCardEq (by simp [hmeq])
          have hinj' : Function.Injective (e' ∘ q) :=
            (Finite.injective_iff_surjective (f := e' ∘ q)).mpr (e'.surjective.comp hq_surj)
          exact hq_not_inj (fun a b hab => hinj' (congrArg e' hab))
        · exact hlt
      let E_R : Finset (Fin m × Fin m) := E.image (Prod.map q q)
      let ρ_R : Fin b → Fin m := q ∘ ρ
      have hER_card : E_R.card ≤ K := Finset.card_image_le.trans hE_card
      have hfiber_eq : ∀ (π : Equiv.Perm (X l)),
          ((FullHom E ρ r_val π).filter (fun φ => kerRel φ = R)).card =
            (InjHom E_R ρ_R r_val π).card := by
        intro π
        refine Finset.card_bij (fun φ hφ => fun y : Fin m =>
            Quotient.liftOn (eqvQ.symm y) φ (fun u v huv => by
              have hker := (Finset.mem_filter.mp hφ).2
              have heq := congrFun (congrFun hker u) v
              have hRuv : R u v = true := huv
              rw [hRuv] at heq
              exact of_decide_eq_true heq)) ?_ ?_ ?_
        · intro φ hφ
          have hφ_full := (Finset.mem_filter.mp hφ).1
          have hφ_ker := (Finset.mem_filter.mp hφ).2
          have hφ_roots := (Finset.mem_filter.mp hφ_full).2.1
          have hφ_edges := (Finset.mem_filter.mp hφ_full).2.2
          have hdesc : ∀ u : Fin n,
              Quotient.liftOn (eqvQ.symm (q u)) φ (fun a b hab => by
                have heq := congrFun (congrFun hφ_ker a) b
                have hRab : R a b = true := hab
                rw [hRab] at heq
                exact of_decide_eq_true heq) = φ u := fun u => by
            simp only [q, Equiv.symm_apply_apply, Quotient.liftOn_mk]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          · intro y₁ y₂ hy
            obtain ⟨u₁, rfl⟩ := hq_surj y₁
            obtain ⟨u₂, rfl⟩ := hq_surj y₂
            dsimp only at hy
            rw [hdesc u₁, hdesc u₂] at hy
            have heq := congrFun (congrFun hφ_ker u₁) u₂
            simp only [kerRel, hy, decide_true] at heq
            exact (hq_iff u₁ u₂).mpr heq.symm
          · intro i
            change Quotient.liftOn (eqvQ.symm (q (ρ i))) φ _ = r_val i
            rw [hdesc (ρ i)]
            exact hφ_roots i
          · intro e he
            obtain ⟨⟨u, v⟩, huvE, rfl⟩ := Finset.mem_image.mp he
            simp only [Prod.map_apply]
            rw [hdesc u, hdesc v]
            exact hφ_edges (u, v) huvE
        · intro φ₁ hφ₁ φ₂ hφ₂ hψ
          funext u
          have h1 := congrFun hψ (q u)
          simpa only [q, Equiv.symm_apply_apply, Quotient.liftOn_mk] using h1
        · intro ψ hψ
          have hψ_inj := (Finset.mem_filter.mp hψ).2.1
          have hψ_roots := (Finset.mem_filter.mp hψ).2.2.1
          have hψ_edges := (Finset.mem_filter.mp hψ).2.2.2
          refine ⟨ψ ∘ q, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
            · intro i; exact hψ_roots i
            · intro e he
              exact hψ_edges (q e.1, q e.2) (Finset.mem_image.mpr ⟨e, he, rfl⟩)
            · funext u v
              simp only [kerRel, Function.comp_apply]
              by_cases hRuv : R u v = true
              · have hqeq : q u = q v := (hq_iff u v).mpr hRuv
                simp [hqeq, hRuv]
              · have hqne : q u ≠ q v := fun h => hRuv ((hq_iff u v).mp h)
                have hψne : ψ (q u) ≠ ψ (q v) := fun h => hqne (hψ_inj h)
                have hRfalse : R u v = false := Bool.eq_false_iff.mpr hRuv
                simp [hψne, hRfalse]
          · funext y
            obtain ⟨u, rfl⟩ := hq_surj y
            simp only [q, Equiv.symm_apply_apply, Quotient.liftOn_mk, Function.comp_apply]
      rw [hfiber_eq π₁, hfiber_eq π₂]
      exact ih m hmltn E_R ρ_R hER_card
    rw [hsum_eq] at hfull
    exact Nat.add_right_cancel hfull

/-! ### Arrow-graph inclusion-exclusion theorem on VPerm l K -/

private lemma conjAvg_add {l b : ℕ} (r : Fin b → X l) (f g : Equiv.Perm (X l) → ℝ)
    (π : Equiv.Perm (X l)) :
    conjAvg r (f + g) π = conjAvg r f π + conjAvg r g π := by
  unfold conjAvg
  simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add]

private lemma conjAvg_smul {l b : ℕ} (r : Fin b → X l) (c : ℝ) (f : Equiv.Perm (X l) → ℝ)
    (π : Equiv.Perm (X l)) :
    conjAvg r (c • f) π = c * conjAvg r f π := by
  unfold conjAvg
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

private lemma conjAvg_sum {l b : ℕ} {ι : Type*} (s : Finset ι) (r : Fin b → X l)
    (F : ι → Equiv.Perm (X l) → ℝ) (π : Equiv.Perm (X l)) :
    conjAvg r (∑ i ∈ s, F i) π = ∑ i ∈ s, conjAvg r (F i) π := by
  unfold conjAvg
  simp only [Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma conjAvg_of_inv {l b : ℕ} (r : Fin b → X l) (f : Equiv.Perm (X l) → ℝ)
    (hinv : ∀ γ : stab r, ∀ π : Equiv.Perm (X l), f (γ.1 * π * γ.1⁻¹) = f π)
    (π : Equiv.Perm (X l)) :
    conjAvg r f π = f π := by
  unfold conjAvg
  have hconst : ∀ γ ∈ (Finset.univ : Finset (stab r)), f (γ.1 * π * γ.1⁻¹) = f π :=
    fun γ _ => hinv γ π
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (Fintype.card (stab r) : ℝ) := by positivity
  field_simp [hpos.ne']

private lemma conjAvg_indicator_eq {l b : ℕ} (K : ℕ) (r : Fin b ↪ X l)
    (S : Finset (X l)) (hS : S.card ≤ K) (α : {x : X l // x ∈ S} → X l)
    (π₁ π₂ : Equiv.Perm (X l))
    (hgood₁ : goodRoots K π₁ r) (hgood₂ : goodRoots K π₂ r)
    (hcyc : ∀ k ≤ K, shortCycleCount l k π₁ = shortCycleCount l k π₂) :
    conjAvg r (fun π => if ∀ x : {x : X l // x ∈ S}, π x.1 = α x then (1 : ℝ) else 0) π₁ =
    conjAvg r (fun π => if ∀ x : {x : X l // x ∈ S}, π x.1 = α x then (1 : ℝ) else 0) π₂ := by
  let U : Finset (X l) := S ∪ (Finset.univ.image α) ∪ (Finset.univ.image (fun i : Fin b => r i))
  have hSU : ∀ x : {x : X l // x ∈ S}, x.1 ∈ U := fun x =>
    Finset.mem_union_left _ (Finset.mem_union_left _ x.2)
  have hαU : ∀ x : {x : X l // x ∈ S}, α x ∈ U := fun x =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem α (Finset.mem_univ x)))
  have hrU : ∀ i : Fin b, r i ∈ U := fun i =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j : Fin b => r j) (Finset.mem_univ i))
  let n : ℕ := Fintype.card {u : X l // u ∈ U}
  let eU : {u : X l // u ∈ U} ≃ Fin n := Fintype.equivFin {u : X l // u ∈ U}
  let E : Finset (Fin n × Fin n) :=
    Finset.univ.image (fun x : {x : X l // x ∈ S} => (eU ⟨x.1, hSU x⟩, eU ⟨α x, hαU x⟩))
  let ρ : Fin b → Fin n := fun i => eU ⟨r i, hrU i⟩
  have hE_card : E.card ≤ K := by
    have h1 : E.card ≤ Fintype.card {x : X l // x ∈ S} := Finset.card_image_le
    rw [Fintype.card_coe] at h1
    exact h1.trans hS
  have hrew : ∀ (π : Equiv.Perm (X l)),
      conjAvg r (fun σ => if ∀ x : {x : X l // x ∈ S}, σ x.1 = α x then (1 : ℝ) else 0) π =
        (1 / (Fintype.card (stab r) : ℝ)) *
          (((InjHom E ρ r π).card * (V l - U.card).factorial : ℕ) : ℝ) := by
    intro π
    unfold conjAvg
    congr 1
    let invEqv : stab r ≃ stab r := Equiv.inv (stab r)
    rw [Fintype.sum_equiv invEqv
      (fun γ : stab r => if ∀ x : {x : X l // x ∈ S}, (γ.1 * π * γ.1⁻¹) x.1 = α x then (1 : ℝ) else 0)
      (fun γ : stab r => if ∀ x : {x : X l // x ∈ S}, π (γ.1 x.1) = γ.1 (α x) then (1 : ℝ) else 0)
      (fun γ => by
        dsimp only [invEqv, Equiv.inv_apply]
        have hcond : (∀ x : {x : X l // x ∈ S}, (γ.1 * π * γ.1⁻¹) x.1 = α x) ↔
            (∀ x : {x : X l // x ∈ S}, π ((γ⁻¹).1 x.1) = (γ⁻¹).1 (α x)) := by
          refine forall_congr' fun x => ?_
          have hinv : (γ⁻¹).1 = γ.1⁻¹ := rfl
          rw [hinv]
          have h1 : (γ.1 * π * γ.1⁻¹) x.1 = γ.1 (π (γ.1⁻¹ x.1)) := by
            simp [Equiv.Perm.mul_apply]
          rw [h1]
          constructor
          · intro h
            have := congrArg (⇑γ.1⁻¹) h
            simpa using this
          · intro h
            have := congrArg (⇑γ.1) h
            simpa using this
        exact ite_congr (propext hcond) (fun _ => rfl) (fun _ => rfl))]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast
    let GoodStab := Finset.univ.filter fun γ : stab r =>
      ∀ x : {x : X l // x ∈ S}, π (γ.1 x.1) = γ.1 (α x)
    let res : stab r → (Fin n → X l) := fun γ k => γ.1 (eU.symm k).1
    have hmaps : ∀ γ ∈ GoodStab, res γ ∈ InjHom E ρ r π := by
      intro γ hγ
      have hγ_cond := (Finset.mem_filter.mp hγ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · intro k₁ k₂ hk
        have h1 : (eU.symm k₁).1 = (eU.symm k₂).1 := γ.1.injective hk
        exact eU.symm.injective (Subtype.ext h1)
      · intro i
        simp only [res, ρ, Equiv.symm_apply_apply]
        exact γ.2 i
      · intro e he
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
        simp only [res, Equiv.symm_apply_apply]
        exact hγ_cond x
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ φ ∈ InjHom E ρ r π,
        (∑ _γ ∈ GoodStab.filter (fun γ => res γ = φ), 1) = (V l - U.card).factorial := by
      intro φ hφ
      rw [← Finset.card_eq_sum_ones]
      have hφ_inj := (Finset.mem_filter.mp hφ).2.1
      have hφ_roots := (Finset.mem_filter.mp hφ).2.2.1
      have hφ_edges := (Finset.mem_filter.mp hφ).2.2.2
      let imgU : Finset (X l) := Finset.univ.image φ
      have hcard_imgU : imgU.card = U.card := by
        rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin]
        exact Fintype.card_coe U
      have hcard_compl : Fintype.card {y : X l // y ∉ U} = Fintype.card {y : X l // y ∉ imgU} := by
        have h1 : Fintype.card {y : X l // y ∉ U} = V l - U.card := by
          rw [Fintype.card_subtype_compl, card_X l, Fintype.card_coe]
        have h2 : Fintype.card {y : X l // y ∉ imgU} = V l - imgU.card := by
          rw [Fintype.card_subtype_compl, card_X l, Fintype.card_coe]
        rw [h1, h2, hcard_imgU]
      have hcard_val : Fintype.card {y : X l // y ∉ U} = V l - U.card := by
        rw [Fintype.card_subtype_compl, card_X l, Fintype.card_coe]
      let eCompl : {y : X l // y ∉ U} ≃ {y : X l // y ∉ imgU} := Fintype.equivOfCardEq hcard_compl
      let eqvFib : {γ : stab r // γ ∈ GoodStab.filter (fun γ => res γ = φ)} ≃
          ({y : X l // y ∉ U} ≃ {y : X l // y ∉ imgU}) :=
        { toFun := fun ⟨γ, hγ⟩ =>
            have hres : res γ = φ := (Finset.mem_filter.mp hγ).2
            have hmap : ∀ y : X l, y ∈ U ↔ γ.1 y ∈ imgU := fun y => by
              constructor
              · intro hy
                refine Finset.mem_image.mpr ⟨eU ⟨y, hy⟩, Finset.mem_univ _, ?_⟩
                rw [← hres]
                simp [res]
              · intro hgy
                obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hgy
                rw [← hres] at hk
                have hyeq : (eU.symm k).1 = y := γ.1.injective hk
                exact hyeq ▸ (eU.symm k).2
            { toFun := fun ⟨y, hy⟩ => ⟨γ.1 y, fun h => hy ((hmap y).mpr h)⟩
              invFun := fun ⟨z, hz⟩ => ⟨γ.1⁻¹ z, fun h => hz (by
                have := (hmap (γ.1⁻¹ z)).mp h
                simpa using this)⟩
              left_inv := fun ⟨y, _⟩ => Subtype.ext (by simp)
              right_inv := fun ⟨z, _⟩ => Subtype.ext (by simp) }
          invFun := fun ψ =>
            have hφ_inv : ∀ y : X l, y ∈ imgU → ∃! k : Fin n, φ k = y := fun y hy => by
              obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hy
              exact ⟨k, hk, fun k' hk' => hφ_inj (hk'.trans hk.symm)⟩
            let toF : X l → X l := fun y =>
              if hy : y ∈ U then φ (eU ⟨y, hy⟩) else (ψ ⟨y, hy⟩).1
            let invF : X l → X l := fun z =>
              if hz : z ∈ imgU then (eU.symm (Classical.choose (Finset.mem_image.mp hz))).1
              else (ψ.symm ⟨z, hz⟩).1
            let σ : Equiv.Perm (X l) :=
              { toFun := toF
                invFun := invF
                left_inv := fun y => by
                  dsimp only [toF, invF]
                  by_cases hy : y ∈ U
                  · simp only [hy, dite_true]
                    have himg : φ (eU ⟨y, hy⟩) ∈ imgU :=
                      Finset.mem_image_of_mem φ (Finset.mem_univ _)
                    simp only [himg, dite_true]
                    have hspec := (Classical.choose_spec (Finset.mem_image.mp himg)).2
                    have hk : Classical.choose (Finset.mem_image.mp himg) = eU ⟨y, hy⟩ :=
                      hφ_inj hspec
                    rw [hk, Equiv.symm_apply_apply]
                  · simp only [hy, dite_false]
                    have hnot : (ψ ⟨y, hy⟩).1 ∉ imgU := (ψ ⟨y, hy⟩).2
                    simp only [hnot, dite_false, Subtype.coe_eta, Equiv.symm_apply_apply]
                right_inv := fun z => by
                  dsimp only [toF, invF]
                  by_cases hz : z ∈ imgU
                  · simp only [hz, dite_true]
                    have hmem : (eU.symm (Classical.choose (Finset.mem_image.mp hz))).1 ∈ U :=
                      (eU.symm (Classical.choose (Finset.mem_image.mp hz))).2
                    simp only [hmem, dite_true, Subtype.coe_eta, Equiv.apply_symm_apply]
                    exact (Classical.choose_spec (Finset.mem_image.mp hz)).2
                  · simp only [hz, dite_false]
                    have hnot : (ψ.symm ⟨z, hz⟩).1 ∉ U := (ψ.symm ⟨z, hz⟩).2
                    simp only [hnot, dite_false, Subtype.coe_eta, Equiv.apply_symm_apply] }
            have hσ_stab : σ ∈ stab r := fun i => by
              change toF (r i) = r i
              simp only [toF, hrU i, dite_true]
              exact hφ_roots i
            have hσ_res : res ⟨σ, hσ_stab⟩ = φ := by
              funext k
              change toF (eU.symm k).1 = φ k
              simp only [toF, (eU.symm k).2, dite_true, Subtype.coe_eta, Equiv.apply_symm_apply]
            have hσ_good : (⟨σ, hσ_stab⟩ : stab r) ∈ GoodStab := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => ?_⟩
              have he : (eU ⟨x.1, hSU x⟩, eU ⟨α x, hαU x⟩) ∈ E :=
                Finset.mem_image_of_mem _ (Finset.mem_univ x)
              have hedge := hφ_edges _ he
              rw [← hσ_res] at hedge
              simpa only [res, Equiv.symm_apply_apply] using hedge
            ⟨⟨σ, hσ_stab⟩, Finset.mem_filter.mpr ⟨hσ_good, hσ_res⟩⟩
          left_inv := fun ⟨⟨γ, hγstab⟩, hγ⟩ => by
            apply Subtype.ext; apply Subtype.ext
            refine Equiv.ext fun y => ?_
            have hres : res ⟨γ, hγstab⟩ = φ := (Finset.mem_filter.mp hγ).2
            by_cases hy : y ∈ U
            · change (if h : y ∈ U then φ (eU ⟨y, h⟩) else _) = γ y
              simp only [hy, dite_true]
              rw [← hres]
              simp [res]
            · change (if h : y ∈ U then _ else γ y) = γ y
              simp [hy]
          right_inv := fun ψ => by
            refine Equiv.ext fun ⟨y, hy⟩ => Subtype.ext ?_
            change (if h : y ∈ U then _ else (ψ ⟨y, h⟩).1) = (ψ ⟨y, hy⟩).1
            simp [hy] }
      rw [← Fintype.card_coe (GoodStab.filter (fun γ => res γ = φ)),
        Fintype.card_congr eqvFib]
      let eqvPerm : ({y : X l // y ∉ U} ≃ {y : X l // y ∉ imgU}) ≃
          Equiv.Perm {y : X l // y ∉ U} :=
        { toFun := fun ψ => ψ.trans eCompl.symm
          invFun := fun σ => σ.trans eCompl
          left_inv := fun ψ => by ext y; simp
          right_inv := fun σ => by ext y; simp }
      rw [Fintype.card_congr eqvPerm, Fintype.card_perm, hcard_val]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  rw [hrew π₁, hrew π₂, injHom_card_eq K r π₁ π₂ hgood₁ hgood₂ hcyc n E ρ hE_card]

/-- Arrow-graph inclusion-exclusion theorem:
Any stab(r)-conjugation-invariant function in VPerm l K takes the same value on any
two permutations having good roots r and identical short cycle counts up to length K. -/
theorem arrow_graph_invariance {l b : ℕ} (K : ℕ) (r : Fin b ↪ X l)
    (f : Equiv.Perm (X l) → ℝ)
    (hfV : f ∈ VPerm l K)
    (hfinv : ∀ γ : stab r, ∀ π : Equiv.Perm (X l), f (γ.1 * π * γ.1⁻¹) = f π)
    (π₁ π₂ : Equiv.Perm (X l))
    (hgood₁ : goodRoots K π₁ r) (hgood₂ : goodRoots K π₂ r)
    (hcyc : ∀ k ≤ K, shortCycleCount l k π₁ = shortCycleCount l k π₂) :
    f π₁ = f π₂ := by
  rw [← conjAvg_of_inv r f hfinv π₁, ← conjAvg_of_inv r f hfinv π₂]
  unfold VPerm at hfV
  refine Submodule.span_induction (p := fun g _ => conjAvg r g π₁ = conjAvg r g π₂)
    ?_ ?_ ?_ ?_ hfV
  · intro g hg
    obtain ⟨S, hScard, hgS⟩ := hg
    let c : ({x : X l // x ∈ S} → X l) → ℝ := fun α =>
      if h : ∃ σ : Equiv.Perm (X l), ∀ x : {x : X l // x ∈ S}, σ x.1 = α x
      then g (Classical.choose h) else 0
    have hg_eq : g = ∑ α : {x : X l // x ∈ S} → X l,
        c α • (fun π : Equiv.Perm (X l) =>
          if ∀ x : {x : X l // x ∈ S}, π x.1 = α x then (1 : ℝ) else 0) := by
      funext π
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (fun x : {x : X l // x ∈ S} => π x.1)]
      · have hex : ∃ σ : Equiv.Perm (X l), ∀ x : {x : X l // x ∈ S}, σ x.1 = π x.1 :=
          ⟨π, fun _ => rfl⟩
        have hall : ∀ x : {x : X l // x ∈ S}, π x.1 = π x.1 := fun _ => rfl
        rw [ite_eq_left hall, mul_one]
        simp only [c, dite_eq_left hex]
        exact (hgS (Classical.choose hex) π (fun y hy =>
          Classical.choose_spec hex ⟨y, hy⟩)).symm
      · intro α _ hne
        have hnot : ¬ ∀ x : {x : X l // x ∈ S}, π x.1 = α x := fun h => hne (funext h).symm
        rw [ite_eq_right hnot, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hg_eq, conjAvg_sum, conjAvg_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [conjAvg_smul, conjAvg_smul,
      conjAvg_indicator_eq K r S hScard α π₁ π₂ hgood₁ hgood₂ hcyc]
  · unfold conjAvg; simp
  · intro g₁ g₂ _ _ ih1 ih2
    rw [conjAvg_add, conjAvg_add, ih1, ih2]
  · intro a g _ ih
    rw [conjAvg_smul, conjAvg_smul, ih]

/-- Packaging of arrow_graph_invariance: produces a function F depending ONLY on
short cycle counts up to K that agrees with f on all permutations with goodRoots K · r. -/
theorem arrow_graph_exists_shortCycle_fn {l b : ℕ} (K : ℕ) (r : Fin b ↪ X l)
    (f : Equiv.Perm (X l) → ℝ)
    (hfV : f ∈ VPerm l K)
    (hfinv : ∀ γ : stab r, ∀ π : Equiv.Perm (X l), f (γ.1 * π * γ.1⁻¹) = f π) :
    ∃ F : Equiv.Perm (X l) → ℝ,
      (∀ π₁ π₂ : Equiv.Perm (X l),
        (∀ k ≤ K, shortCycleCount l k π₁ = shortCycleCount l k π₂) → F π₁ = F π₂) ∧
      (∀ π : Equiv.Perm (X l), goodRoots K π r → f π = F π) := by
  let P : Equiv.Perm (X l) → Prop := fun π =>
    ∃ π' : Equiv.Perm (X l), goodRoots K π' r ∧
      ∀ k ≤ K, shortCycleCount l k π' = shortCycleCount l k π
  let F : Equiv.Perm (X l) → ℝ := fun π =>
    if h : P π then f (Classical.choose h) else 0
  refine ⟨F, ?_, ?_⟩
  · intro π₁ π₂ hcyc
    have hPiff : P π₁ ↔ P π₂ := by
      constructor
      · rintro ⟨π', hg, hc⟩; exact ⟨π', hg, fun k hk => (hc k hk).trans (hcyc k hk)⟩
      · rintro ⟨π', hg, hc⟩; exact ⟨π', hg, fun k hk => (hc k hk).trans (hcyc k hk).symm⟩
    by_cases h1 : P π₁
    · have h2 : P π₂ := hPiff.mp h1
      simp only [F, dite_eq_left h1, dite_eq_left h2]
      have hs1 := Classical.choose_spec h1
      have hs2 := Classical.choose_spec h2
      exact arrow_graph_invariance K r f hfV hfinv _ _ hs1.1 hs2.1
        (fun k hk => (hs1.2 k hk).trans ((hcyc k hk).trans (hs2.2 k hk).symm))
    · have h2 : ¬ P π₂ := mt hPiff.mpr h1
      simp only [F, dite_eq_right h1, dite_eq_right h2]
  · intro π hgood
    have hP : P π := ⟨π, hgood, fun _ _ => rfl⟩
    simp only [F, dite_eq_left hP]
    have hs := Classical.choose_spec hP
    exact arrow_graph_invariance K r f hfV hfinv π _ hgood hs.1
      (fun k hk => (hs.2 k hk).symm)

end FerroBridge
