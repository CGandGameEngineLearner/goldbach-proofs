import Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.MassAndArcs5

/-
Direct box bound on missing any arc in bigArcs.
Adapted from EDGE-Public (quantum-ferromagnets-cycles-diffusion V01, commit
966754083afb10833d85582cd4d2590ecd8db476).
-/

noncomputable section
namespace FerroODCM

open Equiv Equiv.Perm Finset Function Matrix Filter Topology
open scoped Classical BigOperators Matrix

section MassAndArcs6

private lemma prod_two_zpow_neg_ite {α : Type*} [DecidableEq α] (s : Finset α) (P : α → Prop) :
    ∏ i ∈ s, (2 : ℝ) ^ (-(if P i then (1 : ℤ) else 0)) =
      (2 : ℝ) ^ (-((s.filter P).card : ℤ)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.filter_insert]
    by_cases hpa : P a
    · rw [ite_eq_left hpa, ite_eq_left hpa, Finset.card_insert_of_notMem (by simp [ha])]
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; omega
    · rw [ite_eq_right hpa, ite_eq_right hpa]; simp

private lemma arc_inj_vs_all_le {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (B : Finset X) (hBpos : 0 < B.card) (hk : k ≤ B.card) (g : (Fin k → B) → ℝ)
    (hg0 : ∀ f, 0 ≤ g f) (hg1 : ∀ f, g f ≤ 1) :
    ((injTuples k B).card : ℝ)⁻¹ * ∑ f ∈ injTuples k B, g f ≤
      ((B.card : ℝ) ^ k)⁻¹ * ∑ f : Fin k → B, g f + (k : ℝ) ^ 2 / (B.card : ℝ) := by
  have hBposR : (0 : ℝ) < B.card := by exact_mod_cast hBpos
  have hinj_pos : 0 < (injTuples k B).card := by
    rw [card_injTuples]; exact Nat.descFactorial_pos.mpr hk
  have hinj_posR : (0 : ℝ) < (injTuples k B).card := by exact_mod_cast hinj_pos
  set S := injTuples k B
  set T' := (univ : Finset (Fin k → B))
  have hTcard : (T'.card : ℝ) = (B.card : ℝ) ^ k := by simp [T', Fintype.card_fin]
  have hST : S ⊆ T' := Finset.subset_univ S
  have hnoninj : (T'.card : ℝ) - (S.card : ℝ) ≤ (k : ℝ) ^ 2 * (B.card : ℝ) ^ (k - 1) := by
    have hsub : T' \ S ⊆ (univ.filter fun p : Fin k × Fin k => p.1 ≠ p.2).biUnion
        (fun p => univ.filter fun f : Fin k → B => f p.1 = f p.2) := by
      intro f hf
      have hn : ¬Function.Injective f := by
        have := (Finset.mem_sdiff.mp hf).2; simp [S, injTuples] at this; exact this
      unfold Function.Injective at hn; push Not at hn
      obtain ⟨i, j, heq, hne⟩ := hn
      exact mem_biUnion.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hne⟩, mem_filter.mpr ⟨mem_univ _, heq⟩⟩
    have hpair : ∀ p : Fin k × Fin k, p.1 ≠ p.2 →
        (univ.filter fun f : Fin k → B => f p.1 = f p.2).card = B.card ^ (k - 1) := by
      intro ⟨i, j⟩ hne; rw [← Fintype.card_subtype]
      let e : {f : Fin k → B // f i = f j} ≃ ({t : Fin k // t ≠ j} → B) :=
        { toFun := fun ⟨f, _⟩ t => f t.1
          invFun := fun g => ⟨fun t => if ht : t = j then g ⟨i, hne⟩ else g ⟨t, ht⟩, by simp [hne]⟩
          left_inv := fun ⟨f, hf⟩ => Subtype.ext (funext fun t => by
            by_cases ht : t = j
            · subst ht; simp [hf]
            · simp [ht])
          right_inv := fun g => funext fun ⟨t, ht⟩ => by simp [ht] }
      rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_subtype_compl,
        Fintype.card_fin, show Fintype.card {x : Fin k // x = j} = 1 by simp, Fintype.card_coe]
    have hnat : (T' \ S).card ≤ k ^ 2 * B.card ^ (k - 1) :=
      calc (T' \ S).card
          ≤ ∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2),
              (univ.filter fun f : Fin k → B => f p.1 = f p.2).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ = ∑ _p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2), B.card ^ (k - 1) :=
            Finset.sum_congr rfl fun p hp => hpair p (mem_filter.mp hp).2
        _ ≤ (univ : Finset (Fin k × Fin k)).card * B.card ^ (k - 1) := by
            rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)
        _ = k ^ 2 * B.card ^ (k - 1) := by simp [sq]
    rw [← Nat.cast_sub (Finset.card_le_card hST), ← Finset.card_sdiff_of_subset hST]
    exact_mod_cast hnat
  have hdiff : (S.card : ℝ)⁻¹ * ∑ f ∈ S, g f - (T'.card : ℝ)⁻¹ * ∑ f ∈ T', g f ≤
      ((T'.card : ℝ) - (S.card : ℝ)) / (T'.card : ℝ) := by
    rw [← Finset.sum_sdiff hST]
    have h1 : (S.card : ℝ) ≠ 0 := hinj_posR.ne'
    have h2 : (T'.card : ℝ) ≠ 0 := by rw [hTcard]; positivity
    have hs1 : ∑ f ∈ S, g f ≤ S.card := (Finset.sum_le_sum fun _ _ => hg1 _).trans_eq (by simp)
    have hs2 : 0 ≤ ∑ f ∈ T' \ S, g f := Finset.sum_nonneg fun _ _ => hg0 _
    have hTS : 0 ≤ (T'.card : ℝ) - (S.card : ℝ) := sub_nonneg.mpr (by exact_mod_cast Finset.card_le_card hST)
    calc _ = ((T'.card : ℝ) - (S.card : ℝ)) / ((S.card : ℝ) * (T'.card : ℝ)) * ∑ f ∈ S, g f -
              (T'.card : ℝ)⁻¹ * ∑ f ∈ T' \ S, g f := by field_simp; ring
      _ ≤ ((T'.card : ℝ) - (S.card : ℝ)) / ((S.card : ℝ) * (T'.card : ℝ)) * (S.card : ℝ) - 0 :=
          sub_le_sub (mul_le_mul_of_nonneg_left hs1 (by positivity)) (by positivity)
      _ = ((T'.card : ℝ) - (S.card : ℝ)) / (T'.card : ℝ) := by field_simp; ring
  have hq_bd : ((T'.card : ℝ) - (S.card : ℝ)) / (T'.card : ℝ) ≤ (k : ℝ) ^ 2 / (B.card : ℝ) := by
    cases k with
    | zero =>
      have hST_eq : S = T' := by ext f; simp [S, T', injTuples, Function.Injective]
      rw [show (S.card : ℝ) = (T'.card : ℝ) by rw [hST_eq], sub_self, zero_div]; positivity
    | succ k =>
      have hpow : (B.card : ℝ) ^ (k + 1) = (B.card : ℝ) * (B.card : ℝ) ^ k := by ring
      rw [hTcard, hpow] at hnoninj ⊢; simp only [Nat.add_sub_cancel] at hnoninj
      calc ((B.card : ℝ) * (B.card : ℝ) ^ k - (S.card : ℝ)) / ((B.card : ℝ) * (B.card : ℝ) ^ k)
          ≤ ((k + 1 : ℝ) ^ 2 * (B.card : ℝ) ^ k) / ((B.card : ℝ) * (B.card : ℝ) ^ k) :=
            div_le_div_of_nonneg_right (by push_cast at hnoninj; linarith) (by positivity)
        _ = ((k + 1 : ℕ) : ℝ) ^ 2 / (B.card : ℝ) := by push_cast; field_simp
  rw [hTcard] at hdiff hq_bd; linarith

private lemma descFactorial_two_step (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    n.descFactorial k = n * (n - 1) * (n - 2).descFactorial (k - 2) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : n.descFactorial (k' + 2) = n * (n - 1).descFactorial (k' + 1) := by
    have hs := Nat.succ_descFactorial_succ (n - 1) (k' + 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hs
  have h2 : (n - 1).descFactorial (k' + 1) = (n - 1) * (n - 2).descFactorial k' := by
    have hs := Nat.succ_descFactorial_succ (n - 2) k'
    rw [show (n - 2) + 1 = n - 1 by omega] at hs; exact hs
  rw [h1, h2, mul_assoc]

private lemma arc_inj_pair_card {l _r k : ℕ} (B : Finset (Tor l))
    (i j : Fin k) (hne : i ≠ j) (a b : B) (hab : a ≠ b) :
    ((injTuples k B).filter fun f => f i = a ∧ f j = b).card =
      (B.card - 2).descFactorial (k - 2) := by
  let eIdx : Fin (k - 2) ≃ {t : Fin k // t ≠ i ∧ t ≠ j} :=
    Fintype.equivOfCardEq (by
      have h2 : Fintype.card {t : Fin k // t = i ∨ t = j} = 2 := by
        rw [Fintype.card_subtype, show univ.filter (fun t : Fin k => t = i ∨ t = j) = {i, j} by ext; simp,
          Finset.card_pair hne]
      have hsc : Fintype.card {t : Fin k // t ≠ i ∧ t ≠ j} =
          Fintype.card {t : Fin k // ¬(t = i ∨ t = j)} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ => not_or.symm)
      rw [Fintype.card_fin, hsc, Fintype.card_subtype_compl, h2, Fintype.card_fin])
  have hrest_c : (injTuples (k - 2) (B \ {a.1, b.1})).card = (B.card - 2).descFactorial (k - 2) := by
    rw [card_injTuples, Finset.card_sdiff_of_subset (by
      intro x hx; rcases mem_insert.mp hx with rfl | hx'
      · exact a.2
      · rw [mem_singleton.mp hx']; exact b.2), Finset.card_pair (fun h => hab (Subtype.ext h))]
  rw [← hrest_c]
  refine Finset.card_bij
    (fun f hf t => ⟨(f (eIdx t).1).1, Finset.mem_sdiff.mpr ⟨(f (eIdx t).1).2, fun hm => by
      have hinj := (mem_filter.mp (mem_filter.mp hf).1).2
      have heq := (mem_filter.mp hf).2
      rcases mem_insert.mp hm with h1 | h2
      · exact (eIdx t).2.1 (hinj ((Subtype.ext h1).trans heq.1.symm))
      · exact (eIdx t).2.2 (hinj ((Subtype.ext (mem_singleton.mp h2)).trans heq.2.symm))⟩⟩)
    (fun f hf => mem_filter.mpr ⟨mem_univ _, fun t1 t2 ht =>
      eIdx.injective (Subtype.ext ((mem_filter.mp (mem_filter.mp hf).1).2
        (Subtype.ext (by dsimp only at ht; exact congrArg (Subtype.val : ↥(B \ {a.1, b.1}) → Tor l) ht))))⟩)
    (fun f1 hf1 f2 hf2 heq => funext fun t => by
      by_cases h1 : t = i
      · subst h1; exact (mem_filter.mp hf1).2.1.trans (mem_filter.mp hf2).2.1.symm
      · by_cases h2 : t = j
        · subst h2; exact (mem_filter.mp hf1).2.2.trans (mem_filter.mp hf2).2.2.symm
        · have hv := congrArg Subtype.val (congrFun heq (eIdx.symm ⟨t, h1, h2⟩))
          rw [eIdx.apply_symm_apply] at hv; exact Subtype.ext hv)
    (fun g hg => by
      let f : Fin k → B := fun t =>
        if h1 : t = i then a else if h2 : t = j then b
        else ⟨(g (eIdx.symm ⟨t, h1, h2⟩)).1, (Finset.mem_sdiff.mp (g (eIdx.symm ⟨t, h1, h2⟩)).2).1⟩
      have hfinj : Function.Injective f := fun t1 t2 he => by
        dsimp only [f] at he
        by_cases ht1 : t1 = i <;> by_cases ht2 : t2 = i
        · exact ht1.trans ht2.symm
        · by_cases ht2j : t2 = j
          · simp [ht1, ht2j, hne.symm] at he; exact (hab he).elim
          · simp [ht1, ht2, ht2j] at he
            exact ((Finset.mem_sdiff.mp (g _).2).2
              (mem_insert.mpr (Or.inl (congrArg Subtype.val he).symm))).elim
        · by_cases ht1j : t1 = j
          · simp [ht2, ht1j, hne.symm] at he; exact (hab he.symm).elim
          · simp [ht1, ht2, ht1j] at he
            exact ((Finset.mem_sdiff.mp (g _).2).2
              (mem_insert.mpr (Or.inl (congrArg Subtype.val he)))).elim
        · by_cases ht1j : t1 = j <;> by_cases ht2j : t2 = j
          · exact ht1j.trans ht2j.symm
          · simp [ht2, ht1j, ht2j, hne.symm] at he
            exact ((Finset.mem_sdiff.mp (g _).2).2
              (mem_insert.mpr (Or.inr (mem_singleton.mpr (congrArg Subtype.val he).symm)))).elim
          · simp [ht1, ht1j, ht2j, hne.symm] at he
            exact ((Finset.mem_sdiff.mp (g _).2).2
              (mem_insert.mpr (Or.inr (mem_singleton.mpr (congrArg Subtype.val he))))).elim
          · simp [ht1, ht2, ht1j, ht2j] at he
            exact congrArg Subtype.val (eIdx.symm.injective ((mem_filter.mp hg).2
              (Subtype.ext (congrArg Subtype.val he))))
      refine ⟨f, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hfinj⟩,
        ⟨by simp [f], by simp [f, hne.symm]⟩⟩,
        funext fun t => Subtype.ext (by
          simp only [f, (eIdx t).2.1, (eIdx t).2.2, dite_false, eIdx.symm_apply_apply])⟩)

private lemma arc_inj_pair_prob_le {l r k : ℕ} (B : Finset (Tor l)) (hk_le : k ≤ B.card)
    (z : Tor l) (hB : B = boxSet l r z) (i j : Fin k) (hne : i ≠ j) (C : Finset (Tor l)) :
    ((injTuples k B).card : ℝ)⁻¹ * ∑ f ∈ injTuples k B,
      (if (f i).1 ∈ C ∧ (f j).1 ∈ C then (1 : ℝ) else 0) ≤ pB (r := r) z C ^ 2 := by
  have hk2 : 2 ≤ k := Nat.succ_le_of_lt (by
    simpa [Fintype.card_fin] using Fintype.one_lt_card_iff.mpr ⟨i, j, hne⟩)
  have hNB2 : 2 ≤ B.card := hk2.trans hk_le
  have hinj_pos : 0 < (injTuples k B).card := by
    rw [card_injTuples]; exact Nat.descFactorial_pos.mpr hk_le
  set c := (C ∩ B).card
  have hc_le : c ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  let CB : Finset B := univ.filter fun x => x.1 ∈ C
  have hCBc : CB.card = c :=
    Finset.card_bij (fun x _ => x.1) (fun x hx => mem_inter.mpr ⟨(mem_filter.mp hx).2, x.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, (mem_inter.mp hx).2⟩, mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hx).1⟩, rfl⟩)
  have hpart : (injTuples k B).filter (fun f => (f i).1 ∈ C ∧ (f j).1 ∈ C) =
      CB.biUnion fun a => (CB.erase a).biUnion fun b =>
        (injTuples k B).filter fun f => f i = a ∧ f j = b := by
    ext f; simp only [mem_filter, mem_biUnion, mem_erase, CB, mem_univ, true_and]
    constructor
    · rintro ⟨hf, hiC, hjC⟩
      exact ⟨f i, hiC, f j, ⟨fun h => hne ((mem_filter.mp hf).2 h.symm), hjC⟩, hf, rfl, rfl⟩
    · rintro ⟨a, ha, b, ⟨_, hb⟩, hf, rfl, rfl⟩; exact ⟨hf, ha, hb⟩
  have hcard_eq : ((injTuples k B).filter fun f => (f i).1 ∈ C ∧ (f j).1 ∈ C).card =
      c * (c - 1) * (B.card - 2).descFactorial (k - 2) := by
    rw [hpart, Finset.card_biUnion]
    · calc ∑ a ∈ CB, ((CB.erase a).biUnion fun b => (injTuples k B).filter fun f => f i = a ∧ f j = b).card
          = ∑ a ∈ CB, ∑ b ∈ CB.erase a, ((injTuples k B).filter fun f => f i = a ∧ f j = b).card :=
            Finset.sum_congr rfl fun a _ => Finset.card_biUnion fun b1 _ b2 _ hne' =>
              Finset.disjoint_left.mpr fun f h1 h2 =>
                hne' ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
        _ = ∑ a ∈ CB, ∑ _b ∈ CB.erase a, (B.card - 2).descFactorial (k - 2) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb =>
              arc_inj_pair_card (_r := r) B i j hne a b (mem_erase.mp hb).1.symm
        _ = ∑ a ∈ CB, (c - 1) * (B.card - 2).descFactorial (k - 2) :=
            Finset.sum_congr rfl fun a ha => by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem ha, hCBc]
        _ = c * (c - 1) * (B.card - 2).descFactorial (k - 2) := by
            rw [Finset.sum_const, smul_eq_mul, hCBc, mul_assoc]
    · intro a1 _ a2 _ hne'
      refine Finset.disjoint_left.mpr fun f h1 h2 => hne' ?_
      obtain ⟨_, _, h1'⟩ := mem_biUnion.mp h1; obtain ⟨_, _, h2'⟩ := mem_biUnion.mp h2
      exact (mem_filter.mp h1').2.1.symm.trans (mem_filter.mp h2').2.1
  have hdesc : (injTuples k B).card = B.card * (B.card - 1) * (B.card - 2).descFactorial (k - 2) := by
    rw [card_injTuples]; exact descFactorial_two_step B.card k hNB2 hk2
  rw [Finset.sum_boole, hcard_eq, hdesc]
  have hpos_d : (0 : ℝ) < ((B.card - 2).descFactorial (k - 2) : ℝ) := by
    have : 0 < (injTuples k B).card := hinj_pos
    rw [hdesc] at this; exact_mod_cast Nat.pos_of_mul_pos_left this
  have hpos_B : (0 : ℝ) < B.card := by exact_mod_cast (by omega : 0 < B.card)
  have hpos_B1 : (0 : ℝ) < (B.card - 1 : ℕ) := by exact_mod_cast (by omega : 0 < B.card - 1)
  have hrat_nat : c * (c - 1) * B.card ^ 2 ≤ c ^ 2 * (B.card * (B.card - 1)) := by
    cases hc0 : c with
    | zero => simp
    | succ c' =>
      have hle : c' + 1 ≤ B.card := hc0 ▸ hc_le
      simp only [Nat.add_sub_cancel]
      zify [show 1 ≤ B.card by omega]
      have hsub_nn : (0 : ℤ) ≤ (B.card : ℤ) - ((c' : ℤ) + 1) := by omega
      have hprod_nn : (0 : ℤ) ≤ (B.card : ℤ) * ((c' : ℤ) + 1) * ((B.card : ℤ) - ((c' : ℤ) + 1)) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) hsub_nn
      linarith [show ((c' : ℤ) + 1) ^ 2 * ((B.card : ℤ) * ((B.card : ℤ) - 1)) -
        ((c' : ℤ) + 1) * (c' : ℤ) * (B.card : ℤ) ^ 2 =
        (B.card : ℤ) * ((c' : ℤ) + 1) * ((B.card : ℤ) - ((c' : ℤ) + 1)) by ring]
  have hsimp : ((c * (c - 1) * (B.card - 2).descFactorial (k - 2) : ℕ) : ℝ) /
      ((B.card * (B.card - 1) * (B.card - 2).descFactorial (k - 2) : ℕ) : ℝ) =
      ((c * (c - 1) : ℕ) : ℝ) / ((B.card * (B.card - 1) : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [inv_mul_eq_div, hsimp]; unfold pB
  rw [← hB, div_pow, div_le_div_iff₀ (by push_cast; exact mul_pos hpos_B hpos_B1) (by positivity)]
  exact_mod_cast hrat_nat

private lemma arc_inj_coll_le {l r k : ℕ} (π : Perm (Tor l)) {δ : ℝ} (hδ : 0 < δ)
    (B : Finset (Tor l)) (hk_le : k ≤ B.card) (z : Tor l) (hB : B = boxSet l r z) :
    let H := (cycRep π).filter fun C => δ * (Vol l : ℝ) ≤ (C.card : ℝ)
    let T := cycRep π \ H
    ((injTuples k B).card : ℝ)⁻¹ * ∑ f ∈ injTuples k B,
      ∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2),
        (if cycSet π (f p.1).1 ∈ T ∧ cycSet π (f p.1).1 = cycSet π (f p.2).1 then (1 : ℝ) else 0) ≤
    (k : ℝ) ^ 2 * (2 * δ + 2 * Z9Of (r := r) z π) := by
  intro H T
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  rw [Finset.sum_comm, Finset.mul_sum]
  calc ∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2),
          ((injTuples k B).card : ℝ)⁻¹ * ∑ f ∈ injTuples k B,
            (if cycSet π (f p.1).1 ∈ T ∧ cycSet π (f p.1).1 = cycSet π (f p.2).1 then (1 : ℝ) else 0)
      ≤ ∑ _p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2), ∑ C ∈ T, pB (r := r) z C ^ 2 := by
        refine Finset.sum_le_sum fun ⟨i, j⟩ hp => ?_
        have hne : i ≠ j := (mem_filter.mp hp).2
        have hind : ∀ f : Fin k → B,
            (if cycSet π (f i).1 ∈ T ∧ cycSet π (f i).1 = cycSet π (f j).1 then (1 : ℝ) else 0) =
            ∑ C ∈ T, (if (f i).1 ∈ C ∧ (f j).1 ∈ C then (1 : ℝ) else 0) := by
          intro f; by_cases ht : cycSet π (f i).1 ∈ T
          · rw [Finset.sum_eq_single (cycSet π (f i).1)]
            · have h1 : (f i).1 ∈ cycSet π (f i).1 := (mem_cycSet _ _ _).mpr SameCycle.rfl
              have h2 : (f j).1 ∈ cycSet π (f i).1 ↔ cycSet π (f i).1 = cycSet π (f j).1 :=
                ⟨fun hm => cycSet_eq_of_sameCycle ((mem_cycSet π (f i).1 (f j).1).mp hm),
                 fun he => he ▸ (mem_cycSet _ _ _).mpr SameCycle.rfl⟩
              simp [ht, h1, h2]
            · intro C hCT hCne
              have hnot : (f i).1 ∉ C := fun hm => hCne (by
                obtain ⟨x0, _, rfl⟩ := mem_image.mp (Finset.mem_sdiff.mp hCT).1
                exact cycSet_eq_of_sameCycle ((mem_cycSet π x0 (f i).1).mp hm))
              simp [hnot]
            · intro hn; exact (hn ht).elim
          · rw [ite_eq_right (fun h => ht h.1)]; symm
            refine Finset.sum_eq_zero fun C hCT => ?_
            have hnot : (f i).1 ∉ C := fun hm => ht (by
              obtain ⟨x0, _, rfl⟩ := mem_image.mp (Finset.mem_sdiff.mp hCT).1
              exact (cycSet_eq_of_sameCycle ((mem_cycSet π x0 (f i).1).mp hm)).symm ▸ hCT)
            simp [hnot]
        simp_rw [hind]; rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_le_sum fun C _ => arc_inj_pair_prob_le (r := r) B hk_le z hB i j hne C
    _ ≤ (k : ℝ) ^ 2 * ∑ C ∈ T, pB (r := r) z C ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_univ _).trans_eq (by simp [sq]))
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ (k : ℝ) ^ 2 * (2 * δ + 2 * Z9Of (r := r) z π) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hT_pV2 : ∑ C ∈ T, pV C ^ 2 ≤ δ := by
          calc _ ≤ ∑ C ∈ T, δ * pV C := Finset.sum_le_sum fun C hC => by
                have hlt : pV C < δ := by
                  have := (Finset.mem_sdiff.mp hC).2
                  simp only [H, mem_filter, (Finset.mem_sdiff.mp hC).1, true_and, not_le] at this
                  exact (div_lt_iff₀ hVpos).mpr this
                have h0 : 0 ≤ pV C := by unfold pV; positivity
                nlinarith
            _ = δ * ∑ C ∈ T, pV C := (Finset.mul_sum _ _ _).symm
            _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (by
                rw [← sum_cycRep_pV π]
                exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
                  fun _ _ _ => by unfold pV; positivity) hδ.le
            _ = δ := mul_one δ
        have hZ_sub : ∑ C ∈ T, (pB (r := r) z C - pV C) ^ 2 ≤ Z9Of (r := r) z π :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => sq_nonneg _
        have hpt2 : ∑ C ∈ T, pB (r := r) z C ^ 2 ≤
            2 * ∑ C ∈ T, pV C ^ 2 + 2 * ∑ C ∈ T, (pB (r := r) z C - pV C) ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun C _ => by nlinarith [sq_nonneg (pB (r := r) z C - 2 * pV C)]
        linarith

private lemma arc_miss_pt_f {l k : ℕ} (π : Perm (Tor l)) (δ _ε' : ℝ)
    (Sbig I : Finset (Tor l))
    (hSbig : Sbig = univ.filter fun x => δ * (Vol l : ℝ) ≤ (len π x : ℝ))
    (wI : Tor l → ℝ)
    (hwI : ∀ x, wI x = if x ∈ Sbig \ I then 1 else if x ∈ I then 0 else (2 : ℝ)⁻¹)
    (f : Fin k → Tor l) :
    let H := (cycRep π).filter fun C => δ * (Vol l : ℝ) ≤ (C.card : ℝ)
    let T := cycRep π \ H
    (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) *
      (if ∀ i : Fin k, f i ∉ I then (1 : ℝ) else 0) ≤
    (∏ i : Fin k, wI (f i)) +
    ∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2),
      if cycSet π (f p.1) ∈ T ∧ cycSet π (f p.1) = cycSet π (f p.2) then (1 : ℝ) else 0 := by
  intro H T
  have hwI0 : ∀ x, 0 ≤ wI x := fun x => by rw [hwI]; split_ifs <;> norm_num
  by_cases hmiss : ∀ i : Fin k, f i ∉ I
  · rw [ite_eq_left hmiss, mul_one]
    by_cases hcoll : ∃ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2),
        cycSet π (f p.1) ∈ T ∧ cycSet π (f p.1) = cycSet π (f p.2)
    · obtain ⟨p0, hp0, hc0⟩ := hcoll
      have h1 := Finset.single_le_sum (s := univ.filter fun p : Fin k × Fin k => p.1 ≠ p.2)
        (f := fun p : Fin k × Fin k =>
          if cycSet π (f p.1) ∈ T ∧ cycSet π (f p.1) = cycSet π (f p.2) then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hp0
      rw [ite_eq_left hc0] at h1
      linarith [two_zpow_neg_card_le_one (hitCycs π f).card,
        Finset.prod_nonneg (s := univ) fun i (_ : i ∈ univ) => hwI0 (f i)]
    · push Not at hcoll
      have hprod_eq : ∏ i : Fin k, wI (f i) =
          (2 : ℝ) ^ (-((univ.filter fun i : Fin k => f i ∉ Sbig).card : ℤ)) := by
        have hfac : ∀ i : Fin k, wI (f i) =
            (2 : ℝ) ^ (-(if f i ∉ Sbig then (1 : ℤ) else 0)) := fun i => by
          rw [hwI]; simp only [Finset.mem_sdiff, hmiss i, ite_false]
          by_cases hmem : f i ∈ Sbig <;> simp [hmem]
        simp_rw [hfac]; convert prod_two_zpow_neg_ite univ (fun i : Fin k => f i ∉ Sbig)
      have hle_c : (univ.filter fun i : Fin k => f i ∉ Sbig).card ≤ (hitCycs π f).card := by
        have hinj : Set.InjOn (fun i : Fin k => cycSet π (f i))
            (univ.filter fun i : Fin k => f i ∉ Sbig) := by
          intro i hi j hj heq; by_contra hne
          have hlt : cycSet π (f i) ∈ T := by
            refine Finset.mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _), fun hm => ?_⟩
            have hge := (mem_filter.mp hm).2
            rw [card_cycSet, ← len_eq_minimalPeriod] at hge
            exact (mem_filter.mp hi).2 (hSbig ▸ mem_filter.mpr ⟨mem_univ _, hge⟩)
          exact hcoll (i, j) (mem_filter.mpr ⟨mem_univ _, hne⟩) hlt heq
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ _))
      rw [hprod_eq]
      have hpow_le : (2 : ℝ) ^ (-((hitCycs π f).card : ℤ)) ≤
          (2 : ℝ) ^ (-((univ.filter fun i : Fin k => f i ∉ Sbig).card : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      have hsum_nn : 0 ≤ ∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2),
          if cycSet π (f p.1) ∈ T ∧ cycSet π (f p.1) = cycSet π (f p.2) then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      linarith
  · rw [ite_eq_right hmiss, mul_zero]
    exact add_nonneg (Finset.prod_nonneg fun _ _ => hwI0 _)
      (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)

private lemma arc_per_I_miss_le {l r k : ℕ} (π : Perm (Tor l)) (z : Tor l)
    {η ε' ε_bm δ ρ : ℝ} (hε' : 0 < ε') (hδ : 0 < δ) (hδ_leε' : δ ≤ ε')
    (hεbm : ε_bm ≤ ε' / 8) (hε'V : 8 ≤ ε' * (Vol l : ℝ))
    (hρ_eq : ρ = max 0 ((1 + η - ε' / 8) / 2))
    (hr_le : r ≤ l + 2) (hk_le : k ≤ (r + 1) ^ 3)
    (hbad1 : bigMass δ π ≤ η + ε_bm)
    (hbad2 : Z9Of (r := r) z π ≤ (ε' / 16) ^ 2 * δ)
    (hbad3 : ∑ I ∈ bigArcs π ε', (pB (r := r) z I - pV I) ^ 2 ≤ (ε' / 32) ^ 2)
    {I : Finset (Tor l)} (hI : I ∈ bigArcs π ε') :
    let B := boxSet l r z
    ((injTuples k B).card : ℝ)⁻¹ * ∑ f ∈ injTuples k B,
      (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)) *
        (if ∀ i : Fin k, (f i).1 ∉ I then (1 : ℝ) else 0) ≤
    ρ ^ k + (k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) + (k : ℝ) ^ 2 * (2 * δ + 2 * Z9Of (r := r) z π) := by
  intro B
  have hBc : B.card = (r + 1) ^ 3 := card_boxSet hr_le z
  have hBpos : 0 < B.card := by rw [hBc]; positivity
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  let H := (cycRep π).filter fun C => δ * (Vol l : ℝ) ≤ (C.card : ℝ)
  let T := cycRep π \ H
  let Sbig : Finset (Tor l) := univ.filter fun x => δ * (Vol l : ℝ) ≤ (len π x : ℝ)
  have hSbig_pB : pB (r := r) z Sbig - bigMass δ π ≤ ε' / 16 := by
    have hpB_eq : pB (r := r) z Sbig = ∑ C ∈ H, pB (r := r) z C := by
      have hdj : Set.PairwiseDisjoint (H : Set (Finset (Tor l))) (fun C => C ∩ B) :=
        fun C1 h1 C2 h2 hne => (cycRep_pairwiseDisjoint π (mem_filter.mp h1).1 (mem_filter.mp h2).1 hne).mono
          Finset.inter_subset_left Finset.inter_subset_left
      have hun : H.biUnion (fun C => C ∩ B) = Sbig ∩ B := by
        ext x; simp only [mem_biUnion, mem_inter, H, Sbig, mem_filter, cycRep, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨_, ⟨⟨x0, rfl⟩, hle⟩, hx, hxB⟩
          have hc : (cycSet π x0).card = len π x := by
            rw [card_cycSet, ← len_eq_minimalPeriod, len_same ((mem_cycSet π x0 x).mp hx)]
          exact ⟨hc ▸ hle, hxB⟩
        · rintro ⟨hle, hxB⟩
          exact ⟨cycSet π x, ⟨⟨x, rfl⟩, by rwa [card_cycSet, ← len_eq_minimalPeriod]⟩,
            (mem_cycSet _ _ _).mpr SameCycle.rfl, hxB⟩
      unfold pB; rw [← Finset.sum_div, ← Nat.cast_sum, ← Finset.card_biUnion hdj, hun]
    rw [hpB_eq, bigMass_eq_sum_cycRep, ← Finset.sum_sub_distrib]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq H (fun _ => (1 : ℝ)) (fun C => pB (r := r) z C - pV C)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hZ_sub : ∑ C ∈ H, (pB (r := r) z C - pV C) ^ 2 ≤ Z9Of (r := r) z π :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hsq_le : (∑ C ∈ H, (pB (r := r) z C - pV C)) ^ 2 ≤ (ε' / 16) ^ 2 :=
      calc _ ≤ (H.card : ℝ) * ∑ C ∈ H, (pB (r := r) z C - pV C) ^ 2 := hcs
        _ ≤ (1 / δ) * ((ε' / 16) ^ 2 * δ) := mul_le_mul (card_bigCyc_le hδ) (hZ_sub.trans hbad2)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = (ε' / 16) ^ 2 := by field_simp
    have habs : |∑ C ∈ H, (pB (r := r) z C - pV C)| ≤ ε' / 16 :=
      le_of_sq_le_sq (by rwa [sq_abs]) (by positivity)
    exact (le_abs_self _).trans habs
  obtain ⟨C0, hC0H, hI_subC⟩ := bigArcs_subset_bigCyc hI
  have hI_subS : I ⊆ Sbig := fun x hx => by
    have hxC := hI_subC hx
    obtain ⟨x0, _, hx0⟩ := mem_image.mp (mem_filter.mp hC0H).1
    have hlen_eq : C0.card = len π x := by
      rw [← hx0] at hxC ⊢
      rw [card_cycSet, ← len_eq_minimalPeriod, len_same ((mem_cycSet π x0 x).mp hxC)]
    have hC0_ge : ε' * (Vol l : ℝ) ≤ (len π x : ℝ) :=
      (mem_filter.mp hC0H).2.trans_eq (by exact_mod_cast hlen_eq)
    have hδ_ge : δ * (Vol l : ℝ) ≤ ε' * (Vol l : ℝ) := mul_le_mul_of_nonneg_right hδ_leε' hVpos.le
    exact mem_filter.mpr ⟨mem_univ x, hδ_ge.trans hC0_ge⟩
  have hI_lo : ε' / 4 ≤ pV I := (bigArcs_card_bounds hε' hε'V hI).1
  have hI_diff : |pB (r := r) z I - pV I| ≤ ε' / 32 := by
    have hs := Finset.single_le_sum (s := bigArcs π ε')
      (f := fun J => (pB (r := r) z J - pV J) ^ 2) (fun _ _ => sq_nonneg _) hI
    exact le_of_sq_le_sq (by rw [sq_abs]; exact hs.trans hbad3) (by positivity)
  have hpBI_lo : ε' / 4 - ε' / 32 ≤ pB (r := r) z I := by linarith [(abs_le.mp hI_diff).1]
  let wI : Tor l → ℝ := fun x => if x ∈ Sbig \ I then 1 else if x ∈ I then 0 else (2 : ℝ)⁻¹
  have hwI0 : ∀ x, 0 ≤ wI x := fun x => by dsimp only [wI]; split_ifs <;> norm_num
  have hwI1 : ∀ x, wI x ≤ 1 := fun x => by dsimp only [wI]; split_ifs <;> norm_num
  have havg1 : ((B.card : ℝ) ^ k)⁻¹ * ∑ f : Fin k → B, (∏ i : Fin k, wI (f i).1) ≤ ρ ^ k := by
    rw [← Fintype.prod_sum (fun (_ : Fin k) (x : B) => wI x.1), Finset.prod_const, card_univ,
      Fintype.card_fin, ← inv_pow, ← mul_pow]
    refine pow_le_pow_left₀ (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hwI0 _)) ?_ k
    have hs : (B.card : ℝ)⁻¹ * ∑ x : B, wI x.1 = (1 + pB (r := r) z Sbig - 2 * pB (r := r) z I) / 2 := by
      rw [Finset.sum_coe_sort B wI]
      have hpw : ∀ x : Tor l, wI x = (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ * (if x ∈ Sbig then (1 : ℝ) else 0) -
          (if x ∈ I then (1 : ℝ) else 0) := fun x => by
        dsimp only [wI]
        by_cases h1 : x ∈ I
        · simp [h1, hI_subS h1]; norm_num
        · by_cases h2 : x ∈ Sbig
          · simp [h1, h2]; norm_num
          · simp [h1, h2]
      simp_rw [hpw, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.inter_comm]
      dsimp only [pB]; have hBR : (B.card : ℝ) ≠ 0 := by exact_mod_cast hBpos.ne'
      rw [Finset.inter_comm B Sbig]
      change (B.card : ℝ)⁻¹ * ((B.card : ℝ) * (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ * ((Sbig ∩ B).card : ℝ) - ((I ∩ B).card : ℝ)) =
        (1 + ((Sbig ∩ B).card : ℝ) / (B.card : ℝ) - 2 * (((I ∩ B).card : ℝ) / (B.card : ℝ))) / 2
      field_simp
    rw [hs, hρ_eq]
    have hle_ρ : (1 + pB (r := r) z Sbig - 2 * pB (r := r) z I) / 2 ≤ (1 + η - ε' / 8) / 2 := by linarith
    exact hle_ρ.trans (le_max_right _ _)
  have havg2 := arc_inj_coll_le (r := r) π hδ B (hBc ▸ hk_le) z rfl
  have h1 := arc_inj_vs_all_le B hBpos (hBc ▸ hk_le) (fun f => ∏ i, wI (f i).1)
    (fun _ => Finset.prod_nonneg fun _ _ => hwI0 _)
    (fun f => by
      have : ∀ s : Finset (Fin k), ∏ i ∈ s, wI (f i).1 ≤ 1 := fun s => by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons]
          exact (mul_le_mul (hwI1 _) ih (Finset.prod_nonneg fun _ _ => hwI0 _) zero_le_one).trans_eq (one_mul 1)
      exact this univ)
  calc ((injTuples k B).card : ℝ)⁻¹ * ∑ f ∈ injTuples k B,
          (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)) *
            (if ∀ i : Fin k, (f i).1 ∉ I then (1 : ℝ) else 0)
      ≤ ((injTuples k B).card : ℝ)⁻¹ * ∑ f ∈ injTuples k B, (∏ i : Fin k, wI (f i).1) +
        ((injTuples k B).card : ℝ)⁻¹ * ∑ f ∈ injTuples k B,
          ∑ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2),
            (if cycSet π (f p.1).1 ∈ T ∧ cycSet π (f p.1).1 = cycSet π (f p.2).1 then (1 : ℝ) else 0) := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun f _ => arc_miss_pt_f π δ ε' Sbig I rfl wI (fun _ => rfl) (fun i => (f i).1))
          (by positivity)
    _ ≤ (ρ ^ k + (k : ℝ) ^ 2 / (B.card : ℝ)) + (k : ℝ) ^ 2 * (2 * δ + 2 * Z9Of (r := r) z π) := by
        linarith
    _ = ρ ^ k + (k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) + (k : ℝ) ^ 2 * (2 * δ + 2 * Z9Of (r := r) z π) := by
        rw [hBc]; push_cast; rfl

private lemma arc_lim_k_rho {η ε' α : ℝ} (hη_pos : 0 < η) (hη_le1 : η ≤ 1)
    (hε' : 0 < ε') (hα : 0 < α) :
    let ρ := max 0 ((1 + η - ε' / 8) / 2)
    ∃ k₀ : ℕ, ∀ k ≥ k₀, (2 / ε') * ρ ^ k < (α * ak k η) / 8 := by
  intro ρ
  set u : ℝ := (1 + η) / 2
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hρ_nn : 0 ≤ ρ := le_max_left _ _
  have hρ_lt_u : ρ < u := max_lt hu_pos (by dsimp only [u]; linarith)
  set q : ℝ := ρ / u
  have hq_lt1 : q < 1 := (div_lt_one hu_pos).mpr hρ_lt_u
  by_cases hρ0 : ρ = 0
  · refine ⟨1, fun k hk => ?_⟩
    rw [hρ0, zero_pow (by omega), mul_zero]
    exact div_pos (mul_pos hα (ak_pos_of_pos k hη_pos hη_le1)) (by norm_num)
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ_nn (Ne.symm hρ0)
    have hq_pos : 0 < q := div_pos hρ_pos hu_pos
    set t : ℝ := q⁻¹ - 1
    have ht_pos : 0 < t := by have : 1 < q⁻¹ := (one_lt_inv₀ hq_pos).mpr hq_lt1; linarith
    set C : ℝ := 128 / (α * ε' * u * t ^ 2) + 4
    refine ⟨max 4 (Nat.ceil C), fun k hk => ?_⟩
    have hk4 : 4 ≤ k := le_trans (le_max_left _ _) hk
    have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    have hden_pos : 0 < (k : ℝ) * ((k : ℝ) - 1) * t ^ 2 :=
      mul_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_pos ht_pos)
    have hq_pow : q ^ k ≤ 2 / ((k : ℝ) * ((k : ℝ) - 1) * t ^ 2) := by
      have hbin : (k : ℝ) * ((k : ℝ) - 1) / 2 * t ^ 2 ≤ (1 + t) ^ k := by
        have h1 : (k.choose 2 : ℝ) * t ^ 2 ≤ (1 + t) ^ k := by
          have he := add_pow t 1 k
          rw [add_comm t 1] at he; rw [he]
          have hs := Finset.single_le_sum (s := Finset.range (k + 1))
            (f := fun i => t ^ i * (1 : ℝ) ^ (k - i) * (k.choose i : ℝ))
            (fun i _ => by positivity) (mem_range.mpr (by omega) : 2 ∈ Finset.range (k + 1))
          simpa [mul_comm, one_pow] using hs
        have hch : (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
          rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self k).two_dvd (by norm_num),
            Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
          norm_num
        rw [hch] at h1; linarith
      have hinv : q⁻¹ ^ k = (1 + t) ^ k := by dsimp only [t]; ring_nf
      rw [le_div_iff₀ hden_pos]
      have hqinv : q ^ k * (1 + t) ^ k = 1 := by
        rw [← hinv, ← mul_pow, mul_inv_cancel₀ hq_pos.ne', one_pow]
      have hmul := mul_le_mul_of_nonneg_left hbin (pow_nonneg hq_pos.le k)
      linarith
    have hk_bd : (2 / (ε' * u)) * (((k : ℝ) + 1) * q ^ k) < α / 8 := by
      have hC_le : C ≤ (k : ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast le_trans (le_max_right _ _) hk)
      have hkt_pos : 0 < (k : ℝ) * t ^ 2 := mul_pos (by linarith) (sq_pos_of_pos ht_pos)
      have h1 : ((k : ℝ) + 1) * (2 / ((k : ℝ) * ((k : ℝ) - 1) * t ^ 2)) ≤ 8 / ((k : ℝ) * t ^ 2) := by
        rw [mul_div_assoc', div_le_div_iff₀ hden_pos hkt_pos]
        have hlin : 2 * ((k : ℝ) + 1) ≤ 8 * ((k : ℝ) - 1) := by linarith
        nlinarith [mul_nonneg (by linarith : 0 ≤ (k : ℝ)) (sq_nonneg t)]
      have h2 : (2 / (ε' * u)) * (8 / ((k : ℝ) * t ^ 2)) = 16 / (ε' * u * t ^ 2 * (k : ℝ)) := by
        field_simp; norm_num
      have h3 : 16 / (ε' * u * t ^ 2 * (k : ℝ)) < α / 8 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have hC1 : 128 / (α * ε' * u * t ^ 2) < (k : ℝ) := by dsimp only [C] at hC_le; linarith
        have := (div_lt_iff₀ (by positivity : 0 < α * ε' * u * t ^ 2)).mp hC1
        nlinarith
      exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hq_pow (by positivity)).trans h1)
        (by positivity)).trans_lt (h2.symm ▸ h3)
    have hak_lo := ak_ge_pow k hη_pos hη_le1
    have hpow_eq : ρ ^ k = q ^ k * u ^ k := by
      dsimp only [q]; rw [div_pow, div_mul_cancel₀ _ (pow_pos hu_pos k).ne']
    calc (2 / ε') * ρ ^ k
        = ((2 / (ε' * u)) * (((k : ℝ) + 1) * q ^ k)) * (u ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
          rw [hpow_eq, pow_succ]; push_cast; field_simp
      _ < (α / 8) * (u ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) :=
          mul_lt_mul_of_pos_right hk_bd (by positivity)
      _ ≤ (α / 8) * ak k η := mul_le_mul_of_nonneg_left hak_lo (by positivity)
      _ = (α * ak k η) / 8 := by ring

private lemma arc_markov_lt {l : ℕ} {β : ℝ} (hβ : 0 < β)
    {X : Perm (Tor l) → Tor l → ℝ} {t B' : ℝ} (ht : 0 < t) (hX0 : ∀ π z, 0 ≤ X π z)
    (hbd : av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, X π z) < B') :
    av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, if t < X π z then (1 : ℝ) else 0) < B' / t := by
  have hle : av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, if t < X π z then (1 : ℝ) else 0) ≤
      t⁻¹ * av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, X π z) := by
    rw [av_eq_sum_prob, av_eq_sum_prob, Finset.mul_sum]
    refine Finset.sum_le_sum fun π _ => ?_
    calc prob l β π * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l, if t < X π z then (1 : ℝ) else 0)
        ≤ prob l β π * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l, t⁻¹ * X π z) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => by
            by_cases hx : t < X π z
            · rw [ite_eq_left hx]; exact (one_le_inv_mul₀ ht).mpr hx.le
            · rw [ite_eq_right hx]; exact mul_nonneg (inv_nonneg.mpr ht.le) (hX0 π z))
            (by positivity)) (prob_nonneg hβ.le π)
      _ = t⁻¹ * (prob l β π * ((Vol l : ℝ)⁻¹ * ∑ z : Tor l, X π z)) := by
          rw [← Finset.mul_sum]; ring
  rw [div_eq_inv_mul]
  exact hle.trans_lt (mul_lt_mul_of_pos_left hbd (inv_pos.mpr ht))

private lemma arc_pt_bound {l r k : ℕ} (π : Perm (Tor l)) (z : Tor l)
    {η ε' ε_bm δ ρ : ℝ} (hε' : 0 < ε') (hδ : 0 < δ) (hδ_leε' : δ ≤ ε')
    (hεbm : ε_bm ≤ ε' / 8) (hε'V : 8 ≤ ε' * (Vol l : ℝ))
    (hρ_nn : 0 ≤ ρ) (hρ_eq : ρ = max 0 ((1 + η - ε' / 8) / 2))
    (hr_le : r ≤ l + 2) (hk_le : k ≤ (r + 1) ^ 3) :
    ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
      ∑ f ∈ injTuples k (boxSet l r z),
        (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)) *
          (if ∃ I ∈ bigArcs π ε', ∀ i : Fin k, (f i).1 ∉ I then (1 : ℝ) else 0) ≤
    (if η + ε_bm < bigMass δ π then (1 : ℝ) else 0) +
    (if (ε' / 16) ^ 2 * δ < Z9Of (r := r) z π then (1 : ℝ) else 0) +
    (if (ε' / 32) ^ 2 < ∑ I ∈ bigArcs π ε', (pB (r := r) z I - pV I) ^ 2 then (1 : ℝ) else 0) +
    (2 / ε') * (ρ ^ k + (k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) + 2 * (k : ℝ) ^ 2 * δ) +
    (2 / ε') * (2 * (k : ℝ) ^ 2) * Z9Of (r := r) z π := by
  set B := boxSet l r z
  have hBc : B.card = (r + 1) ^ 3 := card_boxSet hr_le z
  have hinj_pos : 0 < (injTuples k B).card := by
    rw [card_injTuples, hBc]; exact Nat.descFactorial_pos.mpr hk_le
  have htriv : ((injTuples k B).card : ℝ)⁻¹ *
      ∑ f ∈ injTuples k B, (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)) *
        (if ∃ I ∈ bigArcs π ε', ∀ i : Fin k, (f i).1 ∉ I then (1 : ℝ) else 0) ≤ 1 := by
    calc _ ≤ ((injTuples k B).card : ℝ)⁻¹ * ∑ _f ∈ injTuples k B, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => by
            split_ifs
            · simpa using two_zpow_neg_card_le_one (hitCycs π (fun i => (f i).1)).card
            · simp) (by positivity)
      _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ (by exact_mod_cast hinj_pos.ne')]
  have hZ_nn : 0 ≤ Z9Of (r := r) z π := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht4_nn : 0 ≤ (2 / ε') * (ρ ^ k + (k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) + 2 * (k : ℝ) ^ 2 * δ) := by
    positivity
  have ht5_nn : 0 ≤ (2 / ε') * (2 * (k : ℝ) ^ 2) * Z9Of (r := r) z π := by positivity
  by_cases hbad1 : η + ε_bm < bigMass δ π
  · rw [ite_eq_left hbad1]
    linarith [show 0 ≤ if (ε' / 16) ^ 2 * δ < Z9Of (r := r) z π then (1 : ℝ) else 0 by split_ifs <;> norm_num,
      show 0 ≤ if (ε' / 32) ^ 2 < ∑ I ∈ bigArcs π ε', (pB (r := r) z I - pV I) ^ 2 then (1 : ℝ) else 0 by split_ifs <;> norm_num]
  by_cases hbad2 : (ε' / 16) ^ 2 * δ < Z9Of (r := r) z π
  · rw [ite_eq_right hbad1, ite_eq_left hbad2]
    linarith [show 0 ≤ if (ε' / 32) ^ 2 < ∑ I ∈ bigArcs π ε', (pB (r := r) z I - pV I) ^ 2 then (1 : ℝ) else 0 by split_ifs <;> norm_num]
  by_cases hbad3 : (ε' / 32) ^ 2 < ∑ I ∈ bigArcs π ε', (pB (r := r) z I - pV I) ^ 2
  · rw [ite_eq_right hbad1, ite_eq_right hbad2, ite_eq_left hbad3]; linarith
  push Not at hbad1 hbad2 hbad3
  rw [ite_eq_right (not_lt.mpr hbad1), ite_eq_right (not_lt.mpr hbad2), ite_eq_right (not_lt.mpr hbad3)]
  simp only [zero_add]
  have hunion : ∀ f : Fin k → B,
      (if ∃ I ∈ bigArcs π ε', ∀ i : Fin k, (f i).1 ∉ I then (1 : ℝ) else 0) ≤
      ∑ I ∈ bigArcs π ε', (if ∀ i : Fin k, (f i).1 ∉ I then (1 : ℝ) else 0) := fun f => by
    by_cases hex : ∃ I ∈ bigArcs π ε', ∀ i : Fin k, (f i).1 ∉ I
    · obtain ⟨I0, hI0, hmiss⟩ := hex
      rw [ite_eq_left ⟨I0, hI0, hmiss⟩]
      have hs := Finset.single_le_sum (s := bigArcs π ε')
        (f := fun I => if ∀ i : Fin k, (f i).1 ∉ I then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hI0
      rwa [ite_eq_left hmiss] at hs
    · rw [ite_eq_right hex]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  calc _ ≤ ∑ I ∈ bigArcs π ε', ((injTuples k B).card : ℝ)⁻¹ * ∑ f ∈ injTuples k B,
            (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)) *
              (if ∀ i : Fin k, (f i).1 ∉ I then (1 : ℝ) else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => ?_) (by positivity)
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hunion f) (by positivity)
    _ ≤ ∑ _I ∈ bigArcs π ε', (ρ ^ k + (k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) +
          (k : ℝ) ^ 2 * (2 * δ + 2 * Z9Of (r := r) z π)) :=
        Finset.sum_le_sum fun I hI =>
          arc_per_I_miss_le π z hε' hδ hδ_leε' hεbm hε'V hρ_eq hr_le hk_le hbad1 hbad2 hbad3 hI
    _ = ((bigArcs π ε').card : ℝ) * (ρ ^ k + (k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) +
          (k : ℝ) ^ 2 * (2 * δ + 2 * Z9Of (r := r) z π)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 / ε') * (ρ ^ k + (k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) +
          (k : ℝ) ^ 2 * (2 * δ + 2 * Z9Of (r := r) z π)) :=
        mul_le_mul_of_nonneg_right (card_bigArcs_le hε') (by positivity)
    _ = _ := by ring

private lemma arc_avg_pt_le {l r k : ℕ} {β η ε' ε_bm δ ρ : ℝ} (hβ : 0 < β)
    (hε' : 0 < ε') (hδ : 0 < δ) (hδ_leε' : δ ≤ ε')
    (hεbm : ε_bm ≤ ε' / 8) (hε'V : 8 ≤ ε' * (Vol l : ℝ))
    (hρ_nn : 0 ≤ ρ) (hρ_eq : ρ = max 0 ((1 + η - ε' / 8) / 2))
    (hr_le : r ≤ l + 2) (hk_le : k ≤ (r + 1) ^ 3) :
    av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
      ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
        ∑ f ∈ injTuples k (boxSet l r z),
          (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)) *
            (if ∃ I ∈ bigArcs π ε', ∀ i : Fin k, (f i).1 ∉ I then (1 : ℝ) else 0)) ≤
    av l β 0 (fun π => if η + ε_bm < bigMass δ π then (1 : ℝ) else 0) +
    av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, if (ε' / 16) ^ 2 * δ < Z9Of (r := r) z π then (1 : ℝ) else 0) +
    av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, if (ε' / 32) ^ 2 < ∑ I ∈ bigArcs π ε', (pB (r := r) z I - pV I) ^ 2 then (1 : ℝ) else 0) +
    (2 / ε') * (ρ ^ k + (k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) + 2 * (k : ℝ) ^ 2 * δ) +
    (2 / ε') * (2 * (k : ℝ) ^ 2) * av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, Z9Of (r := r) z π) := by
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have hVne : (Vol l : ℝ) ≠ 0 := hVpos.ne'
  set c4 : ℝ := (2 / ε') * (ρ ^ k + (k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) + 2 * (k : ℝ) ^ 2 * δ)
  set c5 : ℝ := (2 / ε') * (2 * (k : ℝ) ^ 2)
  have hconst_z : ∀ (π : Perm (Tor l)) (a : ℝ), (Vol l : ℝ)⁻¹ * ∑ _z : Tor l, a = a := fun _ a => by
    rw [Finset.sum_const, card_univ, card_tor l, nsmul_eq_mul, inv_mul_cancel_left₀ hVne]
  have hconst_p : ∀ a : ℝ, ∑ π : Perm (Tor l), prob l β π * a = a := fun a => by
    rw [← Finset.sum_mul, prob_sum_one hβ.le, one_mul]
  let F1 : Perm (Tor l) → ℝ := fun π => if η + ε_bm < bigMass δ π then (1 : ℝ) else 0
  let F2 : Perm (Tor l) → ℝ := fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
    if (ε' / 16) ^ 2 * δ < Z9Of (r := r) z π then (1 : ℝ) else 0
  let F3 : Perm (Tor l) → ℝ := fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
    if (ε' / 32) ^ 2 < ∑ I ∈ bigArcs π ε', (pB (r := r) z I - pV I) ^ 2 then (1 : ℝ) else 0
  let F5 : Perm (Tor l) → ℝ := fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, Z9Of (r := r) z π
  have hpt_π : ∀ π : Perm (Tor l),
      (Vol l : ℝ)⁻¹ * ∑ z : Tor l, ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
        ∑ f ∈ injTuples k (boxSet l r z),
          (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)) *
            (if ∃ I ∈ bigArcs π ε', ∀ i : Fin k, (f i).1 ∉ I then (1 : ℝ) else 0) ≤
      F1 π + F2 π + F3 π + c4 + c5 * F5 π := fun π => by
    have hsum := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := (univ : Finset (Tor l))) fun z _ =>
        arc_pt_bound π z hε' hδ hδ_leε' hεbm hε'V hρ_nn hρ_eq hr_le hk_le)
      (inv_nonneg.mpr hVpos.le)
    have hconst_c4 : (Vol l : ℝ)⁻¹ * ∑ _z : Tor l, c4 = c4 := hconst_z π c4
    refine hsum.trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [mul_add, mul_add, mul_add, mul_add]
    rw [hconst_z π (F1 π), hconst_c4]
    dsimp only [F2, F3, F5, c5]
    rw [← Finset.mul_sum]; ring
  rw [av_eq_sum_prob]
  calc _ ≤ ∑ π : Perm (Tor l), prob l β π * (F1 π + F2 π + F3 π + c4 + c5 * F5 π) :=
        Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (hpt_π π) (prob_nonneg hβ.le π)
    _ = ∑ π, prob l β π * F1 π + ∑ π, prob l β π * F2 π + ∑ π, prob l β π * F3 π +
        ∑ π, prob l β π * c4 + c5 * ∑ π, prob l β π * F5 π := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = av l β 0 F1 + av l β 0 F2 + av l β 0 F3 + c4 + c5 * av l β 0 F5 := by
        rw [hconst_p c4, av_eq_sum_prob, av_eq_sum_prob, av_eq_sum_prob, av_eq_sum_prob]

private lemma arc_step_bound {l r k : ℕ} {β η ε' ε_bm δ ρ αk : ℝ}
    (hβ : 0 < β) (hε' : 0 < ε') (hδ : 0 < δ) (hδ_leε' : δ ≤ ε')
    (hεbm_1 : ε_bm ≤ ε' / 8) (hεbm_2 : ε_bm ≤ αk / 8) (hε'V : 8 ≤ ε' * (Vol l : ℝ))
    (hρ_nn : 0 ≤ ρ) (hρ_eq : ρ = max 0 ((1 + η - ε' / 8) / 2))
    (hr_le : r ≤ l + 2) (hk_le : k ≤ (r + 1) ^ 3) (hαk_pos : 0 < αk)
    {Z9_bd A9_bd : ℝ}
    (hZ9_1 : Z9_bd ≤ αk * ε' / (32 * (k : ℝ) ^ 2 + 1))
    (hZ9_2 : Z9_bd ≤ (αk / 8) * (ε' / 16) ^ 2 * δ)
    (hA9_eq : A9_bd = (αk / 8) * (ε' / 32) ^ 2)
    (h1 : av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, Z9Of (r := r) z π) < Z9_bd)
    (h2 : av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
      ∑ I ∈ bigArcs π ε', (pB (r := r) z I - pV I) ^ 2) < A9_bd)
    (h3 : av l β 0 (fun π => if η + ε_bm < bigMass δ π then (1 : ℝ) else 0) < ε_bm)
    (hρ_bd : (2 / ε') * ρ ^ k < αk / 8)
    (hr_bd : (2 / ε') * ((k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3)) ≤ αk / 8)
    (hδ_small : (2 / ε') * (2 * (k : ℝ) ^ 2 * δ) ≤ αk / 8) :
    av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
      ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
        ∑ f ∈ injTuples k (boxSet l r z),
          (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)) *
            (if ∃ I ∈ bigArcs π ε', ∀ i : Fin k, (f i).1 ∉ I then (1 : ℝ) else 0)) < αk := by
  have hmk2 := arc_markov_lt hβ (X := fun π z => Z9Of (r := r) z π) (t := (ε' / 16) ^ 2 * δ)
    (by positivity) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) h1
  have hmk3 := arc_markov_lt hβ (X := fun π z => ∑ I ∈ bigArcs π ε', (pB (r := r) z I - pV I) ^ 2)
    (t := (ε' / 32) ^ 2) (by positivity) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) h2
  have hZ9_div : Z9_bd / ((ε' / 16) ^ 2 * δ) ≤ αk / 8 := by
    rw [div_le_iff₀ (by positivity)]; linarith only [hZ9_2]
  have hA9_div : A9_bd / (ε' / 32) ^ 2 = αk / 8 := by rw [hA9_eq]; field_simp
  have hZ9_k : (2 / ε') * (2 * (k : ℝ) ^ 2) * Z9_bd ≤ αk / 8 := by
    have hden : 0 < 32 * (k : ℝ) ^ 2 + 1 := by positivity
    calc (2 / ε') * (2 * (k : ℝ) ^ 2) * Z9_bd
        ≤ (2 / ε') * (2 * (k : ℝ) ^ 2) * (αk * ε' / (32 * (k : ℝ) ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left hZ9_1 (by positivity)
      _ = αk * (4 * (k : ℝ) ^ 2) / (32 * (k : ℝ) ^ 2 + 1) := by field_simp; ring
      _ ≤ αk * (4 * (k : ℝ) ^ 2 + 1 / 8) / (32 * (k : ℝ) ^ 2 + 1) :=
          div_le_div_of_nonneg_right (by nlinarith only [hαk_pos]) hden.le
      _ = αk / 8 := by field_simp; ring
  have havg_pt := arc_avg_pt_le (l := l) (r := r) (k := k) hβ hε' hδ hδ_leε'
    hεbm_1 hε'V hρ_nn hρ_eq hr_le hk_le
  have hZ9_lt : (2 / ε') * (2 * (k : ℝ) ^ 2) *
      av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, Z9Of (r := r) z π) ≤
      (2 / ε') * (2 * (k : ℝ) ^ 2) * Z9_bd :=
    mul_le_mul_of_nonneg_left h1.le (by positivity)
  have hbm_lt : av l β 0 (fun π => if η + ε_bm < bigMass δ π then (1 : ℝ) else 0) < αk / 8 :=
    lt_of_lt_of_le h3 hεbm_2
  have hmk2_lt : av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
      if (ε' / 16) ^ 2 * δ < Z9Of (r := r) z π then (1 : ℝ) else 0) < αk / 8 :=
    hmk2.trans_le hZ9_div
  have hmk3_lt : av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
      if (ε' / 32) ^ 2 < ∑ I ∈ bigArcs π ε', (pB (r := r) z I - pV I) ^ 2 then (1 : ℝ) else 0) < αk / 8 :=
    hmk3.trans_le hA9_div.le
  have htail_le : (2 / ε') * (ρ ^ k + (k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) + 2 * (k : ℝ) ^ 2 * δ) ≤
      αk / 8 + αk / 8 + αk / 8 := by
    have hsplit : (2 / ε') * (ρ ^ k + (k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3) + 2 * (k : ℝ) ^ 2 * δ) =
        (2 / ε') * ρ ^ k + (2 / ε') * ((k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3)) + (2 / ε') * (2 * (k : ℝ) ^ 2 * δ) := by ring
    linarith only [hsplit, hρ_bd, hr_bd, hδ_small]
  have hz_le : (2 / ε') * (2 * (k : ℝ) ^ 2) *
      av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, Z9Of (r := r) z π) ≤ αk / 8 :=
    hZ9_lt.trans hZ9_k
  exact havg_pt.trans_lt (by linarith only [hbm_lt, hmk2_lt, hmk3_lt, htail_le, hz_le, hαk_pos])

private lemma av_Z9Of_eq_zero (l r : ℕ) (β : ℝ) (z : Tor l) :
    av l β 0 (Z9Of (r := r) z) = av l β 0 (Z9Of (r := r) 0) := by
  unfold Z9Of
  rw [← av_conj_torShift l β z]
  congr 1; funext π
  let sh := Equiv.addLeft z
  have hcyc_sh : ∀ x : Tor l, cycSet (sh.permCongr π) (sh x) = (cycSet π x).image sh := fun x => by
    ext y; simp only [mem_cycSet, mem_image]
    constructor
    · intro hsc
      refine ⟨sh.symm y, ?_, sh.apply_symm_apply y⟩
      have h1 : (sh.permCongr π).SameCycle (sh x) (sh (sh.symm y)) := by
        simpa [sh.apply_symm_apply] using hsc
      exact (sameCycle_conj sh π x (sh.symm y)).mp h1
    · rintro ⟨w, hw, rfl⟩; exact (sameCycle_conj sh π x w).mpr hw
  have hbox_sh : boxSet l r z = (boxSet l r 0).image sh := by
    ext y; simp only [boxSet, mem_image, mem_univ, true_and, sh, Equiv.coe_addLeft]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨boxEmbed l r 0 x, ⟨x, rfl⟩, ?_⟩
      rw [← hx]; funext i; change z i + (0 + ((x i).val : ZMod (l + 3))) = z i + ((x i).val : ZMod (l + 3)); ring
    · rintro ⟨_, ⟨x, rfl⟩, hy⟩
      refine ⟨x, ?_⟩
      rw [← hy]; funext i; change z i + ((x i).val : ZMod (l + 3)) = z i + (0 + ((x i).val : ZMod (l + 3))); ring
  symm
  refine Finset.sum_bij (fun C _ => C.image sh)
    (fun C hC => by
      obtain ⟨x, _, rfl⟩ := mem_image.mp hC
      exact mem_image.mpr ⟨sh x, mem_univ _, hcyc_sh x⟩)
    (fun C1 _ C2 _ heq => by
      ext x; constructor
      · intro hx; obtain ⟨y, hy, hxy⟩ := mem_image.mp (heq ▸ mem_image_of_mem sh hx)
        exact (sh.injective hxy) ▸ hy
      · intro hx; obtain ⟨y, hy, hxy⟩ := mem_image.mp (heq.symm ▸ mem_image_of_mem sh hx)
        exact (sh.injective hxy) ▸ hy)
    (fun C hC => by
      obtain ⟨y, _, rfl⟩ := mem_image.mp hC
      exact ⟨cycSet π (sh.symm y), mem_image_of_mem _ (mem_univ _), by rw [← hcyc_sh, sh.apply_symm_apply]⟩)
    (fun C _ => by
      have hcard_inter : (C.image sh ∩ boxSet l r z).card = (C ∩ boxSet l r 0).card := by
        rw [hbox_sh]
        symm
        exact Finset.card_bij (fun x _ => sh x)
          (fun x hx => mem_inter.mpr ⟨mem_image_of_mem sh (mem_inter.mp hx).1,
            mem_image_of_mem sh (mem_inter.mp hx).2⟩)
          (fun _ _ _ _ he => sh.injective he)
          (fun y hy => by
            obtain ⟨x1, hx1, rfl⟩ := mem_image.mp (mem_inter.mp hy).1
            obtain ⟨x2, hx2, hx12⟩ := mem_image.mp (mem_inter.mp hy).2
            exact ⟨x1, mem_inter.mpr ⟨hx1, (sh.injective hx12) ▸ hx2⟩, rfl⟩)
      rw [hcard_inter, hbox_sh, Finset.card_image_of_injective _ sh.injective,
        Finset.card_image_of_injective _ sh.injective])

lemma av_avg_Z9Of_eq_zero (l r : ℕ) (β : ℝ) :
    av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l, Z9Of (r := r) z π) =
      av l β 0 (fun σ =>
        let B := boxSet l r 0
        ∑ C ∈ Finset.image (cycSet σ) univ, ((C ∩ B).card / (B.card : ℝ) - (C.card : ℝ) / (Vol l : ℝ)) ^ 2) := by
  have hVne : (Vol l : ℝ) ≠ 0 := by exact_mod_cast (vol_pos l).ne'
  simp_rw [av_eq_sum_prob, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : ∀ z : Tor l,
      ∑ π : Perm (Tor l), prob l β π * ((Vol l : ℝ)⁻¹ * Z9Of (r := r) z π) =
      (Vol l : ℝ)⁻¹ * av l β 0 (Z9Of (r := r) z) := fun z => by
    rw [av_eq_sum_prob, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hswap, ← Finset.mul_sum]
  have hz_eq : ∀ z : Tor l, av l β 0 (Z9Of (r := r) z) = av l β 0 (Z9Of (r := r) 0) :=
    av_Z9Of_eq_zero l r β
  simp_rw [hz_eq, Finset.sum_const, card_univ, card_tor l, nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ hVne, av_eq_sum_prob]
  rfl

lemma max_arc_bound_box {β m : ℝ} (hβ : 0 < β) (hm : mag β m) (hm_pos : 0 < m)
    (hsat : Tendsto (fun j : ℕ => av (2 * j + 1) β 0
      (fun σ => (∑ x : Tor (2 * j + 1), (len σ x : ℝ)) / (Vol (2 * j + 1) : ℝ) ^ 2))
      atTop (nhds ((2 * m) ^ 2 / 3)))
    {ε' α : ℝ} (hε' : 0 < ε') (hα : 0 < α) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ r₀ : ℕ, ∀ r ≥ r₀, ∃ j₀ : ℕ, ∀ j ≥ j₀,
        let l := 2 * j + 1
        av l β 0 (fun π => (Vol l : ℝ)⁻¹ * ∑ z : Tor l,
          ((injTuples k (boxSet l r z)).card : ℝ)⁻¹ *
            ∑ f ∈ injTuples k (boxSet l r z),
              (2 : ℝ) ^ (-((hitCycs π (fun i => (f i).1)).card : ℤ)) *
                (if ∃ I ∈ bigArcs π ε', ∀ i : Fin k, (f i).1 ∉ I then (1 : ℝ) else 0)) <
        α * ak k (2 * m) := by
  set η := 2 * m
  have hη_pos : 0 < η := by positivity
  have hη_le1 : η ≤ 1 := eta_le_one hβ hm
  set ρ : ℝ := max 0 ((1 + η - ε' / 8) / 2)
  have hρ_nn : 0 ≤ ρ := le_max_left _ _
  obtain ⟨k₀, hk₀⟩ := arc_lim_k_rho hη_pos hη_le1 hε' hα
  refine ⟨max k₀ 1, fun k hk => ?_⟩
  have hak_pos : 0 < ak k η := ak_pos_of_pos k hη_pos hη_le1
  set αk : ℝ := α * ak k η
  have hαk_pos : 0 < αk := mul_pos hα hak_pos
  have hρ_bd : (2 / ε') * ρ ^ k < αk / 8 := hk₀ k (le_trans (le_max_left _ _) hk)
  set δ₀ : ℝ := min ε' (αk * ε' / (64 * ((k : ℝ) ^ 2 + 1)))
  refine ⟨δ₀, lt_min hε' (by positivity), fun δ hδ hδ_le => ?_⟩
  have hδ_leε' : δ ≤ ε' := hδ_le.trans (min_le_left _ _)
  have hδ_small : (2 / ε') * (2 * (k : ℝ) ^ 2 * δ) ≤ αk / 8 := by
    have h1 := hδ_le.trans (min_le_right _ _)
    have hden : 0 < 64 * ((k : ℝ) ^ 2 + 1) := by positivity
    calc (2 / ε') * (2 * (k : ℝ) ^ 2 * δ)
        ≤ (2 / ε') * (2 * (k : ℝ) ^ 2 * (αk * ε' / (64 * ((k : ℝ) ^ 2 + 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
      _ = αk * (4 * (k : ℝ) ^ 2) / (64 * ((k : ℝ) ^ 2 + 1)) := by field_simp; ring
      _ ≤ αk * (8 * ((k : ℝ) ^ 2 + 1)) / (64 * ((k : ℝ) ^ 2 + 1)) :=
          div_le_div_of_nonneg_right (by nlinarith only [hαk_pos, sq_nonneg (k : ℝ)]) hden.le
      _ = αk / 8 := by field_simp; ring
  set ε_bm : ℝ := min (ε' / 8) (αk / 8)
  set Z9_bd : ℝ := min (αk * ε' / (32 * (k : ℝ) ^ 2 + 1))
    ((αk / 8) * (ε' / 16) ^ 2 * δ)
  set A9_bd : ℝ := (αk / 8) * (ε' / 32) ^ 2
  obtain ⟨r1, hr1⟩ := block_spin_Z9 hβ hm hm_pos hsat Z9_bd (lt_min (by positivity) (by positivity))
  obtain ⟨r2, hr2⟩ := arc_partition_Z9 hβ hm hm_pos hsat hε' (α := A9_bd) (by positivity)
  set M_r : ℝ := 16 / (ε' * αk) + 16 * (k : ℝ) ^ 2 / (ε' * αk)
  set r₀ := max (max (max r1 r2) k) (Nat.ceil M_r + 1)
  refine ⟨r₀, fun r hr => ?_⟩
  have hr_bd : (2 / ε') * ((k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3)) ≤ αk / 8 := by
    have ha : Nat.ceil M_r + 1 ≤ r := le_trans (le_max_right _ _) hr
    have hge : 16 * (k : ℝ) ^ 2 / (ε' * αk) ≤ (r + 1 : ℝ) ^ 3 := by
      have h1' : 16 * (k : ℝ) ^ 2 / (ε' * αk) ≤ (r : ℝ) := by
        have hceil : M_r ≤ (r : ℝ) := (Nat.le_ceil M_r).trans (by exact_mod_cast (by omega : Nat.ceil M_r ≤ r))
        dsimp only [M_r] at hceil
        linarith only [hceil, show 0 ≤ 16 / (ε' * αk) by positivity]
      have h2' : (1 : ℝ) ≤ (r + 1 : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) r]
      nlinarith only [h1', h2', sq_nonneg (r + 1 : ℝ)]
    rw [show (2 / ε') * ((k : ℝ) ^ 2 / ((r + 1 : ℝ) ^ 3)) = 2 * (k : ℝ) ^ 2 / (ε' * (r + 1 : ℝ) ^ 3) by field_simp,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    have := (div_le_iff₀ (mul_pos hε' hαk_pos)).mp hge; linarith only [this]
  obtain ⟨j1, hj1⟩ := hr1 r (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hr)
  obtain ⟨j2, hj2⟩ := hr2 r (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hr)
  have hev_bm := bigMass_le_eta hβ hm hm_pos hsat hδ (show 0 < ε_bm by positivity)
  obtain ⟨j3, hj3⟩ := eventually_atTop.mp hev_bm
  set jV := Nat.ceil (8 / ε') + 1
  refine ⟨max (max j1 j2) (max j3 (max r jV)), fun j hj => ?_⟩
  have hjr : max r jV ≤ j := le_trans (le_max_right j3 _) (le_trans (le_max_right _ _) hj)
  have hr_le : r ≤ (2 * j + 1) + 2 := by have := le_trans (le_max_left r jV) hjr; omega
  have hk_le : k ≤ (r + 1) ^ 3 := by
    have : k ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr
    nlinarith only [this, sq_nonneg (r + 1)]
  have hε'V : 8 ≤ ε' * (Vol (2 * j + 1) : ℝ) := by
    have h1 : jV ≤ j := le_trans (le_max_right r jV) hjr
    have h2 : (8 / ε' : ℝ) ≤ (jV : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h3 : (jV : ℝ) ≤ (Vol (2 * j + 1) : ℝ) := by
      unfold Vol; exact_mod_cast (by nlinarith only [h1, sq_nonneg j] : jV ≤ (2 * j + 4) ^ 3)
    linarith only [(div_le_iff₀ hε').mp (h2.trans h3)]
  have hz9_avg := (av_avg_Z9Of_eq_zero (2 * j + 1) r β).trans_lt
    (hj1 j (le_trans (le_max_left j1 j2) (le_trans (le_max_left _ _) hj)))
  exact arc_step_bound hβ hε' hδ hδ_leε' (min_le_left _ _) (min_le_right _ _) hε'V
    hρ_nn rfl hr_le hk_le hαk_pos (min_le_left _ _) (min_le_right _ _) rfl
    hz9_avg
    (hj2 j (le_trans (le_max_right j1 j2) (le_trans (le_max_left _ _) hj)))
    (hj3 j (le_trans (le_max_left j3 _) (le_trans (le_max_right _ _) hj)))
    hρ_bd hr_bd hδ_small

end MassAndArcs6

end FerroODCM
end
