import Mathlib
import Conjectures.EdgePublic.FerroCompleteClockColumnConcentration.ClockBridge8

noncomputable section
namespace FCCC.CD

open Finset Equiv Filter MeasureTheory FTOD FTOD.FixedClock FCCC.CB FCCC.CS FCCC.CB4 FCCC.CB5 FCCC.CB6 FCCC.CB7
open scoped Classical Topology

lemma finset_prod_le_prod' {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    exact mul_le_mul ha1
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (ha0.trans ha1)

lemma eq_of_perm_lt_cd {α : Type*} {f : α → ℝ} :
    ∀ {l1 l2 : List α}, l1.Perm l2 → (l1.Pairwise fun a b => f a < f b) →
      (l2.Pairwise fun a b => f a < f b) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => absurd h.length_eq (by simp)
  | _ :: _, [], h, _, _ => absurd h.length_eq (by simp)
  | a :: t1, b :: t2, h, hp1, hp2 => by
    have hab : a = b := by
      have ha : a ∈ b :: t2 := h.subset (List.mem_cons_self ..)
      have hb : b ∈ a :: t1 := h.symm.subset (List.mem_cons_self ..)
      rcases List.mem_cons.mp ha with rfl | ha'
      · rfl
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exfalso
          exact lt_asymm ((List.pairwise_cons.mp hp1).1 b hb') ((List.pairwise_cons.mp hp2).1 a ha')
    subst hab; congr 1
    exact eq_of_perm_lt_cd (List.Perm.cons_inv h) (List.pairwise_cons.mp hp1).2 (List.pairwise_cons.mp hp2).2

lemma pairwise_lt_of_le_nodup_cd {α : Type*} {f : α → ℝ} {l : List α}
    (hnd : l.Nodup) (hle : l.Pairwise fun a b => f a ≤ f b)
    (htie : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    l.Pairwise fun a b => f a < f b := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    rw [List.pairwise_cons] at hle ⊢
    rw [List.nodup_cons] at hnd
    refine ⟨fun b hb => lt_of_le_of_ne (hle.1 b hb) fun heq => ?_,
      ih hnd.2 hle.2 fun x hx y hy => htie x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)⟩
    exact hnd.1 (htie a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) heq ▸ hb)

lemma perm'_eq_of_strict_list {l : ℕ} (w : W' l) (L : List (E' l × ℝ))
    (hs : L.Pairwise fun a b => a.2 < b.2)
    (hmem : ∀ z : E' l × ℝ, z ∈ L ↔ z.2 ∈ w z.1) :
    perm' w = L.foldl (fun (p : Equiv.Perm (X' l)) z => p.trans (Equiv.swap z.1.1 (tip' z.1))) 1 := by
  dsimp [perm']
  let A := (Finset.univ : Finset (E' l)).biUnion fun e => (w e).image fun t => (e, t)
  let M := A.toList.mergeSort (fun a b => decide (a.2 ≤ b.2))
  have hM_perm_mem (z : E' l × ℝ) : z ∈ M ↔ z.2 ∈ w z.1 := by
    rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList]
    simp only [A, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨e', t', ht', rfl⟩; exact ht'
    · intro ht'; exact ⟨z.1, z.2, ht', rfl⟩
  have hM_nd : M.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr A.nodup_toList
  have hL_nd : L.Nodup := hs.imp fun h he => (ne_of_lt h) (congrArg Prod.snd he)
  have hperm : M.Perm L := (List.perm_ext_iff_of_nodup hM_nd hL_nd).mpr fun z =>
    (hM_perm_mem z).trans (hmem z).symm
  have hM_le : M.Pairwise fun a b => a.2 ≤ b.2 := by
    have hp := List.pairwise_mergeSort (le := fun a b : E' l × ℝ => decide (a.2 ≤ b.2))
      (by intro a b c hab hbc; exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (by intro a b; simpa [decide_eq_true_eq] using le_total a.2 b.2) A.toList
    exact hp.imp fun h => of_decide_eq_true h
  have hM_tie : ∀ a ∈ M, ∀ b ∈ M, a.2 = b.2 → a = b := by
    intro a ha b hb hab
    have haL : a ∈ L := (hmem a).mpr ((hM_perm_mem a).mp ha)
    have hbL : b ∈ L := (hmem b).mpr ((hM_perm_mem b).mp hb)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem haL
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hbL
    have hij : i = j := by
      rcases lt_trichotomy i j with h | rfl | h
      · exact absurd hab (ne_of_lt (List.pairwise_iff_getElem.mp hs i j hi hj h))
      · rfl
      · exact absurd hab.symm (ne_of_lt (List.pairwise_iff_getElem.mp hs j i hj hi h))
    subst hij; rfl
  have hM_eq : M = L := eq_of_perm_lt_cd (f := Prod.snd) hperm (pairwise_lt_of_le_nodup_cd hM_nd hM_le hM_tie) hs
  exact congrArg (fun S : List (E' l × ℝ) =>
    S.foldl (fun (p : Equiv.Perm (X' l)) z => p.trans (Equiv.swap z.1.1 (tip' z.1))) 1) hM_eq

lemma poisBd_ind_tick_ge {l : ℕ} (A : Finset (E' l)) (c0 : ℝ) :
    PoisBd (fun w : W' l => if c0 < (tickCount A w : ℝ) then (1 : ℝ) else 0) := by
  refine poisBd_of_bdd 1 zero_le_one (fun _ => by split_ifs <;> norm_num) fun m e => ?_
  have hm_edge (a : E' l) :
      Measurable (fun t : Fin m → ℝ => (((Finset.univ.filter fun i : Fin m => e i = a).image t).card : ℝ)) := by
    let F : Finset (Fin m) := Finset.univ.filter fun i => e i = a
    have hm_nat : Measurable (fun t : Fin m → ℝ => (F.image t).card) := by
      refine measurable_to_countable' fun y => ?_
      have heq : (fun t : Fin m → ℝ => (F.image t).card) ⁻¹' {y} =
          ⋃ (G : Finset (Fin m)) (_ : G ⊆ F ∧ G.card = y),
            (⋂ i ∈ G, ⋂ j ∈ G, if i = j then Set.univ else {t | t i ≠ t j}) ∩
            (⋂ i ∈ F, ⋃ j ∈ G, {t | t i = t j}) := by
        ext t; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
          Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · intro hy
          have hφ_ex : ∀ z : {z // z ∈ F.image t}, ∃ i ∈ F, t i = z.val :=
            fun z => Finset.mem_image.mp (show z.val ∈ F.image t from z.property)
          choose φ hφ using hφ_ex
          let G : Finset (Fin m) := Finset.univ.image φ
          have hGsub : G ⊆ F := fun i hi => by
            obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hi; exact (hφ z).1
          have hGinj : Set.InjOn t G := fun i hi j hj hij => by
            obtain ⟨z1, _, rfl⟩ := Finset.mem_image.mp hi
            obtain ⟨z2, _, rfl⟩ := Finset.mem_image.mp hj
            congr 1; apply Subtype.ext; rw [← (hφ z1).2, ← (hφ z2).2, hij]
          have hGim : G.image t = F.image t := by
            ext u; constructor
            · intro hu; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
              exact Finset.mem_image_of_mem t (hGsub hi)
            · intro hu; exact Finset.mem_image.mpr
                ⟨φ ⟨u, hu⟩, Finset.mem_image_of_mem φ (Finset.mem_univ _), (hφ ⟨u, hu⟩).2⟩
          refine ⟨G, ⟨hGsub, by rw [← Finset.card_image_of_injOn hGinj, hGim, hy]⟩,
            fun i hi j hj => ?_, fun i hi => ?_⟩
          · split_ifs with hij
            · trivial
            · exact fun h => hij (hGinj hi hj h)
          · have : t i ∈ G.image t := hGim ▸ Finset.mem_image_of_mem t hi
            obtain ⟨j, hj, htj⟩ := Finset.mem_image.mp this
            exact ⟨j, hj, htj.symm⟩
        · rintro ⟨G, ⟨hGsub, hGc⟩, hpw, hcov⟩
          have hGinj : Set.InjOn t G := fun i hi j hj hij => by
            by_contra hne
            have := hpw i hi j hj; simp [hne] at this; exact this hij
          have hGim : G.image t = F.image t := by
            ext u; constructor
            · intro hu; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
              exact Finset.mem_image_of_mem t (hGsub hi)
            · intro hu; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
              obtain ⟨j, hj, htj⟩ := hcov i hi
              exact Finset.mem_image.mpr ⟨j, hj, htj.symm⟩
          rw [← hGim, Finset.card_image_of_injOn hGinj, hGc]
      rw [heq]
      refine MeasurableSet.iUnion fun G => MeasurableSet.iUnion fun _ =>
        MeasurableSet.inter ?_ ?_
      · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
          MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
        split_ifs
        · exact MeasurableSet.univ
        · exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
      · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
          MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
            measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
    exact (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hm_nat
  have htc (t : Fin m → ℝ) : (tickCount A (clock' e t) : ℝ) =
      ∑ a ∈ A, (((Finset.univ.filter fun i : Fin m => e i = a).image t).card : ℝ) := by
    simp [tickCount, clock']
  simp_rw [htc]
  exact Measurable.ite
    (measurableSet_lt measurable_const (Finset.measurable_sum A fun a _ => hm_edge a))
    measurable_const measurable_const


lemma poisEW_wtA_merge_prod_le {l : ℕ} {A B : Finset (E' l)} (hAB : Disjoint A B)
    {lo hi a : ℝ} (hlo : lo ≤ hi) (ha : 0 ≤ a) (b : ℝ)
    {G K : W' l → ℝ} (hG : PoisBd G) (hK : PoisBd K)
    (hGnn : ∀ w, 0 ≤ G w) (hKnn : ∀ w, 0 ≤ K w) :
    poisEW (A ∪ B) lo hi a (fun w => wtA b w * (G (restrictW A w) * K (restrictW B w))) ≤
      poisEW A lo hi a (fun w1 => wtA b w1 * G w1) *
        poisEW B lo hi a (fun w2 => (4 : ℝ) ^ tickCount B w2 * K w2) := by
  have hwt := poisBd_wtA (l := l) b
  have hG_r := poisBd_restrictW' A hG
  have hK_r := poisBd_restrictW' B hK
  have hprod := poisBd_mul hwt (poisBd_mul hG_r hK_r)
  rw [poisEW_union_edge hAB hlo ha hprod]
  set c : ℝ := poisEW B lo hi a (fun w2 => (4 : ℝ) ^ tickCount B w2 * K w2)
  have hG1 := poisEW_inner_bd B (a := a) hlo hprod
  have hG2 : PoisBd (fun w1 : W' l => (wtA b w1 * G w1) * c) := by
    obtain ⟨⟨B₀, C, hB₀, hC, hbd⟩, hm⟩ := poisBd_mul hwt hG
    exact ⟨⟨B₀ * |c|, C, mul_nonneg hB₀ (abs_nonneg _), hC, fun w => by
      rw [abs_mul]; calc _ ≤ (B₀ * C ^ tickCount Finset.univ w) * |c| :=
        mul_le_mul_of_nonneg_right (hbd w) (abs_nonneg _)
        _ = (B₀ * |c|) * C ^ tickCount Finset.univ w := by ring⟩,
      fun n e => (hm n e).mul measurable_const⟩
  have h1 := poisEW_le_of_ae (A := A) hlo ha hG1 hG2 fun n1 e1 he1 =>
    Filter.Eventually.of_forall fun t1 _ hinj1 => by
      rw [poisEW_congr_supp (A := B) fun w2 hw2 => by
        rw [restrictW_mergeW_disjoint hAB (clock'_support he1 t1) hw2,
            restrictW_mergeW_left hAB (clock'_support he1 t1) hw2]]
      have hinner : poisEW B lo hi a (fun w2 => wtA b (mergeW (clock' e1 t1) w2) * K w2) ≤
          wtA b (clock' e1 t1) * c := by
        have h4 : PoisBd (fun w2 => (4 : ℝ) ^ tickCount B w2 * K w2) :=
          poisBd_mul (poisBd_pow_tick B (by norm_num : (1 : ℝ) ≤ 4)) hK
        have h1_b : PoisBd (fun w2 => wtA b (mergeW (clock' e1 t1) w2) * K w2) := by
          refine poisBd_mul ?_ hK
          obtain ⟨_, hmeas⟩ := hwt
          exact ⟨⟨(2 * Real.exp (|b| / 2)) ^ V' l, 1, by positivity, le_rfl, fun w2 => by
            rw [one_pow, mul_one, abs_of_pos (wtA_pos b _)]; exact wtA_le_bound b _⟩,
            fun n2 e2 => by
              rw [show (fun t2 => wtA b (mergeW (clock' e1 t1) (clock' e2 t2))) =
                fun t2 => wtA b (clock' (Fin.append e1 e2) (Fin.append t1 t2)) from
                funext fun t2 => by rw [clock'_append]]
              exact (hmeas _ _).comp (continuous_pi fun i => by
                induction i using Fin.addCases with
                | left i0 =>
                  rw [show (fun t2 : Fin n2 → ℝ => Fin.append t1 t2 (Fin.castAdd n2 i0)) = fun _ => t1 i0 from
                    funext fun t2 => Fin.append_left t1 t2 i0]; exact continuous_const
                | right j0 =>
                  rw [show (fun t2 : Fin n2 → ℝ => Fin.append t1 t2 (Fin.natAdd n1 j0)) = fun t2 => t2 j0 from
                    funext fun t2 => Fin.append_right t1 t2 j0]; exact continuous_apply j0).measurable⟩
        have h2_b := poisBd_const_mul (wtA b (clock' e1 t1)) h4
        have hsub := poisEW_le_of_ae (A := B) hlo ha h1_b h2_b fun n2 e2 he2 => by
          have hcross : (volume : Measure (Fin n2 → ℝ))
              {t2 : Fin n2 → ℝ | ∃ i : Fin n1, ∃ j : Fin n2, t1 i = t2 j} = 0 := by
            have : {t2 : Fin n2 → ℝ | ∃ i : Fin n1, ∃ j : Fin n2, t1 i = t2 j} =
                ⋃ i : Fin n1, ⋃ j : Fin n2, {t2 : Fin n2 → ℝ | t2 j = t1 i} := by ext; simp [eq_comm]
            rw [this]; exact measure_iUnion_null fun i => measure_iUnion_null fun j => volume_hyperplane_zero j (t1 i)
          refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr hcross) fun t2 ht2 _ hinj2 => ?_
          have hinj_app : Function.Injective (Fin.append t1 t2) := by
            intro a1 a2 heq
            induction a1 using Fin.addCases with
            | left i1 => induction a2 using Fin.addCases with
              | left i2 => simp only [Fin.append_left] at heq; rw [hinj1 heq]
              | right j2 => simp only [Fin.append_left, Fin.append_right] at heq; exact absurd ⟨i1, j2, heq⟩ ht2
            | right j1 => induction a2 using Fin.addCases with
              | left i2 => simp only [Fin.append_left, Fin.append_right] at heq; exact absurd ⟨i2, j1, heq.symm⟩ ht2
              | right j2 => simp only [Fin.append_right] at heq; rw [hinj2 heq]
          have hbd_wt := (wtA_merge_bounds_inj b e1 e2 t1 t2 hinj_app).2
          have htc2 : tickCount B (clock' e2 t2) = n2 := by
            rw [tickCount_clock_of_inj B e2 t2 hinj2]
            have : Finset.univ.filter (fun i : Fin n2 => e2 i ∈ B) = Finset.univ := by ext i; simp [he2 i]
            rw [this, Finset.card_univ, Fintype.card_fin]
          rw [htc2, ← mul_assoc]; rw [mul_comm ((4 : ℝ) ^ n2)] at hbd_wt
          exact mul_le_mul_of_nonneg_right hbd_wt (hKnn _)
        rwa [poisEW_mul_const] at hsub
      rw [show (fun w2 => wtA b (mergeW (clock' e1 t1) w2) * (G (clock' e1 t1) * K w2)) =
          fun w2 => G (clock' e1 t1) * (wtA b (mergeW (clock' e1 t1) w2) * K w2) from
          funext fun _ => by ring, poisEW_mul_const]
      calc G (clock' e1 t1) * poisEW B lo hi a (fun w2 => wtA b (mergeW (clock' e1 t1) w2) * K w2)
          ≤ G (clock' e1 t1) * (wtA b (clock' e1 t1) * c) := mul_le_mul_of_nonneg_left hinner (hGnn _)
        _ = (wtA b (clock' e1 t1) * G (clock' e1 t1)) * c := by ring
  refine h1.trans_eq ?_
  rw [show (fun w1 : W' l => (wtA b w1 * G w1) * c) = fun w1 => c * (wtA b w1 * G w1) from
      funext fun _ => mul_comm _ _, poisEW_mul_const, mul_comm]
where
  poisBd_restrictW' {l : ℕ} (B : Finset (E' l)) {H : W' l → ℝ} (hH : PoisBd H) :
      PoisBd (fun w => H (restrictW B w)) := by
    obtain ⟨⟨B₀, C, hB₀, hC, hbd⟩, hmeas⟩ := hH
    refine ⟨⟨B₀, C, hB₀, hC, fun w => (hbd _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hC (Finset.sum_le_sum fun e _ => by dsimp [restrictW]; split_ifs <;> simp)) hB₀)⟩,
      fun n e => ?_⟩
    let B' := Finset.univ.filter fun k : Fin n => e k ∈ B
    let eB : {k : Fin n // k ∈ B'} ≃ Fin B'.card := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])
    have hres (t : Fin n → ℝ) : restrictW B (clock' e t) =
        clock' (fun r => e (eB.symm r).val) (fun r => t (eB.symm r).val) := by
      funext a; ext u; dsimp only [restrictW]
      by_cases ha' : a ∈ B
      · rw [ite_eq_left ha']; simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨k, hk, hu⟩ => ⟨eB ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.symm ▸ ha'⟩⟩, by simp [hk], by simp [hu]⟩,
               fun ⟨r, hr, hu⟩ => ⟨(eB.symm r).val, hr, hu⟩⟩
      · rw [ite_eq_right ha']; simp only [clock', Finset.notMem_empty, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, false_iff, not_exists, not_and]
        intro r hr _; exact ha' (hr ▸ (Finset.mem_filter.mp (eB.symm r).property).2)
    rw [show (fun t => H (restrictW B (clock' e t))) =
      fun t => H (clock' (fun r => e (eB.symm r).val) (fun r => t (eB.symm r).val)) from funext fun t => by rw [hres]]
    exact (hmeas B'.card _).comp (continuous_pi fun r => continuous_apply (eB.symm r).val).measurable

lemma poisBd_restrictW_cd {l : ℕ} (B : Finset (E' l)) {H : W' l → ℝ} (hH : PoisBd H) :
    PoisBd (fun w => H (restrictW B w)) :=
  poisEW_wtA_merge_prod_le.poisBd_restrictW' B hH

lemma card_ne_fin3 (d : Fin 3) : Fintype.card {i : Fin 3 // i ≠ d} = 2 := by
  revert d; decide

lemma one_le_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using finset_prod_le_prod' (fun _ _ => zero_le_one) hf

lemma raw'_one_pos_cd {l : ℕ} {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    0 < raw' l a b (fun _ => 1) := by
  rw [raw'_eq_poisEW_wtA]
  have h1 : PoisBd (fun w : W' l => wtA b w * 1) :=
    poisBd_mul (poisBd_wtA b) (poisBd_of_bdd 1 zero_le_one (fun _ => by norm_num) (fun _ _ => measurable_const))
  have h0 := poisEW_zero_term_le (A := Finset.univ) (lo := 0) (hi := 1) (a := a) zero_le_one ha h1
    (fun w => mul_nonneg (wtA_pos b w).le zero_le_one)
  have hp : 0 < wtA (l := l) b (fun _ => ∅) := wtA_pos b _
  change wtA b (fun _ => ∅) * 1 ≤ _ at h0; linarith

private lemma poisBd_wtA_merge {l n1 : ℕ} (b : ℝ) (e1 : Fin n1 → E' l) (t1 : Fin n1 → ℝ) :
    PoisBd (fun w2 => wtA b (mergeW (clock' e1 t1) w2)) := by
  refine ⟨⟨(2 * Real.exp (|b| / 2)) ^ V' l, 1, by positivity, le_rfl, fun w2 => by
    rw [one_pow, mul_one, abs_of_pos (wtA_pos b _)]; exact wtA_le_bound b _⟩, fun n2 e2 => ?_⟩
  rw [show (fun t2 => wtA b (mergeW (clock' e1 t1) (clock' e2 t2))) =
    fun t2 => wtA b (clock' (Fin.append e1 e2) (Fin.append t1 t2)) from
    funext fun t2 => by rw [clock'_append]]
  exact ((poisBd_wtA (l := l) b).2 _ _).comp (continuous_pi fun i => by
    induction i using Fin.addCases with
    | left i0 =>
      rw [show (fun t2 : Fin n2 → ℝ => Fin.append t1 t2 (Fin.castAdd n2 i0)) = fun _ => t1 i0 from
        funext fun t2 => Fin.append_left t1 t2 i0]; exact continuous_const
    | right j0 =>
      rw [show (fun t2 : Fin n2 → ℝ => Fin.append t1 t2 (Fin.natAdd n1 j0)) = fun t2 => t2 j0 from
        funext fun t2 => Fin.append_right t1 t2 j0]; exact continuous_apply j0).measurable

lemma poisEW_wtA_ge_subset {l : ℕ} {A B : Finset (E' l)} (hAB : Disjoint A B)
    {lo hi a : ℝ} (hlo : lo ≤ hi) (ha : 0 ≤ a) (b : ℝ)
    {G : W' l → ℝ} (hG : PoisBd G) (hGnn : ∀ w, 0 ≤ G w) :
    poisEW A lo hi a (fun w1 => wtA b w1 * G w1) ≤
      poisEW (A ∪ B) lo hi a (fun w => wtA b w * G (restrictW A w)) := by
  have hwt := poisBd_wtA (l := l) b
  have hG_r := poisBd_restrictW_cd A hG
  rw [poisEW_union_edge hAB hlo ha (poisBd_mul hwt hG_r)]
  have hinner_bd := poisEW_inner_bd B (a := a) hlo (poisBd_mul hwt hG_r)
  refine poisEW_le_of_ae (A := A) hlo ha (poisBd_mul hwt hG) hinner_bd fun n1 e1 he1 =>
    Filter.Eventually.of_forall fun t1 _ _ => ?_
  have hc : poisEW B lo hi a (fun w2 => wtA b (mergeW (clock' e1 t1) w2) * G (restrictW A (mergeW (clock' e1 t1) w2))) =
      G (clock' e1 t1) * poisEW B lo hi a (fun w2 => wtA b (mergeW (clock' e1 t1) w2)) := by
    rw [← poisEW_mul_const]
    exact poisEW_congr_supp fun w2 hw2 => by
      rw [restrictW_mergeW_disjoint hAB (clock'_support he1 t1) hw2, mul_comm]
  rw [hc]
  have h0 := poisEW_zero_term_le (A := B) hlo ha (poisBd_wtA_merge b e1 t1) (fun w2 => (wtA_pos b _).le)
  rw [mergeW_empty_right] at h0
  rw [mul_comm (wtA b (clock' e1 t1))]
  exact mul_le_mul_of_nonneg_left h0 (hGnn _)

lemma poisEW_pow_tick_tail_le {l : ℕ} (A : Finset (E' l)) {a C c₀ : ℝ}
    (ha : 0 ≤ a) (hC : 1 ≤ C) :
    poisEW A 0 1 a (fun w => C ^ tickCount A w * if c₀ < (tickCount A w : ℝ) then 1 else 0) ≤
      Real.exp (-c₀ + a / 2 * (C * Real.exp 1) * (A.card : ℝ)) := by
  have h1 : PoisBd (fun w : W' l => C ^ tickCount A w * if c₀ < (tickCount A w : ℝ) then 1 else 0) :=
    poisBd_mul (poisBd_pow_tick A hC)
      (poisBd_ind_tick_ge A c₀)
  have h2 : PoisBd (fun w : W' l => Real.exp (-c₀) * (C * Real.exp 1) ^ tickCount A w) :=
    poisBd_const_mul _ (poisBd_pow_tick A (by nlinarith [Real.add_one_le_exp (1 : ℝ)]))
  have hm := poisEW_mono (A := A) zero_le_one ha h1 h2 fun w => by
    rw [mul_pow, ← Real.exp_nat_mul]
    split_ifs with hgt
    · rw [mul_one]
      have : 1 ≤ Real.exp (-c₀ + (tickCount A w : ℝ) * 1) := Real.one_le_exp (by linarith)
      rw [Real.exp_add] at this
      calc C ^ tickCount A w = C ^ tickCount A w * 1 := (mul_one _).symm
        _ ≤ C ^ tickCount A w * (Real.exp (-c₀) * Real.exp ((tickCount A w : ℝ) * 1)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = Real.exp (-c₀) * (C ^ tickCount A w * Real.exp ((tickCount A w : ℝ) * 1)) := by ring
    · rw [mul_zero]; positivity
  rw [poisEW_mul_const, poisEW_pow_tick_eq A zero_le_one (by nlinarith [Real.add_one_le_exp (1 : ℝ)]),
    sub_zero, mul_one, ← Real.exp_add] at hm
  exact hm


end FCCC.CD
end
