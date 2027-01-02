import Mathlib
import Conjectures.EdgePublic.FerroCompleteClockColumnConcentration.ClockBridge7

noncomputable section
namespace FCCC.CB7

open Finset Equiv Filter MeasureTheory FTOD FTOD.FixedClock FCCC.CB FCCC.CS FCCC.CB4 FCCC.CB5 FCCC.CB6 FCCC.MB
open scoped Classical Topology

lemma condMean_zero_inner (S : Finset EI') {D : ℕ} (hD : 0 < D)
    {l : ℕ} (hl : 2 * radOf S < l + 3) {F : ViewC S → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hFm : Measurable[msViewC S] F) (hF : ∀ z, |F z| ≤ M)
    (β : ℝ) (hβ : 0 ≤ β) (a : ℝ) (ha : |a| ≤ 1) (x : X' l) (w0 : W' l)
    (hw0_supp : ∀ e, e ∈ S.image (shiftE x) → w0 e = ∅)
    (hw0_op : ∀ e u, u ∈ w0 e → ∃ j : Fin D, (j.val : ℝ) / (D : ℝ) < u ∧ u < ((j.val + 1 : ℕ) : ℝ) / (D : ℝ)) :
    let Sloc : Finset (E' l) := S.image (shiftE x)
    poisEW Sloc 0 1 β (fun w1 => wtA 0 (mergeW w0 w1) * Yfun S D F a x (mergeW w0 w1)) = 0 := by
  intro Sloc
  have hDp : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hwt := poisBd_wtA (l := l) 0
  have hY := poisBd_Yfun S hD hM hFm hF ha x
  have hG_bd : PoisBd (fun w1 => wtA 0 (mergeW w0 w1) * Yfun S D F a x (mergeW w0 w1)) := by
    have hmerge_bd {H : W' l → ℝ} (hH : PoisBd H) : PoisBd (fun w1 => H (mergeW w0 w1)) := by
      obtain ⟨⟨B₀, C, hB₀, hC, hbd⟩, hmeas⟩ := hH
      refine ⟨⟨B₀ * C ^ tickCount Finset.univ w0, C, by positivity, hC, fun w1 =>
        (hbd _).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC (tickCount_mergeW_le _ _ _)) hB₀).trans_eq
          (by rw [pow_add]; ring))⟩, fun n2 e2 => ?_⟩
      let P := Finset.univ.biUnion fun e : E' l => (w0 e).image fun t => (e, t)
      let eP : Fin P.card ≃ {z : E' l × ℝ // z ∈ P} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
      have hw0_eq : clock' (fun i => (eP i).val.1) (fun i => (eP i).val.2) = w0 := by
        funext a'; ext u; simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, hu⟩
          have hp := (eP i).property
          simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hp
          obtain ⟨e', t', ht', hpeq⟩ := hp
          rwa [← (show e' = a' by rw [← hi]; exact congrArg Prod.fst hpeq),
               ← (show t' = u by rw [← hu]; exact congrArg Prod.snd hpeq)]
        · intro hu
          have hp : (a', u) ∈ P := Finset.mem_biUnion.mpr ⟨a', Finset.mem_univ _, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩
          exact ⟨eP.symm ⟨(a', u), hp⟩, by simp, by simp⟩
      have hfeq : (fun t2 => H (mergeW w0 (clock' e2 t2))) =
          fun t2 => H (clock' (Fin.append (fun i => (eP i).val.1) e2) (Fin.append (fun i => (eP i).val.2) t2)) :=
        funext fun t2 => by rw [← hw0_eq, clock'_append]
      rw [hfeq]
      exact (hmeas _ _).comp (continuous_pi fun i => by
        induction i using Fin.addCases with
        | left i0 =>
          have hf : (fun t2 : Fin n2 → ℝ => Fin.append (fun i => (eP i).val.2) t2 (Fin.castAdd n2 i0)) =
              fun _ => (eP i0).val.2 := funext fun t2 => Fin.append_left _ t2 i0
          rw [hf]; exact continuous_const
        | right j0 =>
          have hf : (fun t2 : Fin n2 → ℝ => Fin.append (fun i => (eP i).val.2) t2 (Fin.natAdd P.card j0)) =
              fun t2 => t2 j0 := funext fun t2 => Fin.append_right _ t2 j0
          rw [hf]; exact continuous_apply j0).measurable
    exact poisBd_mul (hmerge_bd hwt) (hmerge_bd hY)
  have hzero (w1 : W' l) (hw1 : ∀ e t, t ∈ w1 e → (0 : ℝ) < t ∧ t < 0 + (D : ℝ) * (1 / (D : ℝ)))
      (hb : ∃ j : Fin D, 2 ≤ tickCount Sloc (fun e => (w1 e).filter fun t =>
        0 + (j.val : ℝ) * (1 / (D : ℝ)) ≤ t ∧ t < 0 + ((j.val + 1 : ℕ) : ℝ) * (1 / (D : ℝ)))) :
      wtA 0 (mergeW w0 w1) * Yfun S D F a x (mergeW w0 w1) = 0 := by
    obtain ⟨j, hj⟩ := hb
    have hbad : BadD S (D := D) x (mergeW w0 w1) := ⟨j, by
      refine hj.trans ((Finset.sum_le_sum fun e _ => Finset.card_le_card fun t ht => ?_).trans
        (Finset.sum_le_sum_of_subset (Finset.image_subset_image (subset_nbhd S))))
      have ht' := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ht'.1,
        by simpa [div_eq_mul_inv] using ht'.2⟩⟩
    dsimp [Yfun]; rw [ite_eq_left hbad, mul_zero, mul_zero]
  have h1 := poisEW_slices_eq_sig Sloc (lo := 0) (step := 1 / (D : ℝ)) (k := D)
    (by positivity) hβ hG_bd hzero
  rw [show 0 + (D : ℝ) * (1 / (D : ℝ)) = 1 by field_simp [hDp.ne']; ring] at h1
  rw [h1]
  refine Finset.sum_eq_zero fun sL _ => ?_
  have hbox_eq : boxK D 0 (1 / (D : ℝ)) = sliceBox D := by
    ext τ; simp [boxK, sliceBox, zero_add, div_eq_mul_inv]
  rw [hbox_eq]
  -- Convert sL to s : Sig S D via bijection eS
  let eS : {e : EI' // e ∈ S} ≃ {e : E' l // e ∈ Sloc} :=
    { toFun := fun e => ⟨shiftE x e.1, Finset.mem_image_of_mem _ e.2⟩
      invFun := fun e' => ⟨(Finset.mem_image.mp e'.2).choose, (Finset.mem_image.mp e'.2).choose_spec.1⟩
      left_inv := fun e => Subtype.ext (shiftE_injOn_nbhd S hl x
        (subset_nbhd S (Finset.mem_image.mp (Finset.mem_image_of_mem (shiftE x) e.2)).choose_spec.1)
        (subset_nbhd S e.2)
        (Finset.mem_image.mp (Finset.mem_image_of_mem (shiftE x) e.2)).choose_spec.2)
      right_inv := fun e' => Subtype.ext (Finset.mem_image.mp e'.2).choose_spec.2 }
  let s : Sig S D := fun j => (sL j).map eS.symm
  have hsL_eq : sL = fun j => (s j).map eS := funext fun j => by simp [s, Option.map_map]
  have hI_zero : ∫ τ in sliceBox D, wtA 0 (mergeW w0 (mkClockK Sloc sL τ)) *
      Yfun S D F a x (mergeW w0 (mkClockK Sloc sL τ)) = 0 := by
    by_cases hbuf : (∀ j : Fin D, tickCount ((nbhd S).image (shiftE x) \ Sloc) (sliceRaw D w0 j) ≤ 1) ∧
        (∀ j ∈ actOf s, tickCount ((nbhd S).image (shiftE x) \ Sloc) (sliceRaw D w0 j) = 0)
    · obtain ⟨hbuf1, hbuf0⟩ := hbuf
      -- Pick midpoint τ0 ∈ sliceBox D avoiding all w0 times (or just any τ0 in sliceBox D!)
      let τ0 : Fin D → ℝ := fun j => ((j.val : ℝ) + 1 / 2) / (D : ℝ)
      -- Better: avoid the finite set of w0 times by taking an a.e. constant value c0
      have hbad_τ : (volume : Measure (Fin D → ℝ))
          {τ : Fin D → ℝ | ∃ j ∈ actOf s, ∃ e u, u ∈ w0 e ∧ τ j = u} = 0 := by
        have h : {τ : Fin D → ℝ | ∃ j ∈ actOf s, ∃ e u, u ∈ w0 e ∧ τ j = u} =
            ⋃ j : Fin D, ⋃ (_ : j ∈ actOf s), ⋃ e : E' l, ⋃ u ∈ w0 e, {τ : Fin D → ℝ | τ j = u} := by
          ext τ; simp
        rw [h]
        exact measure_iUnion_null fun j => measure_iUnion_null fun _ =>
          measure_iUnion_null fun e => measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun u _ =>
            volume_hyperplane_zero j u
      have hne_box : (sliceBox D \ {τ : Fin D → ℝ | ∃ j ∈ actOf s, ∃ e u, u ∈ w0 e ∧ τ j = u}).Nonempty := by
        by_contra he; rw [Set.not_nonempty_iff_eq_empty] at he
        have hsub : sliceBox D ⊆ {τ : Fin D → ℝ | ∃ j ∈ actOf s, ∃ e u, u ∈ w0 e ∧ τ j = u} :=
          Set.diff_eq_empty.mp he
        have h0 : (volume : Measure (Fin D → ℝ)) (sliceBox D) = 0 :=
          measure_mono_null hsub hbad_τ
        rw [volume_sliceBox hD, ENNReal.ofReal_eq_zero] at h0
        linarith [show (0 : ℝ) < (1 / (D : ℝ)) ^ D by positivity]
      obtain ⟨τ0, hτ0_box, hτ0_no⟩ := hne_box
      have hτ0_no' : ∀ j ∈ actOf s, ∀ e u, u ∈ w0 e → τ0 j ≠ u := fun j hj e u hu heq =>
        hτ0_no ⟨j, hj, e, u, hu, heq⟩
      let c0 : ℝ := wtA 0 (mergeW w0 (mkClockK Sloc sL τ0))
      have hI_ae : ∫ τ in sliceBox D, wtA 0 (mergeW w0 (mkClockK Sloc sL τ)) *
            Yfun S D F a x (mergeW w0 (mkClockK Sloc sL τ)) =
          ∫ τ in sliceBox D, (c0 * a) * (F (viewOfSig S D s τ) - condMean S D F s) := by
        refine MeasureTheory.setIntegral_congr_ae (measurableSet_sliceBox D)
          (Filter.eventually_of_mem (compl_mem_ae_iff.mpr hbad_τ) fun τ hτ_no hτ_box => ?_)
        have hτ_no' : ∀ j ∈ actOf s, ∀ e u, u ∈ w0 e → τ j ≠ u := fun j hj e u hu heq =>
          hτ_no ⟨j, hj, e, u, hu, heq⟩
        have hwt_eq : wtA 0 (mergeW w0 (mkClockK Sloc sL τ)) = c0 := by
          have hnt_iff : noEdgeTie (mergeW w0 (mkClockK Sloc sL τ)) ↔ noEdgeTie w0 := by
            constructor
            · intro h e1 e2 u1 hu1 u2 hu2 hu
              exact h e1 e2 u1 (Finset.mem_union_left _ hu1) u2 (Finset.mem_union_left _ hu2) hu
            · intro h e1 e2 u1 hu1 u2 hu2 hu
              rcases Finset.mem_union.mp hu1 with h10 | h11
              · rcases Finset.mem_union.mp hu2 with h20 | h21
                · exact h e1 e2 u1 h10 u2 h20 hu
                · exfalso
                  simp only [mkClockK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h21
                  obtain ⟨j, ⟨a', hsj, _⟩, rfl⟩ := h21
                  have hj : j ∈ actOf s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    rw [hsL_eq] at hsj; cases hs : s j <;> simp [hs] at hsj ⊢⟩
                  exact hτ_no' j hj e1 u1 h10 hu.symm
              · rcases Finset.mem_union.mp hu2 with h20 | h21
                · exfalso
                  simp only [mkClockK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h11
                  obtain ⟨j, ⟨a', hsj, _⟩, rfl⟩ := h11
                  have hj : j ∈ actOf s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    rw [hsL_eq] at hsj; cases hs : s j <;> simp [hs] at hsj ⊢⟩
                  exact hτ_no' j hj e2 u2 h20 hu
                · simp only [mkClockK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h11 h21
                  obtain ⟨j1, ⟨a1, hs1, rfl⟩, hτ1⟩ := h11
                  obtain ⟨j2, ⟨a2, hs2, rfl⟩, hτ2⟩ := h21
                  have hj12 : j1 = j2 := (sliceBox_strictMono hτ_box).injective (hτ1.trans (hu.trans hτ2.symm))
                  subst hj12; rw [hs1] at hs2; cases hs2; rfl
          have hnt_iff0 : noEdgeTie (mergeW w0 (mkClockK Sloc sL τ0)) ↔ noEdgeTie w0 := by
            constructor
            · intro h e1 e2 u1 hu1 u2 hu2 hu
              exact h e1 e2 u1 (Finset.mem_union_left _ hu1) u2 (Finset.mem_union_left _ hu2) hu
            · intro h e1 e2 u1 hu1 u2 hu2 hu
              rcases Finset.mem_union.mp hu1 with h10 | h11
              · rcases Finset.mem_union.mp hu2 with h20 | h21
                · exact h e1 e2 u1 h10 u2 h20 hu
                · exfalso
                  simp only [mkClockK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h21
                  obtain ⟨j, ⟨a', hsj, _⟩, rfl⟩ := h21
                  have hj : j ∈ actOf s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    rw [hsL_eq] at hsj; cases hs : s j <;> simp [hs] at hsj ⊢⟩
                  exact hτ0_no' j hj e1 u1 h10 hu.symm
              · rcases Finset.mem_union.mp hu2 with h20 | h21
                · exfalso
                  simp only [mkClockK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h11
                  obtain ⟨j, ⟨a', hsj, _⟩, rfl⟩ := h11
                  have hj : j ∈ actOf s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    rw [hsL_eq] at hsj; cases hs : s j <;> simp [hs] at hsj ⊢⟩
                  exact hτ0_no' j hj e2 u2 h20 hu
                · simp only [mkClockK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h11 h21
                  obtain ⟨j1, ⟨a1, hs1, rfl⟩, hτ1⟩ := h11
                  obtain ⟨j2, ⟨a2, hs2, rfl⟩, hτ2⟩ := h21
                  have hj12 : j1 = j2 := (sliceBox_strictMono hτ0_box).injective (hτ1.trans (hu.trans hτ2.symm))
                  subst hj12; rw [hs1] at hs2; cases hs2; rfl
          dsimp [c0, wtA]
          by_cases hw0_nt : noEdgeTie w0
          · rw [ite_eq_left (hnt_iff.mpr hw0_nt), ite_eq_left (hnt_iff0.mpr hw0_nt),
              wt'_eq_weight, wt'_eq_weight]
            have hpe := perm'_merge_sig_const hD hl x s w0 hw0_nt (fun _ _ _ => trivial) hw0_supp hbuf0 τ τ0 hτ_box hτ0_box hτ_no' hτ0_no' hw0_op
            change perm' (mergeW w0 (mkClockK Sloc (fun j => (s j).map eS) τ)) =
              perm' (mergeW w0 (mkClockK Sloc (fun j => (s j).map eS) τ0)) at hpe
            rw [← hsL_eq] at hpe; rw [hpe]
          · rw [ite_eq_right (mt hnt_iff.mp hw0_nt), ite_eq_right (mt hnt_iff0.mp hw0_nt)]
        have hnbad : ¬ BadD S (D := D) x (mergeW w0 (mkClockK Sloc sL τ)) := by
          rintro ⟨j, hj⟩
          have hsub_S : Sloc ⊆ (nbhd S).image (shiftE x) := Finset.image_subset_image (subset_nbhd S)
          have hsplit : tickCount ((nbhd S).image (shiftE x)) (sliceRaw D (mergeW w0 (mkClockK Sloc sL τ)) j) =
              tickCount ((nbhd S).image (shiftE x) \ Sloc) (sliceRaw D w0 j) +
              tickCount Sloc (sliceRaw D (mkClockK Sloc sL τ) j) := by
            dsimp [tickCount]
            rw [← Finset.sum_sdiff hsub_S]
            congr 1
            · refine Finset.sum_congr rfl fun e he => by
                have hns : e ∉ Sloc := (Finset.mem_sdiff.mp he).2
                simp [sliceRaw, mergeW, mkClockK_support Sloc sL τ e hns]
            · refine Finset.sum_congr rfl fun e he => by
                simp [sliceRaw, mergeW, hw0_supp e he]
          have htc1 : tickCount Sloc (sliceRaw D (mkClockK Sloc sL τ) j) = if j ∈ actOf s then 1 else 0 := by
            by_cases hj_act : j ∈ actOf s
            · rw [ite_eq_left hj_act]
              have ha' : (s j).isSome = true := (Finset.mem_filter.mp hj_act).2
              cases hsj : s j with
              | none => simp [hsj] at ha'
              | some e0 =>
                dsimp [tickCount]
                rw [Finset.sum_eq_single (shiftE x e0.1)]
                · have hset : sliceRaw D (mkClockK Sloc sL τ) j (shiftE x e0.1) = {τ j} := by
                    ext u; simp only [sliceRaw, mkClockK, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
                      true_and, Finset.mem_singleton]
                    constructor
                    · rintro ⟨⟨j', ⟨a', hs', ha''⟩, rfl⟩, hlo, hhi⟩
                      have hj' : j' = j := by
                        apply Fin.ext; by_contra hne
                        rcases lt_or_gt_of_ne hne with hlt | hgt
                        · have : ((j'.val + 1 : ℕ) : ℝ) / (D : ℝ) ≤ (j.val : ℝ) / (D : ℝ) :=
                            div_le_div_of_nonneg_right (by exact_mod_cast hlt) hDp.le
                          linarith [(hτ_box j' (Set.mem_univ _)).2]
                        · have : ((j.val + 1 : ℕ) : ℝ) / (D : ℝ) ≤ (j'.val : ℝ) / (D : ℝ) :=
                            div_le_div_of_nonneg_right (by exact_mod_cast hgt) hDp.le
                          linarith [(hτ_box j' (Set.mem_univ _)).1]
                      rw [hj']
                    · rintro rfl
                      exact ⟨⟨j, ⟨eS e0, by rw [hsL_eq]; simp [hsj], rfl⟩, rfl⟩,
                        (hτ_box j (Set.mem_univ _)).1.le, (hτ_box j (Set.mem_univ _)).2⟩
                  rw [hset, Finset.card_singleton]
                · intro e _ hne
                  have hset : sliceRaw D (mkClockK Sloc sL τ) j e = ∅ := by
                    ext u; simp only [sliceRaw, mkClockK, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
                      true_and, Finset.notMem_empty, iff_false]
                    rintro ⟨⟨j', ⟨a', hs', ha''⟩, hτeq⟩, hlo, hhi⟩
                    subst hτeq
                    have hj' : j' = j := by
                      apply Fin.ext; by_contra hne'
                      rcases lt_or_gt_of_ne hne' with hlt | hgt
                      · have : ((j'.val + 1 : ℕ) : ℝ) / (D : ℝ) ≤ (j.val : ℝ) / (D : ℝ) :=
                          div_le_div_of_nonneg_right (by exact_mod_cast hlt) hDp.le
                        linarith [(hτ_box j' (Set.mem_univ _)).2]
                      · have : ((j.val + 1 : ℕ) : ℝ) / (D : ℝ) ≤ (j'.val : ℝ) / (D : ℝ) :=
                          div_le_div_of_nonneg_right (by exact_mod_cast hgt) hDp.le
                        linarith [(hτ_box j' (Set.mem_univ _)).1]
                    subst hj'; rw [hsL_eq] at hs'; simp only [hsj, Option.map_some, Option.some.injEq] at hs'
                    subst hs'; exact hne ha''.symm
                  rw [hset, Finset.card_empty]
                · intro h; exact absurd (Finset.mem_image_of_mem _ e0.2) h
            · rw [ite_eq_right hj_act]
              have hsj : s j = none := by
                cases h : s j with
                | none => rfl
                | some e0 => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h]⟩) hj_act
              refine Finset.sum_eq_zero fun e _ => ?_
              have hset : sliceRaw D (mkClockK Sloc sL τ) j e = ∅ := by
                ext u; simp only [sliceRaw, mkClockK, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
                  true_and, Finset.notMem_empty, iff_false]
                rintro ⟨⟨j', ⟨a', hs', _⟩, hτeq⟩, hlo, hhi⟩
                subst hτeq
                have hj' : j' = j := by
                  apply Fin.ext; by_contra hne'
                  rcases lt_or_gt_of_ne hne' with hlt | hgt
                  · have : ((j'.val + 1 : ℕ) : ℝ) / (D : ℝ) ≤ (j.val : ℝ) / (D : ℝ) :=
                      div_le_div_of_nonneg_right (by exact_mod_cast hlt) hDp.le
                    linarith [(hτ_box j' (Set.mem_univ _)).2]
                  · have : ((j.val + 1 : ℕ) : ℝ) / (D : ℝ) ≤ (j'.val : ℝ) / (D : ℝ) :=
                      div_le_div_of_nonneg_right (by exact_mod_cast hgt) hDp.le
                    linarith [(hτ_box j' (Set.mem_univ _)).1]
                subst hj'; rw [hsL_eq] at hs'; simp [hsj] at hs'
              rw [hset, Finset.card_empty]
          rw [hsplit, htc1] at hj
          by_cases hj_act : j ∈ actOf s
          · rw [ite_eq_left hj_act, hbuf0 j hj_act] at hj; omega
          · rw [ite_eq_right hj_act] at hj; have := hbuf1 j; omega
        have hview : view' S x (mergeW w0 (mkClockK Sloc sL τ)) = viewOfSig S D s τ := by
          funext e; dsimp [view', mergeW, viewOfSig]
          rw [ite_eq_left hτ_box, hw0_supp (shiftE x e.1) (Finset.mem_image_of_mem _ e.2), Finset.empty_union]
          ext u; simp only [mkClockK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, ⟨a', hs', ha'⟩, rfl⟩
            rw [hsL_eq] at hs'
            cases hsj : s j with
            | none => simp [hsj] at hs'
            | some e0 =>
              simp only [hsj, Option.map_some, Option.some.injEq] at hs'
              subst hs'
              have heeq : e0 = e := Subtype.ext (shiftE_injOn_nbhd S hl x
                (subset_nbhd S e0.2) (subset_nbhd S e.2) ha')
              subst heeq; exact ⟨j, hsj, rfl⟩
          · rintro ⟨j, hsj, rfl⟩
            exact ⟨j, ⟨eS e, by rw [hsL_eq]; simp [hsj], rfl⟩, rfl⟩
        have hpat : patMatch S D s x (mergeW w0 (mkClockK Sloc sL τ)) := by
          constructor
          · intro j e he hm
            rw [mem_sliceW_iff_nonempty] at hm
            obtain ⟨u, hu⟩ := hm
            have heS : e ∈ S := by
              dsimp [sliceEdgeSet] at he; cases hsj : s j with
              | none => rwa [hsj] at he
              | some e0 => rw [hsj] at he; exact (Finset.mem_erase.mp he).2
            simp only [sliceRaw, mergeW, hw0_supp _ (Finset.mem_image_of_mem _ heS), Finset.empty_union,
              mkClockK, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hu
            obtain ⟨⟨j', ⟨a', hs', ha'⟩, rfl⟩, hlo, hhi⟩ := hu
            have hj' : j' = j := by
              apply Fin.ext; by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have : ((j'.val + 1 : ℕ) : ℝ) / (D : ℝ) ≤ (j.val : ℝ) / (D : ℝ) :=
                  div_le_div_of_nonneg_right (by exact_mod_cast hlt) hDp.le
                linarith [(hτ_box j' (Set.mem_univ _)).2]
              · have : ((j.val + 1 : ℕ) : ℝ) / (D : ℝ) ≤ (j'.val : ℝ) / (D : ℝ) :=
                  div_le_div_of_nonneg_right (by exact_mod_cast hgt) hDp.le
                linarith [(hτ_box j' (Set.mem_univ _)).1]
            subst hj'; rw [hsL_eq] at hs'
            cases hsj : s j' with
            | none => simp [hsj] at hs'
            | some e0 =>
              simp only [hsj, Option.map_some, Option.some.injEq] at hs'
              have ha1 : shiftE x e0.1 = shiftE x e := by rw [← hs'] at ha'; exact ha'
              have heeq : e0.1 = e := shiftE_injOn_nbhd S hl x (subset_nbhd S e0.2) (subset_nbhd S heS) ha1
              dsimp [sliceEdgeSet] at he; rw [hsj] at he; exact (Finset.mem_erase.mp he).1 heeq.symm
          · intro j e0 hsj
            rw [mem_sliceW_iff_nonempty]
            refine ⟨τ j, Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ?_,
              (hτ_box j (Set.mem_univ _)).1.le, (hτ_box j (Set.mem_univ _)).2⟩⟩
            simp only [mkClockK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨j, ⟨eS e0, by rw [hsL_eq]; simp [hsj], rfl⟩, rfl⟩
        have hsum_sig : ∑ s' : Sig S D, condMean S D F s' * missSig S D s' x (mergeW w0 (mkClockK Sloc sL τ)) =
            condMean S D F s := by
          rw [Finset.sum_eq_single s]
          · dsimp [missSig]; rw [ite_eq_left hpat, mul_one]
          · intro s' _ hne; dsimp [missSig]; rw [ite_eq_right (fun hp => hne (patMatch_unique S D hp hpat)), mul_zero]
          · intro h; exact absurd (Finset.mem_univ s) h
        dsimp [Yfun]; rw [hwt_eq, ite_eq_right hnbad, hview, hsum_sig]; ring
      rw [hI_ae, MeasureTheory.integral_const_mul, integral_sub_condMean_eq_zero hD hFm hF s, mul_zero]
    · have hI_ae : ∫ τ in sliceBox D, wtA 0 (mergeW w0 (mkClockK Sloc sL τ)) *
              Yfun S D F a x (mergeW w0 (mkClockK Sloc sL τ)) =
            ∫ _ in sliceBox D, (0 : ℝ) := by
          refine MeasureTheory.setIntegral_congr_fun (measurableSet_sliceBox D) fun τ hτ_box => ?_
          have hbad : BadD S (D := D) x (mergeW w0 (mkClockK Sloc sL τ)) := by
            push Not at hbuf
            by_cases h1 : ∀ j : Fin D, tickCount ((nbhd S).image (shiftE x) \ Sloc) (sliceRaw D w0 j) ≤ 1
            · obtain ⟨j0, hj0_act, hj0_ne⟩ := hbuf h1
              refine ⟨j0, ?_⟩
              have ha' : (s j0).isSome = true := (Finset.mem_filter.mp hj0_act).2
              cases hsj : s j0 with
              | none => simp [hsj] at ha'
              | some e0 =>
                have hsub_S : Sloc ⊆ (nbhd S).image (shiftE x) := Finset.image_subset_image (subset_nbhd S)
                have hsplit : tickCount ((nbhd S).image (shiftE x)) (sliceRaw D (mergeW w0 (mkClockK Sloc sL τ)) j0) =
                    tickCount ((nbhd S).image (shiftE x) \ Sloc) (sliceRaw D w0 j0) +
                    tickCount Sloc (sliceRaw D (mkClockK Sloc sL τ) j0) := by
                  dsimp [tickCount]; rw [← Finset.sum_sdiff hsub_S]; congr 1
                  · exact Finset.sum_congr rfl fun e he => by
                      simp [sliceRaw, mergeW, mkClockK_support Sloc sL τ e (Finset.mem_sdiff.mp he).2]
                  · exact Finset.sum_congr rfl fun e he => by simp [sliceRaw, mergeW, hw0_supp e he]
                rw [hsplit]
                have hge1 : 1 ≤ tickCount Sloc (sliceRaw D (mkClockK Sloc sL τ) j0) := by
                  dsimp [tickCount]
                  refine Finset.single_le_sum (f := fun e => (sliceRaw D (mkClockK Sloc sL τ) j0 e).card)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_image_of_mem _ e0.2) |> fun h => (Finset.card_pos.mpr ⟨τ j0, ?_⟩).trans_le h
                  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    ⟨eS e0, by rw [hsL_eq]; simp [hsj], rfl⟩⟩, rfl⟩,
                    (hτ_box j0 (Set.mem_univ _)).1.le, (hτ_box j0 (Set.mem_univ _)).2⟩
                omega
            · push Not at h1; obtain ⟨j0, hj0⟩ := h1
              refine ⟨j0, ?_⟩
              have hsub_S : Sloc ⊆ (nbhd S).image (shiftE x) := Finset.image_subset_image (subset_nbhd S)
              have hle : tickCount ((nbhd S).image (shiftE x) \ Sloc) (sliceRaw D w0 j0) ≤
                  tickCount ((nbhd S).image (shiftE x)) (sliceRaw D (mergeW w0 (mkClockK Sloc sL τ)) j0) := by
                dsimp [tickCount]; rw [← Finset.sum_sdiff hsub_S]
                refine le_trans (Finset.sum_le_sum fun e he => ?_) (Nat.le_add_right _ _)
                simp [sliceRaw, mergeW, mkClockK_support Sloc sL τ e (Finset.mem_sdiff.mp he).2]
              omega
          dsimp [Yfun]; rw [ite_eq_left hbad, mul_zero, mul_zero]
      rw [hI_ae, MeasureTheory.integral_zero]
  rw [hI_zero, mul_zero]

-- ============================================================================
-- Section 5: Color-class Hoeffding tail, single-site bad bound, and bias
-- ============================================================================

private lemma ae_open_slices {D n : ℕ} (hD : 0 < D) :
    ∀ᵐ t ∂(volume : Measure (Fin n → ℝ)),
      (∀ i, (0 : ℝ) ≤ t i ∧ t i ≤ 1) →
      ∀ i : Fin n, ∃ j : Fin D, (j.val : ℝ) / (D : ℝ) < t i ∧ t i < ((j.val + 1 : ℕ) : ℝ) / (D : ℝ) := by
  have hDp : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hnull : (volume : Measure (Fin n → ℝ))
      (⋃ k : Fin (D + 1), ⋃ i : Fin n, {t : Fin n → ℝ | t i = (k.val : ℝ) / (D : ℝ)}) = 0 :=
    measure_iUnion_null fun k => measure_iUnion_null fun i => volume_hyperplane_zero i _
  refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr hnull) fun t ht hmem i => ?_
  have hne (k : ℕ) (hk : k ≤ D) : t i ≠ (k : ℝ) / (D : ℝ) := fun he =>
    ht (Set.mem_iUnion.mpr ⟨⟨k, Nat.lt_succ_of_le hk⟩, Set.mem_iUnion.mpr ⟨i, he⟩⟩)
  have ht0 : 0 < t i := lt_of_le_of_ne (hmem i).1 (by simpa using (hne 0 (Nat.zero_le D)).symm)
  have ht1 : t i < 1 := lt_of_le_of_ne (hmem i).2 (by simpa [hDp.ne'] using hne D le_rfl)
  let m : ℕ := ⌊t i * (D : ℝ)⌋₊
  have hm_nn : 0 ≤ t i * (D : ℝ) := by positivity
  have hm_lt : m < D := (Nat.floor_lt hm_nn).mpr (by nlinarith)
  refine ⟨⟨m, hm_lt⟩, ?_, ?_⟩
  · have hle : (m : ℝ) / (D : ℝ) ≤ t i := (div_le_iff₀ hDp).mpr (Nat.floor_le hm_nn)
    exact lt_of_le_of_ne hle (hne m hm_lt.le).symm
  · rw [lt_div_iff₀ hDp]; exact_mod_cast Nat.lt_floor_add_one (t i * (D : ℝ))

lemma poisEW_add {l : ℕ} (A : Finset (E' l)) {lo hi a : ℝ} (hlo : lo ≤ hi)
    {G1 G2 : W' l → ℝ} (h1 : PoisBd G1) (h2 : PoisBd G2) :
    poisEW A lo hi a (fun w => G1 w + G2 w) = poisEW A lo hi a G1 + poisEW A lo hi a G2 := by
  dsimp [poisEW]
  rw [← (poisEW_summable hlo h1).tsum_add (poisEW_summable hlo h2)]
  refine tsum_congr fun n => ?_
  rw [← mul_add]; congr 1; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs
  · exact MeasureTheory.integral_add (integrable_pois_term (A := A) hlo h1) (integrable_pois_term (A := A) hlo h2)
  · simp

lemma poisBd_add {l : ℕ} {G1 G2 : W' l → ℝ} (h1 : PoisBd G1) (h2 : PoisBd G2) :
    PoisBd (fun w => G1 w + G2 w) := by
  obtain ⟨⟨B1, C1, hB1, hC1, hb1⟩, hm1⟩ := h1
  obtain ⟨⟨B2, C2, hB2, hC2, hb2⟩, hm2⟩ := h2
  refine ⟨⟨B1 + B2, max C1 C2, by linarith, le_max_of_le_left hC1, fun w => by
    calc |G1 w + G2 w| ≤ |G1 w| + |G2 w| := abs_add_le _ _
      _ ≤ B1 * C1 ^ tickCount Finset.univ w + B2 * C2 ^ tickCount Finset.univ w := add_le_add (hb1 w) (hb2 w)
      _ ≤ (B1 + B2) * (max C1 C2) ^ tickCount Finset.univ w := by
          rw [add_mul]; exact add_le_add
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (le_max_left _ _) _) hB1)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (le_max_right _ _) _) hB2)⟩,
    fun n e => (hm1 n e).add (hm2 n e)⟩

lemma poisBd_const_mul {l : ℕ} (c : ℝ) {G : W' l → ℝ} (hG : PoisBd G) :
    PoisBd (fun w => c * G w) := by
  obtain ⟨⟨B₀, C, hB₀, hC, hbd⟩, hm⟩ := hG
  exact ⟨⟨|c| * B₀, C, by positivity, hC, fun w => by
    rw [abs_mul]; calc |c| * |G w| ≤ |c| * (B₀ * C ^ tickCount Finset.univ w) :=
      mul_le_mul_of_nonneg_left (hbd w) (abs_nonneg _)
      _ = |c| * B₀ * C ^ tickCount Finset.univ w := by ring⟩,
    fun n e => measurable_const.mul (hm n e)⟩

lemma poisBd_finset_prod {ι : Type*} {l : ℕ} (s : Finset ι) (f : ι → W' l → ℝ)
    (hf : ∀ i ∈ s, PoisBd (f i)) : PoisBd (fun w => ∏ i ∈ s, f i w) := by
  induction s using Finset.induction with
  | empty => exact poisBd_of_bdd 1 zero_le_one (fun _ => by simp) (fun _ _ => measurable_const)
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact poisBd_mul (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma poisEW_eq_zero_of_ae_zero {l : ℕ} {A B : Finset (E' l)} (hAB : Disjoint A B)
    {D : ℕ} (hD : 0 < D) {β : ℝ} (hβ : 0 ≤ β) {H K : W' l → ℝ} (hH : PoisBd H) (hK : PoisBd K)
    (hK_ind : ∀ w0 w1, (∀ e', e' ∉ A → w0 e' = ∅) → (∀ e', e' ∉ B → w1 e' = ∅) →
      K (mergeW w0 w1) = K w0)
    (hinner : ∀ w0, (∀ e', e' ∈ B → w0 e' = ∅) →
      (∀ e' u, u ∈ w0 e' → ∃ j : Fin D, (j.val : ℝ) / (D : ℝ) < u ∧ u < ((j.val + 1 : ℕ) : ℝ) / (D : ℝ)) →
      poisEW B 0 1 β (fun w1 => H (mergeW w0 w1)) = 0) :
    poisEW (A ∪ B) 0 1 β (fun w => H w * K w) = 0 := by
  rw [poisEW_union_edge hAB zero_le_one hβ (poisBd_mul hH hK)]
  have h0_bd : PoisBd (fun _ : W' l => (0 : ℝ)) :=
    poisBd_of_bdd 0 le_rfl (fun _ => by simp) (fun _ _ => measurable_const)
  have h1_bd := poisEW_inner_bd B (a := β) zero_le_one (poisBd_mul hH hK)
  have hzero_ae : ∀ (n : ℕ) (e : Fin n → E' l), (∀ i, e i ∈ A) →
      ∀ᵐ t ∂(volume : Measure (Fin n → ℝ)), (∀ i, (0 : ℝ) ≤ t i ∧ t i ≤ 1) →
        Function.Injective t →
        poisEW B 0 1 β (fun w1 => H (mergeW (clock' e t) w1) * K (mergeW (clock' e t) w1)) = 0 := by
    intro n e he
    filter_upwards [ae_open_slices (n := n) hD] with t ht hmem _
    have hsup : ∀ e', e' ∈ B → clock' e t e' = ∅ := fun e' he' =>
      clock'_support he t e' (fun h => Finset.disjoint_left.mp hAB h he')
    have hop : ∀ e' u, u ∈ clock' e t e' → ∃ j : Fin D, (j.val : ℝ) / (D : ℝ) < u ∧ u < ((j.val + 1 : ℕ) : ℝ) / (D : ℝ) := by
      intro e' u hu; simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨i, _, rfl⟩ := hu; exact ht hmem i
    rw [poisEW_congr_supp fun w1 hw1 => by
      rw [hK_ind (clock' e t) w1 (clock'_support he t) hw1, mul_comm]]
    rw [poisEW_mul_const, hinner (clock' e t) hsup hop, mul_zero]
  have hle1 := poisEW_le_of_ae (A := A) zero_le_one hβ h1_bd h0_bd
    (fun n e he => by filter_upwards [hzero_ae n e he] with t ht hm hi; exact (ht hm hi).le)
  have hle2 := poisEW_le_of_ae (A := A) zero_le_one hβ h0_bd h1_bd
    (fun n e he => by filter_upwards [hzero_ae n e he] with t ht hm hi; exact (ht hm hi).symm.le)
  have hz : poisEW A 0 1 β (fun _ => (0 : ℝ)) = 0 := by simp [poisEW]
  linarith

lemma poisEW_merge_Y_zero (S : Finset EI') {D : ℕ} (hD : 0 < D)
    {l : ℕ} (hl : 2 * radOf S < l + 3) {F : ViewC S → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hFm : Measurable[msViewC S] F) (hF : ∀ z, |F z| ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {a : ℝ} (ha : |a| ≤ 1) (x : X' l)
    {K : W' l → ℝ} (hK : PoisBd K)
    (hK_indep : ∀ w, K w = K (restrictW (Finset.univ \ S.image (shiftE x)) w)) :
    raw' l β 0 (fun w => Yfun S D F a x w * K w) = 0 := by
  let Sloc : Finset (E' l) := S.image (shiftE x)
  have hdisj : Disjoint (Finset.univ \ Sloc) Sloc := Finset.sdiff_disjoint
  have hunion : (Finset.univ \ Sloc) ∪ Sloc = (Finset.univ : Finset (E' l)) :=
    Finset.sdiff_union_of_subset (Finset.subset_univ Sloc)
  rw [raw'_eq_poisEW_wtA]
  rw [show (fun w => wtA 0 w * (Yfun S D F a x w * K w)) =
      fun w => (wtA 0 w * Yfun S D F a x w) * K w from funext fun w => by ring, ← hunion]
  exact poisEW_eq_zero_of_ae_zero hdisj hD hβ (poisBd_mul (poisBd_wtA 0) (poisBd_Yfun S hD hM hFm hF ha x)) hK
    (fun w0 w1 h0 h1 => by
      rw [hK_indep (mergeW w0 w1), restrictW_mergeW_disjoint hdisj h0 h1])
    (fun w0 h0 hop => condMean_zero_inner S hD hl hM hFm hF β hβ a ha x w0 h0 hop)

theorem hoeffding_color_tail (S : Finset EI') {D : ℕ} (hD : 0 < D)
    {l : ℕ} (hl : 2 * radOf S + 2 ≤ l + 3)
    (T : Finset (X' l))
    (hdisj : (T : Set (X' l)).PairwiseDisjoint fun x => (nbhd S).image (shiftE x))
    {F : X' l → ViewC S → ℝ} {M β ε V : ℝ}
    (hM : 0 < M) (hβ : 0 < β) (hε : 0 < ε) (hTV : (T.card : ℝ) ≤ V)
    (hFm : ∀ x, Measurable[msViewC S] (F x)) (hFb : ∀ x z, |F x z| ≤ M)
    (a : X' l → ℝ) (ha : ∀ x, |a x| ≤ 1) :
    av' l β 0 (fun w =>
      if ε * V < |∑ x ∈ T, Yfun S D (F x) (a x) x w| then 1 else 0) ≤
      2 * Real.exp (-min (ε ^ 2 / (16 * M ^ 2)) (ε / (4 * M)) * V) := by
  have hl' : 2 * radOf S < l + 3 := by omega
  let lam : ℝ := min (1 / (2 * M)) (ε / (8 * M ^ 2))
  have hlam_pos : 0 < lam := lt_min (by positivity) (by positivity)
  have hlam_bd : lam * (2 * M) ≤ 1 := by
    calc lam * (2 * M) ≤ (1 / (2 * M)) * (2 * M) := mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
      _ = 1 := by field_simp [hM.ne']
  have hZ_pos : 0 < raw' l β 0 (fun _ => 1) := by
    rw [raw'_eq_poisEW_wtA]
    have h0 := poisEW_zero_term_le (l := l) (A := Finset.univ) (lo := 0) (hi := 1) (a := β)
      zero_le_one hβ.le (G := fun w => wtA 0 w * 1)
      (poisBd_mul (poisBd_wtA 0) (poisBd_of_bdd 1 zero_le_one (fun _ => by norm_num) (fun _ _ => measurable_const)))
      (fun w => mul_nonneg (wtA_pos 0 w).le zero_le_one)
    have hp := wtA_pos (l := l) 0 (fun _ => ∅)
    change wtA 0 (fun _ => ∅) * 1 ≤ _ at h0
    linarith
  have hmgf (b : X' l → ℝ) (hb : ∀ x, |b x| ≤ 1) :
      raw' l β 0 (fun w => Real.exp (lam * ∑ x ∈ T, Yfun S D (F x) (b x) x w)) ≤
        Real.exp (4 * M ^ 2 * lam ^ 2 * (T.card : ℝ)) * raw' l β 0 (fun _ => 1) := by
    have hH_bd (x : X' l) : PoisBd (fun w => Real.exp (lam * Yfun S D (F x) (b x) x w)) := by
      obtain ⟨_, hm⟩ := poisBd_Yfun S hD hM.le (hFm x) (hFb x) (hb x) x
      exact ⟨⟨Real.exp 1, 1, by positivity, le_rfl, fun w => by
        rw [one_pow, mul_one, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr ?_
        have hY := abs_Yfun_le hD hM.le (hFm x) (hFb x) (hb x) x w
        calc lam * Yfun S D (F x) (b x) x w ≤ |lam * Yfun S D (F x) (b x) x w| := le_abs_self _
          _ = lam * |Yfun S D (F x) (b x) x w| := by rw [abs_mul, abs_of_pos hlam_pos]
          _ ≤ lam * (2 * M) := mul_le_mul_of_nonneg_left hY hlam_pos.le
          _ ≤ 1 := hlam_bd⟩,
        fun n e => Real.continuous_exp.measurable.comp (measurable_const.mul (hm n e))⟩
    have hind : ∀ U : Finset (X' l), U ⊆ T →
        raw' l β 0 (fun w => ∏ x ∈ U, Real.exp (lam * Yfun S D (F x) (b x) x w)) ≤
          Real.exp (4 * M ^ 2 * lam ^ 2 * (U.card : ℝ)) * raw' l β 0 (fun _ => 1) := by
      intro U; induction U using Finset.induction with
      | empty => intro _; simp
      | insert x0 U hx0 ih =>
        intro hsub
        have hx0T : x0 ∈ T := hsub (Finset.mem_insert_self x0 U)
        have hUT : U ⊆ T := (Finset.subset_insert x0 U).trans hsub
        let K (w : W' l) : ℝ := ∏ x ∈ U, Real.exp (lam * Yfun S D (F x) (b x) x w)
        have hK_bd : PoisBd K := poisBd_finset_prod U _ fun x _ => hH_bd x
        have hK_nn (w : W' l) : 0 ≤ K w := Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
        have hK_indep (w : W' l) : K w = K (restrictW (Finset.univ \ S.image (shiftE x0)) w) := by
          refine Finset.prod_congr rfl fun x hx => congrArg (fun y => Real.exp (lam * y)) ?_
          rw [Yfun_restrictW_bloc S D (F x) (b x) x w,
              Yfun_restrictW_bloc S D (F x) (b x) x (restrictW (Finset.univ \ S.image (shiftE x0)) w)]
          refine congrArg (Yfun S D (F x) (b x) x) (funext fun e => ?_)
          dsimp [restrictW]
          by_cases he : e ∈ (nbhd S).image (shiftE x)
          · have hnotS : e ∉ S.image (shiftE x0) := fun hs =>
              Finset.disjoint_left.mp (hdisj hx0T (hUT hx) (fun heq => hx0 (heq ▸ hx)))
                (Finset.image_subset_image (subset_nbhd S) hs) he
            simp [he, hnotS]
          · simp [he]
        have hpt (w : W' l) : Real.exp (lam * Yfun S D (F x0) (b x0) x0 w) * K w ≤
            (1 + 4 * M ^ 2 * lam ^ 2) * K w + lam * (Yfun S D (F x0) (b x0) x0 w * K w) := by
          have habs : |lam * Yfun S D (F x0) (b x0) x0 w| ≤ 1 := by
            rw [abs_mul, abs_of_pos hlam_pos]
            exact (mul_le_mul_of_nonneg_left (abs_Yfun_le hD hM.le (hFm x0) (hFb x0) (hb x0) x0 w) hlam_pos.le).trans hlam_bd
          have hsq : (lam * Yfun S D (F x0) (b x0) x0 w) ^ 2 ≤ 4 * M ^ 2 * lam ^ 2 := by
            have := abs_Yfun_le hD hM.le (hFm x0) (hFb x0) (hb x0) x0 w
            have h2 : (Yfun S D (F x0) (b x0) x0 w) ^ 2 ≤ (2 * M) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
            calc (lam * Yfun S D (F x0) (b x0) x0 w) ^ 2 = lam ^ 2 * (Yfun S D (F x0) (b x0) x0 w) ^ 2 := by ring
              _ ≤ lam ^ 2 * (2 * M) ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
              _ = 4 * M ^ 2 * lam ^ 2 := by ring
          have hexp : Real.exp (lam * Yfun S D (F x0) (b x0) x0 w) ≤
              (1 + 4 * M ^ 2 * lam ^ 2) + lam * Yfun S D (F x0) (b x0) x0 w := by
            linarith [exp_le_one_add_add_sq habs]
          have := mul_le_mul_of_nonneg_right hexp (hK_nn w)
          linarith
        have hY_bd := poisBd_Yfun S hD hM.le (hFm x0) (hFb x0) (hb x0) x0
        have hmono : raw' l β 0 (fun w => Real.exp (lam * Yfun S D (F x0) (b x0) x0 w) * K w) ≤
            (1 + 4 * M ^ 2 * lam ^ 2) * raw' l β 0 K +
            lam * raw' l β 0 (fun w => Yfun S D (F x0) (b x0) x0 w * K w) := by
          rw [raw'_eq_poisEW_wtA, raw'_eq_poisEW_wtA, raw'_eq_poisEW_wtA]
          have h1 := poisEW_mono (A := Finset.univ) zero_le_one hβ.le
            (poisBd_mul (poisBd_wtA 0) (poisBd_mul (hH_bd x0) hK_bd))
            (poisBd_mul (poisBd_wtA 0) (poisBd_add (poisBd_const_mul (1 + 4 * M ^ 2 * lam ^ 2) hK_bd)
              (poisBd_const_mul lam (poisBd_mul hY_bd hK_bd))))
            (fun w => mul_le_mul_of_nonneg_left (hpt w) (wtA_pos 0 w).le)
          have hlin : poisEW Finset.univ 0 1 β (fun w => wtA 0 w *
                ((1 + 4 * M ^ 2 * lam ^ 2) * K w + lam * (Yfun S D (F x0) (b x0) x0 w * K w))) =
              (1 + 4 * M ^ 2 * lam ^ 2) * poisEW Finset.univ 0 1 β (fun w => wtA 0 w * K w) +
              lam * poisEW Finset.univ 0 1 β (fun w => wtA 0 w * (Yfun S D (F x0) (b x0) x0 w * K w)) := by
            rw [show (fun w => wtA 0 w * ((1 + 4 * M ^ 2 * lam ^ 2) * K w + lam * (Yfun S D (F x0) (b x0) x0 w * K w))) =
                fun w => (1 + 4 * M ^ 2 * lam ^ 2) * (wtA 0 w * K w) +
                  lam * (wtA 0 w * (Yfun S D (F x0) (b x0) x0 w * K w)) from funext fun w => by ring]
            rw [poisEW_add Finset.univ zero_le_one
                  (poisBd_const_mul _ (poisBd_mul (poisBd_wtA 0) hK_bd))
                  (poisBd_const_mul _ (poisBd_mul (poisBd_wtA 0) (poisBd_mul hY_bd hK_bd))),
                poisEW_mul_const, poisEW_mul_const]
          linarith
        have hz : raw' l β 0 (fun w => Yfun S D (F x0) (b x0) x0 w * K w) = 0 :=
          poisEW_merge_Y_zero S hD hl' hM.le (hFm x0) (hFb x0) hβ.le (hb x0) x0 hK_bd hK_indep
        rw [hz, mul_zero, add_zero] at hmono
        simp_rw [Finset.prod_insert hx0]
        calc raw' l β 0 (fun w => Real.exp (lam * Yfun S D (F x0) (b x0) x0 w) * K w)
            ≤ (1 + 4 * M ^ 2 * lam ^ 2) * raw' l β 0 K := hmono
          _ ≤ Real.exp (4 * M ^ 2 * lam ^ 2) * (Real.exp (4 * M ^ 2 * lam ^ 2 * (U.card : ℝ)) * raw' l β 0 (fun _ => 1)) :=
              mul_le_mul (by linarith [Real.add_one_le_exp (4 * M ^ 2 * lam ^ 2)]) (ih hUT)
                (raw'_nonneg hβ.le 0 hK_nn) (Real.exp_pos _).le
          _ = Real.exp (4 * M ^ 2 * lam ^ 2 * ((insert x0 U).card : ℝ)) * raw' l β 0 (fun _ => 1) := by
              rw [Finset.card_insert_of_notMem hx0, Nat.cast_add, Nat.cast_one, ← mul_assoc, ← Real.exp_add]
              congr 2; ring
    have heq : (fun w => Real.exp (lam * ∑ x ∈ T, Yfun S D (F x) (b x) x w)) =
        fun w => ∏ x ∈ T, Real.exp (lam * Yfun S D (F x) (b x) x w) := by
      funext w; rw [Finset.mul_sum, Real.exp_sum]
    rw [heq]; exact hind T Finset.Subset.rfl
  have hexp_le : -lam * (ε * V) + 4 * M ^ 2 * lam ^ 2 * V ≤
      -min (ε ^ 2 / (16 * M ^ 2)) (ε / (4 * M)) * V := by
    have hV_nn : 0 ≤ V := le_trans (Nat.cast_nonneg _) hTV
    have hc : -lam * ε + 4 * M ^ 2 * lam ^ 2 ≤ -min (ε ^ 2 / (16 * M ^ 2)) (ε / (4 * M)) := by
      by_cases hcmp : ε / (8 * M ^ 2) ≤ 1 / (2 * M)
      · have hle_lam : lam = ε / (8 * M ^ 2) := min_eq_right hcmp
        have hval : -lam * ε + 4 * M ^ 2 * lam ^ 2 = -(ε ^ 2 / (16 * M ^ 2)) := by
          rw [hle_lam]; field_simp [hM.ne']; ring
        rw [hval]; linarith [min_le_left (ε ^ 2 / (16 * M ^ 2)) (ε / (4 * M))]
      · push Not at hcmp
        have hle_lam : lam = 1 / (2 * M) := min_eq_left hcmp.le
        have h2M : 2 * M ≤ ε / 2 := by
          have := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * M) (by positivity : (0 : ℝ) < 8 * M ^ 2)).mp hcmp
          nlinarith
        have hval : -lam * ε + 4 * M ^ 2 * lam ^ 2 ≤ -(ε / (4 * M)) := by
          rw [hle_lam]
          have : -(1 / (2 * M)) * ε + 4 * M ^ 2 * (1 / (2 * M)) ^ 2 = (2 * M - ε) / (2 * M) := by
            field_simp [hM.ne']; ring
          rw [this]
          have : (2 * M - ε) / (2 * M) ≤ (-(ε / 2)) / (2 * M) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          exact this.trans_eq (by field_simp [hM.ne']; ring)
        linarith [min_le_right (ε ^ 2 / (16 * M ^ 2)) (ε / (4 * M))]
    have := mul_le_mul_of_nonneg_right hc hV_nn
    linarith
  have hone_side (b : X' l → ℝ) (hb : ∀ x, |b x| ≤ 1) :
      av' l β 0 (fun w => if ε * V < ∑ x ∈ T, Yfun S D (F x) (b x) x w then 1 else 0) ≤
        Real.exp (-min (ε ^ 2 / (16 * M ^ 2)) (ε / (4 * M)) * V) := by
    have hsum_bd : PoisBd (fun w => ∑ x ∈ T, Yfun S D (F x) (b x) x w) := by
      refine poisBd_of_bdd (T.card * (2 * M)) (by positivity) (fun w =>
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ =>
          abs_Yfun_le hD hM.le (hFm x) (hFb x) (hb x) x w).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])))
        (fun n e => Finset.measurable_sum T fun x _ => (poisBd_Yfun S hD hM.le (hFm x) (hFb x) (hb x) x).2 n e)
    have hind_bd : PoisBd (fun w => if ε * V < ∑ x ∈ T, Yfun S D (F x) (b x) x w then (1 : ℝ) else 0) :=
      poisBd_of_bdd 1 zero_le_one (fun w => by split_ifs <;> norm_num) fun n e =>
        Measurable.ite (measurableSet_lt measurable_const (hsum_bd.2 n e)) measurable_const measurable_const
    have hexp_bd : PoisBd (fun w => Real.exp (lam * ∑ x ∈ T, Yfun S D (F x) (b x) x w)) := by
      have : (fun w => Real.exp (lam * ∑ x ∈ T, Yfun S D (F x) (b x) x w)) =
          fun w => ∏ x ∈ T, Real.exp (lam * Yfun S D (F x) (b x) x w) := by
        funext w; rw [Finset.mul_sum, Real.exp_sum]
      rw [this]
      refine poisBd_finset_prod T _ fun x _ => ?_
      obtain ⟨_, hm⟩ := poisBd_Yfun S hD hM.le (hFm x) (hFb x) (hb x) x
      exact ⟨⟨Real.exp 1, 1, by positivity, le_rfl, fun w => by
        rw [one_pow, mul_one, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (by
          calc lam * Yfun S D (F x) (b x) x w ≤ lam * |Yfun S D (F x) (b x) x w| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) hlam_pos.le
            _ ≤ lam * (2 * M) := mul_le_mul_of_nonneg_left (abs_Yfun_le hD hM.le (hFm x) (hFb x) (hb x) x w) hlam_pos.le
            _ ≤ 1 := hlam_bd)⟩,
        fun n e => Real.continuous_exp.measurable.comp (measurable_const.mul (hm n e))⟩
    dsimp [av']; rw [div_le_iff₀ hZ_pos, raw'_eq_poisEW_wtA]
    have hm1 := poisEW_mono (A := Finset.univ) zero_le_one hβ.le
      (poisBd_mul (poisBd_wtA 0) hind_bd)
      (poisBd_mul (poisBd_wtA 0) (poisBd_const_mul (Real.exp (-lam * (ε * V))) hexp_bd))
      (fun w => by
        refine mul_le_mul_of_nonneg_left ?_ (wtA_pos 0 w).le
        rw [← Real.exp_add]
        split_ifs with hgt
        · exact Real.one_le_exp (by nlinarith)
        · exact (Real.exp_pos _).le)
    rw [show (fun w => wtA 0 w * (Real.exp (-lam * (ε * V)) * Real.exp (lam * ∑ x ∈ T, Yfun S D (F x) (b x) x w))) =
        fun w => Real.exp (-lam * (ε * V)) * (wtA 0 w * Real.exp (lam * ∑ x ∈ T, Yfun S D (F x) (b x) x w))
          from funext fun w => by ring, poisEW_mul_const, ← raw'_eq_poisEW_wtA] at hm1
    rw [← raw'_eq_poisEW_wtA]
    calc raw' l β 0 (fun w => if ε * V < ∑ x ∈ T, Yfun S D (F x) (b x) x w then 1 else 0)
        ≤ Real.exp (-lam * (ε * V)) * raw' l β 0 (fun w => Real.exp (lam * ∑ x ∈ T, Yfun S D (F x) (b x) x w)) := by
            rw [raw'_eq_poisEW_wtA (F := fun w => Real.exp (lam * ∑ x ∈ T, Yfun S D (F x) (b x) x w))]; exact hm1
      _ ≤ Real.exp (-lam * (ε * V)) * (Real.exp (4 * M ^ 2 * lam ^ 2 * (T.card : ℝ)) * raw' l β 0 (fun _ => 1)) :=
          mul_le_mul_of_nonneg_left (hmgf b hb) (Real.exp_pos _).le
      _ ≤ Real.exp (-lam * (ε * V)) * (Real.exp (4 * M ^ 2 * lam ^ 2 * V) * raw' l β 0 (fun _ => 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hTV (by positivity))) hZ_pos.le) (Real.exp_pos _).le
      _ = Real.exp (-lam * (ε * V) + 4 * M ^ 2 * lam ^ 2 * V) * raw' l β 0 (fun _ => 1) := by
          rw [Real.exp_add]; ring
      _ ≤ Real.exp (-min (ε ^ 2 / (16 * M ^ 2)) (ε / (4 * M)) * V) * raw' l β 0 (fun _ => 1) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) hZ_pos.le
  have hneg_eq (w : W' l) : ∑ x ∈ T, Yfun S D (F x) (-a x) x w = -(∑ x ∈ T, Yfun S D (F x) (a x) x w) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by dsimp [Yfun]; split_ifs <;> ring
  have hsplit (w : W' l) :
      (if ε * V < |∑ x ∈ T, Yfun S D (F x) (a x) x w| then (1 : ℝ) else 0) ≤
      (if ε * V < ∑ x ∈ T, Yfun S D (F x) (a x) x w then 1 else 0) +
      (if ε * V < ∑ x ∈ T, Yfun S D (F x) (-a x) x w then 1 else 0) := by
    rw [hneg_eq]
    by_cases h1 : ε * V < ∑ x ∈ T, Yfun S D (F x) (a x) x w
    · rw [ite_eq_left h1]; split_ifs <;> norm_num
    · by_cases h2 : ε * V < -(∑ x ∈ T, Yfun S D (F x) (a x) x w)
      · rw [ite_eq_left h2]; split_ifs <;> norm_num
      · have : |∑ x ∈ T, Yfun S D (F x) (a x) x w| ≤ ε * V := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [ite_eq_right (not_lt.mpr this), ite_eq_right h1, ite_eq_right h2]; norm_num
  have hsum_bd (b : X' l → ℝ) (hb : ∀ x, |b x| ≤ 1) :
      PoisBd (fun w => if ε * V < ∑ x ∈ T, Yfun S D (F x) (b x) x w then (1 : ℝ) else 0) :=
    poisBd_of_bdd 1 zero_le_one (fun w => by split_ifs <;> norm_num) fun n e =>
      Measurable.ite (measurableSet_lt measurable_const
        (Finset.measurable_sum T fun x _ => (poisBd_Yfun S hD hM.le (hFm x) (hFb x) (hb x) x).2 n e))
        measurable_const measurable_const
  have habs_bd : PoisBd (fun w => if ε * V < |∑ x ∈ T, Yfun S D (F x) (a x) x w| then (1 : ℝ) else 0) :=
    poisBd_of_bdd 1 zero_le_one (fun w => by split_ifs <;> norm_num) fun n e =>
      Measurable.ite (measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (Finset.measurable_sum T fun x _ =>
          (poisBd_Yfun S hD hM.le (hFm x) (hFb x) (ha x) x).2 n e)))
        measurable_const measurable_const
  have hraw_le : raw' l β 0 (fun w => if ε * V < |∑ x ∈ T, Yfun S D (F x) (a x) x w| then 1 else 0) ≤
      raw' l β 0 (fun w => if ε * V < ∑ x ∈ T, Yfun S D (F x) (a x) x w then 1 else 0) +
      raw' l β 0 (fun w => if ε * V < ∑ x ∈ T, Yfun S D (F x) (-a x) x w then 1 else 0) := by
    rw [raw'_eq_poisEW_wtA, raw'_eq_poisEW_wtA, raw'_eq_poisEW_wtA]
    have h1 := poisEW_mono (A := Finset.univ) zero_le_one hβ.le
      (poisBd_mul (poisBd_wtA 0) habs_bd)
      (poisBd_mul (poisBd_wtA 0) (poisBd_add (hsum_bd a ha) (hsum_bd (fun x => -a x) (fun x => by simpa using ha x))))
      (fun w => mul_le_mul_of_nonneg_left (hsplit w) (wtA_pos 0 w).le)
    rw [show (fun w => wtA 0 w * ((if ε * V < ∑ x ∈ T, Yfun S D (F x) (a x) x w then (1 : ℝ) else 0) +
          (if ε * V < ∑ x ∈ T, Yfun S D (F x) (-a x) x w then (1 : ℝ) else 0))) =
        fun w => wtA 0 w * (if ε * V < ∑ x ∈ T, Yfun S D (F x) (a x) x w then 1 else 0) +
          wtA 0 w * (if ε * V < ∑ x ∈ T, Yfun S D (F x) (-a x) x w then 1 else 0) from funext fun w => by ring] at h1
    rw [poisEW_add Finset.univ zero_le_one
      (poisBd_mul (poisBd_wtA 0) (hsum_bd a ha))
      (poisBd_mul (poisBd_wtA 0) (hsum_bd (fun x => -a x) (fun x => by simpa using ha x)))] at h1
    exact h1
  have hdiv : av' l β 0 (fun w => if ε * V < |∑ x ∈ T, Yfun S D (F x) (a x) x w| then 1 else 0) ≤
      av' l β 0 (fun w => if ε * V < ∑ x ∈ T, Yfun S D (F x) (a x) x w then 1 else 0) +
      av' l β 0 (fun w => if ε * V < ∑ x ∈ T, Yfun S D (F x) (-a x) x w then 1 else 0) := by
    dsimp [av']; rw [← add_div]; exact div_le_div_of_nonneg_right hraw_le hZ_pos.le
  linarith [hone_side a ha, hone_side (fun x => -a x) (fun x => by simpa using ha x)]

theorem single_site_bad_prob_le (S : Finset EI') {D : ℕ} (hD : 0 < D)
    {l : ℕ} (x : X' l) {β : ℝ} (hβ : 0 < β) :
    av' l β 0 (fun w => if BadD S (D := D) x w then 1 else 0) ≤
      Real.exp (2 * β * ((nbhd S).card : ℝ)) * (2 * β * ((nbhd S).card : ℝ)) ^ 2 / (D : ℝ) := by
  let Bloc_x : Finset (E' l) := (nbhd S).image (shiftE x)
  set BS : ℕ := (nbhd S).card
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hZ_pos : 0 < raw' l β 0 (fun _ => 1) := by
    rw [raw'_eq_poisEW_wtA]
    have h0 := poisEW_zero_term_le (l := l) (A := Finset.univ) (lo := 0) (hi := 1) (a := β)
      zero_le_one hβ.le (G := fun w => wtA 0 w * 1)
      (poisBd_mul (poisBd_wtA 0) (poisBd_of_bdd 1 zero_le_one (fun _ => by norm_num) (fun _ _ => measurable_const)))
      (fun w => mul_nonneg (wtA_pos 0 w).le zero_le_one)
    have hp := wtA_pos (l := l) 0 (fun _ => ∅)
    change wtA 0 (fun _ => ∅) * 1 ≤ _ at h0
    linarith
  have hdisj : Disjoint (Finset.univ \ Bloc_x) Bloc_x := Finset.sdiff_disjoint
  have hunion : (Finset.univ \ Bloc_x) ∪ Bloc_x = (Finset.univ : Finset (E' l)) :=
    Finset.sdiff_union_of_subset (Finset.subset_univ Bloc_x)
  have hbad_res (w : W' l) : (if BadD S (D := D) x w then (1 : ℝ) else 0) =
      (if BadD S (D := D) x (restrictW Bloc_x w) then (1 : ℝ) else 0) := by
    refine if_congr (exists_congr fun j => ?_) rfl rfl
    have htc : tickCount Bloc_x (sliceRaw D (restrictW Bloc_x w) j) = tickCount Bloc_x (sliceRaw D w j) :=
      Finset.sum_congr rfl fun e he => by simp [sliceRaw, restrictW, he]
    dsimp [Bloc_x] at htc; rw [htc]
  have hraw_le : raw' l β 0 (fun w => if BadD S (D := D) x w then 1 else 0) ≤
      raw' l β 0 (fun _ => 1) *
        poisEW Bloc_x 0 1 β (fun w => (4 : ℝ) ^ tickCount Bloc_x w * if BadD S (D := D) x w then 1 else 0) := by
    rw [raw'_eq_poisEW_wtA, raw'_eq_poisEW_wtA]
    rw [show (fun w => wtA 0 w * if BadD S (D := D) x w then 1 else 0) =
        fun w => wtA 0 w * (if BadD S (D := D) x (restrictW Bloc_x w) then 1 else 0) from
          funext fun w => by rw [hbad_res w]]
    have h1 := poisEW_wtA_merge_le hdisj zero_le_one hβ.le 0 (poisBd_badD_ind S (D := D) x)
      (fun _ => by split_ifs <;> norm_num)
    rw [hunion] at h1
    have hZ_ge : poisEW (Finset.univ \ Bloc_x) 0 1 β (wtA 0) ≤
        poisEW (l := l) (Finset.univ : Finset (E' l)) 0 1 β (fun w : W' l => wtA 0 w * 1) := by
      simpa only [mul_one, hunion] using poisEW_wtA_mono_subset hdisj zero_le_one hβ.le 0
    exact h1.trans (mul_le_mul_of_nonneg_right hZ_ge
      (poisEW_nonneg zero_le_one hβ.le fun _ => by split_ifs <;> positivity))
  have hcard_le : (Bloc_x.card : ℝ) ≤ (BS : ℝ) := by exact_mod_cast Finset.card_image_le
  have htick_bd : PoisBd (fun w : W' l => if 2 ≤ tickCount Bloc_x w then (1 : ℝ) else 0) := by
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
            · obtain ⟨j, hj, htj⟩ := Finset.mem_image.mp (hGim ▸ Finset.mem_image_of_mem t hi)
              exact ⟨j, hj, htj.symm⟩
          · rintro ⟨G, ⟨hGsub, hGc⟩, hpw, hcov⟩
            have hGinj : Set.InjOn t G := fun i hi j hj hij => by
              by_contra hne; have := hpw i hi j hj; simp [hne] at this; exact this hij
            have hGim : G.image t = F.image t := by
              ext u; constructor
              · intro hu; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
                exact Finset.mem_image_of_mem t (hGsub hi)
              · intro hu; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
                obtain ⟨j, hj, htj⟩ := hcov i hi; exact Finset.mem_image.mpr ⟨j, hj, htj.symm⟩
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
    have htc : ∀ t : Fin m → ℝ, (tickCount Bloc_x (clock' e t) : ℝ) =
        ∑ a ∈ Bloc_x, (((Finset.univ.filter fun i : Fin m => e i = a).image t).card : ℝ) := by
      intro t; simp [tickCount, clock']
    have heq : (fun t : Fin m → ℝ => if 2 ≤ tickCount Bloc_x (clock' e t) then (1 : ℝ) else 0) =
        fun t => if (2 : ℝ) ≤ ∑ a ∈ Bloc_x, (((Finset.univ.filter fun i : Fin m => e i = a).image t).card : ℝ) then 1 else 0 :=
      funext fun t => if_congr (by rw [← htc t]; exact_mod_cast Iff.rfl) rfl rfl
    rw [heq]
    exact Measurable.ite (measurableSet_le measurable_const (Finset.measurable_sum Bloc_x fun a _ => hm_edge a))
      measurable_const measurable_const
  have hslice_prob (j0 : Fin D) :
      poisEW Bloc_x 0 1 β (fun w => (4 : ℝ) ^ tickCount Bloc_x w *
        if 2 ≤ tickCount Bloc_x (sliceRaw D w j0) then 1 else 0) ≤
      Real.exp (2 * β * (BS : ℝ)) * (2 * β * (BS : ℝ)) ^ 2 / (D : ℝ) ^ 2 := by
    let Gsl (j : Fin D) (w : W' l) : ℝ :=
      (4 : ℝ) ^ tickCount Bloc_x w * if j = j0 then (if 2 ≤ tickCount Bloc_x w then 1 else 0) else 1
    have hGsl_bd (j : Fin D) : PoisBd (Gsl j) := by
      refine poisBd_mul (poisBd_pow_tick Bloc_x (by norm_num : (1 : ℝ) ≤ 4)) ?_
      by_cases hj : j = j0
      · simp_rw [hj, ite_true]; exact htick_bd
      · simp_rw [hj, ite_false]
        exact poisBd_of_bdd 1 zero_le_one (fun _ => by norm_num) (fun _ _ => measurable_const)
    have hdom (w : W' l) (hw : ∀ e t, t ∈ w e → (0 : ℝ) < t ∧ t < 1) :
        (4 : ℝ) ^ tickCount Bloc_x w * (if 2 ≤ tickCount Bloc_x (sliceRaw D w j0) then 1 else 0) ≤
          ∏ j : Fin D, Gsl j (sliceRaw D w j) := by
      have htc_eq : tickCount Bloc_x w = ∑ j : Fin D, tickCount Bloc_x (sliceRaw D w j) := by
        dsimp [tickCount]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        have hdisj_s : ((Finset.univ : Finset (Fin D)) : Set (Fin D)).PairwiseDisjoint
            (fun j : Fin D => sliceRaw D w j e) := by
          intro j1 _ j2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro t h1 h2
          have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have : ((j1.val + 1 : ℕ) : ℝ) / (D : ℝ) ≤ (j2.val : ℝ) / (D : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hlt) hDpos.le
            linarith
          · have : ((j2.val + 1 : ℕ) : ℝ) / (D : ℝ) ≤ (j1.val : ℝ) / (D : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hgt) hDpos.le
            linarith
        have hunion_s : Finset.univ.biUnion (fun j : Fin D => sliceRaw D w j e) = w e := by
          ext t; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, sliceRaw, Finset.mem_filter]
          constructor
          · rintro ⟨_, ht, _⟩; exact ht
          · intro ht; have ⟨ht0, ht1⟩ := hw e t ht
            let m : ℕ := ⌊t * (D : ℝ)⌋₊
            have hm_nn : 0 ≤ t * (D : ℝ) := by positivity
            have hm_lt : m < D := (Nat.floor_lt hm_nn).mpr (by nlinarith)
            exact ⟨⟨m, hm_lt⟩, ht, (div_le_iff₀ hDpos).mpr (Nat.floor_le hm_nn),
              (lt_div_iff₀ hDpos).mpr (by exact_mod_cast Nat.lt_floor_add_one (t * (D : ℝ)))⟩
        rw [← hunion_s, Finset.card_biUnion hdisj_s]
      rw [htc_eq, ← Finset.prod_pow_eq_pow_sum]; dsimp only [Gsl]
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j0]; simp
    have h1 := poisEW_le_of_ae (A := Bloc_x) zero_le_one hβ.le
      (poisBd_mul (poisBd_pow_tick Bloc_x (by norm_num : (1 : ℝ) ≤ 4)) (poisBd_sliceRaw j0 htick_bd))
      (poisBd_finset_prod Finset.univ _ fun j _ => poisBd_sliceRaw j (hGsl_bd j))
      (fun n e _ => by
        have hnull : (volume : Measure (Fin n → ℝ))
            ({t | ∃ i, t i = 0} ∪ {t | ∃ i, t i = 1}) = 0 :=
          measure_union_null
            (by have : {t : Fin n → ℝ | ∃ i, t i = 0} = ⋃ i, {t | t i = 0} := by ext; simp
                rw [this]; exact measure_iUnion_null fun i => volume_hyperplane_zero i 0)
            (by have : {t : Fin n → ℝ | ∃ i, t i = 1} = ⋃ i, {t | t i = 1} := by ext; simp
                rw [this]; exact measure_iUnion_null fun i => volume_hyperplane_zero i 1)
        refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr hnull) fun t ht hmem _ =>
          hdom (clock' e t) fun e' s hs => by
            simp only [clock', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hs
            obtain ⟨i, _, rfl⟩ := hs
            exact ⟨lt_of_le_of_ne (hmem i).1 (fun h => ht (Or.inl ⟨i, h.symm⟩)),
                   lt_of_le_of_ne (hmem i).2 (fun h => ht (Or.inr ⟨i, h⟩))⟩)
    rw [poisEW_slices_prod hD Bloc_x hβ.le Gsl hGsl_bd] at h1
    set μ := β / 2 * 4 * (Bloc_x.card : ℝ) * (1 / (D : ℝ))
    have hμ_nn : 0 ≤ μ :=
      mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hβ.le (by norm_num)) (by norm_num)) (Nat.cast_nonneg _))
        (div_nonneg zero_le_one hDpos.le)
    have hμ_le : μ ≤ 2 * β * (BS : ℝ) / (D : ℝ) := by
      dsimp [μ]
      calc β / 2 * 4 * (Bloc_x.card : ℝ) * (1 / (D : ℝ))
          = (2 * β / (D : ℝ)) * (Bloc_x.card : ℝ) := by ring
        _ ≤ (2 * β / (D : ℝ)) * (BS : ℝ) := mul_le_mul_of_nonneg_left hcard_le (by positivity)
        _ = 2 * β * (BS : ℝ) / (D : ℝ) := by ring
    have hfac (j : Fin D) :
        poisEW Bloc_x ((j.val : ℝ) / (D : ℝ)) (((j.val + 1 : ℕ) : ℝ) / (D : ℝ)) β (Gsl j) ≤
          (if j = j0 then μ ^ 2 else 1) * Real.exp μ := by
      have hlen : ((j.val + 1 : ℕ) : ℝ) / (D : ℝ) - (j.val : ℝ) / (D : ℝ) = 1 / (D : ℝ) := by
        push_cast; field_simp [hDpos.ne']; ring
      have hlo_hi : (j.val : ℝ) / (D : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) / (D : ℝ) := by
        linarith [show 0 ≤ 1 / (D : ℝ) by positivity]
      by_cases hj : j = j0
      · rw [ite_eq_left hj]
        have heq : Gsl j = fun w => if 2 ≤ tickCount Bloc_x w then (4 : ℝ) ^ tickCount Bloc_x w else 0 :=
          funext fun w => by dsimp [Gsl]; rw [ite_eq_left hj]; split_ifs <;> simp
        rw [heq]
        simpa only [hlen, μ] using poisEW_pow_tick_ge_two_le Bloc_x hlo_hi hβ.le (by norm_num : (1 : ℝ) ≤ 4)
      · rw [ite_eq_right hj, one_mul]
        have heq : Gsl j = fun w => (4 : ℝ) ^ tickCount Bloc_x w :=
          funext fun w => by dsimp [Gsl]; rw [ite_eq_right hj, mul_one]
        rw [heq, poisEW_pow_tick_eq Bloc_x hlo_hi (by norm_num : (1 : ℝ) ≤ 4), hlen]
    have hprod_le : ∏ j : Fin D, poisEW Bloc_x ((j.val : ℝ) / (D : ℝ)) (((j.val + 1 : ℕ) : ℝ) / (D : ℝ)) β (Gsl j) ≤
        ∏ j : Fin D, (if j = j0 then μ ^ 2 else 1) * Real.exp μ := by
      classical
      induction (Finset.univ : Finset (Fin D)) using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have hlo_a : (a.val : ℝ) / (D : ℝ) ≤ ((a.val + 1 : ℕ) : ℝ) / (D : ℝ) :=
          div_le_div_of_nonneg_right (by push_cast; linarith) hDpos.le
        have ha0 := poisEW_nonneg (A := Bloc_x) hlo_a hβ.le (G := Gsl a)
          (fun _ => mul_nonneg (pow_nonneg (by norm_num) _) (by split_ifs <;> norm_num))
        exact mul_le_mul (hfac a) ih
          (Finset.prod_nonneg fun j _ => poisEW_nonneg (div_le_div_of_nonneg_right (by push_cast; linarith) hDpos.le) hβ.le
            (fun _ => mul_nonneg (pow_nonneg (by norm_num) _) (by split_ifs <;> norm_num)))
          (ha0.trans (hfac a))
    refine h1.trans (hprod_le.trans ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j0, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    simp only [Finset.mem_univ, ite_true]
    have h1' : μ ^ 2 ≤ (2 * β * (BS : ℝ)) ^ 2 / (D : ℝ) ^ 2 := by
      rw [← div_pow]; exact pow_le_pow_left₀ hμ_nn hμ_le 2
    have h2' : (D : ℝ) * μ ≤ 2 * β * (BS : ℝ) := by
      have := mul_le_mul_of_nonneg_left hμ_le hDpos.le
      rwa [mul_div_cancel₀ _ hDpos.ne'] at this
    calc μ ^ 2 * Real.exp ((D : ℝ) * μ)
        ≤ ((2 * β * (BS : ℝ)) ^ 2 / (D : ℝ) ^ 2) * Real.exp (2 * β * (BS : ℝ)) :=
          mul_le_mul h1' (Real.exp_le_exp.mpr h2') (Real.exp_pos _).le
            (div_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = Real.exp (2 * β * (BS : ℝ)) * (2 * β * (BS : ℝ)) ^ 2 / (D : ℝ) ^ 2 := by ring
  have hsum_bad : poisEW Bloc_x 0 1 β (fun w => (4 : ℝ) ^ tickCount Bloc_x w * if BadD S (D := D) x w then 1 else 0) ≤
      ∑ j0 : Fin D, poisEW Bloc_x 0 1 β (fun w => (4 : ℝ) ^ tickCount Bloc_x w *
        if 2 ≤ tickCount Bloc_x (sliceRaw D w j0) then 1 else 0) := by
    have hbd_j (j : Fin D) : PoisBd (fun w => (4 : ℝ) ^ tickCount Bloc_x w *
        if 2 ≤ tickCount Bloc_x (sliceRaw D w j) then 1 else 0) :=
      poisBd_mul (poisBd_pow_tick Bloc_x (by norm_num : (1 : ℝ) ≤ 4)) (poisBd_sliceRaw j htick_bd)
    have hsum_bd (T : Finset (Fin D)) : PoisBd (fun w => ∑ j ∈ T, (4 : ℝ) ^ tickCount Bloc_x w *
        if 2 ≤ tickCount Bloc_x (sliceRaw D w j) then 1 else 0) := by
      induction T using Finset.induction with
      | empty => exact poisBd_of_bdd 0 le_rfl (fun _ => by simp) (fun _ _ => measurable_const)
      | insert j T hj ih =>
        have : (fun w => ∑ i ∈ insert j T, (4 : ℝ) ^ tickCount Bloc_x w * if 2 ≤ tickCount Bloc_x (sliceRaw D w i) then 1 else 0) =
            fun w => ((4 : ℝ) ^ tickCount Bloc_x w * if 2 ≤ tickCount Bloc_x (sliceRaw D w j) then 1 else 0) +
              ∑ i ∈ T, (4 : ℝ) ^ tickCount Bloc_x w * if 2 ≤ tickCount Bloc_x (sliceRaw D w i) then 1 else 0 :=
          funext fun w => Finset.sum_insert hj
        rw [this]; exact poisBd_add (hbd_j j) ih
    have hlin (T : Finset (Fin D)) :
        poisEW Bloc_x 0 1 β (fun w => ∑ j ∈ T, (4 : ℝ) ^ tickCount Bloc_x w *
          if 2 ≤ tickCount Bloc_x (sliceRaw D w j) then 1 else 0) =
        ∑ j ∈ T, poisEW Bloc_x 0 1 β (fun w => (4 : ℝ) ^ tickCount Bloc_x w *
          if 2 ≤ tickCount Bloc_x (sliceRaw D w j) then 1 else 0) := by
      induction T using Finset.induction with
      | empty => simp [poisEW]
      | insert j T hj ih =>
        have heq : (fun w => ∑ i ∈ insert j T, (4 : ℝ) ^ tickCount Bloc_x w * if 2 ≤ tickCount Bloc_x (sliceRaw D w i) then 1 else 0) =
            fun w => ((4 : ℝ) ^ tickCount Bloc_x w * if 2 ≤ tickCount Bloc_x (sliceRaw D w j) then 1 else 0) +
              ∑ i ∈ T, (4 : ℝ) ^ tickCount Bloc_x w * if 2 ≤ tickCount Bloc_x (sliceRaw D w i) then 1 else 0 :=
          funext fun w => Finset.sum_insert hj
        rw [heq, poisEW_add Bloc_x zero_le_one (hbd_j j) (hsum_bd T), ih, Finset.sum_insert hj]
    refine (poisEW_mono zero_le_one hβ.le
      (poisBd_mul (poisBd_pow_tick Bloc_x (by norm_num : (1 : ℝ) ≤ 4)) (poisBd_badD_ind S (D := D) x))
      (hsum_bd Finset.univ) fun w => ?_).trans_eq (hlin Finset.univ)
    by_cases hb : BadD S (D := D) x w
    · rw [ite_eq_left hb, mul_one]; obtain ⟨j0, hj0⟩ := hb
      have hpt0 : (4 : ℝ) ^ tickCount Bloc_x w =
          (4 : ℝ) ^ tickCount Bloc_x w * if 2 ≤ tickCount Bloc_x (sliceRaw D w j0) then 1 else 0 := by
        rw [ite_eq_left hj0, mul_one]
      exact hpt0.trans_le
        (Finset.single_le_sum (f := fun j => (4 : ℝ) ^ tickCount Bloc_x w *
          if 2 ≤ tickCount Bloc_x (sliceRaw D w j) then 1 else 0)
          (fun j _ => mul_nonneg (pow_nonneg (by norm_num) _) (by split_ifs <;> norm_num)) (Finset.mem_univ j0))
    · rw [ite_eq_right hb, mul_zero]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)
  dsimp [av']; rw [div_le_iff₀ hZ_pos]
  calc raw' l β 0 _ ≤ raw' l β 0 (fun _ => 1) * _ := hraw_le
    _ ≤ raw' l β 0 (fun _ => 1) * ∑ j0 : Fin D,
          (Real.exp (2 * β * (BS : ℝ)) * (2 * β * (BS : ℝ)) ^ 2 / (D : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (hsum_bad.trans (Finset.sum_le_sum fun j0 _ => hslice_prob j0)) hZ_pos.le
    _ = (Real.exp (2 * β * (BS : ℝ)) * (2 * β * (BS : ℝ)) ^ 2 / (D : ℝ)) * raw' l β 0 (fun _ => 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hDpos.ne']

theorem condMean_bias_le (S : Finset EI') {D : ℕ} (hD : 0 < D)
    {l : ℕ} (hl : 2 * radOf S < l + 3) {F : ViewC S → ℝ} {M β : ℝ}
    (hM : 0 ≤ M) (hβ : 0 < β) (hFm : Measurable[msViewC S] F) (hF : ∀ z, |F z| ≤ M)
    (x : X' l) :
    |av' l β 0 (fun w => F (view' S x w)) -
      ∑ s : Sig S D, condMean S D F s * av' l β 0 (missSig S D s x)| ≤
      2 * M * Real.exp (2 * β * ((nbhd S).card : ℝ)) * (2 * β * ((nbhd S).card : ℝ)) ^ 2 / (D : ℝ) := by
  have hZ_pos : 0 < raw' l β 0 (fun _ => 1) := by
    rw [raw'_eq_poisEW_wtA]
    have h0 := poisEW_zero_term_le (l := l) (A := Finset.univ) (lo := 0) (hi := 1) (a := β)
      zero_le_one hβ.le (G := fun w => wtA 0 w * 1)
      (poisBd_mul (poisBd_wtA 0) (poisBd_of_bdd 1 zero_le_one (fun _ => by norm_num) (fun _ _ => measurable_const)))
      (fun w => mul_nonneg (wtA_pos 0 w).le zero_le_one)
    have hp := wtA_pos (l := l) 0 (fun _ => ∅)
    change wtA 0 (fun _ => ∅) * 1 ≤ _ at h0
    linarith
  have hF_bd : PoisBd (fun w : W' l => F (view' S x w)) :=
    poisBd_of_bdd M hM (fun w => hF _) fun n e => hFm.comp (measurable_view'_clock S x e)
  have hsig_bd (T : Finset (Sig S D)) : PoisBd (fun w : W' l => ∑ s ∈ T, condMean S D F s * missSig S D s x w) := by
    induction T using Finset.induction with
    | empty => exact poisBd_of_bdd 0 le_rfl (fun _ => by simp) (fun _ _ => measurable_const)
    | insert s T hs ih =>
      have : (fun w : W' l => ∑ s' ∈ insert s T, condMean S D F s' * missSig S D s' x w) =
          fun w => condMean S D F s * missSig S D s x w + ∑ s' ∈ T, condMean S D F s' * missSig S D s' x w :=
        funext fun w => Finset.sum_insert hs
      rw [this]; exact poisBd_add (poisBd_const_mul _ (poisBd_missSig S D s x)) ih
  have hsig_lin (T : Finset (Sig S D)) :
      raw' l β 0 (fun w : W' l => ∑ s ∈ T, condMean S D F s * missSig S D s x w) =
      ∑ s ∈ T, condMean S D F s * raw' l β 0 (missSig S D s x) := by
    induction T using Finset.induction with
    | empty => simp [raw'_eq_poisEW_wtA, poisEW]
    | insert s T hs ih =>
      rw [raw'_eq_poisEW_wtA]
      rw [show (fun w : W' l => wtA 0 w * ∑ s' ∈ insert s T, condMean S D F s' * missSig S D s' x w) =
          fun w => condMean S D F s * (wtA 0 w * missSig S D s x w) +
            wtA 0 w * ∑ s' ∈ T, condMean S D F s' * missSig S D s' x w from
          funext fun w => by rw [Finset.sum_insert hs]; ring]
      rw [poisEW_add Finset.univ zero_le_one
        (poisBd_const_mul _ (poisBd_mul (poisBd_wtA 0) (poisBd_missSig S D s x)))
        (poisBd_mul (poisBd_wtA 0) (hsig_bd T)),
        poisEW_mul_const, ← raw'_eq_poisEW_wtA, ← raw'_eq_poisEW_wtA, ih, Finset.sum_insert hs]
  have hdiff_eq (w : W' l) :
      F (view' S x w) - ∑ s : Sig S D, condMean S D F s * missSig S D s x w =
      Yfun S D F 1 x w + (if BadD S (D := D) x w then
        F (view' S x w) - ∑ s : Sig S D, condMean S D F s * missSig S D s x w else 0) := by
    dsimp [Yfun]; split_ifs <;> ring
  have hbad_abs (w : W' l) :
      |if BadD S (D := D) x w then F (view' S x w) - ∑ s : Sig S D, condMean S D F s * missSig S D s x w else 0| ≤
      2 * M * (if BadD S (D := D) x w then 1 else 0) := by
    split_ifs
    · rw [mul_one]
      calc |F (view' S x w) - ∑ s : Sig S D, condMean S D F s * missSig S D s x w|
          ≤ |F (view' S x w)| + ∑ s : Sig S D, |condMean S D F s * missSig S D s x w| :=
            (abs_sub _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
        _ ≤ M + ∑ s : Sig S D, M * missSig S D s x w := add_le_add (hF _) (Finset.sum_le_sum fun s _ => by
              have hnn : 0 ≤ missSig S D s x w := by dsimp [missSig]; split_ifs <;> norm_num
              rw [abs_mul, abs_of_nonneg hnn]
              exact mul_le_mul_of_nonneg_right (abs_condMean_le hD hM hFm hF s) hnn)
        _ = M + M * ∑ s : Sig S D, missSig S D s x w := by rw [Finset.mul_sum]
        _ ≤ M + M * 1 := add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_missSig_le_one S D x w).2 hM)
        _ = 2 * M := by ring
    · simp
  have hraw_eq : raw' l β 0 (fun w => F (view' S x w)) -
        ∑ s : Sig S D, condMean S D F s * raw' l β 0 (missSig S D s x) =
      raw' l β 0 (fun w => if BadD S (D := D) x w then
        F (view' S x w) - ∑ s : Sig S D, condMean S D F s * missSig S D s x w else 0) := by
    rw [← hsig_lin Finset.univ]
    have hY0 : raw' l β 0 (Yfun S D F 1 x) = 0 := by
      have := poisEW_merge_Y_zero S hD hl hM hFm hF hβ.le (by norm_num : |(1 : ℝ)| ≤ 1) x
        (K := fun _ => 1) (poisBd_of_bdd 1 zero_le_one (fun _ => by norm_num) (fun _ _ => measurable_const))
        (fun _ => rfl)
      simpa [mul_one] using this
    have hrem_bd : PoisBd (fun w : W' l => if BadD S (D := D) x w then
        F (view' S x w) - ∑ s : Sig S D, condMean S D F s * missSig S D s x w else 0) :=
      poisBd_of_bdd (2 * M) (by linarith) (fun w => (hbad_abs w).trans (by split_ifs <;> linarith))
        fun n e => by
          have : (fun t : Fin n → ℝ => if BadD S (D := D) x (clock' e t) then
              F (view' S x (clock' e t)) - ∑ s : Sig S D, condMean S D F s * missSig S D s x (clock' e t) else 0) =
            fun t => (if BadD S (D := D) x (clock' e t) then (1 : ℝ) else 0) *
              (F (view' S x (clock' e t)) - ∑ s : Sig S D, condMean S D F s * missSig S D s x (clock' e t)) :=
            funext fun t => by split_ifs <;> simp
          rw [this]
          exact ((poisBd_badD_ind S (D := D) x).2 n e).mul
            ((hFm.comp (measurable_view'_clock S x e)).sub
              (Finset.measurable_sum Finset.univ fun s _ => measurable_const.mul ((poisBd_missSig S D s x).2 n e)))
    have hY_bd := poisBd_Yfun S hD hM hFm hF (by norm_num : |(1 : ℝ)| ≤ 1) x
    have hadd_f : raw' l β 0 (fun w => F (view' S x w)) =
        raw' l β 0 (fun w => ∑ s : Sig S D, condMean S D F s * missSig S D s x w) +
        raw' l β 0 (fun w => if BadD S (D := D) x w then
          F (view' S x w) - ∑ s : Sig S D, condMean S D F s * missSig S D s x w else 0) := by
      have hf : (fun w : W' l => F (view' S x w)) =
          fun w => (∑ s : Sig S D, condMean S D F s * missSig S D s x w) +
            (Yfun S D F 1 x w + if BadD S (D := D) x w then
              F (view' S x w) - ∑ s : Sig S D, condMean S D F s * missSig S D s x w else 0) :=
        funext fun w => by linarith [hdiff_eq w]
      rw [hf, raw'_eq_poisEW_wtA, raw'_eq_poisEW_wtA, raw'_eq_poisEW_wtA]
      rw [show (fun w : W' l => wtA 0 w * ((∑ s : Sig S D, condMean S D F s * missSig S D s x w) +
            (Yfun S D F 1 x w + if BadD S (D := D) x w then
              F (view' S x w) - ∑ s : Sig S D, condMean S D F s * missSig S D s x w else 0))) =
          fun w => wtA 0 w * (∑ s : Sig S D, condMean S D F s * missSig S D s x w) +
            (wtA 0 w * Yfun S D F 1 x w + wtA 0 w * if BadD S (D := D) x w then
              F (view' S x w) - ∑ s : Sig S D, condMean S D F s * missSig S D s x w else 0) from
          funext fun w => by ring]
      rw [poisEW_add Finset.univ zero_le_one (poisBd_mul (poisBd_wtA 0) (hsig_bd Finset.univ))
            (poisBd_add (poisBd_mul (poisBd_wtA 0) hY_bd) (poisBd_mul (poisBd_wtA 0) hrem_bd)),
          poisEW_add Finset.univ zero_le_one (poisBd_mul (poisBd_wtA 0) hY_bd) (poisBd_mul (poisBd_wtA 0) hrem_bd),
          ← raw'_eq_poisEW_wtA (F := Yfun S D F 1 x), hY0, zero_add]
    linarith
  have hrem_le : |raw' l β 0 (fun w => if BadD S (D := D) x w then
        F (view' S x w) - ∑ s : Sig S D, condMean S D F s * missSig S D s x w else 0)| ≤
      2 * M * raw' l β 0 (fun w => if BadD S (D := D) x w then 1 else 0) := by
    have hrem_bd : PoisBd (fun w : W' l => if BadD S (D := D) x w then
        F (view' S x w) - ∑ s : Sig S D, condMean S D F s * missSig S D s x w else 0) :=
      poisBd_of_bdd (2 * M) (by linarith) (fun w => (hbad_abs w).trans (by split_ifs <;> linarith))
        fun n e => by
          have : (fun t : Fin n → ℝ => if BadD S (D := D) x (clock' e t) then
              F (view' S x (clock' e t)) - ∑ s : Sig S D, condMean S D F s * missSig S D s x (clock' e t) else 0) =
            fun t => (if BadD S (D := D) x (clock' e t) then (1 : ℝ) else 0) *
              (F (view' S x (clock' e t)) - ∑ s : Sig S D, condMean S D F s * missSig S D s x (clock' e t)) :=
            funext fun t => by split_ifs <;> simp
          rw [this]
          exact ((poisBd_badD_ind S (D := D) x).2 n e).mul
            ((hFm.comp (measurable_view'_clock S x e)).sub
              (Finset.measurable_sum Finset.univ fun s _ => measurable_const.mul ((poisBd_missSig S D s x).2 n e)))
    have hpos_bd : PoisBd (fun w : W' l => 2 * M * if BadD S (D := D) x w then (1 : ℝ) else 0) :=
      poisBd_const_mul (2 * M) (poisBd_badD_ind S (D := D) x)
    rw [abs_le]
    constructor
    · rw [raw'_eq_poisEW_wtA, raw'_eq_poisEW_wtA]
      have h1 := poisEW_mono (A := Finset.univ) zero_le_one hβ.le
        (poisBd_mul (poisBd_wtA 0) (poisBd_const_mul (-1) hpos_bd))
        (poisBd_mul (poisBd_wtA 0) hrem_bd)
        (fun w => mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hbad_abs w)).1]) (wtA_pos 0 w).le)
      rw [show (fun w => wtA 0 w * (-1 * (2 * M * if BadD S (D := D) x w then (1 : ℝ) else 0))) =
          fun w => (-(2 * M)) * (wtA 0 w * if BadD S (D := D) x w then 1 else 0) from funext fun w => by ring,
          poisEW_mul_const] at h1
      linarith
    · rw [raw'_eq_poisEW_wtA, raw'_eq_poisEW_wtA]
      have h1 := poisEW_mono (A := Finset.univ) zero_le_one hβ.le
        (poisBd_mul (poisBd_wtA 0) hrem_bd)
        (poisBd_mul (poisBd_wtA 0) hpos_bd)
        (fun w => mul_le_mul_of_nonneg_left (abs_le.mp (hbad_abs w)).2 (wtA_pos 0 w).le)
      rw [show (fun w => wtA 0 w * (2 * M * if BadD S (D := D) x w then (1 : ℝ) else 0)) =
          fun w => (2 * M) * (wtA 0 w * if BadD S (D := D) x w then 1 else 0) from funext fun w => by ring,
          poisEW_mul_const] at h1
      linarith
  have hbad := single_site_bad_prob_le S hD x hβ
  have havg_eq : av' l β 0 (fun w => F (view' S x w)) -
        ∑ s : Sig S D, condMean S D F s * av' l β 0 (missSig S D s x) =
      (raw' l β 0 (fun w => F (view' S x w)) -
        ∑ s : Sig S D, condMean S D F s * raw' l β 0 (missSig S D s x)) / raw' l β 0 (fun _ => 1) := by
    dsimp [av']
    have hsum : ∑ s : Sig S D, condMean S D F s * (raw' l β 0 (missSig S D s x) / raw' l β 0 (fun _ => 1)) =
        (∑ s : Sig S D, condMean S D F s * raw' l β 0 (missSig S D s x)) / raw' l β 0 (fun _ => 1) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => (mul_div_assoc ..).symm
    rw [hsum, ← sub_div]
  rw [havg_eq, hraw_eq, abs_div, abs_of_pos hZ_pos]
  calc _ ≤ (2 * M * raw' l β 0 (fun w => if BadD S (D := D) x w then 1 else 0)) / raw' l β 0 (fun _ => 1) :=
        div_le_div_of_nonneg_right hrem_le hZ_pos.le
    _ = 2 * M * av' l β 0 (fun w => if BadD S (D := D) x w then 1 else 0) := by dsimp [av']; ring
    _ ≤ 2 * M * (Real.exp (2 * β * ((nbhd S).card : ℝ)) * (2 * β * ((nbhd S).card : ℝ)) ^ 2 / (D : ℝ)) :=
        mul_le_mul_of_nonneg_left hbad (by linarith)
    _ = 2 * M * Real.exp (2 * β * ((nbhd S).card : ℝ)) * (2 * β * ((nbhd S).card : ℝ)) ^ 2 / (D : ℝ) := by ring

end FCCC.CB7
end
