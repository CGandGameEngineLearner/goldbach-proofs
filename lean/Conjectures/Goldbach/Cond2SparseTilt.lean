import Mathlib

theorem Conjectures.Goldbach.Cond2SparseTilt : (∀ (I E : Type) [Fintype I] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (x : I → E) (b w : I → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
  ∃ v : I → ℝ, (∀ i, 0 ≤ v i) ∧ (∑ i, v i) = 1 ∧
    (∀ i, w i = 0 → v i = 0) ∧ (Finset.univ.filter (fun i => 0 < v i)).card ≤
      Module.finrank ℝ E + 1 ∧ (∑ i, v i • x i) = (∑ i, w i • x i) ∧
        (∑ i, w i * b i) ≤ ∑ i, v i * b i) := by
  intro I E _ _ _ _ x b w hw hsum
  classical
  have hmain : ∀ m : ℕ, ∀ w : I → ℝ,
      (Finset.univ.filter (fun i => 0 < w i)).card = m →
      (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      ∃ v : I → ℝ, (∀ i, 0 ≤ v i) ∧ (∑ i, v i) = 1 ∧
        (∀ i, w i = 0 → v i = 0) ∧ (Finset.univ.filter (fun i => 0 < v i)).card ≤
          Module.finrank ℝ E + 1 ∧ (∑ i, v i • x i) = (∑ i, w i • x i) ∧
            (∑ i, w i * b i) ≤ ∑ i, v i * b i := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro w hm hw hsum
      let S : Finset I := Finset.univ.filter (fun i => 0 < w i)
      by_cases hcard : S.card ≤ Module.finrank ℝ E + 1
      · exact ⟨w, hw, hsum, fun _ h => h, hcard, rfl, le_rfl⟩
      · have hgt : Module.finrank ℝ E + 1 < S.card := Nat.lt_of_not_ge hcard
        let φ : (↥S → ℝ) →ₗ[ℝ] (ℝ × E) :=
          { toFun := fun c => (∑ i : S, c i, ∑ i : S, c i • x i.val)
            map_add' := fun c₁ c₂ => by
              ext
              · simp only [Prod.fst_add, Pi.add_apply, Finset.sum_add_distrib]
              · simp only [Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
            map_smul' := fun r c => by
              ext
              · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
                  Finset.mul_sum]
              · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
                  mul_smul, Finset.smul_sum] }
        have hnotinj : ¬ Function.Injective φ := by
          intro hinj
          have hle := LinearMap.finrank_le_finrank_of_injective hinj
          have hdom : Module.finrank ℝ (↥S → ℝ) = S.card := by
            rw [Module.finrank_pi ℝ, Fintype.card_coe]
          have hcod : Module.finrank ℝ (ℝ × E) = Module.finrank ℝ E + 1 := by
            rw [Module.finrank_prod, Module.finrank_self ℝ, add_comm]
          omega
        have hex_nz : ∃ c : ↥S → ℝ, c ≠ 0 ∧ φ c = 0 := by
          by_contra hno
          push Not at hno
          apply hnotinj
          intro c₁ c₂ hEq
          by_contra hne
          have hsub_ne : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
          have hsub_zero : φ (c₁ - c₂) = 0 := by rw [map_sub, hEq, sub_self]
          exact hno (c₁ - c₂) hsub_ne hsub_zero
        rcases hex_nz with ⟨c, hc_ne, hc_zero⟩
        have hc_sum : ∑ i : S, c i = 0 := congrArg Prod.fst hc_zero
        have hc_vec : ∑ i : S, c i • x i.val = 0 := congrArg Prod.snd hc_zero
        have hdir : ∃ d : ↥S → ℝ, d ≠ 0 ∧ (∑ i : S, d i) = 0 ∧
            (∑ i : S, d i • x i.val) = 0 ∧ 0 ≤ ∑ i : S, d i * b i.val := by
          by_cases hb : 0 ≤ ∑ i : S, c i * b i.val
          · exact ⟨c, hc_ne, hc_sum, hc_vec, hb⟩
          · refine ⟨-c, neg_ne_zero.mpr hc_ne, ?_, ?_, ?_⟩
            · simp only [Pi.neg_apply, Finset.sum_neg_distrib, hc_sum, neg_zero]
            · simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hc_vec, neg_zero]
            · have hneg : ∑ i : S, (-c i) * b i.val = -(∑ i : S, c i * b i.val) := by
                simp only [neg_mul, Finset.sum_neg_distrib]
              simp only [Pi.neg_apply, hneg]
              linarith
        rcases hdir with ⟨d, hd_ne, hd_sum, hd_vec, hd_rew⟩
        let negSet : Finset ↥S := Finset.univ.filter (fun i : ↥S => d i < 0)
        have hneg_ne : negSet.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hnn : ∀ i : ↥S, 0 ≤ d i := by
            intro i
            by_contra hlt
            have : i ∈ negSet :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_not_ge hlt⟩
            rw [hempty] at this
            simp only [Finset.notMem_empty] at this
          have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hd_sum
          apply hd_ne
          ext i
          exact hall0 i (Finset.mem_univ i)
        rcases Finset.exists_min_image negSet (fun i : ↥S => w i.val / (-d i)) hneg_ne with
          ⟨k, hk_mem, hk_min⟩
        have hk_neg : d k < 0 := (Finset.mem_filter.mp hk_mem).2
        have hk_pos : 0 < w k.val := (Finset.mem_filter.mp k.property).2
        have hdk_pos : 0 < -d k := by linarith
        let t : ℝ := w k.val / (-d k)
        have ht_pos : 0 < t := div_pos hk_pos hdk_pos
        let w' : I → ℝ := fun i => if hi : i ∈ S then w i + t * d ⟨i, hi⟩ else 0
        have hw'_nn : ∀ i, 0 ≤ w' i := by
          intro i
          dsimp only [w']
          split_ifs with hi
          · by_cases hdi : d ⟨i, hi⟩ < 0
            · have hi_mem : (⟨i, hi⟩ : ↥S) ∈ negSet :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdi⟩
              have hle : t ≤ w i / (-d ⟨i, hi⟩) := hk_min ⟨i, hi⟩ hi_mem
              have hdi_pos : 0 < -d ⟨i, hi⟩ := by linarith
              have hmul : t * (-d ⟨i, hi⟩) ≤ w i := (le_div_iff₀ hdi_pos).mp hle
              linarith
            · have hdi_nn : 0 ≤ d ⟨i, hi⟩ := le_of_not_gt hdi
              have htd : 0 ≤ t * d ⟨i, hi⟩ := mul_nonneg (le_of_lt ht_pos) hdi_nn
              linarith [hw i]
          · exact le_rfl
        have hw'_k : w' k.val = 0 := by
          dsimp only [w', t]
          rw [dif_pos k.property]
          have hne : d k ≠ 0 := ne_of_lt hk_neg
          have hcancel : w k.val / (-d k) * d k = -w k.val := by
            rw [div_neg, neg_mul, div_mul_cancel₀ _ hne]
          linarith
        have hw'_zero_of : ∀ i, w i = 0 → w' i = 0 := by
          intro i hi
          have hnot : i ∉ S := by
            intro hm'
            have hpos : 0 < w i := (Finset.mem_filter.mp hm').2
            linarith
          dsimp only [w']
          rw [dif_neg hnot]
        have hw_zero_outside : ∀ i, i ∉ S → w i = 0 := by
          intro i hi
          by_contra hne
          have hpos : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hne)
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
        have hsum_w'_eq : ∑ i : I, w' i = ∑ i : S, (w i.val + t * d i) := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · rw [← Finset.sum_coe_sort S]
            refine Finset.sum_congr rfl ?_
            intro i _
            dsimp only [w']
            rw [dif_pos i.property]
          · intro i _ hi
            dsimp only [w']
            rw [dif_neg hi]
        have hsum_w_eq : ∑ i : I, w i = ∑ i : S, w i.val := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · rw [← Finset.sum_coe_sort S]
          · intro i _ hi
            exact hw_zero_outside i hi
        have hw'_sum : ∑ i : I, w' i = 1 := by
          rw [hsum_w'_eq, Finset.sum_add_distrib, ← Finset.mul_sum, hd_sum, mul_zero, add_zero,
            ← hsum_w_eq, hsum]
        have hvec_w'_eq : ∑ i : I, w' i • x i = ∑ i : S, (w i.val + t * d i) • x i.val := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · rw [← Finset.sum_coe_sort S]
            refine Finset.sum_congr rfl ?_
            intro i _
            dsimp only [w']
            rw [dif_pos i.property]
          · intro i _ hi
            dsimp only [w']
            rw [dif_neg hi, zero_smul]
        have hvec_w_eq : ∑ i : I, w i • x i = ∑ i : S, w i.val • x i.val := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · rw [← Finset.sum_coe_sort S]
          · intro i _ hi
            rw [hw_zero_outside i hi, zero_smul]
        have hw'_vec : ∑ i : I, w' i • x i = ∑ i : I, w i • x i := by
          rw [hvec_w'_eq]
          simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hd_vec,
            smul_zero, add_zero, ← hvec_w_eq]
        have hrew_w'_eq : ∑ i : I, w' i * b i = ∑ i : S, (w i.val + t * d i) * b i.val := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · rw [← Finset.sum_coe_sort S]
            refine Finset.sum_congr rfl ?_
            intro i _
            dsimp only [w']
            rw [dif_pos i.property]
          · intro i _ hi
            dsimp only [w']
            rw [dif_neg hi, zero_mul]
        have hrew_w_eq : ∑ i : I, w i * b i = ∑ i : S, w i.val * b i.val := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · rw [← Finset.sum_coe_sort S]
          · intro i _ hi
            rw [hw_zero_outside i hi, zero_mul]
        have hw'_rew : ∑ i : I, w i * b i ≤ ∑ i : I, w' i * b i := by
          rw [hrew_w'_eq, hrew_w_eq]
          have hexp : ∑ i : S, (w i.val + t * d i) * b i.val =
              (∑ i : S, w i.val * b i.val) + t * (∑ i : S, d i * b i.val) := by
            simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          rw [hexp]
          linarith [mul_nonneg (le_of_lt ht_pos) hd_rew]
        have hsub : Finset.univ.filter (fun i => 0 < w' i) ⊂ S := by
          rw [Finset.ssubset_iff_subset_ne]
          constructor
          · intro i hi
            have hpos : 0 < w' i := (Finset.mem_filter.mp hi).2
            by_contra hnot
            dsimp only [w'] at hpos
            rw [dif_neg hnot] at hpos
            linarith
          · intro heq
            have hk_in : k.val ∈ Finset.univ.filter (fun i => 0 < w' i) := by
              rw [heq]; exact k.property
            have hpos : 0 < w' k.val := (Finset.mem_filter.mp hk_in).2
            linarith [hw'_k]
        have hlt : (Finset.univ.filter (fun i => 0 < w' i)).card < m := by
          rw [← hm]; exact Finset.card_lt_card hsub
        rcases ih _ hlt w' rfl hw'_nn hw'_sum with
          ⟨v, hv_nn, hv_sum, hv_zero, hv_card, hv_vec, hv_rew⟩
        refine ⟨v, hv_nn, hv_sum, ?_, hv_card, hv_vec.trans hw'_vec, hw'_rew.trans hv_rew⟩
        intro i hi
        exact hv_zero i (hw'_zero_of i hi)
  exact hmain _ w rfl hw hsum
