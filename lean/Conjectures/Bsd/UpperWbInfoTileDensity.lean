import Mathlib
import Conjectures.Bsd.ClosureUpperWaveBV1

theorem Conjectures.Bsd.UpperWbInfoTileDensity : (Conjectures.Bsd.UpperWaveBV1.WaveBInfoTileDensity) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Conjunct 1: Info.InfoMonoProp
    intro A α β hFin f g hfg
    classical
    have : Finite A := hFin
    by_cases hA : IsEmpty A
    · have hzero : ∀ {γ : Type} (k : A → γ), Conjectures.Bsd.HwCoreMega.Info.info k = 0 := by
        intro γ k
        simp [Conjectures.Bsd.HwCoreMega.Info.info, Conjectures.Bsd.HwCoreMega.Info.mass,
          Conjectures.Bsd.HwCoreMega.Info.prob]
      rw [hzero f, hzero g]
    · rw [not_isEmpty_iff] at hA
      let : Fintype A := Fintype.ofFinite A
      let Rf : Finset α := Finset.univ.image f
      let Rg : Finset β := Finset.univ.image g
      have hcard_pos : (0 : ℝ) < (Nat.card A : ℝ) := by
        have hpos : 0 < Nat.card A := Nat.card_pos
        exact_mod_cast hpos
      have hmass_eq : ∀ {γ : Type} (k : A → γ) (x : γ),
          Conjectures.Bsd.HwCoreMega.Info.mass k x =
            ((Finset.univ.filter (fun a : A => k a = x)).card : ℝ) / (Nat.card A : ℝ) := by
        intro γ k x
        simp only [Conjectures.Bsd.HwCoreMega.Info.mass, Conjectures.Bsd.HwCoreMega.Info.prob]
        congr 1
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hmass_zero : ∀ {γ : Type} (k : A → γ) (x : γ),
          x ∉ Finset.univ.image k → Conjectures.Bsd.HwCoreMega.Info.mass k x = 0 := by
        intro γ k x hx
        rw [hmass_eq]
        have hemp : Finset.univ.filter (fun a : A => k a = x) = ∅ := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          intro hka; exact hx (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, hka⟩)
        simp [hemp]
      have hinfo_sum : ∀ {γ : Type} (k : A → γ),
          Conjectures.Bsd.HwCoreMega.Info.info k =
            -∑ x ∈ Finset.univ.image k,
              Conjectures.Bsd.HwCoreMega.Info.mass k x *
                Real.log (Conjectures.Bsd.HwCoreMega.Info.mass k x) := by
        intro γ k
        simp only [Conjectures.Bsd.HwCoreMega.Info.info]
        congr 1
        refine tsum_eq_sum fun x hx => ?_
        rw [hmass_zero k x hx, zero_mul]
      rw [hinfo_sum f, hinfo_sum g, neg_le_neg_iff]
      have hmap_ex : ∀ j ∈ Rg, ∃ a : A, g a = j := fun j hj => by
        rcases Finset.mem_image.mp hj with ⟨a, _, rfl⟩
        exact ⟨a, rfl⟩
      let h : β → α := fun j => if hj : j ∈ Rg then f (hmap_ex j hj).choose else f hA.some
      have hh : ∀ a : A, h (g a) = f a := by
        intro a
        have hga : g a ∈ Rg := Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
        simp only [h, dite_eq_left hga]
        exact hfg _ _ (hmap_ex (g a) hga).choose_spec
      have hpart : Rg = Rf.biUnion (fun i => Rg.filter (fun j => h j = i)) := by
        ext j; constructor
        · intro hj
          rcases hmap_ex j hj with ⟨a, rfl⟩
          refine Finset.mem_biUnion.mpr ⟨f a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩, ?_⟩
          exact Finset.mem_filter.mpr ⟨hj, hh a⟩
        · intro hj
          rcases Finset.mem_biUnion.mp hj with ⟨_, _, hj'⟩
          exact (Finset.mem_filter.mp hj').1
      have hdisj : (Rf : Set α).PairwiseDisjoint (fun i => Rg.filter (fun j => h j = i)) := by
        intro i₁ _ i₂ _ hne
        refine Finset.disjoint_left.mpr fun j hj₁ hj₂ => hne ?_
        exact ((Finset.mem_filter.mp hj₁).2).symm.trans (Finset.mem_filter.mp hj₂).2
      have hsum_split :
          ∑ j ∈ Rg, Conjectures.Bsd.HwCoreMega.Info.mass g j *
              Real.log (Conjectures.Bsd.HwCoreMega.Info.mass g j) =
            ∑ i ∈ Rf, ∑ j ∈ Rg.filter (fun j => h j = i),
              Conjectures.Bsd.HwCoreMega.Info.mass g j *
                Real.log (Conjectures.Bsd.HwCoreMega.Info.mass g j) := by
        conv_lhs => rw [hpart]
        exact Finset.sum_biUnion hdisj
      rw [hsum_split]
      refine Finset.sum_le_sum fun i hi => ?_
      have hmass_sum :
          ∑ j ∈ Rg.filter (fun j => h j = i), Conjectures.Bsd.HwCoreMega.Info.mass g j =
            Conjectures.Bsd.HwCoreMega.Info.mass f i := by
        simp_rw [hmass_eq]
        rw [← Finset.sum_div]
        congr 1
        norm_cast
        have hfb : Finset.univ.filter (fun a : A => f a = i) =
            (Rg.filter (fun j => h j = i)).biUnion (fun j => Finset.univ.filter (fun a : A => g a = j)) := by
          ext a; constructor
          · intro ha
            have hfa : f a = i := (Finset.mem_filter.mp ha).2
            refine Finset.mem_biUnion.mpr ⟨g a, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩,
              (hh a).trans hfa⟩
          · intro ha
            rcases Finset.mem_biUnion.mp ha with ⟨j, hj, ha'⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
            rw [← hh a, (Finset.mem_filter.mp ha').2]
            exact (Finset.mem_filter.mp hj).2
        have hdj : ((Rg.filter (fun j => h j = i)) : Set β).PairwiseDisjoint
            (fun j => Finset.univ.filter (fun a : A => g a = j)) := by
          intro j₁ _ j₂ _ hne
          refine Finset.disjoint_left.mpr fun a ha₁ ha₂ => hne ?_
          exact ((Finset.mem_filter.mp ha₁).2).symm.trans (Finset.mem_filter.mp ha₂).2
        rw [hfb, Finset.card_biUnion hdj]
      have hterm_le : ∀ j ∈ Rg.filter (fun j => h j = i),
          Conjectures.Bsd.HwCoreMega.Info.mass g j *
              Real.log (Conjectures.Bsd.HwCoreMega.Info.mass g j) ≤
            Conjectures.Bsd.HwCoreMega.Info.mass g j *
              Real.log (Conjectures.Bsd.HwCoreMega.Info.mass f i) := by
        intro j hj
        have hnonneg_g : 0 ≤ Conjectures.Bsd.HwCoreMega.Info.mass g j := by
          rw [hmass_eq]
          exact div_nonneg (Nat.cast_nonneg _) hcard_pos.le
        have hpos_g : 0 < Conjectures.Bsd.HwCoreMega.Info.mass g j := by
          rw [hmass_eq]
          rcases hmap_ex j (Finset.mem_filter.mp hj).1 with ⟨a, ha⟩
          have hc : 0 < (Finset.univ.filter (fun x : A => g x = j)).card :=
            Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
          exact div_pos (by exact_mod_cast hc) hcard_pos
        have hle_fg : Conjectures.Bsd.HwCoreMega.Info.mass g j ≤
            Conjectures.Bsd.HwCoreMega.Info.mass f i := by
          rw [← hmass_sum]
          exact Finset.single_le_sum (fun x _ => by
            rw [hmass_eq]; exact div_nonneg (Nat.cast_nonneg _) hcard_pos.le) hj
        exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos_g hle_fg) hnonneg_g
      calc
        ∑ j ∈ Rg.filter (fun j => h j = i),
            Conjectures.Bsd.HwCoreMega.Info.mass g j *
              Real.log (Conjectures.Bsd.HwCoreMega.Info.mass g j)
            ≤ ∑ j ∈ Rg.filter (fun j => h j = i),
                Conjectures.Bsd.HwCoreMega.Info.mass g j *
                  Real.log (Conjectures.Bsd.HwCoreMega.Info.mass f i) :=
              Finset.sum_le_sum hterm_le
        _ = (∑ j ∈ Rg.filter (fun j => h j = i), Conjectures.Bsd.HwCoreMega.Info.mass g j) *
              Real.log (Conjectures.Bsd.HwCoreMega.Info.mass f i) := by
              rw [Finset.sum_mul]
        _ = Conjectures.Bsd.HwCoreMega.Info.mass f i *
              Real.log (Conjectures.Bsd.HwCoreMega.Info.mass f i) := by
              rw [hmass_sum]
  · -- Conjunct 2: Tile.CardIProp
    intro K _ _
    rw [← NumberField.RingOfIntegers.rank K,
      Module.finrank_eq_nat_card_basis (NumberField.RingOfIntegers.basis K),
      Nat.card_eq_fintype_card]
  · -- Conjunct 3: WinPhys.DensityStripProp
    have hinner_hasDeriv : ∀ (a : ℝ), 0 < a → ∀ y : ℝ,
        HasDerivAt (fun t : ℝ => t / (a ^ 2 * Real.sqrt (a ^ 2 + t ^ 2)))
          (1 / (a ^ 2 + y ^ 2) ^ (3 / 2 : ℝ)) y := by
      intro a ha y
      have hpos : 0 < a ^ 2 + y ^ 2 := by positivity
      have hspos : 0 < Real.sqrt (a ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hpos
      have hd1 : HasDerivAt (fun t : ℝ => a ^ 2 + t ^ 2) (2 * y) y := by
        simpa using (hasDerivAt_pow 2 y).const_add (a ^ 2)
      have hd2 : HasDerivAt (fun t : ℝ => Real.sqrt (a ^ 2 + t ^ 2))
          (2 * y / (2 * Real.sqrt (a ^ 2 + y ^ 2))) y := hd1.sqrt hpos.ne'
      have hd3 : HasDerivAt (fun t : ℝ => a ^ 2 * Real.sqrt (a ^ 2 + t ^ 2))
          (a ^ 2 * (2 * y / (2 * Real.sqrt (a ^ 2 + y ^ 2)))) y :=
        hd2.const_mul (a ^ 2)
      have hne : a ^ 2 * Real.sqrt (a ^ 2 + y ^ 2) ≠ 0 := by positivity
      have hd4 := (hasDerivAt_id y).div hd3 hne
      have heq_f : (fun t : ℝ => t / (a ^ 2 * Real.sqrt (a ^ 2 + t ^ 2))) =
          (id / fun t : ℝ => a ^ 2 * Real.sqrt (a ^ 2 + t ^ 2)) := rfl
      rw [heq_f]
      refine hd4.congr_deriv ?_
      have hpow : (a ^ 2 + y ^ 2) ^ (3 / 2 : ℝ) = (a ^ 2 + y ^ 2) * Real.sqrt (a ^ 2 + y ^ 2) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
          Real.sqrt_eq_rpow]
      rw [hpow]
      have hsq : Real.sqrt (a ^ 2 + y ^ 2) ^ 2 = a ^ 2 + y ^ 2 := Real.sq_sqrt hpos.le
      dsimp only [id]
      field_simp [hspos.ne', hpos.ne', ha.ne']
      rw [hsq]
      ring
    have hinner_tendsto_top : ∀ (a : ℝ), 0 < a →
        Filter.Tendsto (fun t : ℝ => t / (a ^ 2 * Real.sqrt (a ^ 2 + t ^ 2)))
          Filter.atTop (nhds (1 / a ^ 2)) := by
      intro a ha
      have heq : ∀ᶠ t : ℝ in Filter.atTop,
          t / (a ^ 2 * Real.sqrt (a ^ 2 + t ^ 2)) =
            (1 / a ^ 2) * (1 / Real.sqrt (a ^ 2 / t ^ 2 + 1)) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
        have hsq : Real.sqrt (a ^ 2 + t ^ 2) = t * Real.sqrt (a ^ 2 / t ^ 2 + 1) := by
          rw [show a ^ 2 + t ^ 2 = t ^ 2 * (a ^ 2 / t ^ 2 + 1) by field_simp [ht.ne'],
            Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
        rw [hsq]
        field_simp [ha.ne', ht.ne']
      refine Filter.Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
      have h0 : Filter.Tendsto (fun t : ℝ => a ^ 2 / t ^ 2) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have h1 : Filter.Tendsto (fun t : ℝ => Real.sqrt (a ^ 2 / t ^ 2 + 1))
          Filter.atTop (nhds 1) := by
        simpa using (h0.add (tendsto_const_nhds (x := (1 : ℝ)))).sqrt
      simpa using (tendsto_const_nhds (x := (a ^ 2)⁻¹)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).div h1 one_ne_zero)
    have hinner_tendsto_bot : ∀ (a : ℝ), 0 < a →
        Filter.Tendsto (fun t : ℝ => t / (a ^ 2 * Real.sqrt (a ^ 2 + t ^ 2)))
          Filter.atBot (nhds (-(1 / a ^ 2))) := by
      intro a ha
      have hcomp := (hinner_tendsto_top a ha).comp Filter.tendsto_neg_atBot_atTop
      have hneg := hcomp.neg
      refine Filter.Tendsto.congr (fun t => ?_) hneg
      simp only [Function.comp_apply, neg_sq, neg_div, neg_neg]
    have hinner_int : ∀ (a : ℝ), 0 < a →
        MeasureTheory.Integrable (fun y : ℝ => 1 / (a ^ 2 + y ^ 2) ^ (3 / 2 : ℝ))
          (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
      intro a ha
      have hdom : MeasureTheory.Integrable (fun y : ℝ => (1 / a ^ 3) * (1 + (y / a) ^ 2)⁻¹)
          (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
        (integrable_inv_one_add_sq.comp_div ha.ne').const_mul (1 / a ^ 3)
      refine hdom.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
      · refine Continuous.aestronglyMeasurable ?_
        have hpos_y : ∀ x : ℝ, 0 < a ^ 2 + x ^ 2 := fun x => by positivity
        exact continuous_const.div
          ((continuous_const.add (continuous_id.pow 2)).rpow_const fun x => Or.inl (hpos_y x).ne')
          (fun x => (Real.rpow_pos_of_pos (hpos_y x) _).ne')
      · rw [Real.norm_of_nonneg (by positivity)]
        have hpos : 0 < a ^ 2 + y ^ 2 := by positivity
        have hge : a ≤ Real.sqrt (a ^ 2 + y ^ 2) := by
          calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha.le).symm
            _ ≤ Real.sqrt (a ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
        have hpow : (a ^ 2 + y ^ 2) ^ (3 / 2 : ℝ) = (a ^ 2 + y ^ 2) * Real.sqrt (a ^ 2 + y ^ 2) := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
            Real.sqrt_eq_rpow]
        have hge2 : a * (a ^ 2 + y ^ 2) ≤ (a ^ 2 + y ^ 2) ^ (3 / 2 : ℝ) := by
          rw [hpow]; nlinarith
        have hinv : 1 / (a ^ 2 + y ^ 2) ^ (3 / 2 : ℝ) ≤ 1 / (a * (a ^ 2 + y ^ 2)) :=
          one_div_le_one_div_of_le (by positivity) hge2
        have heq : 1 / (a * (a ^ 2 + y ^ 2)) = (1 / a ^ 3) * (1 + (y / a) ^ 2)⁻¹ := by
          field_simp [ha.ne']
        exact hinv.trans_eq heq
    have hinner_val : ∀ (a : ℝ), 0 < a →
        (∫ y : ℝ, 1 / (a ^ 2 + y ^ 2) ^ (3 / 2 : ℝ)) = 2 / a ^ 2 := by
      intro a ha
      have h := MeasureTheory.integral_of_hasDerivAt_of_tendsto (hinner_hasDeriv a ha)
        (hinner_int a ha) (hinner_tendsto_bot a ha) (hinner_tendsto_top a ha)
      rw [h]; ring
    have hrho_eq : ∀ z : Conjectures.Bsd.HwCoreMega.WinPhys.Plane,
        Conjectures.Bsd.HwCoreMega.WinPhys.rho z =
          (1 / (2 * Real.pi)) * (1 / ((Real.sqrt (1 + z 0 ^ 2)) ^ 2 + z 1 ^ 2) ^ (3 / 2 : ℝ)) := by
      intro z
      simp only [Conjectures.Bsd.HwCoreMega.WinPhys.rho]
      rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + z 0 ^ 2)]
      ring
    have hrho_prod : ∀ p : ℝ × ℝ,
        Conjectures.Bsd.HwCoreMega.WinPhys.rho (![p.1, p.2]) =
          (1 / (2 * Real.pi)) * (1 / ((1 + p.1 ^ 2) + p.2 ^ 2) ^ (3 / 2 : ℝ)) := by
      intro p
      simp only [Conjectures.Bsd.HwCoreMega.WinPhys.rho, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have heq_vol : MeasureTheory.MeasurePreserving
        (MeasurableEquiv.finTwoArrow (α := ℝ))
        (MeasureTheory.volume : MeasureTheory.Measure (Fin 2 → ℝ))
        (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) :=
      MeasureTheory.volume_preserving_finTwoArrow ℝ
    have h_int_pair : MeasureTheory.Integrable
        (fun p : ℝ × ℝ => (1 / (2 * Real.pi)) * (1 / ((1 + p.1 ^ 2) + p.2 ^ 2) ^ (3 / 2 : ℝ)))
        (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) := by
      have hf_meas : MeasureTheory.AEStronglyMeasurable
          (fun p : ℝ × ℝ => (1 / (2 * Real.pi)) * (1 / ((1 + p.1 ^ 2) + p.2 ^ 2) ^ (3 / 2 : ℝ)))
          (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) := by
        refine Continuous.aestronglyMeasurable ?_
        have hpos_p : ∀ p : ℝ × ℝ, 0 < (1 + p.1 ^ 2) + p.2 ^ 2 := fun p => by positivity
        refine continuous_const.mul (continuous_const.div ?_
          (fun p => (Real.rpow_pos_of_pos (hpos_p p) _).ne'))
        exact ((continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2)).rpow_const
          (fun p => Or.inl (hpos_p p).ne')
      change MeasureTheory.Integrable
        (fun p : ℝ × ℝ => (1 / (2 * Real.pi)) * (1 / ((1 + p.1 ^ 2) + p.2 ^ 2) ^ (3 / 2 : ℝ)))
        (MeasureTheory.volume.prod MeasureTheory.volume)
      rw [MeasureTheory.integrable_prod_iff hf_meas]
      constructor
      · exact Filter.Eventually.of_forall fun x =>
          (hinner_int (Real.sqrt (1 + x ^ 2)) (by positivity)).congr
            (Filter.Eventually.of_forall fun y => by
              rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + x ^ 2)])
            |>.const_mul _
      · have hnorm_eq : ∀ x : ℝ,
            (∫ y : ℝ, ‖(1 / (2 * Real.pi)) * (1 / ((1 + x ^ 2) + y ^ 2) ^ (3 / 2 : ℝ))‖) =
              (1 / Real.pi) * (1 + x ^ 2)⁻¹ := by
          intro x
          have h1 : ∀ y : ℝ,
              ‖(1 / (2 * Real.pi)) * (1 / ((1 + x ^ 2) + y ^ 2) ^ (3 / 2 : ℝ))‖ =
                (1 / (2 * Real.pi)) * (1 / ((Real.sqrt (1 + x ^ 2)) ^ 2 + y ^ 2) ^ (3 / 2 : ℝ)) := by
            intro y
            rw [Real.norm_of_nonneg (by positivity), Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + x ^ 2)]
          simp_rw [h1, MeasureTheory.integral_const_mul,
            hinner_val (Real.sqrt (1 + x ^ 2)) (by positivity),
            Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + x ^ 2)]
          field_simp [Real.pi_ne_zero]
        simp_rw [hnorm_eq]
        exact integrable_inv_one_add_sq.const_mul _
    have h_int_rho : MeasureTheory.Integrable Conjectures.Bsd.HwCoreMega.WinPhys.rho
        (MeasureTheory.volume : MeasureTheory.Measure Conjectures.Bsd.HwCoreMega.WinPhys.Plane) := by
      have hcomp := (heq_vol.integrable_comp_emb
        (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding
        (g := fun p : ℝ × ℝ => (1 / (2 * Real.pi)) * (1 / ((1 + p.1 ^ 2) + p.2 ^ 2) ^ (3 / 2 : ℝ)))).mpr h_int_pair
      refine hcomp.congr (Filter.Eventually.of_forall fun z => ?_)
      simp only [Function.comp_apply, MeasurableEquiv.finTwoArrow_apply,
        Conjectures.Bsd.HwCoreMega.WinPhys.rho]
      ring
    refine ⟨h_int_rho, ?_⟩
    have hval_pair : (∫ p : ℝ × ℝ,
        (1 / (2 * Real.pi)) * (1 / ((1 + p.1 ^ 2) + p.2 ^ 2) ^ (3 / 2 : ℝ))) = 1 := by
      change (∫ p : ℝ × ℝ,
        (1 / (2 * Real.pi)) * (1 / ((1 + p.1 ^ 2) + p.2 ^ 2) ^ (3 / 2 : ℝ))
        ∂(MeasureTheory.volume.prod MeasureTheory.volume)) = 1
      rw [MeasureTheory.integral_prod _ h_int_pair]
      have hsub : ∀ x : ℝ,
          (∫ y : ℝ, (1 / (2 * Real.pi)) * (1 / ((1 + x ^ 2) + y ^ 2) ^ (3 / 2 : ℝ))) =
            (1 / Real.pi) * (1 + x ^ 2)⁻¹ := by
        intro x
        have h1 : ∀ y : ℝ,
            1 / ((1 + x ^ 2) + y ^ 2) ^ (3 / 2 : ℝ) =
              1 / ((Real.sqrt (1 + x ^ 2)) ^ 2 + y ^ 2) ^ (3 / 2 : ℝ) := by
          intro y; rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + x ^ 2)]
        rw [MeasureTheory.integral_const_mul]
        simp_rw [h1]
        rw [hinner_val (Real.sqrt (1 + x ^ 2)) (by positivity),
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + x ^ 2)]
        field_simp [Real.pi_ne_zero]
      simp_rw [hsub, MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq]
      field_simp [Real.pi_ne_zero]
    rw [← hval_pair]
    have hcomp_int := heq_vol.integral_comp
      (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding
      (g := fun p : ℝ × ℝ => (1 / (2 * Real.pi)) * (1 / ((1 + p.1 ^ 2) + p.2 ^ 2) ^ (3 / 2 : ℝ)))
    rw [← hcomp_int]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [MeasurableEquiv.finTwoArrow_apply, Conjectures.Bsd.HwCoreMega.WinPhys.rho]
    ring
