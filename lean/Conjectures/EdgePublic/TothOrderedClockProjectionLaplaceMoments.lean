import Mathlib

theorem Conjectures.EdgePublic.TothOrderedClockProjectionLaplaceMoments : (by
 classical
 exact (∀ (b m : ℕ) (Θ : Type) [MeasurableSpace Θ]
  (μ : Fin m → MeasureTheory.Measure Θ) [∀ j, MeasureTheory.IsProbabilityMeasure (μ j)]
  (v : Fin m → ℝ) (cl : Fin m → Fin b) (D : ℝ)
  (count : Fin m → Θ → ℕ) (idle : Fin m → Θ)
  (F : (Fin m → Θ) → ℝ) (M : ℝ),
  0 < D → 0 ≤ M → (∀ j, 0 ≤ v j) → Measurable F → (∀ ω, |F ω| ≤ M) →
  (∀ j x, count j x = 0 ↔ x = idle j) →
  (∀ j k, ((μ j) {x | count j x = k}).toReal =
    Real.exp (-v j)*(v j)^k/(Nat.factorial k : ℝ)) →
  let Ω := Fin m → Θ
  let ρ := MeasureTheory.Measure.pi μ
  let avg := fun (j : Fin m) (G : Ω → ℝ) (ω : Ω) =>
    ∫ y, G (Function.update ω j y) ∂(μ j)
  let cond := fun (B : Finset (Fin m)) (G : Ω → ℝ) (ω : Ω) =>
    ∫ z : Ω, G (fun j => if j ∈ B then ω j else z j) ∂ρ
  let diff := fun (A : Finset (Fin m)) (G : Ω → ℝ) (ω : Ω) =>
    ∑ B ∈ A.powerset, (-1:ℝ)^(A.card-B.card)*cond B G ω
  let var := ∫ ω, (F ω-∫ z, F z ∂ρ)^2 ∂ρ
  0 < var → (∫ ω, F ω ∂ρ) = 0 →
  let p := fun (A : Finset (Fin m)) => (∫ ω, (diff A F ω)^2 ∂ρ)/var
  let resCov := fun (A : Finset (Fin m)) =>
    ∫ ω, ∫ z : Ω, (F ω-∫ y, F y ∂ρ)*
      (F (fun j => if j ∈ A then z j else ω j)-∫ y, F y ∂ρ) ∂ρ ∂ρ
  (∀ (t : Fin b → ℝ), (∀ i, 0 ≤ t i) →
    (∑ A : Finset (Fin m),
      (∏ j ∈ A, (1-Real.exp (-(t (cl j)/D)))) *
      (∏ j ∈ (Finset.univ \ A), Real.exp (-(t (cl j)/D))) * resCov A / var) =
    ∑ A : Finset (Fin m), p A * Real.exp (-(∑ j ∈ A, t (cl j)/D))) ∧
  ∀ l : ℕ,
    ∑ A : Finset (Fin m), p A*((A.card.descFactorial l : ℕ) : ℝ) ≤
      (4:ℝ)^l*(M^2/var)*(∑ j, 2*v j)^l)) := by
  classical
  intro b m Θ _ μ _ v cl D count idle F M hD hM hv hF hFM hidle hcount Ω ρ avg cond diff var hvar hmean p resCov
  let R := fun A => resCov A / var
  have idem (m : ℕ) (A : Finset (Fin m)) (f : Finset (Fin m) → ℝ) :
      (∑ B ∈ A.powerset, (-1:ℝ)^(A.card-B.card) * ∑ C ∈ A.powerset,
        (-1:ℝ)^(A.card-C.card) * f (B ∩ C)) =
      ∑ B ∈ A.powerset, (-1:ℝ)^(A.card-B.card) * f B := by
    rw [Finset.sum_eq_single A]
    · simp only [Nat.sub_self, pow_zero, one_mul]
      refine Finset.sum_congr rfl ?_
      intro C hC
      rw [Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hC)]
    · intro B hB hne
      obtain ⟨i,hi,hin⟩ := Finset.not_subset.mp (show ¬ A ⊆ B from
        fun h => hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hB) h))
      suffices hzero : (∑ C ∈ A.powerset, (-1:ℝ)^(A.card-C.card) * f (B ∩ C)) = 0 by
        rw [hzero, mul_zero]
      have dec := Finset.sum_powerset_insert (Finset.notMem_erase i A)
        (fun C => (-1:ℝ)^(A.card-C.card) * f (B ∩ C))
      rw [Finset.insert_erase hi] at dec
      rw [dec, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro C hC
      have hCA := Finset.mem_powerset.mp hC
      have ni := Finset.notMem_mono hCA (Finset.notMem_erase i A)
      have lt : C.card < A.card :=
        lt_of_le_of_lt (Finset.card_le_card hCA) (Finset.card_erase_lt_of_mem hi)
      have eq : B ∩ insert i C = B ∩ C := by
        ext j
        by_cases h : j = i
        · simp [h,hin]
        · simp [h]
      rw [eq, Finset.card_insert_of_notMem ni]
      conv_lhs => rw [show A.card-C.card = A.card-(C.card+1)+1 by omega, pow_succ]
      ring
    · simp
  have hp : ∀ A : Finset (Fin m), p A = ∑ B ∈ A.powerset,
      (-1:ℝ)^(A.card-B.card) * R (Finset.univ \ B) := open MeasureTheory in by
    let mix (A : Finset (Fin m)) (x y : Ω) : Ω := fun i => if i ∈ A then x i else y i
    have hm (A : Finset (Fin m)) : Measurable (fun z : Ω × Ω => mix A z.1 z.2) := by
      apply measurable_pi_iff.mpr
      intro i
      by_cases hi : i ∈ A
      · simp only [mix, if_pos hi]
        exact (measurable_pi_apply i).comp measurable_fst
      · simp only [mix, if_neg hi]
        exact (measurable_pi_apply i).comp measurable_snd
    have pres (A : Finset (Fin m)) : MeasurePreserving
        (fun z : Ω × Ω => (mix A z.1 z.2, mix A z.2 z.1)) (ρ.prod ρ) (ρ.prod ρ) := by
      let σ (i : Fin m) : Θ × Θ → Θ × Θ := if i ∈ A then id else Prod.swap
      have hi (i : Fin m) : MeasurePreserving (σ i) ((μ i).prod (μ i)) ((μ i).prod (μ i)) := by
        unfold σ
        split
        · exact MeasurePreserving.id _
        · exact Measure.measurePreserving_swap
      have he := measurePreserving_arrowProdEquivProdArrow Θ Θ (Fin m) μ μ
      have hh := he.comp ((measurePreserving_pi _ _ hi).comp (MeasurePreserving.symm _ he))
      convert hh using 1
      funext z
      apply Prod.ext <;> funext i
      · change (if i ∈ A then z.1 i else z.2 i) = (σ i (z.1 i,z.2 i)).1
        by_cases h : i ∈ A <;> simp [σ,h]
      · change (if i ∈ A then z.2 i else z.1 i) = (σ i (z.1 i,z.2 i)).2
        by_cases h : i ∈ A <;> simp [σ,h]
    have exchange (A : Finset (Fin m)) (g : Ω × Ω → ℝ) (hg : Measurable g)
        (c : ℝ) (hc : ∀ z, |g z| ≤ c) :
        (∫ x, ∫ y, g (mix A x y, mix A y x) ∂ρ ∂ρ) =
        ∫ x, ∫ y, g (x,y) ∂ρ ∂ρ := by
      let τ := fun z : Ω × Ω => (mix A z.1 z.2, mix A z.2 z.1)
      have ht : MeasurePreserving τ (ρ.prod ρ) (ρ.prod ρ) := pres A
      have hg1 : Integrable g (ρ.prod ρ) := Integrable.of_bound hg.aestronglyMeasurable c
        (Filter.Eventually.of_forall fun z => by simpa using hc z)
      have hg2 : Integrable (g ∘ τ) (ρ.prod ρ) :=
        Integrable.of_bound (hg.comp ht.measurable).aestronglyMeasurable c
          (Filter.Eventually.of_forall fun z => by simpa using hc (τ z))
      have h := integral_map (μ := ρ.prod ρ) ht.measurable.aemeasurable hg.aestronglyMeasurable
      rw [ht.map_eq] at h
      exact (integral_prod (g ∘ τ) hg2).symm.trans (h.symm.trans (integral_prod g hg1))
    have mc (A : Finset (Fin m)) : Measurable (cond A F) := by
      have h : StronglyMeasurable (Function.uncurry (fun x y : Ω => F (mix A x y))) :=
        (hF.comp (hm A)).stronglyMeasurable
      exact (StronglyMeasurable.integral_prod_right (ν := ρ) h).measurable
    have bc (A : Finset (Fin m)) (x : Ω) : |cond A F x| ≤ M := by
      have h := norm_integral_le_of_norm_le_const (μ := ρ) (f := fun y => F (mix A x y))
        (C := M) (Filter.Eventually.of_forall fun y => by simpa using hFM (mix A x y))
      simpa [cond,mix] using h
    have comp (B C : Finset (Fin m)) (x : Ω) :
        cond B (cond C F) x = cond (B ∩ C) F x := by
      have h := exchange C (fun z => F (mix (B ∩ C) x z.1))
        (hF.comp ((hm _).comp (measurable_const.prodMk measurable_fst))) M
        (fun _ => hFM _)
      have e (y z : Ω) : mix (B ∩ C) x (mix C y z) = mix C (mix B x y) z := by
        funext i
        by_cases h1 : i ∈ B <;> by_cases h2 : i ∈ C <;> simp [mix,h1,h2]
      simp only [e, integral_const, probReal_univ, one_smul] at h
      exact h
    have ip (B C : Finset (Fin m)) :
        (∫ x, cond B F x * cond C F x ∂ρ) = resCov (Finset.univ \ (B ∩ C)) := by
      have h := exchange B (fun z => F z.1 * cond C F (mix B z.1 z.2))
        ((hF.comp measurable_fst).mul ((mc C).comp (hm B))) (M * M)
        (fun z => by rw [abs_mul]; exact mul_le_mul (hFM _) (bc C _) (abs_nonneg _) hM)
      have e (x y : Ω) : mix B (mix B x y) (mix B y x) = x := by
        funext i
        by_cases hi : i ∈ B <;> simp [mix,hi]
      simp only [e, integral_mul_const, integral_const_mul] at h
      change (∫ x, cond B F x * cond C F x ∂ρ) = ∫ x, F x * cond B (cond C F) x ∂ρ at h
      rw [h]
      unfold resCov
      simp only [hmean, sub_zero, integral_const_mul, comp, Finset.mem_sdiff,
        Finset.mem_univ, true_and, ite_not]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      exact (integral_const_mul (μ := ρ) (F x) (fun y => F (mix (B ∩ C) x y))).symm
    have intp (B C : Finset (Fin m)) :
        Integrable (fun x => cond B F x * cond C F x) ρ := by
      refine Integrable.of_bound ((mc B).mul (mc C)).aestronglyMeasurable (M*M) ?_
      exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (bc B _) (bc C _) (abs_nonneg _) hM
    intro A
    let w (B : Finset (Fin m)) := (-1:ℝ)^(A.card-B.card)
    let g (B C : Finset (Fin m)) (x : Ω) := w B * (w C * (cond B F x * cond C F x))
    have gi (B C) : Integrable (g B C) ρ := ((intp B C).const_mul (w C)).const_mul (w B)
    have eg (x : Ω) : (diff A F x)^2 =
        ∑ B ∈ A.powerset, ∑ C ∈ A.powerset, g B C x := by
      change (∑ B ∈ A.powerset, w B * cond B F x)^2 = _
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun C _ => by unfold g; ring
    change (∫ x, (diff A F x)^2 ∂ρ) / var = _
    simp_rw [eg]
    rw [integral_finsetSum _ (fun B _ => integrable_finsetSum _ fun C _ => gi B C)]
    have aux (B : Finset (Fin m)) :
        (∫ x, ∑ C ∈ A.powerset, g B C x ∂ρ) = ∑ C ∈ A.powerset, ∫ x, g B C x ∂ρ :=
      integral_finsetSum _ fun C _ => gi B C
    refine Eq.trans ?_ (idem m A (fun B => R (Finset.univ \ B)))
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun B _ => ?_
    change (∫ x, ∑ C ∈ A.powerset, g B C x ∂ρ) / var = _
    rw [aux, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    unfold g
    rw [integral_const_mul, integral_const_mul, ip, mul_div_assoc, mul_div_assoc]
  have hbound : ∀ S : Finset (Fin m), (∑ T ∈ S.powerset, (-1:ℝ)^T.card * R T) ≤ (4:ℝ)^S.card * M^2 / var * ∏ j ∈ S, 2 * v j := by
    intro S
    let V := Fin m → Θ × Θ
    let pairLaw := fun j => (μ j).prod (μ j)
    let η := MeasureTheory.Measure.pi pairLaw
    let H := fun j => ({idle j} : Set Θ) ×ˢ ({idle j} : Set Θ)
    let U := fun j => MeasureTheory.toMeasurable (pairLaw j) (H j)
    let G : Set V := (S : Set (Fin m)).pi (fun j => (U j)ᶜ)
    have hprob : η.real G ≤ ∏ j ∈ S, 2 * v j := by
      rw [MeasureTheory.measureReal_def, show η G = ∏ j ∈ S, pairLaw j ((U j)ᶜ) from
        MeasureTheory.Measure.pi_pi_finset pairLaw (fun j => (U j)ᶜ) S, ENNReal.toReal_prod]
      apply Finset.prod_le_prod₀
      · exact fun _ _ => ENNReal.toReal_nonneg
      intro j hj
      have h0 : (μ j).real {idle j} = Real.exp (-v j) := by
        have hh := hcount j 0
        simpa only [hidle, Set.setOf_eq_eq_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
          div_one,mul_one,MeasureTheory.measureReal_def] using hh
      change (pairLaw j).real (U j)ᶜ ≤ _
      rw [MeasureTheory.measureReal_compl (MeasureTheory.measurableSet_toMeasurable _ _),
        MeasureTheory.probReal_univ,MeasureTheory.measureReal_def,MeasureTheory.measure_toMeasurable,
        show pairLaw j (H j) = μ j {idle j} * μ j {idle j} from MeasureTheory.Measure.prod_prod _ _,
        ENNReal.toReal_mul]
      rw [MeasureTheory.measureReal_def] at h0
      rw [h0]
      nlinarith [Real.add_one_le_exp (-v j),sq_nonneg (Real.exp (-v j)-1)]
    have havoid : ∀ (A : Set V), MeasurableSet A →
        (∀ j ∈ S, ∀ z ∈ A, z j ∉ H j) → η.real A ≤ η.real G := by
      intro A hA ha
      have hj : ∀ j : Fin m, ∀ᵐ z ∂η, z ∈ A → j ∈ S → z j ∉ U j := by
        intro j
        by_cases h : j ∈ S
        · let slab := fun W : Set (Θ × Θ) => {z : V | z j ∈ W}
          have hs : ∀ W, η.real (slab W) = (pairLaw j).real W := by
            intro W
            have he : slab W = (({j} : Finset (Fin m)) : Set (Fin m)).pi (fun _ => W) := by
              ext z
              simp [slab,Set.mem_pi]
            rw [he,MeasureTheory.measureReal_def,MeasureTheory.Measure.pi_pi_finset,Finset.prod_singleton]
            rfl
          have hs' : slab (H j) ⊆ slab (U j) \ A :=
            fun z hz => ⟨MeasureTheory.subset_toMeasurable _ _ hz, fun hz' => ha j h z hz' hz⟩
          have hle := MeasureTheory.measureReal_mono (μ := η) hs'
          have hsum := MeasureTheory.measureReal_inter_add_sdiff (μ := η) (s := slab (U j)) hA
          have heq : η.real (slab (U j)) = η.real (slab (H j)) := by
            rw [hs,hs,MeasureTheory.measureReal_def,MeasureTheory.measure_toMeasurable]
            rfl
          have hz : η (slab (U j) ∩ A) = 0 := by
            apply (MeasureTheory.measureReal_eq_zero_iff _).mp
            · linarith [MeasureTheory.measureReal_nonneg (μ := η) (s := slab (U j) ∩ A)]
            · exact MeasureTheory.measure_ne_top _ _
          rw [MeasureTheory.ae_iff]
          exact MeasureTheory.measure_mono_null (fun z hz' => by
            simp only [Set.mem_setOf_eq,not_forall,exists_prop,not_not] at hz'
            exact ⟨hz'.2.2,hz'.1⟩) hz
        · exact Filter.Eventually.of_forall fun _ _ hj => (h hj).elim
      apply ENNReal.toReal_mono (MeasureTheory.measure_ne_top η G)
      apply MeasureTheory.measure_mono_ae
      filter_upwards [MeasureTheory.ae_all_iff.mpr hj] with z hz hza
      exact fun j hj => hz j hza hj


    let f := fun (T : Finset (Fin m)) (z : Ω × Ω) =>
      F z.1 * F (fun j => if j ∈ T then z.2 j else z.1 j)
    have hf : ∀ T, Measurable (f T) := by
      intro T
      refine (hF.comp measurable_fst).mul (hF.comp (Measurable.of_eval fun j => ?_))
      by_cases hj : j ∈ T
      · simp only [if_pos hj]
        exact (measurable_pi_apply j).comp measurable_snd
      · simp only [if_neg hj]
        exact (measurable_pi_apply j).comp measurable_fst
    have hfM : ∀ T z, ‖f T z‖ ≤ M^2 := by
      intro T z
      rw [Real.norm_eq_abs]
      dsimp only [f]
      rw [abs_mul,pow_two]
      exact mul_le_mul (hFM _) (hFM _) (abs_nonneg _) hM
    have hfi : ∀ T, MeasureTheory.Integrable (f T) (ρ.prod ρ) := fun T =>
      (MeasureTheory.integrable_const _).mono' (hf T).aestronglyMeasurable
        (Filter.Eventually.of_forall (hfM T))
    let e := MeasurableEquiv.arrowProdEquivProdArrow Θ Θ (Fin m)
    have he : MeasureTheory.MeasurePreserving e η (ρ.prod ρ) :=
      MeasureTheory.measurePreserving_arrowProdEquivProdArrow Θ Θ (Fin m) μ μ
    have heq : ∀ T, resCov T = ∫ z, f T (e z) ∂η := by
      intro T
      rw [he.integral_comp e.measurableEmbedding (f T),MeasureTheory.integral_prod _ (hfi T)]
      simp only [resCov,hmean,sub_zero,f]
      rfl
    let g := fun (z : V) => ∑ T ∈ S.powerset, (-1:ℝ)^T.card * f T (e z)
    have hg : Measurable g :=
      Finset.measurable_sum _ (fun T _ => measurable_const.mul ((hf T).comp he.measurable))
    have hgeq : ∑ T ∈ S.powerset, (-1:ℝ)^T.card * R T = (∫ z, g z ∂η)/var := by
      dsimp only [g]
      rw [MeasureTheory.integral_finsetSum]
      · rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun T _ => by
          dsimp only [R]
          rw [MeasureTheory.integral_const_mul,heq,mul_div_assoc]
      · intro T hT
        have hh : MeasureTheory.Integrable (fun z => f T (e z)) η :=
          (MeasureTheory.integrable_const (M^2)).mono' ((hf T).comp he.measurable).aestronglyMeasurable
            (Filter.Eventually.of_forall fun z => hfM T (e z))
        exact hh.const_mul _
    have hgzero : ∀ j ∈ S, ∀ z : V, z j ∈ H j → g z = 0 := by
      intro j hj z hz
      have hj' : (e z).1 j = (e z).2 j := hz.1.trans hz.2.symm
      have hsame : ∀ T : Finset (Fin m), f (insert j T) (e z) = f T (e z) := by
        intro T
        dsimp only [f]
        congr 2
        funext i
        by_cases h : i = j
        · subst i
          simp [hj']
        · simp [h]
      dsimp only [g]
      rw [← Finset.insert_erase hj,Finset.sum_powerset_insert (Finset.notMem_erase _ _),← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro T hT
      have hnot : j ∉ T := fun hh => Finset.notMem_erase _ _ (Finset.mem_powerset.mp hT hh)
      rw [hsame,Finset.card_insert_of_notMem hnot,pow_succ]
      ring
    have hgM : ∀ z, ‖g z‖ ≤ (4:ℝ)^S.card * M^2 := by
      intro z
      dsimp only [g]
      refine le_trans (norm_sum_le _ _) ?_
      calc
        _ ≤ ∑ _T ∈ S.powerset, M^2 := by
          apply Finset.sum_le_sum
          intro T _
          rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
          exact hfM T _
        _ = (2:ℝ)^S.card * M^2 := by simp [Finset.card_powerset]
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (sq_nonneg _)
    let A := {z : V | g z ≠ 0}
    have ha : MeasurableSet A := (measurableSet_eq_fun hg measurable_const).compl
    have hma : η.real A ≤ ∏ j ∈ S, 2 * v j :=
      (havoid A ha fun j hj z hz h => hz (hgzero j hj z h)).trans hprob
    have hmass : (∫ z, g z ∂η) ≤ (4:ℝ)^S.card * M^2 * ∏ j ∈ S, 2 * v j := by
      rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := A)
        (f := g) (fun z hz => not_ne_iff.mp hz)]
      refine le_trans (le_abs_self _) ?_
      rw [← Real.norm_eq_abs]
      refine le_trans (MeasureTheory.norm_integral_le_of_norm_le_const
        (Filter.Eventually.of_forall hgM)) ?_
      rw [MeasureTheory.measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter]
      exact mul_le_mul_of_nonneg_left hma (by positivity)
    rw [hgeq,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hmass hvar.le
  have clock_discrete (m : ℕ) (v : Fin m → ℝ) (M var : ℝ)
      (p R : Finset (Fin m) → ℝ) (hv : ∀ j, 0 ≤ v j)
      (hp : ∀ A, p A = ∑ B ∈ A.powerset, (-1:ℝ)^(A.card-B.card) * R (Finset.univ \ B))
      (hbound : ∀ D : Finset (Fin m), (∑ A ∈ D.powerset, (-1:ℝ)^A.card * R A) ≤
        (4:ℝ)^D.card * M^2/var * ∏ i ∈ D, 2*v i) (hvar : 0 < var) :
      (∀ w : Fin m → ℝ,
        (∑ A : Finset (Fin m), (∏ i ∈ A, (1-w i)) * (∏ i ∈ Finset.univ \ A, w i) * R A) =
        ∑ A, p A * ∏ i ∈ A, w i) ∧
      ∀ l : ℕ, (∑ A : Finset (Fin m), p A * (A.card.descFactorial l : ℝ)) ≤
        (4:ℝ)^l * (M^2/var) * (∑ j, 2*v j)^l := by
    have compl (B : Finset (Fin m)) :
        Finset.univ \ (Finset.univ \ B) = B := by ext; simp
    have whole : (Finset.univ : Finset (Fin m)).powerset = Finset.univ := by ext; simp
    have kernel (A : Finset (Fin m)) :
        p A = ∑ B : Finset (Fin m),
          (∏ i ∈ A, if i ∈ B then (1:ℝ) else -1) *
          (∏ i ∈ Finset.univ \ A, if i ∉ B then (1:ℝ) else 0) * R (Finset.univ \ B) := by
      have split : A.powerset = Finset.univ.filter (fun B => B ⊆ A) := by ext; simp
      rw [hp, split, Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro B _
      have iff : (∀ i ∈ Finset.univ \ A, i ∉ B) ↔ B ⊆ A := by
        constructor
        · intro h i hi
          by_contra bad
          exact h i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,bad⟩) hi
        · exact fun h i hi hb => (Finset.mem_sdiff.mp hi).2 (h hb)
      rw [Finset.prod_boole]
      simp only [iff]
      by_cases hb : B ⊆ A
      · rw [if_pos hb, if_pos hb, mul_one, Finset.prod_ite]
        have ff : A.filter (fun i => i ∉ B) = A \ B := by ext; simp
        rw [ff, Finset.prod_const_one, one_mul, Finset.prod_const, Finset.card_sdiff_of_subset hb]
      · rw [if_neg hb, if_neg hb, mul_zero, zero_mul]
    have lap (w : Fin m → ℝ) :
        (∑ A : Finset (Fin m), (∏ i ∈ A, (1-w i)) * (∏ i ∈ Finset.univ \ A, w i) * R A) =
        ∑ A, p A * ∏ i ∈ A, w i := by
      simp_rw [kernel, Finset.sum_mul]
      rw [Finset.sum_comm]
      symm
      refine Finset.sum_bij' (fun B _ => Finset.univ \ B) (fun A _ => Finset.univ \ A)
        (by simp) (by simp) (fun B _ => compl B) (fun A _ => compl A) ?_
      intro B _
      rw [compl]
      let f (i : Fin m) := (if i ∈ B then (1:ℝ) else -1) * w i
      let g (i : Fin m) := if i ∉ B then (1:ℝ) else 0
      have ar : (∏ i, (f i + g i)) = (∏ i ∈ Finset.univ \ B, (1-w i)) * (∏ i ∈ B, w i) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ B)]
        congr 1
        · refine Finset.prod_congr rfl ?_
          intro i hi
          simp [f,g,(Finset.mem_sdiff.mp hi).2,sub_eq_add_neg,add_comm]
        · refine Finset.prod_congr rfl ?_
          intro i hi
          simp [f,g,hi]
      rw [← ar, Finset.prod_add, whole, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro A _
      dsimp [f,g]
      rw [Finset.prod_mul_distrib]
      ring
    refine ⟨lap, ?_⟩
    intro l
    have dual (B : Finset (Fin m)) :
        R B = ∑ A, p A * ∏ i ∈ B, if i ∉ A then (1:ℝ) else 0 := by
      let w (i : Fin m) := if i ∉ B then (1:ℝ) else 0
      have h := lap w
      rw [Finset.sum_eq_single B] at h
      · have a : (∏ i ∈ B, (1-w i)) = 1 := Finset.prod_eq_one (by intro i hi; simp [w, hi])
        have b : (∏ i ∈ Finset.univ \ B, w i) = 1 := Finset.prod_eq_one (by
          intro i hi; simp [w, (Finset.mem_sdiff.mp hi).2])
        rw [a,b,one_mul,one_mul] at h
        rw [h]
        refine Finset.sum_congr rfl ?_
        intro A _
        dsimp [w]
        rw [Finset.prod_boole,Finset.prod_boole]
        have iff : (∀ i ∈ A, i ∉ B) ↔ ∀ i ∈ B, i ∉ A :=
          ⟨fun h i hi ha => h i ha hi, fun h i hi ha => h i ha hi⟩
        by_cases hdis : ∀ i ∈ B, i ∉ A <;> simp [iff,hdis]
      · intro A _ hne
        by_cases ha : A ⊆ B
        · obtain ⟨i,hi,hj⟩ := Finset.not_subset.mp (show ¬ B ⊆ A from
            fun t => hne (Finset.Subset.antisymm ha t))
          have h1 : (∏ i ∈ Finset.univ \ A, w i) = 0 :=
            Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,hj⟩) (by simp [w,hi])
          rw [h1,mul_zero,zero_mul]
        · obtain ⟨i,hi,hj⟩ := Finset.not_subset.mp ha
          have h0 : (∏ i ∈ A, (1-w i)) = 0 := Finset.prod_eq_zero hi (by simp [w,hj])
          rw [h0,zero_mul,zero_mul]
      · simp
    have lower (D : Finset (Fin m)) :
        (∑ A, p A * (if D ⊆ A then (1:ℝ) else 0)) ≤
        (4:ℝ)^D.card * M^2/var * ∏ i ∈ D, 2*v i := by
      apply le_trans _ (hbound D)
      apply le_of_eq
      simp_rw [dual, Finset.mul_sum]
      rw [Finset.sum_comm (s := D.powerset)]
      refine Finset.sum_congr rfl ?_
      intro A _
      let z (i : Fin m) := (-1:ℝ) * (if i ∉ A then 1 else 0)
      have ar : (∏ i ∈ D, (1 + z i)) = if D ⊆ A then (1:ℝ) else 0 := by
        have eq : (∏ i ∈ D, (1 + z i)) = ∏ i ∈ D, if i ∈ A then (1:ℝ) else 0 := by
          refine Finset.prod_congr rfl ?_
          intro i _
          by_cases hi : i ∈ A <;> simp [z, hi]
        rw [eq,Finset.prod_boole]
        rfl
      rw [← ar, Finset.prod_one_add, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro B _
      dsimp [z]
      rw [Finset.prod_mul_distrib,Finset.prod_const]
      ring
    have binom (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
        x^(n+1) + ((n:ℝ)+1)*y*x^n ≤ (y+x)^(n+1) := by
      induction n with
      | zero => simp [add_comm]
      | succ n ih =>
        calc
          _ ≤ (x^(n+1) + ((n:ℝ)+1)*y*x^n) * (y+x) := by
            have z : 0 ≤ ((n:ℝ)+1)*y^2*x^n := by positivity
            push_cast
            rw [pow_succ x (n+1),pow_succ x n]
            linarith only [z]
          _ ≤ (y+x)^(n+1) * (y+x) := mul_le_mul_of_nonneg_right ih (by positivity)
          _ = _ := by rw [pow_succ (y+x) (n+1)]
    let y (i : Fin m) := 2 * v i
    have hy (i : Fin m) : 0 ≤ y i := mul_nonneg (by norm_num) (hv i)
    have elementary (s : Finset (Fin m)) (n : ℕ) :
        (n.factorial:ℝ) * (∑ D ∈ s.powersetCard n, ∏ i ∈ D, y i) ≤ (∑ i ∈ s, y i)^n := by
      induction s using Finset.induction_on generalizing n with
      | empty =>
        cases n with
        | zero => simp
        | succ n =>
          have hempty : (∅ : Finset (Fin m)).powersetCard (n+1) = ∅ := by
            ext D
            simp [Finset.mem_powersetCard]
            rintro rfl
            simp
          simp [hempty]
      | @insert a s ha ih =>
        cases n with
        | zero => simp
        | succ n =>
          have inj : Set.InjOn (insert a) (↑(s.powersetCard n) : Set (Finset (Fin m))) :=
            Finset.insert_erase_invOn.2.injOn.mono fun t ht =>
              Finset.notMem_mono (Finset.mem_powersetCard.mp ht).1 ha
          have disj : Disjoint (s.powersetCard (n+1)) ((s.powersetCard n).image (insert a)) := by
            rw [Finset.disjoint_left]
            intro D hD hg
            obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hg
            exact ha ((Finset.mem_powersetCard.mp hD).1 (Finset.mem_insert_self _ _))
          have eq : (∑ T ∈ s.powersetCard n, ∏ i ∈ insert a T, y i) =
              y a * (∑ T ∈ s.powersetCard n, ∏ i ∈ T, y i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro T ht
            rw [Finset.prod_insert (Finset.notMem_mono (Finset.mem_powersetCard.mp ht).1 ha)]
          rw [Finset.powersetCard_succ_insert ha, Finset.sum_union disj, Finset.sum_image inj,
            eq, Finset.sum_insert ha]
          apply le_trans _ (binom _ _ (Finset.sum_nonneg (fun i _ => hy i)) (hy a) n)
          rw [mul_add]
          refine add_le_add (ih (n+1)) ?_
          apply le_trans _ (mul_le_mul_of_nonneg_left (ih n)
            (show 0 ≤ ((n:ℝ)+1)*y a from mul_nonneg (by positivity) (hy a)))
          rw [Nat.factorial_succ]
          push_cast
          exact le_of_eq (by ring)
    let U := (Finset.univ : Finset (Fin m)).powersetCard l
    have swap (A : Finset (Fin m)) :
        (A.card.descFactorial l : ℝ) =
        (l.factorial:ℝ) * ∑ D ∈ U, if D ⊆ A then (1:ℝ) else 0 := by
      have filt : U.filter (fun D => D ⊆ A) = A.powersetCard l := by
        ext D
        simp [U,Finset.mem_powersetCard,and_comm]
      rw [← Finset.sum_filter,filt,Finset.sum_const,Finset.card_powersetCard,
        Nat.descFactorial_eq_factorial_mul_choose]
      simp
    let C := (4:ℝ)^l * (M^2/var)
    have C0 : 0 ≤ C := by dsimp [C]; positivity
    calc
      _ = (l.factorial:ℝ) * ∑ D ∈ U, ∑ A,
          p A * (if D ⊆ A then (1:ℝ) else 0) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro A _
        rw [swap, ← Finset.mul_sum]
        ring
      _ ≤ (l.factorial:ℝ) * ∑ D ∈ U, C * ∏ i ∈ D, y i := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by positivity)
        intro D hD
        have H := lower D
        have hcard : D.card = l := (Finset.mem_powersetCard.mp hD).2
        rw [hcard,mul_div_assoc] at H
        exact H
      _ = C * ((l.factorial:ℝ) * ∑ D ∈ U, ∏ i ∈ D, y i) := by
        rw [← Finset.mul_sum]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (elementary Finset.univ l) C0
  obtain ⟨lap, moments⟩ := clock_discrete m v M var p R hv hp hbound hvar
  refine ⟨?_, moments⟩
  intro t _
  simpa only [R, ← mul_div_assoc, ← Real.exp_sum, Finset.sum_neg_distrib]
    using lap (fun j => Real.exp (-(t (cl j)/D)))
