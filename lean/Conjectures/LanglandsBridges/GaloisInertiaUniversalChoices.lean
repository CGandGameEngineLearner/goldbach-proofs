import Mathlib

theorem Conjectures.LanglandsBridges.GaloisInertiaUniversalChoices : (by
  classical
  exact
    ∀ (F I : Type) [Field F] (U : Set I)
      (V : I → ValuationSubring (AlgebraicClosure F)),
      let G := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F
      let samePlace := fun (i : I) (A : ValuationSubring (AlgebraicClosure F)) =>
        ∀ x : F, Iff (algebraMap F (AlgebraicClosure F) x ∈ A)
          (algebraMap F (AlgebraicClosure F) x ∈ V i)
      let ram := fun (A : ValuationSubring (AlgebraicClosure F)) (g : G) =>
        ∀ x ∈ A, A.valuation (g x - x) < 1
      let S := {g : G | ∃ i ∈ U, ram (V i) g}
      let T := {g : G | ∃ i ∈ U, ∃ A, samePlace i A ∧ ram A g}
      (∀ i ∈ U, ∀ A, samePlace i A → ∃ h : G,
        (∀ x, Iff (x ∈ A) (h x ∈ V i)) ∧
        ∀ g : G, Iff (ram A g) (ram (V i) (h * g * h⁻¹))) ∧
      Subgroup.normalClosure S = Subgroup.normalClosure T) := by
  classical
  intro F I _ U V G samePlace ram S T
  have lt1 : ∀ (L : Type) [Field L] (A : ValuationSubring L) (z : L), A.valuation z < 1 ↔ z = 0 ∨ z⁻¹ ∉ A := by
    intro L _ A z
    by_cases hz : z = 0
    · rw [hz, map_zero]
      exact ⟨fun _ => Or.inl rfl, fun _ => zero_lt_one⟩
    · have h0 : 0 < A.valuation z := (Valuation.pos_iff _).2 hz
      rw [← A.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv₀ h0]
      exact ⟨Or.inr, fun h => h.resolve_left hz⟩
  have conj : ∀ (L : Type) [Field L] [Algebra F L] [IsGalois F L] (A V : ValuationSubring L),
      (∀ x : F, algebraMap F L x ∈ A ↔ algebraMap F L x ∈ V) → ∃ h : L ≃ₐ[F] L, ∀ x, x ∈ A ↔ h x ∈ V := by
    intro L _ _ _ A V hAV
    let Γ := L ≃ₐ[F] L
    let B : Subring L := ⨅ h : Γ, (A.toSubring.comap (h : L →+* L)) ⊓ (V.toSubring.comap (h : L →+* L))
    have hB : ∀ x, x ∈ B ↔ ∀ h : Γ, h x ∈ A ∧ h x ∈ V := fun x => Subring.mem_iInf
    have hBi : IsInvariantSubring Γ B := ⟨fun g x hx => (hB _).2 fun h => (hB x).1 hx (h * g)⟩
    let ιA : B →+* A := (B.subtype).codRestrict A fun x => ((hB _).1 x.2 1).1
    let ιV : B →+* V := (B.subtype).codRestrict V fun x => ((hB _).1 x.2 1).2
    let P : Ideal B := (IsLocalRing.maximalIdeal A).comap ιA
    let Q : Ideal B := (IsLocalRing.maximalIdeal V).comap ιV
    have hP : ∀ x : B, x ∈ P ↔ A.valuation x.val < 1 := fun x => A.valuation_lt_one_iff (ιA x)
    have hQ : ∀ x : B, x ∈ Q ↔ V.valuation x.val < 1 := fun x => V.valuation_lt_one_iff (ιV x)
    have : P.IsPrime := Ideal.comap_isPrime _ _
    have : Q.IsPrime := Ideal.comap_isPrime _ _
    letI : TopologicalSpace B := ⊥
    have : DiscreteTopology B := ⟨rfl⟩
    have : ContinuousSMul Γ B := by
      constructor
      rw [continuous_prod_of_discrete_right]
      intro b
      rw [continuous_discrete_rng]
      intro c
      rw [isOpen_iff_mem_nhds]
      intro g hg
      let E := IntermediateField.adjoin F {b.val}
      have hE : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
      have h1 : {u : Γ | g⁻¹ * u ∈ E.fixingSubgroup} ∈ nhds g := by
        refine (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds ?_
        change (E.fixingSubgroup : Set Γ) ∈ nhds (g⁻¹ * g)
        rw [inv_mul_cancel]
        exact E.fixingSubgroup_isOpen.mem_nhds E.fixingSubgroup.one_mem
      refine Filter.mem_of_superset h1 fun u hu => ?_
      have h2 := (IntermediateField.mem_fixingSubgroup_iff E _).1 hu b.val (IntermediateField.mem_adjoin_simple_self F b.val)
      change g.symm (u b.val) = b.val at h2
      have hg' : g • b = c := hg
      change u • b = c
      rw [← hg']
      exact Subtype.ext ((AlgEquiv.symm_apply_eq g).1 h2)
    have hund : P.under (FixedPoints.subalgebra ℤ B Γ) = Q.under (FixedPoints.subalgebra ℤ B Γ) := by
      refine Ideal.ext fun y => ?_
      change y.val ∈ P ↔ y.val ∈ Q
      rw [hP, hQ, lt1, lt1]
      obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) y.val.val).2
        (fun f => congrArg Subtype.val (y.2 f))
      rw [← hc, ← map_inv₀, hAV]
    obtain ⟨h, hh⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := FixedPoints.subalgebra ℤ B Γ) (G := Γ) P Q hund
    have hPQ : ∀ x : B, x ∈ P ↔ h • x ∈ Q := by
      intro x
      rw [hh]
      exact Ideal.smul_mem_pointwise_smul_iff.symm
    have hfrac : ∀ x : L, ∃ b : L, b ∈ B ∧ x * b ∈ B ∧ (¬ A.valuation b < 1 ∨ ¬ A.valuation (x * b) < 1) := by
      intro x
      have hq0 : minpoly F x ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
      obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (minpoly F x).support
        (fun j => A.valuation (algebraMap F L ((minpoly F x).coeff j))) (Polynomial.support_nonempty.2 hq0)
      have hcj : (minpoly F x).coeff j ≠ 0 := Polynomial.mem_support_iff.1 hj
      let p := Polynomial.C ((minpoly F x).coeff j)⁻¹ * minpoly F x
      have hpj : p.coeff j = 1 := by
        rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hcj]
      have hpA : ∀ i, algebraMap F L (p.coeff i) ∈ A := by
        intro i
        rw [← A.valuation_le_one_iff, Polynomial.coeff_C_mul, map_mul, map_mul, map_inv₀, map_inv₀]
        by_cases hi : i ∈ (minpoly F x).support
        · have hv0 : 0 < A.valuation (algebraMap F L ((minpoly F x).coeff j)) :=
            (Valuation.pos_iff _).2 ((map_ne_zero _).2 hcj)
          rw [inv_mul_le_one₀ hv0]
          exact hmax i hi
        · rw [Polynomial.notMem_support_iff.1 hi, map_zero, map_zero, mul_zero]
          exact zero_le_one
      let b := fun n : ℕ => Polynomial.aeval x (Polynomial.divX^[n] p)
      have hcoef : ∀ n i, (Polynomial.divX^[n] p).coeff i = p.coeff (i + n) := by
        intro n
        induction n with
        | zero => exact fun _ => rfl
        | succ n ih =>
          intro i
          rw [Function.iterate_succ_apply', Polynomial.coeff_divX, ih, add_right_comm, add_assoc]
      have hb : ∀ n, b n = x * b (n+1) + algebraMap F L (p.coeff n) := by
        intro n
        have h1 := congrArg (Polynomial.aeval x) (Polynomial.divX_mul_X_add (Polynomial.divX^[n] p))
        rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hcoef, zero_add, ← Function.iterate_succ_apply' Polynomial.divX] at h1
        rw [mul_comm]
        exact h1.symm
      have hb0 : b 0 = 0 := by
        change Polynomial.aeval x p = 0
        rw [map_mul, minpoly.aeval, mul_zero]
      have hbN : b (p.natDegree + 1) = 0 := by
        have : Polynomial.divX^[p.natDegree + 1] p = 0 := by
          refine Polynomial.ext fun i => ?_
          rw [hcoef, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_zero]
        change Polynomial.aeval x _ = 0
        rw [this, map_zero]
      have hbig : ∀ n, p.natDegree + 1 ≤ n → b n = 0 := by
        intro n hn
        have : Polynomial.divX^[n] p = 0 := by
          refine Polynomial.ext fun i => ?_
          rw [hcoef, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_zero]
        change Polynomial.aeval x _ = 0
        rw [this, map_zero]
      have key : ∀ (W : ValuationSubring L) (h : Γ), (∀ i, algebraMap F L (p.coeff i) ∈ W) →
          ∀ n, h (b n) ∈ W ∧ h (x * b n) ∈ W := by
        intro W h hW
        have hstep : ∀ n, h (b n) = h x * h (b (n+1)) + algebraMap F L (p.coeff n) := by
          intro n
          rw [hb n, map_add, map_mul, AlgEquiv.commutes]
        rcases W.mem_or_inv_mem (h x) with hx | hx
        · have h1 : ∀ m n, p.natDegree + 1 ≤ n + m → h (b n) ∈ W := by
            intro m
            induction m with
            | zero =>
              intro n hn
              rw [hbig n hn, map_zero]
              exact W.zero_mem
            | succ m ih =>
              intro n hn
              rw [hstep]
              exact W.add_mem _ _ (W.mul_mem _ _ hx (ih (n+1) (by omega))) (hW n)
          intro n
          have h2 := h1 (p.natDegree + 1) n (Nat.le_add_left _ _)
          exact ⟨h2, by rw [map_mul]; exact W.mul_mem _ _ hx h2⟩
        · by_cases hx0 : h x = 0
          · intro n
            refine ⟨?_, by rw [map_mul, hx0, zero_mul]; exact W.zero_mem⟩
            rw [hstep, hx0, zero_mul, zero_add]
            exact hW n
          intro n
          induction n with
          | zero =>
            rw [hb0, mul_zero, map_zero]
            exact ⟨W.zero_mem, W.zero_mem⟩
          | succ n ih =>
            have h1 : h (x * b (n+1)) ∈ W := by
              have e : h (x * b (n+1)) = h (b n) + -algebraMap F L (p.coeff n) := by
                rw [hstep, map_mul, add_neg_cancel_right]
              rw [e]
              exact W.add_mem _ _ ih.1 (W.neg_mem _ (hW n))
            refine ⟨?_, h1⟩
            have e : h (b (n+1)) = (h x)⁻¹ * h (x * b (n+1)) := by
              rw [map_mul, inv_mul_cancel_left₀ hx0]
            rw [e]
            exact W.mul_mem _ _ hx h1
      have hpV : ∀ i, algebraMap F L (p.coeff i) ∈ V := fun i => (hAV _).1 (hpA i)
      have hmem : ∀ n, b n ∈ B ∧ x * b n ∈ B := fun n =>
        ⟨(hB _).2 fun h => ⟨(key A h hpA n).1, (key V h hpV n).1⟩, (hB _).2 fun h => ⟨(key A h hpA n).2, (key V h hpV n).2⟩⟩
      by_cases h1 : A.valuation (b j) < 1
      · refine ⟨b (j+1), (hmem _).1, (hmem _).2, Or.inr fun h2 => ?_⟩
        have e : (1:L) = b j - x * b (j+1) := by
          rw [hb j, hpj, map_one, add_sub_cancel_left]
        have h3 := A.valuation.map_sub_lt h1 h2
        rw [← e, map_one] at h3
        exact lt_irrefl _ h3
      · exact ⟨b j, (hmem _).1, (hmem _).2, Or.inl h1⟩
    refine ⟨h, fun x => ?_⟩
    obtain ⟨b, hb, hxb, hor⟩ := hfrac x
    have t1 : A.valuation b < 1 ↔ V.valuation (h b) < 1 := by
      rw [← hP ⟨b, hb⟩, hPQ, hQ]
      rfl
    have t2 : A.valuation (x * b) < 1 ↔ V.valuation (h (x * b)) < 1 := by
      rw [← hP ⟨x * b, hxb⟩, hPQ, hQ]
      rfl
    have gen : ∀ (W : ValuationSubring L) (x b : L), x * b ∈ W → (¬ W.valuation b < 1 ∨ ¬ W.valuation (x * b) < 1) →
        (x ∈ W ↔ ¬ W.valuation b < 1) := by
      intro W x b h1 h2
      constructor
      · intro hx hb'
        refine h2.elim (fun h => h hb') fun h => h ?_
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((W.valuation_le_one_iff x).2 hx)) hb'
      · intro hb'
        rw [lt1, not_or, not_not] at hb'
        have e : x = (x * b) * b⁻¹ := by rw [mul_inv_cancel_right₀ hb'.1]
        rw [e]
        exact W.mul_mem _ _ h1 hb'.2
    rw [gen A x b ((hB _).1 hxb 1).1 hor, t1, ← gen V (h x) (h b) (by rw [← map_mul]; exact ((hB _).1 hxb h).2) (by rw [← map_mul, ← t1, ← t2]; exact hor)]
  let Ω := AlgebraicClosure F
  have conj2 : ∀ i A, samePlace i A → ∃ h : G, ∀ x, x ∈ A ↔ h x ∈ V i := by
    intro i A hA
    let K := separableClosure F Ω
    obtain ⟨h, hh⟩ := conj K (A.comap (algebraMap K Ω)) ((V i).comap (algebraMap K Ω)) hA
    obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := K) Ω h
    refine ⟨g, fun x => ?_⟩
    obtain ⟨q, hq⟩ := ExpChar.exists K
    obtain ⟨n, ⟨y, hy⟩⟩ := IsPurelyInseparable.pow_mem K q x
    have hpos : q ^ n ≠ 0 := pow_ne_zero _ (expChar_pos K q).ne'
    have hpw : ∀ (W : ValuationSubring Ω) (z : Ω), z ∈ W ↔ z ^ q ^ n ∈ W := by
      intro W z
      rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_pow, pow_le_one_iff_of_nonneg zero_le' hpos]
    rw [hpw A, hpw (V i), ← map_pow, ← hy]
    have e := AlgEquiv.restrictNormalHom_apply K g y
    have h2 := hh y
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap] at h2
    rw [h2]
    exact iff_of_eq (congrArg (· ∈ V i) e)
  have main : ∀ i ∈ U, ∀ A, samePlace i A → ∃ h : G,
        (∀ x, Iff (x ∈ A) (h x ∈ V i)) ∧
        ∀ g : G, Iff (ram A g) (ram (V i) (h * g * h⁻¹)) := by
    intro i _ A hA
    obtain ⟨h, hh⟩ := conj2 i A hA
    refine ⟨h, hh, fun g => ?_⟩
    have hv : ∀ z, A.valuation z < 1 ↔ (V i).valuation (h z) < 1 := by
      intro z
      rw [lt1, lt1, hh, map_inv₀, map_eq_zero]
    constructor
    · intro hr y hy
      have h1 := hr (h.symm y) ((hh _).2 (by rwa [AlgEquiv.apply_symm_apply]))
      rw [hv, map_sub, AlgEquiv.apply_symm_apply] at h1
      exact h1
    · intro hr x hx
      have h1 := hr (h x) ((hh x).1 hx)
      rw [hv, map_sub]
      change (V i).valuation (h (g (h.symm (h x))) - h x) < 1 at h1
      rwa [AlgEquiv.symm_apply_apply] at h1
  refine ⟨main, le_antisymm (Subgroup.normalClosure_mono ?_) (Subgroup.normalClosure_le_normal ?_)⟩
  · rintro g ⟨i, hi, hg⟩
    exact ⟨i, hi, V i, fun _ => Iff.rfl, hg⟩
  · rintro g ⟨i, hi, A, hA, hg⟩
    obtain ⟨h, _, hh⟩ := main i hi A hA
    have h1 : h * g * h⁻¹ ∈ Subgroup.normalClosure S := Subgroup.subset_normalClosure ⟨i, hi, (hh g).1 hg⟩
    have h2 := (Subgroup.normalClosure_normal (s := S)).conj_mem _ h1 h⁻¹
    rwa [show h⁻¹ * (h * g * h⁻¹) * h⁻¹⁻¹ = g by group] at h2
