import Mathlib


open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

namespace GroundTheory.Global

section Residue

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

theorem algebraMap_mem_maximalIdeal_adicCompletionIntegers_iff (r : R) :
    algebraMap R (v.adicCompletionIntegers K) r ∈
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ↔ r ∈ v.asIdeal := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    adicCompletionIntegers.isUnit_iff_valued_eq_one, algebraMap_adicCompletionIntegers_apply,
    valuedAdicCompletion_eq_valuation', valuation_eq_one_iff_notMem, not_not]

theorem exists_algebraMap_sub_mem_maximalIdeal (x : v.adicCompletionIntegers K) :
    ∃ r : R, x - algebraMap R (v.adicCompletionIntegers K) r ∈
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) := by
  have hnhds : {y : v.adicCompletion K | Valued.v (y - (x : v.adicCompletion K)) < 1} ∈
      nhds (x : v.adicCompletion K) :=
    Valued.mem_nhds.2 ⟨1, fun y hy ↦ by
      simpa [Valuation.restrict_lt_one_iff] using hy⟩
  obtain ⟨k, hk⟩ := (denseRange_algebraMap (K := K) v).mem_nhds hnhds
  have hk' : Valued.v ((x : v.adicCompletion K) - (k : v.adicCompletion K)) < 1 := by
    rw [Valuation.map_sub_swap]; exact hk
  have hk1 : v.valuation K k ≤ 1 := by
    rw [← valuedAdicCompletion_eq_valuation']
    have : (k : v.adicCompletion K) = (x : v.adicCompletion K) -
        ((x : v.adicCompletion K) - (k : v.adicCompletion K)) := by ring
    rw [this]
    exact (Valuation.map_sub _ _ _).trans (max_le x.2 hk'.le)
  obtain ⟨r, hr⟩ := exists_valuation_sub_lt_of_integer v hk1 1
  refine ⟨r, ?_⟩
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    adicCompletionIntegers.isUnit_iff_valued_eq_one]
  refine ne_of_lt ?_
  have hr' : Valued.v (algebraMap K (v.adicCompletion K) (k - algebraMap R K r)) < 1 := by
    rw [Valuation.map_sub_swap] at hr
    have := valuedAdicCompletion_eq_valuation' (R := R) v (k - algebraMap R K r)
    exact this.trans_lt (by simpa using hr)
  have : ((x - algebraMap R (v.adicCompletionIntegers K) r : v.adicCompletionIntegers K) :
      v.adicCompletion K) = ((x : v.adicCompletion K) - (k : v.adicCompletion K)) +
        algebraMap K (v.adicCompletion K) (k - algebraMap R K r) := by
    rw [map_sub]
    simp [algebraMap_adicCompletion]
  rw [this]
  exact Valuation.map_add_lt _ hk' hr'

private theorem dvd_iff_valued_le (a b : v.adicCompletionIntegers K) :
    a ∣ b ↔ Valued.v (b : v.adicCompletion K) ≤ Valued.v (a : v.adicCompletion K) :=
  (Valuation.integer.integers (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ)))).dvd_iff_le
    (x := a) (y := b)

/-- A global uniformizer generates the maximal ideal after completion. -/
theorem maximalIdeal_adicCompletionIntegers_eq_span {π : R}
    (hπ : v.intValuation π = WithZero.exp (-1 : ℤ)) :
    IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) =
      Ideal.span {algebraMap R (v.adicCompletionIntegers K) π} := by
  have hπ' : Valued.v (algebraMap R (v.adicCompletionIntegers K) π : v.adicCompletion K) =
      WithZero.exp (-1 : ℤ) := by
    rw [algebraMap_adicCompletionIntegers_apply, valuedAdicCompletion_eq_valuation',
      valuation_of_algebraMap, hπ]
  ext x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, adicCompletionIntegers.isUnit_iff_valued_eq_one,
    Ideal.mem_span_singleton, dvd_iff_valued_le]
  change Valued.v (x : v.adicCompletion K) ≠ 1 ↔
    Valued.v (x : v.adicCompletion K) ≤ Valued.v (algebraMap R (v.adicCompletionIntegers K) π : v.adicCompletion K)
  rw [hπ', ← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
  simpa using (ne_iff_lt_iff_le.mpr (show Valued.v (x : v.adicCompletion K) ≤ 1 from x.2))

theorem mem_maximalIdeal_pow_adicCompletionIntegers_iff (x : v.adicCompletionIntegers K) (n : ℕ) :
    x ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n ↔
      Valued.v (x : v.adicCompletion K) ≤ WithZero.exp (-(n : ℤ)) := by
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  rw [maximalIdeal_adicCompletionIntegers_eq_span v hπ, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, dvd_iff_valued_le]
  change _ ≤ Valued.v ((algebraMap R (v.adicCompletionIntegers K) π : v.adicCompletion K) ^ n) ↔ _
  rw [map_pow, algebraMap_adicCompletionIntegers_apply, valuedAdicCompletion_eq_valuation',
    valuation_of_algebraMap, hπ, ← WithZero.exp_nsmul]
  simp

/-- Extending a prime power to the completed valuation ring gives the same
power of its maximal ideal, including at ramified places. -/
theorem map_primePower_adicCompletionIntegers (n : ℕ) :
    (v.asIdeal ^ n).map (algebraMap R (v.adicCompletionIntegers K)) =
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n := by
  rw [Ideal.map_pow]
  congr 1
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.mpr fun r hr =>
      (algebraMap_mem_maximalIdeal_adicCompletionIntegers_iff v r).2 hr
  · obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
    rw [maximalIdeal_adicCompletionIntegers_eq_span v hπ, Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ ((v.intValuation_lt_one_iff_mem π).1 (by simp [hπ]))

/-- A distinct prime becomes the unit ideal in the completed valuation ring. -/
theorem map_prime_adicCompletionIntegers_of_ne {w : HeightOneSpectrum R} (h : w ≠ v) :
    w.asIdeal.map (algebraMap R (v.adicCompletionIntegers K)) = ⊤ := by
  have hn : ¬ w.asIdeal ≤ v.asIdeal := fun le =>
    h (HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top le))
  obtain ⟨a, ha, hva⟩ := SetLike.not_le_iff_exists.mp hn
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha)
    (IsLocalRing.notMem_maximalIdeal.mp fun hm => hva ((algebraMap_mem_maximalIdeal_adicCompletionIntegers_iff v a).1 hm))

/-- Only the exponent at the chosen prime survives when extending a factored
ideal to the completed valuation ring. -/
theorem map_prod_primePower_adicCompletionIntegers {ι : Type*} [Fintype ι]
    (w : ι → HeightOneSpectrum R) (hw : Function.Injective w) (e : ι → ℕ) (i : ι) :
    (∏ j, (w j).asIdeal ^ e j).map (algebraMap R ((w i).adicCompletionIntegers K)) =
      IsLocalRing.maximalIdeal ((w i).adicCompletionIntegers K) ^ e i := by
  let f := algebraMap R ((w i).adicCompletionIntegers K)
  change Ideal.mapHom f (∏ j, (w j).asIdeal ^ e j) = _
  rw [map_prod, Finset.prod_eq_single i]
  · exact map_primePower_adicCompletionIntegers (w i) (e i)
  · intro j _ hji
    change Ideal.map f ((w j).asIdeal ^ e j) = 1
    rw [Ideal.map_pow, map_prime_adicCompletionIntegers_of_ne (w i) (hw.ne hji)]
    simp [← Ideal.one_eq_top]
  · simp

theorem map_prod_primePower_adicCompletionIntegers_of_notMem {ι : Type*} [Fintype ι]
    (w : ι → HeightOneSpectrum R) (hv : v ∉ Set.range w) (e : ι → ℕ) :
    (∏ j, (w j).asIdeal ^ e j).map (algebraMap R (v.adicCompletionIntegers K)) = ⊤ := by
  let f := algebraMap R (v.adicCompletionIntegers K)
  rw [← Ideal.one_eq_top]
  change Ideal.mapHom f (∏ j, (w j).asIdeal ^ e j) = 1
  rw [map_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  change Ideal.map f ((w j).asIdeal ^ e j) = 1
  rw [Ideal.map_pow, map_prime_adicCompletionIntegers_of_ne v (fun h => hv ⟨j, h⟩)]
  simp [← Ideal.one_eq_top]

/-- Approximate an integral element of the completion modulo any given prime power. -/
theorem exists_sub_mem_maximalIdeal_pow (x : v.adicCompletionIntegers K) (n : ℕ) :
    ∃ r : R, x - algebraMap R (v.adicCompletionIntegers K) r ∈
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n := by
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  let f := algebraMap R (v.adicCompletionIntegers K)
  have hm : IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) = Ideal.span {f π} :=
    maximalIdeal_adicCompletionIntegers_eq_span v hπ
  induction n generalizing x with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := exists_algebraMap_sub_mem_maximalIdeal v x
    rw [hm, Ideal.mem_span_singleton] at hb
    obtain ⟨y, hy⟩ := hb
    obtain ⟨c, hc⟩ := ih y
    refine ⟨b + π * c, ?_⟩
    change x - f (b + π * c) ∈ _
    rw [map_add, map_mul, ← sub_sub, hy, ← mul_sub, pow_succ']
    exact Ideal.mul_mem_mul (hm ▸ Ideal.mem_span_singleton_self _) hc

/-- Global and completed integers have canonically isomorphic quotients at every
power of a height-one prime of a Dedekind domain. -/
noncomputable def primePowerQuotientEquiv (n : ℕ) :
    (R ⧸ v.asIdeal ^ n) ≃+*
      (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n) := by
  let f := (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n)).comp
    (algebraMap R (v.adicCompletionIntegers K))
  have hker : RingHom.ker f = v.asIdeal ^ n := by
    ext r
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      mem_maximalIdeal_pow_adicCompletionIntegers_iff, algebraMap_adicCompletionIntegers_apply,
      valuedAdicCompletion_eq_valuation', valuation_of_algebraMap, intValuation_le_pow_iff_mem]
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, hr⟩ := exists_sub_mem_maximalIdeal_pow v x n
    exact ⟨r, (Ideal.Quotient.eq.2 hr).symm⟩
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hs)

@[simp] theorem primePowerQuotientEquiv_mk (n : ℕ) (r : R) :
    primePowerQuotientEquiv (K := K) v n (Ideal.Quotient.mk _ r) =
      Ideal.Quotient.mk _ (algebraMap R (v.adicCompletionIntegers K) r) := rfl

/-- The identifications of prime-power quotients commute with every reduction
to a shallower level. -/
theorem primePowerQuotientEquiv_factor {m n : ℕ} (h : m ≤ n) (x : R ⧸ v.asIdeal ^ n) :
    primePowerQuotientEquiv (K := K) v m (Ideal.Quotient.factor (Ideal.pow_le_pow_right h) x) =
      Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (primePowerQuotientEquiv (K := K) v n x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

noncomputable def toResidueFieldAdicCompletionIntegers :
    R →+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
  (IsLocalRing.residue _).comp (algebraMap R (v.adicCompletionIntegers K))

theorem ker_toResidueFieldAdicCompletionIntegers :
    RingHom.ker (toResidueFieldAdicCompletionIntegers (K := K) v) = v.asIdeal := by
  ext r
  rw [RingHom.mem_ker, toResidueFieldAdicCompletionIntegers, RingHom.comp_apply,
    IsLocalRing.residue_eq_zero_iff, algebraMap_mem_maximalIdeal_adicCompletionIntegers_iff]

theorem toResidueFieldAdicCompletionIntegers_surjective :
    Function.Surjective (toResidueFieldAdicCompletionIntegers (K := K) v) := by
  intro y
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨r, hr⟩ := exists_algebraMap_sub_mem_maximalIdeal v x
  exact ⟨r, (Ideal.Quotient.eq.2 hr).symm⟩

noncomputable def residueFieldEquiv :
    (R ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
  (Ideal.quotEquivOfEq (ker_toResidueFieldAdicCompletionIntegers v).symm).trans
    (RingHom.quotientKerEquivOfSurjective (toResidueFieldAdicCompletionIntegers_surjective v))

@[simp]
theorem residueFieldEquiv_mk (r : R) :
    residueFieldEquiv (K := K) v (Ideal.Quotient.mk v.asIdeal r) =
      IsLocalRing.residue _ (algebraMap R (v.adicCompletionIntegers K) r) :=
  rfl

end Residue

section NumberField

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

instance : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
  haveI := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  Finite.of_equiv _ (residueFieldEquiv v).toEquiv

theorem natCard_residueField_adicCompletionIntegers :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) =
      Ideal.absNorm v.asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr (residueFieldEquiv v).toEquiv).symm

/-- At an unramified place of absolute residue degree one, every integral
prime-power quotient is generated by the image of the rational integers. -/
noncomputable def primePowerZModEquiv {p : ℕ} (hp : p.Prime)
    (hN : Ideal.absNorm v.asIdeal = p) (hmem : (p : 𝓞 K) ∈ v.asIdeal)
    (hunr : (p : 𝓞 K) ∉ v.asIdeal ^ 2) (n : ℕ) : ZMod (p ^ n) ≃+* (𝓞 K ⧸ v.asIdeal ^ n) := by
  classical
  let Q := 𝓞 K ⧸ v.asIdeal ^ n
  haveI : Finite Q := Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero n v.ne_bot)
  letI := Fintype.ofFinite Q
  have hcard : Fintype.card Q = p ^ n := by
    rw [← Nat.card_eq_fintype_card, ← hN, ← map_pow, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  haveI : Fact p.Prime := ⟨hp⟩
  have hv : v.intValuation (p : 𝓞 K) = WithZero.exp (-1 : ℤ) := by
    have h₁ := (v.intValuation_le_pow_iff_mem (p : 𝓞 K) 1).2 (by simpa using hmem)
    have h₂ := mt (v.intValuation_le_pow_iff_mem (p : 𝓞 K) 2).1 hunr
    have h₀ := v.intValuation_if_neg (Nat.cast_ne_zero.mpr hp.ne_zero : (p : 𝓞 K) ≠ 0)
    rw [h₀, WithZero.exp_le_exp] at h₁ h₂
    rw [h₀, WithZero.exp_inj]
    omega
  letI : CharP Q (p ^ n) := charP_of_prime_pow_injective Q p n hcard fun i hi hz => by
    have hm : (p : 𝓞 K) ^ i ∈ v.asIdeal ^ n := Ideal.Quotient.eq_zero_iff_mem.1
      (by simpa only [map_pow, map_natCast] using hz)
    rw [← v.intValuation_le_pow_iff_mem, map_pow, hv, ← WithZero.exp_nsmul,
      WithZero.exp_le_exp] at hm
    simp at hm
    omega
  exact ZMod.ringEquiv Q hcard

/-- The integer coordinates of an unramified degree-one place commute with
reduction to any smaller prime-power level. -/
theorem primePowerZModEquiv_factor {p m n : ℕ} (hp : p.Prime)
    (hN : Ideal.absNorm v.asIdeal = p) (hmem : (p : 𝓞 K) ∈ v.asIdeal)
    (hunr : (p : 𝓞 K) ∉ v.asIdeal ^ 2) (h : m ≤ n) (x : 𝓞 K ⧸ v.asIdeal ^ n) :
    (primePowerZModEquiv v hp hN hmem hunr m).symm (Ideal.Quotient.factor (Ideal.pow_le_pow_right h) x) =
      ZMod.castHom (pow_dvd_pow p h) _ ((primePowerZModEquiv v hp hN hmem hunr n).symm x) := by
  let e := primePowerZModEquiv v hp hN hmem hunr
  obtain ⟨y, rfl⟩ := (e n).surjective x
  change (e m).symm _ = ZMod.castHom _ _ ((e n).symm (e n y))
  rw [RingEquiv.symm_apply_apply]
  exact DFunLike.congr_fun (Subsingleton.elim
    (((e m).symm.toRingHom.comp (Ideal.Quotient.factor (Ideal.pow_le_pow_right h))).comp (e n).toRingHom)
    (ZMod.castHom (pow_dvd_pow p h) _)) y

end NumberField

section Topology

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem isOpen_adicCompletionIntegers :
    IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
  Valued.isOpen_valuationSubring _

theorem isClosed_adicCompletionIntegers :
    IsClosed (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
  (Valued.isClopen_integer (v.adicCompletion K)).isClosed

theorem isCompact_adicCompletionIntegers :
    IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
  have : CompleteSpace (Valued.integer (v.adicCompletion K)) :=
    (isClosed_adicCompletionIntegers v).completeSpace_coe
  have : IsDiscreteValuationRing (Valued.integer (v.adicCompletion K)) :=
    inferInstanceAs (IsDiscreteValuationRing (v.adicCompletionIntegers K))
  have : Finite (Valued.ResidueField (v.adicCompletion K)) :=
    inferInstanceAs (Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)))
  have h : CompactSpace (Valued.integer (v.adicCompletion K)) :=
    Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField.2
      ⟨inferInstance, inferInstance, inferInstance⟩
  exact isCompact_iff_compactSpace.2 h

instance : CompactSpace (v.adicCompletionIntegers K) :=
  isCompact_iff_compactSpace.1 (isCompact_adicCompletionIntegers v)

instance : LocallyCompactSpace (v.adicCompletion K) :=
  (isCompact_adicCompletionIntegers v).locallyCompactSpace_of_mem_nhds_of_addGroup
    ((isOpen_adicCompletionIntegers v).mem_nhds (v.adicCompletionIntegers K).zero_mem)

instance : CompleteSpace (v.adicCompletionIntegers K) :=
  (isClosed_adicCompletionIntegers v).completeSpace_coe

end Topology

end GroundTheory.Global
