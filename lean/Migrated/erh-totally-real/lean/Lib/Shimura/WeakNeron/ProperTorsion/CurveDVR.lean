import Lib.Shimura.AbelianScheme.Basic

/-! # Completions of discrete valuation rings and rings on finite curves -/

noncomputable section
open IsLocalRing
namespace New.WeakNeron.ProperTorsion

universe u

section KrullAkizuki

variable {A B : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.DimensionLEOne A]

omit [IsDomain A] in
theorem isArtinianRing_quotient_of_dimensionLEOne {I : Ideal A} (hI : I ≠ ⊥) :
    IsArtinianRing (A ⧸ I) := by
  rw [isArtinianRing_iff_krullDimLE_zero, Ring.krullDimLE_zero_iff]
  intro p hp
  have h1 : (p.comap (Ideal.Quotient.mk I)).IsMaximal := by
    refine Ring.DimensionLEOne.maximalOfPrime ?_ inferInstance
    intro h
    apply hI
    rw [eq_bot_iff, ← h]
    intro x hx
    simp [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  have h2 := Ideal.map_comap_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective p
  rcases Ideal.map_eq_top_or_isMaximal_of_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective h1 with h | h
  · exact absurd (h2 ▸ h) hp.ne_top
  · exact h2 ▸ h

variable [CommRing B] [IsDomain B] [Algebra A B] [FaithfulSMul A B]

omit [IsDomain A] in
theorem finite_quotient_span_of_birational
    (hB : ∀ x : B, ∃ c : A, c ≠ 0 ∧ ∃ b : A, algebraMap A B c * x = algebraMap A B b)
    {a : A} (ha : a ≠ 0) : Module.Finite A (B ⧸ Ideal.span {algebraMap A B a}) := by
  set α := algebraMap A B a with hα
  have hα0 : α ≠ 0 := by simpa [hα] using ha
  have hart : IsArtinianRing (A ⧸ Ideal.span {a}) :=
    isArtinianRing_quotient_of_dimensionLEOne (by simpa using ha)
  let J : ℕ →o (Submodule (A ⧸ Ideal.span {a}) (A ⧸ Ideal.span {a}))ᵒᵈ :=
    ⟨fun n => OrderDual.toDual
      (((Ideal.span {α ^ n}).comap (algebraMap A B)).map (Ideal.Quotient.mk (Ideal.span {a}))),
      fun m n hmn => by
        apply OrderDual.toDual_le_toDual.mpr
        exact Ideal.map_mono (Ideal.comap_mono
          (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow α hmn)))⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes J
  let P : ℕ → B → Prop := fun h x => ∃ (u : B) (v : A), α ^ h * x = α ^ (h + 1) * u + algebraMap A B v
  have up : ∀ h x, P h x → P (h + 1) x := by
    rintro h x ⟨u, v, e⟩
    refine ⟨u, a * v, ?_⟩
    rw [map_mul, ← hα]
    linear_combination α * e
  have down : ∀ h x, n ≤ h → P (h + 1) x → P h x := by
    rintro h x hh ⟨u, v, e⟩
    have h1 : J (h + 1) = J (h + 2) := (hn _ (by omega)).symm.trans (hn _ (by omega))
    have h2 : ((Ideal.span {α ^ (h + 1)}).comap (algebraMap A B)).map
        (Ideal.Quotient.mk (Ideal.span {a})) = ((Ideal.span {α ^ (h + 2)}).comap
        (algebraMap A B)).map (Ideal.Quotient.mk (Ideal.span {a})) := OrderDual.toDual.injective h1
    have h3 : v ∈ (Ideal.span {α ^ (h + 1)}).comap (algebraMap A B) := by
      rw [Ideal.mem_comap, Ideal.mem_span_singleton]
      exact ⟨x - α * u, by linear_combination -e⟩
    have h4 := Ideal.mem_map_of_mem (Ideal.Quotient.mk (Ideal.span {a})) h3
    rw [h2, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h4
    obtain ⟨w, hw, hwv⟩ := h4
    rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hw
    obtain ⟨z, hz⟩ := hw
    rw [eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hwv
    obtain ⟨t, ht⟩ := hwv
    have ht' := congrArg (algebraMap A B) ht
    rw [RingHom.map_sub, map_mul, ← hα] at ht'
    refine ⟨u + z, t, mul_left_cancel₀ hα0 ?_⟩
    linear_combination e + ht' + hz
  have hP : ∀ x, P n x := by
    intro x
    obtain ⟨c, hc, b, hb⟩ := hB x
    have hart' : IsArtinianRing (A ⧸ Ideal.span {c}) :=
      isArtinianRing_quotient_of_dimensionLEOne (by simpa using hc)
    obtain ⟨h, y, hy⟩ := IsArtinian.exists_pow_succ_smul_dvd
      (Ideal.Quotient.mk (Ideal.span {c}) a) (1 : A ⧸ Ideal.span {c})
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [smul_eq_mul, mul_one, ← map_pow, ← map_mul] at hy
    rw [eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hy
    obtain ⟨s, hs⟩ := hy
    have hs' := congrArg (algebraMap A B) hs
    simp only [map_sub, map_mul, map_pow, ← hα, Nat.succ_eq_add_one] at hs'
    have h0 : P h x := ⟨algebraMap A B r * x, b * s, by
      rw [map_mul]
      linear_combination x * hs' + algebraMap A B s * hb⟩
    have h1 : ∀ k, P (h + k) x := by
      intro k
      induction k with
      | zero => exact h0
      | succ k ih => exact up _ _ ih
    have h2 : ∀ k, P (n + k) x → P n x := by
      intro k
      induction k with
      | zero => exact id
      | succ k ih => exact fun hk => ih (down _ _ (Nat.le_add_right _ _) hk)
    exact h2 h (add_comm h n ▸ h1 n)
  let f : B →ₗ[A] B := LinearMap.mulLeft A (α ^ n)
  have hf : Function.Injective f := fun x y hxy => mul_left_cancel₀ (pow_ne_zero n hα0) hxy
  let N : Submodule A B := (Submodule.span A {(1 : B)}).comap f
  have hN : N.FG := by
    refine Submodule.fg_of_fg_map_injective f hf ?_
    exact Submodule.FG.of_le (Submodule.fg_span_singleton _) (Submodule.map_comap_le _ _)
  refine ⟨?_⟩
  have := hN.map (Ideal.Quotient.mkₐ A (Ideal.span {α})).toLinearMap
  suffices h : N.map (Ideal.Quotient.mkₐ A (Ideal.span {α})).toLinearMap = ⊤ from h ▸ this
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨u, v, e⟩ := hP x
  refine ⟨x - α * u, ?_, ?_⟩
  · change α ^ n * (x - α * u) ∈ Submodule.span A {(1 : B)}
    rw [Submodule.mem_span_singleton]
    refine ⟨v, ?_⟩
    rw [← Algebra.algebraMap_eq_smul_one]
    linear_combination -e
  · change Ideal.Quotient.mk _ _ = _
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨-u, by ring⟩

omit [IsDomain A] in
theorem krullAkizuki_of_birational
    (hB : ∀ x : B, ∃ c : A, c ≠ 0 ∧ ∃ b : A, algebraMap A B c * x = algebraMap A B b) :
    IsNoetherianRing B ∧ Ring.DimensionLEOne B := by
  have key : ∀ I : Ideal B, I ≠ ⊥ → ∃ a : A, a ≠ 0 ∧ algebraMap A B a ∈ I := by
    intro I hI
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨c, hc, b, hb⟩ := hB x
    refine ⟨b, ?_, hb ▸ I.mul_mem_left _ hx⟩
    rintro rfl
    simp [hc, hx0] at hb
  constructor
  · rw [isNoetherianRing_iff_ideal_fg]
    intro I
    rcases eq_or_ne I ⊥ with rfl | hI
    · exact Submodule.fg_bot
    obtain ⟨a, ha, haI⟩ := key I hI
    have h1 := finite_quotient_span_of_birational hB ha
    have h2 : IsNoetherian A (B ⧸ Ideal.span {algebraMap A B a}) := inferInstance
    have h3 : IsNoetherian B (B ⧸ Ideal.span {algebraMap A B a}) := isNoetherian_of_tower A h2
    refine Submodule.fg_of_fg_map_of_fg_inf_ker (Submodule.mkQ (Ideal.span {algebraMap A B a}))
      (IsNoetherian.noetherian _) ?_
    rw [Submodule.ker_mkQ, inf_eq_right.mpr ((Ideal.span_singleton_le_iff_mem _).mpr haI)]
    exact Submodule.fg_span_singleton _
  · refine ⟨fun {p} hp hp' => ?_⟩
    obtain ⟨a, ha, hap⟩ := key p hp
    have h1 := finite_quotient_span_of_birational hB ha
    have h2 : Module.Finite A (B ⧸ p) :=
      Module.Finite.of_surjective (Ideal.Quotient.factorₐ A
        ((Ideal.span_singleton_le_iff_mem _).mpr hap)).toLinearMap
        (Ideal.Quotient.factor_surjective ((Ideal.span_singleton_le_iff_mem _).mpr hap))
    have h3 : ((⊥ : Ideal (B ⧸ p)).comap (algebraMap A (B ⧸ p))).IsMaximal := by
      refine Ring.DimensionLEOne.maximalOfPrime ?_ inferInstance
      intro h
      have : a ∈ (⊥ : Ideal (B ⧸ p)).comap (algebraMap A (B ⧸ p)) := by
        rw [Ideal.mem_comap, Ideal.mem_bot]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hap
      rw [h] at this
      exact ha this
    have h4 := Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := A) (⊥ : Ideal (B ⧸ p)) h3
    exact Ideal.Quotient.maximal_of_isField _ (Ring.isField_iff_maximal_bot.mpr h4)

end KrullAkizuki

section Completion

theorem isDiscreteValuationRing_of_maximalIdeal_eq_span {S : Type*} [CommRing S] [IsLocalRing S]
    [IsHausdorff (maximalIdeal S) S] {π : S} (hπ : maximalIdeal S = Ideal.span {π})
    (hn : ¬ IsNilpotent π) :
    ∃ _ : IsDomain S, IsDiscreteValuationRing S ∧ Irreducible π := by
  classical
  have key : ∀ x : S, x ≠ 0 → ∃ n : ℕ, Associated (π ^ n) x := by
    intro x hx
    have h1 : ∃ n : ℕ, ¬ π ^ (n + 1) ∣ x := by
      by_contra h
      push Not at h
      refine hx (IsHausdorff.haus' (I := maximalIdeal S) x fun n => ?_)
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, hπ, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      exact (pow_dvd_pow π n.le_succ).trans (h n)
    have h2 : π ^ Nat.find h1 ∣ x := by
      rcases Nat.eq_zero_or_eq_succ_pred (Nat.find h1) with h | h
      · simp [h]
      · rw [h]
        exact of_not_not (Nat.find_min h1 (by omega))
    obtain ⟨u, hu⟩ := h2
    have h3 : IsUnit u := by
      by_contra h
      have h4 : u ∈ maximalIdeal S := h
      rw [hπ, Ideal.mem_span_singleton] at h4
      apply Nat.find_spec h1
      rw [pow_succ]
      exact (mul_dvd_mul_left _ h4).trans (dvd_of_eq hu.symm)
    exact ⟨_, h3.unit, hu.symm⟩
  have : NoZeroDivisors S := ⟨fun {x y} hxy => by
    by_contra h
    push Not at h
    obtain ⟨m, hm⟩ := key x h.1
    obtain ⟨n, hn'⟩ := key y h.2
    have := hm.mul_mul hn'
    rw [hxy, associated_zero_iff_eq_zero, ← pow_add] at this
    exact hn ⟨_, this⟩⟩
  have hd : IsDomain S := NoZeroDivisors.to_isDomain S
  have hπ0 : π ≠ 0 := by
    rintro rfl
    exact hn IsNilpotent.zero
  have hirr : Irreducible π :=
    ((Ideal.span_singleton_prime hπ0).mp (hπ ▸ inferInstance)).irreducible
  exact ⟨hd, IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨π, hirr, fun {x} hx => key x hx⟩, hirr⟩

variable (V : Type*) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]

theorem algebraMap_adicCompletion_injective_of_dvr :
    Function.Injective (algebraMap V (AdicCompletion (maximalIdeal V) V)) :=
  AdicCompletion.of_injective (maximalIdeal V) V

theorem adicCompletion_isDVR_irreducible {π : V} (hπ : Irreducible π) :
    ∃ _ : IsDomain (AdicCompletion (maximalIdeal V) V),
      IsDiscreteValuationRing (AdicCompletion (maximalIdeal V) V) ∧
      Irreducible (algebraMap V (AdicCompletion (maximalIdeal V) V) π) := by
  refine isDiscreteValuationRing_of_maximalIdeal_eq_span ?_ ?_
  · rw [AdicCompletion.maximalIdeal_eq_map]
    conv_lhs => enter [2]; rw [hπ.maximalIdeal_eq]
    rw [Ideal.map_span, Set.image_singleton]
  · rw [IsNilpotent.map_iff (algebraMap_adicCompletion_injective_of_dvr V)]
    exact fun h => hπ.ne_zero h.eq_zero

instance isDomain_adicCompletion_of_dvr : IsDomain (AdicCompletion (maximalIdeal V) V) :=
  (adicCompletion_isDVR_irreducible V (IsDiscreteValuationRing.exists_irreducible V).choose_spec).1

instance isDiscreteValuationRing_adicCompletion_of_dvr :
    IsDiscreteValuationRing (AdicCompletion (maximalIdeal V) V) :=
  (adicCompletion_isDVR_irreducible V (IsDiscreteValuationRing.exists_irreducible V).choose_spec).2.1

end Completion

section KrullAkizukiFinite

variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.DimensionLEOne A]
  (K : Type*) {L : Type*} [Field K] [Algebra A K] [IsFractionRing A K] [Field L] [Algebra K L]
  [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L]

include K in

theorem krullAkizuki (B : Subalgebra A L) : IsNoetherianRing B ∧ Ring.DimensionLEOne B := by
  have hinj : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have halg : Algebra.IsAlgebraic A L :=
    (IsFractionRing.comap_isAlgebraic_iff (A := A) (K := K) (C := L)).mpr inferInstance
  let T : Set L := {x | x ∈ B ∧ IsIntegral A x}
  obtain ⟨s, hsT, hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := K) T).mp
    (IsNoetherian.noetherian _)
  let C := Algebra.adjoin A (s : Set L)
  have hCB : C ≤ B := Algebra.adjoin_le fun x hx => (hsT hx).1
  have hCf : Module.Finite A C :=
    Algebra.finite_adjoin_of_finite_of_isIntegral s.finite_toSet fun x hx => (hsT hx).2
  have hCn : IsNoetherianRing C := IsNoetherianRing.of_finite A C
  have hCd : Ring.DimensionLEOne C := Ring.DimensionLEOne.of_isIntegral A C
  let : Algebra C B := (Subalgebra.inclusion hCB).toAlgebra
  have : FaithfulSMul C B := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (Subalgebra.inclusion_injective hCB)
  refine krullAkizuki_of_birational (A := C) (B := B) fun x => ?_
  obtain ⟨c, hc, hcx⟩ := (halg.1 (x : L)).exists_integral_multiple
  have h1 : c • (x : L) ∈ Submodule.span K (s : Set L) :=
    hs ▸ Submodule.subset_span ⟨B.smul_mem x.2 c, hcx⟩
  obtain ⟨d, hd⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors A) K _ _ h1
  have h2 : (d : A) • c • (x : L) ∈ C := Algebra.span_le_adjoin A _ hd
  refine ⟨algebraMap A C (d * c), ?_, ⟨_, h2⟩, Subtype.ext ?_⟩
  · intro h
    have h3 : algebraMap A L (d * c) = 0 := congrArg Subtype.val h
    exact mul_ne_zero (nonZeroDivisors.coe_ne_zero d) hc (hinj (h3.trans (map_zero _).symm))
  · change algebraMap A L (d * c) * x = (d : A) • c • (x : L)
    rw [← mul_smul, Algebra.smul_def]

end KrullAkizukiFinite

end New.WeakNeron.ProperTorsion
