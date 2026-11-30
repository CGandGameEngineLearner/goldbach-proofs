import Lib.ClassField.Global.ExistenceTheorem

/-!
# `S`-localized `T`-ray class groups and global class field theory duality

For a number field `K` and disjoint sets of finite places `S, T : Set (FinPlace K)` (with `T`
finite), this file constructs the idelic and ideal-theoretic `S`-localized `T`-ray class groups
`Cl_S^T(K)`, proves they are canonically isomorphic and finite, proves Hensel's lemma for
prime-to-`v` roots of principal units in `LocField v`, and establishes the unified global class
field theory duality isomorphism for totally complex embedded number fields `K`.

## Main definitions and results

* `New.rayIdeleSubgroup K S T`: finite ideles of `K` that are principal units (`≡ 1 mod w`) at
  `w ∈ T` and units at `w ∉ S ∪ T` (unrestricted at `w ∈ S`).
* `New.IdeleRayClassGroup K S T`: `(𝔸f K)ˣ ⧸ (principalIdele.range ⊔ rayIdeleSubgroup K S T)`.
* `New.isOpen_rayIdeleSubgroup`, `New.finite_ideleRayClassGroup`: openness and finiteness for
  `T.Finite`.
* `New.smoothUnits K T`, `New.ordAt K w`, `New.DivisorsOff K U`, `New.principalDivisorOff K S T`,
  `New.IdealRayClassGroup K S T`: the ideal-theoretic `S`-localized `T`-ray class group
  `(divisors off S ∪ T) / div_{S ∪ T}(K_T^×)` (matching `SelmerModule.smoothUnits` / `ordAt`).
* `New.ideleRayClassGroupEquivIdeal`: canonical additive isomorphism
  `Additive (IdeleRayClassGroup K S T) ≃+ IdealRayClassGroup K S T` for `T.Finite` and
  `Disjoint S T`.
* `New.ideleRayClassGroupEmptyEmptyEquivClassGroup`, `New.ideleRayClassGroupEmptyRayEquiv`:
  specialisations to `ClassGroup (𝓞 K)` (`S = T = ∅`) and `Cl(𝓞_K[S⁻¹])` (`T = ∅`).
* `New.exists_pow_eq_of_val_sub_one_lt_one`: Hensel's lemma in `LocField w` for `m`-th roots of
  principal units whenever `Valued.v (m : LocField w) = 1`.
* `New.rayClassChars Γ K O M S T` and `New.cftRayClassDualEquiv`: for a totally complex embedded
  number field `K` with `[IsProGalois Γ K Ω]` and an `O`-module `M` killed by `ℓ ^ B`, canonical
  `O`-linear isomorphism between locally constant additive homomorphisms `Γ → M` vanishing on
  inertia off `T` and decomposition at `S` and `Additive (IdeleRayClassGroup K S T) →+ M`
  (whenever `T.Finite`, `Disjoint S T`, and `∀ w ∈ T, (ℓ : 𝓞 K) ∉ w.asIdeal`).
-/

noncomputable section

open IsDedekindDomain NumberField Set Subgroup Units FiniteAdeleRing QuotientGroup Filter
open scoped Topology

namespace New

/-! ## Section 1: Idelic `S`-localized `T`-ray class groups -/

section IdelicRayClassGroup

variable {K : Type*} [Field K] [NumberField K]

/-- The valuation of `a - 1` being `< 1` implies `a` is a unit of valuation `1`. -/
lemma valued_eq_one_of_sub_one_lt_one {v : FinPlace K} {a : LocField v}
    (ha : Valued.v (a - 1) < 1) : Valued.v a = 1 := by
  have h := Valuation.map_add_eq_of_lt_left (Valued.v (R := LocField v)) (x := (1 : LocField v))
    (y := a - 1) (by simpa using ha)
  simpa using h

private lemma idele_inv_val_mul_val (a : (𝔸f K)ˣ) (w : FinPlace K) :
    (a⁻¹ : (𝔸f K)ˣ).val w * a.val w = 1 :=
  congrArg (fun x : 𝔸f K ↦ x w) a.inv_val

private lemma idele_val_mul_inv_val (a : (𝔸f K)ˣ) (w : FinPlace K) :
    a.val w * (a⁻¹ : (𝔸f K)ˣ).val w = 1 :=
  congrArg (fun x : 𝔸f K ↦ x w) a.val_inv

/-- The subgroup of finite ideles of `K` that are principal units (`≡ 1 mod w`) at every `w ∈ T`
and units at every `w ∉ S ∪ T`, with no restriction at `w ∈ S`. -/
def rayIdeleSubgroup (K : Type*) [Field K] [NumberField K] (S T : Set (FinPlace K)) :
    Subgroup (𝔸f K)ˣ where
  carrier := {a | (∀ w ∈ T, Valued.v ((a.val w : LocField w) - 1) < 1) ∧
    (∀ w ∉ S ∪ T, Valued.v (a.val w) = 1)}
  one_mem' := ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  mul_mem' {a b} ha hb := by
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · have ha1 : Valued.v (a.val w) = 1 := valued_eq_one_of_sub_one_lt_one (ha.1 w hw)
      have heq : ((a * b : (𝔸f K)ˣ).val w : LocField w) - 1 =
          a.val w * (b.val w - 1) + (a.val w - 1) := by
        change a.val w * b.val w - 1 = _
        ring
      rw [heq]
      refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ (ha.1 w hw))
      rw [map_mul, ha1, one_mul]
      exact hb.1 w hw
    · change Valued.v (a.val w * b.val w) = 1
      rw [map_mul, ha.2 w hw, hb.2 w hw, one_mul]
  inv_mem' {a} ha := by
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · have ha1 : Valued.v (a.val w) = 1 := valued_eq_one_of_sub_one_lt_one (ha.1 w hw)
      have hmul : (a⁻¹ : (𝔸f K)ˣ).val w * a.val w = 1 := idele_inv_val_mul_val a w
      have hinv_val : Valued.v ((a⁻¹ : (𝔸f K)ˣ).val w) = 1 := by
        have hv := congrArg Valued.v hmul
        rw [map_mul, ha1, mul_one, map_one] at hv
        exact hv
      have heq : ((a⁻¹ : (𝔸f K)ˣ).val w : LocField w) - 1 =
          -((a⁻¹ : (𝔸f K)ˣ).val w) * (a.val w - 1) := by
        linear_combination hmul
      rw [heq, map_mul, Valuation.map_neg, hinv_val, one_mul]
      exact ha.1 w hw
    · have hmul : (a⁻¹ : (𝔸f K)ˣ).val w * a.val w = 1 := idele_inv_val_mul_val a w
      have hv := congrArg Valued.v hmul
      rw [map_mul, ha.2 w hw, mul_one, map_one] at hv
      exact hv

@[simp]
lemma mem_rayIdeleSubgroup {S T : Set (FinPlace K)} {a : (𝔸f K)ˣ} :
    a ∈ rayIdeleSubgroup K S T ↔
      (∀ w ∈ T, Valued.v ((a.val w : LocField w) - 1) < 1) ∧
      (∀ w ∉ S ∪ T, Valued.v (a.val w) = 1) := Iff.rfl

lemma rayIdeleSubgroup_empty_right (S : Set (FinPlace K)) :
    rayIdeleSubgroup K S ∅ = idelesUnitOff S := by
  ext a
  simp [mem_rayIdeleSubgroup, mem_idelesUnitOff]

lemma locIdele_mem_rayIdeleSubgroup_of_notMem {S T : Set (FinPlace K)} {w : FinPlace K}
    (hw : w ∉ T) {x : (LocField w)ˣ} (hx : Valued.v (x : LocField w) = 1) :
    locIdele w x ∈ rayIdeleSubgroup K S T := by
  refine ⟨fun v hv ↦ ?_, fun v _ ↦ ?_⟩
  · have hne : v ≠ w := fun h ↦ hw (h ▸ hv)
    simp [locIdele_apply_of_ne hne]
  · by_cases hvw : v = w
    · subst hvw; simpa using hx
    · simp [locIdele_apply_of_ne hvw]

lemma locIdele_mem_rayIdeleSubgroup_of_mem_left {S T : Set (FinPlace K)} (hST : Disjoint S T)
    {w : FinPlace K} (hw : w ∈ S) (x : (LocField w)ˣ) :
    locIdele w x ∈ rayIdeleSubgroup K S T := by
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · have hne : v ≠ w := fun h ↦ Set.disjoint_left.1 hST hw (h ▸ hv)
    simp [locIdele_apply_of_ne hne]
  · have hne : v ≠ w := fun h ↦ hv (Or.inl (h ▸ hw))
    simp [locIdele_apply_of_ne hne]

lemma isOpen_rayIdeleSubgroup {S T : Set (FinPlace K)} (hT : T.Finite) :
    (rayIdeleSubgroup K S T).IsOpen := by
  have h_eq : (rayIdeleSubgroup K S T : Set (𝔸f K)ˣ) =
      (idelesUnitOff (S ∪ T) : Set (𝔸f K)ˣ) ∩
        ⋂ w ∈ T, {a : (𝔸f K)ˣ | Valued.v ((a.val w : LocField w) - 1) < 1} := by
    ext a
    simp [mem_rayIdeleSubgroup, mem_idelesUnitOff, and_comm]
  change IsOpen (rayIdeleSubgroup K S T : Set (𝔸f K)ˣ)
  rw [h_eq]
  refine (isOpen_idelesUnitOff (S ∪ T)).inter (hT.isOpen_biInter fun w _ ↦ ?_)
  have hball : IsOpen {z : LocField w | Valued.v z < (1 : WithZero (Multiplicative ℤ))} := by
    have hmem : {z : LocField w | Valued.v z < (1 : WithZero (Multiplicative ℤ))} =
        {z : LocField w | Valued.v.restrict z < (1 : (Valued.v (R := LocField w)).ValueGroup₀)} := by
      ext z
      simp
    rw [hmem]
    exact Valued.isOpen_ball (LocField w) 1
  have hcont : Continuous (fun a : (𝔸f K)ˣ ↦ (a.val w : LocField w) - 1) :=
    (Units.continuous_val.comp (continuous_ideleAt w)).sub continuous_const
  exact hball.preimage hcont

/-- The idelic `S`-localized `T`-ray class group `Cl_S^T(K)`: finite ideles modulo principal
ideles, local units off `S ∪ T`, principal units `1 + 𝔪_w` at `w ∈ T`, and full `(LocField w)ˣ`
at `w ∈ S`. -/
abbrev IdeleRayClassGroup (K : Type*) [Field K] [NumberField K] (S T : Set (FinPlace K)) :
    Type _ :=
  (𝔸f K)ˣ ⧸ (principalIdele.range ⊔ rayIdeleSubgroup K S T)

lemma finite_ideleRayClassGroup {S T : Set (FinPlace K)} (hT : T.Finite) :
    Finite (IdeleRayClassGroup K S T) := by
  have h_open : (principalIdele.range ⊔ rayIdeleSubgroup K S T).IsOpen :=
    Subgroup.isOpen_mono le_sup_right (isOpen_rayIdeleSubgroup hT)
  have h_fin : (principalIdele.range ⊔ rayIdeleSubgroup K S T).FiniteIndex :=
    finiteIndex_idele_subgroup_of_isOpen _ h_open fun x _ ↦
      Subgroup.mem_sup_left ⟨x, rfl⟩
  exact Subgroup.finite_quotient_of_finiteIndex

private lemma exists_idele_divisor_hom_surjective
    (d : (𝔸f K)ˣ →* (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ)
    (hd_unif : ∀ w : FinPlace K, d (locIdele w (uniformizer w)) =
      FractionalIdeal.mk0 K ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩)
    (hd_principal : ∀ x : Kˣ, d (principalIdele x) = toPrincipalIdeal (𝓞 K) K x) :
    Function.Surjective d := by
  classical
  -- First show every nonzero integral ideal `J` has `FractionalIdeal.mk0 K J ∈ d.range`.
  have h_ideal (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) :
      FractionalIdeal.mk0 K ⟨J, mem_nonZeroDivisors_of_ne_zero hJ⟩ ∈ d.range := by
    have hfac := Ideal.prod_normalizedFactors_eq_self hJ
    have hmem_primes : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors J,
        ∃ w : FinPlace K, w.asIdeal = P := by
      intro P hP
      have hP_p : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
      exact ⟨⟨P, Ideal.isPrime_of_prime hP_p, hP_p.ne_zero⟩, rfl⟩
    have hprod_mem : ∀ (s : Multiset (Ideal (𝓞 K))),
        (∀ P ∈ s, ∃ w : FinPlace K, w.asIdeal = P) →
        ∃ (h0 : s.prod ≠ ⊥),
          FractionalIdeal.mk0 K ⟨s.prod, mem_nonZeroDivisors_of_ne_zero h0⟩ ∈ d.range := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        intro _
        refine ⟨by simp, 1, ?_⟩
        rw [map_one]
        apply Units.ext
        simp [FractionalIdeal.mk0]
      | cons P s ih =>
        intro hs
        obtain ⟨w, hw⟩ := hs P (Multiset.mem_cons_self P s)
        obtain ⟨hs0, a, ha⟩ := ih fun Q hQ ↦ hs Q (Multiset.mem_cons_of_mem hQ)
        have hP0 : P ≠ ⊥ := hw ▸ w.ne_bot
        have hPs0 : (P ::ₘ s).prod ≠ ⊥ := by
          rw [Multiset.prod_cons]
          exact mul_ne_zero hP0 hs0
        refine ⟨hPs0, locIdele w (uniformizer w) * a, ?_⟩
        rw [map_mul, hd_unif w, ha]
        apply Units.ext
        simp [FractionalIdeal.mk0, hw, Multiset.prod_cons]
    obtain ⟨h0, hmem⟩ := hprod_mem (UniqueFactorizationMonoid.normalizedFactors J) hmem_primes
    convert hmem using 2
    ext1
    exact hfac.symm
  intro I
  obtain ⟨r, hr, hmem⟩ := I.val.2
  have hr0 : (algebraMap (𝓞 K) K r) ≠ 0 := by
    intro h0
    exact nonZeroDivisors.ne_zero hr ((IsFractionRing.injective (𝓞 K) K) (by simpa using h0))
  let S_prod : FractionalIdeal (nonZeroDivisors (𝓞 K)) K :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K r) * I.val
  let J : Ideal (𝓞 K) := S_prod.coeToSubmodule.comap (Algebra.linearMap (𝓞 K) K)
  have hJ_eq : (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = S_prod := by
    apply FractionalIdeal.ext
    intro y
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact hb
    · intro hy
      have h_le : S_prod ≤ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
        rw [FractionalIdeal.mul_le]
        intro u hu v hv
        obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).1 hu
        obtain ⟨b, hb⟩ := hmem v hv
        rw [show c • algebraMap (𝓞 K) K r * v = algebraMap (𝓞 K) K (c * b) by
          rw [Algebra.smul_def, mul_assoc, ← Algebra.smul_def r v, ← hb, map_mul]]
        exact (FractionalIdeal.mem_one_iff _).2 ⟨c * b, rfl⟩
      obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff _).1 (h_le hy)
      refine ⟨b, ?_, hb⟩
      change algebraMap (𝓞 K) K b ∈ S_prod
      rwa [hb]
  have hJ0 : J ≠ ⊥ := by
    intro h0
    rw [h0, FractionalIdeal.coeIdeal_bot] at hJ_eq
    have hsp0 : S_prod = 0 := hJ_eq.symm
    have hI0 : I.val = 0 := by
      rcases mul_eq_zero.1 hsp0 with h | h
      · exact absurd (FractionalIdeal.spanSingleton_eq_zero_iff.1 h) hr0
      · exact h
    exact I.ne_zero hI0
  obtain ⟨a, ha⟩ := h_ideal J hJ0
  refine ⟨(principalIdele (Units.mk0 (algebraMap (𝓞 K) K r) hr0))⁻¹ * a, ?_⟩
  rw [map_mul, map_inv, hd_principal, ha]
  apply Units.ext
  have hmul : (toPrincipalIdeal (𝓞 K) K (Units.mk0 (algebraMap (𝓞 K) K r) hr0) :
      FractionalIdeal (nonZeroDivisors (𝓞 K)) K) * I.val =
      (FractionalIdeal.mk0 K ⟨J, mem_nonZeroDivisors_of_ne_zero hJ0⟩ :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    simpa [S_prod, FractionalIdeal.mk0, toPrincipalIdeal] using hJ_eq.symm
  have hmul' : toPrincipalIdeal (𝓞 K) K (Units.mk0 (algebraMap (𝓞 K) K r) hr0) * I =
      FractionalIdeal.mk0 K ⟨J, mem_nonZeroDivisors_of_ne_zero hJ0⟩ := Units.ext hmul
  rw [← hmul', _root_.inv_mul_cancel_left]

private lemma idele_classGroup_ker_eq
    (d : (𝔸f K)ˣ →* (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ)
    (hd_ker : d.ker = idelesUnitOff ∅)
    (hd_principal : ∀ x : Kˣ, d (principalIdele x) = toPrincipalIdeal (𝓞 K) K x) :
    ((ClassGroup.mk K).comp d).ker = principalIdele.range ⊔ idelesUnitOff ∅ := by
  ext a
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← (ClassGroup.equiv (R := 𝓞 K) K).map_eq_one_iff,
    ClassGroup.equiv_mk, ← MonoidHom.mem_ker, QuotientGroup.ker_mk', MonoidHom.mem_range,
    Subgroup.mem_sup]
  have hcanon :
      Units.mapEquiv (FractionalIdeal.canonicalEquiv (nonZeroDivisors (𝓞 K)) K K :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K ≃* FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (d a) =
        d a := by
    apply Units.ext
    simp [FractionalIdeal.canonicalEquiv_self]
  rw [hcanon]
  constructor
  · rintro ⟨x, hx⟩
    have hda : (principalIdele x)⁻¹ * a ∈ d.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hd_principal, hx, inv_mul_cancel]
    rw [hd_ker] at hda
    exact ⟨principalIdele x, ⟨x, rfl⟩, (principalIdele x)⁻¹ * a, hda, _root_.mul_inv_cancel_left _ _⟩
  · rintro ⟨_, ⟨x, rfl⟩, u, hu, rfl⟩
    have hdu : d u = 1 := hd_ker.ge hu
    exact ⟨x, by rw [map_mul, hd_principal, hdu, mul_one]⟩

private lemma classGroup_mk_surjective : Function.Surjective (ClassGroup.mk (R := 𝓞 K) K) :=
  ClassGroup.induction (R := 𝓞 K) K fun 𝔟 ↦ ⟨𝔟, rfl⟩

/-- Special case `S = T = ∅`: `IdeleRayClassGroup K ∅ ∅ ≃* ClassGroup (𝓞 K)`. -/
def ideleRayClassGroupEmptyEmptyEquivClassGroup :
    IdeleRayClassGroup K ∅ ∅ ≃* ClassGroup (𝓞 K) := by
  classical
  let d := (exists_idele_divisor_hom (K := K)).choose
  have hd := (exists_idele_divisor_hom (K := K)).choose_spec
  let c : (𝔸f K)ˣ →* ClassGroup (𝓞 K) := (ClassGroup.mk K).comp d
  have hc_ker : c.ker = principalIdele.range ⊔ rayIdeleSubgroup K ∅ ∅ := by
    rw [rayIdeleSubgroup_empty_right]
    exact idele_classGroup_ker_eq d hd.2.1 hd.2.2.2
  have hc_surj : Function.Surjective c := fun C ↦ by
    obtain ⟨I, rfl⟩ := classGroup_mk_surjective (K := K) C
    obtain ⟨a, rfl⟩ := exists_idele_divisor_hom_surjective d hd.2.2.1 hd.2.2.2 I
    exact ⟨a, rfl⟩
  exact (QuotientGroup.quotientMulEquivOfEq hc_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective c hc_surj)

private lemma ideleRayClassGroupEmptyRay_ker (S : Set (FinPlace K))
    (d : (𝔸f K)ˣ →* (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ)
    (hd_ker : d.ker = idelesUnitOff ∅)
    (hd_unif : ∀ w : FinPlace K, d (locIdele w (uniformizer w)) =
      FractionalIdeal.mk0 K ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩)
    (hd_principal : ∀ x : Kˣ, d (principalIdele x) = toPrincipalIdeal (𝓞 K) K x) :
    let H_S : Subgroup (ClassGroup (𝓞 K)) := Subgroup.closure
      (Set.range fun w : S ↦
        ClassGroup.mk K (FractionalIdeal.mk0 K
          ⟨w.1.asIdeal, mem_nonZeroDivisors_of_ne_zero w.1.ne_bot⟩))
    ((QuotientGroup.mk' H_S).comp ((ClassGroup.mk K).comp d)).ker =
      principalIdele.range ⊔ rayIdeleSubgroup K S ∅ := by
  classical
  intro H_S
  let c : (𝔸f K)ˣ →* ClassGroup (𝓞 K) := (ClassGroup.mk K).comp d
  rw [rayIdeleSubgroup_empty_right]
  have hc_ker : c.ker = principalIdele.range ⊔ idelesUnitOff ∅ :=
    idele_classGroup_ker_eq d hd_ker hd_principal
  ext a
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff]
  change c a ∈ H_S ↔ a ∈ principalIdele.range ⊔ idelesUnitOff S
  constructor
  · intro hca
    have hH_le : H_S ≤ (idelesUnitOff S).map c := by
      rw [Subgroup.closure_le]
      rintro _ ⟨⟨w, hw⟩, rfl⟩
      refine ⟨locIdele w (uniformizer w), ?_, ?_⟩
      · change locIdele w (uniformizer w) ∈ idelesUnitOff S
        rw [mem_idelesUnitOff]
        intro v hv
        have hne : v ≠ w := fun h ↦ hv (h ▸ hw)
        simp [locIdele_apply_of_ne hne]
      · simp [c, hd_unif]
    obtain ⟨u, huS, hcu⟩ := hH_le hca
    have hau : a * u⁻¹ ∈ c.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hcu, mul_inv_cancel]
    rw [hc_ker] at hau
    obtain ⟨p, hp, v, hv, hpv⟩ := Subgroup.mem_sup.1 hau
    refine Subgroup.mem_sup.2 ⟨p, hp, v * u,
      mul_mem (idelesUnitOff_mono (Set.empty_subset S) hv) huS, ?_⟩
    calc p * (v * u) = (p * v) * u := (mul_assoc _ _ _).symm
      _ = (a * u⁻¹) * u := by rw [hpv]
      _ = a := by rw [mul_assoc, inv_mul_cancel, mul_one]
  · intro ha
    obtain ⟨_, ⟨x, rfl⟩, u, huS, rfl⟩ := Subgroup.mem_sup.1 ha
    have hx1 : c (principalIdele x) = 1 := by
      have hxker : principalIdele x ∈ c.ker := by
        rw [hc_ker]; exact Subgroup.mem_sup_left ⟨x, rfl⟩
      exact hxker
    rw [map_mul, hx1, one_mul]
    let Tfin : Finset (FinPlace K) := (finite_setOf_valued_val_ne_one u).toFinset
    let b : (𝔸f K)ˣ :=
      ∏ w ∈ Tfin, locIdele w (uniformizer w) ^ (-WithZero.log (Valued.v (u.val w)))
    have hbu : b⁻¹ * u ∈ idelesUnitOff ∅ := by
      rw [mem_idelesUnitOff]
      intro w _
      have hbw : Valued.v (b.val w) = Valued.v (u.val w) := by
        have hb_at : ideleAt w b =
            if w ∈ Tfin then uniformizer w ^ (-WithZero.log (Valued.v (u.val w))) else 1 := by
          rw [show b = _ from rfl, map_prod]
          by_cases hw : w ∈ Tfin
          · rw [ite_eq_left hw, Finset.prod_eq_single w]
            · rw [map_zpow, ideleAt_locIdele]
            · intro v _ hne; rw [map_zpow, ideleAt_locIdele_of_ne hne.symm, one_zpow]
            · intro h; exact (h hw).elim
          · rw [ite_eq_right hw]
            refine Finset.prod_eq_one fun v hv ↦ ?_
            have hne : w ≠ v := fun h ↦ hw (h ▸ hv)
            rw [map_zpow, ideleAt_locIdele_of_ne hne, one_zpow]
        have hval_b : b.val w = ((ideleAt w b : (LocField w)ˣ) : LocField w) := rfl
        rw [hval_b, hb_at]
        split_ifs with hw
        · rw [Units.val_zpow_eq_zpow_val, map_zpow₀, v_uniformizer, ← WithZero.exp_zsmul]
          have hexp : (-WithZero.log (Valued.v (u.val w))) • (-1 : ℤ) = WithZero.log (Valued.v (u.val w)) := by
            simp
          rw [hexp]
          refine WithZero.exp_log ?_
          exact (Valuation.ne_zero_iff _).2 (right_ne_zero_of_mul_eq_one (idele_inv_val_mul_val u w))
        · rw [Units.val_one, map_one]
          by_contra hne
          exact hw ((Set.Finite.mem_toFinset _).2 (Ne.symm hne))
      change Valued.v ((b⁻¹ : (𝔸f K)ˣ).val w * u.val w) = 1
      rw [map_mul, ← hbw, ← map_mul, idele_inv_val_mul_val b w, map_one]
    have hcu : c u = c b := by
      have h1 : c (b⁻¹ * u) = 1 := by
        have : b⁻¹ * u ∈ c.ker := by rw [hc_ker]; exact Subgroup.mem_sup_right hbu
        exact this
      rw [map_mul, map_inv, _root_.inv_mul_eq_one] at h1
      exact h1.symm
    rw [hcu]
    simp only [b, map_prod, map_zpow]
    refine prod_mem fun w hw ↦ zpow_mem ?_ _
    have hwS : w ∈ S := by
      by_contra hnot
      have h1 := mem_idelesUnitOff.1 huS w hnot
      exact (Set.Finite.mem_toFinset _).1 hw h1
    exact Subgroup.subset_closure ⟨⟨w, hwS⟩, by simp [c, hd_unif]⟩

/-- Special case `T = ∅`: `IdeleRayClassGroup K S ∅` is canonically isomorphic to
`ClassGroup (𝓞 K)` modulo the subgroup generated by the classes of primes in `S`,
i.e., `Cl(𝓞_K[S⁻¹])`. -/
def ideleRayClassGroupEmptyRayEquiv (S : Set (FinPlace K)) :
    IdeleRayClassGroup K S ∅ ≃*
      ClassGroup (𝓞 K) ⧸ Subgroup.closure
        (Set.range fun w : S ↦
          ClassGroup.mk K (FractionalIdeal.mk0 K
            ⟨w.1.asIdeal, mem_nonZeroDivisors_of_ne_zero w.1.ne_bot⟩)) := by
  let d := (exists_idele_divisor_hom (K := K)).choose
  have hd := (exists_idele_divisor_hom (K := K)).choose_spec
  let H_S : Subgroup (ClassGroup (𝓞 K)) := Subgroup.closure
    (Set.range fun w : S ↦
      ClassGroup.mk K (FractionalIdeal.mk0 K
        ⟨w.1.asIdeal, mem_nonZeroDivisors_of_ne_zero w.1.ne_bot⟩))
  let q : (𝔸f K)ˣ →* ClassGroup (𝓞 K) ⧸ H_S := (QuotientGroup.mk' H_S).comp ((ClassGroup.mk K).comp d)
  have hq_surj : Function.Surjective q := fun C ↦ by
    obtain ⟨C₀, rfl⟩ := QuotientGroup.mk'_surjective H_S C
    obtain ⟨I, rfl⟩ := classGroup_mk_surjective (K := K) C₀
    obtain ⟨a, rfl⟩ := exists_idele_divisor_hom_surjective d hd.2.2.1 hd.2.2.2 I
    exact ⟨a, rfl⟩
  have hq_ker : q.ker = principalIdele.range ⊔ rayIdeleSubgroup K S ∅ :=
    ideleRayClassGroupEmptyRay_ker S d hd.2.1 hd.2.2.1 hd.2.2.2
  exact (QuotientGroup.quotientMulEquivOfEq hq_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective q hq_surj)

end IdelicRayClassGroup

/-! ## Section 2: Ideal-theoretic `S`-localized `T`-ray class group and isomorphism -/

section IdealRayClassGroup

variable {K : Type*} [Field K] [NumberField K]

/-- `K_T^×`: nonzero elements of `K` congruent to `1` modulo every prime `w ∈ T`
(identical to `New.BrumerStark.smoothUnits`). -/
def smoothUnits (K : Type*) [Field K] [NumberField K] (T : Set (FinPlace K)) : Subgroup Kˣ where
  carrier := {x | ∀ w ∈ T, w.valuation K ((x : K) - 1) < 1}
  one_mem' := fun _ _ ↦ by simp
  mul_mem' {x y} hx hy w hw := by
    have hx1 : w.valuation K (x : K) = 1 := by
      have h := Valuation.map_add_eq_of_lt_left (w.valuation K) (x := (1 : K)) (y := (x : K) - 1)
        (by simpa using hx w hw)
      simpa using h
    have heq : ((x * y : Kˣ) : K) - 1 = (x : K) * ((y : K) - 1) + ((x : K) - 1) := by
      push_cast; ring
    rw [heq]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ (hx w hw))
    rw [map_mul, hx1, one_mul]
    exact hy w hw
  inv_mem' {x} hx w hw := by
    have hx1 : w.valuation K (x : K) = 1 := by
      have h := Valuation.map_add_eq_of_lt_left (w.valuation K) (x := (1 : K)) (y := (x : K) - 1)
        (by simpa using hx w hw)
      simpa using h
    have heq : ((x⁻¹ : Kˣ) : K) - 1 = -((x⁻¹ : Kˣ) : K) * ((x : K) - 1) := by
      rw [neg_mul, mul_sub, Units.inv_mul, mul_one]; ring
    rw [heq, map_mul, Valuation.map_neg, Units.val_inv_eq_inv_val, map_inv₀, hx1, inv_one, one_mul]
    exact hx w hw

@[simp]
lemma mem_smoothUnits {T : Set (FinPlace K)} {x : Kˣ} :
    x ∈ smoothUnits K T ↔ ∀ w ∈ T, w.valuation K ((x : K) - 1) < 1 := Iff.rfl

/-- The order of a nonzero element `x ∈ Kˣ` at a finite place `w`. -/
def ordAt (K : Type*) [Field K] [NumberField K] (w : FinPlace K) : Additive Kˣ →+ ℤ where
  toFun x := -WithZero.log (w.valuation K (x.toMul : K))
  map_zero' := by simp
  map_add' x y := by
    change -WithZero.log (w.valuation K ((x.toMul : K) * (y.toMul : K))) = _
    rw [map_mul, WithZero.log_mul (by simp) (by simp)]
    ring

lemma exp_neg_ordAt (w : FinPlace K) (x : Kˣ) :
    WithZero.exp (-ordAt K w (Additive.ofMul x)) = w.valuation K (x : K) := by
  simp [ordAt, WithZero.exp_log]

lemma finite_ordAt_ne_zero (x : Kˣ) :
    {w : FinPlace K | ordAt K w (Additive.ofMul x) ≠ 0}.Finite := by
  refine (finite_setOf_valued_val_ne_one (principalIdele x)).subset fun w hw ↦ ?_
  intro h1
  apply hw
  have hval : w.valuation K (x : K) = 1 := by
    simpa [principalIdele] using h1
  simp [ordAt, hval]

/-- Free abelian group of divisors supported outside `U ⊆ FinPlace K`. -/
abbrev DivisorsOff (K : Type*) [Field K] [NumberField K] (U : Set (FinPlace K)) : Type _ :=
  ↥Uᶜ →₀ ℤ

/-- Principal divisor map `K_T^× → DivisorsOff K (S ∪ T)`. -/
def principalDivisorOff (K : Type*) [Field K] [NumberField K] (S T : Set (FinPlace K)) :
    Additive (smoothUnits K T) →+ DivisorsOff K (S ∪ T) where
  toFun x :=
    Finsupp.ofSupportFinite (fun w : ↥(S ∪ T)ᶜ ↦ ordAt K w.1 (Additive.ofMul x.toMul.1)) <|
      (finite_ordAt_ne_zero x.toMul.1).preimage Subtype.val_injective.injOn
  map_zero' := by
    ext w
    simp [Finsupp.ofSupportFinite_coe]
  map_add' x y := by
    ext w
    change ordAt K w.1 (Additive.ofMul (x.toMul.1 * y.toMul.1)) =
      ordAt K w.1 (Additive.ofMul x.toMul.1) + ordAt K w.1 (Additive.ofMul y.toMul.1)
    rw [ofMul_mul, map_add]

@[simp]
lemma principalDivisorOff_apply (S T : Set (FinPlace K)) (x : smoothUnits K T)
    (w : ↥(S ∪ T)ᶜ) :
    principalDivisorOff K S T (Additive.ofMul x) w = ordAt K w.1 (Additive.ofMul x.1) := by
  simp [principalDivisorOff, Finsupp.ofSupportFinite_coe]

/-- Ideal-theoretic `S`-localized `T`-ray class group `Cl_S^T(K) = Div(K \ (S ∪ T)) / div(K_T^×)`. -/
abbrev IdealRayClassGroup (K : Type*) [Field K] [NumberField K] (S T : Set (FinPlace K)) :
    Type _ :=
  DivisorsOff K (S ∪ T) ⧸ (principalDivisorOff K S T).range

/-- Weak approximation at a finite set `T` of places: every finite idele `a` can be multiplied
by a principal idele `x ∈ Kˣ` so that `x * a` is a principal unit (`≡ 1 mod w`) at every `w ∈ T`. -/
lemma exists_principalIdele_mul_mem_principalUnits {T : Set (FinPlace K)} (hT : T.Finite)
    (a : (𝔸f K)ˣ) :
    ∃ x : Kˣ, ∀ w ∈ T, Valued.v (((principalIdele x * a).val w : LocField w) - 1) < 1 := by
  have h_near : ∀ᶠ z in nhds (a⁻¹ : (𝔸f K)ˣ).val,
      z ≠ 0 ∧ ∀ w ∈ T, Valued.v (z w - (a⁻¹ : (𝔸f K)ˣ).val w) <
        Valued.v ((a⁻¹ : (𝔸f K)ˣ).val w) := by
    refine (eventually_ne_nhds (a⁻¹ : (𝔸f K)ˣ).ne_zero).and (hT.eventually_all.mpr fun w _ ↦ ?_)
    have hne : ((a⁻¹ : (𝔸f K)ˣ).val w : LocField w) ≠ 0 :=
      left_ne_zero_of_mul_eq_one (idele_inv_val_mul_val a w)
    have hpos : Valued.v ((a⁻¹ : (𝔸f K)ˣ).val w) ≠ 0 := (Valuation.ne_zero_iff _).2 hne
    let γ : (Valued.v (R := LocField w)).ValueGroup₀ := Valued.v.restrict ((a⁻¹ : (𝔸f K)ˣ).val w)
    have hγ_emb : MonoidWithZeroHom.ValueGroup₀.embedding γ =
        Valued.v ((a⁻¹ : (𝔸f K)ˣ).val w) := by
      simp [γ]
    have hball : IsOpen {y : LocField w | Valued.v (y - (a⁻¹ : (𝔸f K)ˣ).val w) <
        Valued.v ((a⁻¹ : (𝔸f K)ˣ).val w)} := by
      have hset : {y : LocField w | Valued.v (y - (a⁻¹ : (𝔸f K)ˣ).val w) <
          Valued.v ((a⁻¹ : (𝔸f K)ˣ).val w)} =
          (fun y : LocField w ↦ y - (a⁻¹ : (𝔸f K)ˣ).val w) ⁻¹'
            {y : LocField w | Valued.v.restrict y < γ} := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Valued.v.restrict_lt_iff_lt_embedding, hγ_emb]
      rw [hset]
      exact (Valued.isOpen_ball (LocField w) γ).preimage (continuous_id.sub continuous_const)
    have hmem : (a⁻¹ : (𝔸f K)ˣ).val w ∈ {y : LocField w |
        Valued.v (y - (a⁻¹ : (𝔸f K)ˣ).val w) < Valued.v ((a⁻¹ : (𝔸f K)ˣ).val w)} := by
      simp [zero_lt_iff.2 hpos]
    exact (continuous_evalAt w).tendsto _ (hball.mem_nhds hmem)
  obtain ⟨x, hx_ne, hx_close⟩ : ∃ x : K,
      algebraMap K (𝔸f K) x ≠ 0 ∧ ∀ w ∈ T,
        Valued.v ((algebraMap K (𝔸f K) x) w - (a⁻¹ : (𝔸f K)ˣ).val w) <
          Valued.v ((a⁻¹ : (𝔸f K)ˣ).val w) :=
    denseRange_algebraMap_finAdele.mem_nhds h_near
  have hx0 : x ≠ 0 := fun h0 ↦ hx_ne (by simp [h0])
  refine ⟨Units.mk0 x hx0, fun w hw ↦ ?_⟩
  have hmul : (a⁻¹ : (𝔸f K)ˣ).val w * a.val w = 1 := idele_inv_val_mul_val a w
  have h_eq : (((principalIdele (Units.mk0 x hx0) * a).val w : LocField w) - 1) =
      ((algebraMap K (𝔸f K) x) w - (a⁻¹ : (𝔸f K)ˣ).val w) * a.val w := by
    change (algebraMap K (𝔸f K) x) w * a.val w - 1 = _
    linear_combination hmul
  rw [h_eq, map_mul]
  have hv_pos : (0 : WithZero (Multiplicative ℤ)) < Valued.v (a.val w) := by
    have hne : (a.val w : LocField w) ≠ 0 := right_ne_zero_of_mul_eq_one hmul
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hne)
  calc Valued.v ((algebraMap K (𝔸f K) x) w - (a⁻¹ : (𝔸f K)ˣ).val w) * Valued.v (a.val w)
      < Valued.v ((a⁻¹ : (𝔸f K)ˣ).val w) * Valued.v (a.val w) :=
        mul_lt_mul_of_pos_right (hx_close w hw) hv_pos
    _ = Valued.v ((a⁻¹ : (𝔸f K)ˣ).val w * a.val w) := (map_mul _ _ _).symm
    _ = 1 := by rw [hmul, map_one]

/-- Helper homomorphism sending a divisor off `S ∪ T` to the product of local uniformizer ideles. -/
private def divisorToIdele (K : Type*) [Field K] [NumberField K] (U : Set (FinPlace K)) :
    DivisorsOff K U →+ Additive (𝔸f K)ˣ :=
  Finsupp.liftAddHom fun w : ↥Uᶜ ↦
    AddMonoidHom.mk' (fun n : ℤ ↦ Additive.ofMul (locIdele w.1 (uniformizer w.1) ^ n))
      (fun m n ↦ by simp [zpow_add, ofMul_mul])

private lemma divisorToIdele_apply (U : Set (FinPlace K)) (D : DivisorsOff K U) :
    (divisorToIdele K U D).toMul =
      ∏ w ∈ D.support, locIdele w.1 (uniformizer w.1) ^ D w := by
  classical
  simp only [divisorToIdele, Finsupp.liftAddHom_apply, Finsupp.sum, toMul_sum]
  rfl

private lemma ideleAt_divisorToIdele_of_mem {U : Set (FinPlace K)} (D : DivisorsOff K U)
    {w : FinPlace K} (hw : w ∈ U) :
    ideleAt w (divisorToIdele K U D).toMul = 1 := by
  classical
  rw [divisorToIdele_apply, map_prod]
  refine Finset.prod_eq_one fun v _ ↦ ?_
  have hne : w ≠ v.1 := fun h ↦ v.2 (h ▸ hw)
  rw [map_zpow, ideleAt_locIdele_of_ne hne, one_zpow]

private lemma val_divisorToIdele_of_notMem {U : Set (FinPlace K)} (D : DivisorsOff K U)
    {w : FinPlace K} (hw : w ∉ U) :
    Valued.v ((divisorToIdele K U D).toMul.val w) = WithZero.exp (-D ⟨w, hw⟩) := by
  classical
  have h1 : ideleAt w (divisorToIdele K U D).toMul = uniformizer w ^ D ⟨w, hw⟩ := by
    rw [divisorToIdele_apply, map_prod]
    by_cases hmem : (⟨w, hw⟩ : ↥Uᶜ) ∈ D.support
    · rw [Finset.prod_eq_single ⟨w, hw⟩]
      · rw [map_zpow, ideleAt_locIdele]
      · intro v _ hne
        have hne' : w ≠ v.1 := fun h ↦ hne (Subtype.ext h.symm)
        rw [map_zpow, ideleAt_locIdele_of_ne hne', one_zpow]
      · intro h; exact (h hmem).elim
    · have h0 : D ⟨w, hw⟩ = 0 := Finsupp.notMem_support_iff.1 hmem
      rw [h0, zpow_zero]
      refine Finset.prod_eq_one fun v hv ↦ ?_
      have hne' : w ≠ v.1 := fun h ↦ hmem (by rwa [show (⟨w, hw⟩ : ↥Uᶜ) = v from Subtype.ext h])
      rw [map_zpow, ideleAt_locIdele_of_ne hne', one_zpow]
  have h2 : (divisorToIdele K U D).toMul.val w = ((uniformizer w ^ D ⟨w, hw⟩ : (LocField w)ˣ) : LocField w) :=
    congrArg Units.val h1
  rw [h2, Units.val_zpow_eq_zpow_val, map_zpow₀, v_uniformizer, ← WithZero.exp_zsmul]
  simp

private lemma ideleRayClassGroupEquivIdeal_ker_le (S T : Set (FinPlace K)) :
    (principalDivisorOff K S T).range ≤
      (((QuotientGroup.mk' (principalIdele.range ⊔ rayIdeleSubgroup K S T)).toAdditive).comp
        (divisorToIdele K (S ∪ T))).ker := by
  let H : Subgroup (𝔸f K)ˣ := principalIdele.range ⊔ rayIdeleSubgroup K S T
  rintro _ ⟨x, rfl⟩
  change QuotientGroup.mk (s := H) (divisorToIdele K (S ∪ T) (principalDivisorOff K S T x)).toMul = 1
  rw [QuotientGroup.eq_one_iff]
  let b : (𝔸f K)ˣ := (divisorToIdele K (S ∪ T) (principalDivisorOff K S T x)).toMul
  have hbu : (principalIdele x.toMul.1)⁻¹ * b ∈ rayIdeleSubgroup K S T := by
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · have hbw : ideleAt w b = 1 := ideleAt_divisorToIdele_of_mem _ (Or.inr hw)
      have hbw' : (b.val w : LocField w) = 1 := congrArg Units.val hbw
      have hx_inv : ((principalIdele x.toMul.1)⁻¹ * b).val w =
          ((principalIdele (x.toMul.1)⁻¹).val w : LocField w) := by
        change ((principalIdele x.toMul.1)⁻¹).val w * b.val w = _
        rw [hbw', mul_one, ← map_inv]
      rw [hx_inv]
      have hxinv_mem : (x.toMul.1)⁻¹ ∈ smoothUnits K T := inv_mem x.toMul.2
      have hval : Valued.v (((principalIdele (x.toMul.1)⁻¹).val w : LocField w) - 1) =
          w.valuation K ((((x.toMul.1)⁻¹ : Kˣ) : K) - 1) := by
        have halg : ((principalIdele (x.toMul.1)⁻¹).val w : LocField w) - 1 =
            algebraMap K (LocField w) ((((x.toMul.1)⁻¹ : Kˣ) : K) - 1) := by
          rw [map_sub, map_one]; rfl
        rw [halg]
        exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _
      rw [hval]
      exact hxinv_mem w hw
    · have hbv : Valued.v (b.val w) = WithZero.exp (-ordAt K w (Additive.ofMul x.toMul.1)) := by
        change Valued.v ((divisorToIdele K (S ∪ T) (principalDivisorOff K S T x)).toMul.val w) = _
        rw [val_divisorToIdele_of_notMem _ hw]
        congr 2
      have hxv : Valued.v ((principalIdele x.toMul.1).val w) =
          WithZero.exp (-ordAt K w (Additive.ofMul x.toMul.1)) := by
        rw [exp_neg_ordAt]
        exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _
      have hmul : ((principalIdele x.toMul.1)⁻¹).val w * (principalIdele x.toMul.1).val w = 1 :=
        idele_inv_val_mul_val (principalIdele x.toMul.1) w
      change Valued.v (((principalIdele x.toMul.1)⁻¹).val w * b.val w) = 1
      rw [map_mul, hbv, ← hxv, ← map_mul, hmul, map_one]
  refine Subgroup.mem_sup.2 ⟨principalIdele x.toMul.1, ⟨x.toMul.1, rfl⟩,
    (principalIdele x.toMul.1)⁻¹ * b, hbu, _root_.mul_inv_cancel_left _ _⟩

private lemma ideleRayClassGroupEquivIdeal_bijective {S T : Set (FinPlace K)} (hT : T.Finite) :
    Function.Bijective
      (QuotientAddGroup.lift (principalDivisorOff K S T).range
        (((QuotientGroup.mk' (principalIdele.range ⊔ rayIdeleSubgroup K S T)).toAdditive).comp
          (divisorToIdele K (S ∪ T)))
        (ideleRayClassGroupEquivIdeal_ker_le S T)) := by
  classical
  let H : Subgroup (𝔸f K)ˣ := principalIdele.range ⊔ rayIdeleSubgroup K S T
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨D, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    have hbH : (divisorToIdele K (S ∪ T) D).toMul ∈ H :=
      (QuotientGroup.eq_one_iff _).1 hq
    obtain ⟨_, ⟨x, rfl⟩, u, hu, hxu⟩ := Subgroup.mem_sup.1 hbH
    have hx_smooth : x ∈ smoothUnits K T := by
      intro w hw
      have hbw : (divisorToIdele K (S ∪ T) D).toMul.val w = 1 :=
        congrArg Units.val (ideleAt_divisorToIdele_of_mem D (Or.inr hw))
      have hxu_w : (principalIdele x).val w * u.val w = 1 := by
        have := congrArg (fun a : (𝔸f K)ˣ ↦ a.val w) hxu
        simpa [hbw] using this
      have hx_eq : (principalIdele x).val w = (u⁻¹ : (𝔸f K)ˣ).val w := by
        have hu_inv : u.val w * (u⁻¹ : (𝔸f K)ˣ).val w = 1 := idele_val_mul_inv_val u w
        calc (principalIdele x).val w
            = (principalIdele x).val w * (u.val w * (u⁻¹ : (𝔸f K)ˣ).val w) := by
                rw [hu_inv, mul_one]
          _ = ((principalIdele x).val w * u.val w) * (u⁻¹ : (𝔸f K)ˣ).val w :=
                (mul_assoc _ _ _).symm
          _ = (u⁻¹ : (𝔸f K)ˣ).val w := by rw [hxu_w, one_mul]
      have hval : w.valuation K ((x : K) - 1) =
          Valued.v (((u⁻¹ : (𝔸f K)ˣ).val w : LocField w) - 1) := by
        rw [← hx_eq]
        change w.valuation K ((x : K) - 1) =
          Valued.v (algebraMap K (LocField w) (x : K) - algebraMap K (LocField w) 1)
        rw [← map_sub]
        exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _).symm
      rw [hval]
      exact (inv_mem hu).1 w hw
    have hD_eq : D = principalDivisorOff K S T (Additive.ofMul ⟨x, hx_smooth⟩) := by
      ext ⟨w, hw⟩
      rw [principalDivisorOff_apply]
      have hbv := val_divisorToIdele_of_notMem D hw
      have hxu_v : Valued.v ((divisorToIdele K (S ∪ T) D).toMul.val w) =
          Valued.v ((principalIdele x).val w) := by
        rw [← hxu]
        change Valued.v ((principalIdele x).val w * u.val w) = _
        rw [map_mul, hu.2 w hw, mul_one]
      have hxv : Valued.v ((principalIdele x).val w) =
          WithZero.exp (-ordAt K w (Additive.ofMul x)) := by
        rw [exp_neg_ordAt]
        exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _
      have hexp : WithZero.exp (-D ⟨w, hw⟩) = WithZero.exp (-ordAt K w (Additive.ofMul x)) :=
        hbv.symm.trans (hxu_v.trans hxv)
      have hneg : -D ⟨w, hw⟩ = -ordAt K w (Additive.ofMul x) := WithZero.exp_injective hexp
      exact neg_inj.1 hneg
    rw [hD_eq]
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨Additive.ofMul ⟨x, hx_smooth⟩, rfl⟩
  · intro y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y.toMul
    obtain ⟨x, hx⟩ := exists_principalIdele_mul_mem_principalUnits hT a
    let a' : (𝔸f K)ˣ := principalIdele x * a
    let D : DivisorsOff K (S ∪ T) :=
      Finsupp.ofSupportFinite (fun w : ↥(S ∪ T)ᶜ ↦ -WithZero.log (Valued.v (a'.val w.1))) <| by
        refine ((finite_setOf_valued_val_ne_one a').preimage Subtype.val_injective.injOn).subset ?_
        intro w hw h1
        exact hw (by simp [h1])
    refine ⟨QuotientAddGroup.mk D, ?_⟩
    change QuotientGroup.mk (s := H) (divisorToIdele K (S ∪ T) D).toMul = QuotientGroup.mk a
    rw [QuotientGroup.eq]
    let b : (𝔸f K)ˣ := (divisorToIdele K (S ∪ T) D).toMul
    have hba' : b⁻¹ * a' ∈ rayIdeleSubgroup K S T := by
      refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
      · have hbw : (b⁻¹ : (𝔸f K)ˣ).val w = 1 := by
          have := ideleAt_divisorToIdele_of_mem D (Or.inr hw)
          have h1 : ideleAt w b⁻¹ = 1 := by rw [map_inv, this, inv_one]
          exact congrArg Units.val h1
        change Valued.v ((b⁻¹ : (𝔸f K)ˣ).val w * a'.val w - 1) < 1
        rw [hbw, one_mul]
        exact hx w hw
      · have hbv : Valued.v (b.val w) = Valued.v (a'.val w) := by
          rw [val_divisorToIdele_of_notMem D hw]
          change WithZero.exp (-(-WithZero.log (Valued.v (a'.val w)))) = _
          rw [neg_neg, WithZero.exp_log]
          have hmul : (a'⁻¹ : (𝔸f K)ˣ).val w * a'.val w = 1 := idele_inv_val_mul_val a' w
          exact (Valuation.ne_zero_iff _).2 (right_ne_zero_of_mul_eq_one hmul)
        have hbmul : (b⁻¹ : (𝔸f K)ˣ).val w * b.val w = 1 := idele_inv_val_mul_val b w
        change Valued.v ((b⁻¹ : (𝔸f K)ˣ).val w * a'.val w) = 1
        rw [map_mul, ← hbv, ← map_mul, hbmul, map_one]
    refine Subgroup.mem_sup.2 ⟨(principalIdele x)⁻¹, ⟨x⁻¹, map_inv principalIdele x⟩,
      b⁻¹ * a', hba', ?_⟩
    change (principalIdele x)⁻¹ * (b⁻¹ * (principalIdele x * a)) = b⁻¹ * a
    rw [mul_left_comm, _root_.inv_mul_cancel_left]

/-- Canonical additive isomorphism between the idelic and ideal-theoretic `S`-localized `T`-ray
class groups `Cl_S^T(K)`, for any finite `T` disjoint from `S`. -/
def ideleRayClassGroupEquivIdeal {S T : Set (FinPlace K)} (hT : T.Finite)
    (_hST : Disjoint S T) :
    Additive (IdeleRayClassGroup K S T) ≃+ IdealRayClassGroup K S T :=
  (AddEquiv.ofBijective
    (QuotientAddGroup.lift (principalDivisorOff K S T).range
      (((QuotientGroup.mk' (principalIdele.range ⊔ rayIdeleSubgroup K S T)).toAdditive).comp
        (divisorToIdele K (S ∪ T)))
      (ideleRayClassGroupEquivIdeal_ker_le S T))
    (ideleRayClassGroupEquivIdeal_bijective hT)).symm

/-- On a single prime `w ∉ S ∪ T`, `(ideleRayClassGroupEquivIdeal).symm` sends `[w]` to the class
of the local uniformizer idele `locIdele w (uniformizer w)`. -/
@[simp]
theorem ideleRayClassGroupEquivIdeal_symm_mk_single {S T : Set (FinPlace K)} (hT : T.Finite)
    (hST : Disjoint S T) (w : ↥(S ∪ T)ᶜ) :
    (ideleRayClassGroupEquivIdeal hT hST).symm (QuotientAddGroup.mk (Finsupp.single w 1)) =
      Additive.ofMul (QuotientGroup.mk (locIdele w.1 (uniformizer w.1))) := by
  change Additive.ofMul (QuotientGroup.mk
    (s := principalIdele.range ⊔ rayIdeleSubgroup K S T)
    (divisorToIdele K (S ∪ T) (Finsupp.single w 1)).toMul) = _
  congr 2
  simp [divisorToIdele_apply, Finsupp.support_single]

lemma finite_idealRayClassGroup {S T : Set (FinPlace K)} (hT : T.Finite) (hST : Disjoint S T) :
    Finite (IdealRayClassGroup K S T) :=
  let _ := finite_ideleRayClassGroup (K := K) (S := S) hT
  Finite.of_equiv (Additive (IdeleRayClassGroup K S T)) (ideleRayClassGroupEquivIdeal hT hST).toEquiv

end IdealRayClassGroup

/-! ## Section 3: Hensel's lemma for prime-to-`v` roots of principal units in `LocField v` -/

section LocalHensel

variable {K : Type*} [Field K] [NumberField K]

private lemma val_natCast_le_one (v : FinPlace K) (n : ℕ) :
    Valued.v (n : LocField v) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (Valuation.map_add _ _ _).trans (max_le ih (by simp))

/-- The higher-order remainder `((1 + z)^m - 1 - m * z)` of the binomial expansion. -/
private def binomTail (v : FinPlace K) (m : ℕ) (z : LocField v) : LocField v :=
  (1 + z) ^ m - 1 - (m : LocField v) * z

private lemma binomTail_eq_sum (v : FinPlace K) {m : ℕ} (hm : 1 ≤ m) (z : LocField v) :
    binomTail v m z = ∑ k ∈ Finset.Icc 2 m, (Nat.choose m k : LocField v) * z ^ k := by
  have hpow : (1 + z) ^ m = ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : LocField v) * z ^ k := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, mul_comm]
  have hsplit : Finset.range (m + 1) = insert 0 (insert 1 (Finset.Icc 2 m)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [binomTail, hpow, hsplit, Finset.sum_insert, Finset.sum_insert]
  · simp [Nat.choose_zero_right, Nat.choose_one_right]
  · simp
  · simp

private lemma pow_le_pow_of_le_one_left {a : WithZero (Multiplicative ℤ)} (ha : a ≤ 1)
    {m n : ℕ} (hmn : m ≤ n) : a ^ n ≤ a ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add]
  calc a ^ m * a ^ k ≤ a ^ m * 1 := mul_le_mul' le_rfl (pow_le_one' ha k)
    _ = a ^ m := mul_one _

private lemma val_binomTail_le (v : FinPlace K) {m : ℕ} (hm : 1 ≤ m) {z : LocField v}
    (hz : Valued.v z ≤ 1) :
    Valued.v (binomTail v m z) ≤ Valued.v z ^ 2 := by
  rw [binomTail_eq_sum v hm]
  refine (Valuation.map_sum_le Valued.v fun k hk ↦ ?_)
  have hk2 : 2 ≤ k := (Finset.mem_Icc.1 hk).1
  rw [map_mul, map_pow]
  calc Valued.v (Nat.choose m k : LocField v) * Valued.v z ^ k
      ≤ 1 * Valued.v z ^ 2 := mul_le_mul' (val_natCast_le_one v _) (pow_le_pow_of_le_one_left hz hk2)
    _ = Valued.v z ^ 2 := one_mul _

private lemma val_binomTail_sub_le (v : FinPlace K) {m : ℕ} (hm : 1 ≤ m) {z₁ z₂ : LocField v}
    (hz₁ : Valued.v z₁ ≤ 1) (hz₂ : Valued.v z₂ ≤ 1) :
    Valued.v (binomTail v m z₁ - binomTail v m z₂) ≤
      max (Valued.v z₁) (Valued.v z₂) * Valued.v (z₁ - z₂) := by
  rw [binomTail_eq_sum v hm, binomTail_eq_sum v hm, ← Finset.sum_sub_distrib]
  refine (Valuation.map_sum_le Valued.v fun k hk ↦ ?_)
  have hk2 : 2 ≤ k := (Finset.mem_Icc.1 hk).1
  have hdiff : (Nat.choose m k : LocField v) * z₁ ^ k - (Nat.choose m k : LocField v) * z₂ ^ k =
      (Nat.choose m k : LocField v) * ((z₁ - z₂) * ∑ j ∈ Finset.range k, z₁ ^ j * z₂ ^ (k - 1 - j)) := by
    rw [← mul_sub, ← geom_sum₂_mul]
    ring
  rw [hdiff, map_mul, map_mul]
  have hsum : Valued.v (∑ j ∈ Finset.range k, z₁ ^ j * z₂ ^ (k - 1 - j)) ≤
      max (Valued.v z₁) (Valued.v z₂) := by
    refine (Valuation.map_sum_le Valued.v fun j hj ↦ ?_)
    have hjk : j < k := Finset.mem_range.1 hj
    rw [map_mul, map_pow, map_pow]
    by_cases hj0 : j = 0
    · subst hj0
      have hk1 : 1 ≤ k - 1 := by omega
      calc Valued.v z₁ ^ 0 * Valued.v z₂ ^ (k - 1 - 0)
          = Valued.v z₂ ^ (k - 1) := by simp
        _ ≤ Valued.v z₂ ^ 1 := pow_le_pow_of_le_one_left hz₂ hk1
        _ = Valued.v z₂ := pow_one _
        _ ≤ max (Valued.v z₁) (Valued.v z₂) := le_max_right _ _
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      calc Valued.v z₁ ^ j * Valued.v z₂ ^ (k - 1 - j)
          ≤ Valued.v z₁ ^ 1 * 1 := mul_le_mul' (pow_le_pow_of_le_one_left hz₁ hj1) (pow_le_one' hz₂ _)
        _ = Valued.v z₁ := by simp
        _ ≤ max (Valued.v z₁) (Valued.v z₂) := le_max_left _ _
  calc Valued.v (Nat.choose m k : LocField v) *
        (Valued.v (z₁ - z₂) * Valued.v (∑ j ∈ Finset.range k, z₁ ^ j * z₂ ^ (k - 1 - j)))
      ≤ 1 * (Valued.v (z₁ - z₂) * max (Valued.v z₁) (Valued.v z₂)) :=
        mul_le_mul' (val_natCast_le_one v _) (mul_le_mul' le_rfl hsum)
    _ = max (Valued.v z₁) (Valued.v z₂) * Valued.v (z₁ - z₂) := by rw [one_mul, mul_comm]

/-- A principal unit has a principal `m`-th root when `m` is invertible at the place. -/
lemma exists_principal_pow_root (v : FinPlace K) {m : ℕ}
    (hm : Valued.v (m : LocField v) = 1) {a : LocField v} (ha : Valued.v (a - 1) < 1) :
    ∃ u : (LocField v)ˣ, (u : LocField v) ^ m = a ∧ Valued.v ((u : LocField v) - 1) < 1 := by
  have hm_ne : (m : LocField v) ≠ 0 := fun h0 ↦ by simp [h0] at hm
  have hm1 : 1 ≤ m := by
    by_contra h
    have hm0 : m = 0 := by omega
    subst hm0
    simp at hm
  have ha_val_le : Valued.v (a - 1) ≤ WithZero.exp (-1 : ℤ) := by
    by_cases h0 : Valued.v (a - 1) = 0
    · rw [h0]; exact bot_le
    · obtain ⟨n, hn⟩ := WithZero.ne_zero_iff_exists.1 h0
      have h_lt : (n : WithZero (Multiplicative ℤ)) < WithZero.exp (0 : ℤ) := by
        simpa [hn] using ha
      have h_lt_add : Multiplicative.toAdd n < 0 :=
        Multiplicative.toAdd_lt.2 (WithZero.coe_lt_coe.1 h_lt)
      have h_le : n ≤ Multiplicative.ofAdd (-1 : ℤ) :=
        Multiplicative.toAdd_le.1 (by simpa using (show Multiplicative.toAdd n ≤ -1 by omega))
      rw [← hn]
      exact WithZero.coe_le_coe.2 h_le
  let step : LocField v → LocField v := fun z ↦ (a - 1 - binomTail v m z) / (m : LocField v)
  let y : ℕ → LocField v := fun n ↦ Nat.rec 0 (fun _ prev ↦ step prev) n
  have hy_val (n : ℕ) : Valued.v (y n) ≤ Valued.v (a - 1) := by
    induction n with
    | zero => simp [y]
    | succ n ih =>
      show Valued.v ((a - 1 - binomTail v m (y n)) / (m : LocField v)) ≤ Valued.v (a - 1)
      rw [map_div₀, hm, div_one]
      have h1 : Valued.v (y n) ≤ 1 := ih.trans ha.le
      have htail : Valued.v (binomTail v m (y n)) ≤ Valued.v (a - 1) :=
        (val_binomTail_le v hm1 h1).trans <| by
          calc Valued.v (y n) ^ 2 = Valued.v (y n) * Valued.v (y n) := sq _
            _ ≤ Valued.v (a - 1) * 1 := mul_le_mul' ih h1
            _ = Valued.v (a - 1) := mul_one _
      exact (Valuation.map_sub _ _ _).trans (max_le le_rfl htail)
  have hy_step (n : ℕ) : Valued.v (y (n + 1) - y n) ≤ WithZero.exp (-(n + 1 : ℤ)) := by
    induction n with
    | zero =>
      show Valued.v ((a - 1 - binomTail v m 0) / (m : LocField v) - 0) ≤ WithZero.exp (-(0 + 1 : ℤ))
      have h0 : binomTail v m 0 = 0 := by simp [binomTail]
      simpa [h0, map_div₀, hm] using ha_val_le
    | succ n ih =>
      have hdiff : y (n + 2) - y (n + 1) =
          -(binomTail v m (y (n + 1)) - binomTail v m (y n)) / (m : LocField v) := by
        show (a - 1 - binomTail v m (y (n + 1))) / (m : LocField v) -
            (a - 1 - binomTail v m (y n)) / (m : LocField v) = _
        field_simp [hm_ne]
        ring
      rw [hdiff, map_div₀, hm, div_one, Valuation.map_neg]
      have hmax : max (Valued.v (y (n + 1))) (Valued.v (y n)) ≤ WithZero.exp (-1 : ℤ) :=
        (max_le (hy_val (n + 1)) (hy_val n)).trans ha_val_le
      calc Valued.v (binomTail v m (y (n + 1)) - binomTail v m (y n))
          ≤ max (Valued.v (y (n + 1))) (Valued.v (y n)) * Valued.v (y (n + 1) - y n) :=
            val_binomTail_sub_le v hm1 ((hy_val (n + 1)).trans ha.le) ((hy_val n).trans ha.le)
        _ ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (-(n + 1 : ℤ)) := mul_le_mul' hmax ih
        _ = WithZero.exp (-((n + 1 : ℕ) + 1 : ℤ)) := by
            rw [← WithZero.exp_add]; congr 1; push_cast; ring
  have hy_dist (N : ℕ) {n k : ℕ} (hn : N ≤ n) (hk : n ≤ k) :
      Valued.v (y k - y n) ≤ WithZero.exp (-(N + 1 : ℤ)) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => simp
    | succ d ih =>
      have h_split : y (n + (d + 1)) - y n = (y (n + d + 1) - y (n + d)) + (y (n + d) - y n) := by
        rw [Nat.add_assoc]; ring
      rw [h_split]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ (ih (Nat.le_add_right n d)))
      refine (hy_step (n + d)).trans ?_
      rw [WithZero.exp_le_exp]
      omega
  have hy_cauchy : CauchySeq y := by
    rw [cauchySeq_iff]
    intro U hU
    obtain ⟨γ, -, hγ_sub⟩ := (Valued.hasBasis_uniformity (LocField v)
      (WithZero (Multiplicative ℤ))).mem_iff.1 hU
    have hγ_ne : (MonoidWithZeroHom.ValueGroup₀.embedding γ.val :
        WithZero (Multiplicative ℤ)) ≠ 0 := by simp
    obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.1 hγ_ne
    let N : ℕ := (-Multiplicative.toAdd k).toNat + 1
    refine ⟨N, fun n hn j hj ↦ hγ_sub ?_⟩
    have h_lt : WithZero.exp (-(N + 1 : ℤ)) <
        MonoidWithZeroHom.ValueGroup₀.embedding γ.val := by
      rw [← hk]
      exact WithZero.coe_lt_coe.2 (Multiplicative.toAdd_lt.1 (by
        change -(N + 1 : ℤ) < Multiplicative.toAdd k
        dsimp only [N]
        omega))
    have h_dist : Valued.v (y j - y n) < MonoidWithZeroHom.ValueGroup₀.embedding γ.val := by
      rcases le_total n j with hnj | hjn
      · exact (hy_dist N hn hnj).trans_lt h_lt
      · rw [← Valuation.map_neg, neg_sub]
        exact (hy_dist N hj hjn).trans_lt h_lt
    exact Valued.v.restrict_lt_iff_lt_embedding.2 h_dist
  obtain ⟨y_lim, (hy_lim : Tendsto y atTop (𝓝 y_lim))⟩ := CompleteSpace.complete hy_cauchy
  have h_cont : Continuous step := by
    unfold step binomTail
    fun_prop
  have h_lim1 : Tendsto (fun n ↦ y (n + 1)) atTop (𝓝 (step y_lim)) :=
    (h_cont.tendsto y_lim).comp hy_lim
  have h_lim2 : Tendsto (fun n ↦ y (n + 1)) atTop (𝓝 y_lim) :=
    hy_lim.comp (tendsto_add_atTop_nat 1)
  have h_fix : y_lim = step y_lim := tendsto_nhds_unique h_lim2 h_lim1
  have h_pow : (1 + y_lim) ^ m = a := by
    have hmy : (m : LocField v) * y_lim = a - 1 - binomTail v m y_lim := by
      conv_lhs => rw [h_fix]
      exact mul_div_cancel₀ _ hm_ne
    unfold binomTail at hmy
    linear_combination hmy
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, zero_sub, Valuation.map_neg, map_one] at ha
    exact lt_irrefl _ ha
  have hu_ne : 1 + y_lim ≠ 0 := fun h0 ↦ ha_ne (by rw [← h_pow, h0, zero_pow (by omega)])
  refine ⟨Units.mk0 (1 + y_lim) hu_ne, h_pow, ?_⟩
  change Valued.v (1 + y_lim - 1) < 1
  rw [add_sub_cancel_left]
  apply Valued.v.restrict_lt_one_iff.mp
  exact (Valued.isClosed_ball (LocField v) 1).mem_of_tendsto hy_lim
    (Filter.Eventually.of_forall fun n ↦ Valued.v.restrict_lt_one_iff.mpr ((hy_val n).trans_lt ha))

/-- Hensel's lemma for `m`-th roots of principal units in the local field. -/
lemma exists_pow_eq_of_val_sub_one_lt_one (v : FinPlace K) {m : ℕ}
    (hm : Valued.v (m : LocField v) = 1) {a : LocField v} (ha : Valued.v (a - 1) < 1) :
    ∃ u : (LocField v)ˣ, (u : LocField v) ^ m = a :=
  (exists_principal_pow_root v hm ha).imp fun _ h ↦ h.1

/-- A principal unit of order dividing an integer invertible at the place is one. -/
lemma eq_one_of_principal_pow (v : FinPlace K) {m : ℕ}
    (hm : Valued.v (m : LocField v) = 1) {x : LocField v}
    (hx : Valued.v (x - 1) < 1) (hpow : x ^ m = 1) : x = 1 := by
  by_contra h
  have hpos : 0 < Valued.v (x - 1) := (Valuation.pos_iff (Valued.v (R := LocField v))).mpr (sub_ne_zero.mpr h)
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hb := val_binomTail_le v (Nat.one_le_iff_ne_zero.mpr hm0) hx.le
  have eq : binomTail v m (x - 1) = -((m : LocField v) * (x - 1)) := by
    simp [binomTail, show 1 + (x - 1) = x by ring, hpow]
  rw [eq, Valuation.map_neg, map_mul, hm, one_mul, sq] at hb
  exact (mul_lt_of_lt_one_right hpos hx).not_ge hb

lemma val_natCast_eq_one_of_notMem {v : FinPlace K} {ℓ : ℕ} (hℓ : (ℓ : 𝓞 K) ∉ v.asIdeal) :
    Valued.v (ℓ : LocField v) = 1 := by
  have h1 : Valued.v (algebraMap K (LocField v) (algebraMap (𝓞 K) K (ℓ : 𝓞 K))) =
      v.valuation K (algebraMap (𝓞 K) K (ℓ : 𝓞 K)) :=
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _
  have h2 : v.valuation K (algebraMap (𝓞 K) K (ℓ : 𝓞 K)) = v.intValuation (ℓ : 𝓞 K) :=
    HeightOneSpectrum.valuation_of_algebraMap v (ℓ : 𝓞 K)
  have h3 : v.intValuation (ℓ : 𝓞 K) = 1 :=
    HeightOneSpectrum.intValuation_eq_one_iff.2 hℓ
  simpa using h1.trans (h2.trans h3)

lemma exists_prime_pow_eq_of_val_sub_one_lt_one {v : FinPlace K} {ℓ B : ℕ}
    (hℓ : (ℓ : 𝓞 K) ∉ v.asIdeal) {u : (LocField v)ˣ}
    (hu : Valued.v ((u : LocField v) - 1) < 1) :
    ∃ x : (LocField v)ˣ, x ^ (ℓ ^ B) = u := by
  have hm : Valued.v (((ℓ ^ B : ℕ) : LocField v)) = 1 := by
    rw [Nat.cast_pow, map_pow, val_natCast_eq_one_of_notMem hℓ, one_pow]
  obtain ⟨x, hx⟩ := exists_pow_eq_of_val_sub_one_lt_one v hm hu
  exact ⟨x, Units.ext (by simpa using hx)⟩

end LocalHensel

/-! ## Section 4: Unified Global CFT Duality for `rayClassChars` -/

section GlobalCFTDuality

open QZ QZChar

/-- Locally constant additive homomorphisms `Γ → M` vanishing on inertia groups away from `T`
and on decomposition groups at `S`. -/
def rayClassChars (Γ K : Type) [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]
    [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
    (O M : Type*) [CommRing O] [AddCommGroup M] [Module O M]
    (S T : Set (FinPlace K)) : Submodule O (Γ → M) where
  carrier := {φ | IsLocallyConstant φ ∧ (∀ x y, φ (x * y) = φ x + φ y) ∧
    (∀ w ∉ T, ∀ A : ClosurePlace, IsPlaceOver A w → ∀ g ∈ inertiaGroup Γ A, φ g = 0) ∧
    (∀ w ∈ S, ∀ A : ClosurePlace, IsPlaceOver A w → ∀ g ∈ decompGroup Γ A, φ g = 0)}
  add_mem' {φ ψ} hφ hψ := by
    refine ⟨hφ.1.add hψ.1, fun x y ↦ ?_, fun w hw A hA g hg ↦ ?_, fun w hw A hA g hg ↦ ?_⟩
    · simp only [Pi.add_apply, hφ.2.1 x y, hψ.2.1 x y]; abel
    · simp only [Pi.add_apply, hφ.2.2.1 w hw A hA g hg, hψ.2.2.1 w hw A hA g hg, add_zero]
    · simp only [Pi.add_apply, hφ.2.2.2 w hw A hA g hg, hψ.2.2.2 w hw A hA g hg, add_zero]
  zero_mem' := ⟨IsLocallyConstant.const 0, by simp, by simp, by simp⟩
  smul_mem' c φ hφ := by
    refine ⟨hφ.1.comp fun m ↦ c • m, fun x y ↦ ?_, fun w hw A hA g hg ↦ ?_,
      fun w hw A hA g hg ↦ ?_⟩
    · simp only [Pi.smul_apply, hφ.2.1 x y, smul_add]
    · simp only [Pi.smul_apply, hφ.2.2.1 w hw A hA g hg, smul_zero]
    · simp only [Pi.smul_apply, hφ.2.2.2 w hw A hA g hg, smul_zero]

private lemma liftAbelianization_ker {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    {M : Type*} [AddCommGroup M] (φ : Γ → M) (hloc : IsLocallyConstant φ)
    (hmul : ∀ x y, φ (x * y) = φ x + φ y) :
    (_root_.commutator Γ).topologicalClosure ≤
      (MonoidHom.mk' (fun g ↦ Multiplicative.ofAdd (φ g))
        (fun x y ↦ by simp [hmul, ofAdd_add])).ker := by
  let f : Γ →* Multiplicative M := MonoidHom.mk' (fun g ↦ Multiplicative.ofAdd (φ g))
    (fun x y ↦ by simp [hmul, ofAdd_add])
  have hf_loc : IsLocallyConstant f := hloc.comp Multiplicative.ofAdd
  have hker_open : IsOpen (f.ker : Set Γ) := by
    change IsOpen (f ⁻¹' {1})
    exact hf_loc {1}
  have hker_closed : IsClosed (f.ker : Set Γ) := Subgroup.isClosed_of_isOpen f.ker hker_open
  have hcomm : _root_.commutator Γ ≤ f.ker := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    change f (x * y * x⁻¹ * y⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (f x) (f y), mul_assoc, mul_assoc, _root_.mul_inv_cancel_left, mul_inv_cancel]
  exact Subgroup.topologicalClosure_minimal _ hcomm hker_closed

/-- Any locally constant additive homomorphism `φ : Γ → M` factors continuously through
`TopologicalAbelianization Γ`. -/
private def liftAbelianization {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    {M : Type*} [AddCommGroup M] (φ : Γ → M) (hloc : IsLocallyConstant φ)
    (hmul : ∀ x y, φ (x * y) = φ x + φ y) :
    TopologicalAbelianization Γ →* Multiplicative M :=
  QuotientGroup.lift (_root_.commutator Γ).topologicalClosure
    (MonoidHom.mk' (fun g ↦ Multiplicative.ofAdd (φ g)) (fun x y ↦ by simp [hmul, ofAdd_add]))
    (liftAbelianization_ker φ hloc hmul)

@[simp]
private lemma liftAbelianization_mk {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    {M : Type*} [AddCommGroup M] (φ : Γ → M) (hloc : IsLocallyConstant φ)
    (hmul : ∀ x y, φ (x * y) = φ x + φ y) (g : Γ) :
    liftAbelianization φ hloc hmul (g : TopologicalAbelianization Γ) = Multiplicative.ofAdd (φ g) :=
  rfl

private lemma cftRayClassDual_fwd_well
    {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]
    [IsTotallyComplex K] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
    {O M : Type*} [CommRing O] [AddCommGroup M] [Module O M]
    {ℓ B : ℕ} (hM_tor : ∀ x : M, (ℓ ^ B) • x = 0)
    {S T : Set (FinPlace K)} (hTℓ : ∀ w ∈ T, (ℓ : 𝓞 K) ∉ w.asIdeal)
    (φ : rayClassChars Γ K O M S T) :
    principalIdele.range ⊔ rayIdeleSubgroup K S T ≤
      ((liftAbelianization φ.1 φ.2.1 φ.2.2.1).comp (artinMap Γ)).ker := by
  refine sup_le ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply,
      artinMap_principalIdele_eq_one_of_isTotallyPositive (Γ := Γ)
        (Cohomology.isTotallyPositive_of_isTotallyComplex x.val),
      map_one]
  · intro a ha
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    set m : M := (liftAbelianization φ.1 φ.2.1 φ.2.2.1 (artinMap Γ a)).toAdd
    suffices hm : m = 0 by
      change Multiplicative.ofAdd m = 1
      rw [hm, ofAdd_zero]
    refine QZ.eq_zero_of_forall_hom_eq_zero fun f ↦ ?_
    let χ : QZChar Γ := ⟨f ∘ φ.1, (φ.2.1.comp f).continuous, fun x y ↦ by
      simp [Function.comp_apply, φ.2.2.1 x y]⟩
    have hlift : ∀ z : TopologicalAbelianization Γ,
        abelianLift χ z =
          Multiplicative.ofAdd (f (liftAbelianization φ.1 φ.2.1 φ.2.2.1 z).toAdd) :=
      QuotientGroup.forall_mk.2 fun g ↦ rfl
    suffices h1 : abelianLift χ (artinMap Γ a) = 1 by
      rw [hlift] at h1
      exact ofAdd_eq_one.1 h1
    rw [abelianLift_artinMap_eq_finprod χ a]
    refine finprod_eq_one_of_forall_eq_one fun w ↦ ?_
    by_cases hwS : w ∈ S
    · have hdec : decompGroup Γ (placeOver w) ≤ ker χ := fun g hg ↦ by
        change f (φ.1 g) = 0
        rw [φ.2.2.2.2 w hwS (placeOver w) w.isPlaceOver_placeOver g hg, map_zero]
      exact (w.isPlaceOver_placeOver.artinAt_trivial_iff_decompGroup_le χ).2 hdec (ideleAt w a)
    · by_cases hwT : w ∈ T
      · have hua : Valued.v (((ideleAt w a : (LocField w)ˣ) : LocField w) - 1) < 1 := ha.1 w hwT
        obtain ⟨u, hu⟩ :=
          exists_prime_pow_eq_of_val_sub_one_lt_one (ℓ := ℓ) (B := B) (hTℓ w hwT) (u := ideleAt w a) hua
        rw [← hu, map_pow, map_pow]
        obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (artinAt Γ w u)
        rw [← hg, abelianLift_mk, ← ofAdd_nsmul]
        change Multiplicative.ofAdd (ℓ ^ B • f (φ.1 g)) = 1
        rw [← map_nsmul, hM_tor, map_zero, ofAdd_zero]
      · have hwST : w ∉ S ∪ T := by rintro (h | h) <;> contradiction
        have hine : inertiaGroup Γ (placeOver w) ≤ ker χ := fun g hg ↦ by
          change f (φ.1 g) = 0
          rw [φ.2.2.2.1 w hwT (placeOver w) w.isPlaceOver_placeOver g hg, map_zero]
        exact (w.isPlaceOver_placeOver.artinAt_units_trivial_iff_inertiaGroup_le χ).2
          hine (ideleAt w a) (ha.2 w hwST)

private def cftRayClassDual_fwd
    {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]
    [IsTotallyComplex K] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
    (O M : Type*) [CommRing O] [AddCommGroup M] [Module O M]
    {ℓ B : ℕ} (hM_tor : ∀ x : M, (ℓ ^ B) • x = 0)
    (S T : Set (FinPlace K)) (hTℓ : ∀ w ∈ T, (ℓ : 𝓞 K) ∉ w.asIdeal) :
    rayClassChars Γ K O M S T →ₗ[O] (Additive (IdeleRayClassGroup K S T) →+ M) where
  toFun φ :=
    (QuotientGroup.lift (principalIdele.range ⊔ rayIdeleSubgroup K S T)
      ((liftAbelianization φ.1 φ.2.1 φ.2.2.1).comp (artinMap Γ))
      (cftRayClassDual_fwd_well hM_tor hTℓ φ)).toAdditive
  map_add' φ ψ := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective x.toMul
    have hx : x = Additive.ofMul (QuotientGroup.mk a) := ha.symm
    rw [hx]
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (artinMap Γ a)
    change (liftAbelianization (φ + ψ).1 (φ + ψ).2.1 (φ + ψ).2.2.1 (artinMap Γ a)).toAdd =
      (liftAbelianization φ.1 φ.2.1 φ.2.2.1 (artinMap Γ a)).toAdd +
        (liftAbelianization ψ.1 ψ.2.1 ψ.2.2.1 (artinMap Γ a)).toAdd
    rw [← hg, liftAbelianization_mk, liftAbelianization_mk, liftAbelianization_mk]
    rfl
  map_smul' c φ := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective x.toMul
    have hx : x = Additive.ofMul (QuotientGroup.mk a) := ha.symm
    rw [hx]
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (artinMap Γ a)
    change (liftAbelianization (c • φ).1 (c • φ).2.1 (c • φ).2.2.1 (artinMap Γ a)).toAdd =
      c • (liftAbelianization φ.1 φ.2.1 φ.2.2.1 (artinMap Γ a)).toAdd
    rw [← hg, liftAbelianization_mk, liftAbelianization_mk]
    rfl

private lemma cftRayClassDual_fwd_bijective
    {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]
    [IsTotallyComplex K] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
    (O M : Type*) [CommRing O] [AddCommGroup M] [Module O M]
    {ℓ B : ℕ} (hM_tor : ∀ x : M, (ℓ ^ B) • x = 0)
    (S T : Set (FinPlace K)) (hT : T.Finite) (hST : Disjoint S T)
    (hTℓ : ∀ w ∈ T, (ℓ : 𝓞 K) ∉ w.asIdeal) :
    Function.Bijective (cftRayClassDual_fwd (Γ := Γ) (K := K) O M hM_tor S T hTℓ) := by
  let H : Subgroup (𝔸f K)ˣ := principalIdele.range ⊔ rayIdeleSubgroup K S T
  have hfwd_apply (φ : rayClassChars Γ K O M S T) (a : (𝔸f K)ˣ) (g : Γ)
      (hg : artinMap Γ a = g) :
      cftRayClassDual_fwd O M hM_tor S T hTℓ φ (Additive.ofMul (QuotientGroup.mk a)) = φ.1 g := by
    change (liftAbelianization φ.1 φ.2.1 φ.2.2.1 (artinMap Γ a)).toAdd = φ.1 g
    rw [hg, liftAbelianization_mk]
    rfl
  constructor
  · intro φ ψ hEq
    apply Subtype.ext
    funext g
    obtain ⟨a, ha⟩ := artinMap_surjective Γ (g : TopologicalAbelianization Γ)
    have h1 := hfwd_apply φ a g ha
    have h2 := hfwd_apply ψ a g ha
    have h3 : cftRayClassDual_fwd O M hM_tor S T hTℓ φ (Additive.ofMul (QuotientGroup.mk a)) =
        cftRayClassDual_fwd O M hM_tor S T hTℓ ψ (Additive.ofMul (QuotientGroup.mk a)) :=
      congrArg (fun F : Additive (IdeleRayClassGroup K S T) →+ M ↦
        F (Additive.ofMul (QuotientGroup.mk a))) hEq
    exact h1.symm.trans (h3.trans h2)
  · intro ψ
    let _ : TopologicalSpace M := ⊥
    have _ : DiscreteTopology M := ⟨rfl⟩
    let _ : TopologicalSpace (Multiplicative M) := ⊥
    have _ : DiscreteTopology (Multiplicative M) := ⟨rfl⟩
    let θ : (𝔸f K)ˣ →* Multiplicative M :=
      ψ.toMultiplicative.comp (QuotientGroup.mk' H)
    have hθ_ker : rayIdeleSubgroup K S T ≤ θ.ker := fun a ha ↦ by
      change Multiplicative.ofAdd (ψ (Additive.ofMul (QuotientGroup.mk (s := H) a))) = 1
      have hmk : QuotientGroup.mk (s := H) a = 1 :=
        (QuotientGroup.eq_one_iff a).2 (Subgroup.mem_sup_right ha)
      rw [hmk, ofMul_one, map_zero, ofAdd_zero]
    have hθ_cont : Continuous θ :=
      Continuous.of_isOpen_ker θ (Subgroup.isOpen_mono hθ_ker (isOpen_rayIdeleSubgroup hT))
    have hθ_rat : ∀ x : Kˣ, IsTotallyPositive x.val → θ (principalIdele x) = 1 := fun x _ ↦ by
      change Multiplicative.ofAdd (ψ (Additive.ofMul (QuotientGroup.mk (s := H) (principalIdele x)))) = 1
      have hmk : QuotientGroup.mk (s := H) (principalIdele x) = 1 :=
        (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left ⟨x, rfl⟩)
      rw [hmk, ofMul_one, map_zero, ofAdd_zero]
    obtain ⟨μ, hμ_cont, hμ⟩ := exists_comp_artinMap Γ θ hθ_cont hθ_rat
    let φ_fun : Γ → M := fun g ↦ (μ g).toAdd
    have hφ_loc : IsLocallyConstant φ_fun :=
      ((IsLocallyConstant.iff_continuous _).2 hμ_cont).comp (fun z : Multiplicative M ↦ z.toAdd)
    have hφ_mul : ∀ x y, φ_fun (x * y) = φ_fun x + φ_fun y := fun x y ↦ by
      simp [φ_fun, map_mul]
    have hφ_ine : ∀ w ∉ T, ∀ A : ClosurePlace, IsPlaceOver A w →
        ∀ g ∈ inertiaGroup Γ A, φ_fun g = 0 := by
      intro w hw A hA g hg
      refine QZ.eq_zero_of_forall_hom_eq_zero fun f ↦ ?_
      let χ : QZChar Γ := ⟨f ∘ φ_fun, (hφ_loc.comp f).continuous, fun x y ↦ by
        simp [Function.comp_apply, hφ_mul x y]⟩
      suffices hine : inertiaGroup Γ A ≤ ker χ from hine hg
      refine (hA.artinAt_units_trivial_iff_inertiaGroup_le χ).1 fun u hu ↦ ?_
      rw [← artinMap_locIdele w u]
      obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective (artinMap Γ (locIdele w u))
      rw [← hg₀, abelianLift_mk]
      have hμg : μ g₀ = θ (locIdele w u) := hμ (locIdele w u) g₀ hg₀.symm
      have hθu : θ (locIdele w u) = 1 :=
        hθ_ker (locIdele_mem_rayIdeleSubgroup_of_notMem hw hu)
      have h0 : φ_fun g₀ = 0 := by
        change (μ g₀).toAdd = 0
        rw [hμg, hθu, toAdd_one]
      simp [χ, h0]
    have hφ_dec : ∀ w ∈ S, ∀ A : ClosurePlace, IsPlaceOver A w →
        ∀ g ∈ decompGroup Γ A, φ_fun g = 0 := by
      intro w hw A hA g hg
      refine QZ.eq_zero_of_forall_hom_eq_zero fun f ↦ ?_
      let χ : QZChar Γ := ⟨f ∘ φ_fun, (hφ_loc.comp f).continuous, fun x y ↦ by
        simp [Function.comp_apply, hφ_mul x y]⟩
      suffices hdec : decompGroup Γ A ≤ ker χ from hdec hg
      refine (hA.artinAt_trivial_iff_decompGroup_le χ).1 fun u ↦ ?_
      rw [← artinMap_locIdele w u]
      obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective (artinMap Γ (locIdele w u))
      rw [← hg₀, abelianLift_mk]
      have hμg : μ g₀ = θ (locIdele w u) := hμ (locIdele w u) g₀ hg₀.symm
      have hθu : θ (locIdele w u) = 1 :=
        hθ_ker (locIdele_mem_rayIdeleSubgroup_of_mem_left hST hw u)
      have h0 : φ_fun g₀ = 0 := by
        change (μ g₀).toAdd = 0
        rw [hμg, hθu, toAdd_one]
      simp [χ, h0]
    refine ⟨⟨φ_fun, hφ_loc, hφ_mul, hφ_ine, hφ_dec⟩, ?_⟩
    apply AddMonoidHom.ext
    intro x
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective x.toMul
    have hx : x = Additive.ofMul (QuotientGroup.mk a) := ha.symm
    rw [hx]
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (artinMap Γ a)
    change cftRayClassDual_fwd O M hM_tor S T hTℓ ⟨φ_fun, hφ_loc, hφ_mul, hφ_ine, hφ_dec⟩
      (Additive.ofMul (QuotientGroup.mk a)) = ψ (Additive.ofMul (QuotientGroup.mk a))
    rw [hfwd_apply _ a g hg.symm]
    change (μ g).toAdd = _
    rw [hμ a g hg.symm]
    rfl

/-- **Unified Global Class Field Theory Duality (`Nodes D1 + D2` core engine):**
for any totally complex embedded number field `K` with `[IsProGalois Γ K Ω]`, any `O`-module `M`
killed by `ℓ ^ B`, and disjoint sets of finite places `S, T` with `T.Finite` and
`∀ w ∈ T, (ℓ : 𝓞 K) ∉ w.asIdeal`, the global Artin map `New.artinMap Γ` induces a canonical
`O`-linear isomorphism between `rayClassChars Γ K O M S T` and
`Additive (IdeleRayClassGroup K S T) →+ M`. -/
noncomputable def cftRayClassDualEquiv
    {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]
    [IsTotallyComplex K] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
    (O M : Type*) [CommRing O] [AddCommGroup M] [Module O M]
    {ℓ B : ℕ} (hM_tor : ∀ x : M, (ℓ ^ B) • x = 0)
    (S T : Set (FinPlace K)) (hT : T.Finite) (hST : Disjoint S T)
    (hTℓ : ∀ w ∈ T, (ℓ : 𝓞 K) ∉ w.asIdeal) :
    rayClassChars Γ K O M S T ≃ₗ[O] (Additive (IdeleRayClassGroup K S T) →+ M) :=
  LinearEquiv.ofBijective (cftRayClassDual_fwd O M hM_tor S T hTℓ)
    (cftRayClassDual_fwd_bijective O M hM_tor S T hT hST hTℓ)

/-- Evaluation formula for `cftRayClassDualEquiv`: if `artinMap Γ a = g`, then the dual character
at the class of `a` equals `φ g`. -/
theorem cftRayClassDualEquiv_apply
    {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]
    [IsTotallyComplex K] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
    {O M : Type*} [CommRing O] [AddCommGroup M] [Module O M]
    {ℓ B : ℕ} (hM_tor : ∀ x : M, (ℓ ^ B) • x = 0)
    {S T : Set (FinPlace K)} (hT : T.Finite) (hST : Disjoint S T)
    (hTℓ : ∀ w ∈ T, (ℓ : 𝓞 K) ∉ w.asIdeal)
    (φ : rayClassChars Γ K O M S T) (a : (𝔸f K)ˣ) (g : Γ) (hg : artinMap Γ a = g) :
    cftRayClassDualEquiv O M hM_tor S T hT hST hTℓ φ (Additive.ofMul (QuotientGroup.mk a)) =
      φ.1 g := by
  change (liftAbelianization φ.1 φ.2.1 φ.2.2.1 (artinMap Γ a)).toAdd = φ.1 g
  rw [hg, liftAbelianization_mk]
  rfl

/-- Inverse evaluation formula for `cftRayClassDualEquiv`: if `artinMap Γ a = g`, then
`cftRayClassDualEquiv.symm ψ` evaluates at `g` to `ψ [a]`. -/
theorem cftRayClassDualEquiv_symm_apply
    {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]
    [IsTotallyComplex K] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
    {O M : Type*} [CommRing O] [AddCommGroup M] [Module O M]
    {ℓ B : ℕ} (hM_tor : ∀ x : M, (ℓ ^ B) • x = 0)
    {S T : Set (FinPlace K)} (hT : T.Finite) (hST : Disjoint S T)
    (hTℓ : ∀ w ∈ T, (ℓ : 𝓞 K) ∉ w.asIdeal)
    (ψ : Additive (IdeleRayClassGroup K S T) →+ M) (a : (𝔸f K)ˣ) (g : Γ)
    (hg : artinMap Γ a = g) :
    ((cftRayClassDualEquiv O M hM_tor S T hT hST hTℓ).symm ψ).1 g =
      ψ (Additive.ofMul (QuotientGroup.mk a)) := by
  have h := cftRayClassDualEquiv_apply hM_tor hT hST hTℓ
    ((cftRayClassDualEquiv O M hM_tor S T hT hST hTℓ).symm ψ) a g hg
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

end GlobalCFTDuality

end New
