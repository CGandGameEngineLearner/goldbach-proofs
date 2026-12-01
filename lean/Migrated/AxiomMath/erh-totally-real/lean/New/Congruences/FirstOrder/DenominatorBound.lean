import New.Congruences.FirstOrder.AuxiliaryPrimeTie
import New.Congruences.FirstOrder.HeckeStrings
import New.Congruences.FirstOrder.RibetElement
import New.Congruences.FirstOrder.TrianglePrimes
import New.Congruences.GaloisRepresentations.BaseLevelOfLabel

/-!
# The bound for denominators

The bound that Ribet's method gives for the denominator of the orthogonal projection to `Z`: an
operator on `Z`, with eigenvalues of bounded valuation, takes the projection of every integral form
orthogonal to the false lifts to an integral form. `O` is a descent pair of hermitian spaces of
ranks `r < n` (`New.DescentPair`). `Z` is a subspace of its forms spanned by vectors in the ranges
of the idempotents `New.Selmer.typeProjection O c` of types `c` in lift setting.

The *chain* at a place of norm `q` is `∏ (X - q ^ i)`, `i < t'`, with `t' = O.rankDiff`.

* `New.Selmer.typeProjection_sub_starProjection_mem_of_isOrthogonalToFalseLifts`: a form orthogonal
  to the false lifts differs from its projection to `Z`, in each type, only outside the weak lifts.
* `New.Selmer.exists_operator_ellVal_le_liftValuationBound`: the bound for denominators. An operator
  on `Z` preserves the Hecke eigenspaces, has eigenvalues of valuation at most
  `New.Selmer.liftValuationBound` and takes projections of integral forms orthogonal to the false
  lifts to integral forms.
* `New.Selmer.denominatorLe_clearingBound`: if `Z` is spanned by lifts whose twisted main summands
  have small Selmer groups with divisible coefficients (`New.Selmer.IsLiftGenerator`), then
  `New.Selmer.DenominatorLe` holds with exponent `β log ℓ`, where
  `β = New.Selmer.clearingBoundAtCost D oddCost ℓ`. Its operator is `D.chosenGroupOrder` times that of
  `exists_operator_ellVal_le_liftValuationBound` (`New.Selmer.exists_operator_det_clearingBound`).

Notions from other files:
* `New.Selmer.AbsGal`: the absolute Galois group of the CM field `D.E` of the data `D`.
* `New.Data.chosenGroupOrder`: the product, over the chosen places above `D.levelPrime 0` and
  `D.levelPrime 1`, of the orders of the groups `GL (D.r * D.t)` over the residue fields.
* `New.Patching.Isotypic`: a system, that is the space of forms with given Hecke eigenvalues at
  almost all places. `B.Eigensystem L` is the set of systems that contain a nonzero form of level
  `L` over the base data `B`; the base level is `L = ![]`.
* `New.Selmer.normalisedRep`: the twist of a Galois representation by the character
  `normalizingAvatar O`.
* `New.Selmer.IsAuxTwist`: the character is anticyclotomic, its modulus avoids the given places and
  its ramification has bounded valuation.

## Relation to the literature

For a twist with short Selmer groups, an operator of bounded ℓ-adic valuation clears the denominator
of the projection to theta lifts on integral forms orthogonal to the false lifts. The bound counts
local losses, class number, level, odd classes and congruences between the characters; the orders of
the even classes, where Vandiver's conjecture lives, do not enter. Ribet-type bounds, Taylor–Wiles
primes in the residually reducible case and the mass formula case are treated in the following
works. Related work: Dasgupta–Kakde–Silliman–Wang, The residually indistinguishable case of Ribet's
method for GL2, 2023; Dotto–Thorne, Modularity of residually reducible representations of rank 2,
2026; Martin–Wakatsuki, Mass formulas and Eisenstein congruences in higher rank, 2024.
-/

namespace New.Selmer

open Polynomial Fintype Module Filter Patching Isotypic Real LinearMap LevelPlaces.LevelForm
  Submodule IsLiftSetting NeZero OddPart PadicInt Units

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]

/-- Let the prime `ℓ` exceed the square of `D.halfGap = D.r ^ 8`. Then some element `γ` of the
absolute Galois group of `D.E` has an `ℓ`-adic cyclotomic character `u` with `u ^ a - 1` a unit of
`ℤ_ℓ` for `0 < a < D.t`, where `D.t = 5 * D.r`. -/
lemma exists_isUnit_cyclotomicChar_pow_sub_one {P : Parameters kBase} (D : Data P) {ℓ : ℕ} [ThePrime ℓ]
    (hℓ : D.halfGap ^ 2 < ℓ) :
    ∃ γ : AbsGal D, ∀ a ∈ Set.Ioo 0 D.t, IsUnit ((cyclotomicChar Ω ℓ γ ^ a).val - 1) := by
  obtain ⟨γ, hγ⟩ := ERH.target5_ramifiedPrimes_unit kBase P D.towerExp D.t
  have h_cond : P.q₁ D.towerExp * P.d ≤ D.halfGap ^ 2 := by
    have hcb := Data.le_constantBound (P := P)
    have h_q0 : D.HasLogUpper (P.q₀ : ℝ) P.constantBound :=
      D.hasLogUpper_iff.2 (by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith [Real.add_one_le_exp P.constantBound])
    have h_d : D.HasLogUpper (P.d : ℝ) P.constantBound :=
      D.hasLogUpper_iff.2 (by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith [Real.add_one_le_exp P.constantBound])
    rw [Parameters.q₁]
    exact D.nat_le_of_hasLogBound
  have ht : D.t ≤ D.halfGap ^ 2 := D.nat_le_of_hasLogBound
  have h_not_dvd : ¬ℓ ∣ P.q₁ D.towerExp * P.d :=
    Nat.not_dvd_of_pos_of_lt (mul_pos (NeZero.pos _) P.d_prime.pos) (h_cond.trans_lt hℓ)
  have h_not_le : ¬ℓ ≤ D.t := not_le.2 (ht.trans_lt hℓ)
  have h_zero : ERH.cyclotomicDenomExp (P.q₁ D.towerExp * P.d) D.t ℓ = 0 := by
    simp [ERH.cyclotomicDenomExp, h_not_dvd, h_not_le]
  exact ⟨γ, fun a ha ↦ isUnit_of_dvd_one (by simpa [h_zero] using (hγ ℓ).2 a ha)⟩

/-- Some element `φ` of the absolute Galois group of `D.E` has an `ℓ`-adic cyclotomic character `u`
such that for `0 < a < D.t` the number `u ^ a - 1` divides, in `ℤ_ℓ`, the `ℓ`-part of
`D.chosenGroupOrder`, the product of the orders of `GL (D.r * D.t)` over the residue fields of the
chosen places. -/
lemma exists_cyclotomicChar_pow_sub_one_dvd_pow_padicValNat {P : Parameters kBase} (D : Data P) (ℓ : ℕ)
    [ThePrime ℓ] :
    ∃ φ : AbsGal D, ∀ a ∈ Set.Ioo 0 D.t,
      (cyclotomicChar Ω ℓ φ ^ a).val - 1 ∣ ℓ ^ padicValNat ℓ D.chosenGroupOrder := by
  -- Take a Frobenius at a place `v` of norm `D.levelPrime i` not above `ℓ`.
  obtain ⟨v, i, -, ⟨-, hv⟩, hq⟩ : ∃ (v : FinPlace D.E) (i : Fin 2),
      D.IsChosen v ∧ v ∈ placesAboveM D \ placesDividing D.E ℓ ∧ v.q = D.levelPrime i :=
    exists_chosen_notMem_placesDividing D ℓ
  obtain ⟨φ, hφ⟩ : ∃ φ : AbsGal D, IsFrob (placeOver v) v.q φ :=
    v.isPlaceOver_placeOver.exists_isFrob (AbsGal D)
  have h_cyc : (cyclotomicChar Ω ℓ φ).val = D.levelPrime i := by
    rw [hφ.cyclotomicChar_eq ℓ (v.isPlaceOver_placeOver.valuation_natCast_eq_one_iff.2 hv), hq]
  refine ⟨φ, fun a ⟨ha_pos, ha_lt⟩ ↦ ?_⟩
  have h_dvd : D.levelPrime i ^ a - 1 ∣ D.chosenGroupOrder :=
    levelPrime_pow_sub_one_dvd_chosenGroupOrder D ⟨ha_pos, ha_lt.le.trans D.nat_le_of_hasLogBound⟩
  calc (cyclotomicChar Ω ℓ φ ^ a).val - 1
      = ((D.levelPrime i ^ a - 1 : ℕ) : ℤ_[ℓ]) := by simp [h_cyc, NeZero.pos]
    _ ∣ (D.chosenGroupOrder : ℤ_[ℓ]) := Nat.cast_dvd_cast h_dvd
    _ ∣ ℓ ^ padicValNat ℓ D.chosenGroupOrder := by
      -- a nonzero `ℓ`-adic integer is a unit times the power of `ℓ` given by its valuation
      have h_ne : (D.chosenGroupOrder : ℤ_[ℓ]) ≠ 0 := NeZero.out
      simpa [PadicInt.valuation, Nat.padicValNat_def] using (unitCoeff_spec h_ne).dvd

/-- There are `h`, at most the `ℓ`-adic valuation of `D.chosenGroupOrder` and zero unless
`ℓ ≤ D.halfGap ^ 2`, and a topological generator `γ` of the Galois group of `D.E` modulo the kernel
of the cyclotomic character such that `u ^ a - 1` divides `ℓ ^ h` in `ℤ_ℓ` for `0 < a < D.t`, where
`u` is the cyclotomic character of `γ`. -/
lemma exists_cyclotomicChar_pow_sub_one_dvd {P : Parameters kBase} (D : Data P) (ℓ : ℕ) [ThePrime ℓ] :
    ∃ h ≤ padicValNat ℓ D.chosenGroupOrder,
      (ℓ ≤ D.halfGap ^ 2 ∨ h = 0) ∧
      ∃ γ : AbsGal D, (cyclotomicChar Ω ℓ).IsGeneratorModKer γ ∧
        ∀ a ∈ Set.Ioo 0 D.t, (cyclotomicChar Ω ℓ γ ^ a).val - 1 ∣ ℓ ^ h := by
  obtain ⟨g₀, hg₀⟩ := ERH.target5_ramifiedPrimes_unit kBase P D.towerExp D.t
  have hg₀_gen : (cyclotomicChar Ω ℓ).IsGeneratorModKer g₀ := (hg₀ ℓ).1
  -- Any `γ` with the divisibility may be replaced by the simultaneous generator `g₀`.
  have h_gen (a : ℕ) (γ : AbsGal D) :
      (cyclotomicChar Ω ℓ g₀ ^ a).val - 1 ∣ (cyclotomicChar Ω ℓ γ ^ a).val - 1 :=
    hg₀_gen.pow_sub_one_dvd (continuous_cyclotomicChar ℓ) a γ
  rcases lt_or_ge (D.halfGap ^ 2) ℓ with hℓ | hℓ
  · obtain ⟨γ, hγ⟩ := exists_isUnit_cyclotomicChar_pow_sub_one D hℓ
    exact ⟨0, bot_le, .inr rfl, g₀, hg₀_gen, fun a ha ↦ (h_gen a γ).trans (hγ a ha).dvd⟩
  · obtain ⟨φ, hφ⟩ := exists_cyclotomicChar_pow_sub_one_dvd_pow_padicValNat D ℓ
    exact ⟨padicValNat ℓ D.chosenGroupOrder, le_rfl, .inl hℓ, g₀, hg₀_gen,
      fun a ha ↦ (h_gen a φ).trans (hφ a ha)⟩

/-- The system `x` (an isotypic space of forms for the descent pair `O`) is a weak lift: at every
Galois element the characteristic polynomial of its normalised representation has the root `1`. -/
def IsWeakLift {P : Parameters kBase} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {r n : Type}
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] (O : DescentPair D.E r n)
    (x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)) : Prop :=
  ∀ g : AbsGal D, (normalisedRep O x.galRep g).val.charpoly.IsRoot 1

/-- The form `v` of the descent pair `O` is a nonzero form of the isotypic space `x`. -/
structure IsNonzeroIn {P : Parameters kBase} {D : Data P} {r n : Type} [Fintype r] [DecidableEq r]
    [Fintype n] [DecidableEq n] {O : DescentPair D.E r n} (v : O.FormV)
    (x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)) : Prop where
  /-- The algebraic form `v.toSmoothForm` of `v` lies in `x`. -/
  mem : v.toSmoothForm ∈ x.val
  /-- The algebraic form `v.toSmoothForm` of `v` is not zero. -/
  ne_zero : v.toSmoothForm ≠ 0
/-- The system `x` lifts a row `R` (`IsMainSummandLike`: a representation of rank `r` with the
properties of a main summand): the trace of its normalised representation is that of `R` twisted
by `ϑ.invAvatar` plus the powers `e < O.rankDiff` of the inverse cyclotomic character. The twist
has a lattice on which some `γ` acts by a scalar `y` and, if `x = x₀`, its Selmer group with
divisible coefficients has length at most `sel`. -/
abbrev IsLiftWithTwistedLattice {P : Parameters kBase} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] (O : DescentPair D.E r n)
    (ϑ : D.Twist) (sel : ENNReal)
    (x₀ x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)) : Prop :=
  ∃ (wt : (D.E →+* ℂ) → Multiset ℤ) (R : GalRep ℓ D.E r),
    IsMainSummandLike (n := r) D O.rankDiff wt R ∧
    HasLiftTrace ϑ.invAvatar R O.rankDiff (normalisedRep O x.galRep) ∧
    ∃ (γ : Gal(Ω/D.E)) (y : intQpBar ℓ), HasTwistedLattice ϑ.invAvatar R γ y ∧
      (x = x₀ → HasDivisibleSelmerLengthLe ϑ.invAvatar R ϑ.Q γ y sel)


/-- The bound `sel + 2 t′ ram + r′ loc + err` for the valuations of the eigenvalues of the operator
that clears denominators, for the joint odd-column charge `oddCost`. Here `r′ = card r`, `t′ = O.rankDiff`,
`loc = localDefectBound D ℓ` and `err = denominatorErrorAtCost D oddCost ℓ`; `ram` bounds the ramification of
the twist and `sel` the lengths of the Selmer groups. -/
noncomputable def liftValuationBoundAtCost {P : Parameters kBase} {D : Data P} (oddCost ℓ : ℕ)
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] (O : DescentPair D.E r n)
    (ram sel : ENNReal) : ENNReal :=
  sel + 2 * O.rankDiff * ram + card r * localDefectBound D ℓ + denominatorErrorAtCost D oddCost ℓ

/-- The lift bound specialized to the per-column integer allowance. -/
noncomputable abbrev liftValuationBound {P : Parameters kBase} {D : Data P} (X ℓ : ℕ)
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] (O : DescentPair D.E r n)
    (ram sel : ENNReal) : ENNReal :=
  liftValuationBoundAtCost (D.t * padicValNat ℓ X) ℓ O ram sel

/-- Let `ϑ` be an auxiliary twist of the data `D`, with ramification at most `ram` (`IsAuxTwist`):
the places of `ϑ.Q` and their conjugates avoid `badPlaces D ℓ`, and `ϑ.invAvatar`, the `ℓ`-adic
Galois character of `ϑ⁻¹`, is anticyclotomic with modulus `ϑ.Q`. Then `ϑ.invAvatar` kills the
inertia groups at the places in `placesAboveM D`, those above the two primes `D.levelPrime i`. -/
lemma invAvatar_eq_one_of_mem_inertiaAbove {P : Parameters kBase} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {ϑ : D.Twist} {ram : ENNReal}
    (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram) {γ : AbsGal D}
    (hγ : γ ∈ inertiaAbove (placesAboveM D)) : ϑ.invAvatar γ = 1 := by
  obtain ⟨v, hv, h_inertia⟩ := hγ
  obtain ⟨h_aux : IsAuxiliary (badPlaces D ℓ) ϑ.Q,
    h_anti : IsFromU1 (placesDividing D.E ℓ) ϑ.Q ϑ.invAvatar, -⟩ := hϑ
  -- The place `v` is bad, and neither a place of an auxiliary set nor its conjugate is.
  have h_bad : v ∈ badPlaces D ℓ := placesDividing_union_subset_badPlaces D ℓ (.inr hv)
  have h_off : v ∉ Set.conjClosure (ϑ.Q : Set (FinPlace D.E)) := by
    rintro (h_mem | h_mem_star)
    · obtain ⟨h_notMem : v ∉ badPlaces D ℓ, -⟩ := h_aux v h_mem
      exact h_notMem h_bad
    · obtain ⟨-, -, -, h_notMem : star (star v) ∉ badPlaces D ℓ⟩ := h_aux (star v) h_mem_star
      exact h_notMem (by rwa [star_star])
  exact h_anti.eq_one_of_mem_inertiaAbove γ ⟨v, h_off, h_inertia⟩

/-- Let `ϑ` be an auxiliary twist of ramification at most `ram` and `B` base data whose systems, the
Hecke eigenspaces of level `![]`, have normalised Galois representations with integral
characteristic polynomials. Let `R` be a row of weights `wt` (`IsMainSummandLike`). For every `ν`
and `g` there is `δ` with trivial cyclotomic character such that, along the filter `mostFrobeniiAt`
at `δ ^ ℓ ^ ν * g`, a place `y.place` with Frobenius `y.frob` satisfies: (a) the place avoids
`badPlaces D ℓ` and is off the base level; (b) if the system `x` is a weak lift and its polynomial
at the Frobenius is congruent to `∏ (X - cyclotomicInv φ ^ i)`, `φ = y.frob`, `i < O.rankDiff`,
times some `S` with `1 ≤ ‖S 1‖`, then its Hecke polynomial at the place, with the variable rescaled
by `normalizingAvatar O φ` read in `ℂ` by the fixed isomorphism `ιℓ`, is the chain `∏ (X - q ^ i)`,
`q` the norm of the place, times a divisor of an integral `e` with `e 1 = 1`; (c) the characteristic
polynomial of the twist of `R` by `ϑ.invAvatar` at the Frobenius has a value of norm at least `1` at
`1`. -/
lemma exists_eventually_hasRootChain_mostFrobeniiAt {P : Parameters kBase} {D : Data P} {ℓ : ℕ}
    [ThePrime ℓ]
    [PadicIso ℓ] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Nonempty n]
    {O : DescentPair D.E r n} {ϑ : D.Twist} {ram : ENNReal}
    (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram)
    (B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp) D.chosenGroupOrder)
    (h_int : ∀ (x : B.Eigensystem ![]) (g : Gal(Ω/D.E)) (i : ℕ),
      ‖(normalisedRep O x.val.galRep g).val.charpoly.coeff i‖ ≤ 1)
    {wt : (D.E →+* ℂ) → Multiset ℤ} {R : GalRep ℓ D.E r} (hR : IsMainSummandLike D O.rankDiff wt R)
    (ν : ℕ) (g : AbsGal D) :
    ∃ δ : Gal(Ω/D.E), cyclotomicChar Ω ℓ δ = 1 ∧
      ∀ᶠ y : FrobeniusDatum D.E in mostFrobeniiAt D.E (δ ^ ℓ ^ ν * g),
        -- (a)
        y.place ∉ badPlaces D ℓ ∧
        B.IsOffLevel ![] ℓ y.place ∧
        -- (b)
        (∀ x : B.Eigensystem ![], IsWeakLift O x.val →
          ∀ S : (PadicAlgCl ℓ)[X], 1 ≤ ‖S.eval 1‖ →
          (∀ k : ℕ, ‖(normalisedRep O x.val.galRep y.frob).val.charpoly.coeff k -
            (S * ∏ i ∈ Finset.range O.rankDiff,
              (X - C (cyclotomicInv ℓ D.E (PadicAlgCl ℓ) y.frob ^ i))).coeff k‖ < 1) →
          ∃ e : EllAdicIntegers[X],
            HasRootChain (x.val.heckePolyAt y.place) (e.map (algebraMap EllAdicIntegers ℂ))
              y.place.q (ιℓ.symm (normalizingAvatar O y.frob).val)⁻¹ O.rankDiff ∧
            e.eval 1 = 1) ∧
        -- (c)
        1 ≤ ‖(ϑ.invAvatar y.frob • (R y.frob).val).charpoly.eval 1‖ := by
  -- The inertial `γ` acts on `R` by a scalar `y` of residually large order and is killed by the
  -- twist and by the cyclotomic character.
  obtain ⟨γ, ⟨v, ⟨hv_above, hv_off⟩, h_inertia⟩, y, hγy, hy⟩ :
      ∃ γ ∈ inertiaAbove (placesAboveM D \ placesDividing D.E ℓ),
      ∃ y : PadicAlgCl ℓ, (R γ : Matrix r r (PadicAlgCl ℓ)) = y • 1 ∧
        ∀ a j : ℕ, j ∈ Set.Icc 1 (4 * card r + 2) → ‖(y ^ ℓ ^ a) ^ j - 1‖ = 1 := by
    simpa only [pow_mul] using hR.exists_scalar_inertia
  have h_twist : ϑ.invAvatar γ = 1 :=
    invAvatar_eq_one_of_mem_inertiaAbove hϑ ⟨v, hv_above, h_inertia⟩
  have h_cyc : cyclotomicChar Ω ℓ γ = 1 :=
    cyclotomicChar_eq_one_of_mem_inertiaAbove ⟨v, hv_off, h_inertia⟩
  -- Multiplying by a suitable power of `γ` moves the eigenvalues of the twist `T` away from `1`.
  let T (φ : AbsGal D) : Matrix r r (PadicAlgCl ℓ) := ϑ.invAvatar φ • (R φ).val
  have hT_cont : Continuous T := by
    obtain ⟨-, h_anti : IsFromU1 (placesDividing D.E ℓ) ϑ.Q ϑ.invAvatar, -⟩ := hϑ
    exact h_anti.isLocallyConstant.continuous.smul (continuous_val.comp hR.continuous)
  have hT_scale (i : ℕ) : T ((γ ^ i) ^ ℓ ^ ν * g) = (y ^ ℓ ^ ν) ^ i • T g := by
    simp [T, h_twist, hγy, _root_.smul_pow, smul_comm (ϑ.invAvatar g), pow_right_comm y]
  obtain ⟨i, hi⟩ : ∃ i : ℕ, ∀ᶠ φ : AbsGal D in nhds ((γ ^ i) ^ ℓ ^ ν * g),
      1 ≤ ‖(T φ).charpoly.eval 1‖ :=
    exists_eventually_one_le_norm_eval_charpoly hT_cont _ hT_scale (hy ν)
  let F : Filter (FrobeniusDatum D.E) := mostFrobeniiAt D.E ((γ ^ i) ^ ℓ ^ ν * g)
  have hF : F ≤ mostFrobenii D.E := inf_le_left
  have h_good : ∀ᶠ z : FrobeniusDatum D.E in F, z.place ∉ badPlaces D ℓ :=
    hF (eventually_mostFrobenii (badPlaces D ℓ).eventually_cofinite_notMem fun _ hz ↦ hz)
  have h_offLevel : ∀ᶠ z : FrobeniusDatum D.E in F, B.IsOffLevel ![] ℓ z.place :=
    hF (eventually_mostFrobenii B.eventually_isOffLevel fun _ hz ↦ hz)
  have h_away : ∀ᶠ z : FrobeniusDatum D.E in F, 1 ≤ ‖(T z.frob).charpoly.eval 1‖ :=
    mem_inf_of_right (preimage_mem_comap hi)
  refine ⟨γ ^ i, by simp [h_cyc], h_good.and (h_offLevel.and (.and ?_ h_away))⟩
  -- (b) concerns finitely many systems `x`.
  refine eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun h_weak ↦ ?_
  obtain ⟨f, ⟨hf, -⟩, hf_ne⟩ := x.prop
  exact hF (eventually_exists_hasRootChain hf hf_ne h_weak (h_int x))

/-- The auxiliary places of the Taylor–Wiles method (`erh-5` R8 Page 3 half-gap-free form). Let the
types `c` form a lift setting for the pair of hermitian spaces `O` and the auxiliary twist `ϑ` of
ramification at most `ram`, and let the systems of the base data `B` have integral characteristic
polynomials. Let `x₀` lift the row `R` of weights `wt`: the trace of its normalised representation
is that of the twist of `R` plus the powers `cyclotomicInv ^ e`, `e < O.rankDiff` (`HasLiftTrace`).
Then there are a Galois element `g₁` (supplied by `ERH.target5_ramifiedPrimes_unit`), a finite
linear order `J`, and `d` tests in each positive exponent. Over `D.E(μ_ℓ)`, the class number times
the local power index is divisible by `ℓ ^ d`. Before choosing the precision, `card J = (O.rankDiff - 1) * d`. For
each `ν > 0` some places `Q` of norm `1` modulo `ℓ ^ ν`, indexed by `J`, satisfy: (a) they form a
triangle for `g₁⁻¹` (`IsPrimeTriangle`) with sharp separation `sepExp D ℓ` and pre-compression
bound `triangleBound D ℓ` (requiring no comparison of `[D.E : ℚ]` or `rootDiscr D.E` against
`D.halfGap`); (b) they avoid `badPlaces D ℓ` and are off the base level, so are unramified for the
forms of `B`; (c) for every weak lift `x` of base level congruent to `x₀`, the Hecke polynomial at
the place of index `j` and norm `q`, with the variable rescaled by the normalising character, is
the chain `∏ (X - q ^ i)`, `i < O.rankDiff`, times a divisor of an integral `e j` that has value
`1` at `1` and does not depend on `x`. -/
lemma exists_taylorWilesPlaces_hasRootChain {P : Parameters kBase} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Nonempty n]
    {O : DescentPair D.E r n} {ϑ : D.Twist}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]} (hc : IsLiftSetting O c ϑ)
    {ram : ENNReal} (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram)
    (B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp) D.chosenGroupOrder)
    (h_int : ∀ (x : B.Eigensystem ![]) (g : Gal(Ω/D.E)) (i : ℕ),
      ‖(normalisedRep O x.val.galRep g).val.charpoly.coeff i‖ ≤ 1)
    {x₀ : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)} {wt : (D.E →+* ℂ) → Multiset ℤ}
    {R : GalRep ℓ D.E r} (hR : IsMainSummandLike D O.rankDiff wt R)
    (h_trace : HasLiftTrace ϑ.invAvatar R O.rankDiff (normalisedRep O x₀.galRep)) :
    let F := fixedFieldOf ((cyclotomicCharMod Ω ℓ : Gal(Ω/D.E) →* (ZMod ℓ)ˣ).ker)
    ∃ (g₁ : AbsGal D) (J : Type) (_ : Fintype J) (_ : LinearOrder J)
      (exponent : J →o {e : Fin O.rankDiff // 0 < (e : ℕ)}) (d : ℕ),
      ℓ ^ d ∣ NumberField.classNumber F * (idelesPowAt (placesDividing F ℓ) ℓ).index ∧
      card J = (O.rankDiff - 1) * d ∧ (∀ e, card {j : J // exponent j = e} = d) ∧
      ∀ ν > (0 : ℕ), ∃ Q : TaylorWilesPlaces D.E J (ℓ ^ ν),
      -- (a)
      IsPrimeTriangle ν Q.place (fun j : J ↦ (Q.frobData j).isPlaceOver.tameGenerator)
        (fun j : J ↦ (Q.frobData j).frob) g₁⁻¹ O.rankDiff exponent (sepExp D ℓ)
        (triangleBound D ℓ) ∧
      -- (b)
      (∀ j : J, Q.place j ∉ badPlaces D ℓ) ∧
      (∀ j : J, B.IsOffLevel ![] ℓ (Q.place j)) ∧
      -- (c)
      ∃ e : J → EllAdicIntegers[X], (∀ j : J, (e j).eval 1 = 1) ∧
        ∀ (j : J) (x : B.Eigensystem ![]),
        (∀ (g : Gal(Ω/D.E)) (k : ℕ), ‖(normalisedRep O x.val.galRep g).val.charpoly.coeff k -
          (normalisedRep O x₀.galRep g).val.charpoly.coeff k‖ < 1) →
        IsWeakLift O x.val →
        HasRootChain (x.val.heckePolyAt (Q.place j)) ((e j).map (algebraMap EllAdicIntegers ℂ))
          (Q.place j).q (ιℓ.symm (normalizingAvatar O (Q.frobData j).frob).val)⁻¹ O.rankDiff := by
  -- Apply `exists_isPrimeTriangle_of_ray_index` with the simultaneous generator `g₁` from
  -- `ERH.target5_ramifiedPrimes_unit` to the set `W` of
  -- `exists_eventually_hasRootChain_mostFrobeniiAt`, and take for `e j` the product of the
  -- polynomials that `W` gives for the finitely many `x`.
  obtain ⟨g₁, hg₁_all⟩ := New.Selmer.exists_simultaneous_generator_params P D.towerExp
  have hg₁_gen : (cyclotomicChar Ω ℓ).IsGeneratorModKer g₁ := (hg₁_all ℓ).1
  set q : ℕ := P.q₁ D.towerExp * P.d
  set h : ℕ := ERH.cyclotomicDenomExp q D.t ℓ
  have hg₁_term : ∀ a : ℕ, 0 < a →
      (cyclotomicChar Ω ℓ g₁ ^ a).val - 1 ∣ (ℓ : ℤ_[ℓ]) ^ ERH.cyclotomicTermExp q a ℓ :=
    (hg₁_all ℓ).2
  have hg₁ : ∀ a ∈ Set.Ioo 0 D.t, (cyclotomicChar Ω ℓ g₁ ^ a).val - 1 ∣ ℓ ^ h :=
    fun a ⟨ha_pos, ha_lt⟩ ↦ (hg₁_term a ha_pos).trans
      (pow_dvd_pow (ℓ : ℤ_[ℓ]) (ERH.cyclotomicTermExp_le_cyclotomicDenomExp ha_pos ha_lt))
  let χ (x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)) (g : Gal(Ω/D.E)) :
    (PadicAlgCl ℓ)[X] :=
    (normalisedRep O x.galRep g).val.charpoly
  let chain (g : Gal(Ω/D.E)) : (PadicAlgCl ℓ)[X] :=
    ∏ i ∈ Finset.range O.rankDiff, (X - C (cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ i))
  let twisted (g : Gal(Ω/D.E)) : (PadicAlgCl ℓ)[X] := (ϑ.invAvatar g • (R g).val).charpoly
  let Near : Type := {x : B.Eigensystem ![] //
    (∀ (g : Gal(Ω/D.E)) (k : ℕ), ‖(χ x g).coeff k - (χ x₀ g).coeff k‖ < 1) ∧ IsWeakLift O x.val}
  let HasShape (x : B.Eigensystem ![]) (y : FrobeniusDatum D.E) (e : EllAdicIntegers[X]) : Prop :=
    HasRootChain (x.val.heckePolyAt y.place) (e.map (algebraMap EllAdicIntegers ℂ)) y.place.q
      (ιℓ.symm (normalizingAvatar O y.frob).val)⁻¹ O.rankDiff
  let W : Set (FrobeniusDatum D.E) := {y | y.place ∉ badPlaces D ℓ ∧ B.IsOffLevel ![] ℓ y.place ∧
    (∀ x : B.Eigensystem ![], IsWeakLift O x.val → ∀ S : (PadicAlgCl ℓ)[X], 1 ≤ ‖S.eval 1‖ →
      (∀ k : ℕ, ‖(χ x y.frob).coeff k - (S * chain y.frob).coeff k‖ < 1) →
      ∃ e : EllAdicIntegers[X], HasShape x y e ∧ e.eval 1 = 1) ∧
    1 ≤ ‖(twisted y.frob).eval 1‖}
  have hW (ν : ℕ) (g : AbsGal D) : ∃ δ : Gal(Ω/D.E), cyclotomicChar Ω ℓ δ = 1 ∧
      W ∈ mostFrobeniiAt D.E (δ ^ ℓ ^ ν * g) :=
    exists_eventually_hasRootChain_mostFrobeniiAt hϑ B h_int hR ν g
  obtain ⟨-, h_rank⟩ : card r ≤ D.r ∧ O.rankDiff ≤ D.t := hc.rank_le
  have h_inf_places : 4 ≤ D.f :=
    calc 4 ≤ D.m ^ 22 := D.nat_le_of_hasLogBound
      _ ≤ D.f := D.f_mem_Icc.1
  have h_four_dvd_padic : (4 : ℤ_[ℓ]) ∣ (ℓ : ℤ_[ℓ]) ^ padicValNat ℓ 4 := by
    by_cases h2 : ℓ = 2
    · subst h2
      have hv : padicValNat 2 4 = 2 := by
        rw [Nat.padicValNat_def, ← (4 : ℕ).factorization_def Nat.prime_two,
          show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
      rw [hv]
      exact dvd_of_eq (by norm_num)
    · have hcop : ¬ℓ ∣ 4 := fun hdvd ↦ h2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : ℓ.Prime)
        Nat.prime_two).1 ((Fact.out : ℓ.Prime).dvd_of_dvd_pow (show ℓ ∣ 2 ^ 2 by simpa using hdvd)))
      have hunit : IsUnit (4 : ℤ_[ℓ]) :=
        PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
          ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.2 hcop))
      exact hunit.dvd
  have h_vandermonde (e : Fin O.rankDiff) :
      ∏ k ∈ Finset.univ.erase e,
        ((cyclotomicChar Ω ℓ g₁ ^ e.val).val - (cyclotomicChar Ω ℓ g₁ ^ k.val).val) ∣
          (ℓ : ℤ_[ℓ]) ^ ERH.stabilizerExp q (D.t - 1) ℓ := by
    set u : ℤ_[ℓ]ˣ := cyclotomicChar Ω ℓ g₁
    have h_split : Finset.univ.erase e =
        Finset.univ.filter (· < e) ∪ Finset.univ.filter (e < ·) := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
        true_and]
      exact ne_iff_lt_or_gt
    have h_disj : Disjoint (Finset.univ.filter (· < e)) (Finset.univ.filter (e < ·)) :=
      Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ lt_asymm h1 h2
    have h_lt_dvd : ∏ k ∈ Finset.univ.filter (· < e), ((u ^ e.val).val - (u ^ k.val).val) ∣
        (ℓ : ℤ_[ℓ]) ^ ERH.stabilizerExp q e.val ℓ := by
      have h_each (k : Fin O.rankDiff) (hk : k ∈ Finset.univ.filter (· < e)) :
          (u ^ e.val).val - (u ^ k.val).val ∣
            (ℓ : ℤ_[ℓ]) ^ ERH.cyclotomicTermExp q (e.val - k.val) ℓ := by
        have hke : k.val < e.val := (Finset.mem_filter.1 hk).2
        have h_eq : (u ^ e.val).val - (u ^ k.val).val =
            (u ^ k.val).val * ((u ^ (e.val - k.val)).val - 1) := by
          simp only [Units.val_pow_eq_pow_val]
          rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hke.le]
        rw [h_eq]
        exact (Units.isUnit (u ^ k.val)).mul_left_dvd.2 (hg₁_term _ (Nat.sub_pos_of_lt hke))
      have h_prod := Finset.prod_dvd_prod_of_dvd _ _ h_each
      rw [Finset.prod_pow_eq_pow_sum] at h_prod
      have h_sum_eq : ∑ k ∈ Finset.univ.filter (· < e), ERH.cyclotomicTermExp q (e.val - k.val) ℓ =
          ∑ a ∈ Finset.Icc 1 e.val, ERH.cyclotomicTermExp q a ℓ := by
        refine Finset.sum_bij (fun k _ ↦ e.val - k.val) ?_ ?_ ?_ ?_
        · intro k hk
          have hke : k.val < e.val := (Finset.mem_filter.1 hk).2
          exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1 : k₁.val < e.val := (Finset.mem_filter.1 hk₁).2
          have h2 : k₂.val < e.val := (Finset.mem_filter.1 hk₂).2
          exact Fin.ext (by omega)
        · intro a ha
          have ha' := Finset.mem_Icc.1 ha
          refine ⟨⟨e.val - a, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · change e.val - a < e.val; omega
          · dsimp only; omega
        · intro _ _; rfl
      rwa [h_sum_eq, ERH.sum_Icc_cyclotomicTermExp_eq_stabilizerExp] at h_prod
    have h_gt_dvd : ∏ k ∈ Finset.univ.filter (e < ·), ((u ^ e.val).val - (u ^ k.val).val) ∣
        (ℓ : ℤ_[ℓ]) ^ ERH.stabilizerExp q (O.rankDiff - 1 - e.val) ℓ := by
      have h_each (k : Fin O.rankDiff) (hk : k ∈ Finset.univ.filter (e < ·)) :
          (u ^ e.val).val - (u ^ k.val).val ∣
            (ℓ : ℤ_[ℓ]) ^ ERH.cyclotomicTermExp q (k.val - e.val) ℓ := by
        have hek : e.val < k.val := (Finset.mem_filter.1 hk).2
        have h_eq : (u ^ e.val).val - (u ^ k.val).val =
            (-(u ^ e.val)).val * ((u ^ (k.val - e.val)).val - 1) := by
          simp only [Units.val_neg, Units.val_pow_eq_pow_val]
          rw [neg_mul, mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hek.le, neg_sub]
        rw [h_eq]
        exact (Units.isUnit (-(u ^ e.val))).mul_left_dvd.2 (hg₁_term _ (Nat.sub_pos_of_lt hek))
      have h_prod := Finset.prod_dvd_prod_of_dvd _ _ h_each
      rw [Finset.prod_pow_eq_pow_sum] at h_prod
      have h_sum_eq : ∑ k ∈ Finset.univ.filter (e < ·), ERH.cyclotomicTermExp q (k.val - e.val) ℓ =
          ∑ a ∈ Finset.Icc 1 (O.rankDiff - 1 - e.val), ERH.cyclotomicTermExp q a ℓ := by
        refine Finset.sum_bij (fun k _ ↦ k.val - e.val) ?_ ?_ ?_ ?_
        · intro k hk
          have hek : e.val < k.val := (Finset.mem_filter.1 hk).2
          exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1 : e.val < k₁.val := (Finset.mem_filter.1 hk₁).2
          have h2 : e.val < k₂.val := (Finset.mem_filter.1 hk₂).2
          exact Fin.ext (by omega)
        · intro a ha
          have ha' := Finset.mem_Icc.1 ha
          refine ⟨⟨e.val + a, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · change e.val < e.val + a; omega
          · dsimp only; omega
        · intro _ _; rfl
      rwa [h_sum_eq, ERH.sum_Icc_cyclotomicTermExp_eq_stabilizerExp] at h_prod
    rw [h_split, Finset.prod_union h_disj]
    have h_mul := mul_dvd_mul h_lt_dvd h_gt_dvd
    rw [← pow_add] at h_mul
    refine h_mul.trans (pow_dvd_pow (ℓ : ℤ_[ℓ]) ?_)
    have h_add : e.val + (O.rankDiff - 1 - e.val) = O.rankDiff - 1 := by omega
    exact (ERH.stabilizerExp_add_le q e.val (O.rankDiff - 1 - e.val) ℓ).trans
      (by rw [h_add]; exact ERH.stabilizerExp_mono (Nat.sub_le_sub_right h_rank 1))
  have h_four_sq (e : {e : Fin O.rankDiff // 0 < e.val}) :
      (4 * ((cyclotomicChar Ω ℓ g₁ ^ e.1.val).val - 1) ^ 2 : ℤ_[ℓ]) ∣ (ℓ : ℤ_[ℓ]) ^ sepExp D ℓ := by
    have he : (cyclotomicChar Ω ℓ g₁ ^ e.1.val).val - 1 ∣ (ℓ : ℤ_[ℓ]) ^ h :=
      hg₁ _ ⟨e.2, lt_of_lt_of_le e.1.isLt h_rank⟩
    calc (4 * ((cyclotomicChar Ω ℓ g₁ ^ e.1.val).val - 1) ^ 2 : ℤ_[ℓ])
        ∣ (ℓ : ℤ_[ℓ]) ^ padicValNat ℓ 4 * ((ℓ : ℤ_[ℓ]) ^ h) ^ 2 :=
          mul_dvd_mul h_four_dvd_padic (pow_dvd_pow_of_dvd he 2)
      _ = (ℓ : ℤ_[ℓ]) ^ (padicValNat ℓ 4 + 2 * h) := by rw [← pow_mul, mul_comm h 2, ← pow_add]
      _ ∣ (ℓ : ℤ_[ℓ]) ^ sepExp D ℓ := pow_dvd_pow _ (Nat.add_le_add_left (le_max_right _ _) _)
  have h_compl_eq (e : Fin O.rankDiff) : ({e}ᶜ : Finset (Fin O.rankDiff)) = Finset.univ.erase e := by
    ext k; simp
  have h4 : ℓ = 2 → ∃ ζ : D.E, IsPrimitiveRoot ζ 4 := fun _ ↦ by
    obtain ⟨ζ, hζ⟩ := HasPrimitiveRoot5040.exists_primitive_root (E := D.E)
    exact ⟨ζ ^ 1260, by simpa using hζ.pow_of_dvd (by norm_num) (by norm_num : 1260 ∣ 5040)⟩
  obtain ⟨d, hd, J, _, _, exponent, hJ, h_fibres, h_places⟩ := exists_isPrimeTriangle_of_ray_index
    h4 O.rankDiff (A := sepExp D ℓ) hg₁_gen
    (fun e ↦ by
      rw [h_compl_eq e]
      exact (h_vandermonde e).trans
        (pow_dvd_pow _ ((le_max_left _ _).trans (Nat.le_add_left _ _))))
    (fun e ↦ by
      rw [h_compl_eq e.1]
      have hmul : (4 : ℤ_[ℓ]) * ∏ k ∈ Finset.univ.erase e.1,
          ((cyclotomicChar Ω ℓ g₁ ^ e.1.val).val - (cyclotomicChar Ω ℓ g₁ ^ k.val).val) ∣
            (ℓ : ℤ_[ℓ]) ^ (padicValNat ℓ 4 + ERH.stabilizerExp q (D.t - 1) ℓ) := by
        rw [pow_add]
        exact mul_dvd_mul h_four_dvd_padic (h_vandermonde e.1)
      exact hmul.trans (pow_dvd_pow _ (Nat.add_le_add_left (le_max_left _ _) _)))
    h_four_sq
    h_inf_places
  have h_tri_le : (max O.rankDiff 1 * d + 1) * sepExp D ℓ ≤ triangleBound D ℓ := by
    have h_count := (le_detectingBound_of_pow_dvd_ray_index (E := D.E) ℓ hd).trans
      (Nat.mul_le_mul_left _ (Nat.le_succ _))
    unfold triangleBound
    gcongr
  refine ⟨g₁, J, inferInstance, inferInstance, exponent, d, hd, hJ, h_fibres,
    fun ν hν ↦ ?_⟩
  obtain ⟨Q, h_triangle_raw, hQ : ∀ j : J, Q.frobData j ∈ W⟩ := h_places ν hν W (fun g _ ↦ hW ν g)
  have h_triangle : IsPrimeTriangle ν Q.place (fun j : J ↦ (Q.frobData j).isPlaceOver.tameGenerator)
      (fun j : J ↦ (Q.frobData j).frob) g₁⁻¹ O.rankDiff exponent (sepExp D ℓ)
      (triangleBound D ℓ) :=
    { isTameGeneratorFamily := h_triangle_raw.isTameGeneratorFamily
      exists_test_points := by
        obtain ⟨s, hs_ker, hs_card, hs_det, hs_even⟩ := h_triangle_raw.exists_test_points
        exact ⟨s, hs_ker, hs_card.trans h_tri_le, hs_det, hs_even⟩
      prod_dvd := h_triangle_raw.prod_dvd
      pow_smul_eq_zero := h_triangle_raw.pow_smul_eq_zero
      four_mul_sq_dvd := h_triangle_raw.four_mul_sq_dvd }
  -- The polynomials of `x₀` are those of the twist of `R` times the chain, as the traces of all
  -- powers agree.
  have hx₀ (g : AbsGal D) : χ x₀ g = twisted g * chain g := by
    refine charpoly_eq_mul_of_trace_pow_add _ _ _ ?_
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) fun k _ ↦ ?_
    · have h0 := h_trace 1
      simp only [map_one, Units.val_one, Matrix.trace_one, one_mul, one_pow,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h0
      rw [Finset.card_range]
      exact_mod_cast h0
    · simpa [_root_.smul_pow, pow_right_comm] using h_trace (g ^ k)
  have h_good (j : J) : Q.place j ∉ badPlaces D ℓ := by
    obtain ⟨h_notMem, -⟩ := hQ j
    exact h_notMem
  have h_offLevel (j : J) : B.IsOffLevel ![] ℓ (Q.place j) := by
    obtain ⟨-, h_off, -⟩ := hQ j
    exact h_off
  -- So the condition in `W` applies with `S` the polynomial of the twist.
  have h_shape (j : J) (x : Near) :
      ∃ e : EllAdicIntegers[X], HasShape x.val (Q.frobData j) e ∧ e.eval 1 = 1 := by
    obtain ⟨-, -, h_hecke, h_away⟩ := hQ j
    obtain ⟨h_congr, h_weak⟩ := x.prop
    refine h_hecke x h_weak (twisted (Q.frobData j).frob) h_away fun k ↦ ?_
    rw [← hx₀]
    exact h_congr _ k
  choose e h_string he using h_shape
  have : Fintype Near := Fintype.ofFinite Near
  refine ⟨Q, h_triangle, h_good, h_offLevel, fun j ↦ ∏ x : Near, e j x,
    by simp [eval_prod, he], fun j x h_congr h_weak ↦ ?_⟩
  obtain ⟨S, hS, h_dvd⟩ := h_string j ⟨x, h_congr, h_weak⟩
  exact ⟨S, hS, h_dvd.trans (Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ _)))⟩

/-- A continuous representation of a compact group over `ℚ̄_ℓ` keeps a lattice, so its
characteristic polynomials have integral coefficients. -/
lemma norm_charpoly_coeff_le_one_of_continuous {ℓ : ℕ} [ThePrime ℓ] {G n : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Fintype n] [DecidableEq n]
    {ρ : G →* GL n (PadicAlgCl ℓ)} (hρ : Continuous ρ) (g : G) (i : ℕ) :
    ‖(ρ g).val.charpoly.coeff i‖ ≤ 1 := by
  obtain ⟨O, u, hu⟩ : ∃ (O : CoeffRing ℓ) (u : G →* Matrix n n O), IsLatticeIn ρ u :=
    (eventually_exists_isLatticeIn hρ).exists
  simp [hu.charpoly_eq_map]

/-- Let `u x g` be matrices over `ℚ̄_ℓ` with integral characteristic polynomials, and suppose that
for each `x` some `u x g` does not have the eigenvalue `1`. Then for each `x` there is `elt x` such
that `det (1 - u x (elt x))` is a nonzero element `value x` of the valuation ring of `ℚ̄_ℓ`. -/
lemma exists_det_one_sub_ne_zero {ℓ : ℕ} [ThePrime ℓ] {Y G n : Type} [Fintype n] [DecidableEq n]
    (u : Y → G → Matrix n n (PadicAlgCl ℓ))
    (h_int : ∀ (x : Y) (g : G) (i : ℕ), ‖(u x g).charpoly.coeff i‖ ≤ 1)
    (h_reg : ∀ x : Y, ∃ g : G, ¬(u x g).charpoly.IsRoot 1) :
    ∃ (elt : Y → G) (value : Y → EllAdicIntegers),
      (∀ x : Y, algebraMap EllAdicIntegers (PadicAlgCl ℓ) (value x) = (1 - u x (elt x)).det) ∧
      ∀ x : Y, value x ≠ 0 := by
  have h_eval (M : Matrix n n (PadicAlgCl ℓ)) : (1 - M).det = M.charpoly.eval 1 := by
    rw [Matrix.eval_charpoly, map_one]
  have h_exists (x : Y) : ∃ g : G, (1 - u x g).det ≠ 0 := by
    simpa only [h_eval, Polynomial.IsRoot.def] using h_reg x
  choose elt h_elt using h_exists
  have h_mem (x : Y) : (1 - u x (elt x)).det ∈ intQpBar ℓ := by
    rw [h_eval, Polynomial.eval_eq_sum_range]
    have h_coeff (i : ℕ) : (u x (elt x)).charpoly.coeff i ∈ intQpBar ℓ := h_int x (elt x) i
    exact sum_mem fun i _ ↦ mul_mem (h_coeff i) (pow_mem (one_mem _) i)
  let value (x : Y) : EllAdicIntegers := ⟨(1 - u x (elt x)).det, h_mem x⟩
  have h_value (x : Y) :
      algebraMap EllAdicIntegers (PadicAlgCl ℓ) (value x) = (1 - u x (elt x)).det := rfl
  refine ⟨elt, value, h_value, fun x h_zero ↦ h_elt x ?_⟩
  rw [← h_value, h_zero, map_zero]

/-- Let `u x g` be matrices over `ℚ̄_ℓ` with integral characteristic polynomials, `x` in a finite
type. There are finitely many elements `elt k` and nonzero elements `value k` of the valuation ring
of `ℚ̄_ℓ` such that the product of the `value k - det (1 - u x (elt k))` vanishes at every `x` for
which some `u x g` does not have the eigenvalue `1`. -/
lemma exists_prod_sub_det_one_sub_eq_zero {ℓ : ℕ} [ThePrime ℓ] {Y G n : Type} [Finite Y] [Fintype n]
    [DecidableEq n] (u : Y → G → Matrix n n (PadicAlgCl ℓ))
    (h_int : ∀ (x : Y) (g : G) (i : ℕ), ‖(u x g).charpoly.coeff i‖ ≤ 1) :
    ∃ (K : Type) (_ : Fintype K) (elt : K → G) (value : K → EllAdicIntegers),
      (∀ k : K, value k ≠ 0) ∧
      ∀ x : Y, (∃ g : G, ¬(u x g).charpoly.IsRoot 1) →
        ∏ k : K,
          (algebraMap EllAdicIntegers (PadicAlgCl ℓ) (value k) - (1 - u x (elt k)).det) = 0 := by
  -- One factor for each such `x`.
  let Reg : Type := {x : Y // ∃ g : G, ¬(u x g).charpoly.IsRoot 1}
  obtain ⟨elt, value, h_value, h_ne⟩ : ∃ (elt : Reg → G) (value : Reg → EllAdicIntegers),
      (∀ x : Reg,
        algebraMap EllAdicIntegers (PadicAlgCl ℓ) (value x) = (1 - u x.val (elt x)).det) ∧
      ∀ x : Reg, value x ≠ 0 :=
    exists_det_one_sub_ne_zero (fun (x : Reg) (g : G) ↦ u x.val g) (fun x ↦ h_int x.val)
      fun x ↦ x.prop
  refine ⟨Reg, Fintype.ofFinite Reg, elt, value, h_ne, fun x hx ↦ ?_⟩
  exact Finset.prod_eq_zero (i := ⟨x, hx⟩) (by simp) (sub_eq_zero.2 (h_value ⟨x, hx⟩))

/-- The least positive precision clearing a nonzero algebraic `ℓ`-adic integer
is the ceiling of its normalized valuation, with a minimum of one for units. -/
lemma pos_and_dvd_prime_pow_iff {ℓ : ℕ} [ThePrime ℓ] {b : EllAdicIntegers} (hb : b.val ≠ 0) (ν : ℕ) :
    (0 < ν ∧ b ∣ (ℓ : EllAdicIntegers) ^ ν) ↔ max 1 ⌈(ellVal b.val).toReal⌉₊ ≤ ν := by
  have h_finite : ellVal (ℓ := ℓ) b.val ≠ ⊤ := by simpa [ellVal] using hb
  have h_pow : ellVal (((ℓ : EllAdicIntegers) ^ ν).val) = ν := by
    change ellVal (algebraMap EllAdicIntegers (PadicAlgCl ℓ) ((ℓ : EllAdicIntegers) ^ ν)) = _
    simp
  have h_dvd : b ∣ (ℓ : EllAdicIntegers) ^ ν ↔ ellVal b.val ≤ ν :=
    (dvd_iff_ellVal_le (x := b) (y := (ℓ : EllAdicIntegers) ^ ν)).trans (by rw [h_pow])
  have h_real := ENNReal.toReal_le_toReal h_finite (ENNReal.natCast_ne_top ν)
  rw [max_le_iff]
  refine and_congr (show 0 < ν ↔ 1 ≤ ν from Iff.rfl) ?_
  rw [h_dvd, Nat.ceil_le]
  simpa only [ENNReal.toReal_natCast] using h_real.symm

/-- A nonzero `ℓ`-adic integer divides a positive power of `ℓ`. -/
lemma exists_dvd_prime_pow_succ {ℓ : ℕ} [ThePrime ℓ] {b : EllAdicIntegers} (hb : b.val ≠ 0) :
    ∃ ν : ℕ, b ∣ (ℓ : EllAdicIntegers) ^ (ν + 1) := by
  exact ⟨_, ((pos_and_dvd_prime_pow_iff hb _).2
    (max_le (Nat.succ_pos _) (Nat.le_succ _))).2⟩

/-- The character `normalizingAvatar O` is unramified away from `ℓ`, so it is trivial at the tame
generator of a place `A` over `w ∤ ℓ`. -/
lemma normalizingAvatar_tameGenerator {P : Parameters kBase} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] (O : DescentPair D.E r n)
    {w : FinPlace D.E} {A : ClosurePlace} (hA : IsPlaceOver A w) (hw : ↑ℓ ∉ w.asIdeal) :
    (normalizingAvatar O hA.tameGenerator : PadicAlgCl ℓ) = 1 := by
  rw [normalizingAvatar_eq_of_isFrob_inv hA hw 0 (inv_mem hA.tameGenerator.prop), pow_zero]

/-- There is a common Ribet element for a finite family `sys` of systems, with normalised Galois
representations `N x`. Assume the following. The types `c` form a lift setting for `O` and the twist
`ϑ`, whose ramification is at most `ram`. The places `w j`, with tame generators `tame j` and
Frobenius elements `φ j`, form a triangle (`IsPrimeTriangle`) with bounds `sepExp D ℓ` and
`triangleBound D ℓ`. Each `N x` has the weights `wt` and
the type made from `c` and `O.rankDiff` eigenvalues `1` (`IsRepOfType`), and
`(N x g - ϑ.invAvatar g) (N x g - 1) = 0` on inertia above `ϑ.Q` and its conjugate. Each system in
`𝓧` lifts a row with a twisted lattice, and for `sys x₀` the Selmer length of the twisted row is at
most the finite `sel` (`IsLiftWithTwistedLattice`). The module `𝒥` holds `ℓ ^ ν` times all traces of
the `N x`, and the traces of the relations, with polynomials `e j` of value `1` at `1`, that tie
`tame j` to `φ j` (`IsTraceIdeal`). Then one family `f` of polynomials in the `X j` multiplies every
family `x ↦ det (1 - N x g)` into `𝒥`, has on `𝓧` no monomial properly dividing `∏ X j`, and has at
`x₀` a coefficient `d` of `∏ X j` with `D.chosenGroupOrder ^ 2 * d` of valuation at most
`liftValuationBoundAtCost oddCost ℓ O ram sel`. -/
lemma exists_isCommonRibetElement_ellVal_le {P : Parameters kBase} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair D.E r n} {ϑ : D.Twist}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]} (hc : IsLiftSetting O c ϑ)
    {ram : ENNReal} (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram)
    {J : Type} [Fintype J] [LinearOrder J] {ν : ℕ} {w : J → FinPlace D.E} {tame φ : J → AbsGal D}
    {exponent : J →o {e : Fin O.rankDiff // 0 < (e : ℕ)}} {g₀ : AbsGal D}
    (h_tri : IsPrimeTriangle ν w tame φ g₀ O.rankDiff exponent (sepExp D ℓ) (triangleBound D ℓ))
    {Y : Type} [Fintype Y] {sys : Y → Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)}
    {wt : (D.E →+* ℂ) → Multiset ℤ}
    (h_isRepOfType : ∀ x : Y, IsRepOfType O O.rankDiff wt
      (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ O.rankDiff)
      (Set.conjClosure ϑ.Q ∪ (Set.range w).conjClosure) (normalisedRep O (sys x).galRep))
    (h_quad : ∀ x : Y, ∀ g ∈ inertiaAbove (Set.conjClosure ϑ.Q),
      ((normalisedRep O (sys x).galRep g).val - ϑ.invAvatar g • 1) *
        ((normalisedRep O (sys x).galRep g).val - 1) = 0)
    {𝓧 : Set (Isotypic (stdSpace D.E n) (O.columnCount, O.detExp))} (x₀ : sys ⁻¹' 𝓧) {sel : ENNReal}
    (h_lift : ∀ x ∈ 𝓧, IsLiftWithTwistedLattice O ϑ sel (sys x₀) x)
    (h_sel_ne_top : sel ≠ ⊤) {S : Subalgebra EllAdicIntegers (Y → MvPolynomial J (PadicAlgCl ℓ))}
    {𝒥 : Submodule S (Y → MvPolynomial J (PadicAlgCl ℓ))} {e : J → EllAdicIntegers[X]}
    (h𝒥 : IsTraceIdeal 𝒥 (fun (x : Y) (g : AbsGal D) ↦ (normalisedRep O (sys x).galRep g).val)
      (ℓ ^ ν : EllAdicIntegers) tame φ (fun j : J ↦ j) e)
    (he : ∀ j : J, (e j).eval 1 = 1) {oddCost : ℕ} (hX_odd : OddColumnCostLe D ℓ oddCost) :
    ∃ d : PadicAlgCl ℓ,
      IsCommonRibetElement 𝒥
        (fun (g : AbsGal D) (x : Y) ↦ (1 - (normalisedRep O (sys x).galRep g).val).det) x₀ d ∧
      ellVal (ℓ := ℓ) (D.chosenGroupOrder ^ 2 * d) ≤ liftValuationBoundAtCost oddCost ℓ O ram sel := by
  choose jumps R hR h_trace γ y h_lattice h_selmer using
    fun x : sys ⁻¹' 𝓧 ↦ h_lift (sys x) x.prop
  obtain ⟨d, hd, hd_le⟩ :=
    ribet_columns hc hϑ h_tri h_isRepOfType h_quad hR h_trace h_lattice h𝒥 he
    x₀ (h_selmer x₀ rfl) h_sel_ne_top (hX_odd.at_rank (hR x₀).t_le ν)
  refine ⟨d, hd, ?_⟩
  calc ellVal (ℓ := ℓ) (D.chosenGroupOrder ^ 2 * d)
      ≤ ellVal ((D.chosenGroupOrder : PadicAlgCl ℓ) ^ 2) + ellVal d := ellVal_mul_le
    _ = ellVal d + 2 * padicValNat ℓ D.chosenGroupOrder := by
        rw [ellVal_pow, ellVal_natCast (NeZero.ne _), add_comm, Nat.cast_ofNat]
    _ ≤ liftValuationBoundAtCost oddCost ℓ O ram sel := hd_le

/-- The operator at a base system `x₀ ∈ 𝓧`. Let the types `c` form a lift setting for the pair `O`
and the twist `ϑ`, of ramification at most `ram`. Let each system in `𝓧` lift a row with a twisted
lattice, the Selmer length for `x₀` being at most the finite `sel`. Let `B` be base data. At every
level made of places outside `badPlaces D ℓ`, let each system of `B` have as normalised
representation `N x` one of the weights `wt` and the type made from `c` (`IsRepOfType`), with
`(N x g - ϑ.invAvatar g) (N x g - 1)` zero on inertia above `ϑ.Q` and its conjugate. Then at some
level `L` there are eigenvalues `s` such that: (a) `D.chosenGroupOrder ^ 2 * s x₀` has valuation at
most `liftValuationBound ℓ O ram sel = sel + 2 * O.rankDiff * ram + card r * localDefectBound D
ℓ + denominatorErrorAtCost D oddCost ℓ`; (b) if `l` and `y` are forms of base level, `D.chosenGroupOrder • l` is
integral, `y` is supported on `𝓧` and `l`, `y` have the same components outside the base systems
that are not weak lifts (weak lift: all characteristic polynomials have the root `1`), then
`D.chosenGroupOrder • D.chosenGroupOrder • B.diagOp s y` is integral. Here `B.diagOp s` scales each
system `x` by `s x`, and `D.chosenGroupOrder` is the product of the orders of general linear groups
over the chosen residue fields. -/
lemma exists_ellVal_le_and_diagOp_mem_ellIntegralForms {P : Parameters kBase} {D : Data P} {ℓ : ℕ}
    [ThePrime ℓ]
    [PadicIso ℓ] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Nonempty n]
    {O : DescentPair D.E r n} {ϑ : D.Twist}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]} (hc : IsLiftSetting O c ϑ)
    {ram : ENNReal} (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram)
    {𝓧 : Set (Isotypic (stdSpace D.E n) (O.columnCount, O.detExp))} {sel : ENNReal}
    {x₀ : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)}
    (h_lift : ∀ x ∈ 𝓧, IsLiftWithTwistedLattice O ϑ sel x₀ x)
    (h_sel_ne_top : sel ≠ ⊤) {wt : (D.E →+* ℂ) → Multiset ℤ}
    (B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp) D.chosenGroupOrder)
    (h_isRepOfType : ∀ (K : Type) [Finite K] (u : K → FinPlace D.E),
      (∀ k : K, u k ∉ badPlaces D ℓ) →
      ∀ x ∈ B.Eigensystem u, IsRepOfType O O.rankDiff wt
        (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ O.rankDiff)
        (Set.conjClosure ϑ.Q ∪ (Set.range u).conjClosure) (normalisedRep O x.galRep))
    (h_quad : ∀ (K : Type) [Finite K] (u : K → FinPlace D.E), (∀ k : K, u k ∉ badPlaces D ℓ) →
      ∀ x ∈ B.Eigensystem u, ∀ g ∈ inertiaAbove (Set.conjClosure ϑ.Q),
        ((normalisedRep O x.galRep g).val - ϑ.invAvatar g • 1) *
          ((normalisedRep O x.galRep g).val - 1) = 0)
    (hx₀ : x₀ ∈ 𝓧) (hx₀B : x₀ ∈ B.Eigensystem ![]) {oddCost : ℕ} (hX_odd : OddColumnCostLe D ℓ oddCost) :
    ∃ J : Type, ∃ (_ : Finite J) (L : J → FinPlace D.E) (s : B.Eigensystem L → PadicAlgCl ℓ),
      -- (a)
      (∀ x : B.Eigensystem L, x.val = x₀ →
        ellVal (ℓ := ℓ) (D.chosenGroupOrder ^ 2 * s x) ≤ liftValuationBoundAtCost oddCost ℓ O ram sel) ∧
      -- (b)
      ∀ l ∈ B.formsOfLevel ![], D.chosenGroupOrder • l ∈ BaseLevel.ellIntegralForms →
        ∀ y ∈ B.formsOfLevel ![],
        (∀ s₁ : B.Eigensystem L → PadicAlgCl ℓ,
          (∀ x : B.Eigensystem L, x.val ∈ 𝓧 → s₁ x = 0) → B.diagOp s₁ y = 0) →
        (∀ s₁ : B.Eigensystem L → PadicAlgCl ℓ,
          (∀ x : B.Eigensystem L, x.val ∈ B.Eigensystem ![] → ¬IsWeakLift O x.val → s₁ x = 0) →
          B.diagOp s₁ l = B.diagOp s₁ y) →
        D.chosenGroupOrder • D.chosenGroupOrder • B.diagOp s y ∈ BaseLevel.ellIntegralForms := by
  -- Apply `exists_diagOp_mem_ellIntegralForms` to the functions `δ g x = det (1 - N x g)` and the
  -- product `δ₀ = ∏ k, (value k - δ (elt k))`, which vanishes at the base systems that are not weak
  -- lifts.
  let N (x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)) : GalRep ℓ D.E n :=
    normalisedRep O x.galRep
  have h_int {K : Type} [Finite K] {u : K → FinPlace D.E} (hu : ∀ k : K, u k ∉ badPlaces D ℓ)
      (x : B.Eigensystem u) (g : Gal(Ω/D.E)) (i : ℕ) : ‖(N x g).val.charpoly.coeff i‖ ≤ 1 :=
    norm_charpoly_coeff_le_one_of_continuous (h_isRepOfType K u hu x x.prop).continuous g i
  have h_int_base : ∀ (x : B.Eigensystem ![]) (g : Gal(Ω/D.E)) (i : ℕ),
      ‖(N x g).val.charpoly.coeff i‖ ≤ 1 := h_int (by simp)
  obtain ⟨K, _, elt, value, h_value_ne, h_factor⟩ :
      ∃ (K : Type) (_ : Fintype K) (elt : K → Gal(Ω/D.E)) (value : K → EllAdicIntegers),
        (∀ k : K, value k ≠ 0) ∧ ∀ x : B.Eigensystem ![], ¬IsWeakLift O x.val →
          ∏ k : K, (algebraMap EllAdicIntegers (PadicAlgCl ℓ) (value k) -
            (1 - (N x (elt k)).val).det) = 0 := by
    simpa only [IsWeakLift, not_forall] using
      exists_prod_sub_det_one_sub_eq_zero (fun (x : B.Eigensystem ![]) g ↦ (N x g).val) h_int_base
  -- The repaired detector fixes the exponent of the clearing product before the places are chosen.
  choose τ₀ R₀ hR₀ h_trace₀ _ using h_lift x₀ hx₀
  obtain ⟨g₁, J, _, _, exponent, d, -, hJ, -, h_places⟩ :=
    exists_taylorWilesPlaces_hasRootChain hc hϑ B h_int_base hR₀ h_trace₀
  let bound : EllAdicIntegers := (2 * (card n - 1).factorial : ℕ) *
    ((∏ k : K, value k) * D.chosenGroupOrder ^ 2) ^ ((O.rankDiff - 1) * d + 1)
  have h_bound_ne : bound.val ≠ 0 := by
    have coe_eq (a : EllAdicIntegers) : a.val = algebraMap EllAdicIntegers (PadicAlgCl ℓ) a := rfl
    have h_prod : ∏ k : K, (value k).val ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ h_zero ↦ h_value_ne k (Subtype.ext h_zero)
    simpa [bound, NeZero.ne, coe_eq, map_ofNat] using h_prod
  let ν := max 1 ⌈(ellVal bound.val).toReal⌉₊
  obtain ⟨hν, h_dvd⟩ := (pos_and_dvd_prime_pow_iff h_bound_ne ν).2 le_rfl
  dsimp only [bound] at h_dvd
  rw [← hJ] at h_dvd
  choose Q h_tri h_good h_offLevel e he h_string using h_places ν hν
  -- `N x` is the twist of `x.galRep` by `normalizingAvatar O`, which is continuous, so integral.
  let a : AbsGal D →* EllAdicIntegers :=
    ((coeHom (PadicAlgCl ℓ)).comp (normalizingAvatar O)).codRestrict (intQpBar ℓ)
      fun g ↦ (norm_eq_one_of_continuous (by fun_prop) g).le
  have h_twist : BaseLevel.IsGalRepTwist N a := fun _ _ ↦ rfl
  have h_tame (j : J) : a (Q.frobData j).isPlaceOver.tameGenerator = 1 := by
    obtain ⟨h_notMem, -⟩ := h_tri.isTameGeneratorFamily j
    exact Subtype.ext (normalizingAvatar_tameGenerator O (Q.frobData j).isPlaceOver h_notMem)
  have hx₀Q : x₀ ∈ B.Eigensystem Q.place := by
    obtain ⟨f, ⟨hf_sys, hf_level⟩, hf_ne⟩ := hx₀B
    exact ⟨f, ⟨hf_sys, B.formsOfLevel_base_le Q.place hf_level⟩, hf_ne⟩
  let 𝓨 : Set (B.Eigensystem Q.place) := Subtype.val ⁻¹' 𝓧
  let x₁ : 𝓨 := ⟨⟨x₀, hx₀Q⟩, hx₀⟩
  -- A base system at which `δ₀` does not vanish is a weak lift.
  have h_string' (j : J) (x : B.Eigensystem Q.place) (hx : x.val ∈ B.Eigensystem ![])
      (h_ne : ∏ k : K, (algebraMap EllAdicIntegers (PadicAlgCl ℓ) (value k) -
        (1 - (N x (elt k)).val).det) ≠ 0)
      (h_cong : BaseLevel.IsCongruent N x.val x₀) :
      HasRootChain (x.val.heckePolyAt (Q.place j)) ((e j).map (algebraMap EllAdicIntegers ℂ))
        (Q.place j).q (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ O.rankDiff :=
    h_string j ⟨x, hx⟩ h_cong (not_not.1 (mt (h_factor ⟨x, hx⟩) h_ne))
  have h_rankDiff : O.rankDiff ≠ 0 := by simpa [Nat.sub_eq_zero_iff_le] using O.rank_lt
  have h_ribet
      (S : Subalgebra EllAdicIntegers (B.Eigensystem Q.place → MvPolynomial J (PadicAlgCl ℓ)))
      (𝒥 : Submodule S (B.Eigensystem Q.place → MvPolynomial J (PadicAlgCl ℓ)))
      (h𝒥 : IsTraceIdeal 𝒥 (fun x g ↦ (N x.val g).val) (ℓ ^ ν : EllAdicIntegers)
        (fun j ↦ (Q.frobData j).isPlaceOver.tameGenerator) (fun j ↦ (Q.frobData j).frob)
        (fun j ↦ j) e) :
      ∃ d : PadicAlgCl ℓ, IsCommonRibetElement 𝒥
          (fun (g : Gal(Ω/D.E)) (x : B.Eigensystem Q.place) ↦ (1 - (N x.val g).val).det) x₁ d ∧
        ellVal (ℓ := ℓ) (D.chosenGroupOrder ^ 2 * d) ≤ liftValuationBoundAtCost oddCost ℓ O ram sel :=
    exists_isCommonRibetElement_ellVal_le hc hϑ h_tri (𝓧 := 𝓧)
      (sys := fun x : B.Eigensystem Q.place ↦ x.val)
      (fun x ↦ h_isRepOfType J Q.place h_good x x.prop) (fun x ↦ h_quad J Q.place h_good x x.prop)
      x₁ h_lift h_sel_ne_top h𝒥 he hX_odd
  refine (B.exists_diagOp_mem_ellIntegralForms Q h_offLevel h_twist h_tame
    (fun (g : Gal(Ω/D.E)) (x : B.Eigensystem Q.place) ↦ (1 - (N x.val g).val).det) elt value 𝓨 x₁ e
    h_rankDiff (h_int h_good) h_string' h_dvd h_ribet).elim fun s ⟨h_val, h_op⟩ ↦ ?_
  refine ⟨J, inferInstance, Q.place, s, fun x hx ↦ ?_, fun l hl hl_int y hy h_supp h_agree ↦ ?_⟩
  · obtain rfl : x = x₁ := Subtype.ext hx
    exact h_val
  · refine h_op l hl D.chosenGroupOrder hl_int y hy h_supp fun s' hs' ↦ ?_
    exact h_agree s' fun x hx h_not_weak ↦ hs' x (h_factor ⟨x, hx⟩ h_not_weak)

/-- There is a split place `w`, off the places of `O` and their conjugates, at which the Hecke
polynomial operator, evaluated at the number `O.liftHeckeRoot w` (the inverse of the largest root
`υ q ^ (O.rankDiff - 1)` of the chain that a theta lift has in its Hecke polynomial, with `q` the
norm of `w` and `υ` the Frobenius value of `O.charW`), kills every nonzero form `v` of base level
that lies in a system `x` which is a weak lift: at every Galois element the characteristic
polynomial of the normalised representation of `x` has the root `1`. -/
lemma exists_heckePolyOnForms_eq_zero {P : Parameters kBase} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Nonempty n]
    {O : DescentPair D.E r n} (B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp)
      D.chosenGroupOrder) :
    ∃ (w : FinPlace D.E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure),
      ∀ (x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)) (v : O.FormV),
      v.toSmoothForm ∈ x.val ⊓ B.formsOfLevel ![] →
      v.toSmoothForm ≠ 0 →
      IsWeakLift O x →
      O.heckePolyOnForms hw hS (O.liftHeckeRoot w) v = 0 := by
  obtain ⟨w, ⟨-, -, hℓ, h_eigen⟩, hw, hS⟩ :
      ∃ w : FinPlace D.E, B.IsOffLevel ![] ℓ w ∧ w.IsSplit ∧ w ∉ O.places.conjClosure :=
    ((B.eventually_isOffLevel (L := ![])).and_frequently
      (frequently_isSplit_notMem_places O)).exists
  refine ⟨w, hw, hS, fun x v hv hv₀ h_weak ↦ ?_⟩
  have h_hecke : HasHeckePolyAt (toSmoothForm v :
    Gf D.E n → WeylIndex n (O.columnCount, O.detExp).1 → ℂ) w hw
      (x.heckePolyAt w) :=
    hasHeckePolyAt_of_mem_eigenformsAt (h_eigen x ⟨v.toSmoothForm, hv, hv₀⟩ hv) hw
  -- The numbers `O.charW.frobValue r w * q ^ i`, `i < O.rankDiff`, are roots of the Hecke
  -- polynomial of `v` at `w`. The last of them is `(O.liftHeckeRoot w)⁻¹`, so the reversed
  -- polynomial, by which `O.heckePolyOnForms` acts, vanishes at `O.liftHeckeRoot w`.
  have h_root : (x.heckePolyAt w).IsRoot (O.charW.frobValue r w * w.q ^ (O.rankDiff - 1)) :=
    isRoot_hecke_chain (mem_inf.1 hv).1 hv₀ h_weak hℓ h_hecke (by simp [O.rank_lt])
  obtain ⟨h_fix, t, h_poly, ht⟩ := h_hecke
  have h_root_ne : O.charW.frobValue r w * w.q ^ (O.rankDiff - 1) ≠ 0 := by
    simp [AutChar.frobValue, HeckeChar.atUniformizer, w.ne_bot]
  have h_eval : heckePolyEval n w t (O.liftHeckeRoot w) = 0 := by
    rw [h_poly, IsRoot.def, eval_heckePoly w t h_root_ne] at h_root
    rw [DescentPair.liftHeckeRoot]
    exact (mul_eq_zero.1 h_root).resolve_left (pow_ne_zero _ h_root_ne)
  rw [O.heckePolyOnForms_eq_smul hw hS (hasHeckePolynomial_of_heckeSplit h_fix ht), h_eval,
    zero_smul]

-- Keeps definitional checks from unfolding the finite products.
seal Finset.prod in
/-- Let `typeProjection O c` be the action on forms of the idempotent of the tuple of types `c`,
with range in the image of the element `E` of the group algebra. Let `Z` be stable under it and
under the Hecke polynomial operators `O.heckePolyOnForms`, and let `y` be orthogonal to the false
lifts: the forms in `Zᗮ` and the image of `E` that, at some split place, the Hecke polynomial
operator at its lift Hecke root `O.liftHeckeRoot`, the value expected of a lift, kills. If at one
split place `w` this operator kills the nonzero isotypic forms in the range of `typeProjection O c`
that lie outside `M`, then `typeProjection O c` takes the component of `y` orthogonal to `Z` into
`M`. -/
lemma typeProjection_sub_starProjection_mem {P : Parameters kBase} {D : Data P} {r n : Type} [Fintype r]
    [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z M : Submodule ℂ O.FormV} {y : O.FormV}
    (hZ_hecke : ∀ (w : FinPlace D.E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure) (ξ : ℂ),
      Z ∈ (O.heckePolyOnForms (w := w) hw hS ξ).invtSubmodule)
    (hZ_type : Z ∈ (typeProjection O c).invtSubmodule)
    (h_le : (typeProjection O c).range ≤ (O.groupAlgAction E).range)
    (hy : O.IsOrthogonalToFalseLifts E Zᗮ y)
    {w : FinPlace D.E} {hw : star w ≠ w} {hS : w ∉ O.places.conjClosure}
    (h_kill : ∀ x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp),
      ∀ v ∈ (typeProjection O c).range,
      IsNonzeroIn v x → v ∉ M → O.heckePolyOnForms hw hS (O.liftHeckeRoot w) v = 0) :
    typeProjection O c (y - Z.starProjection y) ∈ M := by
  -- Let `U` be the part of the range orthogonal to `Z`, and `K` the forms in `U` that the Hecke
  -- polynomial kills, which are false lifts. Then `U ⊓ Kᗮ ≤ M`, and the form lies in `U ⊓ Kᗮ`.
  let U : Submodule ℂ O.FormV := (typeProjection O c).range ⊓ Zᗮ
  let K : Submodule ℂ O.FormV := U ⊓ (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)).ker
  have hU (u : FinPlace D.E) (hu : star u ≠ u) (hu_off : u ∉ O.places.conjClosure) (ξ : ℂ) :
      U ∈ (O.heckePolyOnForms hu hu_off ξ).invtSubmodule :=
    Sublattice.inf_mem (range_typeProjection_mem_invtSubmodule hu hu_off ξ)
      (orthogonal_mem_invtSubmodule_heckePolyOnForms hZ_hecke u hu hu_off ξ)
  have hK (u : FinPlace D.E) (hu : star u ≠ u) (hu_off : u ∉ O.places.conjClosure) (ξ : ℂ) :
      K ∈ (O.heckePolyOnForms hu hu_off ξ).invtSubmodule := by
    refine Sublattice.inf_mem (hU u hu hu_off ξ) fun v ↦ ?_
    -- The operators at `u` and `w` commute.
    simp +contextual [O.heckePolyOnForms_comm hw]
  have h_inf_le : U ⊓ Kᗮ ≤ M := by
    refine le_of_isotypic_mem (fun u hu hu_off ξ ↦ Sublattice.inf_mem (hU u hu hu_off ξ)
      (orthogonal_mem_invtSubmodule_heckePolyOnForms hK u hu hu_off ξ)) ?_
    rintro x v ⟨⟨hv_range, hv_orth⟩, hv_perp⟩ ⟨hx_mem, hx_ne⟩
    -- An isotypic `v` outside `M` would lie in `K`, so be orthogonal to itself.
    by_contra hM
    have hvK : v ∈ K := ⟨⟨hv_range, hv_orth⟩, h_kill x v hv_range ⟨hx_mem, hx_ne⟩ hM⟩
    exact inner_self_ne_zero.2 (ne_zero_of_map hx_ne) (hv_perp v hvK)
  have h_mem_U : typeProjection O c (y - Z.starProjection y) ∈ U :=
    ⟨mem_range_self _ _,
      isSymmetric_typeProjection.orthogonalComplement_mem_invtSubmodule hZ_type (by simp)⟩
  refine h_inf_le ⟨h_mem_U, ?_⟩
  rintro u ⟨⟨hu_range, hu_orth⟩, hu_ker⟩
  -- `typeProjection O c` is symmetric and fixes `u`; both `y` and its projection to `Z` are
  -- orthogonal to the false lifts at `w`, among which is `u`.
  have h_test : y - Z.starProjection y ∈ (O.falseLiftsAt hw hS E Zᗮ)ᗮ :=
    sub_mem (hy w hw hS) (orthogonal_le inf_le_right (by simp))
  have hu_false : u ∈ O.falseLiftsAt hw hS E Zᗮ := ⟨⟨h_le hu_range, hu_ker⟩, hu_orth⟩
  rw [← isSymmetric_typeProjection, typeProjection_eq_self_of_mem_range hu_range, h_test u hu_false]

/-- A lift generator of `Z`: a form in `Z`, in the range of an apt projection inside the image of
`E`, that lifts a system with a main summand whose twist by `ϑ.invAvatar` has a Selmer group with
divisible coefficients of length at most `sel` (`HasDivisibleSelmerLengthLe`). -/
structure IsLiftGenerator {P : Parameters kBase} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
    (ϑ : D.Twist) {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    (O : DescentPair D.E r n) (E : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV)
    (sel : ENNReal) (y : O.FormV) : Prop where
  /-- The form lies in `Z`. -/
  mem : y ∈ Z
  /-- The form is in the range of `typeProjection O c` for a type `c` in lift setting, inside the
  image of `E`. -/
  exists_type : ∃ c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X],
    y ∈ (typeProjection O c).range ∧ IsLiftSetting O c ϑ ∧
    (typeProjection O c).range ≤ (O.groupAlgAction E).range
  /-- The form lifts a system with a main summand `R` for a pair `V` with
  `O.u1Char = V.u1Char * ϑ.toAutChar`, and the Selmer group with divisible coefficients of the
  twisted main summand has length at most `sel`. -/
  exists_hasLiftHeckePolynomial : ∃ z : FinPlace D.E → ℕ → ℂ, O.HasLiftHeckePolynomial y z ∧
    ∃ (R : GalRep ℓ D.E r) (V : DescentPair D.E r n),
      IsMainSummand V z R ∧ O.u1Char = V.u1Char * ϑ.toAutChar ∧
      ∃ (γ : AbsGal D) (s : intQpBar ℓ), HasDivisibleSelmerLengthLe ϑ.invAvatar R ϑ.Q γ s sel

/-- A lift generator for the bound `sel` on the length of its Selmer group is one for every larger
bound. -/
lemma IsLiftGenerator.mono {P : Parameters kBase} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
    {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    {sel sel' : ENNReal} {y : O.FormV} (hy : IsLiftGenerator ϑ O E Z sel y) (h_le : sel ≤ sel') :
    IsLiftGenerator ϑ O E Z sel' y := by
  obtain ⟨z, hz, R, V, hR, hμ, γ, s, h_sel⟩ := hy.exists_hasLiftHeckePolynomial
  exact ⟨hy.mem, hy.exists_type, z, hz, R, V, hR, hμ, γ, s, h_sel.mono h_le⟩

/-- A lift (`O.HasLiftHeckePolynomial`: a form whose Hecke polynomials are those of the lift of some
eigenvalues `z`) is an eigenvector of every Hecke polynomial operator, so the span of a set of lifts
is stable under these operators. -/
lemma span_mem_invtSubmodule_heckePolyOnForms {P : Parameters kBase} {D : Data P} {r n : Type}
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {S : Set O.FormV} (hS : ∀ y ∈ S, ∃ z : FinPlace D.E → ℕ → ℂ, O.HasLiftHeckePolynomial y z)
    (w : FinPlace D.E) (hw : star w ≠ w) (hw_off : w ∉ O.places.conjClosure) (ξ : ℂ) :
    span ℂ S ∈ (O.heckePolyOnForms (w := w) hw hw_off ξ).invtSubmodule := by
  refine span_le.2 fun y hy ↦ ?_
  obtain ⟨z, hz⟩ : ∃ z : FinPlace D.E → ℕ → ℂ, O.HasLiftHeckePolynomial y z := hS y hy
  change O.heckePolyOnForms hw hw_off ξ y ∈ span ℂ S
  rw [O.heckePolyOnForms_eq_smul hw hw_off (hz w hw hw_off) ξ]
  exact smul_mem _ _ (subset_span hy)

/-- Let `v` be a lift generator (`IsLiftGenerator`) for the pair of hermitian spaces `O`: a form in
`Z`, in the range of `typeProjection O c'` for some tuple of types `c'` compatible with the twist
`ϑ` (a lift setting) and with this range in the image of `E`, that lifts Hecke eigenvalues of a
rank-`r` main summand whose twisted Selmer group has length at most `sel`. Then for every `c`,
either `typeProjection O c` kills `v`, or `v` lies in its range and is a nonzero form of some system
`x`, a space of forms with given Hecke eigenvalues. -/
lemma IsLiftGenerator.typeProjection_eq_zero_or_mem_range {P : Parameters kBase} {D : Data P} {ℓ : ℕ}
    [ThePrime ℓ] [PadicIso ℓ] {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]
    [DecidableEq n]
    {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    {sel : ENNReal} {v : O.FormV} (hv : IsLiftGenerator ϑ O E Z sel v)
    (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]) :
    typeProjection O c v = 0 ∨
      v ∈ (typeProjection O c).range ∧
      ∃ x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp), IsNonzeroIn v x := by
  classical
  refine or_iff_not_imp_left.2 fun h_ne ↦ ⟨?_, ?_⟩
  · obtain ⟨c', hc', -⟩ := hv.exists_type
    obtain rfl : c = c' := by
      by_contra h_label_ne
      have h_orth : typeProjection O c * typeProjection O c' = 0 := by
        rw [← map_mul, tupleIdem_orthogonal.ortho h_label_ne, map_zero]
      apply h_ne
      rw [← typeProjection_eq_self_of_mem_range hc', ← mul_apply_eq_comp, h_orth, LinearMap.zero_apply]
    exact hc'
  · -- Otherwise the line of `v` has no nonzero isotypic form, so it lies in the kernel.
    by_contra h_none
    obtain ⟨z, hz, -⟩ := hv.exists_hasLiftHeckePolynomial
    have h_lifts : ∀ y ∈ ({v} : Set O.FormV), ∃ z : FinPlace D.E → ℕ → ℂ,
      O.HasLiftHeckePolynomial y z := by
      rintro y rfl
      exact ⟨z, hz⟩
    have h_line : span ℂ {v} ≤ (typeProjection O c).ker := by
      refine le_of_isotypic_mem (span_mem_invtSubmodule_heckePolyOnForms h_lifts) ?_
      rintro x y hy ⟨hy_mem, hy_ne⟩
      obtain ⟨a, rfl⟩ : ∃ a : ℂ, a • v = y := mem_span_singleton.1 hy
      rw [map_smul] at hy_mem hy_ne
      obtain ⟨ha, hv_ne⟩ := smul_ne_zero_iff.1 hy_ne
      exact absurd ⟨x, (smul_mem_iff _ ha).1 hy_mem, hv_ne⟩ h_none
    exact h_ne (h_line (mem_span_singleton_self v))

/-- Let `v` be a lift generator (`IsLiftGenerator`): a form in `Z`, of a type forming a lift setting
for `ϑ` whose forms all lie in the image of `E`, that lifts Hecke eigenvalues with a main summand
whose twist has a Selmer group of length at most `sel`. Let `v` be a nonzero form of the system `x`.
Then `x` lifts an `r`-dimensional Galois representation `R` with the properties of a main summand
for weights `wt` (`IsMainSummandLike`): the trace of the normalised representation of `x` is that of
`R` twisted by `ϑ.invAvatar`, the avatar of `ϑ⁻¹`, plus the first `O.rankDiff` powers of the inverse
cyclotomic character (`HasLiftTrace`). For some Galois element `γ` that acts on a lattice in the
twist by the scalar `y`, the Selmer group with divisible coefficients of the twist, with auxiliary
places `ϑ.Q`, has length at most `sel`. -/
lemma IsLiftGenerator.exists_isMainSummandLike {P : Parameters kBase} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Nonempty n] {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)}
    {Z : Submodule ℂ O.FormV} {sel : ENNReal} {v : O.FormV} (hv : IsLiftGenerator ϑ O E Z sel v)
    {x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)} (hvx : IsNonzeroIn v x) :
    ∃ (wt : (D.E →+* ℂ) → Multiset ℤ) (R : GalRep ℓ D.E r),
      IsMainSummandLike (n := r) D O.rankDiff wt R ∧
      HasLiftTrace ϑ.invAvatar R O.rankDiff (normalisedRep O x.galRep) ∧
      ∃ (γ : AbsGal D) (y : intQpBar ℓ), HasDivisibleSelmerLengthLe ϑ.invAvatar R ϑ.Q γ y sel := by
  obtain ⟨z, hz, R, V, ⟨⟨τ, hR⟩, h_trace⟩, hμ, γ, y, h_sel⟩ := hv.exists_hasLiftHeckePolynomial
  have h_lift : HasLiftTrace ϑ.invAvatar R O.rankDiff (normalisedRep O x.galRep) :=
    h_trace hμ hz (isEigenform hvx.mem hvx.ne_zero) (attached_galRep hvx.mem hvx.ne_zero)
  -- `V.rankDiff` and `O.rankDiff` are both `card n - card r` by definition.
  have hR_O : IsMainSummandLike D O.rankDiff τ R := hR
  exact ⟨τ, R, hR_O, h_lift, γ, y, h_sel⟩

/-- Let `w` be a split place such that neither `w` nor its conjugate lies in `O.places`, the places
of the level of the pair `O`, and let `ξ` be any complex number. The Hecke polynomial operator at
`w`, evaluated at `ξ`, preserves the span of the lift generators (`IsLiftGenerator`): the forms in
`Z`, of a type compatible with the twist `ϑ` (a lift setting) whose forms all lie in the image of
`E`, that lift Hecke eigenvalues of a rank-`r` main summand whose twist has a Selmer group of length
at most `sel`. -/
lemma span_isLiftGenerator_mem_invtSubmodule_heckePolyOnForms {P : Parameters kBase} {D : Data P}
    {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r]
    [Fintype n] [DecidableEq n] {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)}
    {Z : Submodule ℂ O.FormV} {sel : ENNReal} (w : FinPlace D.E) (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) (ξ : ℂ) :
    span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y} ∈
      (O.heckePolyOnForms (w := w) hw hw_off ξ).invtSubmodule := by
  refine span_mem_invtSubmodule_heckePolyOnForms (fun y hy ↦ ?_) w hw hw_off ξ
  obtain ⟨z, hz, -⟩ := IsLiftGenerator.exists_hasLiftHeckePolynomial hy
  exact ⟨z, hz⟩

/-- For every tuple `c` of types, the action `typeProjection O c` on forms of the idempotent of `c`
preserves the span of the lift generators (`IsLiftGenerator`): the forms in `Z`, of a type
compatible with the twist `ϑ` (a lift setting) whose forms all lie in the image of `E`, that lift
Hecke eigenvalues of a rank-`r` main summand whose twist has a Selmer group of length at most
`sel`. -/
lemma span_isLiftGenerator_mem_invtSubmodule_typeProjection {P : Parameters kBase} {D : Data P} {ℓ : ℕ}
    [ThePrime ℓ] [PadicIso ℓ] {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]
    [DecidableEq n] {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)}
    {Z : Submodule ℂ O.FormV} {sel : ENNReal}
    (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]) :
    span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y} ∈ (typeProjection O c).invtSubmodule := by
  refine span_le.2 fun v hv ↦ ?_
  change typeProjection O c v ∈ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y}
  obtain h_zero | ⟨h_range, -⟩ := IsLiftGenerator.typeProjection_eq_zero_or_mem_range hv c
  · rw [h_zero]
    exact zero_mem _
  · rw [typeProjection_eq_self_of_mem_range h_range]
    exact subset_span hv

/-- Consider the span of the lift generators (`IsLiftGenerator`): the forms in `Z`, of a type
compatible with the twist `ϑ` (a lift setting) whose forms all lie in the image of `E`, that lift
Hecke eigenvalues of a rank-`r` main summand whose twist has a Selmer group of length at most
`sel`. It is stable under the Hecke polynomial operators `O.heckePolyOnForms`, at every value `ξ`
and every split place `w` (`star w ≠ w`) such that neither `w` nor its conjugate lies in
`O.places`, the places of the level. It is also stable under `typeProjection O c`, the action on
forms of the idempotent of the tuple of types `c`. -/
lemma span_isLiftGenerator_mem_invtSubmodule {P : Parameters kBase} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    {sel : ENNReal} (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]) :
    (∀ (w : FinPlace D.E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure) (ξ : ℂ),
      span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y} ∈
        (O.heckePolyOnForms (w := w) hw hS ξ).invtSubmodule) ∧
    span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y} ∈ (typeProjection O c).invtSubmodule :=
  ⟨span_isLiftGenerator_mem_invtSubmodule_heckePolyOnForms,
    span_isLiftGenerator_mem_invtSubmodule_typeProjection c⟩

/-- Let the types `c` form a lift setting for the pair `O` and the twist `ϑ`, auxiliary for the bad
places with ramification at most `ram`. Let `Z` be stable under the Hecke polynomials and under
`typeProjection O c`, whose range lies in the image of `E`, and let `y` be orthogonal to the false
lifts: the forms in `Zᗮ` and the image of `E` that a Hecke polynomial at its lift Hecke root kills.
If every nonzero isotypic form in the range of `typeProjection O c` outside `M` belongs to a weak
lift, then `typeProjection O c (y - Z.starProjection y)` lies in `M`. -/
lemma typeProjection_sub_starProjection_mem_of_isOrthogonalToFalseLifts {P : Parameters kBase}
    {D : Data P} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] (ϑ : D.Twist) {ram : ENNReal}
    (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram)
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]} (hc : IsLiftSetting O c ϑ)
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z M : Submodule ℂ O.FormV} {y : O.FormV}
    (hZ_hecke : ∀ (w : FinPlace D.E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure) (ξ : ℂ),
      Z ∈ (O.heckePolyOnForms (w := w) hw hS ξ).invtSubmodule)
    (hZ_type : Z ∈ (typeProjection O c).invtSubmodule)
    (h_le : (typeProjection O c).range ≤ (O.groupAlgAction E).range)
    (hy : O.IsOrthogonalToFalseLifts E Zᗮ y)
    (h_weak : ∀ x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp),
      ∀ v ∈ (typeProjection O c).range,
      IsNonzeroIn v x → v ∉ M → IsWeakLift O x) :
    typeProjection O c (y - Z.starProjection y) ∈ M := by
  -- One Hecke polynomial kills the forms of base level whose systems are weak lifts.
  have : Nonempty n := card_pos_iff.1 O.rank_lt.pos
  obtain ⟨h_aux, -⟩ := hϑ
  obtain ⟨B, h_base⟩ : ∃ B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp)
    D.chosenGroupOrder,
      ∀ v ∈ (typeProjection O c).range, v.toSmoothForm ∈ B.formsOfLevel ![] := by
    obtain ⟨_, B, h_base, -⟩ := exists_baseLevel hc h_aux
    exact ⟨B, h_base⟩
  obtain ⟨w, hw, hS, h_kill⟩ := exists_heckePolyOnForms_eq_zero B
  exact typeProjection_sub_starProjection_mem hZ_hecke hZ_type h_le hy fun x v hv hx hM ↦
    h_kill x v ⟨hx.mem, h_base v hv⟩ hx.ne_zero (h_weak x v hv hx hM)

/-- A form is integral at the place of `ℂ_ℓ` given by `ιℓ` (gauge at most `1` everywhere) if and
only if its algebraic form has `ℓ`-integral coordinates at the points integral above `ℓ`. -/
lemma mem_integralForms_ofIso_iff {P : Parameters kBase} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {y : O.FormV} :
    y ∈ integralForms (PadicPlace.ofIso ιℓ) ↔ y.toSmoothForm ∈ BaseLevel.ellIntegralForms := by
  constructor
  · intro hy g hg
    -- `using!` reads the value `y g` as the value of the algebraic form of `y`
    simpa [PadicPlace.ιₚ_ofIso]
      using! (weylGauge_le_one_iff (ι := PadicPlace.ofIso ιℓ) (y g) hg).1 (hy g)
  · intro hy
    refine weylGauge_le_one_of_integralAbove (ι := PadicPlace.ofIso ιℓ) _ fun g hg ↦ ?_
    simpa [PadicPlace.ιₚ_ofIso] using! hy g hg

/-- Let `v₀` be a lift generator for the bound `sel` on the Selmer length, and a nonzero form
(`IsNonzeroIn`) of the system `x₀`. Every system `x` that contains a nonzero lift generator, with no
bound on the Selmer length, lifts a row `R` (`IsMainSummandLike`) with a twisted lattice
(`HasTwistedLattice`): the trace of the normalised representation of `x` is that of `R` twisted by
`ϑ.invAvatar`, the avatar of `ϑ⁻¹`, plus the powers `e < O.rankDiff` of the inverse cyclotomic
character, some Galois element acts on a lattice in this twist by a scalar, and for `x = x₀` the
Selmer group with divisible coefficients of the twist can be taken of length at most `sel`. -/
lemma IsLiftGenerator.exists_isMainSummandLike_hasTwistedLattice {P : Parameters kBase} {D : Data P}
    {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r]
    [Fintype n] [DecidableEq n] [Nonempty n] {O : DescentPair D.E r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV} {sel : ENNReal} {v₀ v : O.FormV}
    {x₀ x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)}
    (hv₀ : IsLiftGenerator ϑ O E Z sel v₀) (hx₀ : IsNonzeroIn v₀ x₀)
    (hv : IsLiftGenerator ϑ O E Z ⊤ v) (hx : IsNonzeroIn v x) :
    ∃ (wt : (D.E →+* ℂ) → Multiset ℤ) (R : GalRep ℓ D.E r),
      IsMainSummandLike (n := r) D O.rankDiff wt R ∧
      HasLiftTrace ϑ.invAvatar R O.rankDiff (normalisedRep O x.galRep) ∧
      ∃ (γ : AbsGal D) (y : intQpBar ℓ), HasTwistedLattice ϑ.invAvatar R γ y ∧
        (x = x₀ → HasDivisibleSelmerLengthLe ϑ.invAvatar R ϑ.Q γ y sel) := by
  by_cases h_eq : x = x₀
  · subst h_eq
    obtain ⟨τ, R, hR, h_trace, γ, y, h_sel⟩ := hv₀.exists_isMainSummandLike hx₀
    exact ⟨τ, R, hR, h_trace, γ, y, h_sel.hasTwistedLattice, fun _ ↦ h_sel⟩
  · obtain ⟨τ, R, hR, h_trace, γ, y, h_sel⟩ := hv.exists_isMainSummandLike hx
    exact ⟨τ, R, hR, h_trace, γ, y, h_sel.hasTwistedLattice, fun h ↦ absurd h h_eq⟩

/-- At each system `x`, `B.diagOp s' ∘ toSmoothForm ∘ typeProjection O c` multiplies a form of `x`
in the range of `typeProjection O c` by `ιℓ.symm (s' x)`. -/
lemma diagOp_toSmoothForm_typeProjection {P : Parameters kBase} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair D.E r n} {B : BaseLevel (stdSpace D.E n) (O.columnCount,
      O.detExp) D.chosenGroupOrder}
    {J : Type} {L : J → FinPlace D.E}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]}
    (s' : B.Eigensystem L → PadicAlgCl ℓ) (x : B.Eigensystem L) {v : O.FormV}
    (hv : v ∈ (typeProjection O c).range) (hx : IsNonzeroIn v x.val) :
    B.diagOp s' (typeProjection O c v).toSmoothForm = ιℓ.symm (s' x) • v.toSmoothForm := by
  rw [typeProjection_eq_self_of_mem_range hv]
  exact B.diagOp_apply s' x hx.mem

/-- Let `L` be a family of places and `s` a function on `B.Eigensystem L`, the systems that contain
a nonzero form of level `L` over the base data `B`; the operator `B.diagOp s` scales each such
system `x` by `ιℓ.symm (s x)`. Let the forms of type `c`, the range of `typeProjection O c`, have
base level, and let `s` vanish at every system that contains a nonzero lift generator of `Z` for the
twist `ϑ`. Then `B.diagOp s` kills the component `typeProjection O c z` of type `c` of every form
`z` in the span of these lift generators. -/
lemma diagOp_typeProjection_eq_zero_of_mem_span {P : Parameters kBase} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    {sel : ENNReal} {B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp) D.chosenGroupOrder}
    {J : Type} {L : J → FinPlace D.E}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]}
    (h_base : ∀ y ∈ (typeProjection O c).range, y.toSmoothForm ∈ B.formsOfLevel ![])
    {s : B.Eigensystem L → PadicAlgCl ℓ}
    (hs : ∀ x : B.Eigensystem L,
      (∃ v : O.FormV, IsLiftGenerator ϑ O E Z sel v ∧ IsNonzeroIn v x.val) → s x = 0)
    {z : O.FormV} (hz : z ∈ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y}) :
    B.diagOp s (typeProjection O c z).toSmoothForm = 0 := by
  have h_ker : span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y} ≤
      (B.diagOp s ∘ₗ toSmoothForm ∘ₗ typeProjection O c).ker := by
    refine span_le.2 fun v hv ↦ mem_ker.2 ?_
    rcases IsLiftGenerator.typeProjection_eq_zero_or_mem_range hv c with h_zero | ⟨hvc, x, hvx⟩
    · simp [h_zero]
    · let x' : B.Eigensystem L :=
        ⟨x, v.toSmoothForm, ⟨hvx.mem, B.formsOfLevel_base_le L (h_base v hvc)⟩, hvx.ne_zero⟩
      simp [diagOp_toSmoothForm_typeProjection s x' hvc hvx, hs x' ⟨v, hv, hvx⟩]
  exact mem_ker.1 (h_ker hz)

/-- An operator for one lift generator. Let `ϑ` have ramification at most `ram` (`IsAuxTwist`), let
`Z` be spanned by lift generators for the bound `⊤`, and let `v₀ ≠ 0` be one for the finite `sel`.
Then a linear map `G` from the forms `O.FormV` to their algebraic forms has every lift generator as
an eigenvector, with an eigenvalue at `v₀` of `ℓ`-adic valuation at most
`liftValuationBound ℓ O ram sel`, which is `sel + 2 * O.rankDiff * ram + card r * localDefectBound D
ℓ + denominatorErrorAtCost D oddCost ℓ`. Let `y` be integral at `ιℓ` and orthogonal to the false lifts: the forms
in `Zᗮ` and the image of `E` that, at some split place, the Hecke polynomial at `O.liftHeckeRoot`
kills. Then every form whose algebraic form is `G` of the projection of `y` to `Z` is integral at
`ιℓ`. -/
lemma exists_linearMap_eq_smul_mem_integralForms {P : Parameters kBase} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] (ϑ : D.Twist) {ram sel : ENNReal}
    (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram) (h_sel_ne_top : sel ≠ ⊤)
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    (h_span : Z ≤ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z ⊤ y})
    {v₀ : O.FormV} (hv₀ : IsLiftGenerator ϑ O E Z sel v₀) (hv₀_ne : v₀ ≠ 0) {oddCost : ℕ} (hX_odd : OddColumnCostLe D ℓ oddCost) :
    ∃ G : O.FormV →ₗ[ℂ] (stdSpace D.E n).forms (O.columnCount, O.detExp),
      (∀ v : O.FormV, IsLiftGenerator ϑ O E Z ⊤ v → ∃ μ : ℂ, G v = μ • v.toSmoothForm) ∧
      (∀ μ : ℂ, G v₀ = μ • v₀.toSmoothForm →
        ellVal (ℓ := ℓ) (ιℓ μ) ≤ liftValuationBoundAtCost oddCost ℓ O ram sel) ∧
      ∀ y : O.FormV, y ∈ integralForms (PadicPlace.ofIso ιℓ) → O.IsOrthogonalToFalseLifts E Zᗮ y →
        ∀ w : O.FormV, w.toSmoothForm = G (Z.starProjection y) →
          w ∈ integralForms (PadicPlace.ofIso ιℓ) := by
  -- For a type `c` of `v₀`, `G` is `D.chosenGroupOrder ^ 2` times
  -- `B.diagOp s ∘ toSmoothForm ∘ typeProjection O c`, with `s` from
  -- `exists_ellVal_le_and_diagOp_mem_ellIntegralForms`.
  set A : Set O.FormV := {y : O.FormV | IsLiftGenerator ϑ O E Z ⊤ y} with hA
  have hZ : span ℂ A = Z := span_eq_of_le _ (fun y hy ↦ IsLiftGenerator.mem hy) h_span
  let 𝓧 : Set (Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)) :=
    {x | ∃ v ∈ A, IsNonzeroIn v x}
  choose c hv₀c hc h_le using hv₀.exists_type
  have h_system : ∃ x₀ : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp),
    IsNonzeroIn v₀ x₀ := by
    have h_ne : typeProjection O c v₀ ≠ 0 :=
      (typeProjection_eq_self_of_mem_range hv₀c).trans_ne hv₀_ne
    obtain ⟨-, h_system⟩ := (hv₀.typeProjection_eq_zero_or_mem_range c).resolve_left h_ne
    exact h_system
  choose x₀ hx₀ using h_system
  have : Nonempty n := card_pos_iff.1 O.rank_lt.pos
  choose _ B h_base h_int h_col h_quad using exists_baseLevel hc hϑ.1
  have hx₀_mem : x₀ ∈ 𝓧 := ⟨v₀, hv₀.mono le_top, hx₀⟩
  have hx₀_base : x₀ ∈ B.Eigensystem ![] :=
    ⟨v₀.toSmoothForm, ⟨hx₀.mem, h_base v₀ hv₀c⟩, hx₀.ne_zero⟩
  choose J _ L s h_val h_op using exists_ellVal_le_and_diagOp_mem_ellIntegralForms hc hϑ (𝓧 := 𝓧)
    (x₀ := x₀)
    (fun x ⟨v, hv, hvx⟩ ↦ hv₀.exists_isMainSummandLike_hasTwistedLattice hx₀ hv hvx)
    h_sel_ne_top B h_col h_quad hx₀_mem hx₀_base hX_odd
  -- `G s'` multiplies a form of type `c` at the system `x` by `s'` at `sys x`.
  let sys {x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)} {v : O.FormV}
      (hv : v ∈ (typeProjection O c).range) (hx : IsNonzeroIn v x) : B.Eigensystem L :=
    ⟨x, v.toSmoothForm, ⟨hx.mem, B.formsOfLevel_base_le L (h_base v hv)⟩, hx.ne_zero⟩
  let G (s' : B.Eigensystem L → PadicAlgCl ℓ) :
      O.FormV →ₗ[ℂ] (stdSpace D.E n).forms (O.columnCount, O.detExp) :=
    B.diagOp s' ∘ₗ toSmoothForm ∘ₗ typeProjection O c
  obtain ⟨hT, hZc⟩ :=
    span_isLiftGenerator_mem_invtSubmodule (ϑ := ϑ) (E := E) (Z := Z) (sel := ⊤) c
  rw [← hA, hZ] at hT hZc
  refine ⟨(D.chosenGroupOrder : ℂ) ^ 2 • G s, fun v hv ↦ ?_, fun μ hμ ↦ ?_,
    fun y hy_int hy w hw_eq ↦ ?_⟩
  · rcases hv.typeProjection_eq_zero_or_mem_range c with h_zero | ⟨hvc, x, hvx⟩
    · exact ⟨0, by simp [G, h_zero]⟩
    · exact ⟨(D.chosenGroupOrder : ℂ) ^ 2 * ιℓ.symm (s (sys hvc hvx)),
        by simp [G, diagOp_toSmoothForm_typeProjection s (sys hvc hvx) hvc hvx, smul_smul]⟩
  · -- the eigenvalue at `v₀` is `D.chosenGroupOrder ^ 2` times the value of `s` at `x₀`
    have h_eq : μ = (D.chosenGroupOrder : ℂ) ^ 2 * ιℓ.symm (s (sys hv₀c hx₀)) := by
      refine smul_left_injective ℂ hx₀.ne_zero (hμ.symm.trans ?_)
      simp [G, diagOp_toSmoothForm_typeProjection s (sys hv₀c hx₀) hv₀c hx₀, smul_smul]
    rw [h_eq, map_mul, map_pow, map_natCast, RingEquiv.apply_symm_apply]
    exact h_val (sys hv₀c hx₀) rfl
  -- The component of type `c` of the projection of `y` is supported on `𝓧`.
  have h_supp (s' : B.Eigensystem L → PadicAlgCl ℓ)
      (hs' : ∀ x : B.Eigensystem L, x.val ∈ 𝓧 → s' x = 0) : G s' (Z.starProjection y) = 0 :=
    diagOp_typeProjection_eq_zero_of_mem_span h_base hs' (h_span (Z.starProjection_apply_mem y))
  -- It agrees with the component of type `c` of `y` at the weak lifts.
  have h_agree (s' : B.Eigensystem L → PadicAlgCl ℓ)
      (hs' : ∀ x : B.Eigensystem L, x.val ∈ B.Eigensystem ![] → ¬IsWeakLift O x.val → s' x = 0) :
      G s' y = G s' (Z.starProjection y) := by
    refine (LinearMap.sub_mem_ker_iff (f := G s')).1
      (typeProjection_sub_starProjection_mem_of_isOrthogonalToFalseLifts ϑ hϑ hc
      (M := (B.diagOp s' ∘ₗ toSmoothForm).ker) hT hZc h_le hy fun x v hv hx h_notMem ↦ ?_)
    by_contra h_notWeak
    have h_zero : s' (sys hv hx) = 0 :=
      hs' (sys hv hx) ⟨v.toSmoothForm, ⟨hx.mem, h_base v hv⟩, hx.ne_zero⟩ h_notWeak
    exact h_notMem (by simp [B.diagOp_apply s' (sys hv hx) hx.mem, h_zero])
  have h_ell : D.chosenGroupOrder • D.chosenGroupOrder • G s (Z.starProjection y) ∈
      BaseLevel.ellIntegralForms :=
    h_op _ (h_base _ ⟨y, rfl⟩) (h_int y (mem_integralForms_ofIso_iff.1 hy_int)) _
      (h_base _ ⟨Z.starProjection y, rfl⟩) h_supp h_agree
  rw [mem_integralForms_ofIso_iff, hw_eq]
  simpa [sq, mul_smul, Nat.cast_smul_eq_nsmul ℂ] using h_ell

/-- The operator `Λ` on `Z` preserves every eigenspace in `Z` of every Hecke polynomial at a split
place off the places of `O` and their conjugates. -/
def PreservesHeckeEigenspaces {P : Parameters kBase} {D : Data P} {r n : Type} [Fintype r]
    [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n} {Z : Submodule ℂ O.FormV}
    (Λ : Module.End ℂ Z) : Prop :=
  ∀ (w : FinPlace D.E) (hw : star w ≠ w) (hw_off : w ∉ O.places.conjClosure) (ξ a : ℂ) (z : Z),
    O.heckePolyOnForms hw hw_off ξ z = a • (z : O.FormV) →
      O.heckePolyOnForms hw hw_off ξ (Λ z) = a • (Λ z : O.FormV)

/-- An operator on `Z` that is diagonal in a basis of lifts (`O.HasLiftHeckePolynomial`: Hecke
eigenforms that lift some system `z`) preserves the eigenspaces of the Hecke polynomials. -/
lemma preservesHeckeEigenspaces_toLin_diagonal {P : Parameters kBase} {D : Data P} {r n : Type}
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {Z : Submodule ℂ O.FormV} {m : ℕ} (b : Basis (Fin m) ℂ Z)
    (hb : ∀ k : Fin m, ∃ z : FinPlace D.E → ℕ → ℂ, O.HasLiftHeckePolynomial (b k : O.FormV) z)
      (μ : Fin m → ℂ) :
    PreservesHeckeEigenspaces (Matrix.toLin b b (Matrix.diagonal μ)) := by
  intro w hw hw_off ξ a z hz
  -- On `Z` the Hecke polynomial is diagonal in `b` as well, and diagonal operators commute.
  have h_eig (k : Fin m) : ∃ e : ℂ, O.heckePolyOnForms hw hw_off ξ (b k) = e • (b k : O.FormV) := by
    obtain ⟨z_k, hz_k⟩ := hb k
    exact ⟨_, O.heckePolyOnForms_eq_smul hw hw_off (hz_k w hw hw_off) ξ⟩
  choose e he using h_eig
  let T : Module.End ℂ Z := Matrix.toLin b b (Matrix.diagonal e)
  have h_lin : O.heckePolyOnForms hw hw_off ξ ∘ₗ Z.subtype = Z.subtype ∘ₗ T :=
    b.ext fun k ↦ by simp [T, Matrix.diagonal, he]
  have hT (z' : Z) : O.heckePolyOnForms hw hw_off ξ z' = T z' := LinearMap.congr_fun h_lin z'
  have h_comm :
      T * Matrix.toLin b b (Matrix.diagonal μ) = Matrix.toLin b b (Matrix.diagonal μ) * T :=
    b.ext fun k ↦ by simp [T, Matrix.diagonal, smul_smul, mul_comm]
  have hTz : T z = a • z := Subtype.ext ((hT z).symm.trans hz)
  rw [hT, ← mul_apply_eq_comp, h_comm, mul_apply_eq_comp, hTz, map_smul, Submodule.coe_smul]

/-- Bound for denominators. Let the twist `ϑ` have ramification at most `ram` (`IsAuxTwist`), let
`sel` be finite, and let `Z` be spanned by lift generators: forms in `Z`, of a type compatible with
`ϑ` (a lift setting) inside the image of the group-algebra element `E`, that lift Hecke eigenvalues
with main summands whose twisted Selmer groups with divisible coefficients have length at most
`sel`. Then an operator `Λ` on `Z` preserves the eigenspaces of the Hecke polynomials at the split
places off `O.places.conjClosure`, has eigenvalues of valuation at most
`liftValuationBound ℓ O ram sel`, which is `sel + 2 * O.rankDiff * ram + card r * localDefectBound D
ℓ + denominatorErrorAtCost D oddCost ℓ`, and takes to forms integral at `ιℓ` the projections to `Z` of forms
integral at `ιℓ` and orthogonal to the false lifts, which are the forms in `Zᗮ` and the image of `E`
that, at some split place, the Hecke polynomial at `O.liftHeckeRoot`, the value expected of a lift,
kills. Here `ιℓ` is the fixed isomorphism from `ℂ` to the algebraic closure of `ℚ_ℓ`. -/
theorem exists_operator_ellVal_le_liftValuationBound {P : Parameters kBase} {D : Data P} {ℓ : ℕ}
    [ThePrime ℓ] [PadicIso ℓ] (ϑ : D.Twist) {ram sel : ENNReal}
    (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram) (h_sel_ne_top : sel ≠ ⊤)
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    (h_span : Z ≤ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y}) {oddCost : ℕ} (hX_odd : OddColumnCostLe D ℓ oddCost) :
    ∃ Λ : Module.End ℂ Z,
      PreservesHeckeEigenspaces Λ ∧
      (∀ μ : ℂ, Λ.HasEigenvalue μ → ellVal (ℓ := ℓ) (ιℓ μ) ≤ liftValuationBoundAtCost oddCost ℓ O ram sel) ∧
      ∀ y : O.FormV, y ∈ integralForms (PadicPlace.ofIso ιℓ) → O.IsOrthogonalToFalseLifts E Zᗮ y →
        (Λ (Z.orthogonalProjectionOnto y) : O.FormV) ∈ integralForms (PadicPlace.ofIso ιℓ) := by
  -- Choose a basis `b` of `Z` among the lift generators. The operators of
  -- `exists_linearMap_eq_smul_mem_integralForms` for the basis vectors, moved to `Z`, are diagonal
  -- in `b`, and one integral combination of them serves all basis vectors at once
  -- (`exists_diagonal_mem_norm_ge`).
  set A : Set O.FormV := {y : O.FormV | IsLiftGenerator ϑ O E Z sel y}
  let ι : Type := Fin (finrank ℂ (span ℂ A))
  obtain ⟨ω, hωA, hω_span, h_indep⟩ : ∃ ω : ι → O.FormV, (∀ k : ι, ω k ∈ A) ∧
      span ℂ (Set.range ω) = span ℂ A ∧ LinearIndependent ℂ ω :=
    exists_fun_fin_finrank_span_eq ℂ A
  have h_eq : span ℂ (Set.range ω) = Z :=
    hω_span.trans (span_eq_of_le _ (fun y hy ↦ IsLiftGenerator.mem hy) h_span)
  let b : Basis ι ℂ Z := (Basis.span h_indep).map (LinearEquiv.ofEq _ _ h_eq)
  have hb (k : ι) : (b k : O.FormV) = ω k := by simp [b, Basis.span_apply]
  have h_span_top : Z ≤ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z ⊤ y} :=
    h_span.trans (span_mono fun y hy ↦ IsLiftGenerator.mono hy le_top)
  choose G hG_eig hG_bound hG_int using fun k : ι ↦
    exists_linearMap_eq_smul_mem_integralForms ϑ hϑ h_sel_ne_top h_span_top (hωA k)
      (h_indep.ne_zero k) hX_odd
  have h_eigenvalue (k p : ι) : ∃ μ : ℂ, G k (ω p) = μ • (ω p).toSmoothForm :=
    hG_eig k (ω p) (IsLiftGenerator.mono (hωA p) le_top)
  choose eig h_eig using h_eigenvalue
  let Good : Set (Module.End ℂ Z) := {Λ | ∀ y : O.FormV,
    y ∈ integralForms (PadicPlace.ofIso ιℓ) → O.IsOrthogonalToFalseLifts E Zᗮ y →
      (Λ (Z.orthogonalProjectionOnto y) : O.FormV) ∈ integralForms (PadicPlace.ofIso ιℓ)}
  have h_good (k : ι) : Matrix.toLin b b (Matrix.diagonal (eig k)) ∈ Good := by
    intro y hy_int hy
    -- both sides are linear in the vector of `Z` and agree on the basis `b`
    have h_lin : (toSmoothForm : O.FormV →ₗ[ℂ] (stdSpace D.E n).forms (O.columnCount, O.detExp)) ∘ₗ
        Z.subtype ∘ₗ Matrix.toLin b b (Matrix.diagonal (eig k)) = G k ∘ₗ Z.subtype :=
      b.ext fun p ↦ by simp [Matrix.diagonal, hb, h_eig]
    exact hG_int k y hy_int hy _ (LinearMap.congr_fun h_lin (Z.orthogonalProjectionOnto y))
  have h_comb (G' : ι → Module.End ℂ Z) (d : ι → PadicAlgCl ℓ) (hG' : ∀ p : ι, G' p ∈ Good)
      (hd : ∀ p : ι, ‖d p‖ ≤ 1) : ∑ p : ι, ιℓ.symm (d p) • G' p ∈ Good := by
    intro y hy_int hy
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul]
    have h_nnnorm (p : ι) : ‖d p‖₊ ≤ 1 := hd p
    exact sum_mem fun p _ ↦
      (integralForms _).smul_mem ⟨ιℓ.symm (d p), by simpa [PadicPlace.ιₚ_ofIso] using h_nnnorm p⟩
        (hG' p y hy_int hy)
  obtain ⟨μ, hμ_good, hμ_ge⟩ : ∃ μ : ι → ℂ, Matrix.toLin b b (Matrix.diagonal μ) ∈ Good ∧
      ∀ k : ι, ‖ιℓ (eig k k)‖ ≤ ‖ιℓ (μ k)‖ :=
    exists_diagonal_mem_norm_ge b h_comb eig h_good
  refine ⟨Matrix.toLin b b (Matrix.diagonal μ), ?_, fun ν hν ↦ ?_, hμ_good⟩
  · refine preservesHeckeEigenspaces_toLin_diagonal b (fun k ↦ ?_) μ
    obtain ⟨z, hz, -⟩ := IsLiftGenerator.exists_hasLiftHeckePolynomial (hωA k)
    exact ⟨z, by rwa [hb]⟩
  · obtain ⟨k, rfl⟩ : ∃ k : ι, μ k = ν := (hasEigenvalue_toLin_diagonal_iff μ b).1 hν
    calc ellVal (ιℓ (μ k)) ≤ ellVal (ιℓ (eig k k)) := ellVal_le_ellVal (hμ_ge k)
      _ ≤ liftValuationBoundAtCost oddCost ℓ O ram sel := hG_bound k (eig k k) (h_eig k k)

/-- If `N * ιℓ μ` has `ℓ`-adic valuation at most `B` for every eigenvalue `μ` of `Λ`, then the
determinant of `N • Λ` has `ℓ`-adic norm at least `exp (-(finrank ℂ Z * (B * log ℓ)))`. -/
lemma exp_le_norm_det_smul_of_ellVal_le {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {Z : Type}
    [AddCommGroup Z] [Module ℂ Z] [Module.Finite ℂ Z] (N : ℕ) (Λ : Module.End ℂ Z) (B : NNReal)
    (h_eig : ∀ μ : ℂ, Λ.HasEigenvalue μ → ellVal ((N : PadicAlgCl ℓ) * ιℓ μ) ≤ B) :
    exp (-(finrank ℂ Z * (B * log ℓ))) ≤ ‖ιℓ (LinearMap.det ((N : ℂ) • Λ))‖ := by
  -- The determinant is the product of the eigenvalues, each of norm at least `ε = ℓ ^ (-B)`.
  let ε : NNReal := ⟨exp (-(B * log ℓ)), (exp_pos _).le⟩
  have h_rpow : exp (-(B * log ℓ)) = (ℓ : ℝ) ^ (-(B : ℝ)) := by
    simp [rpow_def_of_pos, NeZero.pos, mul_comm]
  have h_eig' (μ : ℂ) (hμ : Λ.HasEigenvalue μ) : ε ≤ ‖(N : PadicAlgCl ℓ) * ιℓ μ‖₊ := by
    change exp (-(B * log ℓ)) ≤ ‖(N : PadicAlgCl ℓ) * ιℓ μ‖
    rw [h_rpow]
    exact ellVal_le_iff.1 (h_eig μ hμ)
  have h_pow : exp (-(finrank ℂ Z * (B * log ℓ))) = exp (-(B * log ℓ)) ^ finrank ℂ Z := by
    rw [← exp_nat_mul, mul_neg]
  rw [h_pow, LinearMap.det_smul, map_mul, map_pow, map_natCast]
  exact_mod_cast pow_finrank_le_nnnorm_det Λ _ h_eig'

/-- The operator form of the bound for denominators with the clearing bound. Let the twist `ϑ` have
ramification at most `twistError ℓ D`, the small number `(4 f + 3) r v_ℓ(N) + 2 ^ (-ℓ)` with
`N = D.chosenGroupOrder`, with respect to the places above `ℓ` and the level (`badPlaces D ℓ`), and
let `Z` be spanned by lift generators (`IsLiftGenerator`): forms in `Z` of suitable type that lift
Hecke eigenvalues with main summands whose twisted Selmer groups have length at most
`twistError ℓ D`. Then some operator `Λ` on `Z` has a determinant of `ℓ`-adic norm at least
`exp (-(finrank ℂ Z * (card r * (β * log ℓ))))`, where `β = clearingBoundAtCost D oddCost ℓ` adds the local
losses, error terms and `v_ℓ(N)`. It takes the projection to `Z` of every form `y'` integral at `ιℓ`
and orthogonal to the false lifts to a form integral at `ιℓ`, whose pairings with the forms integral
at all places above `ℓ` are integral. -/
theorem exists_operator_det_clearingBound {P : Parameters kBase} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] (ϑ : D.Twist) (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar (twistError ℓ D))
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    (h_span : Z ≤ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z (twistError ℓ D) y})
    {oddCost : ℕ} (hX_odd : OddColumnCostLe D ℓ oddCost) :
    ∃ Λ : Module.End ℂ Z,
      exp (-(finrank ℂ Z * (card r * (clearingBoundAtCost D oddCost ℓ * log ℓ)))) ≤ ‖ιℓ (LinearMap.det Λ)‖ ∧
      (∀ y' : O.FormV, y' ∈ integralForms (PadicPlace.ofIso ιℓ) → O.IsOrthogonalToFalseLifts E Zᗮ y'
        →
        (Λ (Z.orthogonalProjectionOnto y') : O.FormV) ∈ integralForms (PadicPlace.ofIso ιℓ)) ∧
      ∀ y y' : O.FormV, (∀ j : PadicPlace ℓ, y ∈ integralForms j) →
        y' ∈ integralForms (PadicPlace.ofIso ιℓ) → O.IsOrthogonalToFalseLifts E Zᗮ y' →
        ‖ιℓ (inner ℂ y (Λ (Z.orthogonalProjectionOnto y') : O.FormV))‖ ≤ 1 := by
  -- If no generator is nonzero, then `Z = ⊥` and the identity serves. Otherwise some generator
  -- exists; its lift-setting type bounds the rank and the automorphism groups, and
  -- `D.chosenGroupOrder • Λ` serves, with `Λ` of `exists_operator_ellVal_le_liftValuationBound`.
  set A : Set O.FormV := {y : O.FormV | IsLiftGenerator ϑ O E Z (twistError ℓ D) y}
  by_cases! h_gen : ∀ v ∈ A, v = 0
  · have h_bot : Z ≤ ⊥ := h_span.trans (span_eq_bot.2 h_gen).le
    have h_rank : finrank ℂ Z = 0 := Submodule.finrank_eq_zero.2 (eq_bot_iff.2 h_bot)
    have h_zero (z : Z) : (z : O.FormV) = 0 := (mem_bot ℂ).1 (h_bot z.prop)
    refine ⟨1, by simp [h_rank], fun y' _ _ ↦ ?_, fun y y' _ _ _ ↦ ?_⟩
    · rw [h_zero]
      exact zero_mem _
    · rw [h_zero, inner_zero_right, map_zero, norm_zero]
      exact zero_le_one
  obtain ⟨v, hv, -⟩ := h_gen
  obtain ⟨c, -, hc, -⟩ := IsLiftGenerator.exists_type hv
  have h_rank_pos : 1 ≤ card r := hc.odd.1.pos
  obtain ⟨h_r_le, h_rankDiff_le⟩ := hc.rank_le
  have h_budget : liftValuationBoundAtCost oddCost ℓ O (twistError ℓ D) (twistError ℓ D) +
      padicValNat ℓ D.chosenGroupOrder ≤ card r * clearingBoundAtCost D oddCost ℓ :=
    add_denominatorError_le_mul_clearingBound ⟨h_rank_pos, h_r_le⟩ h_rankDiff_le le_rfl le_rfl
  obtain ⟨Λ, -, h_eig, h_int⟩ :=
    exists_operator_ellVal_le_liftValuationBound ϑ hϑ ENNReal.coe_ne_top h_span hX_odd
  refine ⟨(D.chosenGroupOrder : ℂ) • Λ, ?_, fun y' hy' hy'_test ↦ ?_, fun y y' hy hy' hy'_test ↦ ?_⟩
  · -- the determinant is the product of the eigenvalues, each of valuation at most
    -- `card r * clearingBoundAtCost D oddCost ℓ`
    have h_val (μ : ℂ) (hμ : Λ.HasEigenvalue μ) :
        ellVal ((D.chosenGroupOrder : PadicAlgCl ℓ) * ιℓ μ) ≤ card r * clearingBoundAtCost D oddCost ℓ := by
      grw [ellVal_mul_le, ellVal_natCast (NeZero.ne _), h_eig μ hμ, add_comm]
      exact h_budget
    calc exp (-(finrank ℂ Z * (card r * (clearingBoundAtCost D oddCost ℓ * log ℓ))))
        = exp (-(finrank ℂ Z * (((card r * clearingBoundAtCost D oddCost ℓ : NNReal) : ℝ) * log ℓ))) := by
          push_cast
          ring_nf
      _ ≤ ‖ιℓ (LinearMap.det ((D.chosenGroupOrder : ℂ) • Λ))‖ :=
          exp_le_norm_det_smul_of_ellVal_le _ Λ _ h_val
  · -- an integer multiple of an integral form is integral
    rw [LinearMap.smul_apply, Submodule.coe_smul, Nat.cast_smul_eq_nsmul ℂ]
    exact nsmul_mem (h_int y' hy' hy'_test) _
  · -- with the factor `D.chosenGroupOrder` the pairing is integral
    have h_pair : ‖(PadicPlace.ofIso ιℓ).ιₚ
        (D.chosenGroupOrder • inner ℂ y (Λ (Z.orthogonalProjectionOnto y') : O.FormV))‖ ≤ 1 :=
      y.norm_nsmul_inner_le_one _ (PadicPlace.ofIso ιℓ)
        (D.card_classAut_dvd_chosenGroupOrder hc.card_le levelOf_le_stdLevel) (hy _)
        (h_int y' hy' hy'_test)
    rw [LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right_eq_smul,
      Nat.cast_smul_eq_nsmul ℂ]
    simpa [PadicPlace.ιₚ_ofIso, ← PadicComplex.norm_extends ℓ D.chosenGroupOrder] using h_pair

theorem denominatorLe_clearingBound {P : Parameters kBase} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    (ι : PadicIso ℓ) (ϑ : D.Twist)
    (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar (twistError ℓ D))
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    (h_span : Z ≤ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z (twistError ℓ D) y})
    {oddCost : ℕ} (hX_odd : OddColumnCostLe D ℓ oddCost) :
    DenominatorLe ι.ιℓ O E Z (clearingBoundAtCost D oddCost ℓ * log ℓ) := by
  obtain ⟨Λ, h_det, h_int, h_pair⟩ := exists_operator_det_clearingBound ϑ hϑ h_span hX_odd
  refine ⟨Λ, h_det, fun y hy hy_test ↦ ⟨?_, fun y' hy' ↦ ?_⟩⟩
  · exact h_int y hy hy_test
  · exact h_pair y' y hy' hy hy_test

/-- **`S_R ∣ D.chosenGroupOrder` on `Data P` (`erh-5` Page 1 §2):**
for every `R ≤ D.r * D.t` and every prime `ℓ`,
`ERH.stabilizerExp (P.q₁ D.towerExp * P.d) R ℓ ≤ padicValNat ℓ D.chosenGroupOrder`. -/
theorem stabilizerExp_le_padicValNat_chosenGroupOrder {P : Parameters kBase} (D : Data P)
    {R : ℕ} (hR : R ≤ D.r * D.t) (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    ERH.stabilizerExp (P.q₁ D.towerExp * P.d) R ℓ ≤ padicValNat ℓ D.chosenGroupOrder := by
  set q : ℕ := P.q₁ D.towerExp * P.d
  have h4 : 4 ∣ q := (((by norm_num : 4 ∣ 18480).trans P.dvd_18480).mul_right _).mul_right _
  let w : D.ChosenPlace 0 := D.chosenEquiv 0 Classical.ofNonempty
  have h_above : ↑(D.levelPrime 0) ∈ w.val.asIdeal := w.2.2
  have hp0 : (D.levelPrime 0).Prime := D.levelPrime_prime 0
  have : Fact (D.levelPrime 0).Prime := ⟨hp0⟩
  have h_mod : D.levelPrime 0 ≡ 1 [MOD q] :=
    (D.levelPrime_modEq_one_q₂_sq 0).of_dvd
      (P.q₁_mul_d_dvd_q₂.trans (dvd_pow_self _ two_ne_zero))
  have h_gl : ERH.stabilizerExp q R ℓ ≤
      padicValNat ℓ (Nat.card (GL (Fin R) (ZMod (D.levelPrime 0)))) :=
    ERH.stabilizerExp_le_padicValNat_card_GL h4 h_mod
  have h_card_eq : Nat.card (GL (Fin R) (ZMod (D.levelPrime 0))) =
      Nat.card (GL (Fin R) (ResField w.1)) := by
    let : Fintype (ResField w.1) := Fintype.ofFinite _
    rw [ERH.card_GL_fin_eq_pow_mul_prod, ERH.card_GL_fin_eq_pow_mul_prod, ZMod.card,
      Fintype.card_eq_nat_card, card_ResField, D.q_eq_levelPrime h_above]
  have h_dvd : Nat.card (GL (Fin R) (ResField w.1)) ∣ D.chosenGroupOrder :=
    calc Nat.card (GL (Fin R) (ResField w.1))
        ∣ Nat.card (∀ x, GL (Fin R) (ResField (D.chosenPlace x))) := by
          grw [Nat.card_pi, ← Finset.dvd_prod_of_mem _ (Finset.mem_univ ⟨0, w⟩), Data.chosenPlace]
      _ ∣ D.chosenGroupOrder := D.card_GL_dvd_chosenGroupOrder (by simpa using hR)
  have h_le : padicValNat ℓ (Nat.card (GL (Fin R) (ZMod (D.levelPrime 0)))) ≤
      padicValNat ℓ D.chosenGroupOrder := by
    rw [h_card_eq, Nat.padicValNat_def, Nat.padicValNat_def,
      ← (Nat.card (GL (Fin R) (ResField w.1))).factorization_def hℓ.out,
      ← D.chosenGroupOrder.factorization_def hℓ.out]
    exact (Nat.factorization_le_iff_dvd Nat.card_pos.ne' (NeZero.ne _)).2 h_dvd ℓ
  exact h_gl.trans h_le

/-- **Minkowski's finite linear group order theorem over an arbitrary number field `E`
(`erh-5` `target5-intrinsic-denominator-erh-5.md` §2: `|Γ| ∣ S_R`).**
For any embedded number field `E`, any modulus `q`, any prime `ℓ`, any Galois element
`γ : Gal(Ω / E)` satisfying `(cyclotomicChar Ω ℓ γ ^ a).val - 1 ∣ ℓ ^ ERH.cyclotomicTermExp q a ℓ`
for all `a > 0`, and any finite subgroup `Γ ≤ GL (Fin R) E`,
`padicValNat ℓ (Nat.card Γ) ≤ ERH.stabilizerExp q R ℓ`. -/
theorem padicValNat_card_le_stabilizerExp_of_subgroup_GL {E : Type} [Field E]
    [EmbeddedNumberField E] {q R ℓ : ℕ} [hℓ : ThePrime ℓ]
    {γ : Gal(Ω / E)}
    (hγ : ∀ a : ℕ, 0 < a →
      (cyclotomicChar Ω ℓ γ ^ a).val - 1 ∣ (ℓ : ℤ_[ℓ]) ^ ERH.cyclotomicTermExp q a ℓ)
    (Γ : Subgroup (GL (Fin R) E)) [Finite Γ] :
    padicValNat ℓ (Nat.card Γ) ≤ ERH.stabilizerExp q R ℓ := by
  classical
  let : Fintype Γ := Fintype.ofFinite Γ
  -- Step 1: Take a Sylow `ℓ`-subgroup `H ≤ Γ` of order `ℓ ^ padicValNat ℓ (Nat.card Γ)`.
  have h_pow_dvd : ℓ ^ padicValNat ℓ (Nat.card Γ) ∣ Nat.card Γ := by
    rw [Nat.padicValNat_def, ← (Nat.card Γ).factorization_def hℓ.out]
    exact Nat.ordProj_dvd _ ℓ
  obtain ⟨H, hH_card_nat⟩ := Sylow.exists_subgroup_card_pow_prime ℓ h_pow_dvd
  have hH_card : Fintype.card H = ℓ ^ padicValNat ℓ (Fintype.card Γ) := by
    simpa [Nat.card_eq_fintype_card] using hH_card_nat
  -- Step 2: Pick `b > max_{1 ≤ a ≤ R} cyclotomicTermExp q a ℓ` and use Chebotarev (`mostFrobeniiAt`)
  -- to find a place `w ∤ ℓ` where every matrix in `H` is `LocInt w`-integral and
  -- `w.q ≡ cyclotomicCharMod Ω (ℓ ^ b) γ`.
  set b : ℕ := ERH.cyclotomicDenomExp q (R + 1) ℓ + 1
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b hℓ.out.ne_zero⟩
  have h_int_cof : ∀ᶠ w : FinPlace E in cofinite,
      ∀ (g : H) (i j : Fin R),
        (algebraMap E (𝔸f E) (g.1.1.val i j)).val w ∈ LocInt w ∧
        (algebraMap E (𝔸f E) (g.1.1⁻¹.val i j)).val w ∈ LocInt w := by
    rw [Filter.eventually_all]
    intro g
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    exact ((algebraMap E (𝔸f E) (g.1.1.val i j)).2).and
      ((algebraMap E (𝔸f E) (g.1.1⁻¹.val i j)).2)
  have h_off_ℓ : ∀ᶠ y : FrobeniusDatum E in mostFrobeniiAt E γ⁻¹,
      y.place ∉ placesDividing E ℓ :=
    Filter.mem_inf_of_left
      (eventually_mostFrobenii (placesDividing E ℓ).toFinite.compl_mem_cofinite fun _ h ↦ h)
  have h_int_ev : ∀ᶠ y : FrobeniusDatum E in mostFrobeniiAt E γ⁻¹,
      ∀ (g : H) (i j : Fin R),
        (algebraMap E (𝔸f E) (g.1.1.val i j)).val y.place ∈ LocInt y.place ∧
        (algebraMap E (𝔸f E) (g.1.1⁻¹.val i j)).val y.place ∈ LocInt y.place :=
    Filter.mem_inf_of_left (eventually_mostFrobenii h_int_cof fun _ h ↦ h)
  have h_cyc_ev : ∀ᶠ y : FrobeniusDatum E in mostFrobeniiAt E γ⁻¹,
      cyclotomicCharMod Ω (ℓ ^ b) y.frob⁻¹ = cyclotomicCharMod Ω (ℓ ^ b) γ := by
    let K : Subgroup Gal(Ω / E) := (cyclotomicCharMod (Γ := Gal(Ω / E)) Ω (ℓ ^ b)).ker
    have hK_open : IsOpen (K : Set Gal(Ω / E)) :=
      (isOpen_ker_cyclotomicCharMod (Γ := Gal(Ω / E)) (N := ℓ ^ b)).out
    let U : Set Gal(Ω / E) := (fun g : Gal(Ω / E) ↦ γ * g) ⁻¹' (K : Set Gal(Ω / E))
    have hU_open : IsOpen U := hK_open.preimage (continuous_const.mul continuous_id)
    have hU_mem : γ⁻¹ ∈ U := by
      change γ * γ⁻¹ ∈ K
      simp [K]
    have h_ev_U : ∀ᶠ y : FrobeniusDatum E in mostFrobeniiAt E γ⁻¹, y.frob ∈ U :=
      Filter.mem_inf_of_right (Filter.preimage_mem_comap (hU_open.mem_nhds hU_mem))
    refine h_ev_U.mono fun y hy ↦ ?_
    have h_mul : cyclotomicCharMod Ω (ℓ ^ b) (γ * y.frob) = 1 := hy
    rw [map_mul] at h_mul
    rw [map_inv, eq_inv_of_mul_eq_one_right h_mul, inv_inv]
  obtain ⟨y, hy_off, hy_int, hy_cyc⟩ := (h_off_ℓ.and (h_int_ev.and h_cyc_ev)).exists
  -- Step 3: Build the reduction homomorphism `red : H →* GL (Fin R) (ResField y.place)`.
  let w : FinPlace E := y.place
  let : Fintype (ResField w) := Fintype.ofFinite _
  let emb : E →+* LocField w := (evalAt w).comp (algebraMap E (𝔸f E))
  let subLoc : LocInt w →+* LocField w := (LocInt w).subtype
  let toRes : LocInt w →+* ResField w := IsLocalRing.residue (LocInt w)
  let mkMat (g : H) : Matrix (Fin R) (Fin R) (LocInt w) :=
    Matrix.of fun i j ↦ ⟨emb (g.1.1.val i j), (hy_int g i j).1⟩
  let mkInvMat (g : H) : Matrix (Fin R) (Fin R) (LocInt w) :=
    Matrix.of fun i j ↦ ⟨emb (g.1.1⁻¹.val i j), (hy_int g i j).2⟩
  have h_mkMat_one : mkMat 1 = 1 := by
    apply Matrix.ext; intro i j; apply Subtype.ext
    change emb ((1 : Matrix (Fin R) (Fin R) E) i j) =
      subLoc ((1 : Matrix (Fin R) (Fin R) (LocInt w)) i j)
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have h_mkMat_mul (g₁ g₂ : H) : mkMat (g₁ * g₂) = mkMat g₁ * mkMat g₂ := by
    apply Matrix.ext; intro i j; apply Subtype.ext
    change emb ((g₁.1.1.val * g₂.1.1.val) i j) = subLoc ((mkMat g₁ * mkMat g₂) i j)
    simp only [Matrix.mul_apply, map_sum, map_mul]
    rfl
  have h_mkMat_inv (g : H) : mkMat g * mkInvMat g = 1 ∧ mkInvMat g * mkMat g = 1 := by
    constructor
    · apply Matrix.ext; intro i j; apply Subtype.ext
      change subLoc ((mkMat g * mkInvMat g) i j) =
        subLoc ((1 : Matrix (Fin R) (Fin R) (LocInt w)) i j)
      have h_lhs : subLoc ((mkMat g * mkInvMat g) i j) =
          emb ((g.1.1.val * g.1.1⁻¹.val) i j) := by
        simp only [Matrix.mul_apply, map_sum, map_mul]; rfl
      rw [h_lhs, show g.1.1.val * g.1.1⁻¹.val = 1 from g.1.1.mul_inv]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    · apply Matrix.ext; intro i j; apply Subtype.ext
      change subLoc ((mkInvMat g * mkMat g) i j) =
        subLoc ((1 : Matrix (Fin R) (Fin R) (LocInt w)) i j)
      have h_lhs : subLoc ((mkInvMat g * mkMat g) i j) =
          emb ((g.1.1⁻¹.val * g.1.1.val) i j) := by
        simp only [Matrix.mul_apply, map_sum, map_mul]; rfl
      rw [h_lhs, show g.1.1⁻¹.val * g.1.1.val = 1 from g.1.1.inv_mul]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  let red : H →* GL (Fin R) (ResField w) :=
    { toFun := fun g ↦
        { val := (mkMat g).map toRes
          inv := (mkInvMat g).map toRes
          val_inv := by rw [← Matrix.map_mul, (h_mkMat_inv g).1, Matrix.map_one _ (map_zero _) (map_one _)]
          inv_val := by rw [← Matrix.map_mul, (h_mkMat_inv g).2, Matrix.map_one _ (map_zero _) (map_one _)] }
      map_one' := by
        apply Units.ext; apply Matrix.ext; intro i j
        change ((mkMat 1).map toRes) i j = (1 : Matrix (Fin R) (Fin R) (ResField w)) i j
        rw [h_mkMat_one, Matrix.map_one _ (map_zero _) (map_one _)]
      map_mul' := fun g₁ g₂ ↦ by
        apply Units.ext; apply Matrix.ext; intro i j
        change ((mkMat (g₁ * g₂)).map toRes) i j =
          ((mkMat g₁).map toRes * (mkMat g₂).map toRes) i j
        rw [h_mkMat_mul, Matrix.map_mul] }
  -- Step 4: `red` is injective because `ℓ ∤ w.q` and `H` is an `ℓ`-group.
  have hℓ_not_dvd_q : ¬ℓ ∣ w.q := by
    intro hdvd
    have hw_prime : w.q.Prime := y.prime_q
    have h_eq : ℓ = w.q := (Nat.prime_dvd_prime_iff_eq hℓ.out hw_prime).1 hdvd
    have h_mem : (ℓ : NumberField.RingOfIntegers E) ∈ w.asIdeal := by
      rw [h_eq]
      exact Ideal.absNorm_mem w.asIdeal
    exact hy_off h_mem
  have h_red_inj : Function.Injective red := by
    rw [injective_iff_map_eq_one]
    intro g hg
    set d : ℕ := orderOf g
    have hd_dvd : d ∣ Fintype.card H := orderOf_dvd_card
    rw [hH_card] at hd_dvd
    obtain ⟨e, -, hd_eq⟩ := (Nat.dvd_prime_pow hℓ.out).1 hd_dvd
    -- `d` is nonzero in `ResField w` since `d = ℓ ^ e` and `ℓ ∤ w.q = card (ResField w)`.
    have hd_ne_res : (d : ResField w) ≠ 0 := by
      rw [hd_eq, Nat.cast_pow]
      refine pow_ne_zero e fun h0 ↦ hℓ_not_dvd_q ?_
      have hchar : ringChar (ResField w) ∣ ℓ := ringChar.dvd (by simpa using h0)
      have hchar_dvd_q : ringChar (ResField w) ∣ w.q := by
        have h_card : Fintype.card (ResField w) = w.q := by
          rw [Fintype.card_eq_nat_card, card_ResField]
        have h_ch : (w.q : ResField w) = 0 := by
          rw [← h_card]; exact Nat.cast_card_eq_zero (ResField w)
        exact ringChar.dvd h_ch
      have hchar_prime : (ringChar (ResField w)).Prime :=
        (CharP.char_is_prime_or_zero (ResField w) (ringChar (ResField w))).resolve_right
          (CharP.ringChar_ne_zero_of_finite (ResField w))
      have h_eq : ringChar (ResField w) = ℓ := (Nat.prime_dvd_prime_iff_eq hchar_prime hℓ.out).1 hchar
      rwa [← h_eq]
    -- `S = ∑_{k < d} mkMat g ^ k` reduces to `d • 1`, so `det S ≠ 0` in `LocInt w` and `E`.
    let S : Matrix (Fin R) (Fin R) (LocInt w) := ∑ k ∈ Finset.range d, mkMat g ^ k
    have hS_red : S.map toRes = (d : ResField w) • (1 : Matrix (Fin R) (Fin R) (ResField w)) := by
      have h_mk_pow (k : ℕ) : (mkMat g ^ k).map toRes = 1 := by
        rw [Matrix.map_pow]
        have h1 : (mkMat g).map toRes = 1 := congrArg Units.val hg
        rw [h1, one_pow]
      apply Matrix.ext; intro i j
      simp only [S, Matrix.map_apply, Matrix.sum_apply, map_sum]
      calc ∑ k ∈ Finset.range d, toRes ((mkMat g ^ k) i j)
          = ∑ k ∈ Finset.range d, ((mkMat g ^ k).map toRes) i j := rfl
        _ = ∑ _k ∈ Finset.range d, (1 : Matrix (Fin R) (Fin R) (ResField w)) i j :=
            Finset.sum_congr rfl fun k _ ↦ by rw [h_mk_pow k]
        _ = (d : ResField w) • (1 : Matrix (Fin R) (Fin R) (ResField w)) i j := by
            simp [nsmul_eq_mul]
    have hS_det_ne : S.det ≠ 0 := by
      intro h0
      have h_res0 : toRes S.det = 0 := by rw [h0, map_zero]
      rw [RingHom.map_det] at h_res0
      change (S.map toRes).det = 0 at h_res0
      rw [hS_red, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at h_res0
      exact pow_ne_zero R hd_ne_res h_res0
    have h_pow_d : mkMat g ^ d = 1 := by
      have h_mk_pow : ∀ k : ℕ, mkMat (g ^ k) = mkMat g ^ k := by
        intro k
        induction k with
        | zero => simp [h_mkMat_one]
        | succ k ih => rw [pow_succ, h_mkMat_mul, ih, pow_succ]
      rw [← h_mk_pow d, pow_orderOf_eq_one, h_mkMat_one]
    have h_geom : ∀ n : ℕ, (mkMat g - 1) * (∑ k ∈ Finset.range n, mkMat g ^ k) = mkMat g ^ n - 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
        abel
    have h_zero : (mkMat g - 1) * S = 0 := by
      dsimp only [S]
      rw [h_geom d, h_pow_d, sub_self]
    have h_mul_adj : (mkMat g - 1) * (S.det • (1 : Matrix (Fin R) (Fin R) (LocInt w))) = 0 := by
      rw [← Matrix.mul_adjugate, ← Matrix.mul_assoc, h_zero, Matrix.zero_mul]
    have h_eq_one : mkMat g = 1 := by
      apply Matrix.ext; intro i j
      have hij := congrFun (congrFun h_mul_adj i) j
      simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.zero_apply, _root_.smul_eq_mul] at hij
      have h_sub0 : (mkMat g) i j - (1 : Matrix (Fin R) (Fin R) (LocInt w)) i j = 0 :=
        (mul_eq_zero.1 hij).resolve_left hS_det_ne
      exact sub_eq_zero.1 h_sub0
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    apply Matrix.ext; intro i j
    have hij : subLoc ((mkMat g) i j) = subLoc ((1 : Matrix (Fin R) (Fin R) (LocInt w)) i j) :=
      congrArg subLoc (congrFun (congrFun h_eq_one i) j)
    apply emb.injective
    change emb (g.1.1.val i j) = emb ((1 : Matrix (Fin R) (Fin R) E) i j)
    rw [show emb (g.1.1.val i j) = subLoc ((mkMat g) i j) from rfl, hij]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  -- Step 5: `|H| ∣ |GL (Fin R) (ResField w)|`, then compare `ℓ`-adic valuations.
  have hH_dvd_gl : Fintype.card H ∣ Nat.card (GL (Fin R) (ResField w)) := by
    rw [← Nat.card_eq_fintype_card]
    have h_eq : Nat.card H = Nat.card red.range :=
      Nat.card_congr (Equiv.ofBijective _ ⟨h_red_inj.codRestrict _, red.rangeRestrict_surjective⟩)
    rw [h_eq]
    exact Subgroup.card_subgroup_dvd_card red.range
  have h_gl_card := ERH.card_GL_fin_eq_pow_mul_prod (ResField w) R
  rw [Fintype.card_eq_nat_card, card_ResField] at h_gl_card
  have h_val_H : padicValNat ℓ (Nat.card Γ) = padicValNat ℓ (Fintype.card H) := by
    rw [Nat.card_eq_fintype_card]
    conv_rhs =>
      rw [hH_card, Nat.padicValNat_def,
        ← (ℓ ^ padicValNat ℓ (Fintype.card Γ)).factorization_def hℓ.out,
        hℓ.out.factorization_pow, Finsupp.single_eq_same]
  have h_val_le : padicValNat ℓ (Fintype.card H) ≤
      padicValNat ℓ (Nat.card (GL (Fin R) (ResField w))) := by
    rw [Nat.padicValNat_def, Nat.padicValNat_def,
      ← (Fintype.card H).factorization_def hℓ.out,
      ← (Nat.card (GL (Fin R) (ResField w))).factorization_def hℓ.out]
    exact (Nat.factorization_le_iff_dvd Fintype.card_pos.ne' Nat.card_pos.ne').2 hH_dvd_gl ℓ
  -- Compute `padicValNat ℓ (Nat.card (GL (Fin R) (ResField w))) = ∑_{a=1}^R padicValNat ℓ (w.q^a - 1)`.
  have h_prod_ne : (∏ a ∈ Finset.Icc 1 R, (w.q ^ a - 1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun a ha ↦ ?_
    have ha1 : 1 ≤ a := (Finset.mem_Icc.1 ha).1
    have : 1 < w.q ^ a := one_lt_pow₀ w.one_lt_q (by omega)
    omega
  have h_gl_val : padicValNat ℓ (Nat.card (GL (Fin R) (ResField w))) =
      ∑ a ∈ Finset.Icc 1 R, padicValNat ℓ (w.q ^ a - 1) := by
    rw [h_gl_card, Nat.padicValNat_def,
      ← (w.q ^ (R * (R - 1) / 2) * ∏ a ∈ Finset.Icc 1 R, (w.q ^ a - 1)).factorization_def hℓ.out,
      Nat.factorization_mul (pow_ne_zero _ w.q_ne_zero) h_prod_ne, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, _root_.smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd hℓ_not_dvd_q, mul_zero, zero_add]
    have h_ne : ∀ a ∈ Finset.Icc 1 R, w.q ^ a - 1 ≠ 0 := fun a ha ↦ by
      have ha1 : 1 ≤ a := (Finset.mem_Icc.1 ha).1
      have : 1 < w.q ^ a := one_lt_pow₀ w.one_lt_q (by omega)
      omega
    refine Finset.induction_on (Finset.Icc 1 R) ?_ ?_ h_ne
    · intro _; simp
    · intro a s has ih hs
      rw [Finset.prod_insert has, Finset.sum_insert has,
        Nat.factorization_mul (hs a (Finset.mem_insert_self a s))
          (Finset.prod_ne_zero_iff.2 fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)),
        Finsupp.add_apply, Nat.padicValNat_def, ← (w.q ^ a - 1).factorization_def hℓ.out,
        ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)]
  -- Bound each `padicValNat ℓ (w.q ^ a - 1) ≤ ERH.cyclotomicTermExp q a ℓ` via `hy_cyc` and `hγ`.
  have h_frob_cyc : (cyclotomicChar Ω ℓ y.frob⁻¹).val = (w.q : ℤ_[ℓ]) :=
    y.isFrob_inv.cyclotomicChar_eq ℓ (y.isPlaceOver.valuation_natCast_eq_one_iff.2 hy_off)
  have h_term (a : ℕ) (ha : a ∈ Finset.Icc 1 R) :
      padicValNat ℓ (w.q ^ a - 1) ≤ ERH.cyclotomicTermExp q a ℓ := by
    have ha' := Finset.mem_Icc.1 ha
    set h_a : ℕ := ERH.cyclotomicTermExp q a ℓ
    have h_lt_b : h_a + 1 ≤ b :=
      Nat.add_le_add_right (ERH.cyclotomicTermExp_le_cyclotomicDenomExp ha'.1 (by omega)) 1
    by_contra h_gt
    push Not at h_gt
    have h_dvd_wa : ℓ ^ (h_a + 1) ∣ w.q ^ a - 1 := by
      have h_le : h_a + 1 ≤ (w.q ^ a - 1).factorization ℓ := by
        rw [Nat.padicValNat_def, ← (w.q ^ a - 1).factorization_def hℓ.out] at h_gt; exact h_gt
      exact (pow_dvd_pow ℓ h_le).trans (Nat.ordProj_dvd _ ℓ)
    have h_padic_frob : (ℓ : ℤ_[ℓ]) ^ (h_a + 1) ∣ (cyclotomicChar Ω ℓ y.frob⁻¹ ^ a).val - 1 := by
      have h_eq : (cyclotomicChar Ω ℓ y.frob⁻¹ ^ a).val - 1 = ((w.q ^ a - 1 : ℕ) : ℤ_[ℓ]) := by
        rw [Units.val_pow_eq_pow_val, h_frob_cyc, Nat.cast_sub (Nat.one_le_pow _ _ w.one_le_q),
          Nat.cast_pow, Nat.cast_one]
      rw [h_eq]
      exact_mod_cast Nat.cast_dvd_cast h_dvd_wa
    have h_mod_frob : (cyclotomicCharMod Ω (ℓ ^ (h_a + 1)) (y.frob⁻¹ ^ a)).val = 1 := by
      have h1 := (pow_dvd_cyclotomicChar_sub_iff (σ := y.frob⁻¹ ^ a) (l := ℓ) (q := 1) (h_a + 1)).1
        (by simpa [map_pow] using h_padic_frob)
      simpa using h1
    have h_same : cyclotomicCharMod Ω (ℓ ^ (h_a + 1)) y.frob⁻¹ =
        cyclotomicCharMod Ω (ℓ ^ (h_a + 1)) γ := by
      have h_dvd_b : ℓ ^ (h_a + 1) ∣ ℓ ^ b := pow_dvd_pow ℓ h_lt_b
      have h_cast (g : Gal(Ω / E)) :
          ZMod.unitsMap h_dvd_b (cyclotomicCharMod Ω (ℓ ^ b) g) =
            cyclotomicCharMod Ω (ℓ ^ (h_a + 1)) g := by
        ext
        change ZMod.castHom h_dvd_b (ZMod (ℓ ^ (h_a + 1))) (cyclotomicCharMod Ω (ℓ ^ b) g).val =
          (cyclotomicCharMod Ω (ℓ ^ (h_a + 1)) g).val
        let n : ℕ := (cyclotomicCharMod Ω (ℓ ^ b) g).val.val
        have hn : (cyclotomicCharMod Ω (ℓ ^ b) g).val = (n : ZMod (ℓ ^ b)) := by simp [n]
        have hn' : (cyclotomicCharMod Ω (ℓ ^ (h_a + 1)) g).val = (n : ZMod (ℓ ^ (h_a + 1))) :=
          cyclotomicCharMod_eq_of_dvd h_dvd_b hn
        rw [hn, hn', map_natCast]
      rw [← h_cast y.frob⁻¹, ← h_cast γ, hy_cyc]
    have h_mod_γ : (cyclotomicCharMod Ω (ℓ ^ (h_a + 1)) (γ ^ a)).val = 1 := by
      rw [map_pow, ← h_same, ← map_pow]
      exact h_mod_frob
    have h_padic_γ : (ℓ : ℤ_[ℓ]) ^ (h_a + 1) ∣ (cyclotomicChar Ω ℓ γ ^ a).val - 1 := by
      have h1 := (pow_dvd_cyclotomicChar_sub_iff (σ := γ ^ a) (l := ℓ) (q := 1) (h_a + 1)).2
        (by simpa using h_mod_γ)
      simpa [map_pow] using h1
    have h_pow_dvd : (ℓ : ℤ_[ℓ]) ^ (h_a + 1) ∣ (ℓ : ℤ_[ℓ]) ^ h_a :=
      h_padic_γ.trans (hγ a ha'.1)
    rw [pow_succ] at h_pow_dvd
    have h_unit : (ℓ : ℤ_[ℓ]) ∣ 1 := by
      obtain ⟨c, hc⟩ := h_pow_dvd
      have h_ne : (ℓ : ℤ_[ℓ]) ^ h_a ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hℓ.out.ne_zero)
      have h1 : (ℓ : ℤ_[ℓ]) ^ h_a * 1 = (ℓ : ℤ_[ℓ]) ^ h_a * ((ℓ : ℤ_[ℓ]) * c) := by
        rw [mul_one, ← mul_assoc, ← hc]
      exact ⟨c, (mul_left_cancel₀ h_ne h1)⟩
    obtain ⟨c, hc⟩ := h_unit
    have h_n : ‖(1 : ℤ_[ℓ])‖ = ‖(ℓ : ℤ_[ℓ])‖ * ‖c‖ := by rw [hc, norm_mul]
    rw [norm_one, PadicInt.norm_p] at h_n
    have h_c_le : ‖c‖ ≤ 1 := PadicInt.norm_le_one c
    have h_inv_pos : (0 : ℝ) < (ℓ : ℝ)⁻¹ := inv_pos.2 (mod_cast hℓ.out.pos)
    have h_inv_lt : (ℓ : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast hℓ.out.one_lt)
    nlinarith [norm_nonneg c]
  calc padicValNat ℓ (Nat.card Γ)
      = padicValNat ℓ (Fintype.card H) := h_val_H
    _ ≤ padicValNat ℓ (Nat.card (GL (Fin R) (ResField w))) := h_val_le
    _ = ∑ a ∈ Finset.Icc 1 R, padicValNat ℓ (w.q ^ a - 1) := h_gl_val
    _ ≤ ∑ a ∈ Finset.Icc 1 R, ERH.cyclotomicTermExp q a ℓ := Finset.sum_le_sum h_term
    _ = ERH.stabilizerExp q R ℓ := ERH.sum_Icc_cyclotomicTermExp_eq_stabilizerExp q R ℓ

/-- Stage-1 specialization of Minkowski's bound `|Γ| ∣ S_R` (`erh-5` Page 1 §2) for every finite
subgroup `Γ ≤ GL (Fin R) (P.E s)`. -/
theorem padicValNat_card_le_stabilizerExp_params {P : Parameters kBase} (s R ℓ : ℕ) [ThePrime ℓ]
    (Γ : Subgroup (GL (Fin R) (P.E s))) [Finite Γ] :
    padicValNat ℓ (Nat.card Γ) ≤ ERH.stabilizerExp (P.q₁ s * P.d) R ℓ := by
  obtain ⟨γ, hγ⟩ := exists_simultaneous_generator_params P s
  exact padicValNat_card_le_stabilizerExp_of_subgroup_GL (hγ ℓ).2 Γ

/-- Stage-2 specialization of Minkowski's bound `|Γ| ∣ S_R` (`erh-5` Page 1 §2) with exact modulus
`q` (NO `* P` factor) for any finite subgroup `Γ ≤ GL (Fin R) E` over `E = k(√d₀, ζ_q)`
(`[k : ℚ] > 1`, `|Norm(d₀)| = P` odd prime `P ∤ discr k`, `4 ∣ q`, `abelianConductor k ∣ q`). -/
theorem padicValNat_card_le_stabilizerExp_of_sq_eq_primeNorm
    {k F E : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    [Field E] [EmbeddedNumberField E] [Algebra F E]
    (h_deg : 1 < Module.finrank ℚ k) (hF_deg : Module.finrank k F = 2)
    {d₀ : NumberField.RingOfIntegers k} {P : ℕ} (hP : P.Prime) (hP_odd : P ≠ 2)
    (hP_ndvd : ¬(P : ℤ) ∣ NumberField.discr k)
    (h_norm : (Algebra.norm ℤ d₀).natAbs = P)
    {α : F} (hα : α ^ 2 = algebraMap k F (d₀ : k))
    {q : ℕ} [NeZero q] (h4 : 4 ∣ q) (hab : abelianConductor k ∣ q)
    {ζ : E} (hζ : IsPrimitiveRoot ζ q) (h_top : Algebra.adjoin F ({ζ} : Set E) = ⊤)
    (R ℓ : ℕ) [ThePrime ℓ] (Γ : Subgroup (GL (Fin R) E)) [Finite Γ] :
    padicValNat ℓ (Nat.card Γ) ≤ ERH.stabilizerExp q R ℓ := by
  obtain ⟨γ, hγ⟩ := exists_simultaneous_generator_of_sq_eq_primeNorm h_deg hF_deg hP hP_odd hP_ndvd
    h_norm hα h4 hab hζ h_top
  exact padicValNat_card_le_stabilizerExp_of_subgroup_GL (hγ ℓ).2 Γ

end New.Selmer
