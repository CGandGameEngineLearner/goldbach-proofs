import New.Derivatives.Field.WeilData
import Lib.Weil.Construction.ThetaDictionary

/-!
# The dictionary lattice of `E_s` is the half-ideal

Let `E = P.E s`, `β = P.betaFInE s` (so `β + β̄ = 1`) and
`𝔇 = P.offHostDifferent s = (differentIdeal ℤ (𝓞 k))_E * differentIdeal (𝓞 F) (𝓞 E)`.
The Weil data `New.Parameters.instWeilDataE` has finite idele `P.α s`, whose valuation at a finite
place `w` is `exp (mult_w 𝔇)` if `β ∈ w` and `1` otherwise. This file identifies the dictionary
lattice `idealLattice E Unit = E ∩ α Ô`:

* `mem_idealLattice_iff_valuation_le`: `x` is in the lattice iff `v_w(x) ≤ v_w(α)` for all `w`;
* `halfIdealDenom`: the integral ideal `I = ∏_{w ∋ β} w ^ mult_w 𝔇`;
* `mem_idealLattice_iff_mem_halfIdeal`: the lattice is the fractional ideal `I⁻¹`;
* `idealLattice_eq_halfIdealLattice`: in `n` coordinates, as an equality of subgroups of `E ^ n`;
* `multiplicity_halfIdealDenom_add_star`: `I * Ī = 𝔇` in orders at every prime;
* `halfIdealDenom_eq_base_mul_rel`: `I = I_base * J`, with `J` the part of the relative different
  `differentIdeal (𝓞 F) (𝓞 E)` at the primes containing `β`;
* `multiplicity_relHalfIdealDenom_add_star`: `J * J̄ = differentIdeal (𝓞 F) (𝓞 E)` in orders.
-/

noncomputable section

section HalfIdeal

open Ideal NumberField RingOfIntegers Polynomial IsDedekindDomain.HeightOneSpectrum NeZero Nat

open scoped nonZeroDivisors

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
variable {P : Parameters k} {s : ℕ}

/-! ### The lattice in terms of valuations -/

/-- The idele of the Weil data of `E_s` is `P.α s`. -/
lemma weilData_α_eq : (WeilData.α : (𝔸f (P.E s))ˣ) = P.α s := rfl

open scoped Classical in
/-- An element `x` of `E_s` lies in the dictionary lattice `E ∩ α Ô` if and only if, at every
finite place `w`, its valuation is at most that of `α`: at most `exp (mult_w 𝔇)` at the primes
`w` containing `β`, and at most `1` at the other primes. -/
theorem mem_idealLattice_iff_valuation_le (x : P.E s) :
    (fun _ : Unit ↦ x) ∈ idealLattice (P.E s) Unit ↔
      ∀ w : FinPlace (P.E s), Valued.v (algebraMap (P.E s) (𝔸f (P.E s)) x w) ≤
        (if P.betaFInE s ∈ w.asIdeal then
          WithZero.exp (multiplicity w.asIdeal (P.offHostDifferent s) : ℤ)
        else 1) := by
  have h_mul (w : FinPlace (P.E s)) :
      Valued.v ((P.α s).val w) * Valued.v ((P.α s)⁻¹.val w) = 1 := by
    have h1 : (P.α s).val w * (P.α s)⁻¹.val w = 1 :=
      congrArg (fun x : 𝔸f (P.E s) ↦ x w) (P.α s).mul_inv
    rw [← map_mul, h1, map_one]
  have h_inv (w : FinPlace (P.E s)) :
      Valued.v ((P.α s)⁻¹.val w) = (Valued.v ((P.α s).val w))⁻¹ :=
    eq_inv_of_mul_eq_one_right (h_mul w)
  have h_pos (w : FinPlace (P.E s)) : 0 < Valued.v ((P.α s).val w) :=
    zero_lt_iff.2 (left_ne_zero_of_mul_eq_one (h_mul w))
  have h_mem : (fun _ : Unit ↦ x) ∈ idealLattice (P.E s) Unit ↔
      (P.α s)⁻¹.val * algebraMap (P.E s) (𝔸f (P.E s)) x ∈ Ô (P.E s) :=
    ⟨fun h ↦ h (), fun h _ ↦ h⟩
  rw [h_mem, mem_Ô]
  refine forall_congr' fun w ↦ ?_
  rw [finAdele_mul_apply, map_mul, h_inv, ← v_alpha_apply, inv_mul_le_iff₀ (h_pos w), mul_one]

open scoped Classical in
/-- The same criterion with the `w`-adic valuation of `E_s` in place of the valuation of the
completion: `x` lies in the dictionary lattice if and only if `v_w(x) ≤ exp (mult_w 𝔇)` at the
primes `w` containing `β` and `v_w(x) ≤ 1` at the other primes. -/
theorem mem_idealLattice_iff_valuation_le' (x : P.E s) :
    (fun _ : Unit ↦ x) ∈ idealLattice (P.E s) Unit ↔
      ∀ w : FinPlace (P.E s), w.valuation (P.E s) x ≤
        (if P.betaFInE s ∈ w.asIdeal then
          WithZero.exp (multiplicity w.asIdeal (P.offHostDifferent s) : ℤ)
        else 1) := by
  rw [mem_idealLattice_iff_valuation_le]
  refine forall_congr' fun w ↦ ?_
  have h : Valued.v (algebraMap (P.E s) (𝔸f (P.E s)) x w) = w.valuation (P.E s) x := by
    change Valued.v (algebraMap (P.E s) (LocField w) x) = _
    rw [v_algebraMap_eq_valuation]
  rw [h]

/-! ### The part of an ideal at the primes containing `β` -/

open scoped Classical in
/-- For a nonzero ideal `D` of `𝓞 E_s`, the product of `u ^ mult_u D` over the prime factors `u`
of `D` that contain `β` has order `mult_w D` at the primes `w` containing `β` and order `0` at the
other primes. -/
private lemma multiplicity_betaPart {D : Ideal (𝓞 (P.E s))} (hD : D ≠ ⊥) (w : FinPlace (P.E s)) :
    multiplicity w.asIdeal
        (∏ u ∈ (finite_factors hD).toFinset.filter
            (fun u : FinPlace (P.E s) ↦ P.betaFInE s ∈ u.asIdeal),
          u.asIdeal ^ multiplicity u.asIdeal D) =
      if P.betaFInE s ∈ w.asIdeal then multiplicity w.asIdeal D else 0 := by
  set S : Finset (FinPlace (P.E s)) := (finite_factors hD).toFinset.filter
    (fun u : FinPlace (P.E s) ↦ P.betaFInE s ∈ u.asIdeal) with hS
  have h_term : ∀ u ∈ S, emultiplicity w.asIdeal (u.asIdeal ^ multiplicity u.asIdeal D) =
      if u = w then (multiplicity w.asIdeal D : ℕ∞) else 0 := by
    intro u _
    split_ifs with h
    · subst h
      exact emultiplicity_pow_self_of_prime u.prime _
    · have h_not_dvd : ¬w.asIdeal ∣ u.asIdeal := by
        intro h_dvd
        have h_eq : u.asIdeal = w.asIdeal :=
          u.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.le_of_dvd h_dvd)
        exact h (IsDedekindDomain.HeightOneSpectrum.ext h_eq)
      rw [emultiplicity_pow w.prime, emultiplicity_eq_zero.2 h_not_dvd, mul_zero]
  have h_mem_S : w ∈ S ↔ w.asIdeal ∣ D ∧ P.betaFInE s ∈ w.asIdeal := by
    rw [hS, Finset.mem_filter, Set.Finite.mem_toFinset]
    rfl
  apply multiplicity_eq_of_emultiplicity_eq_some
  rw [Finset.emultiplicity_prod w.prime, Finset.sum_congr rfl h_term]
  simp only [Finset.sum_ite_eq']
  by_cases hβ : P.betaFInE s ∈ w.asIdeal
  · by_cases h_dvd : w.asIdeal ∣ D
    · rw [ite_eq_left (h_mem_S.2 ⟨h_dvd, hβ⟩), ite_eq_left hβ]
    · rw [ite_eq_right fun h ↦ h_dvd (h_mem_S.1 h).1, ite_eq_left hβ,
        multiplicity_eq_zero_of_not_dvd h_dvd, Nat.cast_zero]
  · rw [ite_eq_right fun h ↦ hβ (h_mem_S.1 h).2, ite_eq_right hβ, Nat.cast_zero]

open scoped Classical in
/-- The product of `u ^ mult_u D` over the prime factors `u` of `D` that contain `β` is a nonzero
ideal. -/
private lemma betaPart_ne_bot {D : Ideal (𝓞 (P.E s))} (hD : D ≠ ⊥) :
    (∏ u ∈ (finite_factors hD).toFinset.filter
        (fun u : FinPlace (P.E s) ↦ P.betaFInE s ∈ u.asIdeal),
      u.asIdeal ^ multiplicity u.asIdeal D) ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
  exact fun u _ ↦ pow_ne_zero _ u.ne_bot

/-! ### The half-ideal -/

open scoped Classical in
/-- The denominator of the half-ideal: the integral ideal `I = ∏ w ^ mult_w 𝔇` of `𝓞 E_s`, the
product being over the prime factors `w` of `𝔇 = P.offHostDifferent s` that contain `β`. It is the
ideal of the idele `α⁻¹`. -/
noncomputable def halfIdealDenom (P : Parameters k) (s : ℕ) : Ideal (𝓞 (P.E s)) :=
  ∏ w ∈ (finite_factors (offHostDifferent_ne_bot (P := P) (s := s))).toFinset.filter
      (fun w : FinPlace (P.E s) ↦ P.betaFInE s ∈ w.asIdeal),
    w.asIdeal ^ multiplicity w.asIdeal (P.offHostDifferent s)

open scoped Classical in
/-- The order of `I = P.halfIdealDenom s` at a prime `w` is `mult_w 𝔇` if `β ∈ w` and `0`
otherwise. -/
theorem multiplicity_halfIdealDenom (w : FinPlace (P.E s)) :
    multiplicity w.asIdeal (P.halfIdealDenom s) =
      if P.betaFInE s ∈ w.asIdeal then multiplicity w.asIdeal (P.offHostDifferent s) else 0 :=
  multiplicity_betaPart offHostDifferent_ne_bot w

/-- The ideal `I = P.halfIdealDenom s` is nonzero. -/
lemma halfIdealDenom_ne_bot : P.halfIdealDenom s ≠ ⊥ :=
  betaPart_ne_bot offHostDifferent_ne_bot

/-- An element `x` of `E_s` lies in the dictionary lattice if and only if `v_w(x) ≤ exp (mult_w I)`
at every finite place `w`, where `I = P.halfIdealDenom s`. -/
theorem mem_idealLattice_iff_valuation_le_halfIdealDenom (x : P.E s) :
    (fun _ : Unit ↦ x) ∈ idealLattice (P.E s) Unit ↔
      ∀ w : FinPlace (P.E s), w.valuation (P.E s) x ≤
        WithZero.exp (multiplicity w.asIdeal (P.halfIdealDenom s) : ℤ) := by
  classical
  rw [mem_idealLattice_iff_valuation_le']
  refine forall_congr' fun w ↦ ?_
  rw [multiplicity_halfIdealDenom]
  split_ifs
  · rfl
  · rw [Nat.cast_zero, WithZero.exp_zero]

/-- The dictionary lattice is the set of `x` in `E_s` that multiply the ideal
`I = P.halfIdealDenom s` into `𝓞 E_s`: `x` lies in the lattice if and only if `x * y` is an
algebraic integer for every `y ∈ I`. -/
theorem mem_idealLattice_iff_forall_mul_mem (x : P.E s) :
    (fun _ : Unit ↦ x) ∈ idealLattice (P.E s) Unit ↔
      ∀ y ∈ P.halfIdealDenom s, ∃ z : 𝓞 (P.E s), (z : P.E s) = x * y := by
  rw [mem_idealLattice_iff_valuation_le_halfIdealDenom]
  constructor
  · intro h y hy
    have h_le (w : FinPlace (P.E s)) : w.valuation (P.E s) (x * (y : P.E s)) ≤ 1 := by
      have h_y : w.valuation (P.E s) (algebraMap (𝓞 (P.E s)) (P.E s) y) ≤
          WithZero.exp (-(multiplicity w.asIdeal (P.halfIdealDenom s) : ℤ)) := by
        rw [valuation_of_algebraMap, intValuation_le_pow_iff_mem]
        exact Ideal.le_of_dvd (pow_multiplicity_dvd _ _) hy
      have h_mul := mul_le_mul' (h w) h_y
      rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero] at h_mul
      rw [map_mul]
      exact h_mul
    obtain ⟨z, hz⟩ := mem_integers_of_valuation_le_one (P.E s) (x * (y : P.E s)) h_le
    exact ⟨z, hz⟩
  · intro h w
    set m : ℕ := multiplicity w.asIdeal (P.halfIdealDenom s) with hm
    have hfin : FiniteMultiplicity w.asIdeal (P.halfIdealDenom s) :=
      FiniteMultiplicity.of_prime_left w.prime halfIdealDenom_ne_bot
    have h_not_dvd : ¬w.asIdeal ^ (m + 1) ∣ P.halfIdealDenom s :=
      hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
    rw [Ideal.dvd_iff_le] at h_not_dvd
    obtain ⟨y, hy, hy_not⟩ := IsConcreteLE.not_le_iff_exists.1 h_not_dvd
    have hy_ne : y ≠ 0 := fun h0 ↦ hy_not (h0 ▸ Ideal.zero_mem _)
    have h_k : multiplicity w.asIdeal (span {y}) ≤ m := by
      have h1 := (intValuation_le_pow_iff_mem w y (m + 1)).not.2 hy_not
      rw [intValuation_eq_exp_neg_multiplicity _ hy_ne, WithZero.exp_le_exp] at h1
      push_cast at h1
      omega
    obtain ⟨z, hz⟩ := h y hy
    have h_xy : w.valuation (P.E s) x *
        WithZero.exp (-(multiplicity w.asIdeal (span {y}) : ℤ)) ≤ 1 := by
      have h1 : w.valuation (P.E s) (algebraMap (𝓞 (P.E s)) (P.E s) z) ≤ 1 :=
        w.valuation_le_one z
      have h2 : algebraMap (𝓞 (P.E s)) (P.E s) z =
          x * algebraMap (𝓞 (P.E s)) (P.E s) y := hz
      rwa [h2, map_mul, valuation_of_algebraMap,
        intValuation_eq_exp_neg_multiplicity _ hy_ne] at h1
    calc w.valuation (P.E s) x
        = w.valuation (P.E s) x * WithZero.exp (-(multiplicity w.asIdeal (span {y}) : ℤ)) *
            WithZero.exp (multiplicity w.asIdeal (span {y}) : ℤ) := by
          rw [mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, mul_one]
      _ ≤ 1 * WithZero.exp (multiplicity w.asIdeal (span {y}) : ℤ) := mul_le_mul' h_xy le_rfl
      _ = WithZero.exp (multiplicity w.asIdeal (span {y}) : ℤ) := one_mul _
      _ ≤ WithZero.exp (m : ℤ) := WithZero.exp_le_exp.2 (by exact_mod_cast h_k)

/-- The dictionary lattice is the half-ideal: `x` in `E_s` lies in the lattice `E ∩ α Ô` if and
only if `x` lies in the fractional ideal `I⁻¹`, the inverse of `I = P.halfIdealDenom s`. So the
lattice has order `-mult_w 𝔇` at the primes `w` containing `β` and order `0` at the other primes. -/
theorem mem_idealLattice_iff_mem_halfIdeal (x : P.E s) :
    (fun _ : Unit ↦ x) ∈ idealLattice (P.E s) Unit ↔
      x ∈ ((P.halfIdealDenom s : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)))⁻¹ := by
  have h_ne : (P.halfIdealDenom s : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.2 halfIdealDenom_ne_bot
  rw [mem_idealLattice_iff_forall_mul_mem, FractionalIdeal.mem_inv_iff h_ne]
  constructor
  · intro h y hy
    obtain ⟨y', hy', rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hy
    obtain ⟨z, hz⟩ := h y' hy'
    exact (FractionalIdeal.mem_one_iff _).2 ⟨z, hz⟩
  · intro h y hy
    obtain ⟨z, hz⟩ := (FractionalIdeal.mem_one_iff _).1
      (h _ ((FractionalIdeal.mem_coeIdeal _).2 ⟨y, hy, rfl⟩))
    exact ⟨z, hz⟩

/-- A vector `γ` of `E_s ^ n` lies in the lattice `idealLattice E_s n` if and only if each of its
coordinates lies in the one-coordinate lattice `idealLattice E_s Unit`. -/
theorem mem_idealLattice_iff_forall_mem_idealLattice_unit {n : Type} (γ : n → P.E s) :
    γ ∈ idealLattice (P.E s) n ↔ ∀ i, (fun _ : Unit ↦ γ i) ∈ idealLattice (P.E s) Unit :=
  ⟨fun h i _ ↦ h i, fun h i ↦ h i ()⟩

open scoped Classical in
/-- The valuation criterion for vectors: `γ` in `E_s ^ n` lies in the dictionary lattice if and
only if every coordinate `γ i` has, at every finite place `w`, valuation at most `exp (mult_w 𝔇)`
if `β ∈ w` and at most `1` otherwise. -/
theorem mem_idealLattice_iff_forall_valuation_le {n : Type} (γ : n → P.E s) :
    γ ∈ idealLattice (P.E s) n ↔
      ∀ i, ∀ w : FinPlace (P.E s), w.valuation (P.E s) (γ i) ≤
        (if P.betaFInE s ∈ w.asIdeal then
          WithZero.exp (multiplicity w.asIdeal (P.offHostDifferent s) : ℤ)
        else 1) := by
  rw [mem_idealLattice_iff_forall_mem_idealLattice_unit]
  exact forall_congr' fun i ↦ mem_idealLattice_iff_valuation_le' (γ i)

/-- The dictionary lattice in `E_s ^ n` is the `n`-th power of the half-ideal: a vector `γ` lies in
`idealLattice E_s n` if and only if every coordinate `γ i` lies in the fractional ideal `I⁻¹`, the
inverse of `I = P.halfIdealDenom s`. -/
theorem mem_idealLattice_iff_forall_mem_halfIdeal {n : Type} (γ : n → P.E s) :
    γ ∈ idealLattice (P.E s) n ↔
      ∀ i, γ i ∈ ((P.halfIdealDenom s : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)))⁻¹ := by
  rw [mem_idealLattice_iff_forall_mem_idealLattice_unit]
  exact forall_congr' fun i ↦ mem_idealLattice_iff_mem_halfIdeal (γ i)

/-- The half-ideal lattice in `n` coordinates: the vectors of `E_s ^ n` all of whose coordinates
lie in the fractional ideal `I⁻¹`, the inverse of `I = P.halfIdealDenom s`. -/
def halfIdealLattice (P : Parameters k) (s : ℕ) (n : Type) : AddSubgroup (n → P.E s) where
  carrier := {γ | ∀ i, γ i ∈ ((P.halfIdealDenom s : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)))⁻¹}
  add_mem' ha hb i := by
    rw [← FractionalIdeal.mem_coeToSubmodule] at *
    exact Submodule.add_mem _ (FractionalIdeal.mem_coeToSubmodule.2 (ha i))
      (FractionalIdeal.mem_coeToSubmodule.2 (hb i))
  zero_mem' i := by
    rw [← FractionalIdeal.mem_coeToSubmodule]
    exact Submodule.zero_mem _
  neg_mem' ha i := by
    rw [← FractionalIdeal.mem_coeToSubmodule]
    exact Submodule.neg_mem _ (FractionalIdeal.mem_coeToSubmodule.2 (ha i))

lemma mem_halfIdealLattice {n : Type} {γ : n → P.E s} :
    γ ∈ P.halfIdealLattice s n ↔
      ∀ i, γ i ∈ ((P.halfIdealDenom s : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)))⁻¹ :=
  Iff.rfl

/-- The dictionary lattice `idealLattice E_s n = (E_s ∩ α Ô) ^ n` of the Weil data of `E_s` IS the
half-ideal lattice: the subgroup of the vectors with all coordinates in `I⁻¹`,
`I = P.halfIdealDenom s`. This is the form consumed by `IsThetaFunction`, whose first argument is
this subgroup. -/
theorem idealLattice_eq_halfIdealLattice (n : Type) :
    idealLattice (P.E s) n = P.halfIdealLattice s n :=
  AddSubgroup.ext fun γ ↦ mem_idealLattice_iff_forall_mem_halfIdeal γ

/-! ### The half-ideal and its conjugate -/

/-- A prime `w` dividing `𝔇 = P.offHostDifferent s` contains exactly one of `β` and `β̄`: it
contains one of them, and not both because `β + β̄ = 1`. -/
theorem betaFInE_mem_xor_star_mem_of_dvd_offHostDifferent {w : FinPlace (P.E s)}
    (hw : w.asIdeal ∣ P.offHostDifferent s) :
    (P.betaFInE s ∈ w.asIdeal ∧ star (P.betaFInE s) ∉ w.asIdeal) ∨
      (star (P.betaFInE s) ∈ w.asIdeal ∧ P.betaFInE s ∉ w.asIdeal) := by
  have h_not_both : P.betaFInE s ∈ w.asIdeal → star (P.betaFInE s) ∉ w.asIdeal := by
    intro h_mem h_star
    rw [star_betaFInE, w.asIdeal.sub_mem_iff_left h_mem] at h_star
    exact w.isPrime.one_notMem h_star
  rcases betaFInE_mem_or_star_mem_of_dvd_offHostDifferent hw with h | h
  · exact Or.inl ⟨h, h_not_both h⟩
  · exact Or.inr ⟨h, fun h' ↦ h_not_both h' h⟩

open scoped Classical in
/-- Let `D` be an ideal of `𝓞 E_s` whose orders at `w` and at the conjugate prime `w̄` agree, and
such that `w` divides `𝔇` whenever it divides `D`. Then the order of `D` at `w`, counted only if
`β ∈ w`, plus the order of `D` at `w̄`, counted only if `β ∈ w̄`, is the order of `D` at `w`. -/
private lemma ite_add_ite_star {D : Ideal (𝓞 (P.E s))} (w : FinPlace (P.E s))
    (h_star : multiplicity (star w).asIdeal D = multiplicity w.asIdeal D)
    (h_dvd : w.asIdeal ∣ D → w.asIdeal ∣ P.offHostDifferent s) :
    (if P.betaFInE s ∈ w.asIdeal then multiplicity w.asIdeal D else 0) +
        (if P.betaFInE s ∈ (star w).asIdeal then multiplicity (star w).asIdeal D else 0) =
      multiplicity w.asIdeal D := by
  rw [h_star]
  simp only [mem_star_place]
  by_cases hd : w.asIdeal ∣ D
  · rcases betaFInE_mem_xor_star_mem_of_dvd_offHostDifferent (h_dvd hd) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ite_eq_left h1, ite_eq_right h2, add_zero]
    · rw [ite_eq_left h1, ite_eq_right h2, zero_add]
  · rw [multiplicity_eq_zero_of_not_dvd hd]
    split_ifs <;> rfl

/-- The identity `I * Ī = 𝔇` in orders: at every prime `w`, the order of `I = P.halfIdealDenom s`
at `w` plus its order at the conjugate prime `w̄` is the order of `𝔇 = P.offHostDifferent s` at
`w`. -/
theorem multiplicity_halfIdealDenom_add_star (w : FinPlace (P.E s)) :
    multiplicity w.asIdeal (P.halfIdealDenom s) +
        multiplicity (star w).asIdeal (P.halfIdealDenom s) =
      multiplicity w.asIdeal (P.offHostDifferent s) := by
  classical
  rw [multiplicity_halfIdealDenom, multiplicity_halfIdealDenom]
  exact ite_add_ite_star w (multiplicity_star_offHostDifferent w) id

/-! ### The base part and the relative part -/

/-- The extension to `𝓞 E_s` of the different of `k` over `ℚ` is a nonzero ideal. -/
lemma map_differentIdeal_base_ne_bot :
    (differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 (P.E s))) ≠ ⊥ := by
  intro h
  apply offHostDifferent_ne_bot (P := P) (s := s)
  rw [offHostDifferent, h, Ideal.bot_mul]

/-- The relative different of `E_s` over the host `F` is a nonzero ideal. -/
lemma differentIdeal_rel_ne_bot : differentIdeal (𝓞 P.F) (𝓞 (P.E s)) ≠ ⊥ :=
  differentIdeal_ne_bot

open scoped Classical in
/-- The relative part `J` of the denominator of the half-ideal: the product of `w ^ mult_w 𝔇_rel`
over the prime factors `w` of the relative different `𝔇_rel = differentIdeal (𝓞 F) (𝓞 E_s)` that
contain `β`. -/
noncomputable def relHalfIdealDenom (P : Parameters k) (s : ℕ) : Ideal (𝓞 (P.E s)) :=
  ∏ w ∈ (finite_factors (differentIdeal_rel_ne_bot (P := P) (s := s))).toFinset.filter
      (fun w : FinPlace (P.E s) ↦ P.betaFInE s ∈ w.asIdeal),
    w.asIdeal ^ multiplicity w.asIdeal (differentIdeal (𝓞 P.F) (𝓞 (P.E s)))

open scoped Classical in
/-- The base part of the denominator of the half-ideal: the product of `w ^ mult_w 𝔇_base` over
the prime factors `w` of `𝔇_base = (differentIdeal ℤ (𝓞 k))_E` that contain `β`. -/
noncomputable def baseHalfIdealDenom (P : Parameters k) (s : ℕ) : Ideal (𝓞 (P.E s)) :=
  ∏ w ∈ (finite_factors (map_differentIdeal_base_ne_bot (P := P) (s := s))).toFinset.filter
      (fun w : FinPlace (P.E s) ↦ P.betaFInE s ∈ w.asIdeal),
    w.asIdeal ^ multiplicity w.asIdeal
      ((differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 (P.E s))))

open scoped Classical in
/-- The order of `J = P.relHalfIdealDenom s` at a prime `w` is the order of the relative different
`differentIdeal (𝓞 F) (𝓞 E_s)` at `w` if `β ∈ w`, and `0` otherwise. -/
theorem multiplicity_relHalfIdealDenom (w : FinPlace (P.E s)) :
    multiplicity w.asIdeal (P.relHalfIdealDenom s) =
      if P.betaFInE s ∈ w.asIdeal then
        multiplicity w.asIdeal (differentIdeal (𝓞 P.F) (𝓞 (P.E s)))
      else 0 :=
  multiplicity_betaPart differentIdeal_rel_ne_bot w

open scoped Classical in
/-- The order of `P.baseHalfIdealDenom s` at a prime `w` is the order of
`(differentIdeal ℤ (𝓞 k))_E` at `w` if `β ∈ w`, and `0` otherwise. -/
theorem multiplicity_baseHalfIdealDenom (w : FinPlace (P.E s)) :
    multiplicity w.asIdeal (P.baseHalfIdealDenom s) =
      if P.betaFInE s ∈ w.asIdeal then
        multiplicity w.asIdeal ((differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 (P.E s))))
      else 0 :=
  multiplicity_betaPart map_differentIdeal_base_ne_bot w

/-- The ideal `J = P.relHalfIdealDenom s` is nonzero. -/
lemma relHalfIdealDenom_ne_bot : P.relHalfIdealDenom s ≠ ⊥ :=
  betaPart_ne_bot differentIdeal_rel_ne_bot

/-- The ideal `P.baseHalfIdealDenom s` is nonzero. -/
lemma baseHalfIdealDenom_ne_bot : P.baseHalfIdealDenom s ≠ ⊥ :=
  betaPart_ne_bot map_differentIdeal_base_ne_bot

/-- At every prime `w`, the order of `𝔇 = P.offHostDifferent s` is the order of
`(differentIdeal ℤ (𝓞 k))_E` plus the order of the relative different
`differentIdeal (𝓞 F) (𝓞 E_s)`. -/
lemma multiplicity_offHostDifferent_eq_add (w : FinPlace (P.E s)) :
    multiplicity w.asIdeal (P.offHostDifferent s) =
      multiplicity w.asIdeal ((differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 (P.E s)))) +
        multiplicity w.asIdeal (differentIdeal (𝓞 P.F) (𝓞 (P.E s))) := by
  have hfin₁ : FiniteMultiplicity w.asIdeal
      ((differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 (P.E s)))) :=
    FiniteMultiplicity.of_prime_left w.prime map_differentIdeal_base_ne_bot
  have hfin₂ : FiniteMultiplicity w.asIdeal (differentIdeal (𝓞 P.F) (𝓞 (P.E s))) :=
    FiniteMultiplicity.of_prime_left w.prime differentIdeal_rel_ne_bot
  apply multiplicity_eq_of_emultiplicity_eq_some
  rw [offHostDifferent, emultiplicity_mul w.prime, hfin₁.emultiplicity_eq_multiplicity,
    hfin₂.emultiplicity_eq_multiplicity, Nat.cast_add]

/-- The denominator of the half-ideal is the product of its base part and its relative part:
`I = I_base * J`. -/
theorem halfIdealDenom_eq_base_mul_rel :
    P.halfIdealDenom s = P.baseHalfIdealDenom s * P.relHalfIdealDenom s := by
  classical
  have h_prod_ne : P.baseHalfIdealDenom s * P.relHalfIdealDenom s ≠ 0 :=
    mul_ne_zero baseHalfIdealDenom_ne_bot relHalfIdealDenom_ne_bot
  have h_half_ne : P.halfIdealDenom s ≠ 0 := halfIdealDenom_ne_bot
  have h_mult (p : Ideal (𝓞 (P.E s))) (hp : Prime p) :
      multiplicity p (P.halfIdealDenom s) =
        multiplicity p (P.baseHalfIdealDenom s * P.relHalfIdealDenom s) := by
    let w : FinPlace (P.E s) := ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩
    have hfin₁ : FiniteMultiplicity w.asIdeal (P.baseHalfIdealDenom s) :=
      FiniteMultiplicity.of_prime_left w.prime baseHalfIdealDenom_ne_bot
    have hfin₂ : FiniteMultiplicity w.asIdeal (P.relHalfIdealDenom s) :=
      FiniteMultiplicity.of_prime_left w.prime relHalfIdealDenom_ne_bot
    have h_mul : multiplicity w.asIdeal (P.baseHalfIdealDenom s * P.relHalfIdealDenom s) =
        multiplicity w.asIdeal (P.baseHalfIdealDenom s) +
          multiplicity w.asIdeal (P.relHalfIdealDenom s) := by
      apply multiplicity_eq_of_emultiplicity_eq_some
      rw [emultiplicity_mul w.prime, hfin₁.emultiplicity_eq_multiplicity,
        hfin₂.emultiplicity_eq_multiplicity, Nat.cast_add]
    change multiplicity w.asIdeal (P.halfIdealDenom s) =
      multiplicity w.asIdeal (P.baseHalfIdealDenom s * P.relHalfIdealDenom s)
    rw [h_mul, multiplicity_halfIdealDenom, multiplicity_baseHalfIdealDenom,
      multiplicity_relHalfIdealDenom, multiplicity_offHostDifferent_eq_add]
    split_ifs <;> rfl
  refine le_antisymm (Ideal.le_of_dvd ?_) (Ideal.le_of_dvd ?_)
  · exact (UniqueFactorizationMonoid.dvd_iff_multiplicity_le h_prod_ne h_half_ne).2
      fun p hp ↦ (h_mult p hp).ge
  · exact (UniqueFactorizationMonoid.dvd_iff_multiplicity_le h_half_ne h_prod_ne).2
      fun p hp ↦ (h_mult p hp).le

/-- Complex conjugation preserves the orders of `(differentIdeal ℤ (𝓞 k))_E`: this ideal is
generated by elements of the totally real field `k`, which complex conjugation fixes. -/
theorem multiplicity_star_map_differentIdeal_base (w : FinPlace (P.E s)) :
    multiplicity (star w).asIdeal
        ((differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 (P.E s)))) =
      multiplicity w.asIdeal ((differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 (P.E s)))) := by
  have h_dvd (u : FinPlace (P.E s)) (n : ℕ) :
      u.asIdeal ^ n ∣ (differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 (P.E s))) ↔
        ∀ a ∈ differentIdeal ℤ (𝓞 k),
          u.intValuation (algebraMap (𝓞 k) (𝓞 (P.E s)) a) ≤ WithZero.exp (-(n : ℤ)) := by
    rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
    constructor
    · intro h a ha
      exact (intValuation_le_pow_iff_mem _ _ _).2 (h ha)
    · intro h a ha
      exact (intValuation_le_pow_iff_mem _ _ _).1 (h a ha)
  have h_val (a : 𝓞 k) : (star w).intValuation (algebraMap (𝓞 k) (𝓞 (P.E s)) a) =
      w.intValuation (algebraMap (𝓞 k) (𝓞 (P.E s)) a) := by
    rw [← (star w).valuation_of_algebraMap (K := P.E s), ← w.valuation_of_algebraMap (K := P.E s)]
    change (star w).valuation (P.E s) (algebraMap k (P.E s) (a : k)) =
      w.valuation (P.E s) (algebraMap k (P.E s) (a : k))
    have h := valuation_star w (algebraMap k (P.E s) (a : k))
    rwa [star_algebraMap_k] at h
  have hfin₁ : FiniteMultiplicity (star w).asIdeal
      ((differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 (P.E s)))) :=
    FiniteMultiplicity.of_prime_left (star w).prime map_differentIdeal_base_ne_bot
  have hfin₂ : FiniteMultiplicity w.asIdeal
      ((differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 (P.E s)))) :=
    FiniteMultiplicity.of_prime_left w.prime map_differentIdeal_base_ne_bot
  refine le_antisymm (hfin₂.le_multiplicity_of_pow_dvd ((h_dvd w _).2 fun a ha ↦ ?_))
    (hfin₁.le_multiplicity_of_pow_dvd ((h_dvd (star w) _).2 fun a ha ↦ ?_))
  · rw [← h_val a]
    exact (h_dvd (star w) _).1 (pow_multiplicity_dvd _ _) a ha
  · rw [h_val a]
    exact (h_dvd w _).1 (pow_multiplicity_dvd _ _) a ha

/-- Complex conjugation preserves the orders of the relative different
`differentIdeal (𝓞 F) (𝓞 E_s)`: it preserves those of `𝔇 = P.offHostDifferent s` and those of
`(differentIdeal ℤ (𝓞 k))_E`, and `𝔇` is the product of the two. -/
theorem multiplicity_star_differentIdeal_rel (w : FinPlace (P.E s)) :
    multiplicity (star w).asIdeal (differentIdeal (𝓞 P.F) (𝓞 (P.E s))) =
      multiplicity w.asIdeal (differentIdeal (𝓞 P.F) (𝓞 (P.E s))) := by
  have h1 := multiplicity_offHostDifferent_eq_add (P := P) (s := s) w
  have h2 := multiplicity_offHostDifferent_eq_add (P := P) (s := s) (star w)
  have h3 := multiplicity_star_offHostDifferent (P := P) (s := s) w
  have h4 := multiplicity_star_map_differentIdeal_base (P := P) (s := s) w
  omega

/-- The identity `J * J̄ = differentIdeal (𝓞 F) (𝓞 E_s)` in orders: at every prime `w`, the order
of `J = P.relHalfIdealDenom s` at `w` plus its order at the conjugate prime `w̄` is the order of
the relative different of `E_s` over `F` at `w`. -/
theorem multiplicity_relHalfIdealDenom_add_star (w : FinPlace (P.E s)) :
    multiplicity w.asIdeal (P.relHalfIdealDenom s) +
        multiplicity (star w).asIdeal (P.relHalfIdealDenom s) =
      multiplicity w.asIdeal (differentIdeal (𝓞 P.F) (𝓞 (P.E s))) := by
  classical
  rw [multiplicity_relHalfIdealDenom, multiplicity_relHalfIdealDenom]
  refine ite_add_ite_star w (multiplicity_star_differentIdeal_rel w) fun h ↦ ?_
  rw [offHostDifferent]
  exact h.mul_left _

end New.Parameters

end HalfIdeal
