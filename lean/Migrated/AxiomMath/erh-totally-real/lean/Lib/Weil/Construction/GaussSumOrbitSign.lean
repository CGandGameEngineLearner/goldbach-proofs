import Mathlib

/-!
# A sign from a real sum of roots of unity over orbits of size divisible by `N`

`New.eq_one_of_apply_apply_eq_neg` (`Lib.Weil.Construction.FiniteMultiplier`) determines the sign of
a Gauss-type sum from a map `f` with `f (f x) = -x`: off `0` its orbits have four points, so the sum
is `1` modulo `4`. In the finite Weil cocycle that map is multiplication by a square root of `-1`
of the CM field, and the congruence used is `-r ≡ 1` modulo `4` for the residue cardinality `r` of
the real place below an inert place — both special to fields that contain `i`.

`New.eq_one_of_orbit_card_dvd` is the same statement for any group acting on the finite abelian
group, fixing `0` and the terms of the sum, whose orbits off `0` have cardinality divisible by some
`N > 2`, and any integer `r ≡ 1` modulo `N`. At an inert place of an arbitrary CM field the group
of units of norm one acts with orbits of cardinality divisible by `r + 1`, and `-r ≡ 1` modulo
`r + 1`; no root of unity of the field and no congruence condition on `r` is needed.
-/

noncomputable section

namespace New

open Finset IsPrimitiveRoot

/-- Let `X` be a finite abelian group with an action of a group `G` that fixes `0` and whose
orbits off `0` have cardinality divisible by `N > 2`. Let `F : X → ℂ` be invariant under `G`, with
roots of unity as values, `F 0 = 1` and real sum. Let `r ≡ 1` modulo `N`. If `‖c‖ = 1` and
`c * r ^ a = (∑ x, F x) * r ^ b`, then `c = 1`: the sum is `1` plus `N` times an algebraic integer,
which rules out `c = -1`. -/
theorem eq_one_of_orbit_card_dvd {X G : Type*} [AddCommGroup X] [Fintype X] [Group G]
    [MulAction G X] (h_fix : ∀ g : G, g • (0 : X) = 0) {N : ℕ} (hN : 2 < N)
    (h_orbit : ∀ x : X, x ≠ 0 → N ∣ Nat.card (MulAction.orbit G x))
    {F : X → ℂ} (h_inv : ∀ (g : G) (x : X), F (g • x) = F x)
    (h_order : ∀ x : X, IsOfFinOrder (F x)) (h_zero : F 0 = 1)
    (h_real : IsSelfAdjoint (∑ x : X, F x)) {r : ℤ} (hr : r ≡ 1 [ZMOD N])
    {a b : ℕ} {c : ℂ} (hc : ‖c‖ = 1) (h_eq : c * r ^ a = (∑ x : X, F x) * r ^ b) :
    c = 1 := by
  classical
  by_contra hne
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  -- Conjugating `h_eq` replaces c by c̄ = c⁻¹ and fixes the rest, so c⁻¹ = c.
  have conj_eq : c⁻¹ * (r : ℂ) ^ a = (∑ x : X, F x) * (r : ℂ) ^ b := by
    simpa [star_mul', ← c.inv_eq_conj hc, h_real.star_eq, mul_comm] using congrArg star h_eq
  have r_ne : (r : ℂ) ≠ 0 := Int.cast_ne_zero.2 fun h ↦ by
    have h1 : (N : ℤ) ∣ 1 := by simpa [h] using hr.dvd
    have h2 := Int.le_of_dvd one_pos h1
    omega
  have inv_eq : c⁻¹ = c := mul_right_cancel₀ (pow_ne_zero a r_ne) (conj_eq.trans h_eq.symm)
  have c_sq : c * c = 1 := by
    rw [← inv_mul_cancel₀ (norm_ne_zero_iff.1 (hc.trans_ne one_ne_zero)), inv_eq]
  have c_neg : c = -1 := (mul_self_eq_one_iff.1 c_sq).resolve_left hne
  set z : ℂ := (∑ x ∈ univ.erase (0 : X), F x) / N with hz
  have sum_eq : ∑ x : X, F x = 1 + N * z := by
    rw [hz, ← add_sum_erase univ F (mem_univ 0), h_zero]
    field_simp
  have rational : r ^ b • z = (((r ^ a + r ^ b : ℤ) : ℚ) / (-(N : ℚ)) : ℚ) := by
    rw [sum_eq, c_neg] at h_eq
    push_cast [zsmul_eq_mul]
    rw [eq_div_iff (neg_ne_zero.2 hN0)]
    linear_combination h_eq
  -- Off zero `F` is constant on the orbits, whose cardinalities are multiples of `N`.
  have integral : IsIntegral ℤ z := by
    let orb (x : X) : Finset X := univ.filter (· ∈ MulAction.orbit G x)
    rw [hz, sum_div, ← sum_fiberwise_of_maps_to (g := orb) (t := image orb (univ.erase (0 : X)))
      fun _ ↦ mem_image_of_mem orb]
    refine .sum _ (forall_mem_image.2 fun y hy ↦ ?_)
    have hy_ne : y ≠ 0 := ne_of_mem_erase hy
    have fibre : {x ∈ univ.erase (0 : X) | orb x = orb y} = orb y := by
      ext x
      simp only [mem_filter, mem_erase, mem_univ, and_true, true_and, orb]
      constructor
      · rintro ⟨-, hx⟩
        have hxx : x ∈ univ.filter (· ∈ MulAction.orbit G x) := by
          simp [MulAction.mem_orbit_self]
        rw [hx] at hxx
        simpa using hxx
      · intro hx
        refine ⟨?_, ?_⟩
        · rintro rfl
          obtain ⟨g, hg⟩ := hx
          apply hy_ne
          have : y = g⁻¹ • (0 : X) := by rw [← hg, inv_smul_smul]
          rw [this, h_fix]
        · have he : MulAction.orbit G x = MulAction.orbit G y := MulAction.orbit_eq_iff.2 hx
          rw [he]
    have h_const : ∀ x ∈ orb y, F x = F y := by
      intro x hx
      obtain ⟨g, rfl⟩ : x ∈ MulAction.orbit G y := by simpa [orb] using hx
      exact h_inv g y
    have h_card : (orb y).card = Nat.card (MulAction.orbit G y) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    obtain ⟨m, hm⟩ := h_orbit y hy_ne
    have fibre_sum : ∑ x ∈ orb y, F x / N = m * F y := by
      rw [← sum_div, sum_congr rfl h_const, sum_const, h_card, hm, nsmul_eq_mul]
      push_cast
      field_simp
    rw [fibre, fibre_sum]
    have hm_int : IsIntegral ℤ (m : ℂ) := by
      have h := isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (m : ℤ))
      simpa using h
    exact hm_int.mul (isIntegral (.orderOf (F y)) (h_order y).orderOf_pos)
  -- A rational algebraic integer is an integer.
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = r ^ b • z :=
    (integral.zsmul _).mem_range_ratCast_iff.1 ⟨_, rational.symm⟩
  have N_dvd : r ^ a + r ^ b = -(N : ℤ) * k := by
    apply Int.cast_injective (α := ℂ)
    push_cast [← hk] at rational ⊢
    rw [eq_div_iff (neg_ne_zero.2 hN0)] at rational
    linear_combination -rational
  -- But r ≡ 1 gives r^a + r^b ≡ 2 mod N.
  have two_mod : r ^ a + r ^ b ≡ 2 [ZMOD N] := by
    simpa using (hr.pow a).add (hr.pow b)
  have h2 : (N : ℤ) ∣ 2 := by
    have h1 : (N : ℤ) ∣ 2 - (r ^ a + r ^ b) := two_mod.dvd
    have h3 : (N : ℤ) ∣ r ^ a + r ^ b := ⟨-k, by rw [N_dvd]; ring⟩
    simpa using dvd_add h1 h3
  have := Int.le_of_dvd (by norm_num) h2
  omega

/-- The same for one permutation `T` of `X` fixing `0`: if `T ^ d` fixes a nonzero `x` only when
`N ∣ d`, the orbits of the group generated by `T` off `0` have cardinality divisible by `N`. -/
theorem eq_one_of_perm_period_dvd {X : Type*} [AddCommGroup X] [Fintype X] (T : Equiv.Perm X)
    (hT : T 0 = 0) {N : ℕ} (hN : 2 < N)
    (h_per : ∀ x : X, x ≠ 0 → ∀ d : ℕ, (T ^ d) x = x → N ∣ d)
    {F : X → ℂ} (h_inv : ∀ x : X, F (T x) = F x)
    (h_order : ∀ x : X, IsOfFinOrder (F x)) (h_zero : F 0 = 1)
    (h_real : IsSelfAdjoint (∑ x : X, F x)) {r : ℤ} (hr : r ≡ 1 [ZMOD N])
    {a b : ℕ} {c : ℂ} (hc : ‖c‖ = 1) (h_eq : c * r ^ a = (∑ x : X, F x) * r ^ b) :
    c = 1 := by
  have h_inv' : ∀ (g : Subgroup.zpowers T) (x : X), F (g • x) = F x := by
    rintro ⟨g, k, rfl⟩ x
    change F ((T ^ k) x) = F x
    induction k using Int.induction_on generalizing x with
    | zero => simp
    | succ n ih =>
      rw [zpow_add_one, Equiv.Perm.mul_apply, ih, h_inv]
    | pred n ih =>
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
      have h := h_inv (T⁻¹ x)
      have e : T (T⁻¹ x) = x := by simp
      rw [e] at h
      exact h.symm
  have h_fix : ∀ g : Subgroup.zpowers T, g • (0 : X) = 0 := by
    rintro ⟨g, k, rfl⟩
    change (T ^ k) 0 = 0
    have h1 : T⁻¹ 0 = 0 := by rw [Equiv.Perm.inv_eq_iff_eq, hT]
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hT, ih]
    | pred n ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, h1, ih]
  refine eq_one_of_orbit_card_dvd (G := Subgroup.zpowers T) h_fix hN (fun x hx ↦ ?_) h_inv'
    h_order h_zero h_real hr hc h_eq
  rw [Nat.card_congr (MulAction.orbitZPowersEquiv T x), Nat.card_zmod]
  refine h_per x hx _ ?_
  have h := Function.isPeriodicPt_minimalPeriod (T • · : X → X) x
  have e : ∀ n : ℕ, (T • · : X → X)^[n] = fun y ↦ (T ^ n) y := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      funext y
      rw [Function.iterate_succ_apply', ih, pow_succ', Equiv.Perm.mul_apply]
      rfl
  have h' := h.eq
  rw [e] at h'
  exact h'

end New
