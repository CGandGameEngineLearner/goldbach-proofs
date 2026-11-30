import Mathlib

/-!
# Finite fields with a nontrivial involution

`New.card_selfAdjoint` (`Lib.General.NumberTheory.FrobeniusOrbits`) shows that a finite field with
an involution moving a square root of `-1` has `r ^ 2` elements, `r` the number of fixed points,
and that `r ≡ 3` modulo `4`. Here the square root of `-1` is dropped: for any nontrivial involution
of a finite field `k`, of any characteristic,

* `New.card_selfAdjoint_sq`: `k` has `r ^ 2` elements;
* `New.exists_generator_star_pow`: there is a nonzero `g` such that `g ^ d` is fixed only if
  `r + 1` divides `d` (a generator of the multiplicative group): the quotient `g / star g` has
  order `r + 1`.

These are the facts about the residue field of an inert place of a CM field that the sign of the
hermitian Gauss sum needs (`New.eq_one_of_perm_period_dvd`), with no root of unity in the field.
-/

noncomputable section

namespace New

variable {k : Type*} [Field k] [StarRing k] [Finite k]

/-- The fixed points of the involution, as a subfield. -/
def starFixedSubfield (k : Type*) [Field k] [StarRing k] : Subfield k where
  carrier := {x | star x = x}
  mul_mem' {a b} ha hb := by
    change star (a * b) = a * b
    rw [star_mul', ha, hb]
  one_mem' := star_one k
  add_mem' {a b} ha hb := by
    change star (a + b) = a + b
    rw [star_add, ha, hb]
  zero_mem' := star_zero k
  neg_mem' {a} ha := by
    change star (-a) = -a
    rw [star_neg, ha]
  inv_mem' a ha := by
    change star a⁻¹ = a⁻¹
    rw [star_inv₀, ha]

omit [Finite k] in
theorem mem_starFixedSubfield {x : k} : x ∈ starFixedSubfield k ↔ star x = x := Iff.rfl

omit [Finite k] in
theorem card_starFixedSubfield :
    Nat.card (starFixedSubfield k) = Nat.card (selfAdjoint k) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by
    rw [mem_starFixedSubfield, selfAdjoint.mem_iff])

/-- A fixed point is its own power of exponent the number of fixed points. -/
theorem pow_card_selfAdjoint_of_star_eq {x : k} (hx : star x = x) :
    x ^ Nat.card (selfAdjoint k) = x := by
  have : Fintype (starFixedSubfield k) := Fintype.ofFinite _
  have h := FiniteField.pow_card (⟨x, hx⟩ : starFixedSubfield k)
  rw [← Nat.card_eq_fintype_card, card_starFixedSubfield] at h
  exact congrArg Subtype.val h

/-- The fixed field has at least two elements. -/
theorem two_le_card_selfAdjoint : 2 ≤ Nat.card (selfAdjoint k) := by
  have : Fintype (starFixedSubfield k) := Fintype.ofFinite _
  have h := Fintype.one_lt_card (α := starFixedSubfield k)
  rw [← Nat.card_eq_fintype_card, card_starFixedSubfield] at h
  exact h

omit [Finite k] in
/-- A generator of the multiplicative group is moved by a nontrivial involution. -/
theorem star_generator_ne {y : k} (hy : star y ≠ y) {g : kˣ}
    (hg : ∀ x : kˣ, x ∈ Subgroup.zpowers g) : star (g : k) ≠ g := by
  intro h
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hy (star_zero k)
  obtain ⟨n, hn⟩ := hg (Units.mk0 y hy0)
  apply hy
  have e : y = ((g ^ n : kˣ) : k) := by
    have h1 := congrArg Units.val hn
    exact h1.symm
  have hfix : ((g ^ n : kˣ) : k) ∈ starFixedSubfield k := by
    have hgm : (g : k) ∈ starFixedSubfield k := h
    rw [Units.val_zpow_eq_zpow_val]
    exact zpow_mem hgm n
  rw [e]
  exact hfix

/-- **A finite field with a nontrivial involution has `r ^ 2` elements**, `r` the number of
fixed points. -/
theorem card_selfAdjoint_sq {y : k} (hy : star y ≠ y) :
    Nat.card (selfAdjoint k) ^ 2 = Nat.card k := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  have hgne := star_generator_ne hy hg
  have hT : star ((g : k) + star (g : k)) = (g : k) + star (g : k) := by
    rw [star_add, star_star, add_comm]
  have hN : star ((g : k) * star (g : k)) = (g : k) * star (g : k) := by
    rw [star_mul', star_star, mul_comm]
  have hsq : (g : k) * g = ((g : k) + star (g : k)) * g - (g : k) * star (g : k) := by ring
  let f : selfAdjoint k × selfAdjoint k → k := fun p ↦ (p.1 : k) + (p.2 : k) * g
  have hinj : Function.Injective f := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ h
    rw [selfAdjoint.mem_iff] at ha hb ha' hb'
    change a + b * (g : k) = a' + b' * (g : k) at h
    have hb_eq : b = b' := by
      by_contra hne
      have hsub : b - b' ≠ 0 := sub_ne_zero.2 hne
      have hg_eq : (g : k) = (a' - a) * (b - b')⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ hsub]
        linear_combination h
      apply hgne
      rw [hg_eq, star_mul', star_inv₀, star_sub, star_sub, ha, hb, ha', hb']
    subst hb_eq
    have ha_eq : a = a' := by linear_combination h
    subst ha_eq
    rfl
  have hpow : ∀ n : ℕ, ∃ p : selfAdjoint k × selfAdjoint k, f p = (g : k) ^ n := by
    intro n
    induction n with
    | zero => exact ⟨(⟨1, by rw [selfAdjoint.mem_iff, star_one]⟩, 0), by simp [f]⟩
    | succ n ih =>
      obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hp⟩ := ih
      rw [selfAdjoint.mem_iff] at ha hb
      change a + b * (g : k) = (g : k) ^ n at hp
      refine ⟨(⟨-(b * ((g : k) * star (g : k))), ?_⟩,
        ⟨a + b * ((g : k) + star (g : k)), ?_⟩), ?_⟩
      · rw [selfAdjoint.mem_iff, star_neg, star_mul', hb, hN]
      · rw [selfAdjoint.mem_iff, star_add, star_mul', ha, hb, hT]
      · change -(b * ((g : k) * star (g : k))) + (a + b * ((g : k) + star (g : k))) * (g : k) =
          (g : k) ^ (n + 1)
        rw [pow_succ, ← hp]
        linear_combination b * hsq
  have hsurj : Function.Surjective f := by
    intro x
    by_cases hx : x = 0
    · exact ⟨(0, 0), by simp [f, hx]⟩
    · have hmem : Units.mk0 x hx ∈ Submonoid.powers g :=
        mem_powers_iff_mem_zpowers.2 (hg _)
      obtain ⟨n, hn⟩ := hmem
      obtain ⟨p, hp⟩ := hpow n
      refine ⟨p, hp.trans ?_⟩
      have := congrArg Units.val hn
      simpa using this
  rw [sq, ← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)

/-- **The quotient of a generator by its conjugate has order `r + 1`**: there is a nonzero `g`
such that `g ^ d` is a fixed point only if `r + 1` divides `d`, `r` the number of fixed points. -/
theorem exists_generator_star_pow {y : k} (hy : star y ≠ y) :
    ∃ g : k, g ≠ 0 ∧ ∀ d : ℕ, star (g ^ d) = g ^ d → (Nat.card (selfAdjoint k) + 1) ∣ d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  refine ⟨g, g.ne_zero, fun d hd ↦ ?_⟩
  have hcard : Nat.card (selfAdjoint k) ^ 2 = Nat.card k := card_selfAdjoint_sq hy
  have hord : orderOf g = Nat.card k - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
  have hr2 : 2 ≤ Nat.card (selfAdjoint k) := by
    have : Fintype (starFixedSubfield k) := Fintype.ofFinite _
    have h := Fintype.one_lt_card (α := starFixedSubfield k)
    rw [← Nat.card_eq_fintype_card, card_starFixedSubfield] at h
    exact h
  -- `g ^ d` is fixed, so it is its own power of exponent `r`
  have hfix := pow_card_selfAdjoint_of_star_eq hd
  obtain ⟨s, hs_eq⟩ : ∃ s, Nat.card (selfAdjoint k) = s + 1 :=
    ⟨Nat.card (selfAdjoint k) - 1, by omega⟩
  rw [hs_eq] at hcard hfix hr2 ⊢
  have hs : 0 < s := by omega
  have hpow : (g : k) ^ (d * (s + 1)) = (g : k) ^ d := by
    rw [pow_mul]
    exact hfix
  have hpow' : g ^ (d * (s + 1)) = g ^ d := Units.ext (by simpa using hpow)
  have hmod : d * (s + 1) ≡ d [MOD orderOf g] := pow_eq_pow_iff_modEq.1 hpow'
  have hle : d ≤ d * (s + 1) := Nat.le_mul_of_pos_right d (by omega)
  have hdvd : orderOf g ∣ d * (s + 1) - d := (Nat.modEq_iff_dvd' hle).1 hmod.symm
  have e1 : d * (s + 1) - d = s * d := by
    rw [Nat.mul_succ, Nat.add_sub_cancel, mul_comm]
  have e2 : orderOf g = s * (s + 1 + 1) := by
    rw [hord, ← hcard]
    have : (s + 1) ^ 2 = s * (s + 1 + 1) + 1 := by ring
    omega
  rw [e1, e2] at hdvd
  exact Nat.dvd_of_mul_dvd_mul_left hs hdvd

end New
