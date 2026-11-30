import Lib.General.NumberTheory.CarryWeightFamily

/-!
# From the multiplier character of a torus to the arithmetic conditions on the exponents

`Lib.General.NumberTheory.CarryWeightFamily` states the multiplier character of a monomial as three arithmetic
conditions on its exponents. Here they are derived from an equality of characters of an abstract group `Γ` with
values in a commutative group `M`, tested on three kinds of elements of `Γ`:

* for each inert place `i`, an element on which the coordinate characters of that place take the values
  `ζ ^ (p ^ x)`, `ζ` of order `p ^ m + 1`, all other coordinate characters and the multiplier take the value `1`
  (a generator of the norm-one subgroup at `i`);
* for each split place `j`, an element on which the coordinate characters of the two orbits take the values
  `ξ ^ (p ^ x)` and `ξ ^ (- p ^ x)`, `ξ` of order `p ^ h - 1`, and everything else is `1`;
* one element on which the multiplier takes a value `r` of order `p - 1`, the coordinates of an inert place take
  the values `y ^ (p ^ x)` with `y ^ (p ^ m + 1) = r`, and those of a split place the values `1` and `r ^ (p ^ x)`
  (an element of norm `r` at every place).

* `New.CarryWeight.character_conditions`: if the character of the monomial is the multiplier, then
  `N i = (p ^ m i + 1) · c i`, `N j - N' j = (p ^ h j - 1) · k j` and `∑ c + ∑ N' = 1 + (p - 1) · l`.
* `New.CarryWeight.weight_family_of_character`: hence, for `p ≥ 3`, the conclusion of `weight_family`: the weight
  is `1 / (p - 1) + Z`, `Z ≥ 0`, and `Z = 0` only for a monomial at one place of weight `1 / (p - 1)`.
-/

open Finset

namespace New.CarryWeight

variable {p : ℕ}

private theorem prod_pow_pow {M : Type*} [CommMonoid M] (a : M) (p n : ℕ) (e : ℕ → ℕ) :
    ∏ x ∈ range n, (a ^ p ^ x) ^ e x = a ^ ∑ x ∈ range n, e x * p ^ x := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun x _ ↦ by rw [← pow_mul, mul_comm]

private theorem cast_sum_mul_pow (n : ℕ) (e : ℕ → ℕ) :
    ((∑ x ∈ range n, e x * p ^ x : ℕ) : ℤ) = ∑ x ∈ range n, (e x : ℤ) * (p : ℤ) ^ x := by
  push_cast
  rfl

/-- **The multiplier character in arithmetic terms.** -/
theorem character_conditions (hp : 2 ≤ p) {Γ M ι κ : Type*} [Monoid Γ] [CommGroup M] [Fintype ι] [Fintype κ]
    (m : ι → ℕ) (h : κ → ℕ) (e : ι → ℕ → ℕ) (f f' : κ → ℕ → ℕ)
    (wI : ι → ℕ → Γ →* M) (wS wS' : κ → ℕ → Γ →* M) (ν : Γ →* M)
    (hχ : (∏ i, ∏ x ∈ range (2 * m i), wI i x ^ e i x) *
      ∏ j, ∏ x ∈ range (h j), (wS j x ^ f j x * wS' j x ^ f' j x) = ν)
    (gI : ι → Γ) (ζ : ι → M) (hζ : ∀ i, orderOf (ζ i) = p ^ m i + 1)
    (hgI : ∀ i x, wI i x (gI i) = ζ i ^ p ^ x) (hgI' : ∀ i i' x, i' ≠ i → wI i' x (gI i) = 1)
    (hgIS : ∀ i j x, wS j x (gI i) = 1 ∧ wS' j x (gI i) = 1) (hgIν : ∀ i, ν (gI i) = 1)
    (gS : κ → Γ) (ξ : κ → M) (hξ : ∀ j, orderOf (ξ j) = p ^ h j - 1)
    (hgS : ∀ j x, wS j x (gS j) = ξ j ^ p ^ x ∧ wS' j x (gS j) = (ξ j ^ p ^ x)⁻¹)
    (hgS' : ∀ j j' x, j' ≠ j → wS j' x (gS j) = 1 ∧ wS' j' x (gS j) = 1)
    (hgSI : ∀ j i x, wI i x (gS j) = 1) (hgSν : ∀ j, ν (gS j) = 1)
    (g0 : Γ) (r : M) (hr : orderOf r = p - 1) (y : ι → M) (hy : ∀ i, y i ^ (p ^ m i + 1) = r)
    (hg0I : ∀ i x, wI i x g0 = y i ^ p ^ x) (hg0S : ∀ j x, wS j x g0 = 1 ∧ wS' j x g0 = r ^ p ^ x)
    (hg0ν : ν g0 = r) :
    ∃ (c : ι → ℤ) (k : κ → ℤ) (l : ℤ),
      (∀ i, ∑ x ∈ range (2 * m i), (e i x : ℤ) * (p : ℤ) ^ x = ((p : ℤ) ^ m i + 1) * c i) ∧
      (∀ j, ∑ x ∈ range (h j), (f j x : ℤ) * (p : ℤ) ^ x -
        ∑ x ∈ range (h j), (f' j x : ℤ) * (p : ℤ) ^ x = ((p : ℤ) ^ h j - 1) * k j) ∧
      ∑ i, c i + ∑ j, ∑ x ∈ range (h j), (f' j x : ℤ) * (p : ℤ) ^ x = 1 + ((p : ℤ) - 1) * l := by
  classical
  -- the equality of characters at an element
  have hev : ∀ g, (∏ i, ∏ x ∈ range (2 * m i), wI i x g ^ e i x) *
      ∏ j, ∏ x ∈ range (h j), (wS j x g ^ f j x * wS' j x g ^ f' j x) = ν g := by
    intro g
    have h1 := congrArg (MonoidHom.eval g) hχ
    simpa only [map_mul, map_prod, map_pow, MonoidHom.eval_apply_apply] using h1
  -- inert places
  have hI : ∀ i, ∃ cn : ℕ, ∑ x ∈ range (2 * m i), e i x * p ^ x = (p ^ m i + 1) * cn := by
    intro i
    have h1 := hev (gI i)
    have h2 : ∏ j, ∏ x ∈ range (h j), (wS j x (gI i) ^ f j x * wS' j x (gI i) ^ f' j x) = 1 :=
      Finset.prod_eq_one fun j _ ↦ Finset.prod_eq_one fun x _ ↦ by
        rw [(hgIS i j x).1, (hgIS i j x).2, one_pow, one_pow, one_mul]
    have h3 : ∏ i', ∏ x ∈ range (2 * m i'), wI i' x (gI i) ^ e i' x =
        ∏ x ∈ range (2 * m i), wI i x (gI i) ^ e i x :=
      Finset.prod_eq_single i (fun i' _ hne ↦ Finset.prod_eq_one fun x _ ↦ by
        rw [hgI' i i' x hne, one_pow]) (fun hnot ↦ absurd (Finset.mem_univ i) hnot)
    rw [h2, mul_one, h3, hgIν, Finset.prod_congr rfl fun x _ ↦ by rw [hgI i x], prod_pow_pow] at h1
    have h4 := orderOf_dvd_of_pow_eq_one h1
    rw [hζ i] at h4
    exact h4
  choose cn hcn using hI
  -- split places
  have hS : ∀ j, ∃ kz : ℤ, ∑ x ∈ range (h j), (f j x : ℤ) * (p : ℤ) ^ x -
      ∑ x ∈ range (h j), (f' j x : ℤ) * (p : ℤ) ^ x = ((p : ℤ) ^ h j - 1) * kz := by
    intro j
    have h1 := hev (gS j)
    have h2 : ∏ i, ∏ x ∈ range (2 * m i), wI i x (gS j) ^ e i x = 1 :=
      Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun x _ ↦ by rw [hgSI j i x, one_pow]
    have h3 : ∏ j', ∏ x ∈ range (h j'), (wS j' x (gS j) ^ f j' x * wS' j' x (gS j) ^ f' j' x) =
        ∏ x ∈ range (h j), (wS j x (gS j) ^ f j x * wS' j x (gS j) ^ f' j x) :=
      Finset.prod_eq_single j (fun j' _ hne ↦ Finset.prod_eq_one fun x _ ↦ by
        rw [(hgS' j j' x hne).1, (hgS' j j' x hne).2, one_pow, one_pow, one_mul])
        (fun hnot ↦ absurd (Finset.mem_univ j) hnot)
    have h4 : ∏ x ∈ range (h j), (wS j x (gS j) ^ f j x * wS' j x (gS j) ^ f' j x) =
        ξ j ^ (∑ x ∈ range (h j), f j x * p ^ x) * (ξ j ^ (∑ x ∈ range (h j), f' j x * p ^ x))⁻¹ := by
      rw [Finset.prod_mul_distrib, ← prod_pow_pow, ← prod_pow_pow, ← Finset.prod_inv_distrib]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun x _ ↦ by rw [(hgS j x).1])
        (Finset.prod_congr rfl fun x _ ↦ by rw [(hgS j x).2, inv_pow])
    rw [h2, one_mul, h3, h4, hgSν, mul_inv_eq_one] at h1
    have h5 := (pow_eq_pow_iff_modEq.mp h1).symm
    rw [hξ j] at h5
    have h6 := (Nat.modEq_iff_dvd.mp h5)
    rw [cast_sum_mul_pow, cast_sum_mul_pow, Nat.cast_sub (Nat.one_le_pow _ _ (by omega))] at h6
    obtain ⟨kz, hkz⟩ := h6
    refine ⟨kz, ?_⟩
    rw [hkz]
    push_cast
    ring
  choose kz hkz using hS
  -- the element of norm `r`
  have h1 := hev g0
  have h2 : ∏ i, ∏ x ∈ range (2 * m i), wI i x g0 ^ e i x = r ^ ∑ i, cn i := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_congr rfl fun x _ ↦ by rw [hg0I i x], prod_pow_pow, hcn i, pow_mul, hy i]
  have h3 : ∏ j, ∏ x ∈ range (h j), (wS j x g0 ^ f j x * wS' j x g0 ^ f' j x) =
      r ^ ∑ j, ∑ x ∈ range (h j), f' j x * p ^ x := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← prod_pow_pow]
    exact Finset.prod_congr rfl fun x _ ↦ by rw [(hg0S j x).1, (hg0S j x).2, one_pow, one_mul]
  rw [h2, h3, hg0ν, ← pow_add] at h1
  have h4 : r ^ (∑ i, cn i + ∑ j, ∑ x ∈ range (h j), f' j x * p ^ x) = r ^ 1 := by rw [h1, pow_one]
  have h5 := (pow_eq_pow_iff_modEq.mp h4).symm
  rw [hr] at h5
  have h6 := Nat.modEq_iff_dvd.mp h5
  rw [Nat.cast_sub (by omega : 1 ≤ p)] at h6
  obtain ⟨l, hl⟩ := h6
  refine ⟨fun i ↦ (cn i : ℤ), kz, l, fun i ↦ ?_, hkz, ?_⟩
  · rw [← cast_sum_mul_pow, hcn i]
    push_cast
    ring
  · have h7 : ((∑ i, cn i + ∑ j, ∑ x ∈ range (h j), f' j x * p ^ x : ℕ) : ℤ) =
        ∑ i, (cn i : ℤ) + ∑ j, ∑ x ∈ range (h j), (f' j x : ℤ) * (p : ℤ) ^ x := by
      push_cast
      rfl
    rw [← h7]
    push_cast at hl ⊢
    linarith

/-- The hypotheses of `character_conditions` can be satisfied: `p = 3`, one inert place with `m = 1`, no split
place, `Γ = M` cyclic of order `8` (the group `𝔽_9ˣ`), coordinates `x ↦ x ^ (3 ^ i)`, multiplier `x ↦ x ^ 4`, and the
monomial `x_0 ^ 4` (the coupling with `a = m = 1`). -/
example : ∃ (c : Unit → ℤ) (k : Empty → ℤ) (l : ℤ),
    (∀ i : Unit, ∑ x ∈ range (2 * 1), (((fun (_ : Unit) (x : ℕ) ↦ if x = 0 then 4 else 0) i x : ℕ) : ℤ) *
      ((3 : ℕ) : ℤ) ^ x = (((3 : ℕ) : ℤ) ^ 1 + 1) * c i) ∧
    (∀ j : Empty, ∑ x ∈ range 1, (((fun (_ : Empty) (_ : ℕ) ↦ 0) j x : ℕ) : ℤ) * ((3 : ℕ) : ℤ) ^ x -
      ∑ x ∈ range 1, (((fun (_ : Empty) (_ : ℕ) ↦ 0) j x : ℕ) : ℤ) * ((3 : ℕ) : ℤ) ^ x =
        (((3 : ℕ) : ℤ) ^ 1 - 1) * k j) ∧
    ∑ i, c i + ∑ j : Empty, ∑ x ∈ range 1, (((fun (_ : Empty) (_ : ℕ) ↦ 0) j x : ℕ) : ℤ) *
      ((3 : ℕ) : ℤ) ^ x = 1 + (((3 : ℕ) : ℤ) - 1) * l := by
  have h8 : ∀ a : ℕ, orderOf (Multiplicative.ofAdd ((a : ℕ) : ZMod 8)) = 8 / Nat.gcd 8 a := fun a ↦ by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe a (by norm_num)]
  refine character_conditions (p := 3) (by norm_num) (Γ := Multiplicative (ZMod 8))
    (M := Multiplicative (ZMod 8)) (fun _ : Unit ↦ 1) (fun _ : Empty ↦ 1)
    (fun _ x ↦ if x = 0 then 4 else 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    (fun _ x ↦ powMonoidHom (3 ^ x)) (fun j _ ↦ j.elim) (fun j _ ↦ j.elim) (powMonoidHom 4) ?_
    (fun _ ↦ Multiplicative.ofAdd ((2 : ℕ) : ZMod 8)) (fun _ ↦ Multiplicative.ofAdd ((2 : ℕ) : ZMod 8))
    (fun _ ↦ by rw [h8]; rfl) (fun _ x ↦ rfl) (fun i i' _ hne ↦ absurd (Subsingleton.elim i' i) hne)
    (fun _ j _ ↦ j.elim) (fun _ ↦ by decide)
    (fun j ↦ j.elim) (fun j ↦ j.elim) (fun j ↦ j.elim) (fun j ↦ j.elim) (fun j ↦ j.elim) (fun j ↦ j.elim)
    (fun j ↦ j.elim)
    (Multiplicative.ofAdd ((1 : ℕ) : ZMod 8)) (Multiplicative.ofAdd ((4 : ℕ) : ZMod 8))
    (by rw [h8]; rfl) (fun _ ↦ Multiplicative.ofAdd ((1 : ℕ) : ZMod 8)) (fun _ ↦ by decide)
    (fun _ x ↦ rfl) (fun j ↦ j.elim) (by decide)
  ext g
  simp

/-- **The weights of a monomial with the multiplier character of a torus, `p ≥ 3`.** The hypotheses of
`character_conditions` on the characters and those of `weight_family` on the marks give the conclusion of
`weight_family`. -/
theorem weight_family_of_character (hp : 3 ≤ p) {Γ M ι κ : Type*} [Monoid Γ] [CommGroup M] [Fintype ι]
    [Fintype κ]
    (m : ι → ℕ) (hm : ∀ i, 0 < m i) (b : ι → ℕ → ℚ) (bZ : ι → ℕ → ℤ)
    (hbZ : ∀ i x, b i x = (bZ i x : ℚ)) (hb : ∀ i x, 0 ≤ bZ i x)
    (hbc : ∀ i x, b i ((x + m i) % (2 * m i)) = 1 - b i (x % (2 * m i)))
    (e : ι → ℕ → ℕ)
    (h : κ → ℕ) (hh : ∀ j, 0 < h j) (b' : κ → ℕ → ℚ) (bZ' : κ → ℕ → ℤ)
    (hbZ' : ∀ j x, b' j x = (bZ' j x : ℚ)) (hb' : ∀ j x, bZ' j x = 0 ∨ bZ' j x = 1)
    (f f' : κ → ℕ → ℕ) (hsupp : ∀ j, ∀ x < h j, bZ' j x = 0 → f j x = 0)
    (hsupp' : ∀ j, ∀ x < h j, bZ' j x = 1 → f' j x = 0)
    (wI : ι → ℕ → Γ →* M) (wS wS' : κ → ℕ → Γ →* M) (ν : Γ →* M)
    (hχ : (∏ i, ∏ x ∈ range (2 * m i), wI i x ^ e i x) *
      ∏ j, ∏ x ∈ range (h j), (wS j x ^ f j x * wS' j x ^ f' j x) = ν)
    (gI : ι → Γ) (ζ : ι → M) (hζ : ∀ i, orderOf (ζ i) = p ^ m i + 1)
    (hgI : ∀ i x, wI i x (gI i) = ζ i ^ p ^ x) (hgI' : ∀ i i' x, i' ≠ i → wI i' x (gI i) = 1)
    (hgIS : ∀ i j x, wS j x (gI i) = 1 ∧ wS' j x (gI i) = 1) (hgIν : ∀ i, ν (gI i) = 1)
    (gS : κ → Γ) (ξ : κ → M) (hξ : ∀ j, orderOf (ξ j) = p ^ h j - 1)
    (hgS : ∀ j x, wS j x (gS j) = ξ j ^ p ^ x ∧ wS' j x (gS j) = (ξ j ^ p ^ x)⁻¹)
    (hgS' : ∀ j j' x, j' ≠ j → wS j' x (gS j) = 1 ∧ wS' j' x (gS j) = 1)
    (hgSI : ∀ j i x, wI i x (gS j) = 1) (hgSν : ∀ j, ν (gS j) = 1)
    (g0 : Γ) (r : M) (hr : orderOf r = p - 1) (y : ι → M) (hy : ∀ i, y i ^ (p ^ m i + 1) = r)
    (hg0I : ∀ i x, wI i x g0 = y i ^ p ^ x) (hg0S : ∀ j x, wS j x g0 = 1 ∧ wS' j x g0 = r ^ p ^ x)
    (hg0ν : ν g0 = r) :
    ∃ Z : ℤ, 0 ≤ Z ∧
      ∑ i, ∑ x ∈ range (2 * m i), (e i x : ℚ) * radius p (2 * m i) (b i) x +
        ∑ j, (∑ x ∈ range (h j), (f j x : ℚ) * radius p (h j) (b' j) x +
          ∑ x ∈ range (h j), (f' j x : ℚ) * radius p (h j) (fun y ↦ 1 - b' j y) x) =
        1 / ((p : ℚ) - 1) + Z ∧
      (Z = 0 →
        (∃ i0, ∑ x ∈ range (2 * m i0), (e i0 x : ℚ) * radius p (2 * m i0) (b i0) x = 1 / ((p : ℚ) - 1) ∧
            (∀ i, i ≠ i0 → ∀ x < 2 * m i, e i x = 0) ∧ ∀ j, ∀ x < h j, f j x = 0 ∧ f' j x = 0) ∨
        (∃ j0, ∑ x ∈ range (h j0), (f j0 x : ℚ) * radius p (h j0) (b' j0) x +
              ∑ x ∈ range (h j0), (f' j0 x : ℚ) * radius p (h j0) (fun y ↦ 1 - b' j0 y) x =
                1 / ((p : ℚ) - 1) ∧
            (∀ i, ∀ x < 2 * m i, e i x = 0) ∧ ∀ j, j ≠ j0 → ∀ x < h j, f j x = 0 ∧ f' j x = 0)) := by
  obtain ⟨c, k, l, hN, hNs, hchar⟩ := character_conditions (by omega : 2 ≤ p) m h e f f' wI wS wS' ν hχ
    gI ζ hζ hgI hgI' hgIS hgIν gS ξ hξ hgS hgS' hgSI hgSν g0 r hr y hy hg0I hg0S hg0ν
  exact weight_family hp m hm b bZ hbZ hb hbc e c hN h hh b' bZ' hbZ' hb' f f' hsupp hsupp' k hNs l hchar

end New.CarryWeight
