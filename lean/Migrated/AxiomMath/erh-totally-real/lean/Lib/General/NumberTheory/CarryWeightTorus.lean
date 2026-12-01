import Lib.General.NumberTheory.CarryWeightCharacter

/-!
# The torus of similitudes of a product of finite fields has the three kinds of elements

For a prime `p`, finite fields `kI i` with `p ^ (2 m i)` elements (the inert places) and `kS j` with `p ^ (h j)`
elements (the split places, with the algebra `kS j × kS j`), the torus of similitudes is the set of tuples
`((x i), (y j, y' j), r)` with `r ∈ 𝔽_pˣ`, `x i ^ (p ^ m i + 1) = r` and `y j · y' j = r`: units whose norm to the
totally real side is the same element of `𝔽_pˣ` at every place. Its coordinate characters, read in a common
overfield `K`, are `x i ^ (p ^ t)`, `y j ^ (p ^ t)`, `y' j ^ (p ^ t)`, and the multiplier is `r`.

* `New.CarryWeight.torus_character_conditions`: for a monoid `Γ` mapping onto the torus, a monomial in the
  coordinate characters equal to the multiplier satisfies the three arithmetic conditions of
  `Lib.General.NumberTheory.CarryWeightFamily` (`N i = (p ^ m i + 1) · c i`, `N j - N' j = (p ^ h j - 1) · k j`,
  `∑ c + ∑ N' = 1 + (p - 1) · l`). No hypothesis on elements is left: the generators of the norm-one subgroups and
  an element of norm a generator of `𝔽_pˣ` are constructed.
* `New.CarryWeight.weight_family_of_torus`: hence, for `p ≥ 3`, the weights of such a monomial are
  `1 / (p - 1) + Z`, `Z ≥ 0`, with `Z = 0` only at one place (the conclusion of `weight_family`).

The hypothesis `hπ` holds for `Γ` the torus itself (it is closed under multiplication) and for any group mapping
onto it, such as the units of `𝒪_E` prime to `p` with norm in `ℤ` reduced modulo `p`, when that reduction is onto.
-/

open Finset

namespace New.CarryWeight

/-- A finite field has a unit of order `card - 1`. -/
private theorem exists_unit_orderOf_eq (k : Type*) [Field k] [Fintype k] :
    ∃ g : kˣ, (∀ x : kˣ, x ∈ Subgroup.zpowers g) ∧ orderOf g = Fintype.card k - 1 := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  refine ⟨g, hg, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]

/-- In a cyclic group of order `a · b`, an element killed by `b` is an `a`-th power. -/
private theorem exists_pow_eq_of_pow_eq_one {C : Type*} [CommGroup C] (g : C)
    (hg : ∀ x : C, x ∈ Subgroup.zpowers g) {a b : ℕ} (hb : 0 < b) (hn : orderOf g = a * b) (z : C)
    (hz : z ^ b = 1) : ∃ w : C, w ^ a = z := by
  obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg z)
  have h1 : g ^ (t * (b : ℤ)) = 1 := by rw [zpow_mul, zpow_natCast]; exact hz
  have h2 : ((a * b : ℕ) : ℤ) ∣ t * (b : ℤ) := by
    rw [← hn]
    exact orderOf_dvd_iff_zpow_eq_one.mpr h1
  have h3 : (a : ℤ) ∣ t := by
    rw [Nat.cast_mul] at h2
    exact Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast hb.ne') h2
  obtain ⟨s, rfl⟩ := h3
  exact ⟨g ^ s, by rw [← zpow_natCast, ← zpow_mul, mul_comm]⟩

private theorem pow_two_mul_sub_one (p m : ℕ) (hp : 1 ≤ p) : p ^ (2 * m) - 1 = (p ^ m - 1) * (p ^ m + 1) := by
  have h1 : 1 ≤ p ^ m := Nat.one_le_pow _ _ hp
  have h2 : p ^ (2 * m) = p ^ m * p ^ m := by rw [two_mul, pow_add]
  obtain ⟨a, ha⟩ : ∃ a, p ^ m = a + 1 := ⟨p ^ m - 1, by omega⟩
  rw [h2, ha, Nat.add_sub_cancel]
  exact Nat.sub_eq_of_eq_add (by ring)

variable {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (kI : ι → Type) [∀ i, Field (kI i)] [∀ i, Fintype (kI i)] [∀ i, Algebra (ZMod p) (kI i)]
  (kS : κ → Type) [∀ j, Field (kS j)] [∀ j, Fintype (kS j)] [∀ j, Algebra (ZMod p) (kS j)]

/-- The torus of similitudes inside `∏ (kI i)ˣ × ∏ ((kS j)ˣ × (kS j)ˣ) × 𝔽_pˣ`. -/
def IsTorus (m : ι → ℕ) (γ : (∀ i, (kI i)ˣ) × (∀ j, (kS j)ˣ × (kS j)ˣ) × (ZMod p)ˣ) : Prop :=
  (∀ i, γ.1 i ^ (p ^ m i + 1) = Units.map (algebraMap (ZMod p) (kI i) : ZMod p →* kI i) γ.2.2) ∧
    ∀ j, (γ.2.1 j).1 * (γ.2.1 j).2 = Units.map (algebraMap (ZMod p) (kS j) : ZMod p →* kS j) γ.2.2

/-- **The multiplier character of the torus of similitudes in arithmetic terms, values in any commutative
group.** `Γ` a monoid mapping onto the torus (`hπ`), `M` a commutative group with injective homomorphisms `τI i`,
`τS j`, `τP` from the unit groups of the residue fields and of `𝔽_p`, compatible with the inclusions of `𝔽_pˣ`
(for instance the Teichmüller characters with values in the units of a field of characteristic zero, or the
inclusions into the units of a field of characteristic `p`); if the monomial with exponents `e`, `f`, `f'` in the
coordinate characters is the multiplier, the three arithmetic conditions hold. -/
theorem torus_character_conditions_hom (m : ι → ℕ) (hm : ∀ i, 0 < m i) (h : κ → ℕ)
    (hcardI : ∀ i, Fintype.card (kI i) = p ^ (2 * m i)) (hcardS : ∀ j, Fintype.card (kS j) = p ^ h j)
    {M : Type} [CommGroup M] (τI : ∀ i, (kI i)ˣ →* M) (τS : ∀ j, (kS j)ˣ →* M) (τP : (ZMod p)ˣ →* M)
    (hinjI : ∀ i, Function.Injective (τI i)) (hinjS : ∀ j, Function.Injective (τS j))
    (hinjP : Function.Injective τP)
    (hcompI : ∀ i (r : (ZMod p)ˣ),
      τI i (Units.map (algebraMap (ZMod p) (kI i) : ZMod p →* kI i) r) = τP r)
    (hcompS : ∀ j (r : (ZMod p)ˣ),
      τS j (Units.map (algebraMap (ZMod p) (kS j) : ZMod p →* kS j) r) = τP r)
    {Γ : Type} [Monoid Γ] (π : Γ →* (∀ i, (kI i)ˣ) × (∀ j, (kS j)ˣ × (kS j)ˣ) × (ZMod p)ˣ)
    (hπ : ∀ γ, IsTorus kI kS m γ → ∃ g, π g = γ)
    (e : ι → ℕ → ℕ) (f f' : κ → ℕ → ℕ)
    (wI : ι → ℕ → Γ →* M) (wS wS' : κ → ℕ → Γ →* M) (ν : Γ →* M)
    (hwI : ∀ i t g, wI i t g = τI i ((π g).1 i) ^ p ^ t)
    (hwS : ∀ j t g, wS j t g = τS j ((π g).2.1 j).1 ^ p ^ t)
    (hwS' : ∀ j t g, wS' j t g = τS j ((π g).2.1 j).2 ^ p ^ t)
    (hν : ∀ g, ν g = τP (π g).2.2)
    (hχ : (∏ i, ∏ x ∈ range (2 * m i), wI i x ^ e i x) *
      ∏ j, ∏ x ∈ range (h j), (wS j x ^ f j x * wS' j x ^ f' j x) = ν) :
    ∃ (c : ι → ℤ) (k : κ → ℤ) (l : ℤ),
      (∀ i, ∑ x ∈ range (2 * m i), (e i x : ℤ) * (p : ℤ) ^ x = ((p : ℤ) ^ m i + 1) * c i) ∧
      (∀ j, ∑ x ∈ range (h j), (f j x : ℤ) * (p : ℤ) ^ x -
        ∑ x ∈ range (h j), (f' j x : ℤ) * (p : ℤ) ^ x = ((p : ℤ) ^ h j - 1) * k j) ∧
      ∑ i, c i + ∑ j, ∑ x ∈ range (h j), (f' j x : ℤ) * (p : ℤ) ^ x = 1 + ((p : ℤ) - 1) * l := by
  classical
  have hp := (Fact.out : p.Prime)
  have hp2 : 2 ≤ p := hp.two_le
  -- generators
  have hgenI : ∀ i, ∃ g : (kI i)ˣ, (∀ x : (kI i)ˣ, x ∈ Subgroup.zpowers g) ∧
      orderOf g = (p ^ m i - 1) * (p ^ m i + 1) := fun i ↦ by
    obtain ⟨g, hg, ho⟩ := exists_unit_orderOf_eq (kI i)
    exact ⟨g, hg, by rw [ho, hcardI i, pow_two_mul_sub_one p (m i) (by omega)]⟩
  choose gI hgIgen hgIord using hgenI
  have hgenS : ∀ j, ∃ g : (kS j)ˣ, orderOf g = p ^ h j - 1 := fun j ↦ by
    obtain ⟨g, -, ho⟩ := exists_unit_orderOf_eq (kS j)
    exact ⟨g, by rw [ho, hcardS j]⟩
  choose gS hgSord using hgenS
  obtain ⟨r0, hr0gen, hr0ord⟩ := exists_unit_orderOf_eq (ZMod p)
  rw [ZMod.card] at hr0ord
  have hpm1 : ∀ i, 0 < p ^ m i - 1 := fun i ↦ by
    have : 2 ^ 1 ≤ p ^ m i := (Nat.pow_le_pow_left hp2 1).trans (Nat.pow_le_pow_right (by omega) (hm i))
    omega
  -- an element of norm `r0` at each inert place
  have hyI : ∀ i, ∃ y : (kI i)ˣ,
      y ^ (p ^ m i + 1) = Units.map (algebraMap (ZMod p) (kI i) : ZMod p →* kI i) r0 := by
    intro i
    refine exists_pow_eq_of_pow_eq_one (gI i) (hgIgen i) (hpm1 i)
      (by rw [hgIord i, mul_comm]) _ ?_
    rw [← map_pow]
    have h1 : r0 ^ (p ^ m i - 1) = 1 := by
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [hr0ord]
      have h2 : 1 ≡ p [MOD p - 1] := (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mpr dvd_rfl
      have h3 := h2.pow (m i)
      rw [one_pow] at h3
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp h3
    rw [h1, map_one]
  choose yI hyI using hyI
  -- the three kinds of elements of `Γ`
  have hI : ∀ i : ι, ∃ g : Γ, π g = (Pi.mulSingle i (gI i ^ (p ^ m i - 1)), 1, 1) := fun i ↦ by
    refine hπ _ ⟨fun i' ↦ ?_, fun j ↦ by simp⟩
    by_cases hi : i' = i
    · subst hi
      simp only [Pi.mulSingle_eq_same, map_one]
      rw [← pow_mul, ← hgIord i']
      exact pow_orderOf_eq_one _
    · simp [Pi.mulSingle_eq_of_ne hi]
  choose tI htI using hI
  have hS : ∀ j : κ, ∃ g : Γ, π g = (1, Pi.mulSingle j (gS j, (gS j)⁻¹), 1) := fun j ↦ by
    refine hπ _ ⟨fun i ↦ by simp, fun j' ↦ ?_⟩
    by_cases hj : j' = j
    · subst hj
      simp
    · simp [Pi.mulSingle_eq_of_ne hj]
  choose tS htS using hS
  obtain ⟨t0, ht0⟩ : ∃ g : Γ, π g = (fun i ↦ yI i,
      fun j ↦ (1, Units.map (algebraMap (ZMod p) (kS j) : ZMod p →* kS j) r0), r0) :=
    hπ _ ⟨fun i ↦ hyI i, fun j ↦ by simp⟩
  refine character_conditions (p := p) hp2 m h e f f' wI wS wS' ν hχ
    tI (fun i ↦ τI i (gI i ^ (p ^ m i - 1))) ?_ ?_ ?_ ?_ ?_
    tS (fun j ↦ τS j (gS j)) ?_ ?_ ?_ ?_ ?_
    t0 (τP r0) ?_
    (fun i ↦ τI i (yI i)) ?_ ?_ ?_ ?_
  · -- the order of `ζ i`
    intro i
    rw [orderOf_injective _ (hinjI i), orderOf_pow' _ (hpm1 i).ne', hgIord i,
      Nat.gcd_eq_right (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (hpm1 i)]
  · intro i x
    rw [hwI, htI]
    simp
  · intro i i' x hne
    rw [hwI, htI]
    simp [Pi.mulSingle_eq_of_ne hne]
  · intro i j x
    rw [hwS, hwS', htI]
    simp
  · intro i
    rw [hν, htI]
    simp
  · intro j
    rw [orderOf_injective _ (hinjS j), hgSord j]
  · intro j x
    rw [hwS, hwS', htS]
    simp
  · intro j j' x hne
    rw [hwS, hwS', htS]
    simp [Pi.mulSingle_eq_of_ne hne]
  · intro j i x
    rw [hwI, htS]
    simp
  · intro j
    rw [hν, htS]
    simp
  · rw [orderOf_injective _ hinjP, hr0ord]
  · intro i
    rw [← map_pow, hyI i, hcompI]
  · intro i x
    rw [hwI, ht0]
  · intro j x
    rw [hwS, hwS', ht0]
    simp [hcompS]
  · rw [hν, ht0]

/-- **The multiplier character of the torus of similitudes in arithmetic terms.** `Γ` a monoid mapping onto the
torus (`hπ`), `K` a field containing the residue fields (`φI`, `φS`); if the monomial with exponents `e`, `f`, `f'`
in the coordinate characters is the multiplier, the three arithmetic conditions hold. The case of
`torus_character_conditions_hom` with values in the units of a field of characteristic `p`. -/
theorem torus_character_conditions (m : ι → ℕ) (hm : ∀ i, 0 < m i) (h : κ → ℕ)
    (hcardI : ∀ i, Fintype.card (kI i) = p ^ (2 * m i)) (hcardS : ∀ j, Fintype.card (kS j) = p ^ h j)
    {K : Type} [Field K] [Algebra (ZMod p) K] (φI : ∀ i, kI i →+* K) (φS : ∀ j, kS j →+* K)
    {Γ : Type} [Monoid Γ] (π : Γ →* (∀ i, (kI i)ˣ) × (∀ j, (kS j)ˣ × (kS j)ˣ) × (ZMod p)ˣ)
    (hπ : ∀ γ, IsTorus kI kS m γ → ∃ g, π g = γ)
    (e : ι → ℕ → ℕ) (f f' : κ → ℕ → ℕ)
    (wI : ι → ℕ → Γ →* Kˣ) (wS wS' : κ → ℕ → Γ →* Kˣ) (ν : Γ →* Kˣ)
    (hwI : ∀ i t g, wI i t g = Units.map (φI i : kI i →* K) ((π g).1 i) ^ p ^ t)
    (hwS : ∀ j t g, wS j t g = Units.map (φS j : kS j →* K) ((π g).2.1 j).1 ^ p ^ t)
    (hwS' : ∀ j t g, wS' j t g = Units.map (φS j : kS j →* K) ((π g).2.1 j).2 ^ p ^ t)
    (hν : ∀ g, ν g = Units.map (algebraMap (ZMod p) K : ZMod p →* K) (π g).2.2)
    (hχ : (∏ i, ∏ x ∈ range (2 * m i), wI i x ^ e i x) *
      ∏ j, ∏ x ∈ range (h j), (wS j x ^ f j x * wS' j x ^ f' j x) = ν) :
    ∃ (c : ι → ℤ) (k : κ → ℤ) (l : ℤ),
      (∀ i, ∑ x ∈ range (2 * m i), (e i x : ℤ) * (p : ℤ) ^ x = ((p : ℤ) ^ m i + 1) * c i) ∧
      (∀ j, ∑ x ∈ range (h j), (f j x : ℤ) * (p : ℤ) ^ x -
        ∑ x ∈ range (h j), (f' j x : ℤ) * (p : ℤ) ^ x = ((p : ℤ) ^ h j - 1) * k j) ∧
      ∑ i, c i + ∑ j, ∑ x ∈ range (h j), (f' j x : ℤ) * (p : ℤ) ^ x = 1 + ((p : ℤ) - 1) * l :=
  torus_character_conditions_hom kI kS m hm h hcardI hcardS
    (fun i ↦ Units.map (φI i : kI i →* K)) (fun j ↦ Units.map (φS j : kS j →* K))
    (Units.map (algebraMap (ZMod p) K : ZMod p →* K))
    (fun i ↦ Units.map_injective (φI i).injective) (fun j ↦ Units.map_injective (φS j).injective)
    (Units.map_injective (algebraMap (ZMod p) K).injective)
    (fun i r ↦ by
      ext
      simp only [Units.coe_map, MonoidHom.coe_ofClass]
      exact RingHom.congr_fun (RingHom.ext_zmod ((φI i).comp (algebraMap (ZMod p) (kI i)))
        (algebraMap (ZMod p) K)) r)
    (fun j r ↦ by
      ext
      simp only [Units.coe_map, MonoidHom.coe_ofClass]
      exact RingHom.congr_fun (RingHom.ext_zmod ((φS j).comp (algebraMap (ZMod p) (kS j)))
        (algebraMap (ZMod p) K)) r)
    π hπ e f f' wI wS wS' ν hwI hwS hwS' hν hχ

/-- **The weights of the multiplier character of the torus of similitudes, `p ≥ 3`.** With the marks as in
`weight_family` and the characters of `torus_character_conditions`: the total weight of a monomial whose
character is the multiplier is `1 / (p - 1) + Z` with an integer `Z ≥ 0`, and `Z = 0` only for a monomial at one
place of weight `1 / (p - 1)`. No hypothesis on the exponents is left. -/
theorem weight_family_of_torus (hp3 : 3 ≤ p) (m : ι → ℕ) (hm : ∀ i, 0 < m i) (h : κ → ℕ) (hh : ∀ j, 0 < h j)
    (hcardI : ∀ i, Fintype.card (kI i) = p ^ (2 * m i)) (hcardS : ∀ j, Fintype.card (kS j) = p ^ h j)
    {K : Type} [Field K] [Algebra (ZMod p) K] (φI : ∀ i, kI i →+* K) (φS : ∀ j, kS j →+* K)
    {Γ : Type} [Monoid Γ] (π : Γ →* (∀ i, (kI i)ˣ) × (∀ j, (kS j)ˣ × (kS j)ˣ) × (ZMod p)ˣ)
    (hπ : ∀ γ, IsTorus kI kS m γ → ∃ g, π g = γ)
    (b : ι → ℕ → ℚ) (bZ : ι → ℕ → ℤ) (hbZ : ∀ i x, b i x = (bZ i x : ℚ)) (hb : ∀ i x, 0 ≤ bZ i x)
    (hbc : ∀ i x, b i ((x + m i) % (2 * m i)) = 1 - b i (x % (2 * m i)))
    (b' : κ → ℕ → ℚ) (bZ' : κ → ℕ → ℤ) (hbZ' : ∀ j x, b' j x = (bZ' j x : ℚ))
    (hb' : ∀ j x, bZ' j x = 0 ∨ bZ' j x = 1)
    (e : ι → ℕ → ℕ) (f f' : κ → ℕ → ℕ) (hsupp : ∀ j, ∀ x < h j, bZ' j x = 0 → f j x = 0)
    (hsupp' : ∀ j, ∀ x < h j, bZ' j x = 1 → f' j x = 0)
    (wI : ι → ℕ → Γ →* Kˣ) (wS wS' : κ → ℕ → Γ →* Kˣ) (ν : Γ →* Kˣ)
    (hwI : ∀ i t g, wI i t g = Units.map (φI i : kI i →* K) ((π g).1 i) ^ p ^ t)
    (hwS : ∀ j t g, wS j t g = Units.map (φS j : kS j →* K) ((π g).2.1 j).1 ^ p ^ t)
    (hwS' : ∀ j t g, wS' j t g = Units.map (φS j : kS j →* K) ((π g).2.1 j).2 ^ p ^ t)
    (hν : ∀ g, ν g = Units.map (algebraMap (ZMod p) K : ZMod p →* K) (π g).2.2)
    (hχ : (∏ i, ∏ x ∈ range (2 * m i), wI i x ^ e i x) *
      ∏ j, ∏ x ∈ range (h j), (wS j x ^ f j x * wS' j x ^ f' j x) = ν) :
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
  obtain ⟨c, k, l, hN, hNs, hchar⟩ := torus_character_conditions kI kS m hm h hcardI hcardS φI φS π hπ
    e f f' wI wS wS' ν hwI hwS hwS' hν hχ
  exact weight_family hp3 m hm b bZ hbZ hb hbc e c hN h hh b' bZ' hbZ' hb' f f' hsupp hsupp' k hNs l hchar


end New.CarryWeight
