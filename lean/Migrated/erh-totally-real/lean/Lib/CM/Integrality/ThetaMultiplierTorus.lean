import Lib.CM.Integrality.ThetaMultiplierLog
import Lib.General.NumberTheory.CarryWeightTorus

/-!
# The multiplier normal form on the marked coordinates of the places above `p`, with no radius hypothesis

(Team E, thread 1200, rows B9 and B10 (i) of the second route.)

The marked coordinates above `p ≥ 3`: at an inert place `i` the positions `x < 2 · m i` of the Frobenius orbit
with mark `bZ i x = 1`; at a split place `j` the positions `x < h j`, each marked on exactly one of the two orbits
(on the first when `bZ' j x = 1`). `New.Raynaud.MarkIdx` is the type of these coordinates.

* `New.Raynaud.prod_markData`, `New.Raynaud.sum_markData`: a product (sum) over a monomial in the marked
  coordinates, written place by place with the exponent functions `expI`, `expS`, `expS'`.
* `New.Raynaud.IsInertCoupling`, `New.Raynaud.IsSplitCoupling`: the monomials `x_i ^ (p ^ a) · x_{c F^a i}` at one
  place (the shapes of `New.CarryWeight.eq_coupling_of_weight_eq`, `eq_coupling_of_weight_eq_split`).
* `New.Raynaud.characterProjection_multiplier_normalForm_of_conditions`: the normal form of
  `characterProjection_multiplier_normalForm` on these coordinates, for scales `c s · ϖ ^ a s` with
  `a s = N · (radius of s)`, the critical set any finite set containing the couplings. The hypothesis `hradius`
  is proved from the arithmetic conditions on the exponents of a monomial with the multiplier character: by
  `New.CarryWeight.weight_family` the weight is `1 / (p - 1) + Z`, and `Z = 0` only for a coupling.
* `New.Raynaud.characterProjection_multiplier_normalForm_of_torus`: the same with the arithmetic conditions
  proved from the values of the characters at three kinds of elements (`New.CarryWeight.character_conditions`).
* `New.Raynaud.characterProjection_multiplier_normalForm_of_similitudes`: the same for a group mapping onto the
  torus of similitudes of the residue fields, the characters being powers of injective characters of the residue
  fields (`New.CarryWeight.torus_character_conditions_hom`). No hypothesis on monomials, radii or elements is
  left.
-/

namespace New.Raynaud

open MvPowerSeries Finset New.CarryWeight

variable {ι κ : Type*} {m : ι → ℕ} {h : κ → ℕ} {bZ : ι → ℕ → ℤ}

/-- The marked coordinates: at an inert place `i` the positions `x < 2 · m i` with `bZ i x = 1`; at a split place
`j` the positions `x < h j` (marked on the first orbit if `bZ' j x = 1`, on the second otherwise). -/
abbrev MarkIdx (m : ι → ℕ) (h : κ → ℕ) (bZ : ι → ℕ → ℤ) : Type _ :=
  (Σ i : ι, {x : Fin (2 * m i) // bZ i x = 1}) ⊕ (Σ j : κ, Fin (h j))

/-- The exponents of a monomial at the inert place `i`, as a function of the position (zero off the marks). -/
def expI (M : MarkIdx m h bZ →₀ ℕ) (i : ι) (x : ℕ) : ℕ :=
  if hx : x < 2 * m i ∧ bZ i x = 1 then M (Sum.inl ⟨i, ⟨⟨x, hx.1⟩, hx.2⟩⟩) else 0

/-- The exponents of a monomial on the first orbit of the split place `j`. -/
def expS (bZ' : κ → ℕ → ℤ) (M : MarkIdx m h bZ →₀ ℕ) (j : κ) (x : ℕ) : ℕ :=
  if hx : x < h j then (if bZ' j x = 1 then M (Sum.inr ⟨j, ⟨x, hx⟩⟩) else 0) else 0

/-- The exponents of a monomial on the second orbit of the split place `j`. -/
def expS' (bZ' : κ → ℕ → ℤ) (M : MarkIdx m h bZ →₀ ℕ) (j : κ) (x : ℕ) : ℕ :=
  if hx : x < h j then (if bZ' j x = 1 then 0 else M (Sum.inr ⟨j, ⟨x, hx⟩⟩)) else 0

/-- Data attached to the marked coordinates from data attached to the positions of the orbits. -/
def markData {A : Type*} (bZ' : κ → ℕ → ℤ) (AI : ι → ℕ → A) (AS AS' : κ → ℕ → A) :
    MarkIdx m h bZ → A
  | Sum.inl ⟨i, x⟩ => AI i x.1.1
  | Sum.inr ⟨j, x⟩ => if bZ' j x.1 = 1 then AS j x.1 else AS' j x.1

/-- A product over a monomial in the marked coordinates, place by place. -/
@[to_additive /-- A sum over a monomial in the marked coordinates, place by place. -/]
theorem prod_markData [Fintype ι] [Fintype κ] {A : Type*} [CommMonoid A] (bZ' : κ → ℕ → ℤ)
    (AI : ι → ℕ → A) (AS AS' : κ → ℕ → A) (M : MarkIdx m h bZ →₀ ℕ) :
    M.prod (fun s e ↦ markData bZ' AI AS AS' s ^ e) =
      (∏ i, ∏ x ∈ range (2 * m i), AI i x ^ expI M i x) *
        ∏ j, ∏ x ∈ range (h j), (AS j x ^ expS bZ' M j x * AS' j x ^ expS' bZ' M j x) := by
  classical
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type, Fintype.prod_sigma,
    Fintype.prod_sigma]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Fin.prod_univ_eq_prod_range (fun x ↦ AI i x ^ expI M i x)]
    calc ∏ x : {x : Fin (2 * m i) // bZ i x = 1},
          markData bZ' AI AS AS' (Sum.inl ⟨i, x⟩) ^ M (Sum.inl ⟨i, x⟩)
        = ∏ x : {x : Fin (2 * m i) // bZ i x = 1}, AI i x.1.1 ^ expI M i x.1.1 :=
          Finset.prod_congr rfl fun x _ ↦ by
            rw [expI, dite_eq_left_of_eq_true (eq_true ⟨x.1.2, x.2⟩)]
            rfl
      _ = ∏ x ∈ univ.filter (fun x : Fin (2 * m i) ↦ bZ i x = 1), AI i x.1 ^ expI M i x.1 :=
          (Finset.prod_subtype (univ.filter fun x : Fin (2 * m i) ↦ bZ i x = 1)
            (fun x ↦ by rw [Finset.mem_filter]; exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨Finset.mem_univ _, hx⟩⟩)
            (fun x : Fin (2 * m i) ↦ AI i x.1 ^ expI M i x.1)).symm
      _ = ∏ x : Fin (2 * m i), AI i x.1 ^ expI M i x.1 :=
          Finset.prod_filter_of_ne fun x _ hx ↦ by
            by_contra hq
            exact hx (by rw [expI, dite_eq_right_of_eq_false (eq_false fun hh ↦ hq hh.2), pow_zero])
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Fin.prod_univ_eq_prod_range
      (fun x ↦ AS j x ^ expS bZ' M j x * AS' j x ^ expS' bZ' M j x)]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    by_cases hq : bZ' j x.1 = 1
    · simp [markData, expS, expS', hq, x.2]
    · simp [markData, expS, expS', hq, x.2]

/-- The radius of a marked coordinate: `New.CarryWeight.radius` of its position for the marking of its orbit. -/
noncomputable def markRadius (p : ℕ) (m : ι → ℕ) (h : κ → ℕ) (b : ι → ℕ → ℚ) (bZ : ι → ℕ → ℤ)
    (b' : κ → ℕ → ℚ) (bZ' : κ → ℕ → ℤ) : MarkIdx m h bZ → ℚ :=
  markData bZ' (fun i x ↦ radius p (2 * m i) (b i) x) (fun j x ↦ radius p (h j) (b' j) x)
    (fun j x ↦ radius p (h j) (fun y ↦ 1 - b' j y) x)

/-- A coupling at an inert place: for a marked position `x` whose `a` successors are unmarked, `1 ≤ a ≤ m`, the
monomial `X_x ^ (p ^ a) · X_{x + a + m}`, and no other coordinate. -/
def IsInertCoupling (p : ℕ) (bZ' : κ → ℕ → ℤ) (M : MarkIdx m h bZ →₀ ℕ) : Prop :=
  ∃ i0, (∃ x < 2 * m i0, ∃ a : ℕ, 1 ≤ a ∧ a ≤ m i0 ∧ bZ i0 x = 1 ∧
      (∀ s, 1 ≤ s → s ≤ a → bZ i0 ((x + s) % (2 * m i0)) = 0) ∧
      ∀ y < 2 * m i0, expI M i0 y =
        (if y = x then p ^ a else 0) + (if y = (x + a + m i0) % (2 * m i0) then 1 else 0)) ∧
    (∀ i, i ≠ i0 → ∀ y < 2 * m i, expI M i y = 0) ∧
    ∀ j, ∀ y < h j, expS bZ' M j y = 0 ∧ expS' bZ' M j y = 0

/-- A coupling at a split place: for a position `x` marked on one orbit whose `a` successors are marked on the
other, `1 ≤ a < h`, the monomial `X_x ^ (p ^ a) · X_{x + a}` across the two orbits, and no other coordinate. -/
def IsSplitCoupling (p : ℕ) (bZ' : κ → ℕ → ℤ) (M : MarkIdx m h bZ →₀ ℕ) : Prop :=
  ∃ j0, (∃ x < h j0, ∃ a : ℕ, 1 ≤ a ∧ a < h j0 ∧
      ((bZ' j0 x = 1 ∧ (∀ s, 1 ≤ s → s ≤ a → bZ' j0 ((x + s) % h j0) = 0) ∧
          ∀ y < h j0, expS bZ' M j0 y = (if y = x then p ^ a else 0) ∧
            expS' bZ' M j0 y = if y = (x + a) % h j0 then 1 else 0) ∨
        (bZ' j0 x = 0 ∧ (∀ s, 1 ≤ s → s ≤ a → bZ' j0 ((x + s) % h j0) = 1) ∧
          ∀ y < h j0, expS' bZ' M j0 y = (if y = x then p ^ a else 0) ∧
            expS bZ' M j0 y = if y = (x + a) % h j0 then 1 else 0))) ∧
    (∀ i, ∀ y < 2 * m i, expI M i y = 0) ∧
    ∀ j, j ≠ j0 → ∀ y < h j, expS bZ' M j y = 0 ∧ expS' bZ' M j y = 0

/-- The arithmetic conditions on the exponents of a monomial that express the multiplier character
(`New.CarryWeight.character_conditions`): the value at each inert place is `(p ^ m + 1) · c`, the two values at a
split place differ by a multiple of `p ^ h - 1`, and `∑ c + ∑ N' ≡ 1` modulo `p - 1`. -/
def CharConditions [Fintype ι] [Fintype κ] (p : ℕ) (bZ' : κ → ℕ → ℤ) (M : MarkIdx m h bZ →₀ ℕ) : Prop :=
  ∃ (cc : ι → ℤ) (k : κ → ℤ) (l : ℤ),
    (∀ i, ∑ x ∈ range (2 * m i), (expI M i x : ℤ) * (p : ℤ) ^ x = ((p : ℤ) ^ m i + 1) * cc i) ∧
    (∀ j, ∑ x ∈ range (h j), (expS bZ' M j x : ℤ) * (p : ℤ) ^ x -
      ∑ x ∈ range (h j), (expS' bZ' M j x : ℤ) * (p : ℤ) ^ x = ((p : ℤ) ^ h j - 1) * k j) ∧
    ∑ i, cc i + ∑ j, ∑ x ∈ range (h j), (expS' bZ' M j x : ℤ) * (p : ℤ) ^ x = 1 + ((p : ℤ) - 1) * l

/-- **The weight of a monomial with the multiplier character on the marked coordinates, `p ≥ 3`.** It is
`1 / (p - 1) + Z` with an integer `Z ≥ 0`, and `Z = 0` only for a coupling. -/
theorem exists_weight_eq_of_charConditions [Fintype ι] [Fintype κ] {p : ℕ} (hp3 : 3 ≤ p)
    (hm : ∀ i, 0 < m i) (hh : ∀ j, 0 < h j)
    (b : ι → ℕ → ℚ) (hbZ : ∀ i x, b i x = (bZ i x : ℚ)) (hb : ∀ i x, bZ i x = 0 ∨ bZ i x = 1)
    (hbc : ∀ i x, b i ((x + m i) % (2 * m i)) = 1 - b i (x % (2 * m i)))
    (b' : κ → ℕ → ℚ) (bZ' : κ → ℕ → ℤ) (hbZ' : ∀ j x, b' j x = (bZ' j x : ℚ))
    (hb' : ∀ j x, bZ' j x = 0 ∨ bZ' j x = 1) (M : MarkIdx m h bZ →₀ ℕ)
    (hcond : CharConditions p bZ' M) :
    ∃ Z : ℤ, 0 ≤ Z ∧
      M.sum (fun s e ↦ (e : ℚ) * markRadius p m h b bZ b' bZ' s) = 1 / ((p : ℚ) - 1) + Z ∧
      (Z = 0 → IsInertCoupling p bZ' M ∨ IsSplitCoupling p bZ' M) := by
  have hp2 : 2 ≤ p := by omega
  have hpQ : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
  have hlt1 : 1 / ((p : ℚ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hpos : 0 < 1 / ((p : ℚ) - 1) := one_div_pos.mpr (by linarith)
  obtain ⟨cc, k, l, hNI, hNS, hchar⟩ := hcond
  have hsuppI : ∀ i, ∀ x < 2 * m i, bZ i x = 0 → expI M i x = 0 := fun i x _ h0 ↦ by
    rw [expI, dite_eq_right_of_eq_false (eq_false fun hh ↦ by rw [h0] at hh; exact absurd hh.2 (by decide))]
  have hsupp : ∀ j, ∀ x < h j, bZ' j x = 0 → expS bZ' M j x = 0 := fun j x hx h0 ↦ by
    rw [expS, dite_eq_left_of_eq_true (eq_true hx), ite_eq_right_of_eq_false _ _ (eq_false (by rw [h0]; decide))]
  have hsupp' : ∀ j, ∀ x < h j, bZ' j x = 1 → expS' bZ' M j x = 0 := fun j x hx h1 ↦ by
    rw [expS', dite_eq_left_of_eq_true (eq_true hx), ite_eq_left_of_eq_true _ _ (eq_true h1)]
  obtain ⟨Z, hZ, hw, hZ0⟩ := weight_family hp3 m hm b bZ hbZ
    (fun i x ↦ by rcases hb i x with h0 | h0 <;> omega) hbc (expI M) cc hNI h hh b' bZ' hbZ' hb'
    (expS bZ' M) (expS' bZ' M) hsupp hsupp' k hNS l hchar
  refine ⟨Z, hZ, ?_, fun h0 ↦ ?_⟩
  · rw [← hw]
    have hsum := sum_markData bZ' (fun i x ↦ radius p (2 * m i) (b i) x)
      (fun j x ↦ radius p (h j) (b' j) x) (fun j x ↦ radius p (h j) (fun y ↦ 1 - b' j y) x) M
    simp only [nsmul_eq_mul] at hsum
    simp only [← Finset.sum_add_distrib]
    exact hsum
  · rcases hZ0 h0 with ⟨i0, hW, hoff, hoffS⟩ | ⟨j0, hW, hoffI, hoff⟩
    · exact Or.inl ⟨i0, eq_coupling_of_weight_eq hp2 (hm i0) (b i0) (bZ i0) (hbZ i0) (hb i0) (hbc i0)
        (expI M i0) (hsuppI i0) ⟨cc i0, hNI i0⟩ hW, hoff, hoffS⟩
    · have hne' : ∑ x ∈ range (h j0), (expS' bZ' M j0 x : ℤ) * (p : ℤ) ^ x ≠ 0 := by
        intro h0'
        rw [weight_eq_zero_of_sum_eq_zero hp2 (fun y ↦ 1 - b' j0 y) (expS' bZ' M j0) h0',
          add_zero] at hW
        have h1 := hNS j0
        rw [h0', sub_zero] at h1
        by_cases hf : ∑ x ∈ range (h j0), (expS bZ' M j0 x : ℤ) * (p : ℤ) ^ x = 0
        · rw [weight_eq_zero_of_sum_eq_zero hp2 (b' j0) (expS bZ' M j0) hf] at hW
          linarith
        · have h2 := one_le_weight_of_dvd hp2 (hh j0) (b' j0) (bZ' j0) (hbZ' j0) (hb' j0)
            (expS bZ' M j0) (hsupp j0) ⟨k j0, h1⟩ hf
          linarith
      have hne : ∑ x ∈ range (h j0), (expS bZ' M j0 x : ℤ) * (p : ℤ) ^ x ≠ 0 := by
        intro h0'
        rw [weight_eq_zero_of_sum_eq_zero hp2 (b' j0) (expS bZ' M j0) h0', zero_add] at hW
        have h1 := hNS j0
        rw [h0', zero_sub] at h1
        have h2 := one_le_weight_of_dvd hp2 (hh j0) (fun y ↦ 1 - b' j0 y) (fun y ↦ 1 - bZ' j0 y)
          (fun y ↦ by rw [hbZ']; push_cast; ring)
          (fun y ↦ by rcases hb' j0 y with h3 | h3 <;> omega) (expS' bZ' M j0)
          (fun x hx h3 ↦ hsupp' j0 x hx (by omega)) (dvd_neg.mp ⟨k j0, h1⟩) hne'
        linarith
      exact Or.inr ⟨j0, eq_coupling_of_weight_eq_split hp2 (hh j0) (b' j0) (bZ' j0) (hbZ' j0)
        (hb' j0) (expS bZ' M j0) (expS' bZ' M j0) (hsupp j0) (hsupp' j0) ⟨k j0, hNS j0⟩ hne hne' hW,
        hoffI, hoff⟩


/-- The exponent functions are bounded by the degree. -/
private theorem expI_le_degree (M : MarkIdx m h bZ →₀ ℕ) (i : ι) (x : ℕ) : expI M i x ≤ M.degree := by
  unfold expI
  split_ifs
  · exact Finsupp.le_degree _ M
  · exact Nat.zero_le _

private theorem expS_le_degree (bZ' : κ → ℕ → ℤ) (M : MarkIdx m h bZ →₀ ℕ) (j : κ) (x : ℕ) :
    expS bZ' M j x ≤ M.degree := by
  unfold expS
  split_ifs
  · exact Finsupp.le_degree _ M
  · exact Nat.zero_le _
  · exact Nat.zero_le _

private theorem expS'_le_degree (bZ' : κ → ℕ → ℤ) (M : MarkIdx m h bZ →₀ ℕ) (j : κ) (x : ℕ) :
    expS' bZ' M j x ≤ M.degree := by
  unfold expS'
  split_ifs
  · exact Nat.zero_le _
  · exact Finsupp.le_degree _ M
  · exact Nat.zero_le _

/-- The radius of a marked coordinate is at most `1 / (p - 1)`. -/
private theorem markRadius_le {p : ℕ} (hp : 2 ≤ p) (hm : ∀ i, 0 < m i) (hh : ∀ j, 0 < h j)
    (b : ι → ℕ → ℚ) (hbZ : ∀ i x, b i x = (bZ i x : ℚ)) (hb : ∀ i x, bZ i x = 0 ∨ bZ i x = 1)
    (b' : κ → ℕ → ℚ) (bZ' : κ → ℕ → ℤ) (hbZ' : ∀ j x, b' j x = (bZ' j x : ℚ))
    (hb' : ∀ j x, bZ' j x = 0 ∨ bZ' j x = 1) (s : MarkIdx m h bZ) :
    markRadius p m h b bZ b' bZ' s ≤ 1 / ((p : ℚ) - 1) := by
  have key : ∀ (n : ℕ), 0 < n → ∀ (β : ℕ → ℚ), (∀ k, β k ≤ 1) → ∀ x,
      radius p n β x ≤ 1 / ((p : ℚ) - 1) := by
    intro n hn β hβ x
    have h1 := radius_add_radius_compl hp hn β x
    have h2 := radius_nonneg hp n (fun k ↦ 1 - β k) (fun k ↦ sub_nonneg.2 (hβ k)) x
    linarith
  have hb1 : ∀ i x, b i x ≤ 1 := fun i x ↦ by
    rw [hbZ]
    rcases hb i x with h0 | h0 <;> rw [h0] <;> norm_num
  have hb'1 : ∀ j x, b' j x ≤ 1 := fun j x ↦ by
    rw [hbZ']
    rcases hb' j x with h0 | h0 <;> rw [h0] <;> norm_num
  have hb'0 : ∀ j x, 1 - b' j x ≤ 1 := fun j x ↦ by
    rw [hbZ']
    rcases hb' j x with h0 | h0 <;> rw [h0] <;> norm_num
  rcases s with ⟨i, x⟩ | ⟨j, x⟩
  · exact key _ (by have := hm i; omega) (b i) (hb1 i) _
  · change (if bZ' j x.1 = 1 then radius p (h j) (b' j) x.1
      else radius p (h j) (fun y ↦ 1 - b' j y) x.1) ≤ _
    split_ifs
    · exact key _ (hh j) (b' j) (hb'1 j) _
    · exact key _ (hh j) _ (hb'0 j) _

/-- **No monomial of degree two has the multiplier character, `p ≥ 3`.** Its weight is at most `2 / (p - 1)`,
which is less than `1 / (p - 1) + 1`, and a coupling has an exponent `p ^ a ≥ 3`. -/
theorem degree_ne_two_of_charConditions [Fintype ι] [Fintype κ] {p : ℕ} (hp3 : 3 ≤ p)
    (hm : ∀ i, 0 < m i) (hh : ∀ j, 0 < h j)
    (b : ι → ℕ → ℚ) (hbZ : ∀ i x, b i x = (bZ i x : ℚ)) (hb : ∀ i x, bZ i x = 0 ∨ bZ i x = 1)
    (hbc : ∀ i x, b i ((x + m i) % (2 * m i)) = 1 - b i (x % (2 * m i)))
    (b' : κ → ℕ → ℚ) (bZ' : κ → ℕ → ℤ) (hbZ' : ∀ j x, b' j x = (bZ' j x : ℚ))
    (hb' : ∀ j x, bZ' j x = 0 ∨ bZ' j x = 1) (M : MarkIdx m h bZ →₀ ℕ)
    (hcond : CharConditions p bZ' M) : M.degree ≠ 2 := by
  intro hdeg
  have hp2 : 2 ≤ p := by omega
  have hpQ : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
  have hpos : 0 < (p : ℚ) - 1 := by linarith
  obtain ⟨Z, hZ, hw, hZ0⟩ := exists_weight_eq_of_charConditions hp3 hm hh b hbZ hb hbc b' bZ' hbZ' hb' M
    hcond
  have hpow : ∀ a : ℕ, 1 ≤ a → 3 ≤ p ^ a := fun a ha ↦
    hp3.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < p) ha)
  by_cases hZ1 : Z = 0
  · rcases hZ0 hZ1 with ⟨i0, ⟨x, hx, a, ha1, -, -, -, hshape⟩, -, -⟩ | ⟨j0, ⟨x, hx, a, ha1, -, hcase⟩, -, -⟩
    · have h1 := hshape x hx
      rw [ite_eq_left rfl] at h1
      have h2 := expI_le_degree M i0 x
      have h3 := hpow a ha1
      omega
    · rcases hcase with ⟨-, -, hshape⟩ | ⟨-, -, hshape⟩
      · have h1 := (hshape x hx).1
        rw [ite_eq_left rfl] at h1
        have h2 := expS_le_degree bZ' M j0 x
        have h3 := hpow a ha1
        omega
      · have h1 := (hshape x hx).1
        rw [ite_eq_left rfl] at h1
        have h2 := expS'_le_degree bZ' M j0 x
        have h3 := hpow a ha1
        omega
  · have hZ2 : (1 : ℚ) ≤ Z := by exact_mod_cast (by omega : 1 ≤ Z)
    have hle : M.sum (fun s e ↦ (e : ℚ) * markRadius p m h b bZ b' bZ' s) ≤
        (M.degree : ℚ) * (1 / ((p : ℚ) - 1)) := by
      rw [Finsupp.sum, Finsupp.degree_apply, Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
        (markRadius_le hp2 hm hh b hbZ hb b' bZ' hbZ' hb' s) (Nat.cast_nonneg _)
    rw [hw, hdeg] at hle
    have h1 : 1 / ((p : ℚ) - 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hpos (by norm_num)]
      linarith
    push_cast at hle
    linarith

variable {R L : Type*} [CommRing R] [Field L] [CharZero L] {Γ : Type*} [Group Γ] [Fintype Γ]


/-- **From the weight of a monomial to the divisibility of the product of the scales.** Scales `c i · ϖ ^ a i`
with `a i = N · ρ i`, `p - 1 ∣ N` and `p ∣ ϖ ^ N`. A monomial `m` of weight `∑ m i · ρ i = 1 / (p - 1) + Z` with
an integer `Z ≥ 0` has product of scales `ϖ ^ (N / (p - 1)) · b`, and `p ∣ b` if `Z ≠ 0`. -/
theorem exists_prod_eq_mul_of_weight {σ R : Type*} [CommRing R] {p : ℕ} (hp : 2 ≤ p) (ϖ : R)
    {N : ℕ} (hN : (p - 1) ∣ N)
    (hϖ : (p : R) ∣ ϖ ^ N) (ρ : σ → ℚ) (a : σ → ℕ) (ha : ∀ i, (a i : ℚ) = N * ρ i) (c : σ → R)
    (m : σ →₀ ℕ) {Z : ℤ} (hZ : 0 ≤ Z)
    (hw : m.sum (fun i e ↦ (e : ℚ) * ρ i) = 1 / ((p : ℚ) - 1) + Z) :
    ∃ b : R, m.prod (fun i e ↦ (c i * ϖ ^ a i) ^ e) = ϖ ^ (N / (p - 1)) * b ∧ (Z ≠ 0 → (p : R) ∣ b) := by
  obtain ⟨q, rfl⟩ := hN
  obtain ⟨z, rfl⟩ := Int.eq_ofNat_of_zero_le hZ
  have hp1 : 0 < p - 1 := by omega
  have hpQ : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hpQ0 : (p : ℚ) - 1 ≠ 0 := by
    rw [← hpQ]
    exact_mod_cast hp1.ne'
  rw [Nat.mul_div_cancel_left _ hp1]
  -- the total exponent of `ϖ`
  have hexp : ∑ i ∈ m.support, a i * m i = q + (p - 1) * q * z := by
    have h1 : ((∑ i ∈ m.support, a i * m i : ℕ) : ℚ) =
        ((p - 1 : ℕ) * q : ℕ) * m.sum (fun i e ↦ (e : ℚ) * ρ i) := by
      rw [Finsupp.sum, Finset.mul_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_mul, ha]
      ring
    have h2 : ((∑ i ∈ m.support, a i * m i : ℕ) : ℚ) = ((q + (p - 1) * q * z : ℕ) : ℚ) := by
      rw [h1, hw]
      push_cast
      rw [hpQ]
      field_simp
    exact_mod_cast h2
  refine ⟨(∏ i ∈ m.support, c i ^ m i) * ϖ ^ ((p - 1) * q * z), ?_, fun hz ↦ ?_⟩
  · rw [Finsupp.prod]
    simp only [mul_pow, ← pow_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hexp, pow_add]
    ring
  · have hz1 : 1 ≤ z := by
      rcases Nat.eq_zero_or_pos z with h0 | h0
      · exact absurd (by rw [h0]; rfl) hz
      · exact h0
    exact Dvd.dvd.mul_left (hϖ.trans (pow_dvd_pow ϖ (Nat.le_mul_of_pos_right _ hz1))) _

end New.Raynaud
