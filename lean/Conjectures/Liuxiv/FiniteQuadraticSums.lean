import Mathlib

/-! Finite quadratic sums for the odd-characteristic comparison in Liu, v1, p. 62.
The conductor quotient and its isotropic subgroups are inputs to this calculation. -/

noncomputable section
namespace Liuxiv.FiniteQuadraticSums
open Finset
variable {R : Type*} [CommRing R] (ψ : AddChar R ℂ) (L : AddSubgroup R)
def regular : Prop := ∀ x : R, (∀ y, ψ (x * y) = 1) → x = 0
def isotropic : Prop := ∀ x ∈ L, ∀ y ∈ L, ψ (x * y) = 1
def orthogonal : Set R := {x | ∀ y ∈ L, ψ (x * y) = 1}
theorem regular_shift {u : R} (hu : IsUnit u) (hr : regular ψ) :
    regular (ψ.mulShift u) := by
  intro x hx
  have h : u * x = 0 := hr _ fun y => by
    rw [mul_assoc]
    exact hx y
  exact hu.mul_left_cancel (h.trans (mul_zero u).symm)

theorem isotropic_subset (hi : isotropic ψ L) :
    (L : Set R) ⊆ orthogonal ψ L := by
  exact fun _ hx => hi _ hx

variable [Fintype R]
def quadraticSum : ℂ := ∑ x : R, ψ (x ^ 2)
theorem full_vanish (hr : regular ψ) {x : R} (hx : x ≠ 0) :
    ∑ y : R, ψ (x * y) = 0 := by
  change ∑ y, ψ.mulShift x y = 0
  exact AddChar.sum_eq_zero_iff_ne_zero.mpr fun h =>
    hx (hr x (AddChar.eq_zero_iff.mp h))

omit [Fintype R] in
theorem sub_vanish [Fintype L] {x : R} (hx : x ∉ orthogonal ψ L) :
    ∑ y : L, ψ (x * y.val) = 0 := by
  change ∑ y, ((ψ.mulShift x).compAddMonoidHom L.subtype) y = 0
  apply AddChar.sum_eq_zero_iff_ne_zero.mpr
  intro h
  exact hx fun y hy => AddChar.eq_zero_iff.mp h ⟨y, hy⟩

theorem sum_over_ring (hr : regular ψ) [Fintype L] :
    ∑ x : R, ∑ y : L, ψ (x * y.val) = Fintype.card R := by
  classical
  rw [sum_comm, sum_eq_single (0 : L)]
  · simp
  · intro y _ hy
    have h : y.val ≠ 0 := fun e => hy (Subtype.ext e)
    simpa only [mul_comm y.val] using full_vanish ψ hr h
  · simp

omit [CommRing R] in
theorem sum_on (s : Set R) (f : R → ℂ) (c : ℂ)
    (hi : ∀ x ∈ s, f x = c) (ho : ∀ x ∉ s, f x = 0) :
    ∑ x, f x = s.ncard * c := by
  classical
  calc
    _ = ∑ x ∈ s.toFinset, f x := by
      symm
      apply sum_subset (subset_univ _)
      exact fun x _ hx => ho x (by simpa using hx)
    _ = ∑ _x ∈ s.toFinset, c := sum_congr rfl fun x hx => hi x (by simpa using hx)
    _ = _ := by rw [sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card']

theorem orthogonal_card (hr : regular ψ) :
    (orthogonal ψ L).ncard * Nat.card L = Nat.card R := by
  classical
  have e := sum_on (orthogonal ψ L) (fun x => ∑ y : L, ψ (x * y.val))
    (Fintype.card L) (fun x hx => by
      have h : ∀ y : L, ψ (x * y.val) = 1 := fun y => hx _ y.property
      simp [h]) (fun _ hx => sub_vanish ψ L hx)
  rw [sum_over_ring ψ L hr] at e
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact_mod_cast e.symm

theorem self_orthogonal (hr : regular ψ) (hi : isotropic ψ L)
    (hc : Nat.card L ^ 2 = Nat.card R) : orthogonal ψ L = (L : Set R) := by
  have h : (orthogonal ψ L).ncard = Nat.card L :=
    Nat.eq_of_mul_eq_mul_right Nat.card_pos (by
      rw [orthogonal_card ψ L hr, ← pow_two, hc])
  exact (Set.eq_of_subset_of_ncard_le (isotropic_subset ψ L hi)
    (by rw [h]; exact le_rfl)).symm

omit [Fintype R] in
theorem affine_sum [Fintype L] (hi : isotropic ψ L) (x : R) :
    ∑ y : L, ψ ((x+y.val)^2) = ψ (x^2) * ∑ y : L, ψ ((2*x) * y.val) := by
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [add_sq, ψ.map_add_eq_mul, ψ.map_add_eq_mul, sq y.val,
    hi _ y.property _ y.property, mul_one]

theorem shift_sum [Fintype L] :
    ∑ x : R, ∑ y : L, ψ ((x+y.val)^2) = Fintype.card L * quadraticSum ψ := by
  rw [sum_comm]
  have h (y : L) : ∑ x : R, ψ ((x + y.val)^2) = quadraticSum ψ :=
    Fintype.sum_equiv (Equiv.addRight y.val) _ (fun z => ψ (z^2)) fun _ => rfl
  simp [h]

theorem gaussian (ht : IsUnit (2 : R)) (hr : regular ψ)
    (hi : isotropic ψ L) (hc : Nat.card L ^ 2 = Nat.card R) :
    quadraticSum ψ = (Nat.card L : ℂ) := by
  classical
  have hself := self_orthogonal ψ L hr hi hc
  have hsum := sum_on (L : Set R) (fun x => ∑ y : L, ψ ((x + y.val)^2))
    (Fintype.card L) (by
      intro x hx
      have h (y : L) : ψ ((x + y.val)^2) = 1 := by
        rw [sq]
        exact hi _ (L.add_mem hx y.property) _ (L.add_mem hx y.property)
      simp [h]) (by
      intro x hx
      have h : 2*x ∉ orthogonal ψ L := by
        intro h2
        apply hx
        have hm : 2*x ∈ L := by
          change 2*x ∈ (L : Set R)
          rwa [← hself]
        -- Doubling is injective on L, hence surjective by finiteness.
        have inj : Function.Injective (fun z : L => z + z) := by
          intro a b hab
          apply Subtype.ext
          apply ht.mul_left_cancel
          rw [two_mul, two_mul]
          exact congrArg Subtype.val hab
        obtain ⟨z, hz⟩ := Finite.surjective_of_injective inj ⟨2*x, hm⟩
        have hzx : z.val = x := ht.mul_left_cancel (by
          rw [two_mul]
          exact congrArg Subtype.val hz)
        exact hzx ▸ z.property
      rw [affine_sum ψ L hi, sub_vanish ψ L h, mul_zero])
  have hcard : (L : Set R).ncard = Fintype.card L := Nat.card_eq_fintype_card
  rw [shift_sum, hcard] at hsum
  rw [Nat.card_eq_fintype_card]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hsum

theorem agree (φ : AddChar R ℂ) (M : AddSubgroup R) (ht : IsUnit (2 : R))
    (hr : regular ψ) (hs : regular φ)
    (hi : isotropic ψ L) (hj : isotropic φ M)
    (hc : Nat.card L ^ 2 = Nat.card R) (hd : Nat.card M ^ 2 = Nat.card R) :
    quadraticSum ψ = quadraticSum φ := by
  rw [gaussian ψ L ht hr hi hc, gaussian φ M ht hs hj hd]
  have h : Nat.card L = Nat.card M := by
    nlinarith [hc.trans hd.symm]
  rw [h]


section Residue
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (φ : AddChar F ℂ)
theorem square_count (ho : ringChar F ≠ 2) (x : F) :
    (↑(univ.filter (fun y : F => y^2 = x)).card : ℂ) = (quadraticChar F x : ℂ) + 1 := by
  have h := quadraticChar_card_sqrts ho x
  rw [show univ.filter (fun y : F => y^2 = x) = {y : F | y^2 = x}.toFinset by
    ext y
    simp]
  exact_mod_cast h

theorem by_values (ho : ringChar F ≠ 2) :
    quadraticSum φ = ∑ x, (quadraticChar F x : ℂ) * φ x + ∑ x, φ x := by
  classical
  rw [← sum_add_distrib]
  calc
    _ = ∑ x : F, ∑ y : F, if y ^ 2 = x then φ x else 0 := by
      rw [sum_comm]
      simp [quadraticSum]
    _ = _ := by
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, square_count ho, add_mul, one_mul]

theorem weight_sum (ho : ringChar F ≠ 2) (hn : φ ≠ 0) :
    quadraticSum φ = ∑ x, (quadraticChar F x : ℂ) * φ x := by
  rw [by_values φ ho, AddChar.sum_eq_zero_iff_ne_zero.mpr hn, add_zero]

theorem field_twist (ho : ringChar F ≠ 2) (hn : φ ≠ 0) (u : F) (hu : u ≠ 0) :
    (quadraticChar F u : ℂ) * quadraticSum (φ.mulShift u) = quadraticSum φ := by
  have h : φ.mulShift u ≠ 0 := fun e =>
    hn ((φ.mulShift_unit_eq_one_iff (isUnit_iff_ne_zero.mpr hu)).mp e)
  rw [weight_sum _ ho h, weight_sum _ ho hn, mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ u hu) _ _ fun x => ?_
  change _ = (quadraticChar F (u * x) : ℂ) * φ (u * x)
  rw [map_mul, Int.cast_mul, mul_assoc, AddChar.mulShift_apply]

end Residue

section Product
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ι → Type*} [∀ i, Field (K i)]
    (f : ∀ i, AddChar (K i) ℂ) (φ : AddChar (∀ i, K i) ℂ)
def tensor (f : ∀ i, AddChar (K i) ℂ) : AddChar (∀ i, K i) ℂ where
  toFun x := ∏ i, f i (x i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by simp [AddChar.map_add_eq_mul, prod_mul_distrib]

omit [DecidableEq ι] in
theorem tensor_apply (x : ∀ i, K i) : tensor f x = ∏ i, f i (x i) := by
  rfl

def component (i : ι) : AddChar (K i) ℂ :=
  φ.compAddMonoidHom (AddMonoidHom.single K i)
omit [Fintype ι] in
theorem component_apply (i : ι) (z : K i) :
    component φ i z = φ (Pi.single i z) := by
  rfl

theorem component_tensor (i : ι) : component (tensor f) i = f i := by
  ext1 z
  rw [component_apply, tensor_apply, prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem tensor_component : tensor (component φ) = φ := by
  ext1 x
  have h (s : Finset ι) :
      ∏ i ∈ s, component φ i (x i) = φ (∑ i ∈ s, Pi.single i (x i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi, sum_insert hi, φ.map_add_eq_mul, ih, component_apply]
  have hs : ∑ i, Pi.single i (x i) = x := by
    funext j
    rw [Finset.sum_apply, sum_eq_single j]
    · simp
    · intro i _ hij
      exact Pi.single_eq_of_ne (Ne.symm hij) _
    · simp
  rw [tensor_apply, h, hs]

omit [Fintype ι] in
theorem single_product (x : ∀ i, K i) (i : ι) (y : K i) :
    x * Pi.single i y = Pi.single i (x i * y) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne hj]

omit [Fintype ι] in
theorem regular_of_components (hn : ∀ i, component φ i ≠ 0) :
    regular φ := by
  intro x hx
  funext i
  change x i = 0
  by_contra h
  apply hn i
  apply AddChar.eq_zero_iff.mpr
  intro y
  specialize hx (Pi.single i ((x i)⁻¹ * y))
  rw [single_product, mul_inv_cancel_left₀ h] at hx
  exact hx

omit [Fintype ι] in
theorem regular_iff : regular φ ↔ ∀ i, component φ i ≠ 0 := by
  refine ⟨?_, regular_of_components φ⟩
  intro hr i he
  have h : Pi.single i (1 : K i) = (0 : ∀ i, K i) := by
    apply hr
    intro y
    rw [mul_comm, single_product, mul_one, ← component_apply, he]
    rfl
  have h1 := congrFun h i
  simp at h1

omit [Fintype ι] [DecidableEq ι] in
theorem unit_two (ho : ∀ i, ringChar (K i) ≠ 2) : IsUnit (2 : ∀ i, K i) := by
  rw [Pi.isUnit_iff]
  intro i
  change IsUnit (2 : K i)
  apply isUnit_iff_ne_zero.mpr
  intro h
  apply Ring.neg_one_ne_one_of_char_ne_two (ho i)
  exact neg_eq_iff_add_eq_zero.mpr (by rw [one_add_one_eq_two]; exact h)

omit [Fintype ι] in
theorem component_shift (u : ∀ i, K i) (i : ι) :
    component (φ.mulShift u) i = (component φ i).mulShift (u i) := by
  ext1 z
  rw [component_apply, AddChar.mulShift_apply, single_product, AddChar.mulShift_apply,
    component_apply]

variable [∀ i, Fintype (K i)]
theorem tensor_sum : quadraticSum (tensor f) = ∏ i, quadraticSum (f i) := by
  simpa only [quadraticSum, tensor_apply, Pi.pow_apply] using
    (Fintype.prod_sum (fun i (z : K i) => f i (z^2))).symm

theorem product_sum : quadraticSum φ = ∏ i, quadraticSum (component φ i) := by
  simpa only [tensor_component] using tensor_sum (component φ)

variable [∀ i, DecidableEq (K i)] (u : ∀ i, K i)
theorem product_twist (ho : ∀ i, ringChar (K i) ≠ 2) (hn : ∀ i, component φ i ≠ 0)
    (hu : ∀ i, u i ≠ 0) :
    (∏ i, (quadraticChar (K i) (u i) : ℂ)) * quadraticSum (φ.mulShift u) = quadraticSum φ := by
  rw [product_sum (φ.mulShift u), product_sum φ, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [component_shift]
  exact field_twist _ (ho i) (hn i) _ (hu i)

theorem signs (A B : AddSubgroup (∀ i, K i))
    (ho : ∀ i, ringChar (K i) ≠ 2) (hn : ∀ i, component φ i ≠ 0)
    (hu : ∀ i, u i ≠ 0) (ha : isotropic φ A) (hb : isotropic (φ.mulShift u) B)
    (hc : Nat.card A ^ 2 = Nat.card (∀ i, K i))
    (hd : Nat.card B ^ 2 = Nat.card (∀ i, K i)) :
    ∏ i, (quadraticChar (K i) (u i) : ℂ) = 1 := by
  have ht := unit_two ho
  have hr := regular_of_components φ hn
  have hu' : IsUnit u := Pi.isUnit_iff.mpr fun i => isUnit_iff_ne_zero.mpr (hu i)
  have hs := regular_shift φ hu' hr
  have he := agree φ A (φ.mulShift u) B ht hr hs ha hb hc hd
  have hz : quadraticSum φ ≠ 0 := by
    rw [gaussian φ A ht hr ha hc]
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  apply mul_right_cancel₀ hz
  rw [one_mul]
  calc
    _ = (∏ i, (quadraticChar (K i) (u i) : ℂ)) * quadraticSum (φ.mulShift u) :=
      congrArg (fun z => (∏ i, (quadraticChar (K i) (u i) : ℂ)) * z) he
    _ = _ := product_twist φ u ho hn hu

end Product
end Liuxiv.FiniteQuadraticSums
