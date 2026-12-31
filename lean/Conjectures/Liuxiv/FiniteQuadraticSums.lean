import Mathlib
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
  apply hu.mul_right_inj.mp
  rw [mul_zero]
  apply hr
  intro y
  rw [mul_assoc]
  exact hx y

theorem isotropic_subset (hi : isotropic ψ L) :
    (L : Set R) ⊆ orthogonal ψ L := fun _ hx => hi _ hx

variable [Fintype R]

def quadraticSum : ℂ := ∑ x : R, ψ (x ^ 2)

theorem full_vanish (hr : regular ψ) {x : R} (hx : x ≠ 0) :
    ∑ y : R, ψ (x * y) = 0 := by
  apply AddChar.sum_eq_zero_of_ne_one (ψ := ψ.mulShift x)
  intro he
  exact hx (hr x fun y => DFunLike.congr_fun he y)

omit [Fintype R] in
theorem sub_vanish [Fintype L] {x : R} (hx : x ∉ orthogonal ψ L) :
    ∑ y : L, ψ (x * y.val) = 0 := by
  let f := (ψ.mulShift x).compAddMonoidHom L.subtype
  apply AddChar.sum_eq_zero_of_ne_one (ψ := f)
  intro he
  exact hx fun y hy => DFunLike.congr_fun he ⟨y, hy⟩

theorem sum_over_ring (hr : regular ψ) [Fintype L] :
    ∑ x : R, ∑ y : L, ψ (x * y.val) = Fintype.card R := by
  classical
  rw [sum_comm, sum_eq_single (0 : L)]
  · simp
  · intro y _ hy
    simp_rw [mul_comm _ y.val]
    exact full_vanish ψ hr (fun he => hy (Subtype.ext he))
  · simp

omit [CommRing R] in
theorem sum_on (s : Set R) (f : R → ℂ) (c : ℂ)
    (hi : ∀ x ∈ s, f x = c) (ho : ∀ x ∉ s, f x = 0) :
    ∑ x, f x = s.ncard * c := by
  classical
  have he : f = fun x => if x ∈ s then c else 0 := by
    funext x
    split_ifs with h
    · exact hi x h
    · exact ho x h
  rw [he, ← sum_filter, sum_const, nsmul_eq_mul]
  congr 2
  rw [Set.ncard_eq_toFinset_card]
  congr 1
  ext x
  simp

theorem orthogonal_card (hr : regular ψ) :
    (orthogonal ψ L).ncard * Nat.card L = Nat.card R := by
  classical
  let _ := Fintype.ofFinite L
  have he := sum_on (orthogonal ψ L) (fun x => ∑ y : L, ψ (x * y.val))
    (Fintype.card L) (by
      intro x hx
      rw [sum_congr rfl (show ∀ y ∈ (univ : Finset L), ψ (x * y.val) = 1 from
        fun y _ => hx y.val y.property)]
      simp) (fun _ hx => sub_vanish ψ L hx)
  rw [sum_over_ring ψ L hr] at he
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact_mod_cast he.symm

theorem self_orthogonal (hr : regular ψ) (hi : isotropic ψ L)
    (hc : Nat.card L ^ 2 = Nat.card R) : orthogonal ψ L = (L : Set R) := by
  apply Eq.symm
  apply Set.eq_of_subset_of_ncard_le (isotropic_subset ψ L hi)
  have he := orthogonal_card ψ L hr
  rw [← hc, pow_two] at he
  exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos he).le

omit [Fintype R] in
theorem affine_sum [Fintype L] (hi : isotropic ψ L) (x : R) :
    ∑ y : L, ψ ((x+y.val)^2) = ψ (x^2) * ∑ y : L, ψ ((2*x) * y.val) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [show (x + y.val)^2 = x^2 + (2*x)*y.val + y.val*y.val by ring,
    AddChar.map_add_eq_mul, hi _ y.property _ y.property, mul_one, AddChar.map_add_eq_mul]

theorem shift_sum [Fintype L] :
    ∑ x : R, ∑ y : L, ψ ((x+y.val)^2) = Fintype.card L * quadraticSum ψ := by
  rw [sum_comm]
  have he (y : L) : ∑ x : R, ψ ((x + y.val)^2) = quadraticSum ψ :=
    Equiv.sum_comp (Equiv.addRight y.val) (fun x => ψ (x^2))
  simp_rw [he]
  simp

theorem gaussian (ht : IsUnit (2 : R)) (hr : regular ψ)
    (hi : isotropic ψ L) (hc : Nat.card L ^ 2 = Nat.card R) :
    quadraticSum ψ = (Nat.card L : ℂ) := by
  classical
  let _ := Fintype.ofFinite L
  have hi' : isotropic (ψ.mulShift 2) L := by
    intro x hx y hy
    rw [AddChar.mulShift_apply, ← mul_assoc]
    exact hi _ (by rw [two_mul]; exact L.add_mem hx hx) _ hy
  have he := self_orthogonal _ L (regular_shift ψ ht hr) hi' hc
  have hs := sum_on (L : Set R) (fun x => ∑ y : L, ψ ((x+y.val)^2)) (Fintype.card L)
    (by
      intro x hx
      rw [sum_congr rfl (show ∀ y ∈ (univ : Finset L), ψ ((x+y.val)^2) = 1 from by
        intro y _
        rw [pow_two]
        exact hi _ (L.add_mem hx y.property) _ (L.add_mem hx y.property))]
      simp) (by
      intro x hx
      rw [affine_sum ψ L hi]
      have hn : x ∉ orthogonal (ψ.mulShift 2) L := by rwa [he]
      have hz := sub_vanish _ L hn
      simp only [AddChar.mulShift_apply, ← mul_assoc] at hz
      rw [hz, mul_zero])
  rw [shift_sum, show (L : Set R).ncard = Fintype.card L from Nat.card_eq_fintype_card] at hs
  rw [Nat.card_eq_fintype_card]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') hs

theorem agree (φ : AddChar R ℂ) (M : AddSubgroup R) (ht : IsUnit (2 : R))
    (hr : regular ψ) (hs : regular φ)
    (hi : isotropic ψ L) (hj : isotropic φ M)
    (hc : Nat.card L ^ 2 = Nat.card R) (hd : Nat.card M ^ 2 = Nat.card R) :
    quadraticSum ψ = quadraticSum φ := by
  rw [gaussian ψ L ht hr hi hc, gaussian φ M ht hs hj hd,
    Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) (hc.trans hd.symm)]

section Residue

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (φ : AddChar F ℂ)

theorem square_count (ho : ringChar F ≠ 2) (x : F) :
    (↑(univ.filter (fun y : F => y^2 = x)).card : ℂ) = (quadraticChar F x : ℂ) + 1 := by
  have he := quadraticChar_card_sqrts ho x
  rw [Set.toFinset_ofPred] at he
  exact_mod_cast he

theorem by_values (ho : ringChar F ≠ 2) :
    quadraticSum φ = ∑ x, (quadraticChar F x : ℂ) * φ x + ∑ x, φ x := by
  unfold quadraticSum
  rw [← sum_fiberwise univ (fun y : F => y^2) (fun y => φ (y^2)), ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [sum_congr rfl (show ∀ y ∈ univ.filter (fun y : F => y^2 = x), φ (y^2) = φ x from
    fun _ hy => congrArg φ (mem_filter.mp hy).2), sum_const, nsmul_eq_mul,
    square_count ho, add_mul, one_mul]

theorem weight_sum (ho : ringChar F ≠ 2) (hn : φ ≠ 0) :
    quadraticSum φ = ∑ x, (quadraticChar F x : ℂ) * φ x := by
  rw [by_values φ ho, AddChar.sum_eq_zero_of_ne_one (ψ := φ) hn, add_zero]

theorem field_twist (ho : ringChar F ≠ 2) (hn : φ ≠ 0) (u : F) (hu : u ≠ 0) :
    (quadraticChar F u : ℂ) * quadraticSum (φ.mulShift u) = quadraticSum φ := by
  have hs : φ.mulShift u ≠ 0 := by
    intro he
    apply hn
    apply AddChar.ext
    intro x
    have h := DFunLike.congr_fun he (u⁻¹ * x)
    rwa [AddChar.mulShift_apply, mul_inv_cancel_left₀ hu, AddChar.zero_apply] at h
  rw [weight_sum _ ho hs, weight_sum _ ho hn, mul_sum,
    ← Equiv.sum_comp (Equiv.mulLeft₀ u hu) (fun x => (quadraticChar F x : ℂ) * φ x)]
  apply sum_congr rfl
  intro x _
  change _ = (quadraticChar F (u*x) : ℂ) * φ (u*x)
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
theorem tensor_apply (x : ∀ i, K i) : tensor f x = ∏ i, f i (x i) := rfl

def component (i : ι) : AddChar (K i) ℂ :=
  φ.compAddMonoidHom (AddMonoidHom.single K i)

omit [Fintype ι] in
theorem component_apply (i : ι) (z : K i) :
    component φ i z = φ (Pi.single i z) := rfl

theorem component_tensor (i : ι) : component (tensor f) i = f i := by
  apply AddChar.ext
  intro x
  rw [component_apply, tensor_apply, prod_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, AddChar.map_zero_eq_one]
  · simp

theorem tensor_component : tensor (component φ) = φ := by
  apply AddChar.ext
  intro x
  have he (s : Finset ι) : (∏ i ∈ s, component φ i (x i)) = φ (∑ i ∈ s, Pi.single i (x i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [prod_insert ha, sum_insert ha, AddChar.map_add_eq_mul, ih, component_apply]
  rw [tensor_apply, he, univ_sum_single]

omit [Fintype ι] in
theorem single_product (x : ∀ i, K i) (i : ι) (y : K i) :
    x * Pi.single i y = Pi.single i (x i * y) := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [Pi.single_eq_of_ne h]

omit [Fintype ι] in
theorem regular_of_components (hn : ∀ i, component φ i ≠ 0) :
    regular φ := by
  intro x hx
  funext i
  change x i = 0
  by_contra hi
  apply hn i
  apply AddChar.ext
  intro a
  have he := hx (Pi.single i ((x i)⁻¹ * a))
  rw [single_product, mul_inv_cancel_left₀ hi] at he
  exact he

omit [Fintype ι] in
theorem regular_iff : regular φ ↔ ∀ i, component φ i ≠ 0 := by
  refine ⟨?_, regular_of_components φ⟩
  intro hr i he
  have hz : Pi.single i (1 : K i) = (0 : ∀ i, K i) := by
    apply hr
    intro y
    rw [mul_comm, single_product, ← component_apply, he, AddChar.zero_apply]
  have h := congrFun hz i
  simp at h

omit [Fintype ι] [DecidableEq ι] in
theorem unit_two (ho : ∀ i, ringChar (K i) ≠ 2) : IsUnit (2 : ∀ i, K i) := by
  apply Pi.isUnit_iff.mpr
  intro i
  change IsUnit (2 : K i)
  apply isUnit_iff_ne_zero.mpr
  intro he
  have h : (1 : K i) = -1 := eq_neg_of_add_eq_zero_left (by rwa [← one_add_one_eq_two] at he)
  exact one_ne_zero ((Ring.eq_self_iff_eq_zero_of_char_ne_two (ho i)).mp h.symm)

omit [Fintype ι] in
theorem component_shift (u : ∀ i, K i) (i : ι) :
    component (φ.mulShift u) i = (component φ i).mulShift (u i) := by
  apply AddChar.ext
  intro x
  rw [component_apply, AddChar.mulShift_apply, single_product, AddChar.mulShift_apply, component_apply]

variable [∀ i, Fintype (K i)]

theorem tensor_sum : quadraticSum (tensor f) = ∏ i, quadraticSum (f i) := by
  unfold quadraticSum
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun _ _ => rfl

theorem product_sum : quadraticSum φ = ∏ i, quadraticSum (component φ i) := by
  rw [← tensor_sum, tensor_component]

variable [∀ i, DecidableEq (K i)] (u : ∀ i, K i)

theorem product_twist (ho : ∀ i, ringChar (K i) ≠ 2) (hn : ∀ i, component φ i ≠ 0)
    (hu : ∀ i, u i ≠ 0) :
    (∏ i, (quadraticChar (K i) (u i) : ℂ)) * quadraticSum (φ.mulShift u) = quadraticSum φ := by
  rw [product_sum, product_sum, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [component_shift]
  exact field_twist _ (ho i) (hn i) _ (hu i)

theorem signs (A B : AddSubgroup (∀ i, K i))
    (ho : ∀ i, ringChar (K i) ≠ 2) (hn : ∀ i, component φ i ≠ 0)
    (hu : ∀ i, u i ≠ 0) (ha : isotropic φ A) (hb : isotropic (φ.mulShift u) B)
    (hc : Nat.card A ^ 2 = Nat.card (∀ i, K i))
    (hd : Nat.card B ^ 2 = Nat.card (∀ i, K i)) :
    ∏ i, (quadraticChar (K i) (u i) : ℂ) = 1 := by
  have hr := regular_of_components φ hn
  have ht := unit_two ho
  have hs := regular_shift φ (Pi.isUnit_iff.mpr (fun i => isUnit_iff_ne_zero.mpr (hu i))) hr
  have he := product_twist φ u ho hn hu
  rw [← agree φ A _ B ht hr hs ha hb hc hd, gaussian φ A ht hr ha hc] at he
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne' : (Nat.card A : ℂ) ≠ 0)
    (he.trans (one_mul _).symm)

end Product

end Liuxiv.FiniteQuadraticSums
