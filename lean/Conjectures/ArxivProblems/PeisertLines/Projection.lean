import Mathlib

section Pencil

noncomputable section

namespace PeisertLines

open Finset Polynomial
open scoped Classical

variable {K : Type*} [Field K]

/-- The monic polynomial supported by the given multiset of values. -/
def imagePoly {ι : Type*} (S : Finset ι) (v : ι → K) : K[X] :=
  ∏ x ∈ S, (X - C (v x))

variable {ι : Type*} {S : Finset ι} {v : ι → K}

theorem imagePoly_monic (S : Finset ι) (v : ι → K) : (imagePoly S v).Monic :=
  monic_prod_X_sub_C v S

@[simp] theorem imagePoly_degree (S : Finset ι) (v : ι → K) :
    (imagePoly S v).natDegree = S.card := by
  unfold imagePoly
  rw [natDegree_prod_of_monic S _ (fun x _ => monic_X_sub_C (v x))]
  simp

theorem imagePoly_zero {x : ι} (hx : x ∈ S) (v : ι → K) :
    (imagePoly S v).eval (v x) = 0 := by
  rw [imagePoly, eval_prod]
  exact prod_eq_zero hx (by simp)

theorem imagePoly_dvd {P : K[X]} (hv : Set.InjOn v S)
    (h : ∀ x ∈ S, P.eval (v x) = 0) : imagePoly S v ∣ P := by
  refine Finset.prod_dvd_of_coprime (fun a ha b hb hab => ?_) (fun a ha => ?_)
  · exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hv.ne ha hb hab)).isUnit
  · exact dvd_iff_isRoot.mpr (h a ha)

theorem imagePoly_derivative {x : ι} (hx : x ∈ S) (v : ι → K) :
    (derivative (imagePoly S v)).eval (v x) = ∏ y ∈ S.erase x, (v x - v y) := by
  classical
  rw [imagePoly, derivative_prod_finset]
  change (evalRingHom (v x)) _ = _
  rw [map_sum, sum_eq_single_of_mem x hx]
  · simp
  · intro z hz hzx
    simp only [derivative_X_sub_C, mul_one, coe_evalRingHom, eval_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm hzx, hx⟩) (by simp)

theorem imagePoly_simple {x : ι} (hx : x ∈ S) (hv : Set.InjOn v S) :
    (derivative (imagePoly S v)).eval (v x) ≠ 0 := by
  rw [imagePoly_derivative hx]
  exact prod_ne_zero_iff.mpr fun y hy =>
    sub_ne_zero.mpr (hv.ne hx (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm)

/-- A polynomial vanishing on the underlying image makes up for a lost factor
in every term of the product rule, even at collisions. -/
theorem imagePoly_absorb {P : K[X]} (h : ∀ x ∈ S, P.eval (v x) = 0) :
    imagePoly S v ∣ P * derivative (imagePoly S v) := by
  classical
  rw [imagePoly, derivative_prod_finset, Finset.mul_sum]
  refine Finset.dvd_sum fun x hx => ?_
  rw [derivative_X_sub_C, mul_one, ← mul_prod_erase S _ hx]
  exact mul_dvd_mul (dvd_iff_isRoot.mpr (h x hx)) dvd_rfl

/-- In a pencil of linear forms, the coefficient of X^i in the product has
degree at most the number of factors minus i in the parameter. -/
theorem pencil_coeff (S : Finset ι) (f : ι → K[X]) (h : ∀ x, (f x).natDegree ≤ 1)
    (i : ℕ) (hi : i ≤ S.card) :
    ∃ P : K[X], P.natDegree + i ≤ S.card ∧
      ∀ t : K, P.eval t = (imagePoly S (fun x => (f x).eval t)).coeff i := by
  classical
  induction S using Finset.induction_on generalizing i with
  | empty =>
    have : i = 0 := by simpa using hi
    subst i
    exact ⟨1, by simp, by simp [imagePoly]⟩
  | @insert x S hx ih =>
    rw [card_insert_of_notMem hx] at hi ⊢
    have hx1 := h x
    by_cases top : i = S.card + 1
    · refine ⟨1, by simp [top], fun t => ?_⟩
      have htop : i = (imagePoly (insert x S) (fun y => (f y).eval t)).natDegree := by
        simp [top, hx]
      rw [htop, coeff_natDegree, (imagePoly_monic _ _).leadingCoeff, eval_one]
    obtain ⟨B, hB, hBt⟩ := ih i (by omega)
    cases i with
    | zero =>
      refine ⟨-(B * f x), ?_, fun t => ?_⟩
      · rw [natDegree_neg]
        have := natDegree_mul_le (p := B) (q := f x)
        omega
      · rw [eval_neg, eval_mul, hBt]
        simp [imagePoly, prod_insert hx, sub_mul, mul_comm]
    | succ i =>
      obtain ⟨A, hA, hAt⟩ := ih i (by omega)
      refine ⟨A - B * f x, ?_, fun t => ?_⟩
      · have := natDegree_mul_le (p := B) (q := f x)
        have := natDegree_sub_le A (B * f x)
        omega
      · rw [eval_sub, eval_mul, hBt, hAt, imagePoly, imagePoly,
          prod_insert hx, mul_comm (X - _), coeff_mul_X_sub_C]

end PeisertLines

end

end Pencil

section Projection

noncomputable section

namespace PeisertLines

open Finset Polynomial
open scoped Classical

variable {K : Type*} [Field K]

variable {q : ℕ} {S T D : Finset K} {t x y : K}

/-- Projection with kernel the direction t. -/
def project (q : ℕ) (t x : K) := t*x - x^q

def slicePoly (q : ℕ) (t : K) (S : Finset K) :=
  imagePoly S (project q t)

def full (q : ℕ) (t : K) : K[X] := X^q + C t⁻¹ * X

/-- A full set of marks and a small set of directions. -/
structure Plane (q : ℕ) (S T D : Finset K) : Prop where
  positive : 2 ≤ q
  char : (q : K) = 0
  marks : S.card = q
  size : T.card = q+1
  unit : ∀ t ∈ T, t^(q+1) = 1
  sub : D ⊆ T
  rich : 2 ≤ D.card
  few : D.card*2 ≤ q+1
  projection : ∀ t ∈ T, ∀ x ∈ S, (full q t).eval (project q t x) = 0
  used : ∀ t ∈ T, t ∈ D ↔ ¬Set.InjOn (project q t) S
  cover : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (x^q - y^q)/(x-y) ∈ T

namespace Plane

variable (B : Plane q S T D)
include B

theorem nonzero (ht : t ∈ T) : t ≠ 0 := by
  have := B.unit t ht
  rintro rfl
  simp at this

theorem derivative_full (t : K) :
    derivative (full q t) = C t⁻¹ := by
  rw [full, derivative_add, derivative_X_pow, B.char]
  simp

theorem free (ht : t ∈ T) (hd : t ∉ D) :
    slicePoly q t S = full q t := by
  have h := B.positive
  have hk : (C t⁻¹ * X).natDegree < q := by
    exact lt_of_le_of_lt (natDegree_mul_le.trans (by simp : _ ≤ 1)) h
  have hu : (full q t).Monic := monic_X_pow_add (degree_le_natDegree.trans_lt (by exact_mod_cast hk))
  have hv : Set.InjOn (project q t) S := by
    by_contra h
    exact hd ((B.used t ht).mpr h)
  have hl : (full q t).natDegree ≤ (slicePoly q t S).natDegree := by
    rw [slicePoly, imagePoly_degree, B.marks, full]
    exact (natDegree_add_le _ _).trans (max_le (by simp) hk.le)
  exact (eq_of_monic_of_dvd_of_natDegree_le (imagePoly_monic _ _) hu
    (imagePoly_dvd hv (B.projection t ht)) hl).symm

theorem gap (t : K) : (slicePoly q t S - full q t).natDegree < D.card := by
  have hr := B.rich
  have hd := B.few
  have hc := B.marks
  have hT := B.size
  have hfree : (T \ D).card = T.card - D.card := card_sdiff_of_subset B.sub
  let f : K → K[X] := fun x => X*C x - C (x^q)
  have hf : ∀ x, (f x).natDegree ≤ 1 := by
    intro x
    exact (natDegree_sub_le _ _).trans
      (max_le (natDegree_mul_le.trans (by simp)) (by simp))
  have he : ∀ (a : K) (i : ℕ), 2 ≤ i → (full q a).coeff i = if q = i then 1 else 0 := by
    intro a i hi
    have hi' : i ≠ 1 := by omega
    rw [full, coeff_add, coeff_C_mul, coeff_X, coeff_X_pow]
    rw [ite_eq_right hi'.symm, mul_zero, add_zero]
    simp only [eq_comm]
  apply lt_of_le_of_lt (b := D.card-1) _ (by omega)
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  have hg : 2 ≤ i := by omega
  rw [coeff_sub, he _ _ hg, sub_eq_zero]
  by_cases le : i ≤ q
  · obtain ⟨P, hp, hp'⟩ := pencil_coeff S f hf i (by omega)
    have harr (a : K) : P.eval a = (slicePoly q a S).coeff i := by
      change P.eval a = (imagePoly S (fun x => a*x - x^q)).coeff i
      simpa only [f, eval_sub, eval_mul, eval_X, eval_C] using hp' a
    let R : K[X] := C (if q=i then 1 else 0)
    have eq : P = R := by
      refine eq_of_natDegree_lt_card_of_eval_eq' _ _ (T \ D) ?_ ?_
      · intro a ha
        obtain ⟨ht', hd'⟩ := mem_sdiff.mp ha
        rw [harr, B.free ht' hd', he _ _ hg]
        exact eval_C.symm
      · have : R.natDegree = 0 := natDegree_C _
        omega
    rw [← harr, eq]
    exact eval_C
  · rw [ite_eq_right (by omega : q ≠ i)]
    exact coeff_eq_zero_of_natDegree_lt (by rw [slicePoly, imagePoly_degree, hc]; omega)

theorem collision (ht : t ∈ D) : slicePoly q t S - full q t ≠ 0 := by
  have ht' := B.sub ht
  intro he
  apply (B.used t ht').mp ht
  intro x hx y hy hxy
  by_contra hne
  have hd := imagePoly_derivative (S := S) hx (project q t)
  have hz : (derivative (slicePoly q t S)).eval (project q t x) = 0 := by
    rw [slicePoly, hd]
    exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm hne, hy⟩) (sub_eq_zero.mpr hxy)
  rw [sub_eq_zero.mp he, B.derivative_full, eval_C] at hz
  exact inv_ne_zero (B.nonzero ht') hz

theorem occupies (ht : t ∈ D) (hx : x ∈ S) :
    (slicePoly q t S - full q t).eval (project q t x) = 0 := by
  rw [eval_sub, B.projection t (B.sub ht) x hx, sub_zero, slicePoly]
  exact imagePoly_zero hx _

/-- The number of occupied parallel lines is strictly smaller than the number
of directions. -/
theorem fewer (ht : t ∈ D) : (S.image (project q t)).card < D.card := by
  by_contra! h
  refine B.collision ht (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
    (S.image (project q t)) ?_ ((B.gap t).trans_le h))
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact B.occupies ht hx

/-- The product rule forces a zero derivative at every occupied direction. -/
theorem flat (ht : t ∈ D) : derivative (slicePoly q t S) = 0 := by
  set H := slicePoly q t S
  set A := H - full q t
  have hl : H.natDegree = q := (imagePoly_degree _ _).trans B.marks
  have hd : A.natDegree < D.card := B.gap t
  have hk : (derivative H).natDegree < D.card := by
    have he : derivative H = derivative A + C t⁻¹ := by
      rw [show A = H - full q t from rfl, derivative_sub, B.derivative_full,
        sub_add_cancel]
    rw [he]
    refine lt_of_le_of_lt (natDegree_add_le _ _) ?_
    have := natDegree_derivative_le A
    rw [natDegree_C]
    omega
  have he : A * derivative H = 0 := by
    refine eq_zero_of_dvd_of_natDegree_lt (imagePoly_absorb (fun _ => B.occupies ht)) ?_
    have hf := B.few
    refine lt_of_le_of_lt natDegree_mul_le ?_
    change A.natDegree + (derivative H).natDegree < H.natDegree
    omega
  exact (mul_eq_zero.mp he).resolve_left (B.collision ht)

end Plane

end PeisertLines

end

end Projection

section Radial

noncomputable section

namespace PeisertLines

open Finset Polynomial
open scoped Classical

variable {K : Type*} [Field K]

variable {q : ℕ} {S T D : Finset K} {t x y : K}

def slope (q : ℕ) (x y : K) := (x^q - y^q)/(x-y)

def weight (S : Finset K) (x : K) := ∏ y ∈ S.erase x, (x-y)

def radial (q : ℕ) (S : Finset K) (x : K) :=
  C (weight S x) * imagePoly (S.erase x) (slope q x)

def others (q : ℕ) (S : Finset K) (x t : K) :=
  ((S.erase x).filter fun y => slope q x y = t).card

theorem weight_ne (S : Finset K) (x : K) : weight S x ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hy => sub_ne_zero.mpr (mem_erase.mp hy).1.symm

theorem slope_eq (h : x ≠ y) :
    slope q x y = t ↔ project q t x = project q t y := by
  rw [slope, div_eq_iff (sub_ne_zero.mpr h), project, project, mul_sub]
  constructor <;> intro e <;> linear_combination -e

theorem radial_eval (hx : x ∈ S) :
    (radial q S x).eval t = (derivative (slicePoly q t S)).eval (project q t x) := by
  rw [slicePoly, imagePoly_derivative hx, radial, eval_mul, eval_C, weight,
    imagePoly, eval_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun y hy => ?_
  have ne := sub_ne_zero.mpr (mem_erase.mp hy).1.symm
  rw [eval_sub, eval_X, eval_C, slope, project, project]
  field_simp
  ring

theorem radial_roots (q : ℕ) (S : Finset K) (x : K) :
    (radial q S x).roots = (S.erase x).val.map (slope q x) := by
  let f := slope q x
  have h1 := (imagePoly_monic (S.erase x) f).ne_zero
  rw [radial, roots_mul (mul_ne_zero (C_ne_zero.mpr (weight_ne S x)) h1), roots_C, zero_add]
  simpa only [Multiset.map_map, Function.comp_def, imagePoly, Finset.prod] using
    roots_multiset_prod_X_sub_C ((S.erase x).val.map f)

theorem radial_count (q : ℕ) (S : Finset K) (x t : K) :
    (radial q S x).roots.count t = others q S x t := by
  rw [radial_roots]
  simp only [others, Multiset.count_map, eq_comm (a := t), Finset.card, Finset.filter_val]

end PeisertLines

end

end Radial

section Uniform

noncomputable section

namespace PeisertLines

open Finset Polynomial
open scoped Classical

variable {K : Type*} [Field K]


variable {q : ℕ} {S T D : Finset K} {t x y : K}

/-- The number of marks on a line of direction t through x. -/
def population (q : ℕ) (S : Finset K) (x t : K) := others q S x t + 1

theorem population_line (hx : x ∈ S) :
    population q S x t = (S.filter fun y => project q t y = project q t x).card := by
  rw [population, others, ← card_erase_add_one (mem_filter.mpr ⟨hx, rfl⟩ :
    x ∈ S.filter fun y => project q t y = project q t x), ← filter_erase]
  congr 2
  exact filter_congr fun _ h => (slope_eq (mem_erase.mp h).1.symm).trans eq_comm

namespace Plane

variable (B : Plane q S T D)
include B

theorem slope_used (hx : x ∈ S) (hy : y ∈ S.erase x) : slope q x y ∈ D := by
  obtain ⟨hne, hy'⟩ := mem_erase.mp hy
  refine (B.used _ (B.cover x hx y hy' hne.symm)).mpr fun h => hne ?_
  exact (h hx hy' ((slope_eq hne.symm).mp rfl)).symm

theorem radial_at (hx : x ∈ S) (ht : t ∈ T) :
    (radial q S x).eval t = if t ∈ D then 0 else t⁻¹ := by
  rw [radial_eval hx]
  split
  · next h => rw [B.flat h, eval_zero]
  · next h => rw [B.free ht h, B.derivative_full, eval_C]

/-- All marks give the same polynomial of directions with multiplicity. -/
theorem uniform (hx : x ∈ S) (hy : y ∈ S) :
    radial q S x = radial q S y := by
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ T
  · intro t ht
    rw [B.radial_at hx ht, B.radial_at hy ht]
  · simp only [radial, natDegree_C_mul (weight_ne _ _), imagePoly_degree, B.size,
      card_erase_of_mem hx, card_erase_of_mem hy, B.marks]
    omega

theorem occupied (hx : x ∈ S) (t : K) :
    q = (S.image (project q t)).card * population q S x t := by
  calc
    q = ∑ z ∈ S.image (project q t), (S.filter fun y => project q t y = z).card :=
      B.marks.symm.trans (card_eq_sum_card_image _ _)
    _ = ∑ _z ∈ S.image (project q t), population q S x t := by
      refine sum_congr rfl fun z hz => ?_
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      rw [← population_line hy, population, population, ← radial_count, ← radial_count,
        B.uniform hy hx]
    _ = _ := by rw [sum_const, smul_eq_mul]

theorem weights (hx : x ∈ S) (ht : t ∈ D) :
    2 ≤ population q S x t ∧ population q S x t ∣ q := by
  have h := B.occupied hx t
  refine ⟨?_, ⟨_, h.trans (mul_comm _ _)⟩⟩
  have hlt := B.fewer ht
  have hf := B.few
  by_contra! hle
  have hl := Nat.mul_le_mul_left (S.image (project q t)).card
    (show population q S x t ≤ 1 by omega)
  rw [mul_one, ← h] at hl
  omega

theorem mass (hx : x ∈ S) : ∑ t ∈ D, population q S x t = q + D.card - 1 := by
  have ha : Set.MapsTo (slope q x) (S.erase x) D := fun _ hy => B.slope_used hx hy
  rw [show (∑ t ∈ D, population q S x t) = ∑ t ∈ D, (others q S x t + 1) from rfl,
    sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  have he : ∑ t ∈ D, others q S x t = (S.erase x).card :=
    (card_eq_sum_card_fiberwise ha).symm
  rw [he, card_erase_of_mem hx, B.marks]
  have := B.positive
  omega

theorem multiply (hx : x ∈ S) :
    radial q S x * imagePoly D id =
      C (weight S x) * ∏ t ∈ D, (X - C t) ^ population q S x t := by
  have hm : ∀ y ∈ S.erase x, slope q x y ∈ D := fun _ => B.slope_used hx
  have he : imagePoly (S.erase x) (slope q x) =
      ∏ t ∈ D, (X - C t) ^ others q S x t := by
    simpa only [prod_const, others, imagePoly] using
      (prod_fiberwise_of_maps_to' hm fun t => X - C t).symm
  rw [radial, he, mul_assoc, imagePoly, ← prod_mul_distrib]
  congr 1

theorem multiply_eval (hx : x ∈ S) (ht : t ∈ T) :
    t * (radial q S x * imagePoly D id).eval t = (imagePoly D id).eval t := by
  rw [eval_mul, B.radial_at hx ht]
  split
  · next h =>
    have he : (imagePoly D id).eval t = 0 := imagePoly_zero h id
    rw [he, mul_zero, mul_zero]
  · rw [← mul_assoc, mul_inv_cancel₀ (B.nonzero ht), one_mul]

end Plane

end PeisertLines

end

end Uniform
