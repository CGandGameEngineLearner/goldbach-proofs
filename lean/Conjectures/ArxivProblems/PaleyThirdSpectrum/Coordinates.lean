import Mathlib
import Conjectures.ArxivProblems.PaleyDensitySpectrum

/-!
# Signs and two exterior classes

Over a field of square order, take the circle and an exterior point as
coordinates. Count signs on the fixed line, keeping infinity separate.
Relate exterior adjacency and the two conjugate classes to norm fibers.
-/

noncomputable section

namespace PaleyThird

open Finset PaleyLimit PaleyNeighbors
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]
variable {q w : ℕ} {T S V : Finset K} {r x y u v z : K}

/-- A norm fiber, restricted by a single square-character test. -/
def hits (q : ℕ) (r : K) : Finset K :=
  univ.filter fun z => z * z^q = r ∧ (IsSquare (z/(1-z)) ↔ q % 4 = 3)

@[simp] theorem mem_hits : z ∈ hits q r ↔
    z * z^q = r ∧ (IsSquare (z/(1-z)) ↔ q % 4 = 3) := by
  simp [hits]

def param (q w : ℕ) (r : K) : ℕ :=
  (hits q r).card / 2 + if q % 4 = 3 ∧ r^w = 1 then 3 else 1

variable (D : Plane T q w)
include D

lemma bar_sq : IsSquare (x^q) ↔ IsSquare x := by
  rw [D.square, D.square x, D.period, eq_comm]

lemma mirror_sq : IsSquare (x-y) ↔ IsSquare (y-x) := by
  constructor <;> intro h <;> simpa using D.negative.mul h

lemma via_norm (hx : x ≠ 0) : IsSquare x ↔ (x*x^q)^w = 1 := by
  rw [D.square]
  exact (split_norm D.half hx rfl (D.period x)).2.symm

lemma test_sign (hx : x ≠ 0) : (x*x^q)^w = 1 ∨ (x*x^q)^w = -1 := by
  apply sq_eq_one_iff.mp
  rw [sq]
  exact (split_norm D.half hx rfl (D.period x)).1

lemma div_sq (hx : x ≠ 0) (hy : y ≠ 0) :
    IsSquare (x/y) ↔ (IsSquare x ↔ IsSquare y) := by
  rw [via_norm D (div_ne_zero hx hy), via_norm D hx, via_norm D hy, div_pow,
    div_mul_div_comm, div_pow, div_eq_iff (pow_ne_zero _ (mul_ne_zero hy (pow_ne_zero _ hy))),
    one_mul]
  have h : (-1 : K) ≠ 1 := by
    intro h
    exact D.two (by linear_combination -h)
  rcases test_sign D hx with h₁ | h₁ <;> rcases test_sign D hy with h₂ | h₂ <;>
    simp [h₁,h₂,h,Ne.symm h]

lemma mul_sq (hx : x ≠ 0) (hy : y ≠ 0) :
    IsSquare (x*y) ↔ (IsSquare x ↔ IsSquare y) := by
  simpa [div_inv_eq_mul] using div_sq D hx (inv_ne_zero hy)

lemma opposite_sq (hu : u ≠ u^q) :
    IsSquare (u-u^q) ↔ q % 4 = 3 := by
  rw [D.square,D.sub,D.period,← neg_sub u (u^q),neg_pow]
  have hd : (u-u^q)^(w+1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hu)
  have he : (-1:K) ≠ 1 := fun h => D.two (by linear_combination -h)
  have hh := D.half
  rcases Nat.even_or_odd (w+1) with h|h
  · have hq : q % 4 = 3 := by obtain ⟨a,ha⟩ := h; omega
    simp [h.neg_one_pow,hq]
  · have hq : q % 4 ≠ 3 := by obtain ⟨a,ha⟩ := h; omega
    rw [h.neg_one_pow]
    simp only [hq,iff_false]
    exact fun H => he (mul_right_cancel₀ hd (by rw [one_mul]; exact H.symm))

end PaleyThird

end

noncomputable section

namespace PaleyThird

open Finset PaleyLimit PaleyNeighbors
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]
variable {q w : ℕ} {T S V : Finset K} {r x y u v z : K}

open Polynomial

omit [Fintype K] in
lemma fiber_bound {m : ℕ} (hm : m ≠ 0) (s : Finset K)
    (h : ∀ x ∈ s, x^m = r) : s.card ≤ m := by
  by_contra! hlt
  have hin : Function.Injective ((↑) : ↥s → K) := Subtype.val_injective
  apply (monic_X_pow_sub_C r hm).ne_zero
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hin
  · intro t
    rw [eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
    exact h _ t.2
  · simpa only [Fintype.card_coe,natDegree_X_pow_sub_C] using hlt

omit [Fintype K] in
lemma circle_bound (s : Finset K) (h : ∀ x ∈ s, x*x^q = r) : s.card ≤ q+1 :=
  fiber_bound (r:=r) (Nat.succ_ne_zero q) s fun t ht => by rw [pow_succ', h t ht]

variable (D : Plane T q w)
include D

lemma norm_fixed (x : K) : (x*x^q)^q = x*x^q := by
  rw [mul_pow,D.period,mul_comm]

/-- Missing even a single value would force fewer than q² elements. -/
lemma onto (hr : r^q = r) : ∃ z, z*z^q = r := by
  by_contra! h
  have hm : (↑(univ : Finset K) : Set K).MapsTo (fun x => x*x^q) ↑(T.erase r) := by
    intro x _
    exact mem_erase.mpr ⟨h x, (D.fix _).mpr (norm_fixed D x)⟩
  have hh : (univ : Finset K).card ≤ ∑ _ ∈ T.erase r, (q+1) := by
    rw [card_eq_sum_card_fiberwise hm]
    exact sum_le_sum fun i _ => circle_bound (r:=i) _ fun x hx => (mem_filter.mp hx).2
  have hp := D.half
  rw [card_univ,D.order,sum_const,smul_eq_mul,card_erase_of_mem ((D.fix r).mpr hr), D.size] at hh
  nlinarith [show q - 1 + 1 = q by omega]

lemma flip (hu : u ≠ u^q) : u^q ≠ (u^q)^q := by
  rw [D.period]
  exact hu.symm

lemma turn_ne (hu : u ≠ u^q) (hx : x ∈ T) :
    (x-u^q)/(x-u) ≠ 1 := by
  intro h
  have := (div_eq_one_iff_eq (sub_ne_zero.mpr (distinct D.toBase hx hu))).mp h
  apply hu
  linear_combination this

lemma turn_inj (hu : u ≠ u^q) : Set.InjOn (fun x => (x-u^q)/(x-u)) ↑T := by
  intro x hx y hy e
  have h := (div_eq_div_iff (sub_ne_zero.mpr (distinct D.toBase hx hu))
    (sub_ne_zero.mpr (distinct D.toBase hy hu))).mp e
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (x-y)*(u-u^q) = 0 from ?_)).resolve_right (sub_ne_zero.mpr hu)
  linear_combination -h

lemma turn_norm (hu : u ≠ u^q) (hx : x ∈ T) :
    ((x-u^q)/(x-u))*((x-u^q)/(x-u))^q = 1 := by
  rw [div_pow,D.sub,D.sub,(D.fix x).mp hx,D.period]
  rw [div_mul_div_comm, mul_comm (x-u) (x-u^q)]
  exact div_self (mul_ne_zero (sub_ne_zero.mpr (distinct D.toBase hx (flip D hu)))
    (sub_ne_zero.mpr (distinct D.toBase hx hu)))

lemma signs (hu : u ≠ u^q) : (T.filter fun x => IsSquare (x-u)).card = w := by
  let f (x : K) := (x-u^q)/(x-u)
  let s := T.filter fun x => ¬IsSquare (x-u)
  have e : (T.filter fun x => IsSquare (x-u)).card + s.card = q :=
    (card_filter_add_card_filter_not (s := T) (fun x => IsSquare (x-u))).trans D.size
  have low : s.card ≤ w+1 := by
    rw [← card_image_of_injOn ((turn_inj D hu).mono
      (show (↑s : Set K) ⊆ ↑T from fun _ hx => (mem_filter.mp hx).1))]
    apply fiber_bound (r := -1) (Nat.succ_ne_zero w)
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨ht,hs⟩ := mem_filter.mp hx
    have hd := sub_ne_zero.mpr (distinct D.toBase ht hu)
    have he : (f x ^ (w+1))^2 = 1 := by
      rw [← pow_mul, show (w+1)*2 = q+1 by have := D.half; omega, pow_succ']
      exact turn_norm D hu ht
    refine (sq_eq_one_iff.mp he).resolve_left fun h => hs ((D.square _).mpr ?_)
    rw [D.sub,(D.fix _).mp ht]
    exact ((div_eq_one_iff_eq (pow_ne_zero (w+1) hd)).mp
      (by rw [← div_pow]; exact h)).symm
  have high := few_positive D.toBase hu (T.filter (fun x => IsSquare (x-u)))
    (filter_subset _ _) fun _ hx => (D.test (mem_filter.mp hx).1 _).mp (mem_filter.mp hx).2
  have := D.half
  omega

end PaleyThird

end

noncomputable section

namespace PaleyThird

open Finset PaleyLimit PaleyNeighbors
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]
variable {q w : ℕ} {T S V : Finset K} {r x y u v z : K}

/-- Two distinct exterior conjugacy classes, in a fixed order. -/
structure Pair (q : ℕ) (u v : K) : Prop where
  left : u ≠ u^q
  right : v ≠ v^q
  diff : v ≠ u
  apart : v ≠ u^q

def coord (q : ℕ) (u v : K) : K := (v-u)/(v-u^q)

variable (D : Plane T q w)
include D

lemma Pair.back (h : Pair q u v) : u ≠ v^q := by
  intro e
  exact h.apart (by rw [e,D.period])

lemma Pair.reps (h : Pair q u v) : Reps q {u,v} := by
  refine ⟨fun x _ => D.period x,?_⟩
  simp [h.left,h.back D,h.apart,h.right]

lemma Pair.swapped (h : Pair q u v) : Pair q v u :=
  ⟨h.right,h.left,h.diff.symm,h.back D⟩

omit D [Fintype K] in
lemma Pair.nz (h : Pair q u v) : coord q u v ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr h.diff) (sub_ne_zero.mpr h.apart)

omit D [Fintype K] in
lemma Pair.no (h : Pair q u v) : 1-coord q u v ≠ 0 := by
  intro he
  have := (div_eq_one_iff_eq (sub_ne_zero.mpr h.apart)).mp (sub_eq_zero.mp he).symm
  apply h.left
  linear_combination -this

lemma Pair.allowed (h : Pair q u v) :
    coord q u v*(coord q u v)^q ≠ 0 ∧ coord q u v*(coord q u v)^q ≠ 1 := by
  refine ⟨mul_ne_zero h.nz (pow_ne_zero _ h.nz),?_⟩
  intro he
  unfold coord at he
  rw [div_pow,div_mul_div_comm,div_eq_one_iff_eq
    (mul_ne_zero (sub_ne_zero.mpr h.apart) (pow_ne_zero _ (sub_ne_zero.mpr h.apart))),
    D.sub,D.sub,D.period] at he
  apply mul_ne_zero (sub_ne_zero.mpr h.right) (sub_ne_zero.mpr h.left)
  linear_combination he

lemma decode (hu : u ≠ u^q) (hz : z*z^q ≠ 0) (ho : z*z^q ≠ 1) :
    ∃ v, Pair q u v ∧ coord q u v = z := by
  have he : z ≠ 1 := by rintro rfl; simp at ho
  have hm : z ≠ 0 := left_ne_zero_of_mul hz
  let v := (u-z*u^q)/(1-z)
  have ht : v * (1-z) = u-z*u^q := div_mul_cancel₀ _ (sub_ne_zero.mpr he.symm)
  have ha : v ≠ u^q := by
    intro h
    rw [h] at ht
    apply hu
    linear_combination -ht
  have hb : v ≠ u := by
    intro h
    rw [h] at ht
    apply mul_ne_zero hm (sub_ne_zero.mpr hu)
    linear_combination -ht
  have hc : coord q u v = z := by
    apply (div_eq_iff (sub_ne_zero.mpr ha)).mpr
    linear_combination ht
  refine ⟨v,⟨hu,?_,hb,ha⟩,hc⟩
  intro h
  apply ho
  rw [← hc,coord,div_pow,D.sub,D.sub,← h,D.period,div_mul_div_comm, mul_comm (v-u^q)]
  exact div_self (mul_ne_zero (sub_ne_zero.mpr hb) (sub_ne_zero.mpr ha))

lemma sign_inf (h : Pair q u v) :
    (IsSquare (coord q u v / (1-coord q u v)) ↔ q % 4 = 3) ↔ IsSquare (v-u) := by
  have ht : coord q u v / (1-coord q u v) = (v-u)/(u-u^q) := by
    rw [div_eq_div_iff h.no (sub_ne_zero.mpr h.left),coord]
    field_simp [sub_ne_zero.mpr h.apart]
    ring
  rw [ht,div_sq D (sub_ne_zero.mpr h.diff) (sub_ne_zero.mpr h.left),opposite_sq D h.left]
  tauto

lemma cross_sign (h : Pair q u v) (ha : IsSquare (v-u)) :
    (coord q u v*(coord q u v)^q)^w = 1 ↔ IsSquare (v-u^q) := by
  rw [← via_norm D h.nz,coord, div_sq D (sub_ne_zero.mpr h.diff) (sub_ne_zero.mpr h.apart),
    iff_true_intro ha, true_iff]

end PaleyThird

end
