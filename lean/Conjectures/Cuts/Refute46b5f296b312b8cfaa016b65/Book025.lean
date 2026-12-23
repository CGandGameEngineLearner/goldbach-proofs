import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book015
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book017
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book021
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book024
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.ViaEmbedding
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

open Polynomial Finset

variable {R α : Type*} [CommRing R]

namespace BinaryForm

theorem x (R : Type*) [CommRing R] : BinaryForm 1 (X : R[X]) 1 := by
  refine ⟨natDegree_X_le, ?_⟩
  simp

theorem y (R : Type*) [CommRing R] : BinaryForm 1 (1 : R[X]) X := by
  simp [BinaryForm, reflect_one]

theorem sub {d : ℕ} {p q a b : R[X]} (h : BinaryForm d p q) (g : BinaryForm d a b) :
    BinaryForm d (p - a) (q - b) :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.1 g.1), by rw [reflect_sub, h.2, g.2]⟩

theorem neg {d : ℕ} {p q : R[X]} (h : BinaryForm d p q) : BinaryForm d (-p) (-q) := by
  simpa using (BinaryForm.zero d).sub h

theorem nat (R : Type*) [CommRing R] (m : ℕ) : BinaryForm 0 (m : R[X]) (m : R[X]) := by
  simpa using BinaryForm.const (m : R)

theorem sign (R : Type*) [CommRing R] (m : ℕ) : BinaryForm 0 ((-1 : R[X]) ^ m) ((-1 : R[X]) ^ m) := by
  simpa using BinaryForm.const ((-1 : R) ^ m)

theorem split {d : ℕ} {p q : R[X]} (h : BinaryForm d p q) (m : ℕ) :
    p.eval 1 = (∑ i ∈ range m, p.coeff i) + ∑ i ∈ range (d + 1 - m), q.coeff i := by
  have hd := h.1
  rw [eval_eq_sum_range' (by omega : p.natDegree < m + (d + 1 - m))]
  simp only [one_pow, mul_one, sum_range_add]
  congr 1
  rw [← sum_range_reflect q.coeff]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [← h.2, coeff_reflect, revAt_le (by omega)]
  congr 1
  omega

end BinaryForm

theorem wick_form_standard (w : α → ℕ) (k l : α → α → R[X])
    (h : ∀ x y, BinaryForm (w x + w y) (k x y) (l x y)) (xs : List α) :
    BinaryForm (xs.map w).sum (wick k xs) (wick l xs) := by
  have aux (x : α) (ys : List α) (d : ℕ) (P Q : List α → R[X])
      (hp : ∀ zs : List α, zs.length + 1 = ys.length → BinaryForm (d + (zs.map w).sum) (P zs) (Q zs)) :
      BinaryForm (d + w x + (ys.map w).sum) (contract (k x) P ys) (contract (l x) Q ys) := by
    induction ys generalizing d P Q with
    | nil => exact BinaryForm.zero _
    | cons y ys ih =>
      rw [contract_cons, contract_cons, List.map_cons, List.sum_cons]
      apply BinaryForm.sub
      · rw [show d + w x + (w y + (ys.map w).sum) = w x + w y + (d + (ys.map w).sum) by omega]
        exact (h x y).mul (hp ys rfl)
      · rw [show d + w x + (w y + (ys.map w).sum) = d + w y + w x + (ys.map w).sum by omega]
        refine ih _ _ _ fun zs hz => ?_
        simpa only [List.map_cons, List.sum_cons, add_assoc] using hp (y :: zs) (by simp [hz])
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simpa using BinaryForm.const (1 : R)
    | cons x xs =>
      rw [wick_cons, wick_cons, List.map_cons, List.sum_cons, ← zero_add (w x)]
      refine aux x xs 0 _ _ fun ys hy => ?_
      rw [zero_add]
      exact ih ys.length (by simp only [List.length_cons] at hn; omega) ys rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Crossing

inductive Corner where
  | a | b | c | d
  deriving DecidableEq

abbrev Label := Corner × Mode 1

def tag (t : Corner) (xs : List (Mode 1)) : List Label := xs.map (t, ·)

def labels (a b c d : List (Mode 1)) : List Label :=
  tag .a a ++ tag .b b ++ tag .c c ++ tag .d d.reverse

variable {R : Type*} [CommRing R]

def wt (x : Mode 1) := 2 * x.2 + 1

def exponent (flip : Bool) (x : Mode 1) := if flip then x.2 else x.2 + 1

def gap (flip : Bool) (X Y : R) := if flip then X ^ 2 - Y ^ 2 else Y ^ 2 - X ^ 2

def near (R : Type*) [CommRing R] (x y : Mode 1) : R := (-1) ^ y.2 * (x.2 + y.2).choose y.2

def upper (flip : Bool) (X Y : R) : Label → Label → R
  | (.a, x), (.b, y) => Y ^ wt x * gap flip X Y ^ exponent flip y * near R x y
  | (.a, x), (.c, y) => X ^ wt x * gap flip X Y ^ exponent (!flip) y * near R x y
  | (.a, x), (.d, y) => if x = y then (X * Y) ^ wt x else 0
  | (.b, x), (.c, y) => X ^ wt x * Y ^ wt y * (if flip then -near R y x else near R x y)
  | (.b, x), (.d, y) => X ^ wt y * gap flip X Y ^ exponent flip x * y.2.choose x.2
  | (.c, x), (.d, y) => Y ^ wt y * gap flip X Y ^ exponent (!flip) x * y.2.choose x.2
  | _, _ => 0

def kernel (flip : Bool) (X Y : R) (x y : Label) := upper flip X Y x y - upper flip X Y y x

def form (flip : Bool) (X Y : R) (a b c d : List (Mode 1)) :=
  wick (kernel flip X Y) (labels a b c d)

theorem skew (flip : Bool) (X Y : R) (x y : Label) : kernel flip X Y y x = -kernel flip X Y x y :=
  (neg_sub _ _).symm

private def swap : Label → Label
  | (.b, x) => (.c, x)
  | (.c, x) => (.b, x)
  | x => x

private theorem swap_pair (X Y : R) (x y : Label) :
    kernel true Y X (swap x) (swap y) = kernel false X Y x y := by
  obtain ⟨s, x⟩ := x
  obtain ⟨t, y⟩ := y
  cases s <;> cases t <;> simp [kernel, upper, swap, gap, mul_comm]

theorem swap_form (X Y : R) (a b c d : List (Mode 1)) :
    form false X Y a b c d = (-1 : R) ^ (b.length * c.length) * form true Y X a c b d := by
  have he : (labels a b c d).map swap = tag .a a ++ tag .c b ++ tag .b c ++ tag .d d.reverse := by
    simp [labels, tag, swap, Function.comp_def]
  have e := wick_swap_blocks (skew true Y X) (tag .a a) (tag .c b) (tag .b c) (tag .d d.reverse)
  rw [← he, wick_map] at e
  simpa only [swap_pair, form, labels, tag, List.length_map] using e

variable {S : Type*} [CommRing S] (f : R →+* S)

private theorem map_upper (flip : Bool) (X Y : R) (x y : Label) :
    f (upper flip X Y x y) = upper flip (f X) (f Y) x y := by
  obtain ⟨s, x⟩ := x
  obtain ⟨t, y⟩ := y
  cases s <;> cases t <;> simp [upper, near, gap, apply_ite f]

theorem map_form (flip : Bool) (X Y : R) (a b c d : List (Mode 1)) :
    f (form flip X Y a b c d) = form flip (f X) (f Y) a b c d := by
  unfold form
  rw [wick_hom]
  simp only [kernel, map_sub, map_upper]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Crossing
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Crossing

open Polynomial

variable (R : Type*) [CommRing R]

private def degree : Label → ℕ
  | (.b, x) => 2 * (x.2 + 1)
  | (.c, x) => 2 * x.2
  | (_, x) => wt x

private theorem upper_form (u v : Label) :
    BinaryForm (degree u + degree v) (upper false (X : R[X]) 1 u v) (upper false 1 X u v) := by
  obtain ⟨s, x⟩ := u
  obtain ⟨t, y⟩ := v
  have hx := BinaryForm.x R
  have hy := BinaryForm.y R
  have hg := (hy.pow 2).sub (hx.pow 2)
  have hnear : BinaryForm 0 (near R[X] x y) (near R[X] x y) :=
    (BinaryForm.sign R y.2).mul (BinaryForm.nat R _)
  cases s <;> cases t
  case a.b =>
    simpa [degree, upper, gap, exponent] using ((hy.pow (wt x)).mul (hg.pow (y.2 + 1))).mul hnear
  case a.c =>
    simpa [degree, upper, gap, exponent] using ((hx.pow (wt x)).mul (hg.pow y.2)).mul hnear
  case a.d =>
    by_cases h : x = y
    · simpa [degree, upper, h, two_mul] using (hx.mul hy).pow (wt x)
    · simp only [upper, ite_eq_right h]
      exact BinaryForm.zero _
  case b.c =>
    have h : degree (.b, x) + degree (.c, y) = wt x + wt y := by simp [degree, wt]; omega
    rw [h]
    simpa [upper] using ((hx.pow (wt x)).mul (hy.pow (wt y))).mul hnear
  case b.d =>
    simpa [degree, upper, gap, exponent, add_comm] using
      ((hx.pow (wt y)).mul (hg.pow (x.2 + 1))).mul (BinaryForm.nat R (y.2.choose x.2))
  case c.d =>
    simpa [degree, upper, gap, exponent, add_comm] using
      ((hy.pow (wt y)).mul (hg.pow x.2)).mul (BinaryForm.nat R (y.2.choose x.2))
  all_goals exact BinaryForm.zero _

private theorem tag_degree (s : Corner) (xs : List (Mode 1)) :
    ((tag s xs).map degree).sum + (if s = .c then xs.length else 0) =
      energy xs + (if s = .b then xs.length else 0) := by
  induction xs with
  | nil => simp [tag, energy]
  | cons x xs ih =>
    cases s <;> simp [tag, energy, degree, wt, Function.comp_def] at ih ⊢ <;> omega

theorem form_degree (a b c d : List (Mode 1)) (he : b.length = c.length) :
    BinaryForm (energy a + energy b + energy c + energy d)
      (form false (X : R[X]) 1 a b c d) (form false 1 X a b c d) := by
  have h : ((labels a b c d).map degree).sum = energy a + energy b + energy c + energy d := by
    have ha := tag_degree .a a
    have hb := tag_degree .b b
    have hc := tag_degree .c c
    have hd := tag_degree .d d.reverse
    simp only [labels, List.map_append, List.sum_append]
    have : energy d.reverse = energy d := by simp [energy]
    simp [this] at ha hb hc hd
    omega
  rw [← h]
  apply wick_form_standard
  intro x y
  exact (upper_form R x y).sub (add_comm (degree y) (degree x) ▸ upper_form R y x)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Crossing
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable {R α β : Type*} [CommRing R]

private theorem isolate (k : α → α → R) (f : β → α) (h : ∀ i j, k (f i) (f j) = 0)
    (xs : List β) (ys zs : List α) (hl : xs.length = ys.length)
    (hz : ∀ i z, z ∈ zs → k (f i) z = 0) :
    wick k (xs.map f ++ ys ++ zs) = wick k (xs.map f ++ ys) * wick k zs := by
  have front (x : β) (u : List β) (v : List α) :
      wick k ((x :: u).map f ++ v) =
        (-1 : R) ^ u.length * contract (k (f x)) (fun l => wick k (u.map f ++ l)) v := by
    rw [List.map_cons, List.cons_append, wick_cons]
    exact contract_skip _ _ _ _ _ (fun _ _ _ _ => by rw [h, zero_mul])
  induction xs generalizing ys with
  | nil =>
    have : ys = [] := List.length_eq_zero_iff.mp hl.symm
    simp [this]
  | cons x xs ih =>
    rw [List.append_assoc, front, front, contract_append _ _ _ _ (hz x)]
    have eq : contract (k (f x)) (fun l => wick k (xs.map f ++ (l ++ zs))) ys =
        contract (k (f x)) (fun l => wick k zs * wick k (xs.map f ++ l)) ys := by
      apply contract_congr
      intro l he
      rw [← List.append_assoc, ih l (by simp only [List.length_cons] at hl; omega), mul_comm]
    rw [eq, contract_scale]
    ring

namespace Crossing

variable (R)

private def chart : Label → Mark 1
  | (.b, x) => (.origin, x)
  | (_, x) => (.middle, x)

private theorem middle (b c : List (Mode 1)) :
    wick (kernel false (1 : R) 1) (tag .b b ++ tag .c c) = fusion R b c [] := by
  have h : marks .origin b ++ marks .middle c = (tag .b b ++ tag .c c).map chart := by
    simp [marks, tag, chart, Function.comp_def]
  simp only [fusion, List.reverse_nil, show marks .infinity ([] : List (Mode 1)) = [] from rfl,
    List.append_nil, h, wick_map]
  apply wick_eq_on
  simp only [tag, List.forall_mem_append, List.forall_mem_map]
  constructor <;> intro x _ <;> constructor <;> intro y _
  all_goals simp [kernel, upper, chart, pairing, Subsingleton.elim x.1 y.1]
  all_goals rfl

private theorem outside (a d : Wedge 1) :
    wick (kernel false (1 : R) 1) (tag .a a.val ++ tag .d d.val.reverse) =
      if a.val = d.val then 1 else 0 := by
  apply wick_dual (skew false 1 1) <;> intros <;> simp [kernel, upper]

theorem diagonal (a b c d : Wedge 1) (he : b.val.length = c.val.length) :
    form false (1 : R) 1 a.val b.val c.val d.val =
      (if a.val = d.val then 1 else 0) * fusion R b.val c.val [] := by
  let A := tag .a a.val
  let B := tag .b b.val
  let C := tag .c c.val
  let D := tag .d d.val.reverse
  let k := kernel false (1 : R) 1
  have heven : Even (A.length * (B ++ C).length) := by
    simp only [B, C, List.length_append, tag, List.length_map, he]
    exact ⟨A.length * c.val.length, mul_add _ _ _⟩
  have swap := wick_swap_blocks (skew false (1 : R) 1) [] A (B ++ C) D
  have hi : wick k (B ++ C ++ (A ++ D)) = wick k (B ++ C) * wick k (A ++ D) := by
    apply isolate k (fun i => (.b, i)) (by simp [k, kernel, upper]) b.val C (A ++ D)
    · simpa [C, tag] using he
    · intro i
      simp only [A, D, tag, List.forall_mem_append, List.forall_mem_map]
      simp [k, kernel, upper, gap, exponent, pow_succ]
  calc
    _ = wick k (B ++ C ++ (A ++ D)) := by
      change wick k (A ++ B ++ C ++ D) = _
      simpa only [List.nil_append, heven.neg_one_pow, one_mul, List.append_assoc] using swap
    _ = _ := by rw [hi, middle, outside, mul_comm]

end Crossing
end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere

def CrossingSlice (K : Type*) [Field K] : Prop :=
  ∀ a b c l M N : ℕ, 2 * a + b + c < M + N →
    ∃ (P Q : Wedge 1 → Wedge 1 → LevelLE 1 M → K)
      (S T : Wedge 1 → Wedge 1 → LevelLE 1 N → K),
      ∀ x y z w : Wedge 1, energy x.val = a → energy y.val = b → energy z.val = c →
        energy w.val = a → y.val.length = l → z.val.length = l →
        (if x.val = w.val then 1 else 0) * fusion K y.val z.val [] =
          (∑ i, P x y i * Q w z i) + (∑ i, S x z i * T w y i)

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere

def FiniteCrossing (K : Type*) [Field K] : Prop :=
  ∀ a b H M N : ℕ, width b 0 ≤ H → 2 * a + b + H < M + N →
    Crossing K (Fintype.card (Level 1 a)) (Fintype.card (Level 1 b))
      ((H + 1) ^ 2 * Fintype.card (LevelLE 1 M)) ((H + 1) ^ 2 * Fintype.card (LevelLE 1 N))

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere
open Finset Classical

variable {K : Type*} [Field K]

private theorem crossing_of_fintype {X Y U V : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    (A B : X → Y → U → K) (C D : X → Y → V → K)
    (h : ∀ i i' j j', (if i = i' ∧ j = j' then 1 else 0) =
      (∑ z, A i j z * B i' j' z) + (∑ z, C i j' z * D i' j z)) :
    Crossing K (Fintype.card X) (Fintype.card Y) (Fintype.card U) (Fintype.card V) := by
  let x := (Fintype.equivFin X).symm
  let y := (Fintype.equivFin Y).symm
  let u := (Fintype.equivFin U).symm
  let v := (Fintype.equivFin V).symm
  refine ⟨fun i j k => A (x i) (y j) (u k), fun i j k => B (x i) (y j) (u k),
    fun i j k => C (x i) (y j) (v k), fun i j k => D (x i) (y j) (v k), ?_⟩
  intro i i' j j'
  have e := h (x i) (x i') (y j) (y j')
  rw [← u.sum_comp, ← v.sum_comp] at e
  simpa only [x.injective.eq_iff, y.injective.eq_iff] using e

private abbrev Tag (H : ℕ) := Fin (H + 1) × Fin (H + 1)
private abbrev Cut (H M : ℕ) := Tag H × LevelLE 1 M

private def key (H : ℕ) (t : Wedge 1) : Tag H :=
  (⟨min (energy t.val) H, by omega⟩, ⟨min t.val.length H, by omega⟩)

private theorem key_ok {H : ℕ} (t : Wedge 1) (ht : energy t.val ≤ H) :
    (key H t).1.val = energy t.val ∧ (key H t).2.val = t.val.length := by
  have hn := t.length_sq_le
  have hl : t.val.length ≤ H := by nlinarith
  simp [key, ht, hl]

private abbrev Slice (K : Type*) (H M : ℕ) := Tag H → Wedge 1 → Wedge 1 → LevelLE 1 M → K

private def weighted {H M : ℕ} (P : Slice K H M) (x : Wedge 1)
    (v : Wedge 1 →₀ K) (s : Cut H M) : K :=
  ∑ t ∈ v.support, if key H t = s.1 then v t * P s.1 x t s.2 else 0

private def plain {H M : ℕ} (Q : Slice K H M) (w z : Wedge 1) (s : Cut H M) : K :=
  if z.val.length = s.1.2.val then Q s.1 w z s.2 else 0

private theorem collect {H M : ℕ} (P Q : Slice K H M) (x w z : Wedge 1)
    (v : Wedge 1 →₀ K) :
    ∑ s, weighted P x v s * plain Q w z s =
      ∑ t ∈ v.support, if z.val.length = (key H t).2.val then
        v t * ∑ j, P (key H t) x t j * Q (key H t) w z j else 0 := by
  unfold weighted
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, plain]
  split_ifs <;> simp [mul_sum, mul_assoc]

theorem finite_of_slice (K : Type*) [Field K] (h : CrossingSlice K) : FiniteCrossing K := by
  intro a b H M N hH hMN
  let vac : Wedge 1 := ⟨[], by simp⟩
  choose v hv he using fun y : Level 1 b => fusion_width_length K y.val vac
  have bound (y : Level 1 b) (t : Wedge 1) (ht : t ∈ (v y).support) :
      energy t.val ≤ H ∧ t.val.length = y.val.val.length := by
    obtain ⟨hl, hl'⟩ := hv y t ht
    rw [y.property, show energy vac.val = 0 from rfl] at hl
    exact ⟨Nat.cast_le.mp (hl.trans hH), hl'⟩
  choose P Q S T hp using fun i : Tag H =>
    h a i.1.val b i.2.val M N (by have := i.1.isLt; omega)
  have size (L : ℕ) : Fintype.card (Cut H L) = (H + 1) ^ 2 * Fintype.card (LevelLE 1 L) := by
    simp [Cut, Tag, pow_two]
  rw [← size M, ← size N]
  apply crossing_of_fintype
    (fun x y => weighted P x.val (v y)) (fun w z => plain Q w.val z.val)
    (fun x z => plain S x.val z.val) (fun w y => weighted T w.val (v y))
  intro x w y z
  have eqy : y.val = z.val ↔ y = z := Subtype.ext_iff.symm
  have eqx : x.val.val = w.val.val ↔ x = w := Subtype.ext_iff.symm.trans Subtype.ext_iff.symm
  have ey : (∑ t ∈ (v y).support, v y t * fusion K t.val z.val.val []) =
      if y = z then 1 else 0 := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, eqy] using
      he y z.val vac (z.property.trans y.property.symm) rfl
  simp_rw [mul_comm (plain S _ _ _)]
  rw [collect, collect, ← sum_add_distrib]
  by_cases hl : y.val.val.length = z.val.val.length
  · calc
      _ = (if x = w then 1 else 0) *
          (∑ t ∈ (v y).support, v y t * fusion K t.val z.val.val []) := by
        simp only [ey, ite_and, ite_mul, one_mul, zero_mul]
        split_ifs <;> rfl
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro t ht
        obtain ⟨hb, hy⟩ := bound y t ht
        obtain ⟨h₁, h₂⟩ := key_ok t hb
        have hz := (h₂.trans (hy.trans hl)).symm
        have hi := hp (key H t) x.val t z.val w.val x.property h₁.symm z.property w.property h₂.symm hz
        simp only [eqx] at hi
        rw [ite_eq_left hz, ite_eq_left hz, mul_left_comm, hi, mul_add]
        simp only [mul_comm]
  · have hyz : y ≠ z := by rintro rfl; exact hl rfl
    rw [ite_eq_right (fun h => hyz h.2)]
    symm
    apply sum_eq_zero
    intro t ht
    obtain ⟨hb, hy⟩ := bound y t ht
    have hz : z.val.val.length ≠ (key H t).2.val := by
      rw [(key_ok t hb).2, hy]
      exact Ne.symm hl
    rw [ite_eq_right hz, ite_eq_right hz, zero_add]

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere
open Real Filter

private theorem level_exists {v c : ℝ} (hv : 0 < v) (hc : 0 < c) (hc' : c < entropy) :
    ∀ᶠ x : ℝ in atTop, ∃ e : ℕ, (e : ℝ) ≤ (v * x) ^ 2 ∧ exp (v * (c * x)) ≤ Fintype.card (Level 1 e) := by
  have h := (tendsto_id.const_mul_atTop hv).eventually (entropy_attained (sub_pos.mpr hc'))
  filter_upwards [h, eventually_gt_atTop 0] with x hx hpos
  obtain ⟨e, he, hb⟩ := hx
  rw [sub_sub_cancel, id_eq, mul_left_comm] at hb
  have hcard : 0 < (Fintype.card (Level 1 e) : ℝ) := by
    have hlog := (show 0 < v * (c * x) by positivity).trans_le hb
    by_contra! h
    have : (Fintype.card (Level 1 e) : ℝ) = 0 := le_antisymm h (by positivity)
    simp [this] at hlog
  exact ⟨e, he, (le_log_iff_exp_le hcard).mp hb⟩

private theorem cut_cost {u v A : ℝ} (hu : 0 < u) (hv : 0 < v) (hA : entropy * v < A) :
    ∀ᶠ x : ℝ in atTop, ∀ H M : ℕ, (H : ℝ) ≤ (u * x) ^ 2 + u * x + 1 → (M : ℝ) ≤ (v * x) ^ 2 →
      (((H + 1) ^ 2 * Fintype.card (LevelLE 1 M) : ℕ) : ℝ) ≤ exp (A * x) := by
  let C := (u ^ 2 + u + 2) ^ 2 * (v ^ 2 + 1)
  have hC : 0 ≤ C := by unfold C; positivity
  have h := (isLittleO_pow_exp_pos_mul_atTop 6 (sub_pos.mpr hA)).const_mul_left C
  filter_upwards [eventually_ge_atTop 1, h.bound zero_lt_one] with x hx hl
  intro H M hH hM
  have hxx : x ≤ x ^ 2 := by nlinarith
  have h₁ : (H : ℝ) + 1 ≤ (u ^ 2 + u + 2) * x ^ 2 := by
    nlinarith only [hH, mul_le_mul_of_nonneg_left hxx hu.le, hxx, hx]
  have h₂ : (M : ℝ) + 1 ≤ (v ^ 2 + 1) * x ^ 2 := by nlinarith only [hM, hx, hxx]
  have h₃ : sqrt (M : ℝ) ≤ v * x := sqrt_le_iff.mpr ⟨by positivity, hM⟩
  have h₄ : C * x ^ 6 ≤ exp ((A - entropy * v) * x) := by
    simpa [norm_eq_abs, abs_of_nonneg hC, abs_of_nonneg (by linarith : 0 ≤ x)] using hl
  have := entropy_pos
  push_cast
  calc
    _ ≤ ((H : ℝ) + 1) ^ 2 * (((M : ℝ) + 1) * exp (entropy * sqrt M)) := by
      gcongr; exact card_levelLE_exp M
    _ ≤ ((u ^ 2 + u + 2) * x ^ 2) ^ 2 * (((v ^ 2 + 1) * x ^ 2) * exp (entropy * (v * x))) := by gcongr
    _ = C * x ^ 6 * exp (entropy * (v * x)) := by unfold C; ring
    _ ≤ exp ((A - entropy * v) * x) * exp (entropy * (v * x)) := by gcongr
    _ = _ := by rw [← exp_add]; congr 1; ring

private theorem levelLE_pos (e : ℕ) : 0 < Fintype.card (LevelLE 1 e) :=
  Fintype.card_pos_iff.mpr ⟨⟨⟨[], by simp⟩, by simp [energy]⟩⟩

theorem shifted_of_finite (K : Type*) [Field K] (h : FiniteCrossing K) : ShiftedCrossing K := by
  intro t u α β ht hu hα hβ gap N
  obtain ⟨w, hw, hw'⟩ := exists_between gap
  let s := sqrt (w / (α ^ 2 + β ^ 2))
  have hw₀ : 0 < w := (show 0 < 2 * (t ^ 2 + u ^ 2) by positivity).trans hw
  have hs : 0 < s := by unfold s; positivity
  have hs₂ : s ^ 2 * (α ^ 2 + β ^ 2) = w := by
    rw [show s ^ 2 = w / (α ^ 2 + β ^ 2) from sq_sqrt (by positivity)]
    exact div_mul_cancel₀ _ (by positivity)
  have hs' : s < 1 := by
    have : s ^ 2 < 1 := (mul_lt_mul_iff_left₀ (show 0 < α ^ 2 + β ^ 2 by positivity)).mp
      (by simpa [hs₂] using hw')
    nlinarith
  obtain ⟨c, hc, hc'⟩ := exists_between (mul_lt_of_lt_one_right entropy_pos hs')
  have hc₀ : 0 < c := (mul_pos entropy_pos hs).trans hc
  let Δ := w - 2 * (t ^ 2 + u ^ 2)
  have hΔ : 0 < Δ := sub_pos.mpr hw
  have hcut (v : ℝ) (hv : 0 < v) : entropy * (s * v) < v * c := by
    rw [← mul_assoc, mul_comm v]
    exact mul_lt_mul_of_pos_right hc hv
  obtain ⟨x, hx, hN, hd, ⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩, hM, hL⟩ :=
    ((eventually_ge_atTop 1).and ((eventually_ge_atTop (N / c)).and
      ((eventually_gt_atTop ((u + 3) / Δ)).and ((level_exists ht hc₀ hc').and
        ((level_exists hu hc₀ hc').and ((cut_cost hu (mul_pos hs hα) (hcut α hα)).and
          (cut_cost hu (mul_pos hs hβ) (hcut β hβ)))))))).exists
  let H := ⌈width b 0⌉₊
  let M := ⌊(s * α * x) ^ 2⌋₊
  let L := ⌊(s * β * x) ^ 2⌋₊
  have hH : (H : ℝ) ≤ (u * x) ^ 2 + u * x + 1 := by
    have he : width b 0 = b + sqrt (b : ℝ) := by simp [width]
    have hk : sqrt (b : ℝ) ≤ u * x := sqrt_le_iff.mpr ⟨by positivity, hb⟩
    unfold H
    rw [he]
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ (b : ℝ) + sqrt b by positivity), hk, hb]
  have hin : 2 * a + b + H < M + L := by
    have step := mul_lt_mul_of_pos_right ((div_lt_iff₀ hΔ).mp hd) (by linarith : 0 < x)
    have he : (s * α * x) ^ 2 + (s * β * x) ^ 2 = w * x ^ 2 := by rw [← hs₂]; ring
    have hm : (s * α * x) ^ 2 < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have hl : (s * β * x) ^ 2 < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    unfold Δ at step
    have : 2 * (a : ℝ) + b + H < M + L := by linarith only [step, hx, he, hm, hl, ha, hb, hH]
    exact_mod_cast this
  have cross := h a b H M L (Nat.le_ceil _) hin
  refine ⟨c * x, _, _, _, _, ?_, Nat.mul_pos (by positivity) (levelLE_pos _),
    Nat.mul_pos (by positivity) (levelLE_pos _), ha', hb', ?_, ?_, cross⟩
  · rw [mul_comm]; exact (div_le_iff₀ hc₀).mp hN
  · rw [← mul_assoc]
    exact hM H M hH (Nat.floor_le (sq_nonneg _))
  · rw [← mul_assoc]
    exact hL H L hH (Nat.floor_le (sq_nonneg _))

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Crossing

variable (F : Type*) [Field F] {R : Type*} [CommRing R] [Algebra F R]

private def point : Label → Cluster.Leg F 1
  | (.a, x) => .moving 0 (0, x)
  | (.b, x) => .moving 0 (1, x)
  | (.c, x) => .fused (1, x)
  | (.d, x) => .test 0 x

private def charge (f : Bool) : Label → ℕ
  | (.b, x) => exponent f x
  | (.c, x) => exponent (!f) x
  | _ => 0

private theorem coeff_eq (x y : Mode 1) (z : R) :
    coeff x y z = near R x y * z ^ (x.2 + y.2 + 1) := by
  simp only [coeff, near, ite_eq_left (Subsingleton.elim x.1 y.1)]

private theorem translate_one (x y : Mode 1) : translate ((1 : F), x) y = y.2.choose x.2 := by
  simp [translate, Subsingleton.elim x.1 y.1]

private theorem near_swap (x y : Mode 1) :
    (-1 : R) ^ (x.2 + y.2 + 1) * near R x y = -near R y x := by
  simpa only [coeff_eq, one_pow, mul_one, one_mul, mul_comm] using coeff_skew y x (1 : R)

variable (u : R) (N : ℕ) (f : Bool)

private theorem gap_cancel (hu : u ^ N = 0) (x y : Mode 1) :
    gap f u 1 ^ exponent f x * gap f u 1 ^ exponent (!f) y *
      coeff x y (shifted u 1 1 N) = if f then -near R y x else near R x y := by
  have e : exponent f x + exponent (!f) y = x.2 + y.2 + 1 := by
    cases f <;> simp [exponent] <;> omega
  have h : (1 - u ^ 2) * shifted u 1 1 N = 1 := by
    simpa [mul_comm] using shifted_mul u 1 1 N hu
  rw [coeff_eq, ← pow_add, e, mul_comm (near R x y), ← mul_assoc, ← mul_pow]
  cases f with
  | false => simp [gap, h]
  | true =>
    have ht : gap true u 1 * shifted u 1 1 N = -1 := by
      simp only [gap, ↓reduceIte, one_pow, ← neg_sub (1 : R), neg_mul, h]
    simp only [ht, ↓reduceIte, near_swap]

private theorem local_pair (hu : u ^ N = 0) (x y : Label) :
    kernel f u 1 x y = gap f u 1 ^ charge f x * gap f u 1 ^ charge f y *
      Cluster.pair u N (point F x) (point F y) := by
  let P (i j : Corner) := ∀ x y : Mode 1, kernel f u 1 (i, x) (j, y) =
    gap f u 1 ^ charge f (i, x) * gap f u 1 ^ charge f (j, y) *
      Cluster.pair u N (point F (i, x)) (point F (j, y))
  have symm {i j} (h : P i j) : P j i := by
    intro x y
    rw [skew f u 1 (i, y), h, Cluster.pair_skew u N (point F (i, y)), mul_neg]
    ac_rfl
  have hh (i : Corner) : P i i := by
    intro x y
    cases i <;> simp [kernel, upper, Cluster.pair, point, fieldKernel, coeff]
  have ab : P .a .b := by
    intro x y
    simp [kernel, upper, charge, point, Cluster.pair, fieldKernel, coeff_eq, near]
  have ac : P .a .c := by
    intro x y
    have h : shifted u 1 0 N = 1 := by simpa using shifted_mul u 1 0 N hu
    simp [kernel, upper, charge, point, Cluster.pair, Cluster.sep, Cluster.weight, wt, h, coeff_eq]
    ring
  have ad : P .a .d := by
    intro x y
    simp only [kernel, upper, sub_zero, charge, point, Cluster.pair, Cluster.movingDual,
      ↓reduceIte, pow_zero, one_mul, mul_one, translate_zero]
    by_cases h : x = y <;> simp [h, wt, Cluster.weight]
  have bc : P .b .c := by
    intro x y
    simp only [kernel, upper, sub_zero, charge, point, Cluster.pair, Cluster.sep, Cluster.weight,
      wt, sub_zero, inv_one, map_one, one_pow, mul_one]
    rw [← gap_cancel u N f hu]
    ring
  have bd : P .b .d := by
    intro x y
    simp [kernel, upper, charge, point, Cluster.pair, Cluster.movingDual,
      Cluster.weight, wt, translate_one]
    ring
  have cd : P .c .d := by
    intro x y
    simp [kernel, upper, charge, point, Cluster.pair, Cluster.dualCoeff, translate_one]
  obtain ⟨i, x⟩ := x
  obtain ⟨j, y⟩ := y
  suffices P i j from this x y
  cases i <;> cases j <;> first | exact hh _ | assumption | apply symm; assumption

private theorem charge_sum (a b c d : List (Mode 1)) (he : b.length = c.length) :
    ((labels a b c d).map (charge f)).sum = (energy b + energy c) / 2 := by
  have hi (b : List (Mode 1)) :
      2 * (b.map (exponent true)).sum + b.length = energy b ∧
      2 * (b.map (exponent false)).sum = energy b + b.length := by
    induction b with
    | nil => simp [energy]
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, exponent, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, energy] at *
      omega
  have hb := hi b
  have hc := hi c
  cases f <;> simp [labels, tag, charge, Function.comp_def]
  · change (b.map (exponent false)).sum + (c.map (exponent true)).sum = _
    omega
  · change (b.map (exponent true)).sum + (c.map (exponent false)).sum = _
    omega

private theorem prod_pow (q : R) (xs : List Label) :
    (xs.map (fun x => q ^ charge f x)).prod = q ^ (xs.map (charge f)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.prod_cons, ih, pow_add]

private theorem dualCoeff_eq (x : Site F 1) (y : Mode 1) :
    Cluster.dualCoeff x 0 y = algebraMap F R (translate x y) := by
  obtain ⟨c, i⟩ := x
  by_cases h : c = 0
  · subst c
    rw [translate_zero]
    simp [Cluster.dualCoeff, apply_ite (algebraMap F R)]
  · simp [Cluster.dualCoeff, h]

private theorem after_fusion (b c : List (Mode 1)) (d : Wedge 1) :
    wick (Cluster.pair u N)
      (b.map (fun i => .fused ((0 : F), i)) ++ c.map (fun i => .fused (1, i)) ++
        d.val.reverse.map (Cluster.Leg.test 0)) = algebraMap F R (fusion F b c d.val) := by
  let place : Site F 1 ⊕ Mode 1 → Cluster.Leg F 1 := Sum.elim .fused (.test 0)
  have hp (x y : Site F 1 ⊕ Mode 1) :
      Cluster.pair u N (place x) (place y) = algebraMap F R (blockPair x y) := by
    cases x <;> cases y <;> simp [place, Cluster.pair, dualCoeff_eq, blockPair]
  have h := wick_map (Cluster.pair u N) place
    ((offsets F b c).map Sum.inl ++ d.val.reverse.map Sum.inr)
  simp only [hp, ← wick_hom] at h
  rw [← blockCoeff_offsets]
  simpa [blockCoeff, offsets, Function.comp_def, place] using h

theorem local_chart (hu : u ^ N = 0) (a b c d : Wedge 1) (he : b.val.length = c.val.length) :
    form f u 1 a.val b.val c.val d.val =
      gap f u 1 ^ ((energy b.val + energy c.val) / 2) *
        ∑ z : LevelLE 1 N, u ^ energy z.val.val *
          algebraMap F R (fusion F a.val b.val z.val.val * fusion F z.val.val c.val d.val) := by
  unfold form
  rw [funext fun x => funext (local_pair F u N f hu x), wick_scale_rows,
    prod_pow, charge_sum f _ _ _ _ he, ← wick_map]
  congr 1
  let ys := c.val.map (fun i => Cluster.Leg.fused ((1 : F), i)) ++
    d.val.reverse.map (Cluster.Leg.test (0 : F))
  have ha : (labels a.val b.val c.val d.val).map (point F) =
      (offsets F a.val b.val).map (Cluster.Leg.moving 0) ++ ys := by
    simp [labels, tag, point, offsets, ys, Function.comp_def]
  rw [ha]
  have h := Cluster.block u N (0 : F) hu (offsets F a.val b.val) [] ys (by simp) (by
    simp only [ys, List.forall_mem_append, List.forall_mem_map, Cluster.belongs,
      not_false_eq_true, implies_true, and_self])
  simp only [List.nil_append, blockCoeff_offsets] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro z _
  rw [map_mul, ← mul_assoc, ← after_fusion F u N z.val.val c.val d]
  simp only [ys, List.append_assoc]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Crossing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Crossing

open Polynomial
variable (F : Type*) [Field F]

def cutWeight (f : Bool) (m t e : ℕ) : F :=
  ∑ i ∈ Finset.range m, (gap f (X : F[X]) 1 ^ t * X ^ e).coeff i

private theorem truncated (f : Bool) (a b c d : Wedge 1) (he : b.val.length = c.val.length)
    (N : ℕ) : X ^ N ∣ form f (X : F[X]) 1 a.val b.val c.val d.val -
      gap f X 1 ^ ((energy b.val + energy c.val) / 2) *
        ∑ z : LevelLE 1 N, X ^ energy z.val.val *
          C (fusion F a.val b.val z.val.val * fusion F z.val.val c.val d.val) := by
  let q := AdjoinRoot.mk (X ^ N : F[X])
  have hu : q X ^ N = 0 := by rw [← map_pow, AdjoinRoot.mk_eq_zero]
  apply AdjoinRoot.mk_eq_mk.mp
  change q _ = q _
  have hg : q (gap f X 1) = gap f (q X) 1 := by cases f <;> simp [gap]
  have hc (z : F) : q (C z) = algebraMap F (AdjoinRoot (X ^ N : F[X])) z := rfl
  simp only [map_form, map_one, map_mul, map_sum, map_pow, hg, hc]
  simpa only [map_mul] using local_chart F (q X) N f hu a b c d he

theorem cut (f : Bool) (a b c d : Wedge 1) (he : b.val.length = c.val.length)
    (m N : ℕ) (hm : m ≤ N) :
    (∑ i ∈ Finset.range m, (form f (X : F[X]) 1 a.val b.val c.val d.val).coeff i) =
      ∑ z : LevelLE 1 N, cutWeight F f m ((energy b.val + energy c.val) / 2) (energy z.val.val) *
        (fusion F a.val b.val z.val.val * fusion F z.val.val c.val d.val) := by
  have h := X_pow_dvd_iff.mp (truncated F f a b c d he N)
  unfold cutWeight
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  specialize h i ((Finset.mem_range.mp hi).trans_le hm)
  rw [coeff_sub, sub_eq_zero, Finset.mul_sum, finsetSum_coeff] at h
  simpa only [← mul_assoc, coeff_mul_C] using h

end OAI.LinearAlgebra.MatrixExponent.Sphere.Crossing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere

open Polynomial

namespace Crossing

variable (F : Type*) [Field F]

private theorem eval_one (x y z w : List (Mode 1)) :
    (form false (X : F[X]) 1 x y z w).eval 1 = form false (1 : F) 1 x y z w := by
  simpa using map_form (evalRingHom (1 : F)) false X 1 x y z w

private theorem other (x y z w : Wedge 1) (he : y.val.length = z.val.length)
    (m N : ℕ) (hm : m ≤ N) :
    (∑ i ∈ Finset.range m, (form false 1 (X : F[X]) x.val y.val z.val w.val).coeff i) =
      (-1 : F) ^ (y.val.length * z.val.length) *
        ∑ b : LevelLE 1 N, cutWeight F true m ((energy z.val + energy y.val) / 2) (energy b.val.val) *
          (fusion F x.val z.val b.val.val * fusion F b.val.val y.val w.val) := by
  rw [← cut F true x z y w he.symm m N hm, swap_form, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (-1 : F[X]) ^ (y.val.length * z.val.length) =
    C ((-1 : F) ^ (y.val.length * z.val.length)) by simp, coeff_C_mul]

theorem slice : CrossingSlice F := by
  intro a b c l M N h
  let m := 2 * a + b + c + 1 - M
  refine ⟨fun x y i => cutWeight F false M ((b + c) / 2) (energy i.val.val) * fusion F x.val y.val i.val.val,
    fun w z i => fusion F i.val.val z.val w.val,
    fun x z i => (-1 : F) ^ (l * l) * cutWeight F true m ((c + b) / 2) (energy i.val.val) *
      fusion F x.val z.val i.val.val,
    fun w y i => fusion F i.val.val y.val w.val, ?_⟩
  intro x y z w hx hy hz hw hyl hzl
  have he := hyl.trans hzl.symm
  have eq := (form_degree F x.val y.val z.val w.val he).split M
  rw [eval_one, diagonal F x y z w he, hx, hy, hz, hw,
    show a + b + c + a + 1 - M = m by unfold m; omega,
    cut F false x y z w he M M le_rfl, other F x y z w he m N (by unfold m; omega)] at eq
  simpa only [hy, hz, hyl, hzl, Finset.mul_sum, mul_assoc] using eq

end Crossing

theorem shifted_crossing (K : Type*) [Field K] : ShiftedCrossing K :=
  shifted_of_finite K (finite_of_slice K (Crossing.slice K))

end OAI.LinearAlgebra.MatrixExponent.Sphere
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

private theorem dyadic {Q w : ℕ} (hq : 0 < Q) (hw : Q ≤ w) :
    ∃ h : ℕ, Q * 2 ^ h ≤ w ∧ w < 2 * (Q * 2 ^ h) := by
  induction w, hw using Nat.le_induction with
  | base => exact ⟨0, by simp, by simp; omega⟩
  | succ w _ ih =>
    obtain ⟨h, h₁, h₂⟩ := ih
    by_cases hh : w + 1 < 2 * (Q * 2 ^ h)
    · exact ⟨h, by omega, hh⟩
    refine ⟨h + 1, ?_⟩
    rw [pow_succ, ← Nat.mul_assoc]
    omega

theorem plan_of_overlap (N B A : ℕ) {δ ρ C : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (hC : 0 ≤ C) :
    ∃ k t : ℕ, ∀ w ≥ t, ∃ h : ℕ, 2 ^ h ≤ w ∧
      ∀ (I E : Type) [Fintype I] [Fintype E] [DecidableEq I] (L : Finset I)
        (a : I → ℝ) (P : Intervention I E → Prop),
        L.Nonempty → Fintype.card I ≤ A * L.card → (∀ i, 0 ≤ a i ∧ a i ≤ A) →
        (∀ p, (∀ i, 0 ≤ p i ∧ p i ≤ a i) → C * L.card < ∑ i ∈ L, p i →
          ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (q : J → Intervention I E),
            ρ * L.card ≤ Fintype.card J ∧ Intervention.Overlap q N ∧
            (∀ j, (q j).Efficient p δ B (2 ^ h)) ∧ P (Intervention.parallel q)) →
        Plan a P ((C + 2) * L.card * w) k (Stock.copies L w) 0 := by
  obtain ⟨M, hM⟩ := exists_nat_gt
    (max ((N : ℝ) * B / δ) ((A : ℝ) * ((N : ℝ) * B) ^ 2 / (ρ * δ)))
  have hM₁ := (div_lt_iff₀ hδ).mp ((le_max_left _ _).trans_lt hM)
  have hM₂ := (div_lt_iff₀ (mul_pos hρ hδ)).mp ((le_max_right _ _).trans_lt hM)
  have hMpos : 0 < M := Nat.cast_pos.mp ((show (0 : ℝ) ≤ _ by positivity).trans_lt hM)
  let Q := (A ^ 3 + 1) * M
  have hQ : 0 < Q := by unfold Q; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * Q * (C + 1) / (ρ * δ))
  rw [div_lt_iff₀ (mul_pos hρ hδ)] at hk
  refine ⟨k, Q, fun w hw => ?_⟩
  obtain ⟨h, hlow, hupp⟩ := dyadic hQ hw
  refine ⟨h, (Nat.le_mul_of_pos_left _ hQ).trans hlow, ?_⟩
  intro I E _ _ _ L a P hL hi ha hact
  let m : ℕ := 2 ^ h
  have hm : (0 : ℝ) < (m : ℝ) := by unfold m; positivity
  have hl : (0 : ℝ) < L.card := Nat.cast_pos.mpr hL.card_pos
  have hi' : (Fintype.card I : ℝ) ≤ A * (L.card : ℝ) := by exact_mod_cast hi
  have hw₁ : (Q : ℝ) * m ≤ w := by exact_mod_cast hlow
  have hw₂ : (w : ℝ) < 2 * ((Q : ℝ) * m) := by exact_mod_cast hupp
  let μ := (M : ℝ) * m
  have hμ : 1 ≤ μ := by
    unfold μ
    exact_mod_cast (show 1 ≤ M * m from Nat.mul_pos hMpos (Nat.cast_pos.mp hm))
  let s := ρ * (L.card : ℝ) * m * δ / 2
  have hcap : μ * ∑ i, a i ^ 2 ≤ 2 * L.card * w := calc
    _ ≤ μ * ∑ _ : I, (A : ℝ) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hμ)
      exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (ha i).1 (ha i).2 _
    _ ≤ μ * (A * (L.card : ℝ) * (A : ℝ) ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      gcongr
    _ ≤ L.card * ((Q : ℝ) * m) := by
      unfold μ Q
      push_cast
      nlinarith only [show 0 ≤ (L.card : ℝ) * ((M : ℝ) * m) by positivity]
    _ ≤ 2 * L.card * w := by
      linarith only [mul_le_mul_of_nonneg_left hw₁ hl.le, show 0 ≤ (L.card : ℝ) * w by positivity]
  have depth : (C + 1) * L.card * w < k * s := by
    unfold s
    linarith only [mul_lt_mul_of_pos_left hw₂ (by positivity : 0 < (C + 1) * L.card),
      mul_lt_mul_of_pos_right hk (mul_pos hl hm)]
  have size : (N * (B * m) : ℕ) ≤ μ * δ := by
    unfold μ
    push_cast
    linarith only [mul_lt_mul_of_pos_right hM₁ hm]
  have error : (Fintype.card I : ℝ) * ((N * (B * m) : ℕ) : ℝ) ^ 2 / (2 * μ) ≤ s := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * μ)]
    unfold s μ
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hi' (sq_nonneg ((N : ℝ) * B * m)),
      mul_lt_mul_of_pos_right hM₂ (by positivity : 0 < (L.card : ℝ) * (m : ℝ) ^ 2)]
  apply plan L w k hμ (fun i => (ha i).1) hC hcap depth
  intro z hz
  let p i := price μ (a i) (z i)
  have hp (i) : 0 ≤ p i ∧ p i ≤ a i :=
    ⟨price_nonneg (zero_lt_one.trans_le hμ) (ha i).1 (Nat.cast_nonneg _), price_le⟩
  obtain ⟨J, _, _, q, hj, ho, he, hq⟩ := hact p hp hz
  obtain ⟨hs, ht⟩ := Intervention.parallel_gain q (zero_lt_one.trans_le hμ) ho he size
  refine ⟨_, hq, hs, fun u => ?_⟩
  have hs' : 2 * s ≤ Fintype.card J * ((m : ℝ) * δ) := by
    unfold s
    linarith only [mul_le_mul_of_nonneg_right hj (mul_pos hm hδ).le]
  exact le_trans (by linarith only [hs'] : _ ≤
    potential μ a ((Intervention.parallel q).next z u) + (Intervention.parallel q).cost u +
      Fintype.card J * ((m : ℝ) * δ) - s) (by linarith only [ht u, error])

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Plan

open Stock Spectral Finset

variable {I E K S : Type} [Field K] [Fintype S] [Fintype I] [Fintype E]

theorem cover {a : I → ℝ} {P : Intervention I E → Prop} {budget : ℝ}
    {k : ℕ} {x : I → ℕ} {u : ℝ} (plan : Plan a P budget k x u)
    (T : I → Tensor K S) (V : E → Tensor K S) (B : ℕ) (hb : 0 < B)
    (z₀ : I → E → ℕ) (h : ∀ i, (∑ e, z₀ i e : ℕ) ≤ a i ∧ T i ≤ bundle V (z₀ i))
    (hq : ∀ q, P q → q.Covers T V ∧ Fintype.card q.choice ≤ B)
    {D W W' : ℕ} (hD : ∀ e, ∑ i, z₀ i e ≤ D) (hW : ∀ i, x i ≤ W)
    (hw' : ∀ q, P q → ∀ j, (∀ e, q.core j e ≤ W') ∧ ∀ i, q.put j i ≤ W') :
    ∃ (A : Type) (_ : Fintype A) (z : A → E → ℕ),
      Fintype.card A ≤ B ^ k ∧ (∀ j, u + (∑ e, z j e : ℕ) ≤ budget) ∧
      (∀ j e, z j e ≤ k * W' + (W + k * W') * D) ∧ bundle T x ≤ ∑ j, bundle V (z j) := by
  classical
  let : MulLeftMono (Tensor K S) := ⟨fun c a b h => Tensor.mul_le_mul_left a b c h⟩
  let : AddLeftMono (Tensor K S) :=
    ⟨fun c a b h => by simpa only [add_comm] using Tensor.add_le_add_right a b c h⟩
  induction plan generalizing W with
  | @close k x u hu =>
    let z (e : E) := ∑ i, z₀ i e * x i
    refine ⟨Unit, inferInstance, fun _ => z, ?_, fun _ => ?_, fun _ e => ?_, ?_⟩
    · simpa using Nat.one_le_pow k B hb
    · have hz : (∑ e, z e : ℕ) ≤ total a x := by
        simp only [z, Nat.cast_sum, Nat.cast_mul, total]
        rw [sum_comm]
        apply sum_le_sum
        intro i _
        rw [← sum_mul, ← Nat.cast_sum, mul_comm]
        exact mul_le_mul_of_nonneg_left (h i).1 (Nat.cast_nonneg _)
      linarith
    · calc
        _ ≤ ∑ i, z₀ i e * W := sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (hW i))
        _ ≤ W * D := by rw [← sum_mul, mul_comm]; exact Nat.mul_le_mul_left W (hD e)
        _ ≤ _ := by rw [add_mul]; omega
    · rw [Fintype.sum_unique, show bundle V z = _ from bundle_sum V z₀ x]
      exact prod_le_prod (fun i _ => pow_le_pow_left' (h i).2 (x i))
  | @step k x u q hp ht _ ih =>
    have hn (j) (i) : q.next x j i ≤ W + W' :=
      Nat.add_le_add ((Nat.sub_le _ _).trans (hW i)) ((hw' q hp j).2 i)
    choose A fi z hc hz hw hs using fun j => ih j (hn j)
    let _ : ∀ j, Fintype (A j) := fi
    refine ⟨Sigma A, inferInstance, fun j e => z j.1 j.2 e + q.core j.1 e, ?_, ?_, ?_, ?_⟩
    · rw [Fintype.card_sigma, pow_succ']
      calc
        _ ≤ ∑ _ : q.choice, B ^ k := sum_le_sum (fun j _ => hc j)
        _ ≤ _ := by simpa using Nat.mul_le_mul_right (B ^ k) (hq q hp).2
    · rintro ⟨j, t⟩
      rw [sum_add_distrib, Nat.cast_add]
      simpa only [Intervention.cost, add_comm, add_left_comm, add_assoc] using hz j t
    · rintro ⟨j, t⟩ e
      refine (Nat.add_le_add (hw j t e) ((hw' q hp j).1 e)).trans_eq ?_
      ring
    · refine (q.covers_next (hq q hp).1 x ht).trans ?_
      rw [Fintype.sum_sigma]
      apply sum_le_sum
      intro j _
      simp only [bundle_add, ← sum_mul]
      exact mul_le_mul_left (hs j) _

end OAI.LinearAlgebra.MatrixExponent.Routing.Plan
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

def Factors (F : Type) [Field F] (cost : ℕ) : Prop :=
  ∀ (h : ℕ) (X C A D : Type) [Fintype X] [Fintype C] [Fintype A] [Fintype D]
    (s : X ≃ C × (A × D)) (e : X ↪ B h),
    ∃ f, Cheap F h h (Perm h) (.pair (Perm h) (.pair (Perm h) (Perm h))) f cost ∧
      ∀ (g : Equiv.Perm X), (∀ i, (s (g i)).1 = (s i).1) →
      ∀ y : (Perm h).obj, (∀ i, y (e i) = e (g i)) →
      ∃ u v w : Equiv.Perm X, g = u * v * w ∧
        (∀ i, (s (u i)).1 = (s i).1 ∧ (s (u i)).2.1 = (s i).2.1) ∧
        (∀ i, (s (v i)).1 = (s i).1 ∧ (s (v i)).2.2 = (s i).2.2) ∧
        (∀ i, (s (w i)).1 = (s i).1 ∧ (s (w i)).2.1 = (s i).2.1) ∧
        (∀ i, (f y).1 (e i) = e (u i)) ∧ (∀ i, (f y).2.1 (e i) = e (v i)) ∧
        (∀ i, (f y).2.2 (e i) = e (w i))

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral
open scoped Classical Pointwise

variable {G I K S : Type} [Group G] [MulAction G I] (H : Finset G) (hH : 1 ∈ H)
  (r : ℕ) (g : G) (hg : g ∈ H ^ r)

abbrev board (i : I) : Board H r := Board.choose H r hH g hg ⟨I, i⟩

def labels (i : I) : (board H hH r g hg i).Site ≃ ball H r i :=
  Equiv.ofBijective (Board.name ⟨I, i⟩ (board H hH r g hg i))
    ((Board.valid_iff _ _ _).mp (Board.valid_choose H r hH g hg ⟨I, i⟩)).1

def market : Market I (H ^ r).card where
  size i := (board H hH r g hg i).1.1
  shape i := (board H hH r g hg i).1.2
  name i := (labels H hH r g hg i).toEmbedding.trans (Function.Embedding.subtype _)
  origin i := ((Board.valid_iff _ _ _).mp (Board.valid_choose H r hH g hg ⟨I, i⟩)).2.1
  overlap x := by
    refine ⟨(H ^ r).image (fun a => a • x), Finset.card_image_le, fun i t ht => ?_⟩
    have hx : x ∈ ball H r i := ht ▸ (labels H hH r g hg i t).property
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨a, ha, by simp [← he]⟩

variable [Field K] [Fintype S] [DecidableEq S] (A : Finset (Tensor K S))

theorem market_dst (i : I) :
    (market H hH r g hg).name i ((market H hH r g hg).shape i).dst = g⁻¹ • i :=
  ((Board.valid_iff _ _ _).mp (Board.valid_choose H r hH g hg ⟨I, i⟩)).2.2.1

theorem market_link (i : I) (e : ((market H hH r g hg).shape i).edges) :
    let n := (market H hH r g hg).name i
    link H (n e.val.1) (n e.val.2) ∨ link H (n e.val.2) (n e.val.1) :=
  (((Board.valid_iff _ _ _).mp (Board.valid_choose H r hH g hg ⟨I, i⟩)).2.2.2 _ _).mp e.property

theorem market_edge (i : I) (x y : ball H r i) (he : link H x.val y.val) :
    ((labels H hH r g hg i).symm x, (labels H hH r g hg i).symm y) ∈
      ((market H hH r g hg).shape i).edges := by
  let e := labels H hH r g hg i
  apply (((Board.valid_iff _ _ _).mp (Board.valid_choose H r hH g hg ⟨I, i⟩)).2.2.2 _ _).mpr
  left
  change link H (e (e.symm x)).val (e (e.symm y)).val
  simpa using he

variable [Fintype I]

theorem market_passes (p : (market (I := I) H hH r g hg).Request A → ℝ) (ρ : ℝ) (i : I)
    (hp : let b := market H hH r g hg
      NearPrices ((b.shape i).tensor A) ((b.shape i).demands A) ρ (b.rates A p ∘ b.assign A i)) :
    ∃ P, (P = 0 ∨ ∃ D, P ∈ Tensor.ordinary K (ball H r i) D) ∧
      Passes A (ball H r i) (link H) i (g⁻¹ • i) (p (.inl i)) ((market H hH r g hg).quote A p) ρ P := by
  let b := market (I := I) H hH r g hg
  let e := (labels H hH r g hg i).symm
  change NearPrices _ _ _ (b.rates A p ∘ b.assign A i) at hp
  rw [b.rates_assign] at hp
  obtain ⟨P, hP, he⟩ := BallShape.near_passes A (b.shape i) e (link H)
    (market_edge H hH r g hg i) (p (.inl i)) (b.quote A p) ρ hp
  change Passes _ _ _ (b.name i (b.shape i).src) (b.name i (b.shape i).dst) _ _ _ _ at he
  rw [b.origin, show b.name i (b.shape i).dst = _ from market_dst H hH r g hg i] at he
  exact ⟨P, hP, he⟩

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral
open scoped Classical Pointwise

variable {I G K B : Type} [Group G] [MulAction G I] [Field K] [Fintype B] [DecidableEq B]

namespace BallShape

variable (K) (b : BallShape B)

def wire (e : b.edges) := Tensor.wire K e.val.1 e.val.2 2

def Direct (D : Tensor K B) (d : ℕ) : Prop :=
  ∃ z : b.edges → ℕ, (∑ e, z e) ≤ d ∧ D ≤ Stock.bundle (b.wire K) z

theorem direct_self (x : B) : b.Direct K (Tensor.wire K x x 2) 0 := by
  refine ⟨fun _ => 0, by simp, ?_⟩
  simp [Stock.bundle, Tensor.wire_self K x (n := 2) (by decide)]

theorem direct_step (x y t : B) (d : ℕ) (h : (y, t) ∈ b.edges)
    (h' : b.Direct K (Tensor.wire K x y 2) d) : b.Direct K (Tensor.wire K x t 2) (d + 1) := by
  obtain ⟨z, hz, hz'⟩ := h'
  let e : b.edges := ⟨(y, t), h⟩
  refine ⟨fun i => Stock.copies {e} 1 i + z i, ?_, ?_⟩
  · rw [Finset.sum_add_distrib]
    have he : (∑ i, Stock.copies {e} 1 i) = 1 := by simp [Stock.copies]
    rw [he]
    omega
  · rw [Stock.bundle_add, Stock.bundle_copies, Finset.prod_singleton, pow_one]
    refine (Tensor.wire_triangle K x y t 2).trans ?_
    rw [mul_comm]
    exact Tensor.mul_le_mul_left _ _ _ hz'

end BallShape

theorem market_path (H : Finset G) (hH : 1 ∈ H) (r : ℕ) (g : G) (hg : g ∈ H ^ r)
    (d : ℕ) (hd : d ≤ r) (hgd : g ∈ H ^ d) (i : I) :
    let b := (market H hH r g hg).shape i
    b.Direct K (Tensor.wire K b.src b.dst 2) d := by
  let V := ball H r i
  let e := (labels H hH r g hg i).symm
  let b := (market H hH r g hg).shape i
  let Q (x : I) (n : ℕ) := ∀ hx : x ∈ V, b.Direct K (Tensor.wire K b.src (e ⟨x, hx⟩) 2) n
  have q : Q (g⁻¹ • i) d := by
    refine ball_path hH i (Q := Q) ?_ ?_ hd hgd
    · intro hi
      have he : e ⟨i, hi⟩ = b.src := (labels H hH r g hg i).symm_apply_eq.mpr
        (Subtype.ext ((market H hH r g hg).origin i).symm)
      change b.Direct K (Tensor.wire K b.src (e ⟨i, hi⟩) 2) 0
      rw [he]
      exact b.direct_self K _
    · intro x hx y hy n hxy hx' _
      have he := market_edge H hH r g hg i ⟨x, hx⟩ ⟨y, hy⟩ hxy
      exact b.direct_step K _ _ _ n he (hx' hx)
  have he : e ⟨g⁻¹ • i, mem_ball i hg⟩ = b.dst := (labels H hH r g hg i).symm_apply_eq.mpr
    (Subtype.ext (market_dst H hH r g hg i).symm)
  change b.Direct K (Tensor.wire K b.src b.dst 2) d
  rw [← he]
  exact q (mem_ball i hg)

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral
open scoped Classical

variable {K S B : Type} [Field K] [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B]

theorem BallShape.Direct.mono {b : BallShape B} {D : Tensor K B} {d e : ℕ}
    (h : b.Direct K D d) (he : d ≤ e) : b.Direct K D e := by
  obtain ⟨z, h, h'⟩ := h
  exact ⟨z, h.trans he, h'⟩

theorem BallShape.direct_exists (b : BallShape B) (D : Tensor K B) : ∃ n, b.Direct K D n := by
  let _ : Nonempty B := ⟨b.src⟩
  have hc := b.broadcast (∅ : Finset (Tensor K B))
  rw [BallShape.links, Finset.prod_map] at hc
  change (2 : Tensor K B) ≤ ∏ e, b.wire K e at hc
  obtain ⟨n, hn⟩ := Tensor.exists_bound D
  have he := (Tensor.natCast_le (K := K) (S := B) (Nat.lt_two_pow_self (n := n)).le)
  rw [Nat.cast_pow, Nat.cast_ofNat] at he
  refine ⟨_, fun _ => n, le_rfl, (hn.trans he).trans ?_⟩
  rw [Stock.bundle, Finset.prod_pow]
  exact Tensor.powers_le hc _

def UniformCap (N : ℕ) (A : Finset (Tensor K S)) (M : ℕ) : Prop :=
  ∀ (b : Shape N) (j : b.2.Goods A), b.2.Direct K (b.2.tensor A j) M

theorem uniform_cap (N : ℕ) (A : Finset (Tensor K S)) (d : ℕ) :
    ∃ M : ℕ, d ≤ M ∧ UniformCap N A M := by
  let _ : Fintype (Shape N) := Fintype.ofFinite _
  let J := Σ b : Shape N, b.2.Goods A
  choose n hn using fun j : J => j.1.2.direct_exists (j.1.2.tensor A j.2)
  refine ⟨d + ∑ j, n j, Nat.le_add_right _ _, fun b j => ?_⟩
  refine (hn ⟨b, j⟩).mono ?_
  exact (Finset.single_le_sum (fun i _ => Nat.zero_le (n i)) (Finset.mem_univ _)).trans
    (Nat.le_add_left _ _)

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral
open scoped BigOperators Classical Pointwise

variable {I G K S : Type} [Field K] [Fintype S] [DecidableEq S] [Fintype I] [Nonempty I]

def Market.Frequent {N : ℕ} (b : Market I N) (A : Finset (Tensor K S)) (ρ d : ℝ) : Prop :=
  ∀ p : b.Request A → ℝ, (∀ i, |p (.inl i)| ≤ d) → 1201 < (𝔼 i, p (.inl i)) →
    ∃ J : Finset I, ρ * Fintype.card I < J.card ∧ ∀ i ∈ J, b.Fails A p ρ i

variable [Group G] [MulAction G I]

theorem market_frequent (H : Finset G) (hH : 1 ∈ H) (r : ℕ) (g : G) (hg : g ∈ H ^ r)
    (A : Finset (Tensor K S)) (ρ d : ℝ)
    (h : ∀ (v : I → ℝ) (x : (S → I) → Tensor K S → ℝ) (good : Set I),
      (∀ i, |v i| ≤ d) → badFraction good ≤ ρ →
      (∀ i ∈ good, ∃ P : Tensor K (ball H r i) → ℝ,
        (P = 0 ∨ ∃ D, P ∈ Tensor.ordinary K (ball H r i) D) ∧
        Passes A (ball H r i) (link H) i (g⁻¹ • i) (v i) x ρ P) →
      (𝔼 i, v i) ≤ 1201) : (market (I := I) H hH r g hg).Frequent A ρ d := by
  let b := market (I := I) H hH r g hg
  intro p hp h₀
  let J := Finset.univ.filter (b.Fails A p ρ)
  let good := {i | ¬ b.Fails A p ρ i}
  refine ⟨J, ?_, fun i hi => (Finset.mem_filter.mp hi).2⟩
  by_contra! hsmall
  apply h₀.not_ge
  apply h _ (b.quote A p) good hp
  · rw [badFraction, Fintype.expect_eq_sum_div_card, div_le_iff₀ (by positivity)]
    simp only [J, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hsmall
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hsmall
    by_cases h : b.Fails A p ρ i <;> simp [good, h]
  · intro i hi
    exact market_passes H hH r g hg A p ρ i (not_not.mp hi)

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Market

open Spectral
open scoped Classical BigOperators

variable {I S K : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [Field K]
  {N : ℕ} (b : Market I N) (A : Finset (Tensor K S))

def payload : Finset (b.Request A) := Finset.univ.map Function.Embedding.inl

omit [DecidableEq I] [DecidableEq S] in
theorem card_payload : (b.payload A).card = Fintype.card I := by simp [payload]

def cap (d M : ℕ) : b.Request A → ℝ := Sum.elim (fun _ => d) (fun _ => M)

variable {A} {M : ℕ} {ρ : ℝ}

def Allowed (a : Atlas N A M ρ) (m : ℕ) (q : Intervention (b.Request A) b.Edge) : Prop :=
  q.Covers (b.tensor A ∘ Sum.inl) (b.tensor A ∘ Sum.inr) ∧
  (∀ u i, q.put u i ≤ N * (a.capacity * m)) ∧
  ∃ (J : Finset I) (moves : (i : J) → (b.code i).Move A),
    (∀ i : J, moves i ∈ a.menu (b.code i)) ∧
    q = Intervention.parallel (fun i : J => b.batch A i (moves i) m)

theorem high_price_round [Nonempty I] [Nonempty S]
    (a : Atlas N A M ρ) (hM : 1 ≤ M) (m d : ℕ) (hd : d ≤ M)
    (hf : b.Frequent A ρ d)
    (p : b.Request A → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ b.cap A d M i)
    (h : 1201 * (b.payload A).card < ∑ i ∈ b.payload A, p i) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (q : J → Intervention (b.Request A) b.Edge),
      ρ * (b.payload A).card ≤ Fintype.card J ∧ Intervention.Overlap q N ∧
      (∀ j, (q j).Efficient p a.margin a.capacity m) ∧ b.Allowed a m (Intervention.parallel q) := by
  have hp' (i) : p i ∈ Set.Icc 0 (M : ℝ) := by
    refine ⟨(hp i).1, (hp i).2.trans ?_⟩
    cases i with
    | inl x => exact Nat.cast_le.mpr hd
    | inr x => exact le_rfl
  have hp'' (i) : |p (.inl i)| ≤ d := by
    rw [abs_of_nonneg (hp _).1]
    exact (hp _).2
  have h' : 1201 < (𝔼 i, p (.inl i)) := by
    rw [Fintype.expect_eq_sum_div_card, lt_div_iff₀ (by positivity)]
    rw [card_payload, payload, Finset.sum_map] at h
    exact h
  obtain ⟨J, hJ, hj⟩ := hf p hp'' h'
  choose moves hmove htrade using fun i : J =>
    b.choose_batch a (by exact_mod_cast hM) p hp' i (hj _ i.property)
  let q := fun i : J => b.batch A i (moves i) m
  have ho : Intervention.Overlap q N := b.batch_overlap J moves m
  have he (i : J) : (q i).Efficient p a.margin a.capacity m := (htrade i m).2
  refine ⟨J, inferInstance, inferInstance, q, ?_, ho, he,
    Intervention.parallel_covers q (fun i => (htrade i m).1), ?_, J, moves, hmove, rfl⟩
  · simpa only [card_payload, Fintype.card_coe] using hJ.le
  · exact fun u i => (Intervention.parallel_bounds q ho he i).2.2 u

end OAI.LinearAlgebra.MatrixExponent.Routing.Market
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral Stock Finset
open scoped Classical

variable {I E J K S : Type} [Fintype I] [DecidableEq I] [DecidableEq E] [Fintype J] [DecidableEq J]
  [Field K] [Fintype S]

omit [Fintype I] in
theorem Proposal.trade_core {T : J → Tensor K S} {H : ℝ} (q : Proposal T H)
    (g : J → I ⊕ E) (hg : Function.Injective g) (u : Finset J) (m C : ℕ)
    (ho : ∀ j, ∑ k, q.move.count j k ≤ C) (h : (q.trade g u m).choice) (e : E) :
    (q.trade g u m).core h e ≤ (q.move.bits + C) * m := by
  by_cases hz : (q.trade g u m).core h e = 0
  · rw [hz]; exact Nat.zero_le _
  obtain ⟨j, hj, _⟩ := collect_nonzero hz
  change collect g _ (.inr e) ≤ _
  rw [← hj, collect_inj hg, Proposal.output, add_mul]
  apply Nat.add_le_add
  · unfold Stock.copies
    split <;> simp
  · calc
      _ ≤ ∑ k, C * h.val k := by
        apply sum_le_sum
        intro k _
        apply Nat.mul_le_mul_right
        exact (sum_le_sum_of_subset (filter_subset _ _)).trans (ho k)
      _ = _ := by rw [← mul_sum, mem_histograms.mp h.property]

omit [Fintype I] in
theorem Proposal.trade_edge {T : J → Tensor K S} {H : ℝ} (q : Proposal T H)
    (g : J → I ⊕ E) (u : Finset J) (m : ℕ) (h : (q.trade g u m).choice) (e : E)
    (hn : (q.trade g u m).core h e ≠ 0) : ∃ j, g j = .inr e := by
  obtain ⟨j, hj, _⟩ := collect_nonzero hn
  exact ⟨j, hj⟩

variable [DecidableEq S] {A : Finset (Tensor K S)} {N M : ℕ} {ρ : ℝ}

theorem Market.width (b : Market I N) (a : Atlas N A M ρ) (C : ℕ)
    (hc : ∀ s q, q ∈ a.menu s → q.move.bits ≤ C)
    (m : ℕ) (q : Intervention (b.Request A) b.Edge) (hq : b.Allowed a m q)
    (h : q.choice) (e : b.Edge) : q.core h e ≤ (C + a.capacity) * m := by
  obtain ⟨_, _, J, moves, hm, rfl⟩ := hq
  let v (j : J) := (b.batch A j (moves j) m).core (h j) e
  have zero (j : J) (hj : j.val ≠ e.1) : v j = 0 := by
    by_contra hn
    obtain ⟨i, hi⟩ := (moves j).trade_edge _ _ _ _ _ hn
    rcases i with x | y
    · contradiction
    · exact hj (congrArg Sigma.fst (Sum.inr.inj hi))
  change (∑ j, v j) ≤ _
  by_cases he : e.1 ∈ J
  · let j : J := ⟨e.1, he⟩
    rw [Fintype.sum_eq_single j (fun i hi => zero i fun h => hi (Subtype.ext h))]
    exact ((moves j).trade_core _ (b.assign_injective _ _) _ _ _ (a.small _ _ (hm j)).2 _ e).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (hc _ _ (hm j)) _))
  · rw [sum_eq_zero (fun j _ => zero j fun h => he (h ▸ j.property))]
    exact Nat.zero_le _

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Atlas

open Spectral Finset

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S]
  {N : ℕ} {A : Finset (Tensor K S)} {ρ : ℝ}

theorem bound {M : ℝ} (a : Atlas N A M ρ) (f : (b : Shape N) → b.Move A → ℕ) :
    ∃ D, ∀ b q, q ∈ a.menu b → f b q ≤ D := by
  classical
  let _ : Fintype (Shape N) := Fintype.ofFinite _
  let g (b : Shape N) := (a.menu b).sup (f b)
  exact ⟨univ.sup g, fun b q h =>
    (le_sup (f := f b) h).trans (le_sup (f := g) (mem_univ b))⟩

theorem card_choice {M : ℕ} (a : Atlas N A M ρ) :
    ∃ C : ℕ, ∀ (I : Type) [Fintype I] [DecidableEq I] (b : Market I N) (m : ℕ)
      (q : Intervention (b.Request A) b.Edge),
      b.Allowed a m q → Fintype.card q.choice ≤ (m + 1) ^ (C * Fintype.card I) := by
  classical
  obtain ⟨C, hC⟩ := a.bound (fun _ q => Fintype.card q.move.letter)
  refine ⟨C, fun I _ _ b m q h => ?_⟩
  obtain ⟨_, _, J, moves, hm, rfl⟩ := h
  change Fintype.card (∀ i : J, ↥(histograms (moves i).move.letter m)) ≤ _
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _ : J, (m + 1) ^ C := by
      apply prod_le_prod
      intro i _
      rw [Fintype.card_coe]
      exact (card_histograms _ _).trans (Nat.pow_le_pow_right (by omega) (hC _ _ (hm i)))
    _ = (m + 1) ^ (C * J.card) := by rw [prod_const, card_univ, Fintype.card_coe, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left C (card_le_univ J))

end OAI.LinearAlgebra.MatrixExponent.Routing.Atlas
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral
open scoped Classical Pointwise

variable {S K : Type} [Fintype S] [Nonempty S] [DecidableEq S] [Field K]
  {N M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)}

theorem Atlas.plan (a : Atlas N A M ρ) (hM : 1 ≤ M) (hρ : 0 < ρ) :
    ∃ k t : ℕ, ∀ w ≥ t, ∃ h : ℕ, 2 ^ h ≤ w ∧
      ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (b : Market I N) (d : ℕ), d ≤ M →
        b.Frequent A ρ d → Plan (b.cap A d M) (b.Allowed a (2 ^ h))
          (1203 * Fintype.card I * w) k (Stock.copies (b.payload A) w) 0 := by
  let C := max M (1 + N ^ Fintype.card S * A.card)
  obtain ⟨k, t, ht⟩ := plan_of_overlap N a.capacity C a.positive hρ (show (0 : ℝ) ≤ 1201 by norm_num)
  refine ⟨k, t, fun w hw => ?_⟩
  obtain ⟨h, hh, hplan⟩ := ht w hw
  refine ⟨h, hh, fun I _ _ _ b d hd hf => ?_⟩
  rw [show (1203 : ℝ) = 1201 + 2 by norm_num, ← b.card_payload A]
  apply hplan
  · rw [← Finset.card_pos, b.card_payload]
    exact Fintype.card_pos
  · rw [b.card_payload, mul_comm]
    exact (b.card_request A).trans (Nat.mul_le_mul_left _ (le_max_right _ _))
  · intro i
    cases i with
    | inl x => exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (hd.trans (le_max_left _ _))⟩
    | inr x => exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (le_max_left _ _)⟩
  · exact b.high_price_round a hM (2 ^ h) d hd hf

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Market
open Spectral
open scoped Classical

variable {I S K : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [Field K]
  {N d M : ℕ} (b : Market I N) (A : Finset (Tensor K S))

def ready (d : ℕ) : Prop :=
  ∀ i, (b.shape i).Direct K ((b.shape i).tensor A (.inl none)) d

theorem supply_route (i : I) (j : BallShape.Requests (b.Site i) A)
    (h : (b.shape i).Direct K ((b.shape i).tensor A (.inl j)) d) :
    ∃ z : b.Edge → ℕ, (∑ e, z e) ≤ d ∧
      b.tensor A (.inl (b.request A i j)) ≤ Stock.bundle (b.tensor A ∘ Sum.inr) z ∧
      ∀ e, z e ≠ 0 → e.1 = i := by
  obtain ⟨z, hz, hz'⟩ := h
  let g : (b.shape i).edges → b.Edge := fun e => ⟨i, e⟩
  refine ⟨Stock.collect g z, ?_, ?_, ?_⟩
  · rw [show (∑ e, Stock.collect g z e) = ∑ e, z e from Finset.sum_fiberwise _ _ _]
    exact hz
  · rw [Stock.bundle_collect]
    let F : Tensor K (b.Site i) →* Tensor K I :=
      { toFun := Tensor.place (b.name i)
        map_one' := Tensor.place_one _
        map_mul' := Tensor.place_mul _ }
    have he : F ((b.shape i).tensor A (.inl j)) ≤ F (Stock.bundle ((b.shape i).wire K) z) :=
      Tensor.place_mono _ hz'
    refine (b.place_tensor A i (.inl j)).symm.le.trans (he.trans_eq ?_)
    unfold Stock.bundle
    rw [map_prod]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [map_pow]
    exact congrArg (· ^ z e) (b.place_tensor A i (.inr e))
  · intro e he
    obtain ⟨k, hk, _⟩ := Stock.collect_nonzero he
    exact congrArg Sigma.fst hk.symm

omit [Fintype I] [DecidableEq I] in
theorem local_count (i : I) :
    Fintype.card (BallShape.Requests (b.Site i) A) ≤ 1 + N ^ Fintype.card S * A.card := by
  simp only [BallShape.Requests, Fintype.card_option, Fintype.card_prod, Fintype.card_fun,
    Site, Fintype.card_fin, add_comm 1]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.lt_succ_iff.mp (b.size i).isLt) _)) _

theorem supply (h : b.ready A d) (hd : d ≤ M) (hM : UniformCap N A M) :
    ∃ z : b.Request A → b.Edge → ℕ,
      (∀ x, (∑ e, z x e : ℕ) ≤ b.cap A d M x ∧
        b.tensor A (.inl x) ≤ Stock.bundle (b.tensor A ∘ Sum.inr) (z x)) ∧
      ∀ e, ∑ x, z x e ≤ (1 + N ^ Fintype.card S * A.card) * M := by
  let U (i : I) := Finset.univ.image (b.request A i)
  have hu (i) : (U i).card ≤ 1 + N ^ Fintype.card S * A.card :=
    Finset.card_image_le.trans (b.local_count A i)
  have each (x : b.Request A) : ∃ z : b.Edge → ℕ,
      (∑ e, z e : ℕ) ≤ b.cap A d M x ∧
      b.tensor A (.inl x) ≤ Stock.bundle (b.tensor A ∘ Sum.inr) z ∧
      ∀ e, z e ≠ 0 → x ∈ U e.1 := by
    rcases x with i | ⟨⟨z, ⟨i, u⟩, rfl⟩, j⟩
    · obtain ⟨z, hz, ht, hu⟩ := b.supply_route A i none (h i)
      refine ⟨z, Nat.cast_le.mpr hz, ht, fun e he => ?_⟩
      rw [hu e he]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ none)
    · let a := some (u, j)
      obtain ⟨z, hz, ht, hu⟩ := b.supply_route A i a (hM (b.code i) (.inl a))
      refine ⟨z, Nat.cast_le.mpr hz, ht, fun e he => ?_⟩
      rw [hu e he]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
  choose z hz ht he using each
  refine ⟨z, fun x => ⟨hz x, ht x⟩, fun e => ?_⟩
  rw [← Finset.sum_subset (Finset.subset_univ (U e.1))
    (fun x _ hx => Classical.byContradiction (fun hn => hx (he x e hn)))]
  calc
    _ ≤ ∑ _ ∈ U e.1, M := Finset.sum_le_sum fun x _ => by
      have hcap : b.cap A d M x ≤ M := by cases x <;> simp [cap, hd]
      exact (Finset.single_le_sum (fun i _ => Nat.zero_le (z x i)) (Finset.mem_univ e)).trans
        (Nat.cast_le.mp ((hz x).trans hcap))
    _ ≤ _ := by simpa using Nat.mul_le_mul_right M (hu e.1)

end OAI.LinearAlgebra.MatrixExponent.Routing.Market
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral Stock
open scoped Classical

variable {S K : Type} [Fintype S] [Nonempty S] [DecidableEq S] [Field K]
  {N M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)}

theorem Atlas.core_protocol (a : Atlas N A M ρ) (hM : 1 ≤ M) (hρ : 0 < ρ)
    (hc : UniformCap N A M) :
    ∃ C R t : ℕ, ∀ w ≥ t, ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I]
      (b : Market I N) (d : ℕ), d ≤ M → b.ready A d → b.Frequent A ρ d →
      ∃ (J : Type) (_ : Fintype J) (z : J → b.Edge → ℕ),
        Fintype.card J ≤ (w + 1) ^ (C * Fintype.card I) ∧
        (∀ j, ∑ e, z j e ≤ 1203 * Fintype.card I * w) ∧ (∀ j e, z j e ≤ R * w) ∧
        (∏ i : I, Tensor.wire K i (b.name i (b.shape i).dst) 2) ^ w ≤
          ∑ j, bundle (b.tensor A ∘ Sum.inr) (z j) := by
  obtain ⟨k, t, ht⟩ := a.plan hM hρ
  obtain ⟨C, hC⟩ := a.card_choice
  obtain ⟨L, hL⟩ := a.bound (fun _ q => q.move.bits)
  let U := max (L + a.capacity) (N * a.capacity)
  let D := (1 + N ^ Fintype.card S * A.card) * M
  refine ⟨C * k, k * U + (1 + k * U) * D, t, fun w hw I _ _ _ b d hd hr hf => ?_⟩
  obtain ⟨h, hh, hp⟩ := ht w hw
  obtain ⟨z₀, hz, he⟩ := b.supply A hr hd hc
  have hq (q) (hq : b.Allowed a (2 ^ h) q) :
      q.Covers (b.tensor A ∘ Sum.inl) (b.tensor A ∘ Sum.inr) ∧
        Fintype.card q.choice ≤ (w + 1) ^ (C * Fintype.card I) :=
    ⟨hq.1, (hC I b _ _ hq).trans (Nat.pow_le_pow_left (Nat.add_le_add_right hh _) _)⟩
  have hwide (q) (hq : b.Allowed a (2 ^ h) q) (j : q.choice) :
      (∀ e, q.core j e ≤ U * w) ∧ ∀ i, q.put j i ≤ U * w := by
    constructor
    · intro e
      exact (b.width a L hL _ _ hq j e).trans (Nat.mul_le_mul (le_max_left _ _) hh)
    · intro i
      have ht := hq.2.1 j i
      rw [← mul_assoc] at ht
      exact ht.trans (Nat.mul_le_mul (le_max_right _ _) hh)
  have hstart (i) : Stock.copies (b.payload A) w i ≤ w := by unfold Stock.copies; split <;> simp
  obtain ⟨J, _, z, hs, hv, hl, ht⟩ := (hp I b d hd hf).cover
    (b.tensor A ∘ Sum.inl) (b.tensor A ∘ Sum.inr) ((w + 1) ^ (C * Fintype.card I)) (by positivity)
    z₀ hz hq he hstart hwide
  refine ⟨J, inferInstance, z, ?_, fun j => ?_, fun j e => ?_, ?_⟩
  · rw [← pow_mul, mul_right_comm C] at hs
    exact hs
  · have h := hv j
    rw [zero_add] at h
    exact_mod_cast h
  · exact (hl j e).trans_eq (by unfold D; ring)
  · rw [bundle_copies, Market.payload, Finset.prod_map] at ht
    exact ht

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral
open scoped Classical Pointwise

variable {k G J E A B E' A' B' : Type} [Field k] [Group G]

structure Parameters (k : Type) [Field k] (K : J → Subgroup G) (g : G) where
  sites : Finset G
  start : 1 ∈ sites
  core : Finset G
  unit : 1 ∈ core
  hop : (↑core : Set G) ⊆ hops K
  path : ℕ
  radius : ℕ
  path_pos : 0 < path
  path_le : path ≤ radius
  route : g ∈ core ^ path
  reach : g ∈ core ^ radius
  table : Finset (Tensor k sites)
  nz : 0 ∉ table
  tolerance : ℝ
  pos : 0 < tolerance
  limit : ℕ
  pay : path ≤ limit
  local_supply : UniformCap (core ^ radius).card table limit
  offers : Atlas (core ^ radius).card table limit tolerance
  frequent : ∀ (I : Type) [Fintype I] [Nonempty I] [MulAction G I],
    (market (I := I) core unit radius g reach).Frequent table tolerance path

variable {K : J → Subgroup G} {g : G}

namespace Parameters

abbrev balls (a : Parameters k K g) (I : Type) [MulAction G I] :=
  market (I := I) a.core a.unit a.radius g a.reach

theorem ready (a : Parameters k K g) (I : Type) [MulAction G I] :
    (a.balls I).ready a.table a.path :=
  fun i => market_path _ _ _ _ _ _ a.path_le a.route i

theorem core_protocol (a : Parameters k K g) :
    ∃ C R t : ℕ, ∀ w ≥ t, ∀ (I : Type) [Fintype I] [Nonempty I] [MulAction G I],
      let b := a.balls I
      ∃ (L : Type) (_ : Fintype L) (z : L → b.Edge → ℕ),
        Fintype.card L ≤ (w + 1) ^ (C * Fintype.card I) ∧
        (∀ j, ∑ e, z j e ≤ 1203 * Fintype.card I * w) ∧ (∀ j e, z j e ≤ R * w) ∧
        (∏ i : I, Tensor.wire k i (g⁻¹ • i) 2) ^ w ≤
          ∑ j, Stock.bundle (b.tensor a.table ∘ Sum.inr) (z j) := by
  let _ : Nonempty a.sites := ⟨⟨1, a.start⟩⟩
  obtain ⟨C, R, t, h⟩ := a.offers.core_protocol (a.path_pos.trans_le a.pay) a.pos a.local_supply
  refine ⟨C, R, t, fun w hw I _ _ _ => ?_⟩
  have he := h w hw I (a.balls I) _ a.pay (a.ready I) (a.frequent I)
  simpa only [balls, market_dst] using he

end Parameters

variable [Fintype E] [Fintype A] [Fintype E'] [Fintype A']
  [Nonempty E] [Nonempty A] [Nonempty E'] [Nonempty A'] [Nonempty J]
  {p : E → A} {l : E → B} {p' : E' → A'} {l' : E' → B'}

theorem Rigid.parameters (hgen : iSup K = ⊤) (h : Rigid (hops K) p l p' l')
    (hm : HasModels k p l p' l') (g : G) : Nonempty (Parameters k K g) := by
  obtain ⟨S, H, d, r, T, ρ, hS, hH, _, hhop, hd, hdr, hgd, hT, hρ, hh⟩ :=
    Rigid.finite_detection K hgen h hm g
  have hgr := Finset.pow_subset_pow_right hH hdr hgd
  let _ : Nonempty S := ⟨⟨1, hS⟩⟩
  obtain ⟨M, hdM, hM⟩ := uniform_cap (H ^ r).card T d
  obtain ⟨a⟩ := atlas (H ^ r).card T hT M hρ
  exact ⟨⟨S, hS, H, hH, hhop, d, r, hd, hdr, hgd, hgr, T, hT, ρ, hρ, M, hdM, hM, a,
    fun I _ _ _ => market_frequent H hH r g hgr T ρ d (hh I)⟩⟩

end OAI.LinearAlgebra.MatrixExponent.Routing
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring

open scoped Classical
open Equiv

variable {F J : Type} [Field F] {X : J → Type} {h : J → ℕ} {e : ∀ j, X j ↪ B (h j)}

abbrev Family (X : J → Type) := ∀ j, Equiv.Perm (X j) → Equiv.Perm (X j)

abbrev pack {T : Type} {h : ℕ} (i : T ↪ B h) (g : Equiv.Perm T) : (Perm h).obj :=
  ⇑(Equiv.Perm.viaEmbeddingHom i g)

def Efficient (F : Type) [Field F] (e : ∀ j, X j ↪ B (h j)) (g : Family X) : Prop :=
  ∃ c : ℕ, ∀ j, ∃ f, Cheap F (h j) (h j) (Perm (h j)) (Perm (h j)) f c ∧
    ∀ p, f (pack (e j) p) = pack (e j) (g j p)

private theorem perm_width (h : ℕ) : (Perm h).width ≤ 2 ^ h * (100 + h) ^ 1 := by
  simp [Perm]

theorem efficient_fixed (F : Type) [Field F] (e : ∀ j, X j ↪ B (h j))
    (g : ∀ j, Equiv.Perm (X j)) : Efficient F e (fun j _ => g j) :=
  ⟨2, fun j => ⟨_, Cheap.const F (perm_width _) (perm_width _) (pack (e j) (g j)), fun _ => rfl⟩⟩

theorem efficient_target (F : Type) [Field F] (e : ∀ j, X j ↪ B (h j)) :
    Efficient F e (fun _ p => p) :=
  ⟨2, fun _ => ⟨_, Cheap.id F (perm_width _), fun _ => rfl⟩⟩

variable {g g' : Family X}

theorem Efficient.mul (hg : Efficient F e g) (hg' : Efficient F e g') : Efficient F e (g * g') := by
  obtain ⟨c, hc⟩ := hg
  obtain ⟨d, hd⟩ := hg'
  refine ⟨max (max c d + 1) 8 + 1, fun j => ?_⟩
  obtain ⟨u, hu, he⟩ := hc j
  obtain ⟨v, hv, hf⟩ := hd j
  refine ⟨_, (hu.pair hv).comp (Cheap.lookup F (h j) (h j) (.addr (h j)) le_rfl (by simp)), ?_⟩
  intro p
  simp only [Function.comp_apply, he, hf, Pi.mul_apply, pack, map_mul]
  rfl

private def clean {T : Type} {n : ℕ} (i : T ↪ B n) (x : (Perm n).obj) (a : B n) :=
  if a ∈ Set.range i then x a else a

private theorem cheap_clean {T : Type} {n : ℕ} (i : T ↪ B n) :
    Cheap F n n (Perm n) (Perm n) (clean i) 2 := by
  have he (x : (Perm n).pins → Bool) (a : B n) (b : slots (word n)) :
      ((Perm n).code ∘ clean i ∘ (Perm n).code.symm) x (a, b) =
        if a ∈ Set.range i then x (a, b) else (Format.addr n).code a b := by
    change (Format.addr n).code (clean i ((Perm n).code.symm x) a) b = _
    unfold clean
    split
    · exact congrFun ((Perm n).code.apply_symm_apply x) (a, b)
    · rfl
  have hc : Install.Depends ((Perm n).code ∘ clean i ∘ (Perm n).code.symm) 1 := by
    rintro ⟨a, b⟩
    refine ⟨{(a, b)}, by simp, fun x y h => ?_⟩
    rw [he, he, h (a, b) (Finset.mem_singleton_self _)]
  refine ⟨_, hc.bnet F, ?_⟩
  change (Perm n).width + (Perm n).width + ((Perm n).width + 34 * (Perm n).width) ≤ _
  simp only [Perm, Format.width_vec, Format.width_addr]
  calc
    _ = 2 ^ n * (37 * n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)

theorem efficient_of_on
    {c : ℕ} (hh : ∀ j, ∃ f, Cheap F (h j) (h j) (Perm (h j)) (Perm (h j)) f c ∧
      ∀ p a, f (pack (e j) p) (e j a) = e j (g j p a)) : Efficient F e g := by
  refine ⟨max c 2 + 1, fun j => ?_⟩
  obtain ⟨f, hf, he⟩ := hh j
  refine ⟨_, hf.comp (cheap_clean (e j)), fun p => ?_⟩
  funext a
  change clean (e j) _ a = (g j p).viaEmbedding (e j) a
  unfold clean
  split
  · rename_i ha
    obtain ⟨b, rfl⟩ := ha
    rw [Equiv.Perm.viaEmbedding_apply]
    exact he _ _
  · exact (Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ ‹_›).symm

variable [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]

theorem Efficient.factor {C A D : J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (D j)]
    (s : ∀ j, X j ≃ C j × (A j × D j)) {c : ℕ} (H : Factors F c) (hg : Efficient F e g)
    (hf : ∀ j p x, (s j (g j p x)).1 = (s j x).1) :
    ∃ u v w : Family X, Efficient F e u ∧ Efficient F e v ∧ Efficient F e w ∧ g = u * v * w ∧
      (∀ j p x, (s j (u j p x)).1 = (s j x).1 ∧ (s j (u j p x)).2.1 = (s j x).2.1) ∧
      (∀ j p x, (s j (v j p x)).1 = (s j x).1 ∧ (s j (v j p x)).2.2 = (s j x).2.2) ∧
      (∀ j p x, (s j (w j p x)).1 = (s j x).1 ∧ (s j (w j p x)).2.1 = (s j x).2.1) := by
  have (j : J) : Finite (C j) := Finite.of_surjective (fun x => (s j x).1) (by
    intro a
    exact ⟨(s j).symm (a, (s j (Classical.arbitrary _)).2), by simp⟩)
  let (j : J) : Fintype (C j) := Fintype.ofFinite _
  choose f hc he using fun j => H (h j) _ _ _ _ (s j) (e j)
  obtain ⟨d, hd⟩ := hg
  choose f' hc' he' using hd
  have hy (j) (p : Equiv.Perm (X j)) (x : X j) :
      f' j (pack (e j) p) (e j x) = e j (g j p x) := by
    rw [he']
    exact Equiv.Perm.viaEmbedding_apply _ _ _
  choose u v w heq hu hv hw hu' hv' hw' using
    fun j p => he j (g j p) (hf j p) _ (hy j p)
  have hb (j) := (hc' j).comp (hc j)
  refine ⟨u, v, w, ?_, ?_, ?_, funext (fun j => funext (heq j)), hu, hv, hw⟩
  · exact efficient_of_on (fun j => ⟨_, (hb j).fst, hu' j⟩)
  · exact efficient_of_on (fun j => ⟨_, (hb j).snd.fst, hv' j⟩)
  · exact efficient_of_on (fun j => ⟨_, (hb j).snd.snd, hw' j⟩)

end OAI.LinearAlgebra.MatrixExponent.Coloring
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring

open scoped Classical
variable {F J : Type} [Field F] {X : J → Type} {h : J → ℕ} {e : ∀ j, X j ↪ B (h j)}

theorem Efficient.inv {g : Family X} (hg : Efficient F e g) : Efficient F e g⁻¹ := by
  obtain ⟨c, hc⟩ := hg
  refine ⟨max c 100 + 1, fun j => ?_⟩
  obtain ⟨f, hf, he⟩ := hc j
  obtain ⟨v, hv, hi⟩ := cheap_inverse F (h j)
  refine ⟨_, hf.comp hv, fun p => ?_⟩
  simp only [Function.comp_apply, he, pack, Pi.inv_apply, map_inv]
  exact hi _

variable (F e)

def controllers : Subgroup (Family X) where
  carrier := {g | Efficient F e g}
  one_mem' := efficient_fixed F e 1
  mul_mem' := Efficient.mul
  inv_mem' := Efficient.inv

def target : controllers F e := ⟨fun _ p => p, efficient_target F e⟩

def read (t : ∀ j, Equiv.Perm (X j)) : controllers F e →* (∀ j, Equiv.Perm (X j)) where
  toFun g j := g.val j (t j)
  map_one' := rfl
  map_mul' _ _ := rfl

def run (j : J) (p : Equiv.Perm (X j)) : controllers F e →* Equiv.Perm (X j) where
  toFun g := g.val j p
  map_one' := rfl
  map_mul' _ _ := rfl

variable [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]

def system {c : ℕ} (H : Factors F c) : Routing.PermSystem X (controllers F e) where
  World := ∀ j, Equiv.Perm (X j)
  read := read F e
  fixed g := ⟨fun j _ => g j, efficient_fixed F e g⟩
  read_fixed _ _ := rfl
  factor s g hg := by
    have hf (j : J) (p : Equiv.Perm (X j)) (x : X j) :
        (s j (g.val j p x)).1 = (s j x).1 := by
      let t := Function.update (fun j => (1 : Equiv.Perm (X j))) j p
      have he := hg t j x
      change (s j (g.val j (t j) x)).1 = _ at he
      simpa [t] using he
    obtain ⟨u, v, w, hu, hv, hw, he, hu', hv', hw'⟩ := Efficient.factor s H g.property hf
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩, Subtype.ext he,
      fun t j => hu' j (t j), fun t j => hv' j (t j), fun t j => hw' j (t j)⟩

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral Coloring
open scoped Pointwise BigOperators Classical

structure Routes (F : Type) [Field F] (m : ℕ) where
  labels : ℕ → Type
  [finiteLabels : ∀ h, Fintype (labels h)]
  [inhabitedLabels : ∀ h, Nonempty (labels h)]
  size : ∀ h, 2 ^ h ≤ Fintype.card (labels h) ∧ Fintype.card (labels h) < 2 ^ (h + 1)
  embed : ∀ h, labels h ↪ Coloring.B (h + 1)
  base : ∀ h, Coloring.B h ↪ labels h
  initial : ∀ h i, (embed h (base h i)).val = i.val
  Plane : Type
  moves : Plane → Subgroup (controllers F embed)
  params : Parameters F moves (Coloring.target F embed)⁻¹
  overhead : ℕ
  groups : ∀ g ∈ params.core, ∀ h : ℕ, ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B)
    (f : labels h ≃ A × B), Fintype.card B ≤ 2 ^ (h / m + overhead) ∧
      ∀ σ i, (f (g.val h σ i)).1 = (f i).1

instance proofInstance025_1 : ProjectionType (@Routes.finiteLabels) := @Routes.finiteLabels
instance proofInstance025_2 : ProjectionType (@Routes.inhabitedLabels) := @Routes.inhabitedLabels

variable {F : Type} [Field F] {m : ℕ}

abbrev Routes.onLabels (T : Routes F m) (h : ℕ) (σ : Equiv.Perm (T.labels h)) :
    MulAction (controllers F T.embed) (Coloring.B (h + 1)) :=
  MulAction.compHom _ ((Equiv.Perm.viaEmbeddingHom (T.embed h)).comp (Coloring.run F T.embed h σ))

abbrev Routes.action (T : Routes F m) (h : ℕ) (σ : Equiv.Perm (Coloring.B h)) :
    MulAction (controllers F T.embed) (Coloring.B (h + 1)) :=
  T.onLabels h (σ.viaEmbedding (T.base h))

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Coloring
open scoped Classical

private def extendWord : (h : ℕ) → Val (word h) → Val (word (h + 1))
  | 0, _ => (false, ())
  | h + 1, x => (x.1, extendWord h x.2)

private theorem extend_value (h : ℕ) (x : Val (word h)) :
    Lookup.value (h + 1) (extendWord h x) = Lookup.value h x := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change _ + 2 * Lookup.value (h + 1) (extendWord h x.2) = _
    rw [ih]
    rfl

private theorem extend_bits (h : ℕ) (j : slots (word (h + 1))) :
    (∃ i : slots (word h), ∀ x, bits (word (h + 1)) (extendWord h x) j = bits (word h) x i) ∨
      ∀ x, bits (word (h + 1)) (extendWord h x) j = false := by
  induction h with
  | zero =>
    right
    cases j with
    | inl => exact fun _ => rfl
    | inr a => exact a.elim
  | succ h ih =>
    cases j with
    | inl a => exact .inl ⟨.inl a, fun _ => rfl⟩
    | inr j =>
      rcases ih j with ⟨i, hi⟩ | hi
      · exact .inl ⟨.inr i, fun x => hi x.2⟩
      · exact .inr (fun x => hi x.2)

private theorem lower_code (h : ℕ) (k : B h) :
    (Format.addr (h + 1)).code (lowerHalf h k) =
      bits (word (h + 1)) (extendWord h ((Control.index h).symm k)) := by
  apply (Control.decode (h + 1)).injective
  rw [show (Format.addr (h + 1)).code = (Control.decode (h + 1)).symm from rfl,
    Equiv.apply_symm_apply, Control.decode, Equiv.trans_apply, Equiv.symm_apply_apply]
  apply Fin.ext
  change k.val = Lookup.value _ (extendWord _ _)
  rw [extend_value]
  exact (Lookup.value_bits k.isLt).symm

private theorem cheap_inflate (F : Type) [Field F] (h : ℕ) :
    Cheap F (h + 1) (h + 1) (Perm h) (Perm (h + 1)) (inflate h) 2 := by
  let f := (Perm (h + 1)).code ∘ inflate h ∘ (Perm h).code.symm
  have hc : Install.Depends f 1 := by
    rintro ⟨a, b⟩
    have he (x) : f x (a, b) = (Format.addr (h + 1)).code (inflate h ((Perm h).code.symm x) a) b := rfl
    by_cases ha : a.val < 2 ^ h
    · let k : B h := ⟨a.val, ha⟩
      have he' (x) : f x (a, b) =
          bits (word (h + 1)) (extendWord h ((Control.index h).symm (((Perm h).code.symm x) k))) b := by
        rw [he, inflate, dite_eq_left ha, lower_code]
      rcases extend_bits h b with ⟨i, hi⟩ | hi
      · have hh (x) : f x (a, b) = x (k, i) := by
          rw [he', hi]
          exact congrFun ((Perm h).code.apply_symm_apply x) (k, i)
        refine ⟨{(k, i)}, by simp, fun x y hxy => ?_⟩
        rw [hh, hh, hxy _ (Finset.mem_singleton_self _)]
      · exact ⟨∅, by simp, fun _ _ _ => by rw [he', he', hi, hi]⟩
    · exact ⟨∅, by simp, fun _ _ _ => by rw [he, he, inflate, inflate, dite_eq_right ha, dite_eq_right ha]⟩
  refine ⟨_, hc.bnet F, ?_⟩
  change (Perm h).width + (Perm (h + 1)).width + ((Perm h).width + 34 * (Perm (h + 1)).width) ≤ _
  simp only [Perm, Format.width_vec, Format.width_addr]
  rw [Format.width_addr (h + 1)]
  have hh : 2 ^ h * h ≤ 2 ^ (h + 1) * (h + 1) := by gcongr <;> omega
  calc
    _ ≤ 37 * (2 ^ (h + 1) * (h + 1)) := by nlinarith only [hh]
    _ = 2 ^ (h + 1) * (37 * (h + 1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)

variable {F : Type} [Field F] {m : ℕ} (T : Routes F m)

theorem Routes.embed_base (h : ℕ) (i : B h) : T.embed h (T.base h i) = lowerHalf h i :=
  Fin.ext (T.initial _ _)

theorem Routes.pack_eq (h : ℕ) (π : Equiv.Perm (B h)) :
    pack (T.embed h) (π.viaEmbedding (T.base h)) = inflate h π := by
  funext a
  change (π.viaEmbedding (T.base h)).viaEmbedding (T.embed h) a = inflate h π a
  unfold inflate
  split
  · rename_i ha
    let i : B h := ⟨a, ha⟩
    have eq : a = T.embed h (T.base h i) := (Fin.ext (T.initial h i)).symm
    change _ = lowerHalf h (π i)
    rw [eq, Equiv.Perm.viaEmbedding_apply, Equiv.Perm.viaEmbedding_apply, T.embed_base]
  · rename_i ha
    by_cases he : a ∈ Set.range (T.embed h)
    · obtain ⟨b, rfl⟩ := he
      have hb : b ∉ Set.range (T.base h) := by
        rintro ⟨i, rfl⟩
        exact ha ((T.initial h i).trans_lt i.isLt)
      rw [Equiv.Perm.viaEmbedding_apply, Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hb]
    · exact Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ he

theorem Routes.target_action (h : ℕ) (π : Equiv.Perm (B h)) (i : B (h + 1)) :
    (T.action h π).smul (Coloring.target F T.embed) i = inflate h π i :=
  congrFun (T.pack_eq h π) i

theorem Routes.controllers_net (t : ℕ) (f : B t → controllers F T.embed) :
    ∃ c : ℕ, ∀ h : ℕ, 2 ^ t ≤ h + 1 →
      ∃ v, Cheap F (h + 1) (h + 1) (Perm h) (.vec t (Perm (h + 1))) v c ∧
        ∀ π : Equiv.Perm (B h), ∀ i j, v π i j = (T.action h π).smul (f i) j := by
  have he (i : B t) : Efficient F T.embed (f i).val := (f i).property
  choose c hc using he
  let C := Finset.univ.sup c
  refine ⟨max 2 (C + 2) + 1, fun h ht => ?_⟩
  choose u hu hu' using fun i => hc i h
  have hall (i : B t) : Cheap F (h + 1) (h + 1) (Perm (h + 1)) (Perm (h + 1)) (u i) C :=
    (hu i).mono (Finset.le_sup (Finset.mem_univ i))
  refine ⟨_, (cheap_inflate F h).comp (Cheap.share u hall ht), ?_⟩
  intro π i j
  change u i (inflate h π) j = _
  rw [← T.pack_eq, hu']
  rfl

end OAI.LinearAlgebra.MatrixExponent.Routing
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing Finset
open scoped Classical

def Plan.budget (s : Plan) (A : ℕ) := s.seats + (s.K * s.cover + A * 10000) + s.K * s.D ^ s.C + s.K

variable {F : Type} [Field F] {x y : Wire} {h a r z : ℕ}
  {s : Plan} (hs : s.Fits) (p : Reduction F s.c 3 s.b s.n s.e s.K s.ρ s.loss)
  {L : ℝ} {T R g A : ℕ} {P : Input F x y h s.D T R g (10000 * L)}
include hs p

theorem LocalExpansion.finish (hT : 0 < T) (hz : 0 < z)
    (unit : (s.b * z) * s.D ^ s.c ≤ T) (unit' : T ≤ z * s.M)
    (ex : LocalExpansion P (s.b * z) s.C s.d 10 A)
    (ha : a + s.n * r ≤ h) (hr : s.budget A ≤ 2 ^ r)
    (slack : (s.budget A : ℝ) * T * (Fintype.card P.V * 2 ^ h : ℕ) ≤ L * (2 : ℝ) ^ r) :
    Expansion P.diagram.eval (s.budget A * (1 + Nat.clog 2 (T + 1))*⌈L / (T : ℝ)⌉₊)
      (fun B : Board F x y a => B.Ready 4 s.D (2 ^ s.p * T) (L / (2 : ℝ) ^ s.v) s.floor ∧
        B.seats ≤ s.budget A * (Fintype.card P.V * 2 ^ h)) := by
  have hL : 0 ≤ L := by
    have : (0 : ℝ) ≤ 10000 * L := (by positivity : (0 : ℝ) ≤ (univ.image P.place).card * s.D * T) |>.trans P.occupied
    linarith
  let m := ⌈L / (T : ℝ)⌉₊
  let n := 1 + Nat.clog 2 (T + 1)
  have hocc : (univ.image P.place).card ≤ 10000 * m := by
    have hD : (1 : ℝ) ≤ s.D := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (s.two hs))
    have hf := (div_le_iff₀ (Nat.cast_pos.mpr hT : (0 : ℝ) < T)).mp (Nat.le_ceil (L / (T : ℝ)))
    have hb : ((univ.image P.place).card : ℝ) * T ≤ 10000 * (m : ℝ) * T := calc
      _ ≤ ((univ.image P.place).card : ℝ) * s.D * T :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hD) (by positivity)
      _ ≤ 10000 * L := P.occupied
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hf (by norm_num)
    exact_mod_cast le_of_mul_le_mul_right hb (Nat.cast_pos.mpr hT)
  have hk : s.K ≤ s.budget A := by unfold Plan.budget; omega
  have hh : s.K * s.D ^ s.C ≤ s.budget A := by unfold Plan.budget; omega
  have hsl : (s.K * s.D ^ s.C : ℕ) * (T : ℝ) * (Fintype.card P.V * 2 ^ h : ℕ) ≤ L * (2 : ℝ) ^ r := by
    refine le_trans ?_ slack
    gcongr
  obtain ⟨I, _, Q, c, hi, he, hc⟩ := ex
  have second i := (hc i).process hs p hL hT hz rfl unit unit' ha (hk.trans hr) hsl
  choose J hJ B b hj he' hB using second
  let : ∀ i, Fintype (J i) := hJ
  refine ⟨Σ i, J i, inferInstance, fun q => B q.1 q.2, fun q => c q.1 * b q.1 q.2, ?_, ?_, ?_⟩
  · have hi' : Fintype.card I ≤ 2 ^ (A * n * (10000 * m)) :=
      hi.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hocc))
    have hn : 1 ≤ n := by unfold n; omega
    have hs' : A * 10000 + s.K * s.cover ≤ s.budget A := by unfold Plan.budget; omega
    have hnum : A * n * (10000 * m) + s.K * (s.cover * m) ≤ s.budget A * n * m := calc
      _ ≤ A * n * (10000 * m) + s.K * (s.cover * m) * n :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hn) _
      _ = (A * 10000 + s.K * s.cover) * n * m := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs')
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _i : I, 2 ^ (s.K * (s.cover * m)) := sum_le_sum fun i _ => hj i
      _ ≤ 2 ^ (A * n * (10000 * m)) * 2 ^ (s.K * (s.cover * m)) := by
        simpa only [sum_const, card_univ, Nat.nsmul_eq_mul] using Nat.mul_le_mul_right _ hi'
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hnum
  · intro x y
    rw [Fintype.sum_sigma, ← he x y]
    apply sum_congr rfl
    intro i _
    rw [← he' i x y, mul_sum]
    exact sum_congr rfl (fun _ _ => mul_assoc _ _ _)
  · rintro ⟨i, j⟩
    exact ⟨(hB i j).1, (hB i j).2.trans (Nat.mul_le_mul_right _ (by unfold Plan.budget; omega))⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing Filter

theorem downstream {k : Type} [Field k] (tag : Radix.WideTag k) (law : LocalLaw k 10)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) (g : ℕ) (hg : 0 < g) :
    ∃ (D n v p H : ℕ) (θ : ℝ),
      g < D ∧ 0 < n ∧ 0 < v ∧ 0 < p ∧ (p : ℝ) ≤ v * (1 + δ / 3) ∧ 0 < θ ∧
      ∃ (A : ℕ) (M : Type) (_ : Field M) (_ : Finite M) (_ : Algebra k M),
        ∀ᶠ T : ℕ in atTop, ∃ R : ℕ, 0 < R ∧ R * D ^ 2 ≤ T ∧
          ∀ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra M K),
            A * (1 + T) ^ A ≤ Fintype.card K →
            ∀ (x y : Wire) (h a r : ℕ) (L : ℝ) (P : Input K x y h D T R g (10000 * L)),
              a + n * r ≤ h → H ≤ 2 ^ r →
              (H : ℝ) * T * (Fintype.card P.V * 2 ^ h : ℕ) ≤ L * (2 : ℝ) ^ r →
              Expansion P.diagram.eval (H * (1 + Nat.clog 2 (T + 1))*⌈L / (T : ℝ)⌉₊)
                (fun B : Board K x y a => B.Ready 4 D (2 ^ p * T) (L / (2 : ℝ) ^ v) θ ∧
                  B.seats ≤ H * (Fintype.card P.V * 2 ^ h)) := by
  obtain ⟨C, hC⟩ := law g hg
  obtain ⟨d₀, hex⟩ := eventually_atTop.mp hC
  obtain ⟨b, n, e, H, B, hn, he, beat⟩ := beats (.inl tag) (C + 12) (by omega)
  have hB := (beat 1 (by decide) k).loss
  obtain ⟨d, v, p, hlarge, hv, hp, hvp, hb, hK, hm, hq, ha⟩ :=
    choose_restart (C + 12) e b H (d₀ + g + C + 12) (↑(10000 * (C + 1) : ℕ)) B δ (by positivity) hB hδ hd
  let s : Plan := ⟨C, d, v, p, b ^ (2 * v), n * (2 * v), e ^ (2 * v), H ^ (2 * v), B⟩
  have grow : d < s.D := Nat.lt_two_pow_self
  have fits : s.Fits := ⟨(show C + 12 ≤ s.D by omega), hK, hb, hm, hq, ha⟩
  have red (K : Type) [Field K] [Algebra k K] :
      Reduction K s.c 3 s.b s.n s.e s.K s.ρ s.loss :=
    beat (2 * v) (by omega) K
  have pos := (red k).unit
  obtain ⟨A, M, _, _, _, go⟩ := hex d (by omega)
  have hd' : 0 < s.D := by unfold Plan.D; positivity
  have hf : 0 < s.floor := by unfold Plan.floor Plan.M; positivity
  refine ⟨s.D, s.n, v, p, s.budget A, s.floor, by omega, Nat.mul_pos hn (by omega), hv, hp, hvp, hf,
    A, M, inferInstance, inferInstance, inferInstance, ?_⟩
  filter_upwards [go, eventually_ge_atTop (s.b * s.D ^ s.c)] with T hloc hT
  obtain ⟨R, hR, hRT, ex⟩ := hloc
  obtain ⟨z, hz, hunit, hunit'⟩ := s.units fits pos T hT
  refine ⟨R, hR, hRT, ?_⟩
  intro K fK tK aK hcard x y h a r L P hlen hr slack
  let : Algebra k K := ((algebraMap M K).comp (algebraMap k M)).toAlgebra
  have ok : (s.b * z) * s.D ^ s.C ≤ T :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd' s.small)).trans hunit
  have hlocal := ex K fK tK aK hcard (s.b * z) (Nat.mul_pos pos hz) ok x y h (10000 * L) P
  exact hlocal.finish fits (red K) (lt_of_lt_of_le (by positivity) hT) hz hunit hunit' hlen hr slack

end OAI.LinearAlgebra.MatrixExponent.Rounds
end
end

section
namespace OAI

open scoped BigOperators

namespace MatrixMultiplication.Foundation
namespace Tensor

section Algebra

variable {K X Y Z X' Y' Z' X'' Y'' Z'' : Type*} [CommSemiring K]

def composeRestrictionMatrix [Fintype X']
    (D : X'' → X' → K) (A : X' → X → K) : X'' → X → K :=
  fun x'' x => ∑ x', D x'' x' * A x' x

private theorem sum_three_mul [Fintype X] [Fintype Y] [Fintype Z]
    (a : X → K) (b : Y → K) (c : Z → K) (t : K) :
    (∑ x, a x) * (∑ y, b y) * (∑ z, c z) * t =
      ∑ x, ∑ y, ∑ z, a x * b y * c z * t := by
  rw [Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp_rw [Finset.sum_mul]

private theorem sum_six_comm [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype X'] [Fintype Y'] [Fintype Z']
    (f : X' → Y' → Z' → X → Y → Z → K) :
    (∑ x', ∑ y', ∑ z', ∑ x, ∑ y, ∑ z, f x' y' z' x y z) =
      ∑ x, ∑ y, ∑ z, ∑ x', ∑ y', ∑ z', f x' y' z' x y z := by
  calc
    _ = ∑ p : X' × Y' × Z', ∑ q : X × Y × Z,
        f p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ q : X × Y × Z, ∑ p : X' × Y' × Z',
        f p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type]

private theorem sum_interleaved_triples {U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    (f : X → Y → Z → U → V → W → K) :
    (∑ x, ∑ u, ∑ y, ∑ v, ∑ z, ∑ w, f x y z u v w) =
      ∑ x, ∑ y, ∑ z, ∑ u, ∑ v, ∑ w, f x y z u v w := by
  apply Finset.sum_congr rfl
  intro x hx
  calc
    (∑ u, ∑ y, ∑ v, ∑ z, ∑ w, f x y z u v w) =
        ∑ y, ∑ u, ∑ v, ∑ z, ∑ w, f x y z u v w := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y hy
      calc
        (∑ u, ∑ v, ∑ z, ∑ w, f x y z u v w) =
            ∑ u, ∑ z, ∑ v, ∑ w, f x y z u v w := by
          apply Finset.sum_congr rfl
          intro u hu
          exact Finset.sum_comm
        _ = _ := Finset.sum_comm

theorem restrict_restrict [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype X'] [Fintype Y'] [Fintype Z']
    (A : X' → X → K) (B : Y' → Y → K) (C : Z' → Z → K)
    (D : X'' → X' → K) (E : Y'' → Y' → K) (F : Z'' → Z' → K)
    (T : Tensor K X Y Z) :
    restrict D E F (restrict A B C T) =
      restrict (composeRestrictionMatrix D A) (composeRestrictionMatrix E B)
        (composeRestrictionMatrix F C) T := by
  funext x'' y'' z''
  unfold restrict composeRestrictionMatrix
  calc
    _ = ∑ x', ∑ y', ∑ z', ∑ x, ∑ y, ∑ z,
        D x'' x' * E y'' y' * F z'' z' *
          (A x' x * B y' y * C z' z * T x y z) := by
      simp only [Finset.mul_sum]
    _ = ∑ x, ∑ y, ∑ z, ∑ x', ∑ y', ∑ z',
        D x'' x' * E y'' y' * F z'' z' *
          (A x' x * B y' y * C z' z * T x y z) := sum_six_comm _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      apply Finset.sum_congr rfl
      intro z hz
      rw [sum_three_mul]
      apply Finset.sum_congr rfl
      intro x' hx'
      apply Finset.sum_congr rfl
      intro y' hy'
      apply Finset.sum_congr rfl
      intro z' hz'
      ring

theorem restrict_product {U V W U' V' W' : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    (A : X' → X → K) (B : Y' → Y → K) (C : Z' → Z → K)
    (D : U' → U → K) (E : V' → V → K) (F : W' → W → K)
    (T : Tensor K X Y Z) (S : Tensor K U V W) :
    restrict (fun (x : X' × U') (u : X × U) => A x.1 u.1 * D x.2 u.2)
      (fun (y : Y' × V') (v : Y × V) => B y.1 v.1 * E y.2 v.2)
      (fun (z : Z' × W') (w : Z × W) => C z.1 w.1 * F z.2 w.2) (product T S) =
      product (restrict A B C T) (restrict D E F S) := by
  funext x' y' z'
  simp only [restrict, product, Fintype.sum_prod_type]
  calc
    _ = ∑ x, ∑ y, ∑ z, ∑ u, ∑ v, ∑ w,
        (A x'.1 x * D x'.2 u) * (B y'.1 y * E y'.2 v) *
          (C z'.1 z * F z'.2 w) * (T x y z * S u v w) :=
      sum_interleaved_triples _
    _ = ∑ x, ∑ y, ∑ z, ∑ u, ∑ v, ∑ w,
        (A x'.1 x * B y'.1 y * C z'.1 z * T x y z) *
          (D x'.2 u * E y'.2 v * F z'.2 w * S u v w) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      apply Finset.sum_congr rfl
      intro z hz
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro w hw
      ring
    _ = _ := by
      simp_rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]

theorem restrict_identity [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (T : Tensor K X Y Z) :
    restrict (fun x' x => if x = x' then 1 else 0)
      (fun y' y => if y = y' then 1 else 0)
      (fun z' z => if z = z' then 1 else 0) T = T := by
  calc
    _ = pullback id id id T := (pullback_eq_restrict id id id T).symm
    _ = T := rfl

end Algebra

section ComplexTopology

variable {X Y Z X' Y' Z' X'' Y'' Z'' : Type*}
variable [Fintype X] [Fintype Y] [Fintype Z]
variable [Fintype X'] [Fintype Y'] [Fintype Z']
variable [Fintype X''] [Fintype Y''] [Fintype Z'']

theorem degeneratesTo_restrict (T : Tensor ℂ X Y Z)
    (A : X' → X → ℂ) (B : Y' → Y → ℂ) (C : Z' → Z → ℂ) :
    DegeneratesTo T (restrict A B C T) :=
  subset_closure ⟨A, B, C, rfl⟩

theorem DegeneratesTo.refl (T : Tensor ℂ X Y Z) : DegeneratesTo T T := by
  classical
  have h := degeneratesTo_restrict T
    (fun x' x => if x = x' then 1 else 0)
    (fun y' y => if y = y' then 1 else 0)
    (fun z' z => if z = z' then 1 else 0)
  simpa only [restrict_identity] using h

omit [Fintype X''] [Fintype Y''] [Fintype Z''] in
theorem mem_restrictionOrbit_restrict {T : Tensor ℂ X Y Z}
    {U : Tensor ℂ X' Y' Z'} (h : U ∈ restrictionOrbit T)
    (D : X'' → X' → ℂ) (E : Y'' → Y' → ℂ) (F : Z'' → Z' → ℂ) :
    restrict D E F U ∈ restrictionOrbit T := by
  rcases h with ⟨A, B, C, rfl⟩
  exact ⟨composeRestrictionMatrix D A, composeRestrictionMatrix E B,
    composeRestrictionMatrix F C, restrict_restrict A B C D E F T⟩

theorem DegeneratesTo.restrict {T : Tensor ℂ X Y Z} {U : Tensor ℂ X' Y' Z'}
    (h : DegeneratesTo T U)
    (D : X'' → X' → ℂ) (E : Y'' → Y' → ℂ) (F : Z'' → Z' → ℂ) :
    DegeneratesTo T (Tensor.restrict D E F U) := by
  have hclosed : IsClosed {S : Tensor ℂ X' Y' Z' |
      DegeneratesTo T (Tensor.restrict D E F S)} :=
    isClosed_closure.preimage (continuous_restrict D E F)
  have hsubset : restrictionOrbit T ⊆
      {S : Tensor ℂ X' Y' Z' | DegeneratesTo T (Tensor.restrict D E F S)} := by
    intro S hS
    exact subset_closure (mem_restrictionOrbit_restrict hS D E F)
  exact closure_minimal hsubset hclosed h

theorem DegeneratesTo.trans {T : Tensor ℂ X Y Z} {U : Tensor ℂ X' Y' Z'}
    {V : Tensor ℂ X'' Y'' Z''} (hTU : DegeneratesTo T U)
    (hUV : DegeneratesTo U V) : DegeneratesTo T V := by
  have hsubset : restrictionOrbit U ⊆
      {S : Tensor ℂ X'' Y'' Z'' | DegeneratesTo T S} := by
    rintro S ⟨D, E, F, rfl⟩
    exact hTU.restrict D E F
  exact closure_minimal hsubset isClosed_closure hUV

theorem DegeneratesTo.of_restrict {T : Tensor ℂ X Y Z} {V : Tensor ℂ X'' Y'' Z''}
    (A : X' → X → ℂ) (B : Y' → Y → ℂ) (C : Z' → Z → ℂ)
    (h : DegeneratesTo (Tensor.restrict A B C T) V) : DegeneratesTo T V :=
  (degeneratesTo_restrict T A B C).trans h

end ComplexTopology

end Tensor
end MatrixMultiplication.Foundation

end OAI
end

section
namespace OAI

open scoped BigOperators

namespace MatrixMultiplication.Foundation
namespace Tensor

variable {K X Y Z U V W : Type*} [CommSemiring K]

def diagonal (ι : Type*) [DecidableEq ι] : Tensor K ι ι ι :=
  fun i j k => if i = j ∧ i = k then 1 else 0

theorem diagonal_rankAtMost (ι : Type*) [Fintype ι] [DecidableEq ι] :
    RankAtMost (diagonal (K := K) ι) (Fintype.card ι) := by
  let a : ι → ι → K := fun i j => if i = j then 1 else 0
  have heq : diagonal (K := K) ι =
      fun x y z => ∑ i, rankOne (a i) (a i) (a i) x y z := by
    funext x y z
    simp [diagonal, rankOne, a, mul_ite, ite_and]
    split_ifs <;> simp_all
  rw [heq]
  exact rankAtMost_sum_rankOne a a a

theorem RankAtMost.repeat_batch {S : Tensor K U V W} {k r R B : ℕ}
    (hbatch : RankAtMost (directSum (fun _ : Fin k => S)) r) (hfit : R ≤ B * k) :
    RankAtMost (directSum (fun _ : Fin R => S)) (B * r) := by
  classical
  let f : Fin R → Fin B × Fin k := fun i => finProdFinEquiv.symm (Fin.castLE hfit i)
  have hf : Function.Injective f := finProdFinEquiv.symm.injective.comp (Fin.castLE_injective hfit)
  have hbig := (diagonal_rankAtMost (K := K) (Fin B)).product hbatch
  simp only [Fintype.card_fin] at hbig
  rcases hbig with ⟨a, b, c, heq⟩
  let liftU : (Fin R × U) → Fin B × (Fin k × U) := fun x => ((f x.1).1, (f x.1).2, x.2)
  let liftV : (Fin R × V) → Fin B × (Fin k × V) := fun y => ((f y.1).1, (f y.1).2, y.2)
  let liftW : (Fin R × W) → Fin B × (Fin k × W) := fun z => ((f z.1).1, (f z.1).2, z.2)
  refine ⟨fun i x => a i (liftU x), fun i y => b i (liftV y),
    fun i z => c i (liftW z), ?_⟩
  funext x y z
  change directSum (fun _ : Fin R => S) x y z =
    ∑ i, rankOne (a i) (b i) (c i) (liftU x) (liftV y) (liftW z)
  have hentry := congrFun (congrFun (congrFun heq (liftU x)) (liftV y)) (liftW z)
  rw [← hentry]
  by_cases hxy : x.1 = y.1
  · by_cases hxz : x.1 = z.1
    · have hyz : y.1 = z.1 := hxy.symm.trans hxz
      simp [directSum, Tensor.product, diagonal, liftU, liftV, liftW, hxy, hyz]
    · have hn : f x.1 ≠ f z.1 := fun h => hxz (hf h)
      have hs : (f x.1).1 ≠ (f z.1).1 ∨ (f x.1).2 ≠ (f z.1).2 := by
        by_cases hfirst : (f x.1).1 = (f z.1).1
        · exact Or.inr (fun hsecond => hn (Prod.ext hfirst hsecond))
        · exact Or.inl hfirst
      rcases hs with hs | hs <;>
        simp [directSum, Tensor.product, diagonal, liftU, liftV, liftW, hxz, hs]
  · have hn : f x.1 ≠ f y.1 := fun h => hxy (hf h)
    have hs : (f x.1).1 ≠ (f y.1).1 ∨ (f x.1).2 ≠ (f y.1).2 := by
      by_cases hfirst : (f x.1).1 = (f y.1).1
      · exact Or.inr (fun hsecond => hn (Prod.ext hfirst hsecond))
      · exact Or.inl hfirst
    rcases hs with hs | hs <;>
      simp [directSum, Tensor.product, diagonal, liftU, liftV, liftW, hxy, hs]

theorem RankAtMost.batch_substitute [Fintype U] [Fintype V] [Fintype W]
    {T : Tensor K X Y Z} {S : Tensor K U V W} {r b : ℕ}
    (hT : RankAtMost T r)
    (hbatch : RankAtMost (directSum (fun _ : Fin r => S)) b) :
    RankAtMost (Tensor.product T S) b := by
  classical
  rcases hT with ⟨a, c, e, rfl⟩
  let A : (X × U) → (Fin r × U) → K :=
    fun x i => if x.2 = i.2 then a i.1 x.1 else 0
  let B : (Y × V) → (Fin r × V) → K :=
    fun y i => if y.2 = i.2 then c i.1 y.1 else 0
  let C : (Z × W) → (Fin r × W) → K :=
    fun z i => if z.2 = i.2 then e i.1 z.1 else 0
  have heq : Tensor.restrict A B C (directSum (fun _ : Fin r => S)) =
      Tensor.product (fun x y z => ∑ i, rankOne (a i) (c i) (e i) x y z) S := by
    funext x y z
    simp [Tensor.restrict, directSum, Tensor.product, rankOne, A, B, C,
      Fintype.sum_prod_type, ite_and, ite_mul, mul_ite, Finset.sum_mul]
  rw [← heq]
  exact hbatch.restrict A B C

theorem RankAtMost.batch_product [Fintype U] [Fintype V] [Fintype W]
    {T : Tensor K X Y Z} {S : Tensor K U V W} {R k r B : ℕ}
    (hT : RankAtMost T R)
    (hbatch : RankAtMost (directSum (fun _ : Fin k => S)) r)
    (hfit : R ≤ B * k) : RankAtMost (Tensor.product T S) (B * r) :=
  hT.batch_substitute (hbatch.repeat_batch hfit)

end Tensor
end MatrixMultiplication.Foundation

end OAI
end

section
namespace OAI.LinearAlgebra.MatrixExponent.LocalTensor

open OAI.MatrixMultiplication.Foundation

variable {K X Y Z X' Y' Z' : Type*} [CommSemiring K] [Fintype X] [Fintype Y] [Fintype Z]

def orbit (T : Tensor K X Y Z) : Set (Tensor K X' Y' Z') :=
  {U | ∃ (A : X' → X → K) (B : Y' → Y → K) (C : Z' → Z → K),
    U = Tensor.restrict A B C T}

theorem restrict_mem {X'' Y'' Z'' : Type*} [Fintype X'] [Fintype Y'] [Fintype Z']
    {T : Tensor K X Y Z} {U : Tensor K X' Y' Z'} (h : U ∈ orbit T)
    (D : X'' → X' → K) (E : Y'' → Y' → K) (F : Z'' → Z' → K) :
    Tensor.restrict D E F U ∈ orbit T := by
  obtain ⟨A, B, C, rfl⟩ := h
  exact ⟨_, _, _, Tensor.restrict_restrict A B C D E F T⟩

end OAI.LinearAlgebra.MatrixExponent.LocalTensor
end
