import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SumOverResidueClass
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.LSeries.Nonvanishing

section
open Finset
namespace CotangentPath

def large (x : ℚ) : Prop := x = 0 ∨ 1 < |x|

def pulse (l : ℕ) (a : ℕ → ℚ) : Prop :=
  (∀ i < l, large (a i)) ∧
  ∀ i < l, ∀ j < l, a i ≠ 0 → a j ≠ 0 → i = j

lemma fixed {x a : ℚ} (ha : large a) (h : x = a*x) : x = 0 := by
  by_contra ne
  have e : a = 1 := mul_right_cancel₀ ne (h.symm.trans (one_mul x).symm)
  rcases ha with z | t
  · rw [z] at e
    exact zero_ne_one e
  · rw [e, abs_one] at t
    exact (lt_irrefl 1) t

lemma large.mul {a b : ℚ} (ha : large a) (hb : large b) : large (a*b) := by
  rcases ha with h | h
  · exact Or.inl (by rw [h, zero_mul])
  rcases hb with k | k
  · exact Or.inl (by rw [k, mul_zero])
  right
  rw [abs_mul]
  exact one_lt_mul_of_lt_of_le h k.le

theorem columns {x y a b c d : ℚ}
    (ha : large a) (hb : large b) (hc : large c) (hd : large d)
    (col₁ : a = 0 ∨ c = 0) (col₂ : b = 0 ∨ d = 0)
    (top : x = a*x+b*y) (bottom : y = c*x+d*y) : x = 0 ∧ y = 0 := by
  rcases col₁ with e | e
  · rw [e, zero_mul, zero_add] at top
    rcases col₂ with t | t
    · rw [t, zero_mul] at top
      rw [top, mul_zero, zero_add] at bottom
      exact ⟨top, fixed hd bottom⟩
    rw [t, zero_mul, add_zero] at bottom
    have h := fixed (hb.mul hc) (x := x) (by calc
      x = b*y := top
      _ = b*(c*x) := by rw [← bottom]
      _ = b*c*x := (mul_assoc _ _ _).symm)
    exact ⟨h, by rw [bottom, h, mul_zero]⟩
  rw [e, zero_mul, zero_add] at bottom
  have h := fixed hd bottom
  rw [h, mul_zero, add_zero] at top
  exact ⟨fixed ha top, h⟩

lemma split {l k : ℕ} {a : ℕ → ℚ} (ha : pulse l a) (hk : k ≤ l) :
    large (∑ i ∈ range k, a i) ∧ large (-(∑ i ∈ Ico k l, a i)) ∧
    ((∑ i ∈ range k, a i) = 0 ∨ -(∑ i ∈ Ico k l, a i) = 0) := by
  have neg {x : ℚ} (h : large x) : large (-x) := by simpa [large] using h
  by_cases nonempty : ∃ i < l, a i ≠ 0
  · obtain ⟨i, hi, ne⟩ := nonempty
    have unique (j : ℕ) (hj : j < l) (d : j ≠ i) : a j = 0 := by
      by_contra h
      exact d (ha.2 j hj i hi h ne)
    by_cases left : i < k
    · have z : ∑ j ∈ Ico k l, a j = 0 := by
        apply sum_eq_zero
        intro j hj
        obtain ⟨u, v⟩ := mem_Ico.mp hj
        exact unique j v (by omega)
      rw [sum_eq_single_of_mem i (mem_range.mpr left)
        (fun j hj => unique j (lt_of_lt_of_le (mem_range.mp hj) hk)), z, neg_zero]
      exact ⟨ha.1 i hi, Or.inl rfl, Or.inr rfl⟩
    have z : ∑ j ∈ range k, a j = 0 := by
      apply sum_eq_zero
      intro j hj
      have h := mem_range.mp hj
      exact unique j (by omega) (by omega)
    rw [sum_eq_single_of_mem i (mem_Ico.mpr ⟨le_of_not_gt left, hi⟩)
      (fun j hj => unique j (mem_Ico.mp hj).2), z]
    exact ⟨Or.inl rfl, neg (ha.1 i hi), Or.inl rfl⟩
  have e (i : ℕ) (hi : i < l) : a i = 0 := by
    by_contra h
    exact nonempty ⟨i, hi, h⟩
  have t : ∑ i ∈ range k, a i = 0 :=
    sum_eq_zero fun i hi => e _ (lt_of_lt_of_le (mem_range.mp hi) hk)
  have u : ∑ i ∈ Ico k l, a i = 0 :=
    sum_eq_zero fun i hi => e _ (mem_Ico.mp hi).2
  rw [t, u, neg_zero]
  exact ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩

theorem vanish {l k : ℕ} (u a b : ℕ → ℚ) (hk : k ≤ l) (hz : u k = 0)
    (ha : pulse l a) (hb : pulse l b)
    (diff : ∀ i < l, u i - u (i+1) = a i*u 0 + b i*u l) :
    ∀ i ≤ l, u i = 0 := by
  have partSum (m : ℕ) (hm : m ≤ l) :
      u 0 - u m = (∑ i ∈ range m, a i)*u 0 + (∑ i ∈ range m, b i)*u l := by
    rw [← sum_range_sub' u m, sum_mul, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i hi => diff _ (lt_of_lt_of_le (mem_range.mp hi) hm)
  have x := partSum k hk
  rw [hz, sub_zero] at x
  have y : u l = (-(∑ i ∈ Ico k l, a i))*u 0 + (-(∑ i ∈ Ico k l, b i))*u l := by
    rw [sum_Ico_eq_sub a hk, sum_Ico_eq_sub b hk]
    linarith only [partSum l le_rfl, x]
  obtain ⟨ta, ua, ca⟩ := split ha hk
  obtain ⟨tb, ub, cb⟩ := split hb hk
  obtain ⟨h, g⟩ := columns ta tb ua ub ca cb x y
  intro i hi
  have e := partSum i hi
  rw [h, g, mul_zero, mul_zero] at e
  linarith

end CotangentPath
end

section
namespace CotangentPath

abbrev Residue (l : ℕ) := ZMod (2*l+1)

variable {l : ℕ}

def tag (l a : ℕ) : Residue l := ↑(2*a+1 : ℕ)

def node (q : Residue l) (i : ℕ) : Residue l := tag l i * q

def mark (σ : ℚ) (v x : Residue l) : ℚ :=
  (if x = v then 1 else 0) + (if -x = v then σ else 0)

lemma two_unit (l : ℕ) : IsUnit (2 : Residue l) := by
  have e : (2 : ℕ).Coprime (2*l+1) := Nat.coprime_two_left.mpr ⟨l, by omega⟩
  simpa using (ZMod.isUnit_iff_coprime 2 (2*l+1)).mpr e

@[simp] lemma first (q : Residue l) : node q 0 = q := by simp [node, tag]
@[simp] lemma last (q : Residue l) : node q l = 0 := by
  unfold node tag
  rw [ZMod.natCast_self, zero_mul]

lemma next (q : Residue l) (i : ℕ) : node q (i+1) = node q i + 2*q := by
  unfold node tag
  push_cast
  ring

lemma val_tag {i : ℕ} (hi : i < l) : (tag l i).val = 2*i+1 :=
  ZMod.val_natCast_of_lt (by omega)

lemma tag_ne {i : ℕ} (hi : i < l) : tag l i ≠ 0 := by
  intro e
  have h := val_tag hi
  rw [e, ZMod.val_zero] at h
  omega

lemma node_ne {q : Residue l} (unit : IsUnit q) {i : ℕ} (hi : i < l) :
    node q i ≠ 0 := by
  intro e
  exact tag_ne hi (unit.mul_right_cancel (e.trans (zero_mul q).symm))

lemma node_inj {q : Residue l} (unit : IsUnit q) {i j : ℕ} (hi : i < l) (hj : j < l)
    (e : node q i = node q j) : i = j := by
  have h : tag l i = tag l j := unit.mul_right_cancel e
  have k := congrArg ZMod.val h
  rw [val_tag hi, val_tag hj] at k
  omega

lemma node_anti {q : Residue l} (unit : IsUnit q) {i j : ℕ} (hi : i < l) (hj : j < l) :
    node q i ≠ -node q j := by
  intro e
  unfold node at e
  rw [← neg_mul] at e
  have h : tag l i = -tag l j := unit.mul_right_cancel e
  have k := congrArg ZMod.val h
  let _ : NeZero (tag l j) := ⟨tag_ne hj⟩
  rw [val_tag hi, ZMod.val_neg_of_ne_zero, val_tag hj] at k
  omega

lemma cover {q : Residue l} (unit : IsUnit q) (y : Residue l) :
    ∃ i ≤ l, node q i = y ∨ node q i = 2*q-y := by
  obtain ⟨a, inv⟩ := ((two_unit l).mul unit).exists_right_inv
  let z := a*(y-q)
  have root : 2*q*z = y-q := by
    rw [show z = a*(y-q) by rfl, ← mul_assoc, inv, one_mul]
  have linear (i : ℕ) : node q i = q + 2*q*(i : Residue l) := by
    unfold node tag
    push_cast
    ring
  by_cases small : z.val ≤ l
  · refine ⟨z.val, small, Or.inl ?_⟩
    rw [linear, ZMod.natCast_zmod_val, root, add_sub_cancel]
  have nz : z ≠ 0 := fun h => small (by rw [h, ZMod.val_zero]; omega)
  let _ : NeZero z := ⟨nz⟩
  have bound : (-z).val ≤ l := by rw [ZMod.val_neg_of_ne_zero]; omega
  refine ⟨(-z).val, bound, Or.inr ?_⟩
  rw [linear, ZMod.natCast_zmod_val, mul_neg, root]
  ring

lemma pulse_mark {q : Residue l} (unit : IsUnit q) (v : Residue l)
    {σ c : ℚ} (sign : |σ| = 1) (hc : 1 < |c|) :
    pulse l (fun i => c*mark σ v (node q i)) := by
  constructor
  · intro i hi
    have ne := node_anti unit hi hi
    by_cases hit : node q i = v
    · have miss : -node q i ≠ v := fun eq => ne (hit.trans eq.symm)
      right
      simpa only [mark, ite_eq_left hit, ite_eq_right miss, add_zero, mul_one] using hc
    by_cases neg : -node q i = v
    · right
      simpa only [mark, ite_eq_right hit, ite_eq_left neg, zero_add, abs_mul, sign, mul_one] using hc
    left
    simp [mark, hit, neg]
  have hit (i : ℕ) (h : c*mark σ v (node q i) ≠ 0) : node q i = v ∨ -node q i = v := by
    by_contra! no
    exact h (by simp [mark, no.1, no.2])
  intro i hi j hj a b
  rcases hit i a with x | x <;> rcases hit j b with y | y
  · exact node_inj unit hi hj (x.trans y.symm)
  · exact (node_anti unit hi hj (x.trans y.symm)).elim
  · exact (node_anti unit hj hi (y.trans x.symm)).elim
  · exact node_inj unit hi hj (neg_injective (x.trans y.symm))

theorem cycle {q : Residue l} (unit : IsUnit q)
    (U : Residue l → ℚ) {σ A B : ℚ} (sign : |σ| = 1)
    (ha : 1 < A) (hb : 1 < B) (v : Residue l)
    (empty₁ : U (q+1) = 0) (empty₂ : U (q-1) = 0)
    (reflect : ∀ x, x ≠ q → U (2*q-x) = -σ * U x)
    (relation : ∀ x ≠ 0, U x + σ * U (-x) =
      B * U q * mark σ 1 x - A * U 0 * mark σ v x) :
    ∀ x, U x = 0 := by
  obtain ⟨k, hk, blank⟩ := cover unit (q+1)
  have zero : U (node q k) = 0 := by
    rcases blank with e | e
    · rw [e, empty₁]
    rw [e, show 2*q-(q+1) = q-1 by ring, empty₂]
  have a := pulse_mark unit 1 sign (c := B) (by rw [abs_of_pos (by linarith)]; exact hb)
  have b := pulse_mark unit v sign (c := -A) (by rw [abs_neg, abs_of_pos (by linarith)]; exact ha)
  have all : ∀ i ≤ l, U (node q i) = 0 := by
    apply vanish (fun j => U (node q j)) _ _ hk zero a b
    intro i hi
    have ne : -node q i ≠ q := by
      intro h
      apply node_anti unit (show 0 < l by omega) hi
      rw [first, h]
    have step := reflect _ ne
    rw [sub_neg_eq_add, add_comm, ← next] at step
    have data := relation _ (node_ne unit hi)
    rw [first, last, step]
    linarith only [data]
  intro x
  obtain ⟨i, hi, meet⟩ := cover unit x
  rcases meet with h | h
  · rw [← h]
    exact all i hi
  by_cases eq : x = q
  · rw [eq, ← first q]
    simpa using all 0 (Nat.zero_le _)
  have e := all i hi
  rw [h, reflect x eq] at e
  have nz : -σ ≠ 0 := neg_ne_zero.mpr (fun h => by rw [h, abs_zero] at sign; exact zero_ne_one sign)
  exact (mul_eq_zero.mp e).resolve_left nz

end CotangentPath
end

section
open Finset
namespace CotangentPath

variable {l m a b : ℕ} {F : ℕ → ℚ} {σ A : ℚ}

def band (l m : ℕ) := Ico (m+1-l) (m+l)

def read (l m : ℕ) (F : ℕ → ℚ) (x : Residue l) : ℚ :=
  ∑ j ∈ band l m, if x = tag l j then F j else 0

def jump (l a : ℕ) := (2*l+1)*a+l

def localLaw (l m : ℕ) (F : ℕ → ℚ) (σ A : ℚ) : Prop :=
  ∀ a < m, F a + σ * F (2*m-a) = A * F (jump l a)

lemma short_inj {l m a b : ℕ} (ha : m-l ≤ a) (ha' : a ≤ m+l) (hb : m-l ≤ b)
    (hb' : b ≤ m+l) (e : tag l a = tag l b) : a = b := by
  unfold tag at e
  push_cast at e
  have h := (two_unit l).mul_left_cancel (add_right_cancel e)
  have k : a ≡ b [MOD 2*l+1] := (ZMod.natCast_eq_natCast_iff ..).mp h
  rcases le_total a b with t | t
  · have dv := (Nat.modEq_iff_dvd' t).mp k
    by_cases eq : a = b
    · exact eq
    have := Nat.le_of_dvd (show 0 < b-a by omega) dv
    omega
  have dv := (Nat.modEq_iff_dvd' t).mp k.symm
  by_cases eq : a = b
  · exact eq
  have := Nat.le_of_dvd (show 0 < a-b by omega) dv
  omega

lemma at_tag (F : ℕ → ℚ) (ha : a ∈ band l m) :
    read l m F (tag l a) = F a := by
  unfold read
  rw [sum_eq_single_of_mem a ha]
  · simp
  intro b hb ne
  obtain ⟨z, t⟩ := mem_Ico.mp ha
  obtain ⟨u, v⟩ := mem_Ico.mp hb
  exact ite_eq_right fun e => ne (short_inj (m := m) (by omega) (by omega)
    (by omega) (by omega) e.symm)

lemma empty_at (hl : 0 < l) (hm : l < m) (F : ℕ → ℚ)
    (ha : a = m-l ∨ a = m+l) : read l m F (tag l a) = 0 := by
  unfold read
  refine sum_eq_zero ?_
  intro b hb
  obtain ⟨u, v⟩ := mem_Ico.mp hb
  apply ite_eq_right
  intro e
  have := short_inj (m := m) (by omega) (by omega) (by omega) (by omega) e
  omega

lemma blanks (hl : 0 < l) (hm : l < m) (F : ℕ → ℚ) :
    read l m F (tag l m + 1) = 0 ∧ read l m F (tag l m - 1) = 0 := by
  have mod : 2*(l : Residue l)+1 = 0 := by
    have e := ZMod.natCast_self (2*l+1)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at e
    exact e
  have e : tag l m + 1 = tag l (m-l) := by
    unfold tag
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm.le]
    push_cast
    calc
      _ = 2*(m : Residue l) + (2*l+1) - 2*l + 1 := by ring
      _ = _ := by rw [mod]; ring
  have g : tag l m - 1 = tag l (m+l) := by
    unfold tag
    push_cast
    calc
      _ = 2*(m : Residue l) + 0 := by ring
      _ = _ := by rw [← mod]; ring
  rw [e, g]
  exact ⟨empty_at hl hm F (Or.inl rfl), empty_at hl hm F (Or.inr rfl)⟩

lemma below (hm : l < m) (hl : 0 < l) (outside : ∀ a ≥ m+l, F a = 0)
    (law : localLaw l m F σ A) (ha : a < m+1-l) : F a = A * F (jump l a) := by
  have e := law a (by omega)
  rw [outside (2*m-a) (by omega), mul_zero, add_zero] at e
  exact e

lemma mirrored (hl : 0 < l) (hm : l < m) (sign : |σ| = 1)
    (outside : ∀ a ≥ m+l, F a = 0) (law : localLaw l m F σ A)
    (ha : a ∈ band l m) (ne : a ≠ m) : F (2*m-a) = -σ * F a := by
  obtain ⟨lo, hi⟩ := mem_Ico.mp ha
  have mid (b : ℕ) (h₁ : m+1-l ≤ b) (h₂ : b < m) :
      F b + σ * F (2*m-b) = 0 := by
    have bound : m+l ≤ jump l b := by
      unfold jump
      have t : l ≤ 2*l*b := by nlinarith [show 1 ≤ b by omega]
      nlinarith [show m+1 ≤ b+l by omega]
    rw [law _ h₂, outside _ bound, mul_zero]
  rcases lt_or_gt_of_ne ne with h | h
  · have e := mid _ lo h
    have sq : σ^2 = 1 := by rw [← sq_abs, sign]; norm_num
    calc
      _ = σ^2 * F (2*m-a) := by rw [sq, one_mul]
      _ = -σ * F a := by rw [eq_neg_of_add_eq_zero_left e]; ring
  have e := mid (2*m-a) (by omega) (by omega)
  rw [show 2*m-(2*m-a) = a by omega] at e
  simpa only [neg_mul] using eq_neg_of_add_eq_zero_left e

lemma read_reflect (hl : 0 < l) (hm : l < m) (sign : |σ| = 1)
    (outside : ∀ a ≥ m+l, F a = 0) (law : localLaw l m F σ A)
    (x : Residue l) (ne : x ≠ tag l m) :
    read l m F (2*tag l m-x) = -σ * read l m F x := by
  have close (b : ℕ) (hb : b ∈ band l m) : 2*m-b ∈ band l m := by
    obtain ⟨lo, hi⟩ := mem_Ico.mp hb
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  have inv (b : ℕ) (hb : b ∈ band l m) : 2*m-(2*m-b) = b := by
    obtain ⟨lo, hi⟩ := mem_Ico.mp hb
    omega
  unfold read
  rw [mul_sum]
  refine (sum_bij' (fun b _ => 2*m-b) (fun b _ => 2*m-b) close close inv inv ?_).symm
  intro b hb
  have bound : b ≤ 2*m := by
    obtain ⟨lo, hi⟩ := mem_Ico.mp hb
    omega
  have eq : tag l (2*m-b) = 2*tag l m - tag l b := by
    unfold tag
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub bound]
    push_cast
    ring
  simp only [eq, sub_right_inj]
  by_cases e : x = tag l b
  · rw [ite_eq_left e, ite_eq_left e]
    exact (mirrored hl hm sign outside law hb (fun t => ne (t ▸ e))).symm
  simp [e]

lemma middle_sum (l m : ℕ) (F : ℕ → ℚ) (σ : ℚ) (x : Residue l) :
    ∑ j ∈ band l m, F j * mark σ (tag l j) x = read l m F x + σ * read l m F (-x) := by
  unfold read
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold mark
  split_ifs <;> ring

end CotangentPath
end

section
open Finset
namespace CotangentPath

variable {l m a b : ℕ} {F : ℕ → ℚ} {σ A : ℚ}

lemma reach {a : ℕ} (hl : 0 < l) (hm : l < m) (outside : ∀ a ≥ m+l, F a = 0)
    (law : localLaw l m F σ A) (ha : a < m+1-l) (ne : F a ≠ 0) :
    ∃ j ∈ band l m, tag l j = 0 ∧ ∃ k : ℕ, k ≠ 0 ∧
      2*j+1 = (2*l+1)^k*(2*a+1) ∧ F a = A^k * F j := by
  let b := jump l a
  have inc : a < b := by
    unfold b jump
    nlinarith
  have step : 2*b+1 = (2*l+1)*(2*a+1) := by unfold b jump; ring
  have val : F a = A * F b := below hm hl outside law ha
  have live : F b ≠ 0 := fun z => ne (by rw [val, z, mul_zero])
  have limit : b < m+l := lt_of_not_ge (fun h => live (outside _ h))
  by_cases early : b < m+1-l
  · obtain ⟨j, hj, hit, k, _, pos, data⟩ := reach hl hm outside law early live
    refine ⟨j, hj, hit, k+1, by omega, ?_, ?_⟩
    · rw [pos, step, pow_succ, mul_assoc]
    rw [val, data, pow_succ', mul_assoc]
  refine ⟨b, mem_Ico.mpr ⟨le_of_not_gt early, limit⟩, ?_, 1, one_ne_zero, ?_, ?_⟩
  · exact (ZMod.natCast_eq_zero_iff ..).mpr ⟨2*a+1, step⟩
  · rw [pow_one, step]
  rw [pow_one, val]
termination_by m+1-l-a
decreasing_by omega

lemma power_index {k r : ℕ} (ha : tag l a ≠ 0)
    (same : (2*l+1)^k*(2*a+1) = (2*l+1)^r*(2*b+1)) : r ≤ k := by
  by_contra! h
  obtain ⟨u, t⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ r by omega)
  rw [t, pow_add, pow_succ, mul_assoc ((2*l+1)^k), mul_assoc] at same
  have e := Nat.eq_of_mul_eq_mul_left (show 0 < (2*l+1)^k by positivity) same
  rw [mul_assoc] at e
  exact ha ((ZMod.natCast_eq_zero_iff ..).mpr ⟨_, e⟩)

lemma unique_tail (hl : 0 < l) (hm : l < m) (outside : ∀ a ≥ m+l, F a = 0)
    (law : localLaw l m F σ A) (ha : a < m+1-l) (hb : b < m+1-l)
    (na : F a ≠ 0) (nb : F b ≠ 0) (ua : tag l a ≠ 0) (ub : tag l b ≠ 0) :
    a = b := by
  obtain ⟨i, hi, ti, k, _, si, _⟩ := reach hl hm outside law ha na
  obtain ⟨j, hj, tj, r, _, sj, _⟩ := reach hl hm outside law hb nb
  obtain ⟨ia, ib⟩ := mem_Ico.mp hi
  obtain ⟨ja, jb⟩ := mem_Ico.mp hj
  have eq : i = j := short_inj (m := m) (by omega) (by omega) (by omega) (by omega)
    (ti.trans tj.symm)
  subst j
  have e := si.symm.trans sj
  have s := le_antisymm (power_index ua e) (power_index ub e.symm)
  subst r
  have := Nat.eq_of_mul_eq_mul_left (show 0 < (2*l+1)^k by positivity) e
  omega

lemma missed (l : ℕ) (σ : ℚ) (x : Residue l) (ne : x ≠ 0) :
    mark σ 0 x = 0 := by simp [mark, ne]

theorem tail (hl : 0 < l) (hm : l < m) (outside : ∀ a ≥ m+l, F a = 0)
    (law : localLaw l m F σ A) (big : 1 < A) :
    ∃ c : ℚ, 1 < c ∧ ∃ v : Residue l, ∀ x ≠ 0,
      ∑ j ∈ range (m+1-l), F j * mark σ (tag l j) x =
        c * read l m F 0 * mark σ v x := by
  by_cases seen : ∃ a < m+1-l, F a ≠ 0 ∧ tag l a ≠ 0
  · obtain ⟨a, ha, na, ua⟩ := seen
    obtain ⟨j, hj, eq, k, pos, _, data⟩ := reach hl hm outside law ha na
    refine ⟨A^k, one_lt_pow₀ big pos, tag l a, ?_⟩
    intro x ne
    rw [sum_eq_single_of_mem a (mem_range.mpr ha)]
    · have h := at_tag F hj
      rw [eq] at h
      rw [h, data]
    intro b hb different
    by_cases nb : F b = 0
    · rw [nb, zero_mul]
    by_cases ub : tag l b = 0
    · rw [ub, missed l σ x ne, mul_zero]
    exact (different (unique_tail hl hm outside law (mem_range.mp hb) ha nb na ub ua)).elim
  refine ⟨A, big, 0, ?_⟩
  intro x ne
  rw [missed l σ x ne, mul_zero]
  refine sum_eq_zero ?_
  intro b hb
  by_cases nb : F b = 0
  · rw [nb, zero_mul]
  by_cases ub : tag l b = 0
  · rw [ub, missed l σ x ne, mul_zero]
  exact (seen ⟨b, mem_range.mp hb, nb, ub⟩).elim

theorem center_zero (hl : 0 < l) (hm : l < m)
    (cop : Nat.Coprime (2*m+1) (2*l+1)) (sign : |σ| = 1)
    (outside : ∀ a ≥ m+l, F a = 0) (law : localLaw l m F σ A)
    (big : 1 < A) {B : ℚ} (wide : 1 < B)
    (folded : ∀ x : Residue l, x ≠ 0 →
      ∑ j ∈ range (m+l), F j * mark σ (tag l j) x =
        B * F m * mark σ 1 x) :
    F = 0 := by
  obtain ⟨c, hc, v, small⟩ := tail hl hm outside law big
  obtain ⟨e, g⟩ := blanks hl hm F
  have unit : IsUnit (tag l m) := (ZMod.isUnit_iff_coprime ..).mpr cop
  have mid : m ∈ band l m := mem_Ico.mpr ⟨by omega, by omega⟩
  have total : ∀ x, read l m F x = 0 := by
    refine cycle unit (read l m F) sign hc wide v e g (read_reflect hl hm sign outside law) ?_
    intro x ne
    have h := folded x ne
    rw [← sum_range_add_sum_Ico _ (show m+1-l ≤ m+l by omega),
      small x ne, ← show band l m = Ico (m+1-l) (m+l) from rfl, middle_sum] at h
    rw [at_tag F mid]
    linarith only [h]
  have zero (j : ℕ) (hj : j ∈ band l m) : F j = 0 := (at_tag F hj).symm.trans (total _)
  funext a
  change F a = 0
  by_cases endpt : m+l ≤ a
  · exact outside a endpt
  by_cases early : a < m+1-l
  · by_contra nz
    obtain ⟨j, hj, _, k, _, _, data⟩ := reach hl hm outside law early nz
    exact nz (by rw [data, zero j hj, mul_zero])
  exact zero a (mem_Ico.mpr ⟨by omega, by omega⟩)

end CotangentPath
end

section
open Finset
namespace CotangentPath

def law (p q : ℕ) (A : ℚ) (T : ℕ → ℚ) : Prop :=
  ∀ a < q, ∑ j ∈ range p, T (a+q*j) = A * T (p*a)

def reflect (n : ℕ) (σ : ℚ) (T : ℕ → ℚ) : Prop :=
  ∀ a, 0 < a → a < n → T (n-a) = σ * T a

def early (w : ℕ) (T : ℕ → ℚ) : Prop :=
  ∀ j, 0 < j → j ≤ w → T j = 0

def half (l m : ℕ) := 2*l*m+l+m

def centered (l m : ℕ) (T : ℕ → ℚ) (a : ℕ) : ℚ :=
  if a < half l m then T (half l m-a) else 0

variable {l m h : ℕ} {T : ℕ → ℚ} {σ A B : ℚ}

lemma half_eq (l m : ℕ) : (2*l+1)*(2*m+1) = 2*half l m+1 := by
  unfold half
  ring

lemma outside (small : early (2*l*m) T) : ∀ a ≥ m+l, centered l m T a = 0 := by
  intro a ha
  unfold centered half
  split
  · exact small _ (by omega) (by omega)
  rfl

lemma move (hl : 0 < l) (hm : l < m) (small : early (2*l*m) T)
    (symm : reflect ((2*l+1)*(2*m+1)) σ T)
    (one : law (2*l+1) (2*m+1) A T) :
    localLaw l m (centered l m T) σ A := by
  have big : 2*m ≤ 2*l*m := by nlinarith
  simp only [reflect, half_eq, half] at symm
  intro a ha
  have e := one (m-a) (by omega)
  have step (j : ℕ) (hj : j ∈ range (2*l+1)) :
      T (m-a+(2*m+1)*j) =
      (if j = l then centered l m T a else 0) +
      (if j = l+1 then σ * centered l m T (2*m-a) else 0) := by
    have lim := mem_range.mp hj
    have pos : 0 < m-a+(2*m+1)*j := by omega
    have up := Nat.mul_le_mul_left (2*m+1) (show j ≤ 2*l by omega)
    have bound : m-a+(2*m+1)*j < 2*(2*l*m+l+m)+1 := by
      have cut := Nat.sub_add_cancel ha.le
      nlinarith
    by_cases first : j = l
    · subst j
      rw [ite_eq_left rfl, ite_eq_right (show l ≠ l+1 by omega), add_zero]
      unfold centered half
      rw [ite_eq_left (show a < 2*l*m+l+m by omega)]
      congr 1
      have eq : (2*m+1)*l = 2*l*m+l := by ring
      omega
    rw [ite_eq_right first, zero_add]
    by_cases second : j = l+1
    · subst j
      rw [ite_eq_left rfl]
      unfold centered half
      rw [ite_eq_left (show 2*m-a < 2*l*m+l+m by omega)]
      have eq : (2*m+1)*(l+1) = 2*l*m+l+2*m+1 := by ring
      have t := symm (2*l*m+l+m-(2*m-a)) (by omega) (by omega)
      rw [← t]
      congr 1
      omega
    rw [ite_eq_right second]
    by_cases lt : j < l
    · have k := Nat.mul_le_mul_left (2*m+1) (show j+1 ≤ l by omega)
      have eq : (2*m+1)*l = 2*l*m+l := by ring
      rw [Nat.mul_add, Nat.mul_one, eq] at k
      exact small _ pos (by omega)
    have k := Nat.mul_le_mul_left (2*m+1) (show l+2 ≤ j by omega)
    have eq : (2*m+1)*(l+2) = 2*l*m+l+4*m+2 := by ring
    rw [eq] at k
    have t := symm (2*(2*l*m+l+m)+1-(m-a+(2*m+1)*j)) (by omega) (by omega)
    rw [show 2*(2*l*m+l+m)+1-(2*(2*l*m+l+m)+1-(m-a+(2*m+1)*j)) =
          m-a+(2*m+1)*j by omega,
      small (2*(2*l*m+l+m)+1-(m-a+(2*m+1)*j)) (by omega) (by omega), mul_zero] at t
    exact t
  rw [sum_congr rfl step, sum_add_distrib, sum_ite_eq', sum_ite_eq',
    ite_eq_left (mem_range.mpr (show l < 2*l+1 by omega)),
    ite_eq_left (mem_range.mpr (show l+1 < 2*l+1 by omega))] at e
  rw [e]
  have eq : (2*l+1)*(m-a)+jump l a = half l m := by
    unfold jump half
    rw [← add_assoc, ← Nat.mul_add, Nat.sub_add_cancel ha.le]
    ring
  have pos : 0 < (2*l+1)*(m-a) := Nat.mul_pos (by omega) (by omega)
  unfold centered
  rw [ite_eq_left (show jump l a < half l m by omega),
    show half l m-jump l a = (2*l+1)*(m-a) by omega]

lemma fiber (l q c : ℕ) (hc : c < 2*l+1) (T : ℕ → ℚ) :
    ∑ i ∈ range ((2*l+1)*q), (if (i : Residue l) = ↑c then T i else 0) =
      ∑ j ∈ range q, T (c+(2*l+1)*j) := by
  rw [← sum_filter]
  symm
  refine sum_bij' (fun j _ => c+(2*l+1)*j) (fun i _ => i/(2*l+1)) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have h := Nat.mul_le_mul_left (2*l+1) (show j+1 ≤ q from mem_range.mp hj)
    rw [Nat.mul_add, Nat.mul_one] at h
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega), ?_⟩
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  · intro i hi
    exact mem_range.mpr (Nat.div_lt_of_lt_mul (mem_range.mp (mem_filter.mp hi).1))
  · intro j _
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc, zero_add]
  · intro i hi
    have eq := congrArg ZMod.val (mem_filter.mp hi).2
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hc] at eq
    exact eq ▸ Nat.mod_add_div i (2*l+1)
  · intros
    rfl

lemma sum_paired (f : ℕ → ℚ) (h : ℕ) (z : f 0 = 0) :
    ∑ j ∈ range (2*h+1), f j = ∑ a ∈ range h, (f (h-a) + f (h+1+a)) := by
  rw [sum_range_succ', z, add_zero, two_mul, sum_range_add,
    ← sum_range_reflect (fun j => f (j+1)) h, ← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  have := mem_range.mp ha
  rw [show h-1-a+1 = h-a by omega, show h+a+1 = h+1+a by omega]

end CotangentPath
end

section
open Finset
namespace CotangentPath

variable {l m c : ℕ} {T : ℕ → ℚ} {σ A B : ℚ}

lemma cast_self (l : ℕ) : 2*(l : Residue l)+1 = 0 := by
  have e := ZMod.natCast_self (2*l+1)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at e
  exact e

lemma cast_inj {p a b : ℕ} (ha : a < p) (hb : b < p) (e : (a : ZMod p) = b) : a = b :=
  ((ZMod.natCast_eq_natCast_iff ..).mp e).eq_of_lt_of_lt ha hb

lemma right_side (hl : 0 < l) (hm : l < m) (hc : 0 < c) (hc' : c < 2*l+1)
    (small : early (2*l*m) T) (symm : reflect ((2*l+1)*(2*m+1)) σ T)
    (x : Residue l) (hx : x = -(2*c)) :
    T ((2*m+1)*c) = centered l m T m * mark σ 1 x := by
  have peak : m < half l m := by unfold half; omega
  have top : half l m - m = (2*m+1)*l := by
    unfold half
    rw [Nat.add_sub_cancel]
    ring
  have left : x = 1 ↔ c = l := by
    have t : -(2*(l : Residue l)) = 1 := by
      exact neg_eq_of_add_eq_zero_left ((add_comm ..).trans (cast_self l))
    rw [hx, ← t, neg_inj]
    exact ⟨fun e => cast_inj hc' (by omega) ((two_unit l).mul_left_cancel e),
      fun e => by rw [e]⟩
  have right : -x = 1 ↔ c = l+1 := by
    have t : 2*((l+1 : ℕ) : Residue l) = 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      calc
        _ = (2*(l : Residue l)+1)+1 := by ring
        _ = _ := by rw [cast_self, zero_add]
    rw [hx, neg_neg, ← t]
    exact ⟨fun e => cast_inj hc' (by omega) ((two_unit l).mul_left_cancel e),
      fun e => by rw [e]⟩
  unfold centered mark
  rw [ite_eq_left peak, top]
  simp only [left, right]
  by_cases t : c = l
  · subst c
    simp
  rw [ite_eq_right t, zero_add]
  by_cases u : c = l+1
  · subst c
    rw [ite_eq_left rfl, mul_comm _ σ]
    have h := symm ((2*m+1)*l) (by positivity) (by nlinarith)
    rw [← h, show (2*l+1)*(2*m+1)-(2*m+1)*l = (2*m+1)*(l+1) by
      apply Nat.sub_eq_of_eq_add; ring]
  rw [ite_eq_right u, mul_zero]
  have low (j : ℕ) (pos : 0 < j) (lt : j < l) : T ((2*m+1)*j) = 0 := by
    have e := Nat.mul_le_mul_left (2*m+1) (show j+1 ≤ l by omega)
    exact small _ (by positivity) (by nlinarith)
  by_cases lt : c < l
  · exact low _ hc lt
  have eq := symm ((2*m+1)*(2*l+1-c)) (Nat.mul_pos (by omega) (by omega))
    (by rw [mul_comm (2*l+1)]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  rw [low _ (by omega) (by omega), mul_zero] at eq
  rw [show (2*l+1)*(2*m+1)-(2*m+1)*(2*l+1-c) = (2*m+1)*c by
    rw [mul_comm (2*l+1), ← Nat.mul_sub, Nat.sub_sub_self hc'.le]] at eq
  exact eq

lemma pair_weight (symm : reflect ((2*l+1)*(2*m+1)) σ T)
    (x : Residue l) (a : ℕ) (ha : a < half l m) :
    (if x = -(2*((half l m-a : ℕ) : Residue l)) then T (half l m-a) else 0) +
    (if x = -(2*((half l m+1+a : ℕ) : Residue l)) then T (half l m+1+a) else 0) =
      centered l m T a * mark σ (tag l a) x := by
  have ht : 2*(half l m : Residue l)+1 = 0 := by
    have h : (((2*l+1)*(2*m+1) : ℕ) : Residue l) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [half_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
    exact h
  have left : -(2*((half l m-a : ℕ) : Residue l)) = tag l a := by
    rw [Nat.cast_sub ha.le]
    unfold tag
    push_cast
    calc
      _ = 2*(a : Residue l)+1 - (2*half l m+1) := by ring
      _ = _ := by rw [ht, sub_zero]
  have right : -(2*((half l m+1+a : ℕ) : Residue l)) = -tag l a := by
    unfold tag
    push_cast
    calc
      _ = -(2*(a : Residue l)+1) - (2*half l m+1) := by ring
      _ = _ := by rw [ht, sub_zero]
  rw [reflect, half_eq] at symm
  have e := symm (half l m-a) (by omega) (by omega)
  rw [show 2*half l m+1-(half l m-a) = half l m+1+a by omega] at e
  rw [left, right, e]
  have t : x = -tag l a ↔ -x = tag l a := by rw [neg_eq_iff_eq_neg]
  simp only [t, centered, ite_eq_left ha, mark]
  split_ifs <;> ring

lemma second (hl : 0 < l) (hm : l < m) (small : early (2*l*m) T)
    (symm : reflect ((2*l+1)*(2*m+1)) σ T)
    (two : law (2*m+1) (2*l+1) B T) (x : Residue l) (ne : x ≠ 0) :
    ∑ j ∈ range (m+l), centered l m T j * mark σ (tag l j) x =
      B * centered l m T m * mark σ 1 x := by
  obtain ⟨v, inv⟩ := (two_unit l).exists_right_inv
  let c := (-(v*x)).val
  have hc' : c < 2*l+1 := ZMod.val_lt _
  have hx : x = -(2*(c : Residue l)) := by
    unfold c
    rw [ZMod.natCast_zmod_val, mul_neg, neg_neg, ← mul_assoc, inv, one_mul]
  have hc : 0 < c := by
    by_contra! h
    have z : c = 0 := by omega
    exact ne (by simpa only [z, Nat.cast_zero, mul_zero, neg_zero] using hx)
  let f := fun j : ℕ => if x = -(2*(j : Residue l)) then T j else 0
  have e : ∑ i ∈ range ((2*l+1)*(2*m+1)), f i = B * T ((2*m+1)*c) := by
    rw [← two _ hc', ← fiber l (2*m+1) c hc' T]
    refine sum_congr rfl ?_
    intro i _
    have eq : x = -(2*(i : Residue l)) ↔ (i : Residue l) = ↑c := by
      rw [hx, neg_inj]
      exact ⟨fun h => ((two_unit l).mul_left_cancel h).symm, fun h => by rw [h]⟩
    simp only [f, eq]
  have z : f 0 = 0 := by simp [f, ne]
  rw [half_eq, sum_paired f _ z, right_side hl hm hc hc' small symm x hx, ← mul_assoc] at e
  rw [← e]
  symm
  have h := sum_congr (s₁ := range (half l m)) rfl
    (fun j hj => pair_weight symm x j (mem_range.mp hj))
  rw [show ∑ a ∈ range (half l m), (f (half l m-a) + f (half l m+1+a)) = _ from h]
  symm
  apply sum_subset (range_mono (show m+l ≤ half l m by unfold half; omega))
  intro j _ hj
  rw [outside small j (by simpa using hj), zero_mul]

theorem distribution (hl : 0 < l) (hm : l < m)
    (cop : Nat.Coprime (2*m+1) (2*l+1)) (sign : |σ| = 1)
    (ha : 1 < A) (hb : 1 < B)
    (symm : reflect ((2*l+1)*(2*m+1)) σ T)
    (one : law (2*l+1) (2*m+1) A T) (two : law (2*m+1) (2*l+1) B T)
    (small : early (2*l*m) T) :
    ∀ j < (2*l+1)*(2*m+1), T j = 0 := by
  have e := center_zero hl hm cop sign (outside small) (move hl hm small symm one) ha hb
    (second hl hm small symm two)
  have low (i : ℕ) (hi : 0 < i) (up : i ≤ half l m) : T i = 0 := by
    have h : centered l m T (half l m-i) = 0 := by rw [e]; rfl
    rwa [centered, ite_eq_left (show half l m-i < half l m by omega), Nat.sub_sub_self up] at h
  have pos (j : ℕ) (hj : j < (2*l+1)*(2*m+1)) (live : 0 < j) : T j = 0 := by
    by_cases h : j ≤ half l m
    · exact low _ live h
    have t := half_eq l m
    have u := symm ((2*l+1)*(2*m+1)-j) (by omega) (by omega)
    rw [Nat.sub_sub_self hj.le, low ((2*l+1)*(2*m+1)-j) (by omega) (by omega), mul_zero] at u
    exact u
  intro j hj
  by_cases nz : j = 0
  · subst j
    have h := one 0 (by omega)
    simp only [zero_add, mul_zero] at h
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega)), mul_zero] at h
    · exact fixed (Or.inr (by rw [abs_of_pos (by linarith : 0 < A)]; exact ha)) h
    intro i hi ne
    apply pos
    · rw [mul_comm (2*l+1)]
      exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) (by omega)
    exact Nat.mul_pos (by omega) (by omega)
  exact pos _ hj (by omega)

end CotangentPath
end

section
open Finset
namespace CotangentPath

variable {G : Type*} [AddCommGroup G] {p q d : ℕ} {F : ℕ → G}

def row (p d : ℕ) (F : ℕ → G) (x : ZMod p) : G :=
  ∑ j ∈ range d, if (j : ZMod p) = x then F j else 0

lemma narrow (hd : d ≤ p) (a : ℕ) (ha : a < p) (F : ℕ → G) :
    row p d F (↑a) = if a < d then F a else 0 := by
  have eq (j : ℕ) (hj : j ∈ range d) :
      (if (j : ZMod p) = ↑a then F j else 0) = if j = a then F j else 0 := by
    have e : (j : ZMod p) = ↑a ↔ j = a :=
      ⟨cast_inj (lt_of_lt_of_le (mem_range.mp hj) hd) ha, fun h => by rw [h]⟩
    simp only [e]
  unfold row
  rw [sum_congr rfl eq, sum_ite_eq']
  simp only [mem_range]

lemma shift_row (p a b : ℕ) (F : ℕ → G) (x : ZMod p) :
    row p (a+b) F x = row p a F x + row p b (fun j => F (a+j)) (x-↑a) := by
  unfold row
  rw [sum_range_add]
  congr 1
  refine sum_congr rfl ?_
  intro j _
  have h : ((a+j : ℕ) : ZMod p) = x ↔ (j : ZMod p) = x-↑a := by
    rw [Nat.cast_add, eq_sub_iff_add_eq, add_comm (j : ZMod p)]
  simp only [h]

lemma periodic_zero [NeZero p] {S : ZMod p → G} (cop : Nat.Coprime q p)
    (step : ∀ x, S x = S (x-↑q)) (z : S (↑(p-1 : ℕ)) = 0) (x : ZMod p) :
    S x = 0 := by
  obtain ⟨v, hv⟩ := ((ZMod.isUnit_iff_coprime q p).mpr cop).exists_right_inv
  have loop (i : ℕ) : S x = S (x-q*(i : ZMod p)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      refine ih.trans ?_
      rw [step (x-q*(i : ZMod p)), Nat.cast_add, Nat.cast_one,
        mul_add, mul_one, ← sub_sub]
  have e := loop (v*(x-↑(p-1 : ℕ))).val
  rw [ZMod.natCast_zmod_val, ← mul_assoc, hv, one_mul, sub_sub_cancel] at e
  exact e.trans z

theorem two_rows (hp : 0 < p) (hq : p ≤ q) (cop : Nat.Coprime q p)
    (rp : ∀ x, row p (q+(p-1)) F x = 0)
    (rq : ∀ x, row q (q+(p-1)) F x = 0) :
    ∀ a < q+(p-1), F a = 0 := by
  let _ : NeZero p := ⟨hp.ne'⟩
  have rule (i : ℕ) (hi : i < q) : F i+(if i < p-1 then F (q+i) else 0) = 0 := by
    have e := rq i
    rw [shift_row, ZMod.natCast_self, sub_zero, narrow le_rfl _ hi,
      narrow (show p-1 ≤ q by omega) _ hi, ite_eq_left hi] at e
    exact e
  have stop (i : ℕ) (lo : p-1 ≤ i) (hi : i < q) : F i = 0 := by
    have e := rule i hi
    rwa [ite_eq_right (not_lt_of_ge lo), add_zero] at e
  have far (i : ℕ) (hi : i < p-1) : F (q+i) = -F i := by
    have e := rule i (by omega)
    rw [ite_eq_left hi] at e
    exact eq_neg_of_add_eq_zero_right e
  have head (x : ZMod p) : row p q F x = row p (p-1) F x := by
    unfold row
    symm
    apply sum_subset (range_mono (by omega))
    intro i hi lo
    rw [stop i (by simpa using lo) (mem_range.mp hi)]
    simp
  have back (x : ZMod p) : row p (p-1) (fun j => F (q+j)) x = -row p (p-1) F x := by
    unfold row
    rw [← sum_neg_distrib]
    refine sum_congr rfl ?_
    intro i hi
    simp only [far i (mem_range.mp hi)]
    split <;> simp
  have periodic (x : ZMod p) : row p (p-1) F x = row p (p-1) F (x-↑q) := by
    have e := rp x
    rw [shift_row, head, back, ← sub_eq_add_neg] at e
    exact sub_eq_zero.mp e
  have z : row p (p-1) F (↑(p-1 : ℕ)) = 0 := by
    rw [narrow (by omega) _ (by omega), ite_eq_right (lt_irrefl _)]
  have first (i : ℕ) (hi : i < p-1) : F i = 0 := by
    have e := periodic_zero cop periodic z (↑i)
    rwa [narrow (by omega) _ (by omega), ite_eq_left hi] at e
  intro i hi
  by_cases a : i < p-1
  · exact first i a
  by_cases b : i < q
  · exact stop i (by omega) b
  have h := far (i-q) (by omega)
  rw [Nat.add_sub_of_le (by omega : q ≤ i), first (i-q) (by omega), neg_zero] at h
  exact h

end CotangentPath
end

section
open Finset
namespace CotangentPath

variable {G : Type*} [AddCommGroup G] {T : ℕ → G} {p q h w r n : ℕ}

def holes (n k : ℕ) (T : ℕ → G) : Prop :=
  ∀ i < n, i < k ∨ n ≤ k+i → T i = 0

def nullSums (p q : ℕ) (T : ℕ → G) : Prop :=
  ∀ a < q, ∑ j ∈ range p, T (a+q*j) = 0

lemma straight (hp : 0 < p) (hr : r < h) (empty : nullSums q (h*p) T)
    (x : ZMod p) : row p (p*q) (fun j => T (r+h*j)) x = 0 := by
  let _ : NeZero p := ⟨hp.ne'⟩
  have hx := x.val_lt
  have e := empty (r+h*x.val) (by
    have k := Nat.mul_le_mul_left h (show x.val+1 ≤ p from hx)
    rw [Nat.mul_add, Nat.mul_one] at k
    omega)
  unfold row
  rw [← sum_filter, ← e]
  symm
  refine sum_bij' (fun j _ => x.val+p*j) (fun i _ => i/p) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have k := Nat.mul_le_mul_left p (show j+1 ≤ q from mem_range.mp hj)
    rw [Nat.mul_add, Nat.mul_one] at k
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega), ?_⟩
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val]
  · intro i hi
    exact mem_range.mpr (Nat.div_lt_of_lt_mul (mem_range.mp (mem_filter.mp hi).1))
  · intro j _
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx, zero_add]
  · intro i hi
    have eq := congrArg ZMod.val (mem_filter.mp hi).2
    rw [ZMod.val_natCast] at eq
    exact eq ▸ Nat.mod_add_div i p
  · intro j _
    congr 1
    ring

lemma trim {d : ℕ} (size : 2*w+d=n) (head : holes n w T)
    (sums : ∀ x, row p n T x = 0) (x : ZMod p) :
    row p d (fun j => T (w+j)) x = 0 := by
  have sub : Ico w (w+d) ⊆ range n := by
    intro j hj
    have k := mem_Ico.mp hj
    exact mem_range.mpr (by omega)
  let a := fun i : ℕ => if (i : ZMod p) = (w : ZMod p)+x then T i else 0
  have cut : ∑ i ∈ Ico w (w+d), a i = ∑ i ∈ range n, a i := by
    apply sum_subset sub
    intro i hi nog
    simp only [mem_Ico] at nog
    have z := head i (mem_range.mp hi) (by omega)
    simp [a, z]
  have z : ∑ i ∈ range n, a i = 0 := sums _
  rw [← cut, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at z
  unfold a at z
  simpa only [row, Nat.cast_add, add_right_inj] using z

theorem slice (hp : 0 < p) (hq : p ≤ q) (cop : Nat.Coprime q p)
    (hh : 0 < h) (size : 2*w+(q+(p-1)) = p*q)
    (head : holes (h*(p*q)) (h*w) T)
    (s : nullSums q (h*p) T) (t : nullSums p (h*q) T) :
    ∀ i < h*(p*q), T i = 0 := by
  have line (r : ℕ) (hr : r < h) (j : ℕ) (hj : j < p*q) : T (r+h*j) = 0 := by
    let f := fun i => T (r+h*i)
    have z : holes (p*q) w f := by
      intro i hi cond
      have k := Nat.mul_le_mul_left h (show i+1 ≤ p*q from hi)
      rw [Nat.mul_add, Nat.mul_one] at k
      apply head _ (by omega)
      rcases cond with e | e
      · left
        have g := Nat.mul_le_mul_left h (show i+1 ≤ w from e)
        rw [Nat.mul_add, Nat.mul_one] at g
        omega
      right
      have g := Nat.mul_le_mul_left h e
      rw [Nat.mul_add] at g
      omega
    have rows : ∀ x, row p (p*q) f x = 0 := straight hp hr s
    have cols : ∀ x, row q (p*q) f x = 0 := by
      rw [Nat.mul_comm p q]
      exact straight (by omega) hr t
    by_cases edge : j < w ∨ p*q ≤ w+j
    · exact z _ hj edge
    have eq := two_rows hp hq cop (trim size z rows) (trim size z cols) (j-w) (by omega)
    rw [Nat.add_sub_of_le (by omega : w ≤ j)] at eq
    exact eq
  intro i hi
  have ans := line (i % h) (Nat.mod_lt _ hh) (i/h) (Nat.div_lt_of_lt_mul hi)
  rwa [Nat.mod_add_div] at ans

end CotangentPath
end

section
open Finset
namespace CotangentPath

variable {p q n b k : ℕ} {T : ℕ → ℚ} {c : ℚ} {f : ℕ → ℤ}

def scaled (n : ℕ) (T : ℕ → ℚ) (c : ℚ) (f : ℕ → ℤ) : Prop :=
  ∀ i < n, c * T i = (f i : ℚ)

lemma clear (n : ℕ) (T : ℕ → ℚ) : ∃ c : ℚ, c ≠ 0 ∧ ∃ f, scaled n T c f := by
  let d := ∏ i ∈ range n, (T i).den
  have nonzero : d ≠ 0 := prod_ne_zero_iff.mpr fun i _ => (T i).den_nz
  refine ⟨↑d, by exact_mod_cast nonzero, fun i => ((d : ℚ)*T i).num, ?_⟩
  intro i hi
  obtain ⟨a, e⟩ := dvd_prod_of_mem (fun j => (T j).den) (mem_range.mpr hi)
  change d = (T i).den * a at e
  have eq : (d : ℚ) * T i = ((a*(T i).num : ℤ) : ℚ) := by
    rw [e, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num]
    ring
  simp only [eq, Rat.num_intCast]

def drops (n b : ℕ) (T : ℕ → ℚ) : Prop :=
  ∀ (c : ℚ) (f : ℕ → ℤ), scaled n T c f → ∀ i < n, (f i : ZMod b) = 0

lemma smaller (big : 1 < b) (rule : drops n b T) (i : ℕ) (hi : i < n)
    {c : ℚ} {f : ℕ → ℤ} (hc : c ≠ 0) (scale : scaled n T c f) : T i = 0 := by
  by_contra ne
  have live : f i ≠ 0 := by
    intro e
    exact mul_ne_zero hc ne ((scale i hi).trans (by rw [e, Int.cast_zero]))
  have dv (j : ℕ) : ∃ a : ℤ, j < n → f j = ↑b*a := by
    by_cases h : j < n
    · obtain ⟨a, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (rule c f scale j h)
      exact ⟨a, fun _ => e⟩
    exact ⟨0, fun z => (h z).elim⟩
  choose g hg using dv
  have pos : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have sm : scaled n T (c/b) g := by
    intro j hj
    rw [div_mul_eq_mul_div, scale j hj, hg j hj, Int.cast_mul, Int.cast_natCast,
      mul_div_cancel_left₀ _ pos]
  have dec : (g i).natAbs < (f i).natAbs := by
    have z : g i ≠ 0 := fun h => live (by rw [hg i hi, h, mul_zero])
    rw [hg i hi, Int.natAbs_mul, Int.natAbs_natCast]
    simpa using Nat.mul_lt_mul_of_pos_right big (Int.natAbs_pos.mpr z)
  exact ne (smaller big rule i hi (div_ne_zero hc pos) sm)
termination_by (f i).natAbs
decreasing_by exact dec

theorem descend (big : 1 < b) (rule : drops n b T) :
    ∀ i < n, T i = 0 := by
  obtain ⟨c, hc, f, scale⟩ := clear n T
  exact fun i hi => smaller big rule i hi hc scale

lemma cast_sums {A : ℕ} (hp : 0 < p) (one : law p q (↑A) T) (scale : scaled (p*q) T c f)
    (rhs : ∀ i < q, (A : ZMod b) * (f (p*i) : ZMod b) = 0) :
    nullSums p q (fun j => (f j : ZMod b)) := by
  intro i hi
  have eq : ∑ j ∈ range p, f (i+q*j) = (A : ℤ) * f (p*i) := by
    have t : ((∑ j ∈ range p, f (i+q*j) : ℤ) : ℚ) = (((A : ℤ)*f (p*i) : ℤ) : ℚ) := by
      rw [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
      have left : ∑ j ∈ range p, (f (i+q*j) : ℚ) = c * ∑ j ∈ range p, T (i+q*j) := by
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro j hj
        have bound := Nat.mul_le_mul_left q (show j+1 ≤ p from mem_range.mp hj)
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm q p] at bound
        exact (scale _ (by omega)).symm
      rw [left, one i hi]
      rw [← scale (p*i) (Nat.mul_lt_mul_of_pos_left hi hp)]
      ring
    exact_mod_cast t
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, rhs i hi] using
    congrArg (fun z : ℤ => (z : ZMod b)) eq

lemma cast_holes (head : holes n k T) (scale : scaled n T c f) (b : ℕ) :
    holes n k (fun j => (f j : ZMod b)) := by
  intro i hi edge
  have t := scale i hi
  rw [head i hi edge, mul_zero] at t
  have e : f i = 0 := by exact_mod_cast t.symm
  simp only [e, Int.cast_zero]

end CotangentPath
end

section
open Finset
namespace CotangentPath

variable {p q h w k A B : ℕ} {σ : ℚ} {T : ℕ → ℚ}

lemma cast_null {d : ℕ} {f : ℕ → ℤ} {c : ℚ} (hp : 0 < p)
    (one : law p q (A : ℚ) T) (scale : scaled (p*q) T c f)
    (dv : d = A ∨ ∀ i < q, T (p*i) = 0) :
    nullSums p q (fun j => (f j : ZMod d)) := by
  refine cast_sums hp one scale ?_
  intro i hi
  rcases dv with e | e
  · subst d
    rw [ZMod.natCast_self, zero_mul]
  have r := scale (p*i) (Nat.mul_lt_mul_of_pos_left hi hp)
  rw [e _ hi, mul_zero] at r
  have t : f (p*i) = 0 := by exact_mod_cast r.symm
  rw [t, Int.cast_zero, mul_zero]

lemma lifted_zero (hp : 0 < p) (hq : p ≤ q) (cop : Nat.Coprime q p)
    (hh : 0 < h) (size : 2*w+(q+(p-1)) = p*q)
    (ha : 1 < A) (hb : 1 < B)
    (symm : reflect (h*(p*q)) σ T)
    (one : law p (h*q) (A : ℚ) T) (two : law q (h*p) (B : ℚ) T)
    (small : early (h*w) T)
    (zero : (∀ i < h*q, T (p*i) = 0) ∨ (∀ i < h*p, T (q*i) = 0)) :
    ∀ i < h*(p*q), T i = 0 := by
  have base : T 0 = 0 := by
    rcases zero with z | z
    · simpa using z 0 (Nat.mul_pos hh (by omega))
    simpa using z 0 (Nat.mul_pos hh hp)
  have edge : holes (h*(p*q)) (h*w) T := by
    intro i hi blank
    by_cases z : i = 0
    · rwa [z]
    rcases blank with lo | up
    · exact small _ (by omega) lo.le
    have e := symm (h*(p*q)-i) (by omega) (by omega)
    rw [Nat.sub_sub_self hi.le, small (h*(p*q)-i) (by omega) (by omega), mul_zero] at e
    exact e
  have test (d : ℕ) (big : 1 < d)
      (dv₁ : d = A ∨ ∀ i < h*q, T (p*i) = 0)
      (dv₂ : d = B ∨ ∀ i < h*p, T (q*i) = 0) : ∀ i < h*(p*q), T i = 0 := by
    apply descend big
    intro c f scale
    have sc₁ : scaled (p*(h*q)) T c f := by rw [Nat.mul_left_comm]; exact scale
    have sc₂ : scaled (q*(h*p)) T c f := by rw [show q*(h*p) = h*(p*q) by ring]; exact scale
    exact slice hp hq cop hh size (cast_holes edge scale d)
      (cast_null (by omega) two sc₂ dv₂) (cast_null hp one sc₁ dv₁)
  rcases zero with z | z
  · exact test B hb (Or.inr z) (Or.inl rfl)
  exact test A ha (Or.inl rfl) (Or.inr z)

def good (p q w A B : ℕ) (σ : ℚ) (h : ℕ) : Prop :=
  ∀ (T : ℕ → ℚ), reflect (h*(p*q)) σ T →
    law p (h*q) (A : ℚ) T → law q (h*p) (B : ℚ) T → early (h*w) T →
    ∀ i < h*(p*q), T i = 0

lemma restrict_law {c : ℚ} (hk : 0 < k) (one : law p (k*h*q) c T) :
    law p (h*q) c (fun a => T (k*a)) := by
  intro a ha
  have out := one (k*a) (by rw [Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left ha hk)
  rw [Nat.mul_left_comm p k a] at out
  refine Eq.trans ?_ out
  apply sum_congr rfl
  intro j _
  change T (k*(a+h*q*j)) = _
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]

lemma lift_step (hp : 0 < p) (hq : p ≤ q) (cop : Nat.Coprime q p)
    (hh : 0 < h) (size : 2*w+(q+(p-1)) = p*q)
    (ha : 1 < A) (hb : 1 < B)
    (old : good p q w A B σ h) (which : k = p ∨ k = q) :
    good p q w A B σ (k*h) := by
  intro T symm one two small
  have hk : 0 < k := by omega
  have r : reflect (h*(p*q)) σ (fun a => T (k*a)) := by
    intro a lo hi
    have e := symm (k*a) (Nat.mul_pos hk lo)
      (by rw [Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hi hk)
    rwa [Nat.mul_assoc, ← Nat.mul_sub] at e
  have s : early (h*w) (fun a => T (k*a)) := by
    intro a lo hi
    exact small _ (Nat.mul_pos hk lo) (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left k hi)
  have z := old _ r (restrict_law hk one) (restrict_law hk two) s
  apply lifted_zero hp hq cop (Nat.mul_pos hk hh) size ha hb symm one two small
  rcases which with e | e
  · subst k
    left
    rwa [show p*h*q = h*(p*q) by ring]
  subst k
  right
  rwa [show q*h*p = h*(p*q) by ring]

theorem powers (hp : 0 < p) (hq : p ≤ q) (cop : Nat.Coprime q p)
    (size : 2*w+(q+(p-1)) = p*q)
    (ha : 1 < A) (hb : 1 < B)
    (base : good p q w A B σ 1) (u v : ℕ) :
    good p q w A B σ (p^u*q^v) := by
  have pos : 0 < q := by omega
  induction u with
  | zero =>
    rw [pow_zero, one_mul]
    induction v with
    | zero => rwa [pow_zero]
    | succ v ih =>
      rw [pow_succ']
      exact lift_step hp hq cop (by positivity) size ha hb ih (Or.inr rfl)
  | succ u ih =>
    rw [pow_succ', Nat.mul_assoc]
    exact lift_step hp hq cop (by positivity) size ha hb ih (Or.inl rfl)

theorem odd_powers {l m : ℕ} (hl : 0 < l) (hm : l < m)
    (cop : Nat.Coprime (2*m+1) (2*l+1)) (sign : |σ| = 1)
    (ha : 1 < A) (hb : 1 < B) (u v : ℕ) :
    good (2*l+1) (2*m+1) (2*l*m) A B σ ((2*l+1)^u*(2*m+1)^v) := by
  refine powers (by omega) (by omega) cop ?_ ha hb ?_ u v
  · rw [Nat.add_sub_cancel]
    ring
  intro T
  simp only [one_mul]
  exact fun symm one two small =>
    distribution hl hm cop sign (by exact_mod_cast ha) (by exact_mod_cast hb) symm one two small

end CotangentPath
end

section
open Finset
namespace CotangentPath

variable {T : ℕ → ℚ} {p h w m : ℕ} {σ A B : ℚ}

lemma minimal (I : Finset ℕ) (big : 1 < A)
    (step : ∀ i ∈ I, T i ≠ 0 → ∃ j ∈ I, |T i| = A*|T j|) :
    ∀ i ∈ I, T i = 0 := by
  intro i hi
  by_contra z
  let s := I.filter (fun j => T j ≠ 0)
  obtain ⟨a, ha, least⟩ := exists_min_image s (fun j => |T j|) ⟨i, mem_filter.mpr ⟨hi, z⟩⟩
  obtain ⟨in_a, live⟩ := mem_filter.mp ha
  obtain ⟨b, hb, eq⟩ := step _ in_a live
  have nz : T b ≠ 0 := by
    intro e
    rw [e, abs_zero, mul_zero] at eq
    exact live (abs_eq_zero.mp eq)
  have t := least b (mem_filter.mpr ⟨hb, nz⟩)
  have bound := mul_lt_mul_of_pos_right big (abs_pos.mpr nz)
  rw [one_mul, ← eq] at bound
  exact (not_lt_of_ge t) bound

lemma two_base (hm : 0 < m) (sign : |σ| = 1) (ha : 1 < A) (hb : 1 < B)
    (symm : reflect (2*(2*m+1)) σ T)
    (one : law 2 (2*m+1) A T) (two : law (2*m+1) 2 B T)
    (small : early m T) :
    ∀ j < 2*(2*m+1), T j = 0 := by
  have pos : 0 < A := by linarith
  have low : ∀ j ∈ Ico 1 (2*m+1), T j = 0 := by
    refine minimal _ ha ?_
    intro i hi ne
    obtain ⟨lo, up⟩ := mem_Ico.mp hi
    have gt : m < i := lt_of_not_ge fun t => ne (small i (by omega) t)
    let a := 2*m+1-i
    have smallA : 0 < a ∧ a ≤ m := by unfold a; omega
    refine ⟨2*a, mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    have e := one a (by omega)
    rw [sum_range_succ, sum_range_one, mul_zero, add_zero, mul_one, small a smallA.1 smallA.2,
      zero_add, show a+(2*m+1) = 2*(2*m+1)-i by unfold a; omega,
      symm _ (by omega) (by omega)] at e
    have t := congrArg abs e
    rwa [abs_mul, abs_mul, sign, abs_of_pos pos, one_mul] at t
  have good (i : ℕ) (hi : i < 2*(2*m+1)) (nz : i ≠ 0) (mid : i ≠ 2*m+1) :
      T i = 0 := by
    by_cases side : i < 2*m+1
    · exact low i (mem_Ico.mpr ⟨by omega, side⟩)
    have e := symm (2*(2*m+1)-i) (by omega) (by omega)
    rw [Nat.sub_sub_self hi.le, low (2*(2*m+1)-i) (mem_Ico.mpr ⟨by omega, by omega⟩),
      mul_zero] at e
    exact e
  have scale : large B := Or.inr (by rw [abs_of_pos (by linarith : 0 < B)]; exact hb)
  have mid : T (2*m+1) = 0 := by
    have e := two 1 (by omega)
    rw [sum_eq_single_of_mem m (mem_range.mpr (by omega)), mul_one,
      show 1+2*m = 2*m+1 by omega] at e
    · exact fixed scale e
    intro i hi ne
    have := mem_range.mp hi
    exact good _ (by omega) (by omega) (by omega)
  have zero : T 0 = 0 := by
    have e := two 0 (by omega)
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega)), mul_zero, zero_add, mul_zero] at e
    · exact fixed scale e
    intro i hi ne
    have := mem_range.mp hi
    exact good _ (by omega) (by omega) (by omega)
  intro j hj
  by_cases z : j = 0
  · rwa [z]
  by_cases c : j = 2*m+1
  · rwa [c]
  exact good _ hj z c

theorem even_powers {a b : ℕ} (hm : 0 < m) (sign : |σ| = 1)
    (ha : 1 < a) (hb : 1 < b) (u v : ℕ) :
    good 2 (2*m+1) m a b σ (2^u*(2*m+1)^v) := by
  refine powers (by omega) (by omega) (Nat.coprime_two_right.mpr ⟨m, by omega⟩)
    (by omega) ha hb ?_ u v
  intro T
  simp only [one_mul]
  exact fun symm one two small =>
    two_base hm sign (by exact_mod_cast ha) (by exact_mod_cast hb) symm one two small

lemma one_gap (hp : 1 < p) (hh : 0 < h) (size : 2*w+h=p*h)
    (ha : 1 < A) (symm : reflect (p*h) σ T) (one : law p h A T)
    (small : early w T) (base : T 0 = 0) :
    ∀ i < p*h, T i = 0 := by
  have interval (i : ℕ) (hi : i < p*h) (live : T i ≠ 0) : w < i ∧ i < w+h := by
    have pos : 0 < i := by
      by_contra! e
      exact live (by rw [show i = 0 by omega, base])
    refine ⟨lt_of_not_ge fun t => live (small i pos t), ?_⟩
    by_contra! e
    have t := symm (p*h-i) (by omega) (by omega)
    rw [Nat.sub_sub_self hi.le, small (p*h-i) (by omega) (by omega), mul_zero] at t
    exact live t
  have z : ∀ j ∈ range (p*h), T j = 0 := by
    refine minimal _ ha ?_
    intro i hi ne
    have bound := mem_range.mp hi
    have part := Nat.mod_add_div i h
    have r := Nat.mod_lt i hh
    have d := (Nat.div_lt_iff_lt_mul hh).mpr bound
    refine ⟨p*(i % h), mem_range.mpr (Nat.mul_lt_mul_of_pos_left r (by omega)), ?_⟩
    have e := one _ r
    rw [sum_eq_single_of_mem (i/h) (mem_range.mpr d), part] at e
    · rw [e, abs_mul, abs_of_pos (by linarith : 0 < A)]
    intro j hj diff
    have up := Nat.mul_le_mul_left h (show j+1 ≤ p from mem_range.mp hj)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm h p] at up
    by_contra nz
    have yi := interval i bound ne
    have yj := interval (i % h+h*j) (by omega) nz
    rcases lt_or_gt_of_ne diff with lt | gt
    · have k := Nat.mul_le_mul_left h (show j+1 ≤ i/h by omega)
      rw [Nat.mul_add, Nat.mul_one] at k
      omega
    have k := Nat.mul_le_mul_left h (show i/h+1 ≤ j by omega)
    rw [Nat.mul_add, Nat.mul_one] at k
    omega
  exact fun i hi => z i (mem_range.mpr hi)

end CotangentPath
end

section
open Finset

namespace CotangentPath
namespace Six

variable {q p n k h A B : ℕ} {T : ℕ → ℚ} {σ c : ℚ} {f : ℕ → ℤ}

def relation {G : Type*} [Semiring G] (p n : ℕ) (b : G) (U : ℕ → G) : Prop :=
  ∀ i < n, ∑ j ∈ range p, U (i+n*j) = b * U (p*i)

lemma reduce_law (b : ℕ) (pos : 0 < p) (rule : law p n (↑A) T)
    (scale : scaled (p*n) T c f) : relation p n (A : ZMod b) (fun j => (f j : ZMod b)) := by
  intro i hi
  have left : ∑ j ∈ range p, (f (i+n*j) : ℚ) = c * ∑ j ∈ range p, T (i+n*j) := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro j hj
    have h := Nat.mul_le_mul_left n (show j+1 ≤ p from mem_range.mp hj)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm n p] at h
    exact (scale _ (by omega)).symm
  have eq : ∑ j ∈ range p, f (i+n*j) = (A : ℤ) * f (p*i) := by
    have t : ((∑ j ∈ range p, f (i+n*j) : ℤ) : ℚ) = (((A : ℤ)*f (p*i) : ℤ) : ℚ) := by
      rw [Int.cast_sum, Int.cast_mul, Int.cast_natCast, left, rule i hi,
        ← scale _ (Nat.mul_lt_mul_of_pos_left hi pos)]
      ring
    exact_mod_cast t
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using
    congrArg (fun a : ℤ => (a : ZMod b)) eq

def away (q : ℕ) (T : ℕ → ℚ) (i : ℕ) : ℚ :=
  if q ∣ i then 0 else T i

lemma away_law (cop : q.Coprime p) (step : q ∣ n) (rule : law p n c T) :
    law p n c (away q T) := by
  intro i hi
  have test (j : ℕ) : q ∣ i+n*j ↔ q ∣ i :=
    (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left step j)).symm
  have rhs : q ∣ p*i ↔ q ∣ i := ⟨cop.dvd_of_dvd_mul_left, fun u => dvd_mul_of_dvd_right u p⟩
  by_cases h : q ∣ i
  · simp [away, test, rhs, h]
  simpa [away, test, rhs, h] using rule i hi

lemma cast_at {i : ℕ} (b : ℕ) (scale : scaled n T c f) (hi : i < n) (e : T i = 0) :
    (f i : ZMod b) = 0 := by
  have t := scale i hi
  rw [e, mul_zero] at t
  have z : f i = 0 := by exact_mod_cast t.symm
  rw [z, Int.cast_zero]

theorem expand {G : Type*} [Semiring G] {U : ℕ → G} {b : G}
    (odd : q % 2 = 1)
    (lo : ∀ i ≤ q, U i = 0) (hi : ∀ i, 5*q ≤ i → i < 6*q → U i = 0)
    (pair : ∀ i < 3*q, U (i+3*q) = U i)
    (triple : relation 3 (2*q) b U) :
    ∀ i < 6*q, U i = 0 := by
  have upper (i : ℕ) (a : 2*q ≤ i) (z : i < 3*q) : U i = 0 := by
    rw [← pair i z]
    exact hi _ (by omega) (by omega)
  have band (i : ℕ) (bound : i < 3*q) (ne : U i ≠ 0) : q < i ∧ i < 2*q :=
    ⟨lt_of_not_ge fun e => ne (lo i e), lt_of_not_ge fun e => ne (upper i e bound)⟩
  have vanish (i : ℕ) (bound : i < 3*q) : U i = 0 := by
    classical
    by_contra ne
    let s := (range (3*q)).filter (fun j => U j ≠ 0)
    let dist := fun j : ℕ => (2*j-3*q)+(3*q-2*j)
    obtain ⟨u, hu, best⟩ := exists_max_image s dist ⟨i, mem_filter.mpr ⟨mem_range.mpr bound, ne⟩⟩
    obtain ⟨hu', live⟩ := mem_filter.mp hu
    have size := mem_range.mp hu'
    have pos := band u size live
    let t := u-q
    have a : t < q := by unfold t; omega
    have eq := triple t (by omega)
    rw [sum_range_succ, sum_range_succ, sum_range_one, mul_zero, add_zero, mul_one,
      lo _ a.le, upper (t+2*q) (by omega) (by omega), zero_add, zero_add,
      show t+2*q*2 = u+3*q by unfold t; omega, pair u size] at eq
    have nz : U (3*t) ≠ 0 := fun z => live (by rw [eq, z, mul_zero])
    have far := best (3*t) (mem_filter.mpr ⟨mem_range.mpr (by omega), nz⟩)
    unfold dist t at far
    omega
  intro i hi'
  by_cases small : i < 3*q
  · exact vanish i small
  have w := pair (i-3*q) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 3*q ≤ i), vanish (i-3*q) (by omega)] at w

lemma interior (hq : q.Prime) (big : 5 ≤ q) (hk : 0 < k)
    (symm : reflect (6*q) σ T)
    (two : law 2 (3*q) (↑(2^k : ℕ)) T) (three : law 3 (2*q) (↑A) T)
    (small : early (q-1) T) : ∀ i < 6*q, away q T i = 0 := by
  have cop (p : ℕ) (a : 0 < p) (b : p < q) : q.Coprime p :=
    hq.coprime_iff_not_dvd.mpr fun d => (Nat.not_le_of_lt b) (Nat.le_of_dvd a d)
  apply descend (show 1 < 2 by decide)
  intro mul f sc
  have sc₂ : scaled (2*(3*q)) (away q T) mul f := by rw [← Nat.mul_assoc]; exact sc
  have sc₃ : scaled (3*(2*q)) (away q T) mul f := by rw [← Nat.mul_assoc]; exact sc
  have zero (i : ℕ) (hi : i < 6*q) (edge : i ≤ q ∨ 5*q ≤ i) :
      (f i : ZMod 2) = 0 := by
    apply cast_at 2 sc hi
    unfold away
    split
    · rfl
    next ne =>
      have p : 0 < i := Nat.pos_of_ne_zero fun e => ne (e.symm ▸ dvd_zero q)
      rcases edge with a | a
      · exact small i p (by have : i ≠ q := fun e => ne (e.symm ▸ dvd_refl q); omega)
      have d : i ≠ 5*q := fun e => ne (e.symm ▸ dvd_mul_left q 5)
      have r := symm (6*q-i) (by omega) (by omega)
      rwa [Nat.sub_sub_self hi.le, small (6*q-i) (by omega) (by omega), mul_zero] at r
  have odd : q % 2 = 1 := by have := hq.eq_two_or_odd; omega
  refine expand odd (fun i hi => zero i (by omega) (Or.inl hi))
    (fun i a b => zero i b (Or.inr a)) ?_
    (reduce_law 2 (by decide : 0 < 3)
      (away_law (cop _ (by decide) (by omega)) (dvd_mul_left ..) three) sc₃)
  intro i hi
  have r := reduce_law 2 (by decide : 0 < 2)
    (away_law (cop _ (by decide) (by omega)) (dvd_mul_left ..) two) sc₂ i hi
  rw [sum_range_succ, sum_range_one, mul_zero, add_zero, mul_one,
    Nat.cast_pow, ZMod.natCast_self, zero_pow hk.ne', zero_mul] at r
  have neg : ∀ x : ZMod 2, -x = x := by decide
  exact (eq_neg_of_add_eq_zero_right r).trans (neg _)

lemma one_position (cop : q.Coprime p) {a i j : ℕ} (hi : i < q) (hj : j < q)
    (u : q ∣ a+p*i) (v : q ∣ a+p*j) : i = j := by
  have bound {x y : ℕ} (hx : x < q) (d : q ∣ a+p*x) (e : q ∣ a+p*y) : x ≤ y := by
    by_contra! gt
    have dvd := Nat.dvd_sub d e
    rw [Nat.add_sub_add_left, ← Nat.mul_sub] at dvd
    have z := Nat.le_of_dvd (show 0 < x-y by omega) (cop.dvd_of_dvd_mul_left dvd)
    omega
  exact le_antisymm (bound hi u v) (bound hj v u)

theorem multiples (cop : q.Coprime p) (hp : 0 < p) (hq : 0 < q)
    (big : 1 < c) (rule : law q p c T)
    (outside : ∀ i < p*q, away q T i = 0) : ∀ i < p*q, T i = 0 := by
  have zero (i : ℕ) (hi : i < p*q) (ne : ¬ q ∣ i) : T i = 0 := by
    simpa [away, ne] using outside i hi
  have h : ∀ i ∈ range (p*q), T i = 0 := by
    apply minimal _ big
    intro i hi live
    have size := mem_range.mp hi
    have hr := Nat.mod_lt i hp
    have hd := Nat.div_lt_of_lt_mul size
    have dv : q ∣ i % p+p*(i/p) := by
      rw [Nat.mod_add_div]
      exact of_not_not fun ne => live (zero i size ne)
    have e := rule _ hr
    rw [sum_eq_single_of_mem (i/p) (mem_range.mpr hd), Nat.mod_add_div] at e
    · refine ⟨q*(i % p), mem_range.mpr ?_, ?_⟩
      · rw [Nat.mul_comm p q]
        exact Nat.mul_lt_mul_of_pos_left hr hq
      rw [e, abs_mul, abs_of_pos (by linarith : 0 < c)]
    intro j hj ne
    have small := mem_range.mp hj
    have u := Nat.mul_le_mul_left p (show j+1 ≤ q from small)
    rw [Nat.mul_add, Nat.mul_one] at u
    exact zero _ (by omega) fun z => ne (one_position cop small hd z dv)
  exact fun i hi => h i (mem_range.mpr hi)

theorem base (hq : q.Prime) (big : 5 ≤ q) (hk : 0 < k) (hb : 1 < c)
    (symm : reflect (6*q) σ T)
    (two : law 2 (3*q) (↑(2^k : ℕ)) T) (three : law 3 (2*q) (↑A) T)
    (last : law q 6 c T)
    (small : early (q-1) T) : ∀ i < 6*q, T i = 0 := by
  have cop : q.Coprime 6 := by
    apply hq.coprime_iff_not_dvd.mpr
    intro d
    have : q ∣ 2 ∨ q ∣ 3 := hq.dvd_mul.mp (show q ∣ 2*3 from d)
    rcases this with h|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
  exact multiples cop (by decide) hq.pos hb last (interior hq big hk symm two three small)

end Six
end CotangentPath
end

section
open Finset
namespace CotangentPath.Six
variable {G : Type*} [AddCommGroup G] {q : ℕ} {V : ℕ → G}

structure Stripe (q : ℕ) (V : ℕ → G) : Prop where
  size : 5 ≤ q
  ends : holes (6*q) (q-1) V
  pair : nullSums 2 (3*q) V
  triple : nullSums 3 (2*q) V

lemma Stripe.lines (s : Stripe q V) (i : ℕ) (hi : i < q) :
    V (i+q) = V i + V (i+2*q) ∧
    V (i+3*q) = -V i ∧ V (i+4*q) = -V (i+q) ∧ V (i+5*q) = -V (i+2*q) := by
  have h (j : ℕ) (hj : j < 3*q) : V (j+3*q) = -V j := by
    have a := s.pair j hj
    rw [sum_range_succ, sum_range_one, mul_zero, add_zero, mul_one] at a
    exact eq_neg_of_add_eq_zero_right a
  have e := s.triple i (by omega)
  rw [sum_range_succ, sum_range_succ, sum_range_one, mul_zero, add_zero, mul_one,
    show i+2*q*2 = i+q+3*q by omega, h _ (by omega), ← sub_eq_add_neg] at e
  exact ⟨(sub_eq_zero.mp e).symm, h i (by omega), by
    rw [show i+4*q=i+q+3*q by omega, h _ (by omega)], by
    rw [show i+5*q=i+2*q+3*q by omega, h _ (by omega)]⟩

lemma Stripe.zeros (s : Stripe q V) (i : ℕ) (hi : i < q)
    (a : V i = 0) (b : V (i+2*q) = 0) :
    V i = 0 ∧ V (i+q) = 0 ∧ V (i+2*q) = 0 ∧
    V (i+3*q) = 0 ∧ V (i+4*q) = 0 ∧ V (i+5*q) = 0 := by
  obtain ⟨one, three, four, five⟩ := s.lines i hi
  simp [one, three, four, five, a, b]

lemma Stripe.inside (s : Stripe q V) (i : ℕ) (a : 0 < i) (b : i < q-1) :
    V i = 0 ∧ V (i+q) = 0 ∧ V (i+2*q) = 0 ∧
    V (i+3*q) = 0 ∧ V (i+4*q) = 0 ∧ V (i+5*q) = 0 := by
  apply s.zeros i (by omega) (s.ends i (by omega) (.inl b))
  have z := s.ends (i+5*q) (by omega) (.inr (by omega))
  rwa [(s.lines i (by omega)).2.2.2, neg_eq_zero] at z

lemma Stripe.border (s : Stripe q V) :
    V 0 = 0 ∧ V (2*q) = V q ∧ V (3*q) = 0 ∧ V (4*q) = -V q ∧
    V (3*q-1) = 0 ∧ V (5*q-1) = -V (q-1) := by
  have big := s.size
  have z := s.ends 0 (by omega) (.inl (by omega))
  obtain ⟨one, three, four, _⟩ := s.lines 0 (by omega)
  simp only [zero_add, z, neg_zero] at one three four
  obtain ⟨u, _, v, w⟩ := s.lines (q-1) (by omega)
  have e := s.ends (q-1+5*q) (by omega) (.inr (by omega))
  rw [w, neg_eq_zero] at e
  rw [e, add_zero] at u
  rw [u] at v
  rw [show q-1+4*q=5*q-1 by omega] at v
  rw [show q-1+2*q=3*q-1 by omega] at e
  exact ⟨z, one.symm, three, four, e, v⟩

theorem Stripe.support (s : Stripe q V) (i : ℕ) (hi : i < 6*q) (ne : V i ≠ 0) :
    i = q-1 ∨ i = q ∨ i = 2*q-1 ∨ i = 2*q ∨
    i = 4*q-1 ∨ i = 4*q ∨ i = 5*q-1 ∨ i = 5*q := by
  have big := s.size
  have e (j : ℕ) (a : 0 < j) (b : j < q-1) :
      i ≠ j ∧ i ≠ j+q ∧ i ≠ j+2*q ∧ i ≠ j+3*q ∧ i ≠ j+4*q ∧ i ≠ j+5*q := by
    obtain ⟨u,v,w,x,y,z⟩ := s.inside j a b
    exact ⟨fun k => ne (k.symm ▸ u), fun k => ne (k.symm ▸ v), fun k => ne (k.symm ▸ w),
      fun k => ne (k.symm ▸ x), fun k => ne (k.symm ▸ y), fun k => ne (k.symm ▸ z)⟩
  have z : ¬(i < q-1 ∨ 6*q ≤ q-1+i) := fun h => ne (s.ends i hi h)
  obtain ⟨_,_,t,_,u,_⟩ := s.border
  have x : i ≠ 3*q := fun k => ne (k.symm ▸ t)
  have y : i ≠ 3*q-1 := fun k => ne (k.symm ▸ u)
  have a := e (i-q)
  have b := e (i-2*q)
  have c := e (i-3*q)
  have d := e (i-4*q)
  omega

lemma Stripe.sum_first (s : Stripe q V) (modulus : q % 6 = 1 ∨ q % 6 = 5) :
    (∑ j ∈ range q, V (6*j)) = 0 → V (q-1) = 0 := by
  intro e
  have big := s.size
  rcases modulus with m | m
  · rw [sum_eq_single_of_mem (q/6) (mem_range.mpr (by omega)), show 6*(q/6)=q-1 by omega] at e
    · exact e
    intro j hj ne
    have small := mem_range.mp hj
    by_contra live
    have := s.support (6*j) (by omega) live
    omega
  rw [sum_eq_single_of_mem ((5*q-1)/6) (mem_range.mpr (by omega)),
    show 6*((5*q-1)/6)=5*q-1 by omega, s.border.2.2.2.2.2, neg_eq_zero] at e
  · exact e
  intro j hj ne
  have small := mem_range.mp hj
  by_contra live
  have := s.support (6*j) (by omega) live
  omega

lemma Stripe.sum_second (s : Stripe q V) (modulus : q % 6 = 1 ∨ q % 6 = 5) :
    (∑ j ∈ range q, V (2+6*j)) = 0 → V q = 0 := by
  intro e
  have big := s.size
  rcases modulus with m | m
  · rw [sum_eq_single_of_mem ((2*q)/6) (mem_range.mpr (by omega)),
      show 2+6*((2*q)/6)=2*q by omega, s.border.2.1] at e
    · exact e
    intro j hj ne
    have small := mem_range.mp hj
    by_contra live
    have := s.support (2+6*j) (by omega) live
    omega
  rw [sum_eq_single_of_mem ((4*q)/6) (mem_range.mpr (by omega)),
    show 2+6*((4*q)/6)=4*q by omega, s.border.2.2.2.1, neg_eq_zero] at e
  · exact e
  intro j hj ne
  have small := mem_range.mp hj
  by_contra live
  have := s.support (2+6*j) (by omega) live
  omega

theorem Stripe.all (s : Stripe q V) (a : V (q-1) = 0) (b : V q = 0) :
    ∀ i < 6*q, V i = 0 := by
  have big := s.size
  have u := s.zeros 0 (by omega) s.border.1 (by rw [zero_add, s.border.2.1, b])
  have v := s.zeros (q-1) (by omega) a (by
    rw [show q-1+2*q=3*q-1 by omega, s.border.2.2.2.2.1])
  simp only [zero_add] at u
  rw [show q-1+q=2*q-1 by omega, show q-1+3*q=4*q-1 by omega,
    show q-1+4*q=5*q-1 by omega] at v
  intro i hi
  by_contra ne
  rcases s.support i hi ne with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp_all only [not_true_eq_false]

end CotangentPath.Six
end

section
open Finset

namespace CotangentPath.Six

variable {G : Type*} [Ring G] {q h r i : ℕ} {U : ℕ → G} {c : G}

def lane (h r : ℕ) (U : ℕ → G) (i : ℕ) : G := U (r+h*i)

lemma lanes (big : 5 ≤ q) (hr : r < h)
    (z : holes (6*(h*q)) (h*(q-1)) U)
    (a : nullSums 2 (3*(h*q)) U) (b : nullSums 3 (2*(h*q)) U) :
    Stripe q (lane h r U) := by
  have size (j k : ℕ) (e : j < k) : r+h*j < h*k := by
    have up := Nat.mul_le_mul_left h (show j+1 ≤ k from e)
    rw [Nat.mul_add, Nat.mul_one] at up
    omega
  refine ⟨big, ?_, ?_, ?_⟩
  · intro i hi edge
    apply z
    · rw [show 6*(h*q)=h*(6*q) by ring]
      exact size _ _ hi
    rcases edge with e|e
    · exact Or.inl (size _ _ e)
    right
    have t := Nat.mul_le_mul_left h e
    rw [show h*(6*q)=6*(h*q) by ring, Nat.mul_add] at t
    omega
  · intro i hi
    have e := a (r+h*i) (by rw [show 3*(h*q)=h*(3*q) by ring]; exact size _ _ hi)
    rw [← e]
    refine sum_congr rfl ?_
    intro j _
    unfold lane
    congr 1
    ring
  intro i hi
  have e := b (r+h*i) (by rw [show 2*(h*q)=h*(2*q) by ring]; exact size _ _ hi)
  rw [← e]
  refine sum_congr rfl ?_
  intro j _
  unfold lane
  congr 1
  ring

lemma left_edge (big : 5 ≤ q) (modulus : q % 6 = 1 ∨ q % 6 = 5)
    (z : holes (6*(h*q)) (h*(q-1)) U)
    (rows : ∀ r < h, Stripe q (lane h r U))
    (rule : relation q (6*h) c U) (r : ℕ) (hr : r < h) :
    lane h r U (q-1) = 0 := by
  apply (rows r hr).sum_first modulus
  have e := rule r (by omega)
  have lower : q*r < h*(q-1)+r := by
    have lt := Nat.mul_lt_mul_of_pos_right hr (show 0 < q-1 by omega)
    have t : q*r = r*(q-1)+r := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.mul_comm]
    omega
  have zero : U (q*r) = 0 := by
    by_cases lo : q*r < h*(q-1)
    · have up := Nat.mul_lt_mul_of_pos_left hr (show 0 < q by omega)
      rw [Nat.mul_comm q h] at up
      exact z _ (by omega) (.inl lo)
    have ih := left_edge big modulus z rows rule (q*r-h*(q-1)) (by omega)
    unfold lane at ih
    rwa [Nat.sub_add_cancel (le_of_not_gt lo)] at ih
  rw [zero, mul_zero] at e
  rw [← e]
  refine sum_congr rfl ?_
  intro j _
  unfold lane
  congr 1
  ring
termination_by r
decreasing_by omega

lemma middle (rows : ∀ r < h, Stripe q (lane h r U)) (hh : 0 < h)
    (lo : h ≤ i) (hi : i < h*q) : U (2*(h*q)+i) = 0 := by
  have hr := Nat.mod_lt i hh
  have hq := Nat.div_lt_of_lt_mul hi
  have low : 1 ≤ i/h := (Nat.le_div_iff_mul_le hh).mpr (by simpa)
  have row := rows (i % h) hr
  have big := row.size
  have v : lane h (i % h) U (2*q+i/h) = 0 := by
    by_contra ne
    have := row.support (2*q+i/h) (by omega) ne
    omega
  unfold lane at v
  rwa [Nat.mul_add, show i % h+(h*(2*q)+h*(i/h))=2*(h*q)+(i % h+h*(i/h)) by ring,
    Nat.mod_add_div] at v

lemma right_edge (big : 5 ≤ q) (modulus : q % 6 = 1 ∨ q % 6 = 5)
    (rows : ∀ r < h, Stripe q (lane h r U))
    (rule : relation q (6*h) c U) (root : U (h*q) = 0)
    (r : ℕ) (hr : r < h) : lane h r U q = 0 := by
  by_cases zero : r = 0
  · simpa [lane, zero] using root
  apply (rows r hr).sum_second modulus
  have e := rule (r+2*h) (by omega)
  have dec : r < q*r := by
    have := Nat.mul_lt_mul_of_pos_right (show 1 < q by omega) (show 0 < r by omega)
    simpa
  have v : U (q*(r+2*h)) = 0 := by
    rw [show q*(r+2*h)=2*(h*q)+q*r by ring]
    by_cases small : q*r < h
    · have k := right_edge big modulus rows rule root (q*r) small
      have a := (rows (q*r) small).border.2.1.trans k
      unfold lane at a
      rwa [show q*r+h*(2*q)=2*(h*q)+q*r by ring] at a
    exact middle rows (by omega) (by omega) (by
      rw [Nat.mul_comm h q]; exact Nat.mul_lt_mul_of_pos_left hr (by omega))
  rw [v, mul_zero] at e
  rw [← e]
  refine sum_congr rfl ?_
  intro j _
  unfold lane
  congr 1
  ring
termination_by h-r
decreasing_by omega

theorem edges (hh : 0 < h) (big : 5 ≤ q) (modulus : q % 6 = 1 ∨ q % 6 = 5)
    (z : holes (6*(h*q)) (h*(q-1)) U)
    (a : nullSums 2 (3*(h*q)) U) (b : nullSums 3 (2*(h*q)) U)
    (rule : relation q (6*h) c U) (root : U (h*q) = 0) :
    ∀ i < 6*(h*q), U i = 0 := by
  have rows (r : ℕ) (hr : r < h) := lanes big hr z a b
  intro i hi
  rw [show 6*(h*q) = h*(6*q) by ring] at hi
  have hr := Nat.mod_lt i hh
  have v := (rows _ hr).all (left_edge big modulus z rows rule _ hr)
    (right_edge big modulus rows rule root _ hr) (i/h) (Nat.div_lt_of_lt_mul hi)
  unfold lane at v
  rwa [Nat.mod_add_div] at v

end CotangentPath.Six
end

section
namespace CotangentPath.Six

variable {q k h b : ℕ} {T : ℕ → ℚ} {σ : ℚ}

def good (q k : ℕ) (σ : ℚ) (h : ℕ) : Prop :=
  ∀ T : ℕ → ℚ, reflect (6*(h*q)) σ T →
    law 2 (3*(h*q)) (↑(2^k : ℕ)) T → law 3 (2*(h*q)) (↑(3^k : ℕ)) T →
    law q (6*h) (↑(q^k : ℕ)) T → early (h*(q-1)) T →
    ∀ i < 6*(h*q), T i = 0

lemma mod_six (prime : q.Prime) (big : 5 ≤ q) : q % 6=1 ∨ q % 6=5 := by
  have a : ¬2 ∣ q := fun d => by
    have := (Nat.dvd_prime prime).mp d
    omega
  have b : ¬3 ∣ q := fun d => by
    have := (Nat.dvd_prime prime).mp d
    omega
  omega

lemma extend (prime : q.Prime) (big : 5 ≤ q) (pos : 0 < k) (hh : 0 < h)
    (symm : reflect (6*(h*q)) σ T)
    (two : law 2 (3*(h*q)) (↑(2^k : ℕ)) T)
    (three : law 3 (2*(h*q)) (↑(3^k : ℕ)) T)
    (last : law q (6*h) (↑(q^k : ℕ)) T)
    (small : early (h*(q-1)) T)
    (root : T (h*q) = 0)
    (gone : (∀ i < 3*(h*q), T (2*i) = 0) ∨ (∀ i < 2*(h*q), T (3*i) = 0)) :
    ∀ i < 6*(h*q), T i = 0 := by
  have hp := prime.pos
  have zero : T 0 = 0 := by
    rcases gone with a|b
    · simpa using a 0 (by positivity)
    simpa using b 0 (by positivity)
  have blank : holes (6*(h*q)) (h*(q-1)) T := by
    intro i hi edge
    by_cases z : i = 0
    · rwa [z]
    rcases edge with lo | up
    · exact small _ (by omega) lo.le
    have e := symm (6*(h*q)-i) (by omega) (by omega)
    rwa [Nat.sub_sub_self hi.le, small (6*(h*q)-i) (by omega) (by omega), mul_zero] at e
  have pass (b : ℕ) (hb : 1 < b)
      (x : b = 2^k ∨ ∀ i < 3*(h*q), T (2*i) = 0)
      (y : b = 3^k ∨ ∀ i < 2*(h*q), T (3*i) = 0) :
      ∀ i < 6*(h*q), T i = 0 := by
    apply descend hb
    intro c f sc
    have s₂ : scaled (2*(3*(h*q))) T c f := by rw [← Nat.mul_assoc]; exact sc
    have s₃ : scaled (3*(2*(h*q))) T c f := by rw [← Nat.mul_assoc]; exact sc
    have sq : scaled (q*(6*h)) T c f := by rw [show q*(6*h)=6*(h*q) by ring]; exact sc
    have z := cast_at (i := h*q) b sc (by have := Nat.mul_pos hh hp; omega) root
    exact edges hh big (mod_six prime big) (cast_holes blank sc b)
      (cast_null (by decide) two s₂ x) (cast_null (by decide) three s₃ y)
      (reduce_law b hp last sq) z
  rcases gone with a|b
  · exact pass (3^k) (Nat.one_lt_pow pos.ne' (by decide)) (Or.inr a) (Or.inl rfl)
  exact pass (2^k) (Nat.one_lt_pow pos.ne' (by decide)) (Or.inl rfl) (Or.inr b)

lemma increment (prime : q.Prime) (big : 5 ≤ q) (pos : 0 < k) (hh : 0 < h)
    (given : good q k σ h) (which : b = 2 ∨ b = 3) : good q k σ (b*h) := by
  intro T symm two three last small
  have hb : 0 < b := by omega
  have hp := prime.pos
  have size : 6*(b*h*q) = b*(6*(h*q)) := by ring
  rw [size] at symm ⊢
  have sy : reflect (6*(h*q)) σ (fun i => T (b*i)) := by
    intro i lo hi
    have e := symm _ (Nat.mul_pos hb lo) (Nat.mul_lt_mul_of_pos_left hi hb)
    rwa [← Nat.mul_sub] at e
  have s : early (h*(q-1)) (fun i => T (b*i)) := by
    intro i lo hi
    exact small _ (Nat.mul_pos hb lo) (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hi)
  have a : law 2 (3*(h*q)) (↑(2^k : ℕ)) (fun i => T (b*i)) := by
    refine restrict_law (h := 3) (q := h*q) hb ?_
    rwa [show b*3*(h*q)=3*(b*h*q) by ring]
  have d : law 3 (2*(h*q)) (↑(3^k : ℕ)) (fun i => T (b*i)) := by
    refine restrict_law (h := 2) (q := h*q) hb ?_
    rwa [show b*2*(h*q)=2*(b*h*q) by ring]
  have e : law q (6*h) (↑(q^k : ℕ)) (fun i => T (b*i)) := by
    refine restrict_law (h := 6) (q := h) hb ?_
    rwa [show b*6*h=6*(b*h) by ring]
  have z := given _ sy a d e s
  rw [← size] at symm ⊢
  apply extend prime big pos (Nat.mul_pos hb hh) symm two three last small
  · rw [Nat.mul_assoc]
    exact z (h*q) (by have := Nat.mul_pos hh hp; omega)
  rcases which with rfl|rfl
  · left
    rw [show 3*(2*h*q)=6*(h*q) by ring]
    exact z
  right
  rw [show 2*(3*h*q)=6*(h*q) by ring]
  exact z

theorem powers (prime : q.Prime) (big : 5 ≤ q) (pos : 0 < k) (hh : 0 < h)
    (given : good q k σ h) (u v : ℕ) : good q k σ (2^u*(3^v*h)) := by
  induction u with
  | zero =>
    rw [pow_zero, one_mul]
    induction v with
    | zero => rwa [pow_zero, one_mul]
    | succ v ih =>
      rw [pow_succ', Nat.mul_assoc]
      exact increment prime big pos (by positivity) ih (.inr rfl)
  | succ u ih =>
    rw [pow_succ', Nat.mul_assoc]
    exact increment prime big pos (by positivity) ih (.inl rfl)

theorem three_primes (prime : q.Prime) (big : 5 ≤ q) (pos : 0 < k) (u v : ℕ) :
    good q k σ (2^u*3^v) := by
  have one : good q k σ 1 := by
    intro T
    simp only [one_mul, mul_one]
    exact fun sy a b e s => base prime big pos
      (by exact_mod_cast Nat.one_lt_pow pos.ne' prime.one_lt) sy a b e s
  simpa only [mul_one] using powers prime big pos (by decide) one u v

end CotangentPath.Six
end
