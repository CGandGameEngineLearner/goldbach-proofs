import Mathlib

namespace Pack47

def lane (x i : ℕ) := (x >>> (8*i)) % (2^8)
lemma land (x y i : ℕ) : lane (x &&& y) i = lane x i &&& lane y i := by
  simp only [lane,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]
lemma lxor (x y i : ℕ) : lane (x ^^^ y) i = lane x i ^^^ lane y i := by
  simp only [lane,Nat.shiftRight_xor_distrib,Nat.xor_mod_two_pow]
lemma lor (x y i : ℕ) : lane (x ||| y) i = lane x i ||| lane y i := by
  simp only [lane,Nat.shiftRight_or_distrib,Nat.or_mod_two_pow]
lemma lane_eq (x i : ℕ) : lane x i = x / 256^i % 256 := by
  unfold lane
  rw [Nat.shiftRight_eq_div_pow,pow_mul]; rfl

lemma noCarry (x y : ℕ) (h : ∀ i, lane x i + lane y i < 256) (i : ℕ) :
    (x + y) / 256^i = x / 256^i + y / 256^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,← Nat.div_div_eq_div_mul,ih,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
    specialize h i
    rw [lane_eq,lane_eq] at h
    omega

lemma ladd (x y : ℕ) (h : ∀ i, lane x i + lane y i < 256) (i : ℕ) :
    lane (x+y) i = lane x i + lane y i := by
  rw [lane_eq, noCarry x y h, Nat.add_mod, ← lane_eq, ← lane_eq, Nat.mod_eq_of_lt (h i)]

lemma lzero (i : ℕ) : lane 0 i = 0 := by simp [lane_eq]
lemma lmul (x a : ℕ) (h : ∀ i, lane x i * a < 256) (i : ℕ) :
    lane (x*a) i = lane x i*a := by
  induction a generalizing i with
  | zero => simp [lzero]
  | succ a ih =>
    have hu (j) : lane x j * a < 256 := by specialize h j; rw [Nat.mul_succ] at h;omega
    rw [Nat.mul_succ,Nat.mul_succ,ladd _ _ _ i,ih hu i]
    intro j
    rw [ih hu j, ← Nat.mul_succ]
    exact h j

def ones : ℕ → ℕ
| 0 => 1
| n+1 => ones n ||| (ones n <<< (8*2^n))


def code (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let x := code m n
    x ||| ((if m.testBit n then x ^^^ ones n else x) <<< (8*2^n))


end Pack47


namespace Pack47

def sm (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sm f n + f n

lemma sm_eq (f : ℕ → ℕ) (n : ℕ) : sm f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [sm]
  | succ n ih => rw [sm, ih, Finset.sum_range_succ]

def lin (b : ℕ → ℕ) (l j : ℕ) := b ((l+(j+1)) % 47) + b ((l+46-j) % 47)

def rhs (b t : ℕ → ℕ) (j : ℕ) :=
  ((t (j+1) + 3 * sm (fun i => b i * b ((i+(j+1)) % 47)) 47) / 2) % 2

private lemma linShift47 (h : ℕ) (u : ℕ → ℕ) :
    ∑ i ∈ Finset.range 47, u ((i+h) % 47) = ∑ i ∈ Finset.range 47, u i := by
  let f := fun i : ℕ => (i+h) % 47
  have hm : Set.MapsTo f (↑(Finset.range 47)) (↑(Finset.range 47)) :=
    fun i _ => Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hi : Set.InjOn f (↑(Finset.range 47)) := by
    intro x hx y hy hxy
    have hh : x + h ≡ y + h [MOD 47] := hxy
    exact (Nat.ModEq.add_right_cancel' h hh).eq_of_lt_of_lt
      (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)
  have hs := ((Finset.range 47).finite_toSet.injOn_iff_bijOn_of_mapsTo hm).mp hi
  exact Finset.sum_nbij f (fun _ hx => hm hx) hi hs.surjOn (fun _ _ => rfl)

lemma linear47 (w b x t : ℕ → ℕ)
    (hw : ∀ i < 47, w i = b i + 2*x i)
    (hc : ∀ d < 47, ∑ i ∈ Finset.range 47, w i * w ((i+d) % 47) = t d)
    (j : ℕ) (hj : j < 23) :
    (rhs b t j : ZMod 2) = ∑ l ∈ Finset.range 47, (x l : ZMod 2) * (lin b l j : ZMod 2) := by
  let I := Finset.range 47
  let p := fun i => (i+(j+1)) % 47
  have hs : ∑ l ∈ I, x l * lin b l j =
      ∑ l ∈ I, (x l * b (p l) + x (p l) * b l) := by
    unfold lin
    simp only [mul_add, Finset.sum_add_distrib]
    apply congrArg ((∑ l ∈ I, x l * b (p l)) + ·)
    refine (linShift47 (j+1) (fun l => x l * b ((l+46-j) % 47))).symm.trans ?_
    apply Finset.sum_congr rfl
    intro i hi
    have hh := Finset.mem_range.mp hi
    change x (p i) * b ((p i+46-j) % 47) = x (p i) * b i
    rw [show (p i+46-j) % 47 = i by unfold p; omega]
  let D := ∑ i ∈ I, (b i * b (p i) + x i * x (p i))
  have hm : t (j+1) + 3 * (∑ i ∈ I, b i * b (p i)) =
      2 * ((∑ i ∈ I, x i * lin b i j) + 2*D) := by
    have hcc : ∑ i ∈ I, w i * w (p i) = t (j+1) := hc _ (by omega)
    unfold D
    rw [← hcc, hs]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hw i (Finset.mem_range.mp hi), hw (p i) (Nat.mod_lt _ (by decide))]
    ring
  unfold rhs
  rw [sm_eq]
  change (((t (j+1) + 3 * (∑ i ∈ I, b i * b (p i))) / 2 % 2 : ℕ) : ZMod 2) = _
  rw [hm, Nat.mul_div_cancel_left _ (by decide : 0 < 2),ZMod.natCast_mod,
    Nat.cast_add,Nat.cast_mul,show ((↑(2:ℕ)) : ZMod 2) = 0 by decide,
    zero_mul,add_zero,Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ => Nat.cast_mul _ _

end Pack47

namespace Pack47

def par (m : ℕ) (f : ℕ → ℕ) := sm (fun i => if m.testBit i then f i else 0) 23 % 2

def coef (b free : ℕ → ℕ) (m l : ℕ) :=
  (sm (fun j => if m.testBit j then (if free j = l then 1 else 0) else 0) 17 +
   sm (fun j => if (m >>> 17).testBit j then lin b l j else 0) 23) % 2

def valid (b m free : ℕ → ℕ) :=
  ∀ i ∈ Finset.range 47, ∀ l ∈ Finset.range 47, b l ≠ 1 →
    coef b free (m i) l = if i = l then 1 else 0

lemma invert (w b x t m free : ℕ → ℕ)
    (hw : ∀ i < 47, w i = b i + 2*x i)
    (hc : ∀ d < 47, ∑ i ∈ Finset.range 47, w i * w ((i+d) % 47) = t d)
    (hx : ∀ i, x i ≤ 1) (hxb : ∀ i < 47, b i = 1 → x i = 0)
    (hf : ∀ j < 17, free j < 47) (hv : valid b m free) (i : ℕ) (hi : i < 47) :
    x i = (sm (fun j => if (m i).testBit j then x (free j) else 0) 17 % 2 +
      par (m i >>> 17) (rhs b t)) % 2 := by
  have hsum : (x i : ZMod 2) = ∑ l ∈ Finset.range 47, (x l : ZMod 2) * ↑(coef b free (m i) l) := by
    calc
      _ = ∑ l ∈ Finset.range 47, if i = l then (x l : ZMod 2) else 0 := by simp [hi]
      _ = _ := by
        refine Finset.sum_congr rfl ?_
        intro l hl
        by_cases h : b l = 1
        · simp [hxb l (Finset.mem_range.mp hl) h]
        · rw [hv _ (Finset.mem_range.mpr hi) _ hl h]
          by_cases e : i = l <;> simp [e]
  refine Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ 2).mp ?_)
    (by have := hx i;omega) (Nat.mod_lt _ (by decide))
  rw [hsum]
  simp only [coef,par,sm_eq,ZMod.natCast_mod,Nat.cast_add,Nat.cast_sum,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum]
  refine congrArg₂ (fun r s : ZMod 2 => r + s) ?_ ?_
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    have hfj := hf j (Finset.mem_range.mp hj)
    by_cases h : (m i).testBit j = true <;> simp [h,hfj]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : (m i >>> 17).testBit j = true
    · simp only [h, ↓reduceIte]
      exact (linear47 w b x t hw hc j (Finset.mem_range.mp hj)).symm
    · simp [h]

end Pack47

namespace Pack47

def widen (x : ℕ) : ℕ :=
  let y := x ||| (x >>> 1)
  let z := y ||| (y >>> 2)
  z ||| (z >>> 4)

def diff (v k : ℕ → ℕ) (d t : ℕ) : ℕ :=
   sm (fun i => (v i &&& v ((i+d) % 47)) * (k i*k ((i+d) % 47))) 47 ^^^ (ones 17 * t)

def test (b m : ℕ → ℕ) (rhs t : ℕ → ℕ) (ds : List ℕ) : Bool :=
  let v := fun i => if b i = 1 then ones 17 else
     code (m i) 17 ^^^ (if par (m i >>> 17) rhs = 1 then ones 17 else 0)
  let k := fun i => if b i = 1 then 1 else 2
  let z := ds.foldr (fun d a => diff v k d (t d) ||| a) 0
  widen z &&& ones 17 == ones 17

def mark (B : Finset ℕ) (i : ℕ) : ℕ := if i ∈ B then 1 else 0
def val (H : Finset ℕ) (i : ℕ) : ℕ := if i = 0 then 7 else if i ∈ H then 0 else 1
def target (H : Finset ℕ) (d : ℕ) := sm (fun i => val H i * val H ((i+d) % 47)) 47
def pass (B : Finset ℕ) (m : ℕ → ℕ) (H : Finset ℕ) (ds : List ℕ) : Bool :=
  ds.all (· < 47) && test (mark B) m (rhs (mark B) (target H)) (target H) ds
def item (B : Finset ℕ) (m : ℕ → ℕ) (z : Finset ℕ × List ℕ) := pass B m z.1 z.2

abbrev Row := Finset ℕ × Finset ℕ × List ℕ
def checkRow (B : Finset ℕ) (m : ℕ → ℕ) (r : Row) : Bool :=
  pass B m r.1 r.2.2 &&
  (List.range 47).all (fun d => target r.1 d == target r.2.1 d)
def cover (hs : List (Finset ℕ)) (R : List Row) : Bool :=
  hs.all fun h => R.any fun r => h == r.1 || h == r.2.1


end Pack47



def holeRows161 (B : Finset ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  if B = {0,1,2,3,8,17,37} then [(1,3,22,26),(1,3,25,29),(1,5,24,26),(1,5,27,29),(1,20,22,44),(1,20,24,46),(1,23,25,44),(1,23,27,46),(2,4,23,27),(2,4,26,30),(2,6,25,27),(2,6,28,30),(2,21,23,45),(2,24,26,45),(3,5,24,28),(3,5,27,31),(3,7,26,28),(3,7,29,31),(3,22,24,46),(3,25,27,46),(4,6,25,29),(4,6,28,32),(4,8,27,29),(4,8,30,32),(5,7,26,30),(5,7,29,33),(5,9,28,30),(5,9,31,33),(6,8,27,31),(6,8,30,34),(6,10,29,31),(6,10,32,34),(7,9,28,32),(7,9,31,35),(7,11,30,32),(7,11,33,35),(8,10,29,33),(8,10,32,36),(8,12,31,33),(8,12,34,36),(9,11,30,34),(9,11,33,37),(9,13,32,34),(9,13,35,37),(10,12,31,35),(10,12,34,38),(10,14,33,35),(10,14,36,38),(11,13,32,36),(11,13,35,39),(11,15,34,36),(11,15,37,39),(12,14,33,37),(12,14,36,40),(12,16,35,37),(12,16,38,40),(13,15,34,38),(13,15,37,41),(13,17,36,38),(13,17,39,41),(14,16,35,39),(14,16,38,42),(14,18,37,39),(14,18,40,42),(15,17,36,40),(15,17,39,43),(15,19,38,40),(15,19,41,43),(16,18,37,41),(16,18,40,44),(16,20,39,41),(16,20,42,44),(17,19,38,42),(17,19,41,45),(17,21,40,42),(17,21,43,45),(18,20,39,43),(18,20,42,46),(18,22,41,43),(18,22,44,46),(19,21,40,44),(19,23,42,44),(20,22,41,45),(20,24,43,45),(21,23,42,46),(21,25,44,46)] else
  if B = {0,1,2,4,27,36,41} then [(1,2,18,20),(1,2,30,32),(1,3,19,20),(1,3,31,32),(1,17,18,46),(1,29,30,46),(2,3,19,21),(2,3,31,33),(2,4,20,21),(2,4,32,33),(3,4,20,22),(3,4,32,34),(3,5,21,22),(3,5,33,34),(4,5,21,23),(4,5,33,35),(4,6,22,23),(4,6,34,35),(5,6,22,24),(5,6,34,36),(5,7,23,24),(5,7,35,36),(6,7,23,25),(6,7,35,37),(6,8,24,25),(6,8,36,37),(7,8,24,26),(7,8,36,38),(7,9,25,26),(7,9,37,38),(8,9,25,27),(8,9,37,39),(8,10,26,27),(8,10,38,39),(9,10,26,28),(9,10,38,40),(9,11,27,28),(9,11,39,40),(10,11,27,29),(10,11,39,41),(10,12,28,29),(10,12,40,41),(11,12,28,30),(11,12,40,42),(11,13,29,30),(11,13,41,42),(12,13,29,31),(12,13,41,43),(12,14,30,31),(12,14,42,43),(13,14,30,32),(13,14,42,44),(13,15,31,32),(13,15,43,44),(14,15,31,33),(14,15,43,45),(14,16,32,33),(14,16,44,45),(15,16,32,34),(15,16,44,46),(15,17,33,34),(15,17,45,46),(16,17,33,35),(16,18,34,35),(17,18,34,36),(17,19,35,36),(18,19,35,37),(18,20,36,37),(19,20,36,38),(19,21,37,38),(20,21,37,39),(20,22,38,39),(21,22,38,40),(21,23,39,40),(22,23,39,41),(22,24,40,41),(23,24,40,42),(23,25,41,42),(24,25,41,43),(24,26,42,43),(25,26,42,44),(25,27,43,44),(26,27,43,45),(26,28,44,45),(27,28,44,46),(27,29,45,46)] else
  if B = {0,1,2,6,9,19,33} then [(1,2,13,27),(1,2,23,37),(1,12,13,34),(1,15,26,27),(1,15,36,37),(1,22,23,34),(2,3,14,28),(2,3,24,38),(2,13,14,35),(2,16,27,28),(2,16,37,38),(2,23,24,35),(3,4,15,29),(3,4,25,39),(3,14,15,36),(3,17,28,29),(3,17,38,39),(3,24,25,36),(4,5,16,30),(4,5,26,40),(4,15,16,37),(4,18,29,30),(4,18,39,40),(4,25,26,37),(5,6,17,31),(5,6,27,41),(5,16,17,38),(5,19,30,31),(5,19,40,41),(5,26,27,38),(6,7,18,32),(6,7,28,42),(6,17,18,39),(6,20,31,32),(6,20,41,42),(6,27,28,39),(7,8,19,33),(7,8,29,43),(7,18,19,40),(7,21,32,33),(7,21,42,43),(7,28,29,40),(8,9,20,34),(8,9,30,44),(8,19,20,41),(8,22,33,34),(8,22,43,44),(8,29,30,41),(9,10,21,35),(9,10,31,45),(9,20,21,42),(9,23,34,35),(9,23,44,45),(9,30,31,42),(10,11,22,36),(10,11,32,46),(10,21,22,43),(10,24,35,36),(10,24,45,46),(10,31,32,43),(11,12,23,37),(11,22,23,44),(11,25,36,37),(11,32,33,44),(12,13,24,38),(12,23,24,45),(12,26,37,38),(12,33,34,45),(13,14,25,39),(13,24,25,46),(13,27,38,39),(13,34,35,46),(14,15,26,40),(14,28,39,40),(15,16,27,41),(15,29,40,41),(16,17,28,42),(16,30,41,42),(17,18,29,43),(17,31,42,43),(18,19,30,44),(18,32,43,44),(19,20,31,45),(19,33,44,45),(20,21,32,46),(20,34,45,46)] else
  if B = {0,1,2,6,9,21,31} then [(1,2,15,26),(1,2,24,35),(1,12,25,26),(1,12,34,35),(1,14,15,37),(1,23,24,37),(2,3,16,27),(2,3,25,36),(2,13,26,27),(2,13,35,36),(2,15,16,38),(2,24,25,38),(3,4,17,28),(3,4,26,37),(3,14,27,28),(3,14,36,37),(3,16,17,39),(3,25,26,39),(4,5,18,29),(4,5,27,38),(4,15,28,29),(4,15,37,38),(4,17,18,40),(4,26,27,40),(5,6,19,30),(5,6,28,39),(5,16,29,30),(5,16,38,39),(5,18,19,41),(5,27,28,41),(6,7,20,31),(6,7,29,40),(6,17,30,31),(6,17,39,40),(6,19,20,42),(6,28,29,42),(7,8,21,32),(7,8,30,41),(7,18,31,32),(7,18,40,41),(7,20,21,43),(7,29,30,43),(8,9,22,33),(8,9,31,42),(8,19,32,33),(8,19,41,42),(8,21,22,44),(8,30,31,44),(9,10,23,34),(9,10,32,43),(9,20,33,34),(9,20,42,43),(9,22,23,45),(9,31,32,45),(10,11,24,35),(10,11,33,44),(10,21,34,35),(10,21,43,44),(10,23,24,46),(10,32,33,46),(11,12,25,36),(11,12,34,45),(11,22,35,36),(11,22,44,45),(12,13,26,37),(12,13,35,46),(12,23,36,37),(12,23,45,46),(13,14,27,38),(13,24,37,38),(14,15,28,39),(14,25,38,39),(15,16,29,40),(15,26,39,40),(16,17,30,41),(16,27,40,41),(17,18,31,42),(17,28,41,42),(18,19,32,43),(18,29,42,43),(19,20,33,44),(19,30,43,44),(20,21,34,45),(20,31,44,45),(21,22,35,46),(21,32,45,46)] else
  if B = {0,1,2,6,13,20,23} then [(1,2,10,17),(1,2,33,40),(1,8,16,17),(1,8,39,40),(1,9,10,41),(1,32,33,41),(2,3,11,18),(2,3,34,41),(2,9,17,18),(2,9,40,41),(2,10,11,42),(2,33,34,42),(3,4,12,19),(3,4,35,42),(3,10,18,19),(3,10,41,42),(3,11,12,43),(3,34,35,43),(4,5,13,20),(4,5,36,43),(4,11,19,20),(4,11,42,43),(4,12,13,44),(4,35,36,44),(5,6,14,21),(5,6,37,44),(5,12,20,21),(5,12,43,44),(5,13,14,45),(5,36,37,45),(6,7,15,22),(6,7,38,45),(6,13,21,22),(6,13,44,45),(6,14,15,46),(6,37,38,46),(7,8,16,23),(7,8,39,46),(7,14,22,23),(7,14,45,46),(8,9,17,24),(8,15,23,24),(9,10,18,25),(9,16,24,25),(10,11,19,26),(10,17,25,26),(11,12,20,27),(11,18,26,27),(12,13,21,28),(12,19,27,28),(13,14,22,29),(13,20,28,29),(14,15,23,30),(14,21,29,30),(15,16,24,31),(15,22,30,31),(16,17,25,32),(16,23,31,32),(17,18,26,33),(17,24,32,33),(18,19,27,34),(18,25,33,34),(19,20,28,35),(19,26,34,35),(20,21,29,36),(20,27,35,36),(21,22,30,37),(21,28,36,37),(22,23,31,38),(22,29,37,38),(23,24,32,39),(23,30,38,39),(24,25,33,40),(24,31,39,40),(25,26,34,41),(25,32,40,41),(26,27,35,42),(26,33,41,42),(27,28,36,43),(27,34,42,43),(28,29,37,44),(28,35,43,44),(29,30,38,45),(29,36,44,45),(30,31,39,46),(30,37,45,46)] else
  []

def holeList (B : Finset ℕ) :=
  (holeRows161 B).map fun t => ({t.1,t.2.1,t.2.2.1,t.2.2.2} : Finset ℕ)

