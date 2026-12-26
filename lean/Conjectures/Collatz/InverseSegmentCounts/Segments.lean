import Conjectures.Collatz.InverseSegmentCounts.Units

namespace ISEG
open Finset Branch26
open scoped Classical

def size (m : ℕ → ℕ) (d : ℕ) := ∑ i ∈ range d, m i

def count (m : ℕ → ℕ) (j x : ℕ) := W (m j) (X (size m j) x)

noncomputable def family (m h : ℕ → ℕ) (d y : ℕ) := (IEB.fibre (size h d) (size m d) y).filter
  (fun x => ∀ j < d, count m j x = h j)

def layer (i k n y : ℕ) := if i = 0 then IEB.fibre k n y else units k n y

def scale (i k : ℕ) := if i = 0 then factor k else 3^k

variable {m h : ℕ → ℕ} {d y x i k n z : ℕ}

@[simp] theorem size_zero (m : ℕ → ℕ) : size m 0 = 0 := by simp [size]

theorem size_step (m : ℕ → ℕ) (d : ℕ) : size m (d+1) = size m d + m d := sum_range_succ _ _

theorem compose (a b x : ℕ) :
    X (a+b) x = X b (X a x) ∧ W (a+b) x = W a x + W b (X a x) :=
  FourthLift.block a b x

theorem weight (ha : ∀ j < d, count m j x = h j) :
    W (size m d) x = size h d := by
  induction d with
  | zero => rw [size_zero,size_zero,wz]
  | succ d ih =>
    rw [size_step,size_step,(compose _ _ _).2,ih (fun j hj => ha _ (by omega))]
    exact congrArg _ (ha d (by omega))

theorem mem_family : x ∈ family m h d y ↔
    0 < x ∧ X (size m d) x = y ∧ ∀ j < d, count m j x = h j := by
  rw [family,mem_filter,IEB.in_fibre]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1,weight h.2.2⟩,h.2.2⟩⟩

theorem mem_layer : z ∈ layer i k n y ↔
    0 < z ∧ X n z = y ∧ W n z = k ∧ (0 < i → z % 3 ≠ 0) := by
  unfold layer
  split
  next he => simp [IEB.in_fibre,he]
  next he =>
    rw [mem_units]
    have hi : 0 < i := by omega
    simp only [hi,true_implies]
    tauto

theorem scale_step (i k : ℕ) : factor (i+k) = factor i * scale i k := by
  by_cases hi : i = 0
  · simp [hi,scale,factor]
  have hik : i+k ≠ 0 := by omega
  simp only [scale,factor,ite_eq_right hi,ite_eq_right hik]
  rw [show i+k-1 = i-1+k by omega,pow_add,mul_assoc]

theorem family_zero (m h : ℕ → ℕ) (hy : 0 < y) : family m h 0 y = {y} := by
  ext x
  simp only [mem_family,mem_singleton,size_zero,xz]
  constructor
  · exact fun hh => hh.2.1
  · rintro rfl
    exact ⟨hy,rfl,by simp⟩

private theorem layer_of (hx : x ∈ family m h (d+1) y) :
    X (size m d) x ∈ layer (size h d) (h d) (m d) y := by
  obtain ⟨hx,hxy,ha⟩ := mem_family.mp hx
  rw [size_step,(compose _ _ _).1] at hxy
  refine mem_layer.mpr ⟨FourthLift.pos hx,hxy,ha d (by omega),?_⟩
  intro hi
  apply oddUnit
  rw [weight (h:=h) (fun j hj => ha j (by omega))]
  exact hi

private theorem slice_eq (hz : z ∈ layer (size h d) (h d) (m d) y) :
    (family m h (d+1) y).filter (fun x => X (size m d) x = z) = family m h d z := by
  ext x
  rw [mem_filter,mem_family,mem_family]
  obtain ⟨_,he,hw,_⟩ := mem_layer.mp hz
  constructor
  · rintro ⟨⟨hx,_,ha⟩,hxz⟩
    exact ⟨hx,hxz,fun j hj => ha j (by omega)⟩
  · rintro ⟨hx,hxz,ha⟩
    refine ⟨⟨hx,?_,?_⟩,hxz⟩
    · rw [size_step,(compose _ _ _).1,hxz,he]
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl
      · exact ha j hj
      · rw [count,hxz,hw]

theorem recursion (m h : ℕ → ℕ) (d y : ℕ) :
    (family m h (d+1) y).card =
      ∑ z ∈ layer (size h d) (h d) (m d) y, (family m h d z).card := by
  rw [card_eq_sum_card_fiberwise (f:=X (size m d)) (t:=layer (size h d) (h d) (m d) y)
    (fun _ hx => layer_of hx)]
  exact sum_congr rfl fun _ hz => congrArg card (slice_eq hz)

end ISEG
