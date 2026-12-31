import Mathlib

/-!
A six-coordinate class and its three-coordinate traces.
The finite checks use six-bit masks. No decision procedure enumerates sets of rows.
-/

namespace PairSix

abbrev X := Fin 6
abbrev Row := X → Bool

/-- Coordinate zero is the least significant bit. -/
def row (n : ℕ) (i : X) : Bool := n.testBit i.val

def masks : List ℕ := [0, 3, 12, 27, 30, 39, 45, 48, 54, 57]

def H : Set Row := {f | ∃ n ∈ masks, row n = f}

def zero : Row := fun _ => false
def ones : Row := fun _ => true

def augmented : Set Row :=
  {f | (f ∈ H ∧ f ≠ zero) ∨ f = ones ∨
    ∃ x, f = fun y => if y = x then !ones y else ones y}

def Seen (A : Set Row) (i j k : X) (a b c : Bool) : Prop :=
  ∃ h ∈ A, h i = a ∧ h j = b ∧ h k = c

def LocalVC (A : Set Row) : Prop :=
  ∀ i j k : X, i ≠ j → i ≠ k → j ≠ k → ∃ a b c, ¬ Seen A i j k a b c

private theorem row_zero : row 0 = zero := by
  funext i
  fin_cases i <;> rfl

theorem zero_mem : zero ∈ H := ⟨0, by decide, row_zero⟩

/-- The masks remain distinguishable after deleting any one coordinate. -/
private theorem puncture :
    ∀ n ∈ masks, ∀ m ∈ masks, ∀ i : X,
      (∀ j : X, j ≠ i → row n j = row m j) → n = m := by
  decide +kernel

theorem rigidity :
    ∀ f ∈ H, ∀ g ∈ H, ∀ i : X, (∀ j : X, j ≠ i → f j = g j) → f = g := by
  rintro _ ⟨n, hn, rfl⟩ _ ⟨m, hm, rfl⟩ i h
  exact congrArg row (puncture n hn m hm i h)

theorem card_H : H.ncard = 10 := by
  classical
  have he : H = (↑(masks.toFinset.image row) : Set Row) := by
    ext f
    simp [H]
  have hi : Set.InjOn row (↑masks.toFinset : Set ℕ) := by
    intro n hn m hm eq
    exact puncture n (List.mem_toFinset.mp hn) m (List.mem_toFinset.mp hm) 0
      (fun j _ => congrFun eq j)
  rw [he, Set.ncard_coe_finset, Finset.card_image_iff.mpr hi]
  decide +kernel

/- Coordinates form pairs {0,1}, {2,3}, {4,5}. On a triple with one
coordinate per pair, the missing word marks the majority parity in H
and is all zero in the augmented class. On a triple containing a pair,
both missing words mark the member opposite in parity to the outsider. -/
private def bit (keepZero : Bool) (i j k : X) : Bool :=
  if i.val / 2 = j.val / 2 then i.val % 2 != k.val % 2
  else if i.val / 2 = k.val / 2 then i.val % 2 != j.val % 2
  else if j.val / 2 = k.val / 2 then false
  else keepZero && (i.val % 2 == j.val % 2 || i.val % 2 == k.val % 2)

private abbrev Missing (keepZero : Bool) (i j k : X) (a b c : Bool) : Prop :=
  a = bit keepZero i j k ∧ b = bit keepZero j k i ∧ c = bit keepZero k i j

/-- Each of the eight tests on a triple searches only the ten listed masks. -/
private theorem traces :
    ∀ i j k : X, i ≠ j → i ≠ k → j ≠ k → ∀ a b c : Bool,
      (∃ n ∈ masks, row n i = a ∧ row n j = b ∧ row n k = c) ↔
        ¬ Missing true i j k a b c := by
  decide +kernel

private theorem trace_iff {i j k : X} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b c : Bool) : Seen H i j k a b c ↔ ¬ Missing true i j k a b c := by
  rw [← traces i j k hij hik hjk a b c]
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, h⟩
    exact ⟨n, hn, h⟩
  · rintro ⟨n, hn, h⟩
    exact ⟨row n, ⟨n, hn, rfl⟩, h⟩

theorem seven :
    ∀ i j k : X, i ≠ j → i ≠ k → j ≠ k →
      ∃ a b c, ∀ u v w, Seen H i j k u v w ↔ ¬ (u = a ∧ v = b ∧ w = c) := by
  intro i j k hij hik hjk
  exact ⟨bit true i j k, bit true j k i, bit true k i j, trace_iff hij hik hjk⟩

theorem H_vc : LocalVC H := by
  intro i j k hij hik hjk
  obtain ⟨a, b, c, h⟩ := seven i j k hij hik hjk
  exact ⟨a, b, c, fun hs => (h a b c).mp hs ⟨rfl, rfl, rfl⟩⟩

/-- It suffices to locate a missing word agreeing with the row at the
third coordinate. All four extensions of the opposite bit then occur. -/
private theorem third :
    ∀ n ∈ masks, ∀ i j : X, i ≠ j →
      ∃ k : X, i ≠ k ∧ j ≠ k ∧ row n k = bit true k i j := by
  decide +kernel

/-- In the slice opposite to f at k, every labeling of i and j occurs. -/
def Bad (f : Row) (i j k : X) : Prop :=
  ∀ a b, Seen H i j k a b (!f k)

private theorem bad_of_bit {i j k : X} (hij : i ≠ j) (hi : i ≠ k) (hj : j ≠ k)
    (f : Row) (hk : f k = bit true k i j) : Bad f i j k := by
  intro a b
  apply (trace_iff hij hi hj a b _).mpr
  rintro ⟨_, _, h⟩
  rw [← hk] at h
  cases he : f k <;> simp [he] at h

theorem all_slices :
    ∀ f ∈ H, ∀ i j : X, i ≠ j →
      ∃ k : X, i ≠ k ∧ j ≠ k ∧ ∀ a b, Seen H i j k a b (!f k) := by
  rintro _ ⟨n, hn, rfl⟩ i j hij
  obtain ⟨k, hik, hjk, hk⟩ := third n hn i j hij
  exact ⟨k, hik, hjk, bad_of_bit hij hik hjk (row n) hk⟩

/-- Compare just the third bits of the missing words, without searching
the four slices again. -/
private abbrev OnlyAt (n : ℕ) (i j k : X) : Prop :=
  ∀ z : X, i ≠ z → j ≠ z → row n z = bit true z i j → z = k

private theorem lone_mask :
    ∀ i j k : X, i ≠ j → i ≠ k → j ≠ k →
      ∀ n ∈ masks, OnlyAt n i j k → ∀ m ∈ masks, OnlyAt m i j k → n = m := by
  decide +kernel

/-- A pair and its unique bad third coordinate determine the row. -/
theorem lone {f g : Row} (hf : f ∈ H) (hg : g ∈ H) (i j k : X)
    (hij : i ≠ j) (hi : i ≠ k) (hj : j ≠ k)
    (h1 : ∀ z, i ≠ z → j ≠ z → Bad f i j z → z = k)
    (h2 : ∀ z, i ≠ z → j ≠ z → Bad g i j z → z = k) : f = g := by
  obtain ⟨n, hn, rfl⟩ := hf
  obtain ⟨m, hm, rfl⟩ := hg
  apply congrArg row
  exact lone_mask i j k hij hi hj n hn
    (fun z hiz hjz hz => h1 z hiz hjz (bad_of_bit hij hiz hjz (row n) hz)) m hm
    (fun z hiz hjz hz => h2 z hiz hjz (bad_of_bit hij hiz hjz (row m) hz))

theorem zero_slice :
    ∀ i j : X, i ≠ j →
      ∃ k : X, i ≠ k ∧ j ≠ k ∧ ∀ a b, Seen H i j k a b true :=
  all_slices zero zero_mem

theorem pair_full :
    ∀ i j : X, i ≠ j → ∀ a b : Bool, ∃ h ∈ H, h i = a ∧ h j = b := by
  intro i j hij a b
  obtain ⟨k, _, _, h⟩ := zero_slice i j hij
  obtain ⟨f, hf, hi, hj, _⟩ := h a b
  exact ⟨f, hf, hi, hj⟩

/-- A left inverse on the 64 masks gives surjectivity by counting. -/
private theorem rows : Function.Surjective (fun n : Fin 64 => row n.val) := by
  let pack : Row → ℕ := fun f =>
    (f 0).toNat + 2 * (f 1).toNat + 4 * (f 2).toNat +
    8 * (f 3).toNat + 16 * (f 4).toNat + 32 * (f 5).toNat
  have readback : ∀ n : Fin 64, pack (row n.val) = n.val := by
    unfold pack
    decide +kernel
  refine ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩).surjective
  · intro m n h
    exact Fin.ext ((readback m).symm.trans ((congrArg pack h).trans (readback n)))
  · simp [X]

private theorem outside :
    ∀ n : Fin 64, n.val ∈ masks ∨ ∃ i j k : X, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      Missing true i j k (row n.val i) (row n.val j) (row n.val k) := by
  decide +kernel

theorem maximal :
    ∀ f : Row, f ∉ H → ∃ i j k : X, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      ∀ a b c, Seen (insert f H) i j k a b c := by
  intro f hf
  obtain ⟨n, rfl⟩ := rows f
  rcases outside n with hn | ⟨i, j, k, hij, hik, hjk, hi, hj, hk⟩
  · exact (hf ⟨n.val, hn, rfl⟩).elim
  refine ⟨i, j, k, hij, hik, hjk, ?_⟩
  intro a b c
  by_cases hm : Missing true i j k a b c
  · exact ⟨row n.val, Set.mem_insert _ _, hi.trans hm.1.symm,
      hj.trans hm.2.1.symm, hk.trans hm.2.2.symm⟩
  obtain ⟨g, hg, h⟩ := (trace_iff hij hik hjk a b c).mpr hm
  exact ⟨g, Set.mem_insert_of_mem _ hg, h⟩

private def flip (x y : X) : Bool := if y = x then !ones y else ones y

private abbrev Avoids (i j k : X) (f : Row) : Prop :=
  ¬ Missing false i j k (f i) (f j) (f k)

private theorem omissions :
    ∀ i j k : X, i ≠ j → i ≠ k → j ≠ k →
      (∀ n ∈ masks, n ≠ 0 → Avoids i j k (row n)) ∧
      Avoids i j k ones ∧ ∀ x, Avoids i j k (flip x) := by
  decide +kernel

theorem augmented_vc : LocalVC augmented := by
  intro i j k hij hik hjk
  obtain ⟨hold, hones, hflip⟩ := omissions i j k hij hik hjk
  refine ⟨bit false i j k, bit false j k i, bit false k i j, ?_⟩
  rintro ⟨f, hf, hi, hj, hk⟩
  have ha : Avoids i j k f := by
    rcases hf with ⟨⟨n, hn, rfl⟩, hne⟩ | rfl | ⟨x, rfl⟩
    · exact hold n hn (fun he => hne (he ▸ row_zero))
    · exact hones
    · exact hflip x
  exact ha ⟨hi, hj, hk⟩

end PairSix
