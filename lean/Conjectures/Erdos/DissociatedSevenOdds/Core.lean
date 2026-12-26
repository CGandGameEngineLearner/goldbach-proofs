import Mathlib

namespace SevenOdd

open Finset

/-- A finite set is dissociated if its subset sums are all distinct. -/
def Independent {G : Type*} [AddCommMonoid G] (S : Finset G) : Prop :=
  ∀ A ⊆ S, ∀ B ⊆ S, A.sum id = B.sum id → A = B

/-- Every dissociated subset of `P` has at most `r` elements. -/
def Small (P : Finset ℤ) (r : ℕ) : Prop :=
  ∀ D ⊆ P, Independent D → D.card ≤ r

end SevenOdd

/-! Basic finite sets, balanced independence and signed target sets for the seven-point bound. -/

namespace SevenOdd

open Finset

abbrev ZS := Finset ℤ

def BF (S : ZS) : Prop :=
  ∀ A ⊆ S, ∀ B ⊆ S, A.card = B.card → A.sum id = B.sum id → A = B

def sums (k : ℕ) (S : ZS) : ZS :=
  (S.powersetCard k).image (fun Q => Q.sum id)

def minusTwice (k : ℕ) (S : ZS) : ZS :=
  (S.powersetCard k).biUnion fun Q => Q.image fun x => Q.sum id - 2*x

def W (S : ZS) := sums 2 S ∪ minusTwice 4 S
def T (S : ZS) := sums 3 S ∪ minusTwice 5 S
def V (S : ZS) := sums 4 S

def Common (k : ℕ) (K : ZS → ZS) (S L : ZS) : Prop :=
  ∀ P ⊆ S, P.card = k → BF P → L ⊆ K P

def Bad (S : ZS) (w h : ℤ) : Prop :=
  ∀ Q ⊆ S, Q.card = 4 → BF Q → w ∈ W Q ∨ Q.sum id = h

def Mixed (S : ZS) (t : ℤ) (H : ZS) : Prop :=
  ∀ P ⊆ S, P.card = 5 → BF P → t ∈ T P ∨ H ⊆ V P

def OneClass (S : ZS) (m : ℤ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, m ∣ x-y

def residue (S : ZS) (r m : ℤ) : Prop :=
  ∀ x ∈ S, m ∣ x-r

def affine (a m : ℤ) (S : ZS) := S.image (fun x => a+m*x)

structure Split (S : ZS) where
  a : ℤ
  m : ℤ
  U : ZS
  E : ZS
  p : ℤ
  pos : 0 < m
  eq : S = affine a m (U ∪ E)
  large : E.card ≤ U.card
  small : 0 < E.card
  left : residue U p 2
  right : residue E (p+1) 2

variable {S R : ZS} {x y a m p : ℤ} {k : ℕ}

theorem BF.mono (h : BF S) (hR : R ⊆ S) : BF R :=
  fun A hA B hB => h A (hA.trans hR) B (hB.trans hR)

theorem residue.mono (h : residue S p m) (hR : R ⊆ S) : residue R p m :=
  fun _ hx => h _ (hR hx)

theorem OneClass.mono (h : OneClass S m) (hR : R ⊆ S) : OneClass R m :=
  fun _ hx _ hy => h _ (hR hx) _ (hR hy)

theorem residue.oneClass (h : residue S p m) : OneClass S m := by
  intro u hu v hv
  simpa only [sub_sub_sub_cancel_right] using dvd_sub (h u hu) (h v hv)

@[simp] theorem mem_sums :
    y ∈ sums k S ↔ ∃ Q ⊆ S, Q.card = k ∧ Q.sum id = y := by
  simp only [sums, mem_image, mem_powersetCard, and_assoc]

@[simp] theorem mem_minusTwice :
    y ∈ minusTwice k S ↔
      ∃ Q ⊆ S, Q.card = k ∧ ∃ z ∈ Q, Q.sum id - 2*z = y := by
  simp only [minusTwice, mem_biUnion, mem_image, mem_powersetCard, and_assoc]

@[simp] theorem mem_W : y ∈ W S ↔ y ∈ sums 2 S ∨ y ∈ minusTwice 4 S :=
  mem_union

@[simp] theorem mem_T : y ∈ T S ↔ y ∈ sums 3 S ∨ y ∈ minusTwice 5 S :=
  mem_union

@[simp] theorem mem_V : y ∈ V S ↔ y ∈ sums 4 S := Iff.rfl

@[simp] theorem mem_affine :
    y ∈ affine a m S ↔ ∃ z ∈ S, a + m*z = y :=
  mem_image

theorem mem_affine_of_mem (a m : ℤ) (hx : x ∈ S) : a + m*x ∈ affine a m S :=
  mem_affine.mpr ⟨x, hx, rfl⟩

end SevenOdd
