import Conjectures.TriangleLogSaving.Gc06.Ridge

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace TileC

open scoped Topology

open GreenTao

def window (l : ℕ) := Icc (-(l:ℤ)) (l:ℤ)
abbrev Gate (l : ℕ) := Bool ⊕ Bool × ↥(window l)
def dim (l : ℕ) := Fintype.card (Gate l)
def index (l : ℕ) : Gate l ≃ Fin (dim l) := Fintype.equivFin (Gate l)

theorem dim_eq (l : ℕ) : dim l = 4*l+4 := by
  rw [dim, ← Nat.card_eq_fintype_card]
  unfold Gate
  rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_bool, Fintype.card_coe,window,Int.card_Icc]
  omega

variable {l : ℕ}

def dx : Gate l → ℤ
  | .inl _ => 1
  | .inr (false,i) => -i.val
  | .inr (true,_) => l+1

def dz : Gate l → ℤ
  | .inl false => -1
  | .inl true => 1
  | .inr (false,_) => l+1
  | .inr (true,i) => -i.val

def dd : Gate l → ℤ
  | .inl _ => 0
  | .inr _ => 1

def row (j i : Gate l) := match j with
  | .inl false => dx i + dz i
  | .inl true => dx i - dz i
  | .inr (false,t) => dx i + t.val*dd i
  | .inr (true,t) => dz i + t.val*dd i

private theorem rowinfo (j i : Gate l) :
    (row j i = 0 ↔ j=i) ∧ (row j i).natAbs ≤ dim l := by
  rcases j with (a|⟨a,⟨j,hj⟩⟩) <;> rcases i with (b|⟨b,⟨i,hi⟩⟩) <;>
    cases a <;> cases b <;>
    simp [dim_eq,row,dx,dz,dd,Gate,Subtype.mk.injEq] <;>
    (have := mem_Icc.mp hi) <;> (try have := mem_Icc.mp hj) <;> omega

def apShape (l : ℕ) : Ridge (dim l) where
  c j i := row ((index l).symm j) ((index l).symm i)
  diag _ := (rowinfo _ _).1.mpr rfl
  nz _ _ h := fun hh => h ((index l).symm.injective ((rowinfo _ _).1.mp hh))
  cap _ _ := (rowinfo _ _).2

variable {N : ℕ}

def coord (f : Gate l → ℤ) (y : Fin (dim l) → ZMod N) :=
  ∑ i, (f ((index l).symm i) : ZMod N) * y i

def spec (j : Gate l) (x z d : ZMod N) : ZMod N := match j with
  | .inl false => x + z
  | .inl true => x - z
  | .inr (false,t) => x + t.val*d
  | .inr (true,t) => z + t.val*d

theorem readout (j : Gate l) (y : Fin (dim l) → ZMod N) :
    lin (apShape l) (index l j) y = spec j (coord dx y) (coord dz y) (coord dd y) := by
  rcases j with (a|⟨a,i⟩) <;> cases a <;>
    simp [lin, apShape, row, spec, coord, add_mul, sub_mul, mul_assoc, sum_add_distrib,
      sum_sub_distrib, mul_sum]

end TileC
