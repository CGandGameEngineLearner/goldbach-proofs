import Mathlib

/-!
Pure zero-command Mahler interpolation, twin Newton triangularization,
and universal twist-defect compression definitions.
Adapted from OAI/NumberTheory/RankCircuits/Pas/Mahler/{Core,Matrix,Bounds,Twin,Newton,Compression}.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.RcSqVfMega.Pas

open Matrix fwdDiff

def IsMahler {A : Type*} [AddCommGroup A] (m : ℕ) (f : ℤ → A) : Prop :=
  (fwdDiff (1 : ℤ))^[m] f = 0

def mcoeff {A : Type*} [AddCommGroup A] (f : ℤ → A) (j : ℕ) : A :=
  (fwdDiff (1 : ℤ))^[j] f 0

def binM {ι : Type*} (m : ℕ) (z : ι → ℤ) : Matrix ι (Fin m) ℤ :=
  Matrix.of (fun i j => Ring.choose (z i) j.val)

def pasM (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  binM m (fun i => (i.val : ℤ))

def diffM (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of (fun i j => (-1 : ℤ) ^ (i.val - j.val) * (i.val.choose j.val : ℤ))

def interpM {ι : Type*} (m : ℕ) (z : ι → ℤ) : Matrix ι (Fin m) ℤ :=
  binM m z * diffM m

def shiftM (m : ℕ) (t : ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  interpM m (fun i => (i.val : ℤ) + t)

def cardPoly {m : ℕ} (j : Fin m) (x : ℤ) : ℤ :=
  ∑ i : Fin m, Ring.choose x i.val * diffM m i j

def icast {ι κ : Type*} (R : Type*) [Ring R] (P : Matrix ι κ ℤ) : Matrix ι κ R :=
  P.map Int.cast

def denom (r : ℕ) : ℤ :=
  (((Finset.Icc 1 r).lcm (id : ℕ → ℕ) : ℕ) : ℤ)

abbrev Twin (m : ℕ) := Bool × Fin m

def twinEquiv (m : ℕ) : Twin m ≃ Fin (2 * m) :=
  (finTwoEquiv.symm.prodCongr (Equiv.refl _)).trans finProdFinEquiv

def fstRow {m : ℕ} (i : Fin m) : Fin (2 * m) :=
  twinEquiv m (false, i)

def sndRow {m : ℕ} (i : Fin m) : Fin (2 * m) :=
  twinEquiv m (true, i)

def orient {m : ℕ} (r : Bool) : Equiv.Perm (Fin m) :=
  if r then Fin.revPerm else Equiv.refl _

def xorFlip (b : Bool) : Equiv.Perm Bool :=
  ⟨Bool.xor b, Bool.xor b, by intro x; cases b <;> cases x <;> rfl,
    by intro x; cases b <;> cases x <;> rfl⟩

def twinOrder {m : ℕ} (b : Bool) (rev : Bool → Bool) : Fin (2 * m) ≃ Twin m :=
  (twinEquiv m).symm.trans ((xorFlip b).prodShear (fun a => orient (rev (xorFlip b a))))

def twinNode {m : ℕ} (t : Bool → ℤ) (a : Twin m) : ℤ :=
  (a.2.val : ℤ) + t a.1

def graphM (m : ℕ) (x : ℤ) : Matrix (Twin m) (Fin m) ℤ :=
  interpM m (twinNode (fun b => if b then x else 0))

def twinJoin {m : ℕ} {α : Type*} (a b : Fin m → α) (i : Fin (2 * m)) : α :=
  let p := (twinEquiv m).symm i
  (if p.1 then b else a) p.2

structure NewtonData {ι κ : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder κ]
    [Fintype κ] (E : Matrix ι κ ℤ) (e : κ ≃ ι) (d : ℤ) where
  U : Matrix κ κ ℤ
  N : Matrix ι κ ℤ
  B : Matrix κ ι ℤ
  upper : ∀ i j, j < i → U i j = 0
  lower : ∀ i j, i < j → N (e i) j = 0
  factor : E * U = N
  right : N * B = d • 1
  left : B * N = d • 1

def twistDefect {R : Type*} [Ring R] (n : ℕ) (L M : ℤ → R) (t : ℤ) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal (fun i : Fin n => M ((i.val : ℤ) + t)) * icast R (shiftM n t) *
    Matrix.diagonal (fun i : Fin n => L (i.val : ℤ)) - icast R (shiftM n t)

namespace Compression

def low (m : ℕ) : Matrix (Fin (2 * m)) (Fin m) ℤ :=
  interpM m (fun i => (i.val : ℤ) - (m : ℤ))

def g (m : ℕ) (x : ℤ) : ℤ :=
  Ring.choose (x - (m : ℤ)) m

def high (m : ℕ) : Matrix (Fin (2 * m)) (Fin m) ℤ :=
  Matrix.of (fun i j => if i = fstRow j then g m (j.val : ℤ) else 0)

def defectCol {R : Type*} [Ring R] {m : ℕ} (L M : ℤ → R) (j : Fin m) (x : ℤ) : R :=
  (cardPoly j x : R) * (M x * L (j.val : ℤ) - 1)

def scatter (m : ℕ) (t : ℤ) : Matrix (Fin (2 * m)) (Fin m) ℤ :=
  Matrix.of (fun i k => g m ((i.val : ℤ) + t) * cardPoly (sndRow k) ((i.val : ℤ) + t))

end Compression

end Conjectures.Bsd.RcSqVfMega.Pas
