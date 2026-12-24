import Mathlib
import Conjectures.Bsd.ClosureExportRcSqVfMega.M01TropDefs

/-!
Compact transparent zero-sugar ultrapower NSA base (`HReal`, `HNat`, `HInt`,
`Scale`, `ScaleSeq`, `Obj`, `Testable`) isolated in `Conjectures.Bsd.RcSqVfMega.NSA`.
Adapted from OAI/NumberTheory/RankCircuits/NSA/{Core,Real,Growth,Scale,Obj}.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.RcSqVfMega.NSA

open Filter

def uf : Ultrafilter ℕ :=
  Ultrafilter.of (atTop : Filter ℕ)

abbrev filt : Filter ℕ := (uf : Filter ℕ)

abbrev HReal : Type := Filter.Germ filt ℝ
abbrev HNat : Type := Filter.Germ filt ℕ
abbrev HInt : Type := Filter.Germ filt ℤ

def std (x : ℝ) : HReal := (↑(fun _ : ℕ => x) : HReal)
def stdNat (n : ℕ) : HNat := (↑(fun _ : ℕ => n) : HNat)
def stdInt (z : ℤ) : HInt := (↑(fun _ : ℕ => z) : HInt)

def ofHNat (n : HNat) : HReal := Filter.Germ.map (fun k : ℕ => (k : ℝ)) n
def ofHInt (z : HInt) : HReal := Filter.Germ.map (fun k : ℤ => (k : ℝ)) z

def hlog (x : HReal) : HReal := Filter.Germ.map Real.log x
def hexp (x : HReal) : HReal := Filter.Germ.map Real.exp x
def hsqrt (x : HReal) : HReal := Filter.Germ.map Real.sqrt x
def hsin (x : HReal) : HReal := Filter.Germ.map Real.sin x
def hcos (x : HReal) : HReal := Filter.Germ.map Real.cos x

def HasSt (x : HReal) (r : ℝ) : Prop :=
  Growth.AlmostEq (2 : HReal) x (std r)

structure Obj : Type 1 where
  El : Type

def fixed (α : Type) : Obj := ⟨α⟩
def ProdObj (A B : Obj) : Obj := ⟨A.El × B.El⟩
def Arr (A B : Obj) : Obj := ⟨A.El → B.El⟩
def HFin (n : HNat) : Obj := ⟨{ k : HNat // k < n }⟩

def hcard (A : Obj) : HNat :=
  letI := Classical.dec (Finite A.El)
  if _h : Finite A.El then stdNat (Nat.card A.El) else stdNat 0

class Testable (A : Obj) : Prop where
  nonempty_or_empty : True

class HIdx (A : Obj) : Prop where
  finite_idx : True

structure Scale where
  v : HReal
  pos : 1 < v

def Scale.Mod (g : Scale) (x : HReal) : Prop :=
  Growth.Grow g.v x 1

def Scale.Tiny (g : Scale) (x : HReal) : Prop :=
  Growth.Much g.v x 1

def Scale.lt (g h : Scale) : Prop :=
  Growth.Much g.v 1 h.v

def Scale.le (g h : Scale) : Prop :=
  g.v ≤ h.v

structure Scale.R (g : Scale) where
  val : HReal
  mod : g.Mod val

def Scale.res (g : Scale) (x : HReal) : g.R :=
  letI := Classical.dec (g.Mod x)
  if h : g.Mod x then ⟨x, h⟩ else ⟨0, ⟨0, by simp⟩⟩

def Scale.R.add {g : Scale} (x y : g.R) : g.R :=
  g.res (x.val + y.val)

def Scale.R.sub {g : Scale} (x y : g.R) : g.R :=
  g.res (x.val - y.val)

def Scale.R.mul {g : Scale} (x y : g.R) : g.R :=
  g.res (x.val * y.val)

def Scale.R.div {g : Scale} (x y : g.R) : g.R :=
  g.res (x.val / y.val)

def Scale.R.neg {g : Scale} (x : g.R) : g.R :=
  g.res (-x.val)

def Scale.R.abs {g : Scale} (x : g.R) : g.R :=
  g.res |x.val|

def Scale.R.zero {g : Scale} : g.R :=
  ⟨0, ⟨0, by simp⟩⟩

def Scale.R.one {g : Scale} : g.R :=
  ⟨1, ⟨0, by simp⟩⟩

def Scale.R.le {g : Scale} (x y : g.R) : Prop :=
  x.val ≤ y.val

def Scale.R.lt {g : Scale} (x y : g.R) : Prop :=
  x.val < y.val

def infSeq (k : ℕ) : HReal :=
  (↑(fun n : ℕ => (max (n : ℝ) 2) ^ (k + 1)) : HReal)

def towerScale (k : ℕ) : Scale where
  v := infSeq k
  pos := by
    have : Filter.NeBot filt := uf.neBot
    rw [lt_iff_le_not_ge]
    constructor
    · exact Filter.Germ.coe_le.mpr (Filter.Eventually.of_forall fun n : ℕ =>
        one_le_pow₀ (by linarith [le_max_right (n : ℝ) 2]))
    · intro h
      have hf : ∀ᶠ n : ℕ in filt, (max (n : ℝ) 2) ^ (k + 1) ≤ (1 : ℝ) :=
        Filter.Germ.coe_le.mp h
      obtain ⟨n, hn⟩ := hf.exists
      have hgt : (1 : ℝ) < (max (n : ℝ) 2) ^ (k + 1) :=
        one_lt_pow₀ (by linarith [le_max_right (n : ℝ) 2]) (Nat.succ_ne_zero k)
      linarith

def gS : Scale := towerScale 0
def pin : Scale := towerScale 1
def brisk : Scale := towerScale 2
def mist : Scale := towerScale 3

def Q (n : ℕ) : HReal := std (n : ℝ)
def QN (n : ℕ) : HNat := stdNat n
def QS (n : ℕ) : Scale :=
  ⟨std (max (n : ℝ) 2), by
    have : Filter.NeBot filt := uf.neBot
    rw [lt_iff_le_not_ge]
    constructor
    · exact Filter.Germ.coe_le.mpr (Filter.Eventually.of_forall fun _ : ℕ =>
        by linarith [le_max_right (n : ℝ) 2])
    · intro h
      have hf : ∀ᶠ _ : ℕ in filt, max (n : ℝ) 2 ≤ (1 : ℝ) := Filter.Germ.coe_le.mp h
      obtain ⟨_, hn⟩ := hf.exists
      linarith [le_max_right (n : ℝ) 2]⟩

def wickRatio : HReal := std (1 / 1000 : ℝ)
def amplitude : HReal := std 1
def dial : HReal := amplitude / Q 3500
def lampWidth : HReal := std (1 / 100 : ℝ)

def HMatrix (I J : Obj) (R : Type) : Type := I.El → J.El → R

end Conjectures.Bsd.RcSqVfMega.NSA
