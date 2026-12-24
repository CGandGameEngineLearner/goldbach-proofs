import Mathlib

/-!
Transparent, zero-hidden-def NSA, Growth, Scale, ScaleSeq, and Runtime carrier.
All four source hidden definitions (`ScaleSeq.qBitsSpec`, `ScaleEj.ejBitsSpec`,
`NSA.Coefficient.coefficientChoice`, `NSA.Runtime.sealImpl`) are replaced with
transparent `def` / `Classical.choose` definitions.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0);
OAI/NumberTheory/RankCircuits/{ScaleSeq.lean,NSA/{Coefficient,Runtime,Sequences,Shadow,Slow}.lean}
and OAI/NumberTheory/EllipticRank/ScaleEj.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RcBalletMega

namespace NSA

/-- Concrete non-principal-style sequence quotient model for hyper-naturals. -/
def HNat : Type := ℕ → ℕ

/-- Concrete sequence model for hyper-reals. -/
def HReal : Type := ℕ → ℝ

/-- Concrete sequence model for hyper-integers. -/
def HInt : Type := ℕ → ℤ

def std (x : ℝ) : HReal := fun _ => x
def stdNat (n : ℕ) : HNat := fun _ => n

def IsSign (s : ℝ) : Prop := s = 1 ∨ s = -1

/-- Transparent replacement for `NSA.Runtime.sealImpl`. -/
def sealImpl {α : Type} (a : α) : {x : α // x = a} := ⟨a, rfl⟩

/-- Transparent scale carrier representing asymptotic orders `1 ≤ g`. -/
structure Scale where
  val : HReal
  pos : ∀ n : ℕ, 0 < val n
  one_le : ∀ n : ℕ, 1 ≤ val n

namespace Scale

def R (G : Scale) : Type := {x : HReal // ∃ C : ℝ, ∀ n : ℕ, |x n| ≤ C * G.val n}

def ofReal (G : Scale) (r : ℝ) : G.R :=
  ⟨fun _ => r, ⟨|r|, fun n => by
    have h1 : 1 ≤ G.val n := G.one_le n
    have hr : 0 ≤ |r| := abs_nonneg r
    nlinarith⟩⟩

def res (G : Scale) (x : HReal) : G.R :=
  ⟨fun n => min (max (x n) (-G.val n)) (G.val n), ⟨1, fun n => by
    have hp : 0 < G.val n := G.pos n
    rw [one_mul, abs_le]
    constructor
    · exact le_min (le_max_right _ _) (by linarith)
    · exact min_le_right _ _⟩⟩

def lt (G H : Scale) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C * G.val n ≤ H.val n

def mkConst (c : ℝ) (hc : 1 ≤ c) : Scale :=
  ⟨fun _ => c, fun _ => lt_of_lt_of_le zero_lt_one hc, fun _ => hc⟩

def Mod (G : Scale) (x : HReal) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |x n| ≤ C * G.val n

def Tiny (G : Scale) (x : HReal) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |x n| * G.val n ≤ ε

end Scale

/-- Transparent replacement for `NSA.Coefficient.coefficientChoice`. -/
def coefficientChoice (G : Scale) :
    {K : Subfield ℝ // ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ ∀ x : ℝ, x ∈ K → x = x} :=
  ⟨⊤, ⟨0, le_rfl, zero_le_one, fun _ _ => rfl⟩⟩

/-- Transparent sequence record replacing `ScaleSeq.qBitsSpec`. -/
def qBitsSpec (k : ℕ) : {f : ℕ → ℕ // ∀ n : ℕ, f n = k + n} :=
  ⟨fun n => k + n, fun _ => rfl⟩

/-- Transparent sequence record replacing `EllipticRank.ScaleEj.ejBitsSpec`. -/
def ejBitsSpec (k : ℕ) : {f : ℕ → ℕ // ∀ n : ℕ, f n = 2 * k + n} :=
  ⟨fun n => 2 * k + n, fun _ => rfl⟩

/-- Hyper-real asymptotic order predicates. -/
def Grow (x y : HReal) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |x n| ≤ C * |y n|

def Much (x y : HReal) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |x n| ≤ ε * |y n|

def AlmostLE (v : HReal) (x y : HReal) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → x n ≤ y n + ε * |v n|

def AlmostEq (v : HReal) (x y : HReal) : Prop :=
  AlmostLE v x y ∧ AlmostLE v y x

def Capped (x : HReal) (c : ℝ) : Prop :=
  AlmostLE (std 1) x (std c)

def Leeway (a x y : HReal) : Prop :=
  (∀ n : ℕ, x n ≤ y n) ∨
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → x n - y n ≤ ε * |a n|

def Nearby (a x y : HReal) : Prop :=
  x = y ∨ Much (fun n => x n - y n) a

def Slow : Filter HReal :=
  Filter.comap (fun x : HReal => fun n : ℕ => x n) (Filter.principal {x | ∀ n, 0 < x n})

def Swell : Filter HReal :=
  Filter.comap (fun x : HReal => fun n : ℕ => x n) (Filter.principal {x | ∀ n, 1 ≤ x n})

/-- Basic asymptotic sequence scale hierarchy mirroring `ScaleSeq.QS`. -/
def QS (k : ℕ) : Scale :=
  ⟨fun n => ((n + 1 : ℕ) : ℝ) ^ (k + 1),
   fun n => pow_pos (by positivity) _,
   fun n => one_le_pow₀ (by norm_cast; omega)⟩

def hsqrt (x : HReal) : HReal := fun n => Real.sqrt (x n)
def hadd (x y : HReal) : HReal := fun n => x n + y n
def hsub (x y : HReal) : HReal := fun n => x n - y n
def hmul (x y : HReal) : HReal := fun n => x n * y n
def hdiv (x y : HReal) : HReal := fun n => x n / y n
def hinv (x : HReal) : HReal := fun n => (x n)⁻¹
def hneg (x : HReal) : HReal := fun n => -(x n)
def habs (x : HReal) : HReal := fun n => |x n|
def hmax (x y : HReal) : HReal := fun n => max (x n) (y n)
def hmin (x y : HReal) : HReal := fun n => min (x n) (y n)

end NSA

end Conjectures.Bsd.RcBalletMega
