import Conjectures.Goldbach.F8Direct.FixedPointIntervals

namespace F8Direct.FixedPoint

inductive Op where
  | rational (a b : Int)
  | neg (i : Nat)
  | add (i j : Nat)
  | mul (i j : Nat)
deriving DecidableEq

structure Step where
  op : Op
  bound : Bounds
deriving DecidableEq

def zeroBound : Bounds := ⟨0,0⟩

def checkStep (D : Int) (bs : List Bounds) (s : Step) : Bool :=
  match s.op with
  | .rational a b => decide (0 < b ∧ s.bound.lo*b ≤ D*a ∧ D*a ≤ s.bound.hi*b)
  | .neg i => decide (i < bs.length ∧ s.bound.lo ≤ -(bs.getD i zeroBound).hi ∧
      -(bs.getD i zeroBound).lo ≤ s.bound.hi)
  | .add i j => decide (i < bs.length ∧ j < bs.length ∧
      AddCheck (bs.getD i zeroBound) (bs.getD j zeroBound) s.bound)
  | .mul i j => decide (i < bs.length ∧ j < bs.length ∧
      MulCheck D (bs.getD i zeroBound) (bs.getD j zeroBound) s.bound)

def checkProgram (D : Int) (bs : List Bounds) : List Step → Bool
  | [] => true
  | s::ss => checkStep D bs s && checkProgram D (s.bound::bs) ss

def programBounds (bs : List Bounds) : List Step → List Bounds
  | [] => bs
  | s::ss => programBounds (s.bound::bs) ss

noncomputable def evalStep (xs : List ℝ) (s : Step) : ℝ :=
  match s.op with
  | .rational a b => (a:ℝ)/(b:ℝ)
  | .neg i => -(xs.getD i 0)
  | .add i j => xs.getD i 0 + xs.getD j 0
  | .mul i j => xs.getD i 0 * xs.getD j 0

noncomputable def evalProgram (xs : List ℝ) : List Step → List ℝ
  | [] => xs
  | s::ss => evalProgram (evalStep xs s::xs) ss

def Encloses (D : Int) (bs : List Bounds) (xs : List ℝ) : Prop :=
  bs.length = xs.length ∧ ∀ i, Contains D (bs.getD i zeroBound) (xs.getD i 0)

theorem encloses_nil (D : Int) : Encloses D [] [] := by
  constructor
  · rfl
  · intro i
    simp [Contains,zeroBound]

theorem encloses_cons {D : Int} {bs : List Bounds} {xs : List ℝ}
    {b : Bounds} {x : ℝ} (h : Encloses D bs xs) (hx : Contains D b x) :
    Encloses D (b::bs) (x::xs) := by
  constructor
  · simpa using h.1
  · intro i
    cases i with
    | zero => simpa using hx
    | succ i => simpa using h.2 i

theorem step_sound {D : Int} (hD : 0 < D) {bs : List Bounds} {xs : List ℝ}
    (h : Encloses D bs xs) (s : Step) (hc : checkStep D bs s = true) :
    Contains D s.bound (evalStep xs s) := by
  rcases s with ⟨op,b⟩
  cases op with
  | rational a den =>
    simp only [checkStep,decide_eq_true_eq] at hc
    exact rational_sound hc.1 hc.2.1 hc.2.2
  | neg i =>
    simp only [checkStep,decide_eq_true_eq] at hc
    exact widen_sound (neg_sound (h.2 i)) hc.2.1 hc.2.2
  | add i j =>
    simp only [checkStep,decide_eq_true_eq] at hc
    exact add_sound (h.2 i) (h.2 j) hc.2.2
  | mul i j =>
    simp only [checkStep,decide_eq_true_eq] at hc
    exact mul_sound hD (h.2 i) (h.2 j) hc.2.2

theorem program_sound {D : Int} (hD : 0 < D) (ss : List Step)
    {bs : List Bounds} {xs : List ℝ} (h : Encloses D bs xs)
    (hc : checkProgram D bs ss = true) :
    Encloses D (programBounds bs ss) (evalProgram xs ss) := by
  induction ss generalizing bs xs with
  | nil => exact h
  | cons s ss ih =>
    simp only [checkProgram,Bool.and_eq_true] at hc
    exact ih (encloses_cons h (step_sound hD h s hc.1)) hc.2

theorem result_sound {D : Int} (hD : 0 < D) (ss : List Step)
    {bs : List Bounds} {xs : List ℝ} (h : Encloses D bs xs)
    (hc : checkProgram D bs ss = true) (i : Nat) :
    Contains D ((programBounds bs ss).getD i zeroBound)
      ((evalProgram xs ss).getD i 0) :=
  (program_sound hD ss h hc).2 i

end F8Direct.FixedPoint
