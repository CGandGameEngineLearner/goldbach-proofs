import Conjectures.Goldbach.CentralPositiveDensity

noncomputable section
namespace FB11
open scoped Classical
open Filter

def win (n : ℕ) := (Finset.range n).filter fun q => n < 2*q ∧ 4*q ≤ 3*n
def rough (n x : ℕ) := ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
def R (n : ℕ) := (win n).filter fun q => Nat.Prime q ∧ rough n (n-q)
def hit (n q : ℕ) := ∃ p ∈ Finset.Icc 2 n,
  Nat.Prime p ∧ n < p^3 ∧ p^5 ≤ n^2 ∧ p ∣ n-q
def A (n : ℕ) := (R n).filter (hit n)
def D (n : ℕ) := (R n).filter fun q => ¬ Nat.Prime (n-q)
def kap : ℝ := Real.log (4/3) / Real.log 2
def L (X : ℕ) : ℝ := Real.log X
def H (X : ℕ) : ℕ := ⌈(Real.log X)^10⌉₊
def K (X : ℕ) : ℕ := Nat.sqrt (H X)
def valid (X Y : ℕ) := X ≤ Y ∧ Y + H X ≤ 2 * X
def J (X Y : ℕ) := (Finset.Ico Y (Y+H X)).filter Even
def box (Y : ℕ) := Finset.Ioc (Y/4) (Y/2)
def band (Y : ℕ) (b : ℝ) :=
  (Finset.Ioc ⌊(Y:ℝ)^(1/3:ℝ)⌋₊ ⌊(Y:ℝ)^b⌋₊).filter Nat.Prime
def ratio (p : ℕ) (x : ℝ) : ℝ := Real.log x / Real.log (x / p)
def amp (Y : ℕ) (b : ℝ) (x : ℕ) : ℝ := ∑ p ∈ band Y b, ratio p x / p
def semi (Y : ℕ) (b : ℝ) (x : ℕ) : ℝ :=
  ∑ p ∈ band Y b, if p ∣ x ∧ Nat.Prime (x / p) then (1:ℝ) else 0
def f (Y : ℕ) (b : ℝ) (x : ℕ) : ℝ :=
  (if x.Prime then amp Y b x else 0) - semi Y b x
def e (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
def theta (n : ℕ) : ℝ := if Nat.Prime n then Real.log (n : ℝ) else 0
def P (W : ℝ → ℝ) (Y : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 Y, ((W ((m:ℝ)/Y) * theta m : ℝ) : ℂ) * e (m * α)
def F (Y : ℕ) (b : ℝ) (α : ℝ) : ℂ :=
  ∑ x ∈ box Y, (f Y b x : ℂ) * e (x * α)
def T (h : ℕ) (c : ℕ → ℝ) (α : ℝ) : ℂ :=
  ∑ j ∈ Finset.range h, (c j : ℂ) * e (-(j:ℝ) * α)
def M (W : ℝ → ℝ) (Y q : ℕ) (β : ℝ) : ℂ :=
  ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
    ∑ m ∈ Finset.Icc 1 Y, (W ((m:ℝ)/Y) : ℂ) * e (m * β)
def mesh (h i : ℕ) : ℝ := (i:ℝ) / h
def Regular (W : ℝ → ℝ) : Prop :=
  (∀ j : ℕ, ContDiff ℝ j W) ∧ (∀ x : ℝ, 0 ≤ W x) ∧
  Function.support W ⊆ Set.Icc (1/5:ℝ) (4/5) ∧ (∀ x : ℝ, W x ≤ 1) ∧
  ∀ x ∈ Set.Icc (1/2:ℝ) (76/100), W x = 1
def Grh : Prop := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
  0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2
def exponent (b : ℝ) : Prop := b = 1/2 ∨ b = 2/5
def conv (Y : ℕ) (b : ℝ) (n : ℕ) : ℝ :=
  ∑ x ∈ box Y, theta (n-x) * f Y b x
def count (Y : ℕ) (b : ℝ) (n : ℕ) : ℝ :=
  ∑ x ∈ box Y, if Nat.Prime (n-x) then semi Y b x else 0

end FB11
end
