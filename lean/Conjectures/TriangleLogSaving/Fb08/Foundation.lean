import Conjectures.Goldbach.CentralPositiveDensity

noncomputable section
namespace FB08
open scoped Classical

def win (n : ℕ) := (Finset.range n).filter fun q => n < 2*q ∧ 4*q ≤ 3*n
def rough (n x : ℕ) := ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
def R (n : ℕ) := (win n).filter fun q => Nat.Prime q ∧ rough n (n-q)
def hit (n q : ℕ) := ∃ p ∈ Finset.Icc 2 n,
  Nat.Prime p ∧ n < p^3 ∧ p^5 ≤ n^2 ∧ p ∣ n-q
def A (n : ℕ) := (R n).filter (hit n)
def scale (n : ℕ) : ℝ := (n:ℝ)/(Real.log n)^2
def Q (n : ℕ) := (win n).filter Nat.Prime
def G (n : ℕ) := (R n).filter fun q => Nat.Prime (n-q)
def J (n : ℕ) := (Finset.Icc 1 n).filter fun d => d^4 ≤ n
def E (X : ℕ) := (Finset.Ico X (2*X)).filter Even
def ok (c : ℝ) (n : ℕ) :=
  ∃ S ∈ (Q n).powerset,
    let t := fun V : Finset ℕ => Nat.dist (2*(S ∩ V).card) V.card
    let mx := fun d : ℕ => (Finset.range d).sup fun a => t ((Q n).filter fun q => q % d = a)
    t (R n) ≤ 1 ∧ t (A n) ≤ 1 ∧ c*scale n ≤ (t (G n):ℝ) ∧
     (∑ d ∈ J n, (mx d:ℝ)) ≤ (n:ℝ)/(Real.log n)^5

def APBound (n : ℕ) (b : ℕ → ℝ) (H : ℝ) : Prop :=
  ∃ M : ℕ → ℝ, (∑ d ∈ J n, M d) ≤ H ∧ ∀ d ∈ J n, ∀ a < d,
    |∑ q ∈ (Q n).filter (fun q => q % d = a), b q| ≤ M d

def Bias (X n : ℕ) (c : ℝ) : Prop :=
  ∃ b : ℕ → ℝ, (∀ q ∈ Q n, |b q| ≤ 1/2) ∧
    (∀ q ∈ Q n, q ∉ R n \ A n → b q = 0) ∧
    c * scale X ≤ (∑ q ∈ G n, b q) ∧ APBound n b (X / (Real.log X)^9)

def L (X : ℕ) : ℝ := 1 + Real.log (2 * (X : ℝ))

end FB08
end

noncomputable section
namespace FB08
open scoped Classical

def e (x : ℝ) : ℂ := Complex.exp ((2 * (Real.pi:ℂ) * Complex.I) * (x:ℂ))

def freq (X : ℕ) (v : ℕ → ℝ) (α : ℝ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 (2*X), (v j : ℂ) * e (α * (j : ℝ))

def ang {N : ℕ} [NeZero N] (t : ZMod N) : ℝ := (t.val : ℝ) / N

def ft {N : ℕ} [NeZero N] (X : ℕ) (v : ℕ → ℝ) (t : ZMod N) : ℂ :=
  freq X v (ang t)

def pw (X m q : ℕ) : ℝ :=
  if q ∈ Q m then Real.log q / L X else 0

def D (X : ℕ) : ℕ := Nat.nthRoot 4 (2 * X)

def ampCond (X : ℕ) (v : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ j ∈ Finset.Icc 1 (2*X), |v j| ≤ C

def Grh : Prop := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
  0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2

end FB08
end

noncomputable section
namespace FB08
open scoped Classical

def W (u : ℝ) : ℝ := max 0 (min 1 (min (8*u-1) (2-u)))

def band (X : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊(X:ℝ)^(42/100:ℝ)⌋₊ ⌊(X:ℝ)^(43/100:ℝ)⌋₊).filter Nat.Prime

def ratio (p : ℕ) (x : ℝ) : ℝ := Real.log x / Real.log (x / p)

def amp (X x : ℕ) : ℝ := ∑ p ∈ band X, ratio p x / p

def neg (X x : ℕ) : ℝ :=
  ∑ p ∈ band X, if p ∣ x ∧ Nat.Prime (x / p) then (1:ℝ) else 0

def f (X x : ℕ) : ℝ :=
  W ((x:ℝ)/X) * ((if x.Prime then amp X x else 0) - neg X x)

def F (X : ℕ) (α : ℝ) : ℂ := freq X (f X) α

end FB08
end

noncomputable section
namespace FB08
open Finset
open scoped Classical

def rats (N D : ℕ) [NeZero N] : Finset (ZMod N) :=
  Finset.univ.filter fun r => addOrderOf r ≤ D

def mult (N D : ℕ) [NeZero N] (z : ZMod N) : ℕ :=
  ((rats N D ×ˢ rats N D).filter fun t => t.1 - t.2 = z).card

theorem mem_rats {N D : ℕ} [NeZero N] {r : ZMod N} :
    r ∈ rats N D ↔ addOrderOf r ≤ D := by
  simp [rats]

end FB08
end

noncomputable section
namespace FB08
open scoped Classical

def corr (N X : ℕ) [NeZero N] (p v : ℕ → ℝ) : ℝ :=
  ∑ t : ZMod N, ‖ft X p t‖^2 * ∑ r ∈ rats N (D X), ‖ft X v (t+r)‖^2

def rowSum (X : ℕ) (p v : ℕ → ℝ) (n d a : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 (2*X)).filter (fun q => q ≤ n ∧ q % d = a), p q * v (n-q)

def AllRows (X : ℕ) (p v : ℕ → ℝ) (H : ℝ) : Prop :=
  ∃ U : ℕ → ℕ → ℝ,
    (∑ n ∈ E X, ∑ d ∈ J n, U n d) ≤ H ∧
    ∀ n ∈ E X, ∀ d ∈ J n, ∀ a < d, |rowSum X p v n d a| ≤ U n d

def PeakControl (X : ℕ) (p v : ℕ → ℝ) : Prop :=
  (∀ α : ℝ, ‖freq X v α‖ ≤ (X:ℝ)^(76/100:ℝ)) ∧
  ∀ (α : ℝ), (X:ℝ)^(92/100:ℝ) < ‖freq X p α‖ →
    ∀ (a : ℤ) (s : ℕ), 1 ≤ s → s ≤ D X →
      ‖freq X v (α + a / (s:ℝ))‖ ≤ (X:ℝ)^(74/100:ℝ)

end FB08
end

noncomputable section
namespace FB08
open scoped Classical
open MeasureTheory

def logPhase (t x : ℝ) : ℂ := Complex.exp (((-t*Real.log x : ℝ) : ℂ)*Complex.I)

def primesI (l u : ℝ) : Finset ℕ := (Finset.Ioc ⌊l⌋₊ ⌊u⌋₊).filter Nat.Prime

def gram (X : ℕ) (β : ℝ) : ℝ := 1 + (X:ℝ)*|β|

def MApprox (X : ℕ) (M C : ℝ) (g : ℝ → ℂ) : Prop :=
  ∃ (s : Finset ℤ) (b : ℤ → ℂ) (t : ℤ → ℝ),
    (∀ k ∈ s, |t k| ≤ 8*((X:ℝ)^4)^3) ∧
    (∑ k ∈ s, ‖b k‖) ≤ C * Real.sqrt M ∧
    (∑ k ∈ s, ‖b k‖/(1+|t k|)) ≤ C ∧
    (∀ x : ℝ, (X:ℝ)/16 ≤ x → x ≤ 4*(X:ℝ) →
      ‖g x - ∑ k ∈ s, b k * logPhase (t k) x‖ ≤ C / (X:ℝ))

def contP (l u : ℝ) (g : ℝ → ℂ) : ℂ :=
  ∫ x in Set.Ioc l u, g x / (Real.log x : ℂ)

def GRHInput : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2

end FB08
end
