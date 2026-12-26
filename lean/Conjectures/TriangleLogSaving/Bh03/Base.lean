import Conjectures.TriangleLogSaving.Bh03.Disk

noncomputable section
open scoped Classical
open Finset Filter MeasureTheory
namespace BH26

def count (P : ℕ → Bool) (n : ℕ) : ℕ :=
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).card

def total (P : ℕ → Bool) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (count P n : ℝ)

def J (P : ℕ → Bool) (s : ℂ) (x : ℝ) : ℂ :=
  ((total P x - x : ℝ):ℂ)*(x:ℂ)^(-s-1)

def F (P : ℕ → Bool) (s : ℂ) : ℂ :=
  s+s*(s-1)*(∫ x in Set.Ici (1:ℝ), J P s x)

def Z (s : ℂ) : ℂ := if s = 1 then 1 else (s-1)*riemannZeta s

def Regular (P : ℕ → Bool) (θ C : ℝ) : Prop :=
  0 < θ ∧ 0 < C ∧ (∀ x : ℝ, 1 ≤ x → |total P x-x| ≤ C*x^θ) ∧
    ∀ s : ℂ, θ < s.re → IntegrableOn (J P s) (Set.Ici (1:ℝ)) ∧
      AnalyticAt ℂ (F P) s ∧ AnalyticAt ℂ Z s

def Same (P : ℕ → Bool) (s : ℂ) : Prop :=
  analyticOrderAt (F P) s = analyticOrderAt Z s

def Sparse (P : ℕ → Bool) (θ : ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 1 ≤ T → ∃ S : Finset ℂ, (S.card : ℝ) ≤ B*T ∧
    ∀ s : ℂ, θ < s.re → |s.im| ≤ T → ¬ Same P s → s ∈ S

def primes (n : ℕ) : Bool := decide n.Prime

def gen (P : ℕ → Bool) (n : ℕ) : ℝ := if P n then Real.log n else 0

def primePowers (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Icc 2 n, ∑ k ∈ Icc 1 n, if m^k = n then f m else 0

def b (P : ℕ → Bool) (n : ℕ) : ℝ := gen P n - gen primes n

def a (P : ℕ → Bool) : ℕ → ℝ := primePowers (b P)

def e (P : ℕ → Bool) (n : ℕ) : ℝ := a P n - b P n

def Dir (f : ℕ → ℝ) (s : ℂ) : ℂ := LSeries (fun n => (f n : ℂ)) s

def wt (s : ℝ) (n : ℕ) : ℝ := Real.exp (-s * Real.log n)

def Abs (f : ℕ → ℝ) (s : ℝ) : Prop := Summable (fun n => |f n| * wt s n)

def Sq (f : ℕ → ℝ) (s : ℝ) : Prop := Summable (fun n => (f n)^2 * wt s n)

structure Edge (P : ℕ → Bool) (α : ℝ) : Prop where
  nonneg : 0 ≤ α
  le_one : α ≤ 1
  right : ∀ s : ℝ, α < s → Abs (b P) s ∧ Sq (b P) s ∧ Abs (a P) s ∧ Sq (a P) s
  powers : ∀ s : ℝ, α/2 < s → Abs (e P) s ∧ Sq (e P) s
  left : ∀ s : ℝ, 0 < s → s < α → ¬ Abs (b P) s

def ExpSmall (g : ℝ → ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ u : ℝ in atTop, g u ≤ Real.exp (-κ*u)

def W (u v : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-2*(Real.log n-u-v)^2/u)

def N (u : ℝ) : ℕ := ⌊Real.exp (3*u)⌋₊
def T (u : ℝ) : ℝ := Real.exp (16*u)
def U (u : ℝ) : Finset ℕ := Icc 2 (N u)

def X (P : ℕ → Bool) (α u : ℝ) (n : ℕ) : ℝ :=
  b P n * wt (α/2) n * W u 0 n

def Y (P : ℕ → Bool) (α u v : ℝ) (n : ℕ) : ℝ :=
  a P n * wt (α/2) n * W u v n

def mass (P : ℕ → Bool) (α u : ℝ) : ℝ := ∑ n ∈ U u, (X P α u n)^2
def primeMass (P : ℕ → Bool) (α u : ℝ) : ℝ :=
  ∑ n ∈ (U u).filter Nat.Prime, (X P α u n)^2

def phase (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (-(t:ℂ) * Complex.I * (Real.log n : ℂ))

def poly (S : Finset ℕ) (x : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ n ∈ S, (x n : ℂ) * phase t n

def full (P : ℕ → Bool) (α u v t : ℝ) : ℂ :=
  ∑' n : ℕ, (Y P α u v n : ℂ) * phase t n

def signedMass (P : ℕ → Bool) (α u : ℝ) : ℝ :=
  ∑' n : ℕ, a P n * wt α n * (W u 0 n)^2

def gridSize (t : ℝ) : ℕ := ⌈t^2⌉₊
def grid (t : ℝ) (l : ℕ) : ℝ := t + (l:ℝ)*t/(gridSize t:ℝ)

def minCond (P : ℕ → Bool) (θ : ℝ) : Prop :=
  ∀ s : ℂ, 2*θ < s.re → Same P s

end BH26
