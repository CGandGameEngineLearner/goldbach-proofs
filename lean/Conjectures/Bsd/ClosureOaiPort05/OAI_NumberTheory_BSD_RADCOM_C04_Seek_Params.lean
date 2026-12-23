import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Factorial.Basic

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/BSD/RADCOM/C04/Seek/Params.lean
   Original module: OAI.NumberTheory.BSD.RADCOM.C04.Seek.Params -/
section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find

 
abbrev Axis (g : ℕ) := Fin (g + 1)

 
def torStage (g n : ℕ) := (200 * (g + 1) + 1) * n

 
def tStage (g n : ℕ) := 200 * (g + 1) * n

def Nn (n : ℕ) : ℕ := 4 ^ n
def Tn (g n : ℕ) : ℕ := Nn n ^ (100 * (g + 1))

 
def N (n : ℕ) : ℝ := 4 ^ n
def T (g n : ℕ) : ℝ := N n ^ (100 * (g + 1))

 
def cntPos (g n : ℕ) := Tn g n ^ 2 * Nn n

 
def cnt (g n : ℕ) (i : Axis g) : ℕ :=
  Fin.cases (Tn g n ^ 2 * Nn n ^ 4) (fun _ => cntPos g n) i

 
def scaleOne (n u : ℕ) : ℝ := (n : ℝ) ^ (4 * (u + 1))

 
def vOne {g : ℕ} (n : ℕ) (i : Axis g) (u : ℕ) : ℝ :=
  if i = 0 then (scaleOne n u / N n ^ 2) ^ 2 else scaleOne n u / N n

 
def ellOne (W d : ℝ) (n u : ℕ) : ℝ :=
  √(W * d) * (scaleOne n u / N n ^ 2)

variable {g : ℕ}

def v (n : ℕ) (j : Axis g → ℕ) (i : Axis g) : ℝ :=
  vOne n i (j i)

def ell (W d : ℝ) (n : ℕ) (j : Axis g → ℕ) : ℝ :=
  ellOne W d n (j 0)

 
def mass (n : ℕ) (j : Axis g → ℕ) : ℝ :=
  (∏ i, v n j i) / (g + 2).factorial

 
def sd (n : ℕ) (j : Axis g → ℕ) : ℝ :=
  √(2 * mass n j / (g + 3 : ℝ))

 
def lam (n : ℕ) (j : Axis g → ℕ) : ℝ :=
  T g n * mass n j / sd n j

def K (n : ℕ) (j : Axis g → ℕ) (i : Axis g) : ℝ :=
  T g n ^ 2 * (g + 3 : ℝ) / (2 * v n j i)

 
def grids (g n : ℕ) : ℕ :=
  Tn g n ^ 2 * n ^ 8

def binWidth (n : ℕ) : ℝ :=
  (1 - 2 / (n : ℝ)) / n

def binL (n b : ℕ) : ℝ :=
  (b : ℝ) / n * (1 - 1 / n)

def binU (n b : ℕ) : ℝ :=
  binL n b + binWidth n

def off (g n b t : ℕ) : ℝ :=
  binL n b + ((t : ℝ) + 1) / grids g n * binWidth n

 
def centerBase (n : ℕ) (x ℓ : ℝ) : ℝ :=
  x - (1 - 1 / (2 * (n : ℝ))) * ℓ

 
def tz (g n : ℕ) (z : ℝ) : ℝ :=
  T g n + z / T g n

end OAI.NumberTheory.BSD.RADCOM.Find
