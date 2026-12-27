import CircleFixedTarget.Kernel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
Private B12 recovery attempt.
The finite kernel is copied from the pinned OpenGoldbach checkpoint #8317,
and the Vaughan partition below is the B12 excerpt of its Splits.lean.
Source attribution retained; this file proves no analytic child theorem.
The existing Mixed statement is an explicit fourth premise in this local
certificate; an import wrapper is a separate task.
-/

open Finset MeasureTheory
open scoped Classical
namespace CircleFixedTarget
noncomputable section

section VaughanExcerpt
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

def truncate (f : ArithmeticFunction ℝ) (D : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun m => if m ≤ D then f m else 0, by simp⟩

def vaughanMain (D : ℕ) : ArithmeticFunction ℝ :=
  (truncate (μ : ArithmeticFunction ℝ) D) * ArithmeticFunction.log -
  ((truncate (μ : ArithmeticFunction ℝ) D) * truncate ArithmeticFunction.vonMangoldt D) *
    (ζ : ArithmeticFunction ℝ) + truncate ArithmeticFunction.vonMangoldt D

def vaughanRest (D : ℕ) : ArithmeticFunction ℝ :=
  (((μ : ArithmeticFunction ℝ) - truncate (μ : ArithmeticFunction ℝ) D) *
    (ArithmeticFunction.vonMangoldt - truncate ArithmeticFunction.vonMangoldt D)) *
    (ζ : ArithmeticFunction ℝ)

theorem secondary_vaughan (D : ℕ) :
    vaughanMain D + vaughanRest D = ArithmeticFunction.vonMangoldt := by
  let M := (μ : ArithmeticFunction ℝ)
  let u := truncate M D
  let v := truncate ArithmeticFunction.vonMangoldt D
  let Z := (ζ : ArithmeticFunction ℝ)
  change u * ArithmeticFunction.log - (u * v) * Z + v +
    ((M - u) * (ArithmeticFunction.vonMangoldt - v)) * Z = ArithmeticFunction.vonMangoldt
  rw [← ArithmeticFunction.vonMangoldt_mul_zeta]
  change u * (ArithmeticFunction.vonMangoldt * Z) - (u * v) * Z + v +
    ((M - u) * (ArithmeticFunction.vonMangoldt - v)) * Z = ArithmeticFunction.vonMangoldt
  have inv : M * Z = 1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  calc
    _ = (M * Z) * ArithmeticFunction.vonMangoldt + (1 - M * Z) * v := by ring
    _ = _ := by rw [inv]; simp

theorem coefficient_add (n : ℕ) (band : Band) (u v : ℕ → ℝ) :
    upperCoefficient n band (fun k => u k + v k) =
      fun m => upperCoefficient n band u m + upperCoefficient n band v m := by
  funext m
  simp only [upperCoefficient, mul_add, sum_add_distrib]

theorem pair_add_left (s : Set ℝ) (hs : MeasurableSet s) (n : ℕ) (u v w : ℕ → ℝ) :
    pairIntegral s n (fun m => u m + v m) w =
      pairIntegral s n u w + pairIntegral s n v w := by
  simp only [pairIntegral_eq s hs, Complex.ofReal_add, add_mul, sum_add_distrib]

theorem pair_add_right (s : Set ℝ) (hs : MeasurableSet s) (n : ℕ) (u v w : ℕ → ℝ) :
    pairIntegral s n u (fun m => v m + w m) =
      pairIntegral s n u v + pairIntegral s n u w := by
  simp only [pairIntegral_eq s hs, Complex.ofReal_add, mul_add, add_mul, sum_add_distrib]

def b12Main (n : ℕ) : ℕ → ℝ := vaughanMain (cutoff n)
def b12Rest (n : ℕ) : ℕ → ℝ := vaughanRest (cutoff n)

theorem b12_vaughan_weights (n : ℕ) (band : Band) :
    upperCoefficient n band lambda = fun m =>
      upperCoefficient n band (b12Main n) m + upperCoefficient n band (b12Rest n) m := by
  have heq : lambda = fun k => b12Main n k + b12Rest n k := by
    funext k
    exact DFunLike.congr_fun (secondary_vaughan (cutoff n)).symm k
  rw [← coefficient_add, ← heq]

def b12Mixed (n : ℕ) : ℂ :=
  pairIntegral (wideArcs n)ᶜ n
      (upperCoefficient n .first (b12Main n)) (upperCoefficient n .second lambda) +
    pairIntegral (wideArcs n)ᶜ n
      (upperCoefficient n .first (b12Rest n)) (upperCoefficient n .second (b12Main n))

def b12Bilateral (n : ℕ) : ℂ :=
  pairIntegral (wideArcs n)ᶜ n
    (upperCoefficient n .first (b12Rest n)) (upperCoefficient n .second (b12Rest n))

theorem b12_partition (n : ℕ) : b12Mixed n + b12Bilateral n = cell .first .second n := by
  unfold cell b12Mixed b12Bilateral
  rw [b12_vaughan_weights n .first, pair_add_left _ (wideArcs_measurable n).compl,
    add_assoc]
  congr 1
  rw [b12_vaughan_weights n .second, pair_add_right _ (wideArcs_measurable n).compl]

def B12Mixed : Prop := Saving b12Mixed
def B12Bilateral : Prop := Saving b12Bilateral


end VaughanExcerpt

def FrozenParentLiteral : Prop :=
by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let B₃ := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let Λ := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let S := fun (n : ℕ) (v : ℕ → ℝ) (t : ℝ) =>
      ∑ k ∈ Finset.range (n + 1), (v k : ℂ) * E ((k : ℝ) * t)
    let J := fun (n : ℕ) (u v : ℕ → ℝ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let coeff := fun (n lo hi : ℕ) (v : ℕ → ℝ) (m : ℕ) =>
      ∑ a ∈ m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a),
        (∑ d ∈ a.divisors.filter (fun d => U n < d), μ d) * v (m / a)
    let M := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
    let mangoldt : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt
    let zeta : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
    let trunc : ArithmeticFunction ℝ → ℕ → ArithmeticFunction ℝ := fun f D =>
      ⟨fun k => if k ≤ D then f k else 0, by simp⟩
    let L := fun n : ℕ =>
      (show ArithmeticFunction ℝ from
        trunc M (U n) * ArithmeticFunction.log - (trunc M (U n) * trunc mangoldt (U n)) * zeta +
          trunc mangoldt (U n))
    let R := fun n : ℕ =>
      (show ArithmeticFunction ℝ from
        (M - trunc M (U n)) * (mangoldt - trunc mangoldt (U n)) * zeta)
    let F := fun n : ℕ => J n (coeff n (U n) (B₁ n) (R n)) (coeff n (B₁ n) (B₂ n) (R n))
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)

def FrozenMixedLiteral : Prop :=
by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let B₃ := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let Λ := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let S := fun (n : ℕ) (v : ℕ → ℝ) (t : ℝ) =>
      ∑ k ∈ Finset.range (n + 1), (v k : ℂ) * E ((k : ℝ) * t)
    let J := fun (n : ℕ) (u v : ℕ → ℝ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let coeff := fun (n lo hi : ℕ) (v : ℕ → ℝ) (m : ℕ) =>
      ∑ a ∈ m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a),
        (∑ d ∈ a.divisors.filter (fun d => U n < d), μ d) * v (m / a)
    let M := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
    let mangoldt : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt
    let zeta : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
    let trunc : ArithmeticFunction ℝ → ℕ → ArithmeticFunction ℝ := fun f D =>
      ⟨fun k => if k ≤ D then f k else 0, by simp⟩
    let L := fun n : ℕ =>
      (show ArithmeticFunction ℝ from
        trunc M (U n) * ArithmeticFunction.log - (trunc M (U n) * trunc mangoldt (U n)) * zeta +
          trunc mangoldt (U n))
    let R := fun n : ℕ =>
      (show ArithmeticFunction ℝ from
        (M - trunc M (U n)) * (mangoldt - trunc mangoldt (U n)) * zeta)
    let F := fun n : ℕ => J n (coeff n (U n) (B₁ n) (L n)) (coeff n (B₁ n) (B₂ n) Λ) +
      J n (coeff n (U n) (B₁ n) (R n)) (coeff n (B₁ n) (B₂ n) (L n))
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)

def WideLiteral : Prop :=
by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let B₃ := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let Λ := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let S := fun (n : ℕ) (v : ℕ → ℝ) (t : ℝ) =>
      ∑ k ∈ Finset.range (n + 1), (v k : ℂ) * E ((k : ℝ) * t)
    let coeff := fun (n lo hi : ℕ) (v : ℕ → ℝ) (m : ℕ) =>
      ∑ a ∈ m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a),
        (∑ d ∈ a.divisors.filter (fun d => U n < d), μ d) * v (m / a)
    let F := fun n : ℕ =>
      intervalIntegral (fun t => (W n).indicator
        (fun x => S n (coeff n (U n) (B₁ n) Λ) x *
          S n (coeff n (B₁ n) (B₂ n) Λ) x * E (-(n : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)

def ComparisonLiteral : Prop :=
by
  classical
  exact
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let P₀ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 64 : ℝ)⌋₊
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let A := fun (n a : ℕ) =>
      ∑ d ∈ a.divisors.filter (fun d => U n < d), μ d
    let V := fun (n lo hi m : ℕ) =>
      ∑ a ∈ m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a),
        A n a * ArithmeticFunction.vonMangoldt (m / a)
    let ram := fun (b m : ℕ) =>
      ∑ d ∈ b.divisors.filter (fun d => d ∣ m), (d : ℝ) * μ (b / d)
    let sch := fun (C b : ℕ) =>
      ∑ t ∈ (Finset.Icc 1 (C / b)).filter (fun t => Nat.Coprime t b),
        μ t / (t : ℝ)
    let qwave := fun (n C B m : ℕ) =>
      ∑ p ∈ (Finset.range (n + 1)).filter (fun p =>
        Nat.Prime p ∧ P₀ n < p ∧
        (p : ℝ) * ((B : ℝ) + (1 / 2 : ℝ)) < (m : ℝ)),
        ∑ b ∈ (Finset.Icc 1 C).filter (fun b : ℕ =>
          (C : ℝ) / (Real.log (n : ℝ)) ^ (1024 : ℕ) < (b : ℝ) ∧ ¬ p ∣ b),
          μ b * sch C b * Real.log (p : ℝ) / ((b : ℝ) * (p : ℝ)) *
            ram (b * p) m
    let Q := fun (n B m : ℕ) =>
      qwave n B B m - qwave n (U n) B m
    let corr := fun (n : ℕ) (f g : ℕ → ℝ) =>
      ∑ m ∈ Finset.range (n + 1), f m * g (n - m)
    let qcorr := fun n : ℕ =>
      corr n (Q n (B₁ n)) (fun m => Q n (B₂ n) m - Q n (B₁ n) m)
    let F := fun n : ℕ =>
      corr n (V n (U n) (B₁ n)) (V n (B₁ n) (B₂ n)) - qcorr n
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)

def ResidualLiteral : Prop :=
by
  classical
  exact
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let P₀ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 64 : ℝ)⌋₊
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let ram := fun (b m : ℕ) =>
      ∑ d ∈ b.divisors.filter (fun d => d ∣ m), (d : ℝ) * μ (b / d)
    let sch := fun (C b : ℕ) =>
      ∑ t ∈ (Finset.Icc 1 (C / b)).filter (fun t => Nat.Coprime t b),
        μ t / (t : ℝ)
    let qwave := fun (n C B m : ℕ) =>
      ∑ p ∈ (Finset.range (n + 1)).filter (fun p =>
        Nat.Prime p ∧ P₀ n < p ∧
        (p : ℝ) * ((B : ℝ) + (1 / 2 : ℝ)) < (m : ℝ)),
        ∑ b ∈ (Finset.Icc 1 C).filter (fun b : ℕ =>
          (C : ℝ) / (Real.log (n : ℝ)) ^ (1024 : ℕ) < (b : ℝ) ∧ ¬ p ∣ b),
          μ b * sch C b * Real.log (p : ℝ) / ((b : ℝ) * (p : ℝ)) *
            ram (b * p) m
    let Q := fun (n B m : ℕ) =>
      qwave n B B m - qwave n (U n) B m
    let corr := fun (n : ℕ) (f g : ℕ → ℝ) =>
      ∑ m ∈ Finset.range (n + 1), f m * g (n - m)
    let qcorr := fun n : ℕ =>
      corr n (Q n (B₁ n)) (fun m => Q n (B₂ n) m - Q n (B₁ n) m)
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖qcorr n‖ ≤ e * (n : ℝ)


def qcorrLiteral : ℕ → ℝ :=
by
  classical
  exact
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let P₀ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 64 : ℝ)⌋₊
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let ram := fun (b m : ℕ) =>
      ∑ d ∈ b.divisors.filter (fun d => d ∣ m), (d : ℝ) * μ (b / d)
    let sch := fun (C b : ℕ) =>
      ∑ t ∈ (Finset.Icc 1 (C / b)).filter (fun t => Nat.Coprime t b),
        μ t / (t : ℝ)
    let qwave := fun (n C B m : ℕ) =>
      ∑ p ∈ (Finset.range (n + 1)).filter (fun p =>
        Nat.Prime p ∧ P₀ n < p ∧
        (p : ℝ) * ((B : ℝ) + (1 / 2 : ℝ)) < (m : ℝ)),
        ∑ b ∈ (Finset.Icc 1 C).filter (fun b : ℕ =>
          (C : ℝ) / (Real.log (n : ℝ)) ^ (1024 : ℕ) < (b : ℝ) ∧ ¬ p ∣ b),
          μ b * sch C b * Real.log (p : ℝ) / ((b : ℝ) * (p : ℝ)) *
            ram (b * p) m
    let Q := fun (n B m : ℕ) =>
      qwave n B B m - qwave n (U n) B m
    let corr := fun (n : ℕ) (f g : ℕ → ℝ) =>
      ∑ m ∈ Finset.range (n + 1), f m * g (n - m)
    let qcorr := fun n : ℕ =>
      corr n (Q n (B₁ n)) (fun m => Q n (B₂ n) m - Q n (B₁ n) m)
    qcorr

def fullCorr (n : ℕ) (u v : ℕ → ℝ) : ℝ :=
  ∑ m ∈ range (n+1), u m * v (n-m)

def RealSaving (f : ℕ → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖f n‖ ≤ e * (n : ℝ)

theorem kernel_complement (s : Set ℝ) (hs : MeasurableSet s) (h : ℤ) :
    kernel s h + kernel sᶜ h = kernel Set.univ h := by
  unfold kernel
  rw [← intervalIntegral.integral_add (kernel_integrable s hs h)
    (kernel_integrable sᶜ hs.compl h)]
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t ∈ s
  · simp [ht]
  · simp [ht]

theorem pair_complement (s : Set ℝ) (hs : MeasurableSet s)
    (n : ℕ) (u v : ℕ → ℝ) :
    pairIntegral s n u v + pairIntegral sᶜ n u v = pairIntegral Set.univ n u v := by
  rw [pairIntegral_eq s hs, pairIntegral_eq sᶜ hs.compl,
    pairIntegral_eq Set.univ MeasurableSet.univ]
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun m _ => ?_)
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun k _ => ?_)
  rw [← mul_add, kernel_complement s hs]

theorem kernel_univ (h : ℤ) : kernel Set.univ h = if h = 0 then 1 else 0 := by
  by_cases hh : h = 0
  · subst h
    simp [kernel, mode, phase]
  · rw [ite_eq_right hh]
    have cne : (h : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact mul_ne_zero (by exact_mod_cast hh) (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero)
    unfold kernel
    simp only [Set.indicator_univ]
    have hm : mode h = fun t : ℝ =>
        Complex.exp (((h : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * (t : ℂ)) := by
      funext t
      unfold mode phase
      congr 1
      push_cast
      ring
    rw [hm, integral_exp_mul_complex cne]
    simp [Complex.exp_int_mul_two_pi_mul_I]

theorem pair_full (n : ℕ) (u v : ℕ → ℝ) :
    pairIntegral Set.univ n u v = (fullCorr n u v : ℂ) := by
  rw [pairIntegral_eq Set.univ MeasurableSet.univ]
  unfold fullCorr
  push_cast
  refine sum_congr rfl fun m hm => ?_
  have hmle : m ≤ n := by
    have := mem_range.mp hm
    omega
  rw [sum_eq_single (n-m)]
  · have hz : (m : ℤ) + ((n-m : ℕ) : ℤ) - (n : ℤ) = 0 := by omega
    simp [kernel_univ, hz]
  · intro k hk hne
    have hz : (m : ℤ) + (k : ℤ) - (n : ℤ) ≠ 0 := by omega
    simp [kernel_univ, hz]
  · intro h
    exact False.elim (h (mem_range.mpr (by omega)))

def wideLambda (n : ℕ) : ℂ :=
  pairIntegral (wideArcs n) n (upperCoefficient n .first lambda)
    (upperCoefficient n .second lambda)

def frozenFullCorr (n : ℕ) : ℝ :=
  fullCorr n (upperCoefficient n .first lambda) (upperCoefficient n .second lambda)

theorem literal_recovery_four
    (hMixed : FrozenMixedLiteral)
    (hWide : WideLiteral)
    (hComparison : ComparisonLiteral)
    (hResidual : ResidualLiteral) : FrozenParentLiteral := by
  change Saving b12Mixed at hMixed
  change Saving wideLambda at hWide
  change RealSaving (fun n => frozenFullCorr n - qcorrLiteral n) at hComparison
  change RealSaving qcorrLiteral at hResidual
  change Saving b12Bilateral
  intro e he
  have he4 : 0 < e/4 := by positivity
  obtain ⟨NM, hM⟩ := hMixed (e/4) he4
  obtain ⟨NW, hW⟩ := hWide (e/4) he4
  obtain ⟨NC, hC⟩ := hComparison (e/4) he4
  obtain ⟨NR, hR⟩ := hResidual (e/4) he4
  refine ⟨max (max NM NW) (max NC NR), ?_⟩
  intro n hn hEven
  have hmn : NM ≤ n := (le_max_left NM NW).trans ((le_max_left _ _).trans hn)
  have hwn : NW ≤ n := (le_max_right NM NW).trans ((le_max_left _ _).trans hn)
  have hcn : NC ≤ n := (le_max_left NC NR).trans ((le_max_right _ _).trans hn)
  have hrn : NR ≤ n := (le_max_right NC NR).trans ((le_max_right _ _).trans hn)
  have h1 := hM n hmn hEven
  have h2 := hW n hwn hEven
  have h3 := hC n hcn hEven
  have h4 := hR n hrn hEven
  have hpart := b12_partition n
  have hfull : wideLambda n + cell .first .second n = (frozenFullCorr n : ℂ) := by
    unfold wideLambda cell frozenFullCorr
    rw [pair_complement _ (wideArcs_measurable n), pair_full]
  have hEq : b12Bilateral n =
      ((qcorrLiteral n : ℝ) : ℂ) +
      ((frozenFullCorr n - qcorrLiteral n : ℝ) : ℂ) -
      wideLambda n - b12Mixed n := by
    push_cast
    linear_combination hfull + hpart
  rw [hEq]
  have h3' : ‖((frozenFullCorr n - qcorrLiteral n : ℝ) : ℂ)‖ ≤ e/4 * (n : ℝ) := by
    rw [Complex.norm_real]
    exact h3
  have h4' : ‖((qcorrLiteral n : ℝ) : ℂ)‖ ≤ e/4 * (n : ℝ) := by
    rw [Complex.norm_real]
    exact h4
  calc
    _ ≤ ‖((qcorrLiteral n : ℝ) : ℂ) +
      ((frozenFullCorr n - qcorrLiteral n : ℝ) : ℂ) - wideLambda n‖ +
      ‖b12Mixed n‖ := norm_sub_le _ _
    _ ≤ ‖((qcorrLiteral n : ℝ) : ℂ) +
      ((frozenFullCorr n - qcorrLiteral n : ℝ) : ℂ)‖ +
      ‖wideLambda n‖ + ‖b12Mixed n‖ := by
        gcongr
        exact norm_sub_le _ _
    _ ≤ ‖((qcorrLiteral n : ℝ) : ℂ)‖ +
      ‖((frozenFullCorr n - qcorrLiteral n : ℝ) : ℂ)‖ +
      ‖wideLambda n‖ + ‖b12Mixed n‖ := by
        gcongr
        exact norm_add_le _ _
    _ ≤ e * (n : ℝ) := by linarith only [h1,h2,h3',h4']

#print axioms literal_recovery_four

end
end CircleFixedTarget
