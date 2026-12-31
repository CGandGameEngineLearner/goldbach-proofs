import Mathlib

noncomputable section
namespace HC10
open MeasureTheory
open scoped Classical

variable {m b : ℕ} {A : Type} [MeasurableSpace A]

abbrev Vec (m : ℕ) (A : Type) := Fin m → A

def av (μ : Fin m → Measure A) (j : Fin m) (F : Vec m A → ℝ) (x : Vec m A) : ℝ :=
  ∫ y, F (Function.update x j y) ∂μ j

def gen (μ : Fin m → Measure A) (u : Fin m → ℝ) (D : ℝ) (F : Vec m A → ℝ) (x : Vec m A) :=
  (∑ j, u j * (F x - av μ j F x)) / D

def proj (μ : Fin m → Measure A) (S : Finset (Fin m)) (F : Vec m A → ℝ) (x : Vec m A) :=
  ∫ y, F (fun j => if j ∈ S then x j else y j) ∂Measure.pi μ

def diff (μ : Fin m → Measure A) (S : Finset (Fin m)) (F : Vec m A → ℝ) (x : Vec m A) :=
  ∑ B ∈ S.powerset, (-1:ℝ)^(S.card-B.card)*proj μ B F x

def rms (μ : Fin m → Measure A) (F : Vec m A → ℝ) :=
  ∫ x, (F x - ∫ y, F y ∂Measure.pi μ)^2 ∂Measure.pi μ

def share (μ : Fin m → Measure A) (F : Vec m A → ℝ) (S : Finset (Fin m)) :=
  if S = ∅ then 0 else (∫ x, (diff μ S F x)^2 ∂Measure.pi μ) / rms μ F

def born (μ : Fin m → Measure A) (u : Fin m → ℝ) (D : ℝ)
    (idle : A) (F : Vec m A → ℝ) (x : Vec m A) :=
  (∑ j, u j * av μ j (fun v => if v j = idle then 0 else F v) x) / D

def flat {B : Type} (x : Vec m (List B)) : List B := (List.ofFn x).flatten

def rate {B : Type} [MeasurableSpace B] (ν : Measure B) (t : B → ℝ)
    (F : List B → ℝ) (w : List B) := ∫ z, t z * F (z::w) ∂ν

end HC10
end
