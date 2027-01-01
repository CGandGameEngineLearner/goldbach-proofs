import Conjectures.TriangleLogSaving.Fb11.Basic
import Conjectures.TriangleLogSaving.Fb13.FBRam

noncomputable section
open Finset Filter FB11
open scoped Classical
namespace GIB

def ker (a : ℝ) := Real.log (3-4*a)/(a*(1-a))
def cD := ∫ a in (1/3:ℝ)..(2/5:ℝ), ker a
def cE := Real.log (4/3) + cD
def cU := Real.log (3/2) + ∫ a in (2/5:ℝ)..(1/2:ℝ), ker a
def anchor (Y : ℕ) := if Even Y then Y else Y+1
def primes (n : ℕ) := (Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n ∧ x.Prime
abbrev Rows := Finset (ℕ × ℕ)
def rows (n : ℕ) : Rows := ((Icc 2 n) ×ˢ (Icc 2 n)).filter fun a =>
  let p := a.1
  let u := a.2
  p.Prime ∧ n < p^3 ∧ p ≤ u ∧ n ≤ 4*(p*u) ∧ 2*(p*u) < n ∧ n < u.minFac^4
def early (n : ℕ) := (rows n).filter fun a => a.1^5 ≤ n^2
def late (n : ℕ) := (rows n).filter fun a => n^2 < a.1^5
def comp (n : ℕ) := (early n).filter fun a => ¬ a.2.Prime
def family (s : ℕ → Rows) := s = early ∨ s = late ∨ s = comp
def hits (R : Rows) (n : ℕ) := R.filter fun a => (n-a.1*a.2).Prime
def actual (R : Rows) (n : ℕ) : ℝ := ∑ a ∈ R, theta (n-a.1*a.2)
def multi (R : Rows) (v : ℕ) := (R.filter fun a => a.1*a.2 = v).card
def approx (W : ℝ → ℝ) (X Y : ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ FB.packet (K X), M W Y p.1 (t-FB.freq p)
def proxy (X Y n : ℕ) : ℂ := ∑ p ∈ primes (anchor Y), FB.ram (K X) (n-p)
def osc (B : Finset ℕ) (t : ℝ) := ∑ n ∈ B, PF.phase (-t) n

def ArcBound : Prop :=
  ∀ W : ℝ → ℝ, Regular W → Grh → ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop,
    ∀ Y : ℕ, valid X Y → ∀ F : ℝ → ℂ, Continuous F →
    (∫ t in (0:ℝ)..1, ‖F t‖^2) ≤ 200 * (X:ℝ) →
    ∀ c : ℕ → ℝ, (∀ j ∈ range (H X), |c j| ≤ 1) →
    (∫ t in (0:ℝ)..1, ‖P W Y t - approx W X Y t‖ * ‖F t‖ * ‖T (H X) c t‖)
      ≤ δ * H X * X / L X
def FloorBound : Prop := ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop,
  ∀ Y : ℕ, valid X Y →
  (((J X Y).filter fun n => (proxy X Y n).re < (X:ℝ)/(20*L X)).card:ℝ) ≤ δ * H X
def PacketBound : Prop := ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, valid X Y →
  ∀ B : Finset ℕ, B ⊆ J X Y →
  (∑ p ∈ FB.packet (K X), ‖osc B (FB.freq p)‖^2) ≤ 2*(H X:ℝ)^2
def MoveBound : Prop := ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop,
  ∀ Y : ℕ, valid X Y → ∀ n ∈ J X Y, ∀ s : ℕ → Rows, family s →
    |actual (s (anchor Y)) n - actual (s n) n| ≤ δ * X / L X
def PosBound : Prop := 0 < cE ∧ 6*cE > 5*cU ∧ 8*cE > 25*cD
end GIB
end
