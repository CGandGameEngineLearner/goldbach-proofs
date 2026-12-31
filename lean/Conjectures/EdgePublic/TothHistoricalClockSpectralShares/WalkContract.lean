import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.Base
import Conjectures.EdgePublic.TothActualBridgeRefreshWindow.Transition

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open MeasureTheory Filter Topology TorusModel Air495
open scoped Classical

namespace HC10

def WalkFacts (d : ℕ) (β lam v : ℝ) (w : ℝ → ℝ) (f : Air495.Y → ℝ) : Prop :=
  0 < lam ∧ lam ≤ 1 ∧ (∫ s in (0:ℝ)..2, w s) = 1 ∧
  ∃ fn : ℕ → Air495.Y → ℝ, fn 0 = f ∧ (∀ n x, |fn n x| ≤ 1) ∧
  (∀ n (t : ∀ l, E d l × ℝ → ℝ) (M t0 : ℝ),
    (∀ l, Measurable (t l)) → (∀ l z, t l z ∈ Set.Icc (0:ℝ) M) →
    Tendsto (fun l => ∫ z, t l z ∂mark d l β) atTop (𝓝 t0) →
    Tendsto (fun l => ∫ z, |rate (mark d l β) (t l) (fun u => fn n (score u)) z
      - t0 * fn (n+1) (score z)| ∂clocks d l β) atTop (𝓝 0)) ∧
  (∀ n, Tendsto (fun l => ∫ z, fn (n+1) (score z)^2 -
       fn n (score z) * fn (n+2) (score z) ∂clocks d l β) atTop (𝓝 0)) ∧
  (∀ n, Tendsto (fun l => ∫ z, (f (score z) - ∫ u, f (score u) ∂clocks d l β) *
       fn n (score z) ∂clocks d l β) atTop (𝓝 (v * ∫ s in (0:ℝ)..2, (1-lam*s)^n*w s))) ∧
  Tendsto (fun l => ∫ z, (f (score z) - ∫ u, f (score u) ∂clocks d l β)^2
    ∂clocks d l β) atTop (𝓝 v)

def ClockGoal : Prop := (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∃ b : ℝ, 1 < b ∧ ∀ β : ℝ, b ≤ β →

let X := (Fin d → ℤ)
let E := X × Fin d
let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (bells : E → Ω → Finset ℝ),
let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
  ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
(∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
(∀ e s t, Measurable (count e s t)) →
(∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
  (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
  (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
  (μ {ω | ∀ i, count (edge i) (a i) (b i) ω = k i}).toReal =
    ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
let quiet := fun (ω : Ω) (x : X) (s t : ℝ) =>
  ∀ e, touches e x → ∀ u ∈ bells e ω, s < u → u < t → False
let step := fun (ω : Ω) (p r : ℝ × X) =>
  p.1 < r.1 ∧ quiet ω p.2 p.1 r.1 ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))

∀ π : ℝ → Ω → Equiv.Perm X,
(∀ t x, Measurable (fun ω => π t ω x)) →
(∀ t : ℝ, 0 ≤ t → t ≤ β →
 μ {ω | ¬ (∀ x y, π t ω x = y ↔
   (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0,x) (a,y) ∧
    ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
let orbit := fun ω n (x : X) => Nat.iterate (π β ω : X → X) n x
let hit := fun ω (T : Finset X) x y (j : ℕ) =>
  0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x

let η := (μ {ω | free ω 0}).toReal

∀ i : Fin d,
let y : X := fun j => if j = i then 1 else 0
let one := fun ω => free ω 0 ∧ free ω y ∧ ∃ k : ℕ, orbit ω k 0 = y
let two := fun ω => free ω 0 ∧ free ω y ∧ ∃ k : ℕ, orbit ω k y = 0
let lam := (μ {ω | free ω 0 ∧ free ω y ∧ ¬ one ω ∧ ¬ two ω}).toReal

let X := fun l : ℕ => Fin d → ZMod (l+3)
let E := fun l : ℕ => X l × Fin d
let V := fun l : ℕ => (l+3)^d
let step := fun (l : ℕ) (e : E l) =>
 Equiv.swap e.1 (fun i => e.1 i + if i = e.2 then 1 else 0)
let len := fun (l : ℕ) (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l + 1)).filter (fun j => decide
  (0 < j ∧ Nat.iterate (σ : X l → X l) j x = x))).headD 0
let above := fun (l : ℕ) (σ : Equiv.Perm (X l)) (j : ℕ) =>
 ∑ x : X l, if j ≤ len l σ x then (1:ℝ) / len l σ x else 0
let ranks := fun (l : ℕ) (σ : Equiv.Perm (X l)) (i : ℕ) =>
 ((((Finset.range (V l+1)).filter (fun j => (i:ℝ) < above l σ j)).sup id : ℕ) : ℝ) / V l

∀ (Θ : Type) [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
  (U P : Θ → ℕ → ℝ),
Measurable U → Measurable P →
(∀ θ i, 0 < U θ i ∧ U θ i < 1) →
(∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
 (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i) →
(∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
 ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j)) →

let Y := ℕ → ℝ
let sort := fun (x : Y) (n : ℕ) => sSup {t : ℝ | 0 < t ∧
 ∃ e : Fin (n+1) → ℕ, Function.Injective e ∧ ∀ i, t ≤ x (e i)}
let K := fun (f : Y → ℝ) (x : Y) =>
 ∑' i, ∑' j, x i*x j*(if i = j then
   ∫ t in (0:ℝ)..1, f (sort (fun k => if k = 0 then t*x i else if k-1 = i then (1-t)*x i else x (k-1)))
  else f (sort (fun k => if k = i then x i+x j else if k = j then 0 else x k)))
let D := fun l => β*d*V l
let Z := fun l => List (E l × ℝ)
let order := fun l (w : Z l) =>
 List.insertionSort (fun a b => decide (a.2 ≤ b.2)) w
let rank := fun l (w : Z l) => ranks l (((order l w).map (fun a => step l a.1)).reverse.prod)
let start := fun l (f : Z l → ℝ) =>
 Real.exp (-D l) * ∑' n : ℕ, (1/(n.factorial:ℝ)) * ∑ e : Fin n → E l,
 ∫ t in Set.Icc (0:Fin n → ℝ) (fun _ => β), f (List.ofFn (fun i => (e i,t i)))
∀ f : Y → ℝ, Continuous f → (∀ x, |f x| ≤ 1) →
let g := fun x : Y => f (fun j => η*x j)
let mean := fun h : Y → ℝ => ∫ θ, h (P θ) ∂ν
let gc := fun x => g x-mean g
let v := mean (fun x => (gc x)^2)
0 < v →
∃ w : ℝ → ℝ, (∀ x, 0 ≤ w x) ∧ MeasureTheory.IntegrableOn w (Set.Icc (0:ℝ) 2) ∧
 (∀ n : ℕ, mean (fun x => gc x*(K^[n] gc) x)/v = ∫ s in (0:ℝ)..2, (1-s)^n*w s) ∧
WalkFacts d β lam v w f))
end HC10
