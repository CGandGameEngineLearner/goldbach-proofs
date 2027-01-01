import Mathlib
import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.Finish

theorem Conjectures.EdgePublic.TothDistantOrbitDurationBridge : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → let r := 1
let Y := Fin d → ℝ
let Q := Set.Icc (0:ℚ) 1
let P := Fin r → Q → Y
∃ κ : MeasureTheory.Measure P, MeasureTheory.IsProbabilityMeasure κ ∧
 (∀ (n : ℕ) (t : Fin n → Q) (u : Fin n → Fin r → Y),
 (∫ w, Complex.exp (Complex.I*((∑ j, ∑ i, ∑ a, u j i a * w i (t j) a : ℝ):ℂ)) ∂κ) =
 ((Real.exp (-(∑ j, ∑ l, ∑ i, ∑ a, u j i a*u l i a*
  (min ((t j).val:ℝ) ((t l).val:ℝ)-((t j).val:ℝ)*((t l).val:ℝ))))):ℂ)) ∧
∀ θ : Y, (∑ i, θ i ^ 2) = 1 →
∀ F : ℝ → P → ℝ, Measurable (Function.uncurry F) → (∀ t p, |F t p| ≤ 1) →
(∀ s t p q (u : ℝ), 0 ≤ u → (∀ i a k, |p i a k-q i a k| ≤ u) → |F s p-F t q| ≤ |s-t|+u) →
let h := fun t : ℝ => t^(-((d:ℝ)/2))*Real.exp (-1/(4*t))
let L := (∫ t in Set.Ioi (0:ℝ), h t * ∫ w, F t (fun i a k =>
 (a.val:ℝ)*θ k + Real.sqrt t*w i a k) ∂κ) / (∫ t in Set.Ioi (0:ℝ), h t)
∀ ε : ℝ, 0 < ε → ∃ b M δ : ℝ, 1 < b ∧ 1 < M ∧ 0 < δ ∧ ∀ β : ℝ, b ≤ β →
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

let e := if d = 3 then β^(-(1:ℝ)/4) else if d = 4 then Real.log (2*β)/β else β^(1-(d:ℝ)/2)
∀ x y : X,
let R := Real.sqrt (∑ i, ((y i:ℝ)-x i)^2)
M * Real.sqrt β ≤ R → R ≤ δ * Real.sqrt β * e^(-(1:ℝ)/((d:ℝ)-2)) →
 (∀ i, |((y i:ℝ)-x i)/R-θ i| ≤ δ) →
let event := fun (j : ℕ) (ω : Ω) => free ω x ∧ hit ω {x,y} x y (j+1)
let path := fun (j : ℕ) ω (_i : Fin r) (u : Q) (k : Fin d) =>
 let t := (u.val:ℝ)*((j:ℝ)+1)
 let z := π ((t-⌊t⌋₊)*β) ω (orbit ω ⌊t⌋₊ x)
 ((z k:ℝ)-x k)/R
let mass := (μ {ω | ∃ j, event j ω}).toReal
0 < mass ∧ |(∑' j : ℕ, ∫ ω in {ω | event j ω},
 F (((j:ℝ)+1)*β/R^2) (path j ω) ∂μ)/mass-L| ≤ ε)) := by
  exact DistantBridge.conclude @DistantBridge.finish
