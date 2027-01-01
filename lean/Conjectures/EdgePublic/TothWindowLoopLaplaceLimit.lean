import Mathlib
import Conjectures.EdgePublic.TothWindowLoopLaplaceLimit.Combine

/- SPDX-License-Identifier: Apache-2.0
   Laplace limit of the window loop process for the lattice interchange model.
   Problem from EDGE-Public, Toth cycles on periodic lattices,
   31ec557648be, paper.md lines 489 to 501. -/


theorem Conjectures.EdgePublic.TothWindowLoopLaplaceLimit : (by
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
∀ D : Set Y, MeasurableSet D → (∃ M : ℝ, ∀ x ∈ D, ∀ i, |x i| ≤ M) →
 MeasureTheory.volume (frontier D) = 0 →
let U := ℚ → Y
∀ F : ℕ → U → ℝ, (∀ k, Measurable (F k) ∧ ∀ p, F k p ∈ Set.Icc (0:ℝ) 1) →
(∀ k p q (u : ℝ), 0 ≤ u → (∀ t i, |p t i-q t i| ≤ u) → |F k p-F k q| ≤ u) →
let test := fun (k : ℕ) (p : U) =>
 (∑ j ∈ Finset.range k, F k (fun q =>
   let v := min (k:ℚ) (max 0 q)+j
   p (v - (⌊v/(k:ℚ)⌋₊:ℚ)*k)))/(k:ℝ)
let hits := fun (k : ℕ) (p : U) =>
 (((Finset.range k).filter (fun i : ℕ => p (i:ℚ) ∈ D)).card:ℝ)
let ideal := ∑' n : ℕ, let k := n+1
 (∫ x in D, ∫ w,
  let path := fun q : ℚ => fun i =>
   x i + Real.sqrt k*w 0 ⟨min 1 (max 0 (q/k)), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩ i
  (1-Real.exp (-test k path))/hits k path ∂κ)/(4*Real.pi*k)^((d:ℝ)/2)
∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 1 < b ∧ ∀ β : ℝ, b ≤ β →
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

let shrink := fun (x : X) i => (x i:ℝ)/Real.sqrt β
∀ S : Finset X, (∀ x, x ∈ S ↔ shrink x ∈ D) →
let obs := fun ω => ∑ x ∈ S, ∑' n : ℕ, let k := n+1
 if hit ω {x} x x k then
  let path := fun q : ℚ =>
   let t := min (k:ℝ) (max 0 (q:ℝ))
   shrink (π ((t-⌊t⌋₊)*β) ω (orbit ω ⌊t⌋₊ x))
  test k path/hits k path else 0
|(∫ ω, Real.exp (-obs ω) ∂μ)-Real.exp (-ideal)| ≤ ε)) := by
  classical
  intro d hd r Y Q P
  obtain ⟨κ,hκ,hB⟩ := Loop8.bridge_exists hd
  refine ⟨κ,hκ,hB,?_⟩
  intro D hm hD hfr U F hF hl test hits ideal ε he
  obtain ⟨b,hb,h⟩ := Loop8.estimate hd hB hm hD hfr F
    (fun k => (hF k).1) (fun k => (hF k).2) hl ε he
  refine ⟨b,hb,?_⟩
  intro β hβ X E tip touches Ω m μ prob bells count hmem hmeas hlaw quiet step
    perm hperm hpath orbit hit _free shrink S hS obs
  let I : TothPTL.InterchangeData d β :=
    ⟨Ω,m,μ,prob,bells,hmem,hmeas,hlaw,perm,hperm,hpath⟩
  have hL : ideal = ∑' j : ℕ, LoopMix.window D (Loop8.mark F) (j+1) κ
      (Loop8.rescale (j+1)) := by
    refine tsum_congr fun j => ?_
    unfold LoopMix.window
    apply congrArg (fun y : ℝ => y / ((4*Real.pi*(j+1:ℕ))^((d:ℝ)/2)))
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    rfl
  have hX : (∫ ω, Real.exp (-obs ω) ∂μ) = Loop8.exchange I S D F := by
    unfold Loop8.exchange
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    apply congrArg (fun y : ℝ => Real.exp (-y))
    refine Finset.sum_congr rfl fun x _ => tsum_congr fun n => ?_
    have hh : hit ω {x} x x (n+1) ↔ TothPTL.hitI I ω {x} x x (n+1) := Iff.rfl
    by_cases hy : hit ω {x} x x (n+1)
    · dsimp only
      rw [ite_eq_left hy, ite_eq_left (hh.mp hy)]
      rfl
    · dsimp only
      rw [ite_eq_right hy, ite_eq_right (mt hh.mpr hy)]
  rw [hX,hL]
  exact h β hβ I S hS
