import Mathlib
import Conjectures.EdgePublic.TothRemoteWindowsAverage.Averages
import Conjectures.EdgePublic.TothRemoteWindowsAverage.Realization

/-! ## Remote time windows and moving averages for the interchange process -/

open Remote

set_option maxHeartbeats 2600000 in
theorem Conjectures.EdgePublic.TothRemoteWindowsAverage : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d →
∃ b : ℝ, 1 < b ∧ ∀ M : ℝ, b < M →

let X := (Fin d → ℤ)
let E := X × Fin d
let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (bells : E → Ω → Finset ℝ),
let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
  ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
(∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ M) →
(∀ e s t, Measurable (count e s t)) →
(∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
  (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ M) →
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
(∀ t : ℝ, 0 ≤ t → t ≤ M →
 μ {ω | ¬ (∀ x y, π t ω x = y ↔
   (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0,x) (a,y) ∧
    ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
let η := fun s : ℝ => (μ {ω | ∀ n : ℕ, 0 < n →
  Nat.iterate (π s ω : X → X) n 0 ≠ 0}).toReal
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

∀ (W : Type) [MeasurableSpace W] (ρ : MeasureTheory.Measure W)
   [MeasureTheory.IsProbabilityMeasure ρ] (N : ℕ → W → ℕ)
   (e : ∀ l, W → ℕ → E l) (t : ℕ → W → ℕ → ℝ),
let num := fun l w (u : E l) (A : Set ℝ) =>
 ((Finset.range (N l w)).filter (fun k => e l w k = u ∧ t l w k ∈ A)).card
(∀ l w k, k < N l w → 0 < t l w k ∧ t l w k ≤ M ∧
 (∀ j, j < k → t l w j < t l w k)) →
(∀ l u A, MeasurableSet A → Measurable (fun w => num l w u A)) →
(∀ l n (u : Fin n → E l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
 (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 (M)) →
 (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
 (ρ {w | ∀ i, num l w (u i) (A i) = k i}).toReal =
 ∏ i, let v := (MeasureTheory.volume (A i)).toReal;
       Real.exp (-v)*v^(k i)/((k i).factorial:ℝ)) →

let Y := ℕ → ℝ
let D := fun l => (d:ℝ)*V l
let now := fun l (s : ℝ) (w : W) => ranks l
 (((List.range (N l w)).filter (fun j => decide (t l w j ≤ s))).map
   (fun j => step l (e l w j))).reverse.prod
let hist := fun l (a : ℝ) => MeasurableSpace.comap
 (fun w => fun (u : E l) (q : ℚ) => num l w u (Set.Ioc 0 (min a (q:ℝ)))) inferInstance
let mean := fun (s : ℝ) (g : Y → ℝ) => ∫ θ, g (fun i => η s * P θ i) ∂ν
let jl := fun (T : ℝ) (F : (ℝ → Y) → ℝ) =>
 (∀ p, |F p| ≤ 1) ∧
 (∀ p q (φ : ℝ ≃o ℝ) (u : ℝ), 0 ≤ u → φ 0 = 0 → φ T = T →
  (∀ s ∈ Set.Icc (0:ℝ) T, |φ s-s| ≤ u ∧ ∀ i, |p s i-q (φ s) i| ≤ u) →
  |F p-F q| ≤ u)
let obs := fun l (s : ℝ) (F : (ℝ → Y) → ℝ) w =>
  F (fun r => now l (s+r/D l) w)
let late := fun (s : ℕ → ℝ) => ∃ β : ℝ, b < β ∧ β < M ∧
  Filter.Tendsto s Filter.atTop (nhds β)

(∀ l (a : ℝ), hist l a ≤ (inferInstance : MeasurableSpace W)) ∧
(∀ l (s T : ℝ) (F : (ℝ → Y) → ℝ), 0 < T → jl T F →
 @Measurable W ℝ (hist l (s+T/D l)) inferInstance (obs l s F)) ∧
(∀ s a : ℕ → ℝ, late s → (∀ l, 0 ≤ a l ∧ a l < s l) →
 Filter.Tendsto (fun l => D l*(s l-a l)) Filter.atTop Filter.atTop →
 (∀ g : Y → ℝ, Continuous g → (∀ x, |g x| ≤ 1) →
  Filter.Tendsto (fun l => ∫ w, |MeasureTheory.condExp (hist l (a l)) ρ
   (fun z => g (now l (s l) z) - mean (s l) g) w| ∂ρ)
   Filter.atTop (nhds 0)) ∧
 (∀ T : ℝ, 0 < T → ∀ F, jl T F →
  Filter.Tendsto (fun l => ∫ w, |MeasureTheory.condExp (hist l (a l)) ρ
   (fun z => obs l (s l) F z - ∫ y, obs l (s l) F y ∂ρ) w| ∂ρ)
   Filter.atTop (nhds 0))) ∧
(∀ (k : ℕ) (s : Fin k → ℕ → ℝ) (T : Fin k → ℝ)
 (F : Fin k → (ℝ → Y) → ℝ),
 (∀ i, late (s i) ∧ 0 < T i ∧ jl (T i) (F i)) →
 (∀ i j, i < j → Filter.Tendsto (fun l => D l*(s j l-s i l))
  Filter.atTop Filter.atTop) →
 Filter.Tendsto (fun l => (∫ w, ∏ i, obs l (s i l) (F i) w ∂ρ)
   - ∏ i, ∫ w, obs l (s i l) (F i) w ∂ρ) Filter.atTop (nhds 0)) ∧
(∀ (c h : ℕ → ℝ) (p q : ℝ), b < p → q < M →
 (∀ l, 0 < h l ∧ p ≤ c l ∧ c l+h l ≤ q) →
 Filter.Tendsto (fun l => (V l:ℝ)*h l) Filter.atTop Filter.atTop →
 ∀ g : Y → ℝ, Continuous g → (∀ x, |g x| ≤ 1) →
 let Z := fun l (z : unitInterval × W) =>
   let s := c l + h l*(z.1:ℝ)
   g (now l s z.2) - mean s g
 (∀ l, Measurable (Z l)) ∧
 Filter.Tendsto (fun l => ∫ w, (∫ u : unitInterval, Z l (u,w))^2 ∂ρ)
    Filter.atTop (nhds 0)))) := by
  classical
  intro d hd
  obtain ⟨b,hb,hb₀,hu⟩ := params_base hd
  refine ⟨b,hb,?_⟩
  intro M hM
  obtain ⟨hmix,par⟩ := hu M hM
  intro X₀ E₀ tip touches Ω mΩ μ hμ bells count hr hm hp quiet step₀ π hπ hend
    η X E V step len above ranks Θ mΘ ν hν U P hU hP h01 hi hs
    W mW ρ hρ N e t num ho hmeas hlaw Y D now hist mean jl obs late
  have mass : LimitMass d b M η := LimitMass.track hd hb hb₀ μ bells hr hm hp π hπ hend
  have st : Stick ν P := ⟨hP,U,hU,h01,hi,hs⟩
  let A : ∀ l, Data d l W := fun l => ⟨N l,e l,t l⟩
  have ht (l) : Timed ρ (A l) M := makeTimed hd (A l) ⟨ho l,hmeas l,hlaw l⟩
  let br := fun l => (ht l).toBridge
  have hpt := fun s a hs ha hgap => continuous_limit (s:=s) (a:=a) br hmix mass st (par s hs) hs ha hgap
  have hwin := fun s a hs ha hgap => window_limit (s:=s) (a:=a) ht st hmix (par s hs) hs ha hgap
  exact ⟨fun l => (ht l).sub, fun l => (ht l).seeMeas,
    fun s a hs ha hgap => ⟨hpt s a hs ha hgap,hwin s a hs ha hgap⟩,
    tendsto_integral_prod_sub_prod hd hb hM A (fun l => (ht l).sub) (fun l => (ht l).mono)
      (fun l => (ht l).seeMeas) hwin,
    intervals hd hb A ht st mass hpt⟩
