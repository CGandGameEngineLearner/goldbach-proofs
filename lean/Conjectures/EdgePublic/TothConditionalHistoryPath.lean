import Mathlib
import Conjectures.EdgePublic.TothConditionalHistoryPath.Join
import Conjectures.EdgePublic.TothConditionalHistoryPath.Actual
import Conjectures.EdgePublic.TothConditionalHistoryPath.KCompare
import Conjectures.EdgePublic.TothConditionalHistoryPath.InitialBound

open Path765
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel CycleWindowQ14 WindowParamsQ31 LocalRateAndBoxQ3 BoxVarianceQ5 MeasureTheory

theorem Conjectures.EdgePublic.TothConditionalHistoryPath : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → 
∃ b : ℝ, 1 < b ∧ ∀ M : ℝ, b < M → ∃ C : ℝ, 0 < C ∧
 ∀ β : ℝ, b ≤ β → β ≤ M →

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
let rho := (μ {ω | one ω ∨ two ω}).toReal
let mix := (μ {ω | free ω 0 ∧ ¬ free ω y}).toReal
let lam := (μ {ω | free ω 0 ∧ free ω y ∧ ¬ one ω ∧ ¬ two ω}).toReal

let X := fun l : ℕ => Fin d → ZMod (l+3)
let E := fun l : ℕ => X l × Fin d
let V := fun l : ℕ => (l+3)^d
let step := fun (l : ℕ) (e : E l) =>
 Equiv.swap e.1 (fun i => e.1 i + if i = e.2 then 1 else 0)
let net := fun (l n : ℕ) (e : Fin n → E l) =>
 ((List.finRange n).map (fun i => step l (e i))).prod
let avg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-(d:ℝ)*V l*t) * ∑' n : ℕ,
  t^n / (n.factorial:ℝ) * ∑ e : Fin n → E l, f (net l n e)
let len := fun (l : ℕ) (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l + 1)).filter (fun j => decide
  (0 < j ∧ Nat.iterate (σ : X l → X l) j x = x))).headD 0
let above := fun (l : ℕ) (σ : Equiv.Perm (X l)) (j : ℕ) =>
 ∑ x : X l, if j ≤ len l σ x then (1:ℝ) / len l σ x else 0
let ranks := fun (l : ℕ) (σ : Equiv.Perm (X l)) (i : ℕ) =>
 ((((Finset.range (V l+1)).filter (fun j => (i:ℝ) < above l σ j)).sup id : ℕ) : ℝ) / V l

let Z := fun t : ℝ => Real.log (Real.exp 1+t)/Real.log (Real.log (Real.exp (Real.exp 1)+t))
let χ := ((d:ℝ)-2)/(2*((d:ℝ)+2))
let Φ := fun t : ℝ => (Z t)^(2-(d:ℝ))
let Y := ℕ → ℝ
let sort := fun (x : Y) (n : ℕ) => sSup {t : ℝ | 0 < t ∧
 ∃ e : Fin (n+1) → ℕ, Function.Injective e ∧ ∀ i, t ≤ x (e i)}

let prob := fun (x : Y) (i : ℕ) => min (x i) (max 0 (η-∑ j ∈ Finset.range i, x j))/η
let kernel := fun (f : Y → ℝ) (x : Y) =>
 f x + lam * ∑' i, ∑' j, prob x i*prob x j*((if i = j then
   ∫ t in (0:ℝ)..1, f (sort (fun k => if k = 0 then t*x i else if k-1 = i then (1-t)*x i else x (k-1)))
  else f (sort (fun k => if k = i then x i+x j else if k = j then 0 else x k))) - f x)

∀ (l : ℕ) (T : ℝ), 0 ≤ T → ∀ F : List Y → ℝ,
 (∀ p, |F p| ≤ 1) →
 (∀ n : ℕ, Measurable (fun x : Fin n → Y => F (List.ofFn x))) →
 (∀ (n : ℕ) (x y : Fin n → Y) (r : ℝ), 0 ≤ r → (∀ i j, |x i j-y i j| ≤ r) →
 |F (List.ofFn x)-F (List.ofFn y)| ≤ r) →
let ideal := fun (n : ℕ) (x : Y) =>
 let go := fun (h : List Y → Y → ℝ) (p : List Y) (z : Y) => kernel (h (p ++ [z])) z
 (go^[n] (fun p z => F (p ++ [z]))) [] x
let act := fun n (σ : Equiv.Perm (X l)) =>
 (∑ e : Fin n → E l, F (List.ofFn (fun j : Fin (n+1) => ranks l
   ((((List.finRange n).take j.val).map (fun i => step l (e i))).reverse.prod*σ)))) /
   ((d:ℝ)*V l)^n
avg l β (fun σ => (Real.exp (-T) * ∑' n : ℕ, T^n/(n.factorial:ℝ) *
 (act n σ-ideal n (ranks l σ)))^2) ≤ C*(1+T)*(Z (V l))^(-χ))) := by
  classical
  intro d hd
  obtain ⟨b,hb,hw⟩ := exists_window_params_spec hd
  have hbase : 1 < b := by linarith [sixteen_le_β₀_Q5 d]
  refine ⟨b,hbase,?_⟩
  intro M hM
  obtain ⟨P,c,N₀,hP,hc,_,spec⟩ := hw hM
  obtain ⟨L,hL,N₁,hlam⟩ := Usha411.lambdaRate hd M
  obtain ⟨R,hR,N₂,heta⟩ := Usha411.etaWindow hd M
  let B := R+2*L+P
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨C,hC,hcost,hsmall⟩ := path_finite d (N₀+N₁+N₂) hP hB
  refine ⟨C,hC,?_⟩
  intro β hbβ hβM X₀ E₀ tip touches Ω m μ hμ bells count hr hm hp quiet st
    π hπ hpath orbit hit free η i y one two rho mix lam
    X₁ E₁ V₁ st₁ net₁ avg₁ len₁ above₁ ranks₁
    Z χ Φ Y sort prob kernel l T hT F hf hmeas hlip ideal act
  have hβ := hbase.trans_le hbβ
  have hb0 : β₀_Q5 d ≤ β := by linarith only [hb,hbβ]
  have hz := (zero_lt_one.trans hβ).le
  have he : 0 ≤ η := ENNReal.toReal_nonneg
  have he' : η ≤ 1 := measureReal_le_one
  have hl : 0 ≤ lam := ENNReal.toReal_nonneg
  have hl' : lam ≤ 1 := measureReal_le_one
  have hF : observable F := ⟨hf, hmeas, hlip⟩
  refine scaled_path (@actual_compare) (@ideal_compare) (@initialBound) (M := M) (l := l)
    hd hz hP hc hB he he' hl hl' hF hT hcost ?_
  by_cases hs : l < N₀ + N₁ + N₂
  · exact Or.inl (hsmall l hs)
  have hsp := spec l β (by omega) hbβ hβM
  refine Or.inr ⟨hsp, ?_⟩
  obtain ⟨hlam',heta'⟩ := hlam l β (by omega) hβ hb0 hβM Ω μ bells hr hm hp π hπ hpath i
  have e := (abs_sub_le _ _ _).trans (add_le_add (heta l β (by omega) hβ hb0 hβM) heta')
  have w := (abs_sub_le _ _ _).trans (add_le_add (Usha411.topBall hsp hz) hlam')
  rw [abs_sub_comm η,abs_sub_comm lam]
  unfold B
  linarith only [e,w,hsp.hinv_sqrt_k]
