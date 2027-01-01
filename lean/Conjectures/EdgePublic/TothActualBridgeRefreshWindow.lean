import Mathlib
import Conjectures.EdgePublic.TothActualBridgeRefreshWindow.Transition

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory ProbabilityTheory Filter Topology WindowCouplingQ31
open scoped Classical ENNReal NNReal
open LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 Path765 Win490
open Air495

theorem Conjectures.EdgePublic.TothActualBridgeRefreshWindow : (by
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
let rho := (μ {ω | one ω ∨ two ω}).toReal
let mix := (μ {ω | free ω 0 ∧ ¬ free ω y}).toReal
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

let prob := fun (x : Y) (i : ℕ) => min (x i) (max 0 (η-∑ j ∈ Finset.range i, x j))/η
let kernel := fun (f : Y → ℝ) (x : Y) =>
 f x + lam * ∑' i, ∑' j, prob x i*prob x j*((if i = j then
   ∫ t in (0:ℝ)..1, f (sort (fun k => if k = 0 then t*x i else if k-1 = i then (1-t)*x i else x (k-1)))
  else f (sort (fun k => if k = i then x i+x j else if k = j then 0 else x k))) - f x)

∀ T : ℝ, 0 < T → ∀ F : (ℝ → Y) → ℝ, (∀ p, |F p| ≤ 1) →
(∀ p q (φ : ℝ ≃o ℝ) (u : ℝ), 0 ≤ u → φ 0 = 0 → φ T = T →
 (∀ t ∈ Set.Icc (0:ℝ) T, |φ t-t| ≤ u ∧ ∀ i, |p t i-q (φ t) i| ≤ u) →
 |F p-F q| ≤ u) →
let path := fun (n : ℕ) (t : Fin n → ℝ) (z : List Y) => fun u : ℝ =>
 (z[((Finset.univ.filter (fun i => t i ≤ u)).card)]?).getD 0
let box := fun n => Set.Icc (0:Fin n → ℝ) (fun _ => T)
let ideal := fun (x : Y) =>
 Real.exp (-2*T) * ∑' n : ℕ, ((2:ℝ)^n/(n.factorial:ℝ)) *
 ∫ t in box n,
  let go := fun (h : List Y → Y → ℝ) (p : List Y) (z : Y) => kernel (h (p ++ [z])) z
  (go^[n] (fun p z => F (path n t (p ++ [z])))) [] x
let D := fun l => β*d*V l
let Z := fun l => List (E l × ℝ)
let order := fun l (w : Z l) =>
 List.insertionSort (fun a b => decide (a.2 ≤ b.2)) w
let rank := fun l (w : Z l) => ranks l (((order l w).map (fun a => step l a.1)).reverse.prod)
let start := fun l (f : Z l → ℝ) =>
 Real.exp (-D l) * ∑' n : ℕ, (1/(n.factorial:ℝ)) * ∑ e : Fin n → E l,
 ∫ t in Set.Icc (0:Fin n → ℝ) (fun _ => β), f (List.ofFn (fun i => (e i,t i)))
let act := fun l (w : Z l) =>
 let rate := fun v : Z l => 1+(v.length:ℝ)/D l
 let base := fun (u : ℝ) (v : Z l) (q : ℝ → Y) => Real.exp (-(T-u)*rate v)*F q
 let go := fun (h : ℝ → Z l → (ℝ → Y) → ℝ) (u : ℝ) (v : Z l) (q : ℝ → Y) =>
  ∫ t in u..T, Real.exp (-(t-u)*rate v) *
   (let next := fun z : Z l => h t z (fun s => if s < t then q s else rank l z)
    ((∑ e : E l, ∫ a in (0:ℝ)..β, next ((e,a)::v)) +
     ∑ i : Fin v.length, next (v.eraseIdx i.val))/D l)
 ∑' n : ℕ, (go^[n] base) 0 w (fun _ => rank l w)
Filter.Tendsto (fun l => start l (fun w => |act l w-ideal (rank l w)|))
 Filter.atTop (nhds 0) ∧
Filter.Tendsto (fun l => start l (act l))
 Filter.atTop (nhds (∫ θ, ideal (fun j => η*P θ j) ∂ν)))) := by
  classical
  intro d hd
  obtain ⟨b,hb,hw⟩ := exists_window_params_spec hd
  have hb1 : 1 < b := by linarith [sixteen_le_β₀_Q5 d]
  refine ⟨b+1, by linarith, ?_⟩
  intro β hβ X₀ E₀ tip touches Ω m μ hμ bells count hr hm hpois quiet st
    π hπ hpath orbit hit free η i y one two rho mix lam
    X₁ E₁ V₁ st₁ len₁ above₁ ranks₁ Θ mθ ν hν U P hU hP hu hlaw hPP
    Y sort prob kernel T hT F hf hj path box ideal D₁ Z₁ order rank start act
  have hβ1 : 1 < β := by linarith
  have hβ0 : 0 < β := zero_lt_one.trans hβ1
  obtain ⟨D,c,N,hD,hc,_,spec⟩ := hw (M := β+1) (by linarith)
  have sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β (β+1) D c := by
    filter_upwards [eventually_ge_atTop N] with l hN
    exact spec l β hN (by linarith) (by linarith)
  obtain ⟨huL,hqL⟩ := varParams d hd β hβ1 (by linarith) (fun _ => β) tendsto_const_nhds sp hD
    Ω μ bells hr hm hpois π hπ hpath i
  have he4 : 1/4 ≤ η := ge_of_tendsto huL (sp.mono fun l h => h.heta_lo)
  have he : 0 < η := by linarith
  have he' : η ≤ 1 := measureReal_le_one
  have hp : 0 ≤ lam := ENNReal.toReal_nonneg
  have hp' : lam ≤ 1 := measureReal_le_one
  have hmean := idealEnd hd (s:=fun _ => β) (Eventually.of_forall fun _ => hβ0.le)
    sp hD hc he' hp hp' huL hqL hU hP hu hlaw hPP T hT F ⟨hf,hj⟩
  refine terminal hd hβ0 hT he he' hp hp' (fun _ hg _ n => pieceMeas hd hβ0 hT hg n)
    ?_ F ⟨hf,hj⟩ _ hmean
  intro G hg n
  refine integratePiece hd hβ0 hT he he' hp hp' G hg n ?_
  intro t ht
  simpa only [sub_zero] using walkSeq hd hβ0 sp hD hc he he' hp hp' (zZero d hd)
    huL hqL hT.le (thObs hg t) n t ht
