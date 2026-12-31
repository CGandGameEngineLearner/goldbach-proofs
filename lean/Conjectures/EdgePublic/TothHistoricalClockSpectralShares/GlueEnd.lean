import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.Glue

namespace HC10
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open MeasureTheory Filter TorusModel Air495

theorem fromSpec (h : ClockGoal) (finish : FinishGoal) : (by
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
∀ (b : ℕ) (a : Fin b → ℝ) (m : ℕ → ℕ)
 (e : ∀ l, Fin (m l) → E l) (B : ∀ l, Fin (m l) → Set ℝ) (c : ∀ l, Fin (m l) → Fin b),
 (∀ l i, MeasurableSet (B l i) ∧ B l i ⊆ Set.Ioc 0 β) →
 (∀ l (u : E l) t, t ∈ Set.Ioc 0 β → ∃! j, e l j = u ∧ t ∈ B l j) →
let size := fun l i => (MeasureTheory.volume (B l i)).toReal
(∀ ε : ℝ, 0 < ε → ∀ᶠ l in Filter.atTop, ∀ i, size l i < ε) →
(∀ i, Filter.Tendsto (fun l => (∑ j, if c l j = i then size l j else 0)/D l)
 Filter.atTop (nhds (a i))) →
let F := fun l z => f (rank l z)
let V0 := fun l => start l (fun z => (F l z-start l (F l))^2)
let cond := fun l (A : Finset (Fin (m l))) (z : Z l) =>
 let keep := fun p : E l × ℝ => decide (∃ j ∈ A, p.1 = e l j ∧ p.2 ∈ B l j)
 start l (fun y => F l (z.filter keep ++ y.filter (fun p => !(keep p))))
let p := fun l (A : Finset (Fin (m l))) =>
 if A = ∅ then 0 else start l (fun z =>
  (∑ U ∈ A.powerset, (-1:ℝ)^(A.card-U.card)*cond l U z)^2)/V0 l
let N := fun l (A : Finset (Fin (m l))) i => (A.filter (fun j => c l j = i)).card
let conv := fun h : (Fin b → ℝ) → ℝ => Filter.Tendsto
 (fun l => ∑ A, p l A*h (fun i => N l A i/D l)) Filter.atTop
 (nhds (∫ s in (0:ℝ)..2, w s*h (fun i => 2*lam*s*a i)))
Filter.Tendsto V0 Filter.atTop (nhds v) ∧
(∀ᶠ l in Filter.atTop, ∑ A, p l A = 1) ∧
(∀ k : ℕ, ∃ C : ℝ, ∀ᶠ l in Filter.atTop,
 (∑ A : Finset (Fin (m l)), p l A*(A.card.descFactorial k:ℝ)) ≤ C*(D l)^k) ∧
(∀ h, Continuous h → (∃ C, ∀ x, |h x| ≤ C) → conv h) ∧
(∀ k : Fin b → ℕ, conv (fun x => ∏ i, x i^k i)) ∧
∀ i, Filter.Tendsto (fun l => ∑ A, p l A*|(N l A i:ℝ)/A.card-a i|) Filter.atTop (nhds 0))) := by
  classical
  intro d hd
  obtain ⟨b,hb,hβ⟩ := h d hd
  refine ⟨b,hb,?_⟩
  intro β hβb X E tip touches Ω _ μ _ bells count hdata hm hbell quiet step π hπ hπ'
    orbit free η i y one two lam Xl El V stepL len above ranks
    Θ _ ν _ U P hU hP hu0 hu1 hp Y sort K D Z order rank start
    f hfc hf g mean gc v hv
  obtain ⟨w,hw,hi,hpow,hwalk⟩ := hβ β hβb Ω μ bells hdata hm hbell π hπ hπ' i
    Θ ν U P hU hP hu0 hu1 hp f hfc hf hv
  refine ⟨w,hw,hi,hpow,?_⟩
  intro r a m e B c hB hu size hmesh hmass F V0 cond p N conv
  have hpos : 0 < β := (zero_lt_one.trans hb).trans_le hβb
  let q := fun l => Part.pick hd hpos (e l) (B l) (hu l)
  have hq (l) : Measurable (q l) := Part.pick_meas hd hpos (e l) (B l) (hu l) (hB l)
  let cellsL l := cells (mark d l β) (vol d l β) (q l)
  have he : (fun l => mass (mark d l β) (vol d l β) (q l)) = size :=
    funext fun l => funext (Part.size_eq hd hpos (e l) (B l) (hu l) (hB l))
  have ht := finish (a := a) hd hpos hv hw hi hwalk q c hq
  dsimp only at ht
  have hmsh : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ i,
      mass (mark d l β) (vol d l β) (q l) i < ε := by
    rw [← he] at hmesh
    exact hmesh
  have hfreq : ∀ i, Tendsto (fun l => (∑ j, if c l j = i then
      mass (mark d l β) (vol d l β) (q l) j else 0) / vol d l β)
      atTop (nhds (a i)) := by
    rw [← he] at hmass
    exact hmass
  have hpart (l : ℕ) : rms (cellsL l) (liftF f) = V0 l ∧
      ∀ A, share (cellsL l) (liftF f) A = p l A :=
    Part.actual_share hd hpos (e l) (B l) (hu l) (hB l) f hf
  have hr : (fun l => rms (cellsL l) (liftF f)) = V0 := funext fun l => (hpart l).1
  have hs : (fun l => share (cellsL l) (liftF f)) = p :=
    funext fun l => funext (hpart l).2
  have hfinal : Tendsto (fun l => rms (cellsL l) (liftF f)) atTop (nhds v) ∧
      Sp.done c (fun l => share (cellsL l) (liftF f)) D w a lam := ht hmsh hfreq
  rw [hr,hs] at hfinal
  exact hfinal

end HC10
