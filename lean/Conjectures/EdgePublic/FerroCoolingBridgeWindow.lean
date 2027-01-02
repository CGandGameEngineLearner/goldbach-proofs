import Mathlib
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.IdealCoupling

theorem Conjectures.EdgePublic.FerroCoolingBridgeWindow : (by
  classical
  exact (let X := fun l : ℕ => Fin 3 → ZMod (l+3)
let E := fun l : ℕ => X l × Fin 3
let V := fun l : ℕ => (l+3)^3
let tip := fun {l : ℕ} (e : E l) => fun i : Fin 3 => e.1 i + if i=e.2 then 1 else 0
let net := fun {l n : ℕ} (e : Fin n → E l) =>
 (List.finRange n).foldl (fun (a : Equiv.Perm (X l)) i => a.trans (Equiv.swap (e i).1 (tip (e i)))) 1
let len := fun {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l+1)).filter (fun j => decide (0<j ∧ (σ^j) x = x))).headD 0
let wt := fun {l : ℕ} (h : ℝ) (σ : Equiv.Perm (X l)) =>
 ∏ x, (2*Real.cosh (h*(len σ x:ℝ)/2))^((1:ℝ)/len σ x)
let tot := fun (l : ℕ) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 ∑' n : ℕ, (β/2)^n/(n.factorial:ℝ)*(∑ e : Fin n → E l, f (net e))
let av := fun (l : ℕ) (β h : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 tot l β (fun σ => wt h σ*f σ)/tot l β (wt h)

let R := fun l : ℕ => (l:ℝ)+3
∀ (β : ℕ → ℝ), (∀ l, 0 < β l) →
 (Filter.Tendsto (fun l => (min 1 (β l/R l^2))^(-(11:ℝ)/2)*(Real.log (V l))^8/V l)
 Filter.atTop (nhds 0)) →
let B := β
let side := fun j : ℕ => j
let η := (1:ℝ)
let lam := (1:ℝ)
∀ α : ℝ, 0 < α →
let a := 2*((2:ℝ)^(-α)+(2:ℝ)^(α-1))*lam
∀ (Θ : Type) [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
  (U P : Θ → ℕ → ℝ),
Measurable U → Measurable P →
(∀ θ i, 0 < U θ i ∧ U θ i < 1) →
(∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
 (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, (1-(1-t i)^2)) →
(∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
 ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j)) →

let Y := ℕ → ℝ
let ranks := fun l (σ : Equiv.Perm (X l)) (i : ℕ) =>
 let above := fun k : ℕ => ∑ x : X l, if k ≤ len σ x then (1:ℝ)/len σ x else 0
 ((((Finset.range (V l+1)).filter (fun k => (i:ℝ) < above k)).sup id : ℕ):ℝ)/V l
let sort := fun (x : Y) (n : ℕ) => sSup {t : ℝ | 0 < t ∧
 ∃ e : Fin (n+1) → ℕ, Function.Injective e ∧ ∀ i, t ≤ x (e i)}

let kernel := fun (f : Y → ℝ) (x : Y) =>
 f x + ∑' i : ℕ, ∑' j : ℕ, x i*x j*(if i = j then
  (∫ t in (0:ℝ)..1, f (sort (fun k => if k = 0 then t*x i else if k-1 = i then (1-t)*x i else x (k-1)))) - f x
  else (f (sort (fun k => if k = i then x i+x j else if k = j then 0 else x k))-f x)/2)
∀ T : ℝ, 0 < T → ∀ F : (ℝ → Y) → ℝ, (∀ p, |F p| ≤ 1) →
(∀ p q (φ : ℝ ≃o ℝ) (u : ℝ), 0 ≤ u → φ 0 = 0 → φ T = T →
 (∀ t ∈ Set.Icc (0:ℝ) T, |φ t-t| ≤ u ∧ ∀ i, |p t i-q (φ t) i| ≤ u) →
 |F p-F q| ≤ u) →
let path := fun (n : ℕ) (t : Fin n → ℝ) (z : List Y) => fun u : ℝ =>
 (z[((Finset.univ.filter (fun i => t i ≤ u)).card)]?).getD 0
let box := fun n => Set.Icc (0:Fin n → ℝ) (fun _ => T)
let ideal := fun (x : Y) =>
 Real.exp (-a*T) * ∑' n : ℕ, (a^n/(n.factorial:ℝ)) *
 ∫ t in box n,
  let go := fun (h : List Y → Y → ℝ) (p : List Y) (z : Y) => kernel (h (p ++ [z])) z
  (go^[n] (fun p z => F (path n t (p ++ [z])))) [] x
let D := fun l => 3*B l*V l/2
let Z := fun l => List (E l × ℝ)
let perm := fun l (w : Z l) =>
 ((List.insertionSort (fun a b => decide (a.2 ≤ b.2)) w).map
  (fun a => Equiv.swap a.1.1 (tip a.1))).reverse.prod
let rank := fun l (w : Z l) (i : ℕ) => ranks l (perm l w) i/η
let cnt := fun l (w : Z l) => ∑ x : X l, (1:ℝ)/len (perm l w) x
let start := fun l (f : Z l → ℝ) =>
 (∑' n : ℕ, (1/2:ℝ)^n/(n.factorial:ℝ) * ∑ e : Fin n → E l,
  ∫ t in Set.Icc (0:Fin n → ℝ) (fun _ => B l),
    let w := List.ofFn (fun i => (e i,t i))
    wt 0 (perm l w)*f w) / tot l (B l) (wt 0)
let act := fun l (w : Z l) =>
 let jump := fun (v : Z l) (next : Z l → ℝ) =>
  ((∑ e : E l, ∫ b in (0:ℝ)..B l, let z := (e,b)::v
     (if cnt l v < cnt l z then (2:ℝ)^α else (2:ℝ)^(-α))*next z)/2 +
   (∑ i : Fin v.length, let z := v.eraseIdx i.val
     (if cnt l v < cnt l z then (2:ℝ)^(1-α) else (2:ℝ)^(α-1))*next z))/D l
 let rate := fun v => jump v (fun _ => 1)
 let base := fun (u : ℝ) (v : Z l) (q : ℝ → Y) => Real.exp (-(T-u)*rate v)*F q
 let go := fun (h : ℝ → Z l → (ℝ → Y) → ℝ) (u : ℝ) (v : Z l) (q : ℝ → Y) =>
  ∫ t in u..T, Real.exp (-(t-u)*rate v) *
   jump v (fun z => h t z (fun s => if s < t then q s else rank l z))
 ∑' n : ℕ, (go^[n] base) 0 w (fun _ => rank l w)
Filter.Tendsto (fun j => start (side j) (act (side j)))
 Filter.atTop (nhds (∫ θ, ideal (P θ) ∂ν)))) := by
  classical
  intro X E V tip net len wt tot av R β hβ har B side η lam α hα a
    Θ msΘ ν hν U P hU hP hU01 hUlaw hPord Y ranks sort kernel T hT F hFb hFJ
    path box ideal D Z perm rank cnt start act
  exact FerroBridge.main_bridge_window β hβ har α hα Θ ν U P hU hP hU01 hUlaw hPord T hT F hFb hFJ
