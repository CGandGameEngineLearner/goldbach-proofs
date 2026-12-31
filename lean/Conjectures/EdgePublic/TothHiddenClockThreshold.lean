import Mathlib
import Conjectures.EdgePublic.TothHiddenClockThreshold.Forward
import Conjectures.EdgePublic.TothHiddenClockThreshold.Nec
import Conjectures.EdgePublic.TothHiddenClockThreshold.Static

open Hide801 Filter
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open WindowParamsQ31

theorem Conjectures.EdgePublic.TothHiddenClockThreshold : (by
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

∀ (Θ : Type) [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
  (U P : Θ → ℕ → ℝ),
Measurable U → Measurable P →
(∀ θ i, 0 < U θ i ∧ U θ i < 1) →
(∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
 (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i) →
(∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
 ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j)) →

∀ (W0 : Type) [MeasurableSpace W0] (ρ : MeasureTheory.Measure W0) [MeasureTheory.IsProbabilityMeasure ρ]
 (N : ℕ → W0 → ℕ) (e : ∀ l, W0 → ℕ → E l) (t : ℕ → W0 → ℕ → ℝ),
let num := fun l w (u : E l) (A : Set ℝ) =>
 ((Finset.range (N l w)).filter (fun k => e l w k = u ∧ t l w k ∈ A)).card
(∀ l w k, k < N l w → 0 < t l w k ∧ t l w k ≤ β ∧
 (∀ j, j < k → t l w j < t l w k)) →
(∀ l u A, MeasurableSet A → Measurable (fun w => num l w u A)) →
(∀ l n (u : Fin n → E l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
 (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 β) →
 (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
 (ρ {w | ∀ i, num l w (u i) (A i) = k i}).toReal =
 ∏ i, let v := (MeasureTheory.volume (A i)).toReal;
       Real.exp (-v)*v^(k i)/((k i).factorial:ℝ)) →
let run := fun l w n =>
 ((List.range n).map (fun j => step l (e l w j))).reverse.prod
let endp := fun l w => run l w (N l w)

∀ B : ∀ l, E l → Set ℝ, (∀ l u, MeasurableSet (B l u) ∧ B l u ⊆ Set.Ioc 0 β) →
let vol := fun l => ∑ u : E l, (MeasureTheory.volume (B l u)).toReal
let visible := fun l w w' => ∀ u A, MeasurableSet A →
 num l w u (A \ B l u) = num l w' u (A \ B l u)

(Filter.Tendsto vol Filter.atTop Filter.atTop ↔
 (∀ f : (ℕ → ℝ) → ℝ, Continuous f → (∀ x, |f x| ≤ 1) →
 ∀ (k : ℕ → ℕ) (u : ∀ l, Fin (k l) → E l) (A : ∀ l, Fin (k l) → Set ℝ), (∀ l j, MeasurableSet (A l j)) →
∀ g : ℕ → W0 → ℝ, (∀ l, Measurable (g l) ∧ ∀ w, |g l w| ≤ 1) →
 (∀ l w v, (∀ j, num l w (u l j) (A l j \ B l (u l j)) = num l v (u l j) (A l j \ B l (u l j))) → g l w = g l v) →
 Filter.Tendsto (fun l => ∫ w, g l w*(f (ranks l (endp l w))-
    ∫ θ, f (fun i => η*P θ i) ∂ν) ∂ρ) Filter.atTop (nhds 0))))) := by
  classical
  intro d hd
  obtain ⟨b₁,h₁,stat⟩ := static_law d hd
  obtain ⟨b₂,_,hw⟩ := exists_window_params_spec hd
  obtain ⟨b₃,_,hitS⟩ := Mark783.hits hd
  obtain ⟨b₄,_,dec⟩ := decay_exists hd
  refine ⟨max (max b₁ b₂) (max b₃ b₄),h₁.trans_le
    ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro β hb
  obtain ⟨hb',hb''⟩ := max_le_iff.mp hb
  obtain ⟨h₁β,h₂β⟩ := max_le_iff.mp hb'
  obtain ⟨h₃β,h₄β⟩ := max_le_iff.mp hb''
  have hβ : 0 < β := by linarith only [h₁,h₁β]
  obtain ⟨D,c,N₀,_,_,_,spec⟩ := hw (M:=β+1) (by linarith only [h₂β])
  have sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β (β+1) D c :=
    (eventually_ge_atTop N₀).mono fun l hl => spec l β hl h₂β (by linarith)
  obtain ⟨C,_,hC⟩ := dec β h₄β
  intro X E tip touches Ω _ μ _ bells count hR hmeasure hpois quiet step π hπ hpath
    orbit hit free η X' E' V step' net avg len above ranks Θ _ ν _ U P hU hP hu hlaw hp
    W _ ρ _ N e t num htime hm hn run endp B hB vol visible
  obtain ⟨hη,hη1,hs⟩ := stat β h₁β Ω μ bells hR hmeasure hpois π hπ hpath
  have hL : ∀ l, Law β ρ (endp l) :=
    Usha409.marginal d hd β hβ Ω μ bells hR hmeasure hpois W ρ N e t htime hm hn
  have hnum : ∀ l, Usha409.countLaw β ρ (num l) := hn
  constructor
  · exact forward hd hβ (hitS β h₃β) sp hC hη.le hη1 hP hu hp
      (hs Θ ν U P hU hP hu hlaw hp) N e t htime hm hnum hL B hB
  · exact necessary (d:=d) (by omega) hβ hη hU hP hu hlaw hp ρ N e t htime hm hnum B hB
