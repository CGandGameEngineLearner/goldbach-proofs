import Mathlib
import Conjectures.EdgePublic.FerroTrueOrbitDensity.Install
import Conjectures.EdgePublic.FerroTrueOrbitDensity.PlainResult

theorem Conjectures.EdgePublic.FerroTrueOrbitDensity : (by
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

let press := fun β h : ℝ => fun l : ℕ =>
 Real.log (tot l β (wt h))/(V l:ℝ)-3*β/2
let mag := fun β m : ℝ => ∃ P : ℝ → ℝ,
 (∀ h, Filter.Tendsto (press β h) Filter.atTop (nhds (P h))) ∧
 (∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h < d → |(P h-P 0)/h-m| < ε)

∀ β m : ℝ, 0 < β → mag β m →

let Z := Fin 3 → ℤ
let modL := fun (l : ℕ) (x : Z) (i : Fin 3) => (x i : ZMod (l+3))
let same := fun {l : ℕ} (σ : Equiv.Perm (X l)) (x y : X l) => ∃ j : ℕ, (σ^j) x = y
let rad := fun x : Z => Real.sqrt (∑ i, (x i:ℝ)^2)

∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
 (π : Ω → Equiv.Perm Z), (∀ x y, MeasurableSet {ω | π ω x = y}) →
 (∀ (B : Finset Z) (f : Z → Z), Filter.Tendsto (fun l => av l β 0
  (fun σ => if ∀ x ∈ B, σ (modL l x) = modL l (f x) then 1 else 0))
  Filter.atTop (nhds (μ {ω | ∀ x ∈ B, π ω x = f x}).toReal)) →
let H := {ω | ∀ j : ℕ, 0 < j → (π ω^j) 0 ≠ 0}
let Xn := fun (ω : Ω) (j : ℕ) => (π ω^j) 0

(μ H).toReal = 2*m ∧
 μ {ω | ¬ Filter.Tendsto (fun r : ℕ =>
  ((Finset.univ.filter (fun x : Fin 3 → Fin (r+1) =>
    let z : Z := fun i => (x i).val
    ∀ j : ℕ, 0 < j → (π ω^j) z ≠ z)).card:ℝ)/((r:ℝ)+1)^3)
   Filter.atTop (nhds (2*m))} = 0)) := by
  classical
  intro X E V tip net len wt tot av press mag β m hb hg Z modL same rad Ω inst μ prob π hm hc H Xn
  have hw (l : ℕ) (h : ℝ) : @wt l h = FTOD.weight (A := FTOD.X l) h := by
    funext σ
    exact FTOD.raw_weight l h σ
  have ht (l : ℕ) (f : Equiv.Perm (X l) → ℝ) : tot l β f = FTOD.total l β f := by
    rfl
  have hmag : FTOD.Mag β m := by
    obtain ⟨P,hP,hS⟩ := hg
    refine ⟨P,fun h => (hP h).congr fun l => ?_,hS⟩
    simp only [press,ht,hw]
    rfl
  have hcy : FTOD.Cyl μ π β := by
    intro B f
    refine (hc B f).congr fun l => ?_
    simp only [av,ht,hw]
    rfl
  exact FTOD.Patch.density_of_choice μ π FTOD.Axis.plainComparison
    (FTOD.Patch.realizable_positive hb) hb hmag hm hcy
