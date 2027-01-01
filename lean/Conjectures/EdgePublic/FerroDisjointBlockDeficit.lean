import Mathlib
import Conjectures.EdgePublic.FerroDisjointBlockDeficit.Floor

theorem Conjectures.EdgePublic.FerroDisjointBlockDeficit : (by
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

∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε →
 ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ l ≥ N, ∀ R : ℕ, N ≤ R → R ≤ l+3 →
 ∀ (n : ℕ) (u : Fin n → X l),
 let B := fun i => (Finset.univ : Finset (Fin 3 → Fin R)).image
  (fun x j => u i j + ((x j).val:ZMod (l+3)))
 (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
 av l β 0 (fun σ => if ∀ i, (((B i).filter (fun x => k < len σ x)).card:ℝ) <
  (2*m-ε)*(R:ℝ)^3 then 1 else 0) ≤ Real.exp (-c*n*(R:ℝ)^3))) := by
  classical
  intro X E V tip net len wt tot av press mag β m hb hg k hk ε he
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
  have hbound := FTOD.EndWindow.magnet_floor hb hmag k
  obtain ⟨c,N,hc,htail⟩ := FTOD.EndWindow.endgame hb k hbound ε he
  refine ⟨c,N,hc,?_⟩
  intro l hl R hr hrl n u B hd
  simp only [av,ht,hw]
  exact htail l hl R hr hrl n u hd
