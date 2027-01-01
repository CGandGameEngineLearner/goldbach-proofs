import Mathlib
import Conjectures.EdgePublic.FerroCycleDensityMagnetization.CylFinish
import Conjectures.EdgePublic.FerroCycleDensityMagnetization.Result

theorem Conjectures.EdgePublic.FerroCycleDensityMagnetization : (by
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

let frac := fun {l : ℕ} (k : ℕ) (σ : Equiv.Perm (X l)) =>
 ((Finset.univ.filter (fun x => k < len σ x)).card:ℝ)/V l

∃ p : ℕ → ℝ, (∀ k, Filter.Tendsto (fun l => av l β 0 (frac k)) Filter.atTop (nhds (p k))) ∧
 Filter.Tendsto p Filter.atTop (nhds (2*m)))) := by
  classical
  intro X E V tip net len wt tot av press mag β m hb hg frac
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
  have hf (l k : ℕ) : @frac l k = FTOD.CD.frac l k := by
    funext σ
    exact FTOD.CD.raw_frac l k σ
  obtain ⟨p,hp,hi⟩ := FTOD.CD.conclusion hb hmag (FTOD.CD.static_limit hb hmag)
  refine ⟨p,fun k => (hp k).congr fun l => ?_,hi⟩
  simp only [av,ht,hw,hf]
  rfl
