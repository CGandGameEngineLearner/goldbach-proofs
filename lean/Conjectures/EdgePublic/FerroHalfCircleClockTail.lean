import Mathlib
import Conjectures.EdgePublic.FerroHalfCircleClockTail.Result
import Conjectures.EdgePublic.FerroHalfCircleClockTail.EndResult

theorem Conjectures.EdgePublic.FerroHalfCircleClockTail : (by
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

let slab := fun (l : ℕ) (β h : ℝ) (F : Finset (E l) → ℝ) =>
 ∑' k : ℕ × ℕ, (β/4)^(k.1+k.2)/((k.1.factorial:ℝ)*k.2.factorial) *
 (∑ e : Fin k.1 → E l, ∑ f : Fin k.2 → E l,
  wt h ((net e).trans (net f))*F (Finset.univ.image e))

∀ β ε : ℝ, 0 < β → 0 < ε → ∀ b h : ℕ → ℝ,
 (∀ l, 0 < b l) → Filter.Tendsto b Filter.atTop (nhds β) → Filter.Tendsto h Filter.atTop (nhds 0) →
 ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ l ≥ N, ∀ a : X l → ℝ, (∀ x, |a x| ≤ 1) →
 let T := slab l (b l) (h l)
 let Z := T (fun _ => 1)
 let u := T (fun s => if (0,0) ∈ s then 1 else 0)/Z
 T (fun s => if ε*(V l:ℝ) < |∑ x, a x*((if (x,0) ∈ s then 1 else 0)-u)|
  then 1 else 0)/Z ≤ Real.exp (-c*V l))) := by
  classical
  intro X E V tip net len wt tot av slab β ε hb he b h hpos hB hh
  have hw (l : ℕ) (t : ℝ) : @wt l t = FTOD.weight (A := FTOD.X l) t := by
    funext σ
    exact FTOD.raw_weight l t σ
  have ht (l : ℕ) (t u : ℝ) (f : Finset (E l) → ℝ) :
      slab l t u f = FTOD.HC.slab l t u f := by
    unfold slab FTOD.HC.slab
    simp only [hw]
    rfl
  simp only [ht]
  exact FTOD.HC.Final.hit_tail FTOD.HC.cost_done hb he b h hpos hB hh
