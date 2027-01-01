import Mathlib
import Conjectures.EdgePublic.FerroFixedLengthConcentration.Finish
import Conjectures.EdgePublic.FerroFixedLengthConcentration.Result

theorem Conjectures.EdgePublic.FerroFixedLengthConcentration : (by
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

∀ β ε : ℝ, 0 < β → 0 < ε → ∀ k : ℕ, 1 ≤ k →
 ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ l ≥ N, ∀ a : X l → ℝ, (∀ x, |a x| ≤ 1) →
 let p := av l β 0 (fun σ => if k < len σ 0 then 1 else 0)
 av l β 0 (fun σ => if ε*(V l:ℝ) < |∑ x, a x*((if k < len σ x then 1 else 0)-p)|
  then 1 else 0) ≤ Real.exp (-c*V l))) := by
  classical
  intro X E V tip net len wt tot av β ε hb he k _hk
  have hw (l : ℕ) (t : ℝ) : @wt l t = FTOD.weight (A := FTOD.X l) t := by
    funext σ
    exact FTOD.raw_weight l t σ
  have hav (l : ℕ) (f : Equiv.Perm (X l) → ℝ) : av l β 0 f = FTOD.av l β f := by
    unfold av
    simp only [hw]
    rfl
  have hl (l : ℕ) (σ : Equiv.Perm (X l)) (x : X l) :
      (if k < len σ x then (1:ℝ) else 0) = FTOD.FLC.long k σ x := by
    have hh : k < Function.minimalPeriod σ x ↔ FTOD.Alive σ x k := by
      refine ⟨fun h j hj hj' hjj => ?_,FTOD.alive_lt⟩
      rw [Equiv.Perm.coe_pow] at hjj
      exact h.not_ge ((Function.IsPeriodicPt.minimalPeriod_le hj hjj).trans hj')
    rw [show len σ x = Function.minimalPeriod σ x from FTOD.head_period l σ x,
      FTOD.FLC.long]
    exact if_congr hh rfl rfl
  simp only [hav,hl]
  exact FTOD.FLC.result k (FTOD.FLC.cost_done k) hb he
