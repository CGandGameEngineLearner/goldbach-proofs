import Mathlib
import Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.MassAndArcs7

/-
Proof of Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.
Adapted from EDGE-Public (quantum-ferromagnets-cycles-diffusion V01, commit
966754083afb10833d85582cd4d2590ecd8db476).
-/

theorem Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments : (by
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

0 < m →
let evenL := fun j : ℕ => 2*j+1
(Filter.Tendsto (fun j => let l := evenL j
 av l β 0 (fun σ => (∑ x, (len σ x:ℝ))/(V l:ℝ)^2)) Filter.atTop (nhds ((2*m)^2/3))) →

let Z := Fin 3 → ℤ
let modL := fun (l : ℕ) (x : Z) (i : Fin 3) => (x i : ZMod (l+3))
let same := fun {l : ℕ} (σ : Equiv.Perm (X l)) (x y : X l) => ∃ j : ℕ, (σ^j) x = y
let rad := fun x : Z => Real.sqrt (∑ i, (x i:ℝ)^2)

∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
 Filter.Tendsto (fun j => let l := evenL j
 av l β 0 (fun σ => (∑ x, ∑ y, if same σ x y then (0:ℝ)
  else (len σ x:ℝ)^(p-1)*(len σ y:ℝ)^(q-1))/(V l:ℝ)^(p+q)))
 Filter.atTop (nhds ((2*m)^(p+q)*4*(p-1).factorial*(q-1).factorial/(p+q+1).factorial)))) := by
  classical
  dsimp only
  intro β m hβ hm hm_pos hsat p q hp hq
  have hm' : FerroODCM.mag β m := hm
  have hsat' : Filter.Tendsto (fun j : ℕ => FerroODCM.av (2 * j + 1) β 0
      (fun σ => (∑ x : FerroODCM.Tor (2 * j + 1), (FerroODCM.len σ x : ℝ)) / (FerroODCM.Vol (2 * j + 1) : ℝ) ^ 2))
      Filter.atTop (nhds ((2 * m) ^ 2 / 3)) := hsat
  have hmain := FerroODCM.ordered_distinct_cycle_moments β m hβ hm' hm_pos hsat' p q hp hq
  have hlim : (2 * m) ^ (p + q) *
      (4 * ((p - 1).factorial : ℝ) * ((q - 1).factorial : ℝ) / ((p + q + 1).factorial : ℝ)) =
      (2 * m) ^ (p + q) * 4 * ((p - 1).factorial : ℝ) * ((q - 1).factorial : ℝ) /
      ((p + q + 1).factorial : ℝ) := by ring
  rw [hlim] at hmain
  have hmain' : Filter.Tendsto (fun j : ℕ => FerroODCM.av (2 * j + 1) β 0
      (fun σ : Equiv.Perm (FerroODCM.Tor (2 * j + 1)) =>
        (∑ x : FerroODCM.Tor (2 * j + 1), ∑ y : FerroODCM.Tor (2 * j + 1),
          if ∃ k : ℕ, (σ ^ k) x = y then (0 : ℝ)
          else (FerroODCM.len σ x : ℝ) ^ (p - 1) * (FerroODCM.len σ y : ℝ) ^ (q - 1)) /
        (FerroODCM.Vol (2 * j + 1) : ℝ) ^ (p + q)))
      Filter.atTop
      (nhds ((2 * m) ^ (p + q) * 4 * ((p - 1).factorial : ℝ) * ((q - 1).factorial : ℝ) /
        ((p + q + 1).factorial : ℝ))) := by
    refine hmain.congr fun j => ?_
    refine congrArg (FerroODCM.av (2 * j + 1) β 0) ?_
    funext σ
    refine congrArg (· / (FerroODCM.Vol (2 * j + 1) : ℝ) ^ (p + q)) ?_
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hs : σ.SameCycle x y
    · rw [ite_eq_left hs, ite_eq_left (FerroODCM.sameCycle_exists_nat σ x y hs)]
    · rw [ite_eq_right hs, ite_eq_right (fun ⟨k, hk⟩ => hs ⟨k, by simp [hk]⟩)]
  exact hmain'
