import Conjectures.TriangleLogSaving.Gb04.Synth
import Conjectures.TriangleLogSaving.Gb04.Contacts

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace ReedK

open scoped Topology

-- Application of the signed translates to the three legal columns.
theorem transferColumn {N m : ℕ} {v : V} {U : USet} {t : Picks} (h : Ready N m v U t)
    {E : Finset ℕ}
    (hz : ∀ x ∈ wide v (board v U t), 1 ≤ x - S v ∧ x + S v < spanN v)
    (hl : ∀ x ∈ board v U t, ∀ d ∈ arms v, x+d ∈ mirror (spanN v) E)
    (W : Finset ℕ) (i : Fin 3)
    (hw : ∀ x ∈ E, (if x ∈ W then (1:ℝ) else 0) =
      panel (spanN v) v (board v U t) (up i) x) :
    let P := front (spanN v) (S v) (wide v (board v U t))
let one := fun (W : Finset ℕ) (x : ℕ) => if x ∈ W then (1:ℝ) else 0
let cv := fun (C : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) => ∑ j ∈ C, f j * g (z-j)
let ind := fun (A : Finset ℤ) (z : ℤ) => if z ∈ A then (1:ℝ) else 0
let Pz := P.image (fun x => (x:ℤ))
let Ez := E.image (fun x => (x:ℤ))
let ext := fun (w : ℕ → ℝ) (z : ℤ) => if z ∈ Ez then w z.toNat else 0
let rep := fun (w : ℕ → ℝ) (C : Finset ℤ) (f : ℤ → ℝ) =>
 ∀ z : ℤ, ext w z = cv C f (ind Pz) z
(∃ C v, rep (one W) C v) ∧ ∀ C u, rep (one W) C u →
   v.k ≤ (C.filter fun j => u j < 0).card := by
  intro P one cv ind Pz Ez ext rep
  let a : ℕ := ![4*v.k, 40*v.k, 400*v.k] i
  have ha : 2*v.k ≤ a := by fin_cases i <;> norm_num [a] <;> omega
  have he : Even a := by
    unfold a
    rw [Nat.even_iff]
    fin_cases i <;> norm_num <;> omega
  have hd : D v (up i) = (2*(a:ℤ)+1)*B v := by
    unfold D B
    congr 1
    fin_cases i <;> norm_num [a,ds,up] <;> ring
  have hn : (board v U t).Nonempty := insert_nonempty _ _
  exact synth (n:=spanN v) (ι:=Unit) (v:=v) (Z:=board v U t)
    hz h.ds hn (scatter h.toDry).2.1 hl v.k (fun _ => a) (fun _ => ha)
    (fun _ => he) (fun _ => up i) (fun _ => hd) (fun _ => 1) (by simp)
    (one W) (fun x hx => by simp only [Fintype.sum_unique,one_mul]; exact hw x hx)

end ReedK
