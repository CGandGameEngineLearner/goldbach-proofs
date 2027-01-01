import Conjectures.EdgePublic.FerroDisjointBlockDeficit.LowerKernel

noncomputable section
namespace FTOD.EndWindow.Last
open Finset Equiv Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator

theorem evolve_read {U E I A : Type} [Fintype U] [Fintype A] [DecidableEq A] [Fintype I]
    (d : E → U → U) (B : Finset E) (e : I → E)
    (henum : ∀ f : E → ℝ, (∑ i ∈ B, f i) = ∑ i : I, f (e i))
    (τ : I → Perm A) (t : ℝ) (F : U → ℝ) (G : Perm A → ℝ) (R : U → Perm A → Prop)
    (hR : ∀ x y, R x y → F x = G y)
    (hd : ∀ i x y, R x y → R (d (e i) x) (y * τ i))
    (z : U) (hz : R z 1) :
    evolve d B t F z = FSM.totf τ t G := by
  have h (n : ℕ) (x : U) (y : Perm A) (hxy : R x y) :
      (gen d B ^ n *ᵥ F) x = ∑ p : Fin n → I, G (y * FSM.net τ p) := by
    induction n generalizing x y with
    | zero => simpa [FSM.net] using hR x y hxy
    | succ n ih =>
      rw [gen_succ, henum, ← (Fin.snocEquiv (fun _ : Fin (n+1) => I)).sum_comp,
        Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      rw [ih _ _ (hd i x y hxy)]
      exact sum_congr rfl fun p _ => by rw [FSM.snoc, mul_assoc]
  rw [evolve_series]
  simp only [FSM.totf, h _ z 1 hz, one_mul]

variable {l : ℕ} {B G : Finset (X l)} {q N : ℕ} {C : ℝ}
abbrev State (l : ℕ) (G : Finset (X l)) :=
  Perm (X l) × (↥G → Option (Perm (X l)))

def fresh (G : Finset (X l)) : State l G := (1, fun _ => some 1)

variable (P : Expansion B G q C N)

def advance (e : Patch.Bonds l) (x : State l G) : State l G :=
  (x.1 * tau l e, fun j => if e ∈ P.inside j then (x.2 j).map (· * tau l e)
    else if e ∈ Patch.touch (Axis.slide B j.val) then none else x.2 j)

theorem advance_out (j : ↥G) {e : Patch.Bonds l}
    (he : e ∉ Patch.touch (Axis.slide B j.val)) (x : State l G) :
    (advance P e x).2 j = x.2 j := by
  have hne : e ∉ P.inside j := fun h => he (P.sub j h)
  simp [advance, he, hne]

theorem advance_in (j : ↥G) {e : Patch.Bonds l}
    (he : e ∈ P.inside j) (x : State l G) :
    (advance P e x).2 j = (x.2 j).map (· * tau l e) := by
  simp [advance, he]

theorem advance_other (j k : ↥G) (hne : j ≠ k) {e : Patch.Bonds l}
    (he : e ∈ P.inside j) (x : State l G) :
    (advance P e x).2 k = x.2 k :=
  advance_out P k (disjoint_left.mp (P.sep j k hne) he) x

theorem advance_commute (j : ↥G) {e d : Patch.Bonds l}
    (he : e ∈ P.inside j) (hd : d ∉ Patch.touch (Axis.slide B j.val)) :
    Function.Commute (advance P d) (advance P e) := by
  intro x
  apply Prod.ext
  · change x.1 * tau l e * tau l d = x.1 * tau l d * tau l e
    rw [mul_assoc, mul_assoc, (P.move j e he d hd).eq]
  · funext k
    by_cases h : j = k
    · subst k
      rw [advance_out P j hd, advance_in P j he, advance_in P j he, advance_out P j hd]
    rw [advance_other P j k h he]
    have hk := advance_other P j k h he x
    change (if d ∈ P.inside k then ((advance P e x).2 k).map (· * tau l d)
      else if d ∈ Patch.touch (Axis.slide B k.val) then none else (advance P e x).2 k) = _
    rw [hk]
    rfl

theorem advance_dead {e : Patch.Bonds l} {x : State l G} {j : ↥G}
    (h : x.2 j = none) : (advance P e x).2 j = none := by
  simp [advance, h]

end FTOD.EndWindow.Last
