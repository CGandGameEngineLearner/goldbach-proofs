import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.GridBudget

/-
Routing and pricing for the bit grid, GridCalc.
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/Speed/Assemble/GridCalc.lean.
-/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

/-!
# Grid coefficients, contract and hardware
-/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open RadixWire

lemma marked_sign {α σ : Type} [Bus α] [Finite (Bus.Pin α)] {D : Deck σ}
    {a b : σ → α} (h : Cost D a 0) (g : Cost D b 0) :
    Cost D (fun s => if a s = b s then (1 : SignType) else 0)
      (2 * width α + 8) := by
  have v := ((h.pair g).map Gates.eq_pin).itePin (Cost.const _ (1 : SignType)) (Cost.const _ 0)
  exact v.le (by rw [widthSign]; omega)

namespace Splice

-- large instance terms with `Hidden`

variable {c : Scale} (π : c.Partition) {s : Stage c} {r : Rep s.src}
  (e : Cell s r)

set_option synthInstance.maxSize 512 in
/-- Grid coefficient: cell coefficients wired via segment variables,
checking at terminals. -/
def coeff (d : s.Descriptor) (y : s.GridInput r) : ℚ :=
  ∑ h : Hidden s, check π y h * ∏ a, e.coeff (d a) (image π y h a)

set_option synthInstance.maxSize 512 in
lemma contract (y : s.GridInput r) :
    Contract c s.gridMass aggregate (fun d => coeff π e d y) (∏ a, r.block (y a)) := by
  rw [← collapse π y]
  exact Contract.sum (fun h =>
    (Contract.pi (fun a => e.contract (image π y h a))).sign _)
    (le_trans (Nat.add_le_add_right (logBank (Hidden s)) _) (grid_budget s _ le_rfl))

abbrev Guess := Hidden s × (s.Pos → e.bank.α)

lemma small : width (Guess e) ≤ s.gridMass := by
  unfold Guess
  rw [width_prod, width_fun s.Pos e.bank.α]
  exact grid_budget s _ e.small

/-- Include segment variables in guesses -/
def run (p : s.Descriptor × s.GridInput r × Guess e) :
    Finish s.focus.b s.focus.w s.GridWire :=
  combine (check π p.2.1 p.2.2.1)
    (fun a => e.run (p.1 a, image π p.2.1 p.2.2.1 a, p.2.2.2 a))

variable {σ : Type} {D : Deck σ} {v : σ → s.GridInput r} {h : σ → Hidden s}

lemma check_free (a : Cost D v 0) (b : Cost D h 0) :
    Cost D (fun x => check π (v x) (h x))
      (Nat.card (Line s) * (4 * s.src.B + 20) + 4 * (Finset.univ : Finset (Line s)).card) := by
  have each : Cost D (fun x => link π (v x) (h x)) (Nat.card (Line s) * (4 * s.src.B + 20)) := by
    apply Cost.piConst
    intro l
    have lead (t : TipV3 c.k) : Cost D (fun x => input π (v x) l.1 t) 0 := by
      apply Cost.piZero
      intro u
      exact (((((a.eval l.1).snd.eval u.1).snd.eval
        (π.symm (t, u.2.1), u.2.2.1))).eval u.2.2.2)
    have left := marked_sign (lead (friend l)) (b.eval l).fst
    have right := marked_sign (lead (other l)) ((b.eval l).snd.eval (Fin.last s.Q))
    refine (((left.pair right).map multiply_signs).congr ?_).le ?_
    · intro x
      dsimp only [link]
      split_ifs <;> rfl
    · rw [widthBundle]
      omega
  exact each.map (product_signs Finset.univ)

lemma image_free (a : Cost D v 0) (b : Cost D h 0) (j : s.Pos) :
    Cost D (fun x => image π (v x) (h x) j) 0 := by
  have out (t : TipV3 c.k) : Cost D (fun x => output (h x) j t) 0 := by
    by_cases c : t.1 = (j t.2).1
    · simp only [output, ite_eq_left c]
      exact (b.eval (j, t.2)).fst
    · simp only [output, ite_eq_right c]
      exact (b.eval (j, t.2)).snd.eval 0
  have g : Cost D (fun x => ports (h x) j) 0 :=
    Cost.piZero fun t => Cost.piZero fun q =>
      (b.eval (across j t.2 q, t.2)).snd.eval (edgeIndex j t)
  have f : Cost D (fun x => (image π (v x) (h x) j).1) 0 := by
    refine (a.eval j).fst.pair (Cost.piZero fun u => ?_)
    refine ((a.eval j).snd.eval u).fst.pair (Cost.piZero fun i => Cost.piZero fun k => ?_)
    exact (out (π i.1).1).eval (u, (π i.1).2, i.2, k)
  exact f.pair g

lemma gates : Gates (run π e) s.gridCost := by
  let X := s.Descriptor × s.GridInput r × Guess e
  let x := Cost.own X
  have a := check_free π x.snd.fst x.snd.snd.fst
  have g : Cost (.own X) (fun p j => e.run
      (p.1 j, image π p.2.1 p.2.2.1 j, p.2.2.2 j)) (Nat.card s.Pos * s.cellCost) := by
    apply Cost.piConst
    intro j
    have y := image_free π x.snd.fst x.snd.snd.fst j
    exact (((x.fst.eval j).pair (y.pair (x.snd.snd.snd.eval j))).map e.gates).le (by omega)
  exact ((a.pair g).map combine_gates).le (totalCost s)

set_option synthInstance.maxSize 512 in
lemma spec (d : s.Descriptor) (y : s.GridInput r) :
    coeff π e d y = ∑ g, weight (run π e (d, y, g)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp_rw [e.spec]
  exact (sum_weight_combine _ (fun a u => e.run (d a, image π y h a, u))).symm

lemma visited (d : s.Descriptor) (y : s.GridInput r) (g : Guess e)
    (nz : weight (run π e (d, y, g)) ≠ 0) :
    visits (run π e (d, y, g)) ≤ (aggregate d).room.val :=
  visits_combine_le _ _ (fun a => (d a).room.val)
    (fun _ => e.visited _ _ _) nz

end Splice
end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
