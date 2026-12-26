import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.GridCalc

/-
Routing and pricing for the bit grid, GridProof.
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/Speed/Assemble/GridProof.lean.
-/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

/-!
# Pricing a spliced grid
-/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open scoped Classical

open RadixWire

namespace Splice
-- large instance terms with `Hidden`

variable {c : Scale} {s : Stage c}

/-- Segment allowance for one line (both terminal checks and hiding) -/
def net (s : Stage c) : ℝ :=
  (2 * s.L + 2 * slack s - (radius s : ℝ)) * s.src.B

/-- Cancellation and absorption: cell base includes catalyst credit;
the sum of line allowances includes minus this credit summed over cells. -/
lemma net_sufficient (s : Stage c) :
    (∑ _ : Line s, net s) + ↑(Nat.card s.Pos * s.cellBase) ≤ (s.gridBase : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    Nat.card_prod, Nat.card_fin, s.card_pos, nsmul_eq_mul]
  let cost := (2 * c.k * (s.cells * s.src.B)) * s.L +
    (256 * radixExtra * (s.cells * s.src.volume) +
     2 * slack s * s.cells * c.k * s.src.B)
  have h : cost ≤ s.gridBase := by
    have hk : c.k ≤ c.r := by rw [c.r_eq]; exact c.factor_k
    have le : slack s * c.k ≤ s.src.G :=
      (Nat.mul_le_mul_left _ hk).trans (Nat.div_mul_le_self _ _)
    have b := Nat.mul_le_mul_left s.cells (Nat.mul_le_mul_right s.src.B le)
    change _ ≤ s.cells * s.src.volume at b
    unfold cost Stage.gridBase
    rw [show 2 * slack s * s.cells * c.k * s.src.B =
      2 * (s.cells * (slack s * c.k * s.src.B)) by ring]
    refine Nat.add_le_add le_rfl ?_
    unfold radixExtra
    rw [shield_eq]
    omega
  refine le_trans (le_of_eq ?_) ((Nat.cast_le (α := ℝ)).mpr h)
  unfold cost net radius Stage.cellBase
  push_cast
  ring

variable (π : c.Partition) {r : Rep s.src} (e : Cell s r)

section
variable (cmd : s.Pos → Command s.src r.key) (z : c.Tick → c.Setting)

lemma link_price (l : Line s) :
    PaidV3 ((s.farView π).prod (hidden s))
      (fun p => link π (gather cmd z p.1) p.2 l)
      (net s - tailFee l) := by
  have terminal (t : TipV3 c.k) : ((s.farView π).prod (hidden s)).Has (s.terminal t)
      (fun p => input π (gather cmd z p.1) l.1 t) :=
    fun _ _ rel => input_read π cmd z l.1 t rel.1
  have u := paidEq _ (center l.1) (v := fun p => (p.2 l).1) (terminal (friend l))
    (fun _ _ rel => (rel.2 l).1 rfl)
  have v := paidEq _ _ (v := fun p => (p.2 l).2 (Fin.last s.Q)) (terminal (other l))
    (fun _ _ rel => edge_read l _ rel.2)
  refine ((u.mul v).congr (fun p => ?_)).mono ?_
  · simp [link, apply_ite (fun d : SignType => (d : ℚ))]
  · rw [bits, ← add_mul]
    refine (mul_le_mul_of_nonneg_right (add_le_add (friend_bound l) (other_bound l))
      (Nat.cast_nonneg _)).trans ?_
    unfold net tailFee
    exact le_of_eq (by ring)

set_option synthInstance.maxSize 512 in
lemma price (d : s.Descriptor) :
    PaidV3 (s.farView π) (fun x => coeff π e d (gather cmd z x))
      (s.gridBase + fee c s.dst.hop (aggregate d)) := by
  have hs : PaidV3 ((s.farView π).prod (hidden s))
      (fun p => check π (gather cmd z p.1) p.2)
      (∑ l : Line s, (net s - tailFee l)) :=
    (PaidV3.prod (link_price π cmd z)).congr (fun p => (cast_sign_prod _ _).symm)
  have hc (a : s.Pos) : PaidV3 ((s.farView π).prod (hidden s))
      (fun p => e.coeff (d a) (image π (gather cmd z p.1) p.2 a))
      (s.cellBase + fee c s.dst.hop (d a)) := by
    have h := (e.price (d a)).place (center a) 1 one_pos
    simp only [one_smul, one_mul] at h
    exact h.pull _ (cell_read π cmd z a)
  refine ((hide s).sum (hs.mul (PaidV3.prod hc))).mono ?_
  rw [sum_quote, Finset.sum_sub_distrib, add_right_comm, sub_add_cancel, ← add_assoc]
  exact add_le_add (net_sufficient s) le_rfl

end

set_option synthInstance.maxSize 512 in
/-- Grid substitution from cell substitution -/
def spliced : Spliced π s r where
  coeff := coeff π e
  contract := contract π e
  price d cmd z := price π e cmd z d
  bank := { α := Guess e }
  small := small e
  run := run π e
  gates := gates π e
  spec := spec π e
  visited := visited π e

end Splice
end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
