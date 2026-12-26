import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Compile
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.CheckCall

/-
Block assembly, Solve.
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/Speed/Assemble/Solve.lean.
-/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

/-!
# Small-height calls and signs by deterministic circuits
-/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open scoped Classical

variable {n w : ℕ}

def evalSign (q : Query n w) : SignType :=
  if (called q).Valid then 1 else 0

lemma evalSign_cast (q : Query n w) : (evalSign q : ℚ) = valid q := by
  simp [valid, Call.eval, evalSign, apply_ite (fun s : SignType => (s : ℚ))]

variable {c : Scale} (l : Level c)

/-- Use a bitonic sorting network at the last stage. -/
def settle (x : Finish l.n l.w (Fin l.calls)) : SignType :=
  x.1 * ∏ i, evalSign (x.2 i)

lemma settle_cast (x : Finish l.n l.w (Fin l.calls)) :
    (settle l x : ℚ) = weight x := by
  simp only [settle, SignType.coe_mul, cast_sign_prod, evalSign_cast, weight]

lemma evalSign_gates : Gates (@evalSign l.n l.w) (64 * (l.d ^ 2 * l.hop)) := by
  have base : Gates (@called l.n l.w) (4 * width (Call l.n l.w)) :=
    getDefault_gates (Call.idle l.n l.w)
  have check := base.map (ByOrder.check_gates (h := l.d) (w := l.w))
  have sign := check.itePin (Cost.const _ (1 : SignType)) (Cost.const _ 0)
  refine sign.le ?_
  rw [widthSign]
  have dw : l.d ≤ l.w := Nat.le_mul_of_pos_right _ (pow_pos c.s_pos _)
  have a : ByOrder.compareCost l.d l.w ≤ 17 * l.w := by
    have := l.w_pos
    unfold ByOrder.compareCost
    omega
  have p : l.d ^ 2 * (2 ^ l.d * ByOrder.compareCost l.d l.w) ≤ 17 * (l.d ^ 2 * l.hop) := by
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a)).trans_eq ?_
    change l.d ^ 2 * (l.n * (17 * l.w)) = 17 * (l.d ^ 2 * (l.n * l.w))
    ring
  have t : 2 ^ l.d * (l.d + l.w) ≤ 2 * l.hop := by
    refine (Nat.mul_le_mul_left _ (show l.d + l.w ≤ 2 * l.w by omega)).trans_eq ?_
    exact mul_left_comm _ _ _
  have u : l.hop ≤ l.d ^ 2 * l.hop := Nat.le_mul_of_pos_left _ (pow_pos l.d_pos _)
  have := l.width_le
  have := l.hop_pos
  omega

lemma settle_gates (short : l.d = c.s) : Gates (settle l) l.cost := by
  have values : Cost (.own (Finish l.n l.w (Fin l.calls)))
      (fun x i => evalSign (x.2 i)) (Nat.card (Fin l.calls) * (64 * (l.d ^ 2 * l.hop))) :=
    Cost.piConst fun i => (((Cost.own _).snd.eval i).map (evalSign_gates l)).le (by omega)
  have h := ((Cost.own _).fst.pair (values.map (product_signs Finset.univ))).map multiply_signs
  refine h.le ?_
  rw [Finset.card_univ, Fintype.card_fin, Nat.card_fin]
  have p : 128 * c.s ^ 2 ≤ c.s ^ 32 := by
    rw [c.s_eq, show (128 : ℕ) = 2 ^ 7 by decide, ← pow_mul, ← pow_mul, ← pow_add]
    have := c.bit_bound
    exact expLe (by omega)
  have q : l.calls ≤ l.calls * (l.d ^ 2 * l.hop) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos l.d_pos _) l.hop_pos)
  have h₀ : 128 * (l.calls * (l.d ^ 2 * l.hop)) ≤ l.cost := by
    calc
      _ = l.calls * l.hop * (128 * l.d ^ 2) := by ring
      _ ≤ _ := by rw [l.calls_full, short]; exact Nat.mul_le_mul_left _ p
  rw [mul_left_comm l.calls 64]
  have := l.calls_pos
  omega

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
