import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Representation
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Hide

/-
Budget for the accumulated low-price terms.
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/Speed/Assemble/Advance.lean.
-/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

/-!
# Waste contributions and interface of one advance
-/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open scoped Classical

variable {c : Scale} {π : c.Partition} {a b save reserve : ℕ}

def populate (z : c.Tick → c.Setting) (x : c.Tick → c.Socket) : Tape c :=
  fun t => (z t, x t)

/-- A bounded cheap contribution, at the fixed socket partition; the price
bound is needed for each fixing of input settings. -/
structure Saving (π : c.Partition) (a save : ℕ) (d : Tape c → ℚ) : Prop where
  bound (x : Tape c) : |d x| ≤ 2 ^ a
  price (z : c.Tick → c.Setting) :
    PaidV3 (c.socketView π) (fun x => d (populate z x))
      ((c.fullPrice : ℝ) - save)

lemma Saving.zero : Saving π a save (fun _ => 0) :=
  ⟨by intro; simpa only [abs_zero] using pow_nonneg (by norm_num : (0 : ℚ) ≤ 2) a,
    fun _ => PaidV3.zero⟩

lemma socket_radius (π : c.Partition) (y : PointV3 c.k) (hy : y ∈ (c.socketView π).supp) :
    dist y 0 ≤ 1 := by
  rcases hy with ⟨_, _, h⟩
  by_contra out
  apply h
  intro _ i e
  subst y
  exfalso; apply out
  simp [Scale.slotPole, poleV3]
  split <;> norm_num

lemma Saving.sum {I : Type} [Fintype I] {d : I → Tape c → ℚ}
    (h : ∀ i, Saving π a save (d i))
    (norm : Nat.clog 2 (Nat.card I) + a ≤ b)
    (gap : reserve + 8 * c.k * Nat.clog 2 (Nat.card I) ≤ save) :
    Saving π b reserve (fun x => ∑ i, d i x) := by
  refine ⟨fun x => abs_sum_bits (fun i => (h i).bound x) norm, fun z => ?_⟩
  refine (PaidV3.mix (fun i x => d i (populate z x)) (fun i => (h i).price z)
    0 1 zero_le_one (socket_radius π)).mono ?_
  rw [mul_one, sub_add_eq_add_sub, ← sub_sub_eq_add_sub, sub_le_sub_iff_left, le_sub_iff_add_le]
  exact_mod_cast gap

def savingBits (c : Scale) := c.E * c.s ^ shield 320
def savingGap (c : Scale) := c.E / c.r ^ shield 80

/-- Advancing a representation. Preserves evaluation up to an additive
cheap contribution (and `NearV3` error). -/
def Advance (π : c.Partition) (s : Stage c) : Prop :=
  ∀ r : Rep s.src, ∃ (r' : Rep s.dst) (d : Tape c → ℚ),
    Saving π (savingBits c) (savingGap c) d ∧
    ∀ x, NearV3 s.src.U (r.eval x) (r'.eval x + d x)

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
