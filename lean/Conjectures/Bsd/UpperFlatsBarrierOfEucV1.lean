import Conjectures.Bsd.ClosureUpperFlatsV1
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B12

/-!
Proof of `Conjectures.Bsd.UpperFlatsV1.NoTripOfEucFlatOAIProp`
(`L-bsd-upper-flats-barrier-of-euc-v1`).

Bridges `Conjectures.Bsd.PatchUpperFaithfulV3.V3.{EViewV3, PaidV3, NearV3,
TipV3, poleV3, railViewV3, returnRailV3}` verbatim to `HW.Flats.Barrier.obstruction`
with `HW.T.anchor_exists` and `HW.T.Parity.correct`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/HeckeWeil/Flats/Barrier.lean
  OAI/NumberTheory/HeckeWeil/Flats/Barrier/Obstruction.lean
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1Proof

open ErhDzBsd.NumberTheory.Transcendence
open ErhDzBsd.NumberTheory.Transcendence.Arith
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW
open Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
open Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.Flats
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Filter
open scoped Classical

private def ofEViewV3 {S X : Type} (V : EViewV3 S X) : View S X where
  rel := V.rel
  equivalence := V.equivalence
  fin := V.fin

private lemma ofEViewV3_supp {S X : Type} (V : EViewV3 S X) :
    (ofEViewV3 V).supp = V.supp := rfl

private lemma ofEViewV3_has {S X : Type} {A : Type*} (V : EViewV3 S X) (s : S) (f : X → A) :
    V.Has s f → (ofEViewV3 V).Has s f := id

private lemma ofEViewV3_le {S X : Type} {V W : EViewV3 S X} :
    EViewV3.le V W → ofEViewV3 V ≤ ofEViewV3 W := id

private lemma ofPaidV3 {k : ℕ} {X : Type} [Finite X] {V : EViewV3 (PointV3 k) X}
    {f : X → ℚ} {a : ℝ} (h : PaidV3 V f a) :
    Paid (ofEViewV3 V) f a := by
  induction h with
  | mono _ le ih => exact Paid.mono ih le
  | zero => exact Paid.zero
  | here p r => exact Paid.here p (ofEViewV3_has _ p _ r)
  | mul _ _ ih1 ih2 => exact Paid.mul ih1 ih2
  | pull _ s read ih => exact Paid.pull ih s (ofEViewV3_le read)
  | wires p q _ ih => exact Paid.wires p q ih
  | mix _ _ p r nn rad ih => exact Paid.mix _ ih p r nn rad
  | place _ p r pos ih => exact Paid.place ih p r pos

private def loc (v : Place ℚ) : Coeff v where
  F := v.Completion
  emb := algebraMap ℚ _
  isom := v.norm_algebraMap
  ultra := v.isUltrametricDist

private lemma save_bound {k n E d m s : ℕ} (h : E ≤ n + d) (pos : 0 < E)
    (l : E * (2 * k * d + 3 * (4 * k + 2)) + (m + k * n) ≤ E * s) :
    ((2 * k * E : ℕ) : ℝ) - s + (E : ℝ)⁻¹ * (m + k * n) ≤ 2 * k * n - 3 * (4 * k + 2) := by
  have hh : E * (2 * k * E) ≤ E * (2 * k * (n + d)) := by gcongr
  rw [inv_mul_eq_div, add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
  push_cast
  rify at hh l
  linarith

private lemma acc_bound {k n E z : ℕ} (pos : 0 < E)
    (l : E * (3 * (4 * k + 2)) + k * n ≤ z) :
    3 * (4 * k + 2) ≤ (E : ℝ)⁻¹ * (z - k * n) := by
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  rify at l
  linarith

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1Proof

theorem Conjectures.Bsd.UpperFlatsBarrierOfEucV1 :
    Conjectures.Bsd.UpperFlatsV1.NoTripOfEucFlatOAIProp := by
  intro k n E d m s z hk hE _hnE hEnd hsave hacc hflat
  rintro ⟨A, hfinA, hn, f, hnear, hf, ha⟩
  haveI : NeZero k := ⟨by omega⟩
  haveI : Finite A := hfinA
  obtain ⟨H, hH⟩ :=
    Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.anchor_exists
      (E := Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.Flats.Point k) (K := ℚ) hflat
  have ht : 0 < (E : ℝ)⁻¹ := by positivity
  obtain ⟨D⟩ := hH.thermal Conjectures.Bsd.UpperFlatsBarrierOfEucV1Proof.loc ht
    (fun v _ => v.denseRange_algebraMap)
  have hpaid : Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.Flats.Paid
      (Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.Flats.railView k A) f
      (((2 * k * E : ℕ) : ℝ) - (s : ℝ)) :=
    Conjectures.Bsd.UpperFlatsBarrierOfEucV1Proof.ofPaidV3 ha
  exact Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.Flats.Barrier.obstruction
    hn D f hnear hf hpaid
    (inv_le_one_of_one_le₀ (by exact_mod_cast hE))
    (Conjectures.Bsd.UpperFlatsBarrierOfEucV1Proof.save_bound hEnd hE hsave)
    (Conjectures.Bsd.UpperFlatsBarrierOfEucV1Proof.acc_bound hE hacc)
