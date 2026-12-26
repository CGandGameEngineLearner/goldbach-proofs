import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Start
import Conjectures.Bsd.FlatsIndstepSpeedRadixV1

/-
Slot refinement with explicit radix and Boolean circuit costs.
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/Speed/Assemble/Refine.lean.
-/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

/-!
# Exact radix expansion of one block
-/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open RadixWire

variable {c : Scale}

lemma getDefault_gates {α : Type} [Bus α] [Finite (Bus.Pin α)] (a : α) :
    Gates (fun x : Option α => x.getD a) (4 * width α) := by
  rw [mul_comm]
  apply Cost.pins
  intro i
  let v := Cost.own (Option α)
  have h := v.isSomeWire.itePin (v.send_wire.eval (some i)) (Cost.const _ (Bus.send a i))
  refine (h.congr ?_).le (by rw [width_bool])
  intro x
  cases x <;> rfl

lemma radixLower (c : Scale) : 2 ^ shield 1000000000 ≤ radixD c.M := by
  rw [radixD, shield_eq, shield_eq]
  have := c.levels.m
  exact expLe (by omega)

lemma Level.radix_le (l : Level c) : radixD c.M ≤ l.d := by
  rw [radixD, l.d_pow, shield_eq]
  apply expLe
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  have := l.bands.d_min
  omega

lemma Level.width_large (l : Level c) : 2 ^ shield 1000000000 * l.d ≤ l.w := by
  rw [Level.w, mul_comm l.d, c.s_eq, shield_eq, shield_eq, ← pow_mul]
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  exact Nat.mul_le_mul_right _ (expLe (by omega))

lemma Stage.short_ok (s : Stage c) : s.src.w ^ shield 1000000 ≤ s.dst.n := by
  rw [s.src.w_pow, shield_eq, ← pow_mul, Level.n]
  apply expLe
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  have := s.src.bands.d_max
  have h := s.dst.d_strong
  rw [shield_eq] at h
  unfold Level.wLog
  omega

lemma Level.overhead (l : Level c) : c.r0 * l.volume ≤ l.mass ∧ c.r0 * l.volume ≤ l.cost := by
  rw [c.r0_eq, l.vol_pow, ← pow_add, l.mass_pow, l.cost_pow]
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  unfold Level.massLog Level.costLog
  exact ⟨expLe (by omega), expLe (by omega)⟩

lemma Level.radix_size (l : Level c) {k : ℕ} (large : radixFee (radixD c.M) ≤ c.r0)
    (h : k ≤ radixFee (radixD c.M) * l.n * l.w) :
    l.calls * k ≤ c.r0 * l.volume := by
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [mul_assoc (radixFee _) l.n, mul_left_comm, ← Level.hop, l.calls_full]
  exact Nat.mul_le_mul_right _ large

lemma Level.radix_cost (l : Level c) (large : radixFee (radixD c.M) ≤ c.r0) :
    l.cost + Nat.card (Fin l.calls) *
      (4 * width (Call l.n l.w) + 0 + radixFee (radixD c.M) * l.n * l.w) +
        (0 + 4 * (Finset.univ : Finset (Fin l.calls)).card + 4 + 0) ≤ 2 ^ 20 * l.cost := by
  rw [Nat.card_fin, Finset.card_univ, Fintype.card_fin, add_zero, mul_add, mul_left_comm l.calls 4]
  have f := (l.radix_size large le_rfl).trans l.overhead.2
  have a := Nat.mul_le_mul_left l.calls l.width_le
  rw [mul_left_comm, l.calls_full] at a
  have b := l.cost_min
  have e := Nat.le_mul_of_pos_right l.calls l.hop_pos
  rw [l.calls_full] at e
  have := l.calls_pos
  omega

/-- Routes the wide calls into the exact radix proof, once per socket. -/
lemma mid_gates (s : Stage c) (r : Rep s.src)
    (large : radixFee (radixD c.M) ≤ c.r0) (p : Bank)
    (f : Call s.src.n s.src.w × p.α → SignType × (Fin s.radSlots → Call s.focus.b s.focus.v))
    (gates : Gates f (radixFee (radixD c.M) * s.src.n * s.src.w)) :
    Gates (fun q : Frame s.src r.key × r.bank.α × (Fin s.src.calls → p.α) =>
      let z := r.run (q.1, q.2.1)
      let v := fun i => f (called (z.2 i), q.2.2 i)
      (z.1 * ∏ i, (v i).1, fun i : s.Slot => (v i.1).2 i.2)) (2 ^ 20 * s.src.cost) := by
  let X := Frame s.src r.key × r.bank.α × (Fin s.src.calls → p.α)
  let z := fun q : X => r.run (q.1, q.2.1)
  let v := fun (q : X) i => f (called ((z q).2 i), q.2.2 i)
  let D : Deck X := .own X
  let x := Cost.own X
  have h : Cost D z s.src.cost :=
    ((x.fst.pair x.snd.fst).map r.gates).le (by omega)
  let value := Cost.last D z
  have g : Cost (D.add z) v
      (Nat.card (Fin s.src.calls) *
        (4 * width (Call s.src.n s.src.w) + 0 + radixFee (radixD c.M) * s.src.n * s.src.w)) := by
    apply Cost.piConst
    intro i
    have a := (value.snd.eval i).map (getDefault_gates (Call.idle s.src.n s.src.w))
    exact ((a.pair ((x.weaken z).snd.snd.eval i)).map gates).le (by omega)
  let E := (D.add z).add v
  let out := Cost.last (D.add z) v
  have a : Cost E (fun q i => (v q i).1) 0 :=
    Cost.piZero fun i => (out.eval i).fst
  have b : Cost E (fun q (i : s.Slot) => (v q i.1).2 i.2) 0 :=
    Cost.piZero fun i => (out.eval i.1).snd.eval i.2
  have sign := (((value.weaken v).fst.pair (a.map (product_signs Finset.univ))).map multiply_signs)
  exact (h.bind (g.bind (sign.pair b))).le (by have := s.src.radix_cost large; omega)

/-- Block hardware partway through the stage; using short-arity but still wide
calls. No approximation; no disabled calls in this interface. -/
structure Mid (s : Stage c) (r : Rep s.src) where
  bank : Bank
  small : width bank.α ≤ 2 ^ 20 * s.src.mass
  run : Frame s.src r.key × bank.α → SignType × (s.Slot → Call s.focus.b s.focus.v)
  gates : Gates run (2 ^ 20 * s.src.cost)
  spec (y) : ∑ u, ((run (y, u)).1 : ℚ) * ∏ i, ((run (y, u)).2 i).eval = r.block y

theorem mid (s : Stage c) (r : Rep s.src)
    (large : radixFee (radixD c.M) ≤ c.r0) :
    Nonempty (Mid s r) := by
  let : RadixAPI := Conjectures.Bsd.FlatsIndstepSpeedRadixV1
  obtain ⟨p, f, small, gates, spec⟩ :=
    RadixAPI.radix s.src.d s.dst.d (radixD c.M) s.src.n s.dst.n s.src.w
      (radixLower c) (.inr ⟨_, rfl⟩) (.inr ⟨_, s.dst.d_pow⟩) s.dst.radix_le
      s.stride rfl rfl (.inr ⟨_, s.src.w_pow⟩) s.src.width_large s.short_ok
  change Call _ _ × p.α → SignType × (Fin s.radSlots → Call s.focus.b s.focus.v) at f
  change Gates f _ at gates
  refine ⟨{
    bank := { α := r.bank.α × (Fin s.src.calls → p.α) }
    small := by
      change width (r.bank.α × (Fin s.src.calls → p.α)) ≤ _
      rw [width_prod, width_fun, Nat.card_fin]
      have := (s.src.radix_size large small).trans s.src.overhead.1
      have := r.size_bank
      omega
    run := fun q =>
      let z := r.run (q.1, q.2.1)
      let v := fun i => f (called (z.2 i), q.2.2 i)
      (z.1 * ∏ i, (v i).1, fun i => (v i.1).2 i.2)
    gates := mid_gates s r large p f gates
    spec := ?_
  }⟩
  intro y
  dsimp
  rw [Fintype.sum_prod_type, Rep.block]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Fintype.prod_prod_type, SignType.coe_mul, cast_sign_prod, mul_assoc,
    ← Finset.prod_mul_distrib, ← Finset.mul_sum]
  unfold weight valid
  simp_rw [← spec, Fintype.prod_sum]
  rfl

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
