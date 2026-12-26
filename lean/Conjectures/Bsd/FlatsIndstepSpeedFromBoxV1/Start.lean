import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Finish
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Representation

/-
Initialization of the bank and the tagged worker.
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/Speed/Assemble/Start.lean.
-/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

/-!
# Starting representation
-/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open RadixWire

variable {c : Scale}

lemma Level.calls_min (l : Level c) : c.s ≤ l.calls := by
  rw [c.s_eq, l.calls_pow]
  apply expLe
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := l.bands
  have hd := l.d_top
  unfold Level.callLog Level.hopLog Level.wLog Level.volLog Level.bLog boxLog
  omega

lemma Level.worker_le (l : Level c) : c.workerCost ≤ l.volume := by
  rw [workerCost, c.box_pow, c.s_eq, shield_eq, ← pow_mul, ← pow_add, l.vol_pow]
  apply expLe
  have := l.bands.g_min
  unfold Level.volLog Level.bLog
  omega

lemma Level.width_le (l : Level c) : width (Call l.n l.w) ≤ 3 * l.hop := by
  have h : Nat.clog 2 l.n ≤ l.w := by
    rw [Level.n, Nat.clog_pow _ _ (by decide : 1 < 2)]
    exact Nat.le_mul_of_pos_right _ (pow_pos c.s_pos _)
  rw [width_call, Level.hop]
  have := Nat.mul_le_mul_left l.n h
  omega

lemma Level.mass_min (l : Level c) : 4 * l.volume ≤ l.mass := by
  change 2 ^ 2 * l.volume ≤ l.mass
  rw [l.vol_pow, l.mass_pow, ← pow_add]
  apply expLe
  have := c.levels.m
  have := c.levels.r0
  unfold Level.massLog
  omega

lemma Level.cost_min (l : Level c) : l.volume ≤ l.cost :=
  Nat.le_mul_of_pos_right _ (pow_pos c.s_pos _)

lemma Level.bank_initial (l : Level c) {m g : ℕ} (mc : m ≤ l.calls) (hg : g ≤ c.workerCost) :
    width ((Fin m → Call l.n l.w) × Bits g) ≤ l.mass := by
  rw [width_prod, width_fun, Nat.card_fin, width_bits]
  have h := Nat.mul_le_mul mc l.width_le
  rw [mul_left_comm, l.calls_full] at h
  have := l.worker_le
  exact le_trans (by omega) l.mass_min

/-- At initial height and one tick per block. Use a single public term;
each block guesses also the call pins, so we have the finish format. -/
lemma start (w : c.Worker) (tag : c.Taggable w)
    (l : Level c) (d : l.d = c.h) (t : l.t = 1) :
    ∃ r : Rep l, ∀ x, r.eval x = ∏ a, w (x a) := by
  have tag' : Tagged w l.n l.w c.s c.workerCost c.workerCost := by
    rw [Level.n, Level.w, d]
    exact tag
  obtain ⟨m, hm, F, ⟨g, hg, s, gs, hs⟩, hw⟩ := tag'
  have mc : m ≤ l.calls := hm.trans l.calls_min
  let one : Bank := { α := Unit }
  let e : l.Block ≃ c.Tick := Fintype.equivOfCardEq (by simp [Level.Block, Tick, Level.count, t])
  let u : l.Time := ⟨0, l.t_pos⟩
  let r : Rep l := {
    index := one
    key := one
    bank := { α := (Fin m → Call l.n l.w) × Bits g }
    small := width_unit.le.trans (Nat.zero_le _)
    size_key := width_unit.le.trans (Nat.zero_le _)
    size_bank := l.bank_initial mc hg
    issue := fun _ => ⟨true, ⟨0, Nat.zero_le _⟩, fun b => ⟨(), fun _ => e b⟩⟩
    gates_issue := (Cost.const _ _).le (Nat.zero_le _)
    run := fun p => (s ((p.1.2 u, p.2.1), p.2.2),
      resize l.calls (fun i => some (p.2.1 i)))
    gates := by
      let v := Cost.own (Frame l one × ((Fin m → Call l.n l.w) × Bits g))
      have h := (((v.fst.snd.eval u).pair v.snd.fst).pair v.snd.snd).map gs
      have q : Cost (.own (Frame l one × ((Fin m → Call l.n l.w) × Bits g)))
          (fun p i => some (p.2.1 i)) 0 :=
        Cost.piZero fun i => (v.snd.fst.eval i).someFree
      refine (h.pair (q.map (resize_gates l.calls))).le ?_
      have := l.worker_le.trans l.cost_min
      omega
  }
  refine ⟨r, fun x => ?_⟩
  dsimp [Rep.eval, Rep.term, r, one, Rep.block, weight, Command.frame]
  rw [Fintype.sum_unique, one_mul]
  apply Fintype.prod_equiv e
  intro b
  refine Eq.trans ?_ (hw _).symm
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro cs _
  rw [hs, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  rw [prod_resize _ _ (fun i h => (h (i.isLt.trans_le mc)).elim)]
  rfl

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
