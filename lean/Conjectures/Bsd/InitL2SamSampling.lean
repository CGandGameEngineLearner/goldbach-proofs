import Mathlib
import Conjectures.Bsd.ClosureShaAvInitialL2V1

open Filter
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvInitialL2V1

-- On a common stage the cardinal identity holds eventually. Reindex there
-- to choose a point in each fibre, then transport the payload back to D.
private theorem samPowerNonempty (D : Obj.{0}) (s : HN)
    (h : hcard D = Scale.htwoPow s) : Nonempty D := by
  classical
  obtain ⟨j, A, b, hA, hb⟩ := pair_surj D.token (germEquiv ℕ s)
  unfold hcard Scale.htwoPow hyMap at h
  rw [← hA, ← hb, G.map_g, G.map_g] at h
  have he : (fun i => Nat.card (A i)) =ᶠ[base j] (fun i => 2 ^ b i) :=
    geq.mp ((germEquiv ℕ).symm.injective h)
  have hn : ∀ᶠ i in base j, Nonempty (A i) := by
    filter_upwards [he] with i hi
    have hp : 0 < Nat.card (A i) := by
      change Nat.card (A i) = 2 ^ b i at hi
      rw [hi]
      positivity
    exact (Nat.card_pos_iff.mp hp).1
  obtain ⟨r, _, hr⟩ := reindex_of_eventually hn
  let x : ∀ i, A (r i) := fun i => Classical.choice (hr i)
  exact ⟨fromPayload D (pay r.stage x) ((tok_pay r.stage x).trans ((g_reidx r A).trans hA))⟩

theorem Conjectures.Bsd.InitL2SamSampling : (Conjectures.Bsd.ShaAvInitialL2V1.BlockSamSampling) := by
  intro G k C c V _ _ _ I D _ _ _ hd _ _ P hP _ eps he _ a _
  obtain ⟨s, hs⟩ := hd
  obtain ⟨d⟩ := samPowerNonempty D s hs
  have hp : 0 < P := lt_of_lt_of_le (by norm_num : (0 : HR) < 2) hP
  refine ⟨⟨c.q ^ a, rfl, fun _ _ => 0⟩, hp, he, fun _ => ⟨d, ?_⟩⟩
  change |(0 : HR)| ≤ P + eps.val
  rw [abs_zero]
  exact (add_pos hp he).le
