import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.M20Edge

/-!
Proof of `Conjectures.Bsd.ShaAvImpossibleV1.BlockEdgeCollisionV`
(`L-bsd-sha-av-impossible-v1-edge-collision-v`).

Ports `OAI.NumberTheory.ShaAV.SF.Edge.Collision` and its transitive pure-Mathlib
closure (161 upstream modules, `M01Edge..M20Edge`) and bridges `edgeCollisionV`
cleanly onto `Conjectures.Bsd.ClosureShaAvImpossibleV1` (`p263`) with zero axioms
and zero adapter gap.

Source: `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionVBridge

open Filter Set MeasureTheory
open scoped ENNReal unitInterval Topology

/-! ## 1. Wrapper types for universe-1 bidirectional instance transport -/

private structure WPL (α : Type 1) where
  val : α

private structure WPX (α : Type 1) where
  val : α

private structure WLL (α : Type 1) where
  val : α

private structure WLX (α : Type 1) where
  val : α

private lemma WPL_ext {α : Type 1} {a b : WPL α} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

private lemma WPX_ext {α : Type 1} {a b : WPX α} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

private lemma WLL_ext {α : Type 1} {a b : WLL α} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

private lemma WLX_ext {α : Type 1} {a b : WLX α} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

private lemma complete_of_isom {α β : Type*} [MetricSpace α] [MetricSpace β]
    [CompleteSpace β] (toVal : α → β) (mkVal : β → α)
    (l_inv : ∀ a, mkVal (toVal a) = a) (r_inv : ∀ b, toVal (mkVal b) = b)
    (hd : ∀ a b, dist a b = dist (toVal a) (toVal b)) : CompleteSpace α := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hu' : CauchySeq (fun n => toVal (u n)) :=
    Metric.cauchySeq_iff.mpr fun ε hε => by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      exact ⟨N, fun m hm n hn => by rw [← hd]; exact hN m hm n hn⟩
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hu'
  refine ⟨mkVal y, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy ε hε
  exact ⟨N, fun n hn => by rw [hd, r_inv]; exact hN n hn⟩

private def msLift {α β : Type*} [MetricSpace β] (toVal : α → β)
    (hinj : Function.Injective toVal) : MetricSpace α :=
  MetricSpace.induced toVal hinj inferInstance

private def homeoLift {α β : Type*} [MetricSpace α] [MetricSpace β]
    (toVal : α → β) (mkVal : β → α)
    (l_inv : ∀ a, mkVal (toVal a) = a) (r_inv : ∀ b, toVal (mkVal b) = b)
    (hd : ∀ a b, dist a b = dist (toVal a) (toVal b)) : α ≃ₜ β where
  toFun := toVal
  invFun := mkVal
  left_inv := l_inv
  right_inv := r_inv
  continuous_toFun := Metric.continuous_iff.mpr fun a ε hε =>
    ⟨ε, hε, fun b hb => by rwa [← hd]⟩
  continuous_invFun := Metric.continuous_iff.mpr fun a ε hε =>
    ⟨ε, hε, fun b hb => by rw [hd, r_inv, r_inv]; exact hb⟩

private def clLift {α β : Type*} [CompleteLattice β] (toVal : α → β) (mkVal : β → α)
    (l_inv : ∀ a, mkVal (toVal a) = a) (r_inv : ∀ b, toVal (mkVal b) = b) :
    CompleteLattice α where
  le a b := toVal a ≤ toVal b
  lt a b := toVal a < toVal b
  le_refl a := le_refl (toVal a)
  le_trans a b c := le_trans (a := toVal a) (b := toVal b) (c := toVal c)
  lt_iff_le_not_ge a b := lt_iff_le_not_ge (a := toVal a) (b := toVal b)
  le_antisymm a b h1 h2 := by
    have := congrArg mkVal (le_antisymm h1 h2); rwa [l_inv, l_inv] at this
  sup a b := mkVal (toVal a ⊔ toVal b)
  le_sup_left a b := by change toVal a ≤ toVal (mkVal _); rw [r_inv]; exact le_sup_left
  le_sup_right a b := by change toVal b ≤ toVal (mkVal _); rw [r_inv]; exact le_sup_right
  sup_le a b c h1 h2 := by change toVal (mkVal _) ≤ toVal c; rw [r_inv]; exact sup_le h1 h2
  inf a b := mkVal (toVal a ⊓ toVal b)
  inf_le_left a b := by change toVal (mkVal _) ≤ toVal a; rw [r_inv]; exact inf_le_left
  inf_le_right a b := by change toVal (mkVal _) ≤ toVal b; rw [r_inv]; exact inf_le_right
  le_inf a b c h1 h2 := by change toVal a ≤ toVal (mkVal _); rw [r_inv]; exact le_inf h1 h2
  sSup S := mkVal (sSup (toVal '' S))
  sInf S := mkVal (sInf (toVal '' S))
  isLUB_sSup S :=
    ⟨fun a ha => by change toVal a ≤ toVal (mkVal _); rw [r_inv]; exact le_sSup ⟨a, ha, rfl⟩,
     fun a ha => by
       change toVal (mkVal _) ≤ toVal a; rw [r_inv]
       exact sSup_le (by rintro _ ⟨b, hb, rfl⟩; exact ha hb)⟩
  isGLB_sInf S :=
    ⟨fun a ha => by change toVal (mkVal _) ≤ toVal a; rw [r_inv]; exact sInf_le ⟨a, ha, rfl⟩,
     fun a ha => by
       change toVal a ≤ toVal (mkVal _); rw [r_inv]
       exact le_sInf (by rintro _ ⟨b, hb, rfl⟩; exact ha hb)⟩
  top := mkVal ⊤
  bot := mkVal ⊥
  le_top a := by change toVal a ≤ toVal (mkVal ⊤); rw [r_inv]; exact le_top
  bot_le a := by change toVal (mkVal ⊥) ≤ toVal a; rw [r_inv]; exact bot_le

private def latLift {α β : Type*} [Lattice β] (toVal : α → β) (mkVal : β → α)
    (l_inv : ∀ a, mkVal (toVal a) = a) (r_inv : ∀ b, toVal (mkVal b) = b) :
    Lattice α where
  le a b := toVal a ≤ toVal b
  lt a b := toVal a < toVal b
  le_refl a := le_refl (toVal a)
  le_trans a b c := le_trans (a := toVal a) (b := toVal b) (c := toVal c)
  lt_iff_le_not_ge a b := lt_iff_le_not_ge (a := toVal a) (b := toVal b)
  le_antisymm a b h1 h2 := by
    have := congrArg mkVal (le_antisymm h1 h2); rwa [l_inv, l_inv] at this
  sup a b := mkVal (toVal a ⊔ toVal b)
  le_sup_left a b := by change toVal a ≤ toVal (mkVal _); rw [r_inv]; exact le_sup_left
  le_sup_right a b := by change toVal b ≤ toVal (mkVal _); rw [r_inv]; exact le_sup_right
  sup_le a b c h1 h2 := by change toVal (mkVal _) ≤ toVal c; rw [r_inv]; exact sup_le h1 h2
  inf a b := mkVal (toVal a ⊓ toVal b)
  inf_le_left a b := by change toVal (mkVal _) ≤ toVal a; rw [r_inv]; exact inf_le_left
  inf_le_right a b := by change toVal (mkVal _) ≤ toVal b; rw [r_inv]; exact inf_le_right
  le_inf a b c h1 h2 := by change toVal a ≤ toVal (mkVal _); rw [r_inv]; exact le_inf h1 h2

/-! ## 2. Transport `RankLat`: `L -> P` (on `WPL`) and `P -> L` (on `WLL`) -/

private abbrev rankLatL2P (K : Type 1)
    [inst : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.RankLat K] :
    Conjectures.Bsd.ShaAvImpossibleV1.AR.RankLat (WPL K) :=
  letI : CompleteLattice (WPL K) := clLift WPL.val WPL.mk (fun _ => rfl) (fun _ => rfl)
  letI : MetricSpace (WPL K) := msLift WPL.val (fun _ _ h => WPL_ext h)
  letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.Len (WPL K) := ⟨fun a => inst.len a.val⟩
  letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.ValLat (WPL K) :=
    { len_mono := fun _ _ h => inst.len_mono h
      len_val := fun a b => inst.len_val a.val b.val }
  { len_bot := inst.len_bot
    dist_eq_d1 := fun a b => inst.dist_eq_d1 a.val b.val
    strict := ⟨fun _ _ h => inst.strict.strictMono_len h⟩
    complete := by
      haveI := inst.complete
      exact complete_of_isom WPL.val WPL.mk (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) }

private abbrev rankLatP2L (K : Type 1)
    [inst : Conjectures.Bsd.ShaAvImpossibleV1.AR.RankLat K] :
    Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.RankLat (WLL K) :=
  letI : CompleteLattice (WLL K) := clLift WLL.val WLL.mk (fun _ => rfl) (fun _ => rfl)
  letI : MetricSpace (WLL K) := msLift WLL.val (fun _ _ h => WLL_ext h)
  letI : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.Len (WLL K) :=
    ⟨fun a => inst.len a.val⟩
  letI : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.ValLat (WLL K) :=
    { len_mono := fun _ _ h => inst.len_mono h
      len_val := fun a b => inst.len_val a.val b.val }
  { len_bot := inst.len_bot
    dist_eq_d1 := fun a b => inst.dist_eq_d1 a.val b.val
    strict := ⟨fun _ _ h => inst.strict.strictMono_len h⟩
    complete := by
      haveI := inst.complete
      exact complete_of_isom WLL.val WLL.mk (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) }

/-! ## 3. Transport `WBT`, `BTCone`, and `Flags` (`L -> P` on `WPX`, `P -> L` on `WLX`) -/

private abbrev wbtL2P (X : Type 1)
    [inst : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.WBT X] :
    Conjectures.Bsd.ShaAvImpossibleV1.AR.WBT (WPX X) :=
  letI : Lattice (WPX X) := latLift WPX.val WPX.mk (fun _ => rfl) (fun _ => rfl)
  letI : MetricSpace (WPX X) := msLift WPX.val (fun _ _ h => WPX_ext h)
  letI : Zero (WPX X) := ⟨⟨0⟩⟩
  letI : Conjectures.Bsd.ShaAvImpossibleV1.CAT.Space (WPX X) :=
    ⟨fun a b t => ⟨⟨Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.Transcendence.Schanuel.CAT.chord a.val b.val t⟩,
      fun z => Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.Transcendence.Schanuel.CAT.cn a.val b.val t z.val⟩⟩
  letI : CompleteSpace (WPX X) := by
    haveI := inst.complete
    exact complete_of_isom WPX.val WPX.mk (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.Cat (WPX X) :=
    { comparison := inferInstance, complete := inferInstance }
  letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.Len (WPX X) := ⟨fun a => inst.len a.val⟩
  letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.ValLat (WPX X) :=
    { len_mono := fun _ _ h => inst.len_mono h
      len_val := fun a b => inst.len_val a.val b.val }
  letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.Shift (WPX X) := ⟨fun a s => ⟨inst.shift a.val s⟩, inst.rate⟩
  letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.Axis (WPX X) :=
    { rate_nonneg := inst.rate_nonneg
      shift_zero := fun a => WPX_ext (inst.shift_zero a.val)
      shift_shift := fun a s t => WPX_ext (inst.shift_shift a.val s t)
      len_zero := inst.len_zero
      len_shift := fun a s => inst.len_shift a.val s }
  letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.ShiftLat (WPX X) :=
    { shift_mono := fun s _ _ h => inst.shift_mono s h
      monotone_shift := fun a _ _ h => inst.monotone_shift a.val h }
  letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.Axial (WPX X) :=
    { dist_sq_shift := fun a b s => inst.dist_sq_shift a.val b.val s }
  { dist_sq_sort := fun a b c d => inst.dist_sq_sort a.val b.val c.val d.val }

private abbrev btConeL2P (X : Type 1)
    [inst : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.BTCone X] :
    Conjectures.Bsd.ShaAvImpossibleV1.AR.BTCone (WPX X) :=
  letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.WBT (WPX X) := wbtL2P X
  letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.Dil (WPX X) := ⟨fun t a => ⟨inst.dil t a.val⟩⟩
  letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.Cone (WPX X) :=
    { dil_nonpos := fun ht a => WPX_ext (inst.dil_nonpos ht a.val)
      dil_one := fun a => WPX_ext (inst.dil_one a.val)
      dil_mul := fun ht hs a => WPX_ext (inst.dil_mul ht hs a.val)
      dist_dil := fun ht a b => inst.dist_dil ht a.val b.val
      dist_dil_self := fun ht hs a => inst.dist_dil_self ht hs a.val }
  letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.AxialCone (WPX X) := {}
  letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.WBTCone (WPX X) :=
    { dil_mono := fun t _ _ h => inst.dil_mono t h }
  letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.BT (WPX X) :=
    { tight := fun a => by
        have ht := inst.tight a.val
        let hhe : WPX X ≃ₜ X := homeoLift WPX.val WPX.mk (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
        have hcap : {z : WPX X | Conjectures.Bsd.ShaAvImpossibleV1.AR.Capped z} =
            hhe ⁻¹' {z : X | Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.Capped z} := by
          ext z; constructor <;> rintro ⟨a, b, hab⟩ <;> exact ⟨a, b, hab⟩
        change a ∈ closure {z : WPX X | Conjectures.Bsd.ShaAvImpossibleV1.AR.Capped z}
        rw [hcap, ← hhe.preimage_closure]
        exact ht }
  {}

private abbrev btConeP2L (X : Type 1)
    [inst : Conjectures.Bsd.ShaAvImpossibleV1.AR.BTCone X] :
    Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.BTCone (WLX X) :=
  letI : Lattice (WLX X) := latLift WLX.val WLX.mk (fun _ => rfl) (fun _ => rfl)
  letI : MetricSpace (WLX X) := msLift WLX.val (fun _ _ h => WLX_ext h)
  letI : Zero (WLX X) := ⟨⟨0⟩⟩
  letI : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.Transcendence.Schanuel.CAT.Space (WLX X) :=
    ⟨fun a b t => ⟨⟨Conjectures.Bsd.ShaAvImpossibleV1.CAT.chord a.val b.val t⟩,
      fun z => Conjectures.Bsd.ShaAvImpossibleV1.CAT.cn a.val b.val t z.val⟩⟩
  letI : CompleteSpace (WLX X) := by
    haveI := inst.complete
    exact complete_of_isom WLX.val WLX.mk (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  letI : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.Cat (WLX X) :=
    { comparison := inferInstance, complete := inferInstance }
  letI : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.Len (WLX X) :=
    ⟨fun a => inst.len a.val⟩
  letI : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.ValLat (WLX X) :=
    { len_mono := fun _ _ h => inst.len_mono h
      len_val := fun a b => inst.len_val a.val b.val }
  letI : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.Shift (WLX X) :=
    ⟨fun a s => ⟨inst.shift a.val s⟩, inst.rate⟩
  letI : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.Axis (WLX X) :=
    { rate_nonneg := inst.rate_nonneg
      shift_zero := fun a => WLX_ext (inst.shift_zero a.val)
      shift_shift := fun a s t => WLX_ext (inst.shift_shift a.val s t)
      len_zero := inst.len_zero
      len_shift := fun a s => inst.len_shift a.val s }
  letI : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.ShiftLat (WLX X) :=
    { shift_mono := fun s _ _ h => inst.shift_mono s h
      monotone_shift := fun a _ _ h => inst.monotone_shift a.val h }
  letI : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.Axial (WLX X) :=
    { dist_sq_shift := fun a b s => inst.dist_sq_shift a.val b.val s }
  letI : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.WBT (WLX X) :=
    { dist_sq_sort := fun a b c d => inst.dist_sq_sort a.val b.val c.val d.val }
  letI : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.Dil (WLX X) :=
    ⟨fun t a => ⟨inst.dil t a.val⟩⟩
  letI : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.Cone (WLX X) :=
    { dil_nonpos := fun ht a => WLX_ext (inst.dil_nonpos ht a.val)
      dil_one := fun a => WLX_ext (inst.dil_one a.val)
      dil_mul := fun ht hs a => WLX_ext (inst.dil_mul ht hs a.val)
      dist_dil := fun ht a b => inst.dist_dil ht a.val b.val
      dist_dil_self := fun ht hs a => inst.dist_dil_self ht hs a.val }
  letI : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.AxialCone (WLX X) := {}
  letI : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.WBTCone (WLX X) :=
    { dil_mono := fun t _ _ h => inst.dil_mono t h }
  letI : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.BT (WLX X) :=
    { tight := fun a => by
        have ht := inst.tight a.val
        let hhe : WLX X ≃ₜ X := homeoLift WLX.val WLX.mk (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
        have hcap : {z : WLX X | Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.Capped z} =
            hhe ⁻¹' {z : X | Conjectures.Bsd.ShaAvImpossibleV1.AR.Capped z} := by
          ext z; constructor <;> rintro ⟨a, b, hab⟩ <;> exact ⟨a, b, hab⟩
        change a ∈ closure {z : WLX X | Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.Capped z}
        rw [hcap, ← hhe.preimage_closure]
        exact ht }
  {}

private lemma chord_WPX (X : Type 1)
    [inst : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.BTCone X]
    (a b : WPX X) (t : I) :
    letI := btConeL2P X
    (Conjectures.Bsd.ShaAvImpossibleV1.CAT.chord a b t).val =
      Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.Transcendence.Schanuel.CAT.chord a.val b.val t := by
  letI := btConeL2P X
  have heq : (⟨Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.Transcendence.Schanuel.CAT.chord a.val b.val t⟩ : WPX X) =
      Conjectures.Bsd.ShaAvImpossibleV1.CAT.chord a b t :=
    Conjectures.Bsd.ShaAvImpossibleV1.CAT.eq_chord
      (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.Transcendence.Schanuel.CAT.dist_chord_left a.val b.val t).le
      (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.Transcendence.Schanuel.CAT.dist_chord_right a.val b.val t).le
  exact (congrArg WPX.val heq).symm

private lemma cadd_WPX (X : Type 1)
    [inst : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.BTCone X]
    (a b : WPX X) :
    letI := btConeL2P X
    (Conjectures.Bsd.ShaAvImpossibleV1.AR.cadd a b).val =
      Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.cadd a.val b.val := by
  letI := btConeL2P X
  change inst.dil 2 (Conjectures.Bsd.ShaAvImpossibleV1.CAT.chord a b _).val =
    inst.dil 2 (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.Transcendence.Schanuel.CAT.chord a.val b.val _)
  rw [chord_WPX]

private abbrev flagsL2P (X : Type 1)
    [inst : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.Flags X] :
    Conjectures.Bsd.ShaAvImpossibleV1.AR.Flags (WPX X) :=
  letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.BTCone (WPX X) := btConeL2P X
  letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.RankLat (WPL inst.Obj) := rankLatL2P inst.Obj
  let hheO : WPL inst.Obj ≃ₜ inst.Obj :=
    homeoLift WPL.val WPL.mk (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  { Obj := WPL inst.Obj
    rankLat := inferInstance
    cut := fun x t => ⟨inst.cut x.val t⟩
    ind := fun U => ⟨inst.ind U.val⟩
    isFil_cut := fun x =>
      have hf := inst.isFil_cut x.val
      ⟨fun _ _ h => hf.anti h,
        fun t => hheO.symm.continuous.continuousAt.comp_continuousWithinAt (hf.left t), hf.tail⟩
    exists_cut := fun f hf => by
      have hf' : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.IsFil (fun t => (f t).val) :=
        ⟨fun _ _ h => hf.anti h,
          fun t => hheO.continuous.continuousAt.comp_continuousWithinAt (hf.left t), hf.tail⟩
      obtain ⟨x, hx⟩ := inst.exists_cut _ hf'
      exact ⟨⟨x⟩, funext fun t => WPL_ext (congrFun hx t)⟩
    le_iff_cut := inst.le_iff_cut
    len_eq_cut := fun x => inst.len_eq_cut x.val
    cut_zero := fun t => WPL_ext (by change inst.cut 0 t = _; rw [inst.cut_zero t]; split_ifs <;> rfl)
    cut_shift := fun x s t => WPL_ext (inst.cut_shift x.val s t)
    cut_dil := fun hs x t => WPL_ext (inst.cut_dil hs x.val t)
    cut_ind := fun U t => WPL_ext (by change inst.cut (inst.ind U.val) t = _; rw [inst.cut_ind U.val t]; split_ifs <;> rfl) }

private abbrev flagsP2L (X : Type 1)
    [inst : Conjectures.Bsd.ShaAvImpossibleV1.AR.Flags X] :
    Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.Flags (WLX X) :=
  letI : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.BTCone (WLX X) := btConeP2L X
  letI : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.RankLat (WLL inst.Obj) := rankLatP2L inst.Obj
  let hheO : WLL inst.Obj ≃ₜ inst.Obj :=
    homeoLift WLL.val WLL.mk (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  { Obj := WLL inst.Obj
    rankLat := inferInstance
    cut := fun x t => ⟨inst.cut x.val t⟩
    ind := fun U => ⟨inst.ind U.val⟩
    isFil_cut := fun x =>
      have hf := inst.isFil_cut x.val
      ⟨fun _ _ h => hf.anti h,
        fun t => hheO.symm.continuous.continuousAt.comp_continuousWithinAt (hf.left t), hf.tail⟩
    exists_cut := fun f hf => by
      have hf' : Conjectures.Bsd.ShaAvImpossibleV1.AR.IsFil (fun t => (f t).val) :=
        ⟨fun _ _ h => hf.anti h,
          fun t => hheO.continuous.continuousAt.comp_continuousWithinAt (hf.left t), hf.tail⟩
      obtain ⟨x, hx⟩ := inst.exists_cut _ hf'
      exact ⟨⟨x⟩, funext fun t => WLL_ext (congrFun hx t)⟩
    le_iff_cut := inst.le_iff_cut
    len_eq_cut := fun x => inst.len_eq_cut x.val
    cut_zero := fun t => WLL_ext (by change inst.cut 0 t = _; rw [inst.cut_zero t]; split_ifs <;> rfl)
    cut_shift := fun x s t => WLL_ext (inst.cut_shift x.val s t)
    cut_dil := fun hs x t => WLL_ext (inst.cut_dil hs x.val t)
    cut_ind := fun U t => WLL_ext (by change inst.cut (inst.ind U.val) t = _; rw [inst.cut_ind U.val t]; split_ifs <;> rfl) }

/-! ## 4. Transport `FlagTheory.{1}` from `p263` to `Local` -/

private lemma flagTheoryToL (ft : Conjectures.Bsd.ShaAvImpossibleV1.FlagTheory.{1}) :
    Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.FlagTheory.{1} :=
  letI : Conjectures.Bsd.ShaAvImpossibleV1.FlagTheory.{1} := ft
  { laws := fun X inst =>
      letI : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.WBT X := inst
      letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.WBT (WPX X) := wbtL2P X
      letI lawP : Conjectures.Bsd.ShaAvImpossibleV1.AR.LawTheory (WPX X) :=
        Conjectures.Bsd.ShaAvImpossibleV1.AR.DisplAPI.laws (WPX X)
      let hhe : WPX X ≃ₜ X := homeoLift WPX.val WPX.mk (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      have htight (x : X) :
          Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.Tight x ↔
            Conjectures.Bsd.ShaAvImpossibleV1.AR.Tight (⟨x⟩ : WPX X) := by
        have hcap : {z : WPX X | Conjectures.Bsd.ShaAvImpossibleV1.AR.Capped z} =
            hhe ⁻¹' {z : X | Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.Capped z} := by
          ext z; constructor <;> rintro ⟨a, b, hab⟩ <;> exact ⟨a, b, hab⟩
        change x ∈ closure _ ↔ (⟨x⟩ : WPX X) ∈ closure _
        rw [hcap, ← hhe.preimage_closure]; rfl
      { displ_finite := fun x y => lawP.displ_finite ⟨x⟩ ⟨y⟩
        displ_mass := fun x y => lawP.displ_mass ⟨x⟩ ⟨y⟩
        displ_int := fun x y => lawP.displ_int ⟨x⟩ ⟨y⟩
        displ_sq := fun x y => lawP.displ_sq ⟨x⟩ ⟨y⟩
        displ_call := fun x y s => lawP.displ_call ⟨x⟩ ⟨y⟩ s
        displ_mean := fun x y => lawP.displ_mean ⟨x⟩ ⟨y⟩
        displ_abs := fun x y => lawP.displ_abs ⟨x⟩ ⟨y⟩
        displ_area := fun x y => lawP.displ_area ⟨x⟩ ⟨y⟩
        integrableOn_call := fun x y s => lawP.integrableOn_call ⟨x⟩ ⟨y⟩ s
        area_le := fun x y => lawP.area_le ⟨x⟩ ⟨y⟩
        area_eq_iff := fun hx => (lawP.area_eq_iff ((htight _).mp hx)).trans (htight _).symm
        displ_self := fun x => lawP.displ_self ⟨x⟩
        displ_rev := fun x y => lawP.displ_rev ⟨x⟩ ⟨y⟩
        displ_shift_right := fun x y s => lawP.displ_shift_right ⟨x⟩ ⟨y⟩ s
        displ_chord := fun x y t => by
          have heq : (⟨Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.Transcendence.Schanuel.CAT.chord x y t⟩ : WPX X) =
              Conjectures.Bsd.ShaAvImpossibleV1.CAT.chord (⟨x⟩ : WPX X) ⟨y⟩ t :=
            Conjectures.Bsd.ShaAvImpossibleV1.CAT.eq_chord
              (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.Transcendence.Schanuel.CAT.dist_chord_left x y t).le
              (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.Transcendence.Schanuel.CAT.dist_chord_right x y t).le
          exact (congrArg (fun z : WPX X => Conjectures.Bsd.ShaAvImpossibleV1.AR.displ (⟨x⟩ : WPX X) z) heq).trans
            (lawP.displ_chord ⟨x⟩ ⟨y⟩ t)
        displ_le := fun h => lawP.displ_le h
        displ_inf := fun x y s => lawP.displ_inf ⟨x⟩ ⟨y⟩ s
        displ_sup := fun x y s => lawP.displ_sup ⟨x⟩ ⟨y⟩ s }
    cuts := fun X inst =>
      letI : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.Flags X := inst
      letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.RankLat (WPL inst.Obj) := rankLatL2P inst.Obj
      letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.BTCone (WPX X) := btConeL2P X
      letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.Flags (WPX X) := flagsL2P X
      letI ctP : Conjectures.Bsd.ShaAvImpossibleV1.AR.CutTheory (WPX X) :=
        Conjectures.Bsd.ShaAvImpossibleV1.AR.CutAPI.cuts (WPX X)
      let hheO : WPL inst.Obj ≃ₜ inst.Obj :=
        homeoLift WPL.val WPL.mk (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      let hheX : WPX X ≃ₜ X :=
        homeoLift WPX.val WPX.mk (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      { isFil_bounded := fun f ha hl l u h1 h2 => by
          have h := ctP.isFil_bounded (fun t => ⟨f t⟩) ha
            (fun t => hheO.symm.continuous.continuousAt.comp_continuousWithinAt (hl t))
            l u (fun t ht => WPL_ext (h1 t ht)) (fun t ht => WPL_ext (h2 t ht))
          exact ⟨h.anti, fun t => hheO.continuous.continuousAt.comp_continuousWithinAt (h.left t), h.tail⟩
        countable_cut := fun x => by
          refine Set.Countable.mono ?_ (ctP.countable_cut ⟨x⟩)
          intro t ht hc
          exact ht (hheO.continuous.continuousAt.comp hc)
        measurable_cut := fun x => hheO.continuous.comp_stronglyMeasurable (ctP.measurable_cut ⟨x⟩)
        tendsto_cut_top := fun x => hheO.continuous.tendsto _ |>.comp (ctP.tendsto_cut_top ⟨x⟩)
        tendsto_cut_bot := fun x => hheO.continuous.tendsto _ |>.comp (ctP.tendsto_cut_bot ⟨x⟩)
        continuousAt_cut := fun {x t} h => by
          have h' : ContinuousAt (Conjectures.Bsd.ShaAvImpossibleV1.AR.cut (X := WPX X) ⟨x⟩) t :=
            hheO.symm.continuous.continuousAt.comp (f := inst.cut x) (x := t) h
          have hc := ctP.continuousAt_cut h'
          exact hheO.continuous.continuousAt.comp
            (hc.comp (f := fun p : X × ℝ => ((⟨p.1⟩ : WPX X), p.2)) (x := (x, t))
              ((hheX.symm.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt)
        cut_inf := fun x y t => congrArg WPL.val (ctP.cut_inf ⟨x⟩ ⟨y⟩ t)
        cut_sup := fun x y t => congrArg WPL.val (ctP.cut_sup ⟨x⟩ ⟨y⟩ t)
        cut_clip := fun x a b t => by
          have h := congrArg WPL.val (ctP.cut_clip ⟨x⟩ a b t)
          split_ifs at h ⊢ <;> exact h
        ind_inf := fun U V => congrArg WPX.val (ctP.ind_inf ⟨U⟩ ⟨V⟩)
        ind_sup := fun U V => congrArg WPX.val (ctP.ind_sup ⟨U⟩ ⟨V⟩)
        len_ind := fun U => ctP.len_ind ⟨U⟩
        size_sq_ind := fun U => ctP.size_sq_ind ⟨U⟩
        pair_ind := fun U V => ctP.pair_ind ⟨U⟩ ⟨V⟩
        dist_sq_ind := fun U V => ctP.dist_sq_ind ⟨U⟩ ⟨V⟩
        gap_ind := fun U V => ctP.gap_ind ⟨U⟩ ⟨V⟩
        continuous_ind := hheX.continuous.comp (ctP.continuous_ind.comp hheO.symm.continuous)
        isInd_ind := fun U => ctP.isInd_ind ⟨U⟩
        ind_cut_one := fun hx => congrArg WPX.val (ctP.ind_cut_one hx)
        total_obj := ctP.total_obj
        tail_displ := fun x t => ctP.tail_displ ⟨x⟩ t
        integrable_tail := fun x => ctP.integrable_tail ⟨x⟩
        integrable_gap_cut := fun x y => ctP.integrable_gap_cut ⟨x⟩ ⟨y⟩
        integral_gap_cut := fun x y => ctP.integral_gap_cut ⟨x⟩ ⟨y⟩
        integrable_dist_cut := fun x y => ctP.integrable_dist_cut ⟨x⟩ ⟨y⟩
        integral_dist_cut := fun x y => ctP.integral_dist_cut ⟨x⟩ ⟨y⟩
        tendsto_clip_cut := fun x t =>
          hheX.continuous.tendsto _ |>.comp (ctP.tendsto_clip_cut ⟨x⟩ t) }
    scores := fun X inst =>
      letI : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.Flags X := inst
      letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.RankLat (WPL inst.Obj) := rankLatL2P inst.Obj
      letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.BTCone (WPX X) := btConeL2P X
      letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.Flags (WPX X) := flagsL2P X
      letI scP : Conjectures.Bsd.ShaAvImpossibleV1.AR.ScoreTheory (WPX X) :=
        Conjectures.Bsd.ShaAvImpossibleV1.AR.ScoreAPI.scores (WPX X)
      let hheO : WPL inst.Obj ≃ₜ inst.Obj :=
        homeoLift WPL.val WPL.mk (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      have hcadd (a b : WPX X) :
          (Conjectures.Bsd.ShaAvImpossibleV1.AR.cadd a b).val =
            Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.cadd a.val b.val :=
        cadd_WPX X a b
      let pull : (WPX X → ℝ) → (X → ℝ) := fun ω x => ω ⟨x⟩
      have hmp : Measurable pull :=
        measurable_pi_iff.mpr fun x => measurable_pi_apply (⟨x⟩ : WPX X)
      have hflatIff (S : Set X) :
          Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.ConeFlat S ↔
            Conjectures.Bsd.ShaAvImpossibleV1.AR.ConeFlat (WPX.val ⁻¹' S) := by
        constructor
        · intro h
          refine ⟨h.zero_mem, fun hx t => h.dil_mem hx t,
            fun {a b} hx hy => by
              change (Conjectures.Bsd.ShaAvImpossibleV1.AR.cadd a b).val ∈ S
              rw [hcadd]; exact h.cadd_mem hx hy,
            fun {a b c} hx hy hz => by
              change Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.pair
                (Conjectures.Bsd.ShaAvImpossibleV1.AR.cadd a b).val c.val = _
              rw [hcadd]; exact h.linear hx hy hz⟩
        · intro h
          refine ⟨h.zero_mem, fun hx t => h.dil_mem hx t,
            fun {x y} hx hy => by
              have hxy := h.cadd_mem (x := (⟨x⟩ : WPX X)) (y := (⟨y⟩ : WPX X)) hx hy
              change (Conjectures.Bsd.ShaAvImpossibleV1.AR.cadd (⟨x⟩ : WPX X) (⟨y⟩ : WPX X)).val ∈ S at hxy
              rwa [hcadd] at hxy,
            fun {x y z} hx hy hz => by
              have hxyz := h.linear (x := (⟨x⟩ : WPX X)) (y := (⟨y⟩ : WPX X)) (z := (⟨z⟩ : WPX X)) hx hy hz
              change Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.pair
                (Conjectures.Bsd.ShaAvImpossibleV1.AR.cadd (⟨x⟩ : WPX X) (⟨y⟩ : WPX X)).val z = _ at hxyz
              rwa [hcadd] at hxyz⟩
      { patch_flat := fun {D} hD => by
          have hDp : Conjectures.Bsd.ShaAvImpossibleV1.AR.Patch (WPL.val ⁻¹' D) :=
            ⟨hD.bot_mem, hD.top_mem, hD.inf_mem, hD.sup_mem, fun hx hy hz => WPL_ext (hD.distrib hx hy hz)⟩
          have hsup : Conjectures.Bsd.ShaAvImpossibleV1.AR.supported (closure (WPL.val ⁻¹' D)) =
              WPX.val ⁻¹' Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.supported (closure D) := by
            ext x
            change (∀ t, (⟨inst.cut x.val t⟩ : WPL inst.Obj) ∈ closure (hheO ⁻¹' D)) ↔
              (∀ t, inst.cut x.val t ∈ closure D)
            exact forall_congr' fun t => by
              rw [show closure (hheO ⁻¹' D) = hheO ⁻¹' closure D from (hheO.preimage_closure D).symm]
              rfl
          exact (hflatIff _).mpr (hsup ▸ scP.patch_flat hDp)
        scores_scale := fun {S} hS {c} hc => by
          have hmax : Conjectures.Bsd.ShaAvImpossibleV1.AR.MaxFlat (WPX.val ⁻¹' S) := by
            refine ⟨(hflatIff S).mp hS.1, fun T hT hsub x hx => ?_⟩
            have hT' : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.ConeFlat (WPX.mk ⁻¹' T) :=
              (hflatIff (WPX.mk ⁻¹' T)).mpr hT
            exact hS.2 hT' (fun y hy => hsub hy) hx
          obtain ⟨μ, hμ⟩ := scP.scores_scale hmax hc
          let ν : Measure (X → ℝ) := μ.map pull
          haveI : IsFiniteMeasure μ := hμ.finite
          haveI : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ pull
          refine ⟨ν, {
            finite := inferInstance
            mass := by
              rw [Measure.real_def]
              dsimp only [ν]
              rw [Measure.map_apply hmp MeasurableSet.univ, Set.preimage_univ]
              exact hμ.mass
            lp := fun hx => (memLp_map_measure_iff (measurable_pi_apply _).aestronglyMeasurable hmp.aemeasurable).mpr
              (hμ.lp hx)
            integral := fun {x} hx => by
              dsimp only [ν]
              rw [integral_map hmp.aemeasurable (measurable_pi_apply x).aestronglyMeasurable]
              exact hμ.integral hx
            integral_mul := fun {x y} hx hy => by
              dsimp only [ν]
              rw [integral_map hmp.aemeasurable (f := fun ω : X → ℝ => ω x * ω y)
                ((measurable_pi_apply x).mul (measurable_pi_apply y)).aestronglyMeasurable]
              exact hμ.integral_mul hx hy
            map_eval := fun {x} hx => by
              dsimp only [ν]
              rw [Measure.map_map (g := fun ω : X → ℝ => ω x) (measurable_pi_apply x) hmp]
              exact hμ.map_eval hx
            map_diff := fun {x y} hx hy => by
              dsimp only [ν]
              rw [Measure.map_map (g := fun ω : X → ℝ => ω y - ω x)
                ((measurable_pi_apply y).sub (measurable_pi_apply x)) hmp]
              exact hμ.map_diff hx hy
            ae_zero := (ae_map_iff hmp.aemeasurable (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)).mpr hμ.ae_zero
            ae_anchor := fun t => (ae_map_iff hmp.aemeasurable (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)).mpr (hμ.ae_anchor t)
            ae_inf := fun hx hy => (ae_map_iff hmp.aemeasurable (measurableSet_eq_fun (measurable_pi_apply _) ((measurable_pi_apply _).min (measurable_pi_apply _)))).mpr (hμ.ae_inf hx hy)
            ae_sup := fun hx hy => (ae_map_iff hmp.aemeasurable (measurableSet_eq_fun (measurable_pi_apply _) ((measurable_pi_apply _).max (measurable_pi_apply _)))).mpr (hμ.ae_sup hx hy)
            ae_shift := fun hx t => (ae_map_iff hmp.aemeasurable (measurableSet_eq_fun (measurable_pi_apply _) ((measurable_pi_apply _).add measurable_const))).mpr (hμ.ae_shift hx t)
            ae_dil := fun {x} hx {t} ht => (ae_map_iff hmp.aemeasurable (measurableSet_eq_fun (measurable_pi_apply _) (measurable_const.mul (measurable_pi_apply _)))).mpr (hμ.ae_dil hx ht)
            ae_cadd := fun {x y} hx hy => by
              have h := hμ.ae_cadd (x := ⟨x⟩) (y := ⟨y⟩) hx hy
              rw [show (Conjectures.Bsd.ShaAvImpossibleV1.AR.cadd (⟨x⟩ : WPX X) ⟨y⟩) =
                ⟨Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.cadd x y⟩ from WPX_ext (hcadd ⟨x⟩ ⟨y⟩)] at h
              exact (ae_map_iff hmp.aemeasurable (measurableSet_eq_fun (measurable_pi_apply _) ((measurable_pi_apply _).add (measurable_pi_apply _)))).mpr h
            ae_chord := fun {x y} hx hy t => by
              have h := hμ.ae_chord (x := ⟨x⟩) (y := ⟨y⟩) hx hy t
              rw [show (Conjectures.Bsd.ShaAvImpossibleV1.CAT.chord (⟨x⟩ : WPX X) ⟨y⟩ t) =
                ⟨Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.Transcendence.Schanuel.CAT.chord x y t⟩ from WPX_ext (chord_WPX X ⟨x⟩ ⟨y⟩ t)] at h
              exact (ae_map_iff hmp.aemeasurable (measurableSet_eq_fun (measurable_pi_apply _)
                ((measurable_const.mul (measurable_pi_apply _)).add (measurable_const.mul (measurable_pi_apply _))))).mpr h
            ae_ind := fun hU => (ae_map_iff hmp.aemeasurable
              ((measurableSet_eq_fun (measurable_pi_apply _) measurable_const).union
                (measurableSet_eq_fun (measurable_pi_apply _) measurable_const))).mpr (hμ.ae_ind hU)
            measure_seen := fun {U} hU => by
              rw [Measure.real_def]
              change ((μ.map pull) {ω : X → ℝ | ω (inst.ind U) = 1}).toReal = _
              rw [Measure.map_apply hmp (measurableSet_eq_fun (measurable_pi_apply (inst.ind U)) measurable_const)]
              exact hμ.measure_seen hU
            seen_cut := fun {x} hx t => by
              have h := hμ.seen_cut (x := ⟨x⟩) hx t
              rw [ae_eq_set] at h ⊢
              dsimp only [ν]
              have m1 : MeasurableSet (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.seen (inst.cut x t)) :=
                measurableSet_eq_fun (measurable_pi_apply (inst.ind (inst.cut x t))) measurable_const
              have m2 : MeasurableSet {ω : X → ℝ | t ≤ ω x} :=
                measurableSet_le measurable_const (measurable_pi_apply x)
              exact ⟨by rw [Measure.map_apply hmp (m1.diff m2)]; exact h.1,
                by rw [Measure.map_apply hmp (m2.diff m1)]; exact h.2⟩
            seen_bot := by
              have h := hμ.seen_bot
              rw [ae_eq_set] at h ⊢
              dsimp only [ν]
              have m1 : MeasurableSet (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.seen (⊥ : inst.Obj)) :=
                measurableSet_eq_fun (measurable_pi_apply (inst.ind ⊥)) measurable_const
              exact ⟨by rw [Measure.map_apply hmp (m1.diff MeasurableSet.empty)]; exact h.1,
                by rw [Measure.map_apply hmp (MeasurableSet.empty.diff m1)]; exact h.2⟩
            seen_top := by
              have h := hμ.seen_top
              rw [ae_eq_set] at h ⊢
              dsimp only [ν]
              have m1 : MeasurableSet (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.seen (⊤ : inst.Obj)) :=
                measurableSet_eq_fun (measurable_pi_apply (inst.ind ⊤)) measurable_const
              exact ⟨by rw [Measure.map_apply hmp (m1.diff MeasurableSet.univ)]; exact h.1,
                by rw [Measure.map_apply hmp (MeasurableSet.univ.diff m1)]; exact h.2⟩
            seen_inf := fun {U V} hU hV => by
              have h := hμ.seen_inf (U := ⟨U⟩) (V := ⟨V⟩) hU hV
              rw [ae_eq_set] at h ⊢
              dsimp only [ν]
              have mU : MeasurableSet (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.seen U) :=
                measurableSet_eq_fun (measurable_pi_apply (inst.ind U)) measurable_const
              have mV : MeasurableSet (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.seen V) :=
                measurableSet_eq_fun (measurable_pi_apply (inst.ind V)) measurable_const
              have mUV : MeasurableSet (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.seen (U ⊓ V)) :=
                measurableSet_eq_fun (measurable_pi_apply (inst.ind (U ⊓ V))) measurable_const
              exact ⟨by rw [Measure.map_apply hmp (mUV.diff (mU.inter mV))]; exact h.1,
                by rw [Measure.map_apply hmp ((mU.inter mV).diff mUV)]; exact h.2⟩
            seen_sup := fun {U V} hU hV => by
              have h := hμ.seen_sup (U := ⟨U⟩) (V := ⟨V⟩) hU hV
              rw [ae_eq_set] at h ⊢
              dsimp only [ν]
              have mU : MeasurableSet (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.seen U) :=
                measurableSet_eq_fun (measurable_pi_apply (inst.ind U)) measurable_const
              have mV : MeasurableSet (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.seen V) :=
                measurableSet_eq_fun (measurable_pi_apply (inst.ind V)) measurable_const
              have mUV : MeasurableSet (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.seen (U ⊔ V)) :=
                measurableSet_eq_fun (measurable_pi_apply (inst.ind (U ⊔ V))) measurable_const
              exact ⟨by rw [Measure.map_apply hmp (mUV.diff (mU.union mV))]; exact h.1,
                by rw [Measure.map_apply hmp ((mU.union mV).diff mUV)]; exact h.2⟩
            boolean := fun {A} hA => by
              obtain ⟨T, hTm, rfl⟩ := hA
              let fOp : (WPX X → ℝ) → (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.opposables S → ℝ) :=
                fun ω x => ω ⟨x.val⟩
              let gOp : (Conjectures.Bsd.ShaAvImpossibleV1.AR.opposables (WPX.val ⁻¹' S) → ℝ) →
                  (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.opposables S → ℝ) :=
                fun f x => f ⟨⟨x.val⟩, x.prop.1,
                  let ⟨y, hy, h0⟩ := x.prop.2
                  ⟨⟨y⟩, hy, WPX_ext ((hcadd ⟨x.val⟩ ⟨y⟩).trans h0)⟩⟩
              have hgM : Measurable gOp := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
              have hAp : MeasurableSet[Conjectures.Bsd.ShaAvImpossibleV1.AR.booleanEvents (WPX.val ⁻¹' S)]
                  (pull ⁻¹' ((fun ω (x : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.opposables S) => ω x) ⁻¹' T)) :=
                ⟨gOp ⁻¹' T, hgM hTm, rfl⟩
              obtain ⟨U, hU, hUeq⟩ := hμ.boolean hAp
              refine ⟨U.val, hU, ?_⟩
              have mA : MeasurableSet ((fun (ω : X → ℝ) (x : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.opposables S) => ω x) ⁻¹' T) :=
                (measurable_pi_iff.mpr fun _ => measurable_pi_apply _) hTm
              have mU : MeasurableSet (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.seen U.val) :=
                measurableSet_eq_fun (measurable_pi_apply (inst.ind U.val)) measurable_const
              rw [ae_eq_set] at hUeq ⊢
              dsimp only [ν]
              exact ⟨by rw [Measure.map_apply hmp (mU.diff mA)]; exact hUeq.1,
                by rw [Measure.map_apply hmp (mA.diff mU)]; exact hUeq.2⟩ }⟩
        chains_flat := fun {C D} hC hD => by
          have hC' : IsChain (· ≤ ·) (WPL.val ⁻¹' C) := fun a ha b hb hab => hC ha hb (fun h => hab (WPL_ext h))
          have hD' : IsChain (· ≤ ·) (WPL.val ⁻¹' D) := fun a ha b hb hab => hD ha hb (fun h => hab (WPL_ext h))
          obtain ⟨Sp, hmax, hCp, hDp⟩ := scP.chains_flat hC' hD'
          have hpre : WPX.val ⁻¹' (WPX.mk ⁻¹' Sp) = Sp := rfl
          refine ⟨WPX.mk ⁻¹' Sp, ⟨(hflatIff (WPX.mk ⁻¹' Sp)).mpr hmax.1, fun T hT hsub x hx => ?_⟩,
            fun U hU => hCp ⟨U⟩ hU, fun U hU => hDp ⟨U⟩ hU⟩
          exact hmax.2 ((hflatIff T).mp hT) (fun y hy => hsub hy) hx
        integrable_layer_pair := fun x y => scP.integrable_layer_pair ⟨x⟩ ⟨y⟩
        integral_layer_pair := fun x y => scP.integral_layer_pair ⟨x⟩ ⟨y⟩ }
    has := fun K inst =>
      letI : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.RankLat K := inst
      letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.RankLat (WPL K) := rankLatL2P K
      let ⟨h⟩ := ft.has (WPL K)
      letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.BTCone h.X := h.cone
      letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.Flags h.X := h.reads.toFlags
      letI : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.BTCone (WLX h.X) := btConeP2L h.X
      let hheO : WPL K ≃ₜ K := homeoLift WPL.val WPL.mk (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      ⟨{ X := WLX h.X
         cone := btConeP2L h.X
         cut := fun x t => (h.cut x.val t).val
         ind := fun U => ⟨h.ind ⟨U⟩⟩
         reads :=
           { isFil_cut := fun x =>
               have h1 := h.reads.isFil_cut x.val
               ⟨fun _ _ hab => h1.anti hab,
                 fun t => hheO.continuous.continuousAt.comp_continuousWithinAt (h1.left t), h1.tail⟩
             exists_cut := fun f hfl => by
               obtain ⟨x, hx⟩ := h.reads.exists_cut (fun t => ⟨f t⟩)
                 ⟨fun _ _ hab => hfl.anti hab,
                   fun t => hheO.symm.continuous.continuousAt.comp_continuousWithinAt (hfl.left t), hfl.tail⟩
               exact ⟨⟨x⟩, funext fun t => congrArg WPL.val (congrFun hx t)⟩
             le_iff_cut := h.reads.le_iff_cut
             len_eq_cut := fun x => h.reads.len_eq_cut x.val
             cut_zero := fun t => by
               have h0 := h.reads.cut_zero t
               change (h.cut (0 : h.X) t).val = _
               rw [h0]; split_ifs <;> rfl
             cut_shift := fun x s t => congrArg WPL.val (h.reads.cut_shift x.val s t)
             cut_dil := fun hs x t => congrArg WPL.val (h.reads.cut_dil hs x.val t)
             cut_ind := fun U t => by
               have hi := h.reads.cut_ind ⟨U⟩ t
               change (h.cut (h.ind ⟨U⟩) t).val = _
               rw [hi]; split_ifs <;> rfl } }⟩ }

/-! ## 5. Transport `Gate`, `Chamber`, `Balanced`, `ParamV`, `PacketV` -/

private def gateP2L :
    Conjectures.Bsd.ShaAvArenaV2.Gate →*
      Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.Gate where
  toFun g := ⟨g.perm, let ⟨J, hJ⟩ := g.finite; ⟨J, hJ.out, fun _ _ h => hJ.agree h⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private def gateL2P :
    Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.Gate →*
      Conjectures.Bsd.ShaAvArenaV2.Gate where
  toFun g := ⟨g.perm, let ⟨J, hJ⟩ := g.finite; ⟨J, hJ.out, fun _ _ h => hJ.agree h⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private def chamberP2L (z : Conjectures.Bsd.ShaAvImpossibleV1.Chamber) :
    Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.Chamber :=
  ⟨gateP2L z.gate, z.vec⟩

private def chamberL2P
    (z : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.Chamber) :
    Conjectures.Bsd.ShaAvImpossibleV1.Chamber :=
  ⟨gateL2P z.gate, z.vec⟩

private def paramP2L (u : Conjectures.Bsd.ShaAvCoarseV1.SAV.Param) :
    Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.Param :=
  ⟨u.t, u.t_big⟩

private def paramVP2L (u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV) :
    Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.ParamV :=
  { base := paramP2L u.base
    dim := u.dim
    Y := u.Y
    i := u.i
    dim_pos := u.dim_pos
    t_eq' := u.t_eq'
    y_big := u.y_big
    y_small := u.y_small
    steps_bound := u.steps_bound }

private def regP2L {α : Type*} (r : Conjectures.Bsd.ShaAvArenaV2.Reg α) :
    Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.Reg α :=
  ⟨r.bits, r.code⟩

private def packetP2L {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
    (p : Conjectures.Bsd.ShaAvImpossibleV1.PacketV u) :
    Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.PacketV (paramVP2L u) :=
  { m := regP2L p.m
    b := regP2L p.b
    disj := p.disj }

private lemma balL2P {α : Type*} {r : Conjectures.Bsd.ShaAvArenaV2.TapeBits → α}
    (h : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.Balanced r) :
    Conjectures.Bsd.ShaAvImpossibleV1.Balanced r :=
  { isLocal := h.isLocal, finite := h.finite, prob_eq := h.prob_eq }

private lemma p263_reading_presents {α : Type*} {r : Conjectures.Bsd.ShaAvArenaV2.TapeBits → α}
    (h : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.Balanced r) :
    ∃ g S, Conjectures.Bsd.ShaAvImpossibleV1.Presents r g S ∧
      Conjectures.Bsd.ShaAvImpossibleV1.reading r = ⟨g, Conjectures.Bsd.ShaAvImpossibleV1.ones S⟩ := by
  unfold Conjectures.Bsd.ShaAvImpossibleV1.reading
  split
  next e => exact ⟨_, _, e.choose_spec.choose_spec.1, rfl⟩
  next e =>
    exfalso
    obtain ⟨B, hB, hmin⟩ := h.isLocal.minimal
    obtain ⟨q, hq⟩ := h.exists_reg hB
    obtain ⟨g, hg, hp⟩ := h.exists_gate_on q.balanced hB (q.dep.mono hq)
    exact e ⟨gateL2P g, q.bits,
      fun x y => by change _ ↔ r (g.perm x) = r (g.perm y); rw [hp x, hp y]; exact q.eq_iff.symm,
      fun J hJ =>
        have hc : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.Chamber.On
            ⟨g, Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.ones q.bits⟩ J :=
          Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.Chamber.On.mono
            ⟨hg, by simpa using hq⟩ (hmin J hJ)
        ⟨⟨hc.gate.out, fun _ _ hx => hc.gate.agree hx⟩, hc.support⟩⟩

/-! ## 6. Canonical `F` isomorphism and `Site`/`TensorModel`/`digitV` bridge -/

private lemma cut_eq_assemble_P [Conjectures.Bsd.ShaAvImpossibleV1.FlagTheory.{1}]
    {K : Type 1} [Conjectures.Bsd.ShaAvImpossibleV1.AR.RankLat K]
    {f : ℝ → K} (hf : Conjectures.Bsd.ShaAvImpossibleV1.AR.IsFil f) :
    Conjectures.Bsd.ShaAvImpossibleV1.AR.cut
      (Conjectures.Bsd.ShaAvImpossibleV1.AR.assemble (Conjectures.Bsd.ShaAvImpossibleV1.F K) f) = f := by
  unfold Conjectures.Bsd.ShaAvImpossibleV1.AR.assemble
  rw [dif_pos hf]
  exact (Conjectures.Bsd.ShaAvImpossibleV1.AR.exists_cut (X := Conjectures.Bsd.ShaAvImpossibleV1.F K) f hf).choose_spec

private lemma cut_eq_assemble_L
    [Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.FlagTheory.{1}]
    {K : Type 1} [Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.RankLat K]
    {f : ℝ → K} (hf : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.IsFil f) :
    Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.cut
      (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.assemble
        (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.F K) f) = f := by
  unfold Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.assemble
  rw [dif_pos hf]
  exact (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.exists_cut
    (X := Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.F K) f hf).choose_spec

private lemma eq_of_cut_eq_P [Conjectures.Bsd.ShaAvImpossibleV1.FlagTheory.{1}]
    {K : Type 1} [Conjectures.Bsd.ShaAvImpossibleV1.AR.RankLat K]
    {x y : Conjectures.Bsd.ShaAvImpossibleV1.F K}
    (h : ∀ t, Conjectures.Bsd.ShaAvImpossibleV1.AR.cut x t = Conjectures.Bsd.ShaAvImpossibleV1.AR.cut y t) : x = y :=
  le_antisymm
    (Conjectures.Bsd.ShaAvImpossibleV1.AR.le_iff_cut.mpr fun t => (h t).le)
    (Conjectures.Bsd.ShaAvImpossibleV1.AR.le_iff_cut.mpr fun t => (h t).ge)

private lemma eq_of_cut_eq_L
    [Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.FlagTheory.{1}]
    {K : Type 1} [Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.RankLat K]
    {x y : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.F K}
    (h : ∀ t, Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.cut x t =
      Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.cut y t) : x = y :=
  le_antisymm
    (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.le_iff_cut.mpr fun t => (h t).le)
    (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.le_iff_cut.mpr fun t => (h t).ge)

private def orderIsoWLL {α : Type 1} [Conjectures.Bsd.ShaAvImpossibleV1.AR.RankLat α] (e : α ≃o α) :
    letI := rankLatP2L α
    WLL α ≃o WLL α :=
  letI := rankLatP2L α
  { toFun := fun a => ⟨e a.val⟩
    invFun := fun a => ⟨e.symm a.val⟩
    left_inv := fun a => WLL_ext (e.symm_apply_apply a.val)
    right_inv := fun a => WLL_ext (e.apply_symm_apply a.val)
    map_rel_iff' := e.map_rel_iff' }

private def gateActP2L {α : Type 1} [Conjectures.Bsd.ShaAvImpossibleV1.AR.RankLat α]
    (ρ : Conjectures.Bsd.ShaAvImpossibleV1.GateAction α) :
    letI := rankLatP2L α
    Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.GateAction (WLL α) :=
  letI := rankLatP2L α
  { toFun := fun g => ⟨orderIsoWLL (ρ (gateL2P g)).toOrderIso, fun a => (ρ (gateL2P g)).len_eq a.val⟩
    map_one' := Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.RIso.ext fun a =>
      WLL_ext (congrArg (fun r : Conjectures.Bsd.ShaAvImpossibleV1.RIso α α => r a.val) ρ.map_one)
    map_mul' := fun g h => Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.RIso.ext fun a =>
      WLL_ext (congrArg (fun r : Conjectures.Bsd.ShaAvImpossibleV1.RIso α α => r a.val)
        (ρ.map_mul (gateL2P g) (gateL2P h))) }

private lemma isFil_rIso_P [Conjectures.Bsd.ShaAvImpossibleV1.FlagTheory.{1}]
    {K : Type 1} [Conjectures.Bsd.ShaAvImpossibleV1.AR.RankLat K]
    (e : Conjectures.Bsd.ShaAvImpossibleV1.RIso K K) {f : ℝ → K}
    (hf : Conjectures.Bsd.ShaAvImpossibleV1.AR.IsFil f) :
    Conjectures.Bsd.ShaAvImpossibleV1.AR.IsFil (fun t => e (f t)) := by
  have hiso : Isometry e := Isometry.of_dist_eq fun a b => by
    rw [Conjectures.Bsd.ShaAvImpossibleV1.AR.RankLat.dist_eq_d1,
      Conjectures.Bsd.ShaAvImpossibleV1.AR.RankLat.dist_eq_d1]
    simp only [Conjectures.Bsd.ShaAvImpossibleV1.AR.d1, Conjectures.Bsd.ShaAvImpossibleV1.AR.gap]
    change (Conjectures.Bsd.ShaAvImpossibleV1.AR.len (e a) - Conjectures.Bsd.ShaAvImpossibleV1.AR.len (e a ⊓ e b)) +
        (Conjectures.Bsd.ShaAvImpossibleV1.AR.len (e b) - Conjectures.Bsd.ShaAvImpossibleV1.AR.len (e b ⊓ e a)) = _
    have h1 : e a ⊓ e b = e (a ⊓ b) := (e.toOrderIso.map_inf a b).symm
    have h2 : e b ⊓ e a = e (b ⊓ a) := (e.toOrderIso.map_inf b a).symm
    rw [h1, h2, e.len_eq, e.len_eq, e.len_eq, e.len_eq]
  refine ⟨fun _ _ h => e.toOrderIso.monotone (hf.anti h),
    fun t => hiso.continuous.continuousAt.comp_continuousWithinAt (hf.left t), ?_⟩
  refine hf.tail.congr (Filter.Eventually.of_forall fun t => ?_)
  have htop : e ⊤ = ⊤ := e.toOrderIso.map_top
  change (1 + |t|) * (Conjectures.Bsd.ShaAvImpossibleV1.AR.len (f t) - if t ≤ 0 then Conjectures.Bsd.ShaAvImpossibleV1.AR.total K else 0) =
    (1 + |t|) * (Conjectures.Bsd.ShaAvImpossibleV1.AR.len (e (f t)) - if t ≤ 0 then Conjectures.Bsd.ShaAvImpossibleV1.AR.total K else 0)
  rw [e.len_eq]

private lemma isFil_rIso_L
    [Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.FlagTheory.{1}]
    {K : Type 1} [Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.RankLat K]
    (e : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.RIso K K)
    {f : ℝ → K}
    (hf : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.IsFil f) :
    Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.IsFil (fun t => e (f t)) := by
  have hiso : Isometry e := Isometry.of_dist_eq fun a b => by
    rw [Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.RankLat.dist_eq_d1,
      Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.RankLat.dist_eq_d1]
    simp only [Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.d1,
      Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.gap]
    change (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.len (e a) -
          Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.len (e a ⊓ e b)) +
        (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.len (e b) -
          Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.len (e b ⊓ e a)) = _
    have h1 : e a ⊓ e b = e (a ⊓ b) := (e.toOrderIso.map_inf a b).symm
    have h2 : e b ⊓ e a = e (b ⊓ a) := (e.toOrderIso.map_inf b a).symm
    rw [h1, h2, e.len_eq, e.len_eq, e.len_eq, e.len_eq]
  refine ⟨fun _ _ h => e.toOrderIso.monotone (hf.anti h),
    fun t => hiso.continuous.continuousAt.comp_continuousWithinAt (hf.left t), ?_⟩
  refine hf.tail.congr (Filter.Eventually.of_forall fun t => ?_)
  have htop : e ⊤ = ⊤ := e.toOrderIso.map_top
  simp only [Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.tailLen]
  split_ifs
  · congr 1
    change Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.len (f t) -
        Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.len (⊤ : K) =
      Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.len (e (f t)) -
        Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.len (⊤ : K)
    rw [← htop, e.len_eq, e.len_eq]
  · congr 1; exact congrArg (· - 0) (e.len_eq (f t)).symm

private theorem with_digitV_eq
    [ft : Conjectures.Bsd.ShaAvImpossibleV1.FlagTheory.{1}]
    {V B : Type} [Fintype V] {w : V → ℝ}
    {s : Conjectures.Bsd.ShaAvImpossibleV1.Ops.Site w B}
    (T : Conjectures.Bsd.ShaAvImpossibleV1.TensorModel s)
    {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
    (q : V → Fin u.d → Conjectures.Bsd.ShaAvArenaV2.pΓ u) :
    letI : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.FlagTheory.{1} :=
      flagTheoryToL ft
    ∃ (sL : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.Ops.Site w B)
      (TL : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.TensorModel sL),
      ∀ (p : Conjectures.Bsd.ShaAvImpossibleV1.PacketV u) (e : Fin u.d → ℤ),
        TL.digitV (u := paramVP2L u) q (packetP2L p) e = T.digitV q p e := by
  letI : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.FlagTheory.{1} :=
    flagTheoryToL ft
  letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.RankLat s.L := s.rankLat
  letI : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.RankLat (WLL s.L) :=
    rankLatP2L s.L
  let hheO : WLL s.L ≃ₜ s.L :=
    homeoLift WLL.val WLL.mk (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  let toL (x : Conjectures.Bsd.ShaAvImpossibleV1.F s.L) :
      Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.F (WLL s.L) :=
    Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.assemble _
      (fun t => (⟨Conjectures.Bsd.ShaAvImpossibleV1.AR.cut x t⟩ : WLL s.L))
  let toP (y : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.F (WLL s.L)) :
      Conjectures.Bsd.ShaAvImpossibleV1.F s.L :=
    Conjectures.Bsd.ShaAvImpossibleV1.AR.assemble _
      (fun t => (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.cut y t).val)
  have hfil_toL (x : Conjectures.Bsd.ShaAvImpossibleV1.F s.L) :
      Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.IsFil
        (fun t => (⟨Conjectures.Bsd.ShaAvImpossibleV1.AR.cut x t⟩ : WLL s.L)) :=
    have hf := Conjectures.Bsd.ShaAvImpossibleV1.AR.isFil_cut x
    ⟨fun _ _ h => hf.anti h,
      fun t => hheO.symm.continuous.continuousAt.comp_continuousWithinAt (hf.left t), hf.tail⟩
  have hfil_toP (y : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.F (WLL s.L)) :
      Conjectures.Bsd.ShaAvImpossibleV1.AR.IsFil
        (fun t => (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.cut y t).val) :=
    have hf := Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.isFil_cut y
    ⟨fun _ _ h => hf.anti h,
      fun t => hheO.continuous.continuousAt.comp_continuousWithinAt (hf.left t), hf.tail⟩
  have hcut_toL (x : Conjectures.Bsd.ShaAvImpossibleV1.F s.L) (t : ℝ) :
      Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.cut (toL x) t =
        ⟨Conjectures.Bsd.ShaAvImpossibleV1.AR.cut x t⟩ :=
    congrFun (cut_eq_assemble_L (hfil_toL x)) t
  have hcut_toP (y : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.F (WLL s.L)) (t : ℝ) :
      Conjectures.Bsd.ShaAvImpossibleV1.AR.cut (toP y) t =
        (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.cut y t).val :=
    congrFun (cut_eq_assemble_P (hfil_toP y)) t
  have hleft (x : Conjectures.Bsd.ShaAvImpossibleV1.F s.L) : toP (toL x) = x :=
    eq_of_cut_eq_P fun t => by rw [hcut_toP, hcut_toL]
  have hright (y : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.F (WLL s.L)) :
      toL (toP y) = y :=
    eq_of_cut_eq_L fun t => by rw [hcut_toL, hcut_toP]; exact WLL_ext rfl
  have hle (x y : Conjectures.Bsd.ShaAvImpossibleV1.F s.L) : toL x ≤ toL y ↔ x ≤ y := by
    rw [Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.le_iff_cut,
      Conjectures.Bsd.ShaAvImpossibleV1.AR.le_iff_cut]
    exact forall_congr' fun t => by rw [hcut_toL, hcut_toL]; rfl
  have hleP (x y : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.F (WLL s.L)) :
      toP x ≤ toP y ↔ x ≤ y := by rw [← hle (toP x) (toP y), hright, hright]
  have hlen (x : Conjectures.Bsd.ShaAvImpossibleV1.F s.L) :
      Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.len (toL x) =
        Conjectures.Bsd.ShaAvImpossibleV1.AR.len x := by
    rw [Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.len_eq_cut,
      Conjectures.Bsd.ShaAvImpossibleV1.AR.len_eq_cut]
    congr 1; funext t
    have hct := hcut_toL x t
    change (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.len
          (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.cut (toL x) t) -
        if t ≤ 0 then Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.total (WLL s.L) else 0) =
      (Conjectures.Bsd.ShaAvImpossibleV1.AR.len (Conjectures.Bsd.ShaAvImpossibleV1.AR.cut x t) -
        if t ≤ 0 then Conjectures.Bsd.ShaAvImpossibleV1.AR.total s.L else 0)
    rw [hct]; rfl
  have hzero : toL 0 = 0 :=
    eq_of_cut_eq_L fun t => by
      rw [hcut_toL, Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.cut_zero,
        Conjectures.Bsd.ShaAvImpossibleV1.AR.cut_zero]
      split_ifs <;> rfl
  have hshift (x : Conjectures.Bsd.ShaAvImpossibleV1.F s.L) (r : ℝ) :
      toL (Conjectures.Bsd.ShaAvImpossibleV1.AR.shift x r) =
        Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.shift (toL x) r :=
    eq_of_cut_eq_L fun t => by
      rw [hcut_toL, Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.cut_shift,
        hcut_toL, Conjectures.Bsd.ShaAvImpossibleV1.AR.cut_shift]
  have hdil (x : Conjectures.Bsd.ShaAvImpossibleV1.F s.L) {r : ℝ} (hr : 0 ≤ r) :
      toL (Conjectures.Bsd.ShaAvImpossibleV1.AR.dil r x) =
        Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.dil r (toL x) := by
    rcases eq_or_lt_of_le hr with rfl | hpos
    · rw [Conjectures.Bsd.ShaAvImpossibleV1.AR.dil_nonpos le_rfl,
        Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.dil_nonpos le_rfl, hzero]
    · exact eq_of_cut_eq_L fun t => by
        rw [hcut_toL, Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.cut_dil hpos,
          hcut_toL, Conjectures.Bsd.ShaAvImpossibleV1.AR.cut_dil hpos]
  have hinf (x y : Conjectures.Bsd.ShaAvImpossibleV1.F s.L) : toL (x ⊓ y) = toL x ⊓ toL y :=
    eq_of_cut_eq_L fun t => by
      rw [hcut_toL, Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.CutTheory.cut_inf,
        hcut_toL, hcut_toL, Conjectures.Bsd.ShaAvImpossibleV1.AR.CutTheory.cut_inf]; rfl
  have hdist (x y : Conjectures.Bsd.ShaAvImpossibleV1.F s.L) : dist (toL x) (toL y) = dist x y := by
    have hgap (a b : Conjectures.Bsd.ShaAvImpossibleV1.F s.L) :
        Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.gap (toL a) (toL b) =
          Conjectures.Bsd.ShaAvImpossibleV1.AR.gap a b := by
      rw [Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.gap,
        Conjectures.Bsd.ShaAvImpossibleV1.AR.gap, ← hinf, hlen, hlen]
    have hcall (a b : Conjectures.Bsd.ShaAvImpossibleV1.F s.L) (r : ℝ) :
        Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.call (toL a) (toL b) r =
          Conjectures.Bsd.ShaAvImpossibleV1.AR.call a b r := by
      rw [Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.call,
        Conjectures.Bsd.ShaAvImpossibleV1.AR.call, ← hshift, hgap]
    have harea (a b : Conjectures.Bsd.ShaAvImpossibleV1.F s.L) :
        Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.area (toL a) (toL b) =
          Conjectures.Bsd.ShaAvImpossibleV1.AR.area a b := by
      change (2 * ∫ r in Ioi 0,
            Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.call (toL a) (toL b) r +
            Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.call (toL b) (toL a) r) =
        (2 * ∫ r in Ioi 0,
            Conjectures.Bsd.ShaAvImpossibleV1.AR.call a b r +
            Conjectures.Bsd.ShaAvImpossibleV1.AR.call b a r)
      congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun r _ => by rw [hcall, hcall]
    have hsq : dist (toL x) (toL y) ^ 2 = dist x y ^ 2 := by
      have hL := Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.area_bt (toL x) (toL y)
      have hP := (Conjectures.Bsd.ShaAvImpossibleV1.AR.LawTheory.area_eq_iff (Conjectures.Bsd.ShaAvImpossibleV1.AR.BT.tight x)).mpr
        (Conjectures.Bsd.ShaAvImpossibleV1.AR.BT.tight y)
      exact hL.symm.trans ((harea x y).trans hP)
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  have hdistP (x y : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.F (WLL s.L)) :
      dist (toP x) (toP y) = dist x y := by rw [← hdist (toP x) (toP y), hright, hright]
  have hpair (x y : Conjectures.Bsd.ShaAvImpossibleV1.F s.L) :
      Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.pair (toL x) (toL y) =
        Conjectures.Bsd.ShaAvImpossibleV1.AR.pair x y := by
    simp only [Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.pair,
      Conjectures.Bsd.ShaAvImpossibleV1.AR.pair,
      Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.size,
      Conjectures.Bsd.ShaAvImpossibleV1.AR.size, ← hzero, hdist]
  have hchord (x y : Conjectures.Bsd.ShaAvImpossibleV1.F s.L) (t : I) :
      toL (Conjectures.Bsd.ShaAvImpossibleV1.CAT.chord x y t) =
        Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.Transcendence.Schanuel.CAT.chord (toL x) (toL y) t :=
    Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.Transcendence.Schanuel.CAT.eq_chord
      (by rw [hdist, Conjectures.Bsd.ShaAvImpossibleV1.CAT.dist_chord_left, hdist])
      (by rw [hdist, Conjectures.Bsd.ShaAvImpossibleV1.CAT.dist_chord_right, hdist])
  have hcadd (x y : Conjectures.Bsd.ShaAvImpossibleV1.F s.L) :
      toL (Conjectures.Bsd.ShaAvImpossibleV1.AR.cadd x y) =
        Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.cadd (toL x) (toL y) := by
    change toL (Conjectures.Bsd.ShaAvImpossibleV1.AR.dil 2 (Conjectures.Bsd.ShaAvImpossibleV1.CAT.chord x y _)) =
      Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.dil 2
        (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.Transcendence.Schanuel.CAT.chord (toL x) (toL y) _)
    rw [hdil _ (by norm_num), hchord]
  have hdispl (x y : Conjectures.Bsd.ShaAvImpossibleV1.F s.L) :
      Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.displ (toL x) (toL y) =
        Conjectures.Bsd.ShaAvImpossibleV1.AR.displ x y := by
    have hcall (r : ℝ) :
        Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.call (toL x) (toL y) r =
          Conjectures.Bsd.ShaAvImpossibleV1.AR.call x y r := by
      rw [Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.call,
        Conjectures.Bsd.ShaAvImpossibleV1.AR.call, ← hshift,
        Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.gap,
        Conjectures.Bsd.ShaAvImpossibleV1.AR.gap, ← hinf, hlen, hlen]
    unfold Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.displ
      Conjectures.Bsd.ShaAvImpossibleV1.AR.displ
    congr 1; funext μ
    exact propext (and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun r => by rw [hcall]; rfl)
  have hgateAct (g : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.Gate)
      (x : Conjectures.Bsd.ShaAvImpossibleV1.F s.L) :
      Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.gateAct
        (gateActP2L s.meter.action) g (toL x) = toL (s.meter.act (gateL2P g) x) := by
    refine eq_of_cut_eq_L fun t => ?_
    have hL := congrFun (cut_eq_assemble_L (isFil_rIso_L (gateActP2L s.meter.action g)
      (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.isFil_cut (toL x)))) t
    have hP := congrFun (cut_eq_assemble_P (isFil_rIso_P (s.meter.action (gateL2P g))
      (Conjectures.Bsd.ShaAvImpossibleV1.AR.isFil_cut x))) t
    refine hL.trans ?_
    rw [hcut_toL]
    exact (congrArg WLL.mk (hP.symm)).trans (hcut_toL _ t).symm
  have hrate : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.rate
      (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.F (WLL s.L)) =
      Conjectures.Bsd.ShaAvImpossibleV1.AR.rate (Conjectures.Bsd.ShaAvImpossibleV1.F s.L) := by
    have h1 := Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.rate_F (WLL s.L)
    have h2 : Conjectures.Bsd.ShaAvImpossibleV1.AR.rate (Conjectures.Bsd.ShaAvImpossibleV1.F s.L) =
        Conjectures.Bsd.ShaAvImpossibleV1.AR.total s.L :=
      (Conjectures.Bsd.ShaAvImpossibleV1.AR.CutTheory.total_obj (X := Conjectures.Bsd.ShaAvImpossibleV1.F s.L)).symm
    rw [h1, h2]; rfl
  let mL : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.Meter
      (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.F (WLL s.L)) := {
    action := gateActP2L s.meter.action
    dial := fun v => toL (s.meter.dial v)
    dial_zero := by rw [s.meter.dial_zero, hzero]
    dial_dist_sq := fun a b => by rw [hdist, s.meter.dial_dist_sq, hrate]; rfl
    dial_law := fun a => by rw [← hzero, hdispl, s.meter.dial_law, hrate]; rfl
    pos := fun S T g h => by
      rw [hgateAct]
      exact congrArg toL (s.meter.pos S T (gateL2P g) h)
    neg := fun S T g h => by
      rw [hgateAct]
      exact congrArg toL (s.meter.neg S T (gateL2P g) h)
  }
  have heval (z : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.Chamber) :
      mL.eval z = toL (s.meter.eval (chamberL2P z)) := hgateAct z.gate (s.meter.dial z.vec)
  have hCh {A : Set ℕ} {x : Conjectures.Bsd.ShaAvImpossibleV1.F s.L} :
      mL.Ch A (toL x) ↔ s.meter.Ch A x := by
    constructor
    · rintro ⟨z, hz, he⟩
      refine ⟨chamberL2P z, ⟨⟨hz.gate.out, fun _ _ h => hz.gate.agree h⟩, hz.support⟩, ?_⟩
      rw [heval] at he
      have := congrArg toP he; rwa [hleft, hleft] at this
    · rintro ⟨z, hz, he⟩
      refine ⟨chamberP2L z, ⟨⟨hz.gate.out, fun _ _ h => hz.gate.agree h⟩, hz.support⟩, ?_⟩
      rw [heval, show chamberL2P (chamberP2L z) = z from rfl, he]
  have hlaw_lift (f : (V → Conjectures.Bsd.ShaAvImpossibleV1.F s.L) → Conjectures.Bsd.ShaAvImpossibleV1.F s.L)
      (hf : Conjectures.Bsd.ShaAvImpossibleV1.Ops.PriceLaw w s.meter f) :
      Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.Ops.PriceLaw w mL
        (fun x => toL (f (fun v => toP (x v)))) := {
    zero := by
      have h0 : (fun v : V => toP ((0 : V → _) v)) = 0 := funext fun _ => by change toP 0 = 0; rw [← hzero, hleft]
      change toL (f (fun v : V => toP ((0 : V → _) v))) = 0
      rw [h0, hf.zero, hzero]
    lip := fun x y => by
      rw [hdist]; exact (hf.lip _ _).trans_eq (Finset.sum_congr rfl fun _ _ => by rw [hdistP])
    mono := fun _ _ h => (hle _ _).mpr (hf.mono fun v => (hleP _ _).mpr (h v))
    cash := fun x r => by
      have hs : (fun v => toP (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.shift (x v) (r v))) =
          fun v => Conjectures.Bsd.ShaAvImpossibleV1.AR.shift (toP (x v)) (r v) :=
        funext fun v => by rw [← hright (x v), ← hshift, hleft, hleft]
      rw [hs, hf.cash, hshift]
    trace := fun x => by
      rw [hlen, hf.trace]; exact Finset.sum_congr rfl fun v _ => by rw [← hlen, hright]
    act := fun x g => by
      have ha : (fun v => toP (mL.act g (x v))) = fun v => s.meter.act (gateL2P g) (toP (x v)) :=
        funext fun v => by
          change toP (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.gateAct
            (gateActP2L s.meter.action) g (x v)) = _
          rw [← hright (x v), hgateAct, hleft, hleft]
      change toL (f (fun v => toP (mL.act g (x v)))) =
        Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.gateAct
          (gateActP2L s.meter.action) g (toL (f (fun v => toP (x v))))
      rw [ha, hf.act, hgateAct]
    diag := fun z => by
      have he : (fun _ : V => toP (mL.eval z)) = fun _ => s.meter.eval (chamberL2P z) :=
        funext fun _ => by rw [heval, hleft]
      rw [he, hf.diag, heval]
  }
  let sL : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.Ops.Site w B := {
    w_pos := s.w_pos
    w_sum := s.w_sum
    budget := s.budget
    budget_nonneg := s.budget_nonneg
    L := WLL s.L
    rankLat := rankLatP2L s.L
    total_one := s.total_one
    meter := mL
    price := fun x => toL (s.price (fun v => toP (x v)))
    aux := fun x => toL (s.aux (toP x))
    law := hlaw_lift s.price s.law
    price_inc := fun {A J} h c d hc hd => by
      have hsub := s.price_inc h (fun v => chamberL2P (c v)) (fun v => chamberL2P (d v))
        (fun v => ⟨⟨(hc v).gate.out, fun _ _ hx => (hc v).gate.agree hx⟩, (hc v).support⟩)
        (fun v => ⟨⟨(hd v).gate.out, fun _ _ hx => (hd v).gate.agree hx⟩, (hd v).support⟩)
      have hec : (fun v => toP (mL.eval (c v))) = s.meter.eval ∘ fun v => chamberL2P (c v) :=
        funext fun v => by rw [heval, hleft]; rfl
      have hed : (fun v => toP (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.cadd (mL.eval (c v)) (mL.eval (d v)))) =
          fun v => Conjectures.Bsd.ShaAvImpossibleV1.AR.cadd (s.meter.eval (chamberL2P (c v))) (s.meter.eval (chamberL2P (d v))) :=
        funext fun v => by rw [heval, heval, ← hcadd, hleft]
      change Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.size
          (toL (s.price (fun v => toP (mL.eval (c v))))) ^ 2 ≤
        Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.pair
          (toL (s.price (fun v => toP (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.cadd (mL.eval (c v)) (mL.eval (d v))))))
          (toL (s.price (fun v => toP (mL.eval (c v)))))
      have hsz : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.size
          (toL (s.price (s.meter.eval ∘ fun v => chamberL2P (c v)))) =
          Conjectures.Bsd.ShaAvImpossibleV1.AR.size (s.price (s.meter.eval ∘ fun v => chamberL2P (c v))) := by
        rw [Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.size,
          Conjectures.Bsd.ShaAvImpossibleV1.AR.size, ← hzero, hdist]
      rw [hec, hed, hsz, hpair]
      exact hsub
    aux_act := fun x g => by
      have ha : toP (mL.act g x) = s.meter.act (gateL2P g) (toP x) := by
        change toP (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.gateAct
          (gateActP2L s.meter.action) g x) = _
        rw [← hright x, hgateAct, hleft, hleft]
      change toL (s.aux (toP (mL.act g x))) =
        Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.gateAct
          (gateActP2L s.meter.action) g (toL (s.aux (toP x)))
      rw [ha, s.aux_act, hgateAct]
    aux_size := fun x => by
      change Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.size (toL (s.aux (toP x))) ≤
        Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.size x
      rw [Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.size, ← hzero, hdist,
        ← hright x, Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.size, ← hzero, hdist, hright x]
      exact s.aux_size (toP x)
    aux_asymptote := fun x => by
      have hcont : Continuous toL := (Isometry.of_dist_eq (fun a b => hdist a b)).continuous
      have ht := (hcont.tendsto (toP x)).comp (s.aux_asymptote (toP x))
      rw [hright] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      change toL (Conjectures.Bsd.ShaAvImpossibleV1.AR.dil r⁻¹ (s.aux (Conjectures.Bsd.ShaAvImpossibleV1.AR.dil r (toP x)))) =
        Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.dil r⁻¹
          (toL (s.aux (toP (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.dil r x))))
      rw [hdil _ (inv_nonneg.mpr hr.le),
        show toP (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.dil r x) =
          Conjectures.Bsd.ShaAvImpossibleV1.AR.dil r (toP x) by rw [← hright x, ← hdil _ hr.le, hleft, hleft]]
  }
  let blkL : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.BlockSystem (WLL s.L) := {
    total_eq := T.block.total_eq
    lattice := fun A =>
      { carrier := WLL.val ⁻¹' (T.block.lattice A)
        supClosed' := fun _ ha _ hb => (T.block.lattice A).supClosed ha hb
        infClosed' := fun _ ha _ hb => (T.block.lattice A).infClosed ha hb
        sSupClosed' := fun S hS => by
          change sSup (WLL.val '' S) ∈ T.block.lattice A
          exact (T.block.lattice A).sSupClosed (by rintro _ ⟨a, ha, rfl⟩; exact hS ha)
        sInfClosed' := fun S hS => by
          change sInf (WLL.val '' S) ∈ T.block.lattice A
          exact (T.block.lattice A).sInfClosed (by rintro _ ⟨a, ha, rfl⟩; exact hS ha) }
    mono := fun _ _ h _ ha => T.block.mono h ha
    indep := fun h _ _ hx hy => T.block.indep h hx hy
  }
  have hOn {A : Set ℕ} {x : Conjectures.Bsd.ShaAvImpossibleV1.F s.L} :
      blkL.On A (toL x) ↔ T.block.On A x := forall_congr' fun t => by rw [hcut_toL]; rfl
  let TL : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.TensorModel sL := {
    block := blkL
    phi := fun x => toL (T.phi (fun v => toP (x v)))
    law := hlaw_lift T.phi T.law
    dilate := fun x r => by
      rcases le_or_gt r 0 with hr | hr
      · have hd0 : (fun v : V => toP (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.dil r (x v))) =
            fun v => Conjectures.Bsd.ShaAvImpossibleV1.AR.dil r (toP (x v)) :=
          funext fun v => by
            rw [Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.dil_nonpos hr,
              Conjectures.Bsd.ShaAvImpossibleV1.AR.dil_nonpos hr, ← hzero, hleft]
        change toL (T.phi (fun v => toP (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.dil r (x v)))) = _
        rw [hd0, T.dilate, Conjectures.Bsd.ShaAvImpossibleV1.AR.dil_nonpos hr,
          Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.dil_nonpos hr, hzero]
      · have hd1 : (fun v : V => toP (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.dil r (x v))) =
            fun v => Conjectures.Bsd.ShaAvImpossibleV1.AR.dil r (toP (x v)) :=
          funext fun v => by rw [← hright (x v), ← hdil _ hr.le, hleft, hleft]
        rw [hd1, T.dilate, hdil _ hr.le]
    ch_on := fun {A x} hx => by rw [← hright x] at hx ⊢; exact hOn.mpr (T.ch_on (hCh.mp hx))
    price_on := fun {A x} hx => hOn.mpr (T.price_on fun v => hCh.mp (by rw [hright]; exact hx v))
    phi_on := fun {A x} hx => hOn.mpr (T.phi_on fun v => hCh.mp (by rw [hright]; exact hx v))
    price_add := fun {A D} h {x y} hx hy => by
      have hadd : (fun v => toP (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.cadd (x v) (y v))) =
          fun v => Conjectures.Bsd.ShaAvImpossibleV1.AR.cadd (toP (x v)) (toP (y v)) :=
        funext fun v => by rw [← hright (x v), ← hright (y v), ← hcadd, hleft, hleft, hleft]
      change toL (s.price _) = _
      rw [hadd, T.price_add h (fun v => hCh.mp (by rw [hright]; exact hx v)) (fun v => hCh.mp (by rw [hright]; exact hy v)), hcadd]
    phi_add := fun {A D} h {x y} hx hy => by
      have hadd : (fun v => toP (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.cadd (x v) (y v))) =
          fun v => Conjectures.Bsd.ShaAvImpossibleV1.AR.cadd (toP (x v)) (toP (y v)) :=
        funext fun v => by rw [← hright (x v), ← hright (y v), ← hcadd, hleft, hleft, hleft]
      change toL (T.phi _) = _
      rw [hadd, T.phi_add h (fun v => hCh.mp (by rw [hright]; exact hx v)) (fun v => hCh.mp (by rw [hright]; exact hy v)), hcadd]
    tensor := fun {A J} h {x x' y y'} hx hx' hy hy' => by
      rw [heval x, heval x', heval y, heval y', ← hcadd, ← hcadd, hdist, hdist, hdist]
      exact T.tensor h
        (x := chamberL2P x) (x' := chamberL2P x') (y := chamberL2P y) (y' := chamberL2P y')
        ⟨⟨hx.gate.out, fun _ _ hg => hx.gate.agree hg⟩, hx.support⟩
        ⟨⟨hx'.gate.out, fun _ _ hg => hx'.gate.agree hg⟩, hx'.support⟩
        ⟨⟨hy.gate.out, fun _ _ hg => hy.gate.agree hg⟩, hy.support⟩
        ⟨⟨hy'.gate.out, fun _ _ hg => hy'.gate.agree hg⟩, hy'.support⟩
  }
  have hread {α : Type} (r : Conjectures.Bsd.ShaAvArenaV2.TapeBits → α)
      (hr : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.Balanced r) :
      mL.read r = toL (s.meter.read r) := by
    obtain ⟨g, S, hp, heq⟩ := p263_reading_presents hr
    have hreadL := mL.read_eq hr (g := gateP2L g) (fun x y => hp x y)
    have hreadP : s.meter.read r = s.meter.act g (s.meter.dial (Conjectures.Bsd.ShaAvImpossibleV1.ones S)) := by
      change s.meter.eval (Conjectures.Bsd.ShaAvImpossibleV1.reading r) = _
      rw [heq]; rfl
    rw [hreadL, hreadP]
    exact hgateAct (gateP2L g) (s.meter.dial (Conjectures.Bsd.ShaAvImpossibleV1.ones S))
  refine ⟨sL, TL, fun p e => ?_⟩
  have hbm := (regP2L p.m).balanced
  have hbf := (packetP2L p).full.balanced
  have hbt (v : V) := (packetP2L p).balanced_tag (q v) e
  have hZ : TL.phi (fun v => sL.meter.read ((packetP2L p).tag (q v) e)) =
      toL (T.phi (fun v => s.meter.read (p.tag (q v) e))) := by
    change toL (T.phi (fun v => toP (mL.read ((packetP2L p).tag (q v) e)))) = _
    congr 1; congr 1; funext v
    have h1 := hread ((packetP2L p).tag (q v) e) (hbt v)
    rw [h1, hleft]; rfl
  change Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.pair
        (TL.phi fun v => sL.meter.read ((packetP2L p).tag (q v) e)) (mL.read p.full) -
      Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.pair
        (TL.phi fun v => sL.meter.read ((packetP2L p).tag (q v) e)) (mL.read p.m) =
    Conjectures.Bsd.ShaAvImpossibleV1.AR.pair
        (T.phi fun v => s.meter.read (p.tag (q v) e)) (s.meter.read p.full) -
      Conjectures.Bsd.ShaAvImpossibleV1.AR.pair
        (T.phi fun v => s.meter.read (p.tag (q v) e)) (s.meter.read p.m)
  rw [hZ, hread p.full hbf, hread p.m hbm, hpair, hpair]

private lemma paramVP2L_P (u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV) :
    (paramVP2L u).P = u.P := by
  change (((u.big.r : ℝ) ^ 10) ^ 10) = (u.big.r : ℝ) ^ 100
  rw [← pow_mul]

private theorem buildEdgeCollisionV : Conjectures.Bsd.ShaAvImpossibleV1.EdgeCollisionV where
  digit_eq := fun {ft} {V B} _ {w} {s} T {u} q p p' e => by
    haveI : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.FlagTheory.{1} :=
      flagTheoryToL ft
    obtain ⟨sL, TL, h⟩ := @with_digitV_eq ft V B _ w s T u q
    have h1 := h p e
    have h2 := h p' e
    exact h1.symm.trans ((@Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.EdgeCollisionV.digit_eq
      Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.edgeCollisionV
      (flagTheoryToL ft) V B _ w sL TL (paramVP2L u) q (packetP2L p) (packetP2L p') e).trans h2)
  collision := fun {ft} {V B} _ {w} {s} T {u} q p => by
    haveI : Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.FlagTheory.{1} :=
      flagTheoryToL ft
    obtain ⟨sL, TL, h⟩ := @with_digitV_eq ft V B _ w s T u q
    obtain ⟨e, he, hbd⟩ := @Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.EdgeCollisionV.collision
      Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness.edgeCollisionV
      (flagTheoryToL ft) V B _ w sL TL (paramVP2L u) q (packetP2L p)
    exact ⟨e, he, (le_of_eq (congrArg abs (h p e).symm)).trans
      (hbd.trans_eq (congrArg (fun x : ℝ => 1 / x ^ 4) (paramVP2L_P u)))⟩

end Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionVBridge

theorem Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV :
    Conjectures.Bsd.ShaAvImpossibleV1.BlockEdgeCollisionV :=
  Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionVBridge.buildEdgeCollisionV
