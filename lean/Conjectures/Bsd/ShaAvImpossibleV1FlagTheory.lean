import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.F02Canon

/-!
Proof of `Conjectures.Bsd.ShaAvImpossibleV1.BlockFlagTheory`
(`L-bsd-sha-av-impossible-v1-flag-theory`).

Ports `OAI.NumberTheory.ShaFiniteness.Flags.Canonical` and its transitive pure-Mathlib
closure (53 upstream modules, `M01Edge..M11Edge`, `F01Canon`, `F02Canon`) and bridges
`FlagTheory.{1}` cleanly onto `Conjectures.Bsd.ClosureShaAvImpossibleV1` (`p263`) with
zero axioms and zero adapter gap.

Source: `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1FlagTheoryBridge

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
    [inst : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.RankLat K] :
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
    Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.RankLat (WLL K) :=
  letI : CompleteLattice (WLL K) := clLift WLL.val WLL.mk (fun _ => rfl) (fun _ => rfl)
  letI : MetricSpace (WLL K) := msLift WLL.val (fun _ _ h => WLL_ext h)
  letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.Len (WLL K) :=
    ⟨fun a => inst.len a.val⟩
  letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.ValLat (WLL K) :=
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
    [inst : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.WBT X] :
    Conjectures.Bsd.ShaAvImpossibleV1.AR.WBT (WPX X) :=
  letI : Lattice (WPX X) := latLift WPX.val WPX.mk (fun _ => rfl) (fun _ => rfl)
  letI : MetricSpace (WPX X) := msLift WPX.val (fun _ _ h => WPX_ext h)
  letI : Zero (WPX X) := ⟨⟨0⟩⟩
  letI : Conjectures.Bsd.ShaAvImpossibleV1.CAT.Space (WPX X) :=
    ⟨fun a b t => ⟨⟨Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.Transcendence.Schanuel.CAT.chord a.val b.val t⟩,
      fun z => Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.Transcendence.Schanuel.CAT.cn a.val b.val t z.val⟩⟩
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
    [inst : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.BTCone X] :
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
            hhe ⁻¹' {z : X | Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.Capped z} := by
          ext z; constructor <;> rintro ⟨a, b, hab⟩ <;> exact ⟨a, b, hab⟩
        change a ∈ closure {z : WPX X | Conjectures.Bsd.ShaAvImpossibleV1.AR.Capped z}
        rw [hcap, ← hhe.preimage_closure]
        exact ht }
  {}

private abbrev btConeP2L (X : Type 1)
    [inst : Conjectures.Bsd.ShaAvImpossibleV1.AR.BTCone X] :
    Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.BTCone (WLX X) :=
  letI : Lattice (WLX X) := latLift WLX.val WLX.mk (fun _ => rfl) (fun _ => rfl)
  letI : MetricSpace (WLX X) := msLift WLX.val (fun _ _ h => WLX_ext h)
  letI : Zero (WLX X) := ⟨⟨0⟩⟩
  letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.Transcendence.Schanuel.CAT.Space (WLX X) :=
    ⟨fun a b t => ⟨⟨Conjectures.Bsd.ShaAvImpossibleV1.CAT.chord a.val b.val t⟩,
      fun z => Conjectures.Bsd.ShaAvImpossibleV1.CAT.cn a.val b.val t z.val⟩⟩
  letI : CompleteSpace (WLX X) := by
    haveI := inst.complete
    exact complete_of_isom WLX.val WLX.mk (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.Cat (WLX X) :=
    { comparison := inferInstance, complete := inferInstance }
  letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.Len (WLX X) :=
    ⟨fun a => inst.len a.val⟩
  letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.ValLat (WLX X) :=
    { len_mono := fun _ _ h => inst.len_mono h
      len_val := fun a b => inst.len_val a.val b.val }
  letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.Shift (WLX X) :=
    ⟨fun a s => ⟨inst.shift a.val s⟩, inst.rate⟩
  letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.Axis (WLX X) :=
    { rate_nonneg := inst.rate_nonneg
      shift_zero := fun a => WLX_ext (inst.shift_zero a.val)
      shift_shift := fun a s t => WLX_ext (inst.shift_shift a.val s t)
      len_zero := inst.len_zero
      len_shift := fun a s => inst.len_shift a.val s }
  letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.ShiftLat (WLX X) :=
    { shift_mono := fun s _ _ h => inst.shift_mono s h
      monotone_shift := fun a _ _ h => inst.monotone_shift a.val h }
  letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.Axial (WLX X) :=
    { dist_sq_shift := fun a b s => inst.dist_sq_shift a.val b.val s }
  letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.WBT (WLX X) :=
    { dist_sq_sort := fun a b c d => inst.dist_sq_sort a.val b.val c.val d.val }
  letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.Dil (WLX X) :=
    ⟨fun t a => ⟨inst.dil t a.val⟩⟩
  letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.Cone (WLX X) :=
    { dil_nonpos := fun ht a => WLX_ext (inst.dil_nonpos ht a.val)
      dil_one := fun a => WLX_ext (inst.dil_one a.val)
      dil_mul := fun ht hs a => WLX_ext (inst.dil_mul ht hs a.val)
      dist_dil := fun ht a b => inst.dist_dil ht a.val b.val
      dist_dil_self := fun ht hs a => inst.dist_dil_self ht hs a.val }
  letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.AxialCone (WLX X) := {}
  letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.WBTCone (WLX X) :=
    { dil_mono := fun t _ _ h => inst.dil_mono t h }
  letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.BT (WLX X) :=
    { tight := fun a => by
        have ht := inst.tight a.val
        let hhe : WLX X ≃ₜ X := homeoLift WLX.val WLX.mk (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
        have hcap : {z : WLX X | Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.Capped z} =
            hhe ⁻¹' {z : X | Conjectures.Bsd.ShaAvImpossibleV1.AR.Capped z} := by
          ext z; constructor <;> rintro ⟨a, b, hab⟩ <;> exact ⟨a, b, hab⟩
        change a ∈ closure {z : WLX X | Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.Capped z}
        rw [hcap, ← hhe.preimage_closure]
        exact ht }
  {}

private lemma chord_WPX (X : Type 1)
    [inst : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.BTCone X]
    (a b : WPX X) (t : I) :
    letI := btConeL2P X
    (Conjectures.Bsd.ShaAvImpossibleV1.CAT.chord a b t).val =
      Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.Transcendence.Schanuel.CAT.chord a.val b.val t := by
  letI := btConeL2P X
  have heq : (⟨Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.Transcendence.Schanuel.CAT.chord a.val b.val t⟩ : WPX X) =
      Conjectures.Bsd.ShaAvImpossibleV1.CAT.chord a b t :=
    Conjectures.Bsd.ShaAvImpossibleV1.CAT.eq_chord
      (Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.Transcendence.Schanuel.CAT.dist_chord_left a.val b.val t).le
      (Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.Transcendence.Schanuel.CAT.dist_chord_right a.val b.val t).le
  exact (congrArg WPX.val heq).symm

private lemma cadd_WPX (X : Type 1)
    [inst : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.BTCone X]
    (a b : WPX X) :
    letI := btConeL2P X
    (Conjectures.Bsd.ShaAvImpossibleV1.AR.cadd a b).val =
      Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.cadd a.val b.val := by
  letI := btConeL2P X
  change inst.dil 2 (Conjectures.Bsd.ShaAvImpossibleV1.CAT.chord a b _).val =
    inst.dil 2 (Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.Transcendence.Schanuel.CAT.chord a.val b.val _)
  rw [chord_WPX]

private abbrev flagsL2P (X : Type 1)
    [inst : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.Flags X] :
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
      have hf' : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.IsFil (fun t => (f t).val) :=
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
    Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.Flags (WLX X) :=
  letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.BTCone (WLX X) := btConeP2L X
  letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.RankLat (WLL inst.Obj) := rankLatP2L inst.Obj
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


private abbrev wbtP2L (X : Type 1)
    [inst : Conjectures.Bsd.ShaAvImpossibleV1.AR.WBT X] :
    Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.WBT (WLX X) :=
  letI : Lattice (WLX X) := latLift WLX.val WLX.mk (fun _ => rfl) (fun _ => rfl)
  letI : MetricSpace (WLX X) := msLift WLX.val (fun _ _ h => WLX_ext h)
  letI : Zero (WLX X) := ⟨⟨0⟩⟩
  letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.Transcendence.Schanuel.CAT.Space (WLX X) :=
    ⟨fun a b t => ⟨⟨Conjectures.Bsd.ShaAvImpossibleV1.CAT.chord a.val b.val t⟩,
      fun z => Conjectures.Bsd.ShaAvImpossibleV1.CAT.cn a.val b.val t z.val⟩⟩
  letI : CompleteSpace (WLX X) := by
    haveI := inst.complete
    exact complete_of_isom WLX.val WLX.mk (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.Cat (WLX X) :=
    { comparison := inferInstance, complete := inferInstance }
  letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.Len (WLX X) :=
    ⟨fun a => inst.len a.val⟩
  letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.ValLat (WLX X) :=
    { len_mono := fun _ _ h => inst.len_mono h
      len_val := fun a b => inst.len_val a.val b.val }
  letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.Shift (WLX X) :=
    ⟨fun a s => ⟨inst.shift a.val s⟩, inst.rate⟩
  letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.Axis (WLX X) :=
    { rate_nonneg := inst.rate_nonneg
      shift_zero := fun a => WLX_ext (inst.shift_zero a.val)
      shift_shift := fun a s t => WLX_ext (inst.shift_shift a.val s t)
      len_zero := inst.len_zero
      len_shift := fun a s => inst.len_shift a.val s }
  letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.ShiftLat (WLX X) :=
    { shift_mono := fun s _ _ h => inst.shift_mono s h
      monotone_shift := fun a _ _ h => inst.monotone_shift a.val h }
  letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.Axial (WLX X) :=
    { dist_sq_shift := fun a b s => inst.dist_sq_shift a.val b.val s }
  { dist_sq_sort := fun a b c d => inst.dist_sq_sort a.val b.val c.val d.val }

private lemma chord_WLX (X : Type 1)
    [inst : Conjectures.Bsd.ShaAvImpossibleV1.AR.BTCone X]
    (a b : WLX X) (t : I) :
    letI := btConeP2L X
    (Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.Transcendence.Schanuel.CAT.chord a b t).val =
      Conjectures.Bsd.ShaAvImpossibleV1.CAT.chord a.val b.val t := by
  letI := btConeP2L X
  have heq : (⟨Conjectures.Bsd.ShaAvImpossibleV1.CAT.chord a.val b.val t⟩ : WLX X) =
      Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.Transcendence.Schanuel.CAT.chord a b t :=
    Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.Transcendence.Schanuel.CAT.eq_chord
      (Conjectures.Bsd.ShaAvImpossibleV1.CAT.dist_chord_left a.val b.val t).le
      (Conjectures.Bsd.ShaAvImpossibleV1.CAT.dist_chord_right a.val b.val t).le
  exact (congrArg WLX.val heq).symm

private lemma cadd_WLX (X : Type 1)
    [inst : Conjectures.Bsd.ShaAvImpossibleV1.AR.BTCone X]
    (a b : WLX X) :
    letI := btConeP2L X
    (Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.cadd a b).val =
      Conjectures.Bsd.ShaAvImpossibleV1.AR.cadd a.val b.val := by
  letI := btConeP2L X
  change inst.dil 2 (Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.Transcendence.Schanuel.CAT.chord a b _).val =
    inst.dil 2 (Conjectures.Bsd.ShaAvImpossibleV1.CAT.chord a.val b.val _)
  rw [chord_WLX]

/-! ## 4. Transport `FlagTheory.{1}` from `Local` to `p263` -/

private lemma flagTheoryL2P (ft : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.ShaFiniteness.FlagTheory.{1}) :
    Conjectures.Bsd.ShaAvImpossibleV1.FlagTheory.{1} :=
  letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.ShaFiniteness.FlagTheory.{1} := ft
  { laws := fun X inst =>
      letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.WBT X := inst
      letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.WBT (WLX X) := wbtP2L X
      letI lawP : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.LawTheory (WLX X) :=
        Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.DisplAPI.laws (WLX X)
      let hhe : WLX X ≃ₜ X := homeoLift WLX.val WLX.mk (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      have htight (x : X) :
          Conjectures.Bsd.ShaAvImpossibleV1.AR.Tight x ↔
            Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.Tight (⟨x⟩ : WLX X) := by
        have hcap : {z : WLX X | Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.Capped z} =
            hhe ⁻¹' {z : X | Conjectures.Bsd.ShaAvImpossibleV1.AR.Capped z} := by
          ext z; constructor <;> rintro ⟨a, b, hab⟩ <;> exact ⟨a, b, hab⟩
        change x ∈ closure _ ↔ (⟨x⟩ : WLX X) ∈ closure _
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
          have heq : (⟨Conjectures.Bsd.ShaAvImpossibleV1.CAT.chord x y t⟩ : WLX X) =
              Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.Transcendence.Schanuel.CAT.chord (⟨x⟩ : WLX X) ⟨y⟩ t :=
            Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.Transcendence.Schanuel.CAT.eq_chord
              (Conjectures.Bsd.ShaAvImpossibleV1.CAT.dist_chord_left x y t).le
              (Conjectures.Bsd.ShaAvImpossibleV1.CAT.dist_chord_right x y t).le
          exact (congrArg (fun z : WLX X => Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.displ (⟨x⟩ : WLX X) z) heq).trans
            (lawP.displ_chord ⟨x⟩ ⟨y⟩ t)
        displ_le := fun h => lawP.displ_le h
        displ_inf := fun x y s => lawP.displ_inf ⟨x⟩ ⟨y⟩ s
        displ_sup := fun x y s => lawP.displ_sup ⟨x⟩ ⟨y⟩ s }
    cuts := fun X inst =>
      letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.Flags X := inst
      letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.RankLat (WLL inst.Obj) := rankLatP2L inst.Obj
      letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.BTCone (WLX X) := btConeP2L X
      letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.Flags (WLX X) := flagsP2L X
      letI ctP : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.CutTheory (WLX X) :=
        Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.CutAPI.cuts (WLX X)
      let hheO : WLL inst.Obj ≃ₜ inst.Obj :=
        homeoLift WLL.val WLL.mk (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      let hheX : WLX X ≃ₜ X :=
        homeoLift WLX.val WLX.mk (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      { isFil_bounded := fun f ha hl l u h1 h2 => by
          have h := ctP.isFil_bounded (fun t => ⟨f t⟩) ha
            (fun t => hheO.symm.continuous.continuousAt.comp_continuousWithinAt (hl t))
            l u (fun t ht => WLL_ext (h1 t ht)) (fun t ht => WLL_ext (h2 t ht))
          exact ⟨h.anti, fun t => hheO.continuous.continuousAt.comp_continuousWithinAt (h.left t), h.tail⟩
        countable_cut := fun x => by
          refine Set.Countable.mono ?_ (ctP.countable_cut ⟨x⟩)
          intro t ht hc
          exact ht (hheO.continuous.continuousAt.comp hc)
        measurable_cut := fun x => hheO.continuous.comp_stronglyMeasurable (ctP.measurable_cut ⟨x⟩)
        tendsto_cut_top := fun x => hheO.continuous.tendsto _ |>.comp (ctP.tendsto_cut_top ⟨x⟩)
        tendsto_cut_bot := fun x => hheO.continuous.tendsto _ |>.comp (ctP.tendsto_cut_bot ⟨x⟩)
        continuousAt_cut := fun {x t} h => by
          have h' : ContinuousAt (Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.cut (X := WLX X) ⟨x⟩) t :=
            hheO.symm.continuous.continuousAt.comp (f := inst.cut x) (x := t) h
          have hc := ctP.continuousAt_cut h'
          exact hheO.continuous.continuousAt.comp
            (hc.comp (f := fun p : X × ℝ => ((⟨p.1⟩ : WLX X), p.2)) (x := (x, t))
              ((hheX.symm.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt)
        cut_inf := fun x y t => congrArg WLL.val (ctP.cut_inf ⟨x⟩ ⟨y⟩ t)
        cut_sup := fun x y t => congrArg WLL.val (ctP.cut_sup ⟨x⟩ ⟨y⟩ t)
        cut_clip := fun x a b t => by
          have h := congrArg WLL.val (ctP.cut_clip ⟨x⟩ a b t)
          split_ifs at h ⊢ <;> exact h
        ind_inf := fun U V => congrArg WLX.val (ctP.ind_inf ⟨U⟩ ⟨V⟩)
        ind_sup := fun U V => congrArg WLX.val (ctP.ind_sup ⟨U⟩ ⟨V⟩)
        len_ind := fun U => ctP.len_ind ⟨U⟩
        size_sq_ind := fun U => ctP.size_sq_ind ⟨U⟩
        pair_ind := fun U V => ctP.pair_ind ⟨U⟩ ⟨V⟩
        dist_sq_ind := fun U V => ctP.dist_sq_ind ⟨U⟩ ⟨V⟩
        gap_ind := fun U V => ctP.gap_ind ⟨U⟩ ⟨V⟩
        continuous_ind := hheX.continuous.comp (ctP.continuous_ind.comp hheO.symm.continuous)
        isInd_ind := fun U => ctP.isInd_ind ⟨U⟩
        ind_cut_one := fun hx => congrArg WLX.val (ctP.ind_cut_one hx)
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
      letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.Flags X := inst
      letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.RankLat (WLL inst.Obj) := rankLatP2L inst.Obj
      letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.BTCone (WLX X) := btConeP2L X
      letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.Flags (WLX X) := flagsP2L X
      letI scP : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.ScoreTheory (WLX X) :=
        Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.ScoreAPI.scores (WLX X)
      let hheO : WLL inst.Obj ≃ₜ inst.Obj :=
        homeoLift WLL.val WLL.mk (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      have hcadd (a b : WLX X) :
          (Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.cadd a b).val =
            Conjectures.Bsd.ShaAvImpossibleV1.AR.cadd a.val b.val :=
        cadd_WLX X a b
      let pull : (WLX X → ℝ) → (X → ℝ) := fun ω x => ω ⟨x⟩
      have hmp : Measurable pull :=
        measurable_pi_iff.mpr fun x => measurable_pi_apply (⟨x⟩ : WLX X)
      have hflatIff (S : Set X) :
          Conjectures.Bsd.ShaAvImpossibleV1.AR.ConeFlat S ↔
            Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.ConeFlat (WLX.val ⁻¹' S) := by
        constructor
        · intro h
          refine ⟨h.zero_mem, fun hx t => h.dil_mem hx t,
            fun {a b} hx hy => by
              change (Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.cadd a b).val ∈ S
              rw [hcadd]; exact h.cadd_mem hx hy,
            fun {a b c} hx hy hz => by
              change Conjectures.Bsd.ShaAvImpossibleV1.AR.pair
                (Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.cadd a b).val c.val = _
              rw [hcadd]; exact h.linear hx hy hz⟩
        · intro h
          refine ⟨h.zero_mem, fun hx t => h.dil_mem hx t,
            fun {x y} hx hy => by
              have hxy := h.cadd_mem (x := (⟨x⟩ : WLX X)) (y := (⟨y⟩ : WLX X)) hx hy
              change (Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.cadd (⟨x⟩ : WLX X) (⟨y⟩ : WLX X)).val ∈ S at hxy
              rwa [hcadd] at hxy,
            fun {x y z} hx hy hz => by
              have hxyz := h.linear (x := (⟨x⟩ : WLX X)) (y := (⟨y⟩ : WLX X)) (z := (⟨z⟩ : WLX X)) hx hy hz
              change Conjectures.Bsd.ShaAvImpossibleV1.AR.pair
                (Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.cadd (⟨x⟩ : WLX X) (⟨y⟩ : WLX X)).val z = _ at hxyz
              rwa [hcadd] at hxyz⟩
      { patch_flat := fun {D} hD => by
          have hDp : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.Patch (WLL.val ⁻¹' D) :=
            ⟨hD.bot_mem, hD.top_mem, hD.inf_mem, hD.sup_mem, fun hx hy hz => WLL_ext (hD.distrib hx hy hz)⟩
          have hsup : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.supported (closure (WLL.val ⁻¹' D)) =
              WLX.val ⁻¹' Conjectures.Bsd.ShaAvImpossibleV1.AR.supported (closure D) := by
            ext x
            change (∀ t, (⟨inst.cut x.val t⟩ : WLL inst.Obj) ∈ closure (hheO ⁻¹' D)) ↔
              (∀ t, inst.cut x.val t ∈ closure D)
            exact forall_congr' fun t => by
              rw [show closure (hheO ⁻¹' D) = hheO ⁻¹' closure D from (hheO.preimage_closure D).symm]
              rfl
          exact (hflatIff _).mpr (hsup ▸ scP.patch_flat hDp)
        scores_scale := fun {S} hS {c} hc => by
          have hmax : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.MaxFlat (WLX.val ⁻¹' S) := by
            refine ⟨(hflatIff S).mp hS.1, fun T hT hsub x hx => ?_⟩
            have hT' : Conjectures.Bsd.ShaAvImpossibleV1.AR.ConeFlat (WLX.mk ⁻¹' T) :=
              (hflatIff (WLX.mk ⁻¹' T)).mpr hT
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
              rw [show (Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.cadd (⟨x⟩ : WLX X) ⟨y⟩) =
                ⟨Conjectures.Bsd.ShaAvImpossibleV1.AR.cadd x y⟩ from WLX_ext (hcadd ⟨x⟩ ⟨y⟩)] at h
              exact (ae_map_iff hmp.aemeasurable (measurableSet_eq_fun (measurable_pi_apply _) ((measurable_pi_apply _).add (measurable_pi_apply _)))).mpr h
            ae_chord := fun {x y} hx hy t => by
              have h := hμ.ae_chord (x := ⟨x⟩) (y := ⟨y⟩) hx hy t
              rw [show (Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.Transcendence.Schanuel.CAT.chord (⟨x⟩ : WLX X) ⟨y⟩ t) =
                ⟨Conjectures.Bsd.ShaAvImpossibleV1.CAT.chord x y t⟩ from WLX_ext (chord_WLX X ⟨x⟩ ⟨y⟩ t)] at h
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
              have m1 : MeasurableSet (Conjectures.Bsd.ShaAvImpossibleV1.AR.seen (inst.cut x t)) :=
                measurableSet_eq_fun (measurable_pi_apply (inst.ind (inst.cut x t))) measurable_const
              have m2 : MeasurableSet {ω : X → ℝ | t ≤ ω x} :=
                measurableSet_le measurable_const (measurable_pi_apply x)
              exact ⟨by rw [Measure.map_apply hmp (m1.diff m2)]; exact h.1,
                by rw [Measure.map_apply hmp (m2.diff m1)]; exact h.2⟩
            seen_bot := by
              have h := hμ.seen_bot
              rw [ae_eq_set] at h ⊢
              dsimp only [ν]
              have m1 : MeasurableSet (Conjectures.Bsd.ShaAvImpossibleV1.AR.seen (⊥ : inst.Obj)) :=
                measurableSet_eq_fun (measurable_pi_apply (inst.ind ⊥)) measurable_const
              exact ⟨by rw [Measure.map_apply hmp (m1.diff MeasurableSet.empty)]; exact h.1,
                by rw [Measure.map_apply hmp (MeasurableSet.empty.diff m1)]; exact h.2⟩
            seen_top := by
              have h := hμ.seen_top
              rw [ae_eq_set] at h ⊢
              dsimp only [ν]
              have m1 : MeasurableSet (Conjectures.Bsd.ShaAvImpossibleV1.AR.seen (⊤ : inst.Obj)) :=
                measurableSet_eq_fun (measurable_pi_apply (inst.ind ⊤)) measurable_const
              exact ⟨by rw [Measure.map_apply hmp (m1.diff MeasurableSet.univ)]; exact h.1,
                by rw [Measure.map_apply hmp (MeasurableSet.univ.diff m1)]; exact h.2⟩
            seen_inf := fun {U V} hU hV => by
              have h := hμ.seen_inf (U := ⟨U⟩) (V := ⟨V⟩) hU hV
              rw [ae_eq_set] at h ⊢
              dsimp only [ν]
              have mU : MeasurableSet (Conjectures.Bsd.ShaAvImpossibleV1.AR.seen U) :=
                measurableSet_eq_fun (measurable_pi_apply (inst.ind U)) measurable_const
              have mV : MeasurableSet (Conjectures.Bsd.ShaAvImpossibleV1.AR.seen V) :=
                measurableSet_eq_fun (measurable_pi_apply (inst.ind V)) measurable_const
              have mUV : MeasurableSet (Conjectures.Bsd.ShaAvImpossibleV1.AR.seen (U ⊓ V)) :=
                measurableSet_eq_fun (measurable_pi_apply (inst.ind (U ⊓ V))) measurable_const
              exact ⟨by rw [Measure.map_apply hmp (mUV.diff (mU.inter mV))]; exact h.1,
                by rw [Measure.map_apply hmp ((mU.inter mV).diff mUV)]; exact h.2⟩
            seen_sup := fun {U V} hU hV => by
              have h := hμ.seen_sup (U := ⟨U⟩) (V := ⟨V⟩) hU hV
              rw [ae_eq_set] at h ⊢
              dsimp only [ν]
              have mU : MeasurableSet (Conjectures.Bsd.ShaAvImpossibleV1.AR.seen U) :=
                measurableSet_eq_fun (measurable_pi_apply (inst.ind U)) measurable_const
              have mV : MeasurableSet (Conjectures.Bsd.ShaAvImpossibleV1.AR.seen V) :=
                measurableSet_eq_fun (measurable_pi_apply (inst.ind V)) measurable_const
              have mUV : MeasurableSet (Conjectures.Bsd.ShaAvImpossibleV1.AR.seen (U ⊔ V)) :=
                measurableSet_eq_fun (measurable_pi_apply (inst.ind (U ⊔ V))) measurable_const
              exact ⟨by rw [Measure.map_apply hmp (mUV.diff (mU.union mV))]; exact h.1,
                by rw [Measure.map_apply hmp ((mU.union mV).diff mUV)]; exact h.2⟩
            boolean := fun {A} hA => by
              obtain ⟨T, hTm, rfl⟩ := hA
              let fOp : (WLX X → ℝ) → (Conjectures.Bsd.ShaAvImpossibleV1.AR.opposables S → ℝ) :=
                fun ω x => ω ⟨x.val⟩
              let gOp : (Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.opposables (WLX.val ⁻¹' S) → ℝ) →
                  (Conjectures.Bsd.ShaAvImpossibleV1.AR.opposables S → ℝ) :=
                fun f x => f ⟨⟨x.val⟩, x.prop.1,
                  let ⟨y, hy, h0⟩ := x.prop.2
                  ⟨⟨y⟩, hy, WLX_ext ((hcadd ⟨x.val⟩ ⟨y⟩).trans h0)⟩⟩
              have hgM : Measurable gOp := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
              have hAp : MeasurableSet[Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.booleanEvents (WLX.val ⁻¹' S)]
                  (pull ⁻¹' ((fun ω (x : Conjectures.Bsd.ShaAvImpossibleV1.AR.opposables S) => ω x) ⁻¹' T)) :=
                ⟨gOp ⁻¹' T, hgM hTm, rfl⟩
              obtain ⟨U, hU, hUeq⟩ := hμ.boolean hAp
              refine ⟨U.val, hU, ?_⟩
              have mA : MeasurableSet ((fun (ω : X → ℝ) (x : Conjectures.Bsd.ShaAvImpossibleV1.AR.opposables S) => ω x) ⁻¹' T) :=
                (measurable_pi_iff.mpr fun _ => measurable_pi_apply _) hTm
              have mU : MeasurableSet (Conjectures.Bsd.ShaAvImpossibleV1.AR.seen U.val) :=
                measurableSet_eq_fun (measurable_pi_apply (inst.ind U.val)) measurable_const
              rw [ae_eq_set] at hUeq ⊢
              dsimp only [ν]
              exact ⟨by rw [Measure.map_apply hmp (mU.diff mA)]; exact hUeq.1,
                by rw [Measure.map_apply hmp (mA.diff mU)]; exact hUeq.2⟩ }⟩
        chains_flat := fun {C D} hC hD => by
          have hC' : IsChain (· ≤ ·) (WLL.val ⁻¹' C) := fun a ha b hb hab => hC ha hb (fun h => hab (WLL_ext h))
          have hD' : IsChain (· ≤ ·) (WLL.val ⁻¹' D) := fun a ha b hb hab => hD ha hb (fun h => hab (WLL_ext h))
          obtain ⟨Sp, hmax, hCp, hDp⟩ := scP.chains_flat hC' hD'
          have hpre : WLX.val ⁻¹' (WLX.mk ⁻¹' Sp) = Sp := rfl
          refine ⟨WLX.mk ⁻¹' Sp, ⟨(hflatIff (WLX.mk ⁻¹' Sp)).mpr hmax.1, fun T hT hsub x hx => ?_⟩,
            fun U hU => hCp ⟨U⟩ hU, fun U hU => hDp ⟨U⟩ hU⟩
          exact hmax.2 ((hflatIff T).mp hT) (fun y hy => hsub hy) hx
        integrable_layer_pair := fun x y => scP.integrable_layer_pair ⟨x⟩ ⟨y⟩
        integral_layer_pair := fun x y => scP.integral_layer_pair ⟨x⟩ ⟨y⟩ }
    has := fun K inst =>
      letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.RankLat K := inst
      letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.RankLat (WLL K) := rankLatP2L K
      let ⟨h⟩ := ft.has (WLL K)
      letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.BTCone h.X := h.cone
      letI : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.HeckeWeil.AR.Flags h.X := h.reads.toFlags
      letI : Conjectures.Bsd.ShaAvImpossibleV1.AR.BTCone (WPX h.X) := btConeL2P h.X
      let hheO : WLL K ≃ₜ K := homeoLift WLL.val WLL.mk (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      ⟨{ X := WPX h.X
         cone := btConeL2P h.X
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
               exact ⟨⟨x⟩, funext fun t => congrArg WLL.val (congrFun hx t)⟩
             le_iff_cut := h.reads.le_iff_cut
             len_eq_cut := fun x => h.reads.len_eq_cut x.val
             cut_zero := fun t => by
               have h0 := h.reads.cut_zero t
               change (h.cut (0 : h.X) t).val = _
               rw [h0]; split_ifs <;> rfl
             cut_shift := fun x s t => congrArg WLL.val (h.reads.cut_shift x.val s t)
             cut_dil := fun hs x t => congrArg WLL.val (h.reads.cut_dil hs x.val t)
             cut_ind := fun U t => by
               have hi := h.reads.cut_ind ⟨U⟩ t
               change (h.cut (h.ind ⟨U⟩) t).val = _
               rw [hi]; split_ifs <;> rfl } }⟩ }


end Conjectures.Bsd.ShaAvImpossibleV1FlagTheoryBridge

theorem Conjectures.Bsd.ShaAvImpossibleV1FlagTheory :
    Conjectures.Bsd.ShaAvImpossibleV1.BlockFlagTheory :=
  Conjectures.Bsd.ShaAvImpossibleV1FlagTheoryBridge.flagTheoryL2P
    (inferInstance : Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.OAI.NumberTheory.ShaFiniteness.FlagTheory.{1})
