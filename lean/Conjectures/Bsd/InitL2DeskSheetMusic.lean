import Mathlib
import Conjectures.Bsd.ClosureShaAvInitialL2V1

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvInitialL2V1

namespace DeskEndpoints

private theorem finiteFixed (α : Type) [Finite α] : HFinite (fixed α) := by
  constructor
  change (gc Prop (Finite α)).val = (gc Prop True).val
  rw [eq_true (inferInstance : Finite α)]

private theorem cardFixed (α : Type) : hcard (fixed α) = std (Nat.card α) :=
  (germEquiv ℕ).symm_apply_apply (std (Nat.card α))

private theorem testBool : Testable (fixed Bool) := by
  refine ⟨finiteFixed _, 1, ?_⟩
  rw [cardFixed, hnatToReal, hyMap_std]
  have hb : Nat.card Bool = 2 := by simp
  rw [hb]
  have hs : (std ((2 : ℕ) : ℝ) : HR) = 2 := by
    rw [Nat.cast_ofNat]
    change std (2 : ℝ) = std 2
    rfl
  rw [hs, abs_one, mul_one, pow_one, abs_of_pos (by norm_num : (0 : HR) < 2)]
  exact le_max_left _ _

-- The empty internal menu works on every underlying object.
private theorem emptyMenu (I : Obj.{0}) : ∃ s : HFinset I, s.card = std 0 := by
  classical
  obtain ⟨j, α, hα⟩ := obj_single_tok I
  let xs : ∀ i, Finset (α i) := fun _ => ∅
  have ht : tok (pay j xs) = (obj₁ Finset I).token := by
    rw [tok_pay, obj₁, Obj.token_ofToken, hα]
    rfl
  let s : HFinset I := fromPayload _ _ ht
  have hp : payload s = pay j xs := congrArg Subtype.val ((obj₁ Finset I).store.apply_symm_apply ⟨_, ht⟩)
  refine ⟨s, ?_⟩
  unfold HFinset.card
  simp only [hp, hα, pay, G.map₂_g]
  rw [← germ_const j (0 : ℕ)]
  unfold germ
  apply congrArg (germEquiv ℕ).symm
  apply geq.mpr
  refine Filter.Eventually.of_forall (fun i => ?_)
  simp [xs]

private theorem zeroMod (G : Scale) : G.Mod (hnatToReal (std 0)) := by
  refine ⟨0, ?_⟩
  rw [hnatToReal, hyMap_std, Nat.cast_zero]
  change |(0 : HR)| ≤ _
  simp

private theorem almostRefl (x : HR) : AlmostLE x 0 0 := by
  rintro ⟨n, hn⟩
  simp at hn
  exact (not_le.mpr zero_lt_one) hn

private theorem radius : 1 ≤ XTR.certRadius := by
  obtain ⟨j, x, hx⟩ := hy_single_germ (Qbits 508000000)
  unfold XTR.certRadius Q QN
  rw [← hx]
  simp only [hnatToReal, Scale.htwoPow, hyMap_germ]
  change hyPred₂ (· ≤ ·) (std 1) (germ j (fun k => ((2 ^ x k : ℕ) : ℝ)))
  rw [← germ_const j (1 : ℝ)]
  apply (hyPred₂_iff (· ≤ ·)).mpr
  refine Filter.Eventually.of_forall fun k => ?_
  exact_mod_cast Nat.pow_pos (by decide : 0 < 2)

variable {G : Scale} {k : HX.Sig G} {C : HX G k}

-- A single jump at zero supplies a flag with just the two endpoint cuts.
private noncomputable def step (V : C.Obj) : V.Flag where
  cut a := if a < 0 then HX.Obj.Sub.bot V else HX.Obj.Sub.top V
  mono := by
    intro a b hab
    split_ifs with ha hb hb
    · exact Set.Subset.rfl
    · exact V.le
    · exact (ha (hab.trans_lt hb)).elim
    · exact Set.Subset.rfl
  bot_at := by intro a ha; simp [ha]
  top_at := by intro a ha; simp [not_lt.mpr (zero_le_one.trans ha)]

private noncomputable def book (V : C.Obj) (p : XTR.Concert) : p.Book V where
  flag _ _ := step V
  zero _ := rfl
  box _ _ := by
    constructor
    · intro a ha
      exact (step V).bot_at (ha.trans_le (neg_nonpos.mpr (zero_le_one.trans radius)))
    · intro a ha
      exact (step V).top_at (radius.trans ha)

private theorem endpoints (P : XTR.Recipient C) (h : XTR.Output P) :
    ∃ (V : C.Obj) (ok : V.Sub → Prop), P V ok ∧
      ok (HX.Obj.Sub.bot V) ∧ ok (HX.Obj.Sub.top V) := by
  let I := fixed Empty
  have hsize : XTR.accuracy.Mod (hnatToReal (hcard I)) := by
    rw [cardFixed, show Nat.card Empty = 0 by simp]
    exact zeroMod _
  obtain ⟨m, hm⟩ := emptyMenu (HPerm (Obj.ofToken (GermKit.G.map (fun α => α → Bool) I.token)))
  have hb : XTR.accuracy.Mod (hlog (hnatToReal m.card + 1)) := by
    rw [hm, hnatToReal, hyMap_std, Nat.cast_zero]
    change XTR.accuracy.Mod (hlog ((0 : HR) + 1))
    rw [zero_add]
    change XTR.accuracy.Mod (hyMap Real.log (std 1))
    rw [hyMap_std, Real.log_one]
    refine ⟨0, ?_⟩
    change |(0 : HR)| ≤ _
    simp
  obtain ⟨V, ok, cert, hp, _, hok⟩ := h I (finiteFixed Empty) hsize m hb
  let v : XTR.Temp I := fun _ => 0
  let l : XTR.Lane I XTR.lanes := fun _ => (fun _ => false, false)
  refine ⟨V, ok, hp, ?_, ?_⟩
  · rw [← (cert.flag v l).bot_at (by norm_num : (-1 : HR) < 0)]
    exact hok v l _
  · rw [← (cert.flag v l).top_at (le_refl (1 : HR))]
    exact hok v l _

private noncomputable def endpointsTemplate (C : HX G k) : Flux.Template C := by
  classical
  exact {
    N := fixed Bool
    testable := testBool
    emit := fun {V} _ i => if i = std true then HX.Obj.Sub.top V else HX.Obj.Sub.bot V
    penalty := fun _ => 0
    lift := by
      intro P h
      obtain ⟨V, ok, hp, hb, ht⟩ := endpoints P h
      refine ⟨V, ok, fun _ => HX.Obj.Sub.bot V, hp, ?_, almostRefl _⟩
      intro i
      split <;> assumption
  }

end DeskEndpoints
open DeskEndpoints

theorem Conjectures.Bsd.InitL2DeskSheetMusic : (Conjectures.Bsd.ShaAvInitialL2V1.BlockDeskSheetMusic) := by
  classical
  intro G _ k C p
  refine ⟨endpointsTemplate C, ?_⟩
  intro V u _ _ k' C' W y _ hy
  have ht : y (std true) = HX.Obj.Sub.top W := by
    apply hy.top
    simp [endpointsTemplate]
  have hb : y (std false) = HX.Obj.Sub.bot W := by
    apply hy.bot
    have hn : (std false : Hy Bool) ≠ std true := by
      intro h
      exact Bool.false_ne_true (gc_inj Bool (congrArg (germEquiv Bool) h))
    simp [endpointsTemplate, hn]
  refine ⟨book W p, fun _ _ a => if a < 0 then std false else std true, ?_⟩
  intro v l a
  change y (if a < 0 then std false else std true) =
    (if a < 0 then HX.Obj.Sub.bot W else HX.Obj.Sub.top W)
  by_cases h : a < 0 <;> simp [h, hb, ht]
