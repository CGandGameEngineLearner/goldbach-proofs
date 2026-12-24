import Conjectures.CenterManuscripts.FieldSystemClassification.D11Decide

/-
SPDX-License-Identifier: Apache-2.0
Number field plane curves. Uses the effective Mordell theorem from
lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
By Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
The entry includes the full license, notices and attribution.
-/

namespace FieldCurve

open Classical Conjectures.CenterManuscripts Computable
noncomputable section

theorem elliptic_test (hd : DecidablePlane) :
    ∃ f : Input →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K]
    (a : K) (l : A), valid a l → ∀ p : P, Abs a p → Sm a p → ¬ Hi a p →
    ¬ Par a p → (Z a p).Nonempty → ∃ b ∈ f (l,p), (b = true ↔ (Z a p).Infinite) := by
  obtain ⟨w, cw, hw⟩ := witness
  obtain ⟨m, cm, hm⟩ := FieldPointedEllipticModel
  obtain ⟨r, cr, hr⟩ := rank_from_plane hd
  let point (u : Input) := w (u.1,[u.2])
  have cp : Partrec point :=
    cw.comp (fst.pair (Computable.list_cons.comp snd (const [])))
  let model (u : Input) (v : A × A) := m (u.1,u.2,v.1,v.2)
  have cm' : Partrec₂ model :=
    cm.comp ((fst.comp fst).pair ((snd.comp fst).pair snd))
  let found (u : Input) := (point u).bind (model u)
  have cfound : Partrec found := Partrec.bind cp cm'
  let answer (u : Input) (t : Tuple) := decide (0 < r (u.1,t))
  have ca : Computable₂ answer :=
    Primrec.nat_lt.decide.to_comp.comp (const 0) (cr.comp ((fst.comp fst).pair snd))
  refine ⟨fun u => (found u).map (answer u), cfound.map ca, ?_⟩
  intro K _ _ a l hl p hp hs hn hpar hz
  have hne : {u : K × K | ∀ q ∈ [p], u ∈ Z a q}.Nonempty := by
    obtain ⟨u,hu⟩ := hz
    exact ⟨u,by simpa using hu⟩
  obtain ⟨v,hv,hvz⟩ := hw K a l hl [p] hne
  obtain ⟨t,ht,he,hi⟩ := hm K a l hl p hp hs hn hpar v.1 v.2 (hvz p (by simp))
  refine ⟨answer (l,p) t, Part.mem_map _ (Part.mem_bind hv ht),?_⟩
  let E : WeierstrassCurve K :=
    ⟨val a t.1,val a t.2.1,val a t.2.2.1,val a t.2.2.2.1,val a t.2.2.2.2⟩
  letI : E.IsElliptic := he
  have heq : r (l,t) = Module.finrank ℤ E.toAffine.Point :=
    @hr K _ _ a l hl t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 he
  change decide (0 < r (l,t)) = true ↔ _
  rw [decide_eq_true_eq,heq,rank_pos_iff]
  exact hi.symm

end
end FieldCurve
