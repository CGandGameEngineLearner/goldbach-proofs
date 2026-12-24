import Conjectures.CenterManuscripts.FieldSystemClassification.D15Elliptic
import Conjectures.CenterManuscripts.FieldSystemClassification.D17Infinity
import Conjectures.CenterManuscripts.FieldSystemClassification.D14Assemble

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

theorem smooth_test (hd : DecidablePlane) :
    ∃ f : Input →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K]
    (a : K) (l : A), valid a l → ∀ p : P, Abs a p → Sm a p →
    ∃ b ∈ f (l,p), (b = true ↔ (Z a p).Infinite) := by
  obtain ⟨e, ce, he⟩ := elliptic_test hd
  obtain ⟨d, cd, hd⟩ := hd
  obtain ⟨g, cg, hg⟩ := FieldGenusTests
  let select (u : Input) (b : Bool × Bool) :=
    bif d u then
      bif b.1 then Part.some false else bif b.2 then Part.some true else e u
    else Part.some false
  have cs : Partrec₂ select :=
    Partrec.cond (cd.comp fst)
      (Partrec.cond (fst.comp snd) (const false).partrec
        (Partrec.cond (snd.comp snd) (const true).partrec (ce.comp fst))) (const false).partrec
  refine ⟨fun u => (g u).bind (select u), Partrec.bind cg cs, ?_⟩
  intro K _ _ a l hl p hp hs
  obtain ⟨b,hb,hhi,hpar⟩ := hg K a l hl p hp hs
  have key : ∃ r ∈ select (l,p) b, r = true ↔ (Z a p).Infinite := by
    unfold select
    cases hz : d (l,p) with
    | false =>
      have hn := fun h => Bool.false_ne_true (hz.symm.trans ((hd K a l hl p).mpr h))
      exact ⟨false,Part.mem_some _, iff_of_false Bool.false_ne_true (fun hi => hn hi.nonempty)⟩
    | true =>
      have ne := (hd K a l hl p).mp hz
      cases h1 : b.1 with
      | true =>
        exact ⟨false,Part.mem_some _,iff_of_false Bool.false_ne_true
          (fun hi => hi (finite_high a p hp (hhi.mp h1)))⟩
      | false =>
        cases h2 : b.2 with
        | true =>
          exact ⟨true,Part.mem_some _,iff_of_true rfl
            (FieldSmoothRationalInfinite K a l hl p hp hs (hpar.mp h2) ne)⟩
        | false =>
          exact he K a l hl p hp hs (fun h => Bool.false_ne_true (h1.symm.trans (hhi.mpr h)))
            (fun h => Bool.false_ne_true (h2.symm.trans (hpar.mpr h))) ne
  obtain ⟨r,hr,h⟩ := key
  exact ⟨r,Part.mem_bind hb hr,h⟩

theorem absolute_test (hd : DecidablePlane) :
    ∃ f : Input →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K]
    (a : K) (l : A), valid a l → ∀ p : P, Abs a p →
    ∃ b ∈ f (l,p), (b = true ↔ (Z a p).Infinite) := by
  obtain ⟨s,cs,hs⟩ := smooth
  obtain ⟨g,cg,hg⟩ := smooth_test hd
  let next (u : Input) (p : P) := g (u.1,p)
  have cn : Partrec₂ next := cg.comp ((fst.comp fst).pair snd)
  refine ⟨fun u => (s u).bind (next u),Partrec.bind cs cn,?_⟩
  intro K _ _ a l hl p hp
  obtain ⟨q,hq,habs,hsm,hiff⟩ := hs K a l hl p hp
  obtain ⟨b,hb,h⟩ := hg K a l hl q habs hsm
  exact ⟨b,Part.mem_bind hq hb,h.trans hiff.symm⟩

theorem factor_test (hd : DecidablePlane) :
    ∃ f : Input →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K]
    (a : K) (l : A), valid a l → ∀ p : P, Irreducible (H a p) →
    ∃ b ∈ f (l,p), (b = true ↔ (Z a p).Infinite) :=
  FieldFactorInfinity FieldGeometricFactorTest FieldSplitFactorFinite (absolute_test hd)

theorem single_test (hd : DecidablePlane) :
    ∃ f : Input → Bool, Computable f ∧ ∀ (K : Type) [Field K] [NumberField K]
    (a : K) (l : A), valid a l → ∀ p : P, (f (l,p) = true ↔ (Z a p).Infinite) :=
  combine FieldFactorLoci (factor_test hd)
end FieldCurve
