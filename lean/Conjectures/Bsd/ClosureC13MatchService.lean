import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC11c13
import Conjectures.Bsd.ClosureC13MatchService.Variation
import Conjectures.Bsd.ClosureC08OptimizerTheory.M15_Wave

/- SPDX-License-Identifier: Apache-2.0
   Adapted to the exported interfaces from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   lean/OAI/NumberTheory/BSD/RADCOM/C13/Match/{Plan,Comparison}.lean
   and Pencil/Cut/Place.lean. Uses the exactness and specialization
   lemmas in ClosureC08OptimizerTheory and ClosureC07KernelTheory. -/

noncomputable section
namespace Conjectures.Bsd.StepComparison
open SeedC03 SeedC03.Sheet SeedC03.HeckeWeil.AR RadcomC11C13 RadcomC11C13.Match
open SeedC06 SeedC10C13.C13
open ClosureC07KernelAux
open Filter Set Topology
open scoped Classical Quaternion

/- Comparison relations and naturality. -/

section
variable {T : Tower} {C : Sheet} {W : Coh} {m u : Finset ℕ} {D Q t : HMat ℕ}
    {α I : Type}

namespace Plan
variable (P : Plan T m u D) {F G : Pen T C} {ℓ : C.LocLen} {n : ℕ}

include P in
theorem shiftMem (hq : Q ∈ mixedDom m u t) : Q+D ∈ mixedDom m u t :=
  twist hq P.frame.width (nullFrame P.frame)

def span (F : Pen T C) (Q : HMat ℕ) (n : ℕ) : C.Arr :=
  (F.map (Q - P.R n) Q (P.s n)).pair (F.map (Q - P.R n) (Q+D) (P.t n))

theorem spanOn (F : Pen T C) (Q n) :
    (P.span F Q n).On (F.obj (Q-P.R n)) ((F.obj Q).plus (F.obj (Q+D))) :=
  pair_on (F.map_on ..) (F.map_on ..)

theorem smem (Q) (n) : P.s n ∈ T.H (Q - (Q - P.R n)) := by simpa using (P.left n).mem

theorem tmem (Q) (n) : P.t n ∈ T.H (Q+D - (Q - P.R n)) := by
  rw [add_sub_right_comm, sub_sub_cancel]
  exact (P.right n).mem

theorem spanFst (F : Pen T C) (Q n) :
    ((F.obj Q).fst (F.obj (Q+D))).comp (P.span F Q n) =
    F.map (Q - P.R n) Q (P.s n) := by
  simpa only [span,Pen.tgt_map] using
    fst_comp_pair (f := F.map (Q-P.R n) Q (P.s n)) (g := F.map (Q-P.R n) (Q+D) (P.t n))
      (by simp)

theorem spanSnd (F : Pen T C) (Q n) :
    ((F.obj Q).snd (F.obj (Q+D))).comp (P.span F Q n) =
    F.map (Q - P.R n) (Q+D) (P.t n) := by
  simpa only [span,Pen.tgt_map] using
    snd_comp_pair (f := F.map (Q-P.R n) Q (P.s n)) (g := F.map (Q-P.R n) (Q+D) (P.t n))
      (by simp)

theorem spanShift (F : Pen T C) (d Q n) :
    P.span (F.shift d) Q n = P.span F (Q+d) n := by
  unfold span Pen.shift Pen.slice
  simp only
  rw [add_sub_right_comm Q, add_right_comm Q d]

theorem natural {a} (hf : F.Hom G a) (hq : Q ∈ F.dom ∩ G.dom)
    (hd : Q+D ∈ F.dom ∩ G.dom) (hn : Q - P.R n ∈ F.dom ∩ G.dom) :
    (HasPlus.plus (a Q) (a (Q+D))).map (P.span F Q n).im ≤ (P.span G Q n).im := by
  have h : (HasPlus.plus (a Q) (a (Q+D))).comp (P.span F Q n) =
      (P.span G Q n).comp (a (Q - P.R n)) := by
    unfold span
    rw [Arr.plus_pair,Arr.pair_comp,hf.natural hn hq (P.smem ..),hf.natural hn hd (P.tmem ..)] <;> simp [(hf.on hq).src,(hf.on hd).src]
  rw [← Arr.im_comp,h,Arr.im_comp]
  exact Arr.map_le_im ..
end Plan
end

section
variable {T : Tower} {C : Sheet} {W : Coh} {m u : Finset ℕ} {D Q t : HMat ℕ}
    {α I : Type}

namespace Plan
variable (P : Plan T m u D) {F G : Pen T C} {ℓ : C.LocLen} {n : ℕ}

variable [T.Laws] (H : MixedPencil m u F ℓ)
include P H

theorem same (hq : Q ∈ mixedDom m u 0) :
    ℓ.obj (F.obj Q) = ℓ.obj (F.obj (Q+D)) :=
  H.grow.control.shift hq P.frame.disjoint P.frame.width (nullFrame P.frame)

theorem converge (hq : Q ∈ mixedDom m u 0) :
    Tendsto (fun n => ℓ.obj (F.obj (Q-P.R n))) atTop (𝓝 (ℓ.obj (F.obj Q))) :=
  H.grow.control.limit P hq

variable [ℓ.Strict]

theorem firstMono (hn : Q - P.R n ∈ mixedDom m u 0) :
    (F.map (Q - P.R n) Q (P.s n)).Mono := by
  simpa using (P.left n).mono H (H.dom.symm.subset hn)

theorem mono (hn : Q - P.R n ∈ mixedDom m u 0) : (P.span F Q n).Mono :=
  (P.firstMono H hn).pair_left _

theorem length (hq : Q ∈ mixedDom m u 0) :
    Tendsto (fun n => ℓ (P.span F Q n).im) atTop (𝓝 (ℓ.obj (F.obj Q))) := by
  refine (P.converge H hq).congr' ?_
  filter_upwards [P.lower hq] with n hn
  rw [← (P.spanOn F Q n).src]
  exact (monoIm (by rw [(P.spanOn F Q n).src]; exact H.loc (H.dom.symm.subset hn))
    (P.mono H hn)).symm

theorem fst (hq : Q ∈ mixedDom m u 0) :
    Tendsto (fun n => ℓ (((F.obj Q).fst (F.obj (Q+D))).map (P.span F Q n).im))
      atTop (𝓝 (ℓ.obj (F.obj Q))) := by
  refine (P.converge H hq).congr' ?_
  filter_upwards [P.lower hq] with n hn
  rw [← Arr.im_comp,spanFst]
  simpa only [Pen.src_map] using
    (monoIm (ℓ := ℓ) (by simpa using H.loc (H.dom.symm.subset hn)) (P.firstMono H hn)).symm

theorem snd (hq : Q ∈ mixedDom m u 0) :
    Tendsto (fun n => ℓ (((F.obj Q).snd (F.obj (Q+D))).map (P.span F Q n).im))
      atTop (𝓝 (ℓ.obj (F.obj (Q+D)))) := by
  rw [← P.same H hq]
  refine (P.converge H hq).congr' ?_
  filter_upwards [P.lower hq] with n hn
  rw [← Arr.im_comp,spanSnd]
  have hm := (P.right n).mono H (H.dom.symm.subset hn)
  rw [← add_assoc,sub_add_cancel] at hm
  simpa only [Pen.src_map] using
    (monoIm (ℓ := ℓ) (by simpa using H.loc (H.dom.symm.subset hn)) hm).symm
end Plan
end

/- Transport of nested cuts on arbitrary mixed tails. -/

section
variable {T : Tower} {C : Sheet} {W : Coh} {m u : Finset ℕ} {D Q t : HMat ℕ}
    {α I : Type}

namespace Plan
variable (P : Plan T m u D) {F G : Pen T C} {ℓ : C.LocLen} {n : ℕ}

variable [T.Laws] (H : MixedPencil m u F ℓ)
include H

theorem restrictLex (sub : mixedDom m u t ⊆ F.dom) :
    PenExt.Lex (PenExt.restrict F (mixedDom m u t)) where
  toDomain := by
    change Pen.Domain F.supp (mixedDom m u t)
    rw [H.supp]
    exact domainMixed ..
  map_one ha := H.exact.map_one (sub ha)
  map_add ha hb hs ht := H.exact.map_add (sub ha) (sub hb) hs ht
  map_comp ha hb hc hs ht := H.exact.map_comp (sub ha) (sub hb) (sub hc) hs ht
  lexAt ha ho hd hp := by
    have h := H.exact.lexAt (sub ha) ho hd hp
    exact ⟨h.mono,h.exact⟩

variable [ℓ.Strict]
include P

theorem cuts {X : HMat ℕ → C.Cut} (hq : Q ∈ mixedDom m u t)
    (sub : mixedDom m u t ⊆ F.dom)
    (hx : PenExt.LexCut (PenExt.restrict F (mixedDom m u t)) X) :
    ℓ (X Q) = ℓ (X (Q+D)) ∧
    ∀ c < ℓ (X Q), ∀ᶠ n in atTop,
      c ≤ ℓ ((P.span F Q n).im ⊓ (F.obj Q).box (F.obj (Q+D)) (X Q) (X (Q+D))) := by
  have h := restrictLex H sub
  have hl : LocalOn (PenExt.restrict F (mixedDom m u t)) ℓ := fun _ h => H.loc (sub h)
  have hX : Control m u t (fun a => ℓ.obj (F.obj a)) (fun a => ℓ (X a)) :=
    ⟨H.grow,sub.trans H.dom.subset,stableMon h hl hx.toStable,coMon h hl hx⟩
  have hd := P.shiftMem hq
  refine ⟨hX.shift hq P.frame.disjoint P.frame.width (nullFrame P.frame),fun c hc => ?_⟩
  filter_upwards [P.lower hq,(hX.limit P hq).eventually (lt_mem_nhds hc)] with n hn hn'
  refine (le_of_lt hn').trans ?_
  have spanOn := P.spanOn F Q n
  have hm := P.mono H (H.dom.subset (sub hn))
  rw [← ℓ.map_eq hm ((H.loc (sub hn)).of_le (hx.le hn)) (by rw [spanOn.src]; exact hx.le hn)]
  have hi := (P.span F Q n).im_le_full
  rw [spanOn.tgt] at hi
  apply ℓ.mono (((localPlus (H.loc (sub hq)) (H.loc (sub hd))).of_le hi).inf_left)
  refine le_inf (Arr.map_le_im ..) ((Ob.le_box_iff ((Arr.map_le_im ..).trans hi)).mpr ?_)
  rw [← Arr.map_comp, ← Arr.map_comp, spanFst,spanSnd]
  exact ⟨hx.action hn hq (P.smem ..),hx.action hn hd (P.tmem ..)⟩
end Plan
end

/- Exactness on the generic fiber and each reduction. -/

section
variable {T : Tower} {C : Sheet} {W : Coh} {m u : Finset ℕ} {D Q t : HMat ℕ}
    {α I : Type}


variable [W.Strict] {F : Pen T W.C} (H : Input m u F)
include H

theorem short {a d : HMat ℕ} {s t : T.A}
    (ha : a ∈ F.dom) (ho : d.On F.supp) (hd : d.Step) (hp : T.Pencil d s t) :
    ShortExact (F.col a d s t) (F.row a d s t) :=
  ⟨(H.lexAt ha ho hd hp).exact,(H.lexAt ha ho hd hp).mono,H.epi ha ho hd hp⟩

theorem genShort {a d : HMat ℕ} {s t : T.A}
    (ha : a ∈ F.dom) (ho : d.On F.supp) (hd : d.Step) (hp : T.Pencil d s t) :
    ShortExact ((PenExt.gen F).col a d s t) ((PenExt.gen F).row a d s t) := by
  have h := W.η.shortExact_arrT (short H ha ho hd hp)
  rw [Pen.col,Pen.row,W.η.arr_pairT,W.η.arr_copairT,W.η.arr_negT] at h
  · exact h
  all_goals simp [Arr.tgt_neg]

theorem generic : MixedPencil m u (PenExt.gen F) (Length.loc W.G) where
  supp := H.supp
  dom := H.dom
  loc := fun _ _ => trivial
  law := H.rank
  exact := by
    refine { toDomain := H.toDomain, map_one := ?_, map_add := ?_, map_comp := ?_, lexAt := ?_, epi := ?_ }
    · intro a ha
      change W.η.arr (F.map a a 1) = _
      rw [H.map_one ha,W.η.arr_idT]
      rfl
    · intro a b s t ha hb hs ht
      change W.η.arr (F.map a b (s+t)) = _
      rw [H.map_add ha hb hs ht,W.η.arr_addT]
      · rfl
      · exact ⟨by simp,by simp⟩
    · intro a b c s t ha hb hc hs ht
      change _ = W.η.arr (F.map a c (t*s))
      rw [← H.map_comp ha hb hc hs ht,W.η.arr_compT]
      · rfl
      · simp
    · intro a d s t ha ho hd hp
      have h := genShort H ha ho hd hp
      exact ⟨h.mono,h.toExact⟩
    · intro a d s t ha ho hd hp
      exact (genShort H ha ho hd hp).epi
end

section
variable {T : Tower} {C : Sheet} {W : Coh} {m u : Finset ℕ} {D Q t : HMat ℕ}
    {α I : Type}


variable [W.Strict] {F : Pen T W.C} (H : Input m u F)
include H

theorem redShort (v : W.Place) (h : ℝ) {a d : HMat ℕ} {s t : T.A}
    (ha : a ∈ F.dom) (ho : d.On F.supp) (hd : d.Step) (hp : T.Pencil d s t) :
    ShortExact ((PenExt.red F v h).col a d s t) ((PenExt.red F v h).row a d s t) := by
  have hb := more H.toLex ha ho hd
  have hc := more H.toLex hb ho hd
  have hB := H.bun hb
  have hC := H.bun hc
  have k := v.shortExact_redArr h (short H ha ho hd hp)
    (by rw [Pen.row,tgt_copair,Arr.tgt_neg,Pen.tgt_map];exact hC)
  rw [Pen.col,Pen.row,v.redArr_pair,v.redArr_copair,v.redArr_neg] at k
  · exact k
  all_goals simp [Arr.tgt_neg, Arr.src_neg, hB.live v]

theorem reduced (v : W.Place) {h : ℝ} (hp : 0 ≤ h) :
    MixedPencil m u (PenExt.red F v h) W.charge.loc where
  supp := H.supp
  dom := H.dom
  loc := fun _ _ => (v.tor_red hp _).strict
  law := by
    obtain ⟨c,hc⟩ := H.rank
    refine ⟨v.weight*h*c,fun q hq => ?_⟩
    change W.d (v.red h (F.obj _)) = _
    rw [v.d_red hp (H.bun (H.dom.symm.subset (basePos hq))),hc q hq, ← mul_assoc]
  exact := by
    refine { toDomain := H.toDomain, map_one := ?_, map_add := ?_, map_comp := ?_, lexAt := ?_, epi := ?_ }
    · intro a ha
      change v.redArr h (F.map a a 1) = _
      rw [H.map_one ha,v.redArr_id]
      rfl
    · intro a b s t ha hb hs ht
      change v.redArr h (F.map a b (s+t)) = _
      rw [H.map_add ha hb hs ht,v.redArr_add]
      · rfl
      · exact ⟨by simp,by simp⟩
    · intro a b c s t ha hb hc hs ht
      change _ = v.redArr h (F.map a c (t*s))
      rw [← H.map_comp ha hb hc hs ht,v.redArr_comp]
      · rfl
      · simp
    · intro a d s t ha ho hd hp
      have h := redShort H v h ha ho hd hp
      exact ⟨h.mono,h.toExact⟩
    · intro a d s t ha ho hd hp
      exact (redShort H v h ha ho hd hp).epi
end

/- Specialization commutes with taking the image of each span. -/

section
variable {T : Tower} {C : Sheet} {W : Coh} {m u : Finset ℕ} {D Q t : HMat ℕ}
    {α I : Type}


variable [W.Strict] {F : Pen T W.C} (H : Input m u F)
include H

theorem bundle (hq : Q ∈ mixedDom m u 0) : W.Bundle (F.obj Q) :=
  H.bun (H.dom.symm.subset hq)

variable [T.Laws] (P : Plan T m u D)

theorem specialize (hq : Q ∈ mixedDom m u 0) (v : W.Place) {h : ℝ} (p : 0 ≤ h) :
    ∀ᶠ n in atTop,
      v.spec h (HasPlus.plus (F.obj Q) (F.obj (Q+D))) (P.span (PenExt.gen F) Q n).im =
        (P.span (PenExt.red F v h) Q n).im := by
  filter_upwards [P.lower hq] with n hn
  have a := bundle H hn
  have b := bundle H hq
  have c := bundle H (P.shiftMem hq)
  have eta : W.η.arr (P.span F Q n) = P.span (PenExt.gen F) Q n := by
    unfold Plan.span
    rw [W.η.arr_pairT]
    · rfl
    · simp
  have rho : v.redArr h (P.span F Q n) = P.span (PenExt.red F v h) Q n := by
    unfold Plan.span
    rw [v.redArr_pair]
    · rfl
    all_goals simp [b.live v,c.live v]
  have mono : (v.redArr h (P.span F Q n)).Mono := by
    rw [rho]
    exact P.mono (reduced H v p) hn
  have e := (a.dom_full v).spec_map_of_mono p (b.plus c) (P.spanOn F Q n) mono
  rw [v.spec_full p a,eta,rho,Arr.map_full,Arr.map_full] at e
  · exact e
  · exact (P.spanOn ..).src
  · exact (P.spanOn ..).src
end

section
variable {T : Tower} {C : Sheet} {W : Coh} {m u : Finset ℕ} {D Q t : HMat ℕ}
    {α I : Type}


variable [W.Strict] {F : Pen T W.C} (H : Input m u F)
include H

variable [T.Laws] (P : Plan T m u D)

theorem approximate (hq : Q ∈ mixedDom m u 0) (vs : α → W.Place) :
    ApproxSpecIso W vs (F.obj Q) (F.obj (Q+D)) (fun n => (P.span (PenExt.gen F) Q n).im) where
  left := bundle H hq
  right := bundle H (P.shiftMem hq)
  rk := P.same (generic H) hq
  host := Eventually.of_forall fun n => by
    refine ⟨(bundle H hq).plus (bundle H (P.shiftMem hq)), ?_⟩
    rw [W.η.ob_plusT]
    have le := (P.span (PenExt.gen F) Q n).im_le_full
    rw [(P.spanOn (PenExt.gen F) Q n).tgt] at le
    exact le
  length := P.length (generic H) hq
  fst := P.fst (generic H) hq
  snd := P.snd (generic H) hq
  red_fst k _ p := by
    refine (P.fst (reduced H (vs k) p) hq).congr' ?_
    filter_upwards [specialize H P hq (vs k) p] with n e
    rw [e]
    rfl
  red_snd k _ p := by
    refine (P.snd (reduced H (vs k) p) hq).congr' ?_
    filter_upwards [specialize H P hq (vs k) p] with n e
    rw [e]
    rfl
end

section
variable {T : Tower} {C : Sheet} {W : Coh} {m u : Finset ℕ} {D Q t : HMat ℕ}
    {α I : Type}


namespace Plan
variable (P : Plan T m u D)
structure Square (P : Plan T m u D) (F G : Pen T C) (Q R : HMat ℕ) (a b : C.Arr) : Prop where
  left : a.On (F.obj Q) (G.obj R)
  right : b.On (F.obj (Q+D)) (G.obj (R+D))
  map : ∀ᶠ n in atTop, (HasPlus.plus a b).map (P.span F Q n).im ≤ (P.span G R n).im

variable {F G : Pen T C} (hf : F.dom = mixedDom m u 0) (hg : G.dom = mixedDom m u 0)
    (hq : Q ∈ mixedDom m u 0) {a : HMat ℕ → C.Arr}
include hf hg hq

theorem square (ha : F.Hom G a) : P.Square F G Q Q (a Q) (a (Q+D)) := by
  have mem {B} (hb : B ∈ mixedDom m u 0) : B ∈ F.dom ∩ G.dom :=
    ⟨hf.symm.subset hb, hg.symm.subset hb⟩
  have hd := P.shiftMem hq
  refine ⟨ha.on (mem hq), ha.on (mem hd), ?_⟩
  filter_upwards [P.lower hq] with n hn
  exact P.natural ha (mem hq) (mem hd) (mem hn)

theorem squareShift (hs : G.supp = m ∪ u) {d} (hr : Q+d ∈ mixedDom m u 0)
    (ha : F.Hom (G.shift d) a) : P.Square F G Q (Q+d) (a Q) (a (Q+D)) := by
  have mem {B} (hb : B ∈ mixedDom m u 0) (hb' : B+d ∈ mixedDom m u 0) :
      B ∈ F.dom ∩ (G.shift d).dom :=
    ⟨hf.symm.subset hb, by rw [hs]; exact hb.1, hg.symm.subset hb'⟩
  have hi := mem hq hr
  have hj := mem (P.shiftMem hq) (by rw [add_right_comm]; exact P.shiftMem hr)
  refine ⟨ha.on hi, by rw [add_right_comm]; exact ha.on hj, ?_⟩
  filter_upwards [P.lower hq, P.lower hr] with n hn hn'
  rw [← P.spanShift]
  exact P.natural ha hi hj (mem hn (by rw [sub_add_eq_add_sub]; exact hn'))

end Plan
end

/- Simultaneous realization over all endpoint pairs. -/

section
variable {T : Tower} {C : Sheet} {W : Coh} {m u : Finset ℕ} {D Q t : HMat ℕ}
    {α I : Type}

variable [W.Strict] [T.Laws]

def Realizes (P : Plan T m u D) (v : α → W.Place) (p : IsoSatParams W)
    (F : I → Pen T W.C) (M : I → HMat ℕ → W.G.Arr) : Prop :=
  IsoSatOut W v p
    (fun i : I × mixedDom m u 0 => (F i.1).obj i.2)
    (fun i => (F i.1).obj (i.2 + D))
    (fun i n => (P.span (PenExt.gen (F i.1)) i.2 n).im)
    (fun i => M i.1 i.2)

variable {P : Plan T m u D} {v : α → W.Place} {p : IsoSatParams W}
    {F : I → Pen T W.C} {M : I → HMat ℕ → W.G.Arr}
    (hf : ∀ i, Input m u (F i))

include hf in
theorem Plan.realize (P : Plan T m u D) (hs : IsoSat W v) (p : IsoSatParams W) :
    ∃ M, Realizes P v p F M := by
  classical
  obtain ⟨e,he⟩ := hs.realize p (I := I × mixedDom m u 0)
    (fun i => (F i.1).obj i.2) (fun i => (F i.1).obj (i.2 + D))
    (fun i n => (P.span (PenExt.gen (F i.1)) i.2 n).im)
    (fun i => approximate (hf i.1) P i.2.2 v)
  let M i Q := if h : Q ∈ mixedDom m u 0 then e (i, ⟨Q,h⟩) else (W.η.ob ((F i).obj Q)).id
  have eq : e = fun i => M i.1 i.2 := by funext i; simp [M,i.2.2]
  rw [eq] at he
  exact ⟨M,he⟩

namespace Realizes

variable (hm : Realizes P v p F M)
    {i j : I} {R : HMat ℕ}
include hm

omit [W.Strict] [T.Laws] in
theorem square (hq : Q ∈ mixedDom m u 0) (hr : R ∈ mixedDom m u 0)
    {a b} (sq : P.Square (PenExt.gen (F i)) (PenExt.gen (F j)) Q R a b)
    (ha : a ∈ p.ga) (hb : b ∈ p.ga) :
    Arr.comp (M j R) a = Arr.comp b (M i Q) :=
  hm.natural (i, ⟨Q,hq⟩) (j, ⟨R,hr⟩) ha hb sq.left sq.right sq.map

include hf

theorem red (hq : Q ∈ mixedDom m u 0) (hr : R ∈ mixedDom m u 0)
    {k : α} {h} (hh : 0 ≤ h)
    {a b} (sq : P.Square (PenExt.red (F i) (v k) h) (PenExt.red (F j) (v k) h) Q R a b)
    (ha : a ∈ p.ca) (hb : b ∈ p.ca) :
    Arr.comp (Match.shadow (F j) D (M j) (v k) h R) a =
    Arr.comp b (Match.shadow (F i) D (M i) (v k) h Q) := by
  refine hm.shadow_natural (i, ⟨Q,hq⟩) (j, ⟨R,hr⟩) k hh ha hb sq.left sq.right ?_
  filter_upwards [sq.map, specialize (hf i) P hq (v k) hh, specialize (hf j) P hr (v k) hh] with n hn ei ej
  rw [ei, ej]
  exact hn

end Realizes
end

section
variable {T : Tower} {C : Sheet} {W : Coh} {m u : Finset ℕ} {D Q t : HMat ℕ}
    {α I : Type}

variable [W.Strict] [T.Laws]

variable {P : Plan T m u D} {v : α → W.Place} {p : IsoSatParams W}
    {F : I → Pen T W.C} {M : I → HMat ℕ → W.G.Arr}
    (hf : ∀ i, Input m u (F i))


include hf in
theorem Realizes.result (hm : Realizes P v p F M) : Matches m u D v p F M where
  specIso i Q hq := hm.specIso (i,⟨Q,(hf i).dom.subset hq⟩)
  natural i j _ _ hqa h := by
    have hq := (hf i).dom.subset hqa
    exact hm.square (i := i) (j := j) hq hq
      (P.square (F := PenExt.gen (F i)) (G := PenExt.gen (F j))
        (hf i).dom (hf j).dom hq h)
  natural_red i j k l _ _ hh hqa h := by
    have hq := (hf i).dom.subset hqa
    exact hm.red hf (i := i) (j := j) (k := k) hq hq hh
      (P.square (F := PenExt.red (F i) (v k) l) (G := PenExt.red (F j) (v k) l)
        (hf i).dom (hf j).dom hq h)
  shift i j _ _ _ hqa hra h := by
    have hq := (hf i).dom.subset hqa
    have hr := (hf j).dom.subset hra
    exact hm.square (i := i) (j := j) hq hr
      (P.squareShift (F := PenExt.gen (F i)) (G := PenExt.gen (F j))
        (hf i).dom (hf j).dom hq (hf j).supp hr h)
  shift_red i j k l _ _ _ hh hqa hra h := by
    have hq := (hf i).dom.subset hqa
    have hr := (hf j).dom.subset hra
    exact hm.red hf (i := i) (j := j) (k := k) hq hr hh
      (P.squareShift (F := PenExt.red (F i) (v k) l) (G := PenExt.red (F j) (v k) l)
        (hf i).dom (hf j).dom hq (hf j).supp hr h)
  map i _ _ Q hq sub hx hp hp' := by
    obtain ⟨he,hl⟩ := P.cuts (generic (hf i)) hq sub hx
    have hd := P.shiftMem hq
    exact hm.map (i, ⟨Q,(hf i).dom.subset (sub hq)⟩) hp hp'
      ⟨(hf i).bun (sub hq),hx.le hq⟩ ⟨(hf i).bun (sub hd),hx.le hd⟩ he hl

theorem comparison : Match.Service where
  compare := by
    intro T _ W _ α I m u D frame v _ hs p F hf
    obtain ⟨P⟩ := makePlan T frame
    obtain ⟨M,hm⟩ := P.realize hf hs p
    exact ⟨M,hm.result hf⟩
end

end Conjectures.Bsd.StepComparison
end

theorem Conjectures.Bsd.ClosureC13MatchService : (Conjectures.Bsd.RadcomC11C13.Match.Service) := by
  exact Conjectures.Bsd.StepComparison.comparison
