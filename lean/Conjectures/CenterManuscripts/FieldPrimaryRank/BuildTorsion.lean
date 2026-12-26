import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.BuildNormal

namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon

namespace Build

open Computable

variable (T : Ops)
def mult (s : Input) (P : PtCode) (m : ℕ) : PtCode :=
  Nat.rec none (fun _ Q => T.plus s Q P) m

def uniq (l : A) (ps : List PtCode) : Bool × List PtCode :=
  ps.foldr (fun x t => (!t.2.any (eqPt l x) && t.1, x::t.2)) (true,[])

def checkPoints (s : Input) (m : ℕ) (ps : List PtCode) :=
  ps.length == m^2 && (uniq s.1 ps).1 &&
    ps.all (fun P => Ops.onCurve s P && eqPt s.1 (mult T s P m) none)

section C
variable {X : Type} [Primcodable X] {s : X → Input} {p : X → PtCode} {m : X → ℕ}
    {l : X → A} {ps : X → List PtCode}

lemma multC (hs : Computable s) (hp : Computable p) (hm : Computable m) :
    Computable fun x => mult T (s x) (p x) (m x) :=
  Computable.nat_rec hm (const none)
    (T.plusC.comp ((hs.comp fst).pair ((snd.comp snd).pair (hp.comp fst)))).to₂

lemma uniqC (hl : Computable l) (hp : Computable ps) :
    Computable fun x => uniq (l x) (ps x) := by
  have h : Computable fun x : X × PtCode × Bool × List PtCode =>
      (x.2.2.2.any (eqPt (l x.1) x.2.1)) :=
    anyC (snd.comp (snd.comp snd)) (eqPtC.comp
      ((hl.comp (fst.comp fst)).pair ((fst.comp (snd.comp fst)).pair snd))).to₂
  exact foldC hp (const (true,[])) (((Primrec.and.to_comp.comp
    (Primrec.not.to_comp.comp h) (fst.comp (snd.comp snd)))).pair
    (list_cons.comp (fst.comp snd) (snd.comp (snd.comp snd)))).to₂

lemma checkPointsC (hs : Computable s) (hm : Computable m) (hp : Computable ps) :
    Computable fun x => checkPoints T (s x) (m x) (ps x) := by
  have a := hs.comp (fst (β:=PtCode))
  have b := multC T a snd (hm.comp fst)
  have c := allC hp (Primrec.and.to_comp.comp (Ops.onCurveC a snd)
    (eqPtC.comp ((fst.comp a).pair (b.pair (const none))))).to₂
  exact Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
    (Primrec.beq.to_comp.comp (list_length.comp hp) (expC.comp hm (const 2)))
    (fst.comp (uniqC (fst.comp hs) hp))) c
end C

variable {T} {F : Type} [Field F] {v : A → F} {s : Input}
    {W : Affine F}

lemma decode_mult (h : T.Models s.1 v) (hw : curve v s = W)
    {P : PtCode} {Y : W.Point} (hy : decodePt v P = coords Y) (m : ℕ) :
    decodePt v (mult T s P m) = coords (m • Y) := by
  induction m with
  | zero => rw [zero_smul];rfl
  | succ m ih =>
    rw [succ_nsmul]
    exact h.plus hw ih hy

lemma uniq_spec {l : A} (h : T.Models l v) (ps : List PtCode) :
    ((uniq l ps).1 = true ↔ (ps.map (decodePt v)).Nodup) ∧ (uniq l ps).2 = ps := by
  induction ps with
  | nil => simp [uniq]
  | cons x ps ih =>
    change ((!((uniq l ps).2.any (eqPt l x)) && (uniq l ps).1) = true ↔ _) ∧
      x :: (uniq l ps).2 = _
    simp only [ih.2,Bool.and_eq_true,ih.1,List.map_cons,List.nodup_cons,List.mem_map]
    simp [Bool.eq_false_iff,List.any_eq_true,h.point]
    exact fun _ => forall_congr' fun y => forall_congr' fun _ => not_congr eq_comm

variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K} [E.IsElliptic]
    {u : A → L K} {m : ℕ}

def covered (E : WeierstrassCurve K) (m : ℕ) (u : A → L K) (ps : List PtCode) :=
  ∃ ts : List (B E), ts.Nodup ∧ (∀ Q, Q ∈ ts ↔ m • Q = 0) ∧
    ps.map (decodePt u) = ts.map coords

omit [NumberField K] in
lemma points_spec (h : T.Models s.1 u) (hw : curve u s = E.toAffine.baseChange (L K))
    (ps : List PtCode) :
    checkPoints T s m ps = true ↔
      (ps.length = m^2 ∧ (ps.map (decodePt u)).Nodup) ∧
      ∀ P ∈ ps, ∃ Y : B E, decodePt u P = coords Y ∧ m • Y = 0 := by
  have : (E.toAffine.baseChange (L K)).IsElliptic := by change (E.map (algebraMap K (L K))).IsElliptic; infer_instance
  simp only [checkPoints,Bool.and_eq_true,beq_iff_eq,(uniq_spec h _).1,List.all_eq_true,
    h.on_curve hw,h.point]
  constructor
  · rintro ⟨hp,hq⟩
    refine ⟨hp,fun P hP => ?_⟩
    obtain ⟨⟨Y,hy⟩,hz⟩ := hq P hP
    exact ⟨Y,hy,coords_injective ((decode_mult h hw hy m).symm.trans hz)⟩
  rintro ⟨hp,hq⟩
  refine ⟨hp,fun P hP => ?_⟩
  obtain ⟨Y,hy,hz⟩ := hq P hP
  exact ⟨⟨Y,hy⟩,by rw [decode_mult h hw hy,hz];rfl⟩

lemma cover_points (h : T.Models s.1 u) (hw : curve u s = E.toAffine.baseChange (L K))
    (hm : 2 ≤ m) {ps : List PtCode} (hc : checkPoints T s m ps = true) :
    covered E m u ps := by
  obtain ⟨⟨hl,hn⟩,hp⟩ := (points_spec h hw ps).mp hc
  let U := tors E m
  let f : U → _ := fun Q => coords Q.val
  obtain ⟨ts,ht⟩ := list_witness f (ps.map (decodePt u)) (by
    intro y hy
    obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hy
    obtain ⟨Y,hY,h0⟩ := hp P hP
    exact ⟨⟨Y,h0⟩,hY.symm⟩)
  have ht' : (ts.map (fun t => t.val)).map coords = ps.map (decodePt u) := by
    rw [List.map_map];exact ht
  rw [← ht',(List.nodup_map_iff coords_injective)] at hn
  have hn' : ts.Nodup := (List.nodup_map_iff (f:=(fun x : U => x.val)) Subtype.val_injective).mp hn
  have : Finite U := (Conjectures.CenterManuscripts.FieldDivisionGeometry K E m hm 0).1
  let : Fintype U := Fintype.ofFinite _
  have hu : ts.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hn',← Nat.card_eq_fintype_card,
      show Nat.card U = m^2 from (Conjectures.CenterManuscripts.FieldDivisionGeometry K E m hm 0).2]
    have le := congrArg List.length ht
    simpa [hl] using le
  refine ⟨_,hn,fun Q => ?_,ht'.symm⟩
  rw [List.mem_map]
  constructor
  · rintro ⟨t,_,rfl⟩
    exact t.property
  intro hQ
  exact ⟨⟨Q,hQ⟩,List.mem_toFinset.mp (by rw [hu];exact Finset.mem_univ _),rfl⟩

lemma points_exist (h : T.Models s.1 u) (hw : curve u s = E.toAffine.baseChange (L K))
    (hm : 2 ≤ m) (hf : ∀ Q : tors E m, ∃ P, decodePt u P = coords Q.val) :
    ∃ ps, checkPoints T s m ps = true := by
  let U := tors E m
  have : Finite U := (Conjectures.CenterManuscripts.FieldDivisionGeometry K E m hm 0).1
  let : Fintype U := Fintype.ofFinite _
  let ts := (Finset.univ : Finset U).toList
  let f : U → _ := fun Q => coords Q.val
  obtain ⟨ps,hp⟩ := list_witness (decodePt u) (ts.map f) (by
    intro y hy
    obtain ⟨Q,_,rfl⟩ := List.mem_map.mp hy
    exact hf Q)
  refine ⟨ps,(points_spec h hw ps).mpr ⟨⟨?_,?_⟩,?_⟩⟩
  · have hlen := congrArg List.length hp
    simpa [ts,← Nat.card_eq_fintype_card,show Nat.card U = m^2 from
      (Conjectures.CenterManuscripts.FieldDivisionGeometry K E m hm 0).2] using hlen
  · rw [hp]
    exact List.Nodup.map (show Function.Injective f from coords_injective.comp Subtype.val_injective)
      (Finset.nodup_toList _)
  intro P hP
  have ht : decodePt u P ∈ ts.map f := hp ▸ (List.mem_map_of_mem hP)
  obtain ⟨t,_,ht⟩ := List.mem_map.mp ht
  exact ⟨t.val,ht.symm,t.property⟩

end Build

end
end PRank
