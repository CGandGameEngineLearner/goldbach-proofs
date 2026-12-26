import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.BuildBase

namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon

namespace Build

open Computable Polynomial

abbrev Large := (A × A) × List A × List (List A)
abbrev Large.h (u : Large) := u.1.1
abbrev Large.x (u : Large) := u.1.2
abbrev Large.conj (u : Large) := u.2.1
abbrev Large.tables (u : Large) := u.2.2

def checks (T : Ops) (h : A) (us : List A) (ts : List (List A)) : Bool :=
  us.all fun u => ts.any (table T h u)

def large (T : Ops) (m : ℕ) (w : Data) (u : Large) :=
  baseCheck T w.g u.h u.x &&
    table T u.h u.h u.conj &&
    checks T u.h (box m (T.deg w.g) (target T w m)) u.tables

section
variable {X : Type} [Primcodable X]
lemma checksC (T : Ops) {h : X → A} {us : X → List A} {ts : X → List (List A)}
    (hh : Computable h) (hu : Computable us) (ht : Computable ts) :
    Computable fun x => checks T (h x) (us x) (ts x) :=
  allC hu (anyC (ht.comp fst) (tableC T (hh.comp (fst.comp fst)) (snd.comp fst) snd).to₂).to₂

lemma largeC (T : Ops) {m : X → ℕ} {w : X → Data} {u : X → Large}
    (hm : Computable m) (hw : Computable w) (hu : Computable u) :
    Computable fun x => large T (m x) (w x) (u x) := by
  have g := fst.comp (fst.comp hw)
  have d := fst.comp (snd.comp hw)
  have h := fst.comp (fst.comp hu)
  have x := snd.comp (fst.comp hu)
  have n := T.degC.comp g
  have b := boundC hm n (snd.comp d) (expC.comp (fst.comp d) n)
  have e := Primrec.and.to_comp.comp (baseCheckC T g h x)
    (tableC T h h (fst.comp (snd.comp hu)))
  have v := Primrec.and.to_comp.comp e (checksC T h (boxC hm n b) (snd.comp (snd.comp hu)))
  refine v.of_eq ?_
  intro z; simp only [large,target,Data.g,Data.d,Data.s,Large.h,Large.x,Large.conj,Large.tables]
end

variable {K : Type} [Field K] [NumberField K] {H M : IntermediateField K (L K)}
    [NumberField H] [NumberField M] {β : H} {μ : M} {h : A} {T : Ops}
    {w : Data} {u : Large} {m : ℕ}

lemma checks_exists (T : Ops) (hb : valid β h) {us : List A}
    (hr : ∀ u ∈ us, Holds H u) (hm : ∀ u ∈ us, (pol u).Monic) :
    ∃ ts, checks T h us ts = true := by
  simp only [checks,List.all_eq_true,List.any_eq_true]
  induction us with
  | nil => exact ⟨[],fun _ hx => (List.not_mem_nil hx).elim⟩
  | cons u us ih =>
    obtain ⟨x,hx⟩ := table_exists T hb (hm _ List.mem_cons_self) (hr _ List.mem_cons_self)
    obtain ⟨xs,hxs⟩ := ih (fun z hz => hr z (List.mem_cons_of_mem u hz))
      (fun z hz => hm z (List.mem_cons_of_mem u hz))
    refine ⟨x::xs,fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | h
    · exact ⟨_,List.mem_cons_self,hx⟩
    obtain ⟨y,hy,ht⟩ := hxs z h
    exact ⟨y,List.mem_cons_of_mem x hy,ht⟩

lemma checks_sound (hb : valid β h) (hm : 2 ≤ m) {n b : ℕ} {ts : List (List A)}
    (hcs : checks T h (box m n b) ts = true) : Roots H m n b := by
  intro p hp hd hc y hy
  obtain ⟨v,hv,hp'⟩ := RankPlane.word_mem hp n b hd (fun i => by
    rw [← Int.natCast_natAbs];exact_mod_cast hc i)
  have hu : powerWord m v ∈ box m n b := List.mem_map_of_mem hv
  obtain ⟨_,_,ht⟩ := List.any_eq_true.mp (List.all_eq_true.mp hcs _ hu)
  have hm' := monic_box (by omega : 0 < m) _ _ _ hu
  apply holds_of_table hb hm' ht
  refine mem_aroots.mpr ⟨hm'.ne_zero,?_⟩
  rw [pol_powerWord,hp',aeval_comp,map_pow,aeval_X,aeval_map_algebraMap]
  exact hy

lemma large_exists (T : Ops) (hμ : valid μ w.g) (hm : 2 ≤ m) :
    ∃ u, large T m w u = true := by
  let us := box m (T.deg w.g) (target T w m)
  obtain ⟨H,hH,hn,hμH,hall⟩ := cover_words us (μ:L K)
  obtain ⟨β,h,hb,hi⟩ := presentation H
  obtain ⟨x,hx⟩ := read_surj hb _ hμH
  have hm' := (RankPlane.legal_of hb).1
  obtain ⟨conj,hconj⟩ := table_exists T hb hm' ((normal_iff hb).mp hn)
  obtain ⟨ts,hts⟩ := checks_exists T hb hall (monic_box (by omega : 0 < m) _ _)
  refine ⟨((h,x),conj,ts),?_⟩
  simp only [large,Bool.and_eq_true]
  refine ⟨⟨?_,hconj⟩,hts⟩
  change baseCheck T w.g h x = true
  simp only [baseCheck,Bool.and_eq_true,T.legal_iff,T.integral_iff β hb,val_gen]
  refine ⟨⟨RankPlane.legal_of hb,hi⟩,?_⟩
  have hs : T.Models h (readH β) := (T.models β hb).map H.val.toRingHom
  rw [hs.eq,substitute hs,hx,hs.nil,← hμ.1]
  exact (aeval_algHom_apply M.val.toRingHom.toRatAlgHom μ (minpoly ℚ μ)).trans
    (by rw [minpoly.aeval,map_zero])

lemma large_sound (hb : valid β u.h) (hm : 2 ≤ m) (hcs : large T m w u = true) :
    Normal K H ∧ Normal ℚ H ∧ IsIntegral ℤ β ∧
      (↑(u.conj.map (readH β)) : Multiset (L K)) = (pol u.h).aroots (L K) ∧
      Roots H m (T.deg w.g) (target T w m) := by
  simp only [large,Bool.and_eq_true] at hcs
  obtain ⟨⟨hbase,hc⟩,ht⟩ := hcs
  have hm' : (pol u.h).Monic := (RankPlane.legal_of hb).1
  have hn := (normal_iff hb).mpr (holds_of_table hb hm' hc)
  have hs : T.Models u.h (readH β) := (T.models β hb).map H.val.toRingHom
  exact ⟨Normal.tower_top_of_normal ℚ K H,hn,(base_sound hb hbase).1,
    (table_spec hs hm' _).mp hc,checks_sound hb hm ht⟩

lemma large_base (h : large T m w u = true) : baseCheck T w.g u.h u.x = true := by
  simp only [large,Bool.and_eq_true] at h
  exact h.1.1

end Build

end
end PRank
