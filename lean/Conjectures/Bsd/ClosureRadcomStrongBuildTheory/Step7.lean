import Conjectures.Bsd.ClosureRadcomStrongBuildTheory.Step6

-- Adapted from OpenAI math RADCOM under Apache 2.0, revised for SeedC03 and version 4.36.
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
-- C03.Strict.Signature
section
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet

structure CanAdjust
    {W V : Coh} [W.Strict] [V.Strict]
    (c : W.C.Map V.C) [c.Sym]
    (g : W.G.Map V.G)
    (i : W.C.Ob → V.G.Arr) : Prop where
  rk (X) : (g.ob X).rk = X.rk
  bundle {A} : W.Bundle A → V.Bundle (c.ob A)
  d (A) : V.d (c.ob A) = W.d A
  on (A) : (Arr.On (i A)  (V.η.ob (c.ob A))  (g.ob (W.η.ob A)))
  iso (A) : (i A).Iso
  natural (f : W.C.Arr) :
    (Arr.comp (i f.tgt)  (V.η.arr (c.arr f))) = (Arr.comp (g.arr (W.η.arr f))  (i f.src))
  unit : i 1 = V.η.arr c.unit
  split (A B) : i (A * B) = (Arr.comp (i A * i B)  (V.η.arr (c.split A B)))

class Strictifier : Prop where

  adjust
      {W V : Coh} [W.Strict] [V.Strict]
      {c : W.C.Map V.C} [c.Total] [c.PP] [c.Sym]
      {g : W.G.Map V.G} [g.Total] [g.PP] [g.Sym] [g.Strict]
      {i : W.C.Ob → V.G.Arr} :
      CanAdjust c g i →
      ∃ (F : W.Map V) (τ : c.Trans F.c), F.Over g ∧ τ.IsIso ∧ τ.Monoidal ∧
        ∀ A, V.η.arr (τ.app A) = i A

end Conjectures.Bsd.SeedC03.Coh
end
-- C03.Strict.Adjust
section
namespace Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

structure Adjustment (W V : Coh) [W.Strict] [V.Strict] where
  c : W.C.Map V.C
  [ct : c.Total]
  [cp : c.PP]
  [cs : c.Sym]
  g : W.G.Map V.G
  [gt : g.Total]
  [gp : g.PP]
  [gs : g.Sym]
  [gs' : g.Strict]
  i : W.C.Ob → V.G.Arr
  can : CanAdjust c g i

namespace Adjustment

instance {W V : Coh} [W.Strict] [V.Strict] (P : Adjustment W V) : P.c.Total := P.ct
instance {W V : Coh} [W.Strict] [V.Strict] (P : Adjustment W V) : P.c.PP := P.cp
instance {W V : Coh} [W.Strict] [V.Strict] (P : Adjustment W V) : P.c.Sym := P.cs
instance {W V : Coh} [W.Strict] [V.Strict] (P : Adjustment W V) : P.g.Total := P.gt
instance {W V : Coh} [W.Strict] [V.Strict] (P : Adjustment W V) : P.g.PP := P.gp
instance {W V : Coh} [W.Strict] [V.Strict] (P : Adjustment W V) : P.g.Sym := P.gs
instance {W V : Coh} [W.Strict] [V.Strict] (P : Adjustment W V) : P.g.Strict := P.gs'

variable {W V : Coh} [W.Strict] [V.Strict]
variable (P : Adjustment W V)

theorem src_i (A) : (P.i A).src = V.η.ob (P.c.ob A) := (P.can.on A).src
theorem tgt_i (A) : (P.i A).tgt = P.g.ob (W.η.ob A) := (P.can.on A).tgt

theorem rank (A) : V.r (P.c.ob A) = W.r A := by
  have h := (P.can.iso A).rk_eq
  rwa [src_i,tgt_i,P.can.rk] at h

theorem bundle (A) : W.Bundle A ↔ V.Bundle (P.c.ob A) := by
  refine ⟨P.can.bundle,fun b => (W.bundle_iff A).mpr ?_⟩
  intro U u e
  have m := P.c.mono_arrT (A.mono_incl U)
  have t := (W.tor_sub u).mpr e
  have tv : V.Tor (P.c.ob (A.sub U)) := by rw [Tor,rank]; exact t
  have bv : V.Bundle (P.c.ob (A.sub U)) := b.of_mono (by (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (Map.src_arr (c P) (Ob.incl A U)) (congrArg (fun x => (c P).5 x) (src_incl A U)), Eq.trans (Map.tgt_arr (c P) (Ob.incl A U)) (congrArg (fun x => (c P).5 x) (tgt_incl A U))⟩))) m
  have h : W.d (A.sub U) ≤ 0 := by rw [← P.can.d,bv.eq_zero tv,d_zero]
  by_contra ne
  exact (W.charge_pos u e ne).not_ge ((W.d_sub u).symm.trans_le h)

theorem link_bundle (l : P.c.Link) : W.Bundle l.src ↔ V.Bundle l.tgt :=
  (P.bundle _).trans (V.bundle_iso l.iso_on l.isIso)

def Aligned (l : P.c.Link) : Prop := V.η.arr l.iso = P.i l.src

theorem exists_aligned (A) : ∃ l, P.Aligned l ∧ l.src = A := by
  obtain ⟨f,s,j,e,_⟩ := Strict.rename
    (Strict.roof_epi (P.c.ob A)) (Strict.roof_src _) (P.can.iso A)
    (by rw [Strict.roof_tgt,src_i])
  rw [Strict.roof_tgt] at s
  exact ⟨⟨A,f.tgt,by (focus (rename_i auxH2 auxH1 _; exact Map.dom_all (c P) A)),f,⟨s,rfl⟩,j⟩,e,rfl⟩

variable {P} {l m : P.c.Link}

theorem Aligned.eqn (h : P.Aligned l) : V.η.arr l.iso = P.i l.src := h

theorem Aligned.tgt (h : P.Aligned l) :
    V.η.ob l.tgt = P.g.ob (W.η.ob l.src) := by
  simpa only [Map.tgt_arr,Map.Link.tgt_iso,tgt_i] using congrArg Arr.tgt h.eqn

theorem Aligned.arr (h : P.Aligned l) (k : P.Aligned m)
    {f : W.C.Arr} (t : (Arr.On (f)  (l.src)  (m.src))) :
    V.η.arr (l.arr m f) = P.g.arr (W.η.arr f) := by
  have v := h.tgt
  apply (P.can.iso l.src).epi.cancel (by (focus (rename_i auxH1 auxH0; exact Eq.trans (tgt_i P (Map.Link.src l)) (Eq.symm (Eq.trans (Map.src_arr (η V) (Map.Link.arr l m f)) (Eq.trans (congrArg (fun x => (η V).5 x) (Map.Link.src_arr l m f)) v)))))) (by (focus (rename_i auxH1 auxH0; exact Eq.trans (tgt_i P (Map.Link.src l)) (Eq.symm (Eq.trans (Map.src_arr (g P) (Map.arr (η W) f)) (congrArg (fun x => (g P).5 x) (Eq.trans (Map.src_arr (η W) f) (congrArg (fun x => (η W).5 x) (And.left (Iff.mp on_iff t))))))))))
  (focus (rewrite [← h.eqn,← Map.arr_comp,Map.Link.arr_iso,Map.arr_comp,k.eqn,
    h.eqn,← t.src,← t.tgt,P.can.natural]; rotate_left; (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (Map.tgt_arr (c P) f) (congrArg (fun x => (c P).5 x) (And.right (Iff.mp on_iff t)))) (Eq.symm (Map.Link.src_iso m)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (src (Map.arr (c P) f)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Arr.tgt (Map.arr (c P) f)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Arr.tgt (Map.Link.iso m)))); (focus (rename_i auxH1 auxH0; exact And.left (Iff.mp on_iff t))); (focus (rename_i auxH1 auxH0; exact Eq.trans (Map.Link.tgt_iso l) (Eq.symm (Map.Link.src_arr l m f)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (src (Map.Link.iso l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Arr.tgt (Map.Link.iso l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Arr.tgt (Map.Link.arr l m f)))); with_reducible rfl))

theorem Aligned.cut (h : P.Aligned l) {U} (hu : U ≤ l.src.full) :
    V.η.cut (l.cut U) = P.g.cut (W.η.cut U) := by
  obtain ⟨k,e,t⟩ := P.exists_aligned (l.src.sub U)
  (focus (rewrite [← im_incl hu,Map.Link.cut_im k,Map.cut_imT,e.arr h,Map.cut_imT,Map.cut_imT]; rotate_left; (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_incl (Map.Link.src l) U) (Eq.symm t), tgt_incl (Map.Link.src l) U⟩)); (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_incl (Map.Link.src l) U) (Eq.symm t), tgt_incl (Map.Link.src l) U⟩)); with_reducible rfl))

theorem Aligned.cmp (h : P.Aligned l) (k : P.Aligned m) (s : l.src = m.src) :
    V.η.arr (l.cmp m) = (V.η.ob l.tgt).id := by
  (focus (rewrite [← Map.Link.arr_id_cmp l m rfl, h.arr k,Map.arr_id,Map.arr_id,h.tgt]; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.dom_all (g P) (Map.ob (η W) (Map.Link.src l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η W) (Map.Link.src l))); (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_id (Map.Link.src l)) s) (Eq.symm s), Eq.trans (tgt_id (Map.Link.src l)) s⟩)); with_reducible rfl))


theorem Aligned.unique_aux (h : P.Aligned l) (k : P.Aligned m)
    (s : l.src = m.src)
    (q : ¬W.Bundle l.src → (Arr.comp (l.cmp m)  (Strict.roof l.tgt)) = Strict.roof m.tgt) :
    l = m := by
  apply Map.Link.eq_of_cmp s
  rw [← Map.Link.src_cmp l m]
  apply Strict.compare (by (focus (rename_i auxH1 auxH0; exact Map.Link.iso_cmp l m s)))
  · rw [h.cmp k s,Map.Link.src_cmp]
  · rw [Map.Link.src_cmp,Map.Link.tgt_cmp,← P.link_bundle]
    exact q

theorem Aligned.unique (h : P.Aligned l) (k : P.Aligned m)
    (s : l.src = m.src) (b : W.Bundle l.src) : l = m :=
  h.unique_aux k s (fun nb => (nb b).elim)

variable (P)

structure Normal (A : W.C.Ob) (l : P.c.Link) : Prop where
  src : l.src = A
  aligned : P.Aligned l
  matches_roof : ∃ m : P.c.Link,
    m.src = (Strict.roof A).src ∧ P.Aligned m ∧
    m.arr l (Strict.roof A) = Strict.roof l.tgt

variable {P} {A : W.C.Ob}

theorem Normal.roof (h : P.Normal A l)
    (s : m.src = (Strict.roof A).src) (k : P.Aligned m) :
    m.arr l (Strict.roof A) = Strict.roof l.tgt := by
  obtain ⟨n,t,u,v⟩ := h.matches_roof
  have := k.unique u (by (focus (rename_i auxH1 auxH0; exact Eq.trans s (Eq.symm t)))) (by rw [s]; exact Strict.roof_src A)
  rwa [this]

theorem Normal.unique (h : P.Normal A l) (k : P.Normal A m) : l = m := by
  have s := h.src
  apply h.aligned.unique_aux k.aligned (s.trans k.src.symm)
  obtain ⟨n,t,u,v⟩ := h.matches_roof
  intros
  (focus (rewrite [← v,Map.Link.cmp_arr, k.roof t u]; rotate_left; (focus (rename_i auxH2 auxH1 _; exact Eq.trans (Strict.roof_tgt A) (Eq.symm s))); with_reducible rfl))

theorem normal (s : l.src = A) (h : P.Aligned l)
    (k : ¬W.Bundle A → ∃ m : P.c.Link,
      m.src = (Strict.roof A).src ∧ P.Aligned m ∧
      m.arr l (Strict.roof A) = Strict.roof l.tgt) :
    P.Normal A l := by
  refine ⟨s,h,?_⟩
  subst A
  by_cases b : W.Bundle l.src
  · rw [Strict.roof_id b]
    exact ⟨l,by (focus (rename_i auxH1 auxH0; exact Eq.symm (src_id (Map.Link.src l)))),h,by rw [Map.Link.arr_id,Strict.roof_id ((P.link_bundle l).mp b)]⟩
  exact k b

variable (P)

theorem exists_normal (A) : ∃ l, P.Normal A l := by
  obtain ⟨m,h,s⟩ := P.exists_aligned (Strict.roof A).src
  have b : V.Bundle m.tgt := by
    rw [← P.link_bundle,s]
    exact Strict.roof_src A
  obtain ⟨f,t,j,e,r⟩ := Strict.rename
    (p := (Arr.comp (P.c.arr (Strict.roof A))  (m.iso.inv))) (by (focus (rename_i auxH1 auxH0; exact Epi.comp (Map.epi_arr (c P) (Strict.roof_epi A) (Map.dom_all (c P) (src (Strict.roof A))) (Map.dom_all (c P) (tgt (Strict.roof A)))) (Iso.epi (Iso.inv (Map.Link.isIso m))) (Eq.trans (Eq.trans (tgt_inv (Map.Link.iso m)) (Eq.trans (Map.Link.src_iso m) (congrArg (fun x => (c P).5 x) s))) (Eq.symm (Map.src_arr (c P) (Strict.roof A)))))))
    (by rw [src_comp,src_inv,Map.Link.tgt_iso]; exact b)
    (P.can.iso A) (by (focus (rename_i auxH1 auxH0; exact Eq.trans (src_i P A) (Eq.symm (congrArg (fun x => (η V).5 x) (Eq.trans (tgt_comp (Map.arr (c P) (Strict.roof A)) (inv (Map.Link.iso m))) (Eq.trans (Map.tgt_arr (c P) (Strict.roof A)) (congrArg (fun x => (c P).5 x) (Strict.roof_tgt A)))))))))
  rw [tgt_comp,Map.tgt_arr,Strict.roof_tgt] at t r
  let l : P.c.Link := ⟨A,f.tgt,by (focus (rename_i auxH1 auxH0; exact Map.dom_all (c P) A)),f,by (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨t, Eq.refl (tgt f)⟩)),j⟩
  refine ⟨l, normal rfl e (fun nb => ⟨m,s,h,?_⟩)⟩
  exact r ((P.bundle _).not.mp nb)

def link (A) := (P.exists_normal A).choose

theorem normal_link (A) : P.Normal A (P.link A) := (P.exists_normal A).choose_spec

theorem src_link (A) : (P.link A).src = A := (P.normal_link A).src

theorem aligned_link (A) : P.Aligned (P.link A) := (P.normal_link A).aligned

theorem roof_link (A) :
    (P.link (Strict.roof A).src).arr (P.link A) (Strict.roof A) =
      Strict.roof (P.link A).tgt :=
  (P.normal_link A).roof (P.src_link _) (P.aligned_link _)

theorem eq_link (s : l.src = A) (h : P.Aligned l)
    (k : ¬W.Bundle A → ¬V.Bundle l.tgt → ∃ m : P.c.Link,
      m.src = (Strict.roof A).src ∧ P.Aligned m ∧
      m.arr l (Strict.roof A) = Strict.roof l.tgt) :
    P.link A = l :=
  (P.normal_link A).unique <| normal s h (fun nb =>
    k nb ((P.link_bundle l).not.mp (by rwa [s])))

theorem eq_link_bundle (s : l.src = A) (h : P.Aligned l) (b : W.Bundle A) :
    P.link A = l := P.eq_link s h (fun nb => (nb b).elim)

end Adjustment
end Conjectures.Bsd.SeedC03.Coh.SF
end
-- C03.Strict.Aligned
section
namespace Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

namespace Adjustment
variable {W V : Coh} [W.Strict] [V.Strict]
variable {P : Adjustment W V}
variable {l m : P.c.Link}

variable {f : W.C.Arr}

theorem align_post (h : P.Aligned m) (hf : (Arr.On (f)  (l.src)  (m.src)))
    (e : V.η.arr (l.arr m f) = P.g.arr (W.η.arr f)) :
    (Arr.comp (P.g.arr (W.η.arr f))  (V.η.arr l.iso)) =
      (Arr.comp (P.g.arr (W.η.arr f))  (P.i l.src)) := by
  calc
    _ = (Arr.comp (V.η.arr m.iso)  (V.η.arr (P.c.arr f))) := by
      (focus (rewrite [← e, ← Map.arr_comp, Map.Link.arr_iso, Map.arr_comp]; rotate_left; (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (Map.tgt_arr (c P) f) (congrArg (fun x => (c P).5 x) (And.right (Iff.mp on_iff hf)))) (Eq.symm (Map.Link.src_iso m)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (src (Map.arr (c P) f)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (tgt (Map.arr (c P) f)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (tgt (Map.Link.iso m)))); (focus (rename_i auxH1 auxH0; exact And.left (Iff.mp on_iff hf))); (focus (rename_i auxH1 auxH0; exact Eq.trans (Map.Link.tgt_iso l) (Eq.symm (Map.Link.src_arr l m f)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (src (Map.Link.iso l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (tgt (Map.Link.iso l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (tgt (Map.Link.arr l m f)))); with_reducible rfl))
    _ = _ := by rw [h.eqn, ← hf.tgt, ← hf.src, P.can.natural]

theorem aligned_of_mono (h : P.Aligned m) (hf : (Arr.On (f)  (l.src)  (m.src)))
    (mono : f.Mono)
    (e : V.η.arr (l.arr m f) = P.g.arr (W.η.arr f)) :
    P.Aligned l := by
  have k := congrArg Arr.src e
  rw [Map.src_arr,Map.Link.src_arr] at k
  exact Mono.cancel (by (focus (rename_i auxH1 auxH0; exact Map.mono_arr (g P) (Map.mono_arr (η W) mono (Map.dom_all (η W) (src f)) (Map.dom_all (η W) (tgt f))) (Map.dom_all (g P) (src (Map.arr (η W) f))) (Map.dom_all (g P) (tgt (Map.arr (η W) f)))))) (by (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (Map.tgt_arr (η V) (Map.Link.iso l)) (Eq.trans (congrArg (fun x => (η V).5 x) (Map.Link.tgt_iso l)) (Eq.trans k (Eq.trans (Map.src_arr (g P) (Map.arr (η W) f)) (congrArg (fun x => (g P).5 x) (Eq.trans (Map.src_arr (η W) f) (congrArg (fun x => (η W).5 x) (And.left (Iff.mp on_iff hf))))))))) (Eq.symm (Eq.trans (Map.src_arr (g P) (Map.arr (η W) f)) (congrArg (fun x => (g P).5 x) (Eq.trans (Map.src_arr (η W) f) (congrArg (fun x => (η W).5 x) (And.left (Iff.mp on_iff hf)))))))))) (by (focus (rename_i auxH1 auxH0; exact Eq.trans (tgt_i P (Map.Link.src l)) (Eq.symm (Eq.trans (Map.src_arr (g P) (Map.arr (η W) f)) (congrArg (fun x => (g P).5 x) (Eq.trans (Map.src_arr (η W) f) (congrArg (fun x => (η W).5 x) (And.left (Iff.mp on_iff hf)))))))))) (align_post h hf e)

theorem aligned_of_epi (h : P.Aligned l) (hf : (Arr.On (f)  (l.src)  (m.src)))
    (epi : f.Epi)
    (e : V.η.arr (l.arr m f) = P.g.arr (W.η.arr f)) :
    P.Aligned m := by
  have u : (V.η.arr (P.c.arr f)).Epi := by (focus (rename_i auxH1 auxH0; exact Map.epi_arr (η V) (Map.epi_arr (c P) epi (Map.dom_all (c P) (src f)) (Map.dom_all (c P) (tgt f))) (Map.dom_all (η V) (src (Map.arr (c P) f))) (Map.dom_all (η V) (tgt (Map.arr (c P) f)))))
  apply u.cancel (by (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (Map.tgt_arr (η V) (Map.arr (c P) f)) (congrArg (fun x => (η V).5 x) (Eq.trans (Map.tgt_arr (c P) f) (congrArg (fun x => (c P).5 x) (And.right (Iff.mp on_iff hf)))))) (Eq.symm (Eq.trans (Map.src_arr (η V) (Map.Link.iso m)) (congrArg (fun x => (η V).5 x) (Map.Link.src_iso m))))))) (by (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (Map.tgt_arr (η V) (Map.arr (c P) f)) (congrArg (fun x => (η V).5 x) (Eq.trans (Map.tgt_arr (c P) f) (congrArg (fun x => (c P).5 x) (And.right (Iff.mp on_iff hf)))))) (Eq.symm (src_i P (Map.Link.src m))))))
  (focus (rewrite [← Map.arr_comp, ← Map.Link.arr_iso, Map.arr_comp, e, h.eqn,
    ← hf.src, ← hf.tgt, P.can.natural]; rotate_left; (focus (rename_i auxH1 auxH0; exact Eq.trans (Map.Link.tgt_iso l) (Eq.symm (Map.Link.src_arr l m f)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (src (Map.Link.iso l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (tgt (Map.Link.iso l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (tgt (Map.Link.arr l m f)))); (focus (rename_i auxH1 auxH0; exact And.left (Iff.mp on_iff hf))); (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (Map.tgt_arr (c P) f) (congrArg (fun x => (c P).5 x) (And.right (Iff.mp on_iff hf)))) (Eq.symm (Map.Link.src_iso m)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (src (Map.arr (c P) f)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (tgt (Map.arr (c P) f)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (tgt (Map.Link.iso m)))); with_reducible rfl))

theorem Aligned.tag (h : P.Aligned l) (r : ℝ) : P.Aligned (l.tag r) := by
  apply aligned_of_epi h (by (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨src_enter (Map.Link.src l) r, Eq.trans (tgt_enter (Map.Link.src l) r) (Eq.symm (Map.Link.src_tag l r))⟩))) (epi_enter l.src r)
  (focus (rewrite [Map.Link.arr_enter,Map.arr_enter,h.tgt,Map.arr_enter,Map.arr_enter]; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.dom_all (g P) (Map.ob (η W) (Map.Link.src l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η W) (Map.Link.src l))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Map.Link.tgt l))); with_reducible rfl))

theorem Aligned.sub (h : P.Aligned l) {U} (u : U ≤ l.src.full) :
    P.Aligned (l.sub U) := by
  apply aligned_of_mono h (by (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_incl (Map.Link.src l) U) (Eq.symm (Map.Link.src_sub l (Map.dom_sub (c P) (Map.Link.dom l) U))), tgt_incl (Map.Link.src l) U⟩))) (mono_incl l.src U)
  (focus (rewrite [Map.Link.arr_incl,Sheet.Map.arr_incl,h.tgt,h.cut u,Sheet.Map.arr_incl,Sheet.Map.arr_incl]; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.dom_all (g P) (Map.ob (η W) (Map.Link.src l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_sub (g P) (Map.dom_all (g P) (Map.ob (η W) (Map.Link.src l))) (Map.cut (η W) U))); (focus (rename_i auxH1 auxH0; exact Map.cut_le_full (η W) (Map.dom_all (η W) (Map.Link.src l)) u)); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η W) (Map.Link.src l))); (focus (rename_i auxH1 auxH0; exact Map.dom_sub (η W) (Map.dom_all (η W) (Map.Link.src l)) U)); exact u; (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Map.Link.tgt l))); (focus (rename_i auxH1 auxH0; exact Map.dom_sub (η V) (Map.dom_all (η V) (Map.Link.tgt l)) (Map.Link.cut l U))); (focus (rename_i auxH1 auxH0; exact Map.Link.cut_le_full l U)); (focus (rename_i auxH1 auxH0; exact Map.dom_sub (c P) (Map.Link.dom l) U)); with_reducible rfl))

theorem Aligned.quot (h : P.Aligned l) {U} (u : U ≤ l.src.full) :
    P.Aligned (l.quot U) := by
  apply aligned_of_epi h (by (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Ob.src_proj (Map.Link.src l) U, Eq.trans (Ob.tgt_proj (Map.Link.src l) U) (Eq.symm (Map.Link.src_quot l (Map.dom_quot (c P) (Map.Link.dom l) U)))⟩))) (Ob.epi_proj l.src U)
  (focus (rewrite [Map.Link.arr_proj,Sheet.Map.arr_proj,h.tgt,h.cut u,Sheet.Map.arr_proj,Sheet.Map.arr_proj]; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.dom_all (g P) (Map.ob (η W) (Map.Link.src l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_quot (g P) (Map.dom_all (g P) (Map.ob (η W) (Map.Link.src l))) (Map.cut (η W) U))); (focus (rename_i auxH1 auxH0; exact Map.cut_le_full (η W) (Map.dom_all (η W) (Map.Link.src l)) u)); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η W) (Map.Link.src l))); (focus (rename_i auxH1 auxH0; exact Map.dom_quot (η W) (Map.dom_all (η W) (Map.Link.src l)) U)); exact u; (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Map.Link.tgt l))); (focus (rename_i auxH1 auxH0; exact Map.dom_quot (η V) (Map.dom_all (η V) (Map.Link.tgt l)) (Map.Link.cut l U))); (focus (rename_i auxH1 auxH0; exact Map.Link.cut_le_full l U)); (focus (rename_i auxH1 auxH0; exact Map.dom_quot (c P) (Map.Link.dom l) U)); with_reducible rfl))

theorem Aligned.plus (h : P.Aligned l) (k : P.Aligned m) : P.Aligned ((HasPlus.plus (l)  (m))) := by
  have u := h.tgt
  have v := k.tgt
  have a := align_post h (l := (HasPlus.plus (l)  (m))) (f := l.src.fst m.src) (by (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_fst (Map.Link.src l) (Map.Link.src m)) (Eq.symm (Map.Link.src_plus l m)), tgt_fst (Map.Link.src l) (Map.Link.src m)⟩))) (by
    (focus (rewrite [Map.Link.arr_fst, Map.arr_fst,u,v,Map.arr_fst,Map.arr_fst]; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.dom_all (g P) (Map.ob (η W) (Map.Link.src l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (g P) (Map.ob (η W) (Map.Link.src m)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η W) (Map.Link.src l))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η W) (Map.Link.src m))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Map.Link.tgt l))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Map.Link.tgt m))); with_reducible rfl)))
  have b := align_post k (l := (HasPlus.plus (l)  (m))) (f := l.src.snd m.src) (by (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_snd (Map.Link.src l) (Map.Link.src m)) (Eq.symm (Map.Link.src_plus l m)), tgt_snd (Map.Link.src l) (Map.Link.src m)⟩))) (by
    (focus (rewrite [Map.Link.arr_snd, Map.arr_snd,u,v,Map.arr_snd,Map.arr_snd]; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.dom_all (g P) (Map.ob (η W) (Map.Link.src l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (g P) (Map.ob (η W) (Map.Link.src m)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η W) (Map.Link.src l))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η W) (Map.Link.src m))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Map.Link.tgt l))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Map.Link.tgt m))); with_reducible rfl)))
  (focus (rewrite [Map.arr_fst,Map.arr_fst] at a; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.dom_all (g P) (Map.ob (η W) (Map.Link.src l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (g P) (Map.ob (η W) (Map.Link.src m)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η W) (Map.Link.src l))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η W) (Map.Link.src m)))))
  (focus (rewrite [Map.arr_snd,Map.arr_snd] at b; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.dom_all (g P) (Map.ob (η W) (Map.Link.src l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (g P) (Map.ob (η W) (Map.Link.src m)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η W) (Map.Link.src l))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η W) (Map.Link.src m)))))
  exact tgt_plus_ext (by (focus (rename_i auxH1 auxH0; exact Eq.trans (Map.tgt_arr (η V) (Map.Link.iso (HasPlus.plus l m))) (Eq.trans (congrArg (fun x => (η V).5 x) (Eq.trans (Map.Link.tgt_iso (HasPlus.plus l m)) (Map.Link.tgt_plus l m))) (Eq.trans (Map.ob_plus (η V) (Map.dom_all (η V) (Map.Link.tgt l)) (Map.dom_all (η V) (Map.Link.tgt m))) (Eq.trans (congrArg (fun x => HasPlus.plus x (Map.ob (η V) (Map.Link.tgt m))) u) (congrArg (fun x => HasPlus.plus (Map.ob (g P) (Map.ob (η W) (Map.Link.src l))) x) v))))))) (by (focus (rename_i auxH1 auxH0; exact Eq.trans (tgt_i P (Map.Link.src (HasPlus.plus l m))) (Eq.trans (congrArg (fun x => (g P).5 x) (Eq.trans (congrArg (fun x => (η W).5 x) (Map.Link.src_plus l m)) (Map.ob_plus (η W) (Map.dom_all (η W) (Map.Link.src l)) (Map.dom_all (η W) (Map.Link.src m))))) (Map.ob_plus (g P) (Map.dom_all (g P) (Map.ob (η W) (Map.Link.src l))) (Map.dom_all (g P) (Map.ob (η W) (Map.Link.src m)))))))) a b

theorem Aligned.mul (h : P.Aligned l) (k : P.Aligned m) : P.Aligned (l * m) := by
  (focus (rewrite [Aligned,Map.Link.iso_mul,Map.arr_comp,Map.arr_mul,h.eqn,k.eqn,
    Map.Link.src_mul,P.can.split]; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (src (Map.Link.iso l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Arr.tgt (Map.Link.iso l)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (src (Map.Link.iso m)))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Arr.tgt (Map.Link.iso m)))); (focus (rename_i auxH1 auxH0; exact Eq.trans (Map.tgt_split (c P) (Map.Link.src l) (Map.Link.src m)) (Eq.symm (Eq.trans (src_mul (Map.Link.iso l) (Map.Link.iso m)) (Eq.trans (congrArg (fun x => x * src (Map.Link.iso m)) (Map.Link.src_iso l)) (congrArg (fun x => Map.ob (c P) (Map.Link.src l) * x) (Map.Link.src_iso m))))))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (src (Map.split (c P) (Map.Link.src l) (Map.Link.src m))))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Arr.tgt (Map.split (c P) (Map.Link.src l) (Map.Link.src m))))); (focus (rename_i auxH1 auxH0; exact Map.dom_all (η V) (Arr.tgt (Map.Link.iso l * Map.Link.iso m)))); with_reducible rfl))

theorem aligned_one (P : Adjustment W V) : P.Aligned 1 := by
  rw [Aligned,Map.Link.iso_one,Map.Link.src_one,P.can.unit]

theorem aligned_zero (P : Adjustment W V) : P.Aligned 0 := by
  have z {a : V.G.Arr} (t : a.tgt = 0) (x : V.G.El) : a x = 0 := by
    have h : a x ∈ (0 : V.G.Ob).full := by exact Cut.wt_mem (apply_mem a x) (Eq.mpr (congrArg (fun x => full x ≤ full 0) t) (le_refl (full 0)))
    simpa using h
  refine Arr.ext (by (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (Map.src_arr (η V) (Map.Link.iso 0)) (congrArg (fun x => (η V).5 x) (Eq.trans (Map.Link.src_iso 0) (congrArg (fun x => (c P).5 x) (Map.Link.src_zero (c P)))))) (Eq.symm (Eq.trans (src_i P (Map.Link.src 0)) (congrArg (fun x => (η V).5 ((c P).5 x)) (Map.Link.src_zero (c P)))))))) (by (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (Map.tgt_arr (η V) (Map.Link.iso 0)) (Eq.trans (congrArg (fun x => (η V).5 x) (Eq.trans (Map.Link.tgt_iso 0) (Map.Link.tgt_zero (c P)))) (Map.ob_zero (η V)))) (Eq.symm (Eq.trans (tgt_i P (Map.Link.src 0)) (Eq.trans (congrArg (fun x => (g P).5 x) (Eq.trans (congrArg (fun x => (η W).5 x) (Map.Link.src_zero (c P))) (Map.ob_zero (η W)))) (Map.ob_zero (g P)))))))) (fun x => ?_)
  exact (z (by (focus (rename_i auxH1 auxH0; exact Eq.trans (Map.tgt_arr (η V) (Map.Link.iso 0)) (Eq.trans (congrArg (fun x => (η V).5 x) (Eq.trans (Map.Link.tgt_iso 0) (Map.Link.tgt_zero (c P)))) (Map.ob_zero (η V)))))) x).trans (z (by (focus (rename_i auxH1 auxH0; exact Eq.trans (tgt_i P (Map.Link.src 0)) (Eq.trans (congrArg (fun x => (g P).5 x) (Eq.trans (congrArg (fun x => (η W).5 x) (Map.Link.src_zero (c P))) (Map.ob_zero (η W)))) (Map.ob_zero (g P)))))) x).symm

end Adjustment
end Conjectures.Bsd.SeedC03.Coh.SF
end
-- C03.Strict.Normal
section
namespace Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

namespace Adjustment
variable {W V : Coh} [W.Strict] [V.Strict]
variable {P : Adjustment W V}
variable {l m : P.c.Link}

open Strict

theorem Normal.mul_src (h : P.Normal l.src l) (k : P.Normal m.src m) :
    P.Normal (l.src * m.src) (l * m) := by
  apply normal (by (focus (rename_i auxH1 auxH0; exact Map.Link.src_mul l m))) (h.aligned.mul k.aligned)
  intro nb
  have nb' : ¬ V.Bundle (l.tgt * m.tgt) := by
    rw [← Map.Link.tgt_mul,← P.link_bundle,Map.Link.src_mul]
    exact nb
  obtain ⟨n,s,a,e⟩ := h.matches_roof
  obtain ⟨n',s',a',e'⟩ := k.matches_roof
  rw [Strict.roof_mul nb]
  refine ⟨n * n',by (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (Map.Link.src_mul n n') (Eq.trans (congrArg (fun x => x * Map.Link.src n') s) (congrArg (fun x => Arr.src (Strict.roof (Map.Link.src l)) * x) s'))) (Eq.symm (src_mul (Strict.roof (Map.Link.src l)) (Strict.roof (Map.Link.src m)))))),a.mul a',?_⟩
  (focus (rewrite [Map.Link.arr_mul,e,e', Map.Link.tgt_mul,Strict.roof_mul nb']; rotate_left; (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.symm s, Strict.roof_tgt (Map.Link.src l)⟩)); (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.symm s', Strict.roof_tgt (Map.Link.src m)⟩)); with_reducible rfl))

theorem Normal.plus_src (h : P.Normal l.src l) (k : P.Normal m.src m) :
    P.Normal ((HasPlus.plus (l.src)  (m.src))) ((HasPlus.plus (l)  (m))) := by
  apply normal (by (focus (rename_i auxH1 auxH0; exact Eq.refl (Map.Link.src (HasPlus.plus l m))))) (h.aligned.plus k.aligned)
  intro _
  obtain ⟨n,s,a,e⟩ := h.matches_roof
  obtain ⟨n',s',a',e'⟩ := k.matches_roof
  rw [Strict.roof_plus]
  refine ⟨(HasPlus.plus (n)  (n')),by (focus (rename_i auxH2 auxH1 _; exact Eq.trans (Eq.trans (Map.Link.src_plus n n') (Eq.trans (congrArg (fun x => HasPlus.plus x (Map.Link.src n')) s) (congrArg (fun x => HasPlus.plus (Arr.src (Strict.roof (Map.Link.src l))) x) s'))) (Eq.symm (src_plus (Strict.roof (Map.Link.src l)) (Strict.roof (Map.Link.src m)))))),a.plus a',?_⟩
  (focus (rewrite [Map.Link.arr_plus,e,e', Map.Link.tgt_plus,Strict.roof_plus]; rotate_left; (focus (rename_i auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.symm s, Strict.roof_tgt (Map.Link.src l)⟩)); (focus (rename_i auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.symm s', Strict.roof_tgt (Map.Link.src m)⟩)); with_reducible rfl))

theorem Normal.tag_src (h : P.Normal l.src l) (r : ℝ) :
    P.Normal (l.src.tag r) (l.tag r) := by
  apply normal (by (focus (rename_i auxH1 auxH0; exact Map.Link.src_tag l r))) (h.aligned.tag r)
  intro _
  obtain ⟨n,s,a,e⟩ := h.matches_roof
  have t : n.tgt = (Strict.roof l.tgt).src := by simpa using congrArg Arr.src e
  have u := (Strict.roof_tag l.src r).1
  have v := (Strict.roof_tag l.tgt r).1
  refine ⟨n.tag r,by (focus (rename_i auxH2 auxH1 _; exact Eq.trans (Eq.trans (Map.Link.src_tag n r) (congrArg (fun x => Ob.tag x r) s)) (Eq.symm u))),a.tag r,?_⟩
  rw [Map.Link.tgt_tag]
  have g := congrArg (n.arr (l.tag r)) (Strict.roof_tag l.src r).2
  (focus (rewrite [Map.Link.arr_comp _ (n.tag r),Map.Link.arr_enter_of,
    Map.Link.arr_comp _ l,e,Map.Link.arr_enter,
    ← (Strict.roof_tag l.tgt r).2,t] at g; rotate_left; (focus (rename_i auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.symm s, Strict.roof_tgt (Map.Link.src l)⟩)); (focus (rename_i auxH2 auxH1 _; exact Iff.mpr on_iff ⟨src_enter (Map.Link.src l) r, Eq.trans (tgt_enter (Map.Link.src l) r) (Eq.symm (Map.Link.src_tag l r))⟩)); (focus (rename_i auxH2 auxH1 _; exact Eq.symm s)); (focus (rename_i auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.trans (src_enter (Arr.src (Strict.roof (Map.Link.src l))) r) (Eq.symm s), Eq.trans (tgt_enter (Arr.src (Strict.roof (Map.Link.src l))) r) (Eq.symm (Eq.trans (Map.Link.src_tag n r) (congrArg (fun x => Ob.tag x r) s)))⟩)); (focus (rename_i auxH2 auxH1 _; exact Iff.mpr on_iff ⟨Eq.trans u (Eq.symm (Eq.trans (Map.Link.src_tag n r) (congrArg (fun x => Ob.tag x r) s))), Eq.trans (Strict.roof_tgt (Ob.tag (Map.Link.src l) r)) (Eq.symm (Map.Link.src_tag l r))⟩))))
  exact (epi_enter ..).cancel (by (focus (rename_i auxH2 auxH1 _; exact Eq.trans (tgt_enter (Arr.src (Strict.roof (Map.Link.tgt l))) r) (Eq.symm (Eq.trans (Map.Link.src_arr (Map.Link.tag n r) (Map.Link.tag l r) (Strict.roof (Ob.tag (Map.Link.src l) r))) (Eq.trans (Map.Link.tgt_tag n r) (congrArg (fun x => Ob.tag x r) t))))))) (by (focus (rename_i auxH2 auxH1 _; exact Eq.trans (tgt_enter (Arr.src (Strict.roof (Map.Link.tgt l))) r) (Eq.symm v)))) g

theorem Normal.quot_src (h : P.Normal l.src l) {U} (u : U ≤ l.src.full) :
    P.Normal (l.src.quot U) (l.quot U) := by
  apply normal (by (focus (rename_i auxH1 auxH0; exact Map.Link.src_quot l (Map.dom_quot (c P) (Map.Link.dom l) U)))) (h.aligned.quot u)
  intro nb
  have nb' : ¬ V.Bundle (l.tgt.quot (l.cut U)) := by
    (focus (rewrite [← Map.Link.tgt_quot,← P.link_bundle,Map.Link.src_quot]; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.dom_quot (c P) (Map.Link.dom l) U)); (focus (rename_i auxH1 auxH0; exact Map.dom_quot (c P) (Map.Link.dom l) U))))
    exact nb
  obtain ⟨n,s,a,e⟩ := h.matches_roof
  rw [Strict.roof_quot u nb]
  refine ⟨n,by (focus (rename_i auxH1 auxH0; exact Eq.trans s (Eq.symm (src_comp (Ob.proj (Map.Link.src l) U) (Strict.roof (Map.Link.src l)))))),a,?_⟩
  (focus (rewrite [Map.Link.arr_comp _ l,e,Map.Link.arr_proj,Map.Link.tgt_quot,Strict.roof_quot _ nb']; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.Link.cut_le_full l U)); (focus (rename_i auxH1 auxH0; exact Map.dom_quot (c P) (Map.Link.dom l) U)); (focus (rename_i auxH1 auxH0; exact Map.dom_quot (c P) (Map.Link.dom l) U)); (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.symm s, Strict.roof_tgt (Map.Link.src l)⟩)); (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Ob.src_proj (Map.Link.src l) U, Eq.trans (Ob.tgt_proj (Map.Link.src l) U) (Eq.symm (Map.Link.src_quot l (Map.dom_quot (c P) (Map.Link.dom l) U)))⟩)); with_reducible rfl))

theorem Normal.sub_src (h : P.Normal l.src l) {U} (u : U ≤ l.src.full) :
    P.Normal (l.src.sub U) (l.sub U) := by
  apply normal (by (focus (rename_i auxH1 auxH0; exact Map.Link.src_sub l (Map.dom_sub (c P) (Map.Link.dom l) U)))) (h.aligned.sub u)
  intro nb
  have nb' : ¬ V.Bundle (l.tgt.sub (l.cut U)) := by
    (focus (rewrite [← Map.Link.tgt_sub,← P.link_bundle,Map.Link.src_sub]; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.dom_sub (c P) (Map.Link.dom l) U)); (focus (rename_i auxH1 auxH0; exact Map.dom_sub (c P) (Map.Link.dom l) U))))
    exact nb
  obtain ⟨n,s,a,e⟩ := h.matches_roof
  have t : n.tgt = (Strict.roof l.tgt).src := by simpa using congrArg Arr.src e
  have z := congrArg Arr.src (Strict.roof_sub u nb)
  rw [src_comp,src_comp,Ob.src_incl] at z
  refine ⟨n.sub ((Strict.roof l.src).comap U),by (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (Map.Link.src_sub n (Map.dom_sub (c P) (Map.Link.dom n) (comap (Strict.roof (Map.Link.src l)) U))) (congrArg (fun x => sub x (comap (Strict.roof (Map.Link.src l)) U)) s)) (Eq.symm z))),a.sub (by (focus (rename_i auxH1 auxH0; exact le_trans (comap_le_full (Strict.roof (Map.Link.src l)) U) (Eq.mpr (congrArg (fun x => full (Arr.src (Strict.roof (Map.Link.src l))) ≤ full x) s) (le_refl (full (Arr.src (Strict.roof (Map.Link.src l))))))))),?_⟩
  (focus (rewrite [Map.Link.tgt_sub]; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.dom_sub (c P) (Map.Link.dom l) U))))
  have g := congrArg ((n.sub ((Strict.roof l.src).comap U)).arr l) (Strict.roof_sub u nb)
  (focus (rewrite [Map.Link.arr_comp _ (l.sub U),Map.Link.arr_incl,
    Map.Link.arr_comp _ n,Map.Link.arr_incl_of,Map.Link.cut_comap _ l,e,t,
    ← Strict.roof_sub _ nb'] at g; rotate_left; (focus (rename_i auxH1 auxH0; exact Map.Link.cut_le_full l U)); (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.symm s, Strict.roof_tgt (Map.Link.src l)⟩)); (focus (rename_i auxH1 auxH0; exact Eq.symm s)); (focus (rename_i auxH1 auxH0; exact Map.dom_sub (c P) (Map.dom_all (c P) (Arr.src (Strict.roof (Map.Link.src l)))) (comap (Strict.roof (Map.Link.src l)) U))); (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_incl (Arr.src (Strict.roof (Map.Link.src l))) (comap (Strict.roof (Map.Link.src l)) U)) (Eq.symm (Eq.trans (Map.Link.src_sub n (Map.dom_sub (c P) (Map.Link.dom n) (comap (Strict.roof (Map.Link.src l)) U))) (congrArg (fun x => sub x (comap (Strict.roof (Map.Link.src l)) U)) s))), Eq.trans (tgt_incl (Arr.src (Strict.roof (Map.Link.src l))) (comap (Strict.roof (Map.Link.src l)) U)) (Eq.symm s)⟩)); (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.symm s, Strict.roof_tgt (Map.Link.src l)⟩)); (focus (rename_i auxH1 auxH0; exact Map.dom_sub (c P) (Map.Link.dom l) U)); (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans z (Eq.symm (Eq.trans (Map.Link.src_sub n (Map.dom_sub (c P) (Map.Link.dom n) (comap (Strict.roof (Map.Link.src l)) U))) (congrArg (fun x => sub x (comap (Strict.roof (Map.Link.src l)) U)) s))), Eq.trans (Strict.roof_tgt (sub (Map.Link.src l) U)) (Eq.symm (Map.Link.src_sub l (Map.dom_sub (c P) (Map.Link.dom l) U)))⟩)); (focus (rename_i auxH1 auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_incl (Map.Link.src l) U) (Eq.symm (Map.Link.src_sub l (Map.dom_sub (c P) (Map.Link.dom l) U))), tgt_incl (Map.Link.src l) U⟩))))
  exact (mono_incl ..).cancel (by (focus (rename_i auxH1 auxH0; exact Eq.trans (Eq.trans (Map.Link.tgt_arr (Map.Link.sub n (comap (Strict.roof (Map.Link.src l)) U)) (Map.Link.sub l U) (Strict.roof (sub (Map.Link.src l) U))) (Map.Link.tgt_sub l (Map.dom_sub (c P) (Map.Link.dom l) U))) (Eq.symm (src_incl (Map.Link.tgt l) (Map.Link.cut l U)))))) (by (focus (rename_i auxH1 auxH0; exact Eq.trans (Strict.roof_tgt (sub (Map.Link.tgt l) (Map.Link.cut l U))) (Eq.symm (src_incl (Map.Link.tgt l) (Map.Link.cut l U)))))) g

variable (P) (A B : W.C.Ob)

theorem normal_src : P.Normal (P.link A).src (P.link A) := by
  rw [src_link]
  exact P.normal_link A

theorem link_zero : P.link 0 = 0 :=
  P.eq_link_bundle (by (focus (rename_i auxH1 auxH0; exact Eq.refl (Map.Link.src 0)))) P.aligned_zero W.bundle_zero

theorem link_one : P.link 1 = 1 :=
  P.eq_link_bundle (by (focus (rename_i auxH1 auxH0; exact Map.Link.src_one (c P)))) P.aligned_one W.bundle_one

theorem link_mul : P.link (A * B) = P.link A * P.link B := by
  apply (P.normal_link _).unique
  simpa only [src_link] using (P.normal_src A).mul_src (P.normal_src B)

theorem link_plus : P.link ((HasPlus.plus (A)  (B))) = (HasPlus.plus (P.link A)  (P.link B)) := by
  apply (P.normal_link _).unique
  simpa only [src_link] using (P.normal_src A).plus_src (P.normal_src B)

theorem link_tag (r) : P.link (A.tag r) = (P.link A).tag r := by
  apply (P.normal_link _).unique
  simpa only [src_link] using (P.normal_src A).tag_src r

theorem link_sub {U} (u : U ≤ A.full) : P.link (A.sub U) = (P.link A).sub U := by
  apply (P.normal_link _).unique
  simpa only [src_link] using (P.normal_src A).sub_src (U := U) (by (focus (rename_i auxH1 auxH0; exact le_trans u (Eq.mpr (congrArg (fun x => full A ≤ full x) (src_link P A)) (le_refl (full A))))))

theorem link_quot {U} (u : U ≤ A.full) : P.link (A.quot U) = (P.link A).quot U := by
  apply (P.normal_link _).unique
  simpa only [src_link] using (P.normal_src A).quot_src (U := U) (by (focus (rename_i auxH1 auxH0; exact le_trans u (Eq.mpr (congrArg (fun x => full A ≤ full x) (src_link P A)) (le_refl (full A))))))

end Adjustment
end Conjectures.Bsd.SeedC03.Coh.SF
end
