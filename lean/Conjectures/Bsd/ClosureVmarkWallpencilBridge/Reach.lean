import Mathlib
import Conjectures.Bsd.ClosureVmarkWallpencilBridge.Koszul
import Conjectures.Bsd.ClosureVmarkWallpencilBridge.Propagation

/- Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
   BSD/RADCOM/Pencil/Proof/Reach, Apache-2.0. -/
noncomputable section
open Conjectures.Bsd
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.SeedC03 (Sheet)
open Conjectures.Bsd.TowerUnified

namespace Conjectures.Bsd.TowerUnified.Pen.Proof

open HMat Conjectures.Bsd.SeedC03.Sheet

variable {T : Tower} {C : Sheet} {X : C.Ob} {F : Pen T C}
  {D : Set (HMat ℕ)} {u d : HMat ℕ} {s t : T.A}

theorem col_cancel (h : F.LexAt u d s t) {a b : C.Arr}
    (ha : Arr.On a X (F.obj u)) (hb : Arr.On b X (F.obj u))
    (hs : (F.map u (u+d) s).comp a = (F.map u (u+d) s).comp b)
    (ht : (F.map u (u+d) t).comp a = (F.map u (u+d) t).comp b) :
    a = b := by
  refine ha.ext hb ?_
  intro x _
  exact h.inj (ha.apply_mem x) (hb.apply_mem x) (Arr.congr_apply hs x) (Arr.congr_apply ht x)

theorem pair_ker {a b : C.Arr}
    (ha : Arr.On a X (F.obj (u+d))) (hb : Arr.On b X (F.obj (u+d))) :
    (a.pair b).im ≤ (F.row u d s t).ker ↔
    (F.map (u+d) (u+d+d) t).comp a = (F.map (u+d) (u+d+d) s).comp b := by
  constructor
  · intro h
    refine Arr.ext (ha.src.trans hb.src.symm) (by simp [Arr.tgt_comp]) (fun x => ?_)
    have hx := (Arr.mem_ker.mp (h ((a.pair b).apply_mem_im x))).2
    rwa [Arr.pair_apply (ha.src.trans hb.src.symm), ha.tgt, hb.tgt, row_zip_eq_zero] at hx
  · intro h z hz
    obtain ⟨x,-,rfl⟩ := Arr.mem_im.mp hz
    refine Arr.mem_ker.mpr ⟨by rw [src_row, Arr.pair_apply (ha.src.trans hb.src.symm), ha.tgt, hb.tgt]; exact Ob.zip_mem _ _, ?_⟩
    rw [Arr.pair_apply (ha.src.trans hb.src.symm), ha.tgt, hb.tgt, row_zip_eq_zero]
    exact Arr.congr_apply h x

theorem col_lift (h : F.LexAt u d s t) {a b : C.Arr}
    (ha : Arr.On a X (F.obj (u+d))) (hb : Arr.On b X (F.obj (u+d)))
    (he : (F.map (u+d) (u+d+d) t).comp a = (F.map (u+d) (u+d+d) s).comp b) :
    ∃ g, (Arr.On g X (F.obj u)) ∧
      (F.map u (u+d) s).comp g = a ∧ (F.map u (u+d) t).comp g = b := by
  have hker := (pair_ker ha hb).mpr he
  rw [← h.exact.eq] at hker
  obtain ⟨g,hg,e⟩ := (Arr.exists_comp_eq_iff h.mono (by rw [tgt_col, Arr.tgt_pair, ha.tgt, hb.tgt])).mpr hker
  refine ⟨g,⟨hg.src.trans ha.src,hg.tgt.trans (src_col ..)⟩,?_,?_⟩
  · rw [← F.fst_col u d s t, Arr.comp_assoc, e]
    simpa only [ha.tgt,hb.tgt] using Arr.fst_comp_pair a b
  · rw [← F.snd_col u d s t, Arr.comp_assoc, e]
    simpa only [ha.tgt,hb.tgt] using Arr.snd_comp_pair a b (ha.src.trans hb.src.symm)

section
variable [C.Reg]

theorem test_mono {X : C.Ob} {f : C.Arr} (hf : f.src = X)
    (test : ∀ Z a b, (Arr.On a Z X) → (Arr.On b Z X) → f.comp a = f.comp b → a = b) :
    f.Mono := by
  subst X
  have hi := f.src.incl_on f.ker
  have im := Ob.im_incl f.ker_le_full
  exact im.symm.trans ((Arr.eq_zero_iff_im hi).mp (test _ _ _ hi ⟨rfl,rfl⟩ (by
    rw [Arr.comp_zero]
    exact (Arr.comp_eq_zero_iff hi.tgt).mpr im.le)))

theorem test_lex (hf : F.Act) (hu : u ∈ F.dom) (hv : u+d ∈ F.dom)
    (hw : u+d+d ∈ F.dom) (p : T.Pencil d s t)
    (cancel : ∀ X a b, (Arr.On a X (F.obj u)) → (Arr.On b X (F.obj u)) →
      (F.map u (u+d) s).comp a = (F.map u (u+d) s).comp b →
      (F.map u (u+d) t).comp a = (F.map u (u+d) t).comp b → a = b)
    (lift : ∀ X a b, (Arr.On a X (F.obj (u+d))) → (Arr.On b X (F.obj (u+d))) →
      (F.map (u+d) (u+d+d) t).comp a = (F.map (u+d) (u+d+d) s).comp b →
      ∃ g, (F.map u (u+d) s).comp g = a ∧ (F.map u (u+d) t).comp g = b) :
    F.LexAt u d s t := by
  refine ⟨test_mono (F.src_col ..) ?_, by rw [tgt_col,src_row], le_antisymm ?_ ?_⟩
  · intro X a b ha hb he
    refine cancel X a b ha hb ?_ ?_
    · rw [← F.fst_col u d s t, Arr.comp_assoc, he, ← Arr.comp_assoc]
    · rw [← F.snd_col u d s t, Arr.comp_assoc, he, ← Arr.comp_assoc]
  · exact (pair_ker (F.map_on ..) (F.map_on ..)).mpr
      (hf.map_square hu hv hv hw (p.left_at u) (p.right_at u) (by simp))
  · have hi := (F.row u d s t).src.incl_on (F.row u d s t).ker
    have im := Ob.im_incl (F.row u d s t).ker_le_full
    suffices fac : ∀ X e, (Arr.On e X ((F.obj (u+d)).plus (F.obj (u+d)))) →
        e.im ≤ (F.row u d s t).ker → e.im ≤ (F.col u d s t).im by
      exact im.ge.trans (fac _ _ ⟨hi.src, hi.tgt.trans (src_row ..)⟩ im.le)
    intro X e he hi
    let a := ((F.obj (u+d)).fst (F.obj (u+d))).comp e
    let b := ((F.obj (u+d)).snd (F.obj (u+d))).comp e
    have ha : Arr.On a X (F.obj (u+d)) := ⟨he.src, rfl⟩
    have hb : Arr.On b X (F.obj (u+d)) := ⟨he.src, rfl⟩
    have hab : a.pair b = e := by
      apply Arr.extA (a.pair b) e rfl (by rw [Arr.tgt_pair, ha.tgt, hb.tgt, he.tgt])
      intro x
      rw [Arr.pair_apply (ha.src.trans hb.src.symm), ha.tgt, hb.tgt]
      exact Ob.unzip (e x) (he.apply_mem x)
    obtain ⟨g,hg,hg'⟩ := lift X a b ha hb ((pair_ker ha hb).mp (by rwa [hab]))
    have heq : (F.col u d s t).comp g = e := by
      rw [← hab]
      have hsrc := congrArg Arr.src hg
      apply Arr.extA ((F.col u d s t).comp g) (a.pair b) hsrc (by rw [Arr.tgt_comp,tgt_col,Arr.tgt_pair,ha.tgt,hb.tgt])
      intro x
      rw [Arr.comp_apply, col_apply, Arr.pair_apply (ha.src.trans hb.src.symm), ha.tgt, hb.tgt,
        ← Arr.comp_apply, ← Arr.comp_apply, hg, hg']
    rw [← heq]
    exact Arr.im_comp_le_im ..

end

structure Uniform (F : Pen T C) (d : HMat ℕ) (s t : T.A) : Prop
    extends T.Pencil d s t where
  step {u : HMat ℕ} : u ∈ F.dom → u+d ∈ F.dom
  lex {u : HMat ℕ} : u ∈ F.dom → F.LexAt u d s t

structure Reach (F : Pen T C) (D : Set (HMat ℕ)) : Prop extends F.Act where
  sub : D ⊆ F.dom
  descend {P : HMat ℕ → Prop}
    (base : ∀ v ∈ D, P v)
    (step : ∀ v ∈ F.dom, ∀ d s t, Uniform F d s t → P (v+d) → P v) :
    ∀ v ∈ F.dom, P v

def tail (F : Pen T C) (a : HMat ℕ) : Set (HMat ℕ) :=
  {v | v ∈ F.dom ∧ a ≤ v}

theorem reach_tail (hf : F.RawLex) (a : HMat ℕ) (ha : a.On F.supp) :
    Reach F (tail F a) where
  toAct := hf.toAct
  sub _ h := h.1
  descend {P} base step v hv := by
    apply axis_descent (P := fun u => u ∈ F.dom → P u) ha
      (fun u h hu => base u ⟨hu,h⟩) ?_ v (hf.width hv).on hv
    intro i hi
    obtain ⟨q,s,t,hq,p,h⟩ := hf.exists_lex hi
    have e : Uniform F _ s t := ⟨p, fun hu => by simpa only [Rat.cast_smul_eq_qsmul] using hf.step hu hi (q := q) hq.le, h _⟩
    exact ⟨q,hq,fun u ih hu => step u hu _ _ _ e (ih (e.step hu))⟩

theorem Reach.detect [T.Laws] (h : Reach F D) (hu : u ∈ F.dom) {a b : C.Arr}
    (ha : Arr.On a X (F.obj u)) (hb : Arr.On b X (F.obj u))
    (test : ∀ v ∈ D, ∀ s ∈ T.H (v-u), (F.map u v s).comp a = (F.map u v s).comp b) :
    a = b := by
  let P := fun u => ∀ a b, (Arr.On a X (F.obj u)) → (Arr.On b X (F.obj u)) →
    (∀ v ∈ D, ∀ s ∈ T.H (v-u), (F.map u v s).comp a = (F.map u v s).comp b) → a = b
  refine h.descend (P := P) ?_ ?_ u hu a b ha hb test
  · intro u hu a b ha hb test
    have e := test u hu 1 (T.one_at u)
    rwa [h.map_one (h.sub hu), Arr.id_comp ha.tgt, Arr.id_comp hb.tgt] at e
  · intro u hu d s t p ih a b ha hb test
    have sq (r) (hr : r ∈ T.H (u+d-u)) :
        (F.map u (u+d) r).comp a = (F.map u (u+d) r).comp b := by
      refine ih _ _ ((F.map_on ..).comp ha) ((F.map_on ..).comp hb) ?_
      intro v hv g hg
      rw [← Arr.comp_assoc, ← Arr.comp_assoc, h.map_comp hu (p.step hu) (h.sub hv) hr hg]
      exact test v hv _ (T.comp_mem hg hr)
    exact col_cancel (p.lex hu) ha hb (sq s (p.left_at u)) (sq t (p.right_at u))

theorem descend_all [T.Laws] (hf : F.RawLex) (P : HMat ℕ → Prop)
    (empty : F.dom = ∅ → ∀ u, P u)
    (base : ∀ u ∈ F.dom, P u)
    (step : ∀ u d : HMat ℕ, ∀ s t, u.Width F.supp → d.On F.supp → d.Step →
      T.Pencil d s t → P (u+d) → P u)
    (v : HMat ℕ) (hv : v.Width F.supp) : P v := by
  rcases Set.eq_empty_or_nonempty F.dom with he | he
  · exact empty he v
  obtain ⟨w,hw,hw',h⟩ := hf.cofinal he v hv
  refine (domain_all F.supp).walk_down hv hw' h (base w hw) ?_
  intro u hu d hon hs
  obtain ⟨s,t,p⟩ := T.exists_pencil hs
  exact step u d s t hu hon hs p

end Conjectures.Bsd.TowerUnified.Pen.Proof
