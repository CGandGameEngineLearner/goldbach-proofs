import Mathlib
import Conjectures.Bsd.ClosureVmarkPenRawexExtension.Reach

/- Adapted from OpenAI math, BSD/RADCOM/Pencil, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Cone descent across uniform pencils for the verified tower and sheet definitions. -/
noncomputable section

open Conjectures.Bsd.SeedEcTower hiding KB
open Conjectures.Bsd.SeedC03 (Sheet KB)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.TowerUnified
open Conjectures.Bsd.RadcomMegaC07C08.PenExt

namespace Conjectures.Bsd.TowerUnified.Pen.Proof

open HMat

abbrev Legs (T : Tower) (C : Sheet) := HMat ℕ → T.A → C.Arr

variable {T : Tower} {C : Sheet} {F : Pen T C}
  {D E : Set (HMat ℕ)} {X Y : C.Ob} {u v w : HMat ℕ} {s t f g : T.A}
  {x y z : Legs T C}

/-- Cone based at object X and width u. Legs to the pencil module
values indexed by sections. -/
structure Cone (F : Pen T C) (D : Set (HMat ℕ)) (X : C.Ob) (u : HMat ℕ)
    (x : Legs T C) : Prop where
  on {v : HMat ℕ} {f : T.A} : v ∈ D → f ∈ T.H (v-u) → Arr.On (x v f) X (F.obj v)
  add {v : HMat ℕ} {f g : T.A} : v ∈ D → f ∈ T.H (v-u) → g ∈ T.H (v-u) →
    x v (f+g) = x v f + x v g
  comp {v w : HMat ℕ} {f g : T.A} : v ∈ D → w ∈ D → f ∈ T.H (v-u) → g ∈ T.H (w-v) →
    (F.map v w g).comp (x v f) = x w (g*f)

structure EqCone (D : Set (HMat ℕ)) (u : HMat ℕ) (x y : Legs T C) : Prop where
  eq {v : HMat ℕ} {f : T.A} : v ∈ D → f ∈ T.H (v-u) → x v f = y v f

theorem Cone.mono (h : Cone F D X u x) (hE : E ⊆ D) : Cone F E X u x where
  on hv := h.on (hE hv)
  add hv := h.add (hE hv)
  comp hv hw := h.comp (hE hv) (hE hw)

theorem EqCone.mono (h : EqCone D u x y) (hE : E ⊆ D) :
    EqCone E u x y := ⟨fun hv => h.eq (hE hv)⟩

theorem EqCone.refl : EqCone D u x x := ⟨fun _ _ => rfl⟩
theorem EqCone.symm (h : EqCone D u x y) : EqCone D u y x :=
  ⟨fun hv hf => (h.eq hv hf).symm⟩
theorem EqCone.trans (h : EqCone D u x y) (i : EqCone D u y z) : EqCone D u x z :=
  ⟨fun hv hf => (h.eq hv hf).trans (i.eq hv hf)⟩

def pre (x : Legs T C) (a : C.Arr) : Legs T C := fun v f => (x v f).comp a
def move (x : Legs T C) (s : T.A) : Legs T C := fun v f => x v (f*s)

theorem pre_pre (x : Legs T C) (a b : C.Arr) :
    pre (pre x a) b = pre x (a.comp b) := by
  funext v f; exact Arr.comp_assoc ..

theorem move_move (x : Legs T C) (s t : T.A) :
    move (move x s) t = move x (t*s) := by
  funext v f; simp [move, mul_assoc]

theorem move_comm (x : Legs T C) (s t : T.A) :
    move (move x s) t = move (move x t) s := by
  rw [move_move, move_move, mul_comm]

theorem move_one (x : Legs T C) : move x 1 = x := by
  funext v f; simp [move]

theorem move_pre (x : Legs T C) (a : C.Arr) (s : T.A) :
    move (pre x a) s = pre (move x s) a := rfl

theorem cone_map (hf : F.Act) (hu : u ∈ F.dom) :
    Cone F F.dom (F.obj u) u (F.map u) where
  on _ _ := F.map_on ..
  add := hf.map_add hu
  comp := hf.map_comp hu

theorem Cone.pre (h : Cone F D X u x) {a : C.Arr} (ha : Arr.On a Y X) :
    Cone F D Y u (pre x a) where
  on hv hf := ⟨ha.src,(h.on hv hf).tgt⟩
  add hv hf hg := by
    unfold Proof.pre
    rw [h.add hv hf hg, Arr.add_comp ((h.on hv hf).par (h.on hv hg))]
  comp hv hw hf hg := by
    unfold Proof.pre
    rw [← Arr.comp_assoc, h.comp hv hw hf hg]

theorem Cone.pre_id (h : Cone F D X u x) : EqCone D u (Proof.pre x X.id) x :=
  ⟨fun hv hf => Arr.comp_id (h.on hv hf).src⟩

theorem EqCone.pre (h : EqCone D u x y) (a : C.Arr) :
    EqCone D u (pre x a) (pre y a) :=
  ⟨fun hv hf => congrArg (Arr.comp · a) (h.eq hv hf)⟩

variable [T.Laws]

theorem Cone.move (h : Cone F D X u x) (hs : s ∈ T.H (v-u)) :
    Cone F D X v (move x s) where
  on hw hf := h.on hw (T.comp_mem hf hs)
  add hw hf hg := by
    unfold Proof.move
    rw [add_mul]
    exact h.add hw (T.comp_mem hf hs) (T.comp_mem hg hs)
  comp hw hw' hf hg := by
    unfold Proof.move
    rw [h.comp hw hw' (T.comp_mem hf hs) hg, mul_assoc]

theorem EqCone.move (h : EqCone D u x y) (hs : s ∈ T.H (v-u)) :
    EqCone D v (move x s) (move y s) :=
  ⟨fun hv hf => h.eq hv (T.comp_mem hf hs)⟩

theorem Cone.one (h : Cone F D X u x) (hu : u ∈ D) (hv : v ∈ D) (hf : f ∈ T.H (v-u)) :
    (F.map u v f).comp (x u 1) = x v f := by
  rw [h.comp hu hv (T.one_at u) hf, mul_one]

/-! Descent -/

theorem Reach.eq (h : Reach F D) (hx : Cone F F.dom X u x) (hy : Cone F F.dom X u y)
    (he : EqCone D u x y) : EqCone F.dom u x y where
  eq hv hf := by
    refine h.detect hv (hx.on hv hf) (hy.on hv hf) ?_
    intro w hw g hg
    rw [hx.comp hv (h.sub hw) hf hg, hy.comp hv (h.sub hw) hf hg]
    exact he.eq hw (T.comp_mem hg hf)

/-- A leg compatible with projection to D, as needed for extending x. -/
structure Projects (F : Pen T C) (D : Set (HMat ℕ)) (X : C.Ob) (x : Legs T C)
    (v : HMat ℕ) (f : T.A) (a : C.Arr) : Prop where
  on : Arr.On a X (F.obj v)
  comp {w : HMat ℕ} {g : T.A} : w ∈ D → g ∈ T.H (w-v) → (F.map v w g).comp a = x w (g*f)

variable {a b : C.Arr}

omit [T.Laws] in
theorem Cone.projects (hx : Cone F D X u x) (hv : v ∈ D) (hf : f ∈ T.H (v-u)) :
    Projects F D X x v f (x v f) :=
  ⟨hx.on hv hf, fun hw => hx.comp hv hw hf⟩

theorem Projects.unique (ha : Projects F D X x v f a) (hb : Projects F D X x v f b)
    (h : Reach F D) (hv : v ∈ F.dom) : a = b :=
  h.detect hv ha.on hb.on (fun _ hw _ hg => (ha.comp hw hg).trans (hb.comp hw hg).symm)

theorem Projects.map (ha : Projects F D X x v f a)
    (h : Reach F D) (hv : v ∈ F.dom) (hw : w ∈ F.dom) (hg : g ∈ T.H (w-v)) :
    Projects F D X x w (g*f) ((F.map v w g).comp a) where
  on := ⟨ha.on.src,F.tgt_map ..⟩
  comp hw' hg' := by
    rw [← Arr.comp_assoc, h.map_comp hv hw (h.sub hw') hg hg',
      ha.comp hw' (T.comp_mem hg' hg), mul_assoc]

theorem Projects.add (ha : Projects F D X x v f a) (hb : Projects F D X x v g b)
    (hx : Cone F D X u x) (hf : f ∈ T.H (v-u)) (hg : g ∈ T.H (v-u)) :
    Projects F D X x v (f+g) (a+b) where
  on := ⟨ha.on.src,ha.on.tgt⟩
  comp hw hr := by
    rw [Arr.comp_add _ (ha.on.par hb.on), ha.comp hw hr, hb.comp hw hr, mul_add,
      hx.add hw (T.comp_mem hr hf) (T.comp_mem hr hg)]

/-- Descend one projecting leg through a pencil. -/
theorem Reach.step (h : Reach F D) (hx : Cone F D X u x)
    {d : HMat ℕ} (p : Uniform F d s t)
    (hv : v ∈ F.dom) (hf : f ∈ T.H (v-u))
    (ha : Projects F D X x (v+d) (s*f) a)
    (hb : Projects F D X x (v+d) (t*f) b) :
    ∃ c, Projects F D X x v f c := by
  have hv₁ := p.step hv
  have hv₂ := p.step hv₁
  have pa := ha.map h hv₁ hv₂ (p.right_at _)
  have pb := hb.map h hv₁ hv₂ (p.left_at _)
  rw [mul_left_comm] at pa
  obtain ⟨c,hc,rfl,rfl⟩ := col_lift (p.lex hv) ha.on hb.on (pa.unique pb h hv₂)
  refine ⟨c,hc,?_⟩
  intro w g hw hg
  have hw₀ := h.sub hw
  have hw₁ := p.step hw₀
  have pj := hx.projects hw (T.comp_mem hg hf)
  have sq (r) (hr : r ∈ T.H d)
      (pr : Projects F D X x (v+d) (r*f) ((F.map v (v+d) r).comp c)) :
      (F.map w (w+d) r).comp ((F.map v w g).comp c) =
      (F.map w (w+d) r).comp (x w (g*f)) := by
    have hr₀ : r ∈ T.H (v+d-v) := by simpa using hr
    have hg₁ : g ∈ T.H (w+d-(v+d)) := by simpa using hg
    have hr₁ : r ∈ T.H (w+d-w) := by simpa using hr
    rw [← Arr.comp_assoc, h.map_square hv hw₀ hv₁ hw₁ hg hr₀ (by simp), Arr.comp_assoc]
    have pp := pr.map h hv₁ hw₁ hg₁
    rw [mul_left_comm] at pp
    exact pp.unique (pj.map h hw₀ hw₁ hr₁) h hw₁
  exact col_cancel (p.lex hw₀) ((F.map_on ..).comp hc) pj.on (sq s p.left ha) (sq t p.right hb)

theorem Reach.extend (h : Reach F D) (hx : Cone F D X u x) :
    ∃ y, Cone F F.dom X u y ∧ EqCone D u y x := by
  have legs : ∀ v ∈ F.dom, ∀ f ∈ T.H (v-u), ∃ a, Projects F D X x v f a := by
    refine h.descend (fun _ hv _ hf => ⟨_, hx.projects hv hf⟩) ?_
    intro v hv d s t p ih f hf
    obtain ⟨a,ha⟩ := ih _ (T.comp_mem (p.left_at v) hf)
    obtain ⟨b,hb⟩ := ih _ (T.comp_mem (p.right_at v) hf)
    exact h.step hx p hv hf ha hb
  let : Nonempty C.Arr := ⟨X.id⟩
  choose! y hy using legs
  refine ⟨y,⟨?_,?_,?_⟩,⟨?_⟩⟩
  · exact fun hv hf => (hy _ hv _ hf).on
  · intro v f g hv hf hg
    exact (hy _ hv _ (Submodule.add_mem _ hf hg)).unique
      ((hy _ hv _ hf).add (hy _ hv _ hg) hx hf hg) h hv
  · intro v w f g hv hw hf hg
    exact ((hy _ hv _ hf).map h hv hw hg).unique (hy _ hw _ (T.comp_mem hg hf)) h hw
  · intro v f hv hf
    exact (hy _ (h.sub hv) _ hf).unique (hx.projects hv hf) h (h.sub hv)


end Conjectures.Bsd.TowerUnified.Pen.Proof
