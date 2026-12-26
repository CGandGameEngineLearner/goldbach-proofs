import Mathlib
import Conjectures.Bsd.WaveeP347DiagonalFirstCoupling.CatCore

noncomputable section

namespace Conjectures.Bsd.DiagFirst

open Filter
open scoped Classical
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (Wall WallDom WallRep qRat RatReal)
open Conjectures.Bsd.SeedC06 (Tower MarkMap)

/-! ## WallRep homs, isos, profiles, and one-ray mono/pullback -/

section WallHelpers

variable {J : Type} {C C' : Sheet} {W W' W'' : WallRep C J} {D D' : WallDom}
  {A B : HMat ℕ} {p q : Wall J} {f g : HMat ℕ → C.Arr}

def WallTyped (W : WallRep C J) (D : WallDom) : Prop :=
  ∀ ⦃A⦄ ⦃p : Wall J⦄, D.Valid A → D.Step p → (W.d p A).On (W.X A) (W.X (A + p.wt))

lemma WallLaws.typed (l : W.Laws D) : WallTyped W D := fun _ _ hA hp => l.on hA hp

lemma WallTyped.into (t : WallTyped W D) (dc : D.Closed) (hA : D.Valid A) (hp : D.Step p) :
    (W.into p A).On (W.X (A - p.wt)) (W.X A) := by
  have h := t (dc.back hA hp) hp
  rw [sub_add_cancel] at h
  exact h

lemma WallLaws.im_le (l : W.Laws D) (dc : D.Closed) (hA : D.Valid A) (hp : D.Step p) :
    W.im p A ≤ (W.X A).full := by
  have h := l.typed.into dc hA hp
  exact (W.into p A).im_le_full.trans (congrArg Ob.full h.tgt).le

lemma WallHom.id (t : WallTyped W D) : W.Hom D W (fun A => (W.X A).id) where
  on _ := ⟨rfl, rfl⟩
  comm hA hp := by
    have h := t hA hp
    rw [arr_id_comp h.tgt, Arr.comp_id h.src]

lemma WallHom.trans (hf : W.Hom D W' f) (hg : W'.Hom D W'' g) :
    W.Hom D W'' (fun A => (g A).comp (f A)) where
  on hA := (hg.on hA).comp (hf.on hA)
  comm hA hp := by
    rw [Arr.comp_assoc, hf.comm hA hp, ← Arr.comp_assoc, hg.comm hA hp, Arr.comp_assoc]

lemma WallHom.congr (hf : W.Hom D W' f) (dc : D.Closed)
    (he : ∀ ⦃A⦄, D.Valid A → f A = g A) : W.Hom D W' g where
  on hA := he hA ▸ hf.on hA
  comm hA hp := by rw [← he (dc.step hA hp), ← he hA]; exact hf.comm hA hp

lemma WallHom.map_im_le (hf : W.Hom D W' f) (dc : D.Closed) (hA : D.Valid A) (hp : D.Step p) :
    (f A).map (W.im p A) ≤ W'.im p A := by
  unfold WallRep.im WallRep.into
  rw [← Arr.im_comp]
  have hcomm := hf.comm (dc.back hA hp) hp
  rw [sub_add_cancel] at hcomm
  rw [hcomm]
  exact Arr.im_comp_le_im _ _

lemma WallHom.map_im (hf : W.Hom D W' f) (dc : D.Closed) (t' : WallTyped W' D)
    (hA : D.Valid A) (hp : D.Step p) (he : (f (A - p.wt)).Epi) :
    (f A).map (W.im p A) = W'.im p A := by
  unfold WallRep.im WallRep.into
  rw [← Arr.im_comp]
  have hcomm := hf.comm (dc.back hA hp) hp
  rw [sub_add_cancel] at hcomm
  rw [hcomm]
  exact he.im_comp ((hf.on (dc.back hA hp)).tgt.trans (t'.into dc hA hp).src.symm)

lemma WallIso.symm (hi : W.Iso D W' f) (dc : D.Closed)
    (t : WallTyped W D) (t' : WallTyped W' D) :
    W'.Iso D W (fun A => arrInv (f A)) where
  on hA := arrInv_on (hi.on hA)
  iso hA := iso_inv (hi.iso hA)
  comm hA hp := by
    have ha := hi.on hA
    have hb := hi.on (dc.step hA hp)
    have hd := t hA hp
    have hd' := t' hA hp
    have hmono := (hi.iso (dc.step hA hp)).1
    apply hmono.cancel
    · rw [Arr.tgt_comp, arrInv_tgt, hb.src]
    · rw [Arr.tgt_comp, hd.tgt, hb.src]
    rw [← Arr.comp_assoc, iso_comp_inv (hi.iso (dc.step hA hp)),
      arr_id_comp (by rw [hd'.tgt, hb.tgt]),
      ← Arr.comp_assoc, hi.comm hA hp, Arr.comp_assoc,
      iso_comp_inv (hi.iso hA), Arr.comp_id (by rw [hd'.src, ha.tgt])]

lemma WallLaws.dHom (l : W.Laws D) (hp : D.Step p) :
    W.Hom D (W.shift p.wt) (W.d p) where
  on {A} hA := by
    have h := l.on hA hp
    change (W.d p A).On (W.X A) (W.X (p.wt + A))
    rw [add_comm]; exact h
  comm {A q} hA hq := by
    change (W.d p (A + q.wt)).comp (W.d q A) = (W.d q (p.wt + A)).comp (W.d p A)
    rw [add_comm p.wt A]
    exact l.comm hA hq hp

def DomShift (D D' : WallDom) (B : HMat ℕ) : Prop :=
  (∀ ⦃A⦄, D.Valid A → D'.Valid (B + A)) ∧
  (∀ ⦃p : Wall ℤ⦄, D.Step p → D'.Step p)

lemma WallHom.shift {B : HMat ℕ} (hf : W.Hom D' W' f)
    (hs : ∀ ⦃A⦄, D.Valid A → D'.Valid (B + A))
    (hstep : ∀ ⦃p : Wall J⦄, D.Step p → D'.Step p) :
    (W.shift B).Hom D (W'.shift B) (fun A => f (B + A)) where
  on {A} hA := hf.on (hs hA)
  comm {A p} hA hp := by
    change (f (B + (A + p.wt))).comp (W.d p (B + A)) =
      (W'.d p (B + A)).comp (f (B + A))
    rw [← add_assoc]
    exact hf.comm (hs hA) (hstep hp)

lemma WallLaws.shift {B : HMat ℕ} (l : W.Laws D')
    (hs : ∀ ⦃A⦄, D.Valid A → D'.Valid (B + A))
    (hstep : ∀ ⦃p : Wall J⦄, D.Step p → D'.Step p) :
    (W.shift B).Laws D where
  on {A p} hA hp := by
    change (W.d p (B + A)).On (W.X (B + A)) (W.X (B + (A + p.wt)))
    rw [← add_assoc]; exact l.on (hs hA) (hstep hp)
  zero {A p} hA hp ht := l.zero (hs hA) (hstep hp) ht
  add {A p q} hA hp hq hsame := by
    change W.d (p + q) (B + A) = (W.d q (B + (A + p.wt))).comp (W.d p (B + A))
    rw [← add_assoc]; exact l.add (hs hA) (hstep hp) (hstep hq) hsame
  comm {A p q} hA hp hq := by
    change (W.d q (B + (A + p.wt))).comp (W.d p (B + A)) =
      (W.d p (B + (A + q.wt))).comp (W.d q (B + A))
    rw [← add_assoc, ← add_assoc]; exact l.comm (hs hA) (hstep hp) (hstep hq)

lemma WallHom.map (F : C.Map C') [F.Total] (hf : W.Hom D W' f) (dc : D.Closed)
    (t : WallTyped W D) (t' : WallTyped W' D) :
    (W.map F).Hom D (W'.map F) (fun A => F.arr (f A)) where
  on {A} hA := map_arr_on F (hf.on hA)
  comm {A p} hA hp := by
    have h1 := map_arr_compT F ((t hA hp).tgt.trans (hf.on (dc.step hA hp)).src.symm)
    have h2 := map_arr_compT F ((hf.on hA).tgt.trans (t' hA hp).src.symm)
    change (F.arr (f (A + p.wt))).comp (F.arr (W.d p A)) =
      (F.arr (W'.d p A)).comp (F.arr (f A))
    rw [← h1, ← h2, hf.comm hA hp]

lemma WallLaws.map (F : C.Map C') [F.Total] (l : W.Laws D) (dc : D.Closed) :
    (W.map F).Laws D where
  on {A p} hA hp := map_arr_on F (l.on hA hp)
  zero {A p} hA hp ht := by
    change F.arr (W.d p A) = (F.ob (W.X A)).id
    rw [l.zero hA hp ht, map_arr_idT F]
  add {A p q} hA hp hq hsame := by
    have h1 := map_arr_compT F ((l.on hA hp).tgt.trans (l.on (dc.step hA hp) hq).src.symm)
    change F.arr (W.d (p + q) A) = (F.arr (W.d q (A + p.wt))).comp (F.arr (W.d p A))
    rw [← h1, l.add hA hp hq hsame]
  comm {A p q} hA hp hq := by
    have h1 := map_arr_compT F ((l.on hA hp).tgt.trans (l.on (dc.step hA hp) hq).src.symm)
    have h2 := map_arr_compT F ((l.on hA hq).tgt.trans (l.on (dc.step hA hq) hp).src.symm)
    change (F.arr (W.d q (A + p.wt))).comp (F.arr (W.d p A)) =
      (F.arr (W.d p (A + q.wt))).comp (F.arr (W.d q A))
    rw [← h1, ← h2, l.comm hA hp hq]

lemma WallCover.map (F : C.Map C') [F.Total] [F.PP] (cv : W.Cover D) :
    (W.map F).Cover D := by
  intro A p q hA hp hq alt nz
  have nz' : (W.X A).full ≠ ⊥ := fun h0 => nz (by
    change (F.ob (W.X A)).full = ⊥
    rw [← Map.PP.full (F := F) (W.X A) (Map.Total.all _), h0, Map.PP.bot])
  have hc := cv hA hp hq alt nz'
  have hmap (g : C.Arr) : (F.arr g).im = Map.PP.cut (F := F) g.im := by
    change (F.arr g).map (F.arr g).src.full = Map.PP.cut (F := F) (g.map g.src.full)
    rw [F.src_arr, ← Map.PP.full (F := F) g.src (Map.Total.all _),
      Map.PP.map (F := F) g g.src.full (Map.Total.all _) (Map.Total.all _) le_rfl]
  change (F.arr (W.d q (A + p.wt))).im ⊔ (F.arr (W.d p (A + q.wt))).im =
    (F.ob (W.X (A + p.wt + q.wt))).full
  rw [hmap, hmap, ← Map.PP.sup (F := F), hc, Map.PP.full (F := F) _ (Map.Total.all _)]

lemma WallKills.im_bot (k : W.Kills D p) (dc : D.Closed) (hp : D.Step p) (hA : D.Valid A) :
    W.im p A = ⊥ := by
  unfold WallRep.im WallRep.into
  rw [k.zero (dc.back hA hp)]
  exact Ob.im_zero _ _

lemma WallKills.pad [Nontrivial J] (k : W.Kills D p) (dc : D.Closed) (hp : D.Step p)
    (t : WallTyped W D) (hA : D.Valid A) (n : ℕ) :
    ∃ a : C.Arr, a.On (W.X A) (W.X (A + n • p.v.sq)) ∧ a.Iso := by
  obtain ⟨j, hj⟩ := exists_ne p.j
  let q : Wall J := ⟨p.v, j, (n : ℝ)⟩
  have hq : D.Step q := ⟨hp.ray, dc.rat (RatReal.natCast n), Nat.cast_nonneg n⟩
  have alt : p.Alt q := ⟨rfl, hj.symm⟩
  refine ⟨W.d q A, ?_, k.alt hq alt hA⟩
  have h := t hA hq
  have hwt : q.wt = n • p.v.sq := by
    change (n : ℝ) • p.v.sq = n • p.v.sq
    rw [Nat.cast_smul_eq_nsmul]
  rwa [hwt] at h

lemma WallKills.map (F : C.Map C') [F.Total] (k : W.Kills D p) :
    (W.map F).Kills D p where
  zero {A} hA := by
    change F.arr (W.d p A) = (F.ob (W.X A)).zero (F.ob (W.X (A + p.wt)))
    rw [k.zero hA, map_arr_zeroT F]
  alt hq alt _ hA := map_iso_arrT F (k.alt hq alt hA)

lemma WallKills.shift {B : HMat ℕ} (k : W.Kills D' p)
    (hs : ∀ ⦃A⦄, D.Valid A → D'.Valid (B + A))
    (hstep : ∀ ⦃q : Wall J⦄, D.Step q → D'.Step q) :
    (W.shift B).Kills D p where
  zero {A} hA := by
    change W.d p (B + A) = (W.X (B + A)).zero (W.X (B + (A + p.wt)))
    rw [← add_assoc]; exact k.zero (hs hA)
  alt hq alt _ hA := k.alt (hstep hq) alt (hs hA)

end WallHelpers

/-! ## One-ray profiles, monicity, and pullbacks (specialized to `C.Length` + `C.Ranked`) -/

section OneRay

variable {J : Type} {C : Sheet} [C.Length] {W : WallRep C J} {D : WallDom}
  {A G H : HMat ℕ} {p q : Wall J} {v : QRow ℕ} {a c t : ℝ}

def WallProfile (W : WallRep C J) (D : WallDom) (A : HMat ℕ) (v : QRow ℕ) (a c : ℝ) : Prop :=
  ∀ t, D.Scalar t → (W.X (A + t • v.sq)).rk = c * max (a + t) 0

def WallGrowsAt (W : WallRep C J) (D : WallDom) (A : HMat ℕ) (v : QRow ℕ) : Prop :=
  ∃ a c : ℝ, 0 ≤ c ∧ WallProfile W D A v a c

def WallGrows (W : WallRep C J) (D : WallDom) (v : QRow ℕ) : Prop :=
  ∀ ⦃A⦄, D.Valid A → WallGrowsAt W D A v

lemma WallProfile.len (h : WallProfile W D A v a c) (dc : D.Closed) :
    (W.X A).rk = c * max a 0 := by
  simpa using h 0 dc.zero

lemma WallProfile.nonneg (h : WallProfile W D A v a c) (dc : D.Closed) : 0 ≤ c := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-a)
  have s := dc.rat (RatReal.natCast n)
  have pos : 0 < max (a + n) 0 := lt_max_of_lt_left (by linarith)
  refine nonneg_of_mul_nonneg_left ?_ pos
  rw [← h n s]
  exact Ob.rk_nonneg _

lemma WallProfile.growsAt (h : WallProfile W D A v a c) (dc : D.Closed) :
    WallGrowsAt W D A v :=
  ⟨a, c, h.nonneg dc, h⟩

lemma WallProfile.add (h : WallProfile W D A v a c) (dc : D.Closed) (ht : D.Scalar t) :
    WallProfile W D (A + t • v.sq) v (a + t) c := by
  intro x hx
  rw [add_assoc, ← add_smul, h _ (dc.add ht hx), add_assoc]

lemma WallProfile.sub (h : WallProfile W D A v a c) (dc : D.Closed) (ht : D.Scalar t) :
    WallProfile W D (A - t • v.sq) v (a - t) c := by
  simpa [sub_eq_add_neg] using h.add dc (dc.neg ht)

lemma WallGrowsAt.add (h : WallGrowsAt W D A v) (dc : D.Closed) (ht : D.Scalar t) :
    WallGrowsAt W D (A + t • v.sq) v :=
  let ⟨_, _, hc, pr⟩ := h; ⟨_, _, hc, pr.add dc ht⟩

lemma WallGrowsAt.sub (h : WallGrowsAt W D A v) (dc : D.Closed) (ht : D.Scalar t) :
    WallGrowsAt W D (A - t • v.sq) v :=
  let ⟨_, _, hc, pr⟩ := h; ⟨_, _, hc, pr.sub dc ht⟩

structure RayPencil (W : WallRep C J) (D : WallDom) (G H : HMat ℕ) where
  x : HMat ℕ → C.Arr
  y : HMat ℕ → C.Arr
  left {A : HMat ℕ} : D.Valid A → D.Valid (A + G)
  right {A : HMat ℕ} : D.Valid A → D.Valid (A + H)
  xon {A : HMat ℕ} : D.Valid A → (x A).On (W.X A) (W.X (A + G))
  yon {A : HMat ℕ} : D.Valid A → (y A).On (W.X A) (W.X (A + H))
  comm {A : HMat ℕ} : D.Valid A → (y (A + G)).comp (x A) = (x (A + H)).comp (y A)
  xwall {A : HMat ℕ} {p : Wall J} : D.Valid A → D.Step p →
    (x (A + p.wt)).comp (W.d p A) = (W.d p (A + G)).comp (x A)
  ywall {A : HMat ℕ} {p : Wall J} : D.Valid A → D.Step p →
    (y (A + p.wt)).comp (W.d p A) = (W.d p (A + H)).comp (y A)

namespace RayPencil

variable (K : RayPencil W D G H)

def col (A : HMat ℕ) : C.Arr := (K.x A).pair (K.y A)
def row (A : HMat ℕ) : C.Arr := (-(K.y (A + G))).copair (K.x (A + H))
def Covers (A : HMat ℕ) : Prop := (K.y (A + G)).im ⊔ (K.x (A + H)).im = (W.X (A + G + H)).full
def Cover : Prop := ∀ ⦃A⦄, D.Valid A → (W.X A).full ≠ ⊥ → K.Covers A
def PB (A : HMat ℕ) : Prop := IsPullback (K.x A) (K.y A) (K.y (A + G)) (K.x (A + H))
def Sized (A : HMat ℕ) : Prop := len (K.row A).ker = (W.X A).rk

def wall (dc : D.Closed) (l : W.Laws D) (hp : D.Step p) (hq : D.Step q) :
    RayPencil W D p.wt q.wt where
  x := W.d p
  y := W.d q
  left h := dc.step h hp
  right h := dc.step h hq
  xon h := l.on h hp
  yon h := l.on h hq
  comm h := l.comm h hp hq
  xwall h hr := l.comm h hr hp
  ywall h hr := l.comm h hr hq

lemma wall_cover (cv : W.Cover D) (ha : p.Alt q)
    {dc : D.Closed} {l : W.Laws D} {hp : D.Step p} {hq : D.Step q} :
    (wall dc l hp hq).Cover :=
  fun _ h => cv h hp hq ha

lemma top (hA : D.Valid A) : (K.y (A + G)).On (W.X (A + G)) (W.X (A + G + H)) :=
  K.yon (K.left hA)

lemma bot (hA : D.Valid A) : (K.x (A + H)).On (W.X (A + H)) (W.X (A + G + H)) := by
  rw [add_right_comm A G]; exact K.xon (K.right hA)

lemma col_on (hA : D.Valid A) : (K.col A).On (W.X A) ((W.X (A + G)).plus (W.X (A + H))) :=
  arr_on_pair (K.xon hA) (K.yon hA)

lemma row_on (hA : D.Valid A) : (K.row A).On ((W.X (A + G)).plus (W.X (A + H))) (W.X (A + G + H)) :=
  arr_on_copair (arr_on_neg (K.top hA)) (K.bot hA)

lemma covers_iff (hA : D.Valid A) : K.Covers A ↔ (K.row A).Epi := by
  have ht : (-(K.y (A + G))).tgt = (K.x (A + H)).tgt :=
    (K.top hA).tgt.trans (K.bot hA).tgt.symm
  change K.Covers A ↔ (K.row A).im = (K.row A).tgt.full
  rw [(K.row_on hA).tgt, row, arr_im_copair ht, arr_im_neg, Covers]

lemma ker_x_le (hA : D.Valid A) (sz : K.Sized A) :
    len (K.x (A + H)).ker ≤ (W.X A).rk := by
  have ht : (-(K.y (A + G))).tgt = (K.x (A + H)).tgt :=
    (K.top hA).tgt.trans (K.bot hA).tgt.symm
  have hsr : (-(K.y (A + G))).src = W.X (A + G) := (K.top hA).src
  have hsb : (K.x (A + H)).src = W.X (A + H) := (K.bot hA).src
  let i : C.Arr := (-(K.y (A + G))).src.inr (K.x (A + H)).src
  have hm : i.Mono := mono_inr _ _
  have he : (K.row A).comp i = K.x (A + H) := arr_copair_inr ht
  have hle : i.map (K.x (A + H)).ker ≤ (K.row A).ker := by
    rw [← he, Arr.ker_comp (f := i) (g := K.row A) rfl]
    exact (Arr.map_comap i (K.row A).ker).trans_le inf_le_right
  have hlen : len (i.map (K.x (A + H)).ker) = len (K.x (A + H)).ker :=
    hm.len_map (by exact (K.x (A + H)).ker_le_full)
  rw [← sz, ← hlen]
  exact len_mono hle

variable [C.Ranked]

lemma pb_iff (hA : D.Valid A) : K.PB A ↔ (K.col A).Mono ∧ K.Sized A := by
  have hx := K.xon hA
  have hy := K.yon hA
  have ht := K.top hA
  have hb := K.bot hA
  unfold Sized
  constructor
  · intro pb
    refine ⟨pb.mono, ?_⟩
    have h1 : len (K.row A).ker = len (K.col A).im := congrArg len pb.exact.eq.symm
    rw [h1]
    have h2 : len (K.col A).im = (K.col A).src.rk := pb.mono.len_eq
    rw [(K.col_on hA).src] at h2
    exact h2
  · rintro ⟨m, s⟩
    refine ⟨hx.src.trans hy.src.symm, hx.tgt.trans ht.src.symm,
      hy.tgt.trans hb.src.symm, ht.tgt.trans hb.tgt.symm, m,
      ⟨(K.col_on hA).tgt.trans (K.row_on hA).src.symm, ?_⟩⟩
    refine ranked_eq_of_le
      (isPullback_im_pair_le (hx.src.trans hy.src.symm) (hx.tgt.trans ht.src.symm)
        (hy.tgt.trans hb.src.symm) (ht.tgt.trans hb.tgt.symm) (K.comm hA)) ?_
    have h2 : len (K.col A).im = (K.col A).src.rk := m.len_eq
    rw [(K.col_on hA).src] at h2
    change len (K.row A).ker ≤ len (K.col A).im
    rw [s, ← h2]

lemma sized_iff (hA : D.Valid A)
    (heuler : (W.X A).rk + (W.X (A + G + H)).rk = (W.X (A + G)).rk + (W.X (A + H)).rk) :
    K.Sized A ↔ K.Covers A := by
  have eq := Arr.len_add_ker (K.row A)
  rw [(K.row_on hA).src, Ob.rk_plus, ← heuler] at eq
  rw [K.covers_iff hA, Sized]
  constructor
  · intro hs
    exact epi_of_rk_le (by rw [(K.row_on hA).tgt]; linarith)
  · intro hepi
    have h1 := hepi.len_eq
    rw [(K.row_on hA).tgt] at h1
    linarith

lemma covers_flat (cv : K.Cover) (hA : D.Valid A)
    (heq : (W.X (A + G + H)).rk = (W.X A).rk) : K.Covers A := by
  by_cases nz : (W.X A).full ≠ ⊥
  · exact cv hA nz
  · push_neg at nz
    have hbot : (W.X (A + G + H)).full = ⊥ := by
      apply Ob.rk_eq_zero.mp
      rw [heq, Ob.rk_eq_zero.mpr nz]
    have h1 : (K.y (A + G)).im ≤ (W.X (A + G + H)).full :=
      (K.y (A + G)).im_le_full.trans (congrArg Ob.full (K.top hA).tgt).le
    have h2 : (K.x (A + H)).im ≤ (W.X (A + G + H)).full :=
      (K.x (A + H)).im_le_full.trans (congrArg Ob.full (K.bot hA).tgt).le
    exact le_antisymm (sup_le h1 h2) (by rw [hbot]; exact bot_le)

end RayPencil

def Along (D : WallDom) (v : QRow ℕ) (G : HMat ℕ) : Prop :=
  ∃ t, D.Scalar t ∧ 0 ≤ t ∧ G = t • v.sq

lemma along_step (hp : D.Step p) : Along D p.v p.wt :=
  ⟨p.t, hp.scalar, hp.nonneg, rfl⟩

lemma along_alt (hq : D.Step q) (ha : p.Alt q) : Along D p.v q.wt :=
  ha.1.symm ▸ along_step hq

lemma Along.grows (hg : Along D v G) (dc : D.Closed) (g : WallGrowsAt W D A v) :
    WallGrowsAt W D (A + G) v := by
  obtain ⟨t, ht, _, rfl⟩ := hg
  exact g.add dc ht

lemma profile_euler (dc : D.Closed) (hg : Along D v G) (hh : Along D v H)
    (g : WallProfile W D A v a c) (ha : 0 ≤ a) :
    (W.X A).rk + (W.X (A + G + H)).rk = (W.X (A + G)).rk + (W.X (A + H)).rk := by
  obtain ⟨t, ht, nt, rfl⟩ := hg
  obtain ⟨s, hs, ns, rfl⟩ := hh
  rw [add_assoc, ← add_smul, g.len dc, g t ht, g s hs, g (t + s) (dc.add ht hs)]
  rw [max_eq_left ha, max_eq_left (add_nonneg ha nt), max_eq_left (add_nonneg ha ns),
    max_eq_left (add_nonneg ha (add_nonneg nt ns))]
  ring

variable [C.Ranked]

lemma profile_pos (g : WallProfile W D A v a c) (dc : D.Closed) :
    (W.X A).full ≠ ⊥ ↔ 0 < a ∧ 0 < c := by
  have e : (W.X A).full ≠ ⊥ ↔ 0 < (W.X A).rk := by
    rw [lt_iff_le_and_ne, and_iff_right (Ob.rk_nonneg _), Ne, ← Ob.rk_eq_zero, ne_comm]
  rw [e, g.len dc, mul_pos_iff]
  constructor
  · rintro (⟨hc, hmax⟩ | ⟨hc, hmax⟩)
    · exact ⟨by simpa using (lt_max_iff.mp hmax).resolve_right (lt_irrefl 0), hc⟩
    · exact (not_lt_of_ge (le_max_right a 0) hmax).elim
  · rintro ⟨ha, hc⟩
    exact Or.inl ⟨hc, lt_max_of_lt_left ha⟩

lemma RayPencil.sized_pos (K : RayPencil W D G H) (dc : D.Closed) (cv : K.Cover)
    (hA : D.Valid A) (hg : Along D v G) (hh : Along D v H)
    (g : WallProfile W D A v a c) (ha : 0 < a) (hc : 0 < c) : K.Sized A :=
  (K.sized_iff hA (profile_euler dc hg hh g ha.le)).mpr
    (cv hA ((profile_pos g dc).mpr ⟨ha, hc⟩))

variable [Nontrivial J]

theorem wallMono (g : WallGrowsAt W D A p.v) (dc : D.Closed) (l : W.Laws D) (cv : W.Cover D)
    (hA : D.Valid A) (hp : D.Step p) : (W.d p A).Mono := by
  obtain ⟨a, c, _, pr⟩ := g
  have hon := l.on hA hp
  by_cases z : (W.X A).full = ⊥
  · exact le_bot_iff.mp (((W.d p A).ker_le_full.trans (congrArg Ob.full hon.src).le).trans z.le)
  obtain ⟨ha, hc⟩ := (profile_pos pr dc).mp z
  apply Cut.len_eq_zero.mp
  apply le_antisymm _ (Cut.len_nonneg _)
  by_contra! h
  obtain ⟨r, lo, hi⟩ := exists_rat_btwn (max_lt ha (sub_lt_self a (div_pos h hc)))
  obtain ⟨hr, lo⟩ := max_lt_iff.mp lo
  obtain ⟨j, hj⟩ := exists_ne p.j
  let q : Wall J := ⟨p.v, j, r⟩
  have hq : D.Step q := ⟨hp.ray, dc.rat (RatReal.cast r), hr.le⟩
  have alt : p.Alt q := ⟨rfl, hj.symm⟩
  let K := RayPencil.wall dc l hp hq
  have b := dc.back hA hq
  have g' : WallProfile W D (A - q.wt) p.v (a - r) c := pr.sub dc hq.scalar
  have pos : 0 < a - r := sub_pos.mpr hi
  have le := K.ker_x_le b (K.sized_pos dc (RayPencil.wall_cover cv alt) b
    (along_step hp) (along_alt hq alt) g' pos hc)
  rw [sub_add_cancel, g'.len dc, max_eq_left pos.le, mul_comm] at le
  exact ((lt_div_iff₀ hc).mp (sub_lt_comm.mp lo)).not_ge le

private lemma RayPencil.row_raise (K : RayPencil W D G H) (dc : D.Closed)
    (l : W.Laws D) (cv : W.Cover D) (hA : D.Valid A) (hp : D.Step p)
    (hg : Along D p.v G) (hh : Along D p.v H) (g : WallGrowsAt W D A p.v) :
    len (K.row A).ker ≤ len (K.row (A + p.wt)).ker := by
  let i : C.Arr := (W.d p (A + G)).plus (W.d p (A + H))
  have hm : i.Mono := arr_mono_plus
    (wallMono (hg.grows dc g) dc l cv (K.left hA) hp)
    (wallMono (hh.grows dc g) dc l cv (K.right hA) hp)
  have hb := dc.step hA hp
  have hx := l.on (K.left hA) hp
  have hy := l.on (K.right hA) hp
  have hti : i.On ((W.X (A + G)).plus (W.X (A + H)))
      ((W.X (A + p.wt + G)).plus (W.X (A + p.wt + H))) := by
    rw [add_right_comm A p.wt G, add_right_comm A p.wt H]
    exact arr_on_plus hx hy
  have hcomm : (K.row (A + p.wt)).comp i = (W.d p (A + G + H)).comp (K.row A) := by
    have ht0 : (-(K.y (A + G))).tgt = (K.x (A + H)).tgt :=
      (K.top hA).tgt.trans (K.bot hA).tgt.symm
    have ht1 : (-(K.y (A + p.wt + G))).tgt = (K.x (A + p.wt + H)).tgt :=
      (K.top hb).tgt.trans (K.bot hb).tgt.symm
    have hm1 : (W.d p (A + G)).tgt = (-(K.y (A + p.wt + G))).src := by
      change (W.d p (A + G)).tgt = (K.y (A + p.wt + G)).src
      rw [hx.tgt, (K.top hb).src, add_right_comm A G p.wt]
    have hm2 : (W.d p (A + H)).tgt = (K.x (A + p.wt + H)).src := by
      rw [hy.tgt, (K.bot hb).src, add_right_comm A H p.wt]
    unfold RayPencil.row i
    rw [arr_copair_plus ht1 hm1 hm2, arr_comp_copair ht0, arr_neg_comp, Arr.comp_neg]
    congr 1
    · congr 1
      rw [add_right_comm A p.wt G]
      exact K.ywall (K.left hA) hp
    · rw [add_right_comm A p.wt H, add_right_comm A G H]
      exact K.xwall (K.right hA) hp
  have hmid1 : i.tgt = (K.row (A + p.wt)).src := hti.tgt.trans (K.row_on hb).src.symm
  have hmid2 : (K.row A).tgt = (W.d p (A + G + H)).src :=
    (K.row_on hA).tgt.trans (l.on (K.right (K.left hA)) hp).src.symm
  have hle : i.map (K.row A).ker ≤ (K.row (A + p.wt)).ker := by
    rw [Arr.map_le_iff_le_comap ((K.row A).ker_le_full.trans
      (congrArg Ob.full ((K.row_on hA).src.trans hti.src.symm)).le)]
    change (K.row A).ker ≤ i.comap (K.row (A + p.wt)).ker
    rw [← Arr.ker_comp hmid1, hcomm, Arr.ker_comp hmid2]
    exact arr_ker_le_comap _ _
  have hlen : len (i.map (K.row A).ker) = len (K.row A).ker :=
    hm.len_map ((K.row A).ker_le_full.trans
      (congrArg Ob.full ((K.row_on hA).src.trans hti.src.symm)).le)
  rw [← hlen]
  exact len_mono hle

private lemma RayPencil.sized_growth (K : RayPencil W D G H) (dc : D.Closed)
    (l : W.Laws D) (cv : W.Cover D) (ck : K.Cover) (hA : D.Valid A)
    (hv : D.Ray v) (hg : Along D v G) (hh : Along D v H)
    (g : WallGrowsAt W D A v) : K.Sized A := by
  obtain ⟨a, c, hc, pr⟩ := g
  rcases hc.eq_or_lt with rfl | hc
  · have hzero (B : HMat ℕ) (hB : Along D v B) : (W.X (A + B)).rk = 0 := by
      obtain ⟨s, hs, _, rfl⟩ := hB
      rw [pr s hs, zero_mul]
    have h0 : (W.X A).rk = 0 := by rw [pr.len dc, zero_mul]
    have hGH : (W.X (A + G + H)).rk = 0 := by
      obtain ⟨t, ht, nt, rfl⟩ := hg
      obtain ⟨s, hs, ns, rfl⟩ := hh
      rw [add_assoc, ← add_smul, pr (t + s) (dc.add ht hs), zero_mul]
    have heul : (W.X A).rk + (W.X (A + G + H)).rk = (W.X (A + G)).rk + (W.X (A + H)).rk := by
      rw [h0, hGH, hzero G hg, hzero H hh]
    exact (K.sized_iff hA heul).mpr (K.covers_flat ck hA (by rw [hGH, h0]))
  rcases lt_or_ge 0 a with ha | ha
  · exact K.sized_pos dc ck hA hg hh pr ha hc
  rw [RayPencil.Sized, pr.len dc, max_eq_right ha, mul_zero]
  refine le_antisymm ?_ (Cut.len_nonneg _)
  by_contra! h
  obtain ⟨r, lo, hi⟩ := exists_rat_btwn
    (show -a < len (K.row A).ker / c - a by linarith [div_pos h hc])
  let p : Wall J := ⟨v, Classical.arbitrary J, r⟩
  have hp : D.Step p := ⟨hv, dc.rat (RatReal.cast r), (neg_nonneg.mpr ha).trans lo.le⟩
  have le := K.row_raise dc l cv hA hp hg hh ⟨a, c, hc.le, pr⟩
  have pr' : WallProfile W D (A + p.wt) v (a + r) c := pr.add dc hp.scalar
  have pos : 0 < a + r := by linarith
  rw [K.sized_pos dc ck (dc.step hA hp) hg hh pr' pos hc,
    pr'.len dc, max_eq_left pos.le] at le
  exact ((lt_div_iff₀' hc).mp (lt_sub_iff_add_lt'.mp hi)).not_ge le

theorem wallPullback (cv : W.Cover D) (dc : D.Closed) (l : W.Laws D)
    (g : WallGrowsAt W D A p.v) (hA : D.Valid A) (hp : D.Step p) (hq : D.Step q)
    (ha : p.Alt q) :
    IsPullback (W.d p A) (W.d q A) (W.d q (A + p.wt)) (W.d p (A + q.wt)) := by
  let K := RayPencil.wall dc l hp hq
  exact (K.pb_iff hA).mpr
    ⟨(wallMono g dc l cv hA hp).pair_left _,
     K.sized_growth dc l cv (RayPencil.wall_cover cv ha) hA hp.ray
       (along_step hp) (along_alt hq ha) g⟩

end OneRay

end Conjectures.Bsd.DiagFirst
