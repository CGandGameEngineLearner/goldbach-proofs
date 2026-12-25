import Conjectures.Bsd.ClosureShaAvImpossibleV1.I01ArBase
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I01bArRank
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03Stage
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03bMotion
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03cPortal
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Maps.Proper.Basic



section

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1

variable {X : Type*}

structure Relax (cap : X → ℝ → Prop) (d : X → WithBot ℝ) (bias : ℝ) : Prop where
  lower {x t} : cap x t → ↑(t - bias) ≤ d x
  attain {x} {t : ℝ} : d x = ↑t → cap x (t + bias)

namespace Relax

variable {cap : X → ℝ → Prop} {d : X → WithBot ℝ} {bias : ℝ}

theorem bound (h : Relax cap d bias) {x : X} {b : ℝ} (hcap : ∀ t, cap x t → t ≤ b) :
    d x ≤ ↑(b - bias) := by
  cases e : d x with
  | bot => exact bot_le
  | coe t => exact WithBot.coe_le_coe.mpr (le_sub_iff_add_le.mpr (hcap _ (h.attain e)))

variable {Y : Type*} {cap' : Y → ℝ → Prop} {d' : Y → WithBot ℝ} {bias' : ℝ}

theorem two (h : Relax cap d bias) (h' : Relax cap' d' bias')
    {x z : X} {y w : Y} {a b : ℝ}
    (step : ∀ {r s}, cap x r → cap' y s → ∃ t u, cap z t ∧ cap' w u ∧ r+s+a ≤ t+u+b) :
    d x + d' y + ↑a ≤ d z + d' w + ↑b := by
  cases ex : d x with
  | bot => simp
  | coe r =>
  cases ey : d' y with
  | bot => simp
  | coe s =>
  obtain ⟨t, u, hz, hw, e⟩ := step (h.attain ex) (h'.attain ey)
  refine le_trans ?_ (add_le_add_left (add_le_add (h.lower hz) (h'.lower hw)) _)
  simp only [← WithBot.coe_add, WithBot.coe_le_coe]
  linarith

variable [TopologicalSpace X]

theorem usc (h : Relax cap d bias)
    (hc : IsClosed {p : X × ℝ | cap p.1 p.2})
    (hb : ∃ t, ∀ x y, cap x y → y ≤ t)
    (r : ℝ) : IsClosed {x | ↑r ≤ d x} := by
  obtain ⟨t, ht⟩ := hb
  let K := Set.Icc (r+bias) t
  let A := {p : X × K | cap p.1 p.2}
  have ha : IsClosed A :=
    hc.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have eq : {x | ↑r ≤ d x} = Prod.fst '' A := by
    ext x
    rw [Set.mem_ofPred_eq]
    constructor
    · cases e : d x with
      | bot => simp
      | coe u =>
        intro hu
        have hy := h.attain e
        exact ⟨(x, ⟨u+bias, add_le_add_left (WithBot.coe_le_coe.mp hu) _, ht _ _ hy⟩),hy,rfl⟩
    · rintro ⟨⟨x,y⟩,hy,rfl⟩
      exact le_trans (WithBot.coe_le_coe.mpr (le_sub_iff_add_le.mpr y.prop.1)) (h.lower hy)
  rw [eq]
  exact isClosedMap_fst_of_compactSpace A ha

end Relax

namespace Relax

variable [Bot X]

def bias (cap : X → ℝ → Prop) := sSup {t | cap ⊥ t}

open Classical in
def deg (cap : X → ℝ → Prop) (x : X) : WithBot ℝ :=
  if ∃ t, cap x t then ↑(sSup {t | cap x t} - bias cap) else ⊥

variable {cap : X → ℝ → Prop}

theorem deg_bot (h : cap ⊥ 0) : deg cap ⊥ = 0 := by
  simp [deg, show ∃ t, cap ⊥ t from ⟨_,h⟩, bias]

theorem relax_deg [TopologicalSpace X]
    (hc : IsClosed {p : X × ℝ | cap p.1 p.2})
    (hb : ∃ t, ∀ x y, cap x y → y ≤ t) :
    Relax cap (deg cap) (bias cap) := by
  obtain ⟨t, ht⟩ := hb
  have bd (x) : BddAbove {r | cap x r} := ⟨t, fun _ => ht x _⟩
  constructor
  · intro x r h
    rw [deg, ite_eq_left ⟨_,h⟩, WithBot.coe_le_coe]
    exact sub_le_sub_right (le_csSup (bd x) h) _
  · intro x r h
    rw [deg] at h
    split at h
    · rename_i hne
      rw [← WithBot.coe_eq_coe.mp h, sub_add_cancel]
      have cl : IsClosed {r | cap x r} := hc.preimage (continuous_const.prodMk continuous_id')
      exact cl.csSup_mem hne (bd x)
    · cases h

end Relax

end Conjectures.Bsd.ShaAvImpossibleV1



section
noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Obj

variable {C : Stage} {α β : Type 1} [AddCommGroup α] [AddCommGroup β]

namespace Drift

def Common (X : ℝ → C.Mark α) (U : AddSubgroup α) : Prop :=
  ∀ t, C.adm (X t) U

def Stable (X : ℝ → C.Mark α) (U : AddSubgroup α) : Prop :=
  ∀ t s, C.wt (X t) U = C.wt (X s) U

def Conserves (X : ℝ → C.Mark α) : Prop :=
  ∀ U, Common X U → Stable X U

variable {X : ℝ → C.Mark α} {Y : ℝ → C.Mark β} {U : AddSubgroup α}

theorem stable_bot (X : ℝ → C.Mark α) : Stable X ⊥ := by
  intro t s
  rw [C.wt_bot, C.wt_bot]

theorem stable_step (hY : Conserves Y) (f : α →+ β) (hf : ∀ t, f ∈ C.wire (X t) (Y t))
    (hu : Common X U)
    (step : ∀ W ≤ U, W ≤ f.ker → Common X W → Stable X W) : Stable X U := by
  have wk : Common X f.ker := fun t => C.adm_comap (hf t) (C.adm_bot _)
  have sk := step (U ⊓ f.ker) inf_le_left inf_le_right (fun t => C.adm_inf _ (hu t) (wk t))
  have sm := hY (U.map f) (fun t => C.adm_map (hf t) (hu t))
  intro t s
  rw [← C.wt_map (hf t) (hu t), ← C.wt_map (hf s) (hu s), sk t s, sm t s]

theorem stable_finish (h : ∀ x ∈ U, x = 0) : Stable X U := by
  rw [show U = ⊥ from le_bot_iff.mp (fun _ => h _)]
  exact stable_bot _

theorem conserves_inj (hY : Conserves Y) (f : α →+ β) (hf : ∀ t, f ∈ C.wire (X t) (Y t))
    (inj : Function.Injective f) : Conserves X := by
  intro U h
  apply stable_step hY f hf h
  intro W _ hw _
  exact stable_finish (fun x hx => inj ((AddMonoidHom.mem_ker.mp (hw hx)).trans (map_zero _).symm))

theorem conserves_surj (hX : Conserves X) (f : α →+ β) (hf : ∀ t, f ∈ C.wire (X t) (Y t))
    (surj : Function.Surjective f) : Conserves Y := by
  intro V hV t s
  have hU : Common X (V.comap f) := fun t => C.adm_comap (hf t) (hV t)
  have hk : Common X f.ker := fun t => C.adm_comap (hf t) (C.adm_bot _)
  have hW : Common X (V.comap f ⊓ f.ker) := fun t => C.adm_inf _ (hU t) (hk t)
  have e := C.wt_map (hf t) (hU t)
  rw [hX _ hW t s, hX _ hU t s, ← C.wt_map (hf s) (hU s)] at e
  rw [← V.map_comap_eq_self_of_surjective surj]
  exact add_right_cancel e

structure Mark (C : Stage) (α : Type 1) [AddCommGroup α] where
  look : ℝ → C.Mark α
  conserves : Conserves look

variable (x : Mark C α) (y : Mark C β)

def wire : AddSubgroup (α →+ β) :=
  { carrier := {f | ∀ t, f ∈ C.wire (x.look t) (y.look t)}, zero_mem' := fun _ => (C.wire ..).zero_mem, add_mem' := fun hf hg t => (C.wire ..).add_mem (hf t) (hg t), neg_mem' := fun hf t => (C.wire ..).neg_mem (hf t) }

theorem conserves_prod : Conserves (fun t => C.mp (x.look t) (y.look t)) := by
  intro U h
  apply stable_step x.conserves (AddMonoidHom.fst α β) (fun _ => C.wfst ..) h
  intro W _ hw h
  apply stable_step y.conserves (AddMonoidHom.snd α β) (fun _ => C.wsnd ..) h
  intro K le hk _
  exact stable_finish (fun z hz => Prod.ext (hw (le hz)) (hk hz))

theorem conserves_pi {ι : Type} [Finite ι] {A : ι → Type 1} [∀ i, AddCommGroup (A i)]
    (m : ∀ i, Mark C (A i)) :
    Conserves (fun t => C.mPi (fun i => (m i).look t)) := by
  let X (t : ℝ) := C.mPi (fun i => (m i).look t)
  classical
  have aux (d : Finset ι) : ∀ U, Common X U → (∀ z ∈ U, (∀ i ∈ d, z i = 0) → z = 0) →
      Stable X U := by
    induction d using Finset.induction_on with
    | empty => exact fun _ _ h => stable_finish (fun z hz => h z hz (by simp))
    | insert i d _ ih =>
      intro U hu h
      apply stable_step (m i).conserves (Pi.evalAddMonoidHom A i) (fun _ => C.weval ..) hu
      intro W le hw hW
      apply ih _ hW
      intro z hz g
      apply h z (le hz)
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hw hz
      · exact g j hj
  let := Fintype.ofFinite ι
  exact fun U hu => aux .univ U hu
    (fun _ _ h => funext (fun i => h i (Finset.mem_univ i)))

end Drift

open Drift in
def drift (C : Stage) : Stage where
  Mark := Drift.Mark C
  adm x U := Common x.look U
  wt x := C.wt (x.look 0)
  wire := Drift.wire
  mp x y := ⟨_, conserves_prod x y⟩
  mPi m := ⟨_, conserves_pi m⟩
  ms x U h := ⟨fun t => C.ms _ U (h t),
    conserves_inj x.conserves U.subtype (fun _ => C.wincl ..) Subtype.val_injective⟩
  mq x U h := ⟨fun t => C.mq _ U (h t),
    conserves_surj x.conserves (QuotientAddGroup.mk' U) (fun _ => C.wproj ..)
      (QuotientAddGroup.mk'_surjective _)⟩
  mt x e := ⟨fun t => C.mt (x.look t) e,
    conserves_surj x.conserves e (fun _ => C.wtrans ..) e.surjective⟩
  adm_bot _ _ := C.adm_bot _
  adm_top _ _ := C.adm_top _
  adm_inf _ _ _ h k t := C.adm_inf _ (h t) (k t)
  adm_sup _ _ _ h k t := C.adm_sup _ (h t) (k t)
  wt_bot _ := C.wt_bot _
  wt_mono _ _ _ h k := C.wt_mono _ (h 0) (k 0)
  wt_val _ _ _ h k := C.wt_val _ (h 0) (k 0)
  adm_map hf hu t := C.adm_map (hf t) (hu t)
  adm_comap hf hv t := C.adm_comap (hf t) (hv t)
  wt_map hf hu := C.wt_map (hf 0) (hu 0)
  wid _ := fun _ => C.wid _
  wcomp h k := fun t => C.wcomp (h t) (k t)
  wpair h k := fun t => C.wpair (h t) (k t)
  wfst _ _ := fun _ => C.wfst ..
  wsnd _ _ := fun _ => C.wsnd ..
  weval _ _ := fun _ => C.weval ..
  wincl _ _ _ := fun _ => C.wincl ..
  wproj _ _ _ := fun _ => C.wproj ..
  wtrans _ _ := fun _ => C.wtrans ..

namespace Drift

def tag (X : C.drift.Obj) : Drift.Mark C X := X.mark

def view (X : C.drift.Obj) (t : ℝ) : C.Obj := ⟨X, (tag X).look t⟩

theorem isCut {X : C.drift.Obj} {P : X → Prop} :
    X.IsCut P ↔ ∀ t, IsCut (view X t) P := by
  constructor
  · rintro ⟨U, h⟩ t
    exact ⟨⟨_, U.adm t⟩, h⟩
  · intro h
    obtain ⟨U, e⟩ := h 0
    exact ⟨⟨U.sg, fun t => ((h t).congr (fun x => (e x).symm)).adm⟩, e⟩

theorem isHom {X Y : C.drift.Obj} {f : X → Y} :
    IsHom X Y f ↔ ∀ t, IsHom (view X t) (view Y t) f :=
  isCut

def motion (C : Stage) : C.drift.Motion where
  unit := 1
  pos := one_pos
  Semi s X Y f := ∀ t, IsHom (view X (t+s)) (view Y t) f
  zero {X Y f} := by
    rw [isHom]
    exact forall_congr' (fun t => by rw [add_zero])
  comp {s t X Y Z f g} hf hg u := by
    rw [add_comm s t, ← add_assoc]
    exact (hg u).comp (hf _)
  tw s X := ⟨fun t => (tag X).look (t+s), fun U h _ _ =>
    (tag X).conserves U (fun t => by simpa using h (t-s)) _ _⟩
  push _ _ _ := IsHom.id _
  pull s X t := by
    change IsHom (view X (t+-s+s)) (view X t) _
    rw [neg_add_cancel_right]
    exact IsHom.id _
  tw_adm s X U := by
    change (∀ t, C.adm ((tag X).look (t+s)) U) ↔ ∀ t, C.adm ((tag X).look t) U
    exact ⟨fun h t => by simpa using h (t-s), fun h _ => h _⟩
  tw_wt _ X := (tag X).conserves ⊤ (fun _ => C.adm_top _) _ _

section
variable {ι : Type 1} {R : ι → C.Obj}

structure Code (R : ι → C.Obj) where
  idx : ℝ → ι
  step (t : ℝ) : R (idx 0) → R (idx t)

def Match (c : Code R) (X : C.drift.Obj) : Prop :=
  ∃ e : ∀ t, Stage.Obj.Iso (view X t) (R (c.idx t)), ∀ t (x : X), c.step t (e 0 x) = e t x

theorem hasCode (h : ∀ U, ∃ i, Nonempty (Stage.Obj.Iso (U) (R i))) (X : C.drift.Obj) :
    ∃ c : Code R, Match c X := by
  choose i hi using fun t => h (view X t)
  let e (t) := Classical.choice (hi t)
  refine ⟨⟨i, fun t z => e t ((e 0).symm z)⟩, e, fun t x => ?_⟩
  exact congrArg (fun z : X => e t z) ((e 0).symm_apply_apply x)

theorem iso_of_match {c : Code R} {X Y : C.drift.Obj}
    (hx : Match c X) (hy : Match c Y) : Nonempty (Stage.Obj.Iso (X) (Y)) := by
  obtain ⟨e, he⟩ := hx
  obtain ⟨f, hf⟩ := hy
  let g t := (e t).trans (f t).symm
  let a (t) (x : X) : Y := g t x
  have ha t x : f t (a t x) = e t x := (f t).apply_symm_apply _
  refine ⟨⟨⟨a 0, isHom.mpr (fun t => ?_)⟩, (g 0).injective, (g 0).surjective⟩⟩
  have : a 0 = a t := by
    funext x
    apply (f t).injective
    rw [ha t, ← hf, ha, he]
  rw [this]
  exact (g t).hom.isHom
end

theorem bounded [C.Bounded] : C.drift.Bounded := by
  obtain ⟨ι, R, h⟩ := Bounded.skeleton (C := C)
  refine ⟨{c : Code R // ∃ X, Match c X}, fun c => c.property.choose, fun X => ?_⟩
  obtain ⟨c, k⟩ := hasCode h X
  have hc : ∃ X, Match c X := ⟨X, k⟩
  exact ⟨⟨c, hc⟩, iso_of_match k hc.choose_spec⟩

end Conjectures.Bsd.ShaAvImpossibleV1.Stage.Drift



section
noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj.Hom

open Conjectures.Bsd.ShaAvImpossibleV1.AR

variable {C : Stage} {X Y Z W : C.Obj} {U : X.Cut} {V : Y.Cut}

theorem comp_zero (g : Stage.Obj.Hom (Y) (Z)) : g.comp (0 : Stage.Obj.Hom (X) (Y)) = 0 := Hom.ext fun _ => map_zero g

theorem zero_comp (f : Stage.Obj.Hom (X) (Y)) : (0 : Stage.Obj.Hom (Y) (Z)).comp f = 0 := rfl

theorem comp_add (g : Stage.Obj.Hom (Y) (Z)) (f f' : Stage.Obj.Hom (X) (Y)) :
    g.comp (f+f') = g.comp f + g.comp f' := Hom.ext fun x => map_add g (f x) (f' x)

theorem add_comp (g g' : Stage.Obj.Hom (Y) (Z)) (f : Stage.Obj.Hom (X) (Y)) :
    (g+g').comp f = g.comp f + g'.comp f := rfl

theorem comp_sum {ι : Type*} (g : Stage.Obj.Hom (Y) (Z)) (f : ι → Stage.Obj.Hom (X) (Y)) (s : Finset ι) :
    g.comp (∑ i ∈ s, f i) = ∑ i ∈ s, g.comp (f i) := Hom.ext fun x => by
      change g ((∑ i ∈ s, f i) x) = (∑ i ∈ s, g.comp (f i)) x
      rw [Hom.sum_apply, Hom.sum_apply, map_sum]; rfl

theorem sum_comp {ι : Type*} (g : ι → Stage.Obj.Hom (Y) (Z)) (s : Finset ι) (f : Stage.Obj.Hom (X) (Y)) :
    (∑ i ∈ s, g i).comp f = ∑ i ∈ s, (g i).comp f := Hom.ext fun x => by
      change (∑ i ∈ s, g i) (f x) = (∑ i ∈ s, (g i).comp f) x
      rw [Hom.sum_apply, Hom.sum_apply]; rfl

instance : Ring (Stage.Obj.Hom (X) (X)) where
  one := X.id
  mul := comp
  mul_assoc := assoc
  one_mul := id_comp
  mul_one := comp_id
  left_distrib := comp_add
  right_distrib := add_comp
  zero_mul := zero_comp
  mul_zero := comp_zero

theorem one_apply (x : X) : (1 : Stage.Obj.Hom (X) (X)) x = x := rfl

theorem mul_apply (f g : Stage.Obj.Hom (X) (X)) (x : X) : (f * g) x = f (g x) := rfl

theorem one_map (U : X.Cut) : (1 : Stage.Obj.Hom (X) (X)).map U = U := id_map _

theorem one_comap (U : X.Cut) : (1 : Stage.Obj.Hom (X) (X)).comap U = U := id_comap _

theorem mul_map (f g : Stage.Obj.Hom (X) (X)) (U) : (f * g).map U = f.map (g.map U) := comp_map ..

theorem mul_comap (f g : Stage.Obj.Hom (X) (X)) (U) : (f * g).comap U = g.comap (f.comap U) := comp_comap ..

theorem zero_map (U : X.Cut) : (0 : Stage.Obj.Hom (X) (Y)).map U = ⊥ :=
  le_bot_iff.mp (map_le.mpr fun _ _ => Cut.mem_bot.mpr rfl)

theorem zero_comap (V : Y.Cut) : (0 : Stage.Obj.Hom (X) (Y)).comap V = ⊤ :=
  top_le_iff.mp fun _ _ => V.zero_mem

theorem add_map_le {f g : Stage.Obj.Hom (X) (Y)} (hf : f.map U ≤ V) (hg : g.map U ≤ V) :
    (f+g).map U ≤ V :=
  map_le.mpr fun _ hx => V.add_mem (map_le.mp hf hx) (map_le.mp hg hx)

theorem neg_map (f : Stage.Obj.Hom (X) (Y)) (U) : (-f).map U = f.map U := by
  have h (f : Stage.Obj.Hom (X) (Y)) : (-f).map U ≤ f.map U :=
    map_le.mpr fun _ hx => (f.map U).neg_mem (f.map_mem hx)
  exact le_antisymm (h f) (by simpa using h (-f))

theorem sum_map_le {ι : Type*} {f : ι → Stage.Obj.Hom (X) (Y)} {s : Finset ι}
    (h : ∀ i ∈ s, (f i).map U ≤ V) : (∑ i ∈ s, f i).map U ≤ V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Hom.zero_map]
  | @insert i s hs ih =>
    rw [Finset.sum_insert hs]
    exact add_map_le (h _ (Finset.mem_insert_self ..))
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem map_le_range (f : Stage.Obj.Hom (X) (Y)) (U) : f.map U ≤ f.range := f.map_mono le_top

theorem ker_le_comap (f : Stage.Obj.Hom (X) (Y)) (V) : f.ker ≤ f.comap V := f.comap_mono bot_le

theorem map_iSup [C.Full] {ι : Sort*} (f : Stage.Obj.Hom (X) (Y)) (U : ι → X.Cut) :
    f.map (⨆ i, U i) = ⨆ i, f.map (U i) := f.gc.l_iSup

theorem comap_iInf [C.Full] {ι : Sort*} (f : Stage.Obj.Hom (X) (Y)) (V : ι → Y.Cut) :
    f.comap (⨅ i, V i) = ⨅ i, f.comap (V i) := f.gc.u_iInf

theorem len_map_le (f : Stage.Obj.Hom (X) (Y)) (U) : len (f.map U) ≤ len U := by
  rw [len_map, gap_eq]
  exact sub_le_self _ (Cut.len_nonneg _)

theorem len_grade (f : Stage.Obj.Hom (X) (Y)) (U V) :
    len (U ⊓ f.comap V) + len (f.map U ⊔ V) = len U + len V := by
  rw [← sub_eq_iff_eq_add, add_sub_assoc, ← gap_eq_sup, gap_map, gap_eq]
  exact add_sub_cancel _ _

theorem gap_map_le_map (f : Stage.Obj.Hom (X) (Y)) (U U') : gap (f.map U) (f.map U') ≤ gap U U' := by
  rw [gap_map]; exact gap_anti_right _ ((f.gc _ _).mp le_rfl)

theorem gap_comap_le_comap (f : Stage.Obj.Hom (X) (Y)) (V V') : gap (f.comap V) (f.comap V') ≤ gap V V' := by
  rw [← gap_map]; exact gap_mono_left ((f.gc _ _).mpr le_rfl) _

theorem len_map_eq_of_le {f : Stage.Obj.Hom (X) (Y)} {U U' : X.Cut} (h : len (f.map U) = len U)
    (hle : U' ≤ U) : len (f.map U') = len U' := by
  have hh := f.gap_map_le_map U U'
  rw [gap_of_ge (f.map_mono hle), gap_of_ge hle, h] at hh
  exact le_antisymm (f.len_map_le _) ((sub_le_sub_iff_left _).mp hh)

section
variable [C.Full]

theorem dist_map_le (f : Stage.Obj.Hom (X) (Y)) (U U') : dist (f.map U) (f.map U') ≤ dist U U' := by
  rw [dist_eq_d1, dist_eq_d1]
  exact add_le_add (f.gap_map_le_map ..) (f.gap_map_le_map ..)

theorem dist_comap_le (f : Stage.Obj.Hom (X) (Y)) (V V') : dist (f.comap V) (f.comap V') ≤ dist V V' := by
  rw [dist_eq_d1, dist_eq_d1]
  exact add_le_add (f.gap_comap_le_comap ..) (f.gap_comap_le_comap ..)

theorem lipschitz_map (f : Stage.Obj.Hom (X) (Y)) : LipschitzWith 1 f.map :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using f.dist_map_le x y

theorem lipschitz_comap (f : Stage.Obj.Hom (X) (Y)) : LipschitzWith 1 f.comap :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using f.dist_comap_le x y

theorem continuous_map (f : Stage.Obj.Hom (X) (Y)) : Continuous f.map :=
  f.lipschitz_map.continuous

theorem continuous_comap (f : Stage.Obj.Hom (X) (Y)) : Continuous f.comap :=
  f.lipschitz_comap.continuous

end

def Stable (f : Stage.Obj.Hom (X) (X)) (U : X.Cut) : Prop := f.map U ≤ U

namespace Stable

variable {f g : Stage.Obj.Hom (X) (X)} {U' : X.Cut}

theorem mem (h : f.Stable U) {x} (hx : x ∈ U) : f x ∈ U := map_le.mp h hx

theorem bot : f.Stable ⊥ := by simp [Stable, Hom.map_bot]
theorem top : f.Stable ⊤ := by simp [Stable]

theorem inf (h : f.Stable U) (h' : f.Stable U') : f.Stable (U ⊓ U') :=
  le_inf ((f.map_mono inf_le_left).trans h) ((f.map_mono inf_le_right).trans h')

theorem sup (h : f.Stable U) (h' : f.Stable U') : f.Stable (U ⊔ U') := by
  rw [Stable, map_sup]; exact sup_le_sup h h'

theorem iInf [C.Full] {ι : Sort*} {u : ι → X.Cut} (h : ∀ i, f.Stable (u i)) :
    f.Stable (⨅ i, u i) :=
  le_iInf fun i => (f.map_mono (iInf_le _ i)).trans (h i)

theorem iSup [C.Full] {ι : Sort*} {u : ι → X.Cut} (h : ∀ i, f.Stable (u i)) :
    f.Stable (⨆ i, u i) := by
  rw [Stable, map_iSup]; exact iSup_mono h

theorem zero : (0 : Stage.Obj.Hom (X) (X)).Stable U := by simp [Stable, Hom.zero_map]
theorem one : (1 : Stage.Obj.Hom (X) (X)).Stable U := by simp [Stable, Hom.one_map]

theorem neg (h : f.Stable U) : (-f).Stable U := by rwa [Stable, neg_map]

theorem add (h : f.Stable U) (h' : g.Stable U) : (f+g).Stable U := (
  (add_map_le h h'))

theorem sub (h : f.Stable U) (h' : g.Stable U) : (f-g).Stable U := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem mul (h : f.Stable U) (h' : g.Stable U) : (f*g).Stable U := by
  rw [Stable, mul_map]; exact (f.map_mono h').trans h

theorem sum {ι : Type*} {p : ι → Stage.Obj.Hom (X) (X)} {s : Finset ι}
    (h : ∀ i ∈ s, (p i).Stable U) : (∑ i ∈ s, p i).Stable U :=
  sum_map_le h

theorem map {g : Stage.Obj.Hom (Y) (Y)} {e : Stage.Obj.Hom (X) (Y)} (h : f.Stable U)
    (he : g.comp e = e.comp f) : g.Stable (e.map U) := by
  rw [Stable, ← comp_map, he, comp_map]
  exact e.map_mono h

theorem comap {g : Stage.Obj.Hom (Y) (Y)} {e : Stage.Obj.Hom (X) (Y)} (h : g.Stable V)
    (he : g.comp e = e.comp f) : f.Stable (e.comap V) := by
  rw [Stable, ← e.gc, ← comp_map, ← he, comp_map]
  exact (g.map_mono (e.gc.l_u_le _)).trans h

end Stable

theorem isClosed_stable [C.Full] (f : Stage.Obj.Hom (X) (X)) : IsClosed {U | f.Stable U} :=
  isClosed_le f.continuous_map continuous_id

variable {f g : Stage.Obj.Hom (X) (X)}

theorem len_add_map (hf : f*f = f) (hfg : f*g = 0) (hgf : g*f = 0)
    (h : f.Stable U) :
    len ((f+g).map U) = len (f.map U) + len (g.map U) := by
  rw [← f.rank, ← mul_map, mul_add, hf, hfg, add_zero]
  suffices (f+g).map U ⊓ f.ker = g.map U by rw [this]
  have hfg' : f.map (g.map U) = ⊥ := by rw [← mul_map, hfg, zero_map]
  apply le_antisymm
  · intro x hx
    obtain ⟨hx₁,hx₂⟩ := Cut.mem_inf.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx₁
    rw [mem_ker, ← mul_apply, mul_add, hf, hfg, add_zero] at hx₂
    rw [add_apply, hx₂, zero_add]
    exact g.map_mem hy
  · refine le_inf ?_ ((f.gc _ _).mp hfg'.le)
    have e : (f+g)*(1-f) = g := by rw [mul_sub, mul_one, add_mul, hf, hgf, add_zero, add_sub_cancel_left]
    calc
      g.map U = (f+g).map ((1-f).map U) := by rw [← mul_map, e]
      _ ≤ _ := (f+g).map_mono (Stable.one.sub h)

theorem map_eq_inf (hf : f*f = f) (h : f.Stable U) : f.map U = U ⊓ f.range := by
  refine le_antisymm (le_inf h (f.map_le_range _)) ?_
  intro x hx
  obtain ⟨y,rfl⟩ := mem_range.mp hx.2
  exact mem_map.mpr ⟨_,hx.1,by rw [← mul_apply, hf]⟩

theorem map_inf (hf : f*f = f) {U' : X.Cut} (h : f.Stable U) (h' : f.Stable U') :
    f.map (U ⊓ U') = f.map U ⊓ f.map U' := by
  rw [map_eq_inf hf h, map_eq_inf hf h', map_eq_inf hf (h.inf h')]
  rw [inf_assoc, inf_assoc, inf_left_comm f.range, inf_idem]

end Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj.Hom

namespace Conjectures.Bsd.ShaAvImpossibleV1

open Stage Obj Conjectures.Bsd.ShaAvImpossibleV1.AR
variable {C : Stage} {X : C.Obj} {ι : Type*}

structure Ortho (p : ι → Stage.Obj.Hom (X) (X)) : Prop where
  sq (i) : p i * p i = p i
  mul {i j} : i ≠ j → p i * p j = 0

namespace Ortho

variable {p : ι → Stage.Obj.Hom (X) (X)} (hp : Ortho p)
include hp

theorem commute (i j) : Commute (p i) (p j) := by
  by_cases h : i = j
  · rw [h]
  · exact (hp.mul h).trans (hp.mul (Ne.symm h)).symm

theorem len_sum_map {s : Finset ι} {U} (h : ∀ i ∈ s, (p i).Stable U) :
    len ((∑ i ∈ s, p i).map U) = ∑ i ∈ s, len ((p i).map U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Hom.zero_map, Cut.len_bot]
  | @insert i s hs ih =>
    rw [Finset.sum_insert hs, Finset.sum_insert hs, Hom.len_add_map (hp.sq i)]
    · rw [ih fun j hj => h _ (Finset.mem_insert_of_mem hj)]
    · change (p i).comp _ = _
      rw [Hom.comp_sum]
      exact Finset.sum_eq_zero fun j hj => hp.mul (by rintro rfl; contradiction)
    · change (∑ j ∈ s, p j).comp _ = _
      rw [Hom.sum_comp]
      exact Finset.sum_eq_zero fun j hj => hp.mul (by rintro rfl; contradiction)
    · exact h _ (Finset.mem_insert_self ..)

theorem stable_map (U) (i j) : (p i).Stable ((p j).map U) := by
  rw [Hom.Stable, ← Hom.mul_map]
  by_cases he : i = j
  · rw [he, hp.sq]
  · rw [hp.mul he, Hom.zero_map]
    exact bot_le

theorem map_iSup_map [C.Full] (U : ι → X.Cut) (i) :
    (p i).map (⨆ j, (p j).map (U j)) = (p i).map (U i) := by
  rw [Hom.map_iSup]
  apply le_antisymm
  · refine iSup_le fun j => ?_
    rw [← Hom.mul_map]
    by_cases he : i = j
    · rw [he, hp.sq]
    · rw [hp.mul he, Hom.zero_map]
      exact bot_le
  · apply le_iSup_of_le i
    rw [← Hom.mul_map, hp.sq]

variable [Fintype ι] (hp1 : ∑ i, p i = 1)
include hp1

theorem len_eq_sum {U} (h : ∀ i, (p i).Stable U) :
    len U = ∑ i, len ((p i).map U) := by
  rw [← hp.len_sum_map (fun i _ => h i), hp1, Hom.one_map]

theorem gap_eq_sum {U V} (hU : ∀ i, (p i).Stable U) (hV : ∀ i, (p i).Stable V) :
    gap U V = ∑ i, gap ((p i).map U) ((p i).map V) := by
  simp only [gap_eq_sup, Finset.sum_sub_distrib, ← Hom.map_sup]
  rw [← hp.len_eq_sum hp1 hV, ← hp.len_eq_sum hp1 (fun i => (hU i).sup (hV i))]

omit hp

theorem le_of_map_le {U V} (h : ∀ i, (p i).map U ≤ V) : U ≤ V := by
  simpa [hp1, Hom.one_map] using Hom.sum_map_le (s := Finset.univ) (fun i _ => h i)

theorem iSup_map [C.Full] {U} (h : ∀ i, (p i).Stable U) : (⨆ i, (p i).map U) = U :=
  le_antisymm (iSup_le h) (le_of_map_le hp1 fun i => le_iSup (fun i => (p i).map U) i)

end Ortho
end Conjectures.Bsd.ShaAvImpossibleV1



section
noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj

open Conjectures.Bsd.ShaAvImpossibleV1.AR

variable {C : Stage} {X Y Z : C.Obj}

namespace Cut

variable (D N : X.Cut)

def pre (U : (D.interval N).Cut) : X.Cut :=
  N.incl.map ((D.cls N).comap U)

def part (U : X.Cut) : (D.interval N).Cut :=
  (D.cls N).map (N.incl.comap U)

theorem mem_pre (U) {x} :
    x ∈ D.pre N U ↔ ∃ h : x ∈ N, D.cls N ⟨x,h⟩ ∈ U := by
  rw [pre, Hom.mem_map]
  exact ⟨by rintro ⟨⟨_,h⟩,hx,rfl⟩; exact ⟨h,hx⟩,
    fun ⟨h,hx⟩ => ⟨_,hx,rfl⟩⟩

theorem pre_le (U) : D.pre N U ≤ N :=
  (N.incl.map_le_range _).trans N.range_incl.le

theorem incl_mem_pre (U) (x : N.sub) :
    N.incl x ∈ D.pre N U ↔ D.cls N x ∈ U := by
  rw [mem_pre]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2,h⟩⟩

theorem pre_top : D.pre N ⊤ = N := by simp [pre, Hom.comap_top, Hom.map_top, Cut.range_incl]

theorem pre_bot : D.pre N ⊥ = N ⊓ D := Cut.ext fun x => by
  rw [mem_pre, Cut.mem_inf]
  exact ⟨fun ⟨hx, h⟩ => ⟨hx, (Cut.cls_eq_zero (D := D) (N := N) (x := ⟨x, hx⟩)).mp (Cut.mem_bot.mp h)⟩,
         fun ⟨hx, hd⟩ => ⟨hx, Cut.mem_bot.mpr ((Cut.cls_eq_zero (D := D) (N := N) (x := ⟨x, hx⟩)).mpr hd)⟩⟩

theorem pre_mono : Monotone (D.pre N) :=
  N.incl.map_mono.comp (D.cls N).comap_mono

theorem part_mono : Monotone (D.part N) :=
  (D.cls N).map_mono.comp N.incl.comap_mono

theorem inf_le_pre (U) : N ⊓ D ≤ D.pre N U := by rw [← pre_bot]; exact D.pre_mono N bot_le

theorem le_pre (h : D ≤ N) (U) : D ≤ D.pre N U := by
  simpa [inf_eq_right.mpr h] using D.inf_le_pre N U

theorem part_pre (U) : D.part N (D.pre N U) = U := by
  rw [part, pre, Hom.comap_map_of_injective N.incl_injective,
    Hom.map_comap_of_surjective (D.cls_surjective N)]

theorem pre_le_pre (U V) : D.pre N U ≤ D.pre N V ↔ U ≤ V :=
  ⟨fun h => by simpa [part_pre] using D.part_mono N h, fun h => D.pre_mono N h⟩

theorem pre_injective : Function.Injective (D.pre N) :=
  Function.LeftInverse.injective (D.part_pre N)

theorem pre_part (U) : D.pre N (D.part N U) = N ⊓ D ⊔ (N ⊓ U) := by
  rw [pre, part, Hom.comap_map, Hom.map_sup, Hom.map_comap, range_incl]
  rw [← D.pre_bot N]
  rfl

theorem pre_part_of_le {U} (hd : D ≤ U) (hn : U ≤ N) :
    D.pre N (D.part N U) = U := by
  rw [pre_part, inf_eq_right.mpr hn, sup_eq_right.mpr (inf_le_right.trans hd)]

theorem part_le (U V) : D.part N U ≤ V ↔ N ⊓ U ≤ D.pre N V := by
  rw [← D.pre_le_pre N, pre_part, sup_le_iff, and_iff_right (D.inf_le_pre ..)]

theorem pre_inf (U V) : D.pre N (U ⊓ V) = D.pre N U ⊓ D.pre N V := by
  apply le_antisymm (le_inf (D.pre_mono N inf_le_left) (D.pre_mono N inf_le_right))
  intro x hx
  obtain ⟨hx,hy⟩ := mem_inf.mp hx
  obtain ⟨h,hx⟩ := (D.mem_pre N _).mp hx
  obtain ⟨_,hy⟩ := (D.mem_pre N _).mp hy
  exact (D.mem_pre N _).mpr ⟨h,hx,hy⟩

theorem pre_sup (U V) : D.pre N (U ⊔ V) = D.pre N U ⊔ D.pre N V := by
  have h : (D.cls N).comap (U ⊔ V) = (D.cls N).comap U ⊔ (D.cls N).comap V := by
    rw [← Hom.comap_sup_map, Hom.map_comap_of_surjective (D.cls_surjective N)]
  rw [pre, pre, pre, h, Hom.map_sup]

theorem len_pre (U) : len (D.pre N U) = len U + len (N ⊓ D) := by
  rw [← D.pre_bot N, pre, pre, len_incl_map, len_incl_map,
    ← (D.cls N).rank, Hom.map_comap_of_surjective (D.cls_surjective N),
    inf_eq_right.mpr ((D.cls N).ker_le_comap _)]
  rfl

theorem gap_pre (U V) : gap (D.pre N U) (D.pre N V) = gap U V := by
  rw [gap_eq, ← pre_inf, len_pre, len_pre, add_sub_add_right_eq_sub, gap_eq]

theorem len_part (U) : len (D.part N U) = gap (N ⊓ U) D := by
  have h := D.gap_pre N (D.part N U) ⊥
  rw [gap_eq (D.part ..), inf_bot_eq, len_bot, sub_zero, pre_part, pre_bot, gap_sup'] at h
  rw [← h, gap_eq, gap_eq, inf_assoc, inf_left_comm U, ← inf_assoc, inf_idem, ← inf_assoc]

theorem dist_pre [C.Full] (U V) : dist (D.pre N U) (D.pre N V) = dist U V := by
  simp only [dist_eq_d1, d1_eq, gap_pre]

theorem continuous_pre [C.Full] : Continuous (D.pre N) :=
  N.incl.continuous_map.comp (D.cls N).continuous_comap

theorem continuous_part [C.Full] : Continuous (D.part N) :=
  (D.cls N).continuous_map.comp N.incl.continuous_comap

end Cut

namespace Hom

variable (f : Stage.Obj.Hom (X) (Y)) (D N : X.Cut) (E M : Y.Cut)
variable (hd : f.map D ≤ E) (hn : f.map N ≤ M)

theorem pre_comap (V) :
    D.pre N ((f.intervalMap D N E M hd hn).comap V) =
      N ⊓ f.comap (E.pre M V) := Cut.ext fun x => by
  rw [Cut.mem_pre, Cut.mem_inf, mem_comap]
  by_cases hx : x ∈ N
  · rw [exists_prop_of_true hx, and_iff_right hx, mem_comap, intervalMap_cls]
    exact (E.incl_mem_pre M V (f.subMap N M hn ⟨x,hx⟩)).symm
  · exact iff_of_false (fun ⟨h,_⟩ => hx h) (fun h => hx h.1)

theorem interval_map_le (U V) :
    (f.intervalMap D N E M hd hn).map U ≤ V ↔ f.map (D.pre N U) ≤ E.pre M V := by
  rw [gc (f.intervalMap ..), ← D.pre_le_pre N, pre_comap,
    le_inf_iff, and_iff_right (D.pre_le ..), ← f.gc]

theorem interval_map (U) :
    (f.intervalMap D N E M hd hn).map U = E.part M (f.map (D.pre N U)) := by
  apply eq_of_forall_ge_iff
  intro V
  rw [interval_map_le, Cut.part_le, inf_eq_right.mpr ((f.map_mono (D.pre_le ..)).trans hn)]

theorem pre_map (U) :
    E.pre M ((f.intervalMap D N E M hd hn).map U) =
      M ⊓ E ⊔ f.map (D.pre N U) := by
  rw [interval_map, Cut.pre_part, inf_eq_right.mpr ((f.map_mono (D.pre_le ..)).trans hn)]

theorem pre_ker :
    D.pre N (f.intervalMap D N E M hd hn).ker = N ⊓ f.comap E := by
  rw [ker, pre_comap, Cut.pre_bot, comap_inf, ← inf_assoc, inf_eq_left.mpr ((f.gc ..).mp hn)]

theorem pre_range :
    E.pre M (f.intervalMap D N E M hd hn).range = M ⊓ E ⊔ f.map N := by
  rw [range, pre_map, Cut.pre_top]

theorem len_interval_map (U) :
    len ((f.intervalMap D N E M hd hn).map U) = gap (f.map (D.pre N U)) E := by
  rw [interval_map, Cut.len_part, inf_eq_right.mpr ((f.map_mono (D.pre_le ..)).trans hn)]

theorem len_interval_range :
    len (f.intervalMap D N E M hd hn).range = gap (f.map N) E := by
  rw [range, len_interval_map, Cut.pre_top]

theorem pre_grade (U V) :
    let f' := f.intervalMap D N E M hd hn
    D.pre N (U ⊓ f'.comap V) = D.pre N U ⊓ f.comap (E.pre M V) ∧
      E.pre M (f'.map U ⊔ V) = f.map (D.pre N U) ⊔ E.pre M V := by
  constructor
  · rw [Cut.pre_inf, pre_comap, ← inf_assoc, inf_eq_left.mpr (D.pre_le ..)]
  · rw [Cut.pre_sup, pre_map, sup_comm (_ ⊓ _), sup_assoc,
      sup_eq_right.mpr (E.inf_le_pre ..)]

theorem ext_interval {g h : Stage.Obj.Hom (D.interval N) (Y)}
    (he : ∀ x, g (D.cls N x) = h (D.cls N x)) : g = h :=
  ext fun x => by obtain ⟨x,rfl⟩ := D.cls_surjective N x; exact he x

variable {f D N E M}

theorem intervalMap_comp {F L : Z.Cut} {g : Stage.Obj.Hom (Y) (Z)}
    (he : g.map E ≤ F) (hm : g.map M ≤ L) :
    (g.intervalMap E M F L he hm).comp (f.intervalMap D N E M hd hn) =
      (g.comp f).intervalMap D N F L
        (by rw [comp_map]; exact (g.map_mono hd).trans he)
        (by rw [comp_map]; exact (g.map_mono hn).trans hm) := by
  apply ext_interval; intro; rfl

theorem intervalMap_id (D N : X.Cut) :
    X.id.intervalMap D N D N (by simp [Hom.id_map]) (by simp [Hom.id_map]) = (D.interval N).id := by
  apply ext_interval; intro; rfl

theorem intervalMap_one (D N : X.Cut) :
    (1 : Stage.Obj.Hom (X) (X)).intervalMap D N D N (by simp [Hom.one_map]) (by simp [Hom.one_map]) = 1 := intervalMap_id D N

theorem intervalMap_zero (D N : X.Cut) (E M : Y.Cut) :
    (0 : Stage.Obj.Hom (X) (Y)).intervalMap D N E M (by simp [Hom.zero_map]) (by simp [Hom.zero_map]) = 0 := by
  apply ext_interval; intro
  rw [zero_apply, intervalMap_cls, Cut.cls_eq_zero, incl_subMap, zero_apply]
  exact E.zero_mem

theorem intervalMap_add {g : Stage.Obj.Hom (X) (Y)} (hd' : g.map D ≤ E) (hn' : g.map N ≤ M) :
    (f+g).intervalMap D N E M (add_map_le hd hd') (add_map_le hn hn') =
      f.intervalMap D N E M hd hn + g.intervalMap D N E M hd' hn' := by
  apply ext_interval; intro
  rw [add_apply, intervalMap_cls, intervalMap_cls, intervalMap_cls, ← map_add]
  rfl

end Hom
end Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1.StagePortal.Link
open Stage Stage.Obj

private theorem hom_map_add {C : Stage} {X Y : C.Obj} (f : Stage.Obj.Hom X Y) (a b : X) :
    f (a + b) = f a + f b :=
  Hom.mem_graph.mp (f.graph.add_mem (f.graph_mem a) (f.graph_mem b))

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage} {P : StagePortal s C D}
variable {X Y Z : ObFam C} {x y z : D.Obj}
variable (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)

theorem map_from_relink (e : Stage.Obj.Iso (x) (z)) (f : X.Arrow Y) :
    ((l.relink e).map m f).comp e.hom = l.map m f := by
  rw [← l.map_relink e, ← map_comp]
  rfl

theorem map_from_relink_apply (e : Stage.Obj.Iso (x) (z)) (f : X.Arrow Y) (a) :
    (l.relink e).map m f (e a) = l.map m f a :=
  DFunLike.congr_fun (l.map_from_relink m e f) a

theorem exists_prod :
    ∃ k : P.Link (fun i => Stage.Obj.prod (X i) (Y i)) (Stage.Obj.prod (x) (y)),
      k.map l (fun i => (X i).fst (Y i)) = x.fst y ∧
      k.map m (fun i => (X i).snd (Y i)) = x.snd y := by
  have hb : s.Fits (fun i => Stage.Obj.prod (X i) (Y i)) :=
    (l.bound.add m.bound).congr fun i => (vol_prod (X i) (Y i)).symm
  obtain ⟨z, ⟨n⟩⟩ := P.has hb
  let a := n.map l (fun i => (X i).fst (Y i))
  let b := n.map m (fun i => (X i).snd (Y i))
  have hi : Function.Injective (a.prod b) := by
    rw [← Hom.ker_eq_bot, show (a.prod b).ker = a.ker ⊓ b.ker from
      Cut.ext fun _ => Prod.ext_iff]
    unfold a b
    rw [← cut_ker, ← cut_ker, ← cut_inf, ← n.cut_bot]
    exact congrArg _ (funext fun _ => Cut.ext fun _ => by
      rw [Cut.mem_bot, Prod.ext_iff]; rfl)
  have hj : Function.Surjective (a.prod b) := by
    rintro ⟨u,v⟩
    refine ⟨l.map n (fun i => (X i).inl (Y i)) u +
      m.map n (fun i => (X i).inr (Y i)) v, Prod.ext ?_ ?_⟩
    · change (n.map l fun i => (X i).fst (Y i)) ((l.map n fun i => (X i).inl (Y i)) u + (m.map n fun i => (X i).inr (Y i)) v) = u
      rw [hom_map_add, ← map_comp_apply, ← map_comp_apply]
      change l.map l (fun i => (X i).id) u + m.map l (fun _ => 0) v = u
      simp [map_id, map_zero, Obj.id_apply, Hom.zero_apply]
    · change (n.map m fun i => (X i).snd (Y i)) ((l.map n fun i => (X i).inl (Y i)) u + (m.map n fun i => (X i).inr (Y i)) v) = v
      rw [hom_map_add, ← map_comp_apply, ← map_comp_apply]
      change l.map m (fun _ => 0) u + m.map m (fun i => (Y i).id) v = v
      simp [map_id, map_zero, Obj.id_apply, Hom.zero_apply]
  let e : Stage.Obj.Iso (z) ((Stage.Obj.prod (x) (y))) := ⟨a.prod b, hi, hj⟩
  refine ⟨n.relink e, ?_, ?_⟩
  all_goals
    apply Hom.ext; intro uv
    obtain ⟨w,rfl⟩ := e.surjective uv
    rw [map_from_relink_apply]
    rfl

def prod : P.Link (fun i => Stage.Obj.prod (X i) (Y i)) (Stage.Obj.prod (x) (y)) :=
  (l.exists_prod m).choose

theorem map_fst : (l.prod m).map l (fun i => (X i).fst (Y i)) = x.fst y :=
  (l.exists_prod m).choose_spec.1

theorem map_snd : (l.prod m).map m (fun i => (X i).snd (Y i)) = x.snd y :=
  (l.exists_prod m).choose_spec.2

theorem map_prod (f : X.Arrow Y) (g : X.Arrow Z) :
    l.map (m.prod n) (fun i => (f i).prod (g i)) = (l.map m f).prod (l.map n g) := Hom.ext fun a => by
  refine Prod.ext ?_ ?_
  · change y.fst z _ = _
    rw [← m.map_fst n, ← map_comp_apply]; rfl
  · change y.snd z _ = _
    rw [← m.map_snd n, ← map_comp_apply]; rfl

theorem map_inl : l.map (l.prod m) (fun i => (X i).inl (Y i)) = x.inl y := by
  unfold inl
  rw [map_prod, map_id, map_zero]

theorem map_inr : m.map (l.prod m) (fun i => (X i).inr (Y i)) = x.inr y := by
  unfold inr
  rw [map_prod, map_zero, map_id]

theorem map_prodMap {W : ObFam C} {w : D.Obj} (k : P.Link W w)
    (f : X.Arrow Z) (g : Y.Arrow W) :
    (l.prod m).map (n.prod k) (fun i => (f i).prodMap (g i)) =
      (l.map n f).prodMap (m.map k g) := by
  unfold Hom.prodMap
  rw [map_prod, (l.prod m).map_comp l, (l.prod m).map_comp m, map_fst, map_snd]

theorem cut_prod (U : X.Cuts) (V : Y.Cuts) :
    (l.prod m).cut (fun i => (U i).prod (V i)) = (l.cut U).prod (m.cut V) := by
  unfold Cut.prod
  rw [cut_inf, (l.prod m).cut_comap l, (l.prod m).cut_comap m, map_fst, map_snd]

private theorem graph_range {C : Stage} {x y : C.Obj} (f : Stage.Obj.Hom (x) (y)) :
    f.graph = (x.id.prod f).range := Cut.ext fun ⟨a,b⟩ => by
  rw [Hom.mem_range]
  change f a = b ↔ ∃ c, (c, f c) = (a,b)
  simp

theorem cut_graph (f : X.Arrow Y) :
    (l.prod m).cut (fun i => (f i).graph) = (l.map m f).graph := by
  simp_rw [graph_range]
  rw [l.cut_range, map_prod, map_id]

end Conjectures.Bsd.ShaAvImpossibleV1.StagePortal.Link



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj

namespace Stage.Obj.Hom
variable {C : Stage} {X Y Z : C.Obj}

theorem exists_iso_of_range_eq {f : Stage.Obj.Hom (X) (Z)} {g : Stage.Obj.Hom (Y) (Z)}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (h : f.range = g.range) :
    ∃ e : Stage.Obj.Iso (X) (Y), ∀ x, g (e x) = f x := by
  choose e he using (show ∀ x, ∃ y, g y = f x from
    fun x => mem_range.mp (h.le (mem_range.mpr ⟨x, rfl⟩)))
  have k : IsHom X Y e := by
    apply IsHom.of_comp_injective g hg
    simpa only [he] using f.isHom
  have hi : Function.Injective e := fun x y r =>
    hf (by rw [← he, ← he, r])
  have hs : Function.Surjective e := by
    intro y
    obtain ⟨x, hx⟩ := mem_range.mp (h.ge (mem_range.mpr ⟨y, rfl⟩))
    exact ⟨x, hg ((he x).trans hx)⟩
  exact ⟨⟨⟨e, k⟩, hi, hs⟩, he⟩

theorem exists_iso_of_ker_eq {f : Stage.Obj.Hom (Z) (X)} {g : Stage.Obj.Hom (Z) (Y)}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : f.ker = g.ker) :
    ∃ e : Stage.Obj.Iso (X) (Y), ∀ z, e (f z) = g z := by
  have ih (z w) : f z = f w ↔ g z = g w := by
    rw [← sub_eq_zero, ← map_sub, ← mem_ker, h, mem_ker, map_sub, sub_eq_zero]
  choose r hr using (show Function.Surjective f from hf)
  let e := fun x => g (r x)
  have he (z) : e (f z) = g z := (ih ..).mp (hr _)
  have k : IsHom X Y e := by
    apply IsHom.of_comp_surjective f hf
    simpa only [he] using g.isHom
  have hi : Function.Injective e := fun x y h => by
    rw [← hr x, ← hr y, ih]
    exact h
  have hs : Function.Surjective e := by
    intro y
    obtain ⟨z, rfl⟩ := hg y
    exact ⟨_, he z⟩
  exact ⟨⟨⟨e, k⟩, hi, hs⟩, he⟩

end Stage.Obj.Hom

namespace StagePortal.Link

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage} [D.Strict]
variable {P : StagePortal s C D} {X Y : ObFam C} {x y : D.Obj}

theorem over_epi (l : P.Link X x) (f : X.Arrow Y) (g : Stage.Obj.Hom (x) (y))
    (hf : ∀ᶠ i in s.filter, Function.Surjective (f i))
    (hg : Function.Surjective g)
    (h : l.cut (fun i => (f i).ker) = g.ker) :
    ∃ m : P.Link Y y, l.map m f = g := by
  have b : s.Fits Y := by
    apply (l.bound.sub (l.reads_len (fun i => (f i).ker)).bound).congr'
    filter_upwards [hf] with i hi
    symm
    have h := (f i).len_map ⊤
    rw [Hom.map_top, Hom.range_eq_top.mpr hi, gap_eq, top_inf_eq, Obj.len_top, Obj.len_top] at h
    exact h
  obtain ⟨_, ⟨m⟩⟩ := P.has b
  obtain ⟨e, he⟩ := Hom.exists_iso_of_ker_eq (l.surjective' m hf) hg
    (by rw [← l.cut_ker, h])
  refine ⟨m.relink e, ?_⟩
  rw [relink_map]
  exact Hom.ext he

theorem over_mono (m : P.Link Y y) (f : X.Arrow Y) (g : Stage.Obj.Hom (x) (y))
    (hf : ∀ᶠ i in s.filter, Function.Injective (f i))
    (hg : Function.Injective g)
    (h : m.cut (fun i => (f i).range) = g.range) :
    ∃ l : P.Link X x, l.map m f = g := by
  have b : s.Fits X := by
    apply (m.reads_len (fun i => (f i).range)).bound.congr'
    filter_upwards [hf] with i hi
    have h := Hom.len_map_of_injective hi ⊤
    rw [Hom.map_top, Obj.len_top] at h
    exact h
  obtain ⟨_, ⟨l⟩⟩ := P.has b
  obtain ⟨e, he⟩ := Hom.exists_iso_of_range_eq (l.injective' m hf) hg
    (by rw [← l.cut_range, h])
  refine ⟨l.relink e, Hom.ext fun a => ?_⟩
  obtain ⟨a, rfl⟩ := e.surjective a
  rw [map_from_relink_apply, he]

omit [D.Strict] in
theorem ext_epi (l : P.Link X x) {m m' : P.Link Y y} (f : X.Arrow Y)
    (hf : Function.Surjective (l.map m f)) (h : l.map m f = l.map m' f) : m = m' := by
  apply Link.ext
  apply Hom.ext; intro b
  obtain ⟨a, rfl⟩ := hf b
  rw [← l.map_comp_apply, Obj.id_apply, h]
  rfl

omit [D.Strict] in
theorem ext_mono (m : P.Link Y y) {l l' : P.Link X x} (f : X.Arrow Y)
    (hf : Function.Injective (l'.map m f)) (h : l.map m f = l'.map m f) : l = l' := by
  apply Link.ext
  apply Hom.ext; intro a
  apply hf
  rw [← l.map_comp_apply, Obj.id_apply, ← h]
  rfl

end StagePortal.Link
end Conjectures.Bsd.ShaAvImpossibleV1



section
noncomputable section

open Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj

structure Tower {H : Stage} (M : H.Motion) where
  α : Type 1
  [group : AddCommGroup α]
  suf : ℝ → AddSubgroup α
  run : ℝ → α →+ α
  anti : Antitone suf
  cover (x) : ∃ a, x ∈ suf a
  sep (x) : (∀ a, x ∈ suf a) → x = 0
  complete (x : ℕ → α) : (∀ n : ℕ, x (n+1) - x n ∈ suf n) →
    ∃ y, ∀ n : ℕ, y - x n ∈ suf n
  run_zero (x) : run 0 x = x
  run_add (s t x) : run (s+t) x = run t (run s x)
  run_mem (s) {x a} : x ∈ suf a → run s x ∈ suf (a+s)

  bar : ℝ → ℝ → H.Obj
  see (a b) : suf a →+ bar a b
  surj (a b) : Function.Surjective (see a b)
  see_eq_zero {a b} (x : suf a) : see a b x = 0 ↔ x.val ∈ suf b

  trim_ex {a b c d} (ha : c ≤ a) (hb : d ≤ b) :
    ∃ f : Stage.Obj.Hom (bar a b) (bar c d), ∀ x : suf a,
      f (see a b x) = see c d ⟨x, anti ha x.property⟩
  slide_ex (s a b) :
    ∃ f, M.Semi s (bar a b) (bar (a+s) (b+s)) f ∧
      ∀ x : suf a, f (see a b x) = see _ _ ⟨_, run_mem s x.property⟩

instance {H : Stage} {M : H.Motion} (T : Tower M) : AddCommGroup T.α := T.group

namespace Tower

variable {H : Stage} {M : H.Motion} (T : Tower M) {a b c d : ℝ}

instance : CoeSort (Tower M) (Type 1) := ⟨Tower.α⟩

def roll (s : ℝ) : T ≃+ T where
  __ := T.run s
  toFun := T.run s
  invFun := T.run (-s)
  left_inv x := by rw [← run_add, add_neg_cancel, run_zero]
  right_inv x := by rw [← run_add, neg_add_cancel, run_zero]

theorem run_eq (s) (x : T) : T.run s x = T.roll s x := rfl

theorem roll_zero (x : T) : T.roll 0 x = x := T.run_zero _
theorem roll_roll (s t) (x : T) : T.roll t (T.roll s x) = T.roll (s+t) x :=
  (T.run_add ..).symm

theorem roll_mem (s) {x : T} (h : x ∈ T.suf a) : T.roll s x ∈ T.suf (a+s) :=
  T.run_mem _ h

theorem roll_mem_iff (s) {x : T} :
    T.roll s x ∈ T.suf (a+s) ↔ x ∈ T.suf a :=
  ⟨fun h => by simpa [roll_roll, roll_zero] using T.roll_mem (-s) h, T.roll_mem s⟩

def rank : ℝ := (T.bar 0 1).vol / M.unit
theorem rank_nonneg : 0 ≤ T.rank := div_nonneg (vol_nonneg _) M.pos.le


theorem see_eq_see (x y : T.suf a) :
    T.see a b x = T.see a b y ↔ x.val - y.val ∈ T.suf b := by
  rw [← sub_eq_zero, ← map_sub, see_eq_zero]; rfl

def trim (ha : c ≤ a) (hb : d ≤ b) : Stage.Obj.Hom (T.bar a b) (T.bar c d) :=
  (T.trim_ex ha hb).choose

theorem trim_see (ha : c ≤ a) (hb : d ≤ b) (x : T.suf a) :
    T.trim ha hb (T.see a b x) = T.see c d ⟨x, T.anti ha x.property⟩ :=
  (T.trim_ex ha hb).choose_spec x

def slide (s a b) : T.bar a b → T.bar (a+s) (b+s) :=
  (T.slide_ex s a b).choose

theorem semi_slide (s a b) : M.Semi s _ _ (T.slide s a b) :=
  (T.slide_ex s a b).choose_spec.1

theorem slide_see (s) (x : T.suf a) :
    T.slide s a b (T.see a b x) = T.see _ _ ⟨_, T.roll_mem s x.property⟩ :=
  (T.slide_ex s a b).choose_spec.2 x

end Conjectures.Bsd.ShaAvImpossibleV1.Tower



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj
namespace Tower

variable {H : Stage} {M : H.Motion} {T S : Tower M}

def Safe (T S : Tower M) (f : T → S) : Prop :=
  ∀ a, ∀ᶠ c in atBot, ∀ d, ∀ᶠ b in atTop,
    ∃ g : Stage.Obj.Hom (T.bar a b) (S.bar c d), ∀ x : T.suf a,
      ∃ h, g (T.see a b x) = S.see c d ⟨f x,h⟩

structure Hom (T S : Tower M) where
  toAdd : T →+ S
  rolls (s) (x) : toAdd (T.roll s x) = S.roll s (toAdd x)
  safe : Safe T S toAdd


variable {R : Tower M}

namespace Safe

theorem aligned {f : T → S} (h : ∀ a b,
    ∃ g : Stage.Obj.Hom (T.bar a b) (S.bar a b), ∀ x : T.suf a,
      ∃ h, g (T.see a b x) = S.see a b ⟨f x,h⟩) : Safe T S f := by
  intro a
  filter_upwards [eventually_le_atBot a] with c hc d
  filter_upwards [eventually_ge_atTop d] with b hb
  obtain ⟨g,hg⟩ := h a b
  refine ⟨(S.trim hc hb).comp g, fun x => ?_⟩
  obtain ⟨k,e⟩ := hg x
  exact ⟨S.anti hc k, by rw [Obj.Hom.comp_apply,e,trim_see]⟩

theorem comp {f g} (hg : Safe S R g) (hf : Safe T S f) :
    Safe T R (fun x => g (f x)) := by
  intro a
  obtain ⟨a',ha⟩ := (hf a).exists
  filter_upwards [hg a'] with c hc d
  obtain ⟨b',G,hG⟩ := (hc d).exists
  filter_upwards [ha b'] with b hb
  obtain ⟨F,hF⟩ := hb
  refine ⟨G.comp F, fun x => ?_⟩
  obtain ⟨hy,e⟩ := hF x
  simpa only [Obj.Hom.comp_apply, e] using hG ⟨_,hy⟩

theorem zero : Safe T S (fun _ => 0) := aligned fun a b =>
  ⟨0, fun _ => ⟨(S.suf a).zero_mem, (map_zero (S.see a b)).symm⟩⟩

theorem sub {f g} (hf : Safe T S f) (hg : Safe T S g) :
    Safe T S (fun x => f x - g x) := by
  intro a
  filter_upwards [hf a,hg a] with c u v d
  filter_upwards [u d,v d] with b u v
  obtain ⟨F,hF⟩ := u
  obtain ⟨G,hG⟩ := v
  refine ⟨F-G, fun x => ?_⟩
  obtain ⟨hy,e⟩ := hF x
  obtain ⟨hz,e'⟩ := hG x
  refine ⟨(S.suf _).sub_mem hy hz, ?_⟩
  rw [Obj.Hom.sub_apply,e,e',← map_sub]; rfl

end Safe

namespace Hom

instance : FunLike (Tower.Hom (T) (S)) T S := ⟨fun f => f.toAdd, by
  rintro ⟨u,_⟩ ⟨v,_⟩ h
  cases DFunLike.coe_injective (F := T →+ S) h
  rfl⟩

instance : AddMonoidHomClass (Tower.Hom (T) (S)) T S where
  map_zero f := map_zero f.toAdd
  map_add f := map_add f.toAdd

theorem ext {f g : Tower.Hom (T) (S)} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

theorem toAdd_apply (f : Tower.Hom (T) (S)) (x : T) : f.toAdd x = f x := rfl

theorem map_roll (f : Tower.Hom (T) (S)) (s) (x : T) :
    f (T.roll s x) = S.roll s (f x) := f.rolls ..

instance : Zero (Tower.Hom (T) (S)) := ⟨⟨0, by intro s x; simp, Safe.zero⟩⟩
instance : Sub (Tower.Hom (T) (S)) := ⟨fun f g => ⟨f.toAdd - g.toAdd, fun s x => by simp [f.rolls, g.rolls], f.safe.sub g.safe⟩⟩
instance : Neg (Tower.Hom (T) (S)) := ⟨fun f => ⟨-f.toAdd, fun s x => by simp [f.rolls], by
  change Safe T S (fun x => -f.toAdd x)
  simpa only [zero_sub] using Safe.zero.sub f.safe⟩⟩
instance : Add (Tower.Hom (T) (S)) := ⟨fun f g => ⟨f.toAdd + g.toAdd, fun s x => by simp [f.rolls, g.rolls], by
  change Safe T S (fun x => f.toAdd x + g.toAdd x)
  simpa only [zero_sub,sub_neg_eq_add] using f.safe.sub (Safe.zero.sub g.safe)⟩⟩
theorem zero_apply (x : T) : (0 : Tower.Hom (T) (S)) x = 0 := rfl
theorem add_apply (f g : Tower.Hom (T) (S)) (x : T) : (f + g) x = f x + g x := rfl
theorem neg_apply (f : Tower.Hom (T) (S)) (x : T) : (-f) x = -(f x) := rfl
theorem sub_apply (f g : Tower.Hom (T) (S)) (x : T) : (f - g) x = f x - g x := rfl

instance : AddCommGroup (Tower.Hom T S) := { add_assoc := fun f g h => ext fun x => add_assoc (f x) (g x) (h x), zero_add := fun f => ext fun x => zero_add (f x), add_zero := fun f => ext fun x => add_zero (f x), add_comm := fun f g => ext fun x => add_comm (f x) (g x), neg_add_cancel := fun f => ext fun x => neg_add_cancel (f x), sub_eq_add_neg := fun f g => ext fun x => sub_eq_add_neg (f x) (g x), nsmul := nsmulRec, zsmul := zsmulRec }

theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → Tower.Hom (T) (S)) (x : T) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (⟨⟨fun g : Tower.Hom (T) (S) => g x, rfl⟩, fun _ _ => rfl⟩ : (Tower.Hom (T) (S)) →+ S) f s

def comp (g : Tower.Hom (S) (R)) (f : Tower.Hom (T) (S)) : Tower.Hom (T) (R) :=
  ⟨g.toAdd.comp f.toAdd, fun s x => by simp [f.rolls, g.rolls], g.safe.comp f.safe⟩

theorem comp_apply (g : Tower.Hom (S) (R)) (f : Tower.Hom (T) (S)) (x : T) :
    g.comp f x = g (f x) := rfl

end Hom

def id (T : Tower M) : Tower.Hom (T) (T) :=
  ⟨AddMonoidHom.id T, fun _ _ => rfl,
    Safe.aligned (fun _ _ => ⟨Obj.id _, fun x => ⟨x.property, rfl⟩⟩)⟩

theorem id_apply (x : T) : T.id x = x := rfl

end Conjectures.Bsd.ShaAvImpossibleV1.Tower



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj
namespace Tower

variable {H : Stage} {M : H.Motion} {T S : Tower M}

structure Iso (T S : Tower M) extends hom : Tower.Hom (T) (S) where
  inv : Tower.Hom (S) (T)
  left (x) : inv (hom x) = x
  right (x) : hom (inv x) = x


namespace Iso

theorem ext {e f : Tower.Iso (T) (S)} (h : e.hom = f.hom) : e = f := by
  have k : e.inv = f.inv := Hom.ext fun x => by
    calc
      _ = e.inv (f.hom (f.inv x)) := by rw [f.right]
      _ = _ := by rw [← h, e.left]
  cases e; cases f; cases h; cases k; rfl

instance : FunLike (Tower.Iso (T) (S)) T S :=
  ⟨fun e => e.hom, fun _ _ h => ext (DFunLike.coe_injective h)⟩

instance : AddMonoidHomClass (Tower.Iso (T) (S)) T S where
  map_zero e := map_zero e.hom
  map_add e := map_add e.hom

def symm (e : Tower.Iso (T) (S)) : Tower.Iso (S) (T) := ⟨e.inv, e.hom, e.right, e.left⟩

theorem symm_apply_apply (e : Tower.Iso (T) (S)) (x) : e.symm (e x) = x := e.left _
theorem apply_symm_apply (e : Tower.Iso (T) (S)) (x) : e (e.symm x) = x := e.right _

def refl (T : Tower M) : Tower.Iso (T) (T) := ⟨T.id,T.id,fun _ => rfl,fun _ => rfl⟩

def trans {R : Tower M} (e : Tower.Iso (T) (S)) (f : Tower.Iso (S) (R)) : Tower.Iso (T) (R) :=
  ⟨f.hom.comp e.hom, e.inv.comp f.inv,
    fun _ => by rw [Hom.comp_apply,Hom.comp_apply,f.left,e.left],
    fun _ => by rw [Hom.comp_apply,Hom.comp_apply,e.right,f.right]⟩

def toEquiv (e : Tower.Iso (T) (S)) : T ≃+ S where
  toFun := e
  invFun := e.symm
  left_inv := e.symm_apply_apply
  right_inv := e.apply_symm_apply
  map_add' := map_add e

end Iso

def rollHom {u hu} (T : Tower (H.trivialMotion u hu)) (s : ℝ) : Tower.Hom (T) (T) where
  toAdd := (T.roll s).toAddMonoidHom
  rolls t x := by
    change T.roll s _ = T.roll t (T.roll s x)
    rw [roll_roll,roll_roll,add_comm]
  safe := by
    intro a
    filter_upwards [eventually_le_atBot (a+s)] with c hc d
    filter_upwards [eventually_ge_atTop (d-s)] with b hb
    let h : Stage.Obj.Hom (T.bar a b) (T.bar (a+s) (b+s)) := ⟨T.slide s a b,T.semi_slide s a b⟩
    refine ⟨(T.trim hc (sub_le_iff_le_add.mp hb)).comp h,
      fun x => ⟨T.anti hc (T.roll_mem s x.property),?_⟩⟩
    change T.trim hc _ (T.slide s a b _) = _
    rw [slide_see,trim_see]
    rfl

end Conjectures.Bsd.ShaAvImpossibleV1.Tower