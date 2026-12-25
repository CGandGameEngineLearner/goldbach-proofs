import Conjectures.Bsd.ClosureShaAvImpossibleV1.I01ArBase
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I01bArRank
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03Stage
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03bMotion
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03cPortal
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03dBundle1



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj
namespace Tower

variable {H : Stage} {M : H.Motion} {T S : Tower M}
variable {X Y : H.Obj}

def Reads (T : Tower M) (X : H.Obj) (P : T → X → Prop) : Prop :=
  ∀ a, ∀ᶠ b in atTop, ∃ U : (Stage.Obj.prod (T.bar a b) X).Cut,
    ∀ x : T.suf a, ∀ y, (T.see a b x, y) ∈ U ↔ P x y

def Adm (T : Tower M) (P : T → Prop) : Prop :=
  ∀ a b, (T.bar a b).IsCut fun z => ∃ x : T.suf a, P x ∧ T.see a b x = z

namespace Adm

variable {P Q : T → Prop}

def trace (h : T.Adm P) (a b : ℝ) : (T.bar a b).Cut := (h a b).cut

theorem mem_trace (h : T.Adm P) {a b : ℝ} {z : T.bar a b} :
    z ∈ h.trace a b ↔ ∃ x : T.suf a, P x ∧ T.see a b x = z := .rfl

theorem congr (h : T.Adm P) (e : ∀ x, P x ↔ Q x) : T.Adm Q :=
  (funext fun x => propext (e x)) ▸ h

theorem top : T.Adm (fun _ => True) := fun a b =>
  IsCut.trivial.congr fun z => by simpa using T.surj a b z

theorem bot : T.Adm (fun x => x = 0) := by
  intro a b
  refine IsCut.zero.congr fun _ => ?_
  constructor
  · rintro rfl; exact ⟨0,rfl,map_zero _⟩
  · rintro ⟨⟨_,_⟩,rfl,rfl⟩; exact map_zero _

theorem suf (d : ℝ) : T.Adm (· ∈ T.suf d) := by
  intro a b
  rcases le_total d a with h | h
  · refine IsCut.trivial.congr fun z => ?_
    obtain ⟨x,rfl⟩ := T.surj a b z
    exact iff_of_true trivial ⟨x,T.anti h x.property,rfl⟩
  · refine (T.trim h (le_refl b)).range.isCut.congr fun z => ?_
    rw [Obj.Hom.mem_range]
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨x,rfl⟩ := T.surj d b y
      rw [trim_see]
      exact ⟨_,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_, T.trim_see _ _ ⟨_,hx⟩⟩

theorem project (h : T.Adm P) {R} (r : T.Reads X R) (a : ℝ) :
    X.IsCut (fun y => ∃ x : T.suf a, P x ∧ R x y) := by
  obtain ⟨b,U,e⟩ := (r a).exists
  let V := ((T.bar a b).fst X).comap (h.trace a b) ⊓ U
  refine (((T.bar a b).snd X).map V).isCut.congr fun y => ?_
  rw [Obj.Hom.mem_map]

  constructor
  · rintro ⟨⟨z,y⟩,k,rfl⟩
    change z ∈ h.trace a b ∧ (z,y) ∈ U at k
    obtain ⟨x,hx,rfl⟩ := (h.mem_trace).mp k.1
    exact ⟨x,hx,(e x y).mp k.2⟩
  · rintro ⟨x,hx,hy⟩
    exact ⟨(_,y), ⟨h.mem_trace.mpr ⟨x,hx,rfl⟩,(e x y).mpr hy⟩, rfl⟩

theorem collect (h : T.Adm P) {R} (r : T.Reads X R)
    (a : ℝ) (bound : ∀ x y, P x → R x y → x ∈ T.suf a) :
    X.IsCut (fun y => ∃ x, P x ∧ R x y) :=
  (h.project r a).congr fun _ =>
    ⟨fun ⟨_,hx,hy⟩ => ⟨_,hx,hy⟩,
     fun ⟨x,hx,hy⟩ => ⟨⟨x,bound _ _ hx hy⟩,hx,hy⟩⟩

theorem reads {G : AddSubgroup T} (h : T.Adm (· ∈ G)) {a}
    (hlo : T.suf a ≤ G) : T.Reads X (fun x _ => x ∈ G) := by
  intro c
  filter_upwards [eventually_ge_atTop a] with d hd
  refine ⟨(Obj.fst ..).comap (h.trace c d), fun x _ => ?_⟩
  change T.see c d x ∈ h.trace c d ↔ _
  rw [mem_trace]

  constructor
  · rintro ⟨z,hz,e⟩
    have k := hlo (T.anti hd ((T.see_eq_see ..).mp e.symm))
    simpa using G.add_mem k hz
  · exact fun hx => ⟨x,hx,rfl⟩

theorem roll (h : T.Adm P) (s : ℝ) :
    T.Adm (fun y => ∃ x, P x ∧ T.roll s x = y) := by
  intro a b
  obtain ⟨c,rfl⟩ : ∃ c, c+s=a := ⟨_,sub_add_cancel a s⟩
  obtain ⟨d,rfl⟩ : ∃ d, d+s=b := ⟨_,sub_add_cancel b s⟩
  refine ((T.semi_slide s c d).image (h c d)).congr fun z => ?_
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rw [slide_see]; exact ⟨_,⟨_,hx,rfl⟩,rfl⟩
  · rintro ⟨⟨y,hy⟩,⟨x,hx,e⟩,rfl⟩
    change _ = y at e; subst y
    exact ⟨_, ⟨⟨x,(T.roll_mem_iff _).mp hy⟩,hx,rfl⟩, T.slide_see ..⟩

end Adm

namespace Reads
variable {P Q : T → X → Prop}

theorem congr (h : T.Reads X P) (e : ∀ x y, P x y ↔ Q x y) :
    T.Reads X Q :=
  (funext fun x => funext fun y => propext (e x y)) ▸ h

theorem and (h : T.Reads X P) (k : T.Reads X Q) :
    T.Reads X (fun x y => P x y ∧ Q x y) := fun a => by
  filter_upwards [h a,k a]
  rintro b ⟨U,u⟩ ⟨V,v⟩
  exact ⟨U ⊓ V, fun x y => Cut.mem_inf.trans (and_congr (u x y) (v x y))⟩

theorem arg (h : T.Reads X P) (f : Stage.Obj.Hom (Y) (X)) :
    T.Reads Y (fun x y => P x (f y)) := fun a =>
  (h a).mono fun _ ⟨U,u⟩ => ⟨((Obj.id _).prodMap f).comap U, fun x y => u x (f y)⟩

theorem pre (h : T.Reads X P) {f} (hf : Safe S T f) :
    S.Reads X (fun x y => P (f x) y) := fun a => by
  obtain ⟨c,hc⟩ := (hf a).exists
  obtain ⟨d,U,u⟩ := (h c).exists
  filter_upwards [hc d]
  rintro b ⟨g,hg⟩
  refine ⟨(g.prodMap X.id).comap U, fun x y => ?_⟩
  obtain ⟨_,e⟩ := hg x
  change (g (S.see a b x), y) ∈ U ↔ _
  rw [e, u]

theorem post (h : T.Reads X P) (g : Stage.Obj.Hom (X) (Y)) :
    T.Reads Y (fun x y => ∃ z, P x z ∧ g z = y) := fun a => by
  filter_upwards [h a]
  rintro b ⟨U,u⟩
  refine ⟨((Obj.id _).prodMap g).map U, fun x y => ?_⟩
  rw [Obj.Hom.mem_map]
  constructor
  · rintro ⟨⟨p,z⟩,k,e⟩
    change (p,g z) = (_,y) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨z,(u x z).mp k,rfl⟩
  · rintro ⟨z,k,rfl⟩
    exact ⟨_,(u x z).mpr k,rfl⟩

theorem cofinal (h : ∀ c, ∃ a ≤ c, ∃ b, ∃ U : (Stage.Obj.prod (T.bar a b) X).Cut,
    ∀ x : T.suf a, ∀ y, (T.see a b x, y) ∈ U ↔ P x y) : T.Reads X P :=
  fun c => by
    obtain ⟨a,ha,b,U,u⟩ := h c
    filter_upwards [eventually_ge_atTop b] with d hd
    refine ⟨((T.trim ha hd).prodMap X.id).comap U, fun x y => ?_⟩
    change (T.trim ha hd (T.see c d x), y) ∈ U ↔ _
    rw [trim_see, u]

theorem see (l r : ℝ) :
    T.Reads (T.bar l r) (fun x z => ∃ h, T.see l r ⟨x,h⟩ = z) := by
  apply cofinal
  intro c
  let a := min l c
  let b := max l r
  have ha : a ≤ l := min_le_left ..
  have hb : r ≤ b := le_max_right ..
  have hb' : l ≤ b := le_max_left ..
  refine ⟨a,min_le_right ..,b,
    ((T.trim ha le_rfl).prod (T.trim le_rfl hb)).range, fun x z => ?_⟩
  rw [Obj.Hom.mem_range]
  simp -index only [Obj.Hom.prod_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨y,e,rfl⟩
    obtain ⟨t,rfl⟩ := T.surj l b y
    rw [trim_see] at e ⊢
    have k := (T.see_eq_see ..).mp e.symm
    have hx : (x:T) ∈ T.suf l := by
      simpa using (T.suf l).add_mem (T.anti hb' k) t.property
    exact ⟨hx,(T.see_eq_see ..).mpr (T.anti hb k)⟩
  · rintro ⟨h,rfl⟩
    exact ⟨T.see l b ⟨x,h⟩, T.trim_see .., T.trim_see ..⟩

end Reads

theorem Adm.inter {P} (h : T.Adm P) {G : AddSubgroup T}
    (k : T.Adm (· ∈ G)) {d} (hlo : T.suf d ≤ G) :
    T.Adm (fun x => P x ∧ x ∈ G) := fun a b =>
  (h.project ((k.reads hlo).and (Reads.see a b)) a).congr fun _ =>
    ⟨fun ⟨x,hx,hg,_,e⟩ => ⟨x,⟨hx,hg⟩,e⟩,
     fun ⟨x,⟨hx,hg⟩,e⟩ => ⟨x,hx,hg,x.property,e⟩⟩

theorem Adm.image {P} (h : T.Adm P) (c : ℝ) (hb : ∀ x, P x → x ∈ T.suf c)
    {f} (hf : Safe T S f) :
    S.Adm (fun y => ∃ x, P x ∧ f x = y) := fun a b =>
  (h.project ((Reads.see a b).pre hf) c).congr fun z => by
    constructor
    · rintro ⟨x,hx,hf,e⟩
      exact ⟨_,⟨_,hx,rfl⟩,e⟩
    · rintro ⟨⟨y,hy⟩,⟨x,hx,e⟩,k⟩
      change _ = y at e
      subst y
      exact ⟨⟨x,hb x hx⟩,hx,hy,k⟩

end Conjectures.Bsd.ShaAvImpossibleV1.Tower



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj
namespace Tower

variable {H : Stage} {M : H.Motion} {T S : Tower M}

def prod (T S : Tower M) : Tower M where
  α := T × S
  suf a := (T.suf a).prod (S.suf a)
  run s := (T.run s).prodMap (S.run s)
  anti _ _ h _ hx := ⟨T.anti h hx.1, S.anti h hx.2⟩
  cover x := by
    obtain ⟨a,ha⟩ := T.cover x.1
    obtain ⟨b,hb⟩ := S.cover x.2
    exact ⟨min a b, T.anti (min_le_left ..) ha, S.anti (min_le_right ..) hb⟩
  sep _ h := Prod.ext (T.sep _ fun a => (h a).1) (S.sep _ fun a => (h a).2)
  complete x h := by
    obtain ⟨y,hy⟩ := T.complete (fun n => (x n).1) fun n => (h n).1
    obtain ⟨z,hz⟩ := S.complete (fun n => (x n).2) fun n => (h n).2
    exact ⟨(y,z), fun n => ⟨hy n,hz n⟩⟩
  run_zero x := Prod.ext (T.run_zero x.1) (S.run_zero x.2)
  run_add s t x := Prod.ext (T.run_add s t x.1) (S.run_add s t x.2)
  run_mem s := fun h => ⟨T.run_mem s h.1, S.run_mem s h.2⟩
  bar a b := Stage.Obj.prod (T.bar a b) (S.bar a b)

  see a b :=
    let l : ((T.suf a).prod (S.suf a)) →+ T.suf a := ⟨⟨fun x => ⟨x.val.1,x.property.1⟩,rfl⟩, fun _ _ => rfl⟩
    let r : ((T.suf a).prod (S.suf a)) →+ S.suf a := ⟨⟨fun x => ⟨x.val.2,x.property.2⟩,rfl⟩, fun _ _ => rfl⟩
    ((T.see a b).comp l).prod ((S.see a b).comp r)
  surj a b := by
    rintro ⟨x,y⟩
    obtain ⟨x,rfl⟩ := T.surj a b x
    obtain ⟨y,rfl⟩ := S.surj a b y
    exact ⟨⟨(x,y),x.property,y.property⟩,rfl⟩
  see_eq_zero x :=
    Prod.ext_iff.trans (and_congr (T.see_eq_zero _) (S.see_eq_zero _))
  trim_ex ha hb :=
    ⟨(T.trim ha hb).prodMap (S.trim ha hb),
      fun _ => Prod.ext (T.trim_see ..) (S.trim_see ..)⟩
  slide_ex s a b :=
    ⟨_, ((T.semi_slide s a b).pre (IsHom.fst ..)).prod
        ((S.semi_slide s a b).pre (IsHom.snd ..)),
      fun _ => Prod.ext (T.slide_see ..) (S.slide_see ..)⟩


theorem roll_prod (s) (x : Tower.prod (T) (S)) :
    (Tower.prod (T) (S)).roll s x = (T.roll s x.1, S.roll s x.2) := rfl

def fst (T S : Tower M) : Tower.Hom (Tower.prod T S) T :=
  ⟨AddMonoidHom.fst T S, fun _ _ => rfl,
   Safe.aligned fun _ _ => ⟨Obj.fst .., fun x => ⟨x.property.1,rfl⟩⟩⟩

def snd (T S : Tower M) : Tower.Hom (Tower.prod T S) S :=
  ⟨AddMonoidHom.snd T S, fun _ _ => rfl,
   Safe.aligned fun _ _ => ⟨Obj.snd .., fun x => ⟨x.property.2,rfl⟩⟩⟩

variable {R : Tower M}

def Hom.prod (f : Tower.Hom (T) (S)) (g : Tower.Hom (T) (R)) : Tower.Hom T (Tower.prod S R) where
  toAdd := f.toAdd.prod g.toAdd
  rolls s x := Prod.ext (f.rolls s x) (g.rolls s x)
  safe := fun a => by
    filter_upwards [f.safe a, g.safe a] with c hf hg d
    filter_upwards [hf d,hg d]
    rintro b ⟨F,hF⟩ ⟨G,hG⟩
    refine ⟨F.prod G, fun x => ?_⟩
    obtain ⟨u,e⟩ := hF x
    obtain ⟨v,k⟩ := hG x
    exact ⟨⟨u,v⟩,Prod.ext e k⟩

def inl (T S : Tower M) : Tower.Hom T (Tower.prod T S) := T.id.prod 0
def inr (T S : Tower M) : Tower.Hom S (Tower.prod T S) := Hom.prod 0 S.id
theorem fst_apply (p : Tower.prod (T) (S)) : fst T S p = p.1 := rfl
theorem snd_apply (p : Tower.prod (T) (S)) : snd T S p = p.2 := rfl
theorem Hom.prod_apply (f : Tower.Hom (T) (S)) (g : Tower.Hom (T) (R)) (x : T) :
    f.prod g x = (f x, g x) := rfl
theorem inl_apply (x : T) : inl T S x = (x,0) := rfl
theorem inr_apply (y : S) : inr T S y = (0,y) := rfl

def Hom.prodMap {R' : Tower M} (f : Tower.Hom (T) (S)) (g : Tower.Hom (R) (R')) :
    Tower.Hom (Tower.prod T R) (Tower.prod S R') :=
  (f.comp (fst ..)).prod (g.comp (snd ..))

theorem Hom.prodMap_apply {R' : Tower M} (f : Tower.Hom (T) (S)) (g : Tower.Hom (R) (R')) (p : Tower.prod (T) (R)) :
    f.prodMap g p = (f p.1, g p.2) := rfl

theorem Adm.prod {P Q} (h : T.Adm P) (k : S.Adm Q) :
    (Tower.prod (T) (S)).Adm (fun x => P x.1 ∧ Q x.2) := by
  intro a b
  refine ⟨(h.trace a b).prod (k.trace a b), fun z => ?_⟩
  constructor
  · rintro ⟨⟨x,hx,e⟩,⟨y,hy,f⟩⟩
    exact ⟨⟨(x,y),x.property,y.property⟩,⟨hx,hy⟩,Prod.ext e f⟩
  · rintro ⟨x,⟨hx,hy⟩,rfl⟩
    exact ⟨⟨⟨_,x.property.1⟩,hx,rfl⟩,⟨⟨_,x.property.2⟩,hy,rfl⟩⟩

end Conjectures.Bsd.ShaAvImpossibleV1.Tower



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj
namespace Tower

variable {H : Stage} {M : H.Motion} {T S : Tower M}

structure Lat (T : Tower M) where
  sg : AddSubgroup T
  adm : T.Adm (· ∈ sg)
  lower : ∃ a, T.suf a ≤ sg
  upper : ∃ a, sg ≤ T.suf a
  rolls {s} : 0 ≤ s → ∀ ⦃x⦄, x ∈ sg → T.roll s x ∈ sg

structure Sub (T : Tower M) where
  sg : AddSubgroup T
  adm : T.Adm (· ∈ sg)
  closed (x) : (∀ a, ∃ y ∈ sg, x-y ∈ T.suf a) → x ∈ sg
  rolls (s) : ∀ ⦃x⦄, x ∈ sg → T.roll s x ∈ sg

namespace Lat

theorem sg_injective : Function.Injective (sg : T.Lat → _) := by
  rintro ⟨_,_,_ ,_,_⟩ ⟨_,_,_ ,_,_⟩ rfl; rfl

instance : Membership T T.Lat := ⟨fun U x => x ∈ U.sg⟩

theorem ext {U V : T.Lat} (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V :=
  sg_injective (SetLike.ext h)

theorem mem_sg {U : T.Lat} {x : T} : x ∈ U.sg ↔ x ∈ U := Iff.rfl

theorem zero_mem (U : T.Lat) : (0:T) ∈ U := U.sg.zero_mem
theorem add_mem (U : T.Lat) {x y : T} (hx : x ∈ U) (hy : y ∈ U) : x + y ∈ U :=
  U.sg.add_mem hx hy
theorem neg_mem (U : T.Lat) {x : T} (hx : x ∈ U) : -x ∈ U := U.sg.neg_mem hx
theorem sub_mem (U : T.Lat) {x y : T} (hx : x ∈ U) (hy : y ∈ U) : x - y ∈ U :=
  U.sg.sub_mem hx hy

instance : PartialOrder T.Lat where
  __ := PartialOrder.lift sg sg_injective
  le U V := ∀ ⦃x : T⦄, x ∈ U → x ∈ V

theorem le_def {U V : T.Lat} : U ≤ V ↔ ∀ ⦃x : T⦄, x ∈ U → x ∈ V := Iff.rfl
theorem sg_le_sg {U V : T.Lat} : U.sg ≤ V.sg ↔ U ≤ V := Iff.rfl

theorem mem_of_le {U V : T.Lat} (h : U ≤ V) {x : T} (hx : x ∈ U) : x ∈ V := h hx
end Lat

namespace Sub

theorem sg_injective : Function.Injective (sg : T.Sub → _) := by
  rintro ⟨_, _ ,_,_⟩ ⟨_, _ ,_,_⟩ rfl; rfl

instance : Membership T T.Sub := ⟨fun U x => x ∈ U.sg⟩

theorem ext {U V : T.Sub} (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V :=
  sg_injective (SetLike.ext h)

theorem mem_sg {U : T.Sub} {x : T} : x ∈ U.sg ↔ x ∈ U := Iff.rfl

theorem zero_mem (U : T.Sub) : (0:T) ∈ U := U.sg.zero_mem
theorem add_mem (U : T.Sub) {x y : T} (hx : x ∈ U) (hy : y ∈ U) : x + y ∈ U :=
  U.sg.add_mem hx hy
theorem neg_mem (U : T.Sub) {x : T} (hx : x ∈ U) : -x ∈ U := U.sg.neg_mem hx
theorem sub_mem (U : T.Sub) {x y : T} (hx : x ∈ U) (hy : y ∈ U) : x - y ∈ U :=
  U.sg.sub_mem hx hy

instance : PartialOrder T.Sub where
  __ := PartialOrder.lift sg sg_injective
  le U V := ∀ ⦃x : T⦄, x ∈ U → x ∈ V

theorem le_def {U V : T.Sub} : U ≤ V ↔ ∀ ⦃x : T⦄, x ∈ U → x ∈ V := Iff.rfl
theorem sg_le_sg {U V : T.Sub} : U.sg ≤ V.sg ↔ U ≤ V := Iff.rfl

theorem mem_of_le {U V : T.Sub} (h : U ≤ V) {x : T} (hx : x ∈ U) : x ∈ V := h hx
end Sub

namespace Sub
instance : BoundedOrder T.Sub where
  top := ⟨⊤, Adm.top, fun _ _ => trivial, fun _ _ _ => trivial⟩
  le_top _ _ _ := trivial
  bot := ⟨⊥, Adm.bot, fun x h => T.sep x fun a => by
    obtain ⟨_,rfl,hx⟩ := h a; simpa using hx,
    fun s => by intro x e; rw [show x = 0 from e, map_zero]; exact rfl⟩
  bot_le U := bot_le (a := U.sg)

theorem mem_bot {x : T} : x ∈ (⊥ : T.Sub) ↔ x = 0 := .rfl
theorem mem_top (x : T) : x ∈ (⊤ : T.Sub) := trivial

theorem roll_mem (U : T.Sub) (s) (x) :
    T.roll s x ∈ U ↔ x ∈ U :=
  ⟨fun h => by have k := U.rolls (-s) h; rwa [roll_roll, add_neg_cancel, roll_zero] at k, fun h => U.rolls s h⟩

def prod (U : T.Sub) (V : S.Sub) : (Tower.prod (T) (S)).Sub where
  sg := U.sg.prod V.sg
  adm := U.adm.prod V.adm
  rolls s := fun _ h => ⟨U.rolls s h.1, V.rolls s h.2⟩
  closed _ h := ⟨U.closed _ fun a =>
    let ⟨x,hx,k⟩ := h a; ⟨x.1,hx.1,k.1⟩,
    V.closed _ fun a => let ⟨x,hx,k⟩ := h a; ⟨x.2,hx.2,k.2⟩⟩

theorem mem_prod {U : T.Sub} {V : S.Sub} {p : Tower.prod (T) (S)} :
    p ∈ U.prod V ↔ p.1 ∈ U ∧ p.2 ∈ V := .rfl

end Sub

def tail (T : Tower M) (d : ℝ) : T.Lat where
  sg := T.suf d
  adm := Adm.suf d
  lower := ⟨_,le_rfl⟩
  upper := ⟨_,le_rfl⟩
  rolls h _ hx := T.anti (le_add_of_nonneg_right h) (T.roll_mem _ hx)

theorem mem_tail {d} {x : T} : x ∈ T.tail d ↔ x ∈ T.suf d := .rfl

namespace Lat

instance : Zero T.Lat := ⟨T.tail 0⟩

theorem lower_ev (L : T.Lat) : ∀ᶠ a in atTop, T.suf a ≤ L.sg :=
  let ⟨a,h⟩ := L.lower
  (eventually_ge_atTop a).mono fun _ he => (T.anti he).trans h

theorem upper_ev (L : T.Lat) : ∀ᶠ a in atBot, L.sg ≤ T.suf a :=
  let ⟨a,h⟩ := L.upper
  (eventually_le_atBot a).mono fun _ he => h.trans (T.anti he)

def prod (U : T.Lat) (V : S.Lat) : (Tower.prod (T) (S)).Lat where
  sg := U.sg.prod V.sg
  adm := U.adm.prod V.adm
  rolls h _ k := ⟨U.rolls h k.1, V.rolls h k.2⟩
  lower :=
    let ⟨a,h,k⟩ := (U.lower_ev.and V.lower_ev).exists
    ⟨a, fun _ p => ⟨h p.1,k p.2⟩⟩
  upper :=
    let ⟨a,h,k⟩ := (U.upper_ev.and V.upper_ev).exists
    ⟨a, fun _ p => ⟨h p.1,k p.2⟩⟩

theorem mem_prod {U : T.Lat} {V : S.Lat} {p : Tower.prod (T) (S)} :
    p ∈ U.prod V ↔ p.1 ∈ U ∧ p.2 ∈ V := .rfl

theorem adm_sup (L K : T.Lat) : T.Adm (· ∈ L.sg ⊔ K.sg) := by
  obtain ⟨a,h⟩ := (L.prod K).upper
  refine ((L.prod K).adm.image a (fun _ hp => h hp)
    (fst T T + snd T T).safe).congr fun x => ?_
  rw [AddSubgroup.mem_sup]
  exact ⟨fun ⟨_,hp,e⟩ => ⟨_,hp.1,_,hp.2,e⟩,
    fun ⟨y,h,_,k,e⟩ => ⟨(y,_),⟨h,k⟩,e⟩⟩

instance : Lattice T.Lat where
  inf L K := {
    sg := L.sg ⊓ K.sg
    adm := L.adm.inter K.adm K.lower.choose_spec
    rolls := fun h _ k => ⟨L.rolls h k.1, K.rolls h k.2⟩
    lower := let ⟨a,h,k⟩ := (L.lower_ev.and K.lower_ev).exists; ⟨a,le_inf h k⟩
    upper := let ⟨a,h⟩ := L.upper; ⟨a,inf_le_left.trans h⟩
  }
  sup L K := {
    sg := L.sg ⊔ K.sg
    adm := L.adm_sup K
    rolls := by
      intro s h x k
      obtain ⟨_,hy,_,hz,rfl⟩ := AddSubgroup.mem_sup.mp k
      rw [map_add]
      exact AddSubgroup.mem_sup.mpr ⟨_, L.rolls h hy, _, K.rolls h hz, rfl⟩
    lower := let ⟨a,h⟩ := L.lower; ⟨a,h.trans le_sup_left⟩
    upper := let ⟨a,h,k⟩ := (L.upper_ev.and K.upper_ev).exists; ⟨a,sup_le h k⟩
  }
  inf_le_left U V := inf_le_left (a := U.sg) (b := V.sg)
  inf_le_right U V := inf_le_right (a := U.sg) (b := V.sg)
  le_inf _ _ _ h k := show _ ≤ (_ : AddSubgroup T) ⊓ _ from le_inf h k
  le_sup_left U V := le_sup_left (a := U.sg) (b := V.sg)
  le_sup_right U V := le_sup_right (a := U.sg) (b := V.sg)
  sup_le _ _ _ h k := show (_ : AddSubgroup T) ⊔ _ ≤ _ from sup_le h k
theorem mem_inf {U V : T.Lat} {x : T} :
    x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl
theorem mem_sup {U V : T.Lat} {x : T} :
    x ∈ U ⊔ V ↔ ∃ y ∈ U, ∃ z ∈ V, y + z = x := AddSubgroup.mem_sup

def down (L : T.Lat) (s : ℝ) : T.Lat where
  sg := L.sg.map (T.roll s).toAddMonoidHom
  adm := L.adm.roll s
  rolls := by
    intro t h _ hx
    obtain ⟨x,k,rfl⟩ := AddSubgroup.mem_map.mp hx
    refine AddSubgroup.mem_map.mpr ⟨_, L.rolls h k, ?_⟩
    change T.roll s _ = T.roll t (T.roll s x)
    rw [roll_roll, roll_roll, add_comm]
  lower := by
    obtain ⟨a,h⟩ := L.lower
    refine ⟨a+s,?_⟩
    intro x hx
    obtain ⟨x,rfl⟩ := (T.roll s).surjective x
    exact AddSubgroup.mem_map.mpr ⟨x,h ((T.roll_mem_iff s).mp hx),rfl⟩
  upper := by
    obtain ⟨a,h⟩ := L.upper
    refine ⟨a+s,?_⟩
    intro x hx
    obtain ⟨_,hy,rfl⟩ := AddSubgroup.mem_map.mp hx
    exact T.roll_mem s (h hy)

theorem mem_down {L : T.Lat} {s} {x : T} :
    x ∈ L.down s ↔ ∃ y ∈ L, T.roll s y = x := .rfl

theorem roll_mem_down {L : T.Lat} {s} {x : T} :
    T.roll s x ∈ L.down s ↔ x ∈ L := by simp [mem_down]

instance : Shift T.Lat where
  shift L s := L.down (-s)
  rate := T.rank

end Lat

def Hom.Sends (f : Tower.Hom (T) (S)) (L : T.Lat) (K : S.Lat) : Prop :=
  ∀ ⦃x⦄, x ∈ L → f x ∈ K

theorem Hom.Sends.down {f : Tower.Hom (T) (S)} {L K} (h : f.Sends L K) (s) :
    f.Sends (L.down s) (K.down s) := by
  intro x hx
  obtain ⟨_,hy,rfl⟩ := Lat.mem_down.mp hx
  rw [map_roll,Lat.roll_mem_down]
  exact h hy

def Hom.Carries (f : Tower.Hom (T) (S)) (U : T.Sub) (V : S.Sub) : Prop :=
  ∀ ⦃x⦄, x ∈ U → f x ∈ V

end Conjectures.Bsd.ShaAvImpossibleV1.Tower



section
noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1.Tower.Lat
open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR Conjectures.Bsd.ShaAvImpossibleV1.Stage Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj Conjectures.Bsd.ShaAvImpossibleV1.Tower

variable {H : Stage} {M : H.Motion} {T S : Tower M}

def impose (L : T.Lat) (f : Tower.Hom (T) (S)) (K : S.Lat) : T.Lat where
  sg := L.sg ⊓ K.sg.comap f.toAdd
  adm a b :=
    (L.adm.project (((K.adm.reads K.lower.choose_spec).pre f.safe).and
      (Reads.see a b)) a).congr fun _ =>
      ⟨fun ⟨x,hx,hf,_,e⟩ => ⟨x,⟨hx,hf⟩,e⟩,
       fun ⟨x,⟨hx,hf⟩,e⟩ => ⟨x,hx,hf,x.property,e⟩⟩
  lower := by
    obtain ⟨a,ha⟩ := L.lower
    obtain ⟨c,hc⟩ := (f.safe a).exists
    obtain ⟨d,hd⟩ := K.lower
    obtain ⟨b,⟨g,hg⟩,hb⟩ := ((hc d).and (eventually_ge_atTop a)).exists
    refine ⟨b, fun x hx => ⟨ha (T.anti hb hx), hd ?_⟩⟩
    obtain ⟨k,h⟩ := hg ⟨x,T.anti hb hx⟩
    rw [(T.see_eq_zero ..).mpr hx, map_zero] at h
    exact (S.see_eq_zero ..).mp h.symm

  upper :=
    let ⟨a,ha⟩ := L.upper
    ⟨a, inf_le_left.trans ha⟩
  rolls {_} h x hx := by
    refine ⟨L.rolls h hx.1, ?_⟩
    change f (T.roll _ x) ∈ K
    rw [Tower.Hom.map_roll]
    exact K.rolls h hx.2

theorem mem_impose {L : T.Lat} {f : Tower.Hom (T) (S)} {K : S.Lat} {x : T} :
    x ∈ L.impose f K ↔ x ∈ L ∧ f x ∈ K := Iff.rfl

variable {ι : Type*}

theorem exists_imposeSet (L : T.Lat) (s : Finset ι) (f : ι → Tower.Hom (T) (S)) (K : S.Lat) :
    ∃ N : T.Lat, ∀ x, x ∈ N ↔ x ∈ L ∧ ∀ i ∈ s, f i x ∈ K := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨L, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨N,hN⟩ := ih
    exact ⟨N.impose (f i) K, fun _ => by
      rw [mem_impose,hN,Finset.forall_mem_insert]
      tauto⟩

def imposeSet (L : T.Lat) (s : Finset ι) (f : ι → Tower.Hom (T) (S)) (K : S.Lat) : T.Lat :=
  (L.exists_imposeSet s f K).choose

theorem mem_imposeSet {L : T.Lat} {s : Finset ι} {f : ι → Tower.Hom (T) (S)} {K : S.Lat} {x : T} :
    x ∈ L.imposeSet s f K ↔ x ∈ L ∧ ∀ i ∈ s, f i x ∈ K :=
  (L.exists_imposeSet s f K).choose_spec _

end Conjectures.Bsd.ShaAvImpossibleV1.Tower.Lat



section
noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1.Tower.Hom

variable {H : Stage} {M : H.Motion} {T S R : Tower M}

theorem comp_zero (g : Tower.Hom (S) (R)) : g.comp (0 : Tower.Hom (T) (S)) = 0 := Hom.ext fun _ => by change g 0 = 0; exact map_zero g.toAdd

theorem zero_comp (f : Tower.Hom (T) (S)) : (0 : Tower.Hom (S) (R)).comp f = 0 := rfl

theorem comp_add (g : Tower.Hom (S) (R)) (f f' : Tower.Hom (T) (S)) :
    g.comp (f+f') = g.comp f + g.comp f' := Hom.ext fun _ => map_add g.toAdd _ _

theorem add_comp (g g' : Tower.Hom (S) (R)) (f : Tower.Hom (T) (S)) :
    (g+g').comp f = g.comp f + g'.comp f := rfl

theorem comp_sum {ι : Type*} (g : Tower.Hom (S) (R)) (f : ι → Tower.Hom (T) (S)) (s : Finset ι) :
    g.comp (∑ i ∈ s, f i) = ∑ i ∈ s, g.comp (f i) := Hom.ext fun x => by
      change g.toAdd ((∑ i ∈ s, f i) x) = (∑ i ∈ s, g.comp (f i)) x
      rw [Hom.sum_apply, Hom.sum_apply, map_sum g.toAdd]; rfl

theorem sum_comp {ι : Type*} (g : ι → Tower.Hom (S) (R)) (s : Finset ι) (f : Tower.Hom (T) (S)) :
    (∑ i ∈ s, g i).comp f = ∑ i ∈ s, (g i).comp f := Hom.ext fun x => by
      change (∑ i ∈ s, g i) (f x) = (∑ i ∈ s, (g i).comp f) x
      rw [Hom.sum_apply, Hom.sum_apply]; rfl

instance : Ring (Tower.Hom (T) (T)) where
  one := T.id
  mul := comp
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl
  left_distrib := comp_add
  right_distrib := add_comp
  zero_mul := zero_comp
  mul_zero := comp_zero

theorem one_apply (x : T) : (1 : Tower.Hom (T) (T)) x = x := rfl

theorem mul_apply (f g : Tower.Hom (T) (T)) (x : T) : (f * g) x = f (g x) := rfl

namespace Sends

variable {L L' : T.Lat} {K K' : S.Lat} {f g : Tower.Hom (T) (S)}

theorem mono (h : f.Sends L K) (hL : L' ≤ L) (hK : K ≤ K') : f.Sends L' K' :=
  fun _ hx => hK (h (hL hx))

theorem comp {N : R.Lat} {g : Tower.Hom (S) (R)}
    (k : g.Sends K N) (h : f.Sends L K) : (g.comp f).Sends L N :=
  fun _ hx => k (h hx)

theorem id : T.id.Sends L L := fun _ hx => hx

theorem one : (1 : Tower.Hom (T) (T)).Sends L L := id

theorem mul {f g : Tower.Hom (T) (T)} {L'' : T.Lat}
    (h : f.Sends L' L'') (k : g.Sends L L') : (f*g).Sends L L'' :=
  h.comp k

theorem zero : (0 : Tower.Hom (T) (S)).Sends L K := fun _ _ => K.zero_mem

theorem neg (h : f.Sends L K) : (-f).Sends L K := fun _ hx => K.neg_mem (h hx)

theorem add (h : f.Sends L K) (k : g.Sends L K) : (f+g).Sends L K :=
  fun _ hx => K.add_mem (h hx) (k hx)

theorem sub (h : f.Sends L K) (k : g.Sends L K) : (f-g).Sends L K :=
  fun _ hx => K.sub_mem (h hx) (k hx)

end Sends

namespace Carries

variable {L L' : T.Sub} {K K' : S.Sub} {f g : Tower.Hom (T) (S)}

theorem mono (h : f.Carries L K) (hL : L' ≤ L) (hK : K ≤ K') : f.Carries L' K' :=
  fun _ hx => hK (h (hL hx))

theorem comp {N : R.Sub} {g : Tower.Hom (S) (R)}
    (k : g.Carries K N) (h : f.Carries L K) : (g.comp f).Carries L N :=
  fun _ hx => k (h hx)

theorem id : T.id.Carries L L := fun _ hx => hx

theorem one : (1 : Tower.Hom (T) (T)).Carries L L := id

theorem mul {f g : Tower.Hom (T) (T)} {L'' : T.Sub}
    (h : f.Carries L' L'') (k : g.Carries L L') : (f*g).Carries L L'' :=
  h.comp k

theorem zero : (0 : Tower.Hom (T) (S)).Carries L K := fun _ _ => K.zero_mem

theorem neg (h : f.Carries L K) : (-f).Carries L K := fun _ hx => K.neg_mem (h hx)

theorem add (h : f.Carries L K) (k : g.Carries L K) : (f+g).Carries L K :=
  fun _ hx => K.add_mem (h hx) (k hx)

theorem sub (h : f.Carries L K) (k : g.Carries L K) : (f-g).Carries L K :=
  fun _ hx => K.sub_mem (h hx) (k hx)

end Carries

end Conjectures.Bsd.ShaAvImpossibleV1.Tower.Hom



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj
namespace Tower

variable {H : Stage} {M : H.Motion} {T S : Tower M}
variable {ι : Type} [Finite ι]

def pi (A : ι → Tower M) : Tower M where
  α := ∀ i, A i
  suf a := AddSubgroup.pi Set.univ fun i => (A i).suf a
  run s := ⟨⟨fun x i => (A i).run s (x i), funext fun i => map_zero _⟩,
    fun x y => funext fun i => map_add _ (x i) (y i)⟩
  anti _ _ h _ hx i hi := (A i).anti h (hx i hi)
  cover x := by
    have ev (i) : ∀ᶠ a in atBot, x i ∈ (A i).suf a :=
      let ⟨a,h⟩ := (A i).cover (x i)
      (eventually_le_atBot a).mono fun _ he => (A i).anti he h
    obtain ⟨a,h⟩ := (eventually_all.mpr ev).exists
    exact ⟨a,fun i _ => h i⟩
  sep _ h := funext fun i => (A i).sep _ fun a => h a i trivial
  complete x h := by
    choose y hy using fun i =>
      (A i).complete (fun n => x n i) (fun n => h n i trivial)
    exact ⟨y,fun n i _ => hy i n⟩
  run_zero x := funext fun i => (A i).run_zero (x i)
  run_add s t x := funext fun i => (A i).run_add s t (x i)
  run_mem s := fun h i hi => (A i).run_mem s (h i hi)
  bar a b := H.pi fun i => (A i).bar a b

  see a b :=
    let G := AddSubgroup.pi Set.univ fun i => (A i).suf a
    let f (i) : G →+ (A i).suf a :=
      ⟨⟨fun x => ⟨x.val i,x.property i trivial⟩,rfl⟩, fun _ _ => rfl⟩
    let g (i) := ((A i).see a b).comp (f i)
    ⟨⟨fun x i => g i x, funext fun i => map_zero (g i)⟩,
     fun x y => funext fun i => map_add (g i) x y⟩
  surj a b := by
    intro z
    choose x h using fun i => (A i).surj a b (z i)
    exact ⟨⟨fun i => x i,fun i _ => (x i).property⟩, funext h⟩
  see_eq_zero {a b} x := by
    let h (i) := (A i).see_eq_zero (b := b) (a := a) ⟨_,x.property i trivial⟩
    exact ⟨fun e i _ => (h i).mp (congrFun e i),
      fun e => funext fun i => (h i).mpr (e i trivial)⟩
  trim_ex ha hb :=
    ⟨Obj.Hom.piMap fun i => (A i).trim ha hb,
     fun x => funext fun i => (A i).trim_see ha hb ⟨_,x.property i trivial⟩⟩
  slide_ex s a b :=
    ⟨fun z i => (A i).slide s a b (z i),
     Motion.Semi.pi (fun i => ((A i).semi_slide s a b).pre (Obj.eval _ i).isHom),
     fun x => funext fun i => (A i).slide_see s ⟨_,x.property i trivial⟩⟩

def eval (A : ι → Tower M) (i : ι) : Tower.Hom (pi A) (A i) :=
  ⟨⟨⟨fun x => x i,rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, Safe.aligned fun _ _ =>
    ⟨Obj.eval _ i, fun x => ⟨x.property i trivial,rfl⟩⟩⟩

variable {A : ι → Tower M}

theorem eval_apply (i : ι) (x : pi A) : eval A i x = x i := rfl
theorem roll_pi (s) (x : pi A) (i) :
    (pi A).roll s x i = (A i).roll s (x i) := rfl

def Hom.pi (f : ∀ i, Tower.Hom (T) (A i)) : Tower.Hom (T) (Tower.pi A) where
  toAdd := ⟨⟨fun x i => f i x, funext fun i => map_zero (f i)⟩,
    fun x y => funext fun i => map_add (f i) x y⟩
  rolls s x := funext fun i => (f i).rolls s x
  safe := fun a => by
    filter_upwards [eventually_all.mpr fun i => (f i).safe a] with c hc d
    filter_upwards [eventually_all.mpr fun i => hc i d] with b hb
    choose g hg using hb
    refine ⟨Obj.Hom.pi g, fun x => ?_⟩
    choose k hk using fun i => hg i x
    exact ⟨fun i _ => k i, funext hk⟩

theorem Hom.pi_apply (f : ∀ i, Tower.Hom (T) (A i)) (x : T) (i : ι) :
    Hom.pi f x i = f i x := rfl

def Hom.piMap {B : ι → Tower M} (f : ∀ i, Tower.Hom (A i) (B i)) :
    Tower.Hom (Tower.pi A) (Tower.pi B) :=
  Hom.pi fun i => (f i).comp (eval A i)

theorem Hom.piMap_apply {B : ι → Tower M} (f : ∀ i, Tower.Hom (A i) (B i))
    (x : Tower.pi A) (i : ι) : Hom.piMap f x i = f i (x i) := rfl

section
variable [DecidableEq ι]

def single (A : ι → Tower M) (i : ι) : Tower.Hom (A i) (pi A) :=
  Hom.pi (Pi.single (M := fun j => Tower.Hom (A i) (A j)) i (A i).id)

theorem single_apply_same (i : ι) (x : A i) :
    single A i x i = x := by simp [single, Hom.pi_apply, Pi.single_eq_same]; rfl

theorem single_apply_of_ne {i j : ι} (h : j ≠ i) (x : A i) :
    single A i x j = 0 := by simp [single, Hom.pi_apply, Pi.single_eq_of_ne h]; rfl

end

theorem Adm.pi {P : ∀ i, A i → Prop} (h : ∀ i, (A i).Adm (P i)) :
    (Tower.pi A).Adm (fun x => ∀ i, P i (x i)) := by
  intro a b
  refine ⟨Cut.pi fun i => (h i).trace a b, fun z => ?_⟩
  trans (∀ i, z i ∈ (h i).trace a b)
  · exact Cut.mem_pi
  simp only [mem_trace]
  constructor
  · intro hz
    choose x hx e using hz
    exact ⟨⟨fun i => x i, fun i _ => (x i).property⟩, hx, funext e⟩
  · rintro ⟨x,hx,rfl⟩ i
    exact ⟨⟨_,x.property i trivial⟩, hx i,rfl⟩

def Lat.pi (U : ∀ i, (A i).Lat) : (Tower.pi A).Lat where
  sg := AddSubgroup.pi Set.univ fun i => (U i).sg
  adm := (Adm.pi fun i => (U i).adm).congr fun _ =>
    ⟨fun h i _ => h i, fun h i => h i trivial⟩
  rolls s := fun _ h i hi => (U i).rolls s (h i hi)
  lower := let ⟨a,h⟩ := (eventually_all.mpr fun i => (U i).lower_ev).exists
           ⟨a,fun _ k i hi => h i (k i hi)⟩
  upper := let ⟨a,h⟩ := (eventually_all.mpr fun i => (U i).upper_ev).exists
           ⟨a,fun _ k i hi => h i (k i hi)⟩

theorem Lat.mem_pi {U : ∀ i, (A i).Lat} {x} :
    x ∈ Lat.pi U ↔ ∀ i, x i ∈ U i :=
  ⟨fun h i => h i trivial, fun h i _ => h i⟩

def Sub.pi (U : ∀ i, (A i).Sub) : (Tower.pi A).Sub where
  sg := AddSubgroup.pi Set.univ fun i => (U i).sg
  adm := (Adm.pi fun i => (U i).adm).congr fun _ =>
    ⟨fun h i _ => h i, fun h i => h i trivial⟩
  rolls s := fun _ h i hi => (U i).rolls s (h i hi)
  closed x h := fun i hi => (U i).closed (x i) fun a =>
    let ⟨y,hy,e⟩ := h a
    ⟨y i, hy i hi, e i hi⟩

theorem Sub.mem_pi {U : ∀ i, (A i).Sub} {x} :
    x ∈ Sub.pi U ↔ ∀ i, x i ∈ U i :=
  ⟨fun h i => h i trivial, fun h i _ => h i⟩

end Conjectures.Bsd.ShaAvImpossibleV1.Tower



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj
namespace Tower

variable {H : Stage} {M : H.Motion} {T S : Tower M}

namespace Sub
variable (U : T.Sub) {a b c d : ℝ}

def piece (a b : ℝ) : (T.bar a b).Cut := U.adm.trace a b

theorem mem_piece {U : T.Sub} {z : T.bar a b} :
    z ∈ U.piece a b ↔ ∃ x : T.suf a, x.val ∈ U ∧ T.see a b x = z := .rfl

theorem trim_map_piece (ha : c ≤ a) (hb : d ≤ b) :
    (T.trim ha hb).map (U.piece a b) ≤ U.piece c d := by
  rw [Obj.Hom.map_le]
  rintro _ ⟨x,hx,rfl⟩
  rw [trim_see]
  exact ⟨_,hx,rfl⟩

theorem slide_mem_piece (s) {z} (hz : z ∈ U.piece a b) :
    T.slide s a b z ∈ U.piece (a+s) (b+s) := by
  obtain ⟨x,hx,rfl⟩ := hz
  rw [slide_see]
  exact ⟨_,U.rolls s hx,rfl⟩

def narrow (a : ℝ) := (T.suf a).comap U.sg.subtype

def brief (a : ℝ) : U.narrow a →+ T.suf a :=
  ⟨⟨fun x => ⟨x.val.val,x.property⟩,rfl⟩, fun _ _ => rfl⟩

def briefSee (a b) : U.narrow a →+ (U.piece a b).sub :=
  ((T.see a b).comp (U.brief a)).codRestrict (U.piece a b).sg
    (fun x => ⟨_,x.val.property,rfl⟩)

def sub : Tower M where
  α := U.sg
  suf := U.narrow
  run s := ((T.run s).comp U.sg.subtype).codRestrict U.sg
    (fun x => U.rolls s x.property)
  anti _ _ h _ hx := T.anti h hx
  cover x := T.cover x.val
  sep x h := Subtype.ext (T.sep x.val h)
  complete x h := by
    obtain ⟨y,hy⟩ := T.complete (fun n => (x n).val) h
    refine ⟨⟨y,U.closed y ?_⟩,hy⟩
    intro a
    obtain ⟨n,hn⟩ := exists_nat_gt a
    exact ⟨_,(x n).property,T.anti hn.le (hy n)⟩
  run_zero x := Subtype.ext (T.run_zero x.val)
  run_add s t x := Subtype.ext (T.run_add s t x.val)
  run_mem s := fun h => T.run_mem s h
  bar a b := (U.piece a b).sub
  see := U.briefSee
  surj a b := by
    intro z
    obtain ⟨x,hx,e⟩ := mem_piece.mp z.property
    exact ⟨⟨⟨x,hx⟩,x.property⟩,Subtype.ext e⟩
  see_eq_zero x := by
    rw [Subtype.ext_iff]
    exact T.see_eq_zero (U.brief _ x)
  trim_ex ha hb :=
    ⟨(T.trim ha hb).subMap _ _ (U.trim_map_piece ha hb),
      fun x => Subtype.ext (T.trim_see ha hb (U.brief _ x))⟩
  slide_ex s a b :=
    ⟨fun z => ⟨_,U.slide_mem_piece s z.property⟩,
      Motion.of_inj (U.piece _ _).incl (U.piece _ _).incl_injective
        ((T.semi_slide s a b).pre (U.piece _ _).incl.isHom),
      fun x => Subtype.ext (T.slide_see s (U.brief a x))⟩

def incl : Tower.Hom (U.sub) (T) :=
  ⟨U.sg.subtype, fun _ _ => rfl,
   Safe.aligned fun _ _ => ⟨(U.piece _ _).incl, fun x => ⟨x.property,rfl⟩⟩⟩

theorem incl_apply (x : U.sub) : U.incl x = x.val := rfl

def rank : ℝ := U.sub.rank

theorem adm_sub {P : T → Prop} (h : T.Adm (fun x => x ∈ U ∧ P x)) :
    U.sub.Adm (fun x => P (U.incl x)) := by
  intro a b
  refine ⟨(U.piece a b).incl.comap (h.trace a b), fun z => ?_⟩
  trans ((U.piece a b).incl z ∈ h.trace a b)
  · exact Obj.Hom.mem_comap
  rw [Adm.mem_trace]
  exact ⟨fun ⟨x,⟨hx,k⟩,e⟩ => ⟨⟨⟨x,hx⟩,x.property⟩,k,Subtype.ext e⟩,
    fun ⟨x,hx,e⟩ => ⟨U.brief a x, ⟨x.val.property,hx⟩,
      congrArg (U.piece a b).incl e⟩⟩

def subLat (L : T.Lat) : U.sub.Lat where
  sg := L.sg.comap U.incl.toAdd
  adm := U.adm_sub (P := (· ∈ L)) (U.adm.inter L.adm L.lower.choose_spec)
  lower := let ⟨a,h⟩ := L.lower; ⟨a,fun _ hx => h hx⟩
  upper := let ⟨a,h⟩ := L.upper; ⟨a,fun _ hx => h hx⟩
  rolls h _ k := L.rolls h k

theorem mem_subLat {L} {x} : x ∈ U.subLat L ↔ U.incl x ∈ L := .rfl

def subSub (V : T.Sub) (h : V ≤ U) : U.sub.Sub where
  sg := V.sg.comap U.incl.toAdd
  adm := U.adm_sub (P := (· ∈ V)) (V.adm.congr fun _ => ⟨fun k => ⟨h k,k⟩, And.right⟩)
  rolls s := fun _ hx => V.rolls s hx
  closed x k := V.closed (U.incl x) fun a =>
    let ⟨y,hy,e⟩ := k a; ⟨U.incl y,hy,e⟩

theorem mem_subSub {V h} {x} :
    x ∈ U.subSub V h ↔ U.incl x ∈ V := .rfl

end Conjectures.Bsd.ShaAvImpossibleV1.Tower.Sub



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj
namespace Tower

variable {H : Stage} {M : H.Motion} {T S : Tower M}

theorem descend_add {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (hf : Function.Surjective f) (g : A →+ C)
    (k : ∀ x, f x = 0 → g x = 0) :
    ∃ u : B →+ C, ∀ x, u (f x) = g x := by
  choose r hr using hf
  have h : f.ker ≤ g.ker := fun {x} => k x
  exact ⟨f.liftOfRightInverse r hr ⟨g,h⟩, fun x => DFunLike.congr_fun (f.liftOfRightInverse_comp r hr ⟨g,h⟩) x⟩

namespace Sub
variable (U : T.Sub) {a b c d : ℝ}

def q : T →+ T ⧸ U.sg := QuotientAddGroup.mk' _

theorem qsurj : Function.Surjective U.q := QuotientAddGroup.mk'_surjective _
theorem qeq0 (x) : U.q x = 0 ↔ x ∈ U := QuotientAddGroup.eq_zero_iff _
theorem qeq (x y) : U.q x = U.q y ↔ x-y ∈ U := by rw [← sub_eq_zero, ← map_sub,qeq0]

def qSuf (a) := (T.suf a).map U.q

theorem q_mem {x} (h : x ∈ T.suf a) : U.q x ∈ U.qSuf a :=
  AddSubgroup.mem_map.mpr ⟨x,h,rfl⟩

def qmap (a) : T.suf a →+ U.qSuf a :=
  (U.q.comp (T.suf a).subtype).codRestrict _ (fun x => U.q_mem x.property)

theorem qmap_surj : Function.Surjective (U.qmap a) := by
  intro y
  obtain ⟨x,hx,e⟩ := AddSubgroup.mem_map.mp y.property
  exact ⟨⟨x,hx⟩,Subtype.ext e⟩

theorem qsee_ex (a b) :
    ∃ g : U.qSuf a →+ (U.piece a b).quot,
      ∀ x, g (U.qmap a x) = (U.piece a b).proj (T.see a b x) :=
  descend_add _ U.qmap_surj ((U.piece a b).proj.toAdd.comp (T.see a b)) fun x hx =>
    ((U.piece a b).proj_eq_zero _).mpr
      ⟨x,(U.qeq0 _).mp (congrArg Subtype.val hx),rfl⟩

def qsee (a b) := (U.qsee_ex a b).choose
theorem qsee_qmap (x) :
    U.qsee a b (U.qmap a x) = (U.piece a b).proj (T.see a b x) :=
  (U.qsee_ex a b).choose_spec x

theorem qsee_zero (x) : U.qsee a b x = 0 ↔ x.val ∈ U.qSuf b := by
  obtain ⟨x,rfl⟩ := U.qmap_surj x
  rw [qsee_qmap, Cut.proj_eq_zero]
  change _ ↔ U.q x ∈ U.qSuf b
  constructor
  · rintro ⟨y,hy,e⟩
    refine AddSubgroup.mem_map.mpr ⟨_,(T.see_eq_see ..).mp e.symm, ?_⟩
    rw [map_sub,(U.qeq0 _).mpr hy,sub_zero]
  · intro h
    rcases le_total b a with he|he
    · rw [(T.see_eq_zero x).mpr (T.anti he x.property)]; exact Cut.zero_mem _
    · obtain ⟨y,hy,e⟩ := AddSubgroup.mem_map.mp h
      let z : T.suf a := ⟨y,T.anti he hy⟩
      refine ⟨x-z, (U.qeq ..).mp e.symm, ?_⟩
      rw [map_sub,(T.see_eq_zero z).mpr hy,sub_zero]

theorem qsep (z) (h : ∀ a, z ∈ U.qSuf a) : z = 0 := by
  obtain ⟨x,rfl⟩ := U.qsurj z
  rw [qeq0]
  apply U.closed
  intro a
  obtain ⟨y,hy,e⟩ := AddSubgroup.mem_map.mp (h a)
  exact ⟨_,(U.qeq ..).mp e.symm, by simpa using hy⟩

theorem qcomplete (z : ℕ → T ⧸ U.sg) (h : ∀ n : ℕ, z (n+1) - z n ∈ U.qSuf n) :
    ∃ y, ∀ n : ℕ, y - z n ∈ U.qSuf n := by
  choose w hw e using fun n => AddSubgroup.mem_map.mp (h n)
  obtain ⟨x,hx⟩ := U.qsurj (z 0)
  let t : ℕ → T := Nat.rec x (fun n a => w n + a)
  have step n : t (n+1) = w n + t n := rfl
  have qt n : U.q (t n) = z n := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [step,map_add,e,ih,sub_add_cancel]
  obtain ⟨y,hy⟩ := T.complete t (fun n => by simpa [step] using hw n)
  exact ⟨U.q y, fun n => by simpa only [map_sub,qt] using U.q_mem (hy n)⟩

def qrun (s : ℝ) : T ⧸ U.sg →+ T ⧸ U.sg :=
  QuotientAddGroup.map _ _ (T.run s) (fun _ h => U.rolls s h)
theorem qrun_q (s) (x) : U.qrun s (U.q x) = U.q (T.roll s x) := rfl

theorem qslide (s a b) :
    ∃ f, M.Semi s (U.piece a b).quot (U.piece (a+s) (b+s)).quot f ∧
      ∀ x, f ((U.piece a b).proj x) =
        (U.piece (a+s) (b+s)).proj (T.slide s a b x) := by
  let g : Stage.Obj.Hom (M.twist s (T.bar a b)) (T.bar (a+s) (b+s)) :=
    ⟨_,Motion.as_src.mp (T.semi_slide s a b)⟩
  let k : T.bar a b →+ _ := (U.piece _ _).proj.toAdd.comp g.toAdd
  obtain ⟨f,h⟩ := descend_add (U.piece a b).proj.toAdd (U.piece a b).proj_surjective k
    (fun x hx => ((U.piece _ _).proj_eq_zero _).mpr
      (U.slide_mem_piece s (((U.piece _ _).proj_eq_zero _).mp hx)))
  refine ⟨f, Motion.of_surj (U.piece _ _).proj (U.piece _ _).proj_surjective ?_, h⟩
  have heq : (fun x => f ((U.piece a b).proj x)) = (fun x => (U.piece (a+s) (b+s)).proj (T.slide s a b x)) :=
    funext fun x => h x
  rw [heq]
  exact (T.semi_slide s a b).post (U.piece (a+s) (b+s)).proj.isHom

def quot : Tower M where
  α := T ⧸ U.sg
  suf := U.qSuf
  run := U.qrun
  anti _ _ h := AddSubgroup.map_mono (T.anti h)
  cover z := by
    obtain ⟨x,rfl⟩ := U.qsurj z
    obtain ⟨a,h⟩ := T.cover x
    exact ⟨a,U.q_mem h⟩
  sep := U.qsep
  complete := U.qcomplete
  run_zero z := by obtain ⟨x,rfl⟩ := U.qsurj z; rw [qrun_q,roll_zero]
  run_add s t z := by
    obtain ⟨x,rfl⟩ := U.qsurj z
    rw [qrun_q,qrun_q,qrun_q,roll_roll]
  run_mem s := by
    intro x a h
    obtain ⟨_,k,rfl⟩ := AddSubgroup.mem_map.mp h
    rw [qrun_q]
    exact U.q_mem (T.roll_mem _ k)
  bar a b := (U.piece a b).quot
  see := U.qsee
  surj a b := by
    intro z
    obtain ⟨y,rfl⟩ := (U.piece a b).proj_surjective z
    obtain ⟨x,rfl⟩ := T.surj _ _ y
    exact ⟨_,U.qsee_qmap x⟩
  see_eq_zero := U.qsee_zero
  trim_ex ha hb := by
    refine ⟨(T.trim ha hb).quotMap _ _ (U.trim_map_piece ha hb), fun z => ?_⟩
    obtain ⟨x,rfl⟩ := U.qmap_surj z
    rw [qsee_qmap,Obj.Hom.quotMap_proj,trim_see,← qsee_qmap]
    rfl
  slide_ex s a b := by
    obtain ⟨f,h,e⟩ := U.qslide s a b
    refine ⟨f,h,fun z => ?_⟩
    obtain ⟨x,rfl⟩ := U.qmap_surj z
    rw [qsee_qmap,e,slide_see,← qsee_qmap]
    rfl

def proj : Tower.Hom (T) (U.quot) :=
  ⟨U.q, fun _ _ => rfl, Safe.aligned fun _ _ =>
    ⟨(U.piece _ _).proj, fun x => ⟨U.q_mem x.property,(U.qsee_qmap x).symm⟩⟩⟩

theorem proj_surjective : Function.Surjective U.proj := U.qsurj
theorem proj_eq_zero (x) : U.proj x = 0 ↔ x ∈ U := U.qeq0 x

theorem mem_quot_suf {z} : z ∈ U.quot.suf a ↔ ∃ x ∈ T.suf a, U.proj x = z := .rfl

theorem rolls_proj {G : AddSubgroup T} {s}
    (h : ∀ ⦃x⦄, x ∈ G → T.roll s x ∈ G) :
    ∀ ⦃z⦄, z ∈ G.map U.proj.toAdd → U.quot.roll s z ∈ G.map U.proj.toAdd := by
  rintro _ ⟨_,hx,rfl⟩
  exact ⟨_,h hx,rfl⟩

def quotLat (L : T.Lat) : U.quot.Lat where
  sg := L.sg.map U.proj.toAdd
  adm := L.adm.image _ (fun _ h => L.upper.choose_spec h) U.proj.safe
  lower := let ⟨a,h⟩ := L.lower; ⟨a,AddSubgroup.map_mono h⟩
  upper := let ⟨a,h⟩ := L.upper; ⟨a,AddSubgroup.map_mono h⟩
  rolls h := U.rolls_proj (L.rolls h)

theorem mem_quotLat {L} {z} :
    z ∈ U.quotLat L ↔ ∃ x ∈ L, U.proj x = z := .rfl

theorem proj_mem_image {V : T.Sub} (h : U ≤ V) (x) :
    U.proj x ∈ V.sg.map U.proj.toAdd ↔ x ∈ V := by
  constructor
  · rintro ⟨y,hy,e⟩
    simpa using V.add_mem (h ((U.qeq x y).mp e.symm)) hy
  · exact fun hx => ⟨_,hx,rfl⟩

def quotSub (V : T.Sub) (h : U ≤ V) : U.quot.Sub where
  sg := V.sg.map U.proj.toAdd
  rolls s := U.rolls_proj (V.rolls s)
  adm := by
    intro a b
    refine ⟨(U.piece a b).proj.map (V.piece a b), fun z => ?_⟩
    trans (∃ y ∈ V.piece a b, (U.piece a b).proj y = z)
    · exact Obj.Hom.mem_map
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨U.qmap a x,⟨_,hx,rfl⟩, U.qsee_qmap x⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨x,rfl⟩ := U.qmap_surj y
      exact ⟨_,⟨x,(U.proj_mem_image h _).mp hy,rfl⟩,(U.qsee_qmap x).symm⟩
  closed z k := by
    obtain ⟨x,rfl⟩ := U.proj_surjective z
    rw [proj_mem_image _ h]
    apply V.closed
    intro a
    obtain ⟨y,hy,k⟩ := k a
    obtain ⟨w,hw,e⟩ := U.mem_quot_suf.mp k
    exact ⟨x-w, (U.proj_mem_image h _).mp (by simpa [map_sub,e] using hy), by simpa using hw⟩

theorem proj_mem_quotSub {V h} {x} :
    U.proj x ∈ U.quotSub V h ↔ x ∈ V := U.proj_mem_image h x

end Conjectures.Bsd.ShaAvImpossibleV1.Tower.Sub



section
noncomputable section

open Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1.Stage.Motion

open Obj

variable {H : Stage} (M : H.Motion) {X Y : H.Obj} (s : ℝ)

def twistCut (U : X.Cut) : (M.twist s X).Cut :=
  ⟨U.sg, (M.tw_adm ..).mpr U.adm⟩

def untwistCut (U : (M.twist s X).Cut) : X.Cut :=
  ⟨U.sg, (M.tw_adm ..).mp U.adm⟩

def twistMap (f : Stage.Obj.Hom (X) (Y)) : Stage.Obj.Hom (M.twist s X) (M.twist s Y) :=
  ⟨f, as_src.mp ((M.push s Y).pre f.isHom)⟩

theorem mem_twistCut {U : X.Cut} {a} : a ∈ M.twistCut s U ↔ a ∈ U := Iff.rfl
theorem mem_untwistCut {U : (M.twist s X).Cut} {a} :
    a ∈ M.untwistCut s U ↔ a ∈ U := Iff.rfl

theorem twistMap_apply (f : Stage.Obj.Hom (X) (Y)) (a) : M.twistMap s f a = f a := rfl

theorem range_twistMap (f : Stage.Obj.Hom (X) (Y)) :
    (M.twistMap s f).range = M.twistCut s f.range := rfl

theorem len_twistCut (U : X.Cut) :
    len (M.twistCut s U) = len U := by
  have h := Hom.len_map_of_injective (f := M.twistMap s U.incl) U.incl_injective ⊤
  rw [Hom.map_top, range_twistMap, Cut.range_incl] at h
  exact h.trans (by rw [Obj.len_top, M.vol_twist, U.vol_sub])

end Conjectures.Bsd.ShaAvImpossibleV1.Stage.Motion



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1.StagePortal
open Stage Stage.Obj

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage} {P : StagePortal s C D}
variable {X Y Z : ObFam C} {x y z : D.Obj}
variable (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)

def trivialSwing (P : StagePortal s C D)
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (u : ℝ) (hu : 0 < u) :
    P.Swing (fun i => (C i).trivialMotion (w i) (hw i)) (D.trivialMotion u hu) where
  mapSemi l m _ f hf := (l.map m fun i => ⟨f i, hf i⟩).toAdd
  semi l m _ f hf := (l.map m fun i => ⟨f i, hf i⟩).isHom
  mapSemi_zero _ _ _ := rfl
  mapSemi_comp l m n _ _ f hf g hg :=
    congrArg Hom.toAdd (l.map_comp m n (fun i => ⟨g i, hg i⟩) (fun i => ⟨f i, hf i⟩))

theorem trivialSwing_mapSemi (w hw u hu t f hf) :
    (P.trivialSwing w hw u hu).mapSemi l m t f hf =
      (l.map m (fun i => ⟨f i, hf i⟩)).toAdd := rfl

namespace Swing

variable {M : ∀ i, (C i).Motion} {N : D.Motion} (W : P.Swing M N)
variable (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)

theorem mapSemi_congr {t t' f f' hf hf'} (ht : t = t') (h : ∀ i, f i = f' i) :
    W.mapSemi l m t f hf = W.mapSemi l m t' f' hf' := by
  cases ht; cases funext h; rfl

theorem mapSemi_pre (t : ℝ) (f : X.Arrow Y) (g : ∀ i, Y i → Z i)
    (hg : ∀ i, (M i).Semi t _ _ (g i)) :
    W.mapSemi l n t (fun i a => g i (f i a))
      (fun i => without_expected_type (hg i).pre (f i).isHom) =
    (W.mapSemi m n t g hg).comp (l.map m f).toAdd := by
  rw [← W.mapSemi_zero, ← W.mapSemi_comp]
  exact W.mapSemi_congr _ _ (zero_add _).symm fun _ => rfl

theorem mapSemi_post (t : ℝ) (f : ∀ i, X i → Y i)
    (hf : ∀ i, (M i).Semi t _ _ (f i)) (g : Y.Arrow Z) :
    W.mapSemi l n t (fun i a => g i (f i a))
      (fun i => without_expected_type (hf i).post (g i).isHom) =
    (m.map n g).toAdd.comp (W.mapSemi l m t f hf) := by
  rw [← W.mapSemi_zero, ← W.mapSemi_comp]
  exact W.mapSemi_congr _ _ (add_zero _).symm fun _ => rfl

section

variable {t : ℝ} {z : D.Obj} (k : P.Link (fun i => (M i).twist t (X i)) z)

private def pushFn : x →+ z :=
  W.mapSemi l k t (fun _ a => a) fun i => (M i).push ..

private def pullFn : z →+ x :=
  W.mapSemi k l (-t) (fun _ a => a) fun i => (M i).pull ..

private theorem pull_push (a) : W.pullFn l k (W.pushFn l k a) = a := by
  change ((W.pullFn l k).comp (W.pushFn l k)) a = x.id.toAdd a
  congr 1
  unfold pushFn pullFn
  rw [← W.mapSemi_comp l k l t (-t) (fun _ a => a) (fun i => (M i).push ..) (fun _ a => a) (fun i => (M i).pull ..),
    ← l.map_id, ← W.mapSemi_zero]
  exact W.mapSemi_congr _ _ (add_neg_cancel _) fun _ => rfl

private theorem push_pull (a) : W.pushFn l k (W.pullFn l k a) = a := by
  change ((W.pushFn l k).comp (W.pullFn l k)) a = z.id.toAdd a
  congr 1
  unfold pushFn pullFn
  rw [← W.mapSemi_comp k l k (-t) t (fun _ a => a) (fun i => (M i).pull ..) (fun _ a => a) (fun i => (M i).push ..),
    ← k.map_id, ← W.mapSemi_zero]
  exact W.mapSemi_congr _ _ (neg_add_cancel _) fun _ => rfl

private def twistIso : Stage.Obj.Iso (N.twist t x) z where
  hom := ⟨W.pushFn l k, Motion.as_src.mp (W.semi ..)⟩
  bijective :=
    ⟨Function.LeftInverse.injective (W.pull_push l k),
     Function.RightInverse.surjective (W.push_pull l k)⟩

end

theorem exists_twist (t : ℝ) :
    ∃ k : P.Link (fun i => (M i).twist t (X i)) (N.twist t x),
      ∀ a, W.mapSemi l k t (fun _ a => a) (fun i => (M i).push ..) a = a := by
  have : s.Fits (fun i => (M i).twist t (X i)) :=
    l.bound.congr fun _ => Motion.vol_twist.symm
  let k := P.root this
  let e := W.twistIso l k
  refine ⟨k.relink e.symm, fun a => ?_⟩
  have h := W.mapSemi_post l k (k.relink e.symm) t
    (fun _ a => a) (fun i => (M i).push ..) (fun i => ((M i).twist t _).id)
  rw [k.map_relink] at h
  exact (DFunLike.congr_fun h a).trans (e.symm_apply_apply a)

def twist (t : ℝ) : P.Link (fun i => (M i).twist t (X i)) (N.twist t x) :=
  (W.exists_twist l t).choose

theorem mapSemi_twist (t : ℝ) (a) :
    W.mapSemi l (W.twist l t) t (fun _ a => a) (fun i => (M i).push ..) a = a :=
  (W.exists_twist l t).choose_spec _

theorem mapSemi_as_src (t f hf) :
    W.mapSemi l m t f hf =
      ((W.twist l t).map m (fun i => ⟨f i, Motion.as_src.mp (hf i)⟩)).toAdd := by
  ext a
  have h := DFunLike.congr_fun (W.mapSemi_post l (W.twist l t) m t
    (fun _ a => a) (fun i => (M i).push ..)
    (fun i => ⟨f i, Motion.as_src.mp (hf i)⟩)) a
  rw [AddMonoidHom.comp_apply, mapSemi_twist] at h
  exact h

theorem twist_map (t : ℝ) (f : X.Arrow Y) :
    (W.twist l t).map (W.twist m t) (fun i => (M i).twistMap t (f i)) =
      N.twistMap t (l.map m f) := Hom.ext fun a => by
  have h := DFunLike.congr_fun (W.mapSemi_pre l m (W.twist m t) t f
    (fun _ a => a) (fun i => (M i).push ..)) a
  change (W.mapSemi l (W.twist m t) t (fun i a => (f i) a) _) a =
    W.mapSemi m (W.twist m t) t (fun _ a => a) _ ((l.map m f) a) at h
  rw [W.mapSemi_twist] at h
  have h' := DFunLike.congr_fun
    (W.mapSemi_as_src l (W.twist m t) t (fun i a => (f i) a)
      (fun i => ((M i).push t (Y i)).pre (f i).isHom)) a
  exact h'.symm.trans h

theorem twist_cut (t : ℝ) (U : X.Cuts) :
    (W.twist l t).cut (fun i => (M i).twistCut t (U i)) =
      N.twistCut t (l.cut U) := by
  have h : s.Fits (fun i => (U i).sub) :=
    (l.reads_len U).bound.congr fun i => (U i).vol_sub.symm
  have := (W.twist (P.root h) t).cut_range (W.twist l t)
    (fun i => (M i).twistMap t (U i).incl)
  rw [twist_map, Motion.range_twistMap, ← Link.cut_range] at this
  simpa only [Motion.range_twistMap, Cut.range_incl] using this

theorem image (t f hf) (U : X.Cuts) (V : Y.Cuts)
    (h : ∀ i a, a ∈ V i ↔ ∃ b ∈ U i, f i b = a) (a) :
    a ∈ m.cut V ↔ ∃ b ∈ l.cut U, W.mapSemi l m t f hf b = a := by
  rw [mapSemi_as_src]
  let g : ∀ i, Stage.Obj.Hom ((M i).twist t (X i)) (Y i) :=
    fun i => ⟨f i, Motion.as_src.mp (hf i)⟩
  have hv : V = fun i => (g i).map ((M i).twistCut t (U i)) :=
    funext fun i => Cut.ext (h i)
  rw [hv, (W.twist l t).cut_map, twist_cut]
  rfl

theorem sends (t f hf) (U : X.Cuts) (V : Y.Cuts)
    (h : ∀ i a, a ∈ U i → f i a ∈ V i) {a} (ha : a ∈ l.cut U) :
    W.mapSemi l m t f hf a ∈ m.cut V := by
  rw [mapSemi_as_src]
  let g : ∀ i, Stage.Obj.Hom ((M i).twist t (X i)) (Y i) :=
    fun i => ⟨f i, Motion.as_src.mp (hf i)⟩
  have he : N.twistCut t (l.cut U) ≤
      ((W.twist l t).map m g).comap (m.cut V) := by
    rw [← twist_cut, ← Link.cut_comap]
    exact Link.cut_mono _ (fun i => h i)
  exact he ha

theorem mapSemi_congr' [D.Strict] {t t' f f' hf hf'} (ht : t = t')
    (h : ∀ᶠ i in s.filter, f i = f' i) :
    W.mapSemi l m t f hf = W.mapSemi l m t' f' hf' := by
  subst t'
  rw [mapSemi_as_src, mapSemi_as_src]
  apply congrArg
  apply Link.map_congr'
  exact h.mono fun _ e => Hom.ext fun a => congrFun e a

end Swing
end Conjectures.Bsd.ShaAvImpossibleV1.StagePortal