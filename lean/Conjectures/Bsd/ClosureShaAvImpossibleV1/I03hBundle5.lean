import Conjectures.Bsd.ClosureShaAvImpossibleV1.I01ArBase
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I01bArRank
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03Stage
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03bMotion
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03cPortal
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03dBundle1
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03eBundle2
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03fBundle3
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03gBundle4



section
noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1.Tower.Hom
open Stage Filter
variable {D : Stage} {M : D.Motion} {T S : Tower M}

def Reflects (f : Tower.Hom (T) (S)) (L : T.Lat) (K : S.Lat) : Prop :=
  ∀ x, f x ∈ K ↔ x ∈ L

variable {f : Tower.Hom (T) (S)} {L : T.Lat} {K : S.Lat}

theorem Sends.reflects (hf : f.Sends L K)
    (h : ∀ d, 0 ≤ d → ∀ x ∈ L, f x ∈ K.down d → x ∈ L.down d) :
    f.Reflects L K := by
  intro x
  refine ⟨fun hx => ?_,fun e => hf e⟩
  obtain ⟨a,xa,ha⟩ := ((L.ev_mem_down x).and (eventually_le_atBot 0)).exists
  obtain ⟨y,hy,rfl⟩ := Lat.mem_down.mp xa
  rw [f.map_roll] at hx
  have t : f y ∈ K.down (-a) := by
    rw [← Lat.roll_mem_down (s:=a),Lat.down_down,neg_add_cancel, Lat.down_zero]
    exact hx
  have := h _ (neg_nonneg.mpr ha) _ hy t
  rwa [← Lat.roll_mem_down (s:=a),Lat.down_down,neg_add_cancel, Lat.down_zero] at this

namespace Reflects

theorem down (h : f.Reflects L K) (d) :
    f.Reflects (L.down d) (K.down d) := by
  intro x
  obtain ⟨x,rfl⟩ := (T.roll d).surjective x
  rw [f.map_roll,Lat.roll_mem_down,Lat.roll_mem_down,h x]

theorem injective (h : f.Reflects L K) : Function.Injective f := by
  intro x y e
  apply sub_eq_zero.mp
  exact L.sep_down fun b => (h.down b _).mp (by rw [map_sub, e, sub_self]; exact (K.down b).zero_mem)

def range (h : f.Reflects L K) : S.Sub where
  sg := f.toAdd.range
  rolls := by
    rintro s _ ⟨x,rfl⟩
    exact ⟨_,f.map_roll ..⟩
  adm a b := by
    obtain ⟨d,k⟩ := ((S.tail a).ev_le_down K).exists
    obtain ⟨c,l⟩ := (L.down d).upper
    refine (Adm.top.project ((Reads.see a b).pre f.safe) c).congr (fun _ => ?_)
    constructor
    · rintro ⟨x,_,_,e⟩
      exact ⟨_,⟨x,rfl⟩,e⟩
    · rintro ⟨⟨y,hy⟩,⟨x,rfl⟩,e⟩
      exact ⟨⟨x,l ((h.down d x).mp (k hy))⟩, trivial,hy,e⟩
  closed y t := by
    have e (n : ℕ) : ∃ x, y - f x ∈ K.down n := by
      obtain ⟨a,k⟩ := (K.down n).lower
      obtain ⟨_,⟨x,rfl⟩,hy⟩ := t a
      exact ⟨x,k hy⟩
    choose x hx using e
    have step (n : ℕ) : x (n+1) - x n ∈ L.down n := by
      rw [← h.down, map_sub]
      simpa using (K.down n).sub_mem (hx n)
        (K.down_anti (Nat.cast_le.mpr n.le_succ) (hx (n+1)))
    obtain ⟨u,hu⟩ := L.complete x step
    refine ⟨u, show f u = y from sub_eq_zero.mp (K.sep_down fun b => ?_)⟩
    obtain ⟨n,hn⟩ := exists_nat_gt b
    apply K.down_anti hn.le
    simpa using (K.down n).sub_mem ((h.down n _).mpr (hu n)) (hx n)

theorem mem_range (h : f.Reflects L K) {y} : y ∈ h.range ↔ ∃ x, f x = y := Iff.rfl

end Conjectures.Bsd.ShaAvImpossibleV1.Tower.Hom.Reflects



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj Tower

namespace Tower

variable {H : Stage} {M : H.Motion}
variable {T S R : Tower M} {L K : T.Lat} {A B : S.Lat} {P Q : R.Lat}

namespace Hom

variable {f g : Tower.Hom (T) (S)}

open Classical in

def peek (f : Tower.Hom (T) (S)) (L K : T.Lat) (A B : S.Lat) : Stage.Obj.Hom (L.window K) (A.window B) :=
  if h : f.Sends L A ∧ f.Sends K B then f.win h.1 h.2 else 0

theorem peek_eq (h : f.Sends L A) (k : f.Sends K B) :
    f.peek L K A B = f.win h k := dite_eq_left ⟨h, k⟩

theorem peek_cls (h : f.Sends L A) (k : f.Sends K B) (x) :
    f.peek L K A B (L.cls K x) = A.cls B ⟨_, h x.property⟩ := by
  rw [peek_eq h k, win_cls]

theorem comp_peek {g : Tower.Hom (S) (R)} (h : f.Sends L A) (k : f.Sends K B)
    (p : g.Sends A P) (q : g.Sends B Q) :
    (g.comp f).peek L K P Q = (g.peek A B P Q).comp (f.peek L K A B) := by
  apply Obj.Hom.ext; intro z
  obtain ⟨x, rfl⟩ := L.cls_surj K z
  rw [Obj.Hom.comp_apply, peek_cls h k, peek_cls p q]
  exact peek_cls (f := g.comp f) (L := L) (K := K) (A := P) (B := Q) (fun _ hx => p (h hx)) (fun _ hx => q (k hx)) _

theorem add_peek (h : f.Sends L A) (k : f.Sends K B)
    (p : g.Sends L A) (q : g.Sends K B) :
    (f + g).peek L K A B = f.peek L K A B + g.peek L K A B := by
  have u : (f+g).Sends L A := fun _ hx => A.add_mem (h hx) (p hx)
  have v : (f+g).Sends K B := fun _ hx => B.add_mem (k hx) (q hx)
  apply Obj.Hom.ext; intro z
  obtain ⟨x, rfl⟩ := L.cls_surj K z
  rw [peek_cls u v, Obj.Hom.add_apply, peek_cls h k, peek_cls p q, ← map_add]
  rfl

end Hom

namespace Lat

variable {A B C D : T.Lat}

open Classical in

def peekShift (t : ℝ) (L K A B : T.Lat) : L.window K → A.window B :=
  if h : L.down t ≤ A ∧ K.down t ≤ B then shiftWin t h.1 h.2 else 0

theorem semi_peekShift (t : ℝ) (L K A B : T.Lat) :
    M.Semi t _ _ (peekShift t L K A B) := by
  unfold peekShift
  split
  · exact semi_shiftWin ..
  · exact Motion.as_src.mpr (show IsHom _ _ _ from
      (0 : Stage.Obj.Hom ((M.twist _ _)) (_)).isHom)

theorem peekShift_eq (t : ℝ) (h : L.down t ≤ A) (k : K.down t ≤ B) :
    peekShift t L K A B = shiftWin t h k := dite_eq_left ⟨h, k⟩

abbrev peek (L K A B : T.Lat) : Stage.Obj.Hom (L.window K) (A.window B) :=
  T.id.peek L K A B

theorem peek_eq (h : L ≤ A) (k : K ≤ B) :
    peek L K A B = trim h k := Hom.peek_eq (f := T.id) h k

theorem peekShift_zero (h : L ≤ A) (k : K ≤ B) (x) :
    peekShift 0 L K A B x = peek L K A B x := by
  rw [peekShift_eq 0 (by simpa [Lat.down_zero] using h) (by simpa [Lat.down_zero] using k), shiftWin_zero, peek_eq h k]

theorem peek_id (L K : T.Lat) : peek L K L K = (L.window K).id := by
  apply Obj.Hom.ext; intro z
  obtain ⟨x, rfl⟩ := L.cls_surj K z
  rw [peek_eq le_rfl le_rfl, trim_cls, Obj.id_apply]

theorem peek_comp (h : L ≤ A) (k : K ≤ B) (p : A ≤ C) (q : B ≤ D) :
    (peek A B C D).comp (peek L K A B) = peek L K C D :=
  (Hom.comp_peek (f := T.id) (g := T.id) h k p q).symm

end Lat

namespace Hom
variable {f : Tower.Hom (T) (S)}

theorem peek_square {C D : T.Lat} {P Q : S.Lat}
    (h : f.Sends L A) (k : f.Sends K B)
    (p : f.Sends C P) (q : f.Sends D Q)
    (t : ℝ) (u : L.down t ≤ C) (v : K.down t ≤ D)
    (a : A.down t ≤ P) (b : B.down t ≤ Q) (x) :
    Lat.peekShift t A B P Q (f.peek L K A B x) =
      f.peek C D P Q (Lat.peekShift t L K C D x) := by
  obtain ⟨y, rfl⟩ := L.cls_surj K x
  rw [Lat.peekShift_eq t u v, Lat.peekShift_eq t a b,
    peek_cls h k, Lat.shiftWin_cls, Lat.shiftWin_cls, peek_cls p q]
  exact congrArg (P.cls Q) (Subtype.ext (f.map_roll _ _).symm)

theorem peek_square' {C D : T.Lat} {P Q : S.Lat}
    (h : f.Sends L A) (k : f.Sends K B)
    (p : f.Sends C P) (q : f.Sends D Q)
    (u : L ≤ C) (v : K ≤ D) (a : A ≤ P) (b : B ≤ Q) :
    (Lat.peek A B P Q).comp (f.peek L K A B) =
      (f.peek C D P Q).comp (Lat.peek L K C D) := by
  apply Obj.Hom.ext; intro z
  rw [Obj.Hom.comp_apply, Obj.Hom.comp_apply, ← Lat.peekShift_zero a b, ← Lat.peekShift_zero u v]
  exact peek_square h k p q _ (by simpa [Lat.down_zero]) (by simpa [Lat.down_zero]) (by simpa [Lat.down_zero]) (by simpa [Lat.down_zero]) _

end Hom

namespace Lat

variable {A B C D : T.Lat}

theorem shift_square {P Q : T.Lat} (h : L ≤ A) (k : K ≤ B)
    (p : C ≤ P) (q : D ≤ Q)
    (t : ℝ) (u : L.down t ≤ C) (v : K.down t ≤ D)
    (a : A.down t ≤ P) (b : B.down t ≤ Q) (x) :
    peekShift t A B P Q (peek L K A B x) = peek C D P Q (peekShift t L K C D x) :=
  Hom.peek_square (f := T.id) h k p q t u v a b x

end Lat
end Tower
end Conjectures.Bsd.ShaAvImpossibleV1



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj Tower

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}

abbrev TowerFam (M : ∀ i, (C i).Motion) := ∀ i, Tower (M i)

namespace TowerFam

abbrev Subs (X : TowerFam M) := ∀ i, (X i).Sub
abbrev Lats (X : TowerFam M) := ∀ i, (X i).Lat
abbrev Arrow (X Y : TowerFam M) := ∀ i, Tower.Hom (X i) (Y i)

variable {X Y : TowerFam M}

namespace Lats

abbrev down (L : X.Lats) (t : ℝ) : X.Lats := fun i => (L i).down t
abbrev window (L K : X.Lats) : ObFam C := fun i => (L i).window (K i)

def Near (s : ScoreScale I) (L K : X.Lats) : Prop :=
  (∃ a, ∀ᶠ i in s.filter, L i ≤ (K i).down a) ∧
    (∃ b, ∀ᶠ i in s.filter, (K i).down b ≤ L i)

abbrev peek (L K A B : X.Lats) : (L.window K).Arrow (A.window B) :=
  fun _ => Lat.peek _ _ _ _

end Lats

namespace Arrow

abbrev peek (f : X.Arrow Y) (L K : X.Lats) (A B : Y.Lats) : (L.window K).Arrow (A.window B) :=
  fun i => (f i).peek _ _ _ _

end Arrow
end TowerFam

abbrev ScoreScale.FitsTower (s : ScoreScale I) (X : TowerFam M) :=
  s.Bound fun i => (M i).unit * (X i).rank

namespace StagePortal.Swing

def Resonant (S : P.Swing M N) {X : TowerFam M} {x : Tower N}
    {L K A B : X.Lats} {L' K' A' B' : x.Lat}
    (l : P.Link (L.window K) (L'.window K'))
    (m : P.Link (A.window B) (A'.window B')) (t : ℝ) : Prop :=
  ∀ z, S.mapSemi l m t (fun _ => Lat.peekShift t _ _ _ _) (fun _ => Lat.semi_peekShift ..) z
    = Lat.peekShift t _ _ _ _ z

structure TLink (S : P.Swing M N) (X : TowerFam M) (x : Tower N) where
  root : X.Lats
  Join : X.Lats → x.Lat → Prop
  domain (L) : (∃ L', Join L L') ↔ L.Near s root
  mono {L L' A A'} : Join L L' → Join A A' →
    (∀ᶠ i in s.filter, L i ≤ A i) → L' ≤ A'
  slide {L L'} : Join L L' → ∀ t, Join (L.down t) (L'.down t)
  sub : X.Subs → x.Sub
  window {L L' K K'} : Join L L' → Join K K' →
    P.Link (L.window K) (L'.window K')

  window_cut_lat {L L' K K' A A'} (h : Join L L') (k : Join K K') (ha : Join A A') :
    (window h k).cut (fun i => (A i).cut _ _) = A'.cut _ _
  window_cut_sub {L L' K K'} (h : Join L L') (k : Join K K') (U : X.Subs) :
    (window h k).cut (fun i => (U i).cut _ _) = (sub U).cut _ _
  resonant {L L' K K' A A' B B'} (h : Join L L') (k : Join K K')
    (ha : Join A A') (hb : Join B B') (t : ℝ)
    (p : ∀ᶠ i in s.filter, (L i).down t ≤ A i)
    (q : ∀ᶠ i in s.filter, (K i).down t ≤ B i) :
    S.Resonant (window h k) (window ha hb) t

namespace TLink

variable {X Y Z : TowerFam M} {x y z : Tower N}

def Bound (l : S.TLink X x) (L : X.Lats) : Prop := L.Near s l.root

open Classical in

def lat (l : S.TLink X x) (L : X.Lats) : x.Lat :=
  if h : l.Bound L then ((l.domain L).mpr h).choose else 0

def Bounded (l : S.TLink X x) (m : S.TLink Y y) (f : X.Arrow Y) : Prop :=
  ∃ t, ∀ᶠ i in s.filter, (f i).Sends (l.root i) ((m.root i).down t)

structure Maps (l : S.TLink X x) (m : S.TLink Y y)
    (f : X.Arrow Y) (f' : Tower.Hom (x) (y)) : Prop where
  bounded : l.Bounded m f
  sends {L L' A A'} (h : l.Join L L') (ha : m.Join A A')
    (p : ∀ᶠ i in s.filter, (f i).Sends (L i) (A i)) :
    f'.Sends L' A'
  peek {L L' K K' A A' B B'} (h : l.Join L L') (k : l.Join K K')
    (ha : m.Join A A') (hb : m.Join B B')
    (p : ∀ᶠ i in s.filter, (f i).Sends (L i) (A i))
    (q : ∀ᶠ i in s.filter, (f i).Sends (K i) (B i)) :
    (l.window h k).map (m.window ha hb) (f.peek L K A B) = f'.peek L' K' A' B'

def map (l : S.TLink X x) (m : S.TLink Y y) (f : X.Arrow Y) : Tower.Hom (x) (y) :=
  Classical.epsilon (l.Maps m f)

end StagePortal.Swing.TLink
end Conjectures.Bsd.ShaAvImpossibleV1



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj Tower

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}

namespace StagePortal.Swing

structure Grid (S : P.Swing M N) {X : TowerFam M} {x : Tower N}
    (R : X.Lats) (R' : x.Lat) where
  cell (a b) : P.Link ((R.down a).window (R.down b)) ((R'.down a).window (R'.down b))
  resonant (t) {a b c d} (ha : c ≤ a+t) (hb : d ≤ b+t) :
    S.Resonant (cell a b) (cell c d) t

end StagePortal.Swing
end Conjectures.Bsd.ShaAvImpossibleV1



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj Tower

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}

namespace TowerFam.Lats
variable {X : TowerFam M} {L K A : X.Lats}

theorem Near.lower (h : L.Near s K) :
    ∀ᶠ b in atTop, ∀ᶠ i in s.filter, (K i).down b ≤ L i :=
  let ⟨b, hb⟩ := h.2
  (eventually_ge_atTop b).mono fun _ hc => hb.mono fun i he => ((K i).down_anti hc).trans he

theorem Near.upper (h : L.Near s K) :
    ∀ᶠ a in atBot, ∀ᶠ i in s.filter, L i ≤ (K i).down a :=
  let ⟨a, ha⟩ := h.1
  (eventually_le_atBot a).mono fun _ hc => ha.mono fun i he => he.trans ((K i).down_anti hc)

theorem Near.refl (L : X.Lats) : L.Near s L :=
  ⟨⟨0, Eventually.of_forall fun _ => by rw [Lat.down_zero]⟩, ⟨0, Eventually.of_forall fun _ => by rw [Lat.down_zero]⟩⟩

theorem Near.symm (h : L.Near s K) : K.Near s L := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := h
  exact ⟨⟨-b, hb.mono fun i e => by simpa [Lat.down_down, Lat.down_zero] using Lat.down_mono (-b) e⟩,
    ⟨-a, ha.mono fun i e => by simpa [Lat.down_down, Lat.down_zero] using Lat.down_mono (-a) e⟩⟩

theorem Near.trans (h : L.Near s K) (k : K.Near s A) : L.Near s A := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := h
  obtain ⟨⟨c, hc⟩, d, hd⟩ := k
  refine ⟨⟨c+a, ?_⟩, ⟨d+b, ?_⟩⟩
  · filter_upwards [ha, hc] with i u v
    rw [← Lat.down_down]
    exact u.trans (Lat.down_mono a v)
  · filter_upwards [hb, hd] with i u v
    rw [← Lat.down_down]
    exact (Lat.down_mono b v).trans u

theorem down_near (L : X.Lats) (t : ℝ) : (L.down t).Near s L :=
  ⟨⟨t, Eventually.of_forall fun _ => le_rfl⟩, ⟨t, Eventually.of_forall fun _ => le_rfl⟩⟩

end TowerFam.Lats

namespace StagePortal.Swing.TLink

variable {X Y Z : TowerFam M} {x y z : Tower N}
variable {l : S.TLink X x} {m : S.TLink Y y} {n : S.TLink Z z}
variable {L K : X.Lats} {L' K' : x.Lat} {A B : Y.Lats} {A' B' : y.Lat}
variable {f g : X.Arrow Y} {f' g' : Tower.Hom (x) (y)}

theorem bound_root (l : S.TLink X x) : l.Bound l.root := .refl _

theorem Bound.join (h : l.Bound L) : l.Join L (l.lat L) := by
  rw [lat, dite_eq_left h]
  exact ((l.domain L).mpr h).choose_spec

theorem Join.bound (h : l.Join L L') : l.Bound L := (l.domain L).mp ⟨_, h⟩

theorem join_root (l : S.TLink X x) : l.Join l.root (l.lat l.root) := l.bound_root.join

theorem Join.down (h : l.Join L L') (t : ℝ) :
    l.Join (fun i => (L i).down t) (L'.down t) := l.slide h t

theorem Bound.down (h : l.Bound L) (t : ℝ) : l.Bound (fun i => (L i).down t) :=
  (h.join.down t).bound

theorem Bound.root_near (h : l.Bound L) : L.Near s l.root := h

theorem Bound.near (h : l.Bound L) (k : l.Bound K) : L.Near s K :=
  h.root_near.trans k.root_near.symm

theorem Join.near (h : l.Join L L') (k : l.Join K K') : L.Near s K :=
  h.bound.near k.bound

theorem Bound.of_near (h : l.Bound L) (k : K.Near s L) : l.Bound K := k.trans h

theorem Bound.between {R : X.Lats} (h : l.Bound L) (k : l.Bound K)
    (u : ∀ᶠ i in s.filter, L i ≤ R i) (v : ∀ᶠ i in s.filter, R i ≤ K i) : l.Bound R :=
  let ⟨a, ha⟩ := k.1
  let ⟨b, hb⟩ := h.2
  ⟨⟨a, (v.and ha).mono fun _ e => e.1.trans e.2⟩,
    ⟨b, (hb.and u).mono fun _ e => e.1.trans e.2⟩⟩

theorem Bound.congr (h : l.Bound L) (e : ∀ᶠ i in s.filter, L i = K i) : l.Bound K :=
  h.between h (e.mono fun _ he => he.le) (e.mono fun _ he => he.ge)

theorem Join.le (h : l.Join L L') (k : l.Join K K')
    (u : ∀ᶠ i in s.filter, L i ≤ K i) : L' ≤ K' := l.mono h k u

theorem Join.eq (h : l.Join L L') (k : l.Join K K')
    (e : ∀ᶠ i in s.filter, L i = K i) : L' = K' :=
  (h.le k (e.mono fun _ he => he.le)).antisymm (k.le h (e.mono fun _ he => he.ge))

theorem Join.unique (h : l.Join L L') (k : l.Join L K') : L' = K' :=
  h.eq k (Eventually.of_forall fun _ => rfl)

theorem Join.congr (h : l.Join L L') (e : ∀ᶠ i in s.filter, L i = K i) : l.Join K L' :=
  let k := (h.bound.congr e).join
  h.eq k e ▸ k

theorem Join.lat (h : l.Join L L') : l.lat L = L' := h.bound.join.unique h

theorem join_iff : l.Join L L' ↔ l.Bound L ∧ l.lat L = L' :=
  ⟨fun h => ⟨h.bound, h.lat⟩, by rintro ⟨h, rfl⟩; exact h.join⟩

theorem Bound.inf (h : l.Bound L) (k : l.Bound K) :
    l.Bound (fun i => L i ⊓ K i) := by
  obtain ⟨u, hu⟩ := ((h.near k).lower.and (eventually_ge_atTop (0:ℝ))).exists
  exact (k.down u).between k (hu.1.mono fun i hi => le_inf hi ((K i).down_le hu.2))
    (Eventually.of_forall fun _ => inf_le_right)

theorem Bound.sup (h : l.Bound L) (k : l.Bound K) :
    l.Bound (fun i => L i ⊔ K i) := by
  obtain ⟨u, hu⟩ := ((h.near k).upper.and (eventually_le_atBot (0:ℝ))).exists
  exact k.between (k.down u) (Eventually.of_forall fun _ => le_sup_right)
    (hu.1.mono fun i hi => sup_le hi (by simpa [Lat.down_zero] using (K i).down_anti hu.2))

end StagePortal.Swing.TLink
end Conjectures.Bsd.ShaAvImpossibleV1



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj Tower

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}
namespace StagePortal.Swing.TLink

variable {X Y Z : TowerFam M} {x y z : Tower N}
variable {l : S.TLink X x} {m : S.TLink Y y} {n : S.TLink Z z}
variable {L K : X.Lats} {L' K' : x.Lat} {A B : Y.Lats} {A' B' : y.Lat}
variable {f g : X.Arrow Y} {f' g' : Tower.Hom (x) (y)}

theorem bounded_of_sends (h : l.Bound L) (k : m.Bound A)
    (p : ∀ᶠ i in s.filter, (f i).Sends (L i) (A i)) :
    l.Bounded m f := by
  obtain ⟨b, hb⟩ := h.root_near.symm.1
  obtain ⟨a, ha⟩ := k.1
  refine ⟨a+b, ?_⟩
  filter_upwards [p, hb, ha] with i si bi ai
  rw [← Lat.down_down]
  exact (si.down b).mono bi (Lat.down_mono b ai)

theorem Bounded.sends (p : l.Bounded m f) (h : l.Bound L) (k : m.Bound A) :
    ∀ᶠ a in atBot, ∀ᶠ i in s.filter, (f i).Sends (L i) ((A i).down a) := by
  obtain ⟨t, ht⟩ := p
  obtain ⟨b, hb⟩ := h.1
  have v := ((m.bound_root.down (t+b)).near k).upper
  filter_upwards [v] with a ha
  filter_upwards [hb, ht, ha] with i bi ti ai
  exact (ti.down b).mono bi (by rwa [Lat.down_down])

theorem bounded_id (l : S.TLink X x) : l.Bounded l (fun i => (X i).id) :=
  ⟨0, Eventually.of_forall fun _ _ hx => by rwa [Lat.down_zero]⟩

theorem bounded_zero (l : S.TLink X x) (m : S.TLink Y y) :
    l.Bounded m (fun _ => 0) :=
  ⟨0, Eventually.of_forall fun _ _ _ => ((m.root _).down 0).zero_mem⟩

theorem Bounded.congr (p : l.Bounded m f) (e : ∀ᶠ i in s.filter, f i = g i) :
    l.Bounded m g := by
  obtain ⟨t, h⟩ := p
  refine ⟨t, ?_⟩
  filter_upwards [h, e] with i hi ei using ei ▸ hi

theorem Bounded.neg (p : l.Bounded m f) : l.Bounded m (fun i => - f i) :=
  let ⟨t, h⟩ := p
  ⟨t, h.mono fun _ hi => hi.neg⟩

theorem Bounded.add (p : l.Bounded m f) (q : l.Bounded m g) :
    l.Bounded m (fun i => f i + g i) := by
  obtain ⟨t, h, k⟩ := ((p.sends l.bound_root m.bound_root).and (q.sends l.bound_root m.bound_root)).exists
  exact ⟨t, (h.and k).mono fun _ hi => hi.1.add hi.2⟩

theorem Bounded.sub (p : l.Bounded m f) (q : l.Bounded m g) :
    l.Bounded m (fun i => f i - g i) := by simpa only [sub_eq_add_neg] using p.add q.neg

theorem Bounded.comp {g : Y.Arrow Z} (q : m.Bounded n g) (p : l.Bounded m f) :
    l.Bounded n (fun i => (g i).comp (f i)) := by
  obtain ⟨t, h⟩ := p
  obtain ⟨u, k⟩ := (q.sends (m.bound_root.down t) n.bound_root).exists
  exact ⟨u, (h.and k).mono fun _ hi => hi.2.comp hi.1⟩

end StagePortal.Swing.TLink
end Conjectures.Bsd.ShaAvImpossibleV1



section

noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR

namespace Conjectures.Bsd.ShaAvImpossibleV1

open Stage Tower

namespace Tower.Lat
variable {C : Stage} {M : C.Motion} {X : Tower M} {Y : Tower M}
variable {L A : X.Lat} {B K : Y.Lat} {f : Tower.Hom (X) (Y)}

private theorem lat_ext {L K : X.Lat} (h : ∀ x, x ∈ L ↔ x ∈ K) : L = K := by
  cases L; cases K; congr; exact SetLike.ext h

private theorem eq_impose_iff (le : A ≤ L) (p : f.Sends L B) (q : f.Sends A K) :
    A = L.impose f K ↔ Function.Injective (f.peek L A B K) := by
  constructor
  · rintro rfl
    apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨x,rfl⟩ := (L.cls_surj _ x)
    rw [Tower.Hom.peek_cls p q, cls_eq_zero, cls_eq_zero, mem_impose]
    exact fun h => ⟨x.prop,h⟩
  · intro h
    apply lat_ext; intro x
    rw [mem_impose]
    refine ⟨fun hx => ⟨le hx,q hx⟩, fun ⟨hx,hf⟩ => (L.cls_eq_zero A ⟨x,hx⟩).mp (h ?_)⟩
    rw [map_zero,Tower.Hom.peek_cls p q,cls_eq_zero]
    exact hf

variable {ι : Type*}

private theorem imp_empty (L : X.Lat) (f : ι → Tower.Hom (X) (Y)) (K : Y.Lat) :
    L.imposeSet ∅ f K = L := by
  apply lat_ext; intro _; simp [mem_imposeSet]

private theorem imp_insert [DecidableEq ι] (a : ι) (s : Finset ι)
    (L : X.Lat) (f : ι → Tower.Hom (X) (Y)) (K : Y.Lat) :
    L.imposeSet (insert a s) f K = (L.imposeSet s f K).impose (f a) K := by
  apply lat_ext; intro _
  simp only [mem_impose, mem_imposeSet, Finset.forall_mem_insert]
  tauto

end Tower.Lat

namespace StagePortal.Swing.TLink

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N} [D.Strict]
variable {X Y : TowerFam M} {x y : Tower N}
variable {l : S.TLink X x} {m : S.TLink Y y}
variable {L : X.Lats} {K : Y.Lats} {L' : x.Lat} {K' : y.Lat}

theorem Join.impose (h : l.Join L L') (k : m.Join K K')
    {f : X.Arrow Y} {f' : Tower.Hom (x) (y)} (p : l.Maps m f f') :
    l.Join (fun i => (L i).impose (f i) (K i)) (L'.impose f' K') := by
  let A : X.Lats := fun i => (L i).impose (f i) (K i)
  obtain ⟨a,hf,ha⟩ :=
    ((p.bounded.sends h.bound k.bound).and (eventually_le_atBot 0)).exists
  have hl (i) : A i ≤ L i := fun _ hx => hx.1
  have hs (i) : (f i).Sends (A i) (K i) := fun _ hx => hx.2
  have bd : l.Bound A := by
    refine ((h.down (-a)).bound.between h.bound ?_ (.of_forall hl))
    filter_upwards [hf] with i hi
    have hh := hi.down (-a)
    simp only [Lat.down_down, add_neg_cancel, Lat.down_zero] at hh
    have hd : (L i).down (-a) ≤ L i := by
      simpa [Lat.down_zero] using (L i).down_anti (neg_nonneg.mpr ha)
    exact fun _ hx => ⟨hd hx,hh hx⟩
  have e := bd.join
  refine join_iff.mpr ⟨bd,(Lat.eq_impose_iff (e.le h (.of_forall hl))
    (p.sends h (k.down a) hf) (p.sends e k (.of_forall hs))).mpr ?_⟩
  rw [← p.peek h e (k.down a) k hf (.of_forall hs)]
  apply Link.injective'
  filter_upwards [hf] with i hi
  exact (Lat.eq_impose_iff (hl i) hi (hs i)).mp rfl

theorem Join.imposeSet (h : l.Join L L') (k : m.Join K K')
    {ι : Type*} {t : Finset ι}
    {f : ∀ i, ι → Tower.Hom (X i) (Y i)} {f' : ι → Tower.Hom (x) (y)}
    (p : ∀ a ∈ t, l.Maps m (fun i => f i a) (f' a)) :
    l.Join (fun i => (L i).imposeSet t (f i) (K i)) (L'.imposeSet t f' K') := by
  classical
  induction t using Finset.induction_on
  · simp only [Lat.imp_empty]; exact h
  · rename_i a t _ ih
    rw [Finset.forall_mem_insert] at p
    simp only [Lat.imp_insert]
    exact (ih p.2).impose k p.1

end StagePortal.Swing.TLink

end Conjectures.Bsd.ShaAvImpossibleV1



section

open Filter

namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Tower

namespace Tower.Lat
variable {C : Stage} {M : C.Motion} {X : Tower M} {Y : Tower M}
variable {L A : X.Lat} {B K : Y.Lat} {f : Tower.Hom (X) (Y)}

theorem image_sup_iff (le : K ≤ B) (p : f.Sends L B) (q : f.Sends A K) :
    B.sg = L.sg.map f.toAdd ⊔ K.sg ↔ Function.Surjective (f.peek L A B K) := by
  constructor
  · intro h y
    obtain ⟨y, rfl⟩ := B.cls_surj K y
    have hy : (y : Y) ∈ L.sg.map f.toAdd ⊔ K.sg := h ▸ y.property
    obtain ⟨_, ⟨x, hx, rfl⟩, v, hv, e⟩ := AddSubgroup.mem_sup.mp hy
    refine ⟨L.cls A ⟨x, hx⟩, ?_⟩
    rw [Tower.Hom.peek_cls p q, eq_comm, cls_eq_cls]
    change y.val - f x ∈ K
    rw [← e]
    change f x + v - f x ∈ K
    rw [add_sub_cancel_left]
    exact hv
  · intro h
    refine le_antisymm ?_ (sup_le (AddSubgroup.map_le_iff_le_comap.mpr p) le)
    intro y hy
    obtain ⟨x, e⟩ := h (B.cls K ⟨y, hy⟩)
    obtain ⟨x, rfl⟩ := L.cls_surj A x
    rw [Tower.Hom.peek_cls p q, eq_comm, cls_eq_cls] at e

    exact AddSubgroup.mem_sup.mpr ⟨f x, ⟨_, x.property, rfl⟩, _, e, add_sub_cancel ..⟩

end Tower.Lat

namespace StagePortal.Swing.TLink

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N} [D.Strict]
variable {X Y : TowerFam M} {x y : Tower N}
variable {l : S.TLink X x} {m : S.TLink Y y}
variable {L : X.Lats} {B K : Y.Lats} {L' : x.Lat} {B' K' : y.Lat}

theorem Maps.image_sup {f : X.Arrow Y} {f' : Tower.Hom (x) (y)} (p : l.Maps m f f')
    (h : l.Join L L') (k : m.Join K K') (b : m.Join B B')
    (src : ∀ᶠ i in s.filter, (B i).sg = (L i).sg.map (f i).toAdd ⊔ (K i).sg) :
    B'.sg = L'.sg.map f'.toAdd ⊔ K'.sg := by
  have le : ∀ᶠ i in s.filter, K i ≤ B i := src.mono fun i e =>
    show _ ≤ (B i).sg by
      rw [e]; exact le_sup_right
  have send : ∀ᶠ i in s.filter, (f i).Sends (L i) (B i) := src.mono fun i e _ hx =>
    show _ ∈ (B i).sg by
      rw [e]
      exact AddSubgroup.mem_sup_left ⟨_, hx, rfl⟩
  have q (i) : (f i).Sends ((L i).impose (f i) (K i)) (K i) := fun _ hv => hv.2
  refine (Lat.image_sup_iff (k.le b le) (p.sends h b send)
    (p.sends (h.impose k p) k (.of_forall q))).mpr ?_
  rw [← p.peek h (h.impose k p) b k send (.of_forall q)]
  apply Link.surjective'
  filter_upwards [le, send, src] with i hi hfi he
  exact (Lat.image_sup_iff hi hfi (q i)).mp he

end Conjectures.Bsd.ShaAvImpossibleV1.StagePortal.Swing.TLink



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj Tower

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}
namespace StagePortal.Swing.TLink

variable {X Y Z : TowerFam M} {x y z : Tower N}
variable {l : S.TLink X x} {m : S.TLink Y y} {n : S.TLink Z z}
variable {L K : X.Lats} {L' K' : x.Lat} {A B : Y.Lats} {A' B' : y.Lat}
variable {f g : X.Arrow Y} {f' g' : Tower.Hom (x) (y)}

theorem Join.reads_gap (h : l.Join L L') (k : l.Join K K') :
    s.Reads (fun i => (M i).unit * gap (L i) (K i)) (N.unit * gap L' K') := by
  simpa only [TowerFam.Lats.window, Lat.vol_window] using (l.window h k).reads_vol

theorem Join.reads_idx (h : l.Join L L') (k : l.Join K K') :
    s.Reads (fun i => (M i).unit * (L i).idx (K i)) (N.unit * L'.idx K') := by
  have e {H : Stage} {M : H.Motion} {T : Tower M} (L K : T.Lat) :
      L.idx K = gap L K - gap K L := by
    rw [Lat.idx_eq, gap, gap, inf_comm K L, sub_sub_sub_cancel_right]
  simp_rw [e, mul_sub]
  exact (h.reads_gap k).sub (k.reads_gap h)

theorem Join.reads_sub_cut (h : l.Join L L') (k : l.Join K K') (U : X.Subs) :
    s.Reads (fun i => len ((U i).cut (L i) (K i))) (len ((l.sub U).cut L' K')) := by
  rw [← l.window_cut_sub h k]
  exact (l.window h k).reads_len _

theorem Join.reads_sub_idx (h : l.Join L L') (k : l.Join K K') (U : X.Subs) :
    s.Reads (fun i => (M i).unit * (U i).idx (L i) (K i)) (N.unit * (l.sub U).idx L' K') := by
  simp_rw [Tower.Sub.idx, mul_div_cancel₀ _ (M _).pos.ne', mul_div_cancel₀ _ N.pos.ne']
  exact (h.reads_sub_cut k U).sub (k.reads_sub_cut h U)

theorem reads_sub_rank (l : S.TLink X x) (U : X.Subs) :
    s.Reads (fun i => (M i).unit * (U i).rank) (N.unit * (l.sub U).rank) := by
  simpa only [Tower.Sub.idx_down, mul_one] using l.join_root.reads_sub_idx (l.join_root.down 1) U

private theorem le_of_sub_cut_le (_h : l.Join L L') {U V : x.Sub} (k : ∀ a b,
    U.cut (L'.down a) (L'.down b) ≤ V.cut (L'.down a) (L'.down b)) : U ≤ V :=
  Rigid.le_of_cuts (U := U.rigid) (V := V.rigid) _ k

theorem sub_bot (l : S.TLink X x) : l.sub (fun _ => ⊥) = ⊥ := by
  apply le_bot_iff.mp
  apply le_of_sub_cut_le l.join_root
  intro a b
  rw [← l.window_cut_sub (l.join_root.down _) (l.join_root.down _)]
  simp only [Tower.Sub.cut_bot, Link.cut_bot, le_refl]

theorem sub_top (l : S.TLink X x) : l.sub (fun _ => ⊤) = ⊤ := by
  apply top_le_iff.mp
  apply le_of_sub_cut_le l.join_root
  intro a b
  rw [← l.window_cut_sub (l.join_root.down _) (l.join_root.down _)]
  simp only [Tower.Sub.cut_top, Link.cut_top, le_refl]

theorem reads_rank (l : S.TLink X x) :
    s.Reads (fun i => (M i).unit * (X i).rank) (N.unit * x.rank) := by
  simpa only [l.sub_top, Tower.Sub.rank_top] using l.reads_sub_rank (fun _ => ⊤)

theorem fits (l : S.TLink X x) : s.FitsTower X := l.reads_rank.bound

variable [D.Strict]

theorem sub_mono (l : S.TLink X x) {U V : X.Subs}
    (h : ∀ᶠ i in s.filter, U i ≤ V i) : l.sub U ≤ l.sub V := by
  apply le_of_sub_cut_le l.join_root
  intro a b
  rw [← l.window_cut_sub (l.join_root.down _) (l.join_root.down _),
    ← l.window_cut_sub (l.join_root.down _) (l.join_root.down _)]
  exact Link.cut_mono' _ (h.mono fun _ e => Tower.Sub.cut_mono e _ _)

theorem sub_congr (l : S.TLink X x) {U V : X.Subs}
    (e : ∀ᶠ i in s.filter, U i = V i) : l.sub U = l.sub V :=
  (l.sub_mono (e.mono fun _ => Eq.le)).antisymm (l.sub_mono (e.mono fun _ => Eq.ge))

theorem Join.le_iff (h : l.Join L L') (k : l.Join K K') :
    L' ≤ K' ↔ s.Reads (fun i => (M i).unit * gap (L i) (K i)) 0 := by
  rw [← gap_eq_zero]
  constructor
  · intro e; simpa only [e, mul_zero] using h.reads_gap k
  · intro e
    exact (mul_eq_zero.mp ((h.reads_gap k).unique e)).resolve_left N.pos.ne'

theorem Join.inf (h : l.Join L L') (k : l.Join K K') :
    l.Join (fun i => L i ⊓ K i) (L' ⊓ K') := by
  let R := l.lat (fun i => L i ⊓ K i)
  have hr := (h.bound.inf k.bound).join
  suffices R = L' ⊓ K' by rwa [← this]
  have le : R ≤ L' ⊓ K' := le_inf
    (hr.le h (Eventually.of_forall fun _ => inf_le_left))
    (hr.le k (Eventually.of_forall fun _ => inf_le_right))
  have e : gap L' K' = L'.idx R :=
    mul_left_cancel₀ N.pos.ne' (((h.reads_gap k).congr fun i =>
      congrArg (_ * ·) (Lat.idx_eq (L i) (L i ⊓ K i)).symm).unique (h.reads_idx hr))
  rw [Lat.idx_eq, gap] at e
  by_contra n
  exact (strictMono_len (le.lt_of_ne n)).ne (sub_right_injective e.symm)

theorem Join.sup (h : l.Join L L') (k : l.Join K K') :
    l.Join (fun i => L i ⊔ K i) (L' ⊔ K') := by
  let R := l.lat (fun i => L i ⊔ K i)
  have hr := (h.bound.sup k.bound).join
  suffices L' ⊔ K' = R by rwa [this]
  have le : L' ⊔ K' ≤ R := sup_le
    (h.le hr (Eventually.of_forall fun _ => le_sup_left))
    (k.le hr (Eventually.of_forall fun _ => le_sup_right))
  have aux {H : Stage} {M : H.Motion} {T : Tower M} (L K : T.Lat) :
      gap L K = (L ⊔ K).idx K := by
    rw [Lat.idx_eq, gap]; linarith [len_val L K]
  have e : gap L' K' = R.idx K' :=
    mul_left_cancel₀ N.pos.ne' (((h.reads_gap k).congr fun i =>
      congrArg (_ * ·) (aux (L i) (K i))).unique (hr.reads_idx k))
  rw [aux, Lat.idx_eq, Lat.idx_eq] at e
  by_contra n
  exact (strictMono_len (le.lt_of_ne n)).ne (sub_left_injective e)

end StagePortal.Swing.TLink
end Conjectures.Bsd.ShaAvImpossibleV1



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj Tower

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}

namespace StagePortal

theorem Link.square [D.Strict] {X Y Z U : ObFam C} {x y z u : D.Obj}
    (l : P.Link X x) (m : P.Link Y y) (r : P.Link Z z) (n : P.Link U u)
    {p : X.Arrow Y} {q : Z.Arrow U} {f : X.Arrow Z} {g : Y.Arrow U}
    (h : ∀ᶠ i in s.filter, (q i).comp (f i) = (g i).comp (p i)) :
    (r.map n q).comp (l.map r f) = (m.map n g).comp (l.map m p) := by
  rw [← l.map_comp, ← l.map_comp]
  exact l.map_congr' _ h

namespace Swing

theorem square [D.Strict] {X Y Z U : ObFam C} {x y z u : D.Obj}
    (S : P.Swing M N)
    (l : P.Link X x) (m : P.Link Y y) (r : P.Link Z z) (n : P.Link U u)
    (t : ℝ) (p : ∀ i, X i → Y i) (q : ∀ i, Z i → U i)
    (hp : ∀ i, (M i).Semi t _ _ (p i)) (hq : ∀ i, (M i).Semi t _ _ (q i))
    {f : X.Arrow Z} {g : Y.Arrow U}
    (h : ∀ᶠ i in s.filter, ∀ a, q i (f i a) = g i (p i a))

    (a) :
    S.mapSemi r n t q hq (l.map r f a) = m.map n g (S.mapSemi l m t p hp a) := by
  suffices e : (S.mapSemi r n t q hq).comp (l.map r f).toAdd =
      (m.map n g).toAdd.comp (S.mapSemi l m t p hp) from DFunLike.congr_fun e a
  rw [← S.mapSemi_pre, ← S.mapSemi_post]
  exact S.mapSemi_congr' _ _ rfl (h.mono fun _ hi => funext hi)

variable [D.Strict] {X : TowerFam M} {x : Tower N}
variable {L K A B : X.Lats} {L' K' A' B' : x.Lat}

theorem resonant_zero_iff
    {l : P.Link (L.window K) (L'.window K')} {m : P.Link (A.window B) (A'.window B')}
    (h : ∀ᶠ i in s.filter, L i ≤ A i) (k : ∀ᶠ i in s.filter, K i ≤ B i)
    (h' : L' ≤ A') (k' : K' ≤ B') :
    S.Resonant l m 0 ↔ l.map m (L.peek K A B) = L'.peek K' A' B' := by
  have e : S.mapSemi l m 0 (fun _ => Lat.peekShift 0 _ _ _ _)
      (fun _ => Lat.semi_peekShift ..) = (l.map m (L.peek K A B)).toAdd := by
    rw [← S.mapSemi_zero]
    exact S.mapSemi_congr' _ _ rfl ((h.and k).mono fun _ a => funext (Lat.peekShift_zero a.1 a.2))
  simp_rw [Resonant, e, Obj.Hom.toAdd_apply, Lat.peekShift_zero h' k']
  exact ⟨Obj.Hom.ext, by intro h; rw [h]; exact fun _ => rfl⟩

theorem TLink.window_peek {l : S.TLink X x}
    (h : l.Join L L') (k : l.Join K K') (ha : l.Join A A') (hb : l.Join B B')
    (p : ∀ᶠ i in s.filter, L i ≤ A i) (q : ∀ᶠ i in s.filter, K i ≤ B i) :
    (l.window h k).map (l.window ha hb) (L.peek K A B) = L'.peek K' A' B' :=
  (resonant_zero_iff p q (h.le ha p) (k.le hb q)).mp
    (l.resonant h k ha hb 0 (by simpa [Lat.down_zero]) (by simpa [Lat.down_zero]))

theorem TLink.window_trim {l : S.TLink X x}
    (h : l.Join L L') (k : l.Join K K') (ha : l.Join A A') (hb : l.Join B B')
    (p : ∀ i, L i ≤ A i) (q : ∀ i, K i ≤ B i) :
    (l.window h k).map (l.window ha hb) (fun i => Lat.trim (p i) (q i)) =
      Lat.trim (h.le ha (.of_forall p)) (k.le hb (.of_forall q)) := by
  have e : (fun i => Lat.trim (p i) (q i)) = L.peek K A B :=
    funext fun i => (Lat.peek_eq (p i) (q i)).symm
  rw [e, TLink.window_peek h k ha hb (.of_forall p) (.of_forall q)]
  exact Lat.peek_eq _ _

end Swing
end StagePortal
end Conjectures.Bsd.ShaAvImpossibleV1



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj Tower

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}
namespace StagePortal.Swing.TLink

variable {X Y Z : TowerFam M} {x y z : Tower N}
variable {l : S.TLink X x} {m : S.TLink Y y} {n : S.TLink Z z}
variable {L K : X.Lats} {L' K' : x.Lat} {A B : Y.Lats} {A' B' : y.Lat}
variable {f g : X.Arrow Y} {f' g' : Tower.Hom (x) (y)}

structure Anchor (l : S.TLink X x) (m : S.TLink Y y) (f : X.Arrow Y) where
  src : X.Lats
  dst : Y.Lats
  src' : x.Lat
  dst' : y.Lat
  js : l.Join src src'
  jd : m.Join dst dst'
  sends : ∀ᶠ i in s.filter, (f i).Sends (src i) (dst i)

theorem Bounded.anchor (p : l.Bounded m f) : Nonempty (Anchor l m f) :=
  let ⟨t, h⟩ := p
  ⟨_, _, _, _, l.join_root, m.join_root.down t, h⟩

namespace Anchor

variable (a b c d : Anchor l m f)

include a in
theorem bounded : l.Bounded m f :=
  bounded_of_sends a.js.bound a.jd.bound a.sends

def down (a : Anchor l m f) (t : ℝ) : Anchor l m f :=
  ⟨_, _, _, _, a.js.down t, a.jd.down t, a.sends.mono fun _ hi => hi.down t⟩

instance : LE (Anchor l m f) where
  le a b := (∀ᶠ i in s.filter, a.src i ≤ b.src i) ∧ ∀ᶠ i in s.filter, a.dst i ≤ b.dst i

theorem le_down : ∀ᶠ t in atBot, a ≤ b.down t :=
  (a.js.near b.js).upper.and (a.jd.near b.jd).upper

theorem down_le : ∀ᶠ t in atTop, a.down t ≤ b :=
  (b.js.near a.js).lower.and (b.jd.near a.jd).lower

theorem common : ∃ c, a ≤ c ∧ b ≤ c :=
  let ⟨_, h⟩ := ((a.le_down a).and (b.le_down a)).exists
  ⟨_, h⟩

def win : Stage.Obj.Hom (a.src'.window b.src') (a.dst'.window b.dst') :=
  (l.window a.js b.js).map (m.window a.jd b.jd) (f.peek _ _ _ _)

section
variable {a b}

theorem down_mono (h : a ≤ b) (t : ℝ) : a.down t ≤ b.down t :=
  ⟨h.1.mono fun _ hi => Lat.down_mono t hi, h.2.mono fun _ hi => Lat.down_mono t hi⟩

theorem le_src (h : a ≤ b) : a.src' ≤ b.src' := a.js.le b.js h.1
theorem le_dst (h : a ≤ b) : a.dst' ≤ b.dst' := a.jd.le b.jd h.2

end

private theorem self_le : a ≤ a :=
  ⟨.of_forall fun _ => le_rfl, .of_forall fun _ => le_rfl⟩

variable [D.Strict]

theorem win_trim {a b c d : Anchor l m f} (h : a ≤ c) (k : b ≤ d) (z) :
    Lat.trim (le_dst h) (le_dst k) (a.win b z) =
      c.win d (Lat.trim (le_src h) (le_src k) z) := by
  rw [← Lat.peek_eq, ← Lat.peek_eq,
      ← window_peek a.jd b.jd c.jd d.jd h.2 k.2,
      ← window_peek a.js b.js c.js d.js h.1 k.1]
  unfold win
  rw [← Obj.Hom.comp_apply, ← Obj.Hom.comp_apply (g := (l.window c.js d.js).map _ _)]
  refine DFunLike.congr_fun (Link.square _ _ _ _ ?_) z
  filter_upwards [a.sends, b.sends, c.sends, d.sends, h.1, h.2, k.1, k.2]
    with i u v p q s r t e
  exact Tower.Hom.peek_square' u v p q s t r e

theorem win_shift {a b c d : Anchor l m f} (t : ℝ)
    (h : a.down t ≤ c) (k : b.down t ≤ d) (z) :
    Lat.peekShift t _ _ c.dst' d.dst' (a.win b z) =
      c.win d (Lat.peekShift t _ _ c.src' d.src' z) := by
  rw [← m.resonant a.jd b.jd c.jd d.jd t h.2 k.2,
      ← l.resonant a.js b.js c.js d.js t h.1 k.1]
  unfold win
  apply Swing.square
  filter_upwards [a.sends, b.sends, c.sends, d.sends, h.1, h.2, k.1, k.2]
    with i u v p q s r t' e z
  exact Tower.Hom.peek_square u v p q t s t' r e z

structure Fits (a : Anchor l m f) (f' : Tower.Hom (x) (y)) : Prop where
  sends : f'.Sends a.src' a.dst'
  peek (t) : a.win (a.down t) =
    f'.peek a.src' (a.src'.down t) a.dst' (a.dst'.down t)

variable {a b}

theorem Fits.unique_le (h : a.Fits f') (k : b.Fits g') (p : a ≤ b) : f' = g' := by
  apply Tower.Hom.ext; intro z
  obtain ⟨s, hs⟩ := (a.src'.ev_mem_down z).exists
  obtain ⟨w, hw, rfl⟩ := Lat.mem_down.mp hs
  rw [Tower.Hom.map_roll, Tower.Hom.map_roll]
  suffices f' w = g' w by rw [this]
  apply sub_eq_zero.mp
  apply b.dst'.sep_down
  intro t
  have e := win_trim p (down_mono p t)
    (a.src'.cls (a.down t).src' ⟨w, hw⟩)
  rw [Lat.trim_cls, h.peek, k.peek] at e
  erw [Tower.Hom.peek_cls h.sends (h.sends.down t),
       Tower.Hom.peek_cls k.sends (k.sends.down t), Lat.trim_cls] at e
  exact (b.dst'.cls_eq_cls ..).mp e

theorem Fits.peek_any (h : a.Fits f') (k : b.Fits f') :
    a.win b = f'.peek a.src' b.src' a.dst' b.dst' := by
  obtain ⟨t, ht⟩ := (a.down_le b).exists
  apply Obj.Hom.ext; intro z
  obtain ⟨x, rfl⟩ := a.src'.cls_surj b.src' z
  rw [Tower.Hom.peek_cls h.sends k.sends]
  have e := win_trim a.self_le ht (a.src'.cls (a.down t).src' x)
  rw [h.peek] at e
  erw [Tower.Hom.peek_cls h.sends (h.sends.down t), Lat.trim_cls, Lat.trim_cls] at e
  exact e.symm

omit [D.Strict] in
theorem down_zero (a : Anchor l m f) : a.down 0 = a := by
  cases a
  simp only [down, Lat.down_zero]

theorem fits_exists (a : Anchor l m f) : ∃ f', a.Fits f' := by
  have down_le' {r s t} (h : s ≤ r+t) : (a.down r).down t ≤ a.down s :=
    ⟨.of_forall fun _ => Lat.down_down_le _ h, .of_forall fun _ => Lat.down_down_le _ h⟩
  obtain ⟨f', h, k⟩ := Lat.liftHom a.src' a.dst' (fun r s => (a.down r).win (a.down s))
    (by
      intro t r s u v hr hs z
      rw [← Lat.peekShift_eq, ← Lat.peekShift_eq]
      exact (win_shift t (down_le' hr) (down_le' hs) z).symm)
  refine ⟨f', h, fun t => ?_⟩
  have e : (a.down 0).win (a.down t) =
      f'.peek (a.down 0).src' (a.down t).src' (a.down 0).dst' (a.down t).dst' :=
    (k 0 t).symm.trans (Tower.Hom.peek_eq (h.down _) (h.down _)).symm
  rw [down_zero] at e
  exact e

theorem Fits.maps (h : a.Fits f') :
    l.Maps m f f' := by
  have e (b : Anchor l m f) : b.Fits f' := by
    obtain ⟨c, hc, hc'⟩ := a.common b
    obtain ⟨_, hcw⟩ := fits_exists c
    obtain ⟨_, hbw⟩ := fits_exists b
    rwa [h.unique_le hcw hc, ← hbw.unique_le hcw hc']
  refine ⟨a.bounded, ?_, ?_⟩
  · exact fun h k p => (e ⟨_, _, _, _, h, k, p⟩).sends
  · exact fun h k ha hb p q => (e ⟨_, _, _, _, h, ha, p⟩).peek_any (e ⟨_, _, _, _, k, hb, q⟩)

end Anchor
end StagePortal.Swing.TLink
end Conjectures.Bsd.ShaAvImpossibleV1



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj Tower

namespace Tower.Lat

variable {H : Stage} {M : H.Motion} {T : Tower M}
variable {L K A : T.Lat}

theorem peek_ker (h : K ≤ A) :
    (peek L K L A).ker = A.cut L K := by
  rw [peek_eq le_rfl h, ker_trim]

theorem peek_range (h : L ≤ A) :
    (peek L K A K).range = L.cut A K := by
  rw [peek_eq h le_rfl, range_trim]

private theorem cut_eq_top (h : L ≤ A) : A.cut L K = ⊤ := by
  apply top_le_iff.mp
  intro z _
  obtain ⟨x, rfl⟩ := L.cls_surj K z
  exact mem_cut.mpr ⟨_, h x.property, rfl⟩

end Tower.Lat

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}

namespace StagePortal.Swing.Grid

variable [D.Strict] {X : TowerFam M} {x : Tower N} {R : X.Lats} {R' : x.Lat}
variable (G : S.Grid R R')
variable {a b c d : ℝ} {L K A B : X.Lats} {L' K' A' B' : x.Lat}

variable {U V : ∀ i, (X i).Rigid}

theorem cell_peek (ha : c ≤ a) (hb : d ≤ b) :
    (G.cell a b).map (G.cell c d) (TowerFam.Lats.peek _ _ _ _) = Lat.peek _ _ _ _ :=
  (resonant_zero_iff (.of_forall fun i => (R i).down_anti ha)
    (.of_forall fun i => (R i).down_anti hb) (R'.down_anti ha) (R'.down_anti hb)).mp
    (G.resonant 0 (by simpa) (by simpa))

theorem cell_trim (ha : c ≤ a) (hb : d ≤ b) :
    (G.cell a b).map (G.cell c d)
      (fun i => Lat.trim ((R i).down_anti ha) ((R i).down_anti hb)) =
      Lat.trim (R'.down_anti ha) (R'.down_anti hb) := by
  rw [← Lat.peek_eq, ← G.cell_peek ha hb]
  exact congrArg _ (funext fun i => (Lat.peek_eq ((R i).down_anti ha) ((R i).down_anti hb)).symm)

def profile (U : ∀ i, (X i).Rigid) : Profile R' where
  C a b := (G.cell a b).cut (fun i => (U i).cut _ _)
  right a b d h := by
    rw [← G.cell_trim le_rfl h, ← Link.cut_map]
    exact congrArg _ (funext fun i => (U i).cut_right _)
  left {a c} h b := by
    rw [← G.cell_trim h le_rfl, ← Link.cut_comap]
    exact congrArg _ (funext fun i => ((U i).profile (R i)).left h b)

def pass (U : ∀ i, (X i).Rigid) : x.Rigid := (G.profile U).realize

theorem cell_cut (U : ∀ i, (X i).Rigid) (a b : ℝ) :
    (G.cell a b).cut (fun i => (U i).cut _ _) =
      (G.pass U).cut (R'.down a) (R'.down b) :=
  ((G.profile U).realize_cut ..).symm

theorem pass_mono (h : ∀ᶠ i in s.filter, (U i).sg ≤ (V i).sg) :
    (G.pass U).sg ≤ (G.pass V).sg := by
  apply Rigid.le_of_cuts R'
  intro a b
  rw [← G.cell_cut, ← G.cell_cut]
  exact Link.cut_mono' _ (h.mono fun _ hi => Rigid.cut_mono hi _ _)

theorem cell_cut_down (a b c : ℝ) :
    (G.cell a b).cut (fun i => ((R i).down c).cut _ _) = (R'.down c).cut _ _ := by
  rcases le_total c a with h|h
  · rw [Lat.cut_eq_top (R'.down_anti h), ← (G.cell a b).cut_top]
    exact congrArg _ (funext fun i => Lat.cut_eq_top ((R i).down_anti h))
  · rw [← Lat.peek_range (R'.down_anti h), ← G.cell_peek h le_rfl, ← Link.cut_range]
    exact congrArg _ (funext fun i => (Lat.peek_range ((R i).down_anti h)).symm)

theorem pass_down (c : ℝ) :
    G.pass (fun i => ((R i).down c).rigid) = (R'.down c).rigid := by
  apply Rigid.sg_injective
  apply le_antisymm <;> apply Rigid.le_of_cuts R' <;> intro a b <;> rw [← G.cell_cut]
  · exact (G.cell_cut_down ..).le
  · exact (G.cell_cut_down ..).ge

theorem pass_roll (t : ℝ)
    (h : ∀ i, ∀ z ∈ (U i).sg, (X i).roll t z ∈ (V i).sg)
    (z : x) (hz : z ∈ (G.pass U).sg) :
    x.roll t z ∈ (G.pass V).sg := by
  obtain ⟨a, ha⟩ := (R'.ev_mem_down z).exists
  apply Rigid.mem_of_cuts ⟨_, R'.down_down_le le_rfl (Lat.roll_mem_down.mpr ha)⟩ R'
  apply Eventually.of_forall
  intro d
  obtain ⟨b, rfl⟩ : ∃ b, d = b+t := ⟨_, (sub_add_cancel d t).symm⟩
  erw [← Lat.shiftWin_cls t _ (R'.down_down_le le_rfl) ⟨z, ha⟩,
    ← Lat.peekShift_eq, ← G.resonant t le_rfl le_rfl, ← G.cell_cut]
  apply Swing.sends (U := fun i => (U i).cut _ _)
  · intro i y hy
    obtain ⟨w, hw, rfl⟩ := Rigid.mem_cut.mp hy
    erw [Lat.peekShift_eq t ((R i).down_down_le le_rfl) ((R i).down_down_le le_rfl),
         Lat.shiftWin_cls]
    exact Rigid.cls_mem _ (h i _ hw)
  · rw [G.cell_cut]
    exact Rigid.cls_mem _ hz

def sub (U : X.Subs) : x.Sub where
  __ := G.pass (fun i => (U i).rigid)
  rolls t z hz := G.pass_roll t (U := fun i => (U i).rigid)
    (V := fun i => (U i).rigid) (fun i _ hi => (U i).rolls t hi) z hz

def Join (L : X.Lats) (L' : x.Lat) : Prop :=
  L.Near s R ∧ G.pass (fun i => (L i).rigid) = L'.rigid

theorem domain (L : X.Lats) : (∃ L', G.Join L L') ↔ L.Near s R := by
  refine ⟨fun ⟨_, h⟩ => h.1, fun h => ?_⟩
  let U := G.pass (fun i => (L i).rigid)
  obtain ⟨a, ha⟩ := h.1
  obtain ⟨b, hb⟩ := h.2
  have hi : U.sg ≤ (R'.down a).rigid.sg := by
    rw [← G.pass_down]; exact G.pass_mono ha
  have lo : (R'.down b).rigid.sg ≤ U.sg := by
    rw [← G.pass_down]; exact G.pass_mono hb
  obtain ⟨c, hc⟩ := (R'.down a).upper
  obtain ⟨d, hd⟩ := (R'.down b).lower
  exact ⟨⟨_, U.adm, ⟨d, hd.trans lo⟩, ⟨c, hi.trans hc⟩,
    fun {t} ht z hz => G.pass_roll t (U := fun i => (L i).rigid)
      (V := fun i => (L i).rigid) (fun i _ hi => (L i).rolls ht hi) z hz⟩, h, rfl⟩

theorem mark (a : ℝ) : G.Join (R.down a) (R'.down a) :=
  ⟨R.down_near a, G.pass_down a⟩

variable {G}

theorem Join.le (h : G.Join L L') (k : G.Join K K')
    (p : ∀ᶠ i in s.filter, L i ≤ K i) : L' ≤ K' := by
  change L'.rigid.sg ≤ K'.rigid.sg
  rw [← h.2, ← k.2]
  exact G.pass_mono p

theorem Join.down (h : G.Join L L') (t : ℝ) : G.Join (L.down t) (L'.down t) := by
  refine ⟨(L.down_near t).trans h.1, Rigid.sg_injective (SetLike.ext fun z => ?_)⟩
  obtain ⟨z, rfl⟩ := (x.roll t).surjective z
  change _ ↔ _ ∈ L'.down t
  rw [Lat.roll_mem_down]
  change _ ↔ _ ∈ L'.rigid.sg
  rw [← h.2]
  constructor
  · intro hz
    have u := G.pass_roll (-t) (V := fun i => (L i).rigid) ?_ _ hz
    · simpa [Tower.roll_roll, Tower.roll_zero] using u
    · intro i w hw
      obtain ⟨w, hm, rfl⟩ := (Lat.mem_down (L := L i) (s := t)).mp hw
      rw [Tower.roll_roll, add_neg_cancel, Tower.roll_zero]
      exact hm
  · apply G.pass_roll
    exact fun i _ hi => Lat.roll_mem_down.mpr hi

end StagePortal.Swing.Grid
end Conjectures.Bsd.ShaAvImpossibleV1



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj Tower

namespace Tower.Lat

variable {H : Stage} {M : H.Motion} {T : Tower M}
variable {L K A : T.Lat}

theorem peek_surj (h : K ≤ A) : Function.Surjective (peek L K L A) := by
  rw [peek_eq le_rfl h]
  exact trim_surj _ _ le_sup_left

theorem peek_inj (h : L ≤ A) : Function.Injective (peek L K A K) := by
  rw [peek_eq h le_rfl]
  exact trim_inj _ _ inf_le_right

end Tower.Lat

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}

namespace StagePortal.Swing.Grid

variable [D.Strict] {X : TowerFam M} {x : Tower N} {R : X.Lats} {R' : x.Lat}
variable (G : S.Grid R R')
variable {a b c d : ℝ} {L K A B : X.Lats} {L' K' A' B' : x.Lat}

theorem half_exists (a : ℝ) (k : G.Join K K') :
    ∃ m : P.Link ((R.down a).window K) ((R'.down a).window K'),
      ∀ᶠ b in atTop, (G.cell a b).map m (TowerFam.Lats.peek _ _ _ _) = Lat.peek _ _ _ _ := by
  obtain ⟨d, hd⟩ := k.1.2
  have d' := (G.mark d).le k hd
  obtain ⟨m, hm⟩ := (G.cell a d).over_epi ((R.down a).peek (R.down d) (R.down a) K)
    _ (hd.mono fun _ e => Lat.peek_surj e) (Lat.peek_surj d') (by
      rw [Lat.peek_ker d']
      change _ = K'.rigid.cut _ _
      rw [← k.2, ← G.cell_cut]
      exact Link.cut_congr' _ (hd.mono fun _ e => Lat.peek_ker e))

  use m
  filter_upwards [eventually_ge_atTop d] with b hb
  rw [← Lat.peek_comp le_rfl (R'.down_anti hb) le_rfl d', ← hm, ← G.cell_peek le_rfl hb,
    ← Link.map_comp]
  exact Link.map_congr' _ _ (hd.mono fun i e =>
    (Lat.peek_comp le_rfl ((R i).down_anti hb) le_rfl e).symm)

def half (a : ℝ) (k : G.Join K K') :
    P.Link ((R.down a).window K) ((R'.down a).window K') :=
  (G.half_exists a k).choose

theorem half_proj (a : ℝ) (k : G.Join K K') :
    ∀ᶠ b in atTop, (G.cell a b).map (G.half a k) (TowerFam.Lats.peek _ _ _ _) = Lat.peek _ _ _ _ :=
  (G.half_exists a k).choose_spec

theorem half_cell (a b : ℝ) : G.half a (G.mark b) = G.cell a b := by
  obtain ⟨d, h, hd⟩ := ((G.half_proj a (G.mark b)).and (eventually_ge_atTop b)).exists
  apply (G.cell a d).ext_epi (TowerFam.Lats.peek _ _ _ _)
  · rw [h]
    exact Lat.peek_surj (R'.down_anti hd)
  · rw [h, G.cell_peek le_rfl hd]

theorem half_cut (a : ℝ) (k : G.Join K K') (U : ∀ i, (X i).Rigid) :
    (G.half a k).cut (fun i => (U i).cut _ _) = (G.pass U).cut _ _ := by
  obtain ⟨b, h, hb⟩ := ((G.half_proj a k).and k.1.lower).exists
  have e := (G.mark b).le k hb
  rw [← (G.pass U).cut_right e, ← Lat.peek_eq, ← h, ← G.cell_cut, ← Link.cut_map]
  apply Link.cut_congr'
  filter_upwards [hb] with i hi
  unfold TowerFam.Lats.peek
  erw [Lat.peek_eq le_rfl hi, (U i).cut_right]

theorem half_resonant (k : G.Join K K') (l : G.Join L L') (t : ℝ)
    (h : c ≤ a+t) (p : ∀ᶠ i in s.filter, (K i).down t ≤ L i) :
    S.Resonant (G.half a k) (G.half c l) t := by
  obtain ⟨d, v, hd⟩ := ((G.half_proj c l).and l.1.lower).exists
  obtain ⟨b, u, hb, hbd⟩ := ((G.half_proj a k).and
    (k.1.lower.and (eventually_ge_atTop (d-t)))).exists
  have bd : d ≤ b+t := sub_le_iff_le_add.mp hbd
  have sq := S.square (G.cell a b) (G.cell c d) (G.half a k) (G.half c l) t
    (fun _ => Lat.peekShift t _ _ _ _) (fun _ => Lat.peekShift t _ _ _ _)
    (fun _ => Lat.semi_peekShift ..) (fun _ => Lat.semi_peekShift ..)

    (f := TowerFam.Lats.peek _ _ _ _) (g := TowerFam.Lats.peek _ _ _ _) (by
      filter_upwards [hb, hd, p] with i hi hj hp z
      exact Lat.shift_square le_rfl hi le_rfl hj t
        ((R i).down_down_le h) ((R i).down_down_le bd)
        ((R i).down_down_le h) hp z)
  rw [u, v] at sq
  intro z
  have hi := (G.mark b).le k hb
  obtain ⟨w, rfl⟩ := Lat.peek_surj hi z
  rw [sq, G.resonant t h bd]
  exact (Lat.shift_square le_rfl hi le_rfl ((G.mark d).le l hd) t
    (R'.down_down_le h) (R'.down_down_le bd)
    (R'.down_down_le h) ((k.down t).le l p) w).symm

theorem half_peek (k : G.Join K K') (l : G.Join L L')
    (h : c ≤ a) (p : ∀ᶠ i in s.filter, K i ≤ L i) :
    (G.half a k).map (G.half c l) (TowerFam.Lats.peek _ _ _ _) = Lat.peek _ _ _ _ :=
  (resonant_zero_iff (.of_forall fun i => (R i).down_anti h) p
    (R'.down_anti h) (k.le l p)).mp
      (G.half_resonant k l 0 (by simpa) (by simpa [Lat.down_zero]))

end StagePortal.Swing.Grid
end Conjectures.Bsd.ShaAvImpossibleV1