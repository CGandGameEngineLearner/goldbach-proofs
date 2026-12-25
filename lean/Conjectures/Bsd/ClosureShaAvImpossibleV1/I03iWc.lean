import Conjectures.Bsd.ClosureShaAvImpossibleV1.I01ArBase
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I01bArRank
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03Stage
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03bMotion
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03cPortal
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03dBundle1
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03eBundle2
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03fBundle3
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03gBundle4
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03hBundle5



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj Tower

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}

namespace StagePortal.Swing.Grid

variable [D.Strict] {X : TowerFam M} {x : Tower N} {R : X.Lats} {R' : x.Lat}
variable (G : S.Grid R R')
variable {a b c d : ℝ} {L K A B : X.Lats} {L' K' A' B' : x.Lat}

theorem full_exists (l : G.Join L L') (k : G.Join K K') :
    ∃ m : P.Link (L.window K) (L'.window K'),
      ∀ᶠ a in atBot, m.map (G.half a k) (TowerFam.Lats.peek _ _ _ _) = Lat.peek _ _ _ _ := by
  obtain ⟨d, hd⟩ := l.1.1
  have d' := l.le (G.mark d) hd
  obtain ⟨m, hm⟩ := (G.half d k).over_mono (L.peek K (R.down d) K) _
    (hd.mono fun _ e => Lat.peek_inj e) (Lat.peek_inj d') (by
      rw [Lat.peek_range d']
      change _ = L'.rigid.cut _ _
      rw [← l.2, ← G.half_cut]
      exact Link.cut_congr' _ (hd.mono fun _ e => Lat.peek_range e))
  use m
  filter_upwards [eventually_le_atBot d] with a ha
  rw [← Lat.peek_comp d' le_rfl (R'.down_anti ha) le_rfl, ← hm,
      ← G.half_peek k k ha (.of_forall fun _ => le_rfl), ← Link.map_comp]
  exact Link.map_congr' _ _ (hd.mono fun i e =>
    (Lat.peek_comp e le_rfl ((R i).down_anti ha) le_rfl).symm)

def full (l : G.Join L L') (k : G.Join K K') :
    P.Link (L.window K) (L'.window K') :=
  (G.full_exists l k).choose

theorem full_incl (l : G.Join L L') (k : G.Join K K') :
    ∀ᶠ a in atBot, (G.full l k).map (G.half a k) (TowerFam.Lats.peek _ _ _ _) = Lat.peek _ _ _ _ :=
  (G.full_exists l k).choose_spec

theorem full_half (a : ℝ) (k : G.Join K K') :
    G.full (G.mark a) k = G.half a k := by
  obtain ⟨c, h, hc⟩ := ((G.full_incl (G.mark a) k).and (eventually_le_atBot a)).exists
  symm
  apply (G.half c k).ext_mono (TowerFam.Lats.peek _ _ _ _)
  · rw [h]
    exact Lat.peek_inj (R'.down_anti hc)
  · rw [h, G.half_peek k k hc (.of_forall fun _ => le_rfl)]

theorem full_resonant (l : G.Join L L') (k : G.Join K K')
    (p : G.Join A A') (q : G.Join B B') (t : ℝ)
    (u : ∀ᶠ i in s.filter, (L i).down t ≤ A i)
    (v : ∀ᶠ i in s.filter, (K i).down t ≤ B i) :
    S.Resonant (G.full l k) (G.full p q) t := by
  obtain ⟨a, ea, ha⟩ := ((G.full_incl l k).and l.1.upper).exists
  obtain ⟨c, ec, hc, h⟩ := ((G.full_incl p q).and
    (p.1.upper.and (eventually_le_atBot (a+t)))).exists
  have sq := S.square (G.full l k) (G.full p q) (G.half a k) (G.half c q) t
    (fun _ => Lat.peekShift t _ _ _ _) (fun _ => Lat.peekShift t _ _ _ _)
    (fun _ => Lat.semi_peekShift ..) (fun _ => Lat.semi_peekShift ..)
    (f := TowerFam.Lats.peek _ _ _ _) (g := TowerFam.Lats.peek _ _ _ _) (by
      filter_upwards [ha, hc, u, v] with i hi hj hu hv z
      exact Lat.shift_square hi le_rfl hj le_rfl t hu hv ((R i).down_down_le h) hv z)

  rw [ea, ec] at sq
  intro z
  have j := p.le (G.mark c) hc
  have w := (k.down t).le q v
  apply Lat.peek_inj j
  rw [← sq, G.half_resonant k q t h v]
  exact Lat.shift_square (l.le (G.mark a) ha) le_rfl j le_rfl t
    ((l.down t).le p u) w (R'.down_down_le h) w z

theorem full_peek (l : G.Join L L') (k : G.Join K K')
    (p : G.Join A A') (q : G.Join B B')
    (u : ∀ᶠ i in s.filter, L i ≤ A i) (v : ∀ᶠ i in s.filter, K i ≤ B i) :
    (G.full l k).map (G.full p q) (TowerFam.Lats.peek _ _ _ _) = Lat.peek _ _ _ _ :=
  (resonant_zero_iff u v (l.le p u) (k.le q v)).mp
    (G.full_resonant l k p q 0 (by simpa [Lat.down_zero]) (by simpa [Lat.down_zero]))

private theorem full_cut_of_le (l : G.Join L L') (k : G.Join K K')
    (h : ∀ᶠ i in s.filter, K i ≤ L i)
    (U : ∀ i, (X i).Rigid) :
    (G.full l k).cut (fun i => (U i).cut _ _) = (G.pass U).cut _ _ := by
  obtain ⟨a, e, ha⟩ := ((G.full_incl l k).and l.1.upper).exists
  rw [← (G.pass U).cut_left (k.le l h) (l.le (G.mark a) ha), ← Lat.peek_eq,
      ← e, ← G.half_cut a k, ← Link.cut_comap]
  apply Link.cut_congr'
  filter_upwards [h, ha] with i hi hj
  unfold TowerFam.Lats.peek
  erw [Lat.peek_eq hj le_rfl, (U i).cut_left hi]

theorem full_cut (l : G.Join L L') (k : G.Join K K') (U : ∀ i, (X i).Rigid) :
    (G.full l k).cut (fun i => (U i).cut _ _) = (G.pass U).cut _ _ := by
  obtain ⟨b, h, v⟩ := (l.1.lower.and k.1.lower).exists
  rw [← (G.pass U).cut_right ((G.mark b).le k v), ← Lat.peek_eq,
      ← G.full_peek l (G.mark b) l k (.of_forall fun _ => le_rfl) v,
      ← G.full_cut_of_le l (G.mark b) h, ← Link.cut_map]
  apply Link.cut_congr'
  filter_upwards [v] with i hi
  unfold TowerFam.Lats.peek
  erw [Lat.peek_eq le_rfl hi, (U i).cut_right]

def link : S.TLink X x where
  root := R
  Join := G.Join
  domain := G.domain
  mono := Join.le
  slide := Join.down
  sub := G.sub
  window := G.full
  window_cut_lat {_ _ _ _ A _} l k h := by
    have e := G.full_cut l k (fun i => (A i).rigid)
    rw [h.2] at e
    exact e
  window_cut_sub l k U := G.full_cut l k (fun i => (U i).rigid)
  resonant := G.full_resonant

end StagePortal.Swing.Grid
end Conjectures.Bsd.ShaAvImpossibleV1



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj Tower

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}

namespace StagePortal.Swing.Grid

variable [D.Strict] {X : TowerFam M} {x : Tower N} {R : X.Lats} {R' : x.Lat}
variable (G : S.Grid R R')
variable {a b c d : ℝ} {L K A B : X.Lats} {L' K' A' B' : x.Lat}

theorem extend :
    ∃ (l : S.TLink X x) (h : l.Join R R'), l.root = R ∧
      ∀ a b, l.window (h.down a) (h.down b) = G.cell a b := by
  have root : G.Join R R' := by
    have e : R.down 0 = R := funext fun _ => Lat.down_zero _
    simpa only [e, Lat.down_zero] using G.mark 0
  exact ⟨G.link, root, rfl, fun a b => (G.full_half a (G.mark b)).trans (G.half_cell a b)⟩

end StagePortal.Swing.Grid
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

theorem Maps.win (p : l.Maps m f f')
    (h : l.Join L L') (k : l.Join K K')
    (ha : m.Join A A') (hb : m.Join B B')
    (u : ∀ i, (f i).Sends (L i) (A i))
    (v : ∀ i, (f i).Sends (K i) (B i)) :
    (l.window h k).map (m.window ha hb) (fun i => (f i).win (u i) (v i)) =
      f'.win (p.sends h ha (.of_forall u)) (p.sends k hb (.of_forall v)) := by
  have e : (fun i => (f i).win (u i) (v i)) = f.peek L K A B :=
    funext fun i => (Tower.Hom.peek_eq (u i) (v i)).symm
  rw [e, p.peek h k ha hb (.of_forall u) (.of_forall v)]
  exact Tower.Hom.peek_eq _ _

variable [D.Strict]

theorem Maps.unique (p : l.Maps m f f') (q : l.Maps m f g') : f' = g' := by
  obtain ⟨a⟩ := p.bounded.anchor
  have fits {f'} (h : l.Maps m f f') : a.Fits f' :=
    ⟨h.sends a.js a.jd a.sends, fun t =>
      h.peek _ _ _ _ a.sends (a.down t).sends⟩
  exact (fits p).unique_le (fits q) ⟨.of_forall fun _ => le_rfl, .of_forall fun _ => le_rfl⟩

theorem Bounded.maps (h : l.Bounded m f) : l.Maps m f (l.map m f) := by
  obtain ⟨a⟩ := h.anchor
  obtain ⟨_, k⟩ := a.fits_exists
  exact Classical.epsilon_spec ⟨_, k.maps⟩

theorem Maps.map (p : l.Maps m f f') : l.map m f = f' := p.bounded.maps.unique p

theorem maps_iff : l.Maps m f f' ↔ l.Bounded m f ∧ l.map m f = f' :=
  ⟨fun p => ⟨p.bounded, p.map⟩, by rintro ⟨p, rfl⟩; exact p.maps⟩

theorem maps_of_peek (h : l.Join L L') (k : m.Join A A')
    (p : ∀ᶠ i in s.filter, (f i).Sends (L i) (A i))
    (p' : f'.Sends L' A')
    (e : ∀ t, (l.window h (h.down t)).map (m.window k (k.down t))
      (f.peek _ _ _ _) = f'.peek L' (L'.down t) A' (A'.down t)) :
    l.Maps m f f' :=
  Anchor.Fits.maps (a := ⟨_, _, _, _, h, k, p⟩) ⟨p', e⟩

theorem Maps.congr (p : l.Maps m f f') (e : ∀ᶠ i in s.filter, f i = g i) :
    l.Maps m g f' := by
  obtain ⟨a⟩ := p.bounded.anchor
  have u := a.js
  have v := a.jd
  apply maps_of_peek u v _ (p.sends u v a.sends)
  · intro t
    rw [← p.peek u (u.down t) v (v.down t) a.sends (a.down t).sends]
    apply Link.map_congr'
    filter_upwards [e] with i ei
    simp [TowerFam.Arrow.peek, ei]

  · filter_upwards [a.sends, e] with i hi ei using ei ▸ hi

theorem Maps.eq (p : l.Maps m f f') (q : l.Maps m g g') (e : ∀ᶠ i in s.filter, f i = g i) :
    f' = g' := (p.congr e).unique q

theorem Bounded.map_congr (p : l.Bounded m f) (e : ∀ᶠ i in s.filter, f i = g i) :
    l.map m f = l.map m g := (p.maps.congr e).map.symm

theorem maps_id (l : S.TLink X x) : l.Maps l (fun i => (X i).id) x.id :=
  ⟨l.bounded_id, fun h k => h.le k, fun h k ha hb => window_peek h k ha hb⟩

omit [D.Strict] in
theorem maps_zero (l : S.TLink X x) (m : S.TLink Y y) :
    l.Maps m (fun _ => 0) 0 := by
  have e {H : Stage} {N : H.Motion} {x y : Tower N}
      (L K : x.Lat) (A B : y.Lat) : (0 : Tower.Hom (x) (y)).peek L K A B = 0 := by
    apply Obj.Hom.ext; intro z
    obtain ⟨u, rfl⟩ := L.cls_surj K z
    rw [Tower.Hom.peek_cls .zero .zero, Obj.Hom.zero_apply]
    exact map_zero _
  refine ⟨bounded_zero .., fun _ _ _ => .zero, ?_⟩
  intros
  unfold TowerFam.Arrow.peek
  simp_rw [e]
  exact Link.map_zero ..

theorem Maps.comp {g : Y.Arrow Z} {g' : Tower.Hom (y) (z)} (q : m.Maps n g g') (p : l.Maps m f f') :
    l.Maps n (fun i => (g i).comp (f i)) (g'.comp f') := by
  obtain ⟨a⟩ := p.bounded.anchor
  obtain ⟨r, w⟩ := (q.bounded.sends a.jd.bound n.bound_root).exists
  let b : Anchor m n g := ⟨_, _, _, _, a.jd, n.join_root.down r, w⟩
  have ha := p.sends a.js a.jd a.sends
  have hb := q.sends b.js b.jd b.sends
  refine maps_of_peek a.js b.jd ((a.sends.and b.sends).mono fun _ h => h.2.comp h.1)
    (hb.comp ha) fun t => ?_
  rw [Tower.Hom.comp_peek ha (ha.down t) hb (hb.down t)]
  erw [← p.peek a.js (a.js.down t) a.jd (a.jd.down t) a.sends (a.down t).sends,
       ← q.peek a.jd (a.jd.down t) b.jd (b.jd.down t) b.sends (b.down t).sends]
  rw [← Link.map_comp]
  apply Link.map_congr'
  filter_upwards [a.sends, b.sends] with i h k
  exact Tower.Hom.comp_peek h (h.down t) k (k.down t)

theorem Maps.add (p : l.Maps m f f') (q : l.Maps m g g') :
    l.Maps m (fun i => f i + g i) (f'+g') := by
  obtain ⟨r, u, v⟩ := ((p.bounded.sends l.bound_root m.bound_root).and
    (q.bounded.sends l.bound_root m.bound_root)).exists
  have h := l.join_root
  have k := m.join_root.down r
  have ha := p.sends h k u
  have hb := q.sends h k v
  refine maps_of_peek h k ((u.and v).mono fun _ e => e.1.add e.2) (ha.add hb) fun t => ?_
  rw [Tower.Hom.add_peek ha (ha.down t) hb (hb.down t)]
  erw [← p.peek h (h.down t) k (k.down t) u (u.mono fun _ e => e.down t),
       ← q.peek h (h.down t) k (k.down t) v (v.mono fun _ e => e.down t)]
  rw [← Link.map_add]
  apply Link.map_congr'
  filter_upwards [u, v] with i a b
  exact Tower.Hom.add_peek a (a.down t) b (b.down t)

theorem Maps.neg (p : l.Maps m f f') : l.Maps m (fun i => - f i) (-f') := by
  have q := p.bounded.neg.maps
  have e := (q.add p).eq (l.maps_zero m) (by simp)
  rwa [← eq_neg_iff_add_eq_zero.mpr e]

theorem Maps.sub (p : l.Maps m f f') (q : l.Maps m g g') :
    l.Maps m (fun i => f i - g i) (f'-g') := by
  simp_rw [sub_eq_add_neg]
  exact p.add q.neg

theorem Maps.sum {κ : Type*} {s : Finset κ} {f : κ → X.Arrow Y} {f' : κ → (Tower.Hom (x) (y))}
    (h : ∀ j ∈ s, l.Maps m (f j) (f' j)) :
    l.Maps m (fun i => ∑ j ∈ s, f j i) (∑ j ∈ s, f' j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using l.maps_zero m
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem map_id (l : S.TLink X x) : l.map l (fun i => (X i).id) = x.id :=
  l.maps_id.map

theorem map_zero (l : S.TLink X x) (m : S.TLink Y y) :
    l.map m (fun _ => 0) = 0 := (l.maps_zero m).map

theorem Bounded.map_add (p : l.Bounded m f) (q : l.Bounded m g) :
    l.map m (fun i => f i + g i) = l.map m f + l.map m g := (p.maps.add q.maps).map

theorem Bounded.map_neg (p : l.Bounded m f) :
    l.map m (fun i => - f i) = - l.map m f := p.maps.neg.map

theorem Bounded.map_sub (p : l.Bounded m f) (q : l.Bounded m g) :
    l.map m (fun i => f i - g i) = l.map m f - l.map m g := (p.maps.sub q.maps).map

theorem Bounded.map_comp {g : Y.Arrow Z} (q : m.Bounded n g) (p : l.Bounded m f) :
    l.map n (fun i => (g i).comp (f i)) = (m.map n g).comp (l.map m f) :=
  (q.maps.comp p.maps).map

theorem Maps.carries (p : l.Maps m f f') {U : X.Subs} {V : Y.Subs}
    (h : ∀ᶠ i in s.filter, (f i).Carries (U i) (V i)) :
    f'.Carries (l.sub U) (m.sub V) := by
  intro z hz
  obtain ⟨a0⟩ := p.bounded.anchor
  obtain ⟨r, hr⟩ := (a0.src'.ev_mem_down z).exists
  let a := a0.down r
  have k := p.sends a.js a.jd a.sends
  apply Rigid.mem_of_cuts (U := (m.sub V).rigid) ⟨f' z, k hr⟩ a.dst'
  refine Eventually.of_forall fun t => ?_
  let b := a.down t
  have k' := p.sends b.js b.jd b.sends
  have e : (l.sub U).cut a.src' b.src' ≤
      (f'.peek a.src' b.src' a.dst' b.dst').comap ((m.sub V).cut a.dst' b.dst') := by
    rw [← l.window_cut_sub a.js b.js, ← m.window_cut_sub a.jd b.jd,
      ← p.peek a.js b.js a.jd b.jd a.sends b.sends, ← Link.cut_comap]
    apply Link.cut_mono'
    filter_upwards [a.sends, b.sends, h] with i u v w
    intro c hc
    obtain ⟨d, hd, rfl⟩ := Tower.Sub.mem_cut.mp hc
    rw [Obj.Hom.mem_comap]
    erw [Tower.Hom.peek_cls u v]
    exact Tower.Sub.mem_cut.mpr ⟨_, w hd, rfl⟩

  have hz' : a.src'.cls b.src' ⟨z, hr⟩ ∈ (l.sub U).cut a.src' b.src' :=
    Tower.Sub.mem_cut.mpr ⟨_, hz, rfl⟩
  have j := Obj.Hom.mem_comap.mp (e hz')
  rw [Tower.Hom.peek_cls k k'] at j
  exact j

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

variable [D.Strict] {X Y : ObFam C} {x y x' y' : D.Obj}

theorem post_relink
    (S : P.Swing M N) (l : P.Link X x) (m : P.Link Y y) (e : Stage.Obj.Iso (x) (x')) (d : Stage.Obj.Iso (y) (y'))
    (t : ℝ) (p hp) (a) :
    S.mapSemi (l.relink e) (m.relink d) t p hp (e a) = d (S.mapSemi l m t p hp a) := by
  have h := S.square l m (l.relink e) (m.relink d) t p p hp hp
    (f := fun _ => Obj.id _) (g := fun _ => Obj.id _) (.of_forall fun _ _ => rfl) a
  rw [l.map_relink, m.map_relink] at h
  exact h

end StagePortal.Swing
end Conjectures.Bsd.ShaAvImpossibleV1



noncomputable section
open Filter
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj Tower

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}

namespace StagePortal.Swing

variable [D.Strict] {X : TowerFam M} (R : X.Lats)

omit [D.Strict] in
private theorem fits (h : s.FitsTower X) (a b : ℝ) :
    s.Fits ((R.down a).window (R.down b)) := by
  rcases le_total a b with hab|hab
  · refine (h.mul_const (b-a)).congr fun i => ?_
    have e := ((R i).down a).vol_down (sub_nonneg.mpr hab)
    rw [Lat.down_down, add_sub_cancel, ← mul_assoc] at e
    exact e.symm
  · exact s.bound_zero.congr fun i => (Lat.vol_zero ((R i).down_anti hab)).symm

variable {R} (S) {A : ℝ → ℝ → D.Obj}
variable (l : ∀ a b, P.Link ((R.down a).window (R.down b)) (A a b))

private def bars : Tower.Bars N where
  bar := A
  trim ha hb := (l _ _).map (l _ _) (fun i => (R i).bars.trim ha hb)
  shift t _ _ _ _ ha hb := S.mapSemi (l _ _) (l _ _) t
    (fun i => (R i).bars.shift t ha hb) (fun i => (R i).bars.semi_shift t ha hb)
  semi_shift _ _ _ _ _ _ _ := S.semi ..

  trim_self {a b} z := by
    have e : (fun i => (R i).bars.trim (le_refl a) (le_refl b)) = fun i => Obj.id _ :=
      funext fun i => Obj.Hom.ext fun x => (R i).bars.trim_self x
    erw [e, (l a b).map_id]
    rfl
  inj h := Link.injective _ _ fun i => (R i).bars.inj h
  surj h := Link.surjective _ _ fun i => (R i).bars.surj h
  exact {a b c} h k := by
    have h1 := Link.cut_range (l b c) (l a c) (fun i => (R i).bars.trim h le_rfl)
    have h2 := Link.cut_ker (l a c) (l a b) (fun i => (R i).bars.trim le_rfl k)
    change ((l b c).map (l a c) (fun i => (R i).bars.trim h le_rfl)).range =
      ((l a c).map (l a b) (fun i => (R i).bars.trim le_rfl k)).ker
    refine h1.symm.trans (Eq.trans ?_ h2)
    exact congrArg _ (funext fun i => (R i).bars.exact h k)
  shift_zero {a b c d} ha hb z := by
    have h0 := S.mapSemi_zero (l a b) (l c d)
      (fun i => (R i).bars.trim (by simpa using ha) (by simpa using hb))
    exact DFunLike.congr_fun
      ((S.mapSemi_congr (l a b) (l c d) rfl
        (fun i => funext fun _ => (R i).bars.shift_zero _ _ _)).trans h0) z
  shift_shift s t {x₅ x₄ x₃ x₂ x₁ x₀} ha hb hc hd z := by
    have hc' := S.mapSemi_comp (l x₅ x₄) (l x₃ x₂) (l x₁ x₀) s t
      (fun i => (R i).bars.shift s ha hb) (fun i => (R i).bars.semi_shift s ha hb)
      (fun i => (R i).bars.shift t hc hd) (fun i => (R i).bars.semi_shift t hc hd)
    exact DFunLike.congr_fun
      (hc'.symm.trans (S.mapSemi_congr (l x₅ x₄) (l x₁ x₀) rfl
        (fun i => funext fun y => (R i).bars.shift_shift s t ha hb hc hd y))) z

omit [D.Strict] in
private theorem bar_iso (T : Tower N) (a b : ℝ) {L K : T.Lat}
    (ha : T.tail a = L) (hb : T.tail b = K) :
    ∃ e : Stage.Obj.Iso (T.bar a b) (L.window K), ∀ x,
      e (T.see a b x) = L.cls K ⟨_, ha.le x.property⟩ := by
  subst L; subst K
  use (T.tailIso a b).symm
  intro x
  apply (T.tailIso a b).injective
  rw [(T.tailIso a b).apply_symm_apply]
  exact (T.tailIso_cls a b x).symm

omit [D.Strict] in
private theorem bar_isos (T : Tower N) :
    ∃ e : ∀ a b, Stage.Obj.Iso (T.bar a b)
        (((T.tail 0).down a).window ((T.tail 0).down b)),
      ∀ t {a b c d} (ha : c ≤ a+t) (hb : d ≤ b+t) z,
        Lat.peekShift t _ _ _ _ (e a b z) = e c d (T.bars.shift t ha hb z) := by
  have h (a) : T.tail a = (T.tail 0).down a := by rw [Lat.tail_down, zero_add]
  choose e he using fun a b => bar_iso T a b (h a) (h b)
  use e
  intro t a b c d ha hb z
  obtain ⟨x, rfl⟩ := T.surj a b z
  rw [Lat.peekShift_eq t ((T.tail 0).down_down_le ha) ((T.tail 0).down_down_le hb),
      he, T.bars_shift_see]
  erw [he, Lat.shiftWin_cls]

private theorem grid_exists :
    Nonempty (S.Grid R ((bars S l).tower.tail 0)) := by
  obtain ⟨e, he⟩ := bar_isos (bars S l).tower
  refine ⟨(fun a b => (l a b).relink (e a b)), ?_⟩
  intro t a b c d ha hb z
  obtain ⟨w, rfl⟩ := (e a b).surjective z
  erw [he t ha hb, Tower.Bars.tower_shift, S.post_relink]
  congr 1
  unfold bars
  dsimp only
  congr 1
  exact S.mapSemi_congr _ _ rfl (fun i => Lat.peekShift_eq t
    ((R i).down_down_le ha) ((R i).down_down_le hb))

theorem hasTowerRoot (h : s.FitsTower X) (L : X.Lats) :
    ∃ x, ∃ l : S.TLink X x, l.root = L := by
  obtain ⟨G⟩ := grid_exists S (fun a b => P.root (fits L h a b))
  obtain ⟨l, _, e, _⟩ := G.extend
  exact ⟨_, l, e⟩

theorem hasTower (h : s.FitsTower X) (L : X.Lats) :
    ∃ x, ∃ l : S.TLink X x, l.Bound L :=
  let ⟨x, l, e⟩ := S.hasTowerRoot h L
  ⟨x, l, e ▸ l.bound_root⟩

end StagePortal.Swing
end Conjectures.Bsd.ShaAvImpossibleV1



section
noncomputable section

open Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1.WC
open Stage Stage.Obj Tower

variable {V : Type} {H : V → Stage}

structure Skin (C : Stage) (motion : ∀ v, (H v).Motion) where
  obj : C.Obj
  loc : ∀ v, Tower (motion v)
  red (v) : obj.Cut → (loc v).Sub
  red_mono (v) : Monotone (red v)

structure Contour (C : Stage) (motion : ∀ v, (H v).Motion) extends
    skin : Skin C motion where
  base (v) : (loc v).Lat

variable {C : Stage} {motion : ∀ v, (H v).Motion}
variable {ι : Type}

namespace Skin
variable (F : Skin C motion)

abbrev Bases := ∀ v, (F.loc v).Lat

abbrev subBases (R : ∀ v, (F.loc v).Sub) (L : F.Bases) :
    ∀ v, (R v).sub.Lat := fun v => (R v).subLat (L v)

def subWith (U : F.obj.Cut) (R : ∀ v, (F.loc v).Sub) (h : ∀ v, R v = F.red v U) :
    Skin C motion where
  obj := U.sub
  loc v := (R v).sub

  red v X := (R v).subSub (F.red v (U.incl.map X))
    (by rw [h]; exact F.red_mono v ((U.incl.map_mono (le_top (a:=X))).trans_eq (by rw [Obj.Hom.map_top, Cut.range_incl])))
  red_mono v _ _ hl _ hx := F.red_mono v (U.incl.map_mono hl) hx

abbrev sub (U : F.obj.Cut) := F.subWith U _ (fun _ => rfl)

def quot (U : F.obj.Cut) : Skin C motion where
  obj := U.quot
  loc v := (F.red v U).quot
  red v X := (F.red v U).quotSub (F.red v (U.proj.comap X))
    (F.red_mono v ((by rw [Obj.Hom.comap_bot, Cut.ker_proj] : U ≤ U.proj.comap ⊥).trans (U.proj.comap_mono (bot_le (a:=X)))))
  red_mono v _ _ hl :=
    AddSubgroup.map_mono (F.red_mono v (U.proj.comap_mono hl))

abbrev spanSub (D N : F.obj.Cut) (h : D ≤ N) (v) : ((F.quot D).loc v).Sub :=
  (F.red v D).quotSub (F.red v N) (F.red_mono v h)

theorem spanSub_eq (D N : F.obj.Cut) (h : D ≤ N) (v) :
    F.spanSub D N h v = (F.quot D).red v (D.proj.map N) := by
  simp only [quot, spanSub, Obj.Hom.comap_map, Cut.ker_proj]
  simp [h]

def interval (D N : F.obj.Cut) (h : D ≤ N) : Skin C motion :=
  (F.quot D).subWith _ _ (F.spanSub_eq D N h)

abbrev quotBases (U : F.obj.Cut) (L : F.Bases) : (F.quot U).Bases :=
  fun v => (F.red v U).quotLat (L v)

end Skin

namespace Contour
variable (F : Contour C motion)

def reset (L : F.Bases) : Contour C motion := ⟨F.skin,L⟩

def subWith (U : F.obj.Cut) (R : ∀ v, (F.loc v).Sub) (h : ∀ v, R v = F.red v U) :
    Contour C motion :=
  ⟨F.skin.subWith U R h,F.subBases R F.base⟩

abbrev sub (U : F.obj.Cut) := F.subWith U _ (fun _ => rfl)

def quot (U : F.obj.Cut) : Contour C motion :=
  ⟨F.skin.quot U,F.quotBases U F.base⟩

def interval (D N : F.obj.Cut) (h : D ≤ N) : Contour C motion :=
  (F.quot D).subWith _ _ (F.spanSub_eq D N h)

def bar (v) (d) := (F.base v).window ((F.base v).down d)

def trace (v) (d) (U : F.obj.Cut) : (F.bar v d).Cut :=
  (F.red v U).cut _ _

structure Iso (G : Contour C motion) where
  cold : Stage.Obj.Iso (F.obj) (G.obj)
  hot v : Tower.Iso (F.loc v) (G.loc v)
  red (v) (U) (x) :
    (hot v).hom x ∈ G.red v (cold.hom.map U) ↔ x ∈ F.red v U
  base (v) (x) : (hot v).hom x ∈ G.base v ↔ x ∈ F.base v

end Contour

end Conjectures.Bsd.ShaAvImpossibleV1.WC



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj Tower

variable {V : Type}

namespace WC
variable {C : Stage} {H : V → Stage} {motion : ∀ v, (H v).Motion}

structure Ink (Label : Contour C motion → Type 2) (obj : C.Obj)
    (loc : ∀ v, Tower (motion v)) (base : ∀ v, (loc v).Lat) where
  red (v) : obj.Cut → (loc v).Sub
  mono (v) : Monotone (red v)
  label : Label ⟨⟨obj,loc,red,mono⟩,base⟩

end WC

open WC in
structure WC (wt : V → ℝ) where
  pos (v) : 0 < wt v
  C : Stage
  H : V → Stage
  motion : ∀ v, (H v).Motion
  unit (v) : (motion v).unit = 1
  cFull : C.Full
  cBounded : C.Bounded
  hFull (v) : (H v).Full
  hBounded (v) : (H v).Bounded
  Label : Contour C motion → Type 2
  d {F} : Label F → F.obj.Cut → WithBot ℝ

  prodLabel {F G} : Label F → Label G →
    Ink Label (Stage.Obj.prod (F.obj) (G.obj)) (fun v => Tower.prod (F.loc v) (G.loc v))
      (fun v => (F.base v).prod (G.base v))
  piLabel {ι : Type} [Finite ι] {F : ι → Contour C motion} : (∀ i, Label (F i)) →
    Ink Label (C.pi fun i => (F i).obj) (fun v => Tower.pi fun i => (F i).loc v)
      (fun v => Tower.Lat.pi fun i => (F i).base v)
  subLabel {F} (a : Label F) (U) : d a U ≠ ⊥ → Label (F.sub U)
  quotLabel {F} (a : Label F) (U) : d a U ≠ ⊥ → Label (F.quot U)

namespace WC

instance instCFull {wt : V → ℝ} (W : WC wt) : W.C.Full := W.cFull
instance instCBounded {wt : V → ℝ} (W : WC wt) : W.C.Bounded := W.cBounded
instance instHFull {wt : V → ℝ} (W : WC wt) (v : V) : (W.H v).Full := W.hFull v
instance instHBounded {wt : V → ℝ} (W : WC wt) (v : V) : (W.H v).Bounded := W.hBounded v

variable {wt : V → ℝ} (W : WC wt)

abbrev Face := Contour W.C W.motion

structure Coat (F : W.Face) where
  origin : F.Bases
  near : ∀ᶠ v in cofinite, F.base v = origin v
  label : W.Label (F.reset origin)

structure Bundle extends face : Contour W.C W.motion where
  coat : W.Coat face

variable {W}

def Coat.bundle {F} (c : W.Coat F) : W.Bundle := ⟨F,c⟩

def subWithLabel {F} (a : W.Label F) (U)
    (R : ∀ v, (F.loc v).Sub) (h : ∀ v, R v = F.red v U)
    (hg : W.d a U ≠ ⊥) : W.Label (F.subWith U R h) := by
  obtain rfl := funext h
  exact W.subLabel a U hg

namespace Bundle

variable (A B : W.Bundle)

def deg (U : A.obj.Cut) : WithBot ℝ :=
  W.d A.coat.label U +
    ↑(∑ᶠ v, wt v * (A.red v U).idx (A.base v) (A.coat.origin v))

def Good (U : A.obj.Cut) : Prop := A.deg U ≠ ⊥

def price (U : A.obj.Cut) : ℝ := (A.deg U).unbotD 0

def mass : ℝ := A.price ⊤

def Neutral (U : A.obj.Cut) : Prop := A.deg U = 0

structure Semistable : Prop where
  top : A.Neutral ⊤
  le (U) : A.deg U ≤ 0

theorem good_iff (U) : A.Good U ↔ W.d A.coat.label U ≠ ⊥ := by
  simp [Good, deg]

theorem Good.price {A : W.Bundle} {U} (h : A.Good U) : A.deg U = ↑(A.price U) := by
  unfold Good at h
  unfold Bundle.price
  generalize A.deg U = x at *
  lift x to ℝ using h
  rfl

theorem price_eq {U} {r : ℝ} (h : A.deg U = ↑r) : A.price U = r := by
  rw [price,h]
  rfl

def modify (L : A.Bases) (h : ∀ᶠ v in cofinite, L v = A.base v) : W.Bundle :=
  ⟨A.face.reset L, A.coat.origin, (h.and A.coat.near).mono (fun _ k => k.1.trans k.2), A.coat.label⟩

def prod : W.Bundle :=
  let z := W.prodLabel A.coat.label B.coat.label
  ⟨⟨⟨_,_,z.red,z.mono⟩,fun v => (A.base v).prod (B.base v)⟩,
   _, by
     filter_upwards [A.coat.near, B.coat.near] using fun _ h k => congrArg₂ Tower.Lat.prod h k,
   z.label⟩

def pi {ι : Type} [Finite ι] (A : ι → W.Bundle) : W.Bundle :=
  let z := W.piLabel (fun i => (A i).coat.label)
  ⟨⟨⟨_,_,z.red,z.mono⟩,fun v => Tower.Lat.pi fun i => (A i).base v⟩,
   _, by
     filter_upwards [eventually_all.mpr fun i => (A i).coat.near]
     exact fun _ h => congrArg Tower.Lat.pi (funext h),
   z.label⟩

def subWith (U : A.obj.Cut) (R : ∀ v, (A.loc v).Sub)
    (h : ∀ v, R v = A.red v U) (hg : A.Good U) : W.Bundle :=
  ⟨A.face.subWith U R h,
   _, A.coat.near.mono (fun v => congrArg (R v).subLat),
   subWithLabel A.coat.label U R h ((A.good_iff U).mp hg)⟩

def sub (U : A.obj.Cut) (hg : A.Good U) : W.Bundle :=
  A.subWith U _ (fun _ => rfl) hg

def quot (U : A.obj.Cut) (hg : A.Good U) : W.Bundle :=
  ⟨A.face.quot U, _, A.coat.near.mono (fun v => congrArg (A.red v U).quotLat),
   W.quotLabel A.coat.label U ((A.good_iff U).mp hg)⟩

theorem good_modify {L h} {U : A.obj.Cut} :
    (A.modify L h).Good U ↔ A.Good U := by
  change (W.d A.coat.label U + _) ≠ ⊥ ↔ (W.d A.coat.label U + _) ≠ ⊥
  simp [ne_eq, WithBot.add_eq_bot]

def Fee (f : Stage.Obj.Hom (A.obj) (B.obj)) (k : ℝ) : Prop :=
  A.deg ⊤ ≤ (A.prod B).deg f.graph + ↑k

abbrev Integral (f : Stage.Obj.Hom (A.obj) (B.obj)) : Prop := A.Fee B f 0

def Rational (f : Stage.Obj.Hom (A.obj) (B.obj)) : Prop := ∃ k, A.Fee B f k

def Sync (f : Stage.Obj.Hom (A.obj) (B.obj)) (v) (g : Tower.Hom (A.loc v) (B.loc v)) : Prop :=
  ∀ x y, (x,y) ∈ (A.prod B).red v f.graph ↔ g x = y

structure Spec (f : Stage.Obj.Hom (A.obj) (B.obj)) (v) (g : Tower.Hom (A.loc v) (B.loc v)) : Prop where
  sync : A.Sync B f v g
  sends : g.Sends (A.base v) (B.base v)

def hot (f : Stage.Obj.Hom (A.obj) (B.obj)) (v) : Tower.Hom (A.loc v) (B.loc v) := by
  classical
  exact if h : ∃ g, A.Sync B f v g then h.choose else 0

variable {A B} {f : Stage.Obj.Hom (A.obj) (B.obj)} {v : V} {g g' : Tower.Hom (A.loc v) (B.loc v)}

theorem Sync.unique (h : A.Sync B f v g) (k : A.Sync B f v g') : g = g' :=
  Tower.Hom.ext fun _ => (h _ _).mp ((k _ _).mpr rfl)

theorem Sync.hot (h : A.Sync B f v g) : A.hot B f v = g := by
  have e : ∃ g, A.Sync B f v g := ⟨_,h⟩
  rw [Bundle.hot, dite_eq_left e]
  exact e.choose_spec.unique h

theorem Spec.unique (h : A.Spec B f v g) (k : A.Spec B f v g') : g = g' :=
  h.sync.unique k.sync

theorem Spec.hot (h : A.Spec B f v g) : A.hot B f v = g :=
  h.sync.hot

variable (A B)

theorem hot_modify {L h L' h'} :
    (A.modify L h).hot (B.modify L' h') f v = A.hot B f v := rfl

end Conjectures.Bsd.ShaAvImpossibleV1.WC.Bundle



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR
namespace Conjectures.Bsd.ShaAvImpossibleV1.WC
open Stage Stage.Obj Tower

variable {V : Type} {wt : V → ℝ}

namespace Bundle
variable {W : WC wt}

namespace Spec

variable {A B : W.Bundle} {f : Stage.Obj.Hom (A.obj) (B.obj)} {v} {g : Tower.Hom (A.loc v) (B.loc v)}

def bar (h : A.Spec B f v g) (d) : Stage.Obj.Hom (A.bar v d) (B.bar v d) :=
  g.win h.sends (h.sends.down d)

def defect (h : A.Spec B f v g) (X : A.obj.Cut) (Y : B.obj.Cut) (d : ℝ) : ℝ :=
  len (B.trace v d (f.map X ⊔ Y)) -
  len ((h.bar d).map (A.trace v d X) ⊔ B.trace v d Y)

end Spec

structure BasisChange (A B : W.Bundle) (e : A.face.Iso B.face) : Prop where
  integral : A.Integral B e.cold.hom
  inv : B.Integral A e.cold.symm.hom
  spec (v) : A.Spec B e.cold.hom v (e.hot v).hom

end Bundle

open Bundle

class Sound (W : WC wt) : Prop where
  rank_red (A : W.Bundle) (v) (X) : (A.red v X).rank = len X
  red_top (A : W.Bundle) (v) : A.red v ⊤ = ⊤
  red_bot (A : W.Bundle) (v) : A.red v ⊥ = ⊥

  deg_bot (A : W.Bundle) : A.deg ⊥ = 0
  good_top (A : W.Bundle) : A.Good ⊤
  deg_bdd (A : W.Bundle) : ∃ r : ℝ, ∀ X, A.deg X ≤ ↑r
  usc (A : W.Bundle) (r : ℝ) : IsClosed {X | ↑r ≤ A.deg X}

  deg_sub (A : W.Bundle) (U h) (X : U.sub.Cut) :
    (A.sub U h).deg X = A.deg (U.incl.map X)
  deg_quot (A : W.Bundle) (U h) (X : U.quot.Cut) :
    (A.quot U h).deg X = A.deg (U.proj.comap X) + ↑(-A.price U)

  deg_prod (A B : W.Bundle) (X Y) :
    (A.prod B).deg (X.prod Y) = A.deg X + B.deg Y
  red_prod (A B : W.Bundle) (v) (X Y) :
    (A.prod B).red v (X.prod Y) = (A.red v X).prod (B.red v Y)

  rebate {A B : W.Bundle} {f k} (h : A.Fee B f k) (X Y) (s : Finset V) (z : V → ℝ)
    (hz : ∀ v ∈ s, ∃ g d, ∃ q : A.Spec B f v g, z v ≤ q.defect X Y d) :
      A.deg X + B.deg Y + ↑(∑ v ∈ s, wt v * z v) ≤
        A.deg (X ⊓ f.comap Y) + B.deg (f.map X ⊔ Y) + ↑k

  specialize {A B : W.Bundle} {f} (h : A.Integral B f) (v) :
    A.Spec B f v (A.hot B f v)
  carries {A B : W.Bundle} {f v g} (h : A.Sync B f v g)
    {X Y} (hl : f.map X ≤ Y) : g.Carries (A.red v X) (B.red v Y)

  compFee {A B C : W.Bundle} {f f' k k'}
    (h : B.Fee C f k) (h' : A.Fee B f' k') :
    A.Fee C (f.comp f') (k+k')
  addFee {A B : W.Bundle} {f f' k k'}
    (h : A.Fee B f k) (h' : A.Fee B f' k') :
    A.Fee B (f+f') (k+k')
  negFee {A B : W.Bundle} {f k} (h : A.Fee B f k) : A.Fee B (-f) k

  compSync {A B C : W.Bundle} {f f' v g g'}
    (h : B.Sync C f v g) (h' : A.Sync B f' v g') :
    A.Sync C (f.comp f') v (g.comp g')
  addSync {A B : W.Bundle} {f f' v g g'}
    (h : A.Sync B f v g) (h' : A.Sync B f' v g') :
    A.Sync B (f+f') v (g+g')
  negSync {A B : W.Bundle} {f v g} (h : A.Sync B f v g) :
    A.Sync B (-f) v (-g)

  transport_ex (A : W.Bundle) {G} (e : A.face.Iso G) :
    ∃ c : W.Coat G, A.BasisChange c.bundle e

  integral_id (A : W.Bundle) :
    A.Integral A A.obj.id
  spec_id (A : W.Bundle) (v) :
    A.Spec A A.obj.id v (A.loc v).id

  integral_zero (A B : W.Bundle) :
    A.Integral B 0
  spec_zero (A B : W.Bundle) (v) :
    A.Spec B 0 v 0

  integral_fst (A B : W.Bundle) :
    (A.prod B).Integral A (A.obj.fst B.obj)
  spec_fst (A B : W.Bundle) (v) :
    (A.prod B).Spec A (A.obj.fst B.obj) v ((A.loc v).fst (B.loc v))

  integral_snd (A B : W.Bundle) :
    (A.prod B).Integral B (A.obj.snd B.obj)
  spec_snd (A B : W.Bundle) (v) :
    (A.prod B).Spec B (A.obj.snd B.obj) v ((A.loc v).snd (B.loc v))

  integral_inl (A B : W.Bundle) :
    A.Integral (A.prod B) (A.obj.inl B.obj)
  spec_inl (A B : W.Bundle) (v) :
    A.Spec (A.prod B) (A.obj.inl B.obj) v ((A.loc v).inl (B.loc v))

  integral_inr (A B : W.Bundle) :
    B.Integral (A.prod B) (A.obj.inr B.obj)
  spec_inr (A B : W.Bundle) (v) :
    B.Spec (A.prod B) (A.obj.inr B.obj) v ((A.loc v).inr (B.loc v))

  integral_incl (A : W.Bundle) (U h) :
    (A.sub U h).Integral A U.incl
  spec_incl (A : W.Bundle) (U h) (v) :
    (A.sub U h).Spec A U.incl v (A.red v U).incl

  integral_proj (A : W.Bundle) (U h) :
    A.Integral (A.quot U h) U.proj
  spec_proj (A : W.Bundle) (U h) (v) :
    A.Spec (A.quot U h) U.proj v (A.red v U).proj

  integral_eval {ι : Type} [Finite ι] (A : ι → W.Bundle) (i : ι) :
    (Bundle.pi A).Integral (A i) (Obj.eval (fun i => (A i).obj) i)
  spec_eval {ι : Type} [Finite ι] (A : ι → W.Bundle) (i : ι) (v) :
    (Bundle.pi A).Spec (A i) (Obj.eval (fun i => (A i).obj) i) v (Tower.eval (fun i => (A i).loc v) i)

  integral_single {ι : Type} [Finite ι] [DecidableEq ι] (A : ι → W.Bundle) (i : ι) :
    (A i).Integral (Bundle.pi A) (Obj.single (fun i => (A i).obj) i)
  spec_single {ι : Type} [Finite ι] [DecidableEq ι] (A : ι → W.Bundle) (i : ι) (v) :
    (A i).Spec (Bundle.pi A) (Obj.single (fun i => (A i).obj) i) v (Tower.single (fun i => (A i).loc v) i)

namespace Bundle
export Sound
  (rank_red red_top red_bot deg_bot good_top deg_bdd usc
   deg_sub deg_quot deg_prod red_prod
   integral_id spec_id integral_zero spec_zero integral_fst spec_fst
   integral_snd spec_snd integral_inl spec_inl integral_inr spec_inr
   integral_incl spec_incl integral_proj spec_proj
   integral_eval spec_eval integral_single spec_single)

namespace Fee
export Sound (rebate specialize)
alias comp := Sound.compFee
alias add := Sound.addFee
alias neg := Sound.negFee
end Fee

namespace Integral
export Sound (specialize)
end Integral

namespace Sync
export Sound (carries)
alias comp := Sound.compSync
alias add := Sound.addSync
alias neg := Sound.negSync
end Sync

end Bundle


end Conjectures.Bsd.ShaAvImpossibleV1.WC


section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR

namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj Tower
namespace WC

variable {V : Type} {wt : V → ℝ}

namespace Contour

variable {H : V → Stage} {motion : ∀ v, (H v).Motion} {C : Stage}
variable (F G : Contour C motion)

def barMap {v} {g : Tower.Hom (F.loc v) (G.loc v)}
    (h : g.Sends (F.base v) (G.base v)) (d) : Stage.Obj.Hom (F.bar v d) (G.bar v d) :=
  g.win h (h.down d)

def defect (f : Stage.Obj.Hom (F.obj) (G.obj)) {v} {g : Tower.Hom (F.loc v) (G.loc v)}
    (h : g.Sends (F.base v) (G.base v)) (X : F.obj.Cut) (Y : G.obj.Cut)
    (d : ℝ) : ℝ :=
  len (G.trace v d (f.map X ⊔ Y)) -
    len ((F.barMap G h d).map (F.trace v d X) ⊔ G.trace v d Y)

end Contour

structure Kit (wt : V → ℝ) where
  pos (v) : 0 < wt v
  C : Stage
  H : V → Stage
  motion : ∀ v, (H v).Motion
  unit (v) : (motion v).unit = 1
  cFull : C.Full
  cBounded : C.Bounded
  hFull (v) : (H v).Full
  hBounded (v) : (H v).Bounded
  Label : Contour C motion → Type 2
  d {F} : Label F → F.obj.Cut → WithBot ℝ
  prod {F G} : Label F → Label G →
    Ink Label (Stage.Obj.prod (F.obj) (G.obj)) (fun v => Tower.prod (F.loc v) (G.loc v))
      (fun v => (F.base v).prod (G.base v))
  Arrow {F G} : Label F → Label G → (Stage.Obj.Hom (F.obj) (G.obj)) →
    (∀ v, Tower.Hom (F.loc v) (G.loc v)) → Prop

namespace Kit

instance instCFull {wt : V → ℝ} (K : Kit wt) : K.C.Full := K.cFull
instance instCBounded {wt : V → ℝ} (K : Kit wt) : K.C.Bounded := K.cBounded
instance instHFull {wt : V → ℝ} (K : Kit wt) (v : V) : (K.H v).Full := K.hFull v
instance instHBounded {wt : V → ℝ} (K : Kit wt) (v : V) : (K.H v).Bounded := K.hBounded v

variable (K : Kit wt)
abbrev Face := Contour K.C K.motion

class Law : Prop where
  has : ∃ F, Nonempty (K.Label F)
  rank_red {F} (a : K.Label F) (v) (X) : (F.red v X).rank = len X
  red_top {F} (a : K.Label F) (v) : F.red v ⊤ = ⊤
  red_bot {F} (a : K.Label F) (v) : F.red v ⊥ = ⊥
  d_bot {F} (a : K.Label F) : K.d a ⊥ = 0
  good_top {F} (a : K.Label F) : K.d a ⊤ ≠ ⊥
  bdd {F} (a : K.Label F) : ∃ r : ℝ, ∀ X, K.d a X ≤ ↑r
  usc {F} (a : K.Label F) (r : ℝ) : IsClosed {X | ↑r ≤ K.d a X}
  id {F} (a : K.Label F) : K.Arrow a a F.obj.id (fun v => (F.loc v).id)
  zero {F G} (a : K.Label F) (b : K.Label G) : K.Arrow a b 0 0
  comp {F G H} {a : K.Label F} {b : K.Label G} {c : K.Label H} {f f' g g'} :
    K.Arrow b c f g → K.Arrow a b f' g' →
    K.Arrow a c (f.comp f') (fun v => (g v).comp (g' v))
  add {F G} {a : K.Label F} {b : K.Label G} {f f' g g'} :
    K.Arrow a b f g → K.Arrow a b f' g' →
    K.Arrow a b (f + f') (g + g')
  neg {F G} {a : K.Label F} {b : K.Label G} {f g} :
    K.Arrow a b f g → K.Arrow a b (-f) (-g)
  fst {F G} (a : K.Label F) (b : K.Label G) :
    K.Arrow (K.prod a b).label a (F.obj.fst G.obj)
      (fun v => (F.loc v).fst (G.loc v))
  snd {F G} (a : K.Label F) (b : K.Label G) :
    K.Arrow (K.prod a b).label b (F.obj.snd G.obj)
      (fun v => (F.loc v).snd (G.loc v))
  inl {F G} (a : K.Label F) (b : K.Label G) :
    K.Arrow a (K.prod a b).label (F.obj.inl G.obj)
      (fun v => (F.loc v).inl (G.loc v))
  inr {F G} (a : K.Label F) (b : K.Label G) :
    K.Arrow b (K.prod a b).label (F.obj.inr G.obj)
      (fun v => (F.loc v).inr (G.loc v))
  sends {F G} {a : K.Label F} {b : K.Label G} {f g}
    (h : K.Arrow a b f g) (v) : (g v).Sends (F.base v) (G.base v)
  carries {F G} {a : K.Label F} {b : K.Label G} {f g}
    (h : K.Arrow a b f g) (v) {X Y} (hl : f.map X ≤ Y) :
      (g v).Carries (F.red v X) (G.red v Y)
  rebate {F G} {a : K.Label F} {b : K.Label G} {f g}
    (h : K.Arrow a b f g) (X Y) (s : Finset V) (d : V → ℝ) :
      K.d a X + K.d b Y +
        ↑(∑ v ∈ s, wt v * F.defect G f (sends h v) X Y (d v)) ≤
      K.d a (X ⊓ f.comap Y) + K.d b (f.map X ⊔ Y)

namespace Arrow
export Law (comp add neg sends carries rebate)
end Arrow

end Kit

end WC

end Conjectures.Bsd.ShaAvImpossibleV1



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR

namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj Tower
namespace WC

variable {V : Type} {wt : V → ℝ}

namespace Kit
variable {K : Kit wt} [K.Law] {F G : K.Face}
variable {a : K.Label F} {b : K.Label G} {f : Stage.Obj.Hom (F.obj) (G.obj)}
variable {g : ∀ v, Tower.Hom (F.loc v) (G.loc v)}

theorem Arrow.grade (h : K.Arrow a b f g) (X Y) :
    K.d a X + K.d b Y ≤ K.d a (X ⊓ f.comap Y) + K.d b (f.map X ⊔ Y) := by
  simpa using h.rebate X Y ∅ 0

theorem Arrow.map (h : K.Arrow a b f g) (X) :
    K.d a X ≤ K.d a (X ⊓ f.ker) + K.d b (f.map X) := by
  simpa [Law.d_bot] using! h.grade X ⊥

variable (a b)

private theorem d_left (X) :
    K.d (K.prod a b).label (X.prod ⊥) = K.d a X := by
  apply le_antisymm
  · have e : X.prod ⊥ ⊓ (F.obj.fst G.obj).ker = ⊥ := by
      apply le_bot_iff.mp
      intro p hp
      exact Prod.ext hp.2 hp.1.2
    have h := (Law.fst a b).map (X.prod ⊥)
    rwa [e, Law.d_bot, zero_add, fst_map_prod] at h
  · have h := (Law.inl a b).map X
    have e : X ⊓ (F.obj.inl G.obj).ker = ⊥ := by
      apply le_bot_iff.mp
      intro x hx
      exact congrArg Prod.fst (Obj.Hom.mem_ker.mp hx.2)
    have r : (F.obj.inl G.obj).map X = X.prod ⊥ := by
      apply le_antisymm
      · exact Obj.Hom.map_le.mpr fun _ hx => ⟨hx, rfl⟩
      rintro ⟨x,y⟩ hp
      exact Obj.Hom.mem_map.mpr ⟨x,hp.1,Prod.ext rfl (Eq.symm hp.2)⟩
    rwa [e, Law.d_bot, zero_add, r] at h

theorem d_prod (X Y) :
    K.d (K.prod a b).label (X.prod Y) = K.d a X + K.d b Y := by
  apply le_antisymm
  · have e : X.prod Y ⊓ (F.obj.snd G.obj).ker = X.prod ⊥ := by
      apply Cut.ext; rintro ⟨x,y⟩
      exact ⟨fun ⟨⟨hx, _⟩, hy⟩ => ⟨hx, hy⟩, fun ⟨hx, hy⟩ => ⟨⟨hx, (show y = 0 from hy) ▸ Y.zero_mem⟩, hy⟩⟩
    have h := (Law.snd a b).map (X.prod Y)
    rwa [e, d_left, snd_map_prod] at h
  · have e : Y ⊓ (F.obj.inr G.obj).comap (X.prod ⊥) = ⊥ :=
      le_bot_iff.mp fun _ hy => hy.2.2
    have r : (F.obj.inr G.obj).map Y ⊔ X.prod ⊥ = X.prod Y := by
      apply le_antisymm
      · refine sup_le (Obj.Hom.map_le.mpr fun _ hy => ⟨X.zero_mem,hy⟩) ?_
        intro _ hp
        exact ⟨hp.1, (bot_le (a := Y)) hp.2⟩
      rintro ⟨x,y⟩ hp
      exact Cut.mem_sup.mpr ⟨_, Obj.Hom.mem_map.mpr ⟨y, hp.2, rfl⟩,
        (x,0), ⟨hp.1,rfl⟩, Prod.ext (zero_add x) (add_zero y)⟩
    have h := (Law.inr a b).grade Y (X.prod ⊥)
    rwa [e, Law.d_bot, zero_add, r, d_left, add_comm] at h

theorem red_prod (v X Y) :
    (K.prod a b).red v (X.prod Y) = (F.red v X).prod (G.red v Y) := by
  apply le_antisymm
  · intro p hp
    exact ⟨(Law.fst a b).carries v (fst_map_prod X Y).le hp,
      (Law.snd a b).carries v (snd_map_prod X Y).le hp⟩
  rintro ⟨x,y⟩ hp
  have hx : (F.obj.inl G.obj).map X ≤ X.prod Y :=
    Obj.Hom.map_le.mpr fun _ hx => ⟨hx, Y.zero_mem⟩
  have hy : (F.obj.inr G.obj).map Y ≤ X.prod Y :=
    Obj.Hom.map_le.mpr fun _ hy => ⟨X.zero_mem, hy⟩
  have e : (x,y) = (F.loc v).inl (G.loc v) x + (F.loc v).inr (G.loc v) y :=
    Prod.ext (add_zero x).symm (zero_add y).symm
  rw [e]
  exact ((K.prod a b).red _ _).add_mem ((Law.inl a b).carries v hx hp.1)
    ((Law.inr a b).carries v hy hp.2)

end Kit
end WC

end Conjectures.Bsd.ShaAvImpossibleV1



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR

namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj Tower
namespace WC

variable {V : Type} {wt : V → ℝ}

structure Anchor (W : WC wt) where
  Arrow {F G} : W.Label F → W.Label G → (Stage.Obj.Hom (F.obj) (G.obj)) →
    (∀ v, Tower.Hom (F.loc v) (G.loc v)) → Prop

namespace Anchor
variable {W : WC wt} (R : Anchor W)

def kit : Kit wt where
  pos := W.pos
  C := W.C
  H := W.H
  motion := W.motion
  unit := W.unit
  cFull := W.cFull
  cBounded := W.cBounded
  hFull := W.hFull
  hBounded := W.hBounded
  Label := W.Label
  d := W.d
  prod := W.prodLabel
  Arrow := R.Arrow

class Law : Prop where
  core : R.kit.Law
  d_sub {F} (a : W.Label F) (U h X) :
    W.d (W.subLabel a U h) X = W.d a (U.incl.map X)
  d_quot {F} (a : W.Label F) (U h X) :
    W.d (W.quotLabel a U h) X + W.d a U = W.d a (U.proj.comap X)
  incl {F} (a : W.Label F) (U h) :
    R.Arrow (W.subLabel a U h) a U.incl (fun v => (F.red v U).incl)
  proj {F} (a : W.Label F) (U h) :
    R.Arrow a (W.quotLabel a U h) U.proj (fun v => (F.red v U).proj)
  eval {ι : Type} [Finite ι] {F : ι → W.Face} (a : ∀ i, W.Label (F i)) (i) :
    R.Arrow (W.piLabel a).label (a i) (Obj.eval (fun j => (F j).obj) i)
      (fun v => Tower.eval (fun j => (F j).loc v) i)
  single {ι : Type} [Finite ι] [DecidableEq ι] {F : ι → W.Face} (a : ∀ i, W.Label (F i)) (i) :
    R.Arrow (a i) (W.piLabel a).label (Obj.single (fun j => (F j).obj) i)
      (fun v => Tower.single (fun j => (F j).loc v) i)
  transport {F G} (a : W.Label F) (e : F.Iso G) :
    ∃ b : W.Label G, R.Arrow a b e.cold.hom (fun v => (e.hot v).hom) ∧
      R.Arrow b a e.cold.symm.hom (fun v => (e.hot v).symm.hom)


structure Wire (A B : W.Bundle) (f : Stage.Obj.Hom (A.obj) (B.obj))
    (g : ∀ v, Tower.Hom (A.loc v) (B.loc v)) : Prop where
  arrow : R.kit.Arrow A.coat.label B.coat.label f g
  sends (v) : (g v).Sends (A.base v) (B.base v)

end Anchor
end WC

end Conjectures.Bsd.ShaAvImpossibleV1



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR

namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj Tower
namespace WC

variable {V : Type} {wt : V → ℝ}

namespace Kit
variable {K : Kit wt} {F G : K.Face}

variable (K) in

structure Frame (obj : K.C.Obj) (loc : ∀ v, Tower (K.motion v))
    (base : ∀ v, (loc v).Lat) where
  big : K.Face
  label : K.Label big
  num : big.obj.Cut
  p : Stage.Obj.Hom (num.sub) (obj)
  q v : Tower.Hom (big.red v num).sub (loc v)
  surj : Function.Surjective p
  onto v : (q v).Onto ((big.red v num).subLat (big.base v)) (base v)

variable {obj : K.C.Obj} {loc : ∀ v, Tower (K.motion v)} {base : ∀ v, (loc v).Lat}

namespace Frame
variable (A : K.Frame obj loc base)

def pre (X : obj.Cut) : A.big.obj.Cut := A.num.incl.map (A.p.comap X)

theorem mem_pre (X) (x : A.num.sub) : x.1 ∈ A.pre X ↔ A.p x ∈ X := by
  rw [pre, Obj.Hom.mem_map]
  exact ⟨fun ⟨y,hy,e⟩ => (Subtype.ext e : y=x) ▸ hy,fun h => ⟨x,h,rfl⟩⟩

theorem pre_top : A.pre ⊤ = A.num := by
  rw [pre, Obj.Hom.comap_top, Obj.Hom.map_top, Cut.range_incl]

theorem pre_mono : Monotone A.pre := A.num.incl.map_mono.comp A.p.comap_mono

theorem pre_le (X) : A.pre X ≤ A.num :=
  (A.pre_mono le_top).trans_eq A.pre_top

structure Valid : Prop where
  upper : K.d A.label A.num ≠ ⊥
  lower : K.d A.label (A.pre ⊥) ≠ ⊥
  kernel (v x) : A.q v x = 0 ↔ x.1 ∈ A.big.red v (A.pre ⊥)

end Frame

variable (K) in

structure Chart (F : K.Face) extends frame : K.Frame F.obj F.loc F.base where
  valid : frame.Valid
  match_red (v X x) : frame.q v x ∈ F.red v X ↔ x.1 ∈ frame.big.red v (frame.pre X)

namespace Frame

variable {A : K.Frame obj loc base}

abbrev inside (A : K.Frame obj loc base) (v) (X) :=
  (A.big.red v A.num).subSub (A.big.red v (A.pre X)) (A.big.red_mono v (A.pre_le X))

def Valid.red (h : A.Valid) (v) (X : obj.Cut) : (loc v).Sub :=
  (A.onto v).subImage (U := A.inside v X) fun x e =>
    A.big.red_mono v (A.pre_mono bot_le) ((h.kernel v x).mp e)

theorem Valid.mem_red (h : A.Valid) (v X x) :
    A.q v x ∈ h.red v X ↔ x.1 ∈ A.big.red v (A.pre X) :=
  (A.onto v).mem_subImage _ x

def Valid.ink (h : A.Valid) : Ink K.Chart obj loc base where
  red := h.red
  mono v X Y le y := by
    obtain ⟨x,rfl⟩ := (A.onto v).surjective y
    rw [h.mem_red,h.mem_red]
    exact fun hx => A.big.red_mono v (A.pre_mono le) hx
  label := ⟨A,h,h.mem_red⟩

end Frame

namespace Chart
variable (A : K.Chart F)

include A

theorem red_top (v) : F.red v ⊤ = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := (A.onto v).surjective y
  rw [A.match_red,Frame.pre_top]
  exact x.2

theorem red_bot (v) : F.red v ⊥ = ⊥ := by
  apply bot_unique
  intro y hy
  obtain ⟨x,rfl⟩ := (A.onto v).surjective y
  exact (A.valid.kernel ..).mpr ((A.match_red ..).mp hy)

def offset : ℝ := (K.d A.label (A.pre ⊥)).unbot A.valid.lower

theorem coe_offset : (↑A.offset : WithBot ℝ) = K.d A.label (A.pre ⊥) :=
  WithBot.coe_unbot ..

def d (X : F.obj.Cut) : WithBot ℝ :=
  K.d A.label (A.pre X) + ↑(-A.offset)

theorem d_add (X) : A.d X + K.d A.label (A.pre ⊥) = K.d A.label (A.pre X) := by
  rw [d, ← A.coe_offset, add_assoc, ← WithBot.coe_add]
  simp

theorem good_iff (X) : A.d X ≠ ⊥ ↔ K.d A.label (A.pre X) ≠ ⊥ := by simp [d]

theorem d_bot : A.d ⊥ = 0 := by
  apply (WithBot.add_right_inj A.valid.lower).mp
  rw [d_add, zero_add]

theorem good_top : A.d ⊤ ≠ ⊥ := (A.good_iff _).mpr (by rw [Frame.pre_top]; exact A.valid.upper)

theorem bdd [K.Law] : ∃ r : ℝ, ∀ X, A.d X ≤ ↑r := by
  obtain ⟨b,hb⟩ := Law.bdd A.label
  exact ⟨b + -A.offset, fun X => by rw [WithBot.coe_add]; exact add_le_add (hb _) le_rfl⟩

theorem usc [K.Law] (r : ℝ) : IsClosed {X | ↑r ≤ A.d X} := by
  have c : Continuous A.pre := A.num.incl.continuous_map.comp A.p.continuous_comap
  convert (Law.usc A.label (r + A.offset)).preimage c using 1
  ext X
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [WithBot.coe_add, coe_offset, ← A.d_add X, WithBot.add_le_add_iff_right A.valid.lower]

end Chart
end Kit
end WC
end Conjectures.Bsd.ShaAvImpossibleV1



section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR

namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj Tower
namespace WC

variable {V : Type} {wt : V → ℝ}

namespace Kit
variable {K : Kit wt} {F G : K.Face}

namespace Chart

section
variable (A : K.Chart F) (B : K.Chart G)
variable (f : Stage.Obj.Hom (F.obj) (G.obj)) (g : ∀ v, Tower.Hom (F.loc v) (G.loc v))

structure Square (i : Stage.Obj.Hom (A.big.obj) (B.big.obj)) (j : ∀ v, Tower.Hom (A.big.loc v) (B.big.loc v)) :
    Prop where
  arrow : K.Arrow A.label B.label i j
  cold (x : A.num.sub) : ∃ y : B.num.sub, i x.1 = y.1 ∧ f (A.p x) = B.p y
  hot v (x : (A.big.red v A.num).sub) : ∃ y : (B.big.red v B.num).sub,
    j v x.1 = y.1 ∧ g v (A.q v x) = B.q v y

def Arrow : Prop := ∃ i j, A.Square B f g i j
end

variable {A : K.Chart F} {B : K.Chart G}
variable {f : Stage.Obj.Hom (F.obj) (G.obj)} {g : ∀ v, Tower.Hom (F.loc v) (G.loc v)}
variable {i : Stage.Obj.Hom (A.big.obj) (B.big.obj)} {j : ∀ v, Tower.Hom (A.big.loc v) (B.big.loc v)}

namespace Square
variable (h : A.Square B f g i j)
include h

theorem pre_map {X Y} (le : f.map X ≤ Y) : i.map (A.pre X) ≤ B.pre Y := by
  refine Obj.Hom.map_le.mpr fun x hx => ?_
  obtain ⟨x,hx',rfl⟩ := Obj.Hom.mem_map.mp hx
  obtain ⟨y,e,r⟩ := h.cold x
  change i x.1 ∈ _
  rw [e,B.mem_pre,← r]
  exact Obj.Hom.map_le.mp le hx'

theorem pre_stop (X Y) :
    A.pre (X ⊓ f.comap Y) = A.pre X ⊓ i.comap (B.pre Y) := by
  apply le_antisymm
  · exact le_inf (A.pre_mono inf_le_left)
      (i.gc _ _ |>.mp (h.pre_map ((f.gc _ _).mpr inf_le_right)))
  intro x hx
  obtain ⟨x,hx',rfl⟩ := Obj.Hom.mem_map.mp hx.1
  obtain ⟨y,e,r⟩ := h.cold x
  apply (A.mem_pre ..).mpr
  refine ⟨hx', ?_⟩
  change f (A.p x) ∈ Y
  rw [r,← B.mem_pre,← e]
  exact hx.2

theorem pre_pass (X Y) :
    B.pre (f.map X ⊔ Y) = i.map (A.pre X) ⊔ B.pre Y := by
  refine le_antisymm ?_ (sup_le (h.pre_map le_sup_left) (B.pre_mono le_sup_right))
  intro y hy
  obtain ⟨y,hy',rfl⟩ := Obj.Hom.mem_map.mp hy
  obtain ⟨_,hx0,z,hz,eq⟩ := Cut.mem_sup.mp (Obj.Hom.mem_comap.mp hy')
  obtain ⟨x,hx,rfl⟩ := Obj.Hom.mem_map.mp hx0
  obtain ⟨x,rfl⟩ := A.surj x
  obtain ⟨w,e,r⟩ := h.cold x
  refine Cut.mem_sup.mpr ⟨w.1,Obj.Hom.mem_map.mpr ⟨x.1,(A.mem_pre ..).mpr hx,e⟩,
    (y-w).1, (B.mem_pre ..).mpr ?_, add_sub_cancel _ _⟩
  rw [map_sub,← eq,r,add_sub_cancel_left]
  exact hz

end Square

variable [K.Law]

namespace Arrow

theorem sends (h : A.Arrow B f g) (v) : (g v).Sends (F.base v) (G.base v) := by
  obtain ⟨i,j,h⟩ := h
  intro x hx
  obtain ⟨x,hx',rfl⟩ := (A.onto v).lift _ hx
  obtain ⟨y,e,r⟩ := h.hot v x
  rw [r]
  apply (B.onto v).sends
  change y.1 ∈ B.big.base v
  rw [← e]
  exact h.arrow.sends v hx'

theorem carries (h : A.Arrow B f g) (v) {X Y} (le : f.map X ≤ Y) :
    (g v).Carries (F.red v X) (G.red v Y) := by
  obtain ⟨i,j,h⟩ := h
  intro x hx
  obtain ⟨x,rfl⟩ := (A.onto v).surjective x
  obtain ⟨y,e,r⟩ := h.hot v x
  rw [r,B.match_red,← e]
  rw [A.match_red] at hx
  exact h.arrow.carries v (h.pre_map le) hx

theorem id (A : K.Chart F) : A.Arrow A F.obj.id (fun v => (F.loc v).id) :=
  ⟨_,_,Law.id A.label, fun x => ⟨x,rfl,rfl⟩, fun _ x => ⟨x,rfl,rfl⟩⟩

theorem zero (A : K.Chart F) (B : K.Chart G) : A.Arrow B 0 0 :=
  ⟨_,_,Law.zero _ _,fun _ => ⟨0,rfl,(map_zero B.p).symm⟩,
    fun v _ => ⟨0,rfl,(map_zero (B.q v)).symm⟩⟩

theorem comp {H : K.Face} {C : K.Chart H} {f' g'} (k : B.Arrow C f' g') (h : A.Arrow B f g) :
    A.Arrow C (f'.comp f) (fun v => (g' v).comp (g v)) := by
  obtain ⟨_,_,h⟩ := h
  obtain ⟨_,_,k⟩ := k
  refine ⟨_,_,k.arrow.comp h.arrow,fun x => ?_, fun v x => ?_⟩
  · obtain ⟨y,e,r⟩ := h.cold x
    obtain ⟨z,e',r'⟩ := k.cold y
    exact ⟨z, by rw [Obj.Hom.comp_apply, e, e'], by rw [Obj.Hom.comp_apply, r, r']⟩
  · obtain ⟨y,e,r⟩ := h.hot v x
    obtain ⟨z,e',r'⟩ := k.hot v y
    exact ⟨z, by rw [Tower.Hom.comp_apply, e, e'], by rw [Tower.Hom.comp_apply, r, r']⟩

theorem add {f' g'} (h : A.Arrow B f g) (k : A.Arrow B f' g') :
    A.Arrow B (f + f') (g + g') := by
  obtain ⟨_,_,h⟩ := h
  obtain ⟨_,_,k⟩ := k
  refine ⟨_,_,h.arrow.add k.arrow,fun x => ?_, fun v x => ?_⟩
  · obtain ⟨y,e,r⟩ := h.cold x
    obtain ⟨z,e',r'⟩ := k.cold x
    exact ⟨y+z,congrArg₂ _ e e',by change f (A.p x) + f' (A.p x) = B.p (y + z); rw [map_add, r, r']⟩
  · obtain ⟨y,e,r⟩ := h.hot v x
    obtain ⟨z,e',r'⟩ := k.hot v x
    exact ⟨y+z,congrArg₂ _ e e',by change g v (A.q v x) + g' v (A.q v x) = B.q v (y + z); rw [map_add, r, r']⟩

theorem neg (h : A.Arrow B f g) : A.Arrow B (-f) (-g) := by
  obtain ⟨_,_,h⟩ := h
  refine ⟨_,_,h.arrow.neg,fun x => ?_, fun v x => ?_⟩
  · obtain ⟨y,e,r⟩ := h.cold x
    exact ⟨-y,congrArg _ e,by change -f (A.p x) = B.p (-y); rw [map_neg, r]⟩
  · obtain ⟨y,e,r⟩ := h.hot v x
    exact ⟨-y,congrArg _ e,by change -g v (A.q v x) = B.q v (-y); rw [map_neg, r]⟩

end Arrow
end Chart
end Kit
end WC
end Conjectures.Bsd.ShaAvImpossibleV1