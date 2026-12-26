import Conjectures.Oeis.A256544Problem.Invert

-- SPDX-License-Identifier: Apache-2.0
namespace A256544ProblemProof

namespace Triad.Grid

variable {M n L : ℤ} {v w v' w' : V} {i p t g : ℕ} {d f : ℕ → ℤ}

def front (d : ℕ → ℤ) : Trio := ⟨d 0,d 1,d 2⟩

def trip (i : ℕ) (d : ℕ → ℤ) : Trio :=
  if i<2 then ⟨d 0,d (i+3),d (i+9)⟩
  else if i<4 then ⟨d (i+9),d 1,d (i+3)⟩
  else ⟨d (i+3),d (i+9),d 2⟩

def offset5 (i : ℕ) (c : Trio) : Trio :=
  if i<2 then ⟨0,6*c.a,-6*c.a⟩
  else if i<4 then ⟨-6*c.b,0,6*c.b⟩
  else ⟨6*c.c,-6*c.c,0⟩

def Bridge (i : ℕ) (X Y : Vec) (c : Trio) :=
  (trip i (obs X)).sub (Y.diag.scale 25)=offset5 i c

def Trio.floorBy (x : Trio) (M s : ℤ) : Trio :=
  ⟨s*x.a/M,s*x.b/M,s*x.c/M⟩

theorem trip_sym (v : V) (hi : i<6) : trip i (obs (sym v))=(sym (turn5 v i)).diag := by
  interval_cases i <;> apply trio_ext <;>
    norm_num [trip,obs,coeff,Vec.dot,sym,turn5,Vec.diag] <;> ring

theorem front_sym (M n : ℤ) (v : V) :
    front (floors M n v)=((sym (sc 5 v)).diag).floorBy M (side M n v) := by
  apply trio_ext <;> simp only [front,floors,pieces,signed,obs_sc,Trio.floorBy] <;>
    norm_num [obs,coeff,Vec.dot,sym,Vec.diag,sc] <;> ring_nf

theorem trip_floors (M n : ℤ) (v : V) (hi : i<6) :
    trip i (floors M n v)=((sym (turn5 v i)).diag).floorBy M (side M n v) := by
  rw [←trip_sym _ hi]
  interval_cases i <;> norm_num [trip,floors,pieces,signed,obs_sc,Trio.floorBy]

theorem House.trip_eq (H : House M n L) (hv : v.mass=L) (hi : i<6)
    (h : turn5 v i=sc 5 w) : trip i (floors M n v)=front (floors M n w) := by
  rw [trip_floors _ _ _ hi,front_sym,H.side_eq hv hi h,h]

theorem trip_matrix (h : Complete d) (hi : i<6) (he : trip i d=front f) :
    Bridge i (matrix d) (matrix f) (offsets d) := by
  have hh : trip i (obs (matrix d))=
      ((trip i d).scale 300).sub ((offset5 i (offsets d)).scale (-1)) := by
    interval_cases i <;> apply trio_ext <;>
      norm_num [trip,offset5,h.marked,Trio.sub,Trio.scale,payCost,Trio.nth] <;> ring
  rw [Bridge,hh,he]
  apply trio_ext <;> simp only [Trio.sub,Trio.scale,front,matrix,Vec.diag] <;> ring

theorem House.bridge (H : House M n L) (hv : v.mass=L) (hi : i<6) (h : turn5 v i=sc 5 w) :
    Bridge i (lattice M n v) (lattice M n w) (gaps M n v) :=
  trip_matrix (H.inside hv).toComplete hi (H.trip_eq hv hi h)

theorem House.road (H : House M n L) (hw : w.mass=L) (hw' : w'.mass=L) (ht : t<4)
    (hr : Route t w w') :
    Bridge (nearby t) (lattice M n w) (lattice M n w') (gaps M n w) := by
  have hh := H.bridge hw (nearby_lt ht) hr
  rw [H.lattice_stage hw' (by decide) (tilt_lt ht)] at hh
  exact hh

theorem diff25_bridge (ht : t<4) (he : census d=census f)
    (h : Bridge (nearby t) (matrix d) (matrix f) (offsets d)) :
    diff25 t (offsets d)=diff25 t (offsets f) := by
  unfold census at he
  interval_cases t <;>
    norm_num [Bridge,nearby,trip,offset5,Trio.sub,Trio.scale,matrix,Vec.diag,obs,coeff,Vec.dot,
      diff25,meansY,Nat.beq,offsets] at h ⊢ <;> omega

theorem House.diff25_road (H : House M n L) (hw : w.mass=L) (hw' : w'.mass=L) (ht : t<4)
    (hr : Route t w w') :
    diff25 t (gaps M n w)=diff25 t (gaps M n w') := by
  apply diff25_bridge ht _ (H.road hw hw' ht hr)
  rw [H.census hw,H.census hw',H.route_side hw ht hr]

end Triad.Grid

namespace Triad.Grid

variable {M n L s : ℤ} {v w v' w' : V} {i p t g : ℕ} {d f : ℕ → ℤ}
variable {X Y X' Y' K : Vec} {c c' b b' : Trio}

def change5 (X Y : Vec) := X.five.sub (Y.sc 25)

structure Calibrated (K : Vec) (c d : Trio) : Prop where
  a : K.a=0
  b : K.b=6*c.a
  c₀ : K.c= -6*c.a
  x : K.x=7*c.a-25*d.a
  y : 125∣K.y
  z : 125∣K.z

theorem calibrate (h : Bridge 0 (matrix d) (matrix f) (offsets d))
    (e : Bridge 0 (matrix f) (matrix d) (offsets f)) :
    Calibrated (change5 (matrix d) (matrix f)) (offsets d) (offsets f) := by
  norm_num [Bridge,trip,obs,coeff,Vec.dot,Trio.sub,Trio.scale,Vec.diag,offset5] at h e
  constructor
  all_goals simp only [change5,Vec.sub,Vec.five,Vec.sc]
  · omega
  · omega
  · omega
  · omega
  · simp only [matrix];omega
  · simp only [matrix];omega

theorem House.calibrated (H : House M n L) (hv : v.mass=L) (h : Jump v v') :
    Calibrated (change5 (lattice M n v) (lattice M n v')) (gaps M n v) (gaps M n v') :=
  calibrate (H.bridge hv (by decide) h) (H.bridge (h.mass.trans hv) (by decide) h.back)

theorem Vec.five_sub (X Y : Vec) : (X.sub Y).five=X.five.sub Y.five := by
  apply Vec.ext <;> simp only [five,sub] <;> ring
theorem Vec.five_sc (X : Vec) (a : ℤ) : (X.sc a).five=X.five.sc a := by
  apply Vec.ext <;> simp only [five,sc] <;> ring

theorem sym_five (v : V) : (sym v).five=sym (turn5 v 0) := by
  apply Vec.ext <;> simp only [sym,Vec.five,turn5] <;> ring

theorem House.five_signed (H : House M n L) (hv : v.mass=L) (h : Jump v v') :
    (signed M n v).five=(signed M n v').sc 25 := by
  rw [signed,Vec.five_sc,sym_five,show turn5 v 0=sc 5 v' from h,sym_sc,Vec.sc_sc,
    signed,Vec.sc_sc,H.jump_side hv h]
  congr 1;ring

theorem House.lay (H : House M n L) (hv : v.mass=L) (h : Jump v v') :
    ((errorVec M n v).five.sc 3).add
        (((change5 (lattice M n v) (lattice M n v')).sc 3).sc M)=(errorVec M n v').sc 75 := by
  unfold errorVec remainder lattice
  rw [Vec.five_sub,Vec.five_sc,Vec.five_sc,H.five_signed hv h]
  apply Vec.ext <;> simp only [change5,Vec.sc,Vec.sub,Vec.add] <;> ring

def arc (t : ℕ) (s : ℤ) (X Y : Vec) (b : Trio) : Arrow :=
  ⟨t,s,diff s X Y t,b⟩

theorem uv_match (ht : t<4) (hs : Sign s) (hk : Calibrated (change5 X X') c c')
    (hr : Bridge (nearby t) Y Y' b) (b' : Trio) :
    let a := uv false c.a (arc t s X Y b) t
    let a' := uv true c'.a (arc (transport t) s X' Y' b') t
    a.1-a'.1=3*(change5 X X').y ∧ a.2-a'.2=3*(change5 X X').z := by
  obtain ⟨ha,hb,hc,hx,_,_⟩ := hk
  simp only [change5,Vec.five,Vec.sub,Vec.sc] at ha hb hc hx
  interval_cases t <;> rcases hs with rfl|rfl <;>
    norm_num [Bridge,nearby,trip,obs,coeff,Vec.dot,Trio.sub,Trio.scale,offset5,Vec.diag] at hr <;>
    norm_num [change5,Vec.five,Vec.sub,Vec.sc,uv,arc,diff,Vec.rotate,Vec.mirror,Vec.act,
        epsilon,transport,Trio.flip,meansY,Nat.beq,Nat.ble] <;> omega

end Triad.Grid

end A256544ProblemProof
