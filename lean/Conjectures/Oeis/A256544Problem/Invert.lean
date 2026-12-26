import Conjectures.Oeis.A256544Problem.Trace

-- SPDX-License-Identifier: Apache-2.0
namespace A256544ProblemProof

namespace Triad.Grid

variable {M L n : ℤ} {c t s u p g i j tbl book N : ℕ} {v w z : V} {x y : Trio}

def unperm : ℕ → ℕ
  | 2 => 4
  | 4 => 2
  | p => p

def undo (p g : ℕ) := permAxis (unperm p) g

theorem unperm_lt (hp : p<6) : unperm p<6 := by interval_cases p <;> decide
theorem undo_lt (hp : p<6) (hg : g<4) : undo p g<4 := by
  have h : ∀ a : Fin 6, ∀ b : Fin 4, undo a.val b.val<4 := by decide +kernel
  exact h ⟨_,hp⟩ ⟨_,hg⟩

theorem undo_orient (hp : p<6) (hg : g<4) (ht : t<4) :
    orient (unperm p) (undo p g) (orient p g t)=t := by
  have h : ∀ a : Fin 6, ∀ b k : Fin 4,
      orient (unperm a.val) (undo a.val b.val) (orient a.val b.val k.val)=k.val := by decide +kernel
  exact h ⟨_,hp⟩ ⟨_,hg⟩ ⟨_,ht⟩

theorem orient_ne (hp : p<6) (hg : g<4) (ht : t<4) (hu : u<4) (he : t≠u) :
    orient p g t≠orient p g u := by
  intro e
  exact he (by rw [←undo_orient hp hg ht,←undo_orient hp hg hu,e])

theorem Trio.unpermute (x : Trio) (hp : p<6) : (x.perm p).perm (unperm p)=x := by
  interval_cases p <;> rfl

theorem Trio.undo_stage (x : Trio) (hp : p<6) (hg : g<4) :
    (x.stage p g).stage (unperm p) (undo p g)=x := by
  have hu := undo_lt hp hg
  rw [stage,stage,perm_flip _ (unperm_lt hp) hg,unpermute _ hp]
  change (x.flip (undo p g)).flip (undo p g)=x
  rw [flip_twice _ hu hu,show Nat.xor (undo p g) (undo p g)=0 from by
    generalize undo p g=k at hu ⊢;interval_cases k <;> rfl]
  rfl

theorem undo_place (v : V) (hp : p<6) (hg : g<4) :
    place (place v p g) (unperm p) (undo p g)=v := by
  change (((values v).stage p g).stage (unperm p) (undo p g)).toV=v
  rw [Trio.undo_stage _ hp hg];rfl

theorem Trio.stage_md (x : Trio) (hp : p<6) (hg : g<4) :
    (x.md.stage p g).md=(x.stage p g).md := by
  have hh : x.md.perm p=(x.perm p).md := by interval_cases p <;> rfl
  rw [stage,hh,flip_md _ hg,stage]

theorem place_align (v : V) (hp : p<6) (hg : g<4) (ht : t<4) :
    place (place v p g) 0 (orient p g t)=place v p (orient p 0 t) := by
  change (((values v).stage p g).flip (orient p g t)).toV=_
  rw [Trio.stage_flip _ hp hg ht,Trio.perm_flip _ hp ht]
  have e : permAxis p t=orient p 0 t := by
    have h : ∀ a : Fin 6, ∀ b : Fin 4, permAxis a.val b.val=orient a.val 0 b.val := by decide +kernel
    exact h ⟨_,hp⟩ ⟨_,ht⟩
  rw [e];rfl

theorem orient_start (hp : p<6) (ht : t<4) : orient p (orient p 0 t) t=0 := by
  have h : ∀ a : Fin 6, ∀ b : Fin 4, orient a.val (orient a.val 0 b.val) b.val=0 := by decide +kernel
  exact h ⟨_,hp⟩ ⟨_,ht⟩

theorem House.restore (H : House M n L) (hv : v.mass=L) (hd : Next v t w)
    (he : Next v u z) (hp : p<6) (hg : g<4) :
    ((tips M n (place v p g)).md.stage (unperm p) (undo p g)).md=(tips M n v).md ∧
    (chart M n (place v p g) (orient p g t) (place w p g) (orient p g u) (place z p g)).stage
      (unperm p) (undo p g) = chart M n v t w u z := by
  constructor
  · rw [Trio.stage_md _ (unperm_lt hp) (undo_lt hp hg),H.tips_stage hv hp hg,
      Trio.undo_stage _ hp hg]
  rw [←H.chart_stage ((place_mass _ hp hg).trans hv) (hd.stage hp hg) (he.stage hp hg)
    (unperm_lt hp) (undo_lt hp hg),undo_place _ hp hg,undo_place _ hp hg,undo_place _ hp hg,
    undo_orient hp hg hd.1,undo_orient hp hg he.1]

end Triad.Grid

namespace Triad.Grid

variable {M L n : ℤ} {c t s u p g i j tbl book N db : ℕ} {v w z : V} {x y : Trio}

def orientV (p t : ℕ) (v : V) := place v p (orient p 0 t)
def legend (c : ℕ) (M n : ℤ) (p t : ℕ) (v : V) := style c M n (orientV p t v)

theorem orientV_mass (v : V) (hp : p<6) (ht : t<4) :
    (orientV p t v).mass=v.mass := place_mass v hp (orient_lt hp (by decide) ht)

theorem House.orient_tag (H : House M n L) (hv : v.mass=L) (hp : p<6) (ht : t<4)
    (he : (gaps M n v).turn p=rootTrio c) : gaps M n (orientV p t v)=rootTrio c :=
  (H.gaps_stage hv hp (orient_lt hp (by decide) ht)).trans he

theorem orientV_next (hd : Next v t w) (hp : p<6) :
    Next (orientV p t v) 0 (orientV p t w) := by
  have h := hd.stage hp (orient_lt hp (by decide : 0<4) hd.1)
  rw [orient_start hp hd.1] at h
  exact h

theorem House.orient_mark (H : House M n L) (hr : Recorded c tbl)
    (hv : v.mass=L) (hp : p<6) (he : (gaps M n v).turn p=rootTrio c)
    (hd : Next v t w) :
    ∃ i, Marked M n tbl (orientV p t v) (orientV p t w) (legend c M n p t v) i :=
  H.mark hr ((orientV_mass _ hp hd.1).trans hv) (H.orient_tag hv hp hd.1 he) (orientV_next hd hp)

def Released (M n L : ℤ) (x : Trio) (A : Tile) :=
  ∃ y Y, Present M n L y Y ∧ Governed y Y ∧
    ∃ p<6, ∃ g<4, (y.stage p g).md=x.md ∧ A=Y.stage p g

theorem House.release (H : House M n L) (hb : Matched c tbl N book)
    (hr : Rated c tbl book 0 N) (hv : v.mass=L) (hp : p<6)
    (he : (gaps M n v).turn p=rootTrio c)
    (hd : Next v t w) (hf : Next v u z) (ht : t≠u)
    (hi : Marked M n tbl (orientV p t v) (orientV p t w) (legend c M n p t v) i)
    (hj : Marked M n tbl (orientV p u v) (orientV p u z) (legend c M n p u v) j)
    (ho : legend c M n p t v < legend c M n p u v ∨
       legend c M n p t v=legend c M n p u v ∧ i ≤ j) :
    Released M n L (tips M n v) (chart M n v t w u z) := by
  let g := orient p 0 t
  have hg : g<4 := orient_lt hp (by decide) hd.1
  have hp' : orient p g t=0 := orient_start hp hd.1
  have ha := orient_ne hp hg hd.1 hf.1 ht
  have ha' : 0<orient p g u := by omega
  have hw := (orientV_mass v hp hd.1).trans hv
  have hy := H.orient_tag hv hp hd.1 he
  have hv' := orientV_next hd hp
  have hz := hf.stage hp hg
  have hq := H.classify hb hr hw hy hv' hz ha' hi (j:=j) (by
    unfold orientV
    rw [place_align _ hp hg hf.1,place_align _ hp hg hf.1]
    exact hj) (by
    unfold orientV
    rw [place_align _ hp hg hf.1]
    exact ho)
  obtain ⟨hm,he'⟩ := H.restore hv hd hf hp hg
  rw [hp'] at he'
  refine ⟨_,_,?_,hq,unperm p,unperm_lt hp,undo p g,undo_lt hp hg,hm,he'.symm⟩
  exact ⟨_,_,_,_,_,hw,hv',hz,ha'.ne,by simp [Trio.md],rfl⟩

theorem House.present (H : House M n L) (C : Catalogue db)
    (a : Trio) (A : Tile) (h : Present M n L a A) :
    ∃ y Y, Present M n L y Y ∧ Governed y Y ∧
      ∃ p<6, ∃ g<4, (y.stage p g).md=a.md ∧
        (A=Y.stage p g ∨ A=(Y.stage p g).swap) := by
  obtain ⟨v,w,z,t,u,hv,hd,hf,ht,hm,rfl⟩ := h
  have ⟨ha,hb,hc⟩ := (H.cell hv).small H.pos
  obtain ⟨p,hp,c,hs,he⟩ := C.exists_sheet _ ha hb hc (offsets_sum _)
  have hw := (orientV_mass v hp hd.1).trans hv
  obtain ⟨tbl,N,book,hr,hu,hy⟩ := hs.reach H.pos (H.in_cell hw (H.orient_tag hv hp hd.1 he))
  obtain ⟨i,hi⟩ := H.orient_mark hr hv hp he hd
  obtain ⟨j,hj⟩ := H.orient_mark hr hv hp he hf
  by_cases ho : legend c M n p t v < legend c M n p u v ∨
      legend c M n p t v=legend c M n p u v ∧ i ≤ j
  · obtain ⟨y,Y,h₁,h₂,r,h₃,s,h₄,h₅,h₆⟩ := H.release hu hy hv hp he hd hf ht hi hj ho
    exact ⟨y,Y,h₁,h₂,r,h₃,s,h₄,h₅.trans hm.symm,Or.inl h₆⟩
  obtain ⟨y,Y,h₁,h₂,r,h₃,s,h₄,h₅,h₆⟩ := H.release hu hy hv hp he hf hd ht.symm hj hi (by omega)
  exact ⟨y,Y,h₁,h₂,r,h₃,s,h₄,h₅.trans hm.symm,Or.inr (congrArg Tile.swap h₆)⟩

end Triad.Grid

namespace Triad.Grid

variable {M n L : ℤ} {v w : V} {i p t g : ℕ}

def facing (v : V) (i : ℕ) := place v (firstP i) (firstG i)
def level5 (v : V) := (2*v.y+v.z) % 5
def tile5 (v : V) := (⟨v.x % 5,v.y % 5,v.z % 5⟩ : V)

theorem first_lt (hi : i<6) : firstP i<6 ∧ firstG i<4 := by
  interval_cases i <;> decide

theorem face_mass (v : V) (hi : i<6) : (facing v i).mass=v.mass :=
  place_mass v (first_lt hi).1 (first_lt hi).2

theorem tile5_mass (v : V) : (tile5 v).mass % 5=v.mass % 5 := by
  simp only [tile5,V.mass,sq]
  rw [Int.add_emod,Int.add_emod (v.x*v.x+_)]
  simp only [Int.add_emod (v.x*v.x) (v.y*v.y),Int.add_emod (v.x % 5*(v.x % 5)) (v.y % 5*(v.y % 5))]
  have aux (x : ℤ) : x*x % 5=x % 5*(x % 5) % 5 := Int.mul_emod _ _ _
  rw [←aux,←aux,←aux]

theorem tile5_level (v : V) (hi : i<6) : level5 (facing (tile5 v) i)=level5 (facing v i) := by
  interval_cases i <;> simp only [level5,facing,tile5,firstP,firstG,place,Trio.toV,
    Trio.stage,Trio.flip,Trio.perm,values] <;> omega

def raw5 (a b c : Fin 5) : V := ⟨a.val,b.val,c.val⟩

set_option maxHeartbeats 2000000 in
private theorem five_check :
    ∀ a b c : Fin 5, (raw5 a b c).mass % 5=1 ∨ (raw5 a b c).mass % 5=4 →
      ∃ j k : Fin 6, j.val≠k.val ∧ level5 (facing (raw5 a b c) j.val)=0 ∧
        level5 (facing (raw5 a b c) k.val)=0 := by decide +kernel

theorem split5 (h : v.mass % 5=1 ∨ v.mass % 5=4) (a : ℕ) :
    ∃ i<6, i≠a ∧ level5 (facing v i)=0 := by
  let b (x : ℤ) : Fin 5 := ⟨(x % 5).toNat,by omega⟩
  have e : raw5 (b v.x) (b v.y) (b v.z)=tile5 v := by
    simp only [b,raw5,tile5,V.mk.injEq];omega
  have hh := five_check (b v.x) (b v.y) (b v.z)
  rw [e,tile5_mass] at hh
  obtain ⟨j,k,hne,hj,hk⟩ := hh h
  rw [tile5_level _ j.isLt] at hj
  rw [tile5_level _ k.isLt] at hk
  by_cases he : j.val=a
  · exact ⟨k.val,k.isLt,by omega,hk⟩
  exact ⟨j.val,j.isLt,he,hj⟩

def Jump (v w : V) := turn5 v 0=sc 5 w

theorem House.jump (H : House M n L) (hv : v.mass=L) (a : ℕ) :
    ∃ i<6, i≠a ∧ ∃ w, Jump (facing v i) w := by
  obtain ⟨i,hi,hne,hh⟩ := split5 (v:=v) (by rw [hv];exact H.five) a
  refine ⟨i,hi,hne,?_⟩
  generalize facing v i=u at hh ⊢
  refine ⟨⟨u.x,(3*u.y+4*u.z)/5,(4*u.y-3*u.z)/5⟩,?_⟩
  simp only [level5,Jump,turn5,sc,V.mk.injEq] at hh ⊢
  exact ⟨trivial,by omega,by omega⟩

theorem Jump.mass (h : Jump v w) : w.mass=v.mass := by
  have he := turn5_mass v (i:=0) (by decide)
  rw [show turn5 v 0=sc 5 w from h,mass_sc] at he
  norm_num at he
  omega

theorem Jump.back (h : Jump v w) : Jump w v := by
  simp only [Jump,turn5,sc,V.mk.injEq] at h ⊢
  omega

theorem House.jump_side (H : House M n L) (hv : v.mass=L) (h : Jump v w) :
    side M n v=side M n w := by
  have hh := H.same hv (i:=0) (by decide)
  rw [show turn5 v 0=sc 5 w from h] at hh
  simp only [side,hh]

end Triad.Grid

namespace Triad.Grid

variable {M n L : ℤ} {v w v' w' : V} {i p t g : ℕ}

def nearby : ℕ → ℕ
  | 0 => 3
  | 1 => 5
  | 2 => 4
  | _ => 2
def tilt : ℕ → ℕ
  | 0 | 3 => 3
  | _ => 2

theorem nearby_lt (ht : t<4) : nearby t<6 := by interval_cases t <;> decide
theorem tilt_lt (ht : t<4) : tilt t<4 := by interval_cases t <;> decide
theorem transport_lt (ht : t<4) : transport t<4 := by interval_cases t <;> decide

theorem transport_ne {u : ℕ} (h : t≠u) : transport t≠transport u := by
  intro he
  exact h (by rw [←transport_inv t,←transport_inv u,he])

theorem cross_formula (v : V) (ht : t<4) :
    turn5 (pivot v t) (nearby t)=place (pivot (turn5 v 0) (transport t)) 0 (tilt t) := by
  interval_cases t <;> simp only [turn5,pivot,transport,nearby,place,tilt,values,Trio.toV,
    Trio.stage,Trio.perm,Trio.flip,epsilon,swing,V.bend,V.flip,V.mk.injEq] <;> omega

theorem turn5_scale (v : V) (k : ℤ) (hi : i<6) : turn5 (sc k v) i=sc k (turn5 v i) := by
  interval_cases i <;> simp only [turn5,sc,V.mk.injEq] <;> refine ⟨by ring,by ring,by ring⟩

theorem place_twice (v : V) (ht : t<4) : place (place v 0 t) 0 t=v := by
  interval_cases t <;> simp [place,Trio.toV,Trio.stage,Trio.flip,Trio.perm,values]

def Route (t : ℕ) (w w' : V) := turn5 w (nearby t)=sc 5 (place w' 0 (tilt t))

theorem cross (h : Jump v v') (hd : Next v t w) :
    ∃ w', Next v' (transport t) w' ∧ Route t w w' := by
  have ht := hd.1
  have hg := tilt_lt ht
  have hh := cross_formula v ht
  rw [hd.2,turn5_scale _ _ (nearby_lt ht),show turn5 v 0=sc 5 v' from h] at hh
  have hs : pivot (sc 5 v') (transport t)=sc 5 (pivot v' (transport t)) := swing_sc _ _ _ _
  rw [hs,place_sc _ _ (by decide) hg] at hh
  have lem (x y : V) (e : sc 3 x=sc 5 y) : ∃ z, x=sc 5 z ∧ y=sc 3 z := by
    refine ⟨⟨2*y.x-x.x,2*y.y-x.y,2*y.z-x.z⟩,?_⟩
    cases x;cases y;simp only [sc,V.mk.injEq] at e ⊢;omega
  obtain ⟨z,hz,hy⟩ := lem _ _ hh
  refine ⟨place z 0 (tilt t),⟨transport_lt ht,?_⟩,?_⟩
  · rw [←place_sc _ _ (by decide) hg,←hy,place_twice _ hg]
  rw [Route,place_twice _ hg]
  exact hz

theorem House.side_eq (H : House M n L) (hv : v.mass=L) (hi : i<6)
    (h : turn5 v i=sc 5 w) : side M n v=side M n w := by
  have hh := H.same hv hi
  rw [h] at hh
  simp only [side,hh]

theorem House.route_side (H : House M n L) (hw : w.mass=L) (ht : t<4)
    (h : Route t w w') : side M n w=side M n w' :=
  (H.side_eq hw (nearby_lt ht) h).trans (side_stage _ _ _ (by decide) (tilt_lt ht))

end Triad.Grid

end A256544ProblemProof
