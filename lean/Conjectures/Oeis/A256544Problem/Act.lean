import Conjectures.Oeis.A256544Problem.Geometry

-- SPDX-License-Identifier: Apache-2.0
namespace A256544ProblemProof

namespace Triad.Grid
variable {M L n s : ℤ} {p g t : ℕ} {v w : V}

theorem Vec.stage_normal (x : Vec) (hp : p<6) (hg : g<4) (ht : t<4) :
    (x.stage p g).stage 0 (orient p g t)=(x.stage 0 t).stage p 0 := by
  change Vec.two (x.diag.perm p) ((x.off.stage p g).flip (orient p g t))=_
  rw [Trio.stage_flip x.off hp hg ht];rfl

theorem Vec.self_mirror (x : Vec) (ht : t<4) : (x.mirror t).mirror t=x := by
  rw [mirror_stage _ ht,mirror_stage _ ht]
  change Vec.two x.diag ((x.off.flip t).flip t)=_
  rw [Trio.flip_twice _ ht ht,show Nat.xor t t=0 by interval_cases t <;> rfl];rfl

theorem Vec.mirror_normal (x : Vec) (hp : p<6) (hg : g<4) (ht : t<4) :
    (x.stage p g).mirror (orient p g t)=(x.mirror t).stage p 0 := by
  rw [mirror_stage _ (orient_lt hp hg ht),mirror_stage _ ht,stage_normal _ hp hg ht]

theorem Vec.perm_act (x : Vec) (hp : p<6) : (x.stage p 0).act=x.act.stage p 0 := by
  interval_cases p <;> apply Vec.ext <;> simp only [stage,Trio.stage,Trio.flip,
    Trio.perm,diag,off,two,act] <;> ring

theorem Vec.rotate_stage (x : Vec) (hp : p<6) (hg : g<4) (ht : t<4) :
    (x.stage p g).rotate (orient p g t)=(x.rotate t).stage p g := by
  have hh := (x.rotate t).mirror_normal hp hg ht
  rw [rotate,self_mirror _ ht] at hh
  rw [rotate,mirror_normal _ hp hg ht,perm_act _ hp,←hh,self_mirror _ (orient_lt hp hg ht)]
  rfl

theorem Vec.mirror_sc (x : Vec) (s : ℤ) (t : ℕ) :
    (x.sc s).mirror t=(x.mirror t).sc s := by
  apply Vec.ext <;> simp only [sc,mirror] <;> ring

theorem Vec.mirror_sub (x y : Vec) (t : ℕ) :
    (x.sub y).mirror t=(x.mirror t).sub (y.mirror t) := by
  apply Vec.ext <;> simp only [sub,mirror] <;> ring

theorem Vec.act_sc (x : Vec) (r : ℤ) : (x.sc r).act=x.act.sc r := by
  apply Vec.ext <;> simp only [sc,act] <;> ring

theorem Vec.act_sub (x y : Vec) : (x.sub y).act=x.act.sub y.act := by
  apply Vec.ext <;> simp only [sub,act] <;> ring

theorem Vec.rotate_sc (x : Vec) (s : ℤ) (t : ℕ) :
    (x.sc s).rotate t=(x.rotate t).sc s := by
  rw [rotate,mirror_sc,act_sc,mirror_sc,rotate]

theorem Vec.rotate_sub (x y : Vec) (t : ℕ) :
    (x.sub y).rotate t=(x.rotate t).sub (y.rotate t) := by
  rw [rotate,mirror_sub,act_sub,mirror_sub,rotate,rotate]

theorem Vec.sc_sc (x : Vec) (s t : ℤ) : (x.sc s).sc t=x.sc (s*t) := by
  apply Vec.ext <;> simp only [sc] <;> ring

theorem Vec.act_twice (x : Vec) : x.act.act=x.sc 81 := by
  apply Vec.ext <;> simp only [sc,act] <;> ring

theorem hit_permute (M : ℤ) (v : V) (hp : p<6) : hit M (place v p 0)=hit M v := by
  interval_cases p <;> simp only [hit,place,Trio.stage,Trio.perm,Trio.flip,
    Trio.toV,values] <;> ring

theorem hit_stage (M : ℤ) (v : V) (hp : p<6) (hg : g<4) :
    hit M (place v p g)=hit M v := by
  rw [←hit_permute M v hp]
  interval_cases g <;> simp [hit,place,Trio.stage,Trio.flip,Trio.toV]

theorem side_stage (M n : ℤ) (v : V) (hp : p<6) (hg : g<4) :
    side M n (place v p g)=side M n v := by
  rw [side,←place_sc _ _ hp hg,hit_stage _ _ hp hg,side]

theorem signed_stage (M n : ℤ) (v : V) (hp : p<6) (hg : g<4) :
    signed M n (place v p g)=(signed M n v).stage p g := by
  rw [signed,side_stage _ _ _ hp hg,sym_stage _ hp hg,signed,Vec.stage_sc _ _ hp hg]

theorem House.lattice_stage (H : House M n L) (hv : v.mass=L) (hp : p<6) (hg : g<4) :
    lattice M n (place v p g)=(lattice M n v).stage p g := by
  simp only [lattice,floors,signed_stage _ _ _ hp hg]
  exact ((H.inside hv).move hp hg).1

theorem House.gaps_stage (H : House M n L) (hv : v.mass=L) (hp : p<6) (hg : g<4) :
    gaps M n (place v p g)=(gaps M n v).turn p := by
  simp only [gaps,floors,signed_stage _ _ _ hp hg]
  exact ((H.inside hv).move hp hg).2

theorem House.tips_stage (H : House M n L) (hv : v.mass=L) (hp : p<6) (hg : g<4) :
    tips M n (place v p g)=(tips M n v).stage p g := by
  simp only [tips,floors,signed_stage _ _ _ hp hg]
  exact (H.inside hv).move_shifts hp hg

theorem House.error_stage (H : House M n L) (hv : v.mass=L) (hp : p<6) (hg : g<4) :
    errorVec M n (place v p g)=(errorVec M n v).stage p g := by
  change ((signed _ _ _).sc 300).sub ((lattice _ _ _).sc M)=
    (((signed M n v).sc 300).sub ((lattice M n v).sc M)).stage p g
  rw [Vec.stage_sub _ _ hp hg,Vec.stage_sc _ _ hp hg,Vec.stage_sc _ _ hp hg,
    H.lattice_stage hv hp hg,signed_stage _ _ _ hp hg]

end Triad.Grid

namespace Triad.Grid

variable {M L n s : ℤ} {p g t u i : ℕ} {v w z : V}
variable {X Y E : Vec} {a : Trio}

def factor (M n : ℤ) (v w : V) := side M n v*side M n w
def diff (s : ℤ) (X Y : Vec) (t : ℕ) := (X.rotate t).sub (Y.sc (9*s))
def ray (M n : ℤ) (v : V) (t : ℕ) (w : V) : Arrow :=
  let s := factor M n v w
  ⟨t,s,diff s (lattice M n v) (lattice M n w) t,gaps M n w⟩
def chart (M n : ℤ) (v : V) (t : ℕ) (w : V) (u : ℕ) (z : V) : Tile :=
  ⟨gaps M n v,ray M n v t w,ray M n v u z⟩

theorem factor_sign (M n : ℤ) (v w : V) : Sign (factor M n v w) := by
  unfold factor
  rcases side_sign M n v with h|h <;> rcases side_sign M n w with k|k <;>
    rw [h,k] <;> norm_num [Sign]

theorem factor_mul (M n : ℤ) (v w : V) :
    factor M n v w * side M n w=side M n v := by
  rw [factor,mul_assoc,←sq,(side_sign M n w).sq,mul_one]

theorem House.ray_stage (H : House M n L) (hv : v.mass=L)
    (hd : Next v t w) (hp : p<6) (hg : g<4) :
    ray M n (place v p g) (orient p g t) (place w p g)=(ray M n v t w).stage p g := by
  have hw := hd.mass.trans hv
  simp only [ray,Arrow.stage,factor,side_stage _ _ _ hp hg,H.lattice_stage hv hp hg,
    H.lattice_stage hw hp hg,H.gaps_stage hw hp hg,diff,Vec.rotate_stage _ hp hg hd.1,
    Vec.stage_sub _ _ hp hg,Vec.stage_sc _ _ hp hg]

theorem House.chart_stage (H : House M n L) (hv : v.mass=L)
    (hd : Next v t w) (he : Next v u z) (hp : p<6) (hg : g<4) :
    chart M n (place v p g) (orient p g t) (place w p g) (orient p g u) (place z p g)=
      (chart M n v t w u z).stage p g := by
  simp only [chart,Tile.stage,H.gaps_stage hv hp hg,H.ray_stage hv hd hp hg,H.ray_stage hv he hp hg]

theorem Next.signed (M n : ℤ) (h : Next v t w) :
    (signed M n v).rotate t=(signed M n w).sc (9*factor M n v w) := by
  rw [Grid.signed,Grid.signed,Vec.rotate_sc,h.sym,Vec.sc_sc,Vec.sc_sc]
  congr 1
  have := factor_mul M n v w
  linear_combination -9*this

theorem Next.advance (M n : ℤ) (h : Next v t w) :
    advance M (errorVec M n v) (ray M n v t w)=(errorVec M n w).sc 9 := by
  let a := factor M n v w
  change (((((Grid.signed M n v).sc 300).sub ((lattice M n v).sc M)).rotate t).add
    ((diff a (lattice M n v) (lattice M n w) t).sc M)).sc a =
    (((Grid.signed M n w).sc 300).sub ((lattice M n w).sc M)).sc 9
  rw [Vec.rotate_sub,Vec.rotate_sc,Vec.rotate_sc,h.signed]
  change ((((Grid.signed M n w).sc (9*a)).sc 300 |>.sub
    (((lattice M n v).rotate t).sc M)).add ((diff a _ _ _).sc M)).sc a=_
  rcases (show Sign a from factor_sign M n v w) with ha|ha <;>
    rw [ha] <;> apply Vec.ext <;> simp only [diff,Vec.sc,Vec.sub,Vec.add] <;> ring

theorem Room.scale9 (h : Room M E a) : Room (9*M) (E.sc 9) a := by
  intro i hi
  rw [obs_sc]
  linarith [h i hi]

theorem House.cell (H : House M n L) (hv : v.mass=L) :
    Room M (errorVec M n v) (gaps M n v) := (H.inside hv).room H.pos

theorem House.permitted (H : House M n L) (hv : v.mass=L) (hd : Next v t w) (he : Next v u z) :
    Permitted M (errorVec M n v) (chart M n v t w u z) := by
  refine ⟨H.cell hv,?_,?_⟩
  · change Room (9*M) (advance M _ (ray M n v t w)) (gaps M n w)
    rw [hd.advance M n]
    exact (H.cell (hd.mass.trans hv)).scale9
  change Room (9*M) (advance M _ (ray M n v u z)) (gaps M n z)
  rw [he.advance M n]
  exact (H.cell (he.mass.trans hv)).scale9

def Present (M n L : ℤ) (h : Trio) (X : Tile) : Prop :=
  ∃ v w z : V, ∃ t u : ℕ, v.mass=L ∧ Next v t w ∧ Next v u z ∧ t≠u ∧
    h.md=(tips M n v).md ∧ X=chart M n v t w u z

theorem present_chart (M n : ℤ) (hv : v.mass=L) (hd : Next v t w) (he : Next v u z)
    (ht : t≠u) : Present M n L (tips M n v) (chart M n v t w u z) :=
  ⟨v,w,z,t,u,hv,hd,he,ht,rfl,rfl⟩

theorem Present.bounds {X : Tile} (h : Present M n L a X) : X.u.t<4 ∧ X.v.t<4 ∧ Distinct X := by
  obtain ⟨v,w,z,t,u,_,hd,he,ht,_,rfl⟩ := h
  exact ⟨hd.1,he.1,ht⟩

theorem other_three (v : V) (hv : v.mass % 3=2) (a : ℕ) :
    ∃ t w, Next v t w ∧ t≠a := by
  have aux (i j : ℕ) (hi : i<4) (hj : j<4) (hne : i≠j)
      (h₁ : Live (epsilon i).c (epsilon i).b v)
      (h₂ : Live (epsilon j).c (epsilon j).b v) : ∃ t w, Next v t w ∧ t≠a := by
    by_cases he : i=a
    · obtain ⟨w,hw⟩ := h₂.next
      exact ⟨j,w,⟨hj,hw⟩,by omega⟩
    obtain ⟨w,hw⟩ := h₁.next
    exact ⟨i,w,⟨hi,hw⟩,he⟩
  rcases all_directions v hv with h|h|h|h|h|h
  · exact aux 0 2 (by decide) (by decide) (by decide) h.1 h.2
  · exact aux 0 1 (by decide) (by decide) (by decide) h.1 h.2
  · exact aux 0 3 (by decide) (by decide) (by decide) h.1 h.2
  · exact aux 2 1 (by decide) (by decide) (by decide) h.1 h.2
  · exact aux 2 3 (by decide) (by decide) (by decide) h.1 h.2
  exact aux 1 3 (by decide) (by decide) (by decide) h.1 h.2

end Triad.Grid

namespace Triad.Grid

variable {M L n s : ℤ} {p g t u i : ℕ} {v w z : V}
variable {X Y : Vec} {a : Trio}

def spread (s : ℤ) (X Y : Vec) := X.act.sub (Y.sc (9*s))

theorem diff_norm (s : ℤ) (X Y : Vec) (ht : t<4) :
    (diff s X Y t).stage 0 t=spread s (X.stage 0 t) (Y.stage 0 t) := by
  simp only [←mirror_stage _ ht,diff,spread,Vec.rotate,Vec.mirror_sub,Vec.mirror_sc,
    Vec.self_mirror _ ht]

theorem reverse_spread (hs : Sign s) (X Y : Vec) :
    backwards s (spread s X Y)=spread s Y X := by
  rw [backwards,spread,Vec.act_sub,Vec.act_twice,Vec.act_sc]
  rcases hs with rfl|rfl <;> apply Vec.ext <;> simp only [spread,Vec.sc,Vec.sub] <;> omega

theorem reverse_mod (hs : Sign s) (d f : ℕ → ℤ) :
    backMod s (spread s (matrix d) (matrix f)) (shifts d)=(shifts f).md := by
  rcases hs with rfl|rfl <;> apply trio_ext <;>
    simp only [backMod,spread,Vec.act,Vec.sc,Vec.sub,matrix,Trio.md] <;> omega

theorem House.turn_back (H : House M n L) (hv : v.mass=L) (hd : Next v t w) :
    (ray M n v t w).backTriple (tips M n v)=(ray M n w t v).triple (tips M n w) := by
  have ht := hd.1
  have hw := hd.mass.trans hv
  have hs := factor_sign M n v w
  have hs' : factor M n w v=factor M n v w := mul_comm _ _
  simp only [Arrow.triple,Arrow.backTriple,ray,hs',diff_norm _ _ _ ht]
  rw [reverse_spread hs]
  change factors _ _ (backMod _ _ ((tips M n v).stage 0 t)) =
    factors _ _ ((tips M n w).stage 0 t)
  rw [←H.lattice_stage hv (by decide) ht,←H.lattice_stage hw (by decide) ht,
      ←H.tips_stage hv (by decide) ht,←H.tips_stage hw (by decide) ht]
  unfold tips lattice
  rw [reverse_mod hs,factors_md]

theorem House.return_score (H : House M n L) (hv : v.mass=L) (hd : Next v t w) :
    rival (tips M n v) (ray M n v t w)=score (tips M n w) (ray M n w t v) := by
  rw [rival,score,H.turn_back hv hd]
  rfl

theorem House.three_mass (H : House M n L) (hv : v.mass=L) : v.mass % 3=2 := by
  have := H.three
  omega

theorem House.back_ray (H : House M n L) (hv : v.mass=L) (hd : Next v t w)
    (ha : a.md=(tips M n v).md) :
    ∃ y Y, Present M n L y Y ∧ reverse3 a (ray M n v t w)=key3 y Y.u := by
  have hw := hd.mass.trans hv
  obtain ⟨r,b,he,hr⟩ := other_three w (H.three_mass hw) t
  refine ⟨_,_,present_chart M n hw hd.back he hr.symm,?_⟩
  rw [reverse3,Arrow.back_eq _ ha hd.1,H.turn_back hv hd]
  rfl

theorem House.back (H : House M n L) (x : Trio) (T : Tile) (h : Present M n L x T)
    (e : Arrow) (he : e=T.u ∨ e=T.v) :
    ∃ y Y, Present M n L y Y ∧ reverse3 x e=key3 y Y.u := by
  obtain ⟨v,w,z,t,u,hv,hd,hf,_,ha,rfl⟩ := h
  rcases he with rfl|rfl
  · exact H.back_ray hv hd ha
  exact H.back_ray hv hf ha

end Triad.Grid

end A256544ProblemProof
