import Conjectures.Oeis.A256544Problem.Act

-- SPDX-License-Identifier: Apache-2.0
namespace A256544ProblemProof

namespace Triad.Grid

variable {M L n : ℤ} {s i j : ℕ} {v w : V} {X Y : Vec} {d f : ℕ → ℤ}

def probe (d f : ℕ → ℤ) (s j : ℕ) :=
  sign s*obs (matrix d).act j-2700*f j

theorem probe_diag (d f : ℕ → ℤ) (s : ℕ) :
    census (probe d f s)=2700*(sign s*census d-census f) := by
  have e (X : Vec) : obs X.act 15=9*obs X 15 := by
    rw [obs_tr,obs_tr];simp only [Vec.act]; ring
  rw [census,probe,probe,probe]
  have := obs_sum_diag (matrix d).act
  rw [e,trace_matrix] at this
  unfold census
  unfold census at this
  linear_combination sign s*this

theorem probe_side (d : ℕ → ℤ) (s : ℕ) (h : Complete f) :
    Complete (probe d f s) := by
  constructor
  intro i hi
  simp only [census,probe]
  have hu := h.total i hi
  unfold census at hu
  linear_combination sign s*(obs_sum (matrix d).act hi) -
    sign s*(obs_sum_diag (matrix d).act)-2700*hu

theorem probe_vec (d f : ℕ → ℤ) (hs : s=0 ∨ s=4) :
    fromVec (probe d f s) 0 (sign s)=spread (sign s) (matrix d) (matrix f) := by
  rcases hs with rfl|rfl <;> apply Vec.ext <;>
    norm_num [probe,fromVec,sign,Vec.two,Trio.flip,obs,coeff,Vec.dot,spread,Vec.sub,Vec.sc] <;>
    simp only [matrix,shifts] <;> omega

theorem probe_cost (d f : ℕ → ℤ) (hs : s=0 ∨ s=4) :
    fromCost (probe d f s)=offsets f := by
  rcases hs with rfl|rfl <;> apply trio_ext <;>
    norm_num [fromCost,moveCost,probe,sign,obs,coeff,Vec.dot,offsets] <;> omega

theorem Inside.fraction (h : Inside M X) (hm : 0<M) (hi : i<15) :
    0≤2700*(obs X i-M*pieces M X i) ∧ 2700*(obs X i-M*pieces M X i)≤1674*M := by
  have hl (j : ℕ) : 0≤obs X j-M*pieces M X j := by
    rw [pieces,←Int.emod_def];exact Int.emod_nonneg _ hm.ne'
  have hh : ∃ j<6, i=j/2 ∨ i=j+3 ∨ i=j+9 := by
    by_cases hu : i<3
    · exact ⟨2*i,by omega,by omega⟩
    by_cases hv : i<9
    · exact ⟨i-3,by omega,by omega⟩
    exact ⟨i-9,by omega,by omega⟩
  obtain ⟨j,hj,he⟩ := hh
  have hp := obs_sum X hj
  rw [obs_tr] at hp
  have hd := h.top
  rw [band,←hp,←h.total _ hj,mul_add,mul_add] at hd
  have h₀ := hl (j/2)
  have h₁ := hl (j+3)
  have h₂ := hl (j+9)
  rcases he with rfl|rfl|rfl <;> omega

theorem zero_mirror (X : Vec) (hs : s=0 ∨ s=4) : X.mirror s=X := by
  rcases hs with rfl|rfl <;> norm_num [Vec.mirror]

theorem zero_rotate (X : Vec) : X.rotate 0=X.act := by
  simp only [Vec.rotate,zero_mirror _ (Or.inl rfl : (0:ℕ)=0 ∨ 0=4)]

theorem probe_fits (hs : s=0 ∨ s=4) (hm : 0<M) (h : Inside M Y)
    (he : X.act=Y.sc (9*sign s)) (d : ℕ → ℤ) :
    Fits s (probe d (pieces M Y) s) (remainder M X d) M := by
  intro i hi
  rw [normal_apply,zero_mirror _ hs,remainder,Vec.act_sub,Vec.act_sc,Vec.act_sc,
    he,obs_sub,obs_sc,obs_sc,obs_sc,probe]
  have e : sign s*(300*(9*sign s*obs Y i)-M*obs (matrix d).act i)+
      (sign s*obs (matrix d).act i-2700*pieces M Y i)*M=2700*(obs Y i-M*pieces M Y i) := by
    rcases hs with rfl|rfl <;> norm_num [sign] <;> ring
  rw [e]
  exact h.fraction hm hi

theorem House.diag (H : House M n L) (hv : v.mass=L) (hw : w.mass=L)
    (hs : s=0 ∨ s=4) (he : sign s=factor M n v w) :
    Grid.census (probe (floors M n v) (floors M n w) s)=totalZ s := by
  rw [probe_diag,H.census hv,H.census hw]
  unfold factor at he
  rcases hs with rfl|rfl <;> rcases side_sign M n v with ha|ha <;>
    rcases side_sign M n w with hb|hb <;> norm_num [ha,hb,sign] at he <;> norm_num [ha,hb,totalZ,charge,sign] <;> ring

theorem House.fits (H : House M n L) (hv : v.mass=L) (hd : Next v 0 w)
    (hs : s=0 ∨ s=4) (he : sign s=factor M n v w) :
    Fits s (probe (floors M n v) (floors M n w) s) (errorVec M n v) M := by
  refine probe_fits hs H.pos (H.inside (hd.mass.trans hv)) ?_ _
  rw [←zero_rotate,he,hd.signed]

theorem probe_arrow (M n : ℤ) (v w : V) (hs : s=0 ∨ s=4) (he : sign s=factor M n v w) :
    arrowOf 0 s (probe (floors M n v) (floors M n w) s)=ray M n v 0 w := by
  rw [arrowOf,probe_vec _ _ hs,probe_cost _ _ hs,ray,he,diff,zero_rotate]
  rfl

end Triad.Grid

namespace Triad.Grid

variable {M L n : ℤ} {c t s i j : ℕ} {v w : V} {X Y : Vec} {d f : ℕ → ℤ} {h : Trio}

def halves (c : ℕ) (h : Trio) : Trio :=
  ⟨(h.a-center c 0)/2,(h.b-center c 1)/2,(h.c-center c 2)/2⟩

def strand (c : ℕ) (h : Trio) : ℕ :=
  let x := halves c h
  6*((x.a-x.c) % 6).toNat+((x.b-x.c) % 6).toNat
def start3 (c : ℕ) (h : Trio) : ℕ := ((halves c h).c % 3).toNat
def encodeD (c : ℕ) (h : Trio) (t : ℕ) := 3*(t-1)+start3 c h

structure EvenTips (c : ℕ) (h : Trio) : Prop where
  a : h.a=center c 0+2*(halves c h).a
  b : h.b=center c 1+2*(halves c h).b
  k : h.c=center c 2+2*(halves c h).c

theorem even_offsets (he : offsets d=rootTrio c) : EvenTips c (shifts d) := by
  have ⟨ha,hb,hk⟩ := shift_parity d
  rw [he] at ha hb hk
  simp only [rootTrio] at ha hb hk
  constructor <;> simp only [halves] <;> omega

theorem even_tips (he : gaps M n v=rootTrio c) : EvenTips c (tips M n v) := even_offsets he

theorem strand_lt (c : ℕ) (h : Trio) : strand c h<36 := by
  dsimp only [strand];omega
theorem strand_a (c : ℕ) (h : Trio) :
    ((strand c h/6 : ℕ) : ℤ)=((halves c h).a-(halves c h).c) % 6 := by
  dsimp only [strand];omega
theorem strand_b (c : ℕ) (h : Trio) :
    ((strand c h % 6 : ℕ) : ℤ)=((halves c h).b-(halves c h).c) % 6 := by
  dsimp only [strand];omega
theorem start3_k (c : ℕ) (h : Trio) : (start3 c h : ℤ)=(halves c h).c % 3 := by
  unfold start3;omega

theorem encode_lt (c : ℕ) (h : Trio) (ht : t<4) : encodeD c h t<9 := by
  unfold encodeD start3;omega
theorem encode_r (c : ℕ) (h : Trio) (t : ℕ) : encodeD c h t % 3=start3 c h := by
  unfold encodeD start3;omega
theorem encode_axis (c : ℕ) (h : Trio) (ht : 0<t) : axisD (encodeD c h t)=t := by
  simp only [axisD,nadd,ndiv,encodeD,start3];omega

theorem EvenTips.start (e : EvenTips c h) (t : ℕ) :
    startMod c (strand c h) (encodeD c h t % 3)=h.md := by
  have := e.a
  have := e.b
  have := e.k
  rw [encode_r]
  simp only [startMod,start3_k,strand_a,strand_b,Trio.md,Trio.mk.injEq]
  omega

theorem EvenTips.alt (e : EvenTips c h) (hl : 0<t) (ht : t<4) :
    altD c (strand c h) (encodeD c h t)=strand c (h.flip t) := by
  change Grid.alt c _ (axisD (encodeD c h t)) (encodeD c h t % 3)=_
  rw [encode_axis _ _ hl,encode_r]
  simp only [Grid.alt,shiftH,nmul,nadd,strand_a,strand_b,start3_k]
  have hx := e.a
  have hy := e.b
  have hz := e.k
  unfold strand
  interval_cases t <;>
    norm_num [Trio.flip,halves,Nat.beq] at hx hy hz ⊢ <;> omega

end Triad.Grid

namespace Triad.Grid

variable {M L n : ℤ} {c t s i j : ℕ} {v w : V} {X Y : Vec} {d f : ℕ → ℤ} {h : Trio}

def common (a b : ℤ) : Vec := ⟨12*a,12*a,12*a,50*b,50*b,50*b⟩

theorem lattice_parts (he : offsets d=rootTrio c) :
    ∃ X : Vec, ∃ a b, matrix d=((base c (strand c (shifts d))).add (X.sc 300)).add (common a b) := by
  let u := halves c (shifts d)
  have e := even_offsets he
  have hu := e.a
  have hv := e.b
  have hw := e.k
  simp only [offsets,rootTrio,Trio.mk.injEq] at he
  refine ⟨⟨9*d 0+5*d 2-7*(d 5+d 6),-5*d 1-9*d 2+7*(d 3+d 4),0,
      (u.a-u.c)/6,(u.b-u.c)/6,0⟩,d 2,u.c,?_⟩
  apply Vec.ext <;> simp only [matrix,Vec.add,Vec.sc,base,common,u,strand_a,strand_b] <;> omega

theorem lift_parts (v : Vec) : ∃ w<27, ∃ X : Vec, v.act=(lift w).add (X.sc 9) := by
  let x := v.act.a
  let y := v.a-v.b-v.x+v.y
  let p := x/9
  let q := y/3
  let w := 3*(x % 9).toNat+(y % 3).toNat
  have h₀ : ((w/3 : ℕ) : ℤ)=x % 9 := by unfold w;omega
  have h₁ : ((w % 3 : ℕ) : ℤ)=y % 3 := by unfold w;omega
  refine ⟨w,by unfold w;omega,
    ⟨p,p+q,v.a+v.b+v.c-2*p-q,
      v.a-4*v.b-4*v.c-v.x+v.y+v.z+7*p,
      -2*v.a-v.b-4*v.c-v.x+v.y+v.z+7*p+q,
      -v.a-3*v.b-v.x+v.y+v.z+4*p-q⟩,?_⟩
  apply Vec.ext <;> simp only [lift,h₀,h₁,Vec.add,Vec.sc,p,q,x,y,Vec.act] <;> omega

theorem Vec.act_add (X Y : Vec) : (X.add Y).act=X.act.add Y.act := by
  apply Vec.ext <;> simp only [act,add] <;> ring

theorem obs_add (X Y : Vec) (i : ℕ) : obs (X.add Y) i=obs X i+obs Y i := by
  simp only [obs,Vec.dot,Vec.add];ring

theorem common_obs (a b : ℤ) (hi : i<15) : obs (common a b).act i % 2700=0 := by
  interval_cases i <;> norm_num [obs,coeff,Vec.dot,Vec.act,common] <;> omega

theorem mod_step (hs : s=0 ∨ s=4) (x y z r k : ℤ) (hz : z % 2700=0) :
    (sign s*(x+300*(y+9*r)+z)-2700*k) % 2700=
      ((((sign s*x) % 2700).toNat+((sign s*300*y) % 2700).toNat:ℕ):ℤ) % 2700 := by
  rcases hs with rfl|rfl <;> norm_num [sign] <;> omega

theorem probe_mod (he : offsets d=rootTrio c) (hs : s=0 ∨ s=4) (f : ℕ → ℤ) :
    ∃ w<27, MatchMod c (strand c (shifts d)) s w (probe d f s) := by
  obtain ⟨X,a,b,hX⟩ := lattice_parts he
  obtain ⟨w,hw,Y,hY⟩ := lift_parts X
  refine ⟨w,hw,?_⟩
  intro i hi
  simp only [probe,hX,Vec.act_add,Vec.act_sc,hY,obs_add,obs_sc,res,force_eq,nadd,
    baseResidue,stepResidue]
  exact mod_step hs _ _ _ _ _ (common_obs a b hi)

end Triad.Grid

namespace Triad.Grid

variable {M L n : ℤ} {c t s i j l tbl book N : ℕ} {v w z : V} {h : Trio}

theorem House.in_cell (H : House M n L) (hv : v.mass=L) (he : gaps M n v=rootTrio c) :
    InCell c (errorVec M n v) M := by
  have hh := H.cell hv
  rw [he] at hh
  exact hh.inCell

theorem House.query (H : House M n L) (hv : v.mass=L) (he : gaps M n v=rootTrio c)
    (hd : Next v 0 w) (hs : s=0 ∨ s=4) (hr : sign s=factor M n v w) :
    Query c (strand c (tips M n v)) s (probe (floors M n v) (floors M n w) s)
      (errorVec M n v) M := by
  have hw := hd.mass.trans hv
  have ha := H.diag hv hw hs hr
  exact ⟨strand_lt _ _,hs,H.fits hv hd hs hr,probe_mod he hs _,ha,fun j hj =>
    ((probe_side _ s (H.inside hw).toComplete).total j hj).trans ha⟩

def style (c : ℕ) (M n : ℤ) (v : V) := strand c (tips M n v)

structure Marked (M n : ℤ) (tbl : ℕ) (v w : V) (l i : ℕ) : Prop where
  bound : i<length tbl l
  pole : polarity (entry tbl l i)=0 ∨ polarity (entry tbl l i)=4
  meet : Meets (polarity (entry tbl l i)) (read15 (data (entry tbl l i))) (errorVec M n v) M
  eq : edge 0 (entry tbl l i)=ray M n v 0 w

theorem House.mark (H : House M n L) (hr : Recorded c tbl) (hv : v.mass=L)
    (he : gaps M n v=rootTrio c) (hd : Next v 0 w) :
    ∃ i, Marked M n tbl v w (style c M n v) i := by
  have h : ∃ s, (s=0 ∨ s=4) ∧ sign s=factor M n v w := by
    rcases factor_sign M n v w with ha|ha
    · exact ⟨0,Or.inl rfl,ha.symm⟩
    exact ⟨4,Or.inr rfl,ha.symm⟩
  obtain ⟨s,hs,ht⟩ := h
  have hq := H.query hv he hd hs ht
  obtain ⟨i,hi,hi'⟩ := hr.read H.pos (H.in_cell hv he) hq
  unfold style
  refine ⟨i,hi,hi'.1.symm ▸ hs,?_,(hi'.edge 0).trans (probe_arrow _ _ _ _ hs ht)⟩
  intro j hj
  rw [hi'.1,hi'.2 _ hj]
  exact (hq.fits j hj).1

theorem orient_self (ht : t<4) : orient 0 t t=0 := by
  interval_cases t <;> rfl

theorem Arrow.double (a : Arrow) (ht : t<4) (ha : a.t<4) :
    (a.stage 0 t).stage 0 t=a := by
  have h : orient 0 t (orient 0 t a.t)=a.t := by
    have hh : ∀ x y : Fin 4, orient 0 x.val (orient 0 x.val y.val)=y.val := by decide +kernel
    exact hh ⟨_,ht⟩ ⟨_,ha⟩
  have he : (a.D.stage 0 t).stage 0 t=a.D := by
    rw [←mirror_stage _ ht,←mirror_stage _ ht,Vec.self_mirror _ ht]
  simp only [stage,h,he]
  rfl

theorem Marked.other (hm : Marked M n tbl (place v 0 t) (place w 0 t) l i)
    (H : House M n L) (hv : v.mass=L) (hd : Next v t w) :
    Meets (t+polarity (entry tbl l i)) (read15 (data (entry tbl l i))) (errorVec M n v) M ∧
    edge t (entry tbl l i)=ray M n v t w := by
  have ht := hd.1
  constructor
  · have e := hm.meet
    rw [H.error_stage hv (by decide) ht,←mirror_stage _ ht] at e
    intro j hj
    rw [normal_alt _ _ ht hm.pole]
    exact e j hj
  have e := H.ray_stage hv hd (by decide : 0<6) ht
  rw [orient_self ht,←hm.eq] at e
  rw [←Arrow.double (ray M n v t w) ht ht,←e]
  have ee (b : ℕ) : edge t b=(edge 0 b).stage 0 t := by
    have hu : orient 0 t 0=t := by interval_cases t <;> decide
    simp only [edge,Arrow.stage,hu]
    rfl
  exact ee _

theorem House.classify (H : House M n L) (hb : Matched c tbl N book) (hr : Rated c tbl book 0 N)
    (hv : v.mass=L) (he : gaps M n v=rootTrio c)
    (_hd : Next v 0 w) (hf : Next v t z) (ht : 0<t)
    (hi : Marked M n tbl v w (style c M n v) i)
    (hj : Marked M n tbl (place v 0 t) (place z 0 t) (style c M n (place v 0 t)) j)
    (ho : style c M n v < style c M n (place v 0 t) ∨
       style c M n v=style c M n (place v 0 t) ∧ i ≤ j) :
    Governed (tips M n v).md (chart M n v 0 w t z) := by
  have ht' := hf.1
  have ha := even_tips he
  have hw := hi.pole
  have hz := hj.pole
  have haxis := encode_axis c (tips M n v) ht
  have hstyle : altD c (style c M n v) (encodeD c (tips M n v) t)=style c M n (place v 0 t) := by
    rw [style,style,H.tips_stage hv (by decide) ht']
    exact ha.alt ht ht'
  obtain ⟨hm,hu⟩ := hj.other H hv hf
  have hl : style c M n v<36 := strand_lt _ _
  have ha' := hb.extract hr H.pos (H.in_cell hv he) hl (encode_lt _ _ ht')
    hstyle hi.bound hj.bound ho (by omega) (by omega) hi.meet (by rw [haxis];exact hm)
  rw [haxis,hi.eq,hu,style,ha.start t] at ha'
  rw [chart,he]
  exact ha'

end Triad.Grid

end A256544ProblemProof
