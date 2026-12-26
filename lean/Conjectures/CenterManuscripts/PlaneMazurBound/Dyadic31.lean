import Conjectures.CenterManuscripts.PlaneMazurBound.Models

namespace Level31
open Polynomial
open Level23 (V E e1 e2 e4 e8 vn vz Prim prim_scale rep2 even_sq Local
  quad_shift linear_part recenter line_new extract moved ysign init_data)
variable {W L S : ℚ[X]} {r δ A B a b c d l x y z : ℚ}

def g0 (r : ℚ) := (1-6*r-5*r^2-r^3)*(1-2*r-r^2+3*r^3)
def g1 (r : ℚ) := -8+4*3*r+2*27*r^2+r^2*r*(-44+r*(-70-18*r))
def g5 (r : ℚ) := -2*(7+9*r)
def g4 (r δ : ℚ) := -11+r*(-70-45*r)+δ*(-3)
def g3 (r δ : ℚ) := 2*9+r*(-44+r*(-140-60*r))+δ*g5 r
def g2 (r δ : ℚ) := 2*3+r*(54+r*(-66+r*(-140-45*r)))+δ*g4 r δ

lemma tower (r δ u : ℚ) :
    (1-6*(r+u)-5*(r+u)^2-(r+u)^3)*(1-2*(r+u)-(r+u)^2+3*(r+u)^3) =
    g0 r+δ*g2 r δ + (g1 r+δ*g3 r δ)*u +
    (u^2-δ)*(g2 r δ+g3 r δ*u+g4 r δ*u^2+g5 r*u^3+(-3)*u^4) := by
  unfold g0 g1 g2 g3 g4 g5
  ring

lemma vals (hr : V r 1) (hd : V δ 2) :
    V (g1 r) 3 ∧ V (g2 r δ) 1 ∧ V (g3 r δ) 1 ∧
      E (g4 r δ) 0 ∧ E (g5 r) 1 ∧ E (-3) 0 := by
  have hn : V r 0 := hr.w (by decide)
  have h3 : E (-3) 0 := by
    rw [show (-3:ℚ)=1-4 by norm_num]
    exact e1.sub e4.v (by decide)
  have h5 : E (g5 r) 1 := by
    have h : E 7 0 := by rw [show (7:ℚ)= -1+8 by norm_num]; exact e1.neg.add e8.v (by decide)
    exact e2.neg.mul (h.add ((show V 9 0 from vn 9).mul hr) (by decide))
  have h4 : E (g4 r δ) 0 := by
    have h : E (-11) 0 := by rw [show (-11:ℚ)= -3-8 by norm_num]; exact h3.sub e8.v (by decide)
    exact (h.add (hr.mul ((show V 70 0 from vn 70).neg.sub ((show V 45 0 from vn 45).mul hn)))
      (by decide)).add (hd.mul h3.v) (by decide)
  refine ⟨?_,?_,?_,h4,h5,h3⟩
  · have h' := (show V 70 0 from vn 70).neg.sub ((show V 18 0 from vn 18).mul hn)
    have hh := (show V 44 0 from vn 44).neg.add (hn.mul h')
    exact ((e8.neg.v.add ((e4.v.mul (show V 3 0 from vn 3)).mul hr)).add
      ((e2.v.mul (show V 27 0 from vn 27)).mul hr.sq)).add ((hr.sq.mul hr).mul hh)
  · have h' := (show V 140 0 from vn 140).neg.sub ((show V 45 0 from vn 45).mul hn)
    have hh := (show V 66 0 from vn 66).neg.add (hn.mul h')
    exact ((e2.v.mul (show V 3 0 from vn 3)).add (hr.mul
      ((show V 54 0 from vn 54).add (hn.mul hh)))).add ((hd.mul h4.v).w (by decide))
  · have h' := (show V 140 0 from vn 140).neg.sub ((show V 60 0 from vn 60).mul hn)
    have hh := (show V 44 0 from vn 44).neg.add (hn.mul h')
    exact ((e2.v.mul (show V 9 0 from vn 9)).add (hr.mul hh)).add
      ((hd.mul h5.v).w (by decide))

set_option maxHeartbeats 800000 in
lemma local_coeff (hl : l ≠ 0)
    (he : L^2-C d*U r δ*W^2=C (l^2)*F)
    (hL : L=C l*R r A B+U r δ*R r y z)
    (hw : W=C a+C b*(X-C r)+C c*(X-C r)^2) :
    2*A*B=g1 r+δ*g3 r δ ∧
    d*a^2=(l*B)^2-δ*y^2+2*l*A*y-l^2*g2 r δ ∧
    d*(2*a*b)=2*(l*B)*y-δ*(2*y*z)+2*l*A*z-l^2*g3 r δ ∧
    d*(b^2+2*a*c)=y^2+2*(l*B)*z-δ*z^2-l^2*g4 r δ ∧
    d*(2*b*c)=2*y*z-l^2*g5 r ∧
    d*c^2=z^2-l^2*(-3) := by
  apply extract (g := g0 r) hl
  intro u
  rw [← tower]
  rw [hL,hw] at he
  have hh := congrArg (Polynomial.eval (r+u)) he
  simp [R,U,F,add_sub_cancel_left] at hh
  exact hh

set_option maxHeartbeats 900000 in
lemma local_step {h : ℤ} (hr : V r 1) (hδ : E δ (2*h)) (hh : 1 ≤ h)
    (hB : E B (-h)) (hd : E d 0 ∨ E d 1) (hl : l ≠ 0)
    (hw : W.natDegree ≤ 2) (hL : L.natDegree ≤ 3) (hprim : Prim W)
    (h4 : E (W.coeff 0) 0 → V (W.coeff 1) 1 → V (W.coeff 2) 1 → V (W.coeff 1) 2)
    (he : L^2-C d*U r δ*W^2 = C (l^2)*F) (hu : U r δ ∣ L-C l*R r A B) :
    2 ≤ h ∧ ∃ r' δ' A' B' : ℚ, V r' 1 ∧ E δ' (2*(h-1)) ∧ E B' (-(h-1)) ∧
      E (W.coeff 2) 0 ∧ W=C (W.coeff 2)*U r' δ' ∧ W ∣ L-C l*R r' A' B' := by
  let a := W.coeff 0+W.coeff 1*r+W.coeff 2*r^2
  let b := W.coeff 1+2*r*W.coeff 2
  let c := W.coeff 2
  obtain ⟨ha,hb,hc,hp,h4'⟩ := moved hr hprim h4
  obtain ⟨y,z,hL'⟩ := linear_part (r := r) (δ := δ) (l := l) (A := A) (B := B) hL hu
  have hw' : W=C a+C b*(X-C r)+C c*(X-C r)^2 := quad_shift hw r
  obtain ⟨hj,e0,e1',e2',e3,e4'⟩ := local_coeff (A := A) (B := B) (y := y) (z := z) hl he hL' hw'
  obtain ⟨hf1,hf2,hf3,hf4,hf5,hf6⟩ := vals hr (hδ.w (by omega : 2 ≤ 2*h))
  have hA : V A (h+2) := by
    have ht : V (2*A*B) 3 := by rw [hj]; exact hf1.add ((hδ.v.mul hf3).w (by omega))
    exact ((ht.unmulR hB).unmul e2).w (by omega)
  let i := padicValRat 2 l-h
  have hl' : E l (i+h) := ⟨hl,by unfold i; omega⟩
  have hloc : Local h i δ d l A (l*B) y z a b c (g2 r δ) (g3 r δ) (g4 r δ) (g5 r) (-3) :=
    ⟨hh,hδ,hd,hl',hA,(hl'.mul hB).atEq (by omega),ha,hb,hc,hf2,hf3,hf4,hf5,hf6,
      hp,h4',e0,e1',e2',e3,e4'⟩
  obtain ⟨hh',ec,hv,hD,hB'⟩ := hloc.step
  have hw2 := recenter ec.ne hw'
  obtain ⟨A',hdiv⟩ := line_new ec.ne hl hL' hw2
  exact ⟨hh',_,_,A',_,hr.add hv,hD,hB',ec,hw2,hdiv⟩

noncomputable def G : ℚ[X] := C 6*X+C 5*X^2-C 1+X^3

lemma degG : G.natDegree = 3 := by
  have hl : (C 6*X+C 5*X^2-C 1 : ℚ[X]).natDegree < (X^3 : ℚ[X]).natDegree := by
    rw [natDegree_sub_C,natDegree_X_pow]
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    exact max_lt (lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp))
      (lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp))
  unfold G
  rw [natDegree_add_eq_right_of_natDegree_lt hl,natDegree_X_pow]

lemma monG : G.Monic := by
  change G.coeff G.natDegree=1
  rw [degG]
  simp only [G,coeff_add,coeff_sub,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow]
  norm_num

lemma remainder (h : G ∣ S^2-C d*W) :
    ∃ T : ℚ[X], T.natDegree ≤ 2 ∧ G ∣ T^2-C d*W := by
  let T := modByMonic S G
  have hn : G ≠ 1 := by
    intro he
    have hd := degG
    rw [he,natDegree_one] at hd
    contradiction
  have hd := natDegree_modByMonic_lt S monG hn
  rw [degG] at hd
  refine ⟨T,Nat.le_of_lt_succ hd,?_⟩
  have hu : T+G*divByMonic S G=S := modByMonic_add_div _ _
  obtain ⟨v,hv⟩ := h
  refine ⟨v-divByMonic S G*(T+S),?_⟩
  linear_combination hv+(T+S)*hu

lemma sq_coeff (hw : W.natDegree ≤ 2) (hs : S.natDegree ≤ 2)
    (h : G ∣ S^2-C d*W) :
    let x := S.coeff 0
    let y := S.coeff 1
    let z := S.coeff 2
    d*W.coeff 0=x^2+2*y*z-5*z^2 ∧ d*W.coeff 1=2*x*y+4*(8*z^2-3*y*z)-z^2 ∧
      d*W.coeff 2=y^2+2*x*z-10*y*z+19*z^2 := by
  intro x y z
  let T := C (x^2+2*y*z-5*z^2)+C (2*x*y+4*(8*z^2-3*y*z)-z^2)*X+C (y^2+2*x*z-10*y*z+19*z^2)*X^2
  have ht : G ∣ S^2-T := by
    refine ⟨C (2*y*z-5*z^2)+C (z^2)*X,?_⟩
    rw [show S=C x+C y*X+C z*X^2 from rep2 hs]
    unfold T G
    simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,map_one]
    ring
  have hg := dvd_sub ht h
  rw [show S^2-T-(S^2-C d*W)=C d*W-T by ring] at hg
  have he : C d*W=T := by
    apply sub_eq_zero.mp
    apply eq_zero_of_dvd_of_natDegree_lt hg
    rw [degG]
    have hT : T.natDegree ≤ 2 := by
      unfold T
      apply natDegree_add_le_of_degree_le
      · rw [add_comm,natDegree_add_C]
        exact le_trans (natDegree_C_mul_le _ _) (by simp)
      exact le_trans (natDegree_C_mul_le _ _) (by simp)
    exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (lt_of_le_of_lt
      (natDegree_C_mul_le _ _) (Nat.lt_succ_of_le hw)) (Nat.lt_succ_of_le hT))
  have hh (i : ℕ) := congrArg (fun p : ℚ[X] => p.coeff i) he
  have he0 := hh 0
  have he1 := hh 1
  have he2 := hh 2
  simp only [T,coeff_add,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X] at he0 he1 he2
  norm_num at he0 he1 he2
  exact ⟨he0,he1,he2⟩

lemma sq_four (ha : V a 0) (hb : V b 1) (hc : V c 0)
    (hp : E a 0 ∨ E b 0 ∨ E c 0) (he : V a 1 ∨ V c 1)
    (hx : V x 0) (hy : V y 0) (hz : V z 0) (hs : E x 0 ∨ E y 0 ∨ E z 0)
    (h0 : d*a=x^2+2*y*z-5*z^2) (h1 : d*b=2*x*y+4*(8*z^2-3*y*z)-z^2)
    (h2 : d*c=y^2+2*x*z-10*y*z+19*z^2) : V b 2 := by
  have hxy := (e2.v.mul hx).mul hy
  have hxz := (e2.v.mul hx).mul hz
  have hyz := (e2.v.mul hy).mul hz
  have hyz' : V (10*y*z) 1 := by
    rw [show (10:ℚ)=2*5 by norm_num]
    exact ((e2.v.mul (show V 5 0 from vn 5)).mul hy).mul hz
  have h5 : V 5 0 := vn 5
  have h19 : V 19 0 := vn 19
  have h4 : V (4*(8*z^2-3*y*z)) 2 := e4.v.mul (((show V 8 0 from vn 8).mul hz.sq).sub
    (((show V 3 0 from vn 3).mul hy).mul hz))
  have hu : V d 0 := by
    rcases hp with hi|hi|hi
    · have hh : V (d*a) 0 := by rw [h0]; exact (hx.sq.add (hyz.w (by decide))).sub (h5.mul hz.sq)
      exact hh.unmulR hi
    · have := hi.bound hb
      omega
    have hh : V (d*c) 0 := by
      rw [h2]
      exact ((hy.sq.add (hxz.w (by decide))).sub (hyz'.w (by decide))).add (h19.mul hz.sq)
    exact hh.unmulR hi
  have hz' : V z 1 := even_sq hz (by
    rw [show z^2=2*x*y+4*(8*z^2-3*y*z)-d*b by linear_combination h1]
    exact (hxy.add (h4.w (by decide))).sub (hu.mul hb))
  have imp0 (hv : V (d*a) 1) : V x 1 := even_sq hx (by
    rw [show x^2=d*a-2*y*z+5*z^2 by linear_combination -h0]
    exact (hv.sub hyz).add ((h5.mul hz'.sq).w (by decide)))
  have imp2 (hv : V (d*c) 1) : V y 1 := even_sq hy (by
    rw [show y^2=d*c-2*x*z+10*y*z-19*z^2 by linear_combination -h2]
    exact ((hv.sub hxz).add hyz').sub ((h19.mul hz'.sq).w (by decide)))
  have hd : E d 0 := by
    rcases hu.next with hd|hd
    · exact hd
    rcases hs with hi|hi|hi
    · have := hi.bound (imp0 (hd.mul ha)); omega
    · have := hi.bound (imp2 (hd.mul hc)); omega
    have := hi.bound hz'
    omega
  have hv : V (2*x*y) 2 := by
    rcases he with he|he
    · exact (e2.v.mul (imp0 (hu.mul he))).mul hy
    exact (e2.v.mul hx).mul (imp2 (hu.mul he))
  have hk : V (d*b) 2 := by rw [h1]; exact (hv.add h4).sub hz'.sq
  exact hk.unmul hd

lemma fa_four (hw : W.natDegree ≤ 2) (hp : Prim W)
    (hd : d ≠ 0) (h : G ∣ S^2-C d*W)
    (he : V (W.coeff 0) 1 ∨ V (W.coeff 2) 1)
    (hb : V (W.coeff 1) 1) : V (W.coeff 1) 2 := by
  obtain ⟨T,ht,hT⟩ := remainder h
  obtain ⟨ha,hb0,hc,hp⟩ := hp
  have hw0 : W ≠ 0 := by
    intro he
    rw [he] at hp
    simp [E] at hp
  have ht0 : T ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 2 ≠ 0),zero_sub] at hT
    have hn := eq_zero_of_dvd_of_natDegree_lt hT (by
      rw [degG,natDegree_neg]
      exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (Nat.lt_succ_of_le hw))
    exact neg_ne_zero.mpr (mul_ne_zero (C_ne_zero.mpr hd) hw0) hn
  obtain ⟨u,hu,hp'⟩ := prim_scale ht ht0
  have hdiv : G ∣ (C u*T)^2-C (u^2*d)*W := by
    rw [map_mul,map_pow,mul_pow,mul_assoc,← mul_sub]
    exact dvd_mul_of_dvd_right hT _
  obtain ⟨h0,h1,h2⟩ := sq_coeff hw (le_trans (natDegree_C_mul_le _ _) ht) hdiv
  obtain ⟨hx,hy,hz,hs⟩ := hp'
  exact sq_four ha hb hc hp he hx hy hz hs h0 h1 h2

lemma yunit (hx : V x 1) (hy : y^2=F.eval x) : E y 0 := by
  have hu : E (1-6*x-5*x^2-x^3) 0 := by
    rw [show x^3=x^2*x by ring]
    exact ((e1.sub ((show V 6 0 from vn 6).mul hx) (by decide)).sub
      ((show V 5 0 from vn 5).mul hx.sq) (by decide)).sub (hx.sq.mul hx) (by decide)
  have hv : E (1-2*x-x^2+3*x^3) 0 := by
    rw [show x^3=x^2*x by ring]
    exact ((e1.sub (e2.v.mul hx) (by decide)).sub hx.sq (by decide)).add
      ((show V 3 0 from vn 3).mul (hx.sq.mul hx)) (by decide)
  have he : E (y^2) 0 := by
    rw [hy]
    simp [F]
    exact hu.mul hv
  have hh := he.eq
  rw [padicValRat.pow] at hh
  exact ⟨by intro h; exact he.ne (by rw [h]; norm_num),by omega⟩

lemma init_div (hx : x ≠ 0) (hy : y^2=F.eval x) (hB : B*x=y-1) :
    X*(X-C x) ∣ (R r (1+B*r) B)^2-F := by
  let P := (R r (1+B*r) B)^2-F
  have h0 : P.eval 0=0 := by simp [P,R,F]
  have h1 : P.eval x=0 := by
    unfold P R
    rw [eval_sub,eval_pow,eval_add,eval_mul,eval_C,eval_C,eval_sub,eval_X,eval_C,← hy]
    rw [show 1+B*r+B*(x-r)=y by linear_combination hB,sub_self]
  have hd : X ∣ P := by simpa using (dvd_iff_isRoot.mpr (show P.IsRoot 0 from h0))
  obtain ⟨Q,hQ⟩ := hd
  rw [hQ,eval_mul,eval_X] at h1
  obtain ⟨T,hT⟩ := dvd_iff_isRoot.mpr (show Q.IsRoot x from (mul_eq_zero.mp h1).resolve_left hx)
  exact ⟨T,by change P=_; rw [hQ,hT]; ring⟩

lemma initial_step (hx : x ≠ 0) (hv : V x 1) (hy : y^2=F.eval x)
    (hd : d ≠ 0) (hs : G ∣ S^2-C d*(X*(X-C x))) :
    ∃ (h : ℤ) (r δ A B : ℚ), 1 ≤ h ∧ V r 1 ∧ E δ (2*h) ∧ E B (-h) ∧
      U r δ=X*(X-C x) ∧ U r δ ∣ (R r A B)^2-F := by
  obtain ⟨hw,hp,h0,h1⟩ := init_data x hv
  have h2 := fa_four hw hp hd hs (.inl (by rw [h0]; exact vz _)) (by rw [h1]; exact hv.neg)
  rw [h1] at h2
  have hx2 : 2 ≤ padicValRat 2 x := by
    have he := h2.resolve_left (neg_ne_zero.mpr hx)
    rwa [padicValRat.neg] at he
  let h := padicValRat 2 x-1
  let r := x/2
  have hr : E r h := E.div (show E x (padicValRat 2 x) from ⟨hx,rfl⟩) e2
  obtain ⟨z,hz,he⟩ := ysign (yunit hv hy)
  let B := (z-1)/x
  have hB : E B (-h) := (he.div (show E x (padicValRat 2 x) from ⟨hx,rfl⟩)).atEq (by unfold h; omega)
  have hu : U r (r^2)=X*(X-C x) := by
    have hh : x=2*r := by unfold r; ring
    unfold U
    rw [hh,map_mul,map_ofNat,map_pow]
    ring
  exact ⟨h,r,r^2,1+B*r,B,by unfold h; omega,hr.w (by unfold h; omega),hr.sq,hB,hu,
    by rw [hu]; exact init_div hx (hz.trans hy) (div_mul_cancel₀ _ hx)⟩

end Level31

namespace Level31
open Polynomial
open Level23 (V E Prim ysign)

variable {W L : ℚ[X]} {r δ d t : ℚ}

lemma usext : (U r δ).natDegree = 2 := Level23.usext (r := r) (δ := δ)

lemma lead6 : F.coeff 6 = -3 := by
  have he : F = C 1-C 8*X+C 6*X^2+C 18*X^3-C 11*X^4-C 14*X^5-C 3*X^6 := by
    unfold F
    simp only [map_one,map_ofNat]
    ring
  rw [he]
  simp only [coeff_sub,coeff_add,coeff_C,coeff_C_mul,coeff_X_pow,coeff_X]
  norm_num

lemma exact_two (hL : L.natDegree ≤ 3) (hW : W.natDegree ≤ 2)
    (ht : t ≠ 0) (he : L^2-C d*U r δ*W^2=C (t^2)*F) : W.natDegree = 2 := by
  by_contra hn
  have hd : (C d*U r δ*W^2).natDegree < 6 := by
    have h1 := natDegree_C_mul_le d (U r δ)
    rw [usext] at h1
    have h2 := natDegree_pow_le (p := W) (n := 2)
    exact lt_of_le_of_lt natDegree_mul_le (by omega)
  have h6 : (L^2).coeff 6 = L.coeff 3 ^ 2 := coeff_pow_of_natDegree_le (m := 2) hL
  have hq := congrArg (fun P : ℚ[X] => P.coeff 6) he
  change (L^2-C d*U r δ*W^2).coeff 6 = (C (t^2)*F).coeff 6 at hq
  rw [coeff_sub,h6,coeff_eq_zero_of_natDegree_lt hd,coeff_C_mul,lead6] at hq
  linarith [sq_nonneg (L.coeff 3),sq_pos_of_ne_zero ht]

lemma mod_half (ht : t ≠ 0) (he : L^2-C d*U r δ*W^2=C (t^2)*F) :
    W ∣ F-(C t⁻¹*L)^2 := by
  have hinv : C t⁻¹ ^ 2*C (t^2) = (1 : ℚ[X]) := by
    rw [← map_pow,← map_mul,← mul_pow,inv_mul_cancel₀ ht,one_pow,map_one]
  refine ⟨-C t⁻¹ ^ 2*C d*U r δ*W,?_⟩
  rw [mul_pow]
  linear_combination -(C t⁻¹ ^ 2)*he-F*hinv

lemma mod_next {P : ℚ[X]} (ht : t ≠ 0)
    (he : W ∣ F-(C t⁻¹*L)^2) (hu : W ∣ L-C t*P) : W ∣ P^2-F := by
  have hd := dvd_mul_of_dvd_right hu (C t⁻¹)
  rw [mul_sub,← mul_assoc,← map_mul,inv_mul_cancel₀ ht,map_one,one_mul] at hd
  have hh := dvd_add he (dvd_mul_of_dvd_left hd (C t⁻¹*L+P))
  rw [show F-(C t⁻¹*L)^2+(C t⁻¹*L-P)*(C t⁻¹*L+P) = -(P^2-F) by ring] at hh
  exact dvd_neg.mp hh

lemma fa_factor : G ∣ F := by
  refine ⟨-fb,?_⟩
  unfold F G fb
  simp only [map_one,map_ofNat]
  ring

theorem no_point (x y : ℚ) (hx : x ≠ 0) (hv : V x 1) (hy : y^2=F.eval x)
    (hglobal : ∀ W V : ℚ[X], W.natDegree = 2 → W ∣ F-V^2 →
      ∃ (d : ℚ) (s : ℚ[X]), (E d 0 ∨ E d 1) ∧ F ∣ s^2-C d*W)
    (hhalf : ∀ (r δ A B d : ℚ) (s : ℚ[X]), δ ≠ 0 → d ≠ 0 → F ∣ s^2-C d*U r δ →
      U r δ ∣ (R r A B)^2-F → ∃ (l w : ℚ[X]) (t : ℚ), l.natDegree ≤ 3 ∧
        w.natDegree ≤ 2 ∧ Prim w ∧ t ≠ 0 ∧ l^2-C d*U r δ*w^2 = C (t^2)*F ∧
        U r δ ∣ l-C t*R r A B) : False := by
  classical
  let P (n : ℕ) := ∃ (h : ℤ) (r δ A B : ℚ), h.toNat=n ∧ 1 ≤ h ∧
    V r 1 ∧ E δ (2*h) ∧ E B (-h) ∧ U r δ ∣ (R r A B)^2-F
  have flip {W P : ℚ[X]} (h : W ∣ P^2-F) : W ∣ F-P^2 := by
    rw [← neg_sub]
    exact dvd_neg.mpr h
  have nz {d : ℚ} (h : E d 0 ∨ E d 1) : d ≠ 0 := h.elim E.ne E.ne
  have hex : ∃ n : ℕ, P n := by
    obtain ⟨z,hz,_⟩ := ysign (yunit hv hy)
    have hh := init_div (r := 0) hx (hz.trans hy) (div_mul_cancel₀ (z-1) hx)
    have hdeg : (X*(X-C x)).natDegree=2 := by
      rw [natDegree_mul X_ne_zero (X_sub_C_ne_zero _),natDegree_X,natDegree_X_sub_C]
    obtain ⟨d,s,hd,hs⟩ := hglobal _ _ hdeg (flip hh)
    obtain ⟨h,r,δ,A,B,hh,hr,hδ,hB,_,hU⟩ := initial_step hx hv hy (nz hd) (fa_factor.trans hs)
    exact ⟨_,h,r,δ,A,B,rfl,hh,hr,hδ,hB,hU⟩
  obtain ⟨h,r,δ,A,B,hn,hh,hr,hδ,hB,hU⟩ := Nat.find_spec hex
  obtain ⟨d,s,hd,hs⟩ := hglobal _ _ usext (flip hU)
  obtain ⟨l,w,t,hl,hw,hp,ht,he,hu⟩ := hhalf r δ A B d s hδ.ne (nz hd) hs hU
  have hmod := mod_half ht he
  obtain ⟨d',s',hd',hs'⟩ := hglobal _ _ (exact_two hl hw ht he) hmod
  have h4 : E (w.coeff 0) 0 → V (w.coeff 1) 1 → V (w.coeff 2) 1 → V (w.coeff 1) 2 :=
    fun _ hb hc => fa_four hw hp (nz hd') (fa_factor.trans hs') (.inr hc) hb
  obtain ⟨hh',r',δ',A',B',hr',hδ',hB',_,hw',hu'⟩ :=
    local_step hr hδ hh hB hd ht hw hl hp h4 he hu
  have hdvd : U r' δ' ∣ w := by rw [hw']; exact dvd_mul_left _ _
  have hm := Nat.find_min' hex (m := (h-1).toNat)
    ⟨h-1,r',δ',A',B',rfl,by omega,hr',hδ',hB',hdvd.trans (mod_next ht hmod hu')⟩
  omega

end Level31
