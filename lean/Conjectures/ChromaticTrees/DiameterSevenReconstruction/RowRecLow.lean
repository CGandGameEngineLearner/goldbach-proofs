import Conjectures.ChromaticTrees.DiameterSevenReconstruction.RowRecAssign

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.Pencils
/-!
# Cubic and quartic denominators

For these two profiles the pencil identity implies that the remainder
of the cube of the numerator is proportional to a monic square.
We prove the polynomial divisions and rule the squares out over Q.
-/

noncomputable section
open Polynomial
namespace D7.Low

def D₃ (t : ℚ) := cubic (3*t+1) (3*t+3) (t+3)
def D₄ (t : ℚ) := quart (4*t+1) (6*t+4) (4*t+6) (t+4)
def N₃ (t : ℚ) := lin (t+1)
def N₄ (t : ℚ) := quad (2*t+1) (2+t)

def rem₃ (t : ℚ) : Poly := C t * (C (t*(t+3)) + X * (C (3*t+3) + X * C 2))
def rem₄ (t : ℚ) : Poly :=
  C t * (C (4*t^2-5*t-2) + X * (C (6*t^2-5) +
    X * (C (2*t^2+5*t-4) + X * C (2*t-1))))

theorem normalization₃ (t : ℚ) :
    X * D₃ t = lin 1^3 * lin t - C t ∧ X * N₃ t = lin 1 * lin t - C t := by
  simp [D₃, cubic, N₃, lin, map_ofNat]
  constructor <;> ring

theorem normalization₄ (t : ℚ) :
    X * D₄ t = lin 1^4 * lin t - C t ∧ X * N₄ t = lin 1^2 * lin t - C t := by
  simp [D₄, quart, N₄, quad, lin, map_ofNat]
  constructor <;> ring

theorem division₃ (t : ℚ) : N₃ t ^ 3 = D₃ t + rem₃ t := by
  simp [N₃,lin,D₃,cubic,rem₃,map_ofNat]
  ring

theorem division₄ (t : ℚ) :
    N₄ t ^ 3 = D₄ t * quad (t^2+4*t+1) (2*t+2) + rem₄ t := by
  simp [N₄,quad,D₄,quart,rem₄,map_ofNat]
  ring

lemma square_condition {D U N Q T R : Poly} {b c w : ℚ}
    (hQ : D ∣ Q - C b) (hp : U = D + C c * N)
    (hq : Q * lin w^2 = U^3) (hr : N^3 = D*T+R)
    (hd : (C c^3 * R - C b * lin w^2).natDegree < D.natDegree) :
    C c^3 * R = C b * lin w^2 := by
  have H := residue_power 3 hQ hp hq
  rw [hr, mul_add, add_sub_assoc, dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_right D T) _)] at H
  exact sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt H hd)

lemma square_coeff (b w : ℚ) :
    C b * lin w^2 = C (b*w^2) + X * (C (2*b*w) + X * C b) := by
  simp [lin,map_ofNat]
  ring

/-- Three copies of the distinguished size and a spare position. -/
theorem exclude_cubic (x t w c b : ℚ) (hx : 0 < x) (ht : 0 < t) (hc : c ≠ 0)
    (hp : lin x * lin w^2 = D₃ t + C c * N₃ t)
    (hQ : D₃ t ∣ lin x^3 * lin w^4 - C b) : False := by
  have hquot : lin x^3 * lin w^4 * lin w^2 = (lin x * lin w^2)^3 := by ring
  have h := square_condition hQ hp hquot
    (show N₃ t ^ 3 = D₃ t * 1 + rem₃ t by simpa using division₃ t) (by
      have hdeg : (D₃ t).natDegree = 3 := by unfold D₃ cubic; compute_degree!
      rw [hdeg]
      unfold rem₃ lin
      compute_degree!)
  rw [square_coeff] at h
  have a0 : c^3 * (t * (t*(t+3))) = b*w^2 := by
    simpa [rem₃, ← map_pow] using congrArg (fun f : Poly => f.coeff 0) h
  have a1 : c^3 * (t * (3*t+3)) = 2*b*w := by
    simpa [rem₃, ← map_pow] using congrArg (fun f : Poly => f.coeff 1) h
  have a2 : c^3 * (t * 2) = b := by
    simpa [rem₃, ← map_pow] using congrArg (fun f : Poly => f.coeff 2) h
  rw [← a2] at a0 a1
  have nz : c^3*t ≠ 0 := mul_ne_zero (pow_ne_zero _ hc) ht.ne'
  have b0 : t*(t+3) = 2*w^2 := by
    apply mul_left_cancel₀ nz
    linear_combination a0
  have b1 : 3*t+3 = 4*w := by
    apply mul_left_cancel₀ nz
    linear_combination a1
  have eq : (t-3)^2=0 := by
    linear_combination -8*b0 + (3*t+3+4*w)*b1
  have e : x+2*w=t+3 := by
    have hl : (lin x * lin w^2).coeff 2 = x+2*w := by
      rw [show lin x * lin w^2 = cubic (x*w^2) (2*w*x+w^2) (x+2*w) by
        simp [lin,cubic,map_ofNat]; ring]
      norm_num only [cubic, coeff_add, coeff_X_mul, coeff_X_mul_zero, coeff_C]
      simp
    rw [← hl, hp]
    norm_num only [D₃, N₃, cubic, lin, coeff_add, coeff_X_mul, coeff_X_mul_zero, coeff_C_mul, coeff_C, coeff_X]
    simp
  linarith [sq_eq_zero_iff.mp eq]

/-- Four copies of the distinguished size and a spare position. -/
theorem exclude_quartic (t w c b : ℚ) (ht : 0 < t) (hc : c ≠ 0) (U Q : Poly)
    (hp : U = D₄ t + C c * N₄ t) (hQ : D₄ t ∣ Q - C b)
    (hq : Q * lin w^2 = U^3) : False := by
  have h := square_condition hQ hp hq (division₄ t) (by
    have hdeg : (D₄ t).natDegree = 4 := by unfold D₄ quart; compute_degree!
    rw [hdeg]
    unfold rem₄ lin
    compute_degree!)
  rw [square_coeff] at h
  have h3 : c^3 * (t * (2*t-1)) = 0 := by
    simpa [rem₄, ← map_pow] using congrArg (fun f : Poly => f.coeff 3) h
  have hhalf : t=1/2 := by
    linarith [(mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (pow_ne_zero _ hc))).resolve_left ht.ne']
  rw [hhalf] at h
  have h0 := congrArg (fun f : Poly => f.coeff 0) h
  have h1 := congrArg (fun f : Poly => f.coeff 1) h
  have h2 := congrArg (fun f : Poly => f.coeff 2) h
  norm_num [rem₄, ← map_pow] at h0 h1 h2
  have hsq : (2*b*w)^2 = 4*(b*w^2)*b := by ring
  rw [← h0, ← h1, ← h2] at hsq
  have hzero : c^6 = 0 := by linear_combination (-16/7)*hsq
  exact pow_ne_zero _ hc hzero

end D7.Low
end

-- Original module D7.Sextic
/-!
# The monic square of degree six

The last two coefficient obstructions are coprime. An explicit
integer Bezout calculation gives an independent certificate over Q.
-/

noncomputable section
open Polynomial
namespace D7.Low

def six (a b c d e f : ℚ) : Poly :=
  C a + X * (C b + X * (C c + X * (C d + X * (C e + X * (C f + X)))))

def D₆ (t : ℚ) := six (1+6*t) (6+15*t) (15+20*t) (20+15*t) (15+6*t) (6+t)

lemma normalization₆ (t : ℚ) :
    X * D₆ t = lin 1^6 * lin t - C t ∧ X * N₄ t = lin 1^2 * lin t - C t := by
  refine ⟨?_,(normalization₄ t).2⟩
  simp [D₆, six, lin, map_ofNat]
  ring

lemma horner_inj {a b : ℚ} {f g : Poly} (h : C a + X*f = C b + X*g) :
    a=b ∧ f=g := by
  have hab : a=b := by simpa using congrArg (fun k : Poly => k.coeff 0) h
  rw [hab] at h
  exact ⟨hab,mul_left_cancel₀ X_ne_zero (add_left_cancel h)⟩

def firstPoly (t : ℚ) := t^5-52*t^4+256*t^3-544*t^2+704*t-512
def secondPoly (t : ℚ) := -3*t^4+16*t^3-36*t^2+48*t-32

theorem bezout (t : ℚ) :
    (-9*t^3-45*t^2+64*t-324)*firstPoly t +
    (-3*t^4+125*t^3+736*t^2-1048*t+4736)*secondPoly t = 14336 := by
  unfold firstPoly secondPoly
  ring

def cRoot (t : ℚ) := (t+6)/2
def bRoot (t : ℚ) := (-t^2/4+3*t+6)/2
def aRoot (t : ℚ) := 1+3*t/2-3*t^2/8+t^3/16

lemma square_high {t a b c : ℚ}
    (h3 : 2*a+2*b*c = 20+15*t) (h4 : 2*b+c^2 = 15+6*t) (h5 : 2*c = 6+t) :
    a = aRoot t ∧ b = bRoot t ∧ c = cRoot t := by
  have ec : c=cRoot t := by unfold cRoot; linarith
  rw [ec] at h4 h3
  have eb : b=bRoot t := by
    unfold cRoot at h4
    unfold bRoot
    linarith
  rw [eb] at h3
  unfold cRoot bRoot at h3
  refine ⟨?_,eb,ec⟩
  unfold aRoot
  linarith

lemma obstructions (t : ℚ) :
    let a := aRoot t
    let b := bRoot t
    let c := cRoot t
    let k := b^2+2*a*c-(15+20*t)
    256*(a^2-(1+6*t+k*(1+2*t))) = t*firstPoly t ∧
    32*(2*a*b-(6+15*t+k*(2+t))) = t*secondPoly t := by
  dsimp only [aRoot,bRoot,cRoot,firstPoly,secondPoly]
  constructor <;> ring

theorem exclude_sextic (t a b c k : ℚ) (ht : t ≠ 0)
    (hp : cubic a b c ^ 2 = D₆ t + C k * N₄ t) : False := by
  have hs : cubic a b c ^ 2 =
      six (a^2) (2*a*b) (b^2+2*a*c) (2*a+2*b*c) (2*b+c^2) (2*c) := by
    simp [cubic,six,map_ofNat]
    ring
  have hd : D₆ t + C k * N₄ t =
      six (1+6*t+k*(1+2*t)) (6+15*t+k*(2+t)) (15+20*t+k)
        (20+15*t) (15+6*t) (6+t) := by
    simp [D₆,six,N₄,quad,map_ofNat]
    ring
  rw [hs,hd] at hp
  unfold six at hp
  obtain ⟨h0,e⟩ := horner_inj hp
  obtain ⟨h1,e⟩ := horner_inj e
  obtain ⟨h2,e⟩ := horner_inj e
  obtain ⟨h3,e⟩ := horner_inj e
  obtain ⟨h4,e⟩ := horner_inj e
  have h5 := Polynomial.C_injective (add_right_cancel e)
  obtain ⟨rfl,rfl,rfl⟩ := square_high h3 h4 h5
  have hk : bRoot t^2+2*aRoot t*cRoot t-(15+20*t) = k := by linarith
  have h := obstructions t
  dsimp only at h
  rw [hk,h0,h1,sub_self,sub_self,mul_zero,mul_zero] at h
  have f := (mul_eq_zero.mp h.1.symm).resolve_left ht
  have g := (mul_eq_zero.mp h.2.symm).resolve_left ht
  have cert := bezout t
  rw [f,g] at cert
  norm_num at cert

/-- All three other sizes are allowed to be arbitrary rationals. -/
theorem exclude_three_sixes (t x y z k : ℚ) (ht : 0<t)
    (hp : (lin x * lin y * lin z)^2 = D₆ t + C k * N₄ t) : False := by
  have eq : lin x * lin y * lin z = cubic (x*y*z) (x*y+y*z+x*z) (x+y+z) := by
    simp [cubic,lin]
    ring
  rw [eq] at hp
  exact exclude_sextic _ _ _ _ _ ht.ne' hp

end D7.Low
end

-- Original module D7.RowRecNormalize
/-!
# The smaller profile and its normalized denominator

The distinguished size p is factored out of every coordinate. The spare
t may equal p; in that event the formula also covers a uniform profile.
-/

noncomputable section
open Polynomial
open scoped Classical
namespace D7.RowRec

variable {A B W V : Side} {h p m t : ℕ}

lemma Narrow.spare (e : Narrow A B W V h p) (len : A.card=m+1)
    (many : m≤(profile A).count p) :
    ∃ t : ℕ, 0<t ∧ base (profile A)=lin p^m*lin t := by
  have card : (profile A).card=m+1 := (profile_card A).trans len
  have le := Multiset.count_le_card p (profile A)
  have hc : (profile A).count p+(others (profile A) p).card=(profile A).card := by
    have h' := outside_card (profile A) {p}
    simpa [RowRec.outside,others] using h'
  rcases eq_or_lt_of_le many with eq|lt
  · obtain ⟨q,hq⟩ := Multiset.card_eq_one.mp
      (show (others (profile A) p).card=1 by omega)
    have hm : q∈others (profile A) p := by rw [hq]; simp
    refine ⟨q,e.data.positiveA _ (Multiset.mem_filter.mp hm).1,?_⟩
    rw [base_split _ p,hq,eq]
    simp [base,product,lin]
  · refine ⟨p,e.distinguished_pos,?_⟩
    rw [uniform_base (p:=p) (by omega),card,pow_succ]

lemma trim_nonzero {P : Poly} (hp : 0<P.natDegree) : P.divX≠0 := by
  intro hz
  have he := divX_mul_X_add P
  rw [hz,zero_mul,zero_add] at he
  rw [←he,natDegree_C] at hp
  exact lt_irrefl _ hp

theorem Narrow.forced (e : Narrow A B W V h p)
    (degree : (unusedPolynomial B V h).natDegree=A.card-1) :
    Forced (base (profile A)).divX (kernel (profile A) h p).divX
      (base (profile B)) (unusedPolynomial B V h) := by
  have pos := (e.data.sizes e.order).posL
  have low := e.order.lower
  have high := e.order.upper
  apply e.flow.full (trim_monic pos)
  · apply trim_nonzero
    rw [kernel_degree e.cost,profile_card]
    omega
  · apply natDegree_divX_le.trans_lt
    rw [kernel_degree e.cost,trim_degree pos,profile_card]
    omega
  · rw [degree,trim_degree pos,profile_card]

lemma smaller_kernel (e : Narrow A B W V h p)
    (eq : base (profile A)=lin p^m*lin t) (le : h≤m) :
    kernel (profile A) h p=lin p^(m-h)*lin t := by
  apply kernel_top e.cost
  rw [eq,←mul_assoc,←pow_add,Nat.add_sub_of_le le]

lemma scale_left (hp : 0<p) (t m : ℕ) :
    scale (p:ℚ) (m+1) (lin p^m*lin t) =
      Low.lin 1^m*Low.lin ((t:ℚ)/p) := by
  have ne : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [scale_mul,scale_lin_pow _ ne,scale_lin _ ne,div_self ne]

lemma Narrow.normalized (e : Narrow A B W V h p)
    (deg : (unusedPolynomial B V h).natDegree=A.card-1)
    (eq : base (profile A)=lin p^m*lin t) (le : h≤m) (n : ℕ) :
    Forced (Low.lin 1^m*Low.lin ((t:ℚ)/p)).divX
      (Low.lin 1^(m-h)*Low.lin ((t:ℚ)/p)).divX
      (scale (p:ℚ) n (base (profile B))) (scale (p:ℚ) m (unusedPolynomial B V h)) := by
  have ne : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr e.distinguished_pos.ne'
  have f := (e.forced deg).normalized _ ne m (m-h) n
  rwa [scale_div _ ne,scale_div _ ne,smaller_kernel e eq le,eq,
    scale_left e.distinguished_pos,scale_left e.distinguished_pos] at f

lemma div_from_norm {D P : Poly} {a : ℚ} (h : X*D=P-C a) : P.divX=D := by
  have he := congrArg (eval 0) h
  rw [eval_mul,eval_X,zero_mul,eval_sub,eval_C] at he
  apply mul_right_cancel₀ (show (X:Poly)≠0 from X_ne_zero)
  rw [undiv,mul_comm D,h,sub_eq_zero.mp he.symm]

lemma div_lin (t : ℚ) : (Low.lin t).divX=1 :=
  div_from_norm (a:=t) (by simp [Low.lin])

lemma div_two (t : ℚ) :
    (Low.lin 1^2*Low.lin t).divX=Low.quad (1+2*t) (2+t) := by
  apply div_from_norm (a:=t)
  simp [Low.lin,Low.quad,map_ofNat]
  ring

lemma div_three (t : ℚ) : (Low.lin 1^3*Low.lin t).divX=Low.D₃ t :=
  div_from_norm (Low.normalization₃ t).1

lemma div_four (t : ℚ) : (Low.lin 1^4*Low.lin t).divX=Low.D₄ t :=
  div_from_norm (Low.normalization₄ t).1

lemma div_six (t : ℚ) : (Low.lin 1^6*Low.lin t).divX=Low.D₆ t :=
  div_from_norm (Low.normalization₆ t).1

lemma num_three (t : ℚ) : (Low.lin 1*Low.lin t).divX=Low.N₃ t :=
  div_from_norm (Low.normalization₃ t).2

lemma num_four (t : ℚ) : (Low.lin 1^2*Low.lin t).divX=Low.N₄ t :=
  div_from_norm (Low.normalization₄ t).2

end D7.RowRec
end

-- Original module D7.RowRecFourth
/-!
# No fourth-order change

Uniform profiles have already been excluded by the two radii. The
length-five case is a direct common-factor obstruction. In the only
remaining case the residual factor is a square of three linear forms.
-/

noncomputable section
open Polynomial
open scoped Classical
namespace D7.RowRec

lemma scale_three_squares {p : ℕ} (hp : 0<p) (x y z : ℕ) :
    scale (p:ℚ) 6 (lin x^2*(lin y^2*lin z^2)) =
      (Low.lin ((x:ℚ)/p)*Low.lin ((y:ℚ)/p)*Low.lin ((z:ℚ)/p))^2 := by
  have ne : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [←mul_assoc,←mul_pow,←mul_pow,show 6=2*((1+1)+1) by rfl,scale_pow,scale_mul,
    scale_mul,scale_lin _ ne,scale_lin _ ne,scale_lin _ ne]

variable {A B W V : Side} {p : ℕ}

theorem Narrow.fourth_last (e : Narrow A B W V 4 p)
    (m : A.card=7) (a : (profile A).count p=6) (b : (profile B).count p=0)
    (g : mark (movingSide B V 4) p=0) (w : unused B V 4 p=0) (xs : copies B V 4 p=[6,6,6]) :
    False := by
  obtain ⟨t,ht,left⟩ := e.spare (m:=6) m a.ge
  have deg := e.unused_degree
  have total := copies_total B V 4 p
  rw [xs,g] at deg
  rw [xs,b,w] at total
  norm_num at deg total
  obtain ⟨x,y,z,hxy,hxz,hyz,hs,hx,hy,hz⟩ := copies_three (List.Perm.of_eq xs)
  have hu := (extra_factors e g).2
  rw [(larger_empty g (by omega)).1,mul_one,hs,
    Finset.prod_insert (by simp [hxy,hxz] : x ∉ ({y,z}:Finset ℕ)),Finset.prod_pair hyz,
    hx,hy,hz] at hu
  have forced := e.normalized (by omega) left (by decide) 18
  obtain ⟨c,_,eq⟩ := forced.2
  change scale (p:ℚ) 6 (unusedPolynomial B V 4) =
    (Low.lin 1^6*Low.lin ((t:ℚ)/p)).divX+C c*(Low.lin 1^2*Low.lin ((t:ℚ)/p)).divX at eq
  rw [hu,show 6-4=2 by rfl,scale_three_squares e.distinguished_pos,div_six,num_four] at eq
  exact Low.exclude_three_sixes _ _ _ _ _
    (div_pos (Nat.cast_pos.mpr ht) (Nat.cast_pos.mpr e.distinguished_pos)) eq

theorem Narrow.not_four (e : Narrow A B W V 4 p) : False := by
  rcases Profiles.fourth e.feasible (e.higher (Or.inr rfl)) with
    ⟨unif,_⟩|⟨m,_,hb,_,hs⟩|⟨m,a,b,g,_,w,xs⟩
  · exact e.not_uniform (Or.inr rfl) unif
  · have total := copies_total B V 4 p
    exact e.data.common_high e.order e.onLeft (by rw [group_card]; exact hb)
      (by omega) (by omega)
  · exact e.fourth_last m a b g w xs

theorem DifferentData.second_only (e : DifferentData A B W V) (data : Weak (A+B) (W+V)) :
    (G labels A=G labels W ∧ G labels B=G labels V) ∨ ∃ q, Narrow A B W V 2 q := by
  rcases e.cases with equal|⟨h,o⟩
  · exact Or.inl equal
  obtain ⟨q,en⟩ := e.narrow o data
  rcases en.range with rfl|rfl|rfl
  · exact Or.inr ⟨q,en⟩
  · exact False.elim en.not_three
  · exact False.elim en.not_four

end D7.RowRec
end

-- Original module D7.RowRecQuad
/-!
# Length three at order two

The cancelled p² against p² group is kept as a separate case. The other
two possibilities have one moving size on B and at most one spare factor.
-/

noncomputable section
open Polynomial
open scoped Classical
namespace D7.RowRec

lemma eval_lin (x : ℚ) : eval 0 (Low.lin x)=x := by simp [Low.lin]

lemma div_uniform_three : (Low.lin 1^3).divX=Low.quad 3 3 := by
  have he := div_two 1
  rw [←pow_succ] at he
  norm_num at he
  exact he

variable {A B W V : Side} {p x t : ℕ}

lemma Narrow.equal_cube (e : Narrow A B W V 2 p) (m : A.card=3)
    (a : (profile A).count p=3) (pos : x≠p) (q : base (profile B)=lin x^3) : False := by
  have hL : (profile A).count p=(profile A).card := by rw [profile_card,a,m]
  have hp : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr e.distinguished_pos.ne'
  have h := e.flow
  rw [uniform_kernel hL (by omega),uniform_base hL,profile_card,m,show 3-2=1 by rfl,
    pow_one,show (lin p).divX=1 from div_lin (p:ℚ)] at h
  have hd := scale_dvd h.unit (p:ℚ) hp 2 3
  rw [scale_div _ hp,show 2+1=3 by rfl,scale_lin_pow _ hp,div_self hp,
    div_uniform_three,q,scale_lin_pow _ hp,eval_pow,eval_lin] at hd
  have eq := Low.equal_triples _ hd
  exact pos (Nat.cast_injective ((div_eq_one_iff_eq hp).mp eq))

lemma Narrow.spare_cube (e : Narrow A B W V 2 p) (m : A.card=3)
    (a : (profile A).count p=3)
    (q : base (profile B)=lin x^3*lin t) (u : unusedPolynomial B V 2=lin x*lin t) : False := by
  have hp := e.distinguished_pos
  have pn : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr hp.ne'
  have left := uniform_base (show (profile A).count p=(profile A).card by rw [profile_card,a,m])
  rw [profile_card,m,pow_succ] at left
  have deg : (unusedPolynomial B V 2).natDegree=A.card-1 := by
    rw [m,u,lin,lin,(monic_X_add_C _).natDegree_mul (monic_X_add_C _),
      natDegree_X_add_C,natDegree_X_add_C]
  have forced := e.normalized deg left (by decide) (3+1)
  rw [q,u,scale_mul,scale_lin_pow _ pn,scale_lin _ pn,div_self pn,
    show 2=1+1 by rfl,scale_mul,scale_lin _ pn,scale_lin _ pn] at forced
  obtain ⟨hq,c,hc,hu⟩ := forced
  rw [show 1+1=2 by rfl,←pow_succ,div_uniform_three,show 2-2=0 by rfl,pow_zero,
    one_mul,div_lin,mul_one] at hu
  rw [show 1+1=2 by rfl,←pow_succ,div_uniform_three,eval_mul,eval_pow,
    eval_lin,eval_lin] at hq
  exact Low.triple_and_spare _ _ _ hc hu hq

lemma Narrow.cancelled (e : Narrow A B W V 2 p) (m : A.card=3)
    (a : 2≤(profile A).count p) (b : (profile B).count p=2)
    (g : mark (movingSide B V 2) p=1) (w : unused B V 2 p=0) (xs : copies B V 2 p=[3,3]) :
    False := by
  have hp := e.distinguished_pos
  have pn : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr hp.ne'
  obtain ⟨t,ht,left⟩ := e.spare (m:=2) m a
  obtain ⟨x,y,hxy,hs,hx,hy⟩ := copies_two (List.Perm.of_eq xs)
  have he := empty_base ((extra_card B V 2 p).trans w)
  have hu := e.residual_formula
  rw [g,b,hs,Finset.prod_pair hxy,hx,hy,he] at hu
  norm_num at hu
  have hq := larger_base B V 2 p
  rw [b,hs,Finset.prod_pair hxy,hx,hy,he,mul_one] at hq
  have eq : base (profile B)=unusedPolynomial B V 2^3*lin p^2 := by
    rw [hq,hu,mul_pow,mul_comm]
  have deg := e.unused_degree
  have total := copies_total B V 2 p
  rw [g,xs] at deg
  rw [b,w,xs] at total
  norm_num at deg total
  obtain ⟨hq',c,hc,hu'⟩ := e.normalized (by omega) left le_rfl (3*2+2)
  rw [div_two,show 2-2=0 by rfl,pow_zero,one_mul,div_lin,mul_one] at hu'
  rw [div_two,eq,scale_mul,scale_pow,scale_lin_pow _ pn,div_self pn] at hq'
  exact Low.cancelled_pair _ _ _ (div_pos (Nat.cast_pos.mpr ht) (Nat.cast_pos.mpr hp)) hc _ hu' hq'

end D7.RowRec
end

-- Original module D7.RowRecThreeCase
/-!
# Exhausting the three-row list at order two
-/

noncomputable section
open Polynomial
open scoped Classical
namespace D7.RowRec

variable {A B W V : Side} {p : ℕ}

theorem Narrow.second_three (e : Narrow A B W V 2 p) (m : A.card=3) : False := by
  have data := e.feasible
  rw [m] at data
  rcases Profiles.second_three data with ⟨a,g,_,cases⟩|⟨a,_,b,g,_,w,xs⟩
  · obtain ⟨hq,hu⟩ := extra_factors e g
    rcases cases with ⟨xs,spare⟩|⟨xs,spare⟩
    · obtain ⟨x,hx,cx⟩ := copies_one xs
      have ne := (e.remaining_pos (q:=x) (by rw [hx]; simp)).2
      rw [hx,Finset.prod_singleton,cx] at hq hu
      rcases eq_or_lt_of_le spare with one|zero
      · obtain ⟨t,_,ht⟩ := e.extra_one one
        rw [ht] at hq hu
        rw [show 3-2=1 by rfl,pow_one] at hu
        exact e.spare_cube m a hq hu
      · rw [(larger_empty g (by omega)).1,mul_one] at hq
        exact e.equal_cube m a ne hq
    · obtain ⟨x,hx,cx⟩ := copies_one xs
      rw [hx,Finset.prod_singleton,cx,(larger_empty g spare).1,mul_one] at hq hu
      rw [show 4-2=2 by rfl,pow_two] at hu
      rw [show 4=3+1 by rfl,pow_succ] at hq
      exact e.spare_cube m a hq hu
  · exact e.cancelled m a b g w xs

end D7.RowRec
end

-- Original module D7.RowRecUniformFour
/-!
# Cancelling the common factor for a uniform length-four side
-/

noncomputable section
open Polynomial
open scoped Classical
namespace D7.RowRec

def shortD (p : ℕ) := lin p^2 + C ((p:ℚ)^2)

lemma shortD_monic (p : ℕ) : (shortD p).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 2
  · rw [shortD,natDegree_add_C,natDegree_pow,lin,natDegree_X_add_C,mul_one]
  · have he := ((monic_X_add_C (p:ℚ)).pow 2).coeff_natDegree
    rw [natDegree_pow,natDegree_X_add_C,mul_one] at he
    rw [shortD,coeff_add,coeff_C,ite_eq_right (by decide : 2≠0),add_zero]
    exact he

lemma shortD_degree (p : ℕ) : (shortD p).natDegree=2 := by
  rw [shortD,natDegree_add_C,natDegree_pow,lin,natDegree_X_add_C,mul_one]

lemma uniform_reduction (p : ℕ) :
    (lin p^4).divX=(lin p^2).divX*shortD p := by
  apply mul_right_cancel₀ (show (X:Poly)≠0 from X_ne_zero)
  rw [undiv,mul_right_comm,undiv,shortD]
  simp only [eval_pow,lin,eval_add,eval_C,eval_X,zero_add,map_pow]
  ring

lemma scale_shortD {p : ℕ} (hp : (p:ℚ)≠0) : scale p 2 (shortD p)=Low.quad 2 2 := by
  rw [shortD,scale_unit _ hp,scale_lin_pow _ hp,div_self hp]
  simp [Low.lin,Low.quad,map_ofNat]
  ring

lemma uniform_square {Q U : Poly} {p : ℕ} (hp : (p:ℚ)≠0)
    (hq : Q=U^3) (e : Forced (shortD p) 1 Q U) : False := by
  obtain ⟨hd,c,_,he⟩ := e.normalized _ hp 2 0 (3*2)
  rw [scale_shortD hp,hq,scale_pow,eval_pow] at hd
  rw [scale_shortD hp,show scale (p:ℚ) 0 1=1 by simp [scale],mul_one] at he
  have hz := congrArg (eval 0) he
  simp only [Low.quad,eval_add,eval_mul,eval_X,zero_mul,eval_C,add_zero] at hz
  rw [hz] at hd
  exact Low.four_uniform _ _ he hd

variable {A B W V : Side} {p : ℕ}

theorem Narrow.uniform_four (e : Narrow A B W V 2 p) (m : A.card=4)
    (a : (profile A).count p=4) (g : mark (movingSide B V 2) p=0)
    (xs : copies B V 2 p=[3,3]) : False := by
  have len : (profile A).count p=(profile A).card := by rw [profile_card,a,m]
  have h := e.flow
  rw [uniform_kernel len (by omega),uniform_base len,profile_card,m,
    show 4-2=2 by rfl,uniform_reduction] at h
  have hn : (lin p^2).divX≠0 := trim_nonzero (by
    rw [natDegree_pow,lin,natDegree_X_add_C]; decide)
  have red : Flow (shortD p) 1 (base (profile B)) (unusedPolynomial B V 2) := by
    apply Flow.cancel (R:=(lin p^2).divX) _ hn
    rwa [mul_one]
  have low : (1:Poly).natDegree<(shortD p).natDegree := by rw [shortD_degree]; simp
  have limit := red.short (shortD_monic p) one_ne_zero low
  rw [shortD_degree] at limit
  have du := e.unused_degree
  have total := copies_total B V 2 p
  rw [g,xs] at du
  rw [xs] at total
  norm_num at du total
  have forced := red.full (shortD_monic p) one_ne_zero low (by rw [shortD_degree]; omega)
  apply uniform_square (Nat.cast_ne_zero.mpr e.distinguished_pos.ne') _ forced
  obtain ⟨x,y,hxy,hs,hx,hy⟩ := copies_two (List.Perm.of_eq xs)
  obtain ⟨hq,hu⟩ := extra_factors e g
  rw [hs,Finset.prod_pair hxy,hx,hy,(larger_empty g (by omega)).1,mul_one] at hq hu
  rw [hq,hu,mul_pow,show 3-2=1 by rfl,pow_one,pow_one]

end D7.RowRec
end

-- Original module D7.RowRecLow
/-!
# The cubic and quartic denominators of the remaining second-order cases

The factor occurring four times is named w. Other moving positions are
read in the order supplied by the permutation of the actual copy list.
-/

noncomputable section
open Polynomial
open scoped Classical
namespace D7.RowRec

variable {A B W V : Side} {p : ℕ}

theorem Narrow.cubic (e : Narrow A B W V 2 p) (m : A.card=4)
    (a : 3≤(profile A).count p) (g : mark (movingSide B V 2) p=0)
    (zero : (profile B).count p+unused B V 2 p=0)
    (perm : (copies B V 2 p).Perm [4,3]) : False := by
  have hp := e.distinguished_pos
  have pn : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr hp.ne'
  obtain ⟨t,ht,left⟩ := e.spare (m:=3) m a
  obtain ⟨w,x,hwx,hs,hw,hx⟩ := copies_two perm
  have xp := (e.remaining_pos (q:=x) (by rw [hs]; simp)).1
  obtain ⟨hq,hu⟩ := extra_factors e g
  rw [hs,Finset.prod_pair hwx,hw,hx,(larger_empty g zero).1,mul_one] at hq hu
  rw [show 3-2=1 by rfl,pow_one,show 4-2=2 by rfl,mul_comm] at hu
  rw [mul_comm] at hq
  have du := e.unused_degree
  have total := copies_total B V 2 p
  rw [g,perm.length_eq] at du
  rw [perm.sum_eq] at total
  norm_num at du total
  obtain ⟨hd,c,hc,he⟩ := e.normalized (by omega) left (by decide) (3+4)
  rw [div_three,hq,scale_mul,scale_lin_pow _ pn,scale_lin_pow _ pn] at hd
  rw [hu,show 3=1+2 by rfl,scale_mul,scale_lin _ pn,scale_lin_pow _ pn,
    show 1+2=3 by rfl,div_three,show 3-2=1 by rfl,pow_one,num_three] at he
  exact Low.exclude_cubic _ _ _ _ _ (div_pos (Nat.cast_pos.mpr xp) (Nat.cast_pos.mpr hp))
    (div_pos (Nat.cast_pos.mpr ht) (Nat.cast_pos.mpr hp)) hc he hd

theorem Narrow.quartic (e : Narrow A B W V 2 p) (m : A.card=5)
    (a : 4≤(profile A).count p) (g : mark (movingSide B V 2) p=0)
    (zero : (profile B).count p+unused B V 2 p=0)
    (perm : (copies B V 2 p).Perm [4,3,3]) : False := by
  have hp := e.distinguished_pos
  have pn : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr hp.ne'
  obtain ⟨t,ht,left⟩ := e.spare (m:=4) m a
  obtain ⟨w,x,y,hwx,hwy,hxy,hs,hw,hx,hy⟩ := copies_three perm
  obtain ⟨hq,hu⟩ := extra_factors e g
  rw [hs,Finset.prod_insert (by simp [hwx,hwy] : w∉({x,y}:Finset ℕ)),Finset.prod_pair hxy,
    hw,hx,hy,(larger_empty g zero).1,mul_one] at hq hu
  have relation : base (profile B)*lin w^2=(unusedPolynomial B V 2)^3 := by
    rw [hq,hu,show 3-2=1 by rfl,show 4-2=2 by rfl]
    ring
  have du := e.unused_degree
  have total := copies_total B V 2 p
  rw [g,perm.length_eq] at du
  rw [perm.sum_eq] at total
  norm_num at du total
  obtain ⟨hd,c,hc,he⟩ := e.normalized (by omega) left (by decide) 10
  rw [div_four] at hd
  rw [div_four,show 4-2=2 by rfl,num_four] at he
  apply Low.exclude_quartic ((t:ℚ)/p) ((w:ℚ)/p) c _
    (div_pos (Nat.cast_pos.mpr ht) (Nat.cast_pos.mpr hp)) hc _ _ he hd
  have h' := congrArg (scale (p:ℚ) (10+2)) relation
  rw [scale_mul,scale_lin_pow _ pn,show 10+2=3*4 by rfl,scale_pow] at h'
  exact h'

theorem Narrow.not_two (e : Narrow A B W V 2 p) : False := by
  have low := e.order.upper
  have high := e.second rfl
  have f := e.feasible
  rcases (show A.card=3 ∨ A.card=4 ∨ A.card=5 by omega) with m|m|m
  · exact e.second_three m
  · rw [m] at f
    obtain ⟨_,g,options⟩ := Profiles.second_four f
    rcases options with ⟨a,xs,_⟩|⟨a,b,w,perm⟩
    · exact e.uniform_four m a g xs
    · exact e.cubic m (by omega) g (by omega) perm
  · rw [m] at f
    obtain ⟨_,g,a,b,w,perm⟩ := Profiles.second_five f
    exact e.quartic m (by omega) g (by omega) perm

theorem DifferentData.separate (e : DifferentData A B W V) (data : Weak (A+B) (W+V)) :
    G labels A=G labels W ∧ G labels B=G labels V := by
  rcases e.second_only data with h|⟨p,bad⟩
  · exact h
  · exact False.elim bad.not_two

end D7.RowRec
end
