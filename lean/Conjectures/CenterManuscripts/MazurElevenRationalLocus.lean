import Mathlib

/- A direct two-descent on y²+y=x³-x².
The norm of b+a(t²-1) is the homogenized discriminant at x=a/b.
The cubic algebra is norm Euclidean. A primitive adjugate and an
odd square norm force an element with even middle coordinate to
be a square. At an even denominator we first divide by t²-1.
The resulting square gives a rational half via elementary symmetric
functions. The duplication quartics then give height descent. -/

/- The integral cubic algebra used for the two-descent on the conductor
eleven curve has basis 1, t, t² with t³ = t² + t + 1. -/
namespace ElevenDescent

structure A where
  a : ℤ
  b : ℤ
  c : ℤ

namespace A

theorem ext {s t : A} (a : s.a = t.a) (b : s.b = t.b) (c : s.c = t.c) : s = t := by
  cases s; cases t; simp_all

instance : Zero A := ⟨⟨0,0,0⟩⟩
instance : One A := ⟨⟨1,0,0⟩⟩
instance : Add A := ⟨fun s t => ⟨s.a+t.a,s.b+t.b,s.c+t.c⟩⟩
instance : Neg A := ⟨fun s => ⟨-s.a,-s.b,-s.c⟩⟩
instance : Mul A := ⟨fun x y =>
  ⟨x.a*y.a + x.c*y.b + (x.b+x.c)*y.c,
   x.b*y.a + (x.a+x.c)*y.b + (x.b+2*x.c)*y.c,
   x.c*y.a + (x.b+x.c)*y.b + (x.a+x.b+2*x.c)*y.c⟩⟩

lemma add_def (x y : A) : x+y = ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩ := rfl
lemma neg_def (x : A) : -x = ⟨-x.a,-x.b,-x.c⟩ := rfl
lemma mul_def (x y : A) : x*y =
  ⟨x.a*y.a + x.c*y.b + (x.b+x.c)*y.c,
   x.b*y.a + (x.a+x.c)*y.b + (x.b+2*x.c)*y.c,
   x.c*y.a + (x.b+x.c)*y.b + (x.a+x.b+2*x.c)*y.c⟩ := rfl
lemma zero_def : (0:A) = ⟨0,0,0⟩ := rfl
lemma one_def : (1:A) = ⟨1,0,0⟩ := rfl

instance : CommRing A :=
  { add_assoc := by intros; apply ext <;> simp only [add_def] <;> ring, add_comm := by intros; apply ext <;> simp only [add_def] <;> ring, add_zero := by intros; apply ext <;> simp [add_def,zero_def],
    zero_add := by intros; apply ext <;> simp [add_def,zero_def],
    neg_add_cancel := by intros; apply ext <;> simp [add_def,neg_def,zero_def],
    nsmul := nsmulRec,
    zsmul := zsmulRec,
    natCast := fun n => ⟨n,0,0⟩,
    natCast_succ := by intros; apply ext <;> simp [add_def,one_def],
    intCast := fun z => ⟨z,0,0⟩,
    mul_assoc := by intros; apply ext <;> simp only [mul_def] <;> ring,
    mul_comm := by intros; apply ext <;> simp only [mul_def] <;> ring,
    one_mul := by intros; apply ext <;> simp [mul_def,one_def],
    mul_one := by intros; apply ext <;> simp [mul_def,one_def],
    zero_mul := by intros; apply ext <;> simp [mul_def,zero_def],
    mul_zero := by intros; apply ext <;> simp [mul_def,zero_def],
    left_distrib := by intros; apply ext <;> simp only [add_def,mul_def] <;> ring,
    right_distrib := by intros; apply ext <;> simp only [add_def,mul_def] <;> ring }

lemma int_def (n : ℤ) : (n:A) = ⟨n,0,0⟩ := rfl
lemma scale (n : ℤ) (x : A) : (n:A)*x = ⟨n*x.a,n*x.b,n*x.c⟩ := by
  simp [int_def,mul_def]

def N (x : A) : ℤ :=
  x.a^3+x.a^2*x.b+3*x.a^2*x.c-x.a*x.b^2-4*x.a*x.b*x.c-x.a*x.c^2+
  x.b^3+x.b^2*x.c-x.b*x.c^2+x.c^3

def adj (x : A) : A :=
  ⟨x.a^2+x.a*x.b+3*x.a*x.c-x.b^2-2*x.b*x.c,
    -x.a*x.b-x.b^2-x.b*x.c+2*x.c^2,-x.a*x.c+x.b^2+x.b*x.c-x.c^2⟩

lemma N_one : N 1 = 1 := by decide
lemma N_zero : N 0 = 0 := by decide
lemma N_int (n : ℤ) : N n = n^3 := by simp [N,int_def]
lemma N_neg (x : A) : N (-x) = -N x := by simp only [neg_def,N]; ring
lemma mul_adj (x : A) : x*x.adj = (x.N:A) := by
  apply ext <;> simp only [adj,mul_def,int_def,N] <;> ring
lemma N_adj (x : A) : N x.adj = x.N^2 := by
  simp only [adj,N]; ring
set_option maxHeartbeats 1200000 in
lemma N_mul (x y : A) : N (x*y) = x.N*y.N := by
  simp only [mul_def,N]; ring
set_option maxHeartbeats 900000 in
lemma adj_mul (x y : A) : adj (x*y) = x.adj*y.adj := by
  apply ext <;> simp only [mul_def,adj] <;> ring

/-- Reduction modulo three is a field: a vanishing determinant forces
all three coefficients to vanish. -/
lemma mod_three : ∀ a b c : ZMod 3,
    a^3+a^2*b+3*a^2*c-a*b^2-4*a*b*c-a*c^2+b^3+b^2*c-b*c^2+c^3 = 0 →
    a=0 ∧ b=0 ∧ c=0 := by decide

lemma zero_of_N : ∀ x : A, N x = 0 → x = 0 := by
  suffices ∀ m : ℕ, ∀ x : A, x.a.natAbs+x.b.natAbs+x.c.natAbs = m → N x = 0 → x = 0 from
    fun x => this _ x rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rintro ⟨a,b,c⟩ hm hn
    dsimp at hm
    have h := congrArg (fun t : ℤ => (t:ZMod 3)) hn
    dsimp only [N] at h
    push_cast at h
    obtain ⟨ha,hb,hc⟩ := mod_three _ _ _ h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at ha hb hc
    norm_num at ha hb hc
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨v,rfl⟩ := hb
    obtain ⟨w,rfl⟩ := hc
    by_cases hm0 : m = 0
    · apply ext <;> simp only [zero_def] <;> omega
    have hw : N ⟨u,v,w⟩ = 0 := by
      apply (mul_eq_zero.mp (show 27 * N ⟨u,v,w⟩ = 0 from ?_)).resolve_left (by decide)
      simp only [N] at hn ⊢
      linear_combination hn
    have he := ih (u.natAbs+v.natAbs+w.natAbs) (by omega) ⟨u,v,w⟩ rfl hw
    simp only [zero_def,A.mk.injEq] at he ⊢
    omega

lemma N_ne {x : A} (hx : x ≠ 0) : x.N ≠ 0 := fun h => hx (zero_of_N _ h)

instance : NoZeroDivisors A where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro x y h
    have hN := congrArg N h
    rw [N_mul,N_zero] at hN
    exact (mul_eq_zero.mp hN).imp (zero_of_N _) (zero_of_N _)

end A
end ElevenDescent

namespace ElevenDescent.A

/- A certificate for the norm bound in the basis 1, t, t-t². -/
set_option maxHeartbeats 1200000 in
lemma box (R x y z : ℤ) (hR : 0 < R) (hx : |x| ≤ R) (hy : |y| ≤ R) (hz : |z| ≤ R) :
    3*N ⟨x,y+z,-z⟩ ≤ 22*R^3 := by
  rw [abs_le] at hx hy hz
  have hx1 : 0 ≤ R+x := by omega
  have hx2 : 0 ≤ R-x := by omega
  have hy1 : 0 ≤ R+y := by omega
  have hy2 : 0 ≤ R-y := by omega
  have hz1 : 0 ≤ R+z := by omega
  have hz2 : 0 ≤ R-z := by omega
  have he :
    60016*R^3 - 8184*N ⟨x,y+z,-z⟩ =
      1963*(R+y)*(R-x-y+z)^2 +
      2276*(R+z)*(R+x-y-z)^2 +
      15828*(R-x)*(R+x)^2 +
      56*(R+z)*(R+x)^2 +
      9748*(R+x)*(R-x)^2 +
      840*(R-y)*(x+y+z)^2 +
      200*(R-z)*(R+y+z)^2 +
      2344*(R+x)*(x-y+z)^2 +
      377*(R+y)*(R+x+y+z)^2 +
      184*(R+y)*(R-y+z)^2 +
      1101*(R-x)*(R-x-y-z)^2 +
      661*(R-x)*(R-x+y+z)^2 +
      388*(R+y)*(R-x+y-z)^2 +
      4032*(R-y)*(R-x+y)^2 +
      1225*(R-x)*(R+x-y-z)^2 +
      9436*(R+z)*(R-z)^2 +
      4856*(R+z)*(R+x-z)^2 +
      1461*(R-x)*(R-x-y+z)^2 +
      6224*(R-y)*(R+y+z)^2 := by
    simp only [N]
    ring
  have hn : 0 ≤ 60016*R^3 - 8184*N ⟨x,y+z,-z⟩ := by
    rw [he]
    positivity
  linarith only [hn]

lemma norm_box (R x y z : ℤ) (hR : 0 < R) (hx : |2*x| ≤ R) (hy : |2*y| ≤ R)
    (hz : |2*z| ≤ R) : |N ⟨x,y+z,-z⟩| < R^3 := by
  have e1 := box R (2*x) (2*y) (2*z) hR hx hy hz
  have e2 := box R (-(2*x)) (-(2*y)) (-(2*z)) hR
    (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg])
  have h3 : 0 < R^3 := by positivity
  simp only [N] at e1 e2 ⊢
  rw [abs_lt]
  constructor <;> linarith only [e1,e2,h3]

lemma nearest (r x : ℤ) (hr : 0 < r) : ∃ u : ℤ, |2*(x-r*u)| ≤ r := by
  refine ⟨x.bdiv r.toNat,?_⟩
  have h : 0 < r.toNat := by omega
  have b1 := Int.le_bmod (x:=x) h
  have b2 := Int.bmod_le (x:=x) h
  rw [Int.bmod_eq_self_sub_mul_bdiv,Int.toNat_of_nonneg hr.le] at b1 b2
  rw [abs_le]
  omega

lemma approx_pos (v : A) (r : ℤ) (hr : 0 < r) :
    ∃ w : A, |N (v-(r:A)*w)| < r^3 := by
  obtain ⟨a,ha⟩ := nearest r v.a hr
  obtain ⟨b,hb⟩ := nearest r (v.b+v.c) hr
  obtain ⟨c,hc⟩ := nearest r (-v.c) hr
  refine ⟨⟨a,b+c,-c⟩,?_⟩
  have H := norm_box r _ _ _ hr ha hb hc
  convert H using 3
  apply ext <;> simp only [sub_eq_add_neg,scale,add_def,neg_def] <;> ring

lemma approx (v : A) (r : ℤ) (hr : r ≠ 0) :
    ∃ w : A, |N (v-(r:A)*w)| < |r|^3 := by
  rcases lt_or_gt_of_ne hr with hn|hp
  · obtain ⟨w,hw⟩ := approx_pos v (-r) (by omega)
    refine ⟨-w,?_⟩
    simpa only [Int.cast_neg,neg_mul,mul_neg,abs_of_neg hn] using hw
  simpa only [abs_of_pos hp] using approx_pos v r hp

lemma euclid (v d : A) (hd : d ≠ 0) : ∃ q : A, (N (v-q*d)).natAbs < d.N.natAbs := by
  obtain ⟨q,hq⟩ := approx (v*d.adj) _ (N_ne hd)
  have he : v*d.adj-(d.N:A)*q = (v-q*d)*d.adj := by rw [← mul_adj]; ring
  rw [he,N_mul,N_adj,abs_mul,abs_pow] at hq
  have hp : 0 < |d.N|^2 := pow_pos (abs_pos.mpr (N_ne hd)) _
  refine ⟨q,?_⟩
  have hlt : |N (v-q*d)| < |d.N| :=
    lt_of_mul_lt_mul_right (by simpa only [show |d.N|^3 = |d.N| * |d.N|^2 by ring] using hq) hp.le
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at hlt
  exact_mod_cast hlt

/-- A common divisor in the linear span. -/
lemma bezout (v w : A) (hv : v ≠ 0) :
    ∃ d x y p q : A, d ≠ 0 ∧ v = d*x ∧ w = d*y ∧ d = p*v + q*w := by
  classical
  let S (d : A) := ∃ p q, d=p*v+q*w
  have H : ∃ n : ℕ, ∃ d : A, S d ∧ d ≠ 0 ∧ d.N.natAbs = n :=
    ⟨_,v,⟨1,0,by simp⟩,hv,rfl⟩
  obtain ⟨d,⟨p,q,he⟩,hd,hm⟩ := Nat.find_spec H
  have dvd (z : A) (hz : S z) : ∃ x, z=d*x := by
    obtain ⟨a,b,hz⟩ := hz
    obtain ⟨r,hr⟩ := euclid z d hd
    refine ⟨r,?_⟩
    by_contra h
    have hne : z-r*d ≠ 0 := sub_ne_zero.mpr (by simpa only [mul_comm] using h)
    have hS : S (z-r*d) := ⟨a-r*p,b-r*q,by rw [hz,he];ring⟩
    have hmin := Nat.find_min' H (m:= (N (z-r*d)).natAbs) ⟨_,hS,hne,rfl⟩
    omega
  obtain ⟨x,hx⟩ := dvd v ⟨1,0,by simp⟩
  obtain ⟨y,hy⟩ := dvd w ⟨0,1,by simp⟩
  exact ⟨d,x,y,p,q,hd,hx,hy,he⟩

end ElevenDescent.A

namespace ElevenDescent.A

/-- No integer denominator can be cleared in the adjugate. -/
def Primitive (v : A) : Prop :=
  ∀ m n : ℤ, ∀ z : A, (n:A)*v.adj = (m:A)*z → m ∣ n

lemma primitive_of_mul {v w : A} (h : Primitive (v*w)) : Primitive v := by
  intro m n z he
  apply h m n (z*w.adj)
  rw [adj_mul,← mul_assoc,he,mul_assoc]

lemma odd_case (a b : ℤ) (hc : IsCoprime a b) (hb : IsCoprime 2 b) :
    Primitive ⟨b-a,0,a⟩ := by
  intro m n z he
  rw [scale,scale] at he
  simp only [adj,A.mk.injEq] at he
  obtain ⟨e1,e2,e3⟩ := he
  have h : IsCoprime (2*a^2) (b^2) := hb.pow_right.mul_left hc.pow
  obtain ⟨u,v,hu⟩ := h
  refine ⟨u*z.b + v*(z.a+z.b+z.c),?_⟩
  linear_combination -n*hu + v*e1 + (u+v)*e2 + v*e3

lemma even_case (a t : ℤ) (hc : IsCoprime a t) :
    Primitive ⟨a-t,t,0⟩ := by
  intro m n z he
  rw [scale,scale] at he
  simp only [adj,A.mk.injEq] at he
  obtain ⟨e1,e2,e3⟩ := he
  have h : IsCoprime (a^2) (t^2) := hc.pow
  obtain ⟨u,v,hu⟩ := h
  refine ⟨u*(z.a-z.b+z.c)+v*z.c,?_⟩
  linear_combination -n*hu + u*e1 - u*e2 + (u+v)*e3

/-- Odd norm implies that reduction modulo two of the middle coefficient
is unchanged under multiplying by the square. -/
lemma parity_mod :
    ∀ a b c d e f : ZMod 2,
    a^3+a^2*b+3*a^2*c-a*b^2-4*a*b*c-a*c^2+b^3+b^2*c-b*c^2+c^3 ≠ 0 →
    (b*a+(a+c)*b+(b+2*c)*c)*d+
      ((a*a+c*b+(b+c)*c)+(c*a+(b+c)*b+(a+b+2*c)*c))*e+
      ((b*a+(a+c)*b+(b+2*c)*c)+2*(c*a+(b+c)*b+(a+b+2*c)*c))*f = e := by
  decide

lemma parity (x u : A) (h : ¬ (2:ℤ) ∣ x.N) :
    (2:ℤ) ∣ (x^2*u).b ↔ (2:ℤ) ∣ u.b := by
  have hn : (x.N:ZMod 2) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [Nat.cast_ofNat]
  have he : ((x^2*u).b:ZMod 2) = (u.b:ZMod 2) := by
    simp only [sq,mul_def]
    push_cast
    apply parity_mod
    simp only [N] at hn
    push_cast at hn
    exact hn
  have hdiv := congrArg (fun z : ZMod 2 => z = 0) he
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_ofNat] at hdiv
  exact iff_of_eq hdiv

lemma norm_sq (x : A) : (x^2).N = x.N^2 := by rw [sq,N_mul,sq]

/-- For a primitive adjugate, the norm of gcd(v,d) divides d.
The other direction is forced by the linear combination and N(v)=d². -/
lemma square_unit (v : A) (d : ℤ) (hd : d ≠ 0) (hp : Primitive v)
    (hN : v.N = d^2) :
    ∃ x u : A, v = x^2*u ∧ u.N = 1 := by
  have hzero : v ≠ 0 := by
    intro e
    rw [e,N_zero] at hN
    exact pow_ne_zero 2 hd hN.symm
  obtain ⟨g,x,y,p,q,hg,hv,hy,he⟩ := bezout v (d:A) hzero
  have hpg : Primitive g := primitive_of_mul (hv ▸ hp : Primitive (g*x))
  have hdiv : g.N ∣ d := by
    apply hpg _ _ y
    rw [hy,← mul_adj]
    ring
  have hdy : (d:A)*y = x*v.adj := by
    apply mul_left_cancel₀ hg
    calc
      g*((d:A)*y) = (d:A)^2 := by rw [hy];ring
      _ = v*v.adj := by rw [mul_adj,hN,Int.cast_pow]
      _ = g*(x*v.adj) := by rw [← mul_assoc,← hv]
  have hdx : (d:A) = x*(p*g*y + q*v.adj) := by
    calc
      _ = g*y := hy
      _ = (p*v+q*(d:A))*y := by rw [← he]
      _ = x*(p*g*y + q*v.adj) := by
        rw [add_mul,mul_assoc q,hdy]
        rw [hv]
        ring
  have hgx : g = x*(p*g + q*(p*g*y + q*v.adj)) := by
    conv_lhs => rw [he,hv,hdx]
    ring
  generalize p*g + q*(p*g*y + q*v.adj) = u at hgx
  have hxu : v = x^2*u := by rw [hv,hgx];ring
  refine ⟨x,u,hxu,?_⟩
  have heq : g.N^2 = d^2 * u.N := by
    rw [← hN,hxu,N_mul,norm_sq,hgx,N_mul]
    ring
  obtain ⟨k,hk⟩ := hdiv
  have hu : 1 = k^2 * u.N := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (N_ne hg))
    rw [mul_one]
    calc
      _ = d^2 * u.N := heq
      _ = _ := by rw [hk];ring
  have hle : 0 ≤ u.N := by
    by_contra! h
    have t := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) h.le
    omega
  exact Int.eq_one_of_dvd_one hle ⟨k^2,by rw [mul_comm];exact hu⟩

end ElevenDescent.A

namespace ElevenDescent.A

def e (t : ℝ) (x : A) := (x.a:ℝ) + t*x.b + t^2*x.c

def T : A := ⟨0,1,0⟩

lemma T_N : N T = 1 := by decide

lemma real_root :
    ∃ t : ℝ, 183/100 ≤ t ∧ t ≤ 184/100 ∧ t^3-t^2-t-1 = 0 := by
  let f : ℝ → ℝ := fun t => t^3-t^2-t-1
  obtain ⟨t,⟨ht1,ht2⟩,ht⟩ :=
    intermediate_value_Icc (show (183:ℝ)/100 ≤ 184/100 by norm_num)
      (f:=f) (by unfold f; fun_prop)
      (show (0:ℝ) ∈ Set.Icc (f (183/100)) (f (184/100)) by norm_num [f])
  exact ⟨t,ht1,ht2,ht⟩

lemma e_mul {t : ℝ} (ht : t^3-t^2-t-1 = 0) (x y : A) :
    e t (x*y) = e t x * e t y := by
  simp only [e,mul_def]
  push_cast
  linear_combination -((x.b:ℝ)*y.c + x.c*y.b + (t+1)*x.c*y.c) * ht

lemma e_adj {t : ℝ} (ht : t^3-t^2-t-1 = 0) (x : A) (hn : x.N = 1) :
    e t x * e t x.adj = 1 := by
  rw [← e_mul ht,mul_adj,hn,Int.cast_one]
  simp [e,one_def]

lemma adj_form {t : ℝ} (ht : t^3-t^2-t-1 = 0) (x : A) :
    4 * e t x.adj =
    (2*(x.a:ℝ) + x.b*(1-t) + x.c*(3-t^2))^2 +
    (3*t^2-2*t-5)*((x.b:ℝ) + x.c*(1-t))^2 := by
  simp only [e,adj]
  push_cast
  linear_combination (4*(x.b:ℝ)*x.c-4*x.c^2*t+4*x.c^2)*ht

lemma discr {t : ℝ} (lo : 183/100 ≤ t) (_hi : t ≤ 184/100) :
    1 ≤ 3*t^2-2*t-5 ∧ 10 < 6*t^2-4*t-2 := by
  constructor <;> nlinarith

lemma coord_aux {a b c t : ℝ}
    (lo : 183/100 ≤ t) (hi : t ≤ 184/100)
    (hl : 1 ≤ a + t*b + t^2*c) (hr : a + t*b + t^2*c < 4)
    (hv : |2*a+b*(1-t)+c*(3-t^2)| ≤ 2) (hw : |b+c*(1-t)| ≤ 2) :
    |c| < 2 ∧ |b| < 4 ∧ |a| < 4 := by
  have hct : |(3*t-1)*(b+c*(1-t))| ≤ 10 := by
    rw [abs_mul]
    have h : |3*t-1| ≤ 5 := by rw [abs_le];constructor <;> linarith
    simpa only [show (5:ℝ)*2=10 by norm_num] using mul_le_mul h hw (abs_nonneg _) (by norm_num)
  have hc2 : |(6*t^2-4*t-2)*c| ≤ 20 := by
    rw [abs_le] at hv hct ⊢
    constructor <;> linarith only [hl,hr,hv,hct]
  have h1 := (discr lo hi).2
  rw [abs_mul,abs_of_pos (show 0 < 6*t^2-4*t-2 by linarith)] at hc2
  have hc : |c| < 2 := by nlinarith
  have hd : |c*(1-t)| < 2 := by
    rw [abs_mul]
    have hf : |1-t| < 1 := by rw [abs_lt];constructor <;> linarith
    nlinarith [abs_nonneg c,abs_nonneg (1-t)]
  have hb : |b| < 4 := by
    rw [abs_lt] at hd ⊢
    rw [abs_le] at hw
    constructor <;> linarith only [hd,hw]
  have hd2 : |b*(1-t)| < 4 := by
    rw [abs_mul]
    have hf : |1-t| < 1 := by rw [abs_lt];constructor <;> linarith
    nlinarith [abs_nonneg b,abs_nonneg (1-t)]
  have hd3 : |c*(3-t^2)| < 2 := by
    rw [abs_mul]
    have hf : |3-t^2| < 1 := by rw [abs_lt];constructor <;> nlinarith
    nlinarith [abs_nonneg c,abs_nonneg (3-t^2)]
  refine ⟨hc,hb,?_⟩
  rw [abs_lt] at hd2 hd3 ⊢
  rw [abs_le] at hv
  constructor <;> linarith only [hd2,hd3,hv]

lemma coord {t : ℝ} (lo : 183/100 ≤ t) (hi : t ≤ 184/100)
    (ht : t^3-t^2-t-1 = 0) (x : A) (hn : x.N = 1)
    (hl : 1 ≤ e t x) (hr : e t x < 4) :
    |x.c| < 2 ∧ |x.b| < 4 ∧ |x.a| < 4 := by
  have hq : e t x.adj ≤ 1 := by
    by_contra! h
    nlinarith only [h,hl,e_adj ht x hn]
  have hs (r s d : ℝ) (hd : 1 ≤ d)
      (he : 4 * e t x.adj = r^2 + d * s^2) : |r| ≤ 2 ∧ |s| ≤ 2 := by
    have h : 0 ≤ (d-1)*s^2 := mul_nonneg (by linarith) (sq_nonneg _)
    constructor <;> rw [abs_le] <;> constructor <;> nlinarith
  obtain ⟨hv,hw⟩ := hs _ _ _ (discr lo hi).1 (adj_form ht x)
  have hc := coord_aux (a:=x.a) (b:=x.b) (c:=x.c) lo hi hl hr hv hw
  exact_mod_cast hc

end ElevenDescent.A

namespace ElevenDescent.A

lemma small_units :
    ∀ i : Fin 7, ∀ j : Fin 3, ∀ k : Fin 3,
    let a : ℤ := i.val - (3:ℤ)
    let b : ℤ := 2*((j.val:ℤ) - 1)
    let c : ℤ := k.val - (1:ℤ)
    N ⟨a,b,c⟩ = 1 →
      (a=1 ∧ b=0 ∧ c=0) ∨ (a=0 ∧ b=0 ∧ c=1) ∨ (a=0 ∧ b=2 ∧ c= -1) := by
  decide

lemma small_square (x : A) (hn : x.N = 1) (he : (2:ℤ) ∣ x.b)
    (hc : |x.c| < 2 ∧ |x.b| < 4 ∧ |x.a| < 4) : ∃ y : A, x = y^2 := by
  obtain ⟨u,hu⟩ := he
  obtain ⟨hc,hb,ha⟩ := hc
  rw [abs_lt] at hc hb ha
  let i : Fin 7 := ⟨(x.a+3).toNat,by omega⟩
  let j : Fin 3 := ⟨(u+1).toNat,by omega⟩
  let k : Fin 3 := ⟨(x.c+1).toNat,by omega⟩
  have h := small_units i j k
  dsimp [i,j,k] at h
  rw [show ((x.a+3).toNat:ℤ)-3 = x.a by omega,
      show 2*(((u+1).toNat:ℤ)-1) = x.b by omega,
      show ((x.c+1).toNat:ℤ)-1 = x.c by omega] at h
  rcases h hn with h|h|h
  · exact ⟨1,by rw [one_pow];exact ext h.1 h.2.1 h.2.2⟩
  · refine ⟨T,?_⟩
    rw [sq]
    apply ext <;> simp [mul_def,T,h]
  · refine ⟨T.adj,?_⟩
    rw [sq]
    apply ext <;> simp [mul_def,T,adj,h]

lemma e_pow {t : ℝ} (ht : t^3-t^2-t-1 = 0) (x : A) (n : ℕ) :
    e t (x^n) = (e t x)^n := by
  induction n with
  | zero => simp [e,one_def]
  | succ n ih => rw [pow_succ,e_mul ht,ih,pow_succ]

lemma N_pow (x : A) (n : ℕ) : N (x^n) = x.N^n := by
  induction n with
  | zero => simp [N_one]
  | succ n ih => rw [pow_succ,N_mul,ih,pow_succ]

lemma normalize_unit {t : ℝ} (lo : 183/100 ≤ t) (hi : t ≤ 184/100)
    (ht : t^3-t^2-t-1 = 0) (x : A) (hn : x.N = 1) :
    ∃ u : A, u.N = 1 ∧ 1 ≤ e t (u^2*x) ∧ e t (u^2*x) < 4 := by
  have hq : 0 ≤ e t x.adj := by
    have hd : 0 ≤ 3*t^2-2*t-5 := le_trans zero_le_one (discr lo hi).1
    have he := adj_form ht x
    have hh : 0 ≤ 4 * e t x.adj := by rw [he];positivity
    linarith only [hh]
  have hu : ∃ v : A, v.N = 1 ∧ 1 ≤ e t (v^2*x) := by
    by_cases h : 1 ≤ e t x
    · exact ⟨1,N_one,by simpa⟩
    refine ⟨x.adj, by rw [N_adj,hn,one_pow],?_⟩
    have hxa : x.adj^2*x = x.adj := by
      calc
        _ = x.adj*(x*x.adj) := by ring
        _ = x.adj := by rw [mul_adj,hn,Int.cast_one,mul_one]
    rw [hxa]
    nlinarith only [hq,h,e_adj ht x hn]
  obtain ⟨v,hv,hvl⟩ := hu
  have ht2 : 1 < t^2 := by nlinarith
  obtain ⟨n,hlo,hhi⟩ := exists_nat_pow_near hvl ht2
  refine ⟨T.adj^n*v,by rw [N_mul,N_pow,N_adj,T_N,hv];simp,?_⟩
  have htm : e t T = t := by simp [e,T]
  have hti : e t T.adj = t⁻¹ := by
    have h := e_adj ht T T_N
    rw [htm] at h
    exact (eq_inv_of_mul_eq_one_right h)
  have he : e t ((T.adj^n*v)^2*x) = e t (v^2*x)/(t^2)^n := by
    rw [mul_pow,mul_assoc,e_mul ht,e_pow ht,e_pow ht,hti]
    rw [inv_pow,inv_pow,← pow_mul,mul_comm n,pow_mul,div_eq_mul_inv,mul_comm]
  rw [he,le_div_iff₀ (by positivity : 0 < (t^2)^n),div_lt_iff₀ (by positivity : 0 < (t^2)^n),
    one_mul]
  rw [pow_succ (t^2) n] at hhi
  refine ⟨hlo, hhi.trans_le ?_⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by nlinarith : t^2 ≤ 4) (by positivity : 0 ≤ (t^2)^n)

lemma unit_square (x : A) (hn : x.N = 1) (he : (2:ℤ) ∣ x.b) :
    ∃ y : A, x = y^2 := by
  obtain ⟨t,lo,hi,ht⟩ := real_root
  obtain ⟨u,hu,hl,hr⟩ := normalize_unit lo hi ht x hn
  have hnorm : (u^2*x).N = 1 := by rw [N_mul,norm_sq,hu,hn];norm_num
  have heven := (parity u x (by rw [hu];decide)).mpr he
  obtain ⟨z,hz⟩ := small_square _ hnorm heven (coord lo hi ht _ hnorm hl hr)
  refine ⟨z*u.adj,?_⟩
  rw [mul_pow,← hz]
  calc
    _ = (u*u.adj)^2*x := by rw [mul_adj,hu,Int.cast_one,one_pow,one_mul]
    _ = _ := by ring

lemma extract (v : A) (d : ℤ) (hodd : ¬ (2:ℤ) ∣ v.N) (hp : Primitive v)
    (hN : v.N = d^2) (hb : (2:ℤ) ∣ v.b) :
    ∃ w : A, v = w^2 := by
  have hd : d ≠ 0 := by intro h;apply hodd;rw [hN,h];norm_num
  obtain ⟨x,u,hx,hu⟩ := square_unit _ _ hd hp hN
  have hxodd : ¬ (2:ℤ) ∣ x.N := by
    intro h
    apply hodd
    rw [hx,N_mul,norm_sq]
    exact dvd_mul_of_dvd_left (dvd_pow h (by decide : 2 ≠ 0)) _
  have hub : (2:ℤ) ∣ u.b := (parity x u hxodd).mp (by rwa [← hx])
  obtain ⟨z,hz⟩ := unit_square _ hu hub
  exact ⟨x*z,by rw [hx,hz,mul_pow]⟩

end ElevenDescent.A

namespace ElevenDescent

def D (a b : ℤ) := 4*a^3-4*a^2*b+b^3

def f (x : ℚ) := 4*x^3-4*x^2+1
def g (x : ℚ) := x^4-2*x+1

lemma product_den (x y : ℚ) (h1 : x.num.natAbs.Coprime y.den)
    (h2 : y.num.natAbs.Coprime x.den) : (x*y).den = x.den*y.den := by
  have h := Rat.den_mul_den_eq_den_mul_gcd x y
  have hc : (x.num.natAbs*y.num.natAbs).Coprime (x.den*y.den) :=
    (x.reduced.mul_right h1).mul_left (h2.mul_right y.reduced)
  rw [Int.natAbs_mul,hc.gcd_eq_one,mul_one] at h
  exact h.symm

lemma den_relation (x y : ℚ) (h : y^2+y=x^3-x^2) : y.den^2=x.den^3 := by
  have hy : (y+1).den = y.den := by simpa only [Int.cast_one] using Rat.add_intCast_den y 1
  have hx : (x-1).den = x.den := by simpa only [Int.cast_one] using Rat.sub_intCast_den x 1
  have hy2 := product_den y (y+1) (by rw [hy];exact y.reduced) (by
    simpa only [hy] using (y+1).reduced)
  have hx3 := product_den (x^2) (x-1)
    (by rw [hx,Rat.num_pow,Int.natAbs_pow];exact x.reduced.pow_left 2)
    (by rw [Rat.den_pow];exact Nat.Coprime.pow_right 2 (by simpa only [hx] using (x-1).reduced))
  have he : y*(y+1) = x^2*(x-1) := by linear_combination h
  rw [he,hx3,hy,hx,Rat.den_pow] at hy2
  exact by simpa only [pow_succ, pow_zero, one_mul] using hy2.symm

lemma den_square (x y : ℚ) (h : y^2+y=x^3-x^2) :
    ∃ k : ℕ, x.den = k^2 ∧ y.den = k^3 := by
  have hp := den_relation x y h
  have hdiv : x.den ∣ y.den := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (by rw [hp,pow_succ x.den 2];exact dvd_mul_right _ _)
  obtain ⟨k,hk⟩ := hdiv
  have hx : x.den = k^2 := by
    apply Nat.mul_left_cancel (pow_pos x.den_pos 2)
    rw [hk,mul_pow,pow_succ x.den 2] at hp
    exact hp.symm
  exact ⟨k,hx,by rw [hk,hx,pow_succ k 2]⟩

lemma data (x y : ℚ) (h : y^2+y=x^3-x^2) :
    ∃ k : ℕ, x.den = k^2 ∧ ∃ z : ℤ, D x.num x.den = z^2 := by
  obtain ⟨k,hk,hky⟩ := den_square x y h
  refine ⟨k,hk,2*y.num+y.den,?_⟩
  have hxm : (x.num:ℚ) = x*x.den := (div_eq_iff (by exact_mod_cast x.den_ne_zero)).mp x.num_div_den
  have hym : (y.num:ℚ) = y*y.den := (div_eq_iff (by exact_mod_cast y.den_ne_zero)).mp y.num_div_den
  apply Int.cast_injective (α:=ℚ)
  unfold D
  push_cast
  rw [hxm,hym,hk,hky]
  push_cast
  linear_combination -4*(k:ℚ)^6*h

lemma coprime (x : ℚ) : IsCoprime x.num (x.den:ℤ) := by
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
  exact x.reduced

namespace A

lemma lift_odd (a b z : ℤ) (hc : IsCoprime a b) (hb : IsCoprime 2 b)
    (hz : D a b = z^2) : ∃ W : A, W^2 = ⟨4*a-2*b,2*b,0⟩ := by
  let v : A := ⟨b-a,0,a⟩
  have hv : v.N = D a b := by simp only [v,N,D];ring
  have hn : ¬ (2:ℤ) ∣ v.N := by
    rw [hv]
    have h := (Int.prime_two.coprime_iff_not_dvd.mp (show IsCoprime 2 (b^3) from hb.pow_right))
    intro H
    apply h
    obtain ⟨r,hr⟩ := H
    refine ⟨r-2*a^3+2*a^2*b,?_⟩
    unfold D at hr
    linear_combination hr
  obtain ⟨w,hw⟩ := extract v z hn (odd_case a b hc hb) (hv.trans hz) (dvd_zero _)
  refine ⟨(⟨1,2,-1⟩:A)*w,?_⟩
  rw [mul_pow,← hw,sq]
  apply ext <;> simp only [v,mul_def] <;> ring

lemma lift_even (a j z : ℤ) (hc : IsCoprime a ((2*j)^2))
    (hz : D a ((2*j)^2) = z^2) : ∃ W : A, W^2 = ⟨4*a-2*(2*j)^2,2*(2*j)^2,0⟩ := by
  let v : A := ⟨a-2*j^2,2*j^2,0⟩
  have he : 4*v.N = z^2 := by
    simp only [v,N]
    unfold D at hz
    linear_combination hz
  have hc' : IsCoprime a (2*j^2) := by
    rw [show (2*j)^2 = (2*j^2)*2 by ring] at hc
    exact (IsCoprime.mul_right_iff.mp hc).1
  have ho : IsCoprime a 2 := by
    exact (IsCoprime.mul_right_iff.mp hc').1
  have hn : ¬ (2:ℤ) ∣ v.N := by
    intro H
    apply Int.prime_two.coprime_iff_not_dvd.mp (show IsCoprime 2 (a^3) from ho.symm.pow_right)
    obtain ⟨r,hr⟩ := H
    refine ⟨r + 2*a^2*j^2 - 8*j^6,?_⟩
    simp only [v,N] at hr
    linear_combination hr
  have hz2 : (2:ℤ) ∣ z := by
    apply Int.prime_two.dvd_of_dvd_pow (n:=2)
    exact ⟨2*v.N, by rw [← he];ring⟩
  obtain ⟨d,rfl⟩ := hz2
  have hN : v.N = d^2 := by
    apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
    rw [he];ring
  obtain ⟨w,hw⟩ := extract v d hn (even_case a (2*j^2) hc') hN ⟨j^2,rfl⟩
  refine ⟨(⟨2,0,0⟩:A)*w,?_⟩
  rw [mul_pow,← hw,sq]
  apply ext <;> simp only [v,mul_def] <;> ring

lemma lift_point (x y : ℚ) (h : y^2+y=x^3-x^2) :
    ∃ k : ℕ, x.den=k^2 ∧ ∃ W : A, W^2 = ⟨4*x.num-2*x.den,2*x.den,0⟩ := by
  obtain ⟨k,hk,z,hz⟩ := data x y h
  refine ⟨k,hk,?_⟩
  have hc := coprime x
  rw [hk,Nat.cast_pow] at hc hz ⊢
  rcases Int.even_or_odd (k:ℤ) with ⟨j,hj⟩ | ho
  · rw [show (k:ℤ) = 2*j by omega] at hc hz ⊢
    exact lift_even _ _ _ hc hz
  · exact lift_odd _ _ _ hc (Int.isCoprime_two_left.mpr ho.pow) hz

end A
end ElevenDescent

namespace ElevenDescent
namespace A

def tr (x : A) := 3*x.a+x.b+3*x.c

lemma trace_sq (W : A) : tr (W^2) = W.tr^2 - 2*W.adj.tr := by
  simp only [sq,tr,adj,mul_def]
  ring

lemma cotrace_sq (W : A) : tr (W^2).adj = W.adj.tr^2 - 2*W.tr*W.N := by
  rw [sq,adj_mul,← sq,trace_sq]
  simp only [tr,adj,N]
  ring

lemma trace_lift {a b : ℤ} {W : A} (h : W^2 = ⟨4*a-2*b,2*b,0⟩) :
    W.tr^2 - 2*W.adj.tr = 12*a - 4*b ∧
    W.adj.tr^2 - 2*W.tr*W.N = 48*a^2-32*a*b ∧
    W.N^2 = 64*a^3-64*a^2*b+16*b^3 := by
  rw [← trace_sq,← cotrace_sq,← norm_sq,h]
  simp only [tr,adj,N]
  exact ⟨by ring,by ring,by ring⟩

end A

/-- Symmetric functions of the three square roots of x minus a branch
abscissa. The half has abscissa x+t and ordinate s*t-m-1/2. -/
lemma symmetric (x y : ℚ) (h : y^2+y=x^3-x^2) :
    ∃ s t m : ℚ, s^2-2*t=3*x-1 ∧ t^2-2*s*m=3*x^2-2*x ∧ m^2=x^3-x^2+1/4 := by
  obtain ⟨k,hk,W,hW⟩ := A.lift_point x y h
  obtain ⟨h1,h2,h3⟩ := A.trace_lift hW
  have hp : (k:ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by
    have hpos := x.den_pos
    intro hn
    rw [hk,hn] at hpos
    norm_num at hpos)
  have hxm : (x.num:ℚ) = x*x.den := (div_eq_iff (by exact_mod_cast x.den_ne_zero)).mp x.num_div_den
  have h1' := congrArg (fun z : ℤ => (z:ℚ)) h1
  have h2' := congrArg (fun z : ℤ => (z:ℚ)) h2
  have h3' := congrArg (fun z : ℤ => (z:ℚ)) h3
  push_cast at h1' h2' h3'
  rw [hxm,hk] at h1' h2' h3'
  push_cast at h1' h2' h3'
  refine ⟨(W.tr:ℚ)/(2*k),(W.adj.tr:ℚ)/(4*(k:ℚ)^2),(W.N:ℚ)/(8*(k:ℚ)^3),?_,?_,?_⟩
  · field_simp
    linarith only [h1']
  · field_simp
    linarith only [h2']
  · field_simp
    linarith only [h3']

lemma halve (x y : ℚ) (h : y^2+y=x^3-x^2) :
    ∃ u v : ℚ, v^2+v=u^3-u^2 ∧ g u=x*f u := by
  obtain ⟨s,t,m,hs,ht,hm⟩ := symmetric x y h
  refine ⟨x+t,s*t-m-1/2,?_,?_⟩
  · linear_combination t^2*hs+t*ht+hm
  · unfold g f
    linear_combination (t^2-3*x^2+2*x+2*s*m)*ht + 4*m^2*hs + 4*(3*x-1+2*t)*hm

end ElevenDescent

namespace ElevenDescent

def num (a b : ℤ) := a^4-2*a*b^3+b^4
def den (a b : ℤ) := 4*a^3*b-4*a^2*b^2+b^4
def H (x : ℚ) : ℤ := max |x.num| x.den

/-- The two homogeneous quartics have common factor at most eleven
on a primitive pair, as certified in each affine chart. -/
lemma common (a b k : ℤ) (hc : IsCoprime a b)
    (hn : k ∣ num a b) (hd : k ∣ den a b) : k ∣ 11 := by
  have ha : k ∣ 11*a^7 := by
    have e : 11*a^7 = (6*b^3+4*b^2*a-20*b*a^2+11*a^3)*num a b +
        (-6*b^3+8*b^2*a+4*b*a^2+5*a^3)*den a b := by
      unfold num den;ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right hn _) (dvd_mul_of_dvd_right hd _)
  have hb : k ∣ 11*b^7 := by
    have e : 11*b^7 = (48*a^2*b-32*a*b^2-16*b^3)*num a b +
        (-12*a^3-4*a^2*b+27*b^3)*den a b := by
      unfold num den;ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right hn _) (dvd_mul_of_dvd_right hd _)
  obtain ⟨p,q,h⟩ := (show IsCoprime (a^7) (b^7) from hc.pow)
  have e : 11 = p*(11*a^7) + q*(11*b^7) := by linear_combination -11*h
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)

lemma size_lower (a b : ℤ) (hb : 0 < b) :
    max |a| b ^ 4 ≤ 3 * max |num a b| |den a b| := by
  let M := max |num a b| |den a b|
  have hn : num a b ≤ M := (le_abs_self _).trans (le_max_left _ _)
  have hd : den a b ≤ M := (le_abs_self _).trans (le_max_right _ _)
  have hm : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  change _ ≤ 3 * M
  by_cases h : |a| ≤ b
  · rw [max_eq_right h]
    by_cases h0 : a ≤ 0
    · unfold num at hn
      linarith only [hn,hm, pow_nonneg (n:=4) (abs_nonneg a),
        show 0 ≤ a^4 from by positivity,
        mul_nonpos_of_nonpos_of_nonneg h0 (show 0 ≤ b^3 by positivity)]
    · have e : 27*den a b - 11*b^4 = 4*b*(3*a-2*b)^2*(3*a+b) := by
        unfold den;ring
      have ha : 0 < a := by omega
      have hq : 0 ≤ 27*den a b - 11*b^4 := by rw [e]; positivity
      linarith only [hq,hd,hm]
  rw [max_eq_left (le_of_not_ge h),(show |a|^4 = a^4 by rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ a^4)])]
  by_cases h0 : a ≤ 0
  · unfold num at hn
    linarith only [hn,hm,show 0 ≤ b^4 from by positivity,
      mul_nonpos_of_nonpos_of_nonneg h0 (show 0 ≤ b^3 by positivity)]
  · have ha : b ≤ a := by rw [abs_of_pos (by omega : 0 < a)] at h;omega
    have h2 : 0 ≤ 2*a^2-b^2 := by nlinarith
    have e : num a b + den a b - a^4 = 2*(a-b)*b*(2*a^2-b^2) := by
      unfold num den;ring
    have hn' : 0 ≤ num a b + den a b - a^4 := by
      rw [e]
      have hh := sub_nonneg.mpr ha
      positivity
    linarith only [hn',hn,hd,hm]

lemma xrel (u x : ℚ) (h : g u=x*f u) :
    (x.den:ℤ)*num u.num u.den = x.num*den u.num u.den := by
  have hum : (u.num:ℚ) = u*u.den := (div_eq_iff (by exact_mod_cast u.den_ne_zero)).mp u.num_div_den
  have hxm : (x.num:ℚ) = x*x.den := (div_eq_iff (by exact_mod_cast x.den_ne_zero)).mp x.num_div_den
  apply Int.cast_injective (α:=ℚ)
  unfold num den
  push_cast
  rw [hxm,hum]
  unfold g f at h
  linear_combination (x.den:ℚ)*(u.den:ℚ)^4*h

lemma height (u x : ℚ) (h : g u=x*f u) : H u ^ 4 ≤ 33 * H x := by
  have he := xrel u x h
  have hd : (x.den:ℤ) ∣ den u.num u.den := by
    apply (coprime x).symm.dvd_of_dvd_mul_left
    rw [← he]
    exact dvd_mul_right _ _
  obtain ⟨k,hk⟩ := hd
  have he' : num u.num u.den = x.num*k := by
    apply mul_left_cancel₀ (show (x.den:ℤ) ≠ 0 by exact_mod_cast x.den_ne_zero)
    rw [he,hk];ring
  have hk11 := common _ _ k (coprime u) ⟨x.num,by rw [he',mul_comm]⟩
    ⟨x.den,by rw [hk,mul_comm]⟩
  have hkb : |k| ≤ 11 := by
    apply Int.le_of_dvd (by norm_num)
    rw [abs_dvd]
    exact hk11
  have hmax : max |num u.num u.den| |den u.num u.den| ≤ 11*H x := by
    rw [he',hk,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ (x.den:ℤ) by omega)]
    unfold H
    apply max_le
    · rw [mul_comm]
      exact mul_le_mul hkb (le_max_left _ _) (abs_nonneg _) (by norm_num)
    · rw [mul_comm]
      exact mul_le_mul hkb (le_max_right _ _) (by omega) (by norm_num)
  have hl : H u ^ 4 ≤ 3 * max |num u.num u.den| |den u.num u.den| :=
    size_lower _ _ (by exact_mod_cast u.den_pos)
  linarith only [hl,hmax]

end ElevenDescent

namespace ElevenDescent

lemma small (x y : ℚ) (h : y^2+y=x^3-x^2) (hh : H x ≤ 3) :
    x = 0 ∨ x = 1 := by
  obtain ⟨k,hk,z,hz⟩ := data x y h
  have hpos := x.den_pos
  rw [H,max_le_iff,abs_le] at hh
  have hk1 : k ≤ 1 := by
    have h3 : k^2 ≤ 3 := hk ▸ (show x.den ≤ 3 by omega)
    nlinarith
  have hb : x.den = 1 := by
    have h1 : k = 1 := by
      by_contra h0
      have e : k = 0 := by omega
      rw [hk,e] at hpos
      norm_num at hpos
    rw [hk,h1,one_pow]
  have ha : x.num = 0 ∨ x.num = 1 := by
    have h1 : -3 ≤ x.num := hh.1.1
    have h2 : x.num ≤ 3 := hh.1.2
    rw [hb] at hz
    generalize x.num = a at h1 h2 hz ⊢
    interval_cases a <;> norm_num [D] at hz ⊢
    all_goals
      first
      | nlinarith
      | have he : z ≤ -5 ∨ z ≥ 5 ∨ (-4 ≤ z ∧ z ≤ 4) := by omega
        rcases he with he|he|he <;> nlinarith
      | have he : z ≤ -9 ∨ z ≥ 9 ∨ (-8 ≤ z ∧ z ≤ 8) := by omega
        rcases he with he|he|he <;> nlinarith
  rcases ha with ha | ha <;> rw [← x.num_div_den,ha,hb] <;> norm_num

lemma finish (x y : ℚ) (he : y^2+y=x^3-x^2) :
    x = 0 ∨ x = 1 := by
  classical
  by_contra bad
  let P (n : ℕ) := ∃ x y : ℚ, y^2+y=x^3-x^2 ∧ ¬(x=0 ∨ x=1) ∧ (H x).toNat = n
  have hex : ∃ n, P n := ⟨_,x,y,he,bad,rfl⟩
  obtain ⟨a,b,h,hn,hm⟩ := Nat.find_spec hex
  obtain ⟨u,v,hu,hg⟩ := halve a b h
  have hbad : ¬ (u=0 ∨ u=1) := by
    rintro (e|e)
    · apply hn
      right
      rw [e] at hg
      norm_num [g,f] at hg
      exact hg.symm
    · apply hn
      left
      rw [e] at hg
      norm_num [g,f] at hg
      exact hg.symm
  have hmax := Nat.find_min' hex (m:=(H u).toNat) ⟨u,v,hu,hbad,rfl⟩
  have hb : 4 ≤ H u := by
    have : ¬ H u ≤ 3 := fun ht => hbad (small _ _ hu ht)
    omega
  have hao : H a ≤ H u := by omega
  have hs := height _ _ hg
  have hc : (4:ℤ)^3 ≤ (H u)^3 := by gcongr
  have hm' := mul_le_mul_of_nonneg_right hc (show 0 ≤ H u by omega)
  linarith only [hao,hm',hb,hs]

end ElevenDescent

theorem Conjectures.CenterManuscripts.MazurElevenRationalLocus : (by
  classical
  exact ∀ x y : ℚ, y^2 + y = x^3 - x^2 → x = 0 ∨ x = 1) := by
  exact ElevenDescent.finish
