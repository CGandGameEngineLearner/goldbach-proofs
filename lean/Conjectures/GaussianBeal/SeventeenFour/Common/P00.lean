import Mathlib

namespace SF
abbrev G := GaussianInt

def bad (c : G) : Prop :=
  ∃ a b : G, 2 ≤ b.norm.natAbs ∧ b.norm.natAbs ≤ 3366101259563687 ∧
    IsCoprime a c ∧ IsCoprime b c ∧ a ^ 3 + b ^ 5 = c ^ 17

def ts : List ℕ := [720, 776, 784, 800, 808, 820, 832, 848, 872, 900, 904, 928, 936, 968, 976, 1000, 1040, 1088, 1096, 1108, 1152, 1160, 1168, 1172, 1184, 1192, 1224, 1256, 1280, 1300, 1312, 1332, 1352, 1360, 1384, 1396, 1412, 1424, 1440, 1448, 1480, 1544, 1552, 1556, 1568, 1576, 1600, 1616, 1640, 1664, 1696, 1700, 1732, 1744, 1768, 1780, 1808, 1832, 1844, 1856, 1864, 1928, 1936, 1952, 1960, 1972, 2056, 2080]
def reps : List G := [⟨24,12⟩,⟨26,10⟩,⟨28,0⟩,⟨20,20⟩,⟨28,4⟩,⟨22,18⟩,⟨26,12⟩,⟨28,6⟩,⟨24,16⟩,⟨28,8⟩,⟨26,14⟩,⟨24,18⟩,⟨30,0⟩,⟨30,2⟩,⟨28,12⟩,⟨30,6⟩,⟨22,22⟩,⟨24,20⟩,⟨26,18⟩,⟨30,10⟩,⟨28,16⟩,⟨32,4⟩,⟨32,8⟩,⟨30,14⟩,⟨28,18⟩,⟨24,24⟩,⟨26,22⟩,⟨34,2⟩,⟨32,12⟩,⟨34,4⟩,⟨28,20⟩,⟨34,6⟩,⟨30,18⟩,⟨34,10⟩,⟨32,16⟩,⟨30,20⟩,⟨34,12⟩,⟨36,2⟩,⟨36,4⟩,⟨36,6⟩,⟨26,26⟩,⟨34,14⟩,⟨28,24⟩,⟨36,8⟩,⟨30,22⟩,⟨36,10⟩,⟨34,16⟩,⟨32,20⟩,⟨36,12⟩,⟨38,2⟩,⟨34,18⟩,⟨38,6⟩,⟨38,10⟩,⟨36,16⟩,⟨34,20⟩,⟨28,28⟩,⟨30,26⟩,⟨32,24⟩,⟨40,0⟩,⟨40,4⟩,⟨34,22⟩,⟨38,14⟩,⟨40,8⟩,⟨36,20⟩,⟨32,26⟩,⟨38,16⟩,⟨40,10⟩,⟨34,24⟩,⟨40,12⟩,⟨38,18⟩,⟨42,2⟩,⟨36,22⟩,⟨42,4⟩,⟨32,28⟩,⟨34,26⟩,⟨38,20⟩,⟨40,16⟩,⟨42,10⟩,⟨38,22⟩,⟨44,0⟩,⟨44,4⟩,⟨42,14⟩,⟨36,26⟩,⟨44,6⟩,⟨34,30⟩,⟨36,28⟩,⟨44,12⟩]
def J : G := ⟨0,1⟩

lemma normxy (c : G) : c.norm.natAbs = c.re.natAbs ^ 2 + c.im.natAbs ^ 2 := by
  apply Int.ofNat_inj.mp
  rw [GaussianInt.abs_natCast_norm, Zsqrtd.norm_def]
  simp only [Int.natCast_add, Int.natCast_pow, Int.natCast_natAbs, sq_abs]
  ring

lemma flip (x y : ℤ) (hb : bad ⟨x,y⟩) : bad ⟨x,-y⟩ := by
  obtain ⟨a,b,h1,h2,ha,h3,h4⟩ := hb
  let f := starRingEnd G
  have hn : (f b).norm.natAbs = b.norm.natAbs := by
    rw [normxy, normxy]
    change b.re.natAbs ^ 2 + (-b.im).natAbs ^ 2 = _
    rw [Int.natAbs_neg]
  have he := congrArg f h4
  rw [map_add, map_pow, map_pow, map_pow] at he
  exact ⟨f a,f b,hn.symm ▸ h1,hn.symm ▸ h2,ha.map f,h3.map f,he⟩

lemma rot (x y : ℤ) (hb : bad ⟨x,y⟩) : bad ⟨-y,x⟩ := by
  obtain ⟨a,b,h1,h2,ha,h3,h4⟩ := hb
  have hJ : IsUnit J := isUnit_iff_exists_inv.mpr ⟨-J, by decide⟩
  have hn : (J*b).norm.natAbs = b.norm.natAbs := by
    rw [Zsqrtd.norm_mul, show J.norm = 1 by decide, one_mul]
  have e : (⟨-y,x⟩ : G) = J * ⟨x,y⟩ := by
    apply Zsqrtd.ext
    · change -y = 0*x + (-1:ℤ)*1*y
      ring
    · change x = 0*y + 1*x
      ring
  rw [e]
  refine ⟨(-J)*a,J*b,by rwa [hn],by rwa [hn],(isCoprime_mul_units_left hJ.neg hJ _ _).mpr ha,
    (isCoprime_mul_units_left hJ hJ _ _).mpr h3,?_⟩
  rw [mul_pow,mul_pow,mul_pow,show (-J) ^ 3 = J by decide,
    show J^5 = J by decide, show J^17 = J by decide, ← mul_add,h4]

lemma swap (x y : ℤ) (hb : bad ⟨x,y⟩) : bad ⟨y,x⟩ := by
  simpa only [neg_neg] using rot _ _ (flip _ _ hb)

lemma posIm (x y : ℤ) (hb : bad ⟨x,y⟩) : bad ⟨x,y.natAbs⟩ := by
  rcases le_total 0 y with hy|hy
  · simpa only [Int.natCast_natAbs, abs_of_nonneg hy]
  · simpa only [Int.natCast_natAbs, abs_of_nonpos hy] using flip _ _ hb

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 5000 in
lemma table : ∀ x y : Fin 46, y.val ≤ x.val →
    x.val^2 + y.val^2 ∈ ts → (⟨x.val,y.val⟩ : G) ∈ reps := by decide +kernel

lemma reduce (c : G) (hc : c.norm.natAbs ∈ ts) (hb : bad c) :
    ∃ z ∈ reps, bad z := by
  obtain ⟨x,y⟩ := c
  rw [normxy] at hc
  change x.natAbs^2 + y.natAbs^2 ∈ ts at hc
  have small : ∀ n ∈ ts, n < 2116 := by
    decide
  have h := small _ hc
  have lt (t : ℕ) (ht : t^2 < 2116) : t < 46 := by nlinarith
  let u : Fin 46 := ⟨x.natAbs,lt _ (by omega)⟩
  let v : Fin 46 := ⟨y.natAbs,lt _ (by omega)⟩
  have hp := posIm _ _ (swap _ _ (posIm _ _ hb))
  rcases le_total u.val v.val with h'|h'
  · rw [add_comm] at hc
    exact ⟨_,table v u h' hc,hp⟩
  · exact ⟨_,table u v h' hc,swap _ _ hp⟩

structure Vec where
  x : G
  y : G
  z : G
  deriving DecidableEq

def dot (u v : Vec) : G := u.x*v.x + u.y*v.y + u.z*v.z
def det (u v w : Vec) : G :=
  u.x*(v.y*w.z-v.z*w.y) + u.y*(v.z*w.x-v.x*w.z) + u.z*(v.x*w.y-v.y*w.x)
def wt (v : Vec) : ℤ := v.x.norm + v.y.norm + v.z.norm
def small (B : ℤ) (v : Vec) : Prop :=
  v.x.norm ≤ B^2 ∧ v.y.norm ≤ B^2 ∧ v.z.norm ≤ B^2
def onLine (m : G) (b v : Vec) : Prop :=
  ∃ t : G, m ∣ v.x - b.x*t ∧ m ∣ v.y - b.y*t ∧ m ∣ v.z - b.z*t

lemma narrow {m r : G} (hd : m ∣ r) (hs : r.norm < m.norm) : r = 0 := by
  obtain ⟨s,rfl⟩ := hd
  by_cases h : s = 0
  · rw [h,mul_zero]
  have ht := GaussianInt.norm_le_norm_mul_left m h
  have hh := Int.ofNat_le.mpr ht
  rw [GaussianInt.abs_natCast_norm,GaussianInt.abs_natCast_norm] at hh
  exact (hs.not_ge hh).elim

lemma three (a b c : G) :
    (a+b+c).norm ≤ 3 * (a.norm + b.norm + c.norm) := by
  simp only [Zsqrtd.norm_def, Zsqrtd.re_add, Zsqrtd.im_add]
  nlinarith only [sq_nonneg (a.re-b.re),sq_nonneg (a.re-c.re),sq_nonneg (b.re-c.re),
    sq_nonneg (a.im-b.im),sq_nonneg (a.im-c.im),sq_nonneg (b.im-c.im)]

lemma vanish {m : G} {B : ℤ} {b v : Vec} (u : Vec) (t : G) (hd : dot u b = m*t)
    (hs : 3*B^2*wt u < m.norm) (h : small B v) (hl : onLine m b v) : dot u v = 0 := by
  obtain ⟨s,hx,hy,hz⟩ := hl
  apply narrow (m := m)
  · have e : dot u v = u.x*(v.x-b.x*s) + u.y*(v.y-b.y*s) + u.z*(v.z-b.z*s) + dot u b*s := by
      unfold dot
      ring
    rw [e,hd]
    exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _))
      (dvd_mul_of_dvd_right hz _)) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  · refine lt_of_le_of_lt (three _ _ _) (lt_of_le_of_lt ?_ hs)
    rw [Zsqrtd.norm_mul,Zsqrtd.norm_mul,Zsqrtd.norm_mul]
    unfold wt
    linarith only [mul_le_mul_of_nonneg_left h.1 (GaussianInt.norm_nonneg u.x),
      mul_le_mul_of_nonneg_left h.2.1 (GaussianInt.norm_nonneg u.y),
      mul_le_mul_of_nonneg_left h.2.2 (GaussianInt.norm_nonneg u.z)]

lemma trivialKernel (u v w X : Vec) (h : det u v w ≠ 0)
    (a : dot u X = 0) (b : dot v X = 0) (c : dot w X = 0) :
    X.x = 0 ∧ X.y = 0 ∧ X.z = 0 := by
  unfold dot at a b c
  refine ⟨(mul_eq_zero.mp (show det u v w * X.x = 0 from ?_)).resolve_left h,
    (mul_eq_zero.mp (show det u v w * X.y = 0 from ?_)).resolve_left h,
    (mul_eq_zero.mp (show det u v w * X.z = 0 from ?_)).resolve_left h⟩ <;> unfold det
  · linear_combination (v.y*w.z-v.z*w.y)*a + (w.y*u.z-w.z*u.y)*b + (u.y*v.z-u.z*v.y)*c
  · linear_combination (v.z*w.x-v.x*w.z)*a + (w.z*u.x-w.x*u.z)*b + (u.z*v.x-u.x*v.z)*c
  · linear_combination (v.x*w.y-v.y*w.x)*a + (w.x*u.y-w.y*u.x)*b + (u.x*v.y-u.y*v.x)*c

def excluded (m : G) (b : Vec) (B : ℤ) : Prop :=
  ∀ X, small B X → onLine m b X → X.y = 0 ∧ X.z = 0 ∧ (X.x = 0 ∨ b.y = 0)

lemma rule (m : G) (b : Vec) (B : ℤ) (u v w : Vec) (r s t : G)
    (h : det u v w ≠ 0 ∧
      dot u b = m*r ∧ 3*B^2*wt u < m.norm ∧
      dot v b = m*s ∧ 3*B^2*wt v < m.norm ∧
      dot w b = m*t ∧ 3*B^2*wt w < m.norm) : excluded m b B := by
  obtain ⟨hd,h1,h2,h3,h4,h5,h6⟩ := h
  intro X hX hL
  obtain ⟨a,c,d⟩ := trivialKernel u v w X hd (vanish u r h1 h2 hX hL)
    (vanish v s h3 h4 hX hL) (vanish w t h5 h6 hX hL)
  exact ⟨c,d,.inl a⟩

lemma scalarRule (m : G) (B : ℤ) (h : B^2 < m.norm) : excluded m ⟨1,0,0⟩ B := by
  rintro X hX ⟨s,_,hy,hz⟩
  simp only [zero_mul, sub_zero] at hy hz
  exact ⟨narrow hy (lt_of_le_of_lt hX.2.1 h),narrow hz (lt_of_le_of_lt hX.2.2 h),.inr rfl⟩

lemma height (a b c : G) (hb : b.norm.natAbs ≤ 3366101259563687)
    (hc : c.norm.natAbs ≤ 2080) (he : a^3+b^5=c^17) :
    ‖(a : ℂ)‖ < 11000000000000 ∧ ‖(c : ℂ)‖^17 < (10:ℝ)^29 := by
  have cast (x : G) : ‖(x : ℂ)‖^2 = (x.norm.natAbs : ℝ) := by
    rw [GaussianInt.natCast_natAbs_norm, GaussianInt.intCast_real_norm,
      Complex.normSq_eq_norm_sq]
  have hb' : ‖(b : ℂ)‖^5 < (10:ℝ)^39 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [← pow_mul, Nat.mul_comm, pow_mul, cast]
    exact_mod_cast (show b.norm.natAbs ^ 5 < (10^39 : ℕ)^2 from
      lt_of_le_of_lt (Nat.pow_le_pow_left hb 5) (by decide))
  have hc' : ‖(c : ℂ)‖^17 < (10:ℝ)^29 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [← pow_mul, Nat.mul_comm, pow_mul, cast]
    exact_mod_cast (show c.norm.natAbs ^ 17 < (10^29 : ℕ)^2 from
      lt_of_le_of_lt (Nat.pow_le_pow_left hc 17) (by decide))
  refine ⟨?_,hc'⟩
  have e := congrArg GaussianInt.toComplex (eq_sub_of_add_eq he)
  rw [map_pow,map_sub,map_pow,map_pow] at e
  apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
  rw [← norm_pow, e]
  refine lt_of_le_of_lt (norm_sub_le _ _) ?_
  rw [norm_pow,norm_pow]
  linarith only [hb',hc']

def val (X : Vec) (u v : ℂ) : ℂ := (X.x : ℂ) + X.y * u + X.z * v

lemma average (a b c d : ℂ) (B : ℝ) (ha : ‖a‖ < B) (hb : ‖b‖ < B)
    (hc : ‖c‖ < B) (hd : a+b+c=3*d) : ‖d‖ < B := by
  have h : ‖a+b+c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  rw [hd,norm_mul] at h
  norm_num at h
  linarith only [h,ha,hb,hc]

lemma fourier (X : Vec) (u v r : ℂ) (B : ℤ) (hu : 1 ≤ ‖u‖) (hv : 1 ≤ ‖v‖)
    (hr : r^2+r+1=0) (hr' : ‖r‖=1)
    (h0 : ‖val X u v‖ < B) (h1 : ‖val X (r*u) (r^2*v)‖ < B)
    (h2 : ‖val X (r^2*u) (r*v)‖ < B) : small B X := by
  let a := val X u v
  let b := val X (r*u) (r^2*v)
  let c := val X (r^2*u) (r*v)
  have hb : ∀ n : ℕ, ‖r^n*b‖ < B := by
    intro n
    rw [norm_mul,norm_pow,hr',one_pow,one_mul]
    exact h1
  have hc : ∀ n : ℕ, ‖r^n*c‖ < B := by
    intro n
    rw [norm_mul,norm_pow,hr',one_pow,one_mul]
    exact h2
  have pass (x : G) (w : ℂ) (hw : 1 ≤ ‖w‖) (h : ‖(x : ℂ)*w‖ < B) : x.norm ≤ B^2 := by
    rw [norm_mul] at h
    have hl := lt_of_le_of_lt (le_mul_of_one_le_right (norm_nonneg _) hw) h
    have he : (x.norm : ℝ) ≤ (B : ℝ)^2 := by
      rw [GaussianInt.intCast_real_norm,Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hl.le 2
    exact_mod_cast he
  refine ⟨pass _ 1 (by simp) ?_,pass _ u hu ?_,pass _ v hv ?_⟩
  · apply average _ _ _ _ _ h0 h1 h2
    unfold val
    linear_combination ((X.y:ℂ)*u+(X.z:ℂ)*v)*hr
  · apply average _ _ _ _ _ h0 (hb 2) (hc 1)
    dsimp [b,c,val]
    linear_combination ((X.x:ℂ) + 2*(X.y:ℂ)*u*(r-1) + (X.z:ℂ)*v*(r^2-r+1))*hr
  · apply average _ _ _ _ _ h0 (hb 1) (hc 2)
    dsimp [b,c,val]
    linear_combination ((X.x:ℂ) + 2*(X.z:ℂ)*v*(r-1) + (X.y:ℂ)*u*(r^2-r+1))*hr

open NumberField
open NumberField.Units

section UnitClasses
variable {K : Type*} [Field K] [NumberField K]

noncomputable def digitProd (K : Type*) [Field K] [NumberField K]
    (s : Fin (rank K) → Fin 5) : (𝓞 K)ˣ :=
  ∏ i, fundSystem K i ^ (s i).val

lemma classCover (ht : Function.Injective (fun z : torsion K => z^5))
    (x : (𝓞 K)ˣ) : ∃ s y, x = digitProd K s * y^5 := by
  classical
  obtain ⟨⟨z,f⟩,e,_⟩ := exist_unique_eq_mul_prod K x
  obtain ⟨w,hw⟩ := Finite.surjective_of_injective ht z
  change w^5 = z at hw
  let s : Fin (rank K) → Fin 5 := fun i => ⟨(f i % 5).toNat,by omega⟩
  let q := fun i => f i / 5
  refine ⟨s,(w : (𝓞 K)ˣ) * ∏ i, fundSystem K i ^ q i,?_⟩
  change x = (z : (𝓞 K)ˣ) * ∏ i, fundSystem K i ^ f i at e
  have step (i : Fin (rank K)) : fundSystem K i ^ f i =
      fundSystem K i ^ (s i).val * (fundSystem K i ^ q i)^5 := by
    have eq : f i = ((s i).val : ℤ) + q i * (5:ℤ) := by
      dsimp [s,q]
      omega
    conv => lhs; rw [eq,zpow_add,zpow_mul,zpow_natCast]
    rfl
  rw [e,← hw,Subgroup.coe_pow,mul_pow]
  simp only [step,Finset.prod_mul_distrib,← Finset.prod_pow,digitProd]
  rw [mul_comm _ (∏ i, _), ← mul_assoc, mul_comm (_ * _) (∏ i, _)]

end UnitClasses

structure Cb {R : Type} (e f : R) where
  x : R
  y : R
  z : R
  deriving DecidableEq

namespace Cb
variable {R S : Type} [CommRing R] [CommRing S] {e f : R}
omit [CommRing R] in
lemma eq {p q : Cb e f} (a : p.x=q.x) (b : p.y=q.y) (c : p.z=q.z) : p=q := by
  cases p
  cases q
  simp_all

instance : Zero (Cb e f) := ⟨⟨0,0,0⟩⟩
instance : One (Cb e f) := ⟨⟨1,0,0⟩⟩
instance : Add (Cb e f) := ⟨fun a b => ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩⟩
instance : Neg (Cb e f) := ⟨fun a => ⟨-a.x,-a.y,-a.z⟩⟩
instance : Mul (Cb e f) := ⟨fun a b =>
  ⟨a.x*b.x+e*f*(a.y*b.z+a.z*b.y),a.x*b.y+a.y*b.x+e*a.z*b.z,
   a.x*b.z+a.z*b.x+f*a.y*b.y⟩⟩

lemma z0 : (0 : Cb e f) = ⟨0,0,0⟩ := rfl
lemma z1 : (1 : Cb e f) = ⟨1,0,0⟩ := rfl
lemma plus (a b : Cb e f) : a+b = ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩ := rfl
lemma opp (a : Cb e f) : -a = ⟨-a.x,-a.y,-a.z⟩ := rfl
lemma times (a b : Cb e f) : a*b =
    ⟨a.x*b.x+e*f*(a.y*b.z+a.z*b.y),a.x*b.y+a.y*b.x+e*a.z*b.z,
     a.x*b.z+a.z*b.x+f*a.y*b.y⟩ := rfl

set_option maxHeartbeats 1500000 in
instance ringInst : CommRing (Cb e f) := by
  refine { nsmul := nsmulRec, zsmul := zsmulRec, add_assoc := ?_, zero_add := ?_, add_zero := ?_, neg_add_cancel := ?_, add_comm := ?_, left_distrib := ?_, right_distrib := ?_,
           zero_mul := ?_, mul_zero := ?_, mul_assoc := ?_,
           one_mul := ?_, mul_one := ?_, mul_comm := ?_ } <;>
    intros <;> apply Cb.eq <;> simp only [times,plus,opp,z0,z1] <;> ring

def base (e f : R) : R →+* Cb e f where
  toFun x := ⟨x,0,0⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := by simp only [plus,add_zero]
  map_mul' a b := by simp only [times,mul_zero,zero_mul,add_zero]

def lift (e f : R) (φ : R →+* S) : Cb e f →+* Cb (φ e) (φ f) where
  toFun a := ⟨φ a.x,φ a.y,φ a.z⟩
  map_one' := by simp only [z1,map_one,map_zero]
  map_zero' := by simp only [z0,map_zero]
  map_add' a b := by simp only [plus,map_add]
  map_mul' a b := by simp only [times,map_mul,map_add]

def evalAt (φ : R →+* S) (u v : S) (h1 : u*u=φ f*v) (h2 : u*v=φ e*φ f)
    (h3 : v*v=φ e*u) : Cb e f →+* S where
  toFun a := φ a.x + φ a.y * u + φ a.z * v
  map_one' := by simp [z1]
  map_zero' := by simp [z0]
  map_add' a b := by simp only [plus,map_add]; ring
  map_mul' a b := by
    simp only [times,map_mul,map_add]
    linear_combination -(φ a.y*φ b.y)*h1 - (φ a.y*φ b.z+φ a.z*φ b.y)*h2 -
      (φ a.z*φ b.z)*h3

def adj (a : Cb e f) : Cb e f :=
  ⟨a.x^2-e*f*a.y*a.z,e*a.z^2-a.x*a.y,f*a.y^2-a.x*a.z⟩
def nm (a : Cb e f) := a.x^3+e*f*(f*a.y^3+e*a.z^3-3*a.x*a.y*a.z)
lemma adj_id (a : Cb e f) : a*adj a = base e f (nm a) := by
  apply Cb.eq <;> simp only [times,adj,nm,base,RingHom.coe_mk,MonoidHom.coe_mk,
    OneHom.coe_mk] <;> ring

lemma factor (a b c h : R) (hc : c^2=e*f^2*h^3) (he : a^3+b^5=c^17) :
    nm (⟨a,-(c^5*h),0⟩ : Cb e f) = -(b^5) := by
  simp only [nm]
  linear_combination he + c^15*hc
end Cb

namespace Cb
abbrev F := ZMod 5
abbrev M := ZMod 25
def red : M →+* F := ZMod.castHom (by decide : 5 ∣ 25) _
lemma binom {T : Type} [CommRing T] (x y : T) :
    (x+y)^5 = x^5+y^5+5*(x^4*y+2*x^3*y^2+2*x^2*y^3+x*y^4) := by ring

lemma fifthEq {e f : M} (x y : Cb e f)
    (h : lift e f red x = lift e f red y) : x^5=y^5 := by
  have div : ∀ a b : M, red a = red b → ∃ t : M, a = b+5*t := by decide
  obtain ⟨i,hi⟩ := div x.x y.x (congrArg Cb.x h)
  obtain ⟨j,hj⟩ := div x.y y.y (congrArg Cb.y h)
  obtain ⟨k,hk⟩ := div x.z y.z (congrArg Cb.z h)
  let t : Cb e f := ⟨i,j,k⟩
  have b5 : (5 : Cb e f) = base e f 5 := by rw [map_ofNat]
  have H : x = y + 5*t := by
    rw [b5]
    change x = y + (⟨5,0,0⟩ : Cb e f) * t
    apply Cb.eq <;> simp [t,times,plus,hi,hj,hk]
  have z : (25 : Cb e f) = 0 := by
    have hh : (25 : M) = 0 := by decide
    simpa only [map_ofNat,map_zero] using congrArg (base e f) hh
  rw [H]
  linear_combination (y^4*t+10*y^3*t^2+50*y^2*t^3+125*y*t^4+125*t^5)*z

lemma cubeU {R : Type} [CommRing R] (e f : R) :
    (⟨0,1,0⟩ : Cb e f)^3 = base e f (e*f^2) := by
  change (⟨0,1,0⟩ : Cb e f)^3 = ⟨e*f^2,0,0⟩
  apply Cb.eq <;> simp only [pow_succ,pow_zero,z1,times] <;> ring
lemma cubeV {R : Type} [CommRing R] (e f : R) :
    (⟨0,0,1⟩ : Cb e f)^3 = base e f (f*e^2) := by
  change (⟨0,0,1⟩ : Cb e f)^3 = ⟨f*e^2,0,0⟩
  apply Cb.eq <;> simp only [pow_succ,pow_zero,z1,times] <;> ring

lemma frob (e f : F) (X : Cb e f) :
    X^25 = if e*f = 0 then base e f X.x else X := by
  have z : (5 : Cb e f) = 0 := by
    have hh : (5 : F) = 0 := by decide
    simpa only [map_ofNat,map_zero] using congrArg (base e f) hh
  have add (a b : Cb e f) : (a+b)^25 = a^25 + b^25 := by
    rw [show 25 = 5*5 by decide,pow_mul,pow_mul,pow_mul,binom,z,zero_mul,add_zero,binom,
        z,zero_mul,add_zero]
  have sc (x : F) : (base e f x)^25 = base e f x := by
    rw [← map_pow,show x^25=x from (by decide : ∀ t : F, t^25=t) x]
  let u : Cb e f := ⟨0,1,0⟩
  let v : Cb e f := ⟨0,0,1⟩
  have decomp : X = base e f X.x + base e f X.y * u + base e f X.z * v := by
    change X = (⟨X.x,0,0⟩ : Cb e f) + ⟨X.y,0,0⟩ * u + ⟨X.z,0,0⟩ * v
    apply Cb.eq <;> simp [u,v,times,plus]
  have hp (Y : Cb e f) (t : F) (ht : Y^3 = base e f t) :
      Y^25 = base e f (t^8)*Y := by
    rw [show 25 = 3*8+1 by decide, pow_succ,pow_mul,ht,map_pow]
  have h : ∀ p q : F, (p*q^2)^8=if p*q=0 then 0 else 1 := by decide
  conv => lhs; rw [decomp,add,add,mul_pow,mul_pow,sc,sc,sc,hp u _ (cubeU e f),hp v _ (cubeV e f)]
  rw [h e f,h f e,mul_comm f e]
  split <;> simp [← decomp]

lemma unram {e f : M} (h : red e * red f ≠ 0) (Y : Cb e f) :
    (Y^5)^25 = Y^5 := by
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  apply fifthEq
  rw [map_pow,frob,ite_eq_right h]

lemma ram {e f : M} (h : red e * red f = 0) (Y : Cb e f) :
    (Y^5)^25 = base e f (Y.x^5) := by
  rw [← pow_mul,Nat.mul_comm,pow_mul,map_pow]
  apply fifthEq
  rw [map_pow,frob,ite_eq_left h]
  change (⟨red Y.x,0,0⟩ : Cb (red e) (red f)) = ⟨red Y.x,red 0,red 0⟩
  rw [map_zero]

lemma localTest {e f : M} (A V Y : Cb e f) (eqn : A = V*Y^5)
    (h : red e * red f ≠ 0) : A^25*V = V^25*A := by
  rw [eqn,mul_pow,unram h]
  ring
end Cb

namespace Cb
section LiftPrime
variable {R : Type} [CommRing R] {e f : R}

lemma increase {S : Type} [CommRing S] {p : ℕ} (hp : p.Prime)
    (t : S) (ht : t ∣ (p:S)) (x y : S) (h : t ∣ x-y) (n : ℕ) :
    t^(n+1) ∣ x^(p^n) - y^(p^n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ p n,pow_mul,pow_mul]
    obtain ⟨w,hw⟩ := ih
    have hxy := eq_add_of_sub_eq hw
    let a := t^(n+1)*w
    let b := y^(p^n)
    obtain ⟨r,hr⟩ := exists_add_pow_prime_eq hp a b
    rw [hxy]
    change t^(n+1+1) ∣ (a+b)^p-b^p
    rw [hr,add_right_comm (a^p) (b^p),add_sub_cancel_right]
    apply dvd_add
    · unfold a
      rw [mul_pow,← pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow t (by nlinarith [hp.two_le])) _
    · rw [pow_succ']
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (mul_dvd_mul ht (dvd_mul_right _ _)) _) _

lemma reduceAdd {S : Type} [CommRing S] {p : ℕ} (hp : p.Prime)
    {t : S} (ht : t ∣ (p:S)) (a b : S) : t ∣ (a+b)^p - (a^p+b^p) := by
  obtain ⟨r,hr⟩ := exists_add_pow_prime_eq hp a b
  rw [hr,add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht _) _) _

lemma ramPower (X : Cb e f) {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p)
    {t : R} (ht : t ∣ (p:R)) (hd : t ∣ e*f) :
    base e f t ∣ X^p - base e f X.x ^ p := by
  let u : Cb e f := ⟨0,1,0⟩
  let v : Cb e f := ⟨0,0,1⟩
  let B := base e f
  have ht' : B t ∣ (p : Cb e f) := by simpa using map_dvd B ht
  have part (Y : Cb e f) (x : R) (hy : t ∣ x) (h : Y^3=B x) (z : R) :
      B t ∣ (B z * Y)^p := by
    rw [mul_pow]
    apply dvd_mul_of_dvd_right
    exact dvd_trans (by rw [h]; exact map_dvd B hy : B t ∣ Y^3) (pow_dvd_pow _ h3)
  have hu := part u _ (show t ∣ e*f^2 by rw [sq,← mul_assoc]; exact dvd_mul_of_dvd_left hd _) (cubeU e f) X.y
  have hv := part v _ (show t ∣ f*e^2 by rw [sq,← mul_assoc,mul_comm f e]; exact dvd_mul_of_dvd_left hd _) (cubeV e f) X.z
  have decomp : X = B X.x + B X.y*u + B X.z*v := by
    change X = (⟨X.x,0,0⟩ : Cb e f) + ⟨X.y,0,0⟩ * u + ⟨X.z,0,0⟩ * v
    apply Cb.eq <;> simp [u,v,times,plus]
  have H := dvd_add (reduceAdd hp ht' (B X.x+B X.y*u) (B X.z*v))
    (dvd_add (reduceAdd hp ht' (B X.x) (B X.y*u)) (dvd_add hu hv))
  conv => rhs; lhs; lhs; rw [decomp]
  convert H using 1
  unfold B
  ring

lemma scalarLift {p n j : ℕ} (hp : p.Prime) (hn : p^n = 5*j+1)
    {t : R} (ht : t ∣ (p:R)) (hz : t^(n+1)=0)
    (X : Cb e f) (a b : R) (hb : IsUnit b)
    (h : base e f t ∣ X - base e f a) (h5 : X^5 = base e f b) :
    ∃ z, X = base e f z := by
  let B := base e f
  have ht' : B t ∣ (p : Cb e f) := by simpa using map_dvd B ht
  have h' := increase hp _ ht' _ _ h n
  rw [← map_pow,hz,map_zero,zero_dvd_iff,sub_eq_zero,hn,pow_succ,pow_mul,h5] at h'
  obtain ⟨s,hs⟩ := isUnit_iff_exists_inv.mp (hb.pow j)
  refine ⟨s * a^(5*j+1),?_⟩
  rw [map_mul,map_pow,← h',← mul_assoc,← map_pow,← map_mul,mul_comm s,hs,map_one,one_mul]
end LiftPrime
end Cb

namespace Cb

lemma fifthRam (e f : F) (h : e*f = 0) (X : Cb e f) :
    X^5 = base e f X.x := by
  have z : (5 : Cb e f) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (base e f) (by decide : (5 : F)=0)
  have add (a b : Cb e f) : (a+b)^5 = a^5 + b^5 := by
    rw [binom,z,zero_mul,add_zero]
  let u : Cb e f := ⟨0,1,0⟩
  let v : Cb e f := ⟨0,0,1⟩
  have decomp : X = base e f X.x + base e f X.y * u + base e f X.z * v := by
    change X = (⟨X.x,0,0⟩ : Cb e f) + ⟨X.y,0,0⟩ * u + ⟨X.z,0,0⟩ * v
    apply Cb.eq <;> simp [u,v,times,plus]
  have hu : u^5 = 0 := by
    rw [show u^5=u^3*u^2 from pow_add u 3 2,cubeU,sq,← mul_assoc,h,zero_mul,map_zero,zero_mul]
  have hv : v^5 = 0 := by
    rw [show v^5=v^3*v^2 from pow_add v 3 2,cubeV,sq,← mul_assoc,mul_comm f e,h,
      zero_mul,map_zero,zero_mul]
  conv => lhs; rw [decomp,add,add,mul_pow,mul_pow,hu,hv]
  simp [← map_pow, (by decide : ∀ a : F, a^5=a)]

lemma ramTest {e f : M} (V Y : Cb e f) (a : M) (ha : IsUnit a)
    (eqn : base e f a = V*Y^5) (h : red e * red f = 0) :
    (V^5).y = 0 ∧ (V^5).z = 0 := by
  have hs : (Y^5)^5 = base e f (Y.x^5) := by
    rw [map_pow]
    apply fifthEq
    rw [map_pow,fifthRam _ _ h]
    change (⟨red Y.x,0,0⟩ : Cb (red e) (red f)) = ⟨red Y.x,red 0,red 0⟩
    rw [map_zero]
  have hm := congrArg (fun x => x^5) eqn
  change (base e f a)^5 = (V*Y^5)^5 at hm
  rw [mul_pow,hs,← map_pow] at hm
  have he : (⟨a^5,0,0⟩ : Cb e f) = V^5 * ⟨Y.x^5,0,0⟩ := hm
  have hx := congrArg Cb.x he
  have hy := congrArg Cb.y he
  have hz := congrArg Cb.z he
  simp only [times,mul_zero,add_zero,zero_add] at hx hy hz
  have hu := isUnit_of_mul_isUnit_right (hx ▸ ha.pow 5 : IsUnit ((V^5).x * Y.x^5))
  exact ⟨hu.mul_left_inj.mp (by rw [zero_mul]; exact hy.symm),
    hu.mul_left_inj.mp (by rw [zero_mul]; exact hz.symm)⟩

def subst (i : M) (hi : i*i = -1) : G →+* M :=
  Zsqrtd.lift (d := -1) ⟨i,by rw [hi,Int.cast_neg,Int.cast_one]⟩
def left : G →+* M := subst 7 (by decide)
def right : G →+* M := subst 18 (by decide)

def choices : List M := [0,1,7,18,24]
lemma fifthChoices : ∀ x : M, x^5 ∈ choices := by decide

lemma reduce5 (φ : G →+* M) (a b c : G) (he : a^3 + b^5 = c^17) :
    φ c ^ 17 - φ a ^ 3 ∈ choices := by
  have h := congrArg φ he
  rw [map_add,map_pow,map_pow,map_pow] at h
  rw [← h,add_sub_cancel_left]
  exact fifthChoices _
end Cb

namespace Cb

def obj {R : Type} [CommRing R] (e f a k : R) : Cb e f := ⟨a,-k,0⟩
variable {e f : G}

def quick {S : Type} [CommMonoid S] (a : S) : S :=
  let b := a*a
  b*b*a

lemma quickPow {S : Type} [CommMonoid S] (a : S) : quick a = a^5 := by
  unfold quick
  simp only [pow_succ,pow_zero,one_mul,mul_assoc]

def test (φ : G →+* M) (c k : G) (V : Cb e f) : Bool :=
  let v := lift e f φ V
  let z := quick v
  if red (φ e) * red (φ f) = 0 then decide (z.y = 0 ∧ z.z = 0)
  else (List.finRange 25).any fun a =>
    let x : M := a
    let A := obj (φ e) (φ f) x (φ k)
    decide (φ c ^ 17 - x ^ 3 ∈ choices) &&
      decide (quick (quick A) * v = quick z * A)

lemma passes (φ : G →+* M) (a b c k : G) (V : Cb e f) (Y : Cb (φ e) (φ f))
    (he : a^3+b^5=c^17)
    (eqn : obj (φ e) (φ f) (φ a) (φ k) = lift e f φ V * Y^5)
    (hr : red (φ e) * red (φ f) = 0 → φ k = 0 ∧ IsUnit (φ a)) :
    test φ c k V = true := by
  simp only [test,quickPow]
  split
  next h =>
    obtain ⟨hk,ha⟩ := hr h
    rw [hk] at eqn
    simp only [obj,neg_zero] at eqn
    exact decide_eq_true (ramTest _ _ _ ha eqn h)
  next h =>
    have H := localTest _ _ _ eqn h
    apply List.any_eq_true.mpr
    refine ⟨(φ a : Fin 25),List.mem_finRange _,?_⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true (reduce5 φ a b c he),decide_eq_true ?_⟩
    rw [← pow_mul, ← pow_mul]
    exact H

end Cb

namespace Cb

variable {R : Type} [CommRing R] {e f : R}
def good (e f : R) : Prop :=
  ∀ (X : Cb e f) (b : R), IsUnit b → X^5 = base e f b → ∃ z, X = base e f z

lemma compare (H : good e f) (X Y V : Cb e f) (a b : R)
    (ha : IsUnit a) (hb : IsUnit b)
    (h : V*X^5 = base e f a) (h' : V*Y^5 = base e f b) :
    ∃ z, X = Y * base e f z := by
  obtain ⟨s,hs⟩ := isUnit_iff_exists_inv.mp hb
  let B := base e f
  let W := V * Y^4 * B s
  have hw : Y*W = 1 := by
    calc
      _ = V*Y^5*B s := by unfold W; ring
      _ = 1 := by rw [h',← map_mul,hs,map_one]
  have eq : (X*W)^5 = B (a*s) := by
    have v : V*B s = W^5 := by
      calc
        _ = V * B s * (Y*W)^5 := by rw [hw,one_pow,mul_one]
        _ = V*Y^5*B s*W^5 := by ring
        _ = _ := by rw [h',← map_mul,hs,map_one,one_mul]
    rw [mul_pow,← v,← mul_assoc,mul_comm (X^5),h,map_mul]
  obtain ⟨z,hz⟩ := H _ _ (ha.mul (isUnit_iff_exists_inv.mpr ⟨b,(mul_comm _ _).trans hs⟩)) eq
  exact ⟨z,by rw [← hz, mul_left_comm, hw,mul_one]⟩

lemma oddGood {p n j : ℕ} (hp : p.Prime) (hp' : 3 ≤ p) (hn : p^(n+1)=5*j+1)
    {t : R} (ht : t ∣ (p:R)) (hz : t^(n+1)=0) (hd : t ∣ e*f) : good e f := by
  intro X b hb h5
  let B := base e f
  have ht' : B t ∣ (p : Cb e f) := by simpa using map_dvd B ht
  have h' := increase hp _ ht' _ _ (ramPower X hp hp' ht hd) n
  rw [← map_pow,hz,map_zero,zero_dvd_iff,sub_eq_zero,← pow_mul,← pow_mul,
    ← pow_succ',hn,pow_succ,(show X^(5*j)=(X^5)^j from pow_mul _ _ _),h5] at h'
  obtain ⟨s,hs⟩ := isUnit_iff_exists_inv.mp (hb.pow j)
  refine ⟨s * X.x^(5*j+1),?_⟩
  rw [map_mul,map_pow,← h',← mul_assoc,← map_pow,← map_mul,mul_comm s,hs,map_one,one_mul]

def pi : G := ⟨1,1⟩
def parity : G →+* ZMod 2 := Zsqrtd.lift (d := -1) ⟨1, by decide⟩

lemma parityZero (x : G) : parity x = 0 ↔ pi ∣ x := by
  have h : parity x = ((x.re + x.im : ℤ) : ZMod 2) := by
    change (x.re : ZMod 2) + x.im*1 = _
    rw [mul_one,Int.cast_add]
  constructor
  · intro hx
    rw [h,ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    obtain ⟨a,ha⟩ := hx
    refine ⟨⟨a,x.im-a⟩,?_⟩
    apply Zsqrtd.ext <;> simp [pi]; omega
  · rintro ⟨y,rfl⟩
    rw [map_mul,show parity pi = 0 by decide,zero_mul]

abbrev Q (m : G) := G ⧸ Ideal.span ({m} : Set G)
def proj (m : G) : G →+* Q m := Ideal.Quotient.mk _
lemma pzero (m x : G) : proj m x = 0 ↔ m ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

lemma punit {m x : G} (h : IsCoprime x m) : IsUnit (proj m x) := by
  have ht := h.map (proj m)
  rw [(pzero m m).mpr dvd_rfl,isCoprime_zero_right] at ht
  exact ht

lemma evenGood {m : G} (hm : pi ∣ m) (hz : m ∣ pi^41) (e f : Q m) : good e f := by
  intro X b hb h5
  let r : Q m →+* ZMod 2 := Ideal.Quotient.lift _ parity (by
    intro x hx
    exact (parityZero x).mpr (hm.trans (Ideal.mem_span_singleton.mp hx)))
  have ker (x : Q m) (hx : r x = 0) : proj m pi ∣ x := by
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact map_dvd (proj m) ((parityZero y).mp hx)
  have step : ∀ d g x y z : ZMod 2, (⟨x,y,z⟩ : Cb d g)^5=1 → y=0 ∧ z=0 := by decide
  have he := congrArg (lift e f r) h5
  rw [map_pow] at he
  have he' : (⟨r X.x,r X.y,r X.z⟩ : Cb (r e) (r f))^5=1 := by
    have h1 : r b = 1 := (by decide : ∀ w : ZMod 2, w ≠ 0 → w=1) _ (hb.map r).ne_zero
    change (lift e f r X)^5=1
    rw [he]
    change (⟨r b,r 0,r 0⟩ : Cb (r e) (r f))=1
    rw [h1,map_zero]; rfl
  obtain ⟨hy,hz'⟩ := step _ _ _ _ _ he'
  obtain ⟨u,hu⟩ := ker _ hy
  obtain ⟨v,hv⟩ := ker _ hz'
  apply scalarLift (n:=40) (j:=219902325555) Nat.prime_two (by decide)
    (t:=proj m pi) (by simpa only [map_ofNat,Nat.cast_ofNat] using map_dvd (proj m) (show pi ∣ (2:G) from
      ⟨⟨1,-1⟩,by decide⟩)) (by rw [← map_pow];exact (pzero _ _).mpr hz) X X.x b hb _ h5
  refine ⟨⟨0,u,v⟩,?_⟩
  change X - (⟨X.x,0,0⟩ : Cb e f) = (⟨proj m pi,0,0⟩ : Cb e f)*⟨0,u,v⟩
  apply Cb.eq <;> simp [sub_eq_add_neg,opp,plus,times,hu,hv]

end Cb

namespace Cb

section
variable {R S : Type} [CommRing R] [CommRing S] {e f : R}
lemma liftBase (φ : R →+* S) (x : R) :
    lift e f φ (base e f x) = base (φ e) (φ f) (φ x) := by
  change (⟨φ x,φ 0,φ 0⟩ : Cb (φ e) (φ f)) = ⟨φ x,0,0⟩
  rw [map_zero]

lemma down (φ : R →+* S) (hg : good (φ e) (φ f))
    (X : Cb e f) (a : R) (ha : IsUnit a) (he : X^5 = base e f a) :
    φ X.y = 0 ∧ φ X.z = 0 := by
  have hl := congrArg (lift e f φ) he
  rw [map_pow,liftBase] at hl
  obtain ⟨z,hz⟩ := hg _ _ (ha.map φ) hl
  exact ⟨congrArg Cb.y hz,congrArg Cb.z hz⟩
end

variable {m r s e f : G}
def ok (m e f : G) := good (proj m e) (proj m f)

lemma combine (hm : m=r*s) (hrs : IsCoprime r s) (hr : ok r e f) (hs : ok s e f) :
    ok m e f := by
  intro X a ha he
  have aux (d : G) (hd : d ∣ m) (h : ok d e f) :
      ∀ y : G, proj m y = X.y ∨ proj m y = X.z → d ∣ y := by
    let φ : Q m →+* Q d := Ideal.Quotient.lift _ (proj d) (by
      intro y hy
      exact (pzero _ _).mpr (hd.trans (Ideal.mem_span_singleton.mp hy)))
    have hf : good (φ (proj m e)) (φ (proj m f)) := h
    obtain ⟨hy,hz⟩ := down φ hf X a ha he
    intro y h'
    apply (pzero _ _).mp
    change φ (proj m y) = 0
    rcases h' with h'|h'
    · rwa [h']
    · rwa [h']
  have elim (x : Q m) (hx : x=X.y ∨ x=X.z) : x=0 := by
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    apply (pzero _ _).mpr
    have h1 := aux r (by rw [hm]; exact dvd_mul_right _ _) hr y hx
    have h2 := aux s (by rw [hm]; exact dvd_mul_left _ _) hs y hx
    rw [hm]
    exact hrs.mul_dvd h1 h2
  exact ⟨X.x,Cb.eq rfl (elim _ (.inl rfl)) (elim _ (.inr rfl))⟩

lemma oddOk {p n j : ℕ} (hp : p.Prime) (hp' : 3 ≤ p) (hn : p^(n+1)=5*j+1)
    (t : G) (ht : t ∣ (p:G)) (hz : m ∣ t^(n+1)) (hd : t ∣ e*f) : ok m e f := by
  apply oddGood hp hp' hn (t:=proj m t)
  · rw [← map_natCast (proj m)]
    exact map_dvd _ ht
  · rw [← map_pow]
    exact (pzero _ _).mpr hz
  · rw [← map_mul]
    exact map_dvd _ hd

def asVec (X : Cb e f) : Vec := ⟨X.x,X.y,X.z⟩

lemma getLine (H : ok m e f) (X Y V : Cb e f) (a b : G)
    (ha : IsCoprime a m) (hb : IsCoprime b m)
    (h : lift e f (proj m) (V*X^5) = base _ _ (proj m a))
    (h' : lift e f (proj m) (V*Y^5) = base _ _ (proj m b)) :
    onLine m (asVec Y) (asVec X) := by
  rw [map_mul,map_pow] at h h'
  obtain ⟨z,hz⟩ := compare H _ _ _ _ _ (punit ha) (punit hb) h h'
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective z
  change (⟨proj m X.x,proj m X.y,proj m X.z⟩ : Cb (proj m e) (proj m f)) =
    ⟨proj m Y.x,proj m Y.y,proj m Y.z⟩ * ⟨proj m t,0,0⟩ at hz
  have hx := congrArg Cb.x hz
  have hy := congrArg Cb.y hz
  have hw := congrArg Cb.z hz
  simp only [times,mul_zero,add_zero,zero_add] at hx hy hw
  refine ⟨t,?_⟩
  simp only [asVec,← pzero,map_sub,map_mul,hx,hy,hw,sub_self,and_self]

end Cb

namespace Cb
variable {e f : G}
lemma sqG (z : G) : ‖(z:ℂ)‖^2 = (z.norm : ℝ) := by
  rw [GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq]

lemma rootBound {B : ℤ} (hB : 0 ≤ B) {z : ℂ} {g : G} (h : z^3 = (g:ℂ))
    (hg : 1 ≤ g.norm ∧ g.norm ≤ B^6) : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ (B : ℝ) := by
  have eq : ‖z‖^6=(g.norm:ℝ) := by
    rw [show 6=3*2 by decide,pow_mul,← norm_pow,h,sqG]
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (norm_nonneg z)
    rw [eq,one_pow]
    exact_mod_cast hg.1
  · apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (by exact_mod_cast hB)
    rw [eq]
    exact_mod_cast hg.2

def weight (x : Cb e f) : ℤ := 3*(x.x.norm + 169*x.y.norm + 25*x.z.norm)
lemma wtBound (X : Cb e f) {u v : ℂ} (h : ‖u‖ ≤ 13) (g : ‖v‖ ≤ 5) :
    ‖val (asVec X) u v‖^2 ≤ (weight X : ℝ) := by
  let x := (X.x : ℂ)
  let y := (X.y : ℂ)
  let z := (X.z : ℂ)
  have a : ‖x+y*u+z*v‖ ≤ ‖x‖+‖y‖*13+‖z‖*5 := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (le_refl _) ?_)) ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left g (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) a 2).trans ?_
  unfold weight
  push_cast
  rw [← sqG,← sqG,← sqG]
  dsimp [x,y,z]
  nlinarith only [sq_nonneg (‖(X.x:ℂ)‖-13*‖(X.y:ℂ)‖),
    sq_nonneg (‖(X.x:ℂ)‖-5*‖(X.z:ℂ)‖),sq_nonneg (13*‖(X.y:ℂ)‖-5*‖(X.z:ℂ)‖)]

def fit (V : Cb e f) (d : G) (B : ℤ) :=
  0 < B ∧ d.norm^5 * 12000000000000^2 * weight (adj V) < (nm V).norm * B^10

lemma natAbsBound (d z : G) (x y w : ℂ) (H : (z:ℂ)*x^5=(d:ℂ)^5*y*w) :
    (z.norm:ℝ) * ‖x‖^10 = (d.norm:ℝ)^5 * ‖y‖^2 * ‖w‖^2 := by
  have q := congrArg (fun a : ℂ => ‖a‖^2) H
  simp only [norm_mul,norm_pow,mul_pow] at q
  rw [← sqG,← sqG,(show ‖x‖^10=(‖x‖^5)^2 from pow_mul _ 5 2),
    ← pow_mul (‖(d:ℂ)‖),Nat.mul_comm 2 5,pow_mul (‖(d:ℂ)‖)]
  exact q

set_option maxHeartbeats 500000 in
lemma boundEval (X V : Cb e f) (a k d : G) (B : ℤ)
    (he : V*X^5 = base e f d^5 * obj e f a k) (h : fit V d B)
    (u v : ℂ) (hu : ‖u‖ ≤ 13) (hv : ‖v‖ ≤ 5)
    (h1 : u*u=(f:ℂ)*v) (h2 : u*v=(e:ℂ)*f) (h3 : v*v=(e:ℂ)*u)
    (ha : ‖(a:ℂ)‖ < 11000000000000) (hk : ‖(k:ℂ)‖ < 10000000000) :
    ‖val (asVec X) u v‖ < (B : ℝ) := by
  let F := evalAt (e:=e) (f:=f) GaussianInt.toComplex u v h1 h2 h3
  have H : base e f (nm V)*X^5 = base e f d^5 * obj e f a k * adj V := by
    rw [← he,← adj_id]
    ring
  have q := congrArg F H
  have sc (x : G) : F (base e f x) = (x : ℂ) := by
    change (x:ℂ) + GaussianInt.toComplex 0 * u + GaussianInt.toComplex 0*v = _
    simp
  rw [map_mul,sc,map_pow,map_mul,map_mul,map_pow,sc] at q
  have q' := natAbsBound d (nm V) (F X) (F (obj e f a k)) (F (adj V)) q
  have ho : ‖F (obj e f a k)‖ ≤ 12000000000000 := by
    change ‖(a:ℂ)+ GaussianInt.toComplex (-k) * u+GaussianInt.toComplex 0 * v‖ ≤ _
    rw [map_neg,map_zero,zero_mul,add_zero]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_neg]
    nlinarith only [ha,mul_le_mul hk.le hu (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 10000000000)]
  have hb : (0:ℝ) ≤ B := by exact_mod_cast h.1.le
  have hh : (d.norm:ℝ)^5 * 12000000000000^2 * (weight (adj V):ℝ) <
      ((nm V).norm:ℝ) * (B:ℝ)^10 := by exact_mod_cast h.2
  have hp : (0:ℝ) ≤ d.norm := by exact_mod_cast GaussianInt.norm_nonneg d
  have hs : (0:ℝ) ≤ (nm V).norm := by exact_mod_cast GaussianInt.norm_nonneg _
  change ‖F X‖ < _
  apply lt_of_pow_lt_pow_left₀ 10 hb
  by_contra! hn
  apply hh.not_ge
  refine (mul_le_mul_of_nonneg_left hn hs).trans ?_
  rw [q']
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ho 2)
    (pow_nonneg hp _)) (wtBound (adj V) hu hv) (sq_nonneg _) (by positivity)

end Cb

namespace Cb

variable {e f : G}

def Shape (e f : G) : Prop :=
  1 ≤ (e*f^2).norm ∧ (e*f^2).norm ≤ 13^6 ∧
  1 ≤ (f*e^2).norm ∧ (f*e^2).norm ≤ 5^6 ∧ f ≠ 0

set_option maxHeartbeats 2000000 in
lemma evalSize (X V : Cb e f) (a k d : G) (B : ℤ)
    (he : V*X^5 = base e f d^5 * obj e f a k) (h : fit V d B)
    (shape : Shape e f) (ha : ‖(a:ℂ)‖ < 11000000000000)
    (hk : ‖(k:ℂ)‖ < 10000000000) : small B (asVec X) := by
  obtain ⟨a1,a2,a3,a4,hf⟩ := shape
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq ((e*f^2:G):ℂ) (by decide : 0 < 3)
  let v := u^2/(f:ℂ)
  have hfn : (f:ℂ) ≠ 0 := mt GaussianInt.toComplex_eq_zero.mp hf
  have h0 : u^3 = (e:ℂ)*f^2 := by
    rw [hu,GaussianInt.toComplex_mul,map_pow]
  have h1 : u*u=(f:ℂ)*v := by unfold v; field_simp
  have h2 : u*v=(e:ℂ)*f := by unfold v; field_simp; linear_combination h0
  have h3 : v*v=(e:ℂ)*u := by unfold v; field_simp; linear_combination u*h0
  have hv : v^3 = ((f*e^2:G):ℂ) := by
    rw [GaussianInt.toComplex_mul,map_pow,pow_succ,sq,h3,mul_assoc,h2]
    ring
  obtain ⟨ulo,uhi⟩ := rootBound (B:=13) (by decide) hu ⟨a1,a2⟩
  obtain ⟨vlo,vhi⟩ := rootBound (B:=5) (by decide) hv ⟨a3,a4⟩
  let r := Complex.exp (2*Real.pi*Complex.I/3)
  have hr : IsPrimitiveRoot r 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hr1 : r^2+r+1=0 := by
    apply (mul_eq_zero.mp (show (r^2+r+1)*(r-1) = 0 by
      linear_combination hr.pow_eq_one)).resolve_right
    exact sub_ne_zero.mpr (hr.ne_one (by decide))
  have hr2 : ‖r‖=1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : (3:ℕ) ≠ 0)).mp
    rw [← norm_pow,hr.pow_eq_one,norm_one,one_pow]
  have H := boundEval X V a k d B he h
  apply fourier _ u v r _ ulo vlo hr1 hr2 (H _ _ uhi vhi h1 h2 h3 ha hk)
  · apply H _ _ _ _ _ _ _ ha hk
    · simpa [norm_mul,hr2] using uhi
    · simpa [norm_mul,norm_pow,hr2] using vhi
    · linear_combination r^2*h1
    · linear_combination (u*v)*hr.pow_eq_one + h2
    · linear_combination r*v^2*hr.pow_eq_one + r*h3
  · apply H _ _ _ _ _ _ _ ha hk
    · simpa [norm_mul,norm_pow,hr2] using uhi
    · simpa [norm_mul,hr2] using vhi
    · linear_combination r*u^2*hr.pow_eq_one + r*h1
    · linear_combination (u*v)*hr.pow_eq_one + h2
    · linear_combination r^2*h3

end Cb

namespace Cb

variable {e f : G}

def Reject (c k d : G) (V : Cb e f) :=
  ∀ (a : G) (X : Cb e f), IsCoprime a c → ‖(a:ℂ)‖ < 11000000000000 →
    V*X^5 = base e f d^5 * obj e f a k → False

lemma reject (c k d m : G) (V Y : Cb e f) (B : ℤ)
    (shape : Shape e f) (hk : k.norm < 10000000000^2) (hk' : k ≠ 0)
    (hd : d ≠ 0) (hc : m ∣ c^20) (hm : m ∣ k) (ho : ok m e f)
    (hc' : IsCoprime d m) (hb : IsCoprime (V*Y^5).x m)
    (hy : m ∣ (V*Y^5).y) (hz : m ∣ (V*Y^5).z)
    (hV : Y.y = 0 → V.y = 0) (hf : fit V d B)
    (cut : excluded m (asVec Y) B) : Reject c k d V := by
  intro a X ha hsize he
  have hw : ‖(k:ℂ)‖ < 10000000000 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [sqG]
    exact_mod_cast hk
  have hX := evalSize X V a k d B he hf shape hsize hw
  have hx : lift e f (proj m) (V*X^5) = base _ _ (proj m (d^5 * a)) := by
    rw [he,map_mul,map_pow,liftBase,map_mul (proj m),map_pow,map_mul (base _ _),
      map_pow]
    congr 1
    change (⟨proj m a,proj m (-k),proj m 0⟩ : Cb (proj m e) (proj m f)) = ⟨proj m a,0,0⟩
    rw [map_neg,map_zero,(pzero _ _).mpr hm,neg_zero]
  have hY : lift e f (proj m) (V*Y^5) = base _ _ (proj m (V*Y^5).x) := by
    apply Cb.eq
    · rfl
    · exact (pzero _ _).mpr hy
    · exact (pzero _ _).mpr hz
  have h1 : IsCoprime (d^5*a) m := IsCoprime.mul_left hc'.pow_left
    (ha.pow_right.of_isCoprime_of_dvd_right hc)
  obtain ⟨h2,h3,h4⟩ := cut _ hX (getLine ho _ _ _ _ _ h1 hb hx hY)
  change X.y=0 at h2
  change X.z=0 at h3
  have ex : X = base e f X.x := Cb.eq rfl h2 h3
  have hh := congrArg Cb.y he
  rw [ex,← map_pow,← map_pow] at hh
  change (V * (⟨X.x^5,0,0⟩ : Cb e f)).y =
    ((⟨d^5,0,0⟩ : Cb e f) * ⟨a,-k,0⟩).y at hh
  have nz : d^5 * -k ≠ 0 := mul_ne_zero (pow_ne_zero _ hd) (neg_ne_zero.mpr hk')
  apply nz
  simp only [times,zero_mul,mul_zero,zero_add,add_zero] at hh
  rw [← hh]
  rcases h4 with h4|h4
  · change X.x=0 at h4
    simp [h4]
  · rw [hV h4,zero_mul]
end Cb

namespace Cb

variable {e f : G}
def ready (φ : G →+* M) (c k d e f : G) : Prop :=
  red (φ d) ≠ 0 ∧ (red (φ e)*red (φ f) = 0 → φ k=0 ∧ red (φ c) = 0)

lemma redunit (z : M) (h : red z ≠ 0) : IsUnit z :=
  isUnit_iff_exists_inv.mpr ((by decide : ∀ x : M, red x ≠ 0 → ∃ y, x*y=1) z h)

lemma select (φ : G →+* M) (a b c k d : G) (V X : Cb e f)
    (h : ready φ c k d e f) (ha : IsCoprime a c) (he : a^3+b^5=c^17)
    (hf : V*X^5 = base e f d^5 * obj e f a k) : test φ c k V = true := by
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp (redunit _ h.1)
  let F := lift e f φ
  let B := base (φ e) (φ f)
  apply passes φ a b c k V (F X * B y) he
  · have hh := congrArg F hf
    rw [map_mul,map_pow,map_mul,map_pow,liftBase] at hh
    have key : F (obj e f a k) = obj (φ e) (φ f) (φ a) (φ k) := by
      change (⟨φ a,φ (-k),φ 0⟩ : Cb (φ e) (φ f)) = ⟨φ a,-φ k,0⟩
      rw [map_neg,map_zero]
    rw [key] at hh
    change F V * F X^5 = B (φ d)^5 * obj (φ e) (φ f) (φ a) (φ k) at hh
    change _ = F V * (F X * B y)^5
    rw [mul_pow,← mul_assoc,hh,mul_right_comm,← mul_pow,← map_mul,hy,map_one,one_pow,one_mul]
  · intro h0
    obtain ⟨hk,hc⟩ := h.2 h0
    have ht := (ha.map φ).map red
    rw [hc,isCoprime_zero_right] at ht
    refine ⟨hk,redunit _ ?_⟩
    obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp ht
    intro hzero
    rw [hzero,zero_mul] at hw
    exact (by decide : (0 : ZMod 5) ≠ 1) hw

end Cb

namespace Cb
variable {e f : G} {K : Type} [Field K] [NumberField K]
structure Setup (φ : Cb e f →+* 𝓞 K) : Prop where
  inj : Function.Injective φ
  index3 : ∀ x, ∃ X, φ X = 3*x
  rank2 : rank K = 2
  tors : Function.Injective (fun z : torsion K => z^5)
  class5 : Nat.Coprime 5 (Fintype.card (ClassGroup (𝓞 K)))

end Cb

namespace Cb

def FieldOK (e f : G) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : Cb e f →+* 𝓞 K), Setup φ

end Cb

namespace Cb
lemma prime3 : Prime (3 : G) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 3).mpr rfl

def multiple (n : ℤ) (x : G) := n ∣ x.re ∧ n ∣ x.im
lemma mult (n : ℤ) (x : G) : (n : G) ∣ x ↔ multiple n x := by
  constructor
  · rintro ⟨⟨r,s⟩,rfl⟩
    rw [Zsqrtd.smul_val]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
  · rintro ⟨⟨r,hr⟩,⟨s,hs⟩⟩
    exact ⟨⟨r,s⟩,by rw [Zsqrtd.smul_val]; exact Zsqrtd.ext hr hs⟩

lemma mod3 (a b c r : G) (he : a^3+b^5=c^17) (hb : 3 ∣ b)
    (hr : multiple 3 (c^17-r^3)) : ∃ t, a=r+3*t := by
  have q : (3:G) ∣ c^17-r^3 := by simpa using (mult _ _).mpr hr
  rw [← he,add_sub_right_comm] at q
  have qb := dvd_pow hb (by decide : (5:ℕ) ≠ 0)
  have h0 := (dvd_add_left qb).mp q
  have H : (3:G) ∣ (a-r)^3 := by
    rw [show (a-r)^3=a^3-r^3+3*(a*r^2-a^2*r) by ring]
    exact dvd_add h0 (dvd_mul_right _ _)
  obtain ⟨t,ht⟩ := prime3.dvd_of_dvd_pow H
  exact ⟨t,by rw [← ht]; ring⟩

lemma skip3 (a b c r : G) (he : a^3+b^5=c^17)
    (hr : multiple 3 (c^17-r^3)) (h : ¬multiple 9 (c^17-r^3)) : IsCoprime b 3 := by
  apply IsCoprime.symm
  apply prime3.coprime_iff_not_dvd.mpr
  intro hb
  obtain ⟨t,rfl⟩ := mod3 _ _ _ _ he hb hr
  obtain ⟨z,rfl⟩ := hb
  apply h
  apply (mult _ _).mp
  rw [← he]
  norm_num
  exact ⟨r^2*t+3*r*t^2+3*t^3+27*z^5,by ring⟩

variable {e f : G} {K : Type} [Field K] [NumberField K]

end Cb
namespace Cb
variable {e f : G} {K : Type} [Field K] [NumberField K]

lemma adjProd (A B : Cb e f) : adj (A*B)=adj A * adj B := by
  apply Cb.eq <;> simp only [adj,times] <;> ring

def quad (x : Cb e f) := x.x^2-e*f*x.y*x.z

lemma adjQuad (A : Cb e f) :
    adj A = A^2 - base e f (3*A.x)*A + base e f (3*quad A) := by
  have q (x : G) : base e f x = ⟨x,0,0⟩ := rfl
  apply Cb.eq <;> simp only [adj,quad,q,sub_eq_add_neg,opp,plus,times,sq] <;> ring

end Cb


namespace Cb
noncomputable section
variable {R : Type} [CommRing R] {e f : R}

abbrev alg (e f : R) : Algebra R (Cb e f) := (base e f).toAlgebra
local instance : Algebra R (Cb e f) := alg e f

def coord (e f : R) : Cb e f ≃ₗ[R] (Fin 3 → R) where
  toFun X := ![X.x,X.y,X.z]
  invFun v := ⟨v 0,v 1,v 2⟩
  left_inv _ := rfl
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' r x := by
    let t := (⟨r,0,0⟩:Cb e f)*x
    change ![t.x,t.y,t.z] = r • ![x.x,x.y,x.z]
    funext i
    fin_cases i <;> simp [t,times]

def basis (e f : R) := Module.Basis.ofEquivFun (coord e f)

lemma mat (X : Cb e f) : Algebra.leftMulMatrix (basis e f) X =
    !![X.x,e*f*X.z,e*f*X.y; X.y,X.x,e*X.z; X.z,f*X.y,X.x] := by
  rw [Algebra.leftMulMatrix_apply]
  ext i j
  rw [LinearMap.toMatrix_apply]
  unfold basis
  rw [Module.Basis.ofEquivFun_repr_apply]
  have h (i : Fin 3) : Module.Basis.ofEquivFun (coord e f) i =
      (coord e f).symm (Pi.single i 1) := by
    apply (coord e f).injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    rw [← Module.Basis.ofEquivFun_repr_apply, Module.Basis.repr_self]
    simp [Finsupp.single_apply,Pi.single_apply,eq_comm]
  have c (x : Cb e f) : coord e f x = ![x.x,x.y,x.z] := rfl
  have d (w : Fin 3 → R) : (coord e f).symm w = ⟨w 0,w 1,w 2⟩ := rfl
  rw [h,c,d]
  fin_cases i <;> fin_cases j <;> simp [times]

lemma traceCb (X : Cb e f) : Algebra.trace R _ X = 3*X.x := by
  rw [Algebra.trace_eq_matrix_trace (basis e f),mat,Matrix.trace_fin_three]
  simp
  ring

lemma normCb (X : Cb e f) : Algebra.norm R X = nm X := by
  rw [Algebra.norm_eq_matrix_det (basis e f),mat,Matrix.det_fin_three]
  simp [nm]
  ring

lemma adjAdj (X : Cb e f) : adj (adj X) = base e f (nm X) * X := by
  change _ = (⟨nm X,0,0⟩ : Cb e f)*X
  apply Cb.eq <;> simp only [adj,nm,times] <;> ring

lemma fieldOf {k : Type} [Field k] {p q : k} (nc : ∀ r : k, r^3 ≠ p*q^2) :
    IsField (Cb p q) := by
  have hn : p*q^2 ≠ 0 := by intro H; exact nc 0 (by rw [H]; ring)
  have hz (X : Cb p q) (h : adj X=0) : X=0 := by
    have h1 := congrArg Cb.x h
    have h2 := congrArg Cb.y h
    have h3 := congrArg Cb.z h
    simp only [adj,z0,sub_eq_zero] at h1 h2 h3
    have hy : X.y=0 := by
      by_contra hy
      apply nc (X.x / X.y)
      rw [div_pow,div_eq_iff (pow_ne_zero _ hy)]
      linear_combination X.x*h1 - p*q*X.y*h3
    rw [hy,mul_zero,zero_mul] at h1
    have hx := eq_zero_of_pow_eq_zero h1
    rw [hx,zero_mul] at h2
    have hw := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h2).resolve_left (left_ne_zero_of_mul hn))
    exact Cb.eq hx hy hw
  refine ⟨⟨0,1,fun h => zero_ne_one (congrArg Cb.x h : (0:k)=1)⟩, mul_comm,?_⟩
  intro X hX
  have H : nm X ≠ 0 := by
    intro hx
    exact hX (hz _ (hz _ (by rw [adjAdj,hx,map_zero,zero_mul])))
  exact ⟨adj X * base p q (nm X)⁻¹,by rw [← mul_assoc,adj_id,← map_mul,mul_inv_cancel₀ H,map_one]⟩

abbrev L := FractionRing G
def inc := algebraMap G L

lemma noncube {e f : G} (hs : Squarefree (e*f)) (h : (e*f^2).norm.natAbs < (e*f).norm.natAbs^3) : ∀ r : L, r^3 ≠ inc e*(inc f)^2 := by
  intro r hr
  have hi : IsIntegral G r := by
    apply IsIntegral.of_pow (by decide : 0 < 3)
    rw [hr,← map_pow,← map_mul]
    exact isIntegral_algebraMap
  obtain ⟨x,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  have h1 : x^3=e*f^2 := by
    apply IsFractionRing.injective G L
    rw [map_pow,map_mul,map_pow]
    exact hr
  have hx : (x^3).norm=x.norm^3 := map_pow Zsqrtd.normMonoidHom _ _
  rw [← h1,hx,Int.natAbs_pow] at h
  have hd : e*f ∣ x := (hs.dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp
    (by rw [h1,sq,← mul_assoc];exact dvd_mul_right _ _)
  obtain ⟨q,hq⟩ := hd
  have hn : q ≠ 0 := by intro hz;rw [hq,hz,mul_zero] at h1;exact (mul_ne_zero (left_ne_zero_of_mul hs.ne_zero) (pow_ne_zero 2 (right_ne_zero_of_mul hs.ne_zero))) (by simpa using h1.symm)
  exact h.not_ge (Nat.pow_le_pow_left (by rw [hq];exact GaussianInt.norm_le_norm_mul_left _ hn) _)

lemma clear {e f : G} (he : Squarefree e) (hf : Squarefree f) (hc : IsCoprime e f)
    (x y z n : G) (h : nm (⟨e*f*x,y,z⟩:Cb e f) = (e*f)^3*n) :
    e*f ∣ y ∧ e*f ∣ z := by
  have hp := mul_ne_zero he.ne_zero hf.ne_zero
  simp only [nm] at h
  have eq : f*y^3+e*z^3=e*f*(e*f*(n-x^3)+3*x*y*z) := by
    apply mul_left_cancel₀ hp
    linear_combination h
  have h1 : e ∣ f*y^3+e*z^3 := by rw [eq,mul_assoc]; exact dvd_mul_right _ _
  have h2 : f ∣ f*y^3+e*z^3 := by rw [eq,mul_comm e f,mul_assoc]; exact dvd_mul_right _ _
  obtain ⟨u,rfl⟩ := (he.dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp
    (hc.dvd_of_dvd_mul_left ((dvd_add_left (dvd_mul_right e _)).mp h1))
  obtain ⟨v,rfl⟩ := (hf.dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp
    (hc.symm.dvd_of_dvd_mul_left ((dvd_add_right (dvd_mul_right f _)).mp h2))
  have E : e^2*u^3+f^2*v^3=e*f*(n-x^3+3*x*u*v) := by
    apply mul_left_cancel₀ hp
    linear_combination eq
  have h3 : f ∣ e^2*u^3+f^2*v^3 := by rw [E,mul_comm e f,mul_assoc]; exact dvd_mul_right _ _
  have h4 : e ∣ e^2*u^3+f^2*v^3 := by rw [E,mul_assoc]; exact dvd_mul_right _ _
  have H := (hf.dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp
    (hc.symm.pow_right.dvd_of_dvd_mul_left ((dvd_add_left (dvd_mul_of_dvd_left (dvd_pow_self f (by decide : 2 ≠ 0)) _)).mp h3))
  have I := (he.dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp
    (hc.pow_right.dvd_of_dvd_mul_left ((dvd_add_right (dvd_mul_of_dvd_left (dvd_pow_self e (by decide : 2 ≠ 0)) _)).mp h4))
  exact ⟨mul_dvd_mul_left _ H,by rw [mul_comm e f]; exact mul_dvd_mul_left _ I⟩

def gcoord : G ≃ₗ[ℤ] ℤ × ℤ := AddEquiv.toIntLinearEquiv
  { toFun := fun x : G => (x.re,x.im)
    invFun := fun p => ⟨p.1,p.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl }

local instance : CharZero L := IsFractionRing.charZero G
lemma dimL : Module.finrank ℚ L = 2 := by
  let _ : Algebra ℤ L := Ring.toIntAlgebra L
  let _ : IsScalarTower ℤ ℚ L := by constructor; intro x y z; simp [Algebra.smul_def,mul_assoc]
  rw [IsFractionRing.finrank_eq ℤ ℚ G L, gcoord.finrank_eq]
  simp

variable {a b : G}
abbrev Ext (a b : G) := Cb (inc a) (inc b)
abbrev emb (a b : G) := lift a b inc

lemma embInt (x : Cb a b) : IsIntegral ℤ (emb a b x) := by
  let _ : Module.Finite ℤ G := Module.Finite.equiv gcoord.symm
  let _ : Module.Finite G (Cb a b) := Module.Finite.equiv (coord a b).symm
  let _ : Module.Finite ℤ (Cb a b) := Module.Finite.trans G (Cb a b)
  exact (IsIntegral.of_finite ℤ x).map_of_comp_eq (RingHom.id ℤ) (emb a b) (Subsingleton.elim _ _)

lemma embInj (a b : G) : Function.Injective (emb a b) := by
  intro x y h
  apply Cb.eq
  · exact IsFractionRing.injective G L (congrArg Cb.x h)
  · exact IsFractionRing.injective G L (congrArg Cb.y h)
  · exact IsFractionRing.injective G L (congrArg Cb.z h)

lemma pull (x : Ext a b) (ha : Squarefree a) (hb : Squarefree b)
    (hc : IsCoprime a b) (hn : IsIntegral G (nm x))
    (hx : IsIntegral G (3*x.x)) (hy : IsIntegral G (3*(inc a*inc b*x.y)))
    (hz : IsIntegral G (3*(inc a*inc b*x.z))) :
    ∃ X, emb a b X = 3*x := by
  obtain ⟨u,hu⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hx
  obtain ⟨v,hv⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hy
  obtain ⟨w,hw⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hz
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hn
  change inc u=_ at hu
  change inc v=_ at hv
  change inc w=_ at hw
  change inc n=_ at hn
  have emb0 : Function.Injective inc := IsFractionRing.injective G L
  have h : nm (⟨a*b*u,v,w⟩ : Cb a b)=(a*b)^3*(27*n) := by
    apply emb0
    simp only [nm,map_mul,map_add,map_sub,map_pow,map_ofNat,hu,hv,hw,hn]
    ring
  obtain ⟨⟨z,h1⟩,⟨t,h2⟩⟩ := clear ha hb hc _ _ _ _ h
  have hne : inc a * inc b ≠ 0 := by
    rw [← map_mul]
    exact (map_ne_zero_iff inc emb0).mpr (mul_ne_zero ha.ne_zero hb.ne_zero)
  rw [h1,map_mul,map_mul] at hv
  rw [h2,map_mul,map_mul] at hw
  have hv' : inc z=3*x.y := mul_left_cancel₀ hne (by rw [hv];ring)
  have hw' : inc t=3*x.z := mul_left_cancel₀ hne (by rw [hw];ring)
  refine ⟨⟨u,z,t⟩,?_⟩
  rw [← map_ofNat (base (inc a) (inc b)) 3]
  change (⟨inc u,inc z,inc t⟩ : Ext a b) = ⟨3,0,0⟩ * x
  apply Cb.eq <;> simp [times,hu,hv',hw']

section
variable {K : Type} [Field K] [NumberField K]

lemma noFifth (dim : Module.finrank ℚ K = 6) (u : (𝓞 K)ˣ) (hu : u^5=1) : u=1 := by
  by_contra ht
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := IsPrimitiveRoot.coe_coe_iff.mpr
    (IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hu ht))
  let z : K := algebraMap (𝓞 K) K u
  let S := IntermediateField.adjoin ℚ ({z} : Set K)
  have d : Module.finrank ℚ S = 4 := by
    unfold S
    rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ z),
      ← h.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat (by decide)),
      Polynomial.natDegree_cyclotomic,Nat.totient_prime (by decide)]
  have hm := Module.finrank_mul_finrank ℚ S K
  rw [dim,d] at hm
  omega

lemma rnk (dim : Module.finrank ℚ K = 6) (ψ : G →+* K) (hi : Function.Injective ψ) :
    rank K = 2 := by
  have hJ : IsPrimitiveRoot J 4 := by
    rw [IsPrimitiveRoot.iff (by decide)]
    exact ⟨by decide,by intro n hn ht; interval_cases n <;> decide⟩
  have h := InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt
    (by decide : 2 < 4) (hJ.map_of_injective hi)
  have r := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [dim,h] at r
  rw [rank,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,h]
  omega
end

def Required (a b : G) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (φ : Cb a b →+* 𝓞 K),
    Module.finrank ℚ K = 6 → Function.Injective φ → (∀ x, ∃ y, φ y=3*x) →
    Nat.Coprime 5 (Fintype.card (ClassGroup (𝓞 K)))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
lemma construct (h : (a*b^2).norm.natAbs < (a*b).norm.natAbs^3)
    (ha : Squarefree a) (hb : Squarefree b) (hc : IsCoprime a b)
    (need : Required a b) : FieldOK a b := by
  let _ : Field (Ext a b) := (fieldOf (noncube (squarefree_mul_iff.mpr ⟨hc.isRelPrime,ha,hb⟩) h)).toField
  let _ : CharZero (Ext a b) := ⟨by
    intro x y he
    have ht : (base (inc a) (inc b)) (x:L) = base _ _ (y:L) := by rw [map_natCast,map_natCast,he]
    exact Nat.cast_injective (R:=L) (congrArg Cb.x ht)⟩
  let _ : FiniteDimensional ℚ L := Module.finite_of_finrank_pos (by rw [dimL];decide)
  let _ : FiniteDimensional L (Ext a b) := Module.Finite.equiv (coord (inc a) (inc b)).symm
  let _ : NumberField L := ⟨⟩
  let _ : NumberField (Ext a b) := NumberField.of_module_finite L _
  have dim : Module.finrank ℚ (Ext a b) = 6 := by
    rw [← Module.finrank_mul_finrank ℚ L,dimL,Module.finrank_eq_card_basis (basis (inc a) (inc b))]
    rfl
  let φ : Cb a b →+* 𝓞 (Ext a b) :=
    (emb a b).codRestrict (integralClosure ℤ (Ext a b)) embInt
  have inj : Function.Injective φ := fun x y hxy => embInj _ _ (congrArg Subtype.val hxy)
  have index3 : ∀ x, ∃ y, φ y=3*x := by
    let _ : Algebra G (Ext a b) := ((base (inc a) (inc b)).comp inc).toAlgebra
    let _ : IsScalarTower G L (Ext a b) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    intro X
    let x : Ext a b := X.val
    have hx : IsIntegral ℤ x := X.property
    have hh : IsIntegral G x := hx.tower_top
    have hh' (z : Ext a b) (hz : IsIntegral ℤ z) : IsIntegral G (3*z.x) := by
      rw [← traceCb]
      exact Algebra.isIntegral_trace (L:=L) (R:=G) hz.tower_top
    have hN : IsIntegral G (nm x) := by
      rw [← normCb]
      exact Algebra.isIntegral_norm L hh
    have HY := hh' _ (hx.mul (embInt (a:=a) (b:=b) ⟨0,0,1⟩))
    have HZ := hh' _ (hx.mul (embInt (a:=a) (b:=b) ⟨0,1,0⟩))
    change IsIntegral G (3*(x*(⟨inc 0,inc 0,inc 1⟩ : Ext a b)).x) at HY
    change IsIntegral G (3*(x*(⟨inc 0,inc 1,inc 0⟩ : Ext a b)).x) at HZ
    simp only [map_zero,map_one,times,mul_zero,mul_one,zero_add,add_zero] at HY HZ
    obtain ⟨Y,hY⟩ := pull x ha hb hc hN (hh' x hx) HY HZ
    refine ⟨Y,Subtype.ext ?_⟩
    change emb a b Y = algebraMap (𝓞 (Ext a b)) (Ext a b) (3*X)
    rw [map_mul,map_ofNat]
    exact hY
  let ψ := (emb a b).comp (base a b)
  have ih : Function.Injective ψ := (embInj a b).comp (fun x y hxy => congrArg Cb.x hxy)
  refine ⟨Ext a b,_,_,φ,inj,index3,rnk dim ψ ih,?_,need _ φ dim inj index3⟩
  intro x y he
  apply Subtype.ext
  apply div_eq_one.mp
  apply noFifth dim
  have eq : (x : (𝓞 (Ext a b))ˣ)^5 = y.val^5 := congrArg Subtype.val he
  rw [div_pow,eq,div_self']

lemma sfPrime {x : G} (hx : x.norm.natAbs.Prime) : Squarefree x := by
  apply Irreducible.squarefree
  refine ⟨fun h => hx.ne_one (Zsqrtd.norm_eq_one_iff.mpr h),?_⟩
  intro a b he
  have h : x.norm.natAbs = a.norm.natAbs*b.norm.natAbs := by rw [he,Zsqrtd.norm_mul,Int.natAbs_mul]
  rw [← Zsqrtd.norm_eq_one_iff,← Zsqrtd.norm_eq_one_iff]
  rcases hx.eq_one_or_self_of_dvd a.norm.natAbs ⟨_,h⟩ with h1|h1
  · exact .inl h1
  · rw [h1] at h
    exact .inr (Nat.eq_of_mul_eq_mul_left hx.pos (by rw [← h,mul_one]))

lemma sfTwo {x : G} (y z : G) (he : x=y*z) (hc : IsCoprime y z)
    (hy : y.norm.natAbs.Prime) (hz : Squarefree z) : Squarefree x :=
  he.symm ▸ squarefree_mul_iff.mpr ⟨hc.isRelPrime,sfPrime hy,hz⟩

lemma sfSeven : Squarefree (⟨7,0⟩ : G) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ((GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 7).mpr (by decide)).squarefree

end
end Cb

namespace Cb
noncomputable section
open Module Matrix

variable {e f : G} {K : Type} [Field K] [NumberField K]
local instance : Algebra G (Cb e f) := alg e f
local instance : Module.Finite ℤ G := Module.Finite.equiv gcoord.symm
local instance : Module.Free ℤ G := Module.Free.of_equiv gcoord.symm
local instance : Module.Finite G (Cb e f) := Module.Finite.equiv (coord e f).symm
local instance : Module.Free G (Cb e f) := Module.Free.of_equiv (coord e f).symm
local instance : Module.Finite ℤ (Cb e f) := Module.Finite.trans G _
local instance : Module.Free ℤ (Cb e f) := Module.Free.trans (R:=ℤ) (S:=G) (M:=Cb e f)

def gp : G ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun z := ![z.re,z.im]
  invFun v := ⟨v 0,v 1⟩
  left_inv _ := rfl
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' _ _ := by funext i; fin_cases i <;> rfl
  map_smul' r z := by
    funext i
    fin_cases i <;> simp

lemma gmat (x : G) : Algebra.leftMulMatrix (Basis.ofEquivFun gp) x =
    !![x.re,-x.im;x.im,x.re] := by
  rw [Algebra.leftMulMatrix_apply]
  ext i j
  rw [LinearMap.toMatrix_apply,Basis.ofEquivFun_repr_apply]
  have h (i : Fin 2) : Basis.ofEquivFun gp i = gp.symm (Pi.single i 1) := by
    apply gp.injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    rw [← Basis.ofEquivFun_repr_apply,Basis.repr_self]
    simp [Finsupp.single_apply,Pi.single_apply,eq_comm]
  have c (x : G) : gp x = ![x.re,x.im] := rfl
  have d (w : Fin 2 → ℤ) : gp.symm w = ⟨w 0,w 1⟩ := rfl
  rw [h,c,d]
  fin_cases i <;> fin_cases j <;> simp

lemma gtrace (z : G) : Algebra.trace ℤ G z = 2*z.re := by
  rw [Algebra.trace_eq_matrix_trace (Basis.ofEquivFun gp),gmat,Matrix.trace_fin_two]
  simp [two_mul]

lemma gnorm (z : G) : Algebra.norm ℤ z = z.norm := by
  rw [Algebra.norm_eq_matrix_det (Basis.ofEquivFun gp),gmat,Matrix.det_fin_two]
  simp [Zsqrtd.norm_def]

lemma ctr (z : Cb e f) : Algebra.trace ℤ _ z = 6*z.x.re := by
  rw [← Algebra.trace_trace (S:=G),traceCb,gtrace,show (3:G) = ⟨3,0⟩ by decide]
  simp
  ring

lemma cnm (z : Cb e f) : Algebra.norm ℤ z = (nm z).norm := by
  rw [← Algebra.norm_norm (S:=G),normCb,gnorm]

lemma transfer (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ)
    (hs : ∀ x, ∃ y, φ y=3*x) (hd : Module.finrank ℚ K = 6) (X : Cb e f) :
    Algebra.trace ℤ _ (φ X) = 6*X.x.re ∧ Algebra.norm ℤ (φ X) = (nm X).norm := by
  choose t ht using hs
  let T : 𝓞 K →ₗ[ℤ] Cb e f := AddMonoidHom.toIntLinearMap
    { toFun := t
      map_zero' := hi (by rw [ht,mul_zero,map_zero])
      map_add' := fun x y => hi (by rw [ht,map_add,ht,ht,mul_add]) }
  let P := φ.toIntAlgHom.toLinearMap
  let F := Algebra.lmul ℤ (Cb e f) X
  let H := Algebra.lmul ℤ (𝓞 K) (φ X)
  have eq1 : T.comp (P.comp F) = (3:ℤ) • F := by
    apply LinearMap.ext; intro x
    apply hi
    change φ (t (φ (X*x))) = φ ((3:ℤ) • (X*x))
    rw [ht,zsmul_eq_mul,map_mul φ (↑(3:ℤ)),map_intCast];norm_num
  have eq2 : (P.comp F).comp T = (3:ℤ) • H := by
    apply LinearMap.ext; intro x
    change φ (X*t x) = (3:ℤ) • (φ X*x)
    rw [map_mul,ht,zsmul_eq_mul];norm_num;ring
  rw [← ctr,← cnm,Algebra.trace_apply,Algebra.trace_apply,Algebra.norm_apply,Algebra.norm_apply]
  constructor
  · have v := LinearMap.trace_comp_comm' (P.comp F) T
    rw [eq1,eq2,map_smul,map_smul] at v
    change LinearMap.trace ℤ _ H = LinearMap.trace ℤ _ F
    simpa using v.symm
  · have r : finrank ℤ (Cb e f)=6 := by
      rw [← Module.finrank_mul_finrank ℤ G,gcoord.finrank_eq,Module.finrank_prod,
        Module.finrank_eq_card_basis (basis e f)]
      simp
    have s := (RingOfIntegers.rank K).trans hd
    let v := finBasisOfFinrankEq ℤ _ r
    let w := finBasisOfFinrankEq ℤ _ s
    have h := Matrix.det_mul_comm (LinearMap.toMatrix v w (P.comp F)) (LinearMap.toMatrix w v T)
    rw [← LinearMap.toMatrix_comp,← LinearMap.toMatrix_comp,LinearMap.det_toMatrix,
      LinearMap.det_toMatrix,eq1,eq2,LinearMap.det_smul,LinearMap.det_smul,r,s] at h
    exact mul_left_cancel₀ (by norm_num : (3:ℤ)^6 ≠ 0) h
abbrev Six := Fin 2 ⊕ (Fin 2 ⊕ Fin 2)
def gen (e f : G) : Six → Cb e f :=
  Sum.elim ![1,⟨J,0,0⟩] (Sum.elim ![⟨0,1,0⟩,⟨0,J,0⟩] ![⟨0,0,1⟩,⟨0,0,J⟩])
def block (z : G) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![6*z.re,-6*z.im; -6*z.im,-6*z.re]
def gram (z : G) : Matrix Six Six ℤ :=
  fromBlocks (block 1) 0 0 (fromBlocks 0 (block z) (block z) 0)

lemma gram_det (z : G) : (gram z).det.natAbs = (216*z.norm.natAbs)^2 := by
  let B := block z
  let M := fromBlocks 0 B B 0
  have hs : M.det^2=(B.det^2)^2 := by
    rw [sq,← det_mul]
    unfold M
    rw [fromBlocks_multiply]
    simp only [zero_mul,mul_zero,zero_add,add_zero,det_fromBlocks_zero₂₁,det_mul]
    ring
  have h : M.det.natAbs = B.det.natAbs^2 := by
    have ht := congrArg Int.natAbs hs
    rw [Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_pow] at ht
    exact (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp ht
  have hb (a : G) : (block a).det = -36 * a.norm := by
    rw [block,det_fin_two,Zsqrtd.norm_def]
    simp
    ring
  rw [gram,det_fromBlocks_zero₂₁,Int.natAbs_mul,h]
  unfold B
  rw [hb,hb,Int.natAbs_mul,Int.natAbs_mul,Zsqrtd.norm_one]
  norm_num
  ring

set_option maxHeartbeats 2500000 in
lemma disc_bound (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ)
    (hs : ∀ x, ∃ y, φ y=3*x) (hd : Module.finrank ℚ K = 6) (hn : e*f ≠ 0) :
    (discr K).natAbs ≤ (216*(e*f).norm.natAbs)^2 := by
  let v : Six → 𝓞 K := φ ∘ gen e f
  have H : Algebra.traceMatrix ℤ v = gram (e*f) := by
    ext i j
    rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply]
    unfold v
    simp only [Function.comp_apply,← map_mul,(transfer φ hi hs hd _).1]
    rcases i with i|i|i <;> rcases j with j|j|j <;> fin_cases i <;> fin_cases j <;>
      simp [gen,gram,block,z1,times,J] <;> ring
  let b := (finBasisOfFinrankEq ℤ (𝓞 K) ((RingOfIntegers.rank K).trans hd)).reindex
    (Fintype.equivFinOfCardEq (by decide : Fintype.card Six=6)).symm
  have hh := Algebra.discr_of_matrix_vecMul b (b.toMatrix v)
  rw [Basis.toMatrix_map_vecMul,NumberField.discr_eq_discr,Algebra.discr_def,H] at hh
  have dv : (discr K).natAbs ∣ (216*(e*f).norm.natAbs)^2 := by
    rw [← gram_det,Int.natAbs_dvd_natAbs,hh]
    exact dvd_mul_left _ _
  have hp : 0 < (e*f).norm.natAbs := Int.natAbs_pos.mpr (GaussianInt.norm_eq_zero.not.mpr hn)
  exact Nat.le_of_dvd (by positivity) dv

end
end Cb

namespace Cb
open NumberField Module
open scoped nonZeroDivisors

variable {e f : G} {K : Type} [Field K] [NumberField K]
lemma smallClass (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ)
    (hs : ∀ x, ∃ y, φ y=3*x) (hd : Module.finrank ℚ K = 6) (hn : e*f ≠ 0)
    (C : ClassGroup (𝓞 K)) :
    ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧
      Ideal.absNorm (I : Ideal (𝓞 K)) ≤ 7*(e*f).norm.natAbs := by
  obtain ⟨I,hi',h⟩ := exists_ideal_in_class_of_norm_le C
  refine ⟨I,hi',?_⟩
  have hJ : IsPrimitiveRoot J 4 := by
    rw [IsPrimitiveRoot.iff (by decide)]
    exact ⟨by decide,by intro n hn ht; interval_cases n <;> decide⟩
  let ψ := (algebraMap (𝓞 K) K).comp (φ.comp (base e f))
  have hiψ : Function.Injective ψ := (IsFractionRing.injective _ _).comp
    (hi.comp (fun x y hxy => congrArg Cb.x hxy))
  have hr := InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt
    (by decide : 2 < 4) (hJ.map_of_injective hiψ)
  have hdim := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [hr,hd] at hdim
  rw [hd,show InfinitePlace.nrComplexPlaces K = 3 by omega] at h
  let d := (e*f).norm.natAbs
  have hD : Real.sqrt |(discr K:ℝ)| ≤ 216*d := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [← Int.cast_abs]
    have hh := disc_bound φ hi hs hd hn
    have hh' : |discr K| ≤ (216*(d:ℤ))^2 := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hh
    exact_mod_cast hh'
  have hp : (4/Real.pi)^3 ≤ (4/3.14 : ℝ)^3 :=
    pow_le_pow_left₀ (by positivity) (by gcongr; exact Real.pi_gt_d2.le) _
  have bound : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ 7*d := by
    refine h.trans ((mul_le_mul hp (mul_le_mul_of_nonneg_left hD (by positivity))
      (by positivity) (by positivity)).trans ?_)
    norm_num [Nat.factorial]
    linarith only [Nat.cast_nonneg (α:=ℝ) d]
  exact_mod_cast bound

def fifthClass (I : Ideal (𝓞 K)) : Prop :=
  ∀ h : I ∈ (Ideal (𝓞 K))⁰, ∃ x : ClassGroup (𝓞 K), x^5 = ClassGroup.mk0 ⟨I,h⟩

lemma fromSmall (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ)
    (hs : ∀ x, ∃ y, φ y=3*x) (hd : Module.finrank ℚ K = 6) (hn : e*f ≠ 0)
    (h : ∀ P : Ideal (𝓞 K), Prime P → Ideal.absNorm P ≤ 7*(e*f).norm.natAbs → fifthClass P) :
    Nat.Coprime 5 (Fintype.card (ClassGroup (𝓞 K))) := by
  let N := 7*(e*f).norm.natAbs
  have aux (I : Ideal (𝓞 K)) : Ideal.absNorm I ≤ N → fifthClass I := by
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => intro _ h0; exact (mem_nonZeroDivisors_iff_ne_zero.mp h0 rfl).elim
    | h₂ I hu =>
      rw [Ideal.isUnit_iff] at hu
      subst I
      intro _ hh
      have hh1 : (⟨⊤,hh⟩ : (Ideal (𝓞 K))⁰) = 1 := Subtype.ext Ideal.one_eq_top.symm
      exact ⟨1,by rw [one_pow,hh1,map_one]⟩
    | h₃ I P hI hP ih =>
      intro hN hh
      have i := mem_nonZeroDivisors_of_ne_zero hI
      have p := mem_nonZeroDivisors_of_ne_zero hP.ne_zero
      rw [map_mul] at hN
      obtain ⟨x,hx⟩ := h P hP (le_trans (Nat.le_mul_of_pos_right _
        (Ideal.absNorm_pos_of_nonZeroDivisors ⟨I,i⟩)) hN) p
      obtain ⟨y,hy⟩ := ih (le_trans (Nat.le_mul_of_pos_left _
        (Ideal.absNorm_pos_of_nonZeroDivisors ⟨P,p⟩)) hN) i
      exact ⟨x*y,by rw [mul_pow,hx,hy,← map_mul]; rfl⟩
  have sur : Function.Surjective (fun x : ClassGroup (𝓞 K) => x^5) := by
    intro C
    obtain ⟨I,rfl,hh⟩ := smallClass φ hi hs hd hn C
    exact aux I hh I.property
  have hin := (Finite.injective_iff_surjective).mpr sur
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr
  intro h5
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card 5 h5
  have he : x=1 := hin (by change x^5=1^5; rw [one_pow,← hx,pow_orderOf_eq_one])
  rw [he,orderOf_one] at hx
  contradiction
end Cb


namespace Cb
def Short (e f : G) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (φ : Cb e f →+* 𝓞 K),
    Module.finrank ℚ K = 6 → Function.Injective φ → (∀ x, ∃ y, φ y=3*x) →
    ∀ P : Ideal (𝓞 K), Prime P → Ideal.absNorm P ≤ 7*(e*f).norm.natAbs → fifthClass P
lemma lower {e f : G} (h : Short e f) (hne : e*f ≠ 0) : Required e f :=
  fun K _ _ φ hd hi hs => fromSmall φ hi hs hd hne (h K φ hd hi hs)

end Cb

namespace Cb
open Ideal
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K]
abbrev H (K : Type) [Field K] [NumberField K] :=
  Additive (ClassGroup (𝓞 K) ⧸ (powMonoidHom 5 : ClassGroup (𝓞 K) →* _).range)

def cl (I : Ideal (𝓞 K)) : H K := by
  classical
  exact if h : I ∈ (Ideal (𝓞 K))⁰ then
    Additive.ofMul (QuotientGroup.mk (ClassGroup.mk0 ⟨I,h⟩)) else 0

lemma cl_eq {I : Ideal (𝓞 K)} : cl I = 0 ↔ fifthClass I := by
  classical
  unfold cl fifthClass
  split
  next h =>
    change (QuotientGroup.mk (ClassGroup.mk0 ⟨I,h⟩) :
      (ClassGroup (𝓞 K) ⧸ (powMonoidHom 5 : ClassGroup (𝓞 K) →* _).range)) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff]
    exact ⟨fun hh _ => hh,fun hh => hh h⟩
  next h => exact iff_of_true rfl (fun i => (h i).elim)

lemma cl_mul {I J : Ideal (𝓞 K)} (h : I*J ≠ 0) : cl (I*J) = cl I + cl J := by
  classical
  have i := mem_nonZeroDivisors_of_ne_zero (left_ne_zero_of_mul h)
  have j := mem_nonZeroDivisors_of_ne_zero (right_ne_zero_of_mul h)
  unfold cl
  rw [dite_eq_left (mem_nonZeroDivisors_of_ne_zero h),dite_eq_left i,dite_eq_left j]
  rw [show (⟨I*J,_⟩ : (Ideal (𝓞 K))⁰) = ⟨I,i⟩ * ⟨J,j⟩ from rfl,map_mul]
  rfl
lemma cl_one (x : 𝓞 K) : cl (span {x}) = 0 := by
  rw [cl_eq]
  intro h
  exact ⟨1,by rw [one_pow]; exact ((ClassGroup.mk0_eq_one_iff h).mpr ⟨x,rfl⟩).symm⟩
lemma five (x : H K) : (5:ℕ) • x = 0 := by
  obtain ⟨x,rfl⟩ := Additive.ofMul.surjective x
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective x
  change (QuotientGroup.mk x : ClassGroup (𝓞 K) ⧸ (powMonoidHom 5 : ClassGroup (𝓞 K) →* _).range)^5=1
  rw [← QuotientGroup.mk_pow,QuotientGroup.eq_one_iff]
  exact ⟨x,rfl⟩

end
end Cb

namespace Cb
open Ideal
noncomputable section
variable {e f : G} {K : Type} [Field K] [NumberField K]

def pairI {R : Type} [CommRing R] (a b : R) : Ideal R := span {a} ⊔ span {b}
lemma firstI {R : Type} [CommRing R] (a b : R) : a ∈ pairI a b :=
  Ideal.mem_sup_left (mem_span_singleton_self a)
lemma secondI {R : Type} [CommRing R] (a b : R) : b ∈ pairI a b :=
  Ideal.mem_sup_right (mem_span_singleton_self b)

omit [NumberField K] in
lemma pairProd (a b c : 𝓞 K) (h : IsCoprime a b) :
    pairI (a*b) c = pairI a c * pairI b c := by
  have e : IsCoprime (pairI a c) (pairI b c) := by
    rw [isCoprime_iff_sup_eq]
    have h' := (isCoprime_span_singleton_iff _ _).mpr h
    exact top_unique ((isCoprime_iff_sup_eq.mp h').symm.le.trans (sup_le_sup le_sup_left le_sup_left))
  unfold pairI at *
  apply le_antisymm
  · apply sup_le
    · rw [← span_singleton_mul_span_singleton]
      exact Ideal.mul_mono le_sup_left le_sup_left
    · rw [mul_eq_inf_of_isCoprime e]
      exact le_inf le_sup_right le_sup_right
  · rw [Ideal.sup_mul,Ideal.mul_sup,Ideal.mul_sup,span_singleton_mul_span_singleton]
    exact sup_le (sup_le le_sup_left (Ideal.mul_le_right.trans le_sup_right))
      (sup_le (Ideal.mul_le_left.trans le_sup_right) (Ideal.mul_le_left.trans le_sup_right))

omit [NumberField K] in
lemma baseInj (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ) :
    Function.Injective (φ.comp (base e f)) := hi.comp fun _ _ h => congrArg Cb.x h

abbrev Lab := G × G
def delta (e f r : G) : Cb e f := ⟨-r,1,0⟩
def col (φ : Cb e f →+* 𝓞 K) (t : Lab) :=
  pairI (φ (base e f t.1)) (φ (delta e f t.2))

lemma evalId (w : Cb e f) (r : G) :
    base e f f*w = base e f (f*(w.x+w.y*r)+w.z*r^2) +
      delta e f r * ⟨f*w.y+w.z*r,w.z,0⟩ := by
  have h (x : G) : base e f x = ⟨x,0,0⟩ := rfl
  apply Cb.eq <;> simp only [h,delta,times,plus] <;> ring

omit [NumberField K] in
lemma pairOne (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ)
    (p r s : G) (w : Cb e f)
    (hp : p ≠ 0) (hc : IsCoprime p s) (hf : IsCoprime p f)
    (hn : nm w=p*s) (hw : p ∣ f*(w.x+w.y*r)+w.z*r^2)
    (hd : base e f p ∣ delta e f r * adj w) :
    pairI (φ (base e f p)) (φ w) = col φ (p,r) := by
  let L := φ.comp (base e f)
  let y := φ (delta e f r)
  have aux (t x z : 𝓞 K) (h : IsCoprime (L p) t) (he : t*x ∈ pairI (L p) z) :
      x ∈ pairI (L p) z := by
    obtain ⟨u,v,hv⟩ := h
    rw [← one_mul x,← hv,add_mul,mul_assoc v,mul_right_comm u]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (firstI _ _)) (Ideal.mul_mem_left _ _ he)
  change pairI (L p) (φ w) = pairI (L p) y
  apply le_antisymm <;> apply sup_le le_sup_left <;> rw [span_singleton_le_iff_mem]
  · apply aux (L f) _ _ (hf.map L)
    change φ (base e f f) * φ w ∈ _
    rw [← map_mul,evalId _ r,map_add,map_mul]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (mem_span_singleton.mpr (map_dvd L hw)))
      (Ideal.mul_mem_right _ _ (secondI _ _))
  · apply aux (L s) _ _ (hc.map L)
    obtain ⟨z,hz⟩ := hd
    have H : L s * y = φ w * φ z := by
      apply mul_left_cancel₀ ((map_ne_zero_iff L (baseInj φ hi)).mpr hp)
      rw [← mul_assoc,← map_mul,← hn]
      change φ (base e f (nm w)) * φ (delta e f r) = φ (base e f p) * _
      simp only [← map_mul,← adj_id]
      rw [mul_right_comm,mul_assoc,hz,mul_left_comm w]
    rw [H]
    exact Ideal.mul_mem_right _ _ (secondI _ _)
end
end Cb


namespace Cb
open Ideal
variable {e f : G} {K : Type} [Field K] [NumberField K]

def dv (p x : G) : Bool :=
  let a := x * star p
  decide (p.norm ∣ a.re ∧ p.norm ∣ a.im)

lemma dvd_of (p x : G) (hp : p ≠ 0) (h : dv p x) : p ∣ x := by
  have hm := (mult p.norm (x*star p)).mpr (by unfold dv at h; unfold multiple; exact of_decide_eq_true h)
  rw [Zsqrtd.norm_eq_mul_conj] at hm
  exact (mul_dvd_mul_iff_right (star_ne_zero.mpr hp)).mp hm

lemma cp {x y : G} (h : Nat.Coprime x.norm.natAbs y.norm.natAbs) : IsCoprime x y := by
  have ht := (Int.isCoprime_iff_nat_coprime.mpr h).map (Int.castRingHom G)
  simp only [Int.coe_castRingHom,Zsqrtd.norm_eq_mul_conj] at ht
  exact ht.of_mul_left_left.of_mul_right_left

def total (l : List Lab) : G := (l.map Prod.fst).prod
lemma primeByNorm {x : G} (hx : x.norm.natAbs.Prime) : Prime x := by
  apply Irreducible.prime
  refine ⟨fun h => hx.ne_one (Zsqrtd.norm_eq_one_iff.mpr h),?_⟩
  intro a b he
  have h : x.norm.natAbs = a.norm.natAbs*b.norm.natAbs := by rw [he,Zsqrtd.norm_mul,Int.natAbs_mul]
  rw [← Zsqrtd.norm_eq_one_iff,← Zsqrtd.norm_eq_one_iff]
  rcases hx.eq_one_or_self_of_dvd a.norm.natAbs ⟨_,h⟩ with h1|h1
  · exact .inl h1
  · rw [h1] at h
    exact .inr (Nat.eq_of_mul_eq_mul_left hx.pos (by rw [← h,mul_one]))

def valid (w : Cb e f) (t : Lab) : Bool :=
  let p := t.1
  let r := t.2
  let z := delta e f r * adj w
  decide (p ≠ 0 ∧ (Nat.Coprime p.norm.natAbs f.norm.natAbs ∨ p.norm.natAbs.Prime ∧ dv p f = false)) &&
    dv p (f*(w.x+w.y*r)+w.z*r^2) && dv p z.x && dv p z.y && dv p z.z

def row (w : Cb e f) (l : List Lab) : Bool :=
  decide (nm w = total l ∧ nm w ≠ 0 ∧
    l.Pairwise (fun a b => Nat.Coprime a.1.norm.natAbs b.1.norm.natAbs)) && l.all (valid w)

omit [NumberField K] in
lemma getCol (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ) (w : Cb e f)
    (t : Lab) (h : valid w t) (s : G) (hs : IsCoprime t.1 s) (hn : nm w=t.1*s) :
    pairI (φ (base e f t.1)) (φ w) = col φ t := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hp,hf⟩,h1⟩,h2⟩,h3⟩,h4⟩ := h
  have H : IsCoprime t.1 f := hf.elim cp fun h =>
    by
      have hp' := primeByNorm (x:=t.1) h.1
      apply hp'.coprime_iff_not_dvd.mpr
      intro hd
      have hc := (mult t.1.norm (f*star t.1)).mp (by rw [Zsqrtd.norm_eq_mul_conj]; exact mul_dvd_mul hd dvd_rfl)
      have h0 : dv t.1 f = true := decide_eq_true hc
      exact Bool.noConfusion (h0.symm.trans h.2)
  apply pairOne φ hi _ _ s _ hp hs H hn (dvd_of _ _ hp h1)
  obtain ⟨x,hx⟩ := dvd_of _ _ hp h2
  obtain ⟨y,hy⟩ := dvd_of _ _ hp h3
  obtain ⟨z,hz⟩ := dvd_of _ _ hp h4
  refine ⟨⟨x,y,z⟩,?_⟩
  change _ = (⟨t.1,0,0⟩ : Cb e f)*⟨x,y,z⟩
  rw [times (⟨t.1,0,0⟩ : Cb e f)]
  apply Cb.eq <;> simp only [zero_mul,add_zero,mul_zero] <;> assumption

lemma cpTotal (x : G) (l : List Lab)
    (h : ∀ y ∈ l, Nat.Coprime x.norm.natAbs y.1.norm.natAbs) : IsCoprime x (total l) := by
  induction l with
  | nil => exact ⟨0,1,by simp [total]⟩
  | cons t l ih =>
    exact IsCoprime.mul_right (cp (h t List.mem_cons_self))
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

lemma relation (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ)
    (w : Cb e f) (l : List Lab) (h : row w l) :
    (l.map (fun t => cl (col φ t))).sum = 0 := by
  let P := φ.comp (base e f)
  simp only [row,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨hw,hn,pw⟩,hv⟩ := h
  have aux (s : G) (hs : IsCoprime s (total l)) (hw' : nm w=total l*s) :
      (l.map (fun t => cl (col φ t))).sum = cl (pairI (P (total l)) (φ w)) := by
    clear hw
    induction l generalizing s with
    | nil =>
      simp only [total,List.map_nil,List.prod_nil,map_one,pairI,span_singleton_one,
        top_sup_eq,List.sum_nil]
      simpa using (cl_one (K:=K) 1).symm
    | cons t l ih =>
      rw [List.pairwise_cons] at pw
      have hc := cpTotal _ _ pw.1
      have T : total (t::l) = t.1 * total l := rfl
      rw [T] at hs hw' ⊢
      have hm := hc.mul_right hs.of_mul_right_left.symm
      have E := getCol φ hi w t (hv _ List.mem_cons_self) _ hm (by rw [hw',mul_assoc])
      have nz : pairI (P t.1) (φ w) * pairI (P (total l)) (φ w) ≠ 0 := by
        rw [← pairProd _ _ _ (hc.map P),← map_mul]
        intro hz
        have mem := firstI (P (t.1 * total l)) (φ w)
        rw [hz] at mem
        have he := (map_eq_zero_iff P (baseInj φ hi)).mp mem
        exact hn (by rw [hw',he,zero_mul])
      rw [List.map_cons,List.sum_cons,map_mul,pairProd _ _ _ (hc.map P),cl_mul nz]
      change pairI (P t.1) (φ w) = _ at E
      rw [E,ih (fun x hx => hv x (List.mem_cons_of_mem _ hx)) pw.2 (t.1*s)
        (hc.mul_left hs.of_mul_right_right) (by rw [hw',mul_comm t.1, mul_assoc])]
  rw [aux 1 ⟨1,0,by simp⟩ (by rw [mul_one,hw]),← hw]
  change cl (pairI (φ (base e f (nm w))) (φ w)) = 0
  rw [← adj_id,map_mul,pairI,sup_eq_right.mpr ((span_singleton_le_iff_mem _).mpr
    (mem_span_singleton.mpr (dvd_mul_right _ _))),cl_one]
end Cb

namespace Cb
abbrev Entry := Lab × ℤ × ℤ
abbrev Pair := ℤ × ℤ
abbrev Deck := ℕ × ℕ
def empty : Entry := ((1,0),0,0)
def readAt (d : Deck) (i : ℕ) : Entry :=
  if i=0 ∨ d.2 < i then empty else
    let z := d.1 >>> (52*i)
    ((⟨z % 256,z/256 % 256⟩,⟨z/65536 % 65536,z/4294967296 % 256⟩),
      ((z/1099511627776 % 64:ℕ):ℤ)-32,((z/70368744177664 % 64:ℕ):ℤ)-32)
def entries (d : Deck) : List Entry := (List.range (d.2+1)).map (readAt d)
def weights {e f : G} (w : Cb e f) (s : Lab) (a b c : Entry) : Entry :=
  if row w [s,a.1,b.1,c.1] then (s,-(a.2+b.2+c.2)) else empty

def item (e f : G) (d : Deck) (i n : ℕ) : Entry :=
  let a := readAt d (n/281474976710656 % 4096)
  let b := readAt d (n/1152921504606846976 % 4096)
  let c := readAt d (n/4722366482869645213696 % 4096)
  let w : Cb e f := ⟨⟨(n % 256:ℕ)-(128:ℤ),(n/256 % 256:ℕ)-(128:ℤ)⟩,
    ⟨(n/65536 % 256:ℕ)-(128:ℤ),(n/16777216 % 256:ℕ)-(128:ℤ)⟩,
    ⟨(n/4294967296 % 256:ℕ)-(128:ℤ),(n/1099511627776 % 256:ℕ)-(128:ℤ)⟩⟩
  weights w (readAt d i).1 a b c
def sane (n i : ℕ) : Bool :=
  decide (n/281474976710656 % 4096 < i ∧ n/1152921504606846976 % 4096 < i ∧
    n/4722366482869645213696 % 4096 < i)
def stepEnd (e f : G) (d : Deck) (a : ℕ × ℕ) : Pair :=
  let t := if a.1 = 0 then empty else item e f d a.2 a.1
  let s := readAt d a.2
  if t.1 = s.1 then t.2-s.2 else 0
def proveBoth (x y : Pair) : Bool :=
  decide ((x.1*y.2-x.2*y.1).natAbs.Coprime 5)
def matrixOK (e f : G) (d : Deck) (a b : ℕ × ℕ) : Bool :=
  decide ((readAt d 1).2 = (1,0) ∧ (readAt d 2).2 = (0,1)) &&
    proveBoth (stepEnd e f d a) (stepEnd e f d b)
end Cb
namespace Cb
noncomputable section
variable {e f : G} {K : Type} [Field K] [NumberField K]
  (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ)
def sound (x y : H K) (a : Entry) : Prop :=
  cl (col φ a.1) = a.2.1 • x + a.2.2 • y

lemma empty_ok (x y : H K) : sound φ x y empty := by
  simp only [sound,empty,zero_smul,add_zero,col,pairI,map_one,Ideal.span_singleton_one,top_sup_eq]
  simpa using (cl_one (K:=K) 1)

variable {x y : H K} {l : List Entry}
def linV (x y : H K) (v : Pair) := v.1 • x + v.2 • y

lemma solve (a b : Pair) (h : proveBoth a b)
    (ha : linV x y a=0) (hb : linV x y b=0) : x=0 ∧ y=0 := by
  have hc : IsCoprime (a.1*b.2-a.2*b.1) (5:ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (of_decide_eq_true h)
  obtain ⟨u,v,hu⟩ := hc
  have aux (z : H K) (hz : (a.1*b.2-a.2*b.1) • z=0) : z=0 := by
    have h5 : (5:ℤ) • z=0 := by exact_mod_cast five z
    calc
      _ = (u*(a.1*b.2-a.2*b.1)+v*5) • z := by rw [hu,one_smul]
      _ = 0 := by rw [add_smul,mul_smul,mul_smul,hz,h5,smul_zero,smul_zero,add_zero]
  constructor
  · apply aux
    calc
      _ = b.2 • linV x y a - a.2 • linV x y b := by unfold linV; module
      _ = 0 := by simp [ha,hb]
  · apply aux
    calc
      _ = a.1 • linV x y b - b.1 • linV x y a := by unfold linV; module
      _ = 0 := by simp [ha,hb]

include hi
lemma rowOK (w : Cb e f) (s : Lab) (a b c : Entry)
    (ha : sound φ x y a) (hb : sound φ x y b) (hc : sound φ x y c) :
    sound φ x y (weights w s a b c) := by
  unfold weights
  split
  next h =>
    have r := relation φ hi _ _ h
    unfold sound at *
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,ha,hb,hc] at r
    simp only [Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add,neg_smul,add_smul]
    rw [eq_neg_of_add_eq_zero_left r]
    abel
  next => exact empty_ok _ _ _

lemma itemOk (d : Deck) (i n : ℕ)
    (h : ∀ k < i, sound φ x y (readAt d k)) (hs : sane n i) :
    sound φ x y (item e f d i n) := by
  obtain ⟨a,b,c⟩ := of_decide_eq_true hs
  exact rowOK φ hi _ _ _ _ _ (h _ a) (h _ b) (h _ c)

def thru (e f : G) (d : Deck) (s : ℕ) : ℕ → List ℕ → Bool
  | i,[] => decide (s ≤ i)
  | i,n::ns => sane n i && decide (item e f d i n = readAt d i) && thru e f d s (i+1) ns

def Steps (e f : G) (d : Deck) (i s : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (φ : Cb e f →+* 𝓞 K), Function.Injective φ →
    ∀ x y : H K, (∀ k < i, sound φ x y (readAt d k)) → ∀ k < s, sound φ x y (readAt d k)

omit hi in
lemma Steps.trans {d : Deck} {i j k : ℕ} (h : Steps e f d i j) (h' : Steps e f d j k) :
    Steps e f d i k :=
  fun K _ _ φ hi x y z => h' K φ hi x y (h K φ hi x y z)

omit hi in
lemma checked {d : Deck} {i s : ℕ} (rs : List ℕ) (hs : thru e f d s i rs) : Steps e f d i s := by
  intro K _ _ φ hi x y h
  induction rs generalizing i with
  | nil =>
    rw [thru,decide_eq_true_eq] at hs
    exact fun a ha => h a (ha.trans_le hs)
  | cons n l ih =>
    simp only [thru,Bool.and_eq_true,decide_eq_true_eq] at hs
    apply ih hs.2
    intro k hk
    by_cases hki : k=i
    · rw [hki,← hs.1.2]
      exact itemOk φ hi d i n h hs.1.1
    · exact h k (by omega)

lemma last_ok (d : Deck) (h : ∀ k, sound φ x y (readAt d k)) (a : ℕ × ℕ) :
    linV x y (stepEnd e f d a)=0 := by
  have H : sound φ x y (if a.1=0 then empty else item e f d a.2 a.1) := by
    split
    · exact empty_ok _ _ _
    · exact rowOK φ hi _ _ _ _ _ (h _) (h _) (h _)
  have Gt := h a.2
  unfold sound at H Gt
  unfold stepEnd
  dsimp only
  by_cases he : (if a.1=0 then empty else item e f d a.2 a.1).1 = (readAt d a.2).1
  · rw [ite_eq_left he]
    rw [he,Gt] at H
    simp only [linV,Prod.fst_sub,Prod.snd_sub,sub_smul]
    rw [sub_add_sub_comm, H, sub_self]
  · rw [ite_eq_right he];simp [linV]

lemma kill (d : Deck) (rs : Steps e f d 3 (d.2+1)) (a b : ℕ × ℕ) (q : matrixOK e f d a b) :
    ∀ s ∈ entries d, cl (col φ s.1)=0 := by
  let x := cl (col φ (readAt d 1).1)
  let y := cl (col φ (readAt d 2).1)
  simp only [matrixOK,Bool.and_eq_true,decide_eq_true_eq] at q
  have H : ∀ k, sound φ x y (readAt d k) := by
    intro k
    by_cases hk : k ≤ d.2
    · apply rs K φ hi x y _ k (by omega)
      intro r hr
      interval_cases r
      · exact empty_ok _ _ _
      · simp [sound,q.1.1,x]
      · simp [sound,q.1.2,y]
    · rw [show readAt d k=empty by unfold readAt;rw [ite_eq_left (by omega)]]
      exact empty_ok _ _ _
  obtain ⟨hx,hy⟩ := solve _ _ q.2 (last_ok φ hi _ H a) (last_ok φ hi _ H b)
  intro s hs
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hs
  have ht := H k
  simpa only [sound,hx,hy,smul_zero,add_zero] using ht
end
end Cb
namespace Cb
noncomputable section
open Ideal
variable {K : Type} [Field K] [NumberField K] {e f : G}
structure Least (P : Ideal (𝓞 K)) : Prop where
  pr : Prime P
  nz : cl P ≠ 0
  min : ∀ J : Ideal (𝓞 K), cl J ≠ 0 → absNorm P ≤ absNorm J

lemma clzero : cl (0 : Ideal (𝓞 K))=0 := by
  rw [cl_eq];intro h;exact (mem_nonZeroDivisors_iff_ne_zero.mp h rfl).elim
lemma clbig {P : Ideal (𝓞 K)} (h : cl P ≠ 0) : 1 < absNorm P := by
  have hp : absNorm P ≠ 0 := fun hz => h (by rw [absNorm_eq_zero_iff.mp hz];exact clzero)
  have hn : absNorm P ≠ 1 := fun hz => h (by rw [absNorm_eq_one_iff.mp hz];simpa using cl_one (K:=K) 1)
  omega

lemma least {I : Ideal (𝓞 K)} (h : cl I ≠ 0) :
    ∃ P : Ideal (𝓞 K), Least P ∧ absNorm P ≤ absNorm I := by
  classical
  have h0 : ∃ n : ℕ, ∃ J : Ideal (𝓞 K), cl J ≠ 0 ∧ absNorm J = n := ⟨_,I,h,rfl⟩
  obtain ⟨P,hp,he⟩ := Nat.find_spec h0
  have m (J : Ideal (𝓞 K)) (hj : cl J ≠ 0) : absNorm P ≤ absNorm J :=
    he.le.trans (Nat.find_min' h0 ⟨_,hj,rfl⟩)
  refine ⟨P,⟨?_,hp,m⟩,m _ h⟩
  apply Irreducible.prime
  refine ⟨fun hu => (clbig hp).ne' (absNorm_eq_one_iff.mpr (isUnit_iff.mp hu)),?_⟩
  intro a b hab
  have hn : a*b ≠ 0 := fun h' => hp (by rw [hab,h']; exact clzero)
  have ht := cl_mul hn
  rw [← hab] at ht
  have heq : absNorm P = absNorm a * absNorm b := by rw [hab,map_mul]
  by_cases ha : cl a = 0
  · rw [ha,zero_add] at ht
    have hb := ht ▸ hp
    have hh := m b hb
    rw [heq] at hh
    have h1 : absNorm a ≤ 1 := by nlinarith [clbig hb]
    have ht := clbig hp
    exact .inl (isUnit_iff.mpr (absNorm_eq_one_iff.mp (by
      have hn : absNorm a ≠ 0 := by intro hz;rw [hz,zero_mul] at heq;omega
      omega)))
  · have hh := m a ha
    rw [heq] at hh
    have hb : absNorm b ≠ 0 := by intro hz; exact (right_ne_zero_of_mul hn) (absNorm_eq_zero_iff.mp hz)
    have h1 : absNorm b ≤ 1 := by nlinarith [clbig ha]
    exact .inr (isUnit_iff.mpr (absNorm_eq_one_iff.mp (by omega)))

lemma bigField {k L : Type} [Field k] [Field L] [Finite L] (f : k →+* L)
    (h : ¬Function.Surjective f) : Nat.card k * Nat.card k ≤ Nat.card L := by
  obtain ⟨v,hv⟩ := not_forall.mp h
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective (fun t : k × k => f t.1+f t.2*v)
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  change f a+f b*v = f c+f d*v at h
  by_cases ht : d=b
  · subst d
    exact Prod.ext (f.injective (add_right_cancel h)) rfl
  exfalso
  apply hv
  refine ⟨(a-c)/(d-b),?_⟩
  rw [map_div₀,map_sub,map_sub,div_eq_iff (sub_ne_zero.mpr (f.injective.ne ht))]
  linear_combination h

lemma gsize (p : G) : Nat.card (G ⧸ span {p}) = p.norm.natAbs := by
  let _ : Module.Finite ℤ G := Module.Finite.equiv gcoord.symm
  let _ : Module.Free ℤ G := Module.Free.of_equiv gcoord.symm
  rw [← absNorm_eq_natCard,absNorm_span_singleton,gnorm]

variable {P : Ideal (𝓞 K)} (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ)
  (hs : ∀ x, ∃ y, φ y=3*x) (hd : Module.finrank ℚ K = 6)
abbrev gpMap (φ : Cb e f →+* 𝓞 K) := φ.comp (base e f)

lemma below (h : Least P) :
    ∃ p : G, Prime p ∧ span {p} = comap (gpMap φ) P := by
  have hP := isPrime_of_prime h.pr
  let I := comap (gpMap φ) P
  obtain ⟨p,hp⟩ := (inferInstance : I.IsPrincipal)
  change I=span {p} at hp
  have hmp : (absNorm P:G) ∈ I := by
    change gpMap φ (absNorm P:G) ∈ P
    rw [map_natCast]
    exact absNorm_mem P
  have hx : p ≠ 0 := by
    intro hz
    rw [hp,hz,span_singleton_eq_bot.mpr rfl] at hmp
    have hx' : absNorm P=0 := Nat.cast_eq_zero.mp (show (absNorm P:G)=0 from hmp)
    have := clbig h.nz
    omega
  exact ⟨p,(span_singleton_prime hx).mp (hp ▸ comap_isPrime (gpMap φ) P),hp.symm⟩

include hi hs hd
lemma baseNorm (p : G) : absNorm (span {gpMap φ p}) = p.norm.natAbs^3 := by
  rw [absNorm_span_singleton]
  have hh := (transfer φ hi hs hd (base e f p)).2
  rw [RingHom.comp_apply,hh]
  change (nm (⟨p,0,0⟩:Cb e f)).norm.natAbs = _
  simp [nm,show (p^3).norm=p.norm^3 from map_pow Zsqrtd.normMonoidHom _ _]

lemma residue (h : Least P) (p : G) (hp : Prime p) (hb : span {p}=comap (gpMap φ) P) :
    absNorm P = p.norm.natAbs ∧ Function.Surjective ((Ideal.Quotient.mk P).comp (gpMap φ)) := by
  have hP := (isPrime_of_prime h.pr).isMaximal h.pr.ne_zero
  have hp' := ((span_singleton_prime hp.ne_zero).mpr hp).isMaximal
    (mt span_singleton_eq_bot.mp hp.ne_zero)
  let _ := Ideal.Quotient.field P
  let _ := Ideal.Quotient.field (span {p})
  let g := quotientMap P (gpMap φ) hb.le
  have card := Nat.card_le_card_of_injective g g.injective
  rw [gsize,← absNorm_eq_natCard] at card
  by_cases hg : Function.Surjective g
  · have he := Nat.card_congr (Equiv.ofBijective g ⟨g.injective,hg⟩)
    rw [gsize,← absNorm_eq_natCard] at he
    refine ⟨he.symm,fun y => ?_⟩
    obtain ⟨x,rfl⟩ := hg y
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨z,rfl⟩
  have ht := bigField g hg
  rw [gsize,← absNorm_eq_natCard] at ht
  have hpP : gpMap φ p ∈ P := by
    change p ∈ comap (gpMap φ) P
    rw [← hb]
    exact mem_span_singleton_self _
  obtain ⟨I,hI⟩ := Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr hpP)
  have hn : P*I ≠ 0 := by
    rw [← hI]
    exact mt span_singleton_eq_bot.mp (map_ne_zero_iff _ (baseInj φ hi) |>.mpr hp.ne_zero)
  have H := cl_mul hn
  rw [← hI,cl_one] at H
  have hi' : cl I ≠ 0 := by intro hz; rw [hz,add_zero] at H; exact h.nz H.symm
  have hiN := h.min I hi'
  have hn' := baseNorm φ hi hs hd p
  rw [hI,map_mul] at hn'
  have hq : p.norm.natAbs > 1 := by
    have ht' := clbig h.nz
    by_contra! ha
    have hh := Nat.pow_le_pow_left ha 3
    have hi'' := clbig hi'
    nlinarith
  have hq' : p.norm.natAbs*p.norm.natAbs ≤ absNorm I := ht.trans hiN
  have ht'' := Nat.mul_le_mul ht hq'
  rw [hn'] at ht''
  exact False.elim ((pow_lt_pow_right₀ hq (by decide : 3<4)).not_ge (by convert ht'' using 1;ring))

omit [NumberField K] hi hs hd in
lemma vanish_base (p : G) (hb : span {p}=comap (gpMap φ) P) (x : G) :
    gpMap φ x ∈ P ↔ p ∣ x := by
  rw [← mem_comap,← hb,mem_span_singleton]

omit hi hs hd in
lemma sameIdeal {I J : Ideal (𝓞 K)} (h : I ≤ J) (hN : absNorm I = absNorm J) (hn : J ≠ ⊥) :
    I = J := by
  obtain ⟨t,rfl⟩ := Ideal.dvd_iff_le.mpr h
  rw [map_mul] at hN
  have ht : absNorm t = 1 := mul_left_cancel₀ (absNorm_eq_zero_iff.not.mpr hn)
    (hN.trans (mul_one _).symm)
  rw [absNorm_eq_one_iff.mp ht,← Ideal.one_eq_top,mul_one]

omit hi hs hd in
lemma three_cl (h : Least P) (x : 𝓞 K) (hx : P^3 = span {x}) : False := by
  have H := cl_one x
  rw [← hx,pow_succ,sq,cl_mul (mul_ne_zero (mul_ne_zero h.pr.ne_zero h.pr.ne_zero) h.pr.ne_zero),
    cl_mul (mul_ne_zero h.pr.ne_zero h.pr.ne_zero)] at H
  have h5 := five (cl P)
  apply h.nz
  calc
    _ = (cl P + cl P + cl P) + (cl P + cl P + cl P) - (5:ℕ) • cl P := by abel
    _ = 0 := by rw [h5,H];simp

lemma ramElim (h : Least P) (p : G) (hp : Prime p) (hb : span {p}=comap (gpMap φ) P)
    (x y : 𝓞 K) (hx : x^3=gpMap φ p * y) (hy : y ∉ P) : False := by
  have hm := isPrime_of_prime h.pr
  have h1 := (vanish_base φ p hb p).mpr dvd_rfl
  have h2 : x ∈ P := (hm.pow_mem_iff_mem 3 (by decide)).mp
    (by rw [hx];exact Ideal.mul_mem_right _ _ h1)
  have cp : IsCoprime P (span {y}) := by
    rw [isCoprime_iff_sup_eq]
    by_contra hn
    have ht := (hm.isMaximal h.pr.ne_zero).eq_of_le hn (show P ≤ P ⊔ span {y} from le_sup_left)
    exact hy ((span_singleton_le_iff_mem _).mp (le_trans le_sup_right ht.ge))
  have h3 : P^3 ∣ span {gpMap φ p} := by
    apply cp.pow_left.dvd_of_dvd_mul_right
    rw [span_singleton_mul_span_singleton,← hx,← span_singleton_pow]
    exact pow_dvd_pow_of_dvd (Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr h2)) _
  apply three_cl h (gpMap φ p)
  symm
  apply sameIdeal (Ideal.dvd_iff_le.mp h3)
  · rw [baseNorm φ hi hs hd,map_pow,(residue φ hi hs hd h p hp hb).1]
  · exact pow_ne_zero _ h.pr.ne_zero

end
end Cb

namespace Cb
open Ideal
noncomputable section
variable {K : Type} [Field K] [NumberField K] {e f : G}
  {P : Ideal (𝓞 K)} (φ : Cb e f →+* 𝓞 K)

lemma minNorm (p : G) (hp : Prime p) (I : Ideal (𝓞 K))
    (hin : Function.Injective φ) (hm : gpMap φ p ∈ I) (hn : I ≠ ⊤) :
    p.norm.natAbs ≤ absNorm I := by
  have hp' := ((span_singleton_prime hp.ne_zero).mpr hp).isMaximal
    (mt span_singleton_eq_bot.mp hp.ne_zero)
  let _ := Ideal.Quotient.field (span {p})
  let _ : Nontrivial (𝓞 K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hn
  let g := quotientMap I (gpMap φ) (I:=span {p}) ((span_singleton_le_iff_mem _).mpr hm)
  have hi : I ≠ ⊥ := by
    intro h
    rw [h] at hm
    exact hp.ne_zero ((map_eq_zero_iff _ (baseInj φ hin)).mp hm)
  let _ := Ideal.finiteQuotientOfFreeOfNeBot I hi
  rw [absNorm_eq_natCard,← gsize]
  exact Nat.card_le_card_of_injective g g.injective

omit [NumberField K] in
lemma cubePair (x y : 𝓞 K) (h : x ∣ y^3) : pairI x y ^ 3 ≤ span {x} := by
  let I : Ideal (𝓞 K) := span {x}
  let J : Ideal (𝓞 K) := span {y}
  change (I ⊔ J)^3 ≤ I
  have aux : J^3 ≤ I := by
    unfold I J
    rw [span_singleton_pow,span_singleton_le_iff_mem,mem_span_singleton];exact h
  rw [pow_succ,sq] at aux ⊢
  rw [Ideal.sup_mul,Ideal.sup_mul,Ideal.mul_sup J,Ideal.sup_mul]
  exact sup_le (Ideal.mul_le_left.trans Ideal.mul_le_left)
    (sup_le (Ideal.mul_le_left.trans Ideal.mul_le_right)
      (by rw [Ideal.mul_sup];exact sup_le Ideal.mul_le_right aux))

lemma lowElim (hin : Function.Injective φ) (h : Least P) (p : G) (hp : Prime p)
    (n : absNorm P=p.norm.natAbs) (hb : gpMap φ p ∈ P)
    (N : absNorm (span {gpMap φ p})=p.norm.natAbs^3)
    (x : 𝓞 K) (hx : gpMap φ p ∣ x^3) (hx' : x ≠ 0)
    (hs : (absNorm (span {x})).gcd ((p.norm.natAbs^3)^2) < p.norm.natAbs^2 ∨
      (absNorm (span {x})).gcd ((p.norm.natAbs^3)^2) ≤ p.norm.natAbs^2 ∧
        cl (pairI ((gpMap φ p)^2) x) = 0) : False := by
  let A := gpMap φ p
  let I := pairI A x
  have h1 : A ∈ I := firstI _ _
  have h2 : x ∈ I := secondI _ _
  have hi : I ≤ P := by
    apply sup_le ((span_singleton_le_iff_mem _).mpr hb)
    apply (span_singleton_le_iff_mem _).mpr
    exact ((isPrime_of_prime h.pr).pow_mem_iff_mem 3 (by decide)).mp
      (Ideal.mem_of_dvd _ hx hb)
  have h0 : I ≠ 0 := by intro hh; rw [hh] at h2;exact hx' h2
  obtain ⟨R,hR⟩ := Ideal.dvd_iff_le.mpr hi
  obtain ⟨S,hS⟩ := Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr h1)
  have hN : absNorm I = p.norm.natAbs * absNorm R := by rw [hR,map_mul,n]
  have hP : 1 < p.norm.natAbs := n ▸ clbig h.nz
  by_cases hr : R=⊤
  · have iP : I=P := by rw [hR,hr,← Ideal.one_eq_top,mul_one]
    apply three_cl h A
    rw [← iP]
    exact sameIdeal (cubePair _ _ hx) (by rw [map_pow,N,iP,n]) (by
      intro hz; rw [hz,absNorm_bot] at N;exact (pow_ne_zero 3 (by omega)) N.symm)
  have hR' := minNorm φ p hp R hin ((show I ≤ R by rw [hR];exact Ideal.mul_le_right) h1) hr
  have BIG : p.norm.natAbs ^ 2 ≤ absNorm I := by rw [hN,sq];gcongr
  have hsn : absNorm I * absNorm S=p.norm.natAbs^3 := by rw [← map_mul,← hS];exact N
  let D := pairI (A^2) x
  have hd : D ≤ I := sup_le ((span_singleton_le_iff_mem _).mpr (by
    rw [sq]; exact I.mul_mem_right _ h1)) le_sup_right
  have hn : D ≠ 0 := by
    intro hz
    have ht : x ∈ D := secondI _ _
    rw [hz] at ht
    exact hx' ht
  have h1' : absNorm I ≤ absNorm D :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hn)) (absNorm_dvd_absNorm_of_le hd)
  have h2' : absNorm D ∣ (absNorm (span {x})).gcd ((p.norm.natAbs^3)^2) := by
    rw [← N,← map_pow,span_singleton_pow]
    exact Nat.dvd_gcd (absNorm_dvd_absNorm_of_le le_sup_right)
      (absNorm_dvd_absNorm_of_le le_sup_left)
  have h3' := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by positivity)) h2'
  rcases hs with hs | ⟨hs,hz⟩
  · exact hs.not_ge (BIG.trans (h1'.trans h3'))
  have ed := sameIdeal hd (((h3'.trans hs).trans BIG).antisymm h1') h0
  have hI : cl I=0 := (congrArg cl ed.symm).trans hz
  have hsnz : S ≠ ⊤ := by
    intro ht
    rw [ht,← Ideal.one_eq_top,map_one,mul_one] at hsn
    have u := h1'.trans (h3'.trans hs)
    rw [hsn] at u
    exact (pow_lt_pow_right₀ hP (by decide : 2 < 3)).not_ge u
  have hS1 : S.IsMaximal ∧ absNorm S = p.norm.natAbs ∧ I ≤ S := by
    have sm : A ∈ S := (show I*S ≤ S from Ideal.mul_le_right) (by rw [← hS];exact mem_span_singleton_self _)
    have hl : absNorm S ≤ p.norm.natAbs := by
      apply Nat.le_of_mul_le_mul_left _ (pow_pos (by omega) 2 : 0 < p.norm.natAbs ^ 2)
      rw [← pow_succ]
      exact (Nat.mul_le_mul_right _ BIG).trans hsn.le
    obtain ⟨M,hM,hMS⟩ := Ideal.exists_le_maximal S hsnz
    have hs0 : S ≠ ⊥ := by intro ht;rw [ht,absNorm_bot,mul_zero] at hsn;exact (pow_ne_zero 3 (by omega)) hsn.symm
    have hm := minNorm φ p hp M hin (hMS sm) hM.ne_top
    have eq := sameIdeal hMS ((hl.trans hm).antisymm
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hs0))
        (absNorm_dvd_absNorm_of_le hMS)))
      (by intro hz;exact hs0 (le_bot_iff.mp (hz ▸ hMS)))
    subst M
    refine ⟨hM,hl.antisymm hm,?_⟩
    apply sup_le ((span_singleton_le_iff_mem _).mpr sm)
    exact (span_singleton_le_iff_mem _).mpr ((hM.isPrime.pow_mem_iff_mem 3 (by decide)).mp
      (Ideal.mem_of_dvd _ hx sm))
  obtain ⟨hM,hns,hIS⟩ := hS1
  have sn : S ≠ 0 := by intro hh;rw [hh,map_zero] at hns;omega
  have hz : cl S = 0 := by
    have t := cl_one A
    rw [hS,cl_mul (mul_ne_zero h0 sn),hI,zero_add] at t
    exact t
  have hrn : absNorm R=p.norm.natAbs := by
    rw [hN,hns,mul_right_comm,show p.norm.natAbs^3=p.norm.natAbs*p.norm.natAbs*p.norm.natAbs by ring] at hsn
    exact mul_left_cancel₀ (by positivity) hsn
  rw [hR] at hIS
  rcases (prime_of_isPrime sn hM.isPrime).dvd_or_dvd (Ideal.dvd_iff_le.mpr hIS) with h'|h'
  · exact h.nz ((congrArg cl (sameIdeal (Ideal.dvd_iff_le.mp h') (n.trans hns.symm) sn)).trans hz)
  · have er := sameIdeal (Ideal.dvd_iff_le.mp h') (hrn.trans hns.symm) sn
    rw [hR,cl_mul (by rw [← hR]; exact h0),er,hz,add_zero] at hI
    exact h.nz hI
end
end Cb

namespace Cb
open Ideal
variable {K : Type} [Field K] [NumberField K] {e f : G} {P : Ideal (𝓞 K)}
 (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ) (hs : ∀ x, ∃ y, φ y=3*x)
 (hd : Module.finrank ℚ K = 6)

lemma threePrime : Prime (3 : G) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 3).mpr rfl

include hi hs hd

lemma avoidThree (h : Least P) (p : G) (hp : Prime p) (hb : span {p}=comap (gpMap φ) P)
    (r : G) (hr : multiple 3 (e*f^2-r^3))
    (hn : 0 < (e*f^2-r^3).norm.natAbs ∧
      ((e*f^2-r^3).norm.natAbs.gcd (729^2) < 81 ∨
        (e*f^2-r^3).norm.natAbs.gcd (729^2) ≤ 81 ∧ cl (col φ (9,r)) = 0)) :
    ¬ p ∣ 3 := by
  intro hc
  have h3 : span ({(3:G)}:Set G)=comap (gpMap φ) P := by
    rw [← hb]
    apply (span_singleton_prime threePrime.ne_zero |>.mpr threePrime |>.isMaximal
      (mt span_singleton_eq_bot.mp threePrime.ne_zero)).eq_of_le
        (mt Ideal.isUnit_iff.mpr (by simpa [Ideal.span_singleton_eq_top] using hp.not_isUnit))
    rw [span_singleton_le_iff_mem,mem_span_singleton]
    exact hc
  let w := delta e f r
  have H : absNorm (span {φ w})=(e*f^2-r^3).norm.natAbs := by
    rw [absNorm_span_singleton,(transfer φ hi hs hd _).2,
      show nm w=e*f^2-r^3 by unfold w delta nm; simp; ring]
  have nz : φ w ≠ 0 := by
    intro hh
    rw [hh,span_singleton_eq_bot.mpr rfl,absNorm_bot] at H
    omega
  apply lowElim φ hi h _ threePrime (residue φ hi hs hd h _ threePrime h3).1
    ((vanish_base φ _ h3 _).mpr dvd_rfl) (baseNorm φ hi hs hd _) (φ w) _ nz
    (by
      rw [H,show (3:G).norm.natAbs=9 by decide]
      have h9 : (gpMap φ 3)^2 = gpMap φ 9 := by rw [← map_pow,show (3:G)^2=9 by decide]
      rw [h9]
      exact hn.2)
  have hr' : (3:G) ∣ e*f^2-r^3 := by simpa using (mult _ _).mpr hr
  let u : Cb e f := ⟨0,1,0⟩
  have hw : w=u-base e f r := by
    change (⟨-r,1,0⟩:Cb e f)=u-⟨r,0,0⟩
    apply Cb.eq <;> simp [u,sub_eq_add_neg,plus,opp]
  have hp3 : base e f 3 ∣ u^3-(base e f r)^3 := by
    rw [cubeU,← map_pow,← map_sub]
    exact map_dvd _ hr'
  rw [← map_pow,hw]
  apply map_dvd φ
  convert dvd_add hp3 (dvd_mul_right (base e f 3) (u*base e f r^2-u^2*base e f r)) using 1
  rw [map_ofNat (base e f)]
  ring

lemma avoidEF (h : Least P) (p : G) (hp : Prime p) (hb : span {p}=comap (gpMap φ) P)
    (sqf : Squarefree (e*f)) : ¬ p ∣ e*f := by
  have aux (a b : G) (t : Cb e f) (ht : t^3=base e f (a*b^2))
      (hsq : Squarefree (a*b)) (ha : p ∣ a) : False := by
    obtain ⟨c,rfl⟩ := ha
    have hn : ¬p ∣ c*b := by
      intro hx
      obtain ⟨d,hd'⟩ := hx
      exact hp.not_isUnit (hsq p ⟨d, by rw [mul_assoc,hd',← mul_assoc]⟩)
    have hn' : ¬p ∣ c*b^2 := by
      rw [sq,← mul_assoc,hp.dvd_mul]
      exact fun h => h.elim hn (fun h => hn (dvd_mul_of_dvd_right h _))
    exact ramElim φ hi hs hd h p hp hb (φ t) (gpMap φ (c*b^2))
      (by rw [← map_pow,ht,← map_mul,← mul_assoc]; rfl)
      (fun H => hn' ((vanish_base φ _ hb _).mp H))
  rw [hp.dvd_mul]
  exact fun h => h.elim (aux e f _ (cubeU e f) sqf)
    (aux f e _ (cubeV e f) (mul_comm e f ▸ sqf))
end Cb

namespace Cb
open Ideal
def meets (e f p : G) (l : List Entry) :=
  ∀ (L : Type) [Field L] [Finite L] (F : G →+* L) (u : L), (∀ z, F z = 0 ↔ p ∣ z) →
    Nat.card L=p.norm.natAbs → u^3=F (e*f^2) →
    ∃ t ∈ l, t.1.1=p ∧ F t.1.2 = u

variable {K : Type} [Field K] [NumberField K] {e f : G} {P : Ideal (𝓞 K)}
 (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ) (hs : ∀ x, ∃ y, φ y=3*x)
 (hd : Module.finrank ℚ K = 6)

omit [NumberField K] in
include hs in
lemma identify (p r : G) (hb : span {p}=comap (gpMap φ) P)
    (hc : IsCoprime p (3*f)) (ht : φ (delta e f r) ∈ P) :
    col φ (p,r) = P := by
  let B := gpMap φ
  let I := col φ (p,r)
  have H : I ≤ P := sup_le ((span_singleton_le_iff_mem _).mpr
    ((vanish_base φ p hb _).mpr dvd_rfl)) ((span_singleton_le_iff_mem _).mpr ht)
  apply le_antisymm H
  intro y hy
  obtain ⟨w,hw⟩ := hs y
  let q := f*(w.x+w.y*r)+w.z*r^2
  let t : Cb e f := ⟨f*w.y+w.z*r,w.z,0⟩
  have hE : B (3*f)*y = B q + φ (delta e f r)*φ t := by
    rw [map_mul,map_ofNat,mul_comm (3:𝓞 K),mul_assoc,← hw]
    change φ (base e f f)*φ w = _ + _
    rw [← map_mul,evalId _ r,map_add,map_mul]
    rfl
  have hm : φ (delta e f r)*φ t ∈ I := Ideal.mul_mem_right _ _ (secondI _ _)
  have hpq : p ∣ q := (vanish_base φ p hb _).mp (show B q ∈ P by
    rw [← add_sub_cancel_right (B q) (φ (delta e f r)*φ t),← hE]
    exact P.sub_mem (P.mul_mem_left _ hy) (H hm))
  have hq : B q ∈ I := Ideal.mem_sup_left (mem_span_singleton.mpr (map_dvd B hpq))
  have hh : B (3*f)*y ∈ I := hE.symm ▸ I.add_mem hq hm
  obtain ⟨u,v,hc'⟩ := hc.map B
  rw [← one_mul y,← hc',add_mul,mul_right_comm u,mul_assoc v]
  exact I.add_mem (I.mul_mem_left _ (firstI _ _)) (I.mul_mem_left _ hh)

include hi hs hd
lemma elimPrime (h : Least P) (p : G) (hp : Prime p) (hb : span {p}=comap (gpMap φ) P)
    (l : List Entry) (hc : IsCoprime p (3*f)) (all : ∀ t ∈ l, cl (col φ t.1)=0)
    (hL : meets e f p l) : False := by
  have HM := (isPrime_of_prime h.pr).isMaximal h.pr.ne_zero
  let _ := Ideal.Quotient.field P
  let F := (Ideal.Quotient.mk P).comp (gpMap φ)
  let u := (⟨0,1,0⟩ : Cb e f)
  let U := Ideal.Quotient.mk P (φ u)
  have H : U^3=F (e*f^2) := by
    unfold U u
    rw [← map_pow,← map_pow,cubeU]
    rfl
  have hz (z : G) : F z=0 ↔ p ∣ z :=
    Ideal.Quotient.eq_zero_iff_mem.trans (vanish_base φ p hb z)
  obtain ⟨⟨⟨q,r⟩,v⟩,ht,hq,hr⟩ := hL _ F U hz
    (by rw [← Ideal.absNorm_eq_natCard]; exact (residue φ hi hs hd h p hp hb).1) H
  change q=p at hq
  subst q
  have hδ : φ (delta e f r) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have he : delta e f r=u-base e f r := by
      change (⟨-r,1,0⟩:Cb e f)=u-⟨r,0,0⟩
      apply Cb.eq <;> simp [u,sub_eq_add_neg,plus,opp]
    rw [he,map_sub,map_sub,sub_eq_zero]
    exact hr.symm
  exact h.nz (by rw [← identify φ hs _ _ hb hc hδ];exact all ((p,r),v) ht)

end Cb
namespace Cb
lemma dvIff {p z : G} (hp : p ≠ 0) : dv p z = true ↔ p ∣ z := by
  refine ⟨dvd_of p z hp,fun h => ?_⟩
  have ht := (mult p.norm (z*star p)).mp (by
    rw [Zsqrtd.norm_eq_mul_conj]; exact mul_dvd_mul h dvd_rfl)
  exact decide_eq_true ht

def fp (d : G) : ℕ → ℕ → G
  | 0,_ => 1
  | k+1,n => let t := fp d k (n/2)
             t*t*(if n % 2=0 then 1 else d)

lemma powFp (d : G) (n k : ℕ) (h : n < 2^k) : fp d k n = d^n := by
  induction k generalizing n with
  | zero => rw [fp,show n=0 by simp at h;omega,pow_zero]
  | succ k ih =>
    rw [pow_succ] at h
    rw [fp,ih _ (by omega)]
    split
    · rw [mul_one,← pow_add]; congr 1;omega
    · rw [← pow_add,← pow_succ];congr 1;omega

def rootsOK (p d : G) (s : List G) : Bool :=
  let q := p.norm.natAbs
  match s with
  | [] => decide (q=3*(q/3)+1 ∧ q/3 < 2^13) && !dv p (fp d 13 (q/3)-1)
  | [x] => decide (q=3*(q/3)+2) && dv p (x^3-d)
  | [x,y,z] => dv p (x+y+z) && dv p (x*y+y*z+z*x) && dv p (x*y*z-d)
  | _ => false

set_option maxHeartbeats 800000 in
lemma hit {p d : G} (hp : p ≠ 0) (L : Type) [Field L] [Finite L] (F : G →+* L)
    (u : L) (hz : ∀ z, F z=0 ↔ p ∣ z) (hq : Nat.card L=p.norm.natAbs)
    (hu : u^3=F d) (hu0 : F d ≠ 0) (s : List G) (h : rootsOK p d s) :
    ∃ r ∈ s, F r=u := by
  let _ := Fintype.ofFinite L
  rw [Nat.card_eq_fintype_card] at hq
  have dd {a : G} : dv p a = true ↔ F a=0 := (dvIff hp).trans (hz _).symm
  have e (v : L) (hv : v^3=F d) : v^(p.norm.natAbs-1)=1 := by
    rw [← hq]
    exact FiniteField.pow_card_sub_one_eq_one _ (by intro he; rw [he] at hv; simp [← hv] at hu0)
  unfold rootsOK at h
  dsimp only at h
  split at h
  next =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
    rw [powFp _ _ _ h.1.2] at h
    have ht := e u hu
    rw [show p.norm.natAbs-1=3*(p.norm.natAbs/3) by omega,pow_mul,hu] at ht
    have hv := dd.mpr (show F (d^(p.norm.natAbs/3)-1)=0 by rw [map_sub,map_one,map_pow,ht,sub_self])
    simp [hv] at h
  next x =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,dd,map_sub,map_pow,sub_eq_zero] at h
    have aux (v : L) (hv : v^3=F d) : v=(F d)^(2*(p.norm.natAbs/3)+1) := by
      rw [← hv,← pow_mul,show 3*(2*(p.norm.natAbs/3)+1)=(p.norm.natAbs-1)*2+1 by omega,
        pow_succ,pow_mul,e v hv,one_pow,one_mul]
    exact ⟨x,by simp,(aux _ h.2).trans (aux _ hu).symm⟩
  next x y z =>
    simp only [Bool.and_eq_true,dd,map_sub,map_add,map_mul,sub_eq_zero] at h
    have H : (u-F x)*(u-F y)*(u-F z) = 0 := by
      linear_combination hu - u^2*h.1.1 + u*h.1.2 - h.2
    simp only [mul_eq_zero,sub_eq_zero] at H
    rcases H with (a|a)|a
    · exact ⟨x,by simp,a.symm⟩
    · exact ⟨y,by simp,a.symm⟩
    · exact ⟨z,by simp,a.symm⟩
  · contradiction


def skip (p : G) : Bool :=
  let q := p.norm.natAbs
  decide (q ≤ 1 ∨ 6902 < q) || !dv p q.minFac || decide (q ≠ q.minFac ∧ q.minFac % 4 ≠ 3)

def fullGrid : List G := (List.range 84).flatMap fun (a : ℕ) =>
  ((List.range 84).map fun (b : ℕ) => (⟨a,b⟩:G)).filter fun p => decide (0 < p.re) && !skip p

end Cb
end SF
