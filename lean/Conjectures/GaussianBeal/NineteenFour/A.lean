import Mathlib

namespace G19
abbrev G := GaussianInt

def bad (c : G) : Prop :=
  ∃ a b : G, 2 ≤ b.norm.natAbs ∧ b.norm.natAbs ≤ 3366101259563687 ∧
    IsCoprime a c ∧ IsCoprime b c ∧ a ^ 3 + b ^ 5 = c ^ 19

def ts : List ℕ := [776, 784, 800, 808, 820, 832, 848, 872]
def reps : List G := [⟨26,10⟩,⟨28,0⟩,⟨20,20⟩,⟨28,4⟩,⟨22,18⟩,
  ⟨26,12⟩,⟨28,6⟩,⟨24,16⟩,⟨28,8⟩,⟨26,14⟩]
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
  have hn : ((-J)*b).norm.natAbs = b.norm.natAbs := by
    rw [Zsqrtd.norm_mul, show (-J).norm = 1 by decide, one_mul]
  have e : (⟨-y,x⟩ : G) = J * ⟨x,y⟩ := by
    apply Zsqrtd.ext
    · change -y = 0*x + (-1:ℤ)*1*y
      ring
    · change x = 0*y + 1*x
      ring
  rw [e]
  refine ⟨J*a,(-J)*b,by rwa [hn],by rwa [hn],(isCoprime_mul_units_left hJ hJ _ _).mpr ha,
    (isCoprime_mul_units_left hJ.neg hJ _ _).mpr h3,?_⟩
  rw [mul_pow,mul_pow,mul_pow,show J ^ 3 = -J by decide,
    show (-J)^5 = -J by decide, show J^19 = -J by decide, ← mul_add,h4]

lemma swap (x y : ℤ) (hb : bad ⟨x,y⟩) : bad ⟨y,x⟩ := by
  simpa only [neg_neg] using rot _ _ (flip _ _ hb)

lemma posIm (x y : ℤ) (hb : bad ⟨x,y⟩) : bad ⟨x,y.natAbs⟩ := by
  rcases le_total 0 y with hy|hy
  · simpa only [Int.natCast_natAbs, abs_of_nonneg hy]
  · simpa only [Int.natCast_natAbs, abs_of_nonpos hy] using flip _ _ hb

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
lemma table : ∀ x y : Fin 30, y.val ≤ x.val →
    x.val^2 + y.val^2 ∈ ts → (⟨x.val,y.val⟩ : G) ∈ reps := by decide

lemma reduce (c : G) (hc : c.norm.natAbs ∈ ts) (hb : bad c) :
    ∃ z ∈ reps, bad z := by
  obtain ⟨x,y⟩ := c
  rw [normxy] at hc
  change x.natAbs^2 + y.natAbs^2 ∈ ts at hc
  have small : ∀ n ∈ ts, n < 900 := by
    intro n hn
    simp [ts] at hn
    omega
  have h := small _ hc
  have lt (t : ℕ) (ht : t^2 < 900) : t < 30 := by nlinarith
  let u : Fin 30 := ⟨x.natAbs,lt _ (by omega)⟩
  let v : Fin 30 := ⟨y.natAbs,lt _ (by omega)⟩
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


lemma cut0 : excluded ⟨100814336,653110784⟩ ⟨⟨131603584,-107495750⟩,⟨-161477085,-196596896⟩,⟨109665590,76216110⟩⟩ 46164 := by
  exact rule _ _ _
    ⟨⟨420,-569⟩,⟨90,320⟩,⟨-640,4⟩⟩
    ⟨⟨573,-223⟩,⟨-726,-166⟩,⟨-151,-13⟩⟩
    ⟨⟨358,-161⟩,⟨380,94⟩,⟨631,60⟩⟩
    ⟨-362,-13⟩ ⟨126,-165⟩ ⟨-130,-99⟩ (by decide)

lemma cut1 : excluded ⟨481890304,-481890304⟩ ⟨⟨0,-201927487⟩,⟨-181553697,-181553697⟩,⟨382613972,0⟩⟩ 2770 := by
  exact rule _ _ _
    ⟨⟨0,344⟩,⟨146,-146⟩,⟨355,0⟩⟩
    ⟨⟨-436,436⟩,⟨-512,0⟩,⟨-167,-167⟩⟩
    ⟨⟨-457,457⟩,⟨859,0⟩,⟨-787,-787⟩⟩
    ⟨158,158⟩ ⟨0,243⟩ ⟨0,-757⟩ (by decide)

lemma cut2 : excluded ⟨0,-32768⟩ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 2478 := by
  exact scalarRule _ _ (by decide)

lemma cut3 : excluded ⟨0,-32768⟩ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 2478 := by
  exact scalarRule _ _ (by decide)

lemma cut4 : excluded ⟨-42471,54280⟩ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 2478 := by
  exact scalarRule _ _ (by decide)

lemma cut5 : excluded ⟨-434110464,1066926080⟩ ⟨⟨-112757378,-585457960⟩,⟨-200395774,-587291799⟩,⟨357741458,542571440⟩⟩ 10820 := by
  exact rule _ _ _
    ⟨⟨-427,-221⟩,⟨78,628⟩,⟨77,-68⟩⟩
    ⟨⟨-908,-608⟩,⟨84,-576⟩,⟨272,-122⟩⟩
    ⟨⟨44,-55⟩,⟨464,106⟩,⟨-1179,183⟩⟩
    ⟨-13,-310⟩ ⟨765,106⟩ ⟨-521,764⟩ (by decide)

lemma cut6 : excluded ⟨-535219712,769950208⟩ ⟨⟨357925144,-246187580⟩,⟨-446372936,-140937548⟩,⟨-130499285,419637988⟩⟩ 6846 := by
  exact rule _ _ _
    ⟨⟨120,365⟩,⟨-19,420⟩,⟨-44,-836⟩⟩
    ⟨⟨523,371⟩,⟨-266,-530⟩,⟨116,92⟩⟩
    ⟨⟨357,298⟩,⟨-170,732⟩,⟨64,620⟩⟩
    ⟨-333,-492⟩ ⟨112,-427⟩ ⟨-364,108⟩ (by decide)

lemma cut7 : excluded ⟨-535219712,769950208⟩ ⟨⟨314544415,266100812⟩,⟨175092168,397702606⟩,⟨-294386528,-114823758⟩⟩ 256292 := by
  exact rule _ _ _
    ⟨⟨-644,486⟩,⟨365,-277⟩,⟨-620,45⟩⟩
    ⟨⟨-52,-12⟩,⟨-273,-692⟩,⟨-735,202⟩⟩
    ⟨⟨182,474⟩,⟨-144,370⟩,⟨-983,339⟩⟩
    ⟨101,-109⟩ ⟨-471,-262⟩ ⟨138,-209⟩ (by decide)

lemma height (a b c : G) (hb : b.norm.natAbs ≤ 3366101259563687)
    (hc : c.norm.natAbs ≤ 872) (he : a^3+b^5=c^19) :
    ‖(a : ℂ)‖ < 11000000000000 ∧ ‖(c : ℂ)‖^19 < (10:ℝ)^28 := by
  have cast (x : G) : ‖(x : ℂ)‖^2 = (x.norm.natAbs : ℝ) := by
    rw [GaussianInt.natCast_natAbs_norm, GaussianInt.intCast_real_norm,
      Complex.normSq_eq_norm_sq]
  have hb' : ‖(b : ℂ)‖^5 < (10:ℝ)^39 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [← pow_mul, Nat.mul_comm, pow_mul, cast]
    exact_mod_cast (show b.norm.natAbs ^ 5 < (10^39 : ℕ)^2 from
      lt_of_le_of_lt (Nat.pow_le_pow_left hb 5) (by decide))
  have hc' : ‖(c : ℂ)‖^19 < (10:ℝ)^28 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [← pow_mul, Nat.mul_comm, pow_mul, cast]
    exact_mod_cast (show c.norm.natAbs ^ 19 < (10^28 : ℕ)^2 from
      lt_of_le_of_lt (Nat.pow_le_pow_left hc 19) (by decide))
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

lemma replaceSystem (ht : Function.Injective (fun z : torsion K => z^5))
    (u : (Fin (rank K) → Fin 5) → (𝓞 K)ˣ)
    (hu : ∀ i j z, u i = u j * z^5 → i = j)
    (x : (𝓞 K)ˣ) : ∃ i y, x = u i * y^5 := by
  classical
  choose s y h using fun i => classCover ht (u i)
  have hi : Function.Injective s := by
    intro i j he
    apply hu i j (y i / y j)
    rw [h i, h j, he, div_pow]
    rw [mul_assoc, mul_div_cancel]
  obtain ⟨t,w,hw⟩ := classCover ht x
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective hi t
  exact ⟨i,w / y i,by rw [hw,h i,div_pow, mul_assoc, mul_div_cancel]⟩
lemma descend (ht : Function.Injective (fun z : torsion K => z^5))
    (u : (Fin (rank K) → Fin 5) → (𝓞 K)ˣ)
    (hu : ∀ i j z, u i = u j * z^5 → i = j)
    (hc : Nat.Coprime 5 (Fintype.card (ClassGroup (𝓞 K))))
    (A W d Z : 𝓞 K) (eq : d^5 * A = W * Z)
    (I : Ideal (𝓞 K)) (hi : I^5 = Ideal.span {Z}) :
    ∃ i, ∃ (X : 𝓞 K), d^5 * A = W * ↑(u i) * X^5 := by
  have hp : (I^5).IsPrincipal := by
    rw [hi]
    exact ⟨Z,rfl⟩
  obtain ⟨x,hx⟩ := Ideal.IsPrincipal.of_isPrincipal_pow_of_coprime hc hp
  change I = Ideal.span {x} at hx
  rw [hx,Ideal.span_singleton_pow,Ideal.span_singleton_eq_span_singleton] at hi
  obtain ⟨v,hv⟩ := hi
  obtain ⟨i,y,rfl⟩ := replaceSystem ht u hu v
  refine ⟨i,x*y,?_⟩
  rw [eq,← hv,Units.val_mul,Units.val_pow_eq_pow_val]
  ring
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

lemma factor (a b c h : R) (hc : c=e*f^2*h^3) (he : a^3+b^5=c^19) :
    nm (⟨a,-(c^6*h),0⟩ : Cb e f) = -(b^5) := by
  simp only [nm]
  linear_combination he + c^18*hc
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

lemma reduce5 (φ : G →+* M) (a b c : G) (he : a^3 + b^5 = c^19) :
    φ c ^ 19 - φ a ^ 3 ∈ choices := by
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
    decide (φ c ^ 19 - x ^ 3 ∈ choices) &&
      decide (quick (quick A) * v = quick z * A)

lemma passes (φ : G →+* M) (a b c k : G) (V : Cb e f) (Y : Cb (φ e) (φ f))
    (he : a^3+b^5=c^19)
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

def pass (c k : G) (V : Cb e f) := test left c k V && test right c k V

def chooseV (W U T : Cb e f) (i j : Fin 5) := W * U^i.val * T^j.val

def check (c k : G) (W U T : Cb e f) (L : List ℕ) : Prop :=
  ∀ i j : Fin 5, pass c k (chooseV W U T i j) = true → i.val+5*j.val ∈ L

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

lemma rootBound {z : ℂ} {g : G} (h : z^3 = (g:ℂ))
    (hg : 1 ≤ g.norm ∧ g.norm ≤ 10^6) : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 10 := by
  have eq : ‖z‖^6=(g.norm:ℝ) := by
    rw [show 6=3*2 by decide,pow_mul,← norm_pow,h,sqG]
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (norm_nonneg z)
    rw [eq,one_pow]
    exact_mod_cast hg.1
  · apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (by norm_num)
    rw [eq]
    exact_mod_cast hg.2

def weight (x : Cb e f) : ℤ := 3*(x.x.norm + 100*x.y.norm + 100*x.z.norm)
lemma wtBound (X : Cb e f) {u v : ℂ} (h : ‖u‖ ≤ 10) (g : ‖v‖ ≤ 10) :
    ‖val (asVec X) u v‖^2 ≤ (weight X : ℝ) := by
  let x := (X.x : ℂ)
  let y := (X.y : ℂ)
  let z := (X.z : ℂ)
  have a : ‖x+y*u+z*v‖ ≤ ‖x‖+‖y‖*10+‖z‖*10 := by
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
  nlinarith only [sq_nonneg (‖(X.x:ℂ)‖-10*‖(X.y:ℂ)‖),
    sq_nonneg (‖(X.x:ℂ)‖-10*‖(X.z:ℂ)‖),sq_nonneg (10*‖(X.y:ℂ)‖-10*‖(X.z:ℂ)‖)]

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
    (u v : ℂ) (hu : ‖u‖ ≤ 10) (hv : ‖v‖ ≤ 10)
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
  1 ≤ (e*f^2).norm ∧ (e*f^2).norm ≤ 10^6 ∧
  1 ≤ (f*e^2).norm ∧ (f*e^2).norm ≤ 10^6 ∧ f ≠ 0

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
  obtain ⟨ulo,uhi⟩ := rootBound hu ⟨a1,a2⟩
  obtain ⟨vlo,vhi⟩ := rootBound hv ⟨a3,a4⟩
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

set_option maxHeartbeats 2000000 in
lemma close0 : Reject (e:=⟨-9,4⟩) (f:=⟨1,0⟩) ⟨26,10⟩ ⟨100814336,653110784⟩ ⟨3,0⟩
    ⟨⟨-1034232,1588862⟩,⟨-868045,-169496⟩,⟨-78474,-405078⟩⟩ := by
  exact reject _ _ _ ⟨100814336,653110784⟩ _ ⟨⟨131603584,-107495750⟩,⟨-161477085,-196596896⟩,⟨109665590,76216110⟩⟩ 46164
    (by unfold Shape; decide) (by decide) (by decide) (by decide)
    ⟨⟨112247303397853626368,-41911387974498516992⟩,by decide⟩ ⟨⟨1,0⟩,by decide⟩
    (combine (r:=⟨-512,-512⟩) (s:=⟨-736255,-539352⟩) (by decide) ⟨⟨135397,356616⟩,⟨-63,-296⟩,by decide⟩
      (evenGood ⟨⟨-512,0⟩,by decide⟩ ⟨⟨-2048,0⟩,by decide⟩ _ _)
      (oddOk (p:=97) (n:=7) (j:=1567486718875392) (by decide) (by decide) (by decide) ⟨-9,4⟩ ⟨⟨-9,-4⟩,by decide⟩ ⟨⟨65,-72⟩,by decide⟩ ⟨⟨1,0⟩,by decide⟩))
    ⟨⟨-150494037,469011968⟩,⟨-2,-1⟩,by decide⟩
    ⟨⟨1,0⟩,⟨84987451474899933067608444531471778628842,-657320723367805017473148762322284091549258⟩,by decide⟩
    ⟨⟨-299159908529387819795096097895586310842592,78178715115497097564981105197143254430940⟩,by decide⟩
    ⟨⟨-86123410182866502209992515427001592173750,-115720550010942875192277376606870122664912⟩,by decide⟩
    (by decide) (by unfold fit; decide) cut0

set_option maxHeartbeats 2000000 in
lemma close1 : Reject (e:=⟨-7,7⟩) (f:=⟨1,0⟩) ⟨28,0⟩ ⟨481890304,-481890304⟩ ⟨9,0⟩
    ⟨⟨0,27⟩,⟨27,27⟩,⟨54,0⟩⟩ := by
  exact reject _ _ _ ⟨481890304,-481890304⟩ _ ⟨⟨0,-201927487⟩,⟨-181553697,-181553697⟩,⟨382613972,0⟩⟩ 2770
    (by unfold Shape; decide) (by decide) (by decide) (by decide)
    ⟨⟨91029559914971267072,91029559914971267072⟩,by decide⟩ ⟨⟨1,0⟩,by decide⟩
    (combine (r:=⟨4096,-4096⟩) (s:=⟨117649,0⟩) (by decide) ⟨⟨38819,38819⟩,⟨-2703,0⟩,by decide⟩
      (evenGood ⟨⟨0,-4096⟩,by decide⟩ ⟨⟨0,256⟩,by decide⟩ _ _)
      (oddOk (p:=7) (n:=7) (j:=1152960) (by decide) (by decide) (by decide) ⟨7,0⟩ ⟨⟨1,0⟩,by decide⟩ ⟨⟨49,0⟩,by decide⟩ ⟨⟨-1,1⟩,by decide⟩))
    ⟨⟨-535433671,0⟩,⟨5,5⟩,by decide⟩
    ⟨⟨1,0⟩,⟨5985726488574642484211221438770662414441,5985726488574642484211221438770662414441⟩,by decide⟩
    ⟨⟨179473369288858750930397533107639806124,0⟩,by decide⟩
    ⟨⟨1154199491913491345898531227448858265173,-1154199491913491345898531227448858265173⟩,by decide⟩
    (by decide) (by unfold fit; decide) cut1

set_option maxHeartbeats 2000000 in
lemma close2 : Reject (e:=⟨0,-5⟩) (f:=⟨1,-1⟩) ⟨20,20⟩ ⟨-512000000,-512000000⟩ ⟨3,0⟩
    ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ := by
  exact reject _ _ _ ⟨0,-32768⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 2478
    (by unfold Shape; decide) (by decide) (by decide) (by decide)
    ⟨⟨0,-3276800000000000000000000⟩,by decide⟩ ⟨⟨15625,-15625⟩,by decide⟩
    (evenGood ⟨⟨-16384,-16384⟩,by decide⟩ ⟨⟨-32,32⟩,by decide⟩ _ _)
    ⟨⟨10923,0⟩,⟨0,-1⟩,by decide⟩
    ⟨⟨1,0⟩,⟨0,0⟩,by decide⟩
    ⟨⟨0,0⟩,by decide⟩
    ⟨⟨0,0⟩,by decide⟩
    (by decide) (by unfold fit; decide) cut2

set_option maxHeartbeats 2000000 in
lemma close3 : Reject (e:=⟨-1,0⟩) (f:=⟨3,-1⟩) ⟨28,4⟩ ⟨722501632,47742976⟩ ⟨3,0⟩
    ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ := by
  exact reject _ _ _ ⟨0,-32768⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 2478
    (by unfold Shape; decide) (by decide) (by decide) (by decide)
    ⟨⟨-979785150109628170764288,-3126889716575346920259584⟩,by decide⟩ ⟨⟨-1457,22049⟩,by decide⟩
    (evenGood ⟨⟨-16384,-16384⟩,by decide⟩ ⟨⟨-32,32⟩,by decide⟩ _ _)
    ⟨⟨10923,0⟩,⟨0,-1⟩,by decide⟩
    ⟨⟨1,0⟩,⟨0,0⟩,by decide⟩
    ⟨⟨0,0⟩,by decide⟩
    ⟨⟨0,0⟩,by decide⟩
    (by decide) (by unfold fit; decide) cut3

set_option maxHeartbeats 2000000 in
lemma close4 : Reject (e:=⟨-6,13⟩) (f:=⟨1,-1⟩) ⟨26,12⟩ ⟨-470875328,286850304⟩ ⟨3,0⟩
    ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ := by
  exact reject _ _ _ ⟨-42471,54280⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 2478
    (by unfold Shape; decide) (by decide) (by decide) (by decide)
    ⟨⟨1977396130056821409841152,258983162290300113649664⟩,by decide⟩ ⟨⟨7488,2816⟩,by decide⟩
    (oddOk (p:=41) (n:=7) (j:=1596985045824) (by decide) (by decide) (by decide) ⟨5,-4⟩ ⟨⟨5,4⟩,by decide⟩ ⟨⟨9,-40⟩,by decide⟩ ⟨⟨-1,3⟩,by decide⟩)
    ⟨⟨-18093,-14157⟩,⟨0,-1⟩,by decide⟩
    ⟨⟨1,0⟩,⟨0,0⟩,by decide⟩
    ⟨⟨0,0⟩,by decide⟩
    ⟨⟨0,0⟩,by decide⟩
    (by decide) (by unfold fit; decide) cut4

set_option maxHeartbeats 2000000 in
lemma close5 : Reject (e:=⟨2,-3⟩) (f:=⟨1,0⟩) ⟨24,16⟩ ⟨-434110464,1066926080⟩ ⟨3,0⟩
    ⟨⟨-50,200⟩,⟨-62,-119⟩,⟨82,32⟩⟩ := by
  exact reject _ _ _ ⟨-434110464,1066926080⟩ _ ⟨⟨-112757378,-585457960⟩,⟨-200395774,-587291799⟩,⟨357741458,542571440⟩⟩ 10820
    (by unfold Shape; decide) (by decide) (by decide) (by decide)
    ⟨⟨-128241521113467715584,-50932270314165370880⟩,by decide⟩ ⟨⟨1,0⟩,by decide⟩
    (combine (r:=⟨0,524288⟩) (s:=⟨2035,828⟩) (by decide) ⟨⟨-664,-921⟩,⟨-143861,229604⟩,by decide⟩
      (evenGood ⟨⟨262144,262144⟩,by decide⟩ ⟨⟨2,-2⟩,by decide⟩ _ _)
      (oddOk (p:=13) (n:=7) (j:=163146144) (by decide) (by decide) (by decide) ⟨2,-3⟩ ⟨⟨2,3⟩,by decide⟩ ⟨⟨-5,-12⟩,by decide⟩ ⟨⟨1,0⟩,by decide⟩))
    ⟨⟨355642027,144703488⟩,⟨0,1⟩,by decide⟩
    ⟨⟨1,0⟩,⟨-6562214551928488545908616368727920330838,2444183535492182467575704850987441647538⟩,by decide⟩
    ⟨⟨-2125032740665917382987884657925233815156,4019609895983284736621151128262000696182⟩,by decide⟩
    ⟨⟨-690719131580519921650489341206210070433,-2912297829996827595692585569117371261705⟩,by decide⟩
    (by decide) (by unfold fit; decide) cut5

set_option maxHeartbeats 2000000 in
lemma close6 : Reject (e:=⟨-10,3⟩) (f:=⟨1,0⟩) ⟨26,14⟩ ⟨-535219712,769950208⟩ ⟨3,0⟩
    ⟨⟨-328,428⟩,⟨72,236⟩,⟨107,36⟩⟩ := by
  exact reject _ _ _ ⟨-535219712,769950208⟩ _ ⟨⟨357925144,-246187580⟩,⟨-446372936,-140937548⟩,⟨-130499285,419637988⟩⟩ 6846
    (by unfold Shape; decide) (by decide) (by decide) (by decide)
    ⟨⟨41422207627203444736,267898404588905037824⟩,by decide⟩ ⟨⟨1,0⟩,by decide⟩
    (combine (r:=⟨-512,-512⟩) (s:=⟨-229229,-1274580⟩) (by decide) ⟨⟨-373417,602989⟩,⟨-21,-396⟩,by decide⟩
      (evenGood ⟨⟨-512,0⟩,by decide⟩ ⟨⟨-2048,0⟩,by decide⟩ _ _)
      (oddOk (p:=109) (n:=7) (j:=3985125283380384) (by decide) (by decide) (by decide) ⟨-10,3⟩ ⟨⟨-10,-3⟩,by decide⟩ ⟨⟨91,-60⟩,by decide⟩ ⟨⟨1,0⟩,by decide⟩))
    ⟨⟨-691706709,-100163072⟩,⟨-1,-2⟩,by decide⟩
    ⟨⟨1,0⟩,⟨29290304431402181911786855327041182552224,-127808708697754287350960514608994053583376⟩,by decide⟩
    ⟨⟨39773657988215142437104078500189767555716,44912950217998295134382466832879773704469⟩,by decide⟩
    ⟨⟨27300312104299092205154388711658366868468,-2849811661876530975984326116994922899096⟩,by decide⟩
    (by decide) (by unfold fit; decide) cut6

set_option maxHeartbeats 2000000 in
lemma close7 : Reject (e:=⟨-10,3⟩) (f:=⟨1,0⟩) ⟨26,14⟩ ⟨-535219712,769950208⟩ ⟨3,0⟩
    ⟨⟨-333242887897,-485765991756⟩,⟨139284034248,-230750823426⟩,⟨122482631268,14349636582⟩⟩ := by
  exact reject _ _ _ ⟨-535219712,769950208⟩ _ ⟨⟨314544415,266100812⟩,⟨175092168,397702606⟩,⟨-294386528,-114823758⟩⟩ 256292
    (by unfold Shape; decide) (by decide) (by decide) (by decide)
    ⟨⟨41422207627203444736,267898404588905037824⟩,by decide⟩ ⟨⟨1,0⟩,by decide⟩
    (combine (r:=⟨-512,-512⟩) (s:=⟨-229229,-1274580⟩) (by decide) ⟨⟨-373417,602989⟩,⟨-21,-396⟩,by decide⟩
      (evenGood ⟨⟨-512,0⟩,by decide⟩ ⟨⟨-2048,0⟩,by decide⟩ _ _)
      (oddOk (p:=109) (n:=7) (j:=3985125283380384) (by decide) (by decide) (by decide) ⟨-10,3⟩ ⟨⟨-10,-3⟩,by decide⟩ ⟨⟨91,-60⟩,by decide⟩ ⟨⟨1,0⟩,by decide⟩))
    ⟨⟨-691706709,-100163072⟩,⟨-1,-2⟩,by decide⟩
    ⟨⟨1,0⟩,⟨-48301728251339833197714410689019825437503118568254,28752192015126368750258344903046798008566602286347⟩,by decide⟩
    ⟨⟨21118494158174894123938938514764181036163066157316,14679198814914706998239618653460812077726086417687⟩,by decide⟩
    ⟨⟨-2118013330190072448027752513101505328021511462061,11575312998519818267116635603619068552434871470731⟩,by decide⟩
    (by decide) (by unfold fit; decide) cut7

end Cb

namespace Cb

variable {e f : G}
def ready (φ : G →+* M) (c k d e f : G) : Prop :=
  red (φ d) ≠ 0 ∧ (red (φ e)*red (φ f) = 0 → φ k=0 ∧ red (φ c) = 0)

lemma redunit (z : M) (h : red z ≠ 0) : IsUnit z :=
  isUnit_iff_exists_inv.mpr ((by decide : ∀ x : M, red x ≠ 0 → ∃ y, x*y=1) z h)

lemma select (φ : G →+* M) (a b c k d : G) (V X : Cb e f)
    (h : ready φ c k d e f) (ha : IsCoprime a c) (he : a^3+b^5=c^19)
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

def Escape (c k d : G) (W U T : Cb e f) : Prop :=
  ∃ (a b : G) (i j : Fin 5) (X : Cb e f),
    IsCoprime a c ∧ a^3+b^5=c^19 ∧ ‖(a:ℂ)‖ < 11000000000000 ∧
    chooseV W U T i j * X^5 = base e f d^5 * obj e f a k

lemma prune (c k d : G) (W U T : Cb e f) (L : List ℕ)
    (h : check c k W U T L)
    (r : ready left c k d e f ∧ ready right c k d e f)
    (hx : ∀ i j : Fin 5, i.val+5*j.val ∈ L → Reject c k d (chooseV W U T i j)) :
    ¬ Escape c k d W U T := by
  rintro ⟨a,b,i,j,X,ha,he,hs,hX⟩
  have H := h i j (Bool.and_eq_true_iff.mpr
    ⟨select left _ _ _ _ _ _ _ r.1 ha he hX,select right _ _ _ _ _ _ _ r.2 ha he hX⟩)
  exact hx i j H a X ha hs hX

end Cb

namespace Cb

variable {e f : G}
def similar (φ : G →+* M) (A V : Cb e f) : Bool :=
  let a := lift e f φ A
  let b := lift e f φ V
  let x := quick a
  let y := quick b
  if red (φ e)*red (φ f) = 0 then
    decide (x.x*y.y=y.x*x.y ∧ x.x*y.z=y.x*x.z)
  else decide (quick x*b=quick y*a)

def separate (U T : Cb e f) :=
  ∀ i j : Fin 5,
    let a := chooseV 1 U T i j
    similar left a 1 = true → similar right a 1 = true → i=0 ∧ j=0

lemma similar_of (φ : G →+* M) (A V : Cb e f) (Y : Cb (φ e) (φ f))
    (he : lift e f φ A = lift e f φ V * Y^5) : similar φ A V = true := by
  simp only [similar,quickPow]
  split
  next h =>
    have hs : (Y^5)^5 = base _ _ (Y.x^5) := by
      rw [map_pow]
      apply fifthEq
      rw [map_pow,fifthRam _ _ h]
      change (⟨red Y.x,0,0⟩ : Cb _ _) = ⟨red Y.x,red 0,red 0⟩
      rw [map_zero]
    apply decide_eq_true
    rw [he,mul_pow,hs]
    have H : base (φ e) (φ f) (Y.x^5) = ⟨Y.x^5,0,0⟩ := rfl
    rw [H]
    simp only [times,mul_zero,add_zero,zero_add]
    constructor <;> ring
  next h =>
    apply decide_eq_true
    rw [← pow_mul,← pow_mul]
    exact localTest _ _ _ he h

lemma compareUnits (φ : G →+* M) (h3 : IsUnit (φ (3:G)))
    (A V Y : Cb e f) (he : base e f 3 ^ 5 * A = V * Y^5) :
    similar φ A V = true := by
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp h3
  let L := lift e f φ
  let B := base (φ e) (φ f)
  apply similar_of φ A V (L Y * B z)
  have h := congrArg L he
  rw [map_mul,map_pow,liftBase,map_mul,map_pow] at h
  change L A = L V * (L Y * B z)^5
  rw [mul_pow, ← mul_assoc, ← h,mul_right_comm,← mul_pow,← map_mul,hz,map_one,one_pow,one_mul]

lemma noCollision (U T : Cb e f) (s : separate U T) (hu : IsUnit U) (ht : IsUnit T)
    (i j k l : Fin 5) (Y : Cb e f)
    (h : base e f 3 ^ 5 * chooseV 1 U T i j = chooseV 1 U T k l * Y^5) :
    i=k ∧ j=l := by
  have aux (a b : Fin 5) : ∃ (r : Fin 5) (n : ℕ), b.val+r.val=a.val+n*5 := by
    by_cases h' : b.val ≤ a.val
    · exact ⟨⟨a.val-b.val,by omega⟩,0,by simp; omega⟩
    · exact ⟨⟨a.val+5-b.val,by omega⟩,1,by simp; omega⟩
  obtain ⟨r,m,hm⟩ := aux i k
  obtain ⟨t,n,hn⟩ := aux j l
  have eq : base e f 3 ^ 5 * chooseV 1 U T r t = 1 * (Y*(U^m*T^n))^5 := by
    have hz : IsUnit (chooseV 1 U T k l) :=
      (isUnit_one.mul (hu.pow _)).mul (ht.pow _)
    apply hz.mul_right_inj.mp
    have q : chooseV 1 U T k l * chooseV 1 U T r t =
        chooseV 1 U T i j * (U^m*T^n)^5 := by
      simp only [chooseV,one_mul]
      rw [mul_mul_mul_comm,← pow_add,← pow_add,hm,hn,pow_add,pow_add,pow_mul,pow_mul,mul_pow]
      ring
    rw [one_mul,mul_left_comm,q,← mul_assoc,h]
    simp only [mul_pow,mul_assoc]
  obtain ⟨hr,ht'⟩ := s r t (compareUnits left (redunit _ (by decide)) _ _ _ eq)
    (compareUnits right (redunit _ (by decide)) _ _ _ eq)
  omega

end Cb

namespace Cb

variable {e f : G}
lemma unitOfNorm {U : Cb e f} (h : (nm U).norm=1) : IsUnit U := by
  have hn := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) (nm U)).mp h
  exact isUnit_of_mul_isUnit_left (by rw [adj_id]; exact hn.map (base e f) : IsUnit (U * adj U))

variable {K : Type} [Field K] [NumberField K]

structure Setup (φ : Cb e f →+* 𝓞 K) : Prop where
  inj : Function.Injective φ
  index3 : ∀ x, ∃ X, φ X = 3*x
  rank2 : rank K = 2
  tors : Function.Injective (fun z : torsion K => z^5)
  class5 : Nat.Coprime 5 (Fintype.card (ClassGroup (𝓞 K)))

def PrincipalStep (φ : Cb e f →+* 𝓞 K) (a k d : G) (W : Cb e f) :=
  ∃ (Z : 𝓞 K) (I : Ideal (𝓞 K)), φ (base e f d)^5 * φ (obj e f a k) = φ W * Z ∧
    I^5 = Ideal.span {Z}

set_option maxHeartbeats 1500000 in
lemma bridge (φ : Cb e f →+* 𝓞 K) (S : Setup φ)
    (U T : Cb e f) (un : (nm U).norm = 1 ∧ (nm T).norm = 1) (sep : separate U T)
    (a b c k d : G) (W : Cb e f) (ha : IsCoprime a c) (h : a^3+b^5=c^19)
    (hb : b.norm.natAbs ≤ 3366101259563687) (hc : c.norm.natAbs ≤ 872)
    (hp : PrincipalStep φ a k d W) : Escape c k (3*d) W U T := by
  classical
  let E := Fin.castOrderIso S.rank2
  let r := fun (i : Fin (rank K) → Fin 5) => i ∘ E.symm
  let C := fun i => chooseV 1 U T (r i 0) (r i 1)
  have hu (i) : IsUnit (φ (C i)) := by
    apply IsUnit.map
    exact (isUnit_one.mul ((unitOfNorm un.1).pow _)).mul ((unitOfNorm un.2).pow _)
  let u := fun i => (hu i).unit
  have valU (i) : (u i : 𝓞 K) = φ (C i) := rfl
  have h3 : φ (base e f 3) = 3 := by rw [map_ofNat,map_ofNat]
  have hi (i j) (x : (𝓞 K)ˣ) (hx : u i = u j * x^5) : i = j := by
    obtain ⟨Y,hY⟩ := S.index3 x
    have he : base e f 3^5 * C i = C j * Y^5 := by
      apply S.inj
      rw [map_mul,map_pow,h3,map_mul,map_pow,hY,← valU,← valU,hx,Units.val_mul,
        Units.val_pow_eq_pow_val]
      ring
    obtain ⟨h0,h1⟩ := noCollision _ _ sep (unitOfNorm un.1) (unitOfNorm un.2) _ _ _ _ _ he
    have hh : r i = r j := by
      funext t
      fin_cases t
      · exact h0
      · exact h1
    funext t
    simpa [r] using congrFun hh (E t)
  obtain ⟨Z,I,hZ,hI⟩ := hp
  obtain ⟨i,y,hy⟩ := descend S.tors u hi S.class5 _ _ _ _ hZ I hI
  obtain ⟨X,hX⟩ := S.index3 y
  refine ⟨a,b,r i 0,r i 1,X,ha,h,(height _ _ _ hb hc h).1,?_⟩
  have hW : chooseV W U T (r i 0) (r i 1) = W * C i := by
    unfold C chooseV
    rw [one_mul,mul_assoc]
  apply S.inj
  rw [hW,map_mul,map_mul,← valU,map_pow,hX,map_mul,map_pow,map_mul (base e f),
    map_mul,h3,mul_pow (3:𝓞 K) (φ (base e f d)),mul_assoc (3^5),hy]
  ring
end Cb

namespace Cb

def u0 : Cb (⟨-9,4⟩:G) ⟨1,0⟩ := ⟨⟨-1034232,1588862⟩,⟨-868045,-169496⟩,⟨-78474,-405078⟩⟩
def v0 : Cb (⟨-9,4⟩:G) ⟨1,0⟩ := ⟨⟨5,3⟩,⟨0,2⟩,⟨-1,0⟩⟩
lemma units0 : (nm u0).norm=1 ∧ (nm v0).norm=1 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma check0 : check ⟨26,10⟩ ((⟨26,10⟩:G)^6*⟨1,-1⟩)
    1 u0 v0 [1] := by unfold check; decide
set_option maxHeartbeats 2000000 in
lemma elim0 : ¬ Escape ⟨26,10⟩ ((⟨26,10⟩:G)^6*⟨1,-1⟩) ⟨3,0⟩
    1 u0 v0 := by
  apply prune _ _ _ _ _ _ _ check0 (by unfold ready; decide)
  intro i j h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = 0 := by omega
    exact close0

def u1 : Cb (⟨-7,7⟩:G) ⟨1,0⟩ := ⟨⟨3,0⟩,⟨-1,1⟩,⟨0,0⟩⟩
def v1 : Cb (⟨-7,7⟩:G) ⟨1,0⟩ := ⟨⟨0,55⟩,⟨9,25⟩,⟨7,2⟩⟩
lemma units1 : (nm u1).norm=1 ∧ (nm v1).norm=1 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma check1 : check ⟨28,0⟩ ((⟨28,0⟩:G)^6*⟨1,-1⟩)
    1 u1 v1 [] := by unfold check; decide
set_option maxHeartbeats 2000000 in
lemma elim1 : ¬ Escape ⟨28,0⟩ ((⟨28,0⟩:G)^6*⟨1,-1⟩) ⟨3,0⟩
    1 u1 v1 := by
  apply prune _ _ _ _ _ _ _ check1 (by unfold ready; decide)
  intro i j h
  simp at h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma check1t : check ⟨28,0⟩ ((⟨28,0⟩:G)^6*⟨1,-1⟩)
    ⟨⟨0,-3267⟩,⟨-1080,-1080⟩,⟨-702,0⟩⟩ u1 v1 [1] := by unfold check; decide
set_option maxHeartbeats 2000000 in
lemma elim1t : ¬ Escape ⟨28,0⟩ ((⟨28,0⟩:G)^6*⟨1,-1⟩) ⟨9,0⟩
    ⟨⟨0,-3267⟩,⟨-1080,-1080⟩,⟨-702,0⟩⟩ u1 v1 := by
  apply prune _ _ _ _ _ _ _ check1t (by unfold ready; decide)
  intro i j h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = 0 := by omega
    exact close1

def u2 : Cb (⟨0,-5⟩:G) ⟨1,-1⟩ := ⟨⟨89,180⟩,⟨93,6⟩,⟨-12,-60⟩⟩
def v2 : Cb (⟨0,-5⟩:G) ⟨1,-1⟩ := ⟨⟨0,-1⟩,⟨0,6⟩,⟨3,3⟩⟩
lemma units2 : (nm u2).norm=1 ∧ (nm v2).norm=1 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma check2 : check ⟨20,20⟩ ((⟨20,20⟩:G)^6*⟨1,-1⟩)
    1 u2 v2 [0] := by unfold check; decide
set_option maxHeartbeats 2000000 in
lemma elim2 : ¬ Escape ⟨20,20⟩ ((⟨20,20⟩:G)^6*⟨1,-1⟩) ⟨3,0⟩
    1 u2 v2 := by
  apply prune _ _ _ _ _ _ _ check2 (by unfold ready; decide)
  intro i j h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  · obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    exact close2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma check2t : check ⟨20,20⟩ ((⟨20,20⟩:G)^6*⟨1,-1⟩)
    ⟨⟨0,-297⟩,⟨0,-108⟩,⟨27,27⟩⟩ u2 v2 [] := by unfold check; decide
set_option maxHeartbeats 2000000 in
lemma elim2t : ¬ Escape ⟨20,20⟩ ((⟨20,20⟩:G)^6*⟨1,-1⟩) ⟨9,0⟩
    ⟨⟨0,-297⟩,⟨0,-108⟩,⟨27,27⟩⟩ u2 v2 := by
  apply prune _ _ _ _ _ _ _ check2t (by unfold ready; decide)
  intro i j h
  simp at h

def u3 : Cb (⟨-1,0⟩:G) ⟨3,-1⟩ := ⟨⟨0,1⟩,⟨-1,0⟩,⟨0,-1⟩⟩
def v3 : Cb (⟨-1,0⟩:G) ⟨3,-1⟩ := ⟨⟨9,0⟩,⟨1,4⟩,⟨-4,5⟩⟩
lemma units3 : (nm u3).norm=1 ∧ (nm v3).norm=1 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma check3 : check ⟨28,4⟩ ((⟨28,4⟩:G)^6*⟨1,-1⟩)
    1 u3 v3 [0] := by unfold check; decide
set_option maxHeartbeats 2000000 in
lemma elim3 : ¬ Escape ⟨28,4⟩ ((⟨28,4⟩:G)^6*⟨1,-1⟩) ⟨3,0⟩
    1 u3 v3 := by
  apply prune _ _ _ _ _ _ _ check3 (by unfold ready; decide)
  intro i j h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  · obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    exact close3

def u4 : Cb (⟨-10,1⟩:G) ⟨1,0⟩ := ⟨⟨-217,-1170⟩,⟨84,548⟩,⟨-29,-255⟩⟩
def v4 : Cb (⟨-10,1⟩:G) ⟨1,0⟩ := ⟨⟨-414,505⟩,⟨-465,815⟩,⟨-132,268⟩⟩
lemma units4 : (nm u4).norm=1 ∧ (nm v4).norm=1 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma check4 : check ⟨22,18⟩ ((⟨22,18⟩:G)^6*⟨1,-1⟩)
    1 u4 v4 [] := by unfold check; decide
set_option maxHeartbeats 2000000 in
lemma elim4 : ¬ Escape ⟨22,18⟩ ((⟨22,18⟩:G)^6*⟨1,-1⟩) ⟨3,0⟩
    1 u4 v4 := by
  apply prune _ _ _ _ _ _ _ check4 (by unfold ready; decide)
  intro i j h
  simp at h

def u5 : Cb (⟨-6,13⟩:G) ⟨1,-1⟩ := ⟨⟨-114,-195⟩,⟨73,-11⟩,⟨18,29⟩⟩
def v5 : Cb (⟨-6,13⟩:G) ⟨1,-1⟩ := ⟨⟨180,-1619⟩,⟨417,252⟩,⟨-45,243⟩⟩
lemma units5 : (nm u5).norm=1 ∧ (nm v5).norm=1 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma check5 : check ⟨26,12⟩ ((⟨26,12⟩:G)^6*⟨1,0⟩)
    1 u5 v5 [0] := by unfold check; decide
set_option maxHeartbeats 2000000 in
lemma elim5 : ¬ Escape ⟨26,12⟩ ((⟨26,12⟩:G)^6*⟨1,0⟩) ⟨3,0⟩
    1 u5 v5 := by
  apply prune _ _ _ _ _ _ _ check5 (by unfold ready; decide)
  intro i j h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  · obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    exact close4

def u6 : Cb (⟨-3,14⟩:G) ⟨1,-1⟩ := ⟨⟨-245700,-440101⟩,⟨-90225,-137850⟩,⟨-75459,-10287⟩⟩
def v6 : Cb (⟨-3,14⟩:G) ⟨1,-1⟩ := ⟨⟨-10401795,89132324⟩,⟨-24703715,-15813729⟩,⟨3186638,-13178855⟩⟩
lemma units6 : (nm u6).norm=1 ∧ (nm v6).norm=1 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma check6 : check ⟨28,6⟩ ((⟨28,6⟩:G)^6*⟨1,0⟩)
    1 u6 v6 [] := by unfold check; decide
set_option maxHeartbeats 2000000 in
lemma elim6 : ¬ Escape ⟨28,6⟩ ((⟨28,6⟩:G)^6*⟨1,0⟩) ⟨3,0⟩
    1 u6 v6 := by
  apply prune _ _ _ _ _ _ _ check6 (by unfold ready; decide)
  intro i j h
  simp at h

def u7 : Cb (⟨2,-3⟩:G) ⟨1,0⟩ := ⟨⟨-50,200⟩,⟨-62,-119⟩,⟨82,32⟩⟩
def v7 : Cb (⟨2,-3⟩:G) ⟨1,0⟩ := ⟨⟨1,0⟩,⟨-6,0⟩,⟨-3,3⟩⟩
lemma units7 : (nm u7).norm=1 ∧ (nm v7).norm=1 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma check7 : check ⟨24,16⟩ ((⟨24,16⟩:G)^6*⟨0,-2⟩)
    1 u7 v7 [1] := by unfold check; decide
set_option maxHeartbeats 2000000 in
lemma elim7 : ¬ Escape ⟨24,16⟩ ((⟨24,16⟩:G)^6*⟨0,-2⟩) ⟨3,0⟩
    1 u7 v7 := by
  apply prune _ _ _ _ _ _ _ check7 (by unfold ready; decide)
  intro i j h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = 0 := by omega
    exact close5

def u8 : Cb (⟨-9,5⟩:G) ⟨1,0⟩ := ⟨⟨4,9⟩,⟨-1,-4⟩,⟨0,2⟩⟩
def v8 : Cb (⟨-9,5⟩:G) ⟨1,0⟩ := ⟨⟨-28,-9⟩,⟨-1,-1⟩,⟨-6,3⟩⟩
lemma units8 : (nm u8).norm=1 ∧ (nm v8).norm=1 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma check8 : check ⟨28,8⟩ ((⟨28,8⟩:G)^6*⟨1,-1⟩)
    1 u8 v8 [] := by unfold check; decide
set_option maxHeartbeats 2000000 in
lemma elim8 : ¬ Escape ⟨28,8⟩ ((⟨28,8⟩:G)^6*⟨1,-1⟩) ⟨3,0⟩
    1 u8 v8 := by
  apply prune _ _ _ _ _ _ _ check8 (by unfold ready; decide)
  intro i j h
  simp at h

def u9 : Cb (⟨-10,3⟩:G) ⟨1,0⟩ := ⟨⟨-328,428⟩,⟨72,236⟩,⟨107,36⟩⟩
def v9 : Cb (⟨-10,3⟩:G) ⟨1,0⟩ := ⟨⟨-333242887897,-485765991756⟩,⟨139284034248,-230750823426⟩,⟨122482631268,14349636582⟩⟩
lemma units9 : (nm u9).norm=1 ∧ (nm v9).norm=1 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma check9 : check ⟨26,14⟩ ((⟨26,14⟩:G)^6*⟨1,-1⟩)
    1 u9 v9 [1,5] := by unfold check; decide
set_option maxHeartbeats 2000000 in
lemma elim9 : ¬ Escape ⟨26,14⟩ ((⟨26,14⟩:G)^6*⟨1,-1⟩) ⟨3,0⟩
    1 u9 v9 := by
  apply prune _ _ _ _ _ _ _ check9 (by unfold ready; decide)
  intro i j h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = 0 := by omega
    exact close6
  · obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact close7
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
lemma sep0 : separate u0 v0 := by unfold separate; decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
lemma sep1 : separate u1 v1 := by unfold separate; decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
lemma sep2 : separate u2 v2 := by unfold separate; decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
lemma sep3 : separate u3 v3 := by unfold separate; decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
lemma sep4 : separate u4 v4 := by unfold separate; decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
lemma sep5 : separate u5 v5 := by unfold separate; decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
lemma sep6 : separate u6 v6 := by unfold separate; decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
lemma sep7 : separate u7 v7 := by unfold separate; decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
lemma sep8 : separate u8 v8 := by unfold separate; decide
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
lemma sep9 : separate u9 v9 := by unfold separate; decide

end Cb
end G19
