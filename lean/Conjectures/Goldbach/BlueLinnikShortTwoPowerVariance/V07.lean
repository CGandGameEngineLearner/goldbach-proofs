import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.V06
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletBook
-- SPDX-License-Identifier: Apache-2.0
/-
Source: Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual,
contributed by @quietsmile, commit c2bccb448e7789569ae89675e0cd08da77cf2cee.
VioletLaw, VioletVerifier, VioletSolo.
Regrouped proof sections and shared their local declarations. The ledger
is imported through the compatible short-variance modules.
-/

namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}
open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)

section
/- LotusPrice -/
variable {I : Type} [Fintype I] {p q m V J : ℝ}

structure Price where
  p : ℝ
  β : ℝ
  γ : ℝ
  k : ℝ
  pos : 0 < p
  slope : 0 ≤ β
  floor : 0 ≤ γ
  safe : 0.398 < k
  rho : Mix
  tax : Mix

def Price.z (F : Price) (R : Bed) (o : Leaf) := F.rho.value o (Z R o F.k)
def Price.taxed (F : Price) (R : Bed) (o : Leaf) := F.tax.value o (Z R o F.k)
def Price.due (F : Price) (R : Bed) (o : Leaf) :=
  o.Y - F.β*(1.18*F.taxed R o-(F.taxed R o)^2) - F.γ

def Leaf.orbit (o : Leaf) := o.m+0.4*o.V+0.15*o.J

structure Couple (R : Bed) (o o' : Leaf) (k : ℝ) : Prop where
  means : o.m+o'.m ≤ 1.350733
  motion : o.orbit+o'.orbit ≤ 1.670305
  twice : o.m+2*o.V+(o'.m+2*o'.V) ≤ 3.198811
  weight : o.V+o'.V ≤ 1.000001
  selected : Z R o k + Z R o' k ≤ 1.000001
  shared : ∃ r : ℝ, Close R o o' r

open Balsam (Plane)
variable [NeZero n] {A B : Plane 3 n}

def Price.offer (F : Price) (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (W : Point n)
    (A B : Plane 3 n) : OfferAt n where
  rho := (F.rho.pdf b W hn F.safe).law
  tax := (F.tax.pdf b W hn F.safe).law
  sigma := (Aspen.Violet.corrected b W F.safe).law
  field := gauge hn b W |>.field
  width := fun _ => 1
  gauge := gauge hn b W
  second := Balsam.empty 2 n
  smooth := Balsam.empty 2 n
  raw := A
  filtered := B
  p := F.p/gain
  β := F.β/gain
  γ := F.γ/gain
  pos := div_pos F.pos Linnik2.Violet.gain_pos
  slope := div_nonneg F.slope Linnik2.Violet.gain_pos.le
  floor := div_nonneg F.floor Linnik2.Violet.gain_pos.le

lemma Price.debit (F : Price) (hn : 12 ∣ n) :
    Aspen.Violet.debit W (F.offer hn b W A B) u = F.due (bed b W) (leaf b W u) := by
  simp only [Aspen.Violet.debit,offer,due,trimmed,taxed,mul_div_cancel₀ _ Linnik2.Violet.gain_pos.ne']
  rw [Mix.read F.tax hn F.safe]
  rfl

lemma Price.score (F : Price) (hn : 12 ∣ n) :
    (F.offer hn b W A B).z u = F.z (bed b W) (leaf b W u) := F.rho.read hn F.safe

end
section
/- Yside IrisAxis -/
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

namespace IrisDual
open Linnik2.Lotus.IrisDual (twoRate quad_scale pair_scale QuadRule lift_square trimQ)
open Balsam (Wing Plane)
def high (b : (ZMod 35)ˣ) (W : Point n) (u : Fin n → ℝ) :=
  quad (Madrone.Violet.bin b W) (centre u)

structure Side (b : (ZMod 35)ˣ) (W : Point n) (x : ℝ) (cost : Leaf → ℝ)
    (A : Plane 2 n) : Prop where
  head : ∀ u, valid u → twoRate x * A.base u = high b W u
  extra : ∀ u, valid u → A.extra u = cost (leaf b W u)

lemma side_head {A : Plane 2 n} {F : Wing n} (hx : 0 ≤ x) (K : Balsam.Q n)
    (ha : F.Represents 2 (fun u => quad (scale x K) (centre u)) A) (hu : valid u) :
    twoRate x * A.base u = quad K (centre u) := by
  rw [twoRate,mul_assoc,(ha hu).1]
  change pad x * quad (scale x K) (centre u) = _
  rw [quad_scale,mul_div_cancel₀ _ (pad_pos hx).ne']

lemma raw_side (b : (ZMod 35)ˣ) (W : Point n) :
    ∃ A, Side b W ((bed b W).B^2) (fun _ => 0) A := by
  let K := Madrone.Violet.bin b W
  have h : var K ≤ (bed b W).B^2 := by
    rw [bed,sq_sqrt (dot_nonneg _)]
    exact (Balsam.dot_self K).symm.le
  obtain ⟨A,hA⟩ := Wing.raw_square _ (norm_scaled h)
  refine ⟨A,fun u hu => side_head (sq_nonneg _) K hA hu,?_⟩
  exact fun u hu => Wing.raw_extra hA hu

lemma smooth_side (b : (ZMod 35)ˣ) (W : Point n) :
    ∃ A, Side b W ((bed b W).P^2) slow A := by
  let K := Madrone.Violet.bin b W
  let σ := finRotate n
  have h : var (pair σ K) ≤ (bed b W).P^2 := by
    rw [bed,sq_sqrt (dot_nonneg _)]
    exact (Balsam.dot_self _).symm.le
  have ht := norm_scaled h
  rw [←pair_scale] at ht
  obtain ⟨A,hA⟩ := Wing.smoothed_square σ _ ht
  refine ⟨A,fun u hu => side_head (sq_nonneg _) K hA hu,?_⟩
  intro u hu
  rw [Wing.smooth_extra _ hA hu,slow,leaf_J]

end IrisDual

end
section
/- IrisTandem -/
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

namespace IrisDual
open Linnik2.Lotus.IrisDual (twoRate quad_scale pair_scale QuadRule lift_square trimQ)
open Balsam (Plane)
variable {S T X Y Z L N C : ℝ} {A B : Plane 2 n} {cost : Leaf → ℝ}
def upper (b : (ZMod 35)ˣ) (W : Point n) (u : Fin n → ℝ) :=
  max 0 (high b W u)

lemma Side.joint (ha : Side b W x cost A) (hx : 0 ≤ x) (hr : x ≤ 110)
    (hu : valid u) (hv : valid v) (h : A.Price eps u v z) :
    ∃ r : ℝ, |r| ≤ √(cost (leaf b W u)+eps)*√(cost (leaf b W v)+eps) ∧
      QuadRule x (upper b W u) (upper b W v)
      ((leaf b W u).S+cost (leaf b W u)) ((leaf b W v).S+cost (leaf b W v)) z r := by
  obtain ⟨r,hr',hh⟩ := h
  rw [Plane.capacity,ha.extra _ hu,ha.extra _ hv] at hr'
  refine ⟨r,hr',?_⟩
  simp only [Plane.diagFee,Plane.scale,ha.extra _ hu,ha.extra _ hv] at hh
  rw [upper,upper,←ha.head _ hu,←ha.head _ hv]
  have he := eps_pos
  exact (lift_square hx hr hh).positive (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (by positivity)

structure Sides (b : (ZMod 35)ˣ) (W : Point n) (A B : Plane 2 n) : Prop where
  raw : Side b W ((bed b W).B^2) (fun _ => 0) A
  smooth : Side b W ((bed b W).P^2) slow B

structure Squares (R : Bed) (o o' : Leaf) (L N z : ℝ) : Prop where
  raw : ∃ r, |r| ≤ eps ∧ QuadRule (R.B^2) L N o.S o'.S z r
  smooth : ∃ r, |r| ≤ √(slow o+eps)*√(slow o'+eps) ∧
    QuadRule (R.P^2) L N o.G o'.G z r

theorem sides (b : (ZMod 35)ˣ) (W : Point n) : ∃ A B, Sides b W A B := by
  obtain ⟨A,hA⟩ := raw_side b W
  obtain ⟨B,hB⟩ := smooth_side b W
  exact ⟨A,B,hA,hB⟩

lemma Sides.both (h : Sides b W A B) (hR : (bed b W).Legal)
    (hu : valid u) (hv : valid v) (ha : A.Price eps u v z) (hb : B.Price eps u v z) :
    Squares (bed b W) (leaf b W u) (leaf b W v) (upper b W u) (upper b W v) z := by
  have hB : (bed b W).B^2 ≤ 110 := by
    linarith only [hR.inner.high,hR.sum,hR.q,hR.c,sq_nonneg ((bed b W).P)]
  have hP : (bed b W).P^2 ≤ 110 := by
    linarith only [hR.inner.high,hR.sum,hR.q,hR.c,sq_nonneg ((bed b W).B)]
  refine ⟨?_,h.smooth.joint (sq_nonneg _) hP hu hv hb⟩
  simpa only [zero_add,add_zero,Real.mul_self_sqrt eps_pos.le] using!
    h.raw.joint (sq_nonneg _) hB hu hv ha

end IrisDual

end
section
/- IrisLimit -/
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

namespace IrisDual
open Linnik2.Lotus.IrisDual (twoRate quad_scale pair_scale QuadRule lift_square trimQ)
open Larch (fourPay threePay extraPay plusPay)
def four (R : Bed) (o : Leaf) (q : ℝ) (t : ℝ) :=
  let x := o.m*t
  fourPay R.D o.m o.V o.y o.w (max o.B (-0.051*o.S)+q) o.total (o.bend R (2*(o.m-x))) x

structure Limit (R : Bed) (o : Leaf) (q : ℝ) : Prop where
  cap : o.Y ≤ R.D
  a : o.Y ≤ four R o q 0
  b : o.Y ≤ four R o q 0.16
  c : o.Y ≤ four R o q 0.33
  d : o.Y ≤ four R o q 0.5
  three : o.Y ≤ threePay R.D o.m o.y (max o.B (-0.051*o.S)+q) o.total
  edge : 1/3 ≤ o.m → o.Y ≤ extraPay R.D o.m o.y (max o.B (-0.051*o.S)+q) o.total
  plus : 3/8 ≤ o.m → o.Y ≤ plusPay R.D o.m o.V o.y o.w (max o.B (-0.051*o.S)+q) o.total (o.bend R (-1/2))

variable [NeZero n]
lemma high_cost (hW : Regular W) :
    two W (centre u) ≤ max (leaf b W u).B (-0.051*(leaf b W u).S)+upper b W u := by
  rw [Madrone.Violet.two_eq (f:=centre u) b hW (Larch.mass_zero u)]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

lemma high_box (b : (ZMod 35)ˣ) (W : Point n) (u : Fin n → ℝ) :
    0 ≤ upper b W u ∧ upper b W u ≤ (bed b W).cover (leaf b W u).S (leaf b W u).J := by
  rw [leaf_S,leaf_J]
  have h : 0 ≤ var (centre u) := expect_nonneg fun _ _ => sq_nonneg _
  have h' := Tamarack.energy_nn (finRotate n) (centre u)
  exact ⟨le_max_left _ _,max_le (le_min (mul_nonneg (sqrt_nonneg _) h)
      (mul_nonneg (sqrt_nonneg _) h')) (le_min (quad_le _ _) (smooth_le _ _ _))⟩

lemma scan (hn : 12 ∣ n) (hW : Regular W) (hu : valid u) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : (leaf b W u).Y ≤ fourPay (base W) (plain n u) (squared n u) (tilt W u)
        (tilt W (sqv u)) (two W (centre u)) (three W (centre u))
        (two W (Larch.bend u (plain n u*t))) (plain n u*t)) :
    (leaf b W u).Y ≤ four (bed b W) (leaf b W u) (upper b W u) t := by
  have hm := (Mulberry.mean_mem hu).1
  have hl := cut_le hn b hW hu (2*(plain n u-plain n u*t))
  rw [←Larch.bend_cut] at hl
  exact h.trans (mono_four ⟨mul_nonneg hm ht.1,mul_le_of_le_one_right hm ht.2⟩
    (high_cost hW) (leaf_three hW) hl)

theorem limit (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (hW : Regular W) (hu : valid u) :
    Limit (bed b W) (leaf b W u) (upper b W u) := by
  have h := (Madrone.Violet.menu_eq u hW).le
  simp only [Larch.pick,le_min_iff] at h
  obtain ⟨hc,⟨ha,hb⟩,⟨hd,he⟩,h₃,h₄,h₅⟩ := h
  have hq := high_cost (b:=b) (u:=u) hW
  have ht := leaf_three (b:=b) (u:=u) hW
  have hl := cut_le hn b hW hu (-1/2)
  rw [←Larch.rise_cut] at hl
  exact ⟨hc,scan hn hW hu (by constructor <;> norm_num) ha,
    scan hn hW hu (by constructor <;> norm_num) hb,
    scan hn hW hu (by constructor <;> norm_num) hd,
    scan hn hW hu (by constructor <;> norm_num) he,
    h₃.trans (mono_three (Mulberry.mean_mem hu).1 hq ht),
    fun hp => h₄.trans (mono_extra hp hq ht),fun hp => h₅.trans (mono_plus hp hq ht hl)⟩

end IrisDual

end
end
end Linnik2.Lotus.Violet

namespace Linnik2.Lotus.Violet.Lupin
open Finset Real
open Finch.Gannet.Canopy.Mulberry (error)
open Cinnamon (time)
open scoped Classical BigOperators
noncomputable section

/- Yphase -/
def column (r : Fin 12) : (ZMod 35)ˣ := (ZMod.unitOfCoprime 33 (by decide))^r.val

lemma col_key : ∀ r, Caper.clockKey (column r).val = Mint.mul r * (Mint.start false:ℕ) :=
  by decide +kernel

def NUM : Fin 12 → ℤ := ![153357559,66380515,-45436323,-88310567,-203252681,-129814365,
   -133562963,-52501367,58169319,61123795,181981357,133209753]
def coeff (r : Fin 12) : ℝ := NUM r /16128384

lemma cert_l : ∀ t : Fin 12, (∑ r : Fin 12, |NUM (r-t)|) ≤ 82*16128384 := by
  decide +kernel
lemma cert_m : ∀ t i : Fin 12,
    (∑ r : Fin 12, NUM (r-t) * Mint.stem false (i-r)) =
    (if t = i then 11 else -1) * (1344032*735) := by decide +kernel

lemma coeff_mass (t : Fin 12) : (∑ r : Fin 12, |coeff (r-t)|) ≤ 82 := by
  have h : (↑(∑ r : Fin 12, |NUM (r-t)|) : ℝ) ≤ 82*16128384 := by exact_mod_cast cert_l t
  simp only [Int.cast_sum,Int.cast_abs] at h
  simp only [coeff,abs_div,abs_of_pos (by norm_num : (0:ℝ)<16128384),←sum_div]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<16128384)).mpr h

lemma phase_key {n : ℕ} (r : Fin 12) (i : Fin n) :
    Balsam.phase (column r) i = Mint.stem false (time 12 i-r) / (735:ℝ) := by
  rw [Balsam.phase,col_key,←Mint.core,←Mint.score_orbit false r (time 12 i-r),sub_add_cancel]

lemma indicator {n : ℕ} (t : Fin 12) (i : Fin n) :
    (if t = time 12 i then (1:ℝ) else 0) =
    1/12 + ∑ r : Fin 12, coeff (r-t) * Balsam.phase (column r) i := by
  have he := congrArg (fun z : ℤ => (z:ℝ)) (cert_m t (time 12 i))
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_ite,Int.cast_neg,Int.cast_one,Int.cast_ofNat] at he
  simp only [phase_key,coeff,div_mul_div_comm,←sum_div]
  split_ifs at * <;> linarith only [he]

variable {d n : ℕ} {f : Fin n → ℝ} {c : Fin d → Fin n} {a : ℝ}

lemma error_bound (h : 0 ≤ a) (h₀ : |error f c| ≤ a)
    (h₁ : ∀ r, |error (fun i => Balsam.phase (column r) i*f i) c| ≤ a) (t : Fin 12) :
    |error (fun i => (if t = time 12 i then (1:ℝ) else 0) * f i) c| ≤ 83*a := by
  have eq : error (fun i => (if t = time 12 i then (1:ℝ) else 0) * f i) c =
      (1/12)*error f c + ∑ r, coeff (r-t)*error (fun i => Balsam.phase (column r) i*f i) c := by
    simp only [indicator,error,add_mul,sum_mul,mul_assoc,expect_add_distrib,expect_sum_comm,
      ←mul_expect,mul_sub,sum_sub_distrib]
    ring
  rw [eq]
  refine (abs_add_le ..).trans ?_
  have ht : |∑ r, coeff (r-t)*error (fun i => Balsam.phase (column r) i*f i) c| ≤ 82*a := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun i => |coeff (i-t)| * a) fun i _ => ?_).trans ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h₁ i) (abs_nonneg _)
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right (coeff_mass t) h
  rw [abs_mul,abs_of_pos (by norm_num : 0 < (1:ℝ)/12)]
  linarith only [h,h₀,ht]

lemma transfer (h : 0 ≤ a) (h₀ : |error f c| ≤ a)
    (h₁ : ∀ r, |error (fun i => Balsam.phase (column r) i*f i) c| ≤ a)
    (H : Fin 12 → ℝ) (hh : ∀ t, |H t| ≤ 1) :
    |error (fun i => H (time 12 i)*f i) c| ≤ 996*a := by
  let z (t : Fin 12) (i : Fin n) := (if t = time 12 i then (1:ℝ) else 0)*f i
  have he (i : Fin n) : H (time 12 i)*f i = ∑ t, H t*z t i := by simp [z]
  have eq : error (fun i => H (time 12 i)*f i) c = ∑ t, H t*error (z t) c := by
    simp only [error,he,expect_sum_comm,←mul_expect,mul_sub,sum_sub_distrib]
  rw [eq]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun _ => 83*a) fun t _ => ?_).trans ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hh t)).trans (error_bound h h₀ h₁ t)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

end
end Linnik2.Lotus.Violet.Lupin

namespace Linnik2.Lotus.Violet
open Finset Real
open Blue hiding amount
open Finch.Gannet.Canopy hiding base
open scoped BigOperators Classical
noncomputable section
open Briar (Point)
open Cinnamon (avg4)
open Linnik2.Violet (gain window)
open Redwood (ValidPrice Ready menu net)
open Banyan (OfferAt)
open Madrone (Regular)
open Madrone.Violet (base amount wall root gap restCost)
open Balsam (dot dot_nonneg)
variable {n : ℕ} {b : (ZMod 35)ˣ} {W : Point n}
variable {u v : Fin n → ℝ} {a d t x y r s : ℝ}
open Finch.Pine (Law)
open Heron (Pack)
open Redwood (slice cost)
variable {f g : Fin n → ℝ}
open Aspen.Violet (band extra)
open Mulberry (centre)
open Balsam (quad cube)
open Tamarack (pair triple rough energy)
open Larch (var sqv)
open Madrone.Violet (two three tilt)
variable {I : Type} [Fintype I] {z p q m V J : ℝ}

section
/- Ywatch LupinListen -/
namespace Lupin
open Balsam (watch fine fine_pos)
open Mulberry (error)
variable [NeZero n] {d : ℕ} {c : Fin d → Fin n} {hn : 12 ∣ n}

lemma root_precise (hn : 12 ∣ n) (b : (ZMod 35)ˣ) :
    (𝔼 i : Fin n, root b i ^ 2) = 2726592/(12*2765^2) := by
  obtain ⟨e,r,h⟩ := Mint.Violet.score_exists (Caper.valid35 b).1 (Caper.valid35 b).2.1
    (Caper.valid35 b).2.2
  have he : (𝔼 i : Fin n, root b i ^ 2) = (𝔼 i, Mint.Violet.core e i ^ 2) := by
    unfold root
    rw [Cinnamon.time_mean hn (fun a => (Mint.Violet.score (Caper.clockKey b.val) a)^2)]
    exact Fintype.expect_equiv (Equiv.subRight r) _ _ (fun i => congrArg (· ^ 2) (h i))
  rw [he]
  simp only [Mint.Violet.core,expect_eq_sum_div_card,card_univ,Fintype.card_fin,
    div_pow,←sum_div,←Int.cast_pow,←Int.cast_sum,Mint.Violet.square_stem]
  norm_num

omit [NeZero n] in
lemma A_le {R : Bed} (h : R.Legal) : R.A ≤ 32 := by
  unfold Bed.A
  linarith only [h.inner.first,h.inner.corr,sq_nonneg (R.l-5.3)]

omit [NeZero n] in
lemma plain_old (b₁ : (ZMod 35)ˣ) (h : (watch (gauge hn b W)).record fine u c) (p : Fin 7) (q : Fin 5) :
    |error (fun i => Madrone.root b₁ i^q.val * u i^p.val) c| ≤ fine := by
  simpa only [error,watch,Balsam.listen,Balsam.phase,Bool.false_eq_true,↓reduceIte,
    one_mul,Madrone.root] using h.error_le fine_pos (b₁,p,q,false)

lemma wall_old (b₁ : (ZMod 35)ˣ) (h : (watch (gauge hn b W)).record fine u c)
    (hR : (bed b W).Legal) (p : Fin 7) (q : Fin 5) :
    |error (fun i => wall W i * (Madrone.root b₁ i^q.val * u i^p.val)) c| ≤ 6*fine := by
  have he := h.error_le fine_pos (b₁,p,q,true)
  have ha := A_nonneg hn b W
  have hp := pad_pos ha
  have hm : pad (bed b W).A ≤ 6 := by
    have hsq := pad_sq ha
    apply le_of_sq_le_sq _ (by norm_num)
    rw [hsq]
    unfold eps
    linarith only [A_le hR]
  simp only [watch,Balsam.listen,Balsam.phase,error,gauge,Aspen.supply_self,
    scale,↓reduceIte,div_mul_eq_mul_div,←expect_div,←sub_div,abs_div,abs_of_pos hp] at he
  refine ((div_le_iff₀ hp).mp he).trans ?_
  rw [mul_comm fine]
  exact mul_le_mul_of_nonneg_right hm fine_pos.le

lemma power_cap (b : (ZMod 35)ˣ) (q : Fin 5) (t : Fin 12) :
    |Mint.Violet.score (Caper.clockKey b.val) t ^ q.val| ≤ 1 := by
  rw [abs_pow]
  apply pow_le_one₀ (abs_nonneg _)
  obtain ⟨h₃,h₅,h₇⟩ := Caper.valid35 b
  obtain ⟨r,i,h⟩ := Mint.Violet.score_exists h₃ h₅ h₇
  rw [h,abs_le]
  have ha := Mint.Violet.ranged r (t-i)
  constructor <;> linarith only [ha.1,ha.2]

omit [NeZero n] in
lemma plain_read (h : (watch (gauge hn b W)).record fine u c) (p : Fin 7) (q : Fin 5) :
    |error (fun i => root b i^q.val * u i^p.val) c| ≤ 996*fine := by
  apply transfer (f:=fun i => u i^p.val) fine_pos.le _ _ _ (power_cap b q)
  · simpa only [Fin.val_zero,pow_zero,one_mul] using plain_old b h p 0
  intro r
  simpa only [Fin.val_one,pow_one,Madrone.root,Balsam.phase] using plain_old (column r) h p 1

lemma wall_read (h : (watch (gauge hn b W)).record fine u c)
    (hR : (bed b W).Legal) (p : Fin 7) (q : Fin 5) :
    |error (fun i => wall W i * (root b i^q.val * u i^p.val)) c| ≤ 996*(6*fine) := by
  have h₀ : |error (fun i => wall W i * u i^p.val) c| ≤ 6*fine := by
    simpa only [Fin.val_zero,pow_zero,one_mul] using wall_old b h hR p 0
  have h₁ (r) : |error (fun i => Balsam.phase (column r) i*(wall W i * u i^p.val)) c| ≤ 6*fine := by
    simpa only [Fin.val_one,pow_one,Madrone.root,Balsam.phase,mul_left_comm (wall W _)]
      using wall_old (column r) h hR p 1
  simpa only [root,mul_left_comm (wall W _)]
    using transfer (by norm_num [fine]) h₀ h₁ _ (power_cap b q)

end Lupin

end
section
/- LupinReads -/
namespace Lupin
open Balsam (watch fine fine_pos)
open Mulberry (error)
variable {d : ℕ} {c : Fin d → Fin n} {hn : 12 ∣ n}
def fuzz : ℝ := 0.000000000001

structure Sight (o : Leaf) (u g a : Fin d → ℝ) : Prop where
  box : ∀ i, u i ∈ Set.Icc (0:ℝ) 1
  m : |(𝔼 i, u i) - o.m| ≤ fuzz
  V : |(𝔼 i, u i^2) - o.V| ≤ fuzz
  H : |(𝔼 i, u i^3) - o.H| ≤ fuzz
  K : |(𝔼 i, u i^4) - o.K| ≤ fuzz
  y₀ : |(𝔼 i, g i*u i) - o.y₀| ≤ fuzz
  w₀ : |(𝔼 i, g i*u i^2) - o.w₀| ≤ fuzz
  y : |(𝔼 i, a i*u i) - o.y| ≤ fuzz
  w : |(𝔼 i, a i*u i^2) - o.w| ≤ fuzz

variable [NeZero n]
lemma sight (h : (watch (gauge hn b W)).record fine u c)
    (hR : (bed b W).Legal) (hu : valid u) :
    Sight (leaf b W u) (u ∘ c) (root b ∘ c) (wall W ∘ c) := by
  have h₁ (p : Fin 7) (q : Fin 5) := (plain_read h p q).trans
    (show 996*fine ≤ fuzz by norm_num [fine,fuzz])
  have h₂ (p : Fin 7) := (wall_read h hR p 0).trans
    (show 996*(6*fine) ≤ fuzz by norm_num [fine,fuzz])
  refine ⟨fun i => hu.2 _,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [error,Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_mul] using! h₁ 1 0
  · simpa only [error,Fin.val_zero,pow_zero,one_mul] using! h₁ 2 0
  · simpa only [error,Fin.val_zero,pow_zero,one_mul] using! h₁ 3 0
  · simpa only [error,Fin.val_zero,pow_zero,one_mul] using! h₁ 4 0
  · simpa only [error,Fin.val_one,pow_one] using! h₁ 1 1
  · simpa only [error,Fin.val_one,pow_one] using! h₁ 2 1
  · simpa only [error,Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_mul] using! h₂ 1
  simpa only [error,Fin.val_zero,pow_zero,one_mul] using! h₂ 2

end Lupin

end
section
/- LupinPools -/
namespace Lupin
open Balsam (watch fine fine_pos)
open Mulberry (error)
variable {d : ℕ} {c : Fin d → Fin n} {hn : 12 ∣ n}
def rms : ℝ := 2726592/(12*2765^2)

structure Fields (R : Bed) (g a : Fin d → ℝ) : Prop where
  box : ∀ i, g i ∈ Set.Icc (-0.225:ℝ) 0.271
  g0 : |𝔼 i, g i| ≤ fuzz
  a0 : |𝔼 i, a i| ≤ fuzz
  gg : |(𝔼 i, g i^2) - rms| ≤ fuzz
  ag : |(𝔼 i, a i*g i) - (rms+0.17240*R.l)| ≤ fuzz
  aa : (𝔼 i, a i^2) ≤ R.A + 0.000000001

variable [NeZero n]

lemma mixed_base (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (W : Point n) :
    (𝔼 i, wall W i * root b i) = rms+0.17240*(bed b W).l := by
  rw [←corr_eq]
  have e (i : Fin n) : wall W i * root b i = root b i^2+root b i * gap b W i := by
    unfold gap
    ring
  simp only [e,expect_add_distrib,root_precise hn,rms,Balsam.dot]

lemma wall_bound (h : (watch (gauge hn b W)).record fine u c)
    (hR : (bed b W).Legal) :
    (𝔼 i, (wall W ∘ c) i^2) ≤ (bed b W).A + 0.000000001 := by
  have h₁ := h.2
  have ha := A_nonneg hn b W
  have hp := add_pos_of_nonneg_of_pos ha eps_pos
  change (𝔼 i, (gauge hn b W).field n (c i)^2) ≤ 1+fine at h₁
  simp only [gauge,Aspen.supply_self,scale,div_pow,←expect_div,pad_sq ha] at h₁
  refine ((div_le_iff₀ hp).mp h₁).trans ?_
  have h₂ := A_le hR
  unfold eps fine
  linarith only [h₂]

lemma fields (h : (watch (gauge hn b W)).record fine u c)
    (hR : (bed b W).Legal) :
    Fields (bed b W) (root b ∘ c) (wall W ∘ c) := by
  have h₁ (q : Fin 5) := (plain_read h 0 q).trans
    (show 996*fine ≤ fuzz by norm_num [fine,fuzz])
  have h₂ (q : Fin 5) := (wall_read h hR 0 q).trans
    (show 996*(6*fine) ≤ fuzz by norm_num [fine,fuzz])
  refine ⟨fun i => Aspen.Violet.range_root _ _,?_,?_,?_,?_,wall_bound h hR⟩
  · simpa only [error,Fin.val_zero,Fin.val_one,pow_one,pow_zero,mul_one,
      Aspen.Violet.root_zero hn,sub_zero] using! h₁ 1
  · simpa only [error,Fin.val_zero,pow_zero,mul_one,Aspen.Violet.wall_zero,sub_zero] using! h₂ 0
  · have he := h₁ 2
    simp only [error,Fin.val_zero,pow_zero,mul_one] at he
    unfold rms
    rw [←root_precise hn b]
    exact he
  simpa only [error,Fin.val_zero,Fin.val_one,pow_one,pow_zero,mul_one,
    mixed_base hn] using! h₂ 1

end Lupin

end
section
/- LupinDisk -/
namespace Lupin
open Balsam (watch fine fine_pos cross AtSample)
variable {R : Bed} {o o' : Leaf}

structure Disk (R : Bed) (o o' : Leaf) (z : ℝ) (d : ℕ) (u v g a : Fin d → ℝ) : Prop where
  left : Sight o u g a
  right : Sight o' v g a
  field : Fields R g a
  joint : ∀ i, u i^2+v i^2 ≤ 1+fine^2
  cov : |(𝔼 i, u i*v i) - (o.m*o'.m+z)| ≤ 2*fuzz

def Common (R : Bed) (o o' : Leaf) (z : ℝ) :=
  ∃ (d : ℕ) (_ : NeZero d) (u v g a : Fin d → ℝ), Disk R o o' z d u v g a

lemma covariance {d : ℕ} [NeZero d] {u v g a : Fin d → ℝ}
    (hu : Sight o u g a) (hv : Sight o' v g a)
    (hm : o.m ∈ Set.Icc (0:ℝ) 1) (hn : o'.m ∈ Set.Icc (0:ℝ) 1) :
    |(𝔼 i, u i*v i) - (o.m*o'.m+(𝔼 i, (u i-o.m)*(v i-o'.m)))| ≤ 2*fuzz := by
  have h := Balsam.abs_add_mul (a:=o'.m) (b:=o.m) hu.m hv.m
  rw [abs_of_nonneg hn.1,abs_of_nonneg hm.1] at h
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hm.2,hn.2] : o'.m + o.m ≤ 2) (by norm_num [fuzz])))
  simp only [sub_mul,mul_sub,expect_sub_distrib,←mul_expect,←expect_mul,
    expect_const univ_nonempty]
  exact le_of_eq (congrArg _ (by ring))

variable [NeZero n]
lemma common (hn : 12 ∣ n) (hR : (bed b W).Legal) (hu : valid u) (hv : valid v)
    (h : AtSample (gauge hn b W) u v z) :
    Common (bed b W) (leaf b W u) (leaf b W v) z := by
  obtain ⟨d,hd,c,rfl,h₁,h₂,h₃⟩ := h
  have ha := sight h₁ hR hu
  have hb := sight h₂ hR hv
  exact ⟨d,hd,_,_,_,_,ha,hb,fields h₁ hR,h₃,
    covariance ha hb (Mulberry.mean_mem hu) (Mulberry.mean_mem hv)⟩

end Lupin

end
section
/- Yrate LupinRate -/
namespace Lupin
variable {R : Bed}

def high (R : Bed) :=
  0.10638+0.014*R.l+0.018*R.x+0.105*R.delta-0.49*R.U+0.12*R.delta^2

def low (R : Bed) :=
  0.0604+0.014*R.l+0.045*R.x+0.0544*R.delta+0.106*R.U+0.071*R.delta^2

def rebate (R : Bed) :=
  0.00024+0.003*R.x+0.00018*R.delta+0.01*R.U+0.002*R.delta^2

def rate (R : Bed) := max (high R) (low R)
def slope (R : Bed) := (R.budget-2.2043*rate R-4.09754*rebate R)/1.27101
def Core (R : Bed) : Prop := R.U+0.073*R.x+0.08*R.delta^2-0.024*R.l ≤ 0.022

lemma base_le (h : R.Legal) : 0.8148*R.D ≤ R.budget := by
  unfold Bed.budget Aspen.Violet.budget
  linarith only [h.inner.left,h.inner.corr,h.inner.charge,sq_nonneg R.l,sq_nonneg (R.D-1)]

lemma positive (h : R.Legal) : 0 < rate R := by
  apply lt_of_lt_of_le _ (le_max_right _ _)
  unfold low
  linarith only [h.inner.corr,h.inner.charge,sq_nonneg (R.l+0.014/0.09),
    sq_nonneg (R.delta+0.0544/0.142)]

lemma floor_nn (h : R.Legal) : 0 ≤ rebate R := by
  unfold rebate
  linarith only [h.inner.corr,h.inner.charge,sq_nonneg R.l,sq_nonneg (R.delta+0.045)]

lemma slope_nn (h : R.Legal) : 0 ≤ slope R := by
  unfold slope rate Bed.budget Aspen.Violet.budget
  refine div_nonneg ?_ (by norm_num)
  rcases le_total (low R) (high R) with h₁|h₁
  · rw [max_eq_left h₁]
    unfold rebate high Bed.delta
    linarith only [h.inner.corr,h.inner.charge,sq_nonneg R.l,sq_nonneg (R.D-1),
      sq_nonneg (R.l-0.15),sq_nonneg (R.D-1+0.8)]
  rw [max_eq_right h₁]
  unfold rebate low Bed.delta
  linarith only [h.inner.corr,h.inner.charge,sq_nonneg R.l,sq_nonneg (R.D-1),
    sq_nonneg (R.l-0.15),sq_nonneg (R.D-1+0.8)]

lemma bill (R : Bed) : 2.2043*rate R+1.27101*slope R+4.09754*rebate R = R.budget := by
  unfold slope
  ring

end Lupin

end
section
/- LupinZones -/
namespace Lupin
variable {R : Bed}

lemma core_range (h : R.Legal) (hc : Core R) :
    R.U ≤ 0.024 ∧ R.x ≤ 0.56 ∧ -0.55 ≤ R.delta ∧ R.delta ≤ 0.55 ∧ low R ≤ high R := by
  have hx := h.inner.corr
  have hu := h.inner.charge
  have hl := sq_nonneg (R.l-0.024/0.146)
  have hd := sq_nonneg R.delta
  unfold Core at hc
  have h₁ : R.U+0.08*R.delta^2 ≤ 0.024 := by
    linarith only [hc,hx,hl]
  refine ⟨by linarith only [h₁,hd],?_,?_,?_,?_⟩
  · linarith only [hc,hx,hu,hd,sq_nonneg (R.l-0.74)]
  · linarith only [h₁,hu,sq_nonneg (R.delta+0.55)]
  · linarith only [h₁,hu,sq_nonneg (R.delta-0.55)]
  unfold low high
  linarith only [hc,hx,hu,hd,sq_nonneg (R.delta+0.3),
    sq_nonneg (R.l-0.55),sq_nonneg R.l]

def intensity (R : Bed) : ℝ := by
  classical
  exact if Core R then 0.32 else 0

lemma intensity_core (hc : Core R) : intensity R = 0.32 := ite_eq_left hc
lemma intensity_rest (hc : ¬Core R) : intensity R = 0 := ite_eq_right hc

def tariff (h : R.Legal) : Price where
  p := rate R
  β := slope R
  γ := rebate R
  k := 1.1
  pos := positive h
  slope := slope_nn h
  floor := floor_nn h
  safe := by norm_num
  rho := ⟨0,1,le_rfl,by norm_num,by norm_num⟩
  tax := ⟨intensity R,0.5,by unfold intensity; split <;> norm_num,by norm_num,
    by unfold intensity; split <;> norm_num⟩

def duty (R : Bed) (o : Leaf) :=
  o.Y - slope R*(1.18-(o.V+0.5*(Z R o 1.1-o.V)+intensity R*o.w₀))*(o.V+0.5*(Z R o 1.1-o.V)+intensity R*o.w₀) - rebate R

lemma debit (h : R.Legal) (o : Leaf) : (tariff h).due R o = duty R o := by
  simp only [Price.due,Price.taxed,Mix.value,tariff,duty]
  ring

lemma score (h : R.Legal) (o : Leaf) : (tariff h).z R o = Z R o 1.1 := by
  simp only [Price.z,Mix.value,tariff,one_mul,zero_mul,add_zero]
  ring

end Lupin

end
section
/- Yiris IrisLeaves -/
namespace IrisDual
structure Layer (R : Bed) (o : Leaf) (q : ℝ) : Prop where
  base : Rules R o
  cuts : Iris.Faces o.m o.V o.J o.H o.K
  sq : 0 ≤ q ∧ q ≤ R.cover o.S o.J
  high : Limit R o q

structure Two (R : Bed) (o o' : Leaf) (q q' k : ℝ) : Prop where
  pair : Couple R o o' k
  witness : ∃ z : ℝ, Close R o o' z ∧ Lupin.Common R o o' z ∧ Squares R o o' q q' z

def Single := ∀ (R : Bed), R.Legal → ∀ (o : Leaf) (q : ℝ), Layer R o q →
  Lupin.duty R o ≤ Lupin.rate R

def Pair := ∀ (R : Bed), R.Legal → ∀ (o o' : Leaf) (q q' : ℝ),
    Layer R o q → Layer R o' q' → Two R o o' q q' 1.1 →
    ∀ r : ℝ, 0 ≤ r → r < Lupin.rate R → Lupin.rate R-(1-Z R o 1.1)*r ≤ Lupin.duty R o →
    Z R o' 1.1*r < Lupin.duty R o' → False

variable [NeZero n]
lemma layer (hn : 2520 ∣ n) (b : (ZMod 35)ˣ) (hW : Regular W) (hu : fair u) :
    Layer (bed b W) (leaf b W u) (upper b W u) :=
  ⟨rules hn b hW hu,Iris.faces hu,high_box b W u,
   limit (dvd_trans (by decide : 12 ∣ 2520) hn) b hW hu.1⟩

end IrisDual

end
section
/- IrisLink -/
namespace IrisDual
open Balsam (Plane Session)
variable [NeZero n] {F : Price} {A B : Plane 2 n} {C D : Plane 3 n}

def offer (F : Price) (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (W : Point n)
    (A B : Plane 2 n) (C D : Plane 3 n) : OfferAt n :=
  { F.offer hn b W C D with second := A, smooth := B }

lemma shared (hn : 12 ∣ n) (hR : (bed b W).Legal) (hp : Axes b W C D)
    (hq : Sides b W A B) (hu : valid u) (hv : valid v)
    (h : Session (gauge hn b W) A B C D eps u v) :
    ∃ z, Close (bed b W) (leaf b W u) (leaf b W v) z ∧
      Lupin.Common (bed b W) (leaf b W u) (leaf b W v) z ∧
      Squares (bed b W) (leaf b W u) (leaf b W v) (upper b W u) (upper b W v) z := by
  obtain ⟨z,hz,hg,ha,hb,hc,hd⟩ := h
  refine ⟨z,⟨?_,?_,projected hn hu hv hz,hp.both hR hu hv hc hd⟩,
    Lupin.common hn hR hu hv hg,hq.both hR hu hv ha hb⟩
  · have hlo := (neg_le_neg (min_le_left _ _)).trans hz.1
    simp only [leaf]
    linarith only [hlo]
  have h₁ := hz.2.trans (min_le_left _ _)
  let r := max 0 (plain n u*plain n v+z-4*eps)
  have hr : 0 ≤ r := le_max_left _ _
  refine ⟨r,hr,le_max_right _ _,arc_real hn hu hr ?_,arc_real hn hv hr ?_⟩
  · refine max_le (by exact sqrt_nonneg _) ?_
    linarith only [h₁,min_le_left ((gauge hn b W).rim u) ((gauge hn b W).rim v)]
  refine max_le (by exact sqrt_nonneg _) ?_
  linarith only [h₁,min_le_right ((gauge hn b W).rim u) ((gauge hn b W).rim v)]

lemma together (hn : 12 ∣ n) (hR : (bed b W).Legal) (hp : Axes b W C D)
    (hq : Sides b W A B) (hu : fair u) (hv : fair v)
    (h : (offer F hn b W A B C D).MayPair u v) :
    Two (bed b W) (leaf b W u) (leaf b W v) (upper b W u) (upper b W v) F.k := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := paired hu hv h
  have hs := shared hn hR hp hq hu.1 hv.1 h.2
  obtain ⟨z,hz,_⟩ := hs
  refine ⟨⟨h₁,h₂,h₃,h₄,?_,z,hz⟩,shared hn hR hp hq hu.1 hv.1 h.2⟩
  change selected (Aspen.Violet.corrected b W F.safe).law n u +
    selected (Aspen.Violet.corrected b W F.safe).law n v ≤ _ at h₅
  rw [Aspen.Violet.evaluate b W F.safe u,Aspen.Violet.evaluate b W F.safe v] at h₅
  exact h₅

end IrisDual

end
section
/- IrisFinish -/
namespace IrisDual
open Balsam (Plane)
open Linnik2.Lotus.Violet.Lupin (tariff)
variable [NeZero n] {F : Price} {A B : Plane 2 n} {C D : Plane 3 n}

lemma debit (hn : 12 ∣ n) :
    Aspen.Violet.debit W (offer F hn b W A B C D) u = F.due (bed b W) (leaf b W u) :=
  F.debit (A:=C) (B:=D) hn

lemma score (hn : 12 ∣ n) :
    (offer F hn b W A B C D).z u = F.z (bed b W) (leaf b W u) :=
  F.score (A:=C) (B:=D) hn

lemma terms (hs : Single) (hp : Pair) (hn : 2520 ∣ n) (hk : 12 ∣ n) (hW : Regular W)
    (hC : Axes b W C D) (hB : Sides b W A B) (hR : (bed b W).Legal) :
    Aspen.Violet.Terms W (offer (tariff hR) hk b W A B C D) := by
  have he : gain*(offer (tariff hR) hk b W A B C D).p = Lupin.rate (bed b W) :=
    mul_div_cancel₀ _ Linnik2.Violet.gain_pos.ne'
  constructor
  · intro u hu
    rw [debit,he,Lupin.debit]
    exact hs _ hR _ _ (layer hn b hW hu)
  intro u v hu hv huv r hr
  rw [he] at hr
  rw [debit,debit,he,score,score,Lupin.debit,Lupin.debit,Lupin.score,Lupin.score]
  exact or_iff_not_imp_left.mpr fun h₁ =>
    le_of_not_gt fun h₂ => hp _ hR _ _ _ _ (layer hn b hW hu) (layer hn b hW hv)
      (together hk hR hC hB hu hv huv) r hr.1 hr.2 (not_lt.mp h₁) h₂

lemma valid_price (hs : Single) (hp : Pair) (hn : 2520 ∣ n) (hW : Regular W)
    (hR : (bed b W).Legal) : ValidPrice W (amount b W / gain) := by
  obtain ⟨C,D,hC⟩ := axes b W
  obtain ⟨A,B,hB⟩ := sides b W
  have hk := dvd_trans (by decide : 12 ∣ 2520) hn
  apply (terms hs hp hn hk hW hC hB hR).valid
  rw [←bed_budget hk]
  refine le_trans ?_ (Lupin.bill _).le
  rw [OfferAt.quote]
  simp only [offer,Price.offer,tariff,mul_add,←mul_assoc,mul_div_cancel₀ _ Linnik2.Violet.gain_pos.ne']
  exact le_of_eq (by ring)

theorem schedule (hs : Single) (hp : Pair) : Madrone.Violet.Schedule := by
  apply Aspen.Violet.Middle.schedule
  intro n _ hn b W hW hb
  exact valid_price hs hp hn hW (lawful hb)

end IrisDual

end
end
end Linnik2.Lotus.Violet

namespace Linnik2.VioletLedger
section
/- YfTilt -/
noncomputable section
open Lotus.Violet
variable {o : Leaf} {D : Bed}

lemma padded {v x t : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) (ht : t^2 ≤ v*x) :
    0 ≤ 0.702*v+t+125/351*x := by
  have h : t^2 ≤ (0.702*v+125/351*x)^2 := by
    linarith only [ht,sq_nonneg (0.702*v-125/351*x)]
  have a : 0 ≤ 0.702*v+125/351*x := by positivity
  linarith only [(abs_le_of_sq_le_sq' h a).1]

lemma padded_pair (E : Rules D o) :
    0 ≤ 1.1*o.V+o.w+125/351*o.X-(0.398*o.V+o.w₀) ∧
    0 ≤ 1.1*(1-o.V)-o.w+125/351*(D.x-o.X)-(0.398*(1-o.V)-o.w₀) := by
  have P := E.crown.profile
  have hv := (sq_nonneg _).trans P.moment
  have a := padded hv E.range.1 E.x₃
  have b := padded (by linarith only [P.second] : 0 ≤ 1-o.V)
    (sub_nonneg.mpr E.range.2) (by rw [neg_sq];exact E.x₄ : (-o.T)^2 ≤ (1-o.V)*(D.x-o.X))
  unfold Leaf.T at a b
  exact ⟨by linarith only [a],by linarith only [b]⟩

lemma pick_range (E : Rules D o) : Z D o 1.1 ∈ Set.Icc (0:ℝ) 1 := by
  have P := E.crown.profile
  have hv := (sq_nonneg _).trans P.moment
  have hx := E.range.1.trans E.range.2
  obtain ⟨a,b⟩ := padded_pair E
  have hd : 0 < (1.1:ℝ)+Aspen.pad 1.1*D.x := by
    norm_num [Aspen.pad]
    positivity
  unfold Z
  refine ⟨div_nonneg ?_ hd.le,(div_le_iff₀ hd).mpr ?_⟩
  · norm_num [Aspen.pad]
    linarith only [a,E.sq.1,hv]
  norm_num [Aspen.pad]
  linarith only [b,E.sq.2,P.second]

end
end
section
/- YfDigits -/
open Finset
noncomputable section

abbrev Point := ℕ → ℝ
def Free (x : Point) := ∀ i, |x i| ≤ 1

def digit : ℕ → ℕ → ℕ
  | 0,k => k % 16
  | i+1,k => digit i (k / 16)

def Fits (k d : ℕ) := ∀ i, digit i k ≤ d

def mon (x : Point) (k : ℕ) : ℝ :=
  ∏ i ∈ range 64, x i ^ digit i k

variable {k l d e : ℕ} {x : Point}

lemma digit_zero (i : ℕ) : digit i 0 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => simpa only [digit,Nat.zero_div] using ih

lemma digit_power (i j : ℕ) : digit i (16^j) = if i = j then 1 else 0 := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => simp [digit,pow_succ]
  | succ i ih =>
    cases j with
    | zero =>
      change digit i 0 = _
      simp [digit_zero]
    | succ j =>
      rw [digit,pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 16),ih]
      simp

lemma Fits.mono (h : Fits k d) (hle : d ≤ e) : Fits k e :=
  fun i => (h i).trans hle

lemma Fits.tail (h : Fits k d) : Fits (k/16) d :=
  fun i => h (i+1)

lemma Fits.add_digit (hk : Fits k d) (hl : Fits l e) (hs : d+e ≤ 15) (i : ℕ) :
    digit i (k+l) = digit i k + digit i l := by
  induction i generalizing k l with
  | zero =>
    have h₁ : k % 16 + l % 16 ≤ d+e := Nat.add_le_add (hk 0) (hl 0)
    rw [digit,digit,digit,Nat.add_mod,Nat.mod_eq_of_lt (by omega)]
  | succ i ih =>
    have h₁ : k % 16 + l % 16 ≤ d+e := Nat.add_le_add (hk 0) (hl 0)
    have h₂ : (k+l)/16 = k/16 + l/16 := by omega
    rw [digit,digit,digit,h₂,ih hk.tail hl.tail]

lemma Fits.sum (hk : Fits k d) (hl : Fits l e) (hs : d+e ≤ 15) :
    Fits (k+l) (d+e) := by
  intro i
  rw [hk.add_digit hl hs]
  exact Nat.add_le_add (hk i) (hl i)

lemma mon_zero (x : Point) : mon x 0 = 1 := by simp [mon,digit_zero]

lemma mon_atom (h : k < 64) : mon x (16^k) = x k := by
  rw [mon,prod_eq_single k]
  · simp [digit_power]
  · intro i _ hi
    simp [digit_power,hi]
  · exact fun hn => False.elim (hn (mem_range.mpr h))

lemma mon_add (hk : Fits k d) (hl : Fits l e) (hs : d+e ≤ 15) :
    mon x (k+l) = mon x k * mon x l := by
  simp only [mon,hk.add_digit hl hs,pow_add,prod_mul_distrib]

lemma mon_bound (h : Free x) (k : ℕ) : |mon x k| ≤ 1 := by
  rw [mon,Finset.abs_prod]
  refine (prod_le_prod₀ (g:=fun _ => (1:ℝ)) (fun _ _ => abs_nonneg _) ?_).trans_eq (by simp)
  intro i _
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (h i)

end
end
end Linnik2.VioletLedger

namespace Linnik2.VioletLedger.Rows
noncomputable section

section
/- YfRows -/
def val (x : Point) : Rows → ℝ
  | nil => 0
  | term k p n t => ((p:ℝ)-n)*mon x k + val x t

def ok (d : ℕ) : Rows → Prop
  | nil => True
  | term k _ _ t => Fits k d ∧ ok d t

variable {d e : ℕ} {a b : Rows} {x : Point}

lemma ok.mono (ha : ok d a) (h : d ≤ e) : ok e a := by
  induction a with
  | nil => trivial
  | term i p n t ih =>
    rw [ok] at *
    exact ⟨ha.1.mono h,ih ha.2⟩

lemma mergeRows_ok (ha : ok d a) (hb : ok d b) :
    ok d (mergeRows a b) ∧ val x (mergeRows a b) = val x a + val x b := by
  have h : ∀ l r, mergeRows l r = step mergeRows l r := by
    intro l r
    cases l with
    | nil => rfl
    | term i p n t => cases r <;> rfl
  induction a generalizing b with
  | nil => exact ⟨hb,(zero_add _).symm⟩
  | term i p n t ih =>
    rw [ok] at ha
    induction b with
    | nil => exact ⟨⟨ha.1,ha.2⟩,(add_zero _).symm⟩
    | term j q m u iu =>
      rw [ok] at hb
      rw [h]
      by_cases hij : i ≤ j
      · have he : Nat.ble i j = true := Nat.ble_eq.mpr hij
        by_cases hij' : i = j
        · subst j
          obtain ⟨h₁,h₂⟩ := ih ha.2 hb.2
          simp only [step,he,Nat.beq_refl,ok,val,h₂]
          have ca (r s : ℕ) : ((Nat.add r s:ℕ):ℝ) = r+s := Nat.cast_add _ _
          exact ⟨⟨ha.1,h₁⟩,by rw [ca,ca];ring⟩
        have hn : Nat.beq i j = false := by
          cases e : Nat.beq i j with
          | false => rfl
          | true => exact False.elim (hij' (Nat.eq_of_beq_eq_true e))
        obtain ⟨h₁,h₂⟩ := ih (b:=term j q m u) ha.2 ⟨hb.1,hb.2⟩
        simp only [step,he,hn,ok,val,h₂]
        exact ⟨⟨ha.1,h₁⟩,by ring⟩
      have he : Nat.ble i j = false := by
        cases e : Nat.ble i j with
        | false => rfl
        | true => exact False.elim (hij (Nat.ble_eq.mp e))
      obtain ⟨h₁,h₂⟩ := iu hb.2
      simp only [step,he,ok,val,h₂]
      exact ⟨⟨hb.1,h₁⟩,by ring⟩

lemma neg_ok (ha : ok d a) : ok d a.neg ∧ val x a.neg = -val x a := by
  induction a with
  | nil => exact ⟨trivial,(neg_zero).symm⟩
  | term i p n t ih =>
    rw [ok] at ha
    obtain ⟨h₁,h₂⟩ := ih ha.2
    change ok d (term i n p t.neg) ∧ val x (term i n p t.neg) = _
    exact ⟨⟨ha.1,h₁⟩,by rw [val,h₂,val];ring⟩

lemma scale_ok (c : ℕ) (ha : ok d a) :
    ok d (scale c a) ∧ val x (scale c a) = (c:ℝ)*val x a := by
  induction a with
  | nil => exact ⟨trivial,(mul_zero _).symm⟩
  | term i p n t ih =>
    rw [ok] at ha
    obtain ⟨h₁,h₂⟩ := ih ha.2
    change ok d (term i (p*c) (n*c) (scale c t)) ∧ val x (term i (p*c) (n*c) (scale c t)) = _
    exact ⟨⟨ha.1,h₁⟩,by rw [val,h₂,val,Nat.cast_mul,Nat.cast_mul];ring⟩

end
section
/- YfProd -/
variable {d e i : ℕ} {a b : Rows} {x : Point}

lemma shift_ok (p n : ℕ) (hi : Fits i d) (ha : ok e a) (h : d+e ≤ 15) :
    ok (d+e) (shift i p n a) ∧ val x (shift i p n a) = ((p:ℝ)-n)*mon x i * val x a := by
  induction a with
  | nil => exact ⟨trivial,(mul_zero _).symm⟩
  | term j q m t ih =>
    rw [ok] at ha
    obtain ⟨h₁,h₂⟩ := ih ha.2
    let w := term (i+j) (p*q+n*m) (p*m+n*q) (shift i p n t)
    change ok (d+e) w ∧ val x w = _
    refine ⟨⟨hi.sum ha.1 h,h₁⟩,?_⟩
    unfold w
    rw [val,h₂,val,mon_add hi ha.1 h]
    push_cast
    ring

lemma quad_ok (ha : ok d a) (h : d+d ≤ 15) :
    ok (d+d) a.quad ∧ val x a.quad = val x a * val x a := by
  induction a with
  | nil => exact ⟨trivial,(zero_mul _).symm⟩
  | term i p n t ih =>
    rw [ok] at ha
    obtain ⟨ht,he⟩ := ih ha.2
    obtain ⟨hs,hs'⟩ := shift_ok (x:=x) (p+p) (n+n) ha.1 ha.2 h
    obtain ⟨hm,hm'⟩ := mergeRows_ok (x:=x) hs ht
    let w := term (i+i) (p*p+n*n) (2*(p*n))
        (mergeRows (shift i (p+p) (n+n) t) t.quad)
    change ok (d+d) w ∧ val x w = _
    refine ⟨⟨ha.1.sum ha.1 h,hm⟩,?_⟩
    unfold w
    rw [val,hm',hs',he,val,mon_add ha.1 ha.1 h]
    push_cast
    ring

lemma times_ok (ha : ok d a) (hb : ok e b) (h : d+e ≤ 15) :
    ok (d+e) (times a b) ∧ val x (times a b) = val x a * val x b := by
  induction a with
  | nil => exact ⟨trivial,(zero_mul _).symm⟩
  | term i p n t ih =>
    rw [ok] at ha
    obtain ⟨ht,he⟩ := ih ha.2
    obtain ⟨hs,hs'⟩ := shift_ok (x:=x) p n ha.1 hb h
    obtain ⟨hm,hm'⟩ := mergeRows_ok (x:=x) hs ht
    refine ⟨hm,hm'.trans ?_⟩
    rw [hs',he,val,add_mul]

lemma norm_bound (hx : Free x) (a : Rows) : |val x a| ≤ (a.norm:ℝ) := by
  induction a with
  | nil => simp [val,norm]
  | term i p n t ih =>
    have ht : |(p:ℝ)-n| ≤ (((p-n)+(n-p):ℕ):ℝ) := by
      rw [Nat.cast_add,abs_le]
      constructor
      · have : (n:ℝ) ≤ (↑(n-p:ℕ):ℝ)+p := by exact_mod_cast (by omega : n ≤ n-p+p)
        linarith only [this,Nat.cast_nonneg (α:=ℝ) (p-n)]
      have : (p:ℝ) ≤ (↑(p-n:ℕ):ℝ)+n := by exact_mod_cast (by omega : p ≤ p-n+n)
      linarith only [this,Nat.cast_nonneg (α:=ℝ) (n-p)]
    rw [val]
    change _ ≤ (((p-n)+(n-p)+t.norm:ℕ):ℝ)
    rw [Nat.cast_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (mon_bound hx _)).trans ht

lemma negative_ok (hx : Free x) (h : a.negative = true) : val x a < 0 := by
  cases a with
  | nil => contradiction
  | term i p n t =>
    change Bool.and (Nat.beq i 0) (Nat.ble ((p+t.norm)+1) n) = true at h
    obtain ⟨hi,hn⟩ := Bool.and_eq_true_iff.mp h
    have he := Nat.eq_of_beq_eq_true hi
    have ht : (p:ℝ)+(t.norm:ℝ) < n := by
      exact_mod_cast (show p+t.norm < n from Nat.ble_eq.mp hn)
    rw [val,he,mon_zero]
    linarith only [ht,(le_abs_self _).trans (norm_bound hx t)]

end
end
end Linnik2.VioletLedger.Rows

namespace Linnik2.VioletLedger
noncomputable section

section
/- YfHolds -/
def Holds (x : Point) (a : Poly) (v : ℝ) :=
  a.deg ≤ 15 → Rows.ok a.deg a.rows ∧ Rows.val x a.rows = v*(unit:ℝ)^a.den

namespace Holds
variable {x : Point} {a b : Poly} {v w : ℝ}

lemma zero : Holds x Poly.zero 0 := by
  intro _
  exact ⟨trivial,(zero_mul _).symm⟩

lemma atom {i : ℕ} (hi : i < 64) : Holds x (Poly.atom i) (x i) := by
  intro _
  change Rows.ok 1 (.term (16^i) 1 0 .nil) ∧ Rows.val x (.term (16^i) 1 0 .nil) = x i * _^0
  refine ⟨⟨?_,trivial⟩,by simp only [Rows.val,mon_atom hi];norm_num⟩
  intro j
  rw [digit_power];split <;> decide

lemma num (i : ℕ) : Holds x (Poly.num i) (i:ℝ) := by
  intro _
  refine ⟨⟨fun k => (digit_zero k).le,trivial⟩,?_⟩
  simp [Poly.num,Rows.val,mon_zero]

lemma unit_pos : 0 < (unit:ℝ) := by norm_num [unit]

lemma lit (i : ℕ) : Holds x (Poly.lit i) ((i:ℝ)/unit) := by
  intro _
  refine ⟨⟨fun k => (digit_zero k).le,trivial⟩,?_⟩
  simp [Poly.lit,Rows.val,mon_zero,div_mul_cancel₀ _ unit_pos.ne']

lemma neg (ha : Holds x a v) : Holds x a.neg (-v) := by
  intro h
  obtain ⟨hk,he⟩ := ha h
  obtain ⟨hs,hs'⟩ := Rows.neg_ok (x:=x) hk
  exact ⟨hs,hs'.trans (by rw [he,neg_mul];rfl)⟩

lemma scalar (ha : Holds x a v) (n : ℕ) : Holds x (a.scalar n) ((n:ℝ)*v) := by
  intro h
  obtain ⟨hk,he⟩ := ha h
  obtain ⟨hs,hs'⟩ := Rows.scale_ok (x:=x) n hk
  exact ⟨hs,hs'.trans (by rw [he,mul_assoc];rfl)⟩

lemma quad (ha : Holds x a v) : Holds x (Stock.square a) (v*v) := by
  intro h
  change a.deg + a.deg ≤ 15 at h
  obtain ⟨hk,he⟩ := ha (by omega)
  obtain ⟨hs,hs'⟩ := Rows.quad_ok (x:=x) hk h
  refine ⟨hs,hs'.trans ?_⟩
  change _ = _ * _^(a.den+a.den)
  rw [he,pow_add]
  ring

lemma mul (ha : Holds x a v) (hb : Holds x b w) : Holds x (a.mul b) (v*w) := by
  intro h
  change a.deg + b.deg ≤ 15 at h
  obtain ⟨hk,he⟩ := ha (by omega)
  obtain ⟨hl,hf⟩ := hb (by omega)
  obtain ⟨hs,hs'⟩ := Rows.times_ok (x:=x) hk hl h
  refine ⟨hs,hs'.trans ?_⟩
  change _ = _ * _^(a.den+b.den)
  rw [he,hf,pow_add]
  ring

lemma lift (ha : Holds x a v) {n : ℕ} (hn : a.den ≤ n) (h : a.deg ≤ 15) :
    Rows.ok a.deg (a.lift n) ∧ Rows.val x (a.lift n) = v*(unit:ℝ)^n := by
  obtain ⟨hk,he⟩ := ha h
  unfold Poly.lift
  cases e : Nat.beq a.den n with
  | true => obtain rfl := Nat.eq_of_beq_eq_true e; exact ⟨hk,he⟩
  | false =>
    obtain ⟨hs,hs'⟩ := Rows.scale_ok (x:=x) (unit^(n-a.den)) hk
    refine ⟨hs,hs'.trans ?_⟩
    rw [he,Nat.cast_pow,mul_left_comm,←pow_add,Nat.sub_add_cancel hn]

lemma add (ha : Holds x a v) (hb : Holds x b w) : Holds x (a.add b) (v+w) := by
  intro h
  change max a.deg b.deg ≤ 15 at h
  obtain ⟨hk,he⟩ := ha.lift (le_max_left a.den b.den) (le_trans (le_max_left _ _) h)
  obtain ⟨hl,hf⟩ := hb.lift (le_max_right a.den b.den) (le_trans (le_max_right _ _) h)
  obtain ⟨hs,hs'⟩ := Rows.mergeRows_ok (x:=x) (hk.mono (le_max_left a.deg b.deg))
    (hl.mono (le_max_right a.deg b.deg))
  refine ⟨hs,hs'.trans ?_⟩
  rw [he,hf,add_mul];rfl

lemma negative (ha : Holds x a v) (hx : Free x) (h : a.check = true) : v < 0 := by
  obtain ⟨hd,hr⟩ := Bool.and_eq_true_iff.mp h
  have h₁ := Rows.negative_ok hx hr
  rw [(ha (Nat.ble_eq.mp hd)).2] at h₁
  exact neg_of_mul_neg_left h₁ (pow_nonneg unit_pos.le _)

end Holds

end
section
/- YfValid -/
variable {x : Point} {s : Stock} {a b : Poly} {v w : ℝ}

def face (k : ℕ) : ℝ :=
  if 64 ≤ k % 128 then -(weight k:ℝ) else (weight k:ℝ)

def coeff (z i : ℕ) : ℝ := face (z / radix ^ i % radix)

lemma Holds.signed (ha : Holds x a v) (k : ℕ) :
    Holds x (VioletLedger.signed k a) (face k * v) := by
  unfold VioletLedger.signed face
  by_cases hk : 64 ≤ k % 128
  · have he : Nat.ble 64 (Nat.mod k 128) = true := Nat.ble_eq.mpr hk
    rw [ite_eq_left hk,neg_mul,he]
    exact (ha.scalar _).neg
  have he : Nat.ble 64 (Nat.mod k 128) = false := by
    cases h : Nat.ble 64 (Nat.mod k 128) with
    | false => rfl
    | true => exact False.elim (hk (Nat.ble_eq.mp h))
  rw [ite_eq_right hk,he]
  exact ha.scalar _

lemma Holds.coef (z i : ℕ) : Holds x (VioletLedger.coef z i) (coeff z i) := by
  have h := (Holds.num (x:=x) 1).signed (z / radix^i % radix)
  rw [Nat.cast_one,mul_one] at h
  change Holds x (Bool.rec (motive := fun _ => Poly)
    (VioletLedger.signed (z / radix^i % radix) (Poly.num 1)) Poly.zero (Nat.beq (z / radix^i % radix) 0))
    (face (z / radix^i % radix))
  cases e : Nat.beq (z / radix^i % radix) 0 with
  | false => exact h
  | true =>
    rw [Nat.eq_of_beq_eq_true e]
    have hh : face 0 = 0 := by norm_num [face,weight]
    rw [hh]
    exact Holds.zero

def Represents (x : Point) (p : Poly) := ∃ v, Holds x p v
def Positive (x : Point) (p : Poly) := ∃ v, Holds x p v ∧ 0 ≤ v

lemma Positive.mul (h : Positive x a) (h' : Positive x b) : Positive x (a.mul b) := by
  obtain ⟨v,hv,hn⟩ := h
  obtain ⟨w,hw,hm⟩ := h'
  exact ⟨_,hv.mul hw,mul_nonneg hn hm⟩

lemma Positive.add (h : Positive x a) (h' : Positive x b) : Positive x (a.add b) := by
  obtain ⟨v,hv,hn⟩ := h
  obtain ⟨w,hw,hm⟩ := h'
  exact ⟨_,hv.add hw,add_nonneg hn hm⟩

structure Valid (x : Point) (s : Stock) : Prop where
  term : ∀ i, Represents x (s.term i)
  cut : ∀ i, Positive x (s.cut i)
  energy : Holds x s.energy 0
  gram : ∀ i z, Positive x (s.gram i z)

namespace Valid
open Stock

lemma linear (h : Valid x s) (n k : ℕ) : Represents x (s.linear n k) := by
  induction n generalizing k with
  | zero => exact ⟨_,Holds.zero⟩
  | succ n ih =>
    obtain ⟨_,hu⟩ := h.term (Nat.mod k 256)
    obtain ⟨_,hv⟩ := ih (Nat.div k 1125899906842624)
    exact ⟨_,(hu.signed (Nat.mod (Nat.div k 256) radix)).add hv⟩

lemma prod (h : Valid x s) (n k : ℕ) : Positive x (product s.cut n k) := by
  induction n generalizing k with
  | zero => exact ⟨_,Holds.num 1,Nat.cast_nonneg _⟩
  | succ n ih => exact (h.cut (Nat.mod k 1024)).mul (ih (Nat.div k 1024))

lemma prodTerm (h : Valid x s) (n k : ℕ) : Represents x (product s.term n k) := by
  induction n generalizing k with
  | zero => exact ⟨_,Holds.num 1⟩
  | succ n ih =>
    obtain ⟨_,hu⟩ := h.term (Nat.mod k 1024)
    obtain ⟨_,hv⟩ := ih (Nat.div k 1024)
    exact ⟨_,hu.mul hv⟩

lemma positive (h : Valid x s) (t v : ℕ) : Positive x (s.positive t v) := by
  unfold Stock.positive
  cases Nat.beq t 1 with
  | true => exact ⟨_,Holds.num _,Nat.cast_nonneg _⟩
  | false =>
    cases Nat.beq t 2 with
    | false => exact h.gram _ _
    | true =>
      obtain ⟨w,hw⟩ := h.linear (Nat.mod v 64) (Nat.div v 64)
      exact ⟨_,hw.quad,mul_self_nonneg w⟩

lemma payment (h : Valid x s) (k : ℕ) : Positive x (s.payment k) := by
  let n := Nat.mod (Nat.div k 4) 8
  let w := Nat.div k 32
  let v := Nat.div w (Nat.pow 1024 n)
  simp only [Stock.payment]
  cases Nat.beq (Nat.mod k 4) 0 with
  | false =>
    cases h₀ : Nat.beq n 0 with
    | true => exact h.positive (Nat.mod k 4) v
    | false => exact (h.prod n w).mul (h.positive (Nat.mod k 4) v)
  | true =>
    obtain ⟨u,hu⟩ := h.prodTerm n w
    exact ⟨_,(h.energy.mul hu).signed v,by simp⟩

lemma collect (h : Valid x s) (n k : ℕ) : Positive x (s.collect n k) := by
  induction n generalizing k with
  | zero => exact h.payment k
  | succ n ih =>
    rw [show s.collect (n+1) k = Bool.rec (motive := fun _ => Poly)
      (Poly.add (s.collect n (Nat.mod (Nat.div k 65536) (Nat.pow 16 (Nat.mod k 65536))))
       (s.collect n (Nat.div (Nat.div k 65536) (Nat.pow 16 (Nat.mod k 65536)))))
      Poly.zero (Nat.beq k 0) from rfl]
    cases Nat.beq k 0 with
    | true => exact ⟨_,Holds.zero,le_rfl⟩
    | false => exact (ih _).add (ih _)

theorem reject (h : Valid x s) (hx : Free x) {n k : ℕ} (hc : s.check n k = true) : False := by
  obtain ⟨_,hp,hn⟩ := h.collect n k
  exact (hp.negative hx hc).not_ge hn

end Valid

end
section
/- YfReg -/
def Form.read (e : Point) (z : ℕ) : Form → ℝ
  | .id i => e i
  | .num n => n
  | .frac n d => (n:ℝ)/d.d
  | .vector i => coeff z i
  | .neg a => -read e z a
  | .add a b => read e z a + read e z b
  | .mul a b => read e z a * read e z b

variable {x e : Point} {s : ℕ → Poly}

def Models (x e : Point) (s : ℕ → Poly) := ∀ i, Holds x (s i) (e i)

lemma Den.compatible (n : ℕ) (d : Den) :
    (↑(n*(unit/d.d):ℕ):ℝ)/unit = (n:ℝ)/d.d := by
  have h : (↑(unit/d.d:ℕ):ℝ) * d.d = unit := by exact_mod_cast d.exact
  have hn : (d.d:ℝ) ≠ 0 := by
    intro ht
    rw [ht,mul_zero] at h
    exact Holds.unit_pos.ne h
  rw [div_eq_div_iff Holds.unit_pos.ne' hn,Nat.cast_mul,mul_assoc,h]

lemma Form.holds (h : Models x e s) (z : ℕ) (f : Form) :
    Holds x (f.compile s z) (f.read e z) := by
  induction f with
  | id i => exact h i
  | num n => exact Holds.num n
  | frac n d =>
    rw [read,←Den.compatible n d]
    exact Holds.lit _
  | vector i => exact Holds.coef z i
  | neg _ ha => exact ha.neg
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb

def All (e : Point) (t : List Form) := ∀ f ∈ t, 0 ≤ f.read e 0
def Grams (e : Point) (t : List Form) := ∀ f ∈ t, ∀ z : ℕ, 0 ≤ f.read e z

lemma lookup_mem (t : List Form) (k : ℕ) : lookup t k = 0 ∨ lookup t k ∈ t := by
  induction t generalizing k with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    cases k with
    | zero => exact Or.inr List.mem_cons_self
    | succ n =>
      rcases ih n with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

lemma read_zero (e : Point) (z : ℕ) : Form.read e z 0 = 0 := by
  change Form.read e z (.num 0) = _
  rw [Form.read,Nat.cast_zero]

structure Register.Sound (e : Point) (r : Register) : Prop where
  cut : All e r.cut
  energy : r.energy.read e 0 = 0
  gram : Grams e r.gram

theorem Register.Sound.valid {r : Register} (h : Sound e r) (hs : Models x e s) :
    Valid x (r.stock s) := by
  constructor
  · intro i
    exact ⟨_,Form.holds hs 0 (lookup r.term i)⟩
  · intro i
    refine ⟨_,Form.holds hs 0 (lookup r.cut i),?_⟩
    rcases lookup_mem r.cut i with h₁|h₁
    · rw [h₁,read_zero]
    exact h.cut _ h₁
  · rw [←h.energy]
    exact Form.holds hs _ _
  intro i z
  refine ⟨_,Form.holds hs z (lookup r.gram i),?_⟩
  rcases lookup_mem r.gram i with h₁|h₁
  · rw [h₁,read_zero]
  exact h.gram _ h₁ z

lemma All.append {t u : List Form} (h : All e t) (h' : All e u) : All e (t++u) := by
  intro f hf
  exact (List.mem_append.mp hf).elim (h f) (h' f)

lemma Grams.append {t u : List Form} (h : Grams e t) (h' : Grams e u) : Grams e (t++u) := by
  intro f hf
  exact (List.mem_append.mp hf).elim (h f) (h' f)

end
section
/- YfRead -/
namespace Form
variable (y : Point) (z : ℕ)

lemma plus (a b : Form) : read y z (a+b) = read y z a + read y z b := rfl
lemma minus (a b : Form) : read y z (a-b) = read y z a - read y z b := sub_eq_add_neg _ _ |>.symm
lemma opp (a : Form) : read y z (-a) = -read y z a := rfl
lemma prod (a b : Form) : read y z (a*b) = read y z a * read y z b := rfl
lemma sq_read (a : Form) : read y z a.sq = (read y z a)^2 := (pow_two _).symm
lemma cb_read (a : Form) : read y z a.cb = (read y z a)^3 := by rw [cb,prod,prod,pow_succ,pow_two]
lemma numeral (n : ℕ) : read y z (OfNat.ofNat n) = (n:ℝ) := rfl
lemma decimal (n : ℕ) : read y z (dec n) = (n:ℝ)/1000000 := by rw [dec,read];norm_num [d6]
lemma finer (n : ℕ) : read y z (fine n) = (n:ℝ)/10000000000 := by rw [fine,read];norm_num [d10]

lemma id_read (n : ℕ) : read y z (.id n) = y n := rfl
lemma frac_read (n : ℕ) (k : Den) : read y z (.frac n k) = (n:ℝ)/k.d := rfl
lemma vec_read (n : ℕ) : read y z (.vector n) = coeff z n := rfl
lemma r0 : read y z 0 = 0 := by change ((0:ℕ):ℝ) = _;norm_num
lemma r1 : read y z 1 = 1 := by change ((1:ℕ):ℝ) = _;norm_num
lemma r2 : read y z 2 = 2 := by change ((2:ℕ):ℝ) = _;norm_num
lemma r3 : read y z 3 = 3 := by change ((3:ℕ):ℝ) = _;norm_num
lemma r4 : read y z 4 = 4 := by change ((4:ℕ):ℝ) = _;norm_num
lemma r5 : read y z 5 = 5 := by change ((5:ℕ):ℝ) = _;norm_num
lemma r6 : read y z 6 = 6 := by change ((6:ℕ):ℝ) = _;norm_num
lemma r7 : read y z 7 = 7 := by change ((7:ℕ):ℝ) = _;norm_num
lemma r8 : read y z 8 = 8 := by change ((8:ℕ):ℝ) = _;norm_num
lemma r10 : read y z 10 = 10 := by change ((10:ℕ):ℝ) = _;norm_num
lemma r12 : read y z 12 = 12 := by change ((12:ℕ):ℝ) = _;norm_num
lemma r16 : read y z 16 = 16 := by change ((16:ℕ):ℝ) = _;norm_num
lemma r20 : read y z 20 = 20 := by change ((20:ℕ):ℝ) = _;norm_num
lemma r28 : read y z 28 = 28 := by change ((28:ℕ):ℝ) = _;norm_num
lemma r36 : read y z 36 = 36 := by change ((36:ℕ):ℝ) = _;norm_num
lemma r78 : read y z 78 = 78 := by change ((78:ℕ):ℝ) = _;norm_num
end Form

open Lotus.Violet
namespace Base
open Form (read plus minus opp prod sq_read cb_read numeral decimal finer)

structure AtRow (y : Point) (R : Bed) (v : ℝ) : Prop where
  d : y 0 = R.delta
  dd : y 1 = R.delta^2
  x : y 2 = R.x
  l : y 3 = R.l
  b : y 4 = R.B
  e : y 5 = R.P
  c : y 6 = R.C
  f : y 7 = R.Q
  u : y 8 = R.U
  r : y 9 = v

variable {y : Point} {R : Bed} {v : ℝ} {z : Zone}

lemma rd_D (h : AtRow y R v) (i : ℕ) : D.read y i = R.D := by
  simp only [D,plus,Form.r1,d,Form.id_read,h.d,Bed.delta]
  ring

lemma rd_A (h : AtRow y R v) (i : ℕ) : A.read y i = R.A := by
  simp only [A,plus,prod,sq_read,Form.r2,decimal,l,x,Form.id_read,h.l,h.x,Bed.A]
  norm_num

lemma rd_first (h : AtRow y R v) : first.read y 0 = Lupin.high R := by
  simp only [first,minus,plus,prod,decimal,l,x,d,dd,u,Form.id_read,h.l,h.x,h.d,h.dd,h.u,Lupin.high]
  norm_num

lemma rd_second (h : AtRow y R v) : second.read y 0 = Lupin.low R := by
  simp only [second,plus,prod,decimal,l,x,d,dd,u,Form.id_read,h.l,h.x,h.d,h.dd,h.u,Lupin.low]
  norm_num

lemma rd_rebate (h : AtRow y R v) : rebate.read y 0 = Lupin.rebate R := by
  simp only [rebate,plus,prod,decimal,x,d,dd,u,Form.id_read,h.x,h.d,h.dd,h.u,Lupin.rebate]
  norm_num

lemma rd_charge (h : AtRow y R v) (hR : R.Legal) (i : ℕ) :
    charge.read y i = 36/512*R.B^2+78/512*R.P^2 := by
  simp only [charge,Form.frac_read,minus,prod,c,f,u,Form.id_read,h.c,h.f,h.u,d512]
  linarith only [hR.sum]

lemma rd_budget (h : AtRow y R v) : budget.read y 0 = R.budget := by
  simp only [budget,plus,prod,decimal,rd_D h,x,dd,u,Form.id_read,h.x,h.dd,h.u,
    Bed.budget,Aspen.Violet.budget,Bed.delta]
  norm_num

lemma rd_energy (h : AtRow y R v) (hR : R.Legal) : (u-cost).read y 0 = 0 := by
  simp only [cost,Form.inv,d512,Form.frac_read,minus,prod,plus,Form.r36,Form.r78,Form.r5,Form.r12,sq_read,b,e,c,f,u,
    Form.id_read,h.b,h.e,h.c,h.f,h.u]
  linarith only [hR.sum]

end Base

end
section
/- YfZone -/
open Lotus.Violet
open Lotus.Violet.Lupin (Core)
variable {y : Point} {R : Bed} {v : ℝ} {z : Zone}

def Zone.Right (R : Bed) : Zone → Prop
  | .center => Core R
  | .first => ¬Core R ∧ Lupin.low R ≤ Lupin.high R
  | .second => ¬Core R ∧ Lupin.high R ≤ Lupin.low R

lemma zones (R : Bed) : ∃ z, Zone.Right R z := by
  by_cases hc : Core R
  · exact ⟨.center,hc⟩
  rcases le_total (Lupin.low R) (Lupin.high R) with hp | hp
  · exact ⟨.first,hc,hp⟩
  exact ⟨.second,hc,hp⟩

namespace Base
open Form (plus minus opp prod sq_read decimal)

lemma rd_rate (h : AtRow y R v) (hR : R.Legal) (hz : Zone.Right R z) :
    (rate z).read y 0 = Lupin.rate R := by
  cases z with
  | center => exact (rd_first h).trans (max_eq_left (Lupin.core_range hR hz).2.2.2.2).symm
  | first => exact (rd_first h).trans (max_eq_left hz.2).symm
  | second => exact (rd_second h).trans (max_eq_right hz.2).symm

lemma rd_slope (h : AtRow y R v) (hR : R.Legal) (hz : Zone.Right R z) :
    (slope z).read y 0 = Lupin.slope R := by
  simp only [slope,prod,minus,rd_rate h hR hz,rd_rebate h,rd_budget h,decimal,
    Form.frac_read,d127101,Lupin.slope]
  norm_num
  ring

lemma rd_intensity (y : Point) (hz : Zone.Right R z) :
    (intensity z).read y 0 = Lupin.intensity R := by
  cases z with
  | center => rw [Lupin.intensity_core hz,intensity,decimal];norm_num
  | first => rw [Lupin.intensity_rest hz.1,show intensity .first = dec 0 from rfl,decimal];norm_num
  | second => rw [Lupin.intensity_rest hz.1,show intensity .second = dec 0 from rfl,decimal];norm_num

lemma rd_small (h : AtRow y R v) :
    small.read y 0 = 0.022-(R.U+0.073*R.x+0.08*R.delta^2-0.024*R.l) := by
  simp only [small,plus,minus,prod,decimal,x,dd,l,u,Form.id_read,h.x,h.dd,h.l,h.u]
  norm_num;ring

lemma side_ok (h : AtRow y R v) (hz : Zone.Right R z) :
    0 ≤ (side z).read y 0 := by
  cases z with
  | center => rw [side,wider,rd_small h];exact sub_nonneg.mpr hz
  | first => change 0 ≤ (-small).read y 0;rw [opp,rd_small h];exact neg_nonneg.mpr (sub_nonpos.mpr (le_of_not_ge hz.1))
  | second => change 0 ≤ (-small).read y 0;rw [opp,rd_small h];exact neg_nonneg.mpr (sub_nonpos.mpr (le_of_not_ge hz.1))

lemma margin_ok (h : AtRow y R v) (hR : R.Legal) (hz : Zone.Right R z) :
    0 ≤ (margin z).read y 0 := by
  cases z
  · change 0 ≤ (first-second).read y 0
    rw [minus,rd_first h,rd_second h]
    exact sub_nonneg.mpr (Lupin.core_range hR hz).2.2.2.2
  · change 0 ≤ (first-second).read y 0
    rw [minus,rd_first h,rd_second h]
    exact sub_nonneg.mpr hz.2
  · change 0 ≤ (second-first).read y 0
    rw [minus,rd_first h,rd_second h]
    exact sub_nonneg.mpr hz.2

lemma priced_ok (h : AtRow y R v) (hR : R.Legal) (hz : Zone.Right R z) :
    All y (priced z) := by
  simp only [All,priced,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,rd_slope h hR hz,rd_rate h hR hz]
  exact ⟨Lupin.slope_nn hR,(Lupin.positive hR).le,side_ok h hz,margin_ok h hR hz⟩

end Base

end
section
/- YfRegion -/
open Lotus.Violet

namespace Base
open Form (plus minus opp prod sq_read decimal)
variable {y : Point} {R : Bed} {v : ℝ} {z : Zone}

lemma common_ok (h : AtRow y R v) (hR : R.Legal) :
    All y common := by
  simp only [All,common,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,prod,minus,decimal,sq_read,rd_charge h hR,rd_D h,rd_A h,
    rd_rebate h,rd_budget h,dd,x,u,b,e,c,f,l,Form.id_read,h.dd,h.x,h.u,h.b,h.e,h.c,h.f,h.l]
  have hd : 0 ≤ R.D := le_trans (by norm_num) hR.inner.left.le
  refine ⟨sq_nonneg _,(sq_nonneg _).trans hR.inner.corr,hR.inner.charge,hR.b,hR.p,hR.c,hR.q,?_,
    hd,Lupin.floor_nn hR,?_,sub_nonneg.mpr hR.inner.corr,?_,?_⟩
  · positivity
  · exact sub_nonneg.mpr (by unfold Bed.budget; linarith only [hR.inner.flat])
  · unfold Bed.A
    linarith only [hR.inner.corr,sq_nonneg (R.l+0.17240)]
  exact sub_nonneg.mpr (by linarith only [Lupin.base_le hR])

structure Extent (R : Bed) (a w U X B P L : ℝ) : Prop where
  left : a ≤ R.delta
  right : R.delta ≤ w
  eu : R.U ≤ U
  ex : R.x ≤ X
  norm : -w ≤ a
  eb : 512*U ≤ 36*B^2
  ep : 512*U ≤ 78*P^2
  el : X ≤ L^2
  b : 0 ≤ B
  p : 0 ≤ P
  l : 0 ≤ L

lemma box_ok (y : Point) (hR : R.Legal) (hz : Zone.Right R z) :
    Extent R ((dl z).read y 0) ((dh z).read y 0) ((um z).read y 0) ((xm z).read y 0)
      ((bm z).read y 0) ((em z).read y 0) ((lm z).read y 0) := by
  have ha : -0.85 ≤ R.delta := by unfold Bed.delta;linarith only [hR.inner.left]
  have hb : R.delta ≤ 5.622 := by unfold Bed.delta;linarith only [hR.inner.right]
  cases z with
  | center =>
    obtain ⟨hu,hx,hl,hr,_⟩ := Lupin.core_range hR hz
    change Extent R ((-dec 550000).read y 0) ((dec 550000).read y 0) ((dec 24000).read y 0)
      ((dec 560000).read y 0) ((dec 584238).read y 0) ((dec 396912).read y 0) ((dec 748332).read y 0)
    norm_num [opp,decimal] at hu hx hl hr ⊢
    exact ⟨hl,hr,hu,hx,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  | first | second =>
    change Extent R ((-dec 850000).read y 0) ((dec 5622000).read y 0) ((dec 7197000).read y 0)
      (Form.read y 0 28) ((dec 10117181).read y 0) ((dec 6873271).read y 0) ((dec 5291503).read y 0)
    have hc := hR.inner.high.le
    norm_num [opp,decimal,Form.r28] at ha hb hc ⊢
    exact ⟨ha,hb,hc,hR.inner.first.le,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

lemma Extent.bounds {a w U X B P L : ℝ} (H : Extent R a w U X B P L) (hR : R.Legal) :
    R.B ≤ B ∧ R.P ≤ P ∧ -L ≤ R.l ∧ R.l ≤ L ∧ R.delta^2 ≤ w^2 := by
  have hb : R.B^2 ≤ B^2 := by
    linarith only [hR.sum,hR.c,hR.q,H.eu,H.eb,sq_nonneg R.P]
  have hp : R.P^2 ≤ P^2 := by
    linarith only [hR.sum,hR.c,hR.q,H.eu,H.ep,sq_nonneg R.B]
  have h := abs_le_of_sq_le_sq' (hR.inner.corr.trans (H.ex.trans H.el)) H.l
  refine ⟨le_of_sq_le_sq hb H.b,le_of_sq_le_sq hp H.p,h.1,h.2,?_⟩
  have hl := H.norm.trans H.left
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr H.right)]

lemma limits_ok (h : AtRow y R v) (hR : R.Legal) (hz : Zone.Right R z) :
    All y (limits z) := by
  have H := box_ok y hR hz
  obtain ⟨hb,hp,hl,hr,hd⟩ := H.bounds hR
  simp only [All,limits,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    plus,minus,prod,sq_read,d,dd,x,u,b,e,l,Form.id_read,h.d,h.dd,h.x,h.u,h.b,h.e,h.l]
  refine ⟨sub_nonneg.mpr H.left,sub_nonneg.mpr H.right,sub_nonneg.mpr H.eu,sub_nonneg.mpr H.ex,?_,
    sub_nonneg.mpr hb,sub_nonneg.mpr hp,?_,sub_nonneg.mpr hr,sub_nonneg.mpr hd⟩
  · linarith only [mul_nonneg (sub_nonneg.mpr H.left) (sub_nonneg.mpr H.right)]
  linarith only [hl]

lemma gram_ok (h : AtRow y R v) (hR : R.Legal) : Grams y matrices := by
  simp only [Grams,matrices,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    plus,prod,sq_read,Form.r2,Form.frac_read,Form.vec_read,rd_charge h hR,d512,
    x,b,e,l,Form.id_read,h.x,h.b,h.e,h.l]
  constructor
  · intro z
    linarith only [mul_nonneg (sub_nonneg.mpr hR.inner.corr) (sq_nonneg (coeff z 0)),
      sq_nonneg (R.l*coeff z 0+coeff z 1)]
  intro z
  linarith only [sq_nonneg (R.B*coeff z 0+coeff z 1),sq_nonneg (R.P*coeff z 0+coeff z 2)]

end Base

end
section
/- YfCover -/
open Lotus.Violet

def scaled (n : ℕ) := (n:ℝ)/1000000
lemma scaled_nn (n : ℕ) : 0 ≤ scaled n := by unfold scaled;positivity

lemma Form.scale_read (y : Point) (z n : ℕ) : (dec n).read y z = scaled n := Form.decimal ..

structure Cell.Has (d : Cell) (o : Leaf) : Prop where
  lo : scaled d.lo ≤ o.m
  hi : o.m ≤ scaled d.hi
  vl : scaled d.a ≤ o.V
  vh : o.V ≤ scaled d.b

namespace Plot
variable {p : Plot} {o : Leaf} {R : Bed} {z : Zone}

structure FitsV (p : Plot) (o : Leaf) : Prop where
  lo : scaled p.lo ≤ o.m
  hi : o.m ≤ scaled p.hi
  vl : scaled p.vl ≤ o.V
  vh : o.V ≤ scaled p.vh
  sl : scaled p.sl ≤ o.S
  sm : o.S ≤ scaled p.sm

structure Fits (p : Plot) (o : Leaf) : Prop extends FitsV p o where
  jm : o.J ≤ scaled p.jm
  gm : o.G ≤ scaled p.gm

lemma fitsV (H : p.SafeV) (h : p.toCell.Has o) (P : Aspen.Profile o.m o.V o.J) :
    p.FitsV o := by
  obtain ⟨hv,hw,hs,ht⟩ := H
  have hl := h.lo
  have hr := h.hi
  have h₁ := pow_le_pow_left₀ (scaled_nn _) hl 2
  have h₂ := pow_le_pow_left₀ P.start hr 2
  unfold scaled at hl hr h₁ h₂
  have h₃ : scaled p.vl ≤ o.V := by
    rcases hv with e | e
    · exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr e) (by norm_num)) h.vl
    have a : 1000000*(p.vl:ℝ) ≤ (p.lo:ℝ)^2 := by exact_mod_cast e
    unfold scaled
    linarith only [a,h₁,P.moment]
  have h₄ : o.V ≤ scaled p.vh := by
    unfold scaled
    rcases hw with e | e | e | e
    · exact le_trans h.vh (div_le_div_of_nonneg_right (Nat.cast_le.mpr e) (by norm_num))
    · exact P.shape.trans (hr.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr e) (by norm_num)))
    · have a : (522060:ℝ) ≤ p.vh := by exact_mod_cast e
      linarith only [a,P.second]
    have a : (3283900:ℝ) ≤ p.lo+5*p.vh := by exact_mod_cast e
    linarith only [a,hl,P.fifth]
  refine ⟨h.lo,h.hi,h₃,h₄,?_,?_⟩
  · rcases hs with e|e
    · rw [e]
      simpa [scaled,Leaf.S] using P.moment
    have a : 1000000*(p.sl:ℝ)+(p.hi:ℝ)^2 ≤ 1000000*p.vl := by exact_mod_cast e
    unfold Leaf.S scaled
    unfold scaled at h₃
    linarith only [a,h₂,h₃]
  rcases ht with e|e
  · have a : (250000:ℝ) ≤ p.sm := by exact_mod_cast e
    unfold Leaf.S scaled
    linarith only [a,P.shape,sq_nonneg (o.m-1/2)]
  have a : 1000000*(p.vh:ℝ) ≤ 1000000*p.sm+(p.lo:ℝ)^2 := by exact_mod_cast e
  unfold Leaf.S scaled
  unfold scaled at h₄
  linarith only [a,h₁,h₄]

lemma fits (H : p.Safe z) (h : p.toCell.Has o) (P : Aspen.Profile o.m o.V o.J) :
    p.Fits o := by
  have T := fitsV H.1 h P
  obtain ⟨hj,hg⟩ := H.2.1
  have hl := T.lo
  have hr := T.hi
  have hv := T.vl
  have hs := T.sm
  unfold scaled at hl hr hv hs
  have hJ : o.J ≤ scaled p.jm := by
    unfold scaled
    rcases hj with e|e|e|e|e|e
    · have a : 4*(p.sm:ℝ) ≤ p.jm := by exact_mod_cast e
      unfold Leaf.S at hs
      linarith only [a,hs,P.variance]
    · have a : 5124*(p.hi:ℝ)+794000 ≤ 1000*p.jm+5124*p.vl := by exact_mod_cast e
      linarith only [a,hr,hv,P.path]
    · have a : (265880000:ℝ) ≤ 142*p.jm+500*p.vl := by exact_mod_cast e
      linarith only [a,hv,P.black]
    · have a : (334990000:ℝ) ≤ 177*p.jm+100*p.lo+500*p.vl := by exact_mod_cast e
      linarith only [a,hl,hv,P.white]
    · have a : (235670000:ℝ)+50*p.hi ≤ 145*p.jm+500*p.vl := by exact_mod_cast e
      linarith only [a,hr,hv,P.berry]
    have a : (17907000:ℝ)+15*p.hi ≤ 15*p.jm+50*p.vl := by exact_mod_cast e
    linarith only [a,hr,hv,P.red]
  refine ⟨T,hJ,?_⟩
  have a : 4*(p.sm:ℝ)+3*p.jm ≤ 4*p.gm := by exact_mod_cast hg
  unfold Leaf.G scaled
  unfold scaled at hJ
  linarith only [a,hJ,hs]

end Plot

end
end
end Linnik2.VioletLedger

namespace Linnik2.VioletLedger.Stem
noncomputable section
open Lotus.Violet
open Form (plus minus prod decimal scale_read)

/- YfSight -/
def adj (x : ℝ) (o : Leaf) :=
  (1.1*o.V+o.w+Aspen.pad 1.1*o.X)/(1.1+Aspen.pad 1.1*x)-o.V

structure Reads (a : Point) (o : Leaf) (r : ℝ) (i : ℕ) : Prop where
  m : a i = o.m
  V : a (i+1) = o.V
  S : a (i+2) = o.S
  J : a (i+3) = o.J
  H : a (i+4) = o.H
  K : a (i+5) = o.K
  yo : a (i+6) = o.y₀
  wo : a (i+7) = o.w₀
  y : a (i+8) = o.y
  w : a (i+9) = o.w
  B : a (i+10) = max o.B (-0.051*o.S)
  C : a (i+11) = o.C
  L : a (i+12) = o.L
  q : a (i+13) = r
  adj_eq : a (slot i) = adj (a 2) o

variable {a : Point} {o : Leaf} {r : ℝ} {i : ℕ} {p : Plot}
variable {D : Bed} {v : ℝ} {z : Zone}

lemma rd_G (h : Reads a o r i) (j : ℕ) : (G i).read a j = o.G := by
  simp only [G,plus,prod,S,J,Form.id_read,h.S,h.J,decimal,Leaf.G]
  norm_num

lemma rd_G2 (h : Reads a o r i) (j : ℕ) : (G2 i).read a j = o.S+2*o.J := by
  simp only [G2,plus,prod,S,J,Form.id_read,h.S,h.J,Form.r2]

lemma rd_R (h : Reads a o r i) (j : ℕ) : (R i).read a j = o.R := by
  simp only [R,minus,y,yo,Form.id_read,h.y,h.yo,Leaf.R]

lemma rd_T (h : Reads a o r i) (j : ℕ) : (T i).read a j = o.T := by
  simp only [T,minus,w,wo,Form.id_read,h.w,h.wo,Leaf.T]

lemma rd_j (h : Reads a o r i) (d : Base.AtRow a D v) (k : ℕ) :
    (j i).read a k = Lotus.Violet.Z D o 1.1-o.V := by
  rw [j,Form.id_read,h.adj_eq,d.x]
  rfl

lemma rd_pick (h : Reads a o r i) (d : Base.AtRow a D v) (k : ℕ) :
    (pick i).read a k = Lotus.Violet.Z D o 1.1 := by
  rw [pick,plus,rd_j h d,V,Form.id_read,h.V]
  ring

lemma rd_Z (h : Reads a o r i) (d : Base.AtRow a D v) (hz : Zone.Right D z) :
    (Z i z).read a 0 = o.V+0.5*(Lotus.Violet.Z D o 1.1-o.V)+Lupin.intensity D*o.w₀ := by
  simp only [Z,plus,prod,V,wo,Form.id_read,h.V,h.wo,Base.rd_intensity a hz,rd_j h d,decimal]
  norm_num

lemma fields_ok (h : Reads a o r i) (F : p.Fits o) (P : Aspen.Profile o.m o.V o.J) :
    All a (fields i p) := by
  simp only [All,fields,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    plus,minus,prod,Form.r4,scale_read,rd_G h,m,V,J,S,Form.id_read,h.m,h.V,h.S,h.J]
  refine ⟨sub_nonneg.mpr F.lo,sub_nonneg.mpr F.hi,sub_nonneg.mpr F.vl,sub_nonneg.mpr F.vh,
    sub_nonneg.mpr F.sl,sub_nonneg.mpr F.sm,P.nonneg,sub_nonneg.mpr P.variance,sub_nonneg.mpr P.shape,
    sub_nonneg.mpr F.jm,sub_nonneg.mpr F.gm,?_⟩
  unfold Leaf.S
  linarith only [mul_nonneg (sub_nonneg.mpr F.lo) (sub_nonneg.mpr F.hi)]

lemma lines_ok (h : Reads a o r i) (P : Aspen.Profile o.m o.V o.J) : All a (lines i) := by
  simp only [All,lines,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    plus,minus,prod,Form.r5,decimal,m,V,J,Form.id_read,h.m,h.V,h.J]
  exact ⟨by linarith only [P.path],by linarith only [P.fifth],by linarith only [P.motion],
    by linarith only [P.black],by linarith only [P.white],by linarith only [P.berry],
    by linarith only [P.red]⟩

lemma ash_ok (h : Reads a o r i) (P : Aspen.Higher o.m o.V o.J o.H) : All a (ash i) := by
  simp only [All,ash,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    minus,prod,decimal,m,V,J,H,Form.id_read,h.m,h.V,h.J,h.H]
  exact ⟨by linarith only [P.first],by linarith only [P.second],by linarith only [P.third],
    by linarith only [P.fourth]⟩

lemma iris_ok (h : Reads a o r i) (P : Iris.Faces o.m o.V o.J o.H o.K) : All a (iris i) := by
  simp only [All,iris,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    plus,minus,prod,Form.r2,Form.r5,Form.r6,decimal,m,V,J,H,K,Form.id_read,h.m,h.V,h.J,h.H,h.K]
  exact ⟨by linarith only [P.row1],by linarith only [P.row2],by linarith only [P.row3],
    by linarith only [P.row4],by linarith only [P.row5],by linarith only [P.row6],
    by linarith only [P.row7],by linarith only [P.row8]⟩

lemma square_ok (h : Reads a o r i) (d : Base.AtRow a D v) (E : IrisDual.Layer D o r) :
    All a (square i) := by
  simp only [All,square,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    plus,minus,prod,decimal,rd_G h,J,S,B,C,q,Base.b,Base.e,Form.id_read,h.J,h.S,h.B,h.C,h.q,d.b,d.e]
  have hs := E.base.crown
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hs.second
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp E.sq.2
  have he : max o.B (-0.051*o.S) = o.B := max_eq_left (by linarith only [hs.floor])
  rw [he]
  exact ⟨by linarith only [hs.floor],by linarith only [h₁],
    by linarith only [h₂],hs.abs,E.sq.1,sub_nonneg.mpr h₃,sub_nonneg.mpr h₄⟩

end
end Linnik2.VioletLedger.Stem

namespace Linnik2.VioletLedger
noncomputable section

section
/- YfSize -/
open Lotus.Violet

namespace Stem
open Form (plus minus prod decimal scale_read)
variable {a : Point} {o : Leaf} {r : ℝ} {i : ℕ} {p : Plot}
variable {D : Bed} {z : Zone}

lemma tilt_ok (E : Rules D o) (hz : Zone.Right D z) :
    let a := o.V+0.5*(Lotus.Violet.Z D o 1.1-o.V)+Lupin.intensity D*o.w₀
    0 ≤ a ∧ a ≤ 1 := by
  have P := E.crown.profile
  have hv := (sq_nonneg _).trans P.moment
  have H := E.sq
  obtain ⟨h₀,h₁⟩ := pick_range E
  dsimp only
  rcases z with _ | _ | _
  · rw [Lupin.intensity_core hz]
    constructor <;> linarith only [hv,P.second,H.1,H.2,h₀,h₁]
  all_goals
    rw [Lupin.intensity_rest hz.1]
    constructor <;> linarith only [hv,P.second,h₀,h₁]

lemma shapes_ok {v : ℝ} (h : Reads a o r i) (d : Base.AtRow a D v) (E : Rules D o) (hz : Zone.Right D z) :
    All a (shapes i z) := by
  have P := E.crown.profile
  obtain ⟨h₁,h₂⟩ := tilt_ok E hz
  have hs : 0 ≤ o.S := sub_nonneg.mpr P.moment
  have hg : 0 ≤ o.G := add_nonneg hs (mul_nonneg (by norm_num) P.nonneg)
  simp only [All,shapes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    plus,minus,prod,Form.r1,decimal,rd_Z h d hz,rd_G h,m,V,S,H,K,yo,wo,Form.id_read,
    h.m,h.V,h.S,h.H,h.K,h.yo,h.wo]
  exact ⟨sub_nonneg.mpr E.seq.mid,sub_nonneg.mpr E.seq.tail,E.seq.low,hs,P.start,
    (sq_nonneg _).trans P.moment,hg,h₁,sub_nonneg.mpr h₂,by linarith only [E.sq.1],
    by linarith only [E.sq.2],by linarith only [E.rest.1],by linarith only [E.rest.2]⟩

lemma cubic_cap {C k S t w : ℝ} (hs : 0 ≤ S) (ht : S ≤ t) (hw : 0 ≤ w)
    (hc : C ≤ k*S*Real.sqrt S) (hm : k^2*t ≤ w^2) : C ≤ w*S := by
  have h : k*Real.sqrt S ≤ w := by
    apply le_of_sq_le_sq _ hw
    rw [mul_pow,Real.sq_sqrt hs]
    exact (mul_le_mul_of_nonneg_left ht (sq_nonneg k)).trans hm
  exact hc.trans ((by ring : k*S*Real.sqrt S = (k*Real.sqrt S)*S).le.trans
    (mul_le_mul_of_nonneg_right h hs))

lemma bed_max (hD : D.Legal) (hz : Zone.Right D z) : D.U ≤ scaled z.cap := by
  cases z with
  | center =>
    have h := (Lupin.core_range hD hz).1
    norm_num [scaled,Zone.cap] at h ⊢
    exact h
  | first | second =>
    have h := hD.inner.high.le
    norm_num [scaled,Zone.cap] at h ⊢
    exact h

lemma cube_max (hD : D.Legal) (hz : Zone.Right D z) :
    D.C ≤ 102.4*scaled z.cap := by
  linarith only [hD.sum,sq_nonneg D.B,sq_nonneg D.P,hD.q,bed_max hD hz]

lemma tail_cap (hD : D.Legal) (hz : Zone.Right D z) (ho : Crown D o) (F : p.Fits o)
    (H : p.SafeC z) : - (scaled p.cl*o.S) ≤ o.L ∧ o.L ≤ scaled p.cl*o.S := by
  have hs : 0 ≤ o.S := sub_nonneg.mpr ho.profile.moment
  have ht : 102.4*scaled z.cap*scaled p.sm ≤ (scaled p.cl)^2 := by
    have b : 512*(z.cap:ℝ)*p.sm ≤ 5*(p.cl:ℝ)^2 := by exact_mod_cast H.2.2.2
    unfold scaled
    linarith only [b]
  have ha := mul_le_mul (cube_max hD hz) F.sm hs (mul_nonneg (by norm_num) (scaled_nn _))
  refine abs_le_of_sq_le_sq' (ho.cubes.1.trans ?_) (mul_nonneg (scaled_nn _) hs)
  rw [mul_pow]
  exact (by ring : D.C*o.S^3 = D.C*o.S*o.S^2).le.trans
    (mul_le_mul_of_nonneg_right (ha.trans ht) (sq_nonneg _))

lemma bounds_ok (h : Reads a o r i) (hD : D.Legal) (hz : Zone.Right D z)
    (ho : Crown D o) (F : p.Fits o) (H : p.SafeC z) : All a (bounds i p) := by
  have hs : 0 ≤ o.S := sub_nonneg.mpr ho.profile.moment
  have hj := ho.profile.nonneg
  have hg : 0 ≤ o.G := add_nonneg hs (mul_nonneg (by norm_num) hj)
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ho.third
  have h₃ := tail_cap hD hz ho F H
  simp only [All,bounds,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    plus,minus,prod,scale_read,rd_G h,S,J,C,L,Form.id_read,h.S,h.J,h.C,h.L]
  refine ⟨sub_nonneg.mpr (cubic_cap hs F.sm (scaled_nn _) h₁ ?_),
    sub_nonneg.mpr (cubic_cap hj F.jm (scaled_nn _) h₂ ?_),
    sub_nonneg.mpr (cubic_cap hg F.gm (scaled_nn _) ho.filtered ?_),
    sub_nonneg.mpr h₃.2,by linarith only [h₃.1]⟩
  · have a : 8242641*(p.sm:ℝ) ≤ 100*(p.cs:ℝ)^2 := by exact_mod_cast H.1
    unfold scaled
    linarith only [a]
  · have a : 43264*(p.jm:ℝ) ≤ (p.cj:ℝ)^2 := by exact_mod_cast H.2.1
    unfold scaled
    linarith only [a]
  have a : 33131536*(p.gm:ℝ) ≤ 10000*(p.cg:ℝ)^2 := by exact_mod_cast H.2.2.1
  unfold scaled
  linarith only [a]

end Stem

end
section
/- YfKernel -/
open Finset
variable {n m : ℕ} {e : Point} {z : ℕ} {A : Table}

def data (n : ℕ) (e : Point) (z : ℕ) (A : Table) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (A i.val j.val).read e z

def Good (e : Point) (n : ℕ) (A : Table) := ∀ z, (data n e z A).PosSemidef

lemma stripe_read (e : Point) (z n : ℕ) (f : ℕ → Form) :
    (stripe n f).read e z = ∑ i : Fin n, (f i).read e z := by
  rw [←Finset.sum_range (fun i => (f i).read e z)]
  induction n with
  | zero => exact (Form.r0 ..).trans (by simp)
  | succ n ih =>
    change (stripe n f+f n).read e z = _
    rw [Form.plus,ih,Finset.sum_range_succ]

lemma real_quad {I : Type} [Fintype I] {M : Matrix I I ℝ} (h : M.PosSemidef) (v : I → ℝ) :
    0 ≤ ∑ i, v i * ∑ j, M i j * v j := by
  simpa only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial] using h.dotProduct_mulVec_nonneg v

lemma quad_ok (h : Good e n A) (z : ℕ) (v : ℕ → Form := Form.vector) :
    0 ≤ (quad n A v).read e z := by
  simp only [quad,stripe_read,Form.prod]
  exact real_quad (h z) (fun i => (v i.val).read e z)

lemma table_good (t : List (List Form))
    (h : ∀ (z : ℕ) (v : Fin n → ℝ), 0 ≤ ∑ i, v i * ∑ j, (table t i.val j.val).read e z * v j) :
    Good e n (table t) := by
  intro z
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply,data,Matrix.of_apply,star_trivial,table,max_comm j.val,
      min_comm j.val]
  intro v
  simpa only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,data,Matrix.of_apply] using h z v

lemma double_origin {I K : Type} [Fintype I] [Fintype K] (M : Matrix I I ℝ)
    (h : M.PosSemidef) (s t : K → I) (v : K → ℝ) :
    0 ≤ ∑ i, v i * ∑ j, (M (s i) (s j)*M (t i) (t j)-M (s i) (t j)*M (t i) (s j))*v j := by
  let p : K ⊕ K → I × I := Sum.elim (fun i => (s i,t i)) (fun i => (t i,s i))
  let u : K ⊕ K → ℝ := Sum.elim v (fun i => -v i)
  have H := real_quad ((h.kronecker h).submatrix p) u
  simp only [Fintype.sum_sum_type,Matrix.submatrix_apply,p,u,Sum.elim_inl,Sum.elim_inr,
    Matrix.kroneckerMap_apply,mul_neg,Finset.sum_neg_distrib] at H
  have hh (i : K) : ∑ j, (M (s i) (s j)*M (t i) (t j)-M (s i) (t j)*M (t i) (s j))*v j =
      (∑ j, M (s i) (s j)*M (t i) (t j)*v j) - ∑ j, M (s i) (t j)*M (t i) (s j)*v j := by
    simp only [sub_mul,Finset.sum_sub_distrib]
  simp_rw [hh]
  let w (i : K) := v i*((∑ j, M (s i) (s j)*M (t i) (t j)*v j) - ∑ j, M (s i) (t j)*M (t i) (s j)*v j)
  have hb : (∑ i, -v i*((∑ j, M (t i) (s j)*M (s i) (t j)*v j) +
      -(∑ j, M (t i) (t j)*M (s i) (s j)*v j))) = ∑ i, w i := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [w,mul_comm (M (t i) _) (M (s i) _)]
    ring
  rw [hb] at H
  simp only [w,←sub_eq_add_neg] at H
  linarith only [H]

lemma wedge_ok (h : Good e n A) (s t : List ℕ)
    (hs : ∀ i : Fin m, s.getD i.val 0 < n) (ht : ∀ i : Fin m, t.getD i.val 0 < n) (z : ℕ) :
    0 ≤ (wedge m A s t).read e z := by
  simp only [wedge,quad,stripe_read,couple,Form.prod,Form.minus,Form.vec_read]
  exact double_origin _ (h z) (fun i => ⟨_,hs i⟩) (fun i => ⟨_,ht i⟩) (fun i => coeff z i.val)

lemma wedge3_ok (h : Good e 3 A) (z : ℕ) : 0 ≤ (wedge3 A).read e z :=
  wedge_ok h _ _ (by decide) (by decide) z

lemma wedge4_ok (h : Good e 4 A) (z : ℕ) : 0 ≤ (wedge4 A).read e z :=
  wedge_ok h _ _ (by decide) (by decide) z

lemma wedge7_ok (h : Good e 7 A) (z : ℕ) : 0 ≤ (wedge7 A).read e z :=
  wedge_ok h _ _ (by decide) (by decide) z

end
section
/- YfPolar -/
open Form (sq_read plus prod vec_read)
variable {a b c : ℝ}

def Positive2 (a b c : ℝ) := ∀ x y : ℝ, 0 ≤ a*x^2+2*b*x*y+c*y^2

lemma positive2 (ha : 0 ≤ a) (hc : 0 ≤ c) (h : b^2 ≤ a*c) : Positive2 a b c := by
  intro x y
  have e : -(2*b*x*y) ≤ a*x^2+c*y^2 := by
    refine le_of_sq_le_sq ?_ (add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hc (sq_nonneg _)))
    linarith only [sq_nonneg (a*x^2-c*y^2),mul_le_mul_of_nonneg_right h (sq_nonneg (x*y))]
  linarith only [e]

lemma Positive2.det (h : Positive2 a b c) : b^2 ≤ a*c := by
  have h₁ : 0 ≤ a := by simpa using h 1 0
  have h₂ : 0 ≤ c := by simpa using h 0 1
  rcases h₁.eq_or_lt with h₁ | h₁
  · rcases h₂.eq_or_lt with h₂ | h₂
    · rw [←h₁,←h₂] at h ⊢
      linarith only [h 1 (-b)]
    apply le_of_mul_le_mul_left _ h₂
    linarith only [h c (-b)]
  apply le_of_mul_le_mul_left _ h₁
  linarith only [h (-b) a]

lemma Positive2.left (h : Positive2 a b c) : 0 ≤ a := by simpa using h 1 0
lemma Positive2.right (h : Positive2 a b c) : 0 ≤ c := by simpa using h 0 1

lemma Positive2.of_left (ha : 0 < a) (h : b^2 ≤ a*c) : Positive2 a b c :=
  positive2 ha.le (nonneg_of_mul_nonneg_right ((sq_nonneg b).trans h) ha) h

lemma bil_read (e : Point) (z : ℕ) (x y w : Form) :
    (bil x y w).read e z = x.read e z*coeff z 0^2+2*y.read e z*coeff z 0*coeff z 1+
      w.read e z*coeff z 1^2 := by simp only [bil,prod,plus,sq_read,vec_read,Form.r2]

lemma tri_read (e : Point) (z : ℕ) (a b c d f g : Form) :
    (tri a b c d f g).read e z = a.read e z*coeff z 0^2+2*b.read e z*coeff z 0*coeff z 1+
      c.read e z*coeff z 1^2+g.read e z*coeff z 2^2+2*d.read e z*coeff z 0*coeff z 2+
      2*f.read e z*coeff z 1*coeff z 2 := by simp only [tri,bil_read,prod,plus,sq_read,vec_read,Form.r2]

lemma rh_read (e : Point) (z : ℕ) : rh.read e z = 0.17240 := by rw [rh,Form.decimal];norm_num

lemma lookup_zero (x : Form) (t : List Form) : lookup (x::t) 0 = x := rfl
lemma lookup_succ (x : Form) (t : List Form) (j : ℕ) : lookup (x::t) (j+1) = lookup t j := rfl

end
end
end Linnik2.VioletLedger

namespace Linnik2.VioletLedger.Stem
noncomputable section
open Lotus.Violet

section
/- YfMoment -/
open Form (minus plus prod sq_read vec_read decimal)
variable {a : Point} {o : Leaf} {r : ℝ} {i : ℕ} {p : Plot}
variable {D : Bed} {v : ℝ} {z : Zone}

lemma moment_good (h : Reads a o r i) (d : Base.AtRow a D v) (E : o.Gram D) :
    Good a 4 (moment i) := by
  apply table_good
  intro j t
  simp [Fin.sum_univ_succ,table,List.getD,lookup_zero,lookup_succ]
  simp only [minus,prod,sq_read,rd_R h,rd_T h,rh_read,S,H,m,V,K,yo,wo,Base.l,Base.x,
    Form.id_read,h.S,h.H,h.m,h.V,h.K,h.yo,h.wo,d.l,d.x,Leaf.S]
  linarith only [E (t 0) (t 1) (t 2) (t 3)]

lemma unc_ok (h : Reads a o r i) (d : Base.AtRow a D v) (E : o.Gram D) (j : ℕ) :
    0 ≤ (uncentered i).read a j := by
  simp only [uncentered,prod,plus,vec_read,Form.r2,sq_read,rd_R h,rd_T h,rh_read,
    H,m,V,K,yo,wo,Base.l,Base.x,Form.id_read,h.H,h.m,h.V,h.K,h.yo,h.wo,d.l,d.x]
  linarith only [E (coeff j 1) (coeff j 2) (coeff j 3) (coeff j 4),
    sq_nonneg (coeff j 0+coeff j 1*o.m+coeff j 2*o.V)]

lemma blends_ok (h : Reads a o r i) (d : Base.AtRow a D v) (hD : D.Legal) (E : o.Gram D) :
    Grams a (blends i) := by
  simp only [Grams,blends,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    prod,plus,sq_read,Form.r2,Base.d,Base.dd,Base.x,Base.l,Form.id_read,d.d,d.dd,d.x,d.l]
  refine ⟨?_,?_,wedge4_ok (moment_good h d E)⟩
  · intro j
    linarith only [sq_nonneg ((probe i 0).read a j+D.delta*(probe i 8).read a j)]
  intro j
  linarith only [sq_nonneg ((probe i 0).read a j+D.l*(probe i 8).read a j),
    mul_le_mul_of_nonneg_right hD.inner.corr (sq_nonneg ((probe i 8).read a j))]

end
section
/- YfPlane -/
open Form (minus plus prod sq_read vec_read decimal)
variable {a : Point} {o : Leaf} {r : ℝ} {i : ℕ} {p : Plot}
variable {D : Bed} {v : ℝ} {z : Zone}

structure Planes (D : Bed) (o : Leaf) : Prop where
  field : o.y^2 ≤ D.A*o.S
  gap : o.R^2 ≤ D.x*o.S
  second : o.w^2 ≤ (o.K-o.V^2)*D.A
  lesser : o.T^2 ≤ (o.K-o.V^2)*D.x
  root : o.w₀^2 ≤ 0.17240^2*(o.K-o.V^2)
  plus : o.y₀^2 ≤ 0.225*(0.225*o.S+o.w₀-2*o.m*o.y₀)
  minus : o.y₀^2 ≤ 0.271*(0.271*o.S-o.w₀+2*o.m*o.y₀)

lemma planes (E : Rules D o) : Planes D o := by
  have h := E.gram
  refine ⟨Positive2.det ?_,Positive2.det ?_,Positive2.det ?_,Positive2.det ?_,
    Positive2.det ?_,?_,?_⟩
  · intro x y
    have t := h y 0 x x
    unfold Leaf.R at t
    unfold Leaf.S Bed.A
    linarith only [t]
  · intro x y
    unfold Leaf.S
    linarith only [h y 0 0 x]
  · intro x y
    have t := h 0 x y y
    unfold Leaf.T at t
    unfold Bed.A
    linarith only [t]
  · intro x y
    linarith only [h 0 x 0 y]
  · intro x y
    linarith only [h 0 y x 0]
  · unfold Leaf.S
    linarith only [E.plus]
  unfold Leaf.S
  linarith only [E.minus]

lemma planar_ok (h : Reads a o r i) (d : Base.AtRow a D v) (E : Rules D o) :
    All a (planar i) := by
  have W := planes E
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp E.crown.first
  simp only [All,planar,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    prod,plus,minus,sq_read,Form.r2,decimal,rh_read,rd_G h,rd_R h,rd_T h,Base.rd_A d,Base.x,
    m,V,S,J,K,y,w,yo,wo,Form.id_read,h.m,h.V,h.S,h.J,h.K,h.y,h.w,h.yo,h.wo,d.x]
  exact ⟨sub_nonneg.mpr W.field,sub_nonneg.mpr W.gap,sub_nonneg.mpr W.second,
    sub_nonneg.mpr W.lesser,sub_nonneg.mpr h₂,sub_nonneg.mpr W.root,by linarith only [W.plus],
    by linarith only [W.minus],by linarith only [h₁],by linarith only [E.crown.osier]⟩

lemma core_ok (h : Reads a o r i) (d : Base.AtRow a D v) (E : Rules D o) :
    Grams a (core i) := by
  have c := E.crown
  have P := c.profile
  have h₁ := (le_min_iff.mp c.first).1
  have h₂ := c.osier
  have h₃ := (planes E).plus
  have h₄ := (planes E).minus
  simp only [Grams,core,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    tri_read,bil_read,prod,minus,plus,sq_read,Form.r1,Form.r2,decimal,rh_read,rd_R h,rd_G h,
    S,J,V,H,K,m,yo,wo,Base.l,Base.x,Form.id_read,h.S,h.J,h.V,h.H,h.K,h.m,h.yo,h.wo,d.l,d.x]
  refine ⟨unc_ok h d E.gram,?_,?_,?_,?_,?_,?_,quad_ok (moment_good h d E.gram),?_,?_⟩
  · intro j
    unfold Leaf.S
    linarith only [E.gram (coeff j 0) 0 (coeff j 1) (coeff j 2)]
  · intro j
    exact positive2 (sub_nonneg.mpr P.shape) (sub_nonneg.mpr E.seq.tail) E.seq.third _ _
  · intro j
    exact positive2 P.start (E.seq.low.trans E.seq.tail) E.seq.first _ _
  · intro j
    exact positive2 (sub_nonneg.mpr (by linarith only [P.last])) (sub_nonneg.mpr E.seq.mid)
      E.seq.second _ _
  · intro j
    exact Positive2.of_left (by norm_num) (by linarith only [h₁]) _ _
  · intro j
    exact Positive2.of_left (by norm_num) (by linarith only [h₂]) _ _
  · intro j
    exact Positive2.of_left (by norm_num) (by linarith only [h₃]) _ _
  intro j
  exact Positive2.of_left (by norm_num) (by linarith only [h₄]) _ _

end
section
/- YfDispersion -/
open Form (plus minus prod sq_read decimal)
variable {a : Point} {o : Leaf} {q₀ v : ℝ} {i : ℕ} {D : Bed}

lemma picked (E : Rules D o) :
    (1.1+125/351*D.x)*Lotus.Violet.Z D o 1.1 = 1.1*o.V+o.w+125/351*o.X := by
  have hx := E.range.1.trans E.range.2
  have hd : 0 < (1.1:ℝ)+125/351*D.x := by positivity
  unfold Lotus.Violet.Z
  rw [show Aspen.pad 1.1 = (125:ℝ)/351 by norm_num [Aspen.pad],mul_div_cancel₀ _ hd.ne']

lemma rd_drift (h : Reads a o q₀ i) (d : Base.AtRow a D v) (E : Rules D o) (k : ℕ) :
    (drift i).read a k = o.X-D.x*Lotus.Violet.Z D o 1.1 := by
  simp only [drift,minus,prod,decimal,rd_j h d,w,Form.id_read,h.w]
  linarith only [picked E]

lemma rd_X (h : Reads a o q₀ i) (d : Base.AtRow a D v) (E : Rules D o) (k : ℕ) :
    (X i).read a k = o.X := by
  rw [X,plus,prod,rd_drift h d E,rd_pick h d,Base.x,Form.id_read,d.x,sub_add_cancel]

lemma density_ok (h : Reads a o q₀ i) (d : Base.AtRow a D v) (E : Rules D o) :
    All a (densityCuts i) := by
  simp only [All,densityCuts,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,prod,minus,sq_read,rd_pick h d,rd_X h d E,rd_R h,rd_T h,
    Form.r1,V,m,S,Base.x,Form.id_read,h.V,h.m,h.S,d.x]
  have H := pick_range E
  exact ⟨H.1,sub_nonneg.mpr H.2,E.range.1,sub_nonneg.mpr E.range.2,sub_nonneg.mpr E.x₁,
    sub_nonneg.mpr E.x₂,sub_nonneg.mpr (E.x₃.trans_eq (mul_comm ..)),
    sub_nonneg.mpr (E.x₄.trans_eq (mul_comm ..)),sub_nonneg.mpr E.x₅⟩

lemma corner (E : Rules D o) : Positive2 o.S (o.T-o.m*o.R) (o.X-o.R^2) :=
  positive2 (sub_nonneg.mpr E.crown.profile.moment) (sub_nonneg.mpr E.x₁) E.x₅

lemma triangle (E : Rules D o) (a b c : ℝ) :
    0 ≤ 1*a^2+2*o.m*a*b+o.V*b^2+o.X*c^2+2*o.R*a*c+2*o.T*b*c := by
  have t := corner E b c
  unfold Leaf.S at t
  linarith only [t,sq_nonneg (a+o.m*b+o.R*c)]

lemma grams_ok (h : Reads a o q₀ i) (d : Base.AtRow a D v) (E : Rules D o) :
    Grams a (densityGrams i) := by
  have P := E.crown.profile
  have hv := (sq_nonneg _).trans P.moment
  have hm : 0 ≤ 1-o.m := by linarith only [P.last]
  have hu : 0 ≤ 1-o.V := by linarith only [P.second]
  simp only [Grams,densityGrams,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,tri_read,bil_read,prod,minus,sq_read,rd_X h d E,rd_R h,rd_T h,
    Form.r1,V,m,S,Base.x,Form.id_read,h.V,h.m,h.S,d.x]
  exact ⟨fun _ => triangle E _ _ _,fun _ => corner E _ _,
    fun _ => positive2 hm (sub_nonneg.mpr E.range.2) E.x₂ _ _,
    fun _ => positive2 hu (sub_nonneg.mpr E.range.2) E.x₄ _ _,
    fun _ => positive2 hv E.range.1 E.x₃ _ _,
    fun _ => positive2 zero_le_one E.range.1 (by rw [one_mul];exact E.x₁) _ _⟩

end
section
/- YfOffset -/
variable {D : Bed} {o : Leaf} {n c e p y x t : ℝ}

def shift₀ (o : Leaf) := o.V+10/11*o.w₀
def dist (x y e : ℝ) := x*e^2+y*(1-2*e)

lemma dist_nonneg (h : y ∈ Set.Icc 0 x) (e : ℝ) : 0 ≤ dist x y e := by
  unfold dist
  linarith only [mul_nonneg h.1 (sq_nonneg (1-e)),mul_nonneg (sub_nonneg.mpr h.2) (sq_nonneg e)]

lemma dist_le (h : y ∈ Set.Icc 0 x) (he : e ∈ Set.Icc (0:ℝ) 1) : dist x y e ≤ x := by
  have ha := pow_le_one₀ he.1 he.2 (n:=2)
  have hb := pow_le_one₀ (sub_nonneg.mpr he.2) (sub_le_self 1 he.1) (n:=2)
  unfold dist
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h.2),mul_le_mul_of_nonneg_left hb h.1]

lemma dist_balance (h : y ∈ Set.Icc 0 x) (hk : t^2 ≤ n*x)
    (he : (1.1+125/351*x)*(p-e) = t+125/351*(y-x*e)) :
    0 ≤ 10/11*x*n+125/351*dist x y e-(1.1+125/351*x)*(p-e)^2 := by
  have g := congrArg (fun v : ℝ => (p-e)*v) he
  have r := dist_nonneg h p
  unfold dist at r ⊢
  linarith only [g,r,hk,sq_nonneg (t-1.1*(p-e))]

lemma offset_balance (E : Rules D o) :
    0 ≤ 10/11*D.x*(o.K-o.V^2)+125/351*dist D.x o.X (shift₀ o)-
      (1.1+125/351*D.x)*(Lotus.Violet.Z D o 1.1-shift₀ o)^2 := by
  apply dist_balance E.range (planes E).lesser
  unfold Leaf.T shift₀
  linarith only [picked E]

lemma shift₀_mem (E : Rules D o) : shift₀ o ∈ Set.Icc (0:ℝ) 1 := by
  have h := E.crown.profile
  have hv := (sq_nonneg _).trans h.moment
  unfold shift₀
  constructor <;> linarith only [E.sq.1,E.sq.2,hv,h.second]

lemma offset_limit (E : Rules D o) :
    0 ≤ (10/44+125/351)*D.x-1.1*(Lotus.Violet.Z D o 1.1-shift₀ o)^2 := by
  have hx := E.range.1.trans E.range.2
  have hk : o.K-o.V^2 ≤ 1/4 := by linarith only [E.seq.mid,E.seq.tail,sq_nonneg (o.V-1/2)]
  linarith only [offset_balance E,dist_le E.range (shift₀_mem E),
    mul_le_mul_of_nonneg_left hk hx,mul_nonneg hx (sq_nonneg (Lotus.Violet.Z D o 1.1-shift₀ o))]

lemma drift_limits (E : Rules D o) :
    0 ≤ D.x+(o.X-D.x*Lotus.Violet.Z D o 1.1) ∧
    0 ≤ D.x-(o.X-D.x*Lotus.Violet.Z D o 1.1) ∧
    0 ≤ D.x^2-(o.X-D.x*Lotus.Violet.Z D o 1.1)^2 := by
  have hx := E.range.1.trans E.range.2
  have h := pick_range E
  have hu := mul_le_mul_of_nonneg_left h.2 hx
  have hv := mul_nonneg hx h.1
  have a : 0 ≤ D.x+(o.X-D.x*Lotus.Violet.Z D o 1.1) := by linarith only [hu,E.range.1]
  have b : 0 ≤ D.x-(o.X-D.x*Lotus.Violet.Z D o 1.1) := by linarith only [hv,E.range.2]
  exact ⟨a,b,by linarith only [mul_nonneg a b]⟩

end
section
/- YfWitness -/
open Form (plus minus prod sq_read decimal finer frac_read)
variable {a : Point} {o : Leaf} {q₀ v : ℝ} {i : ℕ} {D : Bed}

lemma rd_step (h : Reads a o q₀ i) (d : Base.AtRow a D v) (k : ℕ) :
    (step i).read a k = Lotus.Violet.Z D o 1.1-shift₀ o := by
  simp only [step,minus,rd_j h d,adjust,prod,frac_read,wo,Form.id_read,h.wo,shift₀]
  norm_num [d11]
  ring

lemma rd_radius (h : Reads a o q₀ i) (d : Base.AtRow a D v) (E : Rules D o) (k : ℕ) :
    (radius i).read a k = dist D.x o.X (shift₀ o) := by
  simp only [radius,plus,prod,Base.x,sq_read,ref,adjust,frac_read,minus,Form.r1,Form.r2,
    rd_X h d E,V,wo,Form.id_read,h.V,h.wo,d.x,dist,shift₀]
  norm_num [d11]

lemma pad_read (a : Point) (k : ℕ) : pad.read a k = 125/351 := by
  norm_num [pad,frac_read,d2808]

lemma scatter_nn (E : Rules D o) : 0 ≤ o.K-o.V^2 := by
  have h := E.gram 0 1 0 0
  linarith only [h]

lemma normal_cut (E : Rules D o) : 0 ≤ o.X-2*o.m*o.T+o.m^2*o.V := by
  have h := positive2 ((sq_nonneg _).trans E.crown.profile.moment) E.range.1 E.x₃ (-o.m) 1
  linarith only [h]

set_option maxHeartbeats 700000 in
lemma pressure_ok (h : Reads a o q₀ i) (d : Base.AtRow a D v) (E : Rules D o) :
    All a (pressure i) := by
  have u := drift_limits E
  have v := padded_pair E
  have hx := E.range
  have he := shift₀_mem E
  simp only [All,pressure,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,prod,minus,plus,sq_read,rd_pick h d,rd_X h d E,rd_T h,rd_drift h d E,
    rd_step h d,rd_radius h d E,scatter,pad_read,decimal,frac_read,finer,Form.r1,Form.r2,Form.r4,
    V,m,K,wo,w,Base.x,Form.id_read,h.V,h.m,h.K,h.wo,h.w,d.x]
  refine ⟨u.1,u.2.1,?_,?_,?_,u.2.2,?_,?_,?_,?_,scatter_nn E,?_,normal_cut E,
    dist_nonneg hx _,sub_nonneg.mpr (dist_le hx he)⟩
  · norm_num [d44]
    linarith only [offset_limit E]
  · norm_num [d11]
    linarith only [offset_balance E]
  · exact add_nonneg (mul_nonneg hx.1 (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg _))
  · linarith only [v.1]
  · linarith only [v.2]
  · linarith only [E.seq.tail,E.seq.mid]
  · linarith only [E.seq.tail,E.seq.mid,sq_nonneg (o.V-1/2)]
  linarith only [(planes E).lesser]

end
section
/- YfPrice -/
open Form (minus plus prod sq_read cb_read vec_read decimal)
variable {a : Point} {o : Leaf} {r : ℝ} {i : ℕ} {p : Plot}
variable {D : Bed} {v : ℝ} {z : Zone}

lemma cubic_square {k x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (h : w ≤ k*x*Real.sqrt x) :
    w^2 ≤ k^2*x^3 := by
  apply (pow_le_pow_left₀ hw h 2).trans
  rw [mul_pow,Real.sq_sqrt hx]
  exact le_of_eq (by ring)

lemma cubic_gram {k x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (h : w ≤ k*x*Real.sqrt x) :
    Positive2 x w (k^2*x^2) :=
  positive2 hx (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    ((cubic_square hx hw h).trans_eq (by ring))

lemma irisC_ok (h : Reads a o r i) (E : Crown D o) :
    Grams a (irisC i) := by
  have hs : 0 ≤ o.S := E.profile.range.2.1.1
  have hj := E.profile.nonneg
  have hg : 0 ≤ o.G := add_nonneg hs (mul_nonneg (by norm_num) hj)
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp E.third
  have h₃ := E.filtered
  simp only [Grams,irisC,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    bil_read,prod,sq_read,decimal,rd_G h,J,S,C,Form.id_read,h.J,h.S,h.C]
  norm_num at h₁ h₂ h₃ ⊢
  have t := cubic_gram hs E.abs h₁
  have u := cubic_gram hg E.abs h₃
  have v := cubic_gram hj E.abs h₂
  norm_num at t u v
  exact ⟨fun j => t _ _,fun j => u _ _,fun j => v _ _⟩

end
section
/- YfRest -/
open Form (minus plus prod sq_read cb_read vec_read decimal)
variable {a : Point} {o : Leaf} {r : ℝ} {i : ℕ} {p : Plot}
variable {D : Bed} {v : ℝ} {z : Zone}

lemma resid_gram {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : z^2 ≤ x*y^3) :
    Positive2 x z (y^3) ∧ Positive2 (x*y) z (y^2) :=
  ⟨positive2 hx (pow_nonneg hy _) h,positive2 (mul_nonneg hx hy) (sq_nonneg _)
    (h.trans_eq (by ring))⟩
lemma quad_gram {x y z : ℝ} (hz : 0 ≤ z) (h : z ≤ x*y) : Positive2 (x^2) z (y^2) :=
  positive2 (sq_nonneg _) (sq_nonneg _) ((pow_le_pow_left₀ hz h 2).trans_eq (mul_pow ..))

lemma resid_ok (h : Reads a o r i) (d : Base.AtRow a D v) (hD : D.Legal)
    (E : IrisDual.Layer D o r) : Grams a (residual i) := by
  have ho := E.base.crown
  have hs : 0 ≤ o.S := ho.profile.range.2.1.1
  have hg : 0 ≤ o.G := add_nonneg hs (mul_nonneg (by norm_num) ho.profile.nonneg)
  have H₁ := resid_gram hD.c hs ho.cubes.1
  have H₂ := resid_gram hD.q hg ho.cubes.2
  have H₃ := quad_gram E.sq.1 (le_min_iff.mp E.sq.2).1
  have H₄ := quad_gram E.sq.1 (le_min_iff.mp E.sq.2).2
  simp only [Grams,residual,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    bil_read,prod,sq_read,cb_read,rd_G h,Base.b,Base.e,Base.c,Base.f,
    S,L,q,Form.id_read,h.S,h.L,h.q,d.b,d.e,d.c,d.f]
  exact ⟨fun j => H₁.1 _ _,fun j => H₂.1 _ _,fun j => H₁.2 _ _,fun j => H₂.2 _ _,
    fun j => H₃ _ _,fun j => H₄ _ _⟩

lemma flat_bound {x y s z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : y ≤ s) (h : z^2 ≤ x*y^3) :
    z^2 ≤ s^2*y*x := by
  have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hs 2) (mul_nonneg hy hx)
  linarith only [h,ht]

lemma curves_ok (h : Reads a o r i) (d : Base.AtRow a D v) (hD : D.Legal)
    (F : p.Fits o) (E : Crown D o) : All a (curves i p) := by
  have hs : 0 ≤ o.S := E.profile.range.2.1.1
  have hj := E.profile.nonneg
  have hg : 0 ≤ o.G := add_nonneg hs (mul_nonneg (by norm_num) hj)
  obtain ⟨u,t⟩ := E.cubes
  have e := cubic_square hs E.abs (le_min_iff.mp E.third).1
  have f := cubic_square hg E.abs E.filtered
  have g := cubic_square hj E.abs (le_min_iff.mp E.third).2
  simp only [All,curves,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    prod,minus,sq_read,cb_read,Form.scale_read,rd_G h,Base.c,Base.f,
    S,J,L,C,Form.id_read,h.S,h.J,h.L,h.C,d.c,d.f]
  refine ⟨sub_nonneg.mpr u,sub_nonneg.mpr t,?_,?_,?_,
    sub_nonneg.mpr (flat_bound hD.c hs F.sm u),sub_nonneg.mpr (flat_bound hD.q hg F.gm t)⟩
  · unfold scaled
    linarith only [e]
  · unfold scaled
    linarith only [f]
  unfold scaled
  linarith only [g]

end
end
end Linnik2.VioletLedger.Stem

namespace Linnik2.VioletLedger
noncomputable section
open Lotus.Violet
open Form (minus plus prod sq_read cb_read decimal)

/- YfBend -/
lemma spike_max {p : Plot} {o : Leaf} (F : p.Fits o) {k : ℕ} (e : Point) :
    max (2*scaled k*o.m) (2-2*scaled k*o.m) ≤ (spike p k).read e 0 := by
  have h₁ : 2*k*p.hi ≤ Nat.max (2*k*p.hi) (2000000000000-2*k*p.lo) := le_max_left _ _
  have h₂ : 2000000000000 ≤ Nat.max (2*k*p.hi) (2000000000000-2*k*p.lo) + 2*k*p.lo :=
    Nat.sub_le_iff_le_add.mp (le_max_right _ _)
  let b := Nat.max (2*k*p.hi) (2000000000000-2*k*p.lo)
  have ht : 2*(k:ℝ)*p.hi ≤ b := by exact_mod_cast h₁
  have hu : (2000000000000:ℝ) ≤ b+2*(k:ℝ)*p.lo := by exact_mod_cast h₂
  have hi := mul_le_mul_of_nonneg_left F.hi (scaled_nn k)
  have lo := mul_le_mul_of_nonneg_left F.lo (scaled_nn k)
  rw [spike,Form.frac_read]
  change max _ _ ≤ (b:ℝ)/↑(1000000000000:ℕ)
  unfold scaled at hi lo ⊢
  exact max_le (by linarith only [hi,ht]) (by linarith only [lo,hu])

lemma bend_bound {o : Leaf} {D : Bed} {s t u : ℝ} (hD : D.Legal)
    (hj : 0 ≤ o.J) (hm : max t (2-t) ≤ u) (he : s = o.span t) :
    o.bend D t ≤ min (0.7346*s) (0.184*(u^2*o.J)) +
      min (D.B*s) (min (4*D.P*s) (D.P*(s+0.75*(u^2*o.J)))) := by
  subst s
  have hp : 0 ≤ max t (2-t) := by linarith only [le_max_left t (2-t),le_max_right t (2-t)]
  have h₁ : o.motion t ≤ 4*o.span t := min_le_left _ _
  have h₂ : o.motion t ≤ u^2*o.J := (min_le_right _ _).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hm 2) hj)
  refine add_le_add (min_le_min le_rfl (mul_le_mul_of_nonneg_left h₂ (by norm_num)))
    (le_min (min_le_left _ _) ((min_le_right _ _).trans ?_))
  refine le_min ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left h₁ hD.p]
  linarith only [mul_le_mul_of_nonneg_left h₂ hD.p]

lemma six_form {A Z w f g b e u : ℝ} (hw : 0 ≤ w)
    (ha : Z ≤ A+w*(min f g+min b (min e u))) :
    0 ≤ A+w*(f+b)-Z ∧ 0 ≤ A+w*(f+e)-Z ∧ 0 ≤ A+w*(f+u)-Z ∧
    0 ≤ A+w*(g+b)-Z ∧ 0 ≤ A+w*(g+e)-Z ∧ 0 ≤ A+w*(g+u)-Z := by
  have t {x y : ℝ} (hx : min f g ≤ x) (hy : min b (min e u) ≤ y) :
      0 ≤ A+w*(x+y)-Z := sub_nonneg.mpr
    (ha.trans (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add hx hy) hw) A))
  have hb := min_le_left b (min e u)
  have he := (min_le_right b (min e u)).trans (min_le_left _ _)
  have hu := (min_le_right b (min e u)).trans (min_le_right _ _)
  exact ⟨t (min_le_left _ _) hb,t (min_le_left _ _) he,t (min_le_left _ _) hu,
    t (min_le_right _ _) hb,t (min_le_right _ _) he,t (min_le_right _ _) hu⟩

lemma six_ok {a : Point} {D : Bed} {v : ℝ} {o : Leaf} {A c w S T : Form} {t u : ℝ}
    (d : Base.AtRow a D v) (hD : D.Legal) (hc : c.read a 0 ≤ o.Y)
    (hw : 0 ≤ w.read a 0) (hy : o.Y ≤ A.read a 0+w.read a 0*o.bend D t)
    (hj : 0 ≤ o.J) (hm : max t (2-t) ≤ u)
    (hs : S.read a 0 = o.span t) (ht : T.read a 0 = u^2*o.J) :
    All a (six A c w S T) := by
  have hb := bend_bound hD hj hm hs
  have h := six_form hw (hc.trans (hy.trans (add_le_add_right (mul_le_mul_of_nonneg_left hb hw) _)))
  simp only [All,six,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    prod,minus,plus,Form.r4,decimal,Base.b,Base.e,Form.id_read,d.b,d.e,ht]
  norm_num at h ⊢
  exact h

end
end Linnik2.VioletLedger

namespace Linnik2.VioletLedger.Stem
noncomputable section
open Lotus.Violet
open Form (minus plus prod sq_read cb_read decimal scale_read)
variable {a : Point} {o : Leaf} {r : ℝ} {i : ℕ} {p : Plot}

section
/- YfBill -/
variable {D : Bed} {v : ℝ} {z : Zone} {t : Task} {f : Bool}

def price (D : Bed) (o : Leaf) (v : ℝ) (t : Task) (f : Bool) :=
  match t with
  | .single => Lupin.rate D
  | .high => Lotus.Violet.Z D o 1.1*Lupin.rate D
  | .low => 0
  | .pair => if f then Lupin.rate D-(1-Lotus.Violet.Z D o 1.1)*v else Lotus.Violet.Z D o 1.1*v

lemma rd_bid (h : Reads a o r i) (d : Base.AtRow a D v) (hD : D.Legal) (hz : Zone.Right D z)
    (t : Task) (f : Bool) : (bid i z t f).read a 0 = price D o v t f := by
  cases t <;> cases f <;>
    simp only [bid,price,↓reduceIte,Bool.false_eq_true,prod,minus,Base.rd_rate d hD hz,
      rd_pick h d,Base.r,Form.id_read,d.r,Form.r1,Form.r0]

lemma fare_ok (h : Reads a o r i) (d : Base.AtRow a D v) (hD : D.Legal) (hz : Zone.Right D z)
    (w : price D o v t f ≤ Lupin.duty D o) : (fare i z t f).read a 0 ≤ o.Y := by
  simp only [fare,prod,minus,plus,Base.rd_slope d hD hz,Base.rd_rebate d,
    rd_Z h d hz,rd_bid h d hD hz,decimal]
  unfold Lupin.duty at w
  linarith only [w]

lemma rd_bin (h : Reads a o r i) : (bin i).read a 0 = max o.B (-0.051*o.S)+r := by
  simp only [bin,plus,B,q,Form.id_read,h.B,h.q]

lemma rd_cube (h : Reads a o r i) : (cube i).read a 0 = o.total := by
  simp only [cube,plus,C,L,Form.id_read,h.C,h.L,Leaf.total]

lemma rd_cut (h : Reads a o r i) (x : Form) :
    (cut i x).read a 0 = o.span (x.read a 0) := by
  simp only [cut,prod,plus,minus,sq_read,Form.r2,K,V,m,H,Form.id_read,h.K,h.V,h.m,h.H,Leaf.span]

lemma rd_static (h : Reads a o r i) (d : Base.AtRow a D v) (x : Form) (W : ℝ) :
    (static i x).read a 0 + (Form.inv d6s).read a 0*W =
    Larch.fourPay D.D o.m o.V o.y o.w (max o.B (-0.051*o.S)+r) o.total W (x.read a 0) := by
  simp only [static,plus,prod,minus,sq_read,cb_read,Form.r2,Form.inv,Form.frac_read,d2,d6s,
    rd_bin h,rd_cube h,Base.rd_D d,S,m,y,w,Form.id_read,h.S,h.m,h.y,h.w,Larch.fourPay,Leaf.S]
  norm_num
  ring

lemma fourth_ok {c : Form} (h : Reads a o r i) (d : Base.AtRow a D v) (hD : D.Legal)
    (hc : c.read a 0 ≤ o.Y) (F : p.Fits o) (hj : 0 ≤ o.J) (n k : ℕ) (nk : n+k = 1000000)
    (w : o.Y ≤ IrisDual.four D o r (scaled n)) :
    All a (fourth i p c n k) := by
  have hx : (m i*dec n).read a 0 = o.m*scaled n := by
    simp only [prod,scale_read,m,Form.id_read,h.m]
  have ht : (2*(m i-m i*dec n)).read a 0 = 2*(o.m-o.m*scaled n) := by
    rw [prod,Form.r2,minus,hx,m,Form.id_read,h.m]
  have hh : scaled n+scaled k = 1 := by
    have g : (n:ℝ)+k = 1000000 := by exact_mod_cast nk
    unfold scaled
    linarith only [g]
  have hq : 2*(o.m-o.m*scaled n) = 2*scaled k*o.m := by
    linarith only [congrArg (fun s => s*o.m) hh]
  apply six_ok (u:=(spike p k).read a 0) (t:=2*(o.m-o.m*scaled n)) d hD hc _ _ hj
  · rw [hq]
    exact spike_max F a
  · rw [rd_cut h,ht]
  · simp only [prod,sq_read,J,Form.id_read,h.J]
  · norm_num [Form.inv,Form.frac_read,d6s]
  rw [rd_static h d,hx]
  exact w

end
section
/- YfStencil -/
variable {D : Bed} {v : ℝ} {z : Zone} {t : Task} {f : Bool} {c : Form}

lemma rd_third (h : Reads a o r i) (d : Base.AtRow a D v) :
    (third i).read a 0 =
    Larch.threePay D.D o.m o.y (max o.B (-0.051*o.S)+r) o.total := by
  simp only [third,plus,prod,sq_read,cb_read,decimal,rd_bin h,rd_cube h,Base.rd_D d,
    m,y,Form.id_read,h.m,h.y,Larch.threePay]
  norm_num;ring

lemma rd_more (h : Reads a o r i) (d : Base.AtRow a D v) :
    (more i).read a 0 =
    Larch.extraPay D.D o.m o.y (max o.B (-0.051*o.S)+r) o.total := by
  simp only [more,plus,minus,prod,sq_read,cb_read,Form.r1,Form.r3,decimal,
    rd_bin h,rd_cube h,Base.rd_D d,m,y,Form.id_read,h.m,h.y,Larch.extraPay]
  norm_num;ring

lemma rd_rise (h : Reads a o r i) (d : Base.AtRow a D v) (W : ℝ) :
    (rise i).read a 0+(Form.inv d12).read a 0*W =
    Larch.plusPay D.D o.m o.V o.y o.w (max o.B (-0.051*o.S)+r) o.total W := by
  simp only [rise,plus,minus,prod,sq_read,cb_read,Form.r1,Form.r3,decimal,Form.inv,
    Form.frac_read,d12,d6s,rd_bin h,rd_cube h,Base.rd_D d,m,V,y,w,Form.id_read,
    h.m,h.V,h.y,h.w,Larch.plusPay]
  norm_num;ring

lemma extra_ok (h : Reads a o r i) (d : Base.AtRow a D v) (hc : c.read a 0 ≤ o.Y)
    (F : p.Fits o) (w : IrisDual.Limit D o r) : 0 ≤ (extra i p c).read a 0 := by
  unfold extra
  split
  next g =>
    have hm : (1000000:ℝ) ≤ 3*p.lo := by exact_mod_cast g
    have hl := F.lo
    unfold scaled at hl
    have ht : 1/3 ≤ o.m := by linarith only [hl,hm]
    rw [minus,rd_more h d]
    exact sub_nonneg.mpr (hc.trans (w.edge ht))
  exact (Form.r0 ..).ge

lemma last_ok (h : Reads a o r i) (d : Base.AtRow a D v) (hD : D.Legal)
    (hc : c.read a 0 ≤ o.Y) (F : p.Fits o) (E : IrisDual.Layer D o r) : All a (last i p c) := by
  unfold last
  split
  next g =>
    have hm : (375000:ℝ) ≤ p.lo := by exact_mod_cast g
    have hl := F.lo
    unfold scaled at hl
    have ht : 3/8 ≤ o.m := by linarith only [hl,hm]
    apply six_ok (t:=-1/2) (u:=2.5) d hD hc _ _ E.base.crown.profile.nonneg
    · norm_num
    · rw [rd_cut h,Form.opp,decimal];norm_num
    · simp only [prod,sq_read,decimal,J,Form.id_read,h.J];norm_num
    · norm_num [Form.inv,Form.frac_read,d12]
    rw [rd_rise h d]
    exact E.high.plus ht
  simp [All,Form.r0]

lemma menu_ok (h : Reads a o r i) (d : Base.AtRow a D v) (hD : D.Legal)
    (hz : Zone.Right D z) (F : p.Fits o) (E : IrisDual.Layer D o r)
    (w : price D o v t f ≤ Lupin.duty D o) : All a (menu i p z t f) := by
  have hc := fare_ok h d hD hz w
  have hj := E.base.crown.profile.nonneg
  have u := fourth_ok h d hD hc F hj
  unfold menu
  refine ((((((u 0 1000000 (by decide) ?_).append
    (u 160000 840000 (by decide) ?_)).append (u 330000 670000 (by decide) ?_)).append
    (u 500000 500000 (by decide) ?_)).append ?_).append (last_ok h d hD hc F E)).append ?_
  · norm_num [scaled];exact E.high.a
  · have h₁ := E.high.b
    norm_num [scaled] at h₁ ⊢
    exact h₁
  · have h₁ := E.high.c
    norm_num [scaled] at h₁ ⊢
    exact h₁
  · have h₁ := E.high.d
    norm_num [scaled] at h₁ ⊢
    exact h₁
  · simp only [All,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
      minus,rd_third h d]
    exact ⟨sub_nonneg.mpr (hc.trans E.high.three),extra_ok h d hc F E.high⟩
  simp only [All,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    minus,Base.rd_D d]
  exact sub_nonneg.mpr (hc.trans E.high.cap)

end
end
end Linnik2.VioletLedger.Stem

namespace Linnik2.VioletLedger
noncomputable section

section
/- YfReal -/
namespace Band
def mid : Band → ℝ
  | .centered _ => 0
  | .interval l u => ((l:ℝ)+u)/2000000

def radius : Band → ℝ
  | .centered n => scaled n
  | .interval l u => (↑(u-l : ℕ) : ℝ)/2000000

def origin (z : Zone) (p q : Plot) (i : ℕ) := (block z p q i).mid
def width (z : Zone) (p q : Plot) (i : ℕ) :=
  if i=47 then (1:ℝ)/10000000000 else (block z p q i).radius

def clamp (y : ℝ) := max (-1) (min 1 y)
def xval (z : Zone) (p q : Plot) (e : Point) : Point :=
  fun i => if i < 64 then clamp ((e i-origin z p q i)/width z p q i) else 0

def seen (z : Zone) (p q : Plot) (e : Point) : Point :=
  fun i => (chart z p q i).read (xval z p q e) 0

variable {z : Zone} {p q : Plot} {e : Point} {i n l u : ℕ}

lemma open_box (z : Zone) (p q : Plot) (e : Point) : Free (xval z p q e) := by
  intro i
  unfold xval
  split
  · exact abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  simp

lemma mapped (z : Zone) (p q : Plot) (e : Point) : Models (xval z p q e) (seen z p q e) (axis z p q) := by
  intro i
  apply Form.holds
  intro j
  unfold atoms
  split
  next h => exact Holds.atom h
  next h =>
    rw [show xval z p q e j = 0 from ite_eq_right h]
    exact Holds.zero

lemma clamp_law {v r x : ℝ} (h : |v-x| ≤ r) : x+r*clamp ((v-x)/r) = v := by
  have hv := abs_le.mp h
  rcases ((abs_nonneg _).trans h).eq_or_lt with hr | hr
  · rw [←hr,zero_mul,add_zero]
    linarith only [hv.1,hv.2,hr]
  have h₁ : -1 ≤ (v-x)/r := (le_div_iff₀ hr).mpr (by linarith only [hv.1])
  have h₂ : (v-x)/r ≤ 1 := (div_le_iff₀ hr).mpr (by linarith only [hv.2])
  rw [clamp,min_eq_right h₂,max_eq_right h₁,mul_div_cancel₀ _ hr.ne',add_sub_cancel]

lemma unscaled (z : Zone) (p q : Plot) (e : Point) (i : ℕ) :
    (raw z p q i).read (xval z p q e) 0 =
    origin z p q i + width z p q i*xval z p q e i := by
  unfold raw origin width
  split
  next h =>
    subst i
    have he : (block z p q 47).mid = 0 := rfl
    rw [he,Form.prod,Form.finer,Form.id_read]
    norm_num
  next h =>
    cases block z p q i with
    | centered n => rw [form,Form.prod,Form.id_read,Form.scale_read,mid,radius,zero_add]
    | interval n m =>
      rw [form,Form.plus,Form.prod,Form.id_read,Form.frac_read,Form.frac_read,mid,radius]
      norm_num [dMid]

lemma restore (hi : i < 64) (h : |e i-origin z p q i| ≤ width z p q i) :
    (raw z p q i).read (xval z p q e) 0 = e i := by
  rw [unscaled,show xval z p q e i = _ from ite_eq_left hi]
  exact clamp_law h

lemma raw_centered (hi : i < 64) (hn : i ≠ 47) (hb : block z p q i = .centered n)
    (h : |e i| ≤ scaled n) : (raw z p q i).read (xval z p q e) 0 = e i := by
  apply restore hi
  rw [origin,width,ite_eq_right hn,hb,mid,radius,sub_zero]
  exact h

lemma raw_interval (hi : i < 64) (hn : i ≠ 47) (hb : block z p q i = .interval l u)
    (hl : scaled l ≤ e i) (hu : e i ≤ scaled u) :
    (raw z p q i).read (xval z p q e) 0 = e i := by
  apply restore hi
  rw [origin,width,ite_eq_right hn,hb,mid,radius]
  unfold scaled at hl hu
  have h : l ≤ u := Nat.cast_le (α:=ℝ) |>.mp (by linarith only [hl,hu])
  rw [Nat.cast_sub h,abs_le]
  constructor <;> linarith only [hl,hu]

lemma primary (hi : i < 64) (h₁ : i ≠ 1) (h₂ : i ≠ 12) (h₃ : i ≠ 26)
    (hn : i ≠ 47) (hb : block z p q i = .centered n)
    (h : |e i| ≤ scaled n) : seen z p q e i = e i := by
  simp only [seen,chart,ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₃]
  exact raw_centered hi hn hb h

end Band

end
section
/- YfRack -/
open Lotus.Violet

namespace Band
variable {z : Zone} {p q : Plot} {e : Point} {D : Bed} {v : ℝ}

def rad (z : Zone) (i : ℕ) := ((base z).getD i (.centered 0)).radius

structure Rack (D : Bed) (z : Zone) (v : ℝ) : Prop where
  d : |D.delta| ≤ rad z 0
  x : D.x ≤ rad z 2
  l : |D.l| ≤ rad z 3
  b : D.B ≤ rad z 4
  P : D.P ≤ rad z 5
  c : D.C ≤ rad z 6
  f : D.Q ≤ rad z 7
  u : D.U ≤ rad z 8
  r : v ≤ rad z 9

lemma rate_bound (hD : D.Legal) (hz : Zone.Right D z) :
    Lupin.rate D ≤ rad z 9 := by
  have he := Base.box_ok (fun _ => 0) hD hz
  have hl := (he.bounds hD).2.2.2.1
  have hd := he.right
  have hq := (he.bounds hD).2.2.2.2
  have hx := he.ex
  cases z with
  | center =>
    rw [Lupin.rate,max_eq_left (Lupin.core_range hD hz).2.2.2.2]
    unfold Lupin.high
    change D.l ≤ (dec 748332).read (fun _ => 0) 0 at hl
    change D.delta ≤ (dec 550000).read (fun _ => 0) 0 at hd
    change D.delta^2 ≤ ((dec 550000).read (fun _ => 0) 0)^2 at hq
    change D.x ≤ (dec 560000).read (fun _ => 0) 0 at hx
    change _ ≤ scaled 250000
    simp only [Form.decimal] at hl hd hq hx
    unfold scaled
    linarith only [hl,hd,hq,hx,hD.inner.charge]
  | first | second =>
    change D.l ≤ (dec 5291503).read (fun _ => 0) 0 at hl
    change D.delta ≤ (dec 5622000).read (fun _ => 0) 0 at hd
    change D.delta^2 ≤ ((dec 5622000).read (fun _ => 0) 0)^2 at hq
    change _ ≤ scaled 12000000
    simp only [Form.decimal] at hl hd hq
    unfold scaled Lupin.rate Lupin.high Lupin.low
    apply max_le <;> linarith only [hl,hd,hq,hD.inner.first,hD.inner.charge,hD.inner.high]

lemma row_box (hD : D.Legal) (hz : Zone.Right D z) (hv : v ≤ Lupin.rate D) :
    Rack D z v := by
  have E := Base.box_ok (fun _ => 0) hD hz
  obtain ⟨hb,hp,hl,hr,_⟩ := E.bounds hD
  have hd := abs_le.mpr ⟨E.norm.trans E.left,E.right⟩
  have hw := abs_le.mpr ⟨hl,hr⟩
  have hc := Stem.cube_max hD hz
  have hf : D.Q ≤ (512/12)*scaled z.cap := by
    linarith only [hD.sum,sq_nonneg D.B,sq_nonneg D.P,hD.c,Stem.bed_max hD hz]
  have hu := E.eu
  have hx := E.ex
  refine ⟨hd.trans ?_,hx.trans ?_,hw.trans ?_,hb.trans ?_,hp.trans ?_,hc.trans ?_,hf.trans ?_,
    hu.trans ?_,hv.trans (rate_bound hD hz)⟩
  all_goals cases z <;> norm_num [Base.dh,Base.xm,Base.lm,Base.bm,Base.em,Base.um,Base.wider,
    Form.decimal,Form.r28,rad,base,List.getD,radius,scaled,Zone.cap]

lemma raw_row {i : ℕ} (hi : i < 10) (hz : ((base z).getD i (.centered 0)).mid = 0)
    (h : |e i| ≤ rad z i) :
    (raw z p q i).read (xval z p q e) 0 = e i := by
  apply restore (by omega)
  rw [origin,width,ite_eq_right (by omega : i ≠ 47),block,ite_eq_left hi,hz,sub_zero]
  exact h

lemma row_seen (p q : Plot) (hD : D.Legal) (hz : Zone.Right D z) (h : Base.AtRow e D v)
    (hv : 0 ≤ v) (hr : v ≤ Lupin.rate D) : Base.AtRow (seen z p q e) D v := by
  have E := row_box hD hz hr
  have hd : (raw z p q 0).read (xval z p q e) 0 = D.delta :=
    (raw_row (z:=z) (e:=e) (i:=0) (by decide) (by cases z <;> rfl) (by rw [h.d];exact E.d)).trans h.d
  refine ⟨hd,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change (raw z p q 0).sq.read (xval z p q e) 0 = _
    rw [Form.sq_read,hd]
  · exact (raw_row (z:=z) (p:=p) (q:=q) (i:=2) (by decide) (by cases z <;> rfl)
      (e:=e) (by rw [h.x,abs_of_nonneg ((sq_nonneg _).trans hD.inner.corr)];exact E.x)).trans h.x
  · exact (raw_row (z:=z) (p:=p) (q:=q) (i:=3) (by decide) (by cases z <;> rfl)
      (e:=e) (by rw [h.l];exact E.l)).trans h.l
  · exact (raw_row (z:=z) (p:=p) (q:=q) (i:=4) (by decide) (by cases z <;> rfl)
      (e:=e) (by rw [h.b,abs_of_nonneg (hD.b)];exact E.b)).trans h.b
  · exact (raw_row (z:=z) (p:=p) (q:=q) (i:=5) (by decide) (by cases z <;> rfl)
      (e:=e) (by rw [h.e,abs_of_nonneg (hD.p)];exact E.P)).trans h.e
  · exact (raw_row (z:=z) (p:=p) (q:=q) (i:=6) (by decide) (by cases z <;> rfl)
      (e:=e) (by rw [h.c,abs_of_nonneg (hD.c)];exact E.c)).trans h.c
  · exact (raw_row (z:=z) (p:=p) (q:=q) (i:=7) (by decide) (by cases z <;> rfl)
      (e:=e) (by rw [h.f,abs_of_nonneg (hD.q)];exact E.f)).trans h.f
  · exact (raw_row (z:=z) (p:=p) (q:=q) (i:=8) (by decide) (by cases z <;> rfl)
      (e:=e) (by rw [h.u,abs_of_nonneg (hD.inner.charge)];exact E.u)).trans h.u
  · exact (raw_row (z:=z) (p:=p) (q:=q) (i:=9) (by decide) (by cases z <;> rfl)
      (e:=e) (by rw [h.r,abs_of_nonneg (hv)];exact E.r)).trans h.r

end Band

end
section
/- YfPot -/
namespace Band
open Lotus.Violet
variable {z : Zone} {p q : Plot} {e : Point} {D : Bed} {v : ℝ} {o : Leaf} {r : ℝ}

structure Pot (o : Leaf) (z : Zone) (r : ℝ) : Prop where
  J : |o.J| ≤ scaled 1000000
  H : |o.H| ≤ scaled 530000
  K : |o.K| ≤ scaled 530000
  yo : |o.y₀| ≤ scaled 138000
  wo : |o.w₀| ≤ scaled 138000
  y : |o.y| ≤ scaled (norm z)
  w : |o.w| ≤ scaled (norm z)
  B : |max o.B (-0.051*o.S)| ≤ scaled 184000
  C : |o.C| ≤ scaled 36000
  L : |o.L| ≤ scaled (tail z)
  q : |r| ≤ scaled (top z)

lemma pot_ranges (hD : D.Legal) (hz : Zone.Right D z) :
    D.A ≤ 4*(scaled (norm z))^2 ∧ D.C ≤ 64*(scaled (tail z))^2 ∧ D.B ≤ 4*scaled (top z) := by
  have E := row_box hD hz (le_refl _)
  have h₁ := E.x
  have h₂ := (abs_le.mp E.l).2
  have h₃ := E.c
  have h₄ := E.b
  unfold Bed.A
  cases z <;> norm_num [rad,base,List.getD,radius,scaled,norm,tail,top] at h₁ h₂ h₃ h₄ ⊢ <;>
    exact ⟨by linarith only [h₁,h₂],by linarith only [h₃],by linarith only [h₄]⟩

lemma pot_aux {b T x : ℝ} {n : ℕ} (h : x^2 ≤ T*b) (ht : T ≤ 4*scaled n^2)
    (hb : b ≤ 1/4) (hn : 0 ≤ T) : |x| ≤ scaled n := by
  apply abs_le.mpr
  apply abs_le_of_sq_le_sq' _ (scaled_nn _)
  linarith only [h,ht,mul_le_mul_of_nonneg_left hb hn]

lemma pot (hD : D.Legal) (hz : Zone.Right D z) (E : IrisDual.Layer D o r) : Pot o z r := by
  obtain ⟨ha,hc,hb⟩ := pot_ranges hD hz
  have h := E.base.crown
  have P := h.profile
  have U := E.base.seq
  have M := Stem.planes E.base
  have hs : 0 ≤ o.S := P.range.2.1.1
  have ht : o.S ≤ 1/4 := P.range.2.1.2
  have hK : o.K-o.V^2 ≤ 1/4 := by linarith only [U.tail,U.mid,sq_nonneg (o.V-1/2)]
  have hA : 0 ≤ D.A := by unfold Bed.A;linarith only [hD.inner.corr,sq_nonneg (D.l+0.17240)]
  have hr : 0.17240^2 ≤ 4*(scaled 138000)^2 := by norm_num [scaled]
  refine ⟨?_,?_,?_,pot_aux (le_min_iff.mp h.first).2 hr ht (sq_nonneg _),
    pot_aux M.root hr hK (sq_nonneg _),pot_aux M.field ha ht hA,
    pot_aux (M.second.trans_eq (mul_comm ..)) ha hK hA,?_,?_,?_,?_⟩
  · rw [abs_of_nonneg P.nonneg]
    norm_num [scaled]
    exact P.range.2.2.2.2
  · rw [abs_of_nonneg (U.low.trans U.tail)]
    unfold scaled
    linarith only [U.mid,P.second]
  · rw [abs_of_nonneg U.low]
    unfold scaled
    linarith only [U.tail,U.mid,P.second]
  · rw [abs_le]
    unfold scaled
    exact ⟨by linarith only [ht,le_max_right o.B (-0.051*o.S)],
      by linarith only [ht,(le_min_iff.mp h.second).1,h.floor,show max o.B (-0.051*o.S) = o.B by rw [max_eq_left (by linarith only [h.floor])] ]⟩
  · have H := Stem.cubic_square hs h.abs (le_min_iff.mp h.third).1
    apply abs_le.mpr
    apply abs_le_of_sq_le_sq' _ (scaled_nn _)
    unfold scaled
    linarith only [H,pow_le_pow_left₀ hs ht 3]
  · apply abs_le.mpr
    apply abs_le_of_sq_le_sq' _ (scaled_nn _)
    linarith only [h.cubes.1,hc,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs ht 3) hD.c]
  rw [abs_of_nonneg E.sq.1]
  linarith only [(le_min_iff.mp E.sq.2).1,hb,mul_le_mul_of_nonneg_left ht hD.b]

end Band

end
section
/- YfStem -/
namespace Band
open Lotus.Violet
variable {z : Zone} {p q b : Plot} {e : Point} {D : Bed} {v : ℝ} {o : Leaf} {r : ℝ} {i : ℕ}

def Place (p q b : Plot) (i : ℕ) := (i=10 ∧ b=p) ∨ (i=24 ∧ b=q)

lemma at_start (pos : Place p q b i) (h : Stem.Reads e o r i) (F : b.Fits o) (z : Zone) :
    seen z p q e i = o.m ∧ seen z p q e (i+1) = o.V ∧ seen z p q e (i+2) = o.S := by
  have hi : i=10 ∨ i=24 := pos.imp And.left And.left
  have hm : (raw z p q i).read (xval z p q e) 0 = o.m := by
    rw [←h.m]
    exact raw_interval (l:=b.lo) (u:=b.hi) (by omega) (by omega)
      (by rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl)
      (by rw [h.m]; exact F.lo) (by rw [h.m]; exact F.hi)
  have hv : (raw z p q (i+1)).read (xval z p q e) 0 = o.V := by
    rw [←h.V]
    exact raw_interval (l:=b.vl) (u:=b.vh) (by omega) (by omega)
      (by rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl)
      (by rw [h.V]; exact F.vl) (by rw [h.V]; exact F.vh)
  have c : chart z p q i = raw z p q i := by rcases hi with rfl|rfl <;> rfl
  have d : chart z p q (i+1) = raw z p q (i+1) := by rcases hi with rfl|rfl <;> rfl
  have g : chart z p q (i+2) = raw z p q (i+1)-(raw z p q i).sq := by
    rcases hi with rfl|rfl <;> rfl
  simp only [seen,c,d,g,Form.minus,Form.sq_read,hm,hv,Leaf.S,and_self]

set_option maxHeartbeats 1200000 in
lemma stem_seen (pos : Place p q b i) (h : Stem.Reads e o r i) (F : b.Fits o)
    (hD : D.Legal) (hz : Zone.Right D z) (E : IrisDual.Layer D o r)
    (hx : e 2 = D.x) (hx' : seen z p q e 2 = D.x) :
    Stem.Reads (seen z p q e) o r i := by
  have hi : i=10 ∨ i=24 := pos.imp And.left And.left
  have W := pot hD hz E
  obtain ⟨hm,hv,hs⟩ := at_start pos h F z
  refine ⟨hm,hv,hs,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · refine (primary (n:=1000000) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.J
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.J]
    exact W.J
  · refine (primary (n:=530000) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.H
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.H]
    exact W.H
  · refine (primary (n:=530000) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.K
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.K]
    exact W.K
  · refine (primary (n:=138000) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.yo
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.yo]
    exact W.yo
  · refine (primary (n:=138000) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.wo
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.wo]
    exact W.wo
  · refine (primary (n:=norm z) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.y
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.y]
    exact W.y
  · refine (primary (n:=norm z) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.w
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.w]
    exact W.w
  · refine (primary (n:=184000) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.B
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.B]
    exact W.B
  · refine (primary (n:=36000) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.C
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.C]
    exact W.C
  · refine (primary (n:=tail z) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.L
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.L]
    exact W.L
  · refine (primary (n:=top z) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.q
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.q]
    exact W.q

  · have a : |e (Stem.slot i)| ≤ scaled 1000000 := by
      rw [h.adj_eq,hx]
      change |Z D o 1.1 - o.V| ≤ _
      have H := E.base.crown.profile
      have b := (sq_nonneg _).trans H.moment
      have w := pick_range E.base
      unfold scaled
      rw [abs_le]
      constructor <;> linarith only [b,H.second,w.1,w.2]
    rw [hx',←hx,←h.adj_eq]
    rcases hi with rfl | rfl
    · exact primary (by decide) (by decide) (by decide) (by decide) (by decide) rfl a
    exact primary (by decide) (by decide) (by decide) (by decide) (by decide) rfl a

end Band

end
section
/- YfSolo -/
open Lotus.Violet

def rowValues (D : Bed) (v : ℝ) :=
  [D.delta,D.delta^2,D.x,D.l,D.B,D.P,D.C,D.Q,D.U,v]
def leafValues (o : Leaf) (r : ℝ) :=
  [o.m,o.V,o.S,o.J,o.H,o.K,o.y₀,o.w₀,o.y,o.w,max o.B (-0.051*o.S),o.C,o.L,r]
def point (D : Bed) (v : ℝ) (o o' : Leaf) (r r' : ℝ) (l : List ℝ) : Point :=
  fun i => if i<10 then (rowValues D v).getD i 0 else
    if i<24 then (leafValues o r).getD (i-10) 0 else
    if i<38 then (leafValues o' r').getD (i-24) 0 else
    if i=55 then Stem.adj D.x o else if i=56 then Stem.adj D.x o' else l.getD (i-38) 0

variable {z : Zone} {p q : Plot} {e : Point} {D : Bed} {v : ℝ} {o o' : Leaf} {r r' : ℝ}
variable {l : List ℝ} {t : Task} {i : ℕ} {f : Bool}

lemma at_point : Base.AtRow (point D v o o' r r' l) D v := by constructor <;> rfl
lemma left_point : Stem.Reads (point D v o o' r r' l) o r 10 := by constructor <;> rfl
lemma right_point : Stem.Reads (point D v o o' r r' l) o' r' 24 := by constructor <;> rfl

lemma Base.cut_ok (h : AtRow e D v) (hD : D.Legal) (hz : Zone.Right D z)
    (hv : 0 ≤ v) (hr : v ≤ Lupin.rate D) (t : Task) : All e (cut z t) := by
  refine (((common_ok h hD).append (limits_ok h hD hz)).append (priced_ok h hD hz)).append ?_
  cases t <;> simp [chargeRows,All,r,Form.id_read,h.r,hv,Form.minus,rd_rate h hD hz,hr]

namespace Stem
lemma tests_ok (h : Reads e o r i) (d : Base.AtRow e D v) (hD : D.Legal)
    (hz : Zone.Right D z) (E : IrisDual.Layer D o r) (H : p.Safe z) (F : p.Fits o)
    (w : price D o v t f ≤ Lupin.duty D o) : All e (tests i p z t f) := by
  have c := E.base.crown
  exact (((((((((((fields_ok h F c.profile).append (lines_ok h c.profile)).append (ash_ok h c.extra)).append
    (iris_ok h E.cuts)).append (square_ok h d E)).append (shapes_ok h d E.base hz)).append
    (bounds_ok h hD hz c F H.2.2)).append (planar_ok h d E.base)).append
    (curves_ok h d hD F c)).append (menu_ok h d hD hz F E w)).append (density_ok h d E.base)).append (pressure_ok h d E.base)

lemma matrices_ok (h : Reads e o r i) (d : Base.AtRow e D v) (hD : D.Legal)
    (E : IrisDual.Layer D o r) : Grams e (matrices i) := by
  have c := E.base.crown
  exact ((((core_ok h d E.base).append (irisC_ok h c)).append (resid_ok h d hD E)).append (blends_ok h d hD E.base.gram)).append (grams_ok h d E.base)

end Stem

def Excluded (z : Zone) (t : Task) (c : Cell) :=
  ∀ D : Bed, D.Legal → Zone.Right D z → ∀ (o : Leaf) (r : ℝ), IrisDual.Layer D o r →
    c.Has o → Stem.price D o 0 t true ≤ Lupin.duty D o → False

lemma solo_check {n k : ℕ} (hp : p.Safe z) (hk : (soloBook z t p).check n k = true) :
    Excluded z t p.toCell := by
  intro D hD hz o r E C w
  have F := Plot.fits hp C E.base.crown.profile
  let a := point D 0 o o r r []
  let b := Band.seen z p p a
  have hr := (Lupin.positive hD).le
  have d : Base.AtRow b D 0 := Band.row_seen p p hD hz at_point le_rfl hr
  have h : Stem.Reads b o r 10 := Band.stem_seen (Or.inl ⟨rfl,rfl⟩) left_point F hD hz E rfl d.x
  have g : Register.Sound b (solo z t p) :=
    ⟨(Base.cut_ok d hD hz le_rfl hr t).append (Stem.tests_ok h d hD hz E hp F w),
      Base.rd_energy d hD,(Base.gram_ok d hD).append (Stem.matrices_ok h d hD E)⟩
  exact (g.valid (Band.mapped z p p a)).reject (Band.open_box z p p a) hk

end
end
end Linnik2.VioletLedger
