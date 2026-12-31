import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.First.Interval
-- SPDX-License-Identifier: Apache-2.0

/-! ### AvgMultiples -/

/-! Multiplicity of the two factors of a denominator, counted before the reciprocal pairs. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open WattEnergy

theorem lift_sum {ι κ : Type} [DecidableEq κ] {S : Finset ι} {T : Finset κ} {g : ι → κ}
    (h : ∀ x ∈ S, g x ∈ T) {f : ι → ℝ} {F : κ → ℝ} (hF : ∀ y ∈ T, 0 ≤ F y)
    (he : ∀ x ∈ S, f x ≤ F (g x)) {D : ℝ}
    (hd : ∀ y ∈ T, (((S.filter fun x => g x = y).card):ℝ) ≤ D) :
    ∑ x ∈ S, f x ≤ D * ∑ y ∈ T, F y := by
  rw [←sum_fiberwise_of_maps_to h f,mul_sum]
  refine sum_le_sum fun y hy => ?_
  refine (sum_le_card_nsmul _ f (F y) (fun x hx => ?_)).trans ?_
  swap
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hd y hy) (hF y hy)
  obtain ⟨hx₀,rfl⟩ := mem_filter.mp hx
  exact he x hx₀

variable {k : ℕ} {Z W X T : ℝ}

def pairs (k : ℕ) (W Z : ℝ) := ((block W) ×ˢ (block W)).filter fun p =>
  (↑(k*p.1*p.2:ℕ):ℝ) ∈ Set.Icc Z (2*Z)

theorem pairs_bound (hk : 0 < k) (ht : Allowance X T) (hx : 2*Z ≤ X)
    (W : ℝ) {F : Mark → ℝ} (hf : ∀ p, 0 ≤ F p) :
    (∑ p ∈ pairs k W Z, ∑ x ∈ lot k (k*p.1*p.2), F x) ≤ T * ∑ x ∈ marks k Z, F x := by
  have hh : ∀ p ∈ pairs k W Z, k*p.1*p.2 ∈ block (2*Z) := by
    intro p hp
    obtain ⟨hp,hu⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    exact mem_block.mpr ⟨Nat.mul_pos (Nat.mul_pos hk (mem_block.mp h₁).1)
      (mem_block.mp h₂).1,hu.2⟩
  rw [marks,sum_biUnion]
  · refine lift_sum (g:=fun p : ℕ × ℕ => k*p.1*p.2) hh
      (F:=fun w => ∑ x ∈ lot k w, F x) (fun _ _ => sum_nonneg fun _ _ => hf _)
      (fun _ _ => le_rfl) ?_
    intro w hw
    obtain ⟨hp,hu⟩ := mem_block.mp hw
    refine le_trans ?_ (ht.divisors w hp (hu.trans hx))
    apply Nat.cast_le.mpr
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p h
      have he := (mem_filter.mp h).2
      exact Nat.mem_divisors.mpr ⟨he ▸ (dvd_mul_of_dvd_left (dvd_mul_left p.1 k) p.2),hp.ne'⟩
    intro p h q g he
    have he₁ := (mem_filter.mp h).2
    have he₂ := (mem_filter.mp g).2
    have hq := (mem_block.mp (mem_product.mp (mem_filter.mp (mem_filter.mp g).1).1).1).1
    refine Prod.ext he (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hk hq) ?_)
    rw [←he,he₁,he,he₂]
  intro i _ j _ hn
  exact disjoint_left.mpr fun x a b => hn ((lot_info a).1.symm.trans (lot_info b).1)

namespace Line
variable (l : Line) (x : Twist) (i : Bool) (y : Chart)

def contribution (Q Z : ℝ) (p : ℕ × ℕ) :=
  (major Q p.1:ℂ)*((tile ((↑(l.k*p.1*p.2:ℕ):ℝ)/Z):ℂ) * l.density x i (l.k*p.1*p.2) y)

theorem field_pairs (hz : 0 < Z) (Q W : ℝ) :
    l.field x i Q W Z y = ∑ p ∈ pairs l.k W Z, l.contribution x i y Q Z p := by
  simp only [field,mul_sum]
  rw [pairs, sum_filter_of_ne]
  · rw [sum_product]
    rfl
  intro p _ h
  have ht := left_ne_zero_of_mul (right_ne_zero_of_mul h)
  have hh : (↑(l.k*p.1*p.2:ℕ):ℝ)/Z ∈ Set.Icc (5/4:ℝ) 2 := by_contra fun he =>
    ht (by rw [tile_out he,Complex.ofReal_zero])
  exact ⟨by linarith only [(le_div_iff₀ hz).mp hh.1,hz],(div_le_iff₀ hz).mp hh.2⟩

theorem restrict (hz : 0 < Z) (ht : Allowance X T) (hx : 2*Z ≤ X) (Q W : ℝ) :
    ‖l.field x i Q W Z y‖ ≤ (Z^2)⁻¹ * (T*∑ p ∈ marks l.k Z, ‖l.product x i y p‖) := by
  rw [l.field_pairs x i y hz]
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (pairs_bound l.kp ht hx W (fun p => norm_nonneg (l.product x i y p))) (by positivity)))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨_,he⟩ := mem_filter.mp hp
  have hw : 0 < l.k*p.1*p.2 := Nat.cast_pos.mp (hz.trans_le he.1)
  rw [contribution,norm_mul,norm_mul]
  refine le_trans (mul_le_of_le_one_left (by positivity) (major_abs ..)) ?_
  rw [Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) (tile_abs _)).trans ?_
  refine (l.density_le x i y hw (dvd_mul_of_dvd_left (dvd_mul_right ..) _)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (by positivity) (pow_le_pow_left₀ hz.le he.1 2)) (sum_nonneg fun _ _ => norm_nonneg _)

end Line

end MovingPlane.Average
end

/-! ### AvgLift -/

/-! Coding a reciprocal pair by two centered integers and an index in the gcd. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

namespace Line
variable (l : Line) (r : ℤ) (t : ℝ) (w d : ℕ)

def factor (w : ℕ) := w.gcd l.A
def rawCode := l.k*l.σ*d + r*w - (l.k:ℤ)*w*round (l.unshifted r t w d)
def code := l.rawCode r t w d / (l.factor w:ℤ)

lemma fp {w : ℕ} (h : 0 < w) : 0 < l.factor w := Nat.gcd_pos_of_pos_left _ h
lemma dw : l.factor w ∣ w := Nat.gcd_dvd_left .. 
lemma da : l.factor w ∣ l.A := Nat.gcd_dvd_right ..
lemma ds : (l.factor w:ℤ) ∣ l.σ := Int.natCast_dvd.mpr (l.da _)

lemma code_eq : (l.factor w:ℤ) * l.code r t w d = l.rawCode r t w d := by
  apply Int.mul_ediv_cancel'
  have hw : (l.factor w:ℤ) ∣ w := Int.natCast_dvd_natCast.mpr (l.dw _)
  exact dvd_sub (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (l.ds _) _) _)
    (dvd_mul_of_dvd_right hw _)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hw _) _)

lemma code_mod : (↑(l.factor w):ZMod w) * (l.code r t w d:ZMod w) =
    (l.k:ZMod w)*l.σ*d := by
  have he := congrArg (fun z : ℤ => (z:ZMod w)) (l.code_eq r t w d)
  simpa [rawCode] using he

lemma code_imp {w d d' : ℕ} (hw : 0 < w)
    (he : l.code r t w d = l.code r t w d') :
    d ≡ d' [MOD w / l.factor w] := by
  have hh := (l.code_eq r t w d).symm.trans
    ((congrArg ((l.factor w:ℤ)*·) he).trans (l.code_eq r t w d'))
  unfold rawCode at hh
  have hk : (l.k:ℤ) ≠ 0 := by exact_mod_cast l.kp.ne'
  have hd : (w:ℤ) ∣ l.σ*d' - l.σ*d := by
    refine ⟨round (l.unshifted r t w d') - round (l.unshifted r t w d),?_⟩
    apply mul_left_cancel₀ hk
    linear_combination -hh
  apply Nat.ModEq.cancel_left_div_gcd (c:=l.A) hw
  rw [Nat.modEq_iff_dvd,Nat.cast_mul,Nat.cast_mul]
  rcases Int.natAbs_eq l.σ with hs|hs
  · rw [show (l.A:ℤ) = l.σ from hs.symm]; exact hd
  have ha : (l.A:ℤ) = -l.σ := by rw [hs,neg_neg]; rfl
  rw [ha,show -l.σ*d'- -l.σ*d = -(l.σ*d'-l.σ*d) by ring,dvd_neg]
  exact hd

def sliceCode (p : Mark) := p.d / (p.w / l.factor p.w)

lemma sliceCode_lt (p : Mark) : l.sliceCode p < l.factor p.w := by
  have hp : 0 < p.w/l.factor p.w :=
    Nat.div_pos (Nat.le_of_dvd p.pos (l.dw _)) (l.fp p.pos)
  rw [sliceCode,Nat.div_lt_iff_lt_mul hp,Nat.mul_div_cancel' (l.dw _)]
  exact p.hd

lemma from_code {p q : Mark} (hw : p.w = q.w)
    (he : l.code r t p.w p.d = l.code r t q.w q.d) (hs : l.sliceCode p = l.sliceCode q) :
    p = q := by
  refine Mark.ext hw ?_
  unfold sliceCode at hs
  rw [hw] at he hs
  have hh : p.d % (q.w/l.factor q.w) = q.d % (q.w/l.factor q.w) := l.code_imp r t q.pos he
  calc
    p.d = _ := (Nat.mod_add_div p.d (q.w/l.factor q.w)).symm
    _ = q.d := by rw [hh,hs,Nat.mod_add_div]

def key (s : ℝ) (p : Mark) :=
  (l.code r t p.w p.d, l.code (-r) s p.w p.e)

def defect (g : ℕ) (ab : ℤ × ℤ) :=
  (g:ℤ)*ab.1*((g:ℤ)*ab.2)-((l.k:ℤ)*l.σ)^2

lemma divides (s : ℝ) (p : Mark) :
    p.w ∣ (l.defect (l.factor p.w) (l.key r t s p)).natAbs := by
  rw [←Int.natCast_dvd,←ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [defect,key,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,code_mod]
  rw [mul_mul_mul_comm,p.eq,mul_one,←sq,sub_self]

end Line

end MovingPlane.Average
end

/-! ### AvgHarmonic -/

/-! Harmonic majorant on centered integer intervals, uniform in the center. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open WattEnergy

def grid (n : ℕ) (b : ℤ) := Icc (b-n:ℤ) (b+n)

lemma grid_iff {n : ℕ} {b a : ℤ} : a ∈ grid n b ↔ (a-b).natAbs ≤ n := by
  have hh : (a-b).natAbs ≤ n ↔ |a-b| ≤ (n:ℤ) := by
    rw [← Int.natCast_natAbs,Int.ofNat_le]
  rw [grid,mem_Icc,hh,abs_le]
  omega

lemma div_card (n : ℕ) (b : ℤ) (d : ℕ) :
    ↑((grid n b).filter (fun a => (a-b).natAbs=d)).card ≤ (2:ℝ) := by
  have he : ((grid n b).filter fun a => (a-b).natAbs=d) ⊆ {b+d,b-d} := by
    intro a ha
    have h := (mem_filter.mp ha).2
    simp only [mem_insert,mem_singleton]
    omega
  have h₂ : ({b+d,b-d} : Finset ℤ).card ≤ 2 :=
    (card_insert_le (b+d) ({b-d}:Finset ℤ)).trans (by simp)
  exact_mod_cast (card_le_card he).trans h₂

def cap (M D : ℝ) (n : ℕ) := if n=0 then M else D*(n:ℝ)⁻¹

lemma cap_nn {M D : ℝ} (h : 0 ≤ M) (h' : 0 ≤ D) (n : ℕ) : 0 ≤ cap M D n := by
  unfold cap
  split <;> positivity

lemma grid_sum {X T M D : ℝ} (ht : Allowance X T) {n : ℕ} (hn : (n:ℝ) ≤ X)
    (hm : 0 ≤ M) (hd : 0 ≤ D) (b : ℤ) :
    ∑ a ∈ grid n b, cap M D (a-b).natAbs ≤ 2*(M+D*T) := by
  have he : (∑ j ∈ Icc 0 n, cap M D j) ≤ M+D*T := by
    have hw : Icc 0 n = insert 0 (Icc 1 n) := by
      ext i; simp only [mem_Icc,mem_insert]; omega
    rw [hw,sum_insert (by simp),show cap M D 0 = M from ite_eq_left rfl]
    refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_left (Folding.sum_inv ht hn) hd))
    rw [mul_sum]
    exact sum_le_sum fun i hi =>
      (ite_eq_right (show i ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hi).1)).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
  exact lift_sum (g:=fun a : ℤ => (a-b).natAbs)
    (fun a ha => mem_Icc.mpr ⟨Nat.zero_le _,grid_iff.mp ha⟩)
    (fun _ _ => cap_nn hm hd _) (fun _ _ => le_rfl) (fun d _ => div_card n b d)

namespace Line
variable (l : Line) (g : ℕ) (t Z : ℝ)

def center := (l.k:ℝ)*l.σ*t/g
def offsetCode (a : ℤ) := (a-round (l.center g t)).natAbs
def pool := grid ⌊2*l.k*Z⌋₊ (round (l.center g t))
def money (a : ℤ) := cap l.M (4*l.k*Z/g) (l.offsetCode g t a)

lemma money_nn (hz : 0 ≤ Z) (a : ℤ) : 0 ≤ l.money g t Z a :=
  cap_nn l.mp.le (by positivity) _

lemma money_sum (hz : 0 ≤ Z) {X T : ℝ} (ht : Allowance X T) (hx : 2*l.k*Z ≤ X) :
    ∑ a ∈ l.pool g t Z, l.money g t Z a ≤ 2*(l.M+4*l.k*Z/g*T) :=
  grid_sum ht ((Nat.floor_le (by positivity : 0 ≤ 2*(l.k:ℝ)*Z)).trans hx)
    l.mp.le (by positivity) _

end Line

end MovingPlane.Average
end

/-! ### AvgCenters -/

/-! Locating the reciprocal residues near the two centers and bounding their Fourier weights. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

namespace Line
variable (l : Line) (r : ℤ) (t : ℝ) {w : ℕ} (d : ℕ) {Z : ℝ}

lemma distance (hw : 0 < w) :
    (l.factor w:ℝ) * |(l.code r t w d:ℝ)-l.center (l.factor w) t| =
      (l.k:ℝ)*w*dist (l.unshifted r t w d) := by
  have hk : 0 < (l.k:ℝ) := by exact_mod_cast l.kp
  have hg : 0 < (l.factor w:ℝ) := Nat.cast_pos.mpr (l.fp hw)
  have hp : 0 < (w:ℝ) := Nat.cast_pos.mpr hw
  have h : (l.factor w:ℝ)*(l.code r t w d:ℝ) = l.rawCode r t w d := by
    exact_mod_cast l.code_eq r t w d
  rw [dist,←abs_of_pos hg,←abs_mul,←abs_of_pos (mul_pos hk hp),←abs_mul]
  apply congrArg abs
  rw [mul_sub,h,center,rawCode,unshifted]
  push_cast
  field_simp
  ring

lemma digits (hw : 0 < w) :
    (l.factor w:ℝ) * l.offsetCode (l.factor w) t (l.code r t w d) ≤
      2*((l.k:ℝ)*w)*dist (l.unshifted r t w d) := by
  refine (mul_le_mul_of_nonneg_left (round_gap (l.center (l.factor w) t)
    (l.code r t w d)) (Nat.cast_nonneg (l.factor w))).trans_eq ?_
  rw [mul_left_comm, distance _ _ _ _ hw]
  simp only [mul_assoc]

lemma in_pool (hw : 0 < w) (hz : (w:ℝ) ≤ 2*Z) :
    l.code r t w d ∈ l.pool (l.factor w) t Z := by
  have hg : 1 ≤ (l.factor w:ℝ) := by exact_mod_cast l.fp hw
  apply grid_iff.mpr
  apply Nat.le_floor
  refine (le_mul_of_one_le_left (Nat.cast_nonneg _) hg).trans ((l.digits r t d hw).trans ?_)
  exact (mul_le_mul_of_nonneg_left (abs_sub_round _) (by positivity)).trans
    (by linarith only [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg l.k : 0 ≤ (l.k:ℝ))])

lemma centered_bound (x : Twist) (hw : 0 < w) (hz : (w:ℝ) ≤ 2*Z) :
    ‖l.wave x t w d‖ ≤ (1+|x.u|) * l.money (l.factor w) t Z (l.code x.r t w d) := by
  have hh := l.mp
  have hg : 0 < (l.factor w:ℝ) := Nat.cast_pos.mpr (l.fp hw)
  let j := l.offsetCode (l.factor w) t (l.code x.r t w d)
  rw [money,cap]
  split
  · exact (arc_easy hh.le _).trans (le_mul_of_one_le_left hh.le
      (le_add_of_nonneg_right (abs_nonneg _)))
  rename_i hj
  have hp : 0 < (j:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
  have hf := arc_shift hh (l.unshifted x.r t w d) x.u
  have hk : 2*((l.k:ℝ)*w) ≤ 4*l.k*Z := by
    linarith only [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg l.k : 0 ≤ (l.k:ℝ))]
  have hu : (l.factor w:ℝ)*j*‖l.wave x t w d‖ ≤ 4*l.k*Z*(1+|x.u|) := by
    refine (mul_le_mul_of_nonneg_right (l.digits x.r t d hw) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul hk hf (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (by
      linarith only [hk,show 0 ≤ 2*((l.k:ℝ)*w) by positivity])
  apply le_of_mul_le_mul_left _ (mul_pos hg hp)
  refine hu.trans_eq ?_
  change _ = (l.factor w:ℝ)*j*((1+|x.u|)*(4*l.k*Z/l.factor w*(j:ℝ)⁻¹))
  field_simp

lemma abs_code (hw : 0 < w) (hz : (w:ℝ) ≤ 2*Z) (ht : t ∈ Set.Icc (0:ℝ) 2) :
    |(l.factor w:ℝ) * l.code r t w d| ≤ l.k*Z+2*(l.k:ℝ)*l.A := by
  have hk : 0 ≤ (l.k:ℝ) := Nat.cast_nonneg _
  have hg : 0 < (l.factor w:ℝ) := Nat.cast_pos.mpr (l.fp hw)
  have he := (l.distance r t d hw).trans_le
    (mul_le_mul_of_nonneg_left (abs_sub_round _) (by positivity))
  rw [←abs_of_pos hg,←abs_mul,mul_sub,center,mul_div_cancel₀ _ hg.ne'] at he
  have ht' : |(l.k:ℝ)*l.σ*t| ≤ 2*(l.k:ℝ)*l.A := by
    rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg hk,←Int.cast_abs,←Int.natCast_natAbs,
      Int.cast_natCast,A]
    linarith only [mul_le_mul_of_nonneg_left ht.2
      (show 0 ≤ (l.k:ℝ)*l.σ.natAbs by positivity)]
  rw [←sub_zero ((l.factor w:ℝ) * l.code r t w d)]
  exact (abs_sub_le _ ((l.k:ℝ)*l.σ*t) 0 |>.trans
    (add_le_add (he.trans (by linarith only [mul_le_mul_of_nonneg_left hz hk]))
      (by rwa [sub_zero] : |(l.k:ℝ)*l.σ*t - 0| ≤ 2*(l.k:ℝ)*l.A)))

end Line

end MovingPlane.Average
end

/-! ### AvgCounts -/

/-! The nonzero integer difference restricts the modulus to a divisor set. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open WattEnergy
namespace Line

structure Safe (l : Line) (Z X : ℝ) : Prop where
  zp : 0 < Z
  pipe : 2*l.k*Z ≤ X
  room : ((l.k:ℝ)*Z+2*l.k*l.A)^2 + ((l.k:ℝ)*l.A)^2 ≤ X

variable {l : Line} {Z X T : ℝ} {g : ℕ} {S : Finset Mark} {r : ℤ} {t s : ℝ}

lemma Safe.two (h : Safe l Z X) : 2*Z ≤ X := by
  have hk : (1:ℝ) ≤ l.k := by exact_mod_cast l.kp
  linarith only [h.pipe,mul_le_mul_of_nonneg_right hk h.zp.le]

lemma Safe.A (h : Safe l Z X) : (l.A:ℝ) ≤ X := by
  have hk : (1:ℝ) ≤ l.k := by exact_mod_cast l.kp
  have hh := le_mul_of_one_le_left (Nat.cast_nonneg l.A : 0 ≤ (l.A:ℝ)) hk
  exact hh.trans ((le_self_pow₀ (l.a_one.trans hh) (by decide : 2 ≠ 0)).trans
    ((le_add_of_nonneg_left (sq_nonneg _)).trans h.room))

lemma square_abs (l : Line) :
    (↑(((l.k:ℤ)*l.σ)^2).natAbs:ℝ) = ((l.k:ℝ)*l.A)^2 := by
  rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_pow,Nat.cast_mul,A]

lemma Safe.sq (h : Safe l Z X) : (↑(((l.k:ℤ)*l.σ)^2).natAbs:ℝ) ≤ X :=
  (l.square_abs).trans_le ((le_add_of_nonneg_left (sq_nonneg _)).trans h.room)

lemma Safe.defect (h : Safe l Z X) (ht : t ∈ Set.Icc (0:ℝ) 2)
    (hs : s ∈ Set.Icc (0:ℝ) 2) (r : ℤ) {p : Mark} (hp : (p.w:ℝ) ≤ 2*Z) :
    (↑(l.defect (l.factor p.w) (l.key r t s p)).natAbs:ℝ) ≤ X := by
  have hk := l.kp
  have hz := h.zp
  refine le_trans ?_ h.room
  rw [←square_abs,Nat.cast_natAbs,Nat.cast_natAbs,Int.cast_abs,Int.cast_abs,Line.defect,key,
    Int.cast_sub]
  refine (abs_sub ..).trans (add_le_add ?_ le_rfl)
  simp only [Int.cast_mul,Int.cast_natCast,abs_mul]
  rw [pow_two]
  have he := l.abs_code r t p.d p.pos hp ht
  have hf := l.abs_code (-r) s p.e p.pos hp hs
  rw [abs_mul] at he hf
  exact mul_le_mul he hf (by positivity) (by positivity)


lemma multiplicity {w : ℤ × ℤ} (h : ∀ p ∈ S, l.factor p.w = g ∧ l.key r t s p = w)
    (U : Finset ℕ) (hu : ∀ p ∈ S, p.w ∈ U) : S.card ≤ U.card*g := by
  rw [←card_range g,←card_product]
  refine card_le_card_of_injOn (fun p => (p.w,l.sliceCode p)) (fun p hp =>
    mem_product.mpr ⟨hu p hp,mem_range.mpr ((l.sliceCode_lt p).trans_eq (h p hp).1)⟩) ?_
  intro p hp q hq he
  have hh := (h p hp).2.trans (h q hq).2.symm
  exact l.from_code r t (congrArg Prod.fst he) (congrArg Prod.fst hh) (congrArg Prod.snd he)

lemma off_count (hc : Safe l Z X) (ht : Allowance X T) (hy : t ∈ Set.Icc (0:ℝ) 2)
    (hz : s ∈ Set.Icc (0:ℝ) 2) {ab : ℤ × ℤ} (hne : l.defect g ab ≠ 0)
    (h : ∀ p ∈ S, l.factor p.w = g ∧ l.key r t s p = ab ∧ (p.w:ℝ) ≤ 2*Z) :
    (S.card:ℝ) ≤ T*g := by
  have hh := ht.pos
  rcases S.eq_empty_or_nonempty with hS|⟨p,hp⟩
  · rw [hS,card_empty,Nat.cast_zero]; positivity
  have he := hc.defect hy hz r (h p hp).2.2
  rw [(h p hp).1,(h p hp).2.1] at he
  have hb := ht.divisors _ (Int.natAbs_pos.mpr hne) he
  have hd (q : Mark) (hq : q ∈ S) : q.w ∈ (l.defect g ab).natAbs.divisors := by
    rw [←(h q hq).1,←(h q hq).2.1] at hne ⊢
    exact Nat.mem_divisors.mpr ⟨l.divides r t s q,(Int.natAbs_pos.mpr hne).ne'⟩
  have ha := (Nat.cast_le (α:=ℝ)).mpr (multiplicity
    (fun p hp => ⟨(h p hp).1,(h p hp).2.1⟩) _ hd)
  rw [Nat.cast_mul] at ha
  exact ha.trans (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))

end Line

end MovingPlane.Average
end

/-! ### AvgSpecial -/

/-! Counting the exact product separately by a signed divisor and a multiple of the gcd. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open WattEnergy
namespace Line

variable {l : Line} {Z X T : ℝ} {g : ℕ} {S : Finset Mark}

lemma exact_count (hc : Safe l Z X) (ht : Allowance X T) (hg : 0 < g)
    (r : ℤ) (t s : ℝ)
    (h : ∀ p ∈ S, l.factor p.w = g ∧ l.defect g (l.key r t s p) = 0 ∧ (p.w:ℝ) ≤ 2*Z) :
    (S.card:ℝ) ≤ 4*Z*T := by
  let n := ((l.k:ℤ)*l.σ)^2
  have hn : n ≠ 0 := pow_ne_zero 2 (mul_ne_zero (by exact_mod_cast l.kp.ne') l.nz)
  let d (p : Mark) := (g:ℤ)*l.code r t p.w p.d
  have hd (p : Mark) (hp : p ∈ S) : d p ∣ n := by
    refine ⟨(g:ℤ)*l.code (-r) s p.w p.e,?_⟩
    exact (sub_eq_zero.mp (h p hp).2.1).symm
  let I := (n.natAbs.divisors ×ˢ (univ : Finset Bool)) ×ˢ (block (2*Z/g) ×ˢ range g)
  have hz := hc.zp
  have hu (p : Mark) (hp : p ∈ S) : p.w/g ∈ block (2*Z/g) := by
    have hv : g ∣ p.w := (h p hp).1 ▸ l.dw p.w
    rw [mem_block]
    refine ⟨Nat.div_pos (Nat.le_of_dvd p.pos hv) hg,?_⟩
    rw [le_div_iff₀ (by positivity),←Nat.cast_mul,Nat.div_mul_cancel hv]
    exact (h p hp).2.2
  have hs : S.card ≤ I.card := by
    refine card_le_card_of_injOn (fun p => (((d p).natAbs,decide (0 ≤ d p)),p.w/g,l.sliceCode p))
      ?_ ?_
    · intro p hp
      exact mem_product.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr
        ⟨Int.natAbs_dvd_natAbs.mpr (hd p hp),(Int.natAbs_pos.mpr hn).ne'⟩,mem_univ _⟩,
        mem_product.mpr ⟨hu p hp,mem_range.mpr ((l.sliceCode_lt p).trans_eq (h p hp).1)⟩⟩
    intro p hp q hq he
    simp only [Prod.mk.injEq] at he
    have hw : p.w = q.w := by
      have hp' : g ∣ p.w := (h p hp).1 ▸ l.dw p.w
      have hq' : g ∣ q.w := (h q hq).1 ▸ l.dw q.w
      exact (Nat.div_mul_cancel hp').symm.trans
        ((congrArg (· * g) he.2.1).trans (Nat.div_mul_cancel hq'))
    have ha := he.1.1
    have hb := he.1.2
    have h₀ : d p = d q := by
      by_cases hh : 0 ≤ d p
      · have : 0 ≤ d q := of_decide_eq_true (hb ▸ decide_eq_true hh)
        omega
      have : ¬ 0 ≤ d q := of_decide_eq_false (hb ▸ decide_eq_false hh)
      omega
    exact l.from_code r t hw (mul_left_cancel₀ (by exact_mod_cast hg.ne' : (g:ℤ) ≠ 0) h₀) he.2.2
  have hd' := ht.divisors _ (Int.natAbs_pos.mpr hn) hc.sq
  have hg' : 0 < (g:ℝ) := by exact_mod_cast hg
  refine (Nat.cast_le.mpr hs).trans ?_
  simp only [I,card_product,card_range,Nat.cast_mul,card_univ,Fintype.card_bool,Nat.cast_ofNat]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hd' (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_right (block_card (2*Z/g) (by positivity)) hg'.le)
    (by positivity) (mul_nonneg ht.pos.le (by norm_num))).trans_eq ?_
  rw [div_mul_cancel₀ _ hg'.ne']
  ring

end Line

end MovingPlane.Average
end

/-! ### AvgResidues -/

/-! Counting all reciprocal residue pairs at a fixed common divisor. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open WattEnergy
namespace Line
variable {l : Line} {Z X T : ℝ} {g : ℕ} {S : Finset Mark} {i : Bool} {y : Chart}
  (x : Twist)

lemma product_bound {p : Mark} (hp : (p.w:ℝ) ≤ 2*Z) (hg : l.factor p.w = g)
    (i : Bool) (y : Chart) :
    ‖l.product x i y p‖ ≤
    (1+|x.u|)^2 *
      (l.money g (lead i y.1/lead i y.2) Z (l.code x.r (lead i y.1/lead i y.2) p.w p.d) *
       l.money g (lead i y.2/lead i y.1) Z (l.code (-x.r) (lead i y.2/lead i y.1) p.w p.e)) := by
  subst g
  rw [product,norm_mul]
  have hd := l.centered_bound (lead i y.1/lead i y.2) p.d x p.pos hp
  have he := l.centered_bound (lead i y.2/lead i y.1) p.e x.reverse p.pos hp
  refine (mul_le_mul hd he (norm_nonneg _) ((norm_nonneg _).trans hd)).trans_eq ?_
  rw [Twist.reverse_abs,show x.reverse.r = -x.r from rfl]
  ring

lemma regular_sum (hc : Safe l Z X) (ht : Allowance X T) (hy : Scene i y)
    (h : ∀ p ∈ S, l.factor p.w = g ∧ (p.w:ℝ) ≤ 2*Z ∧
      l.defect g (l.key x.r (lead i y.1/lead i y.2) (lead i y.2/lead i y.1) p) ≠ 0) :
    (∑ p ∈ S, ‖l.product x i y p‖) ≤
      T*g * ((1+|x.u|)^2 * (2*(l.M+4*l.k*Z/g*T))^2) := by
  let t := lead i y.1/lead i y.2
  let s := lead i y.2/lead i y.1
  let A := l.pool g t Z
  let B := l.pool g s Z
  let F (ab : ℤ × ℤ) := (1+|x.u|)^2*(l.money g t Z ab.1 * l.money g s Z ab.2)
  have hf (ab : ℤ × ℤ) : 0 ≤ F ab := mul_nonneg (sq_nonneg _)
    (mul_nonneg (l.money_nn _ _ _ hc.zp.le _) (l.money_nn _ _ _ hc.zp.le _))
  have ha (p : Mark) (hp : p ∈ S) : l.key x.r t s p ∈ A ×ˢ B := by
    have hu := h p hp
    have h₁ := l.in_pool x.r t p.d p.pos hu.2.1
    have h₂ := l.in_pool (-x.r) s p.e p.pos hu.2.1
    rw [hu.1] at h₁ h₂
    exact mem_product.mpr ⟨h₁,h₂⟩
  refine le_trans (lift_sum ha (F:=F) (fun a _ => hf a) (fun p hp =>
    product_bound x (h p hp).2.1 (h p hp).1 i y) (D:=T*g) ?_) ?_
  · intro ab _
    by_cases hn : l.defect g ab = 0
    · have he : (S.filter fun p => l.key x.r t s p = ab) = ∅ := by
        refine eq_empty_of_forall_notMem fun p hp => ?_
        obtain ⟨hp,he⟩ := mem_filter.mp hp
        exact (h p hp).2.2 (he.symm ▸ hn)
      rw [he,card_empty,Nat.cast_zero]
      exact mul_nonneg ht.pos.le (Nat.cast_nonneg _)
    exact off_count hc ht hy.1 hy.2 hn (r:=x.r) fun p hp =>
      let hh := h p (mem_filter.mp hp).1
      ⟨hh.1,(mem_filter.mp hp).2,hh.2.1⟩
  have h₁ := l.money_sum g t Z hc.zp.le ht hc.pipe
  have h₂ := l.money_sum g s Z hc.zp.le ht hc.pipe
  have he : ∑ ab ∈ A ×ˢ B, F ab = (1+|x.u|)^2 *
      ((∑ a ∈ A, l.money g t Z a) * ∑ b ∈ B, l.money g s Z b) := by
    rw [sum_product,sum_mul]
    simp only [F,mul_sum]
  rw [he,pow_two (2*_)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (sum_nonneg fun _ _ => l.money_nn _ _ _ hc.zp.le _) (by
      have := l.mp; have := hc.zp; have := ht.pos; positivity))
    (sq_nonneg _)) (mul_nonneg ht.pos.le (Nat.cast_nonneg _))

lemma singular_sum (hc : Safe l Z X) (ht : Allowance X T) (hg : 0 < g)
    (i : Bool) (y : Chart)
    (h : ∀ p ∈ S, l.factor p.w = g ∧
      l.defect g (l.key x.r (lead i y.1/lead i y.2) (lead i y.2/lead i y.1) p) = 0 ∧
      (p.w:ℝ) ≤ 2*Z) :
    (∑ p ∈ S, ‖l.product x i y p‖) ≤ 4*Z*T*l.M^2 := by
  have hb := exact_count hc ht hg x.r _ _ h
  refine (sum_le_card_nsmul _ _ (l.M^2) (fun p _ => ?_)).trans ?_
  · rw [product,norm_mul,sq]
    exact mul_le_mul (arc_easy l.mp.le _) (arc_easy l.mp.le _) (norm_nonneg _) l.mp.le
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

end Line

end MovingPlane.Average
end

/-! ### AvgDirect -/

/-! An unconditional short-modulus estimate with the gcd averaged out. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open WattEnergy

lemma overhead {M Z k g T R : ℝ} (hm : 0 ≤ M) (hz : 0 ≤ Z) (hk : 0 ≤ k)
    (hg : 1 ≤ g) (hu : g ≤ 2*Z) (ht : 1 ≤ T) (hr : 1 ≤ R) :
    4*Z*T*M^2 + T*g * (R * (2*(M + 4*k*Z/g*T))^2) ≤
      R*T^3 * (20*Z*M^2 + 128*k^2*Z^2) := by
  have hp := zero_lt_one.trans_le hg
  have hx := zero_lt_one.trans_le ht
  have hy := zero_lt_one.trans_le hr
  have he : 4*Z*T*M^2 ≤ R*T^3*(4*Z*M^2) := by
    rw [show 4*Z*T*M^2 = T*(4*Z*M^2) by ring]
    exact mul_le_mul_of_nonneg_right ((le_self_pow₀ ht (by decide : 3 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) hr)) (by positivity)
  have h₁ : g*(M+4*k*Z/g*T)^2 ≤ 4*Z*M^2 + 32*k^2*Z^2*T^2 := by
    refine (mul_le_mul_of_nonneg_left (add_pow_le hm
      (show 0 ≤ 4*k*Z/g*T by positivity) 2) hp.le).trans ?_
    have hs : g*(4*k*Z/g*T)^2 ≤ (4*k*Z*T)^2 := by
      rw [show g*(4*k*Z/g*T)^2 = (4*k*Z*T)^2/g by field_simp]
      exact div_le_self (sq_nonneg _) hg
    norm_num
    linarith only [hs,mul_le_mul_of_nonneg_right hu (sq_nonneg M)]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 4*T*R by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (le_self_pow₀ ht (by decide : 3 ≠ 0))
    (show 0 ≤ R*Z*M^2 by positivity)
  linarith only [he,h₂,h₃]

namespace Line
variable {l : Line} {Z X T : ℝ} {g : ℕ} {S : Finset Mark} {i : Bool} {y : Chart}
  (x : Twist)

def width (l : Line) (x : Twist) (Z T : ℝ) :=
  (1+|x.u|)^2 * T^3 * (20*Z*l.M^2 + 128*(l.k:ℝ)^2*Z^2)

lemma width_nn (hz : 0 ≤ Z) (ht : 0 ≤ T) : 0 ≤ l.width x Z T := by
  unfold width
  positivity

lemma by_factor (hc : Safe l Z X) (ht : Allowance X T) (hy : Scene i y) (hg : 0 < g)
    (h : ∀ p ∈ S, l.factor p.w = g ∧ (p.w:ℝ) ≤ 2*Z) :
    (∑ p ∈ S, ‖l.product x i y p‖) ≤ l.width x Z T := by
  rcases S.eq_empty_or_nonempty with hS|⟨p,hp⟩
  · rw [hS,sum_empty]
    exact width_nn x hc.zp.le ht.pos.le
  have hu : (g:ℝ) ≤ 2*Z := (Nat.cast_le.mpr (show g ≤ p.w from
    (h p hp).1 ▸ Nat.le_of_dvd p.pos (l.dw _))).trans (h p hp).2
  let D := fun p : Mark => l.defect g
    (l.key x.r (lead i y.1/lead i y.2) (lead i y.2/lead i y.1) p) = 0
  rw [←sum_filter_add_sum_filter_not S D]
  refine le_trans (add_le_add (singular_sum x hc ht hg i y ?_) (regular_sum x hc ht hy ?_))
    (overhead l.mp.le hc.zp.le (Nat.cast_nonneg _) (by exact_mod_cast hg) hu ht.one
      (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))))
  · intro q hq
    obtain ⟨he,hu⟩ := mem_filter.mp hq
    exact ⟨(h q he).1,hu,(h q he).2⟩
  intro q hq
  obtain ⟨he,hu⟩ := mem_filter.mp hq
  exact ⟨(h q he).1,(h q he).2,hu⟩

lemma totals (hc : Safe l Z X) (ht : Allowance X T) (hy : Scene i y) :
    (∑ p ∈ marks l.k Z, ‖l.product x i y p‖) ≤ T * l.width x Z T := by
  have hh (p : Mark) (_ : p ∈ marks l.k Z) : l.factor p.w ∈ l.A.divisors :=
    Nat.mem_divisors.mpr ⟨l.da _,l.ap.ne'⟩
  rw [←sum_fiberwise_of_maps_to hh]
  refine (sum_le_card_nsmul _ _ (l.width x Z T) (fun d hd => ?_)).trans ?_
  · exact by_factor x hc ht hy (Nat.pos_of_mem_divisors hd) (fun p hp =>
      ⟨(mem_filter.mp hp).2,(mem_marks.mp (mem_filter.mp hp).1).1⟩)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (ht.divisors _ l.ap hc.A) (width_nn x hc.zp.le ht.pos.le)

theorem direct (hc : Safe l Z X) (ht : Allowance X T) (Q W : ℝ) :
    l.Bill Q W Z (T^5*(20*l.M + 128*(l.k:ℝ)^2*Z/l.M)) := by
  intro x i y hy _
  have hz := hc.zp
  have hm := l.mp
  refine (l.restrict x i y hz ht hc.two Q W).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (totals x hc ht hy) ht.pos.le) (by positivity)).trans_eq ?_)
  unfold width
  field_simp

end Line

end MovingPlane.Average
end
