import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup010
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup005

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.FoldBound
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

def envelope (F : Finset ℤ) (a b : ℤ → ℂ) (S : Finset ℕ) (z : ℝ) :=
  (2*π)^2 * ∑ p ∈ S ×ˢ S, kernel F a b (move z p.1) (move z p.2)

def cost (S : Finset ℕ) (J : ℕ) (Z A L : ℝ) :=
  (2*π)^2 * ((S.card:ℝ)*(Z*A^2) + 4*(2*π * (L^2*A))*(2*S.card*(harmonic J:ℝ)))

theorem env_cont {Z : ℝ} (hZ : 0≤Z) (F : Finset ℤ) (a b : ℤ → ℂ) (S : Finset ℕ) :
    ContinuousOn (envelope F a b S) (Set.uIcc 0 Z) := by
  apply continuousOn_const.mul
  apply continuousOn_finsetSum
  intro p _
  have h := (move_cont hZ p.1).sub (move_cont hZ p.2)
  exact ((((corr_cont F a).comp_continuousOn h).norm.pow 2).add
    (((corr_cont F b).comp_continuousOn h).norm.pow 2)).div_const _

theorem env_cost {F : Finset ℤ} {a b : ℤ → ℂ} {J : ℕ} {S : Finset ℕ} {A L Z : ℝ}
    (hZ : 0≤Z) (hS : ∀ n∈S,n≤J) (hz : ∀ n∈S,Z*n≤1)
    (h₁ : mass F a≤A) (h₂ : mass F b≤A)
    (ha : ∀ n∈F,‖a n‖≤L) (hb : ∀ n∈F,‖b n‖≤L) :
    (∫ z in (0:ℝ)..Z,envelope F a b S z) ≤ cost S J Z A L := by
  unfold envelope cost
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum]
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply le_trans (sum_le_sum fun p hp => kernel_bound hZ
      (hz p.2 (mem_product.mp hp).2) (hz p.1 (mem_product.mp hp).1) h₁ h₂ ha hb)
    rw [sum_add_distrib,←sum_mul,←mul_sum,diag_total]
    have hA := (show 0 ≤ mass F a by unfold mass;positivity).trans h₁
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sep_total hS) (by positivity))
  · intro p _
    exact ((corr_integrable F a hZ p.1 p.2).add (corr_integrable F b hZ p.1 p.2)).div_const _

/-- One common integrable upper bound, uniform in progression multipliers. -/
theorem mean_square {F : Finset ℤ} {a b : ℤ → ℂ} {J : ℕ} {S : Finset ℕ} {A L Z : ℝ}
    (hZ : 0≤Z) (hS : ∀ n∈S,n≤J) (hz : ∀ n∈S,Z*n≤1)
    (h₁ : mass F a≤A) (h₂ : mass F b≤A)
    (ha : ∀ n∈F,‖a n‖≤L) (hb : ∀ n∈F,‖b n‖≤L) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Set.uIcc 0 Z) ∧
      (∀ z, ∀ c : ℕ → ℂ, (∀ n∈S,‖c n‖≤1) → total F a b S c (move z) ≤ g z) ∧
      (∫ z in (0:ℝ)..Z,g z) ≤ cost S J Z A L :=
  ⟨envelope F a b S,env_cont hZ F a b S,fun _ _ hc => total_le _ _ _ _ _ _ hc,
    env_cost hZ hS hz h₁ h₂ ha hb⟩

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Oscillation
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open intervalIntegral

theorem rise {a b x y : ℝ} {g d : ℝ → ℝ} (hab : a≤b)
    (hd : ∀ z∈Set.Icc a b,HasDerivAt g (d z) z) (hc : ContinuousOn d (Set.Icc a b))
    (hx : x∈Set.Icc a b) (hy : y∈Set.Icc a b) (hxy : x≤y) :
    |g y-g x| ≤ ∫ z in a..b,‖d z‖ := by
  have hsub : Set.uIcc x y ⊆ Set.Icc a b := by
    rw [Set.uIcc_of_le hxy];exact Set.Icc_subset_Icc hx.1 hy.2
  have he := integral_eq_sub_of_hasDerivAt (a:=x) (b:=y) (f:=g) (f':=d)
    (fun z hz => hd z (hsub hz)) (hc.mono hsub).intervalIntegrable
  rw [←he,←Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm hxy).trans
  exact integral_mono_interval hx.1 hxy hy.2 (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    ((by rw [Set.uIcc_of_le hab];exact hc.norm : ContinuousOn (fun z => ‖d z‖)
      (Set.uIcc a b))).intervalIntegrable

theorem oscillation {a b x y : ℝ} {g d : ℝ → ℝ} (hab : a≤b)
    (hd : ∀ z∈Set.Icc a b,HasDerivAt g (d z) z) (hc : ContinuousOn d (Set.Icc a b))
    (hx : x∈Set.Icc a b) (hy : y∈Set.Icc a b) :
    g x - g y ≤ ∫ z in a..b,‖d z‖ := by
  apply (le_abs_self _).trans
  rcases le_total x y with h|h
  · rw [abs_sub_comm];exact rise hab hd hc hx hy h
  · exact rise hab hd hc hy hx h

theorem avg_trace {a b x : ℝ} {g d : ℝ → ℝ} (hab : a<b)
    (hd : ∀ z∈Set.Icc a b,HasDerivAt g (d z) z) (hc : ContinuousOn d (Set.Icc a b))
    (hx : x∈Set.Icc a b) :
    (b-a)*g x ≤ (∫ y in a..b, g y) + (b-a)*(∫ z in a..b,‖d z‖) := by
  have hg : ContinuousOn g (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab.le];exact fun y hy => (hd y hy).continuousAt.continuousWithinAt
  have hh := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun y => g x - g y) (g:=fun _ => ∫ z in a..b,‖d z‖)
    hab.le (intervalIntegrable_const.sub hg.intervalIntegrable)
    intervalIntegrable_const (fun _ hy => oscillation hab.le hd hc hx hy)
  rw [intervalIntegral.integral_sub intervalIntegrable_const hg.intervalIntegrable,
    intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul] at hh
  exact sub_le_iff_le_add'.mp hh

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PointTrace
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

theorem inner_trace (f d : ℝ → ℂ) (h : ℝ) (x : ℝ) :
    h*‖2 * inner ℝ (f x) (d x)‖ ≤ ‖f x‖^2 + h^2*‖d x‖^2 := by
  apply le_trans (le_abs_self _)
  rw [abs_mul,abs_of_nonneg (norm_nonneg _),norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜:=ℝ) (f x) (d x))
    (by norm_num : (0:ℝ)≤2)) (abs_nonneg h)
  apply hh.trans
  have hs := sq_nonneg (‖f x‖-|h| * ‖d x‖)
  have he := congrArg (fun y : ℝ => y * ‖d x‖^2) (sq_abs h)
  nlinarith only [hs,he]

theorem point_trace {a b x : ℝ} {f d : ℝ → ℂ} (hab : a<b)
    (hd : ∀ t∈Set.Icc a b,HasDerivAt f (d t) t)
    (hc : ContinuousOn d (Set.Icc a b)) (hx : x∈Set.Icc a b) :
    (b-a)*‖f x‖^2 ≤ 2*(∫ t in a..b,‖f t‖^2) + (b-a)^2*(∫ t in a..b,‖d t‖^2) := by
  have hf : ContinuousOn f (Set.Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  let g (t) := 2*inner ℝ (f t) (d t)
  have hg : ContinuousOn g (Set.Icc a b) := continuousOn_const.mul (hf.inner hc)
  have hi : IntervalIntegrable (fun t => ‖f t‖^2) volume a b :=
    ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hab.le]; exact hf.norm.pow 2)
  have hj : IntervalIntegrable (fun t => ‖d t‖^2) volume a b :=
    ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hab.le]; exact hc.norm.pow 2)
  have hk : IntervalIntegrable (fun t => ‖g t‖) volume a b :=
    ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hab.le]; exact hg.norm)
  have h := avg_trace (g:=fun t => ‖f t‖^2) hab (fun t ht => (hd t ht).norm_sq) hg hx
  have he := intervalIntegral.integral_mono_on hab.le (hk.const_mul (b-a))
    (hi.add (hj.const_mul ((b-a)^2))) (fun y _ => inner_trace f d (b-a) y)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hi
    (hj.const_mul ((b-a)^2)),intervalIntegral.integral_const_mul] at he
  exact h.trans ((add_le_add le_rfl he).trans_eq (by ring))

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TraceSum
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

def slot (h : ℝ) (n : ℕ) := Set.Icc (h*n) (h*(n+1:ℕ))

theorem slots {N : ℕ} {X h : ℝ} (hp : 0<h) (he : h*N=X)
    {n : ℕ} (hn : n∈range N) : slot h n ⊆ Set.Icc 0 X := by
  unfold slot
  rw [←he]
  exact Set.Icc_subset_Icc (by positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_range.mp hn)) hp.le)

theorem sum_slots {N : ℕ} {X h : ℝ} (hp : 0<h) (he : h*N=X)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 X)) :
    (∑ n ∈ range N, ∫ t in h*n..h*(n+1:ℕ),f t) = ∫ t in (0:ℝ)..X,f t := by
  have hi (i : ℕ) (hi : i<N) : IntervalIntegrable f volume (h*i) (h*(i+1:ℕ)) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by push_cast;linarith)]
    exact hf.mono (slots hp he (mem_range.mpr hi))
  have hx := intervalIntegral.sum_integral_adjacent_intervals
    (f:=f) (a:=fun n : ℕ => h*n) hi
  rwa [Nat.cast_zero,mul_zero,he] at hx

theorem sum_trace {ι : Type*} (S : Finset ι) {N : ℕ} {X h : ℝ} (hp : 0<h)
    (he : h*N=X) (x : ℕ → ι → ℝ) (f d : ℕ → ι → ℝ → ℂ) (g : ℝ → ℝ)
    (hx : ∀ n∈range N,∀ i∈S,x n i ∈ slot h n)
    (hd : ∀ n∈range N,∀ i∈S,∀ t∈slot h n,HasDerivAt (f n i) (d n i t) t)
    (hc : ∀ n∈range N,∀ i∈S,ContinuousOn (d n i) (slot h n))
    (hg : ContinuousOn g (Set.Icc 0 X))
    (hb : ∀ n∈range N,∀ t∈slot h n,
      (∑ i∈S,(2*‖f n i t‖^2+h^2*‖d n i t‖^2)) ≤ g t) :
    h * (∑ n∈range N,∑ i∈S,‖f n i (x n i)‖^2) ≤ ∫ t in (0:ℝ)..X,g t := by
  rw [mul_sum,←sum_slots hp he hg]
  apply sum_le_sum
  intro n hn
  let l := h*n
  let u := h*(n+1:ℕ)
  have hu : u-l=h := by unfold u l;push_cast;ring
  have hl : l<u := by linarith
  have hi (i) (hi : i∈S) : IntervalIntegrable (fun t => ‖f n i t‖^2) volume l u := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hl.le]
    exact (show ContinuousOn (f n i) (slot h n) from
      fun t ht => (hd n hn i hi t ht).continuousAt.continuousWithinAt).norm.pow 2
  have hj (i) (hi : i∈S) : IntervalIntegrable (fun t => ‖d n i t‖^2) volume l u := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hl.le]
    exact (hc n hn i hi).norm.pow 2
  let F (i) (t) := 2*‖f n i t‖^2+h^2*‖d n i t‖^2
  have hk (i) (hs : i∈S) : IntervalIntegrable (F i) volume l u :=
    ((hi i hs).const_mul 2).add ((hj i hs).const_mul _)
  rw [mul_sum]
  apply le_trans (b:=∑ i∈S,∫ t in l..u,F i t)
  · refine sum_le_sum (fun i hs => ?_)
    unfold F
    rw [intervalIntegral.integral_add ((hi i hs).const_mul 2) ((hj i hs).const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    have hx' := point_trace hl (hd n hn i hs) (hc n hn i hs) (hx n hn i hs)
    rw [hu] at hx'
    exact hx'
  · rw [←intervalIntegral.integral_finsetSum hk]
    refine intervalIntegral.integral_mono_on hl.le ?_ ?_ (hb n hn)
    · have hfun : (fun x => ∑ i∈S,F i x) = ∑ i∈S,F i := by ext t;simp
      rw [hfun]
      exact IntervalIntegrable.sum S hk
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hl.le]
      exact hg.mono (slots hp he hn)

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Bandwidth
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

def slope (a : ℤ → ℂ) (m : ℤ) := a m * (m*Complex.I)
def damp (h : ℝ) (a : ℤ → ℂ) (m : ℤ) := (h:ℂ)*slope a m
def band (F : Finset ℤ) (h : ℝ) := ∀ m∈F,h*|(m:ℝ)|≤1

theorem wave_deriv (m : ℤ) (x : ℝ) :
    HasDerivAt (wave m) ((m*Complex.I)*wave m x) x := by
  have h : HasDerivAt (fun t : ℝ => (m*Complex.I)*(t:ℂ)) (m*Complex.I) x := by
    simpa only [mul_one,id_eq] using! ((hasDerivAt_id (x:ℂ)).const_mul (m*Complex.I)).comp_ofReal
  rw [mul_comm]
  exact h.cexp

theorem poly_deriv (F : Finset ℤ) (a : ℤ → ℂ) (x : ℝ) :
    HasDerivAt (poly F a) (poly F (slope a) x) x := by
  unfold poly
  apply HasDerivAt.fun_sum
  intro m _
  rw [slope,mul_assoc]
  exact (wave_deriv m x).const_mul _

theorem poly_damp (F : Finset ℤ) (a : ℤ → ℂ) (h x : ℝ) :
    poly F (damp h a) x = (h:ℂ)*poly F (slope a) x := by
  simp only [poly,damp,mul_sum,mul_assoc]

theorem amp (h : ℝ) (z : ℂ) :
    ‖(h:ℂ)*z‖^2 = h^2*‖z‖^2 := by
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem band_le {F : Finset ℤ} {h : ℝ} (hb : band F h) (hh : 0<h)
    (a : ℤ → ℂ) (m : ℤ) (hm : m∈F) :
    ‖damp h a m‖ ≤ ‖a m‖ := by
  rw [damp,slope,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hh,Complex.norm_I,mul_one]
  have he : ‖(m:ℂ)‖=|(m:ℝ)| := by
    simp
  rw [he,mul_left_comm]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb m hm)

theorem band_mass {F : Finset ℤ} {h : ℝ} (hb : band F h) (hh : 0<h) (a : ℤ → ℂ) :
    mass F (damp h a) ≤ mass F a :=
  sum_le_sum fun m hm => pow_le_pow_left₀ (norm_nonneg _) (band_le hb hh a m hm) 2

theorem sample {F : Finset ℤ} {N : ℕ} {h : ℝ} (a : ℤ → ℂ)
    (hb : band F h) (hh : 0<h) (he : h*N=2*π) (x : ℕ → ℝ)
    (hx : ∀ n∈range N,x n ∈ slot h n) :
    h*(∑ n∈range N, ‖poly F a (x n)‖^2) ≤ 3*(∫ t in (0:ℝ)..2*π,‖poly F a t‖^2) := by
  let g (t) := 2*‖poly F a t‖^2 + ‖poly F (damp h a) t‖^2
  have h₁ : Continuous (fun t => ‖poly F a t‖^2) := (poly_cont F a).norm.pow 2
  have h₂ : Continuous (fun t => ‖poly F (damp h a) t‖^2) := (poly_cont F (damp h a)).norm.pow 2
  have hg : Continuous g := (continuous_const.mul h₁).add h₂
  have H := sum_trace ({()} : Finset Unit) hh he (fun n _ => x n)
    (fun _ _ => poly F a) (fun _ _ => poly F (slope a)) g
    (fun n hn _ _ => hx n hn) (fun _ _ _ _ t _ => poly_deriv F a t)
    (fun _ _ _ _ => (poly_cont _ _).continuousOn) hg.continuousOn
    (fun _ _ t _ => by rw [sum_singleton];unfold g;rw [poly_damp,amp])
  simp only [sum_singleton] at H
  apply H.trans
  unfold g
  rw [intervalIntegral.integral_add ((h₁.intervalIntegrable ..).const_mul 2)
    (h₂.intervalIntegrable ..),intervalIntegral.integral_const_mul,parseval,parseval]
  linarith only [mul_le_mul_of_nonneg_left (band_mass hb hh a) (by positivity : 0≤2*π)]

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.FoldSlice
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

variable (F : Finset ℤ) (a b : ℤ → ℂ) (S : Finset ℕ) (c : ℕ → ℂ) (x : ℕ → ℝ)

def rightWeight (u : ℝ) (m : ℤ) :=
  ∑ j∈S, conj (c j*poly F a (u+x j)) * (b m * wave m (x j))

theorem right_poly (u v : ℝ) :
    conj (foldSum F a b S c x u v) = poly F (rightWeight F a b S c x u) v := by
  rw [foldSum,map_sum,poly]
  simp only [rightWeight,sum_mul]
  rw [sum_comm (s:=F)]
  apply sum_congr rfl
  intro j _
  rw [term,map_mul,map_mul,starRingEnd_self_apply]
  conv_lhs => arg 2;arg 2;unfold poly
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro m _
  rw [wave_add,map_mul]
  ring

theorem sample_right {N : ℕ} {h : ℝ} (hb : band F h) (hh : 0<h)
    (he : h*N=2*π) (u : ℝ) (v : ℕ → ℝ) (hv : ∀ n∈range N,v n∈slot h n) :
    h*(∑ n∈range N, ‖foldSum F a b S c x u (v n)‖^2) ≤
      3*(∫ t in (0:ℝ)..2*π,‖foldSum F a b S c x u t‖^2) := by
  have hp := sample (rightWeight F a b S c x u) hb hh he v hv
  simpa only [←right_poly,RCLike.norm_conj] using hp

def middle (u : ℝ) := ∫ v in (0:ℝ)..2*π, ‖foldSum F a b S c x u v‖^2

theorem middle_eq (u : ℝ) :
    middle F a b S c x u = 2*π * mass F (rightWeight F a b S c x u) := by
  unfold middle
  simpa only [←right_poly,RCLike.norm_conj] using parseval F (rightWeight F a b S c x u)

theorem middle_cont : Continuous (middle F a b S c x) := by
  have he : middle F a b S c x =
      fun t => 2*π * mass F (rightWeight F a b S c x t) := funext (middle_eq F a b S c x)
  rw [he]
  refine continuous_const.mul (continuous_finsetSum _ (fun m _ => Continuous.pow (Continuous.norm ?_) 2))
  unfold rightWeight
  refine continuous_finsetSum _ (fun j _ => Continuous.mul ?_ continuous_const)
  exact (continuous_const.mul ((poly_cont F a).comp (continuous_id.add continuous_const))).star

theorem left_deriv (u v : ℝ) :
    HasDerivAt (fun t => foldSum F a b S c x t v) (foldSum F (slope a) b S c x u v) u := by
  unfold foldSum
  apply HasDerivAt.fun_sum
  intro j _
  exact (((poly_deriv F a (u+x j)).comp_add_const u (x j)).mul_const _).const_mul _

theorem left_cont (v : ℝ) : Continuous (fun t => foldSum F a b S c x t v) :=
  continuous_iff_continuousAt.mpr (fun u => (left_deriv F a b S c x u v).continuousAt)

theorem left_damp (u v h : ℝ) :
    foldSum F (damp h a) b S c x u v = (h:ℂ)*foldSum F (slope a) b S c x u v := by
  unfold foldSum
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [term,term,poly_damp];ring

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TracePlane
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open intervalIntegral
variable {F : Finset ℤ} (a b : ℤ → ℂ) (S : Finset ℕ) (c : ℕ → ℂ) (x : ℕ → ℝ)

theorem sample_line {N : ℕ} {h : ℝ} (hb : band F h) (hh : 0<h)
    (he : h*N=2*π) (u : ℝ) (v : ℕ → ℝ) (hv : ∀ n∈range N,v n∈slot h n) :
    (∑ n∈range N,(2*‖foldSum F a b S c x u (v n)‖^2 +
       h^2*‖foldSum F (slope a) b S c x u (v n)‖^2)) ≤
      (6*middle F a b S c x u + 3*middle F (damp h a) b S c x u)/h := by
  apply (le_div_iff₀ hh).mpr
  have h₁ := sample_right F a b S c x hb hh he u v hv
  have h₂ := sample_right F (damp h a) b S c x hb hh he u v hv
  simp_rw [left_damp F a b S c x u (v _) h,amp] at h₂
  rw [sum_add_distrib,←mul_sum]
  unfold middle
  linarith only [h₁,h₂]

theorem sample_plane {N : ℕ} {h : ℝ} (hb : band F h) (hh : 0<h)
    (he : h*N=2*π) (u v : ℕ → ℕ → ℝ)
    (hu : ∀ i∈range N,∀ j∈range N,u i j∈slot h i)
    (hv : ∀ i∈range N,∀ j∈range N,v i j∈slot h j) :
    h^2*(∑ i∈range N,∑ j∈range N,‖foldSum F a b S c x (u i j) (v i j)‖^2) ≤
      6*total F a b S c x + 3*total F (damp h a) b S c x := by
  let g t := (6*middle F a b S c x t + 3*middle F (damp h a) b S c x t)/h
  have hg : Continuous g := ((continuous_const.mul (middle_cont ..)).add
    (continuous_const.mul (middle_cont ..))).div_const h
  have ht := sum_trace (range N) hh he u
    (fun i j t => foldSum F a b S c x t (v i j))
    (fun i j t => foldSum F (slope a) b S c x t (v i j)) g hu
    (fun i _ j _ t _ => left_deriv F a b S c x t (v i j))
    (fun i _ j _ => (left_cont F (slope a) b S c x (v i j)).continuousOn)
    hg.continuousOn (fun i hi t _ => sample_line a b S c x hb hh he t (v i) (hv i hi))
  have h₁ := middle_cont F a b S c x
  have h₂ := middle_cont F (damp h a) b S c x
  unfold g at ht
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add
    ((h₁.intervalIntegrable ..).const_mul 6) ((h₂.intervalIntegrable ..).const_mul 3),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at ht
  rw [sq,mul_assoc,mul_comm h (h*_)]
  exact (le_div_iff₀ hh).mp ht

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Speed
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

def vel (z : ℝ) (j : ℕ) := (j:ℝ)/(1+z*j)
def twist (c : ℕ → ℂ) (w z : ℝ) (j : ℕ) := c j * ((w:ℂ)*(vel z j:ℂ))

theorem vel_cont (j : ℕ) {Z : ℝ} : ContinuousOn (fun z => vel z j) (Set.Icc 0 Z) := by
  have hf : Continuous (fun z : ℝ => 1+z*j) := continuous_const.add (continuous_id.mul continuous_const)
  exact (continuousOn_const (c:=(j:ℝ))).div hf.continuousOn fun z hz =>
    ne_of_gt (by have := hz.1;positivity)

theorem twist_bound {δ h z : ℝ} {c : ℕ → ℂ} {j : ℕ} (hc : ‖c j‖≤1)
    (hz : 0≤z) (hp : 0<h) (hd : 0<δ) (hj : δ*j≤h) :
    ‖twist c (δ/h) z j‖ ≤ 1 := by
  have h₀ : 0≤vel z j := by unfold vel;positivity
  have ht : vel z j ≤ j := div_le_self (Nat.cast_nonneg _)
    (le_add_of_nonneg_right (mul_nonneg hz (Nat.cast_nonneg _)))
  rw [twist,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos (div_pos hd hp),abs_of_nonneg h₀]
  apply (mul_le_mul hc (mul_le_mul_of_nonneg_left ht (div_pos hd hp).le) (by positivity)
    zero_le_one).trans
  rw [one_mul,div_mul_eq_mul_div]
  exact (div_le_iff₀ hp).mpr (by rwa [one_mul])

theorem move_d {z : ℝ} (hz : 0≤z) (j : ℕ) :
    HasDerivAt (fun t => move t j) (vel z j) z := by
  have hx : HasDerivAt (fun t : ℝ => 1+t*j) (j:ℝ) z := by
    simpa using (((hasDerivAt_id' z).mul_const (j:ℝ)).const_add 1)
  exact hx.log (by positivity)

theorem shifted_deriv (F : Finset ℤ) (a : ℤ → ℂ) (u : ℝ) (j : ℕ) {z : ℝ} (hz : 0≤z) :
    HasDerivAt (fun t => poly F a (u+move t j))
      ((vel z j:ℂ)*poly F (slope a) (u+move z j)) z := by
  have he := (poly_deriv F a (u+move z j)).scomp z ((move_d hz j).const_add u)
  rw [←Complex.real_smul]
  exact he

def grad (F : Finset ℤ) (a b : ℤ → ℂ) (S : Finset ℕ) (c : ℕ → ℂ)
    (z u v : ℝ) :=
  foldSum F (slope a) b S (twist c 1 z) (move z) u v +
    foldSum F a (slope b) S (twist c 1 z) (move z) u v

theorem grad_eq (F : Finset ℤ) (a b : ℤ → ℂ) (S : Finset ℕ) (c : ℕ → ℂ)
    (u v : ℝ) {z : ℝ} (hz : 0≤z) :
    HasDerivAt (fun t => foldSum F a b S c (move t) u v) (grad F a b S c z u v) z := by
  unfold grad foldSum
  rw [←sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro j _
  have he := (((shifted_deriv F a u j hz).mul (shifted_deriv F b v j hz).star).const_mul (c j))
  convert he using 1
  · rfl
  simp only [term,twist,Complex.star_def,map_mul,Complex.conj_ofReal,
    Complex.ofReal_one]
  ring

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.GradBound
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

variable (F : Finset ℤ) (a b : ℤ → ℂ) (S : Finset ℕ) (c : ℕ → ℂ)

theorem twist_cont {Z : ℝ} (hZ : 0≤Z) (u v : ℝ) :
    ContinuousOn (fun z => foldSum F a b S (twist c 1 z) (move z) u v) (Set.Icc 0 Z) := by
  unfold foldSum
  apply continuousOn_finsetSum
  intro j _
  have hm := move_cont hZ j
  rw [Set.uIcc_of_le hZ] at hm
  have ht : ContinuousOn (fun z => twist c 1 z j) (Set.Icc 0 Z) :=
    continuousOn_const.mul (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (vel_cont j)))
  exact ht.mul (((poly_cont F a).comp_continuousOn (continuousOn_const.add hm)).mul
    (((poly_cont F b).comp_continuousOn (continuousOn_const.add hm)).star))

theorem grad_cont {Z : ℝ} (hZ : 0≤Z) (u v : ℝ) :
    ContinuousOn (fun z => grad F a b S c z u v) (Set.Icc 0 Z) :=
  (twist_cont F (slope a) b S c hZ u v).add (twist_cont F a (slope b) S c hZ u v)

theorem grad_scaled {h : ℝ} (hh : 0<h) (δ z u v : ℝ) :
    (δ:ℂ)*grad F a b S c z u v =
      foldSum F (damp h a) b S (twist c (δ/h) z) (move z) u v +
      foldSum F a (damp h b) S (twist c (δ/h) z) (move z) u v := by
  have hp : (h:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hh.ne'
  unfold grad foldSum
  rw [mul_add,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  simp only [term,twist,poly_damp,Complex.ofReal_div,Complex.ofReal_one,map_mul,Complex.conj_ofReal]
  field_simp

theorem grad_bound {h : ℝ} (hh : 0<h) (δ z u v : ℝ) :
    δ^2*‖grad F a b S c z u v‖^2 ≤
      2*‖foldSum F (damp h a) b S (twist c (δ/h) z) (move z) u v‖^2 +
      2*‖foldSum F a (damp h b) S (twist c (δ/h) z) (move z) u v‖^2 := by
  rw [←amp,grad_scaled F a b S c hh]
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2)
    ((show ∀ x y : ℝ,(x+y)^2 ≤ 2*x^2+2*y^2 by intro x y;nlinarith [sq_nonneg (x-y)]) _ _)

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Sheets
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

abbrev square (N : ℕ) := range N ×ˢ range N

def Sheet (N : ℕ) (h : ℝ) (u v : ℕ×ℕ → ℝ) :=
  ∀ p∈square N,u p∈slot h p.1 ∧ v p∈slot h p.2

structure Budget (F : Finset ℤ) (A L : ℝ) (a : ℤ → ℂ) : Prop where
  l2 : mass F a≤A
  max : ∀ n∈F,‖a n‖≤L

variable {F : Finset ℤ} {N : ℕ} {h : ℝ} {a b : ℤ → ℂ} {A L : ℝ}

theorem Budget.damp_ok (ha : Budget F A L a) (hw : band F h) (hh : 0<h) :
    Budget F A L (damp h a) :=
  ⟨(band_mass hw hh a).trans ha.l2,fun i hi => (band_le hw hh a i hi).trans (ha.max i hi)⟩

theorem uniform_plane {J : ℕ} {S : Finset ℕ} {Z : ℝ}
    (hZ : 0≤Z) (hS : ∀ n∈S,n≤J) (hz : ∀ n∈S,Z*n≤1)
    (hw : band F h) (hh : 0<h) (he : h*N=2*π)
    (ha : Budget F A L a) (hb : Budget F A L b) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 Z) ∧
      (∀ (z : ℝ) (u v : ℕ×ℕ → ℝ), Sheet N h u v →
        ∀ c : ℕ → ℂ, (∀ n∈S,‖c n‖≤1) →
        h^2*(∑ p∈square N,‖foldSum F a b S c (move z) (u p) (v p)‖^2) ≤ g z) ∧
      (∫ z in (0:ℝ)..Z,g z) ≤ 9*cost S J Z A L := by
  obtain ⟨g₁,hc₁,h₁,hg₁⟩ := mean_square hZ hS hz ha.l2 hb.l2 ha.max hb.max
  have hd := ha.damp_ok hw hh
  obtain ⟨g₂,hc₂,h₂,hg₂⟩ := mean_square hZ hS hz hd.l2 hb.l2 hd.max hb.max
  refine ⟨fun z => 6*g₁ z+3*g₂ z,?_,?_,?_⟩
  · rw [←Set.uIcc_of_le hZ]
    exact (continuousOn_const.mul hc₁).add (continuousOn_const.mul hc₂)
  · intro z u v hu c hc
    unfold square
    rw [sum_product]
    apply (sample_plane a b S c (move z) hw hh he (fun i j => u (i,j)) (fun i j => v (i,j))
      (fun _ hi _ hj => (hu _ (mem_product.mpr ⟨hi,hj⟩)).1)
      (fun _ hi _ hj => (hu _ (mem_product.mpr ⟨hi,hj⟩)).2)).trans
    linarith only [h₁ z c hc,h₂ z c hc]
  · rw [intervalIntegral.integral_add (hc₁.intervalIntegrable.const_mul 6)
      (hc₂.intervalIntegrable.const_mul 3),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    linarith only [hg₁,hg₂]

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TraceVolume
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

variable {F : Finset ℤ} {a b : ℤ → ℂ} {S : Finset ℕ} {N : ℕ}

theorem sum_grad {c : ℕ → ℂ} {u v : ℕ×ℕ → ℝ} {δ h z : ℝ}
    {g₀ g₁ g₂ : ℝ}
    (hh : 0<h)
    (h₀ : h^2*(∑ p∈square N,‖foldSum F a b S c (move z) (u p) (v p)‖^2) ≤ g₀)
    (h₁ : h^2*(∑ p∈square N,
      ‖foldSum F (damp h a) b S (twist c (δ/h) z) (move z) (u p) (v p)‖^2) ≤ g₁)
    (h₂ : h^2*(∑ p∈square N,
      ‖foldSum F a (damp h b) S (twist c (δ/h) z) (move z) (u p) (v p)‖^2) ≤ g₂) :
    (∑ p∈square N, (2*‖foldSum F a b S c (move z) (u p) (v p)‖^2+
      δ^2*‖grad F a b S c z (u p) (v p)‖^2)) ≤ (2*g₀+2*g₁+2*g₂)/h^2 := by
  rw [le_div_iff₀ (by positivity)]
  have hg := mul_le_mul_of_nonneg_right (sum_le_sum (s:=square N)
    (fun p _ => grad_bound F a b S c hh δ z (u p) (v p))) (sq_nonneg h)
  rw [sum_add_distrib,←mul_sum _ _ 2,←mul_sum _ _ 2] at hg
  rw [sum_add_distrib,←mul_sum _ _ 2]
  linarith only [hg,h₀,h₁,h₂]

theorem lattice {J : ℕ} {A L Z h δ : ℝ} {c : ℕ → ℂ}
    {u v w : ℕ → ℕ×ℕ → ℝ}
    (hZ : 0≤Z) (hS : ∀ n∈S,n≤J) (hz : ∀ n∈S,Z*n≤1)
    (hw : band F h) (hh : 0<h) (he : h*N=2*π)
    (hd : 0<δ) (he' : δ*N=Z) (hj : ∀ j∈S,δ*j≤h)
    (ha : Budget F A L a) (hb : Budget F A L b)
    (hc : ∀ j∈S,‖c j‖≤1)
    (hu : ∀ i∈range N, Sheet N h (u i) (v i))
    (hv : ∀ i∈range N,∀ p∈square N, w i p∈slot δ i) :
    δ*h^2*(∑ i∈range N,∑ p∈square N,‖foldSum F a b S c (move (w i p)) (u i p) (v i p)‖^2)
      ≤ 54*cost S J Z A L := by
  obtain ⟨g₀,hc₀,h₀,hg₀⟩ := uniform_plane hZ hS hz hw hh he ha hb
  obtain ⟨g₁,hc₁,h₁,hg₁⟩ := uniform_plane hZ hS hz hw hh he (ha.damp_ok hw hh) hb
  obtain ⟨g₂,hc₂,h₂,hg₂⟩ := uniform_plane hZ hS hz hw hh he ha (hb.damp_ok hw hh)
  let g := fun z => (2*g₀ z+2*g₁ z+2*g₂ z)/h^2
  have hsi (i) (hi : i∈range N) := slots hd he' hi
  have hcont : ContinuousOn g (Set.Icc 0 Z) :=
    (((continuousOn_const.mul hc₀).add (continuousOn_const.mul hc₁)).add
      (continuousOn_const.mul hc₂)).div_const _
  have ht := sum_trace (square N) hd he' w
    (fun i p t => foldSum F a b S c (move t) (u i p) (v i p))
    (fun i p t => grad F a b S c t (u i p) (v i p)) g hv
    (fun i hi p _ _ h => grad_eq F a b S c (u i p) (v i p) (hsi i hi h).1)
    (fun i hi p _ => (grad_cont F a b S c hZ (u i p) (v i p)).mono (hsi i hi)) hcont
    (fun i hi t h => by
      have hw' (j) (hj' : j∈S) := twist_bound (hc j hj') (hsi i hi h).1 hh hd (hj j hj')
      exact sum_grad hh (h₀ t _ _ (hu i hi) c hc) (h₁ t _ _ (hu i hi) _ hw')
        (h₂ t _ _ (hu i hi) _ hw'))
  rw [←Set.uIcc_of_le hZ] at hc₀ hc₁ hc₂
  have i₀ := (hc₀.intervalIntegrable (μ:=volume)).const_mul 2
  have i₁ := (hc₁.intervalIntegrable (μ:=volume)).const_mul 2
  have i₂ := (hc₂.intervalIntegrable (μ:=volume)).const_mul 2
  unfold g at ht
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add (i₀.add i₁) i₂,
    intervalIntegral.integral_add i₀ i₁,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at ht
  have hee := (le_div_iff₀ (by positivity : 0<h^2)).mp ht
  linarith only [hee,hg₀,hg₁,hg₂]

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Weights
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open ChenMoving.Box

theorem compress {α β Ω : Type*} [DecidableEq β] (U : Finset α) (B : Finset β)
    (f : α → β) (P : β → Ω → Prop) (s : α → Ω) (g : Ω → ℝ) {V C : ℝ}
    (hv : 0 ≤ V) (hg : ∀ p,0 ≤ g p) (hi : ∀ y,∃ p,P y p)
    (hf : ∀ x∈U, f x∈B) (hs : ∀ x∈U,P (f x) (s x))
    (h : ∀ w : β → Ω, (∀ y∈B,P y (w y)) → V*(∑ y∈B,g (w y)^2) ≤ C) :
    V*(∑ x∈U,g (s x))^2 ≤ (pairs U f).card*C := by
  have ex (y : β) : ∃ p,P y p ∧ ∀ x∈U.filter (f · = y),g (s x)≤g p := by
    by_cases he : (U.filter (f · = y)).Nonempty
    · obtain ⟨x,hx,hm⟩ := exists_max_image _ (fun x => g (s x)) he
      obtain ⟨hu,rfl⟩ := mem_filter.mp hx
      exact ⟨s x,hs x hu,hm⟩
    · obtain ⟨p,hp⟩ := hi y
      exact ⟨p,hp,fun x hx => (he ⟨x,hx⟩).elim⟩
  choose w hw hmax using ex
  let n := fun y => ((U.filter (f · = y)).card:ℝ)
  have hd : (∑ x∈U,g (s x)) ≤ ∑ y∈B,n y * g (w y) := by
    rw [←sum_fiberwise_of_maps_to hf]
    refine sum_le_sum (fun y _ => (sum_le_sum (hmax y)).trans_eq ?_)
    simp [n]
  have hc : ((pairs U f).card:ℝ) = ∑ y∈B,n y^2 := by
    rw [count_pairs U f B hf]
    simp [n]
  apply (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀
    (sum_nonneg (fun _ _ => hg _)) hd 2).trans
    (sum_mul_sq_le_sq_mul_sq B n (fun y => g (w y)))) hv).trans
  rw [←hc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h w (fun y _ => hw y)) (by positivity)

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Sampling
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open ChenMoving.Box

abbrev Index := ℕ × ℕ × ℕ
abbrev Point := ℝ × ℝ × ℝ

def Cell (δ h : ℝ) (i : Index) (p : Point) :=
  p.1∈slot δ i.1 ∧ p.2.1∈slot h i.2.1 ∧ p.2.2∈slot h i.2.2

def eval (F : Finset ℤ) (a b : ℤ → ℂ) (S : Finset ℕ) (c : ℕ → ℂ) (p : Point) :=
  foldSum F a b S c (move p.1) p.2.1 p.2.2

theorem low {h : ℝ} (hh : 0<h) (n : ℕ) : h*n ∈ slot h n :=
  ⟨le_rfl,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ n)) hh.le⟩

theorem sample_box {α : Type*} (U : Finset α) (s : α → Point) (f : α → Index)
    {F : Finset ℤ} {a b : ℤ → ℂ} {S : Finset ℕ} {N J : ℕ} {A L Z h δ : ℝ} {c : ℕ → ℂ}
    (hZ : 0≤Z) (hS : ∀ n∈S,n≤J) (hz : ∀ n∈S,Z*n≤1)
    (hw : band F h) (hh : 0<h) (he : h*N=2*π)
    (hd : 0<δ) (he' : δ*N=Z) (hj : ∀ j∈S,δ*j≤h)
    (ha : Budget F A L a) (hb : Budget F A L b) (hc : ∀ j∈S,‖c j‖≤1)
    (hf : ∀ x∈U, f x∈range N ×ˢ square N)
    (hs : ∀ x∈U,Cell δ h (f x) (s x)) :
    δ*h^2*(∑ x∈U,‖eval F a b S c (s x)‖)^2 ≤
      (pairs U f).card*(54*cost S J Z A L) := by
  refine compress U (range N ×ˢ square N) f (Cell δ h) s (fun p => ‖eval F a b S c p‖) (V:=δ*h^2) (C:=54*cost S J Z A L) (by positivity) (fun _ => norm_nonneg _)
    (fun i => ⟨(δ*i.1,h*i.2.1,h*i.2.2),low hd _,low hh _,low hh _⟩)
    hf hs (fun w hp => ?_)
  rw [sum_product]
  exact lattice (u:=fun i p => (w (i,p)).2.1) (v:=fun i p => (w (i,p)).2.2)
    (w:=fun i p => (w (i,p)).1) hZ hS hz hw hh he hd he' hj ha hb hc
    (fun i hi p hu => (hp _ (mem_product.mpr ⟨hi,hu⟩)).2)
    (fun i hi p hu => (hp _ (mem_product.mpr ⟨hi,hu⟩)).1)

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Tile
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

def tile (δ h : ℝ) (p : Point) : Index := (⌊p.1/δ⌋₊,⌊p.2.1/h⌋₊,⌊p.2.2/h⌋₊)

theorem floor_mem {x h : ℝ} (hx : 0≤x) (hh : 0<h) : x∈slot h ⌊x/h⌋₊ := by
  unfold slot
  rw [Set.mem_Icc,mul_comm h,mul_comm h,←le_div_iff₀ hh,←div_le_iff₀ hh]
  push_cast
  exact ⟨Nat.floor_le (by positivity),(Nat.lt_floor_add_one _).le⟩

theorem floor_range {x h : ℝ} {N : ℕ} (hx : 0≤x) (hh : 0<h) (he : x<h*N) :
    ⌊x/h⌋₊∈range N := by
  rw [mem_range,Nat.floor_lt (by positivity),div_lt_iff₀ hh,mul_comm]
  exact he

def InBox (Z : ℝ) (p : Point) :=
  p.1 ∈ Set.Ico 0 Z ∧ p.2.1 ∈ Set.Ico 0 (2*π) ∧ p.2.2 ∈ Set.Ico 0 (2*π)

theorem tile_ok {h δ Z : ℝ} {p : Point} {N : ℕ}
    (hh : 0<h) (he : h*N=2*π) (hd : 0<δ) (he' : δ*N=Z) (hp : InBox Z p) :
    tile δ h p ∈ range N ×ˢ square N ∧ Cell δ h (tile δ h p) p := by
  exact ⟨mem_product.mpr ⟨floor_range hp.1.1 hd (hp.1.2.trans_eq he'.symm),
    mem_product.mpr ⟨floor_range hp.2.1.1 hh (hp.2.1.2.trans_eq he.symm),
      floor_range hp.2.2.1 hh (hp.2.2.2.trans_eq he.symm)⟩⟩,
    floor_mem hp.1.1 hd, floor_mem hp.2.1.1 hh, floor_mem hp.2.2.1 hh⟩

theorem slot_dist {x y h : ℝ} {i : ℕ} (hx : x∈slot h i) (hy : y∈slot h i) : |x-y| ≤ h := by
  simp only [slot,Set.mem_Icc,Nat.cast_add,Nat.cast_one] at hx hy
  rw [abs_le]
  constructor <;> linarith

theorem cell_dist {h δ : ℝ} {p q : Point} {i : Index}
    (hp : Cell δ h i p) (hq : Cell δ h i q) :
    |p.1-q.1|≤δ ∧ |p.2.1-q.2.1|≤h ∧ |p.2.2-q.2.2|≤h :=
  ⟨slot_dist hp.1 hq.1,slot_dist hp.2.1 hq.2.1,slot_dist hp.2.2 hq.2.2⟩

end ChenMoving.Mellin
end
end
