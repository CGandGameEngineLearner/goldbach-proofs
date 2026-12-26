import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U09
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger010 for the common LinnikFiveUnconditional environment.

/- RowMove -/
section
/- Adapted from the ShiftAverage proofs in Conjectures.Goldbach.
   BlueLinnikSubpowerTripleVariance. Only the indicated self-contained
   arguments are used. The full package also imports the binary arc proof. -/

/- ShiftWeightDefs -/
section

/-! The smoothed interval correlation and its complete-period counterpart. -/

noncomputable section
open MeasureTheory Finset GBLin.ShiftSel
open scoped SchwartzMap
namespace GBLin.RowWeight

structure Window (w : 𝓢(ℝ,ℂ)) (L : ℝ) : Prop where
  size : 1 ≤ L
  support : ∀ x, w x ≠ 0 → |x| ≤ 2
  real : ∀ x, ((w x).re:ℂ) = w x
  nn : ∀ x, 0 ≤ (w x).re
  le : ∀ x, (w x).re ≤ 1
  one : ∀ x, |x| ≤ 1 → (w x).re = 1
  lip : ∀ x y, |(w x).re - (w y).re| ≤ L*|x-y|

def pair (w : 𝓢(ℝ,ℂ)) (X : ℕ) (f g : ℤ → ℝ) (a b : ℤ) : ℝ :=
  ∑ n ∈ Icc (-2*(X:ℤ)) (2*X), (w ((n:ℝ)/X)).re * f (n+a) * g (n+b)

def bulk (X : ℕ) (f : ℤ → ℝ) : ℝ :=
  ∑ n ∈ Icc (-5*(X:ℤ)) (5*X), (f n)^2

def crt (T : ℕ) (f g : ℤ → ℝ) (a b : ℤ) : ℝ :=
  (∑ j ∈ range T, f ((j:ℤ)+a) * g ((j:ℤ)+b)) / (T:ℝ)

def mass (w : 𝓢(ℝ,ℂ)) : ℝ := (∫ t : ℝ, w t).re


end GBLin.RowWeight

end

end

/- ShiftWeightCast -/
section

/-! Passing from the smooth complex estimate to a finite real weighted sum.
The support truncation is as in ShiftSelLift. -/

noncomputable section
open MeasureTheory Finset GBLin.ShiftSel
open scoped SchwartzMap
namespace GBLin.RowWeight

theorem mass_nonneg {w : 𝓢(ℝ,ℂ)} {L : ℝ} (hw : Window w L) : 0 ≤ mass w := by
  have h : (∫ x, (w x).re) = mass w := integral_re w.integrable
  rw [← h]
  exact integral_nonneg hw.nn

theorem pair_cast {w : 𝓢(ℝ,ℂ)} {L : ℝ} {X : ℕ}
    (hw : Window w L) (hx : 1 ≤ X) (f g : ℤ → ℝ) (h : ℤ) (S : ℝ) :
    |pair w X f g 0 h - (X:ℝ)*mass w*S| ≤
    ‖(∑' n : ℤ, w ((n:ℝ)/X) * (f n:ℂ) * g (n+h)) -
      (X:ℂ) * (∫ t : ℝ, w t) * (S:ℂ)‖ := by
  let s := Icc (-2*(X:ℤ)) (2*X)
  have hw' (n : ℤ) (hn : n ∉ s) : w ((n:ℝ)/X) = 0 := by
    by_contra hne
    have hp : 0 < (X:ℝ) := by positivity
    have hb := hw.support _ hne
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp] at hb
    have hbn : |n| ≤ 2*(X:ℤ) := by exact_mod_cast hb
    have h' := abs_le.mp hbn
    exact hn (mem_Icc.mpr ⟨by rw [neg_mul]; exact h'.1, h'.2⟩)
  rw [tsum_eq_sum (s := s) (fun n hn => by rw [hw' n hn, zero_mul, zero_mul])]
  refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
  simp only [pair, mass, s, add_zero, Complex.sub_re, Complex.re_sum,
    Complex.mul_re,Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
    Complex.natCast_im,zero_mul,mul_zero,sub_zero]

end GBLin.RowWeight

end

end

/- ShiftWeightMove -/
section

/-!
Real smooth cutoff and translation of a weighted pair. The derivative
seminorm argument follows ShiftSumDecay, and the compact-support
conversion follows ShiftDispFourier.
-/

noncomputable section
namespace GBLin.RowWeight
open Finset
open scoped ContDiff SchwartzMap

theorem window_exists : ∃ (w : 𝓢(ℝ, ℂ)) (L : ℝ), Window w L := by
  let φ : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  have hc : HasCompactSupport (fun x => (φ x:ℂ)) := φ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hs : ContDiff ℝ ∞ (fun x => (φ x:ℂ)) := Complex.ofRealCLM.contDiff.comp φ.contDiff
  let w : 𝓢(ℝ, ℂ) := hc.toSchwartzMap hs
  let D := SchwartzMap.seminorm ℝ 0 1 w
  have hD (x : ℝ) : ‖deriv w x‖ ≤ D := by
    simpa only [pow_zero,one_mul,iteratedDeriv_one] using
      SchwartzMap.le_seminorm' ℝ 0 1 w x
  refine ⟨w,max 1 D,le_max_left _ _,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    by_contra! hh
    have hd : φ.rOut ≤ dist x 0 := by
      rw [dist_zero_right,Real.norm_eq_abs]
      exact hh.le
    exact hx (by change (φ x:ℂ) = 0; rw [φ.zero_of_le_dist hd,Complex.ofReal_zero])
  · exact fun x => rfl
  · exact fun x => φ.nonneg' x
  · exact fun _ => φ.le_one
  · intro x hx
    exact φ.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]; exact hx)
  · intro x y
    have hxy : ‖w x - w y‖ ≤ D * |x-y| := by
      rw [← Real.norm_eq_abs]
      exact (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun z _ => w.differentiable z) (fun z _ => hD z) (Set.mem_univ y) (Set.mem_univ x)
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hxy.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))

private def extended (X : ℕ) := Icc (-3*(X:ℤ)) (3*X)

private theorem pair_extend {w : 𝓢(ℝ, ℂ)} {L : ℝ} {X : ℕ} {a : ℤ}
    (hw : Window w L) (hx : 1 ≤ X) (ha : a.natAbs ≤ X)
    (f g : ℤ → ℝ) (b : ℤ) :
    pair w X f g a b =
      ∑ n ∈ extended X, (w (((n-a:ℤ):ℝ)/X)).re * f n * g (n+(b-a)) := by
  let U := Icc (-2*(X:ℤ)) (2*X)
  let V := U.image (fun n => n+a)
  let F (n : ℤ) := (w (((n-a:ℤ):ℝ)/X)).re * f n * g (n+(b-a))
  have hv : V ⊆ extended X := by
    intro n hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    obtain ⟨hl,hr⟩ := mem_Icc.mp hk
    exact mem_Icc.mpr (by omega)
  calc
    _ = ∑ n ∈ V, F n := by
      unfold V
      rw [sum_image (fun _ _ _ _ he => add_right_cancel he)]
      unfold pair
      refine sum_congr rfl fun n _ => ?_
      dsimp only [F]
      rw [add_sub_cancel_right, show n+a+(b-a) = n+b by omega]
    _ = _ := by
      refine sum_subset hv ?_
      intro n _ hn
      have hzero : w (((n-a:ℤ):ℝ)/X) = 0 := by
        by_contra he
        have hbound := hw.support _ he
        rw [abs_div,Nat.abs_cast,div_le_iff₀
          (by exact_mod_cast (show 0 < X from hx)), abs_le] at hbound
        have hl : -2*(X:ℤ) ≤ n-a := by
          rw [neg_mul]
          exact_mod_cast hbound.1
        have hr : n-a ≤ 2*(X:ℤ) := by exact_mod_cast hbound.2
        exact hn (mem_image.mpr ⟨n-a,mem_Icc.mpr ⟨hl,hr⟩,sub_add_cancel n a⟩)
      simp only [F,hzero,Complex.zero_re,zero_mul]

private theorem bulk_shift {X : ℕ} {a : ℤ} (ha : a.natAbs ≤ 2*X) (f : ℤ → ℝ) :
    (∑ n ∈ extended X, f (n+a)^2) ≤ bulk X f := by
  unfold bulk
  refine sum_le_sum_of_injOn (fun n => n+a) (fun _ _ _ _ he => add_right_cancel he) ?_
    (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
  intro n hn
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
  obtain ⟨hl,hr⟩ := mem_Icc.mp hk
  exact mem_Icc.mpr (by omega)

theorem move {w : 𝓢(ℝ, ℂ)} {L : ℝ} {X : ℕ} {a b : ℤ}
    (hw : Window w L) (hx : 1 ≤ X) (ha : a.natAbs ≤ X) (hb : b.natAbs ≤ X)
    (f g : ℤ → ℝ) :
    |pair w X f g a b - pair w X f g 0 (b-a)| ≤
      L * (a.natAbs:ℝ) / X * (bulk X f + bulk X g) := by
  have h0 : (0:ℤ).natAbs ≤ X := by simp
  have hb' : (b-a).natAbs ≤ 2*X := by omega
  have hL : 0 ≤ L := zero_le_one.trans hw.size
  have hp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X from hx)
  let C := L * (a.natAbs:ℝ) / X
  have hC : 0 ≤ C := by unfold C; positivity
  have hl (n : ℤ) :
      |(w (((n-a:ℤ):ℝ)/X)).re - (w ((n:ℝ)/X)).re| ≤ C := by
    apply le_trans (hw.lip _ _)
    rw [← sub_div,Int.cast_sub,sub_right_comm,sub_self,zero_sub,abs_div,
      abs_neg,abs_of_pos hp,← Int.cast_abs,← Nat.cast_natAbs,← mul_div_assoc]
  rw [pair_extend hw hx ha,pair_extend hw hx h0]
  simp only [sub_zero,← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ n ∈ extended X, C * (f n ^ 2 + g (n+(b-a)) ^ 2) := by
      refine sum_le_sum fun n _ => ?_
      rw [← sub_mul,← sub_mul,abs_mul,abs_mul,mul_assoc]
      refine mul_le_mul (hl n) ?_ (by positivity) hC
      nlinarith [sq_nonneg (|f n| - |g (n+(b-a))|),sq_abs (f n),sq_abs (g (n+(b-a)))]
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib]
      have hf := bulk_shift (a := 0) (by simp : (0:ℤ).natAbs ≤ 2*X) f
      simp only [add_zero] at hf
      exact mul_le_mul_of_nonneg_left (add_le_add hf (bulk_shift hb' g)) hC

theorem pair_diag {w : 𝓢(ℝ, ℂ)} {L : ℝ} {X : ℕ} {a : ℤ}
    (hw : Window w L) (hx : 1 ≤ X) (ha : a.natAbs ≤ X) (f : ℤ → ℝ) :
    pair w X f f a a ≤ bulk X f := by
  rw [pair_extend hw hx ha,sub_self]
  have hf := bulk_shift (a := 0) (by simp : (0:ℤ).natAbs ≤ 2*X) f
  refine le_trans (sum_le_sum ?_) hf
  intro n _
  rw [add_zero,mul_assoc,← sq]
  exact mul_le_of_le_one_left (sq_nonneg _) (hw.le _)

end GBLin.RowWeight

end

end

/- ShiftWeightAverage -/
section

/-! Average the correlation inequality over two independent shifts, then
use the unit plateau of the smooth cutoff. A full-period sum is unchanged
by integer translations, including negative ones. -/

noncomputable section
open Finset
open scoped SchwartzMap BigOperators
namespace GBLin.RowWeight

private theorem translate {T : ℕ} {h : ℤ → ℝ} (hh : Function.Periodic h (T:ℤ)) (a : ℤ) :
    ∑ i ∈ range T, h ((i:ℤ)+a) = ∑ i ∈ range T, h (i:ℤ) := by
  have step (z : ℤ) : ∑ i ∈ range T, h ((i:ℤ)+(z+1)) = ∑ i ∈ range T, h ((i:ℤ)+z) := by
    have hs := (sum_range_succ' (fun i : ℕ => h ((i:ℤ)+z)) T).symm.trans
      (sum_range_succ _ _)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero,
      zero_add, add_comm (T:ℤ) z, hh z] at hs
    refine (sum_congr rfl ?_).trans (add_right_cancel hs)
    intro i _
    rw [add_assoc, add_comm (1:ℤ) z]
  induction a using Int.induction_on with
  | zero => simp only [add_zero]
  | succ _ ih => exact (step _).trans ih
  | pred i ih =>
    have h := step (-(i:ℤ)-1)
    rw [sub_add_cancel] at h
    exact h.symm.trans ih

theorem crt_move {T : ℕ} (_hT : 1 ≤ T) {f g : ℤ → ℝ}
    (hf : Function.Periodic f (T:ℤ)) (hg : Function.Periodic g (T:ℤ))
    (a b : ℤ) : crt T f g a b = crt T f g 0 (b-a) := by
  have hp : Function.Periodic (fun n => f n * g (n+(b-a))) (T:ℤ) := by
    intro n
    dsimp only
    rw [hf n, add_right_comm n (T:ℤ) (b-a), hg (n+(b-a))]
  unfold crt
  simp only [add_zero]
  congr 1
  simpa only [add_assoc, add_sub_cancel] using translate hp a

end GBLin.RowWeight

end

end

/- ShiftWeightPair -/
section

/-! An abstract pair estimate for the difference of two functions. The
diagonal is charged only for shifts with equal values. The window-averaging argument follows ShiftWeightAverage. -/

noncomputable section
open Finset
open scoped SchwartzMap BigOperators
namespace GBLin.RowWeight

private theorem pair_sub (w : 𝓢(ℝ,ℂ)) (X : ℕ) (f W : ℤ → ℝ) (a b : ℤ) :
    pair w X (f-W) (f-W) a b =
      pair w X f f a b - pair w X f W a b - pair w X f W b a + pair w X W W a b := by
  unfold pair
  simp only [Pi.sub_apply, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

private theorem crt_sub (T : ℕ) (f W : ℤ → ℝ) (a b : ℤ) :
    crt T (f-W) (f-W) a b =
      crt T f f a b - crt T f W a b - crt T f W b a + crt T W W a b := by
  unfold crt
  simp only [Pi.sub_apply, ← sub_div, ← add_div, ← sum_sub_distrib, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

private theorem bulk_sub (X : ℕ) (f W : ℤ → ℝ) :
    bulk X (f-W) ≤ 2 * (bulk X f + bulk X W) := by
  unfold bulk
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [Pi.sub_apply]
  nlinarith only [sq_nonneg (f n + W n)]

theorem pair_estimate {w : 𝓢(ℝ,ℂ)} {L : ℝ} {X T : ℕ}
    {E B A : ℝ} {f F W : ℤ → ℝ}
    (hw : Window w L) (hx : 1 ≤ X) (ht : 1 ≤ T)
    (he : 0 ≤ E) (ha : 0 ≤ A) (ha' : 2*A ≤ (X:ℝ)^(0.0627:ℝ))
    (hper : Function.Periodic F (T:ℤ)) (hper' : Function.Periodic W (T:ℤ))
    (hb : bulk X f + bulk X W ≤ B)
    (hff : ∀ h : ℤ, h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ) →
      pair w X f f 0 h ≤ (X:ℝ)*mass w*crt T F F 0 h + E)
    (hrest : ∀ h : ℤ, h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ) →
      |pair w X f W 0 h - (X:ℝ)*mass w*crt T F W 0 h| ≤ E ∧
      |pair w X W W 0 h - (X:ℝ)*mass w*crt T W W 0 h| ≤ E)
    (a b : ℤ) (hsa : (a.natAbs:ℝ) ≤ A) (hsb : (b.natAbs:ℝ) ≤ A) :
    pair w X (f-W) (f-W) a b ≤
      (X:ℝ)*mass w*(if a = b then 0 else crt T (F-W) (F-W) a b) + 4*(E + L*A/X*(2*B)) +
      2*B*(if a = b then (1:ℝ) else 0) := by
  have hpos : 0 ≤ L := zero_le_one.trans hw.size
  have hf : 0 ≤ bulk X f := sum_nonneg fun _ _ => sq_nonneg _
  have hW : 0 ≤ bulk X W := sum_nonneg fun _ _ => sq_nonneg _
  have hB := (add_nonneg hf hW).trans hb
  have hAX : A ≤ (X:ℝ) := by
    have hh := ha'.trans (Real.rpow_le_self_of_one_le (by exact_mod_cast hx) (by norm_num))
    linarith only [ha,hh]
  have hax : a.natAbs ≤ X := by exact_mod_cast hsa.trans hAX
  have hbx : b.natAbs ≤ X := by exact_mod_cast hsb.trans hAX
  by_cases hab : a = b
  · subst b
    simp only [↓reduceIte,mul_one,mul_zero,zero_add]
    exact (pair_diag hw hx hax _).trans (((bulk_sub X f W).trans
      (mul_le_mul_of_nonneg_left hb zero_le_two)).trans (le_add_of_nonneg_left (by positivity)))
  have hs : ((b-a).natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ) := by
    have hd : (b-a).natAbs ≤ b.natAbs + a.natAbs := by omega
    exact le_trans (by exact_mod_cast hd : ((b-a).natAbs:ℝ) ≤ b.natAbs + a.natAbs)
      ((add_le_add hsb hsa).trans (by rwa [← two_mul]))
  have ht' : ((a-b).natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ) := by rwa [show (a-b).natAbs = (b-a).natAbs by omega]
  have step {i j : ℤ} (hi : i.natAbs ≤ X) (hj : j.natAbs ≤ X) (hi' : (i.natAbs:ℝ) ≤ A)
      (y z : ℤ → ℝ) (hy : bulk X y + bulk X z ≤ 2*B) :
      |pair w X y z i j - pair w X y z 0 (j-i)| ≤ L*A/X*(2*B) := by
    refine (move hw hx hi hj y z).trans ?_
    have hy' : 0 ≤ bulk X y + bulk X z := by
      exact add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    gcongr
  have u₁ := (abs_le.mp (step hax hbx hsa f f (by linarith only [hb,hW]))).2
  have u₂ := (abs_le.mp (step hax hbx hsa f W (by linarith only [hb,hB]))).1
  have u₃ := (abs_le.mp (step hbx hax hsb f W (by linarith only [hb,hB]))).1
  have u₄ := (abs_le.mp (step hax hbx hsa W W (by linarith only [hb,hf]))).2
  have v₁ := hff (b-a) (sub_ne_zero.mpr (Ne.symm hab)) hs
  have v₂ := (abs_le.mp (hrest (b-a) (sub_ne_zero.mpr (Ne.symm hab)) hs).1).1
  have v₃ := (abs_le.mp (hrest (a-b) (sub_ne_zero.mpr hab) ht').1).1
  have v₄ := (abs_le.mp (hrest (b-a) (sub_ne_zero.mpr (Ne.symm hab)) hs).2).2
  rw [ite_eq_right hab,pair_sub,crt_sub,crt_move ht hper hper,crt_move ht hper hper' a b,
    crt_move ht hper hper' b a,crt_move ht hper' hper',ite_eq_right hab,mul_zero,add_zero]
  linarith only [u₁,u₂,u₃,u₄,v₁,v₂,v₃,v₄]

variable {ι : Type} [Fintype ι]

private theorem pair_avg_cut {w : 𝓢(ℝ,ℂ)} {L : ℝ} {X : ℕ}
    (hw : Window w L) (hx : 1 ≤ X) (a : ι → ℤ) (f : ℤ → ℝ) :
    (∑ n ∈ Icc (1:ℤ) X, (𝔼 i, f (n + a i))^2) ≤
      𝔼 i, 𝔼 j, pair w X f f (a i) (a j) := by
  calc
    _ = ∑ n ∈ Icc (1:ℤ) X, (w ((n:ℝ)/X)).re * (𝔼 i, f (n + a i))^2 := by
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp hn
      have h1 : |(n:ℝ)/X| ≤ 1 := by
        have hp : (0:ℝ) < X := by exact_mod_cast hx
        have hn : (0:ℝ) ≤ n := by exact_mod_cast (show 0 ≤ n from by omega)
        rw [abs_of_nonneg (div_nonneg hn hp.le), div_le_one hp]
        exact_mod_cast hu
      rw [hw.one _ h1, one_mul]
    _ ≤ ∑ n ∈ Icc (-2*(X:ℤ)) (2*X), (w ((n:ℝ)/X)).re * (𝔼 i, f (n + a i))^2 := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => mul_nonneg (hw.nn _) (sq_nonneg _))
      intro n hn
      rw [mem_Icc] at hn ⊢
      omega
    _ = _ := by
      simp only [pair, expect_sum_comm, sq, expect_mul_expect]
      simp only [mul_expect, mul_assoc]

theorem average_le_cut [Nonempty ι] {w : 𝓢(ℝ,ℂ)} {L : ℝ} {X T : ℕ} {C D : ℝ}
    (hw : Window w L) (hx : 1 ≤ X) (_hT : 1 ≤ T)
    (a : ι → ℤ) (f g : ℤ → ℝ)
    (hp : ∀ i j, pair w X f f (a i) (a j) ≤
      (X:ℝ)*mass w*(if a i = a j then 0 else crt T g g (a i) (a j)) + C +
      D*(if a i = a j then (1:ℝ) else 0)) :
    1/(X:ℝ) * (∑ n ∈ Icc (1:ℤ) X, (𝔼 i, f (n + a i))^2) ≤
      mass w * (𝔼 i, 𝔼 j, if a i = a j then 0 else crt T g g (a i) (a j)) +
      C/X + D/X*(𝔼 i, 𝔼 j, if a i = a j then (1:ℝ) else 0) := by
  have h := (pair_avg_cut hw hx a f).trans
    (expect_le_expect fun i _ => expect_le_expect fun j _ => hp i j)
  simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 1/X)).trans_eq ?_
  have hX : (X:ℝ) ≠ 0 := by positivity
  field_simp

end GBLin.RowWeight

end

end

end

/- RowPairs -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology
open scoped SchwartzMap BigOperators
noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}
open GBLin.RowWeight
variable {C E L B A : ℝ} {W : ℤ → ℝ} {T Y : ℕ} {w : 𝓢(ℝ,ℂ)} {d : ℕ} {c : ℤ}

lemma cast_gap (hw : Window w L) (hx : 1 ≤ X) (T : ℕ) (F G : ℤ → ℝ) (h : ℤ) :
    |pair w X F G 0 h - (X:ℝ)*RowWeight.mass w*crt T F G 0 h| ≤ ‖gap w X T h F G‖ := by
  refine (pair_cast hw hx F G h (crt T F G 0 h)).trans_eq ?_
  simp only [gap,crt,add_zero]

lemma bridge {x y z : ℝ} (h₁ : |x-y| ≤ E) (h₂ : |y-z| ≤ E) : |x-z| ≤ 2*E :=
  (abs_sub_le _ y _).trans ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)

theorem Ready.pairs (hr : Ready w X T F W E)
    (hw : Window w L) (hx : 1 ≤ X) (ht : 1 ≤ T)
    (he : 0 ≤ E) (ha : 0 ≤ A) (ha' : 2*A ≤ (X:ℝ)^(0.0627:ℝ))
    (hper : Function.Periodic F (T:ℤ)) (hper' : Function.Periodic W (T:ℤ))
    (hb : realBulk X (trim F) + realBulk X W ≤ B)
    (a b : ℤ) (hsa : (a.natAbs:ℝ) ≤ A) (hsb : (b.natAbs:ℝ) ≤ A) :
    pair w X (trim F-W) (trim F-W) a b ≤
      (X:ℝ)*RowWeight.mass w*(if a = b then 0 else crt T (F-W) (F-W) a b) +
      4*(2*E + L*A/X*(2*B)) + 2*B*(if a = b then (1:ℝ) else 0) := by
  refine pair_estimate hw hx ht (by positivity) ha ha' hper hper' hb ?_ ?_ a b hsa hsb
  · intro h h₀ h₁
    obtain ⟨hff,_,_,_,e⟩ := hr h ⟨h₀,h₁⟩
    have h₂ := (abs_le.mp (bridge e ((cast_gap hw hx T F F h).trans hff))).2
    exact sub_le_iff_le_add'.mp h₂
  · intro h h₀ h₁
    obtain ⟨_,hfw,hww,e,_⟩ := hr h ⟨h₀,h₁⟩
    exact ⟨bridge e ((cast_gap hw hx T F W h).trans hfw),
      ((cast_gap hw hx T W W h).trans hww).trans (by linarith)⟩


end
end Linnik2.Skew.Band.Mean

end

/- RowErrors -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

def glitch (E L B : ℝ) (X : ℕ) :=
  4*(2*(E*(X:ℝ)^(0.999999:ℝ)) +
    L*((X:ℝ)^(0.0627:ℝ)/2)/(X:ℝ)*(2*(B*X*log X^18)))/X

theorem fades (E L B : ℝ) :
    Tendsto (glitch E L B) atTop (𝓝 0) := by
  have he := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.000001)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := (isLittleO_log_rpow_rpow_atTop ((18:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 0.9373)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [Function.comp_def,Real.rpow_natCast] at he hh
  have ht := (he.const_mul (8*E)).add (hh.const_mul (4*L*B))
  rw [mul_zero,mul_zero,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with X hx
  have hp : 0 < (X:ℝ) := by positivity
  have h₁ : (X:ℝ)^(0.999999:ℝ) = (X:ℝ)^(-(0.000001:ℝ)) * X := by
    rw [show (0.999999:ℝ) = -0.000001+1 by norm_num,rpow_add hp,rpow_one]
  have h₂ : (X:ℝ)^(0.0627:ℝ) = X/(X:ℝ)^(0.9373:ℝ) := by
    rw [show (0.0627:ℝ) = 1-0.9373 by norm_num,rpow_sub hp,rpow_one]
  dsimp only [glitch]
  rw [h₁,h₂]
  field_simp
  ring


end
end Linnik2.Skew.Band.Mean

end

/- RowLocal -/
section
/- Adapted from the ShiftAverage and LocalSieve proofs in Conjectures.Goldbach.
   BlueLinnikSubpowerTripleVariance. Only the indicated self-contained
   arguments are used. The full package also imports the binary arc proof. -/

/- ShiftLocalDefs -/
section

/-! #2753, `selberg.md` §5, equation (6), first half: definitions for the fixed-local
Fourier coefficient of `GBLin.ShiftSel.Row.F`, and the interface statements of its pieces.

Sets of primes `T ⊆ primesLE R` index the squarefree moduli `q = ∏ T`.
`aloc p n = a_p(n)` satisfies `a_p ^ 2 = alp p + bet p * a_p` with
`alp p = 1/(p-1)` and `bet p = -(p-2)/(p-1)`. The coefficient of `∏_{p ∈ Q} a_p` in
`B(n)^2` is `setCoeff u R Q`: for each prime outside `Q` both sides contain it or not
(common part `t`, weight `∏_{p∈t} alp p`); each prime of `Q` lies on both sides
(set `E`, weight `bet p`), only on the left (set `A`) or only on the right. -/

noncomputable section
open Finset Real GBLin.ShiftDisp
namespace GBLin.ShiftSel.Row

/-- Set weight `U(T) = u((∑_{p ∈ T} log p) / log R)`. -/
def setWt (u : ℝ → ℝ) (R : ℕ) (T : Finset ℕ) : ℝ :=
  u ((∑ p ∈ T, Real.log (p : ℝ)) / Real.log R)

/-- `alp p = 1/(p-1)`: the constant part of `a_p ^ 2`. -/
def alp (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)

/-- `bet p = -(p-2)/(p-1)`: the linear part of `a_p ^ 2`. -/
def bet (p : ℕ) : ℝ := -((p : ℝ) - 2) / ((p : ℝ) - 1)

/-- Abstract coefficient of `∏_{p ∈ Q} a p` in the product of the subset sums
`∑_{T ⊆ P} U T ∏_{p∈T} a p` and `∑_{T ⊆ P} V T ∏_{p∈T} a p`, when `a p ^ 2 = α p + β p * a p`.
Left set `t ∪ E ∪ A`, right set `t ∪ (Q \ A)`. -/
def pairCoeff (P Q : Finset ℕ) (α β : ℕ → ℝ) (U V : Finset ℕ → ℝ) : ℝ :=
  ∑ t ∈ (P \ Q).powerset, ∑ E ∈ Q.powerset, ∑ A ∈ (Q \ E).powerset,
    (∏ p ∈ t, α p) * (∏ p ∈ E, β p) * U (t ∪ E ∪ A) * V (t ∪ (Q \ A))

/-- Coefficient of `∏_{p ∈ Q} aloc p n` in `Bsum u R n ^ 2`. -/
def setCoeff (u : ℝ → ℝ) (R : ℕ) (Q : Finset ℕ) : ℝ :=
  pairCoeff (Nat.primesLE R) Q alp bet (setWt u R) (setWt u R)


/-- (S) Square expansion of a subset sum, given `a p ^ 2 = α p + β p * a p`. -/
def PairExpand : Prop :=
  ∀ (P : Finset ℕ) (a α β : ℕ → ℝ), (∀ p ∈ P, a p ^ 2 = α p + β p * a p) →
    ∀ U V : Finset ℕ → ℝ,
      (∑ T ∈ P.powerset, U T * ∏ p ∈ T, a p) * (∑ T ∈ P.powerset, V T * ∏ p ∈ T, a p) =
        ∑ Q ∈ P.powerset, pairCoeff P Q α β U V * ∏ p ∈ Q, a p

/-- (R1) Ramanujan factorisation for squarefree `q`, including `n = 0`. -/
def RamAll : Prop :=
  ∀ q n : ℕ, Squarefree q →
    (ArithmeticFunction.moebius q : ℝ) * (ramSum q n : ℝ) / (Nat.totient q : ℝ) =
      ∏ p ∈ q.primeFactors, aloc p n

/-- (R2) `Bsum` and `G` as subset sums over the primes `≤ R`. -/
def SetForms : Prop :=
  ∀ (u : ℝ → ℝ) (R : ℕ), 2 ≤ R → (∀ x : ℝ, 1 ≤ x → u x = 0) →
    (∀ n : ℕ, Bsum u R n = ∑ T ∈ (Nat.primesLE R).powerset, setWt u R T * ∏ p ∈ T, aloc p n) ∧
    G u R 2 = ∑ T ∈ (Nat.primesLE R).powerset, (∏ p ∈ T, alp p) * setWt u R T ^ 2

/-- (R3) Reindex the squarefree moduli `q ≤ R ^ 2` by sets of primes `≤ R`. -/
def CoeffReindex : Prop :=
  ∀ (u : ℝ → ℝ) (R : ℕ), 2 ≤ R → (∀ x : ℝ, 1 ≤ x → u x = 0) → ∀ f : Finset ℕ → ℝ,
    ∑ q ∈ (Icc 1 (R ^ 2)).filter Squarefree, setCoeff u R q.primeFactors * f q.primeFactors =
      ∑ Q ∈ (Nat.primesLE R).powerset, setCoeff u R Q * f Q


/-- (P1) Size bound of the abstract coefficient. -/
def PairBound : Prop :=
  ∀ (P Q : Finset ℕ) (α β : ℕ → ℝ), (∀ p ∈ P, 0 ≤ α p) → (∀ p ∈ Q, |β p| ≤ 1) →
    ∀ U V : Finset ℕ → ℝ, (∀ T, |U T| ≤ 1) → (∀ T, |V T| ≤ 1) →
      |pairCoeff P Q α β U V| ≤ 3 ^ Q.card * ∏ p ∈ P, (1 + α p)


end GBLin.ShiftSel.Row

end

end

/- ShiftLocalSquare -/
section

/-! #2753, `selberg.md` §5, equation (6): the square expansion `PairExpand`.

Given `a p ^ 2 = α p + β p * a p` on `P`, the product of the subset sums
`∑_{T ⊆ P} U T ∏_{p ∈ T} a p` and `∑_{T ⊆ P} V T ∏_{p ∈ T} a p` equals
`∑_{Q ⊆ P} pairCoeff P Q α β U V ∏_{p ∈ Q} a p`.

Proof. For `T1, T2 ⊆ P` and `I = T1 ∩ T2`,
`∏_{T1} a * ∏_{T2} a = ∑_{E ⊆ I} ∏_{I \ E} α * ∏_E β * ∏_{(T1 ∪ T2) \ (I \ E)} a`
(`Finset.prod_add` applied to `∏_I a ^ 2 = ∏_I (β a + α)`). The triples `(T1, T2, E)` with
`E ⊆ T1 ∩ T2` correspond to the quadruples `(Q, t, E, A)` of `pairCoeff` by
`t = (T1 ∩ T2) \ E`, `Q = (T1 ∪ T2) \ t`, `A = T1 \ T2`, with inverse `T1 = t ∪ E ∪ A`,
`T2 = t ∪ (Q \ A)`. Both nested sums are flattened to sums over filtered products of
`P.powerset` (`Finset.sum_finset_product'`) and matched by `Finset.sum_nbij'`. -/

namespace GBLin.ShiftSel.Row

/-- Flatten a sum over the subsets of `t c` into a sum over a filtered product. -/
private lemma shiftLocalSquare_flat {γ : Type*} (s : Finset γ) (P : Finset ℕ)
    (t : γ → Finset ℕ) (ht : ∀ c ∈ s, t c ⊆ P) (f : γ → Finset ℕ → ℝ) :
    ∑ c ∈ s, ∑ A ∈ (t c).powerset, f c A =
      ∑ x ∈ (s ×ˢ P.powerset).filter (fun x => x.2 ⊆ t x.1), f x.1 x.2 := by
  refine (Finset.sum_finset_product' _ s (fun c => (t c).powerset) ?_).symm
  intro x
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨⟨h1, h3.trans (ht _ h1)⟩, h3⟩

/-- The left triple sum, flattened. -/
private lemma shiftLocalSquare_flatL (P : Finset ℕ)
    (F : Finset ℕ → Finset ℕ → Finset ℕ → ℝ) :
    ∑ T1 ∈ P.powerset, ∑ T2 ∈ P.powerset, ∑ E ∈ (T1 ∩ T2).powerset, F T1 T2 E =
      ∑ x ∈ ((P.powerset ×ˢ P.powerset) ×ˢ P.powerset).filter
          (fun x => x.2 ⊆ x.1.1 ∩ x.1.2),
        F x.1.1 x.1.2 x.2 := by
  rw [← Finset.sum_product' P.powerset P.powerset
    (fun T1 T2 => ∑ E ∈ (T1 ∩ T2).powerset, F T1 T2 E)]
  exact shiftLocalSquare_flat (P.powerset ×ˢ P.powerset) P (fun z => z.1 ∩ z.2)
    (fun z hz => Finset.inter_subset_left.trans
      (Finset.mem_powerset.mp (Finset.mem_product.mp hz).1)) (fun z E => F z.1 z.2 E)

/-- The right quadruple sum, flattened. -/
private lemma shiftLocalSquare_flatR (P : Finset ℕ)
    (G : Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ) :
    ∑ Q ∈ P.powerset, ∑ t ∈ (P \ Q).powerset, ∑ E ∈ Q.powerset, ∑ A ∈ (Q \ E).powerset,
        G Q t E A =
      ∑ y ∈ ((((((P.powerset ×ˢ P.powerset).filter (fun z => z.2 ⊆ P \ z.1)) ×ˢ
          P.powerset).filter (fun w => w.2 ⊆ w.1.1)) ×ˢ P.powerset).filter
          (fun y => y.2 ⊆ y.1.1.1 \ y.1.2)),
        G y.1.1.1 y.1.1.2 y.1.2 y.2 := by
  rw [shiftLocalSquare_flat P.powerset P (fun Q => P \ Q) (fun _ _ => Finset.sdiff_subset)]
  rw [shiftLocalSquare_flat ((P.powerset ×ˢ P.powerset).filter (fun z => z.2 ⊆ P \ z.1)) P
    (fun z => z.1) (fun z hz => Finset.mem_powerset.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1)]
  rw [shiftLocalSquare_flat ((((P.powerset ×ˢ P.powerset).filter (fun z => z.2 ⊆ P \ z.1)) ×ˢ
    P.powerset).filter (fun w => w.2 ⊆ w.1.1)) P (fun w => w.1.1 \ w.2)
    (fun w hw => Finset.sdiff_subset.trans (Finset.mem_powerset.mp (Finset.mem_product.mp
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hw).1).1).1).1))]

/-- `∏_{T1} a * ∏_{T2} a` expanded over the subsets `E` of `T1 ∩ T2`. -/
private lemma shiftLocalSquare_prodPair (P T1 T2 : Finset ℕ) (a α β : ℕ → ℝ)
    (ha : ∀ p ∈ P, a p ^ 2 = α p + β p * a p) (h1 : T1 ⊆ P) :
    (∏ p ∈ T1, a p) * ∏ p ∈ T2, a p =
      ∑ E ∈ (T1 ∩ T2).powerset, (∏ p ∈ (T1 ∩ T2) \ E, α p) * (∏ p ∈ E, β p) *
        ∏ p ∈ (T1 ∪ T2) \ ((T1 ∩ T2) \ E), a p := by
  have hsq : (∏ p ∈ T1 ∩ T2, a p) * ∏ p ∈ T1 ∩ T2, a p =
      ∏ p ∈ T1 ∩ T2, (β p * a p + α p) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [← pow_two, ha p (h1 (Finset.mem_inter.mp hp).1)]
    ring
  rw [← Finset.prod_union_inter,
    ← Finset.prod_sdiff (Finset.inter_subset_union : T1 ∩ T2 ⊆ T1 ∪ T2),
    mul_assoc, hsq, Finset.prod_add, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun E hE => ?_)
  rw [Finset.mem_powerset] at hE
  have hset : (T1 ∪ T2) \ ((T1 ∩ T2) \ E) = ((T1 ∪ T2) \ (T1 ∩ T2)) ∪ E := by
    ext x
    have hx : x ∈ E → x ∈ T1 ∩ T2 := fun h => hE h
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hx ⊢
    tauto
  rw [hset, Finset.prod_union (Finset.disjoint_of_subset_right hE Finset.sdiff_disjoint),
    Finset.prod_mul_distrib]
  ring

/-- The product of the two subset sums as a triple sum. -/
private lemma shiftLocalSquare_lhs (P : Finset ℕ) (a α β : ℕ → ℝ)
    (ha : ∀ p ∈ P, a p ^ 2 = α p + β p * a p) (U V : Finset ℕ → ℝ) :
    (∑ T ∈ P.powerset, U T * ∏ p ∈ T, a p) * (∑ T ∈ P.powerset, V T * ∏ p ∈ T, a p) =
      ∑ T1 ∈ P.powerset, ∑ T2 ∈ P.powerset, ∑ E ∈ (T1 ∩ T2).powerset,
        U T1 * V T2 * (∏ p ∈ (T1 ∩ T2) \ E, α p) * (∏ p ∈ E, β p) *
          ∏ p ∈ (T1 ∪ T2) \ ((T1 ∩ T2) \ E), a p := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun T1 hT1 => Finset.sum_congr rfl (fun T2 _ => ?_))
  rw [mul_mul_mul_comm, shiftLocalSquare_prodPair P T1 T2 a α β ha (Finset.mem_powerset.mp hT1),
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun E _ => ?_)
  ring

/-- The right side as a quadruple sum. -/
private lemma shiftLocalSquare_rhs (P : Finset ℕ) (a α β : ℕ → ℝ) (U V : Finset ℕ → ℝ) :
    ∑ Q ∈ P.powerset, pairCoeff P Q α β U V * ∏ p ∈ Q, a p =
      ∑ Q ∈ P.powerset, ∑ t ∈ (P \ Q).powerset, ∑ E ∈ Q.powerset, ∑ A ∈ (Q \ E).powerset,
        (∏ p ∈ t, α p) * (∏ p ∈ E, β p) * U (t ∪ E ∪ A) * V (t ∪ (Q \ A)) *
          ∏ p ∈ Q, a p := by
  simp only [pairCoeff, Finset.sum_mul]

private lemma shiftLocalSquare_F6 {T1 T2 E : Finset ℕ} (h3 : E ⊆ T1 ∩ T2) :
    T1 \ T2 ⊆ ((T1 ∪ T2) \ ((T1 ∩ T2) \ E)) \ E := by
  intro x hx
  have e3 : x ∈ E → x ∈ T1 ∩ T2 := fun h => h3 h
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hx e3 ⊢
  tauto

private lemma shiftLocalSquare_B4 {Q E A : Finset ℕ} (t : Finset ℕ) (hE : E ⊆ Q)
    (hA : A ⊆ Q \ E) : E ⊆ (t ∪ E ∪ A) ∩ (t ∪ (Q \ A)) := by
  intro x hx
  have eE : x ∈ Q := hE hx
  have eA : x ∈ A → x ∈ Q \ E := fun h => hA h
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at eA ⊢
  tauto

private lemma shiftLocalSquare_L1 {T1 T2 E : Finset ℕ} (h3 : E ⊆ T1 ∩ T2) :
    (T1 ∩ T2) \ E ∪ E ∪ (T1 \ T2) = T1 := by
  ext x
  have e3 : x ∈ E → x ∈ T1 ∩ T2 := fun h => h3 h
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at e3 ⊢
  tauto

private lemma shiftLocalSquare_L2 {T1 T2 E : Finset ℕ} (h3 : E ⊆ T1 ∩ T2) :
    (T1 ∩ T2) \ E ∪ (((T1 ∪ T2) \ ((T1 ∩ T2) \ E)) \ (T1 \ T2)) = T2 := by
  ext x
  have e3 : x ∈ E → x ∈ T1 ∩ T2 := fun h => h3 h
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at e3 ⊢
  tauto

private lemma shiftLocalSquare_R1 {P Q t E A : Finset ℕ} (ht : t ⊆ P \ Q) (hE : E ⊆ Q)
    (hA : A ⊆ Q \ E) :
    (t ∪ E ∪ A ∪ (t ∪ (Q \ A))) \ (((t ∪ E ∪ A) ∩ (t ∪ (Q \ A))) \ E) = Q := by
  ext x
  have et : x ∈ t → x ∈ P \ Q := fun h => ht h
  have eE : x ∈ E → x ∈ Q := fun h => hE h
  have eA : x ∈ A → x ∈ Q \ E := fun h => hA h
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at et eA ⊢
  tauto

private lemma shiftLocalSquare_R2 {P Q t E A : Finset ℕ} (ht : t ⊆ P \ Q) (hE : E ⊆ Q)
    (hA : A ⊆ Q \ E) : ((t ∪ E ∪ A) ∩ (t ∪ (Q \ A))) \ E = t := by
  ext x
  have et : x ∈ t → x ∈ P \ Q := fun h => ht h
  have eE : x ∈ E → x ∈ Q := fun h => hE h
  have eA : x ∈ A → x ∈ Q \ E := fun h => hA h
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at et eA ⊢
  tauto

private lemma shiftLocalSquare_R3 {P Q t E A : Finset ℕ} (ht : t ⊆ P \ Q) (hE : E ⊆ Q)
    (hA : A ⊆ Q \ E) : (t ∪ E ∪ A) \ (t ∪ (Q \ A)) = A := by
  ext x
  have et : x ∈ t → x ∈ P \ Q := fun h => ht h
  have eE : x ∈ E → x ∈ Q := fun h => hE h
  have eA : x ∈ A → x ∈ Q \ E := fun h => hA h
  simp only [Finset.mem_union, Finset.mem_sdiff] at et eA ⊢
  tauto

/-- (S) Square expansion of a subset sum. -/
theorem pairExpand : PairExpand := by
  intro P a α β ha U V
  rw [shiftLocalSquare_lhs P a α β ha U V, shiftLocalSquare_rhs P a α β U V,
    shiftLocalSquare_flatL P, shiftLocalSquare_flatR P]
  refine Finset.sum_nbij'
    (fun x => ((((x.1.1 ∪ x.1.2) \ ((x.1.1 ∩ x.1.2) \ x.2), (x.1.1 ∩ x.1.2) \ x.2), x.2),
      x.1.1 \ x.1.2))
    (fun y => ((y.1.1.2 ∪ y.1.2 ∪ y.2, y.1.1.2 ∪ (y.1.1.1 \ y.2)), y.1.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨T1, T2⟩, E⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hx ⊢
    obtain ⟨⟨⟨h1, h2⟩, _⟩, h3⟩ := hx
    have hI : (T1 ∩ T2) \ E ⊆ P := Finset.sdiff_subset.trans (Finset.inter_subset_left.trans h1)
    exact ⟨⟨⟨⟨⟨⟨Finset.sdiff_subset.trans (Finset.union_subset h1 h2), hI⟩,
      Finset.subset_sdiff.mpr ⟨hI, Finset.disjoint_sdiff⟩⟩,
      h3.trans (Finset.inter_subset_left.trans h1)⟩,
      Finset.subset_sdiff.mpr ⟨h3.trans Finset.inter_subset_union, Finset.disjoint_sdiff⟩⟩,
      Finset.sdiff_subset.trans h1⟩, shiftLocalSquare_F6 h3⟩
  · rintro ⟨⟨⟨Q, t⟩, E⟩, A⟩ hy
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hy ⊢
    obtain ⟨⟨⟨⟨⟨⟨hQ, _⟩, ht⟩, _⟩, hE⟩, _⟩, hA⟩ := hy
    have htP : t ⊆ P := ht.trans Finset.sdiff_subset
    exact ⟨⟨⟨Finset.union_subset (Finset.union_subset htP (hE.trans hQ))
      (hA.trans (Finset.sdiff_subset.trans hQ)),
      Finset.union_subset htP (Finset.sdiff_subset.trans hQ)⟩, hE.trans hQ⟩,
      shiftLocalSquare_B4 t hE hA⟩
  · rintro ⟨⟨T1, T2⟩, E⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hx
    exact Prod.ext (Prod.ext (shiftLocalSquare_L1 hx.2) (shiftLocalSquare_L2 hx.2)) rfl
  · rintro ⟨⟨⟨Q, t⟩, E⟩, A⟩ hy
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hy
    obtain ⟨⟨⟨⟨⟨⟨_, _⟩, ht⟩, _⟩, hE⟩, _⟩, hA⟩ := hy
    exact Prod.ext (Prod.ext (Prod.ext (shiftLocalSquare_R1 ht hE hA)
      (shiftLocalSquare_R2 ht hE hA)) rfl) (shiftLocalSquare_R3 ht hE hA)
  · rintro ⟨⟨T1, T2⟩, E⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hx
    dsimp only
    rw [shiftLocalSquare_L1 hx.2, shiftLocalSquare_L2 hx.2]
    ring

end GBLin.ShiftSel.Row

end

/- ShiftLocalForms -/
section

/-! #2753, `selberg.md` §5, equation (6), first half: pieces (R1) `RamAll` and
(R2) `SetForms` of the fixed-local Fourier coefficient of `GBLin.ShiftSel.Row.F`.

(R1) For squarefree `q`, `μ(q) c_q(n) / φ(q) = ∏_{p ∣ q} aloc p n`, including `n = 0`.
For `n ≥ 1` this is `GBLin.ShiftDisp.pieceA`. For `n = 0`, `gcd(q, 0) = q`, so
`μ(q) c_q(0) = ∏_{p ∣ q} (1 - p)` and `φ(q) = ∏_{p ∣ q} (p - 1)`, and every factor
is `-1 = aloc p 0`. The `n = 0` case follows the proof of `pieceA` in
`Conjectures/Goldbach/BlueLinnikSubpowerTripleVariance/ShiftDispRam.lean` and reuses
its public lemmas.

(R2) `Bsum` and `G` as subset sums over the primes `≤ R`: two applications of
`GBLin.ShiftDisp.pieceB`
(`Conjectures/Goldbach/BlueLinnikSubpowerTripleVariance/ShiftDispReindex.lean`),
with `g T = ∏_{p ∈ T} aloc p n` and the weight `u`, and with `g T = ∏_{p ∈ T} alp p`
and the weight `u ^ 2`. Off the squarefree `q` both summands vanish, because `μ(q) = 0`. -/

noncomputable section
open Finset Real GBLin.ShiftDisp
namespace GBLin.ShiftSel.Row

/-- (R1) Ramanujan factorisation for squarefree `q`, including `n = 0`. -/
theorem ramAll : RamAll := by
  intro q n hq
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [shiftDispRam_moebius_mul_ramSum hq, Nat.gcd_zero_right,
      shiftDispRam_sum_moebius_mul_self hq.ne_zero, shiftDispRam_totient_of_squarefree hq,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hpne : (p : ℝ) - 1 ≠ 0 := by
      intro h
      linarith
    have ha : aloc p 0 = -1 := by
      simp [aloc]
    rw [ha, show (1 - (p : ℝ)) = -((p : ℝ) - 1) by ring, neg_div, div_self hpne]
  · exact pieceA q n hn hq

/-- The `Bsum` summand in the form used by `pieceB`. -/
private lemma shiftLocalForms_bsum_term (u : ℝ → ℝ) (R n q : ℕ) :
    (ArithmeticFunction.moebius q : ℝ) * (ramSum q n : ℝ) *
        u (Real.log q / Real.log R) / (Nat.totient q : ℝ) =
      if Squarefree q then (∏ p ∈ q.primeFactors, aloc p n) * u (Real.log q / Real.log R)
      else 0 := by
  split_ifs with hq
  · rw [← ramAll q n hq]
    ring
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]
    simp

/-- The `G` summand in the form used by `pieceB`. -/
private lemma shiftLocalForms_g_term (u : ℝ → ℝ) (R q : ℕ) :
    (ArithmeticFunction.moebius q : ℝ) ^ 2 * u (Real.log q / Real.log R) ^ 2 /
        (q.totient : ℝ) =
      if Squarefree q then (∏ p ∈ q.primeFactors, alp p) * u (Real.log q / Real.log R) ^ 2
      else 0 := by
  split_ifs with hq
  · have hmu : (ArithmeticFunction.moebius q : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hq
    have hprod : (∏ p ∈ q.primeFactors, alp p) = 1 / (q.totient : ℝ) := by
      rw [shiftDispRam_totient_of_squarefree hq]
      unfold alp
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
    rw [hmu, hprod]
    ring
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]
    simp

/-- (R2) `Bsum` and `G` as subset sums over the primes `≤ R`. -/
theorem setForms : SetForms := by
  intro u R hR hu
  refine ⟨fun n => ?_, ?_⟩
  · have key : ∑ q ∈ Icc 1 R, (if Squarefree q then
          (∏ p ∈ q.primeFactors, aloc p n) * u (Real.log q / Real.log R) else 0) =
        ∑ T ∈ (Nat.primesLE R).powerset,
          (∏ p ∈ T, aloc p n) * u ((∑ p ∈ T, Real.log p) / Real.log R) :=
      pieceB R hR u hu (fun T => ∏ p ∈ T, aloc p n)
    unfold Bsum
    simp only [shiftLocalForms_bsum_term]
    rw [key]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    unfold setWt
    ring
  · have hu2 : ∀ x : ℝ, 1 ≤ x → (fun y => u y ^ 2) x = 0 := by
      intro x hx
      simp [hu x hx]
    have key : ∑ q ∈ Icc 1 R, (if Squarefree q then
          (∏ p ∈ q.primeFactors, alp p) * u (Real.log q / Real.log R) ^ 2 else 0) =
        ∑ T ∈ (Nat.primesLE R).powerset,
          (∏ p ∈ T, alp p) * u ((∑ p ∈ T, Real.log p) / Real.log R) ^ 2 :=
      pieceB R hR (fun y => u y ^ 2) hu2 (fun T => ∏ p ∈ T, alp p)
    unfold G setWt
    simp only [shiftLocalForms_g_term]
    rw [key]

end GBLin.ShiftSel.Row

end

end

/- ShiftLocalReindex -/
section

/-! #2753, `selberg.md` §5, equation (6), first half, piece (R3): reindex the squarefree
moduli `q ≤ R ^ 2` by the sets of primes `≤ R` (`GBLin.ShiftSel.Row.CoeffReindex`).

A nonzero `setCoeff u R Q` has a nonzero summand, so both set weights
`setWt u R (t ∪ E ∪ A)` and `setWt u R (t ∪ (Q \ A))` are nonzero. Since `u = 0` on
`[1, ∞)`, each of the two sets has product `< R`; the two sets cover `Q`, hence every prime of
`Q` is `< R` and `∏ p ∈ Q, p < R ^ 2`. The map `q ↦ q.primeFactors` (inverse `T ↦ ∏ p ∈ T, p`)
then matches the nonzero terms of the two sums (`Finset.sum_bij_ne_zero`).

Adapted from the proof of `GBLin.ShiftDisp.pieceB` in
`Conjectures/Goldbach/BlueLinnikSubpowerTripleVariance/ShiftDispReindex.lean`, whose lemmas
`shiftDispReindex_squarefree_prod` and `shiftDispReindex_log_prod` are used here. -/

noncomputable section
open Finset Real GBLin.ShiftDisp
namespace GBLin.ShiftSel.Row

/-- A set of primes with nonzero set weight has product `< R`. -/
lemma shiftLocalReindex_wt_lt {u : ℝ → ℝ} {R : ℕ} (hR : 2 ≤ R)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime)
    (h : setWt u R T ≠ 0) : ∏ p ∈ T, p < R := by
  by_contra hge
  rw [not_lt] at hge
  apply h
  have hR1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 1 < R)
  have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos hR1
  have hle : Real.log (R : ℝ) ≤ ∑ p ∈ T, Real.log (p : ℝ) := by
    rw [← shiftDispReindex_log_prod hT]
    exact Real.log_le_log (by linarith) (by exact_mod_cast hge)
  unfold setWt
  exact hu _ ((one_le_div₀ hlogR).mpr hle)

/-- An element of a set of primes is at most the product of the set. -/
lemma shiftLocalReindex_le_prod {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) {p : ℕ}
    (hp : p ∈ T) : p ≤ ∏ q ∈ T, q :=
  Nat.le_of_dvd (Finset.prod_pos fun q hq => (hT q hq).pos)
    (Finset.dvd_prod_of_mem (fun q => q) hp)

/-- Support of `setCoeff`: for a set `Q` of primes, `setCoeff u R Q ≠ 0` forces
`Q ⊆ primesLE R` and `∏ p ∈ Q, p ≤ R ^ 2`. -/
lemma shiftLocalReindex_support {u : ℝ → ℝ} {R : ℕ} (hR : 2 ≤ R)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime)
    (h : setCoeff u R Q ≠ 0) : Q ⊆ Nat.primesLE R ∧ ∏ p ∈ Q, p ≤ R ^ 2 := by
  unfold setCoeff pairCoeff at h
  obtain ⟨t, ht, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨E, hE, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨A, hA, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.mem_powerset] at ht hE hA
  have h1 : setWt u R (t ∪ E ∪ A) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have h2 : setWt u R (t ∪ (Q \ A)) ≠ 0 := right_ne_zero_of_mul h
  have htp : ∀ p ∈ t, p.Prime := fun p hp =>
    Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp (ht hp)).1
  have hT1p : ∀ p ∈ t ∪ E ∪ A, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_union.mp hp with hp | hp
      · exact htp p hp
      · exact hQ p (hE hp)
    · exact hQ p (Finset.mem_sdiff.mp (hA hp)).1
  have hT2p : ∀ p ∈ t ∪ (Q \ A), p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact htp p hp
    · exact hQ p (Finset.mem_sdiff.mp hp).1
  have hlt1 := shiftLocalReindex_wt_lt hR hu hT1p h1
  have hlt2 := shiftLocalReindex_wt_lt hR hu hT2p h2
  have hcover : Q ⊆ (t ∪ E ∪ A) ∪ (t ∪ (Q \ A)) := by
    intro p hp
    by_cases hpA : p ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hpA)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp, hpA⟩))
  refine ⟨fun p hp => ?_, ?_⟩
  · refine Nat.mem_primesLE.mpr ⟨?_, hQ p hp⟩
    rcases Finset.mem_union.mp (hcover hp) with hp1 | hp2
    · exact (shiftLocalReindex_le_prod hT1p hp1).trans hlt1.le
    · exact (shiftLocalReindex_le_prod hT2p hp2).trans hlt2.le
  · have hpos : 0 < (∏ p ∈ t ∪ E ∪ A, p) * ∏ p ∈ t ∪ (Q \ A), p :=
      Nat.mul_pos (Finset.prod_pos fun q hq => (hT1p q hq).pos)
        (Finset.prod_pos fun q hq => (hT2p q hq).pos)
    have hdvd : ∏ p ∈ Q, p ∣ (∏ p ∈ t ∪ E ∪ A, p) * ∏ p ∈ t ∪ (Q \ A), p :=
      (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hcover).trans
        (Dvd.intro _ Finset.prod_union_inter)
    calc ∏ p ∈ Q, p ≤ (∏ p ∈ t ∪ E ∪ A, p) * ∏ p ∈ t ∪ (Q \ A), p := Nat.le_of_dvd hpos hdvd
      _ ≤ R * R := Nat.mul_le_mul hlt1.le hlt2.le
      _ = R ^ 2 := (sq R).symm

/-- (R3) Reindex the squarefree moduli `q ≤ R ^ 2` by sets of primes `≤ R`. -/
theorem coeffReindex : CoeffReindex := by
  intro u R hR hu f
  apply Finset.sum_bij_ne_zero (fun q _ _ => q.primeFactors)
  · intro q _ hne
    exact Finset.mem_powerset.mpr (shiftLocalReindex_support hR hu
      (fun p hp => Nat.prime_of_mem_primeFactors hp) (left_ne_zero_of_mul hne)).1
  · intro q1 hq1 _ q2 hq2 _ heq
    rw [Finset.mem_filter] at hq1 hq2
    calc q1 = ∏ p ∈ q1.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hq1.2).symm
      _ = ∏ p ∈ q2.primeFactors, p := by rw [heq]
      _ = q2 := Nat.prod_primeFactors_of_squarefree hq2.2
  · intro Q hQ hne
    rw [Finset.mem_powerset] at hQ
    have hQp : ∀ p ∈ Q, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hQ hp)
    have hfac : (∏ p ∈ Q, p).primeFactors = Q := Nat.primeFactors_prod hQp
    refine ⟨∏ p ∈ Q, p, ?_, ?_, hfac⟩
    · rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr
        (Finset.prod_ne_zero_iff.mpr fun p hp => (hQp p hp).ne_zero),
        (shiftLocalReindex_support hR hu hQp (left_ne_zero_of_mul hne)).2⟩,
        shiftDispReindex_squarefree_prod hQp⟩
    · rw [hfac]
      exact hne
  · intro q _ _
    rfl

end GBLin.ShiftSel.Row

end

end

/- ShiftLocalBound -/
section

/-! #2753, `selberg.md` §5, equation (6), first half, piece (P1): the size bound
`|pairCoeff P Q α β U V| ≤ 3 ^ |Q| * ∏_{p ∈ P} (1 + α p)` of the abstract coefficient.

Each term is at most `∏_{p ∈ t} α p` in absolute value, because `|β p| ≤ 1`, `|U| ≤ 1`
and `|V| ≤ 1`. The sum over `A ⊆ Q \ E` gives the factor `2 ^ |Q \ E|`, the sum over
`E ⊆ Q` gives `∏_{p ∈ Q} (1 + 2) = 3 ^ |Q|`, and the sum over `t ⊆ P \ Q` gives
`∏_{p ∈ P \ Q} (1 + α p) ≤ ∏_{p ∈ P} (1 + α p)`. -/

open Finset
namespace GBLin.ShiftSel.Row

/-- Termwise bound for the summand of `pairCoeff`. -/
private theorem shiftLocalBound_term (P Q : Finset ℕ) (α β : ℕ → ℝ)
    (hα : ∀ p ∈ P, 0 ≤ α p) (hβ : ∀ p ∈ Q, |β p| ≤ 1) (U V : Finset ℕ → ℝ)
    (hU : ∀ T, |U T| ≤ 1) (hV : ∀ T, |V T| ≤ 1) (t E A : Finset ℕ)
    (ht : t ∈ (P \ Q).powerset) (hE : E ∈ Q.powerset) :
    |(∏ p ∈ t, α p) * (∏ p ∈ E, β p) * U (t ∪ E ∪ A) * V (t ∪ (Q \ A))| ≤
      ∏ p ∈ t, α p := by
  have ht' : t ⊆ P := (Finset.mem_powerset.mp ht).trans Finset.sdiff_subset
  have hE' : E ⊆ Q := Finset.mem_powerset.mp hE
  have h0 : 0 ≤ ∏ p ∈ t, α p := Finset.prod_nonneg fun p hp => hα p (ht' hp)
  have h1 : |∏ p ∈ E, β p| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun p _ => abs_nonneg _) fun p hp => hβ p (hE' hp)
  have h2 : |∏ p ∈ E, β p| * |U (t ∪ E ∪ A)| ≤ 1 :=
    (mul_le_of_le_one_left (abs_nonneg _) h1).trans (hU _)
  have h3 : |∏ p ∈ E, β p| * |U (t ∪ E ∪ A)| * |V (t ∪ (Q \ A))| ≤ 1 :=
    (mul_le_of_le_one_left (abs_nonneg _) h2).trans (hV _)
  calc |(∏ p ∈ t, α p) * (∏ p ∈ E, β p) * U (t ∪ E ∪ A) * V (t ∪ (Q \ A))|
      = (∏ p ∈ t, α p) * (|∏ p ∈ E, β p| * |U (t ∪ E ∪ A)| * |V (t ∪ (Q \ A))|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h0]
        ring
    _ ≤ (∏ p ∈ t, α p) * 1 := mul_le_mul_of_nonneg_left h3 h0
    _ = ∏ p ∈ t, α p := mul_one _

/-- `∑_{E ⊆ Q} 2 ^ |Q \ E| = 3 ^ |Q|`, counted as the number of pairs `(E, A)`. -/
private theorem shiftLocalBound_count (Q : Finset ℕ) :
    ∑ E ∈ Q.powerset, ((Q \ E).powerset.card : ℝ) = 3 ^ Q.card := by
  calc ∑ E ∈ Q.powerset, ((Q \ E).powerset.card : ℝ)
      = ∑ E ∈ Q.powerset, (∏ _p ∈ E, (1 : ℝ)) * ∏ _p ∈ Q \ E, (2 : ℝ) := by
        refine Finset.sum_congr rfl fun E _ => ?_
        rw [Finset.card_powerset, Finset.prod_const_one, one_mul, Finset.prod_const]
        norm_cast
    _ = ∏ _p ∈ Q, ((1 : ℝ) + 2) := (Finset.prod_add _ _ Q).symm
    _ = 3 ^ Q.card := by
        rw [Finset.prod_const]
        norm_num

/-- (P1) `|pairCoeff P Q α β U V| ≤ 3 ^ |Q| * ∏_{p ∈ P} (1 + α p)`. -/
theorem pairBound : PairBound := by
  intro P Q α β hα hβ U V hU hV
  have hsum : ∑ t ∈ (P \ Q).powerset, ∑ E ∈ Q.powerset, ∑ _A ∈ (Q \ E).powerset,
      ∏ p ∈ t, α p = 3 ^ Q.card * ∏ p ∈ P \ Q, (1 + α p) := by
    rw [Finset.prod_one_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.sum_mul, shiftLocalBound_count]
  have hsub : ∏ p ∈ P \ Q, (1 + α p) ≤ ∏ p ∈ P, (1 + α p) :=
    Finset.prod_le_prod_of_subset_of_one_le₀ Finset.sdiff_subset
      (fun p hp => by linarith [hα p (Finset.mem_sdiff.mp hp).1])
      (fun p hp _ => by linarith [hα p hp])
  calc |pairCoeff P Q α β U V|
      ≤ ∑ t ∈ (P \ Q).powerset, ∑ E ∈ Q.powerset, ∑ A ∈ (Q \ E).powerset,
          |(∏ p ∈ t, α p) * (∏ p ∈ E, β p) * U (t ∪ E ∪ A) * V (t ∪ (Q \ A))| := by
        unfold pairCoeff
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun E _ => ?_)
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ (P \ Q).powerset, ∑ E ∈ Q.powerset, ∑ _A ∈ (Q \ E).powerset,
          ∏ p ∈ t, α p :=
        Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun E hE => Finset.sum_le_sum
          fun A _ => shiftLocalBound_term P Q α β hα hβ U V hU hV t E A ht hE
    _ = 3 ^ Q.card * ∏ p ∈ P \ Q, (1 + α p) := hsum
    _ ≤ 3 ^ Q.card * ∏ p ∈ P, (1 + α p) := mul_le_mul_of_nonneg_left hsub (by positivity)

end GBLin.ShiftSel.Row

end

noncomputable section
open Finset Real GBLin.ShiftDisp
namespace GBLin.ShiftSel.Row

/-- `aloc p n ^ 2 = alp p + bet p * aloc p n` for `p ≥ 2`. -/
theorem shiftLocalA_aloc_sq {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    aloc p n ^ 2 = alp p + bet p * aloc p n := by
  have hp' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hne : (p : ℝ) - 1 ≠ 0 := by linarith
  unfold aloc alp bet
  split_ifs
  · field_simp
    ring
  · field_simp
    ring


end GBLin.ShiftSel.Row
end

end

/- RowSquare -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open GBLin.ShiftSel.Row GBLin.ShiftDisp
variable {X R : ℕ} {u : ℝ → ℝ}

def shapeCoeff (u : ℝ → ℝ) (X R q : ℕ) : ℝ :=
  (ArithmeticFunction.moebius q : ℝ) / (q.totient : ℝ) * setCoeff u R q.primeFactors /
    log X

/- Adapted from BlueLinnikSubpowerTripleVariance.LocalSieve,
   dropping the positivity and shape hypotheses and normalizing by log X. -/
theorem square_expansion (X : ℕ) (hR : 2 ≤ R) (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) (n : ℤ) :
    Bsum u R n.natAbs ^ 2 / log X = ∑ q ∈ (Icc 1 (R ^ 2)).filter Squarefree,
      shapeCoeff u X R q * (ramSum q n.natAbs : ℝ) := by
  have hB := (setForms u R hR hu).1
  have hsq : ∀ p ∈ Nat.primesLE R,
      aloc p n.natAbs ^ 2 = alp p + bet p * aloc p n.natAbs := fun p hp =>
    shiftLocalA_aloc_sq (Nat.two_le_of_mem_primesLE hp) n.natAbs
  have hexp : (∑ T ∈ (Nat.primesLE R).powerset, setWt u R T * ∏ p ∈ T, aloc p n.natAbs) *
      (∑ T ∈ (Nat.primesLE R).powerset, setWt u R T * ∏ p ∈ T, aloc p n.natAbs) =
      ∑ Q ∈ (Nat.primesLE R).powerset, setCoeff u R Q * ∏ p ∈ Q, aloc p n.natAbs :=
    pairExpand (Nat.primesLE R) (fun p => aloc p n.natAbs) alp bet hsq (setWt u R) (setWt u R)
  have hterm : ∀ q ∈ (Icc 1 (R ^ 2)).filter Squarefree,
      shapeCoeff u X R q * (ramSum q n.natAbs : ℝ) =
        setCoeff u R q.primeFactors * (∏ p ∈ q.primeFactors, aloc p n.natAbs) /
          log X := by
    intro q hq
    rw [← ramAll q n.natAbs (Finset.mem_filter.mp hq).2]
    unfold shapeCoeff
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div,
    coeffReindex u R hR hu (fun Q => ∏ p ∈ Q, aloc p n.natAbs)]
  rw [hB n.natAbs, sq, hexp]


/-- `alp p ≥ 0` for the primes `p ≤ R`. -/
private theorem shiftLocalB_alp_nonneg (R : ℕ) : ∀ p ∈ Nat.primesLE R, 0 ≤ alp p := by
  intro p hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
  unfold alp
  exact div_nonneg zero_le_one (by linarith)

/-- `|bet p| ≤ 1` for the prime factors `p` of `q`. -/
private theorem shiftLocalB_bet_abs (q : ℕ) : ∀ p ∈ q.primeFactors, |bet p| ≤ 1 := by
  intro p hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hnn : (0 : ℝ) ≤ (p : ℝ) - 2 := by linarith
  unfold bet
  rw [abs_div, abs_neg, abs_of_nonneg hnn, abs_of_pos hpos, div_le_one₀ hpos]
  linarith

/-- `∏_{p ≤ R} (1 + alp p) = ∏_{p ≤ R} p/(p-1)`. -/
private theorem shiftLocalB_prod_eq (R : ℕ) :
    ∏ p ∈ Nat.primesLE R, (1 + alp p) = ∏ p ∈ Nat.primesLE R, ((p : ℝ) / ((p : ℝ) - 1)) := by
  refine Finset.prod_congr rfl fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
  have hne : (p : ℝ) - 1 ≠ 0 := by linarith
  unfold alp
  field_simp
  ring

theorem coeff_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {R X : ℕ} {u : ℝ → ℝ}, 2 ≤ R → R ≤ X → (∀ x, |u x| ≤ 1) →
      ∀ q : ℕ, 1 ≤ q → |shapeCoeff u X R q| ≤ C * 3 ^ q.primeFactors.card / (q.totient : ℝ) := by
  obtain ⟨C,hC,hH⟩ := pieceH
  refine ⟨C,hC,?_⟩
  intro R X u hR hX hu q hq
  have hlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hμ : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hP : ∏ p ∈ Nat.primesLE R, (1 + alp p) ≤ C * Real.log X := by
    rw [shiftLocalB_prod_eq]
    refine (hH R hR).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    exact Real.log_le_log (by positivity) (by exact_mod_cast hX)
  have hS : |setCoeff u R q.primeFactors| ≤ 3 ^ q.primeFactors.card * (C * Real.log X) :=
    (pairBound (Nat.primesLE R) q.primeFactors alp bet (shiftLocalB_alp_nonneg R)
      (shiftLocalB_bet_abs q) (setWt u R) (setWt u R) (fun _ => hu _) (fun _ => hu _)).trans
      (mul_le_mul_of_nonneg_left hP (by positivity))
  unfold shapeCoeff
  rw [abs_div, abs_mul, abs_div, abs_of_pos hlog, abs_of_pos hφ]
  refine (div_le_div_of_nonneg_right (mul_le_mul
    (div_le_div_of_nonneg_right hμ hφ.le) hS (abs_nonneg _) (by positivity)) hlog.le).trans_eq ?_
  field_simp


end
end Linnik2.Skew.Band.Mean

end

/- RowMix -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}
lemma limit_levels (H : Large X) : smoothLength X ≤ limit X ∧ limit X ^ 2 ≤ X := by
  constructor
  · refine Nat.le_succ_of_le (Nat.floor_mono (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg _))))
    norm_num [size,a]
  · have hx : 1 ≤ (X:ℝ) := by exact_mod_cast H.pos
    have he := ceiling_size H.pos H.log (show (0:ℝ) ≤ 0.4748 by norm_num)
    refine Nat.cast_le (α:=ℝ) |>.mp ?_
    rw [Nat.cast_pow,sq]
    refine (mul_self_le_mul_self (Nat.cast_nonneg _) he).trans ?_
    rw [← Real.rpow_add (by positivity)]
    exact Real.rpow_le_self_of_one_le hx (by norm_num)

lemma Controlled.form (hf : Controlled S F) (hr : 2 ≤ R) (h : S ≤ R) :
    ∃ f : ℝ → ℝ, (∀ x, |f x| ≤ 1) ∧ (∀ x : ℝ, 1 ≤ x → f x = 0) ∧
      ∀ n : ℤ, Bsum f R n.natAbs = F n := by
  obtain ⟨M,f,hm,hf',rfl⟩ := hf
  have hs : M ⊆ Ico 1 R := hm.trans (Ico_subset_Ico_right h)
  refine ⟨pack R M f,?_,pack_zero _ _ _,pack_sum hr hs f⟩
  intro x
  unfold pack
  split
  · rename_i hh; exact hf' _ hh.2
  · norm_num

def half (f g : ℝ → ℝ) (s : ℝ) (t : ℝ) := (f t + s*g t)/2

lemma half_bound {f g : ℝ → ℝ} {s : ℝ} (hs : |s| ≤ 1) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
    ∀ x, |half f g s x| ≤ 1 := by
  intro x
  rw [half,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h := mul_le_mul hs (hg x) (abs_nonneg _) zero_le_one
  linarith [hf x]

lemma half_sum (f g : ℝ → ℝ) (R n : ℕ) (s : ℝ) :
    Bsum (half f g s) R n = (Bsum f R n + s*Bsum g R n)/2 := by
  simp only [Bsum,Finset.mul_sum,← sum_add_distrib,sum_div]
  exact sum_congr rfl fun q _ => by unfold half; ring


end
end Linnik2.Skew.Band.Mean

end

/- RowSpectrum -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}
def Spectrum (X : ℕ) (C : ℝ) (F : ℤ → ℝ) : Prop :=
  ∃ (s : Finset ℕ) (w : ℕ → ℝ), s ⊆ (Icc 1 X).filter Squarefree ∧
    (∀ q ∈ s, |w q| ≤ C * 3 ^ q.primeFactors.card / (q.totient:ℝ)) ∧
    ∀ n : ℤ, F n = ∑ q ∈ s, w q * (ramSum q n.natAbs:ℝ)

theorem spectrum :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℕ} {F : ℤ → ℝ}, Large X → Paired X F → Spectrum X C F := by
  obtain ⟨C,hC,h⟩ := coeff_bound
  refine ⟨2*C,by positivity,?_⟩
  intro X V H hv
  obtain ⟨F,G,hf,hg,rfl⟩ := hv
  obtain ⟨hs,hr⟩ := limit_levels H
  have hr' := H.lengths.2.1.trans H.length_le
  obtain ⟨f,hf₁,hf₀,ef⟩ := hf.form H.lower le_rfl
  obtain ⟨g,hg₁,hg₀,eg⟩ := hg.form H.lower hs
  let w (s : ℝ) := shapeCoeff (half f g s) X (limit X)
  refine ⟨(Icc 1 (limit X ^ 2)).filter Squarefree,fun q => w 1 q - w (-1) q,
    filter_subset_filter _ (Icc_subset_Icc_right hr),?_,?_⟩
  · intro q hq
    have h' (s : ℝ) (he : |s| ≤ 1) :
        |w s q| ≤ C * 3 ^ q.primeFactors.card / (q.totient:ℝ) :=
      h H.lower hr' (half_bound he hf₁ hg₁) q (mem_Icc.mp (mem_filter.mp hq).1).1
    exact (abs_sub _ _).trans ((add_le_add (h' 1 (by norm_num)) (h' (-1) (by norm_num))).trans_eq
      (by ring))
  · intro n
    have hzero (s x : ℝ) (hx : 1 ≤ x) : half f g s x = 0 := by simp [half,hf₀ _ hx,hg₀ _ hx]
    simp only [w,sub_mul,sum_sub_distrib,← square_expansion X H.lower (hzero _),
      half_sum,ef n,eg n,normalize,Pi.mul_apply]
    ring


end
end Linnik2.Skew.Band.Mean

end

/- RowProject -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}
variable {C : ℝ} {W : ℤ → ℝ}

def Residual (X Y : ℕ) (C : ℝ) (F : ℤ → ℝ) : Prop :=
  ∃ (s : Finset ℕ) (w : ℕ → ℝ), s ⊆ (Icc 1 X).filter (fun q => Squarefree q ∧ Y < q) ∧
    (∀ q ∈ s, |w q| ≤ C * 3 ^ q.primeFactors.card / (q.totient:ℝ)) ∧
    ∀ n : ℤ, F n = ∑ q ∈ s, w q * (ramSum q n.natAbs:ℝ)

def projCost (R : ℕ) (C : ℝ) := R * ((1+C*3^R)*R)

lemma cost_one (hr : 1 ≤ R) (hc : 0 < C) : 1 ≤ projCost R C := by
  have hr' : 1 ≤ (R:ℝ) := by exact_mod_cast hr
  exact one_le_mul_of_one_le_of_one_le hr'
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) hr')

lemma nfactor {q : ℕ} (hp : 1 ≤ q) (hr : q ≤ R) : q.primeFactors.card ≤ R := by
  have : q.primeFactors ⊆ Icc 1 R := by
    intro p h
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors h).pos,
      (Nat.le_of_dvd hp (Nat.dvd_of_mem_primeFactors h)).trans hr⟩
  simpa using card_le_card this

theorem Spectrum.project (h : Spectrum X C F) (hc : 0 < C) {Y : ℕ} (hr : Y ≤ R) :
    ∃ W : ℤ → ℝ, ShortPoly R (projCost R C) W ∧ Residual X Y C (F-W) := by
  obtain ⟨s,w,hs,hw,hf⟩ := h
  let t := s.filter (· ≤ Y)
  have ht : t ⊆ Icc 1 R := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp (hs ha)).1).1,hb.trans hr⟩
  have hp (q : ℕ) (hq : q ∈ t) : |w q| ≤ 1+C*3^R := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp (ht hq)
    have hφ : 1 ≤ (q.totient:ℝ) := by exact_mod_cast (Nat.totient_pos.mpr h1)
    refine (hw q (mem_filter.mp hq).1).trans ?_
    refine (div_le_self (by positivity) hφ).trans ?_
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
      (nfactor h1 h2)) hc.le).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨_,ram_poly ht w (by positivity : 0 ≤ 1+C*3^R) hp,
    s.filter (fun p => ¬p ≤ Y),w,?_,fun q hq => hw q (mem_filter.mp hq).1,?_⟩
  · intro q hq
    obtain ⟨ha,hb⟩ := mem_filter.mp hq
    obtain ⟨ha',hc'⟩ := mem_filter.mp (hs ha)
    exact mem_filter.mpr ⟨ha',hc',lt_of_not_ge hb⟩
  · intro n
    rw [Pi.sub_apply,hf,← sum_filter_add_sum_filter_not _ (fun q => q ≤ Y)]
    exact add_sub_cancel_left _ _


end
end Linnik2.Skew.Band.Mean

end

/- RowGram -/
section
/- Adapted from the ShiftAverage proofs in Conjectures.Goldbach.
   BlueLinnikSubpowerTripleVariance. Only the indicated self-contained
   arguments are used. The full package also imports the binary arc proof. -/

/- ShiftRam -/
section

/-! Shifted orthogonality of Ramanujan sums. Summing first over both
divisor lattices turns the assertion into the elementary CRT density in
ShiftSelLift. Two Möbius inversions then remove both divisor sums. -/
noncomputable section
namespace GBLin.ShiftSel.Row
open Finset ArithmeticFunction ShiftDisp

private theorem ram_divisors {q : ℕ} (hq : 0 < q) (x : ℤ) :
    (∑ d ∈ q.divisors, (ramSum d x.natAbs:ℝ)) =
      if (q:ℤ) ∣ x then (q:ℝ) else 0 := by
  refine (sum_eq_iff_sum_mul_moebius_eq
    (f := fun d => (ramSum d x.natAbs:ℝ))
    (g := fun d => if (d:ℤ) ∣ x then (d:ℝ) else 0)).mpr ?_ q hq
  intro n hn
  have he : (n.gcd x.natAbs).divisors = n.divisors.filter (· ∣ x.natAbs) := by
    ext d
    rw [Nat.mem_divisors, mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff,
      and_iff_left (Nat.gcd_pos_of_pos_left x.natAbs hn).ne', and_iff_left hn.ne']
  rw [Nat.sum_divisorsAntidiagonal' (fun i j => (moebius i:ℝ) *
    (if (j:ℤ) ∣ x then (j:ℝ) else 0)), ramSum, he, Int.cast_sum, sum_filter]
  simp only [Int.natCast_dvd, mul_zero, Int.cast_mul, Int.cast_natCast, apply_ite]

private theorem cancel_divisors {T : ℕ} (hT : 0 < T) (f g : ℕ → ℝ)
    (h : ∀ d, d ∣ T → ∑ i ∈ d.divisors, f i = ∑ i ∈ d.divisors, g i) {q : ℕ}
    (hq : q ∣ T) : f q = g q := by
  let F := fun d : ℕ => ∑ i ∈ d.divisors, g i
  have inv (u : ℕ → ℝ) (hu : ∀ d, d ∣ T → ∑ i ∈ d.divisors, u i = F d) :
      (∑ z ∈ q.divisorsAntidiagonal, (moebius z.1:ℝ) * F z.2) = u q :=
    (sum_eq_iff_sum_mul_moebius_eq_on (f := u) (g := F)
      {n | n ∣ T} (fun _ _ hd h' => hd.trans h')).mp
      (fun n _ hn => hu n hn) q (Nat.pos_of_dvd_of_pos hq hT) hq
  exact (inv f h).symm.trans (inv g (fun _ _ => rfl))

private theorem shift_range (T : ℕ) (F : ℤ → ℝ) (hp : ∀ x, F (x+T) = F x) (b : ℤ) :
    (∑ j ∈ range T, F (j+b)) = ∑ j ∈ range T, F j := by
  have step (z : ℤ) :
      (∑ j ∈ range T, F (j+(z+1))) = ∑ j ∈ range T, F (j+z) := by
    have h := sum_range_succ' (fun j : ℕ => F (j+z)) T
    rw [sum_range_succ, add_comm (T:ℤ) z, hp] at h
    simp only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one,
      show ∀ j : ℤ, j+1+z = j+(z+1) by intro j; ring] at h
    exact (add_right_cancel h).symm
  induction b using Int.induction_on with
  | zero => simp
  | succ b ih => exact (step _).trans ih
  | pred b ih => exact (step (-(b:ℤ)-1)).symm.trans (by rw [sub_add_cancel]; exact ih)

private theorem shifted_density {q v T : ℕ} (hT : 0 < T)
    (hqt : q ∣ T) (hvt : v ∣ T) (a b : ℤ) :
    (1/(T:ℝ)) * (∑ j ∈ range T, (if (q:ℤ) ∣ j+a then (q:ℝ) else 0) *
      (if (v:ℤ) ∣ j+b then (v:ℝ) else 0)) =
      if (q.gcd v:ℤ) ∣ a-b then (q.gcd v:ℝ) else 0 := by
  have hq := Nat.pos_of_dvd_of_pos hqt hT
  have hv := Nat.pos_of_dvd_of_pos hvt hT
  let F := fun x : ℤ => if (v:ℤ) ∣ x ∧ (q:ℤ) ∣ x+(a-b) then (1:ℝ) else 0
  have hp (x : ℤ) : F (x+T) = F x := by
    simp only [F, add_right_comm x (T:ℤ), dvd_add_left (Int.natCast_dvd_natCast.mpr hvt),
      dvd_add_left (Int.natCast_dvd_natCast.mpr hqt)]
  have he (j : ℤ) :
      (if (q:ℤ) ∣ j+a then (q:ℝ) else 0) * (if (v:ℤ) ∣ j+b then (v:ℝ) else 0) =
        (v:ℝ)*q * F (j+b) := by
    simp only [F, show j+b+(a-b) = j+a by ring]
    by_cases h : (q:ℤ) ∣ j+a <;> by_cases h' : (v:ℤ) ∣ j+b <;> simp [h, h', mul_comm]
  calc
    _ = (v:ℝ)*q * ((∑ j ∈ range T, F j)/T) := by
      simp_rw [he, ← mul_sum, shift_range T F hp b]
      ring
    _ = (v:ℝ)*q * ShiftSum.density (a-b) v q := by
      rw [density_eq hv hq hT hvt hqt]
    _ = _ := by
      rw [ShiftSum.density, Nat.gcd_comm v q]
      split <;> simp [mul_div_cancel₀, hq.ne', hv.ne']

private theorem double_divisors {q v T : ℕ} (hT : 0 < T)
    (hqt : q ∣ T) (hvt : v ∣ T) (a b : ℤ) :
    (∑ d ∈ q.divisors, ∑ e ∈ v.divisors, (1/(T:ℝ)) *
      (∑ j ∈ range T, (ramSum d ((j:ℤ)+a).natAbs:ℝ) * (ramSum e ((j:ℤ)+b).natAbs:ℝ))) =
    ∑ d ∈ q.divisors, ∑ e ∈ v.divisors,
      if d = e then (ramSum d (a-b).natAbs:ℝ) else 0 := by
  have hq := Nat.pos_of_dvd_of_pos hqt hT
  have hv := Nat.pos_of_dvd_of_pos hvt hT
  have hd : (q.gcd v).divisors = q.divisors.filter (· ∈ v.divisors) := by
    ext d
    rw [Nat.mem_divisors, mem_filter, Nat.mem_divisors, Nat.mem_divisors, Nat.dvd_gcd_iff,
      and_iff_left (Nat.gcd_pos_of_pos_left v hq).ne', and_iff_left hq.ne', and_iff_left hv.ne']
  calc
    _ = (1/(T:ℝ)) * (∑ j ∈ range T, (∑ d ∈ q.divisors, (ramSum d ((j:ℤ)+a).natAbs:ℝ)) *
        (∑ e ∈ v.divisors, (ramSum e ((j:ℤ)+b).natAbs:ℝ))) := by
      simp only [sum_mul_sum]
      rw [sum_comm (s := range T), mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_comm (s := range T), mul_sum]
    _ = (∑ d ∈ (q.gcd v).divisors, (ramSum d (a-b).natAbs:ℝ)) := by
      simp_rw [ram_divisors hq, ram_divisors hv, ram_divisors (Nat.gcd_pos_of_pos_left v hq)]
      exact shifted_density hT hqt hvt a b
    _ = _ := by
      rw [hd, sum_filter]
      simp only [sum_ite_eq]

/-- Orthogonality on any common period, without a squarefreeness restriction. -/
theorem ram_pair_dvd {T q v : ℕ} (hT : 0 < T) (hqT : q ∣ T) (hvT : v ∣ T)
    (a b : ℤ) :
    (1/(T:ℝ))*(∑ j ∈ range T, (ramSum q ((j:ℤ)+a).natAbs:ℝ) *
      (ramSum v ((j:ℤ)+b).natAbs:ℝ)) = if q=v then (ramSum q (a-b).natAbs:ℝ) else 0 := by
  refine cancel_divisors hT
    (fun e => (1/(T:ℝ)) * (∑ j ∈ range T, (ramSum q ((j:ℤ)+a).natAbs:ℝ) *
      (ramSum e ((j:ℤ)+b).natAbs:ℝ)))
    (fun e => if q=e then (ramSum q (a-b).natAbs:ℝ) else 0) ?_ hvT
  intro e he
  refine cancel_divisors hT
    (fun k => ∑ i ∈ e.divisors, (1/(T:ℝ)) *
      (∑ j ∈ range T, (ramSum k ((j:ℤ)+a).natAbs:ℝ) * (ramSum i ((j:ℤ)+b).natAbs:ℝ)))
    (fun k => ∑ i ∈ e.divisors, if k=i then (ramSum k (a-b).natAbs:ℝ) else 0) ?_ hqT
  exact fun _ hk => double_divisors hT hk he a b

def corr (T : ℕ) (g : ℤ → ℝ) (a b : ℤ) : ℝ :=
  (1/(T:ℝ)) * (∑ j ∈ range T, g (j+a) * g (j+b))

theorem diagonalize {T : ℕ} (hT : 0 < T) {S : Finset ℕ} (hp : ∀ q ∈ S, q ∣ T)
    (w : ℕ → ℝ) {g : ℤ → ℝ} (he : ∀ x, g x = ∑ q ∈ S, w q * (ramSum q x.natAbs:ℝ))
    (a b : ℤ) :
    corr T g a b = ∑ q ∈ S, (w q)^2 * (ramSum q (a-b).natAbs:ℝ) := by
  unfold corr
  simp_rw [he, sum_mul_sum]
  rw [sum_comm (s := range T), mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [sum_comm (s := range T), mul_sum]
  have term (v : ℕ) (hv : v ∈ S) :
      (1/(T:ℝ)) * (∑ j ∈ range T, w q * (ramSum q ((j:ℤ)+a).natAbs:ℝ) *
        (w v * (ramSum v ((j:ℤ)+b).natAbs:ℝ))) =
      w q * w v * (if q = v then (ramSum q (a-b).natAbs:ℝ) else 0) := by
    simp_rw [mul_mul_mul_comm (w q) _ (w v)]
    rw [← mul_sum, mul_left_comm, ram_pair_dvd hT (hp q hq) (hp v hv)]
  rw [sum_eq_single_of_mem q hq, term q hq, ite_eq_left rfl, sq]
  intro v hv hvq
  rw [term v hv, ite_eq_right (Ne.symm hvq), mul_zero]


end GBLin.ShiftSel.Row
end
end

end

/- RowBits -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

variable {k m r : ℕ}
abbrev Word (m k : ℕ) := Fin k → Fin m

def bits (r : ℕ) (u : Word m k) := ∑ i, r^(u i).val

def prefixBits (r : ℕ) (u : Word m k) (e : ℕ) :=
  ∑ i ∈ univ.filter (fun i => (u i).val ≤ e), r^(u i).val

theorem pref (hr : k < r) (u : Word m k) (e : ℕ) :
    bits r u % r^(e+1) = prefixBits r u e := by
  have hr' := (Nat.zero_le _).trans_lt hr
  have h : prefixBits r u e < r^(e+1) := calc
    _ ≤ ∑ _i ∈ univ.filter (fun i => (u i).val ≤ e), r^e := by
      refine sum_le_sum fun i hi => ?_
      exact Nat.pow_le_pow_right hr' (mem_filter.mp hi).2
    _ ≤ k*r^e := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_le_univ _).trans (by simp))
    _ < _ := by rw [pow_succ',Nat.mul_lt_mul_right (by positivity)]; exact hr
  have hd : r^(e+1) ∣ ∑ i ∈ univ.filter (fun i => ¬(u i).val ≤ e), r^(u i).val := by
    exact dvd_sum fun i hi => pow_dvd_pow _ (lt_of_not_ge (mem_filter.mp hi).2)
  rw [bits,←sum_filter_add_sum_filter_not _ (fun i => (u i).val ≤ e),
    Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,add_zero,Nat.mod_mod]
  exact Nat.mod_eq_of_lt h

theorem digits (hr : k < r) {u v : Word m k} (h : bits r u = bits r v)
    (i : Fin k) : u i ∈ univ.image v := by
  have hr' := (Nat.zero_le _).trans_lt hr
  let e := (u i).val
  have hl : r^e ≤ prefixBits r v e := by
    rw [←pref hr,←h,pref hr]
    exact single_le_sum (f:=fun j => r^(u j).val) (fun _ _ => Nat.zero_le _)
      (show i ∈ univ.filter (fun j => (u j).val ≤ e) from
        mem_filter.mpr ⟨mem_univ i,le_rfl⟩)
  by_contra hn
  have hne (j : Fin k) : (v j).val ≠ e := fun he =>
    hn (mem_image.mpr ⟨j,mem_univ _,Fin.ext he⟩)
  rcases e.eq_zero_or_pos with hz|hp
  · have he : prefixBits r v e = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have ht := (mem_filter.mp hj).2
      exact False.elim (hne j (by omega))
    rw [he] at hl
    exact not_le_of_gt (by positivity) hl
  · have he : prefixBits r v e = prefixBits r v (e-1) := by
      unfold prefixBits
      refine sum_congr (filter_congr fun j _ => ?_) (fun _ _ => rfl)
      have := hne j
      omega
    rw [he,←pref hr,Nat.sub_add_cancel hp] at hl
    exact not_le_of_gt (Nat.mod_lt _ (by positivity)) hl


end
end Linnik2.Skew.Band.Mean

end

/- RowAtoms -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology BigOperators

noncomputable section

variable {k m r : ℕ}

def march (d : ℕ) (c : ℤ) (z : ℤ) (u : Word m k) : ℤ :=
  z + c*(bits (2^d) u:ℤ)

theorem num_hits {d : ℕ} (hr : k < 2^d) {c : ℤ} (hc : c ≠ 0) (z : ℤ)
    (v : Word m k) :
    (univ.filter (fun u : Word m k => march d c z u = march d c z v)).card ≤ k^k := by
  let S := univ.filter (fun u : Word m k => march d c z u = march d c z v)
  have he : S ⊆ univ.image (fun g : Fin k → Fin k => v ∘ g) := by
    intro u hu
    have e : bits (2^d) u = bits (2^d) v :=
      Int.ofNat_inj.mp (mul_left_cancel₀ hc (add_left_cancel (mem_filter.mp hu).2))
    have hh (i : Fin k) : ∃ j : Fin k, v j = u i := by
      obtain ⟨j,_,h⟩ := mem_image.mp (digits hr e i)
      exact ⟨j,h⟩
    choose g hg using hh
    exact mem_image.mpr ⟨g,mem_univ _,funext hg⟩
  exact ((card_le_card he).trans card_image_le).trans_eq (by simp)

theorem hits [NeZero m] {d : ℕ} (hr : k < 2^d) {c : ℤ} (hc : c ≠ 0) (z : ℤ) :
    (𝔼 v : (Word m k), 𝔼 u : (Word m k), if march d c z v = march d c z u then (1:ℝ) else 0) ≤
      k^k / (m:ℝ)^k := by
  refine expect_le univ_nonempty fun v _ => ?_
  rw [Fintype.expect_eq_sum_div_card,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp only [Word,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have he := num_hits hr hc z v
  have e (u : Word m k) : march d c z v = march d c z u ↔ march d c z u = march d c z v := eq_comm
  simp only [e]
  exact_mod_cast he


end
end Linnik2.Skew.Band.Mean

end

/- RowDepth -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

variable {d k m : ℕ}

theorem march_bound (d : ℕ) (u : Word m k) :
    bits (2^d) u ≤ k * 2^(d*m) := by
  unfold bits
  calc
    _ ≤ ∑ _i : Fin k, 2^(d*m) := sum_le_sum fun i _ => by
      rw [pow_mul]
      exact Nat.pow_le_pow_right (by positivity) (u i).isLt.le
    _ = _ := by simp

lemma block_cap (d : ℕ) (c : ℤ) (u : Word m k) :
    (march d c 0 u).natAbs ≤ c.natAbs * (k * 2^(d*m)) := by
  simp only [march,zero_add,Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (march_bound d u)

def intervalScale : ℝ := 20*log 2

lemma intervalScale_positive : 0 < intervalScale := by
  unfold intervalScale
  linarith only [log_two_gt_d9]

def span (d X : ℕ) := ⌊log X / (intervalScale * (d:ℝ))⌋₊

theorem span_grows (hd : 0 < d) : Tendsto (span d) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_div_const
      (mul_pos intervalScale_positive (Nat.cast_pos.mpr hd)))

lemma span_level (hd : 0 < d) {X : ℕ} (hx : 1 ≤ X) :
    ((2:ℝ)^(d * span d X)) ≤ (X:ℝ)^(0.05:ℝ) := by
  have hd' := intervalScale_positive
  have h := (le_div_iff₀ (by positivity : 0 < intervalScale*d)).mp
    (show (span d X:ℝ) ≤ log X / (intervalScale*d) from
      Nat.floor_le (div_nonneg (log_natCast_nonneg _) (by positivity)))
  unfold intervalScale at h
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_rpow (by positivity)]
  push_cast
  linarith

theorem span_size (hd : 0 < d) (c : ℤ) (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ u : Word (span d X) k,
      ((march d c 0 u).natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ)/2 := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.0127)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,ht.eventually_ge_atTop (2*c.natAbs*k)] with X hx he
  intro u
  change (2:ℝ)*c.natAbs*k ≤ (X:ℝ)^(0.0127:ℝ) at he
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),
    show (0.0627:ℝ) = 0.0127 + 0.05 by norm_num,rpow_add (by positivity)]
  have ha := Nat.cast_le (α:=ℝ) |>.mpr (block_cap d c u)
  push_cast at ha
  linarith only [ha,mul_le_mul he (span_level hd hx) (by positivity) (by positivity)]

theorem span_exact (d X : ℕ) : span d X = Nat.log 2 X / 20 / d := by
  unfold span intervalScale
  rw [mul_comm (20:ℝ)]
  rw [← Real.natFloor_logb_natCast, ←Nat.floor_div_natCast, ←Nat.floor_div_natCast]
  simp only [logb,Nat.cast_ofNat,div_div]


end
end Linnik2.Skew.Band.Mean

end

/- RowDecay -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

variable {d k m : ℕ}

lemma span_lower (d X : ℕ) (hd : 0 < d) (hm : 1 ≤ span d X) :
    log X ≤ (2000000*(d:ℝ))*span d X := by
  have h : log X / (intervalScale*(d:ℝ)) < (span d X:ℝ)+1 := Nat.lt_floor_add_one _
  have hpos := intervalScale_positive
  have hi : intervalScale ≤ 1000000 := by unfold intervalScale;linarith [log_two_lt_d9]
  have e := le_trans ((div_lt_iff₀ (by positivity : 0 < intervalScale*d)).mp h).le
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _))
      (by positivity))
  have hx := mul_le_mul_of_nonneg_right (show 1 ≤ (span d X:ℝ) by exact_mod_cast hm)
    (Nat.cast_nonneg d : (0:ℝ) ≤ d)
  linarith

lemma atom_decay (hd : 0 < d) {C ε : ℝ} (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, C * log X ^ 18 * ((20:ℝ)^20 / (span d X:ℝ)^20) ≤ ε := by
  let A : ℝ := C*(2000000*(d:ℝ))^18*20^20
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (span_grows hd)
  filter_upwards [(span_grows hd).eventually_ge_atTop 1,ht.eventually_ge_atTop (A/ε)]
    with X hm h
  change A/ε ≤ (span d X:ℝ) at h
  have hm' : 1 ≤ (span d X:ℝ) := by exact_mod_cast hm
  have h0 : 0 ≤ log X := log_natCast_nonneg _
  have h₁ := (div_le_iff₀ he).mp h
  have h₂ : A ≤ ε*(span d X:ℝ)^2 := h₁.trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hm' (by decide : 2 ≠ 0)) he.le)
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ ≤ C*((2000000*(d:ℝ))*span d X)^18*20^20 := by
      gcongr; exact span_lower d X hd hm
    _ = A*(span d X:ℝ)^18 := by unfold A; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq (by ring)

theorem rare (hd : 0 < d) (hd' : 20 < 2^d) {c : ℤ} (hc : c ≠ 0)
    {C ε : ℝ} (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero (span d X)],
      C * log X ^ 18 * (𝔼 v : Word (span d X) 20, 𝔼 u : Word (span d X) 20,
        if march d c 0 v = march d c 0 u then (1:ℝ) else 0) ≤ ε := by
  filter_upwards [atom_decay hd hC he] with X h
  intro i
  have := log_natCast_nonneg X
  refine (mul_le_mul_of_nonneg_left (hits (m:=span d X) hd' hc 0) (by positivity)).trans ?_
  simpa using h


end
end Linnik2.Skew.Band.Mean

end

/- RowFrequency -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology

noncomputable section

variable {m q : ℕ} {c : ℤ}

lemma mul_natAbs (a b : ZMod q) (h : (c:ZMod q)*a = c*b) :
    (c.natAbs:ZMod q)*a = c.natAbs*b := by
  have e : (c.natAbs:ℤ) = |c| := Int.natCast_natAbs _
  rw [←Int.cast_natCast,e]
  rcases le_total 0 c with h'|h'
  · rwa [abs_of_nonneg h']
  · rw [abs_of_nonpos h',Int.cast_neg,neg_mul,neg_mul,h]

lemma slot_eq (_hq : 0 < q) (hc : c ≠ 0) [NeZero q] (a b : ZMod q)
    (h : (c:ZMod q)*a = c*b) (hs : c.natAbs*a.val/q = c.natAbs*b.val/q) : a = b := by
  have he : c.natAbs*a.val % q = c.natAbs*b.val % q := by
    apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
    simpa only [Nat.cast_mul,ZMod.natCast_zmod_val] using mul_natAbs a b h
  have ht : c.natAbs*a.val = c.natAbs*b.val := by
    rw [← Nat.mod_add_div (c.natAbs*a.val) q,← Nat.mod_add_div (c.natAbs*b.val) q,he,hs]
  exact ZMod.val_injective q (Nat.eq_of_mul_eq_mul_left (Int.natAbs_pos.mpr hc) ht)

/-- The label period and the multiplier may share prime divisors. -/
theorem count_freq (hq : 0 < q) (hu : Nat.Coprime 2 q) (d : ℕ) (hc : c ≠ 0) (z : ℤ) :
    (univ.filter fun i : Fin m => q ∣ (c*((2:ℤ)^d)^i.val+z).natAbs).card ≤
      (m / orderOf ((2 : ZMod q)^d) + 1) * c.natAbs := by
  let : NeZero q := ⟨hq.ne'⟩
  have u : IsUnit (2 : ZMod q) := by simpa using (ZMod.isUnit_iff_coprime 2 q).mpr hu
  let r := orderOf ((2 : ZMod q)^d)
  let a (i : Fin m) := ((2:ZMod q)^d)^i.val
  have eqv (i : Fin m) (hi : q ∣ (c*((2:ℤ)^d)^i.val+z).natAbs) :
      (c:ZMod q)*a i + (z:ZMod q) = 0 := by
    have he : (q:ℤ) ∣ c*((2:ℤ)^d)^i.val+z := Int.natAbs_dvd_natAbs.mp (by simpa using hi)
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,a]
      using (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr he
  change _ ≤ (m/r+1)*c.natAbs
  rw [← card_range (m/r+1),←card_range c.natAbs,←card_product]
  refine card_le_card_of_injOn (fun i : Fin m => (i.val/r,c.natAbs*(a i).val/q)) ?_ ?_
  · intro i _
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)),
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr ?_)⟩
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (a i)) (Int.natAbs_pos.mpr hc)
  intro i hi j hj ht
  have he := slot_eq hq hc (a i) (a j)
    (add_right_cancel ((eqv i (mem_filter.mp hi).2).trans (eqv j (mem_filter.mp hj).2).symm))
    (congrArg Prod.snd ht)
  have hrem : i.val % r = j.val % r := (u.pow d).isOfFinOrder.pow_eq_pow_iff_modEq.mp he
  have hdiv : i.val / r = j.val / r := congrArg Prod.fst ht
  apply Fin.ext
  rw [←Nat.mod_add_div i.val r,←Nat.mod_add_div j.val r,hrem,hdiv]


end
end Linnik2.Skew.Band.Mean

end

/- RowLead -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

variable {d m q : ℕ} {c : ℤ}

lemma freq (hm : 0 < m) (hq : 0 < q) (hu : Nat.Coprime 2 q) (d : ℕ) (hc : c ≠ 0) (z : ℤ) :
    (𝔼 i : Fin m, if q ∣ (c*((2:ℤ)^d)^i.val+z).natAbs then (1:ℝ) else 0) ≤
      c.natAbs * (1/(orderOf ((2:ZMod q)^d):ℝ) + 1/(m:ℝ)) := by
  have he : (0:ℝ) < m := by positivity
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,sum_boole,div_le_iff₀ he]
  refine (Nat.cast_le.mpr (count_freq (m:=m) hq hu d hc z)).trans ?_
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul_of_nonneg_right (add_le_add_left Nat.cast_div_le _)
    (Nat.cast_nonneg _)).trans_eq ?_
  rw [mul_assoc,add_mul,add_mul,one_div_mul_cancel he.ne']
  ring

def lead {m k : ℕ} (i : Fin m) (v : Word m k) : Word m (k+1) :=
  (Fin.consEquiv (fun _ : Fin (k+1) => Fin m)) (i,v)

lemma mean_lead {k : ℕ} (f : Word m (k+1) → ℝ) :
    (𝔼 u, f u) = 𝔼 v : Word m k, 𝔼 i : Fin m, f (lead i v) := by
  let e := Fin.consEquiv (fun _ : Fin (k+1) => Fin m)
  apply Eq.trans (Fintype.expect_equiv e.symm f (fun x => f (e x))
    (fun i => by rw [e.apply_symm_apply]))
  rw [expect_comm (f:=fun v i => f (lead i v))]
  simpa only [univ_product_univ,lead,e] using expect_product univ univ (fun x => f (e x))

lemma step_lead {k : ℕ} (d : ℕ) (c : ℤ) (i : Fin m) (v : Word m k) (z : ℤ) :
    march d c 0 (lead i v) - z = c*((2:ℤ)^d)^i.val + (march d c 0 v - z) := by
  simp only [march,bits,Fin.sum_univ_succ,lead,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
  push_cast
  ring


end
end Linnik2.Skew.Band.Mean

end

/- RowUnion -/
section
namespace Linnik2.Skew.Band.Mean
open Finset Real Filter
open scoped Topology
open scoped BigOperators
noncomputable section

variable {d m k : ℕ} {c : ℤ}

lemma little_shift (hm : d+1+2*c.natAbs*k ≤ m) (u v : Word m k) :
    (march d c 0 u - march d c 0 v).natAbs ≤ 2^(m^2) := by
  have hd : d+1 ≤ m := by omega
  have hc : 2*c.natAbs*k ≤ m := by omega
  refine (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add (block_cap d c u) (block_cap d c v)).trans ?_)
  calc
    _ = 2*c.natAbs*k * 2^(d*m) := by ring
    _ ≤ 2^m * 2^(d*m) := Nat.mul_le_mul_right _ (hc.trans m.lt_two_pow_self.le)
    _ ≤ _ := by
      rw [←pow_add,sq,show m+d*m = (d+1)*m by ring]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right _ hd)

lemma small_primes {n : ℕ} (hn : n ≤ 2^(m^2)) : n.primeFactors.card ≤ m^2 := by
  rcases n.eq_zero_or_pos with rfl|hp
  · simp
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  refine (pow_card_le_prod n.primeFactors id 2 (fun p h =>
    (Nat.prime_of_mem_primeFactors h).two_le)).trans ?_
  exact (Nat.le_of_dvd hp n.prod_primeFactors_dvd).trans hn

theorem pool {Z : Fin m → ℤ} (hZ : ∀ i, (Z i).natAbs ≤ 2^(m^2)) (hm : 1 ≤ m) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime) ∧ s.card ≤ m^4 ∧
      ∀ i, (Z i).natAbs.primeFactors ⊆ s := by
  let S (i : Fin m) := (Z i).natAbs.primeFactors
  refine ⟨univ.biUnion S,?_,?_,fun i _ e => mem_biUnion.mpr ⟨i,mem_univ _,e⟩⟩
  · intro p h
    obtain ⟨i,_,e⟩ := mem_biUnion.mp h
    exact Nat.prime_of_mem_primeFactors e
  · refine card_biUnion_le.trans ((sum_le_sum (fun i _ => small_primes (hZ i))).trans ?_)
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact (show m*m^2 = m^3 by ring).le.trans (Nat.pow_le_pow_right hm (by decide))


end
end Linnik2.Skew.Band.Mean

end

/- RowOrders -/
section
/- Adapted from the OrdersOfTwo proofs in Conjectures.Goldbach.
   BlueLinnikSubpowerTripleVariance. Only the indicated self-contained
   arguments are used. The full package also imports the binary arc proof. -/

/- RowOrderAlg -/
section

/-!
# Orders of powers of two modulo odd primes

For `d : ℕ`, an odd prime `p`, and a finite set `t` of odd primes, this module studies the
multiplicative order of `2 ^ d` in `ZMod p` and in `ZMod (∏ p ∈ t, p)`. It proves:

* `RowOrder.orderOf_prod_pos`: the order of `2 ^ d` modulo a product of odd primes is positive;
* `RowOrder.orderOf_dvd_orderOf_prod`: the order modulo a prime factor `p ∈ t` divides the
  order modulo the product;
* `RowOrder.dvd_two_pow_mul_orderOf_sub_one`: `p ∣ 2 ^ (d * ord) - 1`, where `ord` is the order
  of `2 ^ d` modulo `p`;
* `RowOrder.two_le_orderOf`: `2 ≤ ord` whenever `p` does not divide `2 ^ d - 1`;
* `RowOrder.pow_factorization_succ_dvd_sub_one`: if a prime `ℓ` divides the order of `2 ^ d`
  modulo `p` (with `d > 0`), then `ℓ ^ (v_ℓ(d) + 1) ∣ p - 1`.

The arguments are elementary and only use standard results from Mathlib: orders of elements
(`orderOf_pow'`, `orderOf_map_dvd`, `orderOf_units`), units of `ZMod`, Fermat's little theorem
(`ZMod.orderOf_dvd_card_sub_one`) and `Nat.factorization`.
-/

namespace RowOrder.Alg

/-- `2` is coprime to a product of odd primes. -/
theorem coprime_two_prod (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime ∧ p ≠ 2) :
    Nat.Coprime 2 (∏ p ∈ t, p) :=
  Nat.Coprime.prod_right fun p hp =>
    (Nat.coprime_primes Nat.prime_two (ht p hp).1).mpr (ht p hp).2.symm

/-- The order of `2 ^ d` in `ZMod q` is positive when `q ≠ 0` is odd. -/
theorem orderOf_two_pow_pos_of_coprime {q : ℕ} (hq : q ≠ 0) (hc : Nat.Coprime 2 q) (d : ℕ) :
    0 < orderOf ((2 : ZMod q) ^ d) := by
  have : NeZero q := ⟨hq⟩
  have h2 : (((ZMod.unitOfCoprime 2 hc) ^ d : (ZMod q)ˣ) : ZMod q) = (2 : ZMod q) ^ d := by
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
  rw [← h2, orderOf_units]
  exact orderOf_pos _

/-- If `m ∣ n`, the order of `2 ^ d` in `ZMod m` divides its order in `ZMod n`. -/
theorem orderOf_two_pow_dvd_of_dvd {m n : ℕ} (h : m ∣ n) (d : ℕ) :
    orderOf ((2 : ZMod m) ^ d) ∣ orderOf ((2 : ZMod n) ^ d) := by
  apply orderOf_dvd_of_pow_eq_one
  have h1 := congrArg (ZMod.castHom h (ZMod m)) (pow_orderOf_eq_one ((2 : ZMod n) ^ d))
  rwa [map_pow, map_pow, map_ofNat, map_one] at h1

/-- In any `ZMod n`, if `(2 : ZMod n) ^ k = 1` then `n ∣ 2 ^ k - 1`. -/
theorem dvd_two_pow_sub_one_of_eq_one {n k : ℕ} (h : (2 : ZMod n) ^ k = 1) :
    n ∣ 2 ^ k - 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one, h, sub_self]

/-- For an odd prime `p`, `(2 : ZMod p) ≠ 0`. -/
theorem two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) h') hp.two_le)

/-- If a prime `ℓ` divides `e / gcd e d` with `e, d ≠ 0`, then `ℓ ^ (v_ℓ(d) + 1) ∣ e`. -/
theorem pow_factorization_succ_dvd_of_dvd_div_gcd {e d ℓ : ℕ} (he : e ≠ 0) (hd : d ≠ 0)
    (hℓ : ℓ.Prime) (h : ℓ ∣ e / Nat.gcd e d) : ℓ ^ (d.factorization ℓ + 1) ∣ e := by
  have hge : Nat.gcd e d ∣ e := Nat.gcd_dvd_left e d
  have hg : 0 < Nat.gcd e d := Nat.gcd_pos_of_pos_left d (Nat.pos_of_ne_zero he)
  have hm : e / Nat.gcd e d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero he) hge) hg).ne'
  have h1 : 1 ≤ (e / Nat.gcd e d).factorization ℓ := (hℓ.dvd_iff_one_le_factorization hm).mp h
  rw [Nat.factorization_div hge, Finsupp.tsub_apply, Nat.factorization_gcd he hd,
    Finsupp.inf_apply] at h1
  rw [hℓ.pow_dvd_iff_le_factorization he]
  rcases le_total (e.factorization ℓ) (d.factorization ℓ) with hle | hle
  · rw [inf_of_le_left hle] at h1
    omega
  · rw [inf_of_le_right hle] at h1
    omega

end RowOrder.Alg

namespace RowOrder

open RowOrder.Alg

theorem orderOf_prod_pos (d : ℕ) (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime ∧ p ≠ 2) :
    0 < orderOf ((2 : ZMod (∏ p ∈ t, p)) ^ d) :=
  orderOf_two_pow_pos_of_coprime
    (Finset.prod_ne_zero_iff.mpr fun p hp => (ht p hp).1.ne_zero) (coprime_two_prod t ht) d

theorem orderOf_dvd_orderOf_prod (d : ℕ) (t : Finset ℕ) (_ht : ∀ p ∈ t, p.Prime ∧ p ≠ 2)
    {p : ℕ} (hp : p ∈ t) :
    orderOf ((2 : ZMod p) ^ d) ∣ orderOf ((2 : ZMod (∏ q ∈ t, q)) ^ d) :=
  orderOf_two_pow_dvd_of_dvd (Finset.dvd_prod_of_mem (fun q => q) hp) d

theorem dvd_two_pow_mul_orderOf_sub_one (d : ℕ) {p : ℕ} (_hp : p.Prime) (_hp2 : p ≠ 2) :
    p ∣ 2 ^ (d * orderOf ((2 : ZMod p) ^ d)) - 1 := by
  apply dvd_two_pow_sub_one_of_eq_one
  rw [pow_mul, pow_orderOf_eq_one]

theorem two_le_orderOf (d : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpd : ¬ p ∣ 2 ^ d - 1) :
    2 ≤ orderOf ((2 : ZMod p) ^ d) := by
  have := Fact.mk hp
  have hne : (2 : ZMod p) ^ d ≠ 0 := pow_ne_zero d (two_ne_zero_zmod hp hp2)
  have hdvd : orderOf ((2 : ZMod p) ^ d) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hne
  have hp1 : 0 < p - 1 := by
    have := hp.two_le
    omega
  have hpos : 0 < orderOf ((2 : ZMod p) ^ d) := Nat.pos_of_dvd_of_pos hdvd hp1
  have hne1 : orderOf ((2 : ZMod p) ^ d) ≠ 1 := fun h1 =>
    hpd (dvd_two_pow_sub_one_of_eq_one (orderOf_eq_one_iff.mp h1))
  omega

theorem pow_factorization_succ_dvd_sub_one {d : ℕ} (hd : 0 < d) {p ℓ : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓn : ℓ ∣ orderOf ((2 : ZMod p) ^ d)) :
    ℓ ^ (d.factorization ℓ + 1) ∣ p - 1 := by
  have := Fact.mk hp
  have he : orderOf (2 : ZMod p) ∣ p - 1 :=
    ZMod.orderOf_dvd_card_sub_one (two_ne_zero_zmod hp hp2)
  have hp1 : p - 1 ≠ 0 := by
    have := hp.two_le
    omega
  have he0 : orderOf (2 : ZMod p) ≠ 0 := fun h0 => hp1 (Nat.eq_zero_of_zero_dvd (h0 ▸ he))
  rw [orderOf_pow' _ hd.ne'] at hℓn
  exact dvd_trans (pow_factorization_succ_dvd_of_dvd_div_gcd he0 hd.ne' hℓ hℓn) he

end RowOrder

end

/- RowOrderMertens -/
section

/-!
# A Mertens-type upper bound for reciprocal sums of primes

This module proves `RowOrder.sum_inv_prime_le_of_card_le`: if `S` is a finite set of primes
with at most `2 ^ K` elements and `1 ≤ K`, then `∑ p ∈ S, 1 / p ≤ 6 + 4 * log K`.

Proof outline.
* Primes `p ∈ S` with `Nat.log 2 p > K` satisfy `2 ^ K ≤ p`, so together they contribute
  at most `#S / 2 ^ K ≤ 1`.
* The remaining primes are grouped into dyadic blocks `k = Nat.log 2 p ∈ [1, K]`, so that
  `2 ^ k ≤ p < 2 ^ (k + 1)`.  For a block `B`, Chebyshev's bound gives
  `#B * (k * log 2) ≤ ∑ p ∈ B, log p ≤ θ (2 ^ (k + 1)) ≤ log 4 * 2 ^ (k + 1)`,
  hence `#B * k ≤ 4 * 2 ^ k` and the block contributes at most `#B / 2 ^ k ≤ 4 / k`.
* Summing over blocks, `∑ k ∈ [1, K], 4 / k = 4 * harmonic K ≤ 4 * (1 + log K)`.

The Chebyshev input `Chebyshev.theta_le_log4_mul_x` and the description of `θ` as a sum
of `log p` over primes (`Chebyshev.theta_eq_sum_primesLE_log`) are taken from Mathlib's
`Mathlib/NumberTheory/Chebyshev.lean`; the block-counting argument is adapted from the
elementary Chebyshev estimates there.  The harmonic bound is Mathlib's
`harmonic_le_one_add_log`.
-/

namespace RowOrder.Mertens

open Finset

/-- A dyadic block of primes with `Nat.log 2 p = k` (`k ≥ 1`) contributes at most `4 / k`. -/
theorem block_sum_le (F : Finset ℕ) (k : ℕ) (hk : 1 ≤ k) (hF : ∀ p ∈ F, p.Prime)
    (hlog : ∀ p ∈ F, Nat.log 2 p = k) :
    ∑ p ∈ F, (1 : ℝ) / (p : ℝ) ≤ 4 / (k : ℝ) := by
  have hge : ∀ p ∈ F, 2 ^ k ≤ p := by
    intro p hp
    have h := Nat.pow_log_le_self 2 (hF p hp).ne_zero
    rw [hlog p hp] at h
    exact h
  have hlt : ∀ p ∈ F, p < 2 ^ (k + 1) := by
    intro p hp
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
    rw [hlog p hp] at h
    exact h
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlower : (F.card : ℝ) * ((k : ℝ) * Real.log 2) ≤ ∑ p ∈ F, Real.log (p : ℝ) := by
    rw [← nsmul_eq_mul]
    apply card_nsmul_le_sum
    intro p hp
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hge p hp)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hchain : (F.card : ℝ) * ((k : ℝ) * Real.log 2) ≤ 2 * Real.log 2 * (2 : ℝ) ^ (k + 1) := by
    calc (F.card : ℝ) * ((k : ℝ) * Real.log 2) ≤ ∑ p ∈ F, Real.log (p : ℝ) := hlower
      _ ≤ ∑ p ∈ Nat.primesLE (2 ^ (k + 1)), Real.log (p : ℝ) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            rw [Nat.mem_primesLE]
            exact ⟨(hlt p hp).le, hF p hp⟩
          · intro p _ _
            exact Real.log_natCast_nonneg p
      _ = Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ) :=
          (Chebyshev.theta_eq_sum_primesLE_log _).symm
      _ ≤ Real.log 4 * ((2 ^ (k + 1) : ℕ) : ℝ) :=
          Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)
      _ = 2 * Real.log 2 * (2 : ℝ) ^ (k + 1) := by
          rw [hlog4]
          norm_num
  have hcard : (F.card : ℝ) * (k : ℝ) ≤ 4 * (2 : ℝ) ^ k := by
    have h' : ((F.card : ℝ) * (k : ℝ)) * Real.log 2 ≤ (4 * (2 : ℝ) ^ k) * Real.log 2 := by
      calc ((F.card : ℝ) * (k : ℝ)) * Real.log 2
          = (F.card : ℝ) * ((k : ℝ) * Real.log 2) := by ring
        _ ≤ 2 * Real.log 2 * (2 : ℝ) ^ (k + 1) := hchain
        _ = (4 * (2 : ℝ) ^ k) * Real.log 2 := by ring
    exact le_of_mul_le_mul_right h' hlog2
  have hsum : ∑ p ∈ F, (1 : ℝ) / (p : ℝ) ≤ (F.card : ℝ) * (1 / (2 : ℝ) ^ k) := by
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro p hp
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast hge p hp
  calc ∑ p ∈ F, (1 : ℝ) / (p : ℝ) ≤ (F.card : ℝ) * (1 / (2 : ℝ) ^ k) := hsum
    _ ≤ 4 / (k : ℝ) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hkpos]
      exact hcard

end RowOrder.Mertens

namespace RowOrder

open Finset

theorem sum_inv_prime_le_of_card_le (S : Finset ℕ) (K : ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hcard : S.card ≤ 2 ^ K) (hK : 1 ≤ K) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ 6 + 4 * Real.log (K : ℝ) := by
  -- The hypothesis `hK` is not needed by the argument below; it is recorded for the API.
  have _hK : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  have htail : ∑ p ∈ S with ¬ Nat.log 2 p < K + 1, (1 : ℝ) / (p : ℝ) ≤ 1 := by
    calc ∑ p ∈ S with ¬ Nat.log 2 p < K + 1, (1 : ℝ) / (p : ℝ)
        ≤ ((S.filter (fun p => ¬ Nat.log 2 p < K + 1)).card : ℝ) * (1 / (2 : ℝ) ^ K) := by
          rw [← nsmul_eq_mul]
          apply sum_le_card_nsmul
          intro p hp
          obtain ⟨hpS, hplog⟩ := mem_filter.mp hp
          apply one_div_le_one_div_of_le (by positivity)
          have h1 : 2 ^ K ≤ 2 ^ Nat.log 2 p := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h2 := Nat.pow_log_le_self 2 (hS p hpS).ne_zero
          exact_mod_cast h1.trans h2
      _ ≤ (S.card : ℝ) * (1 / (2 : ℝ) ^ K) := by
          gcongr
          exact filter_subset _ _
      _ ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]
          exact_mod_cast hcard
  have hhead : ∑ p ∈ S with Nat.log 2 p < K + 1, (1 : ℝ) / (p : ℝ)
      ≤ 4 * (1 + Real.log (K : ℝ)) := by
    have hmaps : ∀ p ∈ S.filter (fun p => Nat.log 2 p < K + 1), Nat.log 2 p ∈ Icc 1 K := by
      intro p hp
      obtain ⟨hpS, hplog⟩ := mem_filter.mp hp
      have hpos : 0 < Nat.log 2 p := Nat.log_pos (by norm_num) (hS p hpS).two_le
      rw [mem_Icc]
      omega
    rw [← sum_fiberwise_of_maps_to hmaps]
    calc _ ≤ ∑ k ∈ Icc 1 K, 4 / (k : ℝ) := by
          apply sum_le_sum
          intro k hk
          apply Mertens.block_sum_le _ k (mem_Icc.mp hk).1
          · intro p hp
            exact hS p (mem_filter.mp (mem_filter.mp hp).1).1
          · intro p hp
            exact (mem_filter.mp hp).2
      _ = 4 * (harmonic K : ℝ) := by
          simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, mul_sum,
            div_eq_mul_inv]
      _ ≤ 4 * (1 + Real.log (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_le_one_add_log K) (by norm_num)
  calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
      = (∑ p ∈ S with Nat.log 2 p < K + 1, (1 : ℝ) / (p : ℝ))
        + ∑ p ∈ S with ¬ Nat.log 2 p < K + 1, (1 : ℝ) / (p : ℝ) :=
        (sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ 4 * (1 + Real.log (K : ℝ)) + 1 := add_le_add hhead htail
    _ ≤ 6 + 4 * Real.log (K : ℝ) := by
      linarith

end RowOrder

end

/- RowOrderComb -/
section

/-!
# Combinatorial powerset bounds for the order tail

This module proves three elementary inequalities for sums over the powerset of a finite
set `s` of natural numbers.

* `RowOrder.head_bound`: if every element of `s \ F` has a prime witness `f p` dividing
  `n p`, and `n p ∣ N t` for `p ∈ t`, then the weighted sum of `1 / N t` factorizes over
  `F` and over the fibers of `f`.
* `RowOrder.tail_bound`: the part of the sum with `T 0 < N t ≤ T K` is bounded by
  grouping the subsets by the scale `T k < N t ≤ T (k + 1)`.
* `RowOrder.split_bound`: the powerset of `s` is covered by the subsets of
  `{p ∈ s | n p ≤ T}` and the subsets with `T < N t`.

The proofs only use standard Mathlib results on finite sums and products
(`Finset.prod_one_add`, `Finset.sum_powerset_insert`, `Finset.prod_primes_dvd`, ...).
-/

namespace RowOrder.Comb

/-- Sum over the powerset of a disjoint union, as a double sum. -/
theorem sum_powerset_union (A B : Finset ℕ) :
    Disjoint A B → ∀ g : Finset ℕ → ℝ,
      ∑ t ∈ (A ∪ B).powerset, g t = ∑ u ∈ A.powerset, ∑ v ∈ B.powerset, g (u ∪ v) := by
  induction B using Finset.induction_on with
  | empty => intro _ g; simp
  | insert x B hx ih =>
    intro hAB g
    have hxA : x ∉ A := fun h => Finset.disjoint_left.1 hAB h (Finset.mem_insert_self x B)
    have hAB' : Disjoint A B := Finset.disjoint_of_subset_right (Finset.subset_insert x B) hAB
    have hxAB : x ∉ A ∪ B := by
      rw [Finset.mem_union, not_or]
      exact ⟨hxA, hx⟩
    rw [Finset.union_insert, Finset.sum_powerset_insert hxAB, ih hAB' g,
      ih hAB' (fun t => g (insert x t)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_powerset_insert hx]
    congr 1
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.union_insert]

/-- The fiber identity: summing over subsets `v ⊆ R`, with weight `c ℓ` for every value
`ℓ` of `f` on `v`, factorizes over the values of `f`. -/
theorem sum_prod_image_fiber (a c : ℕ → ℝ) (f : ℕ → ℕ) (L : Finset ℕ) :
    ∀ R : Finset ℕ, R.image f ⊆ L →
      ∑ v ∈ R.powerset, (∏ p ∈ v, a p) * ∏ ℓ ∈ v.image f, c ℓ =
        ∏ ℓ ∈ L, (1 + c ℓ * ((∏ p ∈ R.filter (fun p => f p = ℓ), (1 + a p)) - 1)) := by
  induction L using Finset.induction_on with
  | empty =>
    intro R hR
    have hR0 : R = ∅ := Finset.image_eq_empty.1 (Finset.subset_empty.1 hR)
    subst hR0
    simp
  | insert ℓ₀ L hℓ₀ ih =>
    intro R hR
    have hsplit : R = R.filter (fun p => ¬ f p = ℓ₀) ∪ R.filter (fun p => f p = ℓ₀) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint (R.filter (fun p => ¬ f p = ℓ₀)) (R.filter (fun p => f p = ℓ₀)) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
    have himg : (R.filter (fun p => ¬ f p = ℓ₀)).image f ⊆ L := by
      intro ℓ hℓ
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hℓ
      have hpR := Finset.mem_filter.1 hp
      have hmem : f p ∈ insert ℓ₀ L := hR (Finset.mem_image_of_mem f hpR.1)
      rcases Finset.mem_insert.1 hmem with h | h
      · exact absurd h hpR.2
      · exact h
    have hfib : ∀ ℓ ∈ L, (R.filter (fun p => ¬ f p = ℓ₀)).filter (fun p => f p = ℓ) =
        R.filter (fun p => f p = ℓ) := by
      intro ℓ hℓ
      have hne : ℓ ≠ ℓ₀ := fun h => hℓ₀ (by rw [← h]; exact hℓ)
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun h => hne (h2.symm.trans h)⟩, h2⟩
    have hRHS : ∏ ℓ ∈ L, (1 + c ℓ * ((∏ p ∈ R.filter (fun p => f p = ℓ), (1 + a p)) - 1)) =
        ∏ ℓ ∈ L, (1 + c ℓ * ((∏ p ∈ (R.filter (fun p => ¬ f p = ℓ₀)).filter
          (fun p => f p = ℓ), (1 + a p)) - 1)) :=
      Finset.prod_congr rfl (fun ℓ hℓ => by rw [hfib ℓ hℓ])
    have hdec := sum_powerset_union _ _ hdisj
      (fun v => (∏ p ∈ v, a p) * ∏ ℓ ∈ v.image f, c ℓ)
    rw [← hsplit] at hdec
    have hinner : ∀ u ∈ (R.filter (fun p => ¬ f p = ℓ₀)).powerset,
        ∑ v ∈ (R.filter (fun p => f p = ℓ₀)).powerset,
          (∏ p ∈ u ∪ v, a p) * ∏ ℓ ∈ (u ∪ v).image f, c ℓ =
        ((∏ p ∈ u, a p) * ∏ ℓ ∈ u.image f, c ℓ) *
          ∑ v ∈ (R.filter (fun p => f p = ℓ₀)).powerset,
            (∏ p ∈ v, a p) * ∏ ℓ ∈ v.image f, c ℓ := by
      intro u hu
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      have huR := Finset.mem_powerset.1 hu
      have hvC := Finset.mem_powerset.1 hv
      have huv : Disjoint u v :=
        Finset.disjoint_of_subset_left huR (Finset.disjoint_of_subset_right hvC hdisj)
      have himuv : Disjoint (u.image f) (v.image f) := by
        rw [Finset.disjoint_left]
        intro ℓ h1 h2
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨q, hq, hqp⟩ := Finset.mem_image.1 h2
        have hp' := (Finset.mem_filter.1 (huR hp)).2
        have hq' := (Finset.mem_filter.1 (hvC hq)).2
        exact hp' (hqp.symm.trans hq')
      rw [Finset.prod_union huv, Finset.image_union, Finset.prod_union himuv]
      ring
    have hS : ∑ v ∈ (R.filter (fun p => f p = ℓ₀)).powerset,
          (∏ p ∈ v, a p) * ∏ ℓ ∈ v.image f, c ℓ =
        1 + c ℓ₀ * ((∏ p ∈ R.filter (fun p => f p = ℓ₀), (1 + a p)) - 1) := by
      have h0 : (∅ : Finset ℕ) ∈ (R.filter (fun p => f p = ℓ₀)).powerset :=
        Finset.empty_mem_powerset _
      rw [← Finset.add_sum_erase _ _ h0, Finset.prod_one_add, ← Finset.add_sum_erase _ _ h0]
      simp only [Finset.prod_empty, Finset.image_empty, mul_one, add_sub_cancel_left]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      have hv0 : v ≠ ∅ := Finset.ne_of_mem_erase hv
      have hvC := Finset.mem_powerset.1 (Finset.mem_of_mem_erase hv)
      have hvimg : v.image f = {ℓ₀} := by
        apply Finset.eq_singleton_iff_unique_mem.2
        obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.2 hv0
        refine ⟨?_, ?_⟩
        · have hqC := (Finset.mem_filter.1 (hvC hq)).2
          rw [← hqC]
          exact Finset.mem_image_of_mem f hq
        · intro x hx
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
          exact (Finset.mem_filter.1 (hvC hp)).2
      rw [hvimg, Finset.prod_singleton, mul_comm]
    rw [Finset.prod_insert hℓ₀, hRHS, ← ih _ himg, hdec, Finset.sum_congr rfl hinner,
      ← Finset.sum_mul, hS, mul_comm]

end RowOrder.Comb

namespace RowOrder

theorem head_bound (s F : Finset ℕ) (a : ℕ → ℝ) (f n : ℕ → ℕ) (N : Finset ℕ → ℕ)
    (ha : ∀ p ∈ s, 0 ≤ a p) (hF : F ⊆ s)
    (hf : ∀ p ∈ s \ F, (f p).Prime ∧ f p ∣ n p)
    (hN : ∀ t ⊆ s, 0 < N t)
    (hdvd : ∀ t ⊆ s, ∀ p ∈ t, n p ∣ N t) :
    ∑ t ∈ s.powerset, (∏ p ∈ t, a p) / (N t : ℝ) ≤
      (∏ p ∈ F, (1 + a p)) *
        ∏ ℓ ∈ (s \ F).image f,
          (1 + ((∏ p ∈ (s \ F).filter (fun p => f p = ℓ), (1 + a p)) - 1) / (ℓ : ℝ)) := by
  have step1 : ∀ t ∈ s.powerset, (∏ p ∈ t, a p) / (N t : ℝ) ≤
      (∏ p ∈ t, a p) * ∏ ℓ ∈ (t \ F).image f, ((ℓ : ℝ))⁻¹ := by
    intro t ht
    have hts : t ⊆ s := Finset.mem_powerset.1 ht
    have hprod : 0 ≤ ∏ p ∈ t, a p := Finset.prod_nonneg (fun p hp => ha p (hts hp))
    have hwit : ∀ ℓ ∈ (t \ F).image f, ℓ.Prime ∧ ℓ ∣ N t := by
      intro ℓ hℓ
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hℓ
      have hp' := Finset.mem_sdiff.1 hp
      have hpsF : p ∈ s \ F := Finset.mem_sdiff.2 ⟨hts hp'.1, hp'.2⟩
      exact ⟨(hf p hpsF).1, (hf p hpsF).2.trans (hdvd t hts p hp'.1)⟩
    have hdiv : (∏ ℓ ∈ (t \ F).image f, ℓ) ∣ N t :=
      Finset.prod_primes_dvd _ (fun ℓ hℓ => (hwit ℓ hℓ).1.prime) (fun ℓ hℓ => (hwit ℓ hℓ).2)
    have hle : (∏ ℓ ∈ (t \ F).image f, ℓ) ≤ N t := Nat.le_of_dvd (hN t hts) hdiv
    have hpos : 0 < ∏ ℓ ∈ (t \ F).image f, ℓ := Nat.pos_of_dvd_of_pos hdiv (hN t hts)
    rw [div_eq_mul_inv, Finset.prod_inv_distrib, ← Nat.cast_prod]
    refine mul_le_mul_of_nonneg_left ?_ hprod
    apply inv_anti₀ (by exact_mod_cast hpos)
    exact_mod_cast hle
  calc ∑ t ∈ s.powerset, (∏ p ∈ t, a p) / (N t : ℝ)
      ≤ ∑ t ∈ s.powerset, (∏ p ∈ t, a p) * ∏ ℓ ∈ (t \ F).image f, ((ℓ : ℝ))⁻¹ :=
        Finset.sum_le_sum step1
    _ = (∏ p ∈ F, (1 + a p)) *
          ∑ v ∈ (s \ F).powerset, (∏ p ∈ v, a p) * ∏ ℓ ∈ v.image f, ((ℓ : ℝ))⁻¹ := by
        have hs : s = F ∪ (s \ F) := (Finset.union_sdiff_of_subset hF).symm
        have hdec := Comb.sum_powerset_union F (s \ F) Finset.disjoint_sdiff
          (fun t => (∏ p ∈ t, a p) * ∏ ℓ ∈ (t \ F).image f, ((ℓ : ℝ))⁻¹)
        rw [← hs] at hdec
        rw [hdec, Finset.prod_one_add, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun v hv => ?_))
        have huF : u ⊆ F := Finset.mem_powerset.1 hu
        have hvR : v ⊆ s \ F := Finset.mem_powerset.1 hv
        have huv : Disjoint u v :=
          Finset.disjoint_of_subset_left huF (Finset.disjoint_of_subset_right hvR
            Finset.disjoint_sdiff)
        have hsd : (u ∪ v) \ F = v := by
          ext p
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · exact absurd (huF h1) h2
            · exact h1
          · intro h1
            exact ⟨Or.inr h1, (Finset.mem_sdiff.1 (hvR h1)).2⟩
        rw [Finset.prod_union huv, hsd]
        ring
    _ = _ := by
        rw [Comb.sum_prod_image_fiber a (fun ℓ => ((ℓ : ℝ))⁻¹) f ((s \ F).image f) (s \ F)
          (Finset.Subset.refl _)]
        congr 1
        refine Finset.prod_congr rfl (fun ℓ _ => ?_)
        rw [div_eq_inv_mul]

theorem tail_bound (s : Finset ℕ) (a : ℕ → ℝ) (n : ℕ → ℕ) (N : Finset ℕ → ℕ) (T : ℕ → ℕ)
    (K : ℕ) (ha : ∀ p ∈ s, 0 ≤ a p) (hN : ∀ t ⊆ s, 0 < N t)
    (hdvd : ∀ t ⊆ s, ∀ p ∈ t, n p ∣ N t)
    (hT : Monotone T) (hT0 : 0 < T 0) (hK : ∀ t ⊆ s, N t ≤ T K) :
    ∑ t ∈ s.powerset.filter (fun t => T 0 < N t), (∏ p ∈ t, a p) / (N t : ℝ) ≤
      ∑ k ∈ Finset.range K,
        (∏ p ∈ s.filter (fun p => n p ≤ T (k + 1)), (1 + a p)) / (T k : ℝ) := by
  have hex : ∀ m K' : ℕ, T 0 < m → m ≤ T K' → ∃ k < K', T k < m ∧ m ≤ T (k + 1) := by
    intro m K'
    induction K' with
    | zero =>
      intro h1 h2
      exact absurd h2 (not_le.2 h1)
    | succ j ih =>
      intro h1 h2
      by_cases hj : m ≤ T j
      · obtain ⟨k, hk, hk'⟩ := ih h1 hj
        exact ⟨k, Nat.lt_succ_of_lt hk, hk'⟩
      · exact ⟨j, Nat.lt_succ_self j, not_le.1 hj, h2⟩
  have step : ∀ t ∈ s.powerset.filter (fun t => T 0 < N t), (∏ p ∈ t, a p) / (N t : ℝ) ≤
      ∑ k ∈ Finset.range K,
        (if (T k < N t ∧ N t ≤ T (k + 1)) then (∏ p ∈ t, a p) / (T k : ℝ) else 0) := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_powerset] at ht
    obtain ⟨k, hk, hk1, hk2⟩ := hex (N t) K ht.2 (hK t ht.1)
    have hnn : 0 ≤ ∏ p ∈ t, a p := Finset.prod_nonneg (fun p hp => ha p (ht.1 hp))
    have hTk : (0 : ℝ) < T k := by exact_mod_cast lt_of_lt_of_le hT0 (hT (Nat.zero_le k))
    have hnn' : ∀ j ∈ Finset.range K,
        0 ≤ (if (T j < N t ∧ N t ≤ T (j + 1)) then (∏ p ∈ t, a p) / (T j : ℝ) else 0) := by
      intro j _
      split_ifs
      · exact div_nonneg hnn (Nat.cast_nonneg _)
      · exact le_refl 0
    have key := Finset.single_le_sum hnn' (Finset.mem_range.2 hk)
    rw [ite_eq_left ⟨hk1, hk2⟩] at key
    exact (div_le_div_of_nonneg_left hnn hTk (by exact_mod_cast hk1.le)).trans key
  calc ∑ t ∈ s.powerset.filter (fun t => T 0 < N t), (∏ p ∈ t, a p) / (N t : ℝ)
      ≤ ∑ t ∈ s.powerset.filter (fun t => T 0 < N t), ∑ k ∈ Finset.range K,
          (if (T k < N t ∧ N t ≤ T (k + 1)) then (∏ p ∈ t, a p) / (T k : ℝ) else 0) :=
        Finset.sum_le_sum step
    _ = ∑ k ∈ Finset.range K, ∑ t ∈ s.powerset.filter (fun t => T 0 < N t),
          (if (T k < N t ∧ N t ≤ T (k + 1)) then (∏ p ∈ t, a p) / (T k : ℝ) else 0) :=
        Finset.sum_comm
    _ ≤ _ := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        rw [← Finset.sum_filter, Finset.prod_one_add, Finset.sum_div]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_powerset] at ht
          rw [Finset.mem_powerset]
          intro p hp
          rw [Finset.mem_filter]
          exact ⟨ht.1.1 hp, (Nat.le_of_dvd (hN t ht.1.1) (hdvd t ht.1.1 p hp)).trans ht.2.2⟩
        · intro t ht _
          have hts : t ⊆ s := (Finset.mem_powerset.1 ht).trans (Finset.filter_subset _ _)
          exact div_nonneg (Finset.prod_nonneg (fun p hp => ha p (hts hp))) (Nat.cast_nonneg _)

theorem two_le_two_pow {k : ℕ} (hk : 1 ≤ k) : 2 ≤ 2 ^ k := by
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk


theorem card_le_of_dvd_two_pow (d N : ℕ) (S : Finset ℕ) (hd : 1 ≤ d)
    (hS : ∀ p ∈ S, p.Prime ∧ ∃ h, 1 ≤ h ∧ h ≤ N ∧ p ∣ 2 ^ (d * h) - 1) :
    S.card ≤ d * N ^ 2 := by
  have hBpos : 0 < ∏ h ∈ Finset.Icc 1 N, (2 ^ (d * h) - 1) := by
    apply Finset.prod_pos
    intro h hh
    have h1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have := two_le_two_pow (Nat.mul_pos hd h1)
    omega
  have hdvd : ∏ p ∈ S, p ∣ ∏ h ∈ Finset.Icc 1 N, (2 ^ (d * h) - 1) := by
    apply Finset.prod_primes_dvd
    · intro a ha
      exact (hS a ha).1.prime
    · intro a ha
      obtain ⟨h, h1, hN, hdiv⟩ := (hS a ha).2
      exact hdiv.trans
        (Finset.dvd_prod_of_mem (fun h => 2 ^ (d * h) - 1) (Finset.mem_Icc.mpr ⟨h1, hN⟩))
  have h1 : 2 ^ S.card ≤ ∏ p ∈ S, p :=
    Finset.pow_card_le_prod S (fun p => p) 2 (fun p hp => (hS p hp).1.two_le)
  have h2 : ∏ p ∈ S, p ≤ ∏ h ∈ Finset.Icc 1 N, (2 ^ (d * h) - 1) := Nat.le_of_dvd hBpos hdvd
  have hsum : ∑ h ∈ Finset.Icc 1 N, d * h ≤ d * N ^ 2 := by
    calc ∑ h ∈ Finset.Icc 1 N, d * h ≤ ∑ _h ∈ Finset.Icc 1 N, d * N :=
          Finset.sum_le_sum fun h hh => Nat.mul_le_mul_left d (Finset.mem_Icc.mp hh).2
      _ = N * (d * N) := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
      _ = d * N ^ 2 := by ring
  have h3 : ∏ h ∈ Finset.Icc 1 N, (2 ^ (d * h) - 1) ≤ 2 ^ (d * N ^ 2) := by
    calc ∏ h ∈ Finset.Icc 1 N, (2 ^ (d * h) - 1) ≤ ∏ h ∈ Finset.Icc 1 N, 2 ^ (d * h) :=
          Finset.prod_le_prod fun h _ => Nat.sub_le _ _
      _ = 2 ^ (∑ h ∈ Finset.Icc 1 N, d * h) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ 2 ^ (d * N ^ 2) := Nat.pow_le_pow_right (by norm_num) hsum
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp (h1.trans (h2.trans h3))

end RowOrder

end

end
