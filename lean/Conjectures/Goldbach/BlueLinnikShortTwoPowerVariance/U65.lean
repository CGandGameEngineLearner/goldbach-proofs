import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U64
import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.R02
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger065 for the common LinnikFiveUnconditional environment.

/- CordEntropy -/
section
namespace Linnik2.Cord
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {x y r s t u v a b c : ℝ} {n i j d : ℕ}

lemma grad_le (n : ℕ) (hx : 0 ≤ x) : grad n (tanh x) ≤ x := by
  have hh := monotone_of_hasDerivAt_nonneg
    (f' := fun z => (Real.tanh z)^(2*n)) (grad_deriv n)
    (fun z => by change 0 ≤ (tanh z)^(2*n); rw [pow_mul]; positivity)
  have h := hh hx
  simp only [Real.tanh_zero,grad_zero,sub_zero] at h
  exact sub_nonneg.mp h

lemma positive_rest (n : ℕ) (hx : 0 ≤ x) : 0 ≤ rest n x := by
  have hh : MonotoneOn (rest n) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (f' := fun z => (1-tanh z^2)*(z-grad n (tanh z)))
      (fun z _ => (rest_deriv n z).continuousAt.continuousWithinAt)
      (fun z _ => (rest_deriv n z).hasDerivWithinAt) ?_
    intro z hz
    exact mul_nonneg (tan_pos z) (sub_nonneg.mpr (grad_le n (interior_subset hz)))
  have he : rest n 0 = 0 := by simp [rest,poly_zero]
  exact he.ge.trans (hh (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx)

theorem entropy (n : ℕ) (x : ℝ) :
    poly n (Real.tanh x^2) ≤ x*tanh x - log (cosh x) := by
  rcases le_total 0 x with h|h
  · exact sub_nonneg.mp (positive_rest n h)
  have hh := positive_rest n (neg_nonneg.mpr h)
  rw [rest,Real.tanh_neg,Real.cosh_neg,neg_mul_neg,neg_sq] at hh
  exact sub_nonneg.mp hh

end
end Linnik2.Cord

end

/- CordTangent -/
section
namespace Linnik2.Cord
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {x y r s t u v a b c : ℝ} {n i j d : ℕ}

lemma log_limit (n : ℕ) (hr : 0 ≤ r) (x t : ℝ) :
    log (cosh (2*slope n r*t*x)) ≤
      slope n r*(t*x)^2 + (slope n r*r - poly n r) := by
  let u := 2*slope n r*t*x
  have he : poly n r + slope n r*(tanh u^2-r) ≤ u*tanh u-log (cosh u) :=
    (support n (sq_nonneg _) hr).trans (entropy n _)
  have h := mul_nonneg (slope_nonneg hr n) (sq_nonneg (tanh u - t*x))
  change log (cosh u) ≤ _
  dsimp [u] at *
  linarith only [h,he]

lemma debt_nn (n : ℕ) (hr : 0 ≤ r) : 0 ≤ slope n r*r - poly n r := by
  have h := support n le_rfl hr
  rw [poly_zero] at h
  linarith only [h]

def tax (n : ℕ) (r t : ℝ) := slope n r*r - poly n r + slope n r*t^2/2

lemma tax_nn (n : ℕ) (hr : 0 ≤ r) (t : ℝ) : 0 ≤ tax n r t := add_nonneg (debt_nn n hr) (by have := slope_nonneg hr n; positivity)

lemma folded (n : ℕ) (hr : 0 ≤ r) (t x : ℝ) :
    let a := 2*slope n r*t*x
    let c := slope n r*t^2/2*(2*x^2-1) + tax n r t
    exp (a-c) + exp (-a-c) ≤ 2 := by
  intro a c
  have hl : log (cosh a) ≤ c := by
    unfold c tax a
    exact (log_limit n hr x t).trans_eq (by ring)
  rw [log_le_iff_le_exp (cosh_pos a),cosh_eq] at hl
  rw [exp_sub,exp_sub,←add_div]
  exact (div_le_iff₀ (exp_pos c)).mpr (by linarith only [hl])

end
end Linnik2.Cord

end

/- CordExact -/
section
namespace Linnik2.Cord
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {x y r s t u v a b c : ℝ} {n i j d : ℕ}

lemma denom_pos {Q : ℕ} (hQ : 0 < Q) (n : ℕ) : 0 < (denom Q n : ℝ) := by
  unfold denom
  exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (pow_pos hQ n)

lemma denom_step (Q n : ℕ) : denom Q (n+1) = denom Q n * ((2*n+1)*(2*n+2)*Q) := by
  unfold denom
  rw [show 2*(n+1)=2*n+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ,pow_succ]
  ring

lemma tilt_eq (P Q n : ℕ) (hQ : 0 < Q) :
    (tilt P Q n:ℝ) = denom Q n * slope n (P/Q) := by
  induction n with
  | zero => simp [tilt,slope]
  | succ n ih =>
    rw [tilt,denom_step,slope]
    push_cast
    rw [ih]
    unfold denom
    push_cast
    have h : (Q:ℝ) ≠ 0 := by positivity
    simp only [div_pow]
    field_simp

lemma debit_eq (P Q n : ℕ) (hQ : 0 < Q) :
    (debit P Q n:ℝ) = denom Q n * (slope n (P/Q)*(P/Q)-poly n (P/Q)) := by
  induction n with
  | zero => simp [debit,slope,poly]
  | succ n ih =>
    rw [debit,denom_step,slope,poly]
    push_cast
    rw [ih]
    unfold denom
    push_cast
    have h : (Q:ℝ) ≠ 0 := by positivity
    simp only [div_pow, pow_succ _ n]
    field_simp
    ring

end
end Linnik2.Cord

end

/- CordPrice -/
section
namespace Linnik2.Cord
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {x y r s t u v a b c : ℝ} {n i j d : ℕ}

def req (a c x y : ℝ) := a*x + 5*x^2 + c*(x-y)^2

def line (n : ℕ) (r t x y : ℝ) :=
  2*slope n r*t*x - slope n r*t^2/2*y - tax n r t

def ratio (x y : ℝ) := 2*x/(1+y)

def earn (n : ℕ) (x y : ℝ) := poly n (ratio x y*x)

lemma ratio_nn (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ ratio x y := by
  unfold ratio
  positivity

lemma line_tight (n : ℕ) (x : ℝ) (hy : 0 ≤ y) :
    line n (ratio x y*x) (ratio x y) x y = earn n x y := by
  unfold earn line ratio tax
  field_simp
  ring

lemma line_le (n : ℕ) (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) (t : ℝ) :
    line n r t x y ≤ earn n x y := by
  have h := support n (mul_nonneg (ratio_nn hx hy) hx) hr
  have he : 2*t*x - t^2/2*(1+y) ≤ ratio x y*x := by
    unfold ratio
    field_simp
    linarith only [sq_nonneg (2*x-t*(1+y))]
  unfold line tax earn
  linarith only [h,mul_le_mul_of_nonneg_left he (slope_nonneg hr n)]

end
end Linnik2.Cord

end

/- CordPoint -/
section
namespace Linnik2.Cord
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {x y r s t u v a b c : ℝ} {n i j d : ℕ}

lemma point_algebra {N M A C L E U V K B D u v i j : ℝ}
    (hN : 0 < N) (hM : 0 < M) (hv : 0 < v) (hD : 0 < D)
    (h : (A*i*N+5*M*i^2+C*(i^2+j^2)+U*N^2)*(2*D*v^2)
     + L*N*(K*u^2*(N+j)+2*v^2*N*B) ≤
    (2*M*i*N+2*C*i*j+(E+V)*N^2)*(2*D*v^2) + L*N*(4*K*u*v*i)) :
    req (A/M-2) (C/M) (i/N) (j/N) + U/M ≤
      L/M * (2*(K/D)*(u/v)*(i/N) - (K/D)*(u/v)^2/2*(1+j/N) - B/D) +
        E/M + V/M := by
  unfold req
  field_simp
  linarith only [h]

lemma point_sound {N M A C L E U V P Q u v i j n : ℕ}
    (hN : 0 < N) (hM : 0 < M) (hv : 0 < v) (hQ : 0 < Q)
    (h : point N M A C L E U V (tilt P Q n) (debit P Q n) (denom Q n) u v i j = true) :
    req (A/M-2) (C/M) (i/N) (j/N) + (U:ℝ)/M ≤
      (L:ℝ)/M * line n (P/Q) (u/v) (i/N) (j/N) + (E:ℝ)/M + (V:ℝ)/M := by
  simp only [point,decide_eq_true_eq] at h
  have hp := point_algebra (A:=(A:ℝ)) (C:=(C:ℝ)) (L:=(L:ℝ)) (E:=(E:ℝ))
    (U:=(U:ℝ)) (V:=(V:ℝ)) (K:=(tilt P Q n:ℝ)) (B:=(debit P Q n:ℝ))
    (u:=(u:ℝ)) (i:=(i:ℝ)) (j:=(j:ℝ)) (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hM)
    (Nat.cast_pos.mpr hv) (denom_pos hQ n) (by exact_mod_cast h)
  have hd := (denom_pos hQ n).ne'
  rw [tilt_eq P Q n hQ, debit_eq P Q n hQ,mul_div_cancel_left₀ _ hd,
    mul_div_cancel_left₀ _ hd] at hp
  refine hp.trans_eq ?_
  unfold line tax
  ring

end
end Linnik2.Cord

end

/- CordScan -/
section
namespace Linnik2.Cord
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {x y r s t a b c : ℝ} {n i j d : ℕ}

namespace Table

variable (T : Table)

def X (i : ℕ) : ℝ := (i:ℝ)/T.N
def Y (i : ℕ) : ℝ := (T.W i:ℝ)/T.M

def cost (x y : ℝ) := req ((T.A:ℝ)/T.M-2) ((T.C:ℝ)/T.M) x y

def affine (i j : ℕ) (x y : ℝ) :=
  (T.L:ℝ)/T.M * line T.n ((T.P i j:ℝ)/T.Q) ((u i:ℝ)/T.v j) x y + (T.E:ℝ)/T.M

lemma corners (hs : T.scan = true) (hi : i < T.N) (hj : j < T.N) :
    let check := fun l h => T.cost (T.X l) (T.X h) + T.Y l ≤
      T.affine i j (T.X l) (T.X h) + T.Y h
    ((check i j ∧ check i (j+1)) ∧ check (i+1) j) ∧ check (i+1) (j+1) := by
  simp only [scan,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hs
  have hh := hs.2 i hi j hj
  simp only [quad,Bool.and_eq_true] at hh
  have hv : 0 < T.v j := Nat.succ_pos _
  exact ⟨⟨⟨point_sound hs.1.1 hs.1.2.1 hv hs.1.2.2 hh.1.1.1,
    point_sound hs.1.1 hs.1.2.1 hv hs.1.2.2 hh.1.1.2⟩,
    point_sound hs.1.1 hs.1.2.1 hv hs.1.2.2 hh.1.2⟩,
    point_sound hs.1.1 hs.1.2.1 hv hs.1.2.2 hh.2⟩

end Table

end
end Linnik2.Cord

end

/- CordBlend -/
section
namespace Linnik2.Cord
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {x y r s t u v a b c : ℝ} {n i j d : ℕ}

def mix (a b u : ℝ) := (1-u)*a+u*b

lemma mix_bound {a b p q : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (h1 : a ≤ p) (h2 : b ≤ q) :
    mix a b u ≤ mix p q u := add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hu.2))
    (mul_le_mul_of_nonneg_left h2 hu.1)

namespace Table
variable (T : Table)

lemma mix_left (hu : u ∈ Set.Icc (0:ℝ) 1) (a b y r s z : ℝ)
    (h1 : T.cost a y + r ≤ T.affine i j a y + z)
    (h2 : T.cost b y + s ≤ T.affine i j b y + z) :
    T.cost (mix a b u) y + mix r s u ≤ T.affine i j (mix a b u) y + z := by
  have hh := mix_bound hu h1 h2
  refine le_trans ?_ (hh.trans_eq ?_)
  · unfold cost req mix
    have h := sub_nonneg.mpr hu.2
    have h' := hu.1
    linear_combination (5+(T.C:ℝ)/T.M)*u*(1-u) * neg_nonpos.mpr (sq_nonneg (a-b))
  · unfold affine line mix
    ring

lemma mix_right (hu : u ∈ Set.Icc (0:ℝ) 1) (a b x r s z : ℝ)
    (h1 : T.cost x a + z ≤ T.affine i j x a + r)
    (h2 : T.cost x b + z ≤ T.affine i j x b + s) :
    T.cost x (mix a b u) + z ≤ T.affine i j x (mix a b u) + mix r s u := by
  have hh := mix_bound hu h1 h2
  refine le_trans ?_ (hh.trans_eq ?_)
  · unfold cost req mix
    have h := sub_nonneg.mpr hu.2
    have h' := hu.1
    linear_combination ((T.C:ℝ)/T.M)*u*(1-u) * neg_nonpos.mpr (sq_nonneg (a-b))
  · unfold affine line mix
    ring

end Table

end
end Linnik2.Cord

end

/- CordCover -/
section
namespace Linnik2.Cord
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {x y r s t u v a b c : ℝ} {n i j d : ℕ}

namespace Table
variable (T : Table)

def carrier (x z : ℝ) : Prop := ∃ i : ℕ, i < T.N ∧
  ∃ u ∈ Set.Icc (0:ℝ) 1, mix (T.X i) (T.X (i+1)) u = x ∧ mix (T.Y i) (T.Y (i+1)) u = z

lemma cover (hN : 0 < T.N) (hx : x ∈ Set.Icc (0:ℝ) 1) : ∃ z, T.carrier x z := by
  let i := min ⌊x*T.N⌋₊ (T.N-1)
  let u := x*T.N - i
  have hi : i < T.N := (min_le_right _ _).trans_lt (by omega)
  have h1 : (i:ℝ) ≤ x*T.N :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (mul_nonneg hx.1 (by positivity)))
  have h2 : x*T.N ≤ (i:ℝ)+1 := by
    by_cases h : ⌊x*T.N⌋₊ ≤ T.N-1
    · simpa only [i,min_eq_left h] using (Nat.lt_floor_add_one (x*T.N)).le
    · have e : T.N = i+1 := by unfold i; omega
      refine (mul_le_of_le_one_left (Nat.cast_nonneg _) hx.2).trans_eq ?_
      exact_mod_cast e
  refine ⟨_,i,hi,u,⟨sub_nonneg.mpr h1,sub_le_iff_le_add'.mpr h2⟩,?_,rfl⟩
  unfold u mix X
  push_cast
  field_simp
  ring

lemma pair (hs : T.scan = true) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (ha : T.carrier x a) (hb : T.carrier y b) :
    T.cost x y + a ≤ T.L/(T.M:ℝ) * earn T.n x y + T.E/(T.M:ℝ) + b := by
  obtain ⟨i,hi,u,hu,rfl,rfl⟩ := ha
  obtain ⟨j,hj,v,hv,rfl,rfl⟩ := hb
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := T.corners hs hi hj
  have ha := T.mix_left hu _ _ _ _ _ _ h1 h3
  have hb := T.mix_left hu _ _ _ _ _ _ h2 h4
  refine (T.mix_right hv _ _ _ _ _ _ ha hb).trans ?_
  unfold affine
  gcongr
  exact line_le _ (by positivity) hx.1 hy.1 _

end Table

end
end Linnik2.Cord

end

/- CordMean -/
section
namespace Linnik2.Cord
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {x y r s t u v a b c : ℝ} {n i j d : ℕ}

def pressure (n : ℕ) (v : Fin d → ℝ) := 𝔼 i, earn n (v i) (v (finRotate d i))
def want (a c : ℝ) (v : Fin d → ℝ) :=
  a*(𝔼 i, v i)+5*(𝔼 i, v i^2)+c*(𝔼 i, (v i-v (finRotate d i))^2)

theorem Table.bound [NeZero d] (T : Table) (hs : T.scan = true) (v : Fin d → ℝ)
    (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) :
    want (T.A/(T.M:ℝ)-2) (T.C/(T.M:ℝ)) v ≤
      T.L/(T.M:ℝ)*pressure T.n v + T.E/(T.M:ℝ) := by
  have hN : 0 < T.N := (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hs).1 :
    0 < T.N ∧ 0 < T.M ∧ 0 < T.Q).1
  choose z hz using fun i => T.cover hN (hv i)
  have he : (𝔼 i, z (finRotate d i)) = 𝔼 i, z i := by
    rw [expect_eq_sum_div_card,expect_eq_sum_div_card,Equiv.sum_comp (finRotate d) z]
  have hh := expect_le_expect (s:=univ) fun i _ =>
    T.pair hs (hv i) (hv (finRotate d i)) (hz i) (hz _)
  simp only [cost,req,expect_add_distrib,←mul_expect,he] at hh
  have hc : (𝔼 _i : Fin d, (T.E:ℝ)/T.M) = T.E/(T.M:ℝ) := by
    simp [expect_eq_sum_div_card]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne d))
  rw [hc] at hh
  exact le_of_add_le_add_right hh

lemma pressure_mono {v : Fin d → ℝ} (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1)
    {m n : ℕ} (hm : m ≤ n) : pressure m v ≤ pressure n v := by
  refine expect_le_expect fun i _ => ?_
  unfold earn
  induction n,hm using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [poly]
    have h := mul_nonneg (ratio_nn (hv i).1 (hv (finRotate d i)).1) (hv i).1
    exact ih.trans (le_add_of_nonneg_right (by positivity))

end
end Linnik2.Cord

end

/- CordBlack -/
section
namespace Linnik2.Cord

end Linnik2.Cord

end

/- CordWhite -/
section
namespace Linnik2.Cord

end Linnik2.Cord

end

/- CordBerry -/
section
namespace Linnik2.Cord

end Linnik2.Cord

end

/- CordRed -/
section
namespace Linnik2.Cord

end Linnik2.Cord

end

/- CordLast -/
section
namespace Linnik2.Cord
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {x y r s t u v a b c : ℝ} {n i j d : ℕ}

variable [NeZero d] {w : Fin d → ℝ}

theorem capBlack (hv : ∀ i, w i ∈ Set.Icc (0:ℝ) 1)
    (hp : pressure 32 w ≤ 0.346701) : want 0 1.42 w ≤ 2.6587 := by
  have hh := Table.bound _ passBlack w hv
  have he : pressure cardBlack.n w ≤ 0.346701 :=
    (pressure_mono hv (show cardBlack.n ≤ 32 by decide)).trans hp
  have h := hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ (cardBlack.L:ℝ)/cardBlack.M)) _)
  norm_num [cardBlack] at h ⊢
  exact h.trans (by norm_num)

theorem capWhite (hv : ∀ i, w i ∈ Set.Icc (0:ℝ) 1)
    (hp : pressure 32 w ≤ 0.346701) : want 1 1.77 w ≤ 3.3498 := by
  have hh := Table.bound _ passWhite w hv
  have he : pressure cardWhite.n w ≤ 0.346701 :=
    (pressure_mono hv (show cardWhite.n ≤ 32 by decide)).trans hp
  have h := hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ (cardWhite.L:ℝ)/cardWhite.M)) _)
  norm_num [cardWhite] at h ⊢
  exact h.trans (by norm_num)

theorem capBerry (hv : ∀ i, w i ∈ Set.Icc (0:ℝ) 1)
    (hp : pressure 32 w ≤ 0.346701) : want (-0.5) 1.45 w ≤ 2.3566 := by
  have hh := Table.bound _ passBerry w hv
  have he : pressure cardBerry.n w ≤ 0.346701 :=
    (pressure_mono hv (show cardBerry.n ≤ 32 by decide)).trans hp
  have h := hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ (cardBerry.L:ℝ)/cardBerry.M)) _)
  norm_num [cardBerry] at h ⊢
  exact h.trans (by norm_num)

theorem capRed (hv : ∀ i, w i ∈ Set.Icc (0:ℝ) 1)
    (hp : pressure 32 w ≤ 0.346701) : want (-1.5) 1.5 w ≤ 1.7906 := by
  have hh := Table.bound _ passRed w hv
  have he : pressure cardRed.n w ≤ 0.346701 :=
    (pressure_mono hv (show cardRed.n ≤ 32 by decide)).trans hp
  have h := hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ (cardRed.L:ℝ)/cardRed.M)) _)
  norm_num [cardRed] at h ⊢
  exact h.trans (by norm_num)

end
end Linnik2.Cord

end

/- ChimePhase -/
section
namespace Linnik2.Chime
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
open LinnikK3Outside.SteppedVariance
open Orbit Orbit.Binary Cord
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ}
variable [NeZero X]
variable {ι : Type} [Fintype ι] {α : ι → Fin d} {v : ι → ℕ} {c : ι → ℝ} {β : ι → ℂ}

lemma flip (x : ℝ) : phase (x+1/2) = -phase x := by
  rw [phase_add,show phase (1/2) = -1 by
    rw [phase,show 2*π*((1:ℝ)/2) = π by ring,Complex.exp_pi_mul_I],mul_neg_one]

lemma twice (x : ℝ) : phase (2*x) = phase x^2 := by rw [two_mul,phase_add,sq]

def align (z : ℂ) : ℂ := if z = 0 then 1 else conj z / (‖z‖:ℂ)

lemma norm_align (z : ℂ) : ‖align z‖ = 1 := by
  unfold align
  split_ifs with h
  · exact norm_one
  rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)]

lemma align_re (z : ℂ) : (align z*z).re = ‖z‖ := by
  unfold align
  split_ifs with h
  · simp [h]
  have ht : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  rw [div_mul_eq_mul_div,Complex.conj_mul',sq,mul_div_cancel_right₀ _ ht,Complex.ofReal_re]

lemma real_twice (z : ℂ) (h : ‖z‖ = 1) : (z^2).re = 2*z.re^2-1 := by
  have hh := Complex.sq_norm z
  rw [h,Complex.normSq_apply] at hh
  rw [sq,Complex.mul_re]
  linarith only [hh]

end
end Linnik2.Chime

end

/- ChimeNote -/
section
namespace Linnik2.Chime
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
open LinnikK3Outside.SteppedVariance
open Orbit Orbit.Binary Cord
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ}
variable [NeZero X]
variable {ι : Type} [Fintype ι] {α : ι → Fin d} {v : ι → ℕ} {c : ι → ℝ} {β : ι → ℂ}

def tuning (n : ℕ) (r t : ℝ) (z : ℂ) (b : Bool) : ℂ :=
  if b then Complex.ofReal (2*slope n r*t) * align z else Complex.ofReal (-(slope n r*t^2/2)) * align z^2

def toll (n : ℕ) (r t : ℝ) (b : Bool) : ℝ := if b then tax n r t else 0

def octave (b : Bool) : ℕ := if b then 1 else 2

def phrase (n : ℕ) (r t : ℝ) (z : ℂ) (x : ℝ) :=
  ∑ b, ((tuning n r t z b * phase (octave b*x)).re - toll n r t b)

lemma low (n : ℕ) (r t : ℝ) (z w : ℂ) :
    (tuning n r t z true * w).re = 2*slope n r*t*(align z*w).re := by
  simp only [tuning]
  split <;> try contradiction
  rw [mul_assoc]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

lemma high (n : ℕ) (r t : ℝ) (z w : ℂ) :
    (tuning n r t z false * w).re = -(slope n r*t^2/2)*(align z^2*w).re := by
  simp only [tuning]
  split <;> try contradiction
  rw [mul_assoc]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

lemma played (n : ℕ) (r t : ℝ) (z : ℂ) (x : ℝ) :
    phrase n r t z x = 2*slope n r*t*(align z*phase x).re -
      (slope n r*t^2/2*(2*(align z*phase x).re^2-1) + tax n r t) := by
  have he : ‖align z * phase x‖ = 1 := by rw [norm_mul,norm_align,norm_phase,one_mul]
  rw [phrase,Fintype.sum_bool,low,high]
  simp only [octave,toll,ite_true,Bool.false_eq_true,ite_false,Nat.cast_one,one_mul,
    Nat.cast_ofNat,twice,←mul_pow,real_twice _ he]
  ring

lemma legal_phrase (n : ℕ) (hr : 0 ≤ R) (t : ℝ) (z : ℂ) (x : ℝ) :
    exp (phrase n R t z x)+exp (phrase n R t z (x+1/2)) ≤ 2 := by
  rw [played,played,flip,mul_neg,Complex.neg_re,neg_sq,mul_neg]
  exact folded n hr t _

end
end Linnik2.Chime

end

/- ChimeSong -/
section
namespace Linnik2.Chime
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
open LinnikK3Outside.SteppedVariance
open Orbit Orbit.Binary Cord
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ}
variable [NeZero X]
variable {ι : Type} [Fintype ι] {α : ι → Fin d} {v : ι → ℕ} {c : ι → ℝ} {β : ι → ℂ}

def tempo (z : Fin d → ℂ) (i : Fin d) := ratio ‖z i‖ ‖z (finRotate d i)‖

def pace (z : Fin d → ℂ) (i : Fin d) := tempo z i * ‖z i‖

lemma pace_nn (z : Fin d → ℂ) (i : Fin d) : 0 ≤ pace z i :=
  mul_nonneg (ratio_nn (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

def notes (n : ℕ) (z : Fin d → ℂ) (p : Fin d × Bool) :=
  tuning n (pace z p.1) (tempo z p.1) (z p.1) p.2
def price (n : ℕ) (z : Fin d → ℂ) (p : Fin d × Bool) :=
  toll n (pace z p.1) (tempo z p.1) p.2
def freq (p : Fin d × Bool) := octave p.2

lemma notes_at (n : ℕ) (z : Fin d → ℂ) (i : Fin d) (x : ℝ) :
    book Prod.fst freq (notes n z) (price n z) i.val x =
      phrase n (pace z i) (tempo z i) (z i) x := by
  simp only [book,chip,Fintype.sum_prod_type,Nat.mod_eq_of_lt i.isLt,←Fin.ext_iff]
  rw [sum_eq_single i]
  · simp only [ite_true]; rfl
  · intro j _ hj
    simp [Ne.symm hj]
  simp

lemma lawful (n : ℕ) (z : Fin d → ℂ) : Legal Prod.fst freq (notes n z) (price n z) := by
  intro i x
  rw [notes_at,notes_at]
  exact legal_phrase _ (pace_nn ..) _ _ _

lemma pos_freq (p : Fin d × Bool) : 0 < freq p := by
  unfold freq octave
  split <;> decide

end
end Linnik2.Chime

end

/- ChimeChant -/
section
namespace Linnik2.Chime
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
open LinnikK3Outside.SteppedVariance
open Orbit hiding poly
open Orbit.Binary Cord
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ}
variable [NeZero X]
variable {ι : Type} [Fintype ι] {α : ι → Fin d} {v : ι → ℕ} {c : ι → ℝ} {β : ι → ℂ}

def factor (n : ℕ) (z : Fin d → ℂ) (i : Fin d) :=
  slope n (pace z i)*(tempo z i)^2/2

lemma factor_nn (n : ℕ) (z : Fin d → ℂ) (i : Fin d) : 0 ≤ factor n z i :=
  div_nonneg (mul_nonneg (slope_nonneg (pace_nn z i) _) (sq_nonneg _)) (by norm_num)

def gain (n : ℕ) (z w : Fin d → ℂ) (i : Fin d) :=
  (notes n z (i,true)*w i).re - factor n z i * ‖w (finRotate d i)‖ -
    Cord.tax n (pace z i) (tempo z i)

def chant (n : ℕ) (z w : Fin d → ℂ) := 𝔼 i, gain n z w i

lemma chant_diag (n : ℕ) (z : Fin d → ℂ) : chant n z z = pressure n (fun i => ‖z i‖) := by
  refine expect_congr rfl fun i _ => ?_
  unfold gain
  rw [notes,low,align_re]
  exact line_tight _ _ (norm_nonneg _)

lemma chant_cont (n : ℕ) (z : Fin d → ℂ) : Continuous (chant n z) := by
  unfold chant gain
  simp only [Fintype.expect_eq_sum_div_card]
  fun_prop

lemma poly_cont (n : ℕ) : Continuous (poly n) := by
  induction n with
  | zero => simp only [show poly 0 = fun _ : ℝ => (0:ℝ) from funext fun _ => rfl]; fun_prop
  | succ n ih =>
    rw [show poly (n+1) = fun x => poly n x + x^(n+1)/((2*n+1:ℝ)*(2*n+2)) from
      funext fun _ => poly.eq_2 ..]
    fun_prop

lemma pressure_cont (d n : ℕ) :
    Continuous (fun z : Fin d → ℂ => pressure n (fun i => ‖z i‖)) := by
  have h := poly_cont n
  simp only [pressure,earn,ratio,Fintype.expect_eq_sum_div_card]
  fun_prop (disch:=(intro; positivity))

end
end Linnik2.Chime

end

/- ChimeCover -/
section
namespace Linnik2.Chime
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
open LinnikK3Outside.SteppedVariance
open Orbit hiding poly
open Orbit.Binary Cord
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ}
variable [NeZero X]
variable {ι : Type} [Fintype ι] {α : ι → Fin d} {v : ι → ℕ} {c : ι → ℝ} {β : ι → ℂ}

def center (d : ℕ) := (0.3467005:ℝ)*d

theorem finite (d n : ℕ) : ∃ S : Finset (Fin d → ℂ),
    ∀ w : Fin d → ℂ, (∀ i, ‖w i‖ ≤ 1) →
      0.346701 ≤ pressure n (fun i => ‖w i‖) →
      ∃ z ∈ S, 0.34670075 < chant n z w := by
  let K := Metric.closedBall (0 : Fin d → ℂ) 1 ∩
    {w : Fin d → ℂ | 0.346701 ≤ pressure n (fun i => ‖w i‖)}
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (pressure_cont d n))
  let U (z : Fin d → ℂ) := {w : Fin d → ℂ | 0.34670075 < chant n z w}
  have hU (z : Fin d → ℂ) : IsOpen (U z) := isOpen_lt continuous_const (chant_cont _ _)
  have hsub : K ⊆ ⋃ z, U z := by
    intro w hw
    exact Set.mem_iUnion.mpr ⟨w,(show (0.34670075:ℝ) < 0.346701 by norm_num).trans_le
      ((show 0.346701 ≤ pressure n (fun i => ‖w i‖) from hw.2).trans_eq (chant_diag n w).symm)⟩
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover U hU hsub
  refine ⟨S,?_⟩
  intro w hw hp
  have hb : w ∈ Metric.closedBall (0 : Fin d → ℂ) 1 := by
    rwa [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  obtain ⟨z,hz,h⟩ := Set.mem_iUnion₂.mp (hS ⟨hb,hp⟩)
  exact ⟨z,hz,h⟩

end
end Linnik2.Chime

end

/- ChimeShift -/
section
namespace Linnik2.Chime
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
open LinnikK3Outside.SteppedVariance
open Orbit hiding poly
open Orbit.Binary Cord
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ}
variable [NeZero X]
variable {ι : Type} [Fintype ι] {α : ι → Fin d} {v : ι → ℕ} {c : ι → ℝ} {β : ι → ℂ}

lemma slide_sum (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖ = 1) (m : ℕ) :
    ‖∑ i : Fin m, z (i.val+1)‖ ≤ ‖∑ i : Fin m, z i.val‖ + 2 := by
  have he : (∑ i : Fin m, z (i.val+1)) - (∑ i : Fin m, z i.val) = z m - z 0 := by
    rw [←sum_sub_distrib,←sum_range_sub z m]
    exact Fin.sum_univ_eq_sum_range (fun i => z (i+1)-z i) m
  rw [←sub_le_iff_le_add']
  refine (norm_sub_norm_le _ _).trans ?_
  rw [he]
  exact (norm_sub_le ..).trans (by rw [hz,hz]; norm_num)

def pulse (d : ℕ) (y : ZMod X) (i : Fin d) :=
  conj (symb (ray X d (button i 1)) y)

lemma return_sum [NeZero (span d X)] (y : ZMod X) :
    ‖symb (ray X d (2^d)) y‖ ≤ ‖symb (ray X d 1) y‖ + 2/(span d X:ℝ) := by
  let z (i : ℕ) := stdAddChar (-(y*((↑(2^(d*i+1) : ℕ):ZMod X))))
  have hz (i : ℕ) : ‖z i‖ = 1 := by simp [z]
  have h1 : (∑ i : Fin (span d X), stdAddChar (-(y*ray X d (2^d) i))) =
      ∑ i : Fin (span d X), z (i.val+1) := by
    refine sum_congr rfl fun i _ => ?_
    simp only [z,ray,←pow_add,show d+(d*i.val+1)=d*(i.val+1)+1 by ring]
  rw [symb,symb,h1]
  simp only [norm_div,Fintype.card_fin,Complex.norm_natCast,ray,one_mul]
  rw [←add_div]
  exact div_le_div_of_nonneg_right (slide_sum z hz (span d X)) (by positivity)

end
end Linnik2.Chime

end

/- ChimeRotate -/
section
namespace Linnik2.Chime
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
open LinnikK3Outside.SteppedVariance
open Orbit hiding poly
open Orbit.Binary Cord
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ}
variable [NeZero X]
variable {ι : Type} [Fintype ι] {α : ι → Fin d} {v : ι → ℕ} {c : ι → ℝ} {β : ι → ℂ}

lemma pulse_le (d : ℕ) (y : ZMod X) (i : Fin d) : ‖pulse d y i‖ ≤ 1 := by
  rw [pulse,Complex.norm_conj]
  exact symb_bound ..

lemma next_le [NeZero (span d X)] (i : Fin d) (y : ZMod X) :
    ‖symb (ray X d (button i 2)) y‖ ≤
      ‖pulse d y (finRotate d i)‖ + 2/(span d X:ℝ) := by
  rw [pulse,Complex.norm_conj]
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    by_cases he : i = Fin.last d
    · subst i
      rw [finRotate_last,button,Fin.val_last,button,Fin.val_zero,pow_zero,one_mul,
        ←pow_succ']
      exact return_sum y
    obtain ⟨a,ha⟩ := i
    have h : a < d := by
      by_contra! hn
      exact he (Fin.ext (by simp only [Fin.val_last]; omega))
    rw [finRotate_of_lt h,button,button,one_mul]
    simp only [pow_succ']
    exact le_add_of_nonneg_right (by positivity)

lemma off (n : ℕ) (z : Fin d → ℂ) (i : Fin d) (w : ℂ) :
    -(factor n z i * ‖w‖) ≤ (notes n z (i,false) * w).re := by
  rw [notes,high,neg_mul,neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left ?_ (factor_nn n z i)
  exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul,norm_pow,norm_align,one_pow,one_mul])

end
end Linnik2.Chime

end

/- ChimeLower -/
section
namespace Linnik2.Chime
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
open LinnikK3Outside.SteppedVariance
open Orbit hiding poly
open Orbit.Binary Cord
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ}
variable [NeZero X]
variable {ι : Type} [Fintype ι] {α : ι → Fin d} {v : ι → ℕ} {c : ι → ℝ} {β : ι → ℂ}

def loss (n : ℕ) (z : Fin d → ℂ) := ∑ i, factor n z i

lemma one_gain [NeZero (span d X)] (n : ℕ) (z : Fin d → ℂ) (y : ZMod X) (i : Fin d) :
    gain n z (pulse d y) i - factor n z i * (2/(span d X:ℝ)) ≤
    (∑ b, (reading d (button i (freq (i,b))) (notes n z (i,b)) y - price n z (i,b))) := by
  have hh := off n z i (conj (symb (ray X d (button i 2)) y))
  have he := mul_le_mul_of_nonneg_left (next_le i y) (factor_nn n z i)
  rw [Complex.norm_conj] at hh
  rw [Fintype.sum_bool]
  change gain n z (pulse d y) i - _ ≤
    (notes n z (i,true)*pulse d y i).re - Cord.tax n (pace z i) (tempo z i) +
    ((notes n z (i,false)*conj (symb (ray X d (button i 2)) y)).re - 0)
  unfold gain
  linarith only [he,hh]

lemma melody [NeZero (span d X)] [NeZero d] (n : ℕ) (z : Fin d → ℂ) (y : ZMod X) :
    d * chant n z (pulse d y) - loss n z * (2/(span d X:ℝ)) ≤
    assay Prod.fst freq (notes n z) y - ∑ p, price n z p := by
  unfold chant loss assay
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne d)),sum_mul,
    ←sum_sub_distrib,←sum_sub_distrib,Fintype.sum_prod_type]
  exact sum_le_sum fun i _ => one_gain ..

end
end Linnik2.Chime

end

/- ChimeCharge -/
section
namespace Linnik2.Chime
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
open LinnikK3Outside.SteppedVariance
open Orbit hiding poly
open Orbit.Binary Cord
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ}
variable [NeZero X]
variable {ι : Type} [Fintype ι] {α : ι → Fin d} {v : ι → ℕ} {c : ι → ℝ} {β : ι → ℂ}

lemma direct_bound [Nonempty ι] (z : ι → ℕ) (hr : 0 < R)
    (S : Finset (ZMod X))
    (h : ∀ y ∈ S, ∃ i, 1 ≤ R*Orbit.Binary.rate X d (z i) y)
    (hs : ∀ i, score d (z i) S (P X) ≤ ε/(R*Fintype.card ι)) :
    energy S (P X) ≤ ε := by
  refine (score_charge h hr.le _).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hs i)) hr.le).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc]
  exact mul_div_cancel₀ _ (by positivity)

theorem prime_linear [Nonempty ι] (hd : 0 < d)
    (hv : ∀ i, 0 < v i) (hl : Legal α v β c) (hc : 0 ≤ tariff d c)
    (hu : tariff d c < u) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], wheel n.factorial ∣ X →
      energy (Orbit.cut X (wheel n.factorial) (assay α v β) u) (P X) ≤ ε := by
  have hp := budget_pos β
  have hu' := hc.trans_lt hu
  have hr : 0 < (budget β/u)^40 := by positivity
  have hm (i : ι) : 0 < button (α i) (v i) := Nat.mul_pos (hv i) (by positivity)
  have hδ : 0 < ε/((budget β/u)^40*Fintype.card ι) := by positivity
  have hs (i : ι) := rare_score hd hd (hm i) (by decide : 0 < 2) hδ
  have hspan := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (span_grows hd)
  filter_upwards [eventually_all.mpr hs] with n hn
  filter_upwards [eventually_all.mpr hn,(span_grows hd).eventually_ge_atTop 1,
    hspan.eventually_ge_atTop (speed v β / (u-tariff d c))] with X hX h₁ h₂
  intro _ hw
  obtain ⟨f,D,hf,hg,hi⟩ := (win_at (X:=X) hd hl hu h₁ h₂).le n
  refine direct_bound (d:=d) (fun i => button (α i) (v i)) hr _ ?_ ?_
  · exact fun y hy => pays hu' y (mem_filter.mp hy).2.2
  intro i
  simp only [Orbit.cut,scale_lt] at hi
  exact (score_mono hi d (button (α i) (v i)) _).trans (hX i hw f D hf hg)

end
end Linnik2.Chime

end

/- ChimeThreshold -/
section
namespace Linnik2.Chime
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
open LinnikK3Outside.SteppedVariance
open Orbit hiding poly
open Orbit.Binary Cord
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ}
variable [NeZero X]
variable {ι : Type} [Fintype ι] {α : ι → Fin d} {v : ι → ℕ} {c : ι → ℝ} {β : ι → ℂ}

def limit (n : ℕ) (z : Fin d → ℂ) := center d + ∑ p, price n z p

def region (X W n : ℕ) [NeZero X] (z : Fin d → ℂ) :=
  Orbit.cut X W (assay Prod.fst freq (notes n z)) (limit n z)

theorem limited (hd : 0 < d) (k : ℕ) (z : Fin d → ℂ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], wheel n.factorial ∣ X →
      energy (region X (wheel n.factorial) k z) (P X) ≤ ε := by
  have ht : 0 ≤ tariff d (price k z) := by
    refine add_nonneg (by unfold premium; positivity) (sum_nonneg fun p _ => ?_)
    unfold price toll
    split
    · exact tax_nn _ (pace_nn ..) _
    exact le_rfl
  have hu : tariff d (price k z) < limit k z := by
    unfold limit center Orbit.Binary.tariff premium
    gcongr
    norm_num
  let : NeZero d := ⟨hd.ne'⟩
  exact prime_linear hd pos_freq (lawful k z) ht hu he

lemma shifted (hd : 0 < d) (k : ℕ) (z : Fin d → ℂ) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] (y : ZMod X),
    0.34670075 < chant k z (pulse d y) →
      limit k z < assay Prod.fst freq (notes k z) y := by
  let : NeZero d := ⟨hd.ne'⟩
  have hspan := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (span_grows hd)
  filter_upwards [(span_grows hd).eventually_ge_atTop 1,
    hspan.eventually_ge_atTop (2*loss k z/(0.00000025*d))] with X hX hs
  intro _ y hy
  have hX' : (0:ℝ) < span d X := by exact_mod_cast hX
  let : NeZero (span d X) := ⟨by omega⟩
  have he : loss k z * (2/(span d X:ℝ)) ≤ 0.00000025*d := by
    rw [←mul_div_assoc,div_le_iff₀ hX']
    have hh := (div_le_iff₀ (by positivity : (0:ℝ) < 0.00000025*d)).mp hs
    rw [Function.comp_apply] at hh
    linarith only [hh]
  unfold limit center
  linarith only [melody k z y,he,mul_lt_mul_of_pos_left hy (Nat.cast_pos.mpr hd)]

end
end Linnik2.Chime

end

/- ChimeUnion -/
section
namespace Linnik2.Chime
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
open LinnikK3Outside.SteppedVariance
open Orbit hiding poly
open Orbit.Binary Cord
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ}
variable [NeZero X]
variable {ι : Type} [Fintype ι] {α : ι → Fin d} {v : ι → ℕ} {c : ι → ℝ} {β : ι → ℂ}

lemma combined {J : Type} (S : Finset J) (U : J → Finset (ZMod X))
    {T : Finset (ZMod X)} (h : ∀ y ∈ T, ∃ z ∈ S, y ∈ U z)
    {F : ZMod X → ℝ} (he : 0 < ε) (hh : ∀ z ∈ S, energy (U z) F ≤ ε/(S.card+1)) :
    energy T F ≤ ε := by
  let f (z : J) (y : ZMod X) := if y ∈ U z then ‖coeff F y‖^2 else 0
  have hf (z : J) (y : ZMod X) : 0 ≤ f z y := by unfold f; split <;> positivity
  have hu : energy T F ≤ ∑ y ∈ T, ∑ z ∈ S, f z y := by
    refine sum_le_sum fun y hy => ?_
    obtain ⟨z,hz,hy'⟩ := h y hy
    exact (show ‖coeff F y‖^2 = f z y by simp [f,hy']).trans_le
      (single_le_sum (fun z _ => hf z y) hz)
  rw [sum_comm] at hu
  have hm (z : J) (hz : z ∈ S) : (∑ y ∈ T, f z y) ≤ ε/(S.card+1) := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun y _ _ => hf z y)).trans ?_
    simp only [f,←sum_filter,filter_mem_eq_inter,univ_inter]
    exact hh z hz
  refine hu.trans ((sum_le_sum hm).trans ?_)
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [he]

def heavy (X d k : ℕ) [NeZero X] :=
  univ.filter fun y : ZMod X => 0.346701 ≤ pressure k (fun i => ‖pulse d y i‖)

theorem energy_bound (hd : 0 < d) (k : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], wheel n.factorial ∣ X →
      energy (Orbit.outer (wheel n.factorial) (heavy X d k)) (P X) ≤ ε := by
  obtain ⟨S,hS⟩ := finite d k
  have hδ : 0 < ε/(S.card+1) := by positivity
  have h₁ := (eventually_all_finset S).mpr fun z _ => limited hd k z hδ
  have h₂ := (eventually_all_finset S).mpr fun z _ => shifted hd k z
  filter_upwards [h₁] with n hn
  filter_upwards [(eventually_all_finset _).mpr hn,h₂] with X hX hu
  intro _ hw
  refine combined S (region X (wheel n.factorial) k) ?_ he (fun z hz => hX z hz hw)
  intro y hy
  obtain ⟨hy,hv⟩ := mem_filter.mp hy
  obtain ⟨z,hz,he'⟩ := hS _ (pulse_le d y) (mem_filter.mp hy).2
  exact ⟨z,hz,mem_filter.mpr ⟨mem_univ _,hv,hu z hz y he'⟩⟩

end
end Linnik2.Chime

end

/- BlueCrestRule -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral

open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}

open Mesa (Depth)
open Finch.Pecan (gate)

variable {a : J → Fin d → ℝ} {g g' : J → (ZMod w)ˣ → ℝ}
variable {L : I → Label} {e : (ZMod w)ˣ → ℝ} {b : (ZMod w)ˣ}

open Finch.Elm (coat tint tint_safe tint_high tint_step tint_low charge_late)
open Finch.Elm (pulse_ok root_ok root_close root_fare rootFee root)

open Hemlock (prev power power_range power_lip)

variable {s₁ s₂ x y x' y' a₁ c₁ t₁ : ℝ}

structure CrestRule (a c t : ℝ) : Prop where
  linear : a ∈ Set.Icc (-2:ℝ) 1
  slope : c ∈ Set.Icc (0:ℝ) 1.8
  top : t ≤ 4
  floor : 1.78 + max a 0 ≤ t
  enough : ∀ {d : ℕ} [NeZero d] (z : Fin d → ℝ), (∀ i, z i ∈ Set.Icc (0:ℝ) 1) →
    Cord.pressure 32 z ≤ 0.346701 → Cord.want a c z ≤ t

def crest (a c : ℝ) : Program := fun _ v => Cord.want a c v
def crestChart (a c : ℝ) : Chart := fun d _ [_] y => crest a c d (envelope d y)
def crestCoat (a c : ℝ) (n : ℕ) : Chart :=
  fun d _ [_] y => (1/14)*(6+crest a c d (appr n y))

lemma CrestRule.rare (h : CrestRule a₁ c₁ t₁) :
    Reserve (crestChart a₁ c₁) t₁ := by
  intro d hd ε he
  let : NeZero d := ⟨hd.ne'⟩
  filter_upwards [Chime.energy_bound hd 32 he] with n hn
  filter_upwards [hn] with X hX
  intro _ hw
  refine le_trans ?_ (hX hw)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro y hy
  obtain ⟨hy',hv⟩ := mem_filter.mp hy
  have heq : (fun i => ‖Chime.pulse d y i‖) = envelope d y := by
    ext i
    rw [Chime.pulse,Complex.norm_conj]
    rfl
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hv⟩
  rw [heq]
  exact le_of_not_ge (fun h' => (not_le_of_gt (mem_filter.mp hy').2)
    (h.enough _ (envelope_mem d y) h'))

lemma crest_eq (a c : ℝ) (z : Fin d → ℝ) :
    crest a c d z = 𝔼 i, Cord.req a c (z i) (z (finRotate d i)) := by
  simp only [crest,Cord.want,Cord.req,expect_add_distrib,←mul_expect]

end
end Linnik2.Blue

end

/- BlueCrestRange -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral

open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}

open Mesa (Depth)
open Finch.Pecan (gate)

variable {a : J → Fin d → ℝ} {g g' : J → (ZMod w)ˣ → ℝ}
variable {L : I → Label} {e : (ZMod w)ˣ → ℝ} {b : (ZMod w)ˣ}

open Finch.Elm (coat tint tint_safe tint_high tint_step tint_low charge_late)
open Finch.Elm (pulse_ok root_ok root_close root_fare rootFee root)

open Hemlock (prev power power_range power_lip)

variable {s₁ s₂ x y x' y' a₁ c₁ t₁ : ℝ}

lemma crest_shift (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |x-y| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hx.2,hy.1],by linarith [hy.2,hx.1]⟩

lemma CrestRule.bounded (h : CrestRule a₁ c₁ t₁) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) : Cord.req a₁ c₁ x y ∈ Set.Icc (-2:ℝ) 8 := by
  have h1 : -2 ≤ a₁*x :=
    (show -2 ≤ -2*x by linarith only [hx.2]).trans (mul_le_mul_of_nonneg_right h.linear.1 hx.1)
  have h2 := (mul_le_mul_of_nonneg_right h.linear.2 hx.1).trans (by simpa using hx.2 : 1*x≤1)
  have h3 : (x-y)^2 ≤ 1 := by simpa using sq_le_sq.mpr ((crest_shift hx hy).trans_eq abs_one.symm)
  have h4 := mul_le_mul h.slope.2 h3 (sq_nonneg _) (by norm_num)
  have h5 := mul_nonneg h.slope.1 (sq_nonneg (x-y))
  unfold Cord.req
  exact ⟨by linarith only [h1,h5,sq_nonneg x],by linarith only [h2,h4,pow_le_one₀ hx.1 hx.2 (n:=2)]⟩

lemma crest_dist {x x' e : ℝ} (hx : |x| ≤ 1) (hy : |x'| ≤ 1) (he : |x-x'| ≤ e) :
    |x^2-x'^2| ≤ 2*e := by
  rw [sq_sub_sq,abs_mul]
  gcongr
  exact (abs_add_le ..).trans (by linarith only [hx,hy])

lemma CrestRule.local_dist (h : CrestRule a₁ c₁ t₁) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hx' : x' ∈ Set.Icc (0:ℝ) 1) (hy' : y' ∈ Set.Icc (0:ℝ) 1)
    (e : ℝ) (h1 : |x-x'| ≤ e) (h2 : |y-y'| ≤ e) :
    |Cord.req a₁ c₁ x y - Cord.req a₁ c₁ x' y'| ≤ 20*e := by
  have he := le_trans (abs_nonneg _) h1
  have hc : |c₁| ≤ 1.8 := (abs_of_nonneg h.slope.1).trans_le h.slope.2
  have ha : |a₁| ≤ 2 := abs_le.mpr ⟨h.linear.1,h.linear.2.trans (by norm_num)⟩
  have h3 := crest_dist ((abs_of_nonneg hx.1).trans_le hx.2)
    ((abs_of_nonneg hx'.1).trans_le hx'.2) h1
  have h4 := crest_dist (crest_shift hx hy) (crest_shift hx' hy') (show |x-y-(x'-y')| ≤ e+e by
    rw [sub_sub_sub_comm]; exact (abs_sub ..).trans (add_le_add h1 h2))
  unfold Cord.req
  rw [add_sub_add_comm,add_sub_add_comm,←mul_sub,←mul_sub,←mul_sub]
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<5)]
  exact (add_le_add (add_le_add (mul_le_mul ha h1 (abs_nonneg _) (by norm_num))
    (mul_le_mul_of_nonneg_left h3 (by norm_num)))
    (mul_le_mul hc h4 (abs_nonneg _) (by norm_num))).trans (by linarith only [he])

end
end Linnik2.Blue

end

/- BlueCrestNear -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral

open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}

open Mesa (Depth)
open Finch.Pecan (gate)

variable {a : J → Fin d → ℝ} {g g' : J → (ZMod w)ˣ → ℝ}
variable {L : I → Label} {e : (ZMod w)ˣ → ℝ} {b : (ZMod w)ˣ}

open Finch.Elm (coat tint tint_safe tint_high tint_step tint_low charge_late)
open Finch.Elm (pulse_ok root_ok root_close root_fare rootFee root)

open Hemlock (prev power power_range power_lip)

variable {s₁ s₂ x y x' y' a₁ c₁ t₁ : ℝ}

lemma CrestRule.safe [NeZero X] [NeZero d] (h : CrestRule a₁ c₁ t₁) (n : ℕ) (y : ZMod X) :
    crestCoat a₁ c₁ n d X y ∈ Set.Icc (0:ℝ) 1 := by
  have hb (i : Fin d) := h.bounded (appr_safe n y i) (appr_safe n y (finRotate d i))
  have h1 := le_expect univ_nonempty (fun i _ => (hb i).1)
  have h2 := expect_le univ_nonempty (fun i _ => (hb i).2)
  rw [crestCoat,crest_eq]
  exact ⟨by linarith only [h1],by linarith only [h2]⟩

lemma CrestRule.close [NeZero X] [NeZero d] (h : CrestRule a₁ c₁ t₁)
    {n : ℕ} (hn : (4000000:ℝ) < n) (y : ZMod X) :
    |(6+crestChart a₁ c₁ d X y)/14 - crestCoat a₁ c₁ n d X y| ≤ 0.00001/14 := by
  have h₁ (i : Fin d) : |envelope d y i - appr n y i| ≤ 1/2000000 := by
    rw [appr_eq,abs_of_nonneg (sub_nonneg.mpr (root_ok (envelope_mem _ _ _) n).2.1)]
    exact root_close (envelope_mem ..) (by linarith only [hn])
  rw [crestCoat,one_div,←div_eq_inv_mul,←sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<14), add_sub_add_left_eq_sub]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [crestChart,crest_eq,crest_eq,←expect_sub_distrib,←Real.norm_eq_abs]
  refine (RCLike.norm_expect_le (K:=ℝ)).trans (expect_le univ_nonempty fun i _ => ?_)
  rw [Real.norm_eq_abs]
  exact (h.local_dist (envelope_mem ..) (envelope_mem ..) (appr_safe ..) (appr_safe ..)
    _ (h₁ i) (h₁ (finRotate d i))).trans (by norm_num)

lemma crestCoat_level [NeZero X] (a c : ℝ) (j d : ℕ) : Level d (crestCoat a c j d X) := by
  refine ⟨fun y => ?_,fun hv y => ?_⟩
  · have hp (z : ZMod X) (i : Fin d) : envelope d z i = ‖Finch.Lilt.pulse X d z i‖ := by
      simp only [envelope,Finch.Lilt.pulse,Complex.norm_conj]
    simp only [crestCoat,crest_eq,appr_eq,hp,Finch.Holly.pulse_neg,Complex.norm_conj]
  simp only [crestCoat,crest_eq,appr_eq,envelope,Orbit.symb_twist (dvd_refl (wheel d)) hv]

end
end Linnik2.Blue

end

/- BlueCrestHigh -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral

open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}

open Mesa (Depth)
open Finch.Pecan (gate)

variable {a : J → Fin d → ℝ} {g g' : J → (ZMod w)ˣ → ℝ}
variable {L : I → Label} {e : (ZMod w)ˣ → ℝ} {b : (ZMod w)ˣ}

open Finch.Elm (coat tint tint_safe tint_high tint_step tint_low charge_late)
open Finch.Elm (pulse_ok root_ok root_close root_fare rootFee root)

open Hemlock (prev power power_range power_lip)

variable {s₁ s₂ x y x' y' a₁ c₁ t₁ : ℝ}

def crestFee (a c : ℝ) (j : ℕ) :=
  (1/14)*(6+(|a| *rootFee j + 5*(rootFee j)^2+|c| *(rootFee j+rootFee j)^2))

lemma crestFare [NeZero X] [NeZero d] [NeZero (span d X)] (a c : ℝ) (k : ℕ) :
    Fare (crestCoat a c k d X) (crestFee a c k) := by
  let q := Fare.rule X
  unfold crestCoat
  simp only [crest_eq]
  refine q.mul (q.nn (by norm_num : (0:ℝ) ≤ 1/14)) (q.add (q.nn (by norm_num : (0:ℝ) ≤ 6))
    (q.avg (f:=fun i : Fin d => fun y => Cord.req a c (appr k y i)
      (appr k y (finRotate d i))) ?_))
  intro i
  have h := appr_fare (X:=X) k i
  exact q.add (q.add (q.mul (q.const a) h) (q.mul (q.nn (by norm_num : (0:ℝ) ≤ 5)) (q.pow h 2)))
    (q.mul (q.const c) (q.pow (q.sub h (appr_fare k (finRotate d i))) 2))

lemma crest_difference (z : Fin d → ℝ) (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 1) :
    roughness z ≤ 2*squared d z := by
  have hh : roughness z ≤ 𝔼 i, (z i^2 + z (finRotate d i)^2) := by
    refine expect_le_expect fun i _ => ?_
    linarith only [mul_nonneg (hz i).1 (hz (finRotate d i)).1]
  rw [expect_add_distrib,turns (fun i => z i^2),←two_mul] at hh
  exact hh

lemma CrestRule.high [NeZero X] [NeZero d] (h : CrestRule a₁ c₁ t₁) (y : ZMod X)
    (hy : t₁+0.0001 ≤ crestChart a₁ c₁ d X y) : 0.2 ≤ variance d X y := by
  let z := envelope d y
  have hz := envelope_mem d y
  have h1 : c₁*roughness z ≤ 1.8*(2*squared d z) :=
    mul_le_mul h.slope.2 (crest_difference _ hz) (expect_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  have h2 : a₁*plain d z ≤ max a₁ 0 :=
    (mul_le_mul (le_max_left ..) (expect_le univ_nonempty (fun i _ => (hz i).2))
      (expect_nonneg (fun i _ => (hz i).1)) (le_max_right ..)).trans_eq (mul_one _)
  change _ ≤ a₁*plain d z + 5*squared d z + c₁*roughness z at hy
  change 0.2 ≤ squared d z
  linarith only [hy,h1,h2,h.floor]

end
end Linnik2.Blue

end

/- BlueCrestPay -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral

open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}

open Mesa (Depth)
open Finch.Pecan (gate)

variable {a : J → Fin d → ℝ} {g g' : J → (ZMod w)ˣ → ℝ}
variable {L : I → Label} {e : (ZMod w)ˣ → ℝ} {b : (ZMod w)ˣ}

open Finch.Elm (coat tint tint_safe tint_high tint_step tint_low charge_late)
open Finch.Elm (pulse_ok root_ok root_close root_fare rootFee root)

open Hemlock (prev power power_range power_lip)

variable {s₁ s₂ x y x' y' a₁ c₁ t₁ : ℝ}

lemma CrestRule.shield (h : CrestRule a₁ c₁ t₁) :
    Nonempty (Shield (crestChart a₁ c₁) t₁ (t₁+0.0001)) := by
  obtain ⟨p⟩ := lens_exists (r:=(6+(t₁+0.00001))/14) (s:=(6+(t₁+0.0001))/14) (ε:=0.5)
    (by linarith only [h.floor,le_max_right a₁ (0:ℝ)])
    (by linarith) (by linarith only [h.top]) (by norm_num)
  obtain ⟨r,hr⟩ := exists_nat_gt (4000000:ℝ)
  let B := max 1 (p.op.expense (crestFee a₁ c₁ r))
  have hB : 1 ≤ B := le_max_left ..
  let F : Chart := fun d X [_] => Finch.Laurel.applyPoly p.op (crestCoat a₁ c₁ r d X)
  have ha (d X : ℕ) [NeZero X] [NeZero d] (y : ZMod X) :
      crestCoat a₁ c₁ r d X y ∈ Set.Icc (0:ℝ) 1 := h.safe r y
  have hf (d X : ℕ) [NeZero X] [NeZero d] (y : ZMod X) :
      F d X y ∈ Set.Icc (0:ℝ) 1 := p.safe _ (ha d X y)
  have hl (d X : ℕ) [NeZero X] (i : ℕ) : Level d (coat i (F d X)) := by
    have hh := crestCoat_level (X:=X) a₁ c₁ r d
    exact ⟨fun x => by simp only [F,coat,Finch.Laurel.applyPoly,hh.even x],
      fun hv x => by simp only [F,coat,Finch.Laurel.applyPoly,hh.fixed hv]⟩
  refine ⟨fun d X [_] i => variance d X * coat i (F d X),h.rare,?_,?_,?_,?_,?_⟩
  · obtain ⟨m,hm⟩ := eventually_atTop.mp (charge_late hB)
    filter_upwards [eventually_ge_atTop m] with i hi
    intro d X _ _ _
    have hw : Fare (F d X) B := (Fare.rule X).mono
      (Finch.Laurel.run (Fare.rule X) (crestFare a₁ c₁ r) p.op) (le_max_right ..)
    refine Finch.Pecan.var_path (p:=fun j => coat j (F d X))
      ⟨fun j hj => ⟨(hl d X j).even,hm _ (hi.trans hj) _ _ hw,?_,?_⟩,
        fun j _ y => tint_step (hf _ _ y) j⟩
    · intro y
      have h := tint_safe (hf d X y) j
      exact (abs_of_nonneg h.1).le.trans h.2
    intro y hy
    have hy' : 0 ≤ mean d y := expect_nonneg fun _ _ => norm_nonneg _
    linarith only [hy,hy']
  · intro d X _ _ i
    exact (Level.var d X).times (hl _ _ _)
  · intro d X _ _ i y
    exact mul_nonneg (Orbit.intensity_unit 1 y).1 (tint_safe (hf d X y) i).1
  · intro d X _ _ i y hy
    exact var_upper (tint_safe (hf d X y) i).1
      (tint_low (hf d X y) (p.low _ (ha d X y)
        (by linarith only [(abs_le.mp (h.close (d:=d) hr y)).1,hy])) i)
  filter_upwards [lowFee_tends.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<0.5/2))]
    with i hi
  intro d X _ _ y hy
  have hg := p.high _ (ha d X y) ((6+crestChart a₁ c₁ d X y)/14) (by linarith only [hy])
    (by linarith only [(abs_le.mp (h.close (d:=d) hr y)).2])
  exact bar_lower (h.high y hy)
    ((tint_high (hf d X y) hg.1 i).trans ((add_le_add hg.2 hi).trans_eq (add_halves _)))

theorem CrestRule.paid (hc : CrestRule a₁ c₁ t₁) :
    Pays (highGate (crest a₁ c₁) (t₁+0.0001)) 0 := by
  intro ι ℱ _ L₁ 𝒱 k o h hv hk _ ν hν
  obtain ⟨H⟩ := hc.shield
  have hu (d X : ℕ) [NeZero X] :
      weightAt (highGate (crest a₁ c₁) (t₁+0.0001)) d X = excess (t₁+0.0001) (crestChart a₁ c₁) d X := by
    funext y
    rfl
  simp only [hu]
  exact H.exact h hv (Nat.lt_succ_of_lt hk.2.1) hν

end
end Linnik2.Blue

end

/- BlueCrestLast -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral

open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}

open Mesa (Depth)
open Finch.Pecan (gate)

variable {a : J → Fin d → ℝ} {g g' : J → (ZMod w)ˣ → ℝ}
variable {L : I → Label} {e : (ZMod w)ˣ → ℝ} {b : (ZMod w)ˣ}

open Finch.Elm (coat tint tint_safe tint_high tint_step tint_low charge_late)
open Finch.Elm (pulse_ok root_ok root_close root_fare rootFee root)

open Hemlock (prev power power_range power_lip)

variable {s₁ s₂ x y x' y' a₁ c₁ t₁ : ℝ}

theorem ruleBlack : CrestRule 0 1.42 2.6587 := by
  refine ⟨?_,?_,?_,?_,fun z hz hp => Cord.capBlack hz hp⟩ <;>
    norm_num [Set.mem_Icc,max_def]

theorem paidBlack : Pays (highGate (crest 0 1.42) 2.6588) 0 := by
  rw [←show (2.6587:ℝ)+0.0001 = 2.6588 by norm_num]
  exact ruleBlack.paid

theorem ruleWhite : CrestRule 1 1.77 3.3498 := by
  refine ⟨?_,?_,?_,?_,fun z hz hp => Cord.capWhite hz hp⟩ <;>
    norm_num [Set.mem_Icc,max_def]

theorem paidWhite : Pays (highGate (crest 1 1.77) 3.3499) 0 := by
  rw [←show (3.3498:ℝ)+0.0001 = 3.3499 by norm_num]
  exact ruleWhite.paid

theorem ruleBerry : CrestRule (-0.5) 1.45 2.3566 := by
  refine ⟨?_,?_,?_,?_,fun z hz hp => Cord.capBerry hz hp⟩ <;>
    norm_num [Set.mem_Icc,max_def]

theorem paidBerry : Pays (highGate (crest (-0.5) 1.45) 2.3567) 0 := by
  rw [←show (2.3566:ℝ)+0.0001 = 2.3567 by norm_num]
  exact ruleBerry.paid

theorem ruleRed : CrestRule (-1.5) 1.5 1.7906 := by
  refine ⟨?_,?_,?_,?_,fun z hz hp => Cord.capRed hz hp⟩ <;>
    norm_num [Set.mem_Icc,max_def]

theorem paidRed : Pays (highGate (crest (-1.5) 1.5) 1.7907) 0 := by
  rw [←show (1.7906:ℝ)+0.0001 = 1.7907 by norm_num]
  exact ruleRed.paid

end
end Linnik2.Blue

end

/- LindenFrame -/
section
namespace Linnik2.Linden
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I : Type} [Fintype I]
variable {e : I → ℂ} {z : ℂ} {u v : I → ℝ} {A B C x y t : ℝ}

structure Frame (e : I → ℂ) (z : ℂ) : Prop where
  unit : ∀ i, ‖e i‖ = 1
  first : (𝔼 i, e i) = z
  second : (𝔼 i, (e i)^2) = z

def size (z : ℂ) : ℝ := ‖z‖^2
def a (z : ℂ) : ℝ := (1+z.re)/2-size z
def b (z : ℂ) : ℝ := (1-z.re)/2
def c (z : ℂ) : ℝ := -z.im/2

def along (z w : ℂ) : ℝ := (conj z * w).re - size z
def across (z w : ℂ) : ℝ := (conj z * w).im

lemma size_as (z : ℂ) : size z = z.re^2+z.im^2 := by
  rw [size,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

lemma parts (z : ℂ) : (size z:ℂ) = conj z * z := by
  rw [size,←Complex.normSq_eq_norm_sq,mul_comm,Complex.mul_conj]

lemma re_avg (p : I → ℂ) : (𝔼 i, p i).re = 𝔼 i, (p i).re := by
  simp only [expect_eq_sum_div_card,Complex.div_natCast_re,Complex.re_sum]

lemma im_avg (p : I → ℂ) : (𝔼 i, p i).im = 𝔼 i, (p i).im := by
  simp only [expect_eq_sum_div_card,Complex.div_natCast_im,Complex.im_sum]

lemma first (h : Frame e z) : (𝔼 i, conj z * e i) = (size z:ℂ) := by
  rw [←mul_expect,h.first,parts]

lemma second (h : Frame e z) : (𝔼 i, (conj z * e i)^2) = (size z:ℂ) * conj z := by
  simp only [mul_pow,←mul_expect,h.second,parts]
  ring

end
end Linnik2.Linden

end

/- LindenMoments -/
section
namespace Linnik2.Linden
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I : Type} [Fintype I]
variable {e : I → ℂ} {z : ℂ} {u v : I → ℝ} {A B C x y t : ℝ}

structure Data (u v : I → ℝ) (A B C : ℝ) : Prop where
  uu : (𝔼 i, (u i)^2) = A
  vv : (𝔼 i, (v i)^2) = B
  uv : (𝔼 i, u i * v i) = C

variable [Nonempty I]
lemma moments (h : Frame e z) :
    Data (fun i => along z (e i)) (fun i => across z (e i))
      (size z * a z) (size z * b z) (size z * c z) := by
  let p := fun i => conj z * e i
  have h₀ : (𝔼 i, p i) = (size z:ℂ) := first h
  have h₁ : (𝔼 i, (p i)^2) = (size z:ℂ) * conj z := second h
  have h₂ : ∀ i, (p i).re^2+(p i).im^2 = size z := by
    intro i
    rw [←size_as,size,show p i = conj z * e i from rfl,norm_mul,Complex.norm_conj,h.unit,mul_one]
    rfl
  have h₃ := congrArg Complex.re h₀
  have h₄ := congrArg Complex.im h₀
  have h₅ := congrArg Complex.re h₁
  have h₆ := congrArg Complex.im h₁
  have h₇ : (𝔼 i, ((p i).re^2+(p i).im^2)) = size z := by simp only [h₂,expect_const univ_nonempty]
  simp only [re_avg,im_avg,pow_two,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_im,Complex.conj_re,zero_mul, add_zero,sub_zero,expect_sub_distrib,expect_add_distrib] at h₃ h₄ h₅ h₆ h₇
  have h₈ : (𝔼 i, (p i).im * (p i).re) = (𝔼 i, (p i).re * (p i).im) :=
    expect_congr rfl fun i _ => mul_comm _ _
  constructor
  · change (𝔼 i, ((p i).re-size z)^2) = _
    simp only [sub_sq,expect_sub_distrib,expect_add_distrib,expect_const univ_nonempty,
      ←expect_mul,←mul_expect,h₃,a]
    simp only [pow_two]
    linarith only [h₅,h₇]
  · change (𝔼 i, (p i).im^2) = _
    rw [b]
    simp only [pow_two]
    linarith only [h₅,h₇]
  · change (𝔼 i, ((p i).re-size z)*(p i).im) = _
    simp only [sub_mul,expect_sub_distrib,←mul_expect,h₄,c]
    linarith only [h₆,h₈]

end
end Linnik2.Linden

end

/- LindenLinear -/
section
namespace Linnik2.Linden
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I : Type} [Fintype I]
variable {e : I → ℂ} {z : ℂ} {u v : I → ℝ} {A B C x y t : ℝ}

def cross (u v : I → ℝ) (p q : ℝ) (i : I) := p*u i+q*v i
def form (A B C p q r s : ℝ) := (p*r)*A+(p*s+q*r)*C+(q*s)*B

lemma Data.linear (h : Data u v A B C) (p q r s : ℝ) :
    (𝔼 i, cross u v p q i * cross u v r s i) = form A B C p q r s := by
  have aux (i : I) : cross u v p q i * cross u v r s i =
      form ((u i)^2) ((v i)^2) (u i*v i) p q r s := by unfold cross form; ring
  simp only [aux,form,expect_add_distrib,←mul_expect,h.uu,h.uv,h.vv]

lemma Data.quad (h : Data u v A B C) (p q : ℝ) :
    (𝔼 i, cross u v p q i ^ 2) = form A B C p q p q := by
  simp only [pow_two,h.linear]

def pair (u v : I → ℝ) (i j : I) := cross u v (u i) (v i/3) j
def bridge (u v : I → ℝ) (i j : I) := cross u v (v i/3) (u i/3) j
def triple (u v : I → ℝ) (i j k : I) :=
  cross u v (pair u v i j) (bridge u v i j) k

def rho (A B C : ℝ) := A^2+2*C^2/3+B^2/9
def theta (A B C : ℝ) := 2*(A*B+C^2)/9
def iota (A B C : ℝ) := 2*A*C/3+2*B*C/9
def tau (A B C : ℝ) := A^3+2*A*C^2+A*B^2/3+2*B*C^2/3

lemma Data.two (h : Data u v A B C) :
    (𝔼 i, 𝔼 j, (pair u v i j)^2) = rho A B C := by
  have eq (i : I) : form A B C (u i) (v i/3) (u i) (v i/3) =
      A*(u i)^2+(2*C/3)*(u i*v i)+(B/9)*(v i)^2 := by unfold form; ring
  simp only [pair,h.quad,eq,expect_add_distrib,←mul_expect,h.uu,h.vv,h.uv]
  unfold rho
  ring

end
end Linnik2.Linden

end

/- LindenCubic -/
section
namespace Linnik2.Linden
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I : Type} [Fintype I]
variable {e : I → ℂ} {z : ℂ} {u v : I → ℝ} {A B C x y t : ℝ}

lemma Data.link (h : Data u v A B C) :
    (𝔼 i, 𝔼 j, (bridge u v i j)^2) = theta A B C := by
  have eq (i : I) : form A B C (v i/3) (u i/3) (v i/3) (u i/3) =
      (B/9)*(u i)^2+(2*C/9)*(u i*v i)+(A/9)*(v i)^2 := by unfold form; ring
  simp only [bridge,h.quad,eq,expect_add_distrib,←mul_expect,h.uu,h.vv,h.uv]
  unfold theta
  ring

lemma Data.mix (h : Data u v A B C) :
    (𝔼 i, 𝔼 j, pair u v i j * bridge u v i j) = iota A B C := by
  have eq (i : I) : form A B C (u i) (v i/3) (v i/3) (u i/3) =
      (C/3)*(u i)^2+(A/3+B/9)*(u i*v i)+(C/9)*(v i)^2 := by unfold form; ring
  simp only [bridge,pair,h.linear,eq,expect_add_distrib,←mul_expect,h.uu,h.vv,h.uv]
  unfold iota
  ring

lemma Data.three (h : Data u v A B C) :
    (𝔼 i, 𝔼 j, 𝔼 k, (triple u v i j k)^2) = tau A B C := by
  have eq (p q : ℝ) : form A B C p q p q = A*p^2+(2*C)*(p*q)+B*q^2 := by
    unfold form
    ring
  simp only [triple,h.quad,eq,expect_add_distrib,←mul_expect,h.two,h.mix,h.link]
  unfold tau rho iota theta
  ring

end
end Linnik2.Linden

end

/- LindenPolar -/
section
namespace Linnik2.Linden
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I : Type} [Fintype I]
variable {e : I → ℂ} {z : ℂ} {u v : I → ℝ} {A B C x y t : ℝ}

def dot (p q : ℂ) := (conj p * q).re

def single (z p : ℂ) := size z * dot z p
def double (z p q : ℂ) := (2*dot z p*dot z q + size z*dot p q)/3
def third (z p q r : ℂ) :=
  (dot z p*dot q r+dot z q*dot p r+dot z r*dot p q)/3

lemma dot_self (z : ℂ) : dot z z = size z := by
  rw [dot,←parts,Complex.ofReal_re]

lemma prep (z p : ℂ) : dot z (p-z) = along z p := by
  rw [dot,mul_sub,Complex.sub_re,←parts,Complex.ofReal_re,along]

lemma area (z p q : ℂ) :
    size z*dot (p-z) (q-z) = along z p*along z q+across z p*across z q := by
  have hs : size z*dot (p-z) (q-z) =
      dot (conj z * (p-z)) (conj z * (q-z)) := by
    have eq : conj (conj z * (p-z)) * (conj z * (q-z)) =
        (size z:ℂ) * (conj (p-z) * (q-z)) := by
      rw [map_mul,starRingEnd_self_apply,parts]
      ring
    rw [dot,dot,eq,Complex.mul_re (↑(size z):ℂ),Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
  rw [hs,←prep,←prep]
  have im (r : ℂ) : (conj z * (r-z)).im = across z r := by
    rw [mul_sub,Complex.sub_im,←parts,Complex.ofReal_im,sub_zero,across]
  rw [dot,Complex.mul_re,Complex.conj_re,Complex.conj_im,im,im,dot,dot]
  ring

lemma pair_dot (z p q : ℂ) :
    double z (p-z) (q-z) = along z p*along z q + across z p*across z q/3 := by
  rw [double,prep,prep,area]
  ring

lemma triple_dot (z p q r : ℂ) :
    size z * third z (p-z) (q-z) (r-z) =
      (along z p*along z q + across z p*across z q/3) * along z r +
      (across z p*along z q + along z p*across z q)/3 * across z r := by
  unfold third
  simp only [prep]
  rw [←mul_div_assoc,mul_add,mul_add,mul_left_comm (size z) (along z p),
      mul_left_comm (size z) (along z q),mul_left_comm (size z) (along z r),
      area,area,area]
  ring

end
end Linnik2.Linden

end

/- LindenDiagonal -/
section
namespace Linnik2.Linden
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I : Type} [Fintype I]
variable {e : I → ℂ} {z : ℂ} {u v : I → ℝ} {A B C x y t : ℝ}

variable [Nonempty I]
theorem Frame.one (h : Frame e z) :
    (𝔼 i, single z (e i-z) ^ 2) = size z^3*a z := by
  simp only [single,prep,mul_pow,←mul_expect,(moments h).uu]
  ring

theorem Frame.two (h : Frame e z) :
    (𝔼 i, 𝔼 j, (double z (e i-z) (e j-z)) ^ 2) = size z^2*rho (a z) (b z) (c z) := by
  have he (i j : I) : double z (e i-z) (e j-z) =
      pair (fun i => along z (e i)) (fun i => across z (e i)) i j := by
    rw [pair_dot,pair,cross]
    ring
  simp only [he,(moments h).two]
  unfold rho
  ring

theorem Frame.three (h : Frame e z) :
    (𝔼 i, 𝔼 j, 𝔼 k, (third z (e i-z) (e j-z) (e k-z))^2) =
      size z * tau (a z) (b z) (c z) := by
  by_cases hz : z = 0
  · subst z
    simp [size,third,dot]
  apply mul_left_cancel₀ (pow_ne_zero 2 (show size z ≠ 0 from pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)))
  have he (i j k : I) : size z * third z (e i-z) (e j-z) (e k-z) =
      triple (fun i => along z (e i)) (fun i => across z (e i)) i j k := by
    rw [triple_dot]
    unfold triple pair bridge cross
    ring
  simp only [mul_expect,←mul_pow,he,(moments h).three]
  unfold tau
  ring

end
end Linnik2.Linden

end

/- LindenPSD -/
section
namespace Linnik2.Linden
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I : Type} [Fintype I]
variable {e : I → ℂ} {z : ℂ} {u v : I → ℝ} {A B C x y t : ℝ}

variable [Nonempty I]

structure Region (z : ℂ) : Prop where
  ha : 0 ≤ a z
  hb : 0 ≤ b z
  hc : c z^2 ≤ a z * b z

lemma Frame.region (h : Frame e z) : Region z := by
  by_cases hz : z = 0
  · subst z
    constructor <;> norm_num [a,b,c,size]
  have hs : 0 < size z := pow_pos (norm_pos_iff.mpr hz) _
  have w := moments h
  constructor
  · apply nonneg_of_mul_nonneg_right _ hs
    rw [←w.uu]
    exact expect_nonneg fun _ _ => sq_nonneg _
  · apply nonneg_of_mul_nonneg_right _ hs
    rw [←w.vv]
    exact expect_nonneg fun _ _ => sq_nonneg _
  · have H := expect_mul_sq_le_sq_mul_sq univ (fun i => along z (e i)) (fun i => across z (e i))
    rw [w.uu,w.vv,w.uv] at H
    apply le_of_mul_le_mul_left _ (pow_pos hs 2)
    linarith only [H]

lemma Region.lower (h : Region z) : -(1/2 : ℝ) ≤ z.re := by
  have hh := h.ha
  rw [a,size_as] at hh
  nlinarith only [hh,sq_nonneg z.im,sq_nonneg (z.re+1/2)]

lemma Region.upper (h : Region z) : z.re ≤ 1 := by
  have hh := h.hb
  unfold b at hh
  linarith

lemma Region.sum (_ : Region z) : a z+b z ≤ 1 := by
  unfold a b
  linarith only [show 0 ≤ size z from sq_nonneg _]

lemma top (z : ℂ) : a z ≤ 9/16 := by
  rw [a,size_as]
  linarith only [sq_nonneg (z.re-1/4),sq_nonneg z.im]

end
end Linnik2.Linden

end

/- LindenEdge -/
section
namespace Linnik2.Linden
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I : Type} [Fintype I]
variable {e : I → ℂ} {z : ℂ} {u v : I → ℝ} {A B C x y t : ℝ}

def flatA (y : ℝ) := (1+y)/2-y^2
def flatB (y : ℝ) := (1-y)/2

lemma rho_real (hl : -(1/2:ℝ) ≤ y) (hr : y ≤ 1) :
    rho (flatA y) (flatB y) 0 ≤ 1/3 := by
  let p := -y^2+27*y/50+92117/90000
  have hp : 1/20 ≤ p := by
    unfold p
    linarith only [mul_nonneg (show 0 ≤ y+1/2 by linarith) (sub_nonneg.mpr hr),
      hl,hr]
  unfold p at hp
  unfold rho flatA flatB
  linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg (y-0.23)),
    sq_nonneg (y-0.23-0.0219023),hl,hr]

def rpoly (y : ℝ) :=
  y^4-27*y^3/25-34931*y^2/30000+1087891*y/1500000+17119161/20000000

lemma rpoly_bound (hl : -(1/2:ℝ) ≤ y) (hr : y ≤ 1) :
    1/20 ≤ rpoly y := by
  let p := y+1/2
  let q := 1-y
  have ep : 0 ≤ p := by unfold p; linarith
  have eq : 0 ≤ q := sub_nonneg.mpr hr
  have h : (3/2:ℝ)^4*(rpoly y-1/20) =
      5737041/20000000*p^4 + 6031543/2500000*p^3*q +
      91069143/10000000*p^2*q^2 + 5670963/2500000*p*q^3 +
      6994721/20000000*q^4 := by
    unfold p q rpoly
    ring
  have hx : 0 ≤ (3/2:ℝ)^4*(rpoly y-1/20) := by rw [h]; positivity
  linarith only [hx]

lemma tau_real (hl : -(1/2:ℝ) ≤ y) (hr : y ≤ 1) :
    tau (flatA y) (flatB y) 0 ≤ 0.206 := by
  have h := rpoly_bound hl hr
  unfold rpoly at h
  unfold tau flatA flatB
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (y-0.21)),
    sq_nonneg (y-0.21-0.0581495),hl,hr]

end
end Linnik2.Linden

end

/- LindenMax -/
section
namespace Linnik2.Linden
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I : Type} [Fintype I]
variable {e : I → ℂ} {z : ℂ} {u v : I → ℝ} {A B C x y t : ℝ}

lemma base (z : ℂ) : flatA z.re = a z + 4*c z^2 := by
  rw [flatA,a,size_as,c]
  ring

lemma rho_push (h : 1/12 ≤ A) : rho A B C ≤ rho (A+4*C^2) B 0 := by
  unfold rho
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg C),sq_nonneg (C^2)]

lemma tau_push (h : 0.206 ≤ A) : tau A B C ≤ tau (A+4*C^2) B 0 := by
  have hh : 0 ≤ 3*A^2+12*A*C^2+16*C^4+B^2/3-A/2-B/6 := by
    linarith only [sq_nonneg (A-0.206),sq_nonneg (B-1/4),h,sq_nonneg (C^2),
      mul_nonneg (show 0 ≤ A by linarith) (sq_nonneg C)]
  unfold tau
  linarith only [mul_nonneg (sq_nonneg C) hh]

lemma Region.rho_bound (h : Region z) : rho (a z) (b z) (c z) ≤ 1/3 := by
  rcases le_total (1/12) (a z) with h₁ | h₁
  · have h₂ := rho_real h.lower h.upper
    rw [base] at h₂
    exact (rho_push h₁).trans h₂
  have hu : a z+b z/3 ≤ 1/2 := by linarith only [h.sum,h₁]
  refine le_trans (b:=(a z+b z/3)^2) ?_ ?_
  · unfold rho
    linarith only [h.hc]
  · nlinarith only [hu,h.ha,h.hb]

lemma Region.tau_bound (h : Region z) : tau (a z) (b z) (c z) ≤ 0.206 := by
  rcases le_total 0.206 (a z) with h₁ | h₁
  · have h₂ := tau_real h.lower h.upper
    rw [base] at h₂
    exact (tau_push h₁).trans h₂
  refine le_trans (b:=a z*(a z+b z)^2) ?_ ?_
  · unfold tau
    linarith only [mul_le_mul_of_nonneg_left h.hc h.ha,mul_le_mul_of_nonneg_left h.hc h.hb]
  · exact (mul_le_of_le_one_right h.ha (pow_le_one₀ (add_nonneg h.ha h.hb) h.sum)).trans h₁

end
end Linnik2.Linden

end

/- LindenOrbit -/
section
namespace Linnik2.Linden
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I : Type} [Fintype I]
variable {e : I → ℂ} {z : ℂ} {u v : I → ℝ} {A B C x y t : ℝ}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n r l : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}

lemma repeat_slot (hr : r ∣ Q) (l : ℕ) (p : ZMod Q) :
    slotChar r l p ^ 2 = slotChar r (l+l) p := by
  let : NeZero r := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne Q) hr⟩
  rw [slotChar_std hr,sq,←AddChar.map_add_eq_mul,slotChar_std hr,Nat.cast_add,add_mul]

lemma repeat_limit (w : Wide Q n) (hr : r ∣ Q) (l : ℕ) :
    oddOrbitLimit r (l+l) = oddOrbitLimit r l := by
  have ho := Odd.of_dvd_nat w.odd hr
  have hw := w.cycle.of_dvd hr
  rw [←orbitChar_mean ho hw,←orbitChar_square ho hw l]
  refine expect_congr rfl fun i _ => ?_
  rw [←slotChar_two hr,←slotChar_two hr,repeat_slot hr]

def letter (n Q : ℕ) [NeZero Q] (r l : ℕ) (i : Fin n) :=
  slotChar r l (spark (Q:=Q) i)

theorem orbit (w : Wide Q n) (hr : r ∣ Q) (l : ℕ) :
    Frame (letter n Q r l) (oddOrbitLimit r l) := by
  have ho := Odd.of_dvd_nat w.odd hr
  have hw := w.cycle.of_dvd hr
  constructor
  · intro i
    have hp : (((2:ℂ)^i.val)).im = 0 := by
      rw [←Complex.ofReal_ofNat,←Complex.ofReal_pow,Complex.ofReal_im]
    simp [hp,letter,slot_spark hr,orbitChar,phase,Complex.norm_exp]
  · exact spark_mean hr ho hw _
  · simp only [letter,repeat_slot hr,spark_mean hr ho hw,repeat_limit w hr]

end
end Linnik2.Linden

end

/- LindenBands -/
section
namespace Linnik2.Linden
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I : Type} [Fintype I]
variable {e : I → ℂ} {z : ℂ} {u v : I → ℝ} {A B C x y t : ℝ}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n r l : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}

def centered (n Q : ℕ) [NeZero Q] (r l : ℕ) (i : Fin n) :=
  letter n Q r l i - oddOrbitLimit r l

def linear (Q : ℕ) [NeZero Q] (i : Fin n) (r l : ℕ) :=
  single (oddOrbitLimit r l) (centered n Q r l i)

def quadratic (Q : ℕ) [NeZero Q] (i : Fin n × Fin n) (r l : ℕ) :=
  double (oddOrbitLimit r l) (centered n Q r l i.1) (centered n Q r l i.2)

def cubic (Q : ℕ) [NeZero Q] (i : Fin n × Fin n × Fin n) (r l : ℕ) :=
  third (oddOrbitLimit r l) (centered n Q r l i.1)
    (centered n Q r l i.2.1) (centered n Q r l i.2.2)

def Major (K : I → ℕ → ℕ → ℝ) (S : Finset ℕ) (d : ℕ) (R : ℝ) : Prop :=
  ∀ r ∈ S, ∀ l ∈ openNumerators r,
    (𝔼 i, (K i r l)^2) ≤ R * ‖oddOrbitLimit r l‖^(2*d)

lemma one_major (w : Wide Q n) :
    Major (linear (n:=n) Q) Q.divisors 3 (9/16) := by
  intro r hr l _
  have h := orbit w (Nat.dvd_of_mem_divisors hr) l
  simp only [linear,centered,h.one,size,←pow_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (top _) (by positivity)

lemma two_major (w : Wide Q n) :
    Major (quadratic (n:=n) Q) Q.divisors 2 (1/3) := by
  intro r hr l _
  have h := orbit w (Nat.dvd_of_mem_divisors hr) l
  rw [←univ_product_univ,expect_product]
  simp only [quadratic,centered,h.two,size,←pow_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h.region.rho_bound (by positivity)

lemma three_major (w : Wide Q n) :
    Major (cubic (n:=n) Q) Q.divisors 1 0.206 := by
  intro r hr l _
  have h := orbit w (Nat.dvd_of_mem_divisors hr) l
  simp only [←univ_product_univ,expect_product,cubic,centered,h.three,size,mul_one]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h.region.tau_bound (by positivity)

end
end Linnik2.Linden

end

/- LindenRoot -/
section
namespace Linnik2.Linden
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I : Type} [Fintype I]
variable {e : I → ℂ} {z : ℂ} {u v : I → ℝ} {A B C x y t : ℝ}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n r l : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}

variable {d : ℕ} {R : ℝ} {p : ZMod Q} {K : I → ℕ → ℕ → ℝ}

def scale (r : ℕ) : ℝ := if 3 ∣ r then 4 else 1

def stripe (p : ZMod Q) (r l : ℕ) : ℂ :=
  1 + slotChar r l p - conj (slotChar r l p)

lemma small_root (h : z^2 = conj z) (hu : z*conj z = 1) :
    ‖1+z-conj z‖^2 ≤ 4 := by
  by_cases he : z = 1
  · simp [he]
  have hb : z^2+z+1 = 0 := by
    apply (mul_eq_zero.mp (show (z-1) * (z^2+z+1) = 0 by
      linear_combination z*h + hu)).resolve_left (sub_ne_zero.mpr he)
  apply le_of_eq
  apply Complex.ofReal_injective
  rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
  simp only [map_sub,map_add,map_one,starRingEnd_self_apply,Complex.ofReal_ofNat]
  rw [←h]
  linear_combination (-z^2+3*z-3)*hb

lemma low_root (hr : r ∣ Q) (hp : p+p+p=0) (h : ¬3 ∣ r) (l : ℕ) :
    slotChar r l p = 1 := by
  let : NeZero r := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne Q) hr⟩
  let g := ZMod.castHom hr (ZMod r)
  have hu : IsUnit ((3:ℕ):ZMod r) :=
    (ZMod.isUnit_iff_coprime 3 r).2 ((Nat.prime_three.coprime_iff_not_dvd).mpr h)
  have hg : g p = 0 := by
    apply hu.mul_left_cancel
    simp only [mul_zero,Nat.cast_ofNat,show (3:ZMod r) = 1+1+1 by norm_num, add_mul,one_mul,←map_add,hp,map_zero]
  rw [slotChar_std hr,hg,mul_zero,AddChar.map_zero_eq_one]

end
end Linnik2.Linden

end

/- LindenStripe -/
section
namespace Linnik2.Linden
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I : Type} [Fintype I]
variable {e : I → ℂ} {z : ℂ} {u v : I → ℝ} {A B C x y t : ℝ}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n r l : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}

variable {d : ℕ} {R : ℝ} {p : ZMod Q} {K : I → ℕ → ℕ → ℝ}

lemma stripe_bound (hr : r ∣ Q) (hp : p+p+p=0) (l : ℕ) :
    ‖stripe p r l‖^2 ≤ scale r := by
  by_cases h : 3 ∣ r
  · rw [scale,ite_eq_left h]
    have hz : slotChar r l (0:ZMod Q) = 1 := (signal hr l).map_zero_eq_one
    have h₁ : conj (slotChar r l p) = slotChar r l (p+p) := by
      have hpn : p+p = -p := eq_neg_of_add_eq_zero_left hp
      rw [hpn,←zero_sub,slotChar_sub hr,hz,one_mul]
    refine small_root (by rw [sq,h₁,slotChar_add hr]) ?_
    rw [h₁,←slotChar_add hr,←add_assoc,hp,hz]
  simp [scale,h,stripe,low_root hr hp h]

def shade (p : ZMod Q) (K : I → ℕ → ℕ → ℝ) (i : I) (r l : ℕ) : ℂ :=
  stripe p r l * (K i r l : ℂ)

def sheet (p : ZMod Q) (S : Finset ℕ) (K : I → ℕ → ℕ → ℝ) (i : I) (x : ZMod Q) : ℝ :=
  (compose Q S (shade p K i) x).re

omit [Fintype I] in
theorem sheet_tint (p : ZMod Q) (S : Finset ℕ) (K : I → ℕ → ℕ → ℝ) (i : I) :
    sheet p S K i = Briar.tint p
      (fun x => (compose Q S (fun r l => (K i r l:ℂ)) x).re) := by
  funext x
  rw [sheet,Briar.tint,←Complex.add_re,←Complex.sub_re]
  apply congrArg Complex.re
  simp only [compose,synth,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun r hr => sum_congr rfl fun l _ => ?_
  by_cases hf : r ∈ S
  · have hd := Nat.dvd_of_mem_divisors hr
    simp only [shade,stripe,ite_eq_left hf,slotChar_add hd,slotChar_sub hd]
    ring
  simp [hf]

end
end Linnik2.Linden

end

/- LindenEnergy -/
section
namespace Linnik2.Linden
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I : Type} [Fintype I]
variable {e : I → ℂ} {z : ℂ} {u v : I → ℝ} {A B C x y t : ℝ}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n r l : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}

variable {d : ℕ} {R : ℝ} {p : ZMod Q} {K : I → ℕ → ℕ → ℝ}

theorem Major.point (h : Major K Q.divisors d R) (hp : p+p+p=0)
    (hr : r ∈ Q.divisors) (hl : l ∈ openNumerators r) :
    (𝔼 i, ‖shade p K i r l‖^2) ≤
      scale r * R * ‖oddOrbitLimit r l‖^(2*d) := by
  have h₀ : 0 ≤ 𝔼 i, (K i r l)^2 := expect_nonneg fun i _ => sq_nonneg _
  have hs : 0 ≤ scale r := by unfold scale; split_ifs <;> norm_num
  simp only [shade,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,←mul_expect]
  rw [mul_assoc (scale r)]
  exact mul_le_mul (stripe_bound (Nat.dvd_of_mem_divisors hr) hp l)
    (h _ hr _ hl) h₀ hs

theorem Major.level (h : Major K Q.divisors d R) (hp : p+p+p=0)
    (hr : r ∈ Q.divisors) :
    (𝔼 i, energy (shade p K i) r) ≤ scale r*R*tailMoment r d := by
  simp only [energy,←expect_div,expect_sum_comm,tailMoment,GBLin.AliasPack.prim,
    ←mul_div_assoc,mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun l hl => h.point hp hr hl) (sq_nonneg _)

theorem Major.total (h : Major K Q.divisors d R) (hp : p+p+p=0)
    (hs : Squarefree Q) (hd : S ⊆ Q.divisors) :
    (𝔼 i, 𝔼 x, (sheet p S K i x)^2) ≤
      ∑ r ∈ S, scale r*R*tailMoment r d := by
  refine le_trans (b:=𝔼 i, 𝔼 x, ‖compose Q S (shade p K i) x‖^2) ?_ ?_
  · refine expect_le_expect fun i _ => expect_le_expect fun x _ => ?_
    rw [sheet,←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  simp only [exact_energy hs hd,expect_sum_comm]
  exact sum_le_sum fun _ hr => h.level hp (hd hr)

end
end Linnik2.Linden

end

/- LindenTangent -/
section
namespace Linnik2.Linden
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I : Type} [Fintype I]
variable {e : I → ℂ} {z : ℂ} {u v : I → ℝ} {A B C x y t : ℝ}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n r l : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}

variable {d : ℕ} {R : ℝ} {p : ZMod Q} {K : I → ℕ → ℕ → ℝ}

lemma first_slope (z : ℂ) : a z ≤ 0.646-0.57*size z := by
  rw [a,size_as]
  linarith only [sq_nonneg z.im,sq_nonneg (z.re-25/43)]

def guide (x : ℝ) := 0.235*x+4.5*x^2

lemma first_line (hx : 0 ≤ x) :
    x^2 * (0.646-0.57*x) ≤ 0.0083+0.0734*guide x := by
  unfold guide
  linarith only [hx,sq_nonneg (x-0.34),mul_nonneg hx (sq_nonneg (x-0.34)),
    sq_nonneg (x-0.338)]

def field (x y : ℝ) :=
  (2*y^2-18*y*x+8*y+18*x^2-15*x+5)/18

lemma field_eq (z : ℂ) : rho (a z) (b z) (c z) = field (size z) z.re := by
  rw [rho,a,b,c,field,size_as]
  ring

lemma move {p q : ℝ} (h₁ : p ≤ y) (h₂ : y ≤ q) :
    field x y ≤ field x p ∨ field x y ≤ field x q := by
  by_cases h : 2*y+2*q-18*x+8 ≤ 0
  · left
    have ht : 2*y+2*p-18*x+8 ≤ 0 := by linarith only [h₁,h₂,h]
    unfold field
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₁) ht]
  right
  unfold field
  linarith only [mul_nonneg (sub_nonneg.mpr h₂) (not_le.mp h).le]

end
end Linnik2.Linden

end

/- LindenEndpoints -/
section
namespace Linnik2.Linden
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I : Type} [Fintype I]
variable {e : I → ℂ} {z : ℂ} {u v : I → ℝ} {A B C x y t : ℝ}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n r l : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}

variable {d : ℕ} {R : ℝ} {p : ZMod Q} {K : I → ℕ → ℕ → ℝ}

lemma left (hx : 0 ≤ x) : x*field x (2*x-1) ≤ 0.067+0.008*guide x := by
  unfold field guide
  linarith only [hx,sq_nonneg (x-0.64),mul_nonneg hx (sq_nonneg (x-0.64))]

lemma quartic (hy : 0 ≤ y) (h : y ≤ 1) :
    0 ≤ -y^4 - y^3/6 + 16273*y^2/18000 + 667*y/1000 + 12612599/64800000 := by
  linarith only [hy,mul_nonneg hy (sub_nonneg.mpr h),
    mul_nonneg (sq_nonneg y) (sub_nonneg.mpr h),
    mul_nonneg (pow_nonneg hy 3) (sub_nonneg.mpr h)]

lemma right (hy : 0 ≤ y) (h : y ≤ 1) :
    y^2*field (y^2) y ≤ 0.067+0.008*guide (y^2) := by
  unfold field guide
  linarith only [hy,mul_nonneg (quartic hy h) (sq_nonneg (y-7/12))]

lemma Region.improved (h : Region z) :
    size z*rho (a z) (b z) (c z) ≤ 0.067+0.008*guide (size z) := by
  have hn : 0 ≤ size z := sq_nonneg _
  have ha : 2*size z-1 ≤ z.re := by
    have hh := h.ha
    unfold a at hh
    linarith
  have hb : ‖z‖ ≤ 1 := by
    have hs : ‖z‖^2 ≤ 1 := by
      change size z ≤ 1
      linarith only [ha,h.upper]
    nlinarith only [hs,sq_nonneg (‖z‖-1)]
  rw [field_eq]
  rcases move (x:=size z) ha (Complex.re_le_norm z) with hl|hr
  · exact (mul_le_mul_of_nonneg_left hl hn).trans (left hn)
  exact (mul_le_mul_of_nonneg_left hr hn).trans (right (norm_nonneg z) hb)

end
end Linnik2.Linden

end

/- LindenPlan -/
section
namespace Linnik2.Linden
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I : Type} [Fintype I]
variable {e : I → ℂ} {z : ℂ} {u v : I → ℝ} {A B C x y t : ℝ}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n r l : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}

variable {d : ℕ} {R : ℝ} {p : ZMod Q} {K : I → ℕ → ℕ → ℝ}

def Plan (K : I → ℕ → ℕ → ℝ) (S : Finset ℕ) (A B : ℝ) : Prop :=
  ∀ r ∈ S, ∀ l ∈ openNumerators r,
    (𝔼 i, (K i r l)^2) ≤
       size (oddOrbitLimit r l)*(A+B*guide (size (oddOrbitLimit r l)))

lemma one_plan (w : Wide Q n) :
    Plan (linear (n:=n) Q) Q.divisors 0.0083 0.0734 := by
  intro r hr l _
  have h := orbit w (Nat.dvd_of_mem_divisors hr) l
  simp only [linear,centered,h.one]
  set z := oddOrbitLimit r l
  have hn : 0 ≤ size z := sq_nonneg _
  rw [pow_succ',mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (first_slope z)
    (sq_nonneg _)).trans (first_line hn)) hn

lemma two_plan (w : Wide Q n) :
    Plan (quadratic (n:=n) Q) Q.divisors 0.067 0.008 := by
  intro r hr l _
  have h := orbit w (Nat.dvd_of_mem_divisors hr) l
  rw [←univ_product_univ,expect_product]
  simp only [quadratic,centered,h.two]
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left h.region.improved (sq_nonneg _)

lemma three_plan (w : Wide Q n) :
    Plan (cubic (n:=n) Q) Q.divisors 0.206 0 := by
  intro r hr l hl
  simp only [zero_mul,add_zero,mul_comm _ (0.206:ℝ)]
  exact three_major w _ hr _ hl

end
end Linnik2.Linden

end

/- LindenRate -/
section
namespace Linnik2.Linden
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I : Type} [Fintype I]
variable {e : I → ℂ} {z : ℂ} {u v : I → ℝ} {A B C x y t : ℝ}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n r l : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}

variable {d : ℕ} {R : ℝ} {p : ZMod Q} {K : I → ℕ → ℕ → ℝ}

def rate (A B : ℝ) (r : ℕ) := A*tailMoment r 1 +
    B*(0.235*tailMoment r 2+4.5*tailMoment r 3)

lemma fare_identity (z : ℂ) (A B : ℝ) :
    size z*(A+B*guide (size z)) =
      A*‖z‖^(2*1)+B*(0.235*‖z‖^(2*2)+4.5*‖z‖^(2*3)) := by
  unfold size guide
  ring

theorem Plan.point (h : Plan K Q.divisors A B) (hp : p+p+p=0)
    (hr : r ∈ Q.divisors) (hl : l ∈ openNumerators r) :
    (𝔼 i, ‖shade p K i r l‖^2) ≤
      scale r * (size (oddOrbitLimit r l) * (A+B*guide (size (oddOrbitLimit r l)))) := by
  have h₀ : 0 ≤ 𝔼 i, (K i r l)^2 := expect_nonneg fun i _ => sq_nonneg _
  have hs : 0 ≤ scale r := by unfold scale; split_ifs <;> norm_num
  simp only [shade,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,←mul_expect]
  exact mul_le_mul (stripe_bound (Nat.dvd_of_mem_divisors hr) hp l)
    (h _ hr _ hl) h₀ hs

theorem Plan.level (h : Plan K Q.divisors A B) (hp : p+p+p=0)
    (hr : r ∈ Q.divisors) :
    (𝔼 i, energy (shade p K i) r) ≤ scale r*rate A B r := by
  simp only [energy,←expect_div,expect_sum_comm,rate,tailMoment,GBLin.AliasPack.prim,
    ←mul_div_assoc,←add_div,mul_sum,←sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine sum_le_sum fun l hl => ?_
  simpa only [fare_identity] using h.point hp hr hl

theorem Plan.total (h : Plan K Q.divisors A B) (hp : p+p+p=0)
    (hs : Squarefree Q) (hd : S ⊆ Q.divisors) :
    (𝔼 i, 𝔼 x, (sheet p S K i x)^2) ≤ ∑ r ∈ S, scale r*rate A B r := by
  refine le_trans (b:=𝔼 i, 𝔼 x, ‖compose Q S (shade p K i) x‖^2) ?_ ?_
  · refine expect_le_expect fun i _ => expect_le_expect fun x _ => ?_
    rw [sheet,←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  simp only [exact_energy hs hd,expect_sum_comm]
  exact sum_le_sum fun _ hr => h.level hp (hd hr)

end
end Linnik2.Linden

end

/- LindenTail -/
section
namespace Linnik2.Linden
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I : Type} [Fintype I]
variable {e : I → ℂ} {z : ℂ} {u v : I → ℝ} {A B C x y t : ℝ}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n r l : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}

variable {d : ℕ} {R : ℝ} {p : ZMod Q} {K : I → ℕ → ℕ → ℝ}

theorem rate_bound (h : ∀ q ∈ S, Odd q ∧ Squarefree q)
    (ht : ∀ q ∈ S, 16384 ≤ q) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∑ q ∈ S, scale q*rate A B q) ≤ 4*(A*0.00190024626749+B*0.001135) := by
  have h₁ := Avenue.tail h ht
  have h₂ := (sum_le_sum (s:=S) fun q _ => Briar.bill q).trans (tail_moment S h ht)
  have h₃ := sum_nonneg (s:=S) fun q _ => tailMoment_nonneg q 1
  simp only [sum_add_distrib,←mul_sum] at h₂
  refine le_trans (b:=4 * ∑ q ∈ S, rate A B q) ?_ ?_
  · rw [mul_sum]
    refine sum_le_sum fun q _ => mul_le_mul_of_nonneg_right ?_ ?_
    · unfold scale
      split_ifs <;> norm_num
    have u₁ := tailMoment_nonneg q 1
    have u₂ := tailMoment_nonneg q 2
    have u₃ := tailMoment_nonneg q 3
    unfold rate
    positivity
  simp only [rate,sum_add_distrib,←mul_sum]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₁ hA)
    (mul_le_mul_of_nonneg_left (by linarith only [h₂,h₃]) hB)) (by norm_num)

theorem tail_squares (w : Wide Q n) (hp : p+p+p=0) (hd : S ⊆ Q.divisors)
    (ht : ∀ q ∈ S, 16384 ≤ q) :
    (𝔼 i, 𝔼 x, (sheet p S (linear (n:=n) Q) i x)^2) ≤ 0.019908^2 ∧
    (𝔼 i, 𝔼 x, (sheet p S (quadratic (n:=n) Q) i x)^2) ≤ 0.023358^2 ∧
    (𝔼 i, 𝔼 x, (sheet p S (cubic (n:=n) Q) i x)^2) ≤ 0.039571^2 := by
  have hs (q : ℕ) (hq : q ∈ S) : Odd q ∧ Squarefree q :=
    ⟨Odd.of_dvd_nat w.odd (Nat.dvd_of_mem_divisors (hd hq)),
      w.sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors (hd hq))⟩
  refine ⟨((one_plan w).total hp w.sq hd).trans ?_,
    ((two_plan w).total hp w.sq hd).trans ?_,((three_plan w).total hp w.sq hd).trans ?_⟩
  all_goals
    refine (rate_bound hs ht (by norm_num) (by norm_num)).trans ?_
    norm_num

end
end Linnik2.Linden

end

/- OakWord -/
section
namespace Linnik2.Skew.Band.Sedge.Oak
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}

def Clean (z : ℕ) := ∀ k ≤ topIndex, slot k z ≤ 1
def openCell (z k : ℕ) := k ≠ 0 ∧ k ≤ topIndex ∧ slot k z = 0

instance (z k : ℕ) : Decidable (openCell z k) := by unfold openCell; infer_instance

lemma div30 (n : ℕ) : n >>> 30 = n / radix := by
  rw [Nat.shiftRight_eq_div_pow]
  rfl

lemma slot_mod (i n : ℕ) : slot i n = (n >>> (30*i)) % 2^30 := by
  induction i generalizing n with
  | zero => simp only [Nat.mul_zero,Nat.shiftRight_zero]; rfl
  | succ i ih =>
    rw [slot,ih,←div30, ← Nat.shiftRight_add, Nat.mul_succ, Nat.add_comm 30]

lemma slot_step (i n k : ℕ) : slot i (n >>> (30*k)) = slot (k+i) n := by
  rw [slot_mod,slot_mod, ← Nat.shiftRight_add, Nat.mul_add]

lemma slot_and (i m n : ℕ) : slot i (m &&& n) = (slot i m &&& slot i n) := by
  rw [slot_mod,slot_mod,slot_mod, Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

lemma slot_or (i m n : ℕ) : slot i (m ||| n) = (slot i m ||| slot i n) := by
  rw [slot_mod,slot_mod,slot_mod,Nat.shiftRight_or_distrib,Nat.or_mod_two_pow]

lemma spread (z i : ℕ) (hk : k ≤ n) :
    slot (k+i) z ≤ slot i (includeStep z n) := by
  induction n with
  | zero => simp [show k = 0 by omega,includeStep]
  | succ n ih =>
    rw [includeStep,slot_or]
    rcases lt_or_eq_of_le hk with h|rfl
    · exact (ih (by omega)).trans Nat.left_le_or
    rw [←slot_step]
    exact Nat.right_le_or

lemma packed_slot (hi : i ≤ topIndex) : slot i (packed j) = miss j i := by
  have h : miss j 0 < radix := (miss_le ..).trans_lt (by decide)
  cases i with
  | zero => rw [packed,slot,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  | succ i =>
    rw [packed,slot,Nat.add_mul_div_left _ _ (by decide : 0 < radix),Nat.div_eq_of_lt h,
      Nat.zero_add,leaf (by omega)]

lemma clean (j s d : ℕ) : Clean (cond (packed j) s d) := by
  intro k hk
  rw [cond,slot_and,packed_slot hk]
  exact Nat.and_le_left.trans (miss_le ..)

end
end Linnik2.Skew.Band.Sedge.Oak

end

/- OakDigits -/
section
namespace Linnik2.Skew.Band.Sedge.Oak
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}

def spill (z i : ℕ) := if 2 ≤ i then full - min (payout z i) (payout z (i-1)) else 0
def deficits (z i k : ℕ) := ∑ t ∈ range i, spill z t * slot (i+k-t) z

variable {z : ℕ}
lemma spill_le (z i : ℕ) : spill z i ≤ full := by unfold spill; split <;> omega

lemma column (z i : ℕ) : (tap z i).1 = z >>> (30*i) := by
  induction i with
  | zero => simp [tap]
  | succ i ih => rw [tap];dsimp only;rw [ih, ←Nat.shiftRight_add, Nat.mul_succ]

lemma payout_rule (z i : ℕ) : payout z i =
    if i ≠ 0 ∧ slot i z = 0 then full else ((i-2)*full-(tap z i).2.1 % radix)/(i+1) := by
  rw [payout,tap]
  dsimp only [linear]
  rw [column,slot_mod,show radix = 2^30 by decide]

lemma tap_previous (hi : 1 ≤ i) : (tap z i).2.2 = payout z (i-1) := by
  rw [payout,Nat.sub_add_cancel hi]

lemma tap_next (z i : ℕ) : (tap z (i+1)).2.1 =
    (tap z i).2.1/radix + spill z i * (z/radix) := by
  have hv : payout z i = linear (tap z i).1 i (tap z i).2.1 := rfl
  rw [tap,spill,hv]
  dsimp only
  rw [div30,div30]
  split
  · rw [tap_previous (by omega)]
  · rfl

lemma deficits_le (h : Clean z) (hi : i+k ≤ topIndex) :
    deficits z i k ≤ i*full := by
  refine (sum_le_sum (s:=range i) (g:=fun _ => full) fun t _ => ?_).trans_eq
    (by rw [sum_const, card_range, smul_eq_mul])
  exact (Nat.mul_le_mul (spill_le ..) (h _ (by omega))).trans_eq (mul_one _)

theorem tap_digits (h : Clean z) (hi : i+k ≤ topIndex) :
    slot k (tap z i).2.1 = deficits z i k := by
  induction i generalizing k with
  | zero =>
    have hz (a : ℕ) : slot a 0 = 0 := by
      induction a with
      | zero => simp [slot]
      | succ a ih => simpa [slot]
    simp [tap,deficits,hz]
  | succ i ih =>
    rw [tap_next,add_slots]
    · rw [←slot,ih (by omega),←slot,deficits,deficits,sum_range_succ]
      rw [show i+1+k-i=k+1 by omega,show i+(k+1)=i+1+k by omega]
    intro m hm
    rw [←slot,ih (by omega),←slot]
    refine lt_of_le_of_lt (Nat.add_le_add (deficits_le h (by omega))
      (Nat.mul_le_mul (spill_le ..) (h _ (by omega)))) ?_
    unfold topIndex at hi
    norm_num [radix,full]
    omega

end
end Linnik2.Skew.Band.Sedge.Oak

end

/- OakValue -/
section
namespace Linnik2.Skew.Band.Sedge.Oak
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}

variable {z : ℕ}
def fork (z i t : ℕ) :=
  if openCell z (i-t) then full else min (payout z t) (payout z (t-1))

lemma payout_le (z i : ℕ) : payout z i ≤ full := by
  rw [payout_rule]
  split
  · exact le_rfl
  rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < i+1)]
  unfold full
  omega

lemma fork_le (z i t : ℕ) : fork z i t ≤ full := by
  unfold fork
  split
  · exact le_rfl
  exact min_le_of_left_le (payout_le ..)

theorem split_cost (h : Clean z) (hi : i ≤ topIndex) :
    deficits z i 0 + (∑ t ∈ legs i, fork z i t) = (i-2)*full := by
  unfold deficits
  have hs : legs i ⊆ range i := fun t ht => mem_range.mpr (mem_Ico.mp ht).2
  rw [← sum_subset hs,←sum_add_distrib]
  · have he : (∑ _t ∈ legs i, full) = (i-2)*full := by
      rw [sum_const,legs,Nat.card_Ico,smul_eq_mul]
    refine Eq.trans (sum_congr rfl fun t ht => ?_) he
    rw [add_zero,spill,ite_eq_left (mem_Ico.mp ht).1,fork]
    have ht' := (mem_Ico.mp ht).2
    split
    · next ho => rw [ho.2.2,mul_zero,zero_add]
    · next ho =>
      have hx := h (i-t) (by omega)
      unfold openCell at ho
      rw [show slot (i-t) z = 1 by omega,mul_one,Nat.sub_add_cancel (min_le_of_left_le (payout_le ..))]
  · intro t ht hn
    have h : ¬ 2 ≤ t := fun hv => hn (mem_Ico.mpr ⟨hv,mem_range.mp ht⟩)
    rw [spill,ite_eq_right h,zero_mul]

theorem recurrence (h : Clean z) (hi : i ≤ topIndex) (hp : ¬ openCell z i) :
    payout z i * (i+1) ≤ ∑ t ∈ legs i, fork z i t := by
  have hn : ¬(i ≠ 0 ∧ slot i z = 0) := fun hh => hp ⟨hh.1,hi,hh.2⟩
  rw [payout_rule,ite_eq_right hn,←slot,tap_digits h (by omega),←split_cost h hi,
    Nat.add_sub_cancel_left]
  exact Nat.div_mul_le_self _ _
end
end Linnik2.Skew.Band.Sedge.Oak

end

/- OakHit -/
section
namespace Linnik2.Skew.Band.Sedge.Oak
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}
open scoped Classical
variable {T v u C D ε δ : ℝ} {p m t d : ℕ}

def covered (j : ℕ) (v : ℝ) := ∃ i, openCell j i ∧ cell i v

def hit (j : ℕ) (T v : ℝ) (n : ℕ) :=
  ∃ M ⊆ large T n, covered j (∑ p ∈ M, lev T p) ∨ covered j (v - ∑ p ∈ M, lev T p)

lemma covered.hit (h : covered j v) (T : ℝ) (n : ℕ) : hit j T v n :=
  ⟨∅,empty_subset _, Or.inr (by simpa using h)⟩

lemma hit.single (h : covered j (lev T p)) (hp : p.Prime) (hl : 0.0005 < lev T p)
    (hd : p ∣ n) (hn : n ≠ 0) (v : ℝ) : hit j T v n :=
  ⟨{p},singleton_subset_iff.mpr (on_prime hp hl hd hn), Or.inl (by simpa using h)⟩

lemma hit.grow (h : hit j T (v - lev T p) m) (hp : p.Prime) (hl : 0.0005 < lev T p)
    (hm : m ≠ 0) (hc : ¬ p ∣ m) : hit j T v (p*m) := by
  obtain ⟨M,hM,hw⟩ := h
  have hn := mul_ne_zero hp.ne_zero hm
  have hs : M ⊆ large T (p*m) := by
    intro r hr
    obtain ⟨hr',e⟩ := mem_filter.mp (hM hr)
    obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp hr'
    exact on_prime h₁ e (h₂.trans (dvd_mul_left _ _)) hn
  rcases hw with hw|hw
  · exact ⟨M,hs,.inl hw⟩
  have hp' : p ∉ M := fun h => hc (Nat.mem_primeFactors.mp (mem_filter.mp (hM h)).1).2.1
  refine ⟨insert p M,insert_subset (on_prime hp hl (dvd_mul_right ..) hn) hs,.inr ?_⟩
  rwa [sum_insert hp',←sub_sub]

def stock (j : ℕ) (v T : ℝ) := ∑ n ∈ scan v T, if hit j T v n then mu n else 0

lemma stock_nn (j : ℕ) (v T : ℝ) : 0 ≤ stock j v T :=
  sum_nonneg fun _ _ => by split; exact mu_nonneg _; exact le_rfl

def part (j : ℕ) (v T : ℝ) (p : ℕ) :=
  ∑ n ∈ scan v T, if p ∣ n ∧ hit j T v n then mu n else 0

lemma part_scale (hp : 0 < p) (hT : 0 < T) (v : ℝ) (j : ℕ) :
    part j v T p = ∑ m ∈ scan (v-lev T p) T, if hit j T v (p*m) then mu (p*m) else 0 := by
  rw [part,shrink p hp _ hT]
  symm
  have h : 0 < exp ((v-0.0005)*T) := exp_pos _
  have hh : ∀ n : ℕ, (if p ∣ n ∧ hit j T v n then mu n else 0) =
      if p ∣ n then (if hit j T v n then mu n else 0) else 0 := by
    intro n
    by_cases hd : p ∣ n <;> simp [hd]
  simp_rw [hh]
  conv_rhs => rw [←sum_filter,scan]
  refine sum_nbij' (fun m => p*m) (fun n => n/p) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨hx,hy⟩ := (in_win (by positivity)).mp hm
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < p)] at hx
    rw [le_div_iff₀ (by positivity : (0:ℝ) < p)] at hy
    rw [mem_filter,in_win h.le,Nat.cast_mul,mul_comm (p:ℝ)]
    exact ⟨⟨hx,hy⟩,dvd_mul_right _ _⟩
  · intro n hn
    obtain ⟨hh',hp'⟩ := mem_filter.mp hn
    rw [in_win h.le] at hh'
    rw [in_win (by positivity),div_lt_iff₀ (by positivity : (0:ℝ) < p),
      le_div_iff₀ (by positivity : (0:ℝ) < p),← Nat.cast_mul,Nat.div_mul_cancel hp']
    exact hh'
  · intro m _
    exact Nat.mul_div_cancel_left m hp
  · exact fun _ h' => Nat.mul_div_cancel' (mem_filter.mp h').2

def child (j : ℕ) (T v : ℝ) (p : ℕ) :=
  if covered j (lev T p) then pots (v-lev T p) T else stock j (v-lev T p) T

lemma child_eq (j : ℕ) (T v : ℝ) (p : ℕ) :
    child j T v p = ∑ m ∈ scan (v-lev T p) T,
      if covered j (lev T p) ∨ hit j T (v-lev T p) m then mu m else 0 := by
  by_cases h : covered j (lev T p) <;> simp [child,h,stock,pots]

lemma lift (hp : p.Prime) (hT : 0 < T) (hl : 0.0005 < lev T p) (v : ℝ) (j : ℕ) :
    atom p * (child j T v p - share (v-lev T p) T p) ≤ mark p * part j v T p := by
  rw [←mark_mul hp,mul_assoc,part_scale hp.pos hT,child_eq,share,←sum_sub_distrib,mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun m hm => ?_) (mark_nonneg _)
  by_cases hd : p ∣ m
  · rw [ite_eq_left hd]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (mu_nonneg _)
      (sub_nonpos.mpr (by split; exact le_rfl; exact mu_nonneg _)))
      (by split; exact mu_nonneg _; exact le_rfl)
  have hm' := (scan_pos hm).ne'
  rw [ite_eq_right hd,sub_zero,mu_mul (hp.coprime_iff_not_dvd.mpr hd)]
  split
  · next h =>
    have hh : hit j T v (p*m) := h.elim
      (fun h => hit.single h hp hl (dvd_mul_right ..) (mul_ne_zero hp.ne_zero hm') _)
      (fun h => h.grow hp hl hm' hd)
    rw [ite_eq_left hh]
  rw [mul_zero]
  split
  · exact mul_nonneg (mu_nonneg _) (mu_nonneg _)
  · exact le_rfl

def revenue (j i t : ℕ) (v T : ℝ) :=
  ∑ p ∈ batch i t T, mark p * part j v T p

lemma charge {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) (j : ℕ) (v T : ℝ) :
    (∑ p ∈ P, mark p * part j v T p) ≤ v*T * stock j v T := by
  simp only [stock,part,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun n hn => ?_
  by_cases he : hit j T v n
  · simp only [he,and_true,ite_true]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      ((Willow.Mean.score_le hp (scan_pos hn)).trans (scan_hi hn)) (mu_nonneg n))
    rw [score,sum_mul]
    exact sum_congr rfl fun p _ => by split <;> simp
  simp [he]

theorem budget (j : ℕ) (hT : 0 < T) (hv : cell i v) :
    (∑ t ∈ legs i, revenue j i t v T) ≤
      ((i:ℝ)+1) * 0.0005 * T * stock j v T := by
  rw [show (∑ t ∈ legs i, revenue j i t v T) =
    ∑ p ∈ (legs i).biUnion (fun t => batch i t T), mark p * part j v T p from
    (sum_biUnion (batch_disjoint hT i)).symm]
  refine (charge ?_ j v T).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv.2 hT.le) (stock_nn ..))
  intro p hp
  obtain ⟨t,ht,hp'⟩ := mem_biUnion.mp hp
  exact (batch_info hT ht hp').1

end
end Linnik2.Skew.Band.Sedge.Oak

end

/- OakPaid -/
section
namespace Linnik2.Skew.Band.Sedge.Oak
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}
open scoped Classical
variable {T v u C D ε δ : ℝ} {p m t d : ℕ}

def Paid (j : ℕ) (T K : ℝ) (i : ℕ) :=
  ∀ v : ℝ, cell i v → coins (payout j i) T - ((i:ℝ)+1)*K ≤ stock j v T

lemma Ready.base (h : Ready C D T) (hp : openCell j i) : Paid j T (debit C D) i := by
  intro v hv
  have hv' : 0.0005 ≤ v := by
    have h₁ : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hp.1
    have h₂ : (1:ℝ) ≤ i := by exact_mod_cast h₁
    linarith only [hv.1,h₂]
  have he : stock j v T = pots v T := by
    unfold stock pots
    exact sum_congr rfl fun n _ => ite_eq_left (covered.hit ⟨i,hp,hv⟩ T n)
  rw [he,payout_rule,ite_eq_left (And.intro hp.1 hp.2.2),coins_full]
  linarith only [h.all hv',mul_nonneg (Nat.cast_nonneg i) h.safe]

lemma Ready.child (h : Ready C D T) (ht : t ∈ legs i) (hp : p ∈ batch i t T)
    (hv : cell i v) (ih : ∀ k < i, Paid j T (debit C D) k) :
    coins (fork j i t) T - (i:ℝ)*debit C D ≤ Oak.child j T v p := by
  have hr := band_residual h.pos ht hp hv
  have hh := batch_info h.pos ht hp
  obtain ⟨h₂,h₁⟩ := mem_Ico.mp ht
  unfold Oak.child
  split
  · have h₃ := coins_mono h.pos (fork_le j i t)
    rw [coins_full] at h₃
    have ha : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
    linarith only [h₃,h.all ((by norm_num : (0.0005:ℝ) ≤ 0.0005).trans hr.1),
      mul_le_mul_of_nonneg_right ha h.safe]
  next hn =>
    have hc : ¬ openCell j (i-t) := fun he =>
      hn ⟨i-t,he,hh.2.1.le,hh.2.2.1⟩
    rw [fork,ite_eq_right hc]
    have move (k : ℕ) (hk : k < i) (hc : cell k (v-lev T p))
        (hl : min (payout j t) (payout j (t-1)) ≤ payout j k) :=
      (sub_le_sub (coins_mono h.pos hl) (mul_le_mul_of_nonneg_right
        (show (k:ℝ)+1 ≤ i by exact_mod_cast hk) h.safe)).trans (ih k hk _ hc)
    rcases hr.2 with ha|ha
    · exact move t h₁ ha (min_le_left ..)
    exact move (t-1) (by omega) ha (min_le_right ..)
lemma part_nn (j : ℕ) (v T : ℝ) (p : ℕ) : 0 ≤ part j v T p :=
  sum_nonneg fun _ _ => by split; exact mu_nonneg _; exact le_rfl

theorem Ready.leg (h : Ready C D T) (ht : t ∈ legs i) (hv : cell i v)
    (ih : ∀ k < i, Paid j T (debit C D) k) :
    0.0005*T*(coins (fork j i t) T - ((i:ℝ)+1)*debit C D) ≤ revenue j i t v T := by
  have h₁ := coins_mono h.pos (fork_le j i t)
  rw [coins_full] at h₁
  apply h.bill h₁
  let L := coins (fork j i t) T - (i:ℝ)*debit C D - 2
  by_cases hl : 0 ≤ L
  · refine (mul_le_mul_of_nonneg_right (h.flow i t) hl).trans ?_
    rw [Band.flow,sum_mul]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hp',_,_,hl'⟩ := batch_info h.pos ht hp
    exact (mul_le_mul_of_nonneg_left
      (sub_le_sub (Ready.child h ht hp hv ih) (h.share_le hp' hl' _)) (atom_nonneg _)).trans
        (lift hp' h.pos hl' v j)
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.wide)
    (le_of_not_ge hl)) (sum_nonneg fun _ _ => mul_nonneg (mark_nonneg _) (part_nn ..))

lemma recurrence_real (hj : Clean j) (hi : i ≤ topIndex) (hp : ¬openCell j i) (T : ℝ) (hT : 0 < T) :
    ((i:ℝ)+1) * coins (payout j i) T ≤ ∑ t ∈ legs i, coins (fork j i t) T := by
  have hh : ((i:ℝ)+1) * (payout j i:ℝ) ≤ ∑ t ∈ legs i, (fork j i t : ℝ) := by
    rw [mul_comm]
    exact_mod_cast recurrence hj hi hp
  unfold coins Willow.size
  rw [←sum_mul,←Finset.sum_div,←mul_assoc,←mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by gcongr) (by positivity)

lemma add_legs (hj : Clean j) (hi : i ≤ topIndex) (hp : ¬openCell j i) (hT : 0 < T) (hK : 0 ≤ C) :
    ((i:ℝ)+1) * (coins (payout j i) T - C) ≤
      ∑ t ∈ legs i, (coins (fork j i t) T - C) := by
  rw [mul_sub,sum_sub_distrib,sum_const,nsmul_eq_mul,legs,Nat.card_Ico]
  have hc : ((i-2:ℕ):ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast (by omega : i-2 ≤ i+1)
  exact sub_le_sub (recurrence_real hj hi hp T hT) (mul_le_mul_of_nonneg_right hc hK)
theorem Ready.paid (h : Ready C D T) (hj : Clean j) (hi : i ≤ topIndex) :
    Paid j T (debit C D) i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hp : openCell j i
    · exact Ready.base h hp
    intro v hv
    have hT := h.pos
    apply le_of_mul_le_mul_left _ (show 0 < 0.0005*T*((i:ℝ)+1) by positivity)
    rw [mul_assoc]
    have hm := add_legs hj hi hp hT
      (mul_nonneg (show 0 ≤ (i:ℝ)+1 by positivity) h.safe)
    refine (mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ 0.0005*T)).trans ?_
    rw [mul_sum]
    refine (sum_le_sum fun t ht => Ready.leg h ht hv (fun k hk => ih k hk (by omega))).trans ?_

    exact (budget j hT hv).trans_eq (by ring)

end
end Linnik2.Skew.Band.Sedge.Oak

end

/- OakSpread -/
section
namespace Linnik2.Skew.Band.Sedge.Oak
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}
open scoped Classical
variable {T v u C D ε δ : ℝ} {p m t d : ℕ}

variable {z s : ℕ}
lemma spread_bit (hk : k ≤ n) (h : slot (k+i) z % 2 = 1) :
    slot i (includeStep z n) % 2 = 1 := by
  induction n with
  | zero => simpa [show k=0 by omega,includeStep] using h
  | succ n ih =>
    rw [includeStep,slot_or,Nat.or_mod_two_eq_one]
    rcases lt_or_eq_of_le hk with h'|rfl
    · exact Or.inl (ih (by omega))
    · rw [slot_step]; exact Or.inr h

lemma augmented (h : openCell (cond (packed j) s d) k) (hc : s ≤ i) (he : i ≤ s+d)
    (ht : i+k ≤ topIndex) :
    place j k ∨ place j (i+k) := by
  by_contra! hf
  have ho := h.2.2
  rw [cond,slot_and,packed_slot h.2.1,miss,ite_eq_right hf.1] at ho
  have he' : (1 &&& slot k (includeStep (packed j >>> (30*s)) d)) % 2 = 1 := by
    rw [Nat.and_mod_two_eq_one]
    refine ⟨by decide,spread_bit (k:=i-s) (by omega) ?_⟩
    rw [slot_step,show s+(i-s+k) = i+k by omega,packed_slot ht,miss,ite_eq_right hf.2]
  rw [ho] at he'
  contradiction

lemma choose_shift (hj : j < 124) (hv : covered (cond (packed j) s d) v)
    (hu : cell i u) (hs : s ≤ i) (hd : i+1 ≤ s+d)
    (ht : v+u ≤ edge j) : Sedge.covered j v ∨ Sedge.covered j (v+u) := by
  obtain ⟨k,hk,htk⟩ := hv
  have h : i+k+1 ≤ topIndex := by
    have hh := (edge_size hj).2
    have hr : ((i:ℝ)+k+1) ≤ (topIndex:ℝ) := by
      norm_num [topIndex]; linarith only [hh,ht,hu.1,htk.1]
    exact_mod_cast hr
  rcases augmented hk hs (by omega : i ≤ s+d) (by omega) with ha|ha
  · exact Or.inl ⟨k,ha,htk⟩
  rcases augmented hk (by omega : s ≤ i+1) hd (by omega) with hb|hb
  · exact Or.inl ⟨k,hb,htk⟩
  right
  rcases le_total (v+u) (((i:ℝ)+k+1)*0.0005) with hc|hc
  · refine ⟨i+k,ha,?_⟩
    unfold cell;push_cast
    constructor <;> linarith only [hc,hu.1,htk.1]
  · refine ⟨i+1+k,hb,?_⟩
    unfold cell;push_cast
    constructor <;> linarith only [hc,hu.2,htk.2]
end
end Linnik2.Skew.Band.Sedge.Oak

end

/- OakInsert -/
section
namespace Linnik2.Skew.Band.Sedge.Oak
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}
open scoped Classical
variable {T v u C D ε δ : ℝ} {p m t d : ℕ}

variable {s : ℕ} {M : Finset ℕ}
lemma size_limits (hT : 0 < T) (hM : M ⊆ large T m) (hm : m ∈ scan v T) :
    0 ≤ ∑ r ∈ M, lev T r ∧ ∑ r ∈ M, lev T r ≤ v := by
  have h₀ : M ⊆ m.primeFactors := hM.trans (filter_subset ..)
  have hh := Nat.le_of_dvd (scan_pos hm) ((prod_dvd_prod_of_subset _ _ id h₀).trans m.prod_primeFactors_dvd)
  have hp (r) (hr : r ∈ M) := (Nat.mem_primeFactors.mp (h₀ hr)).1
  constructor
  · exact sum_nonneg fun r _ => div_nonneg (log_natCast_nonneg _) hT.le
  · unfold lev
    rw [←sum_div,div_le_iff₀ hT,←log_prod (fun r hr => Nat.cast_ne_zero.mpr (hp r hr).ne_zero),
      ←Nat.cast_prod]
    have h : 0 < ∏ r ∈ M, id r := prod_pos fun r hr => (hp r hr).pos
    exact (log_le_log (by exact_mod_cast h : (0:ℝ) < ↑(∏ r ∈ M, id r)) (by exact_mod_cast hh)).trans
      (scan_hi hm)

lemma insert (hj : j < 124) (hu : cell i (lev T p)) (hs : s ≤ i) (hd : i+1 ≤ s+d)
    (hp : p.Prime) (hT : 0 < T) (hl : 0.0005 < lev T p)
    (hm : m ∈ scan (edge j - lev T p) T) (hc : ¬ p ∣ m)
    (hw : hit (cond (packed j) s d) T (edge j - lev T p) m) :
    Sedge.hit j T (edge j) (p*m) := by
  obtain ⟨M,hM,hw⟩ := hw
  have hn := mul_ne_zero hp.ne_zero (scan_pos hm).ne'
  have hsub : M ⊆ large T (p*m) := by
    intro r hr
    obtain ⟨hr',e⟩ := mem_filter.mp (hM hr)
    obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp hr'
    exact on_prime h₁ e (h₂.trans (dvd_mul_left _ _)) hn
  have hp' : p ∉ M := fun h => hc (Nat.mem_primeFactors.mp (mem_filter.mp (hM h)).1).2.1
  have hsub' := insert_subset (on_prime hp hl (dvd_mul_right p m) hn) hsub
  have hx := size_limits hT hM hm
  rcases hw with hw | hw
  · rcases choose_shift hj hw hu hs hd (by linarith only [hx.2]) with he|he
    · exact ⟨M,hsub,.inl he⟩
    · refine ⟨_ ,hsub',.inl ?_⟩
      rwa [sum_insert hp',add_comm]
  · rcases choose_shift hj hw hu hs hd (by linarith only [hx.1]) with he|he
    · refine ⟨_,hsub',.inr ?_⟩
      rwa [sum_insert hp',←sub_sub]
    · refine ⟨_,hsub,.inr ?_⟩
      rwa [show edge j - lev T p - (∑ r ∈ M, lev T r) + lev T p =
        edge j - (∑ r ∈ M, lev T r) by ring] at he
end
end Linnik2.Skew.Band.Sedge.Oak

end

/- OakStrip -/
section
namespace Linnik2.Skew.Band.Sedge.Oak
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}

end
end Linnik2.Skew.Band.Sedge.Oak

end

/- OakSteps -/
section
namespace Linnik2.Skew.Band.Sedge.Oak
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}

variable {y z d t m : ℕ}
def first (q d : ℕ) := q / d * d
def branchWord (j i d t : ℕ) := cond (packed j) (first (i-t) d) d
def reward (j i d t : ℕ) :=
  if place j (i-t) then full else
    min (payout (branchWord j i d t) t) (payout (branchWord j i d t) (t-1))
def ticket (j i d t : ℕ) :=
  if t ∈ legs i then reward j i d t else 0
def before (j i d t : ℕ) := ∑ q ∈ range (t+1), ticket j i d q

lemma start (q : ℕ) (hd : 0 < d) : first q d ≤ q ∧ q+1 ≤ first q d + d := by
  have h := (Nat.div_lt_iff_lt_mul hd).mp (lt_add_one (q/d))
  rw [Nat.add_mul,one_mul] at h
  exact ⟨Nat.div_mul_le_self ..,h⟩

lemma floor_word (hd : 0 < d) (hb : y*d+t ≤ i) (hc : i < y*d+d+t) :
    branchWord j i d t = cond (packed j) (y*d) d := by
  have h : (i-t)/d = y := le_antisymm
      (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.succ_mul];omega)))
      ((Nat.le_div_iff_mul_le hd).mpr (by omega))
  rw [branchWord,first,h]

lemma step_before (hd : 0 < d) (hm : m ≤ d)
    (hb : y*d+t ≤ i) (hc : i+m ≤ y*d+d+t) :
    descend j i (cond (packed j) (y*d) d) m t + before j i d (t-m) =
      before j i d t := by
  induction m generalizing t with
  | zero => simp [descend]
  | succ m ih =>
    cases t with
    | zero => simp [descend]
    | succ t =>
      have h := ih (t:=t) (by omega) (by omega) (by omega)
      rw [descend,Nat.succ_sub_succ_eq_sub,add_assoc,h]
      unfold before
      rw [sum_range_succ _ (t+1),add_comm]
      congr 1
      rw [ticket]
      by_cases ht : t=0 ∨ i ≤ t+1
      · rw [ite_eq_left ht,ite_eq_right (show t+1 ∉ legs i by rw [legs,mem_Ico]; omega)]
      rw [ite_eq_right ht,ite_eq_left (show t+1 ∈ legs i by rw [legs,mem_Ico];omega)]
      rw [reward,floor_word hd hb (by omega),Nat.add_sub_cancel]

lemma piece_before (j i y : ℕ) (hd : 0 < d) :
    piece j i d y + before j i d (i-(y+1)*d) = before j i d (i-y*d) := by
  rw [piece,Nat.add_mul,one_mul,← Nat.sub_sub]
  by_cases hl : i < y*d
  · rw [Nat.sub_eq_zero_of_le hl.le,Nat.zero_sub]
    cases d with
    | zero => omega
    | succ n => rw [descend,zero_add]
  exact step_before hd le_rfl (by omega) (by omega)

end
end Linnik2.Skew.Band.Sedge.Oak

end

/- OakCount -/
section
namespace Linnik2.Skew.Band.Sedge.Oak
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}

variable {d : ℕ}
lemma collect (j i : ℕ) (hd : 0 < d) (n : ℕ) :
    ((List.range n).map (piece j i d)).sum + before j i d (i-n*d) =
      before j i d i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton,add_assoc,piece_before j i n hd,ih]

lemma count (j i : ℕ) (hd : 0 < d) :
    act j i d * (i+1) ≤ ∑ t ∈ legs i, reward j i d t := by
  have h := collect j i hd (i/d+1)
  rw [Nat.sub_eq_zero_of_le ((Nat.div_lt_iff_lt_mul hd).mp (lt_add_one _)).le,
    show before j i d 0 = 0 by simp [before,ticket,legs],add_zero] at h
  rw [act,h,before]
  refine (Nat.div_mul_le_self ..).trans_eq ?_
  have hs : legs i ⊆ range (i+1) := fun t ht => mem_range.mpr ((mem_Ico.mp ht).2.trans
    (lt_add_one _))
  rw [← sum_subset hs]
  · exact sum_congr rfl fun _ ht => ite_eq_left ht
  · exact fun _ _ hn => ite_eq_right hn

lemma reward_le (j i d t : ℕ) : reward j i d t ≤ full := by
  unfold reward
  split
  · exact le_rfl
  · exact min_le_of_left_le (payout_le ..)

end
end Linnik2.Skew.Band.Sedge.Oak

end

/- OakBoost -/
section
namespace Linnik2.Skew.Band.Sedge.Oak
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}
open scoped Classical
variable {T v u C D ε δ : ℝ} {p m t d : ℕ}

def nest (j i d t : ℕ) (T : ℝ) (p : ℕ) :=
  if Sedge.covered j (lev T p) then pots (edge j-lev T p) T
  else stock (branchWord j i d t) (edge j-lev T p) T

lemma next_eq (j i d t : ℕ) (T : ℝ) (p : ℕ) :
    nest j i d t T p = ∑ m ∈ scan (edge j-lev T p) T,
      if Sedge.covered j (lev T p) ∨ hit (branchWord j i d t) T (edge j-lev T p) m then mu m else 0 := by
  by_cases h : Sedge.covered j (lev T p) <;> simp [nest,h,stock,pots]

lemma boost (hj : j < 124) (hT : 0 < T) (ht : t ∈ legs i) (hp : p ∈ batch i t T)
    (hd : 0 < d) :
    atom p * (nest j i d t T p - share (edge j-lev T p) T p) ≤
      mark p * Sedge.part j (edge j) T p := by
  obtain ⟨hp,hs,he,hl⟩ := batch_info hT ht hp
  rw [←mark_mul hp,mul_assoc,Sedge.part_scale hp.pos hT,next_eq,share,←sum_sub_distrib,mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun m hm => ?_) (mark_nonneg _)
  by_cases hq : p ∣ m
  · rw [ite_eq_left hq]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (mu_nonneg _)
      (sub_nonpos.mpr (by split; exact le_rfl; exact mu_nonneg _)))
      (by split; exact mu_nonneg _; exact le_rfl)
  have hm' := (scan_pos hm).ne'
  rw [ite_eq_right hq,sub_zero,mu_mul (hp.coprime_iff_not_dvd.mpr hq)]
  split
  · next h =>
    have hh : Sedge.hit j T (edge j) (p*m) := h.elim
      (fun h => Sedge.hit.single h hp hl (dvd_mul_right ..) (mul_ne_zero hp.ne_zero hm') _)
      (fun h => insert hj (show cell (i-t) (lev T p) from ⟨hs.le,he⟩)
        (start _ hd).1 (start _ hd).2 hp hT hl hm hq h)
    rw [ite_eq_left hh]
  rw [mul_zero]
  split
  · exact mul_nonneg (mu_nonneg _) (mu_nonneg _)
  · exact le_rfl
end
end Linnik2.Skew.Band.Sedge.Oak

end

/- OakLink -/
section
namespace Linnik2.Skew.Band.Sedge.Oak
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}
open scoped Classical
variable {T v u C D ε δ : ℝ} {p m t d : ℕ}

lemma Ready.nest_value (h : Ready C D T) (ht : t ∈ legs i) (hp : p ∈ batch i t T)
    (hv : cell i (edge j)) (hi : i ≤ topIndex) (d : ℕ) :
    coins (reward j i d t) T - (i:ℝ)*debit C D ≤ nest j i d t T p := by
  have hr := band_residual h.pos ht hp hv
  have hh := batch_info h.pos ht hp
  obtain ⟨h₂,h₁⟩ := mem_Ico.mp ht
  unfold nest
  split
  · have h₃ := coins_mono h.pos (reward_le j i d t)
    rw [coins_full] at h₃
    have ha : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
    linarith only [h₃,h.all ((by norm_num : (0.0005:ℝ) ≤ 0.0005).trans hr.1),
      mul_le_mul_of_nonneg_right ha h.safe]
  next hn =>
    have hc : ¬ place j (i-t) := fun he =>
      hn ⟨i-t,he,hh.2.1.le,hh.2.2.1⟩
    rw [reward,ite_eq_right hc]
    have move (k : ℕ) (hk : k < i) (hc : cell k (edge j-lev T p))
        (hl : min (payout (branchWord j i d t) t) (payout (branchWord j i d t) (t-1)) ≤ payout (branchWord j i d t) k) :=
      (sub_le_sub (coins_mono h.pos hl) (mul_le_mul_of_nonneg_right
        (show (k:ℝ)+1 ≤ i by exact_mod_cast hk) h.safe)).trans (Ready.paid h (clean j (first (i-t) d) d) (by omega : k ≤ topIndex) _ hc)
    rcases hr.2 with ha|ha
    · exact move t h₁ ha (min_le_left ..)
    exact move (t-1) (by omega) ha (min_le_right ..)

theorem Ready.gross (h : Ready C D T) (ht : t ∈ legs i) (hv : cell i (edge j))
    (hi : i ≤ topIndex) (hj : j < 124) (hd : 0 < d) :
    0.0005*T*(coins (reward j i d t) T - ((i:ℝ)+1)*debit C D) ≤ Sedge.revenue j i t (edge j) T := by
  have h₁ := coins_mono h.pos (reward_le j i d t)
  rw [coins_full] at h₁
  apply h.bill h₁
  let L := coins (reward j i d t) T - (i:ℝ)*debit C D - 2
  by_cases hl : 0 ≤ L
  · refine (mul_le_mul_of_nonneg_right (h.flow i t) hl).trans ?_
    rw [Band.flow,sum_mul]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hp',_,_,hl'⟩ := batch_info h.pos ht hp
    exact (mul_le_mul_of_nonneg_left
      (sub_le_sub (Ready.nest_value h ht hp hv hi d) (h.share_le hp' hl' _)) (atom_nonneg _)).trans
        (boost hj h.pos ht hp hd)
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.wide)
    (le_of_not_ge hl)) (sum_nonneg fun _ _ => mul_nonneg (mark_nonneg _) (Sedge.part_nn ..))

end
end Linnik2.Skew.Band.Sedge.Oak

end

/- OakHigh -/
section
namespace Linnik2.Skew.Band.Sedge.Oak
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}
open scoped Classical
variable {T v u C D ε δ : ℝ} {p m t d : ℕ}

lemma act_real (hd : 0 < d) (T : ℝ) (hT : 0 < T) :
    ((i:ℝ)+1) * coins (act j i d) T ≤ ∑ t ∈ legs i, coins (reward j i d t) T := by
  have hh : ((i:ℝ)+1) * (act j i d:ℝ) ≤ ∑ t ∈ legs i, (reward j i d t : ℝ) := by
    rw [mul_comm]
    exact_mod_cast count j i hd
  unfold coins Willow.size
  rw [←sum_mul,←Finset.sum_div,←mul_assoc,←mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by gcongr) (by positivity)

lemma act_legs (hd : 0 < d) (hT : 0 < T) (hK : 0 ≤ C) :
    ((i:ℝ)+1) * (coins (act j i d) T - C) ≤
      ∑ t ∈ legs i, (coins (reward j i d t) T - C) := by
  rw [mul_sub,sum_sub_distrib,sum_const,nsmul_eq_mul,legs,Nat.card_Ico]
  have hc : ((i-2:ℕ):ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast (by omega : i-2 ≤ i+1)
  exact sub_le_sub (act_real hd T hT) (mul_le_mul_of_nonneg_right hc hK)

lemma Ready.strength (h : Ready C D T) (hj : j < 124)
    (hi : i ≤ topIndex) (hd : 0 < d) (hv : cell i (edge j)) :
    coins (act j i d) T - ((i:ℝ)+1)*debit C D ≤ Sedge.stock j (edge j) T := by
  have hT := h.pos
  apply le_of_mul_le_mul_left _ (show 0 < 0.0005*T*((i:ℝ)+1) by positivity)
  rw [mul_assoc]
  have hm := act_legs (j:=j) (i:=i) hd hT
    (mul_nonneg (show 0 ≤ (i:ℝ)+1 by positivity) h.safe)
  refine (mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ 0.0005*T)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun t ht => Ready.gross h ht hv hi hj hd).trans ?_
  exact (Sedge.budget j hT hv).trans_eq (by ring)
theorem Ready.bonus (h : Ready C D T) (hj : j < 124) (hd : 0 < d) :
    coins (present j d) T - 1001*debit C D ≤ Sedge.stock j (edge j) T := by
  have hi := edge_ok hj
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right
    (show ((Willow.b j / step:ℕ):ℝ)+1 ≤ 1001 by
      exact_mod_cast (show Willow.b j / step + 1 ≤ 1001 by unfold topIndex at hi; omega))
    h.safe) _).trans (Ready.strength h hj hi hd (edge_cell j))

def enhanced (j : ℕ) := if j < 80 then gainAt j else present j 6

theorem Ready.more (h : Ready C D T) (hj : j < 124) :
    coins (enhanced j) T - 1001*debit C D ≤ Sedge.stock j (edge j) T := by
  rw [enhanced]
  split
  · exact h.win hj
  · exact Ready.bonus h hj (by decide)
end
end Linnik2.Skew.Band.Sedge.Oak

end
