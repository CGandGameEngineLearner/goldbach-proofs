import Mathlib

section
noncomputable section
namespace Bgp212Simplex
open MeasureTheory Set

/-- Integer beta integral at arbitrary scale, including either exponent zero. -/
theorem beta (a b : ℕ) (R : ℝ) :
    (∫ x in (0:ℝ)..R, x ^ a * (R - x) ^ b) =
      (a.factorial : ℝ) * b.factorial * R ^ (a+b+1) / (a+b+1).factorial := by
  induction a generalizing b with
  | zero =>
    simp only [pow_zero, one_mul, Nat.zero_add, Nat.factorial_zero, Nat.cast_one]
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^b) R, sub_self, sub_zero,
        integral_pow, zero_pow (Nat.succ_ne_zero b), sub_zero, Nat.factorial_succ]
    push_cast
    have hb : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  | succ a ih =>
    have hu (x : ℝ) : HasDerivAt (fun y : ℝ => y^(a+1)) ((a+1:ℝ) * x^a) x := by
      simpa using hasDerivAt_pow (a+1) x
    have hv (x : ℝ) :
        HasDerivAt (fun y : ℝ => (R-y)^(b+1)) ((-(b+1:ℝ)) * (R-x)^b) x := by
      simpa only [Pi.pow_def, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_neg, mul_one, neg_mul] using ((hasDerivAt_id' x).const_sub R).pow (b+1)
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=0) (b:=R)
      (u' := fun x => (a+1:ℝ) * x^a) (v' := fun x => (-(b+1:ℝ)) * (R-x)^b)
      (fun x _ => hu x) (fun x _ => hv x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    simp only [sub_self, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_mul, sub_zero,
      zero_sub, mul_left_comm _ (-(b+1:ℝ)), mul_assoc (a+1:ℝ)] at h
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ih] at h
    rw [show a.succ+b+1 = a+(b+1)+1 by omega, Nat.factorial_succ a]
    rw [Nat.factorial_succ b] at h
    push_cast at h ⊢
    apply mul_left_cancel₀ (show (-(b+1:ℝ)) ≠ 0 from neg_ne_zero.mpr (by positivity))
    rw [h]
    ring

abbrev V (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

def simplex (n : ℕ) (R : ℝ) : Set (V n) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ R}

theorem compact_simplex (n : ℕ) (R : ℝ) : IsCompact (simplex n R) := by
  refine (isCompact_Icc (a := (0 : V n)) (b := fun _ => R)).of_isClosed_subset ?_ ?_
  · have h : IsClosed {x : V n | ∀ i, 0 ≤ x i} := by
      rw [ofPred_forall]
      exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
    exact h.inter (isClosed_le (show Continuous (fun x : V n => ∑ i, x i) by fun_prop)
      continuous_const)
  · exact fun x hx => ⟨hx.1, fun i =>
      (Finset.single_le_sum (f := x) (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2⟩

theorem mem_cons (R u : ℝ) (x : V n) :
    Fin.cons u x ∈ simplex (n+1) R ↔ u ∈ Icc 0 R ∧ x ∈ simplex n (R-u) := by
  simp only [simplex, mem_ofPred_eq, Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, mem_Icc]
  constructor
  · rintro ⟨⟨h,hx⟩,hs⟩
    have hn : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
    exact ⟨⟨h, by linarith⟩, hx, by linarith⟩
  · rintro ⟨⟨h,_⟩,hx,hs⟩
    exact ⟨⟨h,hx⟩, by linarith⟩

theorem split_first (R : ℝ) (f : V (n+1) → ℝ) (hf : Continuous f) :
    (∫ z in simplex (n+1) R, f z) =
      ∫ u in Icc (0:ℝ) R, ∫ x in simplex n (R-u), f (Fin.cons u x) := by
  have hs := (compact_simplex (n+1) R).measurableSet
  let g := (simplex (n+1) R).indicator f
  have hg : Integrable g volume :=
    (hf.continuousOn.integrableOn_compact (compact_simplex _ _)).integrable_indicator hs
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have hgi := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hg
  rw [← integral_indicator hs, ← mp.integral_comp' g]
  change (∫ z : ℝ × V n, g ((MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (n+1) => ℝ) 0).symm z) ∂(volume.prod volume)) = _
  rw [integral_prod (fun z : ℝ × V n => g ((MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (n+1) => ℝ) 0).symm z)) hgi, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with u
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
    Fin.insertNth_zero, Fin.zero_succAbove, cast_eq]
  by_cases hu : u ∈ Icc 0 R
  · rw [indicator_of_mem hu, ← integral_indicator (compact_simplex _ _).measurableSet]
    apply integral_congr_ae
    filter_upwards with x
    change (simplex (n+1) R).indicator f (Fin.cons u x) = _
    by_cases hx : x ∈ simplex n (R-u)
    · rw [indicator_of_mem ((mem_cons R u x).2 ⟨hu,hx⟩), indicator_of_mem hx]
    · rw [indicator_of_notMem (fun h => hx ((mem_cons R u x).1 h).2), indicator_of_notMem hx]
  · rw [indicator_of_notMem hu]
    simp [g, mem_cons, hu]

def mon (p : Fin n → ℕ) (x : V n) : ℝ := ∏ i, x i ^ p i

lemma mon_cont (p : Fin n → ℕ) : Continuous (mon p) := by
  unfold mon
  fun_prop

lemma mon_cons (p : Fin (n+1) → ℕ) (u : ℝ) (x : V n) :
    mon p (Fin.cons u x) = u ^ p 0 * mon (fun i => p i.succ) x := by
  rw [mon, Fin.prod_univ_succ]
  simp [mon]

/-- The slack exponent e is the exponent of the remaining simplex length. -/
theorem simplex_moment (p : Fin n → ℕ) (e : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    (∫ x in simplex n R, mon p x * (R - ∑ i, x i) ^ e) =
      (∏ i, ((p i).factorial : ℝ)) * e.factorial * R ^ (n + (∑ i, p i) + e) /
        (n + (∑ i, p i) + e).factorial := by
  induction n generalizing R with
  | zero =>
    have hu : simplex 0 R = univ := by ext x; simp [simplex, hR]
    have hv : (volume : Measure (V 0)) univ = 1 :=
      Measure.pi_empty_univ (fun _ : Fin 0 => (volume : Measure ℝ))
    have he : (e.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp [hu, mon, measureReal_def, hv]
    field_simp
  | succ n ih =>
    let q : Fin n → ℕ := fun i => p i.succ
    let b := n + (∑ i, q i) + e
    let c : ℝ := (∏ i, ((q i).factorial : ℝ)) * e.factorial / b.factorial
    have hf : Continuous (fun x : V (n+1) => mon p x * (R - ∑ i, x i)^e) :=
      (mon_cont p).mul (by fun_prop)
    rw [split_first R _ hf]
    calc
      _ = ∫ u in Icc (0:ℝ) R, (u ^ p 0 * (R-u)^b) * c := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro u hu
        simp only [mon_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
          ← sub_sub, mul_assoc]
        rw [integral_const_mul, ih q (R-u) (sub_nonneg.mpr hu.2)]
        dsimp [c,b,q]
        ring
      _ = _ := by
        rw [integral_mul_const, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR,
          beta, Fin.prod_univ_succ, Fin.sum_univ_succ p]
        rw [show n.succ + (p 0 + ∑ i : Fin n, p i.succ) + e = p 0 + b + 1 by
          unfold b q; omega]
        have hb : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        dsimp [c,q]
        field_simp

theorem integral_monomial (p : Fin n → ℕ) (R : ℝ) (hR : 0 ≤ R) :
    (∫ x in {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ R}, ∏ i, x i ^ p i) =
      (∏ i, ((p i).factorial : ℝ)) * R ^ (n + ∑ i, p i) / (n + ∑ i, p i).factorial := by
  simpa only [simplex, mon, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one,
    Nat.add_zero] using simplex_moment p 0 R hR

theorem integral_polynomial {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (p : ι → Fin n → ℕ) (e : ι → ℕ) (R : ℝ) (hR : 0 ≤ R) :
    (∫ x in simplex n R, ∑ j ∈ s, c j * (mon (p j) x * (R - ∑ i, x i) ^ e j)) =
      ∑ j ∈ s, c j * ((∏ i, (((p j i).factorial : ℝ))) * (e j).factorial *
        R ^ (n + (∑ i, p j i) + e j) / (n + (∑ i, p j i) + e j).factorial) := by
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul, simplex_moment _ _ _ hR]
  · intro j _
    have h : Continuous (fun x : V n => c j * (mon (p j) x * (R - ∑ i, x i)^e j)) :=
      continuous_const.mul ((mon_cont (p j)).mul
        ((continuous_const.sub (show Continuous (fun x : V n => ∑ i, x i) by fun_prop)).pow _))
    exact h.continuousOn.integrableOn_compact (compact_simplex _ _)

end Bgp212Simplex
end
end

section
/-! Analytic coefficients for the divided-power densities in a BGP212 stratum.
All integrals in this file are oriented. The formulas need no sign assumptions. -/
noncomputable section
namespace Bgp212.Moments
open MeasureTheory Set

def dp (p : ℕ) (x : ℝ) : ℝ := x^p / (p.factorial : ℝ)
@[simp] lemma dp_zero (x : ℝ) : dp 0 x = 1 := by simp [dp]
@[simp] lemma dp_succ_zero (n : ℕ) : dp (n+1) 0 = 0 := by simp [dp]
lemma dp_cont (p : ℕ) : Continuous (dp p) := by unfold dp; fun_prop

lemma dp_deriv (p : ℕ) (x : ℝ) : HasDerivAt (dp (p+1)) (dp p x) x := by
  have h := ((hasDerivAt_id' x).pow (p+1)).div_const (((p+1).factorial:ℕ) : ℝ)
  have hp : (p:ℝ) + 1 ≠ 0 := by positivity
  unfold dp
  simpa only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.add_sub_cancel, mul_one, mul_div_mul_left _ _ hp, Pi.pow_apply] using h

lemma dp_int (p : ℕ) (x : ℝ) : (∫ t in (0:ℝ)..x, dp p t) = dp (p+1) x := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dp_deriv p t)
    ((dp_cont p).intervalIntegrable _ _), dp_succ_zero, sub_zero]

lemma pair_dp (L a : ℝ) (p q : ℕ) :
    (∫ x in a..L, dp p x * dp q (L-x)) =
      ∑ i ∈ Finset.range (p+1), dp i a * dp (p+q+1-i) (L-a) := by
  induction p generalizing q with
  | zero =>
    simp only [dp_zero, one_mul, Finset.sum_range_one, Nat.zero_add, Nat.sub_zero]
    rw [intervalIntegral.integral_comp_sub_left (dp q) L, sub_self, dp_int]
  | succ p ih =>
    have hd (x : ℝ) : HasDerivAt (fun t => dp (q+1) (L-t)) (-dp q (L-x)) x := by
      simpa [Function.comp_def] using (dp_deriv q (L-x)).comp x ((hasDerivAt_id' x).const_sub L)
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=a) (b:=L)
      (u:=dp (p+1)) (u':=dp p) (v:=fun t => dp (q+1) (L-t)) (v':=fun t => -dp q (L-t))
      (fun x _ => dp_deriv p x) (fun x _ => hd x)
      ((dp_cont p).intervalIntegrable _ _) (Continuous.intervalIntegrable (by simp only [dp] <;> fun_prop) _ _)
    simp only [mul_neg, intervalIntegral.integral_neg, sub_self, dp_succ_zero, mul_zero,
      zero_sub, ih (q+1)] at h
    rw [Finset.sum_range_succ, show p+1+q+1 = p+(q+1)+1 by omega,
      show p+(q+1)+1-(p+1) = q+1 by omega]
    linarith

lemma beta_dp (b : ℝ) (p q : ℕ) :
    (∫ x in (0:ℝ)..b, dp p x * dp q (b-x)) = dp (p+q+1) b := by
  rw [pair_dp, Finset.sum_range_succ']
  simp

theorem rect_small (b : ℝ) (q j : ℕ) :
    (∫ B in (0:ℝ)..b, dp q B * (b-B)^j) = (j.factorial : ℝ) * dp (q+j+1) b := by
  rw [← beta_dp, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  have h : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_pos.ne'
  simp only [dp]
  field_simp

def rectCoeff (a g : ℝ) (p m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m+1), (m.choose j : ℝ) * g^(m-j) *
    (j.factorial : ℝ) * dp (p+j+1) a

theorem rect_large (a g : ℝ) (p m : ℕ) :
    (∫ A in (0:ℝ)..a, dp p A * (a+g-A)^m) = rectCoeff a g p m := by
  let f (j : ℕ) (x : ℝ) := (m.choose j : ℝ) * g^(m-j) * (dp p x * (a-x)^j)
  have h (x : ℝ) : dp p x * (a+g-x)^m = ∑ j ∈ Finset.range (m+1), f j x := by
    rw [show a+g-x = (a-x)+g by ring, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by dsimp [f]; ring)
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum (f:=f)
    (fun j _ => Continuous.intervalIntegrable (by unfold f dp; fun_prop) _ _)]
  apply Finset.sum_congr rfl
  intro j _
  unfold f
  rw [intervalIntegral.integral_const_mul, rect_small]
  ring

/-- Unscaled exact.py base case, with total density degree p+q+2. -/
def triBase (R cut a : ℝ) (p q : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (p+1), dp i a * dp (p+q+2-i) (R-cut-a)

def triCoeff (R cut a : ℝ) (p q : ℕ) : ℕ → ℝ
  | 0 => triBase R cut a p q
  | e+1 => cut^(e+1) * triBase R cut a p q + ((e:ℝ)+1) * triCoeff R cut a p (q+1) e

def line (R cut : ℝ) (q e : ℕ) : ℝ :=
  ∫ B in (0:ℝ)..R-cut, dp q B * (R-B)^e

lemma line_zero (R cut : ℝ) (q : ℕ) : line R cut q 0 = dp (q+1) (R-cut) := by
  simp only [line, pow_zero, mul_one, dp_int]

lemma line_succ (R cut : ℝ) (q e : ℕ) :
    line R cut q (e+1) = cut^(e+1) * dp (q+1) (R-cut) + ((e:ℝ)+1) * line R cut (q+1) e := by
  have hd (x : ℝ) : HasDerivAt (fun t => (R-t)^(e+1)) (-((e:ℝ)+1)*(R-x)^e) x := by
    have h := ((hasDerivAt_id' x).const_sub R).pow (e+1)
    change HasDerivAt ((fun t : ℝ => R-t)^(e+1)) _ x
    convert h using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    ring
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=0) (b:=R-cut)
    (u:=fun t => (R-t)^(e+1)) (u':=fun t => -((e:ℝ)+1)*(R-t)^e)
    (v:=dp (q+1)) (v':=dp q)
    (fun x _ => hd x) (fun x _ => dp_deriv q x)
    (Continuous.intervalIntegrable (by fun_prop) _ _) ((dp_cont q).intervalIntegrable _ _)
  simp only [sub_sub_cancel, dp_succ_zero, mul_zero, sub_zero, mul_assoc,
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, neg_mul, sub_neg_eq_add] at h
  unfold line
  simpa only [mul_comm (dp q _), mul_comm (dp (q+1) _)] using h

lemma line_cont (cut : ℝ) (q e : ℕ) : Continuous (fun R => line R cut q e) := by
  induction e generalizing q with
  | zero => simp only [line_zero]; unfold dp; fun_prop
  | succ e ih =>
    simp only [line_succ]
    exact (continuous_const.mul ((dp_cont _).comp (continuous_id.sub continuous_const))).add
      (continuous_const.mul (ih _))

lemma base_eval (R cut a : ℝ) (p q : ℕ) :
    (∫ A in a..R-cut, dp p A * dp (q+1) (R-A-cut)) = triBase R cut a p q := by
  simp_rw [show ∀ A : ℝ, R-A-cut = R-cut-A by intro A; ring]
  rw [pair_dp]
  rfl

lemma triangle_line (R cut a : ℝ) (p q e : ℕ) :
    (∫ A in a..R-cut, dp p A * line (R-A) cut q e) = triCoeff R cut a p q e := by
  induction e generalizing q with
  | zero => simp only [line_zero, base_eval, triCoeff]
  | succ e ih =>
    have hf (A : ℝ) : dp p A * line (R-A) cut q (e+1) =
        cut^(e+1) * (dp p A * dp (q+1) (R-A-cut)) +
        ((e:ℝ)+1) * (dp p A * line (R-A) cut (q+1) e) := by
      rw [line_succ]
      ring
    have hc : Continuous (fun A => line (R-A) cut (q+1) e) :=
      (line_cont cut (q+1) e).comp (continuous_const.sub continuous_id)
    simp_rw [hf]
    rw [intervalIntegral.integral_add
      (f:=fun A => cut^(e+1) * (dp p A * dp (q+1) (R-A-cut)))
      (g:=fun A => ((e:ℝ)+1) * (dp p A * line (R-A) cut (q+1) e))
      (Continuous.intervalIntegrable (by simp only [dp] <;> fun_prop) _ _)
      (Continuous.intervalIntegrable (continuous_const.mul ((dp_cont p).mul hc)) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      base_eval, ih, triCoeff]

theorem triangle (R cut a : ℝ) (p q e : ℕ) :
    (∫ A in a..R-cut, dp p A * ∫ B in (0:ℝ)..R-cut-A, dp q B * (R-A-B)^e) =
      triCoeff R cut a p q e := by
  rw [← triangle_line]
  unfold line
  simp_rw [show ∀ A : ℝ, R-A-cut = R-cut-A by intro A; ring]




end Bgp212.Moments
end
end

section
noncomputable section
namespace Bgp212Simplex
open MeasureTheory Set
open scoped ENNReal

variable {n : ℕ}

/-- Distribution of the sum of the coordinates under a monomial weight.
The dimension is positive. The dimension zero case is a point mass. -/
def density (p : Fin n → ℕ) (s : ℝ) : ℝ :=
  let d := n + (∑ i, p i) - 1
  (∏ i, ((p i).factorial : ℝ)) / d.factorial * s ^ d

lemma density_cont (p : Fin n → ℕ) : Continuous (density p) := by
  unfold density
  fun_prop

lemma density_nonneg (p : Fin n → ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ density p s := by
  unfold density
  dsimp only
  exact mul_nonneg (div_nonneg (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) (pow_nonneg hs _)

lemma mon_nonneg (p : Fin n → ℕ) {R : ℝ} {x : V n} (hx : x ∈ simplex n R) :
    0 ≤ mon p x := Finset.prod_nonneg fun i _ => pow_nonneg (hx.1 i) _

lemma integral_density (p : Fin n → ℕ) (hn : 0 < n) (R : ℝ) :
    (∫ s in Icc (0:ℝ) R, density p s) = ∫ x in simplex n R, mon p x := by
  by_cases hR : 0 ≤ R
  · let d := n + (∑ i, p i) - 1
    have he : n + (∑ i, p i) = d + 1 := by unfold d; omega
    change (∫ s in Icc (0:ℝ) R, (∏ i, ((p i).factorial : ℝ)) / d.factorial * s^d) =
      ∫ x in {x : V n | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ R}, ∏ i, x i ^ p i
    rw [integral_monomial p R hR, he, integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hR, integral_pow, zero_pow (Nat.succ_ne_zero _),
      sub_zero, Nat.factorial_succ]
    push_cast
    rw [div_mul_div_comm, mul_comm (d.factorial : ℝ)]
  · have hs : simplex n R = ∅ := eq_empty_of_forall_notMem
      (fun x hx => hR ((Finset.sum_nonneg fun i _ => hx.1 i).trans hx.2))
    rw [hs, Icc_eq_empty_of_lt (lt_of_not_ge hR)]
    simp

def weight {α : Type*} [MeasureSpace α] (S : Set α) (f : α → ℝ) : Measure α :=
  (volume.restrict S).withDensity fun x => ENNReal.ofReal (f x)

lemma weight_apply {α : Type*} [MeasureSpace α] [TopologicalSpace α] [T2Space α]
    [OpensMeasurableSpace α] [IsFiniteMeasureOnCompacts (volume : Measure α)]
    {f : α → ℝ} (hf : Continuous f) {S A K : Set α} (hA : MeasurableSet A)
    (hK : A ∩ S = K) (hc : IsCompact K) (hp : ∀ x ∈ K, 0 ≤ f x) :
    weight S f A = ENNReal.ofReal (∫ x in K, f x) := by
  rw [weight, withDensity_apply _ hA, Measure.restrict_restrict hA, hK]
  symm
  exact ofReal_integral_eq_lintegral_ofReal (hf.continuousOn.integrableOn_compact hc)
    ((ae_restrict_mem hc.measurableSet).mono fun x hx => hp x hx)

lemma finite_weight {α : Type*} [MeasureSpace α] [TopologicalSpace α] [T2Space α]
    [OpensMeasurableSpace α] [IsFiniteMeasureOnCompacts (volume : Measure α)]
    {f : α → ℝ} (hf : Continuous f) {S : Set α} (hc : IsCompact S)
    (hp : ∀ x ∈ S, 0 ≤ f x) : IsFiniteMeasure (weight S f) := by
  constructor
  rw [weight_apply hf MeasurableSet.univ (univ_inter S) hc hp]
  exact ENNReal.ofReal_lt_top

theorem map_total (p : Fin n → ℕ) (hn : 0 < n) (R : ℝ) :
    Measure.map (fun x : V n => ∑ i, x i) (weight (simplex n R) (mon p)) =
      weight (Icc 0 R) (density p) := by
  have hm : Measurable (fun x : V n => ∑ i, x i) := by fun_prop
  let := finite_weight (mon_cont p) (compact_simplex n R) (fun _ hx => mon_nonneg p hx)
  apply Measure.ext_of_Iic
  intro a
  have hi : (fun x : V n => ∑ i, x i) ⁻¹' Iic a ∩ simplex n R = simplex n (min a R) := by
    ext x
    simp only [simplex, mem_inter_iff, mem_preimage, mem_Iic, mem_ofPred_eq, le_min_iff]
    tauto
  have hj : Iic a ∩ Icc (0 : ℝ) R = Icc 0 (min a R) := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
    tauto
  rw [Measure.map_apply hm measurableSet_Iic,
    weight_apply (mon_cont p) (hm measurableSet_Iic) hi (compact_simplex _ _)
      (fun _ hx => mon_nonneg p hx),
    weight_apply (density_cont p) measurableSet_Iic hj isCompact_Icc
      (fun _ hx => density_nonneg p hx.1), integral_density p hn]

lemma integral_weight {α : Type*} [MeasureSpace α] {S : Set α} (hs : MeasurableSet S)
    {f : α → ℝ} (hf : Measurable f) (hp : ∀ x ∈ S, 0 ≤ f x) (g : α → ℝ) :
    (∫ x, g x ∂(weight S f)) = ∫ x in S, f x * g x := by
  unfold weight
  rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  rw [ENNReal.toReal_ofReal (hp x hx), smul_eq_mul]

/-- One-dimensional reduction, allowing any measurable cap or cutoff on the sum. -/
theorem radial (p : Fin n → ℕ) (hn : 0 < n) (R : ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x in simplex n R, mon p x * f (∑ i, x i)) =
      ∫ s in Icc (0:ℝ) R, density p s * f s := by
  have hm : Measurable (fun x : V n => ∑ i, x i) := by fun_prop
  rw [← integral_weight (compact_simplex n R).measurableSet (mon_cont p).measurable
      (fun _ hx => mon_nonneg p hx) (fun x => f (∑ i, x i)),
    ← integral_weight measurableSet_Icc (density_cont p).measurable
      (fun _ hx => density_nonneg p hx.1) f,
    ← map_total p hn R, integral_map hm.aemeasurable hf.aestronglyMeasurable]

theorem radial_zero (p : Fin 0 → ℕ) (R : ℝ) (hR : 0 ≤ R) (f : ℝ → ℝ) :
    (∫ x in simplex 0 R, mon p x * f (∑ i, x i)) = f 0 := by
  have hu : simplex 0 R = univ := by ext x; simp [simplex, hR]
  have hv : (volume : Measure (V 0)) univ = 1 :=
    Measure.pi_empty_univ (fun _ : Fin 0 => (volume : Measure ℝ))
  simp [hu, mon, measureReal_def, hv]

/-- The open top face can be replaced by the closed face in positive dimension. -/
theorem simplex_lt_ae (hn : 0 < n) (R : ℝ) :
    {x : V n | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) < R} =ᵐ[volume] simplex n R := by
  have hm : Measurable (fun x : V n => ∑ i, x i) := by fun_prop
  have h : ∀ᵐ x ∂volume.restrict (simplex n R), (∑ i, x i) ≠ R := by
    have hp := congrArg (fun μ : Measure ℝ => μ {R}) (map_total (fun _ : Fin n => 0) hn R)
    rw [Measure.map_apply hm (measurableSet_singleton _)] at hp
    have hv : weight (simplex n R) (mon (fun _ : Fin n => 0)) =
        volume.restrict (simplex n R) := by
      simp [weight, mon, withDensity_const]
    rw [hv, show weight (Icc 0 R) (density (fun _ : Fin n => 0)) {R} = 0 by
      unfold weight; exact measure_singleton _] at hp
    rw [ae_iff]
    simpa only [ne_eq, not_not, preimage, mem_singleton_iff] using hp
  rw [ae_restrict_iff' (compact_simplex n R).measurableSet] at h
  filter_upwards [h] with x hx
  exact ⟨fun h => ⟨h.1, h.2.le⟩, fun h => ⟨h.1, lt_of_le_of_ne h.2 (hx h)⟩⟩

theorem simplex_moment_lt (p : Fin n → ℕ) (hn : 0 < n) (e : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    (∫ x in {x : V n | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) < R},
      mon p x * (R - ∑ i, x i) ^ e) =
      (∏ i, ((p i).factorial : ℝ)) * e.factorial * R ^ (n + (∑ i, p i) + e) /
        (n + (∑ i, p i) + e).factorial := by
  rw [setIntegral_congr_set (simplex_lt_ae hn R), simplex_moment p e R hR]

end Bgp212Simplex
end
end

section
/-! Set integrals, empty triangles, two-sided caps, and zero large coordinates. -/
noncomputable section
namespace Bgp212.Moments
open Set MeasureTheory

def wedge (R cut a : ℝ) : Set (ℝ × ℝ) :=
  {z | a < z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ R - cut}

def kernel (R : ℝ) (p q e : ℕ) (z : ℝ × ℝ) : ℝ :=
  dp p z.1 * (dp q z.2 * (R - z.1 - z.2)^e)

def wedgeCoeff (R cut a : ℝ) (p q e : ℕ) : ℝ :=
  if a < R-cut then triCoeff R cut a p q e else 0

lemma wedge_meas (R cut a : ℝ) : MeasurableSet (wedge R cut a) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))

lemma wedge_int (R cut a : ℝ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (wedge R cut a) := by
  apply (hf.continuousOn.integrableOn_compact
    ((isCompact_Icc (a:=a) (b:=R-cut)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=R-cut-a)))).mono_set
  rintro ⟨x,y⟩ ⟨hx,hy,h⟩
  change a < x at hx
  change 0 ≤ y at hy
  change x+y ≤ R-cut at h
  exact ⟨⟨hx.le, by change x ≤ _; linarith⟩,hy,by change y ≤ _; linarith⟩

lemma wedge_fubini (R cut a : ℝ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    (∫ z in wedge R cut a, f z) =
      ∫ x in Ioc a (R-cut), ∫ y in Icc 0 (R-cut-x), f (x,y) := by
  classical
  have hg : Integrable ((wedge R cut a).indicator f)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (integrable_indicator_iff (wedge_meas R cut a)).mpr (wedge_int R cut a hf)
  rw [← integral_indicator (wedge_meas R cut a),
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod _ (μ:=volume) (ν:=volume) hg,
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ioc a (R-cut)
  · rw [indicator_of_mem hx, ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with y
    have hh : x + y ≤ R-cut ↔ y ≤ R-cut-x := by constructor <;> intro h <;> linarith
    simp only [indicator_apply, wedge, mem_ofPred_eq, hx.1, true_and, mem_Icc, hh]
  · rw [indicator_of_notMem hx]
    have h (y : ℝ) : (x,y) ∉ wedge R cut a := by
      rintro ⟨ha,hb,hs⟩
      exact hx ⟨ha,le_trans (le_add_of_nonneg_right hb) hs⟩
    simp [h]

theorem triangle_set (R cut a : ℝ) (p q e : ℕ) :
    (∫ z in wedge R cut a, kernel R p q e z) = wedgeCoeff R cut a p q e := by
  rw [wedge_fubini R cut a (by unfold kernel dp; fun_prop), wedgeCoeff]
  split
  next h =>
    rw [← triangle, intervalIntegral.integral_of_le h.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    dsimp only [kernel]
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hx.2),
      integral_Icc_eq_integral_Ioc]
    exact integral_const_mul _ _
  next h => simp [Ioc_eq_empty_of_le (le_of_not_gt h)]

theorem triangle_diff (R cut a b : ℝ) (hab : a ≤ b) (p q e : ℕ) :
    (∫ z in {z : ℝ × ℝ | a < z.1 ∧ z.1 ≤ b ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ R-cut},
      kernel R p q e z) =
        wedgeCoeff R cut a p q e - wedgeCoeff R cut b p q e := by
  have hd : {z : ℝ × ℝ | a < z.1 ∧ z.1 ≤ b ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ R-cut} =
      wedge R cut a \ wedge R cut b := by
    ext z
    simp only [wedge, mem_ofPred_eq, mem_sdiff]
    grind
  have hsub : wedge R cut b ⊆ wedge R cut a :=
    fun _ hz => ⟨hab.trans_lt hz.1,hz.2⟩
  rw [hd, setIntegral_sdiff (wedge_meas R cut b) (wedge_int _ _ _ (by unfold kernel dp; fun_prop))
    hsub, triangle_set, triangle_set]

lemma rect_large_set (a g : ℝ) (p m : ℕ) :
    (∫ A in Icc 0 a, dp p A * (a+g-A)^m) = if a < 0 then 0 else rectCoeff a g p m := by
  split
  next h => simp [Icc_eq_empty_of_lt h]
  next h => rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (le_of_not_gt h),
    rect_large]

lemma rect_small_set (b : ℝ) (q j : ℕ) :
    (∫ B in Icc 0 b, dp q B * (b-B)^j) =
      if 0 < b then (j.factorial : ℝ) * dp (q+j+1) b else 0 := by
  rw [integral_Icc_eq_integral_Ioc]
  split
  next h => rw [← intervalIntegral.integral_of_le h.le,rect_small]
  next h => simp [Ioc_eq_empty_of_le (le_of_not_gt h)]

theorem rectangle (a g b : ℝ) (p m q j : ℕ) :
    (∫ z in Icc 0 a ×ˢ Icc 0 b,
      (dp p z.1 * (a+g-z.1)^m) * (dp q z.2 * (b-z.2)^j)) =
      (if a < 0 then 0 else rectCoeff a g p m) *
      (if 0 < b then (j.factorial : ℝ) * dp (q+j+1) b else 0) := by
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    setIntegral_prod_mul (μ:=volume) (ν:=volume)
    (fun x => dp p x * (a+g-x)^m) (fun y => dp q y * (b-y)^j), rect_large_set, rect_small_set]

def atomCoeff (R cut : ℝ) (q : ℕ) : ℕ → ℝ
  | 0 => dp (q+1) (R-cut)
  | e+1 => cut^(e+1) * dp (q+1) (R-cut) + ((e:ℝ)+1) * atomCoeff R cut (q+1) e

lemma line_eval (R cut : ℝ) (q e : ℕ) : line R cut q e = atomCoeff R cut q e := by
  induction e generalizing q with
  | zero => rw [line_zero,atomCoeff]
  | succ e ih => rw [line_succ,atomCoeff,ih]

theorem triangle_atom (R cut : ℝ) (q e : ℕ) :
    (∫ B in Icc 0 (R-cut), dp q B * (R-B)^e) =
      if 0 < R-cut then atomCoeff R cut q e else 0 := by
  rw [integral_Icc_eq_integral_Ioc]
  split
  next h => rw [← intervalIntegral.integral_of_le h.le, ← line_eval]; rfl
  next h => simp [Ioc_eq_empty_of_le (le_of_not_gt h)]

theorem rect_large_atom (a g : ℝ) (m : ℕ) :
    (∫ A in Icc 0 a, (a+g-A)^m ∂Measure.dirac (0:ℝ)) =
      if a < 0 then 0 else (a+g)^m := by
  rw [setIntegral_dirac]
  by_cases h : a < 0
  · simp [h,not_le.mpr h]
  · simp [h,le_of_not_gt h]






end Bgp212.Moments
end
end

section
noncomputable section
namespace Bgp212Simplex
open MeasureTheory Set

variable {n : ℕ}
def powers (p : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i => Finset.range (p i + 1)

def coeff (p : Fin n → ℕ) (g : V n) (k : Fin n → ℕ) : ℝ :=
  ∏ i, ((p i).choose (k i) : ℝ) * g i ^ (p i - k i)

theorem mon_add (p : Fin n → ℕ) (x g : V n) :
    mon p (x+g) = ∑ k ∈ powers p, coeff p g k * mon k x := by
  unfold powers mon coeff
  simp only [Pi.add_apply, add_pow]
  rw [Finset.prod_univ_sum (κ := fun _ => ℕ) (fun i => Finset.range (p i + 1))
    (fun i k => x i ^ k * g i ^ (p i - k) * ((p i).choose k : ℝ))]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  ring

/-- Coordinate shifts permit separate translations of any subset of the coordinates. -/
theorem shifted_moment (p : Fin n → ℕ) (g : V n) (e : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    (∫ x in simplex n R, mon p (x+g) * (R - ∑ i, x i) ^ e) =
      ∑ k ∈ powers p, coeff p g k * ((∏ i, ((k i).factorial : ℝ)) * e.factorial *
        R ^ (n + (∑ i, k i) + e) / (n + (∑ i, k i) + e).factorial) := by
  conv_lhs => simp only [mon_add, Finset.sum_mul, mul_assoc]
  exact integral_polynomial (powers p) (coeff p g) id (fun _ => e) R hR

/-- The translated density factors in the 212 calculation. Supports truncation by
any measurable bounded function of the sum, including interval indicators. -/
theorem shifted_radial (p : Fin n → ℕ) (hn : 0 < n) (g : V n) (R : ℝ)
    (f : ℝ → ℝ) (hf : Measurable f) {C : ℝ} (hb : ∀ s ∈ Icc (0:ℝ) R, ‖f s‖ ≤ C) :
    (∫ x in simplex n R, mon p (x+g) * f (∑ i, x i)) =
      ∑ k ∈ powers p, coeff p g k * ∫ s in Icc (0:ℝ) R, density k s * f s := by
  conv_lhs => simp only [mon_add, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul, radial k hn R f hf]
  · intro k _
    apply Integrable.const_mul
    have hm : Integrable (mon k) (volume.restrict (simplex n R)) :=
      (mon_cont _).continuousOn.integrableOn_compact (compact_simplex _ _)
    refine hm.mul_bdd (g := fun x : V n => f (∑ i : Fin n, x i)) (c := C)
      (hf.comp (show Measurable (fun x : V n => ∑ i, x i) by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (compact_simplex n R).measurableSet] with x hx
    exact hb _ ⟨Finset.sum_nonneg (fun i _ => hx.1 i), hx.2⟩

/-- Change of variables before applying the translated monomial formulas. -/
theorem translate_lower (g : V n) (R : ℝ) (f : V n → ℝ) :
    (∫ x in {x : V n | (∀ i, g i ≤ x i) ∧ ∑ i, x i ≤ R}, f x) =
      ∫ x in simplex n (R - ∑ i, g i), f (x+g) := by
  let S := {x : V n | (∀ i, g i ≤ x i) ∧ ∑ i, x i ≤ R}
  have hs : MeasurableSet S := by
    have h : IsClosed {x : V n | ∀ i, g i ≤ x i} := by
      rw [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    exact (h.inter (isClosed_le (show Continuous (fun x : V n => ∑ i, x i) by fun_prop)
      continuous_const)).measurableSet
  rw [← integral_indicator hs, ← integral_add_right_eq_self (S.indicator f) g,
    ← integral_indicator (compact_simplex n (R - ∑ i, g i)).measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  have he : x + g ∈ S ↔ x ∈ simplex n (R - ∑ i, g i) := by
    simp [S, simplex, Finset.sum_add_distrib, le_sub_iff_add_le]
  by_cases h : x ∈ simplex n (R - ∑ i, g i)
  · rw [indicator_of_mem (he.mpr h), indicator_of_mem h]
  · rw [indicator_of_notMem (mt he.mp h), indicator_of_notMem h]

end Bgp212Simplex
end
end

section
/-! Integer moment coefficients. At N=90 the divisions are exactly the
factorial quotients in exact.py. Each occurrence of natural division is
justified by a degree bound and divisibility before casting to the reals. -/
noncomputable section
namespace Bgp212.Moments
open MeasureTheory Set

def hZ (N n : ℕ) : ℤ := ↑(N.factorial / n.factorial)
def pairZ (N m i : ℕ) : ℤ := ↑(N.factorial / (i.factorial * (m-i).factorial))

def baseZ (N : ℕ) (a t : ℤ) (p q : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (p+1), a^i * t^(p+q+2-i) * pairZ N (p+q+2) i

def triZ (N : ℕ) (R cut a : ℤ) (p q : ℕ) : ℕ → ℤ
  | 0 => baseZ N a (R-cut-a) p q
  | e+1 => cut^(e+1) * baseZ N a (R-cut-a) p q + ((e:ℤ)+1) * triZ N R cut a p (q+1) e

def wedgeZ (N : ℕ) (R cut a : ℤ) (p q e : ℕ) : ℤ :=
  if a < R-cut then triZ N R cut a p q e else 0

def largeZ (N : ℕ) (a g : ℤ) (p m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (m+1), (m.choose j : ℤ) * g^(m-j) *
    (j.factorial : ℤ) * a^(p+j+1) * hZ N (p+j+1)

def smallZ (N : ℕ) (b : ℤ) (q j : ℕ) : ℤ :=
  (j.factorial : ℤ) * b^(q+j+1) * hZ N (q+j+1)

def atomZ (N : ℕ) (R cut : ℤ) (q : ℕ) : ℕ → ℤ
  | 0 => (R-cut)^(q+1) * hZ N (q+1)
  | e+1 => cut^(e+1) * ((R-cut)^(q+1) * hZ N (q+1)) + ((e:ℤ)+1) * atomZ N R cut (q+1) e

lemma hZ_cast {N n : ℕ} (hn : n ≤ N) :
    (hZ N n : ℝ) = (N.factorial : ℝ) / (n.factorial : ℝ) := by
  unfold hZ
  rw [Int.cast_natCast, Nat.cast_div (Nat.factorial_dvd_factorial hn)
    (by exact_mod_cast n.factorial_pos.ne')]

lemma pairZ_cast {N m i : ℕ} (hi : i ≤ m) (hm : m ≤ N) :
    (pairZ N m i : ℝ) = (N.factorial : ℝ) /
      ((i.factorial : ℝ) * ((m-i).factorial : ℝ)) := by
  have h := dvd_trans (Nat.factorial_mul_factorial_dvd_factorial hi)
    (Nat.factorial_dvd_factorial hm)
  have hp : 0 < i.factorial * (m-i).factorial := Nat.mul_pos i.factorial_pos (m-i).factorial_pos
  unfold pairZ
  rw [Int.cast_natCast, Nat.cast_div h (by exact_mod_cast hp.ne'), Nat.cast_mul]

lemma baseZ_cast (R cut a : ℤ) {p q N : ℕ} (h : p+q+2 ≤ N) :
    (baseZ N a (R-cut-a) p q : ℝ) = (N.factorial : ℝ) * triBase R cut a p q := by
  rw [baseZ,Int.cast_sum,triBase,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_pow,pairZ_cast (by omega : i ≤ p+q+2) h,dp]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem triZ_cast (R cut a : ℤ) {p q e N : ℕ} (h : p+q+e+2 ≤ N) :
    (triZ N R cut a p q e : ℝ) = (N.factorial : ℝ) * triCoeff R cut a p q e := by
  induction e generalizing q with
  | zero => rw [triZ,triCoeff,baseZ_cast _ _ _ (by omega)]
  | succ e ih =>
    rw [triZ,triCoeff,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_mul,Int.cast_add,
      Int.cast_natCast,Int.cast_one,baseZ_cast _ _ _ (by omega),ih (by omega)]
    ring

theorem wedgeZ_eval (R cut a : ℤ) {p q e N : ℕ} (h : p+q+e+2 ≤ N) :
    (wedgeZ N R cut a p q e : ℝ) =
      (N.factorial : ℝ) * ∫ z in wedge R cut a, kernel R p q e z := by
  rw [triangle_set,wedgeCoeff,wedgeZ]
  by_cases ha : a < R-cut
  · rw [ite_eq_left ha, ite_eq_left (by exact_mod_cast ha : (a : ℝ) < R - (cut : ℝ))]
    exact triZ_cast R cut a h
  · rw [ite_eq_right ha, ite_eq_right (by exact_mod_cast ha : ¬(a : ℝ) < R - (cut : ℝ))]
    simp

theorem triDiffZ_eval (R cut a b : ℤ) (hab : a ≤ b) {p q e N : ℕ} (h : p+q+e+2 ≤ N) :
    ((wedgeZ N R cut a p q e - wedgeZ N R cut b p q e : ℤ) : ℝ) =
      (N.factorial : ℝ) *
      ∫ z in {z : ℝ × ℝ | a < z.1 ∧ z.1 ≤ b ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ (R:ℝ)-cut},
        kernel R p q e z := by
  rw [Int.cast_sub,wedgeZ_eval _ _ _ h,wedgeZ_eval _ _ _ h,
    triangle_diff (R:ℝ) cut a b (by exact_mod_cast hab),triangle_set,triangle_set,mul_sub]

theorem largeZ_eval (a g : ℤ) {p m N : ℕ} (h : p+m+1 ≤ N) :
    (largeZ N a g p m : ℝ) =
      (N.factorial : ℝ) * ∫ A in (0:ℝ)..a, dp p A * ((a:ℝ)+g-A)^m := by
  rw [rect_large,rectCoeff,largeZ,Int.cast_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,hZ_cast (by omega : p+j+1 ≤ N),dp,
    div_eq_mul_inv]
  ring

theorem smallZ_eval (b : ℤ) {q j N : ℕ} (h : q+j+1 ≤ N) :
    (smallZ N b q j : ℝ) =
      (N.factorial : ℝ) * ∫ B in (0:ℝ)..b, dp q B * ((b:ℝ)-B)^j := by
  rw [rect_small,smallZ]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,hZ_cast h,dp,div_eq_mul_inv]
  ring

theorem atomZ_cast (R cut : ℤ) {q e N : ℕ} (h : q+e+1 ≤ N) :
    (atomZ N R cut q e : ℝ) = (N.factorial : ℝ) * atomCoeff R cut q e := by
  induction e generalizing q with
  | zero =>
    rw [atomZ,atomCoeff,Int.cast_mul,Int.cast_pow,Int.cast_sub,hZ_cast (by omega)]
    unfold dp
    ring
  | succ e ih =>
    simp only [atomZ,atomCoeff,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_sub,
      Int.cast_natCast,Int.cast_one,hZ_cast (by omega : q+1 ≤ N),ih (q:=q+1) (by omega),dp]
    ring

theorem atomZ_eval (R cut : ℤ) {q e N : ℕ} (h : q+e+1 ≤ N) :
    ((if cut < R then atomZ N R cut q e else 0 : ℤ) : ℝ) =
      (N.factorial : ℝ) * ∫ B in Icc 0 ((R:ℝ)-cut), dp q B * ((R:ℝ)-B)^e := by
  simp only [triangle_atom,sub_pos,Int.cast_lt]
  split
  · exact atomZ_cast R cut h
  · simp

def rectZ (N : ℕ) (a g b : ℤ) (p m q j : ℕ) : ℤ :=
  (if a < 0 then 0 else largeZ N a g p m) * (if 0 < b then smallZ N b q j else 0)

theorem rectZ_eval (a g b : ℤ) {p m q j N : ℕ} (hp : p+m+1 ≤ N) (hq : q+j+1 ≤ N) :
    (rectZ N a g b p m q j : ℝ) =
      (N.factorial : ℝ)^2 * ∫ z in Icc 0 (a:ℝ) ×ˢ Icc 0 (b:ℝ),
        (dp p z.1 * ((a:ℝ)+g-z.1)^m) * (dp q z.2 * ((b:ℝ)-z.2)^j) := by
  rw [rectangle, rectZ, Int.cast_mul]
  simp only [Int.cast_lt_zero,Int.cast_pos,apply_ite (Int.cast : ℤ → ℝ),
    Int.cast_zero,largeZ_eval a g hp,smallZ_eval b hq,rect_large,rect_small]
  split_ifs <;> ring

theorem largeAtomZ_eval (a g : ℤ) (N m : ℕ) :
    ((if a < 0 then 0 else (N.factorial:ℤ)*(a+g)^m : ℤ) : ℝ) =
      (N.factorial : ℝ) * ∫ A in Icc 0 (a:ℝ), ((a:ℝ)+g-A)^m ∂Measure.dirac (0:ℝ) := by
  rw [rect_large_atom]
  simp only [Int.cast_lt_zero,apply_ite (Int.cast : ℤ → ℝ), Int.cast_zero,Int.cast_mul,
    Int.cast_natCast,Int.cast_pow,Int.cast_add]
  split <;> simp








end Bgp212.Moments
end
end
