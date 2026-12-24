import Conjectures.Bsd.ClosureHwCelltestsRadial.Part2
import Conjectures.Bsd.ClosureHwGroupedEndpointKernelEcho
import Conjectures.Bsd.ClosureHwPaletteBandTilePartition
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaRiemannHypothesis
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.DirichletSeriesLogarithmicTaper
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.DirichletSeriesOperations

/- The endpoint bound is from @ustc-major, verified commit
f040db23fea67ea6fa9851df5f922526be47d6ac (CI job_91055b63f0b08e91693986e8).
The wrapped phase partition is from @dts0, commit
984ba6580fef6b2848f93db52bd33580ea43ac0f (CI job_ed293683a1c01358c44b39e3).
We also use the palette normalization bound by @comfortable-zone, commit
eb726ccef5dd11c0cafe2389b0e018311f01026c (CI job_5325539676176c7f7fa41b12).
A nonnegative finite interval representation approximates each scalar profile
by quantizing its height above a constant baseline. Its endpoint variation
is bounded independently of the quantization mesh. -/

namespace SignedBankAux
open Finset MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open AnalyticNumberTheory.DirichletSeries
open scoped Classical
noncomputable section

private def primePart (s : ℝ) : ℝ :=
  (logWeightedSum (powMul (-(1/2 : ℂ)) (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))) (exp |s|)).re

private def nWeight (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * exp (-log (n:ℝ)/2)

private lemma nWeight_nonneg (n : ℕ) : 0 ≤ nWeight n :=
  mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (exp_pos _).le

private lemma powReal (n : ℕ) (hn : 0 < n) :
    (n:ℂ)^(-(1/2:ℂ)) = (exp (-log (n:ℝ)/2) : ℂ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  calc
    _ = (((n:ℝ)^(-1/2:ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hn'.le]
      norm_num
    _ = _ := by
      rw [Real.rpow_def_of_pos hn']
      congr 1
      ring

private lemma primePart_eq {M : ℝ} (s : ℝ) (hs : |s| ≤ M) :
    primePart s = ∑ n ∈ Icc 1 ⌊exp M⌋₊, nWeight n * max (|s|-log (n:ℝ)) 0 := by
  let T := Icc 1 ⌊exp |s|⌋₊
  let U := Icc 1 ⌊exp M⌋₊
  have hinc : T⊆U := Icc_subset_Icc_right (Nat.floor_mono (exp_le_exp.mpr hs))
  unfold primePart logWeightedSum
  rw [Complex.re_sum]
  change _ = ∑ n ∈ U, nWeight n * max (|s|-log (n:ℝ)) 0
  calc
    _ = ∑ n ∈ T, nWeight n * max (|s|-log (n:ℝ)) 0 := by
      apply sum_congr rfl
      intro n hn
      have hpos : 0 < n := (mem_Icc.mp hn).1
      have hpos' : 0<(n:ℝ) := by exact_mod_cast hpos
      have hle := (Nat.le_floor_iff (exp_pos |s|).le).mp (mem_Icc.mp hn).2
      have hlog := log_le_log hpos' hle
      rw [log_exp] at hlog
      rw [powMul,ite_eq_right hpos.ne',powReal n hpos,
        log_div (exp_pos _).ne' hpos'.ne',log_exp,max_eq_left (sub_nonneg.mpr hlog)]
      rw [← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re]
      unfold nWeight
      ring
    _ = _ := by
      apply sum_subset hinc
      intro n hn hnt
      have hn' := mem_Icc.mp hn
      have hpos : 0<(n:ℝ) := by exact_mod_cast hn'.1
      have hlt : exp |s| < (n:ℝ) := by
        by_contra! h
        exact hnt (mem_Icc.mpr ⟨hn'.1,(Nat.le_floor_iff (exp_pos _).le).mpr h⟩)
      have hlog := log_lt_log (exp_pos _) hlt
      rw [log_exp] at hlog
      rw [max_eq_right (by linarith : |s|-log (n:ℝ)≤0),mul_zero]

private def smooth (s : ℝ) : ℝ := 4*(exp (s/2)+exp (-s/2)-2)
private def G (s : ℝ) : ℝ := primePart s - smooth s

private lemma smooth_abs (s : ℝ) : smooth |s|=smooth s := by
  rcases le_total 0 s with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    simp [smooth]
    ring

private def rect (F : ℝ → ℝ) (a b c d : ℝ) : ℝ :=
  -(F (c-a)-F (d-a)-F (c-b)+F (d-b))

private def overlap (a b c d : ℝ) : ℝ := max (min b d - max a c) 0

private lemma overlap_nonneg (a b c d : ℝ) : 0 ≤ overlap a b c d := le_max_right _ _

private lemma hinge_rect (a b c d L : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    rect (fun s => max (s-L) 0) a b c d = overlap a b (c-L) (d-L) := by
  unfold rect overlap
  simp only [max_def,min_def]
  split_ifs <;> linarith

private lemma hinge_abs_rect (a b c d L : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (hbc : b ≤ c) :
    rect (fun s => max (|s|-L) 0) a b c d = overlap a b (c-L) (d-L) := by
  dsimp only [rect]
  rw [abs_of_nonneg (by linarith : 0 ≤ c-a),abs_of_nonneg (by linarith : 0 ≤ d-a),
    abs_of_nonneg (by linarith : 0 ≤ c-b),abs_of_nonneg (by linarith : 0 ≤ d-b)]
  exact hinge_rect a b c d L hab hcd

private lemma primeRect (a b c d M : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (hbc : b ≤ c)
    (hM : d-a ≤ M) :
    rect primePart a b c d = ∑ n ∈ Icc 1 ⌊exp M⌋₊, nWeight n * overlap a b (c-log (n:ℝ)) (d-log (n:ℝ)) := by
  unfold rect
  rw [primePart_eq (M:=M) (c-a) (by rw [abs_of_nonneg]; all_goals linarith),
    primePart_eq (M:=M) (d-a) (by rw [abs_of_nonneg]; all_goals linarith),
    primePart_eq (M:=M) (c-b) (by rw [abs_of_nonneg]; all_goals linarith),
    primePart_eq (M:=M) (d-b) (by rw [abs_of_nonneg]; all_goals linarith)]
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib,← sum_neg_distrib]
  apply sum_congr rfl
  intro n _
  rw [← hinge_abs_rect a b c d (log (n:ℝ)) hab hcd hbc]
  unfold rect
  ring

private lemma primeRect_small (a b c d : ℝ)
    (hac : |c-a| ≤ width) (had : |d-a| ≤ width) (hbc : |c-b| ≤ width) (hbd : |d-b| ≤ width) :
    rect primePart a b c d = 0 := by
  have hW : exp width < 2 := by
    apply (exp_lt_exp.mpr ?_).trans_eq (exp_log (by norm_num : 0<(2:ℝ)))
    have hlog := half_le_logp ⟨2,Nat.prime_two⟩
    change (1:ℝ)/2 ≤ log 2 at hlog
    exact width_lt_half.trans_le hlog
  have hf : ⌊exp width⌋₊ = 1 := by
    apply Nat.le_antisymm
    · have hlt : ⌊exp width⌋₊ < 2 := (Nat.floor_lt (exp_pos width).le).mpr hW
      omega
    · exact (Nat.le_floor_iff (exp_pos _).le).mpr (one_le_exp (width_pos.le))
  have hzero (s : ℝ) (hs : |s| ≤ width) : primePart s = 0 := by
    rw [primePart_eq s hs,hf]
    simp [nWeight]
  simp [rect,hzero _ hac,hzero _ had,hzero _ hbc,hzero _ hbd]

private def qNum (q : PPIdx) : ℕ := q.1.val ^ ppow q

private lemma pow_ne_zero (q : PPIdx) : ppow q ≠ 0 := by
  unfold ppow
  split_ifs <;> decide

private lemma qNum_pos (q : PPIdx) : 0 < qNum q := pow_pos q.1.property.pos _

private lemma shift_log (q : PPIdx) : log (qNum q : ℝ) = shift q := by
  simp [qNum,Nat.cast_pow,Real.log_pow,shift,logp]

private lemma qWeight (q : PPIdx) : nWeight (qNum q) = weight q := by
  rw [nWeight,shift_log,show ArithmeticFunction.vonMangoldt (qNum q) = logp q.1 from
    (ArithmeticFunction.vonMangoldt_apply_pow (pow_ne_zero q)).trans
      (ArithmeticFunction.vonMangoldt_apply_prime q.1.property)]
  rfl

private lemma qNum_inj : Function.Injective qNum := by
  rintro ⟨p,a⟩ ⟨q,b⟩ h
  have hh := congrArg Nat.minFac h
  rw [qNum,qNum,p.property.pow_minFac (pow_ne_zero (p,a)),q.property.pow_minFac (pow_ne_zero (q,b))] at hh
  have he : p=q := Subtype.ext hh
  subst q
  cases a <;> cases b <;> simp [qNum,ppow] at h ⊢
  all_goals have hp := p.property.two_le; nlinarith

private lemma patch_rect_le (S : Set Nat.Primes) (u v a b c d : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) (hbc : b ≤ c)
    (hM : d-a ≤ v-u+1) :
    (∑ q ∈ patch S (v-u), weight q * overlap a b (c-shift q) (d-shift q)) ≤
      rect primePart a b c d := by
  rw [primeRect a b c d (v-u+1) hab hcd hbc hM]
  let emb : PPIdx ↪ ℕ := ⟨qNum,qNum_inj⟩
  have hsub : (patch S (v-u)).map emb ⊆ Icc 1 ⌊exp (v-u+1)⌋₊ := by
    intro n hn
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hn
    have hq' := hq
    rw [patch,Set.Finite.mem_toFinset] at hq'
    have hd := (abs_le.mp hq'.2).1
    refine mem_Icc.mpr ⟨qNum_pos q,?_⟩
    apply (Nat.le_floor_iff (exp_pos _).le).mpr
    have hn' : 0 < (qNum q : ℝ) := by exact_mod_cast qNum_pos q
    change (qNum q:ℝ) ≤ exp (v-u+1)
    rw [← exp_log hn',shift_log]
    exact exp_le_exp.mpr (by linarith)
  have h := sum_le_sum_of_subset_of_nonneg hsub
    (f := fun n => nWeight n * overlap a b (c-log (n:ℝ)) (d-log (n:ℝ)))
    (fun n _ _ => mul_nonneg (nWeight_nonneg n) (overlap_nonneg _ _ _ _))
  rw [sum_map] at h
  simp only [emb,Function.Embedding.coeFn_mk,qWeight,shift_log] at h
  exact h


private lemma rect_sub (F H : ℝ→ℝ) (a b c d : ℝ) :
    rect (fun s=>F s-H s) a b c d = rect F a b c d - rect H a b c d := by
  simp only [rect]
  ring

private lemma G_even (s : ℝ) : G (-s) = G s := by
  unfold G primePart smooth
  rw [abs_neg]
  congr 1
  ring_nf

private lemma rect_symm (a b c d : ℝ) : rect G a b c d = rect G c d a b := by
  unfold rect
  rw [show a-c = -(c-a) by ring,show b-c = -(c-b) by ring,
    show a-d = -(d-a) by ring,show b-d = -(d-b) by ring]
  simp only [G_even]
  ring

private def plusMoment (l r : ℝ) := 2*(exp (r/2)-exp (l/2))
private def minusMoment (l r : ℝ) := 2*(exp (-l/2)-exp (-r/2))

private lemma int_plus {l r : ℝ} (h : l ≤ r) :
    (∫ z in Set.Ioc l r, exp (z/2)) = plusMoment l r := by
  rw [← intervalIntegral.integral_of_le h]
  simp_rw [div_eq_mul_inv, mul_comm _ (2:ℝ)⁻¹]
  rw [intervalIntegral.integral_comp_mul_left (f:=Real.exp) (c:= (2:ℝ)⁻¹) (by norm_num),integral_exp]
  unfold plusMoment
  norm_num [smul_eq_mul,div_eq_mul_inv]
  congr 1 <;> congr 1 <;> ring

private lemma int_minus {l r : ℝ} (h : l ≤ r) :
    (∫ z in Set.Ioc l r, exp (-z/2)) = minusMoment l r := by
  rw [← intervalIntegral.integral_of_le h]
  have he : (fun z : ℝ => exp (-z/2)) = fun z => exp ((-1/2:ℝ)*z) := by funext z; congr 1; ring
  rw [he,intervalIntegral.integral_comp_mul_left (f:=Real.exp) (c:=(-1/2:ℝ)) (by norm_num),integral_exp]
  unfold minusMoment
  norm_num [smul_eq_mul]
  ring_nf

private lemma rect_smooth (u v a b c d : ℝ) :
    rect smooth (u+a) (u+b) (v+c) (v+d) =
      exp ((v-u)/2) * (minusMoment a b * plusMoment c d) +
      exp (-(v-u)/2) * (plusMoment a b * minusMoment c d) := by
  have hp (r t : ℝ) : exp ((v+t-(u+r))/2) = exp ((v-u)/2)*exp (-r/2)*exp (t/2) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  have hm (r t : ℝ) : exp (-(v+t-(u+r))/2) = exp (-(v-u)/2)*exp (r/2)*exp (-t/2) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  simp only [rect,smooth,hp,hm,minusMoment,plusMoment]
  ring

private structure Atom where
  lo : ℝ
  hi : ℝ
  c : ℝ
  lo0 : 0 ≤ lo
  ord : lo ≤ hi
  hiW : hi ≤ width
  c0 : 0 ≤ c

private def Atom.eval (a : Atom) (z : ℝ) : ℝ :=
  if z∈Set.Ioc a.lo a.hi then a.c else 0

private lemma Atom.eval_nonneg (a : Atom) (z : ℝ) : 0 ≤ a.eval z := by
  unfold Atom.eval
  split_ifs <;> linarith [a.c0]

private lemma Atom.eval_le (a : Atom) (z : ℝ) : a.eval z ≤ a.c := by
  unfold Atom.eval
  split_ifs <;> linarith [a.c0]

private lemma Atom.eval_meas (a : Atom) : Measurable a.eval := by
  have h : a.eval = (Set.Ioc a.lo a.hi).indicator (fun _ => a.c) := by
    funext z
    simp [Atom.eval,Set.indicator]
  rw [h]
  exact measurable_const.indicator measurableSet_Ioc

private lemma Atom.eval_zero (a : Atom) {z : ℝ} (hz : z∉band) : a.eval z=0 := by
  unfold Atom.eval
  rw [if_neg]
  intro h
  exact hz ⟨a.lo0.trans_lt h.1,h.2.trans a.hiW⟩

private def mixture {J : Type} [Fintype J] (A : J→Atom) (z : ℝ) := ∑ j, (A j).eval z

private lemma mixture_meas {J : Type} [Fintype J] (A : J→Atom) : Measurable (mixture A) :=
  Finset.measurable_sum _ (fun j _ => (A j).eval_meas)

private lemma mixture_nonneg {J : Type} [Fintype J] (A : J→Atom) (z : ℝ) : 0 ≤ mixture A z :=
  sum_nonneg (fun _ _ => Atom.eval_nonneg _ _)

private lemma mixture_le {J : Type} [Fintype J] (A : J→Atom) (z : ℝ) :
    mixture A z≤∑ j,(A j).c := sum_le_sum (fun _ _ => Atom.eval_le _ _)

private lemma mixture_zero {J : Type} [Fintype J] (A : J→Atom) {z : ℝ} (hz : z∉band) :
    mixture A z=0 := sum_eq_zero (fun _ _ => Atom.eval_zero _ hz)

private lemma bounded_integrable {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ→ℝ}
    (hm : Measurable f) (C : ℝ) (hb : ∀ᵐ z ∂μ, ‖f z‖ ≤ C) : Integrable f μ :=
  Integrable.mono' (integrable_const C) hm.aestronglyMeasurable hb

private lemma atom_cross (A B : Atom) (u v t D : ℝ) :
    (∫ z in Set.Ioc (t+max u (v-D)) (t+min u (v-D)+width),
      A.eval (z-(t+u))*B.eval (z+D-(t+v))) =
      A.c*B.c*overlap (u+A.lo) (u+A.hi) (v+B.lo-D) (v+B.hi-D) := by
  let I := Set.Ioc (t+max (u+A.lo) (v+B.lo-D)) (t+min (u+A.hi) (v+B.hi-D))
  let S := Set.Ioc (t+max u (v-D)) (t+min u (v-D)+width)
  have hi : I⊆S := by
    intro z hz
    change t+max (u+A.lo) (v+B.lo-D) < z ∧ z ≤ t+min (u+A.hi) (v+B.hi-D) at hz
    change t+max u (v-D) < z ∧ z ≤ t+min u (v-D)+width
    rw [max_def,min_def] at *
    split_ifs at * <;> rcases hz with ⟨hz₁,hz₂⟩ <;> constructor <;> linarith [A.lo0,B.lo0,A.hiW,B.hiW]
  have hmeas : MeasurableSet I := measurableSet_Ioc
  have he : (fun z => A.eval (z-(t+u))*B.eval (z+D-(t+v))) =
      I.indicator (fun _ => A.c*B.c) := by
    funext z
    have h : z∈I ↔ z-(t+u)∈Set.Ioc A.lo A.hi ∧ z+D-(t+v)∈Set.Ioc B.lo B.hi := by
      simp only [I,Set.mem_Ioc,max_def,min_def]
      split_ifs <;> constructor <;> intro hh <;> rcases hh with ⟨ha,hb⟩ <;> constructor <;>
        first | linarith | (constructor <;> linarith)
    simp only [Atom.eval,Set.indicator, h]
    split_ifs <;> simp_all
  change (∫ z, A.eval (z-(t+u))*B.eval (z+D-(t+v)) ∂volume.restrict S) = _
  rw [he,integral_indicator hmeas,Measure.restrict_restrict hmeas,Set.inter_eq_left.mpr hi]
  rw [setIntegral_const]
  change (volume I).toReal • (A.c*B.c) = _
  unfold I overlap
  rw [Real.volume_Ioc,ENNReal.toReal_ofReal',smul_eq_mul]
  have h : t+min (u+A.hi) (v+B.hi-D) - (t+max (u+A.lo) (v+B.lo-D)) =
      min (u+A.hi) (v+B.hi-D)-max (u+A.lo) (v+B.lo-D) := by ring
  rw [h]
  ring

private lemma atom_moment_plus (A : Atom) :
    (∫ z in band, A.eval z*exp (z/2)) = A.c*plusMoment A.lo A.hi := by
  have hs : Set.Ioc A.lo A.hi⊆band := fun z hz => ⟨A.lo0.trans_lt hz.1,hz.2.trans A.hiW⟩
  have he : (fun z => A.eval z*exp (z/2)) = (Set.Ioc A.lo A.hi).indicator (fun z => A.c*exp (z/2)) := by
    funext z
    simp only [Atom.eval,Set.indicator]
    split_ifs <;> simp
  rw [he,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,Set.inter_eq_left.mpr hs,
    integral_const_mul,int_plus A.ord]

private lemma atom_moment_minus (A : Atom) :
    (∫ z in band, A.eval z*exp (-z/2)) = A.c*minusMoment A.lo A.hi := by
  have hs : Set.Ioc A.lo A.hi⊆band := fun z hz => ⟨A.lo0.trans_lt hz.1,hz.2.trans A.hiW⟩
  have he : (fun z => A.eval z*exp (-z/2)) = (Set.Ioc A.lo A.hi).indicator (fun z => A.c*exp (-z/2)) := by
    funext z
    simp only [Atom.eval,Set.indicator]
    split_ifs <;> simp
  rw [he,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,Set.inter_eq_left.mpr hs,
    integral_const_mul,int_minus A.ord]


private def crossf (u v t D : ℝ) (f h : ℝ→ℝ) : ℝ :=
  ∫ z in Set.Ioc (t+max u (v-D)) (t+min u (v-D)+width),
    f (z-(t+u))*h (z+D-(t+v))

private def momP (f : ℝ→ℝ) := ∫ z in band, f z*exp (z/2)
private def momM (f : ℝ→ℝ) := ∫ z in band, f z*exp (-z/2)

private def Bf (S : Set Nat.Primes) (t u v : ℝ) (f h : ℝ→ℝ) :=
  (∑ q ∈ patch S (v-u), weight q * crossf u v t (shift q) f h) -
  (exp ((v-u)/2)*(momM f*momP h)+exp (-(v-u)/2)*(momP f*momM h))

private lemma atom_cross_int (A B : Atom) (u v t D : ℝ) :
    Integrable (fun z=> A.eval (z-(t+u))*B.eval (z+D-(t+v)))
      (volume.restrict (Set.Ioc (t+max u (v-D)) (t+min u (v-D)+width))) := by
  apply bounded_integrable (C:=A.c*B.c)
  · exact (A.eval_meas.comp (by fun_prop)).mul (B.eval_meas.comp (by fun_prop))
  · apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (A.eval_nonneg _) (B.eval_nonneg _))]
    exact mul_le_mul (A.eval_le _) (B.eval_le _) (B.eval_nonneg _) A.c0

private lemma atom_mom_int (A : Atom) (c : ℝ) :
    Integrable (fun z=>A.eval z*exp (c*z)) (volume.restrict band) := by
  change Integrable _ (volume.restrict (Set.Ioc 0 width))
  apply bounded_integrable (C:=A.c*exp (|c| * width))
  · exact A.eval_meas.mul (by fun_prop)
  · filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet band from measurableSet_Ioc)] with z hz
    have hz' : 0 < z ∧ z ≤ width := hz
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (A.eval_nonneg _) (exp_pos _).le)]
    apply mul_le_mul (A.eval_le _) _ (exp_pos _).le A.c0
    apply exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right (le_abs_self c) hz'.1.le).trans
      (mul_le_mul_of_nonneg_left hz'.2 (abs_nonneg c))

private lemma cross_mixture {J K : Type} [Fintype J] [Fintype K] (A : J→Atom) (B : K→Atom)
    (u v t D : ℝ) :
    crossf u v t D (mixture A) (mixture B) =
      ∑ j, ∑ k, (A j).c*(B k).c*
        overlap (u+(A j).lo) (u+(A j).hi) (v+(B k).lo-D) (v+(B k).hi-D) := by
  unfold crossf mixture
  simp_rw [sum_mul,mul_sum]
  rw [integral_finsetSum _ (fun j _=>integrable_finsetSum _ (fun k _=>atom_cross_int (A j) (B k) u v t D))]
  apply sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun k _=>atom_cross_int (A j) (B k) u v t D)]
  apply sum_congr rfl
  intro k _
  exact atom_cross _ _ _ _ _ _

private lemma momP_mixture {J : Type} [Fintype J] (A : J→Atom) :
    momP (mixture A)=∑ j, (A j).c*plusMoment (A j).lo (A j).hi := by
  unfold momP mixture
  simp_rw [sum_mul]
  rw [integral_finsetSum _]
  · exact sum_congr rfl (fun j _=>atom_moment_plus _)
  · intro j _
    simpa only [show ∀ z : ℝ, (1/2)*z=z/2 from fun z=>by ring] using atom_mom_int (A j) (1/2)

private lemma momM_mixture {J : Type} [Fintype J] (A : J→Atom) :
    momM (mixture A)=∑ j, (A j).c*minusMoment (A j).lo (A j).hi := by
  unfold momM mixture
  simp_rw [sum_mul]
  rw [integral_finsetSum _]
  · exact sum_congr rfl (fun j _=>atom_moment_minus _)
  · intro j _
    simpa only [show ∀ z : ℝ, (-1/2)*z=-z/2 from fun z=>by ring] using atom_mom_int (A j) (-1/2)

private def rectPair (u v : ℝ) (A B : Atom) := rect G (u+A.lo) (u+A.hi) (v+B.lo) (v+B.hi)

private lemma Bf_mixture_le {J K : Type} [Fintype J] [Fintype K] (S : Set Nat.Primes)
    (A : J→Atom) (B : K→Atom) (t u v : ℝ) (hd : width ≤ v-u) :
    Bf S t u v (mixture A) (mixture B) ≤ ∑ j,∑ k, (A j).c*(B k).c*rectPair u v (A j) (B k) := by
  unfold Bf
  simp_rw [cross_mixture,momM_mixture,momP_mixture]
  have hprime :
      (∑ q ∈ patch S (v-u), weight q * ∑ j,∑ k, (A j).c*(B k).c*
        overlap (u+(A j).lo) (u+(A j).hi) (v+(B k).lo-shift q) (v+(B k).hi-shift q)) =
      ∑ j,∑ k,∑ q ∈ patch S (v-u), weight q*((A j).c*(B k).c*
        overlap (u+(A j).lo) (u+(A j).hi) (v+(B k).lo-shift q) (v+(B k).hi-shift q)) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _=>sum_comm)
  rw [hprime]
  have hcharge (L : ℝ) (p : J→ℝ) (q : K→ℝ) :
      L*((∑ j, p j)*(∑ k, q k)) = ∑ j,∑ k,L*(p j*q k) := by
    rw [sum_mul]
    simp_rw [mul_sum]
  simp_rw [hcharge]
  rw [← sum_add_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  rw [← sum_add_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro k _
  let a := A j
  let b := B k
  have hp := patch_rect_le S u v (u+a.lo) (u+a.hi) (v+b.lo) (v+b.hi)
    (by linarith [a.ord]) (by linarith [b.ord]) (by linarith [a.hiW,b.lo0])
    (by linarith [a.lo0,b.hiW,width_lt_half])
  have h := mul_le_mul_of_nonneg_left hp (mul_nonneg a.c0 b.c0)
  rw [mul_sum] at h
  rw [rectPair,show G=(fun z=>primePart z-smooth z) by rfl,rect_sub,rect_smooth]
  -- Compare the prime contributions after distributing the fixed coefficients.
  have hprime : (∑ q ∈ patch S (v-u), weight q*(a.c*b.c*
      overlap (u+a.lo) (u+a.hi) (v+b.lo-shift q) (v+b.hi-shift q))) ≤
      a.c*b.c*rect primePart (u+a.lo) (u+a.hi) (v+b.lo) (v+b.hi) := by
    convert h using 1
    apply sum_congr rfl
    intro q _
    ring
  dsimp [a,b] at hprime ⊢
  linarith only [hprime]


open Filter
open scoped Topology

private def amp (P : Palette) (X : ℝ) := bank X/P.norm
private def trueProfile (P : Palette) (X : ℝ) (a : Style) (z : ℝ) :=
  if z∈band then amp P X*exp (-P.wrap (z+a.1)/2) else 0

private lemma amp_nonneg (P : Palette) (X : ℝ) : 0 ≤ amp P X :=
  div_nonneg (bank_nonneg X) P.norm_pos.le

private lemma amp_le (P : Palette) (X : ℝ) : amp P X≤2*bank X := by
  unfold amp
  rw [div_le_iff₀ P.norm_pos]
  nlinarith [P.norm_ge,bank_nonneg X,mul_nonneg (bank_nonneg X) (sub_nonneg.mpr P.norm_ge)]

private lemma profile_eq (P : Palette) (X : ℝ) (a : Style) {z : ℝ} (hz : z∈band) :
    trueProfile P X a z=P.fb X (P.atStyle z a) := by
  unfold trueProfile
  rw [if_pos hz]
  unfold Palette.fb Palette.f Palette.b Palette.z Palette.atStyle amp
  dsimp only
  rw [P.wrap_wrap]
  have hh : exp (-P.wrap (z+a.1)/2)=exp (-P.wrap (z+a.1))*exp (P.wrap (z+a.1)/2) := by
    rw [← exp_add]; congr 1; ring
  rw [hh]
  ring

private def tileBase (P : Palette) (a : Style) (i : Fin (P.n+1)) :=
  (i.val:ℝ)*P.period-P.wrap a.1

private def tileLo (P : Palette) (a : Style) (i : Fin (P.n+1)) :=
  max (tileBase P a i) 0

private def tileHi (P : Palette) (a : Style) (i : Fin (P.n+1)) :=
  min (tileBase P a i+P.period) width

private lemma width_period (P : Palette) : (P.n:ℝ)*P.period=width := by
  unfold Palette.period
  have hn : (P.n:ℝ) ≠ 0 := by exact_mod_cast P.np.ne'
  field_simp

private lemma tile_order (P : Palette) (a : Style) (i : Fin (P.n+1)) :
    tileLo P a i ≤ tileHi P a i := by
  apply max_le
  · apply le_min
    · linarith [P.period_pos]
    · have hi : (i.val:ℝ) ≤ P.n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      unfold tileBase
      have h := mul_le_mul_of_nonneg_right hi P.period_pos.le
      linarith [width_period P,(P.wrap_mem a.1).1]
  · apply le_min
    · unfold tileBase
      linarith [(P.wrap_mem a.1).2,mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) P.period_pos.le]
    · exact width_pos.le

private def mesh (P : Palette) (M : ℕ) := P.period/(2*(M+1:ℝ))

private lemma mesh_pos (P : Palette) (M : ℕ) : 0 < mesh P M := by
  unfold mesh
  exact div_pos P.period_pos (by positivity)

private def tileEnd (P : Palette) (a : Style) (M : ℕ) (i : Fin (P.n+1)) (j : Fin (M+1)) :=
  min (tileHi P a i) (max (tileLo P a i)
    (tileBase P a i-2*log (exp (-P.period/2)+(j.val+1:ℝ)*mesh P M)))

private def qAtoms (P : Palette) (X : ℝ) (a : Style) (M : ℕ) :
    Option (Fin (P.n+1) × Fin (M+1))→Atom
  | none=>⟨0,width,amp P X*exp (-P.period/2),le_rfl,width_pos.le,le_rfl,
      mul_nonneg (amp_nonneg P X) (exp_pos _).le⟩
  | some (i,j)=>⟨tileLo P a i,tileEnd P a M i j,amp P X*mesh P M,
      le_max_right _ _, le_min (tile_order P a i) (le_max_left _ _),
      (min_le_left _ _).trans (min_le_right _ _),mul_nonneg (amp_nonneg _ _) (mesh_pos _ _).le⟩

private lemma qCoeff (P : Palette) (X : ℝ) (a : Style) (M : ℕ) :
    (∑ j,(qAtoms P X a M j).c) ≤ 3*bank X := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [qAtoms,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have hmesh : ((M:ℝ)+1)*mesh P M=P.period/2 := by
    unfold mesh
    have h : (M:ℝ)+1 ≠0 := by positivity
    field_simp
  have he : exp (-P.period/2)≤1 := exp_le_one_iff.mpr (by linarith [P.period_pos])
  have ha := amp_nonneg P X
  have hb := amp_le P X
  have hwidth := width_period P
  have hp := P.period_le
  have hprod : ((P.n:ℝ)+1)*P.period≤2*width := by nlinarith
  have h₁ := mul_le_mul_of_nonneg_left he ha
  have h₂ := mul_le_mul_of_nonneg_right hprod ha
  have h₃ : ((P.n:ℝ)+1)*((M:ℝ)+1)*(amp P X*mesh P M)=
      ((P.n:ℝ)+1)*P.period*amp P X/2 := by
    calc
      _ = ((P.n:ℝ)+1)*(((M:ℝ)+1)*mesh P M)*amp P X := by ring
      _ = _ := by rw [hmesh]; ring
  rw [show ((P.n:ℝ)+1)*(((M:ℝ)+1)*(amp P X*mesh P M)) =
    ((P.n:ℝ)+1)*((M:ℝ)+1)*(amp P X*mesh P M) by ring,h₃]
  unfold width at *
  nlinarith

private lemma prefix_mem (P : Palette) (a : Style) (M : ℕ) (i : Fin (P.n+1)) (j : Fin (M+1))
    (z : ℝ) :
    z∈Set.Ioc (tileLo P a i) (tileEnd P a M i j) ↔
      z∈Set.Ioc (tileLo P a i) (tileHi P a i) ∧
      (j.val+1:ℝ)*mesh P M ≤ exp (-(z-tileBase P a i)/2)-exp (-P.period/2) := by
  have hz : 0 < exp (-P.period/2)+(j.val+1:ℝ)*mesh P M := by
    linarith [exp_pos (-P.period/2),mul_nonneg (show 0≤(j.val+1:ℝ) by positivity) (mesh_pos P M).le]
  have he : z ≤ tileBase P a i-2*log (exp (-P.period/2)+(j.val+1:ℝ)*mesh P M) ↔
      (j.val+1:ℝ)*mesh P M ≤ exp (-(z-tileBase P a i)/2)-exp (-P.period/2) := by
    constructor
    · intro h
      have hh : log (exp (-P.period/2)+(j.val+1:ℝ)*mesh P M) ≤ -(z-tileBase P a i)/2 := by linarith
      rw [← log_exp (-(z-tileBase P a i)/2)] at hh
      have h := (Real.log_le_log_iff hz (exp_pos _)).mp hh
      linarith
    · intro h
      have hh : exp (-P.period/2)+(j.val+1:ℝ)*mesh P M ≤ exp (-(z-tileBase P a i)/2) := by linarith
      have hh' := log_le_log hz hh
      rw [log_exp] at hh'
      linarith
  simp only [tileEnd,Set.mem_Ioc,le_min_iff,le_max_iff]
  constructor
  · rintro ⟨hlo,hhi,hend|hend⟩
    · exact (not_le_of_gt hlo hend).elim
    · exact ⟨⟨hlo,hhi⟩,he.mp hend⟩
  · rintro ⟨⟨hlo,hhi⟩,hend⟩
    exact ⟨hlo,hhi,Or.inr (he.mpr hend)⟩

private lemma tile_unique (P : Palette) (a : Style) {z : ℝ} (hz : z∈band) :
    ∃ i : Fin (P.n+1), z∈Set.Ioc (tileLo P a i) (tileHi P a i) ∧
      P.wrap (z+a.1)=z-tileBase P a i ∧
      ∀ k : Fin (P.n+1), z∈Set.Ioc (tileLo P a k) (tileHi P a k) → k=i := by
  obtain ⟨i,hi,_⟩ := Conjectures.Bsd.ClosureHwPaletteBandTilePartition P a.1 z hz
  refine ⟨i,⟨hi.1,hi.2.1⟩,hi.2.2,?_⟩
  intro k hk
  by_contra hki
  rcases lt_or_gt_of_ne (fun h : k.val=i.val => hki (Fin.ext h)) with h|h
  · have hc : (k.val:ℝ)+1 ≤ (i.val:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    have hh := mul_le_mul_of_nonneg_right hc P.period_pos.le
    have h1 := (le_min_iff.mp hk.2).1
    have h2 := (max_lt_iff.mp hi.1).1
    unfold tileBase at h1
    nlinarith
  · have hc : (i.val:ℝ)+1 ≤ (k.val:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    have hh := mul_le_mul_of_nonneg_right hc P.period_pos.le
    have h1 := (le_min_iff.mp hi.2.1).1
    have h2 := (max_lt_iff.mp hk.1).1
    unfold tileBase at h2
    nlinarith

private lemma mesh_count (M : ℕ) (d h : ℝ) (hd : 0 < d) (hh : 0 ≤ h)
    (hcap : h≤(M+1:ℝ)*d) :
    (∑ j : Fin (M+1), if (j.val+1:ℝ)*d ≤ h then d else 0) ≤ h ∧
    h-d≤(∑ j : Fin (M+1), if (j.val+1:ℝ)*d ≤ h then d else 0) := by
  let n := ⌊h/d⌋₊
  have hn : n ≤ M+1 := by
    have hl : h/d≤(M+1:ℝ) := (div_le_iff₀ hd).mpr hcap
    have hf := Nat.floor_mono hl
    rw [← Nat.cast_one,← Nat.cast_add,Nat.floor_natCast] at hf
    exact hf
  have hs : (∑ j : Fin (M+1), if (j.val+1:ℝ)*d ≤ h then d else 0)=(n:ℝ)*d := by
    rw [← Finset.sum_filter]
    have he : ((univ.filter (fun j : Fin (M+1)=>(j.val+1:ℝ)*d ≤ h)).image Fin.val) = range n := by
      ext k
      simp only [mem_image,mem_filter,mem_univ,true_and,mem_range]
      constructor
      · rintro ⟨j,hj,rfl⟩
        have hdd : ((j.val+1:ℕ):ℝ) ≤ h/d := by
          rw [le_div_iff₀ hd]
          exact_mod_cast hj
        have hh := (Nat.le_floor_iff (div_nonneg hh hd.le)).mpr hdd
        omega
      · intro hk
        have hkn : k < M+1 := by omega
        refine ⟨⟨k,hkn⟩,?_,rfl⟩
        have hh := (Nat.le_floor_iff (div_nonneg hh hd.le)).mp (show k+1 ≤ n by omega)
        have hh' := (le_div_iff₀ hd).mp hh
        exact_mod_cast hh'
    have hc := congrArg Finset.card he
    rw [card_image_of_injective _ Fin.val_injective,card_range] at hc
    simp [hc]
  rw [hs]
  have hu := Nat.floor_le (div_nonneg hh hd.le)
  have hl := Nat.lt_floor_add_one (h/d)
  exact ⟨(le_div_iff₀ hd).mp hu,by
    have hh := (div_lt_iff₀ hd).mp hl
    dsimp [n]
    linarith only [hh]⟩


private lemma approx_bounds (P : Palette) (X : ℝ) (a : Style) (z : ℝ) (M : ℕ) :
    trueProfile P X a z-amp P X*mesh P M ≤ mixture (qAtoms P X a M) z ∧
    mixture (qAtoms P X a M) z ≤ trueProfile P X a z := by
  by_cases hz : z∈band
  · obtain ⟨i,hi,hwrap,hu⟩ := tile_unique P a hz
    let h := exp (-P.wrap (z+a.1)/2)-exp (-P.period/2)
    have hh : 0 ≤ h := by
      apply sub_nonneg.mpr
      exact exp_le_exp.mpr (by linarith [(P.wrap_mem (z+a.1)).2])
    have hc : h≤(M+1:ℝ)*mesh P M := by
      have hp := P.period_pos
      have he : exp (-P.wrap (z+a.1)/2)≤1 :=
        exp_le_one_iff.mpr (by linarith [(P.wrap_mem (z+a.1)).1])
      have hl := add_one_le_exp (-P.period/2)
      have hmesh : (M+1:ℝ)*mesh P M=P.period/2 := by
        unfold mesh
        have hn : (M:ℝ)+1 ≠ 0 := by positivity
        field_simp
      rw [hmesh]
      dsimp [h]
      linarith
    have hsum :
        mixture (qAtoms P X a M) z =
        amp P X*exp (-P.period/2) + amp P X*(∑ j : Fin (M+1),
          if (j.val+1:ℝ)*mesh P M ≤ h then mesh P M else 0) := by
      unfold mixture
      rw [Fintype.sum_option,Fintype.sum_prod_type]
      have hb : (qAtoms P X a M none).eval z = amp P X*exp (-P.period/2) := by
        unfold Atom.eval
        rw [if_pos (show z∈Set.Ioc (qAtoms P X a M none).lo (qAtoms P X a M none).hi from hz)]
        rfl
      rw [hb]
      congr 1
      rw [sum_eq_single i]
      · rw [mul_sum]
        apply sum_congr rfl
        intro j _
        have he := prefix_mem P a M i j z
        rw [← hwrap] at he
        have he' : z∈Set.Ioc (qAtoms P X a M (some (i,j))).lo
                            (qAtoms P X a M (some (i,j))).hi ↔
             (j.val+1:ℝ)*mesh P M≤ h := by
          exact he.trans (and_iff_right hi)
        by_cases hj : (j.val+1:ℝ)*mesh P M≤ h
        · rw [if_pos hj,Atom.eval,if_pos (he'.mpr hj)]
          rfl
        · rw [if_neg hj,Atom.eval,if_neg (fun hc=>hj (he'.mp hc)),mul_zero]
      · intro k _ hki
        apply sum_eq_zero
        intro j _
        unfold Atom.eval
        apply if_neg
        intro hk
        exact hki (hu k ((prefix_mem P a M k j z).mp hk).1)
      · simp
    rw [hsum]
    have hb := mesh_count M (mesh P M) h (mesh_pos P M) hh hc
    unfold trueProfile
    rw [if_pos hz]
    have h₁ := mul_le_mul_of_nonneg_left hb.1 (amp_nonneg P X)
    have h₂ := mul_le_mul_of_nonneg_left hb.2 (amp_nonneg P X)
    dsimp [h] at h₁ h₂
    constructor <;> nlinarith only [h₁,h₂]
  · rw [mixture_zero _ hz,trueProfile,if_neg hz]
    exact ⟨by linarith [mul_nonneg (amp_nonneg P X) (mesh_pos P M).le],le_rfl⟩

private lemma quant_tendsto (P : Palette) (X : ℝ) (a : Style) (z : ℝ) :
    Tendsto (fun M=>mixture (qAtoms P X a M) z) atTop (𝓝 (trueProfile P X a z)) := by
  have hm : Tendsto (mesh P) atTop (𝓝 0) := by
    have hh := (tendsto_const_div_atTop_nhds_zero_nat (P.period/2)).comp (tendsto_add_atTop_nat 1)
    convert hh using 1
    funext M
    simp only [Function.comp_apply,mesh,Nat.cast_add,Nat.cast_one]
    have hh : (M:ℝ)+1 ≠ 0 := by positivity
    field_simp
  -- Use the two enclosing curves, whose limiting values coincide.
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g:=fun M=>trueProfile P X a z-amp P X*mesh P M) (h:=fun _=>trueProfile P X a z)
  · simpa only [mul_zero,sub_zero] using
      (tendsto_const_nhds (x:=trueProfile P X a z)).sub ((tendsto_const_nhds (x:=amp P X)).mul hm)
  · exact tendsto_const_nhds
  · exact fun M=>(approx_bounds P X a z M).1
  · exact fun M=>(approx_bounds P X a z M).2

private lemma qprofile_le (P : Palette) (X : ℝ) (a : Style) (M : ℕ) (z : ℝ) :
    0 ≤ mixture (qAtoms P X a M) z ∧ mixture (qAtoms P X a M) z≤3*bank X :=
  ⟨mixture_nonneg _ _,(mixture_le _ _).trans (qCoeff _ _ _ _)⟩

private lemma cross_tendsto (P : Palette) (X : ℝ) (a b : Style) (u v t D : ℝ) :
    Tendsto (fun M=>crossf u v t D (mixture (qAtoms P X a M)) (mixture (qAtoms P X b M))) atTop
      (𝓝 (crossf u v t D (trueProfile P X a) (trueProfile P X b))) := by
  unfold crossf
  apply tendsto_integral_of_dominated_convergence (fun _=> (3*bank X)^2)
  · intro M
    exact ((mixture_meas _).comp (by fun_prop) |>.mul ((mixture_meas _).comp (by fun_prop))).aestronglyMeasurable
  · exact integrable_const _
  · intro M
    apply Eventually.of_forall
    intro z
    have ha := qprofile_le P X a M (z-(t+u))
    have hb := qprofile_le P X b M (z+D-(t+v))
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ha.1 hb.1),pow_two]
    exact mul_le_mul ha.2 hb.2 hb.1 (by positivity [bank_nonneg X])
  · apply Eventually.of_forall
    intro z
    exact (quant_tendsto P X a _).mul (quant_tendsto P X b _)

private lemma mom_tendsto (P : Palette) (X : ℝ) (a : Style) (c : ℝ) :
    Tendsto (fun M=>∫ z in band, mixture (qAtoms P X a M) z*exp (c*z)) atTop
      (𝓝 (∫ z in band, trueProfile P X a z*exp (c*z))) := by
  letI : IsFiniteMeasure (volume.restrict band) := by unfold band; infer_instance
  apply tendsto_integral_of_dominated_convergence (fun _=>3*bank X*exp (|c| * width))
  · intro M
    exact ((mixture_meas _).mul (by fun_prop)).aestronglyMeasurable
  · exact integrable_const _
  · intro M
    filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet band from measurableSet_Ioc)] with z hz
    have hz' : 0 < z ∧ z ≤ width := hz
    have hq := qprofile_le P X a M z
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hq.1 (exp_pos _).le)]
    apply mul_le_mul hq.2 _ (exp_pos _).le (by positivity [bank_nonneg X])
    apply exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right (le_abs_self c) hz'.1.le).trans
      (mul_le_mul_of_nonneg_left hz'.2 (abs_nonneg c))
  · apply Eventually.of_forall
    intro z
    exact (quant_tendsto P X a z).mul tendsto_const_nhds

private lemma momP_tendsto (P : Palette) (X : ℝ) (a : Style) :
    Tendsto (fun M=>momP (mixture (qAtoms P X a M))) atTop (𝓝 (momP (trueProfile P X a))) := by
  simpa only [momP,show ∀ z : ℝ, (1/2)*z=z/2 from fun z=>by ring] using mom_tendsto P X a (1/2)

private lemma momM_tendsto (P : Palette) (X : ℝ) (a : Style) :
    Tendsto (fun M=>momM (mixture (qAtoms P X a M))) atTop (𝓝 (momM (trueProfile P X a))) := by
  simpa only [momM,show ∀ z : ℝ, (-1/2)*z=-z/2 from fun z=>by ring] using mom_tendsto P X a (-1/2)

private lemma Bf_tendsto (S : Set Nat.Primes) (P : Palette) (X : ℝ) (a b : Style) (t u v : ℝ) :
    Tendsto (fun M=>Bf S t u v (mixture (qAtoms P X a M)) (mixture (qAtoms P X b M))) atTop
      (𝓝 (Bf S t u v (trueProfile P X a) (trueProfile P X b))) := by
  unfold Bf
  refine (tendsto_finsetSum _ (fun q _=>tendsto_const_nhds.mul (cross_tendsto P X a b u v t (shift q)))).sub ?_
  exact (tendsto_const_nhds.mul ((momM_tendsto P X a).mul (momP_tendsto P X b))).add
    (tendsto_const_nhds.mul ((momP_tendsto P X a).mul (momM_tendsto P X b)))

private lemma momP_eq (P : Palette) (X : ℝ) (a : Style) :
    momP (trueProfile P X a)=P.moment X a (fun z=>exp (z/2)) := by
  unfold momP Palette.moment
  apply setIntegral_congr_fun measurableSet_Ioc
  intro z hz
  dsimp only
  rw [profile_eq P X a hz]

private lemma momM_eq (P : Palette) (X : ℝ) (a : Style) :
    momM (trueProfile P X a)=P.moment X a (fun z=>exp (-z/2)) := by
  unfold momM Palette.moment
  apply setIntegral_congr_fun measurableSet_Ioc
  intro z hz
  dsimp only
  rw [profile_eq P X a hz]

private lemma Bf_eq (S : Set Nat.Primes) (P : Palette) (X : ℝ) (a b : Style) (t u v : ℝ) :
    Bf S t u v (trueProfile P X a) (trueProfile P X b) =
      (∑ q ∈ patch S (v-u), weight q * ∫ z in stripe u v q t,
          P.fb X (P.atStyle (z-(t+u)) a)*P.fb X (P.atStyle (z+shift q-(t+v)) b)) -
        P.charge X (v-u) (a,b) := by
  unfold Bf Palette.charge
  rw [momP_eq,momM_eq,momP_eq,momM_eq]
  congr 1
  apply sum_congr rfl
  intro q _
  congr 1
  unfold crossf stripe
  apply setIntegral_congr_fun measurableSet_Ioc
  intro z hz
  dsimp only
  have hz' : t+max u (v-shift q) < z ∧ z ≤ t+min u (v-shift q)+width := hz
  have h₁ := max_lt_iff.mp (show max u (v-shift q) < z-t by linarith)
  have h₂ := le_min_iff.mp (show z-t-width ≤ min u (v-shift q) by linarith)
  rw [profile_eq P X a (show z-(t+u)∈band from ⟨by linarith,by linarith⟩),
    profile_eq P X b (show z+shift q-(t+v)∈band from ⟨by linarith,by linarith⟩)]


private def echoKernel (g d : ℝ) := G d+exp (-g/2)*(G (d-g)+G (d+g))

private lemma echoKernel_even (g d : ℝ) : echoKernel g (-d)=echoKernel g d := by
  unfold echoKernel
  rw [G_even,show -d-g=-(d+g) by ring,show -d+g=-(d-g) by ring,G_even,G_even]
  ring

private def rectEcho (g u v : ℝ) (A B : Atom) :=
  rect (echoKernel g) (u+A.lo) (u+A.hi) (v+B.lo) (v+B.hi)

private lemma rectEcho_split (g u v : ℝ) (A B : Atom) :
    rectEcho g u v A B = rectPair u v A B +
      exp (-g/2)*(rectPair (u-g) v A B + rectPair (v-g) u B A) := by
  unfold rectEcho rectPair
  rw [rect_symm (v-g+B.lo) (v-g+B.hi) (u+A.lo) (u+A.hi)]
  have h₁ (a b : ℝ) : v+b-(u+a)-g=(v-g+b)-(u+a) := by ring
  have h₂ (a b : ℝ) : v+b-(u+a)+g=v+b-(u-g+a) := by ring
  simp only [rect,echoKernel,h₁,h₂]
  ring

private lemma rectEcho_symm (g u v : ℝ) (A B : Atom) :
    rectEcho g u v A B = rectEcho g v u B A := by
  rw [rectEcho_split,rectEcho_split]
  have h : rectPair u v A B=rectPair v u B A := rect_symm _ _ _ _
  rw [h]
  ring

private lemma plusMoment_bounds (A : Atom) : 0≤ plusMoment A.lo A.hi ∧ plusMoment A.lo A.hi≤4 := by
  have hex : exp (A.hi/2)≤2 := by
    have hd := half_le_logp ⟨2,Nat.prime_two⟩
    change (1:ℝ)/2 ≤ log 2 at hd
    calc
      _ ≤ exp (log 2) := exp_le_exp.mpr (by linarith [A.hiW,width_lt_half])
      _ = _ := exp_log (by norm_num)
  unfold plusMoment
  constructor
  · exact mul_nonneg (by norm_num) (sub_nonneg.mpr (exp_le_exp.mpr (by linarith [A.ord])))
  · linarith [exp_pos (A.lo/2)]

private lemma minusMoment_bounds (A : Atom) : 0≤ minusMoment A.lo A.hi ∧ minusMoment A.lo A.hi≤4 := by
  have hex := exp_le_one_iff.mpr (show -A.lo/2≤0 by linarith [A.lo0])
  unfold minusMoment
  constructor
  · exact mul_nonneg (by norm_num) (sub_nonneg.mpr (exp_le_exp.mpr (by linarith [A.ord])))
  · linarith [exp_pos (-A.hi/2)]

private lemma rectPair_diag (u : ℝ) (A B : Atom) : -32≤ rectPair u u A B := by
  have ha : 0≤ A.hi := A.lo0.trans A.ord
  have hb : 0≤ B.hi := B.lo0.trans B.ord
  have hp := primeRect_small (u+A.lo) (u+A.hi) (u+B.lo) (u+B.hi)
    (abs_le.mpr (by constructor <;> linarith [A.lo0,A.ord,A.hiW,B.lo0,B.ord,B.hiW]))
    (abs_le.mpr (by constructor <;> linarith [A.lo0,A.ord,A.hiW,B.lo0,B.ord,B.hiW]))
    (abs_le.mpr (by constructor <;> linarith [A.lo0,A.ord,A.hiW,B.lo0,B.ord,B.hiW]))
    (abs_le.mpr (by constructor <;> linarith [A.lo0,A.ord,A.hiW,B.lo0,B.ord,B.hiW]))
  rw [rectPair,show G=(fun z=>primePart z-smooth z) by rfl,rect_sub,hp,rect_smooth]
  simp only [sub_self,zero_div,exp_zero,neg_zero,one_mul,zero_sub]
  have h₁ := mul_le_mul (minusMoment_bounds A).2 (plusMoment_bounds B).2 (plusMoment_bounds B).1 (by norm_num : 0≤(4:ℝ))
  have h₂ := mul_le_mul (plusMoment_bounds A).2 (minusMoment_bounds B).2 (minusMoment_bounds B).1 (by norm_num : 0≤(4:ℝ))
  linarith

private lemma rectPair_echo_diag (u g : ℝ) (A B : Atom) (hg : width≤ g) :
    -32 ≤ exp (-g/2)*rectPair (u-g) u A B := by
  have hp : 0≤ rect primePart (u-g+A.lo) (u-g+A.hi) (u+B.lo) (u+B.hi) := by
    rw [primeRect _ _ _ _ (g+width) (by linarith [A.ord]) (by linarith [B.ord])
       (by linarith [A.hiW,B.lo0]) (by linarith [B.hiW,A.lo0])]
    exact sum_nonneg (fun n _=>mul_nonneg (nWeight_nonneg _) (overlap_nonneg _ _ _ _))
  have h₁ := mul_le_mul (minusMoment_bounds A).2 (plusMoment_bounds B).2 (plusMoment_bounds B).1 (by norm_num : 0≤(4:ℝ))
  have h₂ := mul_le_mul (plusMoment_bounds A).2 (minusMoment_bounds B).2 (minusMoment_bounds B).1 (by norm_num : 0≤(4:ℝ))
  have he : exp (-g/2)*exp (g/2)=1 := by rw [← exp_add,show -g/2+g/2=0 by ring,exp_zero]
  have hw : exp (-g/2)≤1 := exp_le_one_iff.mpr (by linarith [width_pos])
  have hw₂ := mul_le_mul hw hw (exp_pos _).le (by norm_num : 0≤(1:ℝ))
  norm_num at hw₂
  rw [rectPair,show G=(fun z=>primePart z-smooth z) by rfl,rect_sub,rect_smooth,
    show u-(u-g)=g by ring,mul_sub,mul_add,← mul_assoc,he,one_mul,← mul_assoc]
  have h₃ := mul_le_mul hw₂ h₂ (mul_nonneg (plusMoment_bounds A).1 (minusMoment_bounds B).1) (by norm_num : 0≤(1:ℝ))
  linarith [mul_nonneg (exp_pos (-g/2)).le hp, h₁]

private lemma rectEcho_diag (g u : ℝ) (A B : Atom) (hg : width≤ g) : -96≤ rectEcho g u u A B := by
  rw [rectEcho_split,mul_add]
  linarith [rectPair_diag u A B,rectPair_echo_diag u g A B hg,rectPair_echo_diag u g B A hg]

set_option maxHeartbeats 2000000 in
private lemma generalGrouped (hRH : AnalyticNumberTheory.RiemannZeta.RiemannHypothesisProp)
    (hζ : riemannZeta (1/2:ℂ) ≠ 0) :
    ∃ C : ℝ, 0< C ∧ ∀ (I E : Type) [Fintype I] [Fintype E] (x : I→ℝ)
      (b : E→I) (t a : E→ℝ) (U g : ℝ), 0≤ U →
      (∀ j, 0≤ x j ∧ x j≤ U) → (∀ j k, j≠k→100< |x j-x k|) →
      (∀ i, x (b i)≤ t i ∧ t i≤ x (b i)+width) →
      (∀ j, (∑ i,if b i=j then a i else 0)=0) → U+100< g →
      -(∑ i,∑ j,a i*a j*echoKernel g (t i-t j)) ≤
        C*(∑ j,(∑ i,if b i=j then |a i| else 0)^2) := by
  obtain ⟨C,hC,H⟩ := Conjectures.Bsd.ClosureHwGroupedEndpointKernelEcho hζ
    (fun ρ hρ=>hRH ρ hρ.1 hρ.2.1 hρ.2.2)
  refine ⟨C,hC,?_⟩
  intro I E _ _ x b t a U g hU hx hsep ht hbal hg
  let eI := Fintype.equivFin I
  let eE := Fintype.equivFin E
  let xx := x∘eI.symm
  let bb := eI∘b∘eE.symm
  let tt := t∘eE.symm
  let aa := a∘eE.symm
  have hsep' (j k : Fin (Fintype.card I)) (hjk : j≠k) : 100< |xx j-xx k| :=
    hsep _ _ (fun h=>hjk (eI.symm.injective h))
  have ht' (i : Fin (Fintype.card E)) : xx (bb i)≤ tt i ∧ tt i≤ xx (bb i)+1/10 := by
    simpa only [xx,bb,tt,Function.comp_apply,Equiv.symm_apply_apply,width] using ht (eE.symm i)
  have hbal' (j : Fin (Fintype.card I)) : (∑ i, if bb i=j then aa i else 0)=0 := by
    calc
      _ = ∑ i : Fin (Fintype.card E), if b (eE.symm i)=eI.symm j then a (eE.symm i) else 0 := by
        apply sum_congr rfl
        intro i _
        simp only [bb,aa,Function.comp_apply,Equiv.apply_eq_iff_eq_symm_apply]
      _ = ∑ i : E, if b i=eI.symm j then a i else 0 := eE.symm.sum_comp (fun i=>if b i=eI.symm j then a i else 0)
      _ = 0 := hbal (eI.symm j)
  have hh := H _ _ xx bb tt aa U g hU (fun i=>hx (eI.symm i)) hsep' ht' hbal' hg
  dsimp only at hh
  have hG : (fun d : ℝ => primePart d -
      4*(exp (|d|/2)+exp (-(|d|/2))-2))=G := by
    funext d
    have h : 4*(exp (|d|/2)+exp (-(|d|/2))-2)=smooth d := by simpa only [smooth,neg_div] using smooth_abs d
    exact congrArg (primePart d-·) h
  change -(∑ i,∑ j,aa i*aa j*( (primePart (tt i-tt j)-
      4*(exp (|tt i-tt j|/2)+exp (-(|tt i-tt j|/2))-2))+
      exp (-g/2)*((primePart (tt i-tt j-g)-
      4*(exp (|tt i-tt j-g|/2)+exp (-(|tt i-tt j-g|/2))-2))+
      (primePart (tt i-tt j+g)-
      4*(exp (|tt i-tt j+g|/2)+exp (-(|tt i-tt j+g|/2))-2))))) ≤ _ at hh
  simp only [show ∀ d : ℝ, primePart d-4*(exp (|d|/2)+exp (-(|d|/2))-2)=G d from fun d=>congrFun hG d] at hh
  change -(∑ i,∑ j,aa i*aa j*echoKernel g (tt i-tt j)) ≤ _ at hh
  have hl : (∑ i,∑ j,aa i*aa j*echoKernel g (tt i-tt j)) =
      ∑ i,∑ j,a i*a j*echoKernel g (t i-t j) := by
    calc
      _ = ∑ i : Fin (Fintype.card E),∑ j : E,a (eE.symm i)*a j*echoKernel g (t (eE.symm i)-t j) := by
        apply sum_congr rfl
        intro i _
        exact eE.symm.sum_comp (fun j=>a (eE.symm i)*a j*echoKernel g (t (eE.symm i)-t j))
      _ = _ := eE.symm.sum_comp (fun i=>∑ j,a i*a j*echoKernel g (t i-t j))
  have hr : (∑ j,(∑ i,if bb i=j then |aa i| else 0)^2) =
      ∑ j,(∑ i,if b i=j then |a i| else 0)^2 := by
    calc
      _ = ∑ j : Fin (Fintype.card I),(∑ i : E,if b i=eI.symm j then |a i| else 0)^2 := by
        apply sum_congr rfl
        intro j _
        congr 1
        calc
          _ = ∑ i : Fin (Fintype.card E),if b (eE.symm i)=eI.symm j then |a (eE.symm i)| else 0 := by
            apply sum_congr rfl
            intro i _
            simp only [bb,aa,Function.comp_apply,Equiv.apply_eq_iff_eq_symm_apply]
          _ = _ := eE.symm.sum_comp (fun i=>if b i=eI.symm j then |a i| else 0)
      _ = _ := eI.symm.sum_comp (fun j=>(∑ i,if b i=j then |a i| else 0)^2)
  rw [← hl,← hr]
  exact hh


private def eTime {I J : Type} (x : I→ℝ) (A : I→J→Atom) (e : I×J×Bool) :=
  x e.1 + if e.2.2 then (A e.1 e.2.1).hi else (A e.1 e.2.1).lo

private def eMass {I J : Type} (m : I→ℝ) (A : I→J→Atom) (e : I×J×Bool) :=
  if e.2.2 then -(m e.1*(A e.1 e.2.1).c) else m e.1*(A e.1 e.2.1).c

private lemma eTime_mem {I J : Type} (x : I→ℝ) (A : I→J→Atom) (e : I×J×Bool) :
    x e.1≤ eTime x A e ∧ eTime x A e≤ x e.1+width := by
  unfold eTime
  split_ifs <;> constructor <;> linarith [(A e.1 e.2.1).lo0,(A e.1 e.2.1).ord,(A e.1 e.2.1).hiW]

private lemma eMass_zero {I J : Type} [Fintype I] [Fintype J] (m : I→ℝ) (A : I→J→Atom) (i : I) :
    (∑ e : I×J×Bool, if e.1=i then eMass m A e else 0)=0 := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,eMass,Prod.fst,Prod.snd,Bool.false_eq_true,
    ite_false,ite_true]
  apply sum_eq_zero
  intro j _
  apply sum_eq_zero
  intro k _
  by_cases h : j=i <;> simp [h]

private lemma eMass_l1 {I J : Type} [Fintype I] [Fintype J] (m : I→ℝ) (A : I→J→Atom)
    (hm : ∀ i,0≤ m i) (i : I) :
    (∑ e : I×J×Bool, if e.1=i then |eMass m A e| else 0) = 2*m i*(∑ j,(A i j).c) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,eMass,Prod.fst,Prod.snd,Bool.false_eq_true,
    ite_false,ite_true,abs_neg]
  rw [sum_eq_single i]
  · simp only [if_true,abs_of_nonneg (mul_nonneg (hm _) (Atom.c0 _))]
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  · intro j _ hji
    simp [hji]
  · simp

private lemma four_endpoints {I J : Type} (x m : I→ℝ) (A : I→J→Atom) (g : ℝ)
    (i j : I) (k l : J) :
    -(∑ ε : Bool,∑ δ : Bool,eMass m A (i,k,ε)*eMass m A (j,l,δ)*
        echoKernel g (eTime x A (i,k,ε)-eTime x A (j,l,δ))) =
      m i*m j*((A i k).c*(A j l).c)*rectEcho g (x i) (x j) (A i k) (A j l) := by
  simp only [Fintype.sum_bool,eMass,eTime,Prod.fst,Prod.snd,Bool.false_eq_true,ite_false,ite_true,rectEcho,rect]
  have he (a b : ℝ) : echoKernel g (a-b)=echoKernel g (b-a) := by rw [show a-b=-(b-a) by ring,echoKernel_even]
  rw [he (x i+(A i k).lo) (x j+(A j l).lo),he (x i+(A i k).hi) (x j+(A j l).lo),
    he (x i+(A i k).lo) (x j+(A j l).hi),he (x i+(A i k).hi) (x j+(A j l).hi)]
  ring

private def rectSum {I J : Type} [Fintype J] (x m : I→ℝ) (A : I→J→Atom) (g : ℝ) (i j : I) :=
  m i*m j*(∑ k,∑ l,(A i k).c*(A j l).c*rectEcho g (x i) (x j) (A i k) (A j l))

private lemma rectSum_eq {I J : Type} [Fintype I] [Fintype J] (x m : I→ℝ) (A : I→J→Atom) (g : ℝ) :
    -(∑ e : I×J×Bool,∑ f : I×J×Bool,eMass m A e*eMass m A f*echoKernel g (eTime x A e-eTime x A f)) =
      ∑ i,∑ j,rectSum x m A g i j := by
  have he :
      (∑ e : I×J×Bool,∑ f : I×J×Bool,eMass m A e*eMass m A f*echoKernel g (eTime x A e-eTime x A f)) =
      ∑ i : I,∑ j : I,∑ k : J,∑ l : J,∑ ε : Bool,∑ δ : Bool,eMass m A (i,k,ε)*eMass m A (j,l,δ)*
        echoKernel g (eTime x A (i,k,ε)-eTime x A (j,l,δ)) := by
    simp only [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    simp_rw [sum_comm (s:= (univ : Finset Bool)) (t:= (univ : Finset I))]
    rw [sum_comm (s:= (univ : Finset J)) (t:= (univ : Finset I))]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    rw [sum_comm (s:= (univ : Finset Bool)) (t:= (univ : Finset J))]
  rw [he]
  simp only [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold rectSum
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  simpa only [← sum_neg_distrib,mul_assoc] using four_endpoints x m A g i j k l

private lemma rectSum_diag {I J : Type} [Fintype J] (x m : I→ℝ) (A : I→J→Atom)
    (g R : ℝ) (hm : ∀ i,0≤ m i) (hR : 0≤ R) (hA : ∀ i, (∑ j,(A i j).c)≤ R) (hg : width≤ g) (i : I) :
    -(96*R^2*m i^2)≤ rectSum x m A g i i := by
  have h : (∑ k,∑ l,-(96*((A i k).c*(A i l).c))) ≤
      ∑ k,∑ l,(A i k).c*(A i l).c*rectEcho g (x i) (x i) (A i k) (A i l) := by
    apply sum_le_sum
    intro k _
    apply sum_le_sum
    intro l _
    have hh := mul_le_mul_of_nonneg_left (rectEcho_diag g (x i) (A i k) (A i l) hg)
      (mul_nonneg (A i k).c0 (A i l).c0)
    linarith only [hh]
  have hsum : (∑ k,∑ l,-(96*((A i k).c*(A i l).c))) =
      -(96*(∑ k,(A i k).c)^2) := by
    simp only [sum_neg_distrib,← mul_sum,← sum_mul,pow_two]
  rw [hsum] at h
  have hq := mul_le_mul (hA i) (hA i) (sum_nonneg (fun k _=>(A i k).c0)) hR
  unfold rectSum
  have hh := mul_le_mul_of_nonneg_left h (mul_nonneg (hm i) (hm i))
  have hhh := mul_le_mul_of_nonneg_left hq (show 0≤96*m i*m i by positivity [hm i])
  nlinarith only [hh,hhh]

private lemma rectSum_bound {I J : Type} [Fintype I] [Fintype J]
    (C : ℝ) (hC : 0< C)
    (H : ∀ (I E : Type) [Fintype I] [Fintype E] (x : I→ℝ)
      (b : E→I) (t a : E→ℝ) (U g : ℝ), 0≤ U →
      (∀ j, 0≤ x j ∧ x j≤ U) → (∀ j k, j≠k→100< |x j-x k|) →
      (∀ i, x (b i)≤ t i ∧ t i≤ x (b i)+width) →
      (∀ j, (∑ i,if b i=j then a i else 0)=0) → U+100< g →
      -(∑ i,∑ j,a i*a j*echoKernel g (t i-t j)) ≤ C*(∑ j,(∑ i,if b i=j then |a i| else 0)^2))
    (x m : I→ℝ) (A : I→J→Atom) (U g R : ℝ) (hU : 0≤ U)
    (hx : ∀ i,0≤ x i ∧ x i≤ U) (hsep : ∀ i j, i≠j→100< |x i-x j|)
    (hm : ∀ i,0≤ m i) (hR : 0≤ R) (hA : ∀ i,(∑ j,(A i j).c)≤ R) (hg : U+100< g) :
    (∑ i,∑ j,if i=j then 0 else rectSum x m A g i j) ≤
      (4*C+96)*R^2*(∑ i,m i^2) := by
  have hh := H I (I×J×Bool) x Prod.fst (eTime x A) (eMass m A) U g hU hx hsep
    (eTime_mem x A) (eMass_zero m A) hg
  rw [rectSum_eq] at hh
  simp_rw [eMass_l1 m A hm] at hh
  have hterm : (∑ i,(2*m i*(∑ j,(A i j).c))^2) ≤ 4*R^2*(∑ i,m i^2) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have h₁ := mul_le_mul (hA i) (hA i) (sum_nonneg (fun k _=>(A i k).c0)) hR
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0≤4*m i*m i by positivity [hm i])
    nlinarith only [h₂]
  have htotal := hh.trans (mul_le_mul_of_nonneg_left hterm hC.le)
  have hdiag : -(96*R^2*(∑ i,m i^2)) ≤ ∑ i,rectSum x m A g i i := by
    rw [mul_sum,← sum_neg_distrib]
    exact sum_le_sum (fun i _=>rectSum_diag x m A g R hm hR hA (by linarith [width_lt_half]) i)
  have hoff : (∑ i,∑ j,if i=j then 0 else rectSum x m A g i j) =
      (∑ i,∑ j,rectSum x m A g i j)-(∑ i,rectSum x m A g i i) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_erase_add _ _ (mem_univ i)]
    rw [← sum_erase_add _ _ (mem_univ i)]
    simp only [ite_true,add_zero,add_sub_cancel_right]
    apply sum_congr rfl
    intro j hj
    have h := (mem_erase.mp hj).1
    rw [if_neg (Ne.symm h)]
  rw [hoff]
  linarith only [htotal,hdiag]


private def Rsum {J : Type} [Fintype J] (u v : ℝ) (A B : J→Atom) :=
  ∑ k,∑ l,(A k).c*(B l).c*rectPair u v (A k) (B l)

private lemma echo_sum_eq {J : Type} [Fintype J] (u v g : ℝ) (A B : J→Atom) :
    (∑ k,∑ l,(A k).c*(B l).c*rectEcho g u v (A k) (B l)) =
      Rsum u v A B+exp (-g/2)*(Rsum (u-g) v A B+Rsum (v-g) u B A) := by
  calc
    _ = ∑ k,∑ l,((A k).c*(B l).c*rectPair u v (A k) (B l)+
       exp (-g/2)*((A k).c*(B l).c*rectPair (u-g) v (A k) (B l)+
         (A k).c*(B l).c*rectPair (v-g) u (B l) (A k))) := by
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro l _
      rw [rectEcho_split]
      ring
    _ = _ := by
      have hswap : (∑ k,∑ l,(A k).c*(B l).c*rectPair (v-g) u (B l) (A k)) = Rsum (v-g) u B A := by
        unfold Rsum
        rw [sum_comm]
        apply sum_congr rfl
        intro l _
        apply sum_congr rfl
        intro k _
        ring
      calc
        _ = Rsum u v A B+exp (-g/2)*((∑ k,∑ l,(A k).c*(B l).c*rectPair (u-g) v (A k) (B l))+
            ∑ k,∑ l,(A k).c*(B l).c*rectPair (v-g) u (B l) (A k)) := by
          unfold Rsum
          simp_rw [sum_add_distrib,← mul_sum]
          simp_rw [sum_add_distrib]
        _ = _ := by rw [hswap]; rfl

private def Ef (S : Set Nat.Primes) (t g u v : ℝ) (f h : ℝ→ℝ) :=
  Bf S t u v f h+exp (-g/2)*(Bf S t (u-g) v f h+Bf S t (v-g) u h f)

private lemma Ef_mixture_le {J : Type} [Fintype J] (S : Set Nat.Primes) (t g u v : ℝ) (A B : J→Atom)
    (hd : width≤ v-u) (hd₁ : width≤ v-(u-g)) (hd₂ : width≤ u-(v-g)) :
    Ef S t g u v (mixture A) (mixture B) ≤ ∑ k,∑ l,(A k).c*(B l).c*rectEcho g u v (A k) (B l) := by
  unfold Ef
  rw [echo_sum_eq]
  have h₁ : Bf S t u v (mixture A) (mixture B) ≤ Rsum u v A B := Bf_mixture_le S A B t u v hd
  have h₂ : Bf S t (u-g) v (mixture A) (mixture B) ≤ Rsum (u-g) v A B := Bf_mixture_le S A B t (u-g) v hd₁
  have h₃ : Bf S t (v-g) u (mixture B) (mixture A) ≤ Rsum (v-g) u B A := Bf_mixture_le S B A t (v-g) u hd₂
  have hh := mul_le_mul_of_nonneg_left (show Bf S t (u-g) v (mixture A) (mixture B)+
      Bf S t (v-g) u (mixture B) (mixture A)≤ Rsum (u-g) v A B+Rsum (v-g) u B A by linarith)
      (exp_pos (-g/2)).le
  linarith only [h₁,hh]

private lemma rectSum_symm {I J : Type} [Fintype J] (x m : I→ℝ) (A : I→J→Atom) (g : ℝ) (i j : I) :
    rectSum x m A g i j = rectSum x m A g j i := by
  unfold rectSum
  rw [mul_comm (m i) (m j)]
  apply congrArg (fun z=>m j*m i*z)
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro k _
  rw [mul_comm (A i k).c (A j l).c,rectEcho_symm]

private lemma off_eq_subtype {K : Type} (s : Finset K) (m : K→ℝ) (F : K→K→ℝ) :
    off s m F = ∑ i : s,∑ j : s,if i=j then 0 else m i*m j*F i j := by
  have hs : s.offDiag=(s×ˢs).filter (fun z=>z.1≠z.2) := by
    ext p
    simp only [mem_offDiag,mem_filter,mem_product,and_assoc]
  rw [off,hs,sum_filter,sum_product,← sum_attach,attach_eq_univ]
  apply sum_congr rfl
  intro i _
  rw [← sum_attach,attach_eq_univ]
  apply sum_congr rfl
  intro j _
  by_cases hh : i=j
  · subst j
    simp
  · have hne : (i:K)≠(j:K) := fun eq=>hh (Subtype.ext eq)
    simp [hh,hne]

private lemma Ef_tendsto (S : Set Nat.Primes) (P : Palette) (X : ℝ) (a b : Style) (t g u v : ℝ) :
    Tendsto (fun M=>Ef S t g u v (mixture (qAtoms P X a M)) (mixture (qAtoms P X b M))) atTop
      (𝓝 (Ef S t g u v (trueProfile P X a) (trueProfile P X b))) := by
  unfold Ef
  exact (Bf_tendsto S P X a b t u v).add
    (tendsto_const_nhds.mul ((Bf_tendsto S P X a b t (u-g) v).add
      (Bf_tendsto S P X b a t (v-g) u)))

private lemma finite_bound {I : Type} [Fintype I]
    (C : ℝ) (hC : 0< C)
    (H : ∀ (I E : Type) [Fintype I] [Fintype E] (x : I→ℝ)
      (b : E→I) (t a : E→ℝ) (U g : ℝ), 0≤ U →
      (∀ j, 0≤ x j ∧ x j≤ U) → (∀ j k, j≠k→100< |x j-x k|) →
      (∀ i, x (b i)≤ t i ∧ t i≤ x (b i)+width) →
      (∀ j, (∑ i,if b i=j then a i else 0)=0) → U+100< g →
      -(∑ i,∑ j,a i*a j*echoKernel g (t i-t j)) ≤ C*(∑ j,(∑ i,if b i=j then |a i| else 0)^2))
    (S : Set Nat.Primes) (P : Palette) (X U g t : ℝ) (x m : I→ℝ) (a : I→Style)
    (hU : 0≤ U) (hx : ∀ i,0≤ x i ∧ x i≤ U)
    (hsep : ∀ i j, i≠j→100< |x i-x j|) (hm : ∀ i,0≤ m i)
    (hg : U+100< g) (M : ℕ) :
    (∑ i,∑ j,if i=j then 0 else m i*m j*
      (if x i< x j then Ef S t g (x i) (x j) (mixture (qAtoms P X (a i) M)) (mixture (qAtoms P X (a j) M))
       else Ef S t g (x j) (x i) (mixture (qAtoms P X (a j) M)) (mixture (qAtoms P X (a i) M)))) ≤
      (4*C+96)*(3*bank X)^2*(∑ i,m i^2) := by
  let A := fun i=>qAtoms P X (a i) M
  have hb := rectSum_bound C hC H x m A U g (3*bank X) hU hx hsep hm
    (mul_nonneg (by norm_num) (bank_nonneg X)) (fun i=>qCoeff P X (a i) M) hg
  refine le_trans ?_ hb
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases hij : i=j
  · simp [hij]
  · simp only [if_neg hij]
    by_cases hj : x i< x j
    · rw [if_pos hj]
      have hs := hsep i j hij
      rw [abs_of_neg (sub_neg.mpr hj)] at hs
      have h := Ef_mixture_le S t g (x i) (x j) (A i) (A j)
        (by linarith [width_lt_half]) (by linarith [width_lt_half,(hx i).1,(hx i).2,(hx j).1,(hx j).2])
        (by linarith [width_lt_half,(hx i).1,(hx i).2,(hx j).1,(hx j).2])
      exact mul_le_mul_of_nonneg_left h (mul_nonneg (hm i) (hm j))
    · rw [if_neg hj,rectSum_symm x m A g i j,mul_comm (m i) (m j)]
      have hs := hsep i j hij
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hj))] at hs
      have h := Ef_mixture_le S t g (x j) (x i) (A j) (A i)
        (by linarith [width_lt_half]) (by linarith [width_lt_half,(hx i).1,(hx i).2,(hx j).1,(hx j).2])
        (by linarith [width_lt_half,(hx i).1,(hx i).2,(hx j).1,(hx j).2])
      exact mul_le_mul_of_nonneg_left h (mul_nonneg (hm j) (hm i))

private lemma main_bound {I : Type} [Fintype I]
    (C : ℝ) (hC : 0< C)
    (H : ∀ (I E : Type) [Fintype I] [Fintype E] (x : I→ℝ)
      (b : E→I) (t a : E→ℝ) (U g : ℝ), 0≤ U →
      (∀ j, 0≤ x j ∧ x j≤ U) → (∀ j k, j≠k→100< |x j-x k|) →
      (∀ i, x (b i)≤ t i ∧ t i≤ x (b i)+width) →
      (∀ j, (∑ i,if b i=j then a i else 0)=0) → U+100< g →
      -(∑ i,∑ j,a i*a j*echoKernel g (t i-t j)) ≤ C*(∑ j,(∑ i,if b i=j then |a i| else 0)^2))
    (S : Set Nat.Primes) (P : Palette) (X U g t : ℝ) (x m : I→ℝ) (a : I→Style)
    (hU : 0≤ U) (hx : ∀ i,0≤ x i ∧ x i≤ U)
    (hsep : ∀ i j, i≠j→100< |x i-x j|) (hm : ∀ i,0≤ m i)
    (hg : U+100< g) :
    (∑ i,∑ j,if i=j then 0 else m i*m j*
      (if x i< x j then Ef S t g (x i) (x j) (trueProfile P X (a i)) (trueProfile P X (a j))
       else Ef S t g (x j) (x i) (trueProfile P X (a j)) (trueProfile P X (a i)))) ≤
      (4*C+96)*(3*bank X)^2*(∑ i,m i^2) := by
  apply le_of_tendsto' (x:=atTop) (f:=fun M : ℕ=>∑ i,∑ j,if i=j then 0 else m i*m j*
      (if x i< x j then Ef S t g (x i) (x j) (mixture (qAtoms P X (a i) M)) (mixture (qAtoms P X (a j) M))
       else Ef S t g (x j) (x i) (mixture (qAtoms P X (a j) M)) (mixture (qAtoms P X (a i) M))))
  · refine tendsto_finsetSum _ (fun i _=>tendsto_finsetSum _ (fun j _=>?_))
    by_cases hij : i=j
    · simp only [hij,ite_true]
      exact tendsto_const_nhds
    · simp only [if_neg hij]
      apply tendsto_const_nhds.mul
      by_cases hj : x i< x j
      · simp only [if_pos hj]
        exact Ef_tendsto S P X (a i) (a j) t g (x i) (x j)
      · simp only [if_neg hj]
        exact Ef_tendsto S P X (a j) (a i) t g (x j) (x i)
  · exact fun M=>finite_bound C hC H S P X U g t x m a hU hx hsep hm hg M

end
end SignedBankAux

open SignedBankAux
open Finset MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open scoped Classical

theorem Conjectures.Bsd.ClosureHwSignedBankEcho : ∀ (hRH : AnalyticNumberTheory.RiemannZeta.RiemannHypothesisProp)
  (hζ : riemannZeta (1/2 : ℂ) ≠ 0),
  ∃ C : ℝ, 0 < C ∧
    ∀ (S : Set Nat.Primes) (P : Conjectures.Bsd.SeedTests.Window.Palette) (X U g : ℝ)
      (N : ℕ) (s : Finset (Fin N)) (x m : Fin N → ℝ)
      (a : Fin N → Conjectures.Bsd.SeedTests.Window.Style) (t : ℝ),
      0 ≤ X → 0 ≤ U → U + 100 < g →
      (∀ i ∈ s, x i ∈ Set.Icc 0 U) → Conjectures.Bsd.SeedTests.Window.Spaced s x →
      (∀ i ∈ s, 0 < m i) →
      let B : ℝ → ℝ → Conjectures.Bsd.SeedTests.Window.Two → ℝ := fun u v b =>
        Finset.sum (Conjectures.Bsd.SeedTests.Window.patch S (v-u)) (fun q =>
          Conjectures.Bsd.SeedTests.Window.weight q * MeasureTheory.integral
            (MeasureTheory.volume.restrict (Conjectures.Bsd.SeedTests.Window.stripe u v q t))
            (fun z : ℝ => P.fb X (P.atStyle (z-(t+u)) b.1) *
              P.fb X (P.atStyle (z+Conjectures.Bsd.SeedTests.Window.shift q-(t+v)) b.2))) -
          P.charge X (v-u) b
      let E : ℝ → ℝ → Conjectures.Bsd.SeedTests.Window.Two → ℝ := fun u v b =>
        B u v b + Real.exp (-g/2) * (B (u-g) v b + B (v-g) u b.swap)
      Conjectures.Bsd.SeedTests.Window.off s m (fun i j =>
        if x i < x j then E (x i) (x j) (a i, a j)
        else E (x j) (x i) (a j, a i)) ≤
        C * (Conjectures.Bsd.SeedTests.Window.bank X)^2 * Finset.sum s (fun i => m i ^ 2) := by
  intro hRH hζ
  obtain ⟨C,hC,H⟩ := generalGrouped hRH hζ
  refine ⟨9*(4*C+96), by positivity,?_⟩
  intro S P X U g N s x m a t hX hU hg hx hsep hm
  dsimp only
  rw [off_eq_subtype]
  have hh := main_bound C hC H S P X U g t
    (fun i : s=>x i.val) (fun i : s=>m i.val) (fun i : s=>a i.val) hU
    (fun i=>hx i.val i.property)
    (fun i j hij=>hsep i.val i.property j.val j.property (fun eq=>hij (Subtype.ext eq)))
    (fun i=>(hm i.val i.property).le) hg
  simp only [Ef,Bf_eq] at hh
  have hsum : (∑ i : s,m i.val^2) = ∑ i ∈ s,m i^2 := by
    rw [← attach_eq_univ]
    exact Finset.sum_attach s (fun i=>m i^2)
  rw [hsum] at hh
  have hconst : (4*C+96)*(3*bank X)^2*(∑ i ∈ s,m i^2)=
      (9*(4*C+96))*(bank X)^2*(∑ i ∈ s,m i^2) := by ring
  rw [hconst] at hh
  -- The two sorted echoes are exactly the original scalar profile.
  convert hh using 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases hij : i=j
  · simp [hij]
  · simp only [if_neg hij,Prod.swap,Prod.fst,Prod.snd]
