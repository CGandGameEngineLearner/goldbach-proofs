import Conjectures.Bsd.ClosureHwCelllongZero.Proof.S0

-- OneBank
section
open Conjectures.Bsd.SeedTests.Window
namespace ShortPhase.DirectBank
open Finset MeasureTheory Real
open scoped Classical
noncomputable section




/-- Tile partition proof following the approach in openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/RankCircuits/Assembly/Tiles.lean (Apache-2.0). -/
theorem tile : ∀ (P : Conjectures.Bsd.SeedTests.Window.Palette) (a x : ℝ), x ∈ Conjectures.Bsd.SeedTests.Window.band → ∃! i : Fin (P.n + 1), max ((i.val : ℝ) * P.period - P.wrap a) 0 < x ∧ x ≤ min ((i.val : ℝ) * P.period - P.wrap a + P.period) Conjectures.Bsd.SeedTests.Window.width ∧ P.wrap (x + a) = x - ((i.val : ℝ) * P.period - P.wrap a) := by

  intro P a x hx
  have hx' : 0 < x ∧ x ≤ width := hx
  have hp := P.period_pos
  have hmem (z : ℝ) : P.wrap z ∈ Set.Ioc 0 P.period := by
    simpa [Palette.wrap] using toIocMod_mem_Ioc hp 0 z
  have hwidth : (P.n : ℝ) * P.period = width := by
    unfold Palette.period
    have hn : (P.n : ℝ) ≠ 0 := by exact_mod_cast P.np.ne'
    field_simp
  let y := x + P.wrap a
  let j : ℤ := toIocDiv hp 0 y
  have hd : P.wrap y + (j : ℝ) * P.period = y :=
    toIocMod_add_toIocDiv_mul hp 0 y
  have hypos : 0 < y := by dsimp [y]; linarith [hx'.1, (hmem a).1]
  have hytop : y ≤ ((P.n : ℝ) + 1) * P.period := by
    calc
      y ≤ width + P.period := add_le_add hx'.2 (hmem a).2
      _ = _ := by rw [← hwidth]; ring
  have hj0 : 0 ≤ j := by
    by_contra hn
    have hj : j ≤ -1 := by omega
    have hj' : (j : ℝ) ≤ -1 := by exact_mod_cast hj
    have hh := mul_le_mul_of_nonneg_right hj' hp.le
    linarith only [hd, hypos, (hmem y).2, hh]
  have hjtop : j ≤ (P.n : ℤ) := by
    by_contra hn
    have hj : (P.n : ℤ) + 1 ≤ j := by omega
    have hj' : (P.n : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj
    have hh := mul_le_mul_of_nonneg_right hj' hp.le
    linarith only [hd, hytop, (hmem y).1, hh]
  let i : Fin (P.n + 1) := ⟨j.toNat, by omega⟩
  have hi : (i.val : ℝ) = (j : ℝ) := by
    change (j.toNat : ℝ) = (j : ℝ)
    exact_mod_cast Int.toNat_of_nonneg hj0
  let m : ℤ := toIocDiv hp 0 a
  have ha : P.wrap a + (m : ℝ) * P.period = a :=
    toIocMod_add_toIocDiv_mul hp 0 a
  have hw : P.wrap (x + a) = P.wrap y := by
    rw [show x + a = y + (m : ℝ) * P.period by dsimp [y]; linarith only [ha]]
    exact toIocMod_add_intCast_mul hp 0 y m
  have hAffine : P.wrap (x + a) = x - ((i.val : ℝ) * P.period - P.wrap a) := by
    rw [hw, hi]
    dsimp [y] at hd
    linarith only [hd]
  refine ⟨i, ⟨max_lt_iff.mpr ⟨?_, hx'.1⟩, le_min ?_ hx'.2, hAffine⟩, ?_⟩
  · rw [hi]
    dsimp [y] at hd
    linarith only [hd, (hmem y).1]
  · rw [hi]
    dsimp [y] at hd
    linarith only [hd, (hmem y).2]
  · intro k hk
    apply Fin.ext
    have he : (k.val : ℝ) * P.period = (i.val : ℝ) * P.period := by
      linarith only [hk.2.2, hAffine]
    have he' := mul_right_cancel₀ hp.ne' he
    exact_mod_cast he'
private lemma wrap_wrap (P : Palette) (x : ℝ) : P.wrap (P.wrap x) = P.wrap x :=
  (toIocMod_eq_self _).mpr (by simpa using P.wrap_mem x)
private def powMul (a : ℂ) (f : ℕ → ℂ) (n : ℕ) := if n = 0 then 0 else (n:ℂ)^a * f n
private def logWeightedSum (f : ℕ → ℂ) (x : ℝ) :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, f n * (log (x/(n:ℝ)) : ℂ)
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
def G (s : ℝ) : ℝ := primePart s - smooth s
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
  rw [ite_eq_right]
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
  rw [ite_eq_left hz]
  unfold Palette.fb Palette.f Palette.b Palette.z Palette.atStyle amp
  dsimp only
  rw [wrap_wrap P]
  have hh : exp (-P.wrap (z+a.1)/2)=exp (-P.wrap (z+a.1))*exp (P.wrap (z+a.1)/2) := by
    rw [← exp_add]; congr 1; ring
  rw [hh]
  ring
def tileBase (P : Palette) (a : Style) (i : Fin (P.n+1)) :=
  (i.val:ℝ)*P.period-P.wrap a.1
def tileLo (P : Palette) (a : Style) (i : Fin (P.n+1)) :=
  max (tileBase P a i) 0
def tileHi (P : Palette) (a : Style) (i : Fin (P.n+1)) :=
  min (tileBase P a i+P.period) width
private lemma width_period (P : Palette) : (P.n:ℝ)*P.period=width := by
  unfold Palette.period
  have hn : (P.n:ℝ) ≠ 0 := by exact_mod_cast P.np.ne'
  field_simp
lemma tile_order (P : Palette) (a : Style) (i : Fin (P.n+1)) :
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
  obtain ⟨i,hi,_⟩ := tile P a.1 z hz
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
        rw [ite_eq_left (show z∈Set.Ioc (qAtoms P X a M none).lo (qAtoms P X a M none).hi from hz)]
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
        · rw [ite_eq_left hj,Atom.eval,ite_eq_left (he'.mpr hj)]
          rfl
        · rw [ite_eq_right hj,Atom.eval,ite_eq_right (fun hc=>hj (he'.mp hc)),mul_zero]
      · intro k _ hki
        apply sum_eq_zero
        intro j _
        unfold Atom.eval
        apply ite_eq_right
        intro hk
        exact hki (hu k ((prefix_mem P a M k j z).mp hk).1)
      · simp
    rw [hsum]
    have hb := mesh_count M (mesh P M) h (mesh_pos P M) hh hc
    unfold trueProfile
    rw [ite_eq_left hz]
    have h₁ := mul_le_mul_of_nonneg_left hb.1 (amp_nonneg P X)
    have h₂ := mul_le_mul_of_nonneg_left hb.2 (amp_nonneg P X)
    dsimp [h] at h₁ h₂
    constructor <;> nlinarith only [h₁,h₂]
  · rw [mixture_zero _ hz,trueProfile,ite_eq_right hz]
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
  let : IsFiniteMeasure (volume.restrict band) := by unfold band; infer_instance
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
private def asBand (A : Atom) : EchoTriangle.Band := ⟨A.lo,A.hi,A.lo0,A.hiW,A.ord⟩
private def asAtom (A : EchoTriangle.Band) : Atom := ⟨A.l,A.r,0,A.hl,A.h,A.hr,le_rfl⟩
private lemma translate (A B : Atom) (u v : ℝ) :
    rectPair u v A B = EchoTriangle.rect G (asBand A) (asBand B) (v-u) := by
  unfold rectPair rect EchoTriangle.rect asBand
  dsimp
  ring_nf
private lemma pair_upper {C : ℝ} (hc : 0 ≤ C) (H : EchoTriangle.Grouped G C)
    (A B : Atom) (u v : ℝ) (hd : 100 < v-u) :
    rectPair u v A B ≤ 2*(4*C+96) + (exp (101/2)+3)*32 := by
  rw [translate]
  apply EchoTriangle.uniform_rect hc G_even H _ _ _ _ _ hd
  · intro E
    have h := rectPair_diag 0 (asAtom E) (asAtom E)
    rw [translate,sub_zero] at h
    exact h
  · intro E F s hs
    have h := rectPair_echo_diag 0 s (asAtom E) (asAtom F) (by linarith [width_lt_half])
    rw [translate,show (0:ℝ)-(0-s)=s by ring] at h
    exact h
open FlipBank Filter
theorem pair {C : ℝ} (hc : 0 ≤ C) (H : EchoTriangle.Grouped G C)
    (S : Set Nat.Primes) (P : Palette) (X u v t : ℝ) (a : Two) (hd : 100 < v-u) :
    bankPair S P X u v t a ≤ (3*bank X)^2 * (2*(4*C+96) + (exp (101/2)+3)*32) := by
  have lim := Bf_tendsto S P X a.1 a.2 t u v
  rw [Bf_eq] at lim
  apply le_of_tendsto lim
  filter_upwards with M
  let A := qAtoms P X a.1 M
  let B := qAtoms P X a.2 M
  let L := 2*(4*C+96) + (exp (101/2)+3)*32
  apply le_trans (Bf_mixture_le S A B t u v (by linarith [width_lt_half]))
  have ha := qCoeff P X a.1 M
  have hb := qCoeff P X a.2 M
  calc
    _ ≤ ∑ j, ∑ k, (A j).c * (B k).c * L := by
      exact sum_le_sum fun j _ => sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (pair_upper hc H _ _ u v hd)
          (mul_nonneg (A j).c0 (B k).c0)
    _ = ((∑ j, (A j).c) * (∑ k, (B k).c)) * L := by
      simp only [sum_mul, mul_sum]
      exact sum_comm
    _ ≤ _ := by
      rw [sq]
      apply mul_le_mul_of_nonneg_right _ (by unfold L; positivity)
      exact mul_le_mul ha hb (sum_nonneg fun k _ => (B k).c0)
        (mul_nonneg (by norm_num) (bank_nonneg X))
def Endpoint (C : ℝ) : Prop :=
    ∀ (n m : ℕ) (x : Fin m → ℝ) (b : Fin n → Fin m)
      (t a : Fin n → ℝ) (U g : ℝ),
      0 ≤ U →
      (∀ j, 0 ≤ x j ∧ x j ≤ U) →
      (∀ j k, j ≠ k → 100 < |x j - x k|) →
      (∀ i, x (b i) ≤ t i ∧ t i ≤ x (b i) + 1 / 10) →
      (∀ j, Finset.sum Finset.univ (fun i : Fin n => if b i = j then a i else 0) = 0) →
      U + 100 < g →
      (let G : ℝ → ℝ := fun u =>
        ((logWeightedSum
          (powMul (-(1 / 2 : ℂ))
            (fun k : ℕ => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)))
          (Real.exp |u|)).re
          - 4 * (Real.exp (|u| / 2) + Real.exp (-(|u| / 2)) - 2));
       let w : ℝ := Real.exp (-g / 2);
       let total : ℝ := Finset.sum Finset.univ (fun i : Fin n =>
         Finset.sum Finset.univ (fun j : Fin n =>
           a i * a j * (G (t i - t j) +
             w * (G (t i - t j - g) + G (t i - t j + g)))));
       -total ≤ C * Finset.sum Finset.univ (fun j : Fin m =>
         (Finset.sum Finset.univ (fun i : Fin n => if b i = j then |a i| else 0)) ^ 2))
theorem grouped {C : ℝ} (H : Endpoint C) : EchoTriangle.Grouped G C := by
  intro I E _ _ _ x b t a U g hU hx hsep ht hbal hg
  let eI := Fintype.equivFin I
  let eE := Fintype.equivFin E
  let xx := x∘eI.symm
  let bb := eI∘b∘eE.symm
  let tt := t∘eE.symm
  let aa := a∘eE.symm
  have hsep' (j k : Fin (Fintype.card I)) (hjk : j≠k) : 100< |xx j-xx k| :=
    hsep _ _ (fun h=>hjk (eI.symm.injective h))
  have ht' (i : Fin (Fintype.card E)) : xx (bb i)≤ tt i ∧ tt i≤ xx (bb i)+1/10 := by
    simpa only [xx,bb,tt,Function.comp_apply,Equiv.symm_apply_apply] using ht (eE.symm i)
  have hbal' (j : Fin (Fintype.card I)) : (∑ i, if bb i=j then aa i else 0)=0 := by
    calc
      _ = ∑ i : Fin (Fintype.card E), if b (eE.symm i)=eI.symm j then a (eE.symm i) else 0 := by
        apply sum_congr rfl
        intro i _
        simp only [bb,aa,Function.comp_apply,Equiv.eq_symm_apply]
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
  change -(∑ i,∑ j,aa i*aa j*EchoTriangle.kernel G g (tt i-tt j)) ≤ _ at hh
  have hl : (∑ i,∑ j,aa i*aa j*EchoTriangle.kernel G g (tt i-tt j)) =
      ∑ i,∑ j,a i*a j*EchoTriangle.kernel G g (t i-t j) := by
    calc
      _ = ∑ i : Fin (Fintype.card E),∑ j : E,a (eE.symm i)*a j*EchoTriangle.kernel G g (t (eE.symm i)-t j) := by
        apply sum_congr rfl
        intro i _
        exact eE.symm.sum_comp (fun j=>a (eE.symm i)*a j*EchoTriangle.kernel G g (t (eE.symm i)-t j))
      _ = _ := eE.symm.sum_comp (fun i=>∑ j,a i*a j*EchoTriangle.kernel G g (t i-t j))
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
            simp only [bb,aa,Function.comp_apply,Equiv.eq_symm_apply]
          _ = _ := eE.symm.sum_comp (fun i=>if b i=eI.symm j then |a i| else 0)
      _ = _ := eI.symm.sum_comp (fun j=>(∑ i,if b i=j then |a i| else 0)^2)
  rw [← hl,← hr]
  exact hh
theorem positive {C : ℝ} (hc : 0 ≤ C) (H : Endpoint C)
    (S : Set Nat.Primes) (P : Palette) (u v t : ℝ) (a : Two) (hd : 100 < v-u) :
    max (bankPair S P 1 u v t a) 0 ≤
      (3*bank 1)^2 * (2*(4*C+96) + (exp (101/2)+3)*32) :=
  max_le (pair hc (grouped H) S P 1 u v t a hd) (by positivity)

-- This keeps the atom approximation and its private lemmas in scope.
open Filter Topology
private lemma rect_upper33 {C : ℝ} (hc : 0 ≤ C) (H : EchoTriangle.Grouped G C)
    (A B : Atom) (d : ℝ) (hd : 100 < d) :
    EchoTriangle.rect G (asBand A) (asBand B) d ≤
      2*(4*C+96) + (exp (101/2)+3)*32 := by
  have b := pair_upper hc H A B 0 d (by linarith)
  rwa [translate, sub_zero] at b

private lemma rect_limit33 {C : ℝ} (hc : 0 ≤ C) (H : EchoTriangle.Grouped G C)
    (A B : Atom) (d : ℝ) :
    Tendsto (fun g => EchoTriangle.rect (EchoTriangle.kernel G g) (asBand A) (asBand B) d)
      atTop (𝓝 (EchoTriangle.rect G (asBand A) (asBand B) d)) := by
  let L := 2*(4*C+96) + (exp (101/2)+3)*32
  have lp : 0 ≤ L := by unfold L; positivity
  have diag (D : Atom) (g : ℝ) (hg : 100 < g) :
      -96 ≤ EchoTriangle.rect (EchoTriangle.kernel G g) (asBand D) (asBand D) 0 := by
    have h := rectPair_diag 0 D D
    have k := rectPair_echo_diag 0 g D D (by linarith [width_lt_half])
    rw [translate,sub_zero] at h
    rw [translate,show (0:ℝ)-(0-g)=g by ring] at k
    rw [EchoTriangle.split_rect G_even]
    unfold EchoTriangle.echo
    rw [zero_add,sub_zero]
    linarith only [h,k]
  have bounds (D E : Atom) (u : ℝ) (hu : 100 < u) :
      |EchoTriangle.rect G (asBand D) (asBand E) u| ≤ (4*C+96) + 2*L := by
    let v := 2*u+101
    have hv : u+100 < v := by unfold v; linarith
    have w := EchoTriangle.two_groups G_even H (asBand D) (asBand E) u v hu hv (-1)
      (by norm_num)
    have b := diag D v (by linarith)
    have c := diag E v (by linarith)
    have hi : EchoTriangle.rect G (asBand D) (asBand E) (u+v) +
        EchoTriangle.rect G (asBand E) (asBand D) (v-u) ≤ 2*L := by
      rw [two_mul]
      exact add_le_add (rect_upper33 hc H D E _ (by linarith))
        (rect_upper33 hc H E D _ (by linarith))
    have e := (mul_le_mul_of_nonneg_left hi (exp_pos (-v/2)).le).trans
      (mul_le_of_le_one_left (by positivity) (exp_le_one_iff.mpr (by linarith)))
    rw [EchoTriangle.split_rect G_even (asBand D) (asBand E) u v] at w
    unfold EchoTriangle.echo at w
    have a : EchoTriangle.rect G (asBand D) (asBand E) u ≤ L := rect_upper33 hc H D E u hu
    rw [abs_le]
    constructor <;> linarith only [w,b,c,e,a,lp,hc]
  let R := 4*C+96+2*L
  have e0 : Tendsto (fun g : ℝ => exp (-g/2)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp (f := fun g : ℝ => -g/2) ?_
    refine tendsto_atBot.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (-2*b)] with x hx
    linarith
  have e : Tendsto (fun g : ℝ => exp (-g/2) *
      (EchoTriangle.rect G (asBand A) (asBand B) (d+g) +
       EchoTriangle.rect G (asBand B) (asBand A) (g-d))) atTop (𝓝 0) := by
    have up : Tendsto (fun g : ℝ => exp (-g/2)*(R+R)) atTop (𝓝 0) :=
      by simpa using e0.mul_const (R+R)
    have low : Tendsto (fun g : ℝ => exp (-g/2)*(-R + -R)) atTop (𝓝 0) :=
      by simpa using e0.mul_const (-R + -R)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low up ?_ ?_
    · filter_upwards [eventually_gt_atTop (100-d),eventually_gt_atTop (100+d)] with g h k
      exact mul_le_mul_of_nonneg_left (add_le_add
        (abs_le.mp (bounds A B (d+g) (by linarith))).1
        (abs_le.mp (bounds B A (g-d) (by linarith))).1) (exp_pos _).le
    · filter_upwards [eventually_gt_atTop (100-d),eventually_gt_atTop (100+d)] with g h k
      exact mul_le_mul_of_nonneg_left (add_le_add
        (abs_le.mp (bounds A B (d+g) (by linarith))).2
        (abs_le.mp (bounds B A (g-d) (by linarith))).2) (exp_pos _).le
  simp_rw [EchoTriangle.split_rect G_even, EchoTriangle.echo]
  simpa only [add_zero] using
    (tendsto_const_nhds (x := EchoTriangle.rect G (asBand A) (asBand B) d)).add e

private lemma rearrange33 {I J : Type} [Fintype I] [Fintype J]
    (F : (I × J × Bool) → (I × J × Bool) → ℝ) :
    (∑ e, ∑ f, F e f) =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ u, ∑ v, F (i,k,u) (j,l,v) := by
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ k, ∑ j, ∑ u, ∑ l, ∑ v, F (i,k,u) (j,l,v) := by
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

set_option maxHeartbeats 1200000 in
private lemma atomQuad33 {C U : ℝ} (hc : 0 ≤ C) (H : EchoTriangle.Grouped G C)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (x m : I → ℝ) (A : I → J → Atom)
    (hU : 0 ≤ U) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ U)
    (hs : ∀ i j, i ≠ j → 100 < |x i - x j|) (hm : ∀ i, 0 < m i) :
    (∑ i, ∑ j, m i*m j * (∑ k, ∑ l, (A i k).c * (A j l).c *
      rectPair (x i) (x j) (A i k) (A j l))) ≤
      C * ∑ i, (2 * m i * (∑ k, (A i k).c)) ^ 2 := by
  let t : (I × J × Bool) → ℝ := fun e =>
    x e.1 + if e.2.2 then (A e.1 e.2.1).hi else (A e.1 e.2.1).lo
  let a : (I × J × Bool) → ℝ := fun e =>
    (if e.2.2 then -1 else 1) * m e.1 * (A e.1 e.2.1).c
  have ht (e : I × J × Bool) : x e.1 ≤ t e ∧ t e ≤ x e.1 + 1/10 := by
    have p := (A e.1 e.2.1).lo0
    have q := (A e.1 e.2.1).ord
    have r := (A e.1 e.2.1).hiW
    unfold width at r
    unfold t
    split <;> constructor <;> linarith
  have bal (j : I) : (∑ e, if e.1=j then a e else 0) = 0 := by
    simp only [Fintype.sum_prod_type]
    refine sum_eq_zero fun i _ => sum_eq_zero fun k _ => ?_
    by_cases h : i = j <;> simp [Fintype.sum_bool,a,h]
  have mass (j : I) : (∑ e, if e.1=j then |a e| else 0) =
      2 * m j * (∑ k, (A j k).c) := by
    simp only [Fintype.sum_prod_type]
    rw [sum_eq_single j]
    · rw [mul_sum]
      refine Finset.sum_congr (rfl : (univ : Finset J) = univ) fun k _ => ?_
      simp only [Fintype.sum_bool,a,if_pos (rfl : j = j),ite_true,Bool.false_eq_true,ite_false,
        abs_mul,abs_neg,abs_one,abs_of_pos (hm j),abs_of_nonneg (A j k).c0]
      ring
    · intro i _ hij
      simp [hij]
    · simp
  conv_lhs => simp only [translate,mul_sum]
  have lim : Tendsto (fun g => ∑ i, ∑ j, ∑ k, ∑ l,
      m i*m j * ((A i k).c * (A j l).c *
      EchoTriangle.rect (EchoTriangle.kernel G g) (asBand (A i k)) (asBand (A j l)) (x j-x i)))
      atTop (𝓝 (∑ i, ∑ j, ∑ k, ∑ l, m i*m j * ((A i k).c * (A j l).c *
      EchoTriangle.rect G (asBand (A i k)) (asBand (A j l)) (x j-x i)))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ =>
        ((rect_limit33 hc H (A i k) (A j l) (x j-x i)).const_mul _).const_mul _
  apply le_of_tendsto lim
  filter_upwards [eventually_gt_atTop (U+100)] with g hg
  have w := H I (I × J × Bool) x Prod.fst t a U g hU hx hs ht bal hg
  simp_rw [mass] at w
  refine le_trans (le_of_eq ?_) w
  rw [rearrange33, sum_comm]
  simp only [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
  simp only [Fintype.sum_bool, t, a, ite_true, Bool.false_eq_true, ite_false,
    EchoTriangle.rect,asBand]
  simp only [show ∀ u v : ℝ, x j + u - (x i + v) = x j - x i + u - v by
    intros; ring]
  ring

private def R33 {J : Type} [Fintype J] (u v : ℝ) (A B : J → Atom) :=
  ∑ k, ∑ l, (A k).c * (B l).c * rectPair u v (A k) (B l)

private lemma rect_swap33 (F : ℝ → ℝ) (h : ∀ x, F (-x) = F x) (a b c d : ℝ) :
    rect F a b c d = rect F c d a b := by
  have e (x y : ℝ) : F (x-y) = F (y-x) := by rw [← neg_sub y x,h]
  unfold rect
  rw [e c a,e d a,e c b,e d b]
  ring

set_option maxHeartbeats 1200000 in
private lemma swap33 {J : Type} [Fintype J] (u v : ℝ) (A B : J → Atom) :
    R33 u v A B = R33 v u B A := by
  unfold R33
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
  rw [mul_comm (B l).c (A k).c]
  exact congrArg (fun z : ℝ => (A k).c * (B l).c * z)
    (rect_swap33 G G_even (u+(A k).lo) (u+(A k).hi) (v+(B l).lo) (v+(B l).hi))

private lemma diag_scale33 (m r b : ℝ) (h : -32*b^2 ≤ r) :
    0 ≤ m*m*r + 32*(m*b)^2 := by
  calc
    0 = m*m*(-32*b^2) + 32*(m*b)^2 := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h (mul_self_nonneg m)) le_rfl

private lemma diag33 {J : Type} [Fintype J] (u : ℝ) (A : J → Atom) :
    -32 * (∑ k, (A k).c)^2 ≤ R33 u u A A := by
  rw [sq,sum_mul]
  simp only [mul_sum,R33]
  exact sum_le_sum fun k _ => sum_le_sum fun l _ => by
    rw [mul_comm (-32:ℝ)]
    exact mul_le_mul_of_nonneg_left (rectPair_diag u _ _) (mul_nonneg (A k).c0 (A l).c0)

def bankCenter33 (S : Set Nat.Primes) (P : Palette) (X x y t : ℝ) (a b : Style) :=
  if x < y then bankPair S P X x y t (a,b) else bankPair S P X y x t (b,a)

set_option maxHeartbeats 1200000 in
private lemma energy33 {C U : ℝ} (hc : 0 ≤ C) (H : EchoTriangle.Grouped G C)
    (S : Set Nat.Primes) (P : Palette) (X t : ℝ)
    {I : Type} [Fintype I] [DecidableEq I] (x m : I → ℝ) (a : I → Style)
    (hU : 0 ≤ U) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ U)
    (hs : ∀ i j, i ≠ j → 100 < |x i - x j|) (hm : ∀ i, 0 < m i) :
    (∑ i, ∑ j, if i = j then 0 else m i*m j *
      bankCenter33 S P X (x i) (x j) t (a i) (a j)) ≤
      (4*C+32) * (3*bank X)^2 * ∑ i, m i ^ 2 := by
  let f (M : ℕ) (i j : I) :=
    Bf S t (x i) (x j) (mixture (qAtoms P X (a i) M)) (mixture (qAtoms P X (a j) M))
  let B (M : ℕ) (i j : I) := if x i < x j then f M i j else f M j i
  have hf (i j : I) : Tendsto (fun M => f M i j) atTop
      (𝓝 (bankPair S P X (x i) (x j) t (a i,a j))) := by
    have h := Bf_tendsto S P X (a i) (a j) t (x i) (x j)
    rw [Bf_eq] at h
    exact h
  have lim (i j : I) : Tendsto (fun M => if i = j then 0 else m i*m j * B M i j) atTop
      (𝓝 (if i = j then 0 else m i*m j * bankCenter33 S P X (x i) (x j) t (a i) (a j))) := by
    by_cases p : i = j
    · simp only [ite_eq_left p]
      exact tendsto_const_nhds
    by_cases q : x i < x j
    · simpa only [p,q,B,bankCenter33,ite_false,ite_true] using (hf i j).const_mul (m i*m j)
    · simpa only [p,q,B,bankCenter33,ite_false,ite_true] using (hf j i).const_mul (m i*m j)
  apply le_of_tendsto (tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ => lim i j)
  filter_upwards with M
  let A := fun i => qAtoms P X (a i) M
  let w := fun i => m i * ∑ k, (A i k).c
  have row (i j : I) :
      (if i = j then 0 else m i*m j * B M i j) ≤
        m i*m j * R33 (x i) (x j) (A i) (A j) + (if i = j then 32*(w i)^2 else 0) := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl, if_pos rfl]
      exact diag_scale33 (m i) _ _ (diag33 (x i) (A i))
    rw [if_neg h,if_neg h,add_zero]
    apply mul_le_mul_of_nonneg_left _ (mul_pos (hm i) (hm j)).le
    have gap := hs i j h
    unfold B
    split
    · rename_i e
      rw [abs_of_neg (sub_neg.mpr e)] at gap
      exact Bf_mixture_le S (A i) (A j) t (x i) (x j) (by linarith [width_lt_half])
    · rename_i e
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt e))] at gap
      rw [swap33]
      exact Bf_mixture_le S (A j) (A i) t (x j) (x i) (by linarith [width_lt_half])
  have W (i : I) : (w i)^2 ≤ (3*bank X)^2 * m i ^ 2 := by
    rw [mul_comm,← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (hm i).le (sum_nonneg fun k _ => (A i k).c0))
      (mul_le_mul_of_nonneg_left (qCoeff P X (a i) M) (hm i).le) _
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => row i j).trans ?_
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  refine (add_le_add (atomQuad33 hc H x m A hU hx hs hm) le_rfl).trans ?_
  rw [mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have z := mul_le_mul_of_nonneg_left (W i) (by positivity : 0 ≤ 4*C+32)
  unfold w at z ⊢
  linarith only [z]

theorem off_bank33 {C U : ℝ} (hc : 0 ≤ C) (H : Endpoint C)
    (S : Set Nat.Primes) (P : Palette) (X t : ℝ)
    {n : ℕ} (s : Finset (Fin n)) (x m : Fin n → ℝ) (a : Fin n → Style)
    (hU : 0 ≤ U) (hx : ∀ i ∈ s, x i ∈ Set.Icc 0 U)
    (hs : Spaced s x) (hm : ∀ i, 0 < m i) :
    off s m (fun i j => bankCenter33 S P X (x i) (x j) t (a i) (a j)) ≤
      (4*C+32) * (3*bank X)^2 * ∑ i ∈ s, m i ^ 2 := by
  have h := energy33 hc (grouped H) S P X t (fun i : s => x i) (fun i => m i) (fun i => a i)
    hU (fun i => hx i i.2) (fun i j ne => hs i i.2 j j.2 (fun eq => ne (Subtype.ext eq)))
    (fun i => hm i)
  have coe (f : Fin n → ℝ) : (∑ i : s, f i) = ∑ i ∈ s, f i := by
    exact Finset.sum_coe_sort s f
  have diag : s.offDiag = (s ×ˢ s).filter (fun p => p.1 ≠ p.2) := by
    ext p
    simp only [mem_offDiag,mem_filter,mem_product,and_assoc]
  unfold off
  rw [diag,sum_filter,sum_product,← coe (fun i => m i ^ 2)]
  refine le_trans (le_of_eq ?_) h
  let F (i j : Fin n) := if i ≠ j then m i*m j *
    bankCenter33 S P X (x i) (x j) t (a i) (a j) else 0
  change (∑ i ∈ s, ∑ j ∈ s, F i j) = _
  rw [← coe (fun i => ∑ j ∈ s, F i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [← coe (F i)]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simp [F]
  · simp only [F,ite_eq_right hij,ite_eq_left (show i.val ≠ j.val from fun e => hij (Subtype.ext e))]

theorem eventual_bank33 {C : ℝ} (hc : 0 ≤ C) (H : Endpoint C) :
    ∀ᶠ X : ℝ in atTop, ∀ (S : Set Nat.Primes) (P : Palette) (t U : ℝ)
      {n : ℕ} (s : Finset (Fin n)) (x m : Fin n → ℝ) (a : Fin n → Style),
      0 ≤ U → (∀ i ∈ s, x i ∈ Set.Icc 0 U) → Spaced s x → (∀ i, 0 < m i) →
      off s m (fun i j => bankCenter33 S P X (x i) (x j) t (a i) (a j)) ≤
        X^10/4 * ∑ i ∈ s, m i ^ 2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (4*(4*C+32)*(3*10^5)^2)] with X h1 h2 S P t U n s x m a hU hx hs hm
  refine (off_bank33 hc H S P X t s x m a hU hx hs hm).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  have z := mul_le_mul_of_nonneg_right (h2.trans (le_self_pow₀ h1 (by decide : (2:ℕ) ≠ 0)))
    (show 0 ≤ X^8 by positivity)
  unfold bank
  linarith only [z]

open AnalyticNumberTheory.RiemannZeta in
theorem endpoint33 (rh : RiemannHypothesis) : ∃ C : ℝ, 0 < C ∧ Endpoint C := by
  have hXi : ∀ {s : ℂ}, xiValue s = 0 ↔ riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 :=
    fun {_} => xi_eq_zero_iff
  have hReal : ∀ x : ℝ, xiValue (x : ℂ) ≠ 0 := xi_ne_zero_ofReal
  have half : riemannZeta (1/2 : ℂ) ≠ 0 := by
    intro hz
    have hv := hReal (1/2)
    push_cast at hv
    exact hv (hXi.mpr ⟨hz, by norm_num, by norm_num⟩)
  have hr := riemannHypothesisProp_iff_mathlib.mpr rh
  obtain ⟨C,hC,H⟩ := Conjectures.Bsd.ClosureHwGroupedEndpointKernelEcho half
    (fun s hs => hr s hs.1 hs.2.1 hs.2.2)
  exact ⟨C,hC,H⟩


-- after qAtoms. Export tileBase, tileLo, tileHi, tile_order from S1 as well.
section
variable (P : Palette) (a : Style) (i : Fin (P.n+1))

theorem tile33_unique {y : ℝ} (hy : y ∈ band) :
    ∃! k : Fin (P.n+1), y ∈ Set.Ioc (tileLo P a k) (tileHi P a k) := by
  obtain ⟨k,hk,_,hu⟩ := tile_unique P a hy
  exact ⟨k,hk,hu⟩

theorem tile33_wrap {y : ℝ} (hy : y ∈ Set.Ioc (tileLo P a i) (tileHi P a i)) :
    P.wrap (y+a.1) = y-tileBase P a i := by
  have h : y ∈ band := ⟨lt_of_le_of_lt (le_max_right _ _) hy.1, hy.2.trans (min_le_right _ _)⟩
  obtain ⟨k,_,hw,hu⟩ := tile_unique P a h
  rw [hu i hy]
  exact hw

theorem tile33_f {y : ℝ} (hy : y ∈ Set.Ioc (tileLo P a i) (tileHi P a i)) :
    P.f (P.wrap (y+a.1)) = exp (tileBase P a i-y) / P.norm := by
  rw [Palette.f,wrap_wrap,tile33_wrap P a i hy,neg_sub]

theorem tile33_C {y : ℝ} (hy : y ∈ Set.Ioc (tileLo P a i) (tileHi P a i)) :
    P.C (P.atStyle y a) = exp ((y-tileBase P a i)/2) * P.c a.2 := by
  change exp (P.wrap (P.wrap (y+a.1))/2) * P.c a.2 = _
  rw [wrap_wrap,tile33_wrap P a i hy]

def start33 (M j : ℕ) :=
  tileLo P a i + ((tileHi P a i - tileLo P a i) / M) * j

def radius33 (M j : ℕ) :=
  if j = 0 then 0 else exp ((start33 P a i M j - tileBase P a i)/2) * P.c a.2

theorem start33_zero (M : ℕ) : start33 P a i M 0 = tileLo P a i := by simp [start33]

theorem start33_last {M : ℕ} (hM : 0 < M) : start33 P a i M M = tileHi P a i := by
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [start33,div_mul_cancel₀ _ hm]
  ring

theorem start33_mono (M : ℕ) : Monotone (start33 P a i M) := by
  intro j k hj
  unfold start33
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hj)
    (div_nonneg (sub_nonneg.mpr (tile_order P a i)) (Nat.cast_nonneg _)))

theorem radius33_zero (M : ℕ) : radius33 P a i M 0 = 0 := by simp [radius33]

theorem radius33_succ (M j : ℕ) :
    radius33 P a i M (j+1) =
      exp ((start33 P a i M (j+1)-tileBase P a i)/2) * P.c a.2 := by simp [radius33]

theorem radius33_mono (M : ℕ) : Monotone (radius33 P a i M) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rw [radius33_succ]
  by_cases h : j = 0
  · rw [h,radius33_zero]
    exact mul_nonneg (exp_pos _).le (P.mem a.2).1.le
  rw [radius33,ite_eq_right h]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (P.mem a.2).1.le
  linarith only [start33_mono P a i M (Nat.le_succ j)]

def err33 (M : ℕ) := P.cap * (width / M)

theorem err33_tendsto : Tendsto (err33 P) atTop (𝓝 0) := by
  change Tendsto (fun M : ℕ => P.cap * (width / (M : ℝ))) atTop (𝓝 (0:ℝ))
  simpa only [mul_zero] using
    (tendsto_const_div_atTop_nhds_zero_nat width).const_mul P.cap

theorem start33_mem {M j : ℕ} {y : ℝ} (hj : j < M)
    (hy : y ∈ Set.Ioc (start33 P a i M j) (start33 P a i M (j+1))) :
    y ∈ Set.Ioc (tileLo P a i) (tileHi P a i) := by
  have k := start33_mono P a i M (Nat.zero_le j)
  have l := start33_mono P a i M (show j+1 ≤ M from hj)
  rw [start33_zero] at k
  rw [start33_last P a i (Nat.zero_lt_of_lt hj)] at l
  exact ⟨k.trans_lt hy.1,hy.2.trans l⟩

theorem radius33_error {M j : ℕ} {y : ℝ} (hj : j < M)
    (hy : y ∈ Set.Ioc (start33 P a i M j) (start33 P a i M (j+1))) :
    |radius33 P a i M (j+1) - P.C (P.atStyle y a)| ≤ err33 P M := by
  let z := start33 P a i M (j+1)
  have y0 := start33_mem P a i hj hy
  have yz : y ≤ z := hy.2
  have z0 := start33_mem P a i hj (y := z) ⟨hy.1.trans_le yz,le_rfl⟩
  have eq : radius33 P a i M (j+1) = P.C (P.atStyle z a) := by
    rw [radius33_succ,tile33_C P a i z0]
  have rel : P.C (P.atStyle y a) = P.C (P.atStyle z a) * exp ((y-z)/2) := by
    rw [tile33_C P a i y0,tile33_C P a i z0,mul_right_comm,← exp_add]
    rw [show (z-tileBase P a i)/2+(y-z)/2 = (y-tileBase P a i)/2 by ring]
  have inc : z - y ≤ width / M := by
    have d : tileHi P a i - tileLo P a i ≤ width :=
      (sub_le_self _ (show 0 ≤ tileLo P a i from le_max_right _ _)).trans (min_le_right _ _)
    have e := div_le_div_of_nonneg_right d (Nat.cast_nonneg (α:=ℝ) M)
    have s : z = start33 P a i M j + (tileHi P a i-tileLo P a i)/M := by
      unfold z start33
      push_cast
      ring
    linarith only [e,s,hy.1]
  rw [eq,rel,← mul_one_sub,abs_of_nonneg (mul_nonneg (P.C_pos _).le
    (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith only [yz]))))]
  refine (mul_le_mul_of_nonneg_left (show 1-exp ((y-z)/2) ≤ (z-y)/2 by
    linarith only [add_one_le_exp ((y-z)/2)]) (P.C_pos _).le).trans ?_
  refine (mul_le_mul (P.C_le _) (div_le_div_of_nonneg_right inc (by norm_num : (0:ℝ) ≤ 2))
    (by linarith only [yz]) ((P.C_pos (P.atStyle z a)).le.trans (P.C_le (P.atStyle z a)))).trans ?_
  unfold err33
  exact le_of_eq (by ring)
end

end
end DirectBank
end ShortPhase
end

-- FarSquares
section
noncomputable section
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open Filter Real Finset FlipGeo FlipReduction FlipBank
namespace ShortPhase.PatchSquares

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {X g x y i ζ : ℝ}
lemma square_mass {d : ℝ} (S : Set Nat.Primes) (hd : 0 ≤ d + 1) :
    ∑ q ∈ patch S d, (weight q)^2 ≤ (d+1) * exp (1/2) * patchScale := by
  calc
    _ ≤ ∑ q ∈ patch S d, ((d+1)*exp ((1-d)/2)) * weight q := by
      apply sum_le_sum
      intro q hq
      have u := (show q.1 ∈ S ∧ |d-shift q| ≤ 1 from (Set.Finite.mem_toFinset _).mp hq).2
      rw [sq]
      apply mul_le_mul_of_nonneg_right _ (weight_pos q).le
      exact mul_le_mul (by linarith [(abs_le.mp u).1,logp_le_shift q])
        (exp_le_exp.mpr (by linarith [(abs_le.mp u).2])) (exp_pos _).le hd
    _ ≤ ((d+1)*exp ((1-d)/2)) * (patchScale * exp (d/2)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (FlipBank.mass_bound _ _) (by positivity)
    _ = _ := by
      rw [show (1/2:ℝ) = (1-d)/2 + d/2 by ring,exp_add]; ring
lemma scale_le : (16 * width)^2 * exp (1/2) * patchScale ≤ 1000 := by
  rw [patchScale]
  have h : log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  calc
    _ = (16 * width)^2 * (2 * (log 4 + 4)) * (exp 1)^2 := by
      rw [sq (exp 1),← exp_add]
      rw [show 1+1 = (1/2:ℝ)+3/2 by norm_num,exp_add]
      ring
    _ ≤ (16 * width)^2 * (2 * (3 + 4)) * (3:ℝ)^2 := by
      gcongr
      linarith [Real.exp_one_lt_d9]
    _ ≤ _ := by norm_num [width]
abbrev Event := PPIdx ⊕ PPIdx ⊕ PPIdx
def base : Event → ℕ := Sum.elim (fun q => q.1.val) (Sum.elim (fun q => q.1.val) (fun q => q.1.val))
open scoped Classical
def tag : Event → Bool ⊕ Bool ⊕ Bool :=
  Sum.elim (fun q => Sum.inl q.2)
    (Sum.elim (fun q => Sum.inr (Sum.inl q.2)) (fun q => Sum.inr (Sum.inr q.2)))
lemma inject : Function.Injective (fun q => (base q,tag q)) := by
  rintro (⟨p,b⟩|⟨p,b⟩|⟨p,b⟩) (⟨r,c⟩|⟨r,c⟩|⟨r,c⟩)
  all_goals simp [base,tag]
  all_goals intro h k; exact ⟨Subtype.ext h,k⟩
def nearPrime (R : ℕ) (q r : Event) : Prop :=
  base q ≤ base r + R ∧ base r ≤ base q + R
lemma degree (T : Finset Event) (R : ℕ) (q : Event) :
    (T.filter (nearPrime R q)).card ≤ (2*R+1) * 6 := by
  let code := fun q => (base q,tag q)
  have e : (T.filter (nearPrime R q)).image code ⊆
      Icc (base q - R) (base q + R) ×ˢ (univ : Finset (Bool ⊕ Bool ⊕ Bool)) := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b⟩ := (mem_filter.mp hr).2
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr a,b⟩,mem_univ _⟩
  have k := card_le_card e
  rw [card_image_of_injective _ inject,card_product,Nat.card_Icc] at k
  simp at k
  omega
def far (T : Finset Event) (R : ℕ) (m : Event → ℝ) :=
  ∑ q ∈ T, ∑ r ∈ T, if nearPrime R q r then 0 else m q * m r
theorem remove (T : Finset Event) (R : ℕ) (m : Event → ℝ) :
    (∑ q ∈ T, m q)^2 ≤ far T R m +
      ((2*(R:ℝ)+1)*6) * ∑ q ∈ T, m q^2 := by
  let A (q r : Event) := if nearPrime R q r then m q^2 else 0
  have b : (∑ q ∈ T, ∑ r ∈ T, A q r) ≤ ((2*(R:ℝ)+1)*6) * ∑ q ∈ T, m q^2 := by
    rw [mul_sum]
    refine sum_le_sum fun q _ => ?_
    unfold A
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast degree T R q) (sq_nonneg _)
  have e : (∑ q ∈ T, ∑ r ∈ T, A r q) = ∑ q ∈ T, ∑ r ∈ T, A q r := sum_comm
  have z : (∑ q ∈ T, m q)^2 ≤ far T R m +
      ((∑ q ∈ T, ∑ r ∈ T, A q r) + (∑ q ∈ T, ∑ r ∈ T, A r q))/2 := by
    rw [sq,sum_mul]
    unfold far
    rw [← sum_add_distrib,sum_div,← sum_add_distrib]
    apply sum_le_sum
    intro q _
    rw [mul_sum,← sum_add_distrib,sum_div,← sum_add_distrib]
    refine sum_le_sum fun r _ => ?_
    have sym : nearPrime R r q ↔ nearPrime R q r := and_comm
    unfold A
    rw [sym]
    split
    · nlinarith only [sq_nonneg (m q - m r)]
    · linarith
  linarith only [z,b,e]
def radius (X : ℝ) := ⌊X^17 / 10000⌋₊
end PatchSquares
end ShortPhase
end
end

-- RothTail
section
noncomputable section
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open Filter Real Finset FlipGeo FlipReduction FlipBank
namespace ShortPhase.TailSquare

variable {ι : Type*} {s : Finset ι} {x : ι → ℝ} {X : ℝ}
theorem floor_free (hr : ∀ i ∈ s, x i ∈ Set.Icc 0 X) (h : Separated s x) :
    ThreeAPFree (↑(s.image fun i => ⌊x i⌋₊) : Set ℕ) := by
  intro a ha b hb c hc eq
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hc
  by_cases e : i = k
  · subst k; omega
  have bad := h.avoid i hi k hk j hj e 1 1 one_pos one_pos (by decide)
  norm_num at bad
  have v : (⌊x i⌋₊ : ℝ) + ⌊x k⌋₊ = (⌊x j⌋₊ : ℝ) + ⌊x j⌋₊ := by exact_mod_cast eq
  apply False.elim
  apply bad.not_ge
  rw [abs_le]
  constructor <;> linarith [Nat.floor_le (hr i hi).1, Nat.floor_le (hr j hj).1,
    Nat.floor_le (hr k hk).1, Nat.lt_floor_add_one (x i), Nat.lt_floor_add_one (x j),
    Nat.lt_floor_add_one (x k)]
theorem thin_count {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {ι : Type} (s : Finset ι) (x : ι → ℝ),
    (∀ i ∈ s, x i ∈ Set.Icc 0 X) → Separated s x → (s.card:ℝ) ≤ ε*X := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_nat_floor_atTop (α:=ℝ)).eventually (eventually_ge_atTop (cornersTheoremBound ((ε/2)/3)))]
    with X hx hn
  intro ι s x hr h
  have inj : Set.InjOn (fun i => ⌊x i⌋₊) (↑s : Set ι) := by
    intro i hi j hj eq
    change ⌊x i⌋₊ = ⌊x j⌋₊ at eq
    by_contra ne
    apply (h.spaced i hi j hj ne).not_ge
    have v : (⌊x i⌋₊:ℝ) = ⌊x j⌋₊ := by rw [eq]
    rw [abs_le]
    constructor <;> linarith [Nat.floor_le (hr i hi).1,Nat.floor_le (hr j hj).1,
      Nat.lt_floor_add_one (x i),Nat.lt_floor_add_one (x j)]
  have ub : (s.image fun i => ⌊x i⌋₊) ⊆ range (⌊X⌋₊+1) := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hr i hi).2))
  have cap : (ε/2)*((⌊X⌋₊+1 : ℕ):ℝ) ≤ ε*X := by
    push_cast
    nlinarith [Nat.floor_le (show 0 ≤ X by linarith)]
  by_contra! b
  apply roth_3ap_theorem_nat (ε/2) (by positivity) (Nat.le_succ_of_le hn) _ ub _ (floor_free hr h)
  rw [card_image_of_injOn inj]
  exact cap.trans b.le
end TailSquare
end ShortPhase
end
end

-- EchoFree
section
noncomputable section
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open Filter Real Finset FlipGeo FlipReduction FlipBank MeasureTheory
namespace ShortPhase.TailSquare

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {X : ℝ}
lemma separated_two (d : ℝ) (hd : 100 < d) :
    Separated Finset.univ (fun i : Fin 2 => if i = 0 then 0 else d) := by
  constructor
  · intro i _ j _ ne
    fin_cases i <;> fin_cases j <;> simp_all [abs_of_pos (show 0 < d by linarith)]
  · intro i _ j _ k _ ne a b ha hb _
    have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
    have v : 10 < a*d := by nlinarith
    have w : 10 < b*d := by nlinarith
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all only [Fin.zero_eta,
      Fin.mk_one,ite_eq_left,ne_eq,not_true_eq_false,Fin.isValue] <;>
      norm_num [abs_of_pos (show 0 < d by linarith)] at * <;> first | assumption | (rw [lt_abs]; right; linarith)
lemma fb_scale (P : Palette) (X : ℝ) (a : Style) :
    P.fb X a = X^4 * P.fb 1 a := by unfold Palette.fb Palette.b bank; ring
lemma moment_scale (P : Palette) (X : ℝ) (a : Style) (g : ℝ → ℝ) :
    P.moment X a g = X^4 * P.moment 1 a g := by
  unfold Palette.moment
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by dsimp only; rw [fb_scale P X]; ring
lemma reward_scale (P : Palette) (X : ℝ) (q : PPIdx) (u v t : ℝ) (a : Two) :
    bankReward P X q u v t a = X^8 * bankReward P 1 q u v t a := by
  unfold bankReward
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by dsimp only; rw [fb_scale P X,fb_scale P X]; ring
lemma bank_scale (S : Set Nat.Primes) (P : Palette) (X u v t : ℝ) (a : Two) :
    bankPair S P X u v t a = X^8 * bankPair S P 1 u v t a := by
  unfold bankPair
  rw [mul_sub,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro q _
    rw [reward_scale P X]; ring
  · unfold Palette.charge
    simp only [moment_scale P X]
    ring
def baseScore (P : Palette) (X : ℝ) (R : Tracks S θ) (χ : Color)
    (x y t : ℝ) (a : Two) :=
  X^8 * max (bankPair S P 1 x y t a) 0 + |Short.first P R χ (t+x) (t+y) a|
def clean (P : Palette) (X : ℝ) (R : Tracks S θ) (χ : Color)
    (x y _i t : ℝ) (a : Two) :=
  if x < y then baseScore P X R χ x y t a else baseScore P X R χ y x t a.swap
def cutoff (X : ℝ) := reach (300 * localScale * X^8) X
def plain (P : Palette) (X : ℝ) (R : Tracks S θ) (χ : Color) :=
  ∀ {N : ℕ} (s : Finset (Fin N)) (x : Fin N → ℝ),
    (∀ i ∈ s, x i ∈ Set.Icc 0 X) → Separated s x →
    ∀ t (a : Fin N → Style),
    ∑ p ∈ s.offDiag,
      (excess (cutoff X) (20*X^9) x
        (fun i j => clean P X R χ (x i) (x j) 1 t (a i,a j)) p.1 p.2)^2 ≤
      (X^10/8)^2
lemma bank_translate (P : Palette) (X x y t : ℝ) (a : Two) :
    bankPair S P X x y t a = bankPair S P X 0 (y-x) (t+x) a := by
  unfold bankPair
  rw [sub_zero]
  refine congrArg (fun z => z - P.charge X (y-x) a) ?_
  apply sum_congr rfl
  intro q _
  have eq : t+x+(y-x) = t+y := by ring
  have aux (u v s : ℝ) : stripe (s+u) (s+v) q 0 = stripe u v q s := by
    simp only [stripe, zero_add, add_sub_assoc s v (shift q), max_add_add_left, min_add_add_left]
  have se : stripe 0 (y-x) q (t+x) = stripe x y q t := by
    rw [← aux,add_zero,eq,aux]
  simp only [bankReward,se,add_zero,eq]
lemma two_point (P : Palette) (R : Tracks S θ) (χ : Color) {d : ℝ}
    (h : plain P d R χ) (hd : 100 < d) (cut : cutoff d < d)
    (t : ℝ) (a : Two) : baseScore P d R χ 0 d t a ≤ 21*d^10 := by
  let x (i : Fin 2) := if i = 0 then (0:ℝ) else d
  let c (i : Fin 2) := if i = 0 then a.1 else a.2
  let f (i j : Fin 2) := clean P d R χ (x i) (x j) 1 t (c i,c j)
  let b (p : Fin 2 × Fin 2) := excess (cutoff d) (20*d^9) x f p.1 p.2
  have q : (b (0,1))^2 ≤ (d^10/8)^2 := by
    apply le_trans _ (h univ x (by
      intro i _
      unfold x
      split <;> exact ⟨by linarith, by linarith⟩) (separated_two d hd) t c)
    exact single_le_sum (f := fun p => b p ^ 2)
      (fun _ _ => sq_nonneg _) (by simp : (0,1) ∈ (univ : Finset (Fin 2)).offDiag)
  have k := le_of_sq_le_sq q (by positivity : 0 ≤ d^10/8)
  have hp : 0 < d := by linarith
  norm_num [b,excess,x,f,clean,c,abs_of_pos hp,hp,cut] at k
  have g : d^9 ≤ d^10 := pow_le_pow_right₀ (by linarith) (by decide)
  linarith [le_max_left (baseScore P d R χ 0 d t a - 20*d^9) 0, show 0 ≤ d^10 by positivity]
lemma at_distance (P : Palette) (R : Tracks S θ) (χ : Color) {x y : ℝ}
    (h : plain P (y-x) R χ) (hd : 100 < y-x) (cut : cutoff (y-x) < y-x)
    (t : ℝ) (a : Two) (hx : 0 ≤ X) (hy : X ≤ y-x) :
    baseScore P X R χ x y t a ≤ 21*(y-x)^10 := by
  apply le_trans _ (two_point P R χ h hd cut (t+x) a)
  unfold baseScore
  rw [bank_translate P 1 x y t a,add_zero,show t+x+(y-x)=t+y by ring]
  exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hy 8)
    (le_max_right _ _)) le_rfl
lemma cutoff_small : ∀ᶠ d : ℝ in atTop, cutoff d < d := by
  have hp : 0 < 300 * localScale := mul_pos (by norm_num) localScale_pos
  obtain ⟨D,hD⟩ := pow_absorb 1 10 hp
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop (1:ℝ)] with d hd he
  let B := 300 * localScale * d^8
  have hb : 0 < B := by unfold B; positivity
  have hh : B * (4 * exp (cutoff d/2)) < B * (4 * exp (d/2)) := by
    rw [show cutoff d = reach B d from rfl,reach_eq hb (by linarith)]
    have e : 300 * localScale * exp (d/2) ≤ B * exp (d/2) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hp.le (one_le_pow₀ he)) (exp_pos _).le
    linarith only [hD d hd, e,mul_pos hb (exp_pos (d/2))]
  exact (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp
    (exp_lt_exp.mp (lt_of_mul_lt_mul_left
      (lt_of_mul_lt_mul_left hh hb.le) (by norm_num : (0:ℝ) ≤ 4)))
def cost0 := (8:ℝ) * width * ((log 4 + 4) * exp 1)
theorem combo (P : Palette) (R : Tracks S θ) (χ : Color) (x y i t : ℝ) (a : Two)
    (hi : |i| = 1) :
    bankPair S P X x y t a + angular P R χ x y i t a ≤ baseScore P X R χ x y t a + cost0 := by
  rw [bank_scale S P X x y t a,baseScore,add_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) ?_
  have hh : angular P R χ x y i t a - i * Short.first P R χ (t+x) (t+y) a ≤ cost0 :=
    (abs_le.mp (Short.square P R χ x y i t a hi)).2
  have hf := le_abs_self (i * Short.first P R χ (t+x) (t+y) a)
  rw [abs_mul, hi, one_mul] at hf
  linarith only [hh,hf]
def ordinary (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ P : Palette, P.cap ≤ 4*X^4 → P.n ≤ exp (2*X) →
    ∃ R : Tracks S θ, ∀ d : ℝ, X ≤ d → plain P d R χ
theorem absorb (P : Palette) (R : Tracks S θ) (χ : Color) (hx : 1 ≤ X)
    (h : ∀ d : ℝ, X ≤ d → plain P d R χ) :
    ∃ G : ℝ, ∀ g ≥ G, ∀ u v i t : ℝ, ∀ a : Two, |v-u| ≤ X → |i| = 1 →
      exp (-g/2) * (bankPair S P X (u-g) v t a + angular P R χ (u-g) v i t a) ≤ 1 := by
  obtain ⟨D,hD⟩ := eventually_atTop.1 cutoff_small
  let δ := (exp (X / 2))⁻¹
  obtain ⟨A,hA⟩ := pow_absorb 22 10 (show 0 < δ by unfold δ; positivity)
  refine ⟨max (max D A) (max X (max 101 cost0)) + X,?_⟩
  intro g hg u v i t a e hi
  let d := v - (u-g)
  have big : max (max D A) (max X (max 101 cost0)) ≤ d := by
    unfold d; linarith [(abs_le.mp e).1]
  obtain ⟨⟨ed,ea⟩,ex,eu,ec⟩ := (and_congr max_le_iff
    (max_le_iff.trans (and_congr_right fun _ => max_le_iff))).mp (max_le_iff.mp big)
  have hd : 100 < d := by linarith
  have a0 := at_distance P R χ (x := u-g) (y := v) (h d ex) hd (hD d ed) t a
    (show 0 ≤ X by linarith) ex
  have c := combo (X := X) P R χ (u-g) v i t a hi
  have e0 : cost0 ≤ d^10 := ec.trans (le_self_pow₀ (by linarith) (by decide))
  have pair : bankPair S P X (u-g) v t a + angular P R χ (u-g) v i t a ≤ 22*d^10 := by
    change baseScore P X R χ (u-g) v t a ≤ 21 * d^10 at a0
    linarith only [a0,c,e0]
  apply (mul_le_mul_of_nonneg_left (pair.trans (hA d ea)) (exp_pos (-g/2)).le).trans
  unfold δ
  rw [← exp_neg, ← exp_add, ← exp_add, exp_le_one_iff]
  unfold d
  linarith [(abs_le.mp e).2]
/-- The same two-point test, at the scale of the translated distance,
    controls both echoes. The diagonal is excluded in the square test. -/
theorem score_of_ordinary (hS : Sᶜ.Finite) (χ : Color) (h : ordinary S θ χ) :
    ScoreTail S θ χ := by
  filter_upwards [h,sorted_no_jitter,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop cost0] with X hx jitter hx1 hx0 P hc hn ζ hz
  obtain ⟨R,hR⟩ := hx P hc hn
  obtain ⟨G,hG⟩ := absorb P R χ hx1 hR
  refine ⟨G,1,one_pos,?_⟩
  intro p _ hp k hk _
  let g := 2 * (k:ℝ) * logp p
  have hg : G ≤ g := by
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    exact hp.le.trans (le_mul_of_one_le_left (logp_pos _).le (by linarith))
  have m (x y i t : ℝ) (a : Two) (e : |y-x| ≤ X) (hi : |i| = 1) :
      bankEcho S P X g x y t a + double (angular P R χ) ζ g x y i t a ≤
        baseScore P X R χ x y t a + 5*X^9 := by
    have sign : |ζ*i| = 1 := by rw [abs_mul,hz,hi,one_mul]
    have f := hG g hg x y (ζ*i) t a e sign
    have r := hG g hg y x (ζ*i) t a.swap (by rwa [abs_sub_comm]) sign
    have b := combo (X := X) P R χ x y i t a hi
    have k0 := hx0.trans (le_self_pow₀ hx1 (by decide : 9 ≠ 0))
    unfold bankEcho double
    linarith only [f,r,b,k0,one_le_pow₀ (n := 9) hx1]
  have est (x y i t : ℝ) (a : Two) (e : |y-x| ≤ X) (hi : |i| = 1) :
      P.sortedScore X R χ ζ g x y i t a + (width^2*0-X⁻¹/4) ≤
        clean P X R χ x y 1 t a + 5*X^9 := by
    apply (jitter S hS P R χ ζ g x y i t a e).trans
    unfold bankSorted angularSorted clean
    split
    · exact m _ _ _ _ _ e hi
    · exact m _ _ _ _ _ (by rwa [abs_sub_comm]) hi
  refine ⟨R,?_⟩
  intro N s x σ hr hs t a
  apply le_trans _ (hR X le_rfl s x hr hs t a)
  apply sum_le_sum
  intro q hq
  obtain ⟨l,r,_⟩ := mem_offDiag.mp hq
  have e : |x q.2-x q.1| ≤ X := abs_le.mpr
    ⟨by linarith [(hr _ l).2,(hr _ r).1],by linarith [(hr _ r).2,(hr _ l).1]⟩
  have j := est (x q.1) (x q.2) (mark true (σ q.1) (σ q.2)) t (a q.1,a q.2) e
    (by unfold mark; split <;> norm_num)
  unfold excess cutoff
  split
  · apply pow_le_pow_left₀ (le_max_right _ _) _ 2
    apply max_le_max _ le_rfl
    dsimp only [g] at j
    linarith only [j]
  · exact le_rfl
end TailSquare
end ShortPhase
end
end

-- ShellTail
section
noncomputable section
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open Filter Real Finset FlipGeo FlipReduction FlipBank
namespace ShortPhase.TailSquare

variable {ι : Type*} {s : Finset ι} {x : ι → ℝ} {X : ℝ}
def bucket (X u v : ℝ) := ⌊(X + v - u)/100⌋₊
def bins (X : ℝ) := range (⌊2*X /100⌋₊ + 1)
theorem buckets (hr : ∀ i ∈ s, x i ∈ Set.Icc 0 X) (h : Spaced s x) {u : ℝ}
    (hu : u ∈ Set.Icc 0 X) :
    Set.InjOn (fun i => bucket X u (x i)) (↑s : Set ι) ∧
    ∀ i ∈ s, bucket X u (x i) ∈ bins X := by
  have base (i) (hi : i ∈ s) : 0 ≤ (X + x i - u)/100 := by
    linarith [(hr i hi).1,hu.2]
  constructor
  · intro i hi j hj e
    have r : (⌊(X+x i-u)/100⌋₊:ℝ) = ⌊(X+x j-u)/100⌋₊ := by
      change bucket X u (x i) = bucket X u (x j) at e
      unfold bucket at e
      rw [e]
    by_contra ne
    apply (h i hi j hj ne).not_ge
    rw [abs_le]
    constructor <;> linarith [Nat.floor_le (base i hi), Nat.floor_le (base j hj),
      Nat.lt_floor_add_one ((X+x i-u)/100),Nat.lt_floor_add_one ((X+x j-u)/100)]
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (by linarith [hu.1,(hr i hi).2])))
theorem bucket_sum (hr : ∀ i ∈ s, x i ∈ Set.Icc 0 X) (h : Spaced s x)
    (E : ι → ι → ℝ) {A : ℝ}
    (row : ∀ i ∈ s, ∃ b : ℕ → ℝ, (∑ k ∈ bins X, b k ^ 2) ≤ A ∧
      ∀ j ∈ s, |E i j| ≤ b (bucket X (x i) (x j))) :
    ∑ p ∈ s.offDiag, (E p.1 p.2)^2 ≤ s.card * A := by
  classical
  calc
    _ ≤ ∑ p ∈ s ×ˢ s, (E p.1 p.2)^2 := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
      intro p hp
      obtain ⟨i,j,_⟩ := mem_offDiag.mp hp
      exact mem_product.mpr ⟨i,j⟩
    _ ≤ ∑ _i ∈ s, A := by
      rw [sum_product]
      refine sum_le_sum fun i hi => ?_
      obtain ⟨b,cap,bnd⟩ := row i hi
      obtain ⟨inj,inc⟩ := buckets hr h (hr i hi)
      apply le_trans _ cap
      calc
        _ ≤ ∑ j ∈ s, (b (bucket X (x i) (x j)))^2 := by
          apply sum_le_sum
          intro j hj
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (bnd j hj) _
        _ = ∑ k ∈ s.image (fun j => bucket X (x i) (x j)), (b k)^2 :=
          by rw [sum_image inj]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr inc)
          (fun _ _ _ => sq_nonneg _)
    _ = _ := by rw [sum_const,nsmul_eq_mul]
variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
def rowBound (C X : ℝ) (P : Palette) (R : Tracks S θ) (χ : Color) : Prop :=
  ∀ u ∈ Set.Icc 0 X, ∀ t : ℝ, ∀ a : Style, ∃ b : ℕ → ℝ,
    (∑ k ∈ bins X, b k ^ 2) ≤ C*X^19 ∧
    ∀ v ∈ Set.Icc 0 X, ∀ c : Style, cutoff X < |u-v| →
      clean P X R χ u v 1 t (a,c) ≤ b (bucket X u v)
def shells (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ P : Palette, P.cap ≤ 4*X^4 → P.n ≤ exp (2*X) →
    ∃ R : Tracks S θ, ∀ d : ℝ, X ≤ d → rowBound C d P R χ
theorem rows_plain {C : ℝ} (hc : 0 < C) :
    ∀ᶠ X : ℝ in atTop, ∀ (P : Palette) (R : Tracks S θ) (χ : Color),
      rowBound C X P R χ → plain P X R χ := by
  filter_upwards [thin_count (ε:=1/(64*C)) (by positivity),eventually_ge_atTop (1:ℝ)]
    with X cnt hx P R χ rows
  intro N s x hr hs t a
  have hX : 0 < X := by linarith
  let F := fun i j => clean P X R χ (x i) (x j) 1 t (a i,a j)
  apply le_trans (b:=(s.card:ℝ) * (C*X^19))
  · apply bucket_sum hr hs.spaced (excess (cutoff X) (20*X^9) x F)
    intro i hi
    obtain ⟨b,k,w⟩ := rows (x i) (hr i hi) t (a i)
    refine ⟨fun n => |b n|,by simpa only [sq_abs] using k,?_⟩
    intro j hj
    unfold excess
    split
    next g =>
      rw [abs_of_nonneg (le_max_right _ _)]
      apply max_le _ (abs_nonneg _)
      exact (sub_le_self _ (by positivity : 0 ≤ 20*X^9)).trans
        ((w (x j) (hr j hj) (a j) g).trans (le_abs_self _))
    · simp
  · refine (mul_le_mul_of_nonneg_right (cnt s x hr hs) (by positivity : 0 ≤ C*X^19)).trans ?_
    apply le_of_eq
    field_simp
    ring
theorem shell_score (hS : Sᶜ.Finite) (χ : Color) (h : shells S θ χ) : ScoreTail S θ χ := by
  apply score_of_ordinary hS
  obtain ⟨C,hC,u⟩ := h
  obtain ⟨A,ha⟩ := eventually_atTop.1 (rows_plain (S:=S) (θ:=θ) hC)
  filter_upwards [u,eventually_ge_atTop A] with X w hx P c n
  obtain ⟨R,b⟩ := w P c n
  exact ⟨R,fun d hd => ha d (hx.trans hd) P R χ (b d hd)⟩
theorem both_shells (h : ∀ e : Env, e.r = 1 → (∃ p, e.seed = AddSubgroup.zmultiples p) →
    ¬e.Untwisted → ∀ S : Set Nat.Primes, (∀ p ∈ S, p ∉ e.bad) → Sᶜ.Finite →
    shells S e.θ e.flip) : FlipGoal ∧ ClearGoal :=
  both fun e r g u S a b => shell_score b e.flip (h e r g u S a b)
end TailSquare
end ShortPhase
end
end

-- FullSquare
section
noncomputable section
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open Filter Real Finset FlipGeo FlipReduction FlipBank MeasureTheory
namespace ShortPhase.TailSquare

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
lemma cutoff_large : Tendsto cutoff atTop atTop := by
  have hp : 0 < 300 * localScale := mul_pos (by norm_num) localScale_pos
  apply tendsto_atTop.2
  intro b
  filter_upwards [tendsto_log_atTop.eventually
    (eventually_ge_atTop ((b + 2 * log (16*(300*localScale))) / 4)),eventually_gt_atTop (0:ℝ)] with X h hX
  unfold cutoff reach
  rw [← mul_assoc (16:ℝ) (300*localScale) (X^8),log_mul (by positivity) (by positivity),log_pow]
  push_cast
  linarith
end TailSquare
end ShortPhase
end
end

-- Origin9
section
noncomputable section
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open Filter Real Finset FlipGeo FlipReduction FlipBank
namespace ShortPhase.TailSquare

open MeasureTheory
variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
theorem bank_center (P : Palette) (q : PPIdx) (x y t : ℝ) (a : Two) :
    bankReward P 1 q x y t a = bankReward P 1 q 0 (y-x) 0 a := by
  have loc (z : ℝ) : z+(t+x) ∈ stripe x y q t ↔ z ∈ stripe 0 (y-x) q 0 := by
    simp only [stripe,Set.mem_Ioc,zero_add,add_min,add_max,
      max_lt_iff,← min_add_add_right, le_min_iff]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩ <;> refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith
  unfold bankReward
  rw [← integral_indicator (show MeasurableSet (stripe x y q t) from measurableSet_Ioc),
      ← integral_indicator (show MeasurableSet (stripe 0 (y-x) q 0) from measurableSet_Ioc),
      ← integral_add_right_eq_self _ (t+x)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : z ∈ stripe 0 (y-x) q 0
  · rw [Set.indicator_of_mem ((loc z).mpr h),Set.indicator_of_mem h]
    simp only [zero_add,sub_zero,add_sub_cancel_right,
    show z+(t+x)+shift q-(t+y) = z+shift q-(y-x) by ring]
  · rw [Set.indicator_of_notMem (mt (loc z).mp h),Set.indicator_of_notMem h]
theorem drop_finite (hS : Sᶜ.Finite) :
    ∀ᶠ d : ℝ in atTop, patch S d = patch Set.univ d := by
  have f : {q : PPIdx | q.1 ∈ Sᶜ}.Finite := by
    exact (hS.prod (Set.finite_univ (α:=Bool))).subset fun q h => ⟨h,trivial⟩
  obtain ⟨M,hM⟩ := (f.image shift).bddAbove
  filter_upwards [eventually_gt_atTop (M+1)] with d hd
  ext q
  have mem (A : Set Nat.Primes) : q ∈ patch A d ↔ q.1 ∈ A ∧ |d-shift q| ≤ 1 :=
    Set.Finite.mem_toFinset _
  rw [mem,mem]
  refine ⟨fun t => ⟨trivial,t.2⟩,fun t => ⟨?_,t.2⟩⟩
  by_contra miss
  have le : shift q ≤ M := hM (Set.mem_image_of_mem shift (show q.1 ∈ Sᶜ from miss))
  linarith [(abs_le.mp t.2).2]
theorem center_base (χ : Color) (P : Palette) (X x y t : ℝ) (a : Two)
    (p : patch S (y-x) = patch Set.univ (y-x)) :
    baseScore P X (echoTracks S θ) χ x y t a =
    baseScore P X (echoTracks Set.univ θ) χ 0 (y-x) 0 a := by
  have bank : bankPair S P 1 x y t a = bankPair Set.univ P 1 0 (y-x) 0 a := by
    unfold bankPair
    rw [sub_zero,p]
    apply congrArg (fun z : ℝ => z - P.charge 1 (y-x) a)
    apply sum_congr rfl
    intro q _
    rw [bank_center]
  have fst : Short.first P (echoTracks S θ) χ (t+x) (t+y) a =
      Short.first P (echoTracks Set.univ θ) χ (t+x) (t+y) a := by
    unfold Short.first
    rw [show t+y-(t+x) = y-x by ring,← p]
    apply sum_congr rfl
    intro q hq
    have hp : q.1 ∈ S := ((show q ∈ patch S (y-x) ↔ q.1 ∈ S ∧ |y-x-shift q| ≤ 1
      from Set.Finite.mem_toFinset _).mp (mem_filter.mp hq).1).1
    simp only [clipReward,Tracks.strip,dite_eq_left hp,dite_eq_left (Set.mem_univ q.1)]
    <;> rfl
  unfold baseScore
  rw [bank,fst,Short.origin_first,show t+y-(t+x) = y-x by ring,zero_add,zero_add]
def OriginBound (θ : Nat.Primes → ℝ) (χ : Color) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ P : Palette,
    P.cap ≤ 4*X^4 → P.n ≤ exp (2*X) →
    ∃ b : ℕ → ℝ, (∑ k ∈ bins X, b k ^ 2) ≤ C*X^19 ∧
      ∀ d ∈ Set.Icc (-X) X, cutoff X < |d| → ∀ a : Two,
        baseScore P X (echoTracks Set.univ θ) χ 0 |d| 0 a ≤ b (bucket X 0 d)
theorem from_origin (hS : Sᶜ.Finite) (χ : Color) (h : OriginBound θ χ) :
    shells S θ χ := by
  obtain ⟨C,hc,t⟩ := h
  obtain ⟨M,hm⟩ := eventually_atTop.1 (drop_finite hS)
  obtain ⟨A,ha⟩ := eventually_atTop.1 (t.and (cutoff_large.eventually (eventually_ge_atTop M)))
  refine ⟨C,hc,?_⟩
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop (1:ℝ)] with X hx hx1 P cap hn
  refine ⟨echoTracks S θ,?_⟩
  intro D hd u hu t a
  obtain ⟨w,m⟩ := ha D (hx.trans hd)
  obtain ⟨b,k,r⟩ := w P (cap.trans (by gcongr)) (hn.trans (by gcongr))
  refine ⟨b,k,?_⟩
  intro v hv c cut
  rw [abs_sub_comm] at cut
  have p := hm _ (m.trans cut.le)
  have l := r (v-u) ⟨by linarith [hv.1,hu.2],by linarith [hu.1,hv.2]⟩ cut
  rw [show bucket D u v = bucket D 0 (v-u) by unfold bucket; ring_nf]
  unfold clean
  split
  next a' =>
    rw [abs_of_pos (sub_pos.mpr a')] at l p
    rw [center_base χ P D _ _ t _ p]
    exact l _
  next a' =>
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt a'))] at l p
    rw [center_base χ P D _ _ t _ p]
    exact l _
theorem both_origin (h : ∀ e : Env, e.r = 1 → (∃ p, e.seed = AddSubgroup.zmultiples p) →
    ¬e.Untwisted → OriginBound e.θ e.flip) : FlipGoal ∧ ClearGoal :=
  both_shells fun e r g u _S _ b => from_origin b e.flip (h e r g u)
end TailSquare
end ShortPhase
end
end

-- PrimePair
section
noncomputable section
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open Filter Real Finset FlipGeo FlipReduction FlipBank
namespace ShortPhase.PrimePair
open ShortPhase.PatchSquares ShortPhase.TailSquare

variable {θ : Nat.Primes → ℝ} {X d : ℝ}
def primes (d : ℝ) := (patch Set.univ d).filter (fun q => q.2 = false)
def v (P : Palette) (θ : Nat.Primes → ℝ) (χ : Color) (d : ℝ) (a : Two) (q : PPIdx) :=
  weight q * (hue χ q * clipReward P (echoTracks Set.univ θ) q 0 d 0 a 1)
lemma l2 (P : Palette) (θ : Nat.Primes → ℝ) (χ : Color) (a : Two)
    (hx : 1 ≤ X) (hd : 0 ≤ d) (h : d ≤ X) :
    ∑ q ∈ primes d, v P θ χ d a q ^ 2 ≤ 2000 * X := by
  calc
    _ ≤ ∑ q ∈ primes d, (16 * width)^2 * weight q ^ 2 := by
      apply sum_le_sum
      intro q hq
      have hu : |hue χ q| = 1 := by rw [hue,abs_pow]; split <;> simp
      have m := (clipReward_estimate P (echoTracks Set.univ θ) q 0 d 0 a (Set.mem_univ _) 1).2
      unfold v
      rw [mul_pow,mul_comm (weight q ^ 2)]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [← sq_abs, abs_mul,hu,one_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) (m.trans (by norm_num [width])) _
    _ ≤ ∑ q ∈ patch Set.univ d, (16 * width)^2 * weight q ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ (16*width)^2 * ((d+1)*exp (1/2)*patchScale) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (square_mass _ (by linarith)) (by positivity)
    _ = (d+1)*((16*width)^2 * exp (1/2)*patchScale) := by ring
    _ ≤ 2*X * 1000 := mul_le_mul (by linarith) scale_le
      (mul_nonneg (by positivity) patchScale_pos.le) (by linarith)
    _ = _ := by ring
open scoped Classical
def pairs (P : Palette) (θ : Nat.Primes → ℝ) (χ : Color) (X d : ℝ) (a : Two) :=
  ∑ p ∈ primes d, ∑ q ∈ primes d,
    if nearPrime (radius X) (.inl p) (.inl q) then 0
    else v P θ χ d a p * v P θ χ d a q
theorem first_sq (P : Palette) (θ : Nat.Primes → ℝ) (χ : Color) (a : Two)
    (hx : 200 ≤ X) (hd : 0 ≤ d) (h : d ≤ X) :
    (Short.first P (echoTracks Set.univ θ) χ 0 d a)^2 ≤ pairs P θ χ X d a + 8*X^18 := by
  have xp : 0 ≤ X := by linarith
  have k := remove ((primes d).disjSum (∅ : Finset (PPIdx ⊕ PPIdx))) (radius X)
    (Sum.elim (v P θ χ d a) (fun _ => 0))
  simp only [far,sum_disjSum,sum_empty,add_zero,Sum.elim_inl] at k
  simp only [Short.first,sub_zero]
  change (∑ q ∈ primes d, v P θ χ d a q)^2 ≤ _
  apply k.trans
  unfold pairs
  apply add_le_add le_rfl
  have e := l2 P θ χ a (by linarith : 1 ≤ X) hd h
  apply (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (2*(radius X:ℝ)+1)*6)).trans
  have m : (radius X:ℝ) ≤ X^17 / 10000 := Nat.floor_le (by positivity)
  have r : 45000 ≤ X^17 := by
    apply le_trans (b:=(200:ℝ)^17) (by norm_num)
    gcongr
  linarith only [xp,mul_le_mul_of_nonneg_right m xp, mul_le_mul_of_nonneg_right r xp]
end PrimePair
end ShortPhase
end
end

-- LatePair
section
noncomputable section
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open Filter Real Finset FlipGeo FlipReduction FlipBank
namespace ShortPhase.PrimePair
open ShortPhase.PatchSquares ShortPhase.TailSquare

variable {θ : Nat.Primes → ℝ} {X d : ℝ}
def coeff := 8*width*patchScale
lemma early (P : Palette) (θ : Nat.Primes → ℝ) (χ : Color) (a : Two)
    (hx : 0 < X) (hd : d ≤ 18*log X) :
    |Short.first P (echoTracks Set.univ θ) χ 0 d a| ≤ coeff * X^9 := by
  simp only [Short.first,sub_zero]
  calc
    _ ≤ ∑ q ∈ primes d, |v P θ χ d a q| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ primes d, weight q * (8*width) := by
      apply sum_le_sum
      intro q _
      have hu : |hue χ q| = 1 := by rw [hue,abs_pow]; split <;> simp
      rw [v,abs_mul,abs_mul,hu,one_mul,abs_of_pos (weight_pos q)]
      exact mul_le_mul_of_nonneg_left
        (clipReward_estimate P (echoTracks Set.univ θ) q 0 d 0 a (Set.mem_univ _) 1).2 (weight_pos q).le
    _ ≤ patchScale * exp (d/2) * (8*width) := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by have := width_pos; positivity)
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun q _ _ => (weight_pos q).le)).trans
        (FlipBank.mass_bound _ _)
    _ ≤ patchScale * X^9 * (8*width) := by
      have := patchScale_pos
      have := width_pos
      gcongr
      rw [← Real.le_log_iff_exp_le (by positivity : 0 < X^9),Real.log_pow]
      push_cast
      linarith
    _ = _ := by unfold coeff; ring
end PrimePair
end ShortPhase
end
end

-- ShellPair
section
noncomputable section
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open Filter Real Finset FlipGeo FlipReduction FlipBank
namespace ShortPhase.PrimePair
open ShortPhase.PatchSquares ShortPhase.TailSquare

variable {θ : Nat.Primes → ℝ} {X d : ℝ}
def wave (T y : ℝ) := min (exp (T+100)) (exp y) - min (exp (T+100)) (exp (-y))
def jump (T X : ℝ) (k : ℕ) := 2*(wave T (100*(k+1:ℝ)-X) - wave T (100*k-X))
lemma rise {y d : ℝ} (_l : y ≤ d) (h : d ≤ y+100) :
    exp d ≤ 2*(exp (y+100) - exp y) := by
  have a : 2 * exp y ≤ exp (y+100) := by
    rw [exp_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (100:ℝ)]) (exp_pos _).le
  linarith [exp_le_exp.mpr h]
lemma jump_major (T : ℝ) (h : d ∈ Set.Icc (-X) X) (u : |d| ≤ T) :
    exp |d| ≤ jump T X (bucket X 0 d) := by
  let k := bucket X 0 d
  have l : 100*k - X ≤ d := by
    have m : (k:ℝ) ≤ (X+d-0)/100 := Nat.floor_le (by linarith [h.1])
    linarith
  have r : d ≤ 100*(k+1:ℝ)-X := by
    have m : (X+d-0)/100 < (k:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  obtain ⟨a,b⟩ := abs_le.mp u
  have t : 100*(k+1:ℝ)-X = 100*k-X+100 := by ring
  change exp |d| ≤ 2*(wave T (100*(k+1:ℝ)-X) - wave T (100*k-X))
  unfold wave
  rw [min_eq_right (exp_le_exp.mpr (by linarith)),
    min_eq_right (exp_le_exp.mpr (by linarith)),
    min_eq_right (exp_le_exp.mpr (by linarith)),
    min_eq_right (exp_le_exp.mpr (by linarith))]
  have left := rise l (r.trans_eq t)
  have right := rise (neg_le_neg r) (show -d ≤ -(100*(k+1:ℝ)-X)+100 by linarith)
  rw [← t] at left
  rw [show -(100*(k+1:ℝ)-X)+100 = -(100*k-X) by ring] at right
  rcases le_total 0 d with f|f
  · rw [abs_of_nonneg f]
    linarith [exp_pos (-d)]
  · rw [abs_of_nonpos f]
    linarith [exp_pos d]
lemma jump_sum (X T : ℝ) : ∑ k ∈ bins X, jump T X k ≤ 4*exp (T+100) := by
  let w (k : ℕ) := wave T (100*k-X)
  have m (k : ℕ) : jump T X k = 2*(w (k+1) - w k) := by
    simp [jump,w]
  simp_rw [m]
  rw [← mul_sum,bins,sum_range_sub]
  unfold w wave
  have n (x : ℝ) : 0 ≤ min (exp (T+100)) (exp x) := by positivity
  generalize (⌊2*X/100⌋₊ + 1) = N
  rw [Nat.cast_zero]
  linarith only [n (100*0-X),n (-(100*(N:ℝ)-X)),
    min_le_left (exp (T+100)) (exp (100*(N:ℝ)-X)),
    min_le_left (exp (T+100)) (exp (-(100*0-X))),
    Nat.cast_zero (R:=ℝ)]
lemma jump_nonneg (T X : ℝ) (k : ℕ) : 0 ≤ jump T X k := by
  have k1 : 100*(k:ℝ)-X ≤ 100*(k+1:ℝ)-X := by linarith
  unfold jump wave
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr (sub_le_sub
    (min_le_min le_rfl (exp_le_exp.mpr k1))
    (min_le_min le_rfl (exp_le_exp.mpr (neg_le_neg k1)))))
lemma first_early (P : Palette) (θ : Nat.Primes → ℝ) (χ : Color) (a : Two)
    (hd : d ∈ Set.Icc (-X) X) (h : |d| ≤ 19*log X) :
    (Short.first P (echoTracks Set.univ θ) χ 0 |d| a)^2 ≤
      coeff^2 * jump (19*log X) X (bucket X 0 d) := by
  have y := early P θ χ a (exp_pos (|d|/18)) (d:=|d|) (by rw [log_exp]; linarith)
  have z := pow_le_pow_left₀ (abs_nonneg _) y 2
  rw [sq_abs,mul_pow,← pow_mul,← exp_nat_mul,show ((9*2:ℕ):ℝ) * (|d|/18) = |d| by push_cast; ring] at z
  exact z.trans (mul_le_mul_of_nonneg_left (jump_major _ hd h) (sq_nonneg _))
def ShellTest (θ : Nat.Primes → ℝ) (χ : Color) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ P : Palette,
    P.cap ≤ 4*X^4 → P.n ≤ exp (2*X) →
    ∃ b r : ℕ → ℝ, (∑ k ∈ bins X, b k ^ 2) ≤ C*X^3 ∧
      (∑ k ∈ bins X, r k ^ 2) ≤ C*X^19 ∧
      ∀ d ∈ Set.Icc (-X) X, cutoff X < |d| → ∀ a : Two,
        bankPair Set.univ P 1 0 |d| 0 a ≤ b (bucket X 0 d) ∧
        (19*log X < |d| → pairs P θ χ X |d| a ≤ r (bucket X 0 d)^2)
def bill (X : ℝ) (b r : ℕ → ℝ) (k : ℕ) :=
  2*(X^16*b k^2 + r k^2 + 8*X^18 + coeff^2 * jump (19*log X) X k)
lemma total {C : ℝ} {b r : ℕ → ℝ} (hx : 200 ≤ X)
    (hb : (∑ k ∈ bins X, b k ^ 2) ≤ C*X^3) (hr : (∑ k ∈ bins X, r k ^ 2) ≤ C*X^19) :
    (∑ k ∈ bins X, (√(bill X b r k))^2) ≤ (4*C+16+8*coeff^2*exp 100)*X^19 := by
  have pos : 0 < X := by linarith
  have n : ((bins X).card:ℝ) ≤ X := by
    rw [bins,card_range]
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ 2*X/100)]
  have j := jump_sum X (19*log X)
  rw [exp_add,show 19*log X = (19:ℕ)*log X by norm_num,exp_nat_mul,exp_log pos] at j
  have nn (k : ℕ) : 0 ≤ bill X b r k := by
    have := jump_nonneg (19*log X) X k
    unfold bill
    positivity
  simp_rw [Real.sq_sqrt (nn _),bill]
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    sum_const,nsmul_eq_mul,← mul_sum]
  push_cast at j
  linarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ X^16),hr,
    mul_le_mul_of_nonneg_right n (by positivity : 0 ≤ X^18),
    mul_le_mul_of_nonneg_left j (sq_nonneg coeff)]
theorem origin_shell {χ : Color} (h : ShellTest θ χ) : OriginBound θ χ := by
  obtain ⟨C,c,t⟩ := h
  refine ⟨4*C+16+8*coeff^2*exp 100,by positivity,?_⟩
  filter_upwards [t,eventually_ge_atTop (200:ℝ)] with X a hx P cap hn
  obtain ⟨b,r,hb,hr,u⟩ := a P cap hn
  refine ⟨fun k => √(bill X b r k),total hx hb hr,?_⟩
  intro d hd cut z
  obtain ⟨l,m⟩ := u d hd cut z
  let k := bucket X 0 d
  have w : (Short.first P (echoTracks Set.univ θ) χ 0 |d| z)^2 ≤
      r k^2 + 8*X^18 + coeff^2*jump (19*log X) X k := by
    rcases le_or_gt |d| (19*log X) with f|f
    · exact (first_early P θ χ z hd f).trans (le_add_of_nonneg_left (by positivity))
    · exact (first_sq P θ χ z hx (abs_nonneg d) (abs_le.mpr hd)).trans
        ((add_le_add_left (m f) _).trans (le_add_of_nonneg_right
          (mul_nonneg (sq_nonneg _) (jump_nonneg _ _ _))))
  have g : (max (bankPair Set.univ P 1 0 |d| 0 z) 0)^2 ≤ b k^2 := by
    rw [← sq_abs (b k)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (l.trans (le_abs_self _)) (abs_nonneg _)) _
  have sq_sum (u v : ℝ) : (u+|v|)^2 ≤ 2*(u^2+v^2) := by
    nlinarith only [sq_nonneg (u-|v|),sq_abs v]
  unfold baseScore
  rw [zero_add,zero_add]
  apply Real.le_sqrt_of_sq_le
  apply (sq_sum _ _).trans
  rw [mul_pow,← pow_mul]
  change 2*(X^16 * _ + _) ≤ 2*(X^16*b k^2 + r k^2 + 8*X^18 + coeff^2 * jump (19*log X) X k)
  linarith only [mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ X^16),w]
theorem both_shell_pair (h : ∀ e : Env, e.r = 1 → (∃ p, e.seed = AddSubgroup.zmultiples p) →
    ¬e.Untwisted → ShellTest e.θ e.flip) : FlipGoal ∧ ClearGoal :=
  both_origin fun e r g u => origin_shell (h e r g u)
end PrimePair
end ShortPhase
end
end

-- Joint9
section
noncomputable section
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open Filter Real Finset FlipGeo FlipReduction FlipBank
namespace ShortPhase.PrimePair
open ShortPhase.PatchSquares ShortPhase.TailSquare

def Remote (θ : Nat.Primes → ℝ) (χ : Color) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ P : Palette,
    P.cap ≤ 4*X^4 → P.n ≤ exp (2*X) →
    ∃ r : ℕ → ℝ,
      (∑ k ∈ bins X, r k ^ 2) ≤ C*X^19 ∧
      ∀ d ∈ Set.Icc (-X) X, cutoff X < |d| → ∀ a : Two,
        (19*log X < |d| → pairs P θ χ X |d| a ≤ r (bucket X 0 d)^2)
theorem join_bound {A : ℝ} (ha : 0 ≤ A) (H : DirectBank.Endpoint A)
    {θ : Nat.Primes → ℝ} {χ : Color} (h : Remote θ χ) : ShellTest θ χ := by
  let B := (3*bank 1)^2 * (2*(4*A+96) + (exp (101/2)+3)*32)
  obtain ⟨C,hC,w⟩ := h
  refine ⟨max C (2*B^2),lt_of_lt_of_le hC (le_max_left _ _),?_⟩
  filter_upwards [w, eventually_ge_atTop (1 : ℝ),
    cutoff_large.eventually (eventually_ge_atTop 100)] with X z hx hg
  intro P cap hn
  obtain ⟨r,R,t⟩ := z P cap hn
  refine ⟨fun _ => B, r, ?_, R.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)), ?_⟩
  · simp only [sum_const, bins, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have m : (⌊2*X/100⌋₊ : ℝ) + 1 ≤ 2*X^3 := by
      have k : X ≤ X^3 := by simpa using (pow_le_pow_right₀ hx (show 1 ≤ (3 : ℕ) by decide))
      linarith [Nat.floor_le (by positivity : 0 ≤ 2*X/100)]
    exact (mul_le_mul_of_nonneg_right m (sq_nonneg B)).trans
      ((show 2*X^3*B^2 = 2*B^2*X^3 by ring).le.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  · intro d hd gap a
    exact ⟨(le_max_left _ _).trans (DirectBank.positive ha H Set.univ P 0 |d| 0 a
      (by rw [sub_zero]; exact lt_of_le_of_lt hg gap)), t d hd gap a⟩
theorem both_remote {A : ℝ} (ha : 0 ≤ A) (H : DirectBank.Endpoint A)
    (h : ∀ e : Env, e.r = 1 → (∃ p, e.seed = AddSubgroup.zmultiples p) →
    ¬e.Untwisted → Remote e.θ e.flip) : FlipGoal ∧ ClearGoal :=
  both_shell_pair fun e r g u => join_bound ha H (h e r g u)
end PrimePair
end ShortPhase
end
end

-- Source9
section
noncomputable section
open Conjectures.Bsd.SeedEc FlipReduction FlipBank
namespace ShortPhase.PrimePair
theorem both_sources
    (hMain : RiemannHypothesis)
    (hstrip : (∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1/2) ↔ RiemannHypothesis)
    (hXi : ∀ {s : ℂ}, xiValue s = 0 ↔ riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1)
    (hReal : ∀ x : ℝ, xiValue (x : ℂ) ≠ 0)
    (hGrouped : riemannZeta (1/2 : ℂ) ≠ 0 →
      (∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1/2) →
      ∃ C : ℝ, 0 < C ∧ DirectBank.Endpoint C)
    (h : ∀ e : Env, e.r = 1 → (∃ p, e.seed = AddSubgroup.zmultiples p) →
    ¬e.Untwisted → Remote e.θ e.flip) : FlipGoal ∧ ClearGoal := by
  have half : riemannZeta (1/2 : ℂ) ≠ 0 := by
    intro hz
    have hv := hReal (1/2)
    push_cast at hv
    exact hv (hXi.mpr ⟨hz, by norm_num, by norm_num⟩)
  obtain ⟨C,hC,H⟩ := hGrouped half (hstrip.mpr hMain)
  exact both_remote hC.le H h
end PrimePair
end ShortPhase
end
end

-- FiniteSym
section
noncomputable section
open Real Finset Filter
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open FlipBank.Angle
namespace FlipRect
/-- Signed Frobenius trace, as an integer. -/
def twistedTrace (e : Env) (p : Nat.Primes) : ℤ :=
  if e.flip p then -e.tr p else e.tr p
private theorem finite_primes_below (Y : ℝ) :
    Set.Finite {p : Nat.Primes | (p.val:ℝ) ≤ Y} :=
  Set.Finite.of_injOn (fun _ hp => Nat.le_floor hp) Subtype.val_injective.injOn
    (Set.finite_Iic ⌊Y⌋₊)
def primesBelow (Y : ℝ) (c : Bool) : Finset Nat.Primes :=
  (finite_primes_below Y).toFinset.filter (fun p => c = true ∨ (p.val:ℝ) < Y)
end FlipRect
end
noncomputable section
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open Filter Real Finset FlipGeo FlipReduction FlipBank FlipRect
namespace FlipHarm
open Polynomial.Chebyshev
def symTrace (n : ℤ) (t : ℝ) : ℝ := (U ℝ n).eval (cos t)
end FlipHarm
end
end
