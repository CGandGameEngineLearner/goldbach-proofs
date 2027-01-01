import Mathlib

noncomputable section

namespace Conjectures.EdgePublic.FerroSingleDeficitEntropy

open Filter Real Set MeasureTheory
open scoped Topology

def pressure (b : ℝ) : ℝ := (2 * Real.pi)^(-(3:ℝ)/2) *
  (∑' j : ℕ, Real.exp (-b*((j:ℝ)+1))/((j:ℝ)+1)^((5:ℝ)/2))

def gauss (a : ℝ) (k : ℕ) := exp (-a * (k : ℝ)^2)

lemma gauss_sandwich {a : ℝ} (ha : 0 < a) :
    Summable (gauss a) ∧ √(π / a) / 2 ≤ ∑' k, gauss a k ∧
    (∑' k : ℕ, gauss a (k+1)) ≤ √(π / a) / 2 := by
  have hanti : AntitoneOn (fun x : ℝ => exp (-a * x^2)) (Ici 0) := by
    intro x hx y _ hxy
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx hxy 2) (by linarith)
  have hi := (integrable_exp_neg_mul_sq ha).integrableOn (s := Ioi 0)
  have hn : ∀ x ∈ Ioi (0:ℝ), 0 ≤ exp (-a * x^2) := fun x _ => (exp_pos _).le
  have hs := hanti.summable_of_integrableOn_Ioi_zero hi hn
  rw [← integral_gaussian_Ioi]
  exact ⟨hs, hanti.integral_le_tsum hs hn, hanti.tsum_add_one_le_integral hi hn⟩

lemma gauss_shift {a : ℝ} (ha : 0 < a) :
    (∑' k, gauss a k) = 1 + ∑' k : ℕ, gauss a (k+1) := by
  rw [(gauss_sandwich ha).1.tsum_eq_zero_add]
  simp [gauss]

def theta (a : ℝ) := ∑' k : ℕ, gauss a (k+1)

def latticeHeat (d : Bool) (a : ℝ) : ℝ :=
  if d then (theta a)^3 else (1 + theta a)^3 - 1

lemma theta_nonneg (a : ℝ) : 0 ≤ theta a :=
  tsum_nonneg fun _ => (exp_pos _).le

lemma latticeHeat_nonneg (d : Bool) (a : ℝ) : 0 ≤ latticeHeat d a := by
  have ht := theta_nonneg a
  cases d
  · exact sub_nonneg.mpr (one_le_pow₀ (by linarith : 1 ≤ 1 + theta a))
  · exact pow_nonneg ht _

lemma latticeHeat_bounds (d : Bool) {a A : ℝ} (ha : 0 < a) (hA : √(π / a) / 2 = A) :
    A^3 - 3*A^2 ≤ latticeHeat d a ∧
    latticeHeat d a ≤ A^3 + 3*A^2 + 3*A := by
  have ht := theta_nonneg a
  have h₁ : A ≤ 1 + theta a :=
    hA ▸ ((gauss_sandwich ha).2.1.trans_eq (gauss_shift ha))
  have h₂ : theta a ≤ A := (gauss_sandwich ha).2.2.trans_eq hA
  have hA₀ : 0 ≤ A := ht.trans h₂
  have hc := pow_le_pow_left₀ ht h₂ 3
  have hs := pow_le_pow_left₀ ht h₂ 2
  have hlow : A^3 - 3*A^2 ≤ (theta a)^3 := by
    have h₃ : 0 ≤ A^2 + A * theta a + (theta a)^2 := by positivity
    have h₄ : A * theta a ≤ A^2 := by nlinarith
    nlinarith only [hs,h₄,mul_nonneg (sub_nonneg.mpr h₁) h₃]
  cases d <;> simp only [latticeHeat, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> nlinarith [sq_nonneg (theta a)]

abbrev Freq3 := ℕ × ℕ × ℕ

def waveSq (d : Bool) (n : Freq3) : ℝ :=
  let k := fun i : ℕ => if d then (i:ℝ)+1 else (i:ℝ)
  (k n.1)^2 + (k n.2.1)^2 + (k n.2.2)^2

def omitMode (d : Bool) (n : Freq3) : Prop := d = false ∧ n = (0,0,0)

instance (d : Bool) (n : Freq3) : Decidable (omitMode d n) := by
  unfold omitMode
  infer_instance

lemma waveSq_pos (d : Bool) (n : Freq3) (hn : ¬omitMode d n) : 0 < waveSq d n := by
  rcases n with ⟨x,y,z⟩
  cases d
  · simp only [omitMode, true_and, Prod.mk.injEq] at hn
    simp only [waveSq, Bool.false_eq_true, ↓reduceIte]
    rcases Nat.eq_zero_or_pos x with hx | hx
    · rcases Nat.eq_zero_or_pos y with hy | hy
      · have hz : 0 < z := Nat.pos_of_ne_zero (fun h => hn ⟨hx, hy, h⟩)
        positivity
      · positivity
    · positivity
  · simp only [waveSq, ↓reduceIte]
    positivity

private lemma sumPair_nonneg {α β : Type} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ y, 0 ≤ g y) :
    HasSum (fun xy : α × β => f xy.1 * g xy.2) ((∑' x, f x) * (∑' y, g y)) := by
  have hs := Summable.mul_of_nonneg hf hg hf₀ hg₀
  exact hs.hasSum_iff.mpr (hf.tsum_mul_tsum hg hs).symm

private lemma gauss_triple {a : ℝ} (ha : 0 < a) (d : Bool) :
    HasSum (fun n : Freq3 => exp (-a * waveSq d n))
      ((if d then theta a else 1 + theta a)^3) := by
  let f := fun k : ℕ => if d then gauss a (k+1) else gauss a k
  have hf : Summable f := by
    cases d
    · exact (gauss_sandwich ha).1
    · exact (summable_nat_add_iff 1).mpr (gauss_sandwich ha).1
  have hn : ∀ i, 0 ≤ f i := by
    intro i
    unfold f gauss
    split <;> exact (exp_pos _).le
  have hv : (∑' i, f i) = if d then theta a else 1 + theta a := by
    cases d
    · exact gauss_shift ha
    · rfl
  have hp := sumPair_nonneg hf hf hn hn
  have ht := sumPair_nonneg hf hp.summable hn (fun y => mul_nonneg (hn y.1) (hn y.2))
  rw [hp.tsum_eq, hv, ← mul_assoc, ← sq, ← pow_succ] at ht
  convert ht using 1
  ext ⟨i,j,k⟩
  cases d <;> simp [waveSq, f, gauss, mul_add, exp_add, mul_assoc]

def waveWeight (d : Bool) (a : ℝ) (n : Freq3) : ℝ :=
  if omitMode d n then 0 else exp (-a * waveSq d n)

lemma latticeHeat_sum {a : ℝ} (ha : 0 < a) (d : Bool) :
    HasSum (waveWeight d a) (latticeHeat d a) := by
  cases d
  · have h0 : HasSum (fun n : Freq3 => if n = (0,0,0) then (1:ℝ) else 0) 1 :=
      hasSum_ite_eq _ _
    convert (gauss_triple ha false).sub h0 using 1
    ext n
    by_cases hn : n = (0,0,0) <;> simp [waveWeight, omitMode, hn, waveSq]
    rfl
  · exact gauss_triple ha true

def spacing (c F : ℝ) := c * π^2 / (2 * F^2)

def freqIntegral (c : ℝ) (j : ℕ) := 1 / √(2*π*c*((j:ℝ)+1))

def seriesWeight (b : ℝ) (j : ℕ) := exp (-b*((j:ℝ)+1)) / ((j:ℝ)+1)

lemma spacing_pos {c F : ℝ} (hc : 0 < c) (hF : 0 < F) : 0 < spacing c F := by
  unfold spacing
  positivity

lemma integral_spacing {c F : ℝ} (hc : 0 < c) (hF : 0 < F) (j : ℕ) :
    √(π / (((j:ℝ)+1) * spacing c F)) / 2 = F * freqIntegral c j := by
  have hp := pi_pos
  unfold spacing freqIntegral
  have hf : 0 < 2*π*c*((j:ℝ)+1) := by positivity
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [div_pow, sq_sqrt (by positivity), mul_pow, div_pow, sq_sqrt hf.le]
  field_simp

lemma freqIntegral_pow {c : ℝ} (hc : 0 < c) (j k : ℕ) :
    (freqIntegral c j)^k / ((j:ℝ)+1) =
      (2*π*c)^(-(k:ℝ)/2) / ((j:ℝ)+1)^((k:ℝ)/2+1) := by
  have ht : 0 < (j:ℝ)+1 := by positivity
  have hp : 0 < 2*π*c := by positivity
  rw [freqIntegral, one_div, sqrt_eq_rpow, mul_rpow hp.le ht.le, inv_pow, mul_pow,
      ← rpow_mul_natCast hp.le, ← rpow_mul_natCast ht.le,
      show (1:ℝ)/2*k = (k:ℝ)/2 by ring, neg_div, rpow_neg hp.le, rpow_add ht, rpow_one]
  simp only [div_eq_mul_inv, mul_inv, mul_assoc]

def seriesMoment (b c : ℝ) (k j : ℕ) := seriesWeight b j * freqIntegral c j ^ k

lemma moment_eq {c : ℝ} (hc : 0 < c) (b : ℝ) (k j : ℕ) :
    seriesMoment b c k j = (2*π*c)^(-(k:ℝ)/2) *
      (exp (-b*((j:ℝ)+1)) / ((j:ℝ)+1)^((k:ℝ)/2+1)) := by
  unfold seriesMoment seriesWeight
  rw [div_mul_eq_mul_div, mul_div_assoc, freqIntegral_pow hc]
  ring

lemma summable_moment {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) {k : ℕ} (hk : 0 < k) :
    Summable (seriesMoment b c k) := by
  let p := (k:ℝ)/2+1
  have hp : 1 < p := by
    have : 0 < (k:ℝ) := by exact_mod_cast hk
    unfold p
    linarith
  have hsum : Summable (fun j : ℕ => 1 / ((j:ℝ)+1)^p) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (summable_one_div_nat_rpow.mpr hp)
  have hs : Summable (fun j : ℕ => exp (-b*((j:ℝ)+1)) / ((j:ℝ)+1)^p) := by
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hsum
    exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))) (by positivity)
  exact (hs.mul_left ((2*π*c)^(-(k:ℝ)/2))).congr (fun j => (moment_eq hc b k j).symm)

lemma moment_three {c : ℝ} (hc : 0 < c) (b : ℝ) :
    ∑' j, seriesMoment b c 3 j = c^(-(3:ℝ)/2) * pressure b := by
  simp_rw [moment_eq hc b]
  rw [tsum_mul_left, pressure, mul_rpow (by positivity) hc.le]
  norm_num
  ring

def heatTerm (d : Bool) (b c F : ℝ) (j : ℕ) :=
  seriesWeight b j * latticeHeat d (((j:ℝ)+1)*spacing c F)

lemma heatTerm_nonneg (d : Bool) (b c F : ℝ) (j : ℕ) : 0 ≤ heatTerm d b c F j := by
  apply mul_nonneg _ (latticeHeat_nonneg _ _)
  unfold seriesWeight
  positivity

lemma heatTerm_bounds (d : Bool) (b : ℝ) {c F : ℝ} (hc : 0 < c) (hF : 0 < F) (j : ℕ) :
    F^3 * seriesMoment b c 3 j - 3*F^2 * seriesMoment b c 2 j ≤ heatTerm d b c F j ∧
    heatTerm d b c F j ≤ F^3 * seriesMoment b c 3 j +
      3*F^2 * seriesMoment b c 2 j + 3*F * seriesMoment b c 1 j := by
  have h := spacing_pos hc hF
  obtain ⟨hlo,hhi⟩ := latticeHeat_bounds d (by positivity) (integral_spacing hc hF j)
  have hw : 0 ≤ seriesWeight b j := by unfold seriesWeight; positivity
  unfold heatTerm seriesMoment
  constructor
  · exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hlo hw)
  · exact le_trans (mul_le_mul_of_nonneg_left hhi hw) (le_of_eq (by ring))

lemma summable_heatTerm (d : Bool) {b c F : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hF : 0 < F) :
    Summable (heatTerm d b c F) := by
  refine Summable.of_nonneg_of_le (heatTerm_nonneg _ _ _ _)
    (fun j => (heatTerm_bounds d b hc hF j).2) ?_
  exact (((summable_moment hb hc (by decide : 0 < 3)).mul_left (F^3)).add
    ((summable_moment hb hc (by decide : 0 < 2)).mul_left (3*F^2))).add
    ((summable_moment hb hc (by decide : 0 < 1)).mul_left (3*F))

def momentSum (b c : ℝ) (k : ℕ) := ∑' j, seriesMoment b c k j

lemma heatSum_bounds (d : Bool) {b c F : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hF : 0 < F) :
    c^(-(3:ℝ)/2) * pressure b - 3 * momentSum b c 2 / F ≤
      (∑' j, heatTerm d b c F j) / F^3 ∧
    (∑' j, heatTerm d b c F j) / F^3 ≤
      c^(-(3:ℝ)/2) * pressure b + 3 * momentSum b c 2 / F + 3 * momentSum b c 1 / F^2 := by
  have h₃ := (summable_moment hb hc (by decide : 0 < 3)).hasSum.mul_left (F^3)
  have h₂ := (summable_moment hb hc (by decide : 0 < 2)).hasSum.mul_left (3*F^2)
  have h₁ := (summable_moment hb hc (by decide : 0 < 1)).hasSum.mul_left (3*F)
  have hl := h₃.sub h₂
  have hu := (h₃.add h₂).add h₁
  have hs := summable_heatTerm d hb hc hF
  have x := hl.summable.tsum_le_tsum (fun j => (heatTerm_bounds d b hc hF j).1) hs
  have y := hs.tsum_le_tsum (fun j => (heatTerm_bounds d b hc hF j).2) hu.summable
  rw [hl.tsum_eq, moment_three hc] at x
  rw [hu.tsum_eq, moment_three hc] at y
  unfold momentSum
  constructor
  · refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right x (by positivity : 0 ≤ F^3))
    field_simp
  · refine le_trans (div_le_div_of_nonneg_right y (by positivity : 0 ≤ F^3)) (le_of_eq ?_)
    field_simp

def modeLog (d : Bool) (b c F : ℝ) (n : Freq3) : ℝ :=
  if omitMode d n then 0 else -log (1 - exp (-b - spacing c F * waveSq d n))

def modeTerm (d : Bool) (b c F : ℝ) (j : ℕ) (n : Freq3) : ℝ :=
  seriesWeight b j * waveWeight d (((j:ℝ)+1)*spacing c F) n

lemma modeTerm_nonneg (d : Bool) (b c F : ℝ) (j : ℕ) (n : Freq3) :
    0 ≤ modeTerm d b c F j n := by
  unfold modeTerm seriesWeight waveWeight
  split <;> positivity

lemma modeLog_sum (d : Bool) {b c F : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hF : 0 < F)
    (n : Freq3) :
    HasSum (fun j => modeTerm d b c F j n) (modeLog d b c F n) := by
  by_cases hn : omitMode d n
  · simp [modeTerm, modeLog, waveWeight, hn, hasSum_zero]
  let y := -b - spacing c F * waveSq d n
  have he : |exp y| < 1 := by
    rw [abs_of_pos (exp_pos _), exp_lt_one_iff]
    exact sub_neg.mpr ((neg_nonpos.mpr hb).trans_lt (mul_pos (spacing_pos hc hF) (waveSq_pos d n hn)))
  have heq : (fun j => modeTerm d b c F j n) =
      fun j : ℕ => exp y ^ (j+1) / ((j:ℝ)+1) := by
    ext j
    simp only [modeTerm, seriesWeight, waveWeight, ite_eq_right hn, ← exp_nat_mul,
      Nat.cast_add, Nat.cast_one, div_mul_eq_mul_div, ← exp_add]
    unfold y
    congr 2
    ring
  rw [heq, modeLog, ite_eq_right hn]
  exact hasSum_pow_div_log_of_abs_lt_one he

lemma heatTerm_sum (d : Bool) (b : ℝ) {c F : ℝ} (hc : 0 < c) (hF : 0 < F) (j : ℕ) :
    HasSum (modeTerm d b c F j) (heatTerm d b c F j) := by
  have h := spacing_pos hc hF
  exact (latticeHeat_sum (a := ((j:ℝ)+1)*spacing c F) (by positivity) d).mul_left (seriesWeight b j)

lemma modeTerm_summable (d : Bool) {b c F : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hF : 0 < F) :
    Summable (Function.uncurry (modeTerm d b c F)) := by
  refine (summable_prod_of_nonneg (f := Function.uncurry (modeTerm d b c F))
    (fun p => modeTerm_nonneg d b c F p.1 p.2)).2 ⟨fun j => (heatTerm_sum d b hc hF j).summable, ?_⟩
  exact (summable_heatTerm d hb hc hF).congr (fun j => (heatTerm_sum d b hc hF j).tsum_eq.symm)

lemma modeLog_hasSum (d : Bool) {b c F : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hF : 0 < F) :
    HasSum (modeLog d b c F) (∑' j, heatTerm d b c F j) := by
  have h := modeTerm_summable d hb hc hF
  have hs : Summable (modeLog d b c F) :=
    h.prod_symm.prod.congr (fun n => (modeLog_sum d hb hc hF n).tsum_eq)
  rw [hs.hasSum_iff]
  calc
    _ = ∑' n, ∑' j, modeTerm d b c F j n :=
      tsum_congr (fun n => (modeLog_sum d hb hc hF n).tsum_eq.symm)
    _ = ∑' j, ∑' n, modeTerm d b c F j n := h.tsum_comm
    _ = ∑' j, heatTerm d b c F j := tsum_congr fun j => (heatTerm_sum d b hc hF j).tsum_eq

def neumannLog (b c F : ℝ) := ∑' n, modeLog false b c F n

def dirichletLog (b c F : ℝ) := ∑' n, modeLog true b c F n

lemma log_bounds (d : Bool) {b c F : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hF : 0 < F) :
    c^(-(3:ℝ)/2) * pressure b - 3 * momentSum b c 2 / F ≤
      (∑' n, modeLog d b c F n) / F^3 ∧
    (∑' n, modeLog d b c F n) / F^3 ≤
      c^(-(3:ℝ)/2) * pressure b + 3 * momentSum b c 2 / F + 3 * momentSum b c 1 / F^2 := by
  rw [(modeLog_hasSum d hb hc hF).tsum_eq]
  exact heatSum_bounds d hb hc hF

theorem log_limit (d : Bool) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) :
    Tendsto (fun F : ℝ => (∑' n, modeLog d b c F n) / F^3) atTop
      (𝓝 (c^(-(3:ℝ)/2) * pressure b)) := by
  have h₁ : Tendsto (fun F : ℝ => 3 * momentSum b c 1 / F^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have h₂ : Tendsto (fun F : ℝ => 3 * momentSum b c 2 / F) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h₃ : Tendsto (fun _ : ℝ => c^(-(3:ℝ)/2) * pressure b) atTop
      (𝓝 (c^(-(3:ℝ)/2) * pressure b)) := tendsto_const_nhds
  have hlo := h₃.sub h₂
  have hhi := (h₃.add h₂).add h₁
  rw [sub_zero] at hlo
  rw [add_zero, add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with F hF using (log_bounds d hb hc hF).1
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with F hF using (log_bounds d hb hc hF).2

theorem neumannLog_limit {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) :
    Tendsto (fun F : ℝ => neumannLog b c F / F^3) atTop
      (𝓝 (c^(-(3:ℝ)/2) * pressure b)) := log_limit false hb hc

theorem dirichletLog_limit {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) :
    Tendsto (fun F : ℝ => dirichletLog b c F / F^3) atTop
      (𝓝 (c^(-(3:ℝ)/2) * pressure b)) := log_limit true hb hc

lemma pressure_eq_series (b : ℝ) :
    pressure b = ∑' j, seriesMoment b 1 3 j := by
  rw [moment_three (by norm_num : (0:ℝ) < 1)]
  simp

lemma pressure_pos {b : ℝ} (hb : 0 ≤ b) : 0 < pressure b := by
  rw [pressure_eq_series]
  have hs := summable_moment hb (by norm_num : (0:ℝ) < 1) (by decide : 0 < 3)
  have hpos : ∀ j, 0 < seriesMoment b 1 3 j := by
    intro j
    unfold seriesMoment seriesWeight freqIntegral
    positivity
  exact (hpos 0).trans_le (hs.le_tsum 0 (fun j _ => (hpos j).le))

lemma pressure_continuousOn : ContinuousOn pressure (Set.Ici 0) := by
  rw [show pressure = (fun b => ∑' j, seriesMoment b 1 3 j) from funext pressure_eq_series]
  refine continuousOn_tsum (f := fun j b => seriesMoment b 1 3 j)
    (fun j => ?_) (summable_moment (le_refl 0) (by norm_num : (0:ℝ) < 1)
      (by decide : 0 < 3)) ?_
  · unfold seriesMoment seriesWeight
    exact (by fun_prop (disch := positivity) : Continuous (fun b : ℝ =>
      exp (-b*((j:ℝ)+1)) / ((j:ℝ)+1) * freqIntegral 1 j ^ 3)).continuousOn
  · intro j b hb
    change 0 ≤ b at hb
    unfold seriesMoment seriesWeight freqIntegral
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity)
    rw [neg_zero, zero_mul, exp_zero]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

lemma pressure_continuous : ContinuousWithinAt pressure (Set.Ici 0) 0 :=
  pressure_continuousOn 0 (Set.self_mem_Ici)

def modeExponent (d : Bool) (b c F : ℝ) (n : Freq3) :=
  -b - spacing c F * waveSq d n

lemma modeExponent_neg {d : Bool} {b c F : ℝ} (hb : 0 ≤ b) (hc : 0 < c)
    (hF : 0 < F) {n : Freq3} (hn : ¬omitMode d n) : modeExponent d b c F n < 0 :=
  sub_neg.mpr ((neg_nonpos.mpr hb).trans_lt (mul_pos (spacing_pos hc hF) (waveSq_pos d n hn)))

lemma modeLog_nonneg (d : Bool) {b c F : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hF : 0 < F)
    (n : Freq3) : 0 ≤ modeLog d b c F n := by
  rw [← (modeLog_sum d hb hc hF n).tsum_eq]
  exact tsum_nonneg fun j => modeTerm_nonneg _ _ _ _ j _

def occupancyZ (s : Finset Freq3) (K : ℕ) (w : Freq3 → ℝ) :=
  ∑ i : s → Fin (K+1), exp (∑ n : s, (i n : ℝ) * w n)

lemma occupancyZ_pos (s : Finset Freq3) (K : ℕ) (w : Freq3 → ℝ) :
    0 < occupancyZ s K w := by
  unfold occupancyZ
  exact Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

lemma occupancyZ_eq (s : Finset Freq3) (K : ℕ) (w : Freq3 → ℝ) :
    occupancyZ s K w =
      ∏ n ∈ s, ∑ i ∈ Finset.range (K+1), exp (w n) ^ i := by
  rw [← Finset.prod_coe_sort]
  simp_rw [← Fin.sum_univ_eq_sum_range]
  rw [Fintype.prod_sum (κ := fun _ : s => Fin (K+1)) (fun n i => exp (w n) ^ (i : ℕ))]
  unfold occupancyZ
  simp_rw [exp_sum, exp_nat_mul]

lemma log_occupancyZ_eq (s : Finset Freq3) (K : ℕ) (w : Freq3 → ℝ) :
    log (occupancyZ s K w) =
      ∑ n ∈ s, log (∑ i ∈ Finset.range (K+1), exp (w n) ^ i) := by
  rw [occupancyZ_eq]
  refine log_prod (fun n _ => ne_of_gt ?_)
  exact Finset.sum_pos (fun _ _ => by positivity) ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩

lemma log_geometric_le {w : ℝ} (hw : w < 0) (K : ℕ) :
    log (∑ i ∈ Finset.range (K+1), exp w ^ i) ≤ -log (1 - exp w) := by
  have hg := hasSum_geometric_of_lt_one (exp_pos w).le (exp_lt_one_iff.mpr hw)
  rw [← log_inv, ← hg.tsum_eq]
  apply log_le_log
  · exact Finset.sum_pos (fun _ _ => by positivity) ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
  · exact hg.summable.sum_le_tsum _ (fun _ _ => by positivity)

lemma log_occupancyZ_le {d : Bool} {b c F : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hF : 0 < F)
    {s : Finset Freq3} (hs : ∀ n ∈ s, ¬omitMode d n) (K : ℕ) :
    log (occupancyZ s K (modeExponent d b c F)) ≤ ∑ n ∈ s, modeLog d b c F n := by
  rw [log_occupancyZ_eq]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [modeLog, ite_eq_right (hs n hn)]
  exact log_geometric_le (modeExponent_neg hb hc hF (hs n hn)) K

theorem neumann_upper_occupancy {b c F : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hF : 0 < F)
    {s : Finset Freq3} (hs : (0,0,0) ∉ s) (K : ℕ) :
    log (occupancyZ s K (modeExponent false b c F)) ≤ neumannLog b c F := by
  have hs' : ∀ n ∈ s, ¬omitMode false n := fun _ hn h => hs (h.2 ▸ hn)
  refine le_trans (log_occupancyZ_le hb hc hF hs' K) ?_
  exact (modeLog_hasSum false hb hc hF).summable.sum_le_tsum s
    (fun n _ => modeLog_nonneg false hb hc hF n)

lemma log_occupancyZ_tendsto {d : Bool} {b c F : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hF : 0 < F)
    {s : Finset Freq3} (hs : ∀ n ∈ s, ¬omitMode d n) :
    Tendsto (fun K => log (occupancyZ s K (modeExponent d b c F))) atTop
      (𝓝 (∑ n ∈ s, modeLog d b c F n)) := by
  simp_rw [log_occupancyZ_eq]
  refine tendsto_finsetSum s fun n hn => ?_
  have hx := exp_lt_one_iff.mpr (modeExponent_neg hb hc hF (hs n hn))
  have hg := hasSum_geometric_of_lt_one (exp_pos _).le hx
  rw [modeLog, ite_eq_right (hs n hn), ← log_inv]
  exact (hg.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).log
    (inv_ne_zero (sub_pos.mpr hx).ne')

lemma dirichlet_lower_eventually {b c F ε : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hF : 0 < F)
    (he : 0 < ε) :
    ∀ᶠ s : Finset Freq3 in atTop, ∀ᶠ K : ℕ in atTop,
      dirichletLog b c F - ε < log (occupancyZ s K (modeExponent true b c F)) := by
  have h : Tendsto (fun s : Finset Freq3 => ∑ n ∈ s, modeLog true b c F n) atTop
      (𝓝 (dirichletLog b c F)) := (modeLog_hasSum true hb hc hF).summable.hasSum
  filter_upwards [h.eventually_const_lt (sub_lt_self _ he)] with s hs
  have hgood : ∀ n ∈ s, ¬omitMode true n := by simp [omitMode]
  exact (log_occupancyZ_tendsto hb hc hF hgood).eventually_const_lt hs

theorem dirichlet_lower_occupancy {b c F ε : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hF : 0 < F)
    (he : 0 < ε) :
    ∃ (s : Finset Freq3) (K : ℕ),
      dirichletLog b c F - ε < log (occupancyZ s K (modeExponent true b c F)) := by
  obtain ⟨s, hs⟩ := (dirichlet_lower_eventually hb hc hF he).exists
  exact ⟨s, hs.exists⟩

theorem neumann_upper_product {b c F : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hF : 0 < F)
    {s : Finset Freq3} (hs : (0,0,0) ∉ s) :
    log (∏ n ∈ s, (1 - exp (modeExponent false b c F n))⁻¹) ≤ neumannLog b c F := by
  have hs' : ∀ n ∈ s, ¬omitMode false n := fun _ hn h => hs (h.2 ▸ hn)
  have hx (n) (hn : n ∈ s) := exp_lt_one_iff.mpr (modeExponent_neg hb hc hF (hs' n hn))
  rw [log_prod (fun n hn => inv_ne_zero (sub_pos.mpr (hx n hn)).ne')]
  refine le_trans (le_of_eq ?_) ((modeLog_hasSum false hb hc hF).summable.sum_le_tsum s
    (fun n _ => modeLog_nonneg false hb hc hF n))
  apply Finset.sum_congr rfl
  intro n hn
  rw [log_inv, modeLog, ite_eq_right (hs' n hn)]
  rfl

lemma bose_log_le {u : ℝ} (hu : 0 < u) :
    -log (1 - exp (-u)) ≤ log (1 + u⁻¹) := by
  have hx : 0 < 1 - exp (-u) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  rw [← log_inv]
  apply log_le_log (inv_pos.mpr hx)
  rw [← one_div, div_le_iff₀ hx, exp_neg]
  have hp := exp_pos u
  field_simp
  nlinarith [add_one_le_exp u]

def dirichletLogDrop (b c F : ℝ) :=
  ∑' n : Freq3, if n = (0,0,0) then (0:ℝ) else modeLog true b c F n

lemma dirichletLogDrop_eq {b c F : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hF : 0 < F) :
    dirichletLogDrop b c F = dirichletLog b c F - modeLog true b c F (0,0,0) := by
  have h := (modeLog_hasSum true hb hc hF).summable.hasSum.sub
    (hasSum_ite_eq (0,0,0) (modeLog true b c F (0,0,0)))
  unfold dirichletLogDrop dirichletLog
  rw [← h.tsum_eq]
  refine tsum_congr fun n => ?_
  by_cases hn : n = (0,0,0) <;> simp [hn]

lemma dirichlet_first_mode {b c F : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hF : 0 < F) :
    modeLog true b c F (0,0,0) ≤ log (1 + (2/(3*c*π^2)) * F^2) := by
  have ha := spacing_pos hc hF
  have hu : 0 < b + spacing c F * 3 := by positivity
  have he : modeLog true b c F (0,0,0) = -log (1 - exp (-(b + spacing c F * 3))) := by
    rw [show -(b + spacing c F * 3) = -b - spacing c F * 3 by ring]
    norm_num [modeLog, omitMode, waveSq]
  rw [he]
  apply le_trans (bose_log_le hu)
  refine log_le_log (by positivity) (add_le_add_right ?_ _)
  apply le_trans (inv_anti₀ (by positivity : 0 < spacing c F * 3)
    (le_add_of_nonneg_left hb))
  unfold spacing
  exact le_of_eq (by field_simp)

lemma dirichlet_first_mode_log_bound {b c F : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hF : 1 ≤ F) :
    modeLog true b c F (0,0,0) ≤ log (1 + 2/(3*c*π^2)) + 2 * log F := by
  have hf : 0 < F := lt_of_lt_of_le zero_lt_one hF
  refine (dirichlet_first_mode hb hc hf).trans ?_
  rw [← show log (F^2) = 2 * log F by norm_num [log_pow], ← log_mul (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  nlinarith [one_le_pow₀ hF (n := 2)]

theorem dirichletLogDrop_limit {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) :
    Tendsto (fun F : ℝ => dirichletLogDrop b c F / F^3) atTop
      (𝓝 (c^(-(3:ℝ)/2) * pressure b)) := by
  have hx : Tendsto (fun F : ℝ => modeLog true b c F (0,0,0) / F^3) atTop (𝓝 0) := by
    have hh : Tendsto (fun F : ℝ => (2/(3*c*π^2)) / F) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with F hF
      exact div_nonneg (modeLog_nonneg true hb hc hF _) (by positivity)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with F hF
      have hm := (dirichlet_first_mode hb hc hF).trans (log_le_sub_one_of_pos (by positivity))
      rw [add_sub_cancel_left] at hm
      refine le_trans (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ F^3)) ?_
      exact le_of_eq (by field_simp)
  have h := (dirichletLog_limit hb hc).sub hx
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with F hF
  rw [dirichletLogDrop_eq hb hc hF, sub_div]

section Words

open scoped Classical

variable {I : Type*} {p K : ℕ}

def wordWeight (k : Fin p → I) : ℝ :=
  (∑ τ : Equiv.Perm (Fin p), if k ∘ τ = k then (1 : ℝ) else 0) / p.factorial

lemma wordWeight_nonneg (k : Fin p → I) : 0 ≤ wordWeight k := by
  unfold wordWeight
  positivity

lemma wordWeight_inj {J : Type*} {e : I → J} (he : Function.Injective e)
    (k : Fin p → I) : wordWeight (e ∘ k) = wordWeight k := by
  unfold wordWeight
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h : (e ∘ k) ∘ τ = e ∘ k ↔ k ∘ τ = k :=
    ⟨fun h => funext (fun i => he (congrFun h i)), fun h => by rw [Function.comp_assoc, h]⟩
  simp only [h]

variable [DecidableEq I]

def wordCount (k : Fin p → I) (j : I) : ℕ := ∑ r, if k r = j then 1 else 0

lemma wordCount_le (k : Fin p → I) (j : I) : wordCount k j ≤ p := by
  unfold wordCount
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (f := fun r => if k r = j then 1 else 0) (g := fun _ => (1:ℕ))
    (fun r _ => by split <;> simp)

lemma wordCount_fiber (k : Fin p → I) (j : I) :
    Fintype.card {r // k r = j} = wordCount k j := by
  rw [Fintype.card_subtype, wordCount]
  simp

lemma wordCount_comp (k : Fin p → I) (τ : Equiv.Perm (Fin p)) :
    wordCount (k ∘ τ) = wordCount k :=
  funext fun j => Equiv.sum_comp τ (fun r => if k r = j then 1 else 0)

lemma wordCount_perm (k v : Fin p → I) (h : wordCount k = wordCount v) :
    ∃ τ : Equiv.Perm (Fin p), k ∘ τ = v := by
  let e : ∀ j : I, {r // v r = j} ≃ {r // k r = j} :=
    fun j => Fintype.equivOfCardEq (by rw [wordCount_fiber,wordCount_fiber,h])
  exact ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩

private lemma word_match_sum (k v : Fin p → I) [Fintype I] :
    (if wordCount k = wordCount v then wordWeight k else 0) =
      (∑ τ : Equiv.Perm (Fin p), if k ∘ τ = v then (1:ℝ) else 0) / p.factorial := by
  by_cases h : wordCount k = wordCount v
  · rw [ite_eq_left h, wordWeight]
    obtain ⟨σ,hσ⟩ := wordCount_perm k v h
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun τ => ?_
    have he : k ∘ (Equiv.mulRight σ τ) = v ↔ k ∘ τ = k := by
      rw [← hσ]
      constructor
      · intro he
        funext r
        simpa [Function.comp_apply, Equiv.Perm.mul_apply] using congrFun he (σ.symm r)
      · intro he
        exact congrArg (fun w : Fin p → I => w ∘ σ) he
    by_cases ht : k ∘ τ = k <;> simp only [he,ht, ↓reduceIte]
  · have hn (τ : Equiv.Perm (Fin p)) : k ∘ τ ≠ v :=
      fun he => h ((wordCount_comp k τ).symm.trans (congrArg wordCount he))
    simp [h,hn]

private lemma word_sum_matches (v : Fin p → I) (τ : Equiv.Perm (Fin p)) [Fintype I] :
    (∑ k : Fin p → I, if k ∘ τ = v then (1:ℝ) else 0) = 1 := by
  have he (k : Fin p → I) : k ∘ τ = v ↔ k = v ∘ τ.symm := by
    constructor
    · intro h
      funext r
      simpa using congrFun h (τ.symm r)
    · intro h
      rw [h]
      ext r
      simp
  simp [he]

variable [Fintype I]

lemma wordWeight_fiber (v : Fin p → I) :
    ∑ k : Fin p → I, (if wordCount k = wordCount v then wordWeight k else 0) = 1 := by
  simp_rw [word_match_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [word_sum_matches]
  have hp : (p.factorial : ℝ) ≠ 0 := by positivity
  simp [Fintype.card_perm, hp]

lemma exists_wordCount (m : I → ℕ) (h : ∑ j, m j = p) :
    ∃ v : Fin p → I, wordCount v = m := by
  let e : Fin p ≃ Σ j, Fin (m j) := Fintype.equivOfCardEq (by simp [Fintype.card_sigma, h])
  refine ⟨fun r => (e r).1, ?_⟩
  funext j
  unfold wordCount
  rw [Equiv.sum_comp e (fun q : Σ i, Fin (m i) => if q.1 = j then 1 else 0)]
  rw [Fintype.sum_sigma, Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

lemma wordCount_total (k : Fin p → I) : ∑ j, wordCount k j = p := by
  unfold wordCount
  rw [Finset.sum_comm]
  simp

lemma wordCount_exp (k : Fin p → I) (w : I → ℝ) :
    ∑ j, (wordCount k j : ℝ) * w j = ∑ r, w (k r) := by
  unfold wordCount
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

def countVec (i : I → Fin (K+1)) (j : I) : ℕ := i j

omit [DecidableEq I] in
lemma countVec_total (i : I → Fin (K+1)) : ∑ j, countVec i j ≤ Fintype.card I * K := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (f := countVec i)
    (g := fun _ => K) (fun j _ => Nat.le_of_lt_succ (i j).isLt)

omit [DecidableEq I] [Fintype I] in
lemma countVec_injective : Function.Injective (countVec (I := I) (K := K)) := by
  intro i k h
  exact funext fun j => Fin.ext (congrFun h j)

private lemma word_fiber_sum (m : I → ℕ) (p : ℕ) (w : I → ℝ) :
    (∑ k : Fin p → I, if wordCount k = m then wordWeight k * exp (∑ r, w (k r)) else 0) =
      if (∑ j, m j) = p then exp (∑ j, (m j : ℝ) * w j) else 0 := by
  by_cases h : ∑ j, m j = p
  · rw [ite_eq_left h]
    obtain ⟨v,hv⟩ := exists_wordCount m h
    have he : (∑ k : Fin p → I, if wordCount k = m then wordWeight k else 0) = 1 :=
      hv ▸ wordWeight_fiber v
    nth_rw 1 [← one_mul (exp (∑ j, (m j : ℝ) * w j)), ← he, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : wordCount k = m
    · rw [ite_eq_left hk, ite_eq_left hk, ← hk, wordCount_exp]
    · simp [hk]
  · have hn (k : Fin p → I) : wordCount k ≠ m := by
      intro hk
      exact h (hk ▸ wordCount_total k)
    simp [hn,h]

private lemma countVec_sum (K : ℕ) (k : Fin p → I) (a : ℝ) :
    (∑ i : I → Fin (K+1), if wordCount k = countVec i then a else 0) =
      if (∀ j, wordCount k j ≤ K) then a else 0 := by
  by_cases h : ∀ j, wordCount k j ≤ K
  · let i : I → Fin (K+1) := fun j => ⟨_, Nat.lt_succ_of_le (h j)⟩
    have hi : wordCount k = countVec i := rfl
    have he (v : I → Fin (K+1)) : wordCount k = countVec v ↔ i = v :=
      by rw [hi, countVec_injective.eq_iff]
    simp [he,h]
  · have hn (v : I → Fin (K+1)) : wordCount k ≠ countVec v := by
      intro hv
      exact h fun j => (congrFun hv j).trans_le (Nat.le_of_lt_succ (v j).isLt)
    simp [hn,h]

lemma word_sector_sum (p K : ℕ) (w : I → ℝ) :
    (∑ k : Fin p → I, if (∀ j, wordCount k j ≤ K) then
      wordWeight k * exp (∑ r, w (k r)) else 0) =
    ∑ i : I → Fin (K+1), if (∑ j, countVec i j) = p then
      exp (∑ j, (i j : ℝ) * w j) else 0 := by
  simp_rw [← countVec_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => word_fiber_sum (countVec i) p w

lemma word_range_sum (N K : ℕ) (w : I → ℝ) :
    (∑ p ∈ Finset.range (N+1), ∑ k : Fin p → I, if (∀ j, wordCount k j ≤ K) then
      wordWeight k * exp (∑ r, w (k r)) else 0) =
    ∑ i : I → Fin (K+1), if (∑ j, countVec i j) ≤ N then
      exp (∑ j, (i j : ℝ) * w j) else 0 := by
  simp_rw [word_sector_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

theorem occupancy_le_word_sum (K : ℕ) (w : I → ℝ) :
    (∑ i : I → Fin (K+1), exp (∑ j : I, (i j : ℝ) * w j)) ≤
    ∑ p ∈ Finset.range (Fintype.card I * K + 1), ∑ k : Fin p → I,
      wordWeight k * exp (∑ r, w (k r)) := by
  have he := word_range_sum (Fintype.card I * K) K w
  simp only [countVec_total, ↓reduceIte] at he
  rw [← he]
  refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun k _ => ?_
  split
  · exact le_rfl
  · exact mul_nonneg (wordWeight_nonneg _) (exp_pos _).le

theorem word_sum_le_occupancy (K : ℕ) (w : I → ℝ) :
    (∑ p ∈ Finset.range (K + 1), ∑ k : Fin p → I, wordWeight k * exp (∑ r, w (k r))) ≤
      ∑ i : I → Fin (K+1), exp (∑ j : I, (i j : ℝ) * w j) := by
  refine le_trans (le_of_eq ?_) (le_trans (word_range_sum K K w).le ?_)
  · refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun k _ => ?_
    have he : ∀ j, wordCount k j ≤ K :=
      fun j => (wordCount_le k j).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hp))
    rw [ite_eq_left he]
  · refine Finset.sum_le_sum fun i _ => ?_
    split
    · exact le_rfl
    · exact (exp_pos _).le

end Words

lemma bose_log_nonneg {u : ℝ} (hu : 0 < u) :
    0 ≤ -log (1 - exp (-u)) := by
  have hx := exp_lt_one_iff.mpr (by linarith : -u < 0)
  exact neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr hx.le) (by linarith [exp_pos (-u)]))

lemma bose_log_small {a u : ℝ} (ha : 0 < a) (hau : a ≤ u) :
    -log (1 - exp (-u)) ≤ exp (-u) / (1 - exp (-a)) := by
  have h₁ : 0 < 1 - exp (-a) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have h₂ : 1 - exp (-a) ≤ 1 - exp (-u) := by
    exact sub_le_sub_left (exp_le_exp.mpr (neg_le_neg hau)) _
  have h₃ := h₁.trans_le h₂
  rw [← log_inv]
  refine (log_le_sub_one_of_pos (inv_pos.mpr h₃)).trans ?_
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left (exp_pos (-u)).le h₁ h₂)
  field_simp
  ring

lemma dyadic_decay {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (8:ℝ)^k * exp (-(a * 2^k)) ≤ (24 / a^4) * ((2:ℝ)⁻¹)^k := by
  have h : (a * (2:ℝ)^k)^4 / 24 ≤ exp (a * 2^k) := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp
      (x := a * (2:ℝ)^k) (by positivity) 4
  rw [exp_neg]
  refine le_trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h) (by positivity)) ?_
  rw [show (8:ℝ)^k = ((2:ℝ)^k)^3 by rw [← pow_mul, mul_comm, pow_mul]; norm_num, inv_pow]
  exact le_of_eq (by field_simp)

theorem dyadic_log_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℕ => (8:ℝ)^k * (-log (1 - exp (-(a * 2^k))))) := by
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
  have hp := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith : -a < 0))
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity)
    (bose_log_nonneg (by positivity))) (fun k => ?_) ((hg.mul_left (24/a^4)).div_const (1-exp (-a)))
  have hk : a ≤ a * 2^k := le_mul_of_one_le_right ha.le (one_le_pow₀ (by norm_num))
  refine le_trans (mul_le_mul_of_nonneg_left (bose_log_small ha hk) (by positivity)) ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (dyadic_decay ha k) hp.le

lemma bose_log_large {u : ℝ} (hu : 0 < u) :
    -log (1 - exp (-u)) ≤ 1 + |log u| := by
  refine (bose_log_le hu).trans ?_
  rcases le_total 1 u with h | h
  · have hinv := inv_anti₀ zero_lt_one h
    rw [inv_one] at hinv
    linarith [log_le_sub_one_of_pos (by positivity : 0 < 1 + u⁻¹), abs_nonneg (log u)]
  · rw [show 1 + u⁻¹ = (u+1) / u by field_simp, log_div (by positivity) hu.ne']
    linarith [neg_le_abs (log u), log_le_sub_one_of_pos (by positivity : 0 < u+1)]

lemma dyadic_log_pointwise {a : ℝ} (ha : 0 < a) (j : ℕ) :
    ((8:ℝ)⁻¹)^j * (-log (1 - exp (-(a * ((8:ℝ)⁻¹)^j)))) ≤
      7 * (1 + |log a|) * ((4:ℝ)⁻¹)^j := by
  have h₁ := bose_log_large (by positivity : 0 < a * ((8:ℝ)⁻¹)^j)
  rw [log_mul ha.ne' (by positivity), log_pow, log_inv] at h₁
  have h₂ : |(j:ℝ) * -log 8| ≤ (j:ℝ) * 7 := by
    rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 8))]
    exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)])
      (by positivity)
  have h₃ : 1 + (j:ℝ) ≤ (2:ℝ)^j := by
    have hh := one_add_le_pow_of_two_add_nonneg (by norm_num : (0:ℝ) ≤ 2+1) j
    norm_num at hh
    exact hh
  have h₄ : -log (1 - exp (-(a * ((8:ℝ)⁻¹)^j))) ≤ 7 * (1 + |log a|) * (2:ℝ)^j := by
    have h₅ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 7 * (1 + |log a|))
    nlinarith [abs_add_le (log a) ((j:ℝ) * -log 8), abs_nonneg (log a),
      mul_nonneg (abs_nonneg (log a)) (Nat.cast_nonneg (α := ℝ) j)]
  refine (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ ((8:ℝ)⁻¹)^j)).trans_eq ?_
  rw [mul_comm, mul_assoc, ← mul_pow, show (2:ℝ) * 8⁻¹ = 4⁻¹ by norm_num]

theorem dyadic_log_sum_le {a : ℝ} (ha : 0 < a) (s : Finset ℕ) :
    ∑ j ∈ s, ((8:ℝ)⁻¹)^j * (-log (1 - exp (-(a * ((8:ℝ)⁻¹)^j)))) ≤ 10 * (1 + |log a|) := by
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 4⁻¹) (by norm_num)).mul_left
    (7 * (1 + |log a|))
  refine (Finset.sum_le_sum (fun j _ => dyadic_log_pointwise ha j)).trans
    ((hg.summable.sum_le_tsum s (fun _ _ => by positivity)).trans ?_)
  rw [hg.tsum_eq]
  linarith [abs_nonneg (log a)]

namespace Sizing

def q (N : ℕ → ℕ) (β : ℕ → ℝ) (F : ℝ) (l : ℕ) : ℕ :=
  ⌊(N l : ℝ) / (F * √(β l))⌋₊

def m (N : ℕ → ℕ) (β : ℕ → ℝ) (F : ℝ) (l : ℕ) : ℕ :=
  N l / q N β F l

lemma q_mul_m_le (N : ℕ → ℕ) (β : ℕ → ℝ) (F : ℝ) (l : ℕ) :
    q N β F l * m N β F l ≤ N l := by
  rw [mul_comm]
  exact Nat.div_mul_le_self _ _

variable {N : ℕ → ℕ} {β : ℕ → ℝ} {F : ℝ}

lemma le_q_mul_m_succ {l : ℕ} (hq : 0 < q N β F l) :
    N l ≤ q N β F l * (m N β F l + 1) := by
  have h := Nat.div_add_mod (N l) (q N β F l)
  have hr := Nat.mod_lt (N l) hq
  rw [m, mul_add, mul_one]
  omega

lemma q_tendsto (hR : Tendsto (fun l => (N l : ℝ) / √(β l)) atTop atTop) (hF : 0 < F) :
    Tendsto (q N β F) atTop atTop := by
  refine (tendsto_nat_floor_atTop.comp (hR.atTop_div_const hF)).congr fun l => ?_
  simp [q, div_eq_mul_inv, mul_comm, mul_left_comm]

lemma q_ratio (hR : Tendsto (fun l => (N l : ℝ) / √(β l)) atTop atTop) (hF : 0 < F) :
    Tendsto (fun l => (q N β F l : ℝ) / ((N l : ℝ) / √(β l))) atTop (𝓝 (1 / F)) := by
  refine ((tendsto_nat_floor_mul_div_atTop (by positivity : 0 ≤ 1/F)).comp hR).congr ?_
  intro l
  simp [q, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

lemma q_cube_ratio (hR : Tendsto (fun l => (N l : ℝ) / √(β l)) atTop atTop) (hF : 0 < F) :
    Tendsto (fun l => (q N β F l : ℝ)^3 / (((N l : ℝ) / √(β l))^3)) atTop
      (𝓝 (1 / F^3)) := by
  simpa only [div_pow, one_pow] using (q_ratio hR hF).pow 3

lemma nominal_ratio (hR : Tendsto (fun l => (N l : ℝ) / √(β l)) atTop atTop) (hF : 0 < F) :
    Tendsto (fun l => ((N l : ℝ) / q N β F l) / √(β l)) atTop (𝓝 F) := by
  have h := (q_ratio hR hF).inv₀ (by positivity)
  simp only [inv_div, div_one] at h
  refine h.congr fun l => ?_
  simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

lemma nominal_tendsto (hb : Tendsto β atTop atTop)
    (hR : Tendsto (fun l => (N l : ℝ) / √(β l)) atTop atTop) (hF : 0 < F) :
    Tendsto (fun l => (N l : ℝ) / q N β F l) atTop atTop := by
  have hs := Real.tendsto_sqrt_atTop.comp hb
  refine ((nominal_ratio hR hF).pos_mul_atTop hF hs).congr' ?_
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with l hl
  exact div_mul_cancel₀ _ hl.ne'

lemma m_tendsto (hb : Tendsto β atTop atTop)
    (hR : Tendsto (fun l => (N l : ℝ) / √(β l)) atTop atTop) (hF : 0 < F) :
    Tendsto (m N β F) atTop atTop := by
  refine (tendsto_nat_floor_atTop.comp (nominal_tendsto hb hR hF)).congr fun l => ?_
  exact Nat.floor_div_eq_div (K := ℝ) _ _

lemma m_ratio (hb : Tendsto β atTop atTop)
    (hR : Tendsto (fun l => (N l : ℝ) / √(β l)) atTop atTop) (hF : 0 < F) :
    Tendsto (fun l => (m N β F l : ℝ) / √(β l)) atTop (𝓝 F) := by
  have hn := nominal_tendsto hb hR hF
  have h := (tendsto_nat_floor_div_atTop.comp hn).mul (nominal_ratio hR hF)
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with l hl
  simp only [Function.comp_apply, Nat.floor_div_eq_div, m]
  rw [← mul_div_assoc, div_mul_cancel₀ _ hl.ne']

lemma m_add_ratio (hb : Tendsto β atTop atTop)
    (hR : Tendsto (fun l => (N l : ℝ) / √(β l)) atTop atTop) (hF : 0 < F) (a : ℝ) :
    Tendsto (fun l => ((m N β F l : ℝ) + a) / √(β l)) atTop (𝓝 F) := by
  have h : Tendsto (fun l => a / √(β l)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hb)
  simpa only [add_div, add_zero] using (m_ratio hb hR hF).add h

lemma two_pow_clog_le {r : ℕ} (hr : 0 < r) : 2 ^ Nat.clog 2 r ≤ 2 * r := by
  cases hk : Nat.clog 2 r with
  | zero => simp; omega
  | succ k =>
    have h : 2^k < r := Nat.pow_lt_of_lt_clog (by omega)
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ h.le

lemma eight_pow_clog_le {r : ℕ} (hr : 0 < r) : 8 ^ Nat.clog 2 r ≤ 8 * r^3 := by
  have h := Nat.pow_le_pow_left (two_pow_clog_le hr) 3
  rw [mul_pow, ← pow_mul, Nat.mul_comm _ 3, pow_mul] at h
  exact h

lemma log_ratio_limit {d : ℝ} (hd : 0 < d) :
    Tendsto (fun F : ℝ => (1 + |log (d/F^2)|) / F^3) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun F : ℝ => (1 + |log d|) / F^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0))
  have h₂ : Tendsto (fun F : ℝ => 2 / F^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))
  have h := h₁.add h₂
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with F hF
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with F hF
    have hp : 0 < F := zero_lt_one.trans_le hF
    have ha : |log (d/F^2)| ≤ |log d| + 2 * F := by
      rw [log_div hd.ne' (by positivity), log_pow, Nat.cast_ofNat]
      apply le_trans (abs_sub _ _)
      rw [abs_mul, abs_of_nonneg (log_nonneg hF), abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith [log_le_sub_one_of_pos hp]
    refine le_trans (div_le_div_of_nonneg_right (add_le_add_right ha 1) (by positivity : 0 ≤ F^3)) ?_
    exact le_of_eq (by field_simp; ring)

lemma width_tendsto (hb : Tendsto β atTop atTop)
    (hR : Tendsto (fun l => (N l : ℝ) / √(β l)) atTop atTop) (hF : 0 < F)
    {w : ℕ → ℕ} (hw : ∀ᶠ l in atTop, m N β F l ≤ w l) :
    Tendsto w atTop atTop := tendsto_atTop_mono' _ hw (m_tendsto hb hR hF)

lemma width_ratio (hb : Tendsto β atTop atTop)
    (hR : Tendsto (fun l => (N l : ℝ) / √(β l)) atTop atTop) (hF : 0 < F)
    {w : ℕ → ℕ} (hw : ∀ᶠ l in atTop, m N β F l ≤ w l ∧ w l ≤ m N β F l + 1)
    (a : ℝ) :
    Tendsto (fun l => ((w l : ℝ) + a) / √(β l)) atTop (𝓝 F) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (m_add_ratio hb hR hF a)
    (m_add_ratio hb hR hF (1 + a)) ?_ ?_
  · filter_upwards [hw] with l hl
    exact div_le_div_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hl.1) a) (sqrt_nonneg _)
  · filter_upwards [hw] with l hl
    have h : (w l : ℝ) ≤ m N β F l + 1 := by exact_mod_cast hl.2
    exact div_le_div_of_nonneg_right (by linarith) (sqrt_nonneg _)

lemma q_le_ratio (hF : 0 < F) (N : ℕ → ℕ) (β : ℕ → ℝ) (l : ℕ) :
    (q N β F l : ℝ) ≤ ((N l : ℝ) / √(β l)) / F := by
  unfold q
  rw [show ((N l : ℝ) / √(β l)) / F = (N l : ℝ) / (F * √(β l)) by
    simp [div_eq_mul_inv, mul_comm, mul_left_comm]]
  exact Nat.floor_le (by positivity)

lemma dyadic_cost {l : ℕ} (hF : 0 < F) (hq : 0 < q N β F l) :
    (8:ℝ)^Nat.clog 2 (q N β F l) / (((N l : ℝ) / √(β l))^3) ≤ 8 / F^3 := by
  have hx := q_le_ratio hF N β l
  have hy := lt_of_lt_of_le (Nat.cast_pos.mpr hq) hx
  have hR : 0 < (N l : ℝ) / √(β l) := by
    rw [lt_div_iff₀ hF, zero_mul] at hy
    exact hy
  have hz : (8:ℝ)^Nat.clog 2 (q N β F l) ≤ 8 * (q N β F l : ℝ)^3 := by
    exact_mod_cast eight_pow_clog_le hq
  have h := hz.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hx 3) (by norm_num))
  refine le_trans (div_le_div_of_nonneg_right h (by positivity : 0 ≤ ((N l : ℝ) / √(β l))^3)) ?_
  rw [div_pow]
  rw [div_le_iff₀ (by positivity)]
  exact le_of_eq (by ring)

end Sizing

namespace BoxCut

abbrev Shape := Fin 3 → ℕ

def Splits (u : Shape → ℝ) : Prop :=
  ∀ (L : Shape), (∀ i, 0 < L i) → ∀ (i : Fin 3) (x y : ℕ), 0 < x → 0 < y →
    x+y = L i → u L ≤ u (Function.update L i x) + u (Function.update L i y)

structure Block (m t q l : ℕ) : Prop where
  pos : 0 < q
  limit : q ≤ t
  lower : q * m ≤ l
  upper : l ≤ q * (m+1)

variable {m t q l : ℕ}

lemma Block.side_pos (h : Block m t q l) (hm : 0 < m) : 0 < l :=
  (Nat.mul_pos h.pos hm).trans_le h.lower

lemma Block.side_le (h : Block m t q l) : l ≤ (m+1)*t := by
  rw [Nat.mul_comm]
  exact h.upper.trans (Nat.mul_le_mul_right _ h.limit)

lemma Block.divide (h : Block m (t*2) q l) (ht : 0 < t) (hq : t < q) :
    ∃ x y, x+y = l ∧ Block m t t x ∧ Block m t (q-t) y := by
  have hlo : t*m + (q-t)*m ≤ l := by rw [← Nat.add_mul, Nat.add_sub_of_le hq.le]; exact h.lower
  have hhi : l ≤ t*(m+1) + (q-t)*(m+1) := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hq.le]
    exact h.upper
  let x := min (t*(m+1)) (l - (q-t)*m)
  have h₁ : t*m ≤ t*(m+1) := Nat.mul_le_mul_left t (by omega)
  have h₂ : (q-t)*m ≤ (q-t)*(m+1) := Nat.mul_le_mul_left _ (by omega)
  have h₃ := h.limit
  have hx₁ : x ≤ t*(m+1) := min_le_left _ _
  have hx₂ : x ≤ l-(q-t)*m := min_le_right _ _
  have hx₃ : t*m ≤ x := le_min h₁ (by omega)
  have hx₄ : l-(q-t)*(m+1) ≤ x := le_min (by omega) (by omega)
  exact ⟨x,l-x,by omega,⟨ht,le_rfl,hx₃,hx₁⟩,⟨by omega,by omega,by omega,by omega⟩⟩

def Subadd (g : ℕ → ℝ) : Prop := ∀ x y, 0 < x → 0 < y → g (x+y) ≤ g x + g y

lemma split_axis {A C : ℝ} {g : ℕ → ℝ} (hm : 0 < m) (ht : 0 < t) (hC : 0 ≤ C)
    (hs : Subadd g) (hg : ∀ r n, Block m t r n → g n ≤ (r:ℝ) * A + C)
    (h : Block m (t*2) q l) : g l ≤ (q:ℝ)*A + 2*C := by
  rcases le_or_gt q t with hq | hq
  · exact (hg q l ⟨h.pos,hq,h.lower,h.upper⟩).trans (by linarith)
  obtain ⟨x,y,hxy,hx,hy⟩ := h.divide ht hq
  rw [← hxy]
  refine (hs x y (hx.side_pos hm) (hy.side_pos hm)).trans ?_
  refine (add_le_add (hg t x hx) (hg (q-t) y hy)).trans_eq ?_
  rw [Nat.cast_sub hq.le]
  ring

def rect (x y z : ℕ) : Shape := ![x,y,z]

lemma rect_pos {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ∀ i, 0 < rect x y z i := by
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

variable {v : Shape → ℝ} {x y z : ℕ}

lemma Splits.first (h : Splits v) (hy : 0 < y) (hz : 0 < z) :
    Subadd (fun r => v (rect r y z)) := by
  intro a b ha hb
  have e (r) : Function.update (rect (a+b) y z) 0 r = rect r y z := by
    funext i
    fin_cases i <;> simp [rect]
  have H := h _ (rect_pos (show 0 < a+b by omega) hy hz) 0 a b ha hb rfl
  rw [e, e] at H
  exact H

lemma Splits.second (h : Splits v) (hx : 0 < x) (hz : 0 < z) :
    Subadd (fun r => v (rect x r z)) := by
  intro a b ha hb
  have e (r) : Function.update (rect x (a+b) z) 1 r = rect x r z := by
    funext i
    fin_cases i <;> simp [rect]
  have H := h _ (rect_pos hx (show 0 < a+b by omega) hz) 1 a b ha hb rfl
  rw [e, e] at H
  exact H

lemma Splits.third (h : Splits v) (hx : 0 < x) (hy : 0 < y) :
    Subadd (fun r => v (rect x y r)) := by
  intro a b ha hb
  have e (r) : Function.update (rect x y (a+b)) 2 r = rect x y r := by
    funext i
    fin_cases i <;> simp [rect]
  have H := h _ (rect_pos hx hy (show 0 < a+b by omega)) 2 a b ha hb rfl
  rw [e, e] at H
  exact H

def Covers (m t : ℕ) (B C : ℝ) (f : Shape → ℝ) : Prop :=
  ∀ a b c x y z, Block m t a x → Block m t b y → Block m t c z →
    f (rect x y z) ≤ (a:ℝ) * b * c * B + C

variable {B C : ℝ}

lemma Covers.split (h : Covers m t B C v) (hm : 0 < m) (ht : 0 < t)
    (hC : 0 ≤ C) (hs : Splits v) : Covers m (t*2) B (8*C) v := by
  intro a b c x y z hx hy hz
  refine le_trans (split_axis (A := (b:ℝ)*c*B) (C := 2*(2*C)) hm ht (by positivity)
    (hs.first (hy.side_pos hm) (hz.side_pos hm)) ?_ hx) (le_of_eq (by ring))
  intro a' x' hx'
  refine le_trans (split_axis (A := (a':ℝ)*c*B) (C := 2*C) hm ht (by positivity)
    (hs.second (hx'.side_pos hm) (hz.side_pos hm)) ?_ hy) (le_of_eq (by ring))
  intro b' y' hy'
  refine le_trans (split_axis (A := (a':ℝ)*b'*B) (C := C) hm ht hC
    (hs.third (hx'.side_pos hm) (hy'.side_pos hm)) ?_ hz) (le_of_eq (by ring))
  intro c' z' hz'
  exact (h a' b' c' x' y' z' hx' hy' hz').trans_eq (by ring)

lemma Covers.first (hB : ∀ L, (∀ i, m ≤ L i ∧ L i ≤ m+1) → v L ≤ B) :
    Covers m 1 B 0 v := by
  intro a b c x y z hx hy hz
  have eq1 {r n} (h : Block m 1 r n) : r = 1 := le_antisymm h.limit h.pos
  rw [eq1 hx,eq1 hy,eq1 hz]
  simp only [Nat.cast_one, one_mul, add_zero]
  have h₁ {r n} (h : Block m 1 r n) : m ≤ n ∧ n ≤ m+1 := by
    have := h.lower
    rw [eq1 h,one_mul] at this
    exact ⟨this,by simpa using h.side_le⟩
  apply hB
  intro i
  fin_cases i
  · exact h₁ hx
  · exact h₁ hy
  · exact h₁ hz

def cost (D : ℕ → ℝ) (k : ℕ) : ℝ :=
  (8:ℝ)^k * ∑ j ∈ Finset.range k, D j * ((8:ℝ)⁻¹)^j

lemma cost_nonneg {D : ℕ → ℝ} (hD : ∀ k, 0 ≤ D k) (k : ℕ) : 0 ≤ cost D k := by
  unfold cost
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ => mul_nonneg (hD j) (by positivity))

lemma cost_next {D : ℕ → ℝ} (hD : ∀ k, 0 ≤ D k) (k : ℕ) :
    8 * cost D k + D k ≤ cost D (k+1) := by
  have h : (8:ℝ)^k * ((8:ℝ)⁻¹)^k = 1 := by rw [← mul_pow]; norm_num
  unfold cost
  rw [Finset.sum_range_succ, pow_succ', mul_add]
  rw [show (8:ℝ)*8^k*(D k * (8⁻¹)^k) = 8 * D k * (8^k * (8⁻¹)^k) by ring, h]
  linarith [hD k]

variable {u w : ℕ → Shape → ℝ} {D : ℕ → ℝ} {N : ℕ}

theorem dyadic_covers (hm : 0 < m) (hD : ∀ k, 0 ≤ D k) (hs : ∀ k, Splits (w k))
    (hvu : ∀ k L, (∀ i, 0 < L i) → w k L ≤ u k L)
    (hstep : ∀ k L, (∀ i, 0 < L i ∧ L i ≤ (m+1)*2^(k+1)) → u (k+1) L ≤ w k L + D k)
    (hB : ∀ L, (∀ i, m ≤ L i ∧ L i ≤ m+1) → u 0 L ≤ B) (k : ℕ) :
    Covers m (2^k) B (cost D k) (u k) := by
  induction k with
  | zero =>
    simpa [cost] using Covers.first hB
  | succ k ih =>
    have hw : Covers m (2^k) B (cost D k) (w k) := by
      intro a b c x y z hx hy hz
      exact (hvu k _ (rect_pos (hx.side_pos hm) (hy.side_pos hm) (hz.side_pos hm))).trans
        (ih a b c x y z hx hy hz)
    have hh := hw.split hm (by positivity) (cost_nonneg hD k) (hs k)
    rw [← pow_succ] at hh
    intro a b c x y z hx hy hz
    have hp : ∀ i, 0 < rect x y z i ∧ rect x y z i ≤ (m+1)*2^(k+1) := by
      intro i
      fin_cases i
      · exact ⟨hx.side_pos hm,hx.side_le⟩
      · exact ⟨hy.side_pos hm,hy.side_le⟩
      · exact ⟨hz.side_pos hm,hz.side_le⟩
    refine (hstep k _ hp).trans ?_
    linarith only [hh a b c x y z hx hy hz,cost_next hD k]

theorem dyadic_cube (hm : 0 < m) (hq : 0 < q) (hl : q*m ≤ N) (hh : N ≤ q*(m+1))
    (hD : ∀ k, 0 ≤ D k) (hs : ∀ k, Splits (w k))
    (hvu : ∀ k L, (∀ i, 0 < L i) → w k L ≤ u k L)
    (hstep : ∀ k L, (∀ i, 0 < L i ∧ L i ≤ (m+1)*2^(k+1)) → u (k+1) L ≤ w k L + D k)
    (hB : ∀ L, (∀ i, m ≤ L i ∧ L i ≤ m+1) → u 0 L ≤ B) :
    u (Nat.clog 2 q) (fun _ => N) ≤ (q:ℝ)^3 * B +
      (8:ℝ)^(Nat.clog 2 q) * ∑ k ∈ Finset.range (Nat.clog 2 q), D k * ((8:ℝ)⁻¹)^k := by
  have H : Block m (2^Nat.clog 2 q) q N := ⟨hq,Nat.le_pow_clog (by decide) q,hl,hh⟩
  have h := dyadic_covers hm hD hs hvu hstep hB (Nat.clog 2 q) q q q N N N H H H
  rw [show rect N N N = fun _ => N by funext i; fin_cases i <;> rfl,
    show (q:ℝ) * q * q = (q:ℝ)^3 by ring] at h
  exact h

theorem cube (hm : 0 < m) (hq : 0 < q) (hl : q*m ≤ N) (hh : N ≤ q*(m+1))
    (hs : Splits v) (hB : ∀ L, (∀ i, m ≤ L i ∧ L i ≤ m+1) → v L ≤ B) :
    v (fun _ => N) ≤ (q:ℝ)^3 * B := by
  have h := dyadic_cube (u := fun _ => v) (w := fun _ => v) (D := fun _ => 0)
    hm hq hl hh (fun _ => le_rfl) (fun _ => hs) (fun _ _ _ => le_rfl)
    (fun _ _ _ => by simp) hB
  simpa using h

end BoxCut

namespace HeatComparison

open scoped Classical

variable {A I J : Type*} [Fintype A] [Fintype I] [Fintype J]
variable (u : I → A → ℝ)

def kernel (w : I → ℝ) (x y : A) := ∑ i, w i * u i x * u i y

omit [Fintype A] in
lemma kernel_symm (w : I → ℝ) (x y : A) : kernel u w x y = kernel u w y x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma kernel_dot (w : I → ℝ) (x : A) (f : A → ℝ) :
    dotProduct (kernel u w x) f = ∑ i, w i * u i x * dotProduct (u i) f := by
  unfold dotProduct kernel
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => mul_assoc _ _ _

lemma kernel_project [DecidableEq I] (hu : ∀ i j, dotProduct (u i) (u j) = if i=j then 1 else 0)
    (w : I → ℝ) (x : A) (i : I) :
    dotProduct (kernel u w x) (u i) = w i * u i x := by
  rw [kernel_dot]
  simp [hu]

lemma kernel_product [DecidableEq I] (hu : ∀ i j, dotProduct (u i) (u j) = if i=j then 1 else 0)
    (r s : I → ℝ) (x y : A) :
    dotProduct (kernel u r x) (kernel u s y) = kernel u (fun i => r i * s i) x y := by
  rw [kernel_dot]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_comm, kernel_project u hu]
  ring

lemma kernel_norm [DecidableEq I] (hu : ∀ i j, dotProduct (u i) (u j) = if i=j then 1 else 0)
    (pu : ∀ f, ∑ i, (dotProduct f (u i))^2 = dotProduct f f)
    (w : I → ℝ) (f : A → ℝ) :
    ∑ x, (dotProduct (kernel u w x) f)^2 =
      ∑ i, (w i)^2 * (dotProduct f (u i))^2 := by
  let g := fun x => dotProduct (kernel u w x) f
  have hg (i) : dotProduct g (u i) = w i * dotProduct f (u i) := by
    unfold g dotProduct
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_left_comm (w i), ← kernel_project u hu]
    unfold dotProduct
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [kernel_symm]; ring
  have h := pu g
  simp_rw [hg,mul_pow] at h
  simpa only [g, dotProduct, sq] using h.symm

lemma kernel_difference (w : I → ℝ) (x y : A) (hxy : x ≠ y) :
    let f : A → ℝ := Pi.single x 1 - (Pi.single y 1 : A → ℝ)
    (∑ i, w i * (dotProduct (fun a => |f a|) (u i))^2) =
      (∑ i, w i * (dotProduct f (u i))^2) + 4 * kernel u w x y := by
  have he : (fun a => |((Pi.single x 1 : A → ℝ) - (Pi.single y 1 : A → ℝ)) a|) =
      (Pi.single x 1 : A → ℝ) + (Pi.single y 1 : A → ℝ) := by
    funext a
    by_cases hx : a = x
    · subst a
      simp [hxy]
    · by_cases hy : a = y
      · subst a
        simp [Ne.symm hxy]
      · simp [hx, hy]
  dsimp only
  rw [he, kernel, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_dotProduct, sub_dotProduct, single_dotProduct, single_dotProduct]
  ring

lemma kernel_one (pu : ∀ f, ∑ i, (dotProduct f (u i))^2 = dotProduct f f)
    (x y : A) : kernel u (fun _ => 1) x y = if x=y then 1 else 0 := by
  by_cases hxy : x = y
  · subst y
    have h := pu (Pi.single x 1)
    simpa [kernel, single_dotProduct, sq] using h
  · have h := kernel_difference u (fun _ => 1) x y hxy
    simp only [one_mul, pu] at h
    have hf (f : A → ℝ) : dotProduct (fun a => |f a|) (fun a => |f a|) = dotProduct f f := by
      unfold dotProduct
      simp_rw [← sq, sq_abs]
    rw [hf] at h
    rw [ite_eq_right hxy]
    linarith only [h]

lemma kernel_shift (pu : ∀ f, ∑ i, (dotProduct f (u i))^2 = dotProduct f f)
    (d : I → ℝ) (habs : ∀ f : A → ℝ,
      ∑ i, d i * (dotProduct (fun x => |f x|) (u i))^2 ≤ ∑ i, d i * (dotProduct f (u i))^2)
    (C : ℝ) (hC : ∀ i, d i ≤ C) (x y : A) :
    0 ≤ kernel u (fun i => (C-d i)/2) x y := by
  by_cases hxy : x = y
  · subst y
    refine Finset.sum_nonneg fun i _ => ?_
    rw [mul_assoc, ← sq]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr (hC i)) (by norm_num)) (sq_nonneg _)
  have ht := habs (Pi.single x 1 - (Pi.single y 1 : A → ℝ))
  have hs : kernel u d x y ≤ 0 := by
    linarith only [ht, kernel_difference u d x y hxy]
  have he : kernel u (fun i => (C-d i)/2) x y =
      (C * kernel u (fun _ => 1) x y - kernel u d x y) / 2 := by
    unfold kernel
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he, kernel_one u pu, ite_eq_right hxy]
  linarith

lemma kernel_pow [DecidableEq I] (hu : ∀ i j, dotProduct (u i) (u j) = if i=j then 1 else 0)
    (pu : ∀ f, ∑ i, (dotProduct f (u i))^2 = dotProduct f f)
    (w : I → ℝ) (hw : ∀ x y, 0 ≤ kernel u w x y) (n : ℕ) :
    ∀ x y, 0 ≤ kernel u (fun i => w i ^ n) x y := by
  induction n with
  | zero =>
    intro x y
    simp only [pow_zero,kernel_one u pu]
    split <;> norm_num
  | succ n ih =>
    intro x y
    simp only [pow_succ]
    rw [← kernel_product u hu (fun i => w i ^ n) w x y]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (ih x z) (hw y z)

lemma kernel_exp [DecidableEq I] (hu : ∀ i j, dotProduct (u i) (u j) = if i=j then 1 else 0)
    (pu : ∀ f, ∑ i, (dotProduct f (u i))^2 = dotProduct f f)
    (w : I → ℝ) (hw : ∀ x y, 0 ≤ kernel u w x y) (x y : A) :
    0 ≤ kernel u (fun i => exp (w i)) x y := by
  have hs (i : I) : HasSum (fun n : ℕ => w i ^ n / n.factorial * u i x * u i y)
      (exp (w i) * u i x * u i y) := by
    rw [Real.exp_eq_exp_ℝ]
    exact ((NormedSpace.expSeries_div_hasSum_exp (w i)).mul_right _).mul_right _
  have H := hasSum_sum (s := Finset.univ) (fun i _ => hs i)
  apply H.nonneg
  intro n
  refine le_trans (div_nonneg (kernel_pow u hu pu w hw n x y) (by positivity :
    0 ≤ (n.factorial:ℝ))) (le_of_eq ?_)
  rw [kernel,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma kernel_heat [DecidableEq I] (hu : ∀ i j, dotProduct (u i) (u j) = if i=j then 1 else 0)
    (pu : ∀ f, ∑ i, (dotProduct f (u i))^2 = dotProduct f f)
    (d : I → ℝ) (habs : ∀ f : A → ℝ,
      ∑ i, d i * (dotProduct (fun x => |f x|) (u i))^2 ≤ ∑ i, d i * (dotProduct f (u i))^2)
    (x y : A) : 0 ≤ kernel u (fun i => exp (-d i/2)) x y := by
  let C := ∑ i, |d i|
  have hC (i) : d i ≤ C :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |d i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hh := kernel_exp u hu pu _ (kernel_shift u pu d habs C hC) x y
  refine le_trans (mul_nonneg (exp_pos (-C/2)).le hh) (le_of_eq ?_)
  unfold kernel
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← exp_add, show -C/2 + (C-d i)/2 = -d i/2 by ring]

lemma square_half (a : ℝ) : (exp (-a/2))^2 = exp (-a) := by
  rw [sq, ← exp_add, show -a/2 + -a/2 = -a by ring]

lemma energy_self [DecidableEq I] (hu : ∀ i j, dotProduct (u i) (u j) = if i=j then 1 else 0)
    (d : I → ℝ) :
    (∑ x, ∑ i, d i * (dotProduct (kernel u (fun h => exp (-d h/2)) x) (u i))^2) =
      ∑ i, d i * exp (-d i) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [kernel_project u hu, mul_pow, square_half, ← Finset.mul_sum]
  have hs : ∑ x, u i x ^ 2 = 1 := by simpa [dotProduct,sq] using hu i i
  rw [hs, mul_one]

lemma energy_other [DecidableEq I] (hu : ∀ i j, dotProduct (u i) (u j) = if i=j then 1 else 0)
    (pu : ∀ f, ∑ i, (dotProduct f (u i))^2 = dotProduct f f)
    (d : I → ℝ) (v : J → A → ℝ) (e : J → ℝ) :
    (∑ x, ∑ j, e j * (dotProduct (kernel u (fun h => exp (-d h/2)) x) (v j))^2) =
      ∑ i, ∑ j, e j * (exp (-d i) * (dotProduct (u i) (v j))^2) := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j =>
    e j * (exp (-d i) * (dotProduct (u i) (v j))^2))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, kernel_norm u hu pu, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [square_half, dotProduct_comm]

end HeatComparison

theorem word_subset_upper {I : Type*} {p : ℕ} (s : Finset (Fin p → I)) {e : I → Freq3}
    (he : Function.Injective e) (t : Finset Freq3) (ht : ∀ k ∈ s, ∀ r, e (k r) ∈ t)
    (w : Freq3 → ℝ) :
    (∑ k ∈ s, wordWeight k * exp (∑ r, w (e (k r)))) ≤
      ∑ k : Fin p → t, wordWeight k * exp (∑ r, w (k r).val) := by
  classical
  let f : s → Fin p → t := fun k r => ⟨e (k.val r), ht k.val k.property r⟩
  have hf : Function.Injective f := by
    intro k l h
    exact Subtype.ext (funext fun r => he (congrArg Subtype.val (congrFun h r)))
  let g : (Fin p → t) → ℝ := fun k => wordWeight k * exp (∑ r, w (k r).val)
  have hh (k : s) : wordWeight (f k) = wordWeight k.val := by
    rw [← wordWeight_inj (e := (Subtype.val : t → Freq3)) Subtype.val_injective (f k)]
    exact wordWeight_inj he k.val
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.image f)) (f := g)
    (fun k _ _ => mul_nonneg (wordWeight_nonneg k) (exp_pos _).le))
  rw [Finset.sum_image hf.injOn, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold g
  rw [hh]

private lemma tangent_weight_sum {I J : Type*} [Fintype I] [Fintype J]
    (d : I → ℝ) (e : J → ℝ) (M : I → J → ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (hr : ∀ i, ∑ j, M i j = 1) (hc : ∀ j, ∑ i, M i j = 1)
    (hw : (∑ i, ∑ j, e j * (exp (-d i) * M i j)) ≤ ∑ i, d i * exp (-d i)) :
    ∑ i, exp (-d i) ≤ ∑ j, exp (-e j) := by
  have ht (i : I) (j : J) :
      (exp (-d i) + d i * exp (-d i)) * M i j - e j * (exp (-d i) * M i j) ≤
        exp (-e j) * M i j := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (d i - e j)) (exp_pos (-d i)).le
    rw [← exp_add, show -d i + (d i - e j) = -e j by ring] at h
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h (hM i j))
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => ht i j
  have hy : (∑ i, ∑ j, exp (-e j) * M i j) = ∑ j, exp (-e j) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,hc,mul_one]
  rw [hy] at hs
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hr, mul_one, Finset.sum_add_distrib] at hs
  linarith only [hw,hs]

theorem heat_trace_nonneg_compare {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (u : I → A → ℝ) (d : I → ℝ) (v : J → A → ℝ) (e : J → ℝ)
    (hu : ∀ i j, dotProduct (u i) (u j) = if i=j then 1 else 0)
    (hv : ∀ i j, dotProduct (v i) (v j) = if i=j then 1 else 0)
    (pu : ∀ f, ∑ i, (dotProduct f (u i))^2 = dotProduct f f)
    (pv : ∀ f, ∑ i, (dotProduct f (v i))^2 = dotProduct f f)
    (habs : ∀ f : A → ℝ, ∑ i, d i * (dotProduct (fun x => |f x|) (u i))^2 ≤
      ∑ i, d i * (dotProduct f (u i))^2)
    (hle : ∀ f : A → ℝ, (∀ x, 0 ≤ f x) → ∑ i, e i * (dotProduct f (v i))^2 ≤
      ∑ i, d i * (dotProduct f (u i))^2) :
    ∑ i, exp (-d i) ≤ ∑ j, exp (-e j) := by
  refine tangent_weight_sum d e (fun i j => (dotProduct (u i) (v j))^2)
    (fun _ _ => sq_nonneg _) ?_ ?_ ?_
  · intro i
    rw [pv,hu,ite_eq_left rfl]
  · intro j
    simp_rw [dotProduct_comm _ (v j),pu,hv]
    simp
  · have h := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
      hle _ (HeatComparison.kernel_heat u hu pu d habs x)
    rw [HeatComparison.energy_other u hu pu, HeatComparison.energy_self u hu] at h
    exact h

namespace Sizing

lemma tilted_pressure {b x : ℝ} (hx : pressure b < x) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ (c*c)^(-(3:ℝ)/2) * pressure b < x := by
  have hc : ContinuousAt (fun c : ℝ => (c*c)^(-(3:ℝ)/2) * pressure b) 1 := by
    apply ContinuousAt.mul _ continuousAt_const
    exact (continuousAt_id.mul continuousAt_id).rpow_const (Or.inl (by norm_num))
  have h : Tendsto (fun c : ℝ => (c*c)^(-(3:ℝ)/2) * pressure b) (𝓝[<] 1) (𝓝 (pressure b)) := by
    simpa using (hc.continuousWithinAt (s := Iio 1)).tendsto
  have h₁ : ∀ᶠ c : ℝ in 𝓝[<] 1, 0 < c := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  exact (h₁.and (eventually_mem_nhdsWithin.and (h.eventually (Iio_mem_nhds hx)))).exists

def upperExpr (b c F : ℝ) :=
  neumannLog b (c*c) F + 1 + 1000 * (1 + |log ((1-c)/10000/F^2)|)

lemma upperExpr_limit {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hc' : c < 1) :
    Tendsto (fun F : ℝ => upperExpr b c F / F^3) atTop
      (𝓝 ((c*c)^(-(3:ℝ)/2) * pressure b)) := by
  have h₁ : Tendsto (fun F : ℝ => 1 / F^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 3 ≠ 0))
  have hd : 0 < (1-c)/10000 := div_pos (sub_pos.mpr hc') (by norm_num)
  have h := ((neumannLog_limit hb (mul_pos hc hc)).add h₁).add
    ((log_ratio_limit hd).const_mul 1000)
  rw [add_zero,mul_zero,add_zero] at h
  refine h.congr fun F => ?_
  unfold upperExpr
  ring

theorem upper_limit {N : ℕ → ℕ} {β U : ℕ → ℝ} {V : (Fin 3 → ℕ) → ℝ → ℝ} {b : ℝ}
    (hR : Tendsto (fun l => (N l : ℝ) / √(β l)) atTop atTop)
    (hlocal : ∀ F : ℝ, 1 < F → ∀ c : ℝ, 0 < c → c < 1 → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ l in atTop, ∀ L : Fin 3 → ℕ, (∀ i, m N β F l ≤ L i ∧ L i ≤ m N β F l + 1) →
        V L (c * β l) ≤ neumannLog b (c*c) F + ε)
    (hglob : ∀ F : ℝ, 1 < F → ∀ c : ℝ, 0 < c → c < 1 → ∀ B : ℝ,
      (∀ᶠ l in atTop, ∀ L : Fin 3 → ℕ, (∀ i, m N β F l ≤ L i ∧ L i ≤ m N β F l + 1) →
        V L (c * β l) ≤ B) →
      ∀ᶠ l in atTop, U l ≤ (q N β F l : ℝ)^3 * (B + 1000 * (1 + |log ((1-c)/10000/F^2)|)))
    (hb : 0 ≤ b) :
    ∀ x > pressure b, ∀ᶠ l in atTop, U l / (((N l : ℝ) / √(β l))^3) < x := by
  intro x hx
  obtain ⟨c,hc,hc',ht⟩ := tilted_pressure hx
  obtain ⟨F,hF,hxF⟩ := ((eventually_gt_atTop (1:ℝ)).and
    ((upperExpr_limit hb hc hc').eventually_lt_const ht)).exists
  have hU := hglob F hF c hc hc' _ (hlocal F hF c hc hc' 1 zero_lt_one)
  have hr := (q_cube_ratio hR (zero_lt_one.trans hF)).mul_const (upperExpr b c F)
  have hy : 1 / F^3 * upperExpr b c F < x := by
    rwa [one_div,mul_comm,← div_eq_mul_inv]
  filter_upwards [hU, hr.eventually_lt_const hy] with l h₁ h₂
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right h₁ (by positivity)) ?_
  rw [mul_div_right_comm]
  exact h₂

end Sizing

theorem fine_cost {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, ∀ k : ℕ,
      let A := fun j : ℕ => a * 2^k * ((2:ℝ)⁻¹)^j
      (8:ℝ)^k * (256 * exp (-A 0) + (-log (1 - exp (-A 0)))) +
        BoxCut.cost (fun j => -log (1 - exp (-A (j+1)))) k ≤ C := by
  let f := fun j : ℕ => (8:ℝ)^j * (-log (1 - exp (-(a * 2^j))))
  have hs : Summable f := dyadic_log_summable ha
  have hn (j : ℕ) : 0 ≤ f j :=
    mul_nonneg (by positivity) (bose_log_nonneg (by positivity))
  refine ⟨265 * ∑' j, f j, fun k => ?_⟩
  let A := fun j : ℕ => a * 2^k * ((2:ℝ)⁻¹)^j
  have hc : BoxCut.cost (fun j => -log (1 - exp (-A (j+1)))) k =
      8 * ∑ i ∈ Finset.range k, f i := by
    rw [BoxCut.cost, ← Finset.sum_range_reflect f k, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk := Finset.mem_range.mp hj
    have ha' : A (j+1) = a * 2^(k-1-j) := by
      unfold A
      rw [show k-1-j = k-(j+1) by omega,
        pow_sub₀ (2:ℝ) (by norm_num) (show j+1 ≤ k by omega), inv_pow, mul_assoc]
    have he : (8:ℝ)^k * (8⁻¹)^j = 8 * 8^(k-1-j) := by
      rw [← pow_succ', show k-1-j+1 = k-j by omega,
        pow_sub₀ (8:ℝ) (by norm_num) hjk.le, inv_pow]
    unfold f
    rw [ha', ← mul_assoc, mul_right_comm ((8:ℝ)^k), he, mul_assoc]
  have he₀ : A 0 = a * 2^k := by simp [A]
  have hx : 0 < 1 - exp (-A 0) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (by unfold A; positivity)))
  have hx' := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hx) (by positivity : 0 ≤ (8:ℝ)^k)
  have h₀ := hs.le_tsum k (fun j _ => hn j)
  change (8:ℝ)^k * (-log (1 - exp (-(a * 2^k)))) ≤ ∑' j, f j at h₀
  rw [← he₀] at h₀
  have h₁ := hs.sum_le_tsum (Finset.range k) (fun j _ => hn j)
  change (8:ℝ)^k * (256 * exp (-A 0) + (-log (1 - exp (-A 0)))) +
      BoxCut.cost (fun j => -log (1 - exp (-A (j+1)))) k ≤ 265 * ∑' j, f j
  rw [hc]
  linarith only [h₀,h₁,hx']

end Conjectures.EdgePublic.FerroSingleDeficitEntropy

end
