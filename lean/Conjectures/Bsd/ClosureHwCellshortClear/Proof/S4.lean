import Conjectures.Bsd.ClosureHwCellshortClear.Proof.S3

-- Damped21
section
noncomputable section
open Filter Real Finset
open scoped Topology
open Conjectures.Bsd.SeedTests.Window
open FlipBank FlipBank.Angle FlipBank.Petite
namespace FlipHarm.Walsh.Fine

def grainIndex (d : ℝ) : ℕ := ⌈(d+2)/(6*log 2)-3*log (d+2)/log 2⌉₊
def bendCost (f : ℝ → ℝ) (z : ℝ) := 3*f 1 - 4*f (cos z) + f (cos (2*z))
lemma tend_bend (z r : ℝ) :
    Tendsto (fun n => bendCost (approx n (clip r) (clip r)) z) atTop
      (𝓝 (bendCost (kernel (clip r) (clip r)) z)) := by
  have h := approx_tendsto (clip_test r) (clip_test r) (show |(1:ℝ)| ≤ 1 by simp)
  have g (x : ℝ) := approx_tendsto (clip_test r) (clip_test r) (abs_cos_le_one x)
  exact ((h.const_mul 3).sub ((g _).const_mul 4)).add (g _)
lemma cov_eval (θ r s : ℝ) : kernel (clip r) (clip s) (cos θ) = cov θ s r := by
  rw [kernel_rotate (clip_test r) (clip_test s),cov_turn θ s,cov_reflect]
  rfl
end FlipHarm.Walsh.Fine
end
noncomputable section
open Filter Real Finset
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open FlipBank FlipRect FlipGeo FlipReduction
open ShortPhase.PrimePair.OddEuler
namespace FlipHarm.Walsh.Fine

lemma index_pos_bound (d : ℝ) (hd : 0 < d+2) (hj : 0 < grainIndex d) :
    (mesh (grainIndex d))^2 * (d+2)^6 ≤ 16 * exp ((d+2)/3) := by
  let y := (d+2)/(6*log 2)-3*log (d+2)/log 2
  have h : (grainIndex d : ℝ) < y + 1 := by
    have hy : 0 < y := Nat.ceil_pos.mp hj
    exact Nat.ceil_lt_add_one hy.le
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hq : y * log 2 = (d+2)/6 - 3*log (d+2) := by
    unfold y
    field_simp
  have ht : 2 * ((grainIndex d:ℝ)+1) * log 2 + 6 * log (d+2) ≤
      4 * log 2 + (d+2)/3 := by linarith [mul_lt_mul_of_pos_right h hl]
  have h16 : (16:ℝ) = 2^4 := by norm_num
  unfold mesh
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,h16,
    log_mul (by positivity) (by positivity),log_pow,log_exp]
  push_cast
  linarith
end FlipHarm.Walsh.Fine
end
noncomputable section
open Filter MeasureTheory Finset Real AddCircle
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open FlipBank FlipBank.Angle FlipBank.Petite ProbabilityTheory FlipRect FlipReduction
open ShortPhase.PrimePair.OddEuler hiding weight
namespace FlipHarm.Walsh.Fine.Scaled

variable (φ : ℝ → ℝ)
def sample (e : Env) (P : Palette) (d : ℝ) (a : Two) (t : ℝ) (i : PPIdx) : ℝ := by
  classical
  exact if h : ∃ q ∈ zone d, abscissa d q = t then
    weight h.choose * profile P h.choose 0 d a (φ (e.θ i.1)) else 0
lemma sample_zero (e : Env) (P : Palette) (d : ℝ) (a : Two) (i : PPIdx) :
    sample φ e P d a 0 i = 0 := by
  have h : ¬∃ q ∈ zone d, abscissa d q = 0 := by
    rintro ⟨q,hq,h⟩
    linarith only [h,(coord hq).2.1]
  rw [sample,dite_eq_right h]
lemma sample_at (e : Env) (P : Palette) (d : ℝ) (a : Two) (q : PPIdx)
    (hq : q ∈ zone d) (i : PPIdx) :
    sample φ e P d a (abscissa d q) i = weight q * profile P q 0 d a (φ (e.θ i.1)) := by
  have h : ∃ k ∈ zone d, abscissa d k = abscissa d q := ⟨q,hq,rfl⟩
  rw [sample,dite_eq_left h]
  obtain ⟨hk,he⟩ := h.choose_spec
  have hs : shift h.choose = shift q := by simpa only [abscissa,add_left_inj, sub_left_inj] using he
  have hw : weight h.choose = weight q := by
    unfold weight
    rw [← (scales le_rfl hk).1,← (scales le_rfl hq).1, hs]
  rw [hw]
  simp only [profile, stripe,pairStyle,hs]
end FlipHarm.Walsh.Fine.Scaled
end
noncomputable section
open Filter MeasureTheory Finset Real
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open FlipBank FlipBank.Angle FlipBank.Petite FlipRect FlipReduction
namespace FlipHarm.Walsh.Fine.Scaled

lemma grain_bound {d : ℝ} (hd : 8 ≤ d) :
    grain (grainIndex d)^3 ≤ (d+2)^9*exp (-(d+2)/2) := by
  let j := grainIndex d
  have a : 0 < d+2 := by linarith
  have b : 0 < log 2 := log_pos (by norm_num)
  have hj : (d+2)/(6*log 2)-3*log (d+2)/log 2 ≤ (j:ℝ) := Nat.le_ceil _
  have eq : ((d+2)/(6*log 2)-3*log (d+2)/log 2)*log 2 =
      (d+2)/6-3*log (d+2) := by field_simp
  have he : grain j = exp (-(((j:ℝ)+1)*log 2)) := by
    rw [exp_neg,← Nat.cast_one (R:=ℝ), ← Nat.cast_add,exp_nat_mul,exp_log (by norm_num)]
    rfl
  change grain j^3 ≤ _
  rw [he,←exp_nat_mul,show (d+2)^9=exp (9*log (d+2)) by
    rw [show (9:ℝ) = ((9:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log a],←exp_add]
  apply exp_le_exp.mpr
  push_cast
  have e := mul_le_mul_of_nonneg_right hj b.le
  rw [eq] at e
  linarith
end FlipHarm.Walsh.Fine.Scaled
end
noncomputable section
open Filter MeasureTheory Finset Real
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open FlipBank FlipBank.Angle FlipBank.Petite FlipRect FlipReduction
namespace FlipHarm.Walsh.Fine.Scaled

end FlipHarm.Walsh.Fine.Scaled
end
noncomputable section
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open Filter Real Finset FlipGeo FlipReduction FlipBank
namespace ShortPhase.PrimePair
open ShortPhase.PatchSquares ShortPhase.TailSquare FlipHarm

end ShortPhase.PrimePair
end
noncomputable section
open Finset Real
namespace FlipHarm.Walsh.Valve

def ind (K : ℕ) := (range K).powerset.erase ∅
def coeff (δ : ℝ) (t : Finset ℕ) := -(∏ i ∈ t, -(δ^i)⁻¹)
def scale (δ : ℝ) (t : Finset ℕ) := δ^t.card
def mask (δ : ℝ) (K k : ℕ) := ∑ t ∈ ind K, coeff δ t * scale δ t ^ k
lemma scale_ok {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ ≤ 1) (t : Finset ℕ) :
    |scale δ t| ≤ 1 := by
  rw [scale,abs_of_nonneg (by positivity)]
  exact pow_le_one₀ hδ hd
lemma factor (δ : ℝ) (K k : ℕ) : mask δ K k =
    1 - ∏ i ∈ range K, (1-δ^k/δ^i) := by
  let f (i : ℕ) := -(δ^k/δ^i)
  have hp := prod_add f (fun _ => (1:ℝ)) (range K)
  simp only [prod_const_one,mul_one] at hp
  have he : (∏ i ∈ range K, (1-δ^k/δ^i)) =
      ∑ t ∈ (range K).powerset, ∏ i ∈ t, f i := by
    rw [← hp]
    exact prod_congr rfl fun i _ => by unfold f;ring
  rw [he,←add_sum_erase _ _ (show ∅ ∈ (range K).powerset by simp),prod_empty,
    ←sub_sub,sub_self,zero_sub,←sum_neg_distrib]
  apply sum_congr rfl
  intro t _
  have hh (i : ℕ) : f i = -(δ^i)⁻¹ * δ^k := by unfold f;rw [div_eq_mul_inv];ring
  simp_rw [hh,prod_mul_distrib,prod_const]
  rw [coeff,scale,neg_mul,←pow_mul,←pow_mul,Nat.mul_comm t.card k]
lemma exact_low {δ : ℝ} (hδ : 0 < δ) {K k : ℕ} (hk : k < K) : mask δ K k = 1 := by
  rw [factor,prod_eq_zero (mem_range.mpr hk) (by rw [div_self (by positivity),sub_self]),sub_zero]
lemma avoid_bound (δ : ℝ) (_hδ : 0 ≤ δ) (hd : δ ≤ 1) (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ i ∈ s, f i ∈ Set.Icc 0 δ) :
    0 ≤ 1 - ∏ i ∈ s, (1-f i) ∧ 1 - ∏ i ∈ s, (1-f i) ≤ s.card*δ ∧
      1 - ∏ i ∈ s, (1-f i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hh := hf i (mem_insert_self ..)
    have hv := ih (fun j hj => hf j (mem_insert_of_mem hj))
    rw [prod_insert hi,card_insert_of_notMem hi,Nat.cast_succ]
    have hp : 0 ≤ ∏ j ∈ s,(1-f j) := by linarith only [hv.2.2]
    have ht : f i*(∏ j ∈ s,(1-f j)) ≤ δ :=
      (mul_le_of_le_one_right hh.1 (by linarith only [hv.1])).trans hh.2
    exact ⟨by linarith only [hv.1,mul_nonneg hh.1 hp],by linarith only [hv.2.1,ht],
      by linarith only [mul_nonneg (sub_nonneg.mpr (hh.2.trans hd)) hp]⟩
lemma high {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) {K k : ℕ} (hk : K ≤ k) :
    0 ≤ mask δ K k ∧ mask δ K k ≤ K*δ ∧ mask δ K k ≤ 1 := by
  rw [factor]
  have hf (i : ℕ) (hi : i ∈ range K) : δ^k/δ^i ∈ Set.Icc 0 δ := by
    refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
    rw [←pow_succ']
    exact pow_le_pow_of_le_one hd.le hu ((mem_range.mp hi).trans_le hk)
  simpa using avoid_bound δ hd.le hu (range K) _ hf
end FlipHarm.Walsh.Valve
end
noncomputable section
open Filter Real Finset
open scoped Topology
open Conjectures.Bsd.SeedTests.Window
open FlipBank FlipBank.Angle FlipBank.Petite
namespace FlipHarm.Walsh.Valve
open Fine

def count (j : ℕ) := 4^j
def turn (δ : ℝ) (t : Finset ℕ) (θ : ℝ) := arccos (scale δ t * cos θ)
variable {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1)
include hd hu
lemma cos_turn (t : Finset ℕ) (θ : ℝ) : cos (turn δ t θ) = scale δ t * cos θ := by
  have h : |scale δ t * cos θ| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (scale_ok hd.le hu _)).trans (abs_cos_le_one _)
  exact cos_arccos (abs_le.mp h).1 (abs_le.mp h).2
lemma mask_error (j k : ℕ) :
    |1 - mask δ (count j) k| ≤ 1089 * loss (grain j) k ^ 2 := by
  rcases lt_or_ge k (count j) with h|h
  · rw [exact_low hd h,sub_self,abs_zero];positivity
  have he : 4*(count j:ℝ) = mesh j ^ 2 := by
    unfold mesh count
    push_cast
    rw [←pow_mul,Nat.mul_comm,pow_mul,show (2:ℝ)^2=4 by norm_num,pow_succ,mul_comm]
  have hk : 1 ≤ 4*(k:ℝ)*grain j^2 := by
    calc
      (1:ℝ) = mesh j^2*grain j^2 := by rw [←mul_pow,mesh_grain,one_pow]
      _ ≤ _ := by rw [←he];gcongr
  have hl := loss_floor (grain_pos j).le (grain_small j) hk
  have hm := high hd hu h
  rw [abs_of_nonneg (sub_nonneg.mpr hm.2.2)]
  nlinarith only [hm.1,hl]
lemma masked_poly {ι : Type} [Fintype ι] (d : ι → ℕ) (f g h : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hc : ∀ i, h i^2 ≤ f i*g i)
    (θ : ℝ) (j : ℕ) :
    4*|poly d h (cos θ) - ∑ t ∈ ind (count j), coeff δ t * poly d h (cos (turn δ t θ))| ≤
      1089 * (bendCost (poly d f) (grain j) + bendCost (poly d g) (grain j)) := by
  have he : poly d h (cos θ) - ∑ t ∈ ind (count j), coeff δ t * poly d h (cos (turn δ t θ)) =
      ∑ i, (1-mask δ (count j) (d i))*h i*cos θ^d i := by
    unfold poly
    simp_rw [mul_sum,cos_turn hd hu]
    rw [sum_comm (s:=ind (count j)),←sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [mul_pow,←mul_assoc,←sum_mul]
    unfold mask;ring
  rw [he]
  unfold bendCost poly
  simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib,one_pow,one_mul]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 4)).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have h1 : 2*|h i| ≤ f i + g i := by
    apply le_of_sq_le_sq _ (add_nonneg (hf i) (hg i))
    rw [mul_pow,sq_abs]
    nlinarith only [hc i,sq_nonneg (f i-g i)]
  have h2 := (loss_bounds (grain_pos j).le (grain_small j) (d i)).2.2
  rw [abs_mul,abs_pow]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_cos_le_one θ))) (by norm_num : (0:ℝ) ≤ 4))
  rw [abs_mul]
  linarith only [mul_le_mul h2 h1 (by positivity) (le_trans (by positivity) h2),
    mul_le_mul_of_nonneg_right (mask_error hd hu j (d i)) (abs_nonneg (h i))]
lemma clip_error (j : ℕ) (θ r s : ℝ) :
    |cov θ r s - ∑ t ∈ ind (count j), coeff δ t * cov (turn δ t θ) r s| ≤
      17424 * grain j^3 := by
  let u := fun n => approx n (clip s) (clip r)
  let v := kernel (clip s) (clip r)
  have hlim (x : ℝ) : Tendsto (fun n => u n (cos x)) atTop (𝓝 (v (cos x))) :=
    approx_tendsto (clip_test s) (clip_test r) (abs_cos_le_one x)
  have hh := (hlim θ).sub (tendsto_finsetSum (ind (count j))
    fun t _ => (hlim (turn δ t θ)).const_mul (coeff δ t))
  have h : 4 * |v (cos θ) - ∑ t ∈ ind (count j), coeff δ t * v (cos (turn δ t θ))| ≤
      1089 * (bendCost (kernel (clip s) (clip s)) (grain j) +
      bendCost (kernel (clip r) (clip r)) (grain j)) := by
    apply le_of_tendsto_of_tendsto (hh.abs.const_mul 4)
      (((tend_bend _ s).add (tend_bend _ r)).const_mul 1089)
    filter_upwards with n
    exact masked_poly hd hu (fun S : Finset (Fin n) => S.card) _ _ _ (spec_nonneg (clip s))
      (spec_nonneg (clip r)) (spec_cauchy (clip_test s) (clip_test r)) θ j
  have hm : ((2^(j+1) : ℕ) : ℝ) * grain j = 1 := by push_cast;exact mesh_grain j
  have ht (x : ℝ) : bendCost (kernel (clip x) (clip x)) (grain j) ≤ 32*grain j^3 :=
    accel_gap x (grain_pos j).le hm
  simp only [v,cov_eval] at h
  linarith only [h,ht r,ht s]
end FlipHarm.Walsh.Valve
end
noncomputable section
open Filter MeasureTheory Finset Real AddCircle
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open FlipBank FlipBank.Angle FlipBank.Petite ProbabilityTheory FlipRect FlipReduction
open ShortPhase.PrimePair.OddEuler hiding weight
open FlipHarm.Walsh.Fine
namespace FlipHarm.Walsh.Valve

variable (δ : ℝ) (K : ℕ)
def amt (e : Env) (i : PPIdx × Finset ℕ) := hue e.flip i.1 * coeff δ i.2
def raw (e : Env) (i : PPIdx × Finset ℕ) := turn δ i.2 (e.θ i.1.1)
def sample (e : Env) (P : Palette) (d : ℝ) (a : Two) (t : ℝ) (i : PPIdx) :=
  ∑ m ∈ ind K, coeff δ m * Scaled.sample (turn δ m) e P d a t i
lemma sample_zero (e : Env) (P : Palette) (d : ℝ) (a : Two) (i : PPIdx) :
    sample δ K e P d a 0 i = 0 := by simp [sample,Scaled.sample_zero]
lemma sample_sum (e : Env) (P : Palette) (d : ℝ) (a : Two) (q : PPIdx)
    (hq : q ∈ zone d) (s : Finset PPIdx) :
    (∑ i ∈ s, hue e.flip i * sample δ K e P d a (abscissa d q) i) =
    weight q * amplitude (s ×ˢ ind K) (amt δ e) (raw δ e) P q d a := by
  simp only [sample,amplitude,sum_product,amt,raw,mul_sum,Scaled.sample_at _ _ _ _ _ q hq]
  exact sum_congr rfl (fun i _ => sum_congr rfl fun m _ => by ring)
def value (e : Env) (P : Palette) (d : ℝ) (a : Two) :=
  ∑ q ∈ zone d, hue e.flip q * (weight q *
    ∑ t ∈ ind K, coeff δ t * profile P q 0 d a (turn δ t (e.θ q.1)))
def localTraces (e : Env) (d B : ℝ) := ∀ t : ℝ,
  Traces (tails (zone d) (abscissa d) t ×ˢ ind K) (amt δ e) (raw δ e) B
theorem estimate (e : Env) (P : Palette) (a : Two) {d B : ℝ}
    (hd : 1 ≤ d) (hp : 0 < B) (h : localTraces δ K e d (B/108904)) :
    |value δ K e P d a| ≤ 312 * B * fac d d := by
  have he : value δ K e P d a =
      ∑ q ∈ zone d, hue e.flip q * sample δ K e P d a (abscissa d q) q := by
    unfold value
    apply sum_congr rfl
    intro q hq
    simp only [sample,Scaled.sample_at _ e P d a q hq,mul_sum];exact sum_congr rfl fun _ _ => by ring
  rw [he]
  have hn := fac_nn hd d
  have hb (t : ℝ) (q : PPIdx) (hq : q ∈ zone d) :
      |weight q * amplitude (tails (zone d) (abscissa d) t ×ˢ ind K) (amt δ e) (raw δ e) P q d a| ≤ fac d d * (4*B) := by
    rw [abs_mul,abs_of_pos (weight_pos _)]
    exact mul_le_mul (wcap le_rfl hq) (Fine.ampBound hp (h t) P q d a) (abs_nonneg _) hn
  refine (FlipRect.abel (zone d) (abscissa d) (hue e.flip) (sample δ K e P d a)
    (D := 3) (C := 104 * B * fac d d) (by norm_num) (by positivity)
    (fun q hq => ⟨by linarith [(coord hq).2.1], (coord hq).2.2⟩)
    (fun i _ => sample_zero δ K e P d a i) ?_).trans (le_of_eq (by ring))
  intro t u ht hu hlt
  obtain ⟨q,hq,rfl⟩ := hu
  simp_rw [mul_sub,sum_sub_distrib]
  rw [sample_sum δ K e P d a q hq]
  rcases ht with rfl|⟨r,hr,rfl⟩
  · simp only [sample_zero,mul_zero,sum_const_zero,sub_zero]
    apply (hb 0 q hq).trans
    linarith only [mul_le_mul_of_nonneg_left (coord hq).2.1 (show 0 ≤ B * fac d d by positivity),
      show 0 ≤ B * fac d d by positivity]
  rw [sample_sum δ K e P d a r hr]
  let s := tails (zone d) (abscissa d) (abscissa d r)
  let A := fun k => amplitude (s ×ˢ ind K) (amt δ e) (raw δ e) P k d a
  have heq : weight q * A q - weight r * A r =
      weight q * (A q - A r) + (weight q - weight r) * A r := by ring
  rw [heq]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_pos (weight_pos _)]
  apply (add_le_add (mul_le_mul (wcap le_rfl hq) (Fine.ampDiff hp (h _) P q r d a) (abs_nonneg _) hn)
    (mul_le_mul (wlip hd le_rfl hq hr) (Fine.ampBound hp (h _) P r d a) (abs_nonneg _)
      (by positivity))).trans
  unfold abscissa at hlt ⊢
  rw [abs_of_nonneg (show 0 ≤ shift q-shift r by linarith)]
  exact le_of_eq (by ring)
def paid (e : Env) (s : Finset PPIdx) (B : ℝ) :=
  ∀ k : ℕ, Odd k → |mask δ K k * (∑ p ∈ s, hue e.flip p * cos (e.θ p.1)^k)| ≤ B*tariff k
lemma traces (e : Env) (s : Finset PPIdx) (B : ℝ) (hd : 0 < δ) (hu : δ ≤ 1)
    (h : paid δ K e s B) :
    Traces (s ×ˢ ind K) (amt δ e) (raw δ e) B := by
  intro k hk
  apply le_trans _ (h k hk)
  apply le_of_eq
  congr 1
  rw [sum_product,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mask,sum_mul]
  refine sum_congr rfl fun t _ => ?_
  simp only [amt,raw,cos_turn hd hu,mul_pow]
  ring
lemma traces_local (e : Env) {d B : ℝ} (hb : 0 ≤ B) (hd : 0 < δ) (hu : δ ≤ 1)
    (ha : ∀ t ∈ Set.Icc (d-1) (d+1), ∀ c : Bool, paid δ K e (sectionPrimes t c) B) :
    localTraces δ K e d (2*B) := by
  classical
  intro a
  apply traces δ K _ _ _ hd hu
  intro n hn
  let T := tails (zone d) (abscissa d) a
  by_cases h : 3 ≤ a
  · have ht : T = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro q hq
      obtain ⟨hq,hx⟩ := mem_filter.mp hq
      exact hx.not_ge ((coord hq).2.2.trans h)
    rw [show tails (zone d) (abscissa d) a = ∅ from ht,Finset.sum_empty,mul_zero,abs_zero]
    have hn : 0 ≤ tariff n := by have := frac_pos (Nat.log 4 n); unfold tariff; positivity
    positivity
  let l := max (d-1) (d+a-2)
  let c := decide (1 ≤ a)
  have hl : l ∈ Set.Icc (d-1) (d+1) :=
    ⟨le_max_left ..,max_le (by linarith) (by linarith)⟩
  have ht : T = sectionPrimes (d+1) true \ sectionPrimes l c := by
    ext q
    have hm : q ∈ patch Set.univ (d-0) ↔ |d-shift q| ≤ 1 := by
      rw [patch,Set.Finite.mem_toFinset]
      simp
    unfold T tails zone
    rw [Finset.mem_filter,Finset.mem_filter,hm,Finset.mem_sdiff,mem_section,mem_section,abs_le]
    unfold abscissa
    simp only [true_or,and_true]
    by_cases hx : 1 ≤ a
    · have el : l = d+a-2 := max_eq_right (by linarith)
      simp only [el,c,hx,decide_true,true_or,and_true]
      grind
    · have el : l = d-1 := max_eq_left (by linarith)
      simp only [el,c,hx,decide_false,Bool.false_eq_true,false_or]
      grind
  have hs : sectionPrimes l c ⊆ sectionPrimes (d+1) true := by
    intro q hq
    rw [mem_section] at hq ⊢
    exact ⟨hq.1.trans hl.2,hq.2.1,.inl rfl⟩
  change |mask δ K n * (∑ q ∈ T, hue e.flip q * cos (e.θ q.1)^n)| ≤ _
  rw [ht,sum_sdiff_eq_sub hs,mul_sub,mul_assoc, two_mul]
  exact (abs_sub ..).trans (add_le_add (ha _ ⟨by linarith,le_rfl⟩ true n hn) (ha l hl c n hn))
def Tiny (N k : ℕ) : Prop := (k:ℝ)^3*(log N)^18 ≤ 64*exp 4*N
def Sparse (e : Env) (C : ℝ) := ∀ N : ℕ, 2 ≤ N → ∀ k : ℕ, Odd k → Tiny N k →
    |∑ p ∈ primesBelow N true, cos (angle e p)^k| ≤ C*(1+log N)^8*√(N:ℝ)*tariff k
lemma index_low {d : ℝ} {N k : ℕ} (hn : 2 ≤ N) (hl : exp (d-2) ≤ N)
    (hu : N ≤ exp (d+2)) (hk : 0 < k) (h : k < count (grainIndex d)) : Tiny N k := by
  have hj : 0 < grainIndex d := by
    by_contra! hh
    rw [count,show grainIndex d = 0 by omega,pow_zero] at h
    omega
  have hz : 1 < (N:ℝ) := by exact_mod_cast hn
  have hn' := log_pos hz
  have hv := log_le_log (by positivity) hu
  rw [log_exp] at hv
  have he : 4*(count (grainIndex d):ℝ) = mesh (grainIndex d)^2 := by
    unfold count mesh;push_cast
    rw [←pow_mul,Nat.mul_comm,pow_mul,show (2:ℝ)^2=4 by norm_num,pow_succ,mul_comm]
  have hm : (k:ℝ)*(log N)^6 ≤ 4*exp ((d+2)/3) := by
    have hh : 4*(k:ℝ)*(log N)^6 ≤ 16*exp ((d+2)/3) := by
      apply le_trans _ (index_pos_bound d (by linarith) hj)
      rw [←he];gcongr
    linarith
  have hc := pow_le_pow_left₀ (by positivity) hm 3
  rw [mul_pow,mul_pow,←pow_mul,←exp_nat_mul] at hc
  norm_num at hc
  rw [show 3*((d+2)/3) = 4+(d-2) by ring,exp_add] at hc
  unfold Tiny
  apply hc.trans
  rw [←mul_assoc]; gcongr
def dimmer (K : ℕ) (d : ℝ) := 1/(((K:ℝ)+1)*exp (d+2))
lemma dim_ok {d : ℝ} (hd : 8 ≤ d) : 0 < dimmer K d ∧ dimmer K d ≤ 1 := by
  refine ⟨by unfold dimmer;positivity,one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) K])
      (one_le_exp_iff.mpr (by linarith))) |>.trans (by norm_num)⟩
private lemma mask_card (N : ℕ) : (primesBelow N true).card ≤ N := by
  let S := primesBelow N true
  let f := fun p : Nat.Primes => p.val
  have f_inj : Function.Injective f := fun _ _ h => Subtype.ext h
  have h : S.image f ⊆ Icc 1 N := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact mem_Icc.mpr ⟨q.prop.pos, by exact_mod_cast ((mem_primes q N _).mp hq).1⟩
  have e := card_le_card h
  rw [card_image_of_injective S f_inj] at e
  simpa [S] using e
lemma masked_section (e : Env) {C : ℝ} (hc : 1 ≤ C) (h : Sparse e C)
    {d : ℝ} (hd : 8 ≤ d) (N : ℕ) (hn : 2 ≤ N) (hl : exp (d-2) ≤ N) (hu : N ≤ exp (d+2))
    (k : ℕ) (hk : Odd k) :
    |mask (dimmer (count (grainIndex d)) d) (count (grainIndex d)) k *
      (∑ p ∈ primesBelow N true, cos (angle e p)^k)| ≤ C*(1+log N)^8*√(N:ℝ)*tariff k := by
  let L := count (grainIndex d)
  obtain ⟨ha,hb⟩ := dim_ok L hd
  by_cases hp : k < L
  · rw [exact_low ha hp,one_mul]
    exact h N hn k hk (index_low hn hl hu hk.pos hp)
  have hm := high ha hb (le_of_not_gt hp)
  rw [abs_mul,abs_of_nonneg hm.1]
  have hs : |∑ p ∈ primesBelow N true, cos (angle e p)^k| ≤ N := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (b:=∑ _ ∈ primesBelow N true, (1:ℝ))
    · exact sum_le_sum (fun p _ => by rw [abs_pow];exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _))
    simpa using (Nat.cast_le (α:=ℝ)).mpr (mask_card N)
  apply (mul_le_mul hm.2.1 (hs.trans hu) (abs_nonneg _) (by positivity)).trans
  apply le_trans (b:=(1:ℝ))
  · unfold dimmer
    field_simp
    linarith
  have hB : 1 ≤ C*(1+log N)^8*√(N:ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc
      (one_le_pow₀ (le_add_of_nonneg_right (log_natCast_nonneg _))))
      (one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ N by omega)))
  have hh : 1 ≤ √(k:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hk.pos)
  exact one_le_mul_of_one_le_of_one_le hB (hh.trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (frac_pos _).le)))
lemma local_bound {e : Env} {C : ℝ} (hC : 1 ≤ C)
    {X d : ℝ} (w : Sparse e C) (hd : 8 ≤ d) (hx : d ≤ X) :
    localTraces (dimmer (count (grainIndex d)) d) (count (grainIndex d)) e d (2*(C*(3*X)^8 * exp ((d+1)/2))) := by
  have hc : 0 < C := by linarith
  apply traces_local _ _ _ (by positivity) (dim_ok _ hd).1 (dim_ok _ hd).2
  intro t ht b k hk
  obtain ⟨N,hN,Nu,Nl,pr⟩ := Sixth.floor_count hd ht.1 b
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have he : (N:ℝ) ≤ exp (d+1) := Nu.trans (exp_le_exp.mpr ht.2)
  have hl := (log_le_iff_le_exp hn).mpr he
  have np := Real.log_natCast_nonneg N
  have hmp := masked_section e hC w hd N hN Nl (he.trans (exp_le_exp.mpr (by linarith))) k hk
  rw [section_image,pr,sum_image (by rintro p _ q _ h;exact congrArg Prod.fst h)]
  simp_rw [odd_trace e _ hk]
  refine hmp.trans ?_
  have hsq : √(N:ℝ) ≤ exp ((d+1)/2) := by
    rw [sqrt_le_iff]
    exact ⟨by positivity, by rwa [sq,← exp_add,show (d+1)/2+(d+1)/2=d+1 by ring]⟩
  have hk0 : 0 ≤ tariff k := by have := frac_pos (Nat.log 4 k); unfold tariff; positivity
  gcongr
  linarith
theorem short_bound {e : Env} {C : ℝ} (hC : 1 ≤ C)
    {X d : ℝ} (w : Sparse e C) (hd : 8 ≤ d) (hx : d ≤ X) (P : Palette) (a : Two) :
    |value (dimmer (count (grainIndex d)) d) (count (grainIndex d)) e P d a| ≤
      (135912192 * exp 1 * C*3^8) * X^9 := by
  have hc : 0 < C := by linarith
  have xx : 0 < X := by linarith
  have T := local_bound hC w hd hx
  apply (estimate (dimmer (count (grainIndex d)) d) (count (grainIndex d)) e P a (B:=108904*(2*(C*(3*X)^8 * exp ((d+1)/2))))
    (by linarith : 1 ≤ d) (by positivity)
    (by rw [mul_comm (108904:ℝ),mul_div_cancel_right₀ _ (by norm_num)];exact T)).trans
  unfold fac
  calc
    _ = 67956096 * (C*(3*X)^8) * (d+1) * (exp ((d+1)/2) * exp ((1-d)/2)) := by ring
    _ = 67956096 * (C*(3*X)^8) * (d+1) * exp 1 := by
      rw [←exp_add,show (d+1)/2 + (1-d)/2 = 1 by ring]
    _ ≤ 67956096 * (C*(3*X)^8) * (2*X) * exp 1 := by gcongr; linarith
    _ = _ := by ring
end FlipHarm.Walsh.Valve
end
noncomputable section
open Filter MeasureTheory Finset Real
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open FlipBank FlipBank.Angle FlipBank.Petite FlipRect FlipReduction
open FlipHarm.Walsh.Fine
namespace FlipHarm.Walsh.Valve
variable {δ : ℝ} (ha : 0 < δ) (hb : δ ≤ 1)
include ha hb

lemma phase_error (j : ℕ) (P : Palette) (q : PPIdx) (d : ℝ) (a : Two) (x z : ℝ) :
    |density P q d a x z - ∑ t ∈ ind (count j), coeff δ t*density P q d a (turn δ t x) z| ≤ 69696*grain j^3 := by
  let r := pairStyle P q 0 d 0 a z
  have h := clip_error ha hb j x (P.C r.1) (P.C r.2)
  unfold density
  simp_rw [mul_left_comm (coeff δ _) (P.ff _),←mul_sum]
  rw [←mul_sub,abs_mul,abs_of_pos (P.ff_pos _)]
  exact (mul_le_mul (P.ff_le _) h (abs_nonneg _) (by norm_num)).trans_eq (by ring)
lemma panel_error (j : ℕ) (P : Palette) (q : PPIdx) (d : ℝ) (a : Two) (x : ℝ) :
    |profile P q 0 d a x - ∑ t ∈ ind (count j), coeff δ t*profile P q 0 d a (turn δ t x)| ≤ 8712*grain j^3 := by
  let M := volume.restrict (Set.Ioc (0:ℝ) width)
  let L := d-shift q
  let F (y : ℝ) := Angle.cut L (density P q d a y)
  have hi (y : ℝ) : Integrable (F y) M :=
    (density_integrable P q d a y).indicator measurableSet_Ioc
  simp_rw [profile_eq]
  change |(∫ z, F x z ∂M) - ∑ t ∈ ind (count j), coeff δ t*(∫ z, F (turn δ t x) z ∂M)| ≤ _
  have hg (t : Finset ℕ) (_ : t ∈ ind (count j)) :
      Integrable (fun z => coeff δ t * F (turn δ t x) z) M :=
    (hi (turn δ t x)).const_mul (coeff δ t)
  simp_rw [← integral_const_mul]
  rw [←integral_finsetSum _ hg,←integral_sub (hi x) (integrable_finsetSum _ hg)]
  have hp := grain_pos j
  unfold M
  refine abs_int_bound (fun _ => 69696*grain j^3) (integrable_const _) ?_ ?_
  · intro z
    by_cases hz : z ∈ Set.Ioc L (L+width)
    · simp only [F,Angle.cut,Set.indicator_of_mem hz]
      exact phase_error ha hb j P q d a x z
    simp only [F,Angle.cut,Set.indicator_of_notMem hz,mul_zero,sum_const_zero,sub_zero,abs_zero]
    positivity
  rw [setIntegral_const,smul_eq_mul,volume_real_Ioc_of_le width_pos.le,sub_zero,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num [width]) (by positivity)
lemma comparison (j : ℕ) (e : Env) (P : Palette) (a : Two) {d : ℝ} (hd : 1 ≤ d) :
    |Short.first P (echoTracks Set.univ e.θ) e.flip 0 d a -
      value δ (count j) e P d a| ≤
        log 4 * exp ((d+3)/2) * (8712*grain j^3) := by
  have hp := grain_pos j
  have he : Short.first P (echoTracks Set.univ e.θ) e.flip 0 d a =
      ∑ q ∈ zone d, hue e.flip q * (weight q * profile P q 0 d a (e.θ q.1)) := by
    unfold Short.first
    apply sum_congr rfl
    intro q hq
    rw [reward_eq e P d a q hq,mul_left_comm]
  rw [he,value,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((le_trans ?_)
    (mul_le_mul_of_nonneg_right (Sixth.weight_sum hd) (by positivity : 0 ≤ 8712*grain j^3)))
  rw [sum_mul]
  refine sum_le_sum fun q _ => ?_
  rw [←mul_sub,←mul_sub,abs_mul,Sixth.hue_unit,one_mul,abs_mul,abs_of_pos (weight_pos _)]
  exact mul_le_mul_of_nonneg_left (panel_error ha hb j P q d a _) (weight_pos _).le
end FlipHarm.Walsh.Valve
end
noncomputable section
open Filter MeasureTheory Finset Real
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open FlipBank FlipBank.Angle FlipBank.Petite FlipRect FlipReduction
open FlipHarm.Walsh.Fine
namespace FlipHarm.Walsh.Valve

def expense (C : ℝ) :=
  (8712*log 4*exp (1/2)*3^9) + (135912192 * exp 1 * C*3^8)
theorem gap_bound {X d : ℝ} (hd : 8 ≤ d) (hx : d ≤ X) :
    log 4 * exp ((d+3)/2) * (8712*grain (grainIndex d)^3) ≤
      (8712*log 4*exp (1/2)*3^9)*X^9 := by
  have l : 0 ≤ log 4 := log_nonneg (by norm_num)
  have u : 0 < d+2 := by linarith
  calc
    _ ≤ log 4 * exp ((d+3)/2) * (8712*((d+2)^9*exp (-(d+2)/2))) := by
      gcongr;exact Scaled.grain_bound hd
    _ = 8712*log 4*(exp ((d+3)/2)*exp (-(d+2)/2))*(d+2)^9 := by ring
    _ ≤ 8712*log 4*exp (1/2)*(3*X)^9 := by
      rw [←exp_add,show (d+3)/2 + -(d+2)/2 = 1/2 by ring]
      gcongr;linarith
    _ = _ := by ring
theorem first_bound {e : Env} {C X d : ℝ} (hc : 1 ≤ C) (hl : Sparse e C)
    (hd : 8 ≤ d) (hx : d ≤ X) (P : Palette) (a : Two) :
    |Short.first P (echoTracks Set.univ e.θ) e.flip 0 d a| ≤ expense C * X^9 := by
  have u := short_bound hc hl hd hx P a
  obtain ⟨ha,hb⟩ := dim_ok (count (grainIndex d)) hd
  have h := (comparison ha hb (grainIndex d) e P a (show 1 ≤ d by linarith)).trans (gap_bound hd hx)
  unfold expense
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp u).1,(abs_le.mp h).1],
    by linarith only [(abs_le.mp u).2,(abs_le.mp h).2]⟩
end FlipHarm.Walsh.Valve
end
noncomputable section
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open Filter Real Finset FlipGeo FlipReduction FlipBank
namespace ShortPhase.PrimePair
open ShortPhase.PatchSquares ShortPhase.TailSquare FlipHarm

theorem remote_of_sparse {e : Env} (h : ∃ C : ℝ, 1 ≤ C ∧ Walsh.Valve.Sparse e C) : Remote e.θ e.flip := by
  obtain ⟨C,hC,w⟩ := h
  let D := Walsh.Valve.expense C
  have d0 : 0 < D^2+8 := by positivity
  refine ⟨D^2+8,d0,?_⟩
  filter_upwards [eventually_ge_atTop (200:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with X hx hlog
  intro P _ _
  have x : 0 < X := by linarith
  have hd : (√(D^2+8)*X^9)^2 = (D^2+8)*X^18 := by
    rw [mul_pow,sq_sqrt d0.le,← pow_mul]
  refine ⟨fun _ => √(D^2+8)*X^9,?_,?_⟩
  · have n : ((bins X).card:ℝ) ≤ X := by
      rw [bins,card_range]
      push_cast
      linarith [Nat.floor_le (show 0 ≤ 2*X/100 by linarith)]
    rw [sum_const,nsmul_eq_mul,hd]
    exact (mul_le_mul_of_nonneg_right n (by positivity : 0 ≤ (D^2+8)*X^18)).trans_eq
      (by ring)
  intro d hdx _ a cut
  have ad : |d| ≤ X := abs_le.mpr hdx
  have ad8 : 8 ≤ |d| := by linarith
  have l := Walsh.Valve.first_bound hC w ad8 ad P a
  have u := pow_le_pow_left₀ (abs_nonneg _) l 2
  rw [sq_abs] at u
  rw [hd]
  apply (pairs_first P e.θ e.flip a hx (abs_nonneg _) ad).trans
  exact (add_le_add_left u _).trans_eq (by unfold D; ring)
theorem both_sparse (rh : RiemannHypothesis)
    (h : ∀ e : Env, e.r = 1 → (∃ p, e.seed = AddSubgroup.zmultiples p) →
      ¬e.Untwisted → ∃ C : ℝ, 1 ≤ C ∧ Walsh.Valve.Sparse e C) : FlipGoal ∧ ClearGoal :=
  both_from_rh rh fun e a b c => remote_of_sparse (h e a b c)
end PrimePair
end ShortPhase
end
end

-- Gentle21
section
noncomputable section
open Real Finset Conjectures.Bsd.SeedEc FlipRect ShortPhase.PrimePair.OddEuler
open FlipHarm.Walk
namespace FlipHarm.Walsh.Fine

/-- The precise finite set of indices required by the damped estimate. -/
def Required (N n : ℕ) : Prop :=
  ∃ k : ℕ, Odd k ∧ k ≤ N ∧ Valve.Tiny N k ∧ n ≤ k ∧
    (n:ℝ)^2 ≤ 4*k*log ((N:ℝ)+1)
def stretch (n : ℕ) := 1+((n:ℝ)+1)*frac (Nat.log 4 n)
def slack (k : ℕ) := 1+√(k:ℝ)*frac (Nat.log 4 k)
lemma slack_pos (k : ℕ) : 1 ≤ slack k :=
  le_add_of_nonneg_right (mul_nonneg (sqrt_nonneg _) (frac_pos _).le)
lemma stretch_pos (n : ℕ) : 1 ≤ stretch n :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (frac_pos _).le)
lemma slack_value (k : ℕ) : slack k * √(k:ℝ) = tariff k := by
  rw [slack,add_mul,one_mul,mul_right_comm,← sq,sq_sqrt (by positivity),tariff]
lemma frac_upper (j : ℕ) : frac j ≤ 1 := by
  apply div_le_self (by linarith)
  exact one_le_mul_of_one_le_of_one_le (by simp) (by linarith [Nat.cast_nonneg (α:=ℝ) j])
lemma frac_compare {n k : ℕ} (h : k ≤ (n+1)^4) :
    frac (Nat.log 4 n) ≤ 36 * frac (Nat.log 4 k) := by
  have hn : n+1 ≤ 4^(Nat.log 4 n+1) := Nat.lt_pow_succ_log_self (by decide) n
  have hkn := Nat.log_mono_right (b:=4) (h.trans (Nat.pow_le_pow_left hn 4))
  rw [← pow_mul,Nat.log_pow (by decide)] at hkn
  have a : (Nat.log 4 k:ℝ) ≤ ((Nat.log 4 n:ℝ)+1)*4 := by exact_mod_cast hkn
  rw [frac,frac,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = ((Nat.log 4 k:ℝ)+1)*(Nat.log 4 k+2) := by ring
    _ ≤ (6*((Nat.log 4 n:ℝ)+1))*(6*((Nat.log 4 n:ℝ)+2)) := by
      gcongr <;> linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 4 n)]
    _ = _ := by ring
lemma stretch_bound {k : ℕ} (hk : Odd k) (n : ℕ) :
    let A := √(1+3*(k:ℝ))
    2*A*(stretch n*((n:ℝ)+1)^2) ≤ 145 * slack k * energy A 0 n := by
  intro A
  have ha : 0 ≤ A := sqrt_nonneg _
  have ha1 : √(k:ℝ) ≤ A := sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  have ha2 : A ≤ 2*√(k:ℝ) := by
    apply sqrt_le_iff.mpr
    rw [mul_pow,sq_sqrt (by positivity)]
    exact ⟨by positivity,by linarith [show 1 ≤ (k:ℝ) by exact_mod_cast hk.pos]⟩
  have e0 : 0 ≤ energy A 0 n := by unfold energy;positivity
  have ht : energy A 0 n ≤ slack k * energy A 0 n :=
    le_mul_of_one_le_left e0 (slack_pos k)
  have h : 2*A*frac (Nat.log 4 n)*((n:ℝ)+1)^3 ≤ 144*(slack k*energy A 0 n) := by
    by_cases h : k ≤ (n+1)^4
    · have hm : 2*A*frac (Nat.log 4 n) ≤ 144*slack k := by
        have hu := mul_le_mul (mul_le_mul_of_nonneg_left ha2 (by norm_num : (0:ℝ) ≤ 2))
          (frac_compare h) (frac_pos _).le (by positivity)
        unfold slack
        linarith
      rw [← mul_assoc]
      exact mul_le_mul hm (by unfold energy; exact le_add_of_nonneg_right (by positivity))
        (by positivity) (by have := slack_pos k; positivity)
    · have hs : ((n:ℝ)+1)^2 ≤ A := by
        apply le_trans _ ha1
        rw [← sq_le_sq₀ (by positivity) (sqrt_nonneg _),sq_sqrt (by positivity)]
        rw [← pow_mul]
        exact_mod_cast (le_of_not_ge h)
      have h' := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*A*((n:ℝ)+1))
      have h'' := mul_le_mul_of_nonneg_left (frac_upper (Nat.log 4 n))
        (by positivity : 0 ≤ 2*A*((n:ℝ)+1)^3)
      have he : A^2*((n:ℝ)+1) ≤ energy A 0 n := by
        unfold energy
        linarith [show (0:ℝ) ≤ ((n:ℝ)+1)^3 by positivity]
      linarith
  unfold stretch
  linarith [short_energy A n (Nat.cast_nonneg _)]
variable {ι : Type*} (s : Finset ι) (m θ : ι → ℝ)
theorem reduce_stretch {N k : ℕ} (hm : ∑ i ∈ s, |m i| ≤ (N:ℝ)) (hk : Odd k)
    (hu : k ≤ N) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ n : ℕ, Odd n → n ≤ k → (n:ℝ)^2 ≤ 4*k*log ((N:ℝ)+1) →
      |∑ p ∈ s, m p * symTrace n (θ p)| ≤ B*(stretch n*((n:ℝ)+1)^2)) :
    |∑ p ∈ s, m p*cos (θ p)^k| ≤ B*(145*slack k)*√(1+3*(k:ℝ))+1 := by
  let A := √(1+3*(k:ℝ))
  let L := log ((N:ℝ)+1)
  let u := √(4*L/k)
  have hA : 0 < A := by unfold A;positivity
  have hA2 : A^2 = 1+3*(k:ℝ) := sq_sqrt (by positivity)
  have hL : 0 ≤ L := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk.pos
  have hu0 : 0 ≤ u := sqrt_nonneg _
  have hu2 : k*u^2 = 4*L := by
    unfold u
    rw [sq_sqrt (by positivity)]
    field_simp
  have hsl := slack_pos k
  have hbase (n : ℕ) (hn : n ≤ k) (ho : Odd n) :
      2*A*|row s m θ 0 n| ≤ B*(145*slack k)*energy A 0 n + 2*A*tilt u (2*L) 0 n := by
    by_cases hcut : (n:ℝ)^2 ≤ 4*k*L
    · apply le_add_of_le_of_nonneg _ (by unfold tilt;positivity)
      rw [row_zero]
      apply (mul_le_mul_of_nonneg_left (h n ho hn hcut) (by positivity : 0 ≤ 2*A)).trans
      rw [mul_left_comm]
      rw [mul_assoc B (145 * slack k)]
      exact mul_le_mul_of_nonneg_left (stretch_bound hk n) hb
    apply le_add_of_nonneg_of_le (by unfold energy;positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hl : (k:ℝ)*u ≤ n := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow]
      linarith [congrArg ((k:ℝ)*·) hu2]
    apply (large s m θ hm hn hu).trans
    rw [show ((N:ℝ)+1)^2=exp (2*L) by
      rw [two_mul,exp_add,show exp L = (N:ℝ)+1 by exact exp_log (by positivity),sq]]
    apply exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_right hl hu0]
  have hr := propagate s m θ hA hbase k 0 (by omega) (by simpa)
  rw [Nat.cast_zero,show tilt u (2*L) k 0=1 by
    unfold tilt
    rw [show u*0+(k:ℝ)*(u^2/2)-2*L=0 by linarith,exp_zero]] at hr
  have hw : energy A k 0 = 2*A^2 := by unfold energy;linarith
  rw [hw,show row s m θ k 0 = ∑ p ∈ s, m p*cos (θ p)^k by simp [row,symTrace]] at hr
  change _ ≤ B*(145*slack k)*A+1
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*A)
  linarith
end Fine
end Walsh
end FlipHarm
end
end

-- Bridge21
section
noncomputable section
open Real Finset Conjectures.Bsd.SeedEc FlipRect ShortPhase.PrimePair.OddEuler
namespace FlipHarm.Walsh.Fine

def Orders (e : Env) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ n : ℕ, Odd n → Required N n →
    |∑ p ∈ cut e N, symTrace n (angle e p.val)| ≤
      C * budget N * (stretch n * ((n:ℝ)+1)^2)
lemma price_beyond {e : Env} {k N : ℕ} (hk : N ≤ k) :
    |total e N k| ≤ budget N * tariff k := by
  have h := abs_sum_le_sum_abs (s := cut e N) (f := fun p => cos (angle e p.val)^k)
  refine h.trans ?_
  calc
    _ ≤ ∑ _ ∈ cut e N, (1:ℝ) := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _)
    _ ≤ (N:ℝ) := by simpa using short_card e N
    _ = √(N:ℝ)*√(N:ℝ) := (Real.mul_self_sqrt (by positivity)).symm
    _ ≤ budget N * tariff k := mul_le_mul (budget_base _)
      ((sqrt_le_sqrt (by exact_mod_cast hk : (N:ℝ) ≤ k)).trans (sqrt_tariff k))
      (sqrt_nonneg _) ((sqrt_nonneg _).trans (budget_base _))
lemma of_orders {e : Env} (h : Orders e) : Within e Valve.Tiny := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨290*C+1,by linarith,fun N hn k hk ht => ?_⟩
  have hB := (sqrt_nonneg _).trans (budget_base N)
  have hT := (sqrt_nonneg _).trans (sqrt_tariff k)
  have hs := tariff_budget hn hk
  by_cases hkn : k ≤ N
  · have hg : 0 ≤ C * budget N := by positivity
    have hw := reduce_stretch (cut e N) (fun _ => 1) (fun p => angle e p.val)
      (show ∑ _ ∈ cut e N, |(1:ℝ)| ≤ N by simpa using short_card e N)
      hk hkn hg (fun n ho hl hc => by
        simpa only [one_mul] using h N hn n ho ⟨k,hk,hkn,ht,hl,hc⟩)
    simp only [one_mul] at hw
    have ha : √(1+3*(k:ℝ)) ≤ 2*√(k:ℝ) := by
      apply sqrt_le_iff.mpr
      rw [mul_pow,sq_sqrt (by positivity)]
      exact ⟨by positivity,by linarith [show 1 ≤ (k:ℝ) by exact_mod_cast hk.pos]⟩
    have hsl := slack_pos k
    apply hw.trans
    apply (add_le_add
      (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ C*budget N*(145*slack k))) hs).trans
    rw [← slack_value]
    exact le_of_eq (by ring)
  · apply (price_beyond (e:=e) (by omega : N ≤ k)).trans
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hB (by linarith)) hT
lemma low_good {e : Env} (h : Within e Valve.Tiny) :
    ∃ C : ℝ, 1 ≤ C ∧ Valve.Sparse e C := by
  obtain ⟨C,hc,h⟩ := h
  refine ⟨C+e.bad.card,le_add_of_le_of_nonneg hc (by positivity),fun N hn k hk ht => ?_⟩
  have hb := h N hn k hk ht
  have hd := change_bad e N k
  have hx := mul_le_mul_of_nonneg_left (tariff_budget hn hk) (Nat.cast_nonneg (α:=ℝ) e.bad.card)
  unfold budget at *
  rw [abs_le] at hd hb ⊢
  constructor <;> linarith
def Windows (e : Env) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ n : ℕ, Odd n → Required N n →
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (right (1/2)) ∧
    (∀ z ∈ right (1/2), F z ≠ 0) ∧
    (∀ z : ℂ, 1 < z.re → F z * globalDen e n z = 1) ∧
    WindowGrowth n N F (C * stretch n)
lemma windows_orders {e : Env} (h : Windows e) : Orders e := by
  obtain ⟨C,hC,h⟩ := h
  have hm := mass_nonneg e
  have hz : 0 ≤ (e.bad.card:ℝ) := by positivity
  refine ⟨stripCharge e C,?_,?_⟩
  · unfold stripCharge charge_inner
    linarith
  intro N hn n ho ht
  obtain ⟨F,hF,h0,hg,hw⟩ := h N hn n ho ht
  have hs := stretch_pos n
  have hc : stripCharge e (C * stretch n) ≤ stripCharge e C * stretch n := by
    unfold stripCharge charge_inner
    nlinarith
  apply (prime_at e n N hn (by positivity : 0 < C*stretch n) hF h0 hg hw).trans
  have hB := (sqrt_nonneg _).trans (budget_base N)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hB)
      (sq_nonneg ((n:ℝ)+1))).trans
  exact le_of_eq (by ring)
end Fine
end Walsh
end FlipHarm
end
end

-- EulerObstruction19
section
noncomputable section
open Finset Real Filter Polynomial.Chebyshev
open ShortPhase.PrimePair.OddEuler
namespace FlipHarm.Barrier

def denom (n : ℕ) (p : Nat.Primes) (x : ℝ) := locDen p (phase x) (phase (-x)) n
lemma denom_lower (n : ℕ) (p : Nat.Primes) (x : ℝ) {s : ℂ} (hs : 1/2 < s.re) :
    (1/4:ℝ)^(n+1) ≤ ‖denom n p x s‖ := by
  have hp : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  have hv : (p.val:ℝ)^(-s.re) ≤ 3/4 := by
    rw [rpow_neg (by positivity)]
    apply (inv_le_comm₀ (by positivity) (by norm_num)).mpr
    refine le_trans ?_ (rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ p.val) hs.le)
    rw [←sqrt_eq_rpow]
    exact le_sqrt_of_sq_le (by linarith)
  rw [denom,locDen,norm_prod,←card_range (n+1),←prod_const,card_range]
  refine Finset.prod_le_prod₀ (fun i _ => by norm_num) (fun i _ => ?_)
  refine le_trans ?_ (norm_sub_norm_le ..)
  simp only [norm_one,eigen,norm_mul,norm_pow,phase,Complex.norm_exp_ofReal_mul_I,one_pow,one_mul,
    Complex.norm_natCast_cpow_of_pos p.property.pos,Complex.neg_re]
  linarith
end Barrier
end FlipHarm
end
end

-- Join29
section
noncomputable section
open Real Finset Conjectures.Bsd.SeedEc FlipRect ShortPhase.PrimePair.OddEuler
open FlipHarm.Walk Metric
namespace FlipHarm.Walsh.Fine

lemma cubic_price {n N : ℕ} (hn : Odd n) (h : Required N n) {C : ℝ} (hc : 0 ≤ C) :
    C*((n:ℝ)+1)^3*(1+log N)^3 ≤
      (4*C*stretch n)*((n:ℝ)+1)*(1+log N)^5*((n:ℝ)+1) := by
  obtain ⟨k,_,hk,_,hnk,_⟩ := h
  have hp : (4:ℝ)^(Nat.log 4 n) ≤ (N:ℝ) := by
    exact_mod_cast (Nat.pow_log_le_self 4 (show n ≠ 0 by obtain ⟨j,hj⟩ := hn; omega)).trans (hnk.trans hk)
  have hlog := log_le_log (by positivity) hp
  rw [log_pow] at hlog
  have hf : 1 ≤ log 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat]
    linarith [Real.log_two_gt_d9]
  have hl := log_natCast_nonneg N
  have hj : (Nat.log 4 n:ℝ) ≤ log N :=
    (le_mul_of_one_le_right (by positivity) hf).trans hlog
  have hb : ((Nat.log 4 n:ℝ)+1)*(Nat.log 4 n+2) ≤ 4*(1+log N)^2 := by
    calc
      _ ≤ (2*(1+log N))*(2*(1+log N)) := by gcongr <;> linarith
      _ = _ := by ring
  have hs : (n:ℝ)+1 ≤ stretch n * (4*(1+log N)^2) := by
    calc
      _ = (((n:ℝ)+1)*frac (Nat.log 4 n))*(((Nat.log 4 n:ℝ)+1)*(Nat.log 4 n+2)) := by
        unfold frac
        field_simp
      _ ≤ stretch n * (4*(1+log N)^2) := by
        have hx := frac_pos (Nat.log 4 n)
        exact mul_le_mul (le_add_of_nonneg_left zero_le_one) hb (by positivity) (by unfold stretch; positivity)
  calc
    _ = C*((n:ℝ)+1)^2*(1+log N)^3*((n:ℝ)+1) := by ring
    _ ≤ C*((n:ℝ)+1)^2*(1+log N)^3*(stretch n*(4*(1+log N)^2)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring
lemma cubic_window {n N : ℕ} (hn : Odd n) (h : Required N n) {C : ℝ} (hc : 0 ≤ C)
    {F : ℂ → ℂ} (bound : ∀ c : ℂ, c.re = 2 → |c.im| ≤ (N:ℝ)^3 →
      ∀ y ∈ ball c (3/2-margin N),
      ‖F y‖ ≤ ‖F c‖ * exp (C*((n:ℝ)+1)^3*(1+log N)^3)) :
    WindowGrowth n N F (4*C*stretch n) := by
  intro c hr hi y hy
  exact (bound c hr hi y hy).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (cubic_price hn h hc)) (norm_nonneg _))
end FlipHarm.Walsh.Fine
end
noncomputable section
open Real Finset ShortPhase.PrimePair.OddEuler
namespace FlipHarm.Barrier

lemma denom_top (n : ℕ) (p : Nat.Primes) (x : ℝ) {s : ℂ} (hs : 1/2 < s.re) :
    ‖denom n p x s‖ ≤ (2:ℝ)^(n+1) := by
  have hp : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have h : (p.val:ℝ)^(-s.re) < 1 := rpow_lt_one_of_one_lt_of_neg hp (by linarith)
  rw [denom,locDen,norm_prod,←card_range (n+1),←prod_const,card_range]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
  refine (norm_sub_le ..).trans ?_
  simp only [norm_one,eigen,norm_mul,norm_pow,phase,Complex.norm_exp_ofReal_mul_I,one_pow,one_mul,
    Complex.norm_natCast_cpow_of_pos p.property.pos,Complex.neg_re]
  linarith
lemma bad_cost {n : ℕ} {y c : ℂ} (hy : 1/2 < y.re) (hc : 1/2 < c.re)
    (B : Finset Nat.Primes) (D : Nat.Primes → ℂ → ℂ)
    (hD : ∀ p ∈ B, D p = (fun _ => 1) ∨ ∃ x, D p = denom n p x) :
    ‖∏ p ∈ B, D p y‖ ≤ ‖∏ p ∈ B, D p c‖ * exp (B.card * log 8 * ((n:ℝ)+1)) := by
  have he : exp (B.card * log 8 * ((n:ℝ)+1)) = ((8:ℝ)^(n+1))^B.card := by
    rw [mul_assoc,mul_comm (log 8),←Nat.cast_add_one,Real.exp_nat_mul,Real.exp_nat_mul,
      Real.exp_log (by norm_num)]
  rw [he,norm_prod,norm_prod,←Finset.prod_const,←Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p hp => ?_)
  rcases hD p hp with h|⟨x,h⟩
  · rw [h,norm_one,one_mul]
    exact one_le_pow₀ (by norm_num)
  · rw [h]
    refine (denom_top n p x hy).trans ?_
    calc
      _ = (1/4:ℝ)^(n+1) * 8^(n+1) := by rw [←mul_pow];norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (denom_lower n p x hc) (by positivity)
end FlipHarm.Barrier
end
noncomputable section
open Real Finset Metric ShortPhase.PrimePair.OddEuler
namespace FlipHarm.Walsh.Fine

lemma window_remove {n N : ℕ} (hn : Odd n) (h : Required N n) {C : ℝ} (hc : 0 ≤ C)
    (B : Finset Nat.Primes) (D : Nat.Primes → ℂ → ℂ)
    (hD : ∀ p ∈ B, D p = (fun _ => 1) ∨ ∃ x, D p = Barrier.denom n p x)
    {F : ℂ → ℂ} (bound : ∀ c : ℂ, c.re = 2 → |c.im| ≤ (N:ℝ)^3 →
      ∀ y ∈ ball c (3/2-margin N),
      ‖F y‖ ≤ ‖F c‖ * exp (C*((n:ℝ)+1)^3*(1+log N)^3)) :
    WindowGrowth n N (fun z => F z * ∏ p ∈ B, D p z)
      (4*(C+B.card*log 8)*stretch n) := by
  have hb : 0 ≤ (B.card:ℝ)*log 8 := mul_nonneg (by positivity) (log_nonneg (by norm_num))
  refine cubic_window hn h (add_nonneg hc hb) ?_
  intro c hr hi y hy
  have hl := log_natCast_nonneg N
  have hm : 0 ≤ margin N := by
    unfold margin
    have hN : 1 ≤ N := by obtain ⟨k,_,hk,_,hk',_⟩ := h;obtain ⟨j,hj⟩ := hn;omega
    have ht : (1:ℝ) ≤ N := by exact_mod_cast hN
    have ht' := log_nonneg (show 1 ≤ 2*(N:ℝ) by linarith)
    positivity
  have hy' : 1/2 < y.re := by
    have r := mem_ball.mp hy
    rw [dist_eq_norm] at r
    have ht := (abs_le.mp (Complex.abs_re_le_norm (y-c))).1
    rw [Complex.sub_re] at ht
    linarith
  have hh := Barrier.bad_cost hy' (show 1/2 < c.re by linarith) B D hD
  simp only [norm_mul]
  refine (mul_le_mul (bound c hr hi y hy) hh (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp,add_mul,add_mul]
  have h₁ : (n:ℝ)+1 ≤ ((n:ℝ)+1)^3 := le_self_pow₀ (by simp) (by decide)
  have h₂ : (1:ℝ) ≤ (1+log N)^3 := one_le_pow₀ (by linarith)
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left h₁ hb).trans
    (le_mul_of_one_le_right (by positivity) h₂))
end Fine
end Walsh
end FlipHarm
end
end

-- GentleSite21
section
noncomputable section
open Conjectures.Bsd.SeedTests.Window Conjectures.Bsd.SeedEc
open Filter Real Finset FlipGeo FlipReduction FlipBank
namespace ShortPhase.PrimePair
open ShortPhase.PatchSquares ShortPhase.TailSquare FlipHarm
theorem both_required (rh : RiemannHypothesis)
    (h : ∀ e : Env, e.r = 1 → (∃ p, e.seed = AddSubgroup.zmultiples p) →
      ¬e.Untwisted → Walsh.Fine.Orders e) : FlipGoal ∧ ClearGoal :=
  both_sparse rh fun e a b c => Walsh.Fine.low_good (Walsh.Fine.of_orders (h e a b c))
theorem both_windows (rh : RiemannHypothesis)
    (h : ∀ e : Env, e.r = 1 → (∃ p, e.seed = AddSubgroup.zmultiples p) →
      ¬e.Untwisted → Walsh.Fine.Windows e) : FlipGoal ∧ ClearGoal :=
  both_required rh fun e a b c => Walsh.Fine.windows_orders (h e a b c)
end PrimePair
end ShortPhase
end
end

-- Criteria14
section
noncomputable section
open Complex Metric Set Filter Topology
open Conjectures.Bsd.SeedEc
namespace ShortPhase.PrimePair.OddEuler.Moment

variable {e : Env} {n : ℕ} {c : ℂ}
end ShortPhase.PrimePair.OddEuler.Moment
end
noncomputable section
open Conjectures.Bsd.SeedEc FlipReduction
open ShortPhase.PrimePair ShortPhase.PrimePair.OddEuler
open Set Filter
open scoped Topology
namespace ShortPhase.Symmetric

variable {e : Env} {n : ℕ}
def Restricted (P : Env → Prop) :=
  ∀ e : Env, e.r = 1 → (∃ p, e.seed = AddSubgroup.zmultiples p) → ¬e.Untwisted → P e
end Symmetric
end ShortPhase
end
end
