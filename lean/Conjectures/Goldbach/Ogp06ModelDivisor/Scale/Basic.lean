import Conjectures.Goldbach.Ogp06ModelDivisor.Harmonic.Cloud

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

structure Zoom (z : ℕ → ℝ) : Prop where
  grow : Tendsto z atTop atTop
  cap : ∀ᶠ H : ℕ in atTop, z H ≤ H

def Fits (z r : ℕ → ℝ) : Prop :=
  ∀ A : ℝ, ∀ᶠ H : ℕ in atTop, A*center H*log (z H) ≤ log (r H)

def slopeAt (z : ℕ → ℝ) (H : ℕ) := 1 / log (z H)

lemma sizeAt_zoom (h : 0 < α) (h' : α < 1) : Zoom (sizeAt α) := by
  refine ⟨size_grow h,?_⟩
  simpa only [Real.rpow_one] using size_below h' (show (0:ℝ) < 1 from one_pos)

lemma sizeAt_fit (h : α < β) : Fits (sizeAt α) (sizeAt β) := by
  intro A
  have hh : 0 < (β-α)/2 := by linarith
  filter_upwards [slow hh 1,compare_power |A| (show (β-α)/2 < β-α by linarith),
    centers.eventually_ge_atTop 0,logs.eventually_gt_atTop 0] with H h₁ h₂ hy hl
  rw [Real.rpow_one] at h₁
  rw [sizeAt,sizeAt,Real.log_exp,Real.log_exp]
  have hh' := (mul_le_mul (le_abs_self A) h₁ hy (abs_nonneg _)).trans h₂
  rwa [Real.rpow_sub hl,le_div_iff₀ (by positivity)] at hh'

lemma sizeAt_pow (h : 0 < α) (K : ℝ) :
    ∀ᶠ H : ℕ in atTop, log H ^ K ≤ sizeAt α H := by
  have hh : 0 < α/2 := by linarith
  filter_upwards [slow hh 1,compare_power |K| (show α/2 < α by linarith),
    centers.eventually_ge_atTop 0,logs.eventually_gt_atTop 0] with H h₁ h₂ hy hl
  rw [Real.rpow_one] at h₁
  rw [Real.rpow_def_of_pos hl,sizeAt,Real.exp_le_exp,mul_comm]
  exact (mul_le_mul (le_abs_self K) h₁ hy (abs_nonneg _)).trans h₂

lemma Zoom.slope (h : Zoom z) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, 0 < slopeAt z H ∧ slopeAt z H ≤ δ := by
  filter_upwards [(Real.tendsto_log_atTop.comp h.grow).eventually_ge_atTop (1/δ)] with H hH
  change 1/δ ≤ log (z H) at hH
  have hx := (show (0:ℝ)<1/δ by positivity).trans_le hH
  exact ⟨by unfold slopeAt;positivity,(div_le_iff₀ hx).mpr
    (by rw [mul_comm];exact (div_le_iff₀ hδ).mp hH)⟩

lemma Zoom.factors (h : Zoom z) :
    ∀ᶠ H : ℕ in atTop, ∀ p ∈ primes (z H), (p:ℝ)^(slopeAt z H) ≤ 3 := by
  filter_upwards [h.slope one_pos,h.grow.eventually_gt_atTop 1] with H ht hz p hp
  have hp' := ((mem_primes (zero_le_one.trans hz.le)).mp hp).2
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hp' ht.1.le).trans ?_
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hz),slopeAt,mul_one_div,
    div_self (Real.log_pos hz).ne']
  linarith only [Real.exp_one_lt_d9]

lemma Fits.exp_power (h : Fits z r) (hz : Zoom z) (hr : Zoom r) (K : ℝ) :
    ∀ᶠ H : ℕ in atTop, log H ^ K ≤ (r H)^(slopeAt z H) := by
  filter_upwards [h K,hz.grow.eventually_gt_atTop 1,hr.grow.eventually_gt_atTop 0,
    logs.eventually_gt_atTop 0] with H hH hZ hR hl
  rw [Real.rpow_def_of_pos hl,Real.rpow_def_of_pos hR,Real.exp_le_exp,slopeAt,
    mul_one_div,le_div_iff₀ (Real.log_pos hZ),mul_comm _ K]
  exact hH

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

lemma Zoom.rankin (h : Zoom z) (ha : Tame (priced C A)) (hc : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ H : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ primes (z H) →
      Rankin S A C (slopeAt z H) (log H ^ K) := by
  obtain ⟨u,K,hu,hK,h₁⟩ := ha.rankin hc
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [h.cap,h.factors,h.slope hu,mass_bound,logs.eventually_gt_atTop 0]
    with H hz hf ht hm hl S hs
  refine (h₁ _ ht.2 S ((primeSet_primes _).sub hs) (fun p hp => hf _ (hs hp))).weaken ?_
  rw [Real.rpow_def_of_pos hl,Real.exp_le_exp]
  exact (mul_le_mul_of_nonneg_left (hm S (hs.trans (primes_mono hz))) hK.le).trans_eq
    (by unfold center;ring)

lemma Fits.beats (h : Fits z r) (hz : Zoom z) (hr : Zoom r) (hC : 0 ≤ C)
    (K A : ℝ) :
    ∀ᶠ H : ℕ in atTop, C*(log H ^ K)/(r H)^(slopeAt z H) ≤ log H ^ A := by
  filter_upwards [h.exp_power hz hr (K+1-A),compare_power C (show K < K+1 by linarith),
    logs.eventually_gt_atTop 0,hr.grow.eventually_gt_atTop 0] with H h₁ h₂ hl hR
  rw [div_le_iff₀ (by positivity)]
  refine h₂.trans ?_
  calc
    _ = log H ^ A * log H ^ (K+1-A) := by rw [← Real.rpow_add hl]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)

lemma size_cutoff (k : ℕ) (h : α < 1) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, cutoff k (sizeAt α H) ≤ (H:ℝ)^δ := by
  have hk : 0 < height k := by unfold height;omega
  have he : 0 < (5:ℝ)*(height k:ℝ) := by positivity
  filter_upwards [size_below h (div_pos hδ he),eventually_gt_atTop 0] with H hh hH
  have h₀ : 0 < sizeAt α H := Real.exp_pos _
  calc
    _ ≤ (((H:ℝ)^(δ/(5*height k:ℝ)))^5)^(height k) := by unfold cutoff;gcongr
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_mul_natCast (by positivity)]
      congr 1
      push_cast
      field_simp

lemma Fits.rankin_tail (h : Fits z r) (hz : Zoom z) (hr : Zoom r)
    (ha : Tame (priced C A)) (hc : 0 ≤ C) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ primes (z H) → ∀ U : Finset ℕ,
      (∀ n ∈ U, smooth S n) → (∀ n ∈ U, r H ≤ (n:ℝ)) →
      ∑ n ∈ U, |profile S A n| * price C S n ≤ log H ^ B := by
  obtain ⟨K,_,hK⟩ := hz.rankin ha hc
  filter_upwards [hK,h.beats hz hr zero_le_one K B,hz.slope one_pos,hr.grow.eventually_gt_atTop 0]
    with H h₁ h₂ ht hR S hs U hU hb
  rw [one_mul] at h₂
  exact ((h₁ S hs).tail hc ht.1.le hR hU hb).trans h₂

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

lemma cut_large (f : Form N k χ a) :
    ∃ w₀ : ℝ, 1 ≤ w₀ ∧ ∀ w ≥ w₀, ∀ T : Finset ℕ, PrimeSet T →
      (∀ p ∈ T, w < (p:ℝ)) → Disjoint (primes w) T ∧
        (∀ p ∈ T, Good (wt k a) p) ∧
        |ratioAt (wt k a) (primes w) T| ≤ w₀ := by
  obtain ⟨C,hc,h⟩ := adjustment f
  obtain ⟨x,hx⟩ := eventually_atTop.mp h
  obtain ⟨P,hP⟩ := eventually_atTop.mp (good_eventual f)
  refine ⟨max (max x C) (max P 1),?_,?_⟩
  · exact (le_max_right _ _).trans (le_max_right _ _)
  intro w hw T ht hh
  have h₁ := (le_max_left _ _).trans hw
  have h₂ := (le_max_right _ _).trans hw
  have hn : 0 ≤ w := zero_le_one.trans ((le_max_right _ _).trans h₂)
  refine ⟨disjoint_left.mpr (fun p hp hp' => (not_lt_of_ge ((mem_primes hn).mp hp).2)
    (hh p hp')),fun p hp => hP p ((Nat.cast_le (α:=ℝ)).mp ?_) (ht _ hp),?_⟩
  · exact ((le_max_left _ _).trans h₂).trans (hh p hp).le
  exact (ratio_abs_le f _ ht).trans ((hx w ((le_max_left _ _).trans h₁)).trans
    ((le_max_right _ _).trans (le_max_left _ _)))

def CloseAt (W : ℕ → ℝ) (H : ℕ) (w₀ z r Z E : ℝ) :=
  ∀ w : ℝ, w₀ ≤ w → w ≤ z → ∀ T : Finset ℕ, T ⊆ primes z → (∀ p ∈ T, w < (p:ℝ)) →
  ∀ X ≥ Z, LinkedRate W (primes w) T X r (log H ^ E)

lemma LinkedRate.weaken (h : LinkedRate W S T X R E) (he : E ≤ D) :
    LinkedRate W S T X R D := fun q hq hq' hs b => (h q hq hq' hs b).trans he

theorem Fits.precision (h : Fits z r) (hz : Zoom z) (hr : Zoom r)
    (f : Form N k χ a) (hn : ¬ CM a) :
    ∃ w₀ : ℝ, 1 ≤ w₀ ∧ ∀ E : ℝ, ∀ᶠ H : ℕ in atTop,
      CloseAt (wt k a) H w₀ (z H) (r H) (cutoff k (r H)) E := by
  obtain ⟨w₀,hw₀,hc⟩ := cut_large f
  obtain ⟨B,hB,hb⟩ := (linear f.weights).bd
  obtain ⟨C,hC,g⟩ := beyond_form f hn
  obtain ⟨K,hK,h₁⟩ := hz.rankin (tame_model f) zero_le_one
  obtain ⟨J,hJ,h₂⟩ := hz.rankin tame_exclude (by norm_num)
  have hw' := zero_lt_one.trans_le hw₀
  refine ⟨w₀,hw₀,fun E => ?_⟩
  filter_upwards [h₁,h₂,hz.slope one_pos,hr.grow.eventually g,hr.grow.eventually_ge_atTop 1,
    logs.eventually_ge_atTop 1,h.beats hz hr (show 0 ≤ 2*(B+C)+8*w₀ by positivity) (K+J) E]
    with H h₁ h₂ ht hg hR hl hv w hw hw' T ht' htt X hx
  have hT := (primeSet_primes _).sub ht'
  obtain ⟨hd,ha,hrat⟩ := hc w hw T hT htt
  have hl' := zero_lt_one.trans_le hl
  have hu : 0 < r H := zero_lt_one.trans_le hR
  have h₃ := (h₁ _ (primes_mono hw')).weaken
    (Real.rpow_le_rpow_of_exponent_le hl (le_add_of_nonneg_right hJ.le))
  have h₄ := (h₂ _ ht').weaken
    (Real.rpow_le_rpow_of_exponent_le hl (le_add_of_nonneg_left hK.le))
  refine (bridge f hn hb hB hg hC.le hR ht.1.le ht.2 (by positivity) (primeSet_primes _)
    ha hd h₃ h₄ hx).weaken (le_trans ?_ hv)
  gcongr

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

def ZeroAP (W V : ℕ → ℝ) (c : ℝ) (H : ℕ) (w δ E : ℝ) :=
  ∀ X ≥ (H:ℝ)^δ, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ w → ∀ b,
    |ap W q b X - c * ap V q b X| ≤ log H ^ E

def Matched (W : ℕ → ℝ) (H : ℕ) (A z δ E : ℝ) :=
  ∀ w : ℝ, log H ^ A ≤ w → w ≤ z → ∀ T : Finset ℕ, T ⊆ primes z → (∀ p ∈ T, w < (p:ℝ)) →
    ZeroAP (without T W) (model (primes w) W) (ratioAt W (primes w) T) H w δ E

theorem matched (f : Form N k χ a) (hn : ¬ CM a) (hA : 0 < A₀)
    (ha : 0 < α) (ha' : α < 1) (hδ : 0 < δ) (E : ℝ) :
    ∀ᶠ H : ℕ in atTop, Matched (wt k a) H A₀ (sizeAt α H) δ E := by
  obtain ⟨β,h₁,h₂⟩ := exists_between ha'
  obtain ⟨w₀,_,h⟩ := (sizeAt_fit h₁).precision (sizeAt_zoom ha ha')
    (sizeAt_zoom (ha.trans h₁) h₂) f hn
  filter_upwards [h E,((tendsto_rpow_atTop hA).comp logs).eventually_ge_atTop w₀,
    logs.eventually_ge_atTop 1,size_cutoff k h₂ hδ]
    with H hH hL hl hx w hw hw' T ht ht' X hX q hq hq' b
  exact hH w (hL.trans hw) hw' T ht ht' X (hx.trans hX) q hq
    (hq'.trans (hw'.trans (sizeAt_mono hl h₁.le))) (cover hq') b

def err (W : ℕ → ℝ) (S T : Finset ℕ) (n : ℕ) : ℝ :=
  without T W n - ratioAt W S T * model S W n

lemma ap_sub_eq (W V : ℕ → ℝ) (c : ℝ) (q b : ℕ) (X : ℝ) :
    ap (fun n => W n - c*V n) q b X = ap W q b X - c*ap V q b X := by
  rw [ap_res,ap_res,ap_res,normSum,normSum,normSum,← mul_div_assoc,← sub_div,
    mul_sum,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  by_cases h : res q b n <;> simp [mask,h]

theorem err_ap (f : Form N k χ a) (hn : ¬ CM a) (hA : 0 < A₀)
    (ha : 0 < α) (ha' : α < 1) (hδ : 0 < δ) (E : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ w : ℝ, log H ^ A₀ ≤ w → w ≤ sizeAt α H →
      ∀ T : Finset ℕ, T ⊆ primes (sizeAt α H) → (∀ p ∈ T, w < (p:ℝ)) →
      ∀ X ≥ (H:ℝ)^δ, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ w → ∀ b,
        |ap (err (wt k a) (primes w) T) q b X| ≤ log H ^ E := by
  filter_upwards [matched f hn hA ha ha' hδ E] with H h w hw hw' T ht ht' X hx q hq hq' b
  unfold err
  rw [ap_sub_eq]
  exact h _ hw hw' _ ht ht' _ hx _ hq hq' b

end OGP.Model
end
end
