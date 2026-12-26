import Conjectures.TriangleLogSaving.Br01.Z07Unit
import Conjectures.TriangleLogSaving.Br01.Z06Phase
import Conjectures.TriangleLogSaving.Br01.Z03Cube

section PartWave
noncomputable section
namespace Osc
open Filter Topology Complex
open PrimeRows (X angle coord)
open scoped ComplexConjugate

def turn (t : ℝ) := Complex.exp (((2*Real.pi*t:ℝ):ℂ)*I)
def oscillate (A B : ℂ) (t : ℝ) := A * turn t + B * conj (turn t)

lemma turn_one (t : ℝ) : ‖turn t‖ = 1 := by simp [turn,norm_exp]
lemma turn_half (t : ℝ) : turn (t+1/2) = -turn t := by
  unfold turn
  rw [show 2*Real.pi*(t+1/2) = 2*Real.pi*t + Real.pi by ring,
    ofReal_add,add_mul,Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one]

lemma oscillate_cont (A B : ℂ) : Continuous (oscillate A B) := by
  unfold oscillate turn; fun_prop
lemma oscillate_neg (A B : ℂ) (t : ℝ) : oscillate A B (t+1/2) = -oscillate A B t := by
  simp only [oscillate,turn_half,map_neg,mul_neg];ring
lemma oscillate_le (A B : ℂ) (t : ℝ) : ‖oscillate A B t‖ ≤ ‖A‖+‖B‖ := by
  apply (norm_add_le _ _).trans
  simp only [norm_mul,norm_conj,turn_one,mul_one,le_refl]

def waveArg (G : ℂ → ℂ) (d : ℕ → ℝ) (b : ℝ) (z : ℂ) (n : ℕ) :=
  Rsv.th G z + ((2*Real.pi*(val2 n:ℝ)*b+d n:ℝ):ℂ) - z*(Real.log n:ℂ)
def factor (G : ℂ → ℂ) (h : ℝ) (z : ℂ) (n : ℕ) (s : ℂ) (k : Bool) :=
  if k then (deriv (Rsv.th G) z - (Real.log n:ℂ)) * s / h else 1
def shortWave (G : ℂ → ℂ) (h : ℝ) (d : ℕ → ℝ) (b : ℝ) (z : ℂ) (n : ℕ) (s : ℂ) (k : Bool) :=
  Complex.exp (waveArg G d b z n * s) * factor G h z n s k / (Real.sqrt n:ℂ)
def wing (G : ℂ → ℂ) (K : ℕ) (h : ℝ) (d : ℕ → ℝ) (b : ℝ) (z : ℂ)
    (r : ℕ) (s : ℂ) (k : Bool) :=
  ∑ a ∈ powers K r, shortWave G h d b z (r*2^a) s k
def row (G : ℂ → ℂ) (K : ℕ) (h : ℝ) (d : ℕ → ℝ) (b : ℝ) (z : ℂ)
    (k : Bool) (r : ℕ) :=
  oscillate (wing G K h d b z r I k) (wing G K h d b z r (-I) k)
def probe (G : ℂ → ℂ) (h : ℝ) (a : ℕ → ℝ) (z : ℂ) (n : ℕ) (k : Bool) :=
  if k then slopeTerm G a z n * (1/h) else term G a z n

lemma split_wave (w : ℂ) (t : ℝ) :
    Complex.exp ((w+(2*Real.pi*t:ℝ))*I) = Complex.exp (w*I)*turn t ∧
    Complex.exp (-(w+(2*Real.pi*t:ℝ))*I) = Complex.exp (w*(-I))*conj (turn t) := by
  unfold turn
  rw [add_mul,Complex.exp_add,neg_add,add_mul,Complex.exp_add]
  simp [← Complex.exp_conj,map_ofNat]

variable {r K : ℕ}

lemma arg_odd (G : ℂ → ℂ) (d : ℕ → ℝ) (z : ℂ) (hr : Odd r) (x : X K) (a : ℕ) :
    Rsv.th G z + ((angle 2 x + d) (r*2^a):ℂ) - z*(Real.log (r*2^a:ℕ):ℂ) =
    waveArg G d (coord x 2) z (r*2^a) + ((2*Real.pi*(if r=1 then 0 else coord x r):ℝ):ℂ) := by
  rw [waveArg,Pi.add_apply,angle_odd x hr,val_odd hr]
  push_cast
  ring

lemma probe_odd (G : ℂ → ℂ) (h : ℝ) (d : ℕ → ℝ) (z : ℂ) (hr : Odd r) (x : X K)
    (a : ℕ) (k : Bool) :
    probe G h (angle 2 x + d) z (r*2^a) k =
      oscillate (shortWave G h d (coord x 2) z (r*2^a) I k)
        (shortWave G h d (coord x 2) z (r*2^a) (-I) k) (if r=1 then 0 else coord x r) := by
  have he := split_wave (waveArg G d (coord x 2) z (r*2^a)) (if r=1 then 0 else coord x r)
  cases k <;>
    simp only [probe,slopeTerm,term, Bool.false_eq_true, ↓reduceIte, arg_odd G d z hr x,
      Complex.cos, Complex.sin, he.1,he.2,oscillate, shortWave, factor] <;> ring
end Osc
end
end PartWave

section PartShort
noncomputable section
namespace Osc
open Complex Finset
open scoped ComplexConjugate

def height : ℝ := 8*Real.exp 17
lemma height_pos : 0 < height := by unfold height;positivity

variable {G : ℂ → ℂ} {K n : ℕ} {z s : ℂ}

lemma Close.argBound (hz : Close K z) (hg : Rsv.IsLogGamma G) (d : ℕ → ℝ)
    (b : ℝ) (hn : n ∈ Icc 1 K) : |(waveArg G d b z n).im| ≤ 17 := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
  have hv : Real.log n ≤ Real.log K := Real.log_le_log (by linarith)
    (by exact_mod_cast (mem_Icc.mp hn).2)
  rw [waveArg,sub_im,add_im,ofReal_im,add_zero,mul_im,ofReal_re,ofReal_im,mul_zero,zero_add]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (Real.log_nonneg hp)]
  linarith [mul_le_mul_of_nonneg_left hv (abs_nonneg z.im),hz.thin,hz.psi_im hg]

lemma Close.factorBound (hz : Close K z) (hg : Rsv.IsLogGamma G)
    (hn : n ∈ Icc 1 K) (hs : s = I ∨ s = -I) (k : Bool) :
    ‖factor G (Real.log K) z n s k‖ ≤ 2 := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
  have hv : Real.log n ≤ Real.log K := Real.log_le_log (by linarith)
    (by exact_mod_cast (mem_Icc.mp hn).2)
  cases k
  · simp [factor]
  have he : ‖s‖ = 1 := by rcases hs with rfl|rfl <;> simp
  have hl : 0 < Real.log K := by linarith [hz.log]
  simp only [factor, ↓reduceIte, norm_div,norm_mul,he,mul_one,norm_real,
    Real.norm_eq_abs,abs_of_pos hl, div_le_iff₀ hl]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (Real.log K:ℂ) _).trans
  rw [← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hv)]
  have hm : 9/(K:ℝ) ≤ 1 := (div_le_iff₀ (by linarith [hz.zone.k])).mpr
    (by linarith [hz.zone.k])
  linarith [Real.log_nonneg hp,hz.zone.der hg,hz.log]

lemma Close.short (hz : Close K z) (hg : Rsv.IsLogGamma G) (d : ℕ → ℝ)
    (b : ℝ) (hn : n ∈ Icc 1 K) (hs : s = I ∨ s = -I) (k : Bool) :
    ‖shortWave G (Real.log K) d b z n s k‖ ≤ 2*Real.exp 17/Real.sqrt n := by
  have he : (waveArg G d b z n * s).re ≤ 17 := by
    have hh := abs_le.mp (hz.argBound hg d b hn)
    rcases hs with rfl|rfl <;> simp only [mul_neg,neg_re,mul_I_re] <;> linarith
  rw [shortWave,norm_div,norm_mul,norm_exp,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_comm 2]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (Real.exp_le_exp.mpr he) (hz.factorBound hg hn hs k) (norm_nonneg _)
      (Real.exp_pos _).le) (Real.sqrt_nonneg _)

lemma sum_dyadic (A : Finset ℕ) : (∑ a ∈ A, (Real.sqrt 2)⁻¹ ^ a) ≤ 4 := by
  have hl : 4/3 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hp : 0 < (Real.sqrt 2)⁻¹ := by positivity
  have hh : (Real.sqrt 2)⁻¹ ≤ 3/4 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)];linarith
  have he := hasSum_geometric_of_lt_one hp.le (by linarith)
  apply (he.summable.sum_le_tsum A (fun i hi => by positivity)).trans
  rw [he.tsum_eq]
  rw [inv_le_iff_one_le_mul₀ (by linarith)];linarith
end Osc
end
end PartShort

section PartRoster
noncomputable section
namespace Osc
open Filter Topology Finset Complex
open PrimeRows (X angle coord)
open scoped ComplexConjugate

def readout (G : ℂ → ℂ) (K : ℕ) (h : ℝ) (d : ℕ → ℝ) (z : ℂ)
    (k : Bool) (x : X K) :=
  if k then deriv (rnd G K d x) z * (1/h) else rnd G K d x z
def small (K : ℕ) (h : ℝ) (z : ℂ) (k : Bool) :=
  if k then deriv (remTerm K) z * (1/h) else remTerm K z

def total (s : Finset ℕ) {K : ℕ} (g : ℕ → ℝ → ℂ) (x : X K) :=
  ∑ r ∈ s, g r (coord x r)

variable {G : ℂ → ℂ} {K : ℕ} {z : ℂ} {s : Finset ℕ}

lemma split_odds (G : ℂ → ℂ) (h : ℝ) (d : ℕ → ℝ) (z : ℂ) (k : Bool) (x : X K) :
    (∑ n ∈ Icc 1 K, probe G h (angle 2 x + d) z n k) =
    ∑ r ∈ odds K, row G K h d (coord x 2) z k r (if r=1 then 0 else coord x r) := by
  rw [decompose K (fun n => probe G h (angle 2 x+d) z n k)]
  refine sum_congr rfl fun r hr => ?_
  have ho := (odds_mem.mp hr).2.2
  simp only [probe_odd G h d z ho x,row,wing,oscillate,Finset.sum_mul,
    Finset.sum_add_distrib]

lemma odd_total (f : ℕ → ℝ → ℂ) (x : X K) (hm : 1 ∈ odds K) :
    (∑ r ∈ odds K, f r (if r=1 then 0 else coord x r)) =
      f 1 0 + total (axes K) f x := by
  rw [← add_sum_erase _ _ hm,ite_eq_left rfl]
  refine congrArg (f 1 0 + ·) ?_
  unfold total axes
  exact sum_congr rfl fun r hr => by rw [ite_eq_right (mem_erase.mp hr).1]

lemma total_identity (f : ℕ → ℝ → ℂ) (s : Finset ℕ) (x y : X K)
    (he : ∀ i ∈ s, coord x i = coord y i) : total s f x = total s f y := by
  unfold total
  exact sum_congr rfl fun i hi => by rw [he i hi]

lemma split_readout (hg : Rsv.IsLogGamma G) (hz : Zone K z) (h : ℝ) (d : ℕ → ℝ)
    (k : Bool) (x : X K) :
    readout G K h d z k x = small K h z k + row G K h d (coord x 2) z k 1 0 +
      total (axes K) (row G K h d (coord x 2) z k) x := by
  have he : readout G K h d z k x = small K h z k +
      ∑ n ∈ Icc 1 K, probe G h (angle 2 x + d) z n k := by
    cases k
    · rfl
    simp only [readout,rnd,small,probe,↓reduceIte,slope_eq hg hz,add_mul,sum_mul]
  have hm : 1 ∈ odds K := odds_mem.mpr ⟨le_rfl,by have := hz.large;omega,odd_one⟩
  rw [he,split_odds,odd_total _ _ hm,← add_assoc]

def renew (s : Finset ℕ) (x y : X K) := choose (s.image (ix K)) x y

lemma renew_in (x y : X K) {r : ℕ} (hr : r ∈ s) :
    coord (renew s x y) r = coord y r :=
  ite_eq_left (mem_image_of_mem (ix K) hr)

lemma renew_out (x y : X K) {r : ℕ} (hs : s ⊆ odds K) (hr : r ≤ K) (ho : r ∉ s) :
    coord (renew s x y) r = coord x r := by
  apply ite_eq_right
  intro h
  obtain ⟨m,hm,he⟩ := mem_image.mp h
  have ht := congrArg Fin.val he
  unfold ix at ht
  rw [num_eq (odds_mem.mp (hs hm)).2.1,num_eq hr] at ht
  exact ho (ht ▸ hm)

lemma renew_two (x y : X K) (hs : s ⊆ odds K) (hk : 2 ≤ K) :
    coord (renew s x y) 2 = coord x 2 := by
  refine renew_out x y hs hk (fun h => ?_)
  have := (odds_mem.mp (hs h)).2.2
  simp [Nat.odd_iff] at this

lemma renew_readout (hg : Rsv.IsLogGamma G) (hz : Zone K z) (h : ℝ) (d : ℕ → ℝ)
    (k : Bool) (x y : X K) :
    readout G K h d z k (renew (axes K) x y) =
      small K h z k + row G K h d (coord x 2) z k 1 0 +
      total (axes K) (row G K h d (coord x 2) z k) y := by
  rw [split_readout hg hz,renew_two x y axes_sub (by have := hz.large;omega)]
  rw [total_identity _ _ _ y (fun r hr => renew_in x y hr)]
end Osc
end
end PartRoster

section PartIndep
noncomputable section
namespace Osc
open MeasureTheory Finset

variable {ι α 𝕜 : Type} [Fintype ι] [RCLike 𝕜]

lemma cube_prod (s : Finset ι) (f : ι → ℝ → 𝕜) :
    (∫ x, ∏ i ∈ s, f i (x i) ∂cube ι) = ∏ i ∈ s, ∫ t, f i t ∂unitLaw := by
  classical
  let g (i : ι) (t : ℝ) := if i ∈ s then f i t else (1:𝕜)
  have he (x : ι → ℝ) : (∏ i, g i (x i)) = ∏ i ∈ s, f i (x i) := by
    rw [← prod_subset (subset_univ s) (f := fun i => g i (x i)) (by
      intro i hi hn; exact ite_eq_right hn)]
    exact prod_congr rfl (fun i hi => ite_eq_left hi)
  have hj : (∏ i, ∫ t, g i t ∂unitLaw) = ∏ i ∈ s, ∫ t, f i t ∂unitLaw := by
    rw [← prod_subset (subset_univ s) (f := fun i => ∫ t, g i t ∂unitLaw)
      (by intro i hi hn; simp [g,hn])]
    exact prod_congr rfl (fun i hi => by simp [g,hi])
  rw [← hj,← integral_fintype_prod_eq_prod g (μ := fun _ => unitLaw)]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun x => (he x).symm))

lemma cube_prod_inj (s : Finset α) (j : α → ι) (hj : Set.InjOn j (s: Set α)) (f : α → ℝ → 𝕜) :
    (∫ x, ∏ i ∈ s, f i (x (j i)) ∂cube ι) = ∏ i ∈ s, ∫ t, f i t ∂unitLaw := by
  classical
  let g (k : ι) := if h : ∃ i ∈ s, j i = k then f h.choose else fun _ => (1:𝕜)
  have he (i) (hi : i ∈ s) : g (j i) = f i := by
    have hs : ∃ r ∈ s, j r = j i := ⟨i,hi,rfl⟩
    unfold g
    rw [dif_pos hs,hj hs.choose_spec.1 hi hs.choose_spec.2]
  have hh := cube_prod (s.image j) g
  simp only [prod_image hj] at hh
  exact (integral_congr_ae (Filter.Eventually.of_forall fun x =>
    prod_congr rfl (fun i hi => by rw [he i hi]))).trans <|
      hh.trans (prod_congr rfl (fun i hi => by rw [he i hi]))

lemma rotate_int {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (h : Function.Periodic g 1) (a : ℝ) :
    (∫ t, g (t+a) ∂unitLaw) = ∫ t, g t ∂unitLaw := by
  simp only [unitLaw,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_comp_add_right]
  simpa [add_comm 1 a] using h.intervalIntegral_add_eq a 0

lemma flip_int {E H : Type} [AddCommGroup H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : H → E) {g : ℝ → H} (h : ∀ t, g (t+1/2) = -g t) :
    (∫ t, f (-g t) ∂unitLaw) = ∫ t, f (g t) ∂unitLaw := by
  have hp : Function.Periodic (fun t => f (g t)) 1 := by
    intro t
    change f (g (t+1)) = _
    rw [show t+1 = t+1/2+1/2 by ring,h,h,neg_neg]
  simpa only [h] using rotate_int hp (1/2)
end Osc
end
end PartIndep
