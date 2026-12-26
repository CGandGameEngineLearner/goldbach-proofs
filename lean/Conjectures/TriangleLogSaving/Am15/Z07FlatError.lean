import Conjectures.TriangleLogSaving.Am15.Z06ProductRule

section PartFlatError
noncomputable section
namespace Many
open Osc  
open Complex Finset
variable {K Q r n : ℕ} {c : ℝ} {d : Tune} {z s : ℂ} {G : ℂ → ℂ}

lemma flat_abs (g : Grid K) (hp : Site K c z) (d : Tune) (G : ℂ → ℂ)
    {a : Digit Q K} (hn : r*part a ∈ Icc 1 K) (hs : s=I ∨ s= -I) :
    ‖Complex.exp (flatArg G K Q c d z r a*s)‖ ≤ Real.exp 4 := by
  have hv := g.freq_mem (mem_Icc.mp hn).1 (mem_Icc.mp hn).2
  have ht : |(flatArg G K Q c d z r a).im| ≤ 4 := by
    rw [flatArg,add_im,ofReal_im,zero_add,mul_im,ofReal_re,ofReal_im,mul_zero,zero_add,abs_mul,abs_of_nonneg hv.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv.2).trans hp.thin
  rw [norm_exp,Real.exp_le_exp]
  rcases hs with rfl|rfl <;> simp only [mul_neg,neg_re,mul_I_re] <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2]

lemma flat_err (g : Grid K) (hp : Site K c z) (hg : Rsv.IsLogGamma G) (d : Tune)
    (hr : 0 < r) {a : Digit Q K} (hn : r*part a ∈ Icc 1 K) (hs : s=I ∨ s= -I) (k : Bool) :
    ‖shortWave G (Real.log K) (fun _ => pitch d a) 0 (chart (Real.log K) c z) (r*part a) s k -
      flatWave G K Q c d z r a s k‖ ≤ (Real.exp 4*(5*(270/K)))/Real.sqrt (r*part a:ℕ) := by
  rw [shortWave,flatWave,← sub_div,norm_div,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hk : (1000:ℝ) ≤ K := by exact_mod_cast hp.touch.large
  refine div_le_div_of_nonneg_right (times_exp_err ?_ ?_ (flat_abs g hp d G hn hs)
    (hp.touch.factorBound hg hn hs k) ?_) (by positivity)
  · rw [← sub_mul,norm_mul,show ‖s‖=1 by rcases hs with rfl|rfl <;> simp,mul_one]
    exact arg_bound hp hg d hr a
  · rw [div_le_iff₀ (by linarith)];linarith
  exact (fac_diff hp hg hn hs k).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

def flaw (K Q : ℕ) := Real.exp 4*(5*(270/K))*pot Q
lemma flaw_nn (K Q : ℕ) : 0 ≤ flaw K Q := by have := pot_pos Q;unfold flaw;positivity

lemma wing_err (g : Grid K) (hp : Site K c z) (hg : Rsv.IsLogGamma G) (d : Tune)
    (hr : 0 < r) (hs : s=I ∨ s= -I) (k : Bool) :
    ‖wing G K Q (Real.log K) d (chart (Real.log K) c z) r s k -
      flatWing G K Q c d z r s k‖ ≤ flaw K Q/Real.sqrt r := by
  rw [wing,flatWing,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum ?_)
    (mass_split (Q := Q) (K := K) (A := Real.exp 4*(5*(270/K))) (by positivity)))
  intro a ha
  exact flat_err g hp hg d hr (mem_Icc.mpr ⟨Nat.mul_pos hr (part_pos _),powers_mem.mp ha⟩) hs k
end Many
end
end PartFlatError

section PartFlatCoef
noncomputable section
namespace Many
open Osc  
open Complex Finset
open scoped ComplexConjugate
variable {K Q r : ℕ} {c : ℝ} {d : Tune} {z : ℂ} {G : ℂ → ℂ}

lemma cis_flat (G : ℂ → ℂ) (c : ℝ) (d : Tune) (r : ℕ) (a : Digit Q K) :
    cis (basePhase G c r + (pitch d a - c*Real.log (part a))) / (Real.sqrt (part a):ℂ) =
      shade G c r * (choir Q K d).term c a := by
  rw [cis_add,shade,choir_term];ring

lemma conjugate_flat (G : ℂ → ℂ) (c : ℝ) (d : Tune) (r : ℕ) (a : Digit Q K) :
    conj (cis (basePhase G c r + (pitch d a - c*Real.log (part a)))) / (Real.sqrt (part a):ℂ) =
      conj (shade G c r * (choir Q K d).term c a) := by
  rw [← cis_flat,map_div₀,conj_ofReal]

lemma denom_flat (hr : 0 < r) (a : Digit Q K) (x y t : ℂ) :
    (Real.sqrt r:ℂ) * (x*y*t/(Real.sqrt (r*part a:ℕ):ℂ)) = (x/(Real.sqrt (part a):ℂ))*y*t := by
  rw [Nat.cast_mul,Real.sqrt_mul (by positivity),ofReal_mul]
  have hn : (Real.sqrt r:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have ha := part_pos' a
  have he : (Real.sqrt (part a):ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  field_simp

lemma wave_plus (G : ℂ → ℂ) (K Q : ℕ) (c : ℝ) (d : Tune) (p : Ray) (hr : 0 < r) (a : Digit Q K)
    (k : Bool) :
    (Real.sqrt r:ℂ) * flatWave G K Q c d p.1 r a I k =
      shade G c r * (choir Q K d).term c a * chirp (node 0 p) (freq (Real.log K) (r*part a)) *
        flatFac (freq (Real.log K) (r*part a)) I k := by
  rw [flatWave,flatArg,add_mul,Complex.exp_add,denom_flat hr a,← cis_flat,cis,node,slide,ofReal_zero,sub_zero,
    chirp,show p.1*(freq (Real.log K) (r*part a):ℂ)*I = freq (Real.log K) (r*part a)*(I*p.1) by ring]

lemma wave_minus (G : ℂ → ℂ) (K Q : ℕ) (c : ℝ) (d : Tune) (p : Ray) (hr : 0 < r) (a : Digit Q K)
    (k : Bool) :
    (Real.sqrt r:ℂ) * flatWave G K Q c d p.1 r a (-I) k =
      conj (shade G c r * (choir Q K d).term c a) * chirp (-node 0 p) (freq (Real.log K) (r*part a)) *
        flatFac (freq (Real.log K) (r*part a)) (-I) k := by
  rw [flatWave,flatArg,add_mul,Complex.exp_add,denom_flat hr a,← conjugate_flat,cis,← Complex.exp_conj,
    map_mul,conj_ofReal,conj_I,node,slide,ofReal_zero,sub_zero,chirp,
    show p.1*(freq (Real.log K) (r*part a):ℂ)*(-I) = freq (Real.log K) (r*part a)*(-(I*p.1)) by ring]
end Many
end
end PartFlatCoef

section PartLeg
noncomputable section
namespace Many
open Osc  
open Complex Finset
open scoped ComplexConjugate

def spread {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (K Q r : ℕ) (d : Tune) (c : ℝ)
    (F : ℝ → E) := ∑ a ∈ powers Q K r, (choir Q K d).term c a • F (freq (Real.log K) (r*part a))

lemma leg_sum {ι : Type} [DecidableEq ι] (p : Ray) (s : Finset ι) (A B : ι → Bool → ℂ) :
    leg p (fun k => ∑ a ∈ s, A a k) (fun k => ∑ a ∈ s, B a k) =
      ∑ a ∈ s, leg p (A a) (B a) := by
  induction s using Finset.induction_on with
  | empty => simp [leg]
  | insert a s ha ih =>
    simp only [sum_insert ha,← ih]
    simp [leg,mul_add];ring

lemma leg_flat (G : ℂ → ℂ) (K Q : ℕ) (c : ℝ) (d : Tune) (p : Ray) {r : ℕ} (hr : 0 < r) :
    (Real.sqrt r:ℂ) • leg p (flatWing G K Q c d p.1 r I) (flatWing G K Q c d p.1 r (-I)) =
      shade G c r • spread K Q r d c (port 0 p) := by
  unfold flatWing spread
  simp only [leg_scale,mul_sum,wave_plus G K Q c d p hr,wave_minus G K Q c d p hr,smul_sum]
  rw [leg_sum]
  exact sum_congr rfl fun a ha => by rw [leg_shape,mul_smul]
end Many
end
end PartLeg

section PartReanchor
noncomputable section
namespace Many
open Osc  
open Complex Finset
open scoped ComplexConjugate

lemma freq_shift {K Q r : ℕ} (hr : 0 < r) (a : Digit Q K) :
    freq (Real.log K) (r*part a) = freq (Real.log K) r - Real.log (part a)/Real.log K := by
  have ha := part_pos' a
  unfold freq loc
  rw [Nat.cast_mul,Real.log_mul (by positivity) ha.ne',add_div,sub_add_eq_sub_sub]

lemma mix_move {K Q : ℕ} (d : Tune) (c j v : ℝ) (a : Digit Q K) :
    (choir Q K d).term c a * cis (j*(v-Real.log (part a)/Real.log K)) =
    cis (j*v) * (choir Q K d).term (c+j/Real.log K) a := by
  rw [choir_term,choir_term,div_mul_eq_mul_div,mul_div_assoc',← cis_add,← cis_add]
  congr 2
  ring

lemma spread_move {r K Q : ℕ} (hr : 0 < r) (d : Tune) (c j : ℝ) (p : Ray) :
    spread K Q r d c (port 0 p) = cis (j*freq (Real.log K) r) •
      spread K Q r d (c+j/Real.log K) (port j p) := by
  rw [spread,spread,smul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [port_move p j,freq_shift hr,← mul_smul,← mul_smul,mix_move]

lemma back_sum {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Vec) : back (∑ a ∈ s, f a) = ∑ a ∈ s, back (f a) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];simp [back]
  | insert a s ha ih => rw [sum_insert ha,sum_insert ha,back_add,ih]

lemma spread_back (K Q r : ℕ) (d : Tune) (c j : ℝ) (p : Ray) :
    back (spread K Q r d c (port j p)) = spread K Q r d c (stern j p) := by
  simp only [spread,back_sum,back_smul,stern]
lemma spread_span (K Q r : ℕ) (d : Tune) (c j : ℝ) (p q : Ray) :
    spread K Q r d c (spanVec j p q) = spread K Q r d c (port j p)+spread K Q r d c (stern j q) := by
  simp only [spread,spanVec,smul_add,sum_add_distrib]
end Many
end
end PartReanchor

section PartWide
noncomputable section
namespace Many
open scoped Classical
open Osc Complex Finset
variable {K Q r : ℕ} {G : ℂ → ℂ} {z s : ℂ}

def height (Q : ℕ) := 2*Real.exp 17*pot Q
lemma height_pos (Q : ℕ) : 0 < height Q := by have := pot_pos Q;unfold height;positivity

lemma wing_le (hz : Close K z) (hg : Rsv.IsLogGamma G) (d : Tune)
    (hr : 0 < r) (hs : s = I ∨ s = -I) (k : Bool) :
    ‖wing G K Q (Real.log K) d z r s k‖ ≤ height Q / Real.sqrt r := by
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum ?_) (mass_split (A := 2*Real.exp 17) (Q := Q) (K := K) (by positivity)))
  intro a ha
  have hn : r*part a ∈ Icc 1 K := mem_Icc.mpr ⟨Nat.mul_pos hr (part_pos _),powers_mem.mp ha⟩
  exact hz.short hg (fun _ => pitch d a) 0 hn hs k

lemma row_le (hz : Close K z) (hg : Rsv.IsLogGamma G) (d : Tune)
    (hr : 0 < r) (k : Bool) (t : ℝ) :
    ‖row G K Q (Real.log K) d z k r t‖ ≤ 2*height Q/Real.sqrt r := by
  exact (oscillate_le _ _ _).trans
    ((add_le_add (wing_le hz hg d hr (Or.inl rfl) k)
      (wing_le hz hg d hr (Or.inr rfl) k)).trans_eq (by ring))

lemma all_var (hk : 100 ≤ Real.log K) :
    ∑ r ∈ axes Q K, (2*height Q/Real.sqrt r)^2 ≤ (2*height Q*Real.log K)^2 := by
  simp_rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _),div_eq_mul_inv]
  rw [← mul_sum,mul_pow (2*height Q) (Real.log K)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hs : axes Q K ⊆ Icc 1 K := axes_sub.trans (filter_subset _ _)
  exact (sum_le_sum_of_subset_of_nonneg hs (by intros;positivity)).trans
    ((harmonic_upper K).trans (by nlinarith))

lemma total_mom (hq : 2 ≤ Q) (hz : Close K z) (hg : Rsv.IsLogGamma G)
    (d : Tune) (k : Bool) {p : ℕ} (hp : 1 ≤ p) :
    Mom (cube (Fin (K+1))) p (total (axes Q K) (row G K Q (Real.log K) d z k))
      (kh p * (2*height Q*Real.log K)) := by
  have he : Set.InjOn (ix K) (axes Q K:Set ℕ) := ix_inj.mono (by exact axes_odd hq)
  have hh := height_pos Q
  have hh' : 0 < Real.log K := by linarith [hz.log]
  exact khin (G := row G K Q (Real.log K) d z k) he
    (fun i _ => oscillate_cont _ _) (fun i _ => oscillate_neg _ _)
    (fun i hi => row_le hz hg d (axes_mem.mp hi).1.le k)
    (all_var hz.log) hp (by positivity)
end Many
end
end PartWide

section PartLocal
noncomputable section
namespace Many
open Osc  
open Filter Topology Complex
open PrimeRows (X angle)
variable {K Q : ℕ} {G : ℂ → ℂ} {h c : ℝ}

def localF (G : ℂ → ℂ) (K Q : ℕ) (d : Tune) (h c : ℝ) (x : X K) :=
  rnd G K Q d x ∘ chart h c

lemma localF_der (hg : Rsv.IsLogGamma G) (d : Tune) (x : X K) {z : ℂ}
    (hz : Zone K (chart h c z)) : deriv (localF G K Q d h c x) z =
      (deriv (rnd G K Q d x) (chart h c z)) * (1/(h:ℂ)) :=
  ((show DifferentiableAt ℂ (rnd G K Q d x) (chart h c z) from
    (hz.field_an hg _).differentiableAt).hasDerivAt.comp z (chart_der h c z)).deriv

lemma localF_an (hg : Rsv.IsLogGamma G) (d : Tune) (x : X K) {z : ℂ}
    (hz : Zone K (chart h c z)) : AnalyticAt ℂ (localF G K Q d h c x) z :=
  (hz.field_an hg _).comp (chart_an _ _ _)

lemma localF_finite (hg : Rsv.IsLogGamma G) (d : Tune) (x : X K) (hh : 0 < h)
    {D : Set ℂ} (hc : IsCompact D) (hz : ∀ z ∈ D, Zone K (chart h c z)) :
    {z | z ∈ D ∧ localF G K Q d h c x z = 0}.Finite := by
  have hch : Continuous (chart h c) := continuous_iff_continuousAt.mpr
    fun z => (chart_an h c z).continuousAt
  have hfin := finite_field hg (phase Q d x) (hc.image hch) (K := K)
    (by rintro _ ⟨z,hz',rfl⟩; exact hz z hz')
  refine (hfin.image (unwind h c)).subset fun z hs =>
    ⟨chart h c z, ⟨⟨z,hs.1,rfl⟩,hs.2⟩,unwind_chart hh z⟩
end Many
end
end PartLocal
