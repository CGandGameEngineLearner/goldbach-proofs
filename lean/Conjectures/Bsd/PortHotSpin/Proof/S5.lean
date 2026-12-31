import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Complex.CauchyIntegral

-- ConductorTriangle28.lean
section
noncomputable section
open Finset Real Set Filter
namespace FlipHarm.Conductor

lemma sin_scale (x : ℝ) (n : ℕ) : |sin (n*x)| ≤ n * |sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,sin_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

lemma cos_scale (x : ℝ) (n : ℕ) :
    1 - cos (n*x) ≤ (n:ℝ)^2 * (1-cos x) := by
  have dbl (y : ℝ) : 1 - cos y = 2 * |sin (y/2)|^2 := by
    rw [sq_abs,show cos y = 2 * cos (y/2)^2 - 1 by
      rw [←cos_two_mul];ring_nf]
    linarith [sin_sq_add_cos_sq (y/2)]
  rw [dbl,dbl x,mul_div_assoc]
  have h := pow_le_pow_left₀ (abs_nonneg _) (sin_scale (x/2) n) 2
  rw [mul_pow] at h
  linarith

def tr (n : ℕ) (x : ℝ) := ∑ j ∈ range (n+1), cos ((n-2*(j:ℝ))*x)

lemma deficit (n : ℕ) (x : ℝ) :
    (n+1:ℝ) - tr n x ≤ (n+1:ℝ) * n^2 * (1-cos x) := by
  have h (j : ℕ) (hj : j ∈ range (n+1)) :
      1 - cos ((n-2*(j:ℝ))*x) ≤ (n:ℝ)^2 * (1-cos x) := by
    have hj' := mem_range.mp hj
    obtain ⟨m,hm,he⟩ : ∃ m : ℕ, m ≤ n ∧
        cos ((n-2*(j:ℝ))*x) = cos (m*x) := by
      by_cases h : 2*j ≤ n
      · refine ⟨n-2*j,by omega,?_⟩
        rw [Nat.cast_sub h];push_cast;rfl
      · refine ⟨2*j-n,by omega,?_⟩
        rw [Nat.cast_sub (by omega : n ≤ 2*j)];push_cast
        rw [← cos_neg ((2*(j:ℝ)-n)*x)]
        ring_nf
    rw [he]
    have h0 : 0 ≤ 1-cos x := sub_nonneg.mpr (cos_le_one x)
    apply (cos_scale x m).trans
    gcongr
  have z := sum_le_sum h
  rw [sum_sub_distrib,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,mul_one,←mul_assoc] at z
  exact z

lemma transfer {G : Type*} [TopologicalSpace G] (frob : ℕ → G)
    (R : G → G → Prop) (dense : ∀ N : ℕ, Dense {g | ∃ p ≥ N, p.Prime ∧ R (frob p) g})
    (n : ℕ) (a b : G → ℝ) (ha : Continuous a) (hb : Continuous b)
    (h : ∀ᶠ p in atTop, p.Prime → ∀ g, R (frob p) g →
      ∃ θ : ℝ, a g = cos θ ∧ b g = tr n θ) (g : G) :
    (n+1:ℝ) - b g ≤ (n+1:ℝ)*n^2*(1-a g) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine closure_minimal (s:={g | ∃ p ≥ N, p.Prime ∧ R (frob p) g})
    (t:={g | (n+1:ℝ) - b g ≤ (n+1:ℝ)*n^2*(1-a g)}) ?_
    (isClosed_le (by fun_prop) (by fun_prop)) (dense N g)
  rintro y ⟨p,hp,hq,hr⟩
  obtain ⟨θ,ha',hb'⟩ := hN p hp hq y hr
  exact show (n+1:ℝ) - b y ≤ (n+1:ℝ)*n^2*(1-a y) by rw [ha',hb'];exact deficit n θ


end FlipHarm.Conductor
end
end

-- ConductorAngles28.lean
section
noncomputable section
namespace FlipHarm.Conductor
open Finset Complex

/-- Power sums of the eigenvalues defining the site's symAngles. -/
theorem angles (n j : ℕ) (θ : ℝ) :
    (((range (n+1)).val.map (fun k : ℕ => exp ((n - 2*k) * θ * I))).map
      (fun z : ℂ => z ^ j)).sum = (tr n (j*θ) : ℂ) := by
  let f (k : ℕ) := exp (((n:ℂ) - 2*k)*θ*I) ^ j
  rw [Multiset.map_map]
  change ∑ k ∈ range (n+1), f k = (tr n (j*θ) : ℂ)
  apply mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0)
  rw [two_mul,←sum_range_reflect f (n+1)] 
  have h : (∑ k ∈ range (n+1), f (n+1-1-k)) = ∑ k ∈ range (n+1), f k :=
    sum_range_reflect f (n+1)
  conv_lhs => lhs;rw [h]
  rw [←sum_add_distrib,tr,ofReal_sum,mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  rw [Nat.add_sub_cancel]
  unfold f
  rw [Nat.cast_sub (by omega : k ≤ n),←exp_nat_mul,←exp_nat_mul,ofReal_cos,two_cos]
  push_cast
  congr 2 <;> ring


end FlipHarm.Conductor
end
end

-- ConductorMoment28.lean
section
noncomputable section
open Finset Real
namespace FlipHarm.Conductor

lemma tr_zero (x : ℝ) : tr 0 x = 1 := by simp [tr]

lemma tr_one (x : ℝ) : tr 1 x = 2 * cos x := by
  norm_num [tr,sum_range_succ]
  ring

lemma tr_step (n : ℕ) (x : ℝ) :
    tr (n+2) x + tr n x = tr 1 x * tr (n+1) x := by
  rw [tr_one]
  unfold tr
  rw [mul_sum]
  have he (j : ℕ) : 2 * cos x * cos (((↑(n+1:ℕ):ℝ)-2*j)*x) =
      cos (((↑(n+2:ℕ):ℝ)-2*j)*x) + cos (((n:ℝ)-2*j)*x) := by
    let y := ((↑(n+1:ℕ):ℝ)-2*j)*x
    rw [show ((↑(n+2:ℕ):ℝ)-2*j)*x = y+x by unfold y;push_cast;ring,
      show ((n:ℝ)-2*j)*x = y-x by unfold y;push_cast;ring,cos_add,cos_sub]
    unfold y;ring
  simp_rw [he]
  rw [sum_add_distrib,sum_range_succ _ (n+2),sum_range_succ (fun j : ℕ =>
    cos (((n:ℝ)-2*j)*x)) (n+1)]
  rw [show ((↑(n+2:ℕ):ℝ)-2*↑(n+2:ℕ))*x = ((n:ℝ)-2*↑(n+1:ℕ))*x by push_cast;ring]
  ac_rfl

lemma tr_bound (n : ℕ) (x : ℝ) : |tr n x| ≤ n+1 := by
  unfold tr
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (s:=range (n+1)) (fun j _ => abs_cos_le_one (((n:ℝ)-2*j)*x))

def PositiveSix (a : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∀ A B C D E F : ℝ,
    (∀ x, 0 ≤ A * tr 0 x + B * tr 1 x + C * tr 2 x +
      D * tr n x + E * tr (n+1) x + F * tr (n+2) x) →
    0 ≤ A * a 0 + B * a 1 + C * a 2 + D * a n + E * a (n+1) + F * a (n+2)

lemma recover {a : ℕ → ℝ} {y : ℝ} (ha : PositiveSix a)
    (h0 : a 0 = tr 0 y) (h1 : a 1 = tr 1 y) (h2 : a 2 = tr 2 y) :
    ∀ n, a n = tr n y := by
  have hstep (n : ℕ) : a (n+2) + a n = tr 1 y * a (n+1) := by
    let M := ((n:ℝ)+2)^2
    have hp : 0 < M := by unfold M;positivity
    have h (r : ℝ) : 0 ≤ M*r^2 + r*(a (n+2)+a n-tr 1 y*a (n+1)) := by
      have hz := ha n (1 + (tr 1 y)^2 + M*r^2) (-2*tr 1 y) 1 r (-r*tr 1 y) r (by
        intro x
        rw [tr_zero]
        have hb : tr (n+1) x ^ 2 ≤ M := by
          rw [←sq_abs];unfold M
          exact pow_le_pow_left₀ (abs_nonneg _) (by
            have hb := tr_bound (n+1) x
            push_cast at hb;linarith) _
        have e := tr_step 0 x
        rw [tr_zero] at e
        have e' := tr_step n x
        nlinarith [sq_nonneg (tr 1 x - tr 1 y + r * tr (n+1) x / 2),
          mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hb),sq_nonneg (r * tr (n+1) x),
          congrArg (fun v => r*v) e'])
      rw [h0,h1,h2,tr_zero] at hz
      have e := tr_step 0 y
      rw [tr_zero] at e
      nlinarith
    let δ := a (n+2)+a n-tr 1 y*a (n+1)
    have hl : 0 ≤ -(δ^2)/(4*M) := by
      convert h (-δ/(2*M)) using 1
      change -(δ^2)/(4*M) = M * _ + _ * δ
      field_simp;ring
    have : δ = 0 := by
      have he := (le_div_iff₀ (by positivity : 0 < 4*M)).mp hl
      nlinarith [sq_nonneg δ]
    exact sub_eq_zero.mp this
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n ih ih' =>
    have h := hstep n
    rw [ih,ih'] at h
    exact add_right_cancel (h.trans (tr_step n y).symm)


open Filter in
theorem eventually_recover {P : Type*} {l : Filter P} {a : P → ℕ → ℝ} {y : P → ℝ}
    (ha : ∀ᶠ p in l, PositiveSix (a p))
    (hs : ∀ n : ℕ, n ≤ 2 → ∀ᶠ p in l, a p n = tr n (y p)) :
    ∀ᶠ p in l, ∀ n : ℕ, a p n = tr n (y p) := by
  filter_upwards [ha,hs 0 (by decide),hs 1 (by decide),hs 2 (by decide)]
    with p hp h0 h1 h2 using recover hp h0 h1 h2


end FlipHarm.Conductor
end
end

-- ConductorJoint28.lean
section
noncomputable section
open Filter
namespace FlipHarm.Conductor

def powers (n : ℕ) : Fin 6 → ℕ := ![0,1,2,n,n+1,n+2]
def Test (a : ℕ → ℂ) (n : ℕ) (c : Fin 6 → ℂ) := ∑ i, (c i * a (powers n i)).re
def Functional {G : Type} (ψ : ℕ → G → ℂ) (a : ℕ → ℂ) :=
  ∀ n c, (∀ g, 0 ≤ Test (fun j => ψ j g) n c) → 0 ≤ Test a n c

lemma expand_test (a : ℕ → ℂ) (n : ℕ) (A B C D E F : ℂ) :
    Test a n ![A,B,C,D,E,F] = (A*a 0).re + (B*a 1).re + (C*a 2).re +
      (D*a n).re + (E*a (n+1)).re + (F*a (n+2)).re := by
  simp [Test,powers,Fin.sum_univ_succ,add_assoc];ring

variable {G : Type} [TopologicalSpace G] {ψ : ℕ → G → ℂ}

lemma transfer_test (frob : ℕ → G) (R : G → G → Prop)
    (dense : ∀ N : ℕ, Dense {g | ∃ p ≥ N, p.Prime ∧ R (frob p) g})
    (hψ : ∀ j, Continuous (ψ j)) (θ : ℕ → ℝ)
    (hs : ∀ j, ∀ᶠ p in atTop, p.Prime → ∀ g, R (frob p) g →
      ψ j g = (tr j (θ p) : ℂ)) {a : ℕ → ℂ} (ha : Functional ψ a)
    (n : ℕ) (c : Fin 6 → ℂ) (hc : ∀ t, 0 ≤ Test (fun j => (tr j t : ℂ)) n c) :
    0 ≤ Test a n c := by
  have hall : ∀ᶠ p in atTop, ∀ i : Fin 6, p.Prime → ∀ g, R (frob p) g →
      ψ (powers n i) g = (tr (powers n i) (θ p) : ℂ) :=
    eventually_all.mpr fun i => hs _
  obtain ⟨N,hN⟩ := eventually_atTop.1 hall
  apply ha
  intro g
  have ht : Continuous (fun g => Test (fun j => ψ j g) n c) :=
    continuous_finsetSum _ fun i _ => Complex.continuous_re.comp ((continuous_const (y:=c i)).mul (hψ (powers n i)))
  refine closure_minimal (s:={g | ∃ p ≥ N, p.Prime ∧ R (frob p) g})
    (t:={g | 0 ≤ Test (fun j => ψ j g) n c}) ?_
    (isClosed_le continuous_const ht) (dense N g)
  rintro y ⟨p,hp,hq,hr⟩
  change 0 ≤ Test _ _ _
  convert hc (θ p) using 1
  exact Finset.sum_congr rfl fun i _ => by dsimp;rw [hN p hp i hq y hr]

lemma transfer_values {a : ℕ → ℂ}
    (h : ∀ n c, (∀ t, 0 ≤ Test (fun j => (tr j t : ℂ)) n c) → 0 ≤ Test a n c) :
    PositiveSix (fun j => (a j).re) ∧ ∀ n, (a n).im = 0 := by
  constructor
  · intro n A B C D E F hh
    have z := h n ![A,B,C,D,E,(F:ℂ)] (fun t => by
      simpa [expand_test] using hh t)
    simpa [expand_test] using z
  · intro n
    have z (r : ℂ) (hr : r.re = 0) := h n ![0,0,0,r,0,0] (by
      intro t
      simp [expand_test,Complex.mul_re,hr])
    have z₁ := z Complex.I (by simp)
    have z₂ := z (-Complex.I) (by simp)
    simp [expand_test] at z₁ z₂
    linarith

theorem joint {P : Type*} {l : Filter P} {a : P → ℕ → ℂ} {y : P → ℝ}
    (frob : ℕ → G) (R : G → G → Prop)
    (dense : ∀ N : ℕ, Dense {g | ∃ p ≥ N, p.Prime ∧ R (frob p) g})
    (hψ : ∀ j, Continuous (ψ j)) (θ : ℕ → ℝ)
    (hs : ∀ j, ∀ᶠ p in atTop, p.Prime → ∀ g, R (frob p) g →
      ψ j g = (tr j (θ p) : ℂ))
    (ha : ∀ᶠ p in l, Functional ψ (a p))
    (hb : ∀ n : ℕ, n ≤ 2 → ∀ᶠ p in l, (a p n).re = tr n (y p)) :
    ∀ᶠ p in l, ∀ n : ℕ, a p n = (tr n (y p) : ℂ) := by
  have h := ha.mono fun p hp => transfer_values (transfer_test frob R dense hψ θ hs hp)
  have hr := eventually_recover (a:=fun p j => (a p j).re) (h.mono fun _ hp => hp.1) hb
  filter_upwards [h,hr] with p hp he n
  exact Complex.ext (he n) (hp.2 n)


end FlipHarm.Conductor
end
end

-- ConductorAtom28.lean
section
noncomputable section
open MeasureTheory Set Filter Metric Topology
namespace FlipHarm.Conductor

variable {x : ℝ}

def collar (hx : 0 < x) (k : ℕ) : ContDiffBump x :=
  ⟨x/((k:ℝ)+2)/2,x/((k:ℝ)+2),by positivity,half_lt_self (by positivity)⟩

lemma collar_le (hx : 0 < x) (k : ℕ) : (collar hx k).rOut ≤ x/2 :=
  div_le_div_of_nonneg_left hx.le (by norm_num) (by simp)

lemma collar_pos (hx : 0 < x) (k : ℕ) :
    tsupport (collar hx k) ⊆ Ioi 0 := by
  rw [ContDiffBump.tsupport_eq]
  intro y hy
  have h := (mem_closedBall.mp hy).trans (collar_le hx k)
  rw [Real.dist_eq] at h
  exact show 0 < y by linarith [(abs_le.mp h).1]

lemma collar_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure ℝ} {f : ℝ → E} (hx : 0 < x)
    (hf : AEStronglyMeasurable f μ) (hi : IntegrableOn f (closedBall x (x/2)) μ) :
    Tendsto (fun k => ∫ y, collar hx k y • f y ∂μ) atTop (𝓝 (μ.real {x} • f x)) := by
  have hs : MeasurableSet (closedBall x (x/2)) := measurableSet_closedBall
  rw [←integral_singleton f x,←integral_indicator (measurableSet_singleton x)]
  refine tendsto_integral_of_dominated_convergence
    (fun y => ‖(closedBall x (x/2)).indicator f y‖)
    (fun k => (collar hx k).continuous.aestronglyMeasurable.smul hf)
    (hi.integrable_indicator hs).norm (fun k => Eventually.of_forall fun y => ?_)
    (Eventually.of_forall fun y => ?_)
  · by_cases hy : y ∈ closedBall x (x/2)
    · rw [indicator_of_mem hy,norm_smul,Real.norm_eq_abs,abs_of_nonneg (collar hx k).nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) (collar hx k).le_one
    · rw [indicator_of_notMem hy, (collar hx k).zero_of_le_dist
        ((collar_le hx k).trans (le_of_not_ge (mt mem_closedBall.mpr hy))),zero_smul ℝ _]
  · by_cases hy : y = x
    · subst y
      rw [indicator_of_mem (mem_singleton x)]
      apply tendsto_const_nhds.congr'
      filter_upwards with k
      rw [(collar hx k).one_of_mem_closedBall (mem_closedBall_self (collar hx k).rIn_pos.le),one_smul ℝ _]
    · have h : Tendsto (fun k : ℕ => x/((k:ℝ)+2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun k : ℕ => (by simp : (k:ℝ) ≤ (k:ℝ)+2)) tendsto_natCast_atTop_atTop)
      rw [indicator_of_notMem (show y ∉ ({x} : Set ℝ) from hy)]
      apply tendsto_const_nhds.congr'
      filter_upwards [h.eventually (gt_mem_nhds (dist_pos.mpr hy))] with k hk
      rw [(collar hx k).zero_of_le_dist (le_of_lt hk),zero_smul ℝ _]

theorem atomic_positive {μ : Measure ℝ} {f g : ℝ → ℝ} (hx : 0 < x)
    (hm : 0 < μ.real {x}) (hf : Measurable f)
    (hi : IntegrableOn f (closedBall x (x/2)) μ) (hg : Continuous g)
    (h : ∀ k : ℕ, 0 ≤ (∫ y, collar hx k y * f y ∂μ) + ∫ y, collar hx k y * g y) :
    0 ≤ f x := by
  have l := (collar_limit hx hf.aestronglyMeasurable hi).add (collar_limit (μ:=volume) hx hg.aestronglyMeasurable
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)))
  have he := ge_of_tendsto l (Eventually.of_forall h)
  simp only [measureReal_def,Real.volume_singleton,ENNReal.toReal_zero,smul_eq_mul,zero_mul,add_zero] at he
  exact nonneg_of_mul_nonneg_right he hm


end FlipHarm.Conductor
end
end

-- ConductorPacket28.lean
section
noncomputable section
open MeasureTheory Set Filter Metric Topology
namespace FlipHarm.Conductor

def volCost (φ : ℝ → ℝ) := (∫ y, φ y) + ∫ y, Real.exp y * φ y

def packet (μ : Measure ℝ) (a : ℝ → ℂ) (r : ℂ) (φ : ℝ → ℝ) :=
  r * (volCost φ : ℂ) - ∫ y, (φ y : ℂ) * a y ∂μ

variable {x : ℝ} {μ : Measure ℝ}

lemma vol_zero (hx : 0 < x) : Tendsto (fun k => volCost (collar hx k)) atTop (𝓝 0) := by
  have h (f : ℝ → ℝ) (hf : Continuous f) :
      Tendsto (fun k => ∫ y, f y * collar hx k y) atTop (𝓝 0) := by
    simpa [measureReal_def,smul_eq_mul,mul_comm] using
      (collar_limit (μ:=volume) hx hf.aestronglyMeasurable
        (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)))
  simpa [volCost] using (h (fun _ => 1) continuous_const).add (h _ Real.continuous_exp)

theorem atom_maximum {ι : Type} [Fintype ι] (hx : 0 < x) (hm : 0 < μ.real {x})
    (a : ι → ℝ → ℂ) (r c : ι → ℂ) (M : ℝ)
    (ha : ∀ i, Measurable (a i))
    (hi : ∀ i, IntegrableOn (a i) (closedBall x (x/2)) μ)
    (mx : ∀ k : ℕ, ∑ i, (c i * packet μ (a i) (r i) (collar hx k)).re ≤
      M * volCost (collar hx k)) :
    0 ≤ ∑ i, (c i * a i x).re := by
  have hz (i) : Tendsto (fun k => (c i * packet μ (a i) (r i) (collar hx k)).re)
      atTop (𝓝 (-(μ.real {x}) * (c i * a i x).re)) := by
    have lim := collar_limit hx (ha i).aestronglyMeasurable (hi i)
    have hd := (((vol_zero hx).ofReal.const_mul (r i)).sub lim).const_mul (c i)
    have he := Complex.continuous_re.continuousAt.tendsto.comp hd
    simp [Function.comp_def,packet,Complex.real_smul] at he ⊢
    convert he using 2
    ring
  have h := le_of_tendsto_of_tendsto (tendsto_finsetSum Finset.univ (fun i _ => hz i))
    ((vol_zero hx).const_mul M) (Eventually.of_forall mx)
  rw [←Finset.mul_sum,neg_mul,mul_zero,neg_nonpos] at h
  exact nonneg_of_mul_nonneg_right h hm


end FlipHarm.Conductor
end
end

-- ConductorTest28.lean
section
noncomputable section
namespace FlipHarm.Conductor
open Filter Topology MeasureTheory Metric Set
open scoped ContDiff
variable {G : Type} [One G] {ι : Type} [Fintype ι]

def transform (f : ℝ → ℂ) (t : ℝ) :=
  ∫ y, f y * Complex.exp ((1/2+t*Complex.I) * y)

/-- The explicit formula maximum principle, with the zero counts already fixed. -/
def Maximum (φ : ι → G → ℂ) (z : ι → ℝ → ℕ) : Prop :=
  ∀ (f : ι → ℝ → ℂ) (B : ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) →
    Continuous B → HasCompactSupport B →
    (∀ y g, ∑ i, (f i y * φ i g).re ∈ Icc 0 (B y)) → ∑ i, (f i 0 * φ i 1).re = 0 →
      ∑ i, ∑' t, z i t * (transform (f i) t).re ≤ (∫ y, B y) + ∫ y, Real.exp y * B y

set_option maxHeartbeats 1600000 in
theorem test_at_atom {μ : Measure ℝ} {x : ℝ} (hx : 0 < x) (hm : 0 < μ.real {x})
    (hf : μ (closedBall x (x/2)) < ⊤)
    (φ : ι → G → ℂ) (a : ι → ℝ → ℂ) (r c : ι → ℂ) (M : ℝ)
    (ha : ∀ i, Measurable (a i)) (hbnd : ∀ i y, ‖a i y‖ ≤ ‖φ i 1‖)
    (z : ι → ℝ → ℕ) (mx : Maximum φ z)
    (eq : ∀ i, ∀ b : ℝ → ℝ, ContDiff ℝ ∞ b → HasCompactSupport b → tsupport b ⊆ Ioi 0 →
      HasSum (fun t => (z i t : ℂ) * transform (fun y => (b y : ℂ)) t) (packet μ (a i) (r i) b))
    (hc : ∀ g, ∑ i, (c i * φ i g).re ∈ Icc (0:ℝ) M) :
    0 ≤ ∑ i, (c i * a i x).re := by
  refine atom_maximum hx hm a r c M ha (fun i => ?_) ?_
  · exact IntegrableOn.of_bound hf (ha i).aestronglyMeasurable _
      (Eventually.of_forall (hbnd i))
  intro k
  let b := collar hx k
  let f (i : ι) (y : ℝ) := c i * (b y : ℂ)
  have hb : b 0 = 0 := by
    apply b.zero_of_le_dist
    exact (collar_le hx k).trans (by simp [abs_of_pos hx];linarith)
  have hmx := mx f (fun y => M*b y)
    (fun i => ⟨contDiff_const.mul (Complex.ofRealCLM.contDiff.comp b.contDiff),
      (b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left⟩)
    (continuous_const.mul b.continuous) b.hasCompactSupport.mul_left
    (fun y g => by
      have he : ∑ i, (f i y * φ i g).re = b y * (∑ i, (c i * φ i g).re) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [←Complex.re_ofReal_mul];unfold f;ring_nf
      rw [he,mul_comm M]
      exact ⟨mul_nonneg b.nonneg (hc g).1,mul_le_mul_of_nonneg_left (hc g).2 b.nonneg⟩)
    (by simp [f,hb])
  have he (i) : (∑' t, z i t * (transform (f i) t).re) =
      (c i * packet μ (a i) (r i) b).re := by
    have h := Complex.hasSum_re ((eq i b b.contDiff b.hasCompactSupport
      (collar_pos hx k)).mul_left (c i))
    refine (h.congr_fun ?_).tsum_eq
    intro t
    have ht : transform (f i) t = c i * transform (fun y => (b y : ℂ)) t := by
      simp only [transform,f,mul_assoc,integral_const_mul]
    rw [ht,←Complex.re_ofReal_mul]
    push_cast
    ring_nf
  simp only [he] at hmx
  convert hmx using 1
  rw [volCost,mul_add,←integral_const_mul,←integral_const_mul]
  congr 1
  apply integral_congr_ae;filter_upwards with y;ring


end FlipHarm.Conductor
end
end

-- ConductorUniform28.lean
section
noncomputable section
namespace FlipHarm.Conductor
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

set_option maxHeartbeats 1800000 in
/-- Six tests and the first three powers suffice for all prime-power atoms.
In particular the exceptional set does not depend on the symmetric power. -/
theorem uniform_atoms {G : Type} [One G] [TopologicalSpace G] (μ : Measure ℝ)
    (small : ∀ K : Set ℝ, IsCompact K → K ⊆ Ioi 0 → μ K < ⊤)
    (atoms : ∀ k : ℕ, k ≠ 0 → μ {Real.log k} = ENNReal.ofReal (ArithmeticFunction.vonMangoldt k))
    (ψ : ℕ → G → ℂ) (a : ℕ → ℝ → ℂ) (r : ℕ → ℂ) (z : ℕ → ℝ → ℕ)
    (hu : ∀ n g, ‖ψ n g‖ ≤ ((n+1 : ℕ) : ℝ)) (hψ : ∀ j, Continuous (ψ j))
    (ha : ∀ n, Measurable (a n)) (hbnd : ∀ n y, ‖a n y‖ ≤ ‖ψ n 1‖)
    (mx : ∀ n, Maximum (fun i => ψ (powers n i)) (fun i => z (powers n i)))
    (eq : ∀ n, ∀ b : ℝ → ℝ, ContDiff ℝ ∞ b → HasCompactSupport b → tsupport b ⊆ Ioi 0 →
      HasSum (fun t => (z n t : ℂ) * transform (fun y => (b y : ℂ)) t) (packet μ (a n) (r n) b))
    (frob : ℕ → G) (R : G → G → Prop)
    (dense : ∀ N : ℕ, Dense {g | ∃ p ≥ N, p.Prime ∧ R (frob p) g})
    (θ : ℕ → ℝ)
    (hs : ∀ n, ∀ᶠ p in atTop, p.Prime → ∀ g, R (frob p) g →
      ψ n g = (tr n (θ p) : ℂ))
    (hb : ∀ n : ℕ, n ≤ 2 → ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j : ℕ, 0 < j →
      (a n (j*Real.log p)).re = tr n (j*θ p)) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j : ℕ, 0 < j → ∀ n : ℕ,
      a n (j*Real.log p) = (tr n (j*θ p) : ℂ) := by
  have func {x : ℝ} (hx : 0 < x) (hm : 0 < μ.real {x}) :
      Functional ψ (fun j => a j x) := by
    have hf : μ (closedBall x (x/2)) < ⊤ :=
      small _ (isCompact_closedBall _ _) fun y hy => by
        have h := mem_closedBall.mp hy
        rw [Real.dist_eq] at h
        exact show 0 < y by linarith [(abs_le.mp h).1]
    intro n c h
    apply test_at_atom hx hm hf (fun i => ψ (powers n i)) (fun i => a (powers n i))
      (fun i => r (powers n i)) c (∑ i, ‖c i‖ * ((powers n i + 1 : ℕ) : ℝ))
      (fun _ => ha _) (fun _ => hbnd _) _ (mx n) (fun _ => eq _)
    intro g
    refine ⟨h g, Finset.sum_le_sum (fun i _ => (Complex.re_le_norm _).trans ?_)⟩
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hu _ _) (norm_nonneg _)
  filter_upwards [hb 0 (by decide),hb 1 (by decide),hb 2 (by decide)] with p h₀ h₁ h₂ hp j hj
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hm : 0 < μ.real {j*Real.log p} := by
    rw [measureReal_def,←Real.log_pow,←Nat.cast_pow,atoms _ (pow_ne_zero _ hp.ne_zero),
      ENNReal.toReal_ofReal ArithmeticFunction.vonMangoldt_nonneg]
    simpa [ArithmeticFunction.vonMangoldt_apply_pow hj.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp] using hl
  have w := transfer_values (transfer_test frob R dense hψ θ hs (func (by positivity) hm))
  intro n
  exact Complex.ext (recover w.1 (h₀ hp j hj) (h₁ hp j hj) (h₂ hp j hj) n) (w.2 n)


end FlipHarm.Conductor
end
end

-- ConductorShell28.lean
section
noncomputable section
open Finset Real
namespace FlipHarm.Conductor

def weight (t : ℝ) := 1 + log (2+|t|)
lemma weight_one (t : ℝ) : 1 ≤ weight t :=
  le_add_of_nonneg_right (log_nonneg (by linarith [abs_nonneg t]))

lemma weight_shift (t y : ℝ) (j : ℕ) (h : |y| ≤ |t|+j) :
    weight y ≤ 3 * weight t * √((j:ℝ)+1) := by
  have hj : (1:ℝ) ≤ j+1 := by simp
  have hs : 1 ≤ √((j:ℝ)+1) := by simp
  have hm : 2 + |y| ≤ (2+|t|)*(j+1:ℝ) := by
    nlinarith [mul_nonneg (abs_nonneg t) (Nat.cast_nonneg (α:=ℝ) j)]
  have hl := log_le_log (by positivity) hm
  rw [log_mul (by positivity) (by positivity)] at hl
  have hq := log_le_sub_one_of_pos (show 0 < √((j:ℝ)+1) by positivity)
  rw [log_sqrt (by positivity)] at hq
  have h1 := weight_one t
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ √((j:ℝ)+1) by positivity)
  have h3 := mul_le_mul_of_nonneg_left hs (show 0 ≤ weight t by linarith)
  unfold weight at *
  linarith

def major (j : ℕ) := 1 / ((j:ℝ)+1)^(3/2:ℝ)
lemma major_sum : Summable major := by
  have h : Summable fun j : ℕ => 1 / (j:ℝ)^(3/2:ℝ) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  unfold major; simpa using (summable_nat_add_iff 1).mpr h

lemma major_eq (j : ℕ) : major j = √((j:ℝ)+1) / ((j:ℝ)+1)^2 := by
  have h : (0:ℝ) < j+1 := by positivity
  rw [major,sqrt_eq_rpow,div_eq_div_iff (by positivity) (by positivity),one_mul,
    ←rpow_add h,show (1/2:ℝ)+3/2=2 by norm_num,rpow_two]

variable {m : ℝ → ℝ} {A : ℝ}

def Count (m : ℝ → ℝ) (A : ℝ) := ∀ (t : ℝ) (s : Finset ℝ),
    (∀ γ ∈ s, |γ-t| ≤ 1) → ∑ γ ∈ s, m γ ≤ A * weight t

lemma shell_mass (hA : 0 ≤ A) (hc : Count m A) (t : ℝ) (j : ℕ) (s : Finset ℝ)
    (hs : ∀ γ ∈ s, ⌊|γ-t|⌋₊ = j) :
    ∑ γ ∈ s, m γ ≤ 6 * A * weight t * √((j:ℝ)+1) := by
  have h (γ) (hg : γ ∈ s) : (j:ℝ) ≤ |γ-t| ∧ |γ-t| < j+1 := by
    rw [←hs γ hg]
    exact ⟨Nat.floor_le (abs_nonneg _),Nat.lt_floor_add_one _⟩
  rw [←sum_filter_add_sum_filter_not s (fun γ => t ≤ γ)]
  have hp := hc (t+j) (s.filter fun γ => t ≤ γ) (by
    intro γ hg
    obtain ⟨hg,hg'⟩ := mem_filter.mp hg
    have hz := h γ hg
    rw [abs_of_nonneg (sub_nonneg.mpr hg')] at hz
    exact abs_le.mpr ⟨by linarith,by linarith⟩)
  have hn := hc (t-j) (s.filter fun γ => ¬t ≤ γ) (by
    intro γ hg
    obtain ⟨hg,hg'⟩ := mem_filter.mp hg
    have hz := h γ hg
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hg'))] at hz
    exact abs_le.mpr ⟨by linarith,by linarith⟩)
  have hu := mul_le_mul_of_nonneg_left (weight_shift t (t+j) j
    (by simpa using abs_add_le t (j:ℝ))) hA
  have hv := mul_le_mul_of_nonneg_left (weight_shift t (t-j) j
    (by simpa using abs_sub t (j:ℝ))) hA
  linarith

def kernel (m : ℝ → ℝ) (t γ : ℝ) := m γ / (1 + (γ-t)^2)

lemma shell_le (hA : 0 ≤ A) (hm : ∀ γ, 0 ≤ m γ) (hc : Count m A) (t : ℝ)
    (j : ℕ) (s : Finset ℝ) (hs : ∀ γ ∈ s, ⌊|γ-t|⌋₊ = j) :
    ∑ γ ∈ s, kernel m t γ ≤ (12*A*weight t) * major j := by
  have h (γ) (hg : γ ∈ s) :
      kernel m t γ ≤ m γ * 2 / ((j:ℝ)+1)^2 := by
    have hl : (j:ℝ) ≤ |γ-t| := by rw [←hs γ hg];exact Nat.floor_le (abs_nonneg _)
    have hq := pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2
    rw [sq_abs] at hq
    unfold kernel
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ((j:ℝ)-1)]) (hm γ)
  apply (sum_le_sum h).trans
  rw [major_eq]
  simp only [div_eq_mul_inv, ←sum_mul, ←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith [shell_mass hA hc t j s hs]

theorem shell_bound (hA : 0 ≤ A) (hm : ∀ γ, 0 ≤ m γ) (hc : Count m A) (t : ℝ) :
    Summable (kernel m t) ∧ ∑' γ, kernel m t γ ≤ 12*A*weight t*(∑' j, major j) := by
  have hs (s : Finset ℝ) : ∑ γ ∈ s, kernel m t γ ≤ 12*A*weight t*(∑' j, major j) := by
    let f (γ : ℝ) := ⌊|γ-t|⌋₊
    rw [←sum_fiberwise_of_maps_to (t:=s.image f) (g:=f)
      (fun _ h => mem_image_of_mem f h) (kernel m t),←tsum_mul_left]
    apply le_trans (b:=∑ j ∈ s.image f, (12*A*weight t) * major j)
    · exact sum_le_sum fun j _ => shell_le hA hm hc t j _
        (fun _ h => (mem_filter.mp h).2)
    · have hw : 0 ≤ weight t := by linarith [weight_one t]
      exact (major_sum.mul_left _).sum_le_tsum _ (fun j _ => by unfold major;positivity)
  have hn (γ : ℝ) : 0 ≤ kernel m t γ := div_nonneg (hm γ) (by positivity)
  have hz := summable_of_sum_le hn hs
  exact ⟨hz,hz.tsum_le_of_sum_le hs⟩


end FlipHarm.Conductor
end
end

-- ConductorNormalize28.lean
section
noncomputable section
open Real
namespace FlipHarm.Conductor

def cost (P C D : ℝ) := |P| + 2 * |D| + |C| + 1

lemma cost_pos (P C D : ℝ) : 0 < cost P C D := by unfold cost;positivity

/-- At height t the tensor with the unit character shifts 0 to t. -/
theorem count_of_twist {m : ℝ → ℝ} {P C D z : ℝ} {n : ℕ}
    (hz : z ≤ ((n:ℝ)+1)*n^2*(P/2))
    (ht : ∀ t : ℝ, ∀ s : Finset ℝ, (∀ γ ∈ s, |γ-t| ≤ 1) →
      (∑ γ ∈ s, m γ) / (n+1:ℝ) ≤ 2 * (z / (n+1:ℝ)) + 2*D*log (2+|t|) + C) :
    Count m (cost P C D * (n+1:ℝ)^3) := by
  intro t s hs
  have hn : (0:ℝ) < n+1 := by positivity
  have h₁ : z/(n+1:ℝ) ≤ (n:ℝ)^2*(P/2) :=
    (div_le_iff₀ hn).mpr (by linarith)
  have h₂ := (div_le_iff₀ hn).mp (ht t s hs)
  have hw := weight_one t
  have hw' : 0 ≤ weight t := by linarith
  have hl : 0 ≤ log (2+|t|) := by unfold weight at hw;linarith
  have hn' : (1:ℝ) ≤ (n+1:ℝ)^2 := one_le_pow₀ (by simp)
  have h₃ : (n:ℝ)^2 ≤ (n+1:ℝ)^2 * weight t :=
    le_trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) n] : (n:ℝ)^2 ≤ (n+1:ℝ)^2)
      (le_mul_of_one_le_right (by positivity) hw)
  have h₄ : weight t ≤ (n+1:ℝ)^2 * weight t := le_mul_of_one_le_left hw' hn'
  have hp := mul_le_mul (le_abs_self P) h₃ (sq_nonneg _) (abs_nonneg _)
  have hd := mul_le_mul (le_abs_self D)
    (show log (2+|t|) ≤ (n+1:ℝ)^2 * weight t from
      le_trans (by unfold weight;linarith) h₄) hl (abs_nonneg _)
  have hc := mul_le_mul_of_nonneg_left (hw.trans h₄) (abs_nonneg C)
  apply h₂.trans
  rw [show cost P C D * (n+1:ℝ)^3 * weight t =
      (cost P C D * ((n+1:ℝ)^2 * weight t)) * (n+1:ℝ) by ring]
  apply mul_le_mul_of_nonneg_right _ hn.le
  unfold cost
  linarith [le_abs_self C]


end FlipHarm.Conductor
end
end

-- ConductorTaylor28.lean
section
noncomputable section
namespace FlipHarm.Conductor

lemma log_quad {z : ℂ} (h : 1+z ≠ 0) :
    (Complex.log (1+z)).re - z.re ≤ ‖z‖^2/2 := by
  have hh := Real.log_le_sub_one_of_pos (pow_pos (norm_pos_iff.mpr h) 2)
  rw [Real.log_pow, Nat.cast_ofNat,←Complex.normSq_eq_norm_sq,Complex.normSq_apply] at hh
  rw [Complex.log_re,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im] at hh
  nlinarith

lemma log_diff {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (Complex.log v - Complex.log u - (v-u)/u).re ≤ ‖v-u‖^2/(2*‖u‖^2) := by
  have he : 1+(v-u)/u = v/u := by field_simp;ring
  have h := log_quad (z:=(v-u)/u) (by rw [he]; exact div_ne_zero hv hu)
  rw [he,Complex.log_re,norm_div,Real.log_div (norm_ne_zero_iff.mpr hv)
    (norm_ne_zero_iff.mpr hu),norm_div,div_pow] at h
  rw [Complex.sub_re,Complex.sub_re,Complex.log_re,Complex.log_re,
    mul_comm 2,←div_div]
  exact h

def factor (γ : ℝ) (u : ℂ) : ℂ := if γ = 0 then u else 1 - u / γ
def term (γ : ℝ) (u : ℂ) := Complex.log (factor γ u) + u / γ
def tangent (γ : ℝ) (u : ℂ) := (u - γ)⁻¹ + (γ : ℂ)⁻¹

lemma one_zero (γ : ℝ) {u v : ℂ} (hu : u ≠ γ) (hv : v ≠ γ) :
    (term γ v - term γ u - tangent γ u * (v-u)).re ≤ ‖v-u‖^2/(2*‖u-γ‖^2) := by
  have eq (z : ℂ) (hz : z ≠ γ) : (Complex.log (factor γ z)).re =
      (Complex.log (z-γ)).re - Real.log |γ| := by
    by_cases h : γ = 0
    · simp [factor,h]
    have hγ : (γ:ℂ) ≠ 0 := by exact_mod_cast h
    rw [factor,if_neg h,show 1-z/γ = -(z-γ)/γ by field_simp;ring,Complex.log_re,
      norm_div,norm_neg,Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))
      (norm_ne_zero_iff.mpr hγ),Complex.log_re,Complex.norm_real,Real.norm_eq_abs]
  have e : term γ v - term γ u - tangent γ u * (v-u) =
      Complex.log (factor γ v) - Complex.log (factor γ u) - (v-u)/(u-γ) := by
    unfold term tangent; simp only [div_eq_mul_inv]; ring
  have h := log_diff (sub_ne_zero.mpr hu) (sub_ne_zero.mpr hv)
  rw [sub_sub_sub_cancel_right] at h
  rw [e,Complex.sub_re,Complex.sub_re,eq v hv,eq u hu,sub_sub_sub_cancel_right,
    ←Complex.sub_re,←Complex.sub_re]
  exact h


end FlipHarm.Conductor
end
end

-- ConductorSum28.lean
section
noncomputable section
namespace FlipHarm.Conductor
variable {m : ℝ → ℝ} {A : ℝ} {u v : ℂ}

lemma term_le (γ : ℝ) (hm : 0 ≤ m γ) (hu : u.im = -(3/2:ℝ)) (hv : v.im ≠ 0)
    (hd : ‖v-u‖ ≤ 3/2) :
    ((m γ : ℂ)*term γ v - (m γ : ℂ)*term γ u -
      ((m γ : ℂ)*tangent γ u) * (v-u)).re ≤ 2 * kernel m u.re γ := by
  have ne : u ≠ γ := by intro h;rw [h,Complex.ofReal_im] at hu;norm_num at hu
  have ne' : v ≠ γ := by intro h;exact hv (by rw [h,Complex.ofReal_im])
  have h := one_zero γ ne ne'
  have hl : 1+(γ-u.re)^2 ≤ ‖u-γ‖^2 := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im,hu]
    nlinarith
  have hb : ‖v-u‖^2 / (2*‖u-γ‖^2) ≤ 2 / (1+(γ-u.re)^2) := by
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hq : ‖v-u‖^2 ≤ 4 := by nlinarith [norm_nonneg (v-u)]
    nlinarith [mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ 1+(γ-u.re)^2)]
  rw [mul_assoc (m γ : ℂ),←mul_sub,←mul_sub,Complex.re_ofReal_mul,kernel]
  convert mul_le_mul_of_nonneg_left (h.trans hb) hm using 1
  ring

theorem sum_le (hA : 0 ≤ A) (hm : ∀ γ, 0 ≤ m γ) (hc : Count m A)
    (hu : u.im = -(3/2:ℝ)) (hv : v.im ≠ 0) (hd : ‖v-u‖ ≤ 3/2)
    (su : Summable fun γ => (m γ : ℂ)*term γ u)
    (sv : Summable fun γ => (m γ : ℂ)*term γ v)
    (sd : Summable fun γ => (m γ : ℂ)*tangent γ u) :
    ((∑' γ, (m γ : ℂ)*term γ v) - (∑' γ, (m γ : ℂ)*term γ u) -
      (∑' γ, (m γ : ℂ)*tangent γ u) * (v-u)).re ≤
      24 * A * weight u.re * (∑' j, major j) := by
  have r := (sv.sub su).sub (sd.mul_right (v-u))
  obtain ⟨hs,ht⟩ := shell_bound hA hm hc u.re
  rw [←tsum_mul_right,←sv.tsum_sub su,←(sv.sub su).tsum_sub (sd.mul_right (v-u)),Complex.re_tsum r]
  apply ((Complex.hasSum_re r.hasSum).summable.tsum_le_tsum (fun γ => term_le γ (hm γ) hu hv hd) (hs.mul_left 2)).trans
  rw [tsum_mul_left]
  linarith


end FlipHarm.Conductor
end
end

-- ConductorRemainder28.lean
section
noncomputable section
open Metric
namespace FlipHarm.Conductor

theorem correction {c y : ℂ} {R D E : ℂ → ℂ} {p : ℂ} {B : ℝ}
    (hb : 0 ≤ B) (hy : y ∈ ball c (3/2))
    (h₁ : ∀ z ∈ ball c (3/2), HasDerivAt R (D z) z)
    (h₂ : ∀ z ∈ ball c (3/2), HasDerivAt D (E z) z)
    (hk : ∀ z ∈ ball c (3/2), ‖E z‖ ≤ B)
    (hc : ‖p + D c‖ ≤ B) :
    (R y - R c + p * (y-c)).re ≤ 4*B := by
  have hc' : c ∈ ball c (3/2:ℝ) := mem_ball_self (by norm_num)
  have hd (z : ℂ) (hz : z ∈ ball c (3/2)) : ‖z-c‖ ≤ 3/2 := by
    rw [←dist_eq_norm]; exact (mem_ball.mp hz).le
  have h (z : ℂ) (hz : z ∈ ball c (3/2)) : ‖p + D z‖ ≤ B + B*(3/2) := by
    have v := (convex_ball c (3/2:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (h₂ w hw).hasDerivWithinAt) hk hc' hz
    rw [show p + D z = (p+D c) + (D z-D c) by ring]
    exact (norm_add_le _ _).trans (add_le_add hc (v.trans (mul_le_mul_of_nonneg_left (hd z hz) hb)))
  have h' (z : ℂ) (hz : z ∈ ball c (3/2)) :
      HasDerivWithinAt (fun w => p*w+R w) (p+D z) (ball c (3/2)) z := by
    simpa using (((hasDerivAt_id' z).const_mul p).fun_add (h₁ z hz)).hasDerivWithinAt
      (s:=ball c (3/2))
  have v := (convex_ball c (3/2:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le h' h hc' hy
  rw [show R y - R c + p * (y-c) = p*y+R y-(p*c+R c) by ring]
  apply (Complex.re_le_norm _).trans
  apply v.trans
  exact (mul_le_mul_of_nonneg_left (hd y hy) (by linarith)).trans (by linarith)


end FlipHarm.Conductor
end
end

-- ConductorWindow28.lean
section
noncomputable section
open Real Metric
namespace FlipHarm.Conductor
open Complex (I)

def up (s : ℂ) := -I * (s-1/2)
def logs (m : ℝ → ℝ) (s : ℂ) := ∑' γ, (m γ : ℂ) * term γ (up s)
def poles (m : ℝ → ℝ) (s : ℂ) := ∑' γ, (m γ : ℂ) * tangent γ (up s)

lemma height_window {N : ℕ} {c : ℂ} (hN : 2 ≤ N) (hc : |c.im| ≤ (N:ℝ)^3) :
    weight (up c).re ≤ 4 * (1+log N)^3 := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hw : 2 + |c.im| ≤ (N:ℝ)^4 := by
    have he : (2:ℝ)^3 ≤ (N:ℝ)^3 := by gcongr
    rw [pow_succ]
    nlinarith
  have h := log_le_log (by positivity) hw
  rw [log_pow,Nat.cast_ofNat] at h
  rw [weight, show (up c).re = c.im by simp [up]]
  have h1 := log_natCast_nonneg N
  have hs : 1+log N ≤ (1+log N)^3 := le_self_pow₀ (by linarith) (by norm_num)
  linarith

lemma up_diff (c y : ℂ) : up y - up c = -I * (y-c) := by unfold up;ring

lemma window_logs {m : ℝ → ℝ} {A : ℝ} {N n : ℕ} {c y : ℂ} (hA : 0 ≤ A)
    (hm : ∀ γ, 0 ≤ m γ) (hz : Count m (A * (n+1:ℝ)^3))
    (hN : 2 ≤ N) (hc : c.re = 2) (ht : |c.im| ≤ (N:ℝ)^3)
    (hy : y ∈ ball c (3/2)) (ho : 1/2 < y.re)
    (su : Summable fun γ => (m γ : ℂ)*term γ (up c))
    (sv : Summable fun γ => (m γ : ℂ)*term γ (up y))
    (sd : Summable fun γ => (m γ : ℂ)*tangent γ (up c)) :
    (logs m y - logs m c - poles m c * (-I) * (y-c)).re ≤
      (96*A*(∑' j, major j)) * (n+1:ℝ)^3 * (1+log N)^3 := by
  have he : (up c).im = -(3/2:ℝ) := by norm_num [up,hc]
  have hv : (up y).im ≠ 0 := by simp [up];linarith
  have hd : ‖up y - up c‖ ≤ 3/2 := by
    rw [up_diff,norm_mul,norm_neg,Complex.norm_I,one_mul,←dist_eq_norm]
    exact (mem_ball.mp hy).le
  have h := sum_le (by positivity : 0 ≤ A * (n+1:ℝ)^3) hm hz he hv hd su sv sd
  rw [up_diff,←mul_assoc] at h
  apply h.trans
  have hp : 0 ≤ ∑' j, major j := tsum_nonneg fun j => by unfold major;positivity
  have h' := mul_le_mul_of_nonneg_left (height_window hN ht)
    (by positivity : 0 ≤ 24 * (A * (n+1:ℝ)^3) * (∑' j, major j))
  linarith

def windowCost (A B : ℝ) := 96*A*(∑' j, major j) + 4*B

lemma windowCost_nonneg {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    0 ≤ windowCost A B := by
  have hp : 0 ≤ ∑' j, major j := tsum_nonneg fun j => by unfold major;positivity
  unfold windowCost
  positivity

/-- The correction R is the affine completion term minus the archimedean term
and any finite Euler corrections. The linear part needs no independent bound. -/
theorem cubic_growth {m : ℝ → ℝ} {A B : ℝ} {N n : ℕ} {c y : ℂ} {F R D E : ℂ → ℂ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hm : ∀ γ, 0 ≤ m γ) (hz : Count m (A * (n+1:ℝ)^3))
    (hN : 2 ≤ N) (hc : c.re = 2) (ht : |c.im| ≤ (N:ℝ)^3)
    (hy : y ∈ ball c (3/2)) (ho : 1/2 < y.re)
    (su : Summable fun γ => (m γ : ℂ)*term γ (up c))
    (sv : Summable fun γ => (m γ : ℂ)*term γ (up y))
    (sd : Summable fun γ => (m γ : ℂ)*tangent γ (up c))
    (h₁ : ∀ z ∈ ball c (3/2), HasDerivAt R (D z) z)
    (h₂ : ∀ z ∈ ball c (3/2), HasDerivAt D (E z) z)
    (hk : ∀ z ∈ ball c (3/2), ‖E z‖ ≤ B * (n+1:ℝ)^3)
    (hp : ‖poles m c * (-I) + D c‖ ≤ B * (n+1:ℝ)^3)
    (he : ∀ z ∈ ball c (3/2), ‖F z‖ = exp ((logs m z + R z).re)) :
    ‖F y‖ ≤ ‖F c‖ * exp (windowCost A B * (n+1:ℝ)^3 * (1+log N)^3) := by
  have h := window_logs hA hm hz hN hc ht hy ho su sv sd
  have h' := correction (by positivity) hy h₁ h₂ hk hp
  have hw : 1 ≤ (1+log N)^3 := one_le_pow₀ (le_add_of_nonneg_right (log_natCast_nonneg _))
  have hg := le_mul_of_one_le_right (by positivity : 0 ≤ 4 * (B*(n+1:ℝ)^3)) hw
  rw [he y hy,he c (mem_ball_self (by norm_num)),←exp_add,exp_le_exp,windowCost]
  simp only [Complex.sub_re,Complex.add_re] at h h' ⊢
  linarith



end FlipHarm.Conductor
end
end

-- ConductorEuler28.lean
section
noncomputable section
namespace FlipHarm.Conductor
open LSeries

def eulerCost := ∑' k, ‖LSeries.term (logMul (fun _ => 1)) 2 k‖

lemma eulerCost_nonneg : 0 ≤ eulerCost := tsum_nonneg fun _ => norm_nonneg _

lemma absConv {f : ℕ → ℂ} {d : ℝ} (hf : ∀ k, ‖f k‖ ≤ d)
    {z : ℂ} (hz : 1 < z.re) : abscissaOfAbsConv f < z.re :=
  (abscissaOfAbsConv_le_of_le_const ⟨d,fun k _ => hf k⟩).trans_lt (by exact_mod_cast hz)

lemma euler_bound {f : ℕ → ℂ} {d : ℝ} (hf : ∀ k, ‖f k‖ ≤ d)
    {z : ℂ} (hz : z.re = 2) : ‖LSeries (logMul f) z‖ ≤ eulerCost*d := by
  have h : LSeriesSummable (logMul (fun _ => 1)) 2 :=
    LSeriesSummable_logMul_of_lt_re (absConv (d:=1) (by simp) (by norm_num))
  have hz' : 1 < z.re := by rw [hz]; norm_num
  have h' := LSeriesSummable_logMul_of_lt_re (absConv hf hz')
  have hs := h.norm.mul_right d
  rw [eulerCost,←tsum_mul_right]
  apply (norm_tsum_le_tsum_norm h'.norm).trans
  refine h'.norm.tsum_le_tsum (fun k => ?_) hs
  rw [norm_term_eq,norm_term_eq,hz]
  split
  · simp
  simp only [logMul,mul_one,norm_mul,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hf k) (norm_nonneg _))
    (by positivity)


end FlipHarm.Conductor
end
end

-- ConductorPrimitive28.lean
section
noncomputable section
namespace FlipHarm.Conductor
open Set Metric Filter Topology
open Complex (I)

def half := {z : ℂ | 1/2 < z.re}
lemma half_open : IsOpen half := isOpen_lt continuous_const Complex.continuous_re
lemma in_half {c z : ℂ} (hc : c.re = 2) (hz : z ∈ ball c (3/2)) : 1/2 < z.re := by
  have h := lt_of_le_of_lt (Complex.abs_re_le_norm (z-c))
    (show ‖z-c‖ < 3/2 by rw [←dist_eq_norm]; exact mem_ball.mp hz)
  rw [Complex.sub_re,hc] at h
  linarith [(abs_lt.mp h).1]

def eulerPrice := 16 + eulerCost

lemma price (n : ℕ) : 16*((n:ℝ)+1) ≤ eulerPrice*(n+1:ℝ)^3 ∧
    eulerCost*((n:ℝ)+1) ≤ eulerPrice*(n+1:ℝ)^3 := by
  have h := eulerCost_nonneg
  have h' : (n:ℝ)+1 ≤ (n+1:ℝ)^3 := le_self_pow₀ (by simp) (by norm_num)
  unfold eulerPrice
  constructor <;> gcongr <;> linarith

set_option maxHeartbeats 1200000 in
theorem primitive {m : ℝ → ℝ} {K : ℝ} {N n : ℕ} {c y : ℂ} {G H D E : ℂ → ℂ}
    {f : ℕ → ℂ} {B A : ℂ}
    (hK : 0 ≤ K) (hm : ∀ γ, 0 ≤ m γ) (hz : Count m (K * (n+1:ℝ)^3))
    (st : ∀ z ∈ half, Summable fun γ => (m γ : ℂ)*term γ (up z))
    (sd : ∀ z ∈ half, Summable fun γ => (m γ : ℂ)*tangent γ (up z))
    (dl : ∀ z ∈ half, HasDerivAt (logs m) (poles m z * (-I)) z)
    (dh : ∀ z ∈ half, HasDerivAt H (D z) z)
    (dd : ∀ z ∈ half, HasDerivAt D (E z) z)
    (de : ∀ z ∈ half, ‖E z‖ ≤ 16*((n:ℝ)+1))
    (hf : ∀ k, ‖f k‖ ≤ (n:ℝ)+1)
    (formula : ∀ z : ℂ, 1 < z.re → logs m z = LSeries f z + H z + B*z + A)
    (hg : DifferentiableOn ℂ G half)
    (he : ∀ z : ℂ, 1 < z.re → G z = Complex.exp (LSeries f z))
    (hN : 2 ≤ N) (hc : c.re = 2) (ht : |c.im| ≤ (N:ℝ)^3) (hy : y ∈ ball c (3/2)) :
    ‖G y‖ ≤ ‖G c‖ * Real.exp (windowCost K eulerPrice * (n+1:ℝ)^3 * (1+Real.log N)^3) := by
  let R (z : ℂ) := -H z - B*z - A
  let P (z : ℂ) := -D z - B
  have hr (z : ℂ) (h : z ∈ half) : HasDerivAt R (P z) z := by
    simpa [R,P] using (((dh z h).neg.fun_sub ((hasDerivAt_id' z).const_mul B)).sub_const A)
  have hp (z : ℂ) (h : z ∈ half) : HasDerivAt P (-E z) z :=
    (dd z h).neg.sub_const B
  have eq (z : ℂ) (h : 1 < z.re) : logs m z + R z = LSeries f z := by
    unfold R;rw [formula z h];ring
  have open₁ : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have cg : c ∈ half := show 1/2 < c.re by rw [hc];norm_num
  have hc' : 1 < c.re := by rw [hc];norm_num
  have hder : HasDerivAt (LSeries f) (poles m c * (-I) + P c) c := by
    apply ((dl c cg).fun_add (hr c cg)).congr_of_eventuallyEq
    filter_upwards [open₁.mem_nhds hc'] with z h using (eq z h).symm
  have hnorm : ‖poles m c * (-I) + P c‖ ≤ eulerPrice*(n+1:ℝ)^3 := by
    rw [hder.unique (LSeries_hasDerivAt (absConv hf hc')),norm_neg]
    exact (euler_bound hf hc).trans (price n).2
  have diff : DifferentiableOn ℂ (fun z => Complex.exp (logs m z + R z)) half :=
    fun z hz => ((dl z hz).fun_add (hr z hz)).cexp.differentiableAt.differentiableWithinAt
  have eg : EqOn G (fun z => Complex.exp (logs m z + R z)) half := by
    refine (hg.analyticOnNhd half_open).eqOn_of_preconnected_of_eventuallyEq (z₀:=c)
      (diff.analyticOnNhd half_open) (convex_halfSpace_re_gt (1/2)).isPreconnected cg ?_
    filter_upwards [open₁.mem_nhds hc'] with z h using (he z h).trans (congrArg Complex.exp (eq z h).symm)
  have hprice : 0 ≤ eulerPrice := by unfold eulerPrice;linarith [eulerCost_nonneg]
  refine cubic_growth hK hprice hm hz hN hc ht hy (in_half hc hy)
    (st c cg) (st y (in_half hc hy)) (sd c cg)
    (fun z h => hr z (in_half hc h)) (fun z h => hp z (in_half hc h)) ?_ hnorm ?_
  · intro z h
    rw [norm_neg]
    exact (de z (in_half hc h)).trans (price n).1
  · intro z h
    exact (congrArg norm (eg (in_half hc h))).trans (Complex.norm_exp _)


end FlipHarm.Conductor
end
end

-- ConductorDirect29.lean
section
noncomputable section
namespace FlipHarm.Conductor
open Set Filter Topology MeasureTheory
open scoped ContDiff
open Complex (I)

def wave (η : ℝ → ℝ) (c t ξ : ℝ) : ℂ :=
  (η ξ * Real.exp (-ξ / 2) * c : ℝ) * Complex.exp ((-t * ξ : ℝ) * I)

def atHeight (q : ℝ → ℝ) (z : ℝ → ℕ) (t : ℝ) := ∑' γ, z γ * q (γ - t)

def capCost (η : ℝ → ℝ) := volCost (fun y => η y * Real.exp (-y/2))

lemma rotate_defect {w v : ℂ} {d : ℝ} (hw : ‖w‖ ≤ 1) (hv : ‖v‖ ≤ d) :
    d - (w*v).re ≤ 2*d*(1-w.re) + 2*(d-v.re) := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) hw 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) hv 2
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply] at h₁ h₂
  by_cases hd : d = 0
  · subst d
    have h := norm_le_zero_iff.mp hv
    simp [h]
  have hp := lt_of_le_of_ne ((norm_nonneg _).trans hv) (Ne.symm hd)
  rw [Complex.mul_re]
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg d),h₂,
    sq_nonneg (d*w.im - v.im),sq_nonneg (d*w.re + v.re - 2*d)]

lemma four_range {u v w : ℂ} {D d : ℝ} (hd : 0 ≤ d) (hD : d ≤ D)
    (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ d) (hw : ‖w‖ ≤ 1)
    (h : d - v.re ≤ D*(1-u.re/2)) :
    2*D+d - 2*d*w.re - D*u.re + (w*v).re ∈ Icc 0 (8*D) := by
  have hw' := (abs_le.mp (w.abs_re_le_norm.trans hw)).1
  have hu' := (abs_le.mp (u.abs_re_le_norm.trans hu)).1
  have hv' := (Complex.re_le_norm (w*v)).trans ((norm_mul_le_of_le hw hv).trans_eq (one_mul _))
  exact ⟨by linarith [rotate_defect hw hv], by
    linarith [mul_le_mul_of_nonneg_left hw' hd, mul_le_mul_of_nonneg_left hu' (hd.trans hD)]⟩

set_option maxHeartbeats 2400000 in
theorem four_test {G : Type} [One G] {φ ψ : G → ℂ} (η q : ℝ → ℝ)
    (hc : ∀ c t, ContDiff ℝ ∞ (wave η c t) ∧ HasCompactSupport (wave η c t))
    (hs : Continuous η) (hk : HasCompactSupport η) (he : ∀ y, 0 ≤ η y)
    (hf : ∀ c t γ, (transform (wave η c t) γ).re = q (γ-t)*c)
    {d D : ℝ} (hd : 0 ≤ d) (hD : d ≤ D)
    (hu : ∀ g, ‖φ g‖ ≤ 2) (hv : ∀ g, ‖ψ g‖ ≤ d)
    (hu₀ : φ 1 = 2) (hv₀ : ψ 1 = d)
    (h : ∀ g, d - (ψ g).re ≤ D*(1-(φ g).re/2))
    (z₀ z₁ zₙ : ℝ → ℕ)
    (mx : Maximum ![(fun _ : G => (1:ℂ)),(fun _ => 1),φ,ψ] ![z₀,z₀,z₁,zₙ])
    (hz : 0 ≤ atHeight q z₀ 0) (t : ℝ) :
    atHeight q zₙ t ≤ D*(atHeight q z₁ 0 + 8*capCost η) + 2*d*atHeight q z₀ t := by
  let b (y) := η y * Real.exp (-y/2)
  let ρ := ![(fun _ : G => (1:ℂ)),(fun _ => 1),φ,ψ]
  let f (i : Fin 4) := wave η (![2*D+d,-2*d,-D,1] i) (![0,t,0,t] i)
  let w (y : ℝ) := Complex.exp ((-t*y:ℝ)*I)
  have eq (y) (g : G) : ∑ i, (f i y * ρ i g).re = b y *
      (2*D+d-2*d*(w y).re-D*(φ g).re+(w y*ψ g).re) := by
    simp only [f,ρ,b,w,wave,Fin.sum_univ_four,Matrix.cons_val,neg_zero,zero_mul,
      Complex.ofReal_zero,Complex.exp_zero,mul_one,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im]
    ring
  have H := mx f (fun y => b y * (8*D))
    (fun i => hc _ _) (by unfold b;fun_prop) hk.mul_right.mul_right (fun y g => by
      change ∑ i, (f i y * ρ i g).re ∈ Icc 0 (b y * (8*D))
      have hw : ‖w y‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I _).le
      have p : 0 ≤ b y := mul_nonneg (he y) (Real.exp_pos _).le
      have z := four_range hd hD (hu g) (hv g) hw (h g)
      rw [eq]
      exact ⟨mul_nonneg p z.1,mul_le_mul_of_nonneg_left z.2 p⟩)
    (by
      change ∑ i, (f i 0 * ρ i 1).re = 0
      rw [eq,hu₀,hv₀,show w 0 = 1 by simp [w],one_mul,Complex.one_re,Complex.ofReal_re]
      rw [show (2:ℂ).re = 2 by simp]
      ring)
  simp only [f,hf,←mul_assoc,tsum_mul_right,←atHeight.eq_1,Fin.sum_univ_four,Matrix.cons_val] at H
  have ec : (∫ y, b y * 8 * D) + (∫ y, Real.exp y * b y * 8 * D) = 8*D*capCost η := by
    simp only [capCost,volCost,b,integral_mul_const];ring
  rw [ec] at H
  linarith [mul_nonneg (show 0 ≤ 2*D+d by linarith) hz]


end FlipHarm.Conductor
end
end

-- ConductorDirectCount29.lean
section
noncomputable section
namespace FlipHarm.Conductor
open Set Filter Topology MeasureTheory
open scoped ContDiff

set_option maxHeartbeats 1800000 in
theorem direct_count {G : Type} [One G] [TopologicalSpace G] {φ ψ : G → ℂ}
    (η q : ℝ → ℝ)
    (hc : ∀ c t, ContDiff ℝ ∞ (wave η c t) ∧ HasCompactSupport (wave η c t))
    (hs : Continuous η) (hk : HasCompactSupport η) (he : ∀ y, 0 ≤ η y)
    (hf : ∀ c t γ, (transform (wave η c t) γ).re = q (γ-t)*c)
    (hq : ∀ y, 0 ≤ q y) (hw : ∀ {y}, |y| ≤ 1 → 1 ≤ q y)
    (n : ℕ) (hn : 1 ≤ n)
    (hu : ∀ g, ‖φ g‖ ≤ 2) (hv : ∀ g, ‖ψ g‖ ≤ (n:ℝ)+1)
    (hu₀ : φ 1 = 2) (hv₀ : ψ 1 = ((n:ℝ)+1:ℝ))
    (hφ : Continuous φ) (hψ : Continuous ψ)
    (frob : ℕ → G) (R : G → G → Prop)
    (dense : ∀ N : ℕ, Dense {g | ∃ p ≥ N, p.Prime ∧ R (frob p) g})
    (h : ∀ᶠ p in atTop, p.Prime → ∀ g, R (frob p) g →
      ∃ θ : ℝ, (φ g).re/2 = Real.cos θ ∧ (ψ g).re = tr n θ)
    (z₀ z₁ zₙ : ℝ → ℕ)
    (mx : Maximum ![(fun _ : G => (1:ℂ)),(fun _ => 1),φ,ψ] ![z₀,z₀,z₁,zₙ])
    (hz : ∀ t : ℝ, Summable fun γ => (zₙ γ : ℝ) * q (γ-t))
    {D : ℝ} (hD : ∀ t, atHeight q z₀ t ≤ D * Real.log (2+|t|)) :
    Count (fun γ => (zₙ γ : ℝ))
      (cost (atHeight q z₁ 0 + 8*capCost η) 0 D * (n+1:ℝ)^3) := by
  have hp : (0:ℝ) < n+1 := by positivity
  have hi : (n:ℝ)+1 ≤ (n+1:ℝ)*n^2 := le_mul_of_one_le_right hp.le
    (one_le_pow₀ (by exact_mod_cast hn))
  have hl := transfer frob R dense n (fun g => (φ g).re / 2) (fun g => (ψ g).re)
    ((Complex.continuous_re.comp hφ).div_const _) (Complex.continuous_re.comp hψ) h
  have h₀ : 0 ≤ atHeight q z₀ 0 :=
    tsum_nonneg fun γ => mul_nonneg (Nat.cast_nonneg _) (hq _)
  have hb := four_test η q hc hs hk he hf hp.le hi hu hv hu₀ hv₀ hl z₀ z₁ zₙ mx h₀
  refine count_of_twist le_rfl ?_
  intro t s close
  rw [div_le_iff₀ hp]
  have hs' : ∑ γ ∈ s, (zₙ γ : ℝ) ≤ atHeight q zₙ t :=
    (Finset.sum_le_sum fun γ m => le_mul_of_one_le_right (Nat.cast_nonneg _) (hw (close γ m))).trans
      ((hz t).sum_le_tsum s fun γ _ => mul_nonneg (Nat.cast_nonneg _) (hq _))
  apply (hs'.trans (hb t)).trans
  conv_rhs => rw [add_zero,add_mul,mul_assoc 2 (_ / _) _,div_mul_cancel₀ _ hp.ne']
  linarith [mul_le_mul_of_nonneg_left (hD t) hp.le]


end FlipHarm.Conductor
end
end

-- ConductorNative29.lean
section
noncomputable section
namespace FlipHarm.Conductor
open Metric

def natLog (z : ℝ → ℕ) (u : ℂ) := ∑' γ, (z γ : ℂ) * term γ u
def natPole (z : ℝ → ℕ) (u : ℂ) := ∑' γ, (z γ : ℂ) * tangent γ u
def coeff (a : ℝ → ℂ) (k : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt k / Real.log k : ℝ) * a (Real.log k)

/- Match the site formula in its convention of natural zero counts.
The derivative uses the unshifted variable before composing with up. -/
set_option maxHeartbeats 1300000 in
theorem native_growth {n N : ℕ} {z : ℝ → ℕ} {a : ℝ → ℂ} {K : ℝ} {G H D E : ℂ → ℂ}
    {A B : ℂ} (hK : 0 ≤ K) (ha : ∀ y, ‖a y‖ ≤ (n:ℝ)+1)
    (hz : Count (fun γ => (z γ : ℝ)) (K * (n+1:ℝ)^3))
    (st : ∀ u, Summable fun γ => (z γ : ℂ)*term γ u)
    (sd : ∀ u, Summable fun γ => (z γ : ℂ)*tangent γ u)
    (dl : ∀ u : ℂ, u.im ≠ 0 → HasDerivAt (natLog z) (natPole z u) u)
    (dh : ∀ s : ℂ, 0 < s.re → HasDerivAt H (D s) s)
    (dd : ∀ s : ℂ, 0 < s.re → HasDerivAt D (E s) s)
    (de : ∀ s : ℂ, 1/2 ≤ s.re → ‖E s‖ ≤ 16*((n:ℝ)+1))
    (formula : ∀ s : ℂ, 1 < s.re →
      natLog z (up s) = LSeries (coeff a) s + H s + B*s + A)
    (hg : DifferentiableOn ℂ G {s | 1/2 < s.re})
    (he : ∀ s : ℂ, 1 < s.re → G s = Complex.exp (LSeries (coeff a) s))
    (hN : 2 ≤ N) (c : ℂ) (hc : c.re = 2) (ht : |c.im| ≤ (N:ℝ)^3)
    (y : ℂ) (hy : y ∈ ball c (3/2)) :
    ‖G y‖ ≤ ‖G c‖ * Real.exp (windowCost K eulerPrice * (n+1:ℝ)^3 * (1+Real.log N)^3) := by
  let m (γ : ℝ) := (z γ : ℝ)
  have hl : logs m = (fun s => natLog z (up s)) := by
    funext s
    simp only [logs,natLog,m,Complex.ofReal_natCast]
  have hp (s) : poles m s = natPole z (up s) := by
    simp only [poles,natPole,m,Complex.ofReal_natCast]
  have hpos {s : ℂ} (hs : s ∈ half) : 0 < s.re :=
    lt_trans (by norm_num : (0:ℝ)<1/2) hs
  refine primitive (A:=A) (B:=B) (H:=H) (D:=D) (E:=E)
    (m:=m) (f:=coeff a) hK (fun _ => Nat.cast_nonneg _) hz ?_ ?_ ?_
    (fun s hs => dh s (hpos hs)) (fun s hs => dd s (hpos hs))
    (fun s hs => de s (le_of_lt hs)) ?_ ?_ hg he hN hc ht hy
  · intro s _
    simpa only [m,Complex.ofReal_natCast] using st (up s)
  · intro s _
    simpa only [m,Complex.ofReal_natCast] using sd (up s)
  · intro s hs
    rw [hl,hp]
    have h : (up s).im ≠ 0 := by
      change 1/2 < s.re at hs
      simp [up];linarith
    have hu : HasDerivAt up (-Complex.I) s :=
      (((hasDerivAt_id' s).sub_const (1/2)).const_mul _).congr_deriv (mul_one _)
    exact (dl _ h).comp s hu
  · intro k
    rw [←one_mul ((n:ℝ)+1)]
    refine norm_mul_le_of_le ?_ (ha (Real.log k))
    rw [Complex.norm_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))]
    exact div_le_one_of_le₀ ArithmeticFunction.vonMangoldt_le_log (by positivity)
  · rw [hl]
    exact formula


end FlipHarm.Conductor
end
end

-- LiftFacts28.lean
section
namespace FlipHarm.Conductor.LiftFacts
open Filter Topology

lemma rationalPower {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (he : p^m = q) :
    p = q ∧ m = 1 := by
  have eq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp
    (hq.dvd_of_dvd_pow (n:=m) (by rw [he]))
  refine ⟨eq.symm,?_⟩
  apply (pow_right_strictMono₀ hp.one_lt).injective
  exact he.trans (eq.trans (pow_one _).symm)

lemma periodOdd {n : ℕ} (hn : Odd n) (period : ℕ) : ¬ 2*period ∣ n := by
  intro h
  have h2 : 2 ∣ n := dvd_trans (dvd_mul_right 2 period) h
  obtain ⟨k,hk⟩ := hn
  omega

variable {G : Type} [Group G] [TopologicalSpace G]
omit [TopologicalSpace G] in
lemma classes {F : ℕ → G} {ψ : G → ℂ} {θ : ℕ → ℝ} {n : ℕ}
    (hc : ∀ x y, ψ (x*y) = ψ (y*x))
    (hp : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j : ℕ,
      ψ (F p ^ j) = (tr n (j*θ p) : ℂ)) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ g, IsConj (F p) g → ψ g = (tr n (θ p) : ℂ) := by
  filter_upwards [hp] with p h prime g hg
  obtain ⟨x,rfl⟩ := isConj_iff.mp hg
  rw [mul_assoc,hc x,mul_assoc,inv_mul_cancel,mul_one]
  simpa using h prime 1

lemma norm {F : ℕ → G} {ψ : G → ℂ} {θ : ℕ → ℝ} {n : ℕ}
    (hd : ∀ N : ℕ, Dense {g | ∃ p ≥ N, p.Prime ∧ IsConj (F p) g})
    (hc : Continuous ψ)
    (hv : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ g, IsConj (F p) g → ψ g = (tr n (θ p) : ℂ))
    (g : G) : ‖ψ g‖ ≤ ((n+1:ℕ):ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hv
  have c : IsClosed {g | ‖ψ g‖ ≤ ((n+1:ℕ):ℝ)} := isClosed_le hc.norm continuous_const
  refine closure_minimal ?_ c (hd N g)
  rintro x ⟨p,h,prime,hx⟩
  change ‖ψ x‖ ≤ _
  rw [hN p h prime x hx,Complex.norm_real,tr]
  apply (norm_sum_le _ _).trans
  refine le_trans (b := ∑ _i ∈ Finset.range (n+1), (1:ℝ)) ?_ (by simp)
  exact Finset.sum_le_sum fun i _ => by
    simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (((n:ℝ)-2*(i:ℝ))*θ p)





end FlipHarm.Conductor.LiftFacts
end

-- LiftReduction29.lean
section
noncomputable section
namespace FlipHarm.Conductor.LiftFacts
open Filter Finset
open scoped Classical

/-- Transport a rational prime into a field isomorphic to the rationals. -/
theorem place {P : Type} (e : Nat.Primes ≃ P) (b d : P → ℕ)
    (fibre : ℕ → Finset P) (pr : ∀ v, (b v).Prime)
    (mem : ∀ {p v}, v ∈ fibre p ↔ b v = p)
    (hn : ∀ q : Nat.Primes, b (e q) ^ d (e q) = q.val) (p : Nat.Primes) :
    fibre p.val = {e p} ∧ d (e p) = 1 ∧ b (e p) = p.val := by
  have h (q : Nat.Primes) := rationalPower (pr (e q)) q.prop (hn q)
  refine ⟨?_,(h p).2,(h p).1⟩
  apply Finset.ext
  intro v
  obtain ⟨q,rfl⟩ := e.surjective v
  rw [mem,(h q).1,Finset.mem_singleton]
  exact ⟨fun H => congrArg e (Subtype.ext H),fun H => congrArg Subtype.val (e.injective H)⟩

/-- The induction formula at a split place of degree one, for every power. -/
theorem atPlace {P : Type} {v : P} {d : P → ℕ} {s : Finset P}
    {A : P → Multiset ℂ} (hs : s = {v}) (hd : d v = 1)
    {n : ℕ} {θ : ℝ}
    (ha : A v = (Finset.range (n+1)).val.map (fun k : ℕ =>
      Complex.exp (((n:ℂ)-2*k)*θ*Complex.I))) (j : ℕ) :
    (∑ w ∈ s with d w ∣ j, (d w:ℂ) * ((A w).map (· ^ (j / d w))).sum) =
      (tr n (j*θ) : ℂ) := by
  rw [hs,Finset.sum_filter,Finset.sum_singleton,hd,ite_eq_left (one_dvd _),
    Nat.div_one,Nat.cast_one,one_mul,ha]
  exact FlipHarm.Conductor.angles n j θ

/-- Choose each coefficient function after fixing its canonical zero count. -/
theorem chooseAtoms {G : Type} (frob : ℕ → G) [Monoid G] (ψ : ℕ → G → ℂ)
    (θ : ℕ → ℝ) (law : ℕ → (ℝ → ℂ) → (ℝ → ℕ) → Prop) (zeros : ℕ → ℝ → ℕ)
    (hf : ∀ n, ∃ z, ∃ a, law n a z ∧
      (∀ᶠ p : ℕ in atTop, p.Prime → ∀ j : ℕ, 0 < j → a (j*Real.log p) = ψ n (frob p ^ j)) ∧
      zeros n = z)
    (hp : ∀ n, ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j : ℕ, ψ n (frob p ^ j) = (tr n (j*θ p):ℂ)) :
    ∃ a : ℕ → ℝ → ℂ, (∀ n, law n (a n) (zeros n)) ∧
      ∀ n, ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j : ℕ, 0 < j →
        a n (j*Real.log p) = (tr n (j*θ p) : ℂ) := by
  choose z a ha he hz using hf
  refine ⟨a,fun n => (hz n).symm ▸ ha n,?_⟩
  intro n
  filter_upwards [he n,hp n] with p e h prime j hj
  exact (e prime j hj).trans (h prime j)




end FlipHarm.Conductor.LiftFacts
end
end
