import Conjectures.BenGreen.InverseSieveExceptions.SievePart014

-- SPDX-License-Identifier: Apache-2.0
/-
The inverse large sieve, after Severin Everglaise, On the inverse large sieve
(18 December 2026), https://hexagonmath.org/abs/2612.04483v1.
Formalization for the Ben Green desk. We use the registered Ostmann
quadratic sieve, character sum and abc libraries.
-/

-- LawSample
/-!
Exchange the finite distribution on lists with the weighted series over all integers. Absolute convergence follows from periodicity for each sample.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates
variable {k t m a b n : ℕ} {z σ υ G : ℝ} {S : Finset ℤ} {Γ : Finset Giant}
    {d : Survey S Γ a b m} {ν : Law Γ} {P T : PrimeBox} {gs : List RoundBox}


open scoped ComplexConjugate
namespace Arithmetic


variable {r : Tuple P Γ} {A : MasksFamily} {δ X V B : ℝ} {N : ℕ} {J : Finset ℕ}
variable {W : Tuple P Γ → ℝ}

open scoped FourierTransform SchwartzMap
namespace Band
variable (b : Band) {U : Finset ℕ} {F : ℤ → ℂ}

def pulseAt (A : MasksFamily) (δ : ℝ) (W : Tuple P Γ → ℝ) (r : Tuple P Γ) (i : ℤ) :=
  (W r:ℂ) * joint A δ r.2.1.val r.2.2.val P r.1 i

def superpose (A : MasksFamily) (δ : ℝ) (ν : Law Γ) (W : Tuple P Γ → ℝ) (i : ℤ) :=
  (draws P ν).integral (fun r => pulseAt A δ W r i)

lemma term_summable (hx : 0 < X) (r : Tuple P Γ) :
    Summable (fun i : ℤ => (W r:ℂ) *
      joint A δ r.2.1.val r.2.2.val P r.1 i * b.ψ (i/X)) := by
  have : NeZero (actual r.2.1.val r.2.2.val P r.1) := ⟨actual_pos.ne'⟩
  simp only [mul_assoc]
  exact (b.summable hx joint_period).mul_left _

lemma super_summable (hx : 0 < X) :
    Summable (fun i : ℤ => superpose A δ ν W i * b.ψ (i/X)) := by
  simp only [superpose,Law.integral,sum_mul,mul_assoc,pulseAt]
  apply summable_sum
  intro r _
  have hs := b.term_summable (δ:=δ) (A:=A) (W:=W) hx r
  simp only [mul_assoc] at hs
  exact hs.mul_left _

lemma integral_sample (hx : 0 < X) :
    (draws P ν).integral (b.physical A δ X W) = b.sample X (superpose A δ ν W) := by
  have hs (r : Tuple P Γ) (_ : r ∈ univ) : Summable (fun i : ℤ =>
      ((draws P ν).wt r:ℂ) * pulseAt A δ W r i * b.ψ (i/X)) := by
    rw [show (fun i : ℤ => ((draws P ν).wt r:ℂ) * pulseAt A δ W r i * b.ψ (i/X)) =
        (fun i : ℤ => ((draws P ν).wt r:ℂ) * (pulseAt A δ W r i * b.ψ (i/X))) by
        funext i; rw [mul_assoc]]
    exact (b.term_summable hx r).mul_left _
  rw [sample]
  simp only [superpose,Law.integral,sum_mul]
  rw [Summable.tsum_finsetSum hs,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [pulseAt,physical,sample,mul_assoc,tsum_mul_left]
  ring

end Band
end Arithmetic
end
end Inverse47

-- SampleSquare
/-!
The square of a real half-list expectation remains nonnegative outside the sieved set. On the set retain the full Cauchy lower bound.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates
variable {k t m a b n : ℕ} {z σ υ G : ℝ} {S : Finset ℤ} {Γ : Finset Giant}
    {d : Survey S Γ a b m} {ν : Law Γ} {P T : PrimeBox} {gs : List RoundBox}


open scoped ComplexConjugate
namespace Arithmetic


variable {r : Tuple P Γ} {A : MasksFamily} {δ X V B : ℝ} {N : ℕ} {J : Finset ℕ}
variable {W : Tuple P Γ → ℝ}

open scoped FourierTransform SchwartzMap
namespace Band
variable (b : Band) {U : Finset ℕ} {F : ℤ → ℂ}

lemma square_cauchy (U : Finset ℕ) (hu : U.Nonempty) (f : ℕ → ℝ)
    (hb : 0 ≤ B) (hs : B*U.card ≤ ∑ n ∈ U, f n) :
    B^2*U.card ≤ ∑ n ∈ U, f n ^ 2 := by
  have he := sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at he
  have ht := (pow_le_pow_left₀ (by positivity) hs 2).trans he
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hu))
  exact le_trans (le_of_eq (by ring)) ht

lemma point_square (hr : ∀ i, conj (F i) = F i) (i : ℤ) :
    (F i ^ 2 * b.ψ (i/X)).re = (F i).re^2 * (b.ψ (i/X)).re := by
  have h := Complex.conj_eq_iff_re.mp (hr i)
  conv =>
    lhs
    rw [← h,←Complex.ofReal_pow,Complex.re_ofReal_mul]

lemma square_restrict (hx : 0 < X) (hu : ∀ n ∈ U, (n:ℝ) ≤ X)
    (hr : ∀ i, conj (F i) = F i)
    (ht : Summable (fun i : ℤ => F i ^ 2 * b.ψ (i/X))) :
    b.c * (∑ n ∈ U, (F n).re ^ 2) ≤ (∑' i : ℤ, F i ^ 2 * b.ψ (i/X)).re := by
  have hs := (Complex.hasSum_re ht.hasSum).summable
  rw [Complex.re_tsum ht]
  refine le_trans ?_ (hs.sum_le_tsum (castSet U) (fun i _ => ?_))
  · rw [castSet,sum_image (g:=fun x : ℕ => (x:ℤ)) (fun _ _ _ _ he => Int.ofNat_injective he),mul_sum]
    refine sum_le_sum fun n hn => ?_
    rw [b.point_square hr,Int.cast_natCast,mul_comm b.c]
    exact mul_le_mul_of_nonneg_left
      (b.cover _ ⟨by positivity,(div_le_one hx).mpr (hu n hn)⟩) (sq_nonneg _)
  · rw [b.point_square hr]
    exact mul_nonneg (sq_nonneg _) (b.nn _)

lemma sample_lower (hx : 0 < X) (hu : ∀ n ∈ U, (n:ℝ) ≤ X) (hne : U.Nonempty)
    (hr : ∀ i, conj (F i) = F i) (ht : Summable (fun i : ℤ => F i ^ 2 * b.ψ (i/X)))
    (hb : 0 ≤ B) (hs : B*U.card ≤ ∑ n ∈ U, (F n).re) :
    (Real.sqrt X)⁻¹ * (b.c * (B^2*U.card)) ≤ ‖b.sample X (fun i => F i ^ 2)‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [sample,←Complex.ofReal_inv,Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (square_cauchy U hne _ hb hs) b.pos.le).trans
      (b.square_restrict hx hu hr ht)) (by positivity)

end Band
end Arithmetic
end
end Inverse47

-- LargeMoment
/-!
Averaged giant signals are real and have mean at least one half on the sieved set when the mixing estimate is available.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates
variable {k t m a b n : ℕ} {z σ υ G : ℝ} {S : Finset ℤ} {Γ : Finset Giant}
    {d : Survey S Γ a b m} {ν : Law Γ} {P T : PrimeBox} {gs : List RoundBox}


open scoped ComplexConjugate
namespace Arithmetic


variable {r : Tuple P Γ} {A : MasksFamily} {δ X V B : ℝ} {N : ℕ} {J : Finset ℕ}
variable {W : Tuple P Γ → ℝ}

variable {U : Finset ℕ} {Y H : ℕ} {ρ : P.Ω → ℝ} {η : T.Ω → ℝ}

def bigMean (A : MasksFamily) (δ : ℝ) (ν : Law Γ) (i : ℤ) :=
  ν.integral (fun w => signal A w.val δ i)

lemma big_real (i : ℤ) : conj (bigMean A δ ν i) = bigMean A δ ν i := by
  simp only [bigMean,Law.integral,map_sum,map_mul,Complex.conj_ofReal,signal_real]

lemma big_lower (hm : Mixed U A Y H Γ ν.onSet) (hy : 100000 ≤ Real.log Y) :
    (1/2:ℝ) * U.card ≤ ∑ n ∈ U, (bigMean A (lightCut Y) ν n).re := by
  have he : ‖(U.card:ℂ) - ∑ n ∈ U, bigMean A (lightCut Y) ν n‖ ≤
      Real.exp (-(49/1000000)*Real.log Y)*U.card := by
    have hn : ν.avg (fun x => meanCost U A Y x.val) ≤
        Real.exp (-(49/1000000)*Real.log Y)*U.card := by
      rw [Law.avg_onSet ν (meanCost U A Y)]
      exact hm.1
    have hc := Law.norm_integral_gap ν (f:=fun _ => (U.card:ℂ))
      (g:=fun w => ∑ n ∈ U, signal A w.val (lightCut Y) n)
      (w:=fun x => meanCost U A Y x.val) (fun _ => le_rfl)
    rw [Law.integral_const,Law.integral_set ν U
      (fun n w => signal A w.val (lightCut Y) n)] at hc
    exact hc.trans hn
  have hp : Real.exp (-(49/1000000)*Real.log Y) ≤ 1/2 := by
    rw [neg_mul,Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact up two (by linarith)
  have hu := (Complex.re_le_norm _).trans
    (he.trans (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)))
  rw [Complex.sub_re,Complex.natCast_re,Complex.re_sum] at hu
  linarith only [hu]

end Arithmetic
end
end Inverse47

-- SmallMoment
/-!
A real half-list expectation. On the sieved set the small-prime signal is identically one regardless of repeats.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates
variable {k t m a b n : ℕ} {z σ υ G : ℝ} {S : Finset ℤ} {Γ : Finset Giant}
    {d : Survey S Γ a b m} {ν : Law Γ} {P T : PrimeBox} {gs : List RoundBox}


open scoped ComplexConjugate
namespace Arithmetic


variable {r : Tuple P Γ} {A : MasksFamily} {δ X V B : ℝ} {N : ℕ} {J : Finset ℕ}
variable {W : Tuple P Γ → ℝ}

variable {U : Finset ℕ} {Y H : ℕ} {ρ : P.Ω → ℝ} {η : T.Ω → ℝ}

def smallMean (A : MasksFamily) (P : PrimeBox) (ρ : P.Ω → ℝ) (i : ℤ) :=
  P.prior.integral fun u => (ρ u:ℂ) * pile A P u i

def probe (A : MasksFamily) (δ : ℝ) (ν : Law Γ) (T : PrimeBox) (η : T.Ω → ℝ) (i : ℤ) :=
  smallMean A T η i * bigMean A δ ν i

lemma probe_real (i : ℤ) : conj (probe A δ ν T η i) = probe A δ ν T η i := by
  simp only [probe,map_mul,big_real,smallMean,Law.integral,map_sum,Complex.conj_ofReal,
    pile,map_prod,mask_real]

lemma small_on (h : Masks U A) {n : ℕ} (hn : n ∈ U) :
    smallMean A P ρ n = (P.prior.avg ρ:ℂ) := by
  have he (u : P.Ω) : pile A P u n = 1 :=
    prod_eq_one fun j _ => mask_one h (P.prime u j) hn
  simp only [smallMean,Law.integral,he,mul_one,Law.avg,Complex.ofReal_sum,Complex.ofReal_mul]

lemma probe_mean (h : Masks U A) (hm : Mixed U A Y H Γ ν.onSet)
    (hy : 100000 ≤ Real.log Y) (hv : 0 ≤ B) (hw : B ≤ T.prior.avg η) :
    (B*(1/2))*U.card ≤ ∑ n ∈ U, (probe A (lightCut Y) ν T η n).re := by
  have he (n : ℕ) (hn : n ∈ U) :
      (probe A (lightCut Y) ν T η n).re =
        T.prior.avg η * (bigMean A (lightCut Y) ν n).re := by
    rw [probe,small_on h hn,Complex.re_ofReal_mul]
  rw [sum_congr rfl he,←mul_sum,mul_assoc]
  exact mul_le_mul hw (big_lower hm hy) (by positivity) (hv.trans hw)

lemma integral_tensor {α β : Type} [Fintype α] [Fintype β]
    (μ : Law α) (ν : Law β) (f : α → ℂ) (g : β → ℂ) :
    (μ.prod ν).integral (fun r => f r.1 * g r.2) = μ.integral f * ν.integral g := by
  rw [Law.prod_integral]
  simp only [Law.integral,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma separate (A : MasksFamily) (δ : ℝ) (ν : Law Γ)
    (P : PrimeBox) (ρ : P.Ω → ℝ) (i : ℤ) :
    Band.superpose A δ ν (fun r : Tuple P Γ => ρ r.1) i =
      smallMean A P ρ i * bigMean A δ ν i ^ 2 := by
  rw [smallMean,sq,bigMean,←integral_tensor,←integral_tensor]
  exact congrArg (draws P ν).integral (funext fun r => by
    simp only [Band.pulseAt,joint,dual];ring)

end Arithmetic
end
end Inverse47

-- Twinned
/-!
Represent two independent half-list draws by a single large prime box with the same weighted signal.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates
variable {k t m a b n : ℕ} {z σ υ G : ℝ} {S : Finset ℤ} {Γ : Finset Giant}
    {d : Survey S Γ a b m} {ν : Law Γ} {P T : PrimeBox} {gs : List RoundBox}


open scoped ComplexConjugate
namespace Arithmetic


variable {r : Tuple P Γ} {A : MasksFamily} {δ X V B : ℝ} {N : ℕ} {J : Finset ℕ}
variable {W : Tuple P Γ → ℝ}

variable {U : Finset ℕ} {Y H : ℕ} {ρ : P.Ω → ℝ} {η : T.Ω → ℝ}

def Twinned (A : MasksFamily) (P T : PrimeBox) (ρ : P.Ω → ℝ) (η : T.Ω → ℝ) :=
  ∀ i : ℤ, smallMean A P ρ i = smallMean A T η i ^ 2

lemma Twinned.of_split (e : P.Ω → T.Ω × T.Ω)
    (he : ∀ f : T.Ω × T.Ω → ℂ,
      P.prior.integral (fun u => f (e u)) = (T.prior.prod T.prior).integral f)
    (hm : ∀ u i, pile A P u i = pile A T (e u).1 i * pile A T (e u).2 i)
    (hw : ∀ u, ρ u = η (e u).1 * η (e u).2) : Twinned A P T ρ η := by
  intro i
  rw [sq,smallMean,smallMean,←integral_tensor,←he]
  exact congrArg P.prior.integral (funext fun u => by
    rw [hw,hm,Complex.ofReal_mul];ring)

def coupled {P T : PrimeBox} (ρ : P.Ω → ℝ) (η : T.Ω → ℝ) (u : (P.add T).Ω) : ℝ :=
  ρ u.1 * η u.2

lemma small_product (i : ℤ) :
    smallMean A (P.add T) (coupled ρ η) i = smallMean A P ρ i * smallMean A T η i := by
  rw [smallMean,smallMean,smallMean,←integral_tensor]
  apply congrArg (P.prior.prod T.prior).integral
  funext ⟨u,v⟩
  rw [coupled,pile_add,Complex.ofReal_mul];ring

lemma Twinned.add {P' T' : PrimeBox} {ρ' : P'.Ω → ℝ} {η' : T'.Ω → ℝ}
    (h : Twinned A P T ρ η) (h' : Twinned A P' T' ρ' η') :
    Twinned A (P.add P') (T.add T') (coupled ρ ρ') (coupled η η') := by
  intro i
  rw [small_product,small_product,h,h',mul_pow]

def applyWeights (ρ : P.Ω → ℝ) (r : Tuple P Γ) := ρ r.1

lemma Twinned.square (h : Twinned A P T ρ η) :
    Band.superpose A δ ν (applyWeights ρ) = fun i => probe A δ ν T η i ^ 2 := by
  funext i
  rw [show applyWeights (Γ:=Γ) ρ = fun r => ρ r.1 from rfl,separate,h,probe,mul_pow]

end Arithmetic
end
end Inverse47

-- SquareRate
/-!
The sieved set loses at most exp(100t) in size. Both the half weight and the fixed cutoff may absorb exp(−z) without compromising the lower bound.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates
variable {k t m a b n : ℕ} {z σ υ G : ℝ} {S : Finset ℤ} {Γ : Finset Giant}
    {d : Survey S Γ a b m} {ν : Law Γ} {P T : PrimeBox} {gs : List RoundBox}


open scoped ComplexConjugate
namespace Arithmetic


variable {r : Tuple P Γ} {A : MasksFamily} {δ X V B : ℝ} {N : ℕ} {J : Finset ℕ}
variable {W : Tuple P Γ → ℝ}

variable {U : Finset ℕ} {Y H : ℕ} {ρ : P.Ω → ℝ} {η : T.Ω → ℝ}

variable {s : ℝ}

lemma size_aux {L u v : ℝ} (n : ℕ) (hl : 0 < L) (hu : u / L^n ≤ v) :
    u ≤ L^n * v := by rw [mul_comm]; exact (div_le_iff₀ (pow_pos hl n)).mp hu

lemma size_loss (ha : Ambient k t m z s (Real.log Y)) (h : Sieved Y U A) :
    Real.sqrt Y ≤ Real.exp (100*t) * U.card := by
  have hp := ha.Lpos
  have hl : Real.log Y ≤ Real.exp t :=
    from_log hp ha.round.1
  have hh := size_aux 100 hp h.mass
  have he := power hl hp.le 100
  push_cast at he
  exact hh.trans (mul_le_mul_of_nonneg_right he (by positivity))

lemma exp_half : Real.exp (-1) ≤ 1/2 := by
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) two

namespace Band
variable (b : Band)

lemma rate_lower (ha : Ambient k t m z s (Real.log Y)) (h : Sieved Y U A)
    (hy : 0 < (Y:ℝ)) (hc : Real.exp (-z) ≤ b.c) :
    Real.exp (-(10*z)) ≤ (Real.sqrt Y)⁻¹ *
      (b.c * ((Real.exp (-z)*(1/2))^2*U.card)) := by
  rw [← div_eq_inv_mul,le_div_iff₀ (Real.sqrt_pos.mpr hy)]
  have he : Real.exp (-(10*z)) * Real.exp (100*t) ≤
      Real.exp (-z) * (Real.exp (-z)*Real.exp (-1))^2 := by
    rw [sq,←Real.exp_add,←Real.exp_add,←Real.exp_add,←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [ha.data.mil,ha.data.unit,ha.data.ample''])
  calc
    _ ≤ Real.exp (-(10*z)) * (Real.exp (100*t) * U.card) :=
      mul_le_mul_of_nonneg_left (size_loss ha h) (Real.exp_pos _).le
    _ = Real.exp (-(10*z)) * Real.exp (100*t) * U.card := by rw [mul_assoc]
    _ ≤ Real.exp (-z) * (Real.exp (-z)*Real.exp (-1))^2 * U.card :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      have hp := b.pos
      gcongr
      exact exp_half

lemma initial_positive (ha : Ambient k t m z s (Real.log Y)) (h : Sieved Y U A)
    (hy : 0 < (Y:ℝ)) (hc : Real.exp (-z) ≤ b.c) (hm : Mixed U A Y H Γ ν.onSet)
    (he : Twinned A P T ρ η) (hw : Real.exp (-z) ≤ T.prior.avg η) :
    Real.exp (-(10*z)) ≤
      ‖(draws P ν).integral (b.physical A (lightCut Y) Y (applyWeights ρ))‖ := by
  have ht := b.super_summable (δ:=lightCut Y) (A:=A) (ν:=ν) (W:=applyWeights ρ) hy
  rw [he.square] at ht
  rw [b.integral_sample hy,he.square]
  exact (b.rate_lower ha h hy hc).trans
    (b.sample_lower hy (fun n hn => Nat.cast_le.mpr (h.inside n hn).2) h.nonempty
      probe_real ht (by positivity) (probe_mean h.masks hm
        (by linarith [ha.big,ha.s_le]) (Real.exp_pos _).le hw))

end Band
end Arithmetic
end
end Inverse47

-- LeafLower
/-!
A numerical lower bound for the actual clean-list Fourier average from the shape of the sampling law and its support.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
open RoundBox Rates Arithmetic
variable {Γ : Finset Giant} {k t m X : ℕ} {z s G D K : ℝ} {U J : Finset ℕ}
    {A : MasksFamily} {ν : Law Γ} {gs : List RoundBox} {c : Scale} {T : PrimeBox}
    {η : T.Ω → ℝ} {b : Arithmetic.Band}

variable (p : Plan k t m z s X D K) (hg : PairCell G t Γ ν)
    (hc : |2*G-Real.log X| ≤ s^90) (hs : Sieved X U A) (hm : MixAt X U A)

namespace Arithmetic
def allValues (P : PrimeBox) : Finset ℕ := univ.biUnion P.values

lemma covers (P : PrimeBox) (u : P.Ω) : P.values u ⊆ allValues P :=
  subset_biUnion_of_mem P.values (mem_univ u)
end Arithmetic

namespace Plan
include p hg hc hs hm

lemma leaf_lower (hh : Real.exp (-z) ≤ b.c)
    (hr : Roster (p.run hg hc hs hm) k t 0 (Real.exp (s^66)) (Real.exp (s^89)) gs)
    (hk : gs.length = k) (he : Economical k t gs)
    {ρ : (smallBox m p.env.band gs).Ω → ℝ}
    (hw : Twinned A (smallBox m p.env.band gs) T ρ η) (hη : Real.exp (-z) ≤ T.prior.avg η)
    (hv : Envelope (smallBox m p.env.band gs) Γ J X z (treeRange k z) (applyWeights ρ)) :
    Real.exp (-(55*z)) <
    ‖(draws (smallBox m p.env.band gs) ν).integral
      (b.series A (lightCut X) X (treeRange k z) J (applyWeights ρ))‖ := by
  have ha := p.ready hg hc hs hm
  exact b.series_lower hg hs.masks hv p.env.data (ha.small_count hr hk) (ha.small_avg hr hk he)
    (b.initial_positive p.env hs hv.xpos hh (hm (hg.diffuse p.env hc)) hw hη)

end Plan
end
end Inverse47

-- TentGrid
/-!
Pigeonhole continuous tent functions at half-integer spacing. Only the expected log price needs to exceed the specified floor.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic
namespace OpeningWeights
variable {k t m a b n : ℕ} {z s L x y u v D E : ℝ} {F H : Finset ℕ}
    {P T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {A : MasksFamily}
    {α : Type} [Fintype α] {μ : Law α}

def tent (u x : ℝ) := max 0 (1-|x-u|)

lemma tent_nn : 0 ≤ tent u x := le_max_left ..
lemma tent_le : tent u x ≤ 1 := max_le zero_le_one (by linarith only [abs_nonneg (x-u)])

lemma tent_support (h : tent u x ≠ 0) : |x-u| ≤ 1 := by
  by_contra! he
  exact h (max_eq_left (by linarith))

lemma tent_diff : |tent u x-tent u y| ≤ |x-y| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self,abs_zero]; exact abs_nonneg _
  · rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact (abs_abs_sub_abs_le _ _).trans_eq (by rw [sub_right_comm];ring_nf)

def grid (L : ℝ) := range (⌊2*L⌋₊+1)
def centre (u : ℝ) (i : ℕ) := u + i/2

lemma covering (hu : 0 ≤ u) (hx : u ≤ x) (hl : x ≤ L) :
    1/2 ≤ ∑ i ∈ grid L, tent (centre u i) x := by
  let i := ⌊2*(x-u)⌋₊
  have hi : i ∈ grid L := mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.floor_mono (by linarith)))
  have h₁ : (i:ℝ) ≤ 2*(x-u) := Nat.floor_le (by linarith)
  have h₂ : 2*(x-u) < i+1 := Nat.lt_floor_add_one _
  refine le_trans ?_ (single_le_sum (f:=fun j => tent (centre u j) x)
    (fun _ _ => tent_nn) hi)
  apply le_max_of_le_right
  rw [abs_of_nonneg (by unfold centre;linarith)]
  unfold centre;linarith

lemma grid_bound (hu : 0 ≤ u) (hl : 1 ≤ L) (hx : x ≤ L) :
    x ≤ u + 2*L * ∑ i ∈ grid L, tent (centre u i) x := by
  by_cases he : x ≤ u
  · exact he.trans (le_add_of_nonneg_right (mul_nonneg (by linarith)
      (sum_nonneg fun _ _ => tent_nn)))
  have hh := mul_le_mul_of_nonneg_left (covering hu (le_of_not_ge he) hx)
    (show 0 ≤ 2*L by linarith)
  linarith

end OpeningWeights
end
end Inverse47

-- TentMean
/-!
Select a half-list centre, imposing a lower bound on the centre with no restriction on the sampled law.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic
namespace OpeningWeights
variable {k t m a b n : ℕ} {z s L x y u v D E : ℝ} {F H : Finset ℕ}
    {P T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {A : MasksFamily}
    {α : Type} [Fintype α] {μ : Law α}

lemma grid_card (h : 1 ≤ L) : ((grid L).card:ℝ) ≤ 3*L := by
  rw [grid,card_range,Nat.cast_add,Nat.cast_one]
  linarith only [h,Nat.floor_le (show 0 ≤ 2*L by linarith)]

lemma grid_cost (h : 1 ≤ L) (ht : 1000 ≤ (t:ℝ)) (hl : L ≤ Real.exp t) :
    2*L * ((grid L).card * Real.exp (-(4*t))) < 1 := by
  have hc := times (small (x:=3) (u:=3) (by norm_num)) hl (by linarith)
  have he := times (times two hl (by linarith)) (times ((grid_card h).trans hc)
    (le_refl (Real.exp (-(4*t)))) (Real.exp_pos _).le) (by positivity)
  exact he.trans_lt (Real.exp_lt_one_iff.mpr (by linarith only [ht]))

lemma exists_tent (f : α → ℝ) (hu : 0 ≤ u) (ha : u+1 ≤ μ.avg f)
    (hf : ∀ x, f x ≤ L) (h : 1 ≤ L) (ht : 1000 ≤ (t:ℝ)) (hl : L ≤ Real.exp t) :
    ∃ v : ℝ, u ≤ v ∧ Real.exp (-(4*t)) ≤ μ.avg (fun x => tent v (f x)) := by
  by_contra! he
  have hi (i : ℕ) (_ : i ∈ grid L) := (he (centre u i)
    (le_add_of_nonneg_right (by positivity))).le
  have hs := sum_le_sum hi
  rw [sum_const,nsmul_eq_mul] at hs
  have hh := ha.trans (μ.avg_mono fun x => grid_bound hu h (hf x))
  rw [Law.avg_add,Law.avg_const,Law.avg_mul_const,
    Law.avg_sum_set μ _ (fun i x => tent (centre u i) (f x))] at hh
  have hc := (mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*L by linarith)).trans_lt
    (grid_cost h ht hl)
  exact hc.not_ge (le_of_add_le_add_left hh)

def shape (P : PrimeBox) (u : ℝ) (x : P.Ω) := tent u (P.price x)

lemma good_centre {H : ℝ} (hu : 0 ≤ u) (ha : u+1 ≤ P.prior.avg P.price)
    (hf : ∀ x, P.price x ≤ H) (hm : H ≤ L)
    (h : 1 ≤ L) (ht : 1000 ≤ (t:ℝ)) (hl : L ≤ Real.exp t) :
    ∃ v : ℝ, u ≤ v ∧ v ≤ H+1 ∧ Real.exp (-(4*t)) ≤ P.prior.avg (shape P v) := by
  obtain ⟨v,hv,he⟩ := exists_tent P.price hu ha (fun x => (hf x).trans hm) h ht hl
  refine ⟨v,hv,?_,he⟩
  by_contra! hn
  have hh : P.prior.avg (fun x => tent v (P.price x)) ≤ 0 := by
    refine P.prior.avg_le fun x => le_of_eq ?_
    by_contra hz
    have hx := (abs_le.mp (tent_support hz)).1
    linarith only [hx,hf x,hn]
  exact (Real.exp_pos _).not_ge (he.trans hh)

end OpeningWeights
end
end Inverse47

-- StackPrice
/-!
Prices of independent stacks add, both pointwise and in expectation.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic
namespace OpeningWeights
variable {k t m a b n : ℕ} {z s L x y u v D E : ℝ} {F H : Finset ℕ}
    {P T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {A : MasksFamily}
    {α : Type} [Fintype α] {μ : Law α}

open PrimeBox
variable {I : Type} [Fintype I] [DecidableEq I]

lemma coord (μ : Law α) (f : α → ℝ) (i : I) :
    (Law.iid I μ).avg (fun x => f (x i)) = μ.avg f := by
  change (Law.dpi (U:=fun _ : I => α) (fun _ => μ)).avg _ = _
  rw [Law.resample _ i]
  simp only [Function.update_self,Law.avg_const]

lemma stack_price (hp : primeList F) (ν : Law F) (x : I → F) :
    (stack I F hp ν).price x = ∑ i, Real.log (x i).val := by
  change Real.log ((∏ i, (x i).val:ℕ):ℝ) = _
  rw [Nat.cast_prod,Real.log_prod (fun i _ =>
    Nat.cast_ne_zero.mpr (hp _ (x i).property).ne_zero)]

lemma stack_bounds (hp : primeList F) (ν : Law F) (x : I → F)
    (h : ∀ p ∈ F, Real.log p ≤ D) :
    (stack I F hp ν).price x ≤ Fintype.card I * D := by
  rw [stack_price]
  exact (sum_le_sum (s:=univ) fun i _ => h _ (x i).property).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul])

lemma price_avg (I : Type) [Fintype I] [DecidableEq I] (hp : primeList F) (ν : Law F) :
    (stack I F hp ν).prior.avg (stack I F hp ν).price =
      Fintype.card I * ν.avg (fun p => Real.log p.val) := by
  have he : (stack I F hp ν).price = fun x => ∑ i, Real.log (x i).val :=
    funext fun x => stack_price hp ν x
  rw [he]
  change (Law.iid I ν).avg (fun x => ∑ i, Real.log (x i).val) = _
  rw [Law.avg_sum (Law.iid I ν) (fun (i : I) (x : I → F) => Real.log (x i).val)]
  simp only [coord ν (fun p => Real.log p.val),sum_const,card_univ,nsmul_eq_mul]

lemma log_nn (hp : primeList F) {p : ℕ} (h : p ∈ F) : 0 ≤ Real.log p :=
  Real.log_nonneg (by exact_mod_cast (hp _ h).pos)

end OpeningWeights
end
end Inverse47

-- BulkMeanLog
/-!
Use the expected sum of logarithms, without conditioning on four particular bulk positions. The upper slice and Mertens already put the expected centre above the required floor.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic
namespace OpeningWeights
variable {k t m a b n : ℕ} {z s L x y u v D E : ℝ} {F H : Finset ℕ}
    {P T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {A : MasksFamily}
    {α : Type} [Fintype α] {μ : Law α}

variable (h : Ambient k t m z s L)
include h

lemma band_small :
    harmonic (primeBand (bulkLo s) (bulkHi s)) ≤ 2*t := by
  obtain ⟨H,hh,he⟩ := h.harmonic
  have hc := (abs_le.mp (hh (bulkHi s)
    (((by decide : 2 ≤ 3).trans h.bulk_first).trans h.bulk_order))).2
  have hu : Real.log (Real.log (bulkHi s)) ≤ Real.log L := by
    apply Real.log_le_log _ (h.log_last.2.trans (h.pow_mono (by decide : 85 ≤ 100) |>.trans_eq h.id))
    have hp := h.pow_ge (by decide : 1 ≤ 85)
    linarith only [h.log_last.1,hp,h.big]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (primeBand_le _ _)
    (f:=fun p : ℕ => (p:ℝ)⁻¹) (fun _ _ _ => by positivity)) ?_
  linarith only [hu,h.round.1,h.ell,he,hc]

lemma top_revenue :
    s^85/25 ≤ ∑ p ∈ primeBand (bulkLo s) (bulkHi s), (p:ℝ)⁻¹ * Real.log p := by
  have hp := h.pos
  calc
    _ = 1/20 * (4/5*s^85) := by ring
    _ ≤ harmonic (highSlice s) * (4/5*s^85) :=
      mul_le_mul_of_nonneg_right h.slice_mass (by positivity)
    _ ≤ ∑ p ∈ highSlice s, (p:ℝ)⁻¹ * Real.log p := by
      rw [harmonic,sum_mul]
      exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (h.slice_log hp) (by positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg h.slice_sub fun _ hp _ =>
      mul_nonneg (by positivity) (log_nn (band_prime _ _) hp)

lemma price_each :
    s^85 ≤ 50*t * (bulkLaw h.band).avg (fun p => Real.log p.val) := by
  have ht := h.data.tpos
  have hp := h.pos
  have hf : s^85/(50*t) ≤ (bulkLaw h.band).avg (fun p => Real.log p.val) := by
    rw [bulkLaw,harmonic_avg _ (fun p : ℕ => Real.log p),←div_eq_inv_mul]
    refine le_trans (b:=s^85/25 / (2*t)) (by rw [div_div,show 25*((2:ℝ)*t)=50*t by ring]) ?_
    exact (div_le_div_of_nonneg_left (by positivity) h.band.pos (band_small h)).trans
      (div_le_div_of_nonneg_right (top_revenue h) h.band.pos.le)
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp hf

end OpeningWeights
end
end Inverse47

-- BulkCentre
/-!
Choose the half-bulk centre above three times the upper logarithmic scale; use the original product law throughout.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic
namespace OpeningWeights
variable {k t m a b n : ℕ} {z s L x y u v D E : ℝ} {F H : Finset ℕ}
    {P T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {A : MasksFamily}
    {α : Type} [Fintype α] {μ : Law α}

abbrev bulkHalf (n : ℕ) (ha : BulkRange a b) : PrimeBox :=
  PrimeBox.stack (Fin n) _ (band_prime a b) (bulkLaw ha)

variable (h : Ambient k t m z s L)
include h

lemma price_limit {i : ℕ} (hi : i ≤ 90) (hn : (n:ℝ) ≤ s) :
    (n:ℝ)*s^i ≤ L ∧ 2*((n:ℝ)*s^i + 1) ≤ s^(i+2) := by
  have hc := h.absorb hn (by omega : i < i+1)
  have he := h.absorb_num (x:=4) (by norm_num) (by omega : i+1 < i+2)
  have hp := h.one.trans (h.pow_ge (by omega : 1 ≤ i+1))
  exact ⟨hc.trans ((h.pow_mono (by omega : i+1 ≤ 100)).trans_eq h.id),
    by linarith only [hc,hp,he]⟩

lemma bulk_average (he : m = n+n) :
    3*s^85+1 ≤ (bulkHalf n h.band).prior.avg (bulkHalf n h.band).price := by
  have hn : 250*(t:ℝ) ≤ n := by
    have hm := h.data.ample''
    rw [he,Nat.cast_add] at hm
    linarith only [hm]
  have hp : 1 ≤ s^85 := h.one.trans (h.pow_ge (by decide))
  have ht := price_each h
  have ha : 0 ≤ (bulkLaw h.band).avg (fun p => Real.log p.val) :=
    sum_nonneg fun p _ => mul_nonneg ((bulkLaw h.band).nn _) (log_nn (band_prime _ _) p.property)
  rw [bulkHalf,price_avg,Fintype.card_fin]
  linarith only [ht,hp,mul_le_mul_of_nonneg_right hn ha]

lemma bulk_centre (he : m = n+n) :
    ∃ v : ℝ, 3*s^85 ≤ v ∧ 2*v ≤ s^87 ∧
      Real.exp (-(4*t)) ≤ (bulkHalf n h.band).prior.avg (shape (bulkHalf n h.band) v) := by
  have hn : (n:ℝ) ≤ s := (Nat.cast_le.mpr (show n ≤ m by omega)).trans h.mbound
  have hc := price_limit h (by decide : 85 ≤ 90) hn
  have hf (x : (bulkHalf n h.band).Ω) : (bulkHalf n h.band).price x ≤ n*s^85 := by
    conv => rhs; rw [← Fintype.card_fin n]
    exact stack_bounds (I:=Fin n) (band_prime _ _) (bulkLaw h.band) x fun p hp =>
      (Real.log_le_log (Nat.cast_pos.mpr (primeBand_mem.mp hp).2.2.pos)
        (Nat.cast_le.mpr (primeBand_mem.mp hp).2.1)).trans h.log_last.2
  have hs := h.pos
  obtain ⟨v,hv,hu,hw⟩ := good_centre (by positivity) (bulk_average h he) hf hc.1
    (h.one.trans h.s_le) (h.ell.trans h.round.1) (from_log h.Lpos h.round.1)
  exact ⟨v,hv,(mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans hc.2,hw⟩

end OpeningWeights
end
end Inverse47

-- SpectatorCentre
/-!
Harmonic stacks for the spectator groups. Each half can be centred under its original product measure.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic
namespace OpeningWeights
variable {k t m a b n : ℕ} {z s L x y u v D E : ℝ} {F H : Finset ℕ}
    {P T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {A : MasksFamily}
    {α : Type} [Fintype α] {μ : Law α}

open PrimeBox
variable {Z : Fin k → Finset ℕ} (h : Ambient k t m z s L) (hp : Supply k L A (smallMoment k) Z)

lemma supply_prime (hp : Supply k L A (smallMoment k) Z) (i : Fin k) : primeList (Z i) :=
  fun p hz => (hp.ok i p hz).1.prime

abbrev spectators (n : ℕ) (i : Fin k) : PrimeBox :=
  stack (Fin n) (Z i) (supply_prime hp i) (harmonicLaw _ (h.supply_cost hp i).1)

include h hp

lemma supply_log (i : Fin k) {p : ℕ} (hz : p ∈ Z i) : 1 ≤ Real.log p ∧ Real.log p ≤ s^66 := by
  have hn := Nat.cast_pos (α:=ℝ) |>.mpr (supply_prime hp i _ hz).pos
  refine ⟨?_,(Real.log_le_iff_le_exp hn).mpr (h.small_range hp i hz).2.2⟩
  have he := (hp.ok i p hz).2.1
  exact (Real.one_le_rpow (h.one.trans h.s_le) (by norm_num : (0:ℝ) ≤ 63/100)).trans he.le

lemma spectator_price (i : Fin k) (he : t = n+n) :
    0+1 ≤ (spectators h hp n i).prior.avg (spectators h hp n i).price := by
  have hn : 1 ≤ (n:ℝ) := by
    have ha := h.data.t_one
    have ht := h.ell.trans h.round.1
    rw [he,Nat.cast_add] at ht
    linarith only [ht]
  rw [spectators,price_avg,Fintype.card_fin,zero_add]
  refine one_le_mul_of_one_le_of_one_le hn ?_
  let μ := harmonicLaw _ (h.supply_cost hp i).1
  exact (μ.avg_const 1).symm.trans_le (μ.avg_mono fun p => (supply_log h hp i p.property).1)

lemma spectator_centre (i : Fin k) (he : t = n+n) :
    ∃ v : ℝ, 0 ≤ v ∧ 2*v ≤ s^68 ∧ Real.exp (-(4*t)) ≤
      (spectators h hp n i).prior.avg (shape (spectators h hp n i) v) := by
  have hn : (n:ℝ) ≤ s := (Nat.cast_le.mpr (show n ≤ t by omega)).trans h.tbound
  have hc := price_limit h (by decide : 66 ≤ 90) hn
  have hf (x : (spectators h hp n i).Ω) : (spectators h hp n i).price x ≤ n*s^66 := by
    conv => rhs; rw [← Fintype.card_fin n]
    exact stack_bounds (I:=Fin n) (supply_prime hp i) _ x fun _ hz => (supply_log h hp i hz).2
  obtain ⟨v,hv,hu,hw⟩ := good_centre le_rfl (spectator_price h hp i he) hf hc.1
    (h.one.trans h.s_le) (h.ell.trans h.round.1) (from_log h.Lpos h.round.1)
  exact ⟨v,hv,(mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans hc.2,hw⟩

end OpeningWeights
end
end Inverse47

-- SeedRow
/-!
A half-row records both independent sampling laws before the large modulus and survey have been fixed.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic
namespace OpeningWeights
variable {k t m a b n : ℕ} {z s L x y u v D E : ℝ} {F H : Finset ℕ}
    {P T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {A : MasksFamily}
    {α : Type} [Fintype α] {μ : Law α}

open PrimeBox
variable {Z : Fin k → Finset ℕ} (h : Ambient k t m z s L) (hp : Supply k L A (smallMoment k) Z)

structure Side (k t : ℕ) (z s : ℝ) (A : MasksFamily) (P : PrimeBox) (x : ℝ) : Prop where
  range : P.All (fun p => Calm A (smallMoment k) p ∧ treeRange k z < p ∧
    p < bulkLo s ∧ (p:ℝ) ≤ Real.exp (s^66))
  rate : P.Cap (Real.exp (P.count*scarcity k t))
  sparse : P.Sparse (Real.exp (scarcity k t))
  count : P.count+P.count = t
  lo : 0 ≤ x
  hi : 2*x ≤ s^68
  weight : Real.exp (-(4*t)) ≤ P.prior.avg (shape P x)

structure Pivot (t : ℕ) (s : ℝ) (P : PrimeBox) (x : ℝ) : Prop where
  comp : Compensation (bulkHi s) t (Real.exp (s^89)) P
  count : P.count = 1
  range : P.All (fun p => x < Real.log p ∧ Real.log p ≤ x+1/32)
  near : ∀ u, |P.price u - x| ≤ 1

def Prepared (k t : ℕ) (z s : ℝ) (A : MasksFamily) : List RoundBox → Prop
  | [] => True
  | g::gs => Side k t z s A g.D g.d ∧ Pivot t s g.U g.u ∧
    g.e = 1 ∧ g.U.Away (pool gs) ∧ Prepared k t z s A gs

include h hp in
lemma make_side (he : t = n+n) (i : Fin k) :
    ∃ x, Side k t z s A (spectators h hp n i) x := by
  obtain ⟨x,hx,hu,hw⟩ := spectator_centre h hp i he
  let μ := harmonicLaw _ (h.supply_cost hp i).1
  have hh := supply_prime hp i
  have hc (p : Z i) : μ.wt p * p.val ≤ Real.exp (scarcity k t) :=
    (harmonic_eq hh _ p).trans_le (h.supply_cost hp i).2
  refine ⟨x,?_,?_,?_,?_,hx,hu,hw⟩
  · exact stack_all hh μ fun p hz => ⟨(hp.ok i p hz).1,h.small_range hp i hz⟩
  · rw [Real.exp_nat_mul]
    exact stack_cap hh μ hc
  · exact stack_sparse hh μ (Real.exp_pos _).le hc
  · rw [spectators,stack_count,Fintype.card_fin,he]

end OpeningWeights
end
end Inverse47

-- PivotCell
/-!
Assign one compensation prime to any specified centre between the bulk range and the upper cutoff.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic
namespace OpeningWeights
variable {k t m a b n : ℕ} {z s L x y u v D E : ℝ} {F H : Finset ℕ}
    {P T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {A : MasksFamily}
    {α : Type} [Fintype α] {μ : Law α}

open PrimeBox
variable {Z : Fin k → Finset ℕ} (h : Ambient k t m z s L) (hp : Supply k L A (smallMoment k) Z)

include h in
lemma make_pivot (hl : 2*s^85 ≤ x) (hu : x+1 ≤ s^89) :
    ∃ P, Pivot t s P x := by
  have hx : s ≤ x := by linarith only [hl,h.big,h.pow_ge (i:=85) (by decide)]
  have hL : x ≤ L :=
    (show x ≤ s^89 by linarith only [hu]).trans ((h.pow_mono (by decide : 89 ≤ 100)).trans_eq h.id)
  obtain ⟨hz,hv⟩ := h.price_narrow hx hL
  let μ := harmonicLaw _ hz
  let P := atom _ (narrow_primes x) μ
  have ha (p : narrow x) : μ.wt p * p.val ≤ regularPrice t :=
    up ((harmonic_eq (narrow_primes x) hz p).trans_le hv)
      (by linarith only [h.data.t_one])
  have hc : P.count = 1 := atom_count _ _
  have hr : P.All (fun p => x < Real.log p ∧ Real.log p ≤ x + 1/32) := by
    intro w p hp
    rw [show P.values w = {w.val} from atom_values _ _ w,mem_singleton] at hp
    exact (narrow_mem.mp (hp.symm ▸ w.property : p ∈ narrow x)).2
  refine ⟨P,⟨?_,sparse_atom _ _ (Real.exp_pos _).le ha,?_⟩,hc,hr,?_⟩
  · intro w p hp
    have hm := hr w p hp
    have hn := Nat.cast_pos (α:=ℝ) |>.mpr (P.primes w p hp).pos
    constructor
    · apply lt_of_not_ge
      intro he
      have hq := Real.log_le_log hn (Nat.cast_le.mpr he)
      linarith only [hq,h.log_last.2,hm.1,hl,h.pow_ge (i:=85) (by decide),h.one]
    exact (Real.log_le_iff_le_exp hn).mp (by linarith only [hu,hm.2])
  · rw [hc,Nat.cast_one,one_mul]
    intro w
    rw [show P.total w = w.val from atom_total _ _ w]
    exact ha w
  · intro w
    rw [price,show P.total w = w.val from atom_total _ _ w]
    obtain ⟨_,h₁,h₂⟩ := narrow_mem.mp w.property
    exact abs_le.mpr ⟨by linarith,by linarith⟩

end OpeningWeights
end
end Inverse47

-- CentreRoom
/-!
Room for the descending recursion of the compensation centres. Only the half-list scale occurs in this recursion.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic
namespace OpeningWeights
variable {k t m a b n : ℕ} {z s L x y u v D E : ℝ} {F H : Finset ℕ}
    {P T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {A : MasksFamily}
    {α : Type} [Fintype α] {μ : Law α}

open PrimeBox
variable {Z : Fin k → Finset ℕ} (h : Ambient k t m z s L) (hp : Supply k L A (smallMoment k) Z)

def reach (s : ℝ) (n : ℕ) := ((2:ℝ)^n-1) * (3*s^87)

structure Lane (s : ℝ) (n : ℕ) (x : ℝ) : Prop where
  lower : 3*s^85 ≤ x
  upper : x + n*s^68 ≤ 2*s^87

lemma Lane.next (h : Lane s (n+1) x) (h₁ : 0 ≤ y) (h₂ : 2*y ≤ s^68) :
    Lane s n (x + y/2) := by
  have hu := h.upper
  rw [Nat.cast_succ] at hu
  exact ⟨by linarith only [h.lower,h₁],by linarith only [hu,h₁,h₂]⟩

lemma reach_step : reach s (n+1) = 2*reach s n + 3*s^87 := by
  rw [reach,reach,pow_succ];ring

include h

lemma lane_start (hl : 3*s^85 ≤ x) (hu : 2*x ≤ s^87) : Lane s k x := by
  have hn := h.absorb h.kbound (by decide : 68 < 87)
  exact ⟨hl,by linarith only [hu,hn,h.pow_ge (i:=87) (by decide),h.one]⟩

lemma lane_bound (hh : Lane s n x) : x ≤ 2*s^87 := by
  have hp := h.pos
  exact (le_add_of_nonneg_right (show 0 ≤ (n:ℝ)*s^68 by positivity)).trans hh.upper

lemma reach_bound (hn : n ≤ k) : reach s n ≤ 3*s^88 := by
  have hp := h.pos
  have he := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn).trans h.rbound
  unfold reach
  rw [pow_succ' s 87,mul_left_comm (3:ℝ) s]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma lower_centre (hh : Lane s n x) : 2*s^85 ≤ x-250*z := by
  have ha := h.absorb_num (x:=250) (by norm_num) (by decide : 1 < 85)
  rw [pow_one] at ha
  linarith only [hh.lower,h.zbound,ha]

lemma upper_centre (hn : n ≤ k) (hh : Lane s (n+1) x) (hu : u ≤ reach s n) :
    (x+u-250*z)+1 ≤ s^89 := by
  have h₁ := h.absorb_num (x:=6) (by norm_num) (by decide : 88 < 89)
  linarith only [hu,h₁,h.data.unit,h.one,h.pow_ge (i:=88) (by decide),
    h.pow_mono (by decide : 87 ≤ 88),reach_bound h hn,lane_bound h hh]

end OpeningWeights
end
end Inverse47

-- PlaceRow
/-!
Append one row at the front. Disjointness of its compensation box from the tail follows from the cumulative target bound.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic
namespace OpeningWeights
variable {k t m a b n : ℕ} {z s L x y u v D E : ℝ} {F H : Finset ℕ}
    {P T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {A : MasksFamily}
    {α : Type} [Fintype α] {μ : Law α}

open PrimeBox
variable {Z : Fin k → Finset ℕ} (h : Ambient k t m z s L) (hp : Supply k L A (smallMoment k) Z)

structure Placed (k t n : ℕ) (z s x : ℝ) (A : MasksFamily) (gs : List RoundBox) : Prop where
  depth : gs.length = n
  ready : Prepared k t z s A gs
  spaced : Spaced x (250*z) gs
  nonneg : 0 ≤ target gs
  limit : target gs ≤ reach s n
  below : (pool gs).All (fun p => Real.log p ≤ s^66 + target gs + 1)

lemma blank : Placed k t 0 z s x A [] := by
  exact ⟨rfl,trivial,trivial,le_rfl,by simp [target,reach],all_nil _⟩

include h

omit h in
lemma side_low (hd : Side k t z s A P y) :
    P.All (fun p => Real.log p ≤ s^66) := by
  intro u p hp'
  have hx := hd.range u p hp'
  exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hx.1.prime.pos)).mpr hx.2.2.2

lemma row_step (hh : Lane s (n+1) x) (hd : Side k t z s A P y)
    (ht : Placed k t n z s (x+y/2) A gs)
    (hu : Pivot t s T (x+target gs-250*z)) :
    Placed k t (n+1) z s x A (⟨P,T,y,x+target gs-250*z,1⟩::gs) := by
  let w := x+target gs-250*z
  let g : RoundBox := ⟨P,T,y,w,1⟩
  have hs := h.pos
  have h₁ := lower_centre h hh
  have hw : s^66 + target gs + 1 ≤ w := by
    unfold w
    linarith only [h₁,h.pow_mono (by decide : 66 ≤ 85),h.one,h.pow_ge (i:=85) (by decide)]
  have hw' : 0 ≤ w := le_trans (by have := ht.nonneg;positivity) hw
  have hdj : T.Away (pool gs) := by
    intro u v
    exact disjoint_left.mpr fun p hp₁ hp₂ =>
      (hu.range u p hp₁).1.not_ge ((ht.below v p hp₂).trans hw)
  have he : target (g::gs) = y+w+target gs := rfl
  change Placed k t (n+1) z s x A (g::gs)
  refine ⟨by rw [List.length_cons,ht.depth],⟨hd,hu,rfl,hdj,ht.ready⟩,
    ⟨zero_le_one,by change x + target gs - w = _;unfold w;ring,ht.spaced⟩,?_,?_,?_⟩
  · rw [he]; exact add_nonneg (add_nonneg hd.lo hw') ht.nonneg
  · rw [he,reach_step]
    unfold w
    linarith only [lane_bound h hh,ht.limit,hd.hi,h.data.unit,
      h.pow_mono (by decide : 68 ≤ 87),h.pow_ge (i:=87) (by decide),h.one]
  · intro u p hq
    rw [values_cons] at hq
    rw [he]
    have hv : 0 ≤ s^66 := by positivity
    rcases mem_union.mp hq with hl|hl
    · rcases mem_union.mp hl with hl|hl
      · have hl' := side_low hd u.1.1 p hl
        linarith only [hl',ht.nonneg,hd.lo,hw']
      · have hl' : Real.log p ≤ w+1/32 := (hu.range u.1.2 p hl).2
        linarith only [hl',ht.nonneg,hd.lo,hv]
    · linarith only [ht.below u.2 p hl,hd.lo,hw']

end OpeningWeights
end
end Inverse47

-- RowBuilder
/-!
Construct all k half-rows, the doubled spacing, and the matched centre for the large pair.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic
namespace OpeningWeights
variable {k t m a b n : ℕ} {z s L x y u v D E : ℝ} {F H : Finset ℕ}
    {P T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {A : MasksFamily}
    {α : Type} [Fintype α] {μ : Law α}

open PrimeBox
variable {Z : Fin k → Finset ℕ} (h : Ambient k t m z s L) (hp : Supply k L A (smallMoment k) Z)

include h hp in
theorem assemble {r : ℕ} (he : t = r+r) (hn : n ≤ k) (hx : Lane s n x) :
    ∃ gs, Placed k t n z s x A gs := by
  induction n generalizing x with
  | zero => exact ⟨[],blank⟩
  | succ n ih =>
    let i : Fin k := ⟨n,hn⟩
    obtain ⟨y,hd⟩ := make_side h hp he i
    have hm : n ≤ k := Nat.le_trans (Nat.le_succ _) hn
    obtain ⟨gs,hg⟩ := ih hm (hx.next hd.lo hd.hi)
    have hl : 2*s^85 ≤ x+target gs-250*z := by
      linarith only [lower_centre h hx,hg.nonneg]
    obtain ⟨T,hu⟩ := make_pivot h hl (upper_centre h hm hx hg.limit)
    exact ⟨_,row_step h hx hd hg hu⟩

def balance (L z x : ℝ) (gs : List RoundBox) := (L+100*z-(x+x)-target (swell gs))/2

lemma balance_eq :
    2*balance L z x gs + (x+x) + target (swell gs) = L+100*z := by
  unfold balance;ring

include h in
lemma balance_near (hx : Lane s k x) (hg : Placed k t k z s x A gs) :
    |2*balance L z x gs-L| ≤ s^90 := by
  have ht := reach_bound h (le_refl k)
  have hu := lane_bound h hx
  have hv := h.absorb_num (x:=120) (by norm_num) (by decide : 88 < 90)
  unfold balance
  rw [target_swell]
  apply abs_le.mpr
  constructor
  · linarith only [hg.limit,ht,hu,hv,h.data.unit,h.pow_ge (i:=88) (by decide),
      h.one,h.pow_mono (by decide : 87 ≤ 88)]
  · linarith only [hg.nonneg,hx.lower,h.zbound,hv,h.pow_ge (i:=85) (by decide),
      h.pow_ge (i:=88) (by decide),h.one]

lemma Placed.gaps (hg : Placed k t n z s x A gs) :
    Spaced (x+x) (500*arch 0 z) (swell gs) := by
  rw [show 500*arch 0 z = 250*z+250*z by unfold arch;ring]
  exact hg.spaced.swell

lemma Prepared.spread_eq (hg : Prepared k t z s A gs) :
    RoundBox.spread gs = 2*gs.length := by
  induction gs with
  | nil => simp [RoundBox.spread]
  | cons g gs ih =>
    obtain ⟨_,_,he,_,ht⟩ := hg
    rw [RoundBox.spread,he,ih ht,List.length_cons,Nat.cast_succ];ring

end OpeningWeights
end
end Inverse47

-- RowDoubled
/-!
Double every half-row into the initial roster, with the required price spacing and size bounds.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic
namespace OpeningWeights
variable {k t m a b n : ℕ} {z s L x y u v D E : ℝ} {F H : Finset ℕ}
    {P T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {A : MasksFamily}
    {α : Type} [Fintype α] {μ : Law α}

open PrimeBox
variable {Z : Fin k → Finset ℕ} (h : Ambient k t m z s L) (hp : Supply k L A (smallMoment k) Z)

variable {Γ : Finset Giant} {S : Finset ℤ} {d : Survey S Γ (bulkLo s) (bulkHi s) m}

lemma Side.spec (hd : Side k t z s A P x)
    (ha : d.A = A) (hc : d.c = smallMoment k) (hn : d.N = treeRange k z) :
    Spectators d k t (Real.exp (s^66)) P := by
  refine ⟨?_,hd.rate⟩
  intro u p hu
  rw [SmallPrime,ha,hc,hn]
  exact hd.range u p hu

lemma Prepared.roster (hg : Prepared k t z s A gs)
    (ha : d.A = A) (hc : d.c = smallMoment k) (hn : d.N = treeRange k z) :
    Roster d k t 0 (Real.exp (s^66)) (Real.exp (s^89)) (swell gs) := by
  induction gs with
  | nil => trivial
  | cons g gs ih =>
    obtain ⟨hd,hu,_,hj,ht⟩ := hg
    have hs := hd.spec ha hc hn
    change Roster d k t 0 _ _ (g.twice :: swell gs)
    refine ⟨⟨hs.add hs,hu.comp.add hu.comp,?_,?_⟩,hj.swell.add hj.swell,ih ht⟩
    · change ((g.D.add g.D).count:ℝ) = _
      rw [count_add,hd.count,pow_zero,one_mul]
    · change ((g.U.add g.U).count:ℝ) = _
      rw [count_add,hu.count];norm_num

lemma Prepared.economical (hg : Prepared k t z s A gs) :
    Economical k t (swell gs) := by
  induction gs with
  | nil => simp [Economical,swell]
  | cons g gs ih =>
    obtain ⟨hd,_,_,_,ht⟩ := hg
    intro r hr
    rcases List.mem_cons.mp (show r ∈ g.twice::swell gs from hr) with rfl|hr
    · exact hd.sparse.add hd.sparse (Real.exp_pos _).le
    exact ih ht _ hr

def start (k : ℕ) (z x : ℝ) : Scale :=
  ⟨x+x,2,Real.exp (101*z),Kcap k 0 z⟩

lemma Placed.located (hg : Placed k t k z s x A gs) (hh : Calibration k t m z) :
    LocatedScale k 0 z (start k z x) (swell gs) := by
  refine ⟨hg.gaps,?_,?_,le_rfl,(Real.exp_pos _).le⟩
  · rw [spread_swell,hg.ready.spread_eq,hg.depth]
    change 2 + _ ≤ arch 0 z / 2
    rw [arch,pow_zero,one_mul]
    linarith only [hh.mil,hh.ample'',hh.t_one,hh.kl]
  · rw [Vcap,arch,pow_zero,one_mul,show 501*z-400*z = 101*z by ring]
    exact le_rfl

end OpeningWeights
end
end Inverse47

-- SideWeight
/-!
The unnormalized product of spectator tent weights on a half-list. Compensation positions carry their original weights.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic
namespace OpeningWeights
variable {k t m a b n : ℕ} {z s L x y u v D E : ℝ} {F H : Finset ℕ}
    {P T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {A : MasksFamily}
    {α : Type} [Fintype α] {μ : Law α}

open PrimeBox
variable {Z : Fin k → Finset ℕ} (h : Ambient k t m z s L) (hp : Supply k L A (smallMoment k) Z)

def sideWeight : (gs : List RoundBox) → (pool gs).Ω → ℝ
  | [],_ => 1
  | g::gs,w => shape g.D g.d w.1.1 * sideWeight gs w.2

lemma side_bound (gs : List RoundBox) (w : (pool gs).Ω) :
    0 ≤ sideWeight gs w ∧ sideWeight gs w ≤ 1 := by
  induction gs with
  | nil => exact ⟨zero_le_one,le_rfl⟩
  | cons g gs ih =>
    obtain ⟨hl,hu⟩ := ih w.2
    exact ⟨mul_nonneg tent_nn hl,(mul_le_mul tent_le hu hl zero_le_one).trans_eq (one_mul _)⟩

lemma side_support (hg : Prepared k t z s A gs) (w : (pool gs).Ω) (hw : sideWeight gs w ≠ 0) :
    aligned gs w := by
  induction gs with
  | nil => trivial
  | cons g gs ih =>
    obtain ⟨_,hu,he,_,ht⟩ := hg
    rw [sideWeight] at hw
    rw [aligned,he]
    exact ⟨tent_support (left_ne_zero_of_mul hw),hu.near _,ih ht _ (right_ne_zero_of_mul hw)⟩

lemma avg_tensor (P T : PrimeBox) (f : P.Ω → ℝ) (g : T.Ω → ℝ) :
    (P.add T).prior.avg (coupled f g) = P.prior.avg f * T.prior.avg g := by
  change (P.prior.prod T.prior).avg _ = _
  rw [Law.prod_avg]
  simp only [coupled,Law.avg_mul_const,avg_post]

lemma side_head (g : RoundBox) (gs : List RoundBox) :
    (pool (g::gs)).prior.avg (sideWeight (g::gs)) =
      g.D.prior.avg (shape g.D g.d) * (pool gs).prior.avg (sideWeight gs) := by
  change ((g.D.prior.prod g.U.prior).prod (pool gs).prior).avg
    (fun w => shape g.D g.d w.1.1 * sideWeight gs w.2) = _
  rw [Law.prod_avg,Law.prod_avg]
  simp only [Law.avg_mul_const,Law.avg_const,avg_post]

lemma side_mean (hg : Prepared k t z s A gs) :
    Real.exp (gs.length * (-(4*t))) ≤ (pool gs).prior.avg (sideWeight gs) := by
  induction gs with
  | nil =>
    change _ ≤ PrimeBox.nil.prior.avg (fun _ => 1)
    simp [Law.avg_const]
  | cons g gs ih =>
    obtain ⟨hd,_,_,_,ht⟩ := hg
    rw [side_head,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm,Real.exp_add]
    exact mul_le_mul hd.weight (ih ht) (Real.exp_pos _).le ((Real.exp_pos _).le.trans hd.weight)

end OpeningWeights
end
end Inverse47

-- SideUnzip
/-!
The doubled exterior list is a relabelling of independent copies, even for lists with repeated primes.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic
namespace OpeningWeights
variable {k t m a b n : ℕ} {z s L x y u v D E : ℝ} {F H : Finset ℕ}
    {P T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {A : MasksFamily}
    {α : Type} [Fintype α] {μ : Law α}

open PrimeBox
variable {Z : Fin k → Finset ℕ} (h : Ambient k t m z s L) (hp : Supply k L A (smallMoment k) Z)

def exterior (gs : List RoundBox) (u : (pool (swell gs)).Ω) :=
  sideWeight gs (unzip gs u).1 * sideWeight gs (unzip gs u).2

lemma exterior_bound (gs : List RoundBox) (u : (pool (swell gs)).Ω) :
    0 ≤ exterior gs u ∧ exterior gs u ≤ 1 := by
  obtain ⟨hl,hu⟩ := side_bound gs (unzip gs u).1
  obtain ⟨hl',hu'⟩ := side_bound gs (unzip gs u).2
  exact ⟨mul_nonneg hl hl',(mul_le_mul hu hu' hl' zero_le_one).trans_eq (one_mul _)⟩

lemma exterior_support (hg : Prepared k t z s A gs)
    {u : (pool (swell gs)).Ω} (hw : exterior gs u ≠ 0) :
    aligned (swell gs) u :=
  aligned.unzip (side_support hg _ (left_ne_zero_of_mul hw))
    (side_support hg _ (right_ne_zero_of_mul hw))

lemma pile_cons (g : RoundBox) (gs : List RoundBox) (u : (pool (g::gs)).Ω) (i : ℤ) :
    pile A (pool (g::gs)) u i = pile A g.D u.1.1 i * pile A g.U u.1.2 i *
      pile A (pool gs) u.2 i := by
  exact (pile_add A u.1 u.2 i).trans
    (congrArg (· * pile A (pool gs) u.2 i) (pile_add A u.1.1 u.1.2 i))

lemma pile_unzip (gs : List RoundBox) (u : (pool (swell gs)).Ω) (i : ℤ) :
    pile A (pool (swell gs)) u i =
    pile A (pool gs) (unzip gs u).1 i * pile A (pool gs) (unzip gs u).2 i := by
  induction gs with
  | nil =>
    have hn (x : PrimeBox.nil.Ω) : pile A PrimeBox.nil x i = 1 :=
      prod_eq_one fun j _ => Empty.elim j
    exact (hn u).trans ((one_mul (1:ℂ)).symm.trans
      (congrArg₂ (· * ·) (hn (unzip [] u).1).symm (hn (unzip [] u).2).symm))
  | cons g gs ih =>
    change pile A (pool (g.twice::swell gs)) u i = _
    rw [pile_cons,pile_cons g gs,pile_cons g gs,ih]
    simp only [twice,unzip]
    rw [pile_add A (P:=g.D) (T:=g.D) u.1.1.1 u.1.1.2,
      pile_add A (P:=g.U) (T:=g.U) u.1.2.1 u.1.2.2]
    ring

lemma twin_side (gs : List RoundBox) :
    Twinned A (pool (swell gs)) (pool gs) (exterior gs) (sideWeight gs) :=
  Twinned.of_split (unzip gs) (unzip_integral gs) (pile_unzip gs) (fun _ => rfl)

end OpeningWeights
end
end Inverse47

-- StackSplit
/-!
Regroup an independent family into two independent halves via a bijection of the labelled slots.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic
namespace OpeningWeights
variable {k t m a b n : ℕ} {z s L x y u v D E : ℝ} {F H : Finset ℕ}
    {P T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {A : MasksFamily}
    {α : Type} [Fintype α] {μ : Law α}

open PrimeBox
variable {I : Type} [Fintype I] [DecidableEq I] {J : Type} [Fintype J] [DecidableEq J]
    (e : (J ⊕ J) ≃ I)

def split (α : Type) : (I → α) ≃ (J → α) × (J → α) :=
  (e.symm.arrowCongr (Equiv.refl α)).trans (Equiv.sumArrowEquivProdArrow J J α)

omit [Fintype α] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
lemma split_l (x : I → α) (j : J) : (split e α x).1 j = x (e (.inl j)) := rfl

omit [Fintype α] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
lemma split_r (x : I → α) (j : J) : (split e α x).2 j = x (e (.inr j)) := rfl

omit [Fintype α] [DecidableEq I] [DecidableEq J] in
lemma split_prod {M : Type} [CommMonoid M] (x : I → α) (f : α → M) :
    (∏ i, f (x i)) = (∏ j, f ((split e α x).1 j)) * (∏ j, f ((split e α x).2 j)) := by
  rw [←e.prod_comp (fun i => f (x i)),Fintype.prod_sum_type]
  rfl

lemma split_integral (μ : Law α) (f : (J → α) × (J → α) → ℂ) :
    (Law.iid I μ).integral (fun x => f (split e α x)) =
    ((Law.iid J μ).prod (Law.iid J μ)).integral f := by
  exact Fintype.sum_equiv (split e α) _ _ fun x => by
    simp only [Law.iid,Law.prod,Law.pi,split_prod e x μ.wt]

lemma split_pile (hp : primeList F) (ν : Law F) (x : I → F) (i : ℤ) :
    pile A (stack I F hp ν) x i = pile A (stack J F hp ν) (split e F x).1 i *
      pile A (stack J F hp ν) (split e F x).2 i :=
  split_prod e x (fun p => mask A p.val i)

lemma split_price (hp : primeList F) (ν : Law F) (x : I → F) :
    (stack I F hp ν).price x = (stack J F hp ν).price (split e F x).1 +
      (stack J F hp ν).price (split e F x).2 := by
  rw [stack_price,stack_price,stack_price,
    ←e.sum_comp (fun i => Real.log (x i).val),Fintype.sum_sum_type]
  rfl

end OpeningWeights
end
end Inverse47

-- BulkSplit
/-!
Place the two independent half-bulk weights on the actual slots at level zero.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic
namespace OpeningWeights
variable {k t m a b n : ℕ} {z s L x y u v D E : ℝ} {F H : Finset ℕ}
    {P T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {A : MasksFamily}
    {α : Type} [Fintype α] {μ : Law α}

open PrimeBox
variable {Z : Fin k → Finset ℕ} (h : Ambient k t m z s L) (hp : Supply k L A (smallMoment k) Z)

variable (ha : BulkRange a b) (he : m = n+n)

def halves (he : m = n+n) : (Fin n ⊕ Fin n) ≃ Slots 0 m :=
  Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_fin,card_slots,pow_zero,one_mul,he])

def part (he : m = n+n) (u : Bulk a b 0 m) :=
  split (halves he) (primeBand a b) u

def bulkWeight (ha : BulkRange a b) (he : m = n+n) (x : ℝ) (u : Bulk a b 0 m) :=
  shape (bulkHalf n ha) x (part he u).1 * shape (bulkHalf n ha) x (part he u).2

lemma bulk_bound (u : Bulk a b 0 m) :
    0 ≤ bulkWeight ha he x u ∧ bulkWeight ha he x u ≤ 1 :=
  ⟨mul_nonneg tent_nn tent_nn,(mul_le_mul tent_le tent_le tent_nn zero_le_one).trans_eq (one_mul _)⟩

lemma price_pair (u : Bulk a b 0 m) :
    (bulkStack m ha).price u = (bulkHalf n ha).price (part he u).1 +
      (bulkHalf n ha).price (part he u).2 :=
  split_price (halves he) _ _ u

lemma bulk_support {u : Bulk a b 0 m} (hw : bulkWeight ha he x u ≠ 0) :
    |(bulkStack m ha).price u - (x+x)| ≤ 2 := by
  have hv := price_sum (tent_support (left_ne_zero_of_mul hw))
    (tent_support (right_ne_zero_of_mul hw))
  rw [price_pair ha he]
  exact hv.trans_eq (by norm_num)

lemma twin_bulk (x : ℝ) :
    Twinned A (bulkStack m ha) (bulkHalf n ha) (bulkWeight ha he x) (shape (bulkHalf n ha) x) :=
  Twinned.of_split (part he) (split_integral (halves he) _) (split_pile (halves he) _ _)
    (fun _ => rfl)

end OpeningWeights
end
end Inverse47

-- FullWeights
/-!
Combine the weights of all exterior and bulk groups on the actual sampling space. This supplies the two-copy identity and the half-mean lower bound.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic
namespace OpeningWeights
variable {k t m a b n : ℕ} {z s L x y u v D E : ℝ} {F H : Finset ℕ}
    {P T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {A : MasksFamily}
    {α : Type} [Fintype α] {μ : Law α}

open PrimeBox
variable {Z : Fin k → Finset ℕ} (h : Ambient k t m z s L) (hp : Supply k L A (smallMoment k) Z)

variable (ha : BulkRange a b) (he : m = n+n)

abbrev halfBox (n : ℕ) (ha : BulkRange a b) (gs : List RoundBox) :=
  (pool gs).add (bulkHalf n ha)

def halfWeight (gs : List RoundBox) (x : ℝ) (n : ℕ) (ha : BulkRange a b) :
    (halfBox n ha gs).Ω → ℝ :=
  coupled (sideWeight gs) (shape (bulkHalf n ha) x)

def fullWeight (gs : List RoundBox) (x : ℝ) (ha : BulkRange a b) (he : m = n+n) :
    (smallBox m ha (swell gs)).Ω → ℝ :=
  coupled (exterior gs) (bulkWeight ha he x)

lemma twinned_all (x : ℝ) :
    Twinned A (smallBox m ha (swell gs)) (halfBox n ha gs)
      (fullWeight gs x ha he) (halfWeight gs x n ha) :=
  (twin_side gs).add (twin_bulk ha he x)

lemma half_bound (gs : List RoundBox) (x : ℝ) (hh : Calibration k t m z)
    (hg : Placed k t k z s y A gs)
    (hw : Real.exp (-(4*t)) ≤ (bulkHalf n ha).prior.avg (shape (bulkHalf n ha) x)) :
    Real.exp (-z) ≤ (halfBox n ha gs).prior.avg (halfWeight gs x n ha) := by
  have hc := side_mean hg.ready
  rw [hg.depth] at hc
  rw [halfWeight,avg_tensor]
  refine le_trans ?_ (mul_le_mul hc hw (Real.exp_pos _).le ((Real.exp_pos _).le.trans hc))
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [hh.ample',hh.ample'',hh.mil]

lemma full_bound (u : (smallBox m ha (swell gs)).Ω) :
    |fullWeight gs x ha he u| ≤ 1 := by
  obtain ⟨hl,hu⟩ := exterior_bound gs u.1
  obtain ⟨hl',hu'⟩ := bulk_bound (x:=x) ha he u.2
  rw [fullWeight,coupled,abs_of_nonneg (mul_nonneg hl hl')]
  exact (mul_le_mul hu hu' hl' zero_le_one).trans_eq (one_mul _)

lemma full_support (hg : Prepared k t z s A gs) {u : (smallBox m ha (swell gs)).Ω}
    (hw : fullWeight gs x ha he u ≠ 0) :
    aligned (swell gs) u.1 ∧ |(bulkStack m ha).price u.2 - (x+x)| ≤ 2 :=
  ⟨exterior_support hg (left_ne_zero_of_mul hw),bulk_support ha he (right_ne_zero_of_mul hw)⟩

end OpeningWeights
end
end Inverse47

-- EnvelopeRate
/-!
Leave room for the fixed Fourier support of width nine between the centred product and the tree range.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic
namespace OpeningWeights
variable {k t m a b n : ℕ} {z s L x y u v D E : ℝ} {F H : Finset ℕ}
    {P T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {A : MasksFamily}
    {α : Type} [Fintype α] {μ : Law α}

variable {X R : ℝ}
namespace CalibrationBounds
variable (hh : Calibration k t m z)
include hh

lemma z_large : 500 ≤ z := by linarith only [hh.t_one,hh.ample'',hh.mil]

lemma ratio_upper (hx : 0 < X) (hr : 0 < R)
    (hd : |Real.log R - (Real.log X + 100*z)| ≤ z/2+1) :
    9*R ≤ Real.exp (101*z)*X := by
  have hv : 9*R ≤ Real.exp (101*z+Real.log X) := by
    refine up (times (small (x:=9) (u:=9) (by norm_num)) (self hr) hr.le) ?_
    linarith only [(abs_le.mp hd).2,z_large hh]
  rwa [Real.exp_add,Real.exp_log hx] at hv

lemma ratio_lower (hx : 0 < X) (hr : 0 < R)
    (hd : |Real.log R - (Real.log X + 100*z)| ≤ z/2+1) :
    X ≤ R ∧ Real.sqrt X ≤ Real.exp (-(45*z)) * Real.sqrt R := by
  have he : Real.log X ≤ -(90*z) + Real.log R := by
    linarith only [(abs_le.mp hd).1,z_large hh]
  refine ⟨(Real.log_le_log_iff hx hr).mp (by linarith only [he,z_large hh]),?_⟩
  have hv := from_log hx he
  rw [Real.exp_add,Real.exp_log hr] at hv
  have ht := Real.sqrt_le_sqrt hv
  rwa [Real.sqrt_mul (Real.exp_pos _).le,← Real.exp_half,
    show -(90*z)/2 = -(45*z) by ring] at ht

lemma range_big : Real.exp (101*z) < treeRange k z := by
  have hz := hh.unit
  have hd := arch_ge k (zero_le_one.trans hz)
  have hn := cut_large (show 2 ≤ 510*arch k z by linarith)
  rw [treeRange,← Real.lt_log_iff_exp_lt (by exact_mod_cast (show 0 < cut (510*arch k z) by omega))]
  linarith only [hz,hd,(cut_log (show 1 ≤ 510*arch k z by linarith)).1]

end CalibrationBounds
end OpeningWeights
end
end Inverse47

-- ProductCentre
/-!
On the actual support of the weights the nominal product has logarithm log X + 100z up to a slack of z/2 + 1.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic
namespace OpeningWeights
variable {k t m a b n : ℕ} {z s L x y u v D E : ℝ} {F H : Finset ℕ}
    {P T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {A : MasksFamily}
    {α : Type} [Fintype α] {μ : Law α}

open PrimeBox CalibrationBounds
variable {Γ : Finset Giant} {ν : Law Γ} {S : Finset ℤ} {G X : ℝ}
    {d : Survey S Γ (bulkLo s) (bulkHi s) m} {J : Finset ℕ}
    {ha : BulkRange a b} {he : m = n+n}

lemma span_pos (r : Tuple P Γ) : 0 < span r := Nat.cast_pos.mpr extent_pos

lemma log_span (r : Tuple P Γ) :
    Real.log (span r) = Real.log r.2.1.val.size + Real.log r.2.2.val.size + P.price r.1 := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (P.total_pos r.1)
  have h₁ := Nat.cast_pos (α:=ℝ) |>.mpr (giant_size_pos r.2.1.val)
  have h₂ := Nat.cast_pos (α:=ℝ) |>.mpr (giant_size_pos r.2.2.val)
  rw [span,extent,Nat.cast_mul,Nat.cast_mul r.2.2.val.size (P.total r.1),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hp.ne',price,add_assoc]

lemma product_near (hh : Calibration k t m z)
    (hg : PairCell (balance (Real.log X) z x gs) t Γ ν) (hp : Placed k t k z s x A gs)
    {r : Tuple (smallBox m ha (swell gs)) Γ}
    (hw : applyWeights (fullWeight gs x ha he) r ≠ 0) :
    |Real.log (span r) - (Real.log X + 100*z)| ≤ z/2+1 := by
  obtain ⟨ha',hb⟩ := full_support ha he hp.ready hw
  have hu := (hp.located hh).small
  change 2 + RoundBox.spread (swell gs) ≤ arch 0 z / 2 at hu
  rw [arch,pow_zero,one_mul] at hu
  have hd := abs_le.mp ha'.fits
  have hl := abs_le.mp hb
  have h₁ := hg.near r.2.1.property
  have h₂ := hg.near r.2.2.property
  have hr : (smallBox m ha (swell gs)).price r.1 =
      (pool (swell gs)).price r.1.1 + (bulkStack m ha).price r.1.2 :=
    price_add _ _ _ _
  rw [log_span,hr,←balance_eq (x:=x) (gs:=gs)]
  exact abs_le.mpr ⟨by linarith only [hd.1,hl.1,hu,h₁.1,h₂.1],
    by linarith only [hd.2,hl.2,hu,h₁.2,h₂.2]⟩

end OpeningWeights
end
end Inverse47

-- LabelSizes
/-!
Every small prime exceeds the tree range, even before removing collisions. The product of their distinct values is below the large-prime threshold.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic
namespace OpeningWeights
variable {k t m a b n : ℕ} {z s L x y u v D E : ℝ} {F H : Finset ℕ}
    {P T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {A : MasksFamily}
    {α : Type} [Fintype α] {μ : Law α}

open PrimeBox CalibrationBounds
variable {Γ : Finset Giant} {ν : Law Γ} {S : Finset ℤ} {G X : ℝ}
    {d : Survey S Γ (bulkLo s) (bulkHi s) m} {J : Finset ℕ}
    {ha : BulkRange a b} {he : m = n+n}

def Ranged (k : ℕ) (z s : ℝ) (P : PrimeBox) :=
  P.All (fun p => treeRange k z < p ∧ (p:ℝ) ≤ Real.exp (s^89))

variable (h : Ambient k t m z s L)
include h

lemma below_bulk : treeRange k z < bulkLo s := by
  have hs : (treeRange k z:ℝ) < Real.exp s :=
    (cut_upper _).trans_lt (Real.exp_lt_exp.mpr h.rare)
  exact (Nat.cast_lt (α:=ℝ)).mp (hs.trans_le
    ((Real.exp_le_exp.mpr (by linarith only [h.one,h.pow_ge (i:=72) (by decide)])).trans
      h.large_band))

lemma below_height : treeRange k z < netHeight s := by
  have hs : (treeRange k z:ℝ) < Real.exp s :=
    (cut_upper _).trans_lt (Real.exp_lt_exp.mpr h.rare)
  exact (Nat.cast_lt (α:=ℝ)).mp (hs.trans_le
    ((Real.exp_le_exp.mpr (by linarith only [h.one,h.pow_ge (i:=90) (by decide)])).trans
      h.height_lower))

lemma labels_range (hr : Roster d k t 0 (Real.exp (s^66)) (Real.exp (s^89)) gs)
    (hn : d.N = treeRange k z) :
    Ranged k z s (smallBox m d.band gs) := by
  apply All.add
  · intro u p hp
    rcases (hr.outers h.data).range u p hp with hl|hl
    · rw [←hn]
      exact ⟨hl.2.1,hl.2.2.2.trans (Real.exp_le_exp.mpr (h.pow_mono (by decide)))⟩
    exact ⟨(below_bulk h).trans (h.bulk_order.trans_lt hl.1),hl.2⟩
  · apply stack_all
    intro p hp
    obtain ⟨hl,hu,_⟩ := primeBand_mem.mp hp
    exact ⟨(below_bulk h).trans_le hl,(Nat.cast_le.mpr hu).trans h.bulk_last_cap⟩

lemma total_range (hr : Ranged k z s P) (hn : P.count ≤ 2*m) (u : P.Ω) :
    P.total u ≤ netHeight s := by
  have hv : (P.total u:ℝ) ≤ Real.exp (s^89)^P.count := by
    rw [PrimeBox.total,Nat.cast_prod,PrimeBox.count,←card_univ,←prod_const]
    exact prod_le_prod₀ (fun _ _ => by positivity) fun i hi =>
      (hr u _ (mem_image_of_mem _ hi)).2
  have hh := Nat.cast_le (α:=ℝ) |>.mpr hn
  push_cast at hh
  have hs := h.pos
  refine (Nat.cast_le (α:=ℝ)).mp (hv.trans ((Real.exp_nat_mul (s^89) P.count).symm.le.trans
    ((Real.exp_le_exp.mpr ?_).trans h.height_lower)))
  rw [pow_succ' s 89,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hh,h.mbound,h.one]) (by positivity)

end OpeningWeights
end
end Inverse47

-- BuiltEnvelope
/-!
Construct the support and coprimality envelope for the exact and exceptional list estimates.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic
namespace OpeningWeights
variable {k t m a b n : ℕ} {z s L x y u v D E : ℝ} {F H : Finset ℕ}
    {P T : PrimeBox} {g : RoundBox} {gs : List RoundBox} {A : MasksFamily}
    {α : Type} [Fintype α] {μ : Law α}

open PrimeBox CalibrationBounds
variable {Γ : Finset Giant} {ν : Law Γ} {S : Finset ℤ} {G X : ℝ}
    {d : Survey S Γ (bulkLo s) (bulkHi s) m} {J : Finset ℕ}
    {ha : BulkRange a b} {he : m = n+n}

variable {X : ℕ}
variable (h : Ambient k t m z s (Real.log X)) (hg : PairCell G t Γ ν)
    (hc : |2*G-Real.log X| ≤ s^90)

include h hg hc

lemma giant_free (hr : Ranged k z s P) (hn : P.count ≤ 2*m) (u : P.Ω) (w : Γ) :
    w.val.size.Coprime (massOf (P.values u)) := by
  have hu := (P.mass_le u).trans (total_range h hr hn u)
  have hi := high_input (hg.high h hc w.property) (P.primes u) hu
  exact (Sweep.input_coprime (P.primes u) hi).symm

lemma build_envelope {W : Tuple P Γ → ℝ} (hr : Ranged k z s P) (hn : P.count ≤ 2*m)
    (hw : ∀ r, |W r| ≤ 1)
    (hd : ∀ r, W r ≠ 0 → |Real.log (span r) - (Real.log X + 100*z)| ≤ z/2+1) :
    Envelope P Γ (allValues P) X z (treeRange k z) W := by
  have hx : 0 < (X:ℝ) :=
    zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg _)).mp h.Lpos)
  have hb : 3 ≤ treeRange k z :=
    cut_large (by linarith only [h.data.arch_one k])
  have hu (r : Tuple P Γ) (he : W r ≠ 0) : 9 * span r < treeRange k z * X :=
    (ratio_upper h.data hx (span_pos r) (hd r he)).trans_lt
      (mul_lt_mul_of_pos_right (range_big h.data) hx)
  refine ⟨hx,hw,covers _,fun u p hp => hb.trans (hr u p hp).1.le,
    giant_free h hg hc hr hn,fun r he => (ratio_lower h.data hx (span_pos r) (hd r he)).1,
    fun r he => (ratio_lower h.data hx (span_pos r) (hd r he)).2,
    fun r he => (hu r he).le,?_⟩
  intro r he ha
  have hm := height_prime (hg.high h hc r.2.1.property)
  exact short_period (Nat.cast_le.mpr ((below_height h).trans hm.1).le)
    (Nat.cast_le.mpr ((below_height h).trans hm.2).le)
    (fun p hp => Nat.cast_le.mpr (hr r.1 p hp).1.le) ha (hu r he)
    (Nat.cast_pos.mpr (by omega))

end OpeningWeights
end
end Inverse47

-- BuiltLower
/-!
A fully specified lower bound for the initial series, with the sampling, weight and support hypotheses discharged.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter
open RoundBox Rates Arithmetic
variable {Γ : Finset Giant} {k t m X : ℕ} {z s G D K : ℝ} {U J : Finset ℕ}
    {A : MasksFamily} {ν : Law Γ} {gs : List RoundBox} {c : Scale} {T : PrimeBox}
    {η : T.Ω → ℝ} {b : Arithmetic.Band}

open OpeningWeights
variable {n l : ℕ} {x : ℝ} {Z : Fin k → Finset ℕ}
variable (p : Plan k t m z s X D K) (hg : PairCell G t Γ ν)
    (hc : |2*G-Real.log X| ≤ s^90) (hs : Sieved X U A) (hm : MixAt X U A)

namespace OpeningWeights

def cleanSum (b : Arithmetic.Band) (A : MasksFamily) (X k : ℕ) (z : ℝ) (ν : Law Γ)
    (ha : BulkRange (bulkLo s) (bulkHi s)) (he : m = n+n) (gs : List RoundBox) (x : ℝ) :=
  let P := smallBox m ha (swell gs)
  (draws P ν).integral
    (b.series A (lightCut X) X (treeRange k z) (allValues P)
      (applyWeights (fullWeight gs x ha he)))

end OpeningWeights

namespace Plan
include p hs hm

lemma fixed_lower (he : m = n+n) (hf : Real.exp (-z) ≤ b.c)
    (hw : Real.exp (-(4*t)) ≤
      (bulkHalf n p.env.band).prior.avg (shape (bulkHalf n p.env.band) x))
    (hp : Placed k t k z s x A gs)
    (hg : PairCell (balance (Real.log X) z x gs) t Γ ν)
    (hc : |2*balance (Real.log X) z x gs-Real.log X| ≤ s^90) :
    Real.exp (-(55*z)) < ‖cleanSum b A X k z ν p.env.band he gs x‖ := by
  let d := p.run hg hc hs hm
  have hr : Roster d k t 0 (Real.exp (s^66)) (Real.exp (s^89)) (swell gs) :=
    hp.ready.roster rfl rfl rfl
  have hk : (swell gs).length = k := by rw [swell,List.length_map,hp.depth]
  have hn := (p.ready hg hc hs hm).small_count hr hk
  refine p.leaf_lower hg hc hs hm hf hr hk hp.ready.economical
    (twinned_all p.env.band he x) (half_bound p.env.band gs x p.env.data hp hw) ?_
  exact build_envelope p.env hg hc (labels_range p.env hr rfl) hn
    (fun r => full_bound p.env.band he r.1)
    (fun _ h => product_near p.env.data hg hp h)

theorem initial_series (he : m = n+n) (ht : t = l+l) (hf : Real.exp (-z) ≤ b.c)
    (hz : Supply k (Real.log X) A (smallMoment k) Z) :
    ∃ (x : ℝ) (gs : List RoundBox) (Γ : Finset Giant) (ν : Law Γ)
      (_ : PairCell (balance (Real.log X) z x gs) t Γ ν),
      |2*balance (Real.log X) z x gs-Real.log X| ≤ s^90 ∧ Placed k t k z s x A gs ∧
      Real.exp (-(55*z)) < ‖cleanSum b A X k z ν p.env.band he gs x‖ := by
  obtain ⟨x,hl,hu,hw⟩ := bulk_centre p.env he
  have hx := lane_start p.env hl hu
  obtain ⟨gs,hr⟩ := assemble p.env hz ht (le_refl k) hx
  have hc := balance_near p.env hx hr
  obtain ⟨Γ,ν,hg⟩ := p.env.pairCell hc
  exact ⟨x,gs,Γ,ν,hg,hc,hr,p.fixed_lower hs hm he hf hw hr hg hc⟩

end Plan
end
end Inverse47

-- LogMotion
/-!
Logarithmic coordinates for the two real variables of a leaf. Clip only below the flat part of each giant window.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic OpeningWeights
open scoped FourierTransform SchwartzMap ComplexConjugate

namespace Leaf
variable {k m a b n L : ℕ} {z X x x' y y' u v τ D : ℝ} {j : ℤ} {gs : List RoundBox}
    {P : PrimeBox} {S : Finset ℤ} {A : MasksFamily} {bnd : Arithmetic.Band}

def lowLog (L : ℕ) (x : ℝ) := Real.log (max ((L:ℝ)/8) x)

lemma lowLog_eq (h : (L:ℝ) ≤ 8*x) : lowLog L x = Real.log x := by
  rw [lowLog,max_eq_right (by linarith)]

lemma log_move (hl : 0 < L) (hu : L/8 ≤ u) (hv : L/8 ≤ v) (ht : 0 ≤ τ) (h : u-v ≤ L*τ) :
    Real.log u - Real.log v ≤ 8*τ := by
  have hp := lt_of_lt_of_le (by positivity : (0:ℝ) < L/8) hu
  have hq := lt_of_lt_of_le (by positivity : (0:ℝ) < L/8) hv
  rw [← Real.log_div hp.ne' hq.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hp hq)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ hq]
  linarith only [h,mul_le_mul_of_nonneg_right hv ht]

lemma lowLog_close (hl : 0 < L) (ht : 0 ≤ τ) (h : |x-y| ≤ L*τ) :
    |lowLog L x-lowLog L y| ≤ 8*τ := by
  have hh := (abs_max_sub_max_le_max ((L:ℝ)/8) x ((L:ℝ)/8) y).trans
    (max_le (by rw [sub_self,abs_zero]; positivity) h)
  exact abs_sub_le_iff.mpr
    ⟨log_move hl (le_max_left ..) (le_max_left ..) ht (abs_sub_le_iff.mp hh).1,
      log_move hl (le_max_left ..) (le_max_left ..) ht (abs_sub_le_iff.mp hh).2⟩

lemma decay (hx : x ≤ 0) : Real.exp x - Real.exp y ≤ |x-y| := by
  have hv := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,show x+(y-x) = y by ring] at hv
  rcases le_total x y with h|h
  · exact (sub_nonpos.mpr (Real.exp_le_exp.mpr h)).trans (abs_nonneg _)
  have hu := mul_le_mul (Real.exp_le_one_iff.mpr hx) (le_abs_self (x-y))
    (by linarith : 0 ≤ x-y) zero_le_one
  linarith

end Leaf
end
end Inverse47

-- LogProfile
/-!
The normalized Fourier profile in log coordinates. Reciprocal scale and reciprocal square root are contractions on the positive log half-line.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic OpeningWeights
open scoped FourierTransform SchwartzMap ComplexConjugate

namespace Leaf
variable {k m a b n L : ℕ} {z X x x' y y' u v τ D : ℝ} {j : ℤ} {gs : List RoundBox}
    {P : PrimeBox} {S : Finset ℤ} {A : MasksFamily} {bnd : Arithmetic.Band}

lemma decay_diff (hx : x ≤ 0) (hy : y ≤ 0) : |Real.exp x - Real.exp y| ≤ |x-y| :=
  abs_sub_le_iff.mpr ⟨decay hx,(decay hy).trans_eq (abs_sub_comm _ _)⟩

def amplitude (bnd : Arithmetic.Band) (j : ℤ) (x : ℝ) :=
  (Real.exp (-(max 0 x/2)):ℂ) * 𝓕 bnd.ψ (-(j:ℝ)*Real.exp (-max 0 x))

lemma soft (x : ℝ) : ‖(Real.exp (-(max 0 x/2)):ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

lemma amplitude_norm : ‖amplitude bnd j x‖ ≤ 1 := prod_1 (soft _) (bnd.bound _)

lemma amplitude_diff :
    ‖amplitude bnd j x-amplitude bnd j y‖ ≤ (1+|(j:ℝ)|) * |x-y| := by
  have hm : |max 0 x-max 0 y| ≤ |x-y| :=
    (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) le_rfl)
  have he := decay_diff (neg_nonpos.mpr (le_max_left (0:ℝ) x))
    (neg_nonpos.mpr (le_max_left (0:ℝ) y))
  have hh := decay_diff (neg_nonpos.mpr (show 0 ≤ max 0 x/2 by positivity))
    (neg_nonpos.mpr (show 0 ≤ max 0 y/2 by positivity))
  rw [neg_sub_neg,abs_sub_comm (max 0 y) (max 0 x)] at he
  rw [neg_sub_neg,abs_sub_comm (max 0 y/2) (max 0 x/2),← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  rw [amplitude,amplitude,add_mul,one_mul]
  refine (norm_diff_prod (soft _) (bnd.bound _)).trans (add_le_add ?_ ?_)
  · rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    linarith only [hm,hh,abs_nonneg (x-y)]
  · refine (bnd.lip _ _).trans ?_
    rw [←mul_sub,abs_mul,abs_neg]
    exact mul_le_mul_of_nonneg_left (he.trans hm) (abs_nonneg _)

lemma amplitude_eq {R : ℝ} (hx : 0 < X) (hr : X ≤ R) :
    amplitude bnd j (Real.log R - Real.log X) = bnd.profile X R j := by
  have hp := hx.trans_le hr
  rw [amplitude,max_eq_right (sub_nonneg.mpr (Real.log_le_log hx hr)),Real.exp_neg,
    Real.exp_half,Real.exp_neg,Real.exp_sub,Real.exp_log hp,Real.exp_log hx,
    Arithmetic.Band.profile,max_eq_right ((one_le_div hx).mpr hr),normalizedFourierProfile]

end Leaf
end
end Inverse47

-- HalfMotion
/-!
A coordinatewise log perturbation on a full bulk tuple moves each half log sum by at most the number of half positions times the perturbation.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic OpeningWeights
open scoped FourierTransform SchwartzMap ComplexConjugate

namespace Leaf
variable {k m a b n L : ℕ} {z X x x' y y' u v τ D : ℝ} {j : ℤ} {gs : List RoundBox}
    {P : PrimeBox} {S : Finset ℤ} {A : MasksFamily} {bnd : Arithmetic.Band}

variable {ha : BulkRange a b} {he : m = n+n} {r r' : Bulk a b 0 m}
    {w : (pool (swell gs)).Ω}

lemma half_motion {u v : Fin n → primeBand a b}
    (h : ∀ i, |Real.log (u i).val-Real.log (v i).val| ≤ τ) :
    |(bulkHalf n ha).price u - (bulkHalf n ha).price v| ≤ n*τ := by
  rw [stack_price,stack_price,←sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]))

lemma shape_unit {P : PrimeBox} {u : P.Ω} : ‖(shape P x u:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ shape P x u from tent_nn)]
  exact tent_le

lemma shape_motion {u v : Fin n → primeBand a b}
    (h : ∀ i, |Real.log (u i).val-Real.log (v i).val| ≤ τ) :
    ‖(shape (bulkHalf n ha) x u:ℂ)-shape (bulkHalf n ha) x v‖ ≤ n*τ := by
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact tent_diff.trans (half_motion h)

lemma bulk_motion (h : Near r r' τ) :
    ‖(bulkWeight ha he x r:ℂ)-bulkWeight ha he x r'‖ ≤ m*τ := by
  rw [bulkWeight,bulkWeight,Complex.ofReal_mul,Complex.ofReal_mul]
  have hn : (n:ℝ)*τ + n*τ = m*τ := by rw [he,Nat.cast_add,add_mul]
  refine (norm_diff_prod shape_unit shape_unit).trans ((add_le_add ?_ ?_).trans_eq hn)
  · exact shape_motion (fun i => h (halves he (.inl i)))
  · exact shape_motion (fun i => h (halves he (.inr i)))

lemma ext_unit : ‖(exterior gs w:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (exterior_bound _ _).1]
  exact (exterior_bound ..).2

lemma full_motion (h : Near r r' τ) :
    ‖(fullWeight gs x ha he (w,r):ℂ)-fullWeight gs x ha he (w,r')‖ ≤ m*τ := by
  simp only [fullWeight,coupled,Complex.ofReal_mul,←mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ext_unit).trans (bulk_motion h)

end Leaf
end
end Inverse47

-- LeafTest
/-!
The smooth leaf amplitude on arbitrary real window coordinates. No arithmetic conditions are imposed on these two real variables.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open RoundBox Rates Arithmetic OpeningWeights
open scoped FourierTransform SchwartzMap ComplexConjugate

namespace Leaf
variable {k m a b n L : ℕ} {z X x x' y y' u v τ D : ℝ} {j : ℤ} {gs : List RoundBox}
    {P : PrimeBox} {S : Finset ℤ} {A : MasksFamily} {bnd : Arithmetic.Band}

variable {ha : BulkRange a b} {he : m = n+n} {r r' : Bulk a b 0 m}
    {w : (pool (swell gs)).Ω}

open Sweep
def logRatio (L : ℕ) (X D : ℝ) (r : Bulk a b 0 m) (x y : ℝ) :=
  lowLog L x + lowLog L y + (D+Real.log (bulkNat r)) - Real.log X

def profileAt (bnd : Arithmetic.Band) (L : ℕ) (X D : ℝ) (j : ℤ)
    (r : Bulk a b 0 m) (x y : ℝ) :=
  amplitude bnd j (logRatio L X D r x y)

lemma ratio_motion (hl : 0 < L) (ht : 0 ≤ τ) (h : Near r r' τ)
    (hx : |x-x'| ≤ L*τ) (hy : |y-y'| ≤ L*τ) :
    |logRatio L X D r x y-logRatio L X D r' x' y'| ≤ (16+m)*τ := by
  have h₁ := abs_le.mp (lowLog_close hl ht hx)
  have h₂ := abs_le.mp (lowLog_close hl ht hy)
  have h₃ := abs_le.mp h.log_bound
  rw [card_slots,pow_zero,one_mul] at h₃
  unfold logRatio
  exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.1,h₃.1],by linarith only [h₁.2,h₂.2,h₃.2]⟩

def smoothPart (bnd : Arithmetic.Band) (ha : BulkRange a b) (he : m = n+n)
    (L : ℕ) (X u : ℝ) (gs : List RoundBox) (w : (pool (swell gs)).Ω) (j : ℤ)
    (r : Bulk a b 0 m) (x y : ℝ) :=
  (fullWeight gs u ha he (w,r):ℂ) * ((pulse L x:ℂ) * pulse L y) *
    profileAt bnd L X ((pool (swell gs)).price w) j r x y

def code (bnd : Arithmetic.Band) (ha : BulkRange a b) (he : m = n+n)
    (L : ℕ) (X z u : ℝ) (gs : List RoundBox) (w : (pool (swell gs)).Ω) (j : ℤ)
    (r : Bulk a b 0 m) (x y : ℝ) : ℂ :=
  if (pool (swell gs)).clean w ∧ |(j:ℝ)| ≤ Real.exp (101*z) then
    smoothPart bnd ha he L X u gs w j r x y else 0

lemma full_unit : ‖(fullWeight gs u ha he (w,r):ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs]; exact full_bound ..

lemma part_unit : ‖smoothPart bnd ha he L X u gs w j r x y‖ ≤ 1 :=
  prod_1 (prod_1 full_unit (prod_1 (pulse_norm ..) (pulse_norm ..))) amplitude_norm

lemma code_unit : ‖code bnd ha he L X z u gs w j r x y‖ ≤ 1 := by
  unfold code
  split
  · exact part_unit
  simp

end Leaf
end
end Inverse47

