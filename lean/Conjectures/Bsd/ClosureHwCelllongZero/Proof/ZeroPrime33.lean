import Conjectures.Bsd.ClosureHwCelllongZero.Proof.ZeroExplicit33
noncomputable section
namespace FlipHarm.Conductor.ZeroSquare
open Filter Topology MeasureTheory Finset Real
open GaussianFoundations.Zeros
open Conjectures.Bsd.SeedEc (Env)
open Conjectures.Bsd.SeedTests.Window hiding weight
variable {e : Env} (H : Family e) {n : ℕ}

lemma tr_flip {x y : ℝ} (h : cos x = - cos y) (n : ℕ) :
    tr n x = (-1:ℝ)^n * tr n y := by
  induction n using Nat.twoStepInduction with
  | zero => simp [tr_zero]
  | one => rw [tr_one,tr_one,h]; ring
  | more n hn hn' =>
    have hx := tr_step n x
    have hy := tr_step n y
    rw [hn,hn',tr_one,h,pow_succ] at hx
    rw [tr_one] at hy
    rw [pow_add]
    linear_combination hx - (-1:ℝ)^n * hy

lemma tr_color (e : Env) (q : PPIdx) (hn : Odd n) :
    tr n (ppow q * colored e.θ e.flip q.1) = hue e.flip q * tr n (ppAngle e.θ q) := by
  rcases q with ⟨p,b⟩
  by_cases h : e.flip p = true
  · cases b
    · norm_num [ppow,colored,hue,ppAngle,h]
      simpa [hn.neg_one_pow] using tr_flip (cos_add_pi (e.θ p)) n
    · norm_num [ppow,colored,hue,ppAngle,h]
      apply tr_of_cos
      rw [cos_two_mul,cos_two_mul,cos_add_pi]
      ring
  · simp [colored,hue,ppAngle,h]

def Aligned (S : Set Nat.Primes) : Prop :=
  ∀ q : PPIdx, q.1 ∈ S → ∀ n : ℕ, Odd n →
    (H.a n (Conjectures.Bsd.SeedTests.Window.shift q)).re = hue e.flip q * tr n (ppAngle e.θ q)

lemma aligned_cut :
    ∃ N : ℕ, ∀ S : Set Nat.Primes, (∀ p ∈ S, p ∉ e.bad ∧ N ≤ p.val) → Aligned H S := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 H.atoms
  refine ⟨N, fun S hS q hq n hn => ?_⟩
  have hp : 0 < ppow q := by unfold ppow; split <;> decide
  have hs := hN q.1.val (hS q.1 hq).2 q.1.property (hS q.1 hq).1 (ppow q) hp n
  rw [Conjectures.Bsd.SeedTests.Window.shift,logp,hs,Complex.ofReal_re]
  exact tr_color e q hn

def nWeight (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * exp (-log (n:ℝ)/2)
lemma nWeight_nonneg (n : ℕ) : 0 ≤ nWeight n :=
  mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (exp_pos _).le
def qNum (q : PPIdx) : ℕ := q.1.val ^ ppow q
lemma qPow_ne_zero (q : PPIdx) : ppow q ≠ 0 := by
  unfold ppow
  split_ifs <;> decide
lemma qNum_pos (q : PPIdx) : 0 < qNum q := pow_pos q.1.property.pos _
lemma shift_log (q : PPIdx) : log (qNum q : ℝ) = Conjectures.Bsd.SeedTests.Window.shift q := by
  simp [qNum,Nat.cast_pow,Real.log_pow,Conjectures.Bsd.SeedTests.Window.shift,logp]
lemma qWeight (q : PPIdx) : nWeight (qNum q) = Conjectures.Bsd.SeedTests.Window.weight q := by
  rw [nWeight,shift_log,show ArithmeticFunction.vonMangoldt (qNum q) = logp q.1 from
    (ArithmeticFunction.vonMangoldt_apply_pow (qPow_ne_zero q)).trans
      (ArithmeticFunction.vonMangoldt_apply_prime q.1.property)]
  rfl
lemma qNum_inj : Function.Injective qNum := by
  rintro ⟨p,a⟩ ⟨q,b⟩ h
  have hh := congrArg Nat.minFac h
  rw [qNum,qNum,p.property.pow_minFac (qPow_ne_zero (p,a)),q.property.pow_minFac (qPow_ne_zero (q,b))] at hh
  have he : p=q := Subtype.ext hh
  subst q
  cases a <;> cases b <;> simp [qNum,ppow] at h ⊢
  all_goals have hp := p.property.two_le; nlinarith

def window (d : ℝ) : Finset ℕ := Iic ⌊exp (d+1)⌋₊
def labels (S : Set Nat.Primes) (d : ℝ) : Finset ℕ :=
  (patch S d).map ⟨qNum,qNum_inj⟩
def other (S : Set Nat.Primes) (d : ℝ) := window d \ labels S d
lemma labels_sub (S : Set Nat.Primes) (d : ℝ) : labels S d ⊆ window d := by
  intro k hk
  obtain ⟨q,hq,rfl⟩ := mem_map.mp hk
  rw [patch,Set.Finite.mem_toFinset] at hq
  have h := (abs_le.mp hq.2).1
  apply mem_Iic.mpr
  apply (Nat.le_floor_iff (exp_pos _).le).mpr
  change (qNum q:ℝ) ≤ exp (d+1)
  have hp : 0 < (qNum q : ℝ) := by exact_mod_cast qNum_pos q
  rw [← exp_log hp,shift_log]
  exact exp_le_exp.mpr (by linarith)

def SmoothPart (n : ℕ) (g : ℝ → ℝ) : ℝ :=
  (∫ ξ in Set.Ioi (0:ℝ), (1 - exp (-2*ξ))⁻¹ •
    (((exp (-(ξ/2)) * g ξ : ℝ):ℂ) * H.a n ξ)).re

def Atom (n : ℕ) (g : ℝ → ℝ) (k : ℕ) : ℝ :=
  nWeight k * g (log k) * (H.a n (log k)).re

lemma action_split (n : ℕ) (d : ℝ) (g : ℝ → ℝ)
    (supp : ∀ x, d+1 < x → g x = 0)
    (hi : Integrable (fun ξ => ((exp (-(ξ/2))*g ξ:ℝ):ℂ) * H.a n ξ) primeMeasure) :
    action H n (fun ξ => exp (-(ξ/2))*g ξ) =
      SmoothPart H n g + ∑ k ∈ window d, Atom H n g k := by
  unfold action SmoothPart
  rw [integral_primeMeasure hi,Complex.add_re,tsum_eq_sum (s := window d),Complex.re_sum]
  · congr 1
    refine sum_congr rfl fun k _ => ?_
    simp only [Atom,nWeight,Complex.smul_re,smul_eq_mul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,neg_div]
    ring
  · intro k hk
    have h : exp (d+1) < k := by
      by_contra! h'
      exact hk (mem_Iic.mpr (Nat.le_floor h'))
    have hp : 0 < (k:ℝ) := (exp_pos _).trans h
    rw [← log_lt_log_iff (exp_pos _) hp,log_exp] at h
    simp [supp _ h]

def main (e : Env) (n : ℕ) (S : Set Nat.Primes) (d : ℝ) (g : ℝ → ℝ) :=
  ∑ q ∈ patch S d, Conjectures.Bsd.SeedTests.Window.weight q * g (Conjectures.Bsd.SeedTests.Window.shift q) *
    (hue e.flip q * tr n (ppAngle e.θ q))

theorem action_prime (hn : Odd n) (S : Set Nat.Primes) (d : ℝ) (g : ℝ → ℝ)
    (matchS : ∀ q ∈ patch S d, (H.a n (Conjectures.Bsd.SeedTests.Window.shift q)).re = hue e.flip q * tr n (ppAngle e.θ q))
    (supp : ∀ x, d+1 < x → g x = 0)
    (hi : Integrable (fun ξ => ((exp (-(ξ/2))*g ξ:ℝ):ℂ) * H.a n ξ) primeMeasure) :
    action H n (fun ξ => exp (-(ξ/2))*g ξ) =
      main e n S d g + (SmoothPart H n g + ∑ k ∈ other S d, Atom H n g k) := by
  have hm : ∑ k ∈ labels S d, Atom H n g k = main e n S d g := by
    rw [labels,sum_map,main]
    refine sum_congr rfl fun q hq => ?_
    change Atom H n g (qNum q) = _
    rw [Atom,qWeight,shift_log,matchS q hq]
  rw [action_split H n d g supp hi,← hm,other,← sum_sdiff (labels_sub S d) (f := Atom H n g)]
  ring

lemma atom_bound (hn : Odd n) (g : ℝ → ℝ) (k : ℕ) :
    |Atom H n g k| ≤ nWeight k * |g (log k)| * ((n:ℝ)+1) := by
  rw [Atom,abs_mul,abs_mul,abs_of_nonneg (nWeight_nonneg k)]
  exact mul_le_mul_of_nonneg_left
    ((Complex.abs_re_le_norm _).trans ((H.obeys n hn).bound _))
    (mul_nonneg (nWeight_nonneg k) (abs_nonneg _))

end FlipHarm.Conductor.ZeroSquare
end
