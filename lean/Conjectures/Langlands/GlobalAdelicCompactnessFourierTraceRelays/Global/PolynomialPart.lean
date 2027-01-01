import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.AtTopBot.Archimedean

namespace LanglandsBCKit.GlobalInterfaces

/-! Polynomial extraction on an integral ray. Finite differences remove
nontrivial exponential modes, including polynomially weighted ones.
Frequency one must be collected into the polynomial before sampling. -/

noncomputable section
namespace LanglandsBCGlobal.Arthur

open Filter Topology Polynomial

def shift (r : ℂ) (f : ℕ → ℂ) (n : ℕ) := f (n + 1) - r * f n

inductive Modes : (ℕ → ℂ) → Prop
  | zero : Modes 0
  | step {f : ℕ → ℂ} (r : ℂ) (hr : r ≠ 1) (h : Modes (shift r f)) : Modes f

namespace Modes

variable {f g : ℕ → ℂ}

theorem diff (h : Modes f) (r : ℂ) : Modes (shift r f) := by
  induction h with
  | zero =>
    have e : shift r 0 = 0 := by ext; simp [shift]
    rw [e]
    exact zero
  | @step f s hs _ ih =>
    apply step s hs
    have e : shift s (shift r f) = shift r (shift s f) := by
      funext n
      unfold shift
      ring
    rw [e]
    exact ih

theorem add (hf : Modes f) (hg : Modes g) : Modes (f + g) := by
  induction hf generalizing g with
  | zero => simpa using hg
  | @step f s hs _ ih =>
    apply step s hs
    have e : shift s (f + g) = shift s f + shift s g := by
      funext n
      simp only [shift, Pi.add_apply]
      ring
    rw [e]
    exact ih (hg.diff s)

theorem scale (hf : Modes f) (a : ℂ) : Modes (fun n => a * f n) := by
  induction hf with
  | zero =>
    convert zero using 1
    funext n
    simp
  | @step f s hs _ ih =>
    apply step s hs
    have e : shift s (fun n => a * f n) = fun n => a * shift s f n := by
      funext n
      unfold shift
      ring
    rw [e]
    exact ih

theorem sub (hf : Modes f) (hg : Modes g) : Modes (f - g) := by
  simpa only [sub_eq_add_neg, neg_one_mul, Pi.neg_def] using hf.add (hg.scale (-1))

theorem total {I : Type*} (s : Finset I) (F : I → ℕ → ℂ) (h : ∀ i ∈ s, Modes (F i)) :
    Modes (fun n => ∑ i ∈ s, F i n) := by
  have e : (fun n => ∑ i ∈ s, F i n) = ∑ i ∈ s, F i := by funext n; rw [Finset.sum_apply]
  rw [e]
  exact Finset.sum_induction F Modes (fun _ _ => add) zero h

theorem lead (p : ℂ[X]) : (p.comp (X + C 1)).leadingCoeff = p.leadingCoeff := by
  rw [leadingCoeff_comp (by simp), leadingCoeff_X_add_C, one_pow, mul_one]

theorem weighted (r : ℂ) (hr : r ≠ 1) (p : ℂ[X]) :
    Modes (fun n => p.eval (n : ℂ) * r ^ n) := by
  induction p using (InvImage.wf Polynomial.degree wellFounded_lt).induction with
  | h p ih =>
    by_cases hp : p = 0
    · subst p
      convert zero using 1
      funext n
      simp
    have hq : p.comp (X + C 1) ≠ 0 := leadingCoeff_ne_zero.mp
      (by rw [lead]; exact leadingCoeff_ne_zero.mpr hp)
    have hd : (p.comp (X + C 1)).degree = p.degree := by
      rw [degree_eq_natDegree hq, degree_eq_natDegree hp, natDegree_comp, natDegree_X_add_C,
        mul_one]
    have hl := degree_sub_lt_left hd hq (lead p)
    rw [hd] at hl
    apply step r hr
    convert (ih _ hl).scale r using 1
    funext n
    simp only [shift, Nat.cast_add, Nat.cast_one, pow_succ, eval_sub, eval_comp, eval_add,
      eval_X, eval_C]
    ring

theorem single (a r : ℂ) (hr : r ≠ 1) : Modes (fun n => a * r ^ n) := by
  simpa using weighted r hr (C a)

theorem polynomialVanishes {p : ℂ[X]}
    (h : Tendsto (fun n : ℕ => p.eval (n : ℂ)) atTop (𝓝 0)) : p = 0 := by
  rcases le_or_gt p.degree 0 with h₀ | h₁
  · have hp := eq_C_of_degree_le_zero h₀
    have ht : Tendsto (fun n : ℕ => p.eval (n : ℂ)) atTop (𝓝 (p.coeff 0)) := by
      generalize p.coeff 0 = c at hp ⊢
      rw [hp]
      simp
    rw [hp, tendsto_nhds_unique ht h, map_zero]
  · have hi := p.tendsto_norm_atTop h₁ (l := (atTop : Filter ℕ)) (z := fun n => (n : ℂ))
      (by simpa only [Complex.norm_natCast] using
        (tendsto_natCast_atTop_atTop (R := ℝ)))
    obtain ⟨n, hgt, hlt⟩ := ((hi.eventually (eventually_gt_atTop 1)).and
      (h.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1)))).exists
    exact (lt_asymm hgt hlt).elim

theorem eliminates (hf : Modes f) (p : ℂ[X])
    (h : Tendsto (fun n : ℕ => p.eval (n : ℂ) + f n) atTop (𝓝 0)) : p = 0 := by
  induction hf generalizing p with
  | zero => exact polynomialVanishes (by simpa using h)
  | @step f r hr _ ih =>
    let q := p.comp (X + C 1) - C r * p
    have hq : q = 0 := by
      apply ih
      have ht := (h.comp (tendsto_add_atTop_nat 1)).sub (h.const_mul r)
      rw [mul_zero, sub_zero] at ht
      apply ht.congr'
      filter_upwards with n
      simp only [Function.comp_apply, shift, q, Nat.cast_add, Nat.cast_one, eval_sub,
        eval_comp, eval_add, eval_X, eval_C, eval_mul]
      ring
    have he := congrArg Polynomial.leadingCoeff (sub_eq_zero.mp hq)
    rw [lead, leadingCoeff_mul, leadingCoeff_C] at he
    by_contra hp
    exact hr (mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hp) (he.symm.trans (one_mul _).symm))

end Modes

def Asymptotic (F : ℕ → ℂ) (p : ℂ[X]) : Prop :=
  ∃ f, Modes f ∧ Tendsto (fun n : ℕ => F n - (p.eval (n : ℂ) + f n)) atTop (𝓝 0)

namespace Asymptotic

variable {F G : ℕ → ℂ} {p q : ℂ[X]}

theorem exactExpansion {f : ℕ → ℂ} (hf : Modes f)
    (h : ∀ᶠ n in atTop, F n = p.eval (n : ℂ) + f n) : Asymptotic F p := by
  refine ⟨f, hf, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [h] with n hn
  rw [hn, sub_self]

theorem comparison (hp : Asymptotic F p) (hq : Asymptotic G q)
    (h : Tendsto (fun n => F n - G n) atTop (𝓝 0)) : p = q := by
  obtain ⟨f, hf, h₁⟩ := hp
  obtain ⟨g, hg, h₂⟩ := hq
  apply sub_eq_zero.mp
  apply (hf.sub hg).eliminates
  have ht := (h.sub h₁).add h₂
  rw [sub_zero, add_zero] at ht
  apply ht.congr'
  filter_upwards with n
  simp only [eval_sub, Pi.sub_apply]
  ring

theorem unique (hp : Asymptotic F p) (hq : Asymptotic F q) : p = q :=
  hp.comparison hq (by simp)

end Asymptotic
end LanglandsBCGlobal.Arthur
end

end LanglandsBCKit.GlobalInterfaces
