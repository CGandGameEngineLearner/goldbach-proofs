import Mathlib
import Conjectures.Bsd.ClosureHwDiagBlemishTaxFactor
import Conjectures.Bsd.ClosureHwSpanNoBadPair

open OAI.NumberTheory.RankCircuits.Assembly Real

theorem Conjectures.Bsd.ClosureHwSpanRecipeFactor : ((∀ {I E : Type} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) = (2 * (L.ret.k : ℝ) + 1) * Conjectures.Bsd.SeedTests.Window.logp L.ret.p ∧ 3 / 2 ≤ (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) ∧ Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) = (L.ret.p.val : ℝ) ^ L.ret.k * Real.sqrt (L.ret.p.val : ℝ)) ∧ (∀ (d : OAI.NumberTheory.RankCircuits.Assembly.Recipe), ∃ j : ℕ, 5 ≤ j ∧ d.η = (2 * (j : ℝ))⁻¹ ∧ Real.log ((d.N : ℝ) / d.η) = Real.log (d.N : ℝ) + Real.log (2 * (j : ℝ)) ∧ 0 ≤ Real.log ((d.N : ℝ) / d.η) ∧ 1 / 32 ≤ ((Real.log 20 + Real.log ((d.N : ℝ) / d.η)) / (32 * Real.log 20)) ∧ ((Real.log 20 + Real.log ((d.N : ℝ) / d.η)) / (32 * Real.log 20)) = (1 + Real.log ((d.N : ℝ) / d.η) / Real.log 20) / 32 ∧ (d.rank = false → d.N = 1 ∧ d.fee = 1) ∧ (d.rank = true → d.fee = d.η ^ 2 ∧ d.fee ≤ 1 / 100)) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) ≤ Real.log ((L.d.N : ℝ) / L.d.η) → Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) ≤ Real.sqrt ((L.d.N : ℝ) / L.d.η) ∧ (Real.log 20 + (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap)) / (32 * Real.log 20) ≤ ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20))) ∧ (Real.log ((L.d.N : ℝ) / L.d.η) ≤ (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) → Real.sqrt ((L.d.N : ℝ) / L.d.η) ≤ Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) ∧ ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) ≤ (Real.log 20 + (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap)) / (32 * Real.log 20)) ∧ ∀ (C δ : ℝ), 0 < C → 0 < δ → δ < 2 → ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) ≤ Real.log ((L.d.N : ℝ) / L.d.η) → 2 * C + 2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ) ≤ 2 * C + 2 * C * Real.sqrt ((L.d.N : ℝ) / L.d.η) / Real.log (2 / δ)) ∧ (Real.log ((L.d.N : ℝ) / L.d.η) ≤ (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) → (2 * C + 2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ)) * ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) ≤ (2 * C + 2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ)) * ((Real.log 20 + (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap)) / (32 * Real.log 20))))) := by
  have l20 := log_pos (by norm_num : (1:ℝ) < 20)
  refine ⟨?_,?_,?_⟩
  · intro I E L
    let p : ℝ := L.ret.p.val
    let k := L.ret.k
    have pp : 2 ≤ p := by unfold p;exact_mod_cast L.ret.p.property.two_le
    have hk : 1 ≤ (k:ℝ) := by exact_mod_cast L.ret.hk
    have l := log_le_log (by norm_num : (0:ℝ) < 2) pp
    have h : 1/2 ≤ log p := by linarith [log_two_gt_d9]
    change log p + 2*k*log p = (2*k+1)*log p ∧
      3/2 ≤ log p + 2*k*log p ∧ exp ((log p + 2*k*log p)/2) = p^k*√p
    refine ⟨by ring,by nlinarith,?_⟩
    rw [show (log p+2*k*log p)/2=k*log p+log p/2 by ring,exp_add,exp_nat_mul,
      exp_half,exp_log (by linarith)]
  · intro d
    obtain ⟨j,e⟩ := d.integer
    have pos := d.jitter
    have small := d.small
    have u : 0 < 2*(j:ℝ) := inv_pos.mp (e ▸ pos)
    have big : 5 ≤ j := by
      have q : (2*(j:ℝ))⁻¹ ≤ 1/10 := e ▸ small
      rw [inv_eq_one_div,div_le_div_iff₀ u (by norm_num)] at q
      exact_mod_cast (show (5:ℝ) ≤ j by linarith)
    have n := d.casts
    have t := log_nonneg ((one_le_div pos).mpr (by linarith : d.η ≤ d.N))
    refine ⟨j,big,e,?_,t,?_,?_,?_,?_⟩
    · rw [e,div_inv_eq_mul,log_mul (by linarith) u.ne']
    · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    · field_simp
    · intro z
      exact ⟨d.test z,by simp [Recipe.fee,z]⟩
    intro z
    simp only [Recipe.fee,z,ite_true,true_and]
    nlinarith
  intro I E _ _ L
  let a := Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap
  let b := (L.d.N:ℝ)/L.d.η
  have bp : 0 < b := div_pos (by linarith [L.d.casts]) L.d.jitter
  have e : √b = exp (log b/2) := by rw [exp_half,exp_log bp]
  have f (x y : ℝ) (h : x ≤ y) : exp (x/2) ≤ exp (y/2) ∧
      (log 20+x)/(32*log 20) ≤ (log 20+y)/(32*log 20) := by
    constructor <;> gcongr
  change (a ≤ log b → exp (a/2) ≤ √b ∧ _) ∧ (log b ≤ a → √b ≤ exp (a/2) ∧ _) ∧ _
  rw [e]
  refine ⟨f _ _,f _ _,?_⟩
  intro C δ hC p t
  have lp := log_pos ((one_lt_div p).mpr t)
  constructor
  · intro h
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (f a (log b) h).1 (by positivity)) lp.le)
  intro h
  exact mul_le_mul_of_nonneg_left (f (log b) a h).2 (by positivity)
