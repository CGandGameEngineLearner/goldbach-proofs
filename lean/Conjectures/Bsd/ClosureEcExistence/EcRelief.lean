import Conjectures.Bsd.LfunctionRational.Part58

/-!
# Paying for bad-place losses
-/

-- Adapted from OpenAI math, Apache-2.0, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- EC/Relief blob 11b6e6e4d81ef7ec1889d47fa96ba9461365.
-- Elementary exponential proof adaptations; PC verification pending.
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Base

variable (E : Base) (w : World)

def relief : World → ℝ
  | .inf _ => 1
  | @World.fin p _ => if p ∈ E.bad then 1 else 0

def allow (t : ℝ) : ℝ := Real.exp (E.relief w * t)

def Clear (t : ℝ) (x : ℂ) : Prop := ∀ w : World, w.v x ≤ E.allow w t

structure TwoWay (t : ℝ) (x : ℂ) : Prop where
  ne : x ≠ 0
  clear : E.Clear t x
  inv_clear : E.Clear t x⁻¹

@[simp] lemma relief_inf (g) : E.relief (.inf g) = 1 := rfl

lemma relief_fin {p : Nat.Primes} (e : ℂ ≃+* Cp p) :
    E.relief (.fin e) = if p ∈ E.bad then 1 else 0 := rfl

lemma relief_fin_cases {p : Nat.Primes} (e : ℂ ≃+* Cp p) :
    (E.relief (.fin e) = 1 ∧ p ∈ E.bad) ∨
    (E.relief (.fin e) = 0 ∧ p ∉ E.bad) := by rw [relief_fin]; split <;> simp_all

lemma relief_cases :
    E.relief w = 1 ∨ (E.relief w = 0 ∧ Mist.Ultra w.v) := by
  cases w with
  | inf => exact .inl rfl
  | fin =>
    rw [relief_fin]; split
    · exact .inl rfl
    · exact .inr ⟨rfl,inferInstance⟩

lemma allow_cases (t) :
    (E.allow w t = Real.exp t ∧ E.relief w = 1) ∨
    (E.allow w t = 1 ∧ E.relief w = 0) := by
  rcases E.relief_cases w with h|⟨h,-⟩ <;> simp [allow,h]

@[simp] lemma allow_inf (g) (t) : E.allow (.inf g) t = Real.exp t := by simp [allow]

lemma allow_fin {p : Nat.Primes} (e : ℂ ≃+* Cp p) (t) :
    E.allow (.fin e) t = if p ∈ E.bad then Real.exp t else 1 := by
  simp only [allow,relief_fin]; split <;> simp

lemma allow_pos (t) : 0 < E.allow w t := Real.exp_pos _

@[simp] lemma allow_zero : E.allow w 0 = 1 := by simp [allow]

lemma allow_add (s t) : E.allow w (s+t) = E.allow w s * E.allow w t := by
  simp only [allow,mul_add,Real.exp_add]

lemma allow_mono {s t} (h : s ≤ t) : E.allow w s ≤ E.allow w t := by
  have nn : 0 ≤ E.relief w := by
    rcases E.relief_cases w with h₁|⟨h₀,_⟩
    · rw [h₁]; exact zero_le_one
    · rw [h₀]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h nn)

lemma one_le_allow {t} (h : 0 ≤ t) : 1 ≤ E.allow w t := by
  simpa only [E.allow_zero w] using E.allow_mono w h

lemma loss_le_allow {r t} (ht : 0 ≤ t) (h : r ≤ Real.exp t) : w.loss r ≤ E.allow w t := by
  cases w with
  | inf g => simpa only [World.loss_inf,allow_inf] using h
  | fin e => rw [World.loss_fin]; exact E.one_le_allow (.fin e) ht

end OAI.NumberTheory.RankCircuits.EC.Base
