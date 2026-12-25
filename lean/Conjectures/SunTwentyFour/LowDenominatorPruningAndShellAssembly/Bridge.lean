import Mathlib
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Newton
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Spectral
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Assembly

noncomputable section
open Finset Polynomial
namespace SunLow

/-- A sufficient criterion for the vanishing of the sum of the weights on one
degree. The two relations have the same row and column totals but different
products of the weights along each incidence. -/
def Balanced {α β : Type} (A : Finset α) (B : Finset β) (w : α → ℂ) (v : β → ℂ) : Prop :=
  ∃ m n : ℕ, 0 < m ∧ ∃ r s : ℂ, r ≠ s ∧
    ∀ c ∈ ({r,s} : Finset ℂ), ∃ f : α → β → ℕ,
      (∀ a ∈ A, ∑ b ∈ B, f a b = m) ∧
      (∀ b ∈ B, ∑ a ∈ A, f a b = n) ∧
      (∀ a ∈ A, ∀ b ∈ B, f a b ≠ 0 → w a = c * v b)

lemma balanced_sum {α β : Type} {A : Finset α} {B : Finset β} {w : α → ℂ} {v : β → ℂ}
    (hb : Balanced A B w v) : ∑ a ∈ A, w a = 0 := by
  obtain ⟨m,n,hm,r,s,hne,h⟩ := hb
  have iden (c : ℂ) (hc : c ∈ ({r,s} : Finset ℂ)) :
      (m:ℂ) * ∑ a ∈ A, w a = c * ((n:ℂ) * ∑ b ∈ B, v b) := by
    obtain ⟨f,hrow,hcol,hw⟩ := h c hc
    calc
      _ = ∑ a ∈ A, ∑ b ∈ B, (f a b:ℂ) * w a := by
        rw [mul_sum]
        exact sum_congr rfl fun a ha => by rw [← sum_mul, ← Nat.cast_sum, hrow a ha]
      _ = ∑ a ∈ A, ∑ b ∈ B, (f a b:ℂ) * (c * v b) := by
        refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
        by_cases h0 : f a b = 0
        · simp [h0]
        rw [hw a ha b hb h0]
      _ = _ := by
        rw [sum_comm,← mul_assoc,mul_sum]
        refine sum_congr rfl fun b hb => ?_
        rw [← sum_mul, ← Nat.cast_sum,hcol b hb]
        ring
  have he := (iden r (by simp)).symm.trans (iden s (by simp))
  have hz := (mul_eq_zero.mp ((sub_mul r s _).trans (sub_eq_zero.mpr he))).resolve_left
    (sub_ne_zero.mpr hne)
  have h' := iden r (by simp)
  rw [hz,mul_zero] at h'
  exact (mul_eq_zero.mp h').resolve_left (by exact_mod_cast hm.ne')

def Polynomiality : Prop :=
  ∃ J : ℕ, ∀ (p : ℕ) [Fact p.Prime], 3 < p →
    ∀ (g : Polynomial (ZMod p)) (n : ZMod p), 3 ≤ g.natDegree → g.natDegree ≤ 4 →
      g.Separable → n ≠ 0 → ∀ z : ℂ, IsPrimitiveRoot z p →
      ∃ A T : ℕ → ℂ, A 0 = 1 ∧ (∀ d, 2^J < d → A d = 0) ∧
        (∀ d : ℕ, (d+1:ℕ) * A (d+1) =
          ∑ i ∈ range (d+1), T (i+1) * A (d-i)) ∧
        ∀ (E : Type) [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
          (d : ℕ), 0 < d → Fintype.card E = p^d →
          characterSum p (g.map (algebraMap (ZMod p) E)) (algebraMap (ZMod p) E n) z = T d

theorem spectrum_of_polynomiality (h : Polynomiality) : Spectral := by
  obtain ⟨J,h⟩ := h
  refine ⟨J,?_⟩
  intro p hq h3 g n hl hu hs hn z hz
  obtain ⟨A,T,h0,ha,hrec,ht⟩ := h p h3 g n hl hu hs hn z hz
  obtain ⟨s,hsize,he⟩ := Newton.power_sums h0 ha hrec
  refine ⟨s,hsize,?_⟩
  intro E _ _ _ _ d hd hc
  exact (ht E d hd hc).trans (he d hd)

theorem prime_of_polynomiality (h : Polynomiality) : PrimeBound :=
  prime_of_kummer (sharp (spectrum_of_polynomiality h))

end SunLow
