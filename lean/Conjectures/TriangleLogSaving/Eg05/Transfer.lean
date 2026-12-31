import Conjectures.TriangleLogSaving.Eg05.LabelFourier

open Finset OGPLongProof.High
open scoped Classical BigOperators
noncomputable section
namespace EG05.Uniform

def Transfers (C : ℕ) :=
  ∀ {M W k : ℕ} {U D : Finset ℕ}, Scale M W → C ≤ W → W^C ≤ M →
    Source M W C k U D →
    GoodPair M W (shrink W (label M k U D)) (shrink W (model M k U D))

theorem transfers : ∃ C : ℕ, 1 ≤ C ∧ Transfers C := by
  obtain ⟨d,e,t,hd,_,_,rule⟩ := score_rule
  obtain ⟨c,hc,hr⟩ := raise_rule d hd (1000*e)
  let C := c+t+1000*e
  have hc' : c ≤ C := by unfold C; omega
  refine ⟨C,hc.trans hc',?_⟩
  intro M W k U D h hw hm s
  have hwp := h.pos
  have h₀ := h.toSpan
  refine ⟨label_tame h₀ k U D,model_tame h₀ s.small k U,?_⟩
  let N := 8*M^3
  let _ : NeZero N := ⟨by have := h.mpos; unfold N; positivity⟩
  have hall (i : ℕ) (hi : i ≤ C) := (Nat.pow_le_pow_right h.pos hi).trans hm
  have ht : t ≤ W^1000 := (show t ≤ W by unfold C at hw; omega).trans (Nat.le_pow (by decide))
  have h₁ : (W^1000)^e ≤ M := by rw [←pow_mul]; exact hall _ (by unfold C; omega)
  have h₂ : (W^1000)^18 ∣ M := by
    rw [←pow_mul]
    exact (pow_dvd_pow W (show 1000*18 ≤ 500000 by decide)).trans h.multiple
  have hg := hr h₀ (show N = 8*M^3 from rfl) (hall _ hc')
    (s.range.sub h.pos s.prime hc') (err_factored h₀ s.small s.prime k)
    (fun u => (s.lower_fourier h₀ (hc.trans hc') rfl u).trans
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by exact_mod_cast h.pos) hc')))
  have hf := rule ht h₁ h₂ (show N = 8*M^3 from rfl) (err_small h₀ s.small k U)
    (by rw [Nat.cast_pow,←pow_mul]; exact hg)
  rw [Nat.cast_pow] at hf
  exact hf

variable {V : Box} {M W C k : ℕ} {U₀ U₁ U₂ U₃ D₀ D₁ D₂ D₃ : Finset ℕ}

theorem Transfers.replace (tr : Transfers C) (h : Scale M W) (hw : C ≤ W)
    (hm : W^C ≤ M) (hv : Fits V M)
    (s₀ : Source M W C k U₀ D₀) (s₁ : Source M W C k U₁ D₁)
    (s₂ : Source M W C k U₂ D₂) (s₃ : Source M W C k U₃ D₃) :
    rawSum V (model M k U₀ D₀) (model M k U₁ D₁)
      (model M k U₂ D₂) (model M k U₃ D₃) ≤
    rawSum V (label M k U₀ D₀) (label M k U₁ D₁)
      (label M k U₂ D₂) (label M k U₃ D₃) + (M:ℝ)^8 / (W:ℝ)^70 :=
  replace_raw h.toSpan hv (tr h hw hm s₀) (tr h hw hm s₁) (tr h hw hm s₂) (tr h hw hm s₃)

end EG05.Uniform
end
