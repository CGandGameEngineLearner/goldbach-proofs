import Conjectures.Goldbach.Ogp06ModelDivisor.Waves.Step

noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

variable {i l : ℤ} {r : ℕ} {ψ : DirichletCharacter ℂ r}

variable {a₁ a₂ : Mode} {F G : Mode → ℂ} {s : Finset Mode}

def recovered (F : Mode → ℂ) (s : Finset Mode) (U T : ℝ) (a : Mode) :=
  ∑ p ∈ energyBand U T, (dust T p:ℂ) * synth s F T p * a.val T p

lemma sum_recover (F : Mode → ℂ) (s : Finset Mode) (U T : ℝ) (a : Mode) :
    recovered F s U T a = ∑ b ∈ s, F b * gram U T a b := by
  simp only [recovered,synth,gram,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma Screen.known (h : Screen H U T R D) (hs : ∀ a ∈ s, a.InBox H T R)
    (hg : Sep s) (F : Mode → ℂ) (ha : a₁ ∈ s) :
    ‖F a₁ - recovered F s U T a₁‖ ≤ mass1 s F * log H ^ (-D) := by
  have he : F a₁ = ∑ b ∈ s, F b * if a₁=b then (1:ℂ) else 0 := by simp [mul_ite,ha]
  rw [norm_sub_rev,sum_recover,he,← sum_sub_distrib,mass1,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_)
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (h.gram_err hs hg ha hb) (norm_nonneg _)

lemma Screen.restore (h : Screen H U T R D) (hs : ∀ a ∈ s, a.InBox H T R)
    (hg : Sep s) (ha : a₁.InBox H T R) (he : 0 ≤ E)
    (hf : ∀ b ∈ s, a₁.same b → F a₁ = F b)
    (hc : E < ‖F a₁‖ → ∃ b ∈ s, a₁.same b) :
    ‖F a₁ - recovered F s U T a₁‖ ≤ E + mass1 s F * log H ^ (-D) := by
  by_cases ht : ∃ b ∈ s, a₁.same b
  · obtain ⟨b,hb,h₁⟩ := ht
    have hx : recovered F s U T a₁ = recovered F s U T b :=
      sum_congr rfl fun p hp => by rw [h₁.value (h.rough ha hp) (h.rough (hs _ hb) hp)]
    rw [hx,hf _ hb h₁]
    exact (h.known hs hg F hb).trans (le_add_of_nonneg_left he)
  have hn : ‖F a₁‖ ≤ E := le_of_not_gt fun hh => ht (hc hh)
  refine (norm_sub_le _ _).trans (add_le_add hn ?_)
  rw [sum_recover,mass1,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h.off ha (hs _ hb) (fun e => ht ⟨b,hb,e⟩)) (norm_nonneg _)

end OGP.Spectrum
end
