import Conjectures.Goldbach.Ogp06ModelDivisor.Load.Local

noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {b₁ b₂ : ℕ → ℂ} {ν : ℕ → ℕ} {r₀ : ℝ} {I I₀ I₁ : Finset ℕ}

open DeltaTransfer (Cancellation)

open OGP.Spectrum
variable {J₀ J₁ x₀ x₁ : ℕ} {σ : Finset Mode} {Z₀ : Column}

variable {x y c t₀ t₁ : ℝ} {P₀ : Finset ℕ → Prop} {T₀ T₁ : Finset ℕ}

lemma Rising.mono_profile (hu : Rising U) (hs : PrimeSet S)
    (hd : 0 < d) (hn : 0 < n) (hdn : d ∣ n) : profile S U d ≤ profile S U n := by
  have hf := (Nat.factorization_le_iff_dvd hd.ne' hn.ne').mpr hdn
  exact prod_le_prod₀ (fun p hp => (hu.pos (hs p hp) _).le)
    (fun p hp => hu.mono p (hs p hp) (hf p))

lemma Rising.mono_prodAt (hu : Rising U) (hd : 0 < d) (hn : 0 < n) (hdn : d ∣ n) :
    prodAt U d ≤ prodAt U n :=
  (hu.mono_profile (factors_prime d) hd hn hdn).trans (hu.le_prodAt (factors_prime d) n)

lemma small_mono_dvd (hs : PrimeSet S) (hd : 0 < d) (hn : 0 < n) (hdn : d ∣ n) :
    small S d ≤ small S n := by
  have hf := (Nat.factorization_le_iff_dvd hd.ne' hn.ne').mpr hdn
  exact prod_le_prod' (fun p hp => Nat.pow_le_pow_right (hs p hp).pos (hf p))

lemma longBad_div (f : Form N k χ a) (hn : n ∈ Icc 1 H) (hd : 0 < d)
    (hdn : d ∣ n) (hg : n ∉ longBad (wt k a) C H) : d ∉ longBad (wt k a) C H := by
  obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
  have he := mem_Icc.mpr (show 1 ≤ d ∧ d ≤ H from ⟨hd,(Nat.le_of_dvd hn₁ hdn).trans hn₂⟩)
  simp only [longBad,mem_union,oversized,oversizedOuter,spikes,mem_filter,hn,he,true_and,
    not_or,not_lt] at hg ⊢
  exact ⟨⟨(Nat.cast_le.mpr (small_mono_dvd (head_primes H) hd hn₁ hdn)).trans hg.1.1,
    ((major_tame f 0).mono_profile (outer_primes H) hd hn₁ hdn).trans hg.1.2⟩,
    ((major_tame f 0).mono_prodAt hd hn₁ hdn).trans hg.2⟩

end OGP.Model
end
