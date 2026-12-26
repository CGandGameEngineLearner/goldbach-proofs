import Conjectures.Goldbach.Ogp06ModelDivisor.Discard.Rare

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

def liftTerm (A : ℕ → ℕ → ℝ) (T : Finset ℕ) (p j : ℕ) :=
  if p ∈ T ∧ j ≠ 0 then (1/10000:ℝ)*A p (j-1) else 0

def lifted (A : ℕ → ℕ → ℝ) (T : Finset ℕ) (p j : ℕ) :=
  liftTerm A T p j + A p j

lemma Under.lift_nn (ha : Under A U) (T : Finset ℕ) (hp : p.Prime) (j : ℕ) :
    0 ≤ liftTerm A T p j := by
  rw [liftTerm]
  split
  · exact mul_nonneg (by norm_num) (ha.nn p hp _)
  exact le_rfl

lemma Under.lifted_le (ha : Under A U) (hu : Rising U) (T : Finset ℕ) :
    Under (lifted A T) (pad U 1) := by
  refine ⟨fun p hp => by simp [lifted,liftTerm,ha.one p hp],
    fun p hp j => add_nonneg (ha.lift_nn _ hp _) (ha.nn p hp _),fun p hp j => ?_⟩
  rw [lifted,liftTerm,pad]
  split
  next h =>
    have ht : (1:ℝ) ≤ j := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h.2)
    have he := ((mul_le_of_le_one_left (ha.nn p hp (j-1)) (show (1/10000:ℝ)≤1 by norm_num)).trans
      (ha.le p hp _)).trans (hu.mono p hp (Nat.sub_le j 1))
    refine (add_le_add he (ha.le p hp j)).trans ?_
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right (by simp only [poly,pow_one];linarith) (hu.pos hp _).le
  rw [zero_add]
  exact (ha.le p hp j).trans (le_mul_of_one_le_left (hu.pos hp _).le (poly_ge _ _ _))

lemma lift_excess (ha : Under A U) (hs : PrimeSet S) (ht : T ⊆ S) :
    excess (lifted A T) S = excess A S + 1/10000*Pairs.mass T := by
  have hf : S.filter (fun p => p ∈ T) = T := by
    ext p;exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨ht h,h⟩⟩
  conv_rhs => rhs;rhs;rw [← hf,Pairs.mass,sum_filter]
  rw [excess,excess,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  by_cases h : p ∈ T <;> simp [lifted,liftTerm,h,ha.one p (hs p hp)] <;> ring

lemma prodAt_div (ha : Under A U) (hp : p ∈ n.primeFactors) :
    prodAt A (n/p) =
      A p (n.factorization p-1) * ∏ q ∈ n.primeFactors \ {p}, A q (n.factorization q) := by
  obtain ⟨hp',hd,hn⟩ := Nat.mem_primeFactors.mp hp
  have ht := Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) hn
  rw [prodAt_eq ha.one (factors_prime n) ht,profile,← prod_sdiff
    (singleton_subset_iff.mpr hp),prod_singleton,mul_comm]
  congr 1
  · rw [Nat.factorization_div hd,Finsupp.tsub_apply,hp'.factorization_self]
  refine prod_congr rfl fun q hq => ?_
  have hne : p ≠ q := (show q ≠ p from by simpa using (mem_sdiff.mp hq).2).symm
  rw [Nat.factorization_div hd,Finsupp.tsub_apply,hp'.factorization,Finsupp.single_eq_of_ne
    hne.symm,Nat.sub_zero]

end OGP.Model
end
