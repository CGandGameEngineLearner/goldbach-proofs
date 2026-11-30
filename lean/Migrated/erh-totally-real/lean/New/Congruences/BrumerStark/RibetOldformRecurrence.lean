import New.BrumerStark.OrdinaryCuspFamily
import New.BrumerStark.HilbertHeckeLevelOperators

/-! # Fourier recurrences of the actual ordinary T2 points

The T2 definition gives the eigenvalue equations on each analytic chart.
Fourier uniqueness reads these equations at every nonzero integral ideal.
-/

noncomputable section
namespace New.BrumerStark.OrdinaryFamily

open NumberField FractionalIdeal
open scoped Classical NumberField nonZeroDivisors

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "Idl" => Ideal (𝓞 F)
local notation "FI" => FractionalIdeal (𝓞 F)⁰ F
local notation "D" => FractionalIdeal.dual ℤ ℚ (1 : FI)
local notation "σ" => realEmb F
local notation "Form" => Submodule (𝓞 F) (EmbSpace (realEmb F)) → EmbSpace (realEmb F) → ℂ

private theorem coeff_of_chart_eigen {N : Idl} {k : ℤ} {ψ : Idl → ℂ}
    {Φ Ψ : Form} {c c₀ e e₀ : FI → ℂ} (hΦ : IsLevelForm σ N D k ψ Φ c c₀)
    (hΨ : IsLevelForm σ N D k ψ Ψ e e₀) {lam : ℂ}
    (eig : ∀ (A : FIˣ) z, z ∈ hilbertTube _ →
      Ψ (chartLattice σ A.val 1 z) (oneVec σ) = lam * Φ (chartLattice σ A.val 1 z) (oneVec σ))
    (q : Idl) [q.IsMaximal] [Finite (𝓞 F ⧸ q)] (hq : q ≠ 0) {m : Idl} (hm : m ≠ 0) :
    e m = lam * c m := by
  have scaled : IsLevelForm σ N D k ψ Ψ (fun a ↦ lam * c a) (fun a ↦ lam * c₀ a) := by
    refine ⟨hΨ.congr,hΨ.homog,hΨ.ideal_homog,?_⟩
    intro a ha
    have h := ((hΦ.expansion a ha).const_mul lam).congr_coeff
      (b := stdCoeff σ D (fun t ↦ lam * c t) (fun t ↦ lam * c₀ t) a) fun ξ ↦ by
        simp only [stdCoeff]
        split_ifs <;> simp
    intro z hz
    change HasSum _ (Ψ (chartLattice σ a 1 z) (oneVec σ))
    rw [show Ψ (chartLattice σ a 1 z) (oneVec σ) = lam * Φ (chartLattice σ a 1 z) (oneVec σ)
      from eig (Units.mk0 a ha) z hz]
    exact h z hz
  exact hΨ.coeff_unique σ q hq (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
    (fun _ hb ↦ mem_dual_mul_inv_iff F hb) scaled hm

variable {K : Type*} [NormedField K] {ι : K →+* ℂ} {p k : ℕ}
  {N : Ideal (𝓞 F)} {ψ : Ideal (𝓞 F) → ℂ} {a : Ideal (𝓞 F) → K}

/-- The ordinary U operator shifts every nonzero Fourier index by its prime,
including indices already divisible by the prime. -/
theorem stabilizedPoint.coeff_at_ordinary (h : stabilizedPoint ι p k N ψ a)
    {q m : Idl} (hq : q ∈ above F p) (hm : m ≠ 0) : a (q * m) = a q * a m := by
  obtain ⟨_,_,Φ,⟨_,c,hc,ha⟩,_,up⟩ := h
  obtain ⟨hd,_,eig⟩ := up q hq
  have pr : Prime q := UniqueFactorizationMonoid.prime_of_normalized_factor q (Multiset.mem_toFinset.mp hq)
  have : q.IsMaximal := ((Ideal.prime_iff_isPrime pr.ne_zero).mp pr).isMaximal pr.ne_zero
  have : Finite (𝓞 F ⧸ q) := q.finiteQuotientOfFreeOfNeBot pr.ne_zero
  have hN : Nat.card (𝓞 F ⧸ q) = q.absNorm := by rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rw [← hN] at eig
  have eq := coeff_of_chart_eigen hc
    (hc.heckeU σ q pr.ne_zero (Ideal.le_of_dvd hd) (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
      (fun _ hb ↦ mem_dual_mul_inv_iff F hb)) eig q pr.ne_zero hm
  change c ((q : FI) * (m : FI)) = ι (a q) * c m at eq
  rw [← coeIdeal_mul, ha _ (mul_ne_zero pr.ne_zero hm), ha _ hm, ← map_mul] at eq
  exact ι.injective eq

/-- The good T operator satisfies the prime recurrence on the normalized
coefficients of the marked form. Its second term occurs exactly when q divides m. -/
theorem stabilizedPoint.coeff_at_good (h : stabilizedPoint ι p k N ψ a) (hk : 0 < k)
    {q m : Idl} (pr : Prime q) (hd : ¬q ∣ N) (hm : m ≠ 0) :
    ι (a (q * m)) + ψ q * (q.absNorm : ℂ) ^ (k - 1) *
      (if h : q ∣ m then ι (a h.choose) else 0) = ι (a q) * ι (a m) := by
  classical
  obtain ⟨_,_,Φ,⟨_,c,hc,ha⟩,good,_⟩ := h
  have eig := good q pr hd
  have hmax : q.IsMaximal := ((Ideal.prime_iff_isPrime pr.ne_zero).mp pr).isMaximal pr.ne_zero
  have : Finite (𝓞 F ⧸ q) := q.finiteQuotientOfFreeOfNeBot pr.ne_zero
  have hN : Nat.card (𝓞 F ⧸ q) = q.absNorm := by rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hqn : q ⊔ N = ⊤ := by
    by_contra hn
    exact hd (Ideal.dvd_iff_le.mpr (le_sup_right.trans_eq (hmax.eq_of_le hn le_sup_left).symm))
  rw [← hN] at eig
  have eq := coeff_of_chart_eigen hc
    (hc.heckeT σ q pr.ne_zero hqn (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
      (fun _ hb ↦ mem_dual_mul_inv_iff F hb)) eig q pr.ne_zero hm
  change c ((q : FI) * (m : FI)) + (ψ q * (q.absNorm : ℂ)^k) * (Nat.card (𝓞 F ⧸ q) : ℂ)⁻¹ *
    (if (m : FI) ≤ (q : FI) then c ((m : FI) * (q : FI)⁻¹) else 0) = ι (a q) * c m at eq
  have nq : (q.absNorm : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp pr.ne_zero)
  have poweq : (q.absNorm : ℂ)^k * (q.absNorm : ℂ)⁻¹ = (q.absNorm : ℂ)^(k-1) := by
    nth_rw 1 [← Nat.sub_add_cancel hk]
    rw [pow_succ, mul_inv_cancel_right₀ nq]
  rw [hN, mul_assoc (ψ q) _ _, poweq, ← coeIdeal_mul, ha _ (mul_ne_zero pr.ne_zero hm), ha _ hm] at eq
  by_cases div : q ∣ m
  · have le := (coeIdeal_le_coeIdeal F).mpr (Ideal.le_of_dvd div)
    have en : div.choose ≠ 0 := fun z ↦ hm (by rw [div.choose_spec, z, mul_zero])
    have quotient : (m : FI) * (q : FI)⁻¹ = (div.choose : FI) := by
      nth_rw 1 [div.choose_spec]
      rw [coeIdeal_mul, mul_comm, inv_mul_cancel_left₀ (coeIdeal_ne_zero.mpr pr.ne_zero)]
    simpa [le, quotient, ha _ en, div] using eq
  · have le : ¬(m : FI) ≤ (q : FI) := fun h ↦ div (Ideal.dvd_iff_le.mpr ((coeIdeal_le_coeIdeal F).mp h))
    simpa [le, div] using eq

end New.BrumerStark.OrdinaryFamily
