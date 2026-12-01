import Lib.Cyclotomic.Kolyvagin.DerivativeCocycles
import New.Congruences.BrumerStark.HilbertInertiaPolynomial

/-! # Regular inertia in an ordinary Hilbert representation

Every finite-index subgroup contains local inertia with a positive power of a
prescribed prime-to-p cyclotomic value. This remains true above a ramified
prime of the totally real base. -/

namespace ERH.DKRibet

open New NumberField Matrix

variable {F : Type} [Field F] [NumberField F] [Algebra F Ω] {p : ℕ} [Fact p.Prime]

/-- In any finite-index subgroup of the absolute Galois group of a number field,
the p-adic cyclotomic character on inertia contains a positive integral power
of every positive rational integer prime to p. -/
theorem exists_inertia_cyclotomic_power {A : ClosurePlace} (hA : A (p : Ω) < 1)
    (J : Subgroup Gal(Ω/F)) [J.FiniteIndex] {a : ℕ} (ha : p.Coprime a) :
    ∃ (g : Gal(Ω/F)) (e : ℕ), 0 < e ∧ g ∈ J ∧ g ∈ inertiaGroup Gal(Ω/F) A ∧
      ((cyclotomicChar Ω p g : ℤ_[p]ˣ) : ℤ_[p]) = (a : ℤ_[p]) ^ e := by
  obtain ⟨γ, hγ, hcyc⟩ := New.OddPart.exists_inertia_cyclotomicChar_eq hA ha
  let emb := IsScalarTower.toAlgHom ℚ F Ω
  let orbit (m : ℕ) := (γ ^ m).toAlgHom.comp emb
  have period : ∃ d > 0, ∀ x : F, (γ ^ d) (algebraMap F Ω x) = algebraMap F Ω x := by
    have repeatAt (i j : ℕ) (hij : i < j) (h : orbit i = orbit j) :
        ∀ x : F, (γ ^ (j-i)) (algebraMap F Ω x) = algebraMap F Ω x := by
      intro x
      apply (γ ^ i).injective
      rw [← AlgEquiv.mul_apply, ← pow_add, show i + (j - i) = j by omega]
      exact (congrArg (fun f : F →ₐ[ℚ] Ω ↦ f x) h).symm
    obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite orbit
    rcases hij.lt_or_gt with lt | gt
    · exact ⟨j-i, by omega, repeatAt i j lt h⟩
    · exact ⟨i-j, by omega, repeatAt j i gt h.symm⟩
  obtain ⟨d, hd, fix⟩ := period
  let g : Gal(Ω/F) := { (γ ^ d : Gal(Ω/ℚ)).toRingEquiv with commutes' := fix }
  have hg : g ∈ inertiaGroup Gal(Ω/F) A := by
    have h := (inertiaGroup Gal(Ω/ℚ) A).pow_mem hγ d
    exact ⟨mem_decompGroup_iff.2 (mem_decompGroup_iff.1 h.1), h.2⟩
  have hc : cyclotomicChar Ω p g = cyclotomicChar Ω p (γ ^ d) :=
    cyclotomicChar_eq_of_equivariant p (j := RingHom.id Ω) (fun _ ↦ rfl)
  refine ⟨g ^ J.normalCore.index, d * J.normalCore.index, Nat.mul_pos hd J.normalCore.index_pos,
    J.normalCore_le (J.normalCore.pow_index_mem g), (inertiaGroup Gal(Ω/F) A).pow_mem hg _, ?_⟩
  rw [map_pow, Units.val_pow_eq_pow_val, hc, map_pow, Units.val_pow_eq_pow_val, hcyc, pow_mul]

/-- A positive cyclotomic weight on the indicated inertia subgroup gives
a nontrivial determinant inside every such finite-index subgroup. No ordinary
filtration or global irreducibility is needed to find the element. -/
theorem exists_nontrivial_inertial_determinant {d : ℕ} (hd : d ≠ 0)
    (ρ : Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p))
    {v : FinPlace F} (hv : p ∣ v.q) {A : ClosurePlace} (hA : IsPlaceOver A v)
    (J : Subgroup Gal(Ω/F)) [J.FiniteIndex]
    (det : ∀ s ∈ J, s ∈ inertiaGroup Gal(Ω/F) A →
      (ρ s).val.det = (cyclotomicCharIn (PadicAlgCl p) Ω p s : PadicAlgCl p)^d) :
    ∃ s ∈ J, s ∈ inertiaGroup Gal(Ω/F) A ∧ (ρ s).val.det ≠ 1 := by
  obtain ⟨r, _, _, hr, hrprime, he⟩ := v.asIdeal.exists_prime_and_absNorm_eq_pow
  have hp := (Fact.out : p.Prime)
  change p ∣ v.asIdeal.absNorm at hv
  have epr : p = r := (Nat.prime_dvd_prime_iff_eq hp hrprime).1 (hp.dvd_of_dvd_pow (he ▸ hv))
  subst r
  obtain ⟨s,e,hepos,hJ,hI,hcyc⟩ := exists_inertia_cyclotomic_power
    (hA.valuation_natCast_lt_one_iff.mpr hr) J (show p.Coprime (p+1) by simp)
  have val : (cyclotomicCharIn (PadicAlgCl p) Ω p s : PadicAlgCl p) = ((p+1 : ℕ) : PadicAlgCl p)^e := by
    change algebraMap ℤ_[p] (PadicAlgCl p) ((cyclotomicChar Ω p s : ℤ_[p]ˣ) : ℤ_[p]) = _
    rw [hcyc,map_pow,map_natCast]
  refine ⟨s,hJ,hI,?_⟩
  rw [det s hJ hI,val,← pow_mul]
  exact_mod_cast (one_lt_pow₀ (show 1 < p+1 by have := hp.pos; omega) (mul_ne_zero hepos.ne' hd)).ne'

private theorem conj_det {K : Type*} [Field K] (M S : GL (Fin 2) K) :
    (M⁻¹ * S * M).val.det = S.val.det := by
  change ((GeneralLinearGroup.det (M⁻¹ * S * M) : Kˣ) : K) = _
  simp [map_mul, mul_comm]

private theorem conj_trace {K : Type*} [Field K] (M S : GL (Fin 2) K) :
    (M⁻¹ * S * M).val.trace = S.val.trace := Matrix.trace_units_conj' M _

/-- Ordinary inertia at a p-place contains an element with distinct roots inside
every finite-index subgroup on which the nebentype is trivial. -/
theorem exists_regular_ordinary_inertia {k : ℕ} (hk : 1 < k) {bad : Finset (FinPlace F)}
    {ψ : Gal(Ω/F) →* (PadicAlgCl p)ˣ} {a : FinPlace F → PadicAlgCl p}
    {ρ : Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p)}
    (attached : IsOrdinaryHilbertRepresentation F p k bad ψ a ρ)
    {v : FinPlace F} (hv : p ∣ v.q) {A : ClosurePlace} (hA : IsPlaceOver A v)
    (J : Subgroup Gal(Ω/F)) [J.FiniteIndex] (hψ : ∀ s ∈ J, ψ s = 1) :
    ∃ s ∈ J, s ∈ inertiaGroup Gal(Ω/F) A ∧ (ρ s).val.trace ^ 2 ≠ 4 * (ρ s).val.det := by
  obtain ⟨_,_,_,hdet,_,localOrd⟩ := attached
  obtain ⟨s,hJ,hI,hne⟩ := exists_nontrivial_inertial_determinant (by omega : k-1 ≠ 0)
    ρ hv hA J (fun g hg _ ↦ by
      rw [hdet,MonoidHom.mul_apply,MonoidHom.pow_apply,hψ g hg,one_mul,Units.val_pow_eq_pow_val])
  obtain ⟨η, M, _, inert, _, tri⟩ := localOrd v hv A hA
  have ηone := inert ⟨s, hI.1⟩ hI
  have t := tri ⟨s, hI.1⟩
  let S := M⁻¹ * ρ s * M
  have ht : S.val 1 0 = 0 := t.1
  have ho : S.val 1 1 = 1 := by simpa only [ηone, Units.val_one] using t.2.2
  refine ⟨s, hJ, hI, fun heq ↦ hne ?_⟩
  rw [← conj_trace M, ← conj_det M] at heq
  change S.val.trace ^ 2 = 4 * S.val.det at heq
  rw [Matrix.trace_fin_two, Matrix.det_fin_two, ht, ho, mul_one, mul_zero, sub_zero] at heq
  have hs : (S.val 0 0 - 1)^2 = 0 := by linear_combination heq
  have h00 := sub_eq_zero.1 (eq_zero_of_pow_eq_zero hs)
  rw [← conj_det M]
  change S.val.det = 1
  rw [Matrix.det_fin_two, ht, ho, h00]
  ring

end ERH.DKRibet
