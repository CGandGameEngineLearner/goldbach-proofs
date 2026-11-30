import Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations
import Lib.ClassField.Global.Chebotarev

/-! # The coefficient field and determinant of an ordinary Hilbert attachment

Dasgupta–Kakde §9.1 works in one finite extension of the local coefficient field.
The lattice for a compact group gives this finiteness even in the original matrix
basis. The constant term at good arithmetic Frobenii determines the determinant on
the whole absolute Galois group.
-/

open New Matrix NumberField IntermediateField Polynomial

namespace ERH.DKRibet

/-- All matrices of a continuous representation of a compact group over the algebraic
closure of the local field have entries in one finite extension, in the given basis. -/
theorem exists_finite_coefficient_field {p : ℕ} [Fact p.Prime] {G n : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Fintype n] [DecidableEq n] {ρ : G →* GL n (PadicAlgCl p)} (hρ : Continuous ρ) :
    ∃ E : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] E ∧
      ∀ g i j, (ρ g).val i j ∈ E := by
  classical
  let _ : ThePrime p := ⟨⟩
  obtain ⟨O, u, P, hP⟩ := (eventually_exists_isLatticeIn hρ).exists
  obtain ⟨K, hK⟩ := CoeffRing.exists_mem_iff O
  let entries (M : Matrix n n (PadicAlgCl p)) :=
    Finset.univ.image fun ij : n × n ↦ M ij.1 ij.2
  let S := entries P.val ∪ entries (P⁻¹).val
  let L := adjoin ℚ_[p] (S : Set (PadicAlgCl p))
  let E := K.toIntermediateField ⊔ L
  have : FiniteDimensional ℚ_[p] L := finiteDimensional_adjoin fun x _ ↦
    Algebra.IsIntegral.isIntegral x
  refine ⟨E, finiteDimensional_sup _ _, fun g ↦ ?_⟩
  have hS {x} (hx : x ∈ S) : x ∈ E :=
    (show L ≤ E from le_sup_right) (subset_adjoin _ _ hx)
  have entry_mem (M : Matrix n n (PadicAlgCl p)) (i j) : M i j ∈ entries M :=
    Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
  have mul_mem' {A B : Matrix n n (PadicAlgCl p)}
      (hA : ∀ i j, A i j ∈ E) (hB : ∀ i j, B i j ∈ E) : ∀ i j, (A * B) i j ∈ E :=
    fun i j ↦ E.sum_mem fun k _ ↦ E.mul_mem (hA i k) (hB k j)
  have hconj : (ρ g).val = P.val * ((u g).map O.val.val) * (P⁻¹).val := by
    rw [← hP]
    simp [Units.val_mul, mul_assoc]
  rw [hconj]
  apply mul_mem' (mul_mem' (fun i j ↦ hS (Finset.mem_union_left _ (entry_mem _ i j))) ?_)
    (fun i j ↦ hS (Finset.mem_union_right _ (entry_mem _ i j)))
  exact fun i j ↦ (show K.toIntermediateField ≤ E from le_sup_left)
    (((hK _).mp ((u g) i j).property).2)

/-- For a two-dimensional representation, the good arithmetic Frobenius polynomials
of Dasgupta–Kakde §9.1(2) give the global determinant and the good Hecke traces. -/
theorem determinant_and_trace_of_good_charpoly {F : Type} [Field F] [NumberField F]
    [Algebra F Ω] {p : ℕ} [Fact p.Prime] {bad : Finset (FinPlace F)}
    {ρ : Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p)} (hρ : Continuous ρ)
    {χ : Gal(Ω/F) →* (PadicAlgCl p)ˣ} (hχ : Continuous χ) {a : FinPlace F → PadicAlgCl p}
    (hpoly : ∀ v ∉ bad, ¬ p ∣ v.q → ∀ A : ValuationSubring Ω, IsPlaceOver A v →
      ∀ g : Gal(Ω/F), IsFrob A v.q g →
        (ρ g).val.charpoly = X ^ 2 - C (a v) * X + C (χ g : PadicAlgCl p)) :
    (∀ g, (ρ g).val.det = (χ g : PadicAlgCl p)) ∧
      ∀ v ∉ bad, ¬ p ∣ v.q → ∀ A : ValuationSubring Ω, IsPlaceOver A v →
        ∀ g : Gal(Ω/F), IsFrob A v.q g → (ρ g).val.trace = a v := by
  refine ⟨fun g ↦ ?_, fun v hv hp A hA g hg ↦ ?_⟩
  · by_contra hne
    have ho := isOpen_ne_fun (Units.continuous_val.comp hρ).matrix_det
      (Units.continuous_val.comp hχ)
    have hpin : {v : FinPlace F | v.q = p}.Finite :=
      (Ring.HasFiniteQuotients.finite_absNorm_eq p).preimage
        IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn
    obtain ⟨v, hv, hprime, A, hA, g', hg', hf, _⟩ :=
      New.chebotarev ho ⟨g, hne⟩ (bad.finite_toSet.union hpin)
    have hnot : ¬ p ∣ v.q := fun h ↦ hv (Or.inr
      ((hprime.eq_one_or_self_of_dvd _ h).resolve_left (Fact.out : Nat.Prime p).ne_one).symm)
    apply hg'
    have h := congrArg (fun f : Polynomial (PadicAlgCl p) ↦ f.coeff 0)
      (hpoly v (fun h ↦ hv (Or.inl h)) hnot A hA g' hf)
    simpa [Matrix.charpoly_fin_two, Polynomial.coeff_sub, Polynomial.coeff_X_pow] using h
  · have h := congrArg (fun f : Polynomial (PadicAlgCl p) ↦ f.coeff 1) (hpoly v hv hp A hA g hg)
    simpa [Matrix.charpoly_fin_two, Polynomial.coeff_sub, Polynomial.coeff_X_pow] using h

end ERH.DKRibet
