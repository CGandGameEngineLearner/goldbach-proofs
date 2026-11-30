import New.Congruences.BrumerStark.HilbertLocalizedCuspidal
import New.Congruences.BrumerStark.HilbertFrobeniusInterpolation

/-!
# Constructing the localized ordinary Hilbert representation by interpolation

Only the auxiliary weights carry representations. Their Hecke polynomials determine
a representation at the localized point. Its cuspidal Hecke trace gives irreducibility
and the auxiliary ordinary quotients specialize to its ordinary filtration.
-/

open NumberField New Matrix Polynomial New.BrumerStark New.BrumerStark.OrdinaryFamily
open DedekindZetaZeroFree.AbelianQuotient
open scoped NumberField

namespace ERH.DKRibet

/-- Construct the target representation and its pointwise residual trace from auxiliary
representations of common tame level, odd at the same involution. -/
theorem exists_ordinary_representation_of_localized_cuspidal_family
    {F R ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Algebra F New.Ω]
    [CommRing R] [TopologicalSpace R] [CompactSpace R] {p : ℕ} [Fact p.Prime]
    {k : ℕ} (hk : 1 < k)
    (point : ι → R →+* PadicAlgCl p) (hpoint : ∀ i, Continuous (point i))
    (hsep : Function.Injective fun x : R ↦ fun i : ι ↦ point i x)
    (target : R →+* PadicAlgCl p) (htarget : Continuous target)
    (r : ι → Gal(New.Ω/F) →* GL (Fin 2) (PadicAlgCl p)) (hr : ∀ i, Continuous (r i))
    (c : Gal(New.Ω/F)) (hc : c*c = 1) (hodd : ∀ i : ι, (r i c).val.det = -1)
    (bad : Finset (FinPlace F)) (T detCoeff : FinPlace F → R)
    (hgood : ∀ i v, v ∉ bad → ∀ A : ClosurePlace, New.IsPlaceOver A v →
      (∀ g ∈ inertiaGroup Gal(New.Ω/F) A, r i g = 1) ∧ ∀ g : Gal(New.Ω/F), New.IsFrob A v.q g →
        (r i g).val.charpoly = X ^ 2 - C (point i (T v)) * X + C (point i (detCoeff v)))
    {n : Ideal (𝓞 F)} {hn : n ≠ ⊥} {emb : PadicAlgCl p →+* ℂ}
    {η χ : RayIdealClass F n hn →* PadicAlgCl p} {a : Ideal (𝓞 F) → PadicAlgCl p}
    (localized : localizedPoint emb p k η χ a)
    (eigen : ∀ v : FinPlace F, target (T v) = a v.asIdeal)
    (constant : ∀ v ∉ bad, ¬v.asIdeal ∣ n → v.asIdeal ∉ above F p →
      target (detCoeff v) = rayWeight η v.asIdeal * (v.q : PadicAlgCl p) ^ (k - 1))
    (hlocal : ∀ v : FinPlace F, p ∣ v.q → ∀ A : ClosurePlace, New.IsPlaceOver A v → ∀ i : ι,
      ∃ (η : decompGroup Gal(New.Ω/F) A →* (PadicAlgCl p)ˣ) (M : GL (Fin 2) (PadicAlgCl p)),
        Continuous η ∧ (∀ g, g.val ∈ inertiaGroup Gal(New.Ω/F) A → η g = 1) ∧
        (∀ g, New.IsFrob A v.q g.val → (η g : PadicAlgCl p) = point i (T v)) ∧
        ∀ g : decompGroup Gal(New.Ω/F) A, (M⁻¹ * r i g * M).val 1 0 = 0 ∧
          (M⁻¹ * r i g * M).val 1 1 = η g) :
    ∃ ρ : Gal(New.Ω/F) →* GL (Fin 2) (PadicAlgCl p),
      IsOrdinaryHilbertRepresentation F p k bad (hilbertRayAvatar η) (fun v ↦ a v.asIdeal) ρ ∧
      ∀ g : Gal(Ω/F), ‖(ρ g).val.trace - (1 + (hilbertRayAvatar χ g : PadicAlgCl p))‖ < 1 := by
  classical
  obtain ⟨ρ, hρ, -, -, -, hρgood⟩ := exists_rep_at_weight_of_frobenius_polynomials
    point hpoint hsep r hr c hc hodd (fun _ ↦ bad) T detCoeff hgood target htarget
  refine ⟨ρ, ordinary_representation_of_localized_cuspidal_point hk
    (fun j : Option ι ↦ j.elim target point) ?_ hsep
    (fun j : Option ι ↦ j.elim ρ r) ?_ c hc hodd (fun _ ↦ bad) T detCoeff ?_
    localized eigen constant hlocal⟩
  · rintro (_ | i)
    · exact htarget
    · exact hpoint i
  · rintro (_ | i)
    · exact hρ
    · exact hr i
  · rintro (_ | i) v hv
    · apply hρgood v
      intro x y h
      apply hsep
      funext i
      exact congrFun h ⟨i, hv⟩
    · exact hgood i v hv

end ERH.DKRibet
