import Lib.GaloisRep.Main.LocalConditions

/-! # The ordinary Hilbert attachment required in Dasgupta–Kakde §9.1 -/

open New Matrix NumberField

namespace ERH.DKRibet

/-- The attachment to one specified system of Hilbert Hecke eigenvalues. In the application
`bad` is the support of the level, `weight > 1` is the parallel weight, `ψ` is the nebentype
read on the Galois group, and `a` gives both the good Hecke traces and the ordinary U-eigenvalues.
The existence of this attachment for a normalized ordinary Hilbert cuspidal eigenform is a
foundational input (Carayol, Taylor, Blasius–Rogawski, and the ordinary local description of
Hida–Wiles, in the form used in Dasgupta–Kakde, Ann. of Math. 197 (2023), §9.1 (110)).

The Frobenii here are arithmetic. The coefficient field can be enlarged, but one finite
extension must contain every entry of the global representation in the chosen basis. -/
def IsOrdinaryHilbertRepresentation (F : Type) [Field F] [NumberField F] [Algebra F Ω]
    (p weight : ℕ) [Fact p.Prime] (bad : Finset (FinPlace F))
    (ψ : Gal(Ω/F) →* (PadicAlgCl p)ˣ) (a : FinPlace F → PadicAlgCl p)
    (ρ : Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p)) : Prop :=
  let χ := ψ * (cyclotomicCharIn (PadicAlgCl p) Ω p) ^ (weight - 1)
  Continuous ρ ∧
    (∃ E : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] E ∧
      ∀ g i j, (ρ g).val i j ∈ E) ∧
    (∀ V : Submodule (PadicAlgCl p) (Fin 2 → PadicAlgCl p),
      (∀ g x, x ∈ V → (ρ g).val *ᵥ x ∈ V) → V = ⊥ ∨ V = ⊤) ∧
    (∀ g, (ρ g).val.det = (χ g : PadicAlgCl p)) ∧
    (∀ v ∉ bad, ¬ p ∣ v.q → ∀ A : ValuationSubring Ω, IsPlaceOver A v →
      (∀ g ∈ inertiaGroup Gal(Ω/F) A, ρ g = 1) ∧
      ∀ g : Gal(Ω/F), IsFrob A v.q g → (ρ g).val.trace = a v) ∧
    ∀ v : FinPlace F, p ∣ v.q → ∀ A : ValuationSubring Ω, IsPlaceOver A v →
      ∃ (η : decompGroup Gal(Ω/F) A →* (PadicAlgCl p)ˣ) (M : GL (Fin 2) (PadicAlgCl p)),
        Continuous η ∧
        (∀ g : decompGroup Gal(Ω/F) A, (g : Gal(Ω/F)) ∈ inertiaGroup Gal(Ω/F) A → η g = 1) ∧
        (∀ g : decompGroup Gal(Ω/F) A, IsFrob A v.q (g : Gal(Ω/F)) → (η g : PadicAlgCl p) = a v) ∧
        ∀ g : decompGroup Gal(Ω/F) A,
          let D := (M⁻¹ * ρ g.val * M).val
          D 1 0 = 0 ∧ D 0 0 = ((χ g.val / η g : (PadicAlgCl p)ˣ) : PadicAlgCl p) ∧
            D 1 1 = (η g : PadicAlgCl p)

/-- The foundational existence statement for one ordinary cuspidal eigensystem of parallel
weight greater than one. A proof for actual Hilbert cusp eigenforms has to supply the
representation and the local assertions on those same Hecke eigenvalues. -/
def OrdinaryHilbertAttachment (F : Type) [Field F] [NumberField F] [Algebra F Ω]
    (p weight : ℕ) [Fact p.Prime] (bad : Finset (FinPlace F))
    (ψ : Gal(Ω/F) →* (PadicAlgCl p)ˣ) (a : FinPlace F → PadicAlgCl p) : Prop :=
  ∃ ρ, IsOrdinaryHilbertRepresentation F p weight bad ψ a ρ

/-- Read matrices of the product representation (112) in the separate coefficient fields. -/
noncomputable def hilbertFamilyMatrix {F ι : Type} [Field F] [Algebra F Ω] {p : ℕ} [Fact p.Prime]
    (ρ : ι → Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p)) :
    Gal(Ω/F) →* Matrix (Fin 2) (Fin 2) (ι → PadicAlgCl p) :=
  Matrix.piRingEquiv.symm.toMonoidHom.comp (MonoidHom.pi fun i ↦ (Units.coeHom _).comp (ρ i))

/-- In the compact integral Hecke algebra, (113) and the Eisenstein congruence on the
good Hecke operators give (117) on *every* Galois element. The argument applies Chebotarev to
the closed image of the simultaneous trace and residue maps. The returned family retains
the ordinary local filtrations and the finite coefficient fields of its constituents. -/
theorem integral_trace_on_family (F ι : Type) [Field F] [NumberField F] [Algebra F Ω]
    (p weight : ℕ) [Fact p.Prime] (bad : Finset (FinPlace F))
    (ψ : ι → Gal(Ω/F) →* (PadicAlgCl p)ˣ) (a : ι → FinPlace F → PadicAlgCl p)
    (ρ : ι → Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p))
    (hρ : ∀ i, IsOrdinaryHilbertRepresentation F p weight bad (ψ i) (a i) (ρ i))
    {T W : Type*} [CommRing T] [TopologicalSpace T] [CompactSpace T]
    [CommRing W] [TopologicalSpace W] [T2Space W]
    (ιT : T →+* (ι → PadicAlgCl p)) (φ : T →+* W) (hιT : Continuous ιT) (hφ : Continuous φ)
    (res : Gal(Ω/F) → W) (hres : Continuous res)
    (hecke : FinPlace F → T) (heig : ∀ v ∉ bad, ¬ p ∣ v.q → ∀ i, ιT (hecke v) i = a i v)
    (hcong : ∀ v ∉ bad, ¬ p ∣ v.q → ∀ A : ClosurePlace, IsPlaceOver A v →
      ∀ g : Gal(Ω/F), IsFrob A v.q g → φ (hecke v) = res g) :
    ∃ trace : Gal(Ω/F) → T, ∀ g,
      ιT (trace g) = (hilbertFamilyMatrix ρ g).trace ∧ φ (trace g) = res g := by
  classical
  let tr (g : Gal(Ω/F)) (i : ι) := ((ρ i g).val).trace
  have htr : Continuous tr := continuous_pi fun i ↦
    (Units.continuous_val.comp (hρ i).1).matrix_trace
  let graph := Set.range (fun t : T ↦ (ιT t, φ t))
  have closed : IsClosed graph := (isCompact_range (hιT.prodMk hφ)).isClosed
  have hgood (g : Gal(Ω/F)) : (tr g, res g) ∈ graph := by
    by_contra hn
    let outside := (fun x ↦ (tr x, res x)) ⁻¹' graphᶜ
    have ho : IsOpen outside := closed.isOpen_compl.preimage (htr.prodMk hres)
    have hpin : {v : FinPlace F | v.q = p}.Finite :=
      (Ring.HasFiniteQuotients.finite_absNorm_eq p).preimage
        IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn
    obtain ⟨v, hv, hprime, A, hA, x, hx, hf, _⟩ :=
      New.chebotarev ho ⟨g, hn⟩ (bad.finite_toSet.union hpin)
    have hbad : v ∉ bad := fun H ↦ hv (Or.inl H)
    have hnot : ¬ p ∣ v.q := fun h ↦ hv (Or.inr
      ((hprime.eq_one_or_self_of_dvd _ h).resolve_left (Fact.out : Nat.Prime p).ne_one).symm)
    apply hx
    refine ⟨hecke v, Prod.ext (funext fun i ↦ ?_) (hcong v hbad hnot A hA x hf)⟩
    exact (heig v hbad hnot i).trans (((hρ i).2.2.2.2.1 v hbad hnot A hA).2 x hf).symm
  choose t ht using hgood
  refine ⟨t, fun g ↦ ⟨funext fun i ↦ ?_, congrArg Prod.snd (ht g)⟩⟩
  calc ιT (t g) i = (ρ i g).val.trace := congrFun (congrArg Prod.fst (ht g)) i
       _ = _ := by rw [trace_fin_two, trace_fin_two]; rfl

/-- Choose attachments and interpolate their integral traces. -/
theorem integral_family_trace (F ι : Type) [Field F] [NumberField F] [Algebra F Ω]
    (p weight : ℕ) [Fact p.Prime] (bad : Finset (FinPlace F))
    (ψ : ι → Gal(Ω/F) →* (PadicAlgCl p)ˣ) (a : ι → FinPlace F → PadicAlgCl p)
    (hρ : ∀ i, OrdinaryHilbertAttachment F p weight bad (ψ i) (a i))
    {T W : Type*} [CommRing T] [TopologicalSpace T] [CompactSpace T]
    [CommRing W] [TopologicalSpace W] [T2Space W]
    (ιT : T →+* (ι → PadicAlgCl p)) (φ : T →+* W) (hιT : Continuous ιT) (hφ : Continuous φ)
    (res : Gal(Ω/F) → W) (hres : Continuous res)
    (hecke : FinPlace F → T) (heig : ∀ v ∉ bad, ¬ p ∣ v.q → ∀ i, ιT (hecke v) i = a i v)
    (hcong : ∀ v ∉ bad, ¬ p ∣ v.q → ∀ A : ClosurePlace, IsPlaceOver A v →
      ∀ g : Gal(Ω/F), IsFrob A v.q g → φ (hecke v) = res g) :
    ∃ (ρ : ι → Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p)) (trace : Gal(Ω/F) → T),
      (∀ i, IsOrdinaryHilbertRepresentation F p weight bad (ψ i) (a i) (ρ i)) ∧
      ∀ g, ιT (trace g) = (hilbertFamilyMatrix ρ g).trace ∧ φ (trace g) = res g := by
  choose ρ hrep using hρ
  obtain ⟨t,ht⟩ := integral_trace_on_family F ι p weight bad ψ a ρ hrep ιT φ hιT hφ
    res hres hecke heig hcong
  exact ⟨ρ,t,hrep,ht⟩

end ERH.DKRibet
