import New.Congruences.BrumerStark.OrdinaryHilbertAttachment

/-! # The local Hecke coefficient at the ramified ordinary places

At a finite place in Σ, Theorem 8.23 reads the ordinary operator as one.
Frobenius density on the decomposition group and compactness of the integral
Hecke order extend this reading to every inverse unramified quotient value.
These coefficients enter (116) and (123) of Dasgupta–Kakde. -/

namespace ERH.DKRibet

open New Matrix

/-- Simultaneous integral lifts of the inverse values of the unramified local
characters. Only the one Hecke unit at Frobenius needs a prescribed reading. -/
theorem inverse_ordinary_reading {F f T W : Type*} [Field F] [NumberField F] [Algebra F Ω]
    {p : ℕ} [Fact p.Prime] {v : FinPlace F} {A : ClosurePlace} (hA : IsPlaceOver A v)
    [CommRing T] [TopologicalSpace T] [CompactSpace T] [CommRing W] [TopologicalSpace W] [T2Space W]
    (e : T →+* (f → PadicAlgCl p)) (φ : T →+* W) (he : Continuous e) (hφ : Continuous φ)
    (η : f → decompGroup Gal(Ω/F) A →* (PadicAlgCl p)ˣ) (hη : ∀ i, Continuous (η i))
    (hunr : ∀ i (g : decompGroup Gal(Ω/F) A), g.val ∈ inertiaGroup Gal(Ω/F) A → η i g = 1)
    (U : Tˣ) (hU : ∀ i (g : decompGroup Gal(Ω/F) A), IsFrob A v.q g.val → e U i = η i g)
    (hread : φ U = 1) :
    ∀ g : decompGroup Gal(Ω/F) A, ∃ t : T, e t = (fun i ↦ (↑(η i g)⁻¹ : PadicAlgCl p)) ∧ φ t = 1 := by
  let G := Gal(Ω/F)
  obtain ⟨σ,hσ⟩ := hA.exists_isFrob G
  let fr : decompGroup G A := ⟨σ,hσ.left⟩
  have hf : IsFrob A (residueCard (fixedFieldOf (decompGroup G A)) A) fr := by
    rwa [hA.residueCard_fixedFieldOf_decompGroup G]
  have dense := (hA.isLocalGalois_decompGroup G).denseRange_frob_pow_mul_inertia hf
  let val (g : decompGroup G A) (i : f) := (↑(η i g)⁻¹ : PadicAlgCl p)
  have hval : Continuous val := continuous_pi fun i ↦
    Units.continuous_val.comp (hη i).inv
  let graph := Set.range fun t : T ↦ (e t,φ t)
  have hc : IsClosed graph := (isCompact_range (he.prodMk hφ)).isClosed
  have hgraph (g : decompGroup G A) : (val g, (1:W)) ∈ graph := by
    refine isClosed_property dense (hc.preimage (hval.prodMk continuous_const)) ?_ g
    rintro ⟨n,s⟩
    refine ⟨(↑U⁻¹ : T)^n, Prod.ext (funext fun i ↦ ?_) ?_⟩
    · simp [val, hunr i s.val s.property, hU i fr hσ]
    · have hu := congrArg φ U.mul_inv
      simp only [map_mul, hread, one_mul, map_one] at hu
      simp [hu]
  intro g
  obtain ⟨t,ht⟩ := hgraph g
  exact ⟨t,congrArg Prod.fst ht,congrArg Prod.snd ht⟩

/-- Read the first character in the *actual* local basis of the attached ordinary
family. For each finite place above p in Σ, all input readings refer to its one U
operator. No integral-valuedness premise on individual local Galois elements is used. -/
theorem ramified_hilbert_local_bases {F f v T W : Type} [Field F] [NumberField F] [Algebra F Ω]
    {p weight : ℕ} [Fact p.Prime] {bad : Finset (FinPlace F)}
    (ψ : f → Gal(Ω/F) →* (PadicAlgCl p)ˣ) (a : f → FinPlace F → PadicAlgCl p)
    (ρ : f → Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p))
    (hρ : ∀ i, IsOrdinaryHilbertRepresentation F p weight bad (ψ i) (a i) (ρ i))
    (prime : v → FinPlace F) (hp : ∀ j, p ∣ (prime j).q) (A : v → ClosurePlace)
    (hA : ∀ j, IsPlaceOver (A j) (prime j))
    [CommRing T] [TopologicalSpace T] [CompactSpace T] [CommRing W] [TopologicalSpace W] [T2Space W]
    (e : T →+* (f → PadicAlgCl p)) (φ : T →+* W) (he : Continuous e) (hφ : Continuous φ)
    (U : v → Tˣ) (hU : ∀ j i, e (U j) i = a i (prime j)) (hread : ∀ j, φ (U j) = 1)
    (det : Gal(Ω/F) → T) (hdet : ∀ g i, e (det g) i = (ρ i g).val.det) :
    ∃ (M : v → f → GL (Fin 2) (PadicAlgCl p)) (t : (j : v) → decompGroup Gal(Ω/F) (A j) → T),
      ∀ j g, φ (t j g) = φ (det g.val) ∧ ∀ i, let C := ((M j i)⁻¹ * ρ i g.val * M j i).val
        C 0 0 = e (t j g) i ∧ C 1 0 = 0 := by
  classical
  choose η M hη hunr hfrob htri using
    fun j i ↦ (hρ i).2.2.2.2.2 (prime j) (hp j) (A j) (hA j)
  choose u heu hφu using fun j ↦ inverse_ordinary_reading (hA j) e φ he hφ (η j) (hη j)
    (hunr j) (U j) (fun i g hg ↦ (hU j i).trans (hfrob j i g hg).symm) (hread j)
  refine ⟨M,fun j g ↦ det g.val * u j g,fun j g ↦ ⟨by simp [hφu], fun i ↦ ?_⟩⟩
  obtain ⟨h10,h00,_⟩ := htri j i g
  refine ⟨h00.trans ?_,h10⟩
  simp only [map_mul, Pi.mul_apply, heu, hdet, (hρ i).2.2.2.1, div_eq_mul_inv, Units.val_mul]

end ERH.DKRibet
