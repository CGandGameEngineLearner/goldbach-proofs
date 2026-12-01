import New.Congruences.BrumerStark.AbelianClassNumberMinus
import New.Derivatives.Field.PrimeDecomposition

/-! # Split Euler places and integral annihilation on cyclotomic layers

A place over the residue characteristic splitting completely in the finite
signed layer makes the smoothed integral coefficients constant on its Galois
group. Pairing conjugate labels kills every bounded minus character. At two
the seventh roots split the CM part, so a primitive root in one completed
real base field suffices, including every globally saturated stage.
-/

open NumberField New New.OddPart New.BrumerStark New.Selmer
open scoped Classical

namespace New.OddPart.DyadicSaturation

section Relative

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E Ω] [HasPrimitiveRoot5040 E]
local notation "F" => maximalRealSubfield E

omit [IsCMField E] [HasPrimitiveRoot5040 E] in
private theorem fixed_cyclotomic {n : ℕ} [NeZero n] {y : E} (hy : IsPrimitiveRoot y n) (g : Gal(Ω/E)) :
    cyclotomicCharMod Ω n (toGalPlus E g) = 1 := by
  apply Units.ext
  have h := cyclotomicCharMod_eq_of_isPrimitiveRoot (g := toGalPlus E g) (a := 1)
    (hy.map_of_injective (algebraMap E Ω).injective)
    (by rw [pow_one]; exact g.commutes y)
  simpa using h

omit [HasPrimitiveRoot5040 E] in
/-- A prime-to-ℓ cyclotomic character distinguishes the two relative Frobenius classes. -/
private theorem frobenius_mem_of_residue {ℓ n : ℕ} [ThePrime ℓ] [NeZero n] {y : E}
    (hy : IsPrimitiveRoot y n) (hn : ¬ℓ ∣ n)
    (hres : ∀ f : ℕ, (ℓ : ZMod n) ^ f ≠ -1)
    {v : FinPlace F} (hv : (ℓ : 𝓞 F) ∈ v.asIdeal)
    {φ : Gal(Ω/F)} (hφ : IsFrob (placeOver v) v.q φ) : φ ∈ (toGalPlus E).range := by
  have hunit := (v.natCast_mem_iff_dvd hv).not.mpr hn
  have hread := hφ.cyclotomicCharMod_eq (N := n)
    (v.isPlaceOver_placeOver.valuation_natCast_eq_one_iff.mpr hunit)
  by_contra hnot
  have h := fixed_cyclotomic hy (ofGalPlus φ)
  rw [toGalPlus_ofGalPlus_of_notMem hnot, map_mul, isComplexConj_conjPlus.cyclotomicCharMod_eq_neg_one] at h
  have hval := congrArg (fun u : (ZMod n)ˣ ↦ (u : ZMod n)) h
  simp only [Units.val_neg, Units.val_one, mul_neg, mul_one, hread] at hval
  rw [v.q_eq_pow_inertiaDeg hv, Nat.cast_pow] at hval
  exact hres _ (neg_eq_iff_eq_neg.mp hval)

omit [HasPrimitiveRoot5040 E] in
private theorem range_le_layer {ℓ b : ℕ} [ThePrime ℓ] {y : E} (hy : IsPrimitiveRoot y (ℓ ^ b)) : (toGalPlus E).range ≤ (layerPlusSubgroup ℓ E b).toSubgroup := by
  rintro _ ⟨g,rfl⟩
  change layerPlusHom ℓ E b (toGalPlus E g) = 1
  exact Prod.ext (fixed_cyclotomic hy g) ((galPlusSignChar_eq_one_iff _).mpr ⟨g,rfl⟩)


private theorem decomp_le_relative (v : FinPlace F)
    (hsplit : ∀ σ : Gal(Ω/F), IsFrob (placeOver v) v.q σ → σ ∈ (toGalPlus E).range) :
    decompGroup Gal(Ω/F) (placeOver v) ≤ (toGalPlus E).range := by
  obtain ⟨σ,hσ⟩ := v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F)
  exact v.isPlaceOver_placeOver.decompGroup_le hσ isOpenEmbedding_toGalPlus.isOpen_range
    (inertiaGroup_le_range_toGalPlus _ v.isPlaceOver_placeOver) (hsplit σ hσ)

end Relative

private theorem separates {G : Type*} [CommGroup G] [Fintype G] {x : G} (hx : x ≠ 1) :
    ∃ ψ : G →* Multiplicative QZ, ψ x ≠ 1 := by
  let H := Subgroup.zpowers x
  let y : H := ⟨x, Subgroup.mem_zpowers x⟩
  let : Nontrivial H := ⟨y, 1, fun h ↦ hx (congrArg Subtype.val h)⟩
  let : Fintype (H →* Multiplicative QZ) := Fintype.ofFinite _
  have : Nontrivial (H →* Multiplicative QZ) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [card_hom_mulQZ]; exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance)
  obtain ⟨χ,hχ⟩ := exists_ne (1 : H →* Multiplicative QZ)
  obtain ⟨ψ,hψ⟩ := restrict_hom_mulQZ_surjective H χ
  refine ⟨ψ,fun he ↦ hχ ?_⟩
  rw [←hψ]
  ext ⟨g,hg⟩
  obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  simp [he]

private theorem constant_of_readings {G : Type*} [CommGroup G] [Fintype G] (f : G → ℤ)
    (readings : ∀ ψ : G →* Multiplicative QZ, ψ ≠ 1 →
      ∑ g : G, (qzToComplex (ψ g) : ℂ) * (f g : ℂ) = 0) (a d : G) : f a = f d := by
  classical
  let D := G →* Multiplicative QZ
  let : Fintype D := Fintype.ofFinite _
  let ev (g : G) : D →* ℂ := (Units.coeHom ℂ).comp (qzToComplex.comp (MonoidHom.eval g))
  have evmul (y z : G) (ψ : D) : ev (y * z) ψ = ev y ψ * ev z ψ := by
    change (qzToComplex (ψ (y * z)) : ℂ) = (qzToComplex (ψ y) : ℂ) * (qzToComplex (ψ z) : ℂ)
    rw [map_mul,map_mul,Units.val_mul]
  have orth (g : G) : ∑ ψ : D, ev g ψ = if g = 1 then (Fintype.card D : ℂ) else 0 := by
    split_ifs with h
    · simp [h,ev]
    · apply sum_hom_units_eq_zero
      intro htriv
      obtain ⟨ψ,hψ⟩ := separates h
      apply hψ
      apply qzToComplex_injective
      exact Units.ext (by simpa [ev] using DFunLike.congr_fun htriv ψ)
  have recover (x : G) : (Fintype.card D : ℂ) * (f x : ℂ) = ∑ g : G, (f g : ℂ) := by
    calc
      _ = ∑ g : G, (∑ ψ : D, ev (x⁻¹ * g) ψ) * (f g : ℂ) := by
        simp [orth,inv_mul_eq_one,ite_mul]
      _ = ∑ ψ : D, ev x⁻¹ ψ * ∑ g : G, ev g ψ * (f g : ℂ) := by
        simp only [evmul,
          Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_eq_single (1 : D)]
        · simp [ev]
        · intro ψ _ hψ
          change _ * (∑ g : G, (qzToComplex (ψ g) : ℂ) * _) = 0
          rw [readings ψ hψ,mul_zero]
        · simp
  have h := mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := D)) :
    (Fintype.card D : ℂ) ≠ 0) ((recover a).trans (recover d).symm)
  exact_mod_cast h

section PhysicalStage

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k) (s b : ℕ)
  {ℓ : ℕ} [ThePrime ℓ]
local notation "E" => P.E s
local notation "F" => maximalRealSubfield E
local notation "U" => layerPlusSubgroup ℓ E b
local notation "Q" => Gal(Ω/F) ⧸ OpenSubgroup.toSubgroup U
local notation "L" => (ZMod (ℓ ^ b))ˣ × ℤˣ

/-- A split Euler place makes the smoothed coefficients constant on the realized group. -/
theorem coefficients_eq_of_split (v : FinPlace F) (hv : (ℓ : 𝓞 F) ∈ v.asIdeal)
    (hsplit : decompGroup Gal(Ω/F) (placeOver v) ≤ (U).toSubgroup)
    {η : Ideal (𝓞 F) →* ℤ} (hη : IsRelSymbol ℓ E η)
    {q : FinPlace F} {a : (ZMod (ℓ ^ b))ˣ × ℤˣ}
    (h₁ : (a.1 : ZMod (ℓ ^ b)) = (q.q : ZMod (ℓ ^ b)))
    (h₂ : (a.2 : ℤ) = η q.asIdeal)
    {z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ p, IsDirichletValue (classCoeff ℓ η b p) 0 (z p))
    {θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ p, (θ p : ℂ) = z p - q.q * z (p * a⁻¹))
    (g h : Q) : θ (layerPlusEmb ℓ E b g) = θ (layerPlusEmb ℓ E b h) := by
  classical
  let : Finite Q  := (U).toSubgroup.quotient_finite_of_isOpen (U).isOpen'
  let : Fintype Q := Fintype.ofFinite _
  let : CommGroup Q := { (inferInstance : Group Q) with
    mul_comm x y := layerPlusEmb_injective b (by rw [map_mul,mul_comm,map_mul]) }
  let T := (placesDividing F ℓ).toFinite.toFinset
  have hbad (w : FinPlace F) : w ∈ T ↔ η w.asIdeal = 0 := by
    rw [isRelSymbol_eq_zero_iff_dvd_prime_of_hasUnitSubStar hη w]
    exact Set.Finite.mem_toFinset _
  have readings (ψ : Q →* Multiplicative QZ) (hψ : ψ ≠ 1) :
      ∑ g : Q, (qzToComplex (ψ g) : ℂ) * (θ (layerPlusEmb ℓ E b g) : ℂ) = 0 := by
    have unram : inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker (pullbackQZChar U ψ) := by
      intro σ hσ
      rw [QZChar.mem_ker_iff,← ofAdd_eq_one,← QZChar.toHom_apply,pullbackQZChar_apply,
        (QuotientGroup.eq_one_iff σ).mpr (hsplit hσ.1),map_one]
    obtain ⟨σ,hσ⟩ := v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F)
    have hread : QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal = 1 := by
      rw [QZChar.artinHeckeChar_prime_of_unramified _ unram hσ,pullbackQZChar_apply,
        (QuotientGroup.eq_one_iff σ).mpr (hsplit hσ.mem_decompGroup),map_one]
      simp
    have zero : (∏ w ∈ T, (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) w.asIdeal)) = 0 :=
      Finset.prod_eq_zero ((hbad v).mpr (hη.apply_of_dvd v hv)) (sub_eq_zero.mpr hread.symm)
    rw [sum_qzToComplex_mul_theta_eq hη b T hbad h₁ h₂ hz hθ ψ hψ,zero,mul_zero,zero_mul]
  exact constant_of_readings _ readings g h

/-- The character annihilation statement at any depth with one completely split place over ℓ. -/
theorem localizedAnnihilation_of_split (v : FinPlace F) (hv : (ℓ : 𝓞 F) ∈ v.asIdeal)
    (hsplit : decompGroup Gal(Ω/F) (placeOver v) ≤ (U).toSubgroup) :
    LocalizedAnnihilationStatement ℓ E b := by
  classical
  apply LocalizedAnnihilationStatement.of_forall_theta
  intro η hη q t ht hsign _ z hz θ hθ B φ x
  let term (p : L) := θ p • layerClassInvAct (splitInertia_star ℓ E) p φ x
  have pair (u : (ZMod (ℓ^b))ˣ) : term (u,1) + term (-u,-1) = 0 := by
    by_cases hu : ∃ g : Gal(Ω/E), cyclotomicCharMod Ω (ℓ^b) g = u
    · obtain ⟨g,hg⟩ := hu
      let y : Q := QuotientGroup.mk (toGalPlus E g)
      have hy : layerPlusEmb ℓ E b y = (u,1) := by
        simp [y,layerPlusEmb_mk,layerPlusHom_toGalPlus,layerClass,hg]
      have hc : layerPlusEmb ℓ E b (y * layerPlusConj ℓ E b) = (-u,-1) := by
        simp [hy,layerPlusConj,layerPlusEmb_mk,layerPlusHom_conjPlus]
      have eq := coefficients_eq_of_split P s b v hv hsplit hη ht hsign hz hθ y (y * layerPlusConj ℓ E b)
      simp only [hy,hc] at eq
      have ap := layerClassInvAct_eq (splitInertia_star ℓ E) (p := (u,1)) (g := g⁻¹) (ε := false)
        (by simp [layerClass,hg]) φ x
      have am := layerClassInvAct_eq (splitInertia_star ℓ E) (p := (-u,-1)) (g := g⁻¹) (ε := true)
        (by simp [layerClass,hg]) φ x
      let t' : layerKer ℓ E b := ⟨_, twistConj_mem_layerKer' x.property g⁻¹ false⟩
      have minus : layerCharsStar (splitInertia_star ℓ E) φ.val + φ.val = 0 :=
        LinearMap.mem_ker.mp φ.property
      have h := congrArg (fun f ↦ f.val t') minus
      change (layerCharsStar (splitInertia_star ℓ E) φ.val).val t' + φ.val.val t' = 0 at h
      simp only [term,ap,am,eq,←smul_add]
      change θ (-u,-1) • (φ.val.val t' + (layerCharsStar (splitInertia_star ℓ E) φ.val).val t') = 0
      rw [add_comm,h,smul_zero]
    · have bound := theta_eq_zero_of_not_exists_layerClass hη ht hsign hz hθ
      have hp : θ (u,1) = 0 := bound _ (by
        rintro ⟨g,e,he⟩
        cases e <;> simp [layerClass,Prod.ext_iff] at he
        exact hu ⟨g,he⟩)
      have hn : θ (-u,-1) = 0 := bound _ (by
        rintro ⟨g,e,he⟩
        cases e <;> simp [layerClass,Prod.ext_iff] at he
        exact hu ⟨g,he⟩)
      simp [term,hp,hn]
  have signs : (Finset.univ : Finset ℤˣ) = {1,-1} := by
    ext a; simp
  change ∑ p : L, term p = 0
  rw [Fintype.sum_prod_type]
  simp only [signs,Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1),Finset.sum_add_distrib]
  have perm := Fintype.sum_equiv (Equiv.neg (ZMod (ℓ^b))ˣ)
    (fun u ↦ term (u,-1)) (fun u ↦ term (-u,-1)) (fun u ↦ by simp)
  rw [perm,←Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun u _ ↦ pair u

/-- At a split saturated layer the two realized signed labels have exactly equal integral coefficients. -/
theorem signedCoefficients_eq_of_saturated {y : E} (hy : IsPrimitiveRoot y (ℓ ^ b))
    (v : FinPlace F) (hv : (ℓ : 𝓞 F) ∈ v.asIdeal)
    (hsplit : ∀ φ : Gal(Ω/F), IsFrob (placeOver v) v.q φ → φ ∈ (toGalPlus E).range)
    {η : Ideal (𝓞 F) →* ℤ} (hη : IsRelSymbol ℓ E η)
    {q : FinPlace F} {a : (ZMod (ℓ ^ b))ˣ × ℤˣ}
    (h₁ : (a.1 : ZMod (ℓ ^ b)) = (q.q : ZMod (ℓ ^ b)))
    (h₂ : (a.2 : ℤ) = η q.asIdeal)
    {z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ p, IsDirichletValue (classCoeff ℓ η b p) 0 (z p))
    {θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ p, (θ p : ℂ) = z p - q.q * z (p * a⁻¹)) : θ (1,1) = θ (-1,-1) := by
  have hd := (decomp_le_relative v hsplit).trans (range_le_layer hy)
  have h := coefficients_eq_of_split P s b v hv hd hη h₁ h₂ hz hθ 1 (layerPlusConj ℓ E b)
  change θ (1 : L) = θ (-1,-1)
  simpa only [map_one,layerPlusConj,layerPlusEmb_mk,layerPlusHom_conjPlus] using h

end PhysicalStage

section Dyadic

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k) (s b : ℕ)
local notation "E" => P.E s
local notation "F" => maximalRealSubfield E
local notation "Labels" => (ZMod (2 ^ b))ˣ × ℤˣ
private local instance : ThePrime 2 := @ThePrime.mk 2 ⟨Nat.prime_two⟩

private theorem two_pow (t : ℕ) : (2 : ZMod 7)^t ≠ -1 := by
  have h : (2 : ZMod 7)^t = 1 ∨ (2 : ZMod 7)^t = 2 ∨ (2 : ZMod 7)^t = 4 := by
    induction t with
    | zero => simp
    | succ n ih =>
      rcases ih with h | h | h <;> rw [pow_succ,h] <;> decide
  rcases h with h | h | h <;> rw [h] <;> decide

/-- Every dyadic decomposition group acts trivially on the CM quadratic part of the stage. -/
theorem dyadic_decomp_le_relative (v : FinPlace F) (hv : (2 : 𝓞 F) ∈ v.asIdeal) :
    decompGroup Gal(Ω/F) (placeOver v) ≤ (toGalPlus E).range := by
  have h7 : 7 ∣ P.q₁ s := (by decide : 7 ∣ 18480).trans (P.dvd_18480.mul_right _)
  obtain ⟨a,ha⟩ := exists_eq_mul_left_of_dvd h7
  have hy := (Parameters.isPrimitiveRoot_zeta (P := P) (s := s)).pow (NeZero.pos _) ha
  exact decomp_le_relative v fun _ hφ ↦ frobenius_mem_of_residue hy (by decide) two_pow hv hφ

/-- A primitive root in the completion of the real base at one dyadic place supplies the localized
annihilation statement, even when that root is absent from the global CM stage. -/
theorem localizedAnnihilation_of_completed_root (v : FinPlace F) (hv : (2 : 𝓞 F) ∈ v.asIdeal)
    (ι : Ω →+* PadicAlgCl 2) (hι : (intQpBar 2).comap ι = placeOver v)
    {y : Ω} (hy : IsPrimitiveRoot y (2^b))
    (hlocal : ι y ∈ closure (Set.range (ι.comp (algebraMap F Ω)))) :
    LocalizedAnnihilationStatement 2 E b := by
  apply localizedAnnihilation_of_split P s b v hv
  intro σ hσ
  change layerPlusHom 2 E b σ = 1
  refine Prod.ext (Units.ext ?_) ((galPlusSignChar_eq_one_iff _).mpr (dyadic_decomp_le_relative P s v hv hσ))
  have hfix := smul_eq_self_of_mem_decompGroup_of_mem_closure ι (hι ▸ hσ) hlocal
  change (cyclotomicCharMod Ω (2^b) σ).val = _
  simpa using cyclotomicCharMod_eq_of_isPrimitiveRoot (g := σ) (a := 1) hy (by simpa using hfix)

/-- A root in the dyadic completion of the original totally real field already suffices
at every stage above that embedding. -/
theorem localizedAnnihilation_of_base_completed_root (v : FinPlace F) (hv : (2 : 𝓞 F) ∈ v.asIdeal)
    (ι : Ω →+* PadicAlgCl 2) (hι : (intQpBar 2).comap ι = placeOver v)
    {y : Ω} (hy : IsPrimitiveRoot y (2^b))
    (hlocal : ι y ∈ closure (Set.range ((ι.comp (algebraMap E Ω)).comp (algebraMap k E)))) :
    LocalizedAnnihilationStatement 2 E b := by
  apply localizedAnnihilation_of_completed_root P s b v hv ι hι hy
  refine closure_mono ?_ hlocal
  rintro _ ⟨a,rfl⟩
  exact ⟨⟨algebraMap k E a, mem_maximalRealSubfield_iff_star_eq.mpr (P.star_algebraMap_k s a)⟩,rfl⟩

/-- The exact DKSW annihilation input holds for every physical saturated dyadic layer. -/
theorem localizedAnnihilation_of_saturated (hd : 2^b ∣ P.q₁ s) : LocalizedAnnihilationStatement 2 E b := by
  obtain ⟨d,hd⟩ := exists_eq_mul_left_of_dvd hd
  have hy := (Parameters.isPrimitiveRoot_zeta (P := P) (s := s)).pow (NeZero.pos _) hd
  obtain ⟨v,hv⟩ := FinPlace.exists_natCast_mem F 2
  exact localizedAnnihilation_of_split P s b v hv ((dyadic_decomp_le_relative P s v hv).trans (range_le_layer hy))

/-- Only layers without a completely split dyadic place need a separate arithmetic input. -/
theorem dyadicInput_iff_no_split_place :
    ERH.DKSWAtTwoInput k ↔ ∀ (P : Parameters k) (s b : ℕ) [ThePrime 2],
      (∀ v : FinPlace (maximalRealSubfield (P.E s)), (2 : 𝓞 _) ∈ v.asIdeal →
        ¬ decompGroup Gal(Ω/maximalRealSubfield (P.E s)) (placeOver v) ≤
          (layerPlusSubgroup 2 (P.E s) b).toSubgroup) → LocalizedAnnihilationStatement 2 (P.E s) b := by
  classical
  constructor
  · intro h P s b _ _
    exact h P s b
  · intro h P s b _
    by_cases hs : ∃ v : FinPlace (maximalRealSubfield (P.E s)), (2 : 𝓞 _) ∈ v.asIdeal ∧
      decompGroup Gal(Ω/maximalRealSubfield (P.E s)) (placeOver v) ≤ (layerPlusSubgroup 2 (P.E s) b).toSubgroup
    · obtain ⟨v,hv,hv'⟩ := hs
      exact localizedAnnihilation_of_split P s b v hv hv'
    · exact h P s b fun v hv hle ↦ hs ⟨v,hv,hle⟩

/-- Only nonsaturated depths remain in the dyadic premise of the public endpoint. -/
theorem dyadicInput_iff_remaining :
    ERH.DKSWAtTwoInput k ↔ ∀ (P : Parameters k) (s b : ℕ) [ThePrime 2],
      ¬ 2^b ∣ P.q₁ s → LocalizedAnnihilationStatement 2 (P.E s) b := by
  constructor
  · intro h P s b _ _
    exact h P s b
  · intro h P s b _
    by_cases saturated : 2^b ∣ P.q₁ s
    · exact localizedAnnihilation_of_saturated P s b saturated
    · exact h P s b saturated

end Dyadic

end New.OddPart.DyadicSaturation
