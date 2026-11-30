import New.Congruences.FirstOrder.CyclicLayerRibetIndex
import New.Congruences.FirstOrder.RayClassIndicator
import New.Congruences.FirstOrder.LayerThetaArtinReading
import New.Congruences.FirstOrder.LayerRayLabel
import New.Congruences.FirstOrder.LayerThetaValues

/-!
# The Stickelberger element of the layer at the level of the conductor

Let `H_b = E(μ_{p^b})` over `F = E⁺`, `𝔠` the finite conductor of `H_b/F` and
`Artin : Cl_𝔠⁺(F) → Gal(H_b/F)` the Artin map (`ERH.DKRibet.ribetConductorArtin`). The partial
zeta functions `ζ(g, s) = ∑_{Artin(I) = g} N I^{-s}` (ideals prime to `𝔠`: depletion at the
ramified primes only) have values `z g` at `0`, and for a smoothing prime `𝔮` (the prime of a
`LayerRibetDatum`) the smoothed values `z g - N𝔮 · z (g · Frob_𝔮⁻¹)` are `p`-integral rational
numbers (`inPowLocal_conductor_smoothed`): the integrality of the Stickelberger element
`Θ_{Σ,Σ'}` of Dasgupta–Kakde (*Ann. of Math.* 197 (2023), §3.1, `Σ` the ramified primes over `p`
and the real places), from the Shintani congruence and Chebotarev.

* `conductorArtin`: the Artin map at the conductor;
* `conductorArtin_label`: the label of the Artin image of the class of a prime `v ∤ p` is
  `(N v mod p^b, η(v))`;
* `conductorArtin_eq_one`, `conductorArtin_eq_of_label`;
* `inPowLocal_conductor_smoothed`;
* `LayerRibetDatum.conductorTheta`: the element `∑_g (z g - N𝔮 · z (g · Frob_𝔮⁻¹)) · [g]⁻¹` of the
  minus group ring `ℤ_p[Γ]` (the Stickelberger element before the involution);
* `LayerRibetDatum.thetaReadings_of_theta_eq`: for a presentation with `theta = conductorTheta`
  the contract `D.thetaReadings M ι` of the Ribet index holds (fields of the tower).

For `ERH.DasguptaKakdeOddInput` (the field `readings` of
`LayerRibetDatum.ConeArithmetic.of_square`, at the level of the conductor).
-/

noncomputable section

namespace New.OddPart.SelmerLayer

open New NumberField ERH.DKRibet New.BrumerStark New.OddPart.RitterWeiss.Tate New.Selmer
open DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient New.BrumerStark.OrdinaryFamily
open scoped MonoidAlgebra

variable {p b : ℕ} [ThePrime p] {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]

local notation "F" => maximalRealSubfield E
local notation "layer" => layerField p E b
local notation "G" => RibetLayerGroup p E b

attribute [local instance] layerBaseAlgebra isAbelianGalois_layer_over_real ribetLayerCommGroup

private local instance : @IsScalarTower F layer Ω Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq (R := F) (S := layer) (A := Ω) fun _ ↦ rfl

private local instance : NeZero (p ^ b) := ⟨pow_ne_zero b (Fact.out : Nat.Prime p).ne_zero⟩

variable (p E b) in
/-- The Artin map of the layer on the narrow ray class group modulo its conductor. -/
abbrev conductorArtin :
    RayIdealClass F (layerRibetConductor p E b) (ribetConductor_ne_zero F layer) →* G :=
  ribetConductorArtin F layer (ribetConductor_ne_zero F layer) (dvd_refl _)

local notation "𝔠" => layerRibetConductor p E b
local notation "h𝔠" => ribetConductor_ne_zero (maximalRealSubfield E) (layerField p E b)

variable {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}

/-- **The label of the Artin image of the class of a prime**: for a prime `v` at which the
relative symbol does not vanish, it is `(N v mod p^b, η(v))`. -/
theorem conductorArtin_label (hη : IsRelSymbol p E η) {v : FinPlace F} (hv : η v.asIdeal ≠ 0)
    {x : RayIdealClass F 𝔠 h𝔠} (hx : rayIdealClass F 𝔠 h𝔠 v.asIdeal = some x) :
    (((layerLabelEquiv (ℓ := p) (E := E) b (conductorArtin p b E x)).val.1 :
        (ZMod (p ^ b))ˣ) : ZMod (p ^ b)) = (v.q : ZMod (p ^ b)) ∧
      (((layerLabelEquiv (ℓ := p) (E := E) b (conductorArtin p b E x)).val.2 : ℤˣ) : ℤ) =
        η v.asIdeal := by
  have hoff : ¬v.asIdeal ∣ 𝔠 := by
    intro hd
    have hle : 𝔠 ≤ v.asIdeal := Ideal.le_of_dvd hd
    have hnone := rayIdealClass_eq_none F 𝔠 h𝔠 v.asIdeal
      (Or.inr (by rw [sup_eq_left.2 hle]; exact v.isPrime.ne_top))
    rw [hnone] at hx
    exact Option.some_ne_none x hx.symm
  obtain ⟨s, hs⟩ := v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F)
  have hπ := ((exists_hilbert_ray_projection F 𝔠 h𝔠).choose_spec.2.2 v hoff (placeOver v)
    v.isPlaceOver_placeOver).2 s hs
  have hxs : x = (exists_hilbert_ray_projection F 𝔠 h𝔠).choose s :=
    Option.some.inj (hx.symm.trans hπ)
  have hart : conductorArtin p b E x = AlgEquiv.restrictNormalHom layer s := by
    rw [hxs]
    exact DFunLike.congr_fun (ribetConductorArtin_projection F layer h𝔠 (dvd_refl 𝔠)) s
  rw [hart, layerLabelEquiv_restrictNormal]
  exact (layerPlusHom_frob_eq_of_relSymbol hη b hv).2 s hs

/-- A prime with trivial label has trivial Artin image. -/
theorem conductorArtin_eq_one (hη : IsRelSymbol p E η) {v : FinPlace F} (hv : η v.asIdeal = 1)
    (hN : (v.q : ZMod (p ^ b)) = 1) {x : RayIdealClass F 𝔠 h𝔠}
    (hx : rayIdealClass F 𝔠 h𝔠 v.asIdeal = some x) : conductorArtin p b E x = 1 := by
  obtain ⟨h1, h2⟩ := conductorArtin_label hη (by rw [hv]; exact one_ne_zero) hx
  apply (layerLabelEquiv (ℓ := p) (E := E) b).injective
  rw [map_one]
  exact Subtype.ext (Prod.ext (Units.ext (h1.trans hN)) (Units.ext (h2.trans hv)))

/-- Two primes with the same label have the same Artin image. -/
theorem conductorArtin_eq_of_label (hη : IsRelSymbol p E η) {v v' : FinPlace F}
    (hv : η v.asIdeal ≠ 0) (hη' : η v'.asIdeal = η v.asIdeal)
    (hN : (v'.q : ZMod (p ^ b)) = (v.q : ZMod (p ^ b))) {x x' : RayIdealClass F 𝔠 h𝔠}
    (hx : rayIdealClass F 𝔠 h𝔠 v.asIdeal = some x)
    (hx' : rayIdealClass F 𝔠 h𝔠 v'.asIdeal = some x') :
    conductorArtin p b E x' = conductorArtin p b E x := by
  obtain ⟨h1, h2⟩ := conductorArtin_label hη hv hx
  obtain ⟨h1', h2'⟩ := conductorArtin_label hη (by rw [hη']; exact hv) hx'
  apply (layerLabelEquiv (ℓ := p) (E := E) b).injective
  exact Subtype.ext (Prod.ext (Units.ext (h1'.trans (hN.trans h1.symm)))
    (Units.ext (h2'.trans (hη'.trans h2.symm))))

omit [IsCMField E] [Algebra E Ω] in
/-- The primes of bounded norm are finitely many. -/
lemma finite_finPlace_q_le (B : ℕ) : ({u : FinPlace F | u.q ≤ B} : Set (FinPlace F)).Finite := by
  have : NeZero B.factorial := ⟨Nat.factorial_ne_zero B⟩
  refine (New.finite_natCast_mem (K := F) B.factorial).subset fun u hu ↦ ?_
  obtain ⟨k, hk⟩ : u.q ∣ B.factorial := Nat.dvd_factorial (lt_trans zero_lt_one u.one_lt_q) hu
  show (B.factorial : 𝓞 F) ∈ u.asIdeal
  rw [hk, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem u.asIdeal)

/-- **Integrality at `p` of the Stickelberger element at the level of the conductor**: for the
values `z g` at `0` of the partial zeta functions of the elements `g` of `Gal(H_b/E⁺)` (ideals
prime to the conductor) and a prime `𝔮` at which the relative symbol does not vanish, the
smoothed values `z g - N𝔮 · z (g · Frob_𝔮⁻¹)` are `p`-integral rational numbers. -/
theorem inPowLocal_conductor_smoothed (hη : IsRelSymbol p E η) {𝔮 : FinPlace F}
    (h𝔮 : η 𝔮.asIdeal ≠ 0) {y : RayIdealClass F 𝔠 h𝔠}
    (hy : rayIdealClass F 𝔠 h𝔠 𝔮.asIdeal = some y) {z : G → ℂ}
    (hz : ∀ g, IsDirichletValue
      (fun I ↦ (rayFibreInd h𝔠 (conductorArtin p b E) g I : ℂ)) 0 (z g)) (g : G) :
    CassouNogues.InPowLocal p 0
      (z g - (𝔮.q : ℂ) * z (g * (conductorArtin p b E y)⁻¹)) := by
  have hp : p.Prime := Fact.out
  have hS (B : ℕ) : ({u : FinPlace F | u.q ≤ B} ∪
      ((narrowIdealModulus F 𝔠 h𝔠).finitePart.support : Set (FinPlace F))).Finite :=
    (finite_finPlace_q_le B).union (Finset.finite_toSet _)
  have hclass : ∀ v : FinPlace F,
      v ∉ ((narrowIdealModulus F 𝔠 h𝔠).finitePart.support : Set (FinPlace F)) →
      ∃ x, rayIdealClass F 𝔠 h𝔠 v.asIdeal = some x := by
    intro v hv
    have hcop : v.asIdeal ⊔ 𝔠 = ⊤ := by
      by_contra h
      exact hv (Finset.mem_coe.2 ((narrowModulus_support_iff F 𝔠 h𝔠 v).2
        (le_sup_right.trans_eq (v.isMaximal.eq_of_le h le_sup_left).symm)))
    exact ⟨_, rayIdealClass_eq_some F 𝔠 h𝔠 v.asIdeal v.ne_bot hcop⟩
  exact inPowLocal_rayFibreInd_smoothed h𝔠 (conductorArtin p b E) hp hz (Q := 𝔮.asIdeal) (y := y)
    (fun B ↦ by
      obtain ⟨v, hvS, hvp, hη1, hmod⟩ := hη.exists_degreeOne_prime_one b (hS B)
      obtain ⟨x, hx⟩ := hclass v fun h ↦ hvS (Or.inr h)
      exact ⟨v.asIdeal, x, v.isPrime, hvp, not_le.1 fun h ↦ hvS (Or.inl h), hx,
        conductorArtin_eq_one hη hη1 hmod hx⟩)
    (fun B M ↦ by
      obtain ⟨v, hvS, hvp, hηv, hmod⟩ :=
        hη.exists_degreeOne_prime_class 𝔮 h𝔮 (max b M) (hS B)
      obtain ⟨x, hx⟩ := hclass v fun h ↦ hvS (Or.inr h)
      have hred : ∀ k ≤ max b M, (v.q : ZMod (p ^ k)) = (𝔮.q : ZMod (p ^ k)) := fun k hk ↦
        (ZMod.natCast_eq_natCast_iff _ _ _).2
          (((ZMod.natCast_eq_natCast_iff _ _ _).1 hmod).of_dvd (pow_dvd_pow p hk))
      exact ⟨v.asIdeal, x, v.isPrime, hvp, not_le.1 fun h ↦ hvS (Or.inl h), hx,
        conductorArtin_eq_of_label hη h𝔮 hηv (hred b (le_max_left b M)) hy hx,
        hred M (le_max_right b M)⟩) g

omit [NumberField E] [IsCMField E] [Algebra E Ω] in
/-- A `p`-integral rational number, as an element of `ℤ_p`. -/
theorem exists_padicInt_of_inPowLocal {Z : ℂ} (h : CassouNogues.InPowLocal p 0 Z) :
    ∃ t : ℤ_[p], ∀ ι : PadicAlgCl p →+* ℂ, ι (algebraMap ℤ_[p] (PadicAlgCl p) t) = Z := by
  obtain ⟨n, c, hc, hnc⟩ := h
  rw [pow_zero, one_mul] at hnc
  have hu : IsUnit (c : ℤ_[p]) := by
    by_contra hnu
    exact hc (PadicInt.norm_natCast_lt_one_iff.1 (PadicInt.not_isUnit_iff.1 hnu))
  obtain ⟨u, hu'⟩ := hu
  set X : ℤ_[p] := (n : ℤ_[p]) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) with hX
  refine ⟨X, fun ι ↦ ?_⟩
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun h0 ↦ hc (h0 ▸ dvd_zero p)
  have h1 : (c : ℤ_[p]) * X = (n : ℤ_[p]) := by
    rw [hX, ← hu', mul_left_comm, Units.mul_inv, mul_one]
  have h2 : ι (algebraMap ℤ_[p] (PadicAlgCl p) ((c : ℤ_[p]) * X)) =
      ι (algebraMap ℤ_[p] (PadicAlgCl p) (n : ℤ_[p])) := by rw [h1]
  rw [map_mul, map_mul, map_natCast, map_natCast, map_intCast, map_intCast] at h2
  exact mul_left_cancel₀ hc0 (h2.trans hnc.symm)

variable (p E b) in
/-- The value at `0` of the partial zeta function of `g ∈ Gal(H_b/E⁺)` (ideals prime to the
conductor). -/
def conductorZeta (g : G) : ℂ :=
  (exists_isDirichletValue_rayFibreInd h𝔠 (conductorArtin p b E) g 0).choose

theorem isDirichletValue_conductorZeta (g : G) :
    IsDirichletValue (fun I ↦ (rayFibreInd h𝔠 (conductorArtin p b E) g I : ℂ)) 0
      (conductorZeta p b E g) :=
  (exists_isDirichletValue_rayFibreInd h𝔠 (conductorArtin p b E) g 0).choose_spec

namespace LayerRibetDatum

variable (D : LayerRibetDatum (p := p) (E := E) (b := b))

local notation "LayerGroup" => MonoidHom.range (cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (p ^ b))
local notation "σ" => layerMinusSpecialization p E b
local notation "B" => ℤ_[p][LayerGroup]

/-- The Artin image of the smoothing prime. -/
def conductorFrob : G :=
  ((rayIdealClass F 𝔠 h𝔠 D.q.asIdeal).map (conductorArtin p b E)).getD 1

theorem exists_class_q [HasUnitSubStar E] :
    ∃ y, rayIdealClass F 𝔠 h𝔠 D.q.asIdeal = some y ∧
      D.conductorFrob = conductorArtin p b E y := by
  have hcop := layerRibetConductor_coprime p E b D.q D.away
  refine ⟨_, rayIdealClass_eq_some F 𝔠 h𝔠 _ D.q.ne_bot hcop, ?_⟩
  simp [conductorFrob, rayIdealClass_eq_some F 𝔠 h𝔠 _ D.q.ne_bot hcop]

/-- The coefficient of `g⁻¹` in the Stickelberger element at the level of the conductor,
smoothed at `D.q`: `ζ(g, 0) - N𝔮 · ζ(g · Frob_𝔮⁻¹, 0)`. -/
def conductorCoeff (g : G) : ℂ :=
  conductorZeta p b E g - (D.q.q : ℂ) * conductorZeta p b E (g * D.conductorFrob⁻¹)

/-- **The coefficients of the Stickelberger element at the level of the conductor are
`p`-integral.** -/
theorem inPowLocal_conductorCoeff [HasUnitSubStar E] (g : G) :
    CassouNogues.InPowLocal p 0 (D.conductorCoeff g) := by
  obtain ⟨y, hy, hf⟩ := D.exists_class_q
  have hηq : D.symbol D.q.asIdeal ≠ 0 := by
    rw [← D.sign_frob]
    exact Units.ne_zero _
  rw [conductorCoeff, hf]
  exact inPowLocal_conductor_smoothed D.relative hηq hy isDirichletValue_conductorZeta g

open scoped Classical in
/-- The coefficient as an element of `ℤ_p`. -/
def conductorInt (g : G) : ℤ_[p] :=
  if h : ∃ t : ℤ_[p], ∀ ι : PadicAlgCl p →+* ℂ,
      ι (algebraMap ℤ_[p] (PadicAlgCl p) t) = D.conductorCoeff g then h.choose else 0

theorem conductorInt_spec [HasUnitSubStar E] (g : G) (ι : PadicAlgCl p →+* ℂ) :
    ι (algebraMap ℤ_[p] (PadicAlgCl p) (D.conductorInt g)) = D.conductorCoeff g := by
  have h := exists_padicInt_of_inPowLocal (D.inPowLocal_conductorCoeff g)
  rw [conductorInt, dite_eq_left h]
  exact h.choose_spec ι

/-- **The integral Stickelberger element of the layer at the level of the conductor, before the
involution**: `∑_g (ζ(g, 0) - N𝔮 · ζ(g · Frob_𝔮⁻¹, 0)) · [g]⁻¹` in the minus group ring
`ℤ_p[Γ]`. -/
def conductorTheta : B := by
  classical
  let := Fintype.ofFinite G
  exact ∑ g : G, D.conductorInt g • σ (MonoidAlgebra.of ℤ G g⁻¹)

/-- **The readings of the Stickelberger element at the level of the conductor**: for every
character `e` of the integral group ring, `ι (e θ)` is the analytic scalar `thetaValue` of the
Hilbert family at the level `𝔠𝔮` for the inverse character composed with the Artin map. -/
theorem thetaValue_conductorTheta [HasUnitSubStar E] (ι : PadicAlgCl p →+* ℂ)
    (e : B →ₐ[ℤ_[p]] PadicAlgCl p) :
    ι (e D.conductorTheta) = thetaValue p ((inverseCharacter e ι).comp D.rayToLayer) := by
  classical
  let := Fintype.ofFinite G
  set ηc : G →* ℂ := inverseCharacter e ι with hηc
  obtain ⟨y, hy, hf⟩ := D.exists_class_q
  -- the left side: the sum of the coefficients against the character
  have hL : ι (e D.conductorTheta) = ∑ g : G, D.conductorCoeff g * ηc g := by
    have h0 : D.conductorTheta = ∑ g : G, D.conductorInt g • σ (MonoidAlgebra.of ℤ G g⁻¹) := by
      unfold conductorTheta
      rfl
    rw [h0, map_sum, map_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [map_smul, Algebra.smul_def, map_mul, D.conductorInt_spec]
    rfl
  -- the smoothing factor
  have hshift : ∑ g : G, conductorZeta p b E (g * D.conductorFrob⁻¹) * ηc g =
      ηc D.conductorFrob * ∑ g : G, ηc g * conductorZeta p b E g := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight D.conductorFrob⁻¹) _ _ fun g ↦ ?_
    simp only [Equiv.coe_mulRight]
    rw [← mul_assoc, ← map_mul, mul_comm D.conductorFrob, inv_mul_cancel_right, mul_comm]
  have hW : ∑ g : G, D.conductorCoeff g * ηc g =
      (1 - (D.q.q : ℂ) * ηc D.conductorFrob) * ∑ g : G, ηc g * conductorZeta p b E g := by
    have h1 : ∑ g : G, D.conductorCoeff g * ηc g = ∑ g : G, ηc g * conductorZeta p b E g -
        (D.q.q : ℂ) * ∑ g : G, conductorZeta p b E (g * D.conductorFrob⁻¹) * ηc g := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun g _ ↦ by rw [conductorCoeff]; ring
    rw [h1, hshift]
    ring
  -- the sum is the value at `0` of the Hecke `L`-function of the character
  let ψ : RayIdealClass F 𝔠 h𝔠 →* ℂ := ηc.comp (conductorArtin p b E)
  let ρ := rayCharacterOfGroupCharacter F 𝔠 h𝔠 ψ.toHomUnits
  have hcoeff : ∀ I : Ideal (𝓞 F),
      ∑ g : G, ηc g * (rayFibreInd h𝔠 (conductorArtin p b E) g I : ℂ) = ρ I := by
    intro I
    rw [rayCharacterOfGroupCharacter_eq_weight]
    cases hI : rayIdealClass F 𝔠 h𝔠 I with
    | none => simp [rayFibreInd, rayWeight, hI]
    | some x =>
      simp only [rayFibreInd_of_class h𝔠 _ hI]
      rw [Finset.sum_eq_single (conductorArtin p b E x)]
      · simp [rayWeight, hI, ψ]
      · intro g _ hg
        rw [ite_eq_right (Ne.symm hg), Int.cast_zero, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
  have hWval : IsDirichletValue (fun I ↦ ρ I) 0 (∑ g : G, ηc g * conductorZeta p b E g) :=
    (IsDirichletValue.sum Finset.univ fun g _ ↦
      (isDirichletValue_conductorZeta g).const_mul (ηc g)).congr fun I _ ↦ hcoeff I
  have hodd : ηc (layerConjugation p E b) = -1 := by
    change ι (e (σ (MonoidAlgebra.of ℤ G (layerConjugation p E b)⁻¹))) = -1
    rw [inv_eq_of_mul_eq_one_right (layerConj_sq b), layerMinusSpecialization_conj, map_neg,
      map_one, map_neg, map_one]
  have hnp : ¬ρ.IsPrincipal := by
    intro hp
    obtain ⟨x, hx⟩ := ribetConductorArtin_surjective F layer h𝔠 (dvd_refl 𝔠)
      (layerConjugation p E b)
    have hI := rayIdealClass_rayClassRep h𝔠 x
    have hne : ¬(rayClassRep h𝔠 x = ⊥ ∨ rayClassRep h𝔠 x ⊔ 𝔠 ≠ ⊤) := fun h ↦ by
      rw [rayIdealClass_eq_none F 𝔠 h𝔠 _ h] at hI
      exact Option.some_ne_none x hI.symm
    have h1 := hp _ (fun h ↦ hne (Or.inl h)) (not_not.1 fun h ↦ hne (Or.inr h))
    rw [rayCharacterOfGroupCharacter_eq_weight] at h1
    simp only [rayWeight, MonoidHom.coe_mk, OneHom.coe_mk, hI, Option.map_some,
      Option.getD_some] at h1
    change ηc (conductorArtin p b E x) = 1 at h1
    rw [hx, hodd] at h1
    norm_num at h1
  have hL0 : entireRayHeckeL F ρ 0 = ∑ g : G, ηc g * conductorZeta p b E g := by
    rw [entireRayHeckeL_eq_of_isDirichletValue h𝔠 ρ zero_ne_one hWval, ite_eq_right hnp, one_mul]
  -- the right side
  have support := layerRibetConductor_support p E b
  have hqP : D.q.asIdeal ∉ above F p := fun hq ↦ D.away ((Ideal.span_singleton_le_iff_mem _).mp
    ((Ideal.mem_normalizedFactors_iff (mt Ideal.span_singleton_eq_bot.mp
      (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero))).mp (Multiset.mem_toFinset.mp hq)).2)
  have hray : D.rayToLayer = (conductorArtin p b E).comp
      (rayRestriction h𝔠 D.tameLevel_ne_zero (dvd_mul_right _ _)) :=
    (ribetConductorArtin_restrict F layer h𝔠 (dvd_refl 𝔠) D.tameLevel_ne_zero
      (dvd_mul_right _ _)).symm
  have pull : ηc.comp D.rayToLayer =
      ψ.comp (rayRestriction h𝔠 D.tameLevel_ne_zero (dvd_mul_right _ _)) := by
    rw [hray, ← MonoidHom.comp_assoc]
  have hwq : rayWeight ψ D.q.asIdeal = ηc D.conductorFrob := by
    simp [rayWeight, hy, hf, ψ]
  rw [hL, hW, pull, thetaValue_single_smoothing h𝔠
    (Ideal.prime_of_isPrime D.q.ne_bot D.q.isPrime) p support hqP, hL0, hwq]
  change _ = _ * (1 - (D.q.q : ℂ) * _)
  ring

/-- **The field `readings` of `ConeArithmetic.of_square`** (`D.thetaReadings M ι`) for a
presentation whose `theta` is the Stickelberger element at the level of the conductor. -/
theorem thetaReadings_of_theta_eq [HasUnitSubStar E] (M : D.Presentation)
    (hθ : M.theta = D.conductorTheta) (ι : PadicAlgCl p →+* ℂ) : D.thetaReadings M ι :=
  fun e ↦ hθ ▸ D.thetaValue_conductorTheta ι e

end LayerRibetDatum

end New.OddPart.SelmerLayer
