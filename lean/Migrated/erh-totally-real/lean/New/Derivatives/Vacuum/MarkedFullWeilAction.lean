import New.Derivatives.Vacuum.PhysicalCRTWeights
import New.Derivatives.Sharpness.TameResidueDisplacements
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # The signed finite Heisenberg operator on every CRT level vector -/

noncomputable section
open Matrix NumberField New.Space New.LevelPrimeJetImage
open scoped Classical
namespace New.GeneralLevelSurj

/-- Two linear group actions which agree up to a scalar on every vector in
a nonzero reading differ by a genuine character. -/
theorem exists_character_of_projectiveReading
    {R K I A V : Type*} [Semiring R] [Field K] [Group I]
    [AddCommMonoid A] [Module R A] [AddCommGroup V] [Module K V]
    (G : I →* Module.End R A) (T : I →* Module.End K V) (read : A → V)
    (v : A) (nz : read v ≠ 0) (proj : ∀ i, ∃ c : K, c ≠ 0 ∧ ∀ s, read (G i s) = c • T i (read s)) :
    ∃ χ : I →* Kˣ, ∀ i s, read (G i s) = (χ i : K) • T i (read s) := by
  choose c nonzero eq using proj
  have nonvan i : T i (read v) ≠ 0 := fun kill ↦ nz <| by
    have h := congrArg (T i⁻¹) kill
    simpa only [←mul_apply_eq_comp,←map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_zero] using h
  have one : c 1 = 1 := smul_left_injective K nz <| by
    simpa only [map_one,one_apply_eq_self,one_smul] using (eq 1 v).symm
  have mult i j : c (i*j) = c i*c j := smul_left_injective K (nonvan (i*j)) <| by
    change c (i*j) • T (i*j) (read v) = (c i*c j) • T (i*j) (read v)
    rw [←eq (i*j),G.map_mul,mul_apply_eq_comp,eq i,eq j,map_smul,smul_smul,T.map_mul,mul_apply_eq_comp]
  exact ⟨{ toFun := fun i ↦ Units.mk0 (c i) (nonzero i)
           map_one' := Units.ext one
           map_mul' := fun i j ↦ Units.ext (mult i j) },eq⟩

variable {E : Type} [Field E] [CMType E] [WeilData E] (𝔪 : Modulus E)

private def halfShift (u : Unit × Unit → Ô E) : Unit × Unit → 𝔸f E :=
  star (idem 𝔪.places • 𝔪.generator⁻¹.val • (↑) ∘ u)

omit [WeilData E] in
private theorem half_isotropic (u v : Unit × Unit → Ô E) :
    star (halfShift 𝔪 u) ⬝ᵥ halfShift 𝔪 v = 0 := by
  rw [halfShift,halfShift,star_star,star_smul,smul_dotProduct,dotProduct_smul,smul_smul,
    idem_mul_star 𝔪.isConjDisjoint_places,zero_smul]

private theorem half_vac (u : Unit × Unit → Ô E) :
    (rankOneModel (E := E)).finHeisenbergOp (halfShift 𝔪 u) rankOneModel.vacElem =
      modDatum (stdSpace E Unit) (stdSpace E Unit) 𝔪
        (fun t ↦ 𝔪.primAddChar (matrixToVec t ⬝ᵥ 𝔪.reduction ∘ u)) Fock.vacVector := by
  rw [rankOneModel.finHeisenbergOp_eq_rho_of_dotProduct_self_eq_zero (half_isotropic 𝔪 u u),modDatum_vacVector]
  have h := 𝔪.schrodingerOp_char_eq_translate_projOn rankOneModel (f := rankOneModel.vacElem) u
  rw [projOn_vacElem] at h
  exact h.symm

/-- The phases of the finite Heisenberg group vanish on the signed half
support, including between different residue representatives. -/
theorem tameWeil_add_on_vacuum (r d : Unit × Unit → 𝔪.ResidueRing) :
    (rankOneModel (E := E)).finHeisenbergOp (tameVacuumShift 𝔪 r)
      (rankOneModel.finHeisenbergOp (tameVacuumShift 𝔪 d) rankOneModel.vacElem) =
      rankOneModel.finHeisenbergOp (tameVacuumShift 𝔪 (r+d)) rankOneModel.vacElem := by
  let lift (x : Unit × Unit → 𝔪.ResidueRing) (i : Unit × Unit) := (𝔪.reduction_surjective (x i)).choose
  have reduce (x : Unit × Unit → 𝔪.ResidueRing) : 𝔪.reduction ∘ lift x = x :=
    funext fun i ↦ (𝔪.reduction_surjective (x i)).choose_spec
  change rankOneModel.finHeisenbergOp (halfShift 𝔪 (lift r))
    (rankOneModel.finHeisenbergOp (halfShift 𝔪 (lift d)) rankOneModel.vacElem) =
    rankOneModel.finHeisenbergOp (halfShift 𝔪 (lift (r+d))) rankOneModel.vacElem
  rw [Space.finHeisenbergOp_finHeisenbergOp,half_isotropic,mul_zero,AddChar.map_zero_eq_one,one_smul]
  have add : halfShift 𝔪 (lift r) + halfShift 𝔪 (lift d) = halfShift 𝔪 (lift r+lift d) := by
    ext i w
    simp [halfShift,Function.comp_def,mul_add]
  rw [add,half_vac,half_vac,reduce]
  have rd : 𝔪.reduction ∘ (lift r+lift d) = r+d := by
    funext i
    exact (map_add 𝔪.reduction _ _).trans (congrArg₂ (·+·) (congrFun (reduce r) i) (congrFun (reduce d) i))
  rw [rd]

variable {p : ℕ} [Fact p.Prime] [PadicPlace p] {X Y Z : Type} [CommRing X] [CommRing Y] [CommRing Z]
    [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {e : 𝔪.ResidueRing ≃+* (X × Y) × Z}

/-- The signed vacuum is cyclic for the finite CRT translations. -/
theorem CRTWeilLevelBundle.ext_on_vacuum_orbit (T : CRTWeilLevelBundle (p := p) 𝔪 e)
    {A : Type} [AddCommMonoid A] [Module ℂ A] (L K : levelIndicatorSpan 𝔪 →ₗ[ℂ] A)
    (orbit : ∀ u, L (T.action u (levelProjection 𝔪 rankOneModel.vacElem)) =
      K (T.action u (levelProjection 𝔪 rankOneModel.vacElem))) : L = K := by
  apply T.basis.ext
  rintro ⟨x,z⟩
  rw [T.basis_eq_mean_action,map_smul,map_smul,map_sum,map_sum]
  apply congrArg (_ • ·)
  exact Finset.sum_congr rfl fun h _ ↦ (L.map_smul _ _).trans
    ((congrArg (_ • ·) (orbit (x,h))).trans (K.map_smul _ _).symm)

/-- The action of a CRT Weil bundle agrees with the literal finite
Heisenberg operator on the whole indicator space. The orbit of the signed
vacuum spans this space by the native Fourier formula for its weight basis. -/
theorem CRTWeilLevelBundle.action_all
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {X Y Z : Type} [CommRing X] [CommRing Y] [CommRing Z]
    [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {e : 𝔪.ResidueRing ≃+* (X × Y) × Z} (T : CRTWeilLevelBundle (p := p) 𝔪 e)
    (y : (Multiplicative X × Multiplicative Y) × Multiplicative Z)
    (v : levelIndicatorSpan 𝔪) :
    ((T.action y v : levelIndicatorSpan 𝔪) : 𝒮 (rankOneModel (E := E))) =
      rankOneModel.finHeisenbergOp (tameVacuumShift 𝔪 (fun _ : Unit × Unit ↦
        e.symm ((Multiplicative.toAdd y.1.1,Multiplicative.toAdd y.1.2),Multiplicative.toAdd y.2))) v.val := by
  let label (u : (Multiplicative X × Multiplicative Y) × Multiplicative Z) (_ : Unit × Unit) :=
    e.symm ((Multiplicative.toAdd u.1.1,Multiplicative.toAdd u.1.2),Multiplicative.toAdd u.2)
  let W := rankOneModel (E := E)
  let vac := levelProjection 𝔪 W.vacElem
  let H := W.finHeisenbergOp (tameVacuumShift 𝔪 (label y))
  let L := (levelIndicatorSpan 𝔪).subtype.comp (T.action y)
  let K := H.toLinearMap.comp (levelIndicatorSpan 𝔪).subtype
  have orbit u : L (T.action u vac) = K (T.action u vac) := by
    change ((T.action y (T.action u vac) : _) : 𝒮 W) = H (T.action u vac).val
    rw [← mul_apply_eq_comp,← map_mul,T.action_vac,T.action_vac]
    have law : label (y*u) = label y + label u := funext fun _ ↦ e.symm.map_add _ _
    change W.finHeisenbergOp (tameVacuumShift 𝔪 (label (y*u))) W.vacElem =
      W.finHeisenbergOp (tameVacuumShift 𝔪 (label y)) (W.finHeisenbergOp (tameVacuumShift 𝔪 (label u)) W.vacElem)
    rw [law]
    exact (tameWeil_add_on_vacuum 𝔪 (label y) (label u)).symm
  exact LinearMap.congr_fun (T.ext_on_vacuum_orbit 𝔪 L K orbit) v

/-- The rational representatives are additive in the period lattice quotient. -/
theorem tameRepresentative_add_period (r d : Unit × Unit → 𝔪.ResidueRing) :
    let γ := tameRepresentative (stdSpace E Unit) (stdSpace E Unit) 𝔪
    γ (r+d)-(γ r+γ d) ∈ idealLattice E (Unit × Unit) := by
  intro γ
  apply mem_idealLattice.mpr
  rw [map_sub,map_add]
  apply torsionClass_eq_iff.mp
  rw [map_add]
  exact (tameRepresentative_class _ _ 𝔪 _).trans <|
    ((tameResidueClass 𝔪).map_add _ _).trans <| congrArg₂ (·+·)
      (tameRepresentative_class _ _ 𝔪 _).symm (tameRepresentative_class _ _ 𝔪 _).symm

/-- Every complex character of the rank-one residue labels is the commutator
with an integral period, evaluated on the actual signed representatives. -/
theorem exists_period_tameCharacter (ψ : AddChar 𝔪.ResidueRing ℂ) :
    ∃ r : idealLattice E (Unit × Unit), ∀ h : 𝔪.ResidueRing,
      ratPhase r.val (-(tameRepresentative (stdSpace E Unit) (stdSpace E Unit) 𝔪 (fun _ ↦ h))) = ψ h := by
  let γ (h : 𝔪.ResidueRing) := tameRepresentative (stdSpace E Unit) (stdSpace E Unit) 𝔪 (fun _ ↦ h)
  have congrPhase (r : idealLattice E (Unit × Unit)) {a b : Unit × Unit → E}
      (h : a-b ∈ idealLattice E (Unit × Unit)) : ratPhase r.val a = ratPhase r.val b := by
    calc
      _ = ratPhase r.val ((a-b)+b) := by rw [sub_add_cancel]
      _ = _ := by rw [ratPhase_add_right, (mem_idealLattice_iff_ratPhase.mp r.property) _ h, one_mul]
  have add (a b : 𝔪.ResidueRing) : γ (a+b)-(γ a+γ b) ∈ idealLattice E (Unit × Unit) :=
    tameRepresentative_add_period 𝔪 (fun _ ↦ a) (fun _ ↦ b)
  have zero : γ 0 ∈ idealLattice E (Unit × Unit) := by
    have h := add 0 0
    rw [add_zero, show γ 0 - (γ 0 + γ 0) = -γ 0 by abel, neg_mem_iff] at h
    exact h
  let χ (r : idealLattice E (Unit × Unit)) : AddChar 𝔪.ResidueRing ℂ :=
    { toFun := fun h ↦ ratPhase r.val (-γ h)
      map_zero_eq_one' := (mem_idealLattice_iff_ratPhase.mp r.property) _ (neg_mem zero)
      map_add_eq_mul' := fun a b ↦ (congrPhase r (a := -γ (a+b)) (b := -γ a + -γ b) (by
        rw [← neg_add, neg_sub_neg, ← neg_sub (γ (a+b))]
        exact neg_mem (add a b))).trans (ratPhase_add_right _ _ _) }
  let f : idealLattice E (Unit × Unit) →+ AddChar 𝔪.ResidueRing ℂ :=
    AddMonoidHom.mk' χ fun r s ↦ AddChar.ext _ _ fun x ↦ ratPhase_add_left r.val s.val (-γ x)
  let ev (a : 𝔪.ResidueRing) : AddChar f.range ℂ :=
    (AddChar.doubleDualEmb a).compAddMonoidHom f.range.subtype
  have inj : Function.Injective ev := by
    intro a b h
    have sep (r : idealLattice E (Unit × Unit)) : ratPhase r.val (-γ a) = ratPhase r.val (-γ b) :=
      congrArg (fun φ : AddChar f.range ℂ ↦ φ ⟨f r, r, rfl⟩) h
    have eqn : γ a - γ b ∈ idealLattice E (Unit × Unit) := by
      apply mem_idealLattice_iff_ratPhase.mpr
      intro r hr
      apply mul_right_cancel₀ (show ratPhase (-r) (-γ a) ≠ 0 from Complex.exp_ne_zero _)
      rw [one_mul, ratPhase_swap r, ← ratPhase_add_right, show (γ a - γ b) + -γ a = -γ b by abel]
      exact (sep ⟨-r,neg_mem hr⟩).symm
    exact congrFun (tameRepresentative_eq_of_sub_mem (stdSpace E Unit) (stdSpace E Unit) 𝔪 eqn) ((),())
  have bound := Fintype.card_le_of_injective ev inj
  rw [AddChar.card_eq] at bound
  have onto : Function.Surjective ((↑) : f.range → AddChar 𝔪.ResidueRing ℂ) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨Subtype.val_injective, (Fintype.card_le_of_injective _ Subtype.val_injective).antisymm
        (AddChar.card_eq.trans_le bound)⟩ |>.surjective
  obtain ⟨v,hv⟩ := onto ψ
  obtain ⟨r,hr⟩ := v.property
  exact ⟨r, fun x ↦ congrArg (fun φ : AddChar 𝔪.ResidueRing ℂ ↦ φ x) (hr.trans hv)⟩


/-- The geometric period lattice realizes a character prescribed on all three CRT factors. -/
theorem exists_period_crtCharacter {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (e : 𝔪.ResidueRing ≃+* (A × B) × C)
    (χ : (Multiplicative A × Multiplicative B) × Multiplicative C →* ℂˣ) :
    ∃ r : idealLattice E (Unit × Unit), ∀ (x : Multiplicative A × Multiplicative B) (h : Multiplicative C),
      ratPhase r.val (-(tameRepresentative (stdSpace E Unit) (stdSpace E Unit) 𝔪
        (fun _ ↦ e.symm ((x.1.toAdd,x.2.toAdd),h.toAdd)))) = χ (x,h) := by
  let lab (t : 𝔪.ResidueRing) := ((Multiplicative.ofAdd (e t).1.1, Multiplicative.ofAdd (e t).1.2),
    Multiplicative.ofAdd (e t).2)
  let ψ : AddChar 𝔪.ResidueRing ℂ :=
    { toFun := fun t ↦ (χ (lab t) : ℂ)
      map_zero_eq_one' := by
        simp [lab]
        exact χ.map_one
      map_add_eq_mul' := fun a b ↦ by
        have eqn : lab (a+b) = lab a * lab b := by simp only [lab, map_add]; rfl
        rw [eqn]
        exact congrArg Units.val (χ.map_mul _ _) }
  obtain ⟨r,hr⟩ := exists_period_tameCharacter 𝔪 ψ
  exact ⟨r,fun x h ↦ (hr _).trans (by simp [ψ,lab])⟩

/-- An integral period realizes the prescribed character on the third CRT
factor and is trivial on the two other factors, with the signed Weil convention. -/
theorem exists_period_tameCharacter_crt {X Y Z : Type} [CommRing X] [CommRing Y] [CommRing Z]
    (e : 𝔪.ResidueRing ≃+* (X × Y) × Z) (ψ : Multiplicative Z →* ℂˣ) :
    ∃ r : idealLattice E (Unit × Unit), ∀ (x : X) (y : Y) (z : Z),
      ratPhase r.val (-(tameRepresentative (stdSpace E Unit) (stdSpace E Unit) 𝔪
        (fun _ ↦ e.symm ((x,y),z)))) = ψ (Multiplicative.ofAdd z) := by
  let χ : AddChar 𝔪.ResidueRing ℂ :=
    { toFun := fun h ↦ (ψ (Multiplicative.ofAdd (e h).2) : ℂ)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := by
        intro a b
        rw [map_add]
        exact congrArg Units.val (ψ.map_mul (Multiplicative.ofAdd (e a).2) (Multiplicative.ofAdd (e b).2)) }
  obtain ⟨r,hr⟩ := exists_period_tameCharacter 𝔪 χ
  exact ⟨r, fun x y z ↦ (hr _).trans (by simp [χ])⟩

private theorem CRTWeilLevelBundle.reduced_tameOrthogonality (T : CRTWeilLevelBundle (p := p) 𝔪 e)
    (x y : Multiplicative Y) :
    let R := embValRing (p := p)
    let red := IsLocalRing.residue R
    ∑ ξ, red (T.χ ξ x : R) * red ((T.χ ξ y)⁻¹ : Rˣ) =
      if x = y then (Fintype.card (Multiplicative Y) : IsLocalRing.ResidueField R) else 0 := by
  intro R red
  simpa only [map_sum,map_mul,apply_ite,map_natCast,map_zero] using congrArg red (T.orth x y)

/-- Integral periods realize the tame character table on the entire signed
CRT label. After reduction its columns still distinguish all tame labels. -/
theorem CRTWeilLevelBundle.exists_separating_tame_periods (T : CRTWeilLevelBundle (p := p) 𝔪 e)
    (ht : ¬ p ∣ Fintype.card (Multiplicative Y)) :
    let R := embValRing (p := p)
    ∃ r : Multiplicative Y → idealLattice E (Unit × Unit),
      (∀ (ξ : Multiplicative Y) (a : X) (t : Multiplicative Y) (h : Z),
        integralPhase (O := R) (r ξ).val (-(tameRepresentative (stdSpace E Unit) (stdSpace E Unit) 𝔪
          (fun _ ↦ e.symm ((a,t.toAdd),h)))) = T.χ ξ t) ∧
      Function.Injective (fun t : Multiplicative Y ↦ fun ξ ↦ IsLocalRing.residue R (T.χ ξ t : R)) := by
  intro R
  let κ := IsLocalRing.ResidueField R
  let red := IsLocalRing.residue R
  let χ (ξ : Multiplicative Y) : AddChar 𝔪.ResidueRing ℂ :=
    { toFun := fun b ↦ algebraMap R ℂ (T.χ ξ (Multiplicative.ofAdd (e b).1.2) : R)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := by
        intro a b
        rw [map_add]
        change algebraMap R ℂ ((T.χ ξ (Multiplicative.ofAdd (e a).1.2 * Multiplicative.ofAdd (e b).1.2)) : R) = _
        rw [map_mul,Units.val_mul,map_mul] }
  choose r hr using fun ξ ↦ exists_period_tameCharacter 𝔪 (χ ξ)
  refine ⟨r, ?_, ?_⟩
  · intro ξ a t h
    apply Units.ext
    apply IsFractionRing.injective R ℂ
    rw [integralPhase_spec,hr]
    simp [χ]
  · intro x y eqn
    by_contra ne
    have : CharP κ p := ERH.VacuumDescent.CubicalFibreModel.charP_placeResidue p
    apply ht ((CharP.cast_eq_zero_iff κ p _).mp ?_)
    calc
      (Fintype.card (Multiplicative Y) : κ) =
          ∑ ξ, red (T.χ ξ y : R) * red ((T.χ ξ y)⁻¹ : Rˣ) := by
            exact ((T.reduced_tameOrthogonality 𝔪 y y).trans (ite_eq_left rfl)).symm
      _ = ∑ ξ, red (T.χ ξ x : R) * red ((T.χ ξ y)⁻¹ : Rˣ) :=
        Finset.sum_congr rfl fun ξ _ ↦ congrArg (· * _) (congrFun eqn ξ).symm
      _ = 0 := by simpa only [ite_eq_right ne] using T.reduced_tameOrthogonality 𝔪 x y

/-- Every linear relation between reduced tame rows vanishes in each row.
The operators can be taken at the integral periods realizing the tame characters. -/
theorem CRTWeilLevelBundle.eq_zero_of_tame_period_relation (T : CRTWeilLevelBundle (p := p) 𝔪 e)
    (ht : ¬ p ∣ Fintype.card (Multiplicative Y)) :
    let R := embValRing (p := p)
    let κ := IsLocalRing.ResidueField R
    ∀ {V : Type*} [AddCommGroup V] [Module κ V] (A : Multiplicative Y → Module.End κ V) (v : Multiplicative Y → V),
      (∀ ξ t, A ξ (v t) = IsLocalRing.residue R (T.χ ξ t : R) • v t) →
      ∑ t, v t = 0 → ∀ t, v t = 0 := by
  intro R κ V _ _ A v eigen rel t
  let red := IsLocalRing.residue R
  have : CharP κ p := ERH.VacuumDescent.CubicalFibreModel.charP_placeResidue p
  have nz : (Fintype.card (Multiplicative Y) : κ) ≠ 0 := fun h ↦ ht ((CharP.cast_eq_zero_iff κ p _).mp h)
  have project : ∑ ξ, red ((T.χ ξ t)⁻¹ : Rˣ) • A ξ (∑ x, v x) =
      (Fintype.card (Multiplicative Y) : κ) • v t := by
    simp_rw [map_sum,Finset.smul_sum,eigen,smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    calc
      _ = ∑ x : Multiplicative Y, (if x = t then (Fintype.card (Multiplicative Y) : κ) else 0) • v x := by
        apply Finset.sum_congr rfl
        intro x _
        congr 1
        simpa only [mul_comm] using T.reduced_tameOrthogonality 𝔪 x t
      _ = _ := by simp [ite_smul]
  rw [rel] at project
  exact (smul_eq_zero.mp (by simpa only [map_zero,smul_zero,Finset.sum_const_zero] using project.symm)).resolve_left nz


/-- Moving an integral CM scalar from a period to its signed residue label introduces
no conjugation: the adjoint of the period pairing cancels the conjugation of the label. -/
theorem period_tameCharacter_smul (r : idealLattice E (Unit × Unit)) (a : 𝓞 E) (h : 𝔪.ResidueRing) :
    let γ (x : 𝔪.ResidueRing) := tameRepresentative (stdSpace E Unit) (stdSpace E Unit) 𝔪 (fun _ ↦ x)
    ratPhase ((a : E) • r.val) (-γ h) = ratPhase r.val (-γ (Ideal.Quotient.mk 𝔪.ideal a * h)) := by
  intro γ
  have diff : γ (Ideal.Quotient.mk 𝔪.ideal a * h) - (star (a : E)) • γ h ∈ idealLattice E (Unit × Unit) := by
    apply mem_idealLattice.mpr
    rw [map_sub]
    apply torsionClass_eq_iff.mp
    have scaled : finiteImage (star (a : E) • γ h) = (star a) • finiteImage (γ h) := by rw [map_smul]; rfl
    rw [scaled,map_smul,tameRepresentative_class,tameRepresentative_class]
    exact tameResidueClass_mul 𝔪 a (fun _ : Unit × Unit ↦ h)
  have t := ratPhase_smul_left (star (a : E)) r.val (-γ h)
  rw [star_star,smul_neg] at t
  rw [t, ← one_mul (ratPhase r.val (-γ (Ideal.Quotient.mk 𝔪.ideal a * h))),
    ← (mem_idealLattice_iff_ratPhase.mp r.property _ diff),← ratPhase_add_right]
  congr 1
  abel

/-- The primitive modulus character restricts to a perfect pairing on the first
CRT factor. Its label is precisely the multiplication parameter in the period formula. -/
theorem firstCRT_periodCharacters {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Fintype A] (e : 𝔪.ResidueRing ≃+* (A × B) × C) :
    ∃ v : A ≃+ AddChar A ℂ, ∀ x y, v x y = 𝔪.primAddChar (e.symm ((x*y,0),0)) := by
  let d : A →+ 𝔪.ResidueRing :=
    { toFun a := e.symm ((a,0),0)
      map_zero' := e.symm.map_zero
      map_add' a b := by simpa using e.symm.map_add ((a,0),0) ((b,0),0) }
  let χ (x : A) : AddChar A ℂ :=
    { toFun y := 𝔪.primAddChar (d (x*y))
      map_zero_eq_one' := by rw [mul_zero,d.map_zero,AddChar.map_zero_eq_one]
      map_add_eq_mul' a b := by rw [mul_add,d.map_add,AddChar.map_add_eq_mul] }
  let v : A →+ AddChar A ℂ := AddMonoidHom.mk' χ fun a b ↦ AddChar.ext _ _ fun x ↦ by
    change 𝔪.primAddChar (d ((a+b)*x)) = 𝔪.primAddChar (d (a*x)) * 𝔪.primAddChar (d (b*x))
    rw [add_mul,d.map_add,AddChar.map_add_eq_mul]
  have inj : Function.Injective v := (injective_iff_map_eq_zero _).mpr fun x hx ↦ by
    by_contra ne
    have dn : d x ≠ 0 := by
      intro z
      apply ne
      simpa [d] using congrArg (fun r : 𝔪.ResidueRing ↦ (e r).1.1) (z.trans d.map_zero.symm)
    apply 𝔪.isPrimitive_primAddChar dn
    ext y
    have vanish : 𝔪.primAddChar (d (x*(e y).1.1)) = 1 := congrArg (fun f : AddChar A ℂ ↦ f (e y).1.1) hx
    have prod : d x * y = d (x*(e y).1.1) := by
      apply e.injective
      change e (d x * y) = e (e.symm ((_,0),0))
      rw [map_mul,e.apply_symm_apply,show e (d x) = ((x,0),0) from e.apply_symm_apply _]
      exact Prod.ext (Prod.ext rfl (zero_mul _)) (zero_mul _)
    rw [AddChar.mulShift_apply,prod]
    exact vanish
  have bij : Function.Bijective v := (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,AddChar.card_eq.symm⟩
  exact ⟨AddEquiv.ofBijective v bij,fun _ _ ↦ rfl⟩

open stdLattice in
/-- The actual Bézout lift is adjoint-killed, and its rational Heisenberg
operator agrees on every level vector with the prescribed finite CRT action. -/
theorem CRTWeilLevelBundle.exists_adjointRationalAction (T : CRTWeilLevelBundle (p := p) 𝔪 e)
    (b : 𝓞 E) (modulus : 𝔪.ideal = Ideal.span {b}) (cop : IsCoprime b (star b)) :
    ∃ a : 𝓞 E, IsUnit (Ideal.Quotient.mk 𝔪.ideal (star a)) ∧ ∀ r : Unit × Unit → 𝔪.ResidueRing,
      let γ := tameRepresentative (stdSpace E Unit) (stdSpace E Unit) 𝔪 r
      let y := (a : E) • γ
      (star b : E) • y ∈ idealLattice E (Unit × Unit) ∧
      (b : E) • y - γ ∈ idealLattice E (Unit × Unit) ∧
      ∀ v : levelIndicatorSpan 𝔪, rankOneModel.finHeisenbergOp (finiteImage ((b : E) • y)) v.val =
        rankOneModel.finHeisenbergOp (tameVacuumShift 𝔪 r) v.val := by
  obtain ⟨a,c,bez⟩ := cop
  let W := rankOneModel (E := E)
  let m : 𝓞 E →+* 𝔸f E := (algebraMap E (𝔸f E)).comp (algebraMap (𝓞 E) E)
  let rep := tameRepresentative (stdSpace E Unit) (stdSpace E Unit) 𝔪
  let S := tameVacuumShift (N := Unit × Unit) 𝔪
  have allInt (v : 𝓞 E) : m v ∈ Ô E := coe_mem_Ô v
  have mapStar (v : 𝓞 E) : m (star v) = star (m v) := (star_algebraMap_finAdele (v : E)).symm
  have mapSmul (v : 𝓞 E) (x : Unit × Unit → E) : finiteImage ((v : E) • x) = m v • finiteImage x := by
    rw [map_smul,← algebraMap_smul (𝔸f E)]
    rfl
  have diff r : finiteImage (rep r) - S r ∈ stdLattice E (Unit × Unit) :=
    (exists_finiteImage_approx W.vacElem_mem_finitePart (S r)).choose_spec.1
  have clear r : (star b : E) • rep r ∈ idealLattice E (Unit × Unit) :=
    tameRepresentative_cleared (stdSpace E Unit) (stdSpace E Unit) 𝔪 b modulus r
  have clearS r : m (star b) • S r ∈ stdLattice E (Unit × Unit) := by
    have rat := mem_idealLattice.mp (clear r)
    rw [← coe_star_ringOfIntegers,mapSmul (star b)] at rat
    have subt := sub_mem rat (smul_mem_stdLattice (allInt (star b)) (diff r))
    simpa only [smul_sub,sub_sub_cancel] using subt
  have isotr r d : star (S d) ⬝ᵥ S r = 0 :=
    half_isotropic 𝔪 (fun i ↦ (𝔪.reduction_surjective (d i)).choose) (fun i ↦ (𝔪.reduction_surjective (r i)).choose)
  have coeff : b*a-1 = -c*star b := by linear_combination bez
  have unit : IsUnit (Ideal.Quotient.mk 𝔪.ideal (star a)) := by
    let q := Ideal.Quotient.mk 𝔪.ideal
    have zero : q b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (modulus ▸ Ideal.subset_span (by simp))
    have h := congrArg (fun t : 𝓞 E ↦ q (star t)) bez
    simp only [star_add, star_mul', star_star, map_add, map_mul, zero, mul_zero, add_zero,
      star_one, map_one] at h
    exact ⟨Units.mkOfMulEqOne _ _ h, rfl⟩
  refine ⟨a,unit,fun r ↦ ?_⟩
  intro γ y
  have adj : (star b : E) • y ∈ idealLattice E (Unit × Unit) := by
    change (star b : E) • ((a : E) • rep r) ∈ _
    rw [smul_comm]
    exact smul_mem_idealLattice (coe_mem_Ô a) (clear r)
  have source : (b : E) • y - γ ∈ idealLattice E (Unit × Unit) := by
    change (b : E) • ((a : E) • rep r) - rep r ∈ _
    rw [← mul_smul,show ((b:E)*a) • rep r-rep r = (((b:E)*a)-1) • rep r by rw [sub_smul,one_smul]]
    have eq := congrArg (fun d : 𝓞 E ↦ (d : E)) coeff
    change (b : E) * a - 1 = - (c : E) * (star b : E) at eq
    rw [eq,mul_smul,neg_smul,neg_mem_iff]
    exact smul_mem_idealLattice (coe_mem_Ô c) (clear r)
  refine ⟨adj,source,?_⟩
  let k := finiteImage ((b : E) • y) - S r
  have kin : k ∈ stdLattice E (Unit × Unit) := by
    have sum := add_mem (mem_idealLattice.mp source) (diff r)
    simpa only [map_sub,sub_add_sub_cancel,γ,rep,k] using sum
  have decomp : k = m (b*a) • (finiteImage (rep r)-S r) + (m (b*a)-1) • S r := by
    change finiteImage ((b : E) • ((a : E) • rep r)) - S r = _
    rw [mapSmul,mapSmul,smul_smul,map_mul,smul_sub,sub_smul,one_smul]
    abel
  have pairing d : star (S d) ⬝ᵥ k ∈ Ô E := by
    have test := star_dotProduct_mem (diff r) (clearS d)
    rw [star_smul,mapStar,star_star,smul_dotProduct] at test
    rw [decomp,dotProduct_add,dotProduct_smul,dotProduct_smul,isotr,smul_zero,add_zero,map_mul]
    change (m b * m a) * _ ∈ Ô E
    rw [mul_comm (m b),mul_assoc]
    exact mul_mem (allInt a) test
  have same (v : levelIndicatorSpan 𝔪) : W.finHeisenbergOp k v.val = v.val := by
    let L := (W.finHeisenbergOp k).toLinearMap.comp (levelIndicatorSpan 𝔪).subtype
    apply LinearMap.congr_fun (T.ext_on_vacuum_orbit 𝔪 L (levelIndicatorSpan 𝔪).subtype ?_) v
    intro u
    change W.finHeisenbergOp k (T.action u _).val = (T.action u _).val
    rw [T.action_vac,W.finHeisenbergOp_comm,selfDualAddChar_eq_one_of_mem (pairing _),one_smul,W.finHeisenbergOp_vacElem kin]
  intro v
  have kpair : star k ⬝ᵥ S r ∈ Ô E := by simpa [star_dotProduct, dotProduct_comm] using star_mem_Ô (pairing r)
  have mulop := W.finHeisenbergOp_finHeisenbergOp (S r) k v.val
  rw [selfDualAddChar_eq_one_of_mem (mul_mem (star_mem_Ô traceOneAdele_mem) kpair),one_smul,same v] at mulop
  have arg : S r+k = finiteImage ((b : E) • y) := add_sub_cancel _ _
  exact arg ▸ mulop.symm

end New.GeneralLevelSurj

namespace New.GeneralLevelSurj

open CategoryTheory AlgebraicGeometry New.Variety New.DiagonalizableSectionWeights

/-- An integral character twist of a full geometric row is removed by one
group-algebra monomial. Its Fourier coefficients are the unscaled CRT vectors. -/
theorem CRTWeilLevelBundle.weights_of_twisted_row
    {E : Type} [Field E] [CMType E] [WeilData E] {p : ℕ} [Fact p.Prime] [PadicPlace p] {𝔪 : Modulus E}
    {X Y B : Type} [CommRing X] [CommRing Y] [CommRing B] [Fintype X] [Fintype Y] [Fintype B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq B] {e : 𝔪.ResidueRing ≃+* (X × Y) × B}
    (T : CRTWeilLevelBundle (p := p) 𝔪 e) :
    let R := embValRing (p := p)
    let H := Multiplicative B
    let I := Multiplicative X × Multiplicative Y
    let C := MonoidAlgebra R (H →* ℂˣ)
    ∀ {A : Over (Spec (.of R))} {Z : Over (Spec (.of C))}
      (j : Z.left ⟶ A.left) (cart : IsPullback j Z.hom A.hom (specMap (algebraMap R C)))
      {J : Type} (L : LineBundle A.left J) (read : L.H0 R →ₛₗ[algebraMap R ℂ] levelIndicatorSpan 𝔪)
      (x : I) (χ : I × H →* Rˣ) (S : (L.pull j).H0 C),
      (∀ h : H, read (sectionAtCharacter j cart L (integralEvaluation h) S) =
        (((χ (x,h) : R) : ℂ)) • T.action (x,h) (levelProjection 𝔪 rankOneModel.vacElem)) →
      ∀ w : H, ∃ v : L.H0 R, read v = T.basis (x,w) := by
  intro R H I C A Z j cart J L read x χ S row
  let ψ : H →* ℂˣ := (Units.map (algebraMap R ℂ).toMonoidHom).comp (χ.comp (MonoidHom.inr I H))
  let k : C := MonoidAlgebra.single ψ⁻¹ ((χ (x,1))⁻¹ : Rˣ)
  have scalar (h : H) : MonoidAlgebra.lift R R _ (integralEvaluation (p := p) h) k =
      ((χ (x,h))⁻¹ : Rˣ) := by
    apply Subtype.ext
    have mult := χ.map_mul (x,1) (1,h)
    simp only [Prod.mk_mul_mk,mul_one,one_mul] at mult
    have inv (v : Rˣ) : (((v : R) : ℂ))⁻¹ = (((v⁻¹ : Rˣ) : R) : ℂ) :=
      (Units.val_inv_eq_inv_val ((Units.map (algebraMap R ℂ).toMonoidHom) v)).symm
    simp [k, integralEvaluation, ψ, mult, inv, mul_comm]
  have exactRow (h : H) :
      ((read (sectionAtCharacter j cart L (integralEvaluation h) (k • S)) : levelIndicatorSpan 𝔪) :
        𝒮 (rankOneModel (E := E))) =
        (rankOneModel (E := E)).finHeisenbergOp (tameVacuumShift 𝔪 (fun _ : Unit × Unit ↦
          e.symm ((x.1.toAdd,x.2.toAdd),h.toAdd))) (rankOneModel (E := E)).vacElem := by
    have value : sectionAtCharacter j cart L (integralEvaluation h) (k • S) =
        (((χ (x,h))⁻¹ : Rˣ) : R) • sectionAtCharacter j cart L (integralEvaluation h) S := by
      simp only [sectionAtCharacter, map_smulₛₗ]
      rw [show (MonoidAlgebra.lift R R _ (integralEvaluation (p := p) h)).toRingHom k = _ from scalar h]
    rw [value, map_smulₛₗ, row, smul_smul]
    change (((algebraMap R ℂ) (((χ (x,h))⁻¹ : Rˣ) : R)) * (algebraMap R ℂ) ((χ (x,h) : Rˣ) : R)) • _ = _
    rw [← map_mul, Units.inv_mul, map_one, one_smul]
    exact T.action_vac (x,h)
  exact fun w ↦ ⟨_, T.generic_weightSection j cart L read x (k • S) exactRow w⟩

/-- A wild first-factor translation permutes the reductions of the actual
integral basis lifts. Its integral character twist disappears in residue
characteristic `p`. -/
theorem CRTWeilLevelBundle.reduction_perm_of_twisted_reading
    {E : Type} [Field E] [CMType E] [WeilData E] {p : ℕ} [Fact p.Prime] [PadicPlace p] {𝔪 : Modulus E}
    {X Y Z : Type} [CommRing X] [CommRing Y] [CommRing Z] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] {e : 𝔪.ResidueRing ≃+* (X × Y) × Z}
    (T : CRTWeilLevelBundle (p := p) 𝔪 e) :
    let R := embValRing (p := p)
    let I := (Multiplicative X × Multiplicative Y) × Multiplicative Z
    ∀ {A : Type*} [AddCommMonoid A] [Module R A] {V : Type*} [AddCommMonoid V]
      [Module (IsLocalRing.ResidueField R) V]
      (read : A →ₛₗ[algebraMap R ℂ] levelIndicatorSpan 𝔪), Function.Injective read →
      ∀ (sec : I → A), (∀ i, read (sec i) = T.basis i) →
      ∀ (ρ : I →* Module.End R A) (χ : I →* Rˣ),
      (∀ i v, read (ρ i v) = (((χ i : R) : ℂ)) • T.action i (read v)) →
      ∀ (red : A →ₛₗ[IsLocalRing.residue R] V) (h : Multiplicative X), h ^ p = 1 →
      ∀ (a : Multiplicative X) (x : Multiplicative Y) (z : Multiplicative Z),
        red (ρ ((h, 1), 1) (sec ((a, x), z))) = red (sec ((h * a, x), z)) := by
  intro R I A _ _ V _ _ read inj sec basis ρ χ phase red h hp a x z
  let u : I := ((h, 1), 1)
  have actual : ρ u (sec ((a, x), z)) = (χ u : R) • sec ((h * a, x), z) := by
    apply inj
    rw [phase, map_smulₛₗ, basis, basis, T.perm]
    rfl
  have power : u ^ p = 1 := by
    change ((h ^ p, (1 : Multiplicative Y) ^ p), (1 : Multiplicative Z) ^ p) = ((1, 1), 1)
    simp [hp]
  let : CharP (IsLocalRing.ResidueField R) p := ERH.VacuumDescent.CubicalFibreModel.charP_placeResidue p
  have trivial : IsLocalRing.residue R (χ u : R) = 1 := by
    apply (frobenius (IsLocalRing.ResidueField R) p).injective
    change IsLocalRing.residue R (χ u : R) ^ p = 1 ^ p
    rw [← map_pow, ← Units.val_pow_eq_pow_val, ← χ.map_pow, power, χ.map_one, Units.val_one, map_one, one_pow]
  rw [actual, red.map_smulₛₗ, trivial, one_smul]

end New.GeneralLevelSurj
