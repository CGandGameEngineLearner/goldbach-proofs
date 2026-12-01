import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import New.Derivatives.Vacuum.DivisionThetaPairing
import New.Derivatives.Vacuum.SymplecticDivisionBasis

/-! # The rational division quotient of the physical signed lattice -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField New Module
open scoped MonoidalCategory Pointwise

namespace ERH.VacuumDescent.CubicalFibreModel

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {S : M.chart → PointFn M.X} {p N : ℕ} [Fact p.Prime] [PadicPlace p]

/-- Rational vectors whose N-multiple belongs to the signed period lattice. -/
abbrev DivisionLattice (E : Type) [Field E] [CMType E] [WeilData E] (N : ℕ) :=
  (idealLattice E Unit).comap (DistribSMul.toAddMonoidHom _ (N : E))

/-- Division labels modulo the actual period lattice. -/
abbrev DivisionClasses (E : Type) [Field E] [CMType E] [WeilData E] (N : ℕ) :=
  DivisionLattice E N ⧸ (idealLattice E Unit).addSubgroupOf (DivisionLattice E N)

instance : Module (ZMod N) (DivisionClasses E N) :=
  QuotientAddGroup.zmodModule fun x ↦ by
    change N • (x.val : Unit → E) ∈ idealLattice E Unit
    rw [← Nat.cast_smul_eq_nsmul E]
    exact x.property

private def SignedCharts.labelReduction (C : SignedCharts σ M E) (hS : M.line.IsSection S) :
    DivisionLattice E N →+ (𝟙_ _ ⟶ specialFibre σ M p) :=
  AddMonoidHom.mk' (fun x ↦ ((C.torsionCharts hS).divisionPoint p x x.property).reduction)
    (fun x y ↦ C.divisionReduction_add hS x y x.property y.property)

/-- The reduction of the signed chart factors through its rational division quotient.
Every period is N times a division label and hence reduces to zero. -/
def SignedCharts.divisionClassReduction (C : SignedCharts σ M E) (hS : M.line.IsSection S) (hN : N ≠ 0) :
    DivisionClasses E N →+ (𝟙_ _ ⟶ specialFibre σ M p) := by
  refine QuotientAddGroup.lift _ (C.labelReduction hS) ?_
  intro x hx
  change x.val ∈ idealLattice E Unit at hx
  have hn : (N : E) ≠ 0 := Nat.cast_ne_zero.mpr hN
  let y : DivisionLattice E N := ⟨(N : E)⁻¹ • x.val, by
    change (N : E) • ((N : E)⁻¹ • x.val) ∈ idealLattice E Unit
    simpa [smul_smul, hn] using hx⟩
  have he : x = N • y := Subtype.ext (by
    change x.val = N • ((N : E)⁻¹ • x.val)
    rw [← Nat.cast_smul_eq_nsmul E, smul_smul, mul_inv_cancel₀ hn, one_smul])
  change C.labelReduction hS x = 0
  rw [he, map_nsmul]
  exact ((C.torsionCharts hS).divisionPoint p y y.property).nsmul_reduction

theorem SignedCharts.divisionClassReduction_apply (C : SignedCharts σ M E) (hS : M.line.IsSection S)
    (hN : N ≠ 0) (x : DivisionLattice E N) :
    C.divisionClassReduction (p := p) hS hN x =
      ((C.torsionCharts hS).divisionPoint p x x.property).reduction := rfl

local notation "κ[" q "]" => IsLocalRing.ResidueField (embValRing (p := q))
local notation "κ" => IsLocalRing.ResidueField (embValRing (p := p))

private theorem division_reps (hn : N ≠ 0) :
    IsRepresentativeSystem (fun a : DivisionClasses E N ↦ (a.out.val : Unit → E))
      ((N : E)⁻¹ • idealLattice E Unit) (idealLattice E Unit) := by
  have h : DivisionLattice E N = (N : E)⁻¹ • idealLattice E Unit :=
    SetLike.ext fun v ↦ (mem_inv_smul_idealLattice (δ := (N : E)) (y := v) (Nat.cast_ne_zero.mpr hn)).symm
  rw [← h]
  exact IsRepresentativeSystem.out _ _

/-- The marked principal N-division group has order N^(2g). -/
theorem natCard_divisionClasses (hn : N ≠ 0) :
    Nat.card (DivisionClasses E N) = (N ^ 2) ^ Fintype.card (InfinitePlace E × Unit) := by
  have hint : (↑(N : E) : 𝔸f E) ∈ Ô E := by simp
  have hnorm : (N : E) * star (N : E) = (↑(N ^ 2) : E) := by simp [sq]
  obtain ⟨I, _, y, hy⟩ := exists_isRepresentativeSystem_inv_smul (n := Unit) hint (pow_ne_zero 2 hn) hnorm
  obtain ⟨J, _, z, hz⟩ := exists_isRepresentativeSystem_star_smul (n := Unit) hint (pow_ne_zero 2 hn) hnorm
  rw [(division_reps (E := E) hn).card_eq_relIndex, ← hy.card_eq_relIndex, Nat.card_eq_fintype_card]
  exact (card_representatives_idealLattice hy hz hint (pow_ne_zero 2 hn) hnorm).1

private theorem residue_congr {x y z w : Unit → E} (h : ratPhase x y = ratPhase z w) :
    residueRatPhase (p := p) x y = residueRatPhase z w :=
  congrArg (IsLocalRing.residue embValRing) (Subtype.ext h)

private theorem residue_eq_one {x y : Unit → E} (h : ratPhase x y = 1) :
    residueRatPhase (p := p) x y = 1 :=
  (congrArg (IsLocalRing.residue embValRing) (Subtype.ext h)).trans (map_one _)

private theorem residueRatPhase_add_right (x y z : Unit → E) :
    residueRatPhase (p := p) x (y + z) = residueRatPhase x y * residueRatPhase x z := by
  unfold residueRatPhase
  rw [← map_mul]
  exact congrArg _ (Subtype.ext (ratPhase_add_right x y z))

private theorem phase_congr_mod_period {x x' y y' : DivisionLattice E N}
    (hx : x.val - x'.val ∈ idealLattice E Unit) (hy : y.val - y'.val ∈ idealLattice E Unit) :
    residueRatPhase (p := p) ((N : E) • x.val) y.val = residueRatPhase ((N : E) • x'.val) y'.val := by
  apply residue_congr
  have h1 : ratPhase ((N : E) • (x.val - x'.val)) y.val = 1 := by
    rw [← star_natCast N, ratPhase_smul_left]
    exact (mem_idealLattice_iff_ratPhase.1 hx) _ y.property
  have h2 : ratPhase ((N : E) • x'.val) (y.val - y'.val) = 1 :=
    ((mem_idealLattice_iff_ratPhase (γ := (N : E) • x'.val)).1 x'.property) _ hy
  calc ratPhase ((N : E) • x.val) y.val =
         ratPhase ((N : E) • (x.val - x'.val + x'.val)) y.val := by rw [sub_add_cancel]
       _ = ratPhase ((N : E) • x'.val) y.val := by rw [smul_add, ratPhase_add_left, h1, one_mul]
       _ = ratPhase ((N : E) • x'.val) (y.val - y'.val + y'.val) := by rw [sub_add_cancel]
       _ = _ := by rw [ratPhase_add_right, h2, one_mul]

private def divisionPhase (a b : DivisionClasses E N) : κ :=
  residueRatPhase ((N : E) • a.out.val) b.out.val

private theorem divisionPhase_mk (x y : DivisionLattice E N) :
    divisionPhase (p := p) (x : DivisionClasses E N) (y : DivisionClasses E N) =
      residueRatPhase ((N : E) • x.val) y.val := by
  apply phase_congr_mod_period
  · exact IsRepresentativeSystem.mk_eq_mk_iff_sub_mem.mp (QuotientAddGroup.out_eq' _)
  · exact IsRepresentativeSystem.mk_eq_mk_iff_sub_mem.mp (QuotientAddGroup.out_eq' _)

private theorem divisionPhase_add_left (a b c : DivisionClasses E N) :
    divisionPhase (p := p) (a + b) c = divisionPhase a c * divisionPhase b c := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective c
  rw [← QuotientAddGroup.mk_add, divisionPhase_mk, divisionPhase_mk, divisionPhase_mk]
  simp only [AddSubgroup.coe_add, smul_add, residueRatPhase_add_left]

private theorem divisionPhase_add_right (a b c : DivisionClasses E N) :
    divisionPhase (p := p) a (b + c) = divisionPhase a b * divisionPhase a c := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective c
  rw [← QuotientAddGroup.mk_add, divisionPhase_mk, divisionPhase_mk, divisionPhase_mk]
  exact residueRatPhase_add_right _ _ _

private theorem divisionPhase_self (a : DivisionClasses E N) : divisionPhase (p := p) a a = 1 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  rw [divisionPhase_mk]
  apply residue_eq_one
  have diag : ratPhase x.val x.val = 1 := by
    have h := ratRiemannForm_swap x.val x.val
    have hz : ratRiemannForm x.val x.val = 0 := by linarith
    simp [ratPhase, hz]
  let ψ : AddChar (Unit → E) ℂ :=
    { toFun := (ratPhase · x.val)
      map_zero_eq_one' := by simp [ratPhase_eq]
      map_add_eq_mul' a b := ratPhase_add_left a b _ }
  rw [Nat.cast_smul_eq_nsmul]
  change ψ (N • x.val) = _
  rw [AddChar.map_nsmul_eq_pow, show ψ x.val = 1 from diag, one_pow]

private theorem exists_marked_divisionClasses [Fact N.Prime] (hp : p.Coprime N) :
    ∃ (ζ : κ) (_ : IsPrimitiveRoot ζ N)
      (L : ((InfinitePlace E × Unit → ZMod N) × (InfinitePlace E × Unit → ZMod N)) →+
        DivisionClasses E N), ∀ a b, divisionPhase (p := p) (L a) (L b) =
          ζ ^ (dotProduct a.1 b.2 - dotProduct b.1 a.2).val := by
  classical
  let Q := DivisionClasses E N
  have hn := (Fact.out : N.Prime).ne_zero
  have : IsAlgClosed κ := ((New.Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ).of_surjective
    (IsLocalRing.residue_surjective (R := embValRing (p := p)))).isAlgClosed
  have hN := natCast_ne_zero_residue (p := p) hp
  have : NeZero (N : κ) := ⟨hN⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot κ N
  let ψ := AddChar.zmodChar N hζ.pow_eq_one
  have hinj : Function.Injective ψ := fun a b h ↦
    ZMod.val_injective N (hζ.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h)
  have h0 (b : Q) : divisionPhase (p := p) 0 b = 1 := by
    have nz : divisionPhase (p := p) b b ≠ 0 := residueRatPhase_ne_zero _ _
    apply mul_right_cancel₀ nz
    simpa only [zero_add, one_mul] using (divisionPhase_add_left (p := p) 0 b b).symm
  have hpow (a b : Q) : (divisionPhase (p := p) a b) ^ N = 1 := by
    let θ : AddChar Q κ :=
      { toFun := (divisionPhase (p := p) · b)
        map_zero_eq_one' := h0 b
        map_add_eq_mul' x y := divisionPhase_add_left x y b }
    change θ a ^ N = 1
    rw [← AddChar.map_nsmul_eq_pow, ← Nat.cast_smul_eq_nsmul (ZMod N), ZMod.natCast_self,
      zero_smul, AddChar.map_zero_eq_one]
  have log (a b : Q) : ∃ t : ZMod N, ψ t = divisionPhase (p := p) a b := by
    obtain ⟨m, -, hm⟩ := hζ.eq_pow_of_pow_eq_one (hpow a b)
    exact ⟨m, (AddChar.zmodChar_apply' hζ.pow_eq_one m).trans hm⟩
  choose d hd using log
  let db (a : Q) : Q →+ ZMod N := AddMonoidHom.mk' (d a) fun b c ↦ hinj (by
    rw [AddChar.map_add_eq_mul, hd, hd, hd, divisionPhase_add_right])
  let B : Q →ₗ[ZMod N] Q →ₗ[ZMod N] ZMod N :=
    (AddMonoidHom.mk' (fun a ↦ (db a).toZModLinearMap N) (fun a b ↦ LinearMap.ext fun c ↦ hinj (by
      change ψ (d (a + b) c) = ψ (d a c + d b c)
      rw [AddChar.map_add_eq_mul, hd, hd, hd, divisionPhase_add_left]))).toZModLinearMap N
  have character (a b : Q) : ψ (B a b) = divisionPhase (p := p) a b := hd a b
  have alt (a : Q) : B a a = 0 := hinj (by rw [character, divisionPhase_self, AddChar.map_zero_eq_one])
  have card : Nat.card Q = (N ^ 2) ^ Fintype.card (InfinitePlace E × Unit) := natCard_divisionClasses hn
  have : Finite Q := Nat.finite_of_card_ne_zero (card.trans_ne (pow_ne_zero _ (pow_ne_zero 2 hn)))
  let _ : Fintype Q := Fintype.ofFinite _
  have hncard : (Fintype.card Q : κ) ≠ 0 := by
    rw [← Nat.card_eq_fintype_card, card, Nat.cast_pow, Nat.cast_pow]
    exact pow_ne_zero _ (pow_ne_zero 2 hN)
  have sep := residueRatPhase_grid_injective (division_reps (E := E) hn) hn hncard
  have nd (a : Q) (ha : ∀ b, B a b = 0) : a = 0 := by
    apply sep
    funext b
    change divisionPhase (p := p) a b = divisionPhase 0 b
    rw [← character, ha, AddChar.map_zero_eq_one, h0]
  have hdim : 2 * Fintype.card (InfinitePlace E × Unit) = finrank (ZMod N) Q := by
    apply Nat.pow_right_injective (Fact.out : N.Prime).two_le
    simpa [Nat.card_zmod, pow_mul] using
      card.symm.trans (Module.natCard_eq_pow_finrank (K := ZMod N) (V := Q))
  obtain ⟨L, hL⟩ := ERH.VacuumDescent.exists_standard_symplectic_map B alt nd hdim.le
  exact ⟨ζ, hζ, L.toAddMonoidHom, fun a b ↦ (character (L a) (L b)).symm.trans (congrArg ψ (hL a b))⟩

/-- On the physical rational division lattice, the native comparison of translation
commutators with the Weil pairing and the section-space dimension bound construct
the symplectic marking. The division order is prime and invertible at the reading. -/
theorem SignedCharts.exists_divisionThetaPairing_of_weilPairing (C : SignedCharts σ M E)
    (hS : M.line.IsSection S) [Fact N.Prime] (hp : p.Coprime N)
    [FiniteDimensional κ ((fibrePower σ M p N).H0 κ)]
    (size : finrank κ ((fibrePower σ M p N).H0 κ) ≤ N ^ Fintype.card (InfinitePlace E × Unit))
    (comm : ∀ (t u : (C.torsionCharts hS).DivisionPoint p N) (T U : End κ ((fibrePower σ M p N).H0 κ)),
      Variety.IsTranslationLift (fibrePower σ M p N) t.reduction T →
      Variety.IsTranslationLift (fibrePower σ M p N) u.reduction U →
      ∀ v, T (U v) = residueRatPhase ((N : E) • t.label) u.label • U (T v)) :
    Nonempty (C.DivisionThetaPairing hS p N) := by
  obtain ⟨ζ, hζ, L, hL⟩ := exists_marked_divisionClasses (E := E) hp
  let D := C.torsionCharts hS
  let t a := D.divisionPoint p (L a).out.val (L a).out.property
  let η := (C.divisionClassReduction (p := p) hS (Fact.out : N.Prime).ne_zero).comp L
  have red a : (t a).reduction = η a := by
    change ((C.torsionCharts hS).divisionPoint p (L a).out.val (L a).out.property).reduction = _
    rw [← C.divisionClassReduction_apply hS (Fact.out : N.Prime).ne_zero, QuotientAddGroup.out_eq']
    rfl
  refine ⟨{ level := η
            represented := fun a ↦ ⟨(L a).out.val, (L a).out.property, red a⟩
            root := ζ
            primitive := hζ
            comm := ?_
            finiteDimensional := inferInstance
            dimension := size }⟩
  intro a b T U hT hU v
  rw [← hL a b]
  exact comm (t a) (t b) T U ((red a).symm ▸ hT) ((red b).symm ▸ hU) v

/-- The prime-to-characteristic comparison for a principal polarization on the
physical fibre. Riemann–Roch gives the section dimension. The Weil commutator on
the actual line is identified with the reduction of the signed Appell–Humbert
pairing. These are the geometric inputs of the existing unit-reading criterion.
See Mumford, *On the equations defining abelian varieties I*, §1, pp. 293–297. -/
structure TorsionCharts.PrincipalWeilComparison {F : (InfinitePlace E × Unit → ℂ) → ℂ}
    (D : M.TorsionCharts σ F S) (p N : ℕ) [Fact p.Prime] [PadicPlace p] : Prop where
  finite : FiniteDimensional κ[p] ((fibrePower σ M p N).H0 κ[p])
  dimension : finrank κ[p] ((fibrePower σ M p N).H0 κ[p]) ≤ N ^ Fintype.card (InfinitePlace E × Unit)
  commutator (t u : D.DivisionPoint p N) (T U : End κ[p] ((fibrePower σ M p N).H0 κ[p])) :
    Variety.IsTranslationLift (fibrePower σ M p N) t.reduction T →
    Variety.IsTranslationLift (fibrePower σ M p N) u.reduction U →
    ∀ v, T (U v) = residueRatPhase ((N : E) • t.label) u.label • U (T v)

/-- Native square/cube theta structure on the same signed charts as the height and
primitive section. The rational division lattice supplies its symplectic marking. -/
theorem TorsionCharts.reducedThetaStructure_of_weilPairing (C : SignedCharts σ M E)
    (hS : M.line.IsSection S) (hc : Pic.ParallelogramLaw (A := M.group) M.line.picClass)
    (hv : reducedPowerSection (σ := σ) (p := p) (N := 1) hS ≠ 0)
    (H : (C.torsionCharts hS).PrincipalWeilComparison p (if p = 2 then 3 else 2)) :
    Nonempty ((C.torsionCharts hS).ReducedThetaStructure p (if p = 2 then 3 else 2)) := by
  have hcop : p.Coprime (if p = 2 then 3 else 2) := by
    split_ifs with h
    · simpa [h] using (by decide : Nat.Coprime 2 3)
    · exact (Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_two).2 h
  have : Fact (Nat.Prime (if p = 2 then 3 else 2)) := ⟨by split <;> decide⟩
  have := H.finite
  exact reducedThetaStructure_of_divisionThetaPairing C hS hc (by split <;> decide) hv
    (C.exists_divisionThetaPairing_of_weilPairing hS hcop H.dimension H.commutator).some

end ERH.VacuumDescent.CubicalFibreModel
