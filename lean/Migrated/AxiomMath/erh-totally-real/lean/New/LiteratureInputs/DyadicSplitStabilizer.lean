import New.Congruences.FirstOrder.DyadicWordNonvanishing
import New.Congruences.FirstOrder.DyadicSmoothness

/-!
# Complete splitting at the endpoint gives a trivial stabilizer on the dyadic layer

The endpoint statement `New.OddPart.BrumerStarkStatement 2 E b` expresses "the prime `p` of
`F = E⁺` splits completely in `H_b = E(μ_{2^b})`" by a closure place `A` over `p` and a Frobenius
`σ` of `A` of residue cardinality `p.q` that lies in `layerKer 2 E b = Gal(Ω / H_b)`. The faithful
form of the theorem of Dasgupta–Kakde–Silliman–Wang (arXiv:2310.16399v1, Theorem 1.1) on the
layer expresses it by the triviality of the stabilizer, in the finite quotient
`Q = Gal(Ω / F) ⧸ layerPlusSubgroup 2 E b ≃ Gal(H_b / F)`, of the chosen prime `P` of `H_b`.

`layerQuotient_eq_one_of_smul_eq_of_isFrob_layerKer` is the implication from the first to the
second, for `P` the place of `H_b` under `A` and `p` not above `2`, on every CM field with
`HasUnitSubStar` (so `E / E⁺` is unramified at the finite places): the inertia group of `A` and
the Frobenius both lie in the open subgroup cutting out `H_b`, hence so does the decomposition
group (`IsPlaceOver.decompGroup_le`), and the stabilizer of `P` is the image of that group
(`stabilizer_le_layer_decomp`). No axiom, no literature statement.
-/

noncomputable section

open New New.BrumerStark NumberField New.OddPart New.OddPart.SelmerLayer New.Selmer
open New.OddPart.RitterWeiss.Tate

namespace ERHLiteratureInputs

private local instance : ThePrime 2 := @ThePrime.mk 2 ⟨Nat.prime_two⟩

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
  [HasUnitSubStar E] (b : ℕ)

local notation "F" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "U" => layerPlusSubgroup 2 E b
local notation "Q" => RibetLayerQuotient 2 E b
private local instance : Algebra F H := layerBaseAlgebra b
private local instance : IsGalois F H := isGalois_layer_over_real (ℓ := 2) (E := E) b
private local instance : @IsScalarTower F H Ω Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq (R := F) (S := H) (A := Ω) fun _ ↦ rfl

omit [HasUnitSubStar E] in
/-- An element of `Gal(Ω / E⁺)` that fixes the layer field pointwise lies in the open subgroup
cutting it out. -/
theorem mem_layerPlusSubgroup_of_fixes_layerField {τ : Gal(Ω / F)}
    (h : ∀ x : H, τ (x : Ω) = (x : Ω)) : τ ∈ (U).toSubgroup := by
  have hres : layerQuotientRestriction 2 E b (QuotientGroup.mk τ) = 1 := by
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    exact (τ.restrictNormal_commutes H x).trans (h x)
  have hone : (QuotientGroup.mk τ : Q) = 1 :=
    (DyadicWordNonvanishing.layerQuotientRestriction_bijective (E := E) b).1
      (hres.trans (map_one _).symm)
  exact (QuotientGroup.eq_one_iff τ).1 hone

/-- **Complete splitting at the endpoint gives a trivial stabilizer.** Let `p` be a finite place of
`E⁺` not above `2`, `A` a closure place over `p` with a Frobenius of residue cardinality `p.q` in
`layerKer 2 E b`, and `P` the place of the layer field under `A`. Then no nontrivial element of
the layer quotient fixes `P`. -/
theorem layerQuotient_eq_one_of_smul_eq_of_isFrob_layerKer
    {p : FinPlace F} (hp : (2 : 𝓞 F) ∉ p.asIdeal)
    {A : ClosurePlace} (hA : IsPlaceOver A p)
    (hσ : ∃ σ ∈ layerKer 2 E b, IsFrob A p.q σ)
    {P : FinPlace H} (hP : IsPlaceOver A P) :
    ∀ g : Q, layerQuotientRestriction 2 E b g • P = P → g = 1 := by
  obtain ⟨σ, hσker, hσfrob⟩ := hσ
  have hφU : toGalPlus E σ ∈ (U).toSubgroup := by
    change toGalPlus E σ ∈ (layerPlusHom 2 E b).ker
    rw [layerPlusHom_ker_eq]
    exact ⟨σ, hσker, rfl⟩
  have hI : inertiaGroup Gal(Ω / F) A ≤ (U).toSubgroup := fun τ hτ ↦
    mem_layerPlusSubgroup_of_fixes_layerField b
      (inertiaGroup_fixes_layerField_of_not_dvd_prime (ℓ := 2) b hp hA hτ)
  have hD : decompGroup Gal(Ω / F) A ≤ (U).toSubgroup :=
    hA.decompGroup_le (isFrob_toGalPlus_iff.2 hσfrob) (U).isOpen' hI hφU
  intro g hg
  have hstab : layerQuotientRestriction 2 E b g ∈ MulAction.stabilizer (RibetLayerGroup 2 E b) P :=
    MulAction.mem_stabilizer_iff.2 hg
  obtain ⟨s, hs, hsg⟩ := stabilizer_le_layer_decomp 2 E b hP hstab
  have hgs : g = QuotientGroup.mk s :=
    (DyadicWordNonvanishing.layerQuotientRestriction_bijective (E := E) b).1 hsg.symm
  rw [hgs]
  exact (QuotientGroup.eq_one_iff s).2 (hD hs)

omit [IsCMField E] [HasUnitSubStar E] in
/-- The place of the layer field under a closure place over `p` lies above `p`. -/
theorem layerPlace_below_eq_of_isPlaceOver {p : FinPlace F} {A : ClosurePlace}
    (hA : IsPlaceOver A p) {P : FinPlace H} (hP : IsPlaceOver A P) : P.below F = p :=
  (hA.unique hP.isPlaceOver_below).symm

end ERHLiteratureInputs
