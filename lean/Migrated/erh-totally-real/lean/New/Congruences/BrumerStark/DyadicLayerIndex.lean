import New.Congruences.BrumerStark.DyadicCMPlaceIndex
import New.Congruences.FirstOrder.DyadicSmoothness
import New.Congruences.FirstOrder.LayerFieldCM
import New.Congruences.FirstOrder.RitterWeissLayer

/-! # The algebraic side of the smoothed class number formula on a dyadic layer

The cone for DKSW (23)–(25) uses the fixed places over the dyadic set.
Its minus order involves the ordinary ray class number of the layer's
own maximal real subfield. The smoothing prime kills torsion by the
residue-characteristic bound in the localized annihilation statement.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField New.Selmer
open scoped DiscreteCoefficients NumberField.AdeleRing

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
local instance dyadicLayerIndexThePrime2 : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
local notation "base" => maximalRealSubfield E
local instance dyadicLayerIndexBaseAlgebra (b : ℕ) : Algebra base (layerField 2 E b) := layerBaseAlgebra b

variable (b : ℕ)
local notation "H" => layerField 2 E b
local notation "fixed" => cmFixedPlaces base (dyadicPlaces (E := E) b)
local notation "arch" => (Finset.univ : Finset (InfinitePlace H))
local notation "smoothAt" q => layerPlacesAbove 2 E b q
local notation "w₀" => layerRealPlace (ℓ := 2) (E := E) b
local notation "i₀" => (Sum.inr (Subtype.mk w₀ (Finset.mem_univ _) : arch) : fixed ⊕ arch)
local notation "D" => orbitDecomposition (F := base) fixed arch i₀
local notation "emb" => orbitEmbedding (F := base) fixed arch i₀

/-- The exact minus index on the cyclotomic CM layer, with its native involution.
The local/global compatible cocycles specify the cone. Finiteness of the place
sets, CM conjugation and torsion-freeness at the smoothing prime are proved here. -/
theorem dyadic_layer_fixed_cone_class_number (prime : FinPlace (maximalRealSubfield E))
    {η : Ideal (𝓞 base) →* ℤ} (hη : IsRelSymbol 2 E η) (hηq : η prime.asIdeal ≠ 0)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ (prime.asIdeal : Ideal (𝓞 (maximalRealSubfield E))) →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r)
    (z : New.Z2 (galoisClassRep base H)) (p : ∀ j, New.Z2 (orbitLocalRep (F := base) fixed arch i₀ j))
    (h : ∀ j, CompatibleClasses (p j) z (subgroupIncl (D j)) (emb j)) :
    let u := cmFixedResidualCoefficient (dyadicPlaces (E := E) b) (dyadicPlaces_stable (E := E) b)
      (smoothAt prime) (layerSmoothing_stable (E := E) b prime)
    let M := AssembledModule z D p emb h u
    let c := layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
    let π := FinPlace.below (maximalRealSubfield H) (L := H)
    Nat.card (M ⧸ normImage c M) * Nat.card (IdeleRayClassGroup (maximalRealSubfield H) (π '' ↑fixed) (π '' (smoothAt prime))) =
      Nat.card (IdeleRayClassGroup H fixed (smoothAt prime)) * 2 ^ ((cmFixedPlaces base (dyadicPlaces (E := E) b)).card +
        Fintype.card (InfinitePlace H) - 1) := by
  have hq : (2 : 𝓞 base) ∉ prime.asIdeal := by
    intro h2
    have hbad := hchar 2 Nat.prime_two (by simpa using h2)
    have hpos := Module.finrank_pos (R := ℚ) (M := base)
    omega
  have hdisj : Disjoint (dyadicPlaces (E := E) b : Set (FinPlace H)) (smoothAt prime) := by
    rw [dyadicPlaces_coe]
    exact disjoint_placesDividing_layerPlacesAbove hq
  have hs (ζ : Hˣ) (ht : IsOfFinOrder ζ) (hm : ζ ∈ New.smoothUnits H (smoothAt prime)) : ζ = 1 := by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 ht
    exact congrArg Subtype.val (smoothUnits_torsionFree_above_prime (b := b) hη hηq hchar
      ⟨ζ, hm⟩ n hn (Subtype.ext hpow))
  have hc : layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true = cmConjugation base H :=
    AlgEquiv.ext (twistAutLayerField_star b)
  dsimp only
  rw [hc]
  exact cm_fixed_cone_class_number (dyadicPlaces (E := E) b) (dyadicPlaces_stable (E := E) b)
    w₀ (smoothAt prime) (layerSmoothing_stable (E := E) b prime) hdisj (finite_layerPlacesAbove b prime) hs z p h

end New.OddPart.RitterWeiss.Tate
