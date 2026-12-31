import Conjectures.LanglandsBridges.Assembly.Core.Modular
open MeasureTheory MeasureTheory.Measure
namespace LiuAssembly
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G]

def positiveWeight : G →* ℂˣ where
  toFun b := Units.mk0 ((Real.sqrt (modularCharacter b : ℝ)) : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (show (0 : ℝ) < modularCharacter b from modularCharacterFun_pos b)).ne')
  map_one' := by apply Units.ext; simp
  map_mul' a b := by
    apply Units.ext
    simp [Real.sqrt_mul (NNReal.coe_nonneg _)]

theorem weight_sq (b : G) :
    ((positiveWeight b).val)^2 = ((modularCharacterFun b : ℝ) : ℂ) := by
  change ((Real.sqrt _ : ℝ) : ℂ)^2 = _
  rw [← Complex.ofReal_pow,Real.sq_sqrt (NNReal.coe_nonneg _)]
  rfl

variable [SecondCountableTopology G]
theorem weight_trivial (K : Subgroup G) (ho : IsOpen (K : Set G))
    (hc : IsCompact (K : Set G)) (b : G) (hb : b ∈ K) : positiveWeight b = 1 := by
  have h (a : G) (ha : a ∈ K) : indexAt K a = 1 := by
    have e : Set.range (fun u : K => (↑(u.val*a) : G ⧸ K)) = {(↑(1 : G) : G ⧸ K)} := by
      ext x
      constructor
      · rintro ⟨u,rfl⟩
        exact (QuotientGroup.eq.mpr (show (1:G)⁻¹*(u.val*a) ∈ K by
          simpa using K.mul_mem u.property ha)).symm
      · rintro rfl
        exact ⟨1,QuotientGroup.eq.mpr (by simpa using K.inv_mem ha)⟩
    simp [indexAt,e]
  have hi := index_modular K ho hc b
  rw [h _ hb,h _ (K.inv_mem hb),Nat.cast_one,one_mul] at hi
  apply Units.ext
  change ((Real.sqrt (modularCharacterFun b : ℝ)) : ℂ) = 1
  rw [hi,Real.sqrt_one,Complex.ofReal_one]
section
variable {H X : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup X]
    (K B : Subgroup H) [LocallyCompactSpace B] [SecondCountableTopology B]
    (ho : IsOpen (K : Set H)) (hc : IsCompact (K : Set H)) (hb : IsClosed (B : Set H))
    (iw : ∀ g : H, ∃ b : B, b.val⁻¹*g ∈ K) (deg : B →* X)
    (hd : ∀ b : B, b.val ∈ K → deg b = 1)

def canonicalBorel : BorelData K X where
  B := B
  iw := iw
  degree := deg
  weight := positiveWeight
  degK := hd
  wtK b h := weight_trivial (K.subgroupOf B) (ho.preimage continuous_subtype_val)
    (hb.isClosedEmbedding_subtypeVal.isCompact_preimage hc) b h

theorem canonical_normalized :
    (canonicalBorel K B ho hc hb iw deg hd).Normalized :=
  Or.inr ⟨inferInstanceAs (SecondCountableTopology B),
    inferInstanceAs (LocallyCompactSpace B),hb,fun b => weight_sq (G := B) b⟩
end
end
end LiuAssembly
#print axioms LiuAssembly.weight_trivial
#print axioms LiuAssembly.canonical_normalized
