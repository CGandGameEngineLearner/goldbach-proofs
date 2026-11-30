import New.Congruences.FirstOrder.LayerClassDuality

/-!
# Complex conjugation at every embedding of the finite cyclotomic layer

For an embedding of the closure extending the given layer embedding, its
conjugate and its composite with the chosen involution agree on the CM
base field. The Galois element comparing these two embeddings fixes the
layer, since its cyclotomic character is trivial modulo the layer level.
-/

noncomputable section

namespace New.OddPart

open NumberField NumberField.ComplexEmbedding

variable {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]

/-- The layer action used in the ray-class dictionary induces complex
conjugation under every complex embedding of the layer. -/
theorem layerField_embedding_conj (b : ℕ) (φ : layerField ℓ E b →+* ℂ) (z : layerField ℓ E b) :
    φ (twistAutLayerField b 1 true z) = starRingEnd ℂ (φ z) := by
  let J := lift New.Ω φ
  have hagree : (J.comp New.cmConj.toRingHom).comp (algebraMap E New.Ω) =
      (star J).comp (algebraMap E New.Ω) := by
    ext e
    change J (New.cmConj (algebraMap E New.Ω e)) = star (J (algebraMap E New.Ω e))
    rw [New.cmConj_algebraMap]
    exact New.map_star_complex (J.comp (algebraMap E New.Ω)) e
  obtain ⟨g, hg⟩ := New.exists_apply_smul_eq_of_comp_algebraMap_eq Gal(New.Ω / E)
    (J.comp New.cmConj.toRingHom) (star J) hagree
  have hc : New.IsComplexConj (New.cmConj * g.restrictScalars ℚ) := ⟨J, hg⟩
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
  have hk : g ∈ layerKer ℓ E b := by
    have hneg := hc.cyclotomicCharMod_eq_neg_one (N := ℓ ^ b)
    rw [map_mul, New.isComplexConj_cmConj.cyclotomicCharMod_eq_neg_one] at hneg
    change New.cyclotomicCharMod New.Ω (ℓ ^ b) (g.restrictScalars ℚ) = 1
    exact mul_left_cancel (hneg.trans (mul_one _).symm)
  have hfix : g • z.val = z.val := z.property ⟨g, hk⟩
  have hz : J (New.cmConj (g • z.val)) = star (J z.val) := hg z.val
  rw [hfix] at hz
  rw [← lift_comp_algebraMap New.Ω φ]
  exact hz

/-- The finite cyclotomic layer of a CM field is CM. -/
instance isCMField_layerField (b : ℕ) : IsCMField (layerField ℓ E b) :=
  New.isCMField_of_forall_exists_conj E fun z ↦
    ⟨twistAutLayerField b 1 true z, fun φ ↦ layerField_embedding_conj b φ z⟩

/-- The native layer involution is the canonical complex conjugation of its CM structure. -/
theorem twistAutLayerField_star (b : ℕ) (z : layerField ℓ E b) :
    twistAutLayerField b 1 true z = star z := by
  let φ := lift (layerField ℓ E b) (algebraMap ℚ ℂ)
  apply φ.injective
  exact (layerField_embedding_conj b φ z).trans (New.map_star_complex φ z).symm

/-- Every automorphism of the layer commutes with its native involution. -/
theorem twistAutLayerField_commute_star (b : ℕ) (σ : layerField ℓ E b ≃+* layerField ℓ E b) :
    Commute σ (twistAutLayerField b (1 : Gal(New.Ω / E)) true) := by
  apply RingEquiv.ext
  intro x
  change σ (twistAutLayerField b 1 true x) = twistAutLayerField b 1 true (σ x)
  exact (congrArg σ (twistAutLayerField_star b x)).trans
    ((New.map_star_CM σ.toRingHom x).trans (twistAutLayerField_star b (σ x)).symm)

end New.OddPart
