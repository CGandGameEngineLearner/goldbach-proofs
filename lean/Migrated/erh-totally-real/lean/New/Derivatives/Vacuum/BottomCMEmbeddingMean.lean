import New.Derivatives.Vacuum.BottomCMHeightOrbit
import New.Derivatives.Vacuum.CubicalConjugateHeight

/-!
# The bottom type at each embedding of the physical coefficient field

The Lie characteristic polynomial determines the type. Thus the type at an
embedding of the field of definition is independent of how the embedding is
extended to the complex numbers. Every bottom type occurs equally often in
the sum over the embeddings of the one vacuum model.
-/

noncomputable section
open AlgebraicGeometry NumberField New Polynomial ERH.CMReciprocityTransport
open ERH.VacuumDescent.CubicalFibreModel (liftToEmbedding liftToEmbedding_comp)
open scoped Classical
namespace ERH.BottomCMModelFamily

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}

private theorem exists_separating_integer (E : Type) [Field E] [NumberField E] :
    ∃ a : 𝓞 E, Function.Injective (fun ψ : E →ₐ[ℚ] ℂ ↦ ψ (a : E)) := by
  let b := Field.powerBasisOfFiniteOfSeparable ℚ E
  obtain ⟨n, hn, hint⟩ := exists_integral_multiples ℤ ℚ ({b.gen} : Finset E)
  refine ⟨⟨n • b.gen, hint _ (Finset.mem_singleton_self _)⟩, fun {φ ψ} h ↦ b.algHom_ext ?_⟩
  change φ (n • b.gen) = ψ (n • b.gen) at h
  rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul] at h
  exact mul_left_cancel₀ (by exact_mod_cast hn : (n : ℂ) ≠ 0) h

/-- The Lie polynomials for the integers in the bottom field determine the CM type. -/
theorem eq_of_type_polynomials {Φ Ψ : P.BottomCMType}
    (h : ∀ a : 𝓞 P.F, (∏ i : ↥Φ.val, (X - C (i.val (a : P.F)))) =
      ∏ j : ↥Ψ.val, (X - C (j.val (a : P.F)))) : Φ = Ψ := by
  obtain ⟨a, ha⟩ := exists_separating_integer P.F
  have mem_iff_eval (S : P.BottomCMType) (φ : P.F →ₐ[ℚ] ℂ) :
      φ ∈ S.val ↔ (∏ i : ↥S.val, (X - C (i.val (a : P.F)))).eval (φ a) = 0 := by
    simp only [eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff,
      Finset.mem_univ, true_and, sub_eq_zero]
    exact ⟨fun hφ ↦ ⟨⟨φ, hφ⟩, rfl⟩, fun ⟨i, hi⟩ ↦ ha hi ▸ i.2⟩
  apply Subtype.ext
  ext φ
  rw [mem_iff_eval, mem_iff_eval, h a]

variable (M : ERH.BottomCMModelFamily P)
local notation "K" => M.K P.vacuumBottomCMType
local notation "η" => M.embK P.vacuumBottomCMType

/-- Two lifts of a coefficient-field embedding give the same CM type on the
Lie algebra, including when the field of definition is nonnormal. -/
theorem bottomCMTypeOfAut_eq_of_comp_eq {σ τ : ℂ ≃+* ℂ}
    (he : σ.toRingHom.comp η = τ.toRingHom.comp η) :
    bottomCMTypeOfAut P σ = bottomCMTypeOfAut P τ := by
  obtain ⟨_, _, m, _, hχ⟩ := M.cmLieType P.vacuumBottomCMType
  apply eq_of_type_polynomials
  intro a
  rw [← charpoly_at_conjugate P η hχ σ a, ← charpoly_at_conjugate P η hχ τ a, he]

/-- The bottom CM type seen at an embedding of the vacuum model's own field. -/
def typeAtEmbedding (e : K →ₐ[ℚ] ℂ) : P.BottomCMType :=
  bottomCMTypeOfAut P (liftToEmbedding η e.toRingHom)

theorem typeAtEmbedding_comp (σ : ℂ ≃+* ℂ) :
    M.typeAtEmbedding (σ.toRingHom.comp η).toRatAlgHom = bottomCMTypeOfAut P σ :=
  M.bottomCMTypeOfAut_eq_of_comp_eq (liftToEmbedding_comp η _)

private def moveEmbedding (σ : ℂ ≃+* ℂ) : (K →ₐ[ℚ] ℂ) ≃ (K →ₐ[ℚ] ℂ) where
  toFun e := (σ.toRingHom.comp e.toRingHom).toRatAlgHom
  invFun e := (σ.symm.toRingHom.comp e.toRingHom).toRatAlgHom
  left_inv _ := AlgHom.ext fun _ ↦ by simp
  right_inv _ := AlgHom.ext fun _ ↦ by simp

/-- Postcomposition by a complex automorphism preserves equality of the
types at two embeddings. This follows directly from their defining sets. -/
private theorem typeAtEmbedding_move (σ : ℂ ≃+* ℂ) (e f : K →ₐ[ℚ] ℂ)
    (hef : M.typeAtEmbedding e = M.typeAtEmbedding f) :
    M.typeAtEmbedding (moveEmbedding M σ e) = M.typeAtEmbedding (moveEmbedding M σ f) := by
  let u := liftToEmbedding η e.toRingHom
  let v := liftToEmbedding η f.toRingHom
  have moved (i : K →ₐ[ℚ] ℂ) (a : ℂ ≃+* ℂ) (ha : a.toRingHom.comp η = i.toRingHom) :
      M.typeAtEmbedding (moveEmbedding M σ i) = bottomCMTypeOfAut P (a.trans σ) := by
    have eq : (moveEmbedding M σ i) = ((a.trans σ).toRingHom.comp η).toRatAlgHom := by
      apply AlgHom.ext
      intro x
      exact congrArg σ (RingHom.congr_fun ha x).symm
    rw [eq, typeAtEmbedding_comp]
  rw [moved e u (liftToEmbedding_comp ..), moved f v (liftToEmbedding_comp ..)]
  apply Subtype.ext
  have himage (a : ℂ ≃+* ℂ) : (bottomCMTypeOfAut P (a.trans σ)).1 =
      (bottomCMTypeOfAut P a).1.image (fun φ ↦ (σ.toRingHom.comp φ.toRingHom).toRatAlgHom) := by
    change Finset.image _ _ = Finset.image _ (Finset.image _ _)
    rw [Finset.image_image]
    rfl
  rw [himage, himage, show bottomCMTypeOfAut P u = bottomCMTypeOfAut P v from hef]

/-- A single chart of the vacuum model gives the corresponding Lie
characteristic polynomial at every embedding of its field of definition. -/
theorem exists_chart_all_embeddings :
    letI := M.moduleF P.vacuumBottomCMType
    ∃ (V : (M.A P.vacuumBottomCMType).left.Opens)
      (z : ↥P.vacuumBottomCMType.val → Γ((M.A P.vacuumBottomCMType).left, V))
      (m : 𝓞 P.F → Matrix ↥P.vacuumBottomCMType.val ↥P.vacuumBottomCMType.val (CommRingCat.of K)),
      IsLieChart (M.A P.vacuumBottomCMType) (Arakelov.genericBase K) V z m ∧
      ∀ (e : K →ₐ[ℚ] ℂ) (a : 𝓞 P.F), ((m a).map e).charpoly =
        ∏ j : ↥(M.typeAtEmbedding e).val, (X - C (j.val (a : P.F))) := by
  obtain ⟨V, z, m, hz, hχ⟩ := M.cmLieType P.vacuumBottomCMType
  refine ⟨V, z, m, hz, fun e a ↦ ?_⟩
  have h := charpoly_at_conjugate P η hχ (liftToEmbedding η e.toRingHom) a
  rwa [liftToEmbedding_comp] at h

/-- Every type occurs with the same multiplicity among the *field embeddings*
of the one vacuum model. -/
theorem card_embeddings_at_type_eq (Φ Ψ : P.BottomCMType) :
    Fintype.card {e : K →ₐ[ℚ] ℂ // M.typeAtEmbedding e = Φ} =
      Fintype.card {e : K →ₐ[ℚ] ℂ // M.typeAtEmbedding e = Ψ} := by
  let r := orbitRepresentative P Φ
  let t := orbitRepresentative P Ψ
  let b := (r.toRingHom.comp η).toRatAlgHom
  let c := (t.toRingHom.comp η).toRatAlgHom
  have hb : M.typeAtEmbedding b = Φ := (M.typeAtEmbedding_comp r).trans (orbitRepresentative_type P Φ)
  have hc : M.typeAtEmbedding c = Ψ := (M.typeAtEmbedding_comp t).trans (orbitRepresentative_type P Ψ)
  let σ := r.symm.trans t
  let g := moveEmbedding M σ
  have hg : g b = c := AlgHom.ext fun x ↦ by change t (r.symm (r (η x))) = t (η x); simp
  apply Fintype.card_congr (g.subtypeEquiv fun e ↦ ?_)
  constructor
  · intro he
    have h := M.typeAtEmbedding_move σ e b (he.trans hb.symm)
    exact h.trans (hg ▸ hc)
  · intro he
    have h := M.typeAtEmbedding_move σ.symm (g e) (g b) (he.trans (hg ▸ hc).symm)
    change M.typeAtEmbedding (g.symm (g e)) = M.typeAtEmbedding (g.symm (g b)) at h
    simpa using h.trans (by simpa using hb)

/-- The multiplicity counts the embeddings of the field of definition
giving the initial type. -/
def vacuumMultiplicity : ℕ :=
  Fintype.card {e : K →ₐ[ℚ] ℂ // M.typeAtEmbedding e = P.vacuumBottomCMType}

theorem vacuumMultiplicity_pos : 0 < M.vacuumMultiplicity := by
  have h := (M.typeAtEmbedding_comp (orbitRepresentative P P.vacuumBottomCMType)).trans
    (orbitRepresentative_type P P.vacuumBottomCMType)
  exact Fintype.card_pos_iff.mpr ⟨⟨_, h⟩⟩

private theorem filter_card (Φ : P.BottomCMType) :
    (Finset.univ.filter (fun e : K →ₐ[ℚ] ℂ ↦ M.typeAtEmbedding e = Φ)).card = M.vacuumMultiplicity := by
  rw [← Fintype.card_subtype]
  exact M.card_embeddings_at_type_eq Φ P.vacuumBottomCMType

/-- In particular the degree of the model's field of definition is a multiple
of the full orbit size, including for a nonnormal base field. -/
theorem finrank_eq_card_types_mul_multiplicity :
    Module.finrank ℚ K = Fintype.card P.BottomCMType * M.vacuumMultiplicity := by
  rw [← AlgHom.card ℚ K ℂ, ← Finset.card_univ]
  exact (Finset.card_eq_sum_card_fiberwise (f := M.typeAtEmbedding)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).trans (by
      simp only [filter_card, Finset.sum_const, Finset.card_univ, smul_eq_mul])

/-- The arithmetic embedding average of any function of the bottom type is
the uniform type average. For the vacuum model the map used here is exactly
the one read from its Lie characteristic polynomials. -/
theorem avgOverComplexEmbsOf_typeAtEmbedding (f : P.BottomCMType → ℝ) :
    avgOverComplexEmbsOf K (fun e ↦ f (M.typeAtEmbedding e)) =
      (∑ Φ, f Φ) / Fintype.card P.BottomCMType := by
  rw [avgOverComplexEmbsOf, M.finrank_eq_card_types_mul_multiplicity,
    ← Finset.sum_fiberwise' Finset.univ M.typeAtEmbedding f]
  simp only [Finset.sum_const, filter_card, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_mul]
  rw [mul_comm (Fintype.card P.BottomCMType : ℝ), mul_div_mul_left _ _
    (Nat.cast_ne_zero.mpr M.vacuumMultiplicity_pos.ne')]

end ERH.BottomCMModelFamily
