-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.SlidingFunctions.SatoTate.CompactForms
import GaussianModel.Foundations.Motives.ArtinInduction.Characters

noncomputable section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open Set Module Matrix MeasureTheory ComplexConjugate Function
variable {n d : ℕ}

section
variable {Γ : Type*} [Monoid Γ] {π : Γ →* Mat n}

theorem irreducible_of_unitary {Γ : Type*} {π : Γ → Mat n} (pos : 0 < n) (u : ∀ g, ∃ g', star (π g) = π g')
    (s : ∀ M, (∀ g, Commute M (π g)) → ∃ c : ℂ, M = c • 1) : IsIrreducible π := by
  refine ⟨pos, fun V h => ?_⟩
  let W := V.comap (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap
  obtain ⟨P, e⟩ := EquivLike.surjective (toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) W.starProjection
  have p (x) : P *ᵥ x = W.starProjection (.toLp 2 x) := e ▸ rfl
  have mem (x) : P *ᵥ x ∈ V := p x ▸ W.starProjection_apply_mem _
  have fix {x} (m : x ∈ V) : P *ᵥ x = x := by rw [p, W.starProjection_eq_self_iff.2 m]
  have adj : star P = P := EquivLike.injective (toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (by rw [map_star, e]; exact isSelfAdjoint_starProjection W)
  have k (g) : P * π g * P = π g * P := ext_iff_mulVec.2 fun x => by simpa only [← mulVec_mulVec] using fix (h g _ (mem x))
  obtain ⟨c, rfl⟩ := s P fun g => by
    obtain ⟨g', e⟩ := u g
    simpa [commute_iff_eq, ← e, adj, ← mul_assoc, k] using congr(star $(k g')).symm
  by_cases z : c = 0
  · exact .inl (eq_bot_iff.2 fun x m => by simpa [z] using (fix m).symm)
  · exact .inr (eq_top_iff.2 fun x _ => by simpa [smul_mulVec, V.smul_mem_iff z] using mem x)

end

section
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]

theorem class_mem [TopologicalSpace.MetrizableSpace H] {V : Submodule ℂ C(H, ℂ)} (c : IsClosed (V : Set C(H, ℂ)))
    (h : ∀ (n) (π : H →ₜ* Mat n) (f : C(H, ℂ)), IsIrreducible π → (∀ g, f g = (π g).trace) → f ∈ V) (f : C(H, ℂ))
    (e : ∀ g x, f (g * x * g⁻¹) = f x) : f ∈ V := by
  borelize H
  obtain ⟨μ, _, _⟩ := Galois.exists_haar H
  obtain ⟨I, χ, k⟩ := Motives.Induction.exists_characters μ
  refine closure_minimal (Submodule.span_le.2 (range_subset_iff.2 fun i => ?_)) c (k.dense f fun x y => by simp [← e y (x * y), mul_assoc])
  obtain ⟨ι, _, _, π, c, u, s, t⟩ := k.rep i
  cases isEmpty_or_nonempty ι
  · simp [show χ i = 0 by ext; simp [t, trace]]
  let e := reindexAlgEquiv ℂ ℂ (Fintype.equivFin ι)
  refine h _ ⟨(e : _ →* _).comp π, c.matrix_reindex _ _⟩ _ (irreducible_of_unitary Fintype.card_pos (fun g => ⟨g⁻¹, congr(e $(u g))⟩) fun M m => ?_)
    fun g => (t g).trans (Equiv.sum_comp (Fintype.equivFin ι).symm _).symm
  obtain ⟨M, rfl⟩ := e.surjective M
  exact (s M fun g => (m g).of_map e.injective).imp fun c h => by rw [h, map_smul, map_one]

variable [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

def integralMap : C(H, ℂ) →L[ℂ] ℂ := (L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 μ ℂ)

@[simp] theorem integralMap_apply (f) : integralMap μ f = ∫ x, f x ∂μ :=
  ((L1.integral_eq' ℂ _).symm.trans (L1.integral_eq_integral _)).trans (integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μ f))

end

def tensor {R : Type*} [CommRing R] (d : ℕ) : Matrix (Fin n) (Fin n) R →* Matrix (Fin d → Fin n) (Fin d → Fin n) R where
  toFun x := .of fun a b => ∏ i, x (a i) (b i)
  map_one' := by ext; simp [Matrix.one_apply, Finset.prod_boole, funext_iff]
  map_mul' x y := by ext; simp [Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem tensor_apply {R : Type*} [CommRing R] (x : Matrix (Fin n) (Fin n) R) (a b) : tensor d x a b = ∏ i, x (a i) (b i) := rfl

@[elab_as_elim] theorem polynomials.monomials {P : (Mat n → ℂ) → Prop} {f} (m : f ∈ polynomials (Mat n))
    (entry : ∀ (d) (a b), P (tensor d · a b)) (add : ∀ f g, P f → P g → P (f + g)) (smul : ∀ (c : ℂ) f, P f → P (c • f)) : P f := by
  let M : Submonoid (Mat n → ℂ) :=
    { carrier := {f | ∃ d a b, f = (tensor d · a b)}
      one_mem' := ⟨0, ![], ![], by ext; simp [tensor_apply]⟩
      mul_mem' := fun ⟨_, a, b, e⟩ ⟨_, a', b', f⟩ => ⟨_, Fin.append a a', Fin.append b b', by ext; simp [e, f, tensor_apply, Fin.prod_univ_add]⟩ }
  have : f ∈ Algebra.adjoin ℂ (M : Set (Mat n → ℂ)) := Algebra.adjoin_le (range_subset_iff.2 fun L => by
    have : ⇑L = ∑ i, ∑ j, L (single i j 1) • fun x : Mat n => x i j := funext fun x => by
      conv_lhs => rw [x.matrix_eq_sum_single]
      simp only [map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (L _)]
      simp only [← smul_eq_mul, ← map_smul]; simp
    rw [this]
    exact sum_mem fun i _ => sum_mem fun j _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (by exact ⟨1, ![i], ![j], by simp [tensor_apply]⟩)) _) m
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, M.closure_eq] at this
  exact Submodule.span_induction (p := fun f _ => P f) (by rintro _ ⟨d, a, b, rfl⟩; apply entry) (by simpa using smul 0 _ (entry 0 ![] ![]))
    (fun _ _ _ _ => add _ _) (fun _ _ _ => smul _ _) this

end GaussianFoundations.SlidingFunctions.SatoTate
