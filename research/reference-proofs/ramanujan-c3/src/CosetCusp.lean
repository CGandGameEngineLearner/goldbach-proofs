import CosetSum
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel MeasureTheory
variable {F : Type} [Field F] {n : ℕ} {H : GroupModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {a : InnerCocycle H} (P : InnerPresentation a) (Λ : CenterLattice H k)
  (K : Subgroup H.adelic) {d : ℕ} (t : Fin d → H.adelic)

theorem coset_cusp {f : H.adelic → ℂ} (hf : InnerCuspidal k P f) :
    InnerCuspidal k P (cosetSum t f) := by
  intro R hR hB
  obtain ⟨U,h,hU,μ,hμ,hf'⟩ := hf R hR hB
  let : MeasurableSpace (U.cosets k) := borel _
  refine ⟨U,h,hU,μ,hμ,?_⟩
  intro g
  let u := fun i (q : U.cosets k) => f ((P.transfer (adelicMap h q.out))⁻¹ * (g*t i))
  have hI (i : Fin d) (_ : i ∈ Finset.univ) : Integrable (u i) μ := (hf' _).1
  have he (i : Fin d) : (∫ q, u i q ∂μ) = 0 := (hf' _).2
  have eq : (fun q : U.cosets k => cosetSum t f ((P.transfer (adelicMap h q.out))⁻¹ * g)) =
      fun q => ∑ i, u i q := by
    funext q
    change ∑ i, f (_ * g * t i) = _
    simp only [u,mul_assoc]
  dsimp only
  rw [eq]
  exact ⟨integrable_finsetSum _ hI,by rw [integral_finsetSum _ hI];simp [he]⟩

variable [IsTopologicalGroup H.adelic]
theorem coset_preserves (hs : StableCosets t K) (hk : IsCompact (K : Set H.adelic))
    (ho : IsOpen (K : Set H.adelic)) {f : H.adelic → ℂ} (hf : f ∈ innerCuspSpace k P Λ K) :
    cosetSum t f ∈ innerCuspSpace k P Λ K := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨coset_period t hs hk ho hx.1,coset_cusp k P t hx.2⟩
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h j => rw [map_add];exact Submodule.add_mem _ h j
  | smul c _ _ h => rw [map_smul];exact Submodule.smul_mem _ c h
