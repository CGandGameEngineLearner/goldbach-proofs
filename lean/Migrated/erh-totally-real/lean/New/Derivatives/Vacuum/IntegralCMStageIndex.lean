import New.Derivatives.Vacuum.IntegralCMStageCyclicLie
import New.Derivatives.Vacuum.PrimitiveChartExists
import Lib.CM.Colmez.CyclicLatticeTransport

/-!
# The primitive eigen-chart of the integral CM stage and its index identity

Let `M : IntegralCMStage P s K` be the marked integral stage and `z` an eigen-chart at the origin
of its generic fibre (`m a = diagonal (emb τ a)`). By `ERH.exists_primitive_chart` (erh-14) there
is a number field `L ⊇ K` such that over every number field `T ⊇ L`, on every base change `A′` of
the stage to `Spec 𝓞 T`, the rescaled chart `z′ = (β τ)⁻¹ z_τ` is primitive:
`c • e_τ ∈ lieLattice A′ z′ ↔ c` is an algebraic integer.

`exists_primitive_chart_h_idx`: for that chart, moreover,

`2 log [lieLattice A′ z′ : 𝓞_T^{Φ_s}] / [T : ℚ] = stageDiscrCorrection P s`.

These are the two lattice clauses (`h_eig` / `hprim` and `h_idx`) of the geometric input of the
height bridge, on the base change of the stage, with no hypothesis beyond the stage and an
eigen-chart. The cyclicity of the Lie lattice of `A′` modulo every prime of `𝓞 T` comes from that
of the stage (`IntegralCMStage.exists_generator_lieLattice`) through
`New.Arakelov.lieLattice_baseChange` and the two transport lemmas of
`Lib/CM/Colmez/CyclicLatticeTransport.lean`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField New New.Space New.Arakelov New.Colmez Matrix
  CommRingCat
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel.IntegralCMStage

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
  {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K] (M : IntegralCMStage P s K)

/-- **The primitive eigen-chart of the stage over a finite extension, with the index identity.** -/
theorem exists_primitive_chart_h_idx (emb : P.Φ s → (P.E s →+* K))
    (hemb : ∀ (τ : P.Φ s) (x : P.E s), ((emb τ x : K) : ℂ) = Φ τ x)
    {V : M.principal.group.left.Opens} {z : P.Φ s → Γ(M.principal.group.left, V)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of K)}
    (hz : letI := M.action; IsLieChart M.principal.group (genericBase K) V z m)
    (hm : ∀ a : 𝓞 (P.E s), m a = Matrix.diagonal fun τ ↦ (emb τ a : K)) :
    letI := M.action
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (hKL : K ≤ L),
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T] (hLT : L ≤ T),
        letI := (IntermediateField.inclusion (hKL.trans hLT)).toAlgebra
        ∀ (A' : Over (Spec (of (𝓞 T)))) [AddObj A'] [ModuleObj (𝓞 (P.E s)) A']
          (p : (Over.map (intBase K T)).obj A' ⟶ M.principal.group),
          IsGroupBaseChange (intBase K T) p →
        ∃ (V' : A'.left.Opens) (z' : P.Φ s → Γ(A'.left, V')),
          IsLieChart A' (genericBase T) V' z' (fun a : 𝓞 (P.E s) ↦
            Matrix.diagonal fun τ ↦ (algebraMap K T (emb τ a) : T)) ∧
          (∀ (τ : P.Φ s) (c : T),
            c • (Pi.single τ 1 : P.Φ s → T) ∈ lieLattice A' z' ↔ IsIntegral ℤ c) ∧
          2 * Real.log ((Submodule.span (𝓞 T) (Set.range fun τ : P.Φ s ↦
            (Pi.single τ 1 : P.Φ s → T))).toAddSubgroup.relIndex
              (lieLattice A' z').toAddSubgroup : ℝ) / (Module.finrank ℚ T : ℝ) =
            ERH.MarkedCotangent.stageDiscrCorrection P s := by
  let := M.action
  have hsm := M.relativeDimension
  obtain ⟨L, hNF, hKL, hL⟩ := ERH.exists_primitive_chart hsm hz
  refine ⟨L, hNF, hKL, fun T _ hLT ↦ ?_⟩
  let := (IntermediateField.inclusion (hKL.trans hLT)).toAlgebra
  intro A' _ _ p h
  obtain ⟨β, V', hV, u, hβ, -, -, -, -, hchart, hlat, hprim⟩ := hL T hLT A' p h
  -- the rescaled chart is an eigen-chart with the same characters
  have hz' : IsLieChart A' (genericBase T) V' (scaleChart hV u (pullChart p z))
      (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦ (algebraMap K T (emb τ a) : T)) :=
    hchart _ fun a ↦ by
      rw [hm a, Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      congr 1
      funext τ
      exact mul_comm _ _
  refine ⟨V', scaleChart hV u (pullChart p z), hz', hprim, ?_⟩
  -- the embeddings into `T`
  let emb' : P.Φ s → (P.E s →+* T) := fun τ ↦ (algebraMap K T).comp (emb τ)
  have hemb' (τ : P.Φ s) (x : P.E s) : ((emb' τ x : T) : ℂ) = Φ τ x := hemb τ x
  have hsm' : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) A'.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback h.isPullback hsm
  have h_fg := lieLattice_fg hsm' hz'
  have h_stable (a : 𝓞 (P.E s)) (x : P.Φ s → T)
      (hx : x ∈ lieLattice A' (scaleChart hV u (pullChart p z))) :
      (fun τ ↦ emb' τ a * x τ) ∈ lieLattice A' (scaleChart hV u (pullChart p z)) := by
    have h1 := lieLattice_mulVec_mem hz' a hx
    convert h1 using 1
    funext τ
    rw [Matrix.mulVec_diagonal]
    rfl
  have h_eig (τ : P.Φ s) (y : T) :
      Pi.single τ y ∈ lieLattice A' (scaleChart hV u (pullChart p z)) ↔
        y ∈ (algebraMap (𝓞 T) T).range := by
    have h1 := hprim τ y
    have h2 : y • (Pi.single τ 1 : P.Φ s → T) = Pi.single τ y := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h2] at h1
    rw [h1]
    exact ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ RingOfIntegers.isIntegral_coe r⟩
  -- cyclicity modulo every prime, transported from the stage
  have h_base : lieLattice A' (pullChart p z) = Submodule.span (𝓞 T)
      ((fun c : P.Φ s → K ↦ algebraMap K T ∘ c) '' (lieLattice M.principal.group z : Set _)) :=
    lieLattice_baseChange h hsm hz
  have h_cyc (Q' : Ideal (𝓞 T)) (hQ' : Q'.IsMaximal) :
      ∃ v ∈ lieLattice A' (scaleChart hV u (pullChart p z)),
        lieLattice A' (scaleChart hV u (pullChart p z)) ≤
          Submodule.span (𝓞 T) (Set.range fun a : 𝓞 (P.E s) ↦ fun τ ↦ emb' τ a * v τ) ⊔
            Q' • lieLattice A' (scaleChart hV u (pullChart p z)) := by
    have : (Ideal.comap (algebraMap (𝓞 K) (𝓞 T)) Q').IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap (𝓞 K) (𝓞 T))
        (fun x ↦ (RingOfIntegers.isIntegral x).tower_top) Q'
    have hK := M.exists_generator_lieLattice emb hz hm (Ideal.comap (algebraMap (𝓞 K) (𝓞 T)) Q')
    have hT := exists_generator_of_baseChange (O := 𝓞 K) (O' := 𝓞 T) (algebraMap K T)
      (fun r ↦ rfl)
      (fun (a : 𝓞 (P.E s)) (τ : P.Φ s) ↦ (emb τ a : K)) (lieLattice M.principal.group z)
      (lieLattice A' (pullChart p z)) h_base Q' hK
    exact exists_generator_of_scale (fun (a : 𝓞 (P.E s)) (τ : P.Φ s) ↦ algebraMap K T (emb τ a))
      (lieLattice A' (pullChart p z)) (lieLattice A' (scaleChart hV u (pullChart p z))) β hβ hlat
      Q' hT
  exact ERH.MarkedCotangent.h_idx_of_cyclic_lieLattice P s emb' hemb' _ h_fg h_stable h_cyc h_eig

end ERH.VacuumDescent.CubicalFibreModel.IntegralCMStage
