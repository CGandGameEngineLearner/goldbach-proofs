import Conjectures.LanglandsBridges.Assembly.FrobeniusRealization

open LiuSynthesis LiuAssembly
noncomputable section
namespace DanusWeil.Places
variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
variable [Algebra (Polynomial k) F] [Algebra (RatFunc k) F]
  [IsScalarTower (Polynomial k) (RatFunc k) F]
  [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
attribute [local instance] Atlas.ring Atlas.dedekind Atlas.algebra Atlas.fractions Atlas.constants Atlas.ft
local notation "O₁" => (Atlas.R (reciprocalChart k F))

def Aligned (v : Point F k) (V : ValuationSubring (AlgebraicClosure F))
    (g : W k F) : Prop :=
  V.valuation.IsEquiv ((charts k F O₁ v).valuation.comap
    (act k F g).toRingEquiv.toRingHom)

/-- Fix one comparison element of the Weil group before choosing any lifts,
target groups or parameters. -/
theorem align_prolongation (v : Point F k) (V : ValuationSubring (AlgebraicClosure F))
    (hV : ∀ x : F, algebraMap F (AlgebraicClosure F) x ∈ V ↔ x ∈ basePlace F k v) :
    Nonempty (ArithmeticLift k F V.valuation (localDegree k F O₁ v)) ∧
    ∃ g : W k F, Aligned k F v V g := by
  let j := algebraMap F (AlgebraicClosure F)
  let ν := (charts k F O₁ v).valuation
  have eq : (V.valuation.comap j).IsEquiv (ν.comap j) := by
    apply Valuation.isEquiv_iff_val_le_one.mpr
    intro x
    change V.valuation (j x) ≤ 1 ↔ (charts k F O₁ v).valuation (j x) ≤ 1
    rw [ValuationSubring.valuation_le_one_iff,ValuationSubring.valuation_le_one_iff]
    exact (hV x).trans (restricts F k v x).symm
  have hne : Nonempty (ArithmeticLift k F V.valuation (localDegree k F O₁ v)) := by
    apply exists_lift
    intro x hx
    let z := standardLift k F v
    have hb := z.residue (j x) ((Valuation.isEquiv_iff_val_le_one.mp eq).mp hx)
    rw [show z.σ (j x) = j x from z.σ.commutes x,Valuation.map_sub_swap] at hb
    rw [← map_pow,← map_sub] at hb ⊢
    exact eq.lt_one_iff_lt_one.mpr hb
  exact ⟨hne,weil_conjugate k F V.valuation ν (degree_card k F v).2 (Classical.choice hne) eq⟩

/-- No class-invariance axiom is needed. Conjugate the Weil element
to the chosen place before evaluating the parameter. -/
theorem aligned_value {v : Point F k} {V : ValuationSubring (AlgebraicClosure F)}
    {g : W k F} (hg : Aligned k F v V g) {B : Type} [Group B] (ρ : W k F →* B)
    (hu : inertiaAt k F v ≤ ρ.ker)
    (z : ArithmeticLift k F V.valuation (localDegree k F O₁ v)) (y : LiftAt k F v) :
    ρ (g * z.geometric * g⁻¹) = ρ y.geometric := by
  obtain ⟨w,hw⟩ := transport_lift k F V.valuation (charts k F O₁ v).valuation z g hg
  rw [← hw]
  exact ArithmeticLift.independent (fun i => (charts k F O₁ i).valuation) v ρ hu w y


/-- The parameter of Theorem 1.3 may be given on an initial open set D.
Keep the whole inertia-trivial locus, including any good points outside D. -/
theorem matches_quotient (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
    {B : Type} [Group B] (R D : Set (Point F k)) (hR : (Rᶜ).Finite) (hD : (Dᶜ).Finite)
    (τ : WeilOver k F (basePlace F k '' D) →* B) (tt : B → B) :
    let ρ := τ.comp (project k F (basePlace F k '' D))
    R ∩ D ⊆ goodFor k F R ρ ∧
    Matches k F (goodFor k F R ρ) ρ tt (fun v => tt (ρ (standardLift k F v).geometric)) := by
  intro ρ
  have hsub : R ∩ D ⊆ goodFor k F R ρ := by
    intro v hv
    refine ⟨hv.1, ?_⟩
    intro w hw
    have h : w ∈ (project k F (basePlace F k '' D)).ker := by
      rw [projection_kernel k F full (charts k F O₁) (basePlace F k) D (restricts F k)]
      exact Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨v,hv.2,hw⟩)
    dsimp [ρ]
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp h,map_one]
  refine ⟨hsub,?_,fun _ hv => hv.2,?_,?_⟩
  · have hfin : ((R ∩ D)ᶜ).Finite := by rw [Set.compl_inter]; exact hR.union hD
    exact hfin.subset (Set.compl_subset_compl.mpr hsub)
  · intro v hv z
    exact congrArg tt (ArithmeticLift.independent (fun i => (charts k F O₁ i).valuation)
      v ρ hv.2 z (standardLift k F v))
  · intro v hv V hV
    obtain ⟨hne,g,hg⟩ := align_prolongation k F v V hV
    refine ⟨hne,fun z => ⟨g,?_⟩⟩
    rw [← map_inv, ← map_mul, ← map_mul]
    exact aligned_value k F hg ρ hv.2 z (standardLift k F v)

#print axioms matches_quotient

variable {B : Type} [Group B] {U R : Set (Point F k)} {ρ : W k F →* B}
  {tt : B → B} {target : Point F k → B}
  (hm : Matches k F U ρ tt target) (hR : U ⊆ R)

variable (G : Point F k → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))] [DecidableEq (Point F k)]
  {A : Type} [AddCommGroup A] [Module ℂ A]
  (ρA : Representation ℂ (Adeles G K) A)
  (J X : Point F k → Type) [∀ v, CommGroup (X v)]
  (a : ∀ v, J v → G v)
  (ev : ∀ v, J v → (X v →* ℂˣ) → ℂ)
  (χ : ∀ v, B → X v →* ℂˣ)
variable (n : ∀ v : goodFor k F R ρ, J v.val → ℕ) (b : ∀ v j, Fin (n v j) → G v.val)
  (hb : ∀ v j, Reps (K v.val) (a v.val j) (n v j) (b v j))


include hm hR hb in
/-- Finite tests may use any prolongation and any compatible comparison
to the original local chart. The same resulting parameter works at every
place of U, including when the transferred parameter has a larger good set. -/
theorem Matches.of_transported [∀ i, T2Space (G i)]
    (hK : ∀ i, IsCompact (K i : Set (G i)))
    (cover : ∀ (v : goodFor k F R ρ) h,
      ∃ j, h ∈ DoubleCoset.doubleCoset (a v.val j) (K v.val) (K v.val))
    (V : goodFor k F R ρ → ValuationSubring (AlgebraicClosure F))
    (g : goodFor k F R ρ → W k F)
    (hg : ∀ v : goodFor k F R ρ, Aligned k F v.val (V v) (g v))
    (z : ∀ v, ArithmeticLift k F (V v).valuation (localDegree k F O₁ v.val))
    (h : SolvableAtOneLevel G K (goodFor k F R ρ) ρA (fun v => J v.val) (fun v => X v.val)
      (fun v => ev v.val)
      (fun v => χ v.val (tt (ρ (g v * (z v).geometric * (g v)⁻¹)))) n b) :
    Realizes G K U ρA (fun v => J v.val) (fun v => X v.val)
      (fun v => a v.val) (fun v => ev v.val) (fun v => χ v.val (target v.val)) := by
  apply hm.of_finite k F hR G K ρA J X a ev χ (fun v => standardLift k F v.val) n b hb hK cover
  have eq : (fun v : goodFor k F R ρ => χ v.val (tt (ρ (g v * (z v).geometric * (g v)⁻¹)))) =
      (fun v : goodFor k F R ρ => χ v.val (tt (ρ (standardLift k F v.val).geometric))) := by
    funext v
    rw [aligned_value k F (hg v) ρ v.property.2 (z v) (standardLift k F v.val)]
  rw [← eq]
  exact h

#print axioms Matches.of_transported
#print axioms align_prolongation
#print axioms aligned_value
end DanusWeil.Places
