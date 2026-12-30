import BlockReconstruction
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

def TraceAxes (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (Q : QuasiSplitModel F n) (U : GroupModel F n) (ψ : U.adelic →* ℂˣ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]
    [Algebra (RatFunc k) L] [FunctionField k L] (d : ℕ) (B : Module.Basis (Fin d) F L),
    let b := underPlace F (E := L)
    ∃ c : Coordinates b d, c.base = B.equivFun ∧
    (∀ v, ∃ e : Block b v ≃ₜ+ (Fin d → LocalField v), ⇑e = c.read v) ∧
    ∀ (s : PolySection U d) (A : RadicalData Q U), s.AdditiveMod A.derived →
    (∃ v, CoversAt s A v) →
    ∀ w, let χ := fun t : LocalField w =>
      component (b w) ψ (s.realize (b w) (c.read (b w) (Pi.single (⟨w,rfl⟩ : Fiber b (b w)) t)))
    (∀ x y, χ (x+y) = χ x * χ y) ∧ ∃ t, χ t ≠ 1

theorem trace_axes {ψ : U.adelic →* ℂˣ} (h : AxisTests k Q U ψ) : TraceAxes k Q U ψ := by
  intro L _ _ _ _ _ _ d B b
  have hb : PlaceRestriction b := restriction
  obtain ⟨c,he⟩ := trace_coordinates (k := k) hb B
  refine ⟨c,he,coordinates_equiv (k := k) hb B c he,?_⟩
  rintro s A ha ⟨v,hv⟩
  exact h L b d c s A ha (he.symm ▸ B.equivFun.surjective)
    ⟨v,finite_block (k := k) hb v,hv⟩
