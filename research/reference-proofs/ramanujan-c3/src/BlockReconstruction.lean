import CompleteEmbedding
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

variable {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

variable [Algebra.IsSeparable F E] {v : Ramanujan.Place F}

variable {d : ℕ}

omit [Algebra.IsSeparable F E] in
theorem reconstruction (hb : PlaceRestriction below) (B : Module.Basis (Fin d) F E)
    (v : Ramanujan.Place F) :
    ∃ g : (Fin d → LocalField v) → Block below v, Continuous g ∧
      ∀ x : E, g (diagonalVector v (B.equivFun x)) = fiberEmbed below v x := by
  choose j hc he using fun w : Fiber below v =>
    completion_map ((hb w.val).trans (congrArg Subtype.val w.property))
  let g (y : Fin d → LocalField v) (w : Fiber below v) :=
    ∑ i, j w (y i) * embedLocal w.val (B i)
  refine ⟨g,continuous_pi fun w => continuous_finsetSum _ fun i _ =>
    ((hc w).comp (continuous_apply i)).mul continuous_const,?_⟩
  intro x
  funext w
  change _ = embedLocal w.val x
  simp only [g,diagonalVector,he,← map_mul,← map_sum,← Algebra.smul_def,B.sum_equivFun]

include k in
theorem coordinates_equiv (hb : PlaceRestriction below) (B : Module.Basis (Fin d) F E)
    (c : Coordinates below d) (he : c.base = B.equivFun) (v : Ramanujan.Place F) :
    ∃ e : Block below v ≃ₜ+ (Fin d → LocalField v), ⇑e = c.read v := by
  obtain ⟨g,hg,hx⟩ := reconstruction hb B v
  have ha (x : E) : c.read v (fiberEmbed below v x) = diagonalVector v (B.equivFun x) := by
    rw [← he]
    exact c.diagonal x v
  have hd := fiber_dense (k := k) v (finite_block (k := k) hb v) (spare_place (k := k) hb v)
  have hl : g ∘ c.read v = id :=
    hd.equalizer (hg.comp (c.continuous v)) continuous_id (funext fun x => by
      simp only [Function.comp_apply,ha,hx,id_eq])
  have hr : c.read v ∘ g = id := by
    apply (dense_vector v).equalizer ((c.continuous v).comp hg) continuous_id
    funext x
    obtain ⟨y,rfl⟩ := B.equivFun.surjective x
    simp only [Function.comp_apply,hx,ha,id_eq]
  exact ⟨⟨⟨⟨c.read v,g,congrFun hl,congrFun hr⟩,map_add _⟩,c.continuous v,hg⟩,rfl⟩
