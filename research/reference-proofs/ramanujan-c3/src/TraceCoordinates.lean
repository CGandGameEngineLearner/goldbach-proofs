import TraceBox
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

variable {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

variable [Algebra.IsSeparable F E] {v : Ramanujan.Place F}

variable {d : ℕ}

theorem trace_duals (B : Module.Basis (Fin d) F E) : ∃ a : Fin d → E,
    ∀ i x, Algebra.trace F E (a i * x) = B.equivFun x i := by
  let T := (Algebra.traceForm F E).toDual (traceForm_nondegenerate F E)
  choose a ha using fun i => T.surjective (B.coord i)
  exact ⟨a,fun i x => DFunLike.congr_fun (ha i) x⟩

include k in
theorem all_traces (hb : PlaceRestriction below) (a : E) :
    ∃ g : ∀ v, Block below v →+ LocalField v,
      (∀ v, Continuous (g v)) ∧ (∀ v x, g v (fiberEmbed below v x) = traceReading v a x) ∧
      ∀ᶠ v in cofinite, ∀ x : Block below v, (∀ w, x w ∈ LocalIntegers w.val) →
        g v x ∈ LocalIntegers v := by
  have hf := finite_block (k := k) hb
  have hd := fun v => fiber_dense (k := k) v (hf v) (spare_place (k := k) hb v)
  choose g hc he using fun v =>
    extend_additive _ (hd v) _ (trace_tendsto hb (hf v) a)
  refine ⟨g,hc,he,?_⟩
  filter_upwards [over_cofinite below (integralAlmostEverywhere k a)] with v hv
  exact trace_integral_box hb (hf v) (hd v) a
    (fun w => (embed_integral w.val a).mp (hv _ w.property)) (g v) (hc v) (he v)

include k in
theorem trace_coordinates (hb : PlaceRestriction below) (B : Module.Basis (Fin d) F E) :
    ∃ c : Coordinates below d, c.base = B.equivFun := by
  obtain ⟨a,ha⟩ := trace_duals B
  choose g hc he hi using fun i => all_traces (k := k) hb (a i)
  refine ⟨⟨B.equivFun,fun v => AddMonoidHom.pi (fun i => g i v),
    fun v => continuous_pi (fun i => hc i v),?_,?_⟩,rfl⟩
  · intro x v
    funext i
    change g i v (fiberEmbed below v x) = embedLocal v (B.equivFun x i)
    rw [he,← ha]
    rfl
  filter_upwards [eventually_all.mpr hi] with v hv x hx i
  exact hv i x hx
