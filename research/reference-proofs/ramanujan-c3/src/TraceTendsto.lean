import SparePlace
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

variable {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

variable [Algebra.IsSeparable F E] {v : Ramanujan.Place F}

def traceReading (v : Ramanujan.Place F) (a : E) : E →+ LocalField v :=
  (embedLocal v).toAddMonoidHom.comp ((Algebra.trace F E).toAddMonoidHom.comp
    (AddMonoidHom.mulLeft a))

omit [Algebra.IsSeparable F E] [FiniteDimensional F E] [Algebra F E] in
theorem small_products (hf : Finite (Fiber below v)) (a : E) :
    ∀ᶠ x : E in comap (fiberEmbed below v) (𝓝 0),
      ∀ w : Fiber below v, a * x ∈ w.val.val := by
  apply eventually_all.mpr
  intro w
  have ho : IsOpen (LocalIntegers w.val : Set (LocalField w.val)) :=
    Valued.isOpen_valuationSubring _
  let f (z : Block below v) := embedLocal w.val a * z w
  have hc : Continuous f := continuous_const.mul (continuous_apply w)
  have hz : f 0 ∈ LocalIntegers w.val := by
    change _ * (0 : LocalField w.val) ∈ _
    rw [mul_zero]
    exact zero_mem _
  refine mem_comap.mpr ⟨_,(ho.preimage hc).mem_nhds hz,?_⟩
  intro x hx
  change a * x ∈ w.val.val
  rw [← embed_integral,map_mul]
  exact hx

theorem trace_tendsto (hb : PlaceRestriction below) (hf : Finite (Fiber below v)) (a : E) :
    Tendsto (traceReading v a) (comap (fiberEmbed below v) (𝓝 0)) (𝓝 0) := by
  intro s hs
  obtain ⟨b,_,h⟩ := rational_ball v hs
  rw [mem_map]
  filter_upwards [small_products hf (algebraMap F E b⁻¹ * a)] with x hx
  apply h (Algebra.trace F E (a*x))
  rw [div_eq_mul_inv,mul_comm,← smul_eq_mul,← map_smul,Algebra.smul_def,← mul_assoc]
  apply fiber_integral
  intro w hw
  exact hx ⟨w,Subtype.ext ((hb w).symm.trans hw)⟩
