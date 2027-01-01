import TraceTendsto
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

variable {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

variable [Algebra.IsSeparable F E] {v : Ramanujan.Place F}

omit [Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] in
theorem integral_box_open (hf : Finite (Fiber below v)) :
    IsOpen {x : Block below v | ∀ w, x w ∈ LocalIntegers w.val} := by
  simp only [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro w
  exact (Valued.isOpen_valuationSubring _).preimage (continuous_apply w)

theorem trace_integral_box (hb : PlaceRestriction below)
    (hf : Finite (Fiber below v)) (hd : DenseRange (fiberEmbed below v))
    (a : E) (ha : ∀ w : Fiber below v, a ∈ w.val.val)
    (g : Block below v →+ LocalField v) (hc : Continuous g)
    (he : ∀ x, g (fiberEmbed below v x) = traceReading v a x)
    (y : Block below v) (hy : ∀ w, y w ∈ LocalIntegers w.val) : g y ∈ LocalIntegers v := by
  let S := {x : Block below v | ∀ w, x w ∈ LocalIntegers w.val}
  let T := g ⁻¹' (LocalIntegers v : Set (LocalField v))
  have hT : IsClosed T := (Valued.isClosed_valuationSubring _).preimage hc
  have hy' : y ∈ Sᶜ ∪ T := by
    refine hd.induction_on (p := fun x => x ∈ Sᶜ ∪ T) y
      ((integral_box_open hf).isClosed_compl.union hT) ?_
    intro x
    refine or_iff_not_imp_left.mpr fun hn => ?_
    have hx : fiberEmbed below v x ∈ S := not_not.mp hn
    change g (fiberEmbed below v x) ∈ LocalIntegers v
    rw [he]
    apply (embed_integral v _).mpr
    apply fiber_integral
    intro w hw
    let i : Fiber below v := ⟨w,Subtype.ext ((hb w).symm.trans hw)⟩
    exact mul_mem (ha i) ((embed_integral w x).mp (hx i))
  exact hy'.resolve_left (fun h => h hy)
