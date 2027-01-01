import Conjectures.Liuxiv.FunctionFieldRectangularQuotient
import Conjectures.Liuxiv.FunctionFieldRectangularAverage
noncomputable section
namespace Liuxiv.FunctionFieldRectangularPeriod
open MeasureTheory Matrix GeneralLinearLastColumn GeneralLinearRectangularRadical
open FunctionFieldRectangularQuotient FunctionFieldRectangularAverage
open FunctionFieldColumnTransform FunctionFieldVectorFourier UnipotentPeriodAverage
open UnipotentGroupExtension

section Push

variable {U W : Type*} [Group U] [Group W] [TopologicalSpace U] [TopologicalSpace W]
    (Γ : Subgroup U) (Δ : Subgroup W) (u : U →* W) (hu : Continuous u)
    (hl : ∀ a ∈ Γ, u a ∈ Δ) (hs : Function.Surjective u)
    (M : (U → ℂ) → ℂ) (hm : Normalized Γ M)

include hu hl in
theorem pull (f : W → ℂ) (hf : Smooth Δ f) :
    Smooth Γ (f ∘ u) := by
  refine ⟨hf.1.comp_continuous hu, ?_⟩
  intro a ha x
  simp only [Function.comp_apply, map_mul, hf.2 _ (hl a ha)]

include hu hl hs hm in
theorem push : Normalized Δ (fun f => M (f ∘ u)) := by
  constructor
  · exact hm.const
  · intro f g hf hg
    exact hm.add _ _ (pull Γ Δ u hu hl f hf) (pull Γ Δ u hu hl g hg)
  · intro f hf b
    obtain ⟨a, rfl⟩ := hs b
    have he := hm.shift _ (pull Γ Δ u hu hl f hf) a
    simpa only [Function.comp_def, map_mul] using he

end Push

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    (h : IsGlobalFunctionField k F) (J : Means k F) (hJ : ∀ d, Normalized (points h d) (J d))
    (r n : ℕ)

def restrict (f : G k F n → ℂ) (a : A k F r n) := f a.val

theorem restrict_smooth (f : G k F n → ℂ) (hf : fixed h r n f) (hl : IsLocallyConstant f) :
    Smooth (lattice r n h) (restrict r n f) := by
  refine ⟨hl.comp_continuous continuous_subtype_val, ?_⟩
  intro a ha g
  obtain ⟨b, hb⟩ := (lattice_iff r n h a).mp ha
  change f (a.val * g.val) = _
  rw [← hb]
  exact hf b.val b.property g.val

variable (M : (A k F r n → ℂ) → ℂ) (hm : Normalized (lattice r n h) M)

include hm hJ in
theorem next_normalized (hr : r ≤ n) :
    Normalized (lattice r (n+1) h)
      (fun f => M (fun a => J n (fun x => f (pair r n _ hr (a,x))))) := by
  have := FunctionFieldRectangularQuotient.compact r n h
  have := FunctionFieldVectorFourier.quotient_compact h n
  have := ProductPeriodAverage.compact (lattice r n h) (points h n) (exhaustion r n h)
    (pi_exhaustion (Fin n) (adele_exhaustion h))
  exact push ((lattice r n h).prod (points h n)) (lattice r (n+1) h) (pair r n _ hr)
    (pair_continuous r n _ hr) (pair_mem r n h hr) (pair_surjective r n _ hr) _
    (ProductPeriodAverage.normalized _ _ M (J n) hm (hJ n))

include hm hJ in
theorem next_integral (hr : r ≤ n)
    (L : (A k F r (n+1) → ℂ) → ℂ) (hL : Normalized (lattice r (n+1) h) L)
    (f : G k F (n+1) → ℂ) (hf : fixed h r (n+1) f) (hl : IsLocallyConstant f) :
    L (restrict r (n+1) f) = M (restrict r n (step J r n f)) := by
  have := FunctionFieldRectangularQuotient.compact r (n+1) h
  exact Normalized.unique _ _ (exhaustion r (n+1) h) (restrict_smooth h r (n+1) f hf hl)
    hL (next_normalized h J hJ r n M hm hr)

include hm in
theorem endpoint (hr : n ≤ r) (f : G k F n → ℂ) :
    M (restrict r n f) = f 1 := by
  have he : restrict r n f = fun _ => f 1 := by
    funext a
    rw [FunctionFieldRectangularQuotient.trivial r n _ hr a]
    rfl
  rw [he, hm.const]

include hm hJ in
theorem by_columns (f : G k F n → ℂ) (hf : fixed h r n f) (hl : IsLocallyConstant f) :
    M (restrict r n f) = rect J r n f := by
  induction n with
  | zero => rw [endpoint h r 0 M hm (Nat.zero_le _) f, rect_le J _ _ (Nat.zero_le _) f]
  | succ n ih =>
    by_cases hr : r ≤ n
    · obtain ⟨N, hN⟩ := mean_exists r n h
      rw [next_integral h J hJ r n N hN hr M hm f hf hl, rect_succ J r n hr]
      exact ih N hN _ (step_fixed h J r n f hf) (step_lc h J r n f hf hl hr)
    · rw [endpoint h r _ M hm (by omega), rect_le J _ _ (by omega)]

def slice (f : G k F n → ℂ) (t : G k F n) (a : A k F r n) := f (a.val * t)

theorem slice_smooth (f : G k F n → ℂ) (hf : fixed h r n f)
    (hl : IsLocallyConstant f) (t : G k F n) : Smooth (lattice r n h) (slice r n f t) :=
  restrict_smooth h r n _ (fixed_translate h r n f hf t)
    (hl.comp_continuous (continuous_id.mul continuous_const))

section Measure

variable [MeasurableSpace (A k F r n ⧸ lattice r n h)]
    [BorelSpace (A k F r n ⧸ lattice r n h)]
    (μ : Measure (A k F r n ⧸ lattice r n h)) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure (A k F r n) (A k F r n ⧸ lattice r n h) μ]

def integral (f : G k F n → ℂ) (t : G k F n) :=
  average (lattice r n h) μ (slice r n f t)

include hJ in
theorem integral_eq (f : G k F n → ℂ) (hf : fixed h r n f)
    (hl : IsLocallyConstant f) (t : G k F n) :
    integral h r n μ f t = rect J r n (fun g => f (g*t)) := by
  have := FunctionFieldRectangularQuotient.compact r n h
  exact by_columns h J hJ r n _ (average_normalized (lattice r n h) μ) _
    (fixed_translate h r n f hf t) (hl.comp_continuous (continuous_id.mul continuous_const))

theorem independent (ν : Measure (A k F r n ⧸ lattice r n h)) [IsProbabilityMeasure ν]
    [SMulInvariantMeasure (A k F r n) (A k F r n ⧸ lattice r n h) ν]
    (f : G k F n → ℂ) (hf : fixed h r n f) (hl : IsLocallyConstant f) :
    integral h r n μ f = integral h r n ν f := by
  have := FunctionFieldRectangularQuotient.compact r n h
  funext t
  exact Normalized.unique _ _ (exhaustion r n h) (slice_smooth h r n f hf hl t)
    (average_normalized _ μ) (average_normalized _ ν)

theorem translation (f : G k F n → ℂ) (hf : fixed h r n f)
    (hl : IsLocallyConstant f) (t : G k F n) (u : A k F r n) :
    integral h r n μ f (u.val*t) = integral h r n μ f t := by
  have := FunctionFieldRectangularQuotient.compact r n h
  have he := (average_normalized (lattice r n h) μ).shift _ (slice_smooth h r n f hf hl t) u
  simp only [slice, Subgroup.coe_mul, mul_assoc] at he
  exact he

end Measure

def vanishing (f : G k F n → ℂ) : Prop :=
  ∀ [MeasurableSpace (A k F r n ⧸ lattice r n h)] [BorelSpace (A k F r n ⧸ lattice r n h)]
    (μ : Measure (A k F r n ⧸ lattice r n h)), IsProbabilityMeasure μ →
      SMulInvariantMeasure (A k F r n) (A k F r n ⧸ lattice r n h) μ →
        ∀ t, integral h r n μ f t = 0

include hJ in
theorem vanishing_iff (f : G k F n → ℂ) (hf : fixed h r n f) (hl : IsLocallyConstant f) :
    vanishing h r n f ↔ ∀ t, rect J r n (fun g => f (g*t)) = 0 := by
  constructor
  · intro hv t
    let := borel (A k F r n ⧸ lattice r n h)
    have : BorelSpace (A k F r n ⧸ lattice r n h) := ⟨rfl⟩
    obtain ⟨μ, ⟨hp, _, hi⟩, _⟩ := FunctionFieldRectangularQuotient.probability r n h
    rw [← integral_eq h J hJ r n μ f hf hl]
    exact hv μ hp hi t
  · intro hv _ _ μ hp hi t
    rw [integral_eq h J hJ r n μ f hf hl, hv]

def cuspidal (f : G k F n → ℂ) : Prop :=
  ∀ i, 0 < i → i < n → vanishing h i n f

include hJ in
theorem criterion (f : G k F n → ℂ) (hf : mirabolic h n f) (hl : IsLocallyConstant f) :
    cuspidal h n f ↔ cusp J n f := by
  unfold cuspidal cusp
  exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun _ =>
    vanishing_iff h J hJ i n f (of_mirabolic h i n f hf) hl

theorem vanishing_single [MeasurableSpace (A k F r n ⧸ lattice r n h)]
    [BorelSpace (A k F r n ⧸ lattice r n h)]
    (μ : Measure (A k F r n ⧸ lattice r n h)) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure (A k F r n) (A k F r n ⧸ lattice r n h) μ]
    (f : G k F n → ℂ) (hf : fixed h r n f) (hl : IsLocallyConstant f) :
    vanishing h r n f ↔ ∀ t, integral h r n μ f t = 0 := by
  constructor
  · exact fun hv => hv μ inferInstance inferInstance
  · have := FunctionFieldRectangularQuotient.compact r n h
    have hm := average_normalized (lattice r n h) μ
    intro hv m bm ν hp hi t
    exact (Normalized.unique _ _ (exhaustion r n h) (slice_smooth h r n f hf hl t)
      (average_normalized _ ν) hm).trans (hv t)

theorem translate (f : G k F n → ℂ) (hc : cuspidal h n f) (b : G k F n) :
    cuspidal h n (fun t => f (t*b)) := by
  intro i hi hin m bm μ hp hs t
  have he := hc i hi hin μ hp hs (t*b)
  have heq : slice i n (fun t => f (t*b)) t = slice i n f (t*b) := by
    funext a
    rw [slice, slice, mul_assoc]
  unfold integral
  rw [heq]
  exact he

theorem small (hn : n ≤ 1) (f : G k F n → ℂ) : cuspidal h n f := by
  intro i hi hin
  omega

include hJ in
theorem column (hn : 0 < n) (f : G k F (n+1) → ℂ) (hf : mirabolic h (n+1) f)
    (hl : IsLocallyConstant f) (hc : cuspidal h (n+1) f) (t : G k F (n+1)) :
    J n (fun x => f (insertCol x * t)) = 0 :=
  column_zero J n hn f ((criterion h J hJ (n+1) f hf hl).mp hc) t

end Liuxiv.FunctionFieldRectangularPeriod
end
