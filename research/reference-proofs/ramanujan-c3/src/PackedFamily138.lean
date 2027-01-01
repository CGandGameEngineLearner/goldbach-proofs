import PackNil138
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels
attribute [local instance] analytic analytic_group analytic_t2
open ModelSpace
variable {R : ℝ} (x : packed B R)

theorem pack_tangent : Tangent B.J x.val.2.toLinearMap := by
  apply UniCurve.velocity_tangent (fun t => x.val.1 (upper t)) (fun t => in_group x _)
  · rw [pack_exp,truncated_zero_time _ (by omega)]
  simp_rw [pack_exp]
  exact truncVelocity _ _ (pack_nil x)

def pack_family (B : DualFrame W (Fin m → ℂ)) (R : ℝ) :
    Family {u : B.G | u.val ∈ ball m R} (fun y : packed B R => intoGroup y) where
  compact := compact_cut B R
  cont s := ((eval_cont m s).comp continuous_subtype_val).subtype_mk _
  fibers := closed_fiber analytic_coeff B
  coeff l := (analytic_coeff l).comp continuous_subtype_val
  N y := y.val.2.toLinearMap
  tangent := pack_tangent
  exp y := ⟨m+2,by omega,pack_nil y,pack_exp y⟩
  inside := in_group
  alg := pack_regular

theorem packed_models (h : UniformBound D B) : SimultaneousModels D B := by
  obtain ⟨c,hc⟩ := h
  refine ⟨inferInstance,inferInstance,inferInstance,packed B c,inferInstance,
    isCompact_iff_compactSpace.mp (pack_compact B c),_,_,pack_family B c,?_⟩
  intro Q φ he hb
  obtain ⟨g,hg,hw,hs⟩ := hc Q φ he hb
  let k := shifted (baseKind Q φ he) g.val
  have hi : ∀ s, k.f s ∈ B.J := fun s =>
    B.J.mul_mem (B.J.mul_mem hg (he.2.1 s)) (B.J.inv_mem hg)
  have hx : data k ∈ packed B c := subset_closure ⟨k,⟨hs,hi⟩,rfl⟩
  exact ⟨g,⟨data k,hx⟩,hg,in_ball c φ g hw,fun s => Subtype.ext rfl⟩

#print axioms packed_models
