import IntegralShift
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open MeasureTheory GroupModel Module
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
    {G U : GroupModel F n} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : G.adelic →* End ℂ V} {e : V →ₗ[ℂ] ℂ} {ψ : U.adelic →* ℂˣ} {h : U.geom ≤ G.geom}
    {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

theorem linear_period {L : V → ℂ} (hp : HasPeriod k π e h ψ L) :
    ∃ l : V →ₗ[ℂ] ℂ, ∀ x, l x = L x := by
  let : MeasurableSpace (U.cosets k) := borel _
  obtain ⟨_,μ,_,hi⟩ := hp
  refine ⟨{ toFun := L, map_add' := ?_, map_smul' := ?_ },fun _ => rfl⟩
  · intro x y
    rw [← (hi (x+y)).2,← (hi x).2,← (hi y).2,← integral_add (hi x).1 (hi y).1]
    congr 1
    funext q
    simp only [periodValue,map_add,mul_add]
  · intro c x
    change L (c • x) = c • L x
    rw [← (hi (c • x)).2,← (hi x).2,← integral_smul]
    congr 1
    funext q
    simp only [periodValue,map_smul,smul_eq_mul]
    exact mul_left_comm _ _ _

theorem translate_eval {A : Type} [Group A] (ρ : A →* End ℂ V) (s t : A) (v : V) :
    ρ (s * t)⁻¹ (ρ s v) = ρ t⁻¹ v := by
  rw [mul_inv_rev,← mul_apply_eq_comp,← map_mul,inv_mul_cancel_right]

theorem shift_period (he : RationalEval k π e) (hψ : (U.diagonal k).range ≤ ψ.ker)
    (u : U.adelic) (x : V) (m : U.adelic) :
    periodValue π e h ψ (π (adelicMap h u) x) (↑(u*m) : U.cosets k).out =
      (ψ u : ℂ) * periodValue π e h ψ x (↑m : U.cosets k).out := by
  rw [period_lift k π e he h ψ hψ,period_lift k π e he h ψ hψ]
  unfold periodValue
  rw [map_mul ψ,Units.val_mul,map_mul (adelicMap h),translate_eval π]
  exact mul_assoc _ _ _

theorem period_equivariant {L : V → ℂ} (he : RationalEval k π e)
    (hp : HasPeriod k π e h ψ L) (u : U.adelic) (x : V) :
    L (π (adelicMap h u) x) = (ψ u : ℂ) * L x := by
  let : MeasurableSpace (U.cosets k) := borel _
  obtain ⟨hψ,μ,hμ,hi⟩ := hp
  rw [← (hi (π _ x)).2,← (hi x).2]
  let : Fact (∀ v, IsOpen (U.level v : Set (U.localPoints v))) :=
    ⟨fun v => (level_compact_open k U v).2⟩
  exact shift_integral (H := (U.diagonal k).range) μ hμ.2
    (fun q => periodValue π e h ψ (π (adelicMap h u) x) q.out)
    (fun q => periodValue π e h ψ x q.out) u (ψ u : ℂ) (shift_period he hψ u x)
