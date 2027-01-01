import Block151
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
namespace JointSelection
variable {I J A : Type}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open scoped InnerProductSpace
variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

structure BatchLift (s : Finset I) (T : I → End ℂ E) (b : E)
    (U : I → End ℂ H) (y : H) where
  lift : E →ₗ[ℂ] H
  value : lift b = y
  move : ∀ i ∈ s, lift (T i b) = U i y
  scale : ℝ
  positive : 0 < scale
  norm : ∀ z ∈ Submodule.span ℂ (insert b ((fun i => T i b) '' (s : Set I))),
    ‖lift z‖ = scale * ‖z‖

theorem lift_error {s : Finset I} {T : I → End ℂ E} {b : E}
    {U : I → End ℂ H} {y : H} (q : BatchLift s T b U y)
    {c : I → ℂ} {δ : ℝ} (h : residual s T c b < δ^2 * ‖b‖^2) :
    residual s U c y < δ^2 * ‖y‖^2 := by
  let V := Submodule.span ℂ (insert b ((fun i => T i b) '' (s : Set I)))
  have hb : b ∈ V := Submodule.subset_span (Set.mem_insert b _)
  have hn : ‖y‖ = q.scale * ‖b‖ := (congrArg norm q.value.symm).trans (q.norm b hb)
  have e : residual s U c y = q.scale^2 * residual s T c b := by
    unfold residual
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hk : T i b ∈ V := Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i,hi,rfl⟩)
    have ha := q.norm _ (V.sub_mem hk (V.smul_mem (c i) hb))
    rw [map_sub,map_smul,q.move i hi,q.value] at ha
    rw [ha,mul_pow]
  rw [e,hn,mul_pow,mul_left_comm (δ^2)]
  exact mul_lt_mul_of_pos_left h (sq_pos_of_pos q.positive)

theorem lift_block {u : Finset A} {x : A → H} (h : Orthogonal u x)
    {s : Finset I} {t : Finset J} {T : I → End ℂ E} {U : J → End ℂ L}
    {T' : I → End ℂ H} {U' : J → End ℂ H} {b : E} {z : L}
    {c : I → ℂ} {d : J → ℂ} {v : A → I → ℂ} {w : A → J → ℂ}
    (hv : EigenOn s u x T' v) (hw : EigenOn t u x U' w)
    (p : BatchLift s T b T' (∑ a ∈ u, x a)) (q : BatchLift t U z U' (∑ a ∈ u, x a))
    {ε η : ℝ} (he : 0 < ε) (ht : 0 < η)
    (e : residual s T c b < (ε/3)^2 * ‖b‖ ^ 2)
    (f : residual t U d z < (η/3)^2 * ‖z‖ ^ 2) :
    ∃ a ∈ u, x a ≠ 0 ∧ error s (v a) c < ε^2 ∧ error t (w a) d < η^2 :=
  one_block h hv hw he ht (lift_error p e) (lift_error q f)

#print axioms lift_block
