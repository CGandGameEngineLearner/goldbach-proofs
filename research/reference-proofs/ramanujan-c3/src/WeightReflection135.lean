import NormalAction135
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

theorem rank_one_action (φ : RankOne →* GLPoints m ℂ)
    (hu : ∀ z, φ (elementary z) = u z) (hv : ∀ z, φ (negative z) = v z)
    (hp : RootMap T (neutral B) b u) (hn : RootMap T (neutral B) (-b) v) :
    ∃ A : Weight r →+ Weight r, Function.Involutive A ∧ A b = -b ∧
      ∀ t, ∃ s, φ reflection * T.t t * (φ reflection)⁻¹ = T.t s ∧
        ∀ x, wtEval (A x) t = wtEval x s := by
  let w := φ reflection
  choose q eq using pair_normalizes φ hu hv hp hn
  obtain ⟨A,hA⟩ := normalizer_action eq
  refine ⟨A,?_,?_,fun t => ⟨_,eq t,fun x => hA x t⟩⟩
  · have k : w*w ∈ T.t.range := by
      rw [show w*w = φ (reflection * reflection) from (map_mul φ _ _).symm]
      apply pair_diagonal φ hu hv hp hn <;>
        rw [show ∀ a b : RankOne, (a*b).val = a.val * b.val from fun _ _ => rfl] <;>
        simp [reflection,Matrix.mul_apply,Fin.sum_univ_two]
    obtain ⟨a,ha⟩ := k
    have e (t) : q (q t) = t := by
      apply T.injective
      rw [← eq,← eq]
      change w * (w * T.t t * w⁻¹) * w⁻¹ = _
      rw [show w * (w * T.t t * w⁻¹) * w⁻¹ = (w*w) * T.t t * (w*w)⁻¹ by group,
        ← ha,← map_mul, mul_comm a t,map_mul,mul_inv_cancel_right]
    intro x
    apply weight_ext
    intro t
    rw [hA,hA,e]
  apply weight_ext
  intro t
  rw [hA,pair_inverts φ hu hv hp hn t _ (eq t)]
  simp [wtEval]

#print axioms rank_one_action
