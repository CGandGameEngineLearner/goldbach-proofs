import WeightPull135
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

variable {g : GLPoints m ℂ} {q : SplitPoints r ℂ → SplitPoints r ℂ}
  (eq : ∀ t, g * T.t t * g⁻¹ = T.t (q t))

theorem weight_ext {x y : Weight r} (e : ∀ t : SplitPoints r ℂ, wtEval x t = wtEval y t) : x = y :=
  character_injective (MonoidHom.ext fun t => congrArg Units.val (e t))

include eq in
theorem normalizer_action :
    ∃ A : Weight r →+ Weight r, ∀ x t, wtEval (A x) t = wtEval x (q t) := by
  choose a ha using normalizer_weight eq
  let A : Weight r →+ Weight r := {
    toFun := fun x => ∑ i, x i • a i
    map_zero' := by simp
    map_add' := by intro x y; simp [add_smul,Finset.sum_add_distrib] }
  refine ⟨A,fun x t => ?_⟩
  change (∏ j, t j ^ ((∑ i, x i • a i : Weight r) j)) = ∏ i, (q t i) ^ x i
  have prod (u : ℂˣ) (s : Finset (Fin r)) (f : Fin r → ℤ) :
      u ^ (∑ i ∈ s, f i) = ∏ i ∈ s, u ^ (f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,_root_.zpow_add,ih]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,prod]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  rw [← ha i t,wtEval,← Finset.prod_zpow]
  apply Finset.prod_congr rfl
  intro j _
  rw [← _root_.zpow_mul,mul_comm]

#print axioms normalizer_action
