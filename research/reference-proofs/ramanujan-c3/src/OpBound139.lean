import EntryBound139
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

def boundedFns (ι : Type) : Subalgebra ℂ (ι → ℂ) where
  carrier := {f | ∃ c : ℝ, ∀ n, ‖f n‖ ≤ c}
  algebraMap_mem' z := ⟨‖z‖,fun _ => le_rfl⟩
  add_mem' := by
    rintro f g ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,fun n => (norm_add_le (f n) (g n)).trans (add_le_add (ha n) (hb n))⟩
  mul_mem' := by
    rintro f g ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a*b,fun n => ?_⟩
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (ha n) (hb n) (norm_nonneg _) ((norm_nonneg _).trans (ha n))

theorem op_bound {ι : Type} (f : ι → (End ℂ (Fin m → ℂ)))
    (h : PureComparison.controlled (boundedFns ι) f) :
    ∃ C : ℝ, ∀ i, ‖op m (f i)‖ ≤ C := by
  have hv (v : (Fin m → ℂ)) : ∃ R : ℝ, 0 ≤ R ∧ ∀ i, ‖f i v‖ ≤ R := by
    have he (j : Fin m) : ∃ c : ℝ, ∀ i, ‖f i v j‖ ≤ c := h v (LinearMap.proj j)
    choose c hc using he
    obtain ⟨R,hR⟩ := (Set.finite_range c).bddAbove
    refine ⟨max R 0,le_max_right _ _,fun i => (pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr ?_⟩
    exact fun j => (hc j i).trans ((hR (Set.mem_range_self j)).trans (le_max_left _ _))
  let b := Pi.basisFun ℂ (Fin m)
  choose c hc he using fun j => hv (b j)
  refine ⟨∑ j, c j,fun i => (op m (f i)).opNorm_le_bound (Finset.sum_nonneg fun j _ => hc j) ?_⟩
  intro x
  change ‖f i x‖ ≤ _
  conv => lhs;rw [← b.sum_repr x]
  rw [map_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [map_smul,norm_smul,mul_comm (c j)]
  exact mul_le_mul (norm_le_pi_norm x j) (he j i) (norm_nonneg _) (norm_nonneg _)

#print axioms op_bound
