import Conjectures.LanglandsBridgesLiu.Assembly.CentralWords
namespace LiuGlobalTransfer.CentralWeil
noncomputable section
open Topology Filter
set_option maxHeartbeats 4000000
variable {k Γ : Type} [NormedField k] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {n : ℕ}
variable {L : Subgroup (Mat k n)ˣ} (τ : Γ →* Equiv.Perm (Fin n))
theorem traceCont {W : Subgroup Γ} {ρ : Γ → L} (hr : cy τ W ρ)
    {S : Set Γ} (hs : S ⊆ (W : Set Γ)) (op : IsOpen (τ.ker : Set Γ))
    (ct : ∀ i j, ContinuousOn (fun g => (ρ g).val.val i j) S)
    (a : Γ) (ha : a ∈ W) :
    ContinuousOn (fun g => Matrix.trace ((ρ (g*a)).val.val * ETP.per k τ (g*a))) S := by
  intro g hg
  let A := act τ g (ρ a).val.val
  let D := ETP.per k τ (g*a)
  have e : ∀ᶠ x in (nhds g), τ x = τ g := by
    have h : ∀ᶠ x in (nhds g), g⁻¹*x ∈ τ.ker :=
      (continuous_const.mul continuous_id).continuousAt.eventually
        (op.eventually_mem (show g⁻¹*g ∈ τ.ker by simp))
    filter_upwards [h] with x hx
    symm
    simpa [MonoidHom.mem_ker,map_mul,inv_mul_eq_one] using hx
  have t : ContinuousOn (fun x => Matrix.trace ((ρ x).val.val * A * D)) S := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    fun_prop
  apply (t g hg).congr_of_eventuallyEq
  filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds e,self_mem_nhdsWithin] with x ex hx
  rw [hr x (hs hx) a ha]
  simp only [A,D,ETP.per,act,map_inv,map_mul,ex]
  rw [hr g (hs hg) a ha]
omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
theorem inertTrace {W : Subgroup Γ} {ρ : Γ → L} (hr : cy τ W ρ)
    {g : Γ} (hg : g ∈ W) (tg : τ g = 1) (rg : ρ g = 1)
    (a : Γ) (ha : a ∈ W) :
    Matrix.trace ((ρ (g*a)).val.val * ETP.per k τ (g*a)) =
      Matrix.trace ((ρ a).val.val * ETP.per k τ a) := by
  rw [hr g hg a ha,rg]
  have eq : act τ g (ρ a).val.val = (ρ a).val.val := by ext; simp [act,tg]
  simp [eq,ETP.per,tg]
#print axioms traceCont
#print axioms inertTrace
end
end LiuGlobalTransfer.CentralWeil
