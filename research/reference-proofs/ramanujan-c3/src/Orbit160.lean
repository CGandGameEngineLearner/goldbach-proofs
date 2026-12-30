import Weyl160
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]

variable [Group W]
namespace WeylAction
variable (A : WeylAction r W)

def test (s : SatTorus r) (f : Dual ℂ (SpaceVec r)) (x : SatTorus r) : ℂ :=
  ∏ w, f (coords (A.act w x) - coords s)

theorem test_inv (s x : SatTorus r) (f : Dual ℂ (SpaceVec r)) (w : W) :
    A.test s f (A.act w x) = A.test s f x := by
  unfold test
  simp only [← A.mul]
  exact Equiv.prod_comp (Equiv.mulRight w) (fun u => f (coords (A.act u x) - coords s))

theorem test_zero (s : SatTorus r) (f : Dual ℂ (SpaceVec r)) : A.test s f s = 0 := by
  unfold test
  exact Finset.prod_eq_zero (Finset.mem_univ (1 : W)) (by rw [A.one,sub_self,map_zero])

def Good (V : Set (SatTorus r)) (x : SatTorus r) :=
  ∃ w, A.act w x ∈ V ∧ A.Regular (A.act w x) ∧ ∀ i, ‖(A.act w x i : ℂ)‖ = 1

theorem radius {s : SatTorus r} (hr : A.Regular s) (hu : dualStar s = s)
    {V : Set (SatTorus r)} (hv : V ∈ 𝓝 s) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, ‖coords x - coords s‖ < ε → A.Stable x →
      x ∈ V ∧ A.Regular x ∧ ∀ i, ‖(x i : ℂ)‖ = 1 := by
  have h := inter_mem hv (A.near hr hu)
  rw [coords_embedding.nhds_eq_comap] at h
  obtain ⟨U,hU,he⟩ := Filter.mem_comap.mp h
  obtain ⟨ε,hp,hb⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨ε,hp,?_⟩
  intro x hx hs
  have h₀ := he (show x ∈ coords ⁻¹' U from hb (by rw [Metric.mem_ball,dist_eq_norm];exact hx))
  obtain ⟨h₁,h₂⟩ := h₀.2 hs
  exact ⟨h₀.1,h₁,(unitary_iff x).mp h₂⟩

#print axioms radius
#print axioms test_inv
#print axioms test_zero
