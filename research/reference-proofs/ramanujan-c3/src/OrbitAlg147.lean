import Stable147
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

def orbitAlgebra (L : Subgroup (GLPoints m ℂ)) : Subalgebra ℂ (Square m) where
  carrier := {X | CompactOrbit L X}
  zero_mem' := ⟨{0},isCompact_singleton,by intro g _;simp⟩
  one_mem' := ⟨{1},isCompact_singleton,by intro g _;simp⟩
  algebraMap_mem' c := by
    refine ⟨{algebraMap ℂ (Square m) c},isCompact_singleton,fun g _ => ?_⟩
    rw [← Algebra.commutes,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]
    rfl
  add_mem' := by
    rintro x y ⟨K,hk,hx⟩ ⟨M,hm,hy⟩
    refine ⟨_,(hk.prod hm).image (continuous_fst.add continuous_snd),fun g hg => ?_⟩
    rw [Matrix.mul_add,Matrix.add_mul]
    exact ⟨(g.val*x*(g⁻¹).val,g.val*y*(g⁻¹).val),⟨hx g hg,hy g hg⟩,rfl⟩
  mul_mem' := by
    rintro x y ⟨K,hk,hx⟩ ⟨M,hm,hy⟩
    refine ⟨_,(hk.prod hm).image (continuous_fst.mul continuous_snd),fun g hg => ?_⟩
    refine ⟨(g.val*x*(g⁻¹).val,g.val*y*(g⁻¹).val),⟨hx g hg,hy g hg⟩,?_⟩
    change g.val*x*(g⁻¹).val * (g.val*y*(g⁻¹).val) = _
    simp only [Matrix.mul_assoc,Units.inv_mul_cancel_left]

theorem compact_comm {Y : Square m} (h : ∀ g ∈ L, Commute Y g.val) : CompactOrbit L Y := by
  refine ⟨{Y},isCompact_singleton,fun g hg => ?_⟩
  rw [← (h g hg).eq,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]
  rfl

#print axioms compact_comm


variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)


theorem central_part (D : BasedDual G B r) (X : Square m) (hx : X ∈ lieSpace (neutral B)) :
    ∃ A ∈ rootAlgebra D, ∀ Y ∈ rootAlgebra D, Commute (X-A) Y := by
  obtain ⟨R,hR,hf,hk⟩ := split_directions D _ (stable_root_algebra D)
  have hz : X - R X ∈ LinearMap.ker R := by
    rw [LinearMap.mem_ker,map_sub,hf _ (hR X),sub_self]
  refine ⟨R X,hR X,?_⟩
  intro Y hY
  induction hY using Algebra.adjoin_induction with
  | mem Y hy =>
    have hA : Y ∈ rootAlgebra D := Algebra.subset_adjoin hy
    have hl : Y ∈ lieSpace (neutral B) := by
      obtain ⟨a,u,_,hu,rfl⟩ := hy
      exact hu.elim rootLie rootLie
    have e := LinearMap.mem_ker.mp (hk.commutator hz hl)
    have hm : (X-R X)*Y - Y*(X-R X) ∈ rootAlgebra D := by
      have ht := (stable_root_algebra D).commutator hA hx
      have hr : R X * Y - Y * R X ∈ rootAlgebra D :=
        (rootAlgebra D).sub_mem ((rootAlgebra D).mul_mem (hR X) hA) ((rootAlgebra D).mul_mem hA (hR X))
      have eq : (X-R X)*Y - Y*(X-R X) = -(Y*X-X*Y) - (R X * Y - Y * R X) := by
        rw [Matrix.sub_mul,Matrix.mul_sub];abel
      rw [eq]
      exact (rootAlgebra D).sub_mem ((rootAlgebra D).neg_mem ht) hr
    rw [hf _ hm] at e
    exact sub_eq_zero.mp e
  | algebraMap c => exact (Algebra.commutes c _).symm
  | add _ _ _ _ h k => exact h.add_right k
  | mul _ _ _ _ h k => exact h.mul_right k

#print axioms central_part
