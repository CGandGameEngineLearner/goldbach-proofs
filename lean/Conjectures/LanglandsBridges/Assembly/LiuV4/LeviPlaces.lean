import Conjectures.LanglandsBridges.Assembly.LiuV4.LeviMove
namespace LiuGlobalTransfer.Levi
open PinEquivariant LiuGlobalTransfer.Dual LB4 Filter Topology
set_option maxHeartbeats 4000000
variable {k Γ : Type} [Field k] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {n : ℕ}
  {G H : Subgroup (Dual.M k n)ˣ}
  {τ : Γ →* Equiv.Perm (Fin n)} {ρ : Γ → G} {ψ : Γ → H} {W : Set Γ}
  {a : (Dual.M k n)ˣ}

theorem geom [TopologicalSpace k] [IsTopologicalRing k]
    (move : Moves W τ ρ ψ a) (op : IsOpen (τ.ker : Set Γ))
    (U : Set Γ) (sub : U ⊆ W) (hc : Geom U ρ) : Geom U ψ := by
  have cv : ContinuousOn (fun g => (ρ g).val.val) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_matrix fun i j => continuousOn_iff_continuous_domRestrict.mp (hc i j)
  have ca : Continuous (fun g => act (τ g) a.inv) := by
    rw [continuous_iff_continuousAt]
    intro g
    have ev : ∀ᶠ y in 𝓝 g, τ y = τ g := by
      have p := op.preimage (continuous_const.mul continuous_id : Continuous fun y : Γ => g⁻¹*y)
      filter_upwards [p.mem_nhds (x := g) (by simp)] with y hy
      change τ (g⁻¹*y) = 1 at hy
      symm; simpa only [map_mul,map_inv,inv_mul_eq_one] using hy
    exact continuousAt_const.congr (ev.mono fun y h => congrArg (fun s => act s a.inv) h.symm)
  have cp : ContinuousOn (fun g => (ψ g).val.val) U :=
    ((continuousOn_const (c := a.val) |>.mul cv).mul ca.continuousOn).congr
      (fun g hg => move g (sub hg))
  intro i j
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuousOn_iff_continuous_domRestrict.mp cp).matrix_elem i j

theorem good (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    {σ τ : Aut F →* Equiv.Perm (Fin n)} {ρ : Aut F → G} {ψ : Aut F → H}
    (move : Moves (Weil p F) τ ρ ψ a)
    (key : ∀ g, σ g = 1 ↔ τ g = 1) (V : Place F → ValuationSubring (AlgebraicClosure F)) :
    {v : Place F | ∀ g ∈ (V v).inertiaSubgroup F, σ g.val = 1 ∧ ψ g.val = 1} =
    {v : Place F | ∀ g ∈ (V v).inertiaSubgroup F, σ g.val = 1 ∧ ρ g.val = 1} := by
  ext v
  exact forall_congr' fun g => forall_congr' fun hg => and_congr_right fun h =>
    one move g.val (geometric_in_weil (inertia_geometric p (V v) g hg)) ((key _).mp h)
#print axioms geom
#print axioms good
end LiuGlobalTransfer.Levi
