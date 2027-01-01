import Conjectures.LanglandsBridges.Assembly.HopfOccurrence
import Conjectures.LanglandsBridges.WeilDensityAllElementComparison.Extension
import Conjectures.LanglandsBridges.WeilGeometricNormalizationPurity.Extension

namespace LiuCuspLink
open WeilDensityComparison WeilNormalization
variable {Δ k Y : Type} [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ]
    [T2Space Δ] [CompactSpace Δ] [TotallyDisconnectedSpace Δ]
    [NontriviallyNormedField k]

/-- Arithmetic data common to all unit characters. The chosen Frobenius lifts
have positive degree; this fixes the sign used in the boundary test. -/
structure DegreeChart (F : Y → Δ) (deg : Y → ℕ) where
  W : Subgroup Δ
  d : W →* Multiplicative ℤ
  z : W
  one : (d z).toAdd = 1
  dense : Dense (W : Set Δ)
  closed : IsClosed (W.subtype '' (d.ker : Set W))
  congruences : ∀ m : ℕ, 0 < m → ∃ U : Set Δ, IsOpen U ∧ 1 ∈ U ∧
    ∀ w : W, (w : Δ) ∈ U → (m : ℤ) ∣ (d w).toAdd
  frob : ∀ y, ∃ w : W, w.val = F y ∧ (d w).toAdd = (deg y : ℤ)

variable {F : Y → Δ} {deg : Y → ℕ}
theorem DegreeChart.unitCharacter (ch : DegreeChart F deg) (l : ℕ) [Fact l.Prime]
    [NormedAlgebra (Padic l) k] [Algebra.IsAlgebraic (Padic l) k]
    (x : kˣ) (hx : ‖(x : k)‖ = 1) :
    ∃ ψ : Δ →* kˣ, Continuous (fun g => (ψ g : k)) ∧ ∀ y, ψ (F y) = x ^ deg y := by
  let σ : ch.W →* kˣ := {
    toFun w := x ^ (ch.d w).toAdd
    map_one' := by simp
    map_mul' := by intro a b; rw [map_mul]; exact zpow_add x (ch.d a).toAdd (ch.d b).toAdd }
  have hker : IsClosed {g : Δ | ∃ w : ch.W, (ch.d w).toAdd = 0 ∧ w.val = g} := ch.closed
  have hc : ContinuousOn σ {w : ch.W | (ch.d w).toAdd = 0} := by
    apply (continuousOn_const (c := (1 : kˣ))).congr
    intro w hw
    change (ch.d w).toAdd = 0 at hw
    change x ^ (ch.d w).toAdd = 1
    rw [hw,zpow_zero]
  have : IsUltrametricDist k := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (ultra l k)
  have : TotallyDisconnectedSpace kˣ := by
    refine ⟨fun s _ hs a ha b hb => Units.ext ?_⟩
    exact (hs.image _ Units.continuous_val.continuousOn).subsingleton ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
  obtain ⟨K,hK,bound⟩ := unit_powers_compact (l := l) (x : k) hx
  have compact : IsCompact (closure (Set.range σ)) := by
    have cp : IsCompact (Units.embedProduct k ⁻¹' (K ×ˢ (MulOpposite.op '' K))) :=
      Units.isClosedEmbedding_embedProduct.isCompact_preimage (hK.prod (hK.image MulOpposite.continuous_op))
    refine cp.of_isClosed_subset isClosed_closure (closure_minimal ?_ cp.isClosed)
    rintro _ ⟨w,rfl⟩
    have mem (v : ch.W) : (σ v : k) ∈ K := by
      change ((x ^ (ch.d v).toAdd : kˣ) : k) ∈ K
      rw [Units.val_zpow_eq_zpow_val]
      exact bound _
    exact ⟨mem w,_,mem w⁻¹,by simp⟩
  obtain ⟨ψ,hψ,eq⟩ := extend_compact ch.W ch.z (fun w => (ch.d w).toAdd) σ ch.dense
    (fun a b => by rw [map_mul]; rfl) ch.one hker ch.congruences hc compact
  refine ⟨ψ,Units.continuous_val.comp hψ,?_⟩
  intro y
  obtain ⟨w,hw,hd⟩ := ch.frob y
  rw [← hw,eq]
  change x ^ (ch.d w).toAdd = _
  rw [hd,zpow_natCast]

#print axioms DegreeChart.unitCharacter
end LiuCuspLink
