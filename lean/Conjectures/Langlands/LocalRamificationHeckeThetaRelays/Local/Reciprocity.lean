import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Uniformizer
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Norm.Basic

namespace LanglandsBCKit.LocalInterfaces

/-! A finite level of a Lubin–Tate extension, possibly enlarged by an
unramified extension. Only the displacement of one uniformizer is used.
The quotient field and the cover have distinct norm subgroups. -/

noncomputable section
namespace LanglandsBCLocal.Local

variable {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]

theorem kernelOfNormIndex [FiniteDimensional K L] [IsGalois K L]
    (r : Kˣ →* (L ≃ₐ[K] L)) (onto : Function.Surjective r)
    (norm : (Units.map (Algebra.norm K (S := L))).range ≤ r.ker)
    (index : (Units.map (Algebra.norm K (S := L))).range.index = Module.finrank K L) :
    r.ker = (Units.map (Algebra.norm K (S := L))).range := by
  have hr : r.ker.index = Module.finrank K L := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr onto, Subgroup.card_top,
      IsGalois.card_aut_eq_finrank]
  refine le_antisymm (Subgroup.relIndex_eq_one.mp ?_) norm
  apply Nat.eq_of_mul_eq_mul_right (show 0 < r.ker.index by
    rw [hr]
    exact Module.finrank_pos)
  rw [Subgroup.relIndex_mul_index norm, one_mul, index, hr]

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Finite-level arithmetic input. An element of exact depth k moves the
chosen uniformizer by valuation exponent q^k. -/
structure TorsionAction (r : Kˣ →* (E ≃ₐ[K] E)) (x : E) (d : ℕ) : Prop where
  parameter : ValuativeRel.valuation E x = ValuativeRel.uniformizer E
  deep : unitLayer K (d+1) ≤ r.ker
  displacement : ∀ k ≤ d, ∀ u ∈ unitLayer K k, u ∉ unitLayer K (k+1) →
    ValuativeRel.valuation E (r u x - x) =
      ValuativeRel.uniformizer E ^ (residueSize K ^ k)

theorem exactDepth {d : ℕ} {u : Kˣ} (hu : u ∈ unitLayer K 0)
    (h : u ∉ unitLayer K (d+1)) :
    ∃ n ≤ d, u ∈ unitLayer K n ∧ u ∉ unitLayer K (n+1) := by
  induction d with
  | zero => exact ⟨0, le_rfl, hu, h⟩
  | succ d ih =>
    by_cases hm : u ∈ unitLayer K (d+1)
    · exact ⟨_, le_rfl, hm, h⟩
    obtain ⟨n, hn, hp⟩ := ih hm
    exact ⟨n, hn.trans d.le_succ, hp⟩

namespace TorsionAction

variable {r : Kˣ →* (E ≃ₐ[K] E)} {x : E} {d : ℕ} (a : TorsionAction r x d)
include a

theorem detected {u : Kˣ} (hu : u ∈ unitLayer K 0) {k i : ℕ} (hk : k ≤ d)
    (lo : residueSize K ^ k ≤ i) (hi : i < residueSize K ^ (k+1)) :
    ValuativeRel.valuation E (r u x - x) ≤ ValuativeRel.uniformizer E ^ (i+1) ↔
      u ∈ unitLayer K (k+1) := by
  by_cases h : u ∈ unitLayer K (d+1)
  · rw [MonoidHom.mem_ker.mp (a.deep h), AlgEquiv.one_apply, sub_self, map_zero]
    exact iff_of_true zero_le (unitLayerAnti K (Nat.succ_le_succ hk) h)
  obtain ⟨n, hn, hx, hy⟩ := exactDepth hu h
  rw [a.displacement n hn u hx hy, pow_le_pow_iff_right_of_lt_one₀
    ValuativeRel.uniformizer_pos ValuativeRel.uniformizer_lt_one]
  constructor
  · intro j
    have lt : k < n := (pow_lt_pow_iff_right₀ (residueSizeGt K)).mp (lo.trans_lt j)
    exact unitLayerAnti K lt hx
  · intro j
    have lt : k < n := lt_of_not_ge fun e => hy (unitLayerAnti K (Nat.succ_le_succ e) j)
    exact hi.trans_le (pow_le_pow_right₀ (residueSizeGt K).le lt)

theorem inertiaKernel : r.ker ⊓ unitLayer K 0 = unitLayer K (d+1) := by
  refine le_antisymm ?_ (le_inf a.deep (unitLayerAnti K (Nat.zero_le _)))
  intro u hu
  by_contra h
  obtain ⟨n, hn, hx, hy⟩ := exactDepth hu.2 h
  have e := a.displacement n hn u hx hy
  rw [MonoidHom.mem_ker.mp hu.1, AlgEquiv.one_apply, sub_self, map_zero] at e
  exact (pow_ne_zero _ ValuativeRel.uniformizer_ne_zero) e.symm

theorem layerOrder {k : ℕ} (hk : k ≤ d) :
    (residueSize K ^ (k+1) - residueSize K ^ k) *
      Nat.card ((unitLayer K (k+1)).map r) = Nat.card ((unitLayer K 0).map r) := by
  have h : r.ker ⊓ unitLayer K 0 ≤ unitLayer K (k+1) := by
    rw [a.inertiaKernel]
    exact unitLayerAnti K (Nat.succ_le_succ hk)
  have j := unitLayerAnti K (show 0 ≤ k+1 from Nat.zero_le _)
  have e := Subgroup.relIndex_mul_relIndex _ _ _ h j
  rw [← Subgroup.inf_relIndex_right (r.ker ⊓ _) (unitLayer K (k+1)), inf_assoc,
    inf_eq_right.mpr j, Subgroup.inf_relIndex_right, Subgroup.inf_relIndex_right,
    Subgroup.relIndex_ker, Subgroup.relIndex_ker, unitLayerIndex, mul_comm] at e
  exact e

/-- A uniformizer test is needed only for elements already in inertia. -/
theorem lowerImage (P : ℕ → Subgroup (E ≃ₐ[K] E)) (anti : Antitone P)
    (inertia : P 0 = (unitLayer K 0).map r)
    (test : ∀ i, ∀ s ∈ P 0, s ∈ P i ↔
      ValuativeRel.valuation E (s x - x) ≤ ValuativeRel.uniformizer E ^ (i+1))
    {k i : ℕ} (hk : k ≤ d) (lo : residueSize K ^ k ≤ i)
    (hi : i < residueSize K ^ (k+1)) : P i = (unitLayer K (k+1)).map r := by
  ext s
  constructor
  · intro hs
    have mem := anti (Nat.zero_le i) hs
    obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp (inertia ▸ mem : s ∈ (unitLayer K 0).map r)
    exact ⟨u, (a.detected hu hk lo hi).mp ((test _ _ mem).mp hs), rfl⟩
  · rintro ⟨u, hu, rfl⟩
    have hu0 := unitLayerAnti K (Nat.zero_le _) hu
    have mem : r u ∈ P 0 := by rw [inertia]; exact Subgroup.mem_map_of_mem r hu0
    exact (test _ _ mem).mpr ((a.detected hu0 hk lo hi).mpr hu)

end TorsionAction
end LanglandsBCLocal.Local
end

end LanglandsBCKit.LocalInterfaces
