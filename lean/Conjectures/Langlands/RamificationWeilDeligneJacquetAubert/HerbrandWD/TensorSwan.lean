
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-! A finite list of weighted levels, prolonged by the trivial subgroup.
The jump is the first index with full fixed space. -/

noncomputable section
namespace LFInfra.HerbrandWD
namespace Swan

open Module
open scoped TensorProduct

structure Steps (G : Type*) [Group G] where
  length : ℕ
  level : ℕ → Subgroup G
  anti : Antitone level
  normal : ∀ i, (level i).Normal
  tail : ∀ i, length ≤ i → level i = ⊥
  weight : ℕ → ℚ
  pos : ∀ i, 0 < weight i

variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (ρ : Representation K G V) (σ : Representation K G W)

def fixed (H : Subgroup G) : Submodule K V := Representation.invariants (ρ.comp H.subtype)

theorem mem_fixed {H : Subgroup G} {x : V} :
    x ∈ fixed ρ H ↔ ∀ g ∈ H, ρ g x = x := by
  constructor
  · exact fun h g hg => h ⟨g, hg⟩
  · exact fun h g => h g g.property

theorem fixed_anti : Antitone (fixed ρ) := by
  intro H L h x hx
  exact (mem_fixed ρ).mpr fun g hg => (mem_fixed ρ).mp hx g (h hg)

theorem full_iff (H : Subgroup G) :
    fixed ρ H = ⊤ ↔ ∀ g ∈ H, ∀ v, ρ g v = v := by
  constructor
  · intro h g hg v
    exact (mem_fixed ρ).mp (by rw [h]; exact Submodule.mem_top) g hg
  · intro h
    exact top_unique fun x _ => (mem_fixed ρ).mpr fun g hg => h g hg x

theorem full_bot : fixed ρ ⊥ = ⊤ := by
  rw [full_iff]
  simp

theorem tensor_full {H : Subgroup G} (hρ : fixed ρ H = ⊤) (hσ : fixed σ H = ⊤) :
    fixed (ρ.tprod σ) H = ⊤ := by
  rw [full_iff]
  intro g hg z
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [Representation.tprod_apply, TensorProduct.map_tmul,
      (full_iff ρ H).mp hρ g hg, (full_iff σ H).mp hσ g hg]
  | add x y hx hy => rw [map_add, hx, hy]

private theorem orbit_sum {H : Subgroup G} [Fintype H] (hσ : fixed σ H = ⊥) (w : W) :
    ∑ g : H, σ g w = 0 := by
  have h : ∑ g : H, σ g w ∈ fixed σ H := by
    intro g
    change σ g (∑ k : H, σ k w) = _
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun k => by
      change σ g (σ k w) = σ (g.val * k.val) w
      rw [map_mul, mul_apply_eq_comp]
  rwa [hσ, Submodule.mem_bot] at h

theorem tensor_vanish [Finite G] [CharZero K] {H : Subgroup G}
    (hρ : fixed ρ H = ⊤) (hσ : fixed σ H = ⊥) : fixed (ρ.tprod σ) H = ⊥ := by
  let := Fintype.ofFinite H
  have hz (z : V ⊗[K] W) : ∑ g : H, ρ.tprod σ g z = 0 := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [Representation.tprod_apply, TensorProduct.map_tmul,
        (full_iff ρ H).mp hρ _ (Subtype.property _)]
      rw [← TensorProduct.tmul_sum, orbit_sum σ hσ, TensorProduct.tmul_zero]
    | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy, add_zero]
  apply bot_unique
  intro z h
  have hfix (g : H) : ρ.tprod σ g z = z := h g
  have e := hz z
  simp only [hfix, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K] at e
  rw [Submodule.mem_bot]
  exact ((smul_eq_zero.mp e).resolve_left
    (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))

variable (S : Steps G)

def Single (a : ℕ) : Prop :=
  (∀ i, i < a → fixed ρ (S.level i) = ⊥) ∧ (∀ i, a ≤ i → fixed ρ (S.level i) = ⊤)

/-- At a shallow level both factors may move. Pass to the deeper level
max(i,a) before averaging, then use antitonicity of fixed spaces. -/
theorem distinct [Finite G] [CharZero K] {a b : ℕ} (ha : Single ρ S a)
    (hb : Single σ S b) (hab : a < b) : Single (ρ.tprod σ) S (max a b) := by
  rw [max_eq_right hab.le]
  constructor
  · intro i hi
    apply bot_unique
    refine (fixed_anti _ (S.anti (le_max_left i a))).trans ?_
    exact le_of_eq (tensor_vanish ρ σ (ha.2 _ (le_max_right i a)) (hb.1 _ (max_lt hi hab)))
  · exact fun i hi => tensor_full ρ σ (ha.2 i (hab.le.trans hi)) (hb.2 i hi)

def sw : ℚ :=
  ∑ i ∈ Finset.range S.length,
    S.weight i * ((finrank K V : ℚ) - finrank K (fixed ρ (S.level i)))

theorem sw_single {a : ℕ} (ha : Single ρ S a) :
    sw ρ S = (∑ i ∈ Finset.range S.length, if i < a then S.weight i else 0) * finrank K V := by
  unfold sw
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i < a
  · rw [ha.1 _ h, finrank_bot]
    simp [h]
  · rw [ha.2 _ (le_of_not_gt h), finrank_top]
    simp [h]

theorem sw_full (h : ∀ i, fixed ρ (S.level i) = ⊤) : sw ρ S = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [h i, finrank_top, sub_self, mul_zero]

theorem distinct_swan [Finite G] [CharZero K] [FiniteDimensional K V] [FiniteDimensional K W]
    {a b : ℕ} (ha : Single ρ S a) (hb : Single σ S b) (hab : a < b) :
    sw (ρ.tprod σ) S = sw σ S * finrank K V := by
  have h := distinct ρ σ S ha hb hab
  rw [max_eq_right hab.le] at h
  rw [sw_single _ _ h, sw_single _ _ hb, finrank_tensorProduct, Nat.cast_mul]
  ring

end Swan
end LFInfra.HerbrandWD
