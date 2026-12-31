
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.Weil.LocalFactor
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.Weil.Cyclic

/-! Unramified and Steinberg models over any characteristic-zero field.
Inertia may be presented by any finite group acting trivially. -/

noncomputable section
namespace LFInfra.Weil.Regression
open Module Polynomial

variable {I : Type*} [Group I] [Finite I] {k : Type*} [Field k] [CharZero k]
  {q : ℕ} (hq : 1 < q) (θ : MulAut I) (F : Filtration I)

section Unramified
variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (φ : V ≃ₗ[k] V)

/-- Arbitrary unramified geometric Frobenius, with N = 0. -/
def unramified : WD k q θ V where
  size := hq
  ρ := Representation.trivial k I V
  Φ := φ
  N := 0
  nilpotent := ⟨1, pow_one _⟩
  normalize _ _ := rfl
  commute _ _ := rfl
  geometric _ := by simp

theorem unramified_W : (unramified hq θ φ).W = ⊤ :=
  top_unique fun _ _ => ⟨fun _ => rfl, rfl⟩

theorem unramified_conductor : (unramified hq θ φ).conductor F = 0 := by
  rw [WD.conductor_eq, unramified_W, finrank_top]
  change swan F (Representation.trivial k I V) + _ - _ = _
  rw [swan_trivial, zero_add, sub_self]

theorem unramified_P : (unramified hq θ φ).P = φ.toLinearMap.charpoly.reverse :=
  reverse_charpoly_congr (LinearEquiv.ofTop _ (unramified_W hq θ φ)) _ _ (fun _ => rfl)

theorem unramified_line (α : kˣ) :
    (unramified hq θ (LinearEquiv.smulOfUnit (M := k) α)).P = 1 - C (α : k) * X := by
  rw [unramified_P, reverse_charpoly_line]
  change 1 - C ((α : k) * 1) * X = _
  rw [mul_one]
end Unramified

section Steinberg

/-- Jordan block sending (x,y) to (y,0). -/
def jordan (k : Type*) [Field k] : End k (k × k) :=
  (LinearMap.inl k k k).comp (LinearMap.snd k k k)

omit [CharZero k] in
theorem jordan_apply (z : k × k) : jordan k z = (z.2, 0) := rfl

omit [CharZero k] in
theorem jordan_nonzero : jordan k ≠ 0 := by
  intro h
  have he := DFunLike.congr_fun h (0, 1)
  exact one_ne_zero (congrArg Prod.fst he : (1 : k) = 0)

variable (α : kˣ)

/-- The eigenvalue on ker N is α, so the second geometric eigenvalue must be qα. -/
def steinberg : WD k q θ (k × k) where
  size := hq
  ρ := Representation.trivial k I (k × k)
  Φ := (LinearEquiv.smulOfUnit α).prodCongr
    (LinearEquiv.smulOfNeZero k k ((q : k) * α) (mul_ne_zero
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hq))) α.ne_zero))
  N := jordan k
  nilpotent := by
    refine ⟨2, ?_⟩
    rw [pow_two]
    rfl
  normalize _ _ := rfl
  commute _ _ := rfl
  geometric z := by
    have hn : (q : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hq))
    apply Prod.ext
    · change (α : k) * z.2 = (q : k)⁻¹ * ((q : k) * α * z.2)
      rw [mul_assoc, inv_mul_cancel_left₀ hn]
    · change ((q : k) * α) * 0 = (q : k)⁻¹ * 0
      rw [mul_zero, mul_zero]

def steinbergLine : (steinberg hq θ α).W ≃ₗ[k] k where
  toFun x := x.val.1
  invFun x := ⟨(x, 0), fun _ => rfl, rfl⟩
  left_inv x := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    exact (congrArg Prod.fst (show jordan k x.val = 0 from x.property.2)).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem steinberg_dim : finrank k (steinberg hq θ α).W = 1 :=
  (steinbergLine hq θ α).finrank_eq.trans (finrank_self _)

theorem steinberg_conductor : (steinberg hq θ α).conductor F = 1 := by
  rw [WD.conductor_eq, steinberg_dim, finrank_prod, finrank_self]
  change swan F (Representation.trivial k I (k × k)) + _ - _ = _
  rw [swan_trivial]
  norm_num

theorem steinberg_P : (steinberg hq θ α).P = 1 - C (α : k) * X := by
  let f : End k k := (α : k) • (1 : End k k)
  have he : (steinberg hq θ α).P = f.charpoly.reverse :=
    reverse_charpoly_congr (steinbergLine hq θ α) _ _ (fun _ => rfl)
  rw [he, reverse_charpoly_line]
  change 1 - C ((α : k) * 1) * X = _
  rw [mul_one]
end Steinberg

open Counterexample in
theorem abstract_sylow_counterexample :
    IsCyclic C6 ∧ Nat.card C6 = 6 ∧ (∃ S : Sylow 3 C6, chain.level 1 = S.toSubgroup) ∧
    Nat.card (chain.level 1) = 3 ∧ (∀ n, 2 ≤ n → chain.level n = ⊥) ∧
    swan chain χ = 1 / 2 ∧ ¬ ∃ z : ℤ, swan chain χ = z :=
  ⟨inferInstance, card_cyclic 6, first_sylow, card_H, tail, half, not_integral⟩

end LFInfra.Weil.Regression
