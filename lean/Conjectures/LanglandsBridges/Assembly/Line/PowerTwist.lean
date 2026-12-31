import Conjectures.LanglandsBridges.Assembly.Line.Character

/-!
A split one-dimensional transfer on the projective line.
Both the original character and the Weil-side degree twist are everywhere unramified.
-/
namespace LiuLine
noncomputable section
open scoped Classical
variable (k : Type) [Field k] [Fintype k]
local instance (priority := 2000) : DecidableEq (Place k) := Classical.typeDecidableEq _

set_option maxHeartbeats 1200000 in
theorem power_twist_transfer (χ : Ideles k →* ℂˣ)
    (hp : ∀ y, χ (diagonal k y) = 1)
    (ht : ∀ x : Ideles k, (∀ i, x i ∈ K k i) → χ x = 1)
    (n : ℤ) (b : ℂˣ) :
    ∃ α : Place k → ℂˣ, HasLine (L k) (K k) (order k) (diagonal k).range α ∧
      ∀ i g, α i ^ (order k i g).toAdd =
        χ (RestrictedProduct.mulSingle (K k) i g) ^ n *
        (b ^ deg k i) ^ (order k i g).toAdd := by
  obtain ⟨a,ha,_⟩ := unramified_character_degree k χ hp ht
  refine ⟨fun i => (a ^ n * b) ^ deg k i,degree_reciprocity k (a ^ n * b),?_⟩
  intro i g
  dsimp only
  rw [ha i g, mul_pow, mul_zpow, ← zpow_natCast (a ^ n), ← zpow_natCast a,
    ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
  congr 2
  ring

end
end LiuLine
