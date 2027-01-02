import Conjectures.LanglandsBridges.V4UniformRadicalWeightContraction.AlgebraUR
import Conjectures.LanglandsBridges.V4UniformRadicalWeightContraction.LocalUR

open Filter Topology
namespace UniformRad
variable {E : Type} [Field E] {n : ℕ}
  {H : Subgroup (Matrix (Fin n) (Fin n) E)ˣ}

theorem diagPowSame (x : H) (t : Eˣ) (d : Fin n → ℤ)
    (hx : x.val.val = Matrix.diagonal fun i => t.val ^ d i) (m : ℕ) :
    (x^m).val.val = Matrix.diagonal (fun i => (t^m).val ^ d i) := by
  rw [diag_pow x t d hx m]
  simp only [Units.val_pow_eq_pow_val, zpow_mul, zpow_natCast]

theorem away [TopologicalSpace E] [IsTopologicalRing E] (d : Fin n → ℤ) (C W : Set H)
    (hC : IsCompact C) (hW : W ∈ 𝓝 1) (s : Eˣ)
    (hs : Tendsto (fun m : ℕ => s.val ^ m) atTop (𝓝 0))
    (x : H) (hx : x.val.val = Matrix.diagonal fun i => s.val ^ d i) :
    ∃ m : ℕ, ∀ l : ℕ, m ≤ l → ∀ z ∈ C, rad d z → x^l*z*(x^l)⁻¹ ∈ W := by
  obtain ⟨m,hm⟩ := local_contraction d C W hC hW s hs
  refine ⟨m,fun l hl z hz hr => hm (fun i => (l:ℤ)*d i) ?_ _ (diag_pow x s d hx l) z hz hr⟩
  intro i j hij
  rw [← mul_sub]
  exact le_trans (Int.ofNat_le.mpr hl) (le_mul_of_one_le_right (by omega) (by omega))
end UniformRad
