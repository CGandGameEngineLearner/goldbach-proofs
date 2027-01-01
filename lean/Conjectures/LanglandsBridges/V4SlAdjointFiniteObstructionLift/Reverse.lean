import Mathlib
import Conjectures.LanglandsBridges.ProjectiveLiftsAndSelfTwists.Linear

open PL
namespace AL

theorem reverseLift {l n : ℕ} [Fact l.Prime] {k Γ : Type} [NormedField k]
    [NormedAlgebra (Padic l) k] [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k]
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    [T2Space Γ] [TotallyDisconnectedSpace Γ]
    (a : Γ → (PCMat k n)ˣ) (b : Γ → PCMat k n) (z : Γ → Γ → kˣ)
    (hb : pcCoeff l b) (hd : ∀ g, (b g).det = 1) (ha : ∀ g, pcSame (b g) (a g).val)
    (hz : ∀ g h, b g * b h = (z g h : k) • b (g*h))
    (U : Subgroup Γ) (c : Γ → kˣ) (ho : IsOpen (U : Set Γ))
    (hc : ∀ g, ∀ x ∈ U, c (g*x) = c g)
    (he : ∀ g h, z g h * c (g*h) = c g * c h) :
    ∃ r : Γ →* PCMat k n, pcCoeff l (fun g => r g) ∧ (∀ g, pcSame (r g) (a g).val) ∧
      ∃ m : ℕ, 0 < m ∧ ∀ g, (r g).det ^ m = 1 := by
  let B := fun g => (c g)⁻¹
  have hl : IsLocallyConstant c := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    have h := ho.preimage (show Continuous (fun x : Γ => g⁻¹ * x) by fun_prop)
    filter_upwards [h.mem_nhds (show g⁻¹ * g ∈ U by simp)] with x hx
    simpa using hc g (g⁻¹ * x) hx
  have hB : IsLocallyConstant B := hl.comp (fun t => t⁻¹)
  have hcor (g h : Γ) : B (g*h) = B g * B h * z g h := by
    dsimp only [B]
    rw [← mul_inv, ← he, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  let f := fun g => (B g : k) • b g
  have hmul (g h : Γ) : f (g*h) = f g * f h := by
    dsimp only [f]
    rw [hcor, smul_mul_assoc, mul_smul_comm, hz, smul_smul, smul_smul,
      Units.val_mul, Units.val_mul, mul_assoc]
  have hdet (g : Γ) : (f g).det = (B g : k) ^ n := by
    dsimp only [f]
    rw [Matrix.det_smul, Fintype.card_fin, hd, mul_one]
  have hone : f 1 = 1 := by
    have hu : IsUnit (f 1) :=
      (f 1).isUnit_iff_isUnit_det.mpr (by rw [hdet]; exact (B 1).isUnit.pow n)
    apply hu.mul_right_inj.mp
    rw [← hmul, one_mul, mul_one]
  let r : Γ →* PCMat k n := ⟨⟨f, hone⟩, hmul⟩
  exact ⟨r, hb.lc_smul B hB, fun g => pcSame.trans ⟨B g, rfl⟩ (ha g),
    pcDetTorsion r B hB hdet⟩

end AL
