import Mathlib
import Conjectures.LanglandsBridges.ProjectiveLiftsAndSelfTwists.Linear
import Conjectures.LanglandsBridges.V4SlAdjointFiniteObstructionLift.Quotient

namespace AL
open PL

set_option maxHeartbeats 400000 in
theorem forwardLift {l n : ℕ} [Fact l.Prime] {k Γ : Type} [NormedField k]
    [NormedAlgebra (Padic l) k]
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ]
    (hn : 0 < n) (a : Γ → (PCMat k n)ˣ) (b : Γ → PCMat k n) (z : Γ → Γ → kˣ)
    (hb : pcCoeff l b) (hd : ∀ g, (b g).det = 1) (ha : ∀ g, pcSame (b g) (a g).val)
    (hz : ∀ g h, b g * b h = (z g h : k) • b (g*h))
    (N : Subgroup Γ) (hnorm : N.Normal) (ho : IsOpen (N : Set Γ))
    (r : Γ →* PCMat k n) (hr : pcCoeff l (fun g => r g))
    (hra : ∀ g, pcSame (r g) (a g).val)
    (m : ℕ) (hm : 0 < m) (hdm : ∀ g, (r g).det ^ m = 1) :
    ∃ (U : Subgroup Γ) (c : Γ → kˣ), U.Normal ∧ IsOpen (U : Set Γ) ∧
      U.FiniteIndex ∧ U ≤ N ∧ (∀ g, ∀ x ∈ U, c (g*x) = c g) ∧
      ∀ g h, z g h * c (g*h) = c g * c h := by
  classical
  let i : Fin n := ⟨0,hn⟩
  choose t ht using fun g => (hra g).trans (ha g).symm
  let d (g : Γ) := (t g : k)
  have hc : Continuous d := by
    have hr' : Continuous (fun g => r g) := continuous_matrix hr.1
    have hb' : Continuous b := continuous_matrix hb.1
    exact ((hr'.matrix_mul hb'.matrix_adjugate).matrix_elem i i).congr
      fun g => pcScan i _ _ (hd g) _ (ht g)
  let T := (Polynomial.nthRootsFinset (n*m) (1 : k) : Set k)
  have hf : T.Finite := Finset.finite_toSet _
  have hT (g : Γ) : d g ∈ T := by
    apply (Polynomial.mem_nthRootsFinset (Nat.mul_pos hn hm) _).mpr
    have h := hdm g
    rw [ht, Matrix.det_smul, Fintype.card_fin, hd, mul_one] at h
    rw [pow_mul]
    exact h
  have hl : IsLocallyConstant t := by
    refine (IsLocallyConstant.iff_exists_open _).mpr fun g => ?_
    refine ⟨d ⁻¹' (T \ {d g})ᶜ, hf.sdiff.isClosed.isOpen_compl.preimage hc, fun h => h.2 rfl, ?_⟩
    intro x hx
    apply Units.ext
    change d x = d g
    exact Classical.byContradiction fun h => hx ⟨hT x,h⟩
  let c (g : Γ) := (t g)⁻¹
  obtain ⟨U,hu,hou,hfu,hle,hcu⟩ := single N hnorm ho c (hl.comp (fun u : kˣ => u⁻¹))
  refine ⟨U,c,hu,hou,hfu,hle,hcu,?_⟩
  intro g h
  have e : r (g*h) = ((t g * t h * z g h : kˣ) : k) • b (g*h) := by
    rw [map_mul, ht g, ht h, smul_mul_assoc, mul_smul_comm, hz, smul_smul, smul_smul,
      Units.val_mul, Units.val_mul, mul_assoc]
  have eq : t (g*h) = t g * t h * z g h :=
    Units.ext ((pcScan i _ _ (hd _) _ (ht (g*h))).symm.trans (pcScan i _ _ (hd _) _ e))
  dsimp only [c]
  rw [eq, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_rev, mul_comm]

end AL
