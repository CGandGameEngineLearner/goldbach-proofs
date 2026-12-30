import Torsion135
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

theorem rank_one_not_unipotent (φ : RankOne →* GLPoints m ℂ)
    (hu : RootMap T (neutral B) b u) (hv : RootMap T (neutral B) (-b) v)
    (he : ∀ z, φ (elementary z) = u z) (hf : ∀ z, φ (negative z) = v z)
    (L : Subgroup (GLPoints m ℂ)) (hl : AllUnipotent L) (hr : φ.range ≤ L) : False := by
  let g := φ reflection
  have hg : g ∈ L := hr ⟨_,rfl⟩
  have h4 : (g^2)^2 = 1 := by
    rw [← pow_mul]
    change φ reflection ^ 4 = 1
    rw [← map_pow,reflection_four,map_one]
  have h2 : g^2 = 1 := Units.ext (involution_unipotent _ (hl _ (L.pow_mem hg 2))
    (by rw [← Units.val_pow_eq_pow_val,h4]; rfl))
  have h1 : g = 1 := Units.ext (involution_unipotent _ (hl _ hg)
    (by rw [← Units.val_pow_eq_pow_val,h2]; rfl))
  apply hu.1
  funext i
  have a := pair_inverts φ he hf hu hv (Pi.mulSingle i rotation) (Pi.mulSingle i rotation)
    (by change g * _ * g⁻¹ = _;rw [h1,one_mul,inv_one,mul_one])
  have e : rotation ^ b i = (rotation ^ b i)⁻¹ := by
    simpa [wtEval,Pi.mulSingle_apply] using a
  have h : b i = -(b i) := rotation_injective (by dsimp; rw [zpow_neg];exact e)
  change b i = 0
  omega

#print axioms rank_one_not_unipotent
