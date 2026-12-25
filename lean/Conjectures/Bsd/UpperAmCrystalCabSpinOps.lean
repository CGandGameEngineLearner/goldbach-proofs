import Mathlib
import Conjectures.Bsd.ClosureUpperAirMidV1

theorem Conjectures.Bsd.UpperAmCrystalCabSpinOps : (Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.AmCrystalCabSpinOps) := by
  refine ⟨?_, ?_⟩
  · intro I G M _ _ frob N w w' h1 hmul hinv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · funext i σ; simp [Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.Cab.hiToLo,
        Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.Cab.loToHi, mul_assoc]
    · funext i σ; simp [Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.Cab.hiToLo,
        Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.Cab.loToHi, mul_assoc]
    · intro i σ; exact h1 i
    · intro hw hw' i σ; exact hmul i _ _ (hw i σ) (hw' i σ)
    · intro hw i σ; exact hinv i _ (hw i σ)
    · intro hw i σ; exact hw i (σ * (frob i)⁻¹)
    · intro hw i σ; exact hw i (σ * frob i)
    · intro A hA i σ; exact hA i σ
    · intro A hA i σ; exact hA i
  · intro J D R _ _ block thread hbt f g ρ v
    have hcast_id : ∀ x : J → D,
        Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.castCord (AddEquiv.refl D) x = x := by
      intro x; funext j; rfl
    have hcast_comp : ∀ x : J → D,
        Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.castCord (g.trans f) x =
        Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.castCord f
          (Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.castCord g x) := by
      intro x; funext j; rfl
    have hblock_twirl : ∀ (h : D ≃+ D) (x : R),
        block (Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.twirlFun block thread h x) =
        Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.castCord h (block x) := by
      intro h x
      simp [Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.twirlFun, map_add, hbt]
    refine ⟨hblock_twirl f ρ, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.twirlFun, hcast_id]
    · dsimp only [Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.twirlFun]
      rw [map_add, hbt, hcast_comp]
      have : block ρ + (Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.castCord g (block ρ) - block ρ) =
          Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.castCord g (block ρ) := by abel
      rw [this, add_assoc, ← map_add]
      congr 2
      abel
    · dsimp only [Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.twirlFun]
      rw [hbt, ← map_add]
      congr 1
      abel
    · intro h0
      simp [Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.twirlFun, h0]
    · dsimp only [Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.twirlFun]
      rw [map_add, hbt]
      have hsub : block ρ + (Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.castCord f (block ρ) - block ρ) =
          Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.castCord f (block ρ) := by abel
      rw [hsub]
      have hsymm : Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.castCord f.symm
          (Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.castCord f (block ρ)) = block ρ := by
        funext j; simp [Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.castCord]
      rw [hsymm, add_assoc, ← map_add]
      have h0 : Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.castCord f (block ρ) - block ρ +
          (block ρ - Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky.castCord f (block ρ)) = 0 := by abel
      rw [h0, map_zero, add_zero]
