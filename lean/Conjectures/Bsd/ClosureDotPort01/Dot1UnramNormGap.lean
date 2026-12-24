import Conjectures.Bsd.ClosureDotPort01.Dot1TameCyclotomicCover
import Conjectures.Bsd.ClosureDotPort01.Dot1UnramifiedLocalBound
import Conjectures.Bsd.ClosureShaMemIffFixed

/- [NEED-PC1] Direct good-prime receiver, bypassing surjectivity of absolute inertia
   restriction. Uses accepted finite uniformizer and actual cyclotomic cover. -/
noncomputable section
namespace DOT1.UnramNormGap
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness NumberField
theorem unram_of_norm_gap (K : Amb) [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (e : Pad p)
    (hgap : ∀ x : K, ‖e x‖ < 1 → ‖e x‖ ≤ (p.val : ℝ)⁻¹) : Unram K p := by
  let v := padRes K e
  obtain ⟨x,hx⟩ := Conjectures.Bsd.SeedPlace.exists_uniform_int v
  have hpos : 0 < Conjectures.Bsd.SeedPlace.padRadius K p := Conjectures.Bsd.SeedPlace.padRadius_pos
  have hlt : Conjectures.Bsd.SeedPlace.padRadius K p < 1 := Conjectures.Bsd.SeedPlace.padRadius_lt
  have hb := hgap (x : K) (hx.trans_lt hlt)
  change ‖v (x : K)‖ ≤ (p.val : ℝ)⁻¹ at hb
  rw [hx] at hb
  have hpow := (Conjectures.Bsd.SeedPlace.padRadius_pow (K := K) (p := p)).trans (Conjectures.Bsd.SeedPlace.cp_norm_p p)
  have hE : Conjectures.Bsd.SeedPlace.padE K p ≤ 1 :=
    (pow_right_strictAnti₀ hpos hlt).le_iff_ge.mp (by simpa only [pow_one,hpow] using hb)
  exact Conjectures.Bsd.SeedPlace.unram_iff_padE.mpr
    (hE.antisymm (Conjectures.Bsd.SeedPlace.padE_pos (K := K) (p := p)))

theorem unram_of_tame_fixed (K : Amb) [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (e : Pad p)
    (hfix : ∀ g : AutC,
      Fixes g (padQ e ⊔ IntermediateField.adjoin ℚ (DOT1.TameCyclotomicCover.tameRoots p)) →
      Fixes g K) : Unram K p := by
  apply unram_of_norm_gap K e
  intro x hx
  have hm : (x : ℂ) ∈ padQ e ⊔ IntermediateField.adjoin ℚ (DOT1.TameCyclotomicCover.tameRoots p) :=
    Conjectures.Bsd.ClosureShaMemIffFixed.mpr (fun g hg => hfix g hg x x.property)
  obtain ⟨F,hF,hG,hU,hxF⟩ := DOT1.TameCyclotomicCover.exists_unramified_cyclotomic_cover e hm
  letI : NumberField F := hF
  letI : IsGalois ℚ F := hG
  exact DOT1.UnramifiedLocalBound.local_unram_bound F e hU hxF hx
end DOT1.UnramNormGap
