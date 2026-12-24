import Conjectures.Goldbach.BsdClosurePlaceUnramLeInvP
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Place_Frobenius
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_ShaFiniteness_Pad_Transport
namespace DOT1.InertiaLocalLift
open NumberField
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.ShaFiniteness
theorem finite_inertia_local_lift {K : Amb} [NumberField K] {p : Nat.Primes}
    (e : Pad p) (σ : Gal(K/ℚ)) (hσ : IsInertia (padRes K e) σ) :
    ∃ g : AutC, Fixes g (padQ e) ∧
      (∀ x : K, g x = (σ x : ℂ)) ∧ (∀ z : ℂ, ‖e (g z)‖ = ‖e z‖) := by
  let v : FinEmb K p := padRes K e
  let w : FinEmb K p := v.comp σ
  have hAbs : Conjectures.Bsd.SeedPlace.padAV w = Conjectures.Bsd.SeedPlace.padAV v := by
    apply Conjectures.Bsd.SeedPlace.padCongr_norm (n := 1) one_ne_zero
    intro x
    change ‖v (σ (x : K)) - v (x : K) ^ 1‖ < 1
    rw [pow_one]
    exact hσ (x : K) (Conjectures.Bsd.SeedPlace.finEmb_norm_le_one v x)
  have hnorm (x : K) : ‖v x‖ = ‖w x‖ := (DFunLike.congr_fun hAbs x).symm
  obtain ⟨f,hf,hfw⟩ := cp_transport v w hnorm
  let e' : Pad p := e.trans f
  have hn (z : ℂ) : ‖e' z‖ = ‖e z‖ := hf.norm_map_of_map_zero (map_zero f) _
  have hfix : Fixes (e'.trans e.symm) (padQ e) := by
    rw [← padQ_eq hn]
    exact Pad.fixes_of_norm_eq hn
  refine ⟨e'.trans e.symm, hfix, ?_, ?_⟩
  · intro x
    apply e.injective
    change e (e.symm (f (e x))) = e ((σ x : K) : ℂ)
    rw [e.apply_symm_apply]
    exact hfw x
  · intro z
    change ‖e (e.symm (e' z))‖ = ‖e z‖
    rw [e.apply_symm_apply]
    exact hn z
end DOT1.InertiaLocalLift
