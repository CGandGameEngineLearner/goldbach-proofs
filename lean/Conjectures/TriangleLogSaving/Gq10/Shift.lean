import Conjectures.TriangleLogSaving.Gq10.Sample
import Conjectures.TriangleLogSaving.Gq10.Average
import Conjectures.TriangleLogSaving.Gq10.Seed

open Finset Filter EngineD
open scoped Classical

namespace DenseQ

private lemma nonemp (I : Type) [Fintype I] (T M : ℕ) (ht : 1 ≤ T) :
    (grid I T M).Nonempty :=
  ⟨fun _ => 0, inGrid.mpr fun _ => ⟨ht,dvd_zero _⟩⟩

private lemma liftBound {I : Type} (F : Finset I) (P Q : I → Prop)
    (hp : ∀ i, i ∈ F → P i) (hq : ∀ i, P i → Q i) : ∀ i ∈ F, Q i :=
  fun i hi => hq i (hp i hi)

private lemma shiftBound (T : ℕ) (z : Var → ℕ)
    (hz : ∀ i : Fin 12, |sample 0 z i - (0 : V) i| ≤ 750*(T:ℤ) ∧
      (wheel:ℤ) ∣ sample 0 z i - (0 : V) i) :
    |H (sample 0 z) + S (sample 0 z)| ≤ 1500*(T:ℤ) ∧
      (H (sample 0 z) + S (sample 0 z)) % 2 = 0 := by
  have h₀ := hz 0
  have h₁ := hz 1
  simp only [Pi.zero_apply, sub_zero] at h₀ h₁
  have hw : (2:ℤ) ∣ (wheel:ℤ) := by
    exact_mod_cast dvd_prod_of_mem (fun p : ℕ => p)
      (show 2 ∈ (300:ℕ).primesLE from Nat.mem_primesLE.mpr ⟨by decide, by decide⟩)
  refine ⟨(abs_add_le _ _).trans ?_, Int.emod_eq_zero_of_dvd (hw.trans (dvd_add h₀.2 h₁.2))⟩
  unfold H S
  linarith [h₀.1,h₁.1]

private lemma shiftEq (base : V) (z : Var → ℕ) :
    H base + S base + (H (sample 0 z) + S (sample 0 z)) =
      H (sample base z) + S (sample base z) := by
  simp only [H,S,sample,Pi.zero_apply,zero_add]
  ring

private lemma shiftSubset (F : Finset (Var → ℕ)) (base : V) (good : ℕ → Prop) :
    (F.filter fun z => ¬ good (H base + S base + (H (sample 0 z) + S (sample 0 z))).toNat) ⊆
      F.filter (onTarget base (fun n => ¬ good n)) := by
  intro z hz
  obtain ⟨hz,hg⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨hz,?_⟩
  rw [shiftEq] at hg
  exact hg

theorem averaged (good : ℕ → Prop) (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ T : ℕ in atTop,
    ∀ base : V, ValidBase T base →
      (((grid Var T wheel).filter (onTarget base (fun n => ¬ good n))).card:ℝ) ≤
        δ * (grid Var T wheel).card) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → 1024 ≤ X →
      let S := (Finset.Ico X (2*X)).filter Even
      ((@Finset.filter ℕ (fun n => ¬ good n) (fun _ => Classical.propDecidable _) S).card:ℝ) ≤ ε*S.card := by
  refine average (fun T => grid Var T wheel) (fun _ z => H (sample 0 z) + S (sample 0 z))
    ?_ ?_ good ?_
  · filter_upwards [eventually_ge_atTop 1] with T ht
    exact nonemp Var T wheel ht
  · refine Eventually.of_forall fun T => liftBound (grid Var T wheel) _ _ ?_ (shiftBound T)
    exact fun z => @bounds T wheel 0 z
  · intro δ hδ
    filter_upwards [h δ hδ, eventually_ge_atTop wheel] with T ht hw
    intro b hb hn
    obtain ⟨base,hv,rfl⟩ := seed hw b hb hn
    apply le_trans _ (ht base hv)
    apply Nat.cast_le.mpr
    exact card_le_card (shiftSubset (grid Var T wheel) base good)

end DenseQ
