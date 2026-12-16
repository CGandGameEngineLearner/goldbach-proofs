module

public import EHP.CenteredWeightReduction
public import EHP.ThreeAtomRootEnergy

@[expose] public section
noncomputable section

open Finset
open scoped ENNReal

namespace EHP

private theorem first_moment_off_origin {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ)
    (hw : ∀ i, 0≤w i) (hc : ∑ i, w i • ξ i=0) (hξ : ∀ i, 0<w i → ξ i≠0) :
    ENNReal.ofReal (Real.sqrt 3/2*equalPairConstant*(∑ i, w i*‖ξ i‖)) ≤ weightedRootEnergy ξ w := by
  classical
  let C := Real.sqrt 3/2*equalPairConstant
  have hC : 0≤C := mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) equalPairConstant_nonneg
  suffices h : ∀ k (v : Fin m → ℝ), (∀ i, 0≤v i) → (∑ i, v i • ξ i)=0 →
      (∀ i, 0<v i → ξ i≠0) → (univ.filter (fun i => 0<v i)).card=k →
      ENNReal.ofReal (C*(∑ i, v i*‖ξ i‖))≤weightedRootEnergy ξ v from
    h _ w hw hc hξ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro v hv hcenter hnz hk
    by_cases hp : ∃ i, 0<v i
    · obtain ⟨f,a,b,hf,ha,hab,hb,hbc,hsplit,hfewer⟩ :=
        exists_centered_weight_reduction ξ v hv hp hcenter
      have hnon (i) : 0 ≤ indexWeights f a i := Finset.sum_nonneg (fun j _ => by
        split_ifs <;> first | exact (ha j).le | exact le_rfl)
      have hbnz (i) (hi : 0<b i) : ξ i≠0 := hnz i (by
        rw [←hsplit i]
        exact add_pos_of_nonneg_of_pos (hnon i) hi)
      have hrest := ih _ (hfewer.trans_eq hk) b hb hbc hbnz rfl
      have hpiece := three_atom_centered_first_moment (ξ ∘ f) a ha
        (fun j => hnz _ (hf j)) hab
      rw [←weightedRootEnergy_indexWeights] at hpiece
      have hadd := weightedRootEnergy_add ξ (indexWeights f a) b hnon hb
      simp only [hsplit] at hadd
      have hm : (∑ i, v i*‖ξ i‖) = (∑ j, a j*‖ξ (f j)‖)+(∑ i, b i*‖ξ i‖) := by
        have he := indexWeights_smul_sum f a (fun i => ‖ξ i‖)
        simp only [smul_eq_mul] at he
        calc
          _ = ∑ i, (indexWeights f a i+b i)*‖ξ i‖ := by simp only [hsplit]
          _ = _ := by simp only [add_mul,Finset.sum_add_distrib,he]
      rw [hm,mul_add,ENNReal.ofReal_add (mul_nonneg hC
        (Finset.sum_nonneg (fun j _ => mul_nonneg (ha j).le (norm_nonneg _))))
        (mul_nonneg hC (Finset.sum_nonneg (fun i _ => mul_nonneg (hb i) (norm_nonneg _))))]
      exact (add_le_add hpiece hrest).trans hadd
    · push Not at hp
      have hz (i) := le_antisymm (hp i) (hv i)
      simp [hz]

/-- The centered first absolute moment estimate for every finite family of
nonnegative weights. An atom at the origin contributes zero to the moment. -/
theorem centered_weighted_first_absolute_moment {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ)
    (hw : ∀ i, 0≤w i) (hc : ∑ i, w i • ξ i=0) :
    ENNReal.ofReal (Real.sqrt 3/2*equalPairConstant*(∑ i, w i*‖ξ i‖)) ≤ weightedRootEnergy ξ w := by
  classical
  let v (i : Fin m) := if ξ i=0 then 0 else w i
  have hv (i) : 0≤v i := by dsimp [v]; split_ifs <;> first | exact hw i | exact le_rfl
  have hvw (i) : v i≤w i := by dsimp [v]; split_ifs <;> first | exact hw i | exact le_rfl
  have hb (i) : v i • ξ i=w i • ξ i := by by_cases hi : ξ i=0 <;> simp [v,hi]
  have hm (i) : v i*‖ξ i‖=w i*‖ξ i‖ := by by_cases hi : ξ i=0 <;> simp [v,hi]
  have hn (i) (hi : 0<v i) : ξ i≠0 := by intro h; simp [v,h] at hi
  have h := first_moment_off_origin ξ v hv (by simpa only [hb] using hc) hn
  simp only [hm] at h
  exact h.trans (weightedRootEnergy_mono_weights ξ v w hv hvw)

/-- The first absolute moment about the barycenter, in the normalization
of the manuscript's inequality for a positive measure of finite support. -/
theorem weighted_root_energy_central_absolute {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ)
    (c : ℂ) (hw : ∀ i, 0≤w i) (hc : (∑ i, w i • ξ i)=(∑ i, w i) • c) :
    ENNReal.ofReal (Real.sqrt 3/2*equalPairConstant*(∑ i, w i*‖ξ i-c‖)) ≤ weightedRootEnergy ξ w := by
  have hbal : (∑ i, w i • (ξ i-c))=0 := by
    simp only [smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,hc,sub_self]
  simpa only [sub_eq_add_neg,weightedRootEnergy_translate] using
    centered_weighted_first_absolute_moment (fun i => ξ i-c) w hw hbal

end EHP
