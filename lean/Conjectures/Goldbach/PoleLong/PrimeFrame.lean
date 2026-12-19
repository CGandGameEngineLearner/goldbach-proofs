import Conjectures.Goldbach.PoleLong.PrimeCondition

/-! Quantitative lower bound in the actual common prime set. -/
noncomputable section
namespace HeckeShadow.Jacobi
open Finset Polynomial Filter
open scoped Classical

def crude (Y D : ℕ) : ℝ := (256*(Y:ℝ)^44)^D

theorem crude_identity {Y : ℕ} (hY : 1 ≤ Y) (D : ℕ) :
    crude Y D * (Scan.gap Y ^ 2)^D = 4^D := by
  have hy : (Y:ℝ) ≠ 0 := by positivity
  rw [crude,← mul_pow]
  congr 1
  unfold Scan.gap
  field_simp
  ring

theorem condition_of_gap {T : Finset ℕ} {i D : ℕ} (hi : i ∈ T) (hc : T.card = D+1)
    {r B : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) (hl : 4^D ≤ B*(r^2)^D)
    (hs : ∀ j ∈ T, j ≠ i → r ≤ |value i - value j|) : condition T i B := by
  have ht : (T.erase i).card = D := by rw [card_erase_of_mem hi,hc]; omega
  unfold condition
  rw [hc,Nat.add_sub_cancel]
  refine hl.trans (mul_le_mul_of_nonneg_left ?_ hB)
  rw [← ht,← prod_const]
  refine prod_le_prod₀ (fun _ _ => sq_nonneg _) fun j hj => ?_
  rw [← sq_abs (value i - value j)]
  exact pow_le_pow_left₀ hr (hs j (mem_of_mem_erase hj) (mem_erase.mp hj).1) 2

theorem crude_robust {Y : ℕ} (hY : 1 ≤ Y) {a : Fin 30} (ha : a.val.Coprime 30)
    (D : ℕ) : robust (samples Y a) D ((samples Y a).card - D) (crude Y D) := by
  intro Z hz hZ
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq
    (show D+1 ≤ (samples Y a \ Z).card by rw [card_sdiff_of_subset hz]; omega)
  refine ⟨T,ht,hc,fun i hi => condition_of_gap hi hc (by unfold crude; positivity)
    (Scan.gap_pos hY).le (crude_identity hY D).ge ?_⟩
  intro j hj hne
  have hi' := (mem_sdiff.mp (ht hi)).1
  have hj' := (mem_sdiff.mp (ht hj)).1
  obtain ⟨_,hu,hp,_⟩ := sample_info ha hi'
  obtain ⟨_,hv,hq,_⟩ := sample_info ha hj'
  exact Scan.value_gap hp hq (by omega) (by omega)
    (fun he => hne (sample_inj ha hj' hi' he.symm))

theorem prime_frame {X Y D : ℕ} (hY : 1 ≤ Y) (hxy : 2*Y ≤ 3*X)
    {a : Fin 30} (ha : a.val.Coprime 30) {z : ℝ} (hz : |z| ≤ 1)
    {g : Polynomial ℝ} (hg : g.natDegree ≤ D) :
    (((samples Y a).card-D : ℕ):ℝ) * (eval z g)^2 ≤
      ((D:ℝ)+1)^2 * crude Y D * ∑ i ∈ Radial.core X Y a, (eval (value i) g)^2 := by
  have hc : 0 ≤ crude Y D := by unfold crude; positivity
  exact (frame (sample_inj ha) (fun _ hi => (sample_info ha hi).2.2.1)
    hc (crude_robust hY ha D) hz hg).trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (in_core ha hxy) fun _ _ _ => sq_nonneg _) (by positivity))

theorem eventual_frame : ∀ᶠ Y : ℕ in atTop, ∀ X : ℕ, 2*Y ≤ 3*X →
    ∀ a : Fin 30, a.val.Coprime 30 → ∀ z : ℝ, |z| ≤ 1 →
    ∀ g : Polynomial ℝ, g.natDegree ≤ deg Y →
      (Y:ℝ) * (eval z g)^2 ≤ 1024 * Real.log Y * ((deg Y:ℝ)+1)^2 * crude Y (deg Y) *
        ∑ i ∈ Radial.core X Y a, (eval (value i) g)^2 := by
  filter_upwards [sample_lower,twice_degree,eventually_ge_atTop 1] with Y hs hD hY
  intro X hx a ha z hz g hg
  have hl := Real.log_natCast_nonneg Y
  have hd := hD a ha
  have hu : ((samples Y a).card:ℝ) ≤ 2 * (((samples Y a).card-deg Y:ℕ):ℝ) := by
    exact_mod_cast (show (samples Y a).card ≤ 2*((samples Y a).card-deg Y) by omega)
  have hc : (Y:ℝ) ≤ 1024*Real.log Y*((((samples Y a).card-deg Y):ℕ):ℝ) := by
    linarith [(hs a ha).2,mul_le_mul_of_nonneg_right hu (Real.log_natCast_nonneg Y)]
  refine (mul_le_mul_of_nonneg_right hc (sq_nonneg (eval z g))).trans ?_
  have hf := mul_le_mul_of_nonneg_left (prime_frame hY hx ha hz hg)
    (show 0 ≤ 1024*Real.log Y by linarith)
  simpa only [mul_assoc] using hf

end HeckeShadow.Jacobi
