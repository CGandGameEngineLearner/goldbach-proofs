import Conjectures.Goldbach.SurplusAffineHingeMove.HPeelSplit
import Conjectures.Goldbach.SurplusAffineHingeMove.HPeelLabel
namespace NianAffineMove.Peel
open Finset
noncomputable section
open scoped Classical
variable {N m p q s v w : ℕ} {δ : ℝ}

lemma Valid.rough_smooth (V : Valid N m δ)
    (hp : p ∈ m.primeFactors.erase q)
    (eqm : q*(p*v*w) = m) (eqv : v.primeFactors = above (m.primeFactors.erase q) p)
    (eqw : w.primeFactors = below (m.primeFactors.erase q) p)
    (hs : s ∈ bands N) (h1 : 1 ≤ 2*(s:ℝ)*u N p) (h2 : (s:ℝ)*u N p ≤ 1)
    (ha : δ/2 ≤ u N p + wt N (below (m.primeFactors.erase q) p)) :
    v ∈ roughAt N s ∧ w ∈ smoothAt N s δ := by
  have hdv : v ∣ m := ⟨q*p*w, by rw [← eqm]; ac_rfl⟩
  have hdw : w ∣ m := ⟨q*p*v, by rw [← eqm]; ac_rfl⟩
  have hpm := (mem_erase.mp hp).2
  have hw := V.dvd_range hdw
  refine ⟨mem_filter.mpr ⟨V.dvd_range hdv,?_⟩,mem_filter.mpr ⟨hw,?_,?_⟩⟩
  · intro t ht
    rw [eqv] at ht
    exact h1.trans (mul_le_mul_of_nonneg_left
      (u_mono V.log_pos (V.factors hpm).1 (mem_filter.mp ht).2.le) (by positivity))
  · intro t ht
    have ht' := Nat.prime_of_mem_primeFactors ht
    rw [eqw] at ht
    exact (mul_le_mul_of_nonneg_left
      (u_mono V.log_pos ht'.one_le (mem_filter.mp ht).2.le)
      (Nat.cast_nonneg (α:=ℝ) s)).trans h2
  · have hs1 : 1 ≤ s := (mem_Icc.mp hs).1
    have hs0 : (0:ℝ) < s := by exact_mod_cast (show 0 < s from hs1)
    have hw1 : 1 ≤ rad w := Nat.pos_of_dvd_of_pos w.prod_primeFactors_dvd (mem_Icc.mp hw).1
    have hw' := u_mono V.log_pos hw1 (Nat.le_of_dvd (mem_Icc.mp hw).1 w.prod_primeFactors_dvd)
    rw [weight_rad,eqw] at hw'
    exact ha.trans (add_le_add ((le_div_iff₀' hs0).mpr h2) hw')

lemma Valid.packet (V : Valid N m δ) (hq : q ∈ m.primeFactors)
    (hp : p ∈ m.primeFactors.erase q) (hpq : p ≤ q)
    (ha : δ/2 ≤ u N p + wt N (below (m.primeFactors.erase q) p)) :
    ∃ s v w : ℕ, (⟨s,v,w,p,q⟩ : Label) ∈ labels N m δ ∧
      (⟨s,v,w,q,p⟩ : Label) ∈ labels N m δ ∧
      G N w = left N (below (m.primeFactors.erase q) p) ∧
      wt N m.primeFactors = u N q + (u N p + (u N (rad v) + u N (rad w))) := by
  have hpm := (mem_erase.mp hp).2
  have hbig := V.large_p hpm ((filter_subset _ _).trans (erase_subset q m.primeFactors))
    (fun _ h => (mem_filter.mp h).2) ha
  obtain ⟨v,w,eqm,eqv,eqw⟩ := V.split hq hp hpq hbig
  obtain ⟨s,hs,h1,h2⟩ := band_exists V.log_pos (V.factors hpm).1 (V.factors hpm).2 hbig
  obtain ⟨hv,hw⟩ := V.rough_smooth hp eqm eqv eqw hs h1 h2 ha
  have hp' : p ∈ primesAt N s :=
    mem_filter.mpr ⟨mem_Icc.mpr (V.factors hpm), Nat.prime_of_mem_primeFactors hpm, h1⟩
  have hq' : q ∈ primesAt N s :=
    mem_filter.mpr ⟨mem_Icc.mpr (V.factors hq), Nat.prime_of_mem_primeFactors hq,
      h1.trans (mul_le_mul_of_nonneg_left (u_mono V.log_pos (V.factors hpm).1 hpq)
        (by positivity))⟩
  have eqm' : p * (q*v*w) = m := (show p * (q*v*w) = q*(p*v*w) by ac_rfl).trans eqm
  refine ⟨s,v,w,label_mem hs hv hw hp' hq' eqm,label_mem hs hv hw hq' hp' eqm',?_,?_⟩
  · rw [left_eq N (mem_Icc.mp (mem_filter.mp hw).1).1,eqw]
  · have he : wt N m.primeFactors = u N q + wt N (m.primeFactors.erase q) :=
      (add_sum_erase _ (u N) hq).symm
    rw [he,cut_wt N hp,weight_rad,weight_rad,eqv,eqw]

end
end NianAffineMove.Peel
