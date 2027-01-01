import Conjectures.TriangleLogSaving.Mv04.MassSize
import Conjectures.TriangleLogSaving.Mv04.MassPair
open Filter Finset
open scoped Classical
noncomputable section
namespace MVFour
open MvPairEight Mv01Sum1

theorem abel (T : Finset ℕ) (f : ℕ → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hp : ∀ i ∈ T, |∑ j ∈ T.filter (· ≤ i), f j| ≤ B) (w : ℕ → ℝ) (M : ℝ)
    (hc : 0 ≤ M) (hw : ∀ i ∈ T, 0 ≤ w i ∧ w i ≤ M)
    (hd : ∀ i ∈ T, ∀ j ∈ T, i ≤ j → w j ≤ w i) :
    |∑ i ∈ T, f i * w i| ≤ B*M := by
  induction T using Finset.strongInductionOn generalizing w M with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | h
    · simpa only [sum_empty,abs_zero] using mul_nonneg hb hc
    let i := T.max' h
    have im : i ∈ T := max'_mem _ _
    have hi : ∀ j ∈ T, j ≤ i := fun _ h => le_max' _ _ h
    have ht := hp i im
    rw [filter_eq_self.mpr hi] at ht
    have hp' : ∀ v ∈ T.erase i, |∑ j ∈ (T.erase i).filter (· ≤ v), f j| ≤ B := by
      intro v hv
      have ne := mem_erase.mp hv
      have hlt := lt_of_le_of_ne (hi _ ne.2) ne.1
      have he : (T.erase i).filter (· ≤ v) = T.filter (· ≤ v) := by
        apply Finset.ext
        intro j
        rw [mem_filter,mem_filter,mem_erase]
        exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨(h.2.trans_lt hlt).ne,h.1⟩,h.2⟩⟩
      rw [he]
      exact hp _ ne.2
    have aux := ih _ (erase_ssubset im) hp' (fun j => w j - w i) (M-w i)
      (sub_nonneg.mpr (hw i im).2)
      (fun j hj => let e := (mem_erase.mp hj).2
                   ⟨sub_nonneg.mpr (hd j e i im (hi j e)),sub_le_sub_right (hw j e).2 _⟩)
      (fun j hj k hk h => sub_le_sub_right (hd j (mem_erase.mp hj).2 k (mem_erase.mp hk).2 h) _)
    have heq : (∑ j ∈ T, f j * w j) =
        (∑ j ∈ T.erase i, f j * (w j - w i)) + (∑ j ∈ T, f j) * w i := by
      have hh := sum_erase_add T (fun j => f j * (w j - w i)) im
      simp only [sub_self,mul_zero,add_zero] at hh
      rw [hh]
      simp only [mul_sub,sum_sub_distrib,← sum_mul]
      ring
    rw [heq]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (hw i im).1]
    exact (add_le_add aux (mul_le_mul_of_nonneg_right ht (hw i im).1)).trans_eq (by ring)

variable {n c k : ℕ}

lemma T1_sum (n k : ℕ) :
    (∑ i ∈ Icc 1 k, mu i * dens n i) = T1 n k := by
  rw [T1,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i.Coprime n
  · rw [dens,ite_eq_left hi,ite_eq_left hi]
    simp [mu,div_eq_mul_inv]
  rw [dens,ite_eq_right hi,ite_eq_right hi,mul_zero]

lemma mu_strip (h : Large n) (hck : low n ≤ k) :
    |∑ i ∈ Ioc (low n) k, mu i * dens n i| ≤ 4 / Real.log n ^ 8 := by
  have he : Icc 1 k \ Icc 1 (low n) = Ioc (low n) k := by
    apply Finset.ext
    intro i
    rw [Finset.mem_sdiff,Finset.mem_Icc,Finset.mem_Icc,Finset.mem_Ioc]
    omega
  rw [← he,sum_sdiff_eq_sub (Icc_subset_Icc le_rfl hck),T1_sum,T1_sum]
  apply (abs_sub _ _).trans
  have h1 := mass_single h.mob h.np (h.c12.trans (Nat.pow_le_pow_left hck _))
  have h2 := mass_single h.mob h.np h.c12
  exact (add_le_add h1 h2).trans_eq (by ring)

lemma mu_strip_log (h : Large n) :
    |∑ i ∈ Ioc (low n) (U n), mu i * Real.log i * dens n i| ≤
      8 / Real.log n ^ 7 := by
  let T := Ioc (low n) (U n)
  let f : ℕ → ℝ := fun i => mu i * dens n i
  have hp : ∀ i ∈ T, |∑ j ∈ T.filter (· ≤ i), f j| ≤ 4 / Real.log n ^ 8 := by
    intro i hi
    obtain ⟨hi1,hi2⟩ := mem_Ioc.mp hi
    have he : T.filter (· ≤ i) = Ioc (low n) i := by
      ext j
      simp only [T,mem_filter,mem_Ioc]
      omega
    rw [he]
    exact mu_strip h hi1.le
  let w : ℕ → ℝ := fun i => Real.log n - Real.log i
  have hl := h.lp
  have hp1 : ∀ i ∈ T, 1 ≤ (i:ℝ) := fun i hi => by exact_mod_cast
    (show 1 ≤ i from le_trans (show 1 ≤ low n by have := h.lo;omega) (mem_Ioc.mp hi).1.le)
  have hw : ∀ i ∈ T, 0 ≤ w i ∧ w i ≤ Real.log n := by
    intro i hi
    exact ⟨sub_nonneg.mpr (Real.log_le_log (by linarith [hp1 i hi])
      (by exact_mod_cast (mem_Ioc.mp hi).2.trans h.un)),
      sub_le_self _ (Real.log_nonneg (hp1 i hi))⟩
  have aux := abel T f (by positivity) hp w _ hl.le hw
    (fun i hi j _ hij => sub_le_sub_left
      (Real.log_le_log (by linarith [hp1 i hi]) (by exact_mod_cast hij)) _)
  have he : (∑ i ∈ T, mu i * Real.log i * dens n i) =
      (∑ i ∈ T, f i) * Real.log n - ∑ i ∈ T, f i * w i := by
    rw [sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold f w
    ring
  change |∑ i ∈ T, _| ≤ _
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos hl]
  exact (add_le_add (mul_le_mul_of_nonneg_right (mu_strip h h.hi) hl.le) aux).trans_eq
    (by field_simp;ring)

end MVFour
