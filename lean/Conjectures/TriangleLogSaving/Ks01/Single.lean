import Conjectures.TriangleLogSaving.Ks01.Separate
import Conjectures.TriangleLogSaving.Ks01.Linear

namespace KAO
open KSD Finset

-- Summing all four coordinates keeps the projected column nonzero even
-- when the erased row is one of the last four basis columns.
private def proj (i : ℕ) : ℤ :=
  (col i).1 + (col i).2.1 + (col i).2.2.1 + (col i).2.2.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 150000000 in
private lemma minors : ∀ x ∈ ({13,95,154} : Finset ℕ),
    ∀ T ∈ ((pts x).erase 175).powerset, ∀ e ∈ J, e ∉ T →
      ((col e).1 * (∑ i ∈ T, proj i) ≠ proj e * (∑ i ∈ T, (col i).1)) ∨
      (T = ∅ ∧ proj e ≠ 0) := by
  decide +kernel

private lemma projRel (d : ℕ → ℝ) : ∑ i ∈ I, (proj i : ℝ) * Y d i = 0 := by
  have a := onCol d (fun q => q.1) 171 (by decide) (by decide) (by intros; rfl)
  have b := onCol d (fun q => q.2.1) 172 (by decide) (by decide) (by intros; rfl)
  have c := onCol d (fun q => q.2.2.1) 173 (by decide) (by decide) (by intros; rfl)
  have f := onCol d (fun q => q.2.2.2) 174 (by decide) (by decide) (by intros; rfl)
  simp only [proj,Int.cast_add,add_mul,sum_add_distrib,a,b,c,f,add_zero]

private lemma splitY {d : ℕ → ℝ} {e : ℕ} (he : e ∈ J)
    {T : Finset ℕ} (ht : T ⊆ J) (heT : e ∉ T)
    {t : ℝ} (htv : ∀ i ∈ T, sc d (r i) = t)
    (hz : ∀ i ∈ J, i ≠ e → i ∉ T → sc d (r i) = 0) (f : ℕ → ℤ) :
    ∑ i ∈ I, (f i : ℝ) * Y d i =
      (f e : ℝ) * Y d e + ((∑ i ∈ T, f i : ℤ) : ℝ) * t := by
  have sub : J ⊆ I := by intro i hi; exact mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi))
  have sub' : insert e T ⊆ I := insert_subset (sub he) (ht.trans sub)
  have van (i : ℕ) (_ : i ∈ I) (hi : i ∉ insert e T) : (f i : ℝ) * Y d i = 0 := by
    by_cases h : i < 175
    · rw [Y,ite_eq_left h,hz i (mem_range.mpr h) (fun eq => hi (mem_insert.mpr (.inl eq)))
        (fun hT => hi (mem_insert.mpr (.inr hT))),mul_zero]
    · rw [Y,ite_eq_right h,mul_zero]
  rw [← sum_subset sub' van,sum_insert heT,Int.cast_sum,sum_mul]
  exact congrArg (_ + ·) (sum_congr rfl fun i hi => by
    rw [Y,ite_eq_left (mem_range.mp (ht hi)),htv i hi])

lemma singleImpossible (e : ℕ) (he : e ∈ J) (w v : ℕ → ℝ) (hw : Good w) (hv : Good v)
    (hg : ∀ i ∈ J, i ≠ e → sc w (r i) ^ 2 = sc v (r i) ^ 2)
    (hn : ¬∀ i ∈ D, w i = v i) (hp : pairOK) (hs : sweepOK)
    (x : ℕ) (hx : x ∈ ({13,95,154} : Finset ℕ)) (hx2 : sc w {x}^2 = sc v {x}^2) :
    sc (w-v) {x} = 0 := by
  by_contra hnz
  have hxD : x ∈ D := (show ({13,95,154} : Finset ℕ) ⊆ D by decide) hx
  let T := (J.erase e).filter fun i => sc (w-v) (r i) ≠ 0
  have sub : T ⊆ J := (filter_subset ..).trans (erase_subset ..)
  have out : e ∉ T := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
  have hits (i : ℕ) (hi : i ∈ T) : x ∈ r i ∧ sc (w-v) (r i) = sc (w-v) {x} := by
    obtain ⟨h,hn'⟩ := mem_filter.mp hi
    obtain ⟨hne,hi'⟩ := mem_erase.mp h
    exact restrictSingleton e w v hw hv hg hn hp hs x hxD hx2 hnz i hi' hne hn'
  have hT : T ⊆ (pts x).erase 175 := by
    intro i hi
    have h : i < 175 := mem_range.mp (sub hi)
    rw [← ptsOK x hxD]
    exact mem_erase.mpr ⟨ne_of_lt h, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_lt h),
      (hits i hi).1⟩⟩
  have z (i) (hi : i ∈ J) (hne : i ≠ e) (hout : i ∉ T) : sc (w-v) (r i) = 0 :=
    by_contra fun hn' => hout (mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hi⟩,hn'⟩)
  have split := splitY he sub out (fun i hi => (hits i hi).2) z
  have hA := onCol (w-v) (fun q => q.1) 171 (by decide) (by decide) (by intros; rfl)
  have hB := projRel (w-v)
  rw [split (fun i => (col i).1)] at hA
  rw [split proj] at hB
  rcases minors x hx T (mem_powerset.mpr hT) e he out with h|⟨ht,hp'⟩
  · have det : ((col e).1 : ℝ) * ((∑ i ∈ T, proj i : ℤ) : ℝ) -
        (proj e : ℝ) * ((∑ i ∈ T, (col i).1 : ℤ) : ℝ) ≠ 0 := by
      rw [sub_ne_zero, ← Int.cast_mul, ← Int.cast_mul]
      exact fun heq => h (Int.cast_injective heq)
    apply mul_ne_zero det hnz
    linear_combination ((col e).1 : ℝ) * hB - (proj e : ℝ) * hA
  · have hr := readOut (w-v) x hxD
    rw [split (read x)] at hr
    rw [ht,sum_empty,Int.cast_zero,zero_mul,add_zero] at hr hB
    have ne : (proj e : ℝ) ≠ 0 := by exact_mod_cast hp'
    rw [(mul_eq_zero.mp hB).resolve_left ne,mul_zero] at hr
    exact mul_ne_zero (show (denominator : ℝ) ≠ 0 by norm_num [denominator]) hnz hr.symm

end KAO
