import Conjectures.TriangleLogSaving.Ow03.Goal
import Conjectures.TriangleLogSaving.Ow03.Classify

namespace OW03
open PairErasure Finset

/- Swapping any column with the last changes the sign. We use the
   same identities for repeated columns and for isolating each reading. -/
set_option maxHeartbeats 800000 in
private lemma swap_first (X Y Z W : Vec) (i j k a : ℕ) :
    det4 X Y Z W a j k i = -det4 X Y Z W i j k a := by
  unfold det4 det3 det2
  ring

set_option maxHeartbeats 800000 in
private lemma swap_second (X Y Z W : Vec) (i j k a : ℕ) :
    det4 X Y Z W i a k j = -det4 X Y Z W i j k a := by
  unfold det4 det3 det2
  ring

set_option maxHeartbeats 800000 in
private lemma swap_third (X Y Z W : Vec) (i j k a : ℕ) :
    det4 X Y Z W i j a k = -det4 X Y Z W i j k a := by
  unfold det4 det3 det2
  ring

/- Expanding in the last column gives a linear combination of
   the four supplied relations. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private lemma orth_det {X Y Z W : Vec} {v : ℕ → ℝ}
    (hx : ∑ n ∈ I, (X n : ℝ) * lin v n = 0)
    (hy : ∑ n ∈ I, (Y n : ℝ) * lin v n = 0)
    (hz : ∑ n ∈ I, (Z n : ℝ) * lin v n = 0)
    (hw : ∑ n ∈ I, (W n : ℝ) * lin v n = 0)
    (i j k : ℕ) : ∑ n ∈ I, (det4 X Y Z W i j k n : ℝ) * lin v n = 0 := by
  simp only [det4,Int.cast_sub,Int.cast_add,Int.cast_mul,sub_mul,add_mul,mul_assoc,
    sum_sub_distrib,sum_add_distrib,← mul_sum,hx,hy,hz,hw,mul_zero,sub_zero,add_zero]

set_option maxRecDepth 8192 in
private lemma isolate {X Y Z W : Vec} {v : ℕ → ℝ}
    (rel : ∀ i j k : ℕ, ∑ n ∈ I, (det4 X Y Z W i j k n : ℝ) * lin v n = 0)
    {i j k a : ℕ} (ha : a ∈ I) (nz : det4 X Y Z W i j k a ≠ 0)
    (off : ∀ n ∈ I, n ≠ i → n ≠ j → n ≠ k → n ≠ a → lin v n = 0) :
    lin v a = 0 := by
  have h := rel i j k
  rw [sum_eq_single_of_mem a ha] at h
  · exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast nz)
  intro n hn na
  by_cases ni : n = i
  · have e := CharZero.eq_neg_self_iff.mp (swap_first X Y Z W i j k i)
    rw [ni,e,Int.cast_zero,zero_mul]
  by_cases nj : n = j
  · have e := CharZero.eq_neg_self_iff.mp (swap_second X Y Z W i j k j)
    rw [nj,e,Int.cast_zero,zero_mul]
  by_cases nk : n = k
  · have e := CharZero.eq_neg_self_iff.mp (swap_third X Y Z W i j k k)
    rw [nk,e,Int.cast_zero,zero_mul]
  rw [off n hn ni nj nk na,mul_zero]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem no_flips {i j k e : ℕ} (ht : (i,j,k) ∈ OV01.tris) (he : e ∈ I) (v : ℕ → ℝ)
    (off : ∀ n ∈ I, n ≠ i → n ≠ j → n ≠ k → n ≠ e → lin v n = 0)
    (chk : ∀ a ∈ I, a ∉ ({i,j,k} : Finset ℕ) → HasMinor v (i,j,k) a) :
    ∀ q ∈ I, lin v q = 0 := by
  obtain ⟨hi,hj,hk,_⟩ := index_tris.mp ht
  have fourth : ∃ a ∈ I, a ∉ ({i,j,k} : Finset ℕ) ∧
      (e = a ∨ e ∈ ({i,j,k} : Finset ℕ)) := by
    by_cases h : e ∈ ({i,j,k} : Finset ℕ)
    · obtain ⟨a,ha,no⟩ := exists_mem_notMem_of_card_lt_card
        (show ({i,j,k} : Finset ℕ).card < I.card from card_le_three.trans_lt
          (by decide : 3 < I.card))
      exact ⟨a,ha,no,Or.inr h⟩
    · exact ⟨e,he,h,Or.inl rfl⟩
  obtain ⟨a,ha,no,where_e⟩ := fourth
  have sparse (n : ℕ) (hn : n ∈ I) (ni : n ≠ i) (nj : n ≠ j) (nk : n ≠ k) (na : n ≠ a) :
      lin v n = 0 := by
    apply off n hn ni nj nk
    intro ne
    have ea : e ≠ a := fun h => na (ne.trans h)
    have mem : n ∈ ({i,j,k} : Finset ℕ) := ne.symm ▸ where_e.resolve_left ea
    simp [ni,nj,nk] at mem
  obtain ⟨X,Y,Z,W,_,_,_,_,hx,hy,hz,hw,nz⟩ := chk a ha no
  change det4 X Y Z W i j k a ≠ 0 at nz
  have rel := orth_det hx hy hz hw
  intro q hq
  by_cases qi : q = i
  · rw [qi]
    exact isolate rel hi (i := a) (j := j) (k := k)
      (by rw [swap_first,neg_ne_zero]; exact nz)
      (fun n hn na nj nk ni => sparse n hn ni nj nk na)
  by_cases qj : q = j
  · rw [qj]
    exact isolate rel hj (i := i) (j := a) (k := k)
      (by rw [swap_second,neg_ne_zero]; exact nz)
      (fun n hn ni na nk nj => sparse n hn ni nj nk na)
  by_cases qk : q = k
  · rw [qk]
    exact isolate rel hk (i := i) (j := j) (k := a)
      (by rw [swap_third,neg_ne_zero]; exact nz)
      (fun n hn ni nj na nk => sparse n hn ni nj nk na)
  by_cases qa : q = a
  · rw [qa]
    exact isolate rel ha nz sparse
  exact sparse q hq qi qj qk qa

end OW03
