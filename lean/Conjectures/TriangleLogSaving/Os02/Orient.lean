import Conjectures.TriangleLogSaving.Os02.Layouts

namespace OS02

private lemma inside_mark {C : Finset ℕ} {i : ℕ} (h : i ∈ C) : 2^i &&& mark C = 2^i := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases q : i = j
  · subst j
    simp [(mem_mark C i).mpr h]
  · simp [ q]

private lemma outside_mark {C : Finset ℕ} {i : ℕ} (h : i ∉ C) : 2^i &&& mark C = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases q : i = j
  · subst j
    have a := Bool.eq_false_iff.mpr (fun e => h ((mem_mark C i).mp e))
    simp [a]
  · simp [q]

private lemma choose_option (C : Finset ℕ) (t : Trial) (h : hit C t) :
    ∃ p ∈ options t, respects C p.1 p.2 := by
  rcases t with ⟨x,y,z,u⟩
  simp only [hit] at h
  simp only [options]
  obtain ⟨a,b⟩ := h
  split <;> rename_i e
  · rw [ite_eq_left e] at b
    by_cases hx : x ∈ C
    · refine ⟨(2^x,2^y ||| 2^u),(by simp),inside_mark hx,?_⟩
      simp only [Nat.and_or_distrib_right,outside_mark (a.mp hx),outside_mark (b.mp hx),Nat.or_zero]
    · have hy := not_not.mp (mt a.mpr hx)
      have hu := not_not.mp (mt b.mpr hx)
      refine ⟨(2^y ||| 2^u,2^x),by simp,?_,outside_mark hx⟩
      simp only [Nat.and_or_distrib_right,inside_mark hy,inside_mark hu]
  · rw [ite_eq_right e] at b
    by_cases hx : x ∈ C
    · by_cases hz : z ∈ C
      · refine ⟨(2^x ||| (2^z ||| 2^u),2^y),by simp,?_,outside_mark (a.mp hx)⟩
        simp only [Nat.and_or_distrib_right,inside_mark hx,inside_mark hz,inside_mark (b.mp hz)]
      · refine ⟨(2^x,2^y ||| (2^z ||| 2^u)),by simp,inside_mark hx,?_⟩
        simp only [Nat.and_or_distrib_right,outside_mark (a.mp hx),outside_mark hz,
          outside_mark (mt b.mpr hz),Nat.or_zero]
    · have hy := not_not.mp (mt a.mpr hx)
      by_cases hz : z ∈ C
      · refine ⟨(2^y ||| (2^z ||| 2^u),2^x),by simp,?_,outside_mark hx⟩
        simp only [Nat.and_or_distrib_right,inside_mark hy,inside_mark hz,inside_mark (b.mp hz)]
      · refine ⟨(2^y,2^x ||| (2^z ||| 2^u)),by simp,inside_mark hy,?_⟩
        simp only [Nat.and_or_distrib_right,outside_mark hx,outside_mark hz,
          outside_mark (mt b.mpr hz),Nat.or_zero]

theorem can_lay_out {C : Finset ℕ} {l : List Trial} (h : ∀ t ∈ l, hit C t) :
    ∃ p ∈ layouts l, respects C p.1 p.2 := by
  induction l with
  | nil => exact ⟨(0,0),by simp [layouts],by simp [respects]⟩
  | cons t l ih =>
    obtain ⟨p,hp,pa,pb⟩ := choose_option C t (h t (by simp))
    obtain ⟨q,hq,qa,qb⟩ := ih (fun s hs => h s (List.mem_cons_of_mem t hs))
    have a : (p.1 ||| q.1) &&& mark C = p.1 ||| q.1 := by
      rw [Nat.and_or_distrib_right,pa,qa]
    have b : (p.2 ||| q.2) &&& mark C = 0 := by
      rw [Nat.and_or_distrib_right,pb,qb,Nat.or_zero]
    refine ⟨(p.1 ||| q.1,p.2 ||| q.2),?_,a,b⟩
    rw [layouts, List.mem_flatMap]
    refine ⟨p,hp,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨q,hq,rfl⟩,beq_iff_eq.mpr ?_⟩⟩
    change (p.1 ||| q.1) &&& (p.2 ||| q.2) = 0
    rw [← a,Nat.and_assoc,Nat.and_comm (mark C),b,Nat.and_zero]

end OS02
