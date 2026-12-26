import Conjectures.TriangleLogSaving.Ov02.Defs
import Conjectures.TriangleLogSaving.Ou01.Assembly

namespace OV2
open PairErasure Finset
open scoped Classical

-- A nontrivial direction invisible away from two rows must be visible
-- on each of them, by the single-erasure rank theorem of OU01.
private lemma visible {A B : Finset ℕ} (hb : B ∈ M) {d : ℕ → ℝ}
    (hd : ∀ U ∈ M \ {A,B}, obs U d = 0) (hn : ¬ ∀ x ∈ D, d x = 0) :
    obs A d ≠ 0 := by
  intro h
  apply hn
  apply PairErasure.single B hb d
  intro U hu
  obtain ⟨hne,hm⟩ := mem_erase.mp hu
  by_cases he : U = A
  · exact he.symm ▸ h
  exact hd U (eq_ne_pair.mpr ⟨hm,he,hne⟩)

-- Rescale the positive centre once for all the required vanishing readings.
set_option maxRecDepth 8192 in
private lemma dominate {m : ℕ → ℝ} (hm : Pos m) (d : ℕ → ℝ) :
    ∃ u : ℕ → ℝ, (∀ x ∈ D, |d x| < u x) ∧
      ∀ U, obs U m = 0 → obs U u = 0 := by
  let t := (∑ x ∈ D, |d x| / m x) + 1
  refine ⟨fun x => t * m x,?_,?_⟩
  · intro x hx
    have hle : |d x| / m x ≤ ∑ y ∈ D, |d y| / m y :=
      single_le_sum (f := fun y => |d y| / m y)
        (fun y hy => div_nonneg (abs_nonneg _) (hm y hy).le) hx
    exact (div_lt_iff₀ (hm x hx)).mp (hle.trans_lt (lt_add_one _))
  · intro U hz
    have he : obs U (fun x => t * m x) = t * obs U m := by
      unfold obs
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      split <;> simp
    rw [he,hz,mul_zero]

-- For a new reading that restores rank, equality of the two linear
-- observations would force equality on D. Thus their sum has to vanish.
private lemma collision_iff {A B : Finset ℕ} {T : Finset (Finset ℕ)}
    (ha : A ∈ M) (hb : B ∈ M) (hne : A ≠ B) (hin : M ⊆ T)
    (hr : ∀ C ∈ T \ M, Full (insert C M \ {A,B})) :
    exactAt T {A,B} ↔ A ∈ family ∧ B ∈ family ∧
      ∃ m, Pos m ∧ obs A m = 0 ∧ obs B m = 0 ∧ ∀ C ∈ T \ M, obs C m = 0 := by
  constructor
  · rintro ⟨w,v,hw,hv,hn,hs,hf⟩
    let d := fun x => w x - v x
    have hd : ∀ U ∈ M \ {A,B}, obs U d = 0 := by
      intro U hu
      obtain ⟨hm,hout⟩ := mem_sdiff.mp hu
      rw [← hf] at hout
      rw [show obs U d = obs U w - obs U v from obs_minus U w v,sub_eq_zero]
      exact by_contra fun h => hout (mem_filter.mpr ⟨hm,h⟩)
    have hnd : ¬ ∀ x ∈ D, d x = 0 := fun h => hn (fun x hx => sub_eq_zero.mp (h x hx))
    have hbad : ¬ Full (M \ {A,B}) := fun h => hnd (h d hd)
    obtain ⟨hma,hmb⟩ := (criterion ha hb hne).mp hbad
    have zero (U : Finset ℕ) (hu : U ∈ T) (hneU : obs U w ≠ obs U v) :
        obs U (fun x => w x + v x) = 0 := by
      have h := (sq_eq_sq_iff_eq_or_eq_neg.mp (hs U hu)).resolve_left hneU
      rw [obs_plus,h,neg_add_cancel]
    have onPair (U : Finset ℕ) (hu : U ∈ ({A,B} : Finset (Finset ℕ))) :
        obs U (fun x => w x + v x) = 0 := by
      rw [← hf] at hu
      obtain ⟨hm,hneq⟩ := mem_filter.mp hu
      exact zero U (hin hm) hneq
    refine ⟨hma,hmb,fun x => w x + v x,fun x hx => add_pos (hw x hx) (hv x hx),
      onPair A (mem_insert_self _ _),onPair B (mem_insert_of_mem (mem_singleton_self _)),?_⟩
    intro C hc
    apply zero C (mem_sdiff.mp hc).1
    intro he
    apply hnd
    apply hr C hc d
    intro U hu
    obtain ⟨hm,hout⟩ := mem_sdiff.mp hu
    rcases mem_insert.mp hm with rfl | h
    · exact (obs_minus _ w v).trans (sub_eq_zero.mpr he)
    exact hd U (mem_sdiff.mpr ⟨h,hout⟩)
  · rintro ⟨hma,hmb,m,hm,hA,hB,hnew⟩
    have hbad := (criterion ha hb hne).mpr ⟨hma,hmb⟩
    unfold Full at hbad
    obtain ⟨d,hd⟩ := not_forall.mp hbad
    obtain ⟨hz,hn⟩ := not_imp.mp hd
    have na := visible hb hz hn
    have nb := visible (A := B) ha (d := d) (by rw [pair_comm]; exact hz) hn
    obtain ⟨u,hu,hscale⟩ := dominate hm d
    refine ⟨fun x => u x + d x,fun x => u x - d x,?_,?_,?_,?_,?_⟩
    · intro x hx
      exact neg_lt_iff_pos_add'.mp (abs_lt.mp (hu x hx)).1
    · intro x hx
      exact sub_pos.mpr (abs_lt.mp (hu x hx)).2
    · intro he
      apply hn
      intro x hx
      have hx' : u x + d x = u x - d x := he x hx
      linarith only [hx']
    · intro U hU
      rw [obs_plus,obs_minus]
      by_cases hout : U ∈ M \ {A,B}
      · simp [hz U hout]
      have hzero : obs U m = 0 := by
        by_cases hM : U ∈ M
        · have hmem : U ∈ ({A,B} : Finset (Finset ℕ)) :=
            by_contra fun h => hout (mem_sdiff.mpr ⟨hM,h⟩)
          simp only [mem_insert,mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact hA
          · exact hB
        exact hnew U (mem_sdiff.mpr ⟨hU,hM⟩)
      rw [hscale U hzero]
      ring
    · ext U
      rw [diff,mem_filter,obs_plus,obs_minus]
      constructor
      · rintro ⟨hmU,hneq⟩
        by_contra hout
        exact hneq (by simp [hz U (mem_sdiff.mpr ⟨hmU,hout⟩)])
      · simp only [mem_insert,mem_singleton]
        rintro (rfl | rfl)
        · exact ⟨ha,fun he => na (by linarith only [he])⟩
        · exact ⟨hb,fun he => nb (by linarith only [he])⟩

theorem old_iff {A B : Finset ℕ} (ha : A ∈ M) (hb : B ∈ M) (hne : A ≠ B) :
    exactAt M {A,B} ↔ A ∈ family ∧ B ∈ family ∧
      ∃ m, Pos m ∧ obs A m = 0 ∧ obs B m = 0 := by
  rw [collision_iff ha hb hne (Subset.refl M) (by simp)]
  simp

theorem repair_iff {A B C : Finset ℕ} (ha : A ∈ M) (hb : B ∈ M) (hne : A ≠ B)
    (hc : C ∉ M) (hfull : Full (insert C M \ {A,B})) :
    exactAt (insert C M) {A,B} ↔ A ∈ family ∧ B ∈ family ∧
      ∃ m, Pos m ∧ obs A m = 0 ∧ obs B m = 0 ∧ obs C m = 0 := by
  have extra : insert C M \ M = {C} := by
    ext U
    rw [mem_sdiff,mem_insert,mem_singleton]
    exact ⟨fun h => h.1.resolve_right h.2,by rintro rfl; exact ⟨Or.inl rfl,hc⟩⟩
  rw [collision_iff ha hb hne (subset_insert C M) (by simpa [extra] using hfull)]
  simp [extra]

end OV2
