import Conjectures.TriangleLogSaving.Gc06.Local

open Finset
open scoped BigOperators Classical
noncomputable section
namespace TileC

variable {k : ℕ} {s : Ix k → ℤ} {j : Fin k}

private def spike (j : Fin k) (c : Fin 4) (a : ℤ) (x : Ix k) : ℤ :=
  if x = (c,some j) then a else 0

private lemma spike_mem {x : ℤ} (hx : x ∈ nbs s j) :
    ∃ (c : Fin 4) (a : ℤ), |a| = 2 ∧ x = enc s (spike j c a) := by
  rcases mem_union.mp hx with h|h <;> obtain ⟨c,_,rfl⟩ := mem_image.mp h
  · refine ⟨c,2,by decide,?_⟩
    simp [enc,spike,ite_mul]
  · refine ⟨c,-2,by decide,?_⟩
    simp [enc,spike,ite_mul]

private lemma spike_bound {a : ℤ} (ha : |a| = 2) (c i : Fin 4) (ε : Face k)
    (u : Ix k) : |(spike j c a + wave i ε) u| ≤ 16 := by
  have := abs_le.mp ha.le
  have hw := abs_le.mp (wave_abs i ε u)
  rw [Pi.add_apply,abs_le]
  unfold spike
  split <;> omega

private lemma match_nb (hs : UnitS s) {x y z : ℤ} {i l : Fin 4}
    (hx : x ∈ nbs s j) (hy : y ∈ nbs s j) (hi : z-x ∈ full s i)
    (hl : z-y ∈ full s l) : i = l ∧ x = y := by
  obtain ⟨p,hp⟩ := full_iff.mp hi
  obtain ⟨q,hq⟩ := full_iff.mp hl
  obtain ⟨c,a,ha,ex⟩ := spike_mem hx
  obtain ⟨d,b,hb,ey⟩ := spike_mem hy
  have eq := coords hs (spike_bound (j := j) ha c i p)
    (spike_bound (j := j) hb d l q) (by
      rw [enc_add,enc_add,enc_wave,enc_wave,← ex,← ey]; omega)
  have il : i = l := by
    by_contra h
    have e := congrFun eq (i,none)
    simp [spike,wave,h] at e
    have := bit_abs (p none)
    simp [e] at this
  subst l
  have ha2 := (abs_eq (by decide : (0:ℤ) ≤ 2)).mp ha
  have hb2 := (abs_eq (by decide : (0:ℤ) ≤ 2)).mp hb
  have cd : c = d := by
    by_contra h
    have e := congrFun eq (c,some j)
    have e' := congrFun eq (d,some j)
    simp [spike,wave,h,Ne.symm h] at e e'
    by_cases hc : c = i
    · have hd : d ≠ i := by exact fun he => h (hc.trans he.symm)
      simp [hd] at e'
      omega
    simp [hc] at e
    omega
  subst d
  have e := congrFun eq (c,some j)
  simp only [Pi.add_apply,spike,ite_true] at e
  have h1 := abs_le.mp (wave_abs i p (c,some j))
  have h2 := abs_le.mp (wave_abs i q (c,some j))
  have ab : a = b := by omega
  exact ⟨rfl,by rw [ex,ey,ab]⟩

private lemma opposite (s : Ix k → ℤ) (j : Fin k) (i : Fin 4) (ε : Face k) :
    tip s i ε - tip s i (flip ε j) ∈ nbs s j := by
  unfold tip
  rw [← sum_sub_distrib,sum_eq_single_of_mem (some j) (mem_univ _)]
  · unfold flip
    rw [Function.update_self]
    cases he : ε (some j)
    · apply mem_union_right
      exact mem_image.mpr ⟨i,mem_univ _,by simp [bit]; ring⟩
    · apply mem_union_left
      exact mem_image.mpr ⟨i,mem_univ _,by simp [bit]; ring⟩
  intro l _ h
  simp [flip,h]

private lemma repr_tip {z : ℤ} {i : Fin 4} (hz : z ∈ full s i) (j : Fin k) :
    ∃ x ∈ nbs s j, z-x ∈ full s i := by
  obtain ⟨ε,rfl⟩ := full_iff.mp hz
  exact ⟨_,opposite s j i ε,full_iff.mpr ⟨flip ε j,sub_sub_cancel _ _⟩⟩

theorem mask {k : ℕ} {s : Ix k → ℤ} (hs : UnitS s) (j : Fin k) :
    0 ∉ nbs s j ∧
    (∀ (w : ℤ → ℝ), (∀ x, w x ≠ 0 → x ∈ allF s) →
      ∀ i ε, sig (nbs s j) {0} w (tip s i ε) = w (tip s i (flip ε j)) - w (tip s i ε)) ∧
    (∀ z, (∀ i, lamp (hot s i (nbs s j) {0} z)) ∧
      ∑ i, hot s i (nbs s j) {0} z ≤ 1) := by
  refine ⟨?_,?_,?_⟩
  · intro h
    rcases mem_union.mp h with hp|hp <;> obtain ⟨i,_,hi⟩ := mem_image.mp hp <;>
      have := hs.2.1 (i,some j) <;> omega
  · intro w hw i ε
    let z := tip s i ε
    let x := z - tip s i (flip ε j)
    have hx : x ∈ nbs s j := opposite s j i ε
    have ex : z-x = tip s i (flip ε j) := sub_sub_cancel _ _
    have hf : z-x ∈ full s i := full_iff.mpr ⟨_,ex⟩
    change sig (nbs s j) {0} w z = _
    rw [sig,sum_singleton,sub_zero,sum_eq_single_of_mem x hx,ex]
    intro y hy hne
    by_contra h
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp (hw _ h)
    exact hne (match_nb hs hy hx hl hf).2
  intro z
  have pos (i : Fin 4) (x : ℤ) (hx : x ∈ nbs s j) (hi : z-x ∈ full s i) :
      hot s i (nbs s j) {0} z = 1 - ii (full s i) z := by
    rw [hot,mark,sig,sum_singleton,sub_zero,sum_eq_single_of_mem x hx,ii,ite_eq_left hi]
    intro y hy hne
    have hm : z-y ∉ full s i := fun h => hne (match_nb hs hy hx h hi).2
    exact ite_eq_right hm
  have zeroH (i : Fin 4) (hi : ¬ ∃ x ∈ nbs s j, z-x ∈ full s i) :
      hot s i (nbs s j) {0} z = 0 := by
    have hn : z ∉ full s i := fun h => hi (repr_tip h j)
    rw [hot,mark,sig,sum_singleton,sub_zero,ii,ite_eq_right hn,sub_zero]
    exact sum_eq_zero fun x hx => ite_eq_right (fun h => hi ⟨x,hx,h⟩)
  have lamps (i : Fin 4) : lamp (hot s i (nbs s j) {0} z) := by
    by_cases h : ∃ x ∈ nbs s j, z-x ∈ full s i
    · obtain ⟨x,hx,hi⟩ := h
      rw [pos i x hx hi,ii]
      split <;> simp [lamp]
    exact Or.inl (zeroH i h)
  refine ⟨lamps,?_⟩
  by_cases h : ∃ i, ∃ x ∈ nbs s j, z-x ∈ full s i
  · obtain ⟨i,x,hx,hi⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · rcases lamps i with e|e <;> simp [e]
    intro l _ hli
    apply zeroH l
    rintro ⟨y,hy,hl⟩
    exact hli (match_nb hs hy hx hl hi).1
  rw [sum_eq_zero fun i _ => zeroH i (fun hi => h ⟨i,hi⟩)]
  exact zero_le_one

end TileC
