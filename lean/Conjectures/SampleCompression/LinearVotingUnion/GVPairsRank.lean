import Mathlib
import Conjectures.SampleCompression.LinearVotingUnion.GVPairsMany

namespace GV.Pairs

open Finset

variable {P : Type} [LinearOrder P] {S A : Finset P} {b : P → Bool} {m n : ℕ}

theorem Many.restrict (h : Many S b n) (ha : S ⊆ A) (hm : m ≤ n) : Many A b m := by
  obtain ⟨l,r,hp,hs⟩ := h
  let e := Fin.castLEOrderEmb hm
  refine ⟨l ∘ e, r ∘ e, fun i => ?_, fun i j hij => hs _ _ (e.strictMono hij)⟩
  exact ⟨ha (hp (e i)).1, ha (hp (e i)).2.1, (hp (e i)).2.2⟩

theorem append_pair {i j : P} (hi : i ∈ S) (hj : j ∈ S) (hlt : i < j) (hne : b i ≠ b j)
    (h : Many (S.filter (· < i)) b m) : Many (S.filter (· ≤ j)) b (m+1) := by
  obtain ⟨l,r,hp,hs⟩ := h
  have hr (a : Fin m) : r a < i := (mem_filter.mp (hp a).2.1).2
  have hsub : S.filter (· < i) ⊆ S.filter (· ≤ j) := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, (he.trans hlt).le⟩
  refine ⟨Fin.snoc l i, Fin.snoc r j, ?_, ?_⟩
  · intro a
    refine Fin.lastCases ?_ (fun a => ?_) a
    · simp only [Fin.snoc_last]
      exact ⟨mem_filter.mpr ⟨hi,hlt.le⟩, mem_filter.mpr ⟨hj,le_rfl⟩, hlt, hne⟩
    · simp only [Fin.snoc_castSucc]
      exact ⟨hsub (hp a).1, hsub (hp a).2.1, (hp a).2.2⟩
  · intro a c
    refine Fin.lastCases ?_ (fun a => ?_) a
    · exact fun h => ((Fin.le_last c).not_gt h).elim
    · refine Fin.lastCases ?_ (fun c => ?_) c
      · intro _
        simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hr a
      · intro hlt'
        simpa only [Fin.snoc_castSucc] using hs a c (Fin.castSucc_lt_castSucc_iff.mp hlt')

noncomputable def height (S : Finset P) (b : P → Bool) : ℕ := by
  classical
  exact Nat.findGreatest (Many S b) S.card

theorem height_spec (S : Finset P) (b : P → Bool) : Many S b (height S b) := by
  classical
  have h : Many S b 0 := ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  exact Nat.findGreatest_spec (Nat.zero_le _) h

theorem le_height (h : Many S b n) : n ≤ height S b := by
  classical
  exact Nat.le_findGreatest (many_card h) h

theorem height_mono (b : P → Bool) (hs : S ⊆ A) : height S b ≤ height A b :=
  le_height ((height_spec S b).restrict hs le_rfl)

theorem rank {S : Finset P} {b : P → Bool} {n : ℕ} (h : ¬ Many S b n) :
    ∃ r : P → ℝ, (∀ i ∈ S, 0 ≤ r i ∧ r i ≤ ↑(2*n)) ∧
      ∀ i ∈ S, ∀ j ∈ S, i < j → r i + (if b i = b j then 0 else 1) ≤ r j := by
  let a (i : P) := height (S.filter (· < i)) b
  let c (i : P) := height (S.filter (· ≤ i)) b
  have ac (i : P) : a i ≤ c i := by
    apply height_mono
    intro x hx
    obtain ⟨hxs,hxi⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxs,hxi.le⟩
  refine ⟨fun i => ↑(a i + c i), ?_, ?_⟩
  · intro i _
    have hs : height S b < n :=
      lt_of_not_ge fun hle => h ((height_spec S b).restrict (Subset.refl S) hle)
    have hc : c i ≤ height S b := height_mono b (filter_subset _ _)
    have ha := ac i
    exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (by omega)⟩
  · intro i hi j hj hlt
    have hca : c i ≤ a j := by
      apply height_mono
      intro x hx
      obtain ⟨hxs,hxi⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hxs,hxi.trans_lt hlt⟩
    have ai := ac i
    have aj := ac j
    by_cases hbj : b i = b j
    · rw [ite_eq_left hbj,add_zero]
      exact Nat.cast_le.mpr (by omega)
    · have hstep : a i + 1 ≤ c j :=
        le_height (append_pair hi hj hlt hbj (height_spec _ _))
      rw [ite_eq_right hbj, ← Nat.cast_one (R := ℝ), ← Nat.cast_add]
      exact Nat.cast_le.mpr (by omega)

end GV.Pairs
