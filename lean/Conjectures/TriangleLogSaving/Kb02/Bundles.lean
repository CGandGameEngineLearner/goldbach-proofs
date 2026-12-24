import Conjectures.TriangleLogSaving.Kb02.Wind
/- SPDX-License-Identifier: Apache-2.0
Adapted from alkaid910's Jr06 in goldbach-proofs. The design, supports
and group labelling here pertain to the modified supports of Kb02. -/
namespace Extra
open Finset
open JRSeven (D)

noncomputable section
variable {e : ℕ} {m d : ℕ → ℝ}
lemma tied (h : Scene e m d) {i : ℕ} (h0 : i ∈ I) (hi : Half m (R i)) (hp : Half m (R (label i))) :
    score d (label i) = score d i := by
  have sub : R i ⊆ R (label i) := par h0
  have eq : (∑ x ∈ R i,d x) = ∑ x ∈ R (label i),d x := by
    apply sum_subset sub
    intro x hx hn
    by_contra hh
    have hl := h.incl (mem_filter.mpr ⟨inside _ hx,hh⟩)
    exact hn (((bind h hi hp hl).2 sub).resolve_left (not_not.mpr hx))
  rw [score,score,eq]
end

lemma bsize (i u) : (bundle i u).card ≤ 2 := by
  cases u
  · simp [bundle]
  · exact (card_insert_le ..).trans (by simp)

lemma bsub {i} (hi : i ∈ I) (u) : bundle i u ⊆ I := by
  cases u <;> simp [bundle,insert_subset_iff,hi,show label i ∈ I from parent_in i]

lemma bgroup {i u r} (hr : r ∈ bundle i u) : label r = label i := by
  unfold bundle at hr
  split at hr
  · rcases mem_insert.mp hr with rfl|h
    · rfl
    · rw [mem_singleton.mp h];exact label_idem i
  · rw [mem_singleton.mp hr]

lemma bdisj {i j} (h : label i < label j) (u v) :
    Disjoint (bundle i u) (bundle j v) :=
  disjoint_left.mpr fun _ ha hb => h.ne ((bgroup ha).symm.trans (bgroup hb))

lemma bweight {i u} (hu : u = true → 28 ≤ i ∧ label i < 28) (l) :
    ∑ r ∈ bundle i u, (vec r l : ℝ) = (bv i u l : ℝ) := by
  cases u
  · simp [bundle,bv]
  · have := hu rfl
    have ne : i ≠ label i := by omega
    simp [bundle,bv,ne]

noncomputable section
variable {d m : ℕ → ℝ} {e : ℕ}

lemma bconst (h : Scene e m d) {i r} (hr : r ∈ bundle i (paired (active e d) i)) :
    score d r = score d i := by
  unfold bundle at hr
  split at hr
  · next hp =>
    rcases mem_insert.mp hr with rfl|hh
    · rfl
    obtain ⟨hi,_,_,hl⟩ := of_decide_eq_true hp
    rw [mem_singleton.mp hh]
    exact tied h (act_in e d hi) (h.bal i hi) (h.bal _ hl)
  · rw [mem_singleton.mp hr]

lemma bsum (h : Scene e m d) (i l) :
    ∑ r ∈ bundle i (paired (active e d) i), ((vec r l : ℝ)*score d r) =
    (bv i (paired (active e d) i) l : ℝ)*score d i := by
  rw [← bweight (fun hp => ⟨(of_decide_eq_true hp).2.1,(of_decide_eq_true hp).2.2.1⟩),sum_mul]
  exact sum_congr rfl fun r hr => by rw [bconst h hr]

lemma outside {U : Finset ℕ} (hU : U.card ≤ 7) (he : e ∈ I) :
    ∃ r ∈ I, r ∉ U ∧ ∀ j ∈ I, j ∉ U → j ≠ r → j ≠ e := by
  by_cases h : e ∈ U
  · have hs : ¬ I ⊆ U := by intro he;have := card_le_card he;rw [I,card_range] at this;omega
    obtain ⟨r,hr,hn⟩ := not_subset.mp hs
    exact ⟨r,hr,hn,fun _ _ hj _ he => hj (he.symm ▸ h)⟩
  exact ⟨e,he,h,fun _ _ _ hn => hn⟩

end


lemma fitsTail.sub {i j k t : ℕ} (h : fitsTail i j k t) : stub t ⊆ I := by
  rcases h with rfl | ⟨ft,_⟩
  · simp [stub]
  · have x : t ∈ I := mem_range.mpr (fresh_range t ft).2
    simp [stub,(fresh_range t ft).2.ne,x]

lemma fitsTail.away {i j k t : ℕ} (h : fitsTail i j k t)
    {r : ℕ} (le : label r ≤ label k) (u) : Disjoint (bundle r u) (stub t) := by
  rcases h with rfl | ⟨ft,lt,_⟩
  · simp [stub]
  · rw [stub,ite_eq_right (fresh_range t ft).2.ne]
    exact disjoint_singleton_right.mpr fun hc => (le.trans_lt lt).ne (bgroup hc).symm

lemma fitsTail.lone {i j k t : ℕ} (h : fitsTail i j k t) (A : Finset ℕ)
    {r : ℕ} (hr : r ∈ stub t) : bundle r (paired A r) = stub t := by
  rcases h with rfl| ⟨ft,_⟩
  · simp [stub] at hr
  · rw [stub,ite_eq_right (fresh_range t ft).2.ne] at hr ⊢
    rw [mem_singleton.mp hr]
    have n : ¬label t < 28 := Nat.not_lt.mpr ((fresh_iff t).mpr ft)
    simp [bundle,paired,n]

noncomputable section
def weight4 (t : ℕ) (d : ℕ → ℝ) := if t = 176 then (0:ℝ) else score d t
lemma sum4 (d : ℕ → ℝ) (t : ℕ) (l : Fin 5) :
    ∑ r ∈ stub t, ((vec r l : ℝ)*score d r) = (fourth t l : ℝ) * weight4 t d := by
  by_cases e : t = 176 <;> simp [stub,fourth,weight4,e]
lemma score4 {d : ℕ → ℝ} {t r : ℕ} (h : r ∈ stub t) :
    score d r = weight4 t d := by
  by_cases e : t = 176
  · simp [stub,e] at h
  · simp only [stub,ite_eq_right e,mem_singleton] at h
    rw [h,weight4,ite_eq_right e]
end
end Extra
