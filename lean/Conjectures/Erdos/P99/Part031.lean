import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part008
import Conjectures.Erdos.P99.Part024
import Conjectures.Erdos.P99.Part029
import Conjectures.Erdos.P99.Part030

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- E99Hoop.SecOne.Cross
open scoped EuclideanGeometry
open scoped Classical
open Set
namespace E99Hoop.SecOne
noncomputable section
def curve (z : ℕ → R2d) (t : ℝ) : R2d := z ⌊t⌋₊ + (t - ⌊t⌋₊) • (z (⌊t⌋₊ + 1) - z ⌊t⌋₊)
theorem curve_of_mem (z : ℕ → R2d) {k : ℕ} {t : ℝ} (h1 : (k : ℝ) ≤ t) (h2 : t ≤ k + 1) :
    curve z t = z k + (t - k) • (z (k + 1) - z k) := by
  rcases h2.lt_or_eq with h | h
  · have hf : ⌊t⌋₊ = k := (Nat.floor_eq_iff (k.cast_nonneg.trans h1)).2 ⟨h1, h⟩
    unfold curve
    rw [hf]
  · have hf : ⌊t⌋₊ = k + 1 := by
      rw [h, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
    unfold curve
    rw [hf, h]
    push_cast
    module
theorem curve_natCast (z : ℕ → R2d) (k : ℕ) : curve z k = z k := by
  rw [curve_of_mem z le_rfl (by linarith), sub_self, zero_smul, add_zero]
theorem continuousOn_curve (z : ℕ → R2d) (m : ℕ) : ContinuousOn (curve z) (Icc 0 (m : ℝ)) := by
  induction m with
  | zero => rw [Nat.cast_zero, Icc_self]; exact continuousOn_singleton _ _
  | succ m ih =>
    have e : Icc (0 : ℝ) ((m + 1 : ℕ) : ℝ) = Icc 0 (m : ℝ) ∪ Icc (m : ℝ) (m + 1) := by
      rw [Icc_union_Icc_eq_Icc m.cast_nonneg (by linarith)]
      push_cast
      rfl
    rw [e]
    refine ih.union_of_isClosed ?_ isClosed_Icc isClosed_Icc
    have h : ContinuousOn (fun t : ℝ => z m + (t - m) • (z (m + 1) - z m)) (Icc (m : ℝ) (m + 1)) := by
      fun_prop
    exact h.congr (fun t ht => curve_of_mem z ht.1 ht.2)
theorem strictMonoOn_curve (c : R2d) (z : ℕ → R2d) (m : ℕ)
    (h : ∀ k < m, 0 < inner ℝ c (z (k + 1) - z k)) :
    StrictMonoOn (fun t => inner ℝ c (curve z t)) (Icc 0 (m : ℝ)) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, Icc_self]
    exact strictMonoOn_singleton _
  | succ m ih =>
    have e : Icc (0 : ℝ) ((m + 1 : ℕ) : ℝ) = Icc 0 (m : ℝ) ∪ Icc (m : ℝ) (m + 1) := by
      rw [Icc_union_Icc_eq_Icc m.cast_nonneg (by linarith)]
      push_cast
      rfl
    rw [e]
    refine (ih fun k hk => h k (by omega)).union ?_ (isGreatest_Icc m.cast_nonneg) (isLeast_Icc (by linarith))
    intro a ha b hb hab
    show inner ℝ c (curve z a) < inner ℝ c (curve z b)
    rw [curve_of_mem z ha.1 ha.2, curve_of_mem z hb.1 hb.2, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right]
    have := h m (by omega)
    nlinarith
theorem param_cases {m : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ m) :
    (∃ k ≤ m, t = k) ∨ ∃ k < m, (k : ℝ) < t ∧ t < k + 1 := by
  have h2 := Nat.floor_le h0
  have h3 := Nat.lt_floor_add_one t
  rcases h2.lt_or_eq with h | h
  · right
    refine ⟨⌊t⌋₊, ?_, h, h3⟩
    exact_mod_cast h.trans_le h1
  · left
    refine ⟨⌊t⌋₊, ?_, h.symm⟩
    exact_mod_cast h2.trans h1
def DartChain (X : Finset R2d) (d : ℕ → R2d × R2d) (m : ℕ) : Prop := ∀ k < m, LeftStep X (d k) (d (k + 1))
def midline (d : ℕ → R2d × R2d) : ℝ → R2d := curve (fun k => midpt (d k))
def rhomb (p q : R2d × R2d) : Finset R2d := {p.1, p.2, q.2, q.1}
def ShareRhombus (d : ℕ → R2d × R2d) (m : ℕ) (d' : ℕ → R2d × R2d) (n : ℕ) : Prop :=
  ∃ k < m, ∃ l < n, rhomb (d k) (d (k + 1)) = rhomb (d' l) (d' (l + 1))
theorem ShareRhombus.symm {d d' : ℕ → R2d × R2d} {m n : ℕ} (h : ShareRhombus d m d' n) : ShareRhombus d' n d m := by
  obtain ⟨k, hk, l, hl, e⟩ := h
  exact ⟨l, hl, k, hk, e.symm⟩
theorem rhomb_rev (p q : R2d × R2d) : rhomb (revDart q) (revDart p) = rhomb p q := by
  ext z
  simp only [rhomb, revDart_fst, revDart_snd, Finset.mem_insert, Finset.mem_singleton]
  tauto
variable {X : Finset R2d}
theorem dartChain_strip (X : Finset R2d) (p : R2d × R2d) : DartChain X (dart X p) (hopLen X p) :=
  fun _ hk => leftStep_dart hk
theorem rhomb_eq {p q : R2d × R2d} (h : LeftStep X p q) :
    rhomb p q = {p.1, p.1 + (p.2 - p.1), p.1 + (q.1 - p.1), p.1 + (p.2 - p.1) + (q.1 - p.1)} := by
  have hpar := h.2.2.2.2.2.1
  have e1 : p.1 + (p.2 - p.1) = p.2 := by abel
  have e2 : p.1 + (q.1 - p.1) = q.1 := by abel
  have e3 : p.2 + (q.1 - p.1) = q.2 := by
    have : q.2 = q.1 + (p.2 - p.1) := by rw [← hpar]; abel
    rw [this]; abel
  rw [e1, e2, e3]
  ext z
  simp only [rhomb, Finset.mem_insert, Finset.mem_singleton]
  tauto
theorem inside_mem {p q : R2d × R2d} (h : LeftStep X p q) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    midpt p + s • (midpt q - midpt p) ∈ Erdos99.paraOpen p.1 (p.2 - p.1) (q.1 - p.1) := by
  refine ⟨1 / 2, s, by norm_num, by norm_num, h0, h1, ?_⟩
  rw [midpt_sub h]
  unfold midpt
  module
section
variable (hX : Erdos99.IsSeparated X) (htri : ¬ Erdos99.HasUnitTriangle X)
include hX htri
theorem rhomb_eq_of_meet {p q p' q' : R2d × R2d} (h : LeftStep X p q) (h' : LeftStep X p' q') {z : R2d}
    (hz : z ∈ Erdos99.paraOpen p.1 (p.2 - p.1) (q.1 - p.1))
    (hz' : z ∈ Erdos99.paraOpen p'.1 (p'.2 - p'.1) (q'.1 - p'.1)) : rhomb p q = rhomb p' q' := by
  by_contra hne
  obtain ⟨u1, u2, u3, -⟩ := leftStep_geom hX htri h
  obtain ⟨v1, v2, v3, -⟩ := leftStep_geom hX htri h'
  have s1 : rhomb p q ⊆ X := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 h.1).1).1
  have s2 : rhomb p' q' ⊆ X := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 h'.1).1).1
  have c2 : (rhomb p' q').card = 4 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 h'.1).1).2
  rw [rhomb_eq h] at s1 hne
  rw [rhomb_eq h'] at s2 c2 hne
  exact Set.disjoint_left.1 (Erdos99.paraOpen_disjoint hX s1 u1 u2 u3 s2 v1 v2 v3 c2 hne) hz hz'
theorem midpt_not_inside {p q r : R2d × R2d} (h : LeftStep X p q) (h1 : r.1 ∈ X) (h2 : r.2 ∈ X)
    (h3 : dist r.1 r.2 = 1) : midpt r ∉ Erdos99.paraOpen p.1 (p.2 - p.1) (q.1 - p.1) := by
  obtain ⟨u1, u2, u3, -⟩ := leftStep_geom hX htri h
  have s1 : rhomb p q ⊆ X := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 h.1).1).1
  rw [rhomb_eq h] at s1
  refine Set.disjoint_left.1 (Erdos99.unit_seg_disjoint_paraOpen hX s1 u1 u2 u3 h1 h2 h3) ?_
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  unfold midpt
  module
omit htri in
theorem eq_or_rev_of_midpt {p q : R2d × R2d} (hp1 : p.1 ∈ X) (hp : dist p.1 p.2 = 1)
    (hq1 : q.1 ∈ X) (hq2 : q.2 ∈ X) (hq : dist q.1 q.2 = 1) (h : midpt q = midpt p) :
    q = p ∨ q = revDart p := by
  have hs : q.1 + q.2 = p.1 + p.2 := by
    have h2 := congrArg (fun v : R2d => (2 : ℝ) • v) h
    simp only [midpt, smul_smul] at h2
    norm_num at h2
    exact h2
  by_cases h1 : p.1 = q.1
  · left
    rw [h1] at hs
    exact Prod.ext h1.symm (add_left_cancel hs)
  by_cases h2 : p.1 = q.2
  · right
    rw [h2, add_comm q.1] at hs
    exact Prod.ext (add_left_cancel hs) h2.symm
  exfalso
  have d1 := hX _ hp1 _ hq1 h1
  have d2 := hX _ hp1 _ hq2 h2
  rw [dist_eq_norm] at d1 d2 hp hq
  have e1 : (p.1 - q.1) + (p.1 - q.2) = p.1 - p.2 := by
    have : p.2 = q.1 + q.2 - p.1 := by rw [hs]; abel
    rw [this]; abel
  have e2 : (p.1 - q.1) - (p.1 - q.2) = -(q.1 - q.2) := by abel
  have hl := parallelogram_law_with_norm ℝ (p.1 - q.1) (p.1 - q.2)
  rw [e1, e2, norm_neg, hp, hq] at hl
  nlinarith
theorem share_of_meet_aux {s t : ℕ → R2d × R2d} {n m : ℕ} (hs : DartChain X s n) (ht : DartChain X t m)
    (hn : 1 ≤ n) (hm : 1 ≤ m) {σ τ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ n) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ m)
    (he : midline s σ = midline t τ)
    (hend : ∀ l ≤ n, ∀ j ≤ m, σ = l → τ = j → (s l = t j ∨ s l = revDart (t j)) → ShareRhombus s n t m) :
    ShareRhombus s n t m := by
  have unit : ∀ {d : ℕ → R2d × R2d} {r : ℕ}, DartChain X d r → 1 ≤ r → ∀ k ≤ r,
      (d k).1 ∈ X ∧ (d k).2 ∈ X ∧ dist (d k).1 (d k).2 = 1 := by
    intro d r hd hr k hk
    rcases Nat.lt_or_eq_of_le hk with h | h
    · have := hd k h
      exact ⟨this.mem.1, this.mem.2.1, this.2.1⟩
    · have := hd (k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega] at this
      exact ⟨this.mem.2.2.1, this.mem.2.2.2, by rw [dist_comm]; exact this.2.2.2.1⟩
  have inside : ∀ {d : ℕ → R2d × R2d} {r : ℕ}, DartChain X d r → ∀ k < r, ∀ x : ℝ, (k : ℝ) < x → x < k + 1 →
      midline d x ∈ Erdos99.paraOpen (d k).1 ((d k).2 - (d k).1) ((d (k + 1)).1 - (d k).1) := by
    intro d r hd k hk x h1 h2
    unfold midline
    rw [curve_of_mem _ h1.le h2.le]
    exact inside_mem (hd k hk) (by linarith) (by linarith)
  have whole : ∀ (d : ℕ → R2d × R2d) (k : ℕ), midline d k = midpt (d k) := fun d k => curve_natCast _ k
  rcases param_cases hσ0 hσ1 with ⟨l, hl, hσ⟩ | ⟨l, hl, hl1, hl2⟩ <;>
    rcases param_cases hτ0 hτ1 with ⟨j, hj, hτ⟩ | ⟨j, hj, hj1, hj2⟩
  · obtain ⟨a1, a2, a3⟩ := unit hs hn l hl
    obtain ⟨b1, -, b3⟩ := unit ht hm j hj
    rw [hσ, hτ, whole, whole] at he
    exact hend l hl j hj hσ hτ (eq_or_rev_of_midpt hX b1 b3 a1 a2 a3 he)
  · obtain ⟨a1, a2, a3⟩ := unit hs hn l hl
    have h2 := inside ht j hj τ hj1 hj2
    rw [← he, hσ, whole] at h2
    exact absurd h2 (midpt_not_inside hX htri (ht j hj) a1 a2 a3)
  · obtain ⟨b1, b2, b3⟩ := unit ht hm j hj
    have h2 := inside hs l hl σ hl1 hl2
    rw [he, hτ, whole] at h2
    exact absurd h2 (midpt_not_inside hX htri (hs l hl) b1 b2 b3)
  · have h1 := inside hs l hl σ hl1 hl2
    have h2 := inside ht j hj τ hj1 hj2
    rw [he] at h1
    exact ⟨l, hl, j, hj, rhomb_eq_of_meet hX htri (hs l hl) (ht j hj) h1 h2⟩
theorem share_of_eq {s t : ℕ → R2d × R2d} {n m : ℕ} (hs : DartChain X s n) (ht : DartChain X t m) {l j : ℕ}
    (hl : l ≤ n) (hj : j ≤ m) (he : s l = t j) (h : (l < n ∧ j < m) ∨ (1 ≤ l ∧ 1 ≤ j)) :
    ShareRhombus s n t m := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have a := hs l h1
    have b := ht j h2
    rw [he] at a
    exact ⟨l, h1, j, h2, by rw [LeftStep.unique hX htri a b, he]⟩
  · have a := hs (l - 1) (by omega)
    have b := ht (j - 1) (by omega)
    rw [show l - 1 + 1 = l by omega, he] at a
    rw [show j - 1 + 1 = j by omega] at b
    refine ⟨l - 1, by omega, j - 1, by omega, ?_⟩
    rw [show l - 1 + 1 = l by omega, show j - 1 + 1 = j by omega, LeftStep.unique_pred hX htri a b, he]
theorem share_of_eq_rev {s t : ℕ → R2d × R2d} {n m : ℕ} (hs : DartChain X s n) (ht : DartChain X t m) {l j : ℕ}
    (hl : l ≤ n) (hj : j ≤ m) (he : s l = revDart (t j)) (h : (l < n ∧ 1 ≤ j) ∨ (1 ≤ l ∧ j < m)) :
    ShareRhombus s n t m := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have a := hs l h1
    have b := (ht (j - 1) (by omega)).rev
    rw [show j - 1 + 1 = j by omega] at b
    rw [he] at a
    refine ⟨l, h1, j - 1, by omega, ?_⟩
    rw [show j - 1 + 1 = j by omega, he, LeftStep.unique hX htri a b]
    exact rhomb_rev (t (j - 1)) (t j)
  · have a := hs (l - 1) (by omega)
    have b := (ht j h2).rev
    rw [show l - 1 + 1 = l by omega, he] at a
    refine ⟨l - 1, by omega, j, h2, ?_⟩
    rw [show l - 1 + 1 = l by omega, he, LeftStep.unique_pred hX htri a b]
    exact rhomb_rev (t j) (t (j + 1))
theorem DartChain.share_of_meet {s t : ℕ → R2d × R2d} {n m : ℕ} (hs : DartChain X s n) (ht : DartChain X t m)
    (hm : 1 ≤ m) {σ τ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < n) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ m)
    (he : midline s σ = midline t τ) : ShareRhombus s n t m := by
  have hn : 1 ≤ n := by
    have : (0 : ℝ) < n := hσ0.trans hσ1
    exact_mod_cast this
  refine share_of_meet_aux hX htri hs ht hn hm hσ0.le hσ1.le hτ0 hτ1 he ?_
  intro l hl j hj h1 h2 h
  have l0 : 0 < l := by rw [h1] at hσ0; exact_mod_cast hσ0
  have l1 : l < n := by rw [h1] at hσ1; exact_mod_cast hσ1
  rcases h with h | h
  · exact share_of_eq hX htri hs ht hl hj h (by omega)
  · exact share_of_eq_rev hX htri hs ht hl hj h (by omega)
theorem IsStrip.share_of_meet {p q : R2d × R2d} (hp : IsStrip X p) (hq : IsStrip X q) {σ τ : ℝ}
    (hσ : σ ∈ Icc 0 (hopLen X p : ℝ)) (hτ : τ ∈ Icc 0 (hopLen X q : ℝ))
    (he : midline (dart X p) σ = midline (dart X q) τ) :
    ShareRhombus (dart X p) (hopLen X p) (dart X q) (hopLen X q) := by
  have hs := dartChain_strip X p
  have ht := dartChain_strip X q
  have hn := hp.one_le_hopLen
  have hm := hq.one_le_hopLen
  refine share_of_meet_aux hX htri hs ht hn hm hσ.1 hσ.2 hτ.1 hτ.2 he ?_
  intro l hl j hj _ _ h
  rcases h with h | h
  · apply share_of_eq hX htri hs ht hl hj h
    rcases Nat.lt_or_eq_of_le hl with h1 | h1
    · have a := hs l h1
      rw [h] at a
      exact Or.inl ⟨h1, hq.lt_of_leftStep hj a⟩
    · have a := hs (l - 1) (by omega)
      rw [show l - 1 + 1 = l by omega, h] at a
      exact Or.inr ⟨by omega, (hq.pred hj a).1⟩
  · apply share_of_eq_rev hX htri hs ht hl hj h
    rcases Nat.lt_or_eq_of_le hl with h1 | h1
    · have a := (hs l h1).rev
      rw [h] at a
      exact Or.inl ⟨h1, (hq.pred hj a).1⟩
    · have a := (hs (l - 1) (by omega)).rev
      rw [show l - 1 + 1 = l by omega, h] at a
      exact Or.inr ⟨by omega, hq.lt_of_leftStep hj a⟩
omit hX htri in
theorem ShareRhombus.crosses {p q : R2d × R2d}
    (h : ShareRhombus (dart X p) (hopLen X p) (dart X q) (hopLen X q)) :
    ∃ R ∈ Erdos99.rhombi X, Erdos99.Crosses (stripEdges X p) R ∧ Erdos99.Crosses (stripEdges X q) R := by
  obtain ⟨k, hk, l, hl, e⟩ := h
  refine ⟨rhomb (dart X p k) (dart X p (k + 1)), (leftStep_dart hk).1,
    ⟨_, mem_stripEdges.2 ⟨k, hk.le, rfl⟩, ?_⟩, ⟨_, mem_stripEdges.2 ⟨l, hl.le, rfl⟩, ?_⟩⟩
  · intro x hx
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;> simp [rhomb]
  · intro x hx
    rw [e]
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;> simp [rhomb]
end
theorem strictMonoOn_midline (c : R2d) (d : ℕ → R2d × R2d) (m : ℕ)
    (h : ∀ k < m, 0 < inner ℝ c (midpt (d (k + 1)) - midpt (d k))) :
    StrictMonoOn (fun t => inner ℝ c (midline d t)) (Icc 0 (m : ℝ)) := strictMonoOn_curve c _ m h
theorem continuousOn_midline (d : ℕ → R2d × R2d) (m : ℕ) : ContinuousOn (midline d) (Icc 0 (m : ℝ)) :=
  continuousOn_curve _ m
theorem eq_of_frame {c v w : R2d} (hc : ‖c‖ = 1) (h1 : inner ℝ c v = inner ℝ c w) (h2 : cross c v = cross c w) :
    v = w := by
  have h := norm_sq_eq c
  rw [hc] at h
  rw [inner_eq, inner_eq] at h1
  simp only [cross] at h2
  apply ext2
  · linear_combination (v 0 - w 0) * h + c 0 * h1 - c 1 * h2
  · linear_combination (v 1 - w 1) * h + c 1 * h1 + c 0 * h2
theorem continuous_cross_right (c : R2d) : Continuous (fun v : R2d => cross c v) := by
  have : (fun v : R2d => cross c v) = fun v => inner ℝ (J c) v := by
    funext v
    rw [inner_J_left]
  rw [this]
  fun_prop
theorem continuous_inner_right (c : R2d) : Continuous (fun v : R2d => (inner ℝ c v : ℝ)) := by fun_prop
theorem exists_eq_graph {S : ℝ → R2d} {σ₀ σ₁ : ℝ} (hσ : σ₀ ≤ σ₁) (hS : ContinuousOn S (Icc σ₀ σ₁)) (c : R2d)
    {g : ℝ → ℝ} (hg : Continuous g) (h0 : g (inner ℝ c (S σ₀)) < cross c (S σ₀))
    (h1 : cross c (S σ₁) < g (inner ℝ c (S σ₁))) :
    ∃ σ ∈ Ioo σ₀ σ₁, cross c (S σ) = g (inner ℝ c (S σ)) := by
  have hf : ContinuousOn (fun σ => cross c (S σ) - g (inner ℝ c (S σ))) (Icc σ₀ σ₁) :=
    ((continuous_cross_right c).comp_continuousOn hS).sub
      ((hg.comp (continuous_inner_right c)).comp_continuousOn hS)
  obtain ⟨σ, hσ, h⟩ := intermediate_value_Ioo' hσ hf (show (0 : ℝ) ∈ Ioo _ _ from ⟨by linarith, by linarith⟩)
  exact ⟨σ, hσ, by simp only at h; linarith⟩
theorem exists_graph_fun {f h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hm : StrictMonoOn f (Icc a b)) (hh : ContinuousOn h (Icc a b)) (s : ℝ) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t ∈ Icc a b, g (f t) = h t) ∧ (∀ x ≤ f a, g x = h a + s * (x - f a)) ∧
      ∀ x, f b ≤ x → g x = h b + s * (x - f b) := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  have hfab : f a ≤ f b := hm.monotoneOn ha hb hab
  set P : ℝ → ℝ := fun t => max a (min b t) with hP
  have hPc : Continuous P := by fun_prop
  have hPm : ∀ t, P t ∈ Icc a b := fun t => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hPin : ∀ t ∈ Icc a b, P t = t := fun t ht => by
    simp only [hP]; rw [min_eq_right ht.2, max_eq_right ht.1]
  have hPlo : ∀ t ≤ a, P t = a := fun t ht => by
    simp only [hP]; rw [min_eq_right (ht.trans hab), max_eq_left ht]
  have hPhi : ∀ t, b ≤ t → P t = b := fun t ht => by
    simp only [hP]; rw [min_eq_left ht, max_eq_right hab]
  set F : ℝ → ℝ := fun t => f (P t) + (t - P t) with hF
  have hFc : Continuous F := (hf.comp_continuous hPc hPm).add (continuous_id.sub hPc)
  have hFm : StrictMono F := by
    intro t t' htt
    have h1 : P t ≤ P t' := max_le_max le_rfl (min_le_min le_rfl htt.le)
    have h2 : P t' - P t ≤ t' - t := by
      simp only [hP]
      rcases le_total b t with h1 | h1 <;> rcases le_total b t' with h2 | h2 <;>
        rcases le_total a t with h3 | h3 <;> rcases le_total a t' with h4 | h4 <;>
        simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h1, h2, h3, h4, hab] <;> linarith
    show f (P t) + (t - P t) < f (P t') + (t' - P t')
    rcases h1.lt_or_eq with h | h
    · have := hm (hPm t) (hPm t') h
      linarith
    · rw [h]; linarith
  have hFin : ∀ t ∈ Icc a b, F t = f t := fun t ht => by
    simp only [hF]; rw [hPin t ht]; ring
  have hFlo : ∀ t ≤ a, F t = f a + (t - a) := fun t ht => by simp only [hF]; rw [hPlo t ht]
  have hFhi : ∀ t, b ≤ t → F t = f b + (t - b) := fun t ht => by simp only [hF]; rw [hPhi t ht]
  have hFs : Function.Surjective F := by
    intro y
    have h1 : F (min a (y - f a + a)) ≤ y := by
      rw [hFlo _ (min_le_left _ _)]
      linarith [min_le_right a (y - f a + a)]
    have h2 : y ≤ F (max b (y - f b + b)) := by
      rw [hFhi _ (le_max_left _ _)]
      linarith [le_max_right b (y - f b + b)]
    exact mem_range_of_exists_le_of_exists_ge hFc ⟨_, h1⟩ ⟨_, h2⟩
  set G := (StrictMono.orderIsoOfSurjective F hFm hFs).symm with hG
  have hGc : Continuous G := G.continuous
  have hGF : ∀ t, G (F t) = t := fun t => StrictMono.orderIsoOfSurjective_symm_apply_self F hFm hFs t
  refine ⟨fun x => h (P (G x)) + s * (min (x - f a) 0 + max (x - f b) 0), ?_, ?_, ?_, ?_⟩
  · have h1 : Continuous fun x => h (P (G x)) := hh.comp_continuous (hPc.comp hGc) (fun x => hPm _)
    exact h1.add (by fun_prop)
  · intro t ht
    have h1 : f a ≤ f t := hm.monotoneOn ha ht ht.1
    have h2 : f t ≤ f b := hm.monotoneOn ht hb ht.2
    have h3 : G (f t) = t := by rw [← hFin t ht]; exact hGF t
    simp only
    rw [h3, hPin t ht, min_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · intro x hx
    have h3 : G x = x - f a + a := by
      rw [← hGF (x - f a + a), hFlo _ (by linarith)]
      congr 1; ring
    simp only
    rw [h3, hPlo _ (by linarith), min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · intro x hx
    have h3 : G x = x - f b + b := by
      rw [← hGF (x - f b + b), hFhi _ (by linarith)]
      congr 1; ring
    simp only
    rw [h3, hPhi _ (by linarith), min_eq_right (by linarith), max_eq_left (by linarith)]
    ring
theorem exists_meet_over {S T : ℝ → R2d} {σ₀ σ₁ τ₀ τ₁ : ℝ} {c : R2d} (hc : ‖c‖ = 1) (hσ : σ₀ ≤ σ₁) (hτ : τ₀ ≤ τ₁)
    (hS : ContinuousOn S (Icc σ₀ σ₁)) (hT : ContinuousOn T (Icc τ₀ τ₁))
    (hmono : StrictMonoOn (fun τ => (inner ℝ c (T τ) : ℝ)) (Icc τ₀ τ₁))
    (hover : ∀ σ ∈ Icc σ₀ σ₁, (inner ℝ c (S σ) : ℝ) ∈ Icc (inner ℝ c (T τ₀) : ℝ) (inner ℝ c (T τ₁)))
    (h0 : ∀ τ ∈ Icc τ₀ τ₁, (inner ℝ c (T τ) : ℝ) = inner ℝ c (S σ₀) → cross c (T τ) < cross c (S σ₀))
    (h1 : ∀ τ ∈ Icc τ₀ τ₁, (inner ℝ c (T τ) : ℝ) = inner ℝ c (S σ₁) → cross c (S σ₁) < cross c (T τ)) :
    ∃ σ ∈ Ioo σ₀ σ₁, ∃ τ ∈ Icc τ₀ τ₁, S σ = T τ := by
  have hx : ContinuousOn (fun τ => (inner ℝ c (T τ) : ℝ)) (Icc τ₀ τ₁) :=
    (continuous_inner_right c).comp_continuousOn hT
  have hy : ContinuousOn (fun τ => cross c (T τ)) (Icc τ₀ τ₁) := (continuous_cross_right c).comp_continuousOn hT
  obtain ⟨g, hg, hgT, -, -⟩ := exists_graph_fun hτ hx hmono hy 0
  have foot : ∀ σ ∈ Icc σ₀ σ₁, ∃ τ ∈ Icc τ₀ τ₁, (inner ℝ c (T τ) : ℝ) = inner ℝ c (S σ) := fun σ h =>
    intermediate_value_Icc hτ hx (hover σ h)
  obtain ⟨σ, hσ', he⟩ := exists_eq_graph hσ hS c hg
    (by
      obtain ⟨τ, h, e⟩ := foot σ₀ (left_mem_Icc.2 hσ)
      rw [← e, hgT τ h]; exact h0 τ h e)
    (by
      obtain ⟨τ, h, e⟩ := foot σ₁ (right_mem_Icc.2 hσ)
      rw [← e, hgT τ h]; exact h1 τ h e)
  obtain ⟨τ, h, e⟩ := foot σ (Ioo_subset_Icc_self hσ')
  refine ⟨σ, hσ', τ, h, eq_of_frame hc e.symm ?_⟩
  rw [he, ← e, hgT τ h]
theorem dist_sq_frame {c : R2d} (hc : ‖c‖ = 1) (v o : R2d) :
    dist v o ^ 2 = (inner ℝ c v - inner ℝ c o) ^ 2 + (cross c v - cross c o) ^ 2 := by
  have h := norm_sq_eq c
  rw [hc] at h
  rw [dist_sq_eq, inner_eq, inner_eq]
  simp only [cross]
  linear_combination ((v 0 - o 0) ^ 2 + (v 1 - o 1) ^ 2) * h
theorem cross_frame {c : R2d} (hc : ‖c‖ = 1) (A B P : R2d) :
    cross (B - A) (P - A) = (inner ℝ c B - inner ℝ c A) * (cross c P - cross c A) -
      (cross c B - cross c A) * (inner ℝ c P - inner ℝ c A) := by
  have h := norm_sq_eq c
  rw [hc] at h
  rw [inner_eq, inner_eq, inner_eq]
  simp only [cross, PiLp.sub_apply]
  linear_combination ((B 0 - A 0) * (P 1 - A 1) - (B 1 - A 1) * (P 0 - A 0)) * h
theorem chord_id {xA yA xB yB u v R l : ℝ} (hA : (xA - u) ^ 2 + (yA - v) ^ 2 = R)
    (hB : (xB - u) ^ 2 + (yB - v) ^ 2 = R) :
    (xA + l * (xB - xA) - u) ^ 2 + (yA + l * (yB - yA) - v) ^ 2 =
      R - l * (1 - l) * ((xB - xA) ^ 2 + (yB - yA) ^ 2) := by
  linear_combination (1 - l) * hA + l * hB
theorem mid_aux {p q l : ℝ} (h1 : q ^ 2 ≤ p ^ 2) (h2 : l ^ 2 ≤ p ^ 2) (h3 : l < p) : q ≤ p := by
  by_contra h
  push Not at h
  have a : q + p ≤ 0 := by
    by_contra h4
    push Not at h4
    nlinarith [mul_pos (sub_pos.2 h) h4]
  have b : 0 ≤ p + l := by
    by_contra h4
    push Not at h4
    nlinarith [mul_pos (sub_pos.2 h3) (neg_pos.2 h4)]
  linarith
theorem exists_meet_disk_aux {S T : ℝ → R2d} {σ₀ σ₁ τ₀ τ₁ ρ : ℝ} {o c : R2d} (hc : ‖c‖ = 1) (hσ : σ₀ ≤ σ₁)
    (hτ : τ₀ < τ₁) (hS : ContinuousOn S (Icc σ₀ σ₁)) (hT : ContinuousOn T (Icc τ₀ τ₁))
    (hmono : StrictMonoOn (fun τ => (inner ℝ c (T τ) : ℝ)) (Icc τ₀ τ₁))
    (hSd : ∀ σ ∈ Icc σ₀ σ₁, dist (S σ) o ≤ ρ) (hTd : ∀ τ ∈ Icc τ₀ τ₁, dist (T τ) o ≤ ρ)
    (hA : dist (T τ₀) o = ρ) (hB : dist (T τ₁) o = ρ) (hP : dist (S σ₀) o = ρ) (hQ : dist (S σ₁) o = ρ)
    (h0 : 0 < cross (T τ₁ - T τ₀) (S σ₀ - T τ₀)) (h1 : cross (T τ₁ - T τ₀) (S σ₁ - T τ₀) < 0) :
    ∃ σ ∈ Icc σ₀ σ₁, ∃ τ ∈ Icc τ₀ τ₁, S σ = T τ := by
  by_contra hno
  have ha : τ₀ ∈ Icc τ₀ τ₁ := left_mem_Icc.2 hτ.le
  have hb : τ₁ ∈ Icc τ₀ τ₁ := right_mem_Icc.2 hτ.le
  have hx : ContinuousOn (fun τ => (inner ℝ c (T τ) : ℝ)) (Icc τ₀ τ₁) :=
    (continuous_inner_right c).comp_continuousOn hT
  have hy : ContinuousOn (fun τ => cross c (T τ)) (Icc τ₀ τ₁) := (continuous_cross_right c).comp_continuousOn hT
  have hAB : (inner ℝ c (T τ₀) : ℝ) < inner ℝ c (T τ₁) := hmono ha hb hτ
  rw [cross_frame hc] at h0 h1
  have eA := dist_sq_frame hc (T τ₀) o
  have eB := dist_sq_frame hc (T τ₁) o
  rw [hA] at eA
  rw [hB] at eB
  have hρ : 0 ≤ ρ := hA ▸ dist_nonneg
  set xA : ℝ := inner ℝ c (T τ₀) with hxA
  set xB : ℝ := inner ℝ c (T τ₁) with hxB
  set yA : ℝ := cross c (T τ₀) with hyA
  set yB : ℝ := cross c (T τ₁) with hyB
  have hd : 0 < xB - xA := by linarith
  set s : ℝ := (yB - yA) / (xB - xA) with hs
  have hsd : s * (xB - xA) = yB - yA := div_mul_cancel₀ _ hd.ne'
  obtain ⟨g, hg, hgT, hglo, hghi⟩ := exists_graph_fun hτ.le hx hmono hy s
  have hghi' : ∀ x, xB ≤ x → g x = yA + s * (x - xA) := fun x h => by
    rw [hghi x h]
    show yB + s * (x - xB) = _
    linear_combination -hsd
  have line : ∀ x : ℝ, (x - (inner ℝ c o : ℝ)) ^ 2 + (yA + s * (x - xA) - cross c o) ^ 2 =
      ρ ^ 2 - (x - xA) * (xB - x) * (1 + s ^ 2) := by
    intro x
    have h := chord_id (l := (x - xA) / (xB - xA)) eA.symm eB.symm
    have e1 : (x - xA) / (xB - xA) * (xB - xA) = x - xA := div_mul_cancel₀ _ hd.ne'
    have e2 : (x - xA) / (xB - xA) * (yB - yA) = s * (x - xA) := by rw [hs]; ring
    have e3 : (x - xA) / (xB - xA) * (1 - (x - xA) / (xB - xA)) * ((xB - xA) ^ 2 + (yB - yA) ^ 2) =
        (x - xA) * (xB - x) * (1 + s ^ 2) := by
      rw [← hsd]
      field_simp
      ring
    rw [e1, e2, e3] at h
    rw [← h]; ring
  have foot : ∀ x ∈ Icc xA xB, ∃ τ ∈ Icc τ₀ τ₁, (inner ℝ c (T τ) : ℝ) = x := fun x h =>
    intermediate_value_Icc hτ.le hx h
  have start : g (inner ℝ c (S σ₀)) < cross c (S σ₀) := by
    have hl : yA + s * ((inner ℝ c (S σ₀) : ℝ) - xA) < cross c (S σ₀) := by
      by_contra hcon
      push Not at hcon
      have h2 : (xB - xA) * (cross c (S σ₀) - yA) ≤ (xB - xA) * (s * ((inner ℝ c (S σ₀) : ℝ) - xA)) :=
        mul_le_mul_of_nonneg_left (by linarith) hd.le
      have h3 : (xB - xA) * (s * ((inner ℝ c (S σ₀) : ℝ) - xA)) = (yB - yA) * ((inner ℝ c (S σ₀) : ℝ) - xA) := by
        rw [← hsd]; ring
      linarith
    rcases le_total (inner ℝ c (S σ₀) : ℝ) xA with h | h
    · rw [hglo _ h]; exact hl
    rcases le_total xB (inner ℝ c (S σ₀) : ℝ) with h' | h'
    · rw [hghi' _ h']; exact hl
    obtain ⟨τ, hτm, e⟩ := foot _ ⟨h, h'⟩
    have eP := dist_sq_frame hc (S σ₀) o
    have eT := dist_sq_frame hc (T τ) o
    have dT : dist (T τ) o ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ dist_nonneg (hTd τ hτm) 2
    have hL := line (inner ℝ c (S σ₀))
    rw [hP] at eP
    rw [e] at eT
    have hpos : 0 ≤ ((inner ℝ c (S σ₀) : ℝ) - xA) * (xB - inner ℝ c (S σ₀)) * (1 + s ^ 2) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have hle := mid_aux (p := cross c (S σ₀) - cross c o) (q := cross c (T τ) - cross c o)
      (l := yA + s * ((inner ℝ c (S σ₀) : ℝ) - xA) - cross c o) (by linarith) (by linarith) (by linarith)
    rw [← e, hgT τ hτm]
    refine lt_of_le_of_ne (by linarith) fun h2 => hno ⟨σ₀, left_mem_Icc.2 hσ, τ, hτm, eq_of_frame hc e.symm h2.symm⟩
  have stop : cross c (S σ₁) < g (inner ℝ c (S σ₁)) := by
    have hl : cross c (S σ₁) < yA + s * ((inner ℝ c (S σ₁) : ℝ) - xA) := by
      by_contra hcon
      push Not at hcon
      have h2 : (xB - xA) * (s * ((inner ℝ c (S σ₁) : ℝ) - xA)) ≤ (xB - xA) * (cross c (S σ₁) - yA) :=
        mul_le_mul_of_nonneg_left (by linarith) hd.le
      have h3 : (xB - xA) * (s * ((inner ℝ c (S σ₁) : ℝ) - xA)) = (yB - yA) * ((inner ℝ c (S σ₁) : ℝ) - xA) := by
        rw [← hsd]; ring
      linarith
    rcases le_total (inner ℝ c (S σ₁) : ℝ) xA with h | h
    · rw [hglo _ h]; exact hl
    rcases le_total xB (inner ℝ c (S σ₁) : ℝ) with h' | h'
    · rw [hghi' _ h']; exact hl
    obtain ⟨τ, hτm, e⟩ := foot _ ⟨h, h'⟩
    have eP := dist_sq_frame hc (S σ₁) o
    have eT := dist_sq_frame hc (T τ) o
    have dT : dist (T τ) o ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ dist_nonneg (hTd τ hτm) 2
    have hL := line (inner ℝ c (S σ₁))
    rw [hQ] at eP
    rw [e] at eT
    have hpos : 0 ≤ ((inner ℝ c (S σ₁) : ℝ) - xA) * (xB - inner ℝ c (S σ₁)) * (1 + s ^ 2) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have hle := mid_aux (p := -(cross c (S σ₁) - cross c o)) (q := -(cross c (T τ) - cross c o))
      (l := -(yA + s * ((inner ℝ c (S σ₁) : ℝ) - xA) - cross c o))
      (by rw [neg_sq, neg_sq]; linarith) (by rw [neg_sq, neg_sq]; linarith) (by linarith)
    rw [← e, hgT τ hτm]
    refine lt_of_le_of_ne (by linarith) fun h2 => hno ⟨σ₁, right_mem_Icc.2 hσ, τ, hτm, eq_of_frame hc e.symm h2⟩
  obtain ⟨σ, hσ', he⟩ := exists_eq_graph hσ hS c hg start stop
  have hσm := Ioo_subset_Icc_self hσ'
  have out : ∀ x : ℝ, x = inner ℝ c (S σ) → (x < xA ∨ xB < x) → cross c (S σ) = yA + s * (x - xA) → False := by
    intro x hx' h h2
    have eP := dist_sq_frame hc (S σ) o
    have dS : dist (S σ) o ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ dist_nonneg (hSd σ hσm) 2
    rw [← hx', h2, line x] at eP
    have h3 : (x - xA) * (xB - x) < 0 := by
      rcases h with h | h
      · exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
      · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have h4 : (x - xA) * (xB - x) * (1 + s ^ 2) < 0 := mul_neg_of_neg_of_pos h3 (by positivity)
    linarith
  rcases lt_or_ge (inner ℝ c (S σ) : ℝ) xA with h | h
  · exact out _ rfl (Or.inl h) (by rw [he, hglo _ h.le])
  rcases lt_or_ge xB (inner ℝ c (S σ) : ℝ) with h' | h'
  · exact out _ rfl (Or.inr h') (by rw [he, hghi' _ h'.le])
  obtain ⟨τ, hτm, e⟩ := foot _ ⟨h, h'⟩
  exact hno ⟨σ, hσm, τ, hτm, eq_of_frame hc e.symm (by rw [he, ← e, hgT τ hτm])⟩
theorem exists_meet_disk {S T : ℝ → R2d} {σ₀ σ₁ τ₀ τ₁ ρ : ℝ} {o c : R2d} (hc : ‖c‖ = 1) (hσ : σ₀ ≤ σ₁)
    (hτ : τ₀ < τ₁) (hS : ContinuousOn S (Icc σ₀ σ₁)) (hT : ContinuousOn T (Icc τ₀ τ₁))
    (hmono : StrictMonoOn (fun τ => (inner ℝ c (T τ) : ℝ)) (Icc τ₀ τ₁))
    (hSd : ∀ σ ∈ Icc σ₀ σ₁, dist (S σ) o ≤ ρ) (hTd : ∀ τ ∈ Icc τ₀ τ₁, dist (T τ) o ≤ ρ)
    (hA : dist (T τ₀) o = ρ) (hB : dist (T τ₁) o = ρ) (hP : dist (S σ₀) o = ρ) (hQ : dist (S σ₁) o = ρ)
    (hside : cross (T τ₁ - T τ₀) (S σ₀ - T τ₀) * cross (T τ₁ - T τ₀) (S σ₁ - T τ₀) < 0) :
    ∃ σ ∈ Icc σ₀ σ₁, ∃ τ ∈ Icc τ₀ τ₁, S σ = T τ := by
  rcases mul_neg_iff.1 hside with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact exists_meet_disk_aux hc hσ hτ hS hT hmono hSd hTd hA hB hP hQ h0 h1
  ·
    have hmem : ∀ σ ∈ Icc σ₀ σ₁, σ₀ + σ₁ - σ ∈ Icc σ₀ σ₁ := fun σ h => ⟨by linarith [h.2], by linarith [h.1]⟩
    have e0 : σ₀ + σ₁ - σ₀ = σ₁ := by ring
    have e1 : σ₀ + σ₁ - σ₁ = σ₀ := by ring
    obtain ⟨σ, h, τ, h', e⟩ := exists_meet_disk_aux (S := fun σ => S (σ₀ + σ₁ - σ)) hc hσ hτ
      (hS.comp (by fun_prop) hmem) hT hmono (fun σ h => hSd _ (hmem σ h)) hTd hA hB
      (by simp only [e0]; exact hQ) (by simp only [e1]; exact hP)
      (by simp only [e0]; exact h1) (by simp only [e1]; exact h0)
    exact ⟨_, hmem σ h, τ, h', e⟩
section
variable (hX : Erdos99.IsSeparated X) (htri : ¬ Erdos99.HasUnitTriangle X)
include hX htri
theorem DartChain.share_of_graph {s t : ℕ → R2d × R2d} {n m : ℕ} (hs : DartChain X s n) (ht : DartChain X t m)
    (hm : 1 ≤ m) {σ₀ σ₁ : ℝ} (h0 : 0 ≤ σ₀) (hσ : σ₀ ≤ σ₁) (h1 : σ₁ ≤ n) (c : R2d) {g : ℝ → ℝ} (hg : Continuous g)
    (hon : ∀ σ ∈ Icc σ₀ σ₁, cross c (midline s σ) = g (inner ℝ c (midline s σ)) →
      ∃ τ ∈ Icc 0 (m : ℝ), midline s σ = midline t τ)
    (hstart : g (inner ℝ c (midline s σ₀)) < cross c (midline s σ₀))
    (hstop : cross c (midline s σ₁) < g (inner ℝ c (midline s σ₁))) : ShareRhombus s n t m := by
  obtain ⟨σ, h, e⟩ := exists_eq_graph hσ ((continuousOn_midline s n).mono (Icc_subset_Icc h0 h1)) c hg hstart hstop
  obtain ⟨τ, hτ, e'⟩ := hon σ (Ioo_subset_Icc_self h) e
  exact hs.share_of_meet hX htri ht hm (h0.trans_lt h.1) (h.2.trans_le h1) hτ.1 hτ.2 e'
theorem DartChain.share_of_over {s t : ℕ → R2d × R2d} {n m : ℕ} (hs : DartChain X s n) (ht : DartChain X t m)
    (hm : 1 ≤ m) {σ₀ σ₁ τ₀ τ₁ : ℝ} (h0 : 0 ≤ σ₀) (hσ : σ₀ ≤ σ₁) (h1 : σ₁ ≤ n) (h0' : 0 ≤ τ₀) (hτ : τ₀ ≤ τ₁)
    (h1' : τ₁ ≤ m) {c : R2d} (hc : ‖c‖ = 1)
    (hmono : StrictMonoOn (fun τ => (inner ℝ c (midline t τ) : ℝ)) (Icc τ₀ τ₁))
    (hover : ∀ σ ∈ Icc σ₀ σ₁,
      (inner ℝ c (midline s σ) : ℝ) ∈ Icc (inner ℝ c (midline t τ₀) : ℝ) (inner ℝ c (midline t τ₁)))
    (hstart : ∀ τ ∈ Icc τ₀ τ₁, (inner ℝ c (midline t τ) : ℝ) = inner ℝ c (midline s σ₀) →
      cross c (midline t τ) < cross c (midline s σ₀))
    (hstop : ∀ τ ∈ Icc τ₀ τ₁, (inner ℝ c (midline t τ) : ℝ) = inner ℝ c (midline s σ₁) →
      cross c (midline s σ₁) < cross c (midline t τ)) : ShareRhombus s n t m := by
  obtain ⟨σ, h, τ, h', e⟩ := exists_meet_over hc hσ hτ ((continuousOn_midline s n).mono (Icc_subset_Icc h0 h1))
    ((continuousOn_midline t m).mono (Icc_subset_Icc h0' h1')) hmono hover hstart hstop
  exact hs.share_of_meet hX htri ht hm (h0.trans_lt h.1) (h.2.trans_le h1) (h0'.trans h'.1) (h'.2.trans h1') e
theorem DartChain.share_of_disk {s t : ℕ → R2d × R2d} {n m : ℕ} (hs : DartChain X s n) (ht : DartChain X t m)
    (hm : 1 ≤ m) {σ₀ σ₁ τ₀ τ₁ ρ : ℝ} (h0 : 0 ≤ σ₀) (hσ : σ₀ ≤ σ₁) (h1 : σ₁ ≤ n) (h0' : 0 ≤ τ₀) (hτ : τ₀ < τ₁)
    (h1' : τ₁ ≤ m) {o c : R2d} (hc : ‖c‖ = 1)
    (hmono : StrictMonoOn (fun τ => (inner ℝ c (midline t τ) : ℝ)) (Icc τ₀ τ₁))
    (hSd : ∀ σ ∈ Icc σ₀ σ₁, dist (midline s σ) o ≤ ρ) (hTd : ∀ τ ∈ Icc τ₀ τ₁, dist (midline t τ) o ≤ ρ)
    (hA : dist (midline t τ₀) o = ρ) (hB : dist (midline t τ₁) o = ρ)
    (hP : dist (midline s σ₀) o = ρ) (hQ : dist (midline s σ₁) o = ρ)
    (hside : cross (midline t τ₁ - midline t τ₀) (midline s σ₀ - midline t τ₀) *
      cross (midline t τ₁ - midline t τ₀) (midline s σ₁ - midline t τ₀) < 0)
    (hend0 : σ₀ = 0 → ∀ τ ∈ Icc τ₀ τ₁, midline s σ₀ ≠ midline t τ)
    (hend1 : σ₁ = n → ∀ τ ∈ Icc τ₀ τ₁, midline s σ₁ ≠ midline t τ) : ShareRhombus s n t m := by
  obtain ⟨σ, h, τ, h', e⟩ := exists_meet_disk hc hσ hτ ((continuousOn_midline s n).mono (Icc_subset_Icc h0 h1))
    ((continuousOn_midline t m).mono (Icc_subset_Icc h0' h1')) hmono hSd hTd hA hB hP hQ hside
  have p0 : 0 < σ := by
    refine lt_of_le_of_ne (h0.trans h.1) fun h2 => ?_
    have e0 : σ₀ = 0 := le_antisymm (h2 ▸ h.1) h0
    exact hend0 e0 τ h' (by rw [e0, h2]; exact e)
  have p1 : σ < n := by
    refine lt_of_le_of_ne (h.2.trans h1) fun h2 => ?_
    have e1 : σ₁ = n := le_antisymm h1 (h2 ▸ h.2)
    exact hend1 e1 τ h' (by rw [e1, ← h2]; exact e)
  exact hs.share_of_meet hX htri ht hm p0 p1 (h0'.trans h'.1) (h'.2.trans h1') e
theorem IsStrip.share_of_over {p q : R2d × R2d} (hq : IsStrip X q) {σ₀ σ₁ τ₀ τ₁ : ℝ}
    (h0 : 0 ≤ σ₀) (hσ : σ₀ ≤ σ₁) (h1 : σ₁ ≤ hopLen X p) (h0' : 0 ≤ τ₀) (hτ : τ₀ ≤ τ₁)
    (h1' : τ₁ ≤ hopLen X q) {c : R2d} (hc : ‖c‖ = 1)
    (hmono : StrictMonoOn (fun τ => (inner ℝ c (midline (dart X q) τ) : ℝ)) (Icc τ₀ τ₁))
    (hover : ∀ σ ∈ Icc σ₀ σ₁, (inner ℝ c (midline (dart X p) σ) : ℝ) ∈
      Icc (inner ℝ c (midline (dart X q) τ₀) : ℝ) (inner ℝ c (midline (dart X q) τ₁)))
    (hstart : ∀ τ ∈ Icc τ₀ τ₁, (inner ℝ c (midline (dart X q) τ) : ℝ) = inner ℝ c (midline (dart X p) σ₀) →
      cross c (midline (dart X q) τ) < cross c (midline (dart X p) σ₀))
    (hstop : ∀ τ ∈ Icc τ₀ τ₁, (inner ℝ c (midline (dart X q) τ) : ℝ) = inner ℝ c (midline (dart X p) σ₁) →
      cross c (midline (dart X p) σ₁) < cross c (midline (dart X q) τ)) :
    ShareRhombus (dart X p) (hopLen X p) (dart X q) (hopLen X q) :=
  (dartChain_strip X p).share_of_over hX htri (dartChain_strip X q) hq.one_le_hopLen h0 hσ h1 h0' hτ h1' hc hmono
    hover hstart hstop
theorem IsStrip.share_of_disk {p q : R2d × R2d} (hp : IsStrip X p) (hq : IsStrip X q) {σ₀ σ₁ τ₀ τ₁ ρ : ℝ}
    (h0 : 0 ≤ σ₀) (hσ : σ₀ ≤ σ₁) (h1 : σ₁ ≤ hopLen X p) (h0' : 0 ≤ τ₀) (hτ : τ₀ < τ₁)
    (h1' : τ₁ ≤ hopLen X q) {o c : R2d} (hc : ‖c‖ = 1)
    (hmono : StrictMonoOn (fun τ => (inner ℝ c (midline (dart X q) τ) : ℝ)) (Icc τ₀ τ₁))
    (hSd : ∀ σ ∈ Icc σ₀ σ₁, dist (midline (dart X p) σ) o ≤ ρ)
    (hTd : ∀ τ ∈ Icc τ₀ τ₁, dist (midline (dart X q) τ) o ≤ ρ)
    (hA : dist (midline (dart X q) τ₀) o = ρ) (hB : dist (midline (dart X q) τ₁) o = ρ)
    (hP : dist (midline (dart X p) σ₀) o = ρ) (hQ : dist (midline (dart X p) σ₁) o = ρ)
    (hside : cross (midline (dart X q) τ₁ - midline (dart X q) τ₀) (midline (dart X p) σ₀ - midline (dart X q) τ₀) *
      cross (midline (dart X q) τ₁ - midline (dart X q) τ₀) (midline (dart X p) σ₁ - midline (dart X q) τ₀) < 0) :
    ShareRhombus (dart X p) (hopLen X p) (dart X q) (hopLen X q) := by
  obtain ⟨σ, h, τ, h', e⟩ := exists_meet_disk hc hσ hτ
    ((continuousOn_midline (dart X p) (hopLen X p)).mono (Icc_subset_Icc h0 h1))
    ((continuousOn_midline (dart X q) (hopLen X q)).mono (Icc_subset_Icc h0' h1')) hmono hSd hTd hA hB hP hQ hside
  exact hp.share_of_meet hX htri hq ⟨h0.trans h.1, h.2.trans h1⟩ ⟨h0'.trans h'.1, h'.2.trans h1'⟩ e
end
end
end E99Hoop.SecOne
end

section -- Erdos99Lean.Counts
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem sym2_forall_mem (S : Finset R2d) (p q : R2d) :
    (∀ x ∈ s(p, q), x ∈ S) ↔ p ∈ S ∧ q ∈ S := by
  constructor
  · intro h
    exact ⟨h p (Sym2.mem_mk_left p q), h q (Sym2.mem_mk_right p q)⟩
  · rintro ⟨hp, hq⟩ x hx
    rcases Sym2.mem_iff.1 hx with h | h
    · rw [h]
      exact hp
    · rw [h]
      exact hq
theorem sym2_exists_mem (S : Finset R2d) (p q : R2d) :
    (∃ x ∈ s(p, q), x ∈ S) ↔ p ∈ S ∨ q ∈ S := by
  constructor
  · rintro ⟨x, hx, hxS⟩
    rcases Sym2.mem_iff.1 hx with h | h
    · rw [h] at hxS
      exact Or.inl hxS
    · rw [h] at hxS
      exact Or.inr hxS
  · rintro (h | h)
    · exact ⟨p, Sym2.mem_mk_left p q, h⟩
    · exact ⟨q, Sym2.mem_mk_right p q, h⟩
theorem sym2_exists_not_mem (S : Finset R2d) (p q : R2d) :
    (∃ x ∈ s(p, q), x ∉ S) ↔ p ∉ S ∨ q ∉ S := by
  constructor
  · rintro ⟨x, hx, hxS⟩
    rcases Sym2.mem_iff.1 hx with h | h
    · rw [h] at hxS
      exact Or.inl hxS
    · rw [h] at hxS
      exact Or.inr hxS
  · rintro (h | h)
    · exact ⟨p, Sym2.mem_mk_left p q, h⟩
    · exact ⟨q, Sym2.mem_mk_right p q, h⟩
noncomputable def unitEdges (A : Finset R2d) : Finset (Sym2 R2d) :=
  (unitPairs A).image (fun z => s(z.1, z.2))
theorem mk_mem_unitEdges (A : Finset R2d) (p q : R2d) :
    s(p, q) ∈ unitEdges A ↔ p ∈ A ∧ q ∈ A ∧ dist p q = 1 := by
  unfold unitEdges
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, hzpq⟩
    have hz' := (mem_unitPairs A z.1 z.2).1 hz
    rcases Sym2.eq_iff.mp hzpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
      exact hz'
    · rw [← h1, ← h2]
      exact ⟨hz'.2.1, hz'.1, by rw [dist_comm]; exact hz'.2.2⟩
  · intro h
    exact ⟨(p, q), (mem_unitPairs A p q).2 h, rfl⟩
theorem exists_rep_of_mem_unitEdges (A : Finset R2d) (e : Sym2 R2d) (he : e ∈ unitEdges A) :
    ∃ p q : R2d, e = s(p, q) ∧ p ∈ A ∧ q ∈ A ∧ dist p q = 1 := by
  unfold unitEdges at he
  obtain ⟨z, hz, hze⟩ := Finset.mem_image.1 he
  exact ⟨z.1, z.2, hze.symm, (mem_unitPairs A z.1 z.2).1 hz⟩
theorem unitEdges_eq_factory (A : Finset R2d) : unitEdges A = Erdos99.unitEdges A := by
  ext e
  unfold unitEdges unitPairs Erdos99.unitEdges
  simp only [Finset.mem_image, Finset.mem_filter]
noncomputable def edgesWithin (A S : Finset R2d) : Finset (Sym2 R2d) :=
  (unitEdges A).filter (fun e => ∀ x ∈ e, x ∈ S)
noncomputable def edgesLeaving (A S : Finset R2d) : Finset (Sym2 R2d) :=
  (unitEdges A).filter (fun e => (∃ x ∈ e, x ∈ S) ∧ ∃ x ∈ e, x ∉ S)
noncomputable def edgesMeeting (A S : Finset R2d) : Finset (Sym2 R2d) :=
  (unitEdges A).filter (fun e => ∃ x ∈ e, x ∈ S)
theorem edgesWithin_subset (A S : Finset R2d) : edgesWithin A S ⊆ unitEdges A :=
  Finset.filter_subset _ _
theorem edgesLeaving_subset (A S : Finset R2d) : edgesLeaving A S ⊆ unitEdges A :=
  Finset.filter_subset _ _
theorem edgesMeeting_subset (A S : Finset R2d) : edgesMeeting A S ⊆ unitEdges A :=
  Finset.filter_subset _ _
theorem mk_mem_edgesWithin (A S : Finset R2d) (p q : R2d) :
    s(p, q) ∈ edgesWithin A S ↔ (p ∈ A ∧ q ∈ A ∧ dist p q = 1) ∧ p ∈ S ∧ q ∈ S := by
  unfold edgesWithin
  rw [Finset.mem_filter, mk_mem_unitEdges, sym2_forall_mem S p q]
theorem mk_mem_edgesLeaving (A S : Finset R2d) (p q : R2d) :
    s(p, q) ∈ edgesLeaving A S ↔
      (p ∈ A ∧ q ∈ A ∧ dist p q = 1) ∧ ((p ∈ S ∧ q ∉ S) ∨ (p ∉ S ∧ q ∈ S)) := by
  unfold edgesLeaving
  rw [Finset.mem_filter, mk_mem_unitEdges, sym2_exists_mem S p q, sym2_exists_not_mem S p q]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hp | hq, hp' | hq'⟩
    · exact absurd hp hp'
    · exact Or.inl ⟨hp, hq'⟩
    · exact Or.inr ⟨hp', hq⟩
    · exact absurd hq hq'
  · rintro (⟨hp, hq⟩ | ⟨hp, hq⟩)
    · exact ⟨Or.inl hp, Or.inr hq⟩
    · exact ⟨Or.inr hq, Or.inl hp⟩
theorem mk_mem_edgesMeeting (A S : Finset R2d) (p q : R2d) :
    s(p, q) ∈ edgesMeeting A S ↔ (p ∈ A ∧ q ∈ A ∧ dist p q = 1) ∧ (p ∈ S ∨ q ∈ S) := by
  unfold edgesMeeting
  rw [Finset.mem_filter, mk_mem_unitEdges, sym2_exists_mem S p q]
theorem card_edgesMeeting (A S : Finset R2d) :
    (edgesMeeting A S).card = (edgesWithin A S).card + (edgesLeaving A S).card := by
  have hdisj : Disjoint (edgesWithin A S) (edgesLeaving A S) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨p, q, hpq, -⟩ := exists_rep_of_mem_unitEdges A e (edgesWithin_subset A S h1)
    rw [hpq, mk_mem_edgesWithin] at h1
    rw [hpq, mk_mem_edgesLeaving] at h2
    obtain ⟨-, hp, hq⟩ := h1
    rcases h2.2 with ⟨-, hq'⟩ | ⟨hp', -⟩
    · exact hq' hq
    · exact hp' hp
  have hunion : edgesMeeting A S = edgesWithin A S ∪ edgesLeaving A S := by
    ext e
    rw [Finset.mem_union]
    by_cases he : e ∈ unitEdges A
    · obtain ⟨p, q, hpq, -⟩ := exists_rep_of_mem_unitEdges A e he
      rw [hpq, mk_mem_edgesMeeting, mk_mem_edgesWithin, mk_mem_edgesLeaving]
      constructor
      · rintro ⟨h, hor⟩
        by_cases hp : p ∈ S
        · by_cases hq : q ∈ S
          · exact Or.inl ⟨h, hp, hq⟩
          · exact Or.inr ⟨h, Or.inl ⟨hp, hq⟩⟩
        · exact Or.inr ⟨h, Or.inr ⟨hp, hor.resolve_left hp⟩⟩
      · rintro (⟨h, hp, -⟩ | ⟨h, ⟨hp, -⟩ | ⟨-, hq⟩⟩)
        · exact ⟨h, Or.inl hp⟩
        · exact ⟨h, Or.inl hp⟩
        · exact ⟨h, Or.inr hq⟩
    · constructor
      · intro h
        exact absurd (edgesMeeting_subset A S h) he
      · rintro (h | h)
        · exact absurd (edgesWithin_subset A S h) he
        · exact absurd (edgesLeaving_subset A S h) he
  rw [hunion, Finset.card_union_of_disjoint hdisj]
noncomputable def pairsWithin (A S : Finset R2d) : Finset (R2d × R2d) :=
  (unitPairs A).filter (fun z => z.1 ∈ S ∧ z.2 ∈ S)
noncomputable def pairsLeaving (A S : Finset R2d) : Finset (R2d × R2d) :=
  (unitPairs A).filter (fun z => z.1 ∈ S ∧ z.2 ∉ S)
theorem mem_pairsWithin (A S : Finset R2d) (p q : R2d) :
    (p, q) ∈ pairsWithin A S ↔ (p ∈ A ∧ q ∈ A ∧ dist p q = 1) ∧ p ∈ S ∧ q ∈ S := by
  simp only [pairsWithin, Finset.mem_filter, mem_unitPairs]
theorem mem_pairsLeaving (A S : Finset R2d) (p q : R2d) :
    (p, q) ∈ pairsLeaving A S ↔ (p ∈ A ∧ q ∈ A ∧ dist p q = 1) ∧ p ∈ S ∧ q ∉ S := by
  simp only [pairsLeaving, Finset.mem_filter, mem_unitPairs]
theorem card_pairsWithin (A S : Finset R2d) :
    (pairsWithin A S).card = 2 * (edgesWithin A S).card := by
  have hmaps : ∀ z ∈ pairsWithin A S, s(z.1, z.2) ∈ edgesWithin A S := by
    intro z hz
    exact (mk_mem_edgesWithin A S z.1 z.2).2 ((mem_pairsWithin A S z.1 z.2).1 hz)
  have hcount := Finset.card_eq_sum_card_fiberwise
    (f := fun z : R2d × R2d => s(z.1, z.2)) (s := pairsWithin A S) (t := edgesWithin A S) hmaps
  rw [hcount, Finset.sum_const_nat (m := 2), mul_comm]
  intro e he
  obtain ⟨p, q, hpq, -⟩ := exists_rep_of_mem_unitEdges A e (edgesWithin_subset A S he)
  rw [hpq] at he ⊢
  obtain ⟨h, hp, hq⟩ := (mk_mem_edgesWithin A S p q).1 he
  have hne : p ≠ q := by
    intro hEq
    have hd := h.2.2
    rw [hEq, dist_self] at hd
    exact zero_ne_one hd
  rw [Finset.card_eq_two]
  refine ⟨(p, q), (q, p), fun hEq => hne (Prod.mk.inj hEq).1, ?_⟩
  ext z
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨-, hz⟩
    have hz' : s(z.1, z.2) = s(p, q) := hz
    rcases Sym2.eq_iff.mp hz' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Prod.ext h1 h2)
  · rintro (hz | hz)
    · rw [hz]
      exact ⟨(mem_pairsWithin A S p q).2 ⟨h, hp, hq⟩, rfl⟩
    · rw [hz]
      exact ⟨(mem_pairsWithin A S q p).2
        ⟨⟨h.2.1, h.1, by rw [dist_comm]; exact h.2.2⟩, hq, hp⟩, Sym2.eq_swap⟩
theorem card_pairsLeaving (A S : Finset R2d) :
    (pairsLeaving A S).card = (edgesLeaving A S).card := by
  refine Finset.card_bij (fun z _ => s(z.1, z.2)) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hz1, hz2, hz3⟩ := (mem_pairsLeaving A S z.1 z.2).1 hz
    exact (mk_mem_edgesLeaving A S z.1 z.2).2 ⟨hz1, Or.inl ⟨hz2, hz3⟩⟩
  · intro z hz z' hz' heq
    have heq' : s(z.1, z.2) = s(z'.1, z'.2) := heq
    obtain ⟨-, hz2, -⟩ := (mem_pairsLeaving A S z.1 z.2).1 hz
    obtain ⟨-, -, hz3'⟩ := (mem_pairsLeaving A S z'.1 z'.2).1 hz'
    rcases Sym2.eq_iff.mp heq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · rw [h1] at hz2
      exact absurd hz2 hz3'
  · intro e he
    obtain ⟨p, q, hpq, -⟩ := exists_rep_of_mem_unitEdges A e (edgesLeaving_subset A S he)
    rw [hpq] at he ⊢
    obtain ⟨h, hor⟩ := (mk_mem_edgesLeaving A S p q).1 he
    rcases hor with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact ⟨(p, q), (mem_pairsLeaving A S p q).2 ⟨h, hp, hq⟩, rfl⟩
    · exact ⟨(q, p), (mem_pairsLeaving A S q p).2
        ⟨⟨h.2.1, h.1, by rw [dist_comm]; exact h.2.2⟩, hq, hp⟩, Sym2.eq_swap⟩
theorem sum_unitDegree_eq_pairs (A S : Finset R2d) (hS : S ⊆ A) :
    ∑ p ∈ S, unitDegree A p = (pairsWithin A S).card + (pairsLeaving A S).card := by
  have hO : (pairsWithin A S).card + (pairsLeaving A S).card =
      ((unitPairs A).filter (fun z => z.1 ∈ S)).card := by
    have h1 : pairsWithin A S =
        ((unitPairs A).filter (fun z => z.1 ∈ S)).filter (fun z => z.2 ∈ S) := by
      ext z
      simp only [pairsWithin, Finset.mem_filter, and_assoc]
    have h2 : pairsLeaving A S =
        ((unitPairs A).filter (fun z => z.1 ∈ S)).filter (fun z => ¬ z.2 ∈ S) := by
      ext z
      simp only [pairsLeaving, Finset.mem_filter, and_assoc]
    rw [h1, h2]
    exact Finset.card_filter_add_card_filter_not _
  rw [hO]
  have hmaps : ∀ z ∈ (unitPairs A).filter (fun z => z.1 ∈ S), z.1 ∈ S :=
    fun z hz => (Finset.mem_filter.1 hz).2
  have hcount := Finset.card_eq_sum_card_fiberwise (f := fun z : R2d × R2d => z.1)
    (s := (unitPairs A).filter (fun z => z.1 ∈ S)) (t := S) hmaps
  rw [hcount]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  unfold unitDegree
  refine Finset.card_bij (fun q _ => (p, q)) ?_ ?_ ?_
  · intro q hq
    obtain ⟨hqA, hpq⟩ := Finset.mem_filter.1 hq
    exact Finset.mem_filter.2
      ⟨Finset.mem_filter.2 ⟨(mem_unitPairs A p q).2 ⟨hS hp, hqA, hpq⟩, hp⟩, rfl⟩
  · intro a _ b _ hab
    exact (Prod.mk.inj hab).2
  · intro z hz
    obtain ⟨hz1, hzp⟩ := Finset.mem_filter.1 hz
    obtain ⟨hz2, -⟩ := Finset.mem_filter.1 hz1
    obtain ⟨-, hzA, hzd⟩ := (mem_unitPairs A z.1 z.2).1 hz2
    have hzp' : z.1 = p := hzp
    rw [hzp'] at hzd
    exact ⟨z.2, Finset.mem_filter.2 ⟨hzA, hzd⟩, Prod.ext hzp'.symm rfl⟩
theorem sum_unitDegree (A S : Finset R2d) (hS : S ⊆ A) :
    ∑ p ∈ S, unitDegree A p = 2 * (edgesWithin A S).card + (edgesLeaving A S).card := by
  rw [sum_unitDegree_eq_pairs A S hS, card_pairsWithin, card_pairsLeaving]
end Erdos99Lean
end

section -- Erdos99Lean.Hinge
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
noncomputable def rot90 (u : R2d) : R2d := WithLp.toLp 2 ![-u 1, u 0]
theorem rot90_apply_zero (u : R2d) : rot90 u 0 = -u 1 := by simp [rot90]
theorem rot90_apply_one (u : R2d) : rot90 u 1 = u 0 := by simp [rot90]
theorem inner_rot90_self (u : R2d) : inner ℝ u (rot90 u) = 0 := by
  rw [E99.Skeleton.inner_eq_coord, rot90_apply_zero, rot90_apply_one]
  ring
theorem rot90_ne_zero {u : R2d} (hu : u ≠ 0) : rot90 u ≠ 0 := by
  intro h
  apply hu
  have h0 : rot90 u 0 = 0 := by rw [h]; simp
  have h1 : rot90 u 1 = 0 := by rw [h]; simp
  rw [rot90_apply_zero, neg_eq_zero] at h0
  rw [rot90_apply_one] at h1
  ext i
  fin_cases i
  · simpa using h1
  · simpa using h0
noncomputable def cutVel (H : Finset R2d) (c : R2d) (x : R2d) : R2d := if x ∈ H then c else 0
theorem cutVel_of_mem {H : Finset R2d} {c x : R2d} (h : x ∈ H) : cutVel H c x = c := if_pos h
theorem cutVel_of_not_mem {H : Finset R2d} {c x : R2d} (h : x ∉ H) : cutVel H c x = 0 := if_neg h
noncomputable def cutMove (H : Finset R2d) (e : R2d) (x : R2d) : R2d := if x ∈ H then x + e else x
theorem cutMove_of_mem {H : Finset R2d} {e x : R2d} (h : x ∈ H) : cutMove H e x = x + e := if_pos h
theorem cutMove_of_not_mem {H : Finset R2d} {e x : R2d} (h : x ∉ H) : cutMove H e x = x :=
  if_neg h
theorem cutVel_inner_unit {A H : Finset R2d} {u c : R2d}
    (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u) (hc : inner ℝ u c = 0) :
    ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → inner ℝ (p - q) (cutVel H c p - cutVel H c q) = 0 := by
  intro p hp q hq hpq
  by_cases hpH : p ∈ H <;> by_cases hqH : q ∈ H
  · rw [cutVel_of_mem hpH, cutVel_of_mem hqH, sub_self, inner_zero_right]
  · rw [cutVel_of_mem hpH, cutVel_of_not_mem hqH, sub_zero, hcut p hpH q hq hqH hpq, hc]
  · have h := hcut q hqH p hp hpH (by rw [dist_comm]; exact hpq)
    have h' : p - q = -u := by rw [← h, neg_sub]
    rw [cutVel_of_not_mem hpH, cutVel_of_mem hqH, zero_sub, h', inner_neg_neg, hc]
  · rw [cutVel_of_not_mem hpH, cutVel_of_not_mem hqH, sub_self, inner_zero_right]
theorem exists_rung_ne {A H : Finset R2d} {u : R2d}
    (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) :
    u ≠ 0 ∧ ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1 ∧ p - q = u := by
  obtain ⟨p, hp, q, hq, hqH, hpq⟩ := hrung
  have hu : p - q = u := hcut p hp q hq hqH hpq
  refine ⟨?_, p, hp, q, hq, hqH, hpq, hu⟩
  intro h0
  rw [h0, sub_eq_zero] at hu
  rw [hu, dist_self] at hpq
  exact zero_ne_one hpq
theorem IsNormalForm.exists_diam_cross {A H : Finset R2d} (hA : IsNormalForm A) (hHA : H ⊆ A)
    {u : R2d} (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) :
    ∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set R2d) := by
  by_contra hno
  push Not at hno
  obtain ⟨hu0, p, hp, q, hq, hqH, hpq, -⟩ := exists_rung_ne hcut hrung
  have hunit : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 →
      0 ≤ inner ℝ (x - y) (cutVel H (rot90 u) x - cutVel H (rot90 u) y) :=
    fun x hx y hy hxy => (cutVel_inner_unit hcut (inner_rot90_self u) x hx y hy hxy).ge
  have hdiam : ∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set R2d) →
      cutVel H (rot90 u) x = cutVel H (rot90 u) y := by
    intro x hx y hy hxy
    by_cases hxH : x ∈ H <;> by_cases hyH : y ∈ H
    · rw [cutVel_of_mem hxH, cutVel_of_mem hyH]
    · exact (hno x hxH y hy hyH hxy).elim
    · exact (hno y hyH x hx hxH (by rw [dist_comm]; exact hxy)).elim
    · rw [cutVel_of_not_mem hxH, cutVel_of_not_mem hyH]
  have key := hA (cutVel H (rot90 u)) hunit hdiam p (hHA hp) q hq hpq
  rw [cutVel_of_mem hp, cutVel_of_not_mem hqH] at key
  exact rot90_ne_zero hu0 key
theorem dist_cutMove_cases (H : Finset R2d) (e p q : R2d) :
    (p ∈ H ∧ q ∉ H ∧ dist (cutMove H e p) (cutMove H e q) = ‖p - q + e‖) ∨
    (p ∉ H ∧ q ∈ H ∧ dist (cutMove H e p) (cutMove H e q) = ‖q - p + e‖) ∨
    ((p ∈ H ↔ q ∈ H) ∧ dist (cutMove H e p) (cutMove H e q) = dist p q) := by
  by_cases hp : p ∈ H <;> by_cases hq : q ∈ H
  · right; right
    refine ⟨iff_of_true hp hq, ?_⟩
    rw [cutMove_of_mem hp, cutMove_of_mem hq, dist_add_right]
  · left
    refine ⟨hp, hq, ?_⟩
    rw [cutMove_of_mem hp, cutMove_of_not_mem hq, dist_eq_norm]
    congr 1
    abel
  · right; left
    refine ⟨hp, hq, ?_⟩
    rw [cutMove_of_not_mem hp, cutMove_of_mem hq, dist_comm, dist_eq_norm]
    congr 1
    abel
  · right; right
    refine ⟨iff_of_false hp hq, ?_⟩
    rw [cutMove_of_not_mem hp, cutMove_of_not_mem hq]
noncomputable def flexSlack (D : ℝ) (p q : R2d) : ℝ :=
  min (if dist p q = 1 then 1 else dist p q - 1) (if dist p q < D then D - dist p q else 1)
theorem flexSlack_pos (D : ℝ) {p q : R2d} (h1 : 1 ≤ dist p q) : 0 < flexSlack D p q := by
  unfold flexSlack
  apply lt_min
  · by_cases h : dist p q = 1
    · rw [if_pos h]
      norm_num
    · rw [if_neg h]
      have : 1 < dist p q := lt_of_le_of_ne h1 (Ne.symm h)
      linarith
  · by_cases h : dist p q < D
    · rw [if_pos h]
      linarith
    · rw [if_neg h]
      norm_num
theorem flex_cross {u w p q : R2d} {D : ℝ} (hw : ‖w‖ = 1) (hunit : dist p q = 1 → p - q = u)
    (hsmall : dist w u < flexSlack D p q) :
    1 ≤ ‖p - q + (w - u)‖ ∧ (‖p - q + (w - u)‖ = 1 ↔ dist p q = 1) ∧
      (dist p q < D → ‖p - q + (w - u)‖ < D) := by
  have he : ‖w - u‖ = dist w u := (dist_eq_norm w u).symm
  have hup : ‖p - q + (w - u)‖ ≤ dist p q + dist w u := by
    rw [dist_eq_norm p q, ← he]
    exact norm_add_le _ _
  have hlo : dist p q - dist w u ≤ ‖p - q + (w - u)‖ := by
    have h := norm_sub_le (p - q + (w - u)) (w - u)
    rw [add_sub_cancel_right, he, ← dist_eq_norm p q] at h
    linarith
  unfold flexSlack at hsmall
  obtain ⟨hs1, hs2⟩ := lt_min_iff.1 hsmall
  by_cases h1 : dist p q = 1
  · have hw' : p - q + (w - u) = w := by rw [hunit h1]; abel
    rw [hw', hw]
    refine ⟨le_refl _, iff_of_true rfl h1, fun hD => ?_⟩
    rw [h1] at hD
    exact hD
  · rw [if_neg h1] at hs1
    have hgt : 1 < ‖p - q + (w - u)‖ := by linarith
    refine ⟨hgt.le, iff_of_false (ne_of_gt hgt) h1, fun hD => ?_⟩
    rw [if_pos hD] at hs2
    linarith
theorem exists_flex {A H : Finset R2d} (hHA : H ⊆ A) {u : R2d}
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u) :
    ∃ δ > 0, ∀ w : R2d, ‖w‖ = 1 → dist w u < δ →
      Set.InjOn (cutMove H (w - u)) (A : Set R2d) ∧
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist (cutMove H (w - u) p) (cutMove H (w - u) q)) ∧
      (∀ p ∈ A, ∀ q ∈ A,
        dist (cutMove H (w - u) p) (cutMove H (w - u) q) = 1 ↔ dist p q = 1) ∧
      (∀ p ∈ A, ∀ q ∈ A, dist p q < Metric.diam (A : Set R2d) →
        dist (cutMove H (w - u) p) (cutMove H (w - u) q) < Metric.diam (A : Set R2d)) ∧
      (∀ p ∈ A, ∀ q ∈ A, (p ∈ H ↔ q ∈ H) →
        dist (cutMove H (w - u) p) (cutMove H (w - u) q) = dist p q) := by
  set D := Metric.diam (A : Set R2d)
  have hne : ∀ p ∈ H, ∀ q, q ∉ H → p ≠ q := fun p hp q hqH h => hqH (h ▸ hp)
  have hgpos : ∀ z ∈ H ×ˢ (A \ H), 0 < flexSlack D z.1 z.2 := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_product.1 hz
    obtain ⟨hz2A, hz2H⟩ := Finset.mem_sdiff.1 hz2
    exact flexSlack_pos D (hsep z.1 (hHA hz1) z.2 hz2A (hne z.1 hz1 z.2 hz2H))
  set S : Finset ℝ := insert (1 : ℝ) ((H ×ˢ (A \ H)).image (fun z => flexSlack D z.1 z.2))
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hSne, ?_, ?_⟩
  · show 0 < S.min' hSne
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with h | h
    · rw [h]
      norm_num
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact hgpos z hz
  intro w hw hwu
  have hcross : ∀ p ∈ H, ∀ q ∈ A, q ∉ H →
      1 ≤ ‖p - q + (w - u)‖ ∧ (‖p - q + (w - u)‖ = 1 ↔ dist p q = 1) ∧
        (dist p q < D → ‖p - q + (w - u)‖ < D) := by
    intro p hp q hq hqH
    have hmem : (p, q) ∈ H ×ˢ (A \ H) := Finset.mem_product.2 ⟨hp, Finset.mem_sdiff.2 ⟨hq, hqH⟩⟩
    have hle : S.min' hSne ≤ flexSlack D p q :=
      Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem (fun z : R2d × R2d => flexSlack D z.1 z.2) hmem))
    exact flex_cross hw (hcut p hp q hq hqH) (lt_of_lt_of_le hwu hle)
  have hsep' : ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
      1 ≤ dist (cutMove H (w - u) p) (cutMove H (w - u) q) := by
    intro p hp q hq hne
    rcases dist_cutMove_cases H (w - u) p q with ⟨hpH, hqH, h⟩ | ⟨hpH, hqH, h⟩ | ⟨_, h⟩
    · rw [h]
      exact (hcross p hpH q hq hqH).1
    · rw [h]
      exact (hcross q hqH p hp hpH).1
    · rw [h]
      exact hsep p hp q hq hne
  refine ⟨?_, hsep', ?_, ?_, ?_⟩
  · intro p hp q hq hfpq
    by_contra hne
    have h := hsep' p hp q hq hne
    rw [hfpq, dist_self] at h
    linarith
  · intro p hp q hq
    rcases dist_cutMove_cases H (w - u) p q with ⟨hpH, hqH, h⟩ | ⟨hpH, hqH, h⟩ | ⟨_, h⟩
    · rw [h]
      exact (hcross p hpH q hq hqH).2.1
    · rw [h, dist_comm p q]
      exact (hcross q hqH p hp hpH).2.1
    · rw [h]
  · intro p hp q hq hpq
    rcases dist_cutMove_cases H (w - u) p q with ⟨hpH, hqH, h⟩ | ⟨hpH, hqH, h⟩ | ⟨_, h⟩
    · rw [h]
      exact (hcross p hpH q hq hqH).2.2 hpq
    · rw [h]
      exact (hcross q hqH p hp hpH).2.2 (by rw [dist_comm]; exact hpq)
    · rw [h]
      exact hpq
  · intro p hp q hq hside
    rcases dist_cutMove_cases H (w - u) p q with ⟨hpH, hqH, _⟩ | ⟨hpH, hqH, _⟩ | ⟨_, h⟩
    · exact (hqH (hside.1 hpH)).elim
    · exact (hpH (hside.2 hqH)).elim
    · exact h
theorem unitPairs_image_of_iff {A : Finset R2d} {f : R2d → R2d}
    (hiff : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = 1 ↔ dist p q = 1) :
    unitPairs (A.image f) = (unitPairs A).image (Prod.map f f) := by
  ext ⟨x, y⟩
  rw [mem_unitPairs]
  constructor
  · rintro ⟨hx, hy, h⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_image.2 ⟨(p, q), (mem_unitPairs A p q).2 ⟨hp, hq, (hiff p hp q hq).1 h⟩, rfl⟩
  · intro hm
    obtain ⟨⟨p, q⟩, hpq, he⟩ := Finset.mem_image.1 hm
    obtain ⟨hp, hq, h⟩ := (mem_unitPairs A p q).1 hpq
    simp only [Prod.map_apply, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨Finset.mem_image_of_mem f hp, Finset.mem_image_of_mem f hq, (hiff p hp q hq).2 h⟩
theorem numUnitPairs_image_of_iff {A : Finset R2d} {f : R2d → R2d}
    (hinj : Set.InjOn f (A : Set R2d))
    (hiff : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = 1 ↔ dist p q = 1) :
    numUnitPairs (A.image f) = numUnitPairs A := by
  unfold numUnitPairs
  rw [unitPairs_image_of_iff hiff]
  apply Finset.card_image_of_injOn
  rintro ⟨p, q⟩ hpq ⟨p', q'⟩ hpq' he
  obtain ⟨hp, hq, -⟩ := (mem_unitPairs A p q).1 (Finset.mem_coe.1 hpq)
  obtain ⟨hp', hq', -⟩ := (mem_unitPairs A p' q').1 (Finset.mem_coe.1 hpq')
  simp only [Prod.map_apply, Prod.mk.injEq] at he
  rw [hinj (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hp') he.1,
    hinj (Finset.mem_coe.2 hq) (Finset.mem_coe.2 hq') he.2]
theorem exists_flex_image {A H : Finset R2d} (hHA : H ⊆ A) {u : R2d}
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u) :
    ∃ δ > 0, ∀ w : R2d, ‖w‖ = 1 → dist w u < δ →
      (A.image (cutMove H (w - u))).card = A.card ∧
      (∀ x ∈ A.image (cutMove H (w - u)), ∀ y ∈ A.image (cutMove H (w - u)), x ≠ y →
        1 ≤ dist x y) ∧
      unitPairs (A.image (cutMove H (w - u))) =
        (unitPairs A).image (Prod.map (cutMove H (w - u)) (cutMove H (w - u))) ∧
      numUnitPairs (A.image (cutMove H (w - u))) = numUnitPairs A ∧
      (∀ p ∈ A, ∀ q ∈ A, dist p q < Metric.diam (A : Set R2d) →
        dist (cutMove H (w - u) p) (cutMove H (w - u) q) < Metric.diam (A : Set R2d)) ∧
      (∀ p ∈ A, ∀ q ∈ A, (p ∈ H ↔ q ∈ H) →
        dist (cutMove H (w - u) p) (cutMove H (w - u) q) = dist p q) := by
  obtain ⟨δ, hδ, h⟩ := exists_flex hHA hsep hcut
  refine ⟨δ, hδ, fun w hw hwu => ?_⟩
  obtain ⟨hinj, hsep', hiff, hlt, hside⟩ := h w hw hwu
  refine ⟨Finset.card_image_of_injOn hinj, ?_, unitPairs_image_of_iff hiff,
    numUnitPairs_image_of_iff hinj hiff, hlt, hside⟩
  intro x hx y hy hxy
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
  exact hsep' p hp q hq (fun h => hxy (by rw [h]))
theorem IsLexMinimalOptimum.hinge_core {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A)
    {H : Finset R2d} (hHA : H ⊆ A) {u : R2d}
    (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) (σ : ℝ) (hσ : σ ≠ 0) :
    ¬ ∀ t ∈ H, ∀ t' ∈ A, t' ∉ H → dist t t' = Metric.diam (A : Set R2d) →
        σ * inner ℝ (t - t') (rot90 u) < 0 := by
  intro hall
  have hc := (isLexMinimalOptimum_iff_isContactMinimal n A).1 hA
  obtain ⟨hu0, p, hp, q, hq, hqH, hpq, -⟩ := exists_rung_ne hcut hrung
  have hcu : inner ℝ u (σ • rot90 u) = 0 := by
    rw [inner_smul_right, inner_rot90_self, mul_zero]
  have hunit : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 →
      0 ≤ inner ℝ (x - y) (cutVel H (σ • rot90 u) x - cutVel H (σ • rot90 u) y) :=
    fun x hx y hy hxy => (cutVel_inner_unit hcut hcu x hx y hy hxy).ge
  have hdiam : ∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set R2d) →
      cutVel H (σ • rot90 u) x = cutVel H (σ • rot90 u) y ∨
        inner ℝ (x - y) (cutVel H (σ • rot90 u) x - cutVel H (σ • rot90 u) y) < 0 := by
    intro x hx y hy hxy
    by_cases hxH : x ∈ H <;> by_cases hyH : y ∈ H
    · left
      rw [cutVel_of_mem hxH, cutVel_of_mem hyH]
    · right
      have h := hall x hxH y hy hyH hxy
      rw [cutVel_of_mem hxH, cutVel_of_not_mem hyH, sub_zero, inner_smul_right]
      exact h
    · right
      have h := hall y hyH x hx hxH (by rw [dist_comm]; exact hxy)
      rw [cutVel_of_not_mem hxH, cutVel_of_mem hyH, zero_sub, inner_neg_right, inner_smul_right,
        ← neg_sub y x, inner_neg_left, mul_neg, neg_neg]
      exact h
    · left
      rw [cutVel_of_not_mem hxH, cutVel_of_not_mem hyH]
  have key := (E99.ContactMinimal.perturbation_strong hc (cutVel H (σ • rot90 u)) hunit
    hdiam).1 p (hHA hp) q hq hpq
  rw [cutVel_of_mem hp, cutVel_of_not_mem hqH] at key
  exact smul_ne_zero hσ (rot90_ne_zero hu0) key
theorem IsLexMinimalOptimum.hinge {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A)
    {H : Finset R2d} (hHA : H ⊆ A) {u : R2d}
    (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) :
    (∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set R2d) ∧
        0 ≤ inner ℝ (t - t') (rot90 u)) ∧
    (∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set R2d) ∧
        inner ℝ (t - t') (rot90 u) ≤ 0) := by
  constructor
  · by_contra hno
    push Not at hno
    apply hA.hinge_core hHA hcut hrung 1 one_ne_zero
    intro t ht t' ht' ht'H hd
    rw [one_mul]
    exact hno t ht t' ht' ht'H hd
  · by_contra hno
    push Not at hno
    apply hA.hinge_core hHA hcut hrung (-1) (by norm_num)
    intro t ht t' ht' ht'H hd
    have h := hno t ht t' ht' ht'H hd
    linarith
end Erdos99Lean
end

section -- Erdos99Lean.MinWidth
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
noncomputable def omegaD (A : Finset R2d) : Set R2d :=
  ⋂ y ∈ A, Metric.closedBall y (Metric.diam (A : Set R2d))
theorem mem_omegaD (A : Finset R2d) (x : R2d) :
    x ∈ omegaD A ↔ ∀ y ∈ A, dist x y ≤ Metric.diam (A : Set R2d) := by
  unfold omegaD
  simp only [Set.mem_iInter, Metric.mem_closedBall]
theorem convexHull_subset_omegaD (A : Finset R2d) : convexHull ℝ (A : Set R2d) ⊆ omegaD A := by
  apply convexHull_min
  · intro x hx
    rw [mem_omegaD]
    intro y hy
    exact dist_le_diam A x y (Finset.mem_coe.1 hx) hy
  · unfold omegaD
    exact convex_iInter₂ (fun y _ => convex_closedBall y _)
theorem IsMinimalOptimum.l5 {n : ℕ} {A S : Finset R2d} (h : IsMinimalOptimum n A) (hSA : S ⊆ A)
    (hSC : ∃ s ∈ S, s ∈ core A) :
    ¬ ∃ X : Finset R2d, X.card = S.card ∧
      (∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → 1 < dist x x') ∧
      (∀ x ∈ X, ∀ y ∈ A \ S, 1 < dist x y) ∧
      Metric.diam ((X ∪ (A \ S) : Finset R2d) : Set R2d) ≤ Metric.diam (A : Set R2d) := by
  rintro ⟨X, hXc, hXX, hXA, hdiam⟩
  have hAopt : IsOptimal n A := h.1
  obtain ⟨⟨hcard, hmd, hmin⟩, htf, hU⟩ := h
  set A' := X ∪ (A \ S) with hA'
  have hdisj : Disjoint X (A \ S) := by
    rw [Finset.disjoint_left]
    intro x hx hxA
    have h1 := hXA x hx x hxA
    rw [dist_self] at h1
    linarith
  have hcardA' : A'.card = A.card := by
    rw [hA', Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hSA, hXc]
    have := Finset.card_le_card hSA
    omega
  have hsepA : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q := hmd.1
  have hsep' : ∀ p ∈ A', ∀ q ∈ A', p ≠ q → 1 ≤ dist p q := by
    intro p hp q hq hpq
    rcases Finset.mem_union.1 hp with hpX | hpA <;> rcases Finset.mem_union.1 hq with hqX | hqA
    · exact (hXX p hpX q hqX hpq).le
    · exact (hXA p hpX q hqA).le
    · rw [dist_comm]
      exact (hXA q hqX p hpA).le
    · exact hsepA p (Finset.mem_sdiff.1 hpA).1 q (Finset.mem_sdiff.1 hqA).1 hpq
  have hmin' : IsMinOn (fun C : Finset R2d => Metric.diam (C : Set R2d))
      {C : Finset R2d | C.card = A.card ∧ Erdos99.HasMinDist1 C} A := by
    rw [hcard]
    exact hmin
  obtain ⟨hmd', hdiam'⟩ := E99.ContactMinimal.minimizer_of_sep_of_diam_le hmd hmin' hcardA' hsep' hdiam
  obtain ⟨-, -, hle⟩ := (isOptimal_iff n A).1 hAopt
  have hopt' : IsOptimal n A' :=
    (isOptimal_iff n A').2 ⟨hcardA'.trans hcard, hmd', fun B hB1 hB2 => by rw [hdiam']; exact hle B hB1 hB2⟩
  have hunitA : ∀ p ∈ A', ∀ q ∈ A', dist p q = 1 → p ∈ A \ S ∧ q ∈ A \ S := by
    have hone : ∀ p ∈ A', ∀ q ∈ A', dist p q = 1 → p ∈ A \ S := by
      intro p hp q hq hpq
      rcases Finset.mem_union.1 hp with hpX | hpA
      · exfalso
        have hne : p ≠ q := by
          intro e
          rw [e, dist_self] at hpq
          exact zero_ne_one hpq
        rcases Finset.mem_union.1 hq with hqX | hqA
        · have := hXX p hpX q hqX hne
          linarith
        · have := hXA p hpX q hqA
          linarith
      · exact hpA
    intro p hp q hq hpq
    exact ⟨hone p hp q hq hpq, hone q hq p hp (by rw [dist_comm]; exact hpq)⟩
  have htf' : TriangleFree A' := by
    rintro ⟨p, hp, q, hq, r, hr, hpq, hqr, hpr⟩
    obtain ⟨hp', hq'⟩ := hunitA p hp q hq hpq
    obtain ⟨-, hr'⟩ := hunitA q hq r hr hqr
    exact htf ⟨p, (Finset.mem_sdiff.1 hp').1, q, (Finset.mem_sdiff.1 hq').1, r, (Finset.mem_sdiff.1 hr').1,
      hpq, hqr, hpr⟩
  have hsubset : unitPairs A' ⊆ unitPairs A := by
    rintro ⟨p, q⟩ hpq
    obtain ⟨hp, hq, hd⟩ := (mem_unitPairs A' p q).1 hpq
    obtain ⟨hp', hq'⟩ := hunitA p hp q hq hd
    exact (mem_unitPairs A p q).2 ⟨(Finset.mem_sdiff.1 hp').1, (Finset.mem_sdiff.1 hq').1, hd⟩
  have hss : unitPairs A' ⊂ unitPairs A := by
    rw [Finset.ssubset_iff_of_subset hsubset]
    obtain ⟨s, hsS, hsC⟩ := hSC
    obtain ⟨hsA, q, hq, hsq⟩ := (mem_core A s).1 hsC
    refine ⟨(s, q), (mem_unitPairs A s q).2 ⟨hsA, hq, hsq⟩, fun hmem => ?_⟩
    obtain ⟨hs', hq', -⟩ := (mem_unitPairs A' s q).1 hmem
    exact (Finset.mem_sdiff.1 (hunitA s hs' q hq' hsq).1).2 hsS
  have hlt : numUnitPairs A' < numUnitPairs A := Finset.card_lt_card hss
  have hge := hU A' hopt' htf'
  omega
theorem IsMinimalOptimum.l5a {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A) {t : R2d}
    (ht : t ∈ core A) {x : R2d} (hx : x ∈ omegaD A) :
    ∃ y ∈ A, y ≠ t ∧ dist x y ≤ 1 := by
  by_contra hcon
  push Not at hcon
  apply h.l5 (S := {t}) (Finset.singleton_subset_iff.2 (core_subset A ht))
    ⟨t, Finset.mem_singleton_self t, ht⟩
  refine ⟨{x}, by simp, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    rw [Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  · intro a ha y hy
    rw [Finset.mem_singleton] at ha
    rw [ha]
    obtain ⟨hyA, hyt⟩ := Finset.mem_sdiff.1 hy
    exact hcon y hyA (fun e => hyt (Finset.mem_singleton.2 e))
  · apply Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
    have hxA := (mem_omegaD A x).1 hx
    intro a ha b hb
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_singleton] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [ha, hb, dist_self]
      exact Metric.diam_nonneg
    · rw [ha]
      exact hxA b (Finset.mem_sdiff.1 hb).1
    · rw [hb, dist_comm]
      exact hxA a (Finset.mem_sdiff.1 ha).1
    · exact dist_le_diam A a b (Finset.mem_sdiff.1 ha).1 (Finset.mem_sdiff.1 hb).1
theorem IsMinimalOptimum.l5a_infDist {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A) {t : R2d}
    (ht : t ∈ core A) {x : R2d} (hx : x ∈ omegaD A) :
    Metric.infDist x ((A : Set R2d) \ {t}) ≤ 1 := by
  obtain ⟨y, hy, hyt, hxy⟩ := h.l5a ht hx
  have hmem : y ∈ (A : Set R2d) \ {t} := ⟨Finset.mem_coe.2 hy, hyt⟩
  exact (Metric.infDist_le_dist_of_mem hmem).trans hxy
theorem IsMinimalOptimum.l5a_cover {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A) :
    convexHull ℝ (A : Set R2d) ⊆ omegaD A ∧ omegaD A ⊆ ⋃ y ∈ A, Metric.closedBall y 1 := by
  refine ⟨convexHull_subset_omegaD A, fun x hx => ?_⟩
  obtain ⟨t, ht⟩ := core_nonempty A h.1.2.1
  obtain ⟨y, hy, -, hxy⟩ := h.l5a ht hx
  exact Set.mem_iUnion₂.2 ⟨y, hy, Metric.mem_closedBall.2 hxy⟩
noncomputable def dirWidth (K : Set R2d) (u : R2d) : ℝ :=
  sSup ((fun p : R2d × R2d => inner ℝ (p.1 - p.2) u) '' (K ×ˢ K))
def PalCompletion : Prop :=
  ∀ X : Finset R2d, X.Nonempty → ∃ K : Set R2d, (X : Set R2d) ⊆ K ∧ Convex ℝ K ∧ IsCompact K ∧
    ∀ u : R2d, ‖u‖ = 1 → dirWidth K u = Metric.diam (X : Set R2d)
theorem inner_le_dirWidth {K : Set R2d} (hK : Bornology.IsBounded K) {x y : R2d} (hx : x ∈ K) (hy : y ∈ K)
    (u : R2d) : inner ℝ (x - y) u ≤ dirWidth K u := by
  apply le_csSup
  · refine ⟨Metric.diam K * ‖u‖, ?_⟩
    rintro r ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    show inner ℝ (a - b) u ≤ Metric.diam K * ‖u‖
    calc inner ℝ (a - b) u ≤ ‖a - b‖ * ‖u‖ := real_inner_le_norm _ _
      _ ≤ Metric.diam K * ‖u‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg u)
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem hK ha hb
  · exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
theorem dist_le_of_dirWidth_le {K : Set R2d} (hK : Bornology.IsBounded K) {d : ℝ} (hd : 0 ≤ d)
    (hw : ∀ u : R2d, ‖u‖ = 1 → dirWidth K u ≤ d) {x y : R2d} (hx : x ∈ K) (hy : y ∈ K) : dist x y ≤ d := by
  rcases eq_or_ne x y with hxy | hxy
  · rw [hxy, dist_self]
    exact hd
  · have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    set u : R2d := (1 / ‖x - y‖) • (x - y) with hudef
    have hu : ‖u‖ = 1 := by
      rw [hudef, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hr)]
      exact one_div_mul_cancel hr.ne'
    have hin : inner ℝ (x - y) u = ‖x - y‖ := by
      rw [hudef, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    rw [dist_eq_norm, ← hin]
    exact (inner_le_dirWidth hK hx hy u).trans (hw u hu)
theorem IsMinimalOptimum.l6_points (hPal : PalCompletion) {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A)
    (u : R2d) (hu : ‖u‖ = 1) :
    ∃ a ∈ A, ∃ b ∈ A, Metric.diam (A : Set R2d) - 2 ≤ inner ℝ (a - b) u := by
  have hne : A.Nonempty := (core_nonempty A h.1.2.1).mono (core_subset A)
  obtain ⟨K, hAK, -, hKc, hKw⟩ := hPal A hne
  have hKb : Bornology.IsBounded K := hKc.isBounded
  have hKne : K.Nonempty := (Finset.coe_nonempty.2 hne).mono hAK
  have hKΩ : K ⊆ omegaD A := by
    intro z hz
    rw [mem_omegaD]
    intro y hy
    exact dist_le_of_dirWidth_le hKb Metric.diam_nonneg (fun v hv => (hKw v hv).le) hz (hAK (Finset.mem_coe.2 hy))
  have hcont : ContinuousOn (fun z : R2d => inner ℝ z u) K := (continuous_id.inner continuous_const).continuousOn
  obtain ⟨zp, hzp, hmax⟩ := hKc.exists_isMaxOn hKne hcont
  obtain ⟨zm, hzm, hmin⟩ := hKc.exists_isMinOn hKne hcont
  have hwidth : Metric.diam (A : Set R2d) ≤ inner ℝ zp u - inner ℝ zm u := by
    rw [← hKw u hu]
    apply csSup_le
    · exact ⟨_, ⟨(zp, zm), ⟨hzp, hzm⟩, rfl⟩⟩
    · rintro r ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      show inner ℝ (a - b) u ≤ inner ℝ zp u - inner ℝ zm u
      rw [inner_sub_left]
      have h1 : inner ℝ a u ≤ inner ℝ zp u := isMaxOn_iff.1 hmax a ha
      have h2 : inner ℝ zm u ≤ inner ℝ b u := isMinOn_iff.1 hmin b hb
      linarith
  obtain ⟨-, hcover⟩ := h.l5a_cover
  obtain ⟨a, ha, hza⟩ := Set.mem_iUnion₂.1 (hcover (hKΩ hzp))
  obtain ⟨b, hb, hzb⟩ := Set.mem_iUnion₂.1 (hcover (hKΩ hzm))
  rw [Metric.mem_closedBall] at hza hzb
  have h1 : inner ℝ (zp - a) u ≤ 1 := by
    calc inner ℝ (zp - a) u ≤ ‖zp - a‖ * ‖u‖ := real_inner_le_norm _ _
      _ = dist zp a := by rw [hu, mul_one, dist_eq_norm]
      _ ≤ 1 := hza
  have h2 : inner ℝ (b - zm) u ≤ 1 := by
    calc inner ℝ (b - zm) u ≤ ‖b - zm‖ * ‖u‖ := real_inner_le_norm _ _
      _ = dist zm b := by rw [hu, mul_one, dist_eq_norm, norm_sub_rev]
      _ ≤ 1 := hzb
  rw [inner_sub_left] at h1 h2
  refine ⟨a, ha, b, hb, ?_⟩
  rw [inner_sub_left]
  linarith
theorem IsMinimalOptimum.l6 (hPal : PalCompletion) {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A)
    (u : R2d) (hu : ‖u‖ = 1) :
    Metric.diam (A : Set R2d) - 2 ≤ dirWidth (convexHull ℝ (A : Set R2d)) u := by
  obtain ⟨a, ha, b, hb, hab⟩ := h.l6_points hPal u hu
  have hbd : Bornology.IsBounded (convexHull ℝ (A : Set R2d)) :=
    (A.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded
  exact hab.trans (inner_le_dirWidth hbd (subset_convexHull ℝ _ (Finset.mem_coe.2 ha))
    (subset_convexHull ℝ _ (Finset.mem_coe.2 hb)) u)
end Erdos99Lean
end

section -- Erdos99Lean.MouthAngle
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem IsMinimalOptimum.b2_any {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A) {t : R2d}
    (htA : t ∈ A) (hu₀ : ∃ u ∈ A, dist t u = 1) (v : R2d) :
    ¬ ((∀ w ∈ A, dist t w = Metric.diam (A : Set R2d) → 0 < inner ℝ (w - t) v) ∧
       (∀ u ∈ A, dist t u = 1 → inner ℝ (u - t) v < 0)) := by
  rintro ⟨hw, hu⟩
  obtain ⟨u₀, hu₀A, htu₀⟩ := hu₀
  obtain ⟨hT, hU⟩ := (isMinimalOptimum_iff_factory n A).1 h
  obtain ⟨f, hft, hfo⟩ : ∃ f : R2d → R2d, f t = v ∧ ∀ p, p ≠ t → f p = 0 :=
    ⟨fun p => if p = t then v else 0, if_pos rfl, fun p hp => if_neg hp⟩
  have hflip : ∀ a b : R2d, inner ℝ (a - b) v = -inner ℝ (b - a) v := by
    intro a b
    rw [← neg_sub b a, inner_neg_left]
  have hunit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ inner ℝ (p - q) (f p - f q) := by
    intro p hp q hq hpq
    by_cases hpt : p = t
    · have hqt : q ≠ t := by
        intro hqt
        rw [hpt, hqt, dist_self] at hpq
        norm_num at hpq
      rw [hpt] at hpq ⊢
      rw [hft, hfo q hqt, sub_zero, hflip]
      have := hu q hq hpq
      linarith
    · by_cases hqt : q = t
      · rw [hqt] at hpq ⊢
        rw [hft, hfo p hpt, zero_sub, inner_neg_right]
        have := hu p hp (by rw [dist_comm]; exact hpq)
        linarith
      · rw [hfo p hpt, hfo q hqt, sub_self, inner_zero_right]
  have hdiam : ∀ p ∈ A, ∀ q ∈ A, dist p q = Metric.diam (A : Set R2d) →
      f p = f q ∨ inner ℝ (p - q) (f p - f q) < 0 := by
    intro p hp q hq hpq
    by_cases hpt : p = t
    · by_cases hqt : q = t
      · left
        rw [hpt, hqt]
      · right
        rw [hpt] at hpq ⊢
        rw [hft, hfo q hqt, sub_zero, hflip]
        have := hw q hq hpq
        linarith
    · by_cases hqt : q = t
      · right
        rw [hqt] at hpq ⊢
        rw [hft, hfo p hpt, zero_sub, inner_neg_right]
        have := hw p hp (by rw [dist_comm]; exact hpq)
        linarith
      · left
        rw [hfo p hpt, hfo q hqt]
  have key := E99.ContactMinimal.perturbation_of_unit_min hT hU f hunit hdiam t htA u₀ hu₀A htu₀
  have hu₀t : u₀ ≠ t := by
    intro e
    rw [e, dist_self] at htu₀
    norm_num at htu₀
  rw [hft, hfo u₀ hu₀t] at key
  have h0 := hu u₀ hu₀A htu₀
  rw [key, inner_zero_right] at h0
  exact lt_irrefl _ h0
theorem IsMinimalOptimum.b2 {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A) {t : R2d}
    (ht : t ∈ diamPoints A) (hu₀ : ∃ u ∈ A, dist t u = 1) (v : R2d) :
    ¬ ((∀ w ∈ A, dist t w = Metric.diam (A : Set R2d) → 0 < inner ℝ (w - t) v) ∧
       (∀ u ∈ A, dist t u = 1 → inner ℝ (u - t) v < 0)) :=
  h.b2_any ((mem_diamPoints A t).1 ht).1 hu₀ v
theorem IsLexMinimalOptimum.b2 {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) {t : R2d}
    (ht : t ∈ diamPoints A) (hu₀ : ∃ u ∈ A, dist t u = 1) (v : R2d) :
    ¬ ((∀ w ∈ A, dist t w = Metric.diam (A : Set R2d) → 0 < inner ℝ (w - t) v) ∧
       (∀ u ∈ A, dist t u = 1 → inner ℝ (u - t) v < 0)) :=
  h.1.b2 ht hu₀ v
end Erdos99Lean
end

section -- SkeletonChain.SkeletonMain
namespace E99.SkeletonMain
open Set Metric EuclideanGeometry
open scoped InnerProductSpace
open E99.ContactMinimal E99.Skeleton
theorem firstOrder_locking {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A) (hn : 3 ≤ n)
    {v : R2d → R2d}
    (hU : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → 0 ≤ ⟪x - y, v x - v y⟫_ℝ)
    (hT : ∀ x ∈ A, ∀ y ∈ A, dist x y = diam (A : Set R2d) → ⟪x - y, v x - v y⟫_ℝ ≤ 0) :
    IsFlex A v :=
  E99.PointwiseStress.isFlex_of_admissible hA (E99.SkeletonGlue.secondOrderExtension hA hn)
    hU hT
theorem hasPointwiseStress_of_isContactMinimal {n : ℕ} {A : Finset R2d}
    (hA : IsContactMinimal n A) (hn : 3 ≤ n) : HasPointwiseStress A :=
  E99.PointwiseStress.hasPointwiseStress hA (E99.SkeletonGlue.secondOrderExtension hA hn)
theorem skeleton_rowCount {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A) (hn : 3 ≤ n) :
    2 * (skeleton A).card ≤
      (Erdos99.unitEdges (skeleton A)).card + (Erdos99.diamPairs (skeleton A)).card + 2 :=
  E99.SkeletonGlue.skeleton_rowCount_of_pointwiseStress hA hn
    (hasPointwiseStress_of_isContactMinimal hA hn)
theorem skeleton_ehyp_of_density {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A)
    (hn : 3 ≤ n)
    (hdensity : Real.pi / (2 * Real.sqrt 3) * Erdos99.diam (skeleton A) ^ 2 ≤
      ((skeleton A).card : ℝ)) : Erdos99.EHyp (skeleton A) :=
  E99.Skeleton.skeleton_ehyp hA hn hdensity (skeleton_rowCount hA hn)
theorem skeleton_ehyp_iff_density {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A)
    (hn : 3 ≤ n) :
    Erdos99.EHyp (skeleton A) ↔
      Real.pi / (2 * Real.sqrt 3) * Erdos99.diam (skeleton A) ^ 2 ≤ ((skeleton A).card : ℝ) :=
  ⟨fun h => h.density, skeleton_ehyp_of_density hA hn⟩
end E99.SkeletonMain
end

section -- E99Hoop.Dens.Pair
open MeasureTheory Metric Set Filter Topology
namespace E99Hoop.Dens
universe u
variable {ι : Type u} {G : Set Pl} {m : Measure Pl} {E : ι → Set Pl} {g : ι → Pl → Pl} {C C₁ : ℝ}
structure PairAt (m : Measure Pl) (E : ι → Set Pl) (g : ι → Pl → Pl) (x : Pl) (i j : ι) : Prop where
  ne : i ≠ j
  ne_zero : g i x ≠ 0
  opp : g j x = -g i x
  other : ∀ l, l ≠ i → l ≠ j → g l x = 0
  flat : FlatAt m x (g i x)
  fills_left : FillsHalf (E i) x (-g i x)
  fills_right : FillsHalf (E j) x (g i x)
lemma field_coord {P : Pl → Pl} (hP : ContDiff ℝ 1 P) (hc : HasCompactSupport P) (hG : tsupport P ⊆ G) (k : Fin 2) :
    IsTest G (fun z => P z k) ∧ ∀ z v, fderiv ℝ (fun z => P z k) z v = (fderiv ℝ P z v) k := by
  refine ⟨⟨(contDiff_euclidean.1 hP k), hc.comp_left (g := fun w : Pl => w k) rfl, ?_⟩, fun z v => ?_⟩
  · refine (closure_mono fun z hz => ?_).trans hG
    intro h
    exact hz (by simp [h])
  · have h1 := (hP.differentiable one_ne_zero z).hasFDerivAt
    have h2 : HasFDerivAt (fun z => P z k) ((EuclideanSpace.proj k : Pl →L[ℝ] ℝ).comp (fderiv ℝ P z)) z :=
      HasFDerivAt.comp z (EuclideanSpace.proj k : Pl →L[ℝ] ℝ).hasFDerivAt h1
    rw [h2.fderiv]
    rfl
lemma inner_eq_sum (v w : Pl) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
lemma flux_field [IsFiniteMeasure m] {A : Set Pl} {g₀ : Pl → Pl} (hgi : Integrable g₀ m) (hg : HasFlux G m A g₀) {P : Pl → Pl}
    (hP : ContDiff ℝ 1 P) (hc : HasCompactSupport P) (hG : tsupport P ⊆ G) :
    ∫ z in A, divg P z = ∫ z, inner ℝ (P z) (g₀ z) ∂m := by
  have h := field_coord hP hc hG
  have h1 : ∀ k : Fin 2, ∫ z in A, fderiv ℝ (fun z => P z k) z (EuclideanSpace.single k 1) = ∫ z, P z k * g₀ z k ∂m := by
    intro k
    rw [hg _ _ (h k).1]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp [EuclideanSpace.inner_single_left]
  have hi : ∀ k : Fin 2, Integrable (fun z => P z k * g₀ z k) m := by
    intro k
    obtain ⟨M, hM⟩ := (h k).1.compact.exists_bound_of_continuous (h k).1.cont
    have h2 : Integrable (fun z => g₀ z k) m := by
      have := (hgi.const_inner (𝕜 := ℝ) (EuclideanSpace.single k (1 : ℝ)))
      simpa [EuclideanSpace.inner_single_left] using this
    exact h2.bdd_mul (h k).1.cont.aestronglyMeasurable (ae_of_all _ hM)
  have e1 : ∀ z, divg P z = fderiv ℝ (fun z => P z 0) z (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun z => P z 1) z (EuclideanSpace.single 1 1) := by
    intro z
    rw [divg, Fin.sum_univ_two, (h 0).2, (h 1).2]
  simp_rw [e1, inner_eq_sum]
  rw [integral_add ((h 0).1.integrable_fderiv_apply _).integrableOn ((h 1).1.integrable_fderiv_apply _).integrableOn, h1, h1,
    integral_add (hi 0) (hi 1)]
lemma fillsHalf_iff {A : Set Pl} {x v : Pl} : FillsHalf A x v ↔
    ∀ η > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), volume.real ({z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) v} \ A) ≤ η * r ^ 2 := by
  constructor
  · intro h η hη
    filter_upwards [self_mem_nhdsWithin, h.eventually_lt_const hη] with r hr h1
    have hr : 0 < r := hr
    exact ((div_lt_iff₀ (by positivity)).1 h1).le
  · intro h
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [self_mem_nhdsWithin, h (ε / 2) (by positivity)] with r hr h1
    have hr : 0 < r := hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
    refine lt_of_le_of_lt h1 ?_
    have : 0 < ε * r ^ 2 := by positivity
    linarith
lemma PointData.fillsHalf [IsFiniteMeasure m] {A : Set Pl} {g₀ : Pl → Pl} {x c : Pl} (h : PointData G m A g₀ x c) :
    FillsHalf A x (-c) := by
  refine fillsHalf_iff.2 fun η hη => ?_
  filter_upwards [h.halves hη] with r h1
  refine le_trans (le_of_eq ?_) h1.1
  congr 2
  ext z
  have h2 : 0 < inner ℝ (z - x) (-c) ↔ inner ℝ (z - x) (‖c‖⁻¹ • c) < 0 := by
    rw [inner_neg_right, real_inner_smul_right]
    have := inv_pos.2 h.norm_pos
    constructor
    · intro h3
      exact mul_neg_of_pos_of_neg this (by linarith)
    · intro h3
      have := neg_of_mul_neg_right h3 this.le
      linarith
  simp only [mem_ofPred_eq, h2]
lemma opposite_of_fills {A B : Set Pl} (hAB : Disjoint A B) {x ν ν' : Pl} (hν : ‖ν‖ = 1) (hν' : ‖ν'‖ = 1)
    (hA : FillsHalf A x ν) (hB : FillsHalf B x ν') : ν' = -ν := by
  by_contra hne
  have h0 : ν + ν' ≠ 0 := fun h => hne (eq_neg_of_add_eq_zero_right h)
  have h1 : 0 < ‖ν + ν'‖ ^ 2 := by have := norm_pos_iff.2 h0; positivity
  rw [norm_add_sq_real, hν, hν'] at h1
  set a := inner ℝ ν ν' with ha
  have ha1 : a ≤ 1 := by
    have := real_inner_le_norm ν ν'
    rwa [hν, hν', mul_one] at this
  set q := (1 + a) / 8 with hq
  have hq0 : 0 < q := by rw [hq]; linarith
  have hq1 : q ≤ 1 / 4 := by rw [hq]; linarith
  have hpi := Real.pi_pos
  obtain ⟨r, h2, h3, hr⟩ := (((fillsHalf_iff.1 hA (Real.pi * q ^ 2 / 4) (by positivity)).and
    ((fillsHalf_iff.1 hB (Real.pi * q ^ 2 / 4) (by positivity)).and self_mem_nhdsWithin))).exists
  have hr : 0 < r := hr
  set w : Pl := x + (r / 4) • (ν + ν') with hw
  have hnw : ‖ν + ν'‖ ≤ 2 := (norm_add_le _ _).trans (by rw [hν, hν']; norm_num)
  have hin : ∀ z ∈ ball w (q * r), z ∈ ball x r ∧ 0 < inner ℝ (z - x) ν ∧ 0 < inner ℝ (z - x) ν' := by
    intro z hz
    have e0 : ‖z - w‖ < q * r := by rwa [mem_ball, dist_eq_norm] at hz
    have e1 : z - x = (z - w) + (r / 4) • (ν + ν') := by rw [hw]; abel
    have e2 : ‖(r / 4) • (ν + ν')‖ ≤ r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      nlinarith
    have f1 : ∀ n : Pl, ‖n‖ = 1 → -(q * r) < inner ℝ (z - w) n := fun n hn => by
      have := abs_real_inner_le_norm (z - w) n
      rw [hn, mul_one] at this
      linarith [(abs_le.1 this).1]
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, e1]
      refine lt_of_le_of_lt (norm_add_le _ _) ?_
      nlinarith
    · rw [e1, inner_add_left, real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hν, real_inner_comm ν ν', ← ha]
      have := f1 ν hν
      have e3 : r / 4 * (1 ^ 2 + a) = 2 * (q * r) := by rw [hq]; ring
      rw [e3]
      nlinarith [mul_pos hq0 hr]
    · rw [e1, inner_add_left, real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hν', ← ha]
      have := f1 ν' hν'
      have e3 : r / 4 * (a + 1 ^ 2) = 2 * (q * r) := by rw [hq]; ring
      rw [e3]
      nlinarith [mul_pos hq0 hr]
  have hsub : ball w (q * r) ⊆ ({z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) ν} \ A) ∪ ({z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) ν'} \ B) := by
    intro z hz
    obtain ⟨f1, f2, f3⟩ := hin z hz
    by_cases hzA : z ∈ A
    · exact Or.inr ⟨⟨f1, f3⟩, fun hzB => Set.disjoint_left.1 hAB hzA hzB⟩
    · exact Or.inl ⟨⟨f1, f2⟩, hzA⟩
  have h4 := (measureReal_mono hsub ((measure_mono (union_subset (fun z (hz : z ∈ {z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) ν} \ A) => hz.1.1) fun z (hz : z ∈ {z | z ∈ ball x r ∧ 0 < inner ℝ (z - x) ν'} \ B) => hz.1.1)).trans_lt
    (measure_ball_lt_top (μ := (volume : Measure Pl)) (x := x) (r := r))).ne).trans (measureReal_union_le _ _)
  rw [volume_real_ball _ (by positivity)] at h4
  have h5 : 0 < Real.pi * q ^ 2 * r ^ 2 := by positivity
  nlinarith
lemma ae_pointData [Countable ι] [IsFiniteMeasure m] (hG : IsOpen G) (hE : IsPartition G E) (hC : 0 ≤ C) (hiso : Iso G m E C)
    (hg : IsDensity G m E C₁ g) : ∀ᵐ x ∂m, x ∈ G → ∀ i, g i x ≠ 0 → PointData G m (E i) (g i) x (g i x) := by
  have hL : ∀ᵐ x ∂m, ∀ i, Tendsto (fun a => ⨍ y in a, ‖g i y - g i x‖ ∂m) ((Besicovitch.vitaliFamily m).filterAt x) (𝓝 0) :=
    ae_all_iff.2 fun i => (Besicovitch.vitaliFamily m).ae_tendsto_average_norm_sub (hg.int i).locallyIntegrable
  filter_upwards [hL, hg.bound] with x h1 h2 hx i hi
  refine ⟨hG, hx, hE.meas i, hg.int i, hg.flux i, ?_, hi, ⟨C, hC, ?_⟩, ?_⟩
  · refine ((h1 i).comp (Besicovitch.tendsto_filterAt m x)).congr fun r => ?_
    simp only [Function.comp_apply]
    rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div]
  · obtain ⟨ε, hε, hεG⟩ := Metric.isOpen_iff.1 hG x hx
    refine ev_iff.2 ⟨ε / 4, by positivity, fun r hr hrε => ?_⟩
    obtain ⟨j, hj⟩ := hiso x r hr ((closedBall_subset_ball (by linarith)).trans hεG)
    by_cases hij : j = i
    · exact Or.inr (hij ▸ hj)
    · refine Or.inl ((measureReal_mono ?_ ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne).trans hj)
      exact fun z hz => ⟨hz.1, fun hzj => Set.disjoint_left.1 (hE.disj hij) hzj hz.2⟩
  · intro hthin
    have h3 := h2 {i}
    rw [Finset.sum_singleton, ind_of_notMem (show x ∉ (thin m)ᶜ from fun h => h (mem_thin_of_tendsto hthin)), mul_zero] at h3
    exact hi (norm_le_zero_iff.1 h3)
theorem pair_ae [Countable ι] [IsFiniteMeasure m] (hG : IsOpen G) (hE : IsPartition G E) (hC : 0 ≤ C) (hiso : Iso G m E C)
    (hg : IsDensity G m E C₁ g) : ∀ᵐ x ∂m, x ∈ G → (∀ i, g i x = 0) ∨ ∃ i j, PairAt m E g x i j := by
  filter_upwards [ae_pointData hG hE hC hiso hg, hg.sum_zero] with x h1 h2 hx
  by_cases h0 : ∀ i, g i x = 0
  · exact Or.inl h0
  right
  push Not at h0
  obtain ⟨i, hi⟩ := h0
  have hopp : ∀ k l, k ≠ l → g k x ≠ 0 → g l x ≠ 0 → g l x = -g k x := by
    intro k l hkl hk hl
    have pk := h1 hx k hk
    have pl := h1 hx l hl
    have e1 : ‖g k x‖ = ‖g l x‖ := by
      have := tendsto_nhds_unique pk.flatAt.dens pl.flatAt.dens
      rw [one_div, one_div] at this
      exact inv_injective this
    have scale : ∀ {A : Set Pl} {c : Pl}, c ≠ 0 → FillsHalf A x (-c) → FillsHalf A x (-(‖c‖⁻¹ • c)) := by
      intro A c hc hf
      refine fillsHalf_iff.2 fun η hη => ?_
      filter_upwards [fillsHalf_iff.1 hf η hη] with r hr
      refine le_trans (le_of_eq ?_) hr
      congr 2
      ext z
      have h3 : 0 < inner ℝ (z - x) (-(‖c‖⁻¹ • c)) ↔ 0 < inner ℝ (z - x) (-c) := by
        rw [← smul_neg, real_inner_smul_right]
        exact mul_pos_iff_of_pos_left (inv_pos.2 (norm_pos_iff.2 hc))
      simp only [mem_ofPred_eq, h3]
    have e2 := opposite_of_fills (hE.disj hkl) (by rw [norm_neg, pk.norm_dir]) (by rw [norm_neg, pl.norm_dir])
      (scale hk pk.fillsHalf) (scale hl pl.fillsHalf)
    rw [neg_inj, ← e1] at e2
    have e3 := congrArg (fun v => ‖g k x‖ • v) e2
    simp only [smul_neg] at e3
    rwa [smul_inv_smul₀ pk.norm_pos.ne', smul_inv_smul₀ pk.norm_pos.ne'] at e3
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ g j x ≠ 0 := by
    by_contra! hcon
    have h3 : HasSum (fun l => g l x) (g i x) := hasSum_single i hcon
    exact hi (h3.unique h2)
  have hjo := hopp i j hji.symm hi hj
  refine ⟨i, j, hji.symm, hi, hjo, fun l hli hlj => ?_, (h1 hx i hi).flatAt, (h1 hx i hi).fillsHalf, ?_⟩
  · by_contra hl
    have e1 := hopp i l hli.symm hi hl
    have e2 := hopp j l hlj.symm hj hl
    rw [hjo, neg_neg, e1] at e2
    have e3 : (2 : ℝ) • g i x = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← e2]
      exact neg_add_cancel _
    exact hi ((smul_eq_zero.1 e3).resolve_left two_ne_zero)
  · have := (h1 hx j hj).fillsHalf
    rwa [hjo, neg_neg] at this
theorem pair_of_iso (C : ℝ) (hC : 0 ≤ C) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {ι : Type u} [Countable ι] {G : Set Pl} {m : Measure Pl}
    [IsFiniteMeasure m] {E : ι → Set Pl}, IsOpen G → IsPartition G E → Iso G m E C →
    ∃ g : ι → Pl → Pl, IsDensity G m E C₁ g ∧
      (∀ i, ∀ P : Pl → Pl, ContDiff ℝ 1 P → HasCompactSupport P → tsupport P ⊆ G →
        ∫ z in E i, divg P z = ∫ z, inner ℝ (P z) (g i z) ∂m) ∧
      ∀ᵐ x ∂m, x ∈ G → (∀ i, g i x = 0) ∨ ∃ i j, PairAt m E g x i j := by
  obtain ⟨C₁, hC₁, h⟩ := exists_densities.{u} C hC
  refine ⟨C₁, hC₁, ?_⟩
  intro ι _ G m _ E hG hE hiso
  obtain ⟨g, hg⟩ := h hG hE hiso
  exact ⟨g, hg, fun i P h1 h2 h3 => flux_field (hg.int i) (hg.flux i) h1 h2 h3, pair_ae hG hE hC hiso hg⟩
theorem pair_structure {ϑ : ℝ} (hϑ : 0 < ϑ) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {ι : Type u} [Countable ι] {G : Set Pl} {m : Measure Pl}
    [IsFiniteMeasure m] {lab : Pl → ℝ → ι}, IsOpen G → Compat G m ϑ lab →
    IsPartition G (classOf G m ϑ lab) ∧
    ∃ g : ι → Pl → Pl, IsDensity G m (classOf G m ϑ lab) C₁ g ∧
      (∀ i, ∀ P : Pl → Pl, ContDiff ℝ 1 P → HasCompactSupport P → tsupport P ⊆ G →
        ∫ z in classOf G m ϑ lab i, divg P z = ∫ z, inner ℝ (P z) (g i z) ∂m) ∧
      ∀ᵐ x ∂m, x ∈ G → (∀ i, g i x = 0) ∨ ∃ i j, PairAt m (classOf G m ϑ lab) g x i j := by
  have hpi := Real.pi_pos
  obtain ⟨C₁, hC₁, h⟩ := pair_of_iso.{u} (1600 * Real.pi / ϑ ^ 2) (by positivity)
  refine ⟨C₁, hC₁, ?_⟩
  intro ι _ G m _ lab hG hc
  have hE := classOf_isPartition (m := m) hG hϑ hc
  exact ⟨hE, h hG hE (iso_of_labels hϑ hc)⟩
lemma FlatAt.norm_le {x c : Pl} (h : FlatAt m x c) (hc : c ≠ 0) {b : ℝ} (hb : 0 < b)
    (hp : ∃ᶠ r in 𝓝[>] (0 : ℝ), b * (2 * r) ≤ m.real (closedBall x r)) : ‖c‖ ≤ 1 / b := by
  have h0 := norm_pos_iff.2 hc
  have h1 : b ≤ 1 / ‖c‖ := by
    refine ge_of_tendsto_of_frequently h.dens ?_
    refine (hp.and_eventually self_mem_nhdsWithin).mono fun r hr => ?_
    have hr0 : 0 < r := hr.2
    rw [le_div_iff₀ (by positivity)]
    exact hr.1
  rw [le_div_iff₀ h0] at h1
  rw [le_div_iff₀ hb]
  linarith
end E99Hoop.Dens
end

section -- E99Hoop.Delaunay.Count
open scoped EuclideanGeometry
open Real Set
namespace E99Hoop
noncomputable section
theorem exists_support {K : Set R2d} (hK : Convex ℝ K) (hi : (interior K).Nonempty) {v : R2d} (hv : v ∉ interior K) :
    ∃ f : R2d →L[ℝ] ℝ, (∀ a ∈ K, f v ≤ f a) ∧ ∀ a ∈ interior K, f v < f a := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hK.interior isOpen_interior hv
  refine ⟨f, fun a ha => ?_, hf⟩
  have hcl : a ∈ closure (interior K) := by
    rw [hK.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure ha
  have hsub : closure (interior K) ⊆ {x | f v ≤ f x} :=
    closure_minimal (fun x hx => (hf x hx).le) (isClosed_le continuous_const f.continuous)
  exact hsub hcl
theorem ori_dir (v d y : R2d) : ori v (v + d) y = cross d (y - v) := by
  rw [ori, add_sub_cancel_left]
theorem exists_smul_of_cross {d w : R2d} (hd : d ≠ 0) (h : cross d w = 0) : ∃ τ : ℝ, w = τ • d := by
  obtain ⟨m, hm⟩ := exists_param (a := 0) (b := d) (x := w) hd.symm (by simpa [ori] using h)
  exact ⟨m, by simpa using hm⟩
def Extreme (Y : Finset R2d) (d v : R2d) : Prop := (∀ y ∈ Y, 0 ≤ cross d (y - v)) ∨ ∀ y ∈ Y, cross d (y - v) ≤ 0
theorem extreme_not_mem {Y : Finset R2d} {d v : R2d} (hv : v ∈ Y) (hd : GenDir Y d) (hd0 : d ≠ 0) (h : Extreme Y d v) {t : ℝ}
    (ht : t ≠ 0) : v + t • d ∉ convexHull ℝ (Y : Set R2d) := by
  classical
  have key : ∀ e : R2d, GenDir Y e → e ≠ 0 → (∀ y ∈ Y, 0 ≤ cross e (y - v)) → ∀ t : ℝ, t ≠ 0 →
      v + t • e ∉ convexHull ℝ (Y : Set R2d) := by
    intro e he he0 hall t ht hmem
    have hY : (Y : Set R2d) = insert v ((Y.erase v : Finset R2d) : Set R2d) := by
      rw [← Finset.coe_insert, Finset.insert_erase hv]
    have hcz : cross e (v + t • e - v) = 0 := by
      simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hne : v + t • e ≠ v := by
      intro h'
      rw [add_eq_left] at h'
      exact (smul_ne_zero ht he0) h'
    rcases (Y.erase v).eq_empty_or_nonempty with h0 | h0
    · rw [hY, h0] at hmem
      simp only [Finset.coe_empty, insert_empty_eq, convexHull_singleton, mem_singleton_iff] at hmem
      exact hne hmem
    · rw [hY, convexHull_insert (by exact_mod_cast h0), mem_convexJoin] at hmem
      obtain ⟨p, hp, w, hw, s, l, hs, hl, hsl, hx⟩ := hmem
      rw [mem_singleton_iff] at hp
      subst hp
      have hw0 : 0 < cross e (w - p) := by
        rw [← ori_dir]
        refine convexHull_min ?_ (convex_ori_pos p (p + e)) hw
        intro y hy
        obtain ⟨hy1, hy2⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hy)
        rw [mem_ofPred_eq, ori_dir]
        exact (hall y hy2).lt_of_ne (he p hv y hy2 hy1.symm).symm
      rw [← hx, ← ori_dir, ori_comb2 _ _ _ _ hsl, ori_left, mul_zero, zero_add, ori_dir] at hcz
      have l0 : l = 0 := (mul_eq_zero.1 hcz).resolve_right hw0.ne'
      have s1 : s = 1 := by linarith
      rw [l0, s1] at hx
      exact hne (by rw [← hx]; simp)
  rcases h with h | h
  · exact key d hd hd0 h t ht
  · have := key (-d) hd.neg (neg_ne_zero.2 hd0) (fun y hy => by rw [cross_neg_left]; linarith [h y hy]) (-t) (neg_ne_zero.2 ht)
    simpa using this
theorem exists_step {K : Set R2d} (hK : Convex ℝ K) {v d p u : R2d} (hd0 : d ≠ 0) (hp : p ∈ K) (hu : u ∈ interior K)
    (h : cross d (p - v) * cross d (u - v) < 0) : ∃ τ : ℝ, τ ≠ 0 ∧ v + τ • d ∈ K := by
  obtain ⟨η, hη, hmv⟩ := exists_move isOpen_interior hu d
  have hu1 : u ∈ K := interior_subset hu
  have hu2 : u + η • d ∈ K := interior_subset (hmv η (by rw [abs_of_pos hη]))
  set A := cross d (p - v) with hA
  set B := cross d (u - v) with hB
  have hAB : A - B ≠ 0 := by
    intro h0
    rw [sub_eq_zero.1 h0] at h
    nlinarith [mul_self_nonneg B]
  set l := A / (A - B) with hl
  have l01 : 0 < l ∧ l < 1 := by
    rcases mul_neg_iff.1 h with ⟨a0, b0⟩ | ⟨a0, b0⟩
    · have hd : 0 < A - B := by linarith
      exact ⟨div_pos a0 hd, (div_lt_one hd).2 (by linarith)⟩
    · have hd : A - B < 0 := by linarith
      exact ⟨div_pos_of_neg_of_neg a0 hd, (div_lt_one_of_neg hd).2 (by linarith)⟩
  have hc : cross d ((1 - l) • p + l • u - v) = 0 := by
    rw [← ori_dir, ori_comb2 _ _ _ _ (by ring), ori_dir, ori_dir, ← hA, ← hB, hl]
    field_simp
    ring
  obtain ⟨τ, hτ⟩ := exists_smul_of_cross hd0 hc
  have e1 : (1 - l) • p + l • u = v + τ • d := by rw [← hτ]; abel
  have e2 : (1 - l) • p + l • (u + η • d) = v + (τ + l * η) • d := by
    rw [smul_add, ← add_assoc, e1]
    module
  by_cases h0 : τ = 0
  · refine ⟨τ + l * η, ?_, ?_⟩
    · rw [h0, zero_add]
      exact (mul_pos l01.1 hη).ne'
    · rw [← e2]
      exact hK hp hu2 (by linarith [l01.2]) l01.1.le (by ring)
  · refine ⟨τ, h0, ?_⟩
    rw [← e1]
    exact hK hp hu1 (by linarith [l01.2]) l01.1.le (by ring)
theorem mem_interior_of_steps {K : Set R2d} (hK : Convex ℝ K) (hi : (interior K).Nonempty) {v d y₁ y₂ : R2d} (hd0 : d ≠ 0) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (h1 : v + s • d ∈ K) (h2 : v + t • (-d) ∈ K) (hy₁ : y₁ ∈ K) (hy₂ : y₂ ∈ K)
    (hc₁ : cross d (y₁ - v) < 0) (hc₂ : 0 < cross d (y₂ - v)) : v ∈ interior K := by
  by_contra hv
  obtain ⟨f, hf, hf'⟩ := exists_support hK hi hv
  have g1 := hf _ h1
  have g2 := hf _ h2
  rw [map_add, map_smul, smul_eq_mul] at g1 g2
  rw [map_neg] at g2
  have fd : f d = 0 := by
    have k1 : 0 ≤ f d := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ s * f d) hs
    have k2 : 0 ≤ -f d := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ t * -f d) ht
    linarith
  have hn : 0 < ‖d‖ ^ 2 := by
    have := norm_pos_iff.2 hd0
    positivity
  have dec : ∀ w : R2d, ‖d‖ ^ 2 * f w = cross d w * f (J d) := by
    intro w
    have e : ‖d‖ ^ 2 • w = inner ℝ d w • d + cross d w • J d := by
      apply ext2 <;> simp only [norm_sq_eq, inner_eq, cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord] <;> ring
    have := congrArg f e
    rwa [map_smul, map_add, map_smul, map_smul, fd, smul_zero, zero_add, smul_eq_mul, smul_eq_mul] at this
  have p1 : 0 ≤ cross d (y₁ - v) * f (J d) := by
    rw [← dec, map_sub]
    exact mul_nonneg hn.le (by linarith [hf y₁ hy₁])
  have p2 : 0 ≤ cross d (y₂ - v) * f (J d) := by
    rw [← dec, map_sub]
    exact mul_nonneg hn.le (by linarith [hf y₂ hy₂])
  have q1 : f (J d) ≤ 0 := by
    by_contra h
    linarith [mul_neg_of_neg_of_pos hc₁ (not_le.1 h)]
  have q2 : 0 ≤ f (J d) := nonneg_of_mul_nonneg_right p2 hc₂
  obtain ⟨a, ha⟩ := hi
  have h3 := dec (a - v)
  rw [le_antisymm q1 q2, mul_zero, map_sub] at h3
  have h4 := (mul_eq_zero.1 h3).resolve_left hn.ne'
  linarith [hf' a ha]
theorem count_aux {I E A B R X : Prop} [Decidable A] [Decidable B] [Decidable R] [Decidable X] (k1 : I → A ∧ B) (k2 : ¬I → ¬(A ∧ B))
    (k3 : E → ¬A ∧ ¬B) (k4 : ¬E → A ∨ B) (k5 : R ↔ ¬I) (k6 : X ↔ E) :
    (if A then 1 else 0) + (if B then 1 else 0) + (if R then 1 else 0) + (if X then 1 else 0) = 1 * 2 := by
  by_cases a1 : I <;> by_cases a2 : E <;> by_cases a3 : A <;> by_cases a4 : B <;> simp_all
namespace IsDelaunay
variable {Y : Finset R2d} {𝒯 : Finset (Finset R2d)}
open Classical in
def rim (Y : Finset R2d) : Finset R2d := Y.filter fun y => y ∈ frontier (convexHull ℝ (Y : Set R2d))
theorem card_eq (h : IsDelaunay Y 𝒯) (hY : Y.Nonempty) : 𝒯.card + (rim Y).card + 2 = 2 * Y.card := by
  classical
  have hi := h.interior_nonempty hY
  set K := convexHull ℝ (Y : Set R2d) with hKdef
  have hK : Convex ℝ K := convex_convexHull ℝ _
  have hsub : ∀ y ∈ Y, y ∈ K := fun y hy => subset_convexHull ℝ _ (Finset.mem_coe.2 hy)
  have hKcl : IsClosed K := Y.finite_toSet.isClosed_convexHull ℝ
  obtain ⟨d, hd0, hd⟩ := exists_genDir Y (isOpen_compl_singleton (x := (0 : R2d))) ⟨J (e 0), by
    intro h0
    have h1 := norm_J (e 0)
    rw [mem_singleton_iff.1 h0, norm_zero, norm_e] at h1
    exact zero_ne_one h1⟩
  replace hd0 : d ≠ 0 := hd0
  have ed : ∀ v ∈ Y, (v ∈ ent Y 𝒯 d ↔ ∃ t : ℝ, 0 < t ∧ v + t • d ∈ K) := fun v hv => by
    rw [mem_ent, and_iff_right hv, h.exists_enters_iff hd hv]
  have ed' : ∀ v ∈ Y, (v ∈ ent Y 𝒯 (-d) ↔ ∃ t : ℝ, 0 < t ∧ v + t • (-d) ∈ K) := fun v hv => by
    rw [mem_ent, and_iff_right hv, h.exists_enters_iff hd.neg hv]
  have rm : ∀ v ∈ Y, (v ∈ rim Y ↔ v ∉ interior K) := by
    intro v hv
    rw [rim, Finset.mem_filter, and_iff_right hv, ← hKdef, hKcl.frontier_eq, mem_sdiff, and_iff_right (hsub v hv)]
  have c1 : ∀ v ∈ Y, v ∈ interior K → v ∈ ent Y 𝒯 d ∧ v ∈ ent Y 𝒯 (-d) := by
    intro v hv hvi
    obtain ⟨η, hη, hmv⟩ := exists_move isOpen_interior hvi d
    refine ⟨(ed v hv).2 ⟨η, hη, interior_subset (hmv η (by rw [abs_of_pos hη]))⟩, (ed' v hv).2 ⟨η, hη, ?_⟩⟩
    have := interior_subset (hmv (-η) (by rw [abs_neg, abs_of_pos hη]))
    rwa [neg_smul, ← smul_neg] at this
  have c3 : ∀ v ∈ Y, Extreme Y d v → v ∉ ent Y 𝒯 d ∧ v ∉ ent Y 𝒯 (-d) := by
    intro v hv he
    constructor
    · intro h1
      obtain ⟨t, ht, hm⟩ := (ed v hv).1 h1
      exact extreme_not_mem hv hd hd0 he ht.ne' hm
    · intro h1
      obtain ⟨t, ht, hm⟩ := (ed' v hv).1 h1
      refine extreme_not_mem hv hd hd0 he (neg_ne_zero.2 ht.ne') ?_
      rwa [neg_smul, ← smul_neg]
  have nex : ∀ v, ¬ Extreme Y d v → (∃ y ∈ Y, cross d (y - v) < 0) ∧ ∃ y ∈ Y, 0 < cross d (y - v) := by
    intro v hv
    rw [Extreme, not_or] at hv
    push Not at hv
    exact hv
  have c2 : ∀ v ∈ Y, v ∉ interior K → ¬ (v ∈ ent Y 𝒯 d ∧ v ∈ ent Y 𝒯 (-d)) := by
    rintro v hv hvi ⟨h1, h2⟩
    have hne : ¬ Extreme Y d v := fun he => (c3 v hv he).1 h1
    obtain ⟨⟨y₁, hy₁, k1⟩, y₂, hy₂, k2⟩ := nex v hne
    obtain ⟨s, hs, hms⟩ := (ed v hv).1 h1
    obtain ⟨t, ht, hmt⟩ := (ed' v hv).1 h2
    exact hvi (mem_interior_of_steps hK hi hd0 hs ht hms hmt (hsub _ hy₁) (hsub _ hy₂) k1 k2)
  have c4 : ∀ v ∈ Y, ¬ Extreme Y d v → v ∈ ent Y 𝒯 d ∨ v ∈ ent Y 𝒯 (-d) := by
    intro v hv hne
    obtain ⟨⟨y₁, hy₁, k1⟩, y₂, hy₂, k2⟩ := nex v hne
    obtain ⟨u, hu, hu0⟩ : ∃ u ∈ interior K, cross d (u - v) ≠ 0 := by
      obtain ⟨u, hu, hu'⟩ := dense_iff_inter_open.1 (dense_ori_ne (p := v) (q := v + d) (by simpa using hd0)) _ isOpen_interior hi
      exact ⟨u, hu, by rw [← ori_dir]; exact hu'⟩
    have hτ : ∃ τ : ℝ, τ ≠ 0 ∧ v + τ • d ∈ K := by
      rcases lt_or_gt_of_ne hu0 with u0 | u0
      · exact exists_step hK hd0 (hsub _ hy₂) hu (mul_neg_of_pos_of_neg k2 u0)
      · exact exists_step hK hd0 (hsub _ hy₁) hu (mul_neg_of_neg_of_pos k1 u0)
    obtain ⟨τ, h0, hm⟩ := hτ
    rcases lt_or_gt_of_ne h0 with h0 | h0
    · right
      refine (ed' v hv).2 ⟨-τ, by linarith, ?_⟩
      rwa [smul_neg, neg_smul, neg_neg]
    · exact Or.inl ((ed v hv).2 ⟨τ, h0, hm⟩)
  have hext : (Y.filter fun v => Extreme Y d v).card = 2 := by
    have hone : ∃ p ∈ Y, ∃ q ∈ Y, p ≠ q := by
      by_contra hcon
      push Not at hcon
      obtain ⟨y, hy⟩ := hY
      have : Y = {y} := Finset.eq_singleton_iff_unique_mem.2 ⟨hy, fun x hx => hcon x hx y hy⟩
      rw [hKdef, this] at hi
      simp at hi
    have sw : ∀ p q : R2d, cross d (q - p) = cross d q - cross d p := by
      intro p q
      simp only [cross, PiLp.sub_apply]
      ring
    obtain ⟨p, hp, hpm⟩ := Y.exists_min_image (fun y => cross d y) hY
    obtain ⟨q, hq, hqm⟩ := Y.exists_max_image (fun y => cross d y) hY
    have hinj : ∀ x ∈ Y, ∀ y ∈ Y, cross d x = cross d y → x = y := by
      intro x hx y hy hxy
      by_contra hne
      exact hd x hx y hy hne (by rw [sw, hxy, sub_self])
    have hpq : p ≠ q := by
      rintro rfl
      obtain ⟨x, hx, y, hy, hxy⟩ := hone
      apply hxy
      rw [hinj x hx p hp (le_antisymm (hqm x hx) (hpm x hx)), hinj y hy p hp (le_antisymm (hqm y hy) (hpm y hy))]
    rw [Finset.card_eq_two]
    refine ⟨p, q, hpq, ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hv, he | he⟩
      · left
        have := he p hp
        rw [sw] at this
        exact hinj v hv p hp (le_antisymm (by linarith) (hpm v hv))
      · right
        have := he q hq
        rw [sw] at this
        exact hinj v hv q hq (le_antisymm (hqm v hv) (by linarith))
    · rintro (rfl | rfl)
      · exact ⟨hp, Or.inl fun y hy => by rw [sw]; linarith [hpm y hy]⟩
      · exact ⟨hq, Or.inr fun y hy => by rw [sw]; linarith [hqm y hy]⟩
  suffices hs : (ent Y 𝒯 d).card + (ent Y 𝒯 (-d)).card + (rim Y).card + (Y.filter fun v => Extreme Y d v).card = 2 * Y.card by
    rw [hext] at hs
    rw [h.card_eq_sum subset_rfl hd]
    exact hs
  have hfil : ∀ S : Finset R2d, S ⊆ Y → S.card = ∑ v ∈ Y, if v ∈ S then 1 else 0 := by
    intro S hS
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hS]
  rw [hfil (ent Y 𝒯 d) (Finset.filter_subset _ _), hfil (ent Y 𝒯 (-d)) (Finset.filter_subset _ _),
    hfil (rim Y) (Finset.filter_subset _ _), hfil _ (Finset.filter_subset (fun v => Extreme Y d v) _), ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, mul_comm, Finset.card_eq_sum_ones, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v hv => ?_
  exact count_aux (c1 v hv) (c2 v hv) (c3 v hv) (c4 v hv) (rm v hv) (by rw [Finset.mem_filter, and_iff_right hv])
end IsDelaunay
end
end E99Hoop
end

section -- E99Hoop.Lattice.Reset
open Real
namespace E99Hoop.Lat
noncomputable section
theorem near_one_of_mul {s e : ℝ} {z : ℂ} (h0 : 0 ≤ s) (hz : ‖z‖ = 1) (h : ‖(s : ℂ) * z - 1‖ ≤ e) : ‖z - 1‖ ≤ 2 * e := by
  have h1 : |s - 1| ≤ e := by
    have := abs_norm_sub_norm_le ((s : ℂ) * z) 1
    rw [norm_mul, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0, mul_one, norm_one] at this
    exact this.trans h
  have e1 : z - 1 = ((s : ℂ) * z - 1) - ((s - 1 : ℝ) : ℂ) * z := by push_cast; ring
  rw [e1]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, hz, Complex.norm_real, Real.norm_eq_abs]
  linarith
theorem near_one_third {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (h : a * b * c = 1) : ‖c - 1‖ ≤ ‖a - 1‖ + ‖b - 1‖ := by
  have e1 : c - 1 = -((a - 1) * (b * c) + (b - 1) * c) := by linear_combination h
  rw [e1, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, hb, hc]
  linarith
theorem all_near_one {u : Fin 3 → ℂ} (h1 : ∀ i, ‖u i‖ = 1) (hp : u 0 * u 1 * u 2 = 1) {e : Fin 3 → ℝ} (he : ∀ i, 0 ≤ e i) {i j : Fin 3} (hij : i ≠ j)
    (hi : ‖u i - 1‖ ≤ e i) (hj : ‖u j - 1‖ ≤ e j) (k : Fin 3) : ‖u k - 1‖ ≤ e 0 + e 1 + e 2 := by
  have h0 := he 0
  have h1' := he 1
  have h2' := he 2
  have a2 := near_one_third (h1 0) (h1 1) (h1 2) hp
  have a1 := near_one_third (h1 0) (h1 2) (h1 1) (by linear_combination hp)
  have a0 := near_one_third (h1 1) (h1 2) (h1 0) (by linear_combination hp)
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hi hj ⊢ <;> linarith
theorem shiftLE_of_near {a W : G → ℂ} {E : G → ℝ} {r K K' q : ℝ} {j : Fin 3} {t : ℕ} (hq : 0 < q) (hE0 : ∀ n, 0 ≤ E n) (hW : ShiftLE W r j t K)
    (hE : ∑ n ∈ HX r, E n ≤ K') (h : ∀ n ∈ HX r, n + t • E99Hoop.Lat.E j ∈ HX r →
      q * ‖a (n + t • E99Hoop.Lat.E j) - a n‖ ≤ ‖W (n + t • E99Hoop.Lat.E j) - W n‖ + (E n + E (n + t • E99Hoop.Lat.E j))) :
    ShiftLE a r j t ((K + 2 * K') / q) := by
  rw [ShiftLE] at *
  rw [le_div_iff₀ hq, mul_comm, Finset.mul_sum]
  refine (Finset.sum_le_sum fun n hn => h n (Finset.mem_filter.1 hn).1 (Finset.mem_filter.1 hn).2).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : ∑ n ∈ (HX r).filter (fun n => n + t • E99Hoop.Lat.E j ∈ HX r), E n ≤ ∑ n ∈ HX r, E n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ => hE0 n
  have h2 : ∑ n ∈ (HX r).filter (fun n => n + t • E99Hoop.Lat.E j ∈ HX r), E (n + t • E99Hoop.Lat.E j) ≤ ∑ n ∈ HX r, E n := by
    rw [← Finset.sum_image (s := (HX r).filter (fun n => n + t • E99Hoop.Lat.E j ∈ HX r)) (g := fun n => n + t • E99Hoop.Lat.E j) (f := E)
      (fun _ _ _ _ hab => add_right_cancel hab)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => hE0 n
    intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hn
    exact (Finset.mem_filter.1 hp).2
  linarith
theorem reset : ∃ ε₀ > 0, ∃ C R₁ c₁ N : ℝ, 0 ≤ C ∧ 0 < c₁ ∧ ∀ (R K : ℝ) (m : ℕ) (δ : G → ℝ) (u W : Fin 3 → G → ℂ), R₁ ≤ R → 1 ≤ R → 0 ≤ K → K ≤ c₁ * R ^ 2 →
    1 ≤ m → N ≤ m → (∀ i n, ‖u i n‖ = 1) → (∀ n, u 0 n * u 1 n * u 2 n = 1) →
    (∀ (i : Fin 3) (t : ℕ), ShiftLE (W i) (115 / 100 * R) i t K) →
    (∀ i, L1 (W i - fun n => fm m (δ n) * wv δ u i n) (115 / 100 * R) ≤ K) →
    (∀ i, ∑ n ∈ HX (9 / 10 * R), ‖W i n - 1‖ ≤ ε₀ * R ^ 2) →
    ∃ (l : ℝ) (c : Fin 3 → ℂ), (∀ i, ‖c i‖ = 1) ∧ c 0 * c 1 * c 2 = 1 ∧ |l| * R ≤ 1 / 100 ∧
      ∀ i, ∑ n ∈ HX (105 / 100 * R), ‖wv δ u i n - plane l c i n‖ ≤ C * K := by
  obtain ⟨ε₂, hε₂, Cp, rp, hCp, hP⟩ := planeWaves nearConst
  obtain ⟨Cc, rc, hCc, hC⟩ := carry
  obtain ⟨Cn, rn, hCn, hN⟩ := nearConst 1 one_pos
  obtain ⟨Cf, hCf, hF⟩ := avgSymbol
  set Ku : ℝ := (1 + 2 * (Cn * 3 + 1)) / (3 / 4) with hKu
  have hKu0 : 0 ≤ Ku := by positivity
  refine ⟨min (1 / 100) (ε₂ / (12 * (Cc + 1))), by positivity, Cp * Ku + 4 * (Cn * 3), max (max rp rc) rn,
    min (1 / (100 * (Cn * 3 + 1))) (min (ε₂ / (12 * (Cc + 1))) (ε₂ / (Ku + 1))), 6 * Cf, by positivity, by positivity, ?_⟩
  intro R K m δ u W hR hR1 hK hKc hm hNm hu hprod hsh happ hone
  set ε₀ := min (1 / 100) (ε₂ / (12 * (Cc + 1))) with hε₀
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR1
  have hR0 : 0 < R ^ 2 := by positivity
  have k1 : (Cn * 3 + 1) * K ≤ 1 / 100 * R ^ 2 := by
    have h1 := hKc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hR0.le)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Cn * 3 + 1 by positivity)
    refine h2.trans (le_of_eq ?_)
    field_simp
  have k2 : 12 * (Cc + 1) * K ≤ ε₂ * R ^ 2 := by
    have h1 := hKc.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hR0.le)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 12 * (Cc + 1) by positivity)
    refine h2.trans (le_of_eq ?_)
    field_simp
  have k3 : Ku * K ≤ ε₂ * R ^ 2 := by
    have h1 := hKc.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hR0.le)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Ku + 1 by positivity)
    have h3 : (Ku + 1) * (ε₂ / (Ku + 1) * R ^ 2) = ε₂ * R ^ 2 := by field_simp
    rw [h3] at h2
    linarith
  have e1 : ε₀ ≤ 1 / 100 := min_le_left _ _
  have e0 : 0 ≤ ε₀ := by positivity
  have e2 : 12 * (Cc + 1) * ε₀ ≤ ε₂ := by
    have h2 := mul_le_mul_of_nonneg_left (min_le_right (1 / 100) (ε₂ / (12 * (Cc + 1)))) (show 0 ≤ 12 * (Cc + 1) by positivity)
    refine h2.trans (le_of_eq ?_)
    field_simp
  choose f hf using fun n => hF m (δ n) hm
  set h : G → ℝ := fun n => chi (δ n) * f n with hh
  have h0 : ∀ n, 0 ≤ h n := fun n => mul_nonneg (chi_nonneg _) (hf n).2.1
  have hfv : ∀ i n, fm m (δ n) * wv δ u i n = (h n : ℂ) * u i n := by
    intro i n
    rw [(hf n).1, wv, hh]
    push_cast
    ring
  set er : Fin 3 → G → ℝ := fun i n => ‖W i n - (h n : ℂ) * u i n‖ with her
  have her0 : ∀ i n, 0 ≤ er i n := fun i n => norm_nonneg _
  have hers : ∀ i, ∑ n ∈ HX (115 / 100 * R), er i n ≤ K := by
    intro i
    refine le_trans (le_of_eq ?_) (happ i)
    rw [L1]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [her, Pi.sub_apply, hfv]
  obtain ⟨A, hA1, hA2⟩ := hC R ((le_max_right _ _).trans ((le_max_left _ _).trans hR)) W K (ε₀ * R ^ 2) hK (by positivity) hsh hone
  have near1 : ∀ i, ∑ n ∈ HX (115 / 100 * R), ‖u i n - 1‖ ≤ ε₂ * R ^ 2 := by
    intro k
    classical
    set e : Fin 3 → G → ℝ := fun i n => 2 * ((if n ∈ A i then ‖W i n - 1‖ else 0) + er i n) with he
    have he0 : ∀ i n, 0 ≤ e i n := by
      intro i n
      have : 0 ≤ (if n ∈ A i then ‖W i n - 1‖ else 0) := by split_ifs <;> positivity
      have := her0 i n
      simp only [he]
      linarith
    have hb : ∀ i n, n ∈ A i → ‖u i n - 1‖ ≤ e i n := by
      intro i n hn
      refine near_one_of_mul (h0 n) (hu i n) ?_
      rw [if_pos hn]
      have e3 : (h n : ℂ) * u i n - 1 = (W i n - 1) - (W i n - (h n : ℂ) * u i n) := by ring
      rw [e3]
      exact norm_sub_le _ _
    have hs : ∀ i, ∑ n ∈ HX (115 / 100 * R), e i n ≤ 2 * (Cc * (K + ε₀ * R ^ 2) + K) := by
      intro i
      simp only [he]
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have h3 : ∑ n ∈ HX (115 / 100 * R), (if n ∈ A i then ‖W i n - 1‖ else 0) = ∑ n ∈ A i, ‖W i n - 1‖ := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext n
        rw [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨(hA2 i).1 h, h⟩⟩
      rw [h3]
      have := (hA2 i).2
      have := hers i
      linarith
    have h4 : ∑ n ∈ HX (115 / 100 * R), ‖u k n - 1‖ ≤ ∑ n ∈ HX (115 / 100 * R), (e 0 n + e 1 n + e 2 n) := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨i, j, hij, hi, hj⟩ := hA1 n hn
      exact all_near_one (u := fun i => u i n) (fun i => hu i n) (hprod n) (e := fun i => e i n) (fun i => he0 i n) hij (hb i n hi) (hb j n hj) k
    refine h4.trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have := hs 0
    have := hs 1
    have := hs 2
    have h5 : 12 * (Cc + 1) * ε₀ * R ^ 2 ≤ ε₂ * R ^ 2 := by gcongr
    have h6 : 0 ≤ ε₀ * R ^ 2 := by positivity
    have h7 : 0 ≤ Cc * K := by positivity
    linarith
  have hsh2 : ∀ (i : Fin 3) (t : ℕ), ShiftLE (fun n => (h n : ℂ)) (115 / 100 * R) i t (3 * K) := by
    intro i t
    have h3 := shiftLE_of_near (a := fun n => (h n : ℂ)) (W := W i) (E := er i) (q := 1) one_pos (her0 i) (hsh i t) (hers i) (by
      intro n _ _
      set n' := n + t • E99Hoop.Lat.E i
      have h5 : ∀ n, ‖(h n : ℂ) * u i n‖ = h n := fun n => by
        rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 n)]
      rw [one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← h5 n', ← h5 n]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      have e3 : (h n' : ℂ) * u i n' - (h n : ℂ) * u i n = (W i n' - W i n) + ((W i n - (h n : ℂ) * u i n) - (W i n' - (h n' : ℂ) * u i n')) := by ring
      rw [e3]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _)))
    refine le_trans h3 (le_of_eq ?_)
    ring
  have hrn : rn ≤ 115 / 100 * R := by
    have := (le_max_right _ _).trans hR
    linarith
  obtain ⟨M, hM⟩ := hN (115 / 100 * R) hrn (fun n => (h n : ℂ)) (3 * K) 0 1 (by positivity) (by decide) (fun t _ => hsh2 0 t) (fun t _ => hsh2 1 t)
  set r := 99 / 100 * (115 / 100 * R) with hr
  have hrR : r ≤ 115 / 100 * R := by rw [hr]; linarith
  set d : G → ℝ := fun n => ‖(h n : ℂ) - M‖ with hd
  have hd0 : ∀ n, 0 ≤ d n := fun n => norm_nonneg _
  have hds : ∑ n ∈ HX r, d n ≤ Cn * 3 * K := by
    rw [mul_assoc]
    exact hM
  have hMn : ‖M - 1‖ ≤ 1 / 4 := by
    have h3 : ∀ n ∈ HX (9 / 10 * R), ‖M - 1‖ ≤ d n + (er 0 n + ‖W 0 n - 1‖) := by
      intro n _
      have h5 : ‖(h n : ℂ) * u 0 n‖ = h n := by
        rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 n)]
      have h6 : ‖(h n : ℂ) - 1‖ ≤ er 0 n + ‖W 0 n - 1‖ := by
        have h7 := abs_norm_sub_norm_le ((h n : ℂ) * u 0 n) 1
        rw [h5, norm_one] at h7
        have h8 : ‖(h n : ℂ) - 1‖ = |h n - 1| := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [h8]
        refine h7.trans ?_
        have e3 : (h n : ℂ) * u 0 n - 1 = (W 0 n - 1) - (W 0 n - (h n : ℂ) * u 0 n) := by ring
        rw [e3]
        refine (norm_sub_le _ _).trans ?_
        rw [add_comm]
      have e4 : M - 1 = ((h n : ℂ) - 1) - ((h n : ℂ) - M) := by ring
      rw [e4]
      refine (norm_sub_le _ _).trans ?_
      simp only [hd]
      linarith
    have h4 := Finset.sum_le_sum h3
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_add_distrib] at h4
    have h5 : ∑ n ∈ HX (9 / 10 * R), d n ≤ Cn * 3 * K :=
      (Finset.sum_le_sum_of_subset_of_nonneg (HX_mono (by rw [hr]; linarith)) fun n _ _ => hd0 n).trans hds
    have h6 : ∑ n ∈ HX (9 / 10 * R), er 0 n ≤ K :=
      (Finset.sum_le_sum_of_subset_of_nonneg (HX_mono (by linarith)) fun n _ _ => her0 0 n).trans (hers 0)
    have h7 := hone 0
    have h8 := le_card_HX (r := 9 / 10 * R) (by linarith)
    have h9 : ε₀ * R ^ 2 ≤ 1 / 100 * R ^ 2 := by gcongr
    have h10 : R ^ 2 / 5 * ‖M - 1‖ ≤ ((HX (9 / 10 * R)).card : ℝ) * ‖M - 1‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      nlinarith
    have h11 : R ^ 2 * ‖M - 1‖ ≤ R ^ 2 * (1 / 10) := by linarith
    have := le_of_mul_le_mul_left h11 hR0
    linarith
  have hMl : 3 / 4 ≤ ‖M‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - M)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at this
    linarith
  have hcut : ∀ i n, ‖wv δ u i n - u i n‖ ≤ 4 * d n := by
    intro i n
    have e3 : wv δ u i n - u i n = ((chi (δ n) - 1 : ℝ) : ℂ) * u i n := by rw [wv]; push_cast; ring
    rw [e3, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have c0 := chi_nonneg (δ n)
    have c1 := chi_le_one (δ n)
    by_cases hb : 1 / 4 ≤ d n
    · rw [abs_le]
      constructor <;> linarith
    · rw [not_le] at hb
      have h5 : ‖(h n : ℂ) - 1‖ ≤ 1 / 2 := by
        have e4 : (h n : ℂ) - 1 = ((h n : ℂ) - M) + (M - 1) := by ring
        rw [e4]
        refine (norm_add_le _ _).trans ?_
        have : ‖(h n : ℂ) - M‖ < 1 / 4 := hb
        linarith
      have h8 : ‖(h n : ℂ) - 1‖ = |h n - 1| := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [h8, abs_le] at h5
      have h9 : 1 / 2 ≤ chi (δ n) * f n := by linarith [h5.1]
      have f0 := (hf n).2.1
      have f1 := (hf n).2.2.1
      have g1 : 1 / 2 ≤ f n := h9.trans (mul_le_of_le_one_left f0 c1)
      have g2 : chi (δ n) ≠ 0 := by
        intro h10
        rw [h10, zero_mul] at h9
        norm_num at h9
      have g3 := (hf n).2.2.2 g1 (abs_lt_of_chi_ne g2).le
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      have g4 : Cf / m ≤ 1 / 6 := by
        rw [div_le_iff₀ hm']
        linarith
      rw [chi_eq_one (g3.trans g4)]
      simpa using hd0 n
  have hush : ∀ (i : Fin 3) (t : ℕ), ShiftLE (u i) r i t (Ku * K) := by
    intro i t
    have hE : ∑ n ∈ HX r, (d n + er i n) ≤ (Cn * 3 + 1) * K := by
      rw [Finset.sum_add_distrib]
      have := (Finset.sum_le_sum_of_subset_of_nonneg (HX_mono hrR) fun n _ _ => her0 i n).trans (hers i)
      linarith
    have h3 := shiftLE_of_near (a := u i) (W := W i) (E := fun n => d n + er i n) (q := 3 / 4) (by norm_num) (fun n => add_nonneg (hd0 n) (her0 i n))
      ((hsh i t).mono hrR le_rfl) hE (by
      intro n _ _
      set n' := n + t • E99Hoop.Lat.E i
      have h5 : ∀ n, ‖W i n - M * u i n‖ ≤ d n + er i n := fun n => by
        have e3 : W i n - M * u i n = ((h n : ℂ) - M) * u i n + (W i n - (h n : ℂ) * u i n) := by ring
        rw [e3]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, hu, mul_one]
      calc 3 / 4 * ‖u i n' - u i n‖ ≤ ‖M‖ * ‖u i n' - u i n‖ := by gcongr
        _ = ‖(W i n' - W i n) + ((W i n - M * u i n) - (W i n' - M * u i n'))‖ := by
          rw [← norm_mul]
          congr 1
          ring
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans (add_le_add (h5 n) (h5 n')))))
    refine le_trans h3 (le_of_eq ?_)
    rw [hKu]
    ring
  have hrR' : R ≤ r := by rw [hr]; linarith
  have hr2 : R ^ 2 ≤ r ^ 2 := by gcongr
  have hrp : rp ≤ r := ((le_max_left _ _).trans ((le_max_left _ _).trans hR)).trans hrR'
  obtain ⟨l, c, hc1, hc2, hl, hs⟩ := hP r hrp u (Ku * K) (by positivity) (k3.trans (by gcongr)) hu hprod hush (fun i =>
    ((Finset.sum_le_sum_of_subset_of_nonneg (HX_mono hrR) fun n _ _ => norm_nonneg _).trans (near1 i)).trans (by gcongr))
  refine ⟨l, c, hc1, hc2, (mul_le_mul_of_nonneg_left hrR' (abs_nonneg l)).trans hl, fun i => ?_⟩
  have h5 : ∑ n ∈ HX (105 / 100 * R), ‖wv δ u i n - plane l c i n‖ ≤ ∑ n ∈ HX (105 / 100 * R), (4 * d n + ‖u i n - plane l c i n‖) := by
    refine Finset.sum_le_sum fun n _ => ?_
    refine (norm_sub_le_norm_sub_add_norm_sub _ (u i n) _).trans (add_le_add (hcut i n) le_rfl)
  refine h5.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h6 : ∑ n ∈ HX (105 / 100 * R), d n ≤ Cn * 3 * K :=
    (Finset.sum_le_sum_of_subset_of_nonneg (HX_mono (by rw [hr]; linarith)) fun n _ _ => hd0 n).trans hds
  have h7 : ∑ n ∈ HX (105 / 100 * R), ‖u i n - plane l c i n‖ ≤ Cp * (Ku * K) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (HX_mono (by rw [hr]; linarith)) fun n _ _ => norm_nonneg _).trans (hs i)
  linarith
end
end E99Hoop.Lat
end
