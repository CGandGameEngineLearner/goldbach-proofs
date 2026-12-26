import Mathlib
import Conjectures.TriangleLogSaving.Of04.Limits
import Conjectures.TriangleLogSaving.Of04.Geometry

namespace ON01
open Finset OA07Frame OF02Frame OF05 OF04
open scoped Classical
noncomputable section

def Single (e : ℕ) (G : Finset ℕ) (C : Finset ℕ) :=
  ∃ w v, goodS w ∧ goodS v ∧ ¬ eqDS w v ∧ RowsAgree e w v ∧ equalSq w v C ∧
    Flipped e w v = G ∧ (e = 179 ∨ score w e ≠ score v e)

/-- A candidate already restores injectivity with all original rows. -/
lemma erased_diff {x : Edge} (hx : x ∈ candidates false) {e : ℕ}
    {w v : ℕ → ℝ} (hw : goodS w) (hv : goodS v) (hn : ¬ eqDS w v)
    (hr : RowsAgree e w v) (hc : equalSq w v (pairSet x)) :
    score w e ≠ score v e := by
  intro heq
  apply hn ((OF04.one hx).2 w v hw hv ?_)
  intro C hC
  rcases mem_insert.mp hC with rfl | ho
  · exact hc
  apply sq_oldS_iff.mpr _ C ho
  intro i hi
  by_cases hi' : i = e
  · rw [hi', heq]
  exact hr _ (mem_erase.mpr ⟨hi',hi⟩)

private lemma identify {e : ℕ} (he : e ∈ I) {G : Finset ℕ}
    {w v : ℕ → ℝ} (hw : goodS w) (hv : goodS v) (hn : ¬ eqDS w v)
    (hr : RowsAgree e w v) (hf : Flipped e w v = G)
    (hd : e = 179 ∨ score w e ≠ score v e) :
    ∃ p ∈ patterns, key p = (e,G) := by
  have he180 : e < 180 := lt_trans (mem_range.mp he) (by decide : 179 < 180)
  have h := OF01Proof.mem_P20_of_good (G := G) he180 hw hv hn hr hf hd
  rwa [catalogue, List.mem_toFinset, List.mem_map] at h

/- To recover the exact flips from the OF04 mass witnesses, it suffices to
   distinguish patterns with the same erasure. The following three auxiliary
   pairs separate these patterns. They need not be candidates themselves. -/
private def probes : List Edge := [(0,58), (44,75), (0,44)]

private lemma probe_basic {u : Edge} (hu : u ∈ probes) : Basic u := by
  simp only [probes, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl <;> unfold Basic D <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem separated :
    (patterns.all fun p => patterns.all fun q =>
      p.er != q.er || p.flips == q.flips ||
        probes.any fun u => flat p u && passes q u.1 u.2) = true := by
  decide +kernel

private lemma exact_flips {p : Pattern} (hp : p ∈ patterns) (he : p.er ∈ I)
    {w v : ℕ → ℝ} (hw : goodS w) (hv : goodS v) (hn : ¬ eqDS w v)
    (hr : RowsAgree p.er w v) (hd : score w p.er ≠ score v p.er)
    (hflat : ∀ u : Edge, Basic u → flat p u = true → equalSq w v (pairSet u)) :
    Flipped p.er w v = p.flips.toFinset := by
  obtain ⟨q,hq,hk⟩ := identify he hw hv hn hr rfl (.inr hd)
  change (q.er, q.flips.toFinset) = (p.er, Flipped p.er w v) at hk
  obtain ⟨her,hf⟩ := Prod.mk.inj hk
  have hs := List.all_eq_true.mp (List.all_eq_true.mp separated p hp) q hq
  have hc : p.flips = q.flips ∨ ∃ u ∈ probes, flat p u = true ∧ passes q u.1 u.2 = true := by
    simpa [her, List.any_eq_true] using hs
  rcases hc with h | ⟨u,hu,hflat',hpass⟩
  · rw [h, hf]
  · have bu := probe_basic hu
    have hqf : Flipped q.er w v = q.flips.toFinset := by rw [her,hf]
    have hqr : RowsAgree q.er w v := by rw [her]; exact hr
    exact (rules_out hq bu.1 bu.2.1 bu.2.2.ne hpass hw hv hn hqr hqf
      (hflat u bu hflat')).elim

/-- The flat and nonflat cases use the catalogue and mass construction of
    OF05 and OF04. The book lookup follows OF04.must_pass (kanfanle233). -/
private lemma realize {x : Edge} (hx : x ∈ candidates false)
    {p : Pattern} (hp : p ∈ patterns) (he : p.er ∈ I) (hm : miss false p x = true) :
    Single p.er p.flips.toFinset (pairSet x) := by
  by_cases hz : flat p x = true
  · obtain ⟨_,_,w,v,hw,hv,hn,hr,hf,hd⟩ := OF01Proof.pos_witness_of_mem_P20 (index_ok hp)
    obtain ⟨r,_,hs⟩ := scaled hp hn hf
    exact ⟨w,v,goodS_of_posS hw,goodS_of_posS hv,hn,hr,flat_eq hp hs (basic hx) hz,hf,hd⟩
  obtain ⟨b,hs,hcov⟩ := getBook false hp
  have hsoft : x ∈ b.soft := by
    have h := List.all_eq_true.mp hcov x hx
    simpa [hm,hz] using h
  obtain ⟨hall,hallsoft⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨z,hz',hfit⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp hallsoft x hsoft)).1
  obtain ⟨w,v,hw,hv,hn,hr,hcuts⟩ := from_mass hp (List.all_eq_true.mp hall z hz')
  have hc := hcuts x (basic hx) (.inr hfit)
  have hd := erased_diff hx hw hv hn hr hc
  have hf := exact_flips hp he hw hv hn hr hd fun u hu h => hcuts u hu (.inl h)
  exact ⟨w,v,hw,hv,hn,hr,hc,hf,.inr hd⟩

theorem single_iff {x : Edge} (hx : x ∈ candidates false) {e : ℕ} (he : e ∈ I)
    (G : Finset ℕ) :
    Single e G (pairSet x) ↔ ∃ p ∈ patterns, key p = (e,G) ∧ miss false p x = true := by
  constructor
  · rintro ⟨w,v,hw,hv,hn,hr,hc,hf,hd⟩
    obtain ⟨p,hp,hk⟩ := identify he hw hv hn hr hf hd
    refine ⟨p,hp,hk,?_⟩
    change (p.er, p.flips.toFinset) = (e,G) at hk
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hk
    by_cases hz : flat p x = true
    · exact flat_miss false hz
    have b := basic hx
    have hb : blocks p x.1 x.2 ≠ true := by
      intro block
      have hpass : passes p x.1 x.2 = true :=
        Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr (fun h => hz (beq_iff_eq.mpr h)),block⟩
      exact rules_out hp b.1 b.2.1 b.2.2.ne hpass hw hv hn hr hf hc
    simp [miss,hb]
  · rintro ⟨p,hp,hk,hm⟩
    change (p.er, p.flips.toFinset) = (e,G) at hk
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hk
    exact realize hx hp he hm

end
end ON01
