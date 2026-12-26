import Conjectures.TriangleLogSaving.Of04.Sets

namespace OF04
open Finset OA07Frame OF02Frame OF05
open scoped Classical
noncomputable section

lemma positive {t : Bool} {w} (hw : posS w) : domain t w := by
  cases t
  · exact goodS_of_posS hw
  · exact hw

lemma flat_eq {p : Pattern} (hp : p ∈ patterns) {w v : ℕ → ℝ}
    {r : ℝ} (hd : ∀ x ∈ D, (w-v) x = r * realVec p.d x)
    {c : Edge} (hc : Basic c) (hf : flat p c = true) :
    equalSq w v (pairSet c) := by
  have he := pair_delta (verified_mem hp) hc.1 hc.2.1 hc.2.2.ne hd
  rw [show p.d c.1 + p.d c.2 = 0 from beq_iff_eq.mp hf, Int.cast_zero, mul_zero] at he
  exact congrArg (fun x : ℝ => x^2) (sub_eq_zero.mp he)

lemma both_flat (t : Bool) {p : Pattern} (hp : p ∈ patterns) {c d : Edge}
    (hc : Basic c) (hd : Basic d) (hf : flat p c = true) (hg : flat p d = true) :
    ∃ w v, domain t w ∧ domain t v ∧ ¬ eqDS w v ∧ RowsAgree p.er w v ∧
      equalSq w v (pairSet c) ∧ equalSq w v (pairSet d) := by
  obtain ⟨_,_,w,v,hw,hv,hn,hs,ha,_⟩ := OF01Proof.pos_witness_of_mem_P20 (index_ok hp)
  obtain ⟨r,_,hr⟩ := scaled hp hn ha
  exact ⟨w,v,positive hw,positive hv,hn,hs,flat_eq hp hr hc hf,flat_eq hp hr hd hg⟩

lemma from_mass {t : Bool} {p : Pattern} (hp : p ∈ patterns) {z : ℕ}
    (hz : correct t p z = true) :
    ∃ w v, domain t w ∧ domain t v ∧ ¬ eqDS w v ∧ RowsAgree p.er w v ∧
      ∀ c : Edge, Basic c → (flat p c = true ∨ fits z c = true) → equalSq w v (pairSet c) := by
  let m := getS20 z
  let w := realVec m + realVec p.d
  let v := realVec m - realVec p.d
  simp only [correct, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at hz
  obtain ⟨⟨⟨h1,h2⟩,ht⟩,h3⟩ := hz
  have valid {u : ℕ → ℝ} (hu : ∀ x, (m x : ℝ) - |(p.d x : ℝ)| ≤ u x) : domain t u := by
    unfold domain
    split
    · rename_i h
      intro x hx
      have hl : |(p.d x : ℝ)| < (m x : ℝ) := by
        exact_mod_cast (ht.resolve_left (by simp [h])) x (mem_range.mp hx)
      exact (sub_pos.mpr hl).trans_le (hu x)
    exact good_of_mass h1 h2 hu
  have hw : domain t w := valid fun x => by
    change (m x : ℝ) - |(p.d x : ℝ)| ≤ (m x : ℝ) + (p.d x : ℝ)
    linarith only [neg_le_abs (p.d x : ℝ)]
  have hv : domain t v := valid fun x => sub_le_sub_left (le_abs_self (p.d x : ℝ)) (m x : ℝ)
  have h := verified_mem hp
  have hn : ¬ eqDS w v := by
    intro heq
    have hz : ∑ x ∈ R p.pivot, realVec p.d x = 0 := by
      apply sum_eq_zero
      intro x hx
      have ht : realVec m x + realVec p.d x = realVec m x - realVec p.d x := heq x (inside _ hx)
      linarith
    rw [real_part _ (mem_range.mpr h.2.2.2.1.1)] at hz
    exact h.2.2.2.1.2 (Int.cast_injective hz)
  refine ⟨w,v,hw,hv,hn,?_,?_⟩
  · intro i hi
    obtain ⟨hne,hiI⟩ := mem_erase.mp hi
    have ha' : score w i = score (realVec m) i + score (realVec p.d) i := by
      simp only [w, score, Pi.add_apply, sum_add_distrib]
      ring
    have hb' : score v i = score (realVec m) i - score (realVec p.d) i := by
      simp only [v, score, Pi.sub_apply, sum_sub_distrib]
      ring
    rw [ha',hb']
    rcases (h.2.2.1 i (mem_range.mp hiI)).resolve_left hne with hf | hz
    · have hm : 2 * part m i = total m := h3 i hf
      have hm' : score (realVec m) i = 0 := by
        rw [score, real_sum, real_part _ hiI, ← hm]
        push_cast
        ring
      rw [hm']; ring
    · have hd : score (realVec p.d) i = 0 := by
        rw [score, real_sum, real_part _ hiI, h.1, hz]
        norm_num
      rw [hd]; ring
  · intro c hc hc'
    rcases hc' with hf | hf
    · apply flat_eq hp (r := 2) _ hc hf
      intro x _
      simp only [w,v,Pi.sub_apply,Pi.add_apply]
      ring
    have hm : 2 * (m c.1 + m c.2) = total m := beq_iff_eq.mp hf
    apply sq_eq_sq_iff_eq_or_eq_neg.mpr
    right
    have hab := pair_sub hc.1 hc.2.1
    rw [pairSet,linS,linS,lin_eq_score_gen _ hab,lin_eq_score_gen _ hab]
    simp only [w,v, Pi.add_apply,Pi.sub_apply,sum_add_distrib,sum_sub_distrib]
    rw [real_sum m, ← hm, sum_pair hc.2.2.ne]
    simp only [realVec,Int.cast_mul,Int.cast_ofNat,Int.cast_add]
    ring

end
end OF04
