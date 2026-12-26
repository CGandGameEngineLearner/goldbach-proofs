import Conjectures.TriangleLogSaving.Of05.Geometry

namespace OF05
open Finset OA07Frame OF02Frame
open scoped Classical
noncomputable section

lemma erase_ok {e : ℕ} (he : e ∈ I) {r : ℕ} (h : r = e ∨ r = 179)
    {w v : ℕ → ℝ} (hs : RowsAgree r w v) : RowsAgree e w v := by
  intro i hi
  obtain ⟨hne,hiI⟩ := mem_erase.mp hi
  exact hs _ (mem_erase.mpr ⟨by have : i < 179 := mem_range.mp hiI; omega,hiI⟩)

lemma index_ok {p : Pattern} (hp : p ∈ patterns) : key p ∈ OF01Proof.P20 := by
  rw [catalogue, List.mem_toFinset]
  exact List.mem_map_of_mem hp

lemma zero_bad {p : Pattern} (hp : p ∈ patterns) {a b : ℕ}
    (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b) (h0 : p.d a + p.d b = 0)
    {e : ℕ} (he : e ∈ I) (hr : p.er = e ∨ p.er = 179) : e ∈ bad {a,b} := by
  obtain ⟨_,_,w,v,hw,hv,hn,hs,hf,_⟩ := OF01Proof.pos_witness_of_mem_P20 (index_ok hp)
  obtain ⟨c,_,hd⟩ := scaled hp hn hf
  have hdiff := pair_delta (verified_mem hp) ha hb hab hd
  rw [h0, Int.cast_zero, mul_zero] at hdiff
  exact mem_bad.mpr ⟨he,w,v,goodS_of_posS hw,goodS_of_posS hv,hn,erase_ok he hr hs,
    congrArg (fun x : ℝ => x^2) (sub_eq_zero.mp hdiff)⟩

lemma good_of_mass {m d : ℕ → ℤ} {u : ℕ → ℝ}
    (h1 : ∀ x < 171, |d x| ≤ m x)
    (h2 : 3 ≤ ((List.range 171).filter fun x => decide (|d x| < m x)).length)
    (hu : ∀ x, (m x : ℝ) - |(d x : ℝ)| ≤ u x) : goodS u := by
  have hge (x : ℕ) (hx : x ∈ D) : |(d x : ℝ)| ≤ (m x : ℝ) := by
    exact_mod_cast h1 x (mem_range.mp hx)
  refine ⟨fun x hx => (sub_nonneg.mpr (hge x hx)).trans (hu x), ?_⟩
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)] at h2
  apply h2.trans
  apply card_le_card
  intro x hx
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
  have ht : |(d x : ℝ)| < (m x : ℝ) := by exact_mod_cast hx.2
  exact mem_filter.mpr ⟨mem_range.mpr hx.1, (sub_pos.mpr ht).trans_le (hu x)⟩

lemma mass_bad {p : Pattern} (hp : p ∈ patterns) {z : Example}
    (hwit : witnessCheck p z = true)
    (ha : z.a ∈ D) (hb : z.b ∈ D) (hab : z.a ≠ z.b)
    {e : ℕ} (he : e ∈ I) (hr : p.er = e ∨ p.er = 179) : e ∈ bad {z.a,z.b} := by
  let m := getS20 z.mass
  let w := realVec m + realVec p.d
  let v := realVec m - realVec p.d
  simp only [witnessCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    beq_iff_eq] at hwit
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := hwit
  have hw : goodS w := good_of_mass h1 h2 fun x => by
    change (m x : ℝ) - |(p.d x : ℝ)| ≤ (m x : ℝ) + (p.d x : ℝ)
    linarith only [neg_le_abs (p.d x : ℝ)]
  have hv : goodS v := good_of_mass h1 h2 fun x => by
    exact sub_le_sub_left (le_abs_self (p.d x : ℝ)) (m x : ℝ)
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
  refine mem_bad.mpr ⟨he,w,v,hw,hv,hn,erase_ok he hr ?_,?_⟩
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
  · have hm : 2 * (m z.a + m z.b) = total m := h4
    apply sq_eq_sq_iff_eq_or_eq_neg.mpr
    right
    rw [linS,linS,lin_eq_score_gen _ (pair_sub ha hb),lin_eq_score_gen _ (pair_sub ha hb)]
    simp only [w,v, Pi.add_apply,Pi.sub_apply,sum_add_distrib,sum_sub_distrib]
    rw [real_sum m, ← hm, sum_pair hab]
    simp only [realVec,Int.cast_mul,Int.cast_ofNat,Int.cast_add]
    ring

lemma choose_er {p : Pattern} (hp : p ∈ patterns) :
    ∃ e ∈ I, p.er = e ∨ p.er = 179 := by
  have h : p.er < 180 := (OF01Proof.pos_witness_of_mem_P20 (index_ok hp)).1
  by_cases h' : p.er = 179
  · exact ⟨0,mem_range.mpr (by decide),Or.inr h'⟩
  exact ⟨p.er,mem_range.mpr (by omega),Or.inl rfl⟩

lemma failure {a b : ℕ} (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b)
    (ht : fails a b = true) : (bad {a,b}).Nonempty := by
  simp only [fails, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at ht
  rcases ht with ⟨p,hp,h0⟩ | ⟨z,hz,rfl,rfl⟩
  · obtain ⟨e,he,hr⟩ := choose_er hp
    exact ⟨e, zero_bad hp ha hb hab h0 he hr⟩
  · obtain ⟨p,hp,hwit⟩ := example_spec hz
    obtain ⟨e,he,hr⟩ := choose_er hp
    exact ⟨e, mass_bad hp hwit ha hb hab he hr⟩

end
end OF05
