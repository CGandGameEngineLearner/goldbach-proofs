import Mathlib

open Set Filter

theorem Conjectures.EdgePublic.TypeiiTriangularSpacingMinimum : (by
  classical
  exact (∀ (f v w : ℝ → ℝ) (a b μ : ℝ), 0 < a → 0 < b → 0 < μ →
  (∀ x, a ≤ x → HasDerivAt f (v x) x ∧ HasDerivAt v (w x) x ∧ v x < 0 ∧ 0 < w x) →
  let m := fun x => f x - x * v x / 2
  let g := fun x => (f x - μ) / (b * x ^ 2)
  μ < m a → Filter.Tendsto m Filter.atTop (nhds 0) →
  ∃ r, a < r ∧ m r = μ ∧ g r = v r / (2 * b * r) ∧ g r < 0 ∧
    ∀ x, a ≤ x → x ≠ r → m x ≠ μ ∧ g r < g x)) := by
  intro f v w a b μ ha hb hμ h m g hma ht
  have dm (x : ℝ) (hx : a ≤ x) : HasDerivAt m ((v x - x * w x) / 2) x := by
    obtain ⟨hf, hv, _, _⟩ := h x hx
    convert hf.sub (((hasDerivAt_id' x).mul hv).div_const 2) using 1
    ring
  have cm : ContinuousOn m (Ici a) :=
    fun x hx => (dm x hx).continuousAt.continuousWithinAt
  have am : StrictAntiOn m (Ici a) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici a) cm
    intro x hx
    have hax : a ≤ x := interior_subset hx
    rw [(dm x hax).deriv]
    exact div_neg_of_neg_of_pos (sub_neg.mpr ((h x hax).2.2.1.trans
      (mul_pos (ha.trans_le hax) (h x hax).2.2.2))) (by norm_num)
  obtain ⟨t, hat, hmt⟩ := ((eventually_ge_atTop a).and (ht.eventually (gt_mem_nhds hμ))).exists
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc' hat
    (cm.mono Icc_subset_Ici_self) (show μ ∈ Icc (m t) (m a) from ⟨le_of_lt hmt, hma.le⟩)
  have har : a < r := hr.1.lt_of_ne (by intro e; rw [e, he] at hma; exact lt_irrefl _ hma)
  have hr0 := ha.trans har
  have val : g r = v r / (2 * b * r) := by
    change f r - r * v r / 2 = μ at he
    change (f r - μ) / (b * r ^ 2) = _
    rw [← he]
    field_simp
    ring
  refine ⟨r, har, he, val, val.trans_lt (div_neg_of_neg_of_pos (h r har.le).2.2.1
    (by positivity)), ?_⟩
  have dg (x : ℝ) (hx : a ≤ x) : HasDerivAt g (2 * (μ - m x) / (b * x ^ 3)) x := by
    have hx0 := ha.trans_le hx
    convert ((h x hx).1.sub_const μ).fun_div ((hasDerivAt_pow 2 x).const_mul b)
      (by positivity) using 1
    dsimp [m]
    norm_num
    field_simp
    ring
  have cg : ContinuousOn g (Ici a) :=
    fun x hx => (dg x hx).continuousAt.continuousWithinAt
  intro x hx hne
  refine ⟨fun e => hne (am.injOn hx har.le (e.trans he.symm)), ?_⟩
  rcases lt_or_gt_of_ne hne with hxr | hrx
  · have ag : StrictAntiOn g (Icc a r) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc a r) (cg.mono Icc_subset_Ici_self)
      rw [interior_Icc]
      intro y hy
      have hy0 := ha.trans hy.1
      rw [(dg y hy.1.le).deriv]
      have hmy : μ < m y := he ▸ am hy.1.le har.le hy.2
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hmy))
        (by positivity)
    exact ag ⟨hx, hxr.le⟩ ⟨har.le, le_rfl⟩ hxr
  · have mg : StrictMonoOn g (Ici r) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici r) (cg.mono (Ici_subset_Ici.mpr har.le))
      rw [interior_Ici]
      intro y hy
      have hry : r < y := hy
      have hy0 := hr0.trans hry
      have hay := (har.trans hry).le
      rw [(dg y hay).deriv]
      have hmy : m y < μ := (am har.le hay hry).trans_eq he
      exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hmy)) (by positivity)
    exact mg (Set.mem_Ici.mpr le_rfl) hrx.le hrx
