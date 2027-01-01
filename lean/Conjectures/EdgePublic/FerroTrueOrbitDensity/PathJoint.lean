import Conjectures.EdgePublic.FerroTrueOrbitDensity.PathDrive

noncomputable section
namespace FTOD.Patch
open Finset NormedSpace Pack
open scoped Classical Matrix.Norms.L2Operator

variable {l : ℕ} {T : ℝ} {H : M l} {Z : ℝ → M l}

private theorem heat_extend {s : ℝ} (hs : 0 ≤ s) (ht : s < T)
    (hh : ∀ t ∈ Set.Ico 0 T, ∀ d : ℝ, 0 ≤ d → Lee.Heat (exp (d • (H + Z t))))
    (hf : ∀ t ∈ Set.Ico s T, Z t = Z s)
    {Q R : ℝ → M l} (he : Playback H s Z Q R) (hq : Lee.Heat (Q s)) :
    ∃ U V, Playback H T Z U V ∧ Lee.Heat (U T) := by
  refine ⟨_,_,he.extend hs (fun _ _ => rfl) hf,?_⟩
  rw [Playback.end_f ht.le]
  exact (hh s ⟨hs,ht⟩ _ (sub_nonneg.mpr ht.le)).mul hq

/-- The set of all internal breakpoints may include redundant cuts.
The largest cut gives the last common constant interval. -/
private theorem heat_partition (C : Finset ℝ) (ht : 0 ≤ T)
    (hc : ∀ u ∈ C, u ∈ Set.Ioo 0 T)
    (hf : ∀ s t, 0 ≤ s → s ≤ t → t < T → (∀ u ∈ C, u ≤ s ∨ t < u) → Z t = Z s)
    (hh : ∀ t ∈ Set.Ico 0 T, ∀ d : ℝ, 0 ≤ d → Lee.Heat (exp (d • (H + Z t)))) :
    ∃ U V, Playback H T Z U V ∧ Lee.Heat (U T) := by
  induction C using Finset.strongInductionOn generalizing T with
  | _ C ih =>
    rcases ht.eq_or_lt with h0 | ht
    · subst T
      exact ⟨_,_,Playback.zero H Z,Lee.heat_one⟩
    rcases C.eq_empty_or_nonempty with hC|hC
    · refine heat_extend le_rfl ht hh ?_ (Playback.zero H Z) Lee.heat_one
      exact fun t h => hf 0 t le_rfl h.1 h.2 (by simp [hC])
    let s := C.max' hC
    have hs : s ∈ C := C.max'_mem hC
    obtain ⟨hs0,hsT⟩ := hc s hs
    have hi : ∀ u ∈ C.erase s, u ∈ Set.Ioo 0 s := by
      intro u hu
      obtain ⟨hne,hu'⟩ := mem_erase.mp hu
      exact ⟨(hc u hu').1,lt_of_le_of_ne (C.le_max' _ hu') hne⟩
    have cut (u t : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) (hts : t < s)
        (hj : ∀ v ∈ C.erase s, v ≤ u ∨ t < v) : Z t = Z u := by
      refine hf u t hu hut (hts.trans hsT) ?_
      intro v hv
      by_cases he : v = s
      · exact Or.inr (he.symm ▸ hts)
      · exact hj v (mem_erase.mpr ⟨he,hv⟩)
    obtain ⟨Q,R,hq,he⟩ := ih (C.erase s) (erase_ssubset hs) hs0.le hi cut
      (fun t h => hh t ⟨h.1,h.2.trans hsT⟩)
    exact heat_extend hs0.le hsT hh
      (fun t h => hf s t hs0.le h.1 h.2 (fun u hu => Or.inl (C.le_max' u hu))) hq he

theorem drive_joint : JointDrive (@drive l) := by
  intro J I g T hg ht D p hp hd hdis
  let C := (I.biUnion (fun i => switches (p i))).filter (fun t => t ∈ Set.Ioo 0 T)
  refine heat_partition C ht (fun _ hu => (mem_filter.mp hu).2) ?_ ?_
  · intro s t hs hst ht' hc
    refine sum_congr rfl fun i hi => drive_flat _ _ _ hst ?_
    intro u hu
    by_cases h₁ : u ≤ s
    · exact Or.inl h₁
    by_cases h₂ : t < u
    · exact Or.inr h₂
    exact hc u (mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,hu⟩,
      hs.trans_lt (lt_of_not_ge h₁),(le_of_not_gt h₂).trans_lt ht'⟩)
  · intro t ht' d h
    exact joint_heat I (fun i => drive (p i) t) D h hg
      (fun i hi => drive_legal (hp i hi) t (by rwa [hd i hi])) hdis

end FTOD.Patch
