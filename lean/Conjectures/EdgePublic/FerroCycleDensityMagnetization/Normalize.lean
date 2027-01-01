import Conjectures.EdgePublic.FerroCycleDensityMagnetization.Tiles

noncomputable section
namespace FTOD.CD
open Filter Finset Equiv Axis Two
open scoped Classical Topology

private def shiftZ (n : ℕ) (z : Z) : X (2*n) :=
  fun i => ((z i + n).toNat : ZMod (2*n+3))

private def lowerZ (n l : ℕ) (x : X (2*n)) : X l := coord x - (fun _ => (n : ZMod (l+3)))

private theorem level_eq (n l : ℕ) (z : Z) (h : ∀ i, (z i).natAbs ≤ n) :
    lowerZ n l (shiftZ n z) = md l z := by
  funext i
  have hi := h i
  have h1 : (z i + n).toNat < 2*n+3 := by omega
  have h2 : (((z i+n).toNat : ℕ):ℤ) = z i+n := by omega
  simp only [lowerZ,coord,shiftZ,md,FSM.md,Pi.sub_apply,ZMod.val_natCast_of_lt h1]
  rw [← Int.cast_natCast, h2,Int.cast_add,Int.cast_natCast,add_sub_cancel_right]

private def shiftWord (n : ℕ) (p : List (Z × Z)) : Letter (2*n) :=
  p.map (fun e => (shiftZ n e.1,shiftZ n e.2))

private lemma normalize_word (p : List (Z × Z)) :
    ∃ n : ℕ, ∀ l, act (lowerZ n l) (shiftWord n p) = perm l p := by
  let s := p.toFinset.image Prod.fst ∪ p.toFinset.image Prod.snd
  let n := s.sup (fun z => univ.sup fun i => (z i).natAbs)
  have he (l : ℕ) (z : Z) (hz : z ∈ s) : lowerZ n l (shiftZ n z) = md l z := by
    apply level_eq
    intro i
    exact (le_sup (f:=fun i => (z i).natAbs) (mem_univ i)).trans
      (le_sup (f:=fun z : Z => univ.sup fun i => (z i).natAbs) hz)
  refine ⟨n,fun l => ?_⟩
  rw [act,shiftWord,List.map_map,perm]
  refine congrArg List.prod (List.map_congr_left fun z hz => ?_)
  simp only [Function.comp_apply]
  rw [he l z.1 (mem_union_left _ (mem_image_of_mem Prod.fst (List.mem_toFinset.mpr hz))),
    he l z.2 (mem_union_right _ (mem_image_of_mem Prod.snd (List.mem_toFinset.mpr hz)))]

theorem normalize_limit {β : ℝ}
    (h : ∀ w (p : Letter w), ∃ a : ℝ, Tendsto (fun l => obs p l β) atTop (𝓝 a)) :
    Static β := by
  intro p
  obtain ⟨n,hn⟩ := normalize_word p
  obtain ⟨a,ha⟩ := h _ (shiftWord n p)
  refine ⟨a,ha.congr fun l => ?_⟩
  rw [obs,← hn l,thermal_mean,thermal_mean]
  exact mean_conj _ _ (fun _ => (n : ZMod (l+3)))
    (act_shift _ _ (fun i => (sub_add_cancel (coord i : X l) _).symm))

end FTOD.CD
