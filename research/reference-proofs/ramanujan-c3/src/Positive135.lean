import Pair135
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

attribute [local instance 100] LieRing.ofAssociativeRing

theorem no_opposite_unipotent (L : Subgroup (GLPoints m ℂ)) (hl : AllUnipotent L)
    (hL : L ≤ neutral B) (h : RootMap T L b u)
    (ht : SupportsTriple T b u) : ¬ Positive T L (-b) := by
  obtain ⟨v,a,hv,hs⟩ := ht
  rintro ⟨w,hw⟩
  have hu : RootMap T (neutral B) b u :=
    ⟨h.1,h.2.1,h.2.2.1,fun z => hL (h.2.2.2.1 z),h.2.2.2.2⟩
  have hw' : RootMap T (neutral B) (-b) w :=
    ⟨hw.1,hw.2.1,hw.2.2.1,fun z => hL (hw.2.2.2.1 z),hw.2.2.2.2⟩
  obtain ⟨c,hc⟩ := scale_unique_velocity community_criterion hu hv hw' (triple_scale hu hv hs)
  have e := line_unique hv hw' _ hc
  obtain ⟨φ,he,hf⟩ := triple_integrate hu hv hs
  have ha : a ≠ 0 := fun e => hs.h_ne_zero (by rw [e,zero_smul,lie_zero])
  apply rank_one_not_unipotent φ hu (scaled_root hv ha) he hf L hl
  apply pair_range φ he hf L h.2.2.2.1
  intro z
  have hz := hw.2.2.2.1 ((c⁻¹ : ℂˣ).val * (a*z))
  rw [e,← mul_assoc,Units.mul_inv,one_mul] at hz
  exact hz

variable {L : Subgroup (GLPoints m ℂ)}
theorem unipotent_isolated_sum (hcL : ZClosed L) (hi : L ≤ neutral B) (hun : AllUnipotent L) (red : GeomReductive (neutral B)) {x : Weight r} (hx : Positive T L x)
    (l : List (Weight r)) (hl : ∀ y ∈ l, Positive T L y)
    (hn : ∀ y ∈ l, ¬ Positive T L (x+y)) : x+l.sum ≠ 0 := by
  obtain ⟨u,hu⟩ := hx
  have hs := reductive_triple Conjectures.GeneralizedRamanujan.SolvableNilpotentProducts
    Conjectures.GeneralizedRamanujan.UnipotentIrreducible red (root_enlarge hi hu)
  obtain ⟨t,hx',he⟩ := commuting_slopes (root_enlarge hi hu) hs
  have ho := no_opposite_unipotent L hun hi hu hs
  have h (y) (hy : y ∈ l) : ∃ n, rootSlope t y n := by
    obtain ⟨v,hv⟩ := hl y hy
    apply he (root_enlarge hi hv)
    by_contra hc
    have hne : x+y ≠ 0 := fun e => ho ((eq_neg_of_add_eq_zero_right e) ▸ hl y hy)
    exact hn y hy (bracket_positive hcL hi hu hv hne hc)
  obtain ⟨n,hns⟩ := rootSlope.sum l h
  intro e
  have k := (hx'.add hns).2
  rw [e,show (fun z => (wtEval (0 : Weight r) (t z) : ℂ)) = fun _ => 1 by
    funext; simp [wtEval]] at k
  have p := k.unique (hasDerivAt_const (0 : ℂ) (1 : ℂ))
  exact (Nat.cast_ne_zero.mpr (by omega : 2+n ≠ 0)) p

theorem unipotent_list_nonzero (hcL : ZClosed L) (hi : L ≤ neutral B) (hun : AllUnipotent L) (red : GeomReductive (neutral B)) (l : List (Weight r))
    (hne : l ≠ []) (hl : ∀ y ∈ l, Positive T L y) : l.sum ≠ 0 := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    cases l with
    | nil => exact (hne rfl).elim
    | cons x l =>
      rw [List.sum_cons]
      have hx := hl x (by simp)
      by_cases h : ∃ y ∈ l, Positive T L (x+y)
      · obtain ⟨y,hy,hxy⟩ := h
        obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hy
        have e : x + (s ++ y :: t).sum = ((x+y) :: (s ++ t)).sum := by
          rw [List.sum_append,List.sum_cons,List.sum_cons,List.sum_append]
          abel
        rw [e]
        apply ih _ _ (List.cons_ne_nil _ _)
        · intro z hz
          rcases List.mem_cons.mp hz with rfl|hz
          · exact hxy
          apply hl
          simp only [List.mem_cons,List.mem_append] at hz ⊢
          tauto
        change ((x+y) :: (s ++ t)).length < (x :: (s ++ y :: t)).length
        simp
      push Not at h
      exact unipotent_isolated_sum hcL hi hun red hx l (fun y hy => hl y (List.mem_cons_of_mem _ hy)) h


#print axioms unipotent_list_nonzero
