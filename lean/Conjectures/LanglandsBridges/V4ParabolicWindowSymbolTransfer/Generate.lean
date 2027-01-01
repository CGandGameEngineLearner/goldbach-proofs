import Mathlib

namespace PWS
set_option maxHeartbeats 400000 in
theorem generate {A I Ω W : Type} [Group A] [AddCommGroup W] [Module ℂ W]
    [Module (MvPolynomial I ℂ) W] [IsScalarTower ℂ (MvPolynomial I ℂ) W]
    (lab : A → Ω) (l : Function.Surjective lab) (R : I → Finset A) (S : Set I) (ht : Ω → ℕ)
    (hg : {y | ht y = 0}.Finite ∧
      ∀ N : ℕ, 0 < N → ∀ u : Ω → ℂ,
        (∀ y, ht y ≠ N → u y = 0) →
        (∀ i∈S, ∀ x, ht (lab x) < N →
          (∀ a∈R i, ht (lab (x*a)) ≤ N) →
          (∑ a∈R i, u (lab (x*a))) = 0) → u = 0)
    (w : A → W) (hw : ∀ x y, lab x = lab y → w x = w y)
    (hx : ∀ i∈S, ∀ x, (MvPolynomial.X i : MvPolynomial I ℂ) • w x = ∑ a∈R i, w (x*a)) :
    ∃ (d : ℕ) (p : A → Fin d → MvPolynomial I ℂ) (u : Fin d → W),
      d = Set.ncard {y | ht y = 0} ∧ ∀ x, w x = ∑ j, p x j • u j := by
  classical
  choose b hb using l
  let s := {y | ht y = 0}
  letI : Fintype s := hg.1.fintype
  let e := (Fintype.equivFin s).symm
  let u := fun j => w (b (e j).val)
  let U := Submodule.span (MvPolynomial I ℂ) (Set.range u)
  have bound (N : ℕ) : ∀ x, ht (lab x) ≤ N → w x ∈ U := by
    induction N with
    | zero =>
      intro x h
      obtain ⟨i,hi⟩ := e.surjective ⟨lab x, Nat.eq_zero_of_le_zero h⟩
      apply Submodule.subset_span
      refine ⟨i,hw _ _ ?_⟩
      rw [hi,hb]
    | succ N ih =>
      intro x h
      by_contra hn
      obtain ⟨q,hq,hk⟩ := Submodule.exists_le_ker_of_notMem
        (p := U.restrictScalars ℂ) (v := w x) hn
      let f : Ω → ℂ := fun y => if ht y = N+1 then q (w (b y)) else 0
      have eq (y : A) (hy : ht (lab y) ≤ N+1) : f (lab y) = q (w y) := by
        unfold f
        split
        · rw [hw _ _ (hb (lab y))]
        · exact (LinearMap.mem_ker.mp (hk (ih y (by omega)))).symm
      have h0 : f = 0 := by
        apply hg.2 (N+1) (Nat.succ_pos _) f
        · intro y hy
          simp [f,hy]
        intro i hi y hy he
        rw [Finset.sum_congr rfl (fun a ha => eq (y*a) (he a ha)),← map_sum,← hx i hi]
        exact LinearMap.mem_ker.mp (hk (U.smul_mem _ (ih y (by omega))))
      exact hq ((eq x h).symm.trans (congrFun h0 _))
  have hh (x : A) : w x ∈ U := bound _ x le_rfl
  choose p hp using fun x => (Submodule.mem_span_range_iff_exists_fun (MvPolynomial I ℂ)).mp (hh x)
  refine ⟨_,p,u,?_,fun x => (hp x).symm⟩
  change Fintype.card s = s.ncard
  rw [Set.ncard_eq_toFinset_card',Set.toFinset_card]
end PWS