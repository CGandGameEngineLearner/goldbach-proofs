import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1

noncomputable section

open scoped BigOperators
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor

private lemma pure_rel_zero {S X : Type} [Finite X] [DecidableEq X]
    (L : Layout S X) :
    Pure 0 (L.prod L) (fun p : X × X => if p.1 = p.2 then (1 : ℚ) else 0) := by
  classical
  letI := Fintype.ofFinite X
  have hsep : ∀ x y : X, x ≠ y → ∃ s : S, ¬ L.rel s x y := by
    intro x y hxy
    by_contra h
    refine hxy (L.separate fun s => ?_)
    by_contra hns
    exact h ⟨s, hns⟩
  let T : Finset S := L.finite_supp.toFinset
  have hT : ∀ x y : X, x ≠ y → ∃ s ∈ T, ¬ L.rel s x y := by
    intro x y hxy
    obtain ⟨s, hs⟩ := hsep x y hxy
    refine ⟨s, ?_, hs⟩
    exact (L.finite_supp.mem_toFinset).mpr ⟨x, y, hs⟩
  let f : S → (X × X) → ℚ := fun s p =>
    if s ∈ T then (if L.rel s p.1 p.2 then (1 : ℚ) else 0) else 1
  have hsmall0 : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Small 0 (0 : ℚ) := by
    refine ⟨by norm_num, 0, by norm_num⟩
  have hsmall1 : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Small 0 (1 : ℚ) := by
    refine ⟨by norm_num, 1, by norm_num⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro s
    intro p q hpq
    have hpq' : L.rel s p.1 q.1 ∧ L.rel s p.2 q.2 := hpq
    have h1 : L.rel s p.1 p.2 ↔ L.rel s q.1 q.2 :=
      ⟨fun h => L.trans (L.symm hpq'.1) (L.trans h hpq'.2),
        fun h => L.trans hpq'.1 (L.trans h (L.symm hpq'.2))⟩
    by_cases hs : s ∈ T
    · simp only [f, hs, ite_true]
      by_cases hr : L.rel s p.1 p.2
      · rw [if_pos hr, if_pos (h1.mp hr)]
      · rw [if_neg hr, if_neg (fun hq => hr (h1.mpr hq))]
    · simp only [f, hs, ite_false]
  · intro s p
    by_cases hs : s ∈ T
    · simp only [f, hs, ite_true]
      split_ifs
      · exact hsmall1
      · exact hsmall0
    · simp only [f, hs, ite_false]
      exact hsmall1
  · intro p
    have hsub : Function.mulSupport (fun s => f s p) ⊆ ↑T := by
      intro s hs
      by_contra hsT
      have hns : s ∉ T := by simpa using hsT
      simp [f, hns] at hs
    rw [finprod_eq_prod_of_mulSupport_subset (fun s => f s p) (s := T) hsub]
    by_cases hp : p.1 = p.2
    · simp [hp, f]
    · obtain ⟨s, hsT, hrel⟩ := hT p.1 p.2 hp
      have hzero : T.prod (fun i => f i p) = 0 :=
        Finset.prod_eq_zero hsT (by simp [f, hsT, hrel])
      simp [hp, hzero]

private lemma approx_refl {S X : Type} [Finite X] [DecidableEq X]
    (b r : ℕ) (L : Layout S X) (t : X → ℚ) :
    Approx b 0 r L t L t := by
  classical
  let rel : (X × X) → ℚ := fun p => if p.1 = p.2 then 1 else 0
  refine ⟨rel, ?_, ?_⟩
  · refine ⟨Unit, inferInstance, fun _ => rel, ?_, ?_, ?_⟩
    · have hpos : 0 < 2 ^ r := pow_pos (by norm_num) r
      simp only [Fintype.card_unit]
      omega
    · intro i
      exact pure_rel_zero L
    · intro p
      simp [rel]
  · intro x
    have happly : applyK rel t x = t x := by
      unfold applyK
      rw [finsum_eq_single (fun y : X => (if x = y then (1 : ℚ) else 0) * t y) x ?_]
      · simp
      · intro y hy
        have hxy : x ≠ y := fun h => hy h.symm
        simp [hxy]
    have h0 : t x - applyK rel t x = 0 := by rw [happly, sub_self]
    have hErr : Error b (0 : ℚ) := by
      refine ⟨0, ?_⟩
      simp only [Int.cast_zero, mul_zero, sub_zero, abs_zero]
      positivity
    rw [h0]
    exact hErr

theorem Conjectures.Bsd.ShaAvStarComparisonRefl : ((∀ {S X : Type} [Finite X] [DecidableEq X] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Pure 0 (L.prod L) (fun p : X × X => if p.1 = p.2 then 1 else 0)) ∧ (∀ {S X : Type} [Finite X] (b r : ℕ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx b 0 r L t L t) ∧ (∀ {S X : Type} [Finite X] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t L t)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro S X _ _ L
    exact pure_rel_zero L
  · intro S X _ b r L t
    exact approx_refl b r L t
  · intro S X _ L t c hc
    refine ⟨0, ?_⟩
    rw [Filter.eventually_atTop]
    refine ⟨0, fun n _ => ?_⟩
    rw [Nat.zero_mul]
    exact approx_refl (c * n) (n / c) (L.pow n) (tpow t n)
