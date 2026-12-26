import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.D05
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M01
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M09

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.RP.M10.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
open RamanujanPetersson
namespace OgpMobiusProof

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Selected sources combined and proofs adapted to the verified Goldbach modules.

-- RamanujanPetersson.Gamma0.Modular.Level.ClassGlueG
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset
open Classical in
lemma sum_zero_classes_g (n : ℕ) (S : Finset Mat2) (c g : Mat2 → ℂ)
    (hS : ∀ M ∈ S, M.det = n) (hg : ∀ M N, PMConj M N → g N = g M)
    (hC : ∀ M₀ : Mat2, M₀.det = n → ∑ M ∈ S with PMConj M₀ M, c M = (pzWeight M₀ : ℂ)) :
    ∀ (k : ℕ) (P : Mat2 → Prop), (∀ M N, P M → PMConj M N → P N) →
      (∀ M, P M → pzWeight M = 0) → (S.filter P).card = k →
        ∑ M ∈ S with P M, c M * g M = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro P hP hw hk
    by_cases he : (S.filter P) = ∅
    · rw [he]; simp
    obtain ⟨M₀, hM₀⟩ := Finset.nonempty_iff_ne_empty.2 he
    rw [Finset.mem_filter] at hM₀
    have hsplit := Finset.sum_filter_add_sum_filter_not (S.filter P) (fun M => PMConj M₀ M)
      (fun M => c M * g M)
    have h1 : (S.filter P).filter (fun M => PMConj M₀ M) = S.filter (fun M => PMConj M₀ M) := by
      ext M
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hP M₀ M hM₀.2 h.2⟩, h.2⟩⟩
    have h2 : ∑ M ∈ S.filter (fun M => PMConj M₀ M), c M * g M = 0 := by
      rw [Finset.sum_congr rfl (g := fun M => c M * g M₀) (fun M hM => by
        rw [hg M₀ M (Finset.mem_filter.1 hM).2]), ← Finset.sum_mul, hC M₀ (hS M₀ hM₀.1),
        hw M₀ hM₀.2]
      simp
    rw [h1, h2, zero_add] at hsplit
    rw [← hsplit, Finset.filter_filter]
    convert ih _ ?_ (fun M => P M ∧ ¬ PMConj M₀ M) ?_ ?_ rfl
    · rw [← hk]
      refine Finset.card_lt_card ⟨?_, ?_⟩
      · intro x; simp only [Finset.mem_filter]; tauto
      · intro hsub
        have := hsub (show M₀ ∈ S.filter P from Finset.mem_filter.2 hM₀)
        simp only [Finset.mem_filter] at this
        exact this.2.2 (PMConj.refl M₀)
    · intro M N ⟨hPM, hM⟩ hMN
      exact ⟨hP M N hPM hMN, fun h => hM (h.trans hMN.symm)⟩
    · intro M hM; exact hw M hM.1
open Classical in
theorem glue_sum_g (n : ℕ) (S : Finset Mat2) (c g : Mat2 → ℂ) (hS : ∀ M ∈ S, M.det = n)
    (hg : ∀ M N, PMConj M N → g N = g M)
    (hC : ∀ M₀ : Mat2, M₀.det = n → ∑ M ∈ S with PMConj M₀ M, c M = (pzWeight M₀ : ℂ))
    (T : Mat2 → Prop) (hT : ∀ M, T M → M.det = n) (hTc : ∀ M N, T M → PMConj M N → T N)
    (R : Finset Mat2) (hR : ∀ r ∈ R, T r)
    (ha : ∀ M, T M → pzWeight M ≠ 0 → ∃ r ∈ R, PMConj r M)
    (hb : ∀ r ∈ R, ∀ r' ∈ R, PMConj r r' → r = r') :
    ∑ M ∈ S with T M, c M * g M = ∑ r ∈ R, (pzWeight r : ℂ) * g r := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (S.filter T) (fun M => ∃ r ∈ R, PMConj r M)
    (fun M => c M * g M)
  rw [← hsplit]
  have hB : ∑ M ∈ (S.filter T).filter (fun M => ¬ ∃ r ∈ R, PMConj r M), c M * g M = 0 := by
    rw [Finset.filter_filter]
    convert sum_zero_classes_g n S c g hS hg hC _ (fun M => T M ∧ ¬ ∃ r ∈ R, PMConj r M) ?_ ?_ rfl
    · rintro M N ⟨hTM, hM⟩ hMN
      exact ⟨hTc M N hTM hMN, fun ⟨r, hr, hrN⟩ => hM ⟨r, hr, hrN.trans hMN.symm⟩⟩
    · rintro M ⟨hTM, hM⟩
      by_contra h
      exact hM (ha M hTM h)
  rw [hB, add_zero]
  have hA : (S.filter T).filter (fun M => ∃ r ∈ R, PMConj r M) =
      R.biUnion (fun r => S.filter (fun M => PMConj r M)) := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨hS', _⟩, r, hr, h⟩; exact ⟨r, hr, hS', h⟩
    · rintro ⟨r, hr, hS', h⟩; exact ⟨⟨hS', hTc r M (hR r hr) h⟩, r, hr, h⟩
  rw [hA, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.sum_congr rfl (g := fun M => c M * g r) (fun M hM => by
      rw [hg r M (Finset.mem_filter.1 hM).2]), ← Finset.sum_mul, hC r (hT r (hR r hr))]
  · intro r hr r' hr' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_filter]
    intro M _ h1 h2
    exact hne (hb r hr r' hr' (h1.trans h2.symm))
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.ClassRepEll
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset
def ellR (n t : ℕ) : Finset Mat2 :=
  if t = 0 then (redForms (4 * n - (t : ℤ) ^ 2)).image (matOf t)
  else (redForms (4 * n - (t : ℤ) ^ 2)).image (matOf t) ∪
    (redForms (4 * n - (t : ℤ) ^ 2)).image (fun g => matOf t (negF g))
lemma ell_hfacts (n t : ℕ) (h : (t : ℤ) ^ 2 < 4 * n) :
    ∀ g ∈ redForms (4 * n - (t : ℤ) ^ 2), IsReducedForm g.1 g.2.1 g.2.2 ∧
      g.2.1 ^ 2 - 4 * g.1 * g.2.2 < 0 ∧ 4 * g.1 * g.2.2 - g.2.1 ^ 2 = 4 * n - t ^ 2 ∧
      (t - g.2.1) % 2 = 0 := by
  intro g hg
  rw [mem_redForms _ (by omega)] at hg
  exact ⟨hg.1, by linarith [hg.2], hg.2, parity_of_disc _ _ _ t n hg.2⟩
lemma ell_hdetp (n t : ℕ) (h : (t : ℤ) ^ 2 < 4 * n) :
    ∀ g ∈ redForms (4 * n - (t : ℤ) ^ 2), (matOf t g).det = n := by
  intro g hg
  obtain ⟨_, _, h3, h4⟩ := ell_hfacts n t h g hg
  have := det_matOf t g h4
  linarith
lemma ell_hdetm (n t : ℕ) (h : (t : ℤ) ^ 2 < 4 * n) :
    ∀ g ∈ redForms (4 * n - (t : ℤ) ^ 2), (matOf t (negF g)).det = n := by
  intro g hg
  obtain ⟨_, _, h3, h4⟩ := ell_hfacts n t h g hg
  have h5 : (t - (negF g).2.1) % 2 = 0 := by simp only [negF]; omega
  have := det_matOf t (negF g) h5
  have e : (negF g).2.1 ^ 2 - 4 * (negF g).1 * (negF g).2.2 = g.2.1 ^ 2 - 4 * g.1 * g.2.2 := by
    simp only [negF]; ring
  rw [e] at this
  linarith
lemma ell_htrp (n t : ℕ) (h : (t : ℤ) ^ 2 < 4 * n) :
    ∀ g ∈ redForms (4 * n - (t : ℤ) ^ 2), (matOf t g).trace = t := fun g hg =>
  trace_matOf t g (ell_hfacts n t h g hg).2.2.2
lemma ell_htrm (n t : ℕ) (h : (t : ℤ) ^ 2 < 4 * n) :
    ∀ g ∈ redForms (4 * n - (t : ℤ) ^ 2), (matOf t (negF g)).trace = t := by
  intro g hg
  have h4 := (ell_hfacts n t h g hg).2.2.2
  exact trace_matOf t (negF g) (by simp only [negF]; omega)
lemma ell_hinjp (n t : ℕ) (h : (t : ℤ) ^ 2 < 4 * n) :
    Set.InjOn (matOf t) (redForms (4 * n - (t : ℤ) ^ 2) : Set QF) := by
  intro g hg g' hg' heq
  have h1 := (ell_hfacts n t h g hg).2.2.2
  have h2 := (ell_hfacts n t h g' hg').2.2.2
  have := congrArg formOf heq
  rwa [formOf_matOf t g h1, formOf_matOf t g' h2] at this
lemma ell_hinjm (n t : ℕ) (h : (t : ℤ) ^ 2 < 4 * n) :
    Set.InjOn (fun g => matOf t (negF g)) (redForms (4 * n - (t : ℤ) ^ 2) : Set QF) := by
  intro g hg g' hg' heq
  have h1 := (ell_hfacts n t h g hg).2.2.2
  have h2 := (ell_hfacts n t h g' hg').2.2.2
  have := congrArg formOf heq
  simp only at this
  rw [formOf_matOf t _ (by simp only [negF]; omega),
    formOf_matOf t _ (by simp only [negF]; omega)] at this
  have := congrArg negF this
  simpa [negF] using this
lemma ell_disj (n t : ℕ) (h : (t : ℤ) ^ 2 < 4 * n) :
    Disjoint ((redForms (4 * n - (t : ℤ) ^ 2)).image (matOf t))
      ((redForms (4 * n - (t : ℤ) ^ 2)).image (fun g => matOf t (negF g))) := by
  rw [Finset.disjoint_left]
  intro r hr hr'
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
  obtain ⟨g', hg', hgg⟩ := Finset.mem_image.1 hr'
  have h1 := congrArg (fun X : Mat2 => X 1 0) hgg
  simp only [matOf, negF, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at h1
  have a1 := ((isReducedForm_iff _ _ _).1 (ell_hfacts n t h g hg).1).1
  have a2 := ((isReducedForm_iff _ _ _).1 (ell_hfacts n t h g' hg').1).1
  omega
theorem ellR_spec (n t : ℕ) (hn : 1 ≤ n) (h : (t : ℤ) ^ 2 < 4 * n) :
    (∀ r ∈ ellR n t, r.det = n ∧ r.trace.natAbs = t) ∧
      (∀ M : Mat2, M.det = n → M.trace.natAbs = t → ∃ r ∈ ellR n t, PMConj r M) ∧
      (∀ r ∈ ellR n t, ∀ r' ∈ ellR n t, PMConj r r' → r = r') := by
  have hfacts := ell_hfacts n t h
  have hdetp := ell_hdetp n t h
  have hdetm := ell_hdetm n t h
  have htrp := ell_htrp n t h
  have htrm := ell_htrm n t h
  by_cases ht : t = 0
  · have key : ∀ M : Mat2, M.det = n → M.trace = t →
        ∃ g ∈ redForms (4 * n - (t : ℤ) ^ 2), PMConj (matOf t g) M := by
      intro M hdet htr0
      rcases exists_rep n t h M hdet htr0 with ⟨g, hg, hc⟩ | ⟨g, hg, hc⟩
      · exact ⟨g, hg, hc⟩
      · refine ⟨g, hg, ?_⟩
        have h4 := (hfacts g hg).2.2.2
        have ht' : (t : ℤ) = 0 := by exact_mod_cast ht
        rw [ht'] at h4
        have := matOf_zero_neg g h4
        have hc' : PMConj (matOf t g) (matOf t (negF g)) := by
          rw [ht', this]; exact pm_neg _
        exact hc'.trans hc
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      rw [ellR, ite_eq_left ht] at hr
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
      exact ⟨hdetp g hg, by rw [htrp g hg]; simp⟩
    · intro M hdet htr
      have htr0 : M.trace = t := by subst ht; simpa using htr
      obtain ⟨g, hg, hc⟩ := key M hdet htr0
      have hm : matOf t g ∈ ellR n t := by
        rw [ellR, ite_eq_left ht]; exact Finset.mem_image.2 ⟨g, hg, rfl⟩
      exact ⟨matOf t g, hm, hc⟩
    · intro r hr r' hr' hconj
      rw [ellR, ite_eq_left ht] at hr hr'
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hr'
      have := inj_pp t g g' (hfacts g hg).1 (hfacts g' hg').1 (hfacts g hg).2.2.2
        (hfacts g' hg').2.2.2 hconj
      rw [this]
  · refine ⟨?_, ?_, ?_⟩
    · intro r hr
      rw [ellR, ite_eq_right ht] at hr
      rcases Finset.mem_union.1 hr with hr | hr
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
        exact ⟨hdetp g hg, by rw [htrp g hg]; simp⟩
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
        exact ⟨hdetm g hg, by rw [htrm g hg]; simp⟩
    · intro M hdet htr
      have key : ∀ M : Mat2, M.det = n → M.trace = t → ∃ r ∈ ellR n t, PMConj r M := by
        intro M hdet htr
        rcases exists_rep n t h M hdet htr with ⟨g, hg, hc⟩ | ⟨g, hg, hc⟩
        · have hm : matOf t g ∈ ellR n t := by
            rw [ellR, ite_eq_right ht]
            exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨g, hg, rfl⟩)
          exact ⟨_, hm, hc⟩
        · have hm : matOf t (negF g) ∈ ellR n t := by
            rw [ellR, ite_eq_right ht]
            exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨g, hg, rfl⟩)
          exact ⟨_, hm, hc⟩
      rcases Int.natAbs_eq_iff.1 htr with h1 | h1
      · exact key M hdet h1
      · obtain ⟨r, hr, hc⟩ := key (-M) (by rw [Matrix.det_neg]; simpa using hdet)
          (by rw [Matrix.trace_neg, h1]; simp)
        exact ⟨r, hr, by simpa using hc.neg_right⟩
    · intro r hr r' hr' hconj
      rw [ellR, ite_eq_right ht] at hr hr'
      rcases Finset.mem_union.1 hr with hr | hr <;> rcases Finset.mem_union.1 hr' with hr' | hr'
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
        obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hr'
        rw [inj_pp t g g' (hfacts g hg).1 (hfacts g' hg').1 (hfacts g hg).2.2.2
          (hfacts g' hg').2.2.2 hconj]
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
        obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hr'
        exact (no_pn t (by exact_mod_cast ht) g g' (hfacts g hg).1 (hfacts g' hg').1
          (hfacts g hg).2.2.2 (hfacts g' hg').2.2.2 hconj).elim
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
        obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hr'
        exact (no_pn t (by exact_mod_cast ht) g' g (hfacts g' hg').1 (hfacts g hg).1
          (hfacts g' hg').2.2.2 (hfacts g hg).2.2.2 hconj.symm).elim
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
        obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hr'
        rw [inj_nn t g g' (hfacts g hg).1 (hfacts g' hg').1 (hfacts g hg).2.2.2
          (hfacts g' hg').2.2.2 hconj]
theorem ellR_sum (n t : ℕ) (h : (t : ℤ) ^ 2 < 4 * n) (Φ : Mat2 → ℂ) :
    ∑ r ∈ ellR n t, (pzWeight r : ℂ) * Φ r =
      -∑ g ∈ redForms (4 * n - (t : ℤ) ^ 2), (hurwitzWeight g.1 g.2.1 g.2.2 : ℂ) *
        (Φ (matOf t g) + if t = 0 then 0 else Φ (matOf t (negF g))) := by
  have hfacts := ell_hfacts n t h
  have hP : ∀ g ∈ redForms (4 * n - (t : ℤ) ^ 2),
      (pzWeight (matOf t g) : ℂ) = -(hurwitzWeight g.1 g.2.1 g.2.2 : ℂ) := by
    intro g hg
    obtain ⟨h1, h2, _, h4⟩ := hfacts g hg
    rw [pzWeight_matOf_red t g h1 h4 h2]; push_cast; ring
  have hM : ∀ g ∈ redForms (4 * n - (t : ℤ) ^ 2),
      (pzWeight (matOf t (negF g)) : ℂ) = -(hurwitzWeight g.1 g.2.1 g.2.2 : ℂ) := by
    intro g hg
    obtain ⟨h1, h2, _, h4⟩ := hfacts g hg
    rw [pzWeight_matOf_neg t g h1 h4 h2]; push_cast; ring
  by_cases ht : t = 0
  · rw [ellR, ite_eq_left ht, Finset.sum_image (ell_hinjp n t h)]
    simp only [ite_eq_left ht, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [hP g hg]; ring
  · rw [ellR, ite_eq_right ht, Finset.sum_union (ell_disj n t h),
      Finset.sum_image (ell_hinjp n t h), Finset.sum_image (ell_hinjm n t h)]
    simp only [ite_eq_right ht, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [hP g hg, hM g hg]; ring
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.ClassRepHyp
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset
def hypR (d e : ℕ) : Finset Mat2 :=
  (Finset.range (e - d)).image (fun b : ℕ => hypRep (e : ℤ) (d : ℤ) b)
theorem hypR_spec (n d e : ℕ) (hd : 0 < d) (hde : d < e) (hn : d * e = n) :
    (∀ r ∈ hypR d e, r.det = n ∧ r.trace.natAbs = e + d) ∧
      (∀ M : Mat2, M.det = n → M.trace.natAbs = e + d → ∃ r ∈ hypR d e, PMConj r M) ∧
      (∀ r ∈ hypR d e, ∀ r' ∈ hypR d e, PMConj r r' → r = r') := by
  have hlm : (d : ℤ) < e := by exact_mod_cast hde
  have hdet : (e : ℤ) * d = n := by rw [← hn]; push_cast; ring
  have hsub : ((e - d : ℕ) : ℤ) = (e : ℤ) - d := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hr
    refine ⟨by simp [hypRep, Matrix.det_fin_two, hdet], ?_⟩
    simp [hypRep, Matrix.trace_fin_two]; omega
  · intro M hdetM htr
    have hex : ∀ M : Mat2, M.det = n → M.trace = ((e + d : ℕ) : ℤ) → ∃ r ∈ hypR d e, PMConj r M := by
      intro M hdetM htr
      obtain ⟨γ, b, hb0, hb1, h⟩ := exists_conj_rep (e : ℤ) (d : ℤ) hlm M
        (by rw [hdetM, hdet]) (by rw [htr]; push_cast; ring)
      have hm : hypRep (e : ℤ) (d : ℤ) b ∈ hypR d e := by
        refine Finset.mem_image.2 ⟨b.toNat, Finset.mem_range.2 (by omega), ?_⟩
        rw [Int.toNat_of_nonneg hb0]
      exact ⟨_, hm, PMConj_of_mul_eq γ h⟩
    rcases Int.natAbs_eq M.trace with h1 | h1
    · exact hex M hdetM (by rw [h1, htr])
    · obtain ⟨r, hr, hconj⟩ := hex (-M) (by rw [Matrix.det_neg]; simpa using hdetM)
        (by rw [Matrix.trace_neg, h1, htr]; simp)
      exact ⟨r, hr, by simpa using hconj.neg_right⟩
  · intro r hr r' hr' hconj
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hr'
    rw [Finset.mem_range] at hb hb'
    obtain ⟨δ, h | h⟩ := hconj
    · have := hypRep_inj (e : ℤ) (d : ℤ) b b' hlm (by positivity) (by omega) (by positivity)
        (by omega) δ (mul_eq_of_conj δ h).symm
      have hbb : b = b' := by exact_mod_cast this
      rw [hbb]
    · exfalso
      have := congrArg Matrix.trace h
      rw [Matrix.trace_neg, trace_conj'] at this
      simp [hypRep, Matrix.trace_fin_two] at this
      omega
theorem hypR_sum (d e : ℕ) (hde : d < e) (Φ : Mat2 → ℂ) :
    ∑ r ∈ hypR d e, (pzWeight r : ℂ) * Φ r = ∑ b ∈ Finset.range (e - d), Φ (hypRep (e : ℤ) (d : ℤ) b) := by
  have hlm : (d : ℤ) < e := by exact_mod_cast hde
  rw [hypR, Finset.sum_image]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [pzWeight_hypRep _ _ _ hlm]; simp
  · intro b _ b' _ hbb
    have := congrFun (congrFun hbb 0) 1
    simpa [hypRep] using this
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.ClassFiber
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset
lemma redForms_eq_empty (D : ℤ) (hD : D ≤ 0) : redForms D = ∅ := by
  unfold redForms
  simp [Finset.Icc_eq_empty_of_lt (show D < 1 by omega)]
def hypSet (n t : ℕ) : Finset ℕ := n.divisors.filter fun d => d * d < n ∧ n / d + d = t
lemma hypSet_facts {n t d : ℕ} (hd : d ∈ hypSet n t) :
    0 < d ∧ d < n / d ∧ d * (n / d) = n ∧ n / d + d = t := by
  simp only [hypSet, Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hdn, hn⟩, hlt, ht⟩ := hd
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn)
  refine ⟨hdpos, ?_, hmul, ht⟩
  by_contra hcon
  push Not at hcon
  have : d * (n / d) ≤ d * d := Nat.mul_le_mul_left d hcon
  omega
lemma hypSet_subsingleton {n t d d' : ℕ} (hd : d ∈ hypSet n t) (hd' : d' ∈ hypSet n t) :
    d = d' := by
  obtain ⟨h0, h1, h2, h3⟩ := hypSet_facts hd
  obtain ⟨h0', h1', h2', h3'⟩ := hypSet_facts hd'
  set e := n / d
  set e' := n / d'
  have a1 : (e : ℤ) + d = e' + d' := by exact_mod_cast h3.trans h3'.symm
  have a2 : (d : ℤ) * e = d' * e' := by exact_mod_cast h2.trans h2'.symm
  have a3 : (d : ℤ) < e := by exact_mod_cast h1
  have a4 : (d' : ℤ) < e' := by exact_mod_cast h1'
  have : (d : ℤ) = d' := by nlinarith
  exact_mod_cast this
lemma hypSet_eq_empty_of_le (n t : ℕ) (hn : 1 ≤ n) (h : (t : ℤ) ^ 2 ≤ 4 * n) :
    hypSet n t = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro d hd
  obtain ⟨h0, h1, h2, h3⟩ := hypSet_facts hd
  set e := n / d
  have a1 : (e : ℤ) + d = t := by exact_mod_cast h3
  have a2 : (d : ℤ) * e = n := by exact_mod_cast h2
  have a3 : (d : ℤ) < e := by exact_mod_cast h1
  nlinarith
lemma hyp_params (n t u : ℕ) (hn : 1 ≤ n) (hu : 0 < u)
    (h : (t : ℤ) ^ 2 - 4 * n = (u : ℤ) ^ 2) : (hypSet n t).Nonempty := by
  have hab : ((t : ℤ) - u) * ((t : ℤ) + u) = 4 * n := by linear_combination h
  have heven : Even ((t : ℤ) - u) := by
    by_contra hodd
    rw [Int.not_even_iff_odd] at hodd
    have h2 : Odd ((t : ℤ) + u) := by
      have : (t : ℤ) + u = ((t : ℤ) - u) + 2 * u := by ring
      rw [this]; exact hodd.add_even (even_two_mul _)
    have h3 := hodd.mul h2
    rw [hab] at h3
    exact (Int.not_even_iff_odd.2 h3) ⟨2 * n, by ring⟩
  obtain ⟨m, hm⟩ := heven
  set l : ℤ := m + u with hl
  have htlm : (t : ℤ) = l + m := by omega
  have hlmn : l * m = n := by
    have : (t : ℤ) = 2 * m + u := by omega
    rw [this] at h
    nlinarith
  have hmpos : 0 < m := by
    by_contra hm0
    push Not at hm0
    have : (0 : ℤ) ≤ l + m := by rw [← htlm]; positivity
    have : 0 < l * m := by rw [hlmn]; exact_mod_cast hn
    nlinarith
  have hupos : (0 : ℤ) < u := by exact_mod_cast hu
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = m := ⟨m.toNat, Int.toNat_of_nonneg hmpos.le⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = l := ⟨l.toNat, Int.toNat_of_nonneg (by omega)⟩
  have hde : d * e = n := by
    have : (d : ℤ) * e = n := by rw [hd, he, mul_comm]; exact hlmn
    exact_mod_cast this
  have hte : e + d = t := by
    have : (e : ℤ) + d = t := by rw [hd, he, htlm]
    exact_mod_cast this
  have hdlt : d < e := by
    have : (d : ℤ) < e := by rw [hd, he]; omega
    exact_mod_cast this
  have hdpos : 0 < d := by exact_mod_cast (hd ▸ hmpos)
  refine ⟨d, ?_⟩
  simp only [hypSet, Finset.mem_filter, Nat.mem_divisors]
  have hnd : n / d = e := by rw [← hde]; exact Nat.mul_div_cancel_left e hdpos
  refine ⟨⟨⟨e, hde.symm⟩, by omega⟩, ?_, by rw [hnd]; exact hte⟩
  calc d * d < d * e := Nat.mul_lt_mul_of_pos_left hdlt hdpos
    _ = n := hde
open Classical in
lemma fiber_of_R (n : ℕ) (S : Finset Mat2) (c g : Mat2 → ℂ) (hS : ∀ M ∈ S, M.det = n)
    (hg : ∀ M N, PMConj M N → g N = g M)
    (hC : ∀ M₀ : Mat2, M₀.det = n → ∑ M ∈ S with PMConj M₀ M, c M = (pzWeight M₀ : ℂ))
    (t : ℕ) (R : Finset Mat2) (h1 : ∀ r ∈ R, r.det = n ∧ r.trace.natAbs = t)
    (h2 : ∀ M : Mat2, M.det = n → M.trace.natAbs = t → pzWeight M ≠ 0 → ∃ r ∈ R, PMConj r M)
    (h3 : ∀ r ∈ R, ∀ r' ∈ R, PMConj r r' → r = r') :
    ∑ M ∈ S with M.trace.natAbs = t, c M * g M = ∑ r ∈ R, (pzWeight r : ℂ) * g r := by
  have hfilt : S.filter (fun M => M.trace.natAbs = t) =
      S.filter (fun M => M.det = (n : ℤ) ∧ M.trace.natAbs = t) := by
    ext M
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, hS M h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [hfilt]
  convert glue_sum_g n S c g hS hg hC (fun M => M.det = (n : ℤ) ∧ M.trace.natAbs = t) (fun M hM => hM.1)
    (fun M N hM hMN => ⟨by rw [hMN.det_eq, hM.1], by rw [hMN.trace_natAbs_eq, hM.2]⟩) R h1
    (fun M hM hw => h2 M hM.1 hM.2 hw) h3
lemma discr_of_fiber {n t : ℕ} {M : Mat2} (hdet : M.det = n) (htr : M.trace.natAbs = t) :
    M.trace ^ 2 - 4 * M.det = (t : ℤ) ^ 2 - 4 * n := by
  rw [hdet, ← htr, Int.natAbs_sq]
def scalRep (s : ℤ) : Mat2 := !![s, 0; 0, s]
lemma scalar_fiber_cls {n : ℕ} {s : ℕ} (hns : (n : ℤ) = s * s) (M : Mat2)
    (hdet : M.det = n) (hsc : M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1) :
    PMConj (scalRep s) M := by
  obtain ⟨h01, h10, h00⟩ := hsc
  have hM' : M = !![M 0 0, 0; 0, M 0 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, h00]
  rw [Matrix.det_fin_two, h01, h10] at hdet
  have hm : M 0 0 * M 0 0 = (s : ℤ) * s := by
    rw [← hns, ← hdet, ← h00]; ring
  generalize M 0 0 = m at hM' hm
  subst hM'
  rcases mul_self_eq_mul_self_iff.1 hm with hm | hm
  · exact ⟨1, Or.inl (by simp [scalRep, hm])⟩
  · refine ⟨1, Or.inr ?_⟩
    simp [scalRep, hm]
open Classical in
theorem fiber_sum (n : ℕ) (hn : 1 ≤ n) (S : Finset Mat2) (c g : Mat2 → ℂ)
    (hS : ∀ M ∈ S, M.det = n) (hg : ∀ M N, PMConj M N → g N = g M)
    (hC : ∀ M₀ : Mat2, M₀.det = n → ∑ M ∈ S with PMConj M₀ M, c M = (pzWeight M₀ : ℂ))
    (t : ℕ) :
    ∑ M ∈ S with M.trace.natAbs = t, c M * g M =
      -(∑ x ∈ redForms (4 * n - (t : ℤ) ^ 2), (hurwitzWeight x.1 x.2.1 x.2.2 : ℂ) *
          (g (matOf t x) + if t = 0 then 0 else g (matOf t (negF x)))) +
        ∑ d ∈ hypSet n t, ∑ b ∈ Finset.range (n / d - d), g (hypRep ((n / d : ℕ) : ℤ) (d : ℤ) b) +
        (if t = 2 * Nat.sqrt n ∧ IsSquare n then
          (1 / 6 : ℂ) * g (scalRep (Nat.sqrt n : ℤ)) else 0) := by
  have hsc0 : t = 2 * Nat.sqrt n ∧ IsSquare n → (t : ℤ) ^ 2 = 4 * n := by
    rintro ⟨h1, ⟨r, hr⟩⟩
    have : Nat.sqrt n = r := by rw [hr]; exact Nat.sqrt_eq r
    rw [h1, this]
    have : (n : ℤ) = r * r := by exact_mod_cast hr
    push_cast; rw [this]; ring
  rcases lt_trichotomy ((t : ℤ) ^ 2) (4 * n) with hlt | heq | hgt
  · obtain ⟨e1, e2, e3⟩ := ellR_spec n t hn hlt
    rw [fiber_of_R n S c g hS hg hC t (ellR n t) e1 (fun M a b _ => e2 M a b) e3,
      ellR_sum n t hlt, hypSet_eq_empty_of_le n t hn hlt.le, ite_eq_right (fun h => by
        have := hsc0 h; omega)]
    simp
  · have ht0 : t ≠ 0 := by
      rintro rfl
      have : (n : ℤ) = 0 := by simpa using heq
      omega
    have h2 : (2 : ℕ) ∣ t := by
      apply Nat.Prime.dvd_of_dvd_pow Nat.prime_two (n := 2)
      have : t ^ 2 = 4 * n := by exact_mod_cast heq
      rw [this]; exact ⟨2 * n, by ring⟩
    obtain ⟨s, rfl⟩ := h2
    have hns : (n : ℤ) = (s : ℤ) * s := by push_cast at heq; nlinarith
    have hnsq : n = s * s := by exact_mod_cast hns
    have hsq : Nat.sqrt n = s := by rw [hnsq]; exact Nat.sqrt_eq s
    have hD : redForms (4 * n - ((2 * s : ℕ) : ℤ) ^ 2) = ∅ :=
      redForms_eq_empty _ (by linarith)
    have hrT : (scalRep s).det = n ∧ (scalRep s).trace.natAbs = 2 * s := by
      refine ⟨by simp [scalRep, Matrix.det_fin_two, hns], ?_⟩
      simp [scalRep, Matrix.trace_fin_two]; omega
    have hrw : pzWeight (scalRep s) = 1 / 6 := by simp [pzWeight, scalRep]
    rw [fiber_of_R n S c g hS hg hC (2 * s) {scalRep s} (by simpa using hrT) (by
        intro M hdet htr hw
        refine ⟨scalRep s, by simp, ?_⟩
        rcases pzWeight_ne_zero_cases M hw with hsc | hlt | hgt
        · exact scalar_fiber_cls hns M hdet hsc
        · rw [discr_of_fiber hdet htr] at hlt; omega
        · rw [discr_of_fiber hdet htr] at hgt; omega) (by simp), hD,
      hypSet_eq_empty_of_le n _ hn heq.le, hsq, ite_eq_left ⟨rfl, ⟨s, hnsq⟩⟩]
    simp [hrw]
  · have hD : redForms (4 * n - (t : ℤ) ^ 2) = ∅ := redForms_eq_empty _ (by linarith)
    rw [hD, ite_eq_right (fun h => by have := hsc0 h; omega)]
    by_cases hne : (hypSet n t).Nonempty
    · obtain ⟨d0, hd0⟩ := hne
      obtain ⟨f0, f1, f2, f3⟩ := hypSet_facts hd0
      have hset : hypSet n t = {d0} := by
        ext d
        simp only [Finset.mem_singleton]
        exact ⟨fun h => hypSet_subsingleton h hd0, fun h => h ▸ hd0⟩
      obtain ⟨e1, e2, e3⟩ := hypR_spec n d0 (n / d0) f0 f1 f2
      rw [fiber_of_R n S c g hS hg hC t (hypR d0 (n / d0)) (by rw [← f3]; exact e1)
        (fun M a b _ => by rw [← f3] at b; exact e2 M a b) e3, hypR_sum d0 _ f1, hset]
      simp
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [fiber_of_R n S c g hS hg hC t ∅ (by simp) (by
        intro M hdet htr hw
        exfalso
        rcases pzWeight_ne_zero_cases M hw with hsc | hlt | hgt'
        · obtain ⟨h01, h10, h00⟩ := hsc
          have : M.trace ^ 2 - 4 * M.det = 0 := by
            rw [Matrix.trace_fin_two, Matrix.det_fin_two, h01, h10, h00]; ring
          rw [discr_of_fiber hdet htr] at this; omega
        · rw [discr_of_fiber hdet htr] at hlt; omega
        · rw [discr_of_fiber hdet htr] at hgt'
          obtain ⟨r, hr⟩ := hgt'.2
          have hu : 0 < r.natAbs := by
            rcases Nat.eq_zero_or_pos r.natAbs with h | h
            · exfalso
              have : r = 0 := Int.natAbs_eq_zero.1 h
              subst this; simp at hr; have := hgt'.1; omega
            · exact h
          have hu2 : (t : ℤ) ^ 2 - 4 * n = (r.natAbs : ℤ) ^ 2 := by
            rw [Int.natAbs_sq, hr]; ring
          obtain ⟨d, hd⟩ := hyp_params n t r.natAbs hn hu hu2
          rw [hne] at hd
          simp at hd) (by simp), hne]
      simp
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.ClassSumAux
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset
lemma HNs_eq_sum (N : ℕ) [NeZero N] (s : ℕ) (t : ℤ) (n : ℕ) :
    (HNs N s t n : ℂ) = ∑ x ∈ redForms (4 * n - t ^ 2), (hurwitzWeight x.1 x.2.1 x.2.2 : ℂ) *
      (fixN N ((s : ℤ) • matOf t x) : ℂ) := by
  unfold HNs redForms
  push_cast
  rfl
lemma HNs_eq_zero_cs (N : ℕ) [NeZero N] (s : ℕ) (t : ℤ) (n : ℕ) (h : 4 * (n : ℤ) ≤ t ^ 2) :
    (HNs N s t n : ℂ) = 0 := by
  rw [HNs_eq_sum, redForms_eq_empty _ (by linarith)]
  simp
lemma matOf_negF_eq (t : ℤ) (x : QF) (h : (t - x.2.1) % 2 = 0) :
    matOf t (negF x) = -(matOf (-t) x) := by
  obtain ⟨a, b, c⟩ := x
  simp only at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matOf, negF] <;> omega
lemma Icc_sum_split (f : ℤ → ℂ) (L : ℕ) :
    ∑ t ∈ Finset.Icc (-(L : ℤ)) L, f t =
      ∑ t ∈ Finset.range (L + 1), (f t + if t = 0 then 0 else f (-t)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have : Finset.Icc (-((L + 1 : ℕ) : ℤ)) ((L + 1 : ℕ) : ℤ) =
        insert (-((L + 1 : ℕ) : ℤ)) (insert ((L + 1 : ℕ) : ℤ) (Finset.Icc (-(L : ℤ)) L)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [this, Finset.sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      Finset.sum_insert (by simp only [mem_Icc]; omega), ih, Finset.sum_range_succ _ (L + 1)]
    simp
    ring
def gfun (N : ℕ) [NeZero N] (w m s : ℕ) (M : Mat2) : ℂ :=
  (symTrace w M.trace m : ℂ) * (fixN N ((s : ℤ) • M) : ℂ)
lemma gfun_pmConj (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (m s : ℕ) {M M' : Mat2}
    (h : PMConj M M') : gfun N w m s M' = gfun N w m s M := by
  unfold gfun
  rw [fixN_smul_pmConj N (s : ℤ) h]
  congr 2
  obtain ⟨γ, h | h⟩ := h
  · rw [h, trace_conj]
  · rw [h, Matrix.trace_neg, trace_conj, symTrace_neg_of_even w hw]
lemma gfun_matOf (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (m s t : ℕ)
    (x : QF) (hx : x ∈ redForms (4 * m - (t : ℤ) ^ 2)) :
    gfun N w m s (matOf t x) = (symTrace w t m : ℂ) * (fixN N ((s : ℤ) • matOf t x) : ℂ) ∧
    gfun N w m s (matOf t (negF x)) =
      (symTrace w t m : ℂ) * (fixN N ((s : ℤ) • matOf (-(t : ℤ)) x) : ℂ) := by
  have hpos : 0 < 4 * (m : ℤ) - (t : ℤ) ^ 2 := by
    by_contra hcon
    rw [redForms_eq_empty _ (by omega)] at hx
    simp at hx
  have h : (t : ℤ) ^ 2 < 4 * m := by omega
  have hpar := (ell_hfacts m t h x hx).2.2.2
  refine ⟨?_, ?_⟩
  · unfold gfun
    rw [ell_htrp m t h x hx]
  · unfold gfun
    rw [ell_htrm m t h x hx, matOf_negF_eq t x hpar, smul_neg, fixN_neg]
lemma ell_term (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (m s t : ℕ) :
    -(∑ x ∈ redForms (4 * m - (t : ℤ) ^ 2), (hurwitzWeight x.1 x.2.1 x.2.2 : ℂ) *
        (gfun N w m s (matOf t x) + if t = 0 then 0 else gfun N w m s (matOf t (negF x)))) =
      -((symTrace w t m : ℂ) * HNs N s t m +
        if t = 0 then 0 else (symTrace w (-(t : ℤ)) m : ℂ) * HNs N s (-(t : ℤ)) m) := by
  rw [HNs_eq_sum, HNs_eq_sum, neg_sq, symTrace_neg_of_even w hw]
  congr 1
  by_cases ht : t = 0
  · simp only [ite_eq_left ht, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(gfun_matOf N w hw m s t x hx).1]; ring
  · simp only [ite_eq_right ht, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(gfun_matOf N w hw m s t x hx).1, (gfun_matOf N w hw m s t x hx).2]; ring
lemma hyp_total_sum (N : ℕ) [NeZero N] (w m s B : ℕ) (hB : 2 * m ≤ B) :
    ∑ t ∈ Finset.range (B + 1), ∑ d ∈ hypSet m t, ∑ b ∈ Finset.range (m / d - d),
        gfun N w m s (hypRep ((m / d : ℕ) : ℤ) (d : ℤ) b) = hypN N w s m := by
  classical
  have hset : ∀ t, hypSet m t =
      (m.divisors.filter (fun d => d * d < m)).filter (fun d => m / d + d = t) := by
    intro t
    ext d
    simp only [hypSet, Finset.mem_filter]
    tauto
  simp_rw [hset]
  rw [Finset.sum_fiberwise_of_maps_to (s := m.divisors.filter (fun d => d * d < m))
    (t := Finset.range (B + 1)) (g := fun d => m / d + d)
    (f := fun d => ∑ b ∈ Finset.range (m / d - d),
        gfun N w m s (hypRep ((m / d : ℕ) : ℤ) (d : ℤ) b))]
  · unfold hypN
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold gfun
    simp only [hypRep, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    rfl
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    simp only [Finset.mem_range]
    have h1 : m / d ≤ m := Nat.div_le_self m d
    have h2 : d ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hd.1.2) hd.1.1
    omega
lemma scal_total_sum (N : ℕ) [NeZero N] (w m s B : ℕ) (hB : 2 * m ≤ B) :
    ∑ t ∈ Finset.range (B + 1), (if t = 2 * Nat.sqrt m ∧ IsSquare m then
        (1 / 6 : ℂ) * gfun N w m s (scalRep (Nat.sqrt m : ℤ)) else 0) = scalN N w s m := by
  unfold scalN
  by_cases hsq : IsSquare m
  · simp only [hsq, and_true, ite_true]
    rw [Finset.sum_ite_eq' (Finset.range (B + 1)) (2 * Nat.sqrt m)]
    have : 2 * Nat.sqrt m ∈ Finset.range (B + 1) := by
      have := Nat.sqrt_le_self m
      simp only [Finset.mem_range]; omega
    rw [ite_eq_left this]
    unfold gfun
    have e1 : (s : ℤ) • scalRep (Nat.sqrt m : ℤ) = ((s * Nat.sqrt m : ℕ) : ℤ) • (1 : Mat2) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [scalRep]
    have e2 : (scalRep (Nat.sqrt m : ℤ)).trace = ((2 * Nat.sqrt m : ℕ) : ℤ) := by
      simp [scalRep, Matrix.trace_fin_two]; ring
    rw [e1, e2]
    ring
  · simp [hsq]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Nebentypus.ParityClassSum
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral
def HNsParity (N : ℕ) [NeZero N] (w s : ℕ) (t : ℤ) (m : ℕ) : ℂ :=
  ∑ x ∈ redForms (4 * m - t ^ 2),
    (hurwitzWeight x.1 x.2.1 x.2.2 : ℂ) *
      fixNParity N w ((s : ℤ) • matOf t x)
def hypNParity (N : ℕ) [NeZero N] (w s m : ℕ) : ℂ :=
  ∑ d ∈ m.divisors.filter (fun d => d * d < m),
    (symTrace w ((m / d : ℕ) + d) m : ℂ) *
      ∑ b ∈ Finset.range (m / d - d),
        fixNParity N w
          ((s : ℤ) • !![((m / d : ℕ) : ℤ), (b : ℤ); 0, (d : ℤ)])
def scalNParity (N : ℕ) [NeZero N] (w s m : ℕ) : ℂ :=
  if IsSquare m then
    (1 / 6 : ℂ) *
      (symTrace w (2 * Nat.sqrt m) m : ℂ) *
      fixNParity N w (((s * Nat.sqrt m : ℕ) : ℤ) • (1 : Mat2))
  else 0
lemma HNsParity_eq_zero (N : ℕ) [NeZero N] (w s : ℕ)
    (t : ℤ) (m : ℕ) (h : 4 * (m : ℤ) ≤ t ^ 2) :
    HNsParity N w s t m = 0 := by
  unfold HNsParity
  rw [redForms_eq_empty _ (by linarith)]
  simp
lemma gfunParity_matOf (N : ℕ) [NeZero N] (w m s t : ℕ)
    (x : QF) (hx : x ∈ redForms (4 * m - (t : ℤ) ^ 2)) :
    gfunParity N w m s (matOf t x) =
        (symTrace w t m : ℂ) *
          fixNParity N w ((s : ℤ) • matOf t x) ∧
    gfunParity N w m s (matOf t (negF x)) =
        (symTrace w (-(t : ℤ)) m : ℂ) *
          fixNParity N w ((s : ℤ) • matOf (-(t : ℤ)) x) := by
  have hpos : 0 < 4 * (m : ℤ) - (t : ℤ) ^ 2 := by
    by_contra hcon
    rw [redForms_eq_empty _ (by omega)] at hx
    simp at hx
  have ht : (t : ℤ) ^ 2 < 4 * m := by omega
  have hpar := (ell_hfacts m t ht x hx).2.2.2
  constructor
  · unfold gfunParity
    rw [ell_htrp m t ht x hx]
  · unfold gfunParity
    rw [ell_htrm m t ht x hx, matOf_negF_eq t x hpar,
      smul_neg, fixNParity_neg, symTrace_neg_parity]
    ring
lemma ell_termParity (N : ℕ) [NeZero N] (w m s t : ℕ) :
    -(∑ x ∈ redForms (4 * m - (t : ℤ) ^ 2),
        (hurwitzWeight x.1 x.2.1 x.2.2 : ℂ) *
          (gfunParity N w m s (matOf t x) +
            if t = 0 then 0 else
              gfunParity N w m s (matOf t (negF x)))) =
      -((symTrace w t m : ℂ) * HNsParity N w s t m +
        if t = 0 then 0 else
          (symTrace w (-(t : ℤ)) m : ℂ) *
            HNsParity N w s (-(t : ℤ)) m) := by
  unfold HNsParity
  rw [neg_sq]
  congr 1
  by_cases ht : t = 0
  · simp only [ite_eq_left ht, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(gfunParity_matOf N w m s t x hx).1]
    ring
  · simp only [ite_eq_right ht, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(gfunParity_matOf N w m s t x hx).1,
      (gfunParity_matOf N w m s t x hx).2]
    ring
lemma hyp_total_sumParity (N : ℕ) [NeZero N]
    (w m s B : ℕ) (hB : 2 * m ≤ B) :
    ∑ t ∈ Finset.range (B + 1),
      ∑ d ∈ hypSet m t,
        ∑ b ∈ Finset.range (m / d - d),
          gfunParity N w m s
            (hypRep ((m / d : ℕ) : ℤ) (d : ℤ) b) =
      hypNParity N w s m := by
  classical
  have hset : ∀ t, hypSet m t =
      (m.divisors.filter (fun d => d * d < m)).filter
        (fun d => m / d + d = t) := by
    intro t
    ext d
    simp only [hypSet, Finset.mem_filter]
    tauto
  simp_rw [hset]
  rw [Finset.sum_fiberwise_of_maps_to
    (s := m.divisors.filter (fun d => d * d < m))
    (t := Finset.range (B + 1)) (g := fun d => m / d + d)
    (f := fun d => ∑ b ∈ Finset.range (m / d - d),
      gfunParity N w m s
        (hypRep ((m / d : ℕ) : ℤ) (d : ℤ) b))]
  · unfold hypNParity
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold gfunParity
    simp only [hypRep, Matrix.trace_fin_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    simp only [Finset.mem_range]
    have h1 : m / d ≤ m := Nat.div_le_self m d
    have h2 : d ≤ m :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hd.1.2) hd.1.1
    omega
lemma scal_total_sumParity (N : ℕ) [NeZero N]
    (w m s B : ℕ) (hB : 2 * m ≤ B) :
    ∑ t ∈ Finset.range (B + 1),
      (if t = 2 * Nat.sqrt m ∧ IsSquare m then
        (1 / 6 : ℂ) *
          gfunParity N w m s (scalRep (Nat.sqrt m : ℤ))
       else 0) = scalNParity N w s m := by
  unfold scalNParity
  by_cases hsq : IsSquare m
  · simp only [hsq, and_true, ite_true]
    rw [Finset.sum_ite_eq' (Finset.range (B + 1))
      (2 * Nat.sqrt m)]
    have hmem : 2 * Nat.sqrt m ∈ Finset.range (B + 1) := by
      have hsqrt := Nat.sqrt_le_self m
      simp only [Finset.mem_range]
      omega
    rw [ite_eq_left hmem]
    unfold gfunParity
    have e1 :
        (s : ℤ) • scalRep (Nat.sqrt m : ℤ) =
          ((s * Nat.sqrt m : ℕ) : ℤ) • (1 : Mat2) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [scalRep]
    have e2 :
        (scalRep (Nat.sqrt m : ℤ)).trace =
          ((2 * Nat.sqrt m : ℕ) : ℤ) := by
      simp [scalRep, Matrix.trace_fin_two]
      ring
    rw [e1, e2]
    ring_nf
    ac_rfl
  · simp [hsq]
theorem sum_coeff_fixNParity
    (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (w m : ℕ) (hm1 : 1 ≤ m) (s : ℕ)
    (ξ : HeckeAlg) (hS : SupportedDet m ξ) (hC : PropC m ξ) :
    ∑ M ∈ ξ.coeff.support,
        (ξ.coeff M : ℂ) * (symTrace w M.trace m : ℂ) *
          fixNParity N w ((s : ℤ) • M) =
      -∑ t ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m),
        (symTrace w t m : ℂ) * HNsParity N w s t m +
      hypNParity N w s m + scalNParity N w s m := by
  classical
  have hg : ∀ M M' : Mat2, PMConj M M' →
      gfunParity N w m s M' = gfunParity N w m s M :=
    fun M M' h => gfunParity_pmConj N w m s h
  have hC' : ∀ M₀ : Mat2, M₀.det = m →
      ∑ M ∈ ξ.coeff.support with PMConj M₀ M,
        (ξ.coeff M : ℂ) = (pzWeight M₀ : ℂ) := by
    intro M₀ h
    rw [← hC M₀ h]
    push_cast
    rfl
  set B : ℕ :=
    ξ.coeff.support.sup (fun M => M.trace.natAbs) + 2 * m with hB
  have hmaps : ∀ M ∈ ξ.coeff.support,
      M.trace.natAbs ∈ Finset.range (B + 1) := by
    intro M hM
    have hle : M.trace.natAbs ≤
        ξ.coeff.support.sup (fun M => M.trace.natAbs) :=
      Finset.le_sup (f := fun M => M.trace.natAbs) hM
    simp only [Finset.mem_range]
    omega
  have step1 :
      ∑ M ∈ ξ.coeff.support,
          (ξ.coeff M : ℂ) * (symTrace w M.trace m : ℂ) *
            fixNParity N w ((s : ℤ) • M) =
        ∑ t ∈ Finset.range (B + 1),
          ∑ M ∈ ξ.coeff.support with M.trace.natAbs = t,
            (ξ.coeff M : ℂ) * gfunParity N w m s M := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun M _ => ?_
    unfold gfunParity
    ring
  have step2 : ∀ t ∈ Finset.range (B + 1),
      ∑ M ∈ ξ.coeff.support with M.trace.natAbs = t,
          (ξ.coeff M : ℂ) * gfunParity N w m s M =
        (-((symTrace w t m : ℂ) * HNsParity N w s t m +
          if t = 0 then 0 else
            (symTrace w (-(t : ℤ)) m : ℂ) *
              HNsParity N w s (-(t : ℤ)) m)) +
        (∑ d ∈ hypSet m t,
          ∑ b ∈ Finset.range (m / d - d),
            gfunParity N w m s
              (hypRep ((m / d : ℕ) : ℤ) (d : ℤ) b)) +
        (if t = 2 * Nat.sqrt m ∧ IsSquare m then
          (1 / 6 : ℂ) *
            gfunParity N w m s (scalRep (Nat.sqrt m : ℤ))
         else 0) := by
    intro t _
    rw [fiber_sum m hm1 ξ.coeff.support
      (fun M => (ξ.coeff M : ℂ))
      (gfunParity N w m s) hS hg hC' t,
      ell_termParity N w m s t]
  rw [step1, Finset.sum_congr rfl step2,
    Finset.sum_add_distrib, Finset.sum_add_distrib,
    hyp_total_sumParity N w m s B (by omega),
    scal_total_sumParity N w m s B (by omega)]
  congr 2
  rw [Finset.sum_neg_distrib]
  congr 1
  have hsplit := Icc_sum_split
    (fun t : ℤ =>
      (symTrace w t m : ℂ) * HNsParity N w s t m)
    (2 * m)
  push_cast at hsplit
  rw [hsplit]
  refine Finset.sum_subset
    (fun x hx => by
      simp only [Finset.mem_range] at hx ⊢
      omega) ?_ |>.symm
  intro t _ ht
  simp only [Finset.mem_range, not_lt] at ht
  have hbig : 4 * (m : ℤ) ≤ (t : ℤ) ^ 2 := by
    have : (2 * m + 1 : ℤ) ≤ t := by exact_mod_cast ht
    nlinarith
  have h1 : HNsParity N w s (t : ℤ) m = 0 :=
    HNsParity_eq_zero N w s _ m hbig
  have h2 : HNsParity N w s (-(t : ℤ)) m = 0 :=
    HNsParity_eq_zero N w s _ m (by rw [neg_sq]; exact hbig)
  simp [h1, h2]
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.SumCoeff
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
lemma sum_coeff_traceFun (n : ℕ) (hn : 1 ≤ n) (ξ : HeckeAlg) (hS : SupportedDet n ξ)
    (hC : PropC n ξ) (g : ℤ → ℚ) (hg : ∀ t, g (-t) = g t) :
    ∑ M ∈ ξ.coeff.support, ξ.coeff M * g M.trace =
      -∑ t ∈ Icc (-(2 * n : ℤ)) (2 * n), g t * (hurwitzExt (4 * n - t ^ 2) : ℚ) := by
  classical
  set q : ℤ → ℚ := g with hq
  have hqe : ∀ t, q (-t) = q t := hg
  set N : ℕ := ξ.coeff.support.sup (fun M => M.trace.natAbs) + 2 * n with hN
  set F : ℕ → ℚ := fun t => if t = 0 then -hurwitzExt (4 * n) else -2 * hurwitzExt (4 * n - (t : ℤ) ^ 2)
    with hF
  have hmaps : ∀ M ∈ ξ.coeff.support, M.trace.natAbs ∈ range (N + 1) := by
    intro M hM
    have : M.trace.natAbs ≤ ξ.coeff.support.sup (fun M => M.trace.natAbs) :=
      Finset.le_sup (f := fun M => M.trace.natAbs) hM
    simp only [mem_range]; omega
  have step1 : ∑ M ∈ ξ.coeff.support, ξ.coeff M * q M.trace =
      ∑ t ∈ range (N + 1), q t * F t := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hfib : ∀ M ∈ ξ.coeff.support.filter (fun M => M.trace.natAbs = t),
        ξ.coeff M * q M.trace = q t * ξ.coeff M := by
      intro M hM
      have h := (Finset.mem_filter.1 hM).2
      have : q M.trace = q t := by
        rcases Int.natAbs_eq M.trace with h' | h'
        · rw [h', h]
        · rw [h', hqe, h]
      rw [this]; ring
    rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
    congr 1
    exact classSum_hurwitzExt n hn ξ.coeff.support ξ.coeff hS hC t
  have step2 : ∑ t ∈ range (N + 1), q t * F t = ∑ t ∈ range (2 * n + 1), q t * F t := by
    symm
    refine Finset.sum_subset (by intro x; simp only [mem_range]; omega) ?_
    intro t ht ht2
    simp only [mem_range, not_lt] at ht ht2
    have : F t = 0 := by
      simp only [hF]
      rw [ite_eq_right (by omega), hurwitzExt_eq_zero_of_gt n hn t (by omega)]; ring
    rw [this]; ring
  rw [step1, step2]
  have := sum_Icc_even (fun t => q t * hurwitzExt (4 * n - t ^ 2)) (fun t => by
    simp [hqe]) (2 * n)
  push_cast at this
  rw [this, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : t = 0
  · subst ht; simp [hF]
  · simp [hF, ht]; ring
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Eps
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem sum_coeff_eq_epsN (m : ℕ) (hm1 : 1 ≤ m) (ξ : HeckeAlg) (hS : SupportedDet m ξ)
    (hC : PropC m ξ) : ∑ M ∈ ξ.coeff.support, ξ.coeff M = epsN m := by
  have h := sum_coeff_traceFun m hm1 ξ hS hC (fun _ => 1) (fun _ => rfl)
  simp only [mul_one, one_mul] at h
  rw [h, epsN]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Nebentypus.ParityTraceClass
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral
theorem trace_opVParity_class
    (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (w m : ℕ) (hm1 : 1 ≤ m) (hm : m.Coprime N)
    (s : ℕ) (hs1 : 1 ≤ s) (hs : s.Coprime N)
    (ξ : HeckeAlg)
    (hS : SupportedDet m ξ)
    (hA : PropA m ξ)
    (hB : PropB ξ)
    (hC : PropC m ξ) :
    LinearMap.trace ℂ (VModParity N w)
        (opVParity N w (hk (pScal s) * ξ)) =
      (s : ℂ) ^ w *
        (-∑ t ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m),
            (symTrace w t m : ℂ) *
              HNsParity N w s t m +
          hypNParity N w s m +
          scalNParity N w s m) -
        bdryTrParity N w s m +
        if w = 0 then
          (ArithmeticFunction.sigma 1 m : ℂ) -
            (epsN m : ℂ)
        else 0 := by
  rw [trace_opVParity_class_raw N w m hm1 hm
    s hs1 hs ξ hS hA hB]
  have hclass :
      ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) *
          gfunParity N w m s M =
        -∑ t ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m),
            (symTrace w t m : ℂ) * HNsParity N w s t m +
          hypNParity N w s m + scalNParity N w s m := by
    simpa only [gfunParity, mul_assoc] using
      sum_coeff_fixNParity N hN w m hm1 s ξ hS hC
  rw [hclass]
  have he :
      ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) =
        (epsN m : ℂ) := by
    rw [← sum_coeff_eq_epsN m hm1 ξ hS hC]
    push_cast
    rfl
  rw [he]
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Nebentypus.ParityNonEllDefs
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson
open RamanujanPeterssonGeneral
def nonEllParity (N : ℕ) [NeZero N] (w s m : ℕ) : ℂ :=
  (s : ℂ) ^ w *
      (hypNParity N w s m + scalNParity N w s m) -
    bdryTrParity N w s m +
    if w = 0 then
      (ArithmeticFunction.sigma 1 m : ℂ) - (epsN m : ℂ)
    else 0
def bdryComboParity (N : ℕ) [NeZero N]
    (w p n : ℕ) : ℂ :=
  nonEllParity N w 1 (p ^ n) -
    if 2 ≤ n then
      (p : ℂ) * nonEllParity N w p (p ^ (n - 2))
    else 0
theorem trace_opVParity
    (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (w m : ℕ) (hm1 : 1 ≤ m) (hm : m.Coprime N)
    (s : ℕ) (hs1 : 1 ≤ s) (hs : s.Coprime N)
    (ξ : HeckeAlg)
    (hS : SupportedDet m ξ)
    (hA : PropA m ξ)
    (hB : PropB ξ)
    (hC : PropC m ξ) :
    LinearMap.trace ℂ (VModParity N w)
        (opVParity N w (hk (pScal s) * ξ)) =
      (s : ℂ) ^ w *
        -∑ t ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m),
          (symTrace w t m : ℂ) *
            HNsParity N w s t m +
        nonEllParity N w s m := by
  rw [trace_opVParity_class N hN w m hm1 hm
    s hs1 hs ξ hS hA hB hC]
  simp only [nonEllParity]
  ring
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Defs
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset
def ordMat (t : ℤ) (q : ℕ) (f : ℤ) : Mat2 :=
  let X := (4 * (q : ℤ) - t ^ 2) / f ^ 2
  formMat t f (f * (X % 2)) (f * ((X + X % 2) / 4))
def fixPlus (N : ℕ) [NeZero N] (M : Mat2) : ℕ :=
  #{u : PVec N | addOrderOf u = N ∧ rowAct N u M = u}
open scoped Classical in
def endIndexW {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) : ℕ :=
  if _ : W.IsElliptic then
    (Subalgebra.toSubmodule (Algebra.adjoin ℤ
      {(TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.frobeniusIsogeny W.toAffine) :
        TauCeti.Isogeny.Hom W.toAffine W.toAffine)})).toAddSubgroup.index
  else 0
def ellCount (F : Type*) [Field F] [Fintype F] [DecidableEq F] (t : ℤ) (f : ℕ) : ℕ :=
  #{a : Fin 5 → F | (weierstrassOfCoeffs a).Δ ≠ 0 ∧ traceFrob (weierstrassOfCoeffs a) = t ∧
    endIndexW (weierstrassOfCoeffs a) = f}
def towerP (p : ℕ) (X : ℤ) : ℚ :=
  hurwitzPrim X + (1 - (p : ℚ)) *
    ∑ j ∈ Finset.Icc 1 X.toNat with (p : ℤ) ^ (2 * j) ∣ X, hurwitzPrim (X / (p : ℤ) ^ (2 * j))
def kronSym (d : ℤ) (p : ℕ) : ℤ :=
  if p = 2 then (if 2 ∣ d then 0 else if d % 8 = 1 ∨ d % 8 = 7 then 1 else -1) else jacobiSym d p
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Bridge
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset WeierstrassCurve TauCeti.Isogeny
private theorem endDataW (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n)
    (W : WeierstrassCurve (GaloisField p n)) [W.IsElliptic] (hW : W.IsOrdinary p) :
    ∃ (ω : TauCeti.OrdinaryEnd hW) (s m : ℤ),
      (∀ z : TauCeti.OrdinaryEnd hW, ∃! uv : ℤ × ℤ, z = (uv.1 : TauCeti.OrdinaryEnd hW) +
        (uv.2 : TauCeti.OrdinaryEnd hW) * ω) ∧
      ω ^ 2 = (s : TauCeti.OrdinaryEnd hW) * ω - (m : TauCeti.OrdinaryEnd hW) ∧
      0 < endIndexW W ∧
      (endIndexW W : ℤ) ^ 2 * (4 * m - s ^ 2) = 4 * (p : ℤ) ^ n - traceFrob W ^ 2 ∧
      0 < 4 * m - s ^ 2 ∧
      Nat.card (TauCeti.Isogeny.Hom W.toAffine W.toAffine)ˣ = unitCount (4 * m - s ^ 2) := by
  haveI : ExpChar (GaloisField p n) p := ExpChar.prime Fact.out
  have hcard : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n (by omega)
  have htr : traceFrob W = W.frobeniusTrace := traceFrob_eq_frobeniusTrace _
  have hpt : ¬ (p : ℤ) ∣ traceFrob W := by
    rw [htr]; exact (WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace p _).1 hW
  set fr : TauCeti.Isogeny.Hom W.toAffine W.toAffine :=
    TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.frobeniusIsogeny W.toAffine) with hfr
  have hend : endIndexW W =
      (Subalgebra.toSubmodule (Algebra.adjoin ℤ ({fr} : Set (TauCeti.Isogeny.Hom W.toAffine
        W.toAffine)))).toAddSubgroup.index := by
    unfold endIndexW; rw [dite_eq_left (inferInstance : W.IsElliptic)]
  set t := traceFrob W with ht
  have hdisc : t ^ 2 < 4 * (p : ℤ) ^ n := by
    have hle : t ^ 2 ≤ 4 * (p : ℤ) ^ n := by
      have := WeierstrassCurve.frobeniusTrace_sq_le_four_mul_card (W := W)
      rw [hcard] at this; rw [htr]; exact_mod_cast this
    refine lt_of_le_of_ne hle fun h => hpt ?_
    have : (p : ℤ) ∣ t ^ 2 := by
      rw [h]; exact Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
    exact Int.Prime.dvd_pow' (p := p) Fact.out this
  have h' : fr * fr = (t : TauCeti.Isogeny.Hom W.toAffine W.toAffine) * fr -
      ((p ^ n : ℕ) : TauCeti.Isogeny.Hom W.toAffine W.toAffine) := by
    have h := TauCeti.Isogeny.ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny
      W.toAffine
    rw [TauCeti.Isogeny.Hom.mul_def]
    rw [hfr, h, ← htr, zsmul_eq_mul, nsmul_eq_mul, hcard, ← TauCeti.Isogeny.Hom.one_def, mul_one]
  let ε := TauCeti.OrdinaryEnd.ringEquiv hW
  have hπ : (ε.symm fr) ^ 2 =
      (t : TauCeti.OrdinaryEnd hW) * ε.symm fr -
        (((p ^ n : ℕ) : ℤ) : TauCeti.OrdinaryEnd hW) := by
    apply ε.injective
    simp only [map_pow, map_sub, map_mul, map_intCast, RingEquiv.apply_symm_apply]
    rw [sq]; push_cast at h' ⊢; exact h'
  have hrank := TauCeti.OrdinaryEnd.finrank_eq_two hW
  obtain ⟨a, c, s, m, ω, hb, hω, hπ', hc, hdq, hN, hidx⟩ :=
    quad_data (R := TauCeti.OrdinaryEnd hW) hrank (ε.symm fr) t ((p ^ n : ℕ) : ℤ)
      hπ (by push_cast; exact hdisc)
  have hind : (Subalgebra.toSubmodule (Algebra.adjoin ℤ ({fr} : Set (TauCeti.Isogeny.Hom
      W.toAffine W.toAffine)))).toAddSubgroup.index = c.natAbs := by
    have := index_adjoin_ringEquiv ε (ε.symm fr)
    rw [RingEquiv.apply_symm_apply] at this
    rw [this]; exact hidx
  have hind' : endIndexW W = c.natAbs := hend.trans hind
  refine ⟨ω, s, m, fun z => ?_, hω, ?_, ?_, hN, ?_⟩
  · obtain ⟨uv, h1⟩ := hb.2 z
    refine ⟨uv, h1.symm, fun uv' h2 => hb.1 ?_⟩
    rw [h1]; exact h2.symm
  · rw [hind']; exact Int.natAbs_pos.2 hc
  · rw [hind', Int.natCast_natAbs, sq_abs]
    have := hdq; push_cast at this; linarith
  · have := card_units_quadOrder (R := TauCeti.OrdinaryEnd hW) ω s m hω hN hb
    rw [← this]
    exact Nat.card_congr (Units.mapEquiv ε.toMulEquiv).toEquiv.symm
private theorem isOrdinaryW_of_trace (p : ℕ) [Fact p.Prime] (n : ℕ)
    (W : WeierstrassCurve (GaloisField p n)) [W.IsElliptic] (hpt : ¬ (p : ℤ) ∣ traceFrob W) :
    W.IsOrdinary p := by
  haveI : ExpChar (GaloisField p n) p := ExpChar.prime Fact.out
  rw [WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace, ← traceFrob_eq_frobeniusTrace]
  exact hpt
theorem endIndexW_spec (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n)
    (W : WeierstrassCurve (GaloisField p n)) [W.IsElliptic] (hpt : ¬ (p : ℤ) ∣ traceFrob W) :
    0 < endIndexW W ∧ ((endIndexW W : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - traceFrob W ^ 2) ∧
      0 < 4 * (p : ℤ) ^ n - traceFrob W ^ 2 ∧
      (((4 * (p : ℤ) ^ n - traceFrob W ^ 2) / (endIndexW W : ℤ) ^ 2) % 4 = 0 ∨
        ((4 * (p : ℤ) ^ n - traceFrob W ^ 2) / (endIndexW W : ℤ) ^ 2) % 4 = 3) ∧
      Nat.card (TauCeti.Isogeny.Hom W.toAffine W.toAffine)ˣ =
        unitCount ((4 * (p : ℤ) ^ n - traceFrob W ^ 2) / (endIndexW W : ℤ) ^ 2) := by
  have hW := isOrdinaryW_of_trace p n W hpt
  obtain ⟨ω, s, m, -, -, hpos, hrel, hN, hcard⟩ := endDataW p n hn W hW
  have hf0 : (endIndexW W : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hdiv : (4 * (p : ℤ) ^ n - traceFrob W ^ 2) / (endIndexW W : ℤ) ^ 2 = 4 * m - s ^ 2 := by
    rw [← hrel, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hf0)]
  rw [hdiv]
  refine ⟨hpos, ⟨_, by rw [← hrel]⟩, ?_, ?_, hcard⟩
  · rw [← hrel]; exact mul_pos (by positivity) hN
  · obtain ⟨k, hk | hk⟩ := Int.even_or_odd' s
    · subst hk
      have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
      omega
    · subst hk
      have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
      omega
theorem exists_basis_endW (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n)
    (W : WeierstrassCurve (GaloisField p n)) [W.IsElliptic] (hW : W.IsOrdinary p) :
    ∃ (ω : TauCeti.OrdinaryEnd hW) (s m : ℤ),
      (∀ z : TauCeti.OrdinaryEnd hW, ∃! uv : ℤ × ℤ, z = (uv.1 : TauCeti.OrdinaryEnd hW) +
        (uv.2 : TauCeti.OrdinaryEnd hW) * ω) ∧
      ω ^ 2 = (s : TauCeti.OrdinaryEnd hW) * ω - (m : TauCeti.OrdinaryEnd hW) ∧
      (endIndexW W : ℤ) ^ 2 * (4 * m - s ^ 2) = 4 * (p : ℤ) ^ n - traceFrob W ^ 2 := by
  obtain ⟨ω, s, m, h1, h2, -, h3, -, -⟩ := endDataW p n hn W hW
  exact ⟨ω, s, m, h1, h2, h3⟩
theorem endIndexW_variableChange {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F)
    (C : VariableChange F) : endIndexW (C • W) = endIndexW W := by
  by_cases hW : W.IsElliptic
  · haveI := hW
    haveI : (C • W).IsElliptic := inferInstance
    have e : C • W = C • W := rfl
    have e' : C⁻¹ • (C • W) = W := inv_smul_smul C W
    have hφ1 : (Hom.ofIsogeny (variableChangeIsogeny C⁻¹ e')).comp
        (Hom.ofIsogeny (variableChangeIsogeny C e)) = Hom.id W.toAffine := by
      rw [Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_inv_comp, Hom.id_def]
    have hφ2 : (Hom.ofIsogeny (variableChangeIsogeny C e)).comp
        (Hom.ofIsogeny (variableChangeIsogeny C⁻¹ e')) = Hom.id (C • W).toAffine := by
      have : (variableChangeIsogeny C e).comp (variableChangeIsogeny C⁻¹ e') =
          TauCeti.Isogeny.id (C • W).toAffine := by
        rw [variableChangeIsogeny_comp]
        convert variableChangeIsogeny_one
          (one_smul _ (C • W).toAffine) using 2
        exact mul_inv_cancel C
      rw [Hom.ofIsogeny_comp_ofIsogeny, this, Hom.id_def]
    have key := index_adjoin_ringEquiv
      (endConj _ _ hφ1 hφ2) (Hom.ofIsogeny (frobeniusIsogeny W.toAffine))
    rw [endConj_frobenius] at key
    unfold endIndexW
    rw [dite_eq_left hW, dite_eq_left (inferInstance : (C • W).IsElliptic)]
    exact key
  · have : ¬ (C • W).IsElliptic := fun h => hW (by simpa using (inferInstance : (C⁻¹ • (C • W)).IsElliptic))
    unfold endIndexW
    rw [dite_eq_right hW, dite_eq_right this]
private def coeffEquivW (F : Type*) : (Fin 5 → F) ≃ WeierstrassCurve F where
  toFun := weierstrassOfCoeffs
  invFun W := ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]
  left_inv a := by
    funext i; fin_cases i <;> rfl
  right_inv W := rfl
private def variableChangeEquivW (F : Type*) [Field F] : VariableChange F ≃ Fˣ × F × F × F where
  toFun C := (C.u, C.r, C.s, C.t)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv C := rfl
  right_inv x := rfl
private theorem card_variableChangeW (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Nat.card (VariableChange F) = variableChangeCard (Fintype.card F) := by
  rw [Nat.card_congr (variableChangeEquivW F)]
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Fˣ),
    Nat.card_eq_fintype_card (α := F), Fintype.card_units]
  simp only [variableChangeCard]
  ring
open scoped Classical in
theorem card_orbit_mul_card_units {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    #{a : Fin 5 → F | ∃ C : VariableChange F, C • W = weierstrassOfCoeffs a} *
        Nat.card (TauCeti.Isogeny.Hom W.toAffine W.toAffine)ˣ =
      variableChangeCard (Fintype.card F) := by
  haveI : Finite (VariableChange F) := Finite.of_equiv _ (variableChangeEquivW F).symm
  letI : Fintype (VariableChange F) := Fintype.ofFinite _
  haveI : Finite (MulAction.orbit (VariableChange F) W) :=
    (Set.finite_range (fun g : VariableChange F => g • W)).to_subtype
  letI : Fintype (MulAction.orbit (VariableChange F) W) := Fintype.ofFinite _
  have h1 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (VariableChange F) W
  simp only [← Nat.card_eq_fintype_card] at h1
  calc _ = Nat.card (MulAction.orbit (VariableChange F) W) *
        Nat.card (TauCeti.Isogeny.Hom W.toAffine W.toAffine)ˣ := by
        congr 1
        rw [← Nat.card_eq_finsetCard]
        refine Nat.card_congr ((Equiv.subtypeEquiv (coeffEquivW F) ?_))
        intro a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, MulAction.mem_orbit_iff]
        exact Iff.rfl
    _ = Nat.card (MulAction.orbit (VariableChange F) W) *
        Nat.card (MulAction.stabilizer (VariableChange F) W) := by
        congr 1
        exact (Nat.card_congr (TauCeti.Isogeny.Hom.autGroupEquivUnits W.toAffine).toEquiv).symm
    _ = _ := by rw [h1, card_variableChangeW]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Torsion.Param
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson
def zmodLift_tors {G : Type*} [AddCommGroup G] (N : ℕ) (X : G) (hX : N • X = 0) : ZMod N →+ G :=
  ZMod.lift N ⟨zmultiplesHom G X, by simpa using hX⟩
theorem zmodLift_tors_intCast {G : Type*} [AddCommGroup G] (N : ℕ) (X : G) (hX : N • X = 0)
    (k : ℤ) : zmodLift_tors N X hX (k : ZMod N) = k • X := by
  simp [zmodLift_tors, ZMod.lift_coe]
theorem exists_param_tors {R G : Type*} [CommRing R] [AddCommGroup G]
    (ρ : R →+* AddMonoid.End G) (N : ℕ) [NeZero N]
    (hcard : Nat.card {Q : G // N • Q = 0} = N ^ 2)
    (P : G) (hP : N • P = 0) (hgen : ∀ Q : G, N • Q = 0 → ∃ α : R, ρ α P = Q)
    (ω π : R) (a c s m : ℤ) (hspan : ∀ z : R, ∃ x y : ℤ, z = x + y * ω)
    (hω : ω ^ 2 = s * ω - m) (hπ : π = a + c * ω)
    (φ : G →+ G) (hφ : ∀ Q, φ Q = ρ π Q) :
    ∃ e : PVec N →+ G, Function.Injective e ∧ (∀ Q : G, N • Q = 0 → Q ∈ Set.range e) ∧
      ∀ u, φ (e u) = e (rowAct N u !![a + c * s, -(c * m); c, a]) := by
  have hωP : N • ρ ω P = 0 := by rw [← map_nsmul, hP, map_zero]
  let L1 := zmodLift_tors N (ρ ω P) hωP
  let L2 := zmodLift_tors N P hP
  let e : PVec N →+ G :=
    L1.comp (Pi.evalAddMonoidHom (fun _ : Fin 2 => ZMod N) 0) +
      L2.comp (Pi.evalAddMonoidHom (fun _ : Fin 2 => ZMod N) 1)
  have he : ∀ u, e u = L1 (u 0) + L2 (u 1) := fun u => rfl
  have hNz : ∀ z : ZMod N, N • z = 0 := fun z => by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have htors : ∀ u, N • e u = 0 := fun u => by
    rw [he, smul_add, ← map_nsmul, ← map_nsmul, hNz, hNz, map_zero, map_zero, add_zero]
  have hρint : ∀ (z : ℤ) (Q : G), ρ (z : R) Q = z • Q := fun z Q => by
    rw [map_intCast]; simp
  have hint : ∀ (x y : ℤ), e ![(y : ZMod N), (x : ZMod N)] = x • P + y • ρ ω P := fun x y => by
    rw [he]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, L1, L2, zmodLift_tors_intCast]
    rw [add_comm]
  have hρz : ∀ x y : ℤ, ρ ((x : R) + (y : R) * ω) P = x • P + y • ρ ω P := fun x y => by
    rw [map_add, map_mul]
    show ρ (x : R) P + ρ (y : R) (ρ ω P) = _
    rw [hρint, hρint]
  have hsurj : ∀ Q : G, N • Q = 0 → Q ∈ Set.range e := fun Q hQ => by
    obtain ⟨α, rfl⟩ := hgen Q hQ
    obtain ⟨x, y, rfl⟩ := hspan α
    refine ⟨![(y : ZMod N), (x : ZMod N)], ?_⟩
    rw [hint, hρz]
  have hinj : Function.Injective e := by
    let f : PVec N → {Q : G // N • Q = 0} := fun u => ⟨e u, htors u⟩
    have hf : Function.Surjective f := fun ⟨Q, hQ⟩ => by
      obtain ⟨u, hu⟩ := hsurj Q hQ
      exact ⟨u, Subtype.ext hu⟩
    have hb : Function.Bijective f := by
      refine hf.bijective_of_nat_card_le ?_
      rw [hcard, Nat.card_eq_fintype_card]
      simp [ZMod.card]
    intro u v huv
    exact hb.1 (Subtype.ext huv)
  refine ⟨e, hinj, hsurj, fun u => ?_⟩
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective (u 0)
  obtain ⟨l, hl⟩ := ZMod.intCast_surjective (u 1)
  have hu : u = ![(n : ZMod N), (l : ZMod N)] := by
    ext i; fin_cases i <;> simp [hn, hl]
  have hMu : rowAct N u !![a + c * s, -(c * m); c, a] =
      ![((l * c + n * (a + c * s) : ℤ) : ZMod N), ((l * a + n * (-(c * m))  : ℤ) : ZMod N)] := by
    ext i; fin_cases i <;>
      simp [rowAct, matN, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hu] <;> ring
  have hE : ∀ x y : ℤ, e ![(x : ZMod N), (y : ZMod N)] = x • ρ ω P + y • P := fun x y => by
    rw [he]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, L1, L2, zmodLift_tors_intCast]
  have hρz' : ∀ x y : ℤ, ρ ((x : R) * ω + (y : R)) P = x • ρ ω P + y • P := fun x y => by
    rw [map_add, map_mul]
    show ρ (x : R) (ρ ω P) + ρ (y : R) P = _
    rw [hρint, hρint]
  have h1 : φ P = (c : ℤ) • ρ ω P + a • P := by
    rw [hφ, hπ, ← hρz', add_comm]
  have h2 : φ (ρ ω P) = (a + c * s : ℤ) • ρ ω P + (-(c * m) : ℤ) • P := by
    have hπω : π * ω = ((a + c * s : ℤ) : R) * ω + ((-(c * m) : ℤ) : R) := by
      rw [hπ]; push_cast; linear_combination (c : R) * hω
    have : ρ π (ρ ω P) = ρ (π * ω) P := by rw [map_mul]; rfl
    rw [hφ, this, hπω, hρz']
  rw [hMu, hu, hE, hE, map_add, map_zsmul, map_zsmul, h1, h2]
  simp only [smul_add, smul_smul]
  rw [add_smul (l * c), add_smul (l * a)]
  abel
theorem card_fixed_tors {G : Type*} [AddCommGroup G] (N : ℕ) [NeZero N] (e : PVec N →+ G)
    (hinj : Function.Injective e) (hsurj : ∀ Q : G, N • Q = 0 → Q ∈ Set.range e)
    (φ : G →+ G) (M : Mat2) (hφ : ∀ u, φ (e u) = e (rowAct N u M)) :
    Nat.card {Q : G // addOrderOf Q = N ∧ φ Q = Q} = fixPlus N M := by
  classical
  have h1 : fixPlus N M = Nat.card {u : PVec N // addOrderOf u = N ∧ rowAct N u M = u} := by
    unfold fixPlus
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [h1]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun u => ⟨e u.1, ?_, ?_⟩) ⟨?_, ?_⟩)
  · rw [addOrderOf_injective e hinj, u.2.1]
  · rw [hφ, u.2.2]
  · intro u v h
    exact Subtype.ext (hinj (congrArg Subtype.val h))
  · rintro ⟨Q, hQ1, hQ2⟩
    have hN : N • Q = 0 := by rw [← hQ1]; exact addOrderOf_nsmul_eq_zero Q
    obtain ⟨u, rfl⟩ := hsurj Q hN
    refine ⟨⟨u, ?_, ?_⟩, rfl⟩
    · rw [← addOrderOf_injective e hinj, hQ1]
    · apply hinj; rw [← hφ]; exact hQ2
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Torsion.QuadNorm
section
section
namespace RamanujanPetersson
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [Module.Finite ℤ R]
private theorem quad_rel_tors (hrank : Module.finrank ℤ R = 2) (π : R) (t q : ℤ)
    (hπ : π ^ 2 = t * π - q) (hdisc : t ^ 2 < 4 * q) :
    ∃ (a c s m : ℤ) (ω : R), (∀ z : R, ∃ x y : ℤ, z = x + y * ω) ∧ ω ^ 2 = s * ω - m ∧
      π = a + c * ω ∧ c ≠ 0 ∧ t = 2 * a + c * s ∧ q = a ^ 2 + c * s * a + c ^ 2 * m ∧
      (Subalgebra.toSubmodule (Algebra.adjoin ℤ {π})).toAddSubgroup.index = c.natAbs := by
  obtain ⟨a, c, s, m, ω, hb, hω, hπ', hc, -, -, hidx⟩ := quad_data hrank π t q hπ hdisc
  have hcoord : coordMap ω (a ^ 2 - c ^ 2 * m, 2 * a * c + c ^ 2 * s) =
      coordMap ω (t * a - q, t * c) := by
    simp only [coordMap]
    push_cast
    have : π ^ 2 = t * π - q := hπ
    rw [hπ'] at this
    linear_combination this - (c : R) ^ 2 * hω
  have hpair := hb.1 hcoord
  simp only [Prod.mk.injEq] at hpair
  obtain ⟨e1, e2⟩ := hpair
  have ht : t = 2 * a + c * s := by
    have : c * (2 * a + c * s) = c * t := by linarith
    exact (mul_left_cancel₀ hc this).symm
  have hq : q = a ^ 2 + c * s * a + c ^ 2 * m := by
    rw [ht] at e1; nlinarith
  refine ⟨a, c, s, m, ω, fun z => ?_, hω, hπ', hc, ht, hq, hidx⟩
  obtain ⟨⟨x, y⟩, h⟩ := hb.2 z
  exact ⟨x, y, h.symm⟩
theorem quad_norm_tors (hrank : Module.finrank ℤ R = 2) (π : R) (t q : ℤ)
    (hπ : π ^ 2 = t * π - q) (hdisc : t ^ 2 < 4 * q) :
    ∃ (a s m : ℤ) (c : ℕ) (ω : R), (∀ z : R, ∃ x y : ℤ, z = x + y * ω) ∧ ω ^ 2 = s * ω - m ∧
      π = a + c * ω ∧ 0 < c ∧ (s = 0 ∨ s = -1) ∧ t = 2 * a + c * s ∧
      q = a ^ 2 + c * s * a + c ^ 2 * m ∧
      (Subalgebra.toSubmodule (Algebra.adjoin ℤ {π})).toAddSubgroup.index = c := by
  obtain ⟨a, c, s, m, ω, hspan, hω, hπ', hc, ht, hq, hidx⟩ := quad_rel_tors hrank π t q hπ hdisc
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = c.natAbs := ⟨_, rfl⟩
  have hcn : c = n ∨ c = -n := by omega
  have hcpos : 0 < n := by rw [hn]; exact Int.natAbs_pos.2 hc
  rw [← hn] at hidx
  obtain ⟨a1, s1, m1, ω1, hspan1, hω1, hπ1, ht1, hq1⟩ :
      ∃ (a1 s1 m1 : ℤ) (ω1 : R), (∀ z : R, ∃ x y : ℤ, z = x + y * ω1) ∧
        ω1 ^ 2 = s1 * ω1 - m1 ∧ π = a1 + (n : ℤ) * ω1 ∧
        t = 2 * a1 + n * s1 ∧ q = a1 ^ 2 + n * s1 * a1 + n ^ 2 * m1 := by
    rcases hcn with rfl | rfl
    · exact ⟨a, s, m, ω, hspan, hω, hπ', ht, hq⟩
    · refine ⟨a, -s, m, -ω, fun z => ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨x, y, hz⟩ := hspan z
        exact ⟨x, -y, by rw [hz]; push_cast; ring⟩
      · push_cast; linear_combination hω
      · rw [hπ']; push_cast; ring
      · rw [ht]; ring
      · rw [hq]; ring
  generalize n = c' at hcpos hidx hπ1 ht1 hq1
  clear hπ' ht hq hω hspan hc hcn hn
  set k : ℤ := (s1 + 1) / 2 with hk
  have hs2 : s1 - 2 * k = 0 ∨ s1 - 2 * k = -1 := by omega
  refine ⟨a1 + c' * k, s1 - 2 * k, m1 - s1 * k + k ^ 2, c', ω1 - k, fun z => ?_, ?_, ?_,
    hcpos, hs2, ?_, ?_, hidx⟩
  · obtain ⟨x, y, hz⟩ := hspan1 z
    exact ⟨x + y * k, y, by rw [hz]; push_cast; ring⟩
  · push_cast; linear_combination hω1
  · rw [hπ1]; push_cast; ring
  · rw [ht1]; ring
  · rw [hq1]; ring
end RamanujanPetersson
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Torsion.Main
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset WeierstrassCurve
theorem exists_generator_torsion_tors {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ}
    [Fact p.Prime] [ExpChar F p] (W : WeierstrassCurve F) [W.IsElliptic]
    (hW : W.IsOrdinary p) (N : ℕ) (hN0 : 0 < N) (hN : N.Coprime p)
    [DecidableEq (AlgebraicClosure F)] :
    ∃ P : (W.toAffine.map (algebraMap F (AlgebraicClosure F))).Point, N • P = 0 ∧
      ∀ Q : (W.toAffine.map (algebraMap F (AlgebraicClosure F))).Point, N • Q = 0 →
        ∃ α : TauCeti.Isogeny.Hom W.toAffine W.toAffine,
          (α.map (algebraMap F (AlgebraicClosure F))).pointMap P = Q := by
  obtain ⟨P, hP, hgen⟩ := exists_generator_of_prime_pow (endAct W) N hN0 (fun ℓ hℓ hℓN => by
    haveI : Fact ℓ.Prime := ⟨hℓ⟩
    have hne : ℓ ≠ p := by
      rintro rfl
      exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : ℓ.Prime)).1 hN.symm hℓN |>.elim
    exact exists_generator_prime_pow W (by rw [← Nat.card_eq_fintype_card]; exact sq_lt_four_card_of_isOrdinary W hW) ℓ hne (N.factorization ℓ))
  exact ⟨P, hP, fun Q hQ => by
    obtain ⟨r, hr⟩ := hgen Q hQ
    exact ⟨r, by rw [← endAct_apply]; exact hr⟩⟩
theorem levelPointCount_eq_fixPlus_tors (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (N : ℕ)
    [NeZero N] (hpN : ¬ p ∣ N) (W : WeierstrassCurve (GaloisField p n)) [W.IsElliptic]
    (hpt : ¬ (p : ℤ) ∣ traceFrob W) :
    levelPointCount W N = fixPlus N (ordMat (traceFrob W) (p ^ n) (endIndexW W)) := by
  classical
  haveI : ExpChar (GaloisField p n) p := ExpChar.prime Fact.out
  have hcard : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n (by omega)
  have htr : traceFrob W = W.frobeniusTrace := traceFrob_eq_frobeniusTrace _
  have hW : W.IsOrdinary p := by
    rw [WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace, ← htr]; exact hpt
  set t := traceFrob W with ht
  have hdisc : t ^ 2 < 4 * (p : ℤ) ^ n := by
    have hle : t ^ 2 ≤ 4 * (p : ℤ) ^ n := by
      have := WeierstrassCurve.frobeniusTrace_sq_le_four_mul_card (W := W)
      rw [hcard] at this; rw [htr]; exact_mod_cast this
    refine lt_of_le_of_ne hle fun h => hpt ?_
    have : (p : ℤ) ∣ t ^ 2 := by
      rw [h]; exact Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
    exact Int.Prime.dvd_pow' (p := p) Fact.out this
  have h' : TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.frobeniusIsogeny W.toAffine) *
      TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.frobeniusIsogeny W.toAffine) =
      (t : TauCeti.Isogeny.Hom W.toAffine W.toAffine) *
        TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.frobeniusIsogeny W.toAffine) -
        ((p ^ n : ℕ) : TauCeti.Isogeny.Hom W.toAffine W.toAffine) := by
    have h := TauCeti.Isogeny.ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny
      W.toAffine
    rw [TauCeti.Isogeny.Hom.mul_def]
    rw [h, ← htr, zsmul_eq_mul, nsmul_eq_mul, hcard, ← TauCeti.Isogeny.Hom.one_def, mul_one]
  let ε := TauCeti.OrdinaryEnd.ringEquiv hW
  set π0 := TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.frobeniusIsogeny W.toAffine) with hπ0
  have hπ : (ε.symm π0) ^ 2 =
      (t : TauCeti.OrdinaryEnd hW) * ε.symm π0 - (((p ^ n : ℕ) : ℤ) : TauCeti.OrdinaryEnd hW) := by
    apply ε.injective
    simp only [map_pow, map_sub, map_mul, map_intCast, RingEquiv.apply_symm_apply]
    rw [sq]; push_cast at h' ⊢; exact h'
  have hrank := TauCeti.OrdinaryEnd.finrank_eq_two hW
  obtain ⟨a, s, m, c, ω, hspan, hω, hπ', hcpos, hs, hta, hqa, hidx⟩ :=
    quad_norm_tors hrank (ε.symm π0) t ((p ^ n : ℕ) : ℤ) hπ (by push_cast; exact hdisc)
  have hf : endIndexW W = c := by
    unfold endIndexW; rw [dite_eq_left (inferInstance : W.IsElliptic)]
    have := index_adjoin_ringEquiv ε (ε.symm π0)
    rw [RingEquiv.apply_symm_apply] at this
    rw [this, hidx]
  have hM : ordMat t ((p ^ n : ℕ)) (c : ℤ) = !![a + c * s, -(c * m); c, a] := by
    have hX : (4 * ((p ^ n : ℕ) : ℤ) - t ^ 2) / (c : ℤ) ^ 2 = 4 * m - s ^ 2 := by
      have : 4 * ((p ^ n : ℕ) : ℤ) - t ^ 2 = (c : ℤ) ^ 2 * (4 * m - s ^ 2) := by
        rw [hta, hqa]; ring
      rw [this, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (by exact_mod_cast hcpos.ne'))]
    have hb0 : (4 * m - s ^ 2) % 2 = -s := by rcases hs with rfl | rfl <;> norm_num <;> omega
    have hc0 : ((4 * m - s ^ 2) + (4 * m - s ^ 2) % 2) / 4 = m := by
      rcases hs with rfl | rfl <;> norm_num <;> omega
    unfold ordMat formMat
    dsimp only
    rw [hX, hc0, hb0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · rw [hta]; rcases hs with rfl | rfl <;> omega
    · rw [hta]; rcases hs with rfl | rfl <;> omega
  rw [hf, hM]
  have hNp : N.Coprime p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hpN)
  obtain ⟨P, hP, hgen⟩ := exists_generator_torsion_tors W hW N (Nat.pos_of_ne_zero (NeZero.ne N)) hNp
  have hchar : ((N : ℕ) : AlgebraicClosure (GaloisField p n)) ≠ 0 := by
    intro h
    haveI : CharP (AlgebraicClosure (GaloisField p n)) p := charP_of_injective_algebraMap
      (algebraMap (GaloisField p n) (AlgebraicClosure (GaloisField p n))).injective p
    exact hpN ((CharP.cast_eq_zero_iff (AlgebraicClosure (GaloisField p n)) p N).1 h)
  have hcardG : Nat.card {Q : EPts W // N • Q = 0} = N ^ 2 := by
    have := (W.toAffine.map (algebraMap (GaloisField p n) (AlgebraicClosure (GaloisField p n)))).natCard_setOf_zsmul_eq_zero
      (n := (N : ℤ)) (by simpa using hchar)
    rw [show Nat.card {Q : EPts W // N • Q = 0} = Nat.card {R : EPts W | (N : ℤ) • R = 0} from
      Nat.card_congr (Equiv.subtypeEquivRight (fun x => by
        simp only [natCast_zsmul, Set.mem_ofPred_eq]))]
    rw [this, Int.natAbs_natCast]
  let ρ : TauCeti.OrdinaryEnd hW →+* AddMonoid.End (EPts W) :=
    (endAct W).comp (ε : TauCeti.OrdinaryEnd hW →+* TauCeti.Isogeny.Hom W.toAffine W.toAffine)
  have hρ : ∀ (α : TauCeti.OrdinaryEnd hW) (Q : EPts W),
      ρ α Q = ((ε α).map (algebraMap (GaloisField p n) (AlgebraicClosure (GaloisField p n)))).pointMap Q :=
    fun α Q => endAct_apply W (ε α) Q
  let φ : EPts W →+ EPts W :=
    Affine.Point.map (W' := W.toAffine) (FiniteField.frobeniusAlgHom (GaloisField p n)
      (AlgebraicClosure (GaloisField p n)))
  have hφ : ∀ Q, φ Q = ρ (ε.symm π0) Q := fun Q => by
    rw [hρ, RingEquiv.apply_symm_apply, hπ0, TauCeti.Isogeny.Hom.ofIsogeny_map,
      ← TauCeti.Isogeny.baseChangeFrobenius_def]
    exact (TauCeti.Isogeny.Hom.pointMap_ofIsogeny_baseChangeFrobenius W.toAffine Q).symm
  obtain ⟨e, he_inj, he_surj, he_int⟩ := exists_param_tors ρ N hcardG P hP
    (fun Q hQ => by
      obtain ⟨α, hα⟩ := hgen Q hQ
      exact ⟨ε.symm α, by rw [hρ, RingEquiv.apply_symm_apply]; exact hα⟩)
    ω (ε.symm π0) a c s m hspan hω (by simpa using hπ') φ hφ
  rw [← card_fixed_tors N e he_inj he_surj φ _ he_int]
  let ι : W.toAffine.Point →+ EPts W :=
    Affine.Point.baseChange (W' := W) (GaloisField p n) (AlgebraicClosure (GaloisField p n))
  have hι : Function.Injective ι := Affine.Point.map_injective _
  have hrange : ∀ Q : EPts W, φ Q = Q ↔ Q ∈ Set.range ι := fun Q =>
    Affine.Point.map_frobeniusAlgHom_eq_self_iff_mem_range_baseChange W Q
  unfold levelPointCount
  refine Nat.card_congr (Equiv.ofBijective (fun P => ⟨ι P.1, ?_, ?_⟩) ⟨?_, ?_⟩)
  · rw [addOrderOf_injective ι hι, P.2]
  · exact (hrange _).2 ⟨P.1, rfl⟩
  · intro x y h
    exact Subtype.ext (hι (congrArg Subtype.val h))
  · rintro ⟨Q, hQ1, hQ2⟩
    obtain ⟨R, hR⟩ := (hrange Q).1 hQ2
    refine ⟨⟨R, ?_⟩, Subtype.ext hR⟩
    rw [← addOrderOf_injective ι hι, hR, hQ1]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Torsion
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset WeierstrassCurve
theorem levelPointCount_eq_fixPlus (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (N : ℕ) [NeZero N]
    (hpN : ¬ p ∣ N) (W : WeierstrassCurve (GaloisField p n)) [W.IsElliptic]
    (hpt : ¬ (p : ℤ) ∣ traceFrob W) :
    levelPointCount W N = fixPlus N (ordMat (traceFrob W) (p ^ n) (endIndexW W)) := by
  exact levelPointCount_eq_fixPlus_tors p n hn N hpN W hpt
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Assembly.Decomp
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset
private lemma isElliptic_of_delta {F : Type*} [Field F] (a : Fin 5 → F)
    (h : (weierstrassOfCoeffs a).Δ ≠ 0) : (weierstrassOfCoeffs a).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr h⟩
private lemma sum_ord_regroup (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) {R : Type*}
    [CommSemiring R] (H : ℤ → ℕ → R) :
    ∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
        H (traceFrob (weierstrassOfCoeffs a)) (endIndexW (weierstrassOfCoeffs a)) =
      ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
        ∑ f ∈ Finset.Icc 1 (4 * (p : ℤ) ^ n - t ^ 2).toNat with ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2,
          H t f * (ellCount (GaloisField p n) t f : R) := by
  classical
  set S : Finset (Fin 5 → GaloisField p n) := (univ : Finset (Fin 5 → GaloisField p n)).filter
        (fun a => (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a))
    with hS
  set T : Finset (Σ _ : ℤ, ℕ) := ((Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n)).filter
      (fun t => ¬ (p : ℤ) ∣ t)).sigma
    (fun t => (Finset.Icc 1 (4 * (p : ℤ) ^ n - t ^ 2).toNat).filter
      (fun f => ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2))
    with hT
  let key : (Fin 5 → GaloisField p n) → (Σ _ : ℤ, ℕ) := fun a =>
    ⟨traceFrob (weierstrassOfCoeffs a), endIndexW (weierstrassOfCoeffs a)⟩
  have hmaps : ∀ a ∈ S, key a ∈ T := by
    intro a ha
    simp only [hS, mem_filter, mem_univ, true_and] at ha
    haveI := isElliptic_of_delta a ha.1
    obtain ⟨h1, h2, h3, -⟩ := endIndexW_spec p n hn (weierstrassOfCoeffs a) ha.2
    have habs := abs_le.mp (abs_traceFrob_le (weierstrassOfCoeffs a))
    have hc : (Fintype.card (GaloisField p n) : ℤ) = (p : ℤ) ^ n := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card p n (by omega)]; push_cast; rfl
    have hle : ((endIndexW (weierstrassOfCoeffs a) : ℕ) : ℤ) ≤
        4 * (p : ℤ) ^ n - traceFrob (weierstrassOfCoeffs a) ^ 2 := by
      have := Int.le_of_dvd h3 h2
      have h0 : (endIndexW (weierstrassOfCoeffs a) : ℤ) ≤ (endIndexW (weierstrassOfCoeffs a) : ℤ) ^ 2 := by
        nlinarith
      omega
    simp only [hT, key, mem_sigma, mem_filter, mem_Icc]
    refine ⟨⟨⟨?_, ?_⟩, ha.2⟩, ⟨?_, ?_⟩, h2⟩
    · omega
    · omega
    · exact h1
    · omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  conv_rhs => rw [Finset.sum_sigma']
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := hk
  simp only [hT, mem_sigma, mem_filter, mem_Icc] at hk'
  rw [Finset.sum_congr rfl (g := fun _ => H k.1 k.2)]
  · simp only [sum_const, nsmul_eq_mul]
    rw [mul_comm]
    congr 2
    unfold ellCount
    congr 1
    ext a
    simp only [hS, mem_filter, mem_univ, true_and, key]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      have := Sigma.mk.inj_iff.mp h2
      exact ⟨h1, this.1, by simpa using this.2⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, by rw [h2]; exact hk'.1.2⟩, ?_⟩
      ext
      · exact h2
      · simp [h3]
  · intro a ha
    simp only [mem_filter] at ha
    rw [← ha.2]
theorem sum_ord_eq_sum_ellCount (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (N : ℕ) [NeZero N]
    (hpN : ¬ p ∣ N) (g : ℤ → ℤ) :
    ∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
        g (traceFrob (weierstrassOfCoeffs a)) * (levelPointCount (weierstrassOfCoeffs a) N : ℤ) =
      ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
        ∑ f ∈ Finset.Icc 1 (4 * (p : ℤ) ^ n - t ^ 2).toNat with ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2,
          g t * (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℤ) * (ellCount (GaloisField p n) t f : ℤ) := by
  classical
  refine Eq.trans (Finset.sum_congr rfl (g := fun a => (fun t f => g t * (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℤ)) (traceFrob (weierstrassOfCoeffs a)) (endIndexW (weierstrassOfCoeffs a))) ?_) ?_
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    haveI := isElliptic_of_delta a ha.1
    simp only
    rw [levelPointCount_eq_fixPlus p n hn N hpN (weierstrassOfCoeffs a) ha.2]
  · rw [sum_ord_regroup p n hn (fun t f => g t * (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℤ))]
theorem card_ord_eq_sum_ellCount (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) :
    #{a : Fin 5 → GaloisField p n |
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)} =
      ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
        ∑ f ∈ Finset.Icc 1 (4 * (p : ℤ) ^ n - t ^ 2).toNat with ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2,
          ellCount (GaloisField p n) t f := by
  classical
  have := sum_ord_regroup p n hn (R := ℕ) (fun _ _ => 1)
  simpa using this
end RamanujanPeterssonGeneral
end
end
