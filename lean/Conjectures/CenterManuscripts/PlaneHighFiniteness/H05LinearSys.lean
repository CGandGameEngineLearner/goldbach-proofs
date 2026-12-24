import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H02Basis
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H22TangentField

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/Divisor/LinearSystem.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open IntermediateField Module Polynomial WithZero

noncomputable section

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem LinearIndependent.transcendental_div [IsIntegrallyClosedIn k K] {ι : Type*}
    {f : ι → K} (hf : LinearIndependent k f) {i j : ι} (hij : i ≠ j) :
    Transcendental k (f i / f j) := by
  intro algebraic
  obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral algebraic.isIntegral
  have proportional : (1 : k) • f i = c • f j := by
    rw [one_smul, Algebra.smul_def, hc, div_mul_cancel₀ _ (hf.ne_zero j)]
  exact hij (hf.eq_of_smul_apply_eq_smul_apply 1 c i j one_ne_zero proportional)

structure Divisor.IsBasePointFree (D : Divisor k K) (V : Submodule k K) : Prop where

  le_sections : V ≤ D.sections

  exists_valuation_eq : ∀ P : Place k K, ∃ f ∈ V, P.1 f = exp (D P)

namespace Divisor

variable [IsFunctionField k K] {D E : Divisor k K} {V : Submodule k K}

theorem exists_isBasePointFree (hV : 0 < finrank k V) : ∃ D : Divisor k K, D.IsBasePointFree V := by

  have := finite_of_finrank_pos hV
  let b := finBasis k V
  have := Fin.pos_iff_nonempty.1 hV
  let D := Finset.univ.sup' Finset.univ_nonempty fun i ↦ -div k (b i : K)
  have least (E : Divisor k K) : V ≤ E.sections ↔ D ≤ E := by
    rw [← V.map_subtype_top, ← b.span_eq, Submodule.map_span_le]
    simp [D, mem_sections_iff_div_add_nonneg, b.ne_zero, neg_le_iff_add_nonneg']
  have le := (least D).2 le_rfl

  refine ⟨D, le, fun P ↦ by_contra fun base_point ↦ ?_⟩
  have smaller : D ≤ D - .single P 1 :=
    (least _).1 fun f hf ↦ mem_sections_sub_single (le hf) fun eq ↦ base_point ⟨f, hf, eq⟩
  simpa using smaller P

theorem IsBasePointFree.exists_forall_valuation_eq [Infinite k] (hV : D.IsBasePointFree V)
    {S : Set (Place k K)} (hS : S.Finite) : ∃ t ∈ V, t ≠ 0 ∧ ∀ P ∈ S, P.1 t = exp (D P) := by

  obtain ⟨Q⟩ : Nonempty (Place k K) := inferInstance
  have := (hS.insert Q).to_subtype
  choose g mem size using hV.exists_valuation_eq
  obtain ⟨t, large⟩ := Valuation.exists_forall_le_map (fun P : ↥(insert Q S) ↦ P.val.1)
    (fun _ ↦ V.subtype) fun P ↦ ⟨g P, mem P⟩
  have unit (P) (hP : P ∈ insert Q S) : P.1 (t : K) = exp (D P) :=
    (hV.le_sections t.2 P).antisymm ((size P).ge.trans (large ⟨P, hP⟩))
  exact ⟨t, t.2, Q.ne_zero_of_valuation_eq (unit Q (.inl rfl)), fun P hP ↦ unit P (.inr hP)⟩

open Submodule in

theorem finrank_add_finrank_le_add_ell [Infinite k] {A : Divisor k K} {U W X Y : Submodule k K}
    [FiniteDimensional k U] (hX : D.IsBasePointFree X) (hY : E.IsBasePointFree Y)
    (hV : V ≤ (D + A).sections) (hW : W ≤ (E + A).sections) (le : X * W ⊔ Y * V ≤ U) :
    finrank k V + finrank k W ≤ finrank k U + A.ell := by

  obtain ⟨s, s_mem, hs, -⟩ := hX.exists_forall_valuation_eq Set.finite_empty
  obtain ⟨t, t_mem, ht, t_unit⟩ := hY.exists_forall_valuation_eq (D.finite_setOf_valuation_ne hs)

  have sum : (k ∙ t) * V ⊔ (k ∙ s) * W ≤ U := by
    grw [← le, sup_comm]
    gcongr <;> simpa
  have inter : (k ∙ t) * V ⊓ (k ∙ s) * W ≤ (k ∙ s * t) * A.sections := by

    simp only [span_singleton_mul]
    rintro _ ⟨⟨v, hv, rfl⟩, w, hw, eq⟩
    obtain ⟨c, rfl⟩ : s ∣ v := hs.isUnit.dvd
    obtain rfl : w = t * c := by simpa [mul_left_comm t, hs] using eq
    refine ⟨c, fun P ↦ ?_, by simp [mul_assoc, mul_left_comm]⟩
    obtain unit | zero := eq_or_ne (P.1 s) (exp (D P))
    · simpa [unit] using hV hv P
    · simpa [t_unit P zero] using hW hw P
  have := finiteDimensional_of_le hV
  have := finiteDimensional_of_le hW
  grw [← finrank_span_singleton_mul ht V, ← finrank_span_singleton_mul hs W,
    ← finrank_sup_add_finrank_inf_eq, finrank_mono sum, finrank_mono inter,
    finrank_span_singleton_mul (mul_ne_zero hs ht), ell]

theorem span_sections_eq_top [PerfectField k] [IsIntegrallyClosedIn k K] {t : K}
    (ht : Transcendental k t) (hD : finrank k⟮t⟯ K + (2 * genus k K - 1) ≤ D.deg) :
    Submodule.span k⟮t⟯ (D.sections : Set K) = ⊤ := by

  have := finiteDimensional_adjoin ht
  obtain ⟨E, rfl⟩ : ∃ E, D = poles k t + E := ⟨D - poles k t, by simp⟩
  have top : E.approximable = ⊤ :=
    approximable_eq_top_of_le_deg (by simpa [deg_poles_eq_finrank] using hD)
  exact Submodule.eq_top_of_finrank_eq
    (mod_cast (finrank_span_sections ht top).trans (deg_poles_eq_finrank t))

variable [IsAlgClosed k]

theorem finrank_add_finrank_le_finrank_mul_add_one {V W : Submodule k K}
    (hV : 0 < finrank k V) (hW : 0 < finrank k W) :
    finrank k V + finrank k W ≤ finrank k ↥(V * W) + 1 := by

  have := finite_of_finrank_pos hV
  have := finite_of_finrank_pos hW
  obtain ⟨D, hD⟩ := exists_isBasePointFree hV
  obtain ⟨E, hE⟩ := exists_isBasePointFree hW
  simpa using finrank_add_finrank_le_add_ell (A := 0) (U := V * W) hD hE
    (by simp [hD.le_sections]) (by simp [hE.le_sections]) (by simp [mul_comm])

theorem isBasePointFree_sections (hD : 2 * genus k K ≤ D.deg) : D.IsBasePointFree D.sections :=
  ⟨le_rfl, fun P ↦ exists_mem_sections_valuation_eq hD P.deg_eq_one⟩

theorem IsBasePointFree.mul_sections (hV : D.IsBasePointFree V)
    (hE : 2 * genus k K - 1 ≤ E.deg - D.deg) : V * E.sections = (D + E).sections := by

  have mul_le : V * E.sections ≤ (D + E).sections :=
    Submodule.mul_le.2 fun f hf g ↦ mul_mem_sections (hV.le_sections hf)
  have := Submodule.finiteDimensional_of_le mul_le
  have pencil : E.ell + E.ell ≤ finrank k ↥(V * E.sections) + (E - D).ell :=
    finrank_add_finrank_le_add_ell hV hV (by simp) (by simp) (by simp)
  have nonneg : 0 ≤ D.deg := by
    obtain ⟨s, mem, ne, -⟩ := hV.exists_forall_valuation_eq Set.finite_empty
    exact deg_nonneg_of_mem_sections (hV.le_sections mem) ne
  have count : (D + E).ell + (E - D).ell = E.ell + E.ell := by
    zify
    iterate 3 rw [ell_eq_deg_add_one_sub_genus_of_le_deg]
    all_goals grind
  exact Submodule.eq_of_le_of_finrank_le mul_le (by grind [ell])

end Divisor

variable [IsFunctionField k K] [IsAlgClosed k] {ω : Ω[K⁄k]}

theorem Divisor.clifford (hω : ω ≠ 0) {D : Divisor k K} (hD : 0 < D.ell)
    (hspecial : 0 < (divForm ω - D).ell) : 2 * (D.ell : ℤ) ≤ D.deg + 2 := by

  have product : D.sections * (divForm ω - D).sections ≤ (divForm ω).sections :=
    Submodule.mul_le.2 fun _ hf _ hg ↦ by simpa using mul_mem_sections hf hg
  have sum_le : D.ell + (divForm ω - D).ell ≤ (divForm ω).ell + 1 :=
    (Divisor.finrank_add_finrank_le_finrank_mul_add_one hD hspecial).trans
      (Nat.succ_le_succ (Submodule.finrank_mono product))
  have difference : (D.ell : ℤ) - (divForm ω - D).ell = D.deg + 1 - genus k K := riemann_roch hω D
  grind [ell_divForm_eq_genus hω]

theorem mul_lt_finrank_pow_mul {x : K} (hx : diff k x ≠ 0) (hg : 2 ≤ genus k K) {j l : ℕ}
    {V : Submodule k K} (le : V ≤ pluricanonical k x l) (hj : j < finrank k V) (m : ℕ) :
    m * (j + min j (genus k K)) < finrank k ↥(V ^ m * pluricanonical k x (l + 2)) := by

  let C := divForm (diff k x)
  obtain ⟨M, free⟩ := Divisor.exists_isBasePointFree hj.pos
  have lower : (j + min j (genus k K) :) ≤ M.deg := by
    have lt : j < M.ell := hj.trans_le (Submodule.finrank_mono free.le_sections)
    have special := Divisor.clifford hx (D := M)
    have nonspecial := riemann_roch hx M
    omega
  have upper : M.deg ≤ (l • C).deg := Divisor.deg_mono fun P ↦ by
    obtain ⟨f, hf, size⟩ := free.exists_valuation_eq P
    simpa [C, size] using le hf P

  have pencil (D : Divisor k K) (large : 2 * genus k K - 1 ≤ D.deg - M.deg) :
      V ^ m * D.sections = (m • M + D).sections := by
    induction m generalizing D with
    | zero => simp
    | succ m ih =>
      have still_large : 2 * genus k K - 1 ≤ (M + D).deg - M.deg := by
        rw [map_add]
        omega
      rw [pow_succ, mul_assoc, free.mul_sections large, ih _ still_large, succ_nsmul, add_assoc]

  have large : 2 * genus k K - 1 ≤ ((l + 2) • C).deg - M.deg := by
    rw [add_nsmul, map_add, deg_nsmul_divForm hx 2]
    omega
  rw [pencil _ large]
  zify at lower ⊢
  calc _ < (m • M + (l + 2) • C).deg + 1 - genus k K := by
        grw [map_add, map_nsmul, nsmul_eq_mul, ← lower]
        omega
    _ ≤ (m • M + (l + 2) • C).ell := Divisor.deg_add_one_sub_genus_le_ell _

end Curve
