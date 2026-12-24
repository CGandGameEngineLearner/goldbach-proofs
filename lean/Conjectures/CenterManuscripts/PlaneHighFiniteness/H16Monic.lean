import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H17Punctured
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H14Monic
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H23Equation

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/Pointed/Monic.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open IntermediateField LaurentSeries Module Weierstrass WithZero
open scoped LaurentSeries Polynomial Polynomial.Bivariate

noncomputable section

theorem Nat.Coprime.exists_mul_eq_mul_add_one {q k : ℕ} (coprime : q.Coprime k)
    (hq : 0 < q) (hk : 0 < k) :
    ∃ i j, q * j = k * i + 1 := by
  obtain ⟨i, euler⟩ :=
    (Nat.modEq_iff_exists_eq_add (Nat.one_le_pow _ _ hq)).1 (Nat.ModEq.pow_totient coprime).symm
  exact ⟨i, _, by rw [mul_pow_sub_one (Nat.totient_pos.2 hk).ne', euler, add_comm]⟩

namespace Curve

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {j k q n : ℕ}

namespace Place

variable (x : Place K L) (t u : L)

def poleOrders : Set ℕ := {k | ∃ f ∈ x.affineRing, x.1 f = exp (k : ℤ)}

def IsTangent : Prop := x ∈ fibre K (u / t) 1

structure IsMonic (k : ℕ) (f : L) : Prop where

  ord_eq : x.ord t = 1

  regular : f ∈ x.affineRing

  leading : x ∈ fibre K (f * t ^ k) 1

theorem isMonic_iff (k : ℕ) (f : L) : x.IsMonic t k f ↔
    x.ord t = 1 ∧ f ∈ x.affineRing ∧ x ∈ fibre K (f * t ^ k) 1 :=
  ⟨fun h ↦ ⟨h.ord_eq, h.regular, h.leading⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

structure IsWeierstrassPair (y f : L) (c : Term q k → K) : Prop where

  deg_eq : x.deg = 1
  pos_fst : 0 < q
  pos_snd : 0 < k
  coprime : q.Coprime k
  isMonic_fst : x.IsMonic t q y
  isMonic_snd : x.IsMonic t k f

  isRoot : IsRoot c y f

variable {x t u} {f h y : L} {ι : L →ₐ[K] K⸨X⸩} {μ : K}

theorem zero_mem_poleOrders : 0 ∈ x.poleOrders := ⟨1, one_mem _, by simp⟩

theorem mem_poleOrders_iff : k ∈ x.poleOrders ↔ ∃ f ∈ x.affineRing, x.ord f = -k := by
  refine ⟨fun ⟨f, regular, pole⟩ ↦ ⟨f, regular, x.ord_eq_neg_of_valuation_eq_exp pole⟩,
    fun ⟨f, regular, ord_eq⟩ ↦ ?_⟩
  obtain rfl | ne := eq_or_ne f 0
  · exact (by simpa using ord_eq : k = 0) ▸ zero_mem_poleOrders
  · exact ⟨f, regular, by simp [x.valuation_eq_exp_neg_ord ne, ord_eq]⟩

theorem isTangent_refl (ht : t ≠ 0) : x.IsTangent t t := by
  simp [IsTangent, mem_fibre, ht]

namespace IsTangent

variable (tangent : x.IsTangent t u)
include tangent

theorem ne_zero : t ≠ 0 := fun zero ↦ by simp [IsTangent, mem_fibre, zero] at tangent

theorem ord_eq : x.ord u = x.ord t := x.1.ord_congr <| by
  simpa [div_eq_one_iff_eq, tangent.ne_zero] using fibre.valuation_eq_one tangent one_ne_zero

theorem symm : x.IsTangent u t := by simpa [IsTangent] using inv_mem_fibre tangent one_ne_zero

theorem smul (hμ : μ ≠ 0) : x.IsTangent (μ • t) (μ • u) := by
  simpa [IsTangent, Algebra.smul_def, mul_div_mul_left, hμ] using tangent

end IsTangent

theorem exists_smul_mem_fibre (hx : x.deg = 1) (unit : x.1 f = 1) :
    ∃ c ≠ (0 : K), x ∈ fibre K (c • f) 1 :=
  have ne := x.value_ne_zero hx unit
  ⟨(x.value f)⁻¹, inv_ne_zero ne,
    by simpa [ne] using smul_mem_fibre (x.mem_fibre_value hx unit.le) (x.value f)⁻¹⟩

theorem exists_isTangent_smul (hx : x.deg = 1) (ht : x.ord t = 1) (hu : x.ord u = 1) :
    ∃ μ ≠ (0 : K), x.IsTangent (μ • t) u := by
  obtain ⟨μ, ne, value⟩ := exists_smul_mem_fibre (f := t / u) hx
    (by simp [x.valuation_eq_exp_neg_one_of_ord_eq_one, ht, hu])
  exact ⟨μ, ne, .symm (by rwa [IsTangent, smul_div_assoc])⟩

namespace IsExpansionAlong

variable (hι : x.IsExpansionAlong t ι)
include hι

theorem startsWith_derivative : StartsWith (derivative K (ι t)) 0 1 := by
  simpa [-derivative_apply] using hι.startsWith.derivative

theorem isTangent_iff : x.IsTangent t u ↔ StartsWith (ι u) 1 1 := by
  simp [hι.startsWith_iff, IsTangent]

theorem of_isTangent (tangent : x.IsTangent t u) : x.IsExpansionAlong u ι :=
  ⟨hι.valuation_map, hι.isTangent_iff.1 tangent⟩

theorem startsWith_smul {κ} (hκ : x.IsExpansionAlong (μ • t) κ) {m : ℤ} {c : K}
    (start : StartsWith (ι f) m c) : StartsWith (κ f) m (μ⁻¹ ^ m * c) := by
  have same : f / (μ • t) ^ m = μ⁻¹ ^ m • (f / t ^ m) := by
    simp [Algebra.smul_def, mul_zpow, div_eq_mul_inv, mul_assoc, mul_comm]
  rw [hκ.startsWith_iff, same]
  exact smul_mem_fibre (hι.startsWith_iff.1 start) _

theorem rescale_comp (b : Kˣ) : x.IsExpansionAlong (b.1⁻¹ • t) ((rescale b).comp ι) := by
  refine x.isExpansionAlong_of_zero_le_orderTop ?_ fun f hf ↦ ?_
  · simpa [algHom_smul] using (hι.startsWith.rescale_unit b).smul b.1⁻¹
  · exact le_orderTop_of_coeff_eq_zero (hι.valuation_le_exp_iff_le_orderTop.1 hf)

end IsExpansionAlong

theorem valuation_mul_pow (ht : x.ord t = 1) : x.1 (f * t ^ k) = x.1 f / exp (k : ℤ) := by
  simp [x.valuation_eq_exp_neg_one_of_ord_eq_one ht, ← exp_nsmul, div_eq_mul_inv]

theorem IsExpansionAlong.isMonic_iff (hι : x.IsExpansionAlong t ι) :
    x.IsMonic t k f ↔ f ∈ x.affineRing ∧ StartsWith (ι f) (-k) 1 := by
  simp [Place.isMonic_iff, hι.startsWith_iff, hι.ord_eq]

theorem IsExpansionAlong.isMonic_of_eq_mapRingHom (hι : x.IsExpansionAlong t ι) {E : Type*}
    [Field E] {ε : E →+* K} {s : E⸨X⸩} (regular : f ∈ x.affineRing)
    (series : ι f = mapRingHom ε s) (order : s.order = -k) (leading : s.leadingCoeff = 1) :
    x.IsMonic t k f :=
  hι.isMonic_iff.2 ⟨regular, by
    simpa [series] using ((startsWith_iff_order_eq one_ne_zero).2 ⟨order, leading⟩).map ε⟩

theorem isMonic_one (ht : x.ord t = 1) : x.IsMonic t 0 1 :=
  ⟨ht, one_mem _, by simp [mem_fibre]⟩

namespace IsMonic

variable (hf : x.IsMonic t k f)
include hf

theorem mul (hh : x.IsMonic t j h) : x.IsMonic t (k + j) (f * h) :=
  ⟨hf.ord_eq, mul_mem hf.regular hh.regular,
    by simpa [pow_add, mul_mul_mul_comm] using mul_mem_fibre hf.leading hh.leading⟩

theorem pow (j : ℕ) : x.IsMonic t (k * j) (f ^ j) :=
  ⟨hf.ord_eq, pow_mem hf.regular j, by simpa [mul_pow, pow_mul] using pow_mem_fibre hf.leading j⟩

theorem smul (hμ : μ ≠ 0) : x.IsMonic (μ⁻¹ • t) k (μ ^ k • f) :=
  ⟨(x.ord_smul (inv_ne_zero hμ) t).trans hf.ord_eq, Subalgebra.smul_mem _ hf.regular _,
    by simpa [smul_pow, smul_smul, hμ] using hf.leading⟩

theorem startsWith_smul (hι : x.IsExpansionAlong (μ • t) ι) : StartsWith (ι f) (-k) (μ ^ k) := by
  simpa [hι.startsWith_iff, smul_pow] using smul_mem_fibre hf.leading (μ ^ k)

theorem of_isTangent (tangent : x.IsTangent t u) : x.IsMonic u k f :=
  ⟨tangent.ord_eq.trans hf.ord_eq, hf.regular, by
    simpa [mul_assoc, ← mul_pow, mul_div_cancel₀ u tangent.ne_zero] using
      mul_mem_fibre hf.leading (pow_mem_fibre tangent k)⟩

theorem isTangent_div (hh : x.IsMonic t (k + 1) h) : x.IsTangent t (f / h) := by
  have ne : t ≠ 0 := fun zero ↦ by simpa [zero] using hf.ord_eq
  have quotient : f / h / t = f * t ^ k * (h * t ^ (k + 1))⁻¹ := by field
  simpa [IsTangent, quotient] using
    mul_mem_fibre hf.leading (inv_mem_fibre hh.leading one_ne_zero)

theorem valuation_eq : x.1 f = exp (k : ℤ) := by
  simpa [valuation_mul_pow hf.ord_eq, div_eq_one_iff_eq, -map_mul] using
    fibre.valuation_eq_one hf.leading one_ne_zero

theorem mem_poleOrders : k ∈ x.poleOrders := ⟨f, hf.regular, hf.valuation_eq⟩

theorem one_lt_valuation (hk : 0 < k) : 1 < x.1 f := by simpa [hf.valuation_eq, ← exp_zero]

theorem ne_of_mem (hk : 0 < k) {P : Place K L} (mem : P.1 f ≤ 1) : P ≠ x :=
  fun eq ↦ (hf.one_lt_valuation hk).not_ge (eq ▸ mem)

theorem transcendental (hk : 0 < k) : Transcendental K f :=
  x.transcendental_of_ord_ne_zero (x.one_lt_valuation_iff.1 (hf.one_lt_valuation hk)).ne

theorem add (regular : h ∈ x.affineRing) (lt : x.1 h < exp (k : ℤ)) : x.IsMonic t k (f + h) :=
  have small : x.1 (h * t ^ k) < 1 := by rwa [valuation_mul_pow hf.ord_eq, div_lt_one₀ exp_pos]
  ⟨hf.ord_eq, add_mem hf.regular regular,
    by simpa [mem_fibre, add_mul, add_sub_right_comm] using x.1.map_add_lt hf.leading small⟩

theorem valuation_sub_lt (hh : x.IsMonic t k h) : x.1 (f - h) < exp (k : ℤ) := by
  rw [← div_lt_one₀ exp_pos, ← valuation_mul_pow hf.ord_eq, sub_mul]
  simpa using x.1.map_sub_lt hf.leading hh.leading

theorem isMonic_iff_sub_mem :
    x.IsMonic t k h ↔ h - f ∈ Divisor.sections (.single x (k - 1 : ℤ)) := by
  rw [x.mem_sections_single_iff, ← lt_exp_iff_le_exp_sub_one]
  exact ⟨fun hh ↦ ⟨sub_mem hh.regular hf.regular, hh.valuation_sub_lt hf⟩,
    fun ⟨regular, lt⟩ ↦ by simpa using hf.add regular lt⟩

end IsMonic

namespace IsExpansionAlong

variable [IsFunctionField K L] (hι : x.IsExpansionAlong t ι) (regular : f ∈ x.affineRing)
include hι regular

theorem exists_order_eq : ∃ j ∈ x.poleOrders, (ι f).order = -j := by

  have nonpos : x.ord f ≤ 0 := le_of_not_gt fun pos ↦ by
    simp [eq_zero_of_mem_affineRing regular (x.valuation_lt_one_of_ord_pos pos)] at pos
  obtain ⟨j, eq⟩ := Int.exists_eq_neg_ofNat nonpos
  exact ⟨j, mem_poleOrders_iff.2 ⟨f, regular, eq⟩, (hι.order_map f).trans eq⟩

theorem eq_zero_of_startsWith {m : ℤ} {c : K} (start : StartsWith (ι f) m c)
    (gap : ∀ j ∈ x.poleOrders, -(j : ℤ) ≠ m) : c = 0 := by
  obtain ⟨j, hj, eq⟩ := hι.exists_order_eq regular
  exact by_contra fun ne ↦ gap j hj (eq.symm.trans (start.order_eq ne))

theorem eq_zero_of_coeff_poleOrders (zero : ∀ j ∈ x.poleOrders, (ι f).coeff (-j) = 0) : f = 0 := by
  obtain ⟨j, hj, eq⟩ := hι.exists_order_eq regular
  rw [← map_eq_zero ι, ← HahnSeries.coeff_order_eq_zero, eq, zero j hj]

end IsExpansionAlong

theorem IsMonic.isSeparating [IsFunctionField K L] [PerfectField K] (hf : x.IsMonic t k f)
    (tame : (k : K) ≠ 0) : IsSeparating K f :=
  isSeparating_iff_diff_ne_zero.2 <| x.diff_ne_zero_of_ord_ne_zero
    (by simpa [x.ord_eq_neg_of_valuation_eq_exp hf.valuation_eq] using tame)

section Rational

variable (hx : x.deg = 1)
include hx

theorem exists_isMonic_smul (ht : x.ord t = 1) (regular : f ∈ x.affineRing)
    (pole : x.1 f = exp (k : ℤ)) :
    ∃ c ≠ (0 : K), x.IsMonic t k (c • f) := by
  obtain ⟨c, ne, value⟩ := exists_smul_mem_fibre (f := f * t ^ k) hx
    (by rw [valuation_mul_pow ht, pole, div_self exp_ne_zero])
  exact ⟨c, ne, ht, Subalgebra.smul_mem _ regular c, by rwa [smul_mul_assoc]⟩

theorem exists_isMonic (ht : x.ord t = 1) : k ∈ x.poleOrders → ∃ f, x.IsMonic t k f :=
  fun ⟨_, regular, pole⟩ ↦ (exists_isMonic_smul hx ht regular pole).elim fun _ monic ↦ ⟨_, monic.2⟩

variable [IsFunctionField K L]

open Classical in

theorem ell_single_eq_add_ite (k : ℕ) : Divisor.ell (.single x k) =
    Divisor.ell (.single x (k - 1)) + if k ∈ x.poleOrders then 1 else 0 := by

  let D : Divisor K L := .single x k
  have le : D - .single x 1 ≤ D := sub_le_self _ (by simp)
  have le_add : (D.ell : ℤ) ≤ (D - .single x 1).ell + 1 := by
    simpa [hx] using Divisor.ell_le_ell_add_deg_sub le
  have jump : (D - .single x 1).ell < D.ell ↔ k ∈ x.poleOrders := by
    grind [Divisor.ell_sub_single_lt_iff, mem_sections_single_iff, poleOrders]
  rw [Finsupp.single_sub]
  grind [Divisor.ell_mono le]

section Perfect

variable [PerfectField K]

theorem ell_single_of_le {m : ℤ} (hm : 2 * genus K L - 1 ≤ m) :
    (Divisor.ell (.single x m) : ℤ) = m + 1 - genus K L := by
  have := x.isIntegrallyClosedIn_of_deg_eq_one hx
  simpa [hx] using
    Divisor.ell_eq_deg_add_one_sub_genus_of_le_deg (D := .single x m) (by simpa [hx] using hm)

theorem mem_poleOrders_of_le (hk : 2 * genus K L ≤ k) : k ∈ x.poleOrders := by
  grind [ell_single_eq_add_ite hx k, ell_single_of_le hx]

open Finset in

theorem encard_compl_poleOrders : x.poleOrdersᶜ.encard = genus K L := by

  classical
  set g := genus K L
  have count (k : ℕ) :
      Divisor.ell (.single x (k - 1)) + #{j ∈ range k | j ∉ x.poleOrders} = k := by
    induction k with
    | zero => simpa using Divisor.ell_eq_zero_of_deg_neg (by simp [hx])
    | succ k ih =>
      rw [Nat.cast_succ, add_sub_cancel_right, ell_single_eq_add_ite hx]
      grind [card_filter, sum_range_succ]
  have ell_eq : (Divisor.ell (.single x ((2 * g : ℕ) - 1)) : ℤ) = g := by
    grind [ell_single_of_le hx]
  have gaps : x.poleOrdersᶜ = ↑{j ∈ range (2 * g) | j ∉ x.poleOrders} := by
    ext j
    grind [mem_poleOrders_of_le hx (k := j)]
  rw [gaps, Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj]
  grind [count (2 * g)]

theorem genus_eq_zero_of_one_mem_poleOrders (one : 1 ∈ x.poleOrders) : genus K L = 0 := by
  obtain ⟨τ, regular, pole⟩ := one
  have no_gap : x.poleOrders = Set.univ :=
    Set.eq_univ_of_forall fun j ↦ ⟨τ ^ j, pow_mem regular j, by simp [pole, ← exp_nsmul]⟩
  simpa [no_gap] using (encard_compl_poleOrders hx).symm

omit hx in

theorem Curve.exists_adjoin_eq_top_of_genus_eq_zero (hg : genus K L = 0) (hx : x.deg = 1) :
    ∃ t ∈ x.affineRing, x.1 t = exp 1 ∧ K⟮t⟯ = ⊤ :=
  have ⟨t, regular, pole⟩ := mem_poleOrders_of_le hx (k := 1) (by omega)
  ⟨t, regular, pole, finrank_eq_one_iff_eq_top.1 (x.finrank_adjoin_eq hx regular pole)⟩

end Perfect

namespace IsMonic

variable (hy : x.IsMonic t q y)
include hy

theorem finrank_eq : finrank K⟮y⟯ L = q := x.finrank_adjoin_eq hx hy.regular hy.valuation_eq

theorem adjoin_eq_top (hf : x.IsMonic t k f) (coprime : q.Coprime k) : K⟮y, f⟯ = ⊤ :=
  finrank_eq_one_iff_eq_top.1 <| Nat.eq_one_of_dvd_coprimes coprime
    (hy.finrank_eq hx ▸ finrank_dvd_of_le_left (adjoin.mono K _ _ (by simp)))
    (hf.finrank_eq hx ▸ finrank_dvd_of_le_left (adjoin.mono K _ _ (by simp)))

variable (hq : 0 < q) (hf : x.IsMonic t k f) (hk : 0 < k) (coprime : q.Coprime k)
include hq hf hk coprime

omit hk in

theorem exists_isMonicPlaneModel : ∃ G : K[X][Y], IsMonicPlaneModel G y f ∧ G.natDegree = q := by

  obtain ⟨G, monic, equation⟩ := exists_monic_isIrreducibleEquation (hy.transcendental hq)
    fun P finite ↦ hf.regular P (hy.ne_of_mem hq finite)
  have model : IsMonicPlaneModel G y f :=
    ⟨⟨equation, hy.adjoin_eq_top hx hf coprime⟩, monic⟩
  refine ⟨G, model, ?_⟩
  rw [← Polynomial.Bivariate.degreeOf_one_equivMvPolynomial, ← model.finrank_eq_degreeOf,
    hy.finrank_eq hx]

open Finset Polynomial in

theorem exists_isWeierstrassPair : ∃ c : Term q k → K, x.IsWeierstrassPair t y f c := by

  obtain ⟨G, model, degree⟩ := hy.exists_isMonicPlaneModel hx hq hf coprime
  let m (p : Fin q × ℕ) := f ^ (p.1 : ℕ) * y ^ p.2
  obtain ⟨d, eq⟩ : ∃ d : _ →₀ K, (d.sum fun p r ↦ r • m p) = y ^ k - f ^ q := by
    let M := Submodule.span K (.range m)

    have term (i : Fin q) (a : K[X]) : a.aeval y * f ^ (i : ℕ) ∈ M := by
      rw [aeval_eq_sum_range, sum_mul]
      exact sum_mem fun j _ ↦ by
        simpa [m, mul_comm] using M.smul_mem (a.coeff j) (Submodule.subset_span ⟨(i, j), rfl⟩)
    have relation : -f ^ q = ∑ i : Fin q, (G.coeff i).aeval y * f ^ (i : ℕ) := by
      simpa [degree, sum_range, neg_eq_iff_add_eq_zero, eval_finsetSum] using
        congr(aevalAeval y f $model.monic.as_sum).symm.trans model.aevalAeval_eq_zero
    rw [← Finsupp.mem_span_range_iff_exists_finsupp, sub_eq_add_neg, relation]
    exact add_mem (by simpa using term ⟨0, hq⟩ (X ^ k)) (sum_mem fun i _ ↦ term i _)

  let w (p : Fin q × ℕ) := p.1 * k + p.2 * q
  have distinct : w.Injective := coprime.mul_add_mul_injective
  have size {p} (hp : p ∈ d.support) : x.1 (d p • m p) = exp (w p : ℤ) := by
    simpa [x.valuation_smul (d.mem_support_iff.1 hp), m, w, mul_comm] using
      ((hf.pow p.1).mul (hy.pow p.2)).valuation_eq
  have small {p} (hp : p ∈ d.support) : p.1 * k + p.2 * q < k * q := by
    obtain ⟨r, hr, largest⟩ := d.support.exists_max_image w ⟨p, hp⟩
    have leading : x.1 (∑ s ∈ d.support, d s • m s) = x.1 (d r • m r) := by
      refine x.1.map_sum_eq_of_lt hr fun s hs ↦ ?_
      rw [mem_sdiff, notMem_singleton] at hs
      rw [size hs.1, size hr, exp_lt_exp]
      exact_mod_cast (largest s hs.1).lt_of_ne (distinct.ne hs.2)
    have lower : x.1 (y ^ k - f ^ q) < exp (k * q : ℕ).cast :=
      (mul_comm q k ▸ hy.pow k).valuation_sub_lt (hf.pow q)
    rw [← eq, Finsupp.sum, leading, size hr, exp_lt_exp] at lower
    exact (largest p hp).trans_lt (mod_cast lower)

  have mem : y ^ k - f ^ q ∈ Submodule.span K (.range fun p : Term q k ↦ m (p.1.1, p.1.2)) := by
    refine eq ▸ sum_mem fun p hp ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have lt : p.2 < k := by nlinarith [small hp]
    exact ⟨⟨(p.1, ⟨p.2, lt⟩), small hp⟩, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 mem
  exact ⟨c, hx, hq, hk, coprime, hy, hf, add_eq_of_eq_sub' hc⟩

end IsMonic

end Rational
end Place
end Curve
