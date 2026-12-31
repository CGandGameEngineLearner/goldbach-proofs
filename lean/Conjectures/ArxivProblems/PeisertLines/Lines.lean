import Mathlib
import Conjectures.ArxivProblems.PeisertLines.Projection
import Conjectures.ArxivProblems.PeisertLines.Counting
import Conjectures.ArxivProblems.PeisertLines.Folding

section Field

noncomputable section

namespace PeisertLines

open Finset Polynomial
open scoped Classical

/-- The norm-one elements of the field of size `q ^ 2`. -/
def unitsCircle (K : Type*) [Field K] [Fintype K] (q : ℕ) : Finset K :=
  nthRootsFinset (q + 1) (1 : K)

/-- Directions whose projection identifies two distinct marks. -/
def directions {K : Type*} [Field K] [Fintype K] (q : ℕ) (S : Finset K) : Finset K :=
  (unitsCircle K q).filter fun t => ¬Set.InjOn (project q t) S

variable {K : Type*} [Field K] [Fintype K] {q p : ℕ}

theorem mem_unitsCircle {t : K} : t ∈ unitsCircle K q ↔ t ^ (q + 1) = 1 :=
  mem_nthRootsFinset (Nat.succ_pos q) 1

omit [Field K] in
private lemma circle_exponent (hK : Fintype.card K = q ^ 2) :
    Fintype.card K - 1 = (q + 1) * (q - 1) := by
  rw [hK, ← Nat.sq_sub_sq, one_pow]

theorem unitsCircle_card [Fact p.Prime] [CharP K p] (hq : 2 ≤ q)
    (hp : ∃ n : ℕ, q = p ^ n) (hK : Fintype.card K = q ^ 2) :
    (unitsCircle K q).card = q + 1 := by
  obtain ⟨n, rfl⟩ := hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  rw [Nat.card_units, Nat.card_eq_fintype_card, circle_exponent hK] at hg
  have hgen := IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hg)
  have hd : 0 < p ^ n - 1 := by omega
  have hroot := hgen.pow_of_dvd hd.ne' (dvd_mul_left _ _)
  rw [Nat.mul_div_cancel _ hd] at hroot
  exact hroot.card_nthRootsFinset

private lemma pow_mem_circle (hK : Fintype.card K = q ^ 2) {z : K} (hz : z ≠ 0) :
    z ^ (q - 1) ∈ unitsCircle K q := by
  rw [mem_unitsCircle, ← pow_mul, mul_comm, ← circle_exponent hK]
  exact FiniteField.pow_card_sub_one_eq_one _ hz

variable [Fact p.Prime] [CharP K p]

omit [Fintype K] in
private lemma slope_eq_pow (hq : 2 ≤ q) (hp : ∃ n : ℕ, q = p ^ n)
    {x y : K} (hxy : x ≠ y) : (x ^ q - y ^ q) / (x - y) = (x - y) ^ (q - 1) := by
  rw [div_eq_iff (sub_ne_zero.mpr hxy), ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
  obtain ⟨n, rfl⟩ := hp
  exact (sub_pow_char_pow x y n (p := p)).symm

omit [Fintype K] in
private lemma project_eq_iff (hq : 2 ≤ q) (hp : ∃ n : ℕ, q = p ^ n)
    {x y t : K} (hxy : x ≠ y) :
    project q t x = project q t y ↔ (x - y) ^ (q - 1) = t := by
  rw [← slope_eq_pow hq hp hxy, div_eq_iff (sub_ne_zero.mpr hxy), mul_sub, project, project]
  constructor <;> intro h <;> linear_combination -h

theorem mem_directions {S : Finset K} (hq : 2 ≤ q) (hp : ∃ n : ℕ, q = p ^ n)
    (hK : Fintype.card K = q ^ 2) {t : K} :
    t ∈ directions q S ↔ ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ (x - y) ^ (q - 1) = t := by
  rw [directions, mem_filter]
  constructor
  · rintro ⟨_, h⟩
    by_contra hnone
    apply h
    intro x hx y hy heq
    by_contra hxy
    exact hnone ⟨x, hx, y, hy, hxy, (project_eq_iff hq hp hxy).mp heq⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨pow_mem_circle hK (sub_ne_zero.mpr hxy),
      fun h => hxy (h hx hy ((project_eq_iff hq hp hxy).mpr rfl))⟩

/-- Realize the projection axioms over a quadratic finite field. -/
theorem project_plane {S : Finset K} (hq : 2 ≤ q) (hp : ∃ n : ℕ, q = p ^ n)
    (hK : Fintype.card K = q ^ 2) (hS : S.card = q)
    (hbound : (directions q S).card * 2 ≤ q + 1) (hr : 2 ≤ (directions q S).card) :
    Plane q S (unitsCircle K q) (directions q S) := by
  have hchar : (q : K) = 0 := by
    have h := FiniteField.cast_card_eq_zero K
    rw [hK, Nat.cast_pow] at h
    simpa using h
  refine ⟨hq, hchar, hS, unitsCircle_card hq hp hK, fun _ ht => mem_unitsCircle.mp ht,
    filter_subset _ _, hr, hbound, ?_, ?_, ?_⟩
  · intro t ht x _
    have hu := mem_unitsCircle.mp ht
    rw [pow_succ] at hu
    have hi := eq_inv_of_mul_eq_one_left hu
    have hx : (x ^ q) ^ q = x := by
      rw [← pow_mul, ← sq, ← hK, FiniteField.pow_card]
    have hsub : (t * x - x ^ q) ^ q = (t * x) ^ q - (x ^ q) ^ q := by
      obtain ⟨n, rfl⟩ := hp
      exact sub_pow_char_pow _ _ n (p := p)
    rw [full, eval_add, eval_pow, eval_mul, eval_C, eval_X, project, hsub, mul_pow, hx,
      ← hi, mul_sub, ← mul_assoc, hu, one_mul, sub_add_sub_cancel, sub_self]
  · intro t ht
    exact mem_filter.trans (and_iff_right ht)
  · intro x _ y _ hxy
    rw [slope_eq_pow hq hp hxy]
    exact pow_mem_circle hK (sub_ne_zero.mpr hxy)

end PeisertLines

end

end Field

section Line

namespace PeisertLines

open Finset Polynomial
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] {q p : ℕ}

omit [Fintype K] in
private lemma fixed_iff (hq : 2 ≤ q) (z : K) :
    z ^ q = z ↔ z = 0 ∨ z ^ (q - 1) = 1 := by
  have h : z ^ q = z ^ (q - 1) * z := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
  rw [h]
  by_cases hz : z = 0
  · simp [hz]
  · rw [or_iff_right hz, mul_eq_right₀ hz]

private lemma fixed_card (hq : 2 ≤ q) (hK : Fintype.card K = q ^ 2) :
    (univ.filter fun z : K => z ^ q = z).card = q := by
  have hd : 0 < q - 1 := by omega
  have hc : Fintype.card K - 1 = (q - 1) * (q + 1) := by
    rw [hK, mul_comm, ← Nat.sq_sub_sq, one_pow]
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  rw [Nat.card_units, Nat.card_eq_fintype_card, hc] at hg
  have hgen := IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hg)
  have hroot := hgen.pow_of_dvd (Nat.succ_ne_zero q) (dvd_mul_left _ _)
  rw [Nat.mul_div_cancel _ (Nat.succ_pos q)] at hroot
  have h0 : 0 ∉ nthRootsFinset (q - 1) (1 : K) := by
    rw [mem_nthRootsFinset hd, zero_pow hd.ne']
    exact zero_ne_one
  have heq : (univ.filter fun z : K => z ^ q = z) =
      insert 0 (nthRootsFinset (q - 1) (1 : K)) := by
    ext z
    rw [mem_filter, and_iff_right (mem_univ _), mem_insert, mem_nthRootsFinset hd, fixed_iff hq]
  rw [heq, card_insert_of_notMem h0, hroot.card_nthRootsFinset, Nat.sub_add_cancel (by omega)]

/-- A nonconstant affine image of the fixed field has exactly `q` points. -/
theorem line_size [Fact p.Prime] [CharP K p] (hq : 2 ≤ q) (hp : ∃ n : ℕ, q = p ^ n)
    (hK : Fintype.card K = q ^ 2) (u v : K) (hv : v ≠ 0) :
    (univ.filter fun x : K => ∃ z : K, z ^ q = z ∧ x = u + v * z).card = q := by
  have heq : (univ.filter fun x : K => ∃ z : K, z ^ q = z ∧ x = u + v * z) =
      (univ.filter fun z : K => z ^ q = z).image (fun z => u + v * z) := by
    ext x
    simp [eq_comm]
  have hinj : Function.Injective fun z => u + v * z :=
    fun _ _ h => mul_left_cancel₀ hv (add_left_cancel h)
  obtain ⟨n, rfl⟩ := hp
  rw [heq, card_image_of_injective _ hinj, fixed_card hq hK]

variable [Fact p.Prime] [CharP K p]

/-- If all differences determine one direction, the marks fill an affine line. -/
theorem direction_line {S : Finset K} (hq : 2 ≤ q) (hp : ∃ n : ℕ, q = p ^ n)
    (hK : Fintype.card K = q ^ 2) (hS : S.card = q) (hr : (directions q S).card ≤ 1) :
    ∃ u v : K, v ≠ 0 ∧ ∀ x : K, x ∈ S ↔ ∃ z : K, z ^ q = z ∧ x = u + v * z := by
  obtain ⟨a, ha, u, hu, hau⟩ := one_lt_card.mp (show 1 < S.card by omega)
  let v := a - u
  have hv : v ≠ 0 := sub_ne_zero.mpr hau
  have hvd : v ^ (q - 1) ∈ directions q S :=
    (mem_directions hq hp hK).mpr ⟨a, ha, u, hu, hau, rfl⟩
  suffices hsub : S ⊆ (univ.filter fun x : K => ∃ z : K, z ^ q = z ∧ x = u + v * z) by
    have heq := eq_of_subset_of_card_le hsub ((line_size hq hp hK u v hv).trans hS.symm).le
    refine ⟨u, v, hv, fun x => ?_⟩
    rw [heq, mem_filter, and_iff_right (mem_univ _)]
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, (x - u) / v, ?_, ?_⟩
  · rw [fixed_iff hq]
    by_cases hxu : x = u
    · exact Or.inl (by simp [hxu])
    have hxd : (x - u) ^ (q - 1) ∈ directions q S :=
      (mem_directions hq hp hK).mpr ⟨x, hx, u, hu, hxu, rfl⟩
    right
    rw [div_pow, card_le_one_iff.mp hr hxd hvd, div_self (pow_ne_zero _ hv)]
  · rw [mul_div_cancel₀ _ hv, add_sub_cancel]

end PeisertLines

end Line

section UnionTransfer

namespace PeisertLines

open Finset
open scoped Classical

/-- If every subset of size `q` determines a single direction, then the full set
fills the affine line through any fixed pair of its points. -/
theorem union_transfer {K : Type*} [Field K] [Fintype K] {q p : ℕ} [Fact p.Prime] [CharP K p]
    (hq : 3 ≤ q) (hp : ∃ n : ℕ, q = p ^ n) (hK : Fintype.card K = q ^ 2)
    (S : Finset K) (hS : q ≤ S.card)
    (hdir : ∀ U ⊆ S, U.card = q → (directions q U).card ≤ 1) :
    S.card = q ∧ ∃ u v : K, v ≠ 0 ∧ ∀ x : K, x ∈ S ↔ ∃ z : K, z ^ q = z ∧ x = u + v * z := by
  have hq' : 2 ≤ q := by omega
  obtain ⟨a, ha, u, hu, hau⟩ := one_lt_card.mp (show 1 < S.card by omega)
  let v := a - u
  have hv : v ≠ 0 := sub_ne_zero.mpr hau
  let L := univ.filter fun x : K => ∃ z : K, z ^ q = z ∧ x = u + v * z
  have hsub : S ⊆ L := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, (x - u) / v, ?_,
      by rw [mul_div_cancel₀ _ hv, add_sub_cancel]⟩
    by_cases hxu : x = u
    · simp [hxu, show q ≠ 0 by omega]
    have htriple : ({a, u, x} : Finset K) ⊆ S :=
      insert_subset ha (insert_subset hu (singleton_subset_iff.mpr hx))
    obtain ⟨U, hmarks, hU, hcard⟩ :=
      exists_subsuperset_card_eq htriple (card_le_three.trans hq) hS
    have hd (y : K) (hy : y ∈ U) (hyu : y ≠ u) : (y - u) ^ (q - 1) ∈ directions q U :=
      (mem_directions hq' hp hK).mpr ⟨y, hy, u, hmarks (by simp), hyu, rfl⟩
    have he : (x - u) ^ (q - 1) = v ^ (q - 1) :=
      card_le_one_iff.mp (hdir U hU hcard) (hd x (hmarks (by simp)) hxu)
        (hd a (hmarks (by simp)) hau)
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ q), pow_succ, div_pow, he,
      div_self (pow_ne_zero _ hv), one_mul]
  have hL : L.card = q := line_size hq' hp hK u v hv
  have heq := eq_of_subset_of_card_le hsub (hL.trans_le hS)
  refine ⟨(congrArg Finset.card heq).trans hL, u, v, hv, fun x => ?_⟩
  rw [heq]
  exact mem_filter.trans (and_iff_right (mem_univ x))

end PeisertLines

end UnionTransfer

section Union

noncomputable section

namespace PeisertLines

open Finset Polynomial
open scoped Classical

variable {K : Type*} [Field K]


theorem power_label_bound (D C : Finset K) (m : ℕ) (hm : 0 < m)
    (h : ∀ t ∈ D, t ^ m ∈ C) : D.card ≤ C.card * m := by
  have ha : Set.MapsTo (fun t : K => t^m) D C := fun t ht => h t ht
  rw [card_eq_sum_card_fiberwise ha]
  calc
    _ ≤ ∑ _t ∈ C, m := by
      refine sum_le_sum fun c _ => ?_
      have hs : (D.filter fun t => t ^ m = c) ⊆ nthRootsFinset m c :=
        fun _ ht => (mem_nthRootsFinset hm _).mpr (mem_filter.mp ht).2
      apply (card_le_card hs).trans
      rw [nthRootsFinset_def]
      exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
    _ = _ := by rw [sum_const, smul_eq_mul]

theorem rigid [Fintype K] {p q d m r : ℕ} [Fact p.Prime] [CharP K p]
    (hp : ∃ n : ℕ, q = p^n) (hK : Fintype.card K = q^2) (hq : 3 ≤ q)
    (hr : 2 ≤ r) (hd : 2*r ≤ d) (hm : d*m = q+1)
    (hgap : (r-2)^2*q < (q+1+r-2*r*m)^2)
    (S C : Finset K) (hS : S.card = q) (hC : C.card ≤ r)
    (had : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (x-y)^((q-1)*m) ∈ C) :
    (directions q S).card ≤ 1 := by
  have hm0 : 0 < m := by
    by_contra! h
    rw [show m = 0 by omega, mul_zero] at hm
    omega
  have hk (t : K) (ht : t ∈ directions q S) : t^m ∈ C := by
    obtain ⟨x,hx,y,hy,hxy,rfl⟩ := (mem_directions (by omega) hp hK).mp ht
    rw [← pow_mul]
    exact had x hx y hy hxy
  have hle := (Nat.mul_le_mul_right m hd).trans_eq hm
  have hn := (power_label_bound _ _ m hm0 hk).trans (Nat.mul_le_mul_right m hC)
  have hsmall : (directions q S).card * 2 ≤ q+1 := by
    rw [mul_assoc] at hle
    omega
  by_contra! h
  have B := project_plane (by omega) hp hK hS hsmall h
  obtain ⟨F⟩ := B.frame hp
  have hu (ξ : K) (he : ξ^m = 1) : ξ^(q+1) = 1 := by
    rw [← hm, pow_mul', he, one_pow]
  have hpairs := (class_energy _ _ _ F.k hm0 (fun _ he => B.nonzero (B.sub he)) hk
    (fun ξ he => F.overlap ξ (hu ξ he))).trans (Nat.mul_le_mul_right _ hC)
  rw [F.size] at hpairs
  exact energy_gap q F.Q F.s F.k r m F.hQ F.hs F.scale hr hm0 hle F.small
    ((Nat.le_add_left _ _).trans_eq F.excess) hpairs hgap

end PeisertLines

end

end Union
