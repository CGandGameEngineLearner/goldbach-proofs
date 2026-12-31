import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.KhuriMakdisi
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.Divisors
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.FiniteFields
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskSeries

-- SPDX-License-Identifier: Apache-2.0

section MergedPart0

/-!
# Stage 4 Local Height Helper: Verified Sparse `mulV` Tables

Provides verified two-step sparse multiplication tables for `Stage2.mulV d1 d2` on degrees
`(1, 3), (2, 2), (4, 2), (6, 2), (4, 4), (4, 6)`, together with the universal soundness
theorem `MulSpec.mulMod_eq_mulV` connecting pure-`Nat` modular arithmetic directly to
`Stage2.mulV` over `ZMod M` (used for fast kernel verification of Khuri-Makdisi lifts).
-/

namespace BdmtvSplitCartan13.Stage4

/-- Canonical conversion `Fin (reducedMonList d).length → R` to `Stage2.V d R`. -/
def vecOfFin (d : ℕ) {R : Type*} (v : Fin (Stage2.reducedMonList d).length → R) : Stage2.V d R :=
  fun t => v (Stage2.reducedMonEquivFin d t)

/-- Canonical conversion `Stage2.V d R` to `Fin (reducedMonList d).length → R`. -/
def finOfVec (d : ℕ) {R : Type*} (v : Stage2.V d R) : Fin (Stage2.reducedMonList d).length → R :=
  fun i => v ((Stage2.reducedMonEquivFin d).symm i)

theorem finOfVec_vecOfFin (d : ℕ) {R : Type*} (v : Fin (Stage2.reducedMonList d).length → R) :
    finOfVec d (vecOfFin d v) = v := by
  funext i; simp [finOfVec, vecOfFin]

theorem vecOfFin_finOfVec (d : ℕ) {R : Type*} (v : Stage2.V d R) :
    vecOfFin d (finOfVec d v) = v := by
  funext t; simp [finOfVec, vecOfFin]

theorem reducedMonEquivFin_symm_val (d : ℕ) (i : Fin (Stage2.reducedMonList d).length) :
    ((Stage2.reducedMonEquivFin d).symm i).1 = (Stage2.reducedMonList d).get i := by
  have h1 : (Stage2.reducedMonEquivFin d).symm i =
      (Stage2.reducedMonSubtypeList d).get (i.cast (Stage2.length_reducedMonSubtypeList d).symm) := by
    simp [Stage2.reducedMonEquivFin, List.Nodup.getEquivOfForallMemList]
  rw [h1]
  simp only [Stage2.reducedMonSubtypeList, List.get_eq_getElem, List.getElem_pmap]
  rfl

/-- Two-step sparse multiplication specification for `Stage2.mulV d1 d2`. -/
structure MulSpec where
  d1 : ℕ
  d2 : ℕ
  sumMons : List (ℕ × ℕ × ℕ)
  rawSums : List (List (ℕ × ℕ))
  redRows : List (List (ℕ × ℤ))

/-- Fast pure-`Nat` multiplication modulo `M` using a `MulSpec`. -/
def MulSpec.mulMod (spec : MulSpec) (M : ℕ) (u v : List ℕ) : List ℕ :=
  let rawVals : List ℕ := spec.rawSums.map fun pairs =>
    Nat.mod (pairs.foldl (fun acc p => acc + u.getD p.1 0 * v.getD p.2 0) 0) M
  spec.redRows.map fun row =>
    Nat.mod (row.foldl (fun acc p =>
      acc + Int.toNat (Int.emod p.2 (M : ℤ)) * rawVals.getD p.1 0) 0) M

/-- Decidable soundness checker for `MulSpec` against `Stage2.redMonCoeff`. -/
def MulSpec.checkSound (spec : MulSpec) : Bool :=
  let L1 := Stage2.reducedMonList spec.d1
  let L2 := Stage2.reducedMonList spec.d2
  let L12 := Stage2.reducedMonList (spec.d1 + spec.d2)
  let n1 := L1.length
  let n2 := L2.length
  let nS := spec.sumMons.length
  let n12 := L12.length
  (spec.rawSums.length == nS) &&
  (spec.redRows.length == n12) &&
  ((List.range nS).all fun s =>
    let sm := spec.sumMons.getD s (0, 0, 0)
    (spec.rawSums.getD s []).all fun p =>
      decide (p.1 < n1) && decide (p.2 < n2) &&
      let m1 := L1.getD p.1 (0, 0, 0)
      let m2 := L2.getD p.2 (0, 0, 0)
      decide ((m1.1 + m2.1, m1.2.1 + m2.2.1, m1.2.2 + m2.2.2) = sm)) &&
  (let flat := spec.rawSums.flatten
   (List.range n1).all fun i =>
     (List.range n2).all fun j =>
       flat.count (i, j) == 1) &&
  ((List.range n12).all fun k =>
    let outM := L12.getD k (0, 0, 0)
    let row := spec.redRows.getD k []
    (row.all fun p => decide (p.1 < nS)) &&
    ((List.range nS).all fun s =>
      let sm := spec.sumMons.getD s (0, 0, 0)
      let coef := ((row.filter fun p => p.1 == s).map Prod.snd).sum
      decide (coef = Stage2.redMonCoeff sm.1 sm.2.1 sm.2.2 outM)))

private theorem foldl_add_eq_sum {α β : Type*} [AddCommMonoid β] (f : α → β) (L : List α) (init : β) :
    L.foldl (fun acc x => acc + f x) init = init + (L.map f).sum := by
  induction L generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, add_assoc]

private theorem list_sum_map_natCast {α : Type*} {M : ℕ} (f : α → ℕ) (L : List α) :
    (((L.map f).sum : ℕ) : ZMod M) = (L.map fun x => (f x : ZMod M)).sum := by
  induction L with
  | nil => simp
  | cons a rest ih => simp [ih]

private theorem natCast_natMod (M a : ℕ) :
    ((Nat.mod a M : ℕ) : ZMod M) = (a : ZMod M) := by
  have h : M * Nat.div a M + Nat.mod a M = a := Nat.div_add_mod a M
  have h2 : ((M * Nat.div a M + Nat.mod a M : ℕ) : ZMod M) = (a : ZMod M) := by rw [h]
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add] at h2
  exact h2

private theorem natCast_intToNat_emod {M : ℕ} (hM : 0 < M) (c : ℤ) :
    ((Int.toNat (Int.emod c (M : ℤ)) : ℕ) : ZMod M) = (c : ZMod M) := by
  have hnn : 0 ≤ Int.emod c (M : ℤ) := Int.emod_nonneg c (by omega)
  have h1 : ((Int.toNat (Int.emod c (M : ℤ)) : ℕ) : ℤ) = Int.emod c (M : ℤ) := Int.toNat_of_nonneg hnn
  have h2 : ((Int.toNat (Int.emod c (M : ℤ)) : ℕ) : ZMod M) = ((Int.emod c (M : ℤ) : ℤ) : ZMod M) := by
    rw [← h1]; simp
  have h3 : ((Int.emod c (M : ℤ) : ℤ) : ZMod M) = (c : ZMod M) := by
    have hdiv : (M : ℤ) * Int.ediv c (M : ℤ) + Int.emod c (M : ℤ) = c := Int.mul_ediv_add_emod c (M : ℤ)
    have h4 : (((M : ℤ) * Int.ediv c (M : ℤ) + Int.emod c (M : ℤ) : ℤ) : ZMod M) = (c : ZMod M) := by
      rw [hdiv]
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_add] at h4
    exact h4
  exact h2.trans h3

private theorem list_sum_index_decomp {R : Type*} [CommRing R] (n : ℕ) (F : ℕ → R)
    (L : List (ℕ × ℤ)) (hL : ∀ p ∈ L, p.1 < n) :
    (L.map fun p => (p.2 : R) * F p.1).sum =
      ∑ s : Fin n, ((((L.filter fun p => p.1 == s.1).map Prod.snd).sum : ℤ) : R) * F s.1 := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    have ha : a.1 < n := hL a (by simp)
    have hr : ∀ p ∈ rest, p.1 < n := fun p hp => hL p (by simp [hp])
    rw [List.map_cons, List.sum_cons, ih hr]
    have hsplit : ∀ s : Fin n,
        ((((a :: rest).filter fun p => p.1 == s.1).map Prod.snd).sum : ℤ) =
          (if a.1 = s.1 then a.2 else 0) + (((rest.filter fun p => p.1 == s.1).map Prod.snd).sum : ℤ) := by
      intro s
      rw [List.filter_cons]
      by_cases heq : a.1 = s.1
      · simp [heq]
      · simp [heq]
    simp_rw [hsplit, Int.cast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single ⟨a.1, ha⟩]
    · simp
    · intro s _ hne
      have hne' : a.1 ≠ s.1 := fun h => hne (Fin.ext h.symm)
      simp [hne']
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim

private theorem list_mul_sum {R : Type*} [CommRing R] (c : R) (L : List R) :
    c * L.sum = (L.map (c * ·)).sum := by
  induction L with
  | nil => simp
  | cons a r ih => simp [mul_add, ih]

private theorem sum_fin_list_eq_flatten {α R : Type*} [AddCommMonoid R] (G : α → R)
    (LL : List (List α)) :
    (∑ s : Fin LL.length, ((LL.get s).map G).sum) = (LL.flatten.map G).sum := by
  induction LL with
  | nil => simp
  | cons L rest ih =>
    change (∑ s : Fin (rest.length + 1), (((L :: rest).get s).map G).sum) = _
    rw [Fin.sum_univ_succ, List.flatten_cons, List.map_append, List.sum_append]
    exact congrArg (((L.map G).sum) + ·) ih

private theorem list_sum_of_count_one {R : Type*} [AddCommMonoid R] (n1 n2 : ℕ)
    (G : ℕ × ℕ → R) (L : List (ℕ × ℕ))
    (hbd : ∀ p ∈ L, p.1 < n1 ∧ p.2 < n2)
    (hcnt : ∀ (i : Fin n1) (j : Fin n2), L.count (i.1, j.1) = 1) :
    (L.map G).sum = ∑ i : Fin n1, ∑ j : Fin n2, G (i.1, j.1) := by
  have hnodup : L.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro p
    by_cases hp : p ∈ L
    · rcases hbd p hp with ⟨h1, h2⟩
      rw [hcnt ⟨p.1, h1⟩ ⟨p.2, h2⟩]
    · rw [List.count_eq_zero.mpr hp]; omega
  rw [← List.sum_toFinset G hnodup]
  let e : Fin n1 × Fin n2 ↪ ℕ × ℕ :=
    ⟨fun p => (p.1.1, p.2.1), fun a b h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)⟩
  have hset : L.toFinset = (Finset.univ : Finset (Fin n1 × Fin n2)).map e := by
    ext p
    simp only [List.mem_toFinset, Finset.mem_map, Finset.mem_univ, true_and, e]
    constructor
    · intro hp
      rcases hbd p hp with ⟨h1, h2⟩
      exact ⟨(⟨p.1, h1⟩, ⟨p.2, h2⟩), rfl⟩
    · rintro ⟨⟨i, j⟩, rfl⟩
      have hc := hcnt i j
      exact List.count_pos_iff.mp (by change 0 < List.count (i.1, j.1) L; rw [hc]; decide)
  rw [hset, Finset.sum_map, Fintype.sum_prod_type]
  rfl

/-- **Universal Soundness of `MulSpec.mulMod`**: whenever `spec.checkSound = true`,
pure-`Nat` modular multiplication `spec.mulMod M u v` matches `Stage2.mulV` over `ZMod M`! -/
theorem MulSpec.mulMod_eq_mulV (spec : MulSpec) (hs : spec.checkSound = true)
    {M : ℕ} (hM : 0 < M) (u v : List ℕ)
    (k : Fin (Stage2.reducedMonList (spec.d1 + spec.d2)).length) :
    ((spec.mulMod M u v).getD k.1 0 : ZMod M) =
      finOfVec (spec.d1 + spec.d2)
        (Stage2.mulV spec.d1 spec.d2
          (vecOfFin spec.d1 fun i => (u.getD i.1 0 : ZMod M))
          (vecOfFin spec.d2 fun j => (v.getD j.1 0 : ZMod M))) k := by
  unfold MulSpec.checkSound at hs
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hs
  rcases hs with ⟨⟨⟨⟨hlen_raw, hlen_red⟩, hraw_ok⟩, hflat_cnt⟩, hred_ok⟩
  let L1 := Stage2.reducedMonList spec.d1
  let L2 := Stage2.reducedMonList spec.d2
  let L12 := Stage2.reducedMonList (spec.d1 + spec.d2)
  let nS := spec.sumMons.length
  unfold MulSpec.mulMod
  let rawVals : List ℕ := spec.rawSums.map fun pairs =>
    Nat.mod (pairs.foldl (fun acc p => acc + u.getD p.1 0 * v.getD p.2 0) 0) M
  have hk_red : k.1 < spec.redRows.length := by rw [hlen_red]; exact k.2
  have hgetD_k :
      (spec.redRows.map fun row =>
        Nat.mod (row.foldl (fun acc p =>
          acc + Int.toNat (Int.emod p.2 (M : ℤ)) * rawVals.getD p.1 0) 0) M).getD k.1 0 =
      Nat.mod ((spec.redRows.getD k.1 []).foldl (fun acc p =>
        acc + Int.toNat (Int.emod p.2 (M : ℤ)) * rawVals.getD p.1 0) 0) M := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk_red]
    simp only [Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk_red]
  change ((spec.redRows.map fun row =>
        Nat.mod (row.foldl (fun acc p =>
          acc + Int.toNat (Int.emod p.2 (M : ℤ)) * rawVals.getD p.1 0) 0) M).getD k.1 0 : ZMod M) = _
  rw [hgetD_k, natCast_natMod, foldl_add_eq_sum, zero_add, list_sum_map_natCast]
  have hraw_val : ∀ (s : ℕ), s < nS →
      (rawVals.getD s 0 : ZMod M) =
        ((spec.rawSums.getD s []).map fun p => (u.getD p.1 0 : ZMod M) * (v.getD p.2 0 : ZMod M)).sum := by
    intro s hs'
    have hs_raw : s < spec.rawSums.length := by rw [hlen_raw]; exact hs'
    have hg : rawVals.getD s 0 =
        Nat.mod ((spec.rawSums.getD s []).foldl (fun acc p => acc + u.getD p.1 0 * v.getD p.2 0) 0) M := by
      simp only [rawVals, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hs_raw, Option.map_some, Option.getD_some]
    rw [hg, natCast_natMod, foldl_add_eq_sum, zero_add, list_sum_map_natCast]
    congr 1; apply List.map_congr_left; intro p _; simp
  rcases hred_ok k.1 k.2 with ⟨hrow_bd, hrow_coef⟩
  have hrow_map : ((spec.redRows.getD k.1 []).map fun p =>
      ((Int.toNat (Int.emod p.2 (M : ℤ)) * rawVals.getD p.1 0 : ℕ) : ZMod M)) =
      ((spec.redRows.getD k.1 []).map fun p =>
        (p.2 : ZMod M) *
          ((spec.rawSums.getD p.1 []).map fun q => (u.getD q.1 0 : ZMod M) * (v.getD q.2 0 : ZMod M)).sum) := by
    apply List.map_congr_left
    intro p hp
    rw [Nat.cast_mul, natCast_intToNat_emod hM p.2, hraw_val p.1 (hrow_bd p hp)]
  rw [hrow_map]
  rw [list_sum_index_decomp nS
    (fun s => ((spec.rawSums.getD s []).map fun q => (u.getD q.1 0 : ZMod M) * (v.getD q.2 0 : ZMod M)).sum)
    (spec.redRows.getD k.1 []) hrow_bd]
  have houtM : L12.getD k.1 (0, 0, 0) = ((Stage2.reducedMonEquivFin (spec.d1 + spec.d2)).symm k).1 := by
    rw [reducedMonEquivFin_symm_val]
    simp only [L12, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.2, Option.getD_some,
      List.get_eq_getElem]
  have hstep1 : ∀ s : Fin nS,
      (((((spec.redRows.getD k.1 []).filter fun p => p.1 == s.1).map Prod.snd).sum : ℤ) : ZMod M) *
        ((spec.rawSums.getD s.1 []).map fun q => (u.getD q.1 0 : ZMod M) * (v.getD q.2 0 : ZMod M)).sum =
      ((spec.rawSums.get (s.cast hlen_raw.symm)).map fun q =>
        (u.getD q.1 0 : ZMod M) * (v.getD q.2 0 : ZMod M) *
          (Stage2.redMonCoeff
            ((L1.getD q.1 (0, 0, 0)).1 + (L2.getD q.2 (0, 0, 0)).1)
            ((L1.getD q.1 (0, 0, 0)).2.1 + (L2.getD q.2 (0, 0, 0)).2.1)
            ((L1.getD q.1 (0, 0, 0)).2.2 + (L2.getD q.2 (0, 0, 0)).2.2)
            (((Stage2.reducedMonEquivFin (spec.d1 + spec.d2)).symm k).1) : ZMod M)).sum := by
    intro s
    rw [hrow_coef s.1 s.2, houtM]
    have hget : spec.rawSums.getD s.1 [] = spec.rawSums.get (s.cast hlen_raw.symm) := by
      have hs_raw : s.1 < spec.rawSums.length := hlen_raw ▸ s.2
      simp [List.getD_eq_getElem?_getD, hs_raw, List.get_eq_getElem]
    rw [hget, list_mul_sum]
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro q hq
    have hq' : q ∈ spec.rawSums.getD s.1 [] := by rw [hget]; exact hq
    have hsm := (hraw_ok s.1 s.2 q hq').2
    rw [Function.comp_apply, mul_comm, ← hsm]
  simp_rw [hstep1]
  have hsum_cast : (∑ s : Fin nS, ((spec.rawSums.get (s.cast hlen_raw.symm)).map fun q =>
      (u.getD q.1 0 : ZMod M) * (v.getD q.2 0 : ZMod M) *
        (Stage2.redMonCoeff
          ((L1.getD q.1 (0, 0, 0)).1 + (L2.getD q.2 (0, 0, 0)).1)
          ((L1.getD q.1 (0, 0, 0)).2.1 + (L2.getD q.2 (0, 0, 0)).2.1)
          ((L1.getD q.1 (0, 0, 0)).2.2 + (L2.getD q.2 (0, 0, 0)).2.2)
          (((Stage2.reducedMonEquivFin (spec.d1 + spec.d2)).symm k).1) : ZMod M)).sum) =
      ∑ s : Fin spec.rawSums.length, ((spec.rawSums.get s).map fun q =>
        (u.getD q.1 0 : ZMod M) * (v.getD q.2 0 : ZMod M) *
          (Stage2.redMonCoeff
            ((L1.getD q.1 (0, 0, 0)).1 + (L2.getD q.2 (0, 0, 0)).1)
            ((L1.getD q.1 (0, 0, 0)).2.1 + (L2.getD q.2 (0, 0, 0)).2.1)
            ((L1.getD q.1 (0, 0, 0)).2.2 + (L2.getD q.2 (0, 0, 0)).2.2)
            (((Stage2.reducedMonEquivFin (spec.d1 + spec.d2)).symm k).1) : ZMod M)).sum :=
    Fintype.sum_equiv (finCongr hlen_raw.symm) _ _ (fun _ => rfl)
  rw [hsum_cast, sum_fin_list_eq_flatten]
  have hflat_bd : ∀ q ∈ spec.rawSums.flatten, q.1 < L1.length ∧ q.2 < L2.length := by
    intro q hq
    rcases List.mem_flatten.mp hq with ⟨L, hL, hqL⟩
    rcases List.mem_iff_getElem.mp hL with ⟨s, hs_lt, rfl⟩
    have hs' : s < nS := by change s < spec.sumMons.length; rw [← hlen_raw]; exact hs_lt
    have hq' : q ∈ spec.rawSums.getD s [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs_lt, hqL]
    exact (hraw_ok s hs' q hq').1
  rw [list_sum_of_count_one L1.length L2.length _ spec.rawSums.flatten hflat_bd
    (fun i j => hflat_cnt i.1 i.2 j.1 j.2)]
  unfold finOfVec Stage2.mulV
  simp only [LinearMap.mk₂_apply]
  exact Fintype.sum_equiv (Stage2.reducedMonEquivFin spec.d1).symm _ _ fun i =>
    Fintype.sum_equiv (Stage2.reducedMonEquivFin spec.d2).symm _ _ fun j => by
      simp only [vecOfFin, Equiv.apply_symm_apply, reducedMonEquivFin_symm_val]
      have h1 : L1.getD i.1 (0, 0, 0) = L1.get i := by
        simp [L1, List.getD_eq_getElem?_getD, List.get_eq_getElem]
      have h2 : L2.getD j.1 (0, 0, 0) = L2.get j := by
        simp [L2, List.getD_eq_getElem?_getD, List.get_eq_getElem]
      rw [h1, h2]


def mulSpec13 : MulSpec where
  d1 := 1
  d2 := 3
  sumMons := [
  (4, 0, 0), (3, 1, 0), (3, 0, 1), (2, 2, 0), (2, 1, 1), (2, 0, 2), (1, 3, 0), (1, 2, 1),
  (1, 1, 2), (1, 0, 3), (0, 4, 0), (0, 3, 1), (0, 2, 2), (0, 1, 3), (0, 0, 4)
]
  rawSums := [
  [(0, 0)], [(0, 1), (1, 0)], [(0, 2), (2, 0)], [(0, 3), (1, 1)], [(0, 4), (1, 2), (2, 1)],
  [(0, 5), (2, 2)], [(0, 6), (1, 3)], [(0, 7), (1, 4), (2, 3)], [(0, 8), (1, 5), (2, 4)],
  [(0, 9), (2, 5)], [(1, 6)], [(1, 7), (2, 6)], [(1, 8), (2, 7)], [(1, 9), (2, 8)], [(2, 9)]
]
  redRows := [
  [(0, 1)], [(1, 1)], [(2, 1), (3, 1)], [(4, 1)], [(2, 3), (5, 1)], [(2, -1), (6, 1)],
  [(7, 1)], [(2, -2), (8, 1)], [(2, -1), (9, 1)], [(10, 1)], [(11, 1)], [(2, -1), (12, 1)],
  [(2, 3), (13, 1)], [(2, -1), (14, 1)]
]

theorem mulSpec13_sound : mulSpec13.checkSound = true := by decide +kernel

def mulSpec22 : MulSpec where
  d1 := 2
  d2 := 2
  sumMons := [
  (4, 0, 0), (3, 1, 0), (3, 0, 1), (2, 2, 0), (2, 1, 1), (2, 0, 2), (1, 3, 0), (1, 2, 1),
  (1, 1, 2), (1, 0, 3), (0, 4, 0), (0, 3, 1), (0, 2, 2), (0, 1, 3), (0, 0, 4)
]
  rawSums := [
  [(0, 0)], [(0, 1), (1, 0)], [(0, 2), (2, 0)], [(0, 3), (1, 1), (3, 0)],
  [(0, 4), (1, 2), (2, 1), (4, 0)], [(0, 5), (2, 2), (5, 0)], [(1, 3), (3, 1)],
  [(1, 4), (2, 3), (3, 2), (4, 1)], [(1, 5), (2, 4), (4, 2), (5, 1)], [(2, 5), (5, 2)],
  [(3, 3)], [(3, 4), (4, 3)], [(3, 5), (4, 4), (5, 3)], [(4, 5), (5, 4)], [(5, 5)]
]
  redRows := [
  [(0, 1)], [(1, 1)], [(2, 1), (3, 1)], [(4, 1)], [(2, 3), (5, 1)], [(2, -1), (6, 1)],
  [(7, 1)], [(2, -2), (8, 1)], [(2, -1), (9, 1)], [(10, 1)], [(11, 1)], [(2, -1), (12, 1)],
  [(2, 3), (13, 1)], [(2, -1), (14, 1)]
]

theorem mulSpec22_sound : mulSpec22.checkSound = true := by decide +kernel

def mulSpec42 : MulSpec where
  d1 := 4
  d2 := 2
  sumMons := [
  (6, 0, 0), (5, 1, 0), (5, 0, 1), (4, 2, 0), (4, 1, 1), (4, 0, 2), (3, 3, 0), (3, 2, 1),
  (3, 1, 2), (3, 0, 3), (2, 4, 0), (2, 3, 1), (2, 2, 2), (2, 1, 3), (2, 0, 4), (1, 5, 0),
  (1, 4, 1), (1, 3, 2), (1, 2, 3), (1, 1, 4), (1, 0, 5), (0, 6, 0), (0, 5, 1), (0, 4, 2),
  (0, 3, 3), (0, 2, 4), (0, 1, 5), (0, 0, 6)
]
  rawSums := [
  [(0, 0)], [(0, 1), (1, 0)], [(0, 2)], [(0, 3), (1, 1), (2, 0)], [(0, 4), (1, 2), (3, 0)],
  [(0, 5), (4, 0)], [(1, 3), (2, 1), (5, 0)], [(1, 4), (2, 2), (3, 1), (6, 0)],
  [(1, 5), (3, 2), (4, 1), (7, 0)], [(4, 2), (8, 0)], [(2, 3), (5, 1), (9, 0)],
  [(2, 4), (3, 3), (5, 2), (6, 1), (10, 0)],
  [(2, 5), (3, 4), (4, 3), (6, 2), (7, 1), (11, 0)],
  [(3, 5), (4, 4), (7, 2), (8, 1), (12, 0)], [(4, 5), (8, 2), (13, 0)], [(5, 3), (9, 1)],
  [(5, 4), (6, 3), (9, 2), (10, 1)], [(5, 5), (6, 4), (7, 3), (10, 2), (11, 1)],
  [(6, 5), (7, 4), (8, 3), (11, 2), (12, 1)], [(7, 5), (8, 4), (12, 2), (13, 1)],
  [(8, 5), (13, 2)], [(9, 3)], [(9, 4), (10, 3)], [(9, 5), (10, 4), (11, 3)],
  [(10, 5), (11, 4), (12, 3)], [(11, 5), (12, 4), (13, 3)], [(12, 5), (13, 4)], [(13, 5)]
]
  redRows := [
  [(0, 1)], [(1, 1)], [(2, 1), (3, 1)], [(2, -1), (4, 1), (6, 1)],
  [(2, 3), (4, -1), (5, 1), (7, 1), (10, 1)], [(2, -5), (4, 3), (5, -1), (8, 1), (11, 1)],
  [(2, 16), (4, -2), (5, 6), (7, 3), (9, 1), (12, 1)],
  [(2, -9), (4, 8), (5, -2), (8, 3), (13, 1)], [(2, 20), (5, 8), (9, 3), (14, 1)],
  [(2, -3), (5, -1), (7, -1), (15, 1)], [(2, 2), (4, -3), (8, -1), (16, 1)],
  [(2, -14), (4, -1), (5, -5), (7, -2), (9, -1), (17, 1)],
  [(2, -2), (4, -3), (5, -2), (7, -1), (8, -2), (18, 1)],
  [(2, -5), (4, -4), (5, -3), (8, -1), (9, -2), (19, 1)],
  [(2, -11), (5, -4), (9, -1), (20, 1)], [(21, 1)], [(22, 1)],
  [(2, -3), (5, -1), (7, -1), (23, 1)], [(2, 11), (4, -3), (5, 3), (7, 3), (8, -1), (24, 1)],
  [(2, -17), (4, 9), (5, -4), (7, -1), (8, 3), (9, -1), (25, 1)],
  [(2, 26), (4, -3), (5, 9), (8, -1), (9, 3), (26, 1)], [(2, -8), (5, -3), (9, -1), (27, 1)]
]

theorem mulSpec42_sound : mulSpec42.checkSound = true := by decide +kernel

def mulSpec62 : MulSpec where
  d1 := 6
  d2 := 2
  sumMons := [
  (8, 0, 0), (7, 1, 0), (7, 0, 1), (6, 2, 0), (6, 1, 1), (6, 0, 2), (5, 3, 0), (5, 2, 1),
  (5, 1, 2), (4, 4, 0), (4, 3, 1), (4, 2, 2), (4, 1, 3), (4, 0, 4), (3, 5, 0), (3, 4, 1),
  (3, 3, 2), (3, 2, 3), (3, 1, 4), (3, 0, 5), (2, 6, 0), (2, 5, 1), (2, 4, 2), (2, 3, 3),
  (2, 2, 4), (2, 1, 5), (2, 0, 6), (1, 7, 0), (1, 6, 1), (1, 5, 2), (1, 4, 3), (1, 3, 4),
  (1, 2, 5), (1, 1, 6), (1, 0, 7), (0, 8, 0), (0, 7, 1), (0, 6, 2), (0, 5, 3), (0, 4, 4),
  (0, 3, 5), (0, 2, 6), (0, 1, 7), (0, 0, 8)
]
  rawSums := [
  [(0, 0)], [(0, 1), (1, 0)], [(0, 2)], [(0, 3), (1, 1), (2, 0)], [(0, 4), (1, 2)], [(0, 5)],
  [(1, 3), (2, 1), (3, 0)], [(1, 4), (2, 2)], [(1, 5)], [(2, 3), (3, 1), (4, 0)],
  [(2, 4), (3, 2), (5, 0)], [(2, 5), (6, 0)], [(7, 0)], [(8, 0)], [(3, 3), (4, 1), (9, 0)],
  [(3, 4), (4, 2), (5, 1), (10, 0)], [(3, 5), (5, 2), (6, 1), (11, 0)],
  [(6, 2), (7, 1), (12, 0)], [(7, 2), (8, 1), (13, 0)], [(8, 2), (14, 0)],
  [(4, 3), (9, 1), (15, 0)], [(4, 4), (5, 3), (9, 2), (10, 1), (16, 0)],
  [(4, 5), (5, 4), (6, 3), (10, 2), (11, 1), (17, 0)],
  [(5, 5), (6, 4), (7, 3), (11, 2), (12, 1), (18, 0)],
  [(6, 5), (7, 4), (8, 3), (12, 2), (13, 1), (19, 0)],
  [(7, 5), (8, 4), (13, 2), (14, 1), (20, 0)], [(8, 5), (14, 2), (21, 0)], [(9, 3), (15, 1)],
  [(9, 4), (10, 3), (15, 2), (16, 1)], [(9, 5), (10, 4), (11, 3), (16, 2), (17, 1)],
  [(10, 5), (11, 4), (12, 3), (17, 2), (18, 1)],
  [(11, 5), (12, 4), (13, 3), (18, 2), (19, 1)],
  [(12, 5), (13, 4), (14, 3), (19, 2), (20, 1)], [(13, 5), (14, 4), (20, 2), (21, 1)],
  [(14, 5), (21, 2)], [(15, 3)], [(15, 4), (16, 3)], [(15, 5), (16, 4), (17, 3)],
  [(16, 5), (17, 4), (18, 3)], [(17, 5), (18, 4), (19, 3)], [(18, 5), (19, 4), (20, 3)],
  [(19, 5), (20, 4), (21, 3)], [(20, 5), (21, 4)], [(21, 5)]
]
  redRows := [
  [(0, 1)], [(1, 1)], [(2, 1), (3, 1)], [(2, -1), (4, 1), (6, 1)],
  [(2, 3), (4, -1), (5, 1), (7, 1), (9, 1)],
  [(2, -8), (4, 3), (5, -2), (7, -1), (8, 1), (10, 1), (14, 1)],
  [(2, 23), (4, -8), (5, 7), (7, 3), (8, -2), (10, -1), (11, 1), (15, 1), (20, 1)],
  [(2, -54), (4, 18), (5, -16), (7, -5), (8, 6), (10, 3), (11, -1), (12, 1), (16, 1), (21, 1)],
  [(2, 136), (4, -38), (5, 45), (7, 16), (8, -10), (10, -2), (11, 6), (12, -1), (13, 1), (15, 3), (17, 1), (22, 1)],
  [(2, -182), (4, 66), (5, -55), (7, -9), (8, 24), (10, 8), (11, -2), (12, 6), (13, -1), (16, 3), (18, 1), (23, 1)],
  [(2, 232), (4, -32), (5, 86), (7, 20), (8, -9), (11, 8), (12, -2), (13, 6), (17, 3), (19, 1), (24, 1)],
  [(2, -101), (4, 49), (5, -32), (8, 20), (12, 8), (13, -2), (18, 3), (25, 1)],
  [(2, 119), (5, 49), (13, 8), (19, 3), (26, 1)],
  [(2, -18), (4, 5), (5, -6), (7, -3), (8, 1), (11, -1), (15, -1), (27, 1)],
  [(2, 38), (4, -16), (5, 10), (7, 2), (8, -6), (10, -3), (12, -1), (16, -1), (28, 1)],
  [(2, -97), (4, 16), (5, -35), (7, -14), (8, 3), (10, -1), (11, -5), (13, -1), (15, -2), (17, -1), (29, 1)],
  [(2, 59), (4, -36), (5, 14), (7, -2), (8, -16), (10, -3), (11, -2), (12, -5), (15, -1), (16, -2), (18, -1), (30, 1)],
  [(2, -81), (4, -15), (5, -37), (7, -5), (8, -6), (10, -4), (11, -3), (12, -2), (13, -5), (16, -1), (17, -2), (19, -1), (31, 1)],
  [(2, -65), (4, -5), (5, -26), (7, -11), (8, -5), (11, -4), (12, -3), (13, -2), (17, -1), (18, -2), (32, 1)],
  [(2, 3), (4, -28), (5, -5), (8, -11), (12, -4), (13, -3), (18, -1), (19, -2), (33, 1)],
  [(2, -69), (5, -28), (13, -4), (19, -1), (34, 1)], [(35, 1)], [(36, 1)],
  [(2, -18), (4, 5), (5, -6), (7, -3), (8, 1), (11, -1), (15, -1), (37, 1)],
  [(2, 92), (4, -31), (5, 28), (7, 11), (8, -9), (10, -3), (11, 3), (12, -1), (15, 3), (16, -1), (38, 1)],
  [(2, -198), (4, 62), (5, -60), (7, -17), (8, 21), (10, 9), (11, -4), (12, 3), (13, -1), (15, -1), (16, 3), (17, -1), (39, 1)],
  [(2, 268), (4, -63), (5, 91), (7, 26), (8, -20), (10, -3), (11, 9), (12, -4), (13, 3), (16, -1), (17, 3), (18, -1), (40, 1)],
  [(2, -211), (4, 69), (5, -71), (7, -8), (8, 26), (11, -3), (12, 9), (13, -4), (17, -1), (18, 3), (19, -1), (41, 1)],
  [(2, 179), (4, -20), (5, 69), (8, -8), (12, -3), (13, 9), (18, -1), (19, 3), (42, 1)],
  [(2, -49), (5, -20), (13, -3), (19, -1), (43, 1)]
]

theorem mulSpec62_sound : mulSpec62.checkSound = true := by decide +kernel

def mulSpec44 : MulSpec where
  d1 := 4
  d2 := 4
  sumMons := [
  (8, 0, 0), (7, 1, 0), (6, 2, 0), (6, 1, 1), (6, 0, 2), (5, 3, 0), (5, 2, 1), (5, 1, 2),
  (5, 0, 3), (4, 4, 0), (4, 3, 1), (4, 2, 2), (4, 1, 3), (4, 0, 4), (3, 5, 0), (3, 4, 1),
  (3, 3, 2), (3, 2, 3), (3, 1, 4), (3, 0, 5), (2, 6, 0), (2, 5, 1), (2, 4, 2), (2, 3, 3),
  (2, 2, 4), (2, 1, 5), (2, 0, 6), (1, 7, 0), (1, 6, 1), (1, 5, 2), (1, 4, 3), (1, 3, 4),
  (1, 2, 5), (1, 1, 6), (1, 0, 7), (0, 8, 0), (0, 7, 1), (0, 6, 2), (0, 5, 3), (0, 4, 4),
  (0, 3, 5), (0, 2, 6), (0, 1, 7), (0, 0, 8)
]
  rawSums := [
  [(0, 0)], [(0, 1), (1, 0)], [(0, 2), (1, 1), (2, 0)], [(0, 3), (3, 0)], [(0, 4), (4, 0)],
  [(0, 5), (1, 2), (2, 1), (5, 0)], [(0, 6), (1, 3), (3, 1), (6, 0)],
  [(0, 7), (1, 4), (4, 1), (7, 0)], [(0, 8), (8, 0)],
  [(0, 9), (1, 5), (2, 2), (5, 1), (9, 0)],
  [(0, 10), (1, 6), (2, 3), (3, 2), (6, 1), (10, 0)],
  [(0, 11), (1, 7), (2, 4), (3, 3), (4, 2), (7, 1), (11, 0)],
  [(0, 12), (1, 8), (3, 4), (4, 3), (8, 1), (12, 0)], [(0, 13), (4, 4), (13, 0)],
  [(1, 9), (2, 5), (5, 2), (9, 1)], [(1, 10), (2, 6), (3, 5), (5, 3), (6, 2), (10, 1)],
  [(1, 11), (2, 7), (3, 6), (4, 5), (5, 4), (6, 3), (7, 2), (11, 1)],
  [(1, 12), (2, 8), (3, 7), (4, 6), (6, 4), (7, 3), (8, 2), (12, 1)],
  [(1, 13), (3, 8), (4, 7), (7, 4), (8, 3), (13, 1)], [(4, 8), (8, 4)],
  [(2, 9), (5, 5), (9, 2)], [(2, 10), (3, 9), (5, 6), (6, 5), (9, 3), (10, 2)],
  [(2, 11), (3, 10), (4, 9), (5, 7), (6, 6), (7, 5), (9, 4), (10, 3), (11, 2)],
  [(2, 12), (3, 11), (4, 10), (5, 8), (6, 7), (7, 6), (8, 5), (10, 4), (11, 3), (12, 2)],
  [(2, 13), (3, 12), (4, 11), (6, 8), (7, 7), (8, 6), (11, 4), (12, 3), (13, 2)],
  [(3, 13), (4, 12), (7, 8), (8, 7), (12, 4), (13, 3)], [(4, 13), (8, 8), (13, 4)],
  [(5, 9), (9, 5)], [(5, 10), (6, 9), (9, 6), (10, 5)],
  [(5, 11), (6, 10), (7, 9), (9, 7), (10, 6), (11, 5)],
  [(5, 12), (6, 11), (7, 10), (8, 9), (9, 8), (10, 7), (11, 6), (12, 5)],
  [(5, 13), (6, 12), (7, 11), (8, 10), (10, 8), (11, 7), (12, 6), (13, 5)],
  [(6, 13), (7, 12), (8, 11), (11, 8), (12, 7), (13, 6)],
  [(7, 13), (8, 12), (12, 8), (13, 7)], [(8, 13), (13, 8)], [(9, 9)], [(9, 10), (10, 9)],
  [(9, 11), (10, 10), (11, 9)], [(9, 12), (10, 11), (11, 10), (12, 9)],
  [(9, 13), (10, 12), (11, 11), (12, 10), (13, 9)], [(10, 13), (11, 12), (12, 11), (13, 10)],
  [(11, 13), (12, 12), (13, 11)], [(12, 13), (13, 12)], [(13, 13)]
]
  redRows := [
  [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1), (5, 1)], [(3, -1), (4, 1), (6, 1), (9, 1)],
  [(3, 3), (4, -2), (6, -1), (7, 1), (10, 1), (14, 1)],
  [(3, -8), (4, 7), (6, 3), (7, -2), (8, 1), (10, -1), (11, 1), (15, 1), (20, 1)],
  [(3, 18), (4, -16), (6, -5), (7, 6), (8, -2), (10, 3), (11, -1), (12, 1), (16, 1), (21, 1)],
  [(3, -38), (4, 45), (6, 16), (7, -10), (8, 9), (10, -2), (11, 6), (12, -1), (13, 1), (15, 3), (17, 1), (22, 1)],
  [(3, 66), (4, -55), (6, -9), (7, 24), (8, -10), (10, 8), (11, -2), (12, 6), (13, -1), (16, 3), (18, 1), (23, 1)],
  [(3, -32), (4, 86), (6, 20), (7, -9), (8, 24), (11, 8), (12, -2), (13, 6), (17, 3), (19, 1), (24, 1)],
  [(3, 49), (4, -32), (7, 20), (8, -9), (12, 8), (13, -2), (18, 3), (25, 1)],
  [(4, 49), (8, 20), (13, 8), (19, 3), (26, 1)],
  [(3, 5), (4, -6), (6, -3), (7, 1), (8, -1), (11, -1), (15, -1), (27, 1)],
  [(3, -16), (4, 10), (6, 2), (7, -6), (8, 1), (10, -3), (12, -1), (16, -1), (28, 1)],
  [(3, 16), (4, -35), (6, -14), (7, 3), (8, -8), (10, -1), (11, -5), (13, -1), (15, -2), (17, -1), (29, 1)],
  [(3, -36), (4, 14), (6, -2), (7, -16), (8, 2), (10, -3), (11, -2), (12, -5), (15, -1), (16, -2), (18, -1), (30, 1)],
  [(3, -15), (4, -37), (6, -5), (7, -6), (8, -16), (10, -4), (11, -3), (12, -2), (13, -5), (16, -1), (17, -2), (19, -1), (31, 1)],
  [(3, -5), (4, -26), (6, -11), (7, -5), (8, -6), (11, -4), (12, -3), (13, -2), (17, -1), (18, -2), (32, 1)],
  [(3, -28), (4, -5), (7, -11), (8, -5), (12, -4), (13, -3), (18, -1), (19, -2), (33, 1)],
  [(4, -28), (8, -11), (13, -4), (19, -1), (34, 1)], [(35, 1)], [(36, 1)],
  [(3, 5), (4, -6), (6, -3), (7, 1), (8, -1), (11, -1), (15, -1), (37, 1)],
  [(3, -31), (4, 28), (6, 11), (7, -9), (8, 4), (10, -3), (11, 3), (12, -1), (15, 3), (16, -1), (38, 1)],
  [(3, 62), (4, -60), (6, -17), (7, 21), (8, -10), (10, 9), (11, -4), (12, 3), (13, -1), (15, -1), (16, 3), (17, -1), (39, 1)],
  [(3, -63), (4, 91), (6, 26), (7, -20), (8, 21), (10, -3), (11, 9), (12, -4), (13, 3), (16, -1), (17, 3), (18, -1), (40, 1)],
  [(3, 69), (4, -71), (6, -8), (7, 26), (8, -20), (11, -3), (12, 9), (13, -4), (17, -1), (18, 3), (19, -1), (41, 1)],
  [(3, -20), (4, 69), (7, -8), (8, 26), (12, -3), (13, 9), (18, -1), (19, 3), (42, 1)],
  [(4, -20), (8, -8), (13, -3), (19, -1), (43, 1)]
]

theorem mulSpec44_sound : mulSpec44.checkSound = true := by decide +kernel

private def mulSpec46SumMons : List (ℕ × ℕ × ℕ) := [
  (10, 0, 0), (9, 1, 0), (8, 2, 0), (8, 1, 1), (8, 0, 2), (7, 3, 0), (7, 2, 1), (7, 1, 2),
  (7, 0, 3), (6, 4, 0), (6, 3, 1), (6, 2, 2), (6, 1, 3), (6, 0, 4), (5, 5, 0), (5, 4, 1),
  (5, 3, 2), (5, 2, 3), (5, 1, 4), (5, 0, 5), (4, 6, 0), (4, 5, 1), (4, 4, 2), (4, 3, 3),
  (4, 2, 4), (4, 1, 5), (4, 0, 6), (3, 7, 0), (3, 6, 1), (3, 5, 2), (3, 4, 3), (3, 3, 4),
  (3, 2, 5), (3, 1, 6), (3, 0, 7), (2, 8, 0), (2, 7, 1), (2, 6, 2), (2, 5, 3), (2, 4, 4),
  (2, 3, 5), (2, 2, 6), (2, 1, 7), (2, 0, 8), (1, 9, 0), (1, 8, 1), (1, 7, 2), (1, 6, 3),
  (1, 5, 4), (1, 4, 5), (1, 3, 6), (1, 2, 7), (1, 1, 8), (1, 0, 9), (0, 10, 0), (0, 9, 1),
  (0, 8, 2), (0, 7, 3), (0, 6, 4), (0, 5, 5), (0, 4, 6), (0, 3, 7), (0, 2, 8), (0, 1, 9),
  (0, 0, 10)
]

private def mulSpec46RawSums : List (List (ℕ × ℕ)) := [
  [(0, 0)], [(0, 1), (1, 0)], [(0, 2), (1, 1), (2, 0)], [(3, 0)], [(4, 0)],
  [(0, 3), (1, 2), (2, 1), (5, 0)], [(3, 1), (6, 0)], [(4, 1), (7, 0)], [(8, 0)],
  [(0, 4), (1, 3), (2, 2), (5, 1), (9, 0)], [(0, 5), (3, 2), (6, 1), (10, 0)],
  [(0, 6), (4, 2), (7, 1), (11, 0)], [(0, 7), (8, 1), (12, 0)], [(0, 8), (13, 0)],
  [(0, 9), (1, 4), (2, 3), (5, 2), (9, 1)], [(0, 10), (1, 5), (3, 3), (6, 2), (10, 1)],
  [(0, 11), (1, 6), (4, 3), (7, 2), (11, 1)], [(0, 12), (1, 7), (8, 2), (12, 1)],
  [(0, 13), (1, 8), (13, 1)], [(0, 14)], [(0, 15), (1, 9), (2, 4), (5, 3), (9, 2)],
  [(0, 16), (1, 10), (2, 5), (3, 4), (6, 3), (10, 2)],
  [(0, 17), (1, 11), (2, 6), (3, 5), (4, 4), (7, 3), (11, 2)],
  [(0, 18), (1, 12), (2, 7), (3, 6), (4, 5), (8, 3), (12, 2)],
  [(0, 19), (1, 13), (2, 8), (3, 7), (4, 6), (13, 2)], [(0, 20), (1, 14), (3, 8), (4, 7)],
  [(0, 21), (4, 8)], [(1, 15), (2, 9), (5, 4), (9, 3)],
  [(1, 16), (2, 10), (3, 9), (5, 5), (6, 4), (10, 3)],
  [(1, 17), (2, 11), (3, 10), (4, 9), (5, 6), (6, 5), (7, 4), (11, 3)],
  [(1, 18), (2, 12), (3, 11), (4, 10), (5, 7), (6, 6), (7, 5), (8, 4), (12, 3)],
  [(1, 19), (2, 13), (3, 12), (4, 11), (5, 8), (6, 7), (7, 6), (8, 5), (13, 3)],
  [(1, 20), (2, 14), (3, 13), (4, 12), (6, 8), (7, 7), (8, 6)],
  [(1, 21), (3, 14), (4, 13), (7, 8), (8, 7)], [(4, 14), (8, 8)], [(2, 15), (5, 9), (9, 4)],
  [(2, 16), (3, 15), (5, 10), (6, 9), (9, 5), (10, 4)],
  [(2, 17), (3, 16), (4, 15), (5, 11), (6, 10), (7, 9), (9, 6), (10, 5), (11, 4)],
  [(2, 18), (3, 17), (4, 16), (5, 12), (6, 11), (7, 10), (8, 9), (9, 7), (10, 6), (11, 5), (12, 4)],
  [(2, 19), (3, 18), (4, 17), (5, 13), (6, 12), (7, 11), (8, 10), (9, 8), (10, 7), (11, 6), (12, 5), (13, 4)],
  [(2, 20), (3, 19), (4, 18), (5, 14), (6, 13), (7, 12), (8, 11), (10, 8), (11, 7), (12, 6), (13, 5)],
  [(2, 21), (3, 20), (4, 19), (6, 14), (7, 13), (8, 12), (11, 8), (12, 7), (13, 6)],
  [(3, 21), (4, 20), (7, 14), (8, 13), (12, 8), (13, 7)], [(4, 21), (8, 14), (13, 8)],
  [(5, 15), (9, 9)], [(5, 16), (6, 15), (9, 10), (10, 9)],
  [(5, 17), (6, 16), (7, 15), (9, 11), (10, 10), (11, 9)],
  [(5, 18), (6, 17), (7, 16), (8, 15), (9, 12), (10, 11), (11, 10), (12, 9)],
  [(5, 19), (6, 18), (7, 17), (8, 16), (9, 13), (10, 12), (11, 11), (12, 10), (13, 9)],
  [(5, 20), (6, 19), (7, 18), (8, 17), (9, 14), (10, 13), (11, 12), (12, 11), (13, 10)],
  [(5, 21), (6, 20), (7, 19), (8, 18), (10, 14), (11, 13), (12, 12), (13, 11)],
  [(6, 21), (7, 20), (8, 19), (11, 14), (12, 13), (13, 12)],
  [(7, 21), (8, 20), (12, 14), (13, 13)], [(8, 21), (13, 14)], [(9, 15)], [(9, 16), (10, 15)],
  [(9, 17), (10, 16), (11, 15)], [(9, 18), (10, 17), (11, 16), (12, 15)],
  [(9, 19), (10, 18), (11, 17), (12, 16), (13, 15)],
  [(9, 20), (10, 19), (11, 18), (12, 17), (13, 16)],
  [(9, 21), (10, 20), (11, 19), (12, 18), (13, 17)], [(10, 21), (11, 20), (12, 19), (13, 18)],
  [(11, 21), (12, 20), (13, 19)], [(12, 21), (13, 20)], [(13, 21)]
]

private def mulSpec46RedA : List (List (ℕ × ℤ)) := [
  [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1), (5, 1)], [(3, -1), (4, 1), (6, 1), (9, 1)],
  [(3, 3), (4, -2), (6, -1), (7, 1), (10, 1), (14, 1)],
  [(3, -8), (4, 7), (6, 3), (7, -2), (8, 1), (10, -1), (11, 1), (15, 1), (20, 1)],
  [(3, 23), (4, -22), (6, -8), (7, 7), (8, -3), (10, 3), (11, -2), (12, 1), (15, -1), (16, 1), (21, 1), (27, 1)],
  [(3, -72), (4, 71), (6, 23), (7, -22), (8, 12), (10, -8), (11, 7), (12, -3), (13, 1), (15, 3), (16, -2), (17, 1), (21, -1), (22, 1), (28, 1), (35, 1)],
  [(3, 174), (4, -183), (6, -54), (7, 55), (8, -33), (10, 18), (11, -16), (12, 10), (13, -3), (15, -5), (16, 6), (17, -2), (18, 1), (21, 3), (22, -1), (23, 1), (29, 1), (36, 1)],
  [(3, -441), (4, 481), (6, 136), (7, -138), (8, 96), (10, -38), (11, 45), (12, -24), (13, 13), (15, 16), (16, -10), (17, 9), (18, -2), (19, 1), (21, -2), (22, 6), (23, -1), (24, 1), (28, 3), (30, 1), (37, 1)],
  [(3, 699), (4, -780), (6, -182), (7, 235), (8, -163), (10, 66), (11, -55), (12, 53), (13, -24), (15, -9), (16, 24), (17, -10), (18, 9), (19, -2), (21, 8), (22, -2), (23, 6), (24, -1), (25, 1), (29, 3), (31, 1), (38, 1)],
  [(3, -728), (4, 1023), (6, 232), (7, -234), (8, 255), (10, -32), (11, 86), (12, -55), (13, 53), (15, 20), (16, -9), (17, 24), (18, -10), (19, 9), (22, 8), (23, -2), (24, 6), (25, -1), (26, 1), (30, 3), (32, 1), (39, 1)],
  [(3, 750), (4, -878), (6, -101), (7, 281), (8, -234), (10, 49), (11, -32), (12, 86), (13, -55), (16, 20), (17, -9), (18, 24), (19, -10), (23, 8), (24, -2), (25, 6), (26, -1), (31, 3), (33, 1), (40, 1)],
  [(3, -300), (4, 869), (6, 119), (7, -101), (8, 281), (11, 49), (12, -32), (13, 86), (17, 20), (18, -9), (19, 24), (24, 8), (25, -2), (26, 6), (32, 3), (34, 1), (41, 1)],
  [(3, 288), (4, -300), (7, 119), (8, -101), (12, 49), (13, -32), (18, 20), (19, -9), (25, 8), (26, -2), (33, 3), (42, 1)],
  [(4, 288), (8, 119), (13, 49), (19, 20), (26, 8), (34, 3), (43, 1)],
  [(3, 54), (4, -55), (6, -18), (7, 16), (8, -10), (10, 5), (11, -6), (12, 2), (13, -1), (15, -3), (16, 1), (17, -1), (22, -1), (28, -1), (44, 1)],
  [(3, -136), (4, 138), (6, 38), (7, -45), (8, 24), (10, -16), (11, 10), (12, -9), (13, 2), (15, 2), (16, -6), (17, 1), (18, -1), (21, -3), (23, -1), (29, -1), (45, 1)]
]

private def mulSpec46RedB : List (List (ℕ × ℤ)) := [
  [(3, 272), (4, -329), (6, -97), (7, 81), (8, -71), (10, 16), (11, -35), (12, 13), (13, -11), (15, -14), (16, 3), (17, -8), (18, 1), (19, -1), (21, -1), (22, -5), (24, -1), (28, -2), (30, -1), (46, 1)],
  [(3, -358), (4, 362), (6, 59), (7, -132), (8, 78), (10, -36), (11, 14), (12, -36), (13, 12), (15, -2), (16, -16), (17, 2), (18, -8), (19, 1), (21, -3), (22, -2), (23, -5), (25, -1), (28, -1), (29, -2), (31, -1), (47, 1)],
  [(3, 131), (4, -407), (6, -81), (7, 37), (8, -129), (10, -15), (11, -37), (12, 10), (13, -36), (15, -5), (16, -6), (17, -16), (18, 2), (19, -8), (21, -4), (22, -3), (23, -2), (24, -5), (26, -1), (29, -1), (30, -2), (32, -1), (48, 1)],
  [(3, -133), (4, 38), (6, -65), (7, -75), (8, 26), (10, -5), (11, -26), (12, -37), (13, 10), (15, -11), (16, -5), (17, -6), (18, -16), (19, 2), (22, -4), (23, -3), (24, -2), (25, -5), (30, -1), (31, -2), (33, -1), (49, 1)],
  [(3, -241), (4, -102), (6, 3), (7, -93), (8, -75), (10, -28), (11, -5), (12, -26), (13, -37), (16, -11), (17, -5), (18, -6), (19, -16), (23, -4), (24, -3), (25, -2), (26, -5), (31, -1), (32, -2), (34, -1), (50, 1)],
  [(3, 42), (4, -310), (6, -69), (7, 3), (8, -93), (11, -28), (12, -5), (13, -26), (17, -11), (18, -5), (19, -6), (24, -4), (25, -3), (26, -2), (32, -1), (33, -2), (51, 1)],
  [(3, -168), (4, 42), (7, -69), (8, 3), (12, -28), (13, -5), (18, -11), (19, -5), (25, -4), (26, -3), (33, -1), (34, -2), (52, 1)],
  [(4, -168), (8, -69), (13, -28), (19, -11), (26, -4), (34, -1), (53, 1)], [(54, 1)],
  [(55, 1)],
  [(3, 54), (4, -55), (6, -18), (7, 16), (8, -10), (10, 5), (11, -6), (12, 2), (13, -1), (15, -3), (16, 1), (17, -1), (22, -1), (28, -1), (56, 1)],
  [(3, -298), (4, 303), (6, 92), (7, -93), (8, 54), (10, -31), (11, 28), (12, -15), (13, 5), (15, 11), (16, -9), (17, 4), (18, -1), (21, -3), (22, 3), (23, -1), (28, 3), (29, -1), (57, 1)],
  [(3, 644), (4, -704), (6, -198), (7, 206), (8, -135), (10, 62), (11, -60), (12, 39), (13, -16), (15, -17), (16, 21), (17, -10), (18, 4), (19, -1), (21, 9), (22, -4), (23, 3), (24, -1), (28, -1), (29, 3), (30, -1), (58, 1)],
  [(3, -914), (4, 1077), (6, 268), (7, -296), (8, 238), (10, -63), (11, 91), (12, -63), (13, 39), (15, 26), (16, -20), (17, 21), (18, -10), (19, 4), (21, -3), (22, 9), (23, -4), (24, 3), (25, -1), (29, -1), (30, 3), (31, -1), (59, 1)],
  [(3, 979), (4, -1218), (6, -211), (7, 345), (8, -304), (10, 69), (11, -71), (12, 91), (13, -63), (15, -8), (16, 26), (17, -20), (18, 21), (19, -10), (22, -3), (23, 9), (24, -4), (25, 3), (26, -1), (30, -1), (31, 3), (32, -1), (60, 1)],
  [(3, -654), (4, 1178), (6, 179), (7, -231), (8, 345), (10, -20), (11, 69), (12, -71), (13, 91), (16, -8), (17, 26), (18, -20), (19, 21), (23, -3), (24, 9), (25, -4), (26, 3), (31, -1), (32, 3), (33, -1), (61, 1)],
  [(3, 458), (4, -703), (6, -49), (7, 179), (8, -231), (11, -20), (12, 69), (13, -71), (17, -8), (18, 26), (19, -20), (24, -3), (25, 9), (26, -4), (32, -1), (33, 3), (34, -1), (62, 1)],
  [(3, -119), (4, 458), (7, -49), (8, 179), (12, -20), (13, 69), (18, -8), (19, 26), (25, -3), (26, 9), (33, -1), (34, 3), (63, 1)],
  [(4, -119), (8, -49), (13, -20), (19, -8), (26, -3), (34, -1), (64, 1)]
]

def mulSpec46 : MulSpec where
  d1 := 4
  d2 := 6
  sumMons := mulSpec46SumMons
  rawSums := mulSpec46RawSums
  redRows := mulSpec46RedA ++ mulSpec46RedB

theorem mulSpec46_sound : mulSpec46.checkSound = true := by decide +kernel

end BdmtvSplitCartan13.Stage4

end MergedPart0

section MergedPart1

/-!
# Stage 4 Local Height Base Change: 7-Adic Specialization and Function-Field Evaluation

Provides the functorial bridge between `Stage2.Divisors` over `ℚ`, `ℚ_[7]`, and `ZMod 7`:
- Good-reduction maps `redDiv7`, `redPic07`, `redPt7` from `ℚ_[7]` to `ZMod 7` and compatibility
  with `Stage2.redDiv_ZMod 7` / `Stage2.redPic0_ZMod 7` / `Stage2.redPt_ZMod 7`.
- Effective-divisor rigidity `eq_of_homSpace_eq` and disjointness preservation `disjoint_mapDiv`.
- Function-field base change `mapAffRing`, `mapFuncField`, `mapFuncFieldUnit` satisfying
  `mapDiv_divFuncRaw` and `evalDiv_mapDiv`.
-/

namespace BdmtvSplitCartan13.Stage4

open scoped Classical

instance fact_thirteen_ne_zero_Q7 : Fact ((13 : ℚ_[7]) ≠ 0) := ⟨by norm_num⟩

instance fact_thirteen_ne_zero_ZMod7 : Fact ((13 : ZMod 7) ≠ 0) :=
  Stage2.fact_thirteen_ne_zero_ZMod 7 (by decide)

/-- Canonical field embedding `ℚ →+* ℚ_[7]`. -/
noncomputable def ratToQ7 : ℚ →+* ℚ_[7] := Rat.castHom ℚ_[7]

/-- Base change of divisors `Div ℚ →+ Div ℚ_[7]`. -/
noncomputable def mapDivQ7 : Stage2.Div ℚ →+ Stage2.Div ℚ_[7] := Stage2.mapDiv ratToQ7

/-- Base change of degree-0 divisors `Div0 ℚ →+ Div0 ℚ_[7]`. -/
noncomputable def mapDiv0Q7 : Stage2.Div0 ℚ →+ Stage2.Div0 ℚ_[7] where
  toFun D := ⟨mapDivQ7 D.1, by
    change Stage2.degDiv (Stage2.mapDiv ratToQ7 D.1) = 0
    rw [Stage2.degDiv_mapDiv, D.2]⟩
  map_zero' := Subtype.ext (map_zero mapDivQ7)
  map_add' D1 D2 := Subtype.ext (map_add mapDivQ7 D1.1 D2.1)

/-- Base change of `Pic0 ℚ →+ Pic0 ℚ_[7]`. -/
noncomputable def mapPic0Q7 : Stage2.Pic0 ℚ →+ Stage2.Pic0 ℚ_[7] := Stage2.mapPic0 ratToQ7

/-- Base change of rational points `QfPoint ℚ → QfPoint ℚ_[7]`. -/
noncomputable def mapPtQ7 : Stage2.QfPoint ℚ → Stage2.QfPoint ℚ_[7] := Stage2.mapPt ratToQ7

/-- Good-reduction divisor specialization `Div ℚ_[7] →+ Div (ZMod 7)`. -/
noncomputable def redDiv7 : Stage2.Div ℚ_[7] →+ Stage2.Div (ZMod 7) :=
  Stage2.specDiv ℤ_[7] PadicInt.toZMod

/-- Good-reduction Jacobian specialization `Pic0 ℚ_[7] →+ Pic0 (ZMod 7)`. -/
noncomputable def redPic07 : Stage2.Pic0 ℚ_[7] →+ Stage2.Pic0 (ZMod 7) :=
  Stage2.specPic0 ℤ_[7] PadicInt.toZMod

/-- Good-reduction point specialization `QfPoint ℚ_[7] → QfPoint (ZMod 7)`. -/
noncomputable def redPt7 : Stage2.QfPoint ℚ_[7] → Stage2.QfPoint (ZMod 7) :=
  Stage2.specPt ℤ_[7] PadicInt.toZMod

theorem redDiv7_nonneg {E : Stage2.Div ℚ_[7]} (hE : 0 ≤ E) : 0 ≤ redDiv7 E := by
  rw [redDiv7, Stage2.specDiv_of_nonneg (R := ℤ_[7]) PadicInt.toZMod hE]
  exact Stage2.specEff_nonneg (R := ℤ_[7]) PadicInt.toZMod hE

theorem degDiv_redDiv7 (D : Stage2.Div ℚ_[7]) : Stage2.degDiv (redDiv7 D) = Stage2.degDiv D :=
  Stage2.degDiv_specDiv (R := ℤ_[7]) PadicInt.toZMod D

theorem redDiv7_ptPlace (P : Stage2.QfPoint ℚ_[7]) :
    redDiv7 (Finsupp.single (Stage2.ptPlace P) 1) = Finsupp.single (Stage2.ptPlace (redPt7 P)) 1 :=
  Stage2.specDiv_ptPlace (R := ℤ_[7]) PadicInt.toZMod P

theorem redPic07_jEmb (P : Stage2.QfPoint ℚ_[7]) :
    redPic07 (Stage2.jEmb P) = Stage2.jEmb (redPt7 P) :=
  Stage2.specPic0_jEmb (R := ℤ_[7]) PadicInt.toZMod P

theorem mapDiv_nonneg {F L : Type*} [Field F] [Field L] [Fact ((13 : F) ≠ 0)] [Fact ((13 : L) ≠ 0)]
    (φ : F →+* L) {E : Stage2.Div F} (hE : 0 ≤ E) : 0 ≤ Stage2.mapDiv φ E := by
  rw [Stage2.mapDiv, Stage2.specDiv_of_nonneg (R := F) φ hE]
  exact Stage2.specEff_nonneg (R := F) φ hE

/-- If `homSpace d E1 ≤ homSpace d E2` at sufficiently large degree `d ≥ deg(E1) + deg(E2) + 3`,
then `E2 ≤ E1`. -/
theorem le_of_homSpace_le {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {E1 E2 : Stage2.Div F} (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2) {d : ℕ}
    (hd : (Stage2.degDiv E1).toNat + (Stage2.degDiv E2).toNat + 3 ≤ d)
    (hsub : Stage2.homSpace d E1 ≤ Stage2.homSpace d E2) : E2 ≤ E1 := by
  let M : Stage2.Div F := E1 ⊔ E2
  have hM_nn : 0 ≤ M := le_trans hE1 le_sup_left
  have hM_le : M ≤ E1 + E2 := fun u => by
    have h1 := hE1 u; have h2 := hE2 u
    simp only [Finsupp.zero_apply] at h1 h2
    change max (E1 u) (E2 u) ≤ E1 u + E2 u
    omega
  have h1_nn := Stage2.degDiv_nonneg_of_nonneg hE1
  have h2_nn := Stage2.degDiv_nonneg_of_nonneg hE2
  have hM_deg_le : Stage2.degDiv M ≤ Stage2.degDiv E1 + Stage2.degDiv E2 := by
    have h := Stage2.degDiv_nonneg_of_nonneg (sub_nonneg.mpr hM_le)
    rw [map_sub, map_add] at h; omega
  have hM_deg_ge : Stage2.degDiv E1 ≤ Stage2.degDiv M := by
    have h := Stage2.degDiv_nonneg_of_nonneg (sub_nonneg.mpr (le_sup_left : E1 ≤ M))
    rw [map_sub] at h; dsimp only [M] at h ⊢; omega
  have hhom_M : Stage2.homSpace d E1 ≤ Stage2.homSpace d M := fun v hv hv0 =>
    sup_le (hv hv0) (hsub hv hv0)
  have hfin := Submodule.finrank_mono hhom_M
  rw [Stage2.finrank_homSpace_eq d hE1 (by omega),
    Stage2.finrank_homSpace_eq d hM_nn (by omega)] at hfin
  have hdeg_eq : Stage2.degDiv E1 = Stage2.degDiv M := by omega
  have hEq : E1 = M := Stage2.eq_of_le_of_degDiv_eq (le_sup_left : E1 ≤ M) hdeg_eq
  exact hEq.symm ▸ (le_sup_right : E2 ≤ M)

theorem redDiv7_mapDivQ7 (D : Stage2.Div ℚ) :
    redDiv7 (mapDivQ7 D) = Stage2.redDiv_ZMod 7 D := by
  have heff : ∀ (E : Stage2.Div ℚ) (hE : 0 ≤ E),
      redDiv7 (mapDivQ7 E) = Stage2.redDiv_ZMod 7 E := by
    intro E hE
    have hE7 : 0 ≤ mapDivQ7 E := mapDiv_nonneg ratToQ7 hE
    have hE_nn := Stage2.degDiv_nonneg_of_nonneg hE
    let d : ℕ := 2 * (Stage2.degDiv E).toNat + 3
    have hd1 : (Stage2.degDiv E).toNat + 3 ≤ d := by omega
    have hd7 : (Stage2.degDiv (mapDivQ7 E)).toNat + 3 ≤ d := by
      rw [mapDivQ7, Stage2.degDiv_mapDiv]; omega
    have hsub_le : Stage2.specSubspace ℤ (Int.castRingHom (ZMod 7)) d (Stage2.homSpace d E) ≤
        Stage2.specSubspace ℤ_[7] PadicInt.toZMod d (Stage2.homSpace d (mapDivQ7 E)) := by
      rw [Stage2.specSubspace, Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      let vZ7 : Stage2.V d ℤ_[7] := Stage2.mapV d (Int.castRingHom ℤ_[7]) v
      have hv_red : Stage2.mapV d (Int.castRingHom (ZMod 7)) v =
          Stage2.mapV d PadicInt.toZMod vZ7 := by
        ext m; simp [vZ7, Stage2.mapV]
      rw [hv_red]
      refine Submodule.subset_span ⟨vZ7, ?_, rfl⟩
      change Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) vZ7 ∈ Stage2.homSpace d (mapDivQ7 E)
      have hv_eq : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) vZ7 =
          Stage2.mapV d ratToQ7 (Stage2.mapV d (algebraMap ℤ ℚ) v) := by
        ext m
        change ((v m : ℤ_[7]) : ℚ_[7]) = ((v m : ℚ) : ℚ_[7])
        simp
      rw [hv_eq]
      have hspecQ7 := Stage2.specSubspace_homSpace_eq (R := ℚ) (K := ℚ) ratToQ7 hE hd1
      have hmem : Stage2.mapV d ratToQ7 (Stage2.mapV d (algebraMap ℤ ℚ) v) ∈
          Stage2.specSubspace ℚ ratToQ7 d (Stage2.homSpace d E) :=
        Submodule.subset_span ⟨Stage2.mapV d (algebraMap ℤ ℚ) v, hv, rfl⟩
      rw [hspecQ7] at hmem
      have heqE : Stage2.specEff ℚ ratToQ7 E hE = mapDivQ7 E :=
        (Stage2.specDiv_of_nonneg (R := ℚ) ratToQ7 hE).symm
      rwa [heqE] at hmem
    have hdim_eq : Module.finrank (ZMod 7)
        (Stage2.specSubspace ℤ (Int.castRingHom (ZMod 7)) d (Stage2.homSpace d E)) =
        Module.finrank (ZMod 7)
          (Stage2.specSubspace ℤ_[7] PadicInt.toZMod d (Stage2.homSpace d (mapDivQ7 E))) := by
      rw [Stage2.finrank_specSubspace (R := ℤ), Stage2.finrank_specSubspace (R := ℤ_[7]),
        Stage2.finrank_homSpace_eq d hE (by omega),
        Stage2.finrank_homSpace_eq d hE7 (by rw [mapDivQ7, Stage2.degDiv_mapDiv]; omega),
        mapDivQ7, Stage2.degDiv_mapDiv]
    have hsub_eq : Stage2.homSpace d (Stage2.redDiv_ZMod 7 E) =
        Stage2.homSpace d (redDiv7 (mapDivQ7 E)) := by
      have h1 := Stage2.specSubspace_homSpace_eq (R := ℤ) (Int.castRingHom (ZMod 7)) hE hd1
      have h2 := Stage2.specSubspace_homSpace_eq (R := ℤ_[7]) PadicInt.toZMod hE7 hd7
      rw [← Stage2.specDiv_of_nonneg (R := ℤ) (Int.castRingHom (ZMod 7)) hE] at h1
      rw [← Stage2.specDiv_of_nonneg (R := ℤ_[7]) PadicInt.toZMod hE7] at h2
      change Stage2.homSpace d (Stage2.specDiv ℤ (Int.castRingHom (ZMod 7)) E) =
        Stage2.homSpace d (Stage2.specDiv ℤ_[7] PadicInt.toZMod (mapDivQ7 E))
      rw [← h1, ← h2]
      exact Submodule.eq_of_le_of_finrank_le hsub_le (le_of_eq hdim_eq.symm)
    have hred1_nn : 0 ≤ Stage2.redDiv_ZMod 7 E := by
      rw [Stage2.redDiv_ZMod, Stage2.specDiv_of_nonneg (R := ℤ) (Int.castRingHom (ZMod 7)) hE]
      exact Stage2.specEff_nonneg (R := ℤ) (Int.castRingHom (ZMod 7)) hE
    have hred1_deg : Stage2.degDiv (Stage2.redDiv_ZMod 7 E) = Stage2.degDiv E :=
      Stage2.degDiv_specDiv (R := ℤ) (Int.castRingHom (ZMod 7)) E
    have hred2_deg : Stage2.degDiv (redDiv7 (mapDivQ7 E)) = Stage2.degDiv E := by
      rw [degDiv_redDiv7, mapDivQ7, Stage2.degDiv_mapDiv]
    have hle : redDiv7 (mapDivQ7 E) ≤ Stage2.redDiv_ZMod 7 E :=
      le_of_homSpace_le hred1_nn (redDiv7_nonneg hE7)
        (by rw [hred1_deg, hred2_deg]; omega) (le_of_eq hsub_eq)
    exact Stage2.eq_of_le_of_degDiv_eq hle (by rw [hred1_deg, hred2_deg])
  conv_lhs => rw [← Stage2.divPosPart_sub_divNegPart D]
  conv_rhs => rw [← Stage2.divPosPart_sub_divNegPart D]
  rw [map_sub, map_sub, map_sub, heff _ (Stage2.divPosPart_nonneg D),
    heff _ (Stage2.divNegPart_nonneg D)]

theorem redPic07_mapPic0Q7 (x : Stage2.Pic0 ℚ) :
    redPic07 (mapPic0Q7 x) = Stage2.redPic0_ZMod 7 x := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    have hDdeg : Stage2.degDiv D.1 = 0 := D.2
    have hD : (QuotientAddGroup.mk D : Stage2.Pic0 ℚ) = Stage2.mkPic0 D.1 hDdeg := rfl
    rw [hD]
    have h1 := Stage2.mapDiv_mkPic0 ratToQ7 D.1 hDdeg
    have h2 := Stage2.specPic0_mkPic0 (R := ℤ_[7]) PadicInt.toZMod
      (Stage2.mapDiv ratToQ7 D.1) (by rw [Stage2.degDiv_mapDiv, hDdeg])
    have h3 := Stage2.specPic0_mkPic0 (R := ℤ) (Int.castRingHom (ZMod 7)) D.1 hDdeg
    change Stage2.specPic0 ℤ_[7] PadicInt.toZMod (Stage2.mapPic0 ratToQ7 (Stage2.mkPic0 D.1 hDdeg)) =
      Stage2.specPic0 ℤ (Int.castRingHom (ZMod 7)) (Stage2.mkPic0 D.1 hDdeg)
    rw [h1, h2, h3]
    have hcongr : ∀ {A B : Stage2.Div (ZMod 7)} (hA : Stage2.degDiv A = 0)
        (hB : Stage2.degDiv B = 0), A = B → Stage2.mkPic0 A hA = Stage2.mkPic0 B hB := by
      rintro _ _ _ _ rfl; rfl
    exact hcongr _ _ (redDiv7_mapDivQ7 D.1)

theorem redPt7_mapPtQ7 (P : Stage2.QfPoint ℚ) :
    redPt7 (mapPtQ7 P) = Stage2.redPt_ZMod 7 P := by
  apply Stage2.ptPlace_injective (ZMod 7)
  have h1 := redDiv7_mapDivQ7 (Finsupp.single (Stage2.ptPlace P) 1)
  rw [mapDivQ7, Stage2.mapDiv_ptPlace, redDiv7_ptPlace, Stage2.redDiv_ZMod,
    Stage2.specDiv_ptPlace (R := ℤ) (Int.castRingHom (ZMod 7)) P] at h1
  by_contra hne
  have hv := congrFun (congrArg DFunLike.coe h1) (Stage2.ptPlace (redPt7 (mapPtQ7 P)))
  change (Finsupp.single (Stage2.ptPlace (redPt7 (mapPtQ7 P))) (1 : ℤ))
      (Stage2.ptPlace (redPt7 (mapPtQ7 P))) =
    (Finsupp.single (Stage2.ptPlace (Stage2.redPt_ZMod 7 P)) (1 : ℤ))
      (Stage2.ptPlace (redPt7 (mapPtQ7 P))) at hv
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hv
  exact one_ne_zero hv

/-- Base change preserves disjointness of effective divisors (via `homSpace d E1 ⊔ homSpace d E2 = ⊤`). -/
theorem disjoint_mapDiv_eff {F L : Type*} [Field F] [Field L]
    [Fact ((13 : F) ≠ 0)] [Fact ((13 : L) ≠ 0)] (φ : F →+* L)
    {E1 E2 : Stage2.Div F} (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2)
    (hdisj : Disjoint E1.support E2.support) :
    Disjoint (Stage2.mapDiv φ E1).support (Stage2.mapDiv φ E2).support := by
  let d : ℕ := (Stage2.degDiv E1).toNat + (Stage2.degDiv E2).toNat + 3
  have h1_nn := Stage2.degDiv_nonneg_of_nonneg hE1
  have h2_nn := Stage2.degDiv_nonneg_of_nonneg hE2
  have hinf : Stage2.homSpace d E1 ⊓ Stage2.homSpace d E2 = Stage2.homSpace d (E1 + E2) := by
    ext v
    simp only [Submodule.mem_inf, Stage2.mem_homSpace_iff]
    constructor
    · rintro ⟨hv1, hv2⟩ hv0 p
      have h1 := hv1 hv0 p
      have h2 := hv2 hv0 p
      by_cases hp1 : p ∈ E1.support
      · have hp2 : p ∉ E2.support := Finset.disjoint_left.mp hdisj hp1
        have hE2p : E2 p = 0 := Finsupp.notMem_support_iff.mp hp2
        simp only [Finsupp.add_apply, hE2p, add_zero]; exact h1
      · have hE1p : E1 p = 0 := Finsupp.notMem_support_iff.mp hp1
        simp only [Finsupp.add_apply, hE1p, zero_add]; exact h2
    · intro hv
      refine ⟨fun hv0 p => ?_, fun hv0 p => ?_⟩
      · have h := hv hv0 p
        have h2p : 0 ≤ E2 p := hE2 p
        simp only [Finsupp.add_apply] at h; omega
      · have h := hv hv0 p
        have h1p : 0 ≤ E1 p := hE1 p
        simp only [Finsupp.add_apply] at h; omega
  have hsup_top : Stage2.homSpace d E1 ⊔ Stage2.homSpace d E2 = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq (Stage2.homSpace d E1) (Stage2.homSpace d E2)
    rw [hinf] at hgr
    rw [Stage2.finrank_homSpace_eq d hE1 (by omega),
      Stage2.finrank_homSpace_eq d hE2 (by omega),
      Stage2.finrank_homSpace_eq d (add_nonneg hE1 hE2) (by rw [map_add]; omega),
      map_add] at hgr
    rw [Module.finrank_pi, Stage2.card_reducedMon_eq d (by omega)]
    omega
  have hsup_L : Stage2.homSpace d (Stage2.mapDiv φ E1) ⊔ Stage2.homSpace d (Stage2.mapDiv φ E2) = ⊤ := by
    have htopL : Stage2.specSubspace F φ d (⊤ : Submodule F (Stage2.V d F)) = ⊤ :=
      Stage2.specSubspace_top (R := F) (K := F) φ d
    rw [eq_top_iff, ← htopL, ← hsup_top, Stage2.specSubspace, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    change v ∈ Stage2.homSpace d E1 ⊔ Stage2.homSpace d E2 at hv
    rcases Submodule.mem_sup.mp hv with ⟨a, ha, b, hb, rfl⟩
    rw [Stage2.mapV_add]
    have ha' : Stage2.mapV d φ a ∈ Stage2.homSpace d (Stage2.mapDiv φ E1) := by
      have hsp := Stage2.specSubspace_homSpace_eq (R := F) (K := F) φ hE1
        (by omega : (Stage2.degDiv E1).toNat + 3 ≤ d)
      rw [← Stage2.specDiv_of_nonneg (R := F) (K := F) φ hE1] at hsp
      change Stage2.mapV d φ a ∈ Stage2.homSpace d (Stage2.specDiv F φ E1)
      rw [← hsp]; exact Submodule.subset_span ⟨a, ha, rfl⟩
    have hb' : Stage2.mapV d φ b ∈ Stage2.homSpace d (Stage2.mapDiv φ E2) := by
      have hsp := Stage2.specSubspace_homSpace_eq (R := F) (K := F) φ hE2
        (by omega : (Stage2.degDiv E2).toNat + 3 ≤ d)
      rw [← Stage2.specDiv_of_nonneg (R := F) (K := F) φ hE2] at hsp
      change Stage2.mapV d φ b ∈ Stage2.homSpace d (Stage2.specDiv F φ E2)
      rw [← hsp]; exact Submodule.subset_span ⟨b, hb, rfl⟩
    exact Submodule.add_mem_sup ha' hb'
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  have h1pos : 1 ≤ Stage2.mapDiv φ E1 w := by
    have hnn : 0 ≤ Stage2.mapDiv φ E1 w := mapDiv_nonneg φ hE1 w
    have hne : Stage2.mapDiv φ E1 w ≠ 0 := Finsupp.mem_support_iff.mp hw1
    omega
  have h2pos : 1 ≤ Stage2.mapDiv φ E2 w := by
    have hnn : 0 ≤ Stage2.mapDiv φ E2 w := mapDiv_nonneg φ hE2 w
    have hne : Stage2.mapDiv φ E2 w ≠ 0 := Finsupp.mem_support_iff.mp hw2
    omega
  have htop_le : (⊤ : Submodule L (Stage2.V d L)) ≤ Stage2.homSpace d (Finsupp.single w 1) := by
    rw [← hsup_L]
    refine sup_le ?_ ?_
    · intro v hv hv0 u
      simp only [Finsupp.single_apply]; split_ifs with hu
      · subst hu; exact le_trans h1pos (hv hv0 w)
      · exact Stage2.divHom_nonneg d v hv0 u
    · intro v hv hv0 u
      simp only [Finsupp.single_apply]; split_ifs with hu
      · subst hu; exact le_trans h2pos (hv hv0 w)
      · exact Stage2.divHom_nonneg d v hv0 u
  have htop_ne : (⊤ : Submodule L (Stage2.V d L)) ≠ ⊥ := by
    intro hbot
    have h0 : Module.finrank L (⊤ : Submodule L (Stage2.V d L)) = 0 := by rw [hbot, finrank_bot]
    rw [finrank_top, Module.finrank_pi, Stage2.card_reducedMon_eq d (by omega)] at h0; omega
  have hle0 : Finsupp.single w (1 : ℤ) ≤ Stage2.gcdDiv d (⊤ : Submodule L (Stage2.V d L)) htop_ne :=
    (Stage2.le_gcdDiv_iff d htop_ne).mpr htop_le
  rw [Stage2.gcdDiv_eq_zero_top d (by omega)] at hle0
  have := hle0 w
  simp at this

theorem disjoint_mapDiv {F L : Type*} [Field F] [Field L]
    [Fact ((13 : F) ≠ 0)] [Fact ((13 : L) ≠ 0)] (φ : F →+* L)
    {D E : Stage2.Div F} (hdisj : Disjoint D.support E.support) :
    Disjoint (Stage2.mapDiv φ D).support (Stage2.mapDiv φ E).support := by
  have hsupp_abs : ∀ A : Stage2.Div F,
      (Stage2.divPosPart A + Stage2.divNegPart A).support = A.support := fun A => by
    ext v
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Stage2.divPosPart, Stage2.divNegPart,
      Finsupp.mapRange_apply]
    omega
  have hsub_abs : ∀ A : Stage2.Div F,
      (Stage2.mapDiv φ A).support ⊆
        (Stage2.mapDiv φ (Stage2.divPosPart A + Stage2.divNegPart A)).support := fun A v hv => by
    rw [map_add]
    have hA_eq : Stage2.mapDiv φ A =
        Stage2.mapDiv φ (Stage2.divPosPart A) - Stage2.mapDiv φ (Stage2.divNegPart A) := by
      conv_lhs => rw [← Stage2.divPosPart_sub_divNegPart A, map_sub]
    rw [hA_eq, Finsupp.mem_support_iff, Finsupp.sub_apply] at hv
    rw [Finsupp.mem_support_iff, Finsupp.add_apply]
    have hp : 0 ≤ Stage2.mapDiv φ (Stage2.divPosPart A) v :=
      mapDiv_nonneg φ (Stage2.divPosPart_nonneg A) v
    have hn : 0 ≤ Stage2.mapDiv φ (Stage2.divNegPart A) v :=
      mapDiv_nonneg φ (Stage2.divNegPart_nonneg A) v
    omega
  have hdisj' := disjoint_mapDiv_eff φ
    (add_nonneg (Stage2.divPosPart_nonneg D) (Stage2.divNegPart_nonneg D))
    (add_nonneg (Stage2.divPosPart_nonneg E) (Stage2.divNegPart_nonneg E))
    (by rwa [hsupp_abs, hsupp_abs])
  exact Disjoint.mono (hsub_abs D) (hsub_abs E) hdisj'

/-! ## Function-Field Base Change `mapFuncField` and `evalDiv_mapDiv` -/

/-- Base change of `QfAffRing F →+* QfAffRing L` along a field homomorphism `φ : F →+* L`. -/
noncomputable def mapAffRing {F L : Type*} [Field F] [Field L] (φ : F →+* L) :
    Stage2.QfAffRing F →+* Stage2.QfAffRing L :=
  AdjoinRoot.lift
    ((AdjoinRoot.of (Stage2.qfPolyY L)).comp (Polynomial.mapRingHom φ))
    (Stage2.affX L) (by
      have hq := Stage2.qfPoly_affX_affY L
      conv_lhs => arg 3; unfold Stage2.qfPolyY
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_neg,
        Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
        Polynomial.eval₂_one, Polynomial.eval₂_ofNat, RingHom.comp_apply, Polynomial.coe_mapRingHom,
        Polynomial.map_X, map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat]
      unfold qfPoly Stage2.affX Stage2.affY at hq
      unfold Stage2.affX
      linear_combination hq)

theorem mapAffRing_affX {F L : Type*} [Field F] [Field L] (φ : F →+* L) :
    mapAffRing φ (Stage2.affX F) = Stage2.affX L := by
  simp [mapAffRing, Stage2.affX]

theorem mapAffRing_affY {F L : Type*} [Field F] [Field L] (φ : F →+* L) :
    mapAffRing φ (Stage2.affY F) = Stage2.affY L := by
  simp [mapAffRing, Stage2.affY]

theorem mapAffRing_of {F L : Type*} [Field F] [Field L] (φ : F →+* L) (p : Polynomial F) :
    mapAffRing φ (AdjoinRoot.of (Stage2.qfPolyY F) p) =
      AdjoinRoot.of (Stage2.qfPolyY L) (p.map φ) := by
  simp [mapAffRing]

theorem mapAffRing_algebraMap {F L : Type*} [Field F] [Field L] (φ : F →+* L) (c : F) :
    mapAffRing φ (algebraMap F (Stage2.QfAffRing F) c) =
      algebraMap L (Stage2.QfAffRing L) (φ c) := by
  rw [IsScalarTower.algebraMap_apply F (Polynomial F) (Stage2.QfAffRing F),
    IsScalarTower.algebraMap_apply L (Polynomial L) (Stage2.QfAffRing L)]
  change mapAffRing φ (AdjoinRoot.of (Stage2.qfPolyY F) (Polynomial.C c)) =
    AdjoinRoot.of (Stage2.qfPolyY L) (Polynomial.C (φ c))
  rw [mapAffRing_of, Polynomial.map_C]

theorem mapAffRing_toAffFunc {F L : Type*} [Field F] [Field L] (φ : F →+* L)
    (d : ℕ) (v : Stage2.V d F) :
    mapAffRing φ (Stage2.toAffFunc d v) = Stage2.toAffFunc d (Stage2.mapV d φ v) := by
  rw [Stage2.toAffFunc_apply, Stage2.toAffFunc_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_pow, map_pow,
    mapAffRing_affX, mapAffRing_affY, mapAffRing_algebraMap]
  rfl

theorem mapAffRing_injective {F L : Type*} [Field F] [Field L] (φ : F →+* L) :
    Function.Injective (mapAffRing φ) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  let r := p %ₘ Stage2.qfPolyY F
  have hr_mk : AdjoinRoot.mk (Stage2.qfPolyY F) p = AdjoinRoot.mk (Stage2.qfPolyY F) r := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div p (Stage2.qfPolyY F)]
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  rw [hr_mk] at ha ⊢
  have hmap_mk : ∀ q : Polynomial (Polynomial F),
      mapAffRing φ (AdjoinRoot.mk (Stage2.qfPolyY F) q) =
        AdjoinRoot.mk (Stage2.qfPolyY L) (q.map (Polynomial.mapRingHom φ)) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => rw [map_add, map_add, Polynomial.map_add, map_add, ih1, ih2]
    | monomial n c =>
      rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.mk_X,
        mapAffRing_of]
      change AdjoinRoot.of (Stage2.qfPolyY L) (c.map φ) * (mapAffRing φ (Stage2.affX F)) ^ n = _
      rw [mapAffRing_affX]; rfl
  rw [hmap_mk r, AdjoinRoot.mk_eq_zero] at ha
  have hdeg_r : r.degree < (Stage2.qfPolyY F).degree :=
    Polynomial.degree_modByMonic_lt p (Stage2.qfPolyY_monic F)
  have hdeg_map : (r.map (Polynomial.mapRingHom φ)).degree < (Stage2.qfPolyY L).degree := by
    have h1 : (r.map (Polynomial.mapRingHom φ)).degree ≤ r.degree := Polynomial.degree_map_le
    have h3F : (Stage2.qfPolyY F).degree = 3 := by
      rw [Polynomial.degree_eq_natDegree (Stage2.qfPolyY_monic F).ne_zero, Stage2.qfPolyY_natDegree]; rfl
    have h3L : (Stage2.qfPolyY L).degree = 3 := by
      rw [Polynomial.degree_eq_natDegree (Stage2.qfPolyY_monic L).ne_zero, Stage2.qfPolyY_natDegree]; rfl
    rw [h3F] at hdeg_r; rw [h3L]; exact lt_of_le_of_lt h1 hdeg_r
  have hr_map0 : r.map (Polynomial.mapRingHom φ) = 0 := by
    by_contra hne
    rcases ha with ⟨q, hq⟩
    have hq0 : q ≠ 0 := fun h0 => hne (by rw [hq, h0, mul_zero])
    have hdeg_eq : (r.map (Polynomial.mapRingHom φ)).degree =
        (Stage2.qfPolyY L).degree + q.degree := by
      rw [hq, Polynomial.degree_mul]
    have hq_nn : (0 : WithBot ℕ) ≤ q.degree := Polynomial.zero_le_degree_iff.mpr hq0
    have hge : (Stage2.qfPolyY L).degree ≤ (r.map (Polynomial.mapRingHom φ)).degree := by
      rw [hdeg_eq]; exact le_add_of_nonneg_right hq_nn
    exact not_lt_of_ge hge hdeg_map
  have hr0 : r = 0 := Polynomial.map_injective (Polynomial.mapRingHom φ)
    (Polynomial.map_injective φ φ.injective) (by rwa [Polynomial.map_zero])
  rw [hr0, map_zero]

/-- Base change of function fields `QfFuncField F →+* QfFuncField L` along `φ : F →+* L`. -/
noncomputable def mapFuncField {F L : Type*} [Field F] [Field L] (φ : F →+* L) :
    Stage2.QfFuncField F →+* Stage2.QfFuncField L :=
  IsFractionRing.lift
    (g := (algebraMap (Stage2.QfAffRing L) (Stage2.QfFuncField L)).comp (mapAffRing φ))
    ((Stage2.affToFuncField_injective L).comp (mapAffRing_injective φ))

/-- Unit-group homomorphism induced by `mapFuncField φ`. -/
noncomputable def mapFuncFieldUnit {F L : Type*} [Field F] [Field L] (φ : F →+* L) :
    (Stage2.QfFuncField F)ˣ →* (Stage2.QfFuncField L)ˣ :=
  Units.map (mapFuncField φ).toMonoidHom

theorem mapFuncField_algebraMap {F L : Type*} [Field F] [Field L] (φ : F →+* L)
    (a : Stage2.QfAffRing F) :
    mapFuncField φ (algebraMap (Stage2.QfAffRing F) (Stage2.QfFuncField F) a) =
      algebraMap (Stage2.QfAffRing L) (Stage2.QfFuncField L) (mapAffRing φ a) :=
  IsFractionRing.lift_algebraMap _ a

theorem mapFuncField_toFuncField {F L : Type*} [Field F] [Field L] (φ : F →+* L)
    (d : ℕ) (v : Stage2.V d F) :
    mapFuncField φ (Stage2.toFuncField d v) = Stage2.toFuncField d (Stage2.mapV d φ v) := by
  change mapFuncField φ (algebraMap (Stage2.QfAffRing F) (Stage2.QfFuncField F) (Stage2.toAffFunc d v)) = _
  rw [mapFuncField_algebraMap, mapAffRing_toAffFunc]; rfl

theorem mapFuncField_algebraMap_F {F L : Type*} [Field F] [Field L] (φ : F →+* L) (c : F) :
    mapFuncField φ (algebraMap F (Stage2.QfFuncField F) c) =
      algebraMap L (Stage2.QfFuncField L) (φ c) := by
  rw [IsScalarTower.algebraMap_apply F (Stage2.QfAffRing F) (Stage2.QfFuncField F),
    IsScalarTower.algebraMap_apply L (Stage2.QfAffRing L) (Stage2.QfFuncField L),
    mapFuncField_algebraMap, mapAffRing_algebraMap]

theorem mapDiv_divFuncRaw {F L : Type*} [Field F] [Field L]
    [Fact ((13 : F) ≠ 0)] [Fact ((13 : L) ≠ 0)] (φ : F →+* L)
    (f : (Stage2.QfFuncField F)ˣ) :
    Stage2.mapDiv φ (Stage2.divFuncRaw f) = Stage2.divFuncRaw (mapFuncFieldUnit φ f) := by
  let B := Stage2.divNegPart (Stage2.divFuncRaw f)
  have hB_nn : 0 ≤ B := Stage2.divNegPart_nonneg _
  have hB_deg := Stage2.degDiv_nonneg_of_nonneg hB_nn
  let d : ℕ := (Stage2.degDiv B).toNat + 3
  have hdim : 0 < Module.finrank F (Stage2.homSpace d B) := by
    rw [Stage2.finrank_homSpace_eq d hB_nn (by omega)]; omega
  have hne : Stage2.homSpace d B ≠ ⊥ := fun h => by rw [h, finrank_bot] at hdim; omega
  obtain ⟨h, hh_mem, hh_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hf_h_mem : f.val * Stage2.toFuncField d h ∈ Stage2.rrSpace (d • Stage2.H_Z F) := by
    intro h0 p
    have hu : Units.mk0 (f.val * Stage2.toFuncField d h) h0 = f * Stage2.toFuncFieldUnit d h hh_ne := by
      ext; rfl
    rw [hu, Stage2.ordAt_mul]
    have hBh := hh_mem hh_ne p
    have hAB := congrFun (congrArg DFunLike.coe (Stage2.divPosPart_sub_divNegPart (Stage2.divFuncRaw f))) p
    have hAp : 0 ≤ Stage2.divPosPart (Stage2.divFuncRaw f) p := Stage2.divPosPart_nonneg _ p
    dsimp only [B] at hBh
    simp only [Stage2.divHom, Finsupp.add_apply, Finsupp.sub_apply, Stage2.divFuncRaw_apply,
      Finsupp.smul_apply, nsmul_eq_mul] at hBh hAB ⊢
    omega
  obtain ⟨g, hg_eq⟩ := Stage2.toFuncField_surj_rrSpace d hf_h_mem
  have hg_ne : g ≠ 0 := fun h0 => mul_ne_zero f.ne_zero (Stage2.toFuncFieldUnit d h hh_ne).ne_zero
    (by change f.val * Stage2.toFuncField d h = 0; rw [← hg_eq, h0, map_zero])
  have hf_eq : f = Stage2.toFuncFieldUnit d g hg_ne / Stage2.toFuncFieldUnit d h hh_ne := by
    ext; exact eq_div_of_mul_eq (Stage2.toFuncFieldUnit d h hh_ne).ne_zero hg_eq.symm
  have hdiv_f : Stage2.divFuncRaw f = Stage2.divHom d g hg_ne - Stage2.divHom d h hh_ne := by
    ext p
    rw [hf_eq, Stage2.divFuncRaw_apply, Stage2.ordAt_div, Stage2.divHom, Stage2.divHom]
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Stage2.divFuncRaw_apply]; ring
  have hgL : Stage2.mapV d φ g ≠ 0 := fun h0 => hg_ne (by
    ext m; exact φ.injective ((congrFun h0 m).trans (map_zero φ).symm))
  have hhL : Stage2.mapV d φ h ≠ 0 := fun h0 => hh_ne (by
    ext m; exact φ.injective ((congrFun h0 m).trans (map_zero φ).symm))
  have hfL : mapFuncFieldUnit φ f =
      Stage2.toFuncFieldUnit d (Stage2.mapV d φ g) hgL /
      Stage2.toFuncFieldUnit d (Stage2.mapV d φ h) hhL := by
    ext
    change mapFuncField φ f.val = Stage2.toFuncField d (Stage2.mapV d φ g) /
      Stage2.toFuncField d (Stage2.mapV d φ h)
    rw [hf_eq]
    change mapFuncField φ (Stage2.toFuncField d g / Stage2.toFuncField d h) = _
    rw [map_div₀, mapFuncField_toFuncField, mapFuncField_toFuncField]
  rw [hdiv_f, map_sub, Stage2.mapDiv_divHom φ g hg_ne, Stage2.mapDiv_divHom φ h hh_ne, hfL]
  ext p
  simp only [Stage2.divHom, Finsupp.sub_apply, Finsupp.add_apply, Stage2.divFuncRaw_apply,
    Stage2.ordAt_div]
  ring

/-- Ring homomorphism `LaurentSeries F →+* LaurentSeries L` induced by `φ : F →+* L`. -/
noncomputable def mapLaurent {F L : Type*} [Field F] [Field L] (φ : F →+* L) :
    LaurentSeries F →+* LaurentSeries L where
  toFun s := s.map φ
  map_one' := by
    ext n
    change φ ((1 : LaurentSeries F).coeff n) = (1 : LaurentSeries L).coeff n
    by_cases hn : n = 0
    · subst hn; simp
    · simp [HahnSeries.coeff_one, hn]
  map_mul' x y := HahnSeries.map_mul φ.toNonUnitalRingHom
  map_zero' := by ext n; change φ 0 = 0; exact map_zero φ
  map_add' x y := HahnSeries.map_add φ.toAddMonoidHom

theorem evalDiv_mapDiv_inf {F L : Type*} [Field F] [Field L]
    [Fact ((13 : F) ≠ 0)] [Fact ((13 : L) ≠ 0)] (φ : F →+* L)
    (f : (Stage2.QfFuncField F)ˣ) (p : Stage2.InfPlace) :
    Stage2.evalDiv (mapFuncFieldUnit φ f) (Stage2.mapDiv φ (Finsupp.single (Stage2.Place.inf p) 1)) =
      φ (Stage2.normRes (Stage2.Place.inf p) f.val) := by
  have hmap_inf : Stage2.mapDiv φ (Finsupp.single (Stage2.Place.inf p) 1) =
      Finsupp.single (Stage2.Place.inf p) 1 := by
    cases p
    · rw [← Stage2.ptPlace_P0 F, Stage2.mapDiv_ptPlace, ← Stage2.ptPlace_P0 L]
      congr 2; apply Quotient.sound
      exact ⟨1, one_ne_zero, by simp [Stage2.mapPt, Stage2.P0_pt, Stage2.mkPt],
        by simp [Stage2.mapPt, Stage2.P0_pt, Stage2.mkPt],
        by simp [Stage2.mapPt, Stage2.P0_pt, Stage2.mkPt]⟩
    · rw [← Stage2.ptPlace_P1 F, Stage2.mapDiv_ptPlace, ← Stage2.ptPlace_P1 L]
      congr 2; apply Quotient.sound
      exact ⟨1, one_ne_zero, by simp [Stage2.mapPt, Stage2.P1_pt, Stage2.mkPt],
        by simp [Stage2.mapPt, Stage2.P1_pt, Stage2.mkPt],
        by simp [Stage2.mapPt, Stage2.P1_pt, Stage2.mkPt]⟩
    · rw [← Stage2.ptPlace_P2 F, Stage2.mapDiv_ptPlace, ← Stage2.ptPlace_P2 L]
      congr 2; apply Quotient.sound
      exact ⟨1, one_ne_zero, by simp [Stage2.mapPt, Stage2.P2_pt, Stage2.mkPt],
        by simp [Stage2.mapPt, Stage2.P2_pt, Stage2.mkPt],
        by simp [Stage2.mapPt, Stage2.P2_pt, Stage2.mkPt]⟩
  rw [hmap_inf, Stage2.evalDiv_single, zpow_one]
  have hinf_comm : ∀ x : Stage2.QfFuncField F,
      Stage2.infEmb L p (mapFuncField φ x) = mapLaurent φ (Stage2.infEmb F p x) := by
    have haff : ∀ a : Stage2.QfAffRing F,
        Stage2.infEmb L p (mapFuncField φ (algebraMap (Stage2.QfAffRing F) (Stage2.QfFuncField F) a)) =
          mapLaurent φ (Stage2.infEmb F p (algebraMap (Stage2.QfAffRing F) (Stage2.QfFuncField F) a)) := by
      intro a
      rw [mapFuncField_algebraMap]
      have h1 : (Stage2.infEmb L p).comp ((algebraMap (Stage2.QfAffRing L) (Stage2.QfFuncField L)).comp (mapAffRing φ)) =
          (mapLaurent φ).comp ((Stage2.infEmb F p).comp (algebraMap (Stage2.QfAffRing F) (Stage2.QfFuncField F))) := by
        apply AdjoinRoot.ringHom_ext
        · refine Polynomial.ringHom_ext (fun c => ?_) ?_
          · simp only [RingHom.comp_apply]
            have hL1 : mapAffRing φ (AdjoinRoot.of (Stage2.qfPolyY F) (Polynomial.C c)) =
                algebraMap L (Stage2.QfAffRing L) (φ c) := by
              rw [mapAffRing_of, Polynomial.map_C]; rfl
            have hF1 : AdjoinRoot.of (Stage2.qfPolyY F) (Polynomial.C c) =
                algebraMap F (Stage2.QfAffRing F) c := rfl
            rw [hL1, hF1, ← IsScalarTower.algebraMap_apply L (Stage2.QfAffRing L) (Stage2.QfFuncField L),
              ← IsScalarTower.algebraMap_apply F (Stage2.QfAffRing F) (Stage2.QfFuncField F),
              Stage2.infEmb_algebraMap_F, Stage2.infEmb_algebraMap_F]
            ext n; change (HahnSeries.single (0 : ℤ) (φ c)).coeff n = φ ((HahnSeries.single (0 : ℤ) c).coeff n)
            rw [HahnSeries.coeff_single, HahnSeries.coeff_single]; split_ifs <;> simp
          · simp only [RingHom.comp_apply]
            have hL1 : mapAffRing φ (AdjoinRoot.of (Stage2.qfPolyY F) Polynomial.X) = Stage2.affY L :=
              mapAffRing_affY φ
            rw [hL1]
            change Stage2.infEmb L p (algebraMap (Stage2.QfAffRing L) (Stage2.QfFuncField L) (Stage2.affY L)) =
              mapLaurent φ (Stage2.infEmb F p (algebraMap (Stage2.QfAffRing F) (Stage2.QfFuncField F) (Stage2.affY F)))
            rw [Stage2.infEmb_affY, Stage2.infEmb_affY]
            ext n
            change (HahnSeries.single (-1 : ℤ) (1 : L)).coeff n = φ ((HahnSeries.single (-1 : ℤ) (1 : F)).coeff n)
            rw [HahnSeries.coeff_single, HahnSeries.coeff_single]; split_ifs <;> simp
        · simp only [RingHom.comp_apply]
          have hL1 : mapAffRing φ (AdjoinRoot.root (Stage2.qfPolyY F)) = Stage2.affX L :=
            mapAffRing_affX φ
          rw [hL1]
          change Stage2.infEmb L p (algebraMap (Stage2.QfAffRing L) (Stage2.QfFuncField L) (Stage2.affX L)) =
            mapLaurent φ (Stage2.infEmb F p (algebraMap (Stage2.QfAffRing F) (Stage2.QfFuncField F) (Stage2.affX F)))
          rw [Stage2.infEmb_affX, Stage2.infEmb_affX]
          have hps : ∀ s : PowerSeries ℤ, Stage2.psIntToLaurent L s = mapLaurent φ (Stage2.psIntToLaurent F s) := fun s => by
            ext n; cases n with
            | ofNat k =>
              change (Stage2.psIntToLaurent L s).coeff (k : ℤ) = φ ((Stage2.psIntToLaurent F s).coeff (k : ℤ))
              rw [Stage2.psIntToLaurent_coeff_ofNat, Stage2.psIntToLaurent_coeff_ofNat, map_intCast]
            | negSucc k =>
              change (Stage2.psIntToLaurent L s).coeff (-(k + 1 : ℕ)) =
                φ ((Stage2.psIntToLaurent F s).coeff (-(k + 1 : ℕ)))
              rw [Stage2.psIntToLaurent_coeff_neg F s (by omega),
                Stage2.psIntToLaurent_coeff_neg L s (by omega), map_zero]
          have htinv : Stage2.laurentTInv L = mapLaurent φ (Stage2.laurentTInv F) := by
            ext n
            change (HahnSeries.single (-1 : ℤ) (1 : L)).coeff n = φ ((HahnSeries.single (-1 : ℤ) (1 : F)).coeff n)
            rw [HahnSeries.coeff_single, HahnSeries.coeff_single]; split_ifs <;> simp
          have ht : Stage2.laurentT L = mapLaurent φ (Stage2.laurentT F) := by
            ext n
            change (HahnSeries.single (1 : ℤ) (1 : L)).coeff n = φ ((HahnSeries.single (1 : ℤ) (1 : F)).coeff n)
            rw [HahnSeries.coeff_single, HahnSeries.coeff_single]; split_ifs <;> simp
          cases p <;> simp [Stage2.infAlpha, hps, htinv, ht, map_add, map_mul, map_pow, map_one]
      exact congrArg (fun h => h a) h1
    intro x
    obtain ⟨num, den, _, rfl⟩ := IsFractionRing.div_surjective (Stage2.QfAffRing F) x
    rw [map_div₀, map_div₀, map_div₀, map_div₀, haff num, haff den]
  change (Stage2.infEmb L p (mapFuncField φ f.val)).coeff 0 = φ ((Stage2.infEmb F p f.val).coeff 0)
  rw [hinf_comm f.val]; rfl

private noncomputable def baseChangeToT {F L : Type*} [Field F] [Field L] [Algebra F L]
    (w : IsDedekindDomain.HeightOneSpectrum (Stage2.QfAffRing F)) :
    Stage2.QfAffRing L →+* TensorProduct F L (Stage2.QfAffRing F ⧸ w.asIdeal) := by
  let R_F := Stage2.QfAffRing F ⧸ w.asIdeal
  let T := TensorProduct F L R_F
  let toT_Y : Polynomial L →+* T :=
    Polynomial.eval₂RingHom
      ((Algebra.TensorProduct.includeLeft : L →ₐ[F] T).toRingHom)
      ((1 : L) ⊗ₜ[F] Ideal.Quotient.mk w.asIdeal (Stage2.affY F))
  have htoT_qf : Polynomial.eval₂ toT_Y
      ((1 : L) ⊗ₜ[F] Ideal.Quotient.mk w.asIdeal (Stage2.affX F)) (Stage2.qfPolyY L) = 0 := by
    have hC : ∀ c : L, toT_Y (Polynomial.C c) = (Algebra.TensorProduct.includeLeft : L →ₐ[F] T) c :=
      fun c => Polynomial.eval₂_C _ _
    have hX : toT_Y Polynomial.X = (1 : L) ⊗ₜ[F] Ideal.Quotient.mk w.asIdeal (Stage2.affY F) :=
      Polynomial.eval₂_X _ _
    conv_lhs => arg 3; unfold Stage2.qfPolyY
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_neg,
      Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      Polynomial.eval₂_one, Polynomial.eval₂_ofNat, map_add, map_sub, map_neg, map_mul, map_pow,
      map_one, map_ofNat, hX]
    have hqF : qfPoly (Ideal.Quotient.mk w.asIdeal (Stage2.affX F))
        (Ideal.Quotient.mk w.asIdeal (Stage2.affY F)) 1 = 0 := by
      rw [← map_one (Ideal.Quotient.mk w.asIdeal), ← Stage2.map_qfPoly, Stage2.qfPoly_affX_affY F, map_zero]
    have hinc := congrArg (Algebra.TensorProduct.includeRight (R := F) (A := L) (B := R_F)).toRingHom hqF
    have hmap_q := Stage2.map_qfPoly (Algebra.TensorProduct.includeRight (R := F) (A := L) (B := R_F)).toRingHom
      (Ideal.Quotient.mk w.asIdeal (Stage2.affX F)) (Ideal.Quotient.mk w.asIdeal (Stage2.affY F)) 1
    rw [hmap_q, map_zero] at hinc
    have hinc_eq : ∀ r : R_F,
        (Algebra.TensorProduct.includeRight (R := F) (A := L) (B := R_F)).toRingHom r = (1 : L) ⊗ₜ[F] r :=
      fun _ => rfl
    simp only [hinc_eq] at hinc
    have h1T : (1 : L) ⊗ₜ[F] (1 : R_F) = (1 : T) := rfl
    rw [h1T] at hinc
    unfold qfPoly at hinc
    linear_combination hinc
  exact AdjoinRoot.lift toT_Y ((1 : L) ⊗ₜ[F] Ideal.Quotient.mk w.asIdeal (Stage2.affX F)) htoT_qf

private theorem baseChangeToT_comp {F L : Type*} [Field F] [Field L] [Algebra F L]
    (w : IsDedekindDomain.HeightOneSpectrum (Stage2.QfAffRing F)) (r : Stage2.QfAffRing F) :
    baseChangeToT (L := L) w (mapAffRing (algebraMap F L) r) =
      (1 : L) ⊗ₜ[F] Ideal.Quotient.mk w.asIdeal r := by
  let φ := algebraMap F L
  let R_F := Stage2.QfAffRing F ⧸ w.asIdeal
  let T := TensorProduct F L R_F
  have heq : (baseChangeToT (L := L) w).comp (mapAffRing φ) =
      (Algebra.TensorProduct.includeRight (R := F) (A := L) (B := R_F)).toRingHom.comp
        (Ideal.Quotient.mk w.asIdeal) := by
    apply AdjoinRoot.ringHom_ext
    · refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp only [RingHom.comp_apply]
        rw [mapAffRing_of, Polynomial.map_C]
        have h1 : baseChangeToT (L := L) w (AdjoinRoot.of (Stage2.qfPolyY L) (Polynomial.C (φ c))) =
            (φ c) ⊗ₜ[F] (1 : R_F) := by
          unfold baseChangeToT; rw [AdjoinRoot.lift_of]; exact Polynomial.eval₂_C _ _
        rw [h1]
        change (φ c) ⊗ₜ[F] (1 : R_F) =
          (1 : L) ⊗ₜ[F] (Ideal.Quotient.mk w.asIdeal (algebraMap F (Stage2.QfAffRing F) c))
        have h2 : Ideal.Quotient.mk w.asIdeal (algebraMap F (Stage2.QfAffRing F) c) =
            c • (1 : R_F) := by rw [Algebra.smul_def, mul_one]; rfl
        rw [h2, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
      · simp only [RingHom.comp_apply]
        rw [mapAffRing_of, Polynomial.map_X]
        unfold baseChangeToT; rw [AdjoinRoot.lift_of]; exact Polynomial.eval₂_X _ _
    · simp only [RingHom.comp_apply]
      have hx : mapAffRing φ (AdjoinRoot.root (Stage2.qfPolyY F)) = Stage2.affX L :=
        mapAffRing_affX φ
      rw [hx]; unfold baseChangeToT; exact AdjoinRoot.lift_root _
  exact congrArg (fun h => h r) heq

/-- Canonical `L`-algebra map `QfAffRing L ⧸ (w.map (algebraMap F L)) →ₐ[L] L ⊗_F (QfAffRing F ⧸ w)`
for a finite place `w` of `Q_f / F` and an algebra structure `[Algebra F L]`. -/
noncomputable def baseChangeQuotAlg {F L : Type*} [Field F] [Field L] [Algebra F L]
    (w : IsDedekindDomain.HeightOneSpectrum (Stage2.QfAffRing F)) :
    (Stage2.QfAffRing L ⧸ Ideal.map (mapAffRing (algebraMap F L)) w.asIdeal) →ₐ[L]
      TensorProduct F L (Stage2.QfAffRing F ⧸ w.asIdeal) where
  toRingHom := Ideal.Quotient.lift (Ideal.map (mapAffRing (algebraMap F L)) w.asIdeal)
    (baseChangeToT (L := L) w) (by
      change Ideal.map (mapAffRing (algebraMap F L)) w.asIdeal ≤ RingHom.ker (baseChangeToT (L := L) w)
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      change baseChangeToT (L := L) w (mapAffRing (algebraMap F L) r) = 0
      rw [baseChangeToT_comp, Ideal.Quotient.eq_zero_iff_mem.mpr hr, TensorProduct.tmul_zero])
  commutes' c := by
    change baseChangeToT (L := L) w (AdjoinRoot.of (Stage2.qfPolyY L) (Polynomial.C c)) = _
    unfold baseChangeToT; rw [AdjoinRoot.lift_of]; exact Polynomial.eval₂_C _ _

theorem baseChangeQuotAlg_apply_mapAffRing {F L : Type*} [Field F] [Field L] [Algebra F L]
    (w : IsDedekindDomain.HeightOneSpectrum (Stage2.QfAffRing F)) (r : Stage2.QfAffRing F) :
    baseChangeQuotAlg (L := L) w
        (Ideal.Quotient.mk (Ideal.map (mapAffRing (algebraMap F L)) w.asIdeal)
          (mapAffRing (algebraMap F L) r)) =
      (1 : L) ⊗ₜ[F] Ideal.Quotient.mk w.asIdeal r :=
  baseChangeToT_comp (L := L) w r

theorem baseChangeQuotAlg_surjective {F L : Type*} [Field F] [Field L] [Algebra F L]
    (w : IsDedekindDomain.HeightOneSpectrum (Stage2.QfAffRing F)) :
    Function.Surjective (baseChangeQuotAlg (L := L) w) := by
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul c q =>
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨c • Ideal.Quotient.mk (Ideal.map (mapAffRing (algebraMap F L)) w.asIdeal)
      (mapAffRing (algebraMap F L) r), ?_⟩
    rw [map_smul, baseChangeQuotAlg_apply_mapAffRing, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy =>
    rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
    exact ⟨a + b, map_add _ a b⟩

private theorem norm_quot_ideal_eq_prod {L : Type*} [Field L] [Fact ((13 : L) ≠ 0)]
    (I : Ideal (Stage2.QfAffRing L)) (hI_ne : I ≠ ⊥) (r : Stage2.QfAffRing L) :
    let S : Finset (IsDedekindDomain.HeightOneSpectrum (Stage2.QfAffRing L)) :=
      (Ideal.finite_factors (by rwa [Ideal.zero_eq_bot])).toFinset
    Algebra.norm L (Ideal.Quotient.mk I r) =
      ∏ u ∈ S, (Algebra.norm L (Ideal.Quotient.mk u.asIdeal r)) ^ (multiplicity u.asIdeal I) := by
  intro S
  have hfd_I : Module.Finite L (Stage2.QfAffRing L ⧸ I) :=
    Stage2.qfAffRing_quot_finite_of_ne_bot I hI_ne
  let J : ↥S → Ideal (Stage2.QfAffRing L) := fun u => u.1.asIdeal ^ multiplicity u.1.asIdeal I
  have hcop : Pairwise (Function.onFun IsCoprime J) := by
    intro u1 u2 hne
    have hne' : u1.1 ≠ u2.1 := fun h => hne (Subtype.ext h)
    have hm1 := Ring.DimensionLEOne.maximalOfPrime u1.1.ne_bot u1.1.isPrime
    have hm2 := Ring.DimensionLEOne.maximalOfPrime u2.1.ne_bot u2.1.isPrime
    have h12 : IsCoprime u1.1.asIdeal u2.1.asIdeal :=
      Ideal.isCoprime_iff_sup_eq.mpr (hm1.coprime_of_ne hm2
        (fun h => hne' (IsDedekindDomain.HeightOneSpectrum.ext h)))
    exact h12.pow
  have hprod_I : ∏ u ∈ S, u.asIdeal ^ multiplicity u.asIdeal I = I := by
    conv_rhs => rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity hI_ne]
    exact (finprod_eq_prod_of_mulSupport_subset
      (f := fun u : IsDedekindDomain.HeightOneSpectrum (Stage2.QfAffRing L) =>
        u.asIdeal ^ multiplicity u.asIdeal I)
      (fun u hu => by
        rw [Function.mem_mulSupport] at hu
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        by_contra hnd; apply hu; rw [multiplicity_eq_zero_of_not_dvd hnd, pow_zero])).symm
  have hinf_eq : I = ⨅ u : ↥S, J u := by
    rw [← hprod_I, Stage2.finset_prod_eq_iInf_of_pairwise_isCoprime]
    · simp only [J, iInf_subtype]
    · intro u1 hu1 u2 hu2 hne
      exact hcop (i := ⟨u1, hu1⟩) (j := ⟨u2, hu2⟩) (fun h => hne (congrArg Subtype.val h))
  let e1 : (Stage2.QfAffRing L ⧸ I) ≃+* (Stage2.QfAffRing L ⧸ ⨅ u : ↥S, J u) :=
    Ideal.quotEquivOfEq hinf_eq
  let e2 := Ideal.quotientInfRingEquivPiQuotient J hcop
  let eCRT : (Stage2.QfAffRing L ⧸ I) ≃ₐ[L] (∀ u : ↥S, Stage2.QfAffRing L ⧸ J u) :=
    { toRingEquiv := e1.trans e2
      commutes' := fun _ => by funext _; rfl }
  have _ : ∀ u : ↥S, Module.Finite L (Stage2.QfAffRing L ⧸ J u) :=
    fun u => Stage2.qfAffRing_quot_finite_of_ne_bot _ (pow_ne_zero _ u.1.ne_bot)
  rw [← Stage2.norm_algEquiv eCRT, Stage2.norm_pi_eq_prod]
  have h1 : ∏ u : ↥S, Algebra.norm L (eCRT (Ideal.Quotient.mk I r) u) =
      ∏ u ∈ S.attach, (Algebra.norm L (Ideal.Quotient.mk u.1.asIdeal r)) ^ (multiplicity u.1.asIdeal I) := by
    refine Finset.prod_congr rfl fun u _ => ?_
    change Algebra.norm L (Ideal.Quotient.mk (u.1.asIdeal ^ multiplicity u.1.asIdeal I) r) = _
    exact Stage2.norm_quot_pow_eq_pow u.1 (multiplicity u.1.asIdeal I) r
  rw [h1, Finset.prod_attach S
    (fun u => (Algebra.norm L (Ideal.Quotient.mk u.asIdeal r)) ^ (multiplicity u.asIdeal I))]

private theorem norm_mul_inv_eq_div {K E : Type*} [Field K] [Field E] [Algebra K E] [Module.Finite K E]
    (x y : E) (hy : y ≠ 0) : Algebra.norm K (x * y⁻¹) = Algebra.norm K x / Algebra.norm K y := by
  have hny : Algebra.norm K y ≠ 0 := by
    intro h0
    have h1 := congrArg (Algebra.norm K) (mul_inv_cancel₀ hy)
    rw [map_mul, map_one, h0, zero_mul] at h1; exact zero_ne_one h1
  apply eq_div_of_mul_eq hny
  rw [← map_mul, mul_assoc, inv_mul_cancel₀ hy, mul_one]

theorem evalDiv_mapDiv_fin {F L : Type*} [Field F] [Field L]
    [Fact ((13 : F) ≠ 0)] [Fact ((13 : L) ≠ 0)] (φ : F →+* L)
    (f : (Stage2.QfFuncField F)ˣ)
    (w : IsDedekindDomain.HeightOneSpectrum (Stage2.QfAffRing F))
    (hv : Stage2.ordAt (Stage2.Place.fin w) f = 0) :
    Stage2.evalDiv (mapFuncFieldUnit φ f) (Stage2.mapDiv φ (Finsupp.single (Stage2.Place.fin w) 1)) =
      φ (Stage2.normRes (Stage2.Place.fin w) f.val) := by
  have hmax : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
  have hfd_w : Module.Finite F (Stage2.QfAffRing F ⧸ w.asIdeal) :=
    Stage2.qfAffRing_quot_finite w.asIdeal
  obtain ⟨a, b, hb_not, hbf⟩ := Stage2.exists_denom_notMem_of_ordAt_fin_nonneg w (fun hf0 => by
    have hu : Units.mk0 f.val hf0 = f := by ext; rfl
    rw [hu, hv])
  let I : Ideal (Stage2.QfAffRing L) := Ideal.map (mapAffRing φ) w.asIdeal
  have hI_ne : I ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff w.asIdeal).mp w.ne_bot
    intro hbot
    have hmem : mapAffRing φ x ∈ (⊥ : Ideal (Stage2.QfAffRing L)) :=
      hbot ▸ Ideal.mem_map_of_mem (mapAffRing φ) hx
    exact hx0 (mapAffRing_injective φ (hmem.trans (map_zero _).symm))
  have hfd_I : Module.Finite L (Stage2.QfAffRing L ⧸ I) :=
    Stage2.qfAffRing_quot_finite_of_ne_bot I hI_ne
  letI : Algebra F L := φ.toAlgebra
  let R_F := Stage2.QfAffRing F ⧸ w.asIdeal
  let T := TensorProduct F L R_F
  -- Step 1: `finrank L (QfAffRing L ⧸ I) = finrank F R_F`!
  have hfin_ge : Module.finrank F R_F ≤ Module.finrank L (Stage2.QfAffRing L ⧸ I) := by
    have hle := LinearMap.finrank_le_finrank_of_surjective
      (f := (baseChangeQuotAlg (L := L) w).toLinearMap) (baseChangeQuotAlg_surjective (L := L) w)
    rwa [Module.finrank_baseChange] at hle
  have hfin_le : Module.finrank L (Stage2.QfAffRing L ⧸ I) ≤ Module.finrank F R_F := by
    let bW := Module.finBasis F R_F
    let lift : Fin (Module.finrank F R_F) → Stage2.QfAffRing F :=
      fun i => Classical.choose (Ideal.Quotient.mk_surjective (bW i))
    have hlift : ∀ i, Ideal.Quotient.mk w.asIdeal (lift i) = bW i :=
      fun i => Classical.choose_spec (Ideal.Quotient.mk_surjective (bW i))
    let sp := Submodule.span L (Set.range fun i => Ideal.Quotient.mk I (mapAffRing φ (lift i)))
    have hgen_F : ∀ r : Stage2.QfAffRing F, Ideal.Quotient.mk I (mapAffRing φ r) ∈ sp := by
      intro r
      let s := ∑ i, bW.repr (Ideal.Quotient.mk w.asIdeal r) i • lift i
      have hr_sub : r - s ∈ w.asIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
        conv_lhs => rw [← bW.sum_repr (Ideal.Quotient.mk w.asIdeal r)]
        dsimp only [s]; rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, hlift i]; rfl
      have hmk_eq : Ideal.Quotient.mk I (mapAffRing φ r) = Ideal.Quotient.mk I (mapAffRing φ s) := by
        rw [← sub_eq_zero, ← map_sub, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem (mapAffRing φ) hr_sub
      rw [hmk_eq]
      simp only [s, map_sum, Algebra.smul_def, map_mul, mapAffRing_algebraMap]
      refine Submodule.sum_mem _ fun i _ => ?_
      have hsm : Ideal.Quotient.mk I (algebraMap L (Stage2.QfAffRing L)
            (φ (bW.repr (Ideal.Quotient.mk w.asIdeal r) i))) *
          Ideal.Quotient.mk I (mapAffRing φ (lift i)) =
          φ (bW.repr (Ideal.Quotient.mk w.asIdeal r) i) •
            Ideal.Quotient.mk I (mapAffRing φ (lift i)) := by
        rw [Algebra.smul_def]; rfl
      rw [hsm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hsp_top : sp = ⊤ := by
      rw [eq_top_iff]
      intro q _
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      let pbL := AdjoinRoot.powerBasis' (Stage2.qfPolyY_monic L)
      have hgenL : pbL.gen = Stage2.affX L := AdjoinRoot.powerBasis'_gen (Stage2.qfPolyY_monic L)
      rw [← pbL.basis.sum_repr r, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [pbL.basis_eq_pow, hgenL, Algebra.smul_def]
      set p := pbL.basis.repr r i
      rw [Polynomial.as_sum_range_C_mul_X_pow p]
      change Ideal.Quotient.mk I (AdjoinRoot.of (Stage2.qfPolyY L)
        (∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff k) * Polynomial.X ^ k) *
        (Stage2.affX L) ^ i.1) ∈ sp
      rw [map_sum, Finset.sum_mul, map_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow, map_mul, map_pow, mul_assoc]
      have hsm : Ideal.Quotient.mk I (AdjoinRoot.of (Stage2.qfPolyY L) (Polynomial.C (p.coeff k))) *
          ((Ideal.Quotient.mk I (AdjoinRoot.of (Stage2.qfPolyY L) Polynomial.X)) ^ k *
            (Ideal.Quotient.mk I (Stage2.affX L)) ^ i.1) =
          (p.coeff k) • Ideal.Quotient.mk I
            ((AdjoinRoot.of (Stage2.qfPolyY L) Polynomial.X) ^ k * (Stage2.affX L) ^ i.1) := by
        rw [Algebra.smul_def, map_mul, map_pow, map_pow]; rfl
      rw [hsm]
      refine Submodule.smul_mem _ _ ?_
      have hm : (AdjoinRoot.of (Stage2.qfPolyY L) Polynomial.X) ^ k * (Stage2.affX L) ^ i.1 =
          mapAffRing φ ((Stage2.affY F) ^ k * (Stage2.affX F) ^ i.1) := by
        rw [map_mul, map_pow, map_pow, mapAffRing_affY, mapAffRing_affX]; rfl
      rw [hm]; exact hgen_F _
    have h1 : Module.finrank L (Stage2.QfAffRing L ⧸ I) ≤
        Fintype.card (Fin (Module.finrank F R_F)) := by
      rw [← finrank_top (R := L) (M := Stage2.QfAffRing L ⧸ I), ← hsp_top]
      exact (finrank_span_le_card (R := L) _).trans (by
        rw [Set.toFinset_card]; exact Fintype.card_range_le _)
    simpa using h1
  have hfin_eq : Module.finrank L (Stage2.QfAffRing L ⧸ I) = Module.finrank F R_F :=
    le_antisymm hfin_le hfin_ge
  -- Step 2: `mapDiv φ (single (fin w) 1) = idealDiv I hI_ne` via `le_of_homSpace_le`!
  have hmap_w : Stage2.mapDiv φ (Finsupp.single (Stage2.Place.fin w) 1) = Stage2.idealDiv I hI_ne := by
    let E1 : Stage2.Div F := Finsupp.single (Stage2.Place.fin w) 1
    have hE1_nn : 0 ≤ E1 := Finsupp.single_nonneg.mpr (by norm_num)
    have hE1_eq : E1 = Stage2.idealDiv w.asIdeal w.ne_bot := (Stage2.idealDiv_prime w).symm
    have hdeg_I : Stage2.degDiv (Stage2.idealDiv I hI_ne) = Stage2.degDiv E1 := by
      rw [Stage2.degDiv_idealDiv_eq_finrank hI_ne, hfin_eq, Stage2.degDiv_single, mul_one]; rfl
    let d : ℕ := 2 * (Stage2.degDiv E1).toNat + 3
    have hsub : Stage2.specSubspace F φ d (Stage2.homSpace d E1) ≤
        Stage2.homSpace d (Stage2.idealDiv I hI_ne) := by
      rw [Stage2.specSubspace, Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      change Stage2.mapV d φ v ∈ Stage2.homSpace d (Stage2.idealDiv I hI_ne)
      rw [Stage2.mem_homSpace_idealDiv_iff]
      have hv_hom : v ∈ Stage2.homSpace d (Stage2.idealDiv w.asIdeal w.ne_bot) := by
        have h1 : Stage2.mapV d (algebraMap F F) v ∈ Stage2.homSpace d E1 := hv
        have hmap_id : Stage2.mapV d (algebraMap F F) v = v := by ext m; rfl
        rw [hE1_eq, hmap_id] at h1; exact h1
      rw [Stage2.mem_homSpace_idealDiv_iff] at hv_hom
      rw [← mapAffRing_toAffFunc]
      exact Ideal.mem_map_of_mem (mapAffRing φ) hv_hom
    have hsp_eq := Stage2.specSubspace_homSpace_eq (R := F) (K := F) φ hE1_nn
      (by omega : (Stage2.degDiv E1).toNat + 3 ≤ d)
    rw [← Stage2.specDiv_of_nonneg (R := F) (K := F) φ hE1_nn] at hsp_eq
    have hhom_le : Stage2.homSpace d (Stage2.mapDiv φ E1) ≤ Stage2.homSpace d (Stage2.idealDiv I hI_ne) := by
      change Stage2.homSpace d (Stage2.specDiv F φ E1) ≤ _; rw [← hsp_eq]; exact hsub
    have hI_le : Stage2.idealDiv I hI_ne ≤ Stage2.mapDiv φ E1 :=
      le_of_homSpace_le (mapDiv_nonneg φ hE1_nn) (Stage2.idealDiv_nonneg hI_ne)
        (by rw [Stage2.degDiv_mapDiv, hdeg_I]; omega) hhom_le
    exact (Stage2.eq_of_le_of_degDiv_eq hI_le (by rw [hdeg_I, Stage2.degDiv_mapDiv])).symm
  rw [hmap_w]
  -- Step 3: `eIso : QfAffRing L ⧸ I ≃ₐ[L] T` implies `norm_L(mapAffRing φ r) = φ(norm_F(r))`!
  have hfinT : Module.finrank L (Stage2.QfAffRing L ⧸ I) = Module.finrank L T := by
    rw [Module.finrank_baseChange, hfin_eq]
  let eIso : (Stage2.QfAffRing L ⧸ I) ≃ₐ[L] T :=
    AlgEquiv.ofBijective (baseChangeQuotAlg (L := L) w)
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := (baseChangeQuotAlg (L := L) w).toLinearMap) hfinT).mpr (baseChangeQuotAlg_surjective (L := L) w),
       baseChangeQuotAlg_surjective (L := L) w⟩
  have hnorm_map : ∀ r : Stage2.QfAffRing F,
      Algebra.norm L (Ideal.Quotient.mk I (mapAffRing φ r)) =
        φ (Algebra.norm F (Ideal.Quotient.mk w.asIdeal r)) := by
    intro r
    rw [← Stage2.norm_algEquiv eIso]
    have he_r : eIso (Ideal.Quotient.mk I (mapAffRing φ r)) = (1 : L) ⊗ₜ[F] Ideal.Quotient.mk w.asIdeal r :=
      baseChangeQuotAlg_apply_mapAffRing (L := L) w r
    rw [he_r]
    let bR := Module.finBasis F R_F
    let bT := bR.baseChange L
    rw [Algebra.norm_eq_matrix_det bT, Algebra.norm_eq_matrix_det bR, RingHom.map_det]
    congr 1; ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
      Algebra.leftMulMatrix_eq_repr_mul]
    simp only [bT, Module.Basis.baseChange_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      Module.Basis.baseChange_repr_tmul]
    rw [Algebra.smul_def, mul_one]; rfl
  -- Step 4: CRT decomposition `norm_L(mk I r) = ∏ u ∈ S, norm_L(mk u r)^{e_u}`!
  let S : Finset (IsDedekindDomain.HeightOneSpectrum (Stage2.QfAffRing L)) :=
    (Ideal.finite_factors (by rwa [Ideal.zero_eq_bot])).toFinset
  have hnorm_crt : ∀ r : Stage2.QfAffRing L,
      Algebra.norm L (Ideal.Quotient.mk I r) =
        ∏ u ∈ S, (Algebra.norm L (Ideal.Quotient.mk u.asIdeal r)) ^ (multiplicity u.asIdeal I) :=
    fun r => norm_quot_ideal_eq_prod I hI_ne r
  -- Step 5: Match `evalDiv (mapFuncFieldUnit φ f) (idealDiv I)` to `φ (normRes w f)`!
  have hb_not_u : ∀ u ∈ S, mapAffRing φ b ∉ u.asIdeal := by
    intro u hu hbu
    have hm_pos : 1 ≤ multiplicity u.asIdeal I := by
      have hd := (Set.Finite.mem_toFinset _).mp hu
      have hfin := FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime u.ne_bot u.isPrime)
        (by rwa [Ideal.zero_eq_bot])
      exact (hfin.pow_dvd_iff_le_multiplicity).mp (by rw [pow_one]; exact hd)
    have hnorm_0 : Algebra.norm L (Ideal.Quotient.mk I (mapAffRing φ b)) = 0 := by
      rw [hnorm_crt]
      refine Finset.prod_eq_zero hu ?_
      have _ : Module.Finite L (Stage2.QfAffRing L ⧸ u.asIdeal) :=
        Stage2.qfAffRing_quot_finite u.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hbu, Algebra.norm_zero, zero_pow (by omega)]
    rw [hnorm_map b] at hnorm_0
    have hb_unit : Ideal.Quotient.mk w.asIdeal b ≠ 0 := by
      rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]; exact hb_not
    let _ : Field R_F := Ideal.Quotient.field w.asIdeal
    have hnb_ne : Algebra.norm F (Ideal.Quotient.mk w.asIdeal b) ≠ 0 := by
      intro h0
      have hinv := congrArg (Algebra.norm F) (mul_inv_cancel₀ hb_unit)
      rw [map_mul, map_one, h0, zero_mul] at hinv; exact zero_ne_one hinv
    exact hnb_ne (φ.injective (hnorm_0.trans (map_zero φ).symm))
  have hres_F : Stage2.normRes (Stage2.Place.fin w) f.val =
      Algebra.norm F (Ideal.Quotient.mk w.asIdeal a) /
      Algebra.norm F (Ideal.Quotient.mk w.asIdeal b) := by
    let _ : Field R_F := Ideal.Quotient.field w.asIdeal
    have hr := Stage2.resAtFin_eq_of_mul w hb_not hbf
    change Algebra.norm F (Stage2.resAtFin w f.val) = _
    rw [hr]
    exact norm_mul_inv_eq_div _ _ (by rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]; exact hb_not)
  have hres_L : ∀ u ∈ S,
      Stage2.normRes (Stage2.Place.fin u) (mapFuncField φ f.val) =
        Algebra.norm L (Ideal.Quotient.mk u.asIdeal (mapAffRing φ a)) /
        Algebra.norm L (Ideal.Quotient.mk u.asIdeal (mapAffRing φ b)) := by
    intro u hu
    have hmax_u := Ring.DimensionLEOne.maximalOfPrime u.ne_bot u.isPrime
    let _ : Field (Stage2.QfAffRing L ⧸ u.asIdeal) := Ideal.Quotient.field u.asIdeal
    have _ : Module.Finite L (Stage2.QfAffRing L ⧸ u.asIdeal) := Stage2.qfAffRing_quot_finite u.asIdeal
    have hbfL : algebraMap (Stage2.QfAffRing L) (Stage2.QfFuncField L) (mapAffRing φ b) *
        mapFuncField φ f.val =
        algebraMap (Stage2.QfAffRing L) (Stage2.QfFuncField L) (mapAffRing φ a) := by
      rw [← mapFuncField_algebraMap, ← mapFuncField_algebraMap, ← map_mul, hbf]
    have hr := Stage2.resAtFin_eq_of_mul u (hb_not_u u hu) hbfL
    change Algebra.norm L (Stage2.resAtFin u (mapFuncField φ f.val)) = _
    rw [hr]
    exact norm_mul_inv_eq_div _ _
      (by rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]; exact hb_not_u u hu)
  have hsupp_I : (Stage2.idealDiv I hI_ne).support = S.image Stage2.Place.fin := by
    ext p
    cases p with
    | inr q => simp [Stage2.idealDiv_apply_inf, Stage2.Place.fin]
    | inl u =>
      simp only [Finsupp.mem_support_iff, Stage2.idealDiv_apply_fin, Nat.cast_ne_zero,
        Finset.mem_image]
      constructor
      · intro hm
        refine ⟨u, ?_, rfl⟩
        rw [Set.Finite.mem_toFinset]
        by_contra hnd; exact hm (multiplicity_eq_zero_of_not_dvd hnd)
      · rintro ⟨u', hu', hu_eq⟩
        have heq := Sum.inl.inj hu_eq; subst heq
        have hd := (Set.Finite.mem_toFinset _).mp hu'
        have hfin := FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime u'.ne_bot u'.isPrime)
          (by rwa [Ideal.zero_eq_bot])
        have h1 := (hfin.pow_dvd_iff_le_multiplicity).mp (by rw [pow_one]; exact hd)
        omega
  unfold Stage2.evalDiv
  rw [hsupp_I, Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h)]
  calc ∏ u ∈ S, (Stage2.normRes (Stage2.Place.fin u) (mapFuncField φ f.val)) ^
          ((Stage2.idealDiv I hI_ne) (Stage2.Place.fin u))
      = ∏ u ∈ S, (Algebra.norm L (Ideal.Quotient.mk u.asIdeal (mapAffRing φ a)) /
          Algebra.norm L (Ideal.Quotient.mk u.asIdeal (mapAffRing φ b))) ^
          (multiplicity u.asIdeal I) := by
        refine Finset.prod_congr rfl fun u hu => ?_
        rw [Stage2.idealDiv_apply_fin, zpow_natCast, hres_L u hu]
    _ = (∏ u ∈ S, (Algebra.norm L (Ideal.Quotient.mk u.asIdeal (mapAffRing φ a))) ^
          (multiplicity u.asIdeal I)) /
        (∏ u ∈ S, (Algebra.norm L (Ideal.Quotient.mk u.asIdeal (mapAffRing φ b))) ^
          (multiplicity u.asIdeal I)) := by
        simp only [div_pow, Finset.prod_div_distrib]
    _ = Algebra.norm L (Ideal.Quotient.mk I (mapAffRing φ a)) /
        Algebra.norm L (Ideal.Quotient.mk I (mapAffRing φ b)) := by
        rw [← hnorm_crt, ← hnorm_crt]
    _ = φ (Algebra.norm F (Ideal.Quotient.mk w.asIdeal a)) /
        φ (Algebra.norm F (Ideal.Quotient.mk w.asIdeal b)) := by
        rw [hnorm_map a, hnorm_map b]
    _ = φ (Stage2.normRes (Stage2.Place.fin w) f.val) := by
        rw [hres_F, map_div₀]

/-- Base change preserves `evalDiv`: `evalDiv (mapFuncFieldUnit φ f) (mapDiv φ D) = φ (evalDiv f D)`. -/
theorem evalDiv_mapDiv {F L : Type*} [Field F] [Field L]
    [Fact ((13 : F) ≠ 0)] [Fact ((13 : L) ≠ 0)] (φ : F →+* L)
    (f : (Stage2.QfFuncField F)ˣ) {D : Stage2.Div F}
    (hdisj : Disjoint (Stage2.divFuncRaw f).support D.support) :
    Stage2.evalDiv (mapFuncFieldUnit φ f) (Stage2.mapDiv φ D) = φ (Stage2.evalDiv f D) := by
  have hsingle : ∀ v : Stage2.Place F, Stage2.ordAt v f = 0 →
      Stage2.evalDiv (mapFuncFieldUnit φ f) (Stage2.mapDiv φ (Finsupp.single v 1)) =
        φ (Stage2.normRes v f.val) := by
    intro v hv
    cases v with
    | inl w => exact evalDiv_mapDiv_fin φ f w hv
    | inr p => exact evalDiv_mapDiv_inf φ f p
  induction D using Finsupp.induction with
  | zero => simp [Stage2.evalDiv_zero]
  | single_add v m D' hv_not hm ih =>
    have hsupp_eq : (Finsupp.single v m + D').support = insert v D'.support := by
      ext u
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert]
      by_cases huv : v = u
      · subst huv
        have hD'v : D' v = 0 := Finsupp.notMem_support_iff.mp hv_not
        simp [hD'v, hm]
      · simp [huv, Ne.symm huv]
    have hv_disj : v ∉ (Stage2.divFuncRaw f).support :=
      Finset.disjoint_right.mp hdisj (hsupp_eq ▸ Finset.mem_insert_self v D'.support)
    have hvf : Stage2.ordAt v f = 0 := by
      simpa [Stage2.divFuncRaw_apply] using Finsupp.notMem_support_iff.mp hv_disj
    have hsupp_s : (Finsupp.single v m).support = {v} := by
      ext u; simp [hm, eq_comm]
    have hsupp_1 : (Finsupp.single v (1 : ℤ)).support = {v} := by
      ext u; simp [eq_comm]
    have hdisj_s : Disjoint (Stage2.divFuncRaw f).support (Finsupp.single v m).support := by
      rw [hsupp_s, Finset.disjoint_singleton_right]; exact hv_disj
    have hdisj_D' : Disjoint (Stage2.divFuncRaw f).support D'.support :=
      Disjoint.mono_right (fun u hu => hsupp_eq ▸ Finset.mem_insert_of_mem hu) hdisj
    have hord_s : ∀ u ∈ (Finsupp.single v m).support, Stage2.ordAt u f = 0 := fun u hu => by
      rw [hsupp_s, Finset.mem_singleton] at hu; subst hu; exact hvf
    have hord_D' : ∀ u ∈ D'.support, Stage2.ordAt u f = 0 := fun u hu => by
      have hnot := Finset.disjoint_right.mp hdisj_D' hu
      simpa [Stage2.divFuncRaw_apply] using Finsupp.notMem_support_iff.mp hnot
    have hord_sL : ∀ u ∈ (Stage2.mapDiv φ (Finsupp.single v m)).support,
        Stage2.ordAt u (mapFuncFieldUnit φ f) = 0 := fun u hu => by
      have hdisjL := disjoint_mapDiv φ hdisj_s
      rw [mapDiv_divFuncRaw φ f] at hdisjL
      simpa [Stage2.divFuncRaw_apply] using Finsupp.notMem_support_iff.mp
        (Finset.disjoint_right.mp hdisjL hu)
    have hord_D'L : ∀ u ∈ (Stage2.mapDiv φ D').support,
        Stage2.ordAt u (mapFuncFieldUnit φ f) = 0 := fun u hu => by
      have hdisjL := disjoint_mapDiv φ hdisj_D'
      rw [mapDiv_divFuncRaw φ f] at hdisjL
      simpa [Stage2.divFuncRaw_apply] using Finsupp.notMem_support_iff.mp
        (Finset.disjoint_right.mp hdisjL hu)
    have hs1 : Finsupp.single v m = m • Finsupp.single v (1 : ℤ) := by
      ext u; simp [Finsupp.single_apply]
    have hord_1L : ∀ u ∈ (Stage2.mapDiv φ (Finsupp.single v 1)).support,
        Stage2.ordAt u (mapFuncFieldUnit φ f) = 0 := fun u hu => by
      have hd1 : Disjoint (Stage2.divFuncRaw f).support (Finsupp.single v (1 : ℤ)).support := by
        rw [hsupp_1, Finset.disjoint_singleton_right]; exact hv_disj
      have hdisjL := disjoint_mapDiv φ hd1
      rw [mapDiv_divFuncRaw φ f] at hdisjL
      simpa [Stage2.divFuncRaw_apply] using Finsupp.notMem_support_iff.mp
        (Finset.disjoint_right.mp hdisjL hu)
    rw [map_add, Stage2.evalDiv_add _ hord_sL hord_D'L, Stage2.evalDiv_add _ hord_s hord_D',
      map_mul, ih hdisj_D', hs1, map_zsmul, Stage2.evalDiv_zsmul _ m hord_1L, hsingle v hvf,
      Stage2.evalDiv_zsmul _ m (fun u hu => by
        rw [hsupp_1, Finset.mem_singleton] at hu; subst hu; exact hvf),
      Stage2.evalDiv_single, zpow_one, map_zpow₀]

end BdmtvSplitCartan13.Stage4

end MergedPart1
