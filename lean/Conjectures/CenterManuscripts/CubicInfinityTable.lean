import Mathlib
import Conjectures.CenterManuscripts.SparseSingularEnumeration

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables over the Rationals,
§6 (v7.2, commit 6a1c1f1dbf), tex/linear.tex. This argument checks the
coefficient of every degree-three monomial after gathering sparse terms. -/

namespace CCX

noncomputable section

def poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum

def dir (l : List (ℤ × ℕ × ℕ)) (v : Option ℚ) : Prop :=
  let x : ℚ := if v.isSome then 1 else 0
  let y : ℚ := v.getD 1
  ((l.filter (fun t => t.2.1 + t.2.2 == 3)).map (fun t => (t.1 : ℚ) * x^t.2.1 * y^t.2.2)).sum = 0

def top (l : List (ℤ × ℕ × ℕ)) : Polynomial ℤ :=
  ((l.filter (fun t => t.2.1 + t.2.2 == 3)).map (fun t => Polynomial.C t.1 * Polynomial.X ^ t.2.2)).sum

private theorem top_cons (a : ℤ) (i j : ℕ) (l : List (ℤ × ℕ × ℕ)) :
    top ((a,i,j)::l) = (if i+j = 3 then Polynomial.C a * Polynomial.X ^ j else 0) + top l := by
  by_cases e : i+j = 3 <;> simp [top, List.filter_cons, e]

private theorem top_coeff (l : List (ℤ × ℕ × ℕ)) (m : Fin 2 →₀ ℕ)
    (hm : m 0 + m 1 = 3) : (poly l).coeff m = (top l).coeff (m 1) := by
  induction l with
  | nil => simp [poly, top]
  | cons t l ih =>
    rcases t with ⟨a,i,j⟩
    have ep : poly ((a,i,j)::l) = MvPolynomial.C a * MvPolynomial.X 0 ^ i *
        MvPolynomial.X 1 ^ j + poly l := by simp [poly]
    have em : Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j = m ↔
        i+j = 3 ∧ m 1 = j := by
      constructor
      · intro he
        have e0 := congrArg (fun n : Fin 2 →₀ ℕ => n 0) he
        have e1 := congrArg (fun n : Fin 2 →₀ ℕ => n 1) he
        simp at e0 e1
        omega
      · rintro ⟨e, f⟩
        ext k
        fin_cases k <;> simp <;> omega
    rw [ep, MvPolynomial.coeff_add, ih, MvPolynomial.C_mul_X_pow_eq_monomial,
      ← MvPolynomial.monomial_add_single, MvPolynomial.coeff_monomial,
      top_cons, Polynomial.coeff_add]
    by_cases e : i+j = 3 <;> simp only [em, e, true_and, false_and, if_true, if_false,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero]

theorem top_ne (l : List (ℤ × ℕ × ℕ)) (hl : (poly l).totalDegree = 3) : top l ≠ 0 := by
  have hn : (poly l).support.Nonempty := by
    by_contra h
    simp [MvPolynomial.totalDegree, Finset.not_nonempty_iff_eq_empty.mp h] at hl
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup (poly l).support hn
    (fun s => s.sum fun _ e => e)
  have h3 : m 0 + m 1 = 3 := by
    have h := he.symm.trans hl
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h
    exact h
  intro ht
  have e := top_coeff l m h3
  rw [ht, Polynomial.coeff_zero] at e
  exact MvPolynomial.mem_support_iff.mp hm e

theorem top_deg (l : List (ℤ × ℕ × ℕ)) : (top l).natDegree ≤ 3 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  induction l with
  | nil => simp [top]
  | cons t l ih =>
    rcases t with ⟨a,i,j⟩
    rw [top_cons, Polynomial.coeff_add, ih, add_zero]
    split
    · rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
    · simp

theorem dir_some (l : List (ℤ × ℕ × ℕ)) (q : ℚ) :
    dir l (some q) ↔ Polynomial.aeval q (top l) = 0 := by
  have he : ((l.filter (fun t => t.2.1 + t.2.2 == 3)).map
      (fun t => (t.1 : ℚ) * q^t.2.2)).sum = Polynomial.aeval q (top l) := by
    unfold top
    rw [map_list_sum, List.map_map]
    congr 2
    funext t
    simp
  simpa [dir, he]

theorem dir_none (l : List (ℤ × ℕ × ℕ)) : dir l none ↔ (top l).coeff 3 = 0 := by
  have he : ((l.filter (fun t => t.2.1 + t.2.2 == 3)).map
      (fun t => (t.1 : ℚ) * (0:ℚ)^t.2.1)).sum = ((top l).coeff 3 : ℚ) := by
    induction l with
    | nil => simp [top]
    | cons t l ih =>
      rcases t with ⟨a,i,j⟩
      rw [top_cons, Polynomial.coeff_add, Int.cast_add]
      by_cases e : i+j = 3
      · rw [if_pos e, Polynomial.coeff_C_mul_X_pow]
        by_cases hi : i = 0
        · have hj : j = 3 := by omega
          simp [List.filter_cons, hi, hj, ih]
        · have hj : 3 ≠ j := by omega
          simp [List.filter_cons, e, hj, hi, ih]
      · simp [List.filter_cons, e, ih]
  simpa [dir, he]

theorem bound (l : List (ℤ × ℕ × ℕ)) (hl : (poly l).totalDegree = 3) :
    {v | dir l v}.Finite ∧ {v | dir l v}.ncard ≤ 3 := by
  let S := some '' (top l).rootSet ℚ
  have hs : S.Finite := ((top l).rootSet_finite ℚ).image some
  have hn := top_ne l hl
  have sc : S.ncard ≤ (top l).natDegree :=
    (Set.ncard_image_le (f := some) ((top l).rootSet_finite ℚ)).trans
      ((top l).ncard_rootSet_le ℚ)
  have hs' (q : ℚ) (hq : dir l (some q)) : some q ∈ S :=
    ⟨q, (Polynomial.mem_rootSet_of_ne hn).mpr ((dir_some l q).mp hq), rfl⟩
  have hd := top_deg l
  by_cases h : dir l none
  · have inc : {v | dir l v} ⊆ insert none S := by
      rintro (_ | q) hq
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hs' q hq)
    have hn3 : (top l).natDegree ≠ 3 := by
      intro e
      have hd0 := (dir_none l).mp h
      rw [← e, Polynomial.coeff_natDegree] at hd0
      exact Polynomial.leadingCoeff_ne_zero.mpr hn hd0
    refine ⟨(hs.insert _).subset inc, (Set.ncard_le_ncard inc (hs.insert _)).trans
      ((Set.ncard_insert_le _ _).trans ?_)⟩
    omega
  · have inc : {v | dir l v} ⊆ S := by
      rintro (_ | q) hq
      · exact (h hq).elim
      · exact hs' q hq
    exact ⟨hs.subset inc, (Set.ncard_le_ncard inc hs).trans (sc.trans hd)⟩

end
end CCX

/-
We use two verified libraries from the Center Manuscripts desk.
* @ustc-major, HilbertHeightEnumeration, sub_1c7c66ea71b1ca218a55f382faa39cb3,
  provides primitive recursive enumeration of rational zeros in a bounded box.
* @himdesb, SparseSingularEnumeration, sub_10045de687f2a374a36587680d0d9ba9,
  provides SingularPoints.weightP and SingularPoints.rootBound, using
  EliminationRationalBox (sub_a2b237eea959791a26c579f1ae39d6d6).
We select canonical representatives of projective directions by a round trip,
so a duplicate-free list of rational pairs stays duplicate-free after decoding.
-/
namespace CCX
open Primrec

abbrev Input := List (ℤ × ℕ × ℕ)

def leading (l : Input) : Input :=
  l.filter (fun t => t.2.1 + t.2.2 == 3)

def line (l : Input) : List (ℤ × ℕ) :=
  (leading l).map (fun t => (t.1,t.2.2))

def budget (l : Input) := SingularPoints.weight (line l) + 1

def chart (v : Option ℚ) : ℚ × ℚ :=
  (if v.isSome then 1 else 0, v.getD 1)

def label (u : ℚ × ℚ) : Option ℚ := if u.1 = 1 then some u.2 else none

theorem label_chart (v : Option ℚ) : label (chart v) = v := by
  cases v <;> simp [chart, label]

def table (l : Input) : List (Option ℚ) :=
  ((HilbertEnumeration.enumerate (budget l) (leading l)).filter
    (fun u => decide (chart (label u) = u))).map label

theorem table_prim : Primrec table := by
  have leadP : Primrec leading := by
    have test : PrimrecPred (fun t : ℤ × ℕ × ℕ => t.2.1 + t.2.2 = 3) :=
      Primrec.eq.comp (nat_add.comp (fst.comp snd) (snd.comp snd)) (const 3)
    refine (listFilter test).of_eq ?_
    intro l
    apply List.filter_congr
    intro t _
    change decide (t.2.1 + t.2.2 = 3) = (t.2.1 + t.2.2 == 3)
    exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans beq_iff_eq.symm)
  have lineP : Primrec line := list_map leadP
    ((fst.pair (snd.comp snd)).comp snd).to₂
  have boxP : Primrec budget := succ.comp (SingularPoints.weightP.comp lineP)
  have cp : Primrec chart :=
    (Primrec.ite (Primrec.eq.comp option_isSome (const true)) (const (1 : ℚ))
      (const 0)).pair (option_getD.comp Primrec.id (const 1))
  have lp : Primrec label :=
    Primrec.ite (Primrec.eq.comp fst (const (1 : ℚ))) (option_some.comp snd) (const none)
  have filt : PrimrecPred (fun u => chart (label u) = u) :=
    Primrec.eq.comp (cp.comp lp) Primrec.id
  exact list_map ((listFilter filt).comp
    (HilbertEnumeration.prim_enumerate.comp boxP leadP)) (lp.comp snd).to₂

theorem table_nodup (l : Input) : (table l).Nodup := by
  apply List.Nodup.map_on _ ((HilbertEnumeration.enumerate_nodup _ _).filter _)
  intro x hx y hy eq
  have hx' : chart (label x) = x := of_decide_eq_true (List.mem_filter.mp hx).2
  have hy' : chart (label y) = y := of_decide_eq_true (List.mem_filter.mp hy).2
  exact hx'.symm.trans ((congrArg chart eq).trans hy')

theorem table_mem (l : Input) (hl : (poly l).totalDegree = 3) (v : Option ℚ) :
    v ∈ table l ↔ dir l v := by
  have key : dir l v ↔ HilbertEnumeration.evaluateRational (leading l) (chart v) = 0 := Iff.rfl
  constructor
  · intro hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    obtain ⟨hr, hc⟩ := List.mem_filter.mp hu
    rw [key, of_decide_eq_true hc]
    exact HilbertEnumeration.root_of_mem hr
  intro hd
  refine List.mem_map.mpr ⟨chart v, List.mem_filter.mpr ⟨?_, ?_⟩, label_chart v⟩
  · have h1 : 1 ≤ budget l := Nat.succ_pos _
    have hw : SingularPoints.weight (line l) ≤ budget l := Nat.le_succ _
    have hU : SingularPoints.U (line l) = top l := by
      simp [SingularPoints.U, line, leading, top, Function.comp_def]
    apply HilbertEnumeration.mem_of_root_in_box (key.mp hd)
    · cases v <;> norm_num [chart] <;> omega
    · cases v <;> norm_num [chart] <;> omega
    · cases v with
      | none => simpa [chart] using h1
      | some q =>
        have hb := SingularPoints.rootBound (line l) q
          (hU.symm ▸ top_ne l hl) (hU.symm ▸ (dir_some l q).mp hd)
        exact hb.1.trans hw
    · cases v with
      | none => simpa [chart] using h1
      | some q =>
        have hb := SingularPoints.rootBound (line l) q
          (hU.symm ▸ top_ne l hl) (hU.symm ▸ (dir_some l q).mp hd)
        exact hb.2.trans hw
  · exact decide_eq_true (congrArg chart (label_chart v))

theorem table_length (l : Input) (hl : (poly l).totalDegree = 3) : (table l).length ≤ 3 := by
  have he : ((table l).toFinset : Set (Option ℚ)) = {v | dir l v} := by
    ext v
    exact List.mem_toFinset.trans (table_mem l hl v)
  rw [← List.toFinset_card_of_nodup (table_nodup l), ← Set.ncard_coe_finset, he]
  exact (bound l hl).2

end CCX

theorem Conjectures.CenterManuscripts.CubicInfinityTable : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let C := fun l => one l ∧ (poly l).totalDegree = 3 ∧ ∀ u, ¬ bad l u; let D := fun l : List (ℤ × ℕ × ℕ) => {v : Option ℚ | let x : ℚ := if v.isSome then 1 else 0; let y : ℚ := v.getD 1; ((l.filter (fun t => t.2.1 + t.2.2 == 3)).map (fun t => (t.1 : ℚ) * x^t.2.1 * y^t.2.2)).sum = 0}; ∃ f : List (ℤ × ℕ × ℕ) →. List (Option ℚ), Partrec f ∧ ∀ l, C l → ∃ w ∈ f l, w.Nodup ∧ w.length ≤ 3 ∧ ∀ v, (v ∈ w ↔ v ∈ D l)) := by
  classical
  intro poly Z absq high K par one bad C D
  refine ⟨fun l => Part.some (CCX.table l), CCX.table_prim.to_comp, ?_⟩
  intro l hl
  exact ⟨CCX.table l, Part.mem_some _, CCX.table_nodup l, CCX.table_length l hl.2.1,
    CCX.table_mem l hl.2.1⟩
