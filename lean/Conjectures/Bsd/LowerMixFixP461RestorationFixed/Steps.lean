import Mathlib
import Conjectures.Bsd.ClosureLowerMixFixV1

/-!
Self-contained proof of `Conjectures.Bsd.LowerMixFixV1.PenSteps` (`bound` and `walk`)
over `SeedEcTower.HMat ℕ` via Schur complement elimination on `ℚ` (`.E`) and `ℚ(i)` (`.M`).
-/

noncomputable section

namespace Conjectures.Bsd.LowerMixFixP461RestorationFixed.Steps

open scoped Quaternion
open Conjectures.Bsd.SeedEcTower

private lemma re_star_mul_self (a : ℍ) : (star a * a).re = Quaternion.normSq a := by
  rw [Quaternion.star_mul_self, Quaternion.re_coe]

private lemma re_mul_star_self (a : ℍ) : (a * star a).re = Quaternion.normSq a := by
  rw [Quaternion.self_mul_star, Quaternion.re_coe]

private lemma re_sq_le_normSq (a : ℍ) : a.re ^ 2 ≤ Quaternion.normSq a := by
  rw [Quaternion.normSq_def']
  nlinarith [sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK]

private lemma re_sum_finset {α : Type*} (s : Finset α) (f : α → ℍ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Quaternion.re_add, ih]

private lemma rows_unit {κ : Type} (A : QMat Unit κ) : A.Rows {()} :=
  fun _ _ _ => Finset.mem_singleton_self ()

private lemma cols_unit {ι : Type} (A : QMat ι Unit) : A.Cols {()} :=
  fun _ _ _ => Finset.mem_singleton_self ()

private lemma unit_mul_apply {ι κ : Type} (A : QMat ι Unit) (B : QMat Unit κ) (i : ι) (j : κ) :
    (A * B) i j = A i () * B () j := by
  have h := QMat.mul_apply_fintype A B i j
  simpa [Fintype.sum_unique] using h

private lemma tr_unit' (A : QMat Unit Unit) : A.tr = (A () ()).re := by
  rw [QMat.tr_of_cols (s := {()}) (cols_unit A), Finset.sum_singleton]

private lemma quad_eq_sum {s : Finset ℕ} {A : HMat ℕ} (hA : A.On s) (x : QCol ℕ) :
    A.quad x = ∑ i ∈ s, ∑ j ∈ s, (star (x i ()) * A i j * x j ()).re := by
  rw [HMat.quad, tr_unit']
  have hrows : (x.adj * A.mat).Cols s := hA.2.mul _
  rw [QMat.mul_apply_of_cols hrows _, re_sum_finset]
  have h1 : ∀ j ∈ s, ((x.adj * A.mat) () j * x j ()).re =
      ∑ i ∈ s, (star (x i ()) * A i j * x j ()).re := by
    intro j _
    rw [QMat.mul_apply_of_rows _ hA.1, Finset.sum_mul, re_sum_finset]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [QMat.adj_apply]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]

private lemma quad_diagId {s : Finset ℕ} (x : QCol ℕ) :
    (HMat.diagId s).quad x = ∑ i ∈ s, Quaternion.normSq (x i ()) := by
  have hOn : (HMat.diagId s).On s := by
    refine ⟨fun i j hz => ?_, fun i j hz => ?_⟩
    · rw [HMat.mat_diagId, QMat.diagId_apply] at hz; by_cases h : i ∈ s ∧ i = j
      · exact h.1
      · simp [h] at hz
    · rw [HMat.mat_diagId, QMat.diagId_apply] at hz; by_cases h : i ∈ s ∧ i = j
      · exact h.2 ▸ h.1
      · simp [h] at hz
  rw [quad_eq_sum hOn]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single i]
  · simp [HMat.mat_diagId, QMat.diagId_apply, hi, Quaternion.normSq_def']; ring
  · intro j _ hji; simp [HMat.mat_diagId, QMat.diagId_apply, hji.symm]
  · intro hi'; exact (hi' hi).elim

private lemma quad_sq (u : QRow ℕ) (x : QCol ℕ) :
    u.sq.quad x = Quaternion.normSq ((u * x) () ()) := by
  have hmul : ∀ (A : QMat ℕ Unit) (B : QMat Unit ℕ) (i j), (A * B) i j = A i () * B () j :=
    fun A B i j => by simpa [Fintype.sum_unique] using QMat.mul_apply_fintype A B i j
  have hmul2 : ∀ (A : QMat Unit Unit) (B : QMat Unit Unit), (A * B) () () = A () () * B () () :=
    fun A B => by simpa [Fintype.sum_unique] using QMat.mul_apply_fintype A B () ()
  obtain ⟨s, hs⟩ := QMat.exists_cols u
  obtain ⟨t, ht⟩ := QMat.exists_rows x
  let st : Finset ℕ := s ∪ t
  have hu : u.Cols st := hs.mono Finset.subset_union_left
  have hx : x.Rows st := ht.mono Finset.subset_union_right
  have hsq_on : u.sq.On st := by
    refine ⟨fun {i j} hz => ?_, fun {i j} hz => ?_⟩
    · rw [HMat.mat_sq, hmul] at hz
      exact hu (show u () i ≠ 0 from fun e => hz (by rw [QMat.adj_apply, e, star_zero, zero_mul]))
    · rw [HMat.mat_sq, hmul] at hz
      exact hu (right_ne_zero_of_mul hz)
  rw [quad_eq_sum hsq_on]
  have hux : (u * x) () () = ∑ k ∈ st, u () k * x k () := by
    rw [QMat.mul_apply_of_cols hu]
  rw [hux, ← re_star_mul_self, star_sum, Finset.sum_mul]
  rw [re_sum_finset]
  have hRHS : ∀ i ∈ st, (star (u () i * x i ()) * ∑ j ∈ st, u () j * x j ()).re =
      ∑ j ∈ st, (star (x i ()) * u.sq i j * x j ()).re := by
    intro i _
    rw [Finset.mul_sum, re_sum_finset]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [HMat.mat_sq, hmul, QMat.adj_apply, star_mul, mul_assoc, mul_assoc, ← mul_assoc (star (u () i))]
  exact (Finset.sum_congr rfl hRHS).symm

private lemma quad_unitCol (A : HMat ℕ) (i : ℕ) :
    A.quad (QMat.unitCol i) = (A i i).re := by
  rw [HMat.quad, tr_unit']
  have hr : (QMat.unitCol i).Rows {i} := fun k _ hz => by
    rw [QMat.unitCol, QMat.single_apply] at hz; split at hz <;> simp_all
  have hc : (QMat.unitCol i).adj.Cols {i} := fun _ l hz => by
    rw [QMat.adj_apply, QMat.unitCol, QMat.single_apply] at hz; split at hz <;> simp_all
  rw [QMat.mul_apply_of_rows _ hr, Finset.sum_singleton,
      QMat.mul_apply_of_cols hc _, Finset.sum_singleton]
  simp [QMat.adj_apply, QMat.unitCol, QMat.single_apply]

private lemma herm_eq_re_of_diag (A : HMat ℕ) (i : ℕ) : A i i = ((A i i).re : ℍ) := by
  have hs := A.star_apply i i
  ext
  · simp
  · have := congrArg QuaternionAlgebra.imI hs; simp at this ⊢; linarith
  · have := congrArg QuaternionAlgebra.imJ hs; simp at this ⊢; linarith
  · have := congrArg QuaternionAlgebra.imK hs; simp at this ⊢; linarith

lemma diagId_nonneg (s : Finset ℕ) : (0 : HMat ℕ) ≤ HMat.diagId s :=
  HMat.nonneg_iff.mpr fun x => by
    rw [quad_diagId]
    exact Finset.sum_nonneg fun i _ => Quaternion.normSq_nonneg

lemma step_nonneg {D : HMat ℕ} (hD : D.Step) : 0 ≤ D := by
  obtain ⟨_, u, q, _, hq, rfl⟩ := hD
  refine HMat.nonneg_iff.mpr fun x => ?_
  have hqr : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.le
  rw [show (q • u.sq).quad x = (q : ℝ) * u.sq.quad x by
        simpa [Rat.cast_smul_eq_qsmul ℝ] using HMat.smul_quad (q : ℝ) u.sq x,
      quad_sq]
  exact mul_nonneg hqr Quaternion.normSq_nonneg

lemma step_allowed {D : HMat ℕ} (hD : D.Step) : D.Allowed := by
  obtain ⟨c, u, q, hu, _, rfl⟩ := hD
  have hmul : ∀ i j, u.sq i j = star (u () i) * u () j := fun i j => by
    rw [HMat.mat_sq]
    have h := QMat.mul_apply_fintype u.adj u i j
    simpa [Fintype.sum_unique, QMat.adj_apply] using h
  have hsq : u.sq.Allowed := by
    constructor
    · intro i j hz
      rw [hmul] at hz
      have h1 : star (u () i) ≠ 0 := left_ne_zero_of_mul hz
      have h2 : u () j ≠ 0 := right_ne_zero_of_mul hz
      have hi : u () i ≠ 0 := fun e => h1 (by simp [e])
      exact (hu.color hi).symm.trans (hu.color h2)
    · intro i j
      rw [hmul]
      by_cases hi : u () i = 0
      · simp [hi]
      · rw [← hu.color hi]
        exact mul_mem (star_mem (hu.mem () i)) (hu.mem () j)
  constructor
  · intro i j hz
    change ((q : ℝ) • u.sq.mat i j) ≠ 0 at hz
    have : u.sq.mat i j ≠ 0 := fun e => hz (by show (q : ℝ) • u.sq.mat i j = 0; rw [e, smul_zero])
    exact hsq.color this
  · intro i j
    have hm : ((q : ℍ) ∈ Color.coeff (color i)) := qRat_le _ ⟨q, rfl⟩
    have hsm : ((q • u.sq).mat i j) = (q : ℍ) * u.sq.mat i j := by
      change (q : ℝ) • u.sq i j = (q : ℍ) * u.sq i j
      ext <;> simp
    rw [hsm]
    exact mul_mem hm (hsq.mem i j)

lemma width_rat_smul {s : Finset ℕ} {A : HMat ℕ} (hA : A.Width s) (q : ℚ) :
    (q • A).Width s := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro i j hz
      exact hA.allowed.color (fun e => hz (by change (q : ℝ) • A i j = 0; simp [e]))
    · intro i j
      have hsm : (q • A) i j = (q : ℍ) * A i j := by
        change (q : ℝ) • A i j = (q : ℍ) * A i j
        ext <;> simp
      rw [hsm]
      exact mul_mem (qRat_le _ ⟨q, rfl⟩) (hA.allowed.mem i j)
  · refine ⟨fun {i j} hz => hA.on.1 (show A i j ≠ 0 from fun e => hz (by change (q : ℝ) • A i j = 0; simp [e])),
            fun {i j} hz => hA.on.2 (show A i j ≠ 0 from fun e => hz (by change (q : ℝ) • A i j = 0; simp [e]))⟩

lemma width_add {s : Finset ℕ} {A B : HMat ℕ} (hA : A.Width s) (hB : B.Width s) :
    (A + B).Width s := by
  refine ⟨⟨fun {i j} hz => ?_, fun i j => add_mem (hA.allowed.mem i j) (hB.allowed.mem i j)⟩,
    ⟨fun {i j} hz => ?_, fun {i j} hz => ?_⟩⟩
  · change A i j + B i j ≠ 0 at hz
    by_cases h1 : A i j = 0
    · exact hB.allowed.color (by simpa [h1] using hz)
    · exact hA.allowed.color h1
  · change A i j + B i j ≠ 0 at hz
    by_cases h1 : A i j = 0
    · exact hB.on.1 (by simpa [h1] using hz)
    · exact hA.on.1 h1
  · change A i j + B i j ≠ 0 at hz
    by_cases h1 : A i j = 0
    · exact hB.on.2 (by simpa [h1] using hz)
    · exact hA.on.2 h1

lemma width_sub {s : Finset ℕ} {A B : HMat ℕ} (hA : A.Width s) (hB : B.Width s) :
    (A - B).Width s := by
  rw [sub_eq_add_neg]
  exact width_add hA (by simpa [neg_one_smul] using width_rat_smul hB (-1))

lemma bound_diag {s : Finset ℕ} {A : HMat ℕ} (hA : A.On s) :
    ∃ q : ℚ, 0 < q ∧ A ≤ q • HMat.diagId s := by
  let m : ℝ := ∑ i ∈ s, ∑ j ∈ s, (1 + Quaternion.normSq (A i j))
  obtain ⟨q, hq⟩ := exists_nat_gt m
  have hqp : (0 : ℚ) < (q + 1 : ℕ) := by positivity
  refine ⟨(q + 1 : ℕ), hqp, HMat.le_iff.mpr fun x => ?_⟩
  rw [quad_eq_sum hA]
  change _ ≤ (((q + 1 : ℕ) : ℝ) • HMat.diagId s).quad x
  rw [HMat.smul_quad, quad_diagId]
  let S : ℝ := ∑ k ∈ s, Quaternion.normSq (x k ())
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ => Quaternion.normSq_nonneg
  have hterm : ∀ i ∈ s, ∀ j ∈ s,
      (star (x i ()) * A i j * x j ()).re ≤ (1 + Quaternion.normSq (A i j)) * S := by
    intro i hi j hj
    let a := Quaternion.normSq (x i ())
    let b := Quaternion.normSq (x j ())
    let c := Quaternion.normSq (A i j)
    have ha_nn : 0 ≤ a := Quaternion.normSq_nonneg
    have hb_nn : 0 ≤ b := Quaternion.normSq_nonneg
    have hc_nn : 0 ≤ c := Quaternion.normSq_nonneg
    have ha_le : a ≤ S := Finset.single_le_sum (f := fun k => Quaternion.normSq (x k ())) (fun k _ => Quaternion.normSq_nonneg) hi
    have hb_le : b ≤ S := Finset.single_le_sum (f := fun k => Quaternion.normSq (x k ())) (fun k _ => Quaternion.normSq_nonneg) hj
    have hsq : (star (x i ()) * A i j * x j ()).re ^ 2 ≤ ((1 + c) * S) ^ 2 := by
      have h1 : (star (x i ()) * A i j * x j ()).re ^ 2 ≤
          Quaternion.normSq (star (x i ()) * A i j * x j ()) := re_sq_le_normSq _
      have h2 : Quaternion.normSq (star (x i ()) * A i j * x j ()) = a * c * b := by
        rw [map_mul, map_mul, Quaternion.normSq_star]
      have h3 : a * b ≤ S ^ 2 := by nlinarith
      have h4 : c ≤ (1 + c) ^ 2 := by nlinarith
      calc (star (x i ()) * A i j * x j ()).re ^ 2 ≤ a * c * b := h2 ▸ h1
        _ = c * (a * b) := by ring
        _ ≤ (1 + c) ^ 2 * S ^ 2 := mul_le_mul h4 h3 (mul_nonneg ha_nn hb_nn) (by positivity)
        _ = ((1 + c) * S) ^ 2 := by ring
    nlinarith [mul_nonneg (show 0 ≤ 1 + c by linarith) hS_nn]
  calc ∑ i ∈ s, ∑ j ∈ s, (star (x i ()) * A i j * x j ()).re
      ≤ ∑ i ∈ s, ∑ j ∈ s, (1 + Quaternion.normSq (A i j)) * S :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm i hi j hj
    _ = m * S := by simp only [← Finset.sum_mul, m]
    _ ≤ ((q + 1 : ℕ) : ℝ) * S := by
        refine mul_le_mul_of_nonneg_right ?_ hS_nn
        have : m < (q : ℝ) := hq
        push_cast; linarith

private lemma eq_zero_of_diag_zero {s : Finset ℕ} {A : HMat ℕ} (hA : A.On s) (hn : 0 ≤ A)
    (hd : ∀ i ∈ s, A i i = 0) : A = 0 := by
  classical
  apply HMat.ext; apply QMat.ext; intro i j
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · by_cases hij : i = j
      · subst hij; exact hd i hi
      · let t : ℍ := -star (A i j)
        let x : QCol ℕ := QMat.unitCol i + QMat.single j () t
        have hq := HMat.quad_nonneg hn x
        have hx_val : ∀ k, x k () = (if k = i then 1 else 0) + (if k = j then t else 0) := by
          intro k
          simp [x, QMat.unitCol, QMat.single_apply]
        have hx_on : ∀ k, k ≠ i → k ≠ j → x k () = 0 := by
          intro k hki hkj; simp [hx_val, hki, hkj]
        have hsum : A.quad x = -2 * Quaternion.normSq (A i j) := by
          rw [quad_eq_sum hA]
          have hinner : ∀ a ∈ s, ∑ b ∈ s, (star (x a ()) * A a b * x b ()).re =
              (if a = i then (star (x i ()) * A i j * x j ()).re
               else if a = j then (star (x j ()) * A j i * x i ()).re
               else 0) := by
            intro a _
            by_cases hai : a = i
            · subst hai; simp only [↓reduceIte]
              rw [Finset.sum_eq_single j]
              · intro b _ hbj
                by_cases hbi : b = a
                · subst hbi; simp [hd b hi]
                · simp [hx_on b hbi hbj]
              · intro hj'; exact (hj' hj).elim
            · by_cases haj : a = j
              · subst haj; simp only [hai, ↓reduceIte]
                rw [Finset.sum_eq_single i]
                · intro b _ hbi
                  by_cases hbj : b = a
                  · subst hbj; simp [hd b hj]
                  · simp [hx_on b hbi hbj]
                · intro hi'; exact (hi' hi).elim
              · simp only [hai, haj, ↓reduceIte]
                exact Finset.sum_eq_zero fun b _ => by simp [hx_on a hai haj]
          rw [Finset.sum_congr rfl hinner]
          have hpair : ∑ a ∈ s,
              (if a = i then (star (x i ()) * A i j * x j ()).re
               else if a = j then (star (x j ()) * A j i * x i ()).re else 0) =
              (star (x i ()) * A i j * x j ()).re + (star (x j ()) * A j i * x i ()).re := by
            have := Finset.sum_eq_add i j hij
              (f := fun a => if a = i then (star (x i ()) * A i j * x j ()).re
                             else if a = j then (star (x j ()) * A j i * x i ()).re else 0)
              (fun a _ h => by simp [h.1, h.2]) (fun h => (h hi).elim) (fun h => (h hj).elim)
            simpa [hij, Ne.symm hij] using this
          rw [hpair, hx_val i, hx_val j]
          simp only [↓reduceIte, hij, Ne.symm hij, add_zero, zero_add]
          rw [← A.star_apply i j, star_one]
          dsimp only [t]
          rw [one_mul, mul_one, mul_neg, star_neg, star_star, neg_mul,
              Quaternion.re_neg, re_mul_star_self]
          ring
        have hzero : Quaternion.normSq (A i j) = 0 :=
          le_antisymm (by linarith) Quaternion.normSq_nonneg
        exact Quaternion.normSq_eq_zero.mp hzero
    · by_contra hz; exact hj (hA.2 hz)
  · by_contra hz; exact hi (hA.1 hz)

private lemma exists_sum_steps_aux : ∀ (k : ℕ) {s : Finset ℕ}, s.card = k →
    ∀ {A : HMat ℕ}, A.Width s → 0 ≤ A →
      ∃ l : List (HMat ℕ), (∀ D ∈ l, D.Step ∧ D.On s) ∧ A = l.sum
  | 0, s, hk, A, hA, _ => by
      have hs : s = ∅ := Finset.card_eq_zero.mp hk
      subst hs
      refine ⟨[], by simp, ?_⟩
      apply HMat.ext; apply QMat.ext; intro i j
      by_contra hz; exact Finset.notMem_empty i (hA.on.1 hz)
  | k + 1, s, hk, A, hA, hn => by
      classical
      by_cases hdiag : ∀ i ∈ s, A i i = 0
      · exact ⟨[], by simp, by simp [eq_zero_of_diag_zero hA.on hn hdiag]⟩
      · push Not at hdiag
        obtain ⟨i, hi, hne⟩ := hdiag
        have hq_nn : 0 ≤ (A i i).re := by
          rw [← quad_unitCol]; exact HMat.quad_nonneg hn _
        have hq_ne : (A i i).re ≠ 0 := by
          intro h0; apply hne; rw [herm_eq_re_of_diag A i, h0]; simp
        have hq_pos : 0 < (A i i).re := lt_of_le_of_ne hq_nn hq_ne.symm
        have hq_rat : ∃ qr : ℚ, (qr : ℝ) = (A i i).re :=
          (mem_qRatI_iff.mp (Color.coeff_le_qRatI (color i) (hA.allowed.mem i i))).1
        obtain ⟨qr, hqr⟩ := hq_rat
        have hqr_pos : 0 < qr := by
          have : (0 : ℝ) < (qr : ℝ) := by rwa [hqr]
          exact_mod_cast this
        let qR : ℝ := (qr : ℝ)
        have hqR_pos : 0 < qR := by dsimp [qR]; rw [hqr]; exact hq_pos
        let v : QRow ℕ := QMat.of (fun _ j => (qR⁻¹ : ℝ) • A i j)
          ⟨{()}, s, fun a j hz => ⟨by simp, hA.on.2 (show A i j ≠ 0 from fun e => hz (by simp [e]))⟩⟩
        have hv_apply : ∀ j, v () j = (qR⁻¹ : ℝ) • A i j := fun j => by simp [v, QMat.of_apply]
        have hv_ray : v.Ray (color i) := by
          constructor
          · intro a j hz
            exact hA.allowed.color (fun e => hz (by rw [hv_apply, e]; simp))
          · intro a j
            rw [show a = () from rfl, hv_apply]
            have hsm : (qR⁻¹ : ℝ) • A i j = ((qr⁻¹ : ℚ) : ℍ) * A i j := by
              have hqcast : ((qr⁻¹ : ℚ) : ℍ) = ⟨qR⁻¹, 0, 0, 0⟩ := by
                change ((qr⁻¹ : ℚ) : ℍ) = ((qR⁻¹ : ℝ) : ℍ)
                simp [qR]
              rw [hqcast]
              ext <;> simp
            rw [hsm]
            exact mul_mem (qRat_le _ ⟨qr⁻¹, rfl⟩) (hA.allowed.mem i j)
        have hv_cols : v.Cols s := fun a j hz => hA.on.2 (fun e => hz (by rw [hv_apply, e]; simp))
        let D : HMat ℕ := qr • v.sq
        have hD_step : D.Step := ⟨color i, v, qr, hv_ray, hqr_pos, rfl⟩
        have hvmul : ∀ a b, v.sq a b = star (v () a) * v () b := fun a b => by
          rw [HMat.mat_sq]
          simpa [Fintype.sum_unique, QMat.adj_apply] using QMat.mul_apply_fintype v.adj v a b
        have hD_on : D.On s := by
          refine ⟨fun {a b} hz => ?_, fun {a b} hz => ?_⟩
          · have h1 : v.sq a b ≠ 0 := fun e => hz (show qR • v.sq a b = 0 by rw [e, smul_zero])
            rw [hvmul] at h1
            exact hv_cols (show v () a ≠ 0 from fun e => h1 (by rw [e, star_zero, zero_mul]))
          · have h1 : v.sq a b ≠ 0 := fun e => hz (show qR • v.sq a b = 0 by rw [e, smul_zero])
            rw [hvmul] at h1
            exact hv_cols (right_ne_zero_of_mul h1)
        let B : HMat ℕ := A - D
        have hB_w : B.Width (s.erase i) := by
          refine ⟨(width_sub hA ⟨step_allowed hD_step, hD_on⟩).allowed, ?_⟩
          have hD_row : ∀ b, D i b = A i b := by
            intro b
            change qR • v.sq i b = A i b
            rw [hvmul, hv_apply i, hv_apply b, herm_eq_re_of_diag A i, ← hqr]
            have hinv : qR⁻¹ • (qR : ℍ) = 1 := by
              rw [show (qR : ℍ) = qR • (1 : ℍ) by ext <;> simp, smul_smul, inv_mul_cancel₀ hqR_pos.ne', one_smul]
            rw [hinv, star_one, one_mul, smul_smul, mul_inv_cancel₀ hqR_pos.ne', one_smul]
          have hD_col : ∀ a, D a i = A a i := fun a => by
            rw [← D.star_apply i a, ← A.star_apply i a, hD_row a]
          have hB_on_s : B.On s := (width_sub hA ⟨step_allowed hD_step, hD_on⟩).on
          refine ⟨fun {a b} hz => Finset.mem_erase.mpr ⟨?_, hB_on_s.1 hz⟩,
                  fun {a b} hz => Finset.mem_erase.mpr ⟨?_, hB_on_s.2 hz⟩⟩
          · intro h; subst h; apply hz; change A a b - D a b = 0; rw [hD_row b, sub_self]
          · intro h; subst h; apply hz; change A a b - D a b = 0; rw [hD_col a, sub_self]
        have hB_nn : 0 ≤ B := by
          refine HMat.nonneg_iff.mpr fun x => ?_
          let w : ℍ := ∑ b ∈ s, v () b * x b ()
          let y : QCol ℕ := x - QMat.single i () w
          have hy_val : ∀ a, y a () = x a () - if a = i then w else 0 := fun a => by
            simp [y, QMat.single_apply]
          have hqA_y : A.quad y = B.quad x := by
            have hsum_vA : ∀ a ∈ s, A i a = qR • v () a := fun a _ => by
              rw [hv_apply a, smul_smul, mul_inv_cancel₀ hqR_pos.ne', one_smul]
            have hsum_Av : ∀ a ∈ s, A a i = qR • star (v () a) := fun a ha => by
              rw [← A.star_apply i a, hsum_vA a ha, star_smul, star_trivial]
            have hAii : A i i = (qR : ℍ) := by rw [herm_eq_re_of_diag A i, ← hqr]
            have hv_sum : (v * x) () () = w := by
              rw [QMat.mul_apply_of_cols hv_cols]
            have hDq : D.quad x = qR * Quaternion.normSq w := by
              have : D.quad x = qR * v.sq.quad x := by
                change (qR • v.sq).quad x = _
                rw [HMat.smul_quad]
              rw [this, quad_sq, hv_sum]
            rw [HMat.sub_quad, hDq, quad_eq_sum hA.on y, quad_eq_sum hA.on x]
            have hcross1 : ∑ a ∈ s, ∑ b ∈ s, (star (x a ()) * A a b * (if b = i then w else 0)).re =
                qR * Quaternion.normSq w := by
              have hin : ∀ a ∈ s, ∑ b ∈ s, (star (x a ()) * A a b * (if b = i then w else 0)).re =
                  (star (x a ()) * (qR • star (v () a)) * w).re := by
                intro a ha
                rw [Finset.sum_eq_single i]
                · simp [hsum_Av a ha]
                · intro b _ hbi; simp [hbi]
                · intro hi'; exact (hi' hi).elim
              rw [Finset.sum_congr rfl hin, ← re_sum_finset]
              have hfac : ∑ a ∈ s, star (x a ()) * (qR • star (v () a)) * w =
                  qR • (star w * w) := by
                have hstar : star w = ∑ a ∈ s, star (x a ()) * star (v () a) := by
                  simp only [w, star_sum, star_mul]
                rw [hstar, Finset.sum_mul, Finset.smul_sum]
                refine Finset.sum_congr rfl fun a _ => ?_
                simp [mul_assoc]
              rw [hfac, show (qR • (star w * w)).re = qR * (star w * w).re from rfl,
                  re_star_mul_self]
            have hcross2 : ∑ a ∈ s, ∑ b ∈ s, (star (if a = i then w else 0) * A a b * x b ()).re =
                qR * Quaternion.normSq w := by
              have hout : ∀ a ∈ s, ∑ b ∈ s, (star (if a = i then w else 0) * A a b * x b ()).re =
                  if a = i then ∑ b ∈ s, (star w * A i b * x b ()).re else 0 := by
                intro a _
                by_cases hai : a = i
                · subst hai; simp
                · simp [hai]
              rw [Finset.sum_congr rfl hout, Finset.sum_ite_eq' s i, ite_eq_left hi, ← re_sum_finset]
              have hfac : ∑ b ∈ s, star w * A i b * x b () = qR • (star w * w) := by
                rw [show w = ∑ b ∈ s, v () b * x b () from rfl, Finset.mul_sum, Finset.smul_sum]
                refine Finset.sum_congr rfl fun b hb => ?_
                rw [hsum_vA b hb]
                simp [mul_assoc]
              rw [hfac, show (qR • (star w * w)).re = qR * (star w * w).re from rfl,
                  re_star_mul_self]
            have hquad_ii : ∑ a ∈ s, ∑ b ∈ s,
                (star (if a = i then w else 0) * A a b * (if b = i then w else 0)).re =
                qR * Quaternion.normSq w := by
              rw [Finset.sum_eq_single i]
              · rw [Finset.sum_eq_single i]
                · simp only [↓reduceIte, hAii]
                  have : star w * (qR : ℍ) * w = qR • (star w * w) := by
                    rw [show (qR : ℍ) = qR • (1 : ℍ) by ext <;> simp, mul_smul_comm, mul_one, smul_mul_assoc]
                  rw [this, show (qR • (star w * w)).re = qR * (star w * w).re from rfl,
                      re_star_mul_self]
                · intro b _ hbi; simp [hbi]
                · intro hi'; exact (hi' hi).elim
              · intro a _ hai
                exact Finset.sum_eq_zero fun b _ => by simp [hai]
              · intro hi'; exact (hi' hi).elim
            calc ∑ a ∈ s, ∑ b ∈ s, (star (y a ()) * A a b * y b ()).re
                = ∑ a ∈ s, ∑ b ∈ s,
                    ((star (x a ()) * A a b * x b ()).re -
                     (star (x a ()) * A a b * (if b = i then w else 0)).re -
                     (star (if a = i then w else 0) * A a b * x b ()).re +
                     (star (if a = i then w else 0) * A a b * (if b = i then w else 0)).re) :=
                  Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by
                    simp only [hy_val a, hy_val b, star_sub, sub_mul, mul_sub, Quaternion.re_sub]
                    ring
              _ = (∑ a ∈ s, ∑ b ∈ s, (star (x a ()) * A a b * x b ()).re) -
                  (∑ a ∈ s, ∑ b ∈ s, (star (x a ()) * A a b * (if b = i then w else 0)).re) -
                  (∑ a ∈ s, ∑ b ∈ s, (star (if a = i then w else 0) * A a b * x b ()).re) +
                  (∑ a ∈ s, ∑ b ∈ s, (star (if a = i then w else 0) * A a b * (if b = i then w else 0)).re) := by
                  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
              _ = (∑ a ∈ s, ∑ b ∈ s, (star (x a ()) * A a b * x b ()).re) - qR * Quaternion.normSq w := by
                  rw [hcross1, hcross2, hquad_ii]; ring
          rw [← hqA_y]
          exact HMat.quad_nonneg hn y
        have hcard : (s.erase i).card = k := by rw [Finset.card_erase_of_mem hi, hk]; omega
        obtain ⟨l, hl, hBeq⟩ := exists_sum_steps_aux k hcard hB_w hB_nn
        refine ⟨D :: l, ?_, ?_⟩
        · intro E hE
          rcases List.mem_cons.mp hE with rfl | hE
          · exact ⟨hD_step, hD_on⟩
          · obtain ⟨hsE, hoE⟩ := hl E hE
            exact ⟨hsE, hoE.mono (Finset.erase_subset i s)⟩
        · rw [List.sum_cons, ← hBeq]; change A = D + (A - D); abel

private lemma shrink {s : Finset ℕ} {d : HMat ℕ} (hon : d.On s) (hd : d.Step)
    {q : ℚ} (hq : 0 < q) :
    ∃ (n : ℕ) (e : HMat ℕ), e.On s ∧ e.Step ∧ e ≤ q • HMat.diagId s ∧ n • e = d := by
  obtain ⟨r, hr, h⟩ := bound_diag hon
  obtain ⟨n, hn⟩ := exists_nat_gt (r / q)
  have hn' : (0 : ℚ) < n := (div_pos hr hq).trans hn
  have hni : (0 : ℝ) ≤ (n : ℚ)⁻¹ := by exact_mod_cast inv_nonneg.mpr hn'.le
  have he_on : (((n : ℚ)⁻¹ : ℚ) • d).On s :=
    ⟨fun {a b} hz => hon.1 (show d a b ≠ 0 from fun e => hz (show (((n : ℚ)⁻¹ : ℚ) : ℝ) • d a b = 0 by rw [e, smul_zero])),
     fun {a b} hz => hon.2 (show d a b ≠ 0 from fun e => hz (show (((n : ℚ)⁻¹ : ℚ) : ℝ) • d a b = 0 by rw [e, smul_zero]))⟩
  refine ⟨n, ((n : ℚ)⁻¹ : ℚ) • d, he_on, ?_, ?_, ?_⟩
  · obtain ⟨c, u, t, hu, ht, rfl⟩ := hd
    exact ⟨c, u, (n : ℚ)⁻¹ * t, hu, mul_pos (inv_pos.mpr hn') ht, by rw [smul_smul]⟩
  · calc
      ((n : ℚ)⁻¹ : ℚ) • d
          ≤ ((n : ℚ)⁻¹ : ℚ) • (r • HMat.diagId s) := by
            refine HMat.le_iff.mpr fun x => ?_
            have h1 := HMat.quad_le h x
            change ((((n : ℚ)⁻¹ : ℚ) : ℝ) • d).quad x ≤ ((((n : ℚ)⁻¹ : ℚ) : ℝ) • (r • HMat.diagId s)).quad x
            rw [HMat.smul_quad, HMat.smul_quad]
            exact mul_le_mul_of_nonneg_left h1 hni
      _ ≤ q • HMat.diagId s := by
            refine HMat.le_iff.mpr fun x => ?_
            have hcoef : ((n : ℚ)⁻¹ * r : ℝ) ≤ (q : ℝ) := by
              have hq1 : (n : ℚ)⁻¹ * r ≤ q :=
                (inv_mul_le_iff₀ hn').mpr ((div_lt_iff₀ hq).mp hn).le
              exact_mod_cast hq1
            have hnn := HMat.quad_nonneg (diagId_nonneg s) x
            change ((((n : ℚ)⁻¹ : ℚ) : ℝ) • ((r : ℝ) • HMat.diagId s)).quad x ≤ ((q : ℝ) • HMat.diagId s).quad x
            rw [smul_smul, HMat.smul_quad, HMat.smul_quad]
            have hcoef' : (((n : ℚ)⁻¹ : ℚ) : ℝ) * (r : ℝ) ≤ (q : ℝ) := by
              simpa [Rat.cast_mul] using hcoef
            exact mul_le_mul_of_nonneg_right hcoef' hnn
  · rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hn'.ne', one_smul]

private lemma walk_nsmul {s : Finset ℕ} {a b e u : HMat ℕ} {q : ℚ} {P : HMat ℕ → Prop}
    (step : ∀ u d : HMat ℕ, u.Width s → d.On s → d.Step →
      d ≤ q • HMat.diagId s → a ≤ u → u + d ≤ b → P u → P (u + d))
    (he : e.On s) (se : e.Step) (eb : e ≤ q • HMat.diagId s)
    (wu : u.Width s) (lo : a ≤ u) (pu : P u) :
    ∀ (n : ℕ), u + n • e ≤ b → P (u + n • e)
  | 0, _ => by simpa using pu
  | k + 1, hud => by
    rw [succ_nsmul, ← add_assoc] at hud ⊢
    have he_w : e.Width s := ⟨step_allowed se, he⟩
    have he_nn : 0 ≤ e := step_nonneg se
    have huk : P (u + k • e) :=
      walk_nsmul step he se eb wu lo pu k ((le_add_of_nonneg_right he_nn).trans hud)
    have hke_w : (k • e).Width s := by
      rw [← Nat.cast_smul_eq_nsmul ℚ]
      exact width_rat_smul he_w (k : ℚ)
    exact step (u + k • e) e (width_add wu hke_w) he se eb
      (lo.trans (le_add_of_nonneg_right (nsmul_nonneg he_nn k))) hud huk

private lemma list_sum_nonneg {s : Finset ℕ} :
    ∀ (m : List (HMat ℕ)), (∀ x ∈ m, x.Step ∧ x.On s) → 0 ≤ m.sum
  | [], _ => by simp
  | x :: xs, hm => by
    rw [List.sum_cons]
    exact add_nonneg (step_nonneg (hm x (by simp)).1)
      (list_sum_nonneg xs (fun y hy => hm y (by simp [hy])))

private lemma walk_list {s : Finset ℕ} {a b : HMat ℕ} {q : ℚ} (hq : 0 < q) {P : HMat ℕ → Prop}
    (step : ∀ u d : HMat ℕ, u.Width s → d.On s → d.Step →
      d ≤ q • HMat.diagId s → a ≤ u → u + d ≤ b → P u → P (u + d)) :
    ∀ (m : List (HMat ℕ)) (u : HMat ℕ),
      u.Width s → a ≤ u → u + m.sum ≤ b → (∀ D ∈ m, D.Step ∧ D.On s) → P u → P (u + m.sum)
  | [], u, _, _, _, _, pu => by
    rw [List.sum_nil, add_zero]
    exact pu
  | d :: ds, u, wu, lo, hi, hm, pu => by
    obtain ⟨hd, hon⟩ := hm d (by simp)
    obtain ⟨n, e, he, se, eb, ne⟩ := shrink hon hd hq
    have hds_nn : 0 ≤ ds.sum := list_sum_nonneg ds (fun x hx => hm x (by simp [hx]))
    have hi' : (u + d) + ds.sum ≤ b := by
      rw [List.sum_cons, ← add_assoc] at hi
      exact hi
    have hud : u + d ≤ b :=
      (le_add_of_nonneg_right hds_nn).trans hi'
    have hpush : P (u + d) := by
      have hud' : u + n • e ≤ b := by rw [ne]; exact hud
      have hp' : P (u + n • e) := walk_nsmul step he se eb wu lo pu n hud'
      rw [ne] at hp'
      exact hp'
    have hrec := walk_list hq step ds (u + d)
      (width_add wu ⟨step_allowed hd, hon⟩)
      (lo.trans (le_add_of_nonneg_right (step_nonneg hd)))
      hi'
      (fun x hx => hm x (by simp [hx]))
      hpush
    rw [List.sum_cons, ← add_assoc]
    exact hrec

lemma diagId_apply (s : Finset ℕ) (i j : ℕ) :
    HMat.diagId s i j = if i ∈ s ∧ i = j then 1 else 0 := by
  change (QMat.diagId s) i j = _
  unfold QMat.diagId
  rw [QMat.of_apply]
  by_cases h : i ∈ s ∧ i = j <;> simp [h]

lemma width_diagId (s : Finset ℕ) : (HMat.diagId s).Width s := by
  refine ⟨⟨fun {i j} hz => ?_, fun i j => ?_⟩, ⟨fun {i j} hz => ?_, fun {i j} hz => ?_⟩⟩
  · rw [diagId_apply] at hz
    by_cases h : i ∈ s ∧ i = j
    · rw [h.2]
    · simp [h] at hz
  · rw [diagId_apply]
    by_cases h : i ∈ s ∧ i = j
    · rw [ite_eq_left h]; exact one_mem _
    · rw [ite_eq_right h]; exact zero_mem _
  · rw [diagId_apply] at hz
    by_cases h : i ∈ s ∧ i = j
    · exact h.1
    · simp [h] at hz
  · rw [diagId_apply] at hz
    by_cases h : i ∈ s ∧ i = j
    · rw [← h.2]; exact h.1
    · simp [h] at hz

theorem penSteps : Conjectures.Bsd.LowerMixFixV1.PenSteps where
  bound := bound_diag
  walk {s a b} ha hb h {q} hq {P} base step := by
    have hdiff_w : (b - a).Width s := width_sub hb ha
    have hdiff_nn : 0 ≤ b - a := sub_nonneg.mpr h
    obtain ⟨l, hl, heq⟩ := exists_sum_steps_aux s.card rfl hdiff_w hdiff_nn
    have hsum : a + l.sum = b := by rw [← heq, add_sub_cancel]
    have hres := walk_list hq step l a ha le_rfl (by rw [hsum]) hl base
    rw [hsum] at hres
    exact hres

end Conjectures.Bsd.LowerMixFixP461RestorationFixed.Steps
