import Conjectures.ArxivProblems.KuperbergArea.Defs

namespace KuperbergArea

/-!
# Section 5.7 Pure-Integer Dyadic SOS Certificates for the Nine Quadratics
Cleanroom U^T M U = A weighted-diagonal-dominance verification over Z[g].
-/

structure QgInt where
  a : ℤ
  b : ℤ
  deriving DecidableEq

def QgInt.zero : QgInt := ⟨0, 0⟩
def QgInt.add (x y : QgInt) : QgInt := ⟨x.a + y.a, x.b + y.b⟩
def QgInt.scale (c : ℤ) (x : QgInt) : QgInt := ⟨c * x.a, c * x.b⟩

def QgInt.lo (x : QgInt) : ℤ :=
  10000000 * x.a + if 0 ≤ x.b then 6180339 * x.b else 6180340 * x.b

noncomputable section

def QgInt.eval (x : QgInt) : ℝ :=
  (x.a : ℝ) + (x.b : ℝ) * gGold

private lemma gGold_gt_rat : (6180339 / 10000000 : ℝ) < gGold := by
  unfold gGold
  linarith [sqrt5_gt]

private lemma gGold_lt_rat : gGold < (6180340 / 10000000 : ℝ) := by
  unfold gGold
  linarith [sqrt5_lt]

private lemma QgInt.eval_zero : QgInt.zero.eval = 0 := by
  simp [QgInt.zero, QgInt.eval]

private lemma QgInt.eval_add (x y : QgInt) : (x.add y).eval = x.eval + y.eval := by
  simp only [QgInt.add, QgInt.eval, Int.cast_add]
  ring

private lemma QgInt.eval_scale (c : ℤ) (x : QgInt) :
    (x.scale c).eval = (c : ℝ) * x.eval := by
  simp only [QgInt.scale, QgInt.eval, Int.cast_mul]
  ring

private lemma QgInt.lo_le_eval (x : QgInt) : (x.lo : ℝ) ≤ 10000000 * x.eval := by
  unfold QgInt.lo QgInt.eval
  by_cases hb : 0 ≤ x.b
  · simp only [hb, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    have hbR : (0 : ℝ) ≤ (x.b : ℝ) := by exact_mod_cast hb
    nlinarith [gGold_gt_rat]
  · simp only [hb, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    have hbR : (x.b : ℝ) ≤ 0 := by
      have : x.b ≤ 0 := le_of_not_ge hb
      exact_mod_cast this
    nlinarith [gGold_lt_rat]

private lemma QgInt.eval_pos_of_lo {x : QgInt} (h : 0 < x.lo) : 0 < x.eval := by
  have hR : (0 : ℝ) < (x.lo : ℝ) := by exact_mod_cast h
  linarith [x.lo_le_eval]

private lemma QgInt.eval_nonneg_of_lo {x : QgInt} (h : 0 ≤ x.lo) : 0 ≤ x.eval := by
  have hR : (0 : ℝ) ≤ (x.lo : ℝ) := by exact_mod_cast h
  linarith [x.lo_le_eval]

end

private def sumFin6Int (f : Fin 6 → QgInt) : QgInt :=
  ((((f 0).add (f 1)).add (f 2)).add (f 3)).add ((f 4).add (f 5))

private def utmuInt (U : Fin 6 → Fin 6 → ℤ) (M : Fin 6 → Fin 6 → QgInt) (i j : Fin 6) : QgInt :=
  sumFin6Int fun k => sumFin6Int fun l => (M k l).scale (U k i * U l j)

private def diagReconInt (M : Fin 6 → Fin 6 → QgInt) (rem : Fin 6 → QgInt)
    (cHi cLo s : Fin 6 → Fin 6 → ℤ) (i : Fin 6) : QgInt :=
  (rem i).add (sumFin6Int fun j =>
    if i < j then (M i j).scale (s i j * cHi i j)
    else if j < i then (M j i).scale (s j i * cLo j i)
    else QgInt.zero)

noncomputable section

private lemma eval_sumFin6Int (f : Fin 6 → QgInt) :
    (sumFin6Int f).eval = ∑ i : Fin 6, (f i).eval := by
  unfold sumFin6Int
  simp only [QgInt.eval_add, Fin.sum_univ_six]
  ring

def evalQuad6Int (A : Fin 6 → Fin 6 → QgInt) (x : Fin 6 → ℝ) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6, (A i j).eval * x i * x j

private lemma quad_congruence_fin6 (M : Fin 6 → Fin 6 → ℝ) (U : Fin 6 → Fin 6 → ℝ) (x : Fin 6 → ℝ) :
    ∑ i : Fin 6, ∑ j : Fin 6, (∑ k : Fin 6, ∑ l : Fin 6, (U k i * U l j) * M k l) * x i * x j =
    ∑ k : Fin 6, ∑ l : Fin 6, M k l * (∑ i : Fin 6, U k i * x i) * (∑ j : Fin 6, U l j * x j) := by
  have hR : ∀ k l : Fin 6,
      M k l * (∑ i : Fin 6, U k i * x i) * (∑ j : Fin 6, U l j * x j) =
      ∑ i : Fin 6, ∑ j : Fin 6, (U k i * U l j) * M k l * x i * x j := by
    intro k l
    rw [Finset.mul_sum]
    refine (Finset.sum_comm.trans ?_).symm
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hL : ∀ i j : Fin 6,
      (∑ k : Fin 6, ∑ l : Fin 6, (U k i * U l j) * M k l) * x i * x j =
      ∑ k : Fin 6, ∑ l : Fin 6, (U k i * U l j) * M k l * x i * x j := by
    intro i j
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [hR, hL]
  calc ∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6, ∑ l : Fin 6, (U k i * U l j) * M k l * x i * x j
      = ∑ i : Fin 6, ∑ k : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, (U k i * U l j) * M k l * x i * x j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k : Fin 6, ∑ i : Fin 6, ∑ j : Fin 6, ∑ l : Fin 6, (U k i * U l j) * M k l * x i * x j :=
          Finset.sum_comm
    _ = ∑ k : Fin 6, ∑ i : Fin 6, ∑ l : Fin 6, ∑ j : Fin 6, (U k i * U l j) * M k l * x i * x j := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k : Fin 6, ∑ l : Fin 6, ∑ i : Fin 6, ∑ j : Fin 6, (U k i * U l j) * M k l * x i * x j := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_comm

private lemma fin6_symm_split (F : Fin 6 → Fin 6 → ℝ) (hsymm : ∀ k l, F k l = F l k) :
    ∑ k : Fin 6, ∑ l : Fin 6, F k l =
      (∑ k : Fin 6, F k k) + ∑ k : Fin 6, ∑ l : Fin 6, if k < l then 2 * F k l else 0 := by
  have htri : ∀ k l : Fin 6, F k l =
      (if k = l then F k l else 0) + (if k < l then F k l else 0) + (if l < k then F k l else 0) := by
    intro k l
    rcases lt_trichotomy k l with hlt | heq | hgt
    · simp only [ne_of_lt hlt, hlt, not_lt_of_gt hlt, ↓reduceIte, add_zero, zero_add]
    · subst heq; simp only [lt_irrefl, ↓reduceIte, add_zero]
    · simp only [ne_of_gt hgt, not_lt_of_gt hgt, hgt, ↓reduceIte, add_zero, zero_add]
  have hrew : (∑ k : Fin 6, ∑ l : Fin 6, F k l) =
      ∑ k : Fin 6, ∑ l : Fin 6,
        ((if k = l then F k l else 0) + (if k < l then F k l else 0) + (if l < k then F k l else 0)) :=
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => htri k l
  rw [hrew]
  simp_rw [Finset.sum_add_distrib]
  have hd : (∑ k : Fin 6, ∑ l : Fin 6, if k = l then F k l else 0) = ∑ k : Fin 6, F k k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hlow : (∑ k : Fin 6, ∑ l : Fin 6, if l < k then F k l else 0) =
      ∑ k : Fin 6, ∑ l : Fin 6, if k < l then F k l else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · exact hsymm l k
    · rfl
  rw [hd, hlow, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

private lemma fin6_diag_split (f g : Fin 6 → Fin 6 → ℝ) :
    (∑ k : Fin 6, ∑ l : Fin 6, if k < l then f k l else if l < k then g l k else 0) =
      (∑ k : Fin 6, ∑ l : Fin 6, if k < l then f k l else 0) +
      (∑ k : Fin 6, ∑ l : Fin 6, if k < l then g k l else 0) := by
  have h2 : ∀ k l : Fin 6,
      (if k < l then f k l else if l < k then g l k else 0) =
      (if k < l then f k l else 0) + (if l < k then g l k else 0) := by
    intro k l
    by_cases hkl : k < l
    · simp [hkl, not_lt_of_gt hkl]
    · by_cases hlk : l < k <;> simp [hkl, hlk]
  simp_rw [h2, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

private lemma quad_diag_dom_fin6
    (dP : ℝ) (M : Fin 6 → Fin 6 → ℝ) (rem : Fin 6 → ℝ)
    (cHi cLo s : Fin 6 → Fin 6 → ℝ) (y : Fin 6 → ℝ)
    (hMsymm : ∀ k l : Fin 6, M k l = M l k)
    (hMdiag : ∀ k : Fin 6, dP * M k k = rem k +
      ∑ l : Fin 6, (if k < l then cHi k l * (s k l * M k l)
        else if l < k then cLo l k * (s l k * M l k) else 0))
    (hpair : ∀ k l : Fin 6, k < l →
      cHi k l ≠ 0 ∧ cHi k l * cLo k l = dP * dP ∧ s k l ^ 2 = 1) :
    dP * ∑ k : Fin 6, ∑ l : Fin 6, M k l * y k * y l =
      (∑ k : Fin 6, rem k * y k ^ 2) +
      ∑ k : Fin 6, ∑ l : Fin 6, if k < l then
        ((s k l * M k l) / cHi k l) * (cHi k l * y k + s k l * dP * y l) ^ 2 else 0 := by
  have hpush : dP * ∑ k : Fin 6, ∑ l : Fin 6, M k l * y k * y l =
      ∑ k : Fin 6, ∑ l : Fin 6, dP * M k l * y k * y l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hpush]
  have hoff := fin6_symm_split (fun k l => dP * M k l * y k * y l)
    (fun k l => by rw [hMsymm k l]; ring)
  rw [hoff]
  have hdiag : (∑ k : Fin 6, dP * M k k * y k * y k) =
      (∑ k : Fin 6, rem k * y k ^ 2) +
      (∑ k : Fin 6, ∑ l : Fin 6, if k < l then cHi k l * (s k l * M k l) * y k ^ 2 else 0) +
      (∑ k : Fin 6, ∑ l : Fin 6, if k < l then cLo k l * (s k l * M k l) * y l ^ 2 else 0) := by
    have h1 : (∑ k : Fin 6, dP * M k k * y k * y k) =
        (∑ k : Fin 6, rem k * y k ^ 2) +
        ∑ k : Fin 6, ∑ l : Fin 6,
          (if k < l then cHi k l * (s k l * M k l) * y k ^ 2
           else if l < k then cLo l k * (s l k * M l k) * y k ^ 2 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : dP * M k k * y k * y k = (dP * M k k) * y k ^ 2 := by ring
      rw [hk, hMdiag k, add_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> ring
    rw [h1, add_assoc]
    congr 1
    exact fin6_diag_split
      (fun k l => cHi k l * (s k l * M k l) * y k ^ 2)
      (fun k l => cLo k l * (s k l * M k l) * y l ^ 2)
  rw [hdiag]
  have hterm : ∀ k l : Fin 6, k < l →
      ((s k l * M k l) / cHi k l) * (cHi k l * y k + s k l * dP * y l) ^ 2 =
      cHi k l * (s k l * M k l) * y k ^ 2 +
      cLo k l * (s k l * M k l) * y l ^ 2 +
      2 * (dP * M k l * y k * y l) := by
    intro k l hkl
    obtain ⟨hchi0, hprod, hs2⟩ := hpair k l hkl
    field_simp [hchi0]
    linear_combination (s k l * M k l * y l ^ 2 * dP ^ 2) * hs2
      - (s k l * M k l * y l ^ 2) * hprod
      + (2 * cHi k l * dP * M k l * y k * y l) * hs2
  have hcomb :
      (∑ k : Fin 6, ∑ l : Fin 6, if k < l then cHi k l * (s k l * M k l) * y k ^ 2 else 0) +
      (∑ k : Fin 6, ∑ l : Fin 6, if k < l then cLo k l * (s k l * M k l) * y l ^ 2 else 0) +
      (∑ k : Fin 6, ∑ l : Fin 6, if k < l then 2 * (dP * M k l * y k * y l) else 0) =
      ∑ k : Fin 6, ∑ l : Fin 6, if k < l then
        ((s k l * M k l) / cHi k l) * (cHi k l * y k + s k l * dP * y l) ^ 2 else 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hkl : k < l
    · simp only [hkl, ↓reduceIte]; exact (hterm k l hkl).symm
    · simp [hkl]
  linarith

private lemma quad6_pos_of_int_cert
    (dA dU dM dP : ℤ) (hdA : 0 < dA) (hdU : 0 < dU) (hdM : 0 < dM) (hdP : 0 < dP)
    (A M : Fin 6 → Fin 6 → QgInt) (U : Fin 6 → Fin 6 → ℤ)
    (rem : Fin 6 → QgInt) (cHi cLo s : Fin 6 → Fin 6 → ℤ)
    (hA : ∀ i j : Fin 6, (A i j).scale (dU * dU * dM) = (utmuInt U M i j).scale dA)
    (hMsymm : ∀ i j : Fin 6, M i j = M j i)
    (hMdiag : ∀ i : Fin 6, (M i i).scale dP = diagReconInt M rem cHi cLo s i)
    (hrem : ∀ i : Fin 6, 0 < (rem i).lo)
    (hpair : ∀ i j : Fin 6, i < j →
      0 ≤ ((M i j).scale (s i j)).lo ∧ 0 < cHi i j ∧ cHi i j * cLo i j = dP * dP ∧
      (s i j = 1 ∨ s i j = -1))
    (hU5 : U 5 0 = 0 ∧ U 5 1 = 0 ∧ U 5 2 = 0 ∧ U 5 3 = 0 ∧ U 5 4 = 0 ∧ U 5 5 = dU)
    (x : Fin 6 → ℝ) (hx5 : x 5 = 1) :
    0 < evalQuad6Int A x := by
  let y : Fin 6 → ℝ := fun k => ∑ i : Fin 6, (U k i : ℝ) * x i
  have hxy : ((dU * dU * dM : ℤ) : ℝ) * evalQuad6Int A x =
      (dA : ℝ) * ∑ k : Fin 6, ∑ l : Fin 6, (M k l).eval * y k * y l := by
    unfold evalQuad6Int
    rw [Finset.mul_sum]
    have h1 : ∀ i j : Fin 6,
        ((dU * dU * dM : ℤ) : ℝ) * (A i j).eval =
        (dA : ℝ) * ∑ k : Fin 6, ∑ l : Fin 6, ((U k i : ℝ) * (U l j : ℝ)) * (M k l).eval := by
      intro i j
      have h := congrArg QgInt.eval (hA i j)
      simp only [QgInt.eval_scale, utmuInt, eval_sumFin6Int, Int.cast_mul] at h ⊢
      exact h
    calc ∑ i : Fin 6, ((dU * dU * dM : ℤ) : ℝ) * ∑ j : Fin 6, (A i j).eval * x i * x j
        = ∑ i : Fin 6, ∑ j : Fin 6, (((dU * dU * dM : ℤ) : ℝ) * (A i j).eval) * x i * x j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin 6, ∑ j : Fin 6,
            (dA : ℝ) * ((∑ k : Fin 6, ∑ l : Fin 6, ((U k i : ℝ) * (U l j : ℝ)) * (M k l).eval) * x i * x j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [h1 i j]; ring
      _ = (dA : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6,
            (∑ k : Fin 6, ∑ l : Fin 6, ((U k i : ℝ) * (U l j : ℝ)) * (M k l).eval) * x i * x j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = (dA : ℝ) * ∑ k : Fin 6, ∑ l : Fin 6, (M k l).eval * y k * y l := by
            congr 1
            exact quad_congruence_fin6 (fun k l => (M k l).eval) (fun k i => (U k i : ℝ)) x
  have hy5 : y 5 = (dU : ℝ) := by
    simp only [y, Fin.sum_univ_six, hU5.1, hU5.2.1, hU5.2.2.1, hU5.2.2.2.1, hU5.2.2.2.2.1,
      hU5.2.2.2.2.2, hx5, Int.cast_zero]
    ring
  have hdiag_eval : ∀ k : Fin 6, (dP : ℝ) * (M k k).eval = (rem k).eval +
      ∑ l : Fin 6, (if k < l then (cHi k l : ℝ) * ((s k l : ℝ) * (M k l).eval)
        else if l < k then (cLo l k : ℝ) * ((s l k : ℝ) * (M l k).eval)
        else 0) := by
    intro k
    have h := congrArg QgInt.eval (hMdiag k)
    simp only [QgInt.eval_scale, diagReconInt, QgInt.eval_add, eval_sumFin6Int] at h
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · simp only [QgInt.eval_scale, Int.cast_mul]; ring
    · simp only [QgInt.eval_scale, Int.cast_mul]; ring
    · exact QgInt.eval_zero
  have hsplit := quad_diag_dom_fin6 (dP : ℝ) (fun k l => (M k l).eval) (fun k => (rem k).eval)
    (fun k l => (cHi k l : ℝ)) (fun k l => (cLo k l : ℝ)) (fun k l => (s k l : ℝ)) y
    (fun k l => congrArg QgInt.eval (hMsymm k l))
    hdiag_eval
    (fun k l hkl => by
      have hp := hpair k l hkl
      refine ⟨ne_of_gt (by exact_mod_cast hp.2.1), by exact_mod_cast hp.2.2.1, ?_⟩
      rcases hp.2.2.2 with hs | hs <;> simp [hs])
  have hdAR : (0 : ℝ) < (dA : ℝ) := by exact_mod_cast hdA
  have hdUR : (0 : ℝ) < (dU : ℝ) := by exact_mod_cast hdU
  have hdMR : (0 : ℝ) < (dM : ℝ) := by exact_mod_cast hdM
  have hdPR : (0 : ℝ) < (dP : ℝ) := by exact_mod_cast hdP
  have h1 : 0 < ∑ k : Fin 6, (rem k).eval * (y k) ^ 2 := by
    have hnon : ∀ k ∈ (Finset.univ : Finset (Fin 6)), 0 ≤ (rem k).eval * (y k) ^ 2 := by
      intro k _
      have hrk : 0 < (rem k).eval := QgInt.eval_pos_of_lo (hrem k)
      positivity
    have h5 : 0 < (rem 5).eval * (y 5) ^ 2 := by
      rw [hy5]
      have hr5 : 0 < (rem 5).eval := QgInt.eval_pos_of_lo (hrem 5)
      positivity
    exact Finset.sum_pos' hnon ⟨5, Finset.mem_univ 5, h5⟩
  have h2 : 0 ≤ ∑ k : Fin 6, ∑ l : Fin 6, if k < l then
      (((s k l : ℝ) * (M k l).eval) / (cHi k l : ℝ)) *
        ((cHi k l : ℝ) * y k + (s k l : ℝ) * (dP : ℝ) * y l) ^ 2 else 0 := by
    refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => ?_
    split_ifs with hkl
    · have hp := hpair k l hkl
      have hc : 0 ≤ (s k l : ℝ) * (M k l).eval := by
        have := QgInt.eval_nonneg_of_lo hp.1
        simpa [QgInt.eval_scale] using this
      have hchi : (0 : ℝ) < (cHi k l : ℝ) := by exact_mod_cast hp.2.1
      positivity
    · exact le_rfl
  have hpos_M : 0 < ∑ k : Fin 6, ∑ l : Fin 6, (M k l).eval * y k * y l := by
    have hdpM : 0 < (dP : ℝ) * ∑ k : Fin 6, ∑ l : Fin 6, (M k l).eval * y k * y l := by
      rw [hsplit]; exact add_pos_of_pos_of_nonneg h1 h2
    exact pos_of_mul_pos_right hdpM (le_of_lt hdPR)
  have hscale_pos : (0 : ℝ) < ((dU * dU * dM : ℤ) : ℝ) := by
    push_cast; positivity
  have hprod_pos : 0 < ((dU * dU * dM : ℤ) : ℝ) * evalQuad6Int A x := by
    rw [hxy]; exact mul_pos hdAR hpos_M
  exact pos_of_mul_pos_right hprod_pos (le_of_lt hscale_pos)

end

/-! ### Pure-Integer Dyadic SOS Certificate: q1am (1a-) -/
def q1am_dA : ℤ := 1241500000
private def q1am_dU : ℤ := 64
private def q1am_dM : ℤ := 43681397948284928000000
private def q1am_dP : ℤ := 32
def q1am_A : Fin 6 → Fin 6 → QgInt
  | 0, 0 => ⟨1377667720, 597106510⟩
  | 0, 1 => ⟨2915964530, 1466817590⟩
  | 0, 2 => ⟨(-1763289080), (-494635400)⟩
  | 0, 3 => ⟨0, 0⟩
  | 0, 4 => ⟨(-59840300), (-81194100)⟩
  | 0, 5 => ⟨(-221409110), 294856250⟩
  | 1, 0 => ⟨2915964530, 1466817590⟩
  | 1, 1 => ⟨8645246370, 1543816260⟩
  | 1, 2 => ⟨(-2595289855), (-4390637780)⟩
  | 1, 3 => ⟨149973200, (-413916100)⟩
  | 1, 4 => ⟨(-644835100), 1012070800⟩
  | 1, 5 => ⟨1326542750, (-2180384375)⟩
  | 2, 0 => ⟨(-1763289080), (-494635400)⟩
  | 2, 1 => ⟨(-2595289855), (-4390637780)⟩
  | 2, 2 => ⟨2935265080, 109273800⟩
  | 2, 3 => ⟨0, 0⟩
  | 2, 4 => ⟨0, 0⟩
  | 2, 5 => ⟨1033486675, (-1668265625)⟩
  | 3, 0 => ⟨0, 0⟩
  | 3, 1 => ⟨149973200, (-413916100)⟩
  | 3, 2 => ⟨0, 0⟩
  | 3, 3 => ⟨1952008540, 984111490⟩
  | 3, 4 => ⟨(-1165462900), (-368316590)⟩
  | 3, 5 => ⟨163480720, (-62075000)⟩
  | 4, 0 => ⟨(-59840300), (-81194100)⟩
  | 4, 1 => ⟨(-644835100), 1012070800⟩
  | 4, 2 => ⟨0, 0⟩
  | 4, 3 => ⟨(-1165462900), (-368316590)⟩
  | 4, 4 => ⟨787166390, 509025900⟩
  | 4, 5 => ⟨(-248300000), 434525000⟩
  | 5, 0 => ⟨(-221409110), 294856250⟩
  | 5, 1 => ⟨1326542750, (-2180384375)⟩
  | 5, 2 => ⟨1033486675, (-1668265625)⟩
  | 5, 3 => ⟨163480720, (-62075000)⟩
  | 5, 4 => ⟨(-248300000), 434525000⟩
  | 5, 5 => ⟨1441396398, (-2281256250)⟩
def q1am_M : Fin 6 → Fin 6 → QgInt
  | 0, 0 => ⟨48472373675252818903040, 21008817624503885496320⟩
  | 0, 1 => ⟨(-3436936393259420221440), 5652267319401570631680⟩
  | 0, 2 => ⟨(-6681062728463349186560), 11165518718681743360000⟩
  | 0, 3 => ⟨(-7993489435509139701760), 13351714402804013465600⟩
  | 0, 4 => ⟨(-1708328462401992130560), 2867449514451533824000⟩
  | 0, 5 => ⟨(-6383051160494003978240), 9618304456197480120320⟩
  | 1, 0 => ⟨(-3436936393259420221440), 5652267319401570631680⟩
  | 1, 1 => ⟨87266279957742632304640, (-70940938754757786337280)⟩
  | 1, 2 => ⟨96222933955573647933440, (-155146288640106336092160)⟩
  | 1, 3 => ⟨123352158379983492874240, (-199493535156296598159360)⟩
  | 1, 4 => ⟨17623733749956623728640, (-28027772521226447093760)⟩
  | 1, 5 => ⟨53892581237032694579200, (-86909912932747357716480)⟩
  | 2, 0 => ⟨(-6681062728463349186560), 11165518718681743360000⟩
  | 2, 1 => ⟨96222933955573647933440, (-155146288640106336092160)⟩
  | 2, 2 => ⟨111755077851225155174400, (-177529708236346627194880)⟩
  | 2, 3 => ⟨140114619664481176780800, (-226719193028194813870080)⟩
  | 2, 4 => ⟨26377105029362511380480, (-42687494783986101616640)⟩
  | 2, 5 => ⟨55390421905559823482880, (-89636871850499149701120)⟩
  | 3, 0 => ⟨(-7993489435509139701760), 13351714402804013465600⟩
  | 3, 1 => ⟨123352158379983492874240, (-199493535156296598159360)⟩
  | 3, 2 => ⟨140114619664481176780800, (-226719193028194813870080)⟩
  | 3, 3 => ⟨244645435120496815636480, (-255029342536462055833600)⟩
  | 3, 4 => ⟨29303793419235246714880, (-47985308630767908613120)⟩
  | 3, 5 => ⟨71139584143926662620160, (-114325723665928972130560)⟩
  | 4, 0 => ⟨(-1708328462401992130560), 2867449514451533824000⟩
  | 4, 1 => ⟨17623733749956623728640, (-28027772521226447093760)⟩
  | 4, 2 => ⟨26377105029362511380480, (-42687494783986101616640)⟩
  | 4, 3 => ⟨29303793419235246714880, (-47985308630767908613120)⟩
  | 4, 4 => ⟨9345518453590683032640, 2114806949167766364400⟩
  | 4, 5 => ⟨13645122526510211462320, (-22018245310668684664620)⟩
  | 5, 0 => ⟨(-6383051160494003978240), 9618304456197480120320⟩
  | 5, 1 => ⟨53892581237032694579200, (-86909912932747357716480)⟩
  | 5, 2 => ⟨55390421905559823482880, (-89636871850499149701120)⟩
  | 5, 3 => ⟨71139584143926662620160, (-114325723665928972130560)⟩
  | 5, 4 => ⟨13645122526510211462320, (-22018245310668684664620)⟩
  | 5, 5 => ⟨35587463300190663946276, (-57509957900951160287625)⟩
private def q1am_U : Fin 6 → Fin 6 → ℤ
  | 0, 0 => 64
  | 0, 1 => 140
  | 0, 2 => (-76)
  | 0, 3 => 0
  | 0, 4 => (-4)
  | 0, 5 => (-1)
  | 1, 0 => 0
  | 1, 1 => 64
  | 1, 2 => (-41)
  | 1, 3 => (-5)
  | 1, 4 => 11
  | 1, 5 => 3
  | 2, 0 => 0
  | 2, 1 => 0
  | 2, 2 => 64
  | 2, 3 => (-74)
  | 2, 4 => 11
  | 2, 5 => (-3)
  | 3, 0 => 0
  | 3, 1 => 0
  | 3, 2 => 0
  | 3, 3 => 64
  | 3, 4 => (-35)
  | 3, 5 => 3
  | 4, 0 => 0
  | 4, 1 => 0
  | 4, 2 => 0
  | 4, 3 => 0
  | 4, 4 => 64
  | 4, 5 => 16
  | 5, 0 => 0
  | 5, 1 => 0
  | 5, 2 => 0
  | 5, 3 => 0
  | 5, 4 => 0
  | 5, 5 => 64
private def q1am_rem : Fin 6 → QgInt
  | 0 => ⟨(-3654845753380139759042560), 8300595347103603973160960⟩
  | 1 => ⟨(-69675223837959536194355200), 114581063761053789653565440⟩
  | 2 => ⟨18582726167031286983557120, (-29972897158688813788692480)⟩
  | 3 => ⟨(-48899643549863537306501120), 82774023876878162058608640⟩
  | 4 => ⟨(-4784897211072235841443840), 8243815985276736642987520⟩
  | 5 => ⟨1201655051633866756110112, (-1943975708556222548711880)⟩
private def q1am_cHi : Fin 6 → Fin 6 → ℤ
  | 0, 1 => 32
  | 0, 2 => 128
  | 0, 3 => 32
  | 0, 4 => 64
  | 0, 5 => 1024
  | 1, 2 => 128
  | 1, 3 => 32
  | 1, 4 => 64
  | 1, 5 => 1024
  | 2, 3 => 8
  | 2, 4 => 16
  | 2, 5 => 256
  | 3, 4 => 64
  | 3, 5 => 1024
  | 4, 5 => 512
  | _, _ => 32
private def q1am_cLo : Fin 6 → Fin 6 → ℤ
  | 0, 1 => 32
  | 0, 2 => 8
  | 0, 3 => 32
  | 0, 4 => 16
  | 0, 5 => 1
  | 1, 2 => 8
  | 1, 3 => 32
  | 1, 4 => 16
  | 1, 5 => 1
  | 2, 3 => 128
  | 2, 4 => 64
  | 2, 5 => 4
  | 3, 4 => 16
  | 3, 5 => 1
  | 4, 5 => 2
  | _, _ => 32
private def q1am_s : Fin 6 → Fin 6 → ℤ
  | 0, 1 => 1
  | 0, 2 => 1
  | 0, 3 => 1
  | 0, 4 => 1
  | 0, 5 => (-1)
  | 1, 2 => 1
  | 1, 3 => 1
  | 1, 4 => 1
  | 1, 5 => 1
  | 2, 3 => (-1)
  | 2, 4 => (-1)
  | 2, 5 => (-1)
  | 3, 4 => (-1)
  | 3, 5 => 1
  | 4, 5 => 1
  | _, _ => 1

theorem q1am_int_pos (s w ell t d : ℝ) :
    0 < evalQuad6Int q1am_A ![s, w, ell, t, d, 1] := by
  refine quad6_pos_of_int_cert q1am_dA q1am_dU q1am_dM q1am_dP
    (by decide) (by decide) (by decide) (by decide)
    q1am_A q1am_M q1am_U q1am_rem q1am_cHi q1am_cLo q1am_s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ![s, w, ell, t, d, 1] rfl


/-! ### Pure-Integer Dyadic SOS Certificate: q1bm (1b-) -/
def q1bm_dA : ℤ := 9932000000
private def q1bm_dU : ℤ := 64
private def q1bm_dM : ℤ := 11182437874760941568000000
private def q1bm_dP : ℤ := 32
def q1bm_A : Fin 6 → Fin 6 → QgInt
  | 0, 0 => ⟨11021341760, 4776852080⟩
  | 0, 1 => ⟨23327716240, 11734540720⟩
  | 0, 2 => ⟨(-14106312640), (-3957083200)⟩
  | 0, 3 => ⟨0, 0⟩
  | 0, 4 => ⟨(-478722400), (-649552800)⟩
  | 0, 5 => ⟨(-2073205680), 2358850000⟩
  | 1, 0 => ⟨23327716240, 11734540720⟩
  | 1, 1 => ⟨69161970960, 12350530080⟩
  | 1, 2 => ⟨(-20762318840), (-35125102240)⟩
  | 1, 3 => ⟨1199785600, (-3311328800)⟩
  | 1, 4 => ⟨(-5158680800), 8096566400⟩
  | 1, 5 => ⟨11734258237, (-17443075000)⟩
  | 2, 0 => ⟨(-14106312640), (-3957083200)⟩
  | 2, 1 => ⟨(-20762318840), (-35125102240)⟩
  | 2, 2 => ⟨23482120640, 874190400⟩
  | 2, 3 => ⟨0, 0⟩
  | 2, 4 => ⟨0, 0⟩
  | 2, 5 => ⟨7447909963, (-13346125000)⟩
  | 3, 0 => ⟨0, 0⟩
  | 3, 1 => ⟨1199785600, (-3311328800)⟩
  | 3, 2 => ⟨0, 0⟩
  | 3, 3 => ⟨15616068320, 7872891920⟩
  | 3, 4 => ⟨(-9323703200), (-2946532720)⟩
  | 3, 5 => ⟨1307845760, (-496600000)⟩
  | 4, 0 => ⟨(-478722400), (-649552800)⟩
  | 4, 1 => ⟨(-5158680800), 8096566400⟩
  | 4, 2 => ⟨0, 0⟩
  | 4, 3 => ⟨(-9323703200), (-2946532720)⟩
  | 4, 4 => ⟨6297331120, 4072207200⟩
  | 4, 5 => ⟨(-1986400000), 3476200000⟩
  | 5, 0 => ⟨(-2073205680), 2358850000⟩
  | 5, 1 => ⟨11734258237, (-17443075000)⟩
  | 5, 2 => ⟨7447909963, (-13346125000)⟩
  | 5, 3 => ⟨1307845760, (-496600000)⟩
  | 5, 4 => ⟨(-1986400000), 3476200000⟩
  | 5, 5 => ⟨10957498864, (-16610083126)⟩
def q1bm_M : Fin 6 → Fin 6 → QgInt
  | 0, 0 => ⟨12408927660864721639178240, 5378257311872994687057920⟩
  | 0, 1 => ⟨(-879855716674411576688640), 1446980433766802081710080⟩
  | 0, 2 => ⟨(-1710352058486617391759360), 2858372791982526300160000⟩
  | 0, 3 => ⟨(-2046333295490339763650560), 3418038887117827447193600⟩
  | 0, 4 => ⟨(-437332086374909985423360), 734067075699592658944000⟩
  | 0, 5 => ⟨(-1624184267802915918315520), 2698563903367826311741440⟩
  | 1, 0 => ⟨(-879855716674411576688640), 1446980433766802081710080⟩
  | 1, 1 => ⟨22340167669182113869987840, (-18160880321217993302343680)⟩
  | 1, 2 => ⟨24633071092626853870960640, (-39717449891867222039592960)⟩
  | 1, 3 => ⟨31578152545275774175805440, (-51070345000011929128796160)⟩
  | 1, 4 => ⟨4511675839988895674531840, (-7175109765433970456002560)⟩
  | 1, 5 => ⟨14281319435192691618480128, (-23129454083891868802744320)⟩
  | 2, 0 => ⟨(-1710352058486617391759360), 2858372791982526300160000⟩
  | 2, 1 => ⟨24633071092626853870960640, (-39717449891867222039592960)⟩
  | 2, 2 => ⟨28609299929913639724646400, (-45447605308504736561889280)⟩
  | 2, 3 => ⟨35869342634107181255884800, (-58040113415217872350740480)⟩
  | 2, 4 => ⟨6752538887516802913402880, (-10927998664700442013859840)⟩
  | 2, 5 => ⟨12773740687410693319163904, (-20669898101709761395425280)⟩
  | 3, 0 => ⟨(-2046333295490339763650560), 3418038887117827447193600⟩
  | 3, 1 => ⟨31578152545275774175805440, (-51070345000011929128796160)⟩
  | 3, 2 => ⟨35869342634107181255884800, (-58040113415217872350740480)⟩
  | 3, 3 => ⟨62629231390847184802938880, (-65287511689334286293401600)⟩
  | 3, 4 => ⟨7501771115324223159009280, (-12284239009476584604958720)⟩
  | 3, 5 => ⟨16101043049827741550198784, (-26256490532058256052244480)⟩
  | 4, 0 => ⟨(-437332086374909985423360), 734067075699592658944000⟩
  | 4, 1 => ⟨4511675839988895674531840, (-7175109765433970456002560)⟩
  | 4, 2 => ⟨6752538887516802913402880, (-10927998664700442013859840)⟩
  | 4, 3 => ⟨7501771115324223159009280, (-12284239009476584604958720)⟩
  | 4, 4 => ⟨2392452724119214856355840, 541390578986948189286400⟩
  | 4, 5 => ⟨3217121646099103549032192, (-5212492147248543295660480)⟩
  | 5, 0 => ⟨(-1624184267802915918315520), 2698563903367826311741440⟩
  | 5, 1 => ⟨14281319435192691618480128, (-23129454083891868802744320)⟩
  | 5, 2 => ⟨12773740687410693319163904, (-20669898101709761395425280)⟩
  | 5, 3 => ⟨16101043049827741550198784, (-26256490532058256052244480)⟩
  | 5, 4 => ⟨3217121646099103549032192, (-5212492147248543295660480)⟩
  | 5, 5 => ⟨5754937331123189584029444, (-9296054807615872556774209)⟩
private def q1bm_U : Fin 6 → Fin 6 → ℤ
  | 0, 0 => 64
  | 0, 1 => 140
  | 0, 2 => (-76)
  | 0, 3 => 0
  | 0, 4 => (-4)
  | 0, 5 => (-3)
  | 1, 0 => 0
  | 1, 1 => 64
  | 1, 2 => (-41)
  | 1, 3 => (-5)
  | 1, 4 => 11
  | 1, 5 => 15
  | 2, 0 => 0
  | 2, 1 => 0
  | 2, 2 => 64
  | 2, 3 => (-74)
  | 2, 4 => 11
  | 2, 5 => (-10)
  | 3, 0 => 0
  | 3, 1 => 0
  | 3, 2 => 0
  | 3, 3 => 64
  | 3, 4 => (-35)
  | 3, 5 => 4
  | 4, 0 => 0
  | 4, 1 => 0
  | 4, 2 => 0
  | 4, 3 => 0
  | 4, 4 => 64
  | 4, 5 => 9
  | 5, 0 => 0
  | 5, 1 => 0
  | 5, 2 => 0
  | 5, 3 => 0
  | 5, 4 => 0
  | 5, 5 => 64
private def q1bm_rem : Fin 6 → QgInt
  | 0 => ⟨2400802740781410300911943680, (-3159757831555563754755194880)⟩
  | 1 => ⟨10914830614920373639338524672, (-17134720874917626843926364160)⟩
  | 2 => ⟨4397188824734378365722558464, (-7090113553067722972321546240)⟩
  | 3 => ⟨22617974480084052842838491136, (-35666298697028129180688056320)⟩
  | 4 => ⟨2210726096562995078484066304, (-3444354536520375423134433280)⟩
  | 5 => ⟨273693747390606396150656640, (-442662839064362005156527008)⟩
private def q1bm_cHi : Fin 6 → Fin 6 → ℤ
  | 0, 1 => 32
  | 0, 2 => 128
  | 0, 3 => 32
  | 0, 4 => 64
  | 0, 5 => 1024
  | 1, 2 => 128
  | 1, 3 => 32
  | 1, 4 => 64
  | 1, 5 => 1024
  | 2, 3 => 8
  | 2, 4 => 16
  | 2, 5 => 256
  | 3, 4 => 64
  | 3, 5 => 1024
  | 4, 5 => 512
  | _, _ => 32
private def q1bm_cLo : Fin 6 → Fin 6 → ℤ
  | 0, 1 => 32
  | 0, 2 => 8
  | 0, 3 => 32
  | 0, 4 => 16
  | 0, 5 => 1
  | 1, 2 => 8
  | 1, 3 => 32
  | 1, 4 => 16
  | 1, 5 => 1
  | 2, 3 => 128
  | 2, 4 => 64
  | 2, 5 => 4
  | 3, 4 => 16
  | 3, 5 => 1
  | 4, 5 => 2
  | _, _ => 32
private def q1bm_s : Fin 6 → Fin 6 → ℤ
  | 0, 1 => 1
  | 0, 2 => 1
  | 0, 3 => 1
  | 0, 4 => 1
  | 0, 5 => 1
  | 1, 2 => 1
  | 1, 3 => 1
  | 1, 4 => 1
  | 1, 5 => (-1)
  | 2, 3 => (-1)
  | 2, 4 => (-1)
  | 2, 5 => (-1)
  | 3, 4 => (-1)
  | 3, 5 => (-1)
  | 4, 5 => (-1)
  | _, _ => 1

theorem q1bm_int_pos (s w ell t d : ℝ) :
    0 < evalQuad6Int q1bm_A ![s, w, ell, t, d, 1] := by
  refine quad6_pos_of_int_cert q1bm_dA q1bm_dU q1bm_dM q1bm_dP
    (by decide) (by decide) (by decide) (by decide)
    q1bm_A q1bm_M q1bm_U q1bm_rem q1bm_cHi q1bm_cLo q1bm_s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ![s, w, ell, t, d, 1] rfl


/-! ### Pure-Integer Dyadic SOS Certificate: q1ap (1a+) -/
def q1ap_dA : ℤ := 2483000000
private def q1ap_dU : ℤ := 32
private def q1ap_dM : ℤ := 87362795896569856000000
private def q1ap_dP : ℤ := 32
def q1ap_A : Fin 6 → Fin 6 → QgInt
  | 0, 0 => ⟨6846862100, (-8452465450)⟩
  | 0, 1 => ⟨12229421650, (-14160106550)⟩
  | 0, 2 => ⟨(-8757298900), 11087048000⟩
  | 0, 3 => ⟨0, 0⟩
  | 0, 4 => ⟨(-946333375), 1419034500⟩
  | 0, 5 => ⟨(-356558800), 589712500⟩
  | 1, 0 => ⟨12229421650, (-14160106550)⟩
  | 1, 1 => ⟨28078472850, (-31358629200)⟩
  | 1, 2 => ⟨(-11317187150), 10454575100⟩
  | 1, 3 => ⟨(-167292125), 34762000⟩
  | 1, 4 => ⟨(-1864733000), 3030501500⟩
  | 1, 5 => ⟨2653085500, (-4360768750)⟩
  | 2, 0 => ⟨(-8757298900), 11087048000⟩
  | 2, 1 => ⟨(-11317187150), 10454575100⟩
  | 2, 2 => ⟨16851878900, (-21058776000)⟩
  | 2, 3 => ⟨0, 0⟩
  | 2, 4 => ⟨0, 0⟩
  | 2, 5 => ⟨2066973350, (-3336531250)⟩
  | 3, 0 => ⟨0, 0⟩
  | 3, 1 => ⟨(-167292125), 34762000⟩
  | 3, 2 => ⟨0, 0⟩
  | 3, 3 => ⟨2223052700, 113645450⟩
  | 3, 4 => ⟨(-1592802125), 542881550⟩
  | 3, 5 => ⟨154442600, (-124150000)⟩
  | 4, 0 => ⟨(-946333375), 1419034500⟩
  | 4, 1 => ⟨(-1864733000), 3030501500⟩
  | 4, 2 => ⟨0, 0⟩
  | 4, 3 => ⟨(-1592802125), 542881550⟩
  | 4, 4 => ⟨811199200, 442989000⟩
  | 4, 5 => ⟨(-496600000), 869050000⟩
  | 5, 0 => ⟨(-356558800), 589712500⟩
  | 5, 1 => ⟨2653085500, (-4360768750)⟩
  | 5, 2 => ⟨2066973350, (-3336531250)⟩
  | 5, 3 => ⟨154442600, (-124150000)⟩
  | 5, 4 => ⟨(-496600000), 869050000⟩
  | 5, 5 => ⟨2848289028, (-4562512500)⟩
def q1ap_M : Fin 6 → Fin 6 → QgInt
  | 0, 0 => ⟨240902543767321654067200, (-297394689460796810854400)⟩
  | 0, 1 => ⟨(-89161588233469532569600), 143042841477135938355200⟩
  | 0, 2 => ⟨(-77774284912943169536000), 126336404387254396518400⟩
  | 0, 3 => ⟨(-18436537739772113715200), 29724393095947091968000⟩
  | 0, 4 => ⟨(-24417153238421628518400), 38544982456819672678400⟩
  | 0, 5 => ⟨(-14630949083596141363200), 24276252058180386816000⟩
  | 1, 0 => ⟨(-89161588233469532569600), 143042841477135938355200⟩
  | 1, 1 => ⟨252377111013597433036800, (-337494880546811648409600)⟩
  | 1, 2 => ⟨318052070495443379814400, (-514366601104654860288000)⟩
  | 1, 3 => ⟨55478452112116101939200, (-89185649779360871219200)⟩
  | 1, 4 => ⟨1324843377227517132800, (-1753535563615856230400)⟩
  | 1, 5 => ⟨144087130653969337548800, (-232166965956745959833600)⟩
  | 2, 0 => ⟨(-77774284912943169536000), 126336404387254396518400⟩
  | 2, 1 => ⟨318052070495443379814400, (-514366601104654860288000)⟩
  | 2, 2 => ⟨499828134874583767449600, (-744971401524528178790400)⟩
  | 2, 3 => ⟨82936603722965529395200, (-133372469566911388057600)⟩
  | 2, 4 => ⟨(-33800210995066280345600), 56034890781166901657600⟩
  | 2, 5 => ⟨173376245289654181888000, (-280129115693280342016000)⟩
  | 3, 0 => ⟨(-18436537739772113715200), 29724393095947091968000⟩
  | 3, 1 => ⟨55478452112116101939200, (-89185649779360871219200)⟩
  | 3, 2 => ⟨82936603722965529395200, (-133372469566911388057600)⟩
  | 3, 3 => ⟨91846181117472119193600, (-19428781758987396710400)⟩
  | 3, 4 => ⟨(-17330612314471679590400), 26225659041907181977600⟩
  | 3, 5 => ⟨39939665801352707123200, (-64318414216057553638400)⟩
  | 4, 0 => ⟨(-24417153238421628518400), 38544982456819672678400⟩
  | 4, 1 => ⟨1324843377227517132800, (-1753535563615856230400)⟩
  | 4, 2 => ⟨(-33800210995066280345600), 56034890781166901657600⟩
  | 4, 3 => ⟨(-17330612314471679590400), 26225659041907181977600⟩
  | 4, 4 => ⟨(-14545797060186033100800), 45631208481318271667200⟩
  | 4, 5 => ⟨(-12654526329781414814400), 20568203519695167298400⟩
  | 5, 0 => ⟨(-14630949083596141363200), 24276252058180386816000⟩
  | 5, 1 => ⟨144087130653969337548800, (-232166965956745959833600)⟩
  | 5, 2 => ⟨173376245289654181888000, (-280129115693280342016000)⟩
  | 5, 3 => ⟨39939665801352707123200, (-64318414216057553638400)⟩
  | 5, 4 => ⟨(-12654526329781414814400), 20568203519695167298400⟩
  | 5, 5 => ⟨130182041123735311942746, (-210395496941594829272925)⟩
private def q1ap_U : Fin 6 → Fin 6 → ℤ
  | 0, 0 => 32
  | 0, 1 => 69
  | 0, 2 => (-38)
  | 0, 3 => 0
  | 0, 4 => (-1)
  | 0, 5 => 0
  | 1, 0 => 0
  | 1, 1 => 32
  | 1, 2 => (-20)
  | 1, 3 => (-4)
  | 1, 4 => 4
  | 1, 5 => (-2)
  | 2, 0 => 0
  | 2, 1 => 0
  | 2, 2 => 32
  | 2, 3 => (-3)
  | 2, 4 => 0
  | 2, 5 => (-1)
  | 3, 0 => 0
  | 3, 1 => 0
  | 3, 2 => 0
  | 3, 3 => 32
  | 3, 4 => (-17)
  | 3, 5 => 1
  | 4, 0 => 0
  | 4, 1 => 0
  | 4, 2 => 0
  | 4, 3 => 0
  | 4, 4 => 32
  | 4, 5 => 7
  | 5, 0 => 0
  | 5, 1 => 0
  | 5, 2 => 0
  | 5, 3 => 0
  | 5, 4 => 0
  | 5, 5 => 32
private def q1ap_rem : Fin 6 → QgInt
  | 0 => ⟨22662689658182387630080000, (-34465611667531379402342400)⟩
  | 1 => ⟨(-164537758016139161501696000), 267402137429187113884057600⟩
  | 2 => ⟨(-76863960749361591431987200), 126136348541726282167091200⟩
  | 3 => ⟨(-46741521486482468555980800), 79259736743929581535232000⟩
  | 4 => ⟨6406096983882319092940800, (-9799451202681598442291200)⟩
  | 5 => ⟨3674986030668058544711872, (-5941324949669241060642400)⟩
private def q1ap_cHi : Fin 6 → Fin 6 → ℤ
  | 0, 1 => 32
  | 0, 2 => 64
  | 0, 3 => 32
  | 0, 4 => 64
  | 0, 5 => 1024
  | 1, 2 => 64
  | 1, 3 => 32
  | 1, 4 => 64
  | 1, 5 => 1024
  | 2, 3 => 16
  | 2, 4 => 32
  | 2, 5 => 512
  | 3, 4 => 64
  | 3, 5 => 1024
  | 4, 5 => 512
  | _, _ => 32
private def q1ap_cLo : Fin 6 → Fin 6 → ℤ
  | 0, 1 => 32
  | 0, 2 => 16
  | 0, 3 => 32
  | 0, 4 => 16
  | 0, 5 => 1
  | 1, 2 => 16
  | 1, 3 => 32
  | 1, 4 => 16
  | 1, 5 => 1
  | 2, 3 => 64
  | 2, 4 => 32
  | 2, 5 => 2
  | 3, 4 => 16
  | 3, 5 => 1
  | 4, 5 => 2
  | _, _ => 32
private def q1ap_s : Fin 6 → Fin 6 → ℤ
  | 0, 1 => (-1)
  | 0, 2 => 1
  | 0, 3 => (-1)
  | 0, 4 => (-1)
  | 0, 5 => 1
  | 1, 2 => 1
  | 1, 3 => 1
  | 1, 4 => 1
  | 1, 5 => 1
  | 2, 3 => 1
  | 2, 4 => 1
  | 2, 5 => 1
  | 3, 4 => (-1)
  | 3, 5 => 1
  | 4, 5 => 1
  | _, _ => 1

theorem q1ap_int_pos (s w ell t d : ℝ) :
    0 < evalQuad6Int q1ap_A ![s, w, ell, t, d, 1] := by
  refine quad6_pos_of_int_cert q1ap_dA q1ap_dU q1ap_dM q1ap_dP
    (by decide) (by decide) (by decide) (by decide)
    q1ap_A q1ap_M q1ap_U q1ap_rem q1ap_cHi q1ap_cLo q1ap_s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ![s, w, ell, t, d, 1] rfl


/-! ### Pure-Integer Dyadic SOS Certificate: q1bp (1b+) -/
def q1bp_dA : ℤ := 9932000000
private def q1bp_dU : ℤ := 32
private def q1bp_dM : ℤ := 87362795896569856000000
private def q1bp_dP : ℤ := 32
def q1bp_A : Fin 6 → Fin 6 → QgInt
  | 0, 0 => ⟨27387448400, (-33809861800)⟩
  | 0, 1 => ⟨48917686600, (-56640426200)⟩
  | 0, 2 => ⟨(-35029195600), 44348192000⟩
  | 0, 3 => ⟨0, 0⟩
  | 0, 4 => ⟨(-3785333500), 5676138000⟩
  | 0, 5 => ⟨(-1728168000), 2358850000⟩
  | 1, 0 => ⟨48917686600, (-56640426200)⟩
  | 1, 1 => ⟨112313891400, (-125434516800)⟩
  | 1, 2 => ⟨(-45268748600), 41818300400⟩
  | 1, 3 => ⟨(-669168500), 139048000⟩
  | 1, 4 => ⟨(-7458932000), 12122006000⟩
  | 1, 5 => ⟨11734258237, (-17443075000)⟩
  | 2, 0 => ⟨(-35029195600), 44348192000⟩
  | 2, 1 => ⟨(-45268748600), 41818300400⟩
  | 2, 2 => ⟨67407515600, (-84235104000)⟩
  | 2, 3 => ⟨0, 0⟩
  | 2, 4 => ⟨0, 0⟩
  | 2, 5 => ⟨7447909963, (-13346125000)⟩
  | 3, 0 => ⟨0, 0⟩
  | 3, 1 => ⟨(-669168500), 139048000⟩
  | 3, 2 => ⟨0, 0⟩
  | 3, 3 => ⟨8892210800, 454581800⟩
  | 3, 4 => ⟨(-6371208500), 2171526200⟩
  | 3, 5 => ⟨617770400, (-496600000)⟩
  | 4, 0 => ⟨(-3785333500), 5676138000⟩
  | 4, 1 => ⟨(-7458932000), 12122006000⟩
  | 4, 2 => ⟨0, 0⟩
  | 4, 3 => ⟨(-6371208500), 2171526200⟩
  | 4, 4 => ⟨3244796800, 1771956000⟩
  | 4, 5 => ⟨(-1986400000), 3476200000⟩
  | 5, 0 => ⟨(-1728168000), 2358850000⟩
  | 5, 1 => ⟨11734258237, (-17443075000)⟩
  | 5, 2 => ⟨7447909963, (-13346125000)⟩
  | 5, 3 => ⟨617770400, (-496600000)⟩
  | 5, 4 => ⟨(-1986400000), 3476200000⟩
  | 5, 5 => ⟨10819483792, (-16610083126)⟩
def q1bp_M : Fin 6 → Fin 6 → QgInt
  | 0, 0 => ⟨240902543767321654067200, (-297394689460796810854400)⟩
  | 0, 1 => ⟨(-89161588233469532569600), 143042841477135938355200⟩
  | 0, 2 => ⟨(-77774284912943169536000), 126336404387254396518400⟩
  | 0, 3 => ⟨(-18436537739772113715200), 29724393095947091968000⟩
  | 0, 4 => ⟨(-24417153238421628518400), 38544982456819672678400⟩
  | 0, 5 => ⟨22727091728394538188800, (-37178223422092607488000)⟩
  | 1, 0 => ⟨(-89161588233469532569600), 143042841477135938355200⟩
  | 1, 1 => ⟨252377111013597433036800, (-337494880546811648409600)⟩
  | 1, 2 => ⟨318052070495443379814400, (-514366601104654860288000)⟩
  | 1, 3 => ⟨55478452112116101939200, (-89185649779360871219200)⟩
  | 1, 4 => ⟨1324843377227517132800, (-1753535563615856230400)⟩
  | 1, 5 => ⟨60603626328945179754496, (-98458841372652057395200)⟩
  | 2, 0 => ⟨(-77774284912943169536000), 126336404387254396518400⟩
  | 2, 1 => ⟨318052070495443379814400, (-514366601104654860288000)⟩
  | 2, 2 => ⟨499828134874583767449600, (-744971401524528178790400)⟩
  | 2, 3 => ⟨82936603722965529395200, (-133372469566911388057600)⟩
  | 2, 4 => ⟨(-33800210995066280345600), 56034890781166901657600⟩
  | 2, 5 => ⟨46352487160659689406464, (-75623557294144157286400)⟩
  | 3, 0 => ⟨(-18436537739772113715200), 29724393095947091968000⟩
  | 3, 1 => ⟨55478452112116101939200, (-89185649779360871219200)⟩
  | 3, 2 => ⟨82936603722965529395200, (-133372469566911388057600)⟩
  | 3, 3 => ⟨91846181117472119193600, (-19428781758987396710400)⟩
  | 3, 4 => ⟨(-17330612314471679590400), 26225659041907181977600⟩
  | 3, 5 => ⟨16497058453827448403968, (-27698655144461325286400)⟩
  | 4, 0 => ⟨(-24417153238421628518400), 38544982456819672678400⟩
  | 4, 1 => ⟨1324843377227517132800, (-1753535563615856230400)⟩
  | 4, 2 => ⟨(-33800210995066280345600), 56034890781166901657600⟩
  | 4, 3 => ⟨(-17330612314471679590400), 26225659041907181977600⟩
  | 4, 4 => ⟨(-14545797060186033100800), 45631208481318271667200⟩
  | 4, 5 => ⟨(-15309534164208004746304), 24462708742849520698400⟩
  | 5, 0 => ⟨22727091728394538188800, (-37178223422092607488000)⟩
  | 5, 1 => ⟨60603626328945179754496, (-98458841372652057395200)⟩
  | 5, 2 => ⟨46352487160659689406464, (-75623557294144157286400)⟩
  | 5, 3 => ⟨16497058453827448403968, (-27698655144461325286400)⟩
  | 5, 4 => ⟨(-15309534164208004746304), 24462708742849520698400⟩
  | 5, 5 => ⟨41306092851166264680554, (-66698739187223905404133)⟩
private def q1bp_U : Fin 6 → Fin 6 → ℤ
  | 0, 0 => 32
  | 0, 1 => 69
  | 0, 2 => (-38)
  | 0, 3 => 0
  | 0, 4 => (-1)
  | 0, 5 => (-1)
  | 1, 0 => 0
  | 1, 1 => 32
  | 1, 2 => (-20)
  | 1, 3 => (-4)
  | 1, 4 => 4
  | 1, 5 => 10
  | 2, 0 => 0
  | 2, 1 => 0
  | 2, 2 => 32
  | 2, 3 => (-3)
  | 2, 4 => 0
  | 2, 5 => (-1)
  | 3, 0 => 0
  | 3, 1 => 0
  | 3, 2 => 0
  | 3, 3 => 32
  | 3, 4 => (-17)
  | 3, 5 => 2
  | 4, 0 => 0
  | 4, 1 => 0
  | 4, 2 => 0
  | 4, 3 => 0
  | 4, 4 => 32
  | 4, 5 => 5
  | 5, 0 => 0
  | 5, 1 => 0
  | 5, 2 => 0
  | 5, 3 => 0
  | 5, 4 => 0
  | 5, 5 => 32
private def q1bp_rem : Fin 6 → QgInt
  | 0 => ⟨30953139726455945979494400, (-47677230344177493370470400)⟩
  | 1 => ⟨45065577134365304216879104, (-71158689276116455758233600)⟩
  | 2 => ⟨35637150265199110670778368, (-56009020027835061475737600)⟩
  | 3 => ⟨11049684150822010703839232, (-14965742281241750483763200)⟩
  | 4 => ⟨(-7911501989040263722139648), 13256375875741281812070400⟩
  | 5 => ⟨1483708653741391005445312, (-2400017071032960236277856)⟩
private def q1bp_cHi : Fin 6 → Fin 6 → ℤ
  | 0, 1 => 32
  | 0, 2 => 64
  | 0, 3 => 32
  | 0, 4 => 64
  | 0, 5 => 1024
  | 1, 2 => 64
  | 1, 3 => 32
  | 1, 4 => 64
  | 1, 5 => 1024
  | 2, 3 => 16
  | 2, 4 => 32
  | 2, 5 => 512
  | 3, 4 => 64
  | 3, 5 => 1024
  | 4, 5 => 512
  | _, _ => 32
private def q1bp_cLo : Fin 6 → Fin 6 → ℤ
  | 0, 1 => 32
  | 0, 2 => 16
  | 0, 3 => 32
  | 0, 4 => 16
  | 0, 5 => 1
  | 1, 2 => 16
  | 1, 3 => 32
  | 1, 4 => 16
  | 1, 5 => 1
  | 2, 3 => 64
  | 2, 4 => 32
  | 2, 5 => 2
  | 3, 4 => 16
  | 3, 5 => 1
  | 4, 5 => 2
  | _, _ => 32
private def q1bp_s : Fin 6 → Fin 6 → ℤ
  | 0, 1 => (-1)
  | 0, 2 => 1
  | 0, 3 => (-1)
  | 0, 4 => (-1)
  | 0, 5 => (-1)
  | 1, 2 => 1
  | 1, 3 => 1
  | 1, 4 => 1
  | 1, 5 => (-1)
  | 2, 3 => 1
  | 2, 4 => 1
  | 2, 5 => (-1)
  | 3, 4 => (-1)
  | 3, 5 => (-1)
  | 4, 5 => (-1)
  | _, _ => 1

theorem q1bp_int_pos (s w ell t d : ℝ) :
    0 < evalQuad6Int q1bp_A ![s, w, ell, t, d, 1] := by
  refine quad6_pos_of_int_cert q1bp_dA q1bp_dU q1bp_dM q1bp_dP
    (by decide) (by decide) (by decide) (by decide)
    q1bp_A q1bp_M q1bp_U q1bp_rem q1bp_cHi q1bp_cLo q1bp_s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ![s, w, ell, t, d, 1] rfl


/-! ### Pure-Integer Dyadic SOS Certificate: q2m (2-) -/
def q2m_dA : ℤ := 248300000
private def q2m_dU : ℤ := 8
private def q2m_dM : ℤ := 130180710400000
private def q2m_dP : ℤ := 4
def q2m_A : Fin 6 → Fin 6 → QgInt
  | 0, 0 => ⟨279506344, 79310920⟩
  | 0, 1 => ⟨445734026, 519649240⟩
  | 0, 2 => ⟨(-352657816), (-98927080)⟩
  | 0, 3 => ⟨0, 0⟩
  | 0, 4 => ⟨(-14649700), (-1738100)⟩
  | 0, 5 => ⟨(-152083750), 145876250⟩
  | 1, 0 => ⟨445734026, 519649240⟩
  | 1, 1 => ⟨1241686034, 1431218300⟩
  | 1, 2 => ⟨(-546370971), (-958348320)⟩
  | 1, 3 => ⟨15096640, (-82783220)⟩
  | 1, 4 => ⟨(-121567680), 162090240⟩
  | 1, 5 => ⟨(-121046250), (-150531875)⟩
  | 2, 0 => ⟨(-352657816), (-98927080)⟩
  | 2, 1 => ⟨(-546370971), (-958348320)⟩
  | 2, 2 => ⟨885013016, 21854760⟩
  | 2, 3 => ⟨0, 0⟩
  | 2, 4 => ⟨0, 0⟩
  | 2, 5 => ⟨287841775, (-333653125)⟩
  | 3, 0 => ⟨0, 0⟩
  | 3, 1 => ⟨15096640, (-82783220)⟩
  | 3, 2 => ⟨0, 0⟩
  | 3, 3 => ⟨395616008, 236932680⟩
  | 3, 4 => ⟨(-226984400), (-137560840)⟩
  | 3, 5 => ⟨(-37245000), (-12415000)⟩
  | 4, 0 => ⟨(-14649700), (-1738100)⟩
  | 4, 1 => ⟨(-121567680), 162090240⟩
  | 4, 2 => ⟨0, 0⟩
  | 4, 3 => ⟨(-226984400), (-137560840)⟩
  | 4, 4 => ⟨151747208, 162688340⟩
  | 4, 5 => ⟨12415000, 86905000⟩
  | 5, 0 => ⟨(-152083750), 145876250⟩
  | 5, 1 => ⟨(-121046250), (-150531875)⟩
  | 5, 2 => ⟨287841775, (-333653125)⟩
  | 5, 3 => ⟨(-37245000), (-12415000)⟩
  | 5, 4 => ⟨12415000, 86905000⟩
  | 5, 5 => ⟨218240802, (-207951250)⟩
def q2m_M : Fin 6 → Fin 6 → QgInt
  | 0, 0 => ⟨146541822083072, 41581763624960⟩
  | 0, 1 => ⟨(-114343826423808), 173689172131840⟩
  | 0, 2 => ⟨(-58888896643072), 86955509678080⟩
  | 0, 3 => ⟨(-21654090383360), 32580585226240⟩
  | 0, 4 => ⟨(-21214468403200), 19451600793600⟩
  | 0, 5 => ⟨(-71146825381888), 135515112765440⟩
  | 1, 0 => ⟨(-114343826423808), 173689172131840⟩
  | 1, 1 => ⟨367546797719552, (-309200123002880)⟩
  | 1, 2 => ⟨193511742144512, (-316756703150080)⟩
  | 1, 3 => ⟨78047304675328, (-121646852116480)⟩
  | 1, 4 => ⟨3284661655040, 11116939486720⟩
  | 1, 5 => ⟨221512448688896, (-354801480029440)⟩
  | 2, 0 => ⟨(-58888896643072), 86955509678080⟩
  | 2, 1 => ⟨193511742144512, (-316756703150080)⟩
  | 2, 2 => ⟨332362691264512, (-292692680622080)⟩
  | 2, 3 => ⟨69691797772288, (-97882297395200)⟩
  | 2, 4 => ⟨11209094332160, (-18742406058240)⟩
  | 2, 5 => ⟨192504935390080, (-306512252071040)⟩
  | 3, 0 => ⟨(-21654090383360), 32580585226240⟩
  | 3, 1 => ⟨78047304675328, (-121646852116480)⟩
  | 3, 2 => ⟨69691797772288, (-97882297395200)⟩
  | 3, 3 => ⟨227368173506816, 88641895584000⟩
  | 3, 4 => ⟨13369513454240, (-522781457760)⟩
  | 3, 5 => ⟨55032201182160, (-88441275820080)⟩
  | 4, 0 => ⟨(-21214468403200), 19451600793600⟩
  | 4, 1 => ⟨3284661655040, 11116939486720⟩
  | 4, 2 => ⟨11209094332160, (-18742406058240)⟩
  | 4, 3 => ⟨13369513454240, (-522781457760)⟩
  | 4, 4 => ⟨7455439229604, 50016327117220⟩
  | 4, 5 => ⟨7925038895458, (-15011584288030)⟩
  | 5, 0 => ⟨(-71146825381888), 135515112765440⟩
  | 5, 1 => ⟨221512448688896, (-354801480029440)⟩
  | 5, 2 => ⟨192504935390080, (-306512252071040)⟩
  | 5, 3 => ⟨55032201182160, (-88441275820080)⟩
  | 5, 4 => ⟨7925038895458, (-15011584288030)⟩
  | 5, 5 => ⟨199589377364729, (-288475088898375)⟩
private def q2m_U : Fin 6 → Fin 6 → ℤ
  | 0, 0 => 8
  | 0, 1 => 19
  | 0, 2 => (-10)
  | 0, 3 => 0
  | 0, 4 => 0
  | 0, 5 => (-2)
  | 1, 0 => 0
  | 1, 1 => 8
  | 1, 2 => (-4)
  | 1, 3 => (-1)
  | 1, 4 => 0
  | 1, 5 => (-2)
  | 2, 0 => 0
  | 2, 1 => 0
  | 2, 2 => 8
  | 2, 3 => (-1)
  | 2, 4 => 0
  | 2, 5 => (-1)
  | 3, 0 => 0
  | 3, 1 => 0
  | 3, 2 => 0
  | 3, 3 => 8
  | 3, 4 => (-5)
  | 3, 5 => (-1)
  | 4, 0 => 0
  | 4, 1 => 0
  | 4, 2 => 0
  | 4, 3 => 0
  | 4, 4 => 8
  | 4, 5 => 4
  | 5, 0 => 0
  | 5, 1 => 0
  | 5, 2 => 0
  | 5, 3 => 0
  | 5, 4 => 0
  | 5, 5 => 8
private def q2m_rem : Fin 6 → QgInt
  | 0 => ⟨249387071127552, 345558856417280⟩
  | 1 => ⟨(-167612638341120), 1183699412490240⟩
  | 2 => ⟨278191823055872, 407947866516480⟩
  | 3 => ⟨(-1540100282802944), 3794870376684800⟩
  | 4 => ⟨21572327593848, 119726263271800⟩
  | 5 => ⟨89284346464412, (-73908178255460)⟩
private def q2m_cHi : Fin 6 → Fin 6 → ℤ
  | 0, 1 => 4
  | 0, 2 => 4
  | 0, 3 => 2
  | 0, 4 => 8
  | 0, 5 => 8
  | 1, 2 => 4
  | 1, 3 => 2
  | 1, 4 => 8
  | 1, 5 => 8
  | 2, 3 => 2
  | 2, 4 => 8
  | 2, 5 => 8
  | 3, 4 => 16
  | 3, 5 => 16
  | 4, 5 => 4
  | _, _ => 4
private def q2m_cLo : Fin 6 → Fin 6 → ℤ
  | 0, 1 => 4
  | 0, 2 => 4
  | 0, 3 => 8
  | 0, 4 => 2
  | 0, 5 => 2
  | 1, 2 => 4
  | 1, 3 => 8
  | 1, 4 => 2
  | 1, 5 => 2
  | 2, 3 => 8
  | 2, 4 => 2
  | 2, 5 => 2
  | 3, 4 => 1
  | 3, 5 => 1
  | 4, 5 => 4
  | _, _ => 4
private def q2m_s : Fin 6 → Fin 6 → ℤ
  | 0, 1 => (-1)
  | 0, 2 => (-1)
  | 0, 3 => (-1)
  | 0, 4 => (-1)
  | 0, 5 => 1
  | 1, 2 => (-1)
  | 1, 3 => 1
  | 1, 4 => 1
  | 1, 5 => 1
  | 2, 3 => 1
  | 2, 4 => (-1)
  | 2, 5 => 1
  | 3, 4 => 1
  | 3, 5 => 1
  | 4, 5 => (-1)
  | _, _ => 1

theorem q2m_int_pos (s w ell t d : ℝ) :
    0 < evalQuad6Int q2m_A ![s, w, ell, t, d, 1] := by
  refine quad6_pos_of_int_cert q2m_dA q2m_dU q2m_dM q2m_dP
    (by decide) (by decide) (by decide) (by decide)
    q2m_A q2m_M q2m_U q2m_rem q2m_cHi q2m_cLo q2m_s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ![s, w, ell, t, d, 1] rfl


/-! ### Pure-Integer Dyadic SOS Certificate: q2p (2+) -/
def q2p_dA : ℤ := 496600000
private def q2p_dU : ℤ := 16
private def q2p_dM : ℤ := 533220189798400000
private def q2p_dP : ℤ := 8
def q2p_A : Fin 6 → Fin 6 → QgInt
  | 0, 0 => ⟨1377318020, (-1739085400)⟩
  | 0, 1 => ⟨1890623455, (-1893521800)⟩
  | 0, 2 => ⟨(-1751459780), 2217409600⟩
  | 0, 3 => ⟨0, 0⟩
  | 0, 4 => ⟨(-101182250), 140289500⟩
  | 0, 5 => ⟨(-304167500), 291752500⟩
  | 1, 0 => ⟨1890623455, (-1893521800)⟩
  | 1, 1 => ⟨3692114470, (-2600660000)⟩
  | 1, 2 => ⟨(-2318063430), 1993730400⟩
  | 1, 3 => ⟨(-63254425), 6952400⟩
  | 1, 4 => ⟨(-200005650), 266674200⟩
  | 1, 5 => ⟨(-242092500), (-301063750)⟩
  | 2, 0 => ⟨(-1751459780), 2217409600⟩
  | 2, 1 => ⟨(-2318063430), 1993730400⟩
  | 2, 2 => ⟨3966295780, (-4211755200)⟩
  | 2, 3 => ⟨0, 0⟩
  | 2, 4 => ⟨0, 0⟩
  | 2, 5 => ⟨575683550, (-667306250)⟩
  | 3, 0 => ⟨0, 0⟩
  | 3, 1 => ⟨(-63254425), 6952400⟩
  | 3, 2 => ⟨0, 0⟩
  | 3, 3 => ⟨455039140, 71321400⟩
  | 3, 4 => ⟨(-241649500), (-73849700)⟩
  | 3, 5 => ⟨(-74490000), (-24830000)⟩
  | 4, 0 => ⟨(-101182250), 140289500⟩
  | 4, 1 => ⟨(-200005650), 266674200⟩
  | 4, 2 => ⟨0, 0⟩
  | 4, 3 => ⟨(-241649500), (-73849700)⟩
  | 4, 4 => ⟨(-64780850), 497895520⟩
  | 4, 5 => ⟨24830000, 173810000⟩
  | 5, 0 => ⟨(-304167500), 291752500⟩
  | 5, 1 => ⟨(-242092500), (-301063750)⟩
  | 5, 2 => ⟨575683550, (-667306250)⟩
  | 5, 3 => ⟨(-74490000), (-24830000)⟩
  | 5, 4 => ⟨24830000, 173810000⟩
  | 5, 5 => ⟨436481604, (-415902500)⟩
def q2p_M : Fin 6 → Fin 6 → QgInt
  | 0, 0 => ⟨1478883963022868480, (-1867328729487769600)⟩
  | 0, 1 => ⟨(-1482307935110430720), 2401752181217689600⟩
  | 0, 2 => ⟨(-773164632616468480), 1247640607208243200⟩
  | 0, 3 => ⟨(-326255527371735040), 528306071928832000⟩
  | 0, 4 => ⟨(-199732100129095680), 331098823485030400⟩
  | 0, 5 => ⟨(-203055448121999360), 338003872163430400⟩
  | 1, 0 => ⟨(-1482307935110430720), 2401752181217689600⟩
  | 1, 1 => ⟨2663510563283271680, (-3667859158020915200)⟩
  | 1, 2 => ⟨1456330802022318080, (-2345685528818483200)⟩
  | 1, 3 => ⟨522509984066437120, (-826863855022899200)⟩
  | 1, 4 => ⟨244541771121295360, (-386419586295398400)⟩
  | 1, 5 => ⟨888988624048005120, (-1431309536560332800)⟩
  | 2, 0 => ⟨(-773164632616468480), 1247640607208243200⟩
  | 2, 1 => ⟨1456330802022318080, (-2345685528818483200)⟩
  | 2, 2 => ⟨2658447971665838080, (-2916446018679603200)⟩
  | 2, 3 => ⟨405255562770513920, (-618361371492352000)⟩
  | 2, 4 => ⟨65466022944768000, (-117266443576934400)⟩
  | 2, 5 => ⟨889891017637498880, (-1433946362517708800)⟩
  | 3, 0 => ⟨(-326255527371735040), 528306071928832000⟩
  | 3, 1 => ⟨522509984066437120, (-826863855022899200)⟩
  | 3, 2 => ⟨405255562770513920, (-618361371492352000)⟩
  | 3, 3 => ⟨597036386744074240, (-115470801577574400)⟩
  | 3, 4 => ⟨56951260403486720, (-115083098445209600)⟩
  | 3, 5 => ⟨227468746069589760, (-333385594134336000)⟩
  | 4, 0 => ⟨(-199732100129095680), 331098823485030400⟩
  | 4, 1 => ⟨244541771121295360, (-386419586295398400)⟩
  | 4, 2 => ⟨65466022944768000, (-117266443576934400)⟩
  | 4, 3 => ⟨56951260403486720, (-115083098445209600)⟩
  | 4, 4 => ⟨(-202197345556960000), 453213526469716480⟩
  | 4, 5 => ⟨219030493319168880, (-355926130472299040)⟩
  | 5, 0 => ⟨(-203055448121999360), 338003872163430400⟩
  | 5, 1 => ⟨888988624048005120, (-1431309536560332800)⟩
  | 5, 2 => ⟨889891017637498880, (-1433946362517708800)⟩
  | 5, 3 => ⟨227468746069589760, (-333385594134336000)⟩
  | 5, 4 => ⟨219030493319168880, (-355926130472299040)⟩
  | 5, 5 => ⟨712880109788262901, (-1145531875657461830)⟩
private def q2p_U : Fin 6 → Fin 6 → ℤ
  | 0, 0 => 16
  | 0, 1 => 38
  | 0, 2 => (-20)
  | 0, 3 => 0
  | 0, 4 => (-1)
  | 0, 5 => (-7)
  | 1, 0 => 0
  | 1, 1 => 16
  | 1, 2 => (-8)
  | 1, 3 => (-3)
  | 1, 4 => 0
  | 1, 5 => (-6)
  | 2, 0 => 0
  | 2, 1 => 0
  | 2, 2 => 16
  | 2, 3 => (-1)
  | 2, 4 => 0
  | 2, 5 => (-1)
  | 3, 0 => 0
  | 3, 1 => 0
  | 3, 2 => 0
  | 3, 3 => 16
  | 3, 4 => (-9)
  | 3, 5 => (-4)
  | 4, 0 => 0
  | 4, 1 => 0
  | 4, 2 => 0
  | 4, 3 => 0
  | 4, 4 => 16
  | 4, 5 => 13
  | 5, 0 => 0
  | 5, 1 => 0
  | 5, 2 => 0
  | 5, 3 => 0
  | 5, 4 => 0
  | 5, 5 => 16
private def q2p_rem : Fin 6 → QgInt
  | 0 => ⟨36305524624982016000, (-55327799997628416000)⟩
  | 1 => ⟨(-43472118578573475840), 74610028077409894400⟩
  | 2 => ⟨(-55715992967631339520), 100258236014618214400⟩
  | 3 => ⟨(-13682568643767091200), 25906935273544908800⟩
  | 4 => ⟨5701827471181944320, (-8472043080202941440)⟩
  | 5 => ⟨4337808925311346568, (-7015469645155345520)⟩
private def q2p_cHi : Fin 6 → Fin 6 → ℤ
  | 0, 1 => 8
  | 0, 2 => 8
  | 0, 3 => 8
  | 0, 4 => 16
  | 0, 5 => 64
  | 1, 2 => 8
  | 1, 3 => 8
  | 1, 4 => 16
  | 1, 5 => 64
  | 2, 3 => 8
  | 2, 4 => 16
  | 2, 5 => 64
  | 3, 4 => 16
  | 3, 5 => 64
  | 4, 5 => 32
  | _, _ => 8
private def q2p_cLo : Fin 6 → Fin 6 → ℤ
  | 0, 1 => 8
  | 0, 2 => 8
  | 0, 3 => 8
  | 0, 4 => 4
  | 0, 5 => 1
  | 1, 2 => 8
  | 1, 3 => 8
  | 1, 4 => 4
  | 1, 5 => 1
  | 2, 3 => 8
  | 2, 4 => 4
  | 2, 5 => 1
  | 3, 4 => 4
  | 3, 5 => 1
  | 4, 5 => 2
  | _, _ => 8
private def q2p_s : Fin 6 → Fin 6 → ℤ
  | 0, 1 => 1
  | 0, 2 => (-1)
  | 0, 3 => 1
  | 0, 4 => 1
  | 0, 5 => 1
  | 1, 2 => 1
  | 1, 3 => 1
  | 1, 4 => 1
  | 1, 5 => 1
  | 2, 3 => 1
  | 2, 4 => (-1)
  | 2, 5 => 1
  | 3, 4 => (-1)
  | 3, 5 => 1
  | 4, 5 => (-1)
  | _, _ => 1

theorem q2p_int_pos (s w ell t d : ℝ) :
    0 < evalQuad6Int q2p_A ![s, w, ell, t, d, 1] := by
  refine quad6_pos_of_int_cert q2p_dA q2p_dU q2p_dM q2p_dP
    (by decide) (by decide) (by decide) (by decide)
    q2p_A q2p_M q2p_U q2p_rem q2p_cHi q2p_cLo q2p_s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ![s, w, ell, t, d, 1] rfl


/-! ### Pure-Integer Dyadic SOS Certificate: qP (P) -/
def qP_dA : ℤ := 5000000
private def qP_dU : ℤ := 16
private def qP_dM : ℤ := 5368709120000000
private def qP_dP : ℤ := 32
def qP_A : Fin 6 → Fin 6 → QgInt
  | 0, 0 => ⟨6500000, (-6125000)⟩
  | 0, 1 => ⟨9109375, (-12625000)⟩
  | 0, 2 => ⟨(-6156250), 7500000⟩
  | 0, 3 => ⟨593750, 0⟩
  | 0, 4 => ⟨(-296875), 0⟩
  | 0, 5 => ⟨(-500000), 0⟩
  | 1, 0 => ⟨9109375, (-12625000)⟩
  | 1, 1 => ⟨18000000, (-25500000)⟩
  | 1, 2 => ⟨(-7000000), 9250000⟩
  | 1, 3 => ⟨(-15625), 0⟩
  | 1, 4 => ⟨0, 0⟩
  | 1, 5 => ⟨3574750, (-5000000)⟩
  | 2, 0 => ⟨(-6156250), 7500000⟩
  | 2, 1 => ⟨(-7000000), 9250000⟩
  | 2, 2 => ⟨9000000, (-11000000)⟩
  | 2, 3 => ⟨593750, 0⟩
  | 2, 4 => ⟨0, 0⟩
  | 2, 5 => ⟨1828500, (-3000000)⟩
  | 3, 0 => ⟨593750, 0⟩
  | 3, 1 => ⟨(-15625), 0⟩
  | 3, 2 => ⟨593750, 0⟩
  | 3, 3 => ⟨1187500, 2125000⟩
  | 3, 4 => ⟨(-171875), 125000⟩
  | 3, 5 => ⟨(-600500), 0⟩
  | 4, 0 => ⟨(-296875), 0⟩
  | 4, 1 => ⟨0, 0⟩
  | 4, 2 => ⟨0, 0⟩
  | 4, 3 => ⟨(-171875), 125000⟩
  | 4, 4 => ⟨3000000, (-4000000)⟩
  | 4, 5 => ⟨50250, 0⟩
  | 5, 0 => ⟨(-500000), 0⟩
  | 5, 1 => ⟨3574750, (-5000000)⟩
  | 5, 2 => ⟨1828500, (-3000000)⟩
  | 5, 3 => ⟨(-600500), 0⟩
  | 5, 4 => ⟨50250, 0⟩
  | 5, 5 => ⟨492568, 0⟩
def qP_M : Fin 6 → Fin 6 → QgInt
  | 0, 0 => ⟨6979321856000000, (-6576668672000000)⟩
  | 0, 1 => ⟨6291456000000000, (-10267656192000000)⟩
  | 0, 2 => ⟨(-718274560000000), 1145044992000000⟩
  | 0, 3 => ⟨1002373120000000, (-1479278592000000)⟩
  | 0, 4 => ⟨7999488000000, 55230464000000⟩
  | 0, 5 => ⟨(-1836707328000000), 3060078592000000⟩
  | 1, 0 => ⟨6291456000000000, (-10267656192000000)⟩
  | 1, 1 => ⟨11291066368000000, (-15468593152000000)⟩
  | 1, 2 => ⟨2856321024000000, (-4703911936000000)⟩
  | 1, 3 => ⟨(-1361838080000000), 2258763776000000⟩
  | 1, 4 => ⟨682278912000000, (-1045831680000000)⟩
  | 1, 5 => ⟨355060793344000, (-527590400000000)⟩
  | 2, 0 => ⟨(-718274560000000), 1145044992000000⟩
  | 2, 1 => ⟨2856321024000000, (-4703911936000000)⟩
  | 2, 2 => ⟨5118033920000000, (-6261702656000000)⟩
  | 2, 3 => ⟨(-1957122048000000), 3208241152000000⟩
  | 2, 4 => ⟨364270848000000, (-546102784000000)⟩
  | 2, 5 => ⟨1558853839104000, (-2484363712000000)⟩
  | 3, 0 => ⟨1002373120000000, (-1479278592000000)⟩
  | 3, 1 => ⟨(-1361838080000000), 2258763776000000⟩
  | 3, 2 => ⟨(-1957122048000000), 3208241152000000⟩
  | 3, 3 => ⟨1382086400000000, 776918528000000⟩
  | 3, 4 => ⟨(-126474608000000), 160607904000000⟩
  | 3, 5 => ⟨(-893829040944000), 1462082548000000⟩
  | 4, 0 => ⟨7999488000000, 55230464000000⟩
  | 4, 1 => ⟨682278912000000, (-1045831680000000)⟩
  | 4, 2 => ⟨364270848000000, (-546102784000000)⟩
  | 4, 3 => ⟨(-126474608000000), 160607904000000⟩
  | 4, 4 => ⟨3167393335000000, (-4309388458000000)⟩
  | 4, 5 => ⟨308653912019000, (-499195063250000)⟩
  | 5, 0 => ⟨(-1836707328000000), 3060078592000000⟩
  | 5, 1 => ⟨355060793344000, (-527590400000000)⟩
  | 5, 2 => ⟨1558853839104000, (-2484363712000000)⟩
  | 5, 3 => ⟨(-893829040944000), 1462082548000000⟩
  | 5, 4 => ⟨308653912019000, (-499195063250000)⟩
  | 5, 5 => ⟨(-2026655744482593), 3293389770843750⟩
private def qP_U : Fin 6 → Fin 6 → ℤ
  | 0, 0 => 16
  | 0, 1 => 8
  | 0, 2 => (-9)
  | 0, 3 => 3
  | 0, 4 => (-2)
  | 0, 5 => (-3)
  | 1, 0 => 0
  | 1, 1 => 16
  | 1, 2 => (-5)
  | 1, 3 => (-3)
  | 1, 4 => 1
  | 1, 5 => 7
  | 2, 0 => 0
  | 2, 1 => 0
  | 2, 2 => 16
  | 2, 3 => 11
  | 2, 4 => (-2)
  | 2, 5 => (-1)
  | 3, 0 => 0
  | 3, 1 => 0
  | 3, 2 => 0
  | 3, 3 => 16
  | 3, 4 => 1
  | 3, 5 => (-3)
  | 4, 0 => 0
  | 4, 1 => 0
  | 4, 2 => 0
  | 4, 3 => 0
  | 4, 4 => 16
  | 4, 5 => (-2)
  | 5, 0 => 0
  | 5, 1 => 0
  | 5, 2 => 0
  | 5, 3 => 0
  | 5, 4 => 0
  | 5, 5 => 16
private def qP_rem : Fin 6 → QgInt
  | 0 => ⟨2395634401280000000, (-3840216662016000000)⟩
  | 1 => ⟨371501534543872000, (-545023590400000000)⟩
  | 2 => ⟨(-515131629109248000), 871702134784000000⟩
  | 3 => ⟨583941613027328000, (-864721666048000000)⟩
  | 4 => ⟨3508799451136000, 17492339712000000⟩
  | 5 => ⟨(-66291063326526976), 107424917456000000⟩
private def qP_cHi : Fin 6 → Fin 6 → ℤ
  | 0, 1 => 64
  | 0, 2 => 64
  | 0, 3 => 64
  | 0, 4 => 128
  | 0, 5 => 1024
  | 1, 2 => 32
  | 1, 3 => 32
  | 1, 4 => 64
  | 1, 5 => 512
  | 2, 3 => 32
  | 2, 4 => 64
  | 2, 5 => 512
  | 3, 4 => 64
  | 3, 5 => 512
  | 4, 5 => 256
  | _, _ => 32
private def qP_cLo : Fin 6 → Fin 6 → ℤ
  | 0, 1 => 16
  | 0, 2 => 16
  | 0, 3 => 16
  | 0, 4 => 8
  | 0, 5 => 1
  | 1, 2 => 32
  | 1, 3 => 32
  | 1, 4 => 16
  | 1, 5 => 2
  | 2, 3 => 32
  | 2, 4 => 16
  | 2, 5 => 2
  | 3, 4 => 16
  | 3, 5 => 2
  | 4, 5 => 4
  | _, _ => 32
private def qP_s : Fin 6 → Fin 6 → ℤ
  | 0, 1 => (-1)
  | 0, 2 => (-1)
  | 0, 3 => 1
  | 0, 4 => 1
  | 0, 5 => 1
  | 1, 2 => (-1)
  | 1, 3 => 1
  | 1, 4 => 1
  | 1, 5 => 1
  | 2, 3 => 1
  | 2, 4 => 1
  | 2, 5 => 1
  | 3, 4 => (-1)
  | 3, 5 => 1
  | 4, 5 => 1
  | _, _ => 1

theorem qP_int_pos (s w ell t d : ℝ) :
    0 < evalQuad6Int qP_A ![s, w, ell, t, d, 1] := by
  refine quad6_pos_of_int_cert qP_dA qP_dU qP_dM qP_dP
    (by decide) (by decide) (by decide) (by decide)
    qP_A qP_M qP_U qP_rem qP_cHi qP_cLo qP_s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ![s, w, ell, t, d, 1] rfl


/-! ### Pure-Integer Dyadic SOS Certificate: qC (C) -/
def qC_dA : ℤ := 768000000000
private def qC_dU : ℤ := 32
private def qC_dM : ℤ := 105553116266496000000000
private def qC_dP : ℤ := 32
def qC_A : Fin 6 → Fin 6 → QgInt
  | 0, 0 => ⟨556370025000, 85420800000⟩
  | 0, 1 => ⟨326713095000, 309078240000⟩
  | 0, 2 => ⟨(-374971635000), (-197845440000)⟩
  | 0, 3 => ⟨(-48961995000), 9534720000⟩
  | 0, 4 => ⟨(-55755585000), 8342880000⟩
  | 0, 5 => ⟨(-146223320475), (-33371520000)⟩
  | 1, 0 => ⟨326713095000, 309078240000⟩
  | 1, 1 => ⟨378977760000, 692833920000⟩
  | 1, 2 => ⟨(-268449600000), (-417927360000)⟩
  | 1, 3 => ⟨36803385000, (-36947040000)⟩
  | 1, 4 => ⟨(-14987520000), 64359360000⟩
  | 1, 5 => ⟨(-72100582800), (-14302080000)⟩
  | 2, 0 => ⟨(-374971635000), (-197845440000)⟩
  | 2, 1 => ⟨(-268449600000), (-417927360000)⟩
  | 2, 2 => ⟨332798880000, 314645760000⟩
  | 2, 3 => ⟨57300915000, 16685760000⟩
  | 2, 4 => ⟨14073600000, (-11918400000)⟩
  | 2, 5 => ⟨64331547600, 95347200000⟩
  | 3, 0 => ⟨(-48961995000), 9534720000⟩
  | 3, 1 => ⟨36803385000, (-36947040000)⟩
  | 3, 2 => ⟨57300915000, 16685760000⟩
  | 3, 3 => ⟨180551085000, 48065280000⟩
  | 3, 4 => ⟨(-18237375000), (-75477600000)⟩
  | 3, 5 => ⟨29879146875, 4767360000⟩
  | 4, 0 => ⟨(-55755585000), 8342880000⟩
  | 4, 1 => ⟨(-14987520000), 64359360000⟩
  | 4, 2 => ⟨14073600000, (-11918400000)⟩
  | 4, 3 => ⟨(-18237375000), (-75477600000)⟩
  | 4, 4 => ⟨159749280000, 38138880000⟩
  | 4, 5 => ⟨55685474800, 14302080000⟩
  | 5, 0 => ⟨(-146223320475), (-33371520000)⟩
  | 5, 1 => ⟨(-72100582800), (-14302080000)⟩
  | 5, 2 => ⟨64331547600, 95347200000⟩
  | 5, 3 => ⟨29879146875, 4767360000⟩
  | 5, 4 => ⟨55685474800, 14302080000⟩
  | 5, 5 => ⟨71843386884, 0⟩
def qC_M : Fin 6 → Fin 6 → QgInt
  | 0, 0 => ⟨76466913979190476800000, 11740145356741017600000⟩
  | 0, 1 => ⟨(-19615852807543848960000), 32573642201817415680000⟩
  | 0, 2 => ⟨5076699909885788160000, (-8491465251194142720000)⟩
  | 0, 3 => ⟨(-2036471583001804800000), 2218228373614755840000⟩
  | 0, 4 => ⟨3149674114669608960000, (-4285918758221905920000)⟩
  | 0, 5 => ⟨3300228987276676300800, (-4642835580227420160000)⟩
  | 1, 0 => ⟨(-19615852807543848960000), 32573642201817415680000⟩
  | 1, 1 => ⟨30750186958529495040000, 31896373103878471680000⟩
  | 1, 2 => ⟨(-701567858198446080000), 940411989220392960000⟩
  | 1, 3 => ⟨6017072993780367360000, (-8605047892035502080000)⟩
  | 1, 4 => ⟨(-864052211595018240000), 1602356038776913920000⟩
  | 1, 5 => ⟨(-3336648471474042470400), 6060067995396341760000⟩
  | 2, 0 => ⟨5076699909885788160000, (-8491465251194142720000)⟩
  | 2, 1 => ⟨(-701567858198446080000), 940411989220392960000⟩
  | 2, 2 => ⟨9647093928467496960000, 4814378983237877760000⟩
  | 2, 3 => ⟨1008791176262123520000, (-1436601072243179520000)⟩
  | 2, 4 => ⟨(-528128384850647040000), 705505162478223360000⟩
  | 2, 5 => ⟨(-4468450832699350963200), 6946671022730280960000⟩
  | 3, 0 => ⟨(-2036471583001804800000), 2218228373614755840000⟩
  | 3, 1 => ⟨6017072993780367360000, (-8605047892035502080000)⟩
  | 3, 2 => ⟨1008791176262123520000, (-1436601072243179520000)⟩
  | 3, 3 => ⟨18954681788501360640000, 8584042937686425600000⟩
  | 3, 4 => ⟨4529054281766784000000, (-6957084565521039360000)⟩
  | 3, 5 => ⟨546104388071787379200, (-1130386664520499200000)⟩
  | 4, 0 => ⟨3149674114669608960000, (-4285918758221905920000)⟩
  | 4, 1 => ⟨(-864052211595018240000), 1602356038776913920000⟩
  | 4, 2 => ⟨(-528128384850647040000), 705505162478223360000⟩
  | 4, 3 => ⟨4529054281766784000000, (-6957084565521039360000)⟩
  | 4, 4 => ⟨21332509778574600480000, (-4202137174665830400000)⟩
  | 4, 5 => ⟨(-389491892043000653200), 1015076055839531520000⟩
  | 5, 0 => ⟨3300228987276676300800, (-4642835580227420160000)⟩
  | 5, 1 => ⟨(-3336648471474042470400), 6060067995396341760000⟩
  | 5, 2 => ⟨(-4468450832699350963200), 6946671022730280960000⟩
  | 5, 3 => ⟨546104388071787379200, (-1130386664520499200000)⟩
  | 5, 4 => ⟨(-389491892043000653200), 1015076055839531520000⟩
  | 5, 5 => ⟨3265400549067097780573, (-5078545122135780000000)⟩
private def qC_U : Fin 6 → Fin 6 → ℤ
  | 0, 0 => 32
  | 0, 1 => 27
  | 0, 2 => (-26)
  | 0, 3 => (-2)
  | 0, 4 => (-3)
  | 0, 5 => (-9)
  | 1, 0 => 0
  | 1, 1 => 32
  | 1, 2 => (-9)
  | 1, 3 => 4
  | 1, 4 => 6
  | 1, 5 => 5
  | 2, 0 => 0
  | 2, 1 => 0
  | 2, 2 => 32
  | 2, 3 => 16
  | 2, 4 => (-5)
  | 2, 5 => 2
  | 3, 0 => 0
  | 3, 1 => 0
  | 3, 2 => 0
  | 3, 3 => 32
  | 3, 4 => (-13)
  | 3, 5 => 2
  | 4, 0 => 0
  | 4, 1 => 0
  | 4, 2 => 0
  | 4, 3 => 0
  | 4, 4 => 32
  | 4, 5 => 10
  | 5, 0 => 0
  | 5, 1 => 0
  | 5, 2 => 0
  | 5, 3 => 0
  | 5, 4 => 0
  | 5, 5 => 32
private def qC_rem : Fin 6 → QgInt
  | 0 => ⟨640825607859995462860800, 2374593048936972288000000⟩
  | 1 => ⟨2796426637033723448524800, (-2318976642933514567680000)⟩
  | 2 => ⟨(-830418606889967104819200), 1913796478856079605760000⟩
  | 3 => ⟨451533010498485053030400, 321353763014678937600000⟩
  | 4 => ⟨680585092929751891558400, (-369108986793177907200000)⟩
  | 5 => ⟨91863274755250709830336, (-146494985668709160960000)⟩
private def qC_cHi : Fin 6 → Fin 6 → ℤ
  | 0, 1 => 64
  | 0, 2 => 128
  | 0, 3 => 64
  | 0, 4 => 64
  | 0, 5 => 1024
  | 1, 2 => 64
  | 1, 3 => 32
  | 1, 4 => 32
  | 1, 5 => 512
  | 2, 3 => 16
  | 2, 4 => 16
  | 2, 5 => 256
  | 3, 4 => 32
  | 3, 5 => 512
  | 4, 5 => 512
  | _, _ => 32
private def qC_cLo : Fin 6 → Fin 6 → ℤ
  | 0, 1 => 16
  | 0, 2 => 8
  | 0, 3 => 16
  | 0, 4 => 16
  | 0, 5 => 1
  | 1, 2 => 16
  | 1, 3 => 32
  | 1, 4 => 32
  | 1, 5 => 2
  | 2, 3 => 64
  | 2, 4 => 64
  | 2, 5 => 4
  | 3, 4 => 32
  | 3, 5 => 2
  | 4, 5 => 2
  | _, _ => 32
private def qC_s : Fin 6 → Fin 6 → ℤ
  | 0, 1 => 1
  | 0, 2 => (-1)
  | 0, 3 => (-1)
  | 0, 4 => 1
  | 0, 5 => 1
  | 1, 2 => (-1)
  | 1, 3 => 1
  | 1, 4 => 1
  | 1, 5 => 1
  | 2, 3 => 1
  | 2, 4 => (-1)
  | 2, 5 => (-1)
  | 3, 4 => 1
  | 3, 5 => (-1)
  | 4, 5 => 1
  | _, _ => 1

theorem qC_int_pos (s w ell t d : ℝ) :
    0 < evalQuad6Int qC_A ![s, w, ell, t, d, 1] := by
  refine quad6_pos_of_int_cert qC_dA qC_dU qC_dM qC_dP
    (by decide) (by decide) (by decide) (by decide)
    qC_A qC_M qC_U qC_rem qC_cHi qC_cLo qC_s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ![s, w, ell, t, d, 1] rfl


/-! ### Pure-Integer Dyadic SOS Certificate: qYT (YT) -/
def qYT_dA : ℤ := 256000000000
private def qYT_dU : ℤ := 32
private def qYT_dM : ℤ := 140737488355328000000000
private def qYT_dP : ℤ := 32
def qYT_A : Fin 6 → Fin 6 → QgInt
  | 0, 0 => ⟨185456675000, 23353600000⟩
  | 0, 1 => ⟨105328845000, 108146080000⟩
  | 0, 2 => ⟨(-121415025000), (-65948480000)⟩
  | 0, 3 => ⟨(-16320665000), 3178240000⟩
  | 0, 4 => ⟨(-18585195000), 2780960000⟩
  | 0, 5 => ⟨(-48741106825), (-14699360000)⟩
  | 1, 0 => ⟨105328845000, 108146080000⟩
  | 1, 1 => ⟨120962640000, 251424640000⟩
  | 1, 2 => ⟨(-85013800000), (-149549120000)⟩
  | 1, 3 => ⟨6507235000, (-12315680000)⟩
  | 1, 4 => ⟨(-5889720000), 21453120000⟩
  | 1, 5 => ⟨(-1785847600), (-7449000000)⟩
  | 2, 0 => ⟨(-121415025000), (-65948480000)⟩
  | 2, 1 => ⟨(-85013800000), (-149549120000)⟩
  | 2, 2 => ⟨113757440000, 104881920000⟩
  | 2, 3 => ⟨24860865000, 5561920000⟩
  | 2, 4 => ⟨5585080000, (-3972800000)⟩
  | 2, 5 => ⟨13738569200, 33570160000⟩
  | 3, 0 => ⟨(-16320665000), 3178240000⟩
  | 3, 1 => ⟨6507235000, (-12315680000)⟩
  | 3, 2 => ⟨24860865000, 5561920000⟩
  | 3, 3 => ⟨60183695000, 21141760000⟩
  | 3, 4 => ⟨(-6079125000), (-30279200000)⟩
  | 3, 5 => ⟨9959715625, (-4171440000)⟩
  | 4, 0 => ⟨(-18585195000), 2780960000⟩
  | 4, 1 => ⟨(-5889720000), 21453120000⟩
  | 4, 2 => ⟨5585080000, (-3972800000)⟩
  | 4, 3 => ⟨(-6079125000), (-30279200000)⟩
  | 4, 4 => ⟨53249760000, 12712960000⟩
  | 4, 5 => ⟨19886091600, 3873480000⟩
  | 5, 0 => ⟨(-48741106825), (-14699360000)⟩
  | 5, 1 => ⟨(-1785847600), (-7449000000)⟩
  | 5, 2 => ⟨13738569200, 33570160000⟩
  | 5, 3 => ⟨9959715625, (-4171440000)⟩
  | 5, 4 => ⟨19886091600, 3873480000⟩
  | 5, 5 => ⟨11172243628, 36549760000⟩
def qYT_M : Fin 6 → Fin 6 → QgInt
  | 0, 0 => ⟨101955885305587302400000, 12838777375214796800000⟩
  | 0, 1 => ⟨(-31306254733530890240000), 48220006025883811840000⟩
  | 0, 2 => ⟨7285656779877253120000, (-12262176984934645760000)⟩
  | 0, 3 => ⟨(-3763358196081623040000), 4926528492981452800000⟩
  | 0, 4 => ⟨3496885432719769600000, (-4179307541865431040000)⟩
  | 0, 5 => ⟨11875967266060396134400, (-20131556030268047360000)⟩
  | 1, 0 => ⟨(-31306254733530890240000), 48220006025883811840000⟩
  | 1, 1 => ⟨43225885699829923840000, 44007458121501900800000⟩
  | 1, 2 => ⟨(-1610843527409827840000), 1063969570810757120000⟩
  | 1, 3 => ⟨6325254964033617920000, (-10009897316028252160000)⟩
  | 1, 4 => ⟨(-1420816100145233920000), 3854360987901624320000⟩
  | 1, 5 => ⟨(-888515436200912486400), 566966734636974080000⟩
  | 2, 0 => ⟨7285656779877253120000, (-12262176984934645760000)⟩
  | 2, 1 => ⟨(-1610843527409827840000), 1063969570810757120000⟩
  | 2, 2 => ⟨17053793521762304000000, 4337183120110387200000⟩
  | 2, 3 => ⟨605144984188354560000, (-1162680127046287360000)⟩
  | 2, 4 => ⟨(-296184967891681280000), 716586844170485760000⟩
  | 2, 5 => ⟨(-5232914301894284288000), 8755242724815011840000⟩
  | 3, 0 => ⟨(-3763358196081623040000), 4926528492981452800000⟩
  | 3, 1 => ⟨6325254964033617920000, (-10009897316028252160000)⟩
  | 3, 2 => ⟨605144984188354560000, (-1162680127046287360000)⟩
  | 3, 3 => ⟨24890332218488094720000, 13204923142205603840000⟩
  | 3, 4 => ⟨7149229108708157440000, (-10997559232338329600000)⟩
  | 3, 5 => ⟨1342035991367502656000, (-3003756950355230720000)⟩
  | 4, 0 => ⟨3496885432719769600000, (-4179307541865431040000)⟩
  | 4, 1 => ⟨(-1420816100145233920000), 3854360987901624320000⟩
  | 4, 2 => ⟨(-296184967891681280000), 716586844170485760000⟩
  | 4, 3 => ⟨7149229108708157440000, (-10997559232338329600000)⟩
  | 4, 4 => ⟨29529968236734519680000, (-8129167101341368320000)⟩
  | 4, 5 => ⟨1620655987007334610400, (-2702634620159677440000)⟩
  | 5, 0 => ⟨11875967266060396134400, (-20131556030268047360000)⟩
  | 5, 1 => ⟨(-888515436200912486400), 566966734636974080000⟩
  | 5, 2 => ⟨(-5232914301894284288000), 8755242724815011840000⟩
  | 5, 3 => ⟨1342035991367502656000, (-3003756950355230720000)⟩
  | 5, 4 => ⟨1620655987007334610400, (-2702634620159677440000)⟩
  | 5, 5 => ⟨(-7271015972827098210761), 11965261507185099360000⟩
private def qYT_U : Fin 6 → Fin 6 → ℤ
  | 0, 0 => 32
  | 0, 1 => 28
  | 0, 2 => (-26)
  | 0, 3 => (-2)
  | 0, 4 => (-3)
  | 0, 5 => (-9)
  | 1, 0 => 0
  | 1, 1 => 32
  | 1, 2 => (-9)
  | 1, 3 => 3
  | 1, 4 => 5
  | 1, 5 => 11
  | 2, 0 => 0
  | 2, 1 => 0
  | 2, 2 => 32
  | 2, 3 => 18
  | 2, 4 => (-4)
  | 2, 5 => 0
  | 3, 0 => 0
  | 3, 1 => 0
  | 3, 2 => 0
  | 3, 3 => 32
  | 3, 4 => (-14)
  | 3, 5 => 0
  | 4, 0 => 0
  | 4, 1 => 0
  | 4, 2 => 0
  | 4, 3 => 0
  | 4, 4 => 32
  | 4, 5 => 7
  | 5, 0 => 0
  | 5, 1 => 0
  | 5, 2 => 0
  | 5, 3 => 0
  | 5, 4 => 0
  | 5, 5 => 32
private def qYT_rem : Fin 6 → QgInt
  | 0 => ⟨14423405100420505901465600, (-18862838126964941783040000)⟩
  | 1 => ⟨(-945389688791250868633600), 3993901166516596899840000⟩
  | 2 => ⟨3344613085772307234816000, (-4583202276966672629760000)⟩
  | 3 => ⟨1112784556025302843392000, (-561667073717798174720000)⟩
  | 4 => ⟨1522220327095940142284800, (-1309692011479886725120000)⟩
  | 5 => ⟨(-205293846740069415987552), 334400510343632266240000⟩
private def qYT_cHi : Fin 6 → Fin 6 → ℤ
  | 0, 1 => 32
  | 0, 2 => 64
  | 0, 3 => 64
  | 0, 4 => 64
  | 0, 5 => 1024
  | 1, 2 => 64
  | 1, 3 => 64
  | 1, 4 => 64
  | 1, 5 => 1024
  | 2, 3 => 32
  | 2, 4 => 32
  | 2, 5 => 512
  | 3, 4 => 32
  | 3, 5 => 512
  | 4, 5 => 512
  | _, _ => 32
private def qYT_cLo : Fin 6 → Fin 6 → ℤ
  | 0, 1 => 32
  | 0, 2 => 16
  | 0, 3 => 16
  | 0, 4 => 16
  | 0, 5 => 1
  | 1, 2 => 16
  | 1, 3 => 16
  | 1, 4 => 16
  | 1, 5 => 1
  | 2, 3 => 32
  | 2, 4 => 32
  | 2, 5 => 2
  | 3, 4 => 32
  | 3, 5 => 2
  | 4, 5 => 2
  | _, _ => 32
private def qYT_s : Fin 6 → Fin 6 → ℤ
  | 0, 1 => (-1)
  | 0, 2 => (-1)
  | 0, 3 => (-1)
  | 0, 4 => 1
  | 0, 5 => (-1)
  | 1, 2 => (-1)
  | 1, 3 => 1
  | 1, 4 => 1
  | 1, 5 => (-1)
  | 2, 3 => (-1)
  | 2, 4 => 1
  | 2, 5 => 1
  | 3, 4 => 1
  | 3, 5 => (-1)
  | 4, 5 => (-1)
  | _, _ => 1

theorem qYT_int_pos (s w ell t d : ℝ) :
    0 < evalQuad6Int qYT_A ![s, w, ell, t, d, 1] := by
  refine quad6_pos_of_int_cert qYT_dA qYT_dU qYT_dM qYT_dP
    (by decide) (by decide) (by decide) (by decide)
    qYT_A qYT_M qYT_U qYT_rem qYT_cHi qYT_cLo qYT_s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ![s, w, ell, t, d, 1] rfl


end KuperbergArea
