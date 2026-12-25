module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.CardBound

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.CombToNNRealTheory
open ResidueGeometry Finset

variable {n : ℕ}

theorem subMembershipIdentity (a b : Fin n → ℝ≥0) (m : ℕ) : subMembership (fun j => a j + b j) m = subMembership a m + subMembership b m := by
  simp only [subMembership, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

theorem mulGt_9 (t : ℝ≥0) (a : Fin n → ℝ≥0) (m : ℕ) : subMembership (fun j => t * a j) m = t * subMembership a m := by
  simp only [subMembership, mul_sum, mul_ite, mul_zero]

theorem subMembershipEqSpan {ι : Type} (S : Finset ι) (a : ι → Fin n → ℝ≥0) (m : ℕ) :
    subMembership (fun j => ∑ i ∈ S, a i j) m = ∑ i ∈ S, subMembership (a i) m := by
  simp only [subMembership]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

theorem subMembershipIdentity_3 (a : Fin n → ℝ≥0) (j : Fin n) : subMembership a j = a j + subMembership a (j + 1) := by
  have single : a j = ∑ i : Fin n, if i = j then a i else 0 := by simp
  rw [single, subMembership, subMembership, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp

theorem subMembershipEqZero_2 (a : Fin n → ℝ≥0) {m : ℕ} (h : n ≤ m) : subMembership a m = 0 :=
  sum_eq_zero fun j _ => ite_eq_right (by omega)

def zMod_3 (n m : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = m then 1 else 0

theorem zModIdentity_202 {m : ℕ} (hm : m ≤ n) (f : ℕ → ℝ) (h0 : f 0 = 0) :
    ∑ j : Fin n, (zMod_3 n m j : ℝ) * f (j + 1) = f m := by
  rcases m with _ | m
  · simp [zMod_3, h0]
  · rw [Fintype.sum_eq_single (⟨m, hm⟩ : Fin n)]
    · simp [zMod_3]
    · intro j hj
      simp [zMod_3, Fin.val_ne_of_ne hj]

theorem subMembershipIdentity_29 {m : ℕ} (hm : m ≤ n) (i : ℕ) : subMembership (zMod_3 n m) i = if i < m then 1 else 0 := by
  have := zModIdentity_202 hm (fun k => if i < k then 1 else 0) (by simp)
  apply NNReal.coe_injective
  rw [subMembership, NNReal.coe_sum, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero, ← this]
  refine sum_congr rfl fun j _ => ?_
  simp only [Nat.lt_succ_iff]
  split_ifs <;> simp

theorem evalEqZero_15 {a a' : Fin n → ℝ≥0} (h : SubMembershipCondition a a') : ∃ b c : Fin n → ℝ≥0, (∀ j, c j ≤ 1) ∧
    (∀ i, a i = b i + ∑ j, c j * zMod_3 n (j + 1) i) ∧ ∀ i, a' i = b i + ∑ j, c j * zMod_3 n j i := by
  have hc : ∀ m, subMembership a m = subMembership a' m + (subMembership a m - subMembership a' m) := fun m => (add_tsub_cancel_of_le (h m).1).symm
  have hb : ∀ m, subMembership a' m = subMembership a (m + 1) + (subMembership a' m - subMembership a (m + 1)) := fun m =>
    (add_tsub_cancel_of_le (h m).2.2).symm
  refine ⟨fun j => subMembership a' j - subMembership a (j + 1), fun j => subMembership a j - subMembership a' j, fun j => tsub_le_iff_left.2 (h j).2.1,
    fun i => ?_, fun i => ?_⟩
  · have single : ∑ j : Fin n, (subMembership a j - subMembership a' j) * zMod_3 n (j + 1) i = subMembership a i - subMembership a' i := by
      rw [Fintype.sum_eq_single i]
      · simp [zMod_3]
      · intro j hj
        simp [zMod_3, Fin.val_ne_of_ne hj.symm]
    rw [single]
    refine add_right_cancel (b := subMembership a (i + 1)) ?_
    rw [← subMembershipIdentity_3, add_right_comm, add_comm _ (subMembership a (i + 1)), ← hb, ← hc]
  · have single : ∑ j : Fin n, (subMembership a j - subMembership a' j) * zMod_3 n j i = subMembership a (i + 1) - subMembership a' (i + 1) := by
      rcases lt_or_ge ((i : ℕ) + 1) n with hi | hi
      · rw [Fintype.sum_eq_single (⟨i + 1, hi⟩ : Fin n)]
        · simp [zMod_3]
        · intro j hj
          simp [zMod_3, Fin.val_ne_of_ne hj.symm]
      · rw [subMembershipEqZero_2 a hi, zero_tsub]
        exact sum_eq_zero fun j _ => by rw [zMod_3, ite_eq_right (by omega), mul_zero]
    rw [single]
    refine add_right_cancel (b := subMembership a' (i + 1)) ?_
    rw [← subMembershipIdentity_3, add_assoc, add_comm _ (subMembership a' (i + 1)), ← hc, add_comm, ← hb]

theorem subEqSum {a a' b c : Fin n → ℝ≥0} (h : ∀ i, a i = b i + ∑ j, c j * zMod_3 n (j + 1) i)
    (h' : ∀ i, a' i = b i + ∑ j, c j * zMod_3 n j i) (κ : ℝ) : eNNRealLeMetric n κ a - eNNRealLeMetric n κ a' = (∑ j, c j : ℝ) * κ := by
  have up : ∀ j : Fin n, ∑ i : Fin n, (zMod_3 n (j + 1) i : ℝ) * ((i : ℕ) + 1) = (j : ℕ) + 1 := fun j => by
    simpa using zModIdentity_202 (m := j + 1) j.2 (fun k => (k : ℝ)) (by simp)
  have down : ∀ j : Fin n, ∑ i : Fin n, (zMod_3 n j i : ℝ) * ((i : ℕ) + 1) = (j : ℕ) := fun j => by
    simpa using zModIdentity_202 (m := j) j.2.le (fun k => (k : ℝ)) (by simp)
  have split : ∀ d : Fin n → Fin n → ℝ≥0, ∑ i : Fin n, ((b i + ∑ j, c j * d j i : ℝ≥0) : ℝ) * ((i : ℕ) + 1) =
      ∑ i : Fin n, (b i : ℝ) * ((i : ℕ) + 1) + ∑ j, (c j : ℝ) * ∑ i : Fin n, (d j i : ℝ) * ((i : ℕ) + 1) := by
    intro d
    push_cast
    simp only [add_mul (b _ : ℝ), sum_add_distrib, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  simp only [eNNRealLeMetric, ← sum_mul, h, h', split, up, down]
  simp only [mul_add, sum_add_distrib, mul_one]
  ring

variable {σ : Type} [DecidableEq σ] {Λ : Finset ℝ} {α γ : σ}

open Classical in
def gen (δ : σ) (l : Λ) (m : ℕ) (q : σ × Λ × Fin n) : ℝ≥0 := if q.1 = δ ∧ q.2.1 = l then zMod_3 n m q.2.2 else 0
def existsMatrixTrace (α γ : σ) (l : Λ) (j : Fin n) : σ × Λ × Fin n → ℝ≥0 := gen α l (j + 1) + gen γ l j

theorem equivIdentity_9 (l : Λ) (j : Fin n) : (fun q => existsMatrixTrace α γ l j (Equiv.swap α γ q.1, q.2)) = existsMatrixTrace γ α l j := by
  funext q
  simp only [existsMatrixTrace, gen, Pi.add_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, Equiv.swap_apply_right]

theorem zModIdentity_87 (hNeInProof : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    existsMatrixTrace α γ l j (α, l', i) = if l' = l then zMod_3 n (j + 1) i else 0 := by simp [existsMatrixTrace, gen, hNeInProof]

theorem zModIdentity_74 (hNeInProof : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    existsMatrixTrace α γ l j (γ, l', i) = if l' = l then zMod_3 n j i else 0 := by simp [existsMatrixTrace, gen, hNeInProof.symm]

theorem valueEqZero_311 {δ : σ} (h : δ ≠ α) (h' : δ ≠ γ) (l l' : Λ) (j i : Fin n) : existsMatrixTrace α γ l j (δ, l', i) = 0 := by
  simp [existsMatrixTrace, gen, h, h']

def completionIdentity (α γ : σ) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) : ℝ :=
  (subMembership (fun j => w (α, l, j)) m : ℝ) - subMembership (fun j => w (γ, l, j)) m

omit [DecidableEq σ] in
theorem completionIdentityIdentity_2 (w w' : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    completionIdentity α γ (w + w') l m = completionIdentity α γ w l m + completionIdentity α γ w' l m := by
  simp only [completionIdentity, Pi.add_apply, subMembershipIdentity, NNReal.coe_add]
  ring

omit [DecidableEq σ] in
theorem completionIdentityIdentity_6 (t : ℝ≥0) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    completionIdentity α γ (t • w) l m = t * completionIdentity α γ w l m := by
  simp only [completionIdentity, Pi.smul_apply, smul_eq_mul, mulGt_9, NNReal.coe_mul, mul_sub]

omit [DecidableEq σ] in
theorem completionIdentityIdentity_5 {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    completionIdentity α γ (∑ i ∈ S, w i) l m = ∑ i ∈ S, completionIdentity α γ (w i) l m := by
  simp only [completionIdentity, Finset.sum_apply, subMembershipEqSpan, NNReal.coe_sum, sum_sub_distrib]

omit [DecidableEq σ] in
theorem completionIdentityIffSubMembership {w : σ × Λ × Fin n → ℝ≥0} {l : Λ} {m : ℕ} :
    0 ≤ completionIdentity α γ w l m ↔ subMembership (fun j => w (γ, l, j)) m ≤ subMembership (fun j => w (α, l, j)) m := by
  rw [completionIdentity, sub_nonneg, NNReal.coe_le_coe]

theorem completionIdentityIdentity (hNeInProof : α ≠ γ) (l l' : Λ) (j : Fin n) (m : ℕ) :
    completionIdentity α γ (existsMatrixTrace α γ l j) l' m = if l' = l ∧ m = j then 1 else 0 := by
  simp only [completionIdentity, zModIdentity_87 hNeInProof, zModIdentity_74 hNeInProof]
  rcases eq_or_ne l' l with rfl | hl
  · simp only [ite_true, true_and]
    rw [subMembershipIdentity_29 (m := j + 1) j.2, subMembershipIdentity_29 j.2.le]
    split_ifs <;> first | omega | simp
  · simp [hl, subMembership]

variable [Fintype σ] {η : ℝ}

def natDegreeIdentity (η : ℝ) (w w' : σ × Λ × Fin n → ℝ≥0) : ℝ :=
  ∑ α, ∑ l, ∑ j, ∑ j', (w (α, l, j) * w' (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * windowMass η

omit [DecidableEq σ] in
theorem addIdentity_136 (w w' u : σ × Λ × Fin n → ℝ≥0) : natDegreeIdentity η (w + w') u = natDegreeIdentity η w u + natDegreeIdentity η w' u := by
  simp only [natDegreeIdentity, Pi.add_apply, NNReal.coe_add, add_mul _ _ (u _ : ℝ), add_mul (_ * (u _ : ℝ)),
    add_mul (_ * (u _ : ℝ) * _), sum_add_distrib]

omit [DecidableEq σ] in
theorem mulIdentity_244 (t : ℝ≥0) (w u : σ × Λ × Fin n → ℝ≥0) : natDegreeIdentity η (t • w) u = t * natDegreeIdentity η w u := by
  simp only [natDegreeIdentity, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, mul_sum, mul_assoc]

omit [DecidableEq σ] in
theorem sumCongrSumCommEq (w u : σ × Λ × Fin n → ℝ≥0) : natDegreeIdentity η w u = natDegreeIdentity η u w := by
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm.trans ?_
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [min_comm, mul_comm (w _ : ℝ)]

omit [DecidableEq σ] in
theorem sumIdentity_171 {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (u : σ × Λ × Fin n → ℝ≥0) :
    natDegreeIdentity η (∑ i ∈ S, w i) u = ∑ i ∈ S, natDegreeIdentity η (w i) u := by
  induction S using Finset.cons_induction with
  | empty => simp [natDegreeIdentity]
  | cons i S hi ih => rw [sum_cons, sum_cons, addIdentity_136, ih]

theorem genEqMin (δ : σ) (l : Λ) {m : ℕ} (hm : m ≤ n) (u : σ × Λ × Fin n → ℝ≥0) :
    natDegreeIdentity η (gen δ l m) u = ∑ j : Fin n, (u (δ, l, j) : ℝ) * (min m (j + 1) : ℕ) * windowMass η := by
  rw [natDegreeIdentity, Fintype.sum_eq_single δ fun _ h => by simp [gen, h], Fintype.sum_eq_single l fun _ h => by simp [gen, h],
    sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← zModIdentity_202 hm (fun k => (u (δ, l, j) : ℝ) * (min k (j + 1) : ℕ) * windowMass η) (by simp)]
  refine sum_congr rfl fun i _ => ?_
  simp only [gen, and_self, ite_true, Nat.succ_min_succ]
  push_cast
  ring

theorem completionIdentityIdentity_4 (l : Λ) (j : Fin n) (u : σ × Λ × Fin n → ℝ≥0) :
    natDegreeIdentity η (existsMatrixTrace γ α l j) u = natDegreeIdentity η (existsMatrixTrace α γ l j) u - completionIdentity α γ u l j * windowMass η := by
  have step : ∀ δ, natDegreeIdentity η (gen δ l (j + 1)) u = natDegreeIdentity η (gen δ l j) u + subMembership (fun i => u (δ, l, i)) j * windowMass η := by
    intro δ
    rw [genEqMin δ l (m := j + 1) j.2, genEqMin δ l j.2.le, subMembership, NNReal.coe_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [min_eq_left (by omega), min_eq_left (by omega)]
      push_cast
      ring
    · rw [min_eq_right (by omega), min_eq_right (by omega)]
      simp
  rw [existsMatrixTrace, existsMatrixTrace, addIdentity_136, addIdentity_136, step, step, completionIdentity]
  ring

theorem addIdentity_194 (hNeInProof : α ≠ γ) (l : Λ) (j : Fin n) :
    natDegreeIdentity η (existsMatrixTrace α γ l j) (existsMatrixTrace α γ l j) = (2 * j + 1) * windowMass η := by
  have up := zModIdentity_202 (m := j + 1) j.2 (fun k => (min ((j : ℕ) + 1) k : ℕ) * windowMass η) (by simp)
  have down := zModIdentity_202 (m := j) j.2.le (fun k => (min (j : ℕ) k : ℕ) * windowMass η) (by simp)
  nth_rw 1 [existsMatrixTrace]
  rw [addIdentity_136, genEqMin α l (m := j + 1) j.2, genEqMin γ l j.2.le]
  simp only [zModIdentity_87 hNeInProof, zModIdentity_74 hNeInProof, ite_true, mul_assoc, up, down, min_self]
  push_cast
  ring

omit [DecidableEq σ] in
theorem expIff (h0 : 0 ≤ windowMass η) (h1 : windowMass η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    natDegreeIdentity η w w ≤ (n * ∑ q, (w q : ℝ)) ^ 2 := by
  have row : ∀ α l (j : Fin n), ∑ j' : Fin n, (w (α, l, j) * w (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * windowMass η ≤
      w (α, l, j) * (n ^ 2 * ∑ q, (w q : ℝ)) := by
    intro α l j
    have part : ∑ j', (w (α, l, j') : ℝ) ≤ ∑ q, (w q : ℝ) :=
      (sum_map univ ⟨fun j' => (α, l, j'), fun _ _ h => by simpa using h⟩ fun q => (w q : ℝ)).ge.trans
        (sum_le_univ_sum_of_nonneg fun q => (w q).2)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left part (sq_nonneg (n : ℝ))) (w _).2)
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun j' _ => ?_
    have hm : ((min (j : ℕ) j' + 1 : ℕ) : ℝ) ≤ (n ^ 2 : ℕ) :=
      Nat.cast_le.2 ((Nat.succ_le_of_lt ((min_le_left _ _).trans_lt j.2)).trans (Nat.le_self_pow two_ne_zero n))
    push_cast at hm ⊢
    have hw : (0 : ℝ) ≤ w (α, l, j) * w (α, l, j') := by positivity
    have := mul_le_mul hm h1 h0 (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left this hw]
  refine (sum_le_sum fun α _ => sum_le_sum fun l _ => sum_le_sum fun j _ => row α l j).trans_eq ?_
  simp only [← sum_mul, ← Fintype.sum_prod_type' (fun l j => (w (_, l, j) : ℝ)),
    ← Fintype.sum_prod_type' (fun α q => (w (α, q) : ℝ))]
  ring

theorem sumBound_73 (l : Λ) (j : Fin n) : ∑ q, (existsMatrixTrace α γ l j q : ℝ) ≤ 2 := by
  have one : ∀ (δ : σ) {m : ℕ}, m ≤ n → ∑ q : σ × Λ × Fin n, (gen δ l m q : ℝ) ≤ 1 := by
    intro δ m hm
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single δ fun _ h => by simp [gen, h], Fintype.sum_prod_type,
      Fintype.sum_eq_single l fun _ h => by simp [gen, h]]
    have := zModIdentity_202 hm (fun k => if k = 0 then 0 else 1) (by simp)
    simp only [gen, and_self, ite_true]
    simp only [Nat.succ_ne_zero, ite_false, mul_one] at this
    rw [this]
    split_ifs <;> simp
  simp only [existsMatrixTrace, Pi.add_apply, NNReal.coe_add, sum_add_distrib]
  linarith [one α (m := j + 1) j.2, one γ j.2.le]

omit [Fintype σ] in
theorem cardBoundIdentity_3 (hNeInProof : α ≠ γ) {a : σ × Fin n → ℝ≥0}
    (ha : SubMembershipCondition (fun j => a (α, j)) fun j => a (γ, j)) : ∃ (b : σ × Fin n → ℝ≥0) (c : Fin n → ℝ≥0),
    (∀ j, c j ≤ 1) ∧ (∀ j, b (α, j) = b (γ, j)) ∧
    (∀ κ, eNNRealLeMetric n κ (fun j => a (α, j)) - eNNRealLeMetric n κ (fun j => a (γ, j)) = (∑ j, c j : ℝ) * κ) ∧
    ∀ (η : ℝ) (Λ : Finset ℝ), cardBound η Λ a =
      cardBound η Λ b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • existsMatrixTrace α γ x.1 x.2 := by
  obtain ⟨b, c, hc, h, h'⟩ := evalEqZero_15 ha
  refine ⟨fun q => if q.1 = α ∨ q.1 = γ then b q.2 else a q, c, hc, by simp, subEqSum h h', fun η Λ => ?_⟩
  funext ⟨δ, l, i⟩
  have logPos : ∀ d : Fin n → ℝ≥0, ∑ l' : Λ, ∑ j, c j * ((lo η l').toNNReal * if l = l' then d j else 0) =
      (∑ j, c j * d j) * (lo η l).toNNReal := fun d => by
    rw [Fintype.sum_eq_single l fun _ h => by simp [h.symm], sum_mul]
    exact sum_congr rfl fun j _ => by rw [ite_eq_left rfl]; ring
  simp only [cardBound, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  rcases eq_or_ne δ α with rfl | hα
  · simp only [zModIdentity_87 hNeInProof, logPos, true_or, ite_true, h, add_mul]
  rcases eq_or_ne δ γ with rfl | hγ
  · simp only [zModIdentity_74 hNeInProof, logPos, or_true, ite_true, h', add_mul]
  · simp [valueEqZero_311 hα hγ, hα, hγ]

end ArithmeticProofFramework.Ultralimits.CombToNNRealTheory
