import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_001
import Conjectures.CenterManuscripts.BaysDagger.B_007
import Conjectures.CenterManuscripts.BaysDagger.B_007
import Conjectures.CenterManuscripts.BaysDagger.B_007
import Conjectures.CenterManuscripts.BaysDagger.B_008
import Conjectures.CenterManuscripts.BaysDagger.B_008
import Conjectures.CenterManuscripts.BaysDagger.B_005

section BaysSec_104




 












































































 

public section

open Finset Function Height AdmissibleAbsValues Real

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {α ι κ : Type*}


 
private lemma bp104_mulHeight_boolSign :
    mulHeight (fun b : Bool ↦ if b then (-1 : K) else 1) = 1 := by
  have he : (fun b : Bool ↦ if b then (-1 : K) else 1) ∘ finTwoEquiv = ![(1 : K), -1] := by
    ext i
    fin_cases i <;> rfl
  rw [← mulHeight_comp_equiv finTwoEquiv, he, mulHeight_swap, ← mulHeight₁_eq_mulHeight,
    show (-1 : K) = -(1 : K) from rfl, mulHeight₁_neg, mulHeight₁_one]







 
theorem mulHeight_sum_sign_comp_le' [Finite ι] [Finite κ] {n : ℕ} (hn : 0 < n)
    {s : ι → Finset α} (hs : ∀ i, #(s i) ≤ n) {ε : α → ι → K}
    (hε : ∀ a i, ε a i = 1 ∨ ε a i = -1) (f : α → ι → κ) (w : κ → K) :
    mulHeight (fun i ↦ ∑ a ∈ s i, ε a i * w (f a i)) ≤ (n : ℝ) ^ totalWeight K * mulHeight w := by
  classical
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ totalWeight K := one_le_pow₀ (by exact_mod_cast hn)
  rcases eq_or_ne w 0 with rfl | hw
  · have h0 : (fun i ↦ ∑ a ∈ s i, ε a i * (0 : κ → K) (f a i)) = (0 : ι → K) := by
      ext i
      simp
    rw [h0, mulHeight_zero, mulHeight_zero, mul_one]
    exact hn1
  have hy : (fun b : Bool ↦ if b then (-1 : K) else 1) ≠ 0 := fun h ↦ by
    simpa using congrFun h false
  have key := mulHeight_sum_comp_le' hn hs (fun a i ↦ (f a i, decide (ε a i = -1)))
    (fun q : κ × Bool ↦ w q.1 * (if q.2 then (-1 : K) else 1))
  rw [mulHeight_fun_mul_eq hw hy, bp104_mulHeight_boolSign, mul_one] at key
  refine le_trans (le_of_eq ?_) key
  congr 1
  funext i
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hd : ε a i = -1
  · rw [show decide (ε a i = -1) = true from decide_eq_true hd]
    simp [hd]
  · rw [show decide (ε a i = -1) = false from decide_eq_false hd]
    rcases hε a i with h | h
    · simp [h]
    · exact absurd h hd

end Height

namespace Matrix

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {m n p m' n' : Type*}



 
 noncomputable def mulHeight (A : Matrix m n K) : ℝ :=
  Height.mulHeight fun q : m × n ↦ A q.1 q.2


 
 noncomputable def logHeight (A : Matrix m n K) : ℝ := log (mulHeight A)

theorem logHeight_eq_log_mulHeight (A : Matrix m n K) : logHeight A = log (mulHeight A) := rfl

theorem logHeight_eq (A : Matrix m n K) :
    logHeight A = Height.logHeight fun q : m × n ↦ A q.1 q.2 := rfl



 
 noncomputable def mulHeightAff (A : Matrix m n K) : ℝ :=
  Height.mulHeightAff fun q : m × n ↦ A q.1 q.2

 
 noncomputable def logHeightAff (A : Matrix m n K) : ℝ := log (mulHeightAff A)

theorem logHeightAff_eq_log_mulHeightAff (A : Matrix m n K) :
    logHeightAff A = log (mulHeightAff A) :=
  rfl

@[simp]
theorem mulHeight_zero : mulHeight (0 : Matrix m n K) = 1 := Height.mulHeight_zero

@[simp]
theorem logHeight_zero : logHeight (0 : Matrix m n K) = 0 := by
  rw [logHeight_eq_log_mulHeight, mulHeight_zero, log_one]

theorem mulHeight_neg (A : Matrix m n K) : mulHeight (-A) = mulHeight A :=
  Height.mulHeight_neg _

theorem logHeight_neg (A : Matrix m n K) : logHeight (-A) = logHeight A := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_neg]


 
theorem mulHeight_transpose (A : Matrix m n K) : mulHeight Aᵀ = mulHeight A :=
  Height.mulHeight_comp_equiv (Equiv.prodComm n m) fun q : m × n ↦ A q.1 q.2

theorem logHeight_transpose (A : Matrix m n K) : logHeight Aᵀ = logHeight A := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_transpose]


 
theorem mulHeight_submatrix_equiv (A : Matrix m n K) (e : m' ≃ m) (e' : n' ≃ n) :
    mulHeight (A.submatrix e e') = mulHeight A :=
  Height.mulHeight_comp_equiv (e.prodCongr e') fun q : m × n ↦ A q.1 q.2

theorem logHeight_submatrix_equiv (A : Matrix m n K) (e : m' ≃ m) (e' : n' ≃ n) :
    logHeight (A.submatrix e e') = logHeight A := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_submatrix_equiv]

section Basic

variable [Finite m] [Finite n]

theorem one_le_mulHeight (A : Matrix m n K) : 1 ≤ mulHeight A := Height.one_le_mulHeight _

theorem mulHeight_pos (A : Matrix m n K) : 0 < mulHeight A := Height.mulHeight_pos _

theorem mulHeight_ne_zero (A : Matrix m n K) : mulHeight A ≠ 0 := Height.mulHeight_ne_zero _

theorem logHeight_nonneg (A : Matrix m n K) : 0 ≤ logHeight A := Height.logHeight_nonneg _

theorem one_le_mulHeightAff (A : Matrix m n K) : 1 ≤ mulHeightAff A :=
  Height.one_le_mulHeightAff _

theorem mulHeightAff_pos (A : Matrix m n K) : 0 < mulHeightAff A := Height.mulHeightAff_pos _

theorem mulHeightAff_ne_zero (A : Matrix m n K) : mulHeightAff A ≠ 0 :=
  Height.mulHeightAff_ne_zero _

theorem logHeightAff_nonneg (A : Matrix m n K) : 0 ≤ logHeightAff A :=
  Height.logHeightAff_nonneg _

theorem mulHeight_le_mulHeightAff (A : Matrix m n K) : mulHeight A ≤ mulHeightAff A :=
  Height.mulHeight_le_mulHeightAff _

theorem logHeight_le_logHeightAff (A : Matrix m n K) : logHeight A ≤ logHeightAff A :=
  Height.logHeight_le_logHeightAff _


 
theorem mulHeightAff_col_le (A : Matrix m n K) (j : n) :
    Height.mulHeightAff (fun i ↦ A i j) ≤ mulHeightAff A :=
  Height.mulHeightAff_comp_le (fun i ↦ (i, j)) fun q : m × n ↦ A q.1 q.2

theorem mulHeight_submatrix_le [Finite m'] [Finite n'] (A : Matrix m n K) (f : m' → m)
    (g : n' → n) : mulHeight (A.submatrix f g) ≤ mulHeight A :=
  Height.mulHeight_comp_le (Prod.map f g) fun q : m × n ↦ A q.1 q.2

theorem logHeight_submatrix_le [Finite m'] [Finite n'] (A : Matrix m n K) (f : m' → m)
    (g : n' → n) : logHeight (A.submatrix f g) ≤ logHeight A :=
  Height.logHeight_comp_le (Prod.map f g) fun q : m × n ↦ A q.1 q.2

theorem mulHeight_smul (A : Matrix m n K) {c : K} (hc : c ≠ 0) : mulHeight (c • A) = mulHeight A :=
  Height.mulHeight_smul_eq_mulHeight _ hc

theorem logHeight_smul (A : Matrix m n K) {c : K} (hc : c ≠ 0) : logHeight (c • A) = logHeight A :=
  by rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_smul _ hc]

end Basic

section Mul

variable [Finite m] [Fintype n] [Finite p]









 
theorem mulHeight_mul_le [Nonempty n] (A : Matrix m n K) (B : Matrix n p K) :
    mulHeight (A * B) ≤ (Fintype.card n : ℝ) ^ totalWeight K * (mulHeight A * mulHeight B) := by
  have hcard : (1 : ℝ) ≤ (Fintype.card n : ℝ) ^ totalWeight K :=
    one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
  have key := Height.mulHeight_sum_comp_le' (K := K) (ι := m × p) (α := n)
    (n := Fintype.card n) Fintype.card_pos (s := fun _ ↦ (univ : Finset n))
    (fun _ ↦ le_of_eq card_univ) (fun k q ↦ ((q.1, k), (k, q.2)))
    (fun r : (m × n) × (n × p) ↦ A r.1.1 r.1.2 * B r.2.1 r.2.2)
  have hL : (fun q : m × p ↦ ∑ k ∈ (univ : Finset n), A q.1 k * B k q.2)
      = fun q : m × p ↦ (A * B) q.1 q.2 := by
    ext q
    rw [Matrix.mul_apply]
  rw [hL] at key
  have hone : (1 : ℝ) ≤ (Fintype.card n : ℝ) ^ totalWeight K * (mulHeight A * mulHeight B) :=
    hcard.trans <| le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mulHeight _) (one_le_mulHeight _))
  rcases eq_or_ne (fun q : m × n ↦ A q.1 q.2) 0 with hA | hA
  · have hAB : A * B = 0 := by
      have : A = 0 := by ext i k; exact congrFun hA (i, k)
      simp [this]
    rwa [hAB, mulHeight_zero]
  rcases eq_or_ne (fun q : n × p ↦ B q.1 q.2) 0 with hB | hB
  · have hAB : A * B = 0 := by
      have : B = 0 := by ext k j; exact congrFun hB (k, j)
      simp [this]
    rwa [hAB, mulHeight_zero]
  rwa [Height.mulHeight_fun_mul_eq hA hB] at key

 
theorem logHeight_mul_le [Nonempty n] (A : Matrix m n K) (B : Matrix n p K) :
    logHeight (A * B) ≤ totalWeight K * log (Fintype.card n) + (logHeight A + logHeight B) := by
  have hcard : (0 : ℝ) < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos (α := n)
  simp only [logHeight_eq_log_mulHeight]
  refine (log_le_log (mulHeight_pos _) (mulHeight_mul_le A B)).trans_eq ?_
  rw [log_mul (pow_ne_zero _ hcard.ne') (mul_ne_zero (mulHeight_ne_zero A) (mulHeight_ne_zero B)),
    log_mul (mulHeight_ne_zero A) (mulHeight_ne_zero B), log_pow]


 
theorem mulHeight_mulVec_le [Nonempty n] (A : Matrix m n K) (x : n → K) :
    Height.mulHeight (A.mulVec x)
      ≤ (Fintype.card n : ℝ) ^ totalWeight K * mulHeight A * Height.mulHeight x := by
  have := Height.mulHeight_linearMap_apply_le (fun q : m × n ↦ A q.1 q.2) x
  rwa [Nat.card_eq_fintype_card] at this

 
theorem logHeight_mulVec_le [Nonempty n] (A : Matrix m n K) (x : n → K) :
    Height.logHeight (A.mulVec x)
      ≤ totalWeight K * log (Fintype.card n) + (logHeight A + Height.logHeight x) := by
  have hcard : (0 : ℝ) < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos (α := n)
  simp only [logHeight_eq_log_mulHeight, Height.logHeight_eq_log_mulHeight]
  refine (log_le_log (Height.mulHeight_pos _) (mulHeight_mulVec_le A x)).trans_eq ?_
  rw [mul_assoc, log_mul (pow_ne_zero _ hcard.ne')
      (mul_ne_zero (mulHeight_ne_zero A) (Height.mulHeight_ne_zero x)),
    log_mul (mulHeight_ne_zero A) (Height.mulHeight_ne_zero x), log_pow]

end Mul

section Det

variable [Fintype n] [DecidableEq n]







 
theorem mulHeight₁_det_le (A : Matrix n n K) :
    Height.mulHeight₁ A.det ≤ (Nat.factorial (Fintype.card n) : ℝ) ^ totalWeight K
      * ∏ j, Height.mulHeightAff fun i ↦ A i j := by
  classical
  set x : n → Option n → K := fun j o ↦ o.elim 1 fun i ↦ A i j with hxdef
  have hxne : ∀ j, x j ≠ 0 := fun j ↦ Height.optionElim_one_ne_zero _
  set w : (n → Option n) → K := fun I ↦ ∏ j, x j (I j) with hwdef
  have hwh : Height.mulHeight w = ∏ j, Height.mulHeightAff fun i ↦ A i j :=
    Height.mulHeight_fun_prod_eq hxne
  set ee : Equiv.Perm n → Fin 2 → K := fun σ ↦ ![((Equiv.Perm.sign σ : ℤ) : K), 1] with heedef
  have hee : ∀ σ i, ee σ i = 1 ∨ ee σ i = -1 := by
    intro σ i
    fin_cases i
    · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [heedef, h]
    · simp [heedef]
  set s : Fin 2 → Finset (Equiv.Perm n) := ![Finset.univ, {1}] with hsdef
  have hcard : ∀ i, #(s i) ≤ Nat.factorial (Fintype.card n) := by
    intro i
    fin_cases i
    · simp [hsdef, Finset.card_univ, Fintype.card_perm]
    · simpa [hsdef] using (Nat.factorial_pos (Fintype.card n)).nat_succ_le
  set f : Equiv.Perm n → Fin 2 → (n → Option n) :=
    fun σ ↦ ![fun j ↦ some (σ j), fun _ ↦ none] with hfdef
  have key := Height.mulHeight_sum_sign_comp_le' (K := K) (Nat.factorial_pos (Fintype.card n))
    hcard hee f w
  have hval : (fun i ↦ ∑ a ∈ s i, ee a i * w (f a i)) = ![A.det, 1] := by
    ext i
    fin_cases i
    · simp [hsdef, hwdef, hxdef, heedef, hfdef, Matrix.det_apply']
    · simp [hsdef, hwdef, hxdef, heedef, hfdef]
  rw [hval, hwh] at key
  rwa [Height.mulHeight₁_eq_mulHeight]

 
theorem logHeight₁_det_le (A : Matrix n n K) :
    Height.logHeight₁ A.det ≤ totalWeight K * log (Nat.factorial (Fintype.card n))
      + ∑ j, Height.logHeightAff fun i ↦ A i j := by
  have hf : (0 : ℝ) < Nat.factorial (Fintype.card n) := by
    exact_mod_cast Nat.factorial_pos (Fintype.card n)
  simp only [Height.logHeight₁_eq_log_mulHeight₁, Height.logHeightAff_eq_log_mulHeightAff]
  rw [← log_prod fun j _ ↦ Height.mulHeightAff_ne_zero (fun i ↦ A i j)]
  refine (log_le_log (Height.mulHeight₁_pos _) (mulHeight₁_det_le A)).trans_eq ?_
  rw [log_mul (pow_ne_zero _ hf.ne')
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Height.mulHeightAff_ne_zero _), log_pow]



 
theorem mulHeight₁_det_le_mulHeightAff_pow (A : Matrix n n K) :
    Height.mulHeight₁ A.det ≤ (Nat.factorial (Fintype.card n) : ℝ) ^ totalWeight K
      * mulHeightAff A ^ Fintype.card n := by
  refine (mulHeight₁_det_le A).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc ∏ j, Height.mulHeightAff (fun i ↦ A i j) ≤ ∏ _j : n, mulHeightAff A :=
        Finset.prod_le_prod₀ (fun j _ ↦ (Height.mulHeightAff_pos _).le)
          fun j _ ↦ mulHeightAff_col_le A j
    _ = mulHeightAff A ^ Fintype.card n := by rw [Finset.prod_const, Finset.card_univ]

 
theorem logHeight₁_det_le_mulHeightAff_pow (A : Matrix n n K) :
    Height.logHeight₁ A.det ≤ totalWeight K * log (Nat.factorial (Fintype.card n))
      + Fintype.card n * logHeightAff A := by
  have hf : (0 : ℝ) < Nat.factorial (Fintype.card n) := by
    exact_mod_cast Nat.factorial_pos (Fintype.card n)
  simp only [Height.logHeight₁_eq_log_mulHeight₁, logHeightAff_eq_log_mulHeightAff]
  refine (log_le_log (Height.mulHeight₁_pos _) (mulHeight₁_det_le_mulHeightAff_pow A)).trans_eq ?_
  rw [log_mul (pow_ne_zero _ hf.ne') (pow_ne_zero _ (mulHeightAff_ne_zero A)), log_pow, log_pow]

end Det





 
theorem exists_not_mulHeight₁_det_le (c : ℝ) :
    ∃ A : Matrix (Fin 1) (Fin 1) ℚ, ¬ Height.mulHeight₁ A.det ≤ c * mulHeight A := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max c 1)
  have hN1 : (1 : ℝ) < N := (le_max_right c 1).trans_lt hN
  have hN0 : N ≠ 0 := by
    rintro rfl
    norm_num at hN1
  have : NeZero N := ⟨hN0⟩
  refine ⟨Matrix.of ![![(N : ℚ)]], ?_⟩
  rw [mulHeight, Height.mulHeight_eq_one_of_subsingleton, mul_one, Matrix.det_fin_one,
    show (Matrix.of ![![(N : ℚ)]] : Matrix (Fin 1) (Fin 1) ℚ) 0 0 = ((N : ℕ) : ℚ) from rfl,
    Rat.mulHeight₁_natCast]
  exact not_le.2 ((le_max_left c 1).trans_lt hN)

end Matrix

namespace Matrix

variable {K : Type*} [Field K] [NumberField K] {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]








 


 
 noncomputable def arakelovMulHeight (A : Matrix m n K) : ℝ :=
  NumberField.arakelovMulHeight fun q : m × n ↦ A q.1 q.2

 
 noncomputable def arakelovLogHeight (A : Matrix m n K) : ℝ := log (arakelovMulHeight A)

theorem arakelovLogHeight_eq_log_arakelovMulHeight (A : Matrix m n K) :
    arakelovLogHeight A = log (arakelovMulHeight A) :=
  rfl

@[simp]
theorem arakelovMulHeight_zero : arakelovMulHeight (0 : Matrix m n K) = 1 :=
  NumberField.arakelovMulHeight_zero

theorem one_le_arakelovMulHeight (A : Matrix m n K) : 1 ≤ arakelovMulHeight A :=
  NumberField.one_le_arakelovMulHeight _

theorem arakelovMulHeight_pos (A : Matrix m n K) : 0 < arakelovMulHeight A :=
  NumberField.arakelovMulHeight_pos _

theorem arakelovMulHeight_ne_zero (A : Matrix m n K) : arakelovMulHeight A ≠ 0 :=
  NumberField.arakelovMulHeight_ne_zero _

theorem arakelovLogHeight_nonneg (A : Matrix m n K) : 0 ≤ arakelovLogHeight A :=
  NumberField.arakelovLogHeight_nonneg _

theorem mulHeight_le_arakelovMulHeight (A : Matrix m n K) :
    mulHeight A ≤ arakelovMulHeight A :=
  NumberField.mulHeight_le_arakelovMulHeight _

omit [NumberField K] in


 
private lemma bp104_sum_sq_mul_le (v : NumberField.InfinitePlace K) (A : Matrix m n K)
    (B : Matrix n p K) :
    ∑ q : m × p, v ((A * B) q.1 q.2) ^ 2
      ≤ (∑ r : m × n, v (A r.1 r.2) ^ 2) * ∑ t : n × p, v (B t.1 t.2) ^ 2 := by
  calc ∑ q : m × p, v ((A * B) q.1 q.2) ^ 2 = ∑ i, ∑ j, v ((A * B) i j) ^ 2 :=
        Fintype.sum_prod_type ..
    _ ≤ ∑ i, ∑ j, (∑ k, v (A i k) ^ 2) * ∑ k, v (B k j) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        calc v ((A * B) i j) ^ 2 = v (∑ k, A i k * B k j) ^ 2 := by rw [Matrix.mul_apply]
          _ ≤ (∑ k, v (A i k) * v (B k j)) ^ 2 := by
              gcongr ?_ ^ 2
              refine (v.1.sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
              exact map_mul ..
          _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ i, ∑ k, v (A i k) ^ 2) * ∑ j, ∑ k, v (B k j) ^ 2 := (Finset.sum_mul_sum ..).symm
    _ = (∑ r : m × n, v (A r.1 r.2) ^ 2) * ∑ t : n × p, v (B t.1 t.2) ^ 2 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        congr 1
        exact Finset.sum_comm

omit [NumberField K] [Fintype m] [Fintype p] in

 
private lemma bp104_iSup_mul_le [Finite m] [Finite p] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (A : Matrix m n K) (B : Matrix n p K) :
    ⨆ q : m × p, v ((A * B) q.1 q.2)
      ≤ (⨆ r : m × n, v (A r.1 r.2)) * ⨆ t : n × p, v (B t.1 t.2) := by
  have hA : (0 : ℝ) ≤ ⨆ r : m × n, v (A r.1 r.2) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hB : (0 : ℝ) ≤ ⨆ t : n × p, v (B t.1 t.2) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  rcases isEmpty_or_nonempty (m × p) with h | h
  · simpa using mul_nonneg hA hB
  refine ciSup_le fun q ↦ ?_
  rw [Matrix.mul_apply]
  refine hv.apply_sum_univ_le.trans ?_
  rcases isEmpty_or_nonempty n with hn | hn
  · simp
  refine ciSup_le fun k ↦ ?_
  rw [map_mul]
  gcongr
  · exact Finite.le_ciSup_of_le (q.1, k) le_rfl
  · exact Finite.le_ciSup_of_le (k, q.2) le_rfl





 
theorem arakelovMulHeight_mul_le (A : Matrix m n K) (B : Matrix n p K) :
    arakelovMulHeight (A * B) ≤ arakelovMulHeight A * arakelovMulHeight B := by
  rcases eq_or_ne (fun q : m × p ↦ (A * B) q.1 q.2) 0 with h0 | h0
  · rw [arakelovMulHeight, h0, NumberField.arakelovMulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_arakelovMulHeight A) (one_le_arakelovMulHeight B)
  have hA : (fun r : m × n ↦ A r.1 r.2) ≠ 0 := by
    intro h
    have hA0 : A = 0 := by ext i k; exact congrFun h (i, k)
    exact h0 (baysFunext fun q ↦ by simp [hA0])
  have hB : (fun t : n × p ↦ B t.1 t.2) ≠ 0 := by
    intro h
    have hB0 : B = 0 := by ext k j; exact congrFun h (k, j)
    exact h0 (baysFunext fun q ↦ by simp [hB0])
  have hfinA :
      (fun v : NumberField.FinitePlace K ↦ ⨆ r : m × n, v (A r.1 r.2)).HasFiniteMulSupport :=
    Height.baysHasFiniteMulSupport_iSup hA
  have hfinB :
      (fun v : NumberField.FinitePlace K ↦ ⨆ t : n × p, v (B t.1 t.2)).HasFiniteMulSupport :=
    Height.baysHasFiniteMulSupport_iSup hB
  have hfin0 :
      (fun v : NumberField.FinitePlace K ↦ ⨆ q : m × p, v ((A * B) q.1 q.2)).HasFiniteMulSupport :=
    Height.baysHasFiniteMulSupport_iSup h0
  rw [arakelovMulHeight, arakelovMulHeight, arakelovMulHeight,
    NumberField.arakelovMulHeight_eq h0, NumberField.arakelovMulHeight_eq hA,
    NumberField.arakelovMulHeight_eq hB, mul_mul_mul_comm]
  refine mul_le_mul ?_ ?_ ?_ ?_
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ ?_
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (bp104_sum_sq_mul_le v A B) (by positivity)
  · rw [← finprod_mul_distrib hfinA hfinB]
    exact finprod_le_finprod₀ hfin0 (fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
      (hfinA.mul hfinB) fun v ↦ bp104_iSup_mul_le (NumberField.FinitePlace.add_le v) A B
  · exact finprod_nonneg fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
  · positivity


 
theorem arakelovLogHeight_mul_le (A : Matrix m n K) (B : Matrix n p K) :
    arakelovLogHeight (A * B) ≤ arakelovLogHeight A + arakelovLogHeight B := by
  simp only [arakelovLogHeight_eq_log_arakelovMulHeight]
  refine (log_le_log (arakelovMulHeight_pos _) (arakelovMulHeight_mul_le A B)).trans_eq ?_
  rw [log_mul (arakelovMulHeight_ne_zero A) (arakelovMulHeight_ne_zero B)]


 
theorem arakelovMulHeight_mulVec_le (A : Matrix m n K) (x : n → K) :
    NumberField.arakelovMulHeight (A.mulVec x)
      ≤ arakelovMulHeight A * NumberField.arakelovMulHeight x :=
  NumberField.arakelovMulHeight_linearMap_apply_le (fun q : m × n ↦ A q.1 q.2) x

 
theorem arakelovLogHeight_mulVec_le (A : Matrix m n K) (x : n → K) :
    NumberField.arakelovLogHeight (A.mulVec x)
      ≤ arakelovLogHeight A + NumberField.arakelovLogHeight x :=
  NumberField.arakelovLogHeight_linearMap_apply_le (fun q : m × n ↦ A q.1 q.2) x

end Matrix








 

section Examples

open Height NumberField

private def bp104_exA : Matrix (Fin 1) (Fin 2) ℚ := Matrix.of ![![1, 1]]

private def bp104_exB : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 0], ![1, 1]]

private lemma bp104_mulHeight_exA : Matrix.mulHeight bp104_exA = 1 := by
  have h : (fun q : Fin 1 × Fin 2 ↦ bp104_exA q.1 q.2) = 1 := by
    ext q
    obtain ⟨i, j⟩ := q
    fin_cases i
    fin_cases j <;> rfl
  rw [Matrix.mulHeight, h, mulHeight_one]

private lemma bp104_mulHeight_exB : Matrix.mulHeight bp104_exB = 1 := by
  have h : (fun q : Fin 2 × Fin 2 ↦ bp104_exB q.1 q.2)
      = ((↑) : ℤ → ℚ) ∘ fun q : Fin 2 × Fin 2 ↦ ![![1, 0], ![1, 1]] q.1 q.2 := by
    ext q
    obtain ⟨i, j⟩ := q
    fin_cases i <;> fin_cases j <;> rfl
  have hsup : (⨆ q : Fin 2 × Fin 2, |(![![1, 0], ![1, 1]] : Fin 2 → Fin 2 → ℤ) q.1 q.2|) = 1 :=
    le_antisymm
      (ciSup_le fun q ↦ by obtain ⟨i, j⟩ := q; fin_cases i <;> fin_cases j <;> decide)
      (Finite.le_ciSup_of_le (0, 0) (by decide))
  rw [Matrix.mulHeight, h, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hsup]
  norm_num

private lemma bp104_mulHeight_exA_mul_exB : Matrix.mulHeight (bp104_exA * bp104_exB) = 2 := by
  have h : (fun q : Fin 1 × Fin 2 ↦ (bp104_exA * bp104_exB) q.1 q.2)
      = ((↑) : ℤ → ℚ) ∘ fun q : Fin 1 × Fin 2 ↦ ![2, 1] q.2 := by
    ext q
    obtain ⟨i, j⟩ := q
    fin_cases i
    fin_cases j <;> norm_num [bp104_exA, bp104_exB, Matrix.mul_apply, Fin.sum_univ_two]
  have hsup : (⨆ q : Fin 1 × Fin 2, |(![2, 1] : Fin 2 → ℤ) q.2|) = 2 :=
    le_antisymm
      (ciSup_le fun q ↦ by
        obtain ⟨i, j⟩ := q
        fin_cases i
        fin_cases j <;> decide)
      (Finite.le_ciSup_of_le (0, 0) (by decide))
  rw [Matrix.mulHeight, h, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hsup]
  norm_num




 
example :
    Matrix.mulHeight (bp104_exA * bp104_exB) = 2 ∧ Matrix.mulHeight bp104_exA = 1 ∧ Matrix.mulHeight bp104_exB = 1
      ∧ (Fintype.card (Fin 2) : ℝ) ^ totalWeight ℚ = 2 := by
  have hw : totalWeight ℚ = 1 := by
    rw [NumberField.totalWeight_eq_finrank, Module.finrank_self]
  exact ⟨bp104_mulHeight_exA_mul_exB, bp104_mulHeight_exA, bp104_mulHeight_exB, by rw [hw]; norm_num⟩

private lemma bp104_mulHeight_map_eq {K : Type*} [Field K] [NumberField K] {m' n' : Type*} [Finite m']
    [Finite n'] (M : Matrix m' n' ℚ) :
    Matrix.mulHeight (M.map (algebraMap ℚ K)) = Matrix.mulHeight M ^ Module.finrank ℚ K := by
  have he : (fun q : m' × n' ↦ (M.map (algebraMap ℚ K)) q.1 q.2)
      = algebraMap ℚ K ∘ fun q : m' × n' ↦ M q.1 q.2 := rfl
  rw [Matrix.mulHeight, Matrix.mulHeight, he]
  exact (NumberField.mulHeight_pow_finrank _).symm





 
example (K : Type*) [Field K] [NumberField K] :
    Matrix.mulHeight (bp104_exA.map (algebraMap ℚ K) * bp104_exB.map (algebraMap ℚ K)) = 2 ^ totalWeight K
      ∧ Matrix.mulHeight (bp104_exA.map (algebraMap ℚ K)) = 1
      ∧ Matrix.mulHeight (bp104_exB.map (algebraMap ℚ K)) = 1 := by
  have hdeg : totalWeight K = Module.finrank ℚ K := NumberField.totalWeight_eq_finrank K
  refine ⟨?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, bp104_mulHeight_map_eq, bp104_mulHeight_exA_mul_exB, hdeg]
  · rw [bp104_mulHeight_map_eq, bp104_mulHeight_exA, one_pow]
  · rw [bp104_mulHeight_map_eq, bp104_mulHeight_exB, one_pow]



 
example :
    ¬ Matrix.mulHeight ((0 : Matrix (Fin 1) (Fin 0) ℚ) * (0 : Matrix (Fin 0) (Fin 1) ℚ))
      ≤ (Fintype.card (Fin 0) : ℝ) ^ totalWeight ℚ
          * (Matrix.mulHeight (0 : Matrix (Fin 1) (Fin 0) ℚ)
              * Matrix.mulHeight (0 : Matrix (Fin 0) (Fin 1) ℚ)) := by
  have hw : totalWeight ℚ = 1 := by
    rw [NumberField.totalWeight_eq_finrank, Module.finrank_self]
  rw [Matrix.zero_mul, Matrix.mulHeight_zero, Matrix.mulHeight_zero, Matrix.mulHeight_zero, hw]
  norm_num




 
example {K : Type*} [Field K] [NumberField K] {m : Type*} [Fintype m] (A : Matrix m (Fin 1) K) :
    Matrix.arakelovMulHeight (A * (1 : Matrix (Fin 1) (Fin 1) K))
      = Matrix.arakelovMulHeight A * Matrix.arakelovMulHeight (1 : Matrix (Fin 1) (Fin 1) K) := by
  have h1 : Matrix.arakelovMulHeight (1 : Matrix (Fin 1) (Fin 1) K) = 1 :=
    arakelovMulHeight_eq_one_of_subsingleton _
  rw [Matrix.mul_one, h1, mul_one]

end Examples

end
end BaysSec_104

section BaysSec_105




 

























































 

public section

open MeasureTheory Measure Set Metric ENNReal Pointwise
open scoped Real

variable {E F : Type*}



 
 def HasSliceBound [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
    (μ : Measure E) (g : E → ℝ≥0∞) (Q : Set E) : Prop :=
  ∀ A : Set E, MeasurableSet A → Convex ℝ A → (∀ x ∈ A, -x ∈ A) →
    ∫⁻ x in A, g x ∂μ ≤ μ (A ∩ Q)

 
theorem Set.neg_eq_self_of_neg_mem {G : Type*} [InvolutiveNeg G] {A : Set G}
    (h : ∀ x ∈ A, -x ∈ A) : -A = A := by
  ext x
  simp only [Set.mem_neg]
  exact ⟨fun hx => by simpa using h _ hx, fun hx => h x hx⟩




 
theorem HasSliceBound.lintegral_le [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
    {μ : Measure E} [SFinite μ] {g : E → ℝ≥0∞} {Q : Set E}
    (hb : HasSliceBound μ g Q) (hg : Measurable g)
    {f : E → ℝ≥0∞} (hf : Measurable f) (hfe : ∀ x, f (-x) = f x) (hflc : LogConcave f) :
    ∫⁻ x, f x * g x ∂μ ≤ ∫⁻ x in Q, f x ∂μ := by
  have hK : ∀ t : ℝ, MeasurableSet {x : E | ENNReal.ofReal t < f x} := fun t =>
    measurableSet_lt measurable_const hf
  calc ∫⁻ x, f x * g x ∂μ = ∫⁻ x, f x ∂(μ.withDensity g) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hg hf]
        exact lintegral_congr fun x => mul_comm _ _
    _ = ∫⁻ t in Ioi (0 : ℝ), (μ.withDensity g) {x | ENNReal.ofReal t < f x} :=
        lintegral_eq_lintegral_measure_ofReal_lt _ hf
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in {x | ENNReal.ofReal t < f x}, g x ∂μ :=
        lintegral_congr fun t => withDensity_apply g (hK t)
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), μ ({x | ENNReal.ofReal t < f x} ∩ Q) :=
        lintegral_mono fun t => hb _ (hK t) (hflc.convex_lt _)
          (fun x hx => by change ENNReal.ofReal t < f (-x); rw [hfe x]; exact hx)
    _ = ∫⁻ t in Ioi (0 : ℝ), (μ.restrict Q) {x | ENNReal.ofReal t < f x} :=
        lintegral_congr fun t => (Measure.restrict_apply (hK t)).symm
    _ = ∫⁻ x, f x ∂(μ.restrict Q) := (lintegral_eq_lintegral_measure_ofReal_lt _ hf).symm



 
theorem hasSliceBound_closedBall [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {ρ : ℝ} (hρ : 0 < ρ) (hball : μ (closedBall 0 ρ) = 1)
    (hgauss : ∫⁻ x, gaussDensity x ∂μ = 1) :
    HasSliceBound μ gaussDensity (closedBall (0 : E) ρ) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · intro A hA _ _
    have hcb : closedBall (0 : E) ρ = univ := by
      ext x; simp [Subsingleton.elim x (0 : E), hρ.le]
    have hg : ∀ x : E, gaussDensity x = 1 := fun x => by
      rw [Subsingleton.elim x (0 : E), gaussDensity_zero]
    simp [hg, hcb]
  intro A hA hAconv hAsymm
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  have h0 : (0 : E) ∈ A := by
    have := hAconv ha (hAsymm a ha) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa using this
  set n := Module.finrank ℝ E with hn
  set W := Measure.volumeIoiPow (n - 1) with hW
  set c : ℝ≥0∞ := ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-π * (r : ℝ) ^ 2)) ∂W with hcdef
  set d : ℝ≥0∞ := W {r : Ioi (0 : ℝ) | (r : ℝ) ≤ ρ} with hddef
  have hnorm : ∀ (u : sphere (0 : E) 1) (r : Ioi (0 : ℝ)), ‖(r : ℝ) • (u : E)‖ = (r : ℝ) := by
    intro u r
    rw [norm_smul, mem_sphere_zero_iff_norm.mp u.2, mul_one, Real.norm_eq_abs, abs_of_pos r.2]
  have hgsmul : ∀ (u : sphere (0 : E) 1) (r : Ioi (0 : ℝ)),
      gaussDensity ((r : ℝ) • (u : E)) = ENNReal.ofReal (Real.exp (-π * (r : ℝ) ^ 2)) := by
    intro u r; rw [gaussDensity_def, hnorm]
  have hSne : μ.toSphere univ ≠ 0 := by
    simp only [ne_eq, measure_univ_eq_zero]
    exact Measure.toSphere_ne_zero μ
  have hStop : μ.toSphere univ ≠ ⊤ := measure_ne_top _ _
  have hdmeas : MeasurableSet {r : Ioi (0 : ℝ) | (r : ℝ) ≤ ρ} :=
    measurable_subtype_coe measurableSet_Iic
  have claim1 : μ.toSphere univ * c = 1 := by
    rw [← hgauss, lintegral_eq_lintegral_sphere' μ (f := gaussDensity) measurable_gaussDensity,
      show (fun u : sphere (0 : E) 1 => ∫⁻ r : Ioi (0 : ℝ), gaussDensity ((r : ℝ) • (u : E)) ∂W)
        = fun _ => c from funext fun u => lintegral_congr fun r => hgsmul u r,
      lintegral_const, mul_comm]
  have hcbmem : ∀ (u : sphere (0 : E) 1) (r : Ioi (0 : ℝ)),
      ((r : ℝ) • (u : E) ∈ closedBall (0 : E) ρ) ↔ (r : ℝ) ≤ ρ := by
    intro u r; rw [mem_closedBall, dist_zero_right, hnorm]
  have hd1 : ∀ u : sphere (0 : E) 1, ∫⁻ r : Ioi (0 : ℝ),
      Set.indicator (closedBall (0 : E) ρ) (fun _ => (1 : ℝ≥0∞)) ((r : ℝ) • (u : E)) ∂W = d := by
    intro u
    have he : (fun r : Ioi (0 : ℝ) =>
        Set.indicator (closedBall (0 : E) ρ) (fun _ => (1 : ℝ≥0∞)) ((r : ℝ) • (u : E)))
        = Set.indicator {r : Ioi (0 : ℝ) | (r : ℝ) ≤ ρ} (fun _ => (1 : ℝ≥0∞)) := by
      funext r
      by_cases h : (r : ℝ) ≤ ρ
      · rw [Set.indicator_of_mem ((hcbmem u r).mpr h),
          Set.indicator_of_mem (show r ∈ {r : Ioi (0 : ℝ) | (r : ℝ) ≤ ρ} from h)]
      · rw [Set.indicator_of_notMem (fun hm => h ((hcbmem u r).mp hm)),
          Set.indicator_of_notMem (show r ∉ {r : Ioi (0 : ℝ) | (r : ℝ) ≤ ρ} from h)]
    rw [he, lintegral_indicator hdmeas, setLIntegral_one, hddef]
  have claim2 : μ.toSphere univ * d = 1 := by
    rw [← hball]
    have h1 : μ (closedBall (0 : E) ρ)
        = ∫⁻ x, Set.indicator (closedBall (0 : E) ρ) (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
      rw [lintegral_indicator measurableSet_closedBall, setLIntegral_one]
    rw [h1, lintegral_eq_lintegral_sphere' μ
      (f := Set.indicator (closedBall (0 : E) ρ) (fun _ => (1 : ℝ≥0∞)))
      (measurable_one.indicator measurableSet_closedBall),
      show (fun u : sphere (0 : E) 1 => ∫⁻ r : Ioi (0 : ℝ),
        Set.indicator (closedBall (0 : E) ρ) (fun _ => (1 : ℝ≥0∞)) ((r : ℝ) • (u : E)) ∂W)
        = fun _ => d from funext hd1, lintegral_const, mul_comm]
  have hcd : c = d := (ENNReal.mul_right_inj hSne hStop).mp (claim1.trans claim2.symm)
  have key : ∀ u : sphere (0 : E) 1,
      ∫⁻ r : Ioi (0 : ℝ), Set.indicator A gaussDensity ((r : ℝ) • (u : E)) ∂W ≤
      ∫⁻ r : Ioi (0 : ℝ),
        Set.indicator (A ∩ closedBall (0 : E) ρ) (fun _ => (1 : ℝ≥0∞)) ((r : ℝ) • (u : E)) ∂W := by
    intro u
    by_cases hc : (ρ • (u : E)) ∈ A
    · have hsub : ∀ t : ℝ, 0 < t → t ≤ ρ → (t • (u : E)) ∈ A := by
        intro t ht htρ
        have h1 : (0 : ℝ) ≤ t / ρ := by positivity
        have h2 : (0 : ℝ) ≤ 1 - t / ρ := by
          have : t / ρ ≤ 1 := (div_le_one hρ).mpr htρ
          linarith
        have := hAconv hc h0 h1 h2 (by ring)
        simpa [smul_smul, div_mul_cancel₀ _ hρ.ne'] using this
      have hle : ∫⁻ r : Ioi (0 : ℝ), Set.indicator A gaussDensity ((r : ℝ) • (u : E)) ∂W ≤ c :=
        lintegral_mono fun r => (Set.indicator_le_self _ _ _).trans (hgsmul u r).le
      refine hle.trans ?_
      rw [hcd, hddef, ← setLIntegral_one, ← lintegral_indicator hdmeas]
      refine lintegral_mono fun r => ?_
      by_cases hr : (r : ℝ) ≤ ρ
      · rw [Set.indicator_of_mem (show r ∈ {r : Ioi (0 : ℝ) | (r : ℝ) ≤ ρ} from hr),
          Set.indicator_of_mem (show ((r : ℝ) • (u : E)) ∈ A ∩ closedBall (0 : E) ρ from
            ⟨hsub r r.2 hr, (hcbmem u r).mpr hr⟩)]
      · rw [Set.indicator_of_notMem (show r ∉ {r : Ioi (0 : ℝ) | (r : ℝ) ≤ ρ} from hr)]
        exact zero_le
    · refine lintegral_mono fun r => ?_
      have hr0 : (0 : ℝ) < (r : ℝ) := r.2
      by_cases hmem : ((r : ℝ) • (u : E)) ∈ A
      · have hr : (r : ℝ) ≤ ρ := by
          by_contra hgt
          refine hc ?_
          have hgt' : ρ < (r : ℝ) := not_le.mp hgt
          have h1 : (0 : ℝ) ≤ ρ / (r : ℝ) := le_of_lt (div_pos hρ hr0)
          have h2 : (0 : ℝ) ≤ 1 - ρ / (r : ℝ) := by
            have : ρ / (r : ℝ) ≤ 1 := (div_le_one hr0).mpr hgt'.le
            linarith
          have := hAconv hmem h0 h1 h2 (by ring)
          simpa [smul_smul, div_mul_cancel₀ _ hr0.ne'] using this
        rw [Set.indicator_of_mem hmem,
          Set.indicator_of_mem (show ((r : ℝ) • (u : E)) ∈ A ∩ closedBall (0 : E) ρ from
            ⟨hmem, (hcbmem u r).mpr hr⟩)]
        exact gaussDensity_le_one _
      · rw [Set.indicator_of_notMem hmem]; exact zero_le
  calc ∫⁻ x in A, gaussDensity x ∂μ
      = ∫⁻ x, Set.indicator A gaussDensity x ∂μ := (lintegral_indicator hA _).symm
    _ = ∫⁻ u : sphere (0 : E) 1, ∫⁻ r : Ioi (0 : ℝ),
          Set.indicator A gaussDensity ((r : ℝ) • (u : E)) ∂W ∂μ.toSphere :=
        lintegral_eq_lintegral_sphere' μ (measurable_gaussDensity.indicator hA)
    _ ≤ ∫⁻ u : sphere (0 : E) 1, ∫⁻ r : Ioi (0 : ℝ),
          Set.indicator (A ∩ closedBall (0 : E) ρ) (fun _ => (1 : ℝ≥0∞)) ((r : ℝ) • (u : E)) ∂W
          ∂μ.toSphere := lintegral_mono key
    _ = ∫⁻ x, Set.indicator (A ∩ closedBall (0 : E) ρ) (fun _ => (1 : ℝ≥0∞)) x ∂μ :=
        (lintegral_eq_lintegral_sphere' μ
          (measurable_one.indicator (hA.inter measurableSet_closedBall))).symm
    _ = μ (A ∩ closedBall (0 : E) ρ) := by
        rw [lintegral_indicator (hA.inter measurableSet_closedBall), setLIntegral_one]


 
theorem hasSliceBound_unitVolumeBall [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :
    HasSliceBound (volume : Measure E) gaussDensity (closedBall (0 : E) (unitVolumeRadius E)) :=
  hasSliceBound_closedBall volume unitVolumeRadius_pos volume_closedBall_unitVolumeRadius
    lintegral_gaussDensity_eq_one



 
theorem HasSliceBound.prod
    [MeasurableSpace E] [AddCommGroup E] [Module ℝ E] [MeasurableNeg E]
    [MeasurableSpace F] [AddCommGroup F] [Module ℝ F] [MeasurableNeg F]
    {μ : Measure E} {ν : Measure F} [SFinite μ] [SFinite ν]
    [μ.IsNegInvariant] [ν.IsNegInvariant]
    {g : E → ℝ≥0∞} {h : F → ℝ≥0∞} {Q : Set E} {R : Set F}
    (hg : Measurable g) (hge : ∀ x, g (-x) = g x) (hglc : LogConcave g)
    (hh : Measurable h) (hR : MeasurableSet R)
    (hRc : Convex ℝ R) (hRs : ∀ z ∈ R, -z ∈ R)
    (hPLμ : HasPrekopaLeindler μ) (hPLν : HasPrekopaLeindler ν)
    (hE : HasSliceBound μ g Q) (hF : HasSliceBound ν h R) :
    HasSliceBound (μ.prod ν) (fun p => g p.1 * h p.2) (Q ×ˢ R) := by
  intro A hA hAconv hAsymm
  set K : ℝ → Set E := fun s => {y | ENNReal.ofReal s < g y} with hKdef
  have hKmeas : ∀ s, MeasurableSet (K s) := fun s => measurableSet_lt measurable_const hg
  have hKconv : ∀ s, Convex ℝ (K s) := fun s => hglc.convex_lt _
  have hKsymm : ∀ s, ∀ y ∈ K s, -y ∈ K s := fun s y hy => by
    change ENNReal.ofReal s < g (-y); rw [hge y]; exact hy
  have hAsecE : ∀ z : F, MeasurableSet {y : E | (y, z) ∈ A} := fun z => hA.preimage (by fun_prop)
  have hAsecF : ∀ y : E, MeasurableSet {z : F | (y, z) ∈ A} := fun y => hA.preimage (by fun_prop)
  have hnegE : ∀ z : F, {y : E | (y, -z) ∈ A} = -{y : E | (y, z) ∈ A} := fun z => by
    ext y
    simp only [Set.mem_neg, Set.mem_ofPred_eq]
    exact ⟨fun hy => by simpa using hAsymm _ hy, fun hy => by simpa using hAsymm _ hy⟩
  have hnegF : ∀ y : E, {z : F | (-y, z) ∈ A} = -{z : F | (y, z) ∈ A} := fun y => by
    ext z
    simp only [Set.mem_neg, Set.mem_ofPred_eq]
    exact ⟨fun hz => by simpa using hAsymm _ hz, fun hz => by simpa using hAsymm _ hz⟩
  have hRneg : (-R : Set F) = R := Set.neg_eq_self_of_neg_mem hRs
  have hKneg : ∀ s, (-(K s) : Set E) = K s := fun s => Set.neg_eq_self_of_neg_mem (hKsymm s)
  set f : E → ℝ≥0∞ := fun y => (ν.restrict R) {z | (y, z) ∈ A} with hfdef
  set θ : ℝ → F → ℝ≥0∞ := fun s z => (μ.restrict (K s)) {y | (y, z) ∈ A} with hθdef
  have hfmeas : Measurable f := measurable_measure_prodMk_left hA
  have hθmeas : ∀ s, Measurable (θ s) := fun s => measurable_measure_prodMk_right hA
  have hΘmeas : Measurable fun p : F × ℝ => θ p.2 p.1 := by
    have hS : MeasurableSet {q : E × (F × ℝ) |
        ENNReal.ofReal q.2.2 < g q.1 ∧ (q.1, q.2.1) ∈ A} :=
      (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_snd))
        (hg.comp measurable_fst)).inter (hA.preimage (by fun_prop))
    have heq : (fun p : F × ℝ => θ p.2 p.1)
        = fun p : F × ℝ => μ ((fun y => (y, p)) ⁻¹'
          {q : E × (F × ℝ) | ENNReal.ofReal q.2.2 < g q.1 ∧ (q.1, q.2.1) ∈ A}) := by
      funext p
      rw [hθdef]
      simp only
      rw [Measure.restrict_apply' (hKmeas p.2)]
      congr 1
      ext y
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
    rw [heq]
    exact measurable_measure_prodMk_right hS
  have hfeven : ∀ y, f (-y) = f y := fun y => by
    rw [hfdef]
    simp only
    rw [hnegF y, Measure.restrict_apply (hAsecF y).neg, Measure.restrict_apply (hAsecF y),
      show (-{z : F | (y, z) ∈ A} ∩ R) = -({z : F | (y, z) ∈ A} ∩ R) by
        rw [inter_neg, hRneg], measure_neg]
  have hθeven : ∀ s z, θ s (-z) = θ s z := fun s z => by
    rw [hθdef]
    simp only
    rw [hnegE z, Measure.restrict_apply' (hKmeas s), Measure.restrict_apply' (hKmeas s),
      show (-{y : E | (y, z) ∈ A} ∩ K s) = -({y : E | (y, z) ∈ A} ∩ K s) by
        rw [inter_neg, hKneg], measure_neg]
  have hindA : LogConcave (Set.indicator A (fun _ => (1 : ℝ≥0∞))) := logConcave_indicator hAconv 1
  have hindAmeas : Measurable (Set.indicator A (fun _ => (1 : ℝ≥0∞))) := measurable_one.indicator hA
  have hfeq : (fun y => ∫⁻ z in R, Set.indicator A (fun _ => (1 : ℝ≥0∞)) (y, z) ∂ν) = f := by
    funext y
    rw [show (fun z => Set.indicator A (fun _ => (1 : ℝ≥0∞)) (y, z))
        = Set.indicator {z | (y, z) ∈ A} (fun _ => (1 : ℝ≥0∞)) from rfl,
      lintegral_indicator (hAsecF y), setLIntegral_one, hfdef]
  have hflc : LogConcave f :=
    hfeq ▸ LogConcave.setLIntegral_prod_right hPLν hindAmeas hindA hR hRc
  have hAswapconv : Convex ℝ {q : F × E | (q.2, q.1) ∈ A} :=
    fun _ h1 _ h2 _ _ ha hb hab => hAconv h1 h2 ha hb hab
  have hindA' : LogConcave (Set.indicator {q : F × E | (q.2, q.1) ∈ A} (fun _ => (1 : ℝ≥0∞))) :=
    logConcave_indicator hAswapconv 1
  have hindA'meas :
      Measurable (Set.indicator {q : F × E | (q.2, q.1) ∈ A} (fun _ => (1 : ℝ≥0∞))) :=
    measurable_one.indicator (hA.preimage (by fun_prop))
  have hθlc : ∀ s, LogConcave (θ s) := fun s => by
    have heq : (fun z => ∫⁻ y in K s,
        Set.indicator {q : F × E | (q.2, q.1) ∈ A} (fun _ => (1 : ℝ≥0∞)) (z, y) ∂μ) = θ s := by
      funext z
      rw [show (fun y => Set.indicator {q : F × E | (q.2, q.1) ∈ A} (fun _ => (1 : ℝ≥0∞)) (z, y))
          = Set.indicator {y | (y, z) ∈ A} (fun _ => (1 : ℝ≥0∞)) from rfl,
        lintegral_indicator (hAsecE z), setLIntegral_one, hθdef]
    exact heq ▸ LogConcave.setLIntegral_prod_right hPLμ hindA'meas hindA' (hKmeas s) (hKconv s)
  have hlayer : ∀ S : Set E, MeasurableSet S →
      ∫⁻ y in S, g y ∂μ = ∫⁻ s in Ioi (0 : ℝ), (μ.restrict (K s)) S := by
    intro S _
    rw [lintegral_eq_lintegral_measure_ofReal_lt (μ.restrict S) hg]
    refine lintegral_congr fun s => ?_
    rw [Measure.restrict_apply (hKmeas s), Measure.restrict_apply' (hKmeas s), Set.inter_comm]
  have hW1 : Measurable (Set.indicator A (fun p : E × F => g p.1 * h p.2)) :=
    ((hg.comp measurable_fst).mul (hh.comp measurable_snd)).indicator hA
  have hW2 : Measurable (Set.indicator A (fun p : E × F => g p.1)) :=
    (hg.comp measurable_fst).indicator hA
  have hθs : ∀ z, Measurable fun s => θ s z := fun _ => hΘmeas.comp measurable_prodMk_left
  calc ∫⁻ x in A, g x.1 * h x.2 ∂(μ.prod ν)
      = ∫⁻ z, (∫⁻ y in {y | (y, z) ∈ A}, g y ∂μ) * h z ∂ν := by
        rw [← lintegral_indicator hA, lintegral_prod _ hW1.aemeasurable,
          lintegral_lintegral_swap
            (f := fun (y : E) (z : F) =>
              Set.indicator A (fun p : E × F => g p.1 * h p.2) (y, z)) hW1.aemeasurable]
        refine lintegral_congr fun z => ?_
        rw [show (fun y => Set.indicator A (fun p : E × F => g p.1 * h p.2) (y, z))
            = Set.indicator {y | (y, z) ∈ A} (fun y => g y * h z) from rfl,
          lintegral_indicator (hAsecE z), lintegral_mul_const _ hg]
    _ = ∫⁻ z, (∫⁻ s in Ioi (0 : ℝ), θ s z * h z) ∂ν := by
        refine lintegral_congr fun z => ?_
        rw [hlayer _ (hAsecE z), ← lintegral_mul_const _ (hθs z)]
    _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ z, θ s z * h z ∂ν :=
        lintegral_lintegral_swap (f := fun (z : F) (s : ℝ) => θ s z * h z)
          (hΘmeas.mul (hh.comp measurable_fst)).aemeasurable
    _ ≤ ∫⁻ s in Ioi (0 : ℝ), ∫⁻ z in R, θ s z ∂ν :=
        lintegral_mono fun s => hF.lintegral_le hh (hθmeas s) (hθeven s) (hθlc s)
    _ = ∫⁻ z in R, (∫⁻ s in Ioi (0 : ℝ), θ s z) ∂ν :=
        lintegral_lintegral_swap (f := fun (s : ℝ) (z : F) => θ s z)
          (hΘmeas.comp measurable_swap).aemeasurable
    _ = ∫⁻ z in R, (∫⁻ y in {y | (y, z) ∈ A}, g y ∂μ) ∂ν :=
        lintegral_congr fun z => (hlayer _ (hAsecE z)).symm
    _ = ∫⁻ y, f y * g y ∂μ := by
        have h1 : ∀ z : F, ∫⁻ y in {y | (y, z) ∈ A}, g y ∂μ
            = ∫⁻ y, Set.indicator A (fun p : E × F => g p.1) (y, z) ∂μ := by
          intro z
          rw [show (fun y => Set.indicator A (fun p : E × F => g p.1) (y, z))
              = Set.indicator {y | (y, z) ∈ A} (fun y => g y) from rfl,
            lintegral_indicator (hAsecE z)]
        simp only [h1]
        rw [lintegral_lintegral_swap (μ := ν.restrict R) (ν := μ)
          (f := fun z y => Set.indicator A (fun p : E × F => g p.1) (y, z))
          (hW2.comp measurable_swap).aemeasurable]
        refine lintegral_congr fun y => ?_
        rw [show (fun z => Set.indicator A (fun p : E × F => g p.1) (y, z))
            = Set.indicator {z | (y, z) ∈ A} (fun _ => g y) from rfl,
          lintegral_indicator (hAsecF y), setLIntegral_const, hfdef, mul_comm]
    _ ≤ ∫⁻ y in Q, f y ∂μ := hE.lintegral_le hg hfmeas hfeven hflc
    _ = (μ.prod ν) (A ∩ (Q ×ˢ R)) := by
        rw [← Measure.restrict_apply hA, ← Measure.prod_restrict, Measure.prod_apply hA]
        rfl

 
theorem HasSliceBound.of_measurePreserving [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace F] [AddCommGroup F] [Module ℝ F] {μ : Measure E} {ν : Measure F}
    (e : E ≃ₗ[ℝ] F) (he : MeasurePreserving e μ ν) (hsymm : Measurable e.symm)
    {g : F → ℝ≥0∞} (hg : Measurable g) {Q : Set F} (hQ : MeasurableSet Q)
    (hb : HasSliceBound ν g Q) :
    HasSliceBound μ (fun x => g (e x)) (e ⁻¹' Q) := by
  intro A hA hAconv hAsymm
  have hBA : e ⁻¹' (e.symm ⁻¹' A) = A := by ext x; simp
  have hBmeas : MeasurableSet (e.symm ⁻¹' A) := hsymm hA
  have hBconv : Convex ℝ (e.symm ⁻¹' A) := hAconv.linear_preimage (e.symm : F →ₗ[ℝ] E)
  have hBsymm : ∀ y ∈ e.symm ⁻¹' A, -y ∈ e.symm ⁻¹' A := by
    intro y hy
    have : e.symm (-y) = -(e.symm y) := map_neg _ _
    simpa [Set.mem_preimage, this] using hAsymm _ hy
  have h1 : ∫⁻ x in A, g (e x) ∂μ = ∫⁻ y in e.symm ⁻¹' A, g y ∂ν := by
    rw [← lintegral_indicator hBmeas, ← he.lintegral_comp (hg.indicator hBmeas),
      ← lintegral_indicator hA]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx,
        Set.indicator_of_mem (show e x ∈ e.symm ⁻¹' A by simpa using hx)]
    · rw [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (show e x ∉ e.symm ⁻¹' A by simpa using hx)]
  have h2 : μ (A ∩ e ⁻¹' Q) = ν (e.symm ⁻¹' A ∩ Q) := by
    have hpre : A ∩ e ⁻¹' Q = e ⁻¹' (e.symm ⁻¹' A ∩ Q) := by rw [Set.preimage_inter, hBA]
    rw [hpre, he.measure_preimage (hBmeas.inter hQ).nullMeasurableSet]
  rw [h1, h2]
  exact hb _ hBmeas hBconv hBsymm
end
end BaysSec_105

section BaysSec_106




 




























 

 public section

open Module NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory

open scoped Pointwise

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

 
noncomputable def reducedBasisBound : ℝ :=
  finrank ℚ K * 2 ^ finrank ℚ K * √|(discr K : ℝ)|

variable {K}

open scoped Classical in

 
theorem norm_mixedEmbedding_eq_house (x : K) : ‖mixedEmbedding K x‖ = house x := by
  classical
  rw [norm_eq_sup'_normAtPlace]
  refine le_antisymm (Finset.sup'_le _ _ fun w _ ↦ ?_) ?_
  · rw [normAtPlace_apply, ← w.norm_embedding_eq]
    exact norm_embedding_le_house x _
  · rw [house, canonicalEmbedding.norm_le_iff]
    intro φ
    rw [← InfinitePlace.apply, ← normAtPlace_apply]
    exact Finset.le_sup' (fun w ↦ normAtPlace w (mixedEmbedding K x)) (Finset.mem_univ _)

variable (K) in
open scoped Classical in

 
theorem exists_basis_house_le :
    ∃ b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K), ∀ r, house (b r : K) ≤ reducedBasisBound K := by
  classical
  set f : 𝓞 K →ₗ[ℤ] mixedSpace K :=
    ((mixedEmbedding K).comp (algebraMap (𝓞 K) K)).toIntAlgHom.toLinearMap with hf
  set L := mixedEmbedding.integerLattice K with hL
  set B : Set (mixedSpace K) := Metric.closedBall 0 1 with hBdef
  set d := finrank ℚ K with hd
  have hE : finrank ℝ (mixedSpace K) = d := mixedEmbedding.finrank K
  have hd0 : 0 < d := finrank_pos
  have hB₀ : Convex ℝ B := convex_closedBall 0 1
  have hB₁ : ∀ x ∈ B, -x ∈ B := fun x hx ↦ by
    rw [hBdef, mem_closedBall_zero_iff, norm_neg] at *
    exact hx
  have hB₂ : (interior B).Nonempty :=
    ⟨0, by rw [hBdef, interior_closedBall _ one_ne_zero]; exact Metric.mem_ball_self one_pos⟩
  have hB₃ : Bornology.IsBounded B := Metric.isBounded_closedBall
  have hB₄ : IsClosed B := Metric.isClosed_closedBall
  have hmem : ∀ {t : ℝ}, 0 < t → ∀ x : K, mixedEmbedding K x ∈ t • B → house x ≤ t := by
    intro t ht x hx
    rw [hBdef, smul_closedBall _ _ zero_le_one, smul_zero, mem_closedBall_zero_iff,
      Real.norm_of_nonneg ht.le, mul_one, norm_mixedEmbedding_eq_house] at hx
    exact hx
  set lam : ℕ → ℝ := ZLattice.successiveMinimum L B with hlam
  
  have hlam0 : 1 ≤ lam 0 := by
    refine ZLattice.le_successiveMinimum (by rw [hE]; exact hd0) hB₀ hB₁ hB₂
      fun t ht v hv hind ↦ ?_
    obtain ⟨hvB, α, hα⟩ := hv 0
    have hα' : mixedEmbedding K (α : K) = v 0 := hα
    have hα0 : (α : K) ≠ 0 := by
      intro h
      rw [h, map_zero] at hα'
      exact hind.ne_zero 0 hα'.symm
    refine (one_le_house_of_isIntegral α.isIntegral_coe hα0).trans (hmem ht _ ?_)
    rw [hα']
    exact hvB
  have hlam1 : ∀ i < d, 1 ≤ lam i := fun i hi ↦ hlam0.trans
    (ZLattice.successiveMinimum_le_of_le (Nat.zero_le i) (by rw [hE]; exact hi) hB₀ hB₁ hB₂)
  
  have hmink := ZLattice.prod_successiveMinimum_mul_measure_le L volume hB₀ hB₁ hB₂ hB₃
  rw [hE] at hmink
  have hvol : 1 ≤ (volume B).toReal := by
    have hsub : convexBodyLT K (fun _ ↦ 1) ⊆ B := by
      rintro ⟨x₁, x₂⟩ ⟨h₁, h₂⟩
      simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_ball, dist_zero_right,
        NNReal.coe_one] at h₁ h₂
      rw [hBdef, mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
      exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun w ↦ (h₁ w).le,
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun w ↦ (h₂ w).le⟩
    have h1 : (1 : ENNReal) ≤ volume B := by
      refine le_trans ?_ (measure_mono hsub)
      rw [convexBodyLT_volume]
      simp only [one_pow, Finset.prod_const_one]
      rw [ENNReal.coe_one, mul_one]
      exact_mod_cast one_le_convexBodyLTFactor K
    have hfin : volume B ≠ ⊤ := hB₃.measure_lt_top.ne
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hfin h1
  have hcov : ZLattice.covolume L volume ≤ √|(discr K : ℝ)| := by
    rw [hL, covolume_integerLattice]
    refine mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
  have hprod1 : 0 ≤ ∏ i ∈ Finset.range d, lam i :=
    Finset.prod_nonneg fun i hi ↦ zero_le_one.trans (hlam1 i (Finset.mem_range.1 hi))
  have hlast : lam (d - 1) ≤ 2 ^ d * √|(discr K : ℝ)| := by
    have hle : lam (d - 1) ≤ ∏ i ∈ Finset.range d, lam i := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.2 (Nat.sub_lt hd0 one_pos))]
      refine le_mul_of_one_le_right (zero_le_one.trans (hlam1 _ (Nat.sub_lt hd0 one_pos))) ?_
      exact Finset.one_le_prod₀ fun i hi ↦
        hlam1 i (Finset.mem_range.1 (Finset.mem_of_mem_erase hi))
    calc lam (d - 1) ≤ ∏ i ∈ Finset.range d, lam i := hle
      _ ≤ (∏ i ∈ Finset.range d, lam i) * (volume B).toReal := le_mul_of_one_le_right hprod1 hvol
      _ ≤ 2 ^ d * ZLattice.covolume L volume := hmink
      _ ≤ 2 ^ d * √|(discr K : ℝ)| := mul_le_mul_of_nonneg_left hcov (by positivity)
  
  obtain ⟨b, hb⟩ := ZLattice.exists_basis_mem_smul_successiveMinimum L hB₀ hB₁ hB₂ hB₃ hB₄
  have hinj : Function.Injective f := fun x y hxy ↦
    RingOfIntegers.coe_injective (mixedEmbedding_injective K hxy)
  set e : 𝓞 K ≃ₗ[ℤ] L := LinearEquiv.ofInjective f hinj with he
  refine ⟨(b.map e.symm).reindex (finCongr hE), fun r ↦ ?_⟩
  set i : Fin (finrank ℝ (mixedSpace K)) := (finCongr hE).symm r with hi
  have hr : ((b.map e.symm).reindex (finCongr hE)) r = e.symm (b i) := by
    rw [Basis.reindex_apply, Basis.map_apply]
  have hfe : mixedEmbedding K (((b.map e.symm).reindex (finCongr hE)) r : K) = (b i : _) := by
    rw [hr]
    exact congrArg Subtype.val (e.apply_symm_apply (b i))
  have hpos : 0 < lam i :=
    ZLattice.successiveMinimum_pos L hB₀ hB₁ hB₂ hB₃ i.isLt
  have hiN : (i : ℕ) < d := by rw [← hE]; exact i.isLt
  have hfac : max 1 ((((i : ℕ) : ℝ) + 1) / 2) ≤ d := by
    have : ((i : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast hiN
    refine max_le (by exact_mod_cast hd0) (by linarith)
  have hlami : lam i ≤ lam (d - 1) :=
    ZLattice.successiveMinimum_le_of_le (by omega) (by rw [hE]; omega) hB₀ hB₁ hB₂
  refine (hmem (by positivity) _ (hfe ▸ hb i)).trans ?_
  calc max 1 ((((i : ℕ) : ℝ) + 1) / 2) * lam i ≤ d * lam (d - 1) :=
        mul_le_mul hfac hlami hpos.le (by positivity)
    _ ≤ d * (2 ^ d * √|(discr K : ℝ)|) := mul_le_mul_of_nonneg_left hlast (by positivity)
    _ = reducedBasisBound K := by rw [reducedBasisBound]; ring

end NumberField
end
end BaysSec_106

section BaysSec_107




 












































 

 public section

open Height

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {A : Type*} [Fintype A]


 
theorem exists_isHeightIndependent_forall_le_rpow (f : A → K → ℝ) {X : Set K} (hX : X.Infinite)
    (hpos : ∀ a, ∀ β ∈ X, 0 < f a β) (hle : ∀ a, ∀ β ∈ X, f a β ≤ 1)
    {κ : ℝ} (hκ : 0 < κ)
    (happrox : ∀ β ∈ X, (∏ a, f a β) ≤ mulHeight₁ β ^ (-κ))
    (hheight : ∀ β ∈ X, 1 < mulHeight₁ β)
    {N : ℕ} (hN : 0 < N) (L M : ℝ) :
    ∃ lam : A → ℝ, (∀ a, 0 ≤ lam a) ∧ 1 - (Fintype.card A : ℝ) / N ≤ ∑ a, lam a ∧
      ∃ β : ℕ → K, (∀ j, β j ∈ X) ∧ IsHeightIndependent L M β ∧
        ∀ j a, f a (β j) ≤ mulHeight₁ (β j) ^ (-κ * lam a) := by
  
  have hprod : ∀ β ∈ X, (∏ a, f a β) < 1 := fun β hβ ↦
    lt_of_le_of_lt (happrox β hβ) (Real.rpow_lt_one_of_one_lt_of_neg (hheight β hβ) (by linarith))
  set φ : A → K → ℝ := fun a β ↦ Real.logProfile (fun b ↦ f b β) a with hφdef
  have hφ0 : ∀ a, ∀ β ∈ X, 0 ≤ φ a β := fun a β hβ ↦
    Real.logProfile_nonneg (fun b ↦ hpos b β hβ) (fun b ↦ hle b β hβ) (hprod β hβ) a
  have hφsum : ∀ β ∈ X, ∑ a, φ a β = 1 := fun β hβ ↦
    Real.sum_logProfile (fun b ↦ hpos b β hβ) (hprod β hβ)
  obtain ⟨c, _, β, hβX, hβc, hβind⟩ :=
    exists_cellIndex_eq_and_isHeightIndependent φ hX hφ0
      (fun β hβ ↦ le_of_eq (hφsum β hβ)) N L M
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun a ↦ (c a : ℝ) / N, fun a ↦ by positivity, ?_, β, hβX, hβind, fun j a ↦ ?_⟩
  · have h610 := Real.one_sub_card_div_lt_sum_cellIndex_div (y := fun a ↦ φ a (β 0)) hN
      (hφsum (β 0) (hβX 0))
    rw [hβc 0] at h610
    exact h610.le
  · have hβj := hβX j
    have hpos' : ∀ b, 0 < f b (β j) := fun b ↦ hpos b (β j) hβj
    have hprod0 : (0 : ℝ) < ∏ b, f b (β j) := Finset.prod_pos fun b _ ↦ hpos' b
    have hcell := Real.le_rpow_cellIndex_div (f := fun b ↦ f b (β j)) hN hpos'
      (fun b ↦ hle b (β j) hβj) (hprod (β j) hβj) a
    rw [show Real.logProfile (fun b ↦ f b (β j)) = fun a ↦ φ a (β j) from rfl, hβc j] at hcell
    refine le_trans hcell ?_
    calc (∏ b, f b (β j)) ^ ((c a : ℝ) / N)
        ≤ (mulHeight₁ (β j) ^ (-κ)) ^ ((c a : ℝ) / N) :=
          Real.rpow_le_rpow hprod0.le (happrox (β j) hβj) (by positivity)
      _ = mulHeight₁ (β j) ^ (-κ * ((c a : ℝ) / N)) := by
          rw [← Real.rpow_mul (le_of_lt (lt_trans zero_lt_one (hheight (β j) hβj)))]

end NumberField

end
end BaysSec_107

section BaysSec_108




 







































































 

 public section

noncomputable section

open scoped ENNReal

namespace MvPolynomial

variable {σ R : Type*} [CommRing R]

 

 
def taylorAt (α : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun j ↦ X j + C (α j)

@[simp]
theorem taylorAt_X (α : σ → R) (j : σ) : taylorAt α (X j) = X j + C (α j) :=
  aeval_X _ _

theorem taylorAt_C (α : σ → R) (a : R) : taylorAt α (C a) = C a :=
  aeval_C _ _

 
theorem taylorAt_comp (α β : σ → R) : (taylorAt α).comp (taylorAt β) = taylorAt (α + β) := by
  refine MvPolynomial.algHom_ext fun j ↦ ?_
  rw [AlgHom.comp_apply, taylorAt_X, map_add, taylorAt_X, taylorAt_C, taylorAt_X, add_assoc,
    ← C_add]
  rfl

theorem taylorAt_taylorAt (α β : σ → R) (P : MvPolynomial σ R) :
    taylorAt α (taylorAt β P) = taylorAt (α + β) P :=
  AlgHom.congr_fun (taylorAt_comp α β) P

@[simp]
theorem taylorAt_zero (P : MvPolynomial σ R) : taylorAt (0 : σ → R) P = P := by
  have h : taylorAt (0 : σ → R) = AlgHom.id R (MvPolynomial σ R) :=
    MvPolynomial.algHom_ext fun j ↦ by simp
  rw [h, AlgHom.id_apply]


 
theorem taylorAt_eq_zero_iff {α : σ → R} {P : MvPolynomial σ R} :
    taylorAt α P = 0 ↔ P = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have h2 := congrArg (taylorAt (-α)) h
  rwa [map_zero, taylorAt_taylorAt, neg_add_cancel, taylorAt_zero] at h2


 
theorem map_eval_aeval (α : σ → R) (P : MvPolynomial σ R) :
    map (eval α) (aeval (fun j ↦ C (X j) + X j) P : MvPolynomial σ (MvPolynomial σ R))
      = taylorAt α P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      rw [aeval_C, show algebraMap R (MvPolynomial σ (MvPolynomial σ R)) a = C (C a) from rfl,
        map_C, eval_C, taylorAt_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp =>
      simp only [map_mul, aeval_X, taylorAt_X, map_add, map_C, eval_X, map_X, hp]
      ring


 
theorem coeff_taylorAt (α : σ → R) (P : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (taylorAt α P).coeff μ = eval α (hasseDeriv μ P) := by
  rw [← map_eval_aeval, coeff_map, coeff_taylor]

 
theorem map_taylorAt {S : Type*} [CommRing S] (f : R →+* S) (α : σ → R) (P : MvPolynomial σ R) :
    map f (taylorAt α P) = taylorAt (fun j ↦ f (α j)) (map f P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [taylorAt_C, map_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, taylorAt_X, map_add, map_X, map_C, hp]

 

variable (d : σ → ℝ)




 
def index (d : σ → ℝ) (α : σ → R) (P : MvPolynomial σ R) : ℝ≥0∞ :=
  ⨅ (μ : σ →₀ ℕ) (_ : eval α (hasseDeriv μ P) ≠ 0), ENNReal.ofReal (μ.sum fun j k ↦ k / d j)

 
theorem index_le {α : σ → R} {P : MvPolynomial σ R} {μ : σ →₀ ℕ}
    (h : eval α (hasseDeriv μ P) ≠ 0) :
    index d α P ≤ ENNReal.ofReal (μ.sum fun j k ↦ k / d j) :=
  iInf_le_of_le μ (iInf_le _ h)


 
theorem le_index {α : σ → R} {P : MvPolynomial σ R} {c : ℝ≥0∞}
    (h : ∀ μ : σ →₀ ℕ, eval α (hasseDeriv μ P) ≠ 0 →
      c ≤ ENNReal.ofReal (μ.sum fun j k ↦ k / d j)) : c ≤ index d α P :=
  le_iInf fun μ ↦ le_iInf fun hμ ↦ h μ hμ

@[simp]
theorem index_zero (α : σ → R) : index d α (0 : MvPolynomial σ R) = ⊤ := by
  simp [index]

end MvPolynomial

namespace Finsupp


 
theorem weight_ofReal_inv {σ : Type*} (d : σ → ℝ) (hd : ∀ j, 0 ≤ d j) (μ : σ →₀ ℕ) :
    Finsupp.weight (fun j ↦ ENNReal.ofReal (d j)⁻¹) μ
      = ENNReal.ofReal (μ.sum fun j k ↦ k / d j) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    ENNReal.ofReal_sum_of_nonneg fun j _ ↦ div_nonneg (Nat.cast_nonneg _) (hd j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    div_eq_mul_inv]

end Finsupp

namespace MvPolynomial

variable {σ R : Type*} [CommRing R] (d : σ → ℝ)


 
theorem index_eq_weightedOrder (hd : ∀ j, 0 ≤ d j) (α : σ → R) (P : MvPolynomial σ R) :
    index d α P = weightedOrder (fun j ↦ ENNReal.ofReal (d j)⁻¹) (taylorAt α P) := by
  refine le_antisymm (le_weightedOrder fun μ hμ ↦ ?_) (le_index d fun μ hμ ↦ ?_)
  · rw [Finsupp.weight_ofReal_inv d hd]
    exact index_le d (by rwa [coeff_taylorAt] at hμ)
  · rw [← Finsupp.weight_ofReal_inv d hd]
    exact weightedOrder_le_of_coeff_ne_zero (by rwa [coeff_taylorAt])

 
theorem index_eq_top_iff (hd : ∀ j, 0 ≤ d j) (α : σ → R) (P : MvPolynomial σ R) :
    index d α P = ⊤ ↔ P = 0 := by
  rw [index_eq_weightedOrder d hd, weightedOrder_eq_top_iff fun _ ↦ ENNReal.ofReal_ne_top,
    taylorAt_eq_zero_iff]

 
theorem le_index_add (hd : ∀ j, 0 ≤ d j) (α : σ → R) (P Q : MvPolynomial σ R) :
    min (index d α P) (index d α Q) ≤ index d α (P + Q) := by
  rw [index_eq_weightedOrder d hd, index_eq_weightedOrder d hd, index_eq_weightedOrder d hd,
    map_add]
  exact le_weightedOrder_add _ _ _



 
theorem index_mul [NoZeroDivisors R] (hd : ∀ j, 0 ≤ d j) (α : σ → R) (P Q : MvPolynomial σ R) :
    index d α (P * Q) = index d α P + index d α Q := by
  rw [index_eq_weightedOrder d hd, index_eq_weightedOrder d hd, index_eq_weightedOrder d hd,
    map_mul, weightedOrder_mul fun _ ↦ ENNReal.ofReal_ne_top]

 
theorem index_pow [NoZeroDivisors R] [Nontrivial R] (hd : ∀ j, 0 ≤ d j) (α : σ → R)
    (P : MvPolynomial σ R) (k : ℕ) :
    index d α (P ^ k) = k * index d α P := by
  rw [index_eq_weightedOrder d hd, index_eq_weightedOrder d hd, map_pow,
    weightedOrder_pow (fun _ ↦ ENNReal.ofReal_ne_top)]


 
theorem index_le_hasseDeriv_add (hd : ∀ j, 0 ≤ d j) (α : σ → R) (P : MvPolynomial σ R)
    (μ : σ →₀ ℕ) :
    index d α P
      ≤ index d α (hasseDeriv μ P) + ENNReal.ofReal (μ.sum fun j k ↦ k / d j) := by
  rw [index_eq_weightedOrder d hd, index_eq_weightedOrder d hd, ← Finsupp.weight_ofReal_inv d hd]
  refine le_weightedOrder_add_const fun ν hν ↦ ?_
  rw [coeff_taylorAt, hasseDeriv_comp, map_nsmul] at hν
  have hne : eval α (hasseDeriv (ν + μ) P) ≠ 0 := fun h ↦ hν (by rw [h, smul_zero])
  calc weightedOrder (fun j ↦ ENNReal.ofReal (d j)⁻¹) (taylorAt α P)
      ≤ Finsupp.weight (fun j ↦ ENNReal.ofReal (d j)⁻¹) (ν + μ) :=
        weightedOrder_le_of_coeff_ne_zero (by rw [coeff_taylorAt]; exact hne)
    _ = _ := map_add _ _ _

 
theorem index_map {S : Type*} [CommRing S] {f : R →+* S} (hf : Function.Injective f)
    (hd : ∀ j, 0 ≤ d j) (α : σ → R) (P : MvPolynomial σ R) :
    index d (fun j ↦ f (α j)) (map f P) = index d α P := by
  rw [index_eq_weightedOrder d hd, index_eq_weightedOrder d hd, ← map_taylorAt,
    weightedOrder_map hf]

 
theorem index_taylorAt (hd : ∀ j, 0 ≤ d j) (α : σ → R) (P : MvPolynomial σ R) :
    index d 0 (taylorAt α P) = index d α P := by
  rw [index_eq_weightedOrder d hd, index_eq_weightedOrder d hd, taylorAt_zero]

 
theorem index_const_mul_weights {c : ℝ} (hc : 0 < c) (hd : ∀ j, 0 ≤ d j) (α : σ → R)
    (P : MvPolynomial σ R) :
    index (fun j ↦ c * d j) α P = ENNReal.ofReal c⁻¹ * index d α P := by
  have hcd : ∀ j, 0 ≤ c * d j := fun j ↦ mul_nonneg hc.le (hd j)
  have hw : (fun j ↦ ENNReal.ofReal (c * d j)⁻¹)
      = fun j ↦ ENNReal.ofReal c⁻¹ * ENNReal.ofReal (d j)⁻¹ := by
    funext j
    rw [mul_inv, ENNReal.ofReal_mul (by positivity)]
  rw [index_eq_weightedOrder _ hcd, index_eq_weightedOrder d hd, hw,
    weightedOrder_const_mul (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc)).ne' _ _]

 

 
theorem eval_eq_polynomial_eval [Unique σ] (a : R) (P : MvPolynomial σ R) :
    eval (fun _ ↦ a) P = Polynomial.eval a (uniqueAlgEquiv R σ P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]



 
theorem index_of_unique [Unique σ] (a : R) {P : MvPolynomial σ R} (hP : P ≠ 0) :
    index (fun _ ↦ 1) (fun _ ↦ a) P
      = ((uniqueAlgEquiv R σ P).rootMultiplicity a : ℝ≥0∞) := by
  set p : Polynomial R := uniqueAlgEquiv R σ P with hpdef
  have hp0 : p ≠ 0 := fun h ↦ hP ((uniqueAlgEquiv R σ).injective (by rw [← hpdef, h, map_zero]))
  have htp : Polynomial.taylor a p ≠ 0 := fun h ↦ hp0 (Polynomial.taylor_injective a
    (by rw [h, map_zero]))
  set m : ℕ := (Polynomial.taylor a p).natTrailingDegree with hmdef
  have hroot : p.rootMultiplicity a = m := by
    rw [hmdef, Polynomial.taylor_apply, Polynomial.rootMultiplicity_eq_natTrailingDegree]
  have hkey : ∀ k : ℕ, eval (fun _ ↦ a) (hasseDeriv (Finsupp.single default k) P)
      = (Polynomial.taylor a p).coeff k := by
    intro k
    rw [eval_eq_polynomial_eval, uniqueAlgEquiv_hasseDeriv, Polynomial.taylor_coeff, ← hpdef]
  have hweight : ∀ k : ℕ,
      ((Finsupp.single (default : σ) k).sum fun _ e ↦ (e : ℝ) / 1) = (k : ℝ) := by
    intro k
    rw [Finsupp.sum_single_index (by norm_num), div_one]
  rw [hroot]
  refine le_antisymm ?_ (le_index _ fun μ hμ ↦ ?_)
  · have hne : eval (fun _ ↦ a) (hasseDeriv (Finsupp.single (default : σ) m) P) ≠ 0 := by
      rw [hkey m, hmdef]
      exact Polynomial.trailingCoeff_ne_zero.mpr htp
    have := index_le (fun _ ↦ (1 : ℝ)) hne
    rwa [hweight m, ENNReal.ofReal_natCast] at this
  · obtain ⟨k, rfl⟩ : ∃ k, μ = Finsupp.single (default : σ) k :=
      ⟨μ default, Finsupp.unique_single μ⟩
    rw [hweight k, ENNReal.ofReal_natCast, Nat.cast_le]
    rw [hkey k] at hμ
    exact Polynomial.natTrailingDegree_le_of_ne_zero hμ

 



 
example {d : Fin 2 → ℝ} (hd : ∀ j, 0 < d j) (a : ℚ) (k : ℕ) :
    index d (fun _ ↦ a) ((X 0 - X 1 : MvPolynomial (Fin 2) ℚ) ^ k)
      = ENNReal.ofReal (k / max (d 0) (d 1)) := by
  classical
  have hd0 : ∀ j, 0 ≤ d j := fun j ↦ (hd j).le
  have hX : taylorAt (fun _ ↦ a) (X 0 - X 1 : MvPolynomial (Fin 2) ℚ) = X 0 - X 1 := by
    rw [map_sub, taylorAt_X, taylorAt_X]
    ring
  have hne : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
    simpa using congrArg (fun f ↦ f 0) h
  have hc : ∀ μ : Fin 2 →₀ ℕ, (X 0 - X 1 : MvPolynomial (Fin 2) ℚ).coeff μ
      = (if Finsupp.single 0 1 = μ then (1 : ℚ) else 0)
        - if Finsupp.single 1 1 = μ then (1 : ℚ) else 0 := fun μ ↦ by
    rw [show (X 0 - X 1 : MvPolynomial (Fin 2) ℚ).coeff μ
        = (X 0 : MvPolynomial (Fin 2) ℚ).coeff μ - (X 1 : MvPolynomial (Fin 2) ℚ).coeff μ from
      by simp, coeff_X, coeff_X]
  have hbase : index d (fun _ ↦ a) (X 0 - X 1 : MvPolynomial (Fin 2) ℚ)
      = ENNReal.ofReal (max (d 0) (d 1))⁻¹ := by
    have hmin : ENNReal.ofReal (max (d 0) (d 1))⁻¹
        = min (ENNReal.ofReal (d 0)⁻¹) (ENNReal.ofReal (d 1)⁻¹) := by
      rcases le_total (d 0) (d 1) with h | h
      · rw [max_eq_right h, min_eq_right (ENNReal.ofReal_le_ofReal (inv_anti₀ (hd 0) h))]
      · rw [max_eq_left h, min_eq_left (ENNReal.ofReal_le_ofReal (inv_anti₀ (hd 1) h))]
    rw [index_eq_weightedOrder d hd0, hX, hmin]
    refine le_antisymm (le_min ?_ ?_) (le_weightedOrder fun μ hμ ↦ ?_)
    · have h := weightedOrder_le_of_coeff_ne_zero
        (w := fun j ↦ ENNReal.ofReal (d j)⁻¹) (P := (X 0 - X 1 : MvPolynomial (Fin 2) ℚ))
        (μ := Finsupp.single 0 1) (by rw [hc]; simp [hne.symm])
      rwa [Finsupp.weight_single, one_smul] at h
    · have h := weightedOrder_le_of_coeff_ne_zero
        (w := fun j ↦ ENNReal.ofReal (d j)⁻¹) (P := (X 0 - X 1 : MvPolynomial (Fin 2) ℚ))
        (μ := Finsupp.single 1 1) (by rw [hc]; simp [hne])
      rwa [Finsupp.weight_single, one_smul] at h
    · by_cases h0 : Finsupp.single (0 : Fin 2) 1 = μ
      · rw [← h0, Finsupp.weight_single, one_smul]
        exact min_le_left _ _
      by_cases h1 : Finsupp.single (1 : Fin 2) 1 = μ
      · rw [← h1, Finsupp.weight_single, one_smul]
        exact min_le_right _ _
      · exact absurd (by rw [hc]; simp [h0, h1]) hμ
  rw [index_pow d hd0, hbase, ← ENNReal.ofReal_natCast k,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), div_eq_mul_inv]

 
example [IsDomain R] (hd : ∀ j, 0 ≤ d j) (α : σ → R) (P Q : MvPolynomial σ R) :
    index d α (P * Q) = index d α P + index d α Q ∧
      min (index d α P) (index d α Q) ≤ index d α (P + Q) ∧
      (index d α P = ⊤ ↔ P = 0) :=
  ⟨index_mul d hd α P Q, le_index_add d hd α P Q, index_eq_top_iff d hd α P⟩

 
example [Unique σ] (a : R) {P : MvPolynomial σ R} (hP : P ≠ 0) :
    index (fun _ ↦ 1) (fun _ ↦ a) P = ((uniqueAlgEquiv R σ P).rootMultiplicity a : ℝ≥0∞) :=
  index_of_unique a hP



 
example : index (fun _ ↦ (1 : ℝ)) (0 : Unit → ZMod 2) (X () ^ 2 : MvPolynomial Unit (ZMod 2))
      = 2 ∧ pderiv () (X () ^ 2 : MvPolynomial Unit (ZMod 2)) = 0 := by
  constructor
  · rw [index_eq_weightedOrder _ (fun _ ↦ zero_le_one), taylorAt_zero, X_pow_eq_monomial,
      weightedOrder_monomial (one_ne_zero (α := ZMod 2)), Finsupp.weight_single, inv_one]
    simp
  · have h2 : (X () + X () : MvPolynomial Unit (ZMod 2)) = 0 := by
      calc (X () + X () : MvPolynomial Unit (ZMod 2))
          = C (1 + 1) * X () := by rw [C_add, add_mul, C_1, one_mul]
        _ = 0 := by rw [show (1 + 1 : ZMod 2) = 0 from by decide, C_0, zero_mul]
    rw [pow_two, pderiv_mul, pderiv_X_self, one_mul, mul_one, h2]


 
example : index (fun _ ↦ (1 : ℝ)) (0 : Unit → ZMod 4)
      ((C 2 * X () : MvPolynomial Unit (ZMod 4)) * (C 2 * X ())) = ⊤ ∧
    index (fun _ ↦ (1 : ℝ)) (0 : Unit → ZMod 4) (C 2 * X () : MvPolynomial Unit (ZMod 4))
      + index (fun _ ↦ (1 : ℝ)) (0 : Unit → ZMod 4)
        (C 2 * X () : MvPolynomial Unit (ZMod 4)) = 2 := by
  have h2 : (2 : ZMod 4) ≠ 0 := by decide
  have hone : index (fun _ ↦ (1 : ℝ)) (0 : Unit → ZMod 4)
      (C 2 * X () : MvPolynomial Unit (ZMod 4)) = 1 := by
    rw [index_eq_weightedOrder _ (fun _ ↦ zero_le_one), taylorAt_zero, C_mul_X_eq_monomial,
      weightedOrder_monomial h2, Finsupp.weight_single, inv_one]
    simp
  refine ⟨(index_eq_top_iff _ (fun _ ↦ zero_le_one) _ _).mpr ?_, by rw [hone]; norm_num⟩
  rw [C_mul_X_eq_monomial, monomial_mul_monomial, show (2 : ZMod 4) * 2 = 0 from by decide,
    monomial_zero]

end MvPolynomial

end

end
end BaysSec_108
