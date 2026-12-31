import Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.BlockSpin5b

/-
Global spin saturation, local block-spin concentration around eta = 2m,
and the cycle-collision variance bound (Z9).
Adapted from EDGE-Public (quantum-ferromagnets-cycles-diffusion V01, commit
966754083afb10833d85582cd4d2590ecd8db476).
-/

noncomputable section
namespace FerroODCM

open Equiv Equiv.Perm Finset Function Matrix Filter Topology
open scoped Classical BigOperators Matrix

section BlockConc

lemma trace_rho_mul_gram_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    (ρ : Matrix m m ℝ) (hρ : ρ.IsHermitian) (hnn : ∀ i, 0 ≤ hρ.eigenvalues i)
    (A : Matrix m m ℝ) :
    0 ≤ (ρ * (Aᵀ * A)).trace := by
  have hpsd := matFun_posSemidef ρ hρ (f := id) hnn
  rw [matFun_id] at hpsd
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (ρ * Aᵀ) A, ← Matrix.mul_assoc]
  refine Finset.sum_nonneg fun w _ => ?_
  let e : m → ℝ := Pi.single w 1
  have hdiag : (A * ρ * Aᵀ).diag w = dotProduct e ((A * ρ * Aᵀ).mulVec e) := by
    simp [e, dotProduct, Matrix.mulVec, Pi.single_apply, Matrix.diag_apply]
  rw [hdiag, Matrix.mul_assoc A, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have hvt : e ᵥ* A = Aᵀ.mulVec e := by
    funext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
  rw [hvt, ← Matrix.mulVec_mulVec]
  simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg (Aᵀ.mulVec e)

lemma qCauchySchwarz {m : Type*} [Fintype m] [DecidableEq m]
    (ρ : Matrix m m ℝ) (hρ : ρ.IsHermitian) (hnn : ∀ i, 0 ≤ hρ.eigenvalues i)
    (A B : Matrix m m ℝ) :
    (ρ * (Aᵀ * B)).trace ^ 2 ≤ (ρ * (Aᵀ * A)).trace * (ρ * (Bᵀ * B)).trace := by
  have hρT : ρᵀ = ρ := by simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hρ
  have hsym : (ρ * (Bᵀ * A)).trace = (ρ * (Aᵀ * B)).trace := by
    have ht := Matrix.trace_transpose (ρ * (Bᵀ * A))
    rw [transpose_mul, transpose_mul, transpose_transpose, hρT, Matrix.trace_mul_cycle,
      Matrix.mul_assoc] at ht
    simpa [Matrix.mul_assoc] using ht.symm
  set a := (ρ * (Aᵀ * A)).trace
  set b := (ρ * (Aᵀ * B)).trace
  set c := (ρ * (Bᵀ * B)).trace
  have ha : 0 ≤ a := trace_rho_mul_gram_nonneg ρ hρ hnn A
  have hc : 0 ≤ c := trace_rho_mul_gram_nonneg ρ hρ hnn B
  have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 - 2 * b * t + c := by
    intro t
    have h0 := trace_rho_mul_gram_nonneg ρ hρ hnn (t • A - B)
    have hexp : (t • A - B)ᵀ * (t • A - B) =
        (t ^ 2) • (Aᵀ * A) - t • (Aᵀ * B) - t • (Bᵀ * A) + Bᵀ * B := by
      simp only [transpose_sub, transpose_smul, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, sq]
      module
    rw [hexp, mul_add, mul_sub, mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hsym] at h0
    dsimp only [a, b, c]; linarith
  by_cases ha0 : a = 0
  · rw [ha0, zero_mul]
    have : ∀ t : ℝ, 0 ≤ -2 * b * t + c := fun t => by simpa [ha0] using hquad t
    by_cases hb0 : b = 0
    · simp [hb0]
    · have := this ((c + 1) / (2 * b))
      have hcalc : -2 * b * ((c + 1) / (2 * b)) + c = -1 := by field_simp; ring
      linarith
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have := hquad (b / a)
    have hcalc : a * (a * (b / a) ^ 2 - 2 * b * (b / a) + c) = a * c - b ^ 2 := by
      field_simp; ring
    nlinarith

def magOn {X : Type*} [Fintype X] [DecidableEq X] (S : Finset X) :
    Matrix (X → Bool) (X → Bool) ℝ :=
  Matrix.diagonal (fun w => ∑ x ∈ S, if w x then (1 / 2 : ℝ) else -1 / 2)

def LpOn {X : Type*} [Fintype X] [DecidableEq X] (S : Finset X) :
    Matrix (X → Bool) (X → Bool) ℝ :=
  fun w v => ∑ x ∈ S, if v x = false ∧ w = spinFlip v x then (1 : ℝ) else 0

def LmOn {X : Type*} [Fintype X] [DecidableEq X] (S : Finset X) :
    Matrix (X → Bool) (X → Bool) ℝ :=
  (LpOn S)ᵀ

def LsqOn {X : Type*} [Fintype X] [DecidableEq X] (S : Finset X) :
    Matrix (X → Bool) (X → Bool) ℝ :=
  magOn S * magOn S + (1 / 2 : ℝ) • (LpOn S * LmOn S + LmOn S * LpOn S)

lemma magOn_univ {X : Type*} [Fintype X] [DecidableEq X] :
    magOn (univ : Finset X) = magMat := rfl

lemma LpOn_univ {X : Type*} [Fintype X] [DecidableEq X] :
    LpOn (univ : Finset X) = Lp X := rfl

lemma LmOn_univ {X : Type*} [Fintype X] [DecidableEq X] :
    LmOn (univ : Finset X) = Lm X := rfl

lemma LsqOn_univ {X : Type*} [Fintype X] [DecidableEq X] :
    LsqOn (univ : Finset X) = Lsq X := by
  unfold LsqOn
  rw [magOn_univ, LpOn_univ, LmOn_univ]
  have h1 := Lsq_eq_alt (B := X)
  have h2 := Lp_Lm_comm (B := X)
  ext w v
  have e1 := congrFun (congrFun h1 w) v
  have e2 := congrFun (congrFun h2 w) v
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2 ⊢
  linarith

lemma magOn_union {X : Type*} [Fintype X] [DecidableEq X] {U V : Finset X} (h : Disjoint U V) :
    magOn (U ∪ V) = magOn U + magOn V := by
  ext w v; simp only [magOn, Matrix.add_apply, Matrix.diagonal_apply]
  split_ifs with hw
  · rw [Finset.sum_union h]
  · simp

lemma LpOn_union {X : Type*} [Fintype X] [DecidableEq X] {U V : Finset X} (h : Disjoint U V) :
    LpOn (U ∪ V) = LpOn U + LpOn V := by
  ext w v; simp only [LpOn, Matrix.add_apply, Finset.sum_union h]

lemma LmOn_union {X : Type*} [Fintype X] [DecidableEq X] {U V : Finset X} (h : Disjoint U V) :
    LmOn (U ∪ V) = LmOn U + LmOn V := by
  simp only [LmOn, LpOn_union h, transpose_add]

lemma magOn_symm {X : Type*} [Fintype X] [DecidableEq X] (S : Finset X) :
    (magOn S)ᵀ = magOn S := Matrix.diagonal_transpose _

lemma LsqOn_trace_nonneg {X : Type*} [Fintype X] [DecidableEq X]
    (ρ : Matrix (X → Bool) (X → Bool) ℝ) (hρ : ρ.IsHermitian) (hnn : ∀ i, 0 ≤ hρ.eigenvalues i)
    (S : Finset X) :
    0 ≤ (ρ * LsqOn S).trace := by
  unfold LsqOn
  rw [mul_add, Matrix.mul_smul, mul_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_add,
    smul_eq_mul]
  have h1 : 0 ≤ (ρ * (magOn S * magOn S)).trace := by
    rw [show magOn S * magOn S = (magOn S)ᵀ * magOn S by rw [magOn_symm]]
    exact trace_rho_mul_gram_nonneg ρ hρ hnn (magOn S)
  have h2 : 0 ≤ (ρ * (LpOn S * LmOn S)).trace := by
    rw [show LpOn S * LmOn S = (LmOn S)ᵀ * LmOn S by simp [LmOn]]
    exact trace_rho_mul_gram_nonneg ρ hρ hnn (LmOn S)
  have h3 : 0 ≤ (ρ * (LmOn S * LpOn S)).trace := by
    rw [show LmOn S * LpOn S = (LpOn S)ᵀ * LpOn S by rfl]
    exact trace_rho_mul_gram_nonneg ρ hρ hnn (LpOn S)
  linarith

lemma sqrt_LsqOn_union_le {X : Type*} [Fintype X] [DecidableEq X]
    (ρ : Matrix (X → Bool) (X → Bool) ℝ) (hρ : ρ.IsHermitian) (hnn : ∀ i, 0 ≤ hρ.eigenvalues i)
    {U V : Finset X} (hdisj : Disjoint U V) :
    Real.sqrt (ρ * LsqOn (U ∪ V)).trace ≤
    Real.sqrt (ρ * LsqOn U).trace + Real.sqrt (ρ * LsqOn V).trace := by
  have hρT : ρᵀ = ρ := by simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hρ
  have hsym : ∀ A B : Matrix (X → Bool) (X → Bool) ℝ,
      (ρ * (Bᵀ * A)).trace = (ρ * (Aᵀ * B)).trace := fun A B => by
    have ht := Matrix.trace_transpose (ρ * (Bᵀ * A))
    rw [transpose_mul, transpose_mul, transpose_transpose, hρT, Matrix.trace_mul_cycle,
      Matrix.mul_assoc] at ht
    simpa [Matrix.mul_assoc] using ht.symm
  have hexp : (ρ * LsqOn (U ∪ V)).trace = (ρ * LsqOn U).trace + (ρ * LsqOn V).trace +
      2 * ((ρ * (magOn U * magOn V)).trace +
        (1 / 2 : ℝ) * ((ρ * (LpOn U * LmOn V)).trace + (ρ * (LmOn U * LpOn V)).trace)) := by
    unfold LsqOn
    rw [magOn_union hdisj, LpOn_union hdisj, LmOn_union hdisj]
    have e1 : (ρ * (magOn V * magOn U)).trace = (ρ * (magOn U * magOn V)).trace := by
      have := hsym (magOn U) (magOn V); simpa [magOn_symm] using this
    have e2 : (ρ * (LpOn V * LmOn U)).trace = (ρ * (LpOn U * LmOn V)).trace := by
      have ht := Matrix.trace_transpose (ρ * (LpOn V * LmOn U))
      rw [transpose_mul, transpose_mul, hρT, show (LpOn V)ᵀ = LmOn V from rfl,
        show (LmOn U)ᵀ = LpOn U from transpose_transpose _, Matrix.trace_mul_cycle,
        Matrix.mul_assoc] at ht
      simpa [Matrix.mul_assoc] using ht.symm
    have e3 : (ρ * (LmOn V * LpOn U)).trace = (ρ * (LmOn U * LpOn V)).trace := by
      have ht := Matrix.trace_transpose (ρ * (LmOn V * LpOn U))
      rw [transpose_mul, transpose_mul, hρT, show (LmOn V)ᵀ = LpOn V from transpose_transpose _,
        show (LpOn U)ᵀ = LmOn U from rfl, Matrix.trace_mul_cycle,
        Matrix.mul_assoc] at ht
      simpa [Matrix.mul_assoc] using ht.symm
    simp only [add_mul, mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      e1, e2, e3]
    ring
  set a1 := (ρ * (magOn U * magOn U)).trace
  set a2 := (ρ * (LpOn U * LmOn U)).trace
  set a3 := (ρ * (LmOn U * LpOn U)).trace
  set b1 := (ρ * (magOn V * magOn V)).trace
  set b2 := (ρ * (LpOn V * LmOn V)).trace
  set b3 := (ρ * (LmOn V * LpOn V)).trace
  have ha1 : 0 ≤ a1 := by
    rw [show a1 = (ρ * ((magOn U)ᵀ * magOn U)).trace by rw [magOn_symm]]
    exact trace_rho_mul_gram_nonneg ρ hρ hnn _
  have ha2 : 0 ≤ a2 := by
    rw [show a2 = (ρ * ((LmOn U)ᵀ * LmOn U)).trace by dsimp only [a2]; rw [LmOn, transpose_transpose]]
    exact trace_rho_mul_gram_nonneg ρ hρ hnn _
  have ha3 : 0 ≤ a3 := trace_rho_mul_gram_nonneg ρ hρ hnn _
  have hb1 : 0 ≤ b1 := by
    rw [show b1 = (ρ * ((magOn V)ᵀ * magOn V)).trace by rw [magOn_symm]]
    exact trace_rho_mul_gram_nonneg ρ hρ hnn _
  have hb2 : 0 ≤ b2 := by
    rw [show b2 = (ρ * ((LmOn V)ᵀ * LmOn V)).trace by dsimp only [b2]; rw [LmOn, transpose_transpose]]
    exact trace_rho_mul_gram_nonneg ρ hρ hnn _
  have hb3 : 0 ≤ b3 := trace_rho_mul_gram_nonneg ρ hρ hnn _
  have hc1 : (ρ * (magOn U * magOn V)).trace ≤ Real.sqrt a1 * Real.sqrt b1 := by
    have h := qCauchySchwarz ρ hρ hnn (magOn U) (magOn V)
    rw [magOn_symm, magOn_symm] at h
    exact le_of_sq_le_sq
      (h.trans_eq (by rw [mul_pow, Real.sq_sqrt ha1, Real.sq_sqrt hb1]))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hc2 : (ρ * (LpOn U * LmOn V)).trace ≤ Real.sqrt a2 * Real.sqrt b2 := by
    have h := qCauchySchwarz ρ hρ hnn (LmOn U) (LmOn V)
    have h0 : (ρ * ((LmOn U)ᵀ * LmOn V)).trace = (ρ * (LpOn U * LmOn V)).trace := by
      rw [LmOn, transpose_transpose]
    have h1 : (ρ * ((LmOn U)ᵀ * LmOn U)).trace = a2 := by
      dsimp only [a2]; rw [LmOn, transpose_transpose]
    have h2 : (ρ * ((LmOn V)ᵀ * LmOn V)).trace = b2 := by
      dsimp only [b2]; rw [LmOn, transpose_transpose]
    have hsq : ((ρ * (LpOn U * LmOn V)).trace) ^ 2 ≤ a2 * b2 := by
      rw [← h0, ← h1, ← h2]
      exact h
    exact le_of_sq_le_sq
      (hsq.trans_eq (by rw [mul_pow, Real.sq_sqrt ha2, Real.sq_sqrt hb2]))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hc3 : (ρ * (LmOn U * LpOn V)).trace ≤ Real.sqrt a3 * Real.sqrt b3 := by
    have h : ((ρ * (LmOn U * LpOn V)).trace) ^ 2 ≤ a3 * b3 :=
      qCauchySchwarz ρ hρ hnn (LpOn U) (LpOn V)
    exact le_of_sq_le_sq
      (h.trans_eq (by rw [mul_pow, Real.sq_sqrt ha3, Real.sq_sqrt hb3]))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hU_eq : (ρ * LsqOn U).trace = a1 + (a2 + a3) / 2 := by
    unfold LsqOn; simp only [mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    dsimp only [a1, a2, a3]; ring
  have hV_eq : (ρ * LsqOn V).trace = b1 + (b2 + b3) / 2 := by
    unfold LsqOn; simp only [mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    dsimp only [b1, b2, b3]; ring
  have hcs3 : Real.sqrt a1 * Real.sqrt b1 + (Real.sqrt a2 * Real.sqrt b2 + Real.sqrt a3 * Real.sqrt b3) / 2 ≤
      Real.sqrt (a1 + (a2 + a3) / 2) * Real.sqrt (b1 + (b2 + b3) / 2) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    have s1 := Real.sq_sqrt ha1; have s2 := Real.sq_sqrt ha2; have s3 := Real.sq_sqrt ha3
    have t1 := Real.sq_sqrt hb1; have t2 := Real.sq_sqrt hb2; have t3 := Real.sq_sqrt hb3
    nlinarith [sq_nonneg (Real.sqrt a1 * Real.sqrt b2 - Real.sqrt a2 * Real.sqrt b1),
      sq_nonneg (Real.sqrt a1 * Real.sqrt b3 - Real.sqrt a3 * Real.sqrt b1),
      sq_nonneg (Real.sqrt a2 * Real.sqrt b3 - Real.sqrt a3 * Real.sqrt b2)]
  have hsq_le : (ρ * LsqOn (U ∪ V)).trace ≤
      (Real.sqrt (ρ * LsqOn U).trace + Real.sqrt (ρ * LsqOn V).trace) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt (LsqOn_trace_nonneg ρ hρ hnn U),
      Real.sq_sqrt (LsqOn_trace_nonneg ρ hρ hnn V), hU_eq, hV_eq]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩

lemma LsqOn_eq_matKron {X : Type*} [Fintype X] [DecidableEq X] (S : Finset X) :
    LsqOn S = matKron S (Lsq S) 1 := by
  have hmag : magOn S = matKron S (magMat (X := S)) 1 := by
    ext w v; simp only [magOn, matKron, magMat, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hw : w = v
    · subst hw; simp [magZ, ← Finset.sum_coe_sort S]
    · simp only [hw, ite_false]
      have : (fun x : S => w x.1) ≠ (fun x => v x.1) ∨
          (fun x : {x : X // x ∉ S} => w x.1) ≠ (fun x => v x.1) := by
        by_contra hn; push Not at hn; apply hw; funext x
        by_cases hx : x ∈ S
        · exact congrFun hn.1 ⟨x, hx⟩
        · exact congrFun hn.2 ⟨x, hx⟩
      rcases this with h1 | h2
      · simp [h1]
      · simp [h2]
  have hLp : LpOn S = matKron S (Lp S) 1 := by
    ext w v; simp only [LpOn, matKron, Lp, Matrix.one_apply]
    by_cases hrest : (fun x : {x : X // x ∉ S} => w x.1) = (fun x => v x.1)
    · rw [ite_eq_left hrest, mul_one, ← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun ⟨x, hx⟩ _ => ?_
      have heq : w = spinFlip v x ↔
          (fun y : S => w y.1) = spinFlip (fun y : S => v y.1) ⟨x, hx⟩ := by
        constructor
        · intro h; funext ⟨y, hy⟩; have := congrFun h y
          by_cases hxy : y = x
          · subst hxy; simpa [spinFlip] using this
          · simpa [spinFlip, hxy] using this
        · intro h; funext y
          by_cases hy : y ∈ S
          · have := congrFun h ⟨y, hy⟩
            by_cases hxy : y = x
            · subst hxy; simpa [spinFlip] using this
            · simpa [spinFlip, hxy] using this
          · have hne : y ≠ x := fun h => hy (h ▸ hx)
            simpa [spinFlip, hne] using congrFun hrest ⟨y, hy⟩
      simp [heq]
    · rw [ite_eq_right hrest, mul_zero]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [ite_eq_right]; rintro ⟨_, hw⟩
      apply hrest; funext ⟨y, hy⟩
      have hne : y ≠ x := fun h => hy (h ▸ hx)
      simpa [spinFlip, hne] using congrFun hw y
  have hLm : LmOn S = matKron S (Lm S) 1 := by
    ext w v; simp only [LmOn, Matrix.transpose_apply, hLp, matKron, Matrix.one_apply, Lm]
    by_cases h : (fun x : {x : X // x ∉ S} => v x.1) = (fun x => w x.1)
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  have hLsq_sym : Lsq S = magMat * magMat + (1 / 2 : ℝ) • (Lp S * Lm S + Lm S * Lp S) := by
    have h1 := Lsq_eq_alt (B := S)
    have h2 := Lp_Lm_comm (B := S)
    ext w v
    have e1 := congrFun (congrFun h1 w) v
    have e2 := congrFun (congrFun h2 w) v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2 ⊢
    linarith
  unfold LsqOn
  rw [hmag, hLp, hLm, hLsq_sym, matKron_mul, matKron_mul, matKron_mul, one_mul]
  ext w v; simp [matKron]; ring

lemma trace_torState_LsqOn_box {l r : ℕ} (hr : r ≤ l + 2) {β : ℝ} (hβ : 0 ≤ β) (z : Tor l) :
    (torState l β * LsqOn (boxSet l r z)).trace =
    (cubeState l r hr β z * Lsq (Cube r)).trace := by
  let S := boxSet l r z
  rw [LsqOn_eq_matKron S]
  let e := splitConfEquiv S
  have he_fst : ∀ (u : S → Bool) (r0 : {x : Tor l // x ∉ S} → Bool), (fun x : S => e.symm (u, r0) x.1) = u :=
    fun u r0 => funext fun ⟨x, hx⟩ => by simp [e, splitConfEquiv, hx]
  have he_snd : ∀ (u : S → Bool) (r0 : {x : Tor l // x ∉ S} → Bool), (fun x : {x : Tor l // x ∉ S} => e.symm (u, r0) x.1) = r0 :=
    fun u r0 => funext fun ⟨x, hx⟩ => by simp [e, splitConfEquiv, hx]
  have hptr : (torState l β * matKron S (Lsq S) 1).trace =
      (ptr S (torState l β) * Lsq S).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ptr, matKron, Matrix.one_apply]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    symm
    refine Finset.sum_congr rfl fun u _ => ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r0 _ => ?_
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single r0]
    · simp only [he_fst, he_snd, ite_true, mul_one]; rfl
    · intro r' _ hne
      rw [he_snd u r0, he_snd v r', ite_eq_right hne, mul_zero, mul_zero]
    · intro hn; exact (hn (mem_univ r0)).elim
  rw [hptr]
  have hLsq_re : ∀ u v : Cube r → Bool,
      Lsq S ((boxConfEquiv hr z).symm u) ((boxConfEquiv hr z).symm v) = Lsq (Cube r) u v := by
    intro u v
    rw [Lsq_eq_casimir, Lsq_eq_casimir]
    have hcard : Fintype.card S = Fintype.card (Cube r) := Fintype.card_congr (boxEquiv hr z).symm
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      (boxConfEquiv hr z).symm.injective.eq_iff, Matrix.sum_apply, hcard]
    congr 2
    rw [← (boxEquiv hr z).sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← (boxEquiv hr z).sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [permMat]
    have hiff : (boxConfEquiv hr z).symm u ∘ Equiv.swap (boxEquiv hr z x) (boxEquiv hr z y) =
        (boxConfEquiv hr z).symm v ↔ u ∘ Equiv.swap x y = v := by
      constructor
      · intro h; funext t; have := congrFun h (boxEquiv hr z t)
        by_cases h1 : t = x
        · subst h1; simpa [boxConfEquiv] using this
        · by_cases h2 : t = y
          · subst h2; simpa [boxConfEquiv] using this
          · have h1' : boxEquiv hr z t ≠ boxEquiv hr z x := fun h' => h1 ((boxEquiv hr z).injective h')
            have h2' : boxEquiv hr z t ≠ boxEquiv hr z y := fun h' => h2 ((boxEquiv hr z).injective h')
            simpa [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2', boxConfEquiv] using this
      · intro h; funext t; have := congrFun h ((boxEquiv hr z).symm t)
        by_cases h1 : (boxEquiv hr z).symm t = x
        · have ht := (boxEquiv hr z).symm_apply_eq.mp h1; subst ht; simpa [boxConfEquiv] using this
        · by_cases h2 : (boxEquiv hr z).symm t = y
          · have ht := (boxEquiv hr z).symm_apply_eq.mp h2; subst ht; simpa [boxConfEquiv] using this
          · have h1' : t ≠ boxEquiv hr z x := fun h' => h1 ((boxEquiv hr z).symm_apply_eq.mpr h')
            have h2' : t ≠ boxEquiv hr z y := fun h' => h2 ((boxEquiv hr z).symm_apply_eq.mpr h')
            simpa [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2', boxConfEquiv] using this
    exact if_congr hiff rfl rfl
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cubeState]
  rw [← (boxConfEquiv hr z).symm.sum_comp]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← (boxConfEquiv hr z).symm.sum_comp]
  exact Finset.sum_congr rfl fun v _ => by rw [hLsq_re v u]

lemma trace_torState_LsqOn_le {l : ℕ} {β : ℝ} (hβ : 0 ≤ β) (S : Finset (Tor l)) :
    (torState l β * LsqOn S).trace ≤ (3 / 4 : ℝ) * (S.card : ℝ) ^ 2 := by
  rw [LsqOn_eq_matKron S]
  have hcas : matKron S (Lsq S) 1 =
      (1 / 2 : ℝ) • ∑ x ∈ S, ∑ y ∈ S, permMat (Equiv.swap x y) -
      (((S.card : ℝ) ^ 2 - 2 * (S.card : ℝ)) / 4) • (1 : Matrix (Tor l → Bool) (Tor l → Bool) ℝ) := by
    rw [Lsq_eq_casimir]
    have hsw : ∀ x y : S, matKron S (permMat (Equiv.swap x y)) 1 = permMat (Equiv.swap x.1 y.1) := by
      intro x y; ext w v; simp only [matKron, permMat, Matrix.one_apply]
      have : w ∘ Equiv.swap x.1 y.1 = v ↔
          (fun t : S => w t.1) ∘ Equiv.swap x y = (fun t => v t.1) ∧
          (fun t : {t : Tor l // t ∉ S} => w t.1) = (fun t => v t.1) := by
        constructor
        · intro hw; refine ⟨funext fun ⟨t, ht⟩ => ?_, funext fun ⟨t, ht⟩ => ?_⟩
          · have := congrFun hw t
            by_cases h1 : t = x.1
            · subst h1; simpa using this
            · by_cases h2 : t = y.1
              · subst h2; simpa using this
              · have h1' : (⟨t, ht⟩ : S) ≠ x := fun h => h1 (congrArg Subtype.val h)
                have h2' : (⟨t, ht⟩ : S) ≠ y := fun h => h2 (congrArg Subtype.val h)
                simpa [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2'] using this
          · have h1 : t ≠ x.1 := fun h => ht (h ▸ x.2)
            have h2 : t ≠ y.1 := fun h => ht (h ▸ y.2)
            simpa [Equiv.swap_apply_of_ne_of_ne h1 h2] using congrFun hw t
        · rintro ⟨h1, h2⟩; funext t
          by_cases ht : t ∈ S
          · have := congrFun h1 ⟨t, ht⟩
            by_cases ha : t = x.1
            · subst ha; simpa using this
            · by_cases hb : t = y.1
              · subst hb; simpa using this
              · have ha' : (⟨t, ht⟩ : S) ≠ x := fun h => ha (congrArg Subtype.val h)
                have hb' : (⟨t, ht⟩ : S) ≠ y := fun h => hb (congrArg Subtype.val h)
                simpa [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne ha' hb'] using this
          · have ha : t ≠ x.1 := fun h => ht (h ▸ x.2)
            have hb : t ≠ y.1 := fun h => ht (h ▸ y.2)
            simpa [Equiv.swap_apply_of_ne_of_ne ha hb] using congrFun h2 ⟨t, ht⟩
      by_cases h1 : (fun t : S => w t.1) ∘ Equiv.swap x y = (fun t => v t.1) <;>
      by_cases h2 : (fun t : {t : Tor l // t ∉ S} => w t.1) = (fun t => v t.1) <;>
      simp [this, h1, h2]
    ext w v; simp only [matKron, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.sum_apply, Matrix.one_apply, Fintype.card_coe]
    have hsum : (∑ x : S, ∑ y : S, permMat (Equiv.swap x y) (fun t => w t.1) (fun t => v t.1)) *
        (if (fun t : {t : Tor l // t ∉ S} => w t.1) = (fun t => v t.1) then 1 else 0) =
        ∑ x ∈ S, ∑ y ∈ S, permMat (Equiv.swap x y) w v := by
      rw [Finset.sum_mul, ← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl fun y _ => by simpa [matKron, Matrix.one_apply] using congrFun (congrFun (hsw x y) w) v
    have h1 : (if (fun t : S => w t.1) = (fun t => v t.1) then (1 : ℝ) else 0) *
        (if (fun t : {t : Tor l // t ∉ S} => w t.1) = (fun t => v t.1) then 1 else 0) =
        if w = v then 1 else 0 := by
      by_cases hw : w = v
      · subst hw; simp
      · have : (fun t : S => w t.1) ≠ (fun t => v t.1) ∨
            (fun t : {t : Tor l // t ∉ S} => w t.1) ≠ (fun t => v t.1) := by
          by_contra hn; push Not at hn; apply hw; funext t
          by_cases ht : t ∈ S
          · exact congrFun hn.1 ⟨t, ht⟩
          · exact congrFun hn.2 ⟨t, ht⟩
        rcases this with ha | hb
        · simp [hw, ha]
        · simp [hw, hb]
    rw [add_mul]
    rw [show (2 * (S.card : ℝ) - (S.card : ℝ) ^ 2) / 4 *
        (if (fun t : S => w t.1) = (fun t => v t.1) then (1 : ℝ) else 0) *
        (if (fun t : {t : Tor l // t ∉ S} => w t.1) = (fun t => v t.1) then 1 else 0) =
        (2 * (S.card : ℝ) - (S.card : ℝ) ^ 2) / 4 * (if w = v then (1 : ℝ) else 0) by
      rw [mul_assoc, h1]]
    rw [mul_assoc (1 / 2 : ℝ), hsum]
    ring
  rw [hcas, mul_sub, Matrix.mul_smul, Matrix.mul_smul, Finset.mul_sum,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sum,
    smul_eq_mul, smul_eq_mul, mul_one, torState_trace l hβ, mul_one]
  simp_rw [Finset.mul_sum, Matrix.trace_sum]
  rw [torState_eq_sum_prob l hβ]
  have hsum : (1 / 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ S,
      ((∑ σ : Perm (Tor l), (ww l β σ / tot l β (wt 0)) • permMat σ) *
        permMat (Equiv.swap x y)).trace - ((S.card : ℝ) ^ 2 - 2 * (S.card : ℝ)) / 4 =
      (3 / 4 : ℝ) * av l β 0 (fun σ => ∑ x ∈ S, ∑ y ∈ S, if same σ x y then (1 : ℝ) else 0) := by
    have hprob1 : ∑ σ : Perm (Tor l), prob l β σ = 1 := prob_sum_one hβ
    have h1 : (∑ x ∈ S, ∑ y ∈ S,
        ((∑ σ : Perm (Tor l), (ww l β σ / tot l β (wt 0)) • permMat σ) *
          permMat (Equiv.swap x y)).trace) =
        ∑ σ : Perm (Tor l), (ww l β σ / tot l β (wt 0)) *
          ∑ x ∈ S, ∑ y ∈ S, (permMat (Equiv.swap x y) * permMat σ).trace := by
      simp_rw [Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      have htrc : ∀ (x y : Tor l) (σ : Perm (Tor l)),
          (permMat σ * permMat (Equiv.swap x y)).trace =
          (permMat (Equiv.swap x y) * permMat σ).trace := fun _ _ _ => Matrix.trace_mul_comm _ _
      simp_rw [htrc]
      trans ∑ x ∈ S, ∑ σ : Perm (Tor l), ∑ y ∈ S,
          (ww l β σ / tot l β (wt 0)) * (permMat (Equiv.swap x y) * permMat σ).trace
      · exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    rw [h1, av_eq_sum_prob, Finset.mul_sum]
    have hconst : ((S.card : ℝ) ^ 2 - 2 * (S.card : ℝ)) / 4 =
        ∑ σ : Perm (Tor l), prob l β σ * (((S.card : ℝ) ^ 2 - 2 * (S.card : ℝ)) / 4) := by
      rw [← Finset.sum_mul, hprob1, one_mul]
    rw [hconst, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hinner : ∑ x ∈ S, ∑ y ∈ S, (permMat (Equiv.swap x y) * permMat σ).trace =
        (2 : ℝ) ^ numCyc σ * ((S.card : ℝ) ^ 2 / 2 - (S.card : ℝ) +
          (3 / 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ S, if same σ x y then (1 : ℝ) else 0) := by
      have htrc : ∀ x y : Tor l, (permMat (Equiv.swap x y) * permMat σ).trace =
          (2 : ℝ) ^ numCyc σ * (if x = y then (1 : ℝ) else if σ.SameCycle x y then (2 : ℝ) else 1 / 2) :=
        fun x y => by rw [Matrix.trace_mul_comm, trace_permMat_swap_mul]
      simp_rw [htrc, ← Finset.mul_sum]
      congr 1
      have hpt : ∀ x y : Tor l,
          (if x = y then (1 : ℝ) else if σ.SameCycle x y then (2 : ℝ) else 1 / 2) =
          (1 / 2 : ℝ) + (3 / 2 : ℝ) * (if same σ x y then (1 : ℝ) else 0) -
          (if x = y then (1 : ℝ) else 0) := by
        intro x y; rw [same_iff_sameCycle]
        by_cases h : x = y
        · subst h; simp only [ite_true, SameCycle.rfl]; norm_num
        · by_cases hs : σ.SameCycle x y <;> simp [h, hs]; norm_num
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hdiag : ∑ x ∈ S, ∑ y ∈ S, (if x = y then (1 : ℝ) else 0) = (S.card : ℝ) := by
        refine (Finset.sum_congr rfl fun x hx => ?_).trans (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
        rw [Finset.sum_eq_single x (fun y _ hne => by rw [ite_eq_right hne.symm]) (fun hn => (hn hx).elim)]
        rw [ite_eq_left rfl]
      simp only [Finset.sum_const, nsmul_eq_mul, hdiag]
      ring
    rw [hinner]; unfold prob; rw [wt_zero_eq_pow]; ring
  rw [← Finset.mul_sum, hsum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [av_eq_sum_prob]
  calc ∑ σ : Perm (Tor l), prob l β σ * ∑ x ∈ S, ∑ y ∈ S, (if same σ x y then (1 : ℝ) else 0)
      ≤ ∑ σ : Perm (Tor l), prob l β σ * (S.card : ℝ) ^ 2 :=
        Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (by
          calc ∑ x ∈ S, ∑ y ∈ S, (if same σ x y then (1 : ℝ) else 0)
              ≤ ∑ _x ∈ S, ∑ _y ∈ S, (1 : ℝ) :=
                Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by split_ifs <;> norm_num
            _ = (S.card : ℝ) ^ 2 := by simp [sq]) (prob_nonneg hβ σ)
    _ = (S.card : ℝ) ^ 2 := by rw [← Finset.sum_mul, prob_sum_one hβ, one_mul]

lemma global_spin_L2 {β m : ℝ} (hβ : 0 < β)
    (hsat : Tendsto (fun j : ℕ => av (2 * j + 1) β 0
      (fun σ => (∑ x : Tor (2 * j + 1), (len σ x : ℝ)) / (Vol (2 * j + 1) : ℝ) ^ 2))
      atTop (nhds ((2 * m) ^ 2 / 3))) :
    Tendsto (fun j : ℕ =>
      (4 / (Vol (2 * j + 1) : ℝ) ^ 2) * (torState (2 * j + 1) β * Lsq (Tor (2 * j + 1))).trace)
      atTop (nhds ((2 * m) ^ 2)) := by
  have heq : ∀ j : ℕ,
      (4 / (Vol (2 * j + 1) : ℝ) ^ 2) * (torState (2 * j + 1) β * Lsq (Tor (2 * j + 1))).trace =
      3 * av (2 * j + 1) β 0 (fun σ =>
        (∑ x : Tor (2 * j + 1), (len σ x : ℝ)) / (Vol (2 * j + 1) : ℝ) ^ 2) := by
    intro j; set l := 2 * j + 1
    rw [trace_Lsq_eq_sum_same l hβ.le, av_eq_sum_prob, av_eq_sum_prob,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hlen : ∑ x : Tor l, (len σ x : ℝ) =
        ∑ x : Tor l, ∑ y : Tor l, if same σ x y then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have : (univ.filter fun y : Tor l => same σ x y) = cycSet σ x := by
        ext y; simp [mem_cycSet, same_iff_sameCycle]
      rw [Finset.sum_boole, this, card_cycSet, len_eq_minimalPeriod]
    rw [hlen]; ring
  simp_rw [heq]
  simpa [mul_div_cancel₀] using hsat.const_mul 3

private lemma trace_mul_matKron_one {X : Type*} [Fintype X] [DecidableEq X]
    (A : Matrix (X → Bool) (X → Bool) ℝ) (S : Finset X) (M : Matrix (S → Bool) (S → Bool) ℝ) :
    (A * matKron S M 1).trace = (ptr S A * M).trace := by
  let ev := splitConfEquiv S
  have h1 : (A * matKron S M 1).trace =
      ∑ p : (S → Bool) × ({x : X // x ∉ S} → Bool),
        ∑ q : (S → Bool) × ({x : X // x ∉ S} → Bool),
          A (ev.symm p) (ev.symm q) * (if p.2 = q.2 then M q.1 p.1 else 0) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [← ev.symm.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← ev.symm.sum_comp]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1; simp only [matKron, Matrix.one_apply, ev, splitConfEquiv, Equiv.coe_fn_symm_mk]
    have hL : (fun x : {x : X // x ∉ S} => if hx : x.1 ∈ S then q.1 ⟨x.1, hx⟩ else q.2 ⟨x.1, hx⟩) = q.2 :=
      funext fun ⟨x, hx⟩ => by simp [hx]
    have hR : (fun x : {x : X // x ∉ S} => if hx : x.1 ∈ S then p.1 ⟨x.1, hx⟩ else p.2 ⟨x.1, hx⟩) = p.2 :=
      funext fun ⟨x, hx⟩ => by simp [hx]
    have hL1 : (fun x : S => if hx : x.1 ∈ S then q.1 ⟨x.1, hx⟩ else q.2 ⟨x.1, hx⟩) = q.1 :=
      funext fun ⟨x, hx⟩ => by simp [hx]
    have hR1 : (fun x : S => if hx : x.1 ∈ S then p.1 ⟨x.1, hx⟩ else p.2 ⟨x.1, hx⟩) = p.1 :=
      funext fun ⟨x, hx⟩ => by simp [hx]
    rw [hL, hR, hL1, hR1]
    by_cases hp : p.2 = q.2
    · rw [hp]; simp
    · have hne : q.2 ≠ p.2 := fun h => hp h.symm
      simp [hp, hne]
  rw [h1, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ptr, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w1 _ => ?_
  calc ∑ r0, ∑ w2, ∑ r', A (ev.symm (w1, r0)) (ev.symm (w2, r')) * (if r0 = r' then M w2 w1 else 0)
      = ∑ r0, ∑ w2, A (ev.symm (w1, r0)) (ev.symm (w2, r0)) * M w2 w1 :=
        Finset.sum_congr rfl fun r0 _ => Finset.sum_congr rfl fun w2 _ => by
          rw [Finset.sum_eq_single r0 (fun r' _ hne => by simp [hne.symm])
            (fun hn => (hn (mem_univ r0)).elim)]
          simp
    _ = ∑ w2, ∑ r0, A (ev.symm (w1, r0)) (ev.symm (w2, r0)) * M w2 w1 := Finset.sum_comm

private lemma trace_torState_swap_box {l r : ℕ} (hr : r ≤ l + 2) (β : ℝ) (z : Tor l)
    (e : CubeEdge r) :
    (torState l β * permMat (Equiv.swap (boxEmbed l r z e.1.1) (boxEmbed l r z (cubeTip e)))).trace =
    (cubeState l r hr β 0 * permMat (cubeSwap e)).trace := by
  have hce := cubeState_eq_zero hr β z
  rw [← hce]
  let Su := boxSet l r z
  let e1 := boxEquiv hr z
  let ec := boxConfEquiv hr z
  let a' : Su := e1 e.1.1
  let b' : Su := e1 (cubeTip e)
  have ha' : a'.1 = boxEmbed l r z e.1.1 := rfl
  have hb' : b'.1 = boxEmbed l r z (cubeTip e) := rfl
  have hL : (cubeState l r hr β z * permMat (cubeSwap e)).trace =
      (ptr Su (torState l β) * permMat (Equiv.swap a' b')).trace := by
    have hperm : ∀ w1 w2 : Su → Bool,
        permMat (cubeSwap e) (ec w2) (ec w1) = permMat (Equiv.swap a' b') w2 w1 := fun w1 w2 => by
      simp only [permMat, cubeSwap]
      have hiff : ec w2 ∘ Equiv.swap e.1.1 (cubeTip e) = ec w1 ↔ w2 ∘ Equiv.swap a' b' = w1 := by
        constructor
        · intro h; funext y
          have hy : w2 (e1 (Equiv.swap e.1.1 (cubeTip e) (e1.symm y))) = w1 (e1 (e1.symm y)) :=
            congrFun h (e1.symm y)
          rw [e1.apply_symm_apply] at hy
          by_cases h1 : y = a'
          · subst h1; simpa [a', b', e1.symm_apply_apply] using hy
          · by_cases h2 : y = b'
            · subst h2; simpa [a', b', e1.symm_apply_apply] using hy
            · have h1' : e1.symm y ≠ e.1.1 := fun hh => h1 (by simpa [a'] using congrArg e1 hh)
              have h2' : e1.symm y ≠ cubeTip e := fun hh => h2 (by simpa [b'] using congrArg e1 hh)
              simpa [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2',
                e1.apply_symm_apply] using hy
        · intro h; funext x
          have hx := congrFun h (e1 x)
          have h' : w2 (Equiv.swap a' b' (e1 x)) = w1 (e1 x) := hx
          change w2 (e1 (Equiv.swap e.1.1 (cubeTip e) x)) = w1 (e1 x)
          by_cases h1 : x = e.1.1
          · subst h1; simpa [a', b'] using h'
          · by_cases h2 : x = cubeTip e
            · subst h2; simpa [a', b'] using h'
            · have h1' : e1 x ≠ a' := fun hh => h1 (e1.injective hh)
              have h2' : e1 x ≠ b' := fun hh => h2 (e1.injective hh)
              simpa [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2'] using h'
      simp [hiff]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cubeState]
    rw [← ec.sum_comp]
    refine Finset.sum_congr rfl fun w1 _ => ?_
    rw [← ec.sum_comp]
    refine Finset.sum_congr rfl fun w2 _ => ?_
    simp only [hperm w1 w2]
    congr 1
    change ptr Su (torState l β) (ec.symm (ec w1)) (ec.symm (ec w2)) = ptr Su (torState l β) w1 w2
    rw [ec.symm_apply_apply, ec.symm_apply_apply]
  rw [hL, ← ha', ← hb']
  have hmat : permMat (Equiv.swap a'.1 b'.1) = matKron Su (permMat (Equiv.swap a' b')) 1 := by
    ext w v; simp only [permMat, matKron, Matrix.one_apply]
    have hiff : w ∘ Equiv.swap a'.1 b'.1 = v ↔
        (fun x : Su => w x.1) ∘ Equiv.swap a' b' = (fun x : Su => v x.1) ∧
        (fun x : {x : Tor l // x ∉ Su} => w x.1) = (fun x => v x.1) := by
      constructor
      · intro h; refine ⟨funext fun y => ?_, funext fun y => ?_⟩
        · have hy := congrFun h y.1
          by_cases h1 : y = a'
          · subst h1; simpa using hy
          · by_cases h2 : y = b'
            · subst h2; simpa using hy
            · have h1' : y.1 ≠ a'.1 := fun hh => h1 (Subtype.ext hh)
              have h2' : y.1 ≠ b'.1 := fun hh => h2 (Subtype.ext hh)
              simpa [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2'] using hy
        · have hy := congrFun h y.1
          have h1 : y.1 ≠ a'.1 := fun hh => y.2 (hh ▸ a'.2)
          have h2 : y.1 ≠ b'.1 := fun hh => y.2 (hh ▸ b'.2)
          simpa [Equiv.swap_apply_of_ne_of_ne h1 h2] using hy
      · rintro ⟨h1, h2⟩; funext x
        by_cases hx : x ∈ Su
        · have hy := congrFun h1 ⟨x, hx⟩
          by_cases ha : x = a'.1
          · subst ha; simpa using hy
          · by_cases hb : x = b'.1
            · subst hb; simpa using hy
            · have ha' : (⟨x, hx⟩ : Su) ≠ a' := fun hh => ha (congrArg Subtype.val hh)
              have hb' : (⟨x, hx⟩ : Su) ≠ b' := fun hh => hb (congrArg Subtype.val hh)
              simpa [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne ha' hb'] using hy
        · have h1' : x ≠ a'.1 := fun hh => hx (hh ▸ a'.2)
          have h2' : x ≠ b'.1 := fun hh => hx (hh ▸ b'.2)
          have hy := congrFun h2 ⟨x, hx⟩
          simpa [Equiv.swap_apply_of_ne_of_ne h1' h2'] using hy
    by_cases hv : w ∘ Equiv.swap a'.1 b'.1 = v
    · obtain ⟨h1, h2⟩ := hiff.mp hv; simp [hv, h1, h2]
    · simp only [hv, ite_false]
      by_cases h1 : (fun x : Su => w x.1) ∘ Equiv.swap a' b' = (fun x : Su => v x.1)
      · have h2 : (fun x : {x : Tor l // x ∉ Su} => w x.1) ≠ (fun x => v x.1) :=
          fun hh => hv (hiff.mpr ⟨h1, hh⟩)
        simp [h1, h2]
      · simp [h1]
  rw [hmat]
  exact trace_mul_matKron_one (torState l β) Su (permMat (Equiv.swap a' b'))

private lemma box_edges_energy {l r : ℕ} (hr_le : r ≤ l + 2) (hr_lt : r < l + 2) {β : ℝ} (hβ : 0 ≤ β) (z : Tor l) :
    ((1 / 2 : ℝ) • ∑ e ∈ univ.filter (fun e : Edge l => e.1 ∈ boxSet l r z ∧ tip e ∈ boxSet l r z),
      (torState l β * (1 - permMat (edgeSwap e))).trace) =
    (cubeState l r hr_le β 0 * cubeHam r).trace := by
  have hch : cubeHam r = (1 / 2 : ℝ) • ∑ e : CubeEdge r,
      ((1 : Matrix (Cube r → Bool) (Cube r → Bool) ℝ) - permMat (cubeSwap e)) := by
    unfold cubeHam spinHam
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_sub, smul_smul]
    congr 1; congr 1; ring
  have htip : ∀ e : CubeEdge r,
      tip (boxEmbed l r z e.1.1, e.1.2) = boxEmbed l r z (cubeTip e) := fun e => by
    funext i; simp only [tip, boxEmbed, cubeTip]
    by_cases hi : i = e.1.2
    · subst hi; simp; ring
    · simp [hi]
  rw [hch, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    Matrix.mul_sum, Matrix.trace_sum]
  congr 1; symm
  refine Finset.sum_bij (fun e _ => (boxEmbed l r z e.1.1, e.1.2))
    (fun e _ => mem_filter.mpr ⟨mem_univ _, mem_image_of_mem _ (mem_univ e.1.1),
      (htip e) ▸ mem_image_of_mem _ (mem_univ (cubeTip e))⟩)
    (fun e₁ _ e₂ _ heq => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      exact Subtype.ext (Prod.ext (boxEmbed_injective hr_le z h1) h2))
    (fun e he => by
      obtain ⟨_, h1, h2⟩ := mem_filter.mp he
      obtain ⟨x, _, hx⟩ := mem_image.mp h1
      obtain ⟨y, _, hy⟩ := mem_image.mp h2
      have hlt : (x e.2).val + 1 < r + 1 := by
        by_contra hge
        have hxr : (x e.2).val = r := by have := (x e.2).isLt; omega
        have hy2 : boxEmbed l r z y e.2 = tip e e.2 := congrFun hy e.2
        have hx2 : boxEmbed l r z x e.2 = e.1 e.2 := congrFun hx e.2
        simp only [tip, ite_true, ← hx2, boxEmbed] at hy2
        have : ((y e.2).val : ZMod (l + 3)) = ((r + 1 : ℕ) : ZMod (l + 3)) := by
          have h' : ((y e.2).val : ZMod (l + 3)) = ((x e.2).val : ZMod (l + 3)) + 1 := add_left_cancel (a := z e.2) (by simpa [add_assoc] using hy2)
          rw [h', hxr]; push_cast; rfl
        have hv := congrArg ZMod.val this
        rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (y e.2).isLt (by omega)),
            ZMod.val_natCast_of_lt (show r + 1 < l + 3 by omega)] at hv
        have := (y e.2).isLt; omega
      exact ⟨⟨(x, e.2), hlt⟩, mem_univ _, Prod.ext hx rfl⟩)
    (fun e _ => by
      simp only [mul_sub, mul_one, Matrix.trace_sub, torState_trace l hβ,
        cubeState_trace hr_le hβ 0, edgeSwap, htip e, trace_torState_swap_box hr_le β z e])

private lemma block_spin_Lsq_lower {β m : ℝ} (hβ : 0 < β) (hm : mag β m) (hm_pos : 0 < m)
    (hsat : Tendsto (fun j : ℕ => av (2 * j + 1) β 0
      (fun σ => (∑ x : Tor (2 * j + 1), (len σ x : ℝ)) / (Vol (2 * j + 1) : ℝ) ^ 2))
      atTop (nhds ((2 * m) ^ 2 / 3))) :
    let η := 2 * m
    ∀ δ : ℝ, 0 < δ → ∃ r₀ : ℕ, ∀ r ≥ r₀, ∃ j₀ : ℕ, ∀ j ≥ j₀,
      let l := 2 * j + 1
      ∀ (hr : r ≤ l + 2),
      η ^ 2 - δ ≤ (4 / (r + 1 : ℝ) ^ 6) * (cubeState l r hr β 0 * Lsq (Cube r)).trace := by
    intro η
    have hη_pos : 0 < η := by positivity
    have hη_le1 : η ≤ 1 := eta_le_one hβ hm
    have hglob := global_spin_L2 hβ hsat
    intro δ hδ
    have hη_ge : 0 ≤ η - min (η / 2) (δ / 4) := by linarith [min_le_left (η / 2) (δ / 4)]
    set γ := min (η / 2) (δ / (4 * (η + 1)))
    have hγ_pos : 0 < γ := lt_min (by linarith) (by positivity)
    refine ⟨0, fun r _ => ?_⟩
    have hlim_glob : ∀ᶠ j : ℕ in atTop,
        η - γ / 2 ≤ Real.sqrt ((4 / (Vol (2 * j + 1) : ℝ) ^ 2) *
          (torState (2 * j + 1) β * Lsq (Tor (2 * j + 1))).trace) := by
      have ht := hglob.sqrt
      rw [Real.sqrt_sq hη_pos.le] at ht
      exact ((tendsto_order.mp ht).1 (η - γ / 2) (by linarith)).mono fun _ h => h.le
    have hlim_rem : ∀ᶠ j : ℕ in atTop,
        12 * (r : ℝ) / (2 * j + 4 : ℝ) ≤ γ / 2 := by
      have ht : Tendsto (fun j : ℕ => 12 * (r : ℝ) / (2 * j + 4 : ℝ)) atTop (nhds 0) := by
        have h1 : Tendsto (fun j : ℕ => (2 * j + 4 : ℝ)) atTop atTop :=
          tendsto_atTop_add_const_right _ _
            (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
        simpa using tendsto_const_nhds.div_atTop h1
      exact (tendsto_order.mp ht).2 (γ / 2) (by linarith) |>.mono fun _ h => h.le
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp ((hlim_glob.and hlim_rem).and (eventually_ge_atTop r))
    refine ⟨j₀, fun j hj => ?_⟩
    obtain ⟨⟨hg, hr_bd⟩, hjr⟩ := hj₀ j hj
    dsimp only
    intro hr
    set l := 2 * j + 1
    set q := (l + 3) / (r + 1)
    let S : (Fin 3 → Fin q) → Finset (Tor l) := fun u => boxSet l r (tileOrigin l r u)
    let U : Finset (Tor l) := univ.biUnion S
    let R : Finset (Tor l) := univ \ U
    have htri_T : ∀ (ρ : Matrix (Tor l → Bool) (Tor l → Bool) ℝ) (hρ : ρ.IsHermitian)
        (hnn : ∀ i, 0 ≤ hρ.eigenvalues i) (T : Finset (Fin 3 → Fin q)),
        Real.sqrt (ρ * LsqOn (T.biUnion S)).trace ≤
        ∑ u ∈ T, Real.sqrt (ρ * LsqOn (S u)).trace := by
      intro ρ hρ hnn T; induction T using Finset.induction_on with
      | empty =>
        simp only [Finset.biUnion_empty, Finset.sum_empty]
        have h0 : LsqOn (∅ : Finset (Tor l)) = 0 := by
          have hLp0 : LpOn (∅ : Finset (Tor l)) = 0 := by unfold LpOn; simp; rfl
          ext w v; simp [LsqOn, magOn, LmOn, hLp0]
        rw [h0, Matrix.mul_zero, Matrix.trace_zero, Real.sqrt_zero]
      | @insert u T hu ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert hu]
        have hd : Disjoint (S u) (T.biUnion S) := Finset.disjoint_left.mpr fun y hy1 hy2 => by
          obtain ⟨v, hv, hyv⟩ := mem_biUnion.mp hy2
          exact Finset.disjoint_left.mp (tile_disjoint hr u v (fun h => hu (h ▸ hv))) hy1 hyv
        exact (sqrt_LsqOn_union_le ρ hρ hnn hd).trans (add_le_add le_rfl ih)
    have hdisj_UR : Disjoint U R := disjoint_sdiff_self_right
    have hunion_UR : U ∪ R = univ := Finset.union_sdiff_of_subset (Finset.subset_univ U)
    have htri : Real.sqrt (torState l β * Lsq (Tor l)).trace ≤
        (q : ℝ) ^ 3 * Real.sqrt (cubeState l r hr β 0 * Lsq (Cube r)).trace + (R.card : ℝ) := by
      rw [← LsqOn_univ, ← hunion_UR]
      calc Real.sqrt (torState l β * LsqOn (U ∪ R)).trace
          ≤ Real.sqrt (torState l β * LsqOn U).trace +
              Real.sqrt (torState l β * LsqOn R).trace :=
            sqrt_LsqOn_union_le (torState l β) (torState_isHermitian l β)
              (torState_pos l β) hdisj_UR
        _ ≤ (∑ u : Fin 3 → Fin q, Real.sqrt (torState l β * LsqOn (S u)).trace) +
              Real.sqrt ((3 / 4 : ℝ) * (R.card : ℝ) ^ 2) := add_le_add (htri_T (torState l β) (torState_isHermitian l β) (torState_pos l β) univ)
              (Real.sqrt_le_sqrt (trace_torState_LsqOn_le hβ.le R))
        _ ≤ (q : ℝ) ^ 3 * Real.sqrt (cubeState l r hr β 0 * Lsq (Cube r)).trace + (R.card : ℝ) := by
            refine add_le_add ?_ ?_
            · have heq : ∀ u : Fin 3 → Fin q,
                  (torState l β * LsqOn (S u)).trace =
                  (cubeState l r hr β 0 * Lsq (Cube r)).trace := fun u => by
                rw [trace_torState_LsqOn_box hr hβ.le (tileOrigin l r u), cubeState_eq_zero]
              simp_rw [heq, Finset.sum_const, card_univ, Fintype.card_pi, Fintype.card_fin,
                Finset.prod_const, Finset.card_univ, nsmul_eq_mul]
              push_cast; rfl
            · refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, ?_⟩
              nlinarith [sq_nonneg (R.card : ℝ)]
    have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
    have hRbd : 2 * (R.card : ℝ) / (Vol l : ℝ) ≤ 12 * (r : ℝ) / (2 * j + 4 : ℝ) := by
      have hcard_U : U.card = q ^ 3 * (r + 1) ^ 3 := by
        rw [Finset.card_biUnion (fun u _ v _ hne => tile_disjoint hr u v hne)]
        rw [Finset.sum_congr rfl fun u _ => card_boxSet hr (tileOrigin l r u)]
        simp [Finset.sum_const, Fintype.card_pi, Fintype.card_fin]; rfl
      have hcard_R : R.card = Vol l - q ^ 3 * (r + 1) ^ 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), card_univ, card_tor, hcard_U]
      obtain ⟨_, _, hrem, _⟩ := free_cube_bounds (l := l) (r := r) hr hβ.le 0
      rw [hcard_R]
      calc 2 * ((Vol l - q ^ 3 * (r + 1) ^ 3 : ℕ) : ℝ) / (Vol l : ℝ)
          ≤ 2 * (3 * (r : ℝ) * (l + 3 : ℝ) ^ 2) / (l + 3 : ℝ) ^ 3 := by
            rw [show (Vol l : ℝ) = (l + 3 : ℝ) ^ 3 by unfold Vol; push_cast; rfl]
            exact div_le_div_of_nonneg_right (by linarith [hrem]) (by positivity)
        _ = 6 * (r : ℝ) / (l + 3 : ℝ) := by field_simp; ring
        _ ≤ 12 * (r : ℝ) / (2 * j + 4 : ℝ) := by
            have : (l + 3 : ℝ) = (2 * j + 4 : ℝ) := by unfold l; push_cast; ring
            rw [this]
            exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) r]) (by positivity)
    have hq_le : (q : ℝ) ^ 3 * (r + 1 : ℝ) ^ 3 / (Vol l : ℝ) ≤ 1 := by
      rw [div_le_one hVpos]
      have := Nat.pow_le_pow_left (Nat.div_mul_le_self (l + 3) (r + 1)) 3
      rw [mul_pow] at this; unfold Vol; exact_mod_cast this
    have hscaled : Real.sqrt ((4 / (Vol l : ℝ) ^ 2) * (torState l β * Lsq (Tor l)).trace) ≤
        Real.sqrt ((4 / (r + 1 : ℝ) ^ 6) * (cubeState l r hr β 0 * Lsq (Cube r)).trace) +
        2 * (R.card : ℝ) / (Vol l : ℝ) := by
      have hL : Real.sqrt ((4 / (Vol l : ℝ) ^ 2) * (torState l β * Lsq (Tor l)).trace) =
          (2 / (Vol l : ℝ)) * Real.sqrt (torState l β * Lsq (Tor l)).trace := by
        rw [show (4 / (Vol l : ℝ) ^ 2 : ℝ) = (2 / (Vol l : ℝ)) ^ 2 by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have hR : Real.sqrt ((4 / (r + 1 : ℝ) ^ 6) * (cubeState l r hr β 0 * Lsq (Cube r)).trace) =
          (2 / (r + 1 : ℝ) ^ 3) * Real.sqrt (cubeState l r hr β 0 * Lsq (Cube r)).trace := by
        rw [show (4 / (r + 1 : ℝ) ^ 6 : ℝ) = (2 / (r + 1 : ℝ) ^ 3) ^ 2 by
          rw [div_pow, ← pow_mul]; norm_num,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      rw [hL, hR]
      calc (2 / (Vol l : ℝ)) * Real.sqrt (torState l β * Lsq (Tor l)).trace
          ≤ (2 / (Vol l : ℝ)) * ((q : ℝ) ^ 3 * Real.sqrt (cubeState l r hr β 0 * Lsq (Cube r)).trace +
              (R.card : ℝ)) := mul_le_mul_of_nonneg_left htri (by positivity)
        _ = ((q : ℝ) ^ 3 * (r + 1 : ℝ) ^ 3 / (Vol l : ℝ)) *
              ((2 / (r + 1 : ℝ) ^ 3) * Real.sqrt (cubeState l r hr β 0 * Lsq (Cube r)).trace) +
              2 * (R.card : ℝ) / (Vol l : ℝ) := by
            have : (r + 1 : ℝ) ^ 3 ≠ 0 := by positivity
            field_simp
        _ ≤ 1 * ((2 / (r + 1 : ℝ) ^ 3) * Real.sqrt (cubeState l r hr β 0 * Lsq (Cube r)).trace) +
              2 * (R.card : ℝ) / (Vol l : ℝ) := add_le_add (mul_le_mul_of_nonneg_right hq_le
              (mul_nonneg (div_nonneg (by norm_num) (pow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r]) 3))
                (Real.sqrt_nonneg _))) le_rfl
        _ = _ := by ring
    have hsq_ge : η - γ ≤
        Real.sqrt ((4 / (r + 1 : ℝ) ^ 6) * (cubeState l r hr β 0 * Lsq (Cube r)).trace) := by
      linarith
    have hnn_B : 0 ≤ (4 / (r + 1 : ℝ) ^ 6) * (cubeState l r hr β 0 * Lsq (Cube r)).trace :=
      mul_nonneg (div_nonneg (by norm_num) (pow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r]) 6)) (by
        rw [← trace_torState_LsqOn_box hr hβ.le 0]
        exact LsqOn_trace_nonneg _ (torState_isHermitian l β) (torState_pos l β) _)
    have hηγ_nn : 0 ≤ η - γ := by linarith [min_le_left (η / 2) (δ / (4 * (η + 1)))]
    have hsq := pow_le_pow_left₀ hηγ_nn hsq_ge 2
    rw [Real.sq_sqrt hnn_B] at hsq
    have hγ_le : γ ≤ δ / (4 * (η + 1)) := min_le_right _ _
    have h2ηγ : 2 * η * γ ≤ δ := by
      have : γ * (4 * (η + 1)) ≤ δ := (le_div_iff₀ (by positivity)).mp hγ_le
      nlinarith
    nlinarith [sq_nonneg γ]

private lemma block_energy_le {l r : ℕ} (hr_le : r ≤ l + 2) (hr_lt : r < l + 2) {β : ℝ} (hβ : 0 ≤ β) :
    (((l + 3) / (r + 1) : ℕ) : ℝ) ^ 3 * (cubeState l r hr_le β 0 * cubeHam r).trace ≤
    (torState l β * torHam l).trace := by
  set q := (l + 3) / (r + 1)
  let S : (Fin 3 → Fin q) → Finset (Tor l) := fun u => boxSet l r (tileOrigin l r u)
  let Eint : Finset (Edge l) := univ.filter fun e => ∃ u : Fin 3 → Fin q, e.1 ∈ S u ∧ tip e ∈ S u
  let Ebdry : Finset (Edge l) := univ \ Eint
  let Hdec : Matrix (Tor l → Bool) (Tor l → Bool) ℝ :=
    (1 / 2 : ℝ) • ∑ e ∈ Eint, (1 - permMat (edgeSwap e))
  have htor_eq : torHam l = (1 / 2 : ℝ) • ∑ e : Edge l,
      ((1 : Matrix (Tor l → Bool) (Tor l → Bool) ℝ) - permMat (edgeSwap e)) := by
    unfold torHam spinHam
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_sub, smul_smul]
    congr 1; congr 1; ring
  have hHdiff : (torState l β * (torHam l - Hdec)).trace ≥ 0 := by
    have hd : torHam l - Hdec = (1 / 2 : ℝ) • ∑ e ∈ Ebdry, (1 - permMat (edgeSwap e)) := by
      rw [htor_eq]; dsimp only [Hdec]; rw [← smul_sub, ← Finset.sum_sdiff (Finset.subset_univ Eint)]
      congr 1; abel
    rw [hd, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum, Matrix.trace_sum]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun e _ =>
      sum_swap_psd e.1 (tip e) (torState l β) (torState_isHermitian l β) (torState_pos l β))
  have hE_dec : (torState l β * Hdec).trace = (q : ℝ) ^ 3 * (cubeState l r hr_le β 0 * cubeHam r).trace := by
    have hpart : Eint = univ.biUnion (fun u : Fin 3 → Fin q =>
        univ.filter (fun e : Edge l => e.1 ∈ S u ∧ tip e ∈ S u)) := by ext e; simp [Eint]
    have hdisj_e : ∀ u ∈ (univ : Finset (Fin 3 → Fin q)), ∀ v ∈ univ, u ≠ v →
        Disjoint (univ.filter fun e : Edge l => e.1 ∈ S u ∧ tip e ∈ S u)
          (univ.filter fun e : Edge l => e.1 ∈ S v ∧ tip e ∈ S v) := fun u _ v _ hne =>
      Finset.disjoint_left.mpr fun e h1 h2 =>
        Finset.disjoint_left.mp (tile_disjoint hr_le u v hne) (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1
    change (torState l β * ((1 / 2 : ℝ) • ∑ e ∈ Eint, (1 - permMat (edgeSwap e)))).trace = _
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum,
      hpart, Finset.sum_biUnion hdisj_e, Finset.mul_sum]
    have hsum_u : ∑ u : Fin 3 → Fin q, (1 / 2 : ℝ) *
        ∑ e ∈ univ.filter (fun e : Edge l => e.1 ∈ S u ∧ tip e ∈ S u),
          (torState l β * (1 - permMat (edgeSwap e))).trace =
        ∑ _u : Fin 3 → Fin q, (cubeState l r hr_le β 0 * cubeHam r).trace :=
      Finset.sum_congr rfl fun u _ => by
        rw [← smul_eq_mul]; exact box_edges_energy hr_le hr_lt hβ (tileOrigin l r u)
    rw [hsum_u, Finset.sum_const, card_univ, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ, nsmul_eq_mul]
    push_cast; rfl
  rw [mul_sub, Matrix.trace_sub] at hHdiff
  linarith

private lemma bdry_ratio_le {r j : ℕ} {β : ℝ} (hβ : 0 ≤ β) (hj : j ≥ 18 * r * r + 18 * r + 10) :
    let l := 2 * j + 1
    let q := (l + 3) / (r + 1)
    β * (9 * (r : ℝ) * (l + 3 : ℝ) ^ 2 + 3 * (l + 3 : ℝ) ^ 3 / (r + 1 : ℝ)) /
      ((q : ℝ) ^ 3 * (r + 1 : ℝ) ^ 3) ≤ 6 * β / (r + 1 : ℝ) := by
  intro l q
  have h1 : 36 * r * r + 36 * r + 24 ≤ l + 3 := by dsimp only [l]; nlinarith
  have h2 : (36 * (r : ℝ) ^ 2 + 36 * (r : ℝ) + 24) ≤ (l + 3 : ℝ) := by
    have h1' : ((36 * r * r + 36 * r + 24 : ℕ) : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h1'; linarith
  have hl_ge : (18 : ℝ) * (r + 1 : ℝ) ^ 2 ≤ (l + 3 : ℝ) := by nlinarith
  have hqr : (l + 3 : ℝ) ≤ (q : ℝ) * (r + 1 : ℝ) + r := by
    have hdiv := Nat.div_add_mod (l + 3) (r + 1)
    have hm := Nat.mod_lt (l + 3) (show 0 < r + 1 by omega)
    have hnat : l + 3 ≤ q * (r + 1) + r := by
      dsimp only [q]; rw [mul_comm] at hdiv; omega
    exact_mod_cast hnat
  have h8 : (l + 3 : ℝ) ≤ (11 / 10 : ℝ) * ((q : ℝ) * (r + 1 : ℝ)) := by
    have : 11 * (r : ℝ) ≤ (l + 3 : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
    linarith
  have hq_pos : 0 < q := Nat.div_pos (by omega) (by omega)
  have hposq : (0 : ℝ) < (q : ℝ) * (r + 1 : ℝ) := by positivity
  have hpow : (l + 3 : ℝ) ^ 3 ≤ (4 / 3 : ℝ) * ((q : ℝ) ^ 3 * (r + 1 : ℝ) ^ 3) := by
    have hp := pow_le_pow_left₀ (by positivity) h8 3
    rw [mul_pow, mul_pow] at hp
    nlinarith [pow_pos hposq 3]
  have hnum : 9 * (r : ℝ) * (l + 3 : ℝ) ^ 2 + 3 * (l + 3 : ℝ) ^ 3 / (r + 1 : ℝ) ≤
      (7 / 2 : ℝ) * (l + 3 : ℝ) ^ 3 / (r + 1 : ℝ) := by
    have h9 : 9 * (r : ℝ) * (l + 3 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * (l + 3 : ℝ) ^ 3 / (r + 1 : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (l + 3 : ℝ)]
    have hcomb : (1 / 2 : ℝ) * (l + 3 : ℝ) ^ 3 / (r + 1 : ℝ) +
        3 * (l + 3 : ℝ) ^ 3 / (r + 1 : ℝ) = (7 / 2 : ℝ) * (l + 3 : ℝ) ^ 3 / (r + 1 : ℝ) := by ring
    linarith
  have hpos_r : (0 : ℝ) < r + 1 := by positivity
  have hpos_d : (0 : ℝ) < (q : ℝ) ^ 3 * (r + 1 : ℝ) ^ 3 := by positivity
  rw [div_le_div_iff₀ hpos_d hpos_r]
  have hcancel : (r + 1 : ℝ) * ((7 / 2 : ℝ) * (l + 3 : ℝ) ^ 3 / (r + 1 : ℝ)) =
      (7 / 2 : ℝ) * (l + 3 : ℝ) ^ 3 := mul_div_cancel₀ _ hpos_r.ne'
  have hmul := mul_le_mul_of_nonneg_left hnum hβ
  nlinarith

private lemma block_spin_upper_tail {β m : ℝ} (hβ : 0 < β) (hm : mag β m) (hm_pos : 0 < m) :
    let η := 2 * m
    ∀ δ : ℝ, 0 < δ → ∀ α : ℝ, 0 < α → ∃ r₀ : ℕ, ∀ r ≥ r₀, ∃ j₀ : ℕ, ∀ j ≥ j₀,
      let l := 2 * j + 1
      ∀ (hr : r ≤ l + 2),
      (∑ k ∈ univ.filter (fun k : Fin (Fintype.card (Cube r) + 1) =>
        (Fintype.card (Cube r) : ℝ) * (η + δ) < (k.val : ℝ)),
        (spinQ (Cube r) k * cubeState l r hr β 0).trace) < α := by
    intro η
    intro δ hδ α hα
    obtain ⟨d, hd, hderiv⟩ := hm.choose_spec.2 (δ / 4) (by linarith)
    set h := d / 4
    have hh_pos : 0 < h := by dsimp only [h]; linarith
    have h2h_pos : 0 < 2 * h := by linarith
    have h2h_lt : 2 * h < d := by dsimp only [h]; linarith
    have hslope : (hm.choose (2 * h) - hm.choose 0) / (2 * h) < m + δ / 4 := by
      linarith [(abs_lt.mp (hderiv (2 * h) h2h_pos h2h_lt)).2]
    have hgap : h * (η + δ) - (hm.choose (2 * h) - hm.choose 0) > h * δ / 2 := by
      have : hm.choose (2 * h) - hm.choose 0 < 2 * h * (m + δ / 4) := by
        linarith [(div_lt_iff₀ h2h_pos).mp hslope]
      dsimp only [η]; linarith
    have hcz0 := cubeZ_tendsto_pressure hβ hm 0 (h * δ / 8) (by positivity)
    have hczh := cubeZ_tendsto_pressure hβ hm (2 * h) (h * δ / 8) (by positivity)
    obtain ⟨r1, hr1⟩ := hcz0
    obtain ⟨r2, hr2⟩ := hczh
    set r₀ := max (max r1 r2) (Nat.ceil (24 * β / (α * h * δ) + 16 / (α * h * δ) + 4) + 1)
    refine ⟨r₀, fun r hr => ?_⟩
    have hr_r1 : r ≥ r1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr
    have hr_r2 : r ≥ r2 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr
    have hr_big : (r + 1 : ℝ) > 24 * β / (α * h * δ) + 16 / (α * h * δ) + 4 := by
      have h1 : Nat.ceil (24 * β / (α * h * δ) + 16 / (α * h * δ) + 4) + 1 ≤ r :=
        le_trans (le_max_right _ _) hr
      have h2 := Nat.le_ceil (24 * β / (α * h * δ) + 16 / (α * h * δ) + 4)
      have h3 : (Nat.ceil (24 * β / (α * h * δ) + 16 / (α * h * δ) + 4) : ℝ) + 1 ≤ r := by
        exact_mod_cast h1
      linarith
    have hgap_r : h * (η + δ) - (cubeZ β (2 * h) r - cubeZ β 0 r) / (r + 1 : ℝ) ^ 3 ≥ h * δ / 4 := by
      have b0 := (abs_lt.mp (hr1 r hr_r1)).1
      have bh := (abs_lt.mp (hr2 r hr_r2)).2
      rw [sub_div]; linarith
    have hlog_bd : (Real.log ((r + 1 : ℝ) ^ 3 + 1) + Real.log 2) / (r + 1 : ℝ) ^ 3 ≤ 4 / (r + 1 : ℝ) := by
      have hpos : 0 < (r + 1 : ℝ) := by positivity
      have hr1_ge : (1 : ℝ) ≤ (r + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
      have h1 : Real.log ((r + 1 : ℝ) ^ 3 + 1) ≤ (r + 1 : ℝ) ^ 2 * 3 := by
        have hle : (r + 1 : ℝ) ^ 3 + 1 ≤ 2 * (r + 1 : ℝ) ^ 3 := by
          have : (1 : ℝ) ≤ (r + 1 : ℝ) ^ 3 := one_le_pow₀ hr1_ge
          linarith
        have h2 : Real.log (2 * (r + 1 : ℝ) ^ 3) = Real.log 2 + 3 * Real.log (r + 1 : ℝ) := by
          rw [Real.log_mul (by norm_num) (pow_pos hpos 3).ne', Real.log_pow]; push_cast; rfl
        have h3 : Real.log (r + 1 : ℝ) ≤ (r + 1 : ℝ) := by linarith [Real.log_le_sub_one_of_pos hpos]
        have h4 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hge4 : (4 : ℝ) < r + 1 := by
          have hnn1 : 0 ≤ 24 * β / (α * h * δ) := by positivity
          have hnn2 : 0 ≤ 16 / (α * h * δ) := by positivity
          linarith
        calc Real.log ((r + 1 : ℝ) ^ 3 + 1)
            ≤ Real.log (2 * (r + 1 : ℝ) ^ 3) := Real.log_le_log (by positivity) hle
          _ = Real.log 2 + 3 * Real.log (r + 1 : ℝ) := h2
          _ ≤ 1 + 3 * (r + 1 : ℝ) := by linarith
          _ ≤ (r + 1 : ℝ) ^ 2 * 3 := by nlinarith
      have h2 : Real.log 2 ≤ (r + 1 : ℝ) ^ 2 := by
        have : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hsq : (1 : ℝ) ≤ (r + 1 : ℝ) ^ 2 := by nlinarith
        linarith
      calc (Real.log ((r + 1 : ℝ) ^ 3 + 1) + Real.log 2) / (r + 1 : ℝ) ^ 3
          ≤ (4 * (r + 1 : ℝ) ^ 2) / (r + 1 : ℝ) ^ 3 :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 4 / (r + 1 : ℝ) := by field_simp
    -- Choose j₀ so that for all l = 2j+1, |E_bdry| / (q^3 (r+1)^3) ≤ 6 / (r+1)
    set j₀ := max r (18 * r * r + 18 * r + 10)
    refine ⟨j₀, fun j hj hr_le => ?_⟩
    set l := 2 * j + 1
    have hjr : r ≤ j := le_trans (le_max_left _ _) hj
    set ρ := cubeState l r hr_le β 0
    have hbm := block_mag_tail_gibbs ρ (cubeHam r)
      (cubeState_isHermitian hr_le β 0) (cubeState_pos hr_le β 0)
      (cubeState_trace hr_le hβ.le 0) (cubeHam_isHermitian r)
      (cubeState_comm_magMat hr_le hβ.le 0) (cubeState_comm_Lsq hr_le hβ.le 0)
      (cubeState_comm_Lp hr_le hβ.le 0) (cubeState_comm_Lm hr_le hβ.le 0)
      (cubeHam_comm_magMat r) (cubeHam_comm_Lsq r)
      (cubeHam_comm_Lp r) (cubeHam_comm_Lm r)
      (η := η) (δ := δ) hβ hh_pos hδ
    have htail : (∑ k ∈ univ.filter (fun k : Fin (Fintype.card (Cube r) + 1) =>
        (Fintype.card (Cube r) : ℝ) * (η + δ) < (k.val : ℝ)),
        (spinQ (Cube r) k * ρ).trace) *
        (h * (η + δ) - (cubeZ β (2 * h) r - cubeZ β 0 r) / (r + 1 : ℝ) ^ 3) ≤
        (negEnt ρ (cubeState_isHermitian hr_le β 0) + β * (ρ * cubeHam r).trace + cubeZ β 0 r) / (r + 1 : ℝ) ^ 3 +
        (Real.log ((r + 1 : ℝ) ^ 3 + 1) + Real.log 2) / (r + 1 : ℝ) ^ 3 := by
      have hN : (Fintype.card (Cube r) : ℝ) = (r + 1 : ℝ) ^ 3 := by
        rw [card_cube]; push_cast; rfl
      have hz0 : Real.log (NormedSpace.exp (-β • cubeHam r)).trace = cubeZ β 0 r := by
        simp [cubeZ, neg_smul]
      have hzh : Real.log (NormedSpace.exp (-β • cubeHam r + (2 * h) • magMat)).trace = cubeZ β (2 * h) r := by
        simp [cubeZ, neg_smul]
      have ht := hbm.2.2.2.2
      dsimp only at ht
      have hdiv : ∀ a : ℝ, a / (Fintype.card (Cube r) : ℝ) = a / (r + 1 : ℝ) ^ 3 :=
        fun a => by rw [hN]
      have hlog : Real.log ((Fintype.card (Cube r) : ℝ) + 1) = Real.log ((r + 1 : ℝ) ^ 3 + 1) := by
        rw [hN]
      rw [hzh, hz0, hlog] at ht
      simp only [hdiv] at ht
      exact ht
    -- Bound relative free energy of ρ via tiling subadditivity
    set q := (l + 3) / (r + 1)
    let S : (Fin 3 → Fin q) → Finset (Tor l) := fun u => boxSet l r (tileOrigin l r u)
    let U : Finset (Tor l) := univ.biUnion S
    let R : Finset (Tor l) := univ \ U
    have hq_pos : 0 < q := Nat.div_pos (by omega) (by omega)
    have hq3_pos : (0 : ℝ) < (q : ℝ) ^ 3 := by positivity
    have hcard_U : U.card = q ^ 3 * (r + 1) ^ 3 := by
      rw [Finset.card_biUnion (fun u _ v _ hne => tile_disjoint hr_le u v hne)]
      rw [Finset.sum_congr rfl fun u _ => card_boxSet hr_le (tileOrigin l r u)]
      simp [Finset.sum_const, Fintype.card_pi, Fintype.card_fin]; rfl
    have hcard_R : R.card = Vol l - q ^ 3 * (r + 1) ^ 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), card_univ, card_tor, hcard_U]
    have hsub := negEnt_partition_subadd univ S (fun u _ v _ hne => tile_disjoint hr_le u v hne)
      (torState l β) (torState_isHermitian l β) (torState_pos l β) (torState_trace l hβ.le)
    have hent_R : -((R.card : ℝ) * Real.log 2) ≤
        negEnt (ptr R (torState l β)) (ptr_isHermitian R _ (torState_isHermitian l β)) := by
      have h := negEnt_ge_neg_log_card (ptr R (torState l β))
        (ptr_isHermitian R _ (torState_isHermitian l β))
        (ptr_posSemidef R _ (torState_isHermitian l β) (torState_pos l β))
        ((ptr_trace R _).trans (torState_trace l hβ.le))
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Nat.cast_pow, Nat.cast_ofNat,
        Real.log_pow] at h
      exact h
    have hent_sum : ∑ u : Fin 3 → Fin q,
        negEnt (ptr (S u) (torState l β)) (ptr_isHermitian _ _ (torState_isHermitian l β)) =
        (q : ℝ) ^ 3 * negEnt ρ (cubeState_isHermitian hr_le β 0) := by
      have he : ∀ u : Fin 3 → Fin q,
          negEnt (ptr (S u) (torState l β)) (ptr_isHermitian _ _ (torState_isHermitian l β)) =
          negEnt ρ (cubeState_isHermitian hr_le β 0) := fun u => by
        rw [← cubeState_negEnt_eq hr_le hβ.le (tileOrigin l r u)]
        have hce := cubeState_eq_zero hr_le β (tileOrigin l r u)
        exact (show ∀ A B (hA : A.IsHermitian) (hB : B.IsHermitian), A = B → negEnt A hA = negEnt B hB
          from fun _ _ _ _ h => by subst h; rfl) _ _ _ _ hce
      simp_rw [he, Finset.sum_const, card_univ, Fintype.card_pi, Fintype.card_fin,
        Finset.prod_const, Finset.card_univ, nsmul_eq_mul]
      push_cast; rfl
    have hE_le : (q : ℝ) ^ 3 * (ρ * cubeHam r).trace ≤ (torState l β * torHam l).trace :=
      block_energy_le hr_le (by have := le_trans (le_max_right _ _) hj; omega) hβ.le
    have hgibbs := torState_gibbs_eq l β
    obtain ⟨hlo_Z, _, hrem_bd, hbdry_bd⟩ := free_cube_bounds hr_le hβ.le 0
    simp only [zero_smul, add_zero, zero_div, Real.cosh_zero, mul_one] at hlo_Z
    have hrel_le : (negEnt ρ (cubeState_isHermitian hr_le β 0) + β * (ρ * cubeHam r).trace +
        cubeZ β 0 r) / (r + 1 : ℝ) ^ 3 ≤
        β * (9 * (r : ℝ) * (l + 3 : ℝ) ^ 2 + 3 * (l + 3 : ℝ) ^ 3 / (r + 1 : ℝ)) /
        ((q : ℝ) ^ 3 * (r + 1 : ℝ) ^ 3) := by
      have h1 : (q : ℝ) ^ 3 * (negEnt ρ (cubeState_isHermitian hr_le β 0) +
          β * (ρ * cubeHam r).trace + cubeZ β 0 r) ≤
          β * (9 * (r : ℝ) * (l + 3 : ℝ) ^ 2 + 3 * (l + 3 : ℝ) ^ 3 / (r + 1 : ℝ)) := by
        rw [hcard_R] at hent_R
        have hsub' : (q : ℝ) ^ 3 * negEnt ρ (cubeState_isHermitian hr_le β 0) +
            negEnt (ptr R (torState l β)) (ptr_isHermitian R _ (torState_isHermitian l β)) ≤
            negEnt (torState l β) (torState_isHermitian l β) := by
          rw [← hent_sum]; exact hsub
        have hβE : (q : ℝ) ^ 3 * (β * (ρ * cubeHam r).trace) ≤ β * (torState l β * torHam l).trace := by
          rw [← mul_assoc, mul_comm ((q : ℝ) ^ 3), mul_assoc]
          exact mul_le_mul_of_nonneg_left hE_le hβ.le
        have hβb : β * ((3 * (Vol l - q ^ 3 * (r + 1) ^ 3) + q ^ 3 * (3 * (r + 1) ^ 2) : ℕ) : ℝ) ≤
            β * (9 * (r : ℝ) * (l + 3 : ℝ) ^ 2 + 3 * (l + 3 : ℝ) ^ 3 / (r + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hbdry_bd hβ.le
        have halg : ∀ (Q eρ eR eT Eρ ET Zc Zt Rl2 b1 b2 : ℝ),
            Q * eρ + eR ≤ eT → -Rl2 ≤ eR → Q * Eρ ≤ ET →
            eT + ET + Zt = 0 → Q * Zc + Rl2 - b1 ≤ Zt → b1 ≤ b2 →
            Q * (eρ + Eρ + Zc) ≤ b2 := fun _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 => by
          linarith only [h1, h2, h3, h4, h5, h6]
        have hsub'' : (q : ℝ) ^ 3 * negEnt ρ (cubeState_isHermitian hr_le β 0) +
            negEnt (ptr R (torState l β)) (ptr_isHermitian R _ (torState_isHermitian l β)) ≤
            negEnt (torState l β) (torState_isHermitian l β) := hsub'
        exact halg ((q : ℝ) ^ 3)
          (negEnt ρ (cubeState_isHermitian hr_le β 0))
          (negEnt (ptr R (torState l β)) (ptr_isHermitian R _ (torState_isHermitian l β)))
          (negEnt (torState l β) (torState_isHermitian l β))
          (β * (ρ * cubeHam r).trace)
          (β * (torState l β * torHam l).trace)
          (cubeZ β 0 r)
          (Real.log (NormedSpace.exp ((-β) • torHam l)).trace)
          (((Vol l - q ^ 3 * (r + 1) ^ 3 : ℕ) : ℝ) * Real.log 2)
          (β * ((3 * (Vol l - q ^ 3 * (r + 1) ^ 3) + q ^ 3 * (3 * (r + 1) ^ 2) : ℕ) : ℝ))
          (β * (9 * (r : ℝ) * (l + 3 : ℝ) ^ 2 + 3 * (l + 3 : ℝ) ^ 3 / (r + 1 : ℝ)))
          hsub'' hent_R hβE hgibbs hlo_Z hβb
      have hpos3 : (0 : ℝ) < (r + 1 : ℝ) ^ 3 := pow_pos (by linarith [Nat.cast_nonneg (α := ℝ) r]) 3
      have hposq : (0 : ℝ) < (q : ℝ) ^ 3 := pow_pos (by exact_mod_cast hq_pos) 3
      rw [div_le_div_iff₀ hpos3 (mul_pos hposq hpos3)]
      have h1' : (negEnt ρ (cubeState_isHermitian hr_le β 0) + β * (ρ * cubeHam r).trace + cubeZ β 0 r) *
          ((q : ℝ) ^ 3 * (r + 1 : ℝ) ^ 3) =
          ((q : ℝ) ^ 3 * (negEnt ρ (cubeState_isHermitian hr_le β 0) + β * (ρ * cubeHam r).trace + cubeZ β 0 r)) *
          (r + 1 : ℝ) ^ 3 := by ring
      rw [h1']
      exact mul_le_mul_of_nonneg_right h1 hpos3.le
    have hbdry_6 : β * (9 * (r : ℝ) * (l + 3 : ℝ) ^ 2 + 3 * (l + 3 : ℝ) ^ 3 / (r + 1 : ℝ)) /
        ((q : ℝ) ^ 3 * (r + 1 : ℝ) ^ 3) ≤ 6 * β / (r + 1 : ℝ) :=
      bdry_ratio_le hβ.le (le_trans (le_max_right _ _) hj)
    have hRHS_lt : (negEnt ρ (cubeState_isHermitian hr_le β 0) + β * (ρ * cubeHam r).trace +
        cubeZ β 0 r) / (r + 1 : ℝ) ^ 3 +
        (Real.log ((r + 1 : ℝ) ^ 3 + 1) + Real.log 2) / (r + 1 : ℝ) ^ 3 < α * (h * δ / 4) := by
      have hsum : (6 * β + 4) / (r + 1 : ℝ) < α * h * δ / 4 := by
        rw [div_lt_iff₀ (by positivity)]
        have : 24 * β / (α * h * δ) + 16 / (α * h * δ) < (r + 1 : ℝ) := by linarith
        have hmul := (div_lt_iff₀ (by positivity)).mp
          (show (24 * β + 16) / (α * h * δ) < (r + 1 : ℝ) by rwa [add_div])
        linarith
      calc _ ≤ 6 * β / (r + 1 : ℝ) + 4 / (r + 1 : ℝ) := add_le_add (hrel_le.trans hbdry_6) hlog_bd
        _ = (6 * β + 4) / (r + 1 : ℝ) := by ring
        _ < α * (h * δ / 4) := by linarith
    have hp_nn : 0 ≤ ∑ k ∈ univ.filter (fun k : Fin (Fintype.card (Cube r) + 1) =>
        (Fintype.card (Cube r) : ℝ) * (η + δ) < (k.val : ℝ)), (spinQ (Cube r) k * ρ).trace :=
      Finset.sum_nonneg fun k _ => hbm.1 k
    have hfin : (∑ k ∈ univ.filter (fun k : Fin (Fintype.card (Cube r) + 1) =>
        (Fintype.card (Cube r) : ℝ) * (η + δ) < (k.val : ℝ)), (spinQ (Cube r) k * ρ).trace) * (h * δ / 4) <
        α * (h * δ / 4) := lt_of_le_of_lt
          ((mul_le_mul_of_nonneg_left hgap_r hp_nn).trans htail) hRHS_lt
    exact lt_of_mul_lt_mul_right hfin (by positivity : (0 : ℝ) ≤ h * δ / 4)

private lemma block_spin_Y_conc {β m : ℝ} (hβ : 0 < β) (hm : mag β m) (hm_pos : 0 < m)
    (hsat : Tendsto (fun j : ℕ => av (2 * j + 1) β 0
      (fun σ => (∑ x : Tor (2 * j + 1), (len σ x : ℝ)) / (Vol (2 * j + 1) : ℝ) ^ 2))
      atTop (nhds ((2 * m) ^ 2 / 3))) :
    let η := 2 * m
    ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℕ, ∀ r ≥ r₀, ∃ j₀ : ℕ, ∀ j ≥ j₀,
      let l := 2 * j + 1
      ∀ (hr : r ≤ l + 2),
      (∑ k ∈ univ.filter (fun k : Fin (Fintype.card (Cube r) + 1) =>
        ε < |(k.val : ℝ) / (Fintype.card (Cube r) : ℝ) - η|),
        (spinQ (Cube r) k * cubeState l r hr β 0).trace) < ε := by
    intro η
    have hη_pos : 0 < η := by positivity
    have hη_le1 : η ≤ 1 := eta_le_one hβ hm
    have hLsq_lower := block_spin_Lsq_lower hβ hm hm_pos hsat
    have hupper_tail := block_spin_upper_tail hβ hm hm_pos
    intro ε hε
    set δ := min (ε / 4) (ε ^ 2 * η / 16)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
    set α := min (ε / 2) (ε ^ 2 * η / 16)
    have hα_pos : 0 < α := lt_min (by linarith) (by positivity)
    obtain ⟨r1, hr1⟩ := hupper_tail δ hδ_pos α hα_pos
    obtain ⟨r2, hr2⟩ := hLsq_lower (ε ^ 2 * η / 8) (by positivity)
    refine ⟨max (max r1 r2) (Nat.ceil (16 / (ε ^ 2 * η)) + 1), fun r hr => ?_⟩
    obtain ⟨j1, hj1⟩ := hr1 r (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr)
    obtain ⟨j2, hj2⟩ := hr2 r (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr)
    refine ⟨max j1 j2, fun j hj hr_le => ?_⟩
    set l := 2 * j + 1
    set ρ := cubeState l r hr_le β 0
    have hbm := block_mag_tail_gibbs ρ (cubeHam r)
      (cubeState_isHermitian hr_le β 0) (cubeState_pos hr_le β 0)
      (cubeState_trace hr_le hβ.le 0) (cubeHam_isHermitian r)
      (cubeState_comm_magMat hr_le hβ.le 0) (cubeState_comm_Lsq hr_le hβ.le 0)
      (cubeState_comm_Lp hr_le hβ.le 0) (cubeState_comm_Lm hr_le hβ.le 0)
      (cubeHam_comm_magMat r) (cubeHam_comm_Lsq r)
      (cubeHam_comm_Lp r) (cubeHam_comm_Lm r)
      (η := η) (δ := δ) hβ (by norm_num : (0 : ℝ) < 1) hδ_pos
    set p : Fin (Fintype.card (Cube r) + 1) → ℝ := fun k => (spinQ (Cube r) k * ρ).trace
    have hp_nn : ∀ k, 0 ≤ p k := hbm.1
    have hp_sum : ∑ k, p k = 1 := hbm.2.1
    set N : ℝ := (Fintype.card (Cube r) : ℝ)
    have hN_eq : N = (r + 1 : ℝ) ^ 3 := by dsimp only [N]; rw [card_cube]; push_cast; rfl
    have hN_pos : 0 < N := by rw [hN_eq]; positivity
    have hup : ∑ k ∈ univ.filter (fun k : Fin (Fintype.card (Cube r) + 1) =>
        η + δ < (k.val : ℝ) / N), p k < α := by
      have heq : (univ.filter fun k : Fin (Fintype.card (Cube r) + 1) => η + δ < (k.val : ℝ) / N) =
          univ.filter fun k : Fin (Fintype.card (Cube r) + 1) => N * (η + δ) < (k.val : ℝ) := by
        ext k; simp [lt_div_iff₀ hN_pos, mul_comm]
      rw [heq]; exact hj1 j (le_trans (le_max_left _ _) hj) hr_le
    have hlo_sq : η ^ 2 - ε ^ 2 * η / 8 ≤ ∑ k, ((k.val : ℝ) / N) ^ 2 * p k + 2 / N := by
      have h2 := hj2 j (le_trans (le_max_right _ _) hj) hr_le
      have hL := hbm.2.2.2.1
      have h4L : (4 / N ^ 2) * (Lsq (Cube r) * ρ).trace =
          ∑ k, ((k.val : ℝ) / N) ^ 2 * p k + (2 / N) * ∑ k, ((k.val : ℝ) / N) * p k := by
        rw [hL, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by field_simp
      have hY1 : ∑ k, ((k.val : ℝ) / N) * p k ≤ 1 := by
        calc ∑ k, ((k.val : ℝ) / N) * p k
            ≤ ∑ k, (1 : ℝ) * p k := Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_right ((div_le_one hN_pos).mpr (by
                change (k.val : ℝ) ≤ (Fintype.card (Cube r) : ℝ)
                exact_mod_cast Nat.lt_succ_iff.mp k.isLt)) (hp_nn k)
          _ = 1 := by simp [hp_sum]
      rw [Matrix.trace_mul_comm] at h4L
      rw [show (r + 1 : ℝ) ^ 6 = N ^ 2 by rw [hN_eq]; ring] at h2
      linarith [mul_le_mul_of_nonneg_left hY1 (by positivity : (0 : ℝ) ≤ 2 / N)]
    have h2N : 2 / N ≤ ε ^ 2 * η / 8 := by
      have hr3 : (r + 1 : ℝ) ≥ 16 / (ε ^ 2 * η) := by
        have h1 : Nat.ceil (16 / (ε ^ 2 * η)) + 1 ≤ r := le_trans (le_max_right _ _) hr
        have h2 := Nat.le_ceil (16 / (ε ^ 2 * η))
        have h3 : (Nat.ceil (16 / (ε ^ 2 * η)) : ℝ) + 1 ≤ r := by exact_mod_cast h1
        linarith
      have hNge : N ≥ (r + 1 : ℝ) := by
        rw [hN_eq]; nlinarith [sq_nonneg (r + 1 : ℝ), show (1 : ℝ) ≤ r + 1 by linarith]
      have : 2 / N ≤ 2 / (r + 1 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hNge
      have : 2 / (r + 1 : ℝ) ≤ ε ^ 2 * η / 8 := by
        rw [div_le_iff₀ (by positivity)]
        have := (div_le_iff₀ (by positivity)).mp hr3
        linarith
      linarith
    set Ahi := univ.filter fun k : Fin (Fintype.card (Cube r) + 1) => η + δ < (k.val : ℝ) / N
    set Alo := univ.filter fun k : Fin (Fintype.card (Cube r) + 1) => (k.val : ℝ) / N < η - ε
    have hlo_prob : ∑ k ∈ Alo, p k < ε / 2 := by
      have hbound : ∑ k, (((k.val : ℝ) / N) ^ 2 - η ^ 2) * p k ≤
          -(ε * η) * (∑ k ∈ Alo, p k) + 2 * δ + ∑ k ∈ Ahi, p k := by
        have hpt : ∀ k : Fin (Fintype.card (Cube r) + 1),
            (((k.val : ℝ) / N) ^ 2 - η ^ 2) * p k ≤
            (if k ∈ Alo then -(ε * η) * p k else 0) +
            2 * δ * p k +
            (if k ∈ Ahi then p k else 0) := by
          intro k
          set y := (k.val : ℝ) / N
          have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg _) hN_pos.le
          have hy1 : y ≤ 1 := (div_le_one hN_pos).mpr (by
            change (k.val : ℝ) ≤ (Fintype.card (Cube r) : ℝ)
            exact_mod_cast Nat.lt_succ_iff.mp k.isLt)
          by_cases h1 : k ∈ Alo
          · have hlt : y < η - ε := (mem_filter.mp h1).2
            have hy_sq : y ^ 2 - η ^ 2 ≤ -(ε * η) := by nlinarith [hy0, hlt, hη_pos]
            have h2 : k ∉ Ahi := fun h => by have := (mem_filter.mp h).2; linarith
            simp only [h1, h2, ite_true, ite_false, add_zero]
            exact mul_le_mul_of_nonneg_right hy_sq (hp_nn k) |>.trans (by linarith [mul_nonneg (show 0 ≤ 2 * δ by positivity) (hp_nn k)])
          · by_cases h2 : k ∈ Ahi
            · simp only [h1, h2, ite_false, ite_true, zero_add]
              have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy0, hy1]
              have hdiff : y ^ 2 - η ^ 2 ≤ 1 := by nlinarith [sq_nonneg η]
              exact (mul_le_mul_of_nonneg_right hdiff (hp_nn k)).trans (by linarith [mul_nonneg (show 0 ≤ 2 * δ by positivity) (hp_nn k)])
            · simp only [h1, h2, ite_false, zero_add, add_zero]
              have hle : y ≤ η + δ := by
                by_contra hgt; push Not at hgt; exact h2 (mem_filter.mpr ⟨mem_univ k, hgt⟩)
              have hdiff : y ^ 2 - η ^ 2 ≤ 2 * δ := by
                have hηd : y + η ≤ 2 + δ := by linarith [hη_le1]
                have hf : y ^ 2 - η ^ 2 = (y - η) * (y + η) := by ring
                rw [hf]
                have : (y - η) * (y + η) ≤ δ * (2 + δ) := by
                  by_cases hs : y - η ≤ 0
                  · exact (mul_nonpos_of_nonpos_of_nonneg hs (by linarith [hy0, hη_pos])).trans (by positivity)
                  · exact mul_le_mul (by linarith) hηd (by linarith [hy0, hη_pos]) hδ_pos.le
                nlinarith [min_le_left (ε / 4) (ε ^ 2 * η / 16), hδ_pos]
              exact mul_le_mul_of_nonneg_right hdiff (hp_nn k)
        calc ∑ k, (((k.val : ℝ) / N) ^ 2 - η ^ 2) * p k
            ≤ ∑ k, ((if k ∈ Alo then -(ε * η) * p k else 0) + 2 * δ * p k +
                (if k ∈ Ahi then p k else 0)) := Finset.sum_le_sum fun k _ => hpt k
          _ = -(ε * η) * (∑ k ∈ Alo, p k) + 2 * δ + ∑ k ∈ Ahi, p k := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
                ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.mul_sum, ← Finset.mul_sum,
                hp_sum, mul_one]
              simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hsub : ∑ k, (((k.val : ℝ) / N) ^ 2 - η ^ 2) * p k =
          (∑ k, ((k.val : ℝ) / N) ^ 2 * p k) - η ^ 2 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum, mul_one]
      rw [hsub] at hbound
      have hδ_le : 2 * δ ≤ ε ^ 2 * η / 8 := by linarith [min_le_right (ε / 4) (ε ^ 2 * η / 16)]
      have hα_le : α ≤ ε ^ 2 * η / 16 := min_le_right _ _
      have hmul : ε * η * (∑ k ∈ Alo, p k) < ε * η * (ε / 2) := by
        nlinarith [show 0 < ε * η by positivity]
      exact lt_of_mul_lt_mul_left hmul (by positivity)
    have hsub_err : univ.filter (fun k : Fin (Fintype.card (Cube r) + 1) =>
        ε < |(k.val : ℝ) / N - η|) ⊆ Alo ∪ Ahi := by
      intro k hk; have habs := (mem_filter.mp hk).2
      rw [mem_union]
      rcases lt_abs.mp habs with h1 | h2
      · right; refine mem_filter.mpr ⟨mem_univ k, ?_⟩
        linarith [min_le_left (ε / 4) (ε ^ 2 * η / 16)]
      · left; exact mem_filter.mpr ⟨mem_univ k, by linarith⟩
    calc ∑ k ∈ univ.filter (fun k : Fin (Fintype.card (Cube r) + 1) =>
          ε < |(k.val : ℝ) / N - η|), p k
        ≤ ∑ k ∈ Alo ∪ Ahi, p k := Finset.sum_le_sum_of_subset_of_nonneg hsub_err fun k _ _ => hp_nn k
      _ ≤ (∑ k ∈ Alo, p k) + ∑ k ∈ Ahi, p k := by
          have hui := Finset.sum_union_inter (s₁ := Alo) (s₂ := Ahi) (f := p)
          linarith [Finset.sum_nonneg fun k (_ : k ∈ Alo ∩ Ahi) => hp_nn k]
      _ < ε / 2 + ε / 2 := add_lt_add hlo_prob (lt_of_lt_of_le hup (min_le_left _ _))
      _ = ε := by ring

theorem block_spin_conc {β m : ℝ} (hβ : 0 < β) (hm : mag β m) (hm_pos : 0 < m)
    (hsat : Tendsto (fun j : ℕ => av (2 * j + 1) β 0
      (fun σ => (∑ x : Tor (2 * j + 1), (len σ x : ℝ)) / (Vol (2 * j + 1) : ℝ) ^ 2))
      atTop (nhds ((2 * m) ^ 2 / 3))) :
    let η := 2 * m
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℕ, ∀ r ≥ r₀, ∃ j₀ : ℕ, ∀ j ≥ j₀,
      let l := 2 * j + 1
      ∀ (hr : r ≤ l + 2),
      let ρ := cubeState l r hr β 0
      (∑ k ∈ univ.filter (fun k : Fin (Fintype.card (Cube r) + 1) =>
        ε < |(k.val : ℝ) / (Fintype.card (Cube r) : ℝ) - η|),
        (spinQ (Cube r) k * ρ).trace) < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℕ, ∀ r ≥ r₀, ∃ j₀ : ℕ, ∀ j ≥ j₀,
      let l := 2 * j + 1
      ∀ (hr : r ≤ l + 2),
      |(4 / (r + 1 : ℝ) ^ 6) * (cubeState l r hr β 0 * Lsq (Cube r)).trace - η ^ 2| < ε) := by
  intro η
  have hη_pos : 0 < η := by positivity
  have hη_le1 : η ≤ 1 := eta_le_one hβ hm
  have hLsq_lower := block_spin_Lsq_lower hβ hm hm_pos hsat
  have hY_conc := block_spin_Y_conc hβ hm hm_pos hsat
  refine ⟨hY_conc, fun ε hε => ?_⟩
  set δ := min (ε / 8) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  obtain ⟨r1, hr1⟩ := hY_conc δ hδ_pos
  obtain ⟨r2, hr2⟩ := hLsq_lower (ε / 2) (by linarith)
  refine ⟨max (max r1 r2) (Nat.ceil (4 / ε) + 1), fun r hr => ?_⟩
  obtain ⟨j1, hj1⟩ := hr1 r (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr)
  obtain ⟨j2, hj2⟩ := hr2 r (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr)
  refine ⟨max j1 j2, fun j hj hr_le => ?_⟩
  set l := 2 * j + 1
  set ρ := cubeState l r hr_le β 0
  have hbm := block_mag_tail_gibbs ρ (cubeHam r)
    (cubeState_isHermitian hr_le β 0) (cubeState_pos hr_le β 0)
    (cubeState_trace hr_le hβ.le 0) (cubeHam_isHermitian r)
    (cubeState_comm_magMat hr_le hβ.le 0) (cubeState_comm_Lsq hr_le hβ.le 0)
    (cubeState_comm_Lp hr_le hβ.le 0) (cubeState_comm_Lm hr_le hβ.le 0)
    (cubeHam_comm_magMat r) (cubeHam_comm_Lsq r)
    (cubeHam_comm_Lp r) (cubeHam_comm_Lm r)
    (η := η) (δ := δ) hβ (by norm_num : (0 : ℝ) < 1) hδ_pos
  set p : Fin (Fintype.card (Cube r) + 1) → ℝ := fun k => (spinQ (Cube r) k * ρ).trace
  set N : ℝ := (Fintype.card (Cube r) : ℝ)
  have hN_eq : N = (r + 1 : ℝ) ^ 3 := by dsimp only [N]; rw [card_cube]; push_cast; rfl
  have hN_pos : 0 < N := by rw [hN_eq]; positivity
  have h4L : (4 / (r + 1 : ℝ) ^ 6) * (ρ * Lsq (Cube r)).trace =
      ∑ k, ((k.val : ℝ) / N) ^ 2 * p k + (2 / N) * ∑ k, ((k.val : ℝ) / N) * p k := by
    rw [Matrix.trace_mul_comm, hbm.2.2.2.1, show (r + 1 : ℝ) ^ 6 = N ^ 2 by rw [hN_eq]; ring,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by field_simp
  have hbad := hj1 j (le_trans (le_max_left _ _) hj) hr_le
  have hupper : ∑ k, ((k.val : ℝ) / N) ^ 2 * p k < η ^ 2 + ε / 2 := by
    set Bbad := univ.filter fun k : Fin (Fintype.card (Cube r) + 1) => δ < |(k.val : ℝ) / N - η|
    have hpt : ∀ k : Fin (Fintype.card (Cube r) + 1),
        ((k.val : ℝ) / N) ^ 2 * p k ≤ (η ^ 2 + 3 * δ) * p k + (if k ∈ Bbad then p k else 0) := by
      intro k
      set y := (k.val : ℝ) / N
      have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg _) hN_pos.le
      have hy1 : y ≤ 1 := (div_le_one hN_pos).mpr (by
        change (k.val : ℝ) ≤ (Fintype.card (Cube r) : ℝ)
        exact_mod_cast Nat.lt_succ_iff.mp k.isLt)
      by_cases hk : k ∈ Bbad
      · simp only [hk, ite_true]
        have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy0, hy1]
        have hle1 : y ^ 2 * p k ≤ 1 * p k := mul_le_mul_of_nonneg_right hy2 (hbm.1 k)
        have hnn : 0 ≤ (η ^ 2 + 3 * δ) * p k := mul_nonneg (by positivity) (hbm.1 k)
        linarith
      · simp only [hk, ite_false, add_zero]
        have habs : |y - η| ≤ δ := by
          by_contra hgt; push Not at hgt; exact hk (mem_filter.mpr ⟨mem_univ k, hgt⟩)
        have : y ≤ η + δ := by linarith [(abs_le.mp habs).2]
        have hsq : y ^ 2 ≤ η ^ 2 + 3 * δ := by
          have : y ^ 2 ≤ (η + δ) ^ 2 := pow_le_pow_left₀ hy0 this 2
          nlinarith [hη_le1, min_le_right (ε / 8) (1 / 2)]
        exact mul_le_mul_of_nonneg_right hsq (hbm.1 k)
    have hs := Finset.sum_le_sum fun k (_ : k ∈ univ) => hpt k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hbm.2.1, mul_one, ← Finset.sum_filter] at hs
    have hδ_le : δ ≤ ε / 8 := min_le_left _ _
    have hbad' : ∑ k ∈ Bbad, p k < δ := hbad
    have hBbad_eq : (univ.filter fun a => a ∈ Bbad) = Bbad := by ext a; simp
    rw [hBbad_eq] at hs
    linarith
  have hY1 : ∑ k, ((k.val : ℝ) / N) * p k ≤ 1 := by
    calc ∑ k, ((k.val : ℝ) / N) * p k
        ≤ ∑ k, (1 : ℝ) * p k := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right ((div_le_one hN_pos).mpr (by
            change (k.val : ℝ) ≤ (Fintype.card (Cube r) : ℝ)
            exact_mod_cast Nat.lt_succ_iff.mp k.isLt)) (hbm.1 k)
      _ = 1 := by simp [hbm.2.1]
  have h2N : 2 / N < ε / 2 := by
    have hr1' : 4 / ε < (r + 1 : ℝ) := by
      have h1 : Nat.ceil (4 / ε) + 1 ≤ r := le_trans (le_max_right _ _) hr
      have h2 := Nat.le_ceil (4 / ε)
      have h3 : (Nat.ceil (4 / ε) : ℝ) + 1 ≤ r := by exact_mod_cast h1
      linarith
    have hNge : (r + 1 : ℝ) ≤ N := by
      rw [hN_eq]; nlinarith [sq_nonneg (r + 1 : ℝ), show (1 : ℝ) ≤ r + 1 by linarith]
    calc 2 / N ≤ 2 / (r + 1 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hNge
      _ < ε / 2 := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ hε).mp hr1'; linarith
  have hlo := hj2 j (le_trans (le_max_right _ _) hj) hr_le
  rw [abs_lt]; constructor
  · linarith [hlo]
  · linarith [mul_le_mul_of_nonneg_left hY1 (by positivity : (0 : ℝ) ≤ 2 / N)]

theorem block_spin_Z9 {β m : ℝ} (hβ : 0 < β) (hm : mag β m) (hm_pos : 0 < m)
    (hsat : Tendsto (fun j : ℕ => av (2 * j + 1) β 0
      (fun σ => (∑ x : Tor (2 * j + 1), (len σ x : ℝ)) / (Vol (2 * j + 1) : ℝ) ^ 2))
      atTop (nhds ((2 * m) ^ 2 / 3))) :
    ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℕ, ∀ r ≥ r₀, ∃ j₀ : ℕ, ∀ j ≥ j₀,
      let l := 2 * j + 1
      let B := boxSet l r 0
      av l β 0 (fun σ => ∑ C ∈ univ.image (cycSet σ),
        (((C ∩ B).card : ℝ) / (B.card : ℝ) - (C.card : ℝ) / (Vol l : ℝ)) ^ 2) < ε := by
  intro ε hε
  obtain ⟨_, hLsq_B⟩ := block_spin_conc hβ hm hm_pos hsat
  obtain ⟨r₀, hr₀⟩ := hLsq_B (ε / 2) (by linarith)
  have hglob := global_spin_L2 hβ hsat
  obtain ⟨jg, hjg⟩ := eventually_atTop.mp ((tendsto_order.mp hglob).1 ((2 * m) ^ 2 - ε / 2) (by linarith))
  refine ⟨r₀, fun r hr => ?_⟩
  obtain ⟨jb, hjb⟩ := hr₀ r hr
  refine ⟨max (max jg jb) r, fun j hj => ?_⟩
  dsimp only
  set l := 2 * j + 1
  have hr_le : r ≤ l + 2 := by have := le_trans (le_max_right _ _) hj; omega
  rw [cycle_var_eq_Lsq_diff hr_le hβ.le]
  have hb := (abs_lt.mp (hjb j (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hj) hr_le)).2
  have hg := hjg j (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hj)
  linarith

end BlockConc

end FerroODCM
end
