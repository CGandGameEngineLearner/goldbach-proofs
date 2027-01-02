import Mathlib
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.MultiscaleTower
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.HelixRigidity
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.SectorWeights

open scoped Classical BigOperators Matrix ComplexOrder
open Matrix

namespace Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

section QuantumClassical

noncomputable def T_cl (l : ℕ) (f : X l → ℝ) (a : Fin 3) (u : Field l) : ℝ :=
  (V l : ℝ)⁻¹ * ∑ x : X l, f x * u x a

lemma T_cl_one_eq_mZero (l : ℕ) (a : Fin 3) (u : Field l) :
    T_cl l (fun _ => 1) a u = mZero l u a := by
  unfold T_cl mZero; simp

lemma T_cl_fCos_eq_cVec (l : ℕ) (k a : Fin 3) (u : Field l) :
    T_cl l (fCos l k) a u = cVec l u k a := rfl

lemma T_cl_fSin_eq_sVec (l : ℕ) (k a : Fin 3) (u : Field l) :
    T_cl l (fSin l k) a u = sVec l u k a := rfl

lemma T_op_one_eq_L_op (l : ℕ) (a : Fin 3) :
    T_op l (fun _ => 1) a = (((2 / (V l : ℝ) : ℝ) : ℂ)) • L_op l a := by
  unfold T_op L_op spinOp
  simp only [Complex.ofReal_one, one_smul, ← Finset.smul_sum, smul_smul]
  congr 1; push_cast; ring

lemma T_op_list_expand (l : ℕ) : ∀ (k : ℕ) (f : Fin k → X l → ℝ) (a : Fin k → Fin 3),
    ((List.finRange k).map (fun i => T_op l (f i) (a i))).prod =
      (((V l : ℝ)⁻¹ ^ k : ℝ) : ℂ) •
        ∑ x : Fin k → X l, ((∏ i : Fin k, f i (x i) : ℝ) : ℂ) •
          ((List.finRange k).map (fun i => sigma l (x i) (a i))).prod := by
  intro k
  induction k with
  | zero =>
    intro f a
    simp only [List.finRange_zero, List.map_nil, List.prod_nil, pow_zero, Complex.ofReal_one,
      one_smul, Finset.prod_empty]
    have huniq : (Finset.univ : Finset (Fin 0 → X l)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact Fin.elim0 i
    rw [huniq, Finset.sum_singleton, Fin.prod_univ_zero, Complex.ofReal_one, one_smul]
  | succ k ih =>
    intro f a
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    have htail : ((List.finRange k).map ((fun i => T_op l (f i) (a i)) ∘ Fin.succ)).prod =
        (((V l : ℝ)⁻¹ ^ k : ℝ) : ℂ) •
          ∑ y : Fin k → X l, ((∏ i : Fin k, f i.succ (y i) : ℝ) : ℂ) •
            ((List.finRange k).map (fun i => sigma l (y i) (a i.succ))).prod :=
      ih (fun i => f i.succ) (fun i => a i.succ)
    rw [htail]
    unfold T_op
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, ← pow_succ']
    refine congrArg ((((V l : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) • ·) ?_
    rw [Finset.sum_mul]
    have hmul : ∑ z : X l, ((f 0 z : ℂ) • sigma l z (a 0)) *
        ∑ y : Fin k → X l, ((∏ i : Fin k, f i.succ (y i) : ℝ) : ℂ) •
          ((List.finRange k).map (fun i => sigma l (y i) (a i.succ))).prod =
        ∑ p : X l × (Fin k → X l), ((f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i) : ℝ) : ℂ) •
          (sigma l p.1 (a 0) * ((List.finRange k).map (fun i => sigma l (p.2 i) (a i.succ))).prod) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
    rw [hmul]
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => X l)) _ _ fun p => ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    rfl

lemma T_cl_fin_expand (l : ℕ) (u : Field l) : ∀ (k : ℕ) (f : Fin k → X l → ℝ) (a : Fin k → Fin 3),
    ∏ i : Fin k, T_cl l (f i) (a i) u =
      (V l : ℝ)⁻¹ ^ k * ∑ x : Fin k → X l, (∏ i : Fin k, f i (x i)) * ∏ i : Fin k, u (x i) (a i) := by
  intro k
  induction k with
  | zero =>
    intro f a
    simp only [Finset.prod_empty, pow_zero, one_mul]
    have huniq : (Finset.univ : Finset (Fin 0 → X l)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact Fin.elim0 i
    rw [huniq, Finset.sum_singleton]; simp
  | succ k ih =>
    intro f a
    rw [Fin.prod_univ_succ, ih (fun i => f i.succ) (fun i => a i.succ)]
    unfold T_cl
    rw [show ((V l : ℝ)⁻¹ * ∑ z : X l, f 0 z * u z (a 0)) *
        ((V l : ℝ)⁻¹ ^ k * ∑ y : Fin k → X l, (∏ i : Fin k, f i.succ (y i)) *
          ∏ i : Fin k, u (y i) (a i.succ)) =
        (V l : ℝ)⁻¹ ^ (k + 1) * ((∑ z : X l, f 0 z * u z (a 0)) *
          (∑ y : Fin k → X l, (∏ i : Fin k, f i.succ (y i)) *
            ∏ i : Fin k, u (y i) (a i.succ))) by rw [pow_succ']; ring]
    refine congrArg ((V l : ℝ)⁻¹ ^ (k + 1) * ·) ?_
    rw [Finset.sum_mul]
    have hmul : ∑ z : X l, (f 0 z * u z (a 0)) *
        ∑ y : Fin k → X l, (∏ i : Fin k, f i.succ (y i)) * ∏ i : Fin k, u (y i) (a i.succ) =
        ∑ p : X l × (Fin k → X l), (f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i)) *
          (u p.1 (a 0) * ∏ i : Fin k, u (p.2 i) (a i.succ)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hmul]
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => X l)) _ _ fun p => ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

lemma sigma_list_opNorm_le (l : ℕ) (L : List (X l × Fin 3)) :
    opNorm (L.map (fun xa => sigma l xa.1 xa.2)).prod ≤ 1 := by
  induction L with
  | nil => simp only [List.map_nil, List.prod_nil]; exact opNorm_one_le
  | cons xa L' ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (opNorm_mul_le _ _).trans ((mul_le_mul (sigma_opNorm_le l xa.1 xa.2) ih
      (opNorm_nonneg _) zero_le_one).trans_eq (mul_one _))

lemma sigma_list_isSupportedOn (l : ℕ) (L : List (X l × Fin 3)) :
    IsSupportedOn l (L.map Prod.fst).toFinset (L.map (fun xa => sigma l xa.1 xa.2)).prod := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.toFinset_nil]
    exact isSupportedOn_one l ∅
  | cons xa L' ih =>
    simp only [List.map_cons, List.prod_cons, List.toFinset_cons]
    have h1 : IsSupportedOn l ({xa.1} ∪ (L'.map Prod.fst).toFinset)
        (sigma l xa.1 xa.2 * (L'.map (fun p => sigma l p.1 p.2)).prod) :=
      isSupportedOn_mul (isSupportedOn_sigma l xa.1 xa.2) ih
    exact isSupportedOn_mono (by intro z hz; simpa using hz) h1

lemma sigma_comm_sigmaDot_of_ne (l : ℕ) {x y : X l} (hxy : x ≠ y) (c : Fin 3) (n : Vec3) :
    sigma l y c * sigmaDot l x n = sigmaDot l x n * sigma l y c := by
  unfold sigmaDot
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, sigma_comm_ne l hxy.symm c a]

lemma sigma_list_comm_sigmaDot (l : ℕ) (x : X l) (n : Vec3) (L : List (X l × Fin 3))
    (hx : x ∉ L.map Prod.fst) :
    (L.map (fun xa => sigma l xa.1 xa.2)).prod * sigmaDot l x n =
      sigmaDot l x n * (L.map (fun xa => sigma l xa.1 xa.2)).prod := by
  induction L with
  | nil => simp
  | cons ya L' ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    simp only [List.map_cons, List.prod_cons]
    calc sigma l ya.1 ya.2 * (L'.map (fun p => sigma l p.1 p.2)).prod * sigmaDot l x n
        = sigma l ya.1 ya.2 * ((L'.map (fun p => sigma l p.1 p.2)).prod * sigmaDot l x n) := by
            simp only [mul_assoc]
      _ = sigma l ya.1 ya.2 * (sigmaDot l x n * (L'.map (fun p => sigma l p.1 p.2)).prod) := by
            rw [ih hx.2]
      _ = (sigma l ya.1 ya.2 * sigmaDot l x n) * (L'.map (fun p => sigma l p.1 p.2)).prod := by
            simp only [mul_assoc]
      _ = (sigmaDot l x n * sigma l ya.1 ya.2) * (L'.map (fun p => sigma l p.1 p.2)).prod := by
            rw [sigma_comm_sigmaDot_of_ne l hx.1 ya.2 n]
      _ = sigmaDot l x n * (sigma l ya.1 ya.2 * (L'.map (fun p => sigma l p.1 p.2)).prod) := by
            simp only [mul_assoc]

lemma factorize_sigma_list (l : ℕ) {τ : Mat l} (hτ : IsDensity τ) (n : X l → Vec3)
    (hn : ∀ x, vnormSq (n x) = 1) :
    ∀ (L : List (X l × Fin 3)), (L.map Prod.fst).Nodup →
      ‖qExp τ (L.map (fun xa => sigma l xa.1 xa.2)).prod -
        (L.map (fun xa => (n xa.1 xa.2 : ℂ))).prod‖ ≤
      2 * Real.sqrt 2 * (L.map (fun xa => Real.sqrt (q_site l τ xa.1 (n xa.1)))).sum := by
  intro L
  induction L with
  | nil =>
    intro _
    simp only [List.map_nil, List.prod_nil, List.sum_nil, mul_zero]
    unfold qExp
    rw [Matrix.mul_one, hτ.tr_one, sub_self, norm_zero]
  | cons xa L' ih =>
    intro hnod
    simp only [List.map_cons, List.nodup_cons] at hnod
    simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_add]
    set B : Mat l := (L'.map (fun p => sigma l p.1 p.2)).prod
    set P : ℂ := (L'.map (fun p => (n p.1 p.2 : ℂ))).prod
    have hsplit : qExp τ (sigma l xa.1 xa.2 * B) - (n xa.1 xa.2 : ℂ) * P =
        (qExp τ (sigma l xa.1 xa.2 * B) - (n xa.1 xa.2 : ℂ) * qExp τ B) +
        (n xa.1 xa.2 : ℂ) * (qExp τ B - P) := by ring
    rw [hsplit]
    have htri := norm_add_le (qExp τ (sigma l xa.1 xa.2 * B) - (n xa.1 xa.2 : ℂ) * qExp τ B)
      ((n xa.1 xa.2 : ℂ) * (qExp τ B - P))
    have hn_sq : ∑ c : Fin 3, n xa.1 c ^ 2 = 1 := by
      have h := hn xa.1; unfold vnormSq vdot at h
      exact (Finset.sum_congr rfl fun c _ => sq _).trans h
    have hf1 := factorize_sigma_left l hτ xa.1 hn_sq xa.2 B
      (sigma_list_comm_sigmaDot l xa.1 (n xa.1) L' hnod.1)
    have hB1 : opNorm B ≤ 1 := sigma_list_opNorm_le l L'
    have h1 : ‖qExp τ (sigma l xa.1 xa.2 * B) - (n xa.1 xa.2 : ℂ) * qExp τ B‖ ≤
        2 * Real.sqrt 2 * Real.sqrt (q_site l τ xa.1 (n xa.1)) := by
      refine hf1.trans ?_
      have hm := mul_le_mul_of_nonneg_left hB1 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)
      rw [mul_one] at hm
      exact mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg _)
    have hna : ‖(n xa.1 xa.2 : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hvn : vnorm (n xa.1) = 1 := by unfold vnorm; rw [hn xa.1, Real.sqrt_one]
      exact (abs_coord_le_vnorm (n xa.1) xa.2).trans_eq hvn
    have h2 : ‖(n xa.1 xa.2 : ℂ) * (qExp τ B - P)‖ ≤
        2 * Real.sqrt 2 * (L'.map (fun p => Real.sqrt (q_site l τ p.1 (n p.1)))).sum := by
      rw [norm_mul]
      exact (mul_le_mul hna (ih hnod.2) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    linarith only [htri, h1, h2]

lemma prod_fin_abs_le : ∀ (k : ℕ) (u : Fin k → ℝ) {B : ℝ}, 0 ≤ B →
    (∀ i, |u i| ≤ B) → |∏ i : Fin k, u i| ≤ B ^ k := by
  intro k
  induction k with
  | zero => intro _ _ _ _; simp
  | succ k ih =>
    intro u B hB hu
    rw [Fin.prod_univ_succ, abs_mul, pow_succ']
    exact mul_le_mul (hu 0) (ih (fun i => u i.succ) hB (fun i => hu i.succ)) (abs_nonneg _) hB

lemma prod_fin_diff_le : ∀ (k : ℕ) (u v : Fin k → ℝ),
    (∀ i, |u i| ≤ 1) → (∀ i, |v i| ≤ 1) →
    |∏ i : Fin k, u i - ∏ i : Fin k, v i| ≤ ∑ i : Fin k, |u i - v i| := by
  intro k
  induction k with
  | zero => intro _ _ _ _; simp
  | succ k ih =>
    intro u v hu hv
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hsplit : u 0 * (∏ i : Fin k, u i.succ) - v 0 * (∏ i : Fin k, v i.succ) =
        (u 0 - v 0) * (∏ i : Fin k, u i.succ) + v 0 * ((∏ i : Fin k, u i.succ) - ∏ i : Fin k, v i.succ) := by
      ring
    rw [hsplit]
    have htri := abs_add_le ((u 0 - v 0) * ∏ i : Fin k, u i.succ)
      (v 0 * ((∏ i : Fin k, u i.succ) - ∏ i : Fin k, v i.succ))
    have hpu : |∏ i : Fin k, u i.succ| ≤ 1 :=
      (prod_fin_abs_le k (fun i => u i.succ) zero_le_one (fun i => hu i.succ)).trans_eq (one_pow k)
    have h1 : |(u 0 - v 0) * ∏ i : Fin k, u i.succ| ≤ |u 0 - v 0| := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hpu (abs_nonneg _)).trans_eq (mul_one _)
    have h2 : |v 0 * ((∏ i : Fin k, u i.succ) - ∏ i : Fin k, v i.succ)| ≤
        ∑ i : Fin k, |u i.succ - v i.succ| := by
      rw [abs_mul]
      exact (mul_le_mul (hv 0) (ih (fun i => u i.succ) (fun i => v i.succ)
        (fun i => hu i.succ) (fun i => hv i.succ)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    linarith only [htri, h1, h2]

lemma card_non_injective_mul_le (l k : ℕ) :
    ((Finset.univ : Finset (Fin k → X l)).filter (fun x => ¬ Function.Injective x)).card * V l ≤
      k * k * (V l) ^ k := by
  have hpair_card : ∀ i j : Fin k, i ≠ j →
      ((Finset.univ : Finset (Fin k → X l)).filter (fun x => x i = x j)).card * V l = (V l) ^ k := by
    intro i j hij
    let S : Finset (Fin k → X l) := Finset.univ.filter (fun x => x i = x j)
    let e : (Subtype (fun x : Fin k → X l => x ∈ S) × X l) ≃ (Fin k → X l) :=
      { toFun := fun p => Function.update p.1.1 j (p.1.1 i + p.2)
        invFun := fun z =>
          (⟨Function.update z j (z i), by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [Function.update_of_ne hij, Function.update_self]⟩,
           z j - z i)
        left_inv := fun ⟨⟨x, hx⟩, y⟩ => by
          have hxeq : x i = x j := (Finset.mem_filter.mp hx).2
          ext1
          · apply Subtype.ext; funext m
            dsimp only
            by_cases hmj : m = j
            · subst hmj
              rw [Function.update_self, Function.update_of_ne hij, hxeq]
            · rw [Function.update_of_ne hmj, Function.update_of_ne hmj]
          · dsimp only
            rw [Function.update_self, Function.update_of_ne hij]; abel
        right_inv := fun z => by
          funext m; dsimp only
          by_cases hmj : m = j
          · subst hmj
            rw [Function.update_self, Function.update_of_ne hij]; abel
          · rw [Function.update_of_ne hmj, Function.update_of_ne hmj] }
    have hc := Fintype.card_congr e
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hc
    have hcx : Fintype.card (ZMod (l + 3)) ^ 3 = V l := by unfold V; rw [ZMod.card]
    rw [hcx] at hc
    exact hc
  have hsub : (Finset.univ : Finset (Fin k → X l)).filter (fun x => ¬ Function.Injective x) ⊆
      (Finset.univ.offDiag : Finset (Fin k × Fin k)).biUnion
        (fun ij => (Finset.univ : Finset (Fin k → X l)).filter (fun x => x ij.1 = x ij.2)) := by
    intro x hx
    have hni : ¬ Function.Injective x := (Finset.mem_filter.mp hx).2
    unfold Function.Injective at hni
    push_neg at hni
    rcases hni with ⟨i, j, heq, hne⟩
    refine Finset.mem_biUnion.mpr ⟨(i, j), ?_, ?_⟩
    · simp [Finset.mem_offDiag, hne]
    · simp [heq]
  have hcard1 : ((Finset.univ : Finset (Fin k → X l)).filter (fun x => ¬ Function.Injective x)).card * V l ≤
      (∑ ij ∈ (Finset.univ.offDiag : Finset (Fin k × Fin k)),
        ((Finset.univ : Finset (Fin k → X l)).filter (fun x => x ij.1 = x ij.2)).card) * V l :=
    Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
  rw [Finset.sum_mul] at hcard1
  have hsum_eq : ∑ ij ∈ (Finset.univ.offDiag : Finset (Fin k × Fin k)),
      ((Finset.univ : Finset (Fin k → X l)).filter (fun x => x ij.1 = x ij.2)).card * V l =
      (Finset.univ.offDiag : Finset (Fin k × Fin k)).card * (V l) ^ k := by
    calc _ = ∑ _ij ∈ (Finset.univ.offDiag : Finset (Fin k × Fin k)), (V l) ^ k :=
          Finset.sum_congr rfl fun ij hij => hpair_card ij.1 ij.2 (Finset.mem_offDiag.mp hij).2.2
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have hoff : (Finset.univ.offDiag : Finset (Fin k × Fin k)).card ≤ k * k := by
    have h1 : (Finset.univ.offDiag : Finset (Fin k × Fin k)).card ≤ (Finset.univ : Finset (Fin k × Fin k)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    simpa [Fintype.card_prod, Fintype.card_fin] using h1
  exact hcard1.trans (hsum_eq.le.trans (Nat.mul_le_mul_right _ hoff))

lemma sum_fin_coord_eq (l : ℕ) {k : ℕ} (i : Fin k) (g : X l → ℝ) :
    (V l : ℝ)⁻¹ ^ k * ∑ x : Fin k → X l, g (x i) = (V l : ℝ)⁻¹ * ∑ y : X l, g y := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hVne : (V l : ℝ) ≠ 0 := (V_real_pos l).ne'
    let sw : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i
    let e : (X l × (Fin n → X l)) ≃ (Fin (n + 1) → X l) :=
      (Fin.consEquiv (fun _ : Fin (n + 1) => X l)).trans (Equiv.arrowCongr sw (Equiv.refl (X l)))
    have heval : ∀ p : X l × (Fin n → X l), e p i = p.1 := fun p => by
      simp [e, sw]
    have hsum : ∑ x : Fin (n + 1) → X l, g (x i) = (V l : ℝ) ^ n * ∑ y : X l, g y := by
      rw [← Equiv.sum_comp e]
      simp_rw [heval]
      rw [Fintype.sum_prod_type]
      have hcx : Fintype.card (X l) = V l := card_X_eq_V l
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
        Fintype.card_fin, hcx, nsmul_eq_mul, ← Finset.mul_sum]
      push_cast; rfl
    rw [hsum, pow_succ']
    have hcancel : (V l : ℝ)⁻¹ ^ n * (V l : ℝ) ^ n = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hVne, one_pow]
    calc (V l : ℝ)⁻¹ * (V l : ℝ)⁻¹ ^ n * ((V l : ℝ) ^ n * ∑ y : X l, g y)
        = (V l : ℝ)⁻¹ * ((V l : ℝ)⁻¹ ^ n * (V l : ℝ) ^ n) * ∑ y : X l, g y := by ring
      _ = (V l : ℝ)⁻¹ * ∑ y : X l, g y := by rw [hcancel, mul_one]

lemma abs_n_sub_qExpR_sigma_le (l : ℕ) {ρ : Mat l} (hρ : IsDensity ρ) (x : X l)
    {n : Vec3} (hn : vnormSq n = 1) (a : Fin 3) :
    |n a - qExpR ρ (sigma l x a)| ≤ 2 * Real.sqrt (q_site l ρ x n) := by
  set m : Vec3 := fun c => qExpR ρ (sigma l x c)
  have hm1 : vnormSq m ≤ 1 := qExpR_sigma_normSq_le_one l hρ x
  have hqs : q_site l ρ x n = 1 - vdot n m := q_site_eq_one_sub_vdot l hρ x n
  have hdiff_sq : vnormSq (fun c => n c - m c) = vnormSq n - 2 * vdot n m + vnormSq m := by
    unfold vnormSq vdot
    simp only [Fin.sum_univ_three]; ring
  have hle : vnormSq (fun c => n c - m c) ≤ 2 * q_site l ρ x n := by
    rw [hdiff_sq, hn, hqs]; linarith only [hm1]
  have hsq : |n a - m a| ^ 2 ≤ (2 * Real.sqrt (q_site l ρ x n)) ^ 2 := by
    have h1 : |n a - m a| ^ 2 ≤ vnormSq (fun c => n c - m c) := by
      have hab : |n a - m a| ≤ vnorm (fun c => n c - m c) :=
        abs_coord_le_vnorm (fun c => n c - m c) a
      rw [← vnorm_sq]
      exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    have hqn : 0 ≤ q_site l ρ x n := by
      refine q_site_nonneg l hρ x ?_
      have h := hn; unfold vnormSq vdot at h
      exact (Finset.sum_congr rfl fun c _ => sq _).trans h
    rw [mul_pow, Real.sq_sqrt hqn]
    linarith only [h1, hle, hqn]
  nlinarith only [hsq, abs_nonneg (n a - m a), Real.sqrt_nonneg (q_site l ρ x n)]

theorem qExpR_T_op_fin_approx {l : ℕ} {τ : Mat l} (hτ : IsDensity τ)
    {Ω0 : Type} [Fintype Ω0] (E0 : Ensemble l Ω0)
    (n0 : Ω0 → X l → Vec3) (mBar : Ω0 → Field l)
    (hn0 : ∀ ω0 x, vnormSq (n0 ω0 x) = 1) (hmBar : ∀ ω0 x, vnorm (mBar ω0 x) ≤ 1)
    {Q_bd δ_m δ_s : ℝ} (hQ_nn : 0 ≤ Q_bd) (hδm_nn : 0 ≤ δ_m) (hδs_nn : 0 ≤ δ_s)
    (hQ : ∑ ω0 : Ω0, E0.prob ω0 * ∑ x : X l, q_site l (E0.state ω0) x (n0 ω0 x) ≤ (V l : ℝ) * Q_bd)
    (hdrift : ∀ ω0 x c, 0 < E0.prob ω0 → |mBar ω0 x c - qExpR (E0.state ω0) (sigma l x c)| ≤ δ_m)
    (hsupp : ∀ (S : Finset (X l)) (A : Mat l), IsSupportedOn l S A →
      |E0.avgExpR A - qExpR τ A| ≤ 136 * (4 : ℝ) ^ S.card * (S.card : ℝ) ^ 2 * opNorm A * δ_s)
    (k : ℕ) (f : Fin k → X l → ℝ) (hf : ∀ i x, |f i x| ≤ 2) (a : Fin k → Fin 3) :
    |qExpR τ ((List.finRange k).map (fun i => T_op l (f i) (a i))).prod -
      ∑ ω0 : Ω0, E0.prob ω0 * ∏ i : Fin k, T_cl l (f i) (a i) (mBar ω0)| ≤
      (2 : ℝ) ^ k * (136 * (4 : ℝ) ^ k * (k : ℝ) ^ 2 * δ_s + 2 * (k : ℝ) ^ 2 / (V l : ℝ) +
        5 * (k : ℝ) * Real.sqrt Q_bd + (k : ℝ) * δ_m) := by
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hVinv_nn : 0 ≤ (V l : ℝ)⁻¹ ^ k := pow_nonneg (inv_nonneg.mpr hVpos.le) k
  set sigProd : (Fin k → X l) → Mat l := fun x =>
    ((List.finRange k).map (fun i => sigma l (x i) (a i))).prod
  have hLHS : qExpR τ ((List.finRange k).map (fun i => T_op l (f i) (a i))).prod =
      (V l : ℝ)⁻¹ ^ k * ∑ x : Fin k → X l, (∏ i : Fin k, f i (x i)) * qExpR τ (sigProd x) := by
    rw [T_op_list_expand, qExpR_smul, qExpR_sum]
    refine congrArg ((V l : ℝ)⁻¹ ^ k * ·) (Finset.sum_congr rfl fun x _ => qExpR_smul _ _ _)
  have hRHS : ∑ ω0 : Ω0, E0.prob ω0 * ∏ i : Fin k, T_cl l (f i) (a i) (mBar ω0) =
      (V l : ℝ)⁻¹ ^ k * ∑ x : Fin k → X l, (∏ i : Fin k, f i (x i)) *
        ∑ ω0 : Ω0, E0.prob ω0 * ∏ i : Fin k, mBar ω0 (x i) (a i) := by
    simp_rw [T_cl_fin_expand]
    calc ∑ ω0 : Ω0, E0.prob ω0 * ((V l : ℝ)⁻¹ ^ k * ∑ x : Fin k → X l,
            (∏ i : Fin k, f i (x i)) * ∏ i : Fin k, mBar ω0 (x i) (a i))
        = (V l : ℝ)⁻¹ ^ k * ∑ ω0 : Ω0, ∑ x : Fin k → X l,
            E0.prob ω0 * ((∏ i : Fin k, f i (x i)) * ∏ i : Fin k, mBar ω0 (x i) (a i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω0 _ => ?_
          rw [show E0.prob ω0 * ((V l : ℝ)⁻¹ ^ k * ∑ x : Fin k → X l,
              (∏ i : Fin k, f i (x i)) * ∏ i : Fin k, mBar ω0 (x i) (a i)) =
            (V l : ℝ)⁻¹ ^ k * (E0.prob ω0 * ∑ x : Fin k → X l,
              (∏ i : Fin k, f i (x i)) * ∏ i : Fin k, mBar ω0 (x i) (a i)) by ring]
          congr 1; exact Finset.mul_sum _ _ _
      _ = (V l : ℝ)⁻¹ ^ k * ∑ x : Fin k → X l, ∑ ω0 : Ω0,
            (∏ i : Fin k, f i (x i)) * (E0.prob ω0 * ∏ i : Fin k, mBar ω0 (x i) (a i)) := by
          rw [Finset.sum_comm]
          refine congrArg ((V l : ℝ)⁻¹ ^ k * ·) (Finset.sum_congr rfl fun x _ =>
            Finset.sum_congr rfl fun ω0 _ => by ring)
      _ = _ := by
          refine congrArg ((V l : ℝ)⁻¹ ^ k * ·) (Finset.sum_congr rfl fun x _ =>
            (Finset.mul_sum _ _ _).symm)
  rw [hLHS, hRHS, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hVinv_nn]
  have hprod_f : ∀ x : Fin k → X l, |∏ i : Fin k, f i (x i)| ≤ (2 : ℝ) ^ k := fun x =>
    prod_fin_abs_le k (fun i => f i (x i)) (by norm_num) (fun i => hf i (x i))
  have hsqrt_avg : (V l : ℝ)⁻¹ * ∑ ω0 : Ω0, E0.prob ω0 * ∑ y : X l,
      Real.sqrt (q_site l (E0.state ω0) y (n0 ω0 y)) ≤ Real.sqrt Q_bd := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Ω0 × X l))
      (fun p => Real.sqrt (E0.prob p.1))
      (fun p => Real.sqrt (E0.prob p.1) * Real.sqrt (q_site l (E0.state p.1) p.2 (n0 p.1 p.2)))
    have hq_nn : ∀ ω0 y, 0 ≤ q_site l (E0.state ω0) y (n0 ω0 y) := fun ω0 y =>
      q_site_nonneg l (E0.state_dens ω0) y (by
        have h := hn0 ω0 y; unfold vnormSq vdot at h
        exact (Finset.sum_congr rfl fun c _ => sq _).trans h)
    have hl : ∑ p : Ω0 × X l, Real.sqrt (E0.prob p.1) *
        (Real.sqrt (E0.prob p.1) * Real.sqrt (q_site l (E0.state p.1) p.2 (n0 p.1 p.2))) =
        ∑ ω0 : Ω0, E0.prob ω0 * ∑ y : X l, Real.sqrt (q_site l (E0.state ω0) y (n0 ω0 y)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ω0 _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [← mul_assoc, Real.mul_self_sqrt (E0.prob_nn ω0)]
    have hr1 : ∑ p : Ω0 × X l, Real.sqrt (E0.prob p.1) ^ 2 = (V l : ℝ) := by
      simp_rw [Real.sq_sqrt (E0.prob_nn _)]
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ, card_X_eq_V, nsmul_eq_mul, ← Finset.mul_sum,
        E0.prob_sum, mul_one]
    have hr2 : ∑ p : Ω0 × X l, (Real.sqrt (E0.prob p.1) *
        Real.sqrt (q_site l (E0.state p.1) p.2 (n0 p.1 p.2))) ^ 2 ≤ (V l : ℝ) * Q_bd := by
      have h1 : ∑ p : Ω0 × X l, (Real.sqrt (E0.prob p.1) *
          Real.sqrt (q_site l (E0.state p.1) p.2 (n0 p.1 p.2))) ^ 2 =
          ∑ ω0 : Ω0, E0.prob ω0 * ∑ y : X l, q_site l (E0.state ω0) y (n0 ω0 y) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ω0 _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by
          rw [mul_pow, Real.sq_sqrt (E0.prob_nn ω0), Real.sq_sqrt (hq_nn ω0 y)]
      rw [h1]; exact hQ
    rw [hl, hr1] at hcs
    have hsq : ((V l : ℝ)⁻¹ * ∑ ω0 : Ω0, E0.prob ω0 * ∑ y : X l,
        Real.sqrt (q_site l (E0.state ω0) y (n0 ω0 y))) ^ 2 ≤ Real.sqrt Q_bd ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hQ_nn]
      have hprod := hcs.trans (mul_le_mul_of_nonneg_left hr2 hVpos.le)
      have hm := mul_le_mul_of_nonneg_left hprod (sq_nonneg (V l : ℝ)⁻¹)
      have hcan : (V l : ℝ)⁻¹ ^ 2 * ((V l : ℝ) * ((V l : ℝ) * Q_bd)) = Q_bd := by
        field_simp [hVpos.ne']
      linarith only [hm, hcan]
    have hnn1 : 0 ≤ (V l : ℝ)⁻¹ * ∑ ω0 : Ω0, E0.prob ω0 * ∑ y : X l,
        Real.sqrt (q_site l (E0.state ω0) y (n0 ω0 y)) :=
      mul_nonneg (inv_nonneg.mpr hVpos.le) (Finset.sum_nonneg fun ω0 _ =>
        mul_nonneg (E0.prob_nn ω0) (Finset.sum_nonneg fun y _ => Real.sqrt_nonneg _))
    nlinarith only [hsq, hnn1, Real.sqrt_nonneg Q_bd]
  have hterm_x : ∀ x : Fin k → X l,
      |qExpR τ (sigProd x) - ∑ ω0 : Ω0, E0.prob ω0 * ∏ i : Fin k, mBar ω0 (x i) (a i)| ≤
      136 * (4 : ℝ) ^ k * (k : ℝ) ^ 2 * δ_s +
      (if Function.Injective x then (0 : ℝ) else 2) +
      ∑ ω0 : Ω0, E0.prob ω0 * ∑ i : Fin k,
        (5 * Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i))) + δ_m) := by
    intro x
    have hsupp_x : |E0.avgExpR (sigProd x) - qExpR τ (sigProd x)| ≤
        136 * (4 : ℝ) ^ k * (k : ℝ) ^ 2 * δ_s := by
      let L : List (X l × Fin 3) := (List.finRange k).map (fun i => (x i, a i))
      have hsig_eq : sigProd x = (L.map (fun xa => sigma l xa.1 xa.2)).prod := by
        dsimp only [sigProd, L]; rw [List.map_map]; rfl
      rw [hsig_eq]
      have hs := hsupp (L.map Prod.fst).toFinset _ (sigma_list_isSupportedOn l L)
      have hcard : (L.map Prod.fst).toFinset.card ≤ k := by
        calc (L.map Prod.fst).toFinset.card ≤ (L.map Prod.fst).length := List.toFinset_card_le _
          _ = k := by simp [L]
      have h4le : (4 : ℝ) ^ (L.map Prod.fst).toFinset.card ≤ (4 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) hcard
      have hk2le : ((L.map Prod.fst).toFinset.card : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hcard) 2
      have hop1 : opNorm (L.map (fun xa => sigma l xa.1 xa.2)).prod ≤ 1 := sigma_list_opNorm_le l L
      refine hs.trans ?_
      have h1 : 136 * (4 : ℝ) ^ (L.map Prod.fst).toFinset.card *
          ((L.map Prod.fst).toFinset.card : ℝ) ^ 2 ≤ 136 * (4 : ℝ) ^ k * (k : ℝ) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h4le (by norm_num)) hk2le (sq_nonneg _) (by positivity)
      have h2 := mul_le_mul h1 hop1 (opNorm_nonneg _) (by positivity)
      rw [mul_one] at h2
      exact mul_le_mul_of_nonneg_right h2 hδs_nn
    have hω_bd : ∀ ω0 : Ω0, 0 < E0.prob ω0 →
        |qExpR (E0.state ω0) (sigProd x) - ∏ i : Fin k, mBar ω0 (x i) (a i)| ≤
        (if Function.Injective x then (0 : ℝ) else 2) +
        ∑ i : Fin k, (5 * Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i))) + δ_m) := by
      intro ω0 hp
      have hstep1 : |qExpR (E0.state ω0) (sigProd x) - ∏ i : Fin k, n0 ω0 (x i) (a i)| ≤
          (if Function.Injective x then (0 : ℝ) else 2) +
          ∑ i : Fin k, 3 * Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i))) := by
        by_cases hinj : Function.Injective x
        · rw [if_pos hinj, zero_add]
          let L : List (X l × Fin 3) := (List.finRange k).map (fun i => (x i, a i))
          have hnod : (L.map Prod.fst).Nodup := by
            have heq : L.map Prod.fst = (List.finRange k).map x := by simp [L, List.map_map]
            rw [heq]; exact (List.nodup_finRange k).map hinj
          have hfac := factorize_sigma_list l (E0.state_dens ω0) (n0 ω0) (hn0 ω0) L hnod
          have hsig_eq : sigProd x = (L.map (fun xa => sigma l xa.1 xa.2)).prod := by
            dsimp only [sigProd, L]; rw [List.map_map]; rfl
          have hprod_eq : (L.map (fun xa => (n0 ω0 xa.1 xa.2 : ℂ))).prod =
              ((∏ i : Fin k, n0 ω0 (x i) (a i) : ℝ) : ℂ) := by
            dsimp only [L]
            rw [List.map_map]
            change ((List.finRange k).map (fun i => (n0 ω0 (x i) (a i) : ℂ))).prod = _
            rw [← List.ofFn_eq_map, Fin.prod_ofFn, Complex.ofReal_prod]
          have hsum_eq : (L.map (fun xa => Real.sqrt (q_site l (E0.state ω0) xa.1 (n0 ω0 xa.1)))).sum =
              ∑ i : Fin k, Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i))) := by
            dsimp only [L]
            rw [List.map_map]
            change ((List.finRange k).map (fun i => Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i))))).sum = _
            rw [← List.ofFn_eq_map, Fin.sum_ofFn]
          rw [← hsig_eq, hprod_eq, hsum_eq] at hfac
          have hre := (Complex.abs_re_le_norm _).trans hfac
          rw [Complex.sub_re, Complex.ofReal_re] at hre
          have h2s2 : 2 * Real.sqrt 2 ≤ 3 := by
            have hsq : (2 * Real.sqrt 2) ^ 2 ≤ 3 ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
            nlinarith only [hsq, Real.sqrt_nonneg 2]
          have hsnn : 0 ≤ ∑ i : Fin k, Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i))) :=
            Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
          rw [← Finset.mul_sum]
          exact hre.trans (mul_le_mul_of_nonneg_right h2s2 hsnn)
        · rw [if_neg hinj]
          have hq1 : |qExpR (E0.state ω0) (sigProd x)| ≤ 1 := by
            let L : List (X l × Fin 3) := (List.finRange k).map (fun i => (x i, a i))
            have hsig_eq : sigProd x = (L.map (fun xa => sigma l xa.1 xa.2)).prod := by
              dsimp only [sigProd, L]; rw [List.map_map]; rfl
            rw [hsig_eq]
            exact (abs_qExpR_le_opNorm (E0.state_dens ω0) _).trans (sigma_list_opNorm_le l L)
          have hn1 : |∏ i : Fin k, n0 ω0 (x i) (a i)| ≤ 1 :=
            (prod_fin_abs_le k (fun i => n0 ω0 (x i) (a i)) zero_le_one fun i => by
              have hvn : vnorm (n0 ω0 (x i)) = 1 := by unfold vnorm; rw [hn0 ω0 (x i), Real.sqrt_one]
              exact (abs_coord_le_vnorm (n0 ω0 (x i)) (a i)).trans_eq hvn).trans_eq (one_pow k)
          have hsnn : 0 ≤ ∑ i : Fin k, 3 * Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i))) :=
            Finset.sum_nonneg fun i _ => by positivity
          have htri := abs_sub (qExpR (E0.state ω0) (sigProd x)) (∏ i : Fin k, n0 ω0 (x i) (a i))
          linarith only [htri, hq1, hn1, hsnn]
      have hstep2 : |∏ i : Fin k, n0 ω0 (x i) (a i) - ∏ i : Fin k, mBar ω0 (x i) (a i)| ≤
          ∑ i : Fin k, (2 * Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i))) + δ_m) := by
        have h1 := prod_fin_diff_le k (fun i => n0 ω0 (x i) (a i)) (fun i => mBar ω0 (x i) (a i))
          (fun i => by
            have hvn : vnorm (n0 ω0 (x i)) = 1 := by unfold vnorm; rw [hn0 ω0 (x i), Real.sqrt_one]
            exact (abs_coord_le_vnorm (n0 ω0 (x i)) (a i)).trans_eq hvn)
          (fun i => (abs_coord_le_vnorm (mBar ω0 (x i)) (a i)).trans (hmBar ω0 (x i)))
        refine h1.trans (Finset.sum_le_sum fun i _ => ?_)
        have ht := abs_sub_le (n0 ω0 (x i) (a i)) (qExpR (E0.state ω0) (sigma l (x i) (a i)))
          (mBar ω0 (x i) (a i))
        have hnm := abs_n_sub_qExpR_sigma_le l (E0.state_dens ω0) (x i) (hn0 ω0 (x i)) (a i)
        have hmd := hdrift ω0 (x i) (a i) hp
        rw [abs_sub_comm (qExpR (E0.state ω0) (sigma l (x i) (a i))) (mBar ω0 (x i) (a i))] at ht
        linarith only [ht, hnm, hmd]
      have htri := abs_sub_le (qExpR (E0.state ω0) (sigProd x))
        (∏ i : Fin k, n0 ω0 (x i) (a i)) (∏ i : Fin k, mBar ω0 (x i) (a i))
      have hsum_add : (∑ i : Fin k, 3 * Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i)))) +
          (∑ i : Fin k, (2 * Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i))) + δ_m)) =
          ∑ i : Fin k, (5 * Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i))) + δ_m) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      linarith only [htri, hstep1, hstep2, hsum_add]
    have hE0_diff : |E0.avgExpR (sigProd x) - ∑ ω0 : Ω0, E0.prob ω0 * ∏ i : Fin k, mBar ω0 (x i) (a i)| ≤
        (if Function.Injective x then (0 : ℝ) else 2) +
        ∑ ω0 : Ω0, E0.prob ω0 * ∑ i : Fin k,
          (5 * Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i))) + δ_m) := by
      unfold Ensemble.avgExpR
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpt : ∀ ω0 : Ω0,
          |E0.prob ω0 * qExpR (E0.state ω0) (sigProd x) -
            E0.prob ω0 * ∏ i : Fin k, mBar ω0 (x i) (a i)| ≤
          E0.prob ω0 * ((if Function.Injective x then (0 : ℝ) else 2) +
            ∑ i : Fin k, (5 * Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i))) + δ_m)) := by
        intro ω0
        by_cases hp : 0 < E0.prob ω0
        · rw [← mul_sub, abs_mul, abs_of_nonneg hp.le]
          exact mul_le_mul_of_nonneg_left (hω_bd ω0 hp) hp.le
        · have h0 : E0.prob ω0 = 0 := le_antisymm (not_lt.mp hp) (E0.prob_nn ω0)
          simp [h0]
      refine (Finset.sum_le_sum fun ω0 _ => hpt ω0).trans ?_
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, E0.prob_sum, one_mul]
      exact le_rfl
    have htri := abs_sub_le (qExpR τ (sigProd x)) (E0.avgExpR (sigProd x))
      (∑ ω0 : Ω0, E0.prob ω0 * ∏ i : Fin k, mBar ω0 (x i) (a i))
    rw [abs_sub_comm (qExpR τ (sigProd x)) (E0.avgExpR (sigProd x))] at htri
    linarith only [htri, hsupp_x, hE0_diff]
  have hsum_all : (V l : ℝ)⁻¹ ^ k * |∑ x : Fin k → X l,
      ((∏ i : Fin k, f i (x i)) * qExpR τ (sigProd x) -
       (∏ i : Fin k, f i (x i)) * ∑ ω0 : Ω0, E0.prob ω0 * ∏ i : Fin k, mBar ω0 (x i) (a i))| ≤
      (2 : ℝ) ^ k * ((V l : ℝ)⁻¹ ^ k * ∑ x : Fin k → X l,
        (136 * (4 : ℝ) ^ k * (k : ℝ) ^ 2 * δ_s +
         (if Function.Injective x then (0 : ℝ) else 2) +
         ∑ ω0 : Ω0, E0.prob ω0 * ∑ i : Fin k,
           (5 * Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i))) + δ_m))) := by
    have h1 : |∑ x : Fin k → X l,
        ((∏ i : Fin k, f i (x i)) * qExpR τ (sigProd x) -
         (∏ i : Fin k, f i (x i)) * ∑ ω0 : Ω0, E0.prob ω0 * ∏ i : Fin k, mBar ω0 (x i) (a i))| ≤
        (2 : ℝ) ^ k * ∑ x : Fin k → X l,
          (136 * (4 : ℝ) ^ k * (k : ℝ) ^ 2 * δ_s +
           (if Function.Injective x then (0 : ℝ) else 2) +
           ∑ ω0 : Ω0, E0.prob ω0 * ∑ i : Fin k,
             (5 * Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i))) + δ_m)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (hprod_f x) (hterm_x x) (abs_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_left h1 hVinv_nn).trans_eq (by ring)
  refine hsum_all.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hcard_pi : ((Finset.univ : Finset (Fin k → X l)).card : ℝ) = (V l : ℝ) ^ k := by
    simp [Fintype.card_pi, card_X_eq_V]
  have hcan : (V l : ℝ)⁻¹ ^ k * (V l : ℝ) ^ k = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hVpos.ne', one_pow]
  have hpart1 : (V l : ℝ)⁻¹ ^ k * ∑ _x : Fin k → X l, (136 * (4 : ℝ) ^ k * (k : ℝ) ^ 2 * δ_s) =
      136 * (4 : ℝ) ^ k * (k : ℝ) ^ 2 * δ_s := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard_pi, ← mul_assoc, hcan, one_mul]
  have hpart2 : (V l : ℝ)⁻¹ ^ k * ∑ x : Fin k → X l, (if Function.Injective x then (0 : ℝ) else 2) ≤
      2 * (k : ℝ) ^ 2 / (V l : ℝ) := by
    have hfilt : ∑ x : Fin k → X l, (if Function.Injective x then (0 : ℝ) else 2) =
        2 * (((Finset.univ : Finset (Fin k → X l)).filter (fun x => ¬ Function.Injective x)).card : ℝ) := by
      have hite : ∀ x : Fin k → X l, (if Function.Injective x then (0 : ℝ) else 2) =
          if ¬ Function.Injective x then 2 else 0 := fun x => by split_ifs <;> simp_all
      simp_rw [hite, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hfilt]
    have hni : (((Finset.univ : Finset (Fin k → X l)).filter (fun x => ¬ Function.Injective x)).card : ℝ) *
        (V l : ℝ) ≤ (k : ℝ) * (k : ℝ) * (V l : ℝ) ^ k := by
      exact_mod_cast card_non_injective_mul_le l k
    have hdiv : (((Finset.univ : Finset (Fin k → X l)).filter (fun x => ¬ Function.Injective x)).card : ℝ) ≤
        (k : ℝ) ^ 2 * (V l : ℝ) ^ k / (V l : ℝ) := by
      rw [le_div_iff₀ hVpos]; linarith only [hni, show (k : ℝ) ^ 2 * (V l : ℝ) ^ k = (k : ℝ) * (k : ℝ) * (V l : ℝ) ^ k by ring]
    calc (V l : ℝ)⁻¹ ^ k * (2 * _) ≤ (V l : ℝ)⁻¹ ^ k * (2 * ((k : ℝ) ^ 2 * (V l : ℝ) ^ k / (V l : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv (by norm_num)) hVinv_nn
      _ = 2 * (k : ℝ) ^ 2 / (V l : ℝ) := by
          calc (V l : ℝ)⁻¹ ^ k * (2 * ((k : ℝ) ^ 2 * (V l : ℝ) ^ k / (V l : ℝ)))
              = ((V l : ℝ)⁻¹ ^ k * (V l : ℝ) ^ k) * (2 * (k : ℝ) ^ 2 / (V l : ℝ)) := by ring
            _ = 2 * (k : ℝ) ^ 2 / (V l : ℝ) := by rw [hcan, one_mul]
  have hpart3 : (V l : ℝ)⁻¹ ^ k * ∑ x : Fin k → X l, ∑ ω0 : Ω0, E0.prob ω0 * ∑ i : Fin k,
      (5 * Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i))) + δ_m) ≤
      5 * (k : ℝ) * Real.sqrt Q_bd + (k : ℝ) * δ_m := by
    have hswap : (V l : ℝ)⁻¹ ^ k * ∑ x : Fin k → X l, ∑ ω0 : Ω0, E0.prob ω0 * ∑ i : Fin k,
        (5 * Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i))) + δ_m) =
        ∑ i : Fin k, (5 * ((V l : ℝ)⁻¹ * ∑ ω0 : Ω0, E0.prob ω0 * ∑ y : X l,
            Real.sqrt (q_site l (E0.state ω0) y (n0 ω0 y))) + δ_m) := by
      have h1 : ∀ ω0 : Ω0, ∑ x : Fin k → X l, ∑ i : Fin k,
          (5 * Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i))) + δ_m) =
          ∑ i : Fin k, ∑ x : Fin k → X l,
            (5 * Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i))) + δ_m) := fun _ => Finset.sum_comm
      rw [Finset.sum_comm]
      have h2 : ∑ ω0 : Ω0, ∑ x : Fin k → X l, E0.prob ω0 * ∑ i : Fin k,
            (5 * Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i))) + δ_m) =
          ∑ i : Fin k, ∑ ω0 : Ω0, E0.prob ω0 * ∑ x : Fin k → X l,
            (5 * Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i))) + δ_m) := by
        calc ∑ ω0 : Ω0, ∑ x : Fin k → X l, E0.prob ω0 * ∑ i : Fin k,
              (5 * Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i))) + δ_m)
            = ∑ ω0 : Ω0, E0.prob ω0 * ∑ i : Fin k, ∑ x : Fin k → X l,
                (5 * Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i))) + δ_m) :=
              Finset.sum_congr rfl fun ω0 _ => by rw [← Finset.mul_sum, h1 ω0]
          _ = ∑ ω0 : Ω0, ∑ i : Fin k, E0.prob ω0 * ∑ x : Fin k → X l,
                (5 * Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i))) + δ_m) :=
              Finset.sum_congr rfl fun ω0 _ => Finset.mul_sum _ _ _
          _ = _ := Finset.sum_comm
      rw [h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      have hω : ∀ ω0 : Ω0, (V l : ℝ)⁻¹ ^ k * (E0.prob ω0 * ∑ x : Fin k → X l,
            (5 * Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i))) + δ_m)) =
          E0.prob ω0 * (5 * ((V l : ℝ)⁻¹ * ∑ y : X l, Real.sqrt (q_site l (E0.state ω0) y (n0 ω0 y))) + δ_m) := by
        intro ω0
        rw [show (V l : ℝ)⁻¹ ^ k * (E0.prob ω0 * ∑ x : Fin k → X l,
              (5 * Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i))) + δ_m)) =
            E0.prob ω0 * ((V l : ℝ)⁻¹ ^ k * ∑ x : Fin k → X l,
              (5 * Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i))) + δ_m)) by ring,
          sum_fin_coord_eq l i (fun y => 5 * Real.sqrt (q_site l (E0.state ω0) y (n0 ω0 y)) + δ_m)]
        congr 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          card_X_eq_V, nsmul_eq_mul]
        field_simp [hVpos.ne']
      simp_rw [hω, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, E0.prob_sum, one_mul]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω0 _ => by ring
    rw [hswap]
    calc ∑ _i : Fin k, (5 * ((V l : ℝ)⁻¹ * ∑ ω0 : Ω0, E0.prob ω0 * ∑ y : X l,
            Real.sqrt (q_site l (E0.state ω0) y (n0 ω0 y))) + δ_m)
        ≤ ∑ _i : Fin k, (5 * Real.sqrt Q_bd + δ_m) :=
          Finset.sum_le_sum fun _ _ => by linarith only [hsqrt_avg]
      _ = 5 * (k : ℝ) * Real.sqrt Q_bd + (k : ℝ) * δ_m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsum_split : (V l : ℝ)⁻¹ ^ k * ∑ x : Fin k → X l,
      (136 * (4 : ℝ) ^ k * (k : ℝ) ^ 2 * δ_s +
       (if Function.Injective x then (0 : ℝ) else 2) +
       ∑ ω0 : Ω0, E0.prob ω0 * ∑ i : Fin k,
         (5 * Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i))) + δ_m)) =
      (V l : ℝ)⁻¹ ^ k * (∑ _x : Fin k → X l, (136 * (4 : ℝ) ^ k * (k : ℝ) ^ 2 * δ_s)) +
      (V l : ℝ)⁻¹ ^ k * (∑ x : Fin k → X l, (if Function.Injective x then (0 : ℝ) else 2)) +
      (V l : ℝ)⁻¹ ^ k * (∑ x : Fin k → X l, ∑ ω0 : Ω0, E0.prob ω0 * ∑ i : Fin k,
        (5 * Real.sqrt (q_site l (E0.state ω0) (x i) (n0 ω0 (x i))) + δ_m)) := by
    simp_rw [Finset.sum_add_distrib, mul_add]
  rw [hsum_split, hpart1]
  linarith only [hpart2, hpart3]

lemma sum_T_op_one_sq (l : ℕ) :
    ∑ a : Fin 3, T_op l (fun _ => 1) a * T_op l (fun _ => 1) a =
      (((4 / (V l : ℝ) ^ 2 : ℝ) : ℂ)) • L_sq l := by
  unfold L_sq
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [T_op_one_eq_L_op, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul]
  congr 1; refine congrArg Complex.ofReal ?_; field_simp [(V_real_pos l).ne']; ring

lemma qExpR_L_sq_sq_of_supp {l q : ℕ} {τ : Mat l} (hτ : IsDensity τ) (hsupp : P_sec l q * τ = τ) :
    qExpR τ (L_sq l * L_sq l) = casEig l q ^ 2 := by
  have h1 : P_sec l q * (L_sq l * L_sq l) * P_sec l q = ((casEig l q ^ 2 : ℝ) : ℂ) • P_sec l q := by
    calc P_sec l q * (L_sq l * L_sq l) * P_sec l q
        = (P_sec l q * L_sq l) * (L_sq l * P_sec l q) := by simp only [mul_assoc]
      _ = ((casEig l q : ℂ) • P_sec l q) * ((casEig l q : ℂ) • P_sec l q) := by
          rw [P_sec_mul_L_sq, L_sq_mul_P_sec]
      _ = ((casEig l q ^ 2 : ℝ) : ℂ) • P_sec l q := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, P_sec_idemp]; push_cast; ring
  have hP1 : qExpR τ (P_sec l q) = 1 := by
    unfold qExpR; rw [Matrix.trace_mul_comm, hsupp, hτ.tr_one]; simp
  rw [← qExpR_sandwich_of_supp hτ hsupp, h1, qExpR_smul, hP1, mul_one]

lemma avg_mZero_sq_approx {l q : ℕ} (hq : 2 * q ≤ V l) {τ : Mat l} (hτ : IsDensity τ)
    (hsupp_sec : P_sec l q * τ = τ)
    {Ω0 : Type} [Fintype Ω0] (E0 : Ensemble l Ω0)
    (n0 : Ω0 → X l → Vec3) (mBar : Ω0 → Field l)
    (hn0 : ∀ ω0 x, vnormSq (n0 ω0 x) = 1) (hmBar : ∀ ω0 x, vnorm (mBar ω0 x) ≤ 1)
    {Q_bd δ_m δ_s : ℝ} (hQ_nn : 0 ≤ Q_bd) (hδm_nn : 0 ≤ δ_m) (hδs_nn : 0 ≤ δ_s)
    (hQ : ∑ ω0 : Ω0, E0.prob ω0 * ∑ x : X l, q_site l (E0.state ω0) x (n0 ω0 x) ≤ (V l : ℝ) * Q_bd)
    (hdrift : ∀ ω0 x c, 0 < E0.prob ω0 → |mBar ω0 x c - qExpR (E0.state ω0) (sigma l x c)| ≤ δ_m)
    (hsupp : ∀ (S : Finset (X l)) (A : Mat l), IsSupportedOn l S A →
      |E0.avgExpR A - qExpR τ A| ≤ 136 * (4 : ℝ) ^ S.card * (S.card : ℝ) ^ 2 * opNorm A * δ_s) :
    let r_q : ℝ := 1 - 2 * (q : ℝ) / (V l : ℝ)
    |∑ ω0 : Ω0, E0.prob ω0 * vnormSq (mZero l (mBar ω0)) - r_q ^ 2| ≤
      2 / (V l : ℝ) + 12 * (8704 * δ_s + 8 / (V l : ℝ) + 10 * Real.sqrt Q_bd + 2 * δ_m) := by
  intro r_q
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hrq_nn : 0 ≤ r_q := by
    dsimp only [r_q]; have : (2 * (q : ℝ)) ≤ V l := by exact_mod_cast hq
    rw [sub_nonneg, div_le_one hVpos]; exact this
  have hrq_le1 : r_q ≤ 1 := by
    dsimp only [r_q]; have : (0 : ℝ) ≤ 2 * (q : ℝ) / (V l : ℝ) := by positivity
    linarith only [this]
  have hcas_eq : 4 / (V l : ℝ) ^ 2 * casEig l q = r_q ^ 2 + 2 * r_q / (V l : ℝ) := by
    dsimp only [r_q]; unfold casEig jVal; field_simp [hVpos.ne']; ring
  have hL_exp : qExpR τ (∑ a : Fin 3, T_op l (fun _ => 1) a * T_op l (fun _ => 1) a) =
      r_q ^ 2 + 2 * r_q / (V l : ℝ) := by
    rw [sum_T_op_one_sq, qExpR_smul, qExpR_L_sq_of_supp hτ hsupp_sec, hcas_eq]
  have hcl_eq : ∑ ω0 : Ω0, E0.prob ω0 * vnormSq (mZero l (mBar ω0)) =
      ∑ a : Fin 3, ∑ ω0 : Ω0, E0.prob ω0 * ∏ _i : Fin 2, T_cl l (fun _ => 1) a (mBar ω0) := by
    have h1 : ∀ ω0 : Ω0, vnormSq (mZero l (mBar ω0)) =
        ∑ a : Fin 3, ∏ _i : Fin 2, T_cl l (fun _ => 1) a (mBar ω0) := fun ω0 => by
      unfold vnormSq vdot
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fin.prod_univ_two, T_cl_one_eq_mZero]
    simp_rw [h1, Finset.mul_sum]; exact Finset.sum_comm
  have hdiff_a : ∀ a : Fin 3,
      |qExpR τ (T_op l (fun _ => 1) a * T_op l (fun _ => 1) a) -
        ∑ ω0 : Ω0, E0.prob ω0 * ∏ _i : Fin 2, T_cl l (fun _ => 1) a (mBar ω0)| ≤
      4 * (8704 * δ_s + 8 / (V l : ℝ) + 10 * Real.sqrt Q_bd + 2 * δ_m) := fun a => by
    have h := qExpR_T_op_fin_approx hτ E0 n0 mBar hn0 hmBar hQ_nn hδm_nn hδs_nn hQ hdrift hsupp
      2 (fun _ _ => 1) (fun _ _ => by norm_num) (fun _ => a)
    have hp : ((List.finRange 2).map (fun _ => T_op l (fun _ => 1) a)).prod =
        T_op l (fun _ => 1) a * T_op l (fun _ => 1) a := by
      simp [List.finRange]
    rw [hp] at h
    exact h.trans_eq (by norm_num)
  have hqsum : |qExpR τ (∑ a : Fin 3, T_op l (fun _ => 1) a * T_op l (fun _ => 1) a) -
      ∑ ω0 : Ω0, E0.prob ω0 * vnormSq (mZero l (mBar ω0))| ≤
      12 * (8704 * δ_s + 8 / (V l : ℝ) + 10 * Real.sqrt Q_bd + 2 * δ_m) := by
    rw [qExpR_sum, hcl_eq, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ a : Fin 3, |qExpR τ (T_op l (fun _ => 1) a * T_op l (fun _ => 1) a) -
              ∑ ω0 : Ω0, E0.prob ω0 * ∏ _i : Fin 2, T_cl l (fun _ => 1) a (mBar ω0)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin 3, (4 * (8704 * δ_s + 8 / (V l : ℝ) + 10 * Real.sqrt Q_bd + 2 * δ_m)) :=
            Finset.sum_le_sum fun a _ => hdiff_a a
      _ = 12 * (8704 * δ_s + 8 / (V l : ℝ) + 10 * Real.sqrt Q_bd + 2 * δ_m) := by simp; ring
  rw [hL_exp] at hqsum
  have h2r : |2 * r_q / (V l : ℝ)| ≤ 2 / (V l : ℝ) := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (by linarith only [hrq_le1]) hVpos.le
  have htri := abs_sub_le (∑ ω0 : Ω0, E0.prob ω0 * vnormSq (mZero l (mBar ω0)))
    (r_q ^ 2 + 2 * r_q / (V l : ℝ)) (r_q ^ 2)
  rw [abs_sub_comm (∑ ω0 : Ω0, E0.prob ω0 * vnormSq (mZero l (mBar ω0))) (r_q ^ 2 + 2 * r_q / (V l : ℝ)),
    show (r_q ^ 2 + 2 * r_q / (V l : ℝ)) - r_q ^ 2 = 2 * r_q / (V l : ℝ) by ring] at htri
  linarith only [htri, hqsum, h2r]

lemma avg_mZero_sq_var_approx {l q : ℕ} (hq : 2 * q ≤ V l) {τ : Mat l} (hτ : IsDensity τ)
    (hsupp_sec : P_sec l q * τ = τ)
    {Ω0 : Type} [Fintype Ω0] (E0 : Ensemble l Ω0)
    (n0 : Ω0 → X l → Vec3) (mBar : Ω0 → Field l)
    (hn0 : ∀ ω0 x, vnormSq (n0 ω0 x) = 1) (hmBar : ∀ ω0 x, vnorm (mBar ω0 x) ≤ 1)
    {Q_bd δ_m δ_s : ℝ} (hQ_nn : 0 ≤ Q_bd) (hδm_nn : 0 ≤ δ_m) (hδs_nn : 0 ≤ δ_s)
    (hQ : ∑ ω0 : Ω0, E0.prob ω0 * ∑ x : X l, q_site l (E0.state ω0) x (n0 ω0 x) ≤ (V l : ℝ) * Q_bd)
    (hdrift : ∀ ω0 x c, 0 < E0.prob ω0 → |mBar ω0 x c - qExpR (E0.state ω0) (sigma l x c)| ≤ δ_m)
    (hsupp : ∀ (S : Finset (X l)) (A : Mat l), IsSupportedOn l S A →
      |E0.avgExpR A - qExpR τ A| ≤ 136 * (4 : ℝ) ^ S.card * (S.card : ℝ) ^ 2 * opNorm A * δ_s) :
    let r_q : ℝ := 1 - 2 * (q : ℝ) / (V l : ℝ)
    ∑ ω0 : Ω0, E0.prob ω0 * (vnormSq (mZero l (mBar ω0)) - r_q ^ 2) ^ 2 ≤
      12 / (V l : ℝ) +
      24 * (8704 * δ_s + 8 / (V l : ℝ) + 10 * Real.sqrt Q_bd + 2 * δ_m) +
      144 * (557056 * δ_s + 32 / (V l : ℝ) + 20 * Real.sqrt Q_bd + 4 * δ_m) := by
  intro r_q
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hrq_nn : 0 ≤ r_q := by
    dsimp only [r_q]; have : (2 * (q : ℝ)) ≤ V l := by exact_mod_cast hq
    rw [sub_nonneg, div_le_one hVpos]; exact this
  have hrq_le1 : r_q ≤ 1 := by
    dsimp only [r_q]; have : (0 : ℝ) ≤ 2 * (q : ℝ) / (V l : ℝ) := by positivity
    linarith only [this]
  have hV1 : (1 : ℝ) ≤ (V l : ℝ) := by
    have : 1 ≤ V l := by unfold V; exact Nat.one_le_pow 3 (l + 3) (by omega)
    exact_mod_cast this
  have hvar_id : ∑ ω0 : Ω0, E0.prob ω0 * (vnormSq (mZero l (mBar ω0)) - r_q ^ 2) ^ 2 =
      (∑ ω0 : Ω0, E0.prob ω0 * vnormSq (mZero l (mBar ω0)) ^ 2 - r_q ^ 4) -
      2 * r_q ^ 2 * (∑ ω0 : Ω0, E0.prob ω0 * vnormSq (mZero l (mBar ω0)) - r_q ^ 2) := by
    have h1 : ∀ ω0 : Ω0, E0.prob ω0 * (vnormSq (mZero l (mBar ω0)) - r_q ^ 2) ^ 2 =
        E0.prob ω0 * vnormSq (mZero l (mBar ω0)) ^ 2 -
        2 * r_q ^ 2 * (E0.prob ω0 * vnormSq (mZero l (mBar ω0))) +
        E0.prob ω0 * r_q ^ 4 := fun ω0 => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      E0.prob_sum, one_mul]; ring
  have hL4 : ∑ a : Fin 3, ∑ c : Fin 3,
      T_op l (fun _ => 1) a * T_op l (fun _ => 1) a * T_op l (fun _ => 1) c * T_op l (fun _ => 1) c =
      (((16 / (V l : ℝ) ^ 4 : ℝ) : ℂ)) • (L_sq l * L_sq l) := by
    have hmul : (∑ a : Fin 3, T_op l (fun _ => 1) a * T_op l (fun _ => 1) a) *
        (∑ c : Fin 3, T_op l (fun _ => 1) c * T_op l (fun _ => 1) c) =
        ∑ a : Fin 3, ∑ c : Fin 3,
          T_op l (fun _ => 1) a * T_op l (fun _ => 1) a * T_op l (fun _ => 1) c * T_op l (fun _ => 1) c := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by simp only [mul_assoc]
    rw [← hmul, sum_T_op_one_sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul]
    congr 1; refine congrArg Complex.ofReal ?_; field_simp [hVpos.ne']; ring
  have hcas2_eq : 16 / (V l : ℝ) ^ 4 * casEig l q ^ 2 = (r_q ^ 2 + 2 * r_q / (V l : ℝ)) ^ 2 := by
    dsimp only [r_q]; unfold casEig jVal; field_simp [hVpos.ne']; ring
  have hcl4_eq : ∑ ω0 : Ω0, E0.prob ω0 * vnormSq (mZero l (mBar ω0)) ^ 2 =
      ∑ a : Fin 3, ∑ c : Fin 3, ∑ ω0 : Ω0, E0.prob ω0 *
        ∏ i : Fin 4, T_cl l (fun _ => 1) (if i.val < 2 then a else c) (mBar ω0) := by
    have h1 : ∀ ω0 : Ω0, vnormSq (mZero l (mBar ω0)) ^ 2 =
        ∑ a : Fin 3, ∑ c : Fin 3, ∏ i : Fin 4, T_cl l (fun _ => 1) (if i.val < 2 then a else c) (mBar ω0) := by
      intro ω0
      rw [sq]
      unfold vnormSq vdot
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [Fin.prod_univ_four, T_cl_one_eq_mZero]; ring
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have hdiff4 : ∀ a c : Fin 3,
      |qExpR τ (T_op l (fun _ => 1) a * T_op l (fun _ => 1) a * T_op l (fun _ => 1) c * T_op l (fun _ => 1) c) -
        ∑ ω0 : Ω0, E0.prob ω0 * ∏ i : Fin 4, T_cl l (fun _ => 1) (if i.val < 2 then a else c) (mBar ω0)| ≤
      16 * (557056 * δ_s + 32 / (V l : ℝ) + 20 * Real.sqrt Q_bd + 4 * δ_m) := fun a c => by
    have h := qExpR_T_op_fin_approx hτ E0 n0 mBar hn0 hmBar hQ_nn hδm_nn hδs_nn hQ hdrift hsupp
      4 (fun _ _ => 1) (fun _ _ => by norm_num) (fun i => if i.val < 2 then a else c)
    have hp : ((List.finRange 4).map (fun i => T_op l (fun _ => 1) (if i.val < 2 then a else c))).prod =
        T_op l (fun _ => 1) a * T_op l (fun _ => 1) a * T_op l (fun _ => 1) c * T_op l (fun _ => 1) c := by
      simp [List.finRange, mul_assoc]
    rw [hp] at h
    exact h.trans_eq (by norm_num)
  have hqsum4 : |(r_q ^ 2 + 2 * r_q / (V l : ℝ)) ^ 2 -
      ∑ ω0 : Ω0, E0.prob ω0 * vnormSq (mZero l (mBar ω0)) ^ 2| ≤
      144 * (557056 * δ_s + 32 / (V l : ℝ) + 20 * Real.sqrt Q_bd + 4 * δ_m) := by
    have hq4 : qExpR τ (∑ a : Fin 3, ∑ c : Fin 3,
        T_op l (fun _ => 1) a * T_op l (fun _ => 1) a * T_op l (fun _ => 1) c * T_op l (fun _ => 1) c) =
        (r_q ^ 2 + 2 * r_q / (V l : ℝ)) ^ 2 := by
      rw [hL4, qExpR_smul, qExpR_L_sq_sq_of_supp hτ hsupp_sec, hcas2_eq]
    rw [← hq4, qExpR_sum, hcl4_eq, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ a : Fin 3, |qExpR τ (∑ c : Fin 3,
              T_op l (fun _ => 1) a * T_op l (fun _ => 1) a * T_op l (fun _ => 1) c * T_op l (fun _ => 1) c) -
              ∑ c : Fin 3, ∑ ω0 : Ω0, E0.prob ω0 * ∏ i : Fin 4,
                T_cl l (fun _ => 1) (if i.val < 2 then a else c) (mBar ω0)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin 3, (3 * (16 * (557056 * δ_s + 32 / (V l : ℝ) + 20 * Real.sqrt Q_bd + 4 * δ_m))) := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [qExpR_sum, ← Finset.sum_sub_distrib]
            calc _ ≤ ∑ c : Fin 3, _ := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _c : Fin 3, (16 * (557056 * δ_s + 32 / (V l : ℝ) + 20 * Real.sqrt Q_bd + 4 * δ_m)) :=
                    Finset.sum_le_sum fun c _ => hdiff4 a c
              _ = _ := by simp
      _ = 144 * (557056 * δ_s + 32 / (V l : ℝ) + 20 * Real.sqrt Q_bd + 4 * δ_m) := by simp; ring
  have hsq_err : (r_q ^ 2 + 2 * r_q / (V l : ℝ)) ^ 2 - r_q ^ 4 ≤ 8 / (V l : ℝ) := by
    have h1 : (r_q ^ 2 + 2 * r_q / (V l : ℝ)) ^ 2 - r_q ^ 4 =
        4 * r_q ^ 3 / (V l : ℝ) + 4 * r_q ^ 2 / (V l : ℝ) ^ 2 := by ring
    have hr2 : r_q ^ 2 ≤ 1 := by nlinarith only [hrq_nn, hrq_le1]
    have hr3 : r_q ^ 3 ≤ 1 := by nlinarith only [hrq_nn, hrq_le1, hr2]
    have h4a : 4 * r_q ^ 3 / (V l : ℝ) ≤ 4 / (V l : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hr3]) hVpos.le
    have h4b : 4 * r_q ^ 2 / (V l : ℝ) ^ 2 ≤ 4 / (V l : ℝ) := by
      rw [div_le_div_iff₀ (pow_pos hVpos 2) hVpos]
      have hrv : r_q ^ 2 * (V l : ℝ) ≤ (V l : ℝ) := (mul_le_mul_of_nonneg_right hr2 hVpos.le).trans_eq (one_mul _)
      have hvv : (V l : ℝ) ≤ (V l : ℝ) ^ 2 := by nlinarith only [hV1]
      linarith only [hrv, hvv]
    have h8 : 4 / (V l : ℝ) + 4 / (V l : ℝ) = 8 / (V l : ℝ) := by ring
    linarith only [h1, h4a, h4b, h8]
  have h1st := avg_mZero_sq_approx hq hτ hsupp_sec E0 n0 mBar hn0 hmBar hQ_nn hδm_nn hδs_nn hQ hdrift hsupp
  have hr2_le1 : r_q ^ 2 ≤ 1 := by nlinarith only [hrq_nn, hrq_le1]
  have h2r_prod : -2 * r_q ^ 2 * (∑ ω0 : Ω0, E0.prob ω0 * vnormSq (mZero l (mBar ω0)) - r_q ^ 2) ≤
      2 * (2 / (V l : ℝ) + 12 * (8704 * δ_s + 8 / (V l : ℝ) + 10 * Real.sqrt Q_bd + 2 * δ_m)) := by
    have hab : |∑ ω0 : Ω0, E0.prob ω0 * vnormSq (mZero l (mBar ω0)) - r_q ^ 2| ≤
        2 / (V l : ℝ) + 12 * (8704 * δ_s + 8 / (V l : ℝ) + 10 * Real.sqrt Q_bd + 2 * δ_m) := h1st
    have hneg : -(∑ ω0 : Ω0, E0.prob ω0 * vnormSq (mZero l (mBar ω0)) - r_q ^ 2) ≤
        2 / (V l : ℝ) + 12 * (8704 * δ_s + 8 / (V l : ℝ) + 10 * Real.sqrt Q_bd + 2 * δ_m) := by
      linarith only [(abs_le.mp hab).1]
    have hpos_b : 0 ≤ 2 / (V l : ℝ) + 12 * (8704 * δ_s + 8 / (V l : ℝ) + 10 * Real.sqrt Q_bd + 2 * δ_m) := by
      positivity
    nlinarith only [hneg, hr2_le1, sq_nonneg r_q, hpos_b]
  have h4_le : ∑ ω0 : Ω0, E0.prob ω0 * vnormSq (mZero l (mBar ω0)) ^ 2 - r_q ^ 4 ≤
      8 / (V l : ℝ) + 144 * (557056 * δ_s + 32 / (V l : ℝ) + 20 * Real.sqrt Q_bd + 4 * δ_m) := by
    have h4a := (abs_le.mp hqsum4).1
    linarith only [h4a, hsq_err]
  rw [hvar_id]
  have hrew : -2 * r_q ^ 2 * (∑ ω0 : Ω0, E0.prob ω0 * vnormSq (mZero l (mBar ω0)) - r_q ^ 2) =
      -(2 * r_q ^ 2 * (∑ ω0 : Ω0, E0.prob ω0 * vnormSq (mZero l (mBar ω0)) - r_q ^ 2)) := by ring
  have h12 : 8 / (V l : ℝ) + 2 * (2 / (V l : ℝ)) = 12 / (V l : ℝ) := by ring
  linarith only [h4_le, h2r_prod, hrew, h12]

end QuantumClassical

end Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation
