import Mathlib
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.CaseBLower

open scoped Classical BigOperators Matrix ComplexOrder
open Matrix

namespace Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

section TMonAlgebra

structure TMon (l : ℕ) where
  coeff : ℝ
  deg : ℕ
  fn : Fin deg → X l → ℝ
  hfn : ∀ i x, |fn i x| ≤ 2
  ax : Fin deg → Fin 3

noncomputable def TMon.op {l : ℕ} (m : TMon l) : Mat l :=
  (m.coeff : ℂ) • ((List.finRange m.deg).map (fun i => T_op l (m.fn i) (m.ax i))).prod

noncomputable def TMon.cl {l : ℕ} (m : TMon l) (u : Field l) : ℝ :=
  m.coeff * ∏ i : Fin m.deg, T_cl l (m.fn i) (m.ax i) u

def TMon.const (l : ℕ) (c : ℝ) : TMon l :=
  ⟨c, 0, Fin.elim0, fun i => Fin.elim0 i, Fin.elim0⟩

lemma TMon.const_op (l : ℕ) (c : ℝ) : (TMon.const l c).op = (c : ℂ) • (1 : Mat l) := by
  simp [TMon.op, TMon.const]

lemma TMon.const_cl (l : ℕ) (c : ℝ) (u : Field l) : (TMon.const l c).cl u = c := by
  unfold TMon.cl TMon.const; simp

def TMon.pair (l : ℕ) (c : ℝ) (f1 f2 : X l → ℝ) (hf1 : ∀ x, |f1 x| ≤ 2) (hf2 : ∀ x, |f2 x| ≤ 2)
    (a1 a2 : Fin 3) : TMon l :=
  ⟨c, 2, fun i => if i = 0 then f1 else f2,
    fun i x => by fin_cases i <;> simp [hf1 x, hf2 x],
    fun i => if i = 0 then a1 else a2⟩

lemma TMon.pair_op (l : ℕ) (c : ℝ) (f1 f2 : X l → ℝ) (hf1 : ∀ x, |f1 x| ≤ 2) (hf2 : ∀ x, |f2 x| ≤ 2)
    (a1 a2 : Fin 3) :
    (TMon.pair l c f1 f2 hf1 hf2 a1 a2).op = (c : ℂ) • (T_op l f1 a1 * T_op l f2 a2) := by
  simp [TMon.op, TMon.pair, List.finRange]

lemma TMon.pair_cl (l : ℕ) (c : ℝ) (f1 f2 : X l → ℝ) (hf1 : ∀ x, |f1 x| ≤ 2) (hf2 : ∀ x, |f2 x| ≤ 2)
    (a1 a2 : Fin 3) (u : Field l) :
    (TMon.pair l c f1 f2 hf1 hf2 a1 a2).cl u = c * (T_cl l f1 a1 u * T_cl l f2 a2 u) := by
  unfold TMon.cl TMon.pair; dsimp only; rw [Fin.prod_univ_two]; simp

def TMon.mul {l : ℕ} (m1 m2 : TMon l) : TMon l :=
  ⟨m1.coeff * m2.coeff, m1.deg + m2.deg, Fin.append m1.fn m2.fn,
    fun i x => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Fin.append_left]; exact m1.hfn j x
      · simp only [Fin.append_right]; exact m2.hfn j x,
    Fin.append m1.ax m2.ax⟩

lemma list_finRange_append {α : Type*} {d1 d2 : ℕ} (f1 : Fin d1 → α) (f2 : Fin d2 → α) :
    (List.finRange (d1 + d2)).map (Fin.append f1 f2) =
      (List.finRange d1).map f1 ++ (List.finRange d2).map f2 := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_append, List.length_map,
      List.length_finRange]
    by_cases hi : i < d1
    · rw [dif_pos hi]
      simp only [Fin.cast_mk]
      exact Fin.append_left f1 f2 ⟨i, hi⟩
    · rw [dif_neg hi]
      simp only [Fin.cast_mk]
      have hsub : i - d1 < d2 := by simp at h1; omega
      have hcast : (⟨i, by simp at h1; exact h1⟩ : Fin (d1 + d2)) = Fin.natAdd d1 ⟨i - d1, hsub⟩ := by
        ext; simp; omega
      rw [hcast, Fin.append_right]

lemma TMon.mul_op {l : ℕ} (m1 m2 : TMon l) : (m1.mul m2).op = m1.op * m2.op := by
  unfold TMon.op TMon.mul
  dsimp only
  have hmap : (List.finRange (m1.deg + m2.deg)).map
        (fun i => T_op l (Fin.append m1.fn m2.fn i) (Fin.append m1.ax m2.ax i)) =
      (List.finRange m1.deg).map (fun i => T_op l (m1.fn i) (m1.ax i)) ++
      (List.finRange m2.deg).map (fun i => T_op l (m2.fn i) (m2.ax i)) := by
    have heq : (fun i : Fin (m1.deg + m2.deg) => T_op l (Fin.append m1.fn m2.fn i) (Fin.append m1.ax m2.ax i)) =
        Fin.append (fun i => T_op l (m1.fn i) (m1.ax i)) (fun i => T_op l (m2.fn i) (m2.ax i)) := by
      funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    rw [heq]; exact list_finRange_append _ _
  rw [hmap, List.prod_append, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]

lemma TMon.mul_cl {l : ℕ} (m1 m2 : TMon l) (u : Field l) : (m1.mul m2).cl u = m1.cl u * m2.cl u := by
  unfold TMon.cl TMon.mul
  dsimp only
  have hprod : ∏ i : Fin (m1.deg + m2.deg), T_cl l (Fin.append m1.fn m2.fn i) (Fin.append m1.ax m2.ax i) u =
      (∏ i : Fin m1.deg, T_cl l (m1.fn i) (m1.ax i) u) * (∏ i : Fin m2.deg, T_cl l (m2.fn i) (m2.ax i) u) := by
    rw [Fin.prod_univ_add]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by simp
    · exact Finset.prod_congr rfl fun i _ => by simp
  rw [hprod]; ring

def TMon.conj {l : ℕ} (m : TMon l) : TMon l :=
  ⟨m.coeff, m.deg, fun i => m.fn i.rev, fun i x => m.hfn i.rev x, fun i => m.ax i.rev⟩

lemma list_prod_conjTranspose_poly {n : Type*} [Fintype n] [DecidableEq n] :
    ∀ (L : List (Matrix n n ℂ)), (L.prod)ᴴ = (L.reverse.map Matrix.conjTranspose).prod := by
  intro L
  induction L with
  | nil => simp
  | cons A L' ih =>
    simp [List.prod_cons, List.reverse_cons, List.map_append, List.prod_append,
      Matrix.conjTranspose_mul, ih]

lemma TMon.conj_op {l : ℕ} (m : TMon l) : m.conj.op = m.opᴴ := by
  unfold TMon.op TMon.conj
  dsimp only
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  refine congrArg ((m.coeff : ℂ) • ·) ?_
  rw [list_prod_conjTranspose_poly, ← List.map_reverse, List.map_map]
  have hrev : (List.finRange m.deg).reverse = (List.finRange m.deg).map Fin.rev := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_reverse, List.getElem_finRange, List.length_finRange, List.getElem_map]
      ext; simp [Fin.rev]; omega
  rw [hrev, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => ((T_op_herm l (m.fn i.rev) (m.ax i.rev)).eq).symm)

lemma TMon.conj_cl {l : ℕ} (m : TMon l) (u : Field l) : m.conj.cl u = m.cl u := by
  unfold TMon.cl TMon.conj; dsimp only
  congr 1
  exact Equiv.prod_comp Fin.revPerm (fun i => T_cl l (m.fn i) (m.ax i) u)

def listProdMons {l : ℕ} (ms1 ms2 : List (TMon l)) : List (TMon l) :=
  ms1.flatMap fun m1 => ms2.map fun m2 => m1.mul m2

lemma listProdMons_op {l : ℕ} (ms1 ms2 : List (TMon l)) :
    ((listProdMons ms1 ms2).map TMon.op).sum = (ms1.map TMon.op).sum * (ms2.map TMon.op).sum := by
  induction ms1 with
  | nil => simp [listProdMons]
  | cons m1 ms1' ih =>
    simp only [listProdMons, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, Matrix.add_mul]
    refine congrArg₂ (· + ·) ?_ ih
    clear ih
    induction ms2 with
    | nil => simp
    | cons m2 ms2' ih2 =>
      simp only [List.map_cons, List.sum_cons, Matrix.mul_add, TMon.mul_op, ih2]

lemma listProdMons_cl {l : ℕ} (ms1 ms2 : List (TMon l)) (u : Field l) :
    ((listProdMons ms1 ms2).map (fun m => m.cl u)).sum =
      (ms1.map (fun m => m.cl u)).sum * (ms2.map (fun m => m.cl u)).sum := by
  induction ms1 with
  | nil => simp [listProdMons]
  | cons m1 ms1' ih =>
    simp only [listProdMons, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, add_mul]
    refine congrArg₂ (· + ·) ?_ ih
    clear ih
    induction ms2 with
    | nil => simp
    | cons m2 ms2' ih2 =>
      simp only [List.map_cons, List.sum_cons, mul_add, TMon.mul_cl, ih2]

lemma listProdMons_coeff {l : ℕ} (ms1 ms2 : List (TMon l)) :
    ((listProdMons ms1 ms2).map (fun m => |m.coeff|)).sum =
      (ms1.map (fun m => |m.coeff|)).sum * (ms2.map (fun m => |m.coeff|)).sum := by
  induction ms1 with
  | nil => simp [listProdMons]
  | cons m1 ms1' ih =>
    simp only [listProdMons, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, add_mul]
    refine congrArg₂ (· + ·) ?_ ih
    clear ih
    induction ms2 with
    | nil => simp
    | cons m2 ms2' ih2 =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      rw [ih2]
      dsimp only [TMon.mul]
      rw [abs_mul]

lemma listProdMons_deg {l : ℕ} {ms1 ms2 : List (TMon l)} {d1 d2 : ℕ}
    (h1 : ∀ m ∈ ms1, m.deg ≤ d1) (h2 : ∀ m ∈ ms2, m.deg ≤ d2) :
    ∀ m ∈ listProdMons ms1 ms2, m.deg ≤ d1 + d2 := by
  intro m hm
  simp only [listProdMons, List.mem_flatMap, List.mem_map] at hm
  rcases hm with ⟨m1, hm1, m2, hm2, rfl⟩
  have h1' := h1 m1 hm1
  have h2' := h2 m2 hm2
  dsimp only [TMon.mul]
  omega

lemma sum_TMon_approx {l : ℕ} {τ : Mat l} (hτ : IsDensity τ)
    {Ω0 : Type} [Fintype Ω0] (E0 : Ensemble l Ω0)
    (n0 : Ω0 → X l → Vec3) (mBar : Ω0 → Field l)
    (hn0 : ∀ ω0 x, vnormSq (n0 ω0 x) = 1) (hmBar : ∀ ω0 x, vnorm (mBar ω0 x) ≤ 1)
    {Q_bd δ_m δ_s : ℝ} (hQ_nn : 0 ≤ Q_bd) (hδm_nn : 0 ≤ δ_m) (hδs_nn : 0 ≤ δ_s)
    (hQ : ∑ ω0 : Ω0, E0.prob ω0 * ∑ x : X l, q_site l (E0.state ω0) x (n0 ω0 x) ≤ (V l : ℝ) * Q_bd)
    (hdrift : ∀ ω0 x c, 0 < E0.prob ω0 → |mBar ω0 x c - qExpR (E0.state ω0) (sigma l x c)| ≤ δ_m)
    (hsupp : ∀ (S : Finset (X l)) (A : Mat l), IsSupportedOn l S A →
      |E0.avgExpR A - qExpR τ A| ≤ 136 * (4 : ℝ) ^ S.card * (S.card : ℝ) ^ 2 * opNorm A * δ_s)
    (dMax : ℕ) :
    ∀ (ms : List (TMon l)), (∀ m ∈ ms, m.deg ≤ dMax) →
      |qExpR τ (ms.map TMon.op).sum -
        ∑ ω0 : Ω0, E0.prob ω0 * (ms.map (fun m => m.cl (mBar ω0))).sum| ≤
      (ms.map (fun m => |m.coeff|)).sum *
        ((2 : ℝ) ^ dMax * (136 * (4 : ℝ) ^ dMax * (dMax : ℝ) ^ 2 * δ_s +
          2 * (dMax : ℝ) ^ 2 / (V l : ℝ) + 5 * (dMax : ℝ) * Real.sqrt Q_bd + (dMax : ℝ) * δ_m)) := by
  set E_bd : ℝ := (2 : ℝ) ^ dMax * (136 * (4 : ℝ) ^ dMax * (dMax : ℝ) ^ 2 * δ_s +
    2 * (dMax : ℝ) ^ 2 / (V l : ℝ) + 5 * (dMax : ℝ) * Real.sqrt Q_bd + (dMax : ℝ) * δ_m)
  have hE_nn : 0 ≤ E_bd := by dsimp only [E_bd]; have := V_real_pos l; positivity
  intro ms
  induction ms with
  | nil => intro _; simp [qExpR]
  | cons m ms' ih =>
    intro hdeg
    have hm_deg : m.deg ≤ dMax := hdeg m List.mem_cons_self
    have hms_deg : ∀ m' ∈ ms', m'.deg ≤ dMax := fun m' hm' => hdeg m' (List.mem_cons_of_mem m hm')
    simp only [List.map_cons, List.sum_cons, qExpR_add, mul_add, Finset.sum_add_distrib]
    have hsplit : (qExpR τ m.op + qExpR τ (ms'.map TMon.op).sum) -
        ((∑ ω0 : Ω0, E0.prob ω0 * m.cl (mBar ω0)) +
         ∑ ω0 : Ω0, E0.prob ω0 * (ms'.map (fun m' => m'.cl (mBar ω0))).sum) =
        (qExpR τ m.op - ∑ ω0 : Ω0, E0.prob ω0 * m.cl (mBar ω0)) +
        (qExpR τ (ms'.map TMon.op).sum - ∑ ω0 : Ω0, E0.prob ω0 * (ms'.map (fun m' => m'.cl (mBar ω0))).sum) := by
      ring
    rw [hsplit]
    have htri := abs_add_le (qExpR τ m.op - ∑ ω0 : Ω0, E0.prob ω0 * m.cl (mBar ω0))
      (qExpR τ (ms'.map TMon.op).sum - ∑ ω0 : Ω0, E0.prob ω0 * (ms'.map (fun m' => m'.cl (mBar ω0))).sum)
    have hm_bd : |qExpR τ m.op - ∑ ω0 : Ω0, E0.prob ω0 * m.cl (mBar ω0)| ≤ |m.coeff| * E_bd := by
      unfold TMon.op TMon.cl
      rw [qExpR_smul, show ∑ ω0 : Ω0, E0.prob ω0 * (m.coeff * ∏ i : Fin m.deg, T_cl l (m.fn i) (m.ax i) (mBar ω0)) =
          m.coeff * ∑ ω0 : Ω0, E0.prob ω0 * ∏ i : Fin m.deg, T_cl l (m.fn i) (m.ax i) (mBar ω0) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω0 _ => by ring,
        ← mul_sub, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have ha := qExpR_T_op_fin_approx hτ E0 n0 mBar hn0 hmBar hQ_nn hδm_nn hδs_nn hQ hdrift hsupp
        m.deg m.fn m.hfn m.ax
      refine ha.trans ?_
      have hd_r : (m.deg : ℝ) ≤ (dMax : ℝ) := by exact_mod_cast hm_deg
      have h2p : (2 : ℝ) ^ m.deg ≤ (2 : ℝ) ^ dMax := pow_le_pow_right₀ (by norm_num) hm_deg
      have h4p : (4 : ℝ) ^ m.deg ≤ (4 : ℝ) ^ dMax := pow_le_pow_right₀ (by norm_num) hm_deg
      have hd2 : (m.deg : ℝ) ^ 2 ≤ (dMax : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hd_r 2
      have hVpos : (0 : ℝ) < V l := V_real_pos l
      have hinner : 136 * (4 : ℝ) ^ m.deg * (m.deg : ℝ) ^ 2 * δ_s + 2 * (m.deg : ℝ) ^ 2 / (V l : ℝ) +
            5 * (m.deg : ℝ) * Real.sqrt Q_bd + (m.deg : ℝ) * δ_m ≤
          136 * (4 : ℝ) ^ dMax * (dMax : ℝ) ^ 2 * δ_s + 2 * (dMax : ℝ) ^ 2 / (V l : ℝ) +
            5 * (dMax : ℝ) * Real.sqrt Q_bd + (dMax : ℝ) * δ_m := by
        have ht1 : 136 * (4 : ℝ) ^ m.deg * (m.deg : ℝ) ^ 2 * δ_s ≤ 136 * (4 : ℝ) ^ dMax * (dMax : ℝ) ^ 2 * δ_s :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h4p (by norm_num)) hd2
            (sq_nonneg _) (by positivity)) hδs_nn
        have ht2 : 2 * (m.deg : ℝ) ^ 2 / (V l : ℝ) ≤ 2 * (dMax : ℝ) ^ 2 / (V l : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hd2]) hVpos.le
        have ht3 : 5 * (m.deg : ℝ) * Real.sqrt Q_bd ≤ 5 * (dMax : ℝ) * Real.sqrt Q_bd :=
          mul_le_mul_of_nonneg_right (by linarith only [hd_r]) (Real.sqrt_nonneg _)
        have ht4 : (m.deg : ℝ) * δ_m ≤ (dMax : ℝ) * δ_m := mul_le_mul_of_nonneg_right hd_r hδm_nn
        linarith only [ht1, ht2, ht3, ht4]
      exact mul_le_mul h2p hinner (by positivity) (by positivity)
    have hih := ih hms_deg
    linarith only [htri, hm_bd, hih, show (|m.coeff| + (ms'.map (fun m' => |m'.coeff|)).sum) * E_bd =
      |m.coeff| * E_bd + (ms'.map (fun m' => |m'.coeff|)).sum * E_bd by ring]

noncomputable def K_op (l : ℕ) (b : ℝ) (a c : Fin 3) : Mat l :=
  ∑ idx : Fin 9, A_helix l b idx a * A_helix l b idx c

lemma K_op_eq_sum3 (l : ℕ) (b : ℝ) (a c : Fin 3) :
    K_op l b a c = ∑ k : Fin 3,
      (C_op l k a * C_op l k c + S_op l k a * S_op l k c + B_op l b k a * B_op l b k c) := by
  unfold K_op
  have h9 : ∀ f : Fin 9 → Mat l, ∑ idx : Fin 9, f idx =
      (f 0 + f 3 + f 6) + (f 1 + f 4 + f 7) + (f 2 + f 5 + f 8) := fun f => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8))))))) = _
    abel
  rw [h9, Fin.sum_univ_three]
  change (C_op l 0 a * C_op l 0 c + S_op l 0 a * S_op l 0 c + B_op l b 0 a * B_op l b 0 c) +
      (C_op l 1 a * C_op l 1 c + S_op l 1 a * S_op l 1 c + B_op l b 1 a * B_op l b 1 c) +
      (C_op l 2 a * C_op l 2 c + S_op l 2 a * S_op l 2 c + B_op l b 2 a * B_op l b 2 c) = _
  rfl

noncomputable def B_mons (l : ℕ) (b : ℝ) (k a : Fin 3) : List (TMon l) :=
  (List.finRange 3).flatMap fun p =>
    (List.finRange 3).flatMap fun q =>
      [TMon.pair l ((2 * b)⁻¹ * leviCivita a p q) (fCos l k) (fSin l k)
          (abs_fCos_le l k) (abs_fSin_le l k) p q,
       TMon.pair l ((2 * b)⁻¹ * leviCivita a p q) (fSin l k) (fCos l k)
          (abs_fSin_le l k) (abs_fCos_le l k) q p]

lemma list_sum_finRange3 {M : Type*} [AddCommMonoid M] (g : Fin 3 → M) :
    ((List.finRange 3).map g).sum = ∑ i : Fin 3, g i := by
  rw [Fin.sum_univ_three]; simp [List.finRange]; abel

lemma list_flatMap_sum {α M : Type*} [AddCommMonoid M] (L : List α) (f : α → List M) :
    (L.flatMap f).sum = (L.map (fun x => (f x).sum)).sum := by
  induction L with
  | nil => simp
  | cons x L' ih => simp [List.flatMap_cons, List.sum_append, ih]

lemma B_mons_op (l : ℕ) (b : ℝ) (k a : Fin 3) :
    ((B_mons l b k a).map TMon.op).sum = B_op l b k a := by
  unfold B_mons B_op
  rw [List.map_flatMap, list_flatMap_sum, list_sum_finRange3, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [List.map_flatMap, list_flatMap_sum, list_sum_finRange3, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, TMon.pair_op]
  rw [Complex.ofReal_mul, ← smul_smul, ← smul_smul, ← smul_add, ← smul_add]
  rfl

lemma B_mons_cl (l : ℕ) (b : ℝ) (k a : Fin 3) (u : Field l) :
    ((B_mons l b k a).map (fun m => m.cl u)).sum = bVec l b u k a := by
  unfold B_mons
  rw [List.map_flatMap, list_flatMap_sum, list_sum_finRange3]
  have hterm : ∀ p : Fin 3, (((List.finRange 3).flatMap fun q =>
      [TMon.pair l ((2 * b)⁻¹ * leviCivita a p q) (fCos l k) (fSin l k)
          (abs_fCos_le l k) (abs_fSin_le l k) p q,
       TMon.pair l ((2 * b)⁻¹ * leviCivita a p q) (fSin l k) (fCos l k)
          (abs_fSin_le l k) (abs_fCos_le l k) q p]).map (fun m => m.cl u)).sum =
      ∑ q : Fin 3, b⁻¹ * (leviCivita a p q * cVec l u k p * sVec l u k q) := fun p => by
    rw [List.map_flatMap, list_flatMap_sum, list_sum_finRange3]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, TMon.pair_cl,
      T_cl_fCos_eq_cVec, T_cl_fSin_eq_sVec]
    rw [mul_inv]; ring
  simp_rw [hterm]
  unfold bVec vcross
  fin_cases a <;> simp [Fin.sum_univ_three, leviCivita] <;> ring

lemma B_mons_deg (l : ℕ) (b : ℝ) (k a : Fin 3) :
    ∀ m ∈ B_mons l b k a, m.deg ≤ 2 := by
  intro m hm
  unfold B_mons at hm
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨p, _, q, _, rfl | rfl⟩ <;> exact le_rfl

lemma B_mons_coeff (l : ℕ) {b : ℝ} (hb : 0 < b) (k a : Fin 3) :
    ((B_mons l b k a).map (fun m => |m.coeff|)).sum = 2 / b := by
  unfold B_mons
  rw [List.map_flatMap, list_flatMap_sum, list_sum_finRange3]
  have h1 : ∀ p : Fin 3, (((List.finRange 3).flatMap fun q =>
      [TMon.pair l ((2 * b)⁻¹ * leviCivita a p q) (fCos l k) (fSin l k)
          (abs_fCos_le l k) (abs_fSin_le l k) p q,
       TMon.pair l ((2 * b)⁻¹ * leviCivita a p q) (fSin l k) (fCos l k)
          (abs_fSin_le l k) (abs_fCos_le l k) q p]).map (fun m => |m.coeff|)).sum =
      b⁻¹ * ∑ q : Fin 3, |leviCivita a p q| := fun p => by
    rw [List.map_flatMap, list_flatMap_sum, list_sum_finRange3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, TMon.pair,
      abs_mul, abs_of_pos (inv_pos.mpr (by linarith only [hb] : (0 : ℝ) < 2 * b))]
    rw [mul_inv]; ring
  simp_rw [h1, ← Finset.mul_sum, sum_abs_leviCivita, div_eq_mul_inv]; ring

noncomputable def K_mons (l : ℕ) (b : ℝ) (a c : Fin 3) : List (TMon l) :=
  (List.finRange 3).flatMap fun k =>
    [TMon.pair l 1 (fCos l k) (fCos l k) (abs_fCos_le l k) (abs_fCos_le l k) a c,
     TMon.pair l 1 (fSin l k) (fSin l k) (abs_fSin_le l k) (abs_fSin_le l k) a c] ++
    listProdMons (B_mons l b k a) (B_mons l b k c)

lemma K_mons_op (l : ℕ) (b : ℝ) (a c : Fin 3) :
    ((K_mons l b a c).map TMon.op).sum = K_op l b a c := by
  unfold K_mons
  rw [List.map_flatMap, list_flatMap_sum, list_sum_finRange3, K_op_eq_sum3]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, TMon.pair_op, Complex.ofReal_one, one_smul, listProdMons_op, B_mons_op]
  rfl

lemma K_mons_cl (l : ℕ) (b : ℝ) (a c : Fin 3) (u : Field l) :
    ((K_mons l b a c).map (fun m => m.cl u)).sum = KMacro l b u a c := by
  unfold K_mons KMacro
  rw [List.map_flatMap, list_flatMap_sum, list_sum_finRange3]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, TMon.pair_cl, one_mul, T_cl_fCos_eq_cVec, T_cl_fSin_eq_sVec,
    listProdMons_cl, B_mons_cl]

lemma K_mons_deg (l : ℕ) (b : ℝ) (a c : Fin 3) :
    ∀ m ∈ K_mons l b a c, m.deg ≤ 4 := by
  intro m hm
  unfold K_mons at hm
  simp only [List.mem_flatMap, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨k, _, (rfl | rfl) | hprod⟩
  · exact by norm_num [TMon.pair]
  · exact by norm_num [TMon.pair]
  · exact listProdMons_deg (B_mons_deg l b k a) (B_mons_deg l b k c) m hprod

lemma K_mons_coeff (l : ℕ) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (a c : Fin 3) :
    ((K_mons l b a c).map (fun m => |m.coeff|)).sum ≤ 18 / b ^ 2 := by
  unfold K_mons
  rw [List.map_flatMap, list_flatMap_sum, list_sum_finRange3]
  have h1 : ∀ k : Fin 3, (([TMon.pair l 1 (fCos l k) (fCos l k) (abs_fCos_le l k) (abs_fCos_le l k) a c,
      TMon.pair l 1 (fSin l k) (fSin l k) (abs_fSin_le l k) (abs_fSin_le l k) a c] ++
      listProdMons (B_mons l b k a) (B_mons l b k c)).map (fun m => |m.coeff|)).sum =
      2 + 4 / b ^ 2 := fun k => by
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, TMon.pair, abs_one, listProdMons_coeff, B_mons_coeff l hb0]
    ring
  simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hb2 : b ^ 2 ≤ 1 := by nlinarith only [hb0, hb1]
  have h6 : (6 : ℝ) ≤ 6 / b ^ 2 := by rw [le_div_iff₀ (pow_pos hb0 2)]; nlinarith only [hb2]
  linarith only [h6, show (3 : ℝ) * (2 + 4 / b ^ 2) = 6 + 12 / b ^ 2 by ring,
    show 18 / b ^ 2 = 6 / b ^ 2 + 12 / b ^ 2 by ring]

lemma list_sum_conjTranspose_poly {n : Type*} [Fintype n] [DecidableEq n] :
    ∀ (L : List (Matrix n n ℂ)), (L.sum)ᴴ = (L.map Matrix.conjTranspose).sum := by
  intro L
  induction L with
  | nil => simp
  | cons A L' ih => simp [Matrix.conjTranspose_add, ih]

noncomputable def D_sq_mons (l : ℕ) (b : ℝ) (a c : Fin 3) (t : ℝ) : List (TMon l) :=
  let dm := K_mons l b a c ++ [TMon.const l (-t)]
  listProdMons (dm.map TMon.conj) dm

lemma D_sq_mons_op (l : ℕ) (b : ℝ) (a c : Fin 3) (t : ℝ) :
    ((D_sq_mons l b a c t).map TMon.op).sum =
      (K_op l b a c - (t : ℂ) • (1 : Mat l))ᴴ * (K_op l b a c - (t : ℂ) • (1 : Mat l)) := by
  unfold D_sq_mons
  dsimp only
  set dm := K_mons l b a c ++ [TMon.const l (-t)]
  have hdm : (dm.map TMon.op).sum = K_op l b a c - (t : ℂ) • (1 : Mat l) := by
    dsimp only [dm]
    rw [List.map_append, List.sum_append, K_mons_op, List.map_singleton, List.sum_singleton,
      TMon.const_op, Complex.ofReal_neg, neg_smul, sub_eq_add_neg]
  have hdm_h : ((dm.map TMon.conj).map TMon.op).sum = (dm.map TMon.op).sumᴴ := by
    rw [list_sum_conjTranspose_poly, List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun m _ => TMon.conj_op m)
  rw [listProdMons_op, hdm_h, hdm]

lemma D_sq_mons_cl (l : ℕ) (b : ℝ) (a c : Fin 3) (t : ℝ) (u : Field l) :
    ((D_sq_mons l b a c t).map (fun m => m.cl u)).sum = (KMacro l b u a c - t) ^ 2 := by
  unfold D_sq_mons
  dsimp only
  set dm := K_mons l b a c ++ [TMon.const l (-t)]
  have hdm : (dm.map (fun m => m.cl u)).sum = KMacro l b u a c - t := by
    dsimp only [dm]
    rw [List.map_append, List.sum_append, K_mons_cl, List.map_singleton, List.sum_singleton,
      TMon.const_cl, sub_eq_add_neg]
  have hdm_c : ((dm.map TMon.conj).map (fun m => m.cl u)).sum = (dm.map (fun m => m.cl u)).sum := by
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun m _ => TMon.conj_cl m u)
  rw [listProdMons_cl, hdm_c, hdm, sq]

lemma D_sq_mons_deg (l : ℕ) (b : ℝ) (a c : Fin 3) (t : ℝ) :
    ∀ m ∈ D_sq_mons l b a c t, m.deg ≤ 8 := by
  unfold D_sq_mons; dsimp only
  have hdm : ∀ m ∈ K_mons l b a c ++ [TMon.const l (-t)], m.deg ≤ 4 := by
    intro m hm; simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hk | rfl
    · exact K_mons_deg l b a c m hk
    · exact by norm_num [TMon.const]
  have hdm_c : ∀ m ∈ (K_mons l b a c ++ [TMon.const l (-t)]).map TMon.conj, m.deg ≤ 4 := by
    intro m hm; rcases List.mem_map.mp hm with ⟨m0, hm0, rfl⟩
    exact hdm m0 hm0
  exact listProdMons_deg hdm_c hdm

lemma D_sq_mons_coeff (l : ℕ) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (a c : Fin 3) {t : ℝ} (ht : |t| ≤ 1) :
    ((D_sq_mons l b a c t).map (fun m => |m.coeff|)).sum ≤ 361 / b ^ 4 := by
  unfold D_sq_mons; dsimp only
  set dm := K_mons l b a c ++ [TMon.const l (-t)]
  have hdm_c : ((dm.map TMon.conj).map (fun m => |m.coeff|)).sum = (dm.map (fun m => |m.coeff|)).sum := by
    rw [List.map_map]; rfl
  have hdm_le : (dm.map (fun m => |m.coeff|)).sum ≤ 19 / b ^ 2 := by
    dsimp only [dm]
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hK := K_mons_coeff l hb0 hb1 a c
    have ht_le : |(-t)| ≤ 1 / b ^ 2 := by
      rw [abs_neg]
      have hb2 : b ^ 2 ≤ 1 := by nlinarith only [hb0, hb1]
      have h1 : (1 : ℝ) ≤ 1 / b ^ 2 := by rw [le_div_iff₀ (pow_pos hb0 2)]; linarith only [hb2]
      linarith only [ht, h1]
    change (K_mons l b a c |>.map (fun m => |m.coeff|)).sum + |(-t)| ≤ 19 / b ^ 2
    linarith only [hK, ht_le, show 19 / b ^ 2 = 18 / b ^ 2 + 1 / b ^ 2 by ring]
  have hnn : 0 ≤ (dm.map (fun m => |m.coeff|)).sum :=
    List.sum_nonneg fun x hx => by rcases List.mem_map.mp hx with ⟨m, _, rfl⟩; exact abs_nonneg _
  rw [listProdMons_coeff, hdm_c]
  exact (mul_le_mul hdm_le hdm_le hnn (by positivity)).trans_eq (by ring)

end TMonAlgebra

end Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation
