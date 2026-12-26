import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U57
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger058 for the common LinnikFiveUnconditional environment.

/- HemlockChain -/
section
/-! A quadratic energy that varies with the tilt. -/
namespace Linnik2.Hemlock
open GBLin.Pressure Finset Ferric
noncomputable section

/-! The folded transfer dominates the complex Fourier chain as in BinaryPressure. -/

theorem fl_nonneg (r : ℝ) : 0 ≤ fllam r :=
  Finset.sum_nonneg fun _ _ => by have := rate_nn r; positivity

theorem dom_Mm_nonneg {r : ℝ} (hr : 0 ≤ r) (i j : ℕ) : 0 ≤ Mm r i j := by
  unfold Mm
  refine add_nonneg (bR_nonneg _ hr) ?_
  split_ifs
  · exact bR_nonneg _ hr
  · exact le_rfl

/-- Splitting a sum over `[-9, 9]` into the frequencies `0..9` and their negatives. -/
theorem dom_sum_Icc (f : ℤ → ℝ) :
    ∑ i ∈ Icc (-9 : ℤ) 9, f i =
      ∑ j ∈ range 10, (f j + if 0 < j then f (-(j : ℤ)) else 0) := by
  have h1 : ∑ i ∈ Icc (-9 : ℤ) 9, f i = ∑ k ∈ range 19, f ((k : ℤ) - 9) := by
    refine Finset.sum_nbij' (fun x => (x + 9).toNat) (fun k => (k : ℤ) - 9) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_Icc, Finset.mem_range] at *
      omega
    · intro a ha
      simp only [Finset.mem_Icc, Finset.mem_range] at *
      omega
    · intro a ha
      simp only [Finset.mem_Icc] at *
      omega
    · intro a ha
      simp only [Finset.mem_range] at *
      omega
    · intro a ha
      simp only [Finset.mem_Icc] at *
      congr 1
      omega
  rw [h1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

/-- Folding the `[-9, 9]` convolution into the matrix `Mm`. -/
theorem dom_fold (r : ℝ) (u : ℕ → ℝ) (m : ℤ) :
    ∑ i ∈ Icc (-9 : ℤ) 9, u i.natAbs * bR (2 * m - i) r =
      ∑ j ∈ range 10, Mm r m.natAbs j * u j := by
  rw [dom_sum_Icc]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold Mm
  obtain ⟨a, rfl | rfl⟩ : ∃ a : ℕ, m = a ∨ m = -a := ⟨m.natAbs, Int.natAbs_eq m⟩
  · simp only [Int.natAbs_natCast, Int.natAbs_neg, sub_neg_eq_add]
    split_ifs <;> ring
  · have e1 : 2 * (-(a : ℤ)) - (j : ℤ) = -(2 * a + j) := by ring
    have e2 : 2 * (-(a : ℤ)) - -(j : ℤ) = -(2 * a - j) := by ring
    simp only [Int.natAbs_natCast, Int.natAbs_neg, e1, e2, bR_neg]
    split_ifs with hj
    · ring
    · have hj0 : j = 0 := by omega
      subst hj0
      simp only [Nat.cast_zero, add_zero, sub_zero]
      ring

theorem dom_T (r : ℝ) (hr : 0 ≤ r) (β c : ℤ → ℂ)
    (hβ : ∀ h ∈ Icc (-9 : ℤ) 9, ‖β h‖ ≤ bR h r) (u : ℕ → ℝ)
    (hc : ∀ i ∈ Icc (-9 : ℤ) 9, ‖c i‖ ≤ u i.natAbs) (m : ℤ) :
    ‖T β c m‖ ≤ ∑ j ∈ range 10, Mm r m.natAbs j * u j := by
  rw [← dom_fold r u m]
  unfold T
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul]
  have hb : ‖(if -9 ≤ 2 * m - i ∧ 2 * m - i ≤ 9 then β (2 * m - i) else 0)‖ ≤
      bR (2 * m - i) r := by
    split_ifs with h
    · exact hβ _ (Finset.mem_Icc.mpr h)
    · rw [norm_zero]
      exact bR_nonneg _ hr
  exact mul_le_mul (hc i hi) hb (norm_nonneg _) ((norm_nonneg _).trans (hc i hi))

/-- The dominating vectors `v_k = M(r_k) ⋯ M(r_1) e_0`. -/
noncomputable def domV (r : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun i => if i = 0 then 1 else 0
  | k + 1 => fun i => ∑ j ∈ range 10, Mm (r (k + 1)) i j * domV r k j

theorem domV_nonneg (n : ℕ) (r : ℕ → ℝ) (hr : ∀ j ∈ Icc 1 n, 0 ≤ r j) :
    ∀ k ≤ n, ∀ i, 0 ≤ domV r k i := by
  intro k
  induction k with
  | zero =>
    intro _ i
    simp only [domV]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  | succ k ih =>
    intro hk i
    simp only [domV]
    refine Finset.sum_nonneg fun j _ =>
      mul_nonneg (dom_Mm_nonneg (hr (k + 1) ?_) i j) (ih (by omega) j)
    exact Finset.mem_Icc.mpr ⟨by omega, hk⟩

theorem dom_chain (n : ℕ) (r : ℕ → ℝ) (hr : ∀ j ∈ Icc 1 n, 0 ≤ r j)
    (β : ℕ → ℤ → ℂ) (hβ : ∀ j ∈ Icc 1 n, ∀ h ∈ Icc (-9 : ℤ) 9, ‖β j h‖ ≤ bR h (r j)) :
    ∀ k ≤ n, ∀ m ∈ Icc (-9 : ℤ) 9, ‖chain β d0 k m‖ ≤ domV r k m.natAbs := by
  intro k
  induction k with
  | zero =>
    intro _ m _
    simp only [chain, d0, domV]
    by_cases hm : m = 0
    · subst hm
      simp
    · simp [hm]
  | succ k ih =>
    intro hk m _
    have hj : k + 1 ∈ Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hk⟩
    simp only [chain, domV]
    exact dom_T (r (k + 1)) (hr _ hj) (β (k + 1)) _ (hβ _ hj) _ (ih (by omega)) m

def lastTilt (d j : ℕ) := if (j-1) % d = 0 then j else j-1
def bill (d : ℕ) (r : ℕ → ℝ) (j : ℕ) :=
  rate (r j) - 0.053 * (r j - r (lastTilt d j)) ^ 2

def capital (r : ℕ → ℝ) (k : ℕ) :=
  if k = 0 then W (domV r k) else high (r k) (domV r k)

lemma step (n d k : ℕ) {r : ℕ → ℝ} (hr : ∀ j ∈ Icc 1 n, 0 ≤ r j ∧ r j ≤ 4/3)
    (hk : k+1 ≤ n) : low (r (k+1)) (domV r k) ≤
    factor ((r (k+1) - r (lastTilt d (k+1)))^2) * capital r k := by
  rw [lastTilt]
  split_ifs with hm
  · rw [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)]
    simp only [factor,mul_zero,neg_zero,Real.exp_zero,one_mul]
    unfold capital low high
    split_ifs <;> linarith only [E_nn (r (k+1)) (domV r k),E_nn (r k) (domV r k)]
  have hp : 0 < k := Nat.pos_of_ne_zero <| by intro h; simp [h] at hm
  rw [Nat.add_sub_cancel,capital,ite_eq_right hp.ne']
  exact jump (domV_nonneg n r (fun j hj => (hr j hj).1) k (by omega))
    (hr k (mem_Icc.mpr (by omega))) (hr (k+1) (mem_Icc.mpr (by omega)))

end
end Linnik2.Hemlock

end

/- HemlockCapital -/
section
/-! A quadratic energy that varies with the tilt. -/
namespace Linnik2.Hemlock
open GBLin.Pressure Finset Ferric
noncomputable section

open Real
lemma accumulate (ha : Good) (d n : ℕ) (r : ℕ → ℝ)
    (hr : ∀ j ∈ Icc 1 n, 0 ≤ r j ∧ r j ≤ 4/3) :
    ∀ k ≤ n, capital r k ≤ (10:ℝ)^8 * exp (2 * ∑ j ∈ Icc 1 k, bill d r j) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [capital,domV,W,form,w,lead]
    norm_num
  | succ k ih =>
    intro hk
    have hj := hr (k+1) (mem_Icc.mpr (by omega))
    have hx := ha _ hj.1 hj.2 (domV r k)
    rw [capital,ite_eq_right (by omega : k+1 ≠ 0)]
    refine hx.trans ((mul_le_mul_of_nonneg_left (step n d k hr hk) (fl_nonneg _)).trans ?_)
    have ht := mul_le_mul_of_nonneg_left (ih (by omega))
      (show 0 ≤ factor ((r (k+1) - r (lastTilt d (k+1))) ^ 2) from (exp_pos _).le)
    refine (mul_le_mul (fl_le_exp _) ht ?_ (exp_pos _).le).trans ?_
    · unfold factor
      have hp := domV_nonneg n r (fun j hj => (hr j hj).1) k (by omega)
      have hw : 0 ≤ capital r k := by
        rw [capital]
        split_ifs
        · exact le_trans (by positivity) (base hp)
        exact le_trans (by positivity) (lead_charge hp _)
      positivity
    rw [sum_Icc_succ_top (show 1 ≤ k+1 by omega),factor]
    have he (a b c Y : ℝ) : exp a * (exp b * (Y * exp c)) = Y*exp (a+b+c) := by
      rw [exp_add,exp_add];ring
    rw [he,bill]
    exact le_of_eq (by congr 2;ring)

theorem chain_limit (ha : Good) (d n : ℕ) (r : ℕ → ℝ)
    (hr : ∀ j ∈ Finset.Icc 1 n, 0 ≤ r j ∧ r j ≤ 4 / 3) (β : ℕ → ℤ → ℂ)
    (hβ : ∀ j ∈ Finset.Icc 1 n, ∀ h ∈ Finset.Icc (-9 : ℤ) 9, ‖β j h‖ ≤ bR h (r j)) :
    ‖chain β d0 n 0‖ ≤ Real.exp (∑ j ∈ Finset.Icc 1 n, bill d r j) := by
  have hr0 : ∀ j ∈ Icc 1 n, 0 ≤ r j := fun j hj => (hr j hj).1
  have hv := domV_nonneg n r hr0 n le_rfl
  have h : (10:ℝ)^8 * domV r n 0 ^ 2 ≤ capital r n := by
    rw [capital]
    split_ifs
    · exact base hv
    exact lead_charge hv _
  have ht := h.trans (accumulate ha d n r hr n le_rfl)
  rw [two_mul,exp_add,←sq] at ht
  exact (dom_chain n r hr0 β hβ n le_rfl 0 (by simp)).trans
    ((sq_le_sq₀ (hv 0) (exp_pos _).le).mp
      (le_of_mul_le_mul_left ht (by norm_num)))

end
end Linnik2.Hemlock

end

/- HemlockPoly -/
section
/-! A quadratic energy that varies with the tilt. -/
namespace Linnik2.Hemlock
open GBLin.Pressure Finset Ferric
noncomputable section

def sizeOk : Bool :=
  (List.range 10).all (fun i => (List.range 10).all (fun j => decide ((field i j).length ≤ 23)))

theorem table_size : sizeOk = true := by decide +kernel

end
end Linnik2.Hemlock

end

/- HemlockEntry -/
section
/-! A quadratic energy that varies with the tilt. -/
namespace Linnik2.Hemlock
open GBLin.Pressure Finset Ferric
noncomputable section

/-! Evaluation of the integer polynomials. The transfer matrix formula is adapted
from GBLin.Pressure, BinaryPressure. -/
theorem qd_ev_padd (p q : List ℤ) (x : ℝ) : ev (padd p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [padd, ev]
  | cons a p ih =>
    cases q with
    | nil => simp [padd, ev]
    | cons b q => simp only [padd, ev, ih]; push_cast; ring

theorem qd_ev_psmul (c : ℤ) (p : List ℤ) (x : ℝ) : ev (psmul c p) x = c * ev p x := by
  induction p with
  | nil => simp [psmul, ev]
  | cons a p ih => simp only [psmul, ev, ih]; push_cast; ring

theorem qd_ev_pmul (p q : List ℤ) (x : ℝ) : ev (pmul p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [pmul, ev]
  | cons a p ih =>
    cases q with
    | nil => simp [pmul, ev]
    | cons b q =>
      simp only [pmul]
      split_ifs with ha
      · simp only [ev, ih, ha]; push_cast; ring
      · rw [qd_ev_padd, qd_ev_psmul]; simp only [ev, ih]; push_cast; ring

/-- `ev` of a list of length at most `N` as a coefficient sum. -/
theorem qd_ev_eq_sum (p : List ℤ) (x : ℝ) (N : ℕ) (hp : p.length ≤ N) :
    ev p x = ∑ k ∈ range N, ((p.getD k 0 : ℤ) : ℝ) * x ^ k := by
  induction p generalizing N with
  | nil => simp [ev]
  | cons a p ih =>
    cases N with
    | zero => simp at hp
    | succ N =>
      rw [Finset.sum_range_succ', ev, ih N (by simpa using hp), Finset.mul_sum]
      simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      ring

theorem qd_foldr (F : ℕ → List ℤ) (x : ℝ) (n : ℕ) (init : List ℤ) :
    ev ((List.range n).foldr (fun h acc => padd (F h) acc) init) x =
      ∑ h ∈ range n, ev (F h) x + ev init x := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldr_append, ih, Finset.sum_range_succ]
    simp only [List.foldr_cons, List.foldr_nil, qd_ev_padd]
    ring

/-! ### Finite tables (kernel computation) -/

theorem qd_table : ∀ n < 37, ∀ k < 11,
    (((bnumL.getD n []).getD k 0 : ℤ) : ℚ) = (Db : ℚ) * bq ((n : ℤ) - 9) k := by
  decide +kernel

theorem qd_len : ∀ n < 37, (bnumL.getD n []).length ≤ 11 := by
  decide +kernel
/-! ### Rows, matrix entries and `fllam` -/

theorem qd_brow (h : ℤ) (h1 : -9 ≤ h) (h2 : h ≤ 27) (r : ℝ) :
    ev (brow h) r = (Db : ℝ) * bR h r := by
  obtain ⟨n, hn, rfl⟩ : ∃ n : ℕ, n < 37 ∧ h = (n : ℤ) - 9 :=
    ⟨(h + 9).toNat, by omega, by omega⟩
  have hb : brow ((n : ℤ) - 9) = bnumL.getD n [] := by simp [brow]
  rw [hb, qd_ev_eq_sum _ r 11 (qd_len n hn), bR, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hq : (((bnumL.getD n []).getD k 0 : ℤ) : ℝ) = (Db : ℝ) * (bq ((n : ℤ) - 9) k : ℝ) := by
    exact_mod_cast qd_table n hn k (Finset.mem_range.mp hk)
  rw [hq]
  ring

theorem qd_Mint (i j : ℕ) (hi : i < 10) (hj : j < 10) (r : ℝ) :
    ev (Mint i j) r = (Db : ℝ) * Mm r i j := by
  unfold Mint Mm
  rw [qd_ev_padd, qd_brow _ (by omega) (by omega)]
  split_ifs with h0
  · rw [qd_brow _ (by omega) (by omega)]
    ring
  · simp [ev]

theorem qd_lint (r : ℝ) : ev fllintL r = (flDl : ℝ) * fllam r := by
  simp only [fllam, rate, Finset.sum_range_succ, Finset.sum_range_zero, fllintL, ev, flDl]
  norm_num [Nat.factorial]
  ring
lemma ev_side (a : ℤ) (i j : ℕ) (r : ℝ) :
    ev (side a i j) r = 125*w i j + (a:ℝ)*Z r i j := by
  simp only [side,Z,w]
  split_ifs with h
  · obtain ⟨hu,ht,hs⟩ := h
    rw [hu,hs,←Int.cast_add,ht]
    simp [ev]
  simp only [ev]
  push_cast
  ring

lemma ev_term (i j h k : ℕ) (hi : i < 10) (hj : j < 10)
    (hh : h < 10) (hk : k < 10) (r : ℝ) :
    ev (term i j h k) r =
    (Db : ℝ)^2 * ((125*w h k+27*Z r h k)*Mm r h i*Mm r k j) := by
  have he : term i j h k = pmul (side 27 h k) (pmul (Mint h i) (Mint k j)) := by
    simp only [term]
    split_ifs with hx
    · rw [hx];rfl
    rfl
  rw [he,qd_ev_pmul,qd_ev_pmul,ev_side,qd_Mint h i hh hi,qd_Mint k j hk hj]
  push_cast
  ring

lemma ev_field (i j : ℕ) (hi : i < 10) (hj : j < 10) (r : ℝ) :
    ev (field i j) r =
      125*(Db:ℝ)^2*(flDl:ℝ) * (fllam r * (w i j-0.216*Z r i j) -
      ∑ h ∈ range 10, ∑ k ∈ range 10, (w h k+0.216*Z r h k)*Mm r h i*Mm r k j) := by
  have hs : (∑ h ∈ range 10, ev (inner i j h) r) =
      (125*(Db:ℝ)^2)*(∑ h ∈ range 10, ∑ k ∈ range 10,
        (w h k+0.216*Z r h k)*Mm r h i*Mm r k j) := by
    rw [mul_sum]
    refine sum_congr rfl fun h hh => ?_
    rw [inner,qd_foldr,ev,add_zero,mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [ev_term i j h k hi hj (mem_range.mp hh) (mem_range.mp hk)]
    ring
  rw [field,qd_ev_padd,qd_ev_psmul,qd_ev_psmul,qd_ev_pmul,qd_foldr,hs,
    ev_side,qd_lint, ev]
  push_cast
  ring

end
end Linnik2.Hemlock

end

/- HemlockAlgebra -/
section
/-! A quadratic energy that varies with the tilt. -/
namespace Linnik2.Hemlock
open GBLin.Pressure Finset Ferric
noncomputable section

lemma form_add (M : ℕ → ℕ → ℝ) (v : ℕ → ℝ) (t : ℝ) :
    form (fun i j => w i j + t*M i j) v = W v + t*form M v := by
  simp only [W,form,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

lemma contract (M : ℕ → ℕ → ℝ) (r : ℝ) (v : ℕ → ℝ) :
    form M (follow r v) =
    form (fun i j => ∑ h ∈ range 10, ∑ k ∈ range 10, M h k*Mm r h i*Mm r k j) v := by
  let R := range 10
  let F (h k i j : ℕ) := M h k * (Mm r h i * v i) * (Mm r k j * v j)
  calc
    _ = ∑ h ∈ R, ∑ k ∈ R, ∑ i ∈ R, ∑ j ∈ R, F h k i j := by
      simp only [form,follow,R,mul_sum,sum_mul,F]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ h ∈ R, ∑ i ∈ R, ∑ j ∈ R, ∑ k ∈ R, F h k i j := by
      refine sum_congr rfl fun h _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i ∈ R, ∑ j ∈ R, ∑ h ∈ R, ∑ k ∈ R, F h k i j := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      simp only [form,sum_mul,R,F]
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
      ring

lemma quadratic (v : ℕ → ℝ) (r : ℝ) :
    form (fun i j => ev (field i j) r) v =
      125*(Db:ℝ)^2*(flDl:ℝ) * (fllam r * low r v - high r (follow r v)) := by
  have hl : low r v = form (fun i j => w i j + -0.216*Z r i j) v := by
    rw [form_add,low,E];ring
  have hh : high r (follow r v) = form (fun i j =>
      ∑ h ∈ range 10, ∑ k ∈ range 10, (w h k+0.216*Z r h k)*Mm r h i*Mm r k j) v := by
    rw [←contract (fun h k => w h k+0.216*Z r h k) r v,form_add];rfl
  rw [hl,hh]
  simp only [form,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [ev_field i j (mem_range.mp hi) (mem_range.mp hj)]
  ring

end
end Linnik2.Hemlock

end

/- HemlockCompare -/
section
/-! A quadratic energy that varies with the tilt. -/
namespace Linnik2.Hemlock
open GBLin.Pressure Finset Ferric
noncomputable section

/-! Apply Bernstein positivity via the kernel calculations in GBLin.Pressure. -/
private theorem pc_mat_kmat (a d : ℤ) (k i j : ℕ) (hi : i < 10) (hj : j < 10) :
    mat (flkmat (center a d) k) i j = (bern 22 (scale a d i j)).getD k 0 := by
  simp only [mat, flkmat, center, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, List.getElem?_range hj, Option.map_some, Option.getD_some]

private theorem pc_interval
    (hC : ∀ (e a d : ℤ), e ≠ 0 → ∀ (N : ℕ) (p : List ℤ), p.length ≤ N + 1 →
      ∀ t : ℝ, ev (hcomp e a d N p) t = (e : ℝ) ^ N * ev p ((a + d * t) / e))
    (hB : ∀ (N : ℕ) (p : List ℤ), p.length ≤ N + 1 → ∀ t : ℝ,
      ev p t = ∑ k ∈ Finset.range (N + 1), ((bern N p).getD k 0 : ℝ) * (t ^ k * (1 - t) ^ (N - k)))
    (hP : ∀ (n : ℕ) (p : ℤ) (H : List (List ℤ)), 0 < p → symOK n H = true → bpsd n p H = true →
      ∀ y : ℕ → ℝ, 0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (mat H i j : ℝ) * y i * y j)
    (hL : ∀ i j : ℕ, i < 10 → j < 10 → (field i j).length ≤ 23)
    (a d : ℤ) (hOK : valid a d = true) (hd : 0 < d) (r : ℝ)
    (h1 : (a : ℝ) ≤ 60 * r) (h2 : 60 * r ≤ a + d) (y : ℕ → ℝ) :
    0 ≤ ∑ i ∈ range 10, ∑ j ∈ range 10, ev (field i j) r * y i * y j := by
  unfold valid at hOK
  rw [Bool.and_eq_true] at hOK
  obtain ⟨hOK1, hOK2⟩ := hOK
  have hlc : ∀ i j : ℕ, i < 10 → j < 10 → (scale a d i j).length ≤ 23 := by
    intro i j hi hj
    have h := List.all_eq_true.mp (List.all_eq_true.mp hOK1 i (List.mem_range.mpr hi)) j
      (List.mem_range.mpr hj)
    simp only [decide_eq_true_eq] at h
    exact h
  have hk : ∀ k : ℕ, k < 23 →
      symOK 10 (flkmat (center a d) k) = true ∧ bpsd 10 1 (flkmat (center a d) k) = true := by
    intro k hk
    have h := List.all_eq_true.mp hOK2 k (List.mem_range.mpr hk)
    simp only [Bool.and_eq_true] at h
    exact h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdne : (d : ℝ) ≠ 0 := hd'.ne'
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (60 * r - a) / d := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg (by linarith) hd'.le
  have ht1 : t ≤ 1 := by rw [ht, div_le_one₀ hd']; linarith
  have hr : ((a : ℝ) + d * t) / 60 = r := by
    rw [ht, mul_div_cancel₀ _ hdne]; ring
  have key : ∀ i ∈ range 10, ∀ j ∈ range 10, (60 : ℝ) ^ 22 * ev (field i j) r =
      ∑ k ∈ range 23, ((mat (flkmat (center a d) k) i j : ℤ) : ℝ) * (t ^ k * (1 - t) ^ (22 - k)) := by
    intro i hi j hj
    rw [mem_range] at hi hj
    have e1 := hC 60 a d (by norm_num) 22 (field i j) (hL i j hi hj) t
    have e2 := hB 22 (scale a d i j) (hlc i j hi hj) t
    have h6 : ((60 : ℤ) : ℝ) = 60 := by norm_num
    rw [h6, hr] at e1
    rw [← e1, show ev (hcomp 60 a d 22 (field i j)) t = ev (scale a d i j) t from rfl, e2]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [pc_mat_kmat a d k i j hi hj]
  have hsum : (60 : ℝ) ^ 22 * ∑ i ∈ range 10, ∑ j ∈ range 10, ev (field i j) r * y i * y j =
      ∑ k ∈ range 23, (t ^ k * (1 - t) ^ (22 - k)) *
        ∑ i ∈ range 10, ∑ j ∈ range 10, ((mat (flkmat (center a d) k) i j : ℤ) : ℝ) * y i * y j := by
    calc (60 : ℝ) ^ 22 * ∑ i ∈ range 10, ∑ j ∈ range 10, ev (field i j) r * y i * y j
        = ∑ i ∈ range 10, ∑ j ∈ range 10, ∑ k ∈ range 23,
            (t ^ k * (1 - t) ^ (22 - k)) *
              (((mat (flkmat (center a d) k) i j : ℤ) : ℝ) * y i * y j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i hi => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [show (60 : ℝ) ^ 22 * (ev (field i j) r * y i * y j) =
            ((60 : ℝ) ^ 22 * ev (field i j) r) * (y i * y j) by ring, key i hi j hj, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun k _ => by ring)
      _ = ∑ i ∈ range 10, ∑ k ∈ range 23, ∑ j ∈ range 10,
            (t ^ k * (1 - t) ^ (22 - k)) *
              (((mat (flkmat (center a d) k) i j : ℤ) : ℝ) * y i * y j) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ k ∈ range 23, ∑ i ∈ range 10, ∑ j ∈ range 10,
            (t ^ k * (1 - t) ^ (22 - k)) *
              (((mat (flkmat (center a d) k) i j : ℤ) : ℝ) * y i * y j) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
  have hpos : 0 ≤ ∑ k ∈ range 23, (t ^ k * (1 - t) ^ (22 - k)) *
      ∑ i ∈ range 10, ∑ j ∈ range 10, ((mat (flkmat (center a d) k) i j : ℤ) : ℝ) * y i * y j := by
    refine Finset.sum_nonneg (fun k hk' => mul_nonneg
      (mul_nonneg (pow_nonneg ht0 _) (pow_nonneg (by linarith) _)) ?_)
    obtain ⟨hs, hb⟩ := hk k (mem_range.mp hk')
    exact hP 10 1 _ one_pos hs hb y
  rw [← hsum] at hpos
  exact (mul_nonneg_iff_of_pos_left (by norm_num)).mp hpos

theorem compare (pass0 : valid 0 54 = true) (pass1 : valid 54 26 = true) : Good := by
  intro r hr0 hr1 v
  have hL : ∀ i j : ℕ, i < 10 → j < 10 → (field i j).length ≤ 23 := by
    intro i j hi hj
    have h := List.all_eq_true.mp (List.all_eq_true.mp table_size i (List.mem_range.mpr hi)) j
      (List.mem_range.mpr hj)
    exact of_decide_eq_true h
  have hM := pc_interval ev_hcomp ev_bern bpsd_sound hL
  have hnn : 0 ≤ ∑ i ∈ range 10, ∑ j ∈ range 10, ev (field i j) r * v i * v j := by
    rcases le_total (60*r) 54 with h|h
    · exact hM 0 54 pass0 (by norm_num) r (by push_cast; linarith) (by push_cast; linarith) v
    · exact hM 54 26 pass1 (by norm_num) r (by push_cast; linarith) (by push_cast; linarith) v
  change 0 ≤ form (fun i j => ev (field i j) r) v at hnn
  rw [quadratic v r] at hnn
  have hS : (0:ℝ) < 125 * (Db:ℝ)^2 * flDl := by norm_num [Db,flDl]
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hS).mp hnn)

end
end Linnik2.Hemlock

end

/- HemlockCheck0 -/
section
/-! A quadratic energy that varies with the tilt. -/
namespace Linnik2.Hemlock
open GBLin.Pressure Finset Ferric
noncomputable section

end
end Linnik2.Hemlock

end

/- HemlockCheck1 -/
section
/-! A quadratic energy that varies with the tilt. -/
namespace Linnik2.Hemlock
open GBLin.Pressure Finset Ferric
noncomputable section

end
end Linnik2.Hemlock

end

/- HemlockTilt -/
section
/-! A quadratic energy that varies with the tilt. -/
namespace Linnik2.Hemlock
open GBLin.Pressure Finset Ferric
noncomputable section

theorem good : Good := compare pass0 pass1

/-! Integral comparison through the folded Bessel majorant of BinaryPressure. -/
private theorem pa_ph_continuous : Continuous GBLin.ph := by
  unfold GBLin.ph
  fun_prop

private theorem pa_TB_continuous (s : ℂ) : Continuous (fun x : ℝ => TB s x) := by
  unfold TB GBLin.ph
  fun_prop

theorem mgf_of_parts (d : ℕ)
    (hexp : ∀ (s : ℂ) (x : ℝ), ‖s‖ ≤ 4 / 3 → Real.exp ((s * GBLin.ph x).re) ≤ TB s x)
    (beta : ℂ → ℤ → ℂ)
    (hTB : ∀ (s : ℂ) (x : ℝ), ((TB s x : ℝ) : ℂ) = GBLin.Pressure.E (beta s) x)
    (hbeta : ∀ (s : ℂ) (h : ℤ), ‖beta s h‖ ≤ bR h ‖s‖)
    (hint : ∀ (n : ℕ) (β : ℕ → ℤ → ℂ),
      ∫ t in (0:ℝ)..1, ∏ j ∈ Finset.Icc 1 n, GBLin.Pressure.E (β j) (((2 ^ j : ℕ) : ℝ) * t) = chain β d0 n 0)
    (hchain : ∀ (n : ℕ) (r : ℕ → ℝ), (∀ j ∈ Finset.Icc 1 n, 0 ≤ r j ∧ r j ≤ 4 / 3) →
      ∀ (β : ℕ → ℤ → ℂ), (∀ j ∈ Finset.Icc 1 n, ∀ h ∈ Finset.Icc (-9 : ℤ) 9, ‖β j h‖ ≤ bR h (r j)) →
      ‖chain β d0 n 0‖ ≤ Real.exp (∑ j ∈ Finset.Icc 1 n, bill d r j))
    (n : ℕ) (s : ℕ → ℂ) (hs : ∀ j ∈ Finset.Icc 1 n, ‖s j‖ ≤ 4 / 3) :
    (∫ t in (0:ℝ)..1, Real.exp (∑ j ∈ Finset.Icc 1 n, (s j * GBLin.ph (((2 ^ j : ℕ) : ℝ) * t)).re)) ≤
      Real.exp (∑ j ∈ Finset.Icc 1 n, bill d (fun j => ‖s j‖) j) := by
  have hph := pa_ph_continuous
  have hF : Continuous (fun t : ℝ => ∏ j ∈ Icc 1 n, TB (s j) (((2 ^ j : ℕ) : ℝ) * t)) :=
    continuous_finsetProd _
      (fun j _ => (pa_TB_continuous (s j)).comp (continuous_const.mul continuous_id))
  have hG : Continuous (fun t : ℝ =>
      Real.exp (∑ j ∈ Icc 1 n, (s j * GBLin.ph (((2 ^ j : ℕ) : ℝ) * t)).re)) :=
    Real.continuous_exp.comp (continuous_finsetSum _ (fun j _ =>
      Complex.continuous_re.comp
        (continuous_const.mul (hph.comp (continuous_const.mul continuous_id)))))
  have hmono :
      (∫ t in (0:ℝ)..1, Real.exp (∑ j ∈ Icc 1 n, (s j * GBLin.ph (((2 ^ j : ℕ) : ℝ) * t)).re)) ≤
        ∫ t in (0:ℝ)..1, ∏ j ∈ Icc 1 n, TB (s j) (((2 ^ j : ℕ) : ℝ) * t) := by
    refine intervalIntegral.integral_mono_on zero_le_one (hG.intervalIntegrable _ _)
      (hF.intervalIntegrable _ _) (fun t _ => ?_)
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) (fun j hj => hexp _ _ (hs j hj))
  have hIc : (((∫ t in (0:ℝ)..1, ∏ j ∈ Icc 1 n, TB (s j) (((2 ^ j : ℕ) : ℝ) * t) : ℝ)) : ℂ) =
      chain (fun j => beta (s j)) d0 n 0 := by
    rw [← intervalIntegral.integral_ofReal, ← hint n (fun j => beta (s j))]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [Complex.ofReal_prod]
    exact prod_congr rfl (fun j _ => hTB _ _)
  have hbound := hchain n (fun j => ‖s j‖) (fun j hj => ⟨norm_nonneg _, hs j hj⟩)
    (fun j => beta (s j)) (fun j _ h _ => hbeta (s j) h)
  calc _ ≤ ∫ t in (0:ℝ)..1, ∏ j ∈ Icc 1 n, TB (s j) (((2 ^ j : ℕ) : ℝ) * t) := hmono
    _ ≤ ‖(((∫ t in (0:ℝ)..1, ∏ j ∈ Icc 1 n, TB (s j) (((2 ^ j : ℕ) : ℝ) * t) : ℝ)) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    _ = ‖chain (fun j => beta (s j)) d0 n 0‖ := by rw [hIc]
    _ ≤ _ := hbound

theorem tilt (d n : ℕ) (s : ℕ → ℂ) (hs : ∀ j ∈ Icc 1 n, ‖s j‖ ≤ 4/3) :
    (∫ t in (0:ℝ)..1, Real.exp (∑ j ∈ Icc 1 n, (s j * GBLin.ph (((2 ^ j : ℕ) : ℝ) * t)).re)) ≤
      Real.exp (∑ j ∈ Icc 1 n, bill d (fun j => ‖s j‖) j) :=
  mgf_of_parts d exp_re_le_TB beta TB_eq_E norm_beta_le integral_prod_E (chain_limit good d) n s hs

end
end Linnik2.Hemlock

end

/- HemlockNet -/
section
namespace Linnik2.Hemlock
open Finset GBLin GBLin.Pressure Filter MeasureTheory
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {d : ℕ}

open Ferric (rate slope dual dual_size dual_bound)

def prev (a : Fin d) : Fin d := ⟨a.val-1,lt_of_le_of_lt (Nat.sub_le ..) a.isLt⟩

def power (a b : ℝ) := a+5*a^2+0.583*(a-b)^2
def price (a b : ℝ) := rate a - 0.053*(a-b)^2

def gain (s z : Fin d → ℂ) : ℝ :=
  (𝔼 a, (s a * z a).re) - (𝔼 a, price ‖s a‖ ‖s (prev a)‖)

lemma dual_gain [NeZero d] (z : Fin d → ℂ) :
    gain (dual z) z = (11/100:ℝ) * (𝔼 a, power ‖z a‖ ‖z (prev a)‖) - 29/2000 := by
  rw [gain, mul_expect, ← expect_sub_distrib]
  have hu : (𝔼 _a : Fin d, (29:ℝ)/2000) = 29/2000 := expect_const univ_nonempty _
  conv_rhs => rw [← hu,← expect_sub_distrib]
  refine expect_congr rfl fun a _ => ?_
  rw [dual_size,dual_size]
  suffices (dual z a * z a).re = slope ‖z a‖ * ‖z a‖ by
    simp only [this,price,rate,power,Ferric.slope]
    ring
  unfold dual
  split_ifs with h
  · simp [h]
  have ht : (‖z a‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  rw [mul_assoc,div_mul_eq_mul_div,Complex.conj_mul',←Complex.ofReal_pow,Complex.ofReal_pow,
    sq,mul_div_cancel_right₀ _ ht,←Complex.ofReal_mul,Complex.ofReal_re]

theorem finite (d : ℕ) [NeZero d] :
    ∃ S : Finset (Fin d → ℂ), (∀ s ∈ S, ∀ a, ‖s a‖ ≤ 4/3) ∧
      ∀ z : Fin d → ℂ, (∀ a, ‖z a‖ ≤ 1) → (32837:ℝ)/10000 ≤ (𝔼 a, power ‖z a‖ ‖z (prev a)‖) →
        ∃ s ∈ S, (3467:ℝ) / 10000 < gain s z := by
  let K := Metric.closedBall (0 : Fin d → ℂ) 1 ∩
    {z : Fin d → ℂ | (32837:ℝ)/10000 ≤ (𝔼 a, power ‖z a‖ ‖z (prev a)‖)}
  have hK : IsCompact K := by
    apply (isCompact_closedBall _ _).inter_right
    apply isClosed_le continuous_const
    simp only [power,Fintype.expect_eq_sum_div_card]
    fun_prop
  let E := {s : Fin d → ℂ // ∀ a, ‖s a‖ ≤ 4/3}
  let U (s : E) := {z : Fin d → ℂ | (3467:ℝ)/10000 < gain s.val z}
  have hU (s : E) : IsOpen (U s) := by
    apply isOpen_lt continuous_const
    change Continuous (fun z => gain s.val z)
    simp only [gain, Fintype.expect_eq_sum_div_card]
    fun_prop
  have hball (z : Fin d → ℂ) : z ∈ Metric.closedBall (0 : Fin d → ℂ) 1 ↔ ∀ a, ‖z a‖ ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  have hsub : K ⊆ ⋃ s, U s := by
    intro z hz
    refine Set.mem_iUnion.mpr ⟨⟨dual z, dual_bound z ((hball z).mp hz.1)⟩, ?_⟩
    change (3467:ℝ)/10000 < gain (dual z) z
    have h := show (32837:ℝ)/10000 ≤ (𝔼 a, power ‖z a‖ ‖z (prev a)‖) from hz.2
    rw [dual_gain]
    linarith only [h]
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover U hU hsub
  refine ⟨S.image Subtype.val, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, _, rfl⟩ := mem_image.mp hs
    exact t.property
  intro z hz h
  obtain ⟨s, hs, hz'⟩ := Set.mem_iUnion₂.mp (hS ⟨(hball z).mpr hz, h⟩)
  exact ⟨s.val, mem_image_of_mem _ hs, hz'⟩

end
end Linnik2.Hemlock

end

/- HemlockSmooth -/
section
/-! A quadratic energy that varies with the tilt. -/
namespace Linnik2.Hemlock
open GBLin.Pressure Finset Ferric
noncomputable section

variable {a b c d L : ℝ}

lemma square_diff (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hl : |a-b| ≤ L) :
    |a^2-b^2| ≤ 2*L := by
  rw [sq_sub_sq,abs_mul]
  exact mul_le_mul ((abs_add_le ..).trans ((add_le_add ha hb).trans (by norm_num))) hl
    (abs_nonneg _) (by norm_num)

lemma abs_diff (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    |a-b| ≤ 1 := by rw [abs_le];constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

theorem power_range (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    power a b ∈ Set.Icc (0:ℝ) 7 ∧ power a b ≤ a+5*a^2+0.583 := by
  have h : (a-b)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_diff ha hb) 2
  unfold power Set.Icc
  have hp := ha.1
  exact ⟨⟨by positivity,by nlinarith only [h,ha.2,hp]⟩,by linarith only [h]⟩

theorem power_lip (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1)
    (hl : |a-c| ≤ L) (hk : |b-d| ≤ L) : |power a b - power c d| ≤ 13.5*L := by
  have hq := square_diff ((abs_of_nonneg ha.1).trans_le ha.2)
    ((abs_of_nonneg hc.1).trans_le hc.2) hl
  have hj : |a-b-(c-d)| ≤ L+L := by
    rw [show a-b-(c-d) = a-c-(b-d) by ring]
    exact (abs_sub ..).trans (add_le_add hl hk)
  have hu := square_diff (abs_diff ha hb) (abs_diff hc hd) hj
  have h := (abs_nonneg _).trans hl
  rw [power,power,abs_le]
  rw [abs_le] at hq hu hl
  constructor <;> linarith only [h,hq.1,hq.2,hu.1,hu.2,hl.1,hl.2]

end
end Linnik2.Hemlock

end

/- BlueSpruce -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral

open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}

open Mesa (Depth)
open Finch.Pecan (gate)

variable {a : J → Fin d → ℝ} {g g' : J → (ZMod w)ˣ → ℝ}
variable {L : I → Label} {e : (ZMod w)ˣ → ℝ} {b : (ZMod w)ˣ}

open Finch.Elm (coat tint tint_safe tint_high tint_step tint_low charge_late)
open Finch.Elm (pulse_ok root_ok root_close root_fare rootFee root)

open Hemlock (prev power power_range power_lip)

def motionPay : Program := fun d v => 𝔼 i : Fin d, power (v i) (v (prev i))
def bar : Chart := fun d _X [_] y => motionPay d (envelope d y)
def appr [NeZero X] (n : ℕ) (y : ZMod X) (i : Fin d) := Finch.Elm.root n ((envelope d y i)^2)
def approxBar (n : ℕ) : Chart := fun d _X [_] y => (1/7)*motionPay d (appr n y)

lemma appr_eq [NeZero X] (n : ℕ) (y : ZMod X) (i : Fin d) :
    appr n y i = Finch.Elm.root n ((envelope d y i)^2) := by
  rfl

lemma appr_safe [NeZero X] (n : ℕ) (y : ZMod X) (i : Fin d) :
    appr n y i ∈ Set.Icc (0:ℝ) 1 := by
  rw [appr_eq]
  have hh := envelope_mem d y i
  have hc := root_ok hh n
  exact ⟨hc.1,hc.2.1.trans hh.2⟩

lemma approxBar_safe [NeZero X] [NeZero d] (n : ℕ) (y : ZMod X) :
    approxBar n d X y ∈ Set.Icc (0:ℝ) 1 := by
  have h (i : Fin d) := (power_range (appr_safe n y i) (appr_safe n y (prev i))).1
  refine ⟨mul_nonneg (by norm_num : (0:ℝ) ≤ 1/7) (expect_nonneg fun i _ => (h i).1),?_⟩
  exact (mul_le_mul_of_nonneg_left (expect_le univ_nonempty fun i _ => (h i).2)
    (show (0:ℝ) ≤ 1/7 by norm_num)).trans (by norm_num)

lemma approxBar_close [NeZero X] [NeZero d] {n : ℕ} (hn : (4000000:ℝ) < n) (y : ZMod X) :
    |bar d X y/7 - approxBar n d X y| ≤ 0.00001/7 := by
  have h (i : Fin d) : |envelope d y i - appr n y i| ≤ 1/2000000 := by
    rw [appr_eq,abs_of_nonneg (sub_nonneg.mpr (root_ok (envelope_mem _ _ _) n).2.1)]
    exact root_close (envelope_mem ..) (by linarith only [hn])
  rw [approxBar,one_div,← div_eq_inv_mul,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<7)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [bar,motionPay,motionPay,←expect_sub_distrib,←Real.norm_eq_abs]
  refine (RCLike.norm_expect_le (K:=ℝ)).trans (expect_le univ_nonempty fun i _ => ?_)
  rw [Real.norm_eq_abs]
  exact (power_lip (envelope_mem ..) (envelope_mem ..) (appr_safe ..) (appr_safe ..)
    (h i) (h (prev i))).trans (by norm_num)

end
end Linnik2.Blue

end

/- BlueFir -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral

open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}

open Mesa (Depth)
open Finch.Pecan (gate)

variable {a : J → Fin d → ℝ} {g g' : J → (ZMod w)ˣ → ℝ}
variable {L : I → Label} {e : (ZMod w)ˣ → ℝ} {b : (ZMod w)ˣ}

open Finch.Elm (coat tint tint_safe tint_high tint_step tint_low charge_late)
open Finch.Elm (pulse_ok root_ok root_close root_fare rootFee root)

open Hemlock (prev power power_range power_lip)

lemma approxBar_level [NeZero X] (k d : ℕ) : Level d (approxBar k d X) := by
  refine ⟨fun y => ?_,fun hv y => ?_⟩
  · have hp (z : ZMod X) (i : Fin d) : envelope d z i = ‖Finch.Lilt.pulse X d z i‖ := by
      simp only [envelope,Finch.Lilt.pulse,Complex.norm_conj]
    simp only [approxBar,motionPay,appr_eq,hp,Finch.Holly.pulse_neg,Complex.norm_conj]
  simp only [approxBar,motionPay,appr_eq,envelope,Orbit.symb_twist (dvd_refl (wheel d)) hv]

def hedge (j : ℕ) : ℝ :=
  (1/7)*(rootFee j + 5*(rootFee j)^2+0.583*(rootFee j+rootFee j)^2)

lemma appr_fare [NeZero X] [NeZero d] [NeZero (span d X)] (k : ℕ) (i : Fin d) :
    Fare (fun y : ZMod X => appr k y i) (rootFee k) := by
  apply root_fare (F:=fun y => (envelope d y i)^2)
  have h := Orbit.Binary.Price.symbol (ray X d (1*2^i.val))
  simpa only [Fare,envelope,←Complex.normSq_eq_norm_sq,←Complex.mul_conj,one_mul] using
    h.mul h.conjugate

lemma approxBar_fare [NeZero X] [NeZero d] [NeZero (span d X)] (k : ℕ) :
    Fare (approxBar k d X) (hedge k) := by
  let a := Fare.rule X
  refine a.mul (a.nn (by norm_num : (0:ℝ) ≤ 1/7))
    (a.avg (f:=fun i : Fin d => fun y => power (appr k y i) (appr k y (prev i))) ?_)
  intro i
  have h := appr_fare (X:=X) k i
  exact a.add (a.add h (a.mul (a.nn (by norm_num : (0:ℝ) ≤ 5)) (a.pow h 2)))
    (a.mul (a.nn (by norm_num : (0:ℝ) ≤ 0.583))
      (a.pow (a.sub h (appr_fare k (prev i))) 2))

lemma bar_high [NeZero X] [NeZero d] (y : ZMod X)
    (h : 3.2839 ≤ bar d X y) : 0.2 ≤ variance d X y := by
  have ht : bar d X y ≤ 1 + 5 * squared d (envelope d y) + 0.583 := by
    have hu : (𝔼 _ : Fin d, (1:ℝ)) = 1 := expect_const univ_nonempty _
    have hv : (𝔼 _ : Fin d, (0.583:ℝ)) = 0.583 := expect_const univ_nonempty _
    rw [bar,motionPay,squared,←hu,←hv,mul_expect,←expect_add_distrib,←expect_add_distrib]
    refine expect_le_expect fun i _ => ?_
    exact (power_range (envelope_mem ..) (envelope_mem ..)).2.trans
      (add_le_add (add_le_add (envelope_mem d y i).2 le_rfl) le_rfl)
  change 0.2 ≤ squared d (envelope d y)
  linarith only [h,ht]

end
end Linnik2.Blue

end

/- HemlockMoment -/
section
namespace Linnik2.Hemlock
open Finset GBLin GBLin.Pressure Filter MeasureTheory
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

/- Regroup the integral along residue classes, following OrbitPressure. -/
variable {d m : ℕ} [NeZero d] [NeZero m]

private def label (d : ℕ) [NeZero d] (j : ℕ) : Fin d :=
  ⟨(j-1) % d, Nat.mod_lt _ (NeZero.pos _)⟩

private theorem label_idx (a : Fin d) (i : ℕ) :
    label d (a.val + 1 + d*i) = a := by
  apply Fin.ext
  change (a.val + 1 + d*i - 1) % d = a.val
  rw [show a.val + 1 + d*i - 1 = a.val + d*i by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]

private theorem uniform {d m : ℕ} [NeZero d] [NeZero m] (f : Fin d → ℝ) :
    ((d*m:ℕ):ℝ) * (𝔼 a, f a) = ∑ a, (m:ℝ) * f a := by
  rw [Nat.cast_mul, mul_comm (d:ℝ), mul_assoc, ← Finset.mul_sum]
  exact congrArg ((m:ℝ) * ·) (by simpa using Fintype.card_mul_expect f)

private theorem label_last (a : Fin d) (i : ℕ) :
    label d (lastTilt d (a.val+1+d*i)) = prev a := by
  rw [lastTilt,show a.val+1+d*i-1 = a.val+d*i by omega,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.isLt]
  split_ifs with h
  · rw [label_idx]
    exact Fin.ext (show a.val = a.val-1 by omega)
  apply Fin.ext
  change (a.val+d*i-1) % d = a.val-1
  rw [show a.val+d*i-1 = a.val-1+d*i by omega,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (show a.val-1 < d by omega)]

private theorem costSum (s : Fin d → ℂ) :
    ((d*m:ℕ):ℝ) * (𝔼 a, price ‖s a‖ ‖s (prev a)‖) = ∑ j ∈ Icc 1 (d*m), bill d (fun i => ‖s (label d i)‖) j := by
  rw [uniform,Net.sum_classes]
  simp [bill,label_idx,label_last,price,mul_sub,sum_sub_distrib]

private theorem expand (d m : ℕ) [NeZero d] [NeZero m] (s : Fin d → ℂ) (t : ℝ) :
    ((d*m:ℕ):ℝ) * gain s (fun a => zz d m a t) =
      (∑ j ∈ Icc 1 (d*m), (s (label d j) * ph (((2^j : ℕ):ℝ)*t)).re) -
      (∑ j ∈ Icc 1 (d*m), bill d (fun i => ‖s (label d i)‖) j) := by
  have hE (f : Fin d → ℝ) : ((d*m:ℕ):ℝ) * (𝔼 a, f a) = ∑ a, (m:ℝ) * f a := by
    rw [Nat.cast_mul, mul_comm (d:ℝ), mul_assoc, ← Finset.mul_sum]
    exact congrArg ((m:ℝ) * ·) (by simpa using Fintype.card_mul_expect f)
  rw [gain, mul_sub,costSum,hE]
  congr 1
  rw [Net.sum_classes]
  refine sum_congr rfl fun a _ => ?_
  simp only [label_idx]
  have hZ : (m:ℂ) * zz d m a t =
      ∑ i : Fin m, ph (((2^(a.val+1+d*i.val) : ℕ):ℝ)*t) := by
    unfold zz
    simpa using Fintype.card_mul_expect
      (fun i : Fin m => ph (((2^(a.val+1+d*i.val) : ℕ):ℝ)*t))
  rw [← Complex.re_sum, ← Finset.mul_sum, ← hZ, mul_left_comm (s a)]
  simp [Complex.mul_re]

def moment (m : ℕ) [NeZero m] (s : Fin d → ℂ) (t : ℝ) : ℝ :=
  Real.exp (((d*m:ℕ):ℝ) * gain s (fun a => zz d m a t))

theorem moment_pos (s : Fin d → ℂ) (t : ℝ) : 0 < moment m s t := Real.exp_pos _

theorem moment_continuous (s : Fin d → ℂ) : Continuous (moment m s) := by
  unfold moment
  simp only [gain, zz, Fintype.expect_eq_sum_div_card, ph]
  fun_prop

theorem moment_le (s : Fin d → ℂ) (hs : ∀ a, ‖s a‖ ≤ 4/3) :
    (∫ t in Set.Ioc (0:ℝ) 1, moment m s t) ≤ 1 := by
  have hm := tilt d (d*m) (fun j => s (label d j)) (fun _ _ => hs _)
  rw [intervalIntegral.integral_of_le zero_le_one] at hm
  simp_rw [moment, expand d m, Real.exp_sub]
  rw [integral_div, div_le_one (Real.exp_pos _)]
  exact hm

end
end Linnik2.Hemlock

end

/- HemlockGrid -/
section
namespace Linnik2.Hemlock
open Finset GBLin GBLin.Pressure Filter MeasureTheory
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

/- The LongArc grid argument as in OrbitNetBase, for the combined moment. -/
open GBLin.LongArc
open scoped ENNReal

def meanAbs (d m : ℕ) [NeZero d] [NeZero m] (t : ℝ) : ℝ :=
  𝔼 a : Fin d, power ‖zz d m a t‖ ‖zz d m (prev a) t‖

def heat (d m : ℕ) [NeZero d] [NeZero m] : Finset ℕ :=
  (range (LongArc.cells (d*m))).filter
    (fun j => ∃ t ∈ LongArc.cell (d*m) j, (32838:ℝ)/10000 < meanAbs d m t)

def heatSet (d m : ℕ) [NeZero d] [NeZero m] : Set ℝ :=
  ⋃ j ∈ heat d m, LongArc.cell (d*m) j

theorem meanAbs_lipschitz (d m : ℕ) [NeZero d] [NeZero m] (s t : ℝ) :
    |meanAbs d m s - meanAbs d m t| ≤ 108 * (2:ℝ)^(d*m) * |s-t| := by
  let L := 8 * (2:ℝ)^(d*m) * |s-t|
  have hl (a : Fin d) : |‖zz d m a s‖ - ‖zz d m a t‖| ≤ L :=
    (abs_norm_sub_norm_le ..).trans (zz_lipschitz d m a s t)
  unfold meanAbs
  rw [← expect_sub_distrib, ← Real.norm_eq_abs]
  refine (RCLike.norm_expect_le (K:=ℝ)).trans (expect_le univ_nonempty fun a _ => ?_)
  rw [Real.norm_eq_abs]
  refine (power_lip ⟨norm_nonneg _,zz_le ..⟩ ⟨norm_nonneg _,zz_le ..⟩
    ⟨norm_nonneg _,zz_le ..⟩ ⟨norm_nonneg _,zz_le ..⟩ (hl a) (hl (prev a))).trans ?_
  unfold L
  exact le_of_eq (by ring)

theorem heat_cover (d m : ℕ) [NeZero d] [NeZero m] :
    Set.Ioc (0:ℝ) 1 ∩ {t | (32838:ℝ)/10000 < meanAbs d m t} ⊆ heatSet d m := by
  let L := d*m
  have hL : 0 < L := Nat.mul_pos (NeZero.pos d) (NeZero.pos m)
  have h : (0 : ℝ) < cells L := by exact_mod_cast cells_pos hL
  rintro x ⟨⟨hx, hx'⟩, hb⟩
  have hx0 := mul_pos hx h
  have hu : ⌈x * cells L⌉₊ ≤ cells L :=
    Nat.ceil_le.mpr (mul_le_of_le_one_left h.le hx')
  have hp : 0 < ⌈x * cells L⌉₊ := Nat.ceil_pos.mpr hx0
  let j := ⌈x * cells L⌉₊ - 1
  have he : (j:ℝ) + 1 = ⌈x * cells L⌉₊ := by
    exact_mod_cast (show j+1 = ⌈x * cells L⌉₊ by unfold j; omega)
  have hc : x ∈ cell L j := by
    rw [cell, Set.mem_Ioc, div_lt_iff₀ h, le_div_iff₀ h, he]
    exact ⟨by linarith [Nat.ceil_lt_add_one hx0.le], Nat.le_ceil _⟩
  have hj : j ∈ heat d m :=
    mem_filter.mpr ⟨mem_range.mpr (by change j < cells L; unfold j; omega), x, hc, hb⟩
  exact Set.mem_biUnion hj hc

theorem heat_inside {d m : ℕ} [NeZero d] [NeZero m] :
    heatSet d m ⊆ Set.Ioc (0:ℝ) 1 := by
  intro t ht
  obtain ⟨j, hj, ht⟩ := Set.mem_iUnion₂.mp ht
  have hj' := mem_range.mp (mem_filter.mp hj).1
  have h : (0 : ℝ) < cells (d*m) := by exact_mod_cast (Nat.zero_le j).trans_lt hj'
  refine ⟨lt_of_le_of_lt (by positivity : (0:ℝ) ≤ (j:ℝ)/cells (d*m)) ht.1, ht.2.trans ?_⟩
  rw [div_le_iff₀ h, one_mul]
  exact_mod_cast hj'

theorem heat_disjoint (d m : ℕ) [NeZero d] [NeZero m] :
    Set.PairwiseDisjoint (heat d m : Set ℕ) (cell (d*m)) := by
  intro i _ j _ hij
  have aux {i j : ℕ} (hij : i < j) : Disjoint (cell (d*m) i) (cell (d*m) j) := by
    rw [Set.disjoint_left]
    intro x hi hj
    have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    exact not_le.mpr hj.1 (hi.2.trans (div_le_div_of_nonneg_right h (by positivity)))
  exact (lt_or_gt_of_ne hij).elim aux fun h => (aux h).symm

theorem heat_measurable (d m : ℕ) [NeZero d] [NeZero m] : MeasurableSet (heatSet d m) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioc

theorem heat_measure (d m : ℕ) [NeZero d] [NeZero m] :
    volume.real (heatSet d m) = (heat d m).card / (cells (d*m):ℝ) := by
  rw [heatSet, measureReal_biUnion_finset (heat_disjoint d m) (fun _ _ => measurableSet_Ioc)
    (fun _ _ => by rw [cell_volume]; exact ENNReal.ofReal_ne_top)]
  simp only [Measure.real, cell_volume, ENNReal.toReal_ofReal (by positivity :
    0 ≤ 1/(cells (d*m):ℝ)), sum_const, nsmul_eq_mul, mul_one_div]

theorem heat_lower {d m : ℕ} [NeZero d] [NeZero m] (hL : 50 ≤ d*m) {t : ℝ}
    (ht : t ∈ heatSet d m) : (32837:ℝ)/10000 ≤ meanAbs d m t := by
  obtain ⟨j, hj, ht⟩ := Set.mem_iUnion₂.mp ht
  obtain ⟨s, hs, hx⟩ := (mem_filter.mp hj).2
  have hsmall : 108 * (2:ℝ)^(d*m) * (1 / (cells (d*m):ℝ)) ≤ 1 / 10000 := by
    rw [cells_cast]
    have hl : (50 : ℝ) ≤ (↑(d*m:ℕ):ℝ) := by exact_mod_cast hL
    have hp : (0:ℝ) < (↑(d*m:ℕ):ℝ) := by linarith
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  have hclose := (meanAbs_lipschitz d m s t).trans
    ((mul_le_mul_of_nonneg_left (cell_width hs ht) (by positivity)).trans hsmall)
  linarith only [hx, (abs_le.mp hclose).2]

end
end Linnik2.Hemlock

end

/- HemlockCover -/
section
namespace Linnik2.Hemlock
open Finset GBLin GBLin.Pressure Filter MeasureTheory
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

open GBLin.LongArc
private theorem cover_measure {d m : ℕ} [NeZero d] [NeZero m] (hL : 50 ≤ d*m)
    (S : Finset (Fin d → ℂ)) (hs : ∀ s ∈ S, ∀ a, ‖s a‖ ≤ 4/3)
    (hcover : ∀ z : Fin d → ℂ, (∀ a, ‖z a‖ ≤ 1) → (32837:ℝ)/10000 ≤ (𝔼 a, power ‖z a‖ ‖z (prev a)‖) →
      ∃ s ∈ S, (3467:ℝ)/10000 < gain s z) :
    volume.real (heatSet d m) * Real.exp ((3467/10000) * ((d*m:ℕ):ℝ)) ≤ S.card := by
  let F (t : ℝ) := ∑ s ∈ S, moment m s t
  let T := Real.exp ((3467/10000) * ((d*m:ℕ):ℝ))
  have hcont : Continuous F :=
    continuous_finsetSum _ (fun s _ => moment_continuous s)
  have hi : IntegrableOn F (Set.Ioc (0:ℝ) 1) := hcont.integrableOn_Ioc
  have hn (t : ℝ) : 0 ≤ F t := sum_nonneg fun _ _ => (moment_pos _ _).le
  have ht (t : ℝ) (ht : t ∈ heatSet d m) : T ≤ F t := by
    obtain ⟨s, hs, hu⟩ := hcover (fun a => zz d m a t)
      (fun a => zz_le d m a t) (heat_lower hL ht)
    refine le_trans ?_ (single_le_sum (f := fun s => moment m s t)
      (fun _ _ => (moment_pos _ _).le) hs)
    refine Real.exp_le_exp.mpr ?_
    rw [mul_comm (3467/10000:ℝ)]
    exact mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg _)
  calc
    _ = ∫ _t in heatSet d m, T := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ t in heatSet d m, F t :=
      setIntegral_mono_on (continuous_const.integrableOn_Ioc.mono_set heat_inside)
        (hi.mono_set heat_inside) (heat_measurable d m) ht
    _ ≤ ∫ t in Set.Ioc (0:ℝ) 1, F t :=
      setIntegral_mono_set hi (ae_of_all _ hn) (ae_of_all _ fun _ => @heat_inside d m _ _ _)
    _ = ∑ s ∈ S, ∫ t in Set.Ioc (0:ℝ) 1, moment m s t :=
      integral_finsetSum _ (fun s _ => (moment_continuous s).integrableOn_Ioc)
    _ ≤ ∑ _s ∈ S, (1:ℝ) := sum_le_sum fun s hs' => moment_le _ (hs s hs')
    _ = _ := by simp

/-- A fixed number of residue classes costs only a fixed factor. -/
theorem heat_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) [NeZero m], 50 ≤ d*m →
      ((heat d m).card : ℝ) ≤ C * LongArc.cells (d*m) *
        Real.exp (-(3467/10000) * ((d*m:ℕ):ℝ)) := by
  obtain ⟨S, hs, hcover⟩ := finite d
  refine ⟨(S.card:ℝ) + 1, by positivity, ?_⟩
  intro m _ hL
  have hm := cover_measure hL S hs hcover
  have hC : (0:ℝ) < cells (d*m) := Nat.cast_pos.mpr (cells_pos (by omega))
  rw [heat_measure, div_mul_eq_mul_div, div_le_iff₀ hC] at hm
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact hm.trans (mul_le_mul_of_nonneg_right (by linarith) hC.le)

theorem eventually_heat_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ [NeZero m],
      ((heat d m).card : ℝ) ≤ C * LongArc.cells (d*m) *
        Real.exp (-(3467/10000) * ((d*m:ℕ):ℝ)) := by
  obtain ⟨C, hC, h⟩ := heat_bound d
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop 50] with m hm
  exact h m (hm.trans (Nat.le_mul_of_pos_left m (NeZero.pos d)))

end
end Linnik2.Hemlock

end

/- HemlockThin -/
section
namespace Linnik2.Hemlock
open Finset GBLin GBLin.Pressure Filter MeasureTheory
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

open Orbit
open ZMod Model Spectral Real LinnikK3Outside.SteppedVariance
open scoped Interval
variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

open Cubes.AP hiding P

def spread (X d b : ℕ) [NeZero X] (y : ZMod X) :=
  𝔼 a : Fin d, power ‖symb (ray X d (b*2^a.val)) y‖ ‖symb (ray X d (b*2^(prev a).val)) y‖

lemma spread_meanAbs [NeZero X] [NeZero d] [NeZero (span d X)] (b : ℕ) (y : ZMod X) :
    spread X d b y = meanAbs d (span d X) (ang ((b:ZMod X)*y)) := by
  simp only [spread,meanAbs,ray_zz,Complex.norm_conj]

def glow (X d b : ℕ) [NeZero X] :=
  univ.filter fun y : ZMod X => (32838:ℝ)/10000 < spread X d b y

def scopeSet (d m b : ℕ) [NeZero d] [NeZero m] :=
  centres b (d*m) (insert 0 (heat d m))

lemma heat_covering [NeZero X] [NeZero d] [NeZero (span d X)]
    (hb : 0 < b) (hl : 2 ≤ Orbit.steps d X) :
    Covered (gridJ (Orbit.steps d X)) (glow X d b) (scopeSet d (span d X) b) := by
  apply centres_cover hb
  intro y hy
  have he := (mem_filter.mp hy).2
  rw [spread_meanAbs] at he
  let t := ang ((b:ZMod X)*y)
  by_cases ht : t = 0
  · refine ⟨0,mem_insert_self ..,?_⟩
    change tight _ _ t
    simp [tight,ht]
  have h₁ : 0 < t := lt_of_le_of_ne (by unfold t ang; positivity) (Ne.symm ht)
  have h₂ : t ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (ZMod.val_lt _).le) (by positivity)
  have hu := heat_cover d (span d X) (show t ∈ _ from ⟨⟨h₁,h₂⟩,he⟩)
  obtain ⟨i,hi,hg⟩ := Set.mem_iUnion₂.mp hu
  exact ⟨i,mem_insert_of_mem hi,cells_tight hl hg⟩

def HeatLaw (d : ℕ) [NeZero d] :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ [NeZero m],
      ((heat d m).card : ℝ) ≤ C * cells (d*m) *
        Real.exp (-(3467/10000)*((d*m:ℕ):ℝ))

lemma scopeSet_bound [NeZero d] [NeZero m] (b : ℕ) (hl : 1 ≤ d*m)
    (hu : ((heat d m).card:ℝ) ≤ C*cells (d*m) * exp (-(3467/10000)*((d*m:ℕ):ℝ))) :
    ((scopeSet d m b).card:ℝ) ≤ b*(C+1)*cells (d*m) * exp (-(3467/10000)*((d*m:ℕ):ℝ)) := by
  have hn := (centres_card b (d*m) (insert 0 (heat d m))).trans
    (Nat.mul_le_mul_left b (card_insert_le ..))
  refine le_trans (Nat.cast_le (α:=ℝ) |>.mpr hn) ?_
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hu,extra_slot hl]) (Nat.cast_nonneg _)

lemma scopeSet_thin [NeZero d] (h : HeatLaw d) (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero (span d X)],
      Thin X (gridJ (Orbit.steps d X)) (scopeSet d (span d X) b) ε := by
  obtain ⟨C,hC,hu⟩ := h
  have hd := NeZero.pos d
  filter_upwards [steps_thin hd (show 0 < b*(C+1) by positivity) he,
    (span_grows hd).eventually hu] with X hv hs
  intro _
  exact hv _ (scopeSet_bound b (Nat.mul_pos hd (NeZero.pos _)) hs)

def Removed (d h b k : ℕ) (ε : ℝ) :=
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ W : ℕ, Encloses W Y → W ∣ X →
      ∀ T : Finset (ZMod X), T ⊆ glow X d b → Outside T W →
        score k h T (P X) ≤ ε

theorem reject [NeZero d] (ha : HeatLaw d) (hk : 0 < k) (hh : 0 < h)
    (hb : 0 < b) (he : 0 < ε) : Removed d h b k ε := by
  obtain ⟨δ,hδ,Y,hY,hu⟩ := thin_prime hk hh he
  refine ⟨Y,hY,?_⟩
  have hd := NeZero.pos d
  filter_upwards [hu,scopeSet_thin ha hb hδ,(steps_grow hd).eventually_ge_atTop 2,
    (span_grows hd).eventually_ge_atTop 1] with X hx ht hm hn
  intro _ W hw hwx T hT ho
  let : NeZero (span d X) := ⟨Nat.ne_of_gt hn⟩
  exact hx _ W T _ ht (fun y hy => heat_covering hb hm y (hT hy)) hw hwx ho

theorem wheel_rejected (hE : Removed d h b k ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], wheel n.factorial ∣ X →
      score k h (outer (wheel n.factorial) (glow X d b)) (P X) ≤ ε := by
  obtain ⟨Y,_,hu⟩ := hE
  filter_upwards [eventually_ge_atTop Y] with n hn
  filter_upwards [hu] with X hx
  intro _ hw
  exact hx _ (wheel_encloses hn) hw _ (filter_subset ..) (fun y hy => (mem_filter.mp hy).2)

end
end Linnik2.Hemlock

end

/- HemlockMass -/
section
namespace Linnik2.Hemlock
open Finset GBLin GBLin.Pressure Filter MeasureTheory
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

open Orbit
open ZMod Model Spectral Real LinnikK3Outside.SteppedVariance
open scoped Interval
variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

open GBLin.ShiftDisp
open Skew.Band.Mean
open GBLin.ShiftSel GBLin.ShiftSel.Row GBLin.RowTail
variable {ι : Type} [Fintype ι] {V : ι → ℕ}
variable {R Y : ℕ}

open Cubes.Full Cubes.Full.Half
open ArithmeticFunction hiding log
open Skew.UnitHeight

open GBLin.LongArc GBLin.Pressure.Minor

open GBLin.Pressure

open Cubes.AP hiding P

lemma wide_ray [NeZero X] [NeZero d] {y : ZMod X} (hy : y ∈ glow X d b) :
    ∃ a : Fin d, (1:ℝ) ≤ 2^40 * ‖symb (ray X d (b * 2^a.val)) y‖^40 := by
  have he := (mem_filter.mp hy).2
  unfold spread at he
  obtain ⟨a,_,ha⟩ := exists_lt_of_lt_expect univ_nonempty he
  have hp : (1:ℝ) ≤ 2*‖symb (ray X d (b*2^a.val)) y‖ := by
    have h : 0 ≤ ‖symb (ray X d (b*2^a.val)) y‖ := norm_nonneg _
    have h' := symb_bound (ray X d (b*2^(prev a).val)) y
    have hp := symb_bound (ray X d (b*2^a.val)) y
    have hm := norm_nonneg (symb (ray X d (b*2^(prev a).val)) y)
    have hw : (‖symb (ray X d (b*2^a.val)) y‖-‖symb (ray X d (b*2^(prev a).val)) y‖)^2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one,abs_le];constructor <;> linarith
    unfold power at ha
    nlinarith only [ha,h,hw]
  refine ⟨a,?_⟩
  simpa only [mul_pow] using (one_le_pow₀ hp (n:=40))

lemma noscore [NeZero X] [NeZero d] {T : Finset (ZMod X)} (ht : T ⊆ glow X d b)
    (f : ZMod X → ℝ) :
    energy T f ≤ 2^40 * ∑ a : Fin d, score d (b*2^a.val) T f := by
  unfold Orbit.energy score
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨a,ha⟩ := wide_ray (ht hy)
  let F : Fin d → ℝ := fun j => ‖symb (ray X d (b*2^j.val)) y‖^40 * ‖coeff f y‖^2
  have hu : F a ≤ ∑ i, F i := single_le_sum (fun j _ => by unfold F; positivity) (mem_univ a)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 2^40 by positivity))
  unfold F
  rw [←mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) ha

def lit (X n d b : ℕ) [NeZero X] :=
  outer (wheel n.factorial) (glow X d b)

lemma join_mass [NeZero X] [NeZero d]
    (h : ∀ a : Fin d, score d (b*2^a.val) (lit X n d b) (P X) ≤ ε/(2^40*d)) :
    energy (lit X n d b) (P X) ≤ ε := by
  refine (noscore (b:=b) (d:=d) (show lit X n d b ⊆ _ from filter_subset ..) _).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun a _ => h a)) (by positivity : (0:ℝ) ≤ 2^40)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
  exact mul_div_cancel₀ _ (by have := NeZero.pos d; positivity)

theorem mass_limit (hd : 0 < d) (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], wheel n.factorial ∣ X →
      energy (lit X n d b) (P X) ≤ ε := by
  let : NeZero d := ⟨hd.ne'⟩
  have ha : HeatLaw d := eventually_heat_bound d
  have hδ : 0 < ε/(2^40*d) := by positivity
  have hu (a : Fin d) := wheel_rejected (reject ha hd
    (by positivity : 0 < b*2^a.val) hb hδ)
  filter_upwards [eventually_all.mpr hu] with n hn
  filter_upwards [eventually_all.mpr hn] with X hx
  intro _ hw
  exact join_mass fun a => hx a hw

end
end Linnik2.Hemlock

end

/- BlueBough -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral

open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}

open Mesa (Depth)
open Finch.Pecan (gate)

variable {a : J → Fin d → ℝ} {g g' : J → (ZMod w)ˣ → ℝ}
variable {L : I → Label} {e : (ZMod w)ˣ → ℝ} {b : (ZMod w)ˣ}

open Finch.Elm (coat tint tint_safe tint_high tint_step tint_low charge_late)
open Finch.Elm (pulse_ok root_ok root_close root_fare rootFee root)

open Hemlock (prev power power_range power_lip)

lemma bar_lower [NeZero X] [NeZero d] {y : ZMod X}
    (hy : 0.2 ≤ variance d X y) (hf : 1-f y ≤ 0.5) :
    0.1 ≤ (variance d X * f) y := by
  have hu : (0.5:ℝ) ≤ f y := by linarith only [hf]
  exact le_trans (by norm_num : (0.1:ℝ) ≤ 0.2*0.5)
    (mul_le_mul hy hu (by norm_num) ((by norm_num : (0:ℝ) ≤ 0.2).trans hy))

lemma bar_protect (h : Reserve bar 3.2838) : Nonempty (Shield bar 3.2838 3.2839) := by
  obtain ⟨p⟩ := lens_exists (r:=3.28381/7) (s:=3.2839/7) (ε:=0.5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨r,hr⟩ := exists_nat_gt (4000000:ℝ)
  let B := max 1 (p.op.expense (hedge r))
  have hB : 1 ≤ B := le_max_left ..
  let F : Chart := fun d X [_] => Finch.Laurel.applyPoly p.op (approxBar r d X)
  have ha (d X : ℕ) [NeZero X] [NeZero d] (y : ZMod X) :
      approxBar r d X y ∈ Set.Icc (0:ℝ) 1 := approxBar_safe r y
  have hf (d X : ℕ) [NeZero X] [NeZero d] (y : ZMod X) :
      F d X y ∈ Set.Icc (0:ℝ) 1 := p.safe _ (ha d X y)
  have hl (d X : ℕ) [NeZero X] (i : ℕ) : Level d (coat i (F d X)) := by
    have hh := approxBar_level (X:=X) r d
    exact ⟨fun x => by simp only [F,coat,Finch.Laurel.applyPoly,hh.even x],
      fun hv x => by simp only [F,coat,Finch.Laurel.applyPoly,hh.fixed hv]⟩
  refine ⟨fun d X [_] i => variance d X * coat i (F d X),h,?_,?_,?_,?_,?_⟩
  · obtain ⟨m,hm⟩ := eventually_atTop.mp (charge_late hB)
    filter_upwards [eventually_ge_atTop m] with i hi
    intro d X _ _ _
    have hw : Fare (F d X) B := (Fare.rule X).mono
      (Finch.Laurel.run (Fare.rule X) (approxBar_fare r) p.op) (le_max_right ..)
    refine Finch.Pecan.var_path (p:=fun j => coat j (F d X))
      ⟨fun j hj => ⟨(hl d X j).even,hm _ (hi.trans hj) _ _ hw,?_,?_⟩,
        fun j _ y => tint_step (hf _ _ y) j⟩
    · intro y
      have h := tint_safe (hf d X y) j
      exact (abs_of_nonneg h.1).le.trans h.2
    intro y hy
    have hy' : 0 ≤ mean d y := expect_nonneg fun _ _ => norm_nonneg _
    linarith only [hy,hy']
  · intro d X _ _ i
    exact (Level.var d X).times (hl _ _ _)
  · intro d X _ _ i y
    exact mul_nonneg (Orbit.intensity_unit 1 y).1 (tint_safe (hf d X y) i).1
  · intro d X _ _ i y hy
    exact var_upper (tint_safe (hf d X y) i).1
      (tint_low (hf d X y) (p.low _ (ha d X y)
        (by linarith only [(abs_le.mp (approxBar_close (d:=d) hr y)).1,hy])) i)
  filter_upwards [lowFee_tends.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<0.5/2))]
    with i hi
  intro d X _ _ y hy
  have hg := p.high _ (ha d X y) (bar d X y/7) (by linarith only [hy])
    (by linarith only [(abs_le.mp (approxBar_close (d:=d) hr y)).2])
  exact bar_lower (bar_high y hy)
    ((tint_high (hf d X y) hg.1 i).trans ((add_le_add hg.2 hi).trans_eq (add_halves _)))

lemma bar_identity [NeZero X] (d : ℕ) (y : ZMod X) :
    Hemlock.spread X d 1 y = bar d X y := by rfl
theorem bar_shield : Nonempty (Shield bar 3.2838 3.2839) := by
  refine bar_protect ?_
  intro d hd ε he
  filter_upwards [Hemlock.mass_limit hd (by decide : 0 < 1) he] with n hn
  filter_upwards [hn] with X hx
  intro _ hw
  simpa only [Hemlock.lit,Hemlock.glow,bar_identity,
    show (32838:ℝ)/10000 = 3.2838 by norm_num] using hx hw

lemma high_bar : Pays (highGate motionPay 3.2839) 0 := by
  intro ι ℱ _ L₁ 𝒱 k o h hv hk _ ν hν
  obtain ⟨H⟩ := bar_shield
  have hu (d X : ℕ) [NeZero X] :
      weightAt (highGate motionPay 3.2839) d X = excess 3.2839 bar d X := by
    funext y
    rfl
  simp only [hu]
  exact H.exact h hv (Nat.lt_succ_of_lt hk.2.1) hν

end
end Linnik2.Blue

end

/- BlueHemlock -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral

open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}

open Mesa (Depth)
open Finch.Pecan (gate)

variable {a : J → Fin d → ℝ} {g g' : J → (ZMod w)ˣ → ℝ}
variable {L : I → Label} {e : (ZMod w)ˣ → ℝ} {b : (ZMod w)ˣ}

def addProgram (P Q : Program) : Program := fun d v => P d v + Q d v

theorem Pays.plus {P Q : Program} {a b : ℝ} (ha : Pays P a) (hb : Pays Q b) :
    Pays (addProgram P Q) (a+b) := by
  intro ι ℱ _ L₁ 𝒱 k o h hv hk hk' ν hν
  filter_upwards [ha h hv hk hk' _ (half_pos hν),
    hb h hv hk hk' _ (half_pos hν)] with j hj hj'
  filter_upwards [hj,hj'] with q hq hq'
  intro w _ hw
  filter_upwards [hq w hw,hq' w hw] with x hx hx'
  obtain ⟨a,ha,h₁⟩ := hx
  obtain ⟨b,hb,h₂⟩ := hx'
  refine ⟨fun l => a l + b l,⟨fun l => add_nonneg (ha.1 _) (hb.1 _),?_⟩,?_⟩
  · rw [sum_add_distrib]
    linarith only [ha.2,hb.2]
  intro l
  specialize h₁ l
  specialize h₂ l
  simp only [Finch.Pecan.trace,weightAt,addProgram,add_mul,sum_add_distrib] at *
  linarith only [h₁,h₂]

def bonus (P : Program) : Program := addProgram P
  (addProgram (highGate motionPay 3.2839) (highGate motionPay 3.2839))

def Label.boost (l : Label) : Label := ⟨bonus l.test,l.price,l.lower,by
  have h : Pays (bonus l.test) (l.price + (0+0)) :=
    Pays.plus l.cost (Pays.plus high_bar high_bar)
  rw [add_zero,add_zero] at h
  exact @h,
  fun d X _ _ y => add_nonneg (l.nn d X y)
    (add_nonneg (Finch.Pecan.gate_nn ..) (Finch.Pecan.gate_nn ..))⟩

def tight (v : Fin d → ℝ) := motionPay d v ≤ 3.2839
def enhanced : Fin 4 → Label := ![rebate.boost,Lathe.rayOne,Lathe.rayTwo,Lathe.rayThree]

lemma equal_prices (i : Fin 4) : (enhanced i).price = (Lathe.labels i).price := by
  fin_cases i <;> rfl

lemma improved_quote [NeZero w] (z : (ZMod w)ˣ → ℝ) (v : Fin d → ℝ) (b : (ZMod w)ˣ) :
    quoteAt enhanced (Lathe.amounts d z) v b =
      quoteAt Lathe.labels (Lathe.amounts d z) v b +
       (0.54028*rowWeight d b+z b)*2*highGate motionPay 3.2839 d v := by
  simp only [quoteAt, Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
    enhanced,Lathe.labels,Matrix.cons_val_zero,Matrix.cons_val_succ,Label.boost,bonus,addProgram]
  have hh : Lathe.amounts d z 0 b = 0.54028*rowWeight d b+z b := rfl
  rw [hh];ring

end
end Linnik2.Blue

end

/- BlueNeedle -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

namespace Needle
open Lathe
variable {v : Fin d → ℝ} {s z : (ZMod w)ˣ → ℝ} [NeZero w]
variable {b : (ZMod w)ˣ}

def Verified (d : ℕ) (z : (ZMod w)ˣ → ℝ) :=
  ∀ (v : Fin d → ℝ) (g : (ZMod w)ˣ → ℝ), (∀ i, v i ∈ Set.Icc (0:ℝ) 1) →
    admissible v → tight v → PathRule v → (∀ b, 0 ≤ g b) →
      board w v g ≤ 𝔼 b, budget v z b * g b ^ 2

lemma basic (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) (g : (ZMod w)ˣ → ℝ) :
    board w v g ≤ 𝔼 b, rowWeight d b * g b ^ 2 := by
  refine schur (fun i => (hv i).1) (s:=1) (fun _ => zero_lt_one) ?_ g
  intro b
  simp only [degree,Pi.one_apply,mul_one,linkWeight,rowWeight]
  rw [expect_comm]
  refine expect_le_expect fun p _ => ?_
  rw [expect_comm]
  exact expect_le_expect fun u _ => expect_le_expect fun c _ =>
    mul_le_of_le_one_right (edge_nn ..) (mag_ok hv p u).2

lemma budget_good (ha : admissible v) (hz : ∀ b, 0 ≤ z b) (b : (ZMod w)ˣ) :
    0 ≤ budget v z b := by
  have h : 0 ≤ squared d v := expect_nonneg fun _ _ => sq_nonneg _
  have ht : 0 ≤ tax d v := by
    unfold tax
    nlinarith only [h,ha.2.1]
  refine add_nonneg (mul_nonneg (row_nonneg ..) ?_) (mul_nonneg (hz b) ht)
  rw [Kiln.demand_eq]
  have := Kiln.dev_nn v
  positivity

lemma Verified.column (h : Verified d z) (hz : ∀ b, 0 ≤ z b) :
    Column enhanced d w (amounts d z) := by
  intro v g hv ha hp hg
  by_cases ht : tight v
  · refine (h v g hv ha ht hp hg).trans (expect_le_expect fun b _ => ?_)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [improved_quote]
    have hh := row_nonneg d b
    have hn := hz b
    exact (budget_le hv ha z b).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (Finch.Pecan.gate_nn ..)))
  refine (basic hv g).trans (expect_le_expect fun b _ => ?_)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have ht' : highGate motionPay 3.2839 d v = 1 :=
    ite_eq_left (le_of_not_ge ht)
  have hu := (budget_good ha hz b).trans (budget_le hv ha z b)
  rw [improved_quote,ht']
  linarith only [hu,hz b,row_nonneg d b]

end Needle

end
end Linnik2.Blue

end

/- BlueNeedleGoal -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

namespace Needle
open Lathe
variable {v : Fin d → ℝ} {s z : (ZMod w)ˣ → ℝ} [NeZero w]
variable {b : (ZMod w)ˣ}

lemma offer (h : ∀ v : Fin d → ℝ, (∀ i, v i ∈ Set.Icc (0:ℝ) 1) →
    admissible v → tight v → PathRule v → ∃ s : (ZMod w)ˣ → ℝ, (∀ b, 0 < s b) ∧
      ∀ b, degree v s b ≤ budget v z b * s b) : Verified d z := by
  intro v g hv ha ht hp _
  obtain ⟨s,hs,hb⟩ := h v hv ha ht hp
  exact schur (fun i => (hv i).1) hs hb g

def Obligation :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, ∃ z : (ZMod (rack q))ˣ → ℝ,
    (∀ b, 0 ≤ z b) ∧
    (𝔼 b, z b) ≤ 0.008335*board (rack q) (1 : Fin q.factorial → ℝ) 1 + ε ∧
    Verified q.factorial z

theorem Obligation.finite (h : Obligation) : FiniteStep 0.87499819185 := by
  intro ε he
  refine ⟨Fin 4,inferInstance,enhanced,?_⟩
  filter_upwards [h (ε/2) (by positivity)] with q hq
  obtain ⟨z,hz,hb,hf⟩ := hq
  exact Column.toCost (Verified.column hf hz) (amounts_nn hz) (by
    simp only [equal_prices]
    exact combine hb he)

theorem Obligation.done (h : Obligation) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    sides (Nat.log 2 N / 20) (actual N) ≤
      (15/8 : ℝ)*N*sides (Nat.log 2 N / 20) KcDev.SingularWheel.S :=
  h.finite.done (by norm_num) (by norm_num)

end Needle

end
end Linnik2.Blue

end

/- HeronQuartet -/
section
namespace Linnik2.Heron
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {a b c d : ℝ} {n w : ℕ}

structure Pack where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

namespace Pack
def center (x : Pack) (m : ℝ) := Pack.mk (x.a-m) (x.b-m) (x.c-m) (x.d-m)
def sq (x : Pack) := Pack.mk (x.a^2) (x.b^2) (x.c^2) (x.d^2)
def four (x : Pack) := x.a*x.b*x.c*x.d
def three (x : Pack) :=
  (x.a*x.b*x.c + x.a*x.b*x.d + x.a*x.c*x.d + x.b*x.c*x.d) / 4
def two (x : Pack) :=
  (x.a*x.b + x.a*x.c + x.a*x.d + x.b*x.c + x.b*x.d + x.c*x.d) / 6
def one (x : Pack) := (x.a+x.b+x.c+x.d) / 4
def Valid (x : Pack) :=
  x.a ∈ Set.Icc (0:ℝ) 1 ∧ x.b ∈ Set.Icc (0:ℝ) 1 ∧
    x.c ∈ Set.Icc (0:ℝ) 1 ∧ x.d ∈ Set.Icc (0:ℝ) 1

theorem three_to_four (x : Pack) (hx : x.Valid) :
    x.four ≤ x.three := by
  obtain ⟨⟨ha,ha'⟩,⟨hb,hb'⟩,⟨hc,hc'⟩,hd,hd'⟩ := hx
  rw [four,three]
  linarith only [mul_le_of_le_one_right (mul_nonneg (mul_nonneg ha hb) hc) hd',
    mul_le_of_le_one_right (mul_nonneg (mul_nonneg ha hb) hd) hc',
    mul_le_of_le_one_right (mul_nonneg (mul_nonneg ha hc) hd) hb',
    mul_le_of_le_one_right (mul_nonneg (mul_nonneg hb hc) hd) ha']

theorem complement (x : Pack) (hx : x.Valid) :
    x.four ≤ x.one - 3*x.two + 3*x.three := by
  obtain ⟨⟨ha,ha'⟩,⟨hb,hb'⟩,⟨hc,hc'⟩,hd,hd'⟩ := hx
  have h : 0 ≤ x.a*(1-x.b)*(1-x.c)*(1-x.d) + x.b*(1-x.a)*(1-x.c)*(1-x.d) +
      x.c*(1-x.a)*(1-x.b)*(1-x.d) + x.d*(1-x.a)*(1-x.b)*(1-x.c) := by
    have := sub_nonneg.mpr ha'
    have := sub_nonneg.mpr hb'
    have := sub_nonneg.mpr hc'
    have := sub_nonneg.mpr hd'
    positivity
  rw [four,one,two,three]
  linarith only [h]

lemma quadratic (x : Pack) : x.four ≤ x.sq.two := by
  simp only [four,two,sq]
  linarith only [sq_nonneg (x.a*x.b-x.c*x.d),sq_nonneg (x.a*x.c-x.b*x.d),
    sq_nonneg (x.a*x.d-x.b*x.c)]

end Pack

end
end Linnik2.Heron

end

/- HeronTaylor -/
section
namespace Linnik2.Heron
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {a b c d : ℝ} {n w : ℕ}

def quart (m V u x y z X Y : ℝ) :=
  (m^4 + V^2)*u + 4*m^3*x + 6*m^2*y + 4*m*z + 2*V*X + Y

def triple (m u x y z : ℝ) := m^3*u + 3*m^2*x + 3*m*y + z

def other (m u x y z : ℝ) :=
  (m-3*m^2+3*m^3)*u + (1-3*m)^2*x + (9*m-3)*y + 3*z

namespace Pack

lemma expand_four (u : Pack) (m : ℝ) :
    u.four = m^4 + 4*m^3*(u.center m).one + 6*m^2*(u.center m).two +
      4*m*(u.center m).three + (u.center m).four := by
  simp only [four,center,three,two,one]
  ring

lemma expand_two (u : Pack) (V : ℝ) :
    u.two = V^2 + 2*V*(u.center V).one + (u.center V).two := by
  simp only [two,one,center]
  ring

theorem first (u : Pack) (m V : ℝ) :
    u.four ≤ quart m V 1 (u.center m).one (u.center m).two (u.center m).three
      ((u.center m).sq.center V).one ((u.center m).sq.center V).two := by
  have h := quadratic (u.center m)
  rw [expand_two _ V] at h
  rw [expand_four _ m,quart]
  linarith only [h]

theorem second (u : Pack) (hu : u.Valid) (m : ℝ) :
    u.four ≤ triple m 1 (u.center m).one (u.center m).two (u.center m).three := by
  refine (three_to_four _ hu).trans_eq ?_
  simp only [triple,one,two,three,center]
  ring

theorem third (u : Pack) (hu : u.Valid) (m : ℝ) :
    u.four ≤ other m 1 (u.center m).one (u.center m).two (u.center m).three := by
  refine (complement _ hu).trans_eq ?_
  simp only [other,one,two,three,center]
  ring

end Pack

end
end Linnik2.Heron

end

/- PineLaw -/
section
namespace Linnik2.Finch.Pine
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm Pecan
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
open Skew.Band.Mean (span)
open Inlet Model Cubes.Full.Half Marina Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act)
open Landing Wheel.Mixed GridCS Sieve
variable {D k N : ℕ} [NeZero N] {f g : ZMod N → ℝ} {η ε : ℝ}

structure Law where
  p : ∀ D : ℕ, Fin D → ℝ
  nn : ∀ D i, 0 ≤ p D i
  total : ∀ D : ℕ, [NeZero D] → ∑ i, p D i = 1

variable (ρ : Law)

def wave (D N : ℕ) [NeZero N] (x : ZMod N) :=
  ∑ i : Fin D, ρ.p D i * ‖pulse N D x i‖^2

lemma law_level (D N : ℕ) [NeZero N] : Level D (wave ρ D N) := by
  refine ⟨fun x => ?_,fun hv x => ?_⟩
  · simp only [wave,pulse_neg,Complex.norm_conj]
  simp only [wave,pulse,Complex.norm_conj,Orbit.symb_twist (dvd_refl (wheel D)) hv]

lemma law_fare [NeZero D] : Fare (wave ρ D N) 1 := by
  have R := Fare.rule N
  rw [←ρ.total D]
  apply R.sum (f:=fun i x => ρ.p D i * ‖pulse N D x i‖^2)
  intro i _
  have h := Orbit.Binary.Price.symbol (ray N D (1*2^i.val))
  have hf : Fare (fun x => ‖pulse N D x i‖^2) 1 := by
    simpa only [Fare,pulse,Complex.norm_conj,←Complex.normSq_eq_norm_sq,
      ←Complex.mul_conj,one_mul] using h.mul h.conjugate
  simpa only [mul_one] using R.mul (R.nn (ρ.nn D i)) hf

lemma wave_unit [NeZero D] (y : ZMod N) : wave ρ D N y ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨sum_nonneg fun i _ => mul_nonneg (ρ.nn D i) (sq_nonneg _),?_⟩
  refine (sum_le_sum fun i _ => mul_le_of_le_one_right (ρ.nn D i) ?_).trans_eq (ρ.total D)
  exact pow_le_one₀ (norm_nonneg _) (pulse_bound y i)

end
end Linnik2.Finch.Pine

end

/- PineAct -/
section
namespace Linnik2.Finch.Pine
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm Pecan
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
open Skew.Band.Mean (span)
open Inlet Model Cubes.Full.Half Marina Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act)
open Landing Wheel.Mixed GridCS Sieve
variable {D k N : ℕ} [NeZero N] {f g : ZMod N → ℝ} {η ε : ℝ}
variable (ρ : Law)

lemma coeff_mix (a : Fin D → ZMod N → ℝ) (x : ZMod N) :
    coeff (fun y => ∑ i, ρ.p D i * a i y) x =
      ∑ i, (ρ.p D i:ℂ) * coeff (a i) x := by
  simp only [coeff,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,←mul_div_assoc,
    mul_sum,←sum_div,mul_assoc]
  rw [sum_comm]

lemma wave_act (D : ℕ) (f : ZMod N → ℝ) :
    act (wave ρ D N) f = fun x =>
      ∑ j, ρ.p D j * shift (drum N D j) (shift (-(drum N D j)) f) x := by
  apply Laurel.ext_coeff
  intro x
  rw [Laurel.coeff_act (law_level ρ D N).even, coeff_mix ρ
    (fun j => shift (drum N D j) (shift (-(drum N D j)) f))]
  simp only [coeff_shift,symb_neg,←mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    wave,pulse,Complex.norm_conj,drum,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul]

lemma wave_one [NeZero D] [NeZero (span D N)] :
    act (wave ρ D N) 1 = 1 := by
  rw [wave_act]
  simp only [shift_one,Pi.one_apply,mul_one,ρ.total]
  rfl

lemma wave_add [NeZero D] [NeZero (span D N)] (f : ZMod N → ℝ) :
    act (wave ρ D N) (f+1) = act (wave ρ D N) f + 1 := by
  have h : act (wave ρ D N) (f+1) = act (wave ρ D N) f + act (wave ρ D N) 1 :=
    map_add (linear (law_level ρ D N).even) _ _
  rw [h,wave_one]

end
end Linnik2.Finch.Pine

end

/- PineLoss -/
section
namespace Linnik2.Finch.Pine
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm Pecan
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
open Skew.Band.Mean (span)
open Inlet Model Cubes.Full.Half Marina Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act)
open Landing Wheel.Mixed GridCS Sieve
variable {D k N : ℕ} [NeZero N] {f g : ZMod N → ℝ} {η ε : ℝ}
variable (ρ : Law)

open Fig

lemma loss_mix (a : Fin D → ℝ) :
    loss (∑ i, ρ.p D i * a i) ≤ ∑ i, ρ.p D i * loss (a i) := by
  apply max_le
  · rw [←sum_neg_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [←mul_neg]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (ρ.nn ..)
  exact sum_nonneg fun i _ => mul_nonneg (ρ.nn ..) (le_max_right ..)

lemma pair_mix (z : ZMod N → ℝ) (a : Fin D → ZMod N → ℝ) :
    pair z (fun x => ∑ i, ρ.p D i * a i x) = ∑ i, ρ.p D i * pair z (a i) := by
  simp only [pair,mul_expect,mul_sum]
  rw [expect_sum_comm]
  exact sum_congr rfl fun _ _ => expect_congr rfl fun _ _ => mul_left_comm ..

def penalty (D : ℕ) (f : ZMod N → ℝ) :=
  pair (shell N) (Fig.loss ∘ (act (wave ρ D N) f+1))

lemma limit [NeZero D] [NeZero (span D N)]
    (hh : ∀ j, pair (shift (-(drum N D j)) (shell N))
        (Fig.loss ∘ shift (-(drum N D j)) (f+1)) ≤ η) : penalty ρ D f ≤ η := by
  rw [penalty,←wave_add,wave_act]
  let v := drum N D
  let g := fun i => shift (-(v i)) (f+1)
  have aux (i) : pair (shell N) (shift (v i) (Fig.loss ∘ g i)) ≤ η := by
    rw [pair_adj,pair_symm]
    exact hh i
  refine le_trans (b:=pair (shell N) (fun x => ∑ i, ρ.p D i * shift (v i) (Fig.loss ∘ g i) x)) ?_ ?_
  · refine expect_le_expect fun x _ => mul_le_mul_of_nonneg_left ?_ (shell_nn ..)
    refine (loss_mix ρ (fun j => shift (v j) (g j) x)).trans (sum_le_sum fun j _ => ?_)
    exact mul_le_mul_of_nonneg_left (loss_average (fun i => g j (x+v j i))) (ρ.nn ..)
  rw [pair_mix ρ _ (fun i => shift (v i) (Fig.loss ∘ g i))]
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (aux i) (ρ.nn ..)).trans ?_
  rw [←sum_mul,ρ.total,one_mul]

end
end Linnik2.Finch.Pine

end

/- PineVanish -/
section
namespace Linnik2.Finch.Pine
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm Pecan
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}
open Sieve
variable {X B₀ C₀ y₀ L₀ c₀ p₁ p₂ n₀ v₀ b₁ : ℕ}

open Strong (thick major powerCap degree marginalBound Window)
variable {r₁ M₁ : ℕ}

open Fig
variable (ρ : Law)
theorem vanishing (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity A₁)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (he : 0 < η) :
    ∀ᶠ j in ℱ, ∀ᶠ m : ℕ in atTop, ∀ᶠ x in 𝒱, Pine.penalty ρ m.factorial (A₁ j x) ≤ η := by
  let δ := η/39
  have hδ : 0 < δ := by positivity
  have h₀ : Continuous (lossGate δ) := by unfold lossGate rise;fun_prop
  have h₁ : Continuous (adjust δ) := by unfold adjust; fun_prop
  have hh := h.along hv
  filter_upwards [hh.stable,hh.near _ (pow_pos hδ 2)] with j hj hj'
  obtain ⟨r₁,C,hC,hc⟩ := hj.exists
  let R := C+1
  have hR : 1 ≤ R := le_add_of_nonneg_left hC.le
  have hb := Nat.factorial_pos r₁
  have hv₁ := valve o hb (Nat.succ_pos k) R h₀ δ hδ
  have hv₂ := valve o hb (Nat.succ_pos k) R h₁ δ hδ
  filter_upwards [hc,hv₁,hv₂,eventually_ge_atTop 1] with m hm hm₁ hm₂ hm'
  have hd := Nat.factorial_pos m
  have hp := eventually_all.mpr fun t : Fin m.factorial =>
    h.rep.shift_positive hv hd (by positivity : 0 < 1*2^t.val) δ hδ
  have ht := eventually_all.mpr fun t : Fin m.factorial =>
    feed o hd (by positivity : 0 < 1*2^t.val) (zero_lt_one.trans_le hR) hδ
  filter_upwards [hm δ hδ,hj',hm₁.filter_mono hv,hm₂.filter_mono hv,
    (o.span hb).filter_mono hv,(o.span hd).filter_mono hv,(o.tends.eventually_ge_atTop m).filter_mono hv,
    hp,ht.filter_mono hv,(shell_mean o).filter_mono hv] with x hx hz ha ha' hs hs' hl hpos hf hw
  let : NeZero (span r₁.factorial x.modulus) := ⟨hs.ne'⟩
  let : NeZero (span m.factorial x.modulus) := ⟨hs'.ne'⟩
  obtain ⟨f,hh,hf'⟩ := hx
  have hA : Aligned x r₁.factorial (k+1) m R δ (lossGate δ) := ha
  have hB : Aligned x r₁.factorial (k+1) m R δ (adjust δ) := ha'
  refine Pine.limit ρ fun t => ?_
  exact (shifted_one (h₀:=1*2^t.val) hm' hl hR hδ hA hB
    (hh.weaken (le_add_of_nonneg_right zero_le_one)) hf' hz (le_of_abs_le (hpos t)) hw
      (hf t)).trans_eq (by unfold δ;ring)

end
end Linnik2.Finch.Pine

end

/- PineMove -/
section
namespace Linnik2.Finch.Pine
open Finset Real Filter Hazel GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean (span span_grows)
open Half Landing Inlet Mesa Cairn Pecan Marina
variable {s t b r : ℕ} {o : Run s (t+1) neutral η}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}
variable [NeZero X] {S : Finset (ZMod w)ˣ}
open Laurel (act Sym)
open Walnut (Moments gain fee fee_set family_bound audit_mean)
variable (ρ : Law)
variable {Y z χ : ZMod X → ℝ}

def motion (d : ℕ) (f : ZMod X → ℝ) := act (wave ρ d X) f

def tariff (d X : ℕ) [NeZero X] (x : ZMod X) :=
  1.18*wave ρ d X x - wave ρ d X x ^ 2

lemma tariff_level (d X : ℕ) [NeZero X] : Level d (tariff ρ d X) := by
  have h := law_level ρ d X
  exact ⟨fun x => by simp only [tariff,h.even x],
    fun hv x => by simp only [tariff,h.fixed hv x]⟩

lemma motion_mean [NeZero d] [NeZero (span d X)] (hw : Invariant (wheel d) W)
    (f : ZMod X → ℝ) : pair W (motion ρ d f) = pair W f := by
  have h := (law_level ρ d X).push hw 1
  rw [wave_one,one_mul] at h
  rw [motion,Elm.dual (law_level ρ _ _ |>.even),h]

lemma motion_contract [NeZero d] (hw : Invariant (wheel d) W) (hn : ∀ i, 0 ≤ W i)
    (f : ZMod X → ℝ) : wsize W (motion ρ d f) ≤ wsize W f :=
  (law_level ρ d X).contract hw hn (wave_unit ρ) f

lemma trace_tariff (hw : Invariant (wheel d) W) (hn : ∀ i, 0 ≤ W i)
    (f : ZMod X → ℝ) :
    trace W f (tariff ρ d X) = 1.18*pair W (f * motion ρ d f) - wsize W (motion ρ d f) := by
  have h := law_level ρ d X
  rw [motion,←trace_eq h hw hn,wsize_pair,spectral h h hw hn]
  simp only [trace,tariff,sq,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]

end
end Linnik2.Finch.Pine

end

/- PineMoments -/
section
namespace Linnik2.Finch.Pine
open Finset Real Filter Hazel GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean (span span_grows)
open Half Landing Inlet Mesa Cairn Pecan Marina
variable {s t b r : ℕ} {o : Run s (t+1) neutral η}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}
variable [NeZero X] {S : Finset (ZMod w)ˣ}
open Laurel (act Sym)
open Walnut (Moments gain fee fee_set family_bound audit_mean)
variable (ρ : Law)
variable {Y z χ : ZMod X → ℝ}

lemma near_moments [NeZero d] [NeZero (span d X)] [NeZero (span r X)]
    (hb : 0 < b) (hR : 1 ≤ R) (hδ : 0 < δ)
    (h : R*(R*δ)+chargeError R 1 δ ≤ ε)
    (hf : Near r k b R δ f)
    (hm : Model.mass (Ω-W) ≤ 3) (hp : Plain X r k b (Ω-W) δ) :
    Moments Ω W f (motion ρ d f) ε := by
  have hg : Near r k b R δ (motion ρ d f) := by
    simpa only [one_mul,motion] using hf.act ((law_level ρ d X).even) (law_fare ρ) zero_lt_one hδ
  have hh := unit_near (N:=X) (k:=k) (d₀:=r) hb hR hδ.le
  refine ⟨?_,?_,(hf.plain hg hm hp hδ.le).trans h,(hg.plain hg hm hp hδ.le).trans h⟩
  · simpa only [mul_one] using (hf.plain hh hm hp hδ.le).trans h
  simpa only [mul_one] using (hg.plain hh hm hp hδ.le).trans h

lemma masked_moments (hv : (𝒱 : Filter Sample) ≤ o.models) (hk : 0 < k)
    (hV : Family 𝒱 k V₀) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ x in 𝒱, ∀ χ, Sheet m x χ →
      Moments (χ*liveWeight x) (χ*fixedWeight m x) (V₀ x) (motion ρ m.factorial (V₀ x)) ε := by
  obtain ⟨r,b,hb,R,hR,hh⟩ := hV.exists
  have hr := Nat.factorial_pos r
  obtain ⟨δ,hδ,_,h⟩ := tiny_continuous (f:=fun δ => R*(R*δ)+chargeError R 1 δ)
    (by unfold chargeError;fun_prop) (by simp [chargeError]) he
  filter_upwards [o.change_at (I:=Bool × Unit) hr hk hδ,eventually_ge_atTop b] with m hm hm'
  filter_upwards [hm.filter_mono hv,hh _ hδ,(o.span hr).filter_mono hv,
    (o.span (Nat.factorial_pos m)).filter_mono hv,(o.tends.eventually_ge_atTop m).filter_mono hv]
    with x hx h₁ h₂ h₃ hn
  let : NeZero (span r.factorial x.modulus) := ⟨h₂.ne'⟩
  let : NeZero (span m.factorial x.modulus) := ⟨h₃.ne'⟩
  intro χ hχ
  have hz := dvd_mul_right (wheel x.level.factorial) x.period
  refine near_moments ρ hb hR hδ h h₁ ?_ ?_
  · rw [←mul_sub]
    exact mask_mass (wheel_mass hz ((wheel_chain hn).trans hz)) hχ.small
  rw [←mul_sub]
  exact mirrored_plain hx hm' hχ.small hχ.period

end
end Linnik2.Finch.Pine

end

/- PineCenter -/
section
namespace Linnik2.Finch.Pine
open Finset Real Filter Hazel GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean (span span_grows)
open Half Landing Inlet Mesa Cairn Pecan Marina
variable {s t b r : ℕ} {o : Run s (t+1) neutral η}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}
variable [NeZero X] {S : Finset (ZMod w)ˣ}
open Laurel (act Sym)
open Walnut (Moments gain fee fee_set family_bound audit_mean)
variable (ρ : Law)
variable {Y z χ : ZMod X → ℝ}

lemma center_upper [NeZero d] [NeZero (span d X)]
    (hm : Moments Ω W f (motion ρ d f) ε) (hw : Invariant (wheel d) W)
    (hn : ∀ i, 0 ≤ Ω i) (hc : wsize Ω (z-f) ≤ δ) (hd : √(δ*7) ≤ ε)
    (hv : pair Ω 1 ≤ 1) (hp : pair Y 1 ≤ pair Ω 1 + ε)
    (hr : |pair (Y-Ω-Ω*z) 1| ≤ ε) :
    pair Ω (motion ρ d f) ≤ 5*ε := by
  have hu : wsize Ω 1 ≤ 7 := by rw [wsize_pair,one_mul];linarith only [hv]
  have ht := audit_mean hn hc hd hu hr
  rw [mul_one] at ht
  have hl := hm.left
  have hh := hm.right
  rw [pair_sub] at hl
  rw [pair_sub,motion_mean ρ hw] at hh
  linarith only [(abs_le.mp hh).2,(abs_le.mp hl).1,hp,ht]

lemma tariff_bound [NeZero d] [NeZero (span d X)]
    (hm : Moments Ω W f (motion ρ d f) ε) (hw : Invariant (wheel d) W) (hW : ∀ i, 0 ≤ W i)
    (hn : ∀ i, 0 ≤ Ω i) (hc : wsize Ω (z-f) ≤ δ)
    (hd : √(δ*7) ≤ ε) (he : ε ≤ 1)
    (hs : wsize W f ≤ 6) (hf : pair Ω (motion ρ d f) ≤ 5*ε)
    (hr : |pair (Y-Ω-Ω*z) (motion ρ d f)| ≤ ε)
    (h : gain Y Ω (motion ρ d f) ≤ R+2*ε) :
    trace W f (tariff ρ d X) ≤ R+9*ε := by
  have ht := hm.sq
  have hu := hm.cross
  rw [pair_sub,←wsize_pair,←wsize_pair] at ht
  rw [pair_sub] at hu
  have hg : wsize Ω (motion ρ d f) ≤ 7 := by
    linarith only [he,(motion_contract ρ hw hW f).trans hs,(abs_le.mp ht).2]
  have hp := audit_mean hn hc hd hg hr
  rw [trace_tariff ρ hw hW]
  unfold gain at h
  linarith only [hp,h,hf,(abs_le.mp ht).2,(abs_le.mp hu).1,(abs_nonneg _).trans hr]

end
end Linnik2.Finch.Pine

end

/- PineSettle -/
section
namespace Linnik2.Finch.Pine
open Finset Real Filter Hazel GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean (span span_grows)
open Half Landing Inlet Mesa Cairn Pecan Marina
variable {s t b r : ℕ} {o : Run s (t+1) neutral η}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}
variable [NeZero X] {S : Finset (ZMod w)ˣ}
open Laurel (act Sym)
open Walnut (Moments gain fee fee_set family_bound audit_mean)
variable (ρ : Law)
variable {Y z χ : ZMod X → ℝ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {ν : ℝ}
variable {x : Sample}

lemma settle_fee [NeZero w] [NeZero (span q.factorial x.modulus)]
    {u : x.Func} (he : 0 < ε) (he' : ε ≤ 1) (hd : √(δ*7) ≤ ε) (hm : q ≤ x.level)
    (hA : Area q.factorial w (primeField x) (liveWeight x) (fixedWeight q x) u (totalResidue x) δ ε)
    (h₁ : Listens w (primeField x) (liveWeight x) (totalResidue x) 1 ε)
    (h₂ : Listens w (primeField x) (liveWeight x) (totalResidue x) (motion ρ q.factorial u) ε)
    (h₃ : ∀ χ, Sheet q x χ → Moments (χ*liveWeight x) (χ*fixedWeight q x) u
      (motion ρ q.factorial u) ε)
    (h₄ : ∀ ℓ : (ZMod w)ˣ, fee ℓ (primeField x) (liveWeight x) (motion ρ q.factorial u) ≤ 1.27859 + ε)
    (h₅ : Pine.penalty ρ q.factorial u ≤ ε) (hν : 9*ε ≤ ν) :
    Enough w (fixedWeight q x) u (tariff ρ q.factorial x.modulus) 1.27859 ν := by
  refine partial_trace (tariff_level ρ ..) hA.hw hA.hn hA.inv hA.wpos ?_
  intro S
  have hs := arrayPaint_sheet (x:=x) hA.hw hA.hn S
  have hl := live_portion (x:=x) (hA.hw.trans (wheel_chain hm)) S
  have hi := inv_times hs.period hA.inv
  have hp := hA.cap S
  rw [←hl] at hp
  have hb : pair (arrayPaint S*liveWeight x) 1 ≤ 1 := by
    rw [hl]
    have ht : 0 < (w.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos _)
    exact (div_le_one ht).mpr (Nat.cast_le.mpr
      (by simpa only [ZMod.card_units_eq_totient] using card_le_univ S))
  have hn (i) := mul_nonneg (array_nn S i) (hA.opos i)
  have hv := h₃ _ hs
  have hc := center_upper ρ hv hi hn (hA.close S) hd hb hp (h₁ S)
  exact (tariff_bound ρ hv hi (fun i => mul_nonneg (array_nn S i) (hA.wpos i)) hn
    (hA.close S) hd he' (hA.energy S) hc (h₂ S) (fee_set S he.le h₄ h₅)).trans
    (add_le_add le_rfl hν)

end
end Linnik2.Finch.Pine

end

/- PineFinal -/
section
namespace Linnik2.Finch.Pine
open Finset Real Filter Hazel GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean (span span_grows)
open Half Landing Inlet Mesa Cairn Pecan Marina
variable {s t b r : ℕ} {o : Run s (t+1) neutral η}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}
variable [NeZero X] {S : Finset (ZMod w)ˣ}
open Laurel (act Sym)
open Walnut (Moments gain fee fee_set family_bound audit_mean)
variable (ρ : Law)
variable {Y z χ : ZMod X → ℝ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {ν : ℝ}
variable {x : Sample}

lemma family_motion (hV : Family 𝒱 k V₀)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hd : 0 < d) :
    Family 𝒱 k (fun x => motion ρ d (V₀ x)) := by
  refine hV.act (U₁:=fun x => wave ρ d x.modulus) (b:=1) ?_ le_rfl
  filter_upwards [(o.span hd).filter_mono hv] with x hx
  let : NeZero d := ⟨hd.ne'⟩
  let : NeZero (span d x.modulus) := ⟨hx.ne'⟩
  exact ⟨(law_level ρ d x.modulus).even,law_fare ρ⟩

theorem exact_tariff [NeBot ℱ] (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity A₁)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : Depth k)
    (hk' : 16384 < k+1) (hν : 0 < ν) :
    ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ w [NeZero w], w ∣ wheel q.factorial →
      ∀ᶠ x in 𝒱, Enough w (fixedWeight q x) (A₁ j x) (tariff ρ q.factorial x.modulus) 1.27859 ν := by
  let ε := min (ν/9) 1
  have he : 0 < ε := lt_min (by positivity) zero_lt_one
  have he' : ε ≤ 1 := min_le_right _ _
  have hn : 9*ε ≤ ν := by linarith only [show ε ≤ ν/9 from min_le_left _ _]
  obtain ⟨δ,hδ,_,hd⟩ := tiny_continuous (f:=fun t => √(t*7))
    (by fun_prop) (by simp) he
  have hR := o₀.total_rep hv (Nat.lt_succ_of_lt hk.2.1)
  filter_upwards [coat_size h hv,(h.offset hv).near _ hδ,
    (h.tends s).eventually (Half.trained ..),Pine.vanishing ρ h hv he] with j hj hc hj' hl
  have hf := of_trained hj' hv
  filter_upwards [hj,hl,masked_moments ρ hv (Nat.succ_pos k) hf he] with q hq hl' hm
  intro w _ hw
  have hp := family_motion ρ hf hv (Nat.factorial_pos q)
  have hh := eventually_all.mpr fun ℓ : (ZMod w)ˣ => family_bound ℓ hw hv hk' hp he
  filter_upwards [area hv hw he hc hq,read_portion hv hR hw (stable_one hv) he,
    read_portion hv hR hw hp.stable he,hm,hh,hl',(o₀.tends.eventually_ge_atTop q).filter_mono hv,
    (o₀.span (Nat.factorial_pos q)).filter_mono hv] with x hA h₁ h₂ h₃ h₄ h₅ h₆ h₇
  let : NeZero (span q.factorial x.modulus) := ⟨h₇.ne'⟩
  exact settle_fee ρ he he' hd h₆ hA h₁ h₂ h₃ h₄ h₅ hn

end
end Linnik2.Finch.Pine

end

/- BluePine -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Finch.Pine (Law wave wave_unit)
variable (ρ : Law)

def selected : Program := fun d v => ∑ i : Fin d, ρ.p d i * (v i)^2

def trimmed : Program := fun d v => 1.18 * selected ρ d v - selected ρ d v ^ 2

lemma selected_wave (d X : ℕ) [NeZero X] (y : ZMod X) :
    selected ρ d (envelope d y) = wave ρ d X y := by
  simp only [selected,envelope,wave,Finch.Lilt.pulse,Complex.norm_conj]

lemma trimmed_cost : Pays (trimmed ρ) 1.27859 := by
  intro ι ℱ _ L₁ 𝒱 k o h hv hk hk' ν hν
  have eq (d X : ℕ) [NeZero X] :
      weightAt (trimmed ρ) d X = Finch.Pine.tariff ρ d X := by
    ext y
    simp only [weightAt,trimmed,selected_wave,Finch.Pine.tariff]
  simp only [eq]
  exact Finch.Pine.exact_tariff ρ h hv hk hk' hν

def pine : Label := ⟨trimmed ρ,1.27859,by norm_num,trimmed_cost ρ,by
  intro d X _ _ y
  simp only [weightAt,trimmed,selected_wave]
  have h := wave_unit (D:=d) ρ y
  nlinarith only [h.1,h.2]⟩

lemma increment (d : ℕ) (v : Fin d → ℝ) :
    trimmed ρ d v - tax d v =
      (1.18 - 2*squared d v) * (selected ρ d v - squared d v) -
      (selected ρ d v - squared d v)^2 := by
  unfold trimmed tax
  ring

end
end Linnik2.Blue

end

/- HeronPetal -/
section
namespace Linnik2.Heron
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {a b c d : ℝ} {n w : ℕ}

namespace Petal

def price (a b c d : ℝ) := a*(1-b)^2*(1-c)*(1-d)*(2+c+d)
def wedge (a b c d : ℝ) := (a-b)^2*(1-c-d)*(2+c+d)
def stem (a b c d : ℝ) := a*(1-b)*(1-c)*(1-d)
def At (x : ℝ) := x ∈ Set.Icc (0:ℝ) 1

lemma pairwise (ha : At a) (hb : At b) (hc : At c) (hd : At d) :
    wedge a b c d ≤ price a b c d + price b a c d := by
  obtain ⟨ha,ha'⟩ := ha
  obtain ⟨hb,hb'⟩ := hb
  obtain ⟨hc,hc'⟩ := hc
  obtain ⟨hd,hd'⟩ := hd
  have h₀ : (a-b)^2 ≤ a*(1-b)^2+b*(1-a)^2 := by
    linarith only [show 0 ≤ (a+b)*(1-a)*(1-b) from
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ha')) (sub_nonneg.mpr hb')]
  have h₁ : 1-c-d ≤ (1-c)*(1-d) := by linarith only [mul_nonneg hc hd]
  have h₂ : 0 ≤ (1-c)*(1-d) := mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr hd')
  have h₃ := (mul_le_mul_of_nonneg_left h₁ (sq_nonneg (a-b))).trans
    (mul_le_mul_of_nonneg_right h₀ h₂)
  exact (mul_le_mul_of_nonneg_right h₃ (show 0 ≤ 2+c+d by positivity)).trans_eq (by unfold price;ring)

lemma cluster (ha : At a) (hb : At b) (hc : At c) (hd : At d) :
    price a b c d + price a c b d + price a d b c ≤ 6*stem a b c d := by
  have hs : 0 ≤ stem a b c d := mul_nonneg (mul_nonneg (mul_nonneg
    ha.1 (sub_nonneg.mpr hb.2)) (sub_nonneg.mpr hc.2)) (sub_nonneg.mpr hd.2)
  have h : 0 ≤ b*c+b*d+c*d := add_nonneg (add_nonneg (mul_nonneg hb.1 hc.1) (mul_nonneg hb.1 hd.1)) (mul_nonneg hc.1 hd.1)
  rw [show price a b c d + price a c b d + price a d b c =
    stem a b c d * (6-2*(b*c+b*d+c*d)) by unfold price stem;ring]
  rw [mul_comm 6]
  exact mul_le_mul_of_nonneg_left (by linarith only [h]) hs

end Petal

end
end Linnik2.Heron

end

/- HeronPetals -/
section
namespace Linnik2.Heron
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {a b c d : ℝ} {n w : ℕ}

namespace Petal

def sumGap (a b c d : ℝ) :=
  6*(stem a b c d + stem b a c d + stem c a b d + stem d a b c) -
    (wedge a b c d +
      wedge a c b d +
      wedge a d b c +
      wedge b c a d +
      wedge b d a c +
      wedge c d a b)

lemma gap_nn (ha : At a) (hb : At b) (hc : At c) (hd : At d) :
    0 ≤ sumGap a b c d := by
  unfold sumGap
  linarith only [cluster ha hb hc hd,
    cluster hb ha hc hd,
    cluster hc ha hb hd,
    cluster hd ha hb hc,
    pairwise ha hb hc hd,
    pairwise ha hc hb hd,
    pairwise ha hd hb hc,
    pairwise hb hc ha hd,
    pairwise hb hd ha hc,
    pairwise hc hd ha hb]

end Petal

namespace Pack

def leaf (u : Pack) := Pack.mk (u.a*(1-u.a)) (u.b*(1-u.b)) (u.c*(1-u.c)) (u.d*(1-u.d))
def cross (u v : Pack) :=
  ((u.a+u.b+u.c+u.d)*(v.a+v.b+v.c+v.d)-(u.a*v.a+u.b*v.b+u.c*v.c+u.d*v.d))/12
def sharp (u : Pack) :=
  u.three + (u.leaf.one - 3*u.cross u.leaf + u.leaf.two)/2

lemma sharp_eq (u : Pack) : 48*(u.sharp-u.four) = Petal.sumGap u.a u.b u.c u.d := by
  simp only [sharp,four,three,leaf,one,cross,two,Petal.sumGap,Petal.wedge,Petal.stem]
  ring

theorem product_sharp (u : Pack) (hu : u.Valid) : u.four ≤ u.sharp := by
  have h := Petal.gap_nn hu.1 hu.2.1 hu.2.2.1 hu.2.2.2
  rw [←sharp_eq u] at h
  linarith only [h]

end Pack

end
end Linnik2.Heron

end

/- HeronBlade -/
section
namespace Linnik2.Heron
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {a b c d : ℝ} {n w : ℕ}

namespace Pack

def boost (x : ℝ) := x^2+x/2
def boosted (v : Pack) := Pack.mk (boost v.a) (boost v.b) (boost v.c) (boost v.d)

lemma centered_sharp (x : Pack) (m r : ℝ) :
    x.sharp =
      m^3 + (1-3*m+r)*r/2 +
      (3*m^2 - (3/2)*r)*(x.center m).one + ((1-3*m)/2 + r)*(x.leaf.center r).one +
      (3*m-9/8)*(x.center m).two + (x.boosted.center (3*m/2-r)).two/2 +
      (x.center m).three := by
  simp only [sharp,three,leaf,one,cross,two,boosted,boost,center]
  ring

theorem fourth (x : Pack) (hx : x.Valid) (m r : ℝ) :
    x.four ≤
      let u := (x.center m)
      m^3 + (1-3*m+r)*r/2 + (3*m^2 + (1-3*m-r)/2)*u.one +
      ((3*m-1)/2-r)*(x.sq.center (m-r)).one +
      (3*m-9/8)*u.two + (x.boosted.center (3*m/2-r)).two/2 + u.three := by
  refine (x.product_sharp hx).trans_eq ?_
  rw [x.centered_sharp m r]
  simp only [one,leaf,sq,center]
  ring

lemma boost_limit (ha : a ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    boost a ^ 2 ≤ 9/4*a^2 - (2*t*a-t^2)*(1-a)*(2+a) := by
  have h := mul_nonneg (mul_nonneg (sq_nonneg (a-t)) (sub_nonneg.mpr ha.2))
    (add_nonneg (by norm_num : (0:ℝ) ≤ 2) ha.1)
  unfold boost
  linarith only [h]

end Pack

end
end Linnik2.Heron

end

/- HeronDrift -/
section
namespace Linnik2.Heron
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {a b c d : ℝ} {n w : ℕ}

namespace Petal

def cost (a b m v t : ℝ) := (a+b)^2*v -
  (1-m)*t^2*(2*a*b + b^2*(1+t)) - (a*m+b*v)^2

def toll (a b t x : ℝ) := (1-x)*(2*a*b*t*(2*x-t)+b^2*t*(2*x-t+t*(3*x-2*t)))

lemma dual (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ c) (hd : At d) :
    (a*d+b*d^2)^2 ≤ (a+b)^2*d^2-toll a b c d := by
  have h₁ : 0 ≤ 1-d := sub_nonneg.mpr hd.2
  have h₂ := hd.1
  have h : 0 ≤ (1-d)*(d-c)^2*(2*a*b+b^2*(1+d+2*c)) := by positivity
  unfold toll
  linarith only [h]

variable {I : Type} [Fintype I] [Nonempty I]
variable {v : I → ℝ} {m V : ℝ}

lemma toll_total (hm : (𝔼 i, v i) = m) (hy : (𝔼 i, (v i)^2) = V)
    (ht : (1-m)*c = m-V) (a b : ℝ) :
    (𝔼 i, toll a b c (v i)) = (1-m)*c^2*(2*a*b + b^2*(1+c)) := by
  have h (i : I) : toll a b c (v i) =
      (2*a*b*c*2+b^2*c*(2+3*c))*(v i-(v i)^2) -
      (2*a*b*c^2+b^2*c^2*(1+2*c))*(1-v i) := by unfold toll; ring
  simp only [h,expect_sub_distrib,←mul_expect,hm,hy,expect_const,univ_nonempty]
  rw [←ht]
  ring

theorem variance (hm : (𝔼 i, v i) = m) (hy : (𝔼 i, (v i)^2) = V)
    (hx : ∀ i, At (v i)) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : (1-m)*c = m-V) :
    (𝔼 i, (a*(v i-m)+b*((v i)^2-V))^2) ≤ cost a b m V c := by
  have h := expect_le_expect (s:=univ) fun i _ => dual ha hb hc (hx i)
  rw [expect_sub_distrib,←mul_expect,hy,toll_total hm hy ht] at h
  have he (i : I) : (a*(v i-m)+b*((v i)^2-V))^2 =
      (a*v i+b*(v i)^2)^2 - (2*(a*m+b*V))*(a*v i+b*(v i)^2) + (a*m+b*V)^2 := by ring
  simp only [he,expect_sub_distrib,expect_add_distrib,←mul_expect,hm,hy,expect_const,univ_nonempty]
  unfold cost
  linarith only [h]

end Petal

end
end Linnik2.Heron

end

/- HeronRoot -/
section
namespace Linnik2.Heron
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {a b c d : ℝ} {n w : ℕ}

namespace Petal
def rootCost (m V t : ℝ) :=
  (1-2*t)^2*V+(2*t-1/2)^2*(m-V)-(V-2*t*m)^2

lemma root_bound (ha : At a) (t : ℝ) :
    (a^2-2*t*a)^2 ≤ (1-2*t)^2*a^2+(2*t-1/2)^2*(a-a^2) := by
  linarith only [mul_nonneg (mul_nonneg ha.1 (sub_nonneg.mpr ha.2))
    (sq_nonneg (a-(2*t-1/2)))]

variable {I : Type} [Fintype I] [Nonempty I]
variable {v : I → ℝ} {m V : ℝ}

lemma root_variance (hm : (𝔼 i, v i) = m) (hy : (𝔼 i, (v i)^2) = V)
    (hx : ∀ i, At (v i)) (t : ℝ) :
    (𝔼 i, ((v i-t)^2 - (V-m^2+(m-t)^2))^2) ≤ rootCost m V t := by
  have h := expect_le_expect (s:=univ) fun i _ => root_bound (hx i) t
  rw [expect_add_distrib,←mul_expect,←mul_expect,expect_sub_distrib,hm,hy] at h
  have he (i : I) : ((v i-t)^2-(V-m^2+(m-t)^2))^2 =
      ((v i)^2-2*t*v i)^2 - (2*(V-2*t*m))*((v i)^2-2*t*v i) + (V-2*t*m)^2 := by ring
  simp only [he,expect_sub_distrib,expect_add_distrib,←mul_expect,hm,hy,expect_const,univ_nonempty]
  unfold rootCost
  linarith only [h]

end Petal

end
end Linnik2.Heron

end

/- HeronBow -/
section
namespace Linnik2.Heron
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {a b c d : ℝ} {n w : ℕ}

namespace Petal
def constant (m v x : ℝ) := m^4 + v^2 + 2*x^2*v
def entry (m v x : ℝ) := m^3 - x^3 - (m-x)*(v+x^2)

lemma quartic (u : Pack) (m v x : ℝ) : u.four ≤
    constant m v x + 4*(entry m v x*(u.center m).one +
       (v+x^2)/2*(u.sq.center (v+m^2)).one) +
    6*(m^2-x^2)*(u.center m).two + 4*(m-x)*(u.center m).three +
      ((u.center (m-x)).sq.center (v+x^2)).two := by
  refine (u.first (m-x) (v+x^2)).trans_eq ?_
  rw [quart,constant,entry]
  simp only [Pack.one,Pack.two,Pack.three,Pack.center,Pack.sq]
  ring

lemma entry_nn {x m v : ℝ} (hx : x ≤ m) (hv : v ≤ m^2+m*x) : 0 ≤ entry m v x := by
  have h : 0 ≤ (m-x)*(m^2+m*x-v) := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hv)
  unfold entry
  linarith only [h]

end Petal

end
end Linnik2.Heron

end
