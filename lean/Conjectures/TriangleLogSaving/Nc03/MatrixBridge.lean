import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Conjectures.TriangleLogSaving.Nc03.BaseBridge2

namespace NC03Bridge
open Finset BigOperators NC03Core

lemma sum_adj_eq_sum_pts (p : Nat) (x : Nat) (hx : x < 171) :
    let val (r : Nat) : Int := Int.ofNat ((p >>> (26 * r)) &&& 67108863) - 33554432
    (∑ k ∈ D0, val k * (if x ∈ b0 k then (-1 : Int) else 1)) =
      (∑ k ∈ D0, val k) - 2 * ((pts171 x).foldl (fun acc r => acc + val r) 0) := by
  intro val
  have hfold : ∀ (l : List Nat) (acc : Int),
      l.foldl (fun a r => a + val r) acc = acc + (l.map val).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a t ih => intro acc; simp [List.foldl, ih, add_assoc]
  rw [hfold, zero_add, ← List.sum_toFinset val (pts171_nodup x hx), pts171_toFinset_eq x hx]
  have he : ∀ k ∈ D0, val k * (if x ∈ b0 k then (-1 : Int) else 1) =
      val k - 2 * (if x ∈ b0 k then val k else 0) := fun k _ => by split_ifs <;> ring
  rw [sum_congr rfl he, sum_sub_distrib, ← mul_sum, sum_filter]

lemma sum_k_eq_sum_pts (r x : Nat) (hx : x < 171) :
    (∑ k ∈ I0, kVal r k * (if x ∈ b0 k then (-1 : Int) else 1)) =
      (∑ k ∈ I0, kVal r k) - 2 * ((pts175 x).foldl (fun acc i => acc + kVal r i) 0) := by
  have hfold : ∀ (l : List Nat) (acc : Int),
      l.foldl (fun a i => a + kVal r i) acc = acc + (l.map (kVal r)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a t ih => intro acc; simp [List.foldl, ih, add_assoc]
  rw [hfold, zero_add, ← List.sum_toFinset (kVal r) (pts175_nodup x hx), pts175_toFinset_eq x hx]
  have he : ∀ k ∈ I0, kVal r k * (if x ∈ b0 k then (-1 : Int) else 1) =
      kVal r k - 2 * (if x ∈ b0 k then kVal r k else 0) := fun k _ => by split_ifs <;> ring
  rw [sum_congr rfl he, sum_sub_distrib, ← mul_sum, sum_filter]

lemma adj_mat_eq (i j : Nat) (hi : i < 171) (hj : j < 171) :
    (∑ k ∈ D0, adjVal i k * (if j ∈ b0 k then (-1 : Int) else 1)) =
      if i = j then (deltaVal : Int) else 0 := by
  by_cases h0 : i < 57
  · have hchk : checkAdjRow0 i = true := by
      by_cases s0 : i < 19
      · exact (rangeSliceAll_eq_true_iff 0 19 checkAdjRow0).mp h_adj0_0 i (by omega) (by omega)
      · by_cases s1 : i < 38
        · exact (rangeSliceAll_eq_true_iff 19 19 checkAdjRow0).mp h_adj0_1 i (by omega) (by omega)
        · exact (rangeSliceAll_eq_true_iff 38 19 checkAdjRow0).mp h_adj0_2 i (by omega) (by omega)
    unfold checkAdjRow0 at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    have hsum := hchk.1
    have hpt := (rangeAll_eq_true_iff 171 _).mp hchk.2 j hj
    simp only [beq_iff_eq, zero_add] at hpt
    have hveq : ∀ k ∈ D0, adjVal i k =
        Int.ofNat (((adjPackPart0 i) >>> (26 * k)) &&& 67108863) - 33554432 := by
      intro k hk; unfold adjVal adjValPart0; simp [mem_range.mp hk, h0]
    rw [sum_congr rfl (fun k hk => by rw [hveq k hk])]
    rw [sum_adj_eq_sum_pts (adjPackPart0 i) j hj]
    have ht : (∑ k ∈ D0, (Int.ofNat (((adjPackPart0 i) >>> (26 * k)) &&& 67108863) - 33554432)) = adjTotPart0 i := by
      rw [← hsum]; unfold sumAdjRow0 D0
      have hl : ∀ n acc, sumAdjRow0.loop (adjPackPart0 i) n acc =
          acc + ∑ k ∈ Finset.range n, (Int.ofNat (((adjPackPart0 i) >>> (26 * k)) &&& 67108863) - 33554432) := by
        intro n
        induction n with
        | zero => intro acc; simp [sumAdjRow0.loop]
        | succ m ih => intro acc; simp only [sumAdjRow0.loop, sum_range_succ, ih]; ring
      simpa using (hl 171 0).symm
    rw [ht]
    simpa [sumPtsAdj0] using hpt
  · by_cases h1 : i < 114
    · have hchk : checkAdjRow1 (i - 57) = true := by
        by_cases s0 : i - 57 < 19
        · exact (rangeSliceAll_eq_true_iff 0 19 checkAdjRow1).mp h_adj1_0 (i - 57) (by omega) (by omega)
        · by_cases s1 : i - 57 < 38
          · exact (rangeSliceAll_eq_true_iff 19 19 checkAdjRow1).mp h_adj1_1 (i - 57) (by omega) (by omega)
          · exact (rangeSliceAll_eq_true_iff 38 19 checkAdjRow1).mp h_adj1_2 (i - 57) (by omega) (by omega)
      unfold checkAdjRow1 at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      have hsum := hchk.1
      have hpt := (rangeAll_eq_true_iff 171 _).mp hchk.2 j hj
      simp only [beq_iff_eq, show 57 + (i - 57) = i from by omega] at hpt
      have hveq : ∀ k ∈ D0, adjVal i k =
          Int.ofNat (((adjPackPart1 (i - 57)) >>> (26 * k)) &&& 67108863) - 33554432 := by
        intro k hk; unfold adjVal adjValPart1; simp [mem_range.mp hk, h0, h1]
      rw [sum_congr rfl (fun k hk => by rw [hveq k hk])]
      rw [sum_adj_eq_sum_pts (adjPackPart1 (i - 57)) j hj]
      have ht : (∑ k ∈ D0, (Int.ofNat (((adjPackPart1 (i - 57)) >>> (26 * k)) &&& 67108863) - 33554432)) = adjTotPart1 (i - 57) := by
        rw [← hsum]; unfold sumAdjRow1 D0
        have hl : ∀ n acc, sumAdjRow1.loop (adjPackPart1 (i - 57)) n acc =
            acc + ∑ k ∈ Finset.range n, (Int.ofNat (((adjPackPart1 (i - 57)) >>> (26 * k)) &&& 67108863) - 33554432) := by
          intro n
          induction n with
          | zero => intro acc; simp [sumAdjRow1.loop]
          | succ m ih => intro acc; simp only [sumAdjRow1.loop, sum_range_succ, ih]; ring
        simpa using (hl 171 0).symm
      rw [ht]
      simpa [sumPtsAdj1] using hpt
    · have hchk : checkAdjRow2 (i - 114) = true := by
        by_cases s0 : i - 114 < 19
        · exact (rangeSliceAll_eq_true_iff 0 19 checkAdjRow2).mp h_adj2_0 (i - 114) (by omega) (by omega)
        · by_cases s1 : i - 114 < 38
          · exact (rangeSliceAll_eq_true_iff 19 19 checkAdjRow2).mp h_adj2_1 (i - 114) (by omega) (by omega)
          · exact (rangeSliceAll_eq_true_iff 38 19 checkAdjRow2).mp h_adj2_2 (i - 114) (by omega) (by omega)
      unfold checkAdjRow2 at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      have hsum := hchk.1
      have hpt := (rangeAll_eq_true_iff 171 _).mp hchk.2 j hj
      simp only [beq_iff_eq, show 114 + (i - 114) = i from by omega] at hpt
      have hveq : ∀ k ∈ D0, adjVal i k =
          Int.ofNat (((adjPackPart2 (i - 114)) >>> (26 * k)) &&& 67108863) - 33554432 := by
        intro k hk; unfold adjVal adjValPart2; simp [mem_range.mp hk, h0, h1, hi]
      rw [sum_congr rfl (fun k hk => by rw [hveq k hk])]
      rw [sum_adj_eq_sum_pts (adjPackPart2 (i - 114)) j hj]
      have ht : (∑ k ∈ D0, (Int.ofNat (((adjPackPart2 (i - 114)) >>> (26 * k)) &&& 67108863) - 33554432)) = adjTotPart2 (i - 114) := by
        rw [← hsum]; unfold sumAdjRow2 D0
        have hl : ∀ n acc, sumAdjRow2.loop (adjPackPart2 (i - 114)) n acc =
            acc + ∑ k ∈ Finset.range n, (Int.ofNat (((adjPackPart2 (i - 114)) >>> (26 * k)) &&& 67108863) - 33554432) := by
          intro n
          induction n with
          | zero => intro acc; simp [sumAdjRow2.loop]
          | succ m ih => intro acc; simp only [sumAdjRow2.loop, sum_range_succ, ih]; ring
        simpa using (hl 171 0).symm
      rw [ht]
      simpa [sumPtsAdj2] using hpt

lemma k_mat_eq (r j : Nat) (hr : r < 4) (hj : j < 171) :
    (∑ k ∈ I0, kVal r k * (if j ∈ b0 k then (-1 : Int) else 1)) = 0 := by
  have hchk := (rangeAll_eq_true_iff 4 checkKRow).mp h_kAll r hr
  unfold checkKRow at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  have hpt := (rangeAll_eq_true_iff 171 _).mp hchk.2 j hj
  rw [sum_k_eq_sum_pts r j hj]
  have hsum : (∑ k ∈ I0, kVal r k) = kTot r := by
    rw [← hchk.1]; unfold sumKRow I0
    have hl : ∀ n acc, sumKRow.loop r n acc = acc + ∑ k ∈ Finset.range n, kVal r k := by
      intro n
      induction n with
      | zero => intro acc; simp [sumKRow.loop]
      | succ m ih => intro acc; simp only [sumKRow.loop, sum_range_succ, ih]; ring
    simpa using (hl 175 0).symm
  rw [hsum]
  simpa [sumPtsK] using hpt

lemma expand_sc0 (S : Finset Nat) (coef : Nat -> Int) (d : Nat -> Real) :
    (∑ k ∈ S, (coef k : Real) * Y0 d k) =
      ∑ x ∈ D0, ((∑ k ∈ S, coef k * (if x ∈ b0 k then (-1 : Int) else 1) : Int) : Real) * d x := by
  unfold Y0 sc0
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Int.cast_sum, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> push_cast <;> ring

lemma adj_mul_Y0 (d : Nat -> Real) (i : Nat) (hi : i < 171) :
    (∑ k ∈ D0, (adjVal i k : Real) * Y0 d k) = (deltaVal : Real) * d i := by
  rw [expand_sc0 D0 (adjVal i) d]
  have hcongr : ∀ x ∈ D0,
      ((∑ k ∈ D0, adjVal i k * (if x ∈ b0 k then (-1 : Int) else 1) : Int) : Real) * d x =
      if i = x then (deltaVal : Real) * d x else 0 := by
    intro x hx
    rw [adj_mat_eq i x hi (mem_range.mp hx)]
    split_ifs <;> simp
  rw [sum_congr rfl hcongr, sum_ite_eq D0 i]
  simp [D0, hi]

lemma k_mul_Y0 (d : Nat -> Real) (r : Nat) (hr : r < 4) :
    (∑ k ∈ I0, (kVal r k : Real) * Y0 d k) = 0 := by
  rw [expand_sc0 I0 (kVal r) d]
  refine sum_eq_zero fun x hx => ?_
  rw [k_mat_eq r x hr (mem_range.mp hx)]
  simp

lemma exists_nonzero_ker_of_lt_gen (D S : Finset Nat) (b : Nat -> Finset Nat) (hcard : S.card < D.card) :
    ∃ d : Nat -> Real, (∃ x ∈ D, d x ≠ 0) ∧ ∀ i ∈ S, (∑ x ∈ D, if x ∈ b i then -d x else d x) = 0 := by
  let L : (D -> Real) →ₗ[Real] (S -> Real) :=
    { toFun := fun v i => ∑ x : D, if x.val ∈ b i.val then -v x else v x
      map_add' := fun u v => by
        funext i; simp only [Pi.add_apply, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => by split_ifs <;> ring
      map_smul' := fun c v => by
        funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        refine sum_congr rfl fun x _ => by split_ifs <;> ring }
  have hdim : Module.finrank Real (S -> Real) < Module.finrank Real (D -> Real) := by
    simp only [Module.finrank_pi_fintype, Module.finrank_self, sum_const, card_univ,
      Fintype.card_coe, smul_eq_mul, mul_one]
    exact hcard
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    exact not_le_of_gt hdim (LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot))
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨fun x => if h : x ∈ D then v ⟨x, h⟩ else 0, ?_, ?_⟩
  · have : ∃ x : D, v x ≠ 0 := by
      by_contra h; push Not at h; exact hv_ne (funext h)
    obtain ⟨x, hx⟩ := this
    exact ⟨x.val, x.property, by simp [x.property, hx]⟩
  · intro i hi
    have hLv : L v ⟨i, hi⟩ = 0 := congrFun (LinearMap.mem_ker.mp hv_ker) ⟨i, hi⟩
    rw [← Finset.sum_coe_sort D]
    have heq : (∑ x : D, if x.val ∈ b i then -(if h : x.val ∈ D then v ⟨x.val, h⟩ else 0)
        else (if h : x.val ∈ D then v ⟨x.val, h⟩ else 0)) = L v ⟨i, hi⟩ :=
      Finset.sum_congr rfl fun x _ => by simp only [x.property, dite_true]
    exact heq.trans hLv

lemma exists_nonzero_ker_of_lt (S : Finset Nat) (hcard : S.card < 171) :
    ∃ d : Nat -> Real, (∃ x ∈ D0, d x ≠ 0) ∧ ∀ i ∈ S, sc0 d (b0 i) = 0 :=
  exists_nonzero_ker_of_lt_gen D0 S b0 (by rw [D0, card_range]; exact hcard)

lemma refutation_from_m_gen (D I : Finset Nat) (b : Nat -> Finset Nat)
    (hDne : D.Nonempty) (e : Nat) (heI : e ∈ I) (U S : Finset Nat)
    (hSsub : S ⊆ I) (he : e ∉ S) (hlt : (I.erase e).card - S.card < D.card)
    (m : Nat -> Real) (hmPos : ∀ x ∈ D, 0 < m x)
    (hmS : ∀ i ∈ S, (∑ x ∈ D, if x ∈ b i then -m x else m x) = 0)
    (hmU : (∑ x ∈ D, if x ∈ U then -m x else m x) = 0) :
    ¬ (∀ w v : Nat -> Real, (∀ i ∈ D, 0 < w i) -> (∀ i ∈ D, 0 < v i) ->
        (∀ i ∈ I.erase e, (∑ x ∈ D, if x ∈ b i then -w x else w x) ^ 2 =
          (∑ x ∈ D, if x ∈ b i then -v x else v x) ^ 2) ->
        (∑ x ∈ D, if x ∈ U then -w x else w x) ^ 2 =
          (∑ x ∈ D, if x ∈ U then -v x else v x) ^ 2 -> ∀ i ∈ D, w i = v i) := by
  intro hworks
  let keep := (I.erase e) \ S
  have hkeep_card : keep.card < D.card := by
    have hsub : S ⊆ I.erase e := fun i hi => mem_erase.mpr ⟨fun h => he (h ▸ hi), hSsub hi⟩
    have h1 : keep.card = (I.erase e).card - S.card := by rw [card_sdiff, inter_eq_left.mpr hsub]
    omega
  obtain ⟨d, ⟨x0, hx0, hd0⟩, hdKeep⟩ := exists_nonzero_ker_of_lt_gen D keep b hkeep_card
  obtain ⟨eps, heps_pos, hbound⟩ : ∃ eps : Real, 0 < eps ∧ ∀ x ∈ D, eps * |d x| < m x := by
    let ratio (x : Nat) : Real := m x / (|d x| + 1)
    have hpos_inf : 0 < D.inf' hDne ratio :=
      (lt_inf'_iff hDne).mpr fun x hx => div_pos (hmPos x hx) (by positivity)
    refine ⟨D.inf' hDne ratio / 2, half_pos hpos_inf, fun x hx => ?_⟩
    have h1 : D.inf' hDne ratio ≤ ratio x := inf'_le ratio hx
    have h2 : D.inf' hDne ratio / 2 < ratio x := by linarith
    have h3 : 0 < |d x| + 1 := by positivity
    have h4 : (D.inf' hDne ratio / 2) * (|d x| + 1) < m x := (lt_div_iff₀ h3).mp h2
    linarith [half_pos hpos_inf]
  let w : Nat -> Real := fun x => m x + eps * d x
  let v : Nat -> Real := fun x => m x - eps * d x
  have hwPos : ∀ x ∈ D, 0 < w x := fun x hx => by
    have h1 := hbound x hx
    have h2 : -(eps * |d x|) ≤ eps * d x := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le (d x)) heps_pos.le; linarith
    linarith
  have hvPos : ∀ x ∈ D, 0 < v x := fun x hx => by
    have h1 := hbound x hx
    have h2 : eps * d x ≤ eps * |d x| := mul_le_mul_of_nonneg_left (le_abs_self (d x)) heps_pos.le
    linarith
  have hsc_lin : ∀ (U' : Finset Nat) (s : Real),
      (∑ x ∈ D, if x ∈ U' then -(m x + s * d x) else (m x + s * d x)) =
        (∑ x ∈ D, if x ∈ U' then -m x else m x) + s * (∑ x ∈ D, if x ∈ U' then -d x else d x) := by
    intro U' s
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => by split_ifs <;> ring
  have hsc_w : ∀ U', (∑ x ∈ D, if x ∈ U' then -w x else w x) =
      (∑ x ∈ D, if x ∈ U' then -m x else m x) + eps * (∑ x ∈ D, if x ∈ U' then -d x else d x) :=
    fun U' => hsc_lin U' eps
  have hsc_v : ∀ U', (∑ x ∈ D, if x ∈ U' then -v x else v x) =
      (∑ x ∈ D, if x ∈ U' then -m x else m x) - eps * (∑ x ∈ D, if x ∈ U' then -d x else d x) :=
    fun U' => by simpa [v, sub_eq_add_neg, neg_mul] using hsc_lin U' (-eps)
  have hagree : ∀ i ∈ I.erase e, (∑ x ∈ D, if x ∈ b i then -w x else w x) ^ 2 =
      (∑ x ∈ D, if x ∈ b i then -v x else v x) ^ 2 := by
    intro i hi
    rw [hsc_w, hsc_v]
    by_cases hS : i ∈ S
    · rw [hmS i hS]; ring
    · have hk : i ∈ keep := mem_sdiff.mpr ⟨hi, hS⟩
      rw [hdKeep i hk]; ring
  have hUeq : (∑ x ∈ D, if x ∈ U then -w x else w x) ^ 2 =
      (∑ x ∈ D, if x ∈ U then -v x else v x) ^ 2 := by
    rw [hsc_w, hsc_v, hmU]; ring
  have hsame := hworks w v hwPos hvPos hagree hUeq x0 hx0
  simp only [w, v] at hsame
  have hmul0 : 2 * eps * d x0 = 0 := by linarith
  have h2eps : 2 * eps ≠ 0 := by linarith
  exact hd0 ((mul_eq_zero.mp hmul0).resolve_left h2eps)

lemma refutation_from_m (e : Nat) (heI : e ∈ I0) (U : Finset Nat) (S : Finset Nat)
    (hSsub : S ⊆ I0) (hScard : S.card = 4) (he : e ∉ S)
    (m : Nat -> Real) (hmPos : ∀ x ∈ D0, 0 < m x)
    (hmS : ∀ i ∈ S, sc0 m (b0 i) = 0) (hmU : sc0 m U = 0) :
    ¬ (∀ w v : Nat -> Real, (∀ i ∈ D0, 0 < w i) -> (∀ i ∈ D0, 0 < v i) ->
        (∀ i ∈ I0.erase e, sc0 w (b0 i) ^ 2 = sc0 v (b0 i) ^ 2) ->
        sc0 w U ^ 2 = sc0 v U ^ 2 -> ∀ i ∈ D0, w i = v i) := by
  have hDne : D0.Nonempty := ⟨0, mem_range.mpr (by decide)⟩
  have hlt : (I0.erase e).card - S.card < D0.card := by
    rw [card_erase_of_mem heI, I0, card_range, hScard, D0, card_range]; omega
  exact refutation_from_m_gen D0 I0 b0 hDne e heI U S hSsub he hlt m hmPos hmS hmU

end NC03Bridge
