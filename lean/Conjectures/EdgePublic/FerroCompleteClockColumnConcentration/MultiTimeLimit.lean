import Mathlib
import Conjectures.EdgePublic.FerroCompleteClockColumnConcentration.LocalWords

noncomputable section
namespace FCCC.MT

open Filter Matrix NormedSpace Finset Complex
open scoped Classical Topology Matrix.Norms.L2Operator

-- ============================================================================
-- Section 4: Multi-time word limits and Dyson missing-edge limits
-- ============================================================================

section FinalLimits
open FTOD

private abbrev E (l : ℕ) := X l × Fin 3

private def touchV {l : ℕ} (S : Finset (X l)) : Finset (E l) :=
  Finset.univ.filter fun e => e.1 ∈ S ∨ FSM.tip e ∈ S

private lemma touchV_iff {l : ℕ} (S : Finset (X l)) {e : E l} :
    e ∈ touchV S ↔ e.1 ∈ S ∨ FSM.tip e ∈ S := by
  simp [touchV]

private lemma touchV_le {l : ℕ} (S : Finset (X l)) : (touchV S).card ≤ 6 * S.card := by
  have hsub : touchV S ⊆ (Finset.univ.filter fun e : E l => e.1 ∈ S) ∪
      (Finset.univ.filter fun e : E l => FSM.tip e ∈ S) := by
    intro e he; simp only [touchV, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union] at he ⊢; exact he
  have h1 : (Finset.univ.filter fun e : E l => e.1 ∈ S).card ≤ 3 * S.card := by
    have hmap : (Finset.univ.filter fun e : E l => e.1 ∈ S) ⊆
        S.biUnion fun x => Finset.univ.image fun d : Fin 3 => (x, d) := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact Finset.mem_biUnion.mpr ⟨e.1, he, Finset.mem_image.mpr ⟨e.2, Finset.mem_univ _, rfl⟩⟩
    calc _ ≤ (S.biUnion fun x => Finset.univ.image fun d : Fin 3 => (x, d)).card :=
            Finset.card_le_card hmap
      _ ≤ ∑ _x ∈ S, (Finset.univ.image fun d : Fin 3 => (_x, d)).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ S, 3 := Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by simp)
      _ = 3 * S.card := by simp [mul_comm]
  have h2 : (Finset.univ.filter fun e : E l => FSM.tip e ∈ S).card ≤ 3 * S.card := by
    let back : X l × Fin 3 → E l := fun p => (fun i => p.1 i - if i = p.2 then 1 else 0, p.2)
    have hmap : (Finset.univ.filter fun e : E l => FSM.tip e ∈ S) ⊆
        S.biUnion fun x => Finset.univ.image fun d : Fin 3 => back (x, d) := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      refine Finset.mem_biUnion.mpr ⟨FSM.tip e, he, Finset.mem_image.mpr ⟨e.2, Finset.mem_univ _, ?_⟩⟩
      ext i
      · simp [back, FSM.tip]
      · rfl
    calc _ ≤ (S.biUnion fun x => Finset.univ.image fun d : Fin 3 => back (x, d)).card :=
            Finset.card_le_card hmap
      _ ≤ ∑ _x ∈ S, (Finset.univ.image fun d : Fin 3 => back (_x, d)).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ S, 3 := Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by simp)
      _ = 3 * S.card := by simp [mul_comm]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

private lemma unit_T_eq' {l : ℕ} : FSM.T (1 : Equiv.Perm (X l)) = 1 := by
  ext u v; simp [FSM.T, Matrix.one_apply, eq_comm]

private lemma toCMat_spinH_eq (l : ℕ) (β : ℝ) :
    toCMat (spinH l β) = ∑ i : E l, ((β / 2 : ℝ) : ℂ) • toCMat (FSM.T (tau l i)) := by
  simp only [spinH, toCMat, map_smul, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  ext u v; simp [Matrix.map_apply]

private lemma opNorm_one_le {α : Type} [Fintype α] [DecidableEq α] :
    ‖(1 : CMat α)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  have heq : (Matrix.toEuclideanLin (1 : CMat α)) v = v := by
    ext i
    change ((1 : CMat α) *ᵥ v.ofLp) i = v.ofLp i
    simp
  change ‖(Matrix.toEuclideanLin (1 : CMat α)) v‖ ≤ ‖v‖
  rw [heq]

private lemma spinH_symm (l : ℕ) (β : ℝ) : (spinH l β)ᵀ = spinH l β := by
  rw [spinH, transpose_smul, transpose_sum]
  congr 1
  refine sum_congr rfl fun i _ => FSM.T_transpose ?_
  rw [tau, FSM.tau, Equiv.swap_mul_self]

private lemma normWS_nonneg (w : WordSum) : 0 ≤ normWS w := by
  induction w with
  | nil => simp [normWS]
  | cons q qs ih =>
    simp only [normWS, List.map_cons, List.sum_cons]
    exact add_nonneg (norm_nonneg _) ih

private lemma geom_tail_sum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    HasSum (fun k : ℕ => r ^ (K + k)) (r ^ K / (1 - r)) := by
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (r ^ K)
  refine h.congr_fun fun k => ?_
  rw [pow_add]

private lemma norm_adH_iter_le (l : ℕ) (β : ℝ) (hb : 0 < β) (p : Word) :
    let H := toCMat (spinH l β)
    let ad : CMat (X l → Bool) → CMat (X l → Bool) := fun A => H * A - A * H
    ∀ k : ℕ, ‖ad^[k] (wordOp l p)‖ ≤
      (6 * β) ^ k * ∏ j ∈ Finset.range k, ((wordVerts p).card + j : ℝ) := by
  intro H ad k
  -- Every term in ad^[k] is a finite sum of c * toCMat (FSM.T σ) with σ supported on ≤ |wordVerts p| + k vertices!
  have aux (n : ℕ) : ∀ (S : Finset (X l)) (σ : Equiv.Perm (X l)),
      (∀ x, x ∉ S → σ x = x) →
      ∃ L : List (ℂ × Equiv.Perm (X l)),
        ad^[n] (toCMat (FSM.T σ)) = (L.map fun q => q.1 • toCMat (FSM.T q.2)).sum ∧
        (L.map fun q => ‖q.1‖).sum ≤ (6 * β) ^ n * ∏ j ∈ Finset.range n, ((S.card + j : ℕ) : ℝ) := by
    induction n with
    | zero =>
      intro S σ _
      exact ⟨[(1, σ)], by simp, by simp⟩
    | succ n ih =>
      intro S σ hσ
      have hstep : ∃ M : List (ℂ × Equiv.Perm (X l) × Finset (X l)),
          ad (toCMat (FSM.T σ)) = (M.map fun q => q.1 • toCMat (FSM.T q.2.1)).sum ∧
          (∀ q ∈ M, q.2.2.card ≤ S.card + 1 ∧ ∀ x, x ∉ q.2.2 → q.2.1 x = x) ∧
          (M.map fun q => ‖q.1‖).sum ≤ 6 * β * (S.card : ℝ) := by
        let E₀ : Finset (E l) := touchV S
        have hE_card : E₀.card ≤ 6 * S.card := touchV_le S
        let M := E₀.toList.flatMap fun e =>
          [(((β / 2 : ℝ) : ℂ), tau l e * σ, S ∪ {e.1, FSM.tip e}),
           (-(((β / 2 : ℝ) : ℂ)), σ * tau l e, S ∪ {e.1, FSM.tip e})]
        refine ⟨M, ?_, ?_, ?_⟩
        · have hH : H = ∑ i : E l, ((β / 2 : ℝ) : ℂ) • toCMat (FSM.T (tau l i)) :=
            toCMat_spinH_eq l β
          dsimp [ad]
          rw [hH, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          have hzero : ∑ i : E l, (((β / 2 : ℝ) : ℂ) • toCMat (FSM.T (tau l i)) * toCMat (FSM.T σ) -
              toCMat (FSM.T σ) * (((β / 2 : ℝ) : ℂ) • toCMat (FSM.T (tau l i)))) =
            ∑ e ∈ E₀, (((β / 2 : ℝ) : ℂ) • toCMat (FSM.T (tau l e * σ)) -
              ((β / 2 : ℝ) : ℂ) • toCMat (FSM.T (σ * tau l e))) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) ?_ |>.trans ?_
            · intro i _ hi
              have hdisj : i.1 ∉ S ∧ FSM.tip i ∉ S := by
                have := (touchV_iff S).not.mp hi
                simpa [not_or] using this
              have hcomm : Commute (tau l i) σ := by
                ext x
                simp only [Equiv.Perm.mul_apply, tau, FSM.tau]
                by_cases h1 : x = i.1
                · subst h1
                  rw [Equiv.swap_apply_left, hσ i.1 hdisj.1, hσ (FSM.tip i) hdisj.2,
                    Equiv.swap_apply_left]
                by_cases h2 : x = FSM.tip i
                · subst h2
                  rw [Equiv.swap_apply_right, hσ (FSM.tip i) hdisj.2, hσ i.1 hdisj.1,
                    Equiv.swap_apply_right]
                rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
                have hn1 : σ x ≠ i.1 := fun he => h1 (σ.injective (he.trans (hσ i.1 hdisj.1).symm))
                have hn2 : σ x ≠ FSM.tip i := fun he => h2 (σ.injective (he.trans (hσ (FSM.tip i) hdisj.2).symm))
                rw [Equiv.swap_apply_of_ne_of_ne hn1 hn2]
              rw [hcomm.eq, sub_self]
            · refine Finset.sum_congr rfl fun e _ => ?_
              rw [Matrix.smul_mul, Matrix.mul_smul]; unfold toCMat
              rw [← map_mul, ← map_mul, ← FSM.T_mul, ← FSM.T_mul]
          rw [hzero]
          have hfm (L : List (E l)) :
              ((L.flatMap fun e =>
                [(((β / 2 : ℝ) : ℂ), tau l e * σ, S ∪ {e.1, FSM.tip e}),
                 (-(((β / 2 : ℝ) : ℂ)), σ * tau l e, S ∪ {e.1, FSM.tip e})]).map
                fun q => q.1 • toCMat (FSM.T q.2.1)).sum =
              (L.map fun e => ((β / 2 : ℝ) : ℂ) • toCMat (FSM.T (tau l e * σ)) -
                ((β / 2 : ℝ) : ℂ) • toCMat (FSM.T (σ * tau l e))).sum := by
            induction L with
            | nil => simp
            | cons e es ihL =>
              simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
                List.sum_cons, List.map_nil, List.sum_nil, add_zero, neg_smul,
                ← sub_eq_add_neg] at ihL ⊢
              rw [ihL]
          rw [hfm]; exact (Finset.sum_map_toList E₀ _).symm
        · intro q hq
          simp only [M, List.mem_flatMap, Finset.mem_toList, List.mem_cons,
            List.not_mem_nil, or_false] at hq
          obtain ⟨e, he, rfl | rfl⟩ := hq
          · refine ⟨?_, ?_⟩
            · have hmem := (touchV_iff S).mp he
              rcases hmem with h1 | h2
              · have heq : S ∪ {e.1, FSM.tip e} = insert (FSM.tip e) S := by
                  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun h => by rcases h with h | rfl | rfl; exact Or.inr h; exact Or.inr h1; exact Or.inl rfl,
                    fun h => by rcases h with rfl | h; exact Or.inr (Or.inr rfl); exact Or.inl h⟩
                rw [heq]; exact Finset.card_insert_le _ _
              · have heq : S ∪ {e.1, FSM.tip e} = insert e.1 S := by
                  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun h => by rcases h with h | rfl | rfl; exact Or.inr h; exact Or.inl rfl; exact Or.inr h2,
                    fun h => by rcases h with rfl | h; exact Or.inr (Or.inl rfl); exact Or.inl h⟩
                rw [heq]; exact Finset.card_insert_le _ _
            · intro x hx
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
              simp [Equiv.Perm.mul_apply, hσ x hx.1, tau, FSM.tau,
                Equiv.swap_apply_of_ne_of_ne hx.2.1 hx.2.2]
          · refine ⟨?_, ?_⟩
            · have hmem := (touchV_iff S).mp he
              rcases hmem with h1 | h2
              · have heq : S ∪ {e.1, FSM.tip e} = insert (FSM.tip e) S := by
                  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun h => by rcases h with h | rfl | rfl; exact Or.inr h; exact Or.inr h1; exact Or.inl rfl,
                    fun h => by rcases h with rfl | h; exact Or.inr (Or.inr rfl); exact Or.inl h⟩
                rw [heq]; exact Finset.card_insert_le _ _
              · have heq : S ∪ {e.1, FSM.tip e} = insert e.1 S := by
                  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun h => by rcases h with h | rfl | rfl; exact Or.inr h; exact Or.inl rfl; exact Or.inr h2,
                    fun h => by rcases h with rfl | h; exact Or.inr (Or.inl rfl); exact Or.inl h⟩
                rw [heq]; exact Finset.card_insert_le _ _
            · intro x hx
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
              simp [Equiv.Perm.mul_apply, tau, FSM.tau,
                Equiv.swap_apply_of_ne_of_ne hx.2.1 hx.2.2, hσ x hx.1]
        · have auxM (L : List (E l)) :
              ((L.flatMap fun e =>
                [(((β / 2 : ℝ) : ℂ), tau l e * σ, S ∪ {e.1, FSM.tip e}),
                 (-(((β / 2 : ℝ) : ℂ)), σ * tau l e, S ∪ {e.1, FSM.tip e})]).map
                fun q => ‖q.1‖).sum = (L.length : ℝ) * β := by
            induction L with
            | nil => simp
            | cons e es ihL =>
              simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
                List.sum_cons, List.map_nil, List.sum_nil, add_zero, norm_neg,
                Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hb),
                List.length_cons, Nat.cast_add, Nat.cast_one] at ihL ⊢
              rw [ihL]; ring
          rw [show M = E₀.toList.flatMap _ from rfl, auxM, Finset.length_toList]
          calc (E₀.card : ℝ) * β ≤ (6 * (S.card : ℝ)) * β :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hE_card) hb.le
            _ = 6 * β * (S.card : ℝ) := by ring
      obtain ⟨M, hMeq, hMsup, hMnorm⟩ := hstep
      rw [Function.iterate_succ_apply, hMeq]
      have hlin (L : List (ℂ × Equiv.Perm (X l) × Finset (X l)))
          (hL : ∀ q ∈ L, q.2.2.card ≤ S.card + 1 ∧ ∀ x, x ∉ q.2.2 → q.2.1 x = x) :
          ∃ out : List (ℂ × Equiv.Perm (X l)),
            ad^[n] (L.map fun q => q.1 • toCMat (FSM.T q.2.1)).sum =
              (out.map fun r => r.1 • toCMat (FSM.T r.2)).sum ∧
            (out.map fun r => ‖r.1‖).sum ≤
              (L.map fun q => ‖q.1‖).sum *
                ((6 * β) ^ n * ∏ j ∈ Finset.range n, ((S.card + 1 + j : ℕ) : ℝ)) := by
        induction L with
        | nil =>
          have h0 : ad^[n] 0 = 0 := by
            clear hL ih
            induction n with
            | zero => rfl
            | succ n ihn => rw [Function.iterate_succ_apply, show ad 0 = 0 by simp [ad], ihn]
          exact ⟨[], by simpa using h0, by simp⟩
        | cons q qs ihL =>
          obtain ⟨hqc, hqf⟩ := hL q (List.mem_cons_self ..)
          obtain ⟨o1, ho1, hn1⟩ := ih q.2.2 q.2.1 hqf
          obtain ⟨o2, ho2, hn2⟩ := ihL (fun r hr => hL r (List.mem_cons_of_mem _ hr))
          have had_add (A B : CMat (X l → Bool)) : ad^[n] (A + B) = ad^[n] A + ad^[n] B := by
            clear ih ihL ho1 hn1 ho2 hn2
            induction n generalizing A B with
            | zero => rfl
            | succ n ihn =>
              rw [Function.iterate_succ_apply, show ad (A + B) = ad A + ad B by
                simp [ad, mul_add, add_mul]; abel, ihn, Function.iterate_succ_apply,
                Function.iterate_succ_apply]
          have had_smul (c : ℂ) (A : CMat (X l → Bool)) : ad^[n] (c • A) = c • ad^[n] A := by
            clear ih ihL ho1 hn1 ho2 hn2 had_add
            induction n generalizing A with
            | zero => rfl
            | succ n ihn =>
              rw [Function.iterate_succ_apply, show ad (c • A) = c • ad A by
                simp [ad, smul_sub], ihn, Function.iterate_succ_apply]
          refine ⟨o1.map (fun r => (q.1 * r.1, r.2)) ++ o2, ?_, ?_⟩
          · simp only [List.map_cons, List.sum_cons, had_add, had_smul, ho1, ho2,
              List.map_append, List.sum_append]
            congr 1
            clear ho1 hn1 ho2 hn2 ihL
            induction o1 with
            | nil => simp
            | cons r rs ihr =>
              simp only [List.map_cons, List.sum_cons, smul_add, mul_smul] at ihr ⊢
              rw [ihr]
          · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, add_mul]
            refine add_le_add ?_ hn2
            have hs1 : ((o1.map (fun r => (q.1 * r.1, r.2))).map fun r => ‖r.1‖).sum =
                ‖q.1‖ * (o1.map fun r => ‖r.1‖).sum := by
              clear ho1 hn1 ho2 hn2 ihL
              induction o1 with
              | nil => simp
              | cons r rs ihr =>
                simp only [List.map_cons, List.sum_cons, norm_mul, mul_add] at ihr ⊢
                rw [ihr]
            rw [hs1]
            have hprod_le : (∏ j ∈ Finset.range n, ((q.2.2.card + j : ℕ) : ℝ)) ≤
                ∏ j ∈ Finset.range n, ((S.card + 1 + j : ℕ) : ℝ) := by
              gcongr with j _
            exact mul_le_mul_of_nonneg_left
              (hn1.trans (mul_le_mul_of_nonneg_left hprod_le (by positivity))) (norm_nonneg _)
      obtain ⟨out, hout, hno⟩ := hlin M hMsup
      refine ⟨out, hout, ?_⟩
      refine hno.trans ((mul_le_mul_of_nonneg_right hMnorm (by positivity)).trans_eq ?_)
      rw [Finset.prod_range_succ', pow_succ']
      push_cast
      have hpeq : (∏ j ∈ Finset.range n, ((S.card : ℝ) + 1 + (j : ℝ))) =
          ∏ j ∈ Finset.range n, ((S.card : ℝ) + ((j : ℝ) + 1)) :=
        Finset.prod_congr rfl fun j _ => by ring
      rw [hpeq]; ring
  have hfix : ∀ x, x ∉ (wordVerts p).image (md l) → CD.perm l p x = x := by
    intro x hx
    unfold CD.perm
    suffices ∀ L : List (Z × Z),
        (∀ e ∈ L, md l e.1 ∈ (wordVerts p).image (md l) ∧ md l e.2 ∈ (wordVerts p).image (md l)) →
        (L.map fun z => Equiv.swap (md l z.1) (md l z.2)).prod x = x by
      refine this p fun e he => ⟨?_, ?_⟩
      · exact Finset.mem_image_of_mem _ (by
          simp only [wordVerts, Finset.mem_biUnion, List.mem_toFinset]; exact ⟨e, he, by simp⟩)
      · exact Finset.mem_image_of_mem _ (by
          simp only [wordVerts, Finset.mem_biUnion, List.mem_toFinset]; exact ⟨e, he, by simp⟩)
    intro L hL
    induction L with
    | nil => rfl
    | cons e es ihL =>
      simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
      rw [ihL (fun e' he' => hL e' (List.mem_cons_of_mem _ he'))]
      obtain ⟨h1, h2⟩ := hL e (List.mem_cons_self ..)
      exact Equiv.swap_apply_of_ne_of_ne (fun he => hx (he ▸ h1)) (fun he => hx (he ▸ h2))
  obtain ⟨L, hL, hn⟩ := aux k ((wordVerts p).image (md l)) (CD.perm l p) hfix
  rw [wordOp, hL]
  have hnorm_sum (out : List (ℂ × Equiv.Perm (X l))) :
      ‖(out.map fun q => q.1 • toCMat (FSM.T q.2)).sum‖ ≤ (out.map fun q => ‖q.1‖).sum := by
    induction out with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons]
      refine (norm_add_le _ _).trans (add_le_add ?_ ih)
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_perm_mat l _)
  refine (hnorm_sum L).trans (hn.trans ?_)
  have hc : ((wordVerts p).image (md l)).card ≤ (wordVerts p).card := Finset.card_image_le
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  gcongr with j _
  have : (((wordVerts p).image (md l)).card : ℝ) ≤ ((wordVerts p).card : ℝ) := by exact_mod_cast hc
  push_cast; linarith

private lemma norm_dyson_iter_le (l : ℕ) (β : ℝ) (hb : 0 < β) (B : Finset (Z × Z)) :
    let H := toCMat (spinH l β)
    let HB : CMat (X l → Bool) := ∑ e ∈ B, ((β / 2 : ℝ) : ℂ) • wordOp l [e]
    let R : ℕ → CMat (X l → Bool) := Nat.rec 1 (fun _ X => (X * H - H * X) - X * HB)
    let s₀ : ℕ := (B.biUnion fun e => {e.1, e.2}).card + B.card
    ∀ k : ℕ, ‖R k‖ ≤ (12 * β) ^ k * ∏ j ∈ Finset.range k, ((s₀ + 1 + j : ℕ) : ℝ) := by
  intro H HB R s₀ k
  have aux (n : ℕ) : ∃ (L : List (ℂ × Equiv.Perm (X l) × Finset (X l))),
      R n = (L.map fun q => q.1 • toCMat (FSM.T q.2.1)).sum ∧
      (∀ q ∈ L, q.2.2.card ≤ s₀ + 2 * n ∧ ∀ x, x ∉ q.2.2 → q.2.1 x = x) ∧
      (L.map fun q => ‖q.1‖).sum ≤ (12 * β) ^ n * ∏ j ∈ Finset.range n, ((s₀ + 1 + j : ℕ) : ℝ) := by
    induction n with
    | zero =>
      refine ⟨[(1, 1, ∅)], ?_, by simp, by simp⟩
      simp only [R, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        one_smul, unit_T_eq']
      exact (map_one ((Algebra.ofId ℝ ℂ).mapMatrix)).symm
    | succ n ih =>
      obtain ⟨L, hL, hsup, hn⟩ := ih
      have hsub_item (q : ℂ × Equiv.Perm (X l) × Finset (X l))
          (hq : q.2.2.card ≤ s₀ + 2 * n ∧ ∀ x, x ∉ q.2.2 → q.2.1 x = x) :
          ∃ out : List (ℂ × Equiv.Perm (X l) × Finset (X l)),
            (toCMat (FSM.T q.2.1) * H - H * toCMat (FSM.T q.2.1)) - toCMat (FSM.T q.2.1) * HB =
              (out.map fun r => r.1 • toCMat (FSM.T r.2.1)).sum ∧
            (∀ r ∈ out, r.2.2.card ≤ s₀ + 2 * (n + 1) ∧ ∀ x, x ∉ r.2.2 → r.2.1 x = x) ∧
            (out.map fun r => ‖r.1‖).sum ≤ 12 * β * ((s₀ + 1 + n : ℕ) : ℝ) := by
        let E₀ : Finset (E l) := touchV q.2.2
        let M1 := E₀.toList.flatMap fun e =>
          [(((β / 2 : ℝ) : ℂ), q.2.1 * tau l e, q.2.2 ∪ {e.1, FSM.tip e}),
           (-(((β / 2 : ℝ) : ℂ)), tau l e * q.2.1, q.2.2 ∪ {e.1, FSM.tip e})]
        let M2 := B.toList.map fun e =>
          (-(((β / 2 : ℝ) : ℂ)), q.2.1 * CD.perm l [e], q.2.2 ∪ {md l e.1, md l e.2})
        refine ⟨M1 ++ M2, ?_, ?_, ?_⟩
        · rw [List.map_append, List.sum_append, sub_eq_add_neg]
          congr 1
          · have hH : H = ∑ i : E l, ((β / 2 : ℝ) : ℂ) • toCMat (FSM.T (tau l i)) :=
              toCMat_spinH_eq l β
            rw [hH, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
            have hz : ∑ i : E l, (toCMat (FSM.T q.2.1) * (((β / 2 : ℝ) : ℂ) • toCMat (FSM.T (tau l i))) -
                ((β / 2 : ℝ) : ℂ) • toCMat (FSM.T (tau l i)) * toCMat (FSM.T q.2.1)) =
              ∑ e ∈ E₀, (((β / 2 : ℝ) : ℂ) • toCMat (FSM.T (q.2.1 * tau l e)) -
                ((β / 2 : ℝ) : ℂ) • toCMat (FSM.T (tau l e * q.2.1))) := by
              symm
              refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).trans
                (Finset.sum_congr rfl fun e _ => by
                  rw [Matrix.mul_smul, Matrix.smul_mul]; unfold toCMat
                  rw [← map_mul, ← map_mul, ← FSM.T_mul, ← FSM.T_mul])
              have hdisj : i.1 ∉ q.2.2 ∧ FSM.tip i ∉ q.2.2 := by
                simpa [not_or] using (touchV_iff q.2.2).not.mp hi
              have hcomm : Commute q.2.1 (tau l i) := by
                ext x
                simp only [Equiv.Perm.mul_apply, tau, FSM.tau]
                by_cases h1 : x = i.1
                · subst h1; rw [Equiv.swap_apply_left, hq.2 _ hdisj.1, hq.2 _ hdisj.2,
                    Equiv.swap_apply_left]
                by_cases h2 : x = FSM.tip i
                · subst h2; rw [Equiv.swap_apply_right, hq.2 _ hdisj.2, hq.2 _ hdisj.1,
                    Equiv.swap_apply_right]
                rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
                have hn1 : q.2.1 x ≠ i.1 := fun he => h1 (q.2.1.injective (he.trans (hq.2 _ hdisj.1).symm))
                have hn2 : q.2.1 x ≠ FSM.tip i := fun he => h2 (q.2.1.injective (he.trans (hq.2 _ hdisj.2).symm))
                rw [Equiv.swap_apply_of_ne_of_ne hn1 hn2]
              rw [hcomm.eq, sub_self]
            rw [hz]
            have hfm (T : List (E l)) :
                ((T.flatMap fun e =>
                  [(((β / 2 : ℝ) : ℂ), q.2.1 * tau l e, q.2.2 ∪ {e.1, FSM.tip e}),
                   (-(((β / 2 : ℝ) : ℂ)), tau l e * q.2.1, q.2.2 ∪ {e.1, FSM.tip e})]).map
                  fun r => r.1 • toCMat (FSM.T r.2.1)).sum =
                (T.map fun e => ((β / 2 : ℝ) : ℂ) • toCMat (FSM.T (q.2.1 * tau l e)) -
                  ((β / 2 : ℝ) : ℂ) • toCMat (FSM.T (tau l e * q.2.1))).sum := by
              induction T with
              | nil => simp
              | cons e es ihT =>
                simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
                  List.sum_cons, List.map_nil, List.sum_nil, add_zero, neg_smul,
                  ← sub_eq_add_neg] at ihT ⊢
                rw [ihT]
            rw [hfm]
            exact (Finset.sum_map_toList E₀ fun e =>
              ((β / 2 : ℝ) : ℂ) • toCMat (FSM.T (q.2.1 * tau l e)) -
                ((β / 2 : ℝ) : ℂ) • toCMat (FSM.T (tau l e * q.2.1))).symm
          · simp only [HB, Finset.mul_sum, ← Finset.sum_neg_distrib]
            have hfm (T : List (Z × Z)) :
                ((T.map fun e =>
                  (-(((β / 2 : ℝ) : ℂ)), q.2.1 * CD.perm l [e], q.2.2 ∪ {md l e.1, md l e.2})).map
                  fun r => r.1 • toCMat (FSM.T r.2.1)).sum =
                (T.map fun e => -(toCMat (FSM.T q.2.1) * (((β / 2 : ℝ) : ℂ) • wordOp l [e]))).sum := by
              induction T with
              | nil => simp
              | cons e es ihT =>
                simp only [List.map_cons, List.sum_cons, ihT]
                congr 1
                rw [Matrix.mul_smul, wordOp]; unfold toCMat
                rw [← map_mul, ← FSM.T_mul, neg_smul]
            rw [hfm]
            exact (Finset.sum_map_toList B fun e =>
              -(toCMat (FSM.T q.2.1) * (((β / 2 : ℝ) : ℂ) • wordOp l [e]))).symm
        · intro r hr
          rcases List.mem_append.mp hr with h1 | h2
          · simp only [M1, List.mem_flatMap, Finset.mem_toList, List.mem_cons,
              List.not_mem_nil, or_false] at h1
            obtain ⟨e, he, rfl | rfl⟩ := h1
            · refine ⟨?_, ?_⟩
              · have hle : (q.2.2 ∪ {e.1, FSM.tip e}).card ≤ q.2.2.card + 2 :=
                  (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)
                dsimp only; omega
              · intro x hx
                simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
                simp [Equiv.Perm.mul_apply, tau, FSM.tau, Equiv.swap_apply_of_ne_of_ne hx.2.1 hx.2.2, hq.2 x hx.1]
            · refine ⟨?_, ?_⟩
              · have hle : (q.2.2 ∪ {e.1, FSM.tip e}).card ≤ q.2.2.card + 2 :=
                  (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)
                dsimp only; omega
              · intro x hx
                simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
                simp [Equiv.Perm.mul_apply, hq.2 x hx.1, tau, FSM.tau, Equiv.swap_apply_of_ne_of_ne hx.2.1 hx.2.2]
          · simp only [M2, List.mem_map, Finset.mem_toList] at h2
            obtain ⟨e, _, rfl⟩ := h2
            refine ⟨?_, ?_⟩
            · have hle : (q.2.2 ∪ {md l e.1, md l e.2}).card ≤ q.2.2.card + 2 :=
                (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)
              dsimp only; omega
            · intro x hx
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
              simp [Equiv.Perm.mul_apply, CD.perm, Equiv.swap_apply_of_ne_of_ne hx.2.1 hx.2.2, hq.2 x hx.1]
        · rw [List.map_append, List.sum_append]
          have h1 : (M1.map fun r => ‖r.1‖).sum = (E₀.card : ℝ) * β := by
            have aux1 (T : List (E l)) :
                ((T.flatMap fun e =>
                  [(((β / 2 : ℝ) : ℂ), q.2.1 * tau l e, q.2.2 ∪ {e.1, FSM.tip e}),
                   (-(((β / 2 : ℝ) : ℂ)), tau l e * q.2.1, q.2.2 ∪ {e.1, FSM.tip e})]).map
                  fun r => ‖r.1‖).sum = (T.length : ℝ) * β := by
              induction T with
              | nil => simp
              | cons e es ihT =>
                simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
                  List.sum_cons, List.map_nil, List.sum_nil, add_zero, norm_neg,
                  Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hb),
                  List.length_cons, Nat.cast_add, Nat.cast_one] at ihT ⊢
                rw [ihT]; ring
            rw [show M1 = E₀.toList.flatMap _ from rfl, aux1, Finset.length_toList]
          have h2 : (M2.map fun r => ‖r.1‖).sum = (B.card : ℝ) * (β / 2) := by
            have aux2 (T : List (Z × Z)) :
                ((T.map fun e =>
                  (-(((β / 2 : ℝ) : ℂ)), q.2.1 * CD.perm l [e], q.2.2 ∪ {md l e.1, md l e.2})).map
                  fun r => ‖r.1‖).sum = (T.length : ℝ) * (β / 2) := by
              induction T with
              | nil => simp
              | cons e es ihT =>
                simp only [List.map_cons, List.sum_cons, norm_neg, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_pos (half_pos hb),
                  List.length_cons, Nat.cast_add, Nat.cast_one] at ihT ⊢
                rw [ihT]; ring
            rw [show M2 = B.toList.map _ from rfl, aux2, Finset.length_toList]
          rw [h1, h2]
          have hE_le : (E₀.card : ℝ) ≤ 6 * ((s₀ + 2 * n : ℕ) : ℝ) := by
            exact_mod_cast (touchV_le q.2.2).trans (Nat.mul_le_mul_left 6 hq.1)
          have hB_le : (B.card : ℝ) ≤ (s₀ : ℝ) := by
            dsimp [s₀]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ((B.biUnion fun e => {e.1, e.2}).card)]
          push_cast at hE_le ⊢
          nlinarith [hb, hE_le, hB_le, Nat.cast_nonneg (α := ℝ) n]
      have hcomb (T : List (ℂ × Equiv.Perm (X l) × Finset (X l)))
          (hT : ∀ q ∈ T, q.2.2.card ≤ s₀ + 2 * n ∧ ∀ x, x ∉ q.2.2 → q.2.1 x = x) :
          ∃ out : List (ℂ × Equiv.Perm (X l) × Finset (X l)),
            ((T.map fun q => q.1 • toCMat (FSM.T q.2.1)).sum * H -
              H * (T.map fun q => q.1 • toCMat (FSM.T q.2.1)).sum) -
              (T.map fun q => q.1 • toCMat (FSM.T q.2.1)).sum * HB =
              (out.map fun r => r.1 • toCMat (FSM.T r.2.1)).sum ∧
            (∀ r ∈ out, r.2.2.card ≤ s₀ + 2 * (n + 1) ∧ ∀ x, x ∉ r.2.2 → r.2.1 x = x) ∧
            (out.map fun r => ‖r.1‖).sum ≤
              (T.map fun q => ‖q.1‖).sum * (12 * β * ((s₀ + 1 + n : ℕ) : ℝ)) := by
        induction T with
        | nil => exact ⟨[], by simp, by simp, by simp⟩
        | cons q qs ihT =>
          obtain ⟨o1, ho1, hs1, hn1⟩ := hsub_item q (hT q (List.mem_cons_self ..))
          obtain ⟨o2, ho2, hs2, hn2⟩ := ihT (fun r hr => hT r (List.mem_cons_of_mem _ hr))
          refine ⟨o1.map (fun r => (q.1 * r.1, r.2)) ++ o2, ?_, ?_, ?_⟩
          · simp only [List.map_cons, List.sum_cons, add_mul, mul_add, List.map_append,
              List.sum_append]
            have h1 : (o1.map (fun r => (q.1 * r.1, r.2)) |>.map fun r => r.1 • toCMat (FSM.T r.2.1)).sum =
                q.1 • ((toCMat (FSM.T q.2.1) * H - H * toCMat (FSM.T q.2.1)) - toCMat (FSM.T q.2.1) * HB) := by
              rw [ho1]
              clear ho1 hs1 hn1 ho2 hs2 hn2 ihT
              induction o1 with
              | nil => simp
              | cons r rs ihr =>
                simp only [List.map_cons, List.sum_cons, smul_add, mul_smul] at ihr ⊢
                rw [ihr]
            rw [h1, ← ho2, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_sub]
            ext u v
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
              Matrix.smul_mul]
            ring
          · intro r hr
            rcases List.mem_append.mp hr with h1 | h2
            · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1; exact hs1 a ha
            · exact hs2 r h2
          · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, add_mul]
            refine add_le_add ?_ hn2
            have he : ((o1.map (fun r => (q.1 * r.1, r.2))).map fun r => ‖r.1‖).sum =
                ‖q.1‖ * (o1.map fun r => ‖r.1‖).sum := by
              clear ho1 hs1 hn1 ho2 hs2 hn2 ihT
              induction o1 with
              | nil => simp
              | cons r rs ihr =>
                simp only [List.map_cons, List.sum_cons, norm_mul, mul_add] at ihr ⊢
                rw [ihr]
            rw [he]
            exact mul_le_mul_of_nonneg_left hn1 (norm_nonneg _)
      obtain ⟨out, ho, hs, hno⟩ := hcomb L hsup
      refine ⟨out, ?_, hs, ?_⟩
      · simpa only [R, hL] using ho
      · refine hno.trans ((mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq ?_)
        rw [Finset.prod_range_succ, pow_succ]; ring
  obtain ⟨L, hL, _, hn⟩ := aux k
  rw [hL]
  have hnorm_sum (out : List (ℂ × Equiv.Perm (X l) × Finset (X l))) :
      ‖(out.map fun q => q.1 • toCMat (FSM.T q.2.1)).sum‖ ≤ (out.map fun q => ‖q.1‖).sum := by
    induction out with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons]
      refine (norm_add_le _ _).trans (add_le_add ?_ ih)
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_perm_mat l _)
  exact (hnorm_sum L).trans hn

private lemma eval_list_word_limit (β : ℝ) (hb : 0 < β) (p : List Word) :
    ∃ a : ℂ, Tendsto (fun l =>
      trace (wordOp l p.flatten * exp (toCMat (spinH l β))) / trace (exp (toCMat (spinH l β))))
      atTop (𝓝 a) := by
  have hs := FTOD.CD.static_limit hb (Press.has_mag hb)
  obtain ⟨a, ha⟩ := hs p.flatten
  refine ⟨(a : ℂ), ?_⟩
  have hc := (Complex.continuous_ofReal.tendsto a).comp ha
  refine hc.congr fun l => ?_
  dsimp [Function.comp_apply, thermal, wordOp]
  rw [← toCMat_exp]
  rw [show toCMat (FSM.T (CD.perm l p.flatten)) * toCMat (exp (spinH l β)) =
      toCMat (FSM.T (CD.perm l p.flatten) * exp (spinH l β)) from (map_mul _ _ _).symm,
    part_trace, zero_smul, NormedSpace.exp_zero, mul_one]
  simp only [toCMat, trace, Matrix.diag_apply, Complex.ofReal_div, Complex.ofReal_sum]
  rfl

private lemma prod_list_norm_le {α : Type} [Fintype α] [DecidableEq α]
    (L : List (CMat α)) : ‖L.prod‖ ≤ (L.map fun A => ‖A‖).prod := by
  induction L with
  | nil => simp [opNorm_one_le]
  | cons A As ih =>
    simp only [List.prod_cons, List.map_cons]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

private lemma diff_prod_list_le {α : Type} [Fintype α] [DecidableEq α]
    (L M : List (CMat α)) (hLM : L.length = M.length)
    {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hL : ∀ A ∈ L, ‖A‖ ≤ B) (hM : ∀ A ∈ M, ‖A‖ ≤ B)
    (hdiff : ∀ i (hi : i < L.length), ‖L[i] - M[i]'(hLM ▸ hi)‖ ≤ δ) :
    ‖L.prod - M.prod‖ ≤ (L.length : ℝ) * B ^ L.length * δ := by
  induction L generalizing M with
  | nil =>
    cases M with
    | nil => simp
    | cons _ _ => simp at hLM
  | cons A As ih =>
    cases M with
    | nil => simp at hLM
    | cons C Cs =>
      have hlen : As.length = Cs.length := by simpa using hLM
      have h1 : A * As.prod - C * Cs.prod = (A - C) * As.prod + C * (As.prod - Cs.prod) := by
        rw [sub_mul, mul_sub]; abel
      simp only [List.prod_cons, h1]
      have hnAs : ‖As.prod‖ ≤ B ^ As.length := by
        refine (prod_list_norm_le As).trans ?_
        have aux (X : List (CMat α)) (hX : ∀ Q ∈ X, ‖Q‖ ≤ B) :
            (X.map fun Q => ‖Q‖).prod ≤ B ^ X.length := by
          induction X with
          | nil => simp
          | cons Q Qs ihQ =>
            simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
            exact mul_le_mul (hX Q (List.mem_cons_self ..))
              (ihQ fun R hR => hX R (List.mem_cons_of_mem _ hR))
              (List.prod_nonneg fun x hx => by
                obtain ⟨R, _, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _)
              (by linarith)
        exact aux As fun Q hQ => hL Q (List.mem_cons_of_mem _ hQ)
      have hnAC : ‖A - C‖ ≤ δ := by simpa using hdiff 0 (Nat.zero_lt_succ _)
      have hnC : ‖C‖ ≤ B := hM C (List.mem_cons_self ..)
      have hnRest := ih Cs hlen
        (fun Q hQ => hL Q (List.mem_cons_of_mem _ hQ))
        (fun Q hQ => hM Q (List.mem_cons_of_mem _ hQ))
        (fun i hi => by simpa using hdiff (i + 1) (Nat.succ_lt_succ hi))
      refine (norm_add_le _ _).trans ?_
      have ht1 : ‖(A - C) * As.prod‖ ≤ B ^ (As.length + 1) * δ := by
        refine (norm_mul_le _ _).trans ?_
        calc ‖A - C‖ * ‖As.prod‖ ≤ δ * B ^ As.length :=
              mul_le_mul hnAC hnAs (norm_nonneg _) hδ
          _ ≤ δ * B ^ (As.length + 1) := by
              rw [pow_succ]
              exact mul_le_mul_of_nonneg_left
                (le_mul_of_one_le_right (by positivity) hB) hδ
          _ = B ^ (As.length + 1) * δ := by ring
      have ht2 : ‖C * (As.prod - Cs.prod)‖ ≤ (As.length : ℝ) * B ^ (As.length + 1) * δ := by
        refine (norm_mul_le _ _).trans ?_
        calc ‖C‖ * ‖As.prod - Cs.prod‖
            ≤ B * ((As.length : ℝ) * B ^ As.length * δ) :=
              mul_le_mul hnC hnRest (norm_nonneg _) (by linarith)
          _ = (As.length : ℝ) * B ^ (As.length + 1) * δ := by rw [pow_succ']; ring
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

private lemma adW_tsum_approx_all (β : ℝ) (hb : 0 < β) (p : Word) {ε : ℝ} (hε : 0 < ε) :
    let δ : ℝ := 1 / (24 * β)
    ∃ K : ℕ, ∀ᶠ l : ℕ in atTop, ∀ (y : ℝ), |y| ≤ δ →
      let H := toCMat (spinH l β)
      ‖exp ((Complex.I * (y : ℂ)) • H) * wordOp l p * exp ((-(Complex.I * (y : ℂ))) • H) -
        ∑ k ∈ Finset.range K,
          ((Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ)) • evalWS l (adW β k [(1, p)])‖ ≤ ε := by
  intro δ
  let S := wordVerts p
  let C0 : ℝ := (2 : ℝ) ^ S.card
  have hlim : Tendsto (fun K : ℕ => C0 * 2 * ((1 : ℝ) / 2) ^ K) atTop (𝓝 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa using h0.const_mul (C0 * 2)
  obtain ⟨K, hK⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨K, ?_⟩
  filter_upwards [md_injOn_eventually (growVerts S (K + 1))] with l hinj y hy
  let H := toCMat (spinH l β)
  let ad : CMat (X l → Bool) → CMat (X l → Bool) := fun A => H * A - A * H
  have hhs := neg_adH_comm H (wordOp l p) (Complex.I * (y : ℂ))
  have hprefix : ∑ k ∈ Finset.range K,
      ((Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ)) • evalWS l (adW β k [(1, p)]) =
    ∑ k ∈ Finset.range K,
      ((Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ)) • ad^[k] (wordOp l p) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    congr 1
    have hsub : ∀ q ∈ ([(1, p)] : WordSum), wordVerts q.2 ⊆ S := by
      intro q hq; simp at hq; subst hq; exact Subset.rfl
    have he := evalWS_adW l β S [(1, p)] k hsub
      (hinj.mono (growVerts_le S (by have := Finset.mem_range.mp hk; omega)))
    simpa [evalWS] using he
  rw [hprefix]
  have htail_hs : HasSum (fun k : ℕ =>
      ((Complex.I * (y : ℂ)) ^ (K + k) / ((K + k).factorial : ℂ)) • ad^[K + k] (wordOp l p))
      (exp ((Complex.I * (y : ℂ)) • H) * wordOp l p * exp ((-(Complex.I * (y : ℂ))) • H) -
        ∑ k ∈ Finset.range K,
          ((Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ)) • ad^[k] (wordOp l p)) := by
    have := (hasSum_nat_add_iff' K).mpr hhs
    simpa only [add_comm K] using this
  have hterm (k : ℕ) :
      ‖((Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ)) • ad^[k] (wordOp l p)‖ ≤
        C0 * ((1 : ℝ) / 2) ^ k := by
    rw [norm_smul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    have h6y : 6 * β * |y| ≤ 1 / 4 := by
      calc 6 * β * |y| ≤ 6 * β * δ := mul_le_mul_of_nonneg_left hy (by positivity)
        _ = 1 / 4 := by dsimp [δ]; field_simp [hb.ne']; norm_num
    calc |y| ^ k / (k.factorial : ℝ) * ‖ad^[k] (wordOp l p)‖
        ≤ |y| ^ k / (k.factorial : ℝ) *
            ((6 * β) ^ k * ∏ j ∈ Finset.range k, ((S.card : ℝ) + (j : ℝ))) :=
          mul_le_mul_of_nonneg_left (norm_adH_iter_le l β hb p k) (by positivity)
      _ = (6 * β * |y|) ^ k *
            ((∏ j ∈ Finset.range k, ((S.card + j : ℕ) : ℝ)) / (k.factorial : ℝ)) := by
          rw [mul_pow]; push_cast; ring
      _ ≤ ((1 : ℝ) / 4) ^ k * (2 : ℝ) ^ (S.card + k) := by
          have hrf := rising_div_fact_le S.card k
          have hpeq : (∏ j ∈ Finset.range k, ((S.card + j : ℕ) : ℝ)) =
              ∏ j ∈ Finset.range k, ((S.card : ℝ) + (j : ℝ)) :=
            Finset.prod_congr rfl fun _ _ => by push_cast; rfl
          rw [hpeq]
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) h6y k) hrf (by positivity) (by positivity)
      _ = C0 * ((1 : ℝ) / 2) ^ k := by
          dsimp [C0]; rw [pow_add]
          calc ((1 : ℝ) / 4) ^ k * (2 ^ S.card * 2 ^ k)
              = 2 ^ S.card * (((1 : ℝ) / 4) * 2) ^ k := by rw [mul_pow]; ring
            _ = 2 ^ S.card * ((1 : ℝ) / 2) ^ k := by norm_num
  have hgeom : HasSum (fun k : ℕ => C0 * ((1 : ℝ) / 2) ^ (K + k))
      (C0 * 2 * ((1 : ℝ) / 2) ^ K) := by
    have h := (geom_tail_sum (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) K).mul_left C0
    convert h using 1; ring
  have hle_sum : ‖exp ((Complex.I * (y : ℂ)) • H) * wordOp l p * exp ((-(Complex.I * (y : ℂ))) • H) -
      ∑ k ∈ Finset.range K,
        ((Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ)) • ad^[k] (wordOp l p)‖ ≤
      C0 * 2 * ((1 : ℝ) / 2) ^ K := by
    rw [← htail_hs.tsum_eq]
    exact (norm_tsum_le_tsum_norm htail_hs.summable.norm).trans
      ((htail_hs.summable.norm.tsum_le_tsum (fun k => hterm (K + k)) hgeom.summable).trans_eq
        hgeom.tsum_eq)
  exact hle_sum.trans hK.le

private lemma dyson_tsum_approx (β : ℝ) (hb : 0 < β) (B : Finset (Z × Z)) {dt : ℝ}
    (hdt0 : 0 ≤ dt) (hdt1 : 48 * β * dt ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ l : ℕ in atTop,
      let H := toCMat (spinH l β)
      let HB : CMat (X l → Bool) := ∑ e ∈ B, ((β / 2 : ℝ) : ℂ) • wordOp l [e]
      ‖exp ((-(dt : ℂ)) • H) * exp ((dt : ℂ) • (H - HB)) -
        ∑ k ∈ Finset.range K,
          ((dt : ℂ) ^ k / (k.factorial : ℂ)) • evalWS l (dysonW β B k)‖ ≤ ε := by
  let BV := B.biUnion fun e => {e.1, e.2}
  let s₀ := BV.card + B.card + 1
  let C0 : ℝ := (2 : ℝ) ^ s₀
  have hlim : Tendsto (fun K : ℕ => C0 * 2 * ((1 : ℝ) / 2) ^ K) atTop (𝓝 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa using h0.const_mul (C0 * 2)
  obtain ⟨K, hK⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨K, ?_⟩
  filter_upwards [md_injOn_eventually (growVerts BV (K + 1))] with l hinj
  let H := toCMat (spinH l β)
  let HB : CMat (X l → Bool) := ∑ e ∈ B, ((β / 2 : ℝ) : ℂ) • wordOp l [e]
  let R : ℕ → CMat (X l → Bool) := Nat.rec 1 (fun _ X => (X * H - H * X) - X * HB)
  have hhs := dyson_hasSum H HB (dt : ℂ)
  have hprefix : ∑ k ∈ Finset.range K,
      ((dt : ℂ) ^ k / (k.factorial : ℂ)) • evalWS l (dysonW β B k) =
    ∑ k ∈ Finset.range K, ((dt : ℂ) ^ k / (k.factorial : ℂ)) • R k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    congr 1
    exact evalWS_dysonW l β B k (hinj.mono (growVerts_le BV (by have := Finset.mem_range.mp hk; omega)))
  rw [hprefix]
  have htail_hs : HasSum (fun k : ℕ => ((dt : ℂ) ^ (K + k) / ((K + k).factorial : ℂ)) • R (K + k))
      (exp ((-(dt : ℂ)) • H) * exp ((dt : ℂ) • (H - HB)) -
        ∑ k ∈ Finset.range K, ((dt : ℂ) ^ k / (k.factorial : ℂ)) • R k) := by
    have := (hasSum_nat_add_iff' K).mpr hhs
    simpa only [add_comm K] using this
  have hterm (k : ℕ) :
      ‖((dt : ℂ) ^ k / (k.factorial : ℂ)) • R k‖ ≤ C0 * ((1 : ℝ) / 2) ^ k := by
    rw [norm_smul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdt0,
      Complex.norm_natCast]
    have h12 : 12 * β * dt ≤ 1 / 4 := by linarith
    calc dt ^ k / (k.factorial : ℝ) * ‖R k‖
        ≤ dt ^ k / (k.factorial : ℝ) *
            ((12 * β) ^ k * ∏ j ∈ Finset.range k, ((BV.card + B.card + 1 + j : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (norm_dyson_iter_le l β hb B k) (by positivity)
      _ = (12 * β * dt) ^ k *
            ((∏ j ∈ Finset.range k, ((s₀ + j : ℕ) : ℝ)) / (k.factorial : ℝ)) := by
          rw [mul_pow]; dsimp [s₀]; push_cast; ring
      _ ≤ ((1 : ℝ) / 4) ^ k * (2 : ℝ) ^ (s₀ + k) := by
          have hrf := rising_div_fact_le s₀ k
          have hpeq : (∏ j ∈ Finset.range k, ((s₀ + j : ℕ) : ℝ)) =
              ∏ j ∈ Finset.range k, ((s₀ : ℝ) + (j : ℝ)) :=
            Finset.prod_congr rfl fun _ _ => by push_cast; rfl
          rw [hpeq]
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) h12 k) hrf (by positivity) (by positivity)
      _ = C0 * ((1 : ℝ) / 2) ^ k := by
          dsimp [C0]; rw [pow_add]
          calc ((1 : ℝ) / 4) ^ k * (2 ^ s₀ * 2 ^ k)
              = 2 ^ s₀ * (((1 : ℝ) / 4) * 2) ^ k := by rw [mul_pow]; ring
            _ = 2 ^ s₀ * ((1 : ℝ) / 2) ^ k := by norm_num
  have hgeom : HasSum (fun k : ℕ => C0 * ((1 : ℝ) / 2) ^ (K + k))
      (C0 * 2 * ((1 : ℝ) / 2) ^ K) := by
    have h := (geom_tail_sum (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) K).mul_left C0
    convert h using 1; ring
  have hle_sum : ‖exp ((-(dt : ℂ)) • H) * exp ((dt : ℂ) • (H - HB)) -
      ∑ k ∈ Finset.range K, ((dt : ℂ) ^ k / (k.factorial : ℂ)) • R k‖ ≤
      C0 * 2 * ((1 : ℝ) / 2) ^ K := by
    rw [← htail_hs.tsum_eq]
    exact (norm_tsum_le_tsum_norm htail_hs.summable.norm).trans
      ((htail_hs.summable.norm.tsum_le_tsum (fun k => hterm (K + k)) hgeom.summable).trans_eq
        hgeom.tsum_eq)
  exact hle_sum.trans hK.le

private lemma prod_sum_wordOp (l : ℕ) {ι : Type} :
    ∀ (n : ℕ) (S : Fin n → ι) (T : ι → List (ℂ × Word)),
      ((List.finRange n).map fun k =>
        ∑ i : Fin (T (S k)).length, ((T (S k))[i]).1 • wordOp l ((T (S k))[i]).2).prod =
        ∑ f : (k : Fin n) → Fin (T (S k)).length,
          (∏ k : Fin n, ((T (S k))[f k]).1) •
            wordOp l ((List.finRange n).map fun k => ((T (S k))[f k]).2).flatten
  | 0, _, _ => by
    simp only [List.finRange_zero, List.map_nil, List.prod_nil, List.flatten_nil, wordOp_nil]
    rw [Fintype.sum_unique]; simp
  | n + 1, S, T => by
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    have hih := prod_sum_wordOp l n (fun k => S k.succ) T
    change (∑ i : Fin (T (S 0)).length, ((T (S 0))[i]).1 • wordOp l ((T (S 0))[i]).2) *
        ((List.finRange n).map fun k =>
          ∑ i : Fin (T (S k.succ)).length, ((T (S k.succ))[i]).1 • wordOp l ((T (S k.succ))[i]).2).prod = _
    rw [hih, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    let e : ((k : Fin (n + 1)) → Fin (T (S k)).length) ≃
        Fin (T (S 0)).length × ((k : Fin n) → Fin (T (S k.succ)).length) :=
      { toFun := fun f => (f 0, fun k => f k.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => funext fun k => Fin.cases rfl (fun _ => rfl) k
        right_inv := fun ⟨_, _⟩ => rfl }
    conv_rhs => rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← wordOp_append]
    refine congrArg₂ (· • ·) ?_ ?_
    · rw [Fin.prod_univ_succ]; rfl
    · refine congrArg (wordOp l) ?_
      rw [List.map_cons, List.flatten_cons, List.map_map]
      rfl

private lemma real_time_multi_word_limit_one (β : ℝ) (hb : 0 < β) (D : ℕ)
    (p : Fin (D + 1) → Word) :
    let δ : ℝ := 1 / (24 * β * ((D + 1 : ℕ) : ℝ))
    ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      ∀ (t : Fin D → ℝ), (∀ j, |t j| ≤ δ) →
        let z : Fin (D + 1) → ℂ := fun j =>
          if h : j.val < D then Complex.I * (t ⟨j.val, h⟩ : ℂ)
          else 1 - ∑ i : Fin D, Complex.I * (t i : ℂ)
        ‖trace (cyclicProd (toCMat (spinH m β))
            ((List.finRange (D + 1)).map fun j => (wordOp m (p j), z j))) /
          trace (exp (toCMat (spinH m β))) -
          trace (cyclicProd (toCMat (spinH n β))
            ((List.finRange (D + 1)).map fun j => (wordOp n (p j), z j))) /
          trace (exp (toCMat (spinH n β)))‖ ≤ ε := by
  intro δ ε hε
  let cum (t : Fin D → ℝ) (j : Fin (D + 1)) : ℝ :=
    ∑ i ∈ Finset.univ.filter (fun i : Fin D => i.val < j.val), t i
  have hcum_bd (t : Fin D → ℝ) (ht : ∀ i, |t i| ≤ δ) (j : Fin (D + 1)) :
      |cum t j| ≤ 1 / (24 * β) := by
    calc |cum t j|
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin D => i.val < j.val), |t i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin D, δ :=
          (Finset.sum_le_sum fun i _ => ht i).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => by positivity)
      _ = (D : ℝ) * δ := by simp
      _ ≤ ((D + 1 : ℕ) : ℝ) * δ := mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)
      _ = 1 / (24 * β) := by dsimp [δ]; field_simp [hb.ne']
  have hcyc_eq (l : ℕ) (t : Fin D → ℝ) :
      let H := toCMat (spinH l β)
      let z : Fin (D + 1) → ℂ := fun j =>
        if h : j.val < D then Complex.I * (t ⟨j.val, h⟩ : ℂ)
        else 1 - ∑ i : Fin D, Complex.I * (t i : ℂ)
      cyclicProd H ((List.finRange (D + 1)).map fun j => (wordOp l (p j), z j)) =
        ((List.finRange (D + 1)).map fun j =>
          exp ((Complex.I * (cum t j : ℂ)) • H) * wordOp l (p j) *
            exp ((-(Complex.I * (cum t j : ℂ))) • H)).prod * exp H := by
    intro H z
    have aux (k : ℕ) (hk : k ≤ D) :
        ((List.finRange k).map fun i : Fin k =>
          wordOp l (p ⟨i.val, by omega⟩) * exp ((Complex.I * (t ⟨i.val, by omega⟩ : ℂ)) • H)).prod =
        ((List.finRange k).map fun i : Fin k =>
          exp ((Complex.I * (cum t ⟨i.val, by omega⟩ : ℂ)) • H) *
            wordOp l (p ⟨i.val, by omega⟩) *
            exp ((-(Complex.I * (cum t ⟨i.val, by omega⟩ : ℂ))) • H)).prod *
          exp ((Complex.I * (cum t ⟨k, by omega⟩ : ℂ)) • H) := by
      induction k with
      | zero => simp [cum]
      | succ k ihk =>
        rw [List.finRange_succ_last, List.map_append, List.prod_append, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          List.map_append, List.prod_append, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        simp only [List.map_map, Function.comp_def, Fin.val_castSucc, Fin.val_last]
        rw [ihk (by omega)]
        have hstep_cum : cum t ⟨k + 1, by omega⟩ = cum t ⟨k, by omega⟩ + t ⟨k, by omega⟩ := by
          dsimp [cum]
          have hfeq : Finset.univ.filter (fun i : Fin D => i.val < k + 1) =
              insert ⟨k, by omega⟩ (Finset.univ.filter fun i : Fin D => i.val < k) := by
            ext i; simp [Fin.ext_iff]; omega
          rw [hfeq, Finset.sum_insert (by simp)]; ring
        have hadd : exp ((Complex.I * (cum t ⟨k + 1, by omega⟩ : ℂ)) • H) =
            exp ((Complex.I * (cum t ⟨k, by omega⟩ : ℂ)) • H) *
              exp ((Complex.I * (t ⟨k, by omega⟩ : ℂ)) • H) := by
          let _ : NormedAlgebra ℚ (CMat (X l → Bool)) := .restrictScalars ℚ ℂ _
          rw [← NormedSpace.exp_add_of_commute (((Commute.refl H).smul_left _).smul_right _)]
          congr 1; rw [← add_smul]; congr 1; rw [hstep_cum]; push_cast; ring
        have hinv : exp ((-(Complex.I * (cum t ⟨k, by omega⟩ : ℂ))) • H) *
            exp ((Complex.I * (cum t ⟨k, by omega⟩ : ℂ)) • H) = 1 := by
          let _ : NormedAlgebra ℚ (CMat (X l → Bool)) := .restrictScalars ℚ ℂ _
          rw [← NormedSpace.exp_add_of_commute (((Commute.refl H).smul_left _).smul_right _)]; simp
        have hinv' : exp ((Complex.I * (cum t ⟨k, by omega⟩ : ℂ)) • H) *
            exp ((-(Complex.I * (cum t ⟨k, by omega⟩ : ℂ))) • H) = 1 := by
          let _ : NormedAlgebra ℚ (CMat (X l → Bool)) := .restrictScalars ℚ ℂ _
          rw [← NormedSpace.exp_add_of_commute (((Commute.refl H).smul_left _).smul_right _)]; simp
        rw [hadd]
        have hstep :
            ((List.finRange k).map fun i : Fin k =>
              exp ((Complex.I * (cum t ⟨i.val, by omega⟩ : ℂ)) • H) *
                wordOp l (p ⟨i.val, by omega⟩) *
                exp ((-(Complex.I * (cum t ⟨i.val, by omega⟩ : ℂ))) • H)).prod *
              exp ((Complex.I * (cum t ⟨k, by omega⟩ : ℂ)) • H) *
              (wordOp l (p ⟨k, by omega⟩) * exp ((Complex.I * (t ⟨k, by omega⟩ : ℂ)) • H)) =
            ((List.finRange k).map fun i : Fin k =>
              exp ((Complex.I * (cum t ⟨i.val, by omega⟩ : ℂ)) • H) *
                wordOp l (p ⟨i.val, by omega⟩) *
                exp ((-(Complex.I * (cum t ⟨i.val, by omega⟩ : ℂ))) • H)).prod *
              (exp ((Complex.I * (cum t ⟨k, by omega⟩ : ℂ)) • H) *
                wordOp l (p ⟨k, by omega⟩) *
                exp ((-(Complex.I * (cum t ⟨k, by omega⟩ : ℂ))) • H)) *
              (exp ((Complex.I * (cum t ⟨k, by omega⟩ : ℂ)) • H) *
                exp ((Complex.I * (t ⟨k, by omega⟩ : ℂ)) • H)) := by
          simp only [mul_assoc]
          have hmid :
              exp ((-(Complex.I * (cum t ⟨k, by omega⟩ : ℂ))) • H) *
                (exp ((Complex.I * (cum t ⟨k, by omega⟩ : ℂ)) • H) *
                  exp ((Complex.I * (t ⟨k, by omega⟩ : ℂ)) • H)) =
              exp ((Complex.I * (t ⟨k, by omega⟩ : ℂ)) • H) := by
            rw [← mul_assoc, hinv, one_mul]
          rw [hmid]
        exact hstep
    unfold cyclicProd
    rw [List.map_map, List.finRange_succ_last, List.map_append, List.prod_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.map_append, List.prod_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    simp only [Function.comp_apply, Fin.val_last, z,
      show ¬ (D < D) by omega, dite_eq_right]
    have hD_eq : cum t ⟨D, Nat.lt_succ_self D⟩ = ∑ i : Fin D, t i := by
      dsimp [cum]; congr 1; ext i; simp
    have hsum_z : (1 : ℂ) - ∑ i : Fin D, Complex.I * (t i : ℂ) =
        (-(Complex.I * (cum t ⟨D, Nat.lt_succ_self D⟩ : ℂ))) + 1 := by
      rw [hD_eq, ← Finset.mul_sum]; push_cast; ring
    have hexp_split : exp (((1 : ℂ) - ∑ i : Fin D, Complex.I * (t i : ℂ)) • H) =
        exp ((-(Complex.I * (cum t ⟨D, Nat.lt_succ_self D⟩ : ℂ))) • H) * exp H := by
      let _ : NormedAlgebra ℚ (CMat (X l → Bool)) := .restrictScalars ℚ ℂ _
      rw [hsum_z, add_smul, one_smul]
      exact NormedSpace.exp_add_of_commute ((Commute.refl H).smul_left _)
    have hlast_eq : (if h : False then Complex.I * (t ⟨D, h.elim⟩ : ℂ) else (1 : ℂ) - ∑ i : Fin D, Complex.I * (t i : ℂ)) =
        (1 : ℂ) - ∑ i : Fin D, Complex.I * (t i : ℂ) := by simp
    simp only [hlast_eq]
    rw [hexp_split]
    have hL : (List.finRange D).map (fun x : Fin D =>
          wordOp l (p x.castSucc) * NormedSpace.exp ((if h : x.val < D then Complex.I * (t ⟨x.val, h⟩ : ℂ)
            else 1 - ∑ i : Fin D, Complex.I * (t i : ℂ)) • H)) =
        (List.finRange D).map (fun x =>
          wordOp l (p ⟨x.val, by omega⟩) * NormedSpace.exp ((Complex.I * (t ⟨x.val, by omega⟩ : ℂ)) • H)) :=
      List.map_congr_left fun x _ => by simp only [Fin.castSucc, x.isLt, dite_true]; rfl
    rw [List.map_map]
    change ((List.finRange D).map (fun x : Fin D =>
          wordOp l (p x.castSucc) * NormedSpace.exp ((if h : x.val < D then Complex.I * (t ⟨x.val, h⟩ : ℂ)
            else 1 - ∑ i : Fin D, Complex.I * (t i : ℂ)) • H))).prod * _ = _
    rw [hL, aux D le_rfl]
    simp only [mul_assoc, List.map_map]
    refine congrArg (· * _) (congrArg List.prod (List.map_congr_left fun i _ => rfl))
  -- Pick K_j uniformly approximating each factor within η
  let η : ℝ := min 1 (ε / (4 * ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (D + 1)))
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  have hexK (j : Fin (D + 1)) := adW_tsum_approx_all β hb (p j) hη_pos
  choose K hK using hexK
  -- Finite index type of truncated word tuples
  let termList (j : Fin (D + 1)) : List (ℕ × ℂ × Word) :=
    (List.range (K j)).flatMap fun k =>
      (adW β k [(1, p j)]).map fun q => (k, q.1 / (k.factorial : ℂ), q.2)
  let mkFactor (l : ℕ) (t : Fin D → ℝ) (j : Fin (D + 1)) : CMat (X l → Bool) :=
    ((termList j).map fun r => (r.2.1 * (Complex.I * (cum t j : ℂ)) ^ r.1) • wordOp l r.2.2).sum
  have hmk_eq (l : ℕ) (t : Fin D → ℝ) (j : Fin (D + 1)) :
      mkFactor l t j = ∑ k ∈ Finset.range (K j),
        ((Complex.I * (cum t j : ℂ)) ^ k / (k.factorial : ℂ)) • evalWS l (adW β k [(1, p j)]) := by
    dsimp [mkFactor, termList]
    have haux (R : List ℕ) :
        ((R.flatMap fun k => (adW β k [(1, p j)]).map fun q => (k, q.1 / (k.factorial : ℂ), q.2)).map
          fun r => (r.2.1 * (Complex.I * (cum t j : ℂ)) ^ r.1) • wordOp l r.2.2).sum =
        (R.map fun k => ((Complex.I * (cum t j : ℂ)) ^ k / (k.factorial : ℂ)) •
          evalWS l (adW β k [(1, p j)])).sum := by
      induction R with
      | nil => simp
      | cons k ks ihR =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, ihR]
        congr 1
        generalize adW β k [(1, p j)] = W
        induction W with
        | nil => simp [evalWS]
        | cons q qs ihW =>
          simp only [List.map_cons, List.sum_cons, evalWS, smul_add, smul_smul] at ihW ⊢
          rw [ihW]; congr 2; ring
    rw [haux]
    generalize K j = m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, ihm, Finset.sum_range_succ]
  have hfactor_bd (l : ℕ) (t : Fin D → ℝ) (ht : ∀ i, |t i| ≤ δ) (j : Fin (D + 1))
      (hgood : ‖exp ((Complex.I * (cum t j : ℂ)) • toCMat (spinH l β)) * wordOp l (p j) *
          exp ((-(Complex.I * (cum t j : ℂ))) • toCMat (spinH l β)) - mkFactor l t j‖ ≤ η) :
      ‖mkFactor l t j‖ ≤ 2 := by
    have h1 : ‖exp ((Complex.I * (cum t j : ℂ)) • toCMat (spinH l β)) * wordOp l (p j) *
        exp ((-(Complex.I * (cum t j : ℂ))) • toCMat (spinH l β))‖ ≤ 1 := by
      have hHc := toCMat_herm (spinH_symm l β)
      calc _ ≤ ‖exp ((Complex.I * (cum t j : ℂ)) • toCMat (spinH l β)) * wordOp l (p j)‖ *
              ‖exp ((-(Complex.I * (cum t j : ℂ))) • toCMat (spinH l β))‖ := norm_mul_le _ _
        _ ≤ (‖exp ((Complex.I * (cum t j : ℂ)) • toCMat (spinH l β))‖ * ‖wordOp l (p j)‖) *
              ‖exp ((Complex.I * ((-cum t j : ℝ) : ℂ)) • toCMat (spinH l β))‖ := by
              rw [show (-(Complex.I * (cum t j : ℂ))) = Complex.I * ((-cum t j : ℝ) : ℂ) by
                push_cast; ring]
              exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul (norm_exp_imag_herm hHc _) (norm_perm_mat l _)
              (norm_nonneg _) zero_le_one) (norm_exp_imag_herm hHc _) (norm_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have := norm_sub_norm_le (mkFactor l t j)
      (exp ((Complex.I * (cum t j : ℂ)) • toCMat (spinH l β)) * wordOp l (p j) *
        exp ((-(Complex.I * (cum t j : ℂ))) • toCMat (spinH l β)))
    rw [norm_sub_rev] at this
    linarith [min_le_left 1 (ε / (4 * ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (D + 1)))]
  -- Expand product of mkFactor over j : Fin (D + 1) as finite sum over idx : ∀ j, Fin (termList j).length
  let Idx := ∀ j : Fin (D + 1), Fin (termList j).length
  let coeff (t : Fin D → ℝ) (idx : Idx) : ℂ :=
    ∏ j : Fin (D + 1), ((termList j)[idx j]).2.1 * (Complex.I * (cum t j : ℂ)) ^ ((termList j)[idx j]).1
  let wordOf (idx : Idx) : Word :=
    ((List.finRange (D + 1)).map fun j => ((termList j)[idx j]).2.2).flatten
  have hprod_expand (l : ℕ) (t : Fin D → ℝ) :
      ((List.finRange (D + 1)).map fun j => mkFactor l t j).prod =
        ∑ idx : Idx, coeff t idx • wordOp l (wordOf idx) := by
    have hsum_j (j : Fin (D + 1)) :
        mkFactor l t j = ∑ i : Fin (termList j).length,
          (((termList j)[i]).2.1 * (Complex.I * (cum t j : ℂ)) ^ ((termList j)[i]).1) •
            wordOp l ((termList j)[i]).2.2 := by
      dsimp [mkFactor]; rw [← List.sum_ofFn]; congr 1
      apply List.ext_getElem <;> simp
    let T (j : Fin (D + 1)) : List (ℂ × Word) :=
      (termList j).map fun r => (r.2.1 * (Complex.I * (cum t j : ℂ)) ^ r.1, r.2.2)
    have hsum_j' (j : Fin (D + 1)) :
        mkFactor l t j = ∑ i : Fin (T j).length, ((T j)[i]).1 • wordOp l ((T j)[i]).2 := by
      rw [hsum_j]
      refine Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun i => ?_
      dsimp [T, finCongr]; rw [List.getElem_map]
    simp_rw [hsum_j']
    have hps := prod_sum_wordOp l (D + 1) (fun j => j) T
    rw [hps]
    let e' : ((j : Fin (D + 1)) → Fin (T j).length) ≃ Idx :=
      Equiv.piCongrRight fun j => finCongr (List.length_map _)
    rw [← e'.symm.sum_comp]
    refine Finset.sum_congr rfl fun idx _ => ?_
    refine congrArg₂ (· • ·) ?_ ?_
    · refine Finset.prod_congr rfl fun j _ => ?_
      change ((List.map (fun r => (r.2.1 * (Complex.I * (cum t j : ℂ)) ^ r.1, r.2.2))
          (termList j))[(e'.symm idx j).val]'(e'.symm idx j).isLt).1 = _
      rw [List.getElem_map]; rfl
    · dsimp [wordOf]
      refine congrArg (wordOp l) (congrArg List.flatten (List.map_congr_left fun j _ => ?_))
      change ((List.map (fun r => (r.2.1 * (Complex.I * (cum t j : ℂ)) ^ r.1, r.2.2))
          (termList j))[(e'.symm idx j).val]'(e'.symm idx j).isLt).2 = _
      rw [List.getElem_map]; rfl
  -- Bound total |coeff| uniformly over all t with |t i| ≤ δ
  let Ctot : ℝ := ∏ j : Fin (D + 1),
    ((termList j).map fun r => ‖r.2.1‖ * (1 / (24 * β)) ^ r.1).sum
  have hCtot_nn : 0 ≤ Ctot := Finset.prod_nonneg fun j _ =>
    List.sum_nonneg fun x hx => by obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx; positivity
  have hsum_coeff_le (t : Fin D → ℝ) (ht : ∀ i, |t i| ≤ δ) :
      ∑ idx : Idx, ‖coeff t idx‖ ≤ Ctot := by
    dsimp [coeff, Ctot]
    have h1 (idx : Idx) : ‖∏ j : Fin (D + 1), ((termList j)[idx j]).2.1 *
        (Complex.I * (cum t j : ℂ)) ^ ((termList j)[idx j]).1‖ ≤
        ∏ j : Fin (D + 1), ‖((termList j)[idx j]).2.1‖ * (1 / (24 * β)) ^ ((termList j)[idx j]).1 := by
      rw [norm_prod]
      gcongr with j _
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hcum_bd t ht j) _)
        (norm_nonneg _)
    have hps := (Fintype.prod_sum fun (j : Fin (D + 1)) (i : Fin (termList j).length) =>
      ‖((termList j)[i]).2.1‖ * (1 / (24 * β)) ^ ((termList j)[i]).1).symm
    refine (Finset.sum_le_sum fun idx _ => h1 idx).trans_eq (hps.trans ?_)
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← List.sum_ofFn]; congr 1
    apply List.ext_getElem <;> simp
  -- Uniform convergence of every term wordOf idx
  let η' : ℝ := ε / (2 * (Ctot + 1))
  have hη'_pos : 0 < η' := by positivity
  have hexN_idx (idx : Idx) : ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ‖trace (wordOp m (wordOf idx) * exp (toCMat (spinH m β))) / trace (exp (toCMat (spinH m β))) -
        trace (wordOp n (wordOf idx) * exp (toCMat (spinH n β))) / trace (exp (toCMat (spinH n β)))‖ ≤ η' := by
    obtain ⟨a, ha⟩ := eval_list_word_limit β hb [wordOf idx]
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha.cauchySeq η' hη'_pos
    exact ⟨N, fun m hm n hn => by
      simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, dist_eq_norm] using
        (hN m hm n hn).le⟩
  choose Nidx hNidx using hexN_idx
  have hK_ev : ∀ᶠ l : ℕ in atTop, ∀ j : Fin (D + 1), ∀ (y : ℝ), |y| ≤ 1 / (24 * β) →
      ‖exp ((Complex.I * (y : ℂ)) • toCMat (spinH l β)) * wordOp l (p j) *
          exp ((-(Complex.I * (y : ℂ))) • toCMat (spinH l β)) -
        ∑ k ∈ Finset.range (K j),
          ((Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ)) • evalWS l (adW β k [(1, p j)])‖ ≤ η :=
    eventually_all.mpr hK
  obtain ⟨NK, hNK⟩ := Filter.eventually_atTop.mp hK_ev
  let N := max NK (Finset.univ.sup Nidx)
  refine ⟨N, fun m hm n hn t ht => ?_⟩
  have happrox (l : ℕ) (hl : NK ≤ l) :
      ‖trace (cyclicProd (toCMat (spinH l β))
          ((List.finRange (D + 1)).map fun j =>
            (wordOp l (p j), if h : j.val < D then Complex.I * (t ⟨j.val, h⟩ : ℂ)
              else 1 - ∑ i : Fin D, Complex.I * (t i : ℂ)))) /
        trace (exp (toCMat (spinH l β))) -
        trace (((List.finRange (D + 1)).map fun j => mkFactor l t j).prod *
          exp (toCMat (spinH l β))) /
        trace (exp (toCMat (spinH l β)))‖ ≤ ε / 4 := by
    rw [hcyc_eq l t, ← sub_div, ← Matrix.trace_sub, ← sub_mul]
    have hHc := toCMat_herm (spinH_symm l β)
    have hZp := trace_exp_herm_pos hHc
    have hZnorm : ‖trace (exp (toCMat (spinH l β)))‖ = (trace (exp (toCMat (spinH l β)))).re := by
      have hre : trace (exp (toCMat (spinH l β))) = ((trace (exp (toCMat (spinH l β)))).re : ℂ) :=
        Complex.ext (by simp) (by simp [hZp.2])
      conv_lhs => arg 1; rw [hre]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZp.1]
    rw [norm_div, hZnorm, div_le_iff₀ hZp.1]
    refine (trace_exp_mul_bound hHc _).trans (mul_le_mul_of_nonneg_right ?_ hZp.1.le)
    let L1 := (List.finRange (D + 1)).map fun j =>
      exp ((Complex.I * (cum t j : ℂ)) • toCMat (spinH l β)) * wordOp l (p j) *
        exp ((-(Complex.I * (cum t j : ℂ))) • toCMat (spinH l β))
    let L2 := (List.finRange (D + 1)).map fun j => mkFactor l t j
    have hdp := diff_prod_list_le L1 L2 (by simp [L1, L2]) (B := 2) (δ := η)
      (by norm_num) hη_pos.le
      (fun A hA => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hA
        calc _ ≤ ‖exp ((Complex.I * (cum t j : ℂ)) • toCMat (spinH l β)) * wordOp l (p j)‖ *
                ‖exp ((Complex.I * ((-cum t j : ℝ) : ℂ)) • toCMat (spinH l β))‖ := by
                  rw [show (-(Complex.I * (cum t j : ℂ))) = Complex.I * ((-cum t j : ℝ) : ℂ) by
                    push_cast; ring]
                  exact norm_mul_le _ _
          _ ≤ (1 * 1) * 1 := mul_le_mul
              ((norm_mul_le _ _).trans (mul_le_mul (norm_exp_imag_herm hHc _) (norm_perm_mat l _)
                (norm_nonneg _) zero_le_one))
              (norm_exp_imag_herm hHc _) (norm_nonneg _) (by norm_num)
          _ ≤ 2 := by norm_num)
      (fun A hA => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hA
        have hg := hNK l hl j (cum t j) (hcum_bd t ht j)
        rw [← hmk_eq l t j] at hg
        exact hfactor_bd l t ht j hg)
      (fun i hi => by
        have hiD : i < (List.finRange (D + 1)).length := by simpa [L1] using hi
        simp only [L1, L2, List.getElem_map]
        have hg := hNK l hl ((List.finRange (D + 1))[i]'hiD)
          (cum t ((List.finRange (D + 1))[i]'hiD)) (hcum_bd t ht _)
        rwa [← hmk_eq] at hg)
    rw [show L1.length = D + 1 by simp [L1]] at hdp
    refine hdp.trans ?_
    have hη_le : η ≤ ε / (4 * ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (D + 1)) := min_le_right _ _
    have hposD : (0 : ℝ) < ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (D + 1) := by positivity
    exact (mul_le_mul_of_nonneg_left hη_le hposD.le).trans_eq (by
      field_simp [hposD.ne'])
  have hmid : ‖trace (((List.finRange (D + 1)).map fun j => mkFactor m t j).prod *
          exp (toCMat (spinH m β))) / trace (exp (toCMat (spinH m β))) -
        trace (((List.finRange (D + 1)).map fun j => mkFactor n t j).prod *
          exp (toCMat (spinH n β))) / trace (exp (toCMat (spinH n β)))‖ ≤ ε / 2 := by
    rw [hprod_expand m t, hprod_expand n t]
    have htr_lin (l : ℕ) :
        trace ((∑ idx : Idx, coeff t idx • wordOp l (wordOf idx)) * exp (toCMat (spinH l β))) /
          trace (exp (toCMat (spinH l β))) =
        ∑ idx : Idx, coeff t idx *
          (trace (wordOp l (wordOf idx) * exp (toCMat (spinH l β))) /
            trace (exp (toCMat (spinH l β)))) := by
      rw [Finset.sum_mul, trace_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [Matrix.smul_mul, trace_smul, smul_eq_mul, mul_div_assoc]
    rw [htr_lin m, htr_lin n, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm (idx : Idx) :
        ‖coeff t idx * (trace (wordOp m (wordOf idx) * exp (toCMat (spinH m β))) /
            trace (exp (toCMat (spinH m β)))) -
          coeff t idx * (trace (wordOp n (wordOf idx) * exp (toCMat (spinH n β))) /
            trace (exp (toCMat (spinH n β))))‖ ≤ ‖coeff t idx‖ * η' := by
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left
        (hNidx idx m (le_trans (Finset.le_sup (Finset.mem_univ idx)) (le_trans (le_max_right _ _) hm))
          n (le_trans (Finset.le_sup (Finset.mem_univ idx)) (le_trans (le_max_right _ _) hn)))
        (norm_nonneg _)
    refine (Finset.sum_le_sum fun idx _ => hterm idx).trans ?_
    rw [← Finset.sum_mul]
    calc (∑ idx : Idx, ‖coeff t idx‖) * η'
        ≤ Ctot * η' := mul_le_mul_of_nonneg_right (hsum_coeff_le t ht) hη'_pos.le
      _ ≤ (Ctot + 1) * (ε / (2 * (Ctot + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) hη'_pos.le
      _ = ε / 2 := by field_simp [show (Ctot + 1 : ℝ) ≠ 0 by linarith]
  have hm1 := happrox m (le_trans (le_max_left _ _) hm)
  have hn1 := happrox n (le_trans (le_max_left _ _) hn)
  rw [norm_sub_rev] at hn1
  have := norm_sub_le_norm_sub_add_norm_sub
    (trace (cyclicProd (toCMat (spinH m β))
      ((List.finRange (D + 1)).map fun j => (wordOp m (p j),
        if h : j.val < D then Complex.I * (t ⟨j.val, h⟩ : ℂ)
        else 1 - ∑ i : Fin D, Complex.I * (t i : ℂ)))) / trace (exp (toCMat (spinH m β))))
    (trace (((List.finRange (D + 1)).map fun j => mkFactor m t j).prod *
      exp (toCMat (spinH m β))) / trace (exp (toCMat (spinH m β))))
    (trace (cyclicProd (toCMat (spinH n β))
      ((List.finRange (D + 1)).map fun j => (wordOp n (p j),
        if h : j.val < D then Complex.I * (t ⟨j.val, h⟩ : ℂ)
        else 1 - ∑ i : Fin D, Complex.I * (t i : ℂ)))) / trace (exp (toCMat (spinH n β))))
  have h2 := norm_sub_le_norm_sub_add_norm_sub
    (trace (((List.finRange (D + 1)).map fun j => mkFactor m t j).prod *
      exp (toCMat (spinH m β))) / trace (exp (toCMat (spinH m β))))
    (trace (((List.finRange (D + 1)).map fun j => mkFactor n t j).prod *
      exp (toCMat (spinH n β))) / trace (exp (toCMat (spinH n β))))
    (trace (cyclicProd (toCMat (spinH n β))
      ((List.finRange (D + 1)).map fun j => (wordOp n (p j),
        if h : j.val < D then Complex.I * (t ⟨j.val, h⟩ : ℂ)
        else 1 - ∑ i : Fin D, Complex.I * (t i : ℂ)))) / trace (exp (toCMat (spinH n β))))
  linarith

theorem multi_time_word_limit (β : ℝ) (hb : 0 < β) (D : ℕ) (p : Fin (D + 1) → Word) :
    ∃ a : ℂ, Tendsto (fun l =>
      trace (cyclicProd (toCMat (spinH l β))
        ((List.finRange (D + 1)).map fun j =>
          (wordOp l (p j), (((1 : ℝ) / ((D + 1 : ℕ) : ℝ)) : ℂ)))) /
      trace (exp (toCMat (spinH l β)))) atTop (𝓝 a) := by
  let δ : ℝ := 1 / (24 * β * ((D + 1 : ℕ) : ℝ))
  have hδ_pos : 0 < δ := by positivity
  let dt : ℝ := 1 / ((D + 1 : ℕ) : ℝ)
  have hdt_pos : 0 < dt := by positivity
  have hind (m : ℕ) (hm : m ≤ D) :
      ∀ ε > 0, ∃ N, ∀ l1 ≥ N, ∀ l2 ≥ N,
        ∀ (t : Fin (D - m) → ℝ), (∀ j, |t j| ≤ δ) →
          let z : Fin (D + 1) → ℂ := fun j =>
            if hm' : j.val < m then (dt : ℂ)
            else if h : j.val < D then Complex.I * (t ⟨j.val - m, by have := j.isLt; omega⟩ : ℂ)
            else (1 - (m : ℝ) * dt : ℂ) - ∑ i : Fin (D - m), Complex.I * (t i : ℂ)
          ‖trace (cyclicProd (toCMat (spinH l1 β))
              ((List.finRange (D + 1)).map fun j => (wordOp l1 (p j), z j))) /
            trace (exp (toCMat (spinH l1 β))) -
            trace (cyclicProd (toCMat (spinH l2 β))
              ((List.finRange (D + 1)).map fun j => (wordOp l2 (p j), z j))) /
            trace (exp (toCMat (spinH l2 β)))‖ ≤ ε := by
    induction m with
    | zero =>
      intro ε hε
      obtain ⟨N, hN⟩ := real_time_multi_word_limit_one β hb D p ε hε
      refine ⟨N, fun l1 h1 l2 h2 t ht => ?_⟩
      have hz : ∀ j : Fin (D + 1),
          (if hm' : j.val < 0 then (dt : ℂ)
          else if h : j.val < D then Complex.I * (t ⟨j.val - 0, by have := j.isLt; omega⟩ : ℂ)
          else (1 - ((0 : ℕ) : ℝ) * dt : ℂ) - ∑ i : Fin (D - 0), Complex.I * (t i : ℂ)) =
          if h : j.val < D then Complex.I * (t ⟨j.val, h⟩ : ℂ)
          else 1 - ∑ i : Fin D, Complex.I * (t i : ℂ) := fun j => by simp
      have h := hN l1 h1 l2 h2 t ht
      refine le_trans (le_of_eq ?_) h
      refine congrArg norm (congrArg₂ Sub.sub ?_ ?_) <;>
        (refine congrArg (· / _) (congrArg trace (congrArg (cyclicProd _) ?_));
         exact List.map_congr_left fun j _ => congrArg (wordOp _ (p j), ·) (hz j))
    | succ m ihm =>
      intro ε hε
      let c : ℝ := 1 - (m : ℝ) * dt
      have hc_eq : c = ((D + 1 - m : ℕ) : ℝ) / ((D + 1 : ℕ) : ℝ) := by
        dsimp [c, dt]
        push_cast [Nat.cast_sub (by omega : m ≤ D + 1)]
        field_simp
      have hc_pos : 0 < c := by
        rw [hc_eq]; exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
      have hdt_lt_c : dt < c := by
        rw [hc_eq]; dsimp [dt]
        apply div_lt_div_of_pos_right _ (by positivity)
        exact_mod_cast (by omega : 1 < D + 1 - m)
      let ι := {t : Fin (D - (m + 1)) → ℝ // ∀ j, |t j| ≤ δ}
      let mkZ (t : ι) (s : ℂ) : Fin (D + 1) → ℂ := fun j =>
        if hm1 : j.val < m then (dt : ℂ)
        else if hm2 : j.val = m then s
        else if h : j.val < D then Complex.I * (t.val ⟨j.val - (m + 1), by omega⟩ : ℂ)
        else (c : ℂ) - s - ∑ i : Fin (D - (m + 1)), Complex.I * (t.val i : ℂ)
      let g (l : ℕ) (t : ι) (s : ℂ) : ℂ :=
        trace (cyclicProd (toCMat (spinH l β))
          ((List.finRange (D + 1)).map fun j => (wordOp l (p j), mkZ t s j))) /
          trace (exp (toCMat (spinH l β)))
      have hg_diff (l : ℕ) (t : ι) : Differentiable ℂ (g l t) := by
        let H := toCMat (spinH l β)
        have hexp_aff (a b : ℂ) : Differentiable ℂ (fun s : ℂ => exp ((a + b * s) • H)) := by
          have hsplit (u : ℂ) : exp ((a + b * u) • H) = exp (a • H) * exp (u • (b • H)) := by
            let _ : NormedAlgebra ℚ (CMat (X l → Bool)) := .restrictScalars ℚ ℂ _
            have hcomm : Commute (a • H) (u • (b • H)) :=
              (((Commute.refl H).smul_left a).smul_right b).smul_right u
            rw [add_smul, show (b * u) • H = u • (b • H) by rw [mul_comm, mul_smul]]
            exact NormedSpace.exp_add_of_commute hcomm
          intro s
          have hd : HasDerivAt (fun u : ℂ => exp (u • (b • H))) (exp (s • (b • H)) * (b • H)) s :=
            hasDerivAt_exp_smul_const (𝕂 := ℂ) (b • H) s
          exact ((hd.const_mul (exp (a • H))).congr_of_eventuallyEq
            (Filter.Eventually.of_forall hsplit)).differentiableAt
        have hitem (j : Fin (D + 1)) : Differentiable ℂ (fun s : ℂ =>
            wordOp l (p j) * exp (mkZ t s j • H)) := by
          have hexp : Differentiable ℂ (fun s : ℂ => exp (mkZ t s j • H)) := by
            dsimp [mkZ]; split_ifs
            · exact differentiable_const _
            · simpa using hexp_aff 0 1
            · exact differentiable_const _
            · simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
                hexp_aff ((c : ℂ) - ∑ i : Fin (D - (m + 1)), Complex.I * (t.val i : ℂ)) (-1)
          exact (differentiable_const _).mul hexp
        have hlist (L : List (Fin (D + 1))) :
            Differentiable ℂ (fun s : ℂ => (L.map fun j => wordOp l (p j) * exp (mkZ t s j • H)).prod) := by
          induction L with
          | nil => simp
          | cons j js ihL =>
            simp only [List.map_cons, List.prod_cons]
            exact (hitem j).mul ihL
        have htr_diff : Differentiable ℂ (fun s : ℂ =>
            cyclicProd H ((List.finRange (D + 1)).map fun j => (wordOp l (p j), mkZ t s j))) := by
          simpa only [cyclicProd, List.map_map, Function.comp_def] using hlist (List.finRange (D + 1))
        let trL : CMat (X l → Bool) →L[ℂ] ℂ :=
          (Matrix.traceLinearMap (X l → Bool) ℂ ℂ).toContinuousLinearMap
        exact (trL.differentiable.comp htr_diff).div_const _
      have hg_bd (l : ℕ) (t : ι) (s : ℂ) (hs0 : 0 ≤ s.re) (hs1 : s.re ≤ c) : ‖g l t s‖ ≤ 1 := by
        have hnn : ∀ q ∈ (List.finRange (D + 1)).map fun j => (wordOp l (p j), mkZ t s j),
            0 ≤ q.2.re := by
          intro q hq
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
          dsimp [mkZ]
          split_ifs with h1 h2 h3
          · simpa using hdt_pos.le
          · exact hs0
          · simp
          · simp [Complex.sub_re, hs1]
        have hsum : (((List.finRange (D + 1)).map fun j => (wordOp l (p j), mkZ t s j)).map
            fun q => q.2.re).sum = 1 := by
          rw [List.map_map]
          have he : ((List.finRange (D + 1)).map fun j => (mkZ t s j).re).sum =
              ∑ j : Fin (D + 1), (mkZ t s j).re := by simp [Fin.sum_univ_def]
          rw [show ((fun q : CMat (X l → Bool) × ℂ => q.2.re) ∘ fun j => (wordOp l (p j), mkZ t s j)) =
            fun j => (mkZ t s j).re from rfl, he]
          have hpart (j : Fin (D + 1)) : (mkZ t s j).re =
              (if j.val < m then dt else 0) +
              (if j = ⟨m, by omega⟩ then s.re else 0) +
              (if j = ⟨D, Nat.lt_succ_self D⟩ then c - s.re else 0) := by
            dsimp [mkZ]
            by_cases h1 : j.val < m
            · rw [dif_pos h1, if_pos h1, if_neg (by intro h; simp [h] at h1),
                if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]; simp
            by_cases h2 : j.val = m
            · have he2 : j = ⟨m, by omega⟩ := Fin.ext h2
              rw [dif_neg h1, dif_pos h2, if_neg h1, if_pos he2,
                if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]; simp
            by_cases h3 : j.val < D
            · rw [dif_neg h1, dif_neg h2, dif_pos h3, if_neg h1,
                if_neg (by intro h; exact h2 (congrArg Fin.val h)),
                if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]; simp
            · have he4 : j = ⟨D, Nat.lt_succ_self D⟩ :=
                Fin.ext (le_antisymm (Nat.lt_succ_iff.mp j.isLt) (not_lt.mp h3))
              rw [dif_neg h1, dif_neg h2, dif_neg h3, if_neg h1,
                if_neg (by intro h; exact h2 (congrArg Fin.val h)), if_pos he4]
              simp [Complex.sub_re]
          simp_rw [hpart, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.univ.filter fun j : Fin (D + 1) => j.val < m).card = m := by
            have hbij : Finset.card (Finset.univ.filter fun j : Fin (D + 1) => j.val < m) =
                Finset.card (Finset.range m) := by
              refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
              · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
              · intro j1 _ j2 _ h; exact Fin.ext h
              · intro k hk; exact ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
            simpa using hbij
          rw [hcard]; dsimp [c]; ring
        refine (multi_time_bound (spinH_symm l β)
          ((List.finRange (D + 1)).map fun j => (wordOp l (p j), mkZ t s j)) hnn hsum).trans ?_
        rw [List.map_map]
        have aux (L : List (Fin (D + 1))) : (L.map fun j => ‖wordOp l (p j)‖).prod ≤ 1 := by
          induction L with
          | nil => simp
          | cons j js ihL =>
            simp only [List.map_cons, List.prod_cons]
            exact (mul_le_mul (norm_perm_mat l _) ihL
              (List.prod_nonneg fun x hx => by
                obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _)
              zero_le_one).trans_eq (one_mul 1)
        exact aux (List.finRange (D + 1))
      have hg_arc : ∀ η > 0, ∃ N, ∀ l1 ≥ N, ∀ l2 ≥ N, ∀ t : ι, ∀ y : ℝ, |y| ≤ δ →
          ‖g l1 t (Complex.I * (y : ℂ)) - g l2 t (Complex.I * (y : ℂ))‖ ≤ η := by
        intro η hη
        obtain ⟨N, hN⟩ := ihm (by omega) η hη
        refine ⟨N, fun l1 h1 l2 h2 t y hy => ?_⟩
        let t' : Fin (D - m) → ℝ := fun i =>
          if hi0 : i.val = 0 then y else t.val ⟨i.val - 1, by have := i.isLt; omega⟩
        have ht' : ∀ i, |t' i| ≤ δ := fun i => by
          dsimp [t']; split_ifs with h0
          · exact hy
          · exact t.property _
        have hzeq : mkZ t (Complex.I * (y : ℂ)) = fun j : Fin (D + 1) =>
            if hm' : j.val < m then (dt : ℂ)
            else if h : j.val < D then Complex.I * (t' ⟨j.val - m, by have := j.isLt; omega⟩ : ℂ)
            else (1 - (m : ℝ) * dt : ℂ) - ∑ i : Fin (D - m), Complex.I * (t' i : ℂ) := by
          funext j; dsimp [mkZ, t']
          by_cases h1 : j.val < m
          · rw [dif_pos h1, dif_pos h1]
          by_cases h2 : j.val = m
          · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos (by omega : j.val < D)]
            simp [show j.val - m = 0 by omega]
          by_cases h3 : j.val < D
          · rw [dif_neg h1, dif_neg h2, dif_pos h3, dif_neg h1, dif_pos h3,
              dif_neg (by omega : ¬ j.val - m = 0)]
            have hidx : (⟨j.val - (m + 1), by have := j.isLt; omega⟩ : Fin (D - (m + 1))) =
                ⟨j.val - m - 1, by have := j.isLt; omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx]
          · rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h1, dif_neg h3]
            have hsum_split : (∑ i : Fin (D - m), Complex.I *
                ((if hi0 : i.val = 0 then y else t.val ⟨i.val - 1, by have := i.isLt; omega⟩ : ℝ) : ℂ)) =
              Complex.I * (y : ℂ) + ∑ i : Fin (D - (m + 1)), Complex.I * (t.val i : ℂ) := by
              let e : Fin (D - m) ≃ Fin ((D - (m + 1)) + 1) := finCongr (by omega)
              rw [← e.symm.sum_comp, Fin.sum_univ_succ]
              simp [e]
            rw [hsum_split]; dsimp [c]; push_cast; ring
        have hr := hN l1 h1 l2 h2 t' ht'
        simpa only [g, hzeq] using hr
      obtain ⟨N, hN⟩ := strip_cauchy_uniform (ι := ι) (g := g) (M := 1) (c := c) (δ := δ) (x₀ := dt)
        zero_lt_one hc_pos hδ_pos hdt_pos hdt_lt_c hg_diff hg_bd hg_arc ε hε
      refine ⟨N, fun l1 h1 l2 h2 t ht => ?_⟩
      have heq : mkZ ⟨t, ht⟩ (dt : ℂ) = fun j : Fin (D + 1) =>
          if hm' : j.val < m + 1 then (dt : ℂ)
          else if h : j.val < D then Complex.I * (t ⟨j.val - (m + 1), by have := j.isLt; omega⟩ : ℂ)
          else (1 - ((m + 1 : ℕ) : ℝ) * dt : ℂ) -
            ∑ i : Fin (D - (m + 1)), Complex.I * (t i : ℂ) := by
        funext j; dsimp [mkZ]
        by_cases h1 : j.val < m
        · rw [dif_pos h1, dif_pos (by omega : j.val < m + 1)]
        by_cases h2 : j.val = m
        · rw [dif_neg h1, dif_pos h2, dif_pos (by omega : j.val < m + 1)]
        · have hn : ¬ (j.val < m + 1) := by omega
          rw [dif_neg h1, dif_neg h2, dif_neg hn]
          by_cases h3 : j.val < D
          · rw [dif_pos h3, dif_pos h3]
          · rw [dif_neg h3, dif_neg h3]; dsimp [c]; push_cast; ring
      simpa only [g, heq] using hN l1 h1 l2 h2 ⟨t, ht⟩
  have hfin := hind D le_rfl
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := hfin (ε / 2) (by positivity)
  refine ⟨N, fun l1 h1 l2 h2 => ?_⟩
  let z0 : Fin (D + 1) → ℂ := fun j =>
    if hm' : j.val < D then (dt : ℂ)
    else if h : j.val < D then Complex.I * ((fun _ : Fin (D - D) => (0 : ℝ)) ⟨j.val - D, by have := j.isLt; omega⟩ : ℂ)
    else (1 - (D : ℝ) * dt : ℂ) - ∑ i : Fin (D - D), Complex.I * ((fun _ : Fin (D - D) => (0 : ℝ)) i : ℂ)
  have heq : z0 = fun _ => (((1 : ℝ) / ((D + 1 : ℕ) : ℝ)) : ℂ) := by
    funext j; dsimp [z0]
    by_cases hj : j.val < D
    · rw [if_pos hj]; dsimp [dt]; push_cast; rfl
    · rw [if_neg hj, if_neg hj]
      have hzs : (∑ i : Fin (D - D), Complex.I * (0 : ℂ)) = 0 :=
        Finset.sum_eq_zero fun i _ => False.elim (by have := i.isLt; omega)
      rw [hzs, sub_zero]; dsimp [dt]; push_cast; field_simp; ring
  have hr := hN l1 h1 l2 h2 (fun _ => 0) (fun i => False.elim (by have := i.isLt; omega))
  rw [dist_eq_norm]
  have hr' : ‖trace (cyclicProd (toCMat (spinH l1 β))
        ((List.finRange (D + 1)).map fun j => (wordOp l1 (p j), (((1 : ℝ) / ((D + 1 : ℕ) : ℝ)) : ℂ)))) /
        trace (exp (toCMat (spinH l1 β))) -
      trace (cyclicProd (toCMat (spinH l2 β))
        ((List.finRange (D + 1)).map fun j => (wordOp l2 (p j), (((1 : ℝ) / ((D + 1 : ℕ) : ℝ)) : ℂ)))) /
        trace (exp (toCMat (spinH l2 β)))‖ ≤ ε / 2 := by
    change ‖trace (cyclicProd (toCMat (spinH l1 β))
        ((List.finRange (D + 1)).map fun j => (wordOp l1 (p j), z0 j))) /
        trace (exp (toCMat (spinH l1 β))) -
      trace (cyclicProd (toCMat (spinH l2 β))
        ((List.finRange (D + 1)).map fun j => (wordOp l2 (p j), z0 j))) /
        trace (exp (toCMat (spinH l2 β)))‖ ≤ ε / 2 at hr
    simpa only [heq] using hr
  linarith

private lemma missProd_hf_eq (β : ℝ) (D : ℕ) (U : Fin (D + 1) → Finset (Z × Z)) (l : ℕ) :
    let dt : ℝ := 1 / ((D + 1 : ℕ) : ℝ)
    let HBc (j : Fin (D + 1)) : CMat (X l → Bool) :=
      ∑ e ∈ U j, ((β / 2 : ℝ) : ℂ) • wordOp l [e]
    let Gmat (j : Fin (D + 1)) : CMat (X l → Bool) :=
      exp ((-(dt : ℂ)) • toCMat (spinH l β)) * exp ((dt : ℂ) • (toCMat (spinH l β) - HBc j))
    (trace (((List.finRange (D + 1)).map (fun j =>
      exp (dt • (spinH l β - (β / 2) • ∑ e ∈ U j, FSM.T (CD.perm l [e]))))).prod) /
      part l β 0 : ℂ) =
    trace (cyclicProd (toCMat (spinH l β))
      ((List.finRange (D + 1)).map fun j => (Gmat j, (dt : ℂ)))) /
    trace (exp (toCMat (spinH l β))) := by
  intro dt HBc Gmat
  have hHB_eq (j : Fin (D + 1)) :
      toCMat ((β / 2) • ∑ e ∈ U j, FSM.T (CD.perm l [e])) = HBc j := by
    simp only [HBc, wordOp, toCMat, map_smul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    ext u v; simp [Matrix.map_apply]
  let H := toCMat (spinH l β)
  let A : CMat (X l → Bool) := exp ((dt : ℂ) • H)
  let Ainv : CMat (X l → Bool) := exp ((-(dt : ℂ)) • H)
  have hAA : A * Ainv = 1 := by
    let _ : NormedAlgebra ℚ (CMat (X l → Bool)) := .restrictScalars ℚ ℂ _
    rw [← NormedSpace.exp_add_of_commute (((Commute.refl H).smul_left _).smul_right _)]
    simp
  have hAA' : Ainv * A = 1 := by
    let _ : NormedAlgebra ℚ (CMat (X l → Bool)) := .restrictScalars ℚ ℂ _
    rw [← NormedSpace.exp_add_of_commute (((Commute.refl H).smul_left _).smul_right _)]
    simp
  have hZ : (part l β 0 : ℂ) = trace (exp H) := by
    rw [← toCMat_exp, part_trace, zero_smul, NormedSpace.exp_zero, mul_one]
    simp [toCMat, trace]
  have hcast : ((trace (((List.finRange (D + 1)).map (fun j =>
      exp (dt • (spinH l β - (β / 2) • ∑ e ∈ U j, FSM.T (CD.perm l [e]))))).prod) /
      part l β 0 : ℝ) : ℂ) =
    trace (toCMat (((List.finRange (D + 1)).map (fun j =>
      exp (dt • (spinH l β - (β / 2) • ∑ e ∈ U j, FSM.T (CD.perm l [e]))))).prod)) /
    (part l β 0 : ℂ) := by
    rw [Complex.ofReal_div]
    simp [toCMat, trace]
  rw [← Complex.ofReal_div, hcast, hZ]
  dsimp only [cyclicProd]
  congr 1
  have hshift (L : List (CMat (X l → Bool))) :
      (L.map fun G => A * G).prod * A = A * (L.map fun G => G * A).prod := by
    induction L with
    | nil => simp
    | cons G Gs ih =>
      simp only [List.map_cons, List.prod_cons]
      calc A * G * (Gs.map fun G => A * G).prod * A
          = A * (G * ((Gs.map fun G => A * G).prod * A)) := by simp only [mul_assoc]
        _ = A * (G * (A * (Gs.map fun G => G * A).prod)) := by rw [ih]
        _ = A * (G * A * (Gs.map fun G => G * A).prod) := by simp only [mul_assoc]
  have hmap : toCMat (((List.finRange (D + 1)).map (fun j =>
      exp (dt • (spinH l β - (β / 2) • ∑ e ∈ U j, FSM.T (CD.perm l [e]))))).prod) =
    (((List.finRange (D + 1)).map fun j => Gmat j).map (fun G => A * G)).prod := by
    unfold toCMat
    rw [map_list_prod, List.map_map, List.map_map]
    congr 1; refine List.map_congr_left fun j _ => ?_
    dsimp only [Function.comp_apply, Gmat, A]
    change toCMat (exp (dt • (spinH l β - (β / 2) • ∑ e ∈ U j, FSM.T (CD.perm l [e])))) = _
    rw [toCMat_exp, show toCMat (dt • (spinH l β - (β / 2) • ∑ e ∈ U j, FSM.T (CD.perm l [e]))) =
        (dt : ℂ) • (H - HBc j) by
      rw [← hHB_eq]; ext u v; simp [toCMat, H, Matrix.map_apply]]
    change exp ((dt : ℂ) • (H - HBc j)) =
      A * (Ainv * exp ((dt : ℂ) • (H - HBc j)))
    rw [← mul_assoc, hAA, one_mul]
  rw [hmap]
  calc trace (((List.finRange (D + 1)).map fun j => Gmat j).map (fun G => A * G)).prod
      = trace ((((List.finRange (D + 1)).map fun j => Gmat j).map (fun G => A * G)).prod *
          (A * Ainv)) := by rw [hAA, mul_one]
    _ = trace (((((List.finRange (D + 1)).map fun j => Gmat j).map (fun G => A * G)).prod * A) *
          Ainv) := by rw [mul_assoc]
    _ = trace ((A * (((List.finRange (D + 1)).map fun j => Gmat j).map (fun G => G * A)).prod) *
          Ainv) := by rw [hshift]
    _ = trace (Ainv * (A * (((List.finRange (D + 1)).map fun j => Gmat j).map
          (fun G => G * A)).prod)) := trace_mul_comm _ _
    _ = trace (((List.finRange (D + 1)).map fun j => Gmat j).map (fun G => G * A)).prod := by
          rw [← mul_assoc, hAA', one_mul]
    _ = trace (((List.finRange (D + 1)).map fun j => (Gmat j, (dt : ℂ))).map
          (fun p : CMat (X l → Bool) × ℂ => p.1 * exp (p.2 • toCMat (spinH l β)))).prod := by
          rw [List.map_map, List.map_map]; rfl

private lemma missProd_G_norm (β : ℝ) (hb : 0 < β) (D : ℕ) (hD : 48 * β ≤ (D + 1 : ℝ))
    (U : Fin (D + 1) → Finset (Z × Z)) (l : ℕ) (j : Fin (D + 1)) :
    let dt : ℝ := 1 / ((D + 1 : ℕ) : ℝ)
    let HBc : CMat (X l → Bool) := ∑ e ∈ U j, ((β / 2 : ℝ) : ℂ) • wordOp l [e]
    let sMax : ℕ := Finset.univ.sup fun k : Fin (D + 1) =>
      ((U k).biUnion fun e => {e.1, e.2}).card + (U k).card + 1
    ‖exp ((-(dt : ℂ)) • toCMat (spinH l β)) * exp ((dt : ℂ) • (toCMat (spinH l β) - HBc))‖ ≤
      2 * (2 : ℝ) ^ sMax + 1 := by
  intro dt HBc sMax
  have hdt0 : 0 ≤ dt := by positivity
  have hdt1 : 48 * β * dt ≤ 1 := by
    dsimp [dt]; rw [mul_one_div, div_le_one (by positivity)]; push_cast; exact hD
  let H := toCMat (spinH l β)
  let BV := (U j).biUnion fun e => {e.1, e.2}
  let s₀ := BV.card + (U j).card + 1
  let R : ℕ → CMat (X l → Bool) := Nat.rec 1 (fun _ X => (X * H - H * X) - X * HBc)
  have hhs := dyson_hasSum H HBc (dt : ℂ)
  have hterm (k : ℕ) :
      ‖((dt : ℂ) ^ k / (k.factorial : ℂ)) • R k‖ ≤ (2 : ℝ) ^ s₀ * ((1 : ℝ) / 2) ^ k := by
    rw [norm_smul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdt0,
      Complex.norm_natCast]
    have h12 : 12 * β * dt ≤ 1 / 4 := by linarith
    calc dt ^ k / (k.factorial : ℝ) * ‖R k‖
        ≤ dt ^ k / (k.factorial : ℝ) *
            ((12 * β) ^ k * ∏ r ∈ Finset.range k, ((BV.card + (U j).card + 1 + r : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (norm_dyson_iter_le l β hb (U j) k) (by positivity)
      _ = (12 * β * dt) ^ k *
            ((∏ r ∈ Finset.range k, ((s₀ + r : ℕ) : ℝ)) / (k.factorial : ℝ)) := by
          rw [mul_pow]; dsimp [s₀]; push_cast; ring
      _ ≤ ((1 : ℝ) / 4) ^ k * (2 : ℝ) ^ (s₀ + k) := by
          have hrf := rising_div_fact_le s₀ k
          have hpeq : (∏ r ∈ Finset.range k, ((s₀ + r : ℕ) : ℝ)) =
              ∏ r ∈ Finset.range k, ((s₀ : ℝ) + (r : ℝ)) :=
            Finset.prod_congr rfl fun _ _ => by push_cast; rfl
          rw [hpeq]
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) h12 k) hrf (by positivity) (by positivity)
      _ = (2 : ℝ) ^ s₀ * ((1 : ℝ) / 2) ^ k := by
          rw [pow_add]
          calc ((1 : ℝ) / 4) ^ k * (2 ^ s₀ * 2 ^ k)
              = 2 ^ s₀ * (((1 : ℝ) / 4) * 2) ^ k := by rw [mul_pow]; ring
            _ = 2 ^ s₀ * ((1 : ℝ) / 2) ^ k := by norm_num
  have hgeom : HasSum (fun k : ℕ => (2 : ℝ) ^ s₀ * ((1 : ℝ) / 2) ^ k) (2 * (2 : ℝ) ^ s₀) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left
      ((2 : ℝ) ^ s₀)
    convert h using 1; ring
  have hs_le : s₀ ≤ sMax := Finset.le_sup (f := fun k : Fin (D + 1) =>
    ((U k).biUnion fun e => {e.1, e.2}).card + (U k).card + 1) (Finset.mem_univ j)
  have hle : ‖exp ((-(dt : ℂ)) • H) * exp ((dt : ℂ) • (H - HBc))‖ ≤ 2 * (2 : ℝ) ^ s₀ := by
    rw [← hhs.tsum_eq]
    exact (norm_tsum_le_tsum_norm hhs.summable.norm).trans
      ((hhs.summable.norm.tsum_le_tsum hterm hgeom.summable).trans_eq hgeom.tsum_eq)
  have hp : (2 : ℝ) ^ s₀ ≤ (2 : ℝ) ^ sMax := pow_le_pow_right₀ (by norm_num) hs_le
  linarith

private lemma missProd_cyc_diff (β : ℝ) (l : ℕ) (dt B η : ℝ)
    (hdt0 : 0 ≤ dt) (hB_ge : 1 ≤ B) (hη0 : 0 ≤ η)
    (L1 L2 : List (CMat (X l → Bool)))
    (hlen : L1.length = L2.length) (hB1 : ∀ A ∈ L1, ‖A‖ ≤ B)
    (hB2 : ∀ A ∈ L2, ‖A‖ ≤ B) (hd : ∀ i (hi : i < L1.length), ‖L1[i] - L2[i]'(hlen ▸ hi)‖ ≤ η)
    (hsum : L1.length * dt = 1) :
    ‖trace (cyclicProd (toCMat (spinH l β)) (L1.map fun A => (A, (dt : ℂ)))) /
        trace (exp (toCMat (spinH l β))) -
      trace (cyclicProd (toCMat (spinH l β)) (L2.map fun A => (A, (dt : ℂ)))) /
        trace (exp (toCMat (spinH l β)))‖ ≤
      (L1.length : ℝ) * B ^ (L1.length - 1) * η := by
  have hlist_prod_bd (xs : List (CMat (X l → Bool))) (hxs : ∀ A ∈ xs, ‖A‖ ≤ B) :
      (xs.map fun A => ‖A‖).prod ≤ B ^ xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ihx =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      exact mul_le_mul (hxs x (List.mem_cons_self ..))
        (ihx fun y hy => hxs y (List.mem_cons_of_mem _ hy))
        (List.prod_nonneg fun r hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact norm_nonneg _)
        (by linarith)
  have htele (pre r1 r2 : List (CMat (X l → Bool)))
      (hlr : r1.length = r2.length)
      (hBp : ∀ A ∈ pre, ‖A‖ ≤ B) (hBr1 : ∀ A ∈ r1, ‖A‖ ≤ B) (hBr2 : ∀ A ∈ r2, ‖A‖ ≤ B)
      (hdr : ∀ i (hi : i < r1.length), ‖r1[i] - r2[i]'(hlr ▸ hi)‖ ≤ η)
      (hpre_sum : (pre.length + r1.length : ℝ) * dt = 1) :
      ‖trace (cyclicProd (toCMat (spinH l β)) ((pre ++ r1).map fun A => (A, (dt : ℂ)))) /
          trace (exp (toCMat (spinH l β))) -
        trace (cyclicProd (toCMat (spinH l β)) ((pre ++ r2).map fun A => (A, (dt : ℂ)))) /
          trace (exp (toCMat (spinH l β)))‖ ≤
        (r1.length : ℝ) * B ^ (pre.length + r1.length - 1) * η := by
    induction r1 generalizing pre r2 with
    | nil =>
      have : r2 = [] := List.eq_nil_of_length_eq_zero hlr.symm
      subst this; simp
    | cons a as ih =>
      cases r2 with
      | nil => simp at hlr
      | cons b bs =>
        simp only [List.length_cons] at hlr hpre_sum ⊢
        have hmid1 :
            trace (cyclicProd (toCMat (spinH l β)) ((pre ++ a :: as).map fun A => (A, (dt : ℂ)))) /
                trace (exp (toCMat (spinH l β))) -
              trace (cyclicProd (toCMat (spinH l β)) ((pre ++ b :: as).map fun A => (A, (dt : ℂ)))) /
                trace (exp (toCMat (spinH l β))) =
            trace (cyclicProd (toCMat (spinH l β)) ((pre ++ (a - b) :: as).map fun A => (A, (dt : ℂ)))) /
              trace (exp (toCMat (spinH l β))) := by
          rw [← sub_div]; congr 1
          simp only [cyclicProd, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
            ← Matrix.trace_sub, sub_mul, mul_sub]
        have hstep1 :
            ‖trace (cyclicProd (toCMat (spinH l β)) ((pre ++ a :: as).map fun A => (A, (dt : ℂ)))) /
                trace (exp (toCMat (spinH l β))) -
              trace (cyclicProd (toCMat (spinH l β)) ((pre ++ b :: as).map fun A => (A, (dt : ℂ)))) /
                trace (exp (toCMat (spinH l β)))‖ ≤
              B ^ (pre.length + as.length) * η := by
          rw [hmid1]
          have hmb := multi_time_bound (spinH_symm l β)
            ((pre ++ (a - b) :: as).map fun A => (A, (dt : ℂ)))
            (fun p hp => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; exact hdt0)
            (by
              rw [List.map_map]
              simp only [Function.comp_def, List.map_const', List.sum_replicate, nsmul_eq_mul,
                List.length_append, List.length_cons, Nat.cast_add, Nat.cast_one, Complex.ofReal_re]
              push_cast at hpre_sum ⊢; linarith)
          refine hmb.trans ?_
          rw [List.map_map]
          simp only [Function.comp_def, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
          have hp_bd := hlist_prod_bd pre hBp
          have has_bd := hlist_prod_bd as fun y hy => hBr1 y (List.mem_cons_of_mem _ hy)
          have hab_bd : ‖a - b‖ ≤ η := by
            simpa only [List.getElem_cons_zero] using hdr 0 (Nat.zero_lt_succ _)
          calc (pre.map fun A => ‖A‖).prod * (‖a - b‖ * (as.map fun A => ‖A‖).prod)
              ≤ B ^ pre.length * (η * B ^ as.length) :=
                mul_le_mul hp_bd
                  (mul_le_mul hab_bd has_bd
                    (List.prod_nonneg fun r hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact norm_nonneg _)
                    hη0)
                  (mul_nonneg (norm_nonneg _) (List.prod_nonneg fun r hr => by
                    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact norm_nonneg _))
                  (by positivity)
            _ = B ^ (pre.length + as.length) * η := by rw [pow_add]; ring
        have hstep2 := ih (pre ++ [b]) bs (by omega)
          (fun x hx => by
            rcases List.mem_append.mp hx with h1 | h2
            · exact hBp x h1
            · simp at h2; subst h2; exact hBr2 x (List.mem_cons_self ..))
          (fun x hx => hBr1 x (List.mem_cons_of_mem _ hx))
          (fun x hx => hBr2 x (List.mem_cons_of_mem _ hx))
          (fun i hi => by
            have := hdr (i + 1) (Nat.succ_lt_succ hi)
            simpa using this)
          (by simp only [List.length_append, List.length_singleton]; push_cast at hpre_sum ⊢; ring_nf at hpre_sum ⊢; linarith)
        rw [show (pre ++ [b]) ++ as = pre ++ b :: as by simp [List.append_assoc],
            show (pre ++ [b]) ++ bs = pre ++ b :: bs by simp [List.append_assoc]] at hstep2
        calc _ ≤ ‖trace (cyclicProd (toCMat (spinH l β)) ((pre ++ a :: as).map fun A => (A, (dt : ℂ)))) /
                  trace (exp (toCMat (spinH l β))) -
                trace (cyclicProd (toCMat (spinH l β)) ((pre ++ b :: as).map fun A => (A, (dt : ℂ)))) /
                  trace (exp (toCMat (spinH l β)))‖ +
              ‖trace (cyclicProd (toCMat (spinH l β)) ((pre ++ b :: as).map fun A => (A, (dt : ℂ)))) /
                  trace (exp (toCMat (spinH l β))) -
                trace (cyclicProd (toCMat (spinH l β)) ((pre ++ b :: bs).map fun A => (A, (dt : ℂ)))) /
                  trace (exp (toCMat (spinH l β)))‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ B ^ (pre.length + as.length) * η +
              (as.length : ℝ) * B ^ ((pre ++ [b]).length + as.length - 1) * η := add_le_add hstep1 hstep2
          _ = ((as.length : ℝ) + 1) * B ^ (pre.length + (as.length + 1) - 1) * η := by
              simp only [List.length_append, List.length_singleton]
              have he1 : pre.length + 1 + as.length - 1 = pre.length + as.length := by omega
              have he2 : pre.length + (as.length + 1) - 1 = pre.length + as.length := by omega
              rw [he1, he2]; ring
          _ = ((as.length + 1 : ℕ) : ℝ) * B ^ (pre.length + (as.length + 1) - 1) * η := by
              push_cast; ring
  simpa using htele [] L1 L2 hlen (by simp) hB1 hB2 hd (by simpa using hsum)

private lemma cyclicProd_finRange_succ {α : Type} [Fintype α] [DecidableEq α]
    (H : CMat α) (z : ℂ) (n : ℕ) (f : Fin (n + 1) → CMat α) :
    cyclicProd H ((List.finRange (n + 1)).map fun k => (f k, z)) =
      (f 0 * exp (z • H)) * cyclicProd H ((List.finRange n).map fun k => (f k.succ, z)) := by
  dsimp only [cyclicProd]
  rw [List.finRange_succ, List.map_cons, List.map_cons, List.prod_cons, List.map_map, List.map_map]
  simp only [List.map_map, Function.comp_def]

private lemma cyc_expand_gen {α : Type} [Fintype α] [DecidableEq α] {D : ℕ}
    (H : CMat α) (z : ℂ) (term : Fin (D + 1) → List (ℂ × CMat α)) :
    cyclicProd H ((List.finRange (D + 1)).map fun j =>
        (((term j).map fun q => q.1 • q.2).sum, z)) =
      ∑ idx : ∀ j : Fin (D + 1), Fin (term j).length,
        (∏ j : Fin (D + 1), ((term j)[(idx j).val]'(idx j).isLt).1) •
          cyclicProd H ((List.finRange (D + 1)).map fun j =>
            (((term j)[(idx j).val]'(idx j).isLt).2, z)) := by
  have hsum_j (j : Fin (D + 1)) :
      ((term j).map fun q => q.1 • q.2).sum = ∑ i : Fin (term j).length,
        ((term j)[i.val]'i.isLt).1 • ((term j)[i.val]'i.isLt).2 := by
    rw [← List.sum_ofFn]; congr 1
    apply List.ext_getElem <;> simp
  have haux : ∀ (n : ℕ) (S : Fin n → Fin (D + 1)),
      cyclicProd H ((List.finRange n).map fun k =>
        (((term (S k)).map fun q => q.1 • q.2).sum, z)) =
      ∑ idx : (k : Fin n) → Fin (term (S k)).length,
        (∏ k : Fin n, ((term (S k))[(idx k).val]'(idx k).isLt).1) •
          cyclicProd H ((List.finRange n).map fun k =>
            (((term (S k))[(idx k).val]'(idx k).isLt).2, z)) := by
    intro n
    induction n with
    | zero =>
      intro S
      simp [cyclicProd]
    | succ n ih =>
      intro S
      rw [cyclicProd_finRange_succ H z n (fun k => ((term (S k)).map fun q => q.1 • q.2).sum),
        hsum_j (S 0), ih (fun k => S k.succ), Finset.sum_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      let e : ((k : Fin (n + 1)) → Fin (term (S k)).length) ≃
          Fin (term (S 0)).length × ((k : Fin n) → Fin (term (S k.succ)).length) :=
        { toFun := fun g => (g 0, fun k => g k.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun g => funext fun k => Fin.cases rfl (fun _ => rfl) k
          right_inv := fun ⟨_, _⟩ => rfl }
      conv_rhs => rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => ?_
      rw [cyclicProd_finRange_succ H z n
        (fun k => ((term (S k))[(e.symm (i, g) k).val]'(e.symm (i, g) k).isLt).2)]
      simp only [e, Equiv.coe_fn_symm_mk, Fin.cons_zero, Fin.cons_succ,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Fin.prod_univ_succ]
      rw [mul_comm]
  exact haux (D + 1) id

private lemma missProd_cyc_expand (β : ℝ) (D : ℕ) (dt : ℝ)
    (termList : Fin (D + 1) → List (ℂ × Word)) (l : ℕ) :
    let Idx := ∀ j : Fin (D + 1), Fin (termList j).length
    let coeff (idx : Idx) : ℂ := ∏ j : Fin (D + 1), ((termList j)[(idx j).val]'(idx j).isLt).1
    let wordOf (idx : Idx) : Fin (D + 1) → Word := fun j => ((termList j)[(idx j).val]'(idx j).isLt).2
    cyclicProd (toCMat (spinH l β)) ((List.finRange (D + 1)).map fun j => (evalWS l (termList j), (dt : ℂ))) =
      ∑ idx : Idx, coeff idx •
        cyclicProd (toCMat (spinH l β))
          ((List.finRange (D + 1)).map fun j => (wordOp l (wordOf idx j), (dt : ℂ))) := by
  intro Idx coeff wordOf
  let term : Fin (D + 1) → List (ℂ × CMat (X l → Bool)) :=
    fun j => (termList j).map fun q => (q.1, wordOp l q.2)
  have hgen := cyc_expand_gen (toCMat (spinH l β)) (dt : ℂ) term
  have hlen (j : Fin (D + 1)) : (term j).length = (termList j).length := List.length_map _
  have heval (j : Fin (D + 1)) : ((term j).map fun q => q.1 • q.2).sum = evalWS l (termList j) := by
    simp only [term, evalWS, List.map_map, Function.comp_def]
  simp_rw [heval] at hgen
  rw [hgen]
  let e : (∀ j : Fin (D + 1), Fin (term j).length) ≃ Idx :=
    Equiv.piCongrRight fun j => finCongr (hlen j)
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun idx _ => ?_
  have hget (j : Fin (D + 1)) :
      (term j)[(e.symm idx j).val]'(e.symm idx j).isLt =
      (((termList j)[(idx j).val]'(idx j).isLt).1, wordOp l ((termList j)[(idx j).val]'(idx j).isLt).2) := by
    simp only [term, e, Equiv.piCongrRight, Equiv.coe_fn_symm_mk, List.getElem_map]
    rfl
  dsimp only [coeff, wordOf]
  congr 1
  · exact Finset.prod_congr rfl fun j _ => congrArg Prod.fst (hget j)
  · congr 1; apply List.ext_getElem <;> simp [hget]

private lemma multi_time_word_cauchy (β : ℝ) (hb : 0 < β) (D : ℕ)
    (w : Fin (D + 1) → Word) (η' : ℝ) (hη' : 0 < η') :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ‖trace (cyclicProd (toCMat (spinH m β))
          ((List.finRange (D + 1)).map fun j => (wordOp m (w j), (((1 : ℝ) / ((D + 1 : ℕ) : ℝ)) : ℂ)))) /
        trace (exp (toCMat (spinH m β))) -
        trace (cyclicProd (toCMat (spinH n β))
          ((List.finRange (D + 1)).map fun j => (wordOp n (w j), (((1 : ℝ) / ((D + 1 : ℕ) : ℝ)) : ℂ)))) /
        trace (exp (toCMat (spinH n β)))‖ ≤ η' := by
  obtain ⟨a, ha⟩ := multi_time_word_limit β hb D w
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha.cauchySeq η' hη'
  exact ⟨N, fun m hm n hn => by rw [← dist_eq_norm]; exact (hN m hm n hn).le⟩

private lemma missProd_mkG_eq (β dt : ℝ) (U : Finset (Z × Z)) (K l : ℕ) :
    evalWS l ((List.range K).flatMap fun k =>
      (dysonW β U k).map fun q => (((dt : ℂ) ^ k / (k.factorial : ℂ)) * q.1, q.2)) =
    ∑ k ∈ Finset.range K, ((dt : ℂ) ^ k / (k.factorial : ℂ)) • evalWS l (dysonW β U k) := by
  have aux (R : List ℕ) :
      evalWS l (R.flatMap fun k =>
        (dysonW β U k).map fun q => (((dt : ℂ) ^ k / (k.factorial : ℂ)) * q.1, q.2)) =
      (R.map fun k => ((dt : ℂ) ^ k / (k.factorial : ℂ)) • evalWS l (dysonW β U k)).sum := by
    induction R with
    | nil => simp [evalWS]
    | cons k ks ihR =>
      simp only [List.flatMap_cons, evalWS_append, List.map_cons, List.sum_cons, ihR]
      congr 1
      generalize dysonW β U k = W
      induction W with
      | nil => simp [evalWS]
      | cons q qs ihW =>
        simp only [List.map_cons, evalWS, List.sum_cons, smul_add, mul_smul] at ihW ⊢
        rw [ihW]
  rw [aux]
  induction K with
  | zero => simp
  | succ m ihm =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ihm, Finset.sum_range_succ]

private lemma missProd_approx_bd (β : ℝ) (D : ℕ) (dt B η ε : ℝ)
    (hdt0 : 0 ≤ dt) (hB_ge : 1 ≤ B) (hη_pos : 0 < η) (hη1 : η ≤ 1)
    (hη2 : η ≤ ε / (4 * ((D + 1 : ℕ) : ℝ) * B ^ D))
    (hdt_sum : ((D + 1 : ℕ) : ℝ) * dt = 1)
    (l : ℕ) (G1 G2 : Fin (D + 1) → CMat (X l → Bool))
    (hG1 : ∀ j, ‖G1 j‖ ≤ B - 1) (hdiff_j : ∀ j, ‖G1 j - G2 j‖ ≤ η) :
    ‖trace (cyclicProd (toCMat (spinH l β)) ((List.finRange (D + 1)).map fun j => (G1 j, (dt : ℂ)))) /
        trace (exp (toCMat (spinH l β))) -
      trace (cyclicProd (toCMat (spinH l β)) ((List.finRange (D + 1)).map fun j => (G2 j, (dt : ℂ)))) /
        trace (exp (toCMat (spinH l β)))‖ ≤ ε / 4 := by
  have hdiff := missProd_cyc_diff β l dt B η hdt0 hB_ge hη_pos.le
    ((List.finRange (D + 1)).map G1) ((List.finRange (D + 1)).map G2) (by simp)
    (fun A hA => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hA; linarith [hG1 j])
    (fun A hA => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hA
      have h1 := hdiff_j j; have h2 := hG1 j
      have h3 := norm_sub_norm_le (G2 j) (G1 j); rw [norm_sub_rev] at h3; linarith)
    (fun i hi => by
      have hi' : i < D + 1 := by simpa using hi
      simpa [hi'] using hdiff_j ⟨i, hi'⟩)
    (by simpa using hdt_sum)
  have heq1 : ((List.finRange (D + 1)).map G1).map (fun A => (A, (dt : ℂ))) =
      (List.finRange (D + 1)).map fun j => (G1 j, (dt : ℂ)) := by rw [List.map_map]; rfl
  have heq2 : ((List.finRange (D + 1)).map G2).map (fun A => (A, (dt : ℂ))) =
      (List.finRange (D + 1)).map fun j => (G2 j, (dt : ℂ)) := by rw [List.map_map]; rfl
  rw [heq1, heq2] at hdiff
  refine hdiff.trans ?_
  simp only [List.length_map, List.length_finRange, Nat.add_sub_cancel]
  have hpos : 0 < ((D + 1 : ℕ) : ℝ) * B ^ D := by positivity
  calc ((D + 1 : ℕ) : ℝ) * B ^ D * η
      ≤ ((D + 1 : ℕ) : ℝ) * B ^ D * (ε / (4 * ((D + 1 : ℕ) : ℝ) * B ^ D)) :=
        mul_le_mul_of_nonneg_left hη2 hpos.le
    _ = ε / 4 := by field_simp [hpos.ne']

private lemma missProd_hmid_gen (β : ℝ) (D : ℕ) (dt : ℝ)
    (termList : Fin (D + 1) → List (ℂ × Word)) (ε : ℝ) (hε : 0 < ε)
    (hC : ∀ (w : Fin (D + 1) → Word) (η' : ℝ), 0 < η' → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ‖trace (cyclicProd (toCMat (spinH m β))
          ((List.finRange (D + 1)).map fun j => (wordOp m (w j), (dt : ℂ)))) /
        trace (exp (toCMat (spinH m β))) -
        trace (cyclicProd (toCMat (spinH n β))
          ((List.finRange (D + 1)).map fun j => (wordOp n (w j), (dt : ℂ)))) /
        trace (exp (toCMat (spinH n β)))‖ ≤ η') :
    ∃ N2 : ℕ, ∀ m ≥ N2, ∀ n ≥ N2,
      ‖trace (cyclicProd (toCMat (spinH m β))
          ((List.finRange (D + 1)).map fun j => (evalWS m (termList j), (dt : ℂ)))) /
        trace (exp (toCMat (spinH m β))) -
        trace (cyclicProd (toCMat (spinH n β))
          ((List.finRange (D + 1)).map fun j => (evalWS n (termList j), (dt : ℂ)))) /
        trace (exp (toCMat (spinH n β)))‖ ≤ ε / 2 := by
  let Idx := ∀ j : Fin (D + 1), Fin (termList j).length
  let coeff (idx : Idx) : ℂ := ∏ j : Fin (D + 1), ((termList j)[(idx j).val]'(idx j).isLt).1
  let wordOf (idx : Idx) : Fin (D + 1) → Word := fun j => ((termList j)[(idx j).val]'(idx j).isLt).2
  let Ctot : ℝ := ∑ idx : Idx, ‖coeff idx‖
  have hCtot_nn : 0 ≤ Ctot := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let η' : ℝ := ε / (2 * (Ctot + 1))
  have hη'_pos : 0 < η' := by positivity
  choose Nidx hNidx using fun idx : Idx => hC (wordOf idx) η' hη'_pos
  refine ⟨Finset.univ.sup Nidx, fun m hm n hn => ?_⟩
  have hfA_eq (l : ℕ) :
      trace (cyclicProd (toCMat (spinH l β))
          ((List.finRange (D + 1)).map fun j => (evalWS l (termList j), (dt : ℂ)))) /
        trace (exp (toCMat (spinH l β))) =
      ∑ idx : Idx, coeff idx *
        (trace (cyclicProd (toCMat (spinH l β))
          ((List.finRange (D + 1)).map fun j => (wordOp l (wordOf idx j), (dt : ℂ)))) /
        trace (exp (toCMat (spinH l β)))) := by
    rw [missProd_cyc_expand β D dt termList l, Matrix.trace_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun idx _ => by
      rw [Matrix.trace_smul, smul_eq_mul, mul_div_assoc]
  rw [hfA_eq m, hfA_eq n, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ idx : Idx, ‖coeff idx * _ - coeff idx * _‖
      ≤ ∑ idx : Idx, ‖coeff idx‖ * η' := Finset.sum_le_sum fun idx _ => by
        rw [← mul_sub, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hle : Nidx idx ≤ Finset.univ.sup Nidx :=
          Finset.le_sup (f := Nidx) (Finset.mem_univ idx)
        exact hNidx idx m (hle.trans hm) n (hle.trans hn)
    _ = Ctot * η' := by rw [← Finset.sum_mul]
    _ ≤ (Ctot + 1) * η' := mul_le_mul_of_nonneg_right (by linarith) hη'_pos.le
    _ = ε / 2 := by dsimp [η']; field_simp [show (Ctot + 1 : ℝ) ≠ 0 by linarith]

private lemma missProd_cauchy_step (β : ℝ) (hb : 0 < β) (D : ℕ) (dt B ε : ℝ)
    (U : Fin (D + 1) → Finset (Z × Z))
    (hdt0 : 0 ≤ dt) (hdt1 : 48 * β * dt ≤ 1) (hdt_sum : ((D + 1 : ℕ) : ℝ) * dt = 1)
    (hB_ge : 1 ≤ B) (hε : 0 < ε)
    (hG_norm : ∀ (l : ℕ) (j : Fin (D + 1)),
      ‖exp ((-(dt : ℂ)) • toCMat (spinH l β)) *
        exp ((dt : ℂ) • (toCMat (spinH l β) - ∑ e ∈ U j, ((β / 2 : ℝ) : ℂ) • wordOp l [e]))‖ ≤ B - 1)
    (hC : ∀ (w : Fin (D + 1) → Word) (η' : ℝ), 0 < η' → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ‖trace (cyclicProd (toCMat (spinH m β))
          ((List.finRange (D + 1)).map fun j => (wordOp m (w j), (dt : ℂ)))) /
        trace (exp (toCMat (spinH m β))) -
        trace (cyclicProd (toCMat (spinH n β))
          ((List.finRange (D + 1)).map fun j => (wordOp n (w j), (dt : ℂ)))) /
        trace (exp (toCMat (spinH n β)))‖ ≤ η') :
    let Gmat (l : ℕ) (j : Fin (D + 1)) : CMat (X l → Bool) :=
      exp ((-(dt : ℂ)) • toCMat (spinH l β)) *
        exp ((dt : ℂ) • (toCMat (spinH l β) - ∑ e ∈ U j, ((β / 2 : ℝ) : ℂ) • wordOp l [e]))
    let f (l : ℕ) : ℂ :=
      trace (cyclicProd (toCMat (spinH l β))
        ((List.finRange (D + 1)).map fun j => (Gmat l j, (dt : ℂ)))) /
      trace (exp (toCMat (spinH l β)))
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, dist (f m) (f n) < ε := by
  intro Gmat f
  let η : ℝ := min 1 (ε / (4 * ((D + 1 : ℕ) : ℝ) * B ^ D))
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  choose K hK using fun j : Fin (D + 1) => dyson_tsum_approx β hb (U j) hdt0 hdt1 hη_pos
  let termList (j : Fin (D + 1)) : List (ℂ × Word) :=
    (List.range (K j)).flatMap fun k =>
      (dysonW β (U j) k).map fun q => (((dt : ℂ) ^ k / (k.factorial : ℂ)) * q.1, q.2)
  let mkG (l : ℕ) (j : Fin (D + 1)) : CMat (X l → Bool) := evalWS l (termList j)
  obtain ⟨N2, hN2⟩ := missProd_hmid_gen β D dt termList (ε / 2) (half_pos hε) hC
  have hK_ev : ∀ᶠ l : ℕ in atTop, ∀ j : Fin (D + 1), ‖Gmat l j - mkG l j‖ ≤ η := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [hK j] with l hl
    rw [show mkG l j = ∑ k ∈ Finset.range (K j),
        ((dt : ℂ) ^ k / (k.factorial : ℂ)) • evalWS l (dysonW β (U j) k) from
      missProd_mkG_eq β dt (U j) (K j) l]
    exact hl
  obtain ⟨NK, hNK⟩ := Filter.eventually_atTop.mp hK_ev
  refine ⟨max NK N2, fun m hm n hn => ?_⟩
  let fA (l : ℕ) : ℂ :=
    trace (cyclicProd (toCMat (spinH l β))
      ((List.finRange (D + 1)).map fun j => (mkG l j, (dt : ℂ)))) /
    trace (exp (toCMat (spinH l β)))
  have happrox (l : ℕ) (hl : NK ≤ l) : ‖f l - fA l‖ ≤ ε / 4 :=
    missProd_approx_bd β D dt B η ε hdt0 hB_ge hη_pos (min_le_left _ _) (min_le_right _ _)
      hdt_sum l (Gmat l) (mkG l) (hG_norm l) (hNK l hl)
  have hmid : ‖fA m - fA n‖ ≤ ε / 4 :=
    (hN2 m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)).trans_eq (by ring)
  rw [dist_eq_norm]
  have ha1 := happrox m ((le_max_left _ _).trans hm)
  have ha2 := happrox n ((le_max_left _ _).trans hn)
  rw [norm_sub_rev] at ha2
  calc ‖f m - f n‖ ≤ ‖f m - fA m‖ + ‖fA m - f n‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖f m - fA m‖ + (‖fA m - fA n‖ + ‖fA n - f n‖) := add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ ≤ ε / 4 + (ε / 4 + ε / 4) := add_le_add ha1 (add_le_add hmid ha2)
    _ < ε := by linarith

private def missProd_dt (D : ℕ) : ℝ := (1 : ℝ) / ((D + 1 : ℕ) : ℝ)

private def missProd_fC (β : ℝ) (D : ℕ) (U : Fin (D + 1) → Finset (Z × Z)) (l : ℕ) : ℂ :=
  let dt := missProd_dt D
  trace (cyclicProd (toCMat (spinH l β))
    ((List.finRange (D + 1)).map fun j =>
      (exp ((-(dt : ℂ)) • toCMat (spinH l β)) *
        exp ((dt : ℂ) • (toCMat (spinH l β) - ∑ e ∈ U j, ((β / 2 : ℝ) : ℂ) • wordOp l [e])),
       (dt : ℂ)))) /
  trace (exp (toCMat (spinH l β)))

private lemma missProd_G_bd (β : ℝ) (hb : 0 < β) (D : ℕ) (hD : 48 * β ≤ (D + 1 : ℝ))
    (U : Fin (D + 1) → Finset (Z × Z)) (l : ℕ) (j : Fin (D + 1)) :
    let sMax : ℕ := Finset.univ.sup fun k : Fin (D + 1) =>
      ((U k).biUnion fun e => {e.1, e.2}).card + (U k).card + 1
    let B : ℝ := 2 * (2 : ℝ) ^ sMax + 2
    ‖exp ((-(missProd_dt D : ℂ)) • toCMat (spinH l β)) *
      exp ((missProd_dt D : ℂ) • (toCMat (spinH l β) - ∑ e ∈ U j, ((β / 2 : ℝ) : ℂ) • wordOp l [e]))‖ ≤ B - 1 := by
  intro sMax B
  have hGn := missProd_G_norm β hb D hD U l j
  refine le_trans hGn (le_of_eq (by dsimp [B]; ring))

private lemma missProd_hC (β : ℝ) (hb : 0 < β) (D : ℕ) :
    ∀ (w : Fin (D + 1) → Word) (η' : ℝ), 0 < η' → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ‖trace (cyclicProd (toCMat (spinH m β))
          ((List.finRange (D + 1)).map fun j => (wordOp m (w j), (missProd_dt D : ℂ)))) /
        trace (exp (toCMat (spinH m β))) -
        trace (cyclicProd (toCMat (spinH n β))
          ((List.finRange (D + 1)).map fun j => (wordOp n (w j), (missProd_dt D : ℂ)))) /
        trace (exp (toCMat (spinH n β)))‖ ≤ η' := by
  intro w η' hη'
  have h := multi_time_word_cauchy β hb D w η' hη'
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun m hm n hn => ?_⟩
  have hmn := hN m hm n hn
  have hdt_eq : (missProd_dt D : ℂ) = (((1 : ℝ) / ((D + 1 : ℕ) : ℝ)) : ℂ) := by
    unfold missProd_dt; push_cast; rfl
  simp_rw [hdt_eq]
  convert hmn using 2

private lemma missProd_cauchy (β : ℝ) (hb : 0 < β) (D : ℕ) (hD : 48 * β ≤ (D + 1 : ℝ))
    (U : Fin (D + 1) → Finset (Z × Z)) :
    CauchySeq (missProd_fC β D U) := by
  have hdt0 : 0 ≤ missProd_dt D := by dsimp [missProd_dt]; positivity
  have hdt1 : 48 * β * missProd_dt D ≤ 1 := by
    dsimp [missProd_dt]; rw [mul_one_div, div_le_one (by positivity)]; push_cast; exact hD
  have hdt_sum : ((D + 1 : ℕ) : ℝ) * missProd_dt D = 1 := by dsimp [missProd_dt]; field_simp
  let sMax : ℕ := Finset.univ.sup fun j : Fin (D + 1) =>
    ((U j).biUnion fun e => {e.1, e.2}).card + (U j).card + 1
  let B : ℝ := 2 * (2 : ℝ) ^ sMax + 2
  have hB_ge : 1 ≤ B := by dsimp [B]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ sMax by positivity]
  have hstep := fun (ε : ℝ) (hε : 0 < ε) =>
    missProd_cauchy_step β hb D (missProd_dt D) B ε U hdt0 hdt1 hdt_sum hB_ge hε
      (missProd_G_bd β hb D hD U) (missProd_hC β hb D)
  exact Metric.cauchySeq_iff.mpr hstep

theorem missProd_trace_limit (β : ℝ) (hb : 0 < β) (D : ℕ) (hD : 48 * β ≤ (D + 1 : ℝ))
    (U : Fin (D + 1) → Finset (Z × Z)) :
    ∃ a : ℝ, Tendsto (fun l =>
      let dt : ℝ := 1 / ((D + 1 : ℕ) : ℝ)
      let H := spinH l β
      let HB := fun j : Fin (D + 1) => (β / 2) • ∑ e ∈ U j, FSM.T (CD.perm l [e])
      trace (((List.finRange (D + 1)).map (fun j => exp (dt • (H - HB j)))).prod) /
        part l β 0) atTop (𝓝 a) := by
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (missProd_cauchy β hb D hD U)
  refine ⟨a.re, ((Complex.continuous_re.tendsto a).comp ha).congr fun l => ?_⟩
  have hfeq := congrArg Complex.re (missProd_hf_eq β D U l)
  rw [← Complex.ofReal_div, Complex.ofReal_re] at hfeq
  exact hfeq.symm

end FinalLimits

end FCCC.MT
end
