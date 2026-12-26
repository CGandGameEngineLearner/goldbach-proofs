import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.SparseChaos1
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.RHBlock3

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical

/-- Balanced-coloring variant of `decoupled_chaos_Lp_full`: replaces global `Q` with per-color bound `Q_col`. -/
lemma decoupled_chaos_Lp_balanced_aux {E : Type*} [Fintype E] {q : E → ℝ}
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {l d m : ℕ} (hd1 : 1 ≤ d) (hdl : d ≤ l) (hm : 1 ≤ m)
    (χ : E → Fin l) {Q_col : ℝ} (hQ : 0 ≤ Q_col)
    (hcol : ∀ i : Fin l, ∑ e ∈ Finset.univ.filter (fun e => (χ e).val = i.val), q e ≤ Q_col)
    (c : (Fin d → E) → ℝ) {B : ℝ} (hB : 0 ≤ B) (hc : ∀ t : Fin d → E, |c t| ≤ B) :
    lpNorm q m (fun ω =>
      ∑ t : Fin d → E,
        if ∀ i : Fin d, (χ (t i)).val = i.val
        then c t * ∏ i : Fin d, etaE q (t i) ω else 0) ≤
      B * (8 * (Real.sqrt (2 * (m : ℝ) * Q_col) + 2 * (m : ℝ))) ^ d *
        (Fintype.card E : ℝ) ^ (((d - 1 : ℕ) : ℝ) / (2 * (m : ℝ))) := by
  induction d with
  | zero => omega
  | succ l' ih =>
    cases l' with
    | zero =>
      simp only [Nat.sub_self, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
      let S0 := Finset.univ.filter (fun e : E => (χ e).val = 0)
      have hrew : (fun ω : E → Bool => ∑ t : Fin 1 → E,
          if ∀ i : Fin 1, (χ (t i)).val = i.val then c t * ∏ i : Fin 1, etaE q (t i) ω else 0) =
          (fun ω => ∑ e : E, (if e ∈ S0 then c (fun _ => e) else 0) * etaE q e ω) := by
        funext ω
        rw [← Finset.sum_filter, show (∑ e : E, (if e ∈ S0 then c (fun _ => e) else 0) * etaE q e ω) =
          ∑ e ∈ S0, c (fun _ => e) * etaE q e ω by
          rw [← Finset.sum_subset (Finset.subset_univ S0) fun e _ hn => by simp [hn]]
          exact Finset.sum_congr rfl fun e he => by simp [he]]
        refine Finset.sum_bij (fun t _ => t 0) ?_ ?_ ?_ ?_
        · intro t ht; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2 0⟩
        · intro t1 _ t2 _ h; funext i; fin_cases i; exact h
        · intro e he
          exact ⟨fun _ => e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun i => by fin_cases i; exact (Finset.mem_filter.mp he).2⟩, rfl⟩
        · intro t _; simp only [Fin.prod_univ_one]
          exact congrArg (· * _) (congrArg c (funext fun i => by fin_cases i; rfl))
      have hq0 : ∑ e ∈ S0, q e ≤ Q_col := hcol ⟨0, by omega⟩
      have hsq : ∑ e : E, q e * (if e ∈ S0 then c (fun _ => e) else 0) ^ 2 ≤ Q_col * B ^ 2 := by
        calc ∑ e : E, q e * (if e ∈ S0 then c (fun _ => e) else 0) ^ 2
            = ∑ e ∈ S0, q e * (c (fun _ => e)) ^ 2 := by
              rw [← Finset.sum_subset (Finset.subset_univ S0) fun e _ hn => by simp [hn]]
              exact Finset.sum_congr rfl fun e he => by simp [he]
          _ ≤ ∑ e ∈ S0, q e * B ^ 2 := Finset.sum_le_sum fun e _ =>
              mul_le_mul_of_nonneg_left (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc _) 2) (hq e).1
          _ = (∑ e ∈ S0, q e) * B ^ 2 := (Finset.sum_mul _ _ _).symm
          _ ≤ Q_col * B ^ 2 := mul_le_mul_of_nonneg_right hq0 (sq_nonneg B)
      have hlp := probE_bernstein_Lp hq (fun e : E => if e ∈ S0 then c (fun _ => e) else 0) hB
        (fun e => by split_ifs; exact hc _; simp [hB]) (mul_nonneg hQ (sq_nonneg B)) hsq hm
      change lpNorm q m _ ≤ _; rw [hrew]
      refine hlp.trans_eq ?_
      rw [show 2 * (m : ℝ) * (Q_col * B ^ 2) = (2 * (m : ℝ) * Q_col) * B ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hB]; ring
    | succ k =>
      have hk1_le : k + 1 ≤ l := by omega
      let p : E → Prop := fun e => (χ e).val = k + 1
      let last : Fin (k + 2) := Fin.last (k + 1)
      let snocE : (Fin (k + 1) → E) → E → (Fin (k + 2) → E) := fun t' e => Fin.snoc (α := fun _ => E) t' e
      let Y : E → (E → Bool) → ℝ := fun e0 ω =>
        ∑ t' : Fin (k + 1) → E,
          if ∀ i : Fin (k + 1), (χ (t' i)).val = i.val
          then c (snocE t' e0) * ∏ i : Fin (k + 1), etaE q (t' i) ω else 0
      have hY_ind : ∀ e0 ω e bv, p e → Y e0 (Function.update ω e bv) = Y e0 ω := fun e0 ω e bv hpe =>
        Finset.sum_congr rfl fun t' _ => by
          split_ifs with ht'
          · congr 1; refine Finset.prod_congr rfl fun i _ => ?_
            have hne : t' i ≠ e := fun heq => by have h1 := ht' i; rw [heq, hpe] at h1; omega
            simp [etaE, hne]
          · rfl
      have hsum_eq : ∀ ω,
          ∑ t : Fin (k + 2) → E,
            (if ∀ i : Fin (k + 2), (χ (t i)).val = i.val then c t * ∏ i : Fin (k + 2), etaE q (t i) ω else 0) =
          ∑ e ∈ Finset.univ.filter p, Y e ω * etaE q e ω := fun ω => by
        let eEquiv : (Fin (k + 2) → E) ≃ (Fin (k + 1) → E) × E :=
          { toFun := fun t => (Fin.init t, t last)
            invFun := fun pe => snocE pe.1 pe.2
            left_inv := fun t => Fin.snoc_init_self t
            right_inv := fun ⟨t', e⟩ => Prod.ext (by funext i; simp [snocE, Fin.init, Fin.snoc_castSucc])
              (Fin.snoc_last (α := fun _ => E) e t') }
        calc ∑ t : Fin (k + 2) → E, _
            = ∑ pe : (Fin (k + 1) → E) × E,
                (if ∀ i : Fin (k + 2), (χ (snocE pe.1 pe.2 i)).val = i.val
                 then c (snocE pe.1 pe.2) * ∏ i : Fin (k + 2), etaE q (snocE pe.1 pe.2 i) ω else 0) :=
              Fintype.sum_equiv eEquiv _ _ fun t => by
                have ht : Fin.snoc (α := fun _ => E) (Fin.init t) (t (Fin.last (k + 1))) = t := Fin.snoc_init_self t
                dsimp only [eEquiv, snocE, last, Equiv.coe_fn_mk]
                simp only [ht]
          _ = ∑ e : E, ∑ t' : Fin (k + 1) → E,
                (if ∀ i : Fin (k + 2), (χ (snocE t' e i)).val = i.val
                 then c (snocE t' e) * ∏ i : Fin (k + 2), etaE q (snocE t' e i) ω else 0) := by
              rw [Fintype.sum_prod_type, Finset.sum_comm]
          _ = ∑ e ∈ Finset.univ.filter p, Y e ω * etaE q e ω := by
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter p)) fun e _ hnp =>
                Finset.sum_eq_zero fun t' _ => ite_eq_right fun h => hnp
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ e, by simpa [last, snocE, Fin.snoc_last] using h last⟩)]
              refine Finset.sum_congr rfl fun e he => ?_
              have hpe : (χ e).val = k + 1 := (Finset.mem_filter.mp he).2
              dsimp only [Y]; rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun t' _ => ?_
              have hiff : (∀ i : Fin (k + 2), (χ (snocE t' e i)).val = i.val) ↔
                  (∀ i : Fin (k + 1), (χ (t' i)).val = i.val) :=
                ⟨fun h i => by simpa [snocE, Fin.snoc_castSucc] using h i.castSucc,
                 fun h i => Fin.lastCases (by simpa [last, snocE, Fin.snoc_last] using hpe)
                   (fun j => by simpa [snocE, Fin.snoc_castSucc] using h j) i⟩
              simp only [hiff]; split_ifs
              · rw [Fin.prod_univ_castSucc]; simp only [snocE, Fin.snoc_castSucc, Fin.snoc_last]; ring
              · simp
      have hY_bd : ∀ e0 : E, lpNorm q m (Y e0) ≤
          B * (8 * (Real.sqrt (2 * (m : ℝ) * Q_col) + 2 * (m : ℝ))) ^ (k + 1) *
            (Fintype.card E : ℝ) ^ (((k : ℕ) : ℝ) / (2 * (m : ℝ))) := fun e0 => by
        simpa [Nat.add_sub_cancel] using ih (by omega) hk1_le (fun t' => c (snocE t' e0)) (fun t' => hc _)
      simp_rw [hsum_eq]
      have hlin := lpNorm_indep_linear hq p id Y hY_ind hm hQ (by positivity) (hcol ⟨k + 1, by omega⟩) hY_bd
      refine hlin.trans_eq ?_
      rw [show k + 2 - 1 = k + 1 by omega, pow_succ,
        show ((k + 1 : ℕ) : ℝ) / (2 * (m : ℝ)) = 1 / (2 * (m : ℝ)) + ((k : ℕ) : ℝ) / (2 * (m : ℝ)) by push_cast; ring,
        Real.rpow_add_of_nonneg (Nat.cast_nonneg _) (by positivity) (by positivity)]
      ring

private lemma bernstein_col_bad {E : Type*} [Fintype E] {q : E → ℝ} {l : ℕ}
    (hl : 1 ≤ l) (hq_nn : ∀ e, 0 ≤ q e) {Q q_max : ℝ} (hQ_pos : 0 < Q) (hqm_pos : 0 < q_max)
    (hsum_q : ∑ e : E, q e ≤ Q) (hq_le : ∀ e, q e ≤ q_max) :
    ((Finset.univ.filter (fun χ : E → Fin l => ∃ i : Fin l, 2 * Q / (l : ℝ) <
        ∑ e ∈ Finset.univ.filter (fun e => χ e = i), q e)).card : ℝ) / (l : ℝ) ^ Fintype.card E ≤
      (l : ℝ) * Real.exp (-Q / (4 * (l : ℝ) * q_max)) := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hcard_tot : (0 : ℝ) < (l : ℝ) ^ Fintype.card E := pow_pos hl_pos _
  set lam : ℝ := 1 / (2 * q_max)
  have hlam : 0 < lam := by dsimp only [lam]; positivity
  have hsingle : ∀ i : Fin l,
      ((Finset.univ.filter (fun χ : E → Fin l => 2 * Q / (l : ℝ) <
          ∑ e ∈ Finset.univ.filter (fun e => χ e = i), q e)).card : ℝ) / (l : ℝ) ^ Fintype.card E ≤
        Real.exp (-Q / (4 * (l : ℝ) * q_max)) := fun i => by
    have hsum_exp : ∑ χ : E → Fin l, Real.exp (lam * ∑ e ∈ Finset.univ.filter (fun e => χ e = i), q e) =
        ∏ e : E, (((l : ℝ) - 1) + Real.exp (lam * q e)) := by
      have hterm : ∀ χ : E → Fin l,
          Real.exp (lam * ∑ e ∈ Finset.univ.filter (fun e => χ e = i), q e) =
          ∏ e : E, (if χ e = i then Real.exp (lam * q e) else 1) := fun χ => by
        rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_filter]
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (e : E) (c : Fin l) => if c = i then Real.exp (lam * q e) else 1)]
      refine Finset.prod_congr rfl fun e _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl,
        Finset.sum_congr rfl fun c hc => ite_eq_right (Finset.mem_erase.mp hc).1,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_sub hl, Nat.cast_one]; ring
    have hfac_bd : ∀ e : E, ((l : ℝ) - 1) + Real.exp (lam * q e) ≤
        (l : ℝ) * Real.exp ((lam * q e + (lam * q e) ^ 2) / (l : ℝ)) := fun e => by
      have hx_nn : 0 ≤ lam * q e := mul_nonneg hlam.le (hq_nn e)
      have hx_le : lam * q e ≤ 1 / 2 := by
        dsimp only [lam]; rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [hq_le e]
      have hexp : Real.exp (lam * q e) ≤ 1 + lam * q e + (lam * q e) ^ 2 := by
        have h := Real.exp_bound (x := lam * q e) (by rw [abs_of_nonneg hx_nn]; linarith) (n := 2) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
          Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, div_one] at h
        have h2 := (abs_le.mp h).2; rw [abs_of_nonneg hx_nn] at h2; push_cast at h2; nlinarith
      calc ((l : ℝ) - 1) + Real.exp (lam * q e) ≤ (l : ℝ) + lam * q e + (lam * q e) ^ 2 := by linarith
        _ = (l : ℝ) * (1 + (lam * q e + (lam * q e) ^ 2) / (l : ℝ)) := by field_simp [hl_pos.ne']; ring
        _ ≤ (l : ℝ) * Real.exp ((lam * q e + (lam * q e) ^ 2) / (l : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((lam * q e + (lam * q e) ^ 2) / (l : ℝ))]) hl_pos.le
    have hmgf_bd : ∑ χ : E → Fin l, Real.exp (lam * ∑ e ∈ Finset.univ.filter (fun e => χ e = i), q e) ≤
        (l : ℝ) ^ Fintype.card E * Real.exp ((3 / 2 : ℝ) * lam * Q / (l : ℝ)) := by
      rw [hsum_exp]
      calc ∏ e : E, (((l : ℝ) - 1) + Real.exp (lam * q e))
          ≤ ∏ e : E, ((l : ℝ) * Real.exp ((lam * q e + (lam * q e) ^ 2) / (l : ℝ))) :=
            Finset.prod_le_prod₀ (fun e _ => by linarith [Real.exp_pos (lam * q e), show (1:ℝ) ≤ l by exact_mod_cast hl])
              (fun e _ => hfac_bd e)
        _ = (l : ℝ) ^ Fintype.card E * Real.exp (∑ e : E, (lam * q e + (lam * q e) ^ 2) / (l : ℝ)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
        _ ≤ (l : ℝ) ^ Fintype.card E * Real.exp ((3 / 2 : ℝ) * lam * Q / (l : ℝ)) := by
            gcongr; rw [← Finset.sum_div]
            refine div_le_div_of_nonneg_right ?_ hl_pos.le
            calc ∑ e : E, (lam * q e + (lam * q e) ^ 2)
                ≤ ∑ e : E, (3 / 2 : ℝ) * lam * q e := Finset.sum_le_sum fun e _ => by
                  have hx_nn : 0 ≤ lam * q e := mul_nonneg hlam.le (hq_nn e)
                  have hx_le : lam * q e ≤ 1 / 2 := by
                    dsimp only [lam]; rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [hq_le e]
                  nlinarith
              _ = (3 / 2 : ℝ) * lam * ∑ e : E, q e := (Finset.mul_sum _ _ _).symm
              _ ≤ (3 / 2 : ℝ) * lam * Q := mul_le_mul_of_nonneg_left hsum_q (by positivity)
    have hmk : ((Finset.univ.filter (fun χ : E → Fin l => 2 * Q / (l : ℝ) <
          ∑ e ∈ Finset.univ.filter (fun e => χ e = i), q e)).card : ℝ) * Real.exp (lam * (2 * Q / (l : ℝ))) ≤
        ∑ χ : E → Fin l, Real.exp (lam * ∑ e ∈ Finset.univ.filter (fun e => χ e = i), q e) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      calc _ ≤ ∑ χ ∈ Finset.univ.filter (fun χ : E → Fin l => 2 * Q / (l : ℝ) <
              ∑ e ∈ Finset.univ.filter (fun e => χ e = i), q e),
              Real.exp (lam * ∑ e ∈ Finset.univ.filter (fun e => χ e = i), q e) :=
            Finset.sum_le_sum fun χ hχ => Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hχ).2.le hlam.le)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => (Real.exp_pos _).le
    have h1 := hmk.trans hmgf_bd
    rw [div_le_iff₀ hcard_tot]
    have hmul : ((Finset.univ.filter (fun χ : E → Fin l => 2 * Q / (l : ℝ) <
          ∑ e ∈ Finset.univ.filter (fun e => χ e = i), q e)).card : ℝ) ≤
        (l : ℝ) ^ Fintype.card E * Real.exp ((3 / 2 : ℝ) * lam * Q / (l : ℝ) - lam * (2 * Q / (l : ℝ))) := by
      rw [Real.exp_sub, mul_div_assoc', le_div_iff₀ (Real.exp_pos _)]; exact h1
    have harg : (3 / 2 : ℝ) * lam * Q / (l : ℝ) - lam * (2 * Q / (l : ℝ)) = -Q / (4 * (l : ℝ) * q_max) := by
      dsimp only [lam]; field_simp [hl_pos.ne', hqm_pos.ne']; ring
    rw [harg] at hmul; linarith
  have hsub : Finset.univ.filter (fun χ : E → Fin l => ∃ i : Fin l, 2 * Q / (l : ℝ) <
        ∑ e ∈ Finset.univ.filter (fun e => χ e = i), q e) ⊆
      Finset.univ.biUnion fun i : Fin l => Finset.univ.filter (fun χ : E → Fin l =>
        2 * Q / (l : ℝ) < ∑ e ∈ Finset.univ.filter (fun e => χ e = i), q e) := fun χ hχ => by
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hχ).2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hi⟩⟩
  calc _ ≤ (∑ i : Fin l, ((Finset.univ.filter (fun χ : E → Fin l => 2 * Q / (l : ℝ) <
            ∑ e ∈ Finset.univ.filter (fun e => χ e = i), q e)).card : ℝ)) / (l : ℝ) ^ Fintype.card E :=
          div_le_div_of_nonneg_right (by exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le) hcard_tot.le
    _ = ∑ i : Fin l, ((Finset.univ.filter (fun χ : E → Fin l => 2 * Q / (l : ℝ) <
            ∑ e ∈ Finset.univ.filter (fun e => χ e = i), q e)).card : ℝ) / (l : ℝ) ^ Fintype.card E :=
          Finset.sum_div _ _ _
    _ ≤ ∑ _i : Fin l, Real.exp (-Q / (4 * (l : ℝ) * q_max)) := Finset.sum_le_sum fun i _ => hsingle i
    _ = (l : ℝ) * Real.exp (-Q / (4 * (l : ℝ) * q_max)) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]

/-- Balanced-coloring `L^{2m}` chaos inequality: replaces global `Q` with `2 * Q / l` plus a tiny bad-coloring tail. -/
lemma balanced_chaos_coloring_Lp {E : Type*} [Fintype E] {q : E → ℝ}
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m)
    {Q q_max B : ℝ} (hQ_pos : 0 < Q) (hqm_pos : 0 < q_max) (hB : 0 ≤ B)
    (hsum_q : ∑ e : E, q e ≤ Q) (hq_le : ∀ e, q e ≤ q_max)
    (c : Finset E → ℝ) (hc : ∀ J ∈ (Finset.univ : Finset E).powersetCard l, |c J| ≤ B) :
    lpNorm q m (fun ω => ∑ J ∈ (Finset.univ : Finset E).powersetCard l,
      c J * ∏ e ∈ J, etaE q e ω) ≤
      B * ((Real.exp 1 * 8 * (Real.sqrt (4 * (m : ℝ) * Q / (l : ℝ)) + 2 * (m : ℝ))) ^ l *
        (Fintype.card E : ℝ) ^ (((l - 1 : ℕ) : ℝ) / (2 * (m : ℝ))) +
        (Real.exp 1 * (Fintype.card E : ℝ)) ^ l * ((l : ℝ) * Real.exp (-Q / (4 * (l : ℝ) * q_max)))) := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hQcol : 0 ≤ 2 * Q / (l : ℝ) := by positivity
  let goodP : (E → Fin l) → Prop := fun χ =>
    ∀ i : Fin l, ∑ e ∈ Finset.univ.filter (fun e => (χ e).val = i.val), q e ≤ 2 * Q / (l : ℝ)
  set Bgood : ℝ := B * (8 * (Real.sqrt (4 * (m : ℝ) * Q / (l : ℝ)) + 2 * (m : ℝ))) ^ l *
    (Fintype.card E : ℝ) ^ (((l - 1 : ℕ) : ℝ) / (2 * (m : ℝ)))
  set Bbad : ℝ := B * (Fintype.card E : ℝ) ^ l
  have hgood_bd : ∀ χ : E → Fin l, goodP χ →
      lpNorm q m (fun ω => ∑ J ∈ (Finset.univ : Finset E).powersetCard l,
        if (∀ e1 ∈ J, ∀ e2 ∈ J, χ e1 = χ e2 → e1 = e2) then c J * ∏ e ∈ J, etaE q e ω else 0) ≤ Bgood := by
    intro χ hgood
    let c_ord : (Fin l → E) → ℝ := fun t => c (Finset.univ.image t)
    have hrew : (fun ω : E → Bool => ∑ J ∈ (Finset.univ : Finset E).powersetCard l,
        if (∀ e1 ∈ J, ∀ e2 ∈ J, χ e1 = χ e2 → e1 = e2) then c J * ∏ e ∈ J, etaE q e ω else 0) =
        (fun ω => ∑ t : Fin l → E, if ∀ i : Fin l, (χ (t i)).val = i.val
          then c_ord t * ∏ i : Fin l, etaE q (t i) ω else 0) := by
      funext ω
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun t _ => Finset.univ.image t) ?_ ?_ ?_ ?_
      · intro t ht
        have hχt := (Finset.mem_filter.mp ht).2
        have hinj : Function.Injective t := fun i j h => Fin.ext (by rw [← hχt i, ← hχt j, h])
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        · intro e1 he1 e2 he2 heq
          rcases Finset.mem_image.mp he1 with ⟨i1, _, rfl⟩
          rcases Finset.mem_image.mp he2 with ⟨i2, _, rfl⟩
          have hi : i1 = i2 := Fin.ext (by rw [← hχt i1, ← hχt i2, heq])
          rw [hi]
      · intro t1 ht1 t2 ht2 himg
        have h1 := (Finset.mem_filter.mp ht1).2
        have h2 := (Finset.mem_filter.mp ht2).2
        funext i
        have hmem : t1 i ∈ Finset.univ.image t2 := by rw [← himg]; exact Finset.mem_image_of_mem t1 (Finset.mem_univ i)
        rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
        have hij : j = i := Fin.ext (by rw [← h2 j, ← h1 i, hj])
        rw [← hj, hij]
      · intro J hJ
        have ⟨hJp, hχJ⟩ := Finset.mem_filter.mp hJ
        have hJc : J.card = l := (Finset.mem_powersetCard.mp hJp).2
        have hbij : (Finset.univ : Finset (Fin l)).card = (J.image χ).card := by
          rw [Finset.card_image_of_injOn (fun e1 he1 e2 he2 h => hχJ e1 he1 e2 he2 h),
            Finset.card_univ, Fintype.card_fin, hJc]
        have hsurj : J.image χ = Finset.univ := Finset.eq_univ_of_card _ (by rw [← hbij, Finset.card_univ, Fintype.card_fin])
        let t : Fin l → E := fun i => Classical.choose (Finset.mem_image.mp (by rw [hsurj]; exact Finset.mem_univ i))
        have ht_mem : ∀ i, t i ∈ J := fun i => (Classical.choose_spec (Finset.mem_image.mp (by rw [hsurj]; exact Finset.mem_univ i))).1
        have ht_χ : ∀ i, χ (t i) = i := fun i => (Classical.choose_spec (Finset.mem_image.mp (by rw [hsurj]; exact Finset.mem_univ i))).2
        refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => congrArg Fin.val (ht_χ i)⟩, ?_⟩
        ext e; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ ht_mem i, fun he => ⟨χ e, hχJ (t (χ e)) (ht_mem (χ e)) e he (ht_χ (χ e))⟩⟩
      · intro t ht
        have hχt := (Finset.mem_filter.mp ht).2
        have hinj : Function.Injective t := fun i j h => Fin.ext (by rw [← hχt i, ← hχt j, h])
        dsimp only [c_ord]
        rw [Finset.prod_image (fun i _ j _ h => hinj h)]
    rw [hrew]
    have hc_ord : ∀ t : Fin l → E, (∀ i, (χ (t i)).val = i.val) → |c_ord t| ≤ B := fun t ht =>
      hc _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_image_of_injective _ (fun i j h => Fin.ext (by rw [← ht i, ← ht j, h])),
          Finset.card_univ, Fintype.card_fin]⟩)
    have hsub := decoupled_chaos_Lp_balanced_aux hq hl le_rfl hm χ hQcol hgood
      (fun t => if ∀ i : Fin l, (χ (t i)).val = i.val then c_ord t else 0) hB
      (fun t => by split_ifs with ht; exact hc_ord t ht; simp [hB])
    have hrew2 : (fun ω : E → Bool => ∑ t : Fin l → E, if ∀ i : Fin l, (χ (t i)).val = i.val
        then (if ∀ i : Fin l, (χ (t i)).val = i.val then c_ord t else 0) * ∏ i : Fin l, etaE q (t i) ω else 0) =
        (fun ω => ∑ t : Fin l → E, if ∀ i : Fin l, (χ (t i)).val = i.val
          then c_ord t * ∏ i : Fin l, etaE q (t i) ω else 0) := by
      funext ω; exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
    rw [hrew2] at hsub
    exact hsub.trans_eq (by dsimp only [Bgood]; rw [show 2 * (m : ℝ) * (2 * Q / (l : ℝ)) = 4 * (m : ℝ) * Q / (l : ℝ) by ring])
  have hbad_bd : ∀ χ : E → Fin l,
      lpNorm q m (fun ω => ∑ J ∈ (Finset.univ : Finset E).powersetCard l,
        if (∀ e1 ∈ J, ∀ e2 ∈ J, χ e1 = χ e2 → e1 = e2) then c J * ∏ e ∈ J, etaE q e ω else 0) ≤ Bbad := by
    intro χ
    have hpt : ∀ ω : E → Bool, |∑ J ∈ (Finset.univ : Finset E).powersetCard l,
        if (∀ e1 ∈ J, ∀ e2 ∈ J, χ e1 = χ e2 → e1 = e2) then c J * ∏ e ∈ J, etaE q e ω else 0| ≤ Bbad := fun ω => by
      calc _ ≤ ∑ J ∈ (Finset.univ : Finset E).powersetCard l,
              |if (∀ e1 ∈ J, ∀ e2 ∈ J, χ e1 = χ e2 → e1 = e2) then c J * ∏ e ∈ J, etaE q e ω else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _J ∈ (Finset.univ : Finset E).powersetCard l, B := Finset.sum_le_sum fun J hJ => by
            split_ifs
            · rw [abs_mul, Finset.abs_prod]
              have hp : ∏ e ∈ J, |etaE q e ω| ≤ 1 :=
                (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun e _ => by
                  dsimp only [etaE]; cases ω e <;> simp [abs_le] <;> constructor <;> linarith [(hq e).1, (hq e).2])).trans_eq
                  Finset.prod_const_one
              exact mul_le_of_le_one_right (abs_nonneg _) hp |>.trans (hc J hJ)
            · simp [hB]
        _ = ((Fintype.card E).choose l : ℝ) * B := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (Fintype.card E : ℝ) ^ l * B := mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.choose_le_pow (Fintype.card E) l) hB
        _ = Bbad := by dsimp only [Bbad]; ring
    have hconst : lpNorm q m (fun _ => Bbad) = Bbad := by
      unfold lpNorm
      rw [show (fun ω : E → Bool => (fun _ => Bbad) ω ^ (2 * m)) = fun ω => Bbad ^ (2 * m) * 1 by ext; ring,
        probE_const_mul, probE_one, mul_one, ← Real.rpow_natCast Bbad (2 * m),
        ← Real.rpow_mul (by dsimp only [Bbad]; positivity),
        Nat.cast_mul, Nat.cast_ofNat, mul_one_div_cancel (by positivity : (2 * (m : ℝ)) ≠ 0), Real.rpow_one]
    exact (lpNorm_mono_abs hq _ (fun _ => Bbad) (fun ω => (hpt ω).trans (le_abs_self Bbad))).trans_eq hconst
  by_cases hemp : ((Finset.univ : Finset E).powersetCard l).Nonempty
  · obtain ⟨J0, hJ0⟩ := hemp
    have hl_le : l ≤ Fintype.card E := by
      rw [← (Finset.mem_powersetCard.mp hJ0).2]; exact Finset.card_le_univ J0
    have hcnt : ∀ J ∈ (Finset.univ : Finset E).powersetCard l,
        ((Finset.univ : Finset (E → Fin l)).filter
          (fun χ => ∀ e1 ∈ J, ∀ e2 ∈ J, χ e1 = χ e2 → e1 = e2)).card =
        l.factorial * l ^ (Fintype.card E - l) := fun J hJ => by
      have hJc : J.card = l := (Finset.mem_powersetCard.mp hJ).2
      let eEquiv : (E → Fin l) ≃ (↥J → Fin l) × (↥(Jᶜ) → Fin l) :=
        { toFun := fun χ => (fun e => χ e.1, fun e => χ e.1)
          invFun := fun p e => if h : e ∈ J then p.1 ⟨e, h⟩ else p.2 ⟨e, Finset.mem_compl.mpr h⟩
          left_inv := fun χ => by funext e; by_cases h : e ∈ J <;> simp [h]
          right_inv := fun ⟨p1, p2⟩ => by ext ⟨e, he⟩ <;> simp [he, Finset.mem_compl.mp] }
      have hcard_eq : ((Finset.univ : Finset (E → Fin l)).filter
            (fun χ => ∀ e1 ∈ J, ∀ e2 ∈ J, χ e1 = χ e2 → e1 = e2)).card =
          ((Finset.univ : Finset (↥J → Fin l)).filter Function.Injective).card *
          (Finset.univ : Finset (↥(Jᶜ) → Fin l)).card := by
        rw [← Finset.card_product]
        refine Finset.card_bij (fun χ _ => (fun e => χ e.1, fun e => χ e.1)) ?_ ?_ ?_
        · intro χ hχ
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun a b h => Subtype.ext ((Finset.mem_filter.mp hχ).2 a.1 a.2 b.1 b.2 h)⟩, Finset.mem_univ _⟩
        · intro _ _ _ _ h; exact eEquiv.injective h
        · intro p hp
          refine ⟨eEquiv.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eEquiv.apply_symm_apply p⟩
          intro e1 he1 e2 he2 heq
          have hinj := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
          have h1 : eEquiv.symm p e1 = p.1 ⟨e1, he1⟩ := by simp [eEquiv, he1]
          have h2 : eEquiv.symm p e2 = p.1 ⟨e2, he2⟩ := by simp [eEquiv, he2]
          rw [h1, h2] at heq; exact congrArg Subtype.val (hinj heq)
      rw [hcard_eq]
      have h1 : ((Finset.univ : Finset (↥J → Fin l)).filter Function.Injective).card = l.factorial := by
        have hcard_J : Fintype.card ↥J = Fintype.card (Fin l) := by simp [hJc]
        have hbij : ((Finset.univ : Finset (↥J → Fin l)).filter Function.Injective).card =
            Fintype.card (↥J ≃ Fin l) := by
          rw [← Finset.card_univ]
          refine Finset.card_bij (fun f hf => Equiv.ofBijective f
            ((Fintype.bijective_iff_injective_and_card f).mpr ⟨(Finset.mem_filter.mp hf).2, hcard_J⟩))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => by funext x; exact congrArg (fun e : ↥J ≃ Fin l => e x) h)
            (fun e _ => ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective⟩, by ext x; rfl⟩)
        rw [hbij, Fintype.card_equiv (Fintype.equivOfCardEq hcard_J)]
        exact congrArg Nat.factorial (by simpa [Fintype.card_coe] using hJc)
      have h2 : (Finset.univ : Finset (↥(Jᶜ) → Fin l)).card = l ^ (Fintype.card E - l) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_compl, hJc]
      rw [h1, h2]
    have hsum_eq : ∀ ω,
        ∑ J ∈ (Finset.univ : Finset E).powersetCard l, c J * ∏ e ∈ J, etaE q e ω =
        ((l : ℝ) ^ l / (l.factorial : ℝ)) *
          ((1 / ((l : ℝ) ^ Fintype.card E)) *
            ∑ χ : E → Fin l, ∑ J ∈ (Finset.univ : Finset E).powersetCard l,
              if (∀ e1 ∈ J, ∀ e2 ∈ J, χ e1 = χ e2 → e1 = e2)
              then c J * ∏ e ∈ J, etaE q e ω else 0) := fun ω => by
      rw [Finset.sum_comm]
      have hinner : ∀ J ∈ (Finset.univ : Finset E).powersetCard l,
          ∑ χ : E → Fin l, (if (∀ e1 ∈ J, ∀ e2 ∈ J, χ e1 = χ e2 → e1 = e2)
            then c J * ∏ e ∈ J, etaE q e ω else 0) =
          ((l.factorial * l ^ (Fintype.card E - l) : ℕ) : ℝ) * (c J * ∏ e ∈ J, etaE q e ω) := fun J hJ => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt J hJ]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← mul_assoc, ← mul_assoc]
      have hcoef : ((l : ℝ) ^ l / (l.factorial : ℝ)) * (1 / (l : ℝ) ^ Fintype.card E) *
          ((l.factorial * l ^ (Fintype.card E - l) : ℕ) : ℝ) = 1 := by
        push_cast
        have hpow : (l : ℝ) ^ l * (l : ℝ) ^ (Fintype.card E - l) = (l : ℝ) ^ Fintype.card E := by
          rw [← pow_add, Nat.add_sub_of_le hl_le]
        have hf : (l.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos l).ne'
        have hp : (l : ℝ) ^ Fintype.card E ≠ 0 := pow_ne_zero _ hl_pos.ne'
        field_simp [hf, hp]; linarith
      rw [hcoef, one_mul]
    simp_rw [hsum_eq]
    rw [lpNorm_const_mul hq hm, abs_of_nonneg (by positivity),
      lpNorm_const_mul hq hm, abs_of_nonneg (by positivity)]
    have hstirl : (l : ℝ) ^ l / (l.factorial : ℝ) ≤ (Real.exp 1) ^ l := by
      simpa [Real.exp_nat_mul] using Real.pow_div_factorial_le_exp (l : ℝ) (by positivity) l
    have hgood_frac : ((Finset.univ.filter goodP).card : ℝ) / (l : ℝ) ^ Fintype.card E ≤ 1 := by
      rw [div_le_one (pow_pos hl_pos _)]
      calc ((Finset.univ.filter goodP).card : ℝ) ≤ ((Finset.univ : Finset (E → Fin l)).card : ℝ) := by
            exact_mod_cast Finset.card_le_univ _
        _ = (l : ℝ) ^ Fintype.card E := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
    have hbad_frac : ((Finset.univ.filter (fun χ => ¬goodP χ)).card : ℝ) / (l : ℝ) ^ Fintype.card E ≤
        (l : ℝ) * Real.exp (-Q / (4 * (l : ℝ) * q_max)) := by
      have heq_f : Finset.univ.filter (fun χ : E → Fin l => ¬goodP χ) =
          Finset.univ.filter (fun χ : E → Fin l => ∃ i : Fin l, 2 * Q / (l : ℝ) <
            ∑ e ∈ Finset.univ.filter (fun e => χ e = i), q e) := by
        ext χ; simp only [goodP, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le]
        exact exists_congr fun i => iff_of_eq (congrArg (2 * Q / (l : ℝ) < ·) (Finset.sum_congr (by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Fin.ext_iff.symm) fun _ _ => rfl))
      rw [heq_f]; exact bernstein_col_bad hl (fun e => (hq e).1) hQ_pos hqm_pos hsum_q hq_le
    let gχ : (E → Fin l) → (E → Bool) → ℝ := fun χ ω =>
      ∑ J ∈ (Finset.univ : Finset E).powersetCard l,
        if (∀ e1 ∈ J, ∀ e2 ∈ J, χ e1 = χ e2 → e1 = e2) then c J * ∏ e ∈ J, etaE q e ω else 0
    have hsplit_sum : (1 / (l : ℝ) ^ Fintype.card E) * lpNorm q m (fun ω => ∑ χ : E → Fin l, gχ χ ω) ≤
        Bgood + Bbad * ((l : ℝ) * Real.exp (-Q / (4 * (l : ℝ) * q_max))) := by
      calc _ ≤ (1 / (l : ℝ) ^ Fintype.card E) * ∑ χ : E → Fin l, lpNorm q m (gχ χ) :=
            mul_le_mul_of_nonneg_left (lpNorm_sum_le hq hm _ _) (by positivity)
        _ ≤ (1 / (l : ℝ) ^ Fintype.card E) * ∑ χ : E → Fin l, (if goodP χ then Bgood else Bbad) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => by
              split_ifs with hg
              · exact hgood_bd χ hg
              · exact hbad_bd χ) (by positivity)
        _ = (1 / (l : ℝ) ^ Fintype.card E) *
            (((Finset.univ.filter goodP).card : ℝ) * Bgood +
             ((Finset.univ.filter (fun χ => ¬goodP χ)).card : ℝ) * Bbad) := by
            congr 1; rw [← Finset.sum_filter_add_sum_filter_not Finset.univ goodP]
            congr 1
            · rw [Finset.sum_congr rfl fun χ hχ => ite_eq_left (Finset.mem_filter.mp hχ).2, Finset.sum_const, nsmul_eq_mul]
            · rw [Finset.sum_congr rfl fun χ hχ => ite_eq_right (Finset.mem_filter.mp hχ).2, Finset.sum_const, nsmul_eq_mul]
        _ = (((Finset.univ.filter goodP).card : ℝ) / (l : ℝ) ^ Fintype.card E) * Bgood +
            Bbad * (((Finset.univ.filter (fun χ => ¬goodP χ)).card : ℝ) / (l : ℝ) ^ Fintype.card E) := by ring
        _ ≤ 1 * Bgood + Bbad * ((l : ℝ) * Real.exp (-Q / (4 * (l : ℝ) * q_max))) := by
            exact add_le_add (mul_le_mul_of_nonneg_right hgood_frac (by dsimp only [Bgood]; positivity))
              (mul_le_mul_of_nonneg_left hbad_frac (by dsimp only [Bbad]; positivity))
        _ = _ := by ring
    calc _ ≤ (Real.exp 1) ^ l * (Bgood + Bbad * ((l : ℝ) * Real.exp (-Q / (4 * (l : ℝ) * q_max)))) :=
          mul_le_mul hstirl hsplit_sum (mul_nonneg (by positivity) (lpNorm_nonneg hq m _)) (by positivity)
      _ = _ := by dsimp only [Bgood, Bbad]; simp only [mul_pow]; ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp]
    unfold lpNorm
    simp only [Finset.sum_empty, zero_pow (by omega : 2 * m ≠ 0)]
    rw [show probE q (fun _ => (0 : ℝ)) = 0 by simp [probE], Real.zero_rpow (by positivity)]
    positivity

/-- Shared parameters for the `Bh04` block construction (`θ = 1/100`). -/
def C2Blk : ℕ := 10 ^ 8

def etaScaleBlk (k : ℕ) : ℝ := 1 / (400 * (2 : ℝ) ^ (k + 2))

def u1Blk (k : ℕ) : ℝ := (10 ^ 3 * ((k + 1 : ℕ) : ℝ)) ^ ((C2Blk * (k + 1) : ℕ) : ℝ)

def uCutBlk (k : ℕ) : ℝ :=
  ((16 : ℝ) ^ ((C2Blk * (k + 1) + 1 : ℕ) : ℝ) * u1Blk k / etaScaleBlk k) ^ (100 : ℝ)

lemma u1Blk_eq (k : ℕ) : u1Blk k = (10 ^ 3 * ((k + 1 : ℕ) : ℝ)) ^ (C2Blk * (k + 1)) :=
  Real.rpow_natCast _ _

lemma uCutBlk_eq (k : ℕ) :
    uCutBlk k = ((16 : ℝ) ^ (C2Blk * (k + 1) + 1) * u1Blk k / etaScaleBlk k) ^ (100 : ℕ) := by
  unfold uCutBlk
  rw [Real.rpow_natCast, show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

def tLinBlk (k l r : ℕ) : ℝ :=
  if l < C2Blk * (k + 1) ∧ r = 0 then etaScaleBlk k / (2 * uCutBlk k) * (1 / 4 : ℝ) ^ l
  else etaScaleBlk k * (1 / 4 : ℝ) ^ (l + r)

def tIntBlk (k l r : ℕ) : ℝ := etaScaleBlk k * (1 / 4 : ℝ) ^ (l + r)

def logThresholdBlk (k : ℕ) : ℝ :=
  (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * ((k + 1 : ℕ) : ℝ) ^ 52 / (etaScaleBlk k) ^ 4

lemma etaScaleBlk_pos (k : ℕ) : 0 < etaScaleBlk k := by unfold etaScaleBlk; positivity

lemma u1Blk_ge1 (k : ℕ) : 1 ≤ u1Blk k := by
  unfold u1Blk
  have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
  exact Real.one_le_rpow (by linarith) (Nat.cast_nonneg _)

lemma uCutBlk_ge1 (k : ℕ) : 1 ≤ uCutBlk k := by
  unfold uCutBlk
  refine Real.one_le_rpow ?_ (by norm_num)
  have h1 : (1 : ℝ) ≤ (16 : ℝ) ^ ((C2Blk * (k + 1) + 1 : ℕ) : ℝ) := Real.one_le_rpow (by norm_num) (Nat.cast_nonneg _)
  have h2 : 1 ≤ u1Blk k := u1Blk_ge1 k
  have h3 : (1 : ℝ) ≤ 1 / etaScaleBlk k := by unfold etaScaleBlk; rw [one_div, one_div, inv_inv]; have : (1:ℝ) ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num); linarith
  calc (1 : ℝ) ≤ (16 : ℝ) ^ ((C2Blk * (k + 1) + 1 : ℕ) : ℝ) * u1Blk k * (1 / etaScaleBlk k) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    _ = _ := by ring

lemma u1Blk_pos (k : ℕ) : 0 < u1Blk k := by
  unfold u1Blk
  have h1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
  exact Real.rpow_pos_of_pos (by linarith) _

lemma uCutBlk_pos (k : ℕ) : 0 < uCutBlk k := by
  unfold uCutBlk
  exact Real.rpow_pos_of_pos
    (div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (u1Blk_pos k)) (etaScaleBlk_pos k)) _

lemma hk_big_of_log_ge {K k : ℕ} (hlog : logThresholdBlk k ≤ Real.log ((K ^ 2 : ℕ) : ℝ)) :
    10 ^ 100 * ((k + 1 : ℕ) : ℝ) ^ 52 ≤ (Real.log ((K ^ 2 : ℕ) : ℝ)) ^ 3 := by
  set kp : ℝ := ((k + 1 : ℕ) : ℝ)
  have hkp1 : 1 ≤ kp := by dsimp only [kp]; exact_mod_cast (by omega : 1 ≤ k + 1)
  have he1 : 1 ≤ 1 / etaScaleBlk k := by
    unfold etaScaleBlk; rw [one_div, one_div, inv_inv]
    have : (1:ℝ) ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num); linarith
  have hL : (10 : ℝ) ^ 50 * kp ^ 52 ≤ Real.log ((K ^ 2 : ℕ) : ℝ) := by
    refine le_trans ?_ hlog
    unfold logThresholdBlk
    rw [div_eq_mul_inv, show (etaScaleBlk k ^ 4)⁻¹ = (1 / etaScaleBlk k) ^ 4 by rw [one_div, inv_pow]]
    have h1 : 1 ≤ (uCutBlk k) ^ 4 := one_le_pow₀ (uCutBlk_ge1 k)
    have h2 : 1 ≤ (1 / etaScaleBlk k) ^ 4 := one_le_pow₀ he1
    calc (10 : ℝ) ^ 50 * kp ^ 52 = (10 : ℝ) ^ 50 * 1 * kp ^ 52 * 1 := by ring
      _ ≤ (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * kp ^ 52 * (1 / etaScaleBlk k) ^ 4 := by gcongr
  calc 10 ^ 100 * kp ^ 52 ≤ ((10 : ℝ) ^ 50 * kp ^ 52) ^ 3 := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        have h1 : (10 : ℝ) ^ 100 ≤ (10 : ℝ) ^ (50 * 3) := pow_le_pow_right₀ (by norm_num) (by norm_num)
        have h2 : kp ^ 52 ≤ kp ^ (52 * 3) := pow_le_pow_right₀ hkp1 (by norm_num)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ ≤ (Real.log ((K ^ 2 : ℕ) : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hL 3

/-- `l = 1, r = 0` maximal inequality on `n ∈ [1, ⌊u_cut * N⌋]` via Kolmogorov's maximal inequality. -/
lemma chaos_l1_max_prob_le (hRH : RiemannHypothesis) {K k : ℕ}
    (hK : Real.exp 20000 ≤ (K : ℝ)) (hlog : logThresholdBlk k ≤ Real.log ((K ^ 2 : ℕ) : ℝ)) :
    let N : ℝ := ((K ^ 2 : ℕ) : ℝ)
    probE (qBlk K k) (fun ω =>
      if ∃ n ∈ Finset.Icc 1 ⌊uCutBlk k * N⌋₊,
        tIntBlk k 1 0 / 2 ≤ (n : ℝ) ^ (-(1:ℝ)/100) *
          |∑ e : BlkIdx K, sgnBlk K e * (⌊(n : ℝ) / (mBlk K e : ℝ)⌋₊ : ℝ) * etaE (qBlk K k) e ω|
      then 1 else 0) ≤ 1 / 1000 := by
  have hb := aBox_bounds hK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set L : ℝ := Real.log N
  set kp : ℝ := ((k + 1 : ℕ) : ℝ)
  have hkp1 : 1 ≤ kp := by dsimp only [kp]; exact_mod_cast (by omega : 1 ≤ k + 1)
  have hL_ge : logThresholdBlk k ≤ L := hlog
  have hkp_L : kp ≤ L := by
    have h1 := hk_big_of_log_ge hlog
    by_contra hgt; push Not at hgt
    have : L ^ 3 < kp ^ 3 := pow_lt_pow_left₀ hgt (by linarith [hb.hlogN]) (by norm_num)
    have : kp ^ 3 ≤ kp ^ 52 := pow_le_pow_right₀ hkp1 (by norm_num)
    linarith [show kp ^ 52 ≤ 10 ^ 100 * kp ^ 52 by linarith [show 0 ≤ kp ^ 52 by positivity]]
  have hqb := q_bounds hRH hK hkp_L
  have hbb := blk_basic_bounds hK
  set nIdx := Fintype.card (BlkIdx K)
  have hsort : ∃ σ : Fin nIdx ≃ BlkIdx K, Monotone (fun i => mBlk K (σ i)) := by
    let l_list := (Finset.univ : Finset (BlkIdx K)).toList.mergeSort (fun a b => decide (mBlk K a ≤ mBlk K b))
    have hlen : l_list.length = nIdx := by simp [l_list, nIdx]
    have hperm : l_list.Perm (Finset.univ : Finset (BlkIdx K)).toList := List.mergeSort_perm _ _
    have hnodup : l_list.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
    have hpw : l_list.Pairwise (fun a b => mBlk K a ≤ mBlk K b) := by
      have := List.pairwise_mergeSort (le := fun a b : BlkIdx K => decide (mBlk K a ≤ mBlk K b))
        (fun a b c h1 h2 => decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
        (fun a b => by by_cases h : mBlk K a ≤ mBlk K b <;> simp [h]; omega)
        (Finset.univ : Finset (BlkIdx K)).toList
      exact this.imp fun h => of_decide_eq_true h
    let f : Fin nIdx → BlkIdx K := fun i => l_list.get (i.cast hlen.symm)
    have hf_inj : Function.Injective f := fun i j h => by
      have := (List.nodup_iff_injective_get.mp hnodup) h
      exact Fin.ext (by simpa using congrArg Fin.val this)
    refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [nIdx]⟩), ?_⟩
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_get.mp hpw (i.cast hlen.symm) (j.cast hlen.symm) hlt
  obtain ⟨σ, hmono⟩ := hsort
  let q_s : Fin nIdx → ℝ := fun i => qBlk K k (σ i)
  let a_s : Fin nIdx → ℝ := fun i => sgnBlk K (σ i)
  have hqs : ∀ i, 0 ≤ q_s i ∧ q_s i ≤ 1 := fun i => hqb.hq01 (σ i)
  set J_max : ℕ := ⌊uCutBlk k⌋₊
  set lam : ℝ := (tIntBlk k 1 0 / (2 * uCutBlk k)) * N ^ ((1:ℝ)/100)
  have hlam : 0 < lam := by
    have := etaScaleBlk_pos k; have := uCutBlk_pos k; have := hb.hN_pos
    dsimp only [lam]; unfold tIntBlk; positivity
  have hkolm : probE q_s (fun ω' => if ∃ r : Fin nIdx, lam ≤ |∑ i ∈ Finset.univ.filter (· ≤ r), a_s i * etaE q_s i ω'| then 1 else 0) ≤
      (∑ i : Fin nIdx, q_s i * (a_s i) ^ 2) / lam ^ 2 :=
    kolmogorov_max_ineq hqs a_s hlam
  have hpull : probE (qBlk K k) (fun ω =>
      if ∃ n ∈ Finset.Icc 1 ⌊uCutBlk k * N⌋₊,
        tIntBlk k 1 0 / 2 ≤ (n : ℝ) ^ (-(1:ℝ)/100) *
          |∑ e : BlkIdx K, sgnBlk K e * (⌊(n : ℝ) / (mBlk K e : ℝ)⌋₊ : ℝ) * etaE (qBlk K k) e ω|
      then 1 else 0) ≤
      probE q_s (fun ω' => if ∃ r : Fin nIdx, lam ≤ |∑ i ∈ Finset.univ.filter (· ≤ r), a_s i * etaE q_s i ω'| then 1 else 0) := by
    have hreidx : ∀ (E : Type) [Fintype E] (n : ℕ) (τ : Fin n ≃ E) (q : E → ℝ) (f : (Fin n → Bool) → ℝ),
        probE q (fun ω => f (fun i => ω (τ i))) = probE (fun i => q (τ i)) f := fun E _ n τ q f => by
      unfold probE
      let eE : (E → Bool) ≃ (Fin n → Bool) := Equiv.arrowCongr τ.symm (Equiv.refl Bool)
      refine (Fintype.sum_equiv eE
        (fun ω : E → Bool => (∏ e : E, if ω e then q e else 1 - q e) * f (fun i => ω (τ i)))
        (fun ω' : Fin n → Bool => (∏ i : Fin n, if ω' i then q (τ i) else 1 - q (τ i)) * f ω')
        fun ω => ?_).trans (Finset.sum_congr (by ext x; simp) fun _ _ => rfl)
      have h1 : (fun i => ω (τ i)) = eE ω := by
        funext i; simp [eE]
      have h2 : (∏ e : E, if ω e then q e else 1 - q e) =
          ∏ i : Fin n, if eE ω i then q (τ i) else 1 - q (τ i) :=
        (Fintype.prod_equiv τ (fun i => if eE ω i then q (τ i) else 1 - q (τ i))
          (fun e => if ω e then q e else 1 - q e) fun i => by simp [eE]).symm
      rw [h1, h2]
    rw [← hreidx (BlkIdx K) nIdx σ (qBlk K k)]
    refine probE_mono hqb.hq01 fun ω => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; obtain ⟨n, hnI, hbig⟩ := h1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hnI).1
      have hn_ge_N : N ≤ (n : ℝ) ∨ (n : ℝ) < N := le_or_gt N (n : ℝ)
      rcases hn_ge_N with hnN | hnlt
      · have hdecomp : ∑ e : BlkIdx K, sgnBlk K e * (⌊(n : ℝ) / (mBlk K e : ℝ)⌋₊ : ℝ) * etaE (qBlk K k) e ω =
            ∑ j ∈ Finset.Icc 1 J_max, ∑ e ∈ Finset.univ.filter (fun e => j * mBlk K e ≤ n), sgnBlk K e * etaE (qBlk K k) e ω := by
          have hfl : ∀ e : BlkIdx K, (⌊(n : ℝ) / (mBlk K e : ℝ)⌋₊ : ℝ) =
              ∑ j ∈ Finset.Icc 1 J_max, if j * mBlk K e ≤ n then (1 : ℝ) else 0 := fun e => by
            have hle_J : ⌊(n : ℝ) / (mBlk K e : ℝ)⌋₊ ≤ J_max := by
              have h1' : (n : ℝ) ≤ uCutBlk k * N := (Nat.floor_le (by have := uCutBlk_ge1 k; positivity) |> fun h =>
                (by exact_mod_cast (Finset.mem_Icc.mp hnI).2 : (n : ℝ) ≤ ⌊uCutBlk k * N⌋₊).trans h)
              have h2' : (n : ℝ) / (mBlk K e : ℝ) ≤ uCutBlk k :=
                (div_le_iff₀ (lt_of_lt_of_le hb.hN_pos (hbb.1 e).1)).mpr (h1'.trans (mul_le_mul_of_nonneg_left (hbb.1 e).1 (by linarith [uCutBlk_ge1 k])))
              exact Nat.floor_mono h2'
            rw [← Finset.sum_filter]
            have hset : (Finset.Icc 1 J_max).filter (fun j => j * mBlk K e ≤ n) = Finset.Icc 1 ⌊(n : ℝ) / (mBlk K e : ℝ)⌋₊ := by
              ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
              have hm_pos : (0 : ℝ) < mBlk K e := lt_of_lt_of_le hb.hN_pos (hbb.1 e).1
              constructor
              · rintro ⟨⟨h1j, _⟩, hjm⟩
                exact ⟨h1j, Nat.le_floor ((le_div_iff₀ hm_pos).mpr (by exact_mod_cast hjm))⟩
              · rintro ⟨h1j, hjf⟩
                have hjm : (j : ℝ) * (mBlk K e : ℝ) ≤ (n : ℝ) :=
                  (le_div_iff₀ hm_pos).mp ((by exact_mod_cast hjf : (j:ℝ) ≤ _).trans (Nat.floor_le (by positivity)))
                exact ⟨⟨h1j, hjf.trans hle_J⟩, by exact_mod_cast hjm⟩
            rw [hset, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
          calc _ = ∑ e : BlkIdx K, ∑ j ∈ Finset.Icc 1 J_max,
                  (if j * mBlk K e ≤ n then sgnBlk K e * etaE (qBlk K k) e ω else 0) :=
                Finset.sum_congr rfl fun e _ => by rw [hfl e, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
            _ = ∑ j ∈ Finset.Icc 1 J_max, ∑ e : BlkIdx K,
                  (if j * mBlk K e ≤ n then sgnBlk K e * etaE (qBlk K k) e ω else 0) := Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun _ _ => (Finset.sum_filter _ _).symm
        push Not at h2
        have hsum_le : |∑ e : BlkIdx K, sgnBlk K e * (⌊(n : ℝ) / (mBlk K e : ℝ)⌋₊ : ℝ) * etaE (qBlk K k) e ω| ≤
            (J_max : ℝ) * lam := by
          rw [hdecomp]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc _ ≤ ∑ _j ∈ Finset.Icc 1 J_max, lam := Finset.sum_le_sum fun j _ => by
                let S := Finset.univ.filter (fun i : Fin nIdx => j * mBlk K (σ i) ≤ n)
                by_cases hne : S.Nonempty
                · let r := S.max' hne
                  have hS_eq : S = Finset.univ.filter (· ≤ r) := by
                    ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨fun hi => Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩), fun hi =>
                      (Nat.mul_le_mul_left j (hmono hi)).trans (Finset.mem_filter.mp (Finset.max'_mem S hne)).2⟩
                  have hrew_j : ∑ e ∈ Finset.univ.filter (fun e => j * mBlk K e ≤ n), sgnBlk K e * etaE (qBlk K k) e ω =
                      ∑ i ∈ Finset.univ.filter (· ≤ r), a_s i * etaE q_s i (fun t => ω (σ t)) := by
                    rw [← hS_eq, Finset.sum_filter, Finset.sum_filter]
                    exact (Fintype.sum_equiv σ _ _ fun _ => rfl).symm
                  rw [hrew_j]; exact (h2 r).le
                · rw [Finset.not_nonempty_iff_eq_empty] at hne
                  have : ∑ e ∈ Finset.univ.filter (fun e => j * mBlk K e ≤ n), sgnBlk K e * etaE (qBlk K k) e ω = 0 := by
                    rw [Finset.sum_filter]
                    rw [← Fintype.sum_equiv σ _ _ (fun _ => rfl), ← Finset.sum_filter]
                    change ∑ a ∈ S, sgnBlk K (σ a) * etaE (qBlk K k) (σ a) ω = 0
                    rw [hne, Finset.sum_empty]
                  rw [this, abs_zero]; exact hlam.le
            _ = (J_max : ℝ) * lam := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
        have hbd_lt : (n : ℝ) ^ (-(1:ℝ)/100) * |∑ e : BlkIdx K, sgnBlk K e * (⌊(n : ℝ) / (mBlk K e : ℝ)⌋₊ : ℝ) * etaE (qBlk K k) e ω| <
            tIntBlk k 1 0 / 2 := by
          have hJ_le : (J_max : ℝ) ≤ uCutBlk k := Nat.floor_le (by linarith [uCutBlk_ge1 k])
          have hn_p : (n : ℝ) ^ (-(1:ℝ)/100) ≤ N ^ (-(1:ℝ)/100) := Real.rpow_le_rpow_of_nonpos hb.hN_pos hnN (by norm_num)
          have hmul : N ^ (-(1:ℝ)/100) * (uCutBlk k * lam) = tIntBlk k 1 0 / 2 := by
            dsimp only [lam]
            have h1 : N ^ (-(1:ℝ)/100) * N ^ ((1:ℝ)/100) = 1 := by rw [← Real.rpow_add hb.hN_pos]; norm_num
            have hu0 : uCutBlk k ≠ 0 := by linarith [uCutBlk_ge1 k]
            calc _ = tIntBlk k 1 0 / (2 * uCutBlk k) * uCutBlk k * (N ^ (-(1:ℝ)/100) * N ^ ((1:ℝ)/100)) := by ring
              _ = tIntBlk k 1 0 / 2 := by rw [h1, mul_one]; field_simp [hu0]
          have hlt_j : |∑ e : BlkIdx K, sgnBlk K e * (⌊(n : ℝ) / (mBlk K e : ℝ)⌋₊ : ℝ) * etaE (qBlk K k) e ω| < uCutBlk k * lam := by
            by_cases hJ0 : J_max = 0
            · exfalso; have h1' : 1 ≤ J_max := by dsimp only [J_max]; exact Nat.le_floor (uCutBlk_ge1 k)
              omega
            · rw [hdecomp]
              have hneJ : (Finset.Icc 1 J_max).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
              calc _ ≤ ∑ j ∈ Finset.Icc 1 J_max, |∑ e ∈ Finset.univ.filter (fun e => j * mBlk K e ≤ n), sgnBlk K e * etaE (qBlk K k) e ω| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ < ∑ _j ∈ Finset.Icc 1 J_max, lam := Finset.sum_lt_sum_of_nonempty hneJ fun j _ => by
                    let S := Finset.univ.filter (fun i : Fin nIdx => j * mBlk K (σ i) ≤ n)
                    by_cases hne : S.Nonempty
                    · let r := S.max' hne
                      have hS_eq : S = Finset.univ.filter (· ≤ r) := by
                        ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
                        exact ⟨fun hi => Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩), fun hi =>
                          (Nat.mul_le_mul_left j (hmono hi)).trans (Finset.mem_filter.mp (Finset.max'_mem S hne)).2⟩
                      have hrew_j : ∑ e ∈ Finset.univ.filter (fun e => j * mBlk K e ≤ n), sgnBlk K e * etaE (qBlk K k) e ω =
                          ∑ i ∈ Finset.univ.filter (· ≤ r), a_s i * etaE q_s i (fun t => ω (σ t)) := by
                        rw [← hS_eq, Finset.sum_filter, Finset.sum_filter]
                        exact (Fintype.sum_equiv σ _ _ fun _ => rfl).symm
                      rw [hrew_j]; exact h2 r
                    · rw [Finset.not_nonempty_iff_eq_empty] at hne
                      have : ∑ e ∈ Finset.univ.filter (fun e => j * mBlk K e ≤ n), sgnBlk K e * etaE (qBlk K k) e ω = 0 := by
                        rw [Finset.sum_filter, ← Fintype.sum_equiv σ _ _ (fun _ => rfl), ← Finset.sum_filter]
                        change ∑ a ∈ S, sgnBlk K (σ a) * etaE (qBlk K k) (σ a) ω = 0
                        rw [hne, Finset.sum_empty]
                      rw [this, abs_zero]; exact hlam
                _ = (J_max : ℝ) * lam := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
                _ ≤ uCutBlk k * lam := mul_le_mul_of_nonneg_right hJ_le hlam.le
          exact (mul_lt_mul_of_pos_left hlt_j (Real.rpow_pos_of_pos hn_pos _)).trans_le
            ((mul_le_mul_of_nonneg_right hn_p (mul_nonneg (uCutBlk_pos k).le hlam.le)).trans_eq hmul)
        linarith
      · have hzero : ∑ e : BlkIdx K, sgnBlk K e * (⌊(n : ℝ) / (mBlk K e : ℝ)⌋₊ : ℝ) * etaE (qBlk K k) e ω = 0 :=
          Finset.sum_eq_zero fun e _ => by
            have hm_pos : (0 : ℝ) < mBlk K e := lt_of_lt_of_le hb.hN_pos (hbb.1 e).1
            rw [Nat.floor_eq_zero.mpr ((div_lt_one hm_pos).mpr (lt_of_lt_of_le hnlt (hbb.1 e).1))]; simp
        rw [hzero, abs_zero, mul_zero] at hbig
        have : 0 < tIntBlk k 1 0 / 2 := by unfold tIntBlk; have := etaScaleBlk_pos k; positivity
        linarith
    · norm_num
    · exact le_rfl
  refine (hpull.trans hkolm).trans ?_
  have hvar : ∑ i : Fin nIdx, q_s i * (a_s i) ^ 2 ≤ 3 * kp * N ^ ((1:ℝ)/50) / L := by
    calc _ = ∑ e : BlkIdx K, qBlk K k e * (sgnBlk K e) ^ 2 := Fintype.sum_equiv σ _ _ fun _ => rfl
      _ = ∑ e : BlkIdx K, qBlk K k e := Finset.sum_congr rfl fun e _ => by rw [← sq_abs, hbb.2.1 e, one_pow, mul_one]
      _ ≤ 3 * (MBlk K k : ℝ) := hqb.hsum_all
      _ ≤ 3 * (kp * N ^ ((1:ℝ)/50) / L) := mul_le_mul_of_nonneg_left hqb.hM_le (by norm_num)
      _ = _ := by ring
  have hlam2 : lam ^ 2 = (etaScaleBlk k) ^ 2 / (64 * (uCutBlk k) ^ 2) * N ^ ((1:ℝ)/50) := by
    dsimp only [lam]; unfold tIntBlk
    rw [mul_pow, ← Real.rpow_natCast (N ^ ((1:ℝ)/100)) 2, ← Real.rpow_mul hb.hN_pos.le]
    norm_num; rw [show (K : ℝ) ^ 2 = N by dsimp only [N]; push_cast; rfl]; ring
  have hrat : (3 * kp * N ^ ((1:ℝ)/50) / L) / lam ^ 2 =
      192 * kp * (uCutBlk k) ^ 2 / ((etaScaleBlk k) ^ 2 * L) := by
    rw [hlam2]; have hN0 : N ^ ((1:ℝ)/50) ≠ 0 := (Real.rpow_pos_of_pos hb.hN_pos _).ne'
    have hL0 : L ≠ 0 := by linarith [hb.hlogN]
    have he0 : etaScaleBlk k ≠ 0 := (etaScaleBlk_pos k).ne'
    have hu0 : uCutBlk k ≠ 0 := by linarith [uCutBlk_ge1 k]
    field_simp [hN0, hL0, he0, hu0]; ring
  calc _ ≤ (3 * kp * N ^ ((1:ℝ)/50) / L) / lam ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg lam)
    _ = 192 * kp * (uCutBlk k) ^ 2 / ((etaScaleBlk k) ^ 2 * L) := hrat
    _ ≤ 1 / 1000 := by
        rw [div_le_div_iff₀ (by have := etaScaleBlk_pos k; have := hb.hlogN; positivity) (by norm_num)]
        have he1 : 1 ≤ 1 / etaScaleBlk k := by
          unfold etaScaleBlk; rw [one_div, one_div, inv_inv]; have : (1:ℝ) ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num); linarith
        have hL_bd : (10 : ℝ) ^ 50 * (uCutBlk k) ^ 2 * kp / (etaScaleBlk k) ^ 2 ≤ L := by
          refine le_trans ?_ hL_ge; unfold logThresholdBlk
          rw [div_eq_mul_inv, div_eq_mul_inv, show (etaScaleBlk k ^ 2)⁻¹ = (1 / etaScaleBlk k) ^ 2 by rw [one_div, inv_pow],
            show (etaScaleBlk k ^ 4)⁻¹ = (1 / etaScaleBlk k) ^ 4 by rw [one_div, inv_pow]]
          have h1 : (uCutBlk k) ^ 2 ≤ (uCutBlk k) ^ 4 := pow_le_pow_right₀ (uCutBlk_ge1 k) (by norm_num)
          have h2 : kp ≤ kp ^ 52 := le_self_pow₀ hkp1 (by norm_num)
          have h3 : (1 / etaScaleBlk k) ^ 2 ≤ (1 / etaScaleBlk k) ^ 4 := pow_le_pow_right₀ he1 (by norm_num)
          gcongr
        have hm := mul_le_mul_of_nonneg_left hL_bd (show 0 ≤ (etaScaleBlk k) ^ 2 by positivity)
        have hcancel : (etaScaleBlk k) ^ 2 * ((10 : ℝ) ^ 50 * (uCutBlk k) ^ 2 * kp / (etaScaleBlk k) ^ 2) =
            (10 : ℝ) ^ 50 * (uCutBlk k) ^ 2 * kp := by field_simp [(etaScaleBlk_pos k).ne']
        rw [hcancel] at hm
        nlinarith [show 0 ≤ (uCutBlk k) ^ 2 * kp by positivity]

end BH04
end