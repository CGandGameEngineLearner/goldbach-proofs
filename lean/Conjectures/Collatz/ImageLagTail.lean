import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open Filter

private lemma tailFix (f : ℕ → ℕ) (z p : ℕ) (hp : 0 < p) (he : f^[p] z = z)
    (hm : ∀ j : ℕ, 0 < j → f^[j] z = z → p ≤ j) (n : ℕ) :
    f^[n] z = z ↔ p ∣ n := by
  have hz : Function.IsPeriodicPt f p z := he
  have eq : p = Function.minimalPeriod f z :=
    le_antisymm (hm _ (hz.minimalPeriod_pos hp) (Function.isPeriodicPt_minimalPeriod f z))
      (hz.minimalPeriod_le hp)
  rw [eq]
  exact Function.isPeriodicPt_iff_minimalPeriod_dvd

private lemma tailOnce (f : ℕ → ℕ) (x z t : ℕ)
    (hn : ¬ ∃ p : ℕ, 0 < p ∧ f^[p] z = z) :
    ∀ᶠ d in Filter.atTop, f^[t+d] x ≠ z := by
  by_cases hit : ∃ k : ℕ, f^[t+k] x = z
  · obtain ⟨k,hk⟩ := hit
    refine (eventually_gt_atTop k).mono ?_
    intro d hd he
    refine hn ⟨d-k, Nat.sub_pos_of_lt hd, ?_⟩
    calc
      f^[d-k] z = f^[d-k] (f^[t+k] x) := congrArg (f^[d-k]) hk.symm
      _ = f^[t+d] x := by
        rw [← Function.iterate_add_apply, show d-k+(t+k) = t+d by omega]
      _ = z := he
  · exact Eventually.of_forall fun d hd => hit ⟨d,hd⟩

private lemma tailFinite (f g : ℕ → ℝ) (a : ℝ) (hfg : ∀ᶠ n in Filter.atTop, f n = g n)
    (hg : Filter.Tendsto (fun H : ℕ => (∑ i ∈ Finset.range H, g i) / (H : ℝ))
      Filter.atTop (nhds a)) :
    Filter.Tendsto (fun H : ℕ => (∑ i ∈ Finset.range H, f i) / (H : ℝ))
      Filter.atTop (nhds a) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hfg
  let C := (∑ i ∈ Finset.range N, f i) - ∑ i ∈ Finset.range N, g i
  have hs (H : ℕ) (hH : N ≤ H) :
      (∑ i ∈ Finset.range H, f i) = C + ∑ i ∈ Finset.range H, g i := by
    induction H, hH using Nat.le_induction with
    | base => exact (sub_add_cancel _ _).symm
    | succ H hH ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, hN H hH, add_assoc]
  have h := (tendsto_const_div_atTop_nhds_zero_nat C).add hg
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop N] with H hH
  rw [hs H hH, add_div]

private lemma tailMod (p r : ℕ) (hp : 0 < p) : Filter.Tendsto (fun H : ℕ => (∑ d ∈ Finset.range H, if p ∣ d + r then (1 : ℝ) else 0) / (H : ℝ)) Filter.atTop (nhds (1 / (p : ℝ))) := by
  let a := r + p - 1
  let f (d : ℕ) : ℝ := ((d + a) / p : ℕ)
  have hsum (H : ℕ) : (∑ d ∈ Finset.range H, if p ∣ d + r then (1 : ℝ) else 0) = f H - f 0 := by
    rw [← Finset.sum_range_sub f H]
    refine Finset.sum_congr rfl fun d _ => ?_
    have he : p ∣ d + a + 1 ↔ p ∣ d + r := by
      rw [show d + a + 1 = d + r + p by unfold a; omega]
      exact Nat.dvd_add_left (Nat.dvd_refl p)
    unfold f
    rw [show d + 1 + a = d + a + 1 by omega, Nat.succ_div, Nat.cast_add, add_sub_cancel_left]
    simp [he]
  have hm : Tendsto (fun H : ℕ => ((H + a) % p : ℕ) / (H : ℝ)) atTop (nhds 0) :=
    tendsto_bdd_div_atTop_nhds_zero
      (Eventually.of_forall (fun H => Nat.cast_nonneg _))
      (Eventually.of_forall (fun H => Nat.cast_le.mpr (Nat.mod_lt (H+a) hp).le))
      tendsto_natCast_atTop_atTop
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_const_div_atTop_nhds_zero_nat ((a % p : ℕ) : ℝ))).sub hm
  rw [add_zero, sub_zero] at h
  refine (h.div_const (p : ℝ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with H hH
  have he (d : ℕ) : (((d+a) % p : ℕ) : ℝ) + (p : ℝ) * f d = (d : ℝ) + (a : ℝ) := by
    unfold f
    exact_mod_cast Nat.mod_add_div (d+a) p
  have h0 := he 0
  simp only [zero_add, Nat.cast_zero] at h0
  have hH' : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [hsum, eq_div_iff hH', div_mul_eq_mul_div, div_eq_iff hp', sub_mul, add_mul,
    div_mul_cancel₀ _ hH', div_mul_cancel₀ _ hH']
  linarith [he H]

theorem Conjectures.Collatz.ImageLagTail : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; ∀ N D : ℕ, 0 < N → 0 < D → (let R : ℕ → ℕ → Prop := fun x d => V (N + d) x = V N (x + 1); let A : ℕ → ℕ → Prop := fun x p => 0 < p ∧ V p (V N (x + 1)) = V N (x + 1); let w : ℕ → ℝ := fun x => if e : ∃ p : ℕ, A x p then (if (∃ d : ℕ, R x d) ∧ ¬ (Nat.find e ∣ D) then (2 : ℝ) / (Nat.find e : ℝ) else 0) else 0; let E : ℕ → ℕ := fun H => ∑ x ∈ Finset.Icc 1 N, ((Finset.range H).filter (fun d => ¬ (R x d ↔ R x (d + D)))).card; Filter.Tendsto (fun H : ℕ => (E H : ℝ) / H) Filter.atTop (nhds (∑ x ∈ Finset.Icc 1 N, w x))))) := by
  classical
  intro T V N D _ _ R A w E
  have hv (n u : ℕ) : V n u = T^[n] u := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change T (V n u) = _
      rw [ih, Function.iterate_succ_apply']
  let f (x d : ℕ) : ℝ := if ¬ (R x d ↔ R x (d+D)) then 1 else 0
  have row (x : ℕ) : Tendsto (fun H : ℕ => (∑ d ∈ Finset.range H, f x d) / (H : ℝ))
      atTop (nhds (w x)) := by
    let z := V N (x+1)
    have hr (d : ℕ) : R x d ↔ T^[N+d] x = z := by
      change V (N+d) x = z ↔ _
      rw [hv (N+d) x]
    have ha (p : ℕ) : A x p ↔ 0 < p ∧ T^[p] z = z := by
      change 0 < p ∧ V p z = z ↔ _
      rw [hv p z]
    have vanish (hw : w x = 0) (hf : ∀ᶠ d in atTop, R x d ↔ R x (d+D)) :
        Tendsto (fun H : ℕ => (∑ d ∈ Finset.range H, f x d) / (H : ℝ))
          atTop (nhds (w x)) := by
      rw [hw]
      refine tailFinite _ (fun _ => 0) _ ?_ ?_
      · filter_upwards [hf] with d hd
        exact ite_eq_right (not_not.mpr hd)
      · simpa only [Finset.sum_const_zero, zero_div] using
          (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))
    by_cases e : ∃ p, A x p
    · let p := Nat.find e
      have hpA : A x p := Nat.find_spec e
      obtain ⟨hp,he⟩ := (ha p).mp hpA
      have hm : ∀ j : ℕ, 0 < j → T^[j] z = z → p ≤ j :=
        fun j hj h => Nat.find_min' e ((ha j).mpr ⟨hj,h⟩)
      by_cases hit : ∃ d, R x d
      · obtain ⟨s, hs⟩ := hit
        let r := s * p - s
        have hsp := Nat.le_mul_of_pos_right s hp
        have rep (d : ℕ) (hd : s ≤ d) : R x d ↔ p ∣ d+r := by
          rw [hr, show N + d = d - s + (N + s) by omega,
            Function.iterate_add_apply, (hr s).mp hs, tailFix T z p hp he hm,
            show d + r = s*p + (d-s) by unfold r; omega,
            Nat.dvd_add_right (dvd_mul_left p s)]
        by_cases hd : p ∣ D
        · refine vanish ?_ ?_
          · simp [w, e, show Nat.find e ∣ D from hd]
          · filter_upwards [eventually_ge_atTop s] with d h
            rw [rep d h, rep (d+D) (by omega), show d+D+r = d+r+D by omega,
              Nat.dvd_add_left hd]
        · have hw : w x = 2 / (p : ℝ) := by
            unfold w
            rw [dite_eq_left e, ite_eq_left (And.intro (show ∃ d, R x d from ⟨s,hs⟩) hd)]
          rw [hw]
          let g (d : ℕ) : ℝ := (if p ∣ d+r then 1 else 0) +
            (if p ∣ d+(D+r) then 1 else 0)
          refine tailFinite _ g _ ?_ ?_
          · filter_upwards [eventually_ge_atTop s] with d h
            have clash (h1 : p ∣ d+r) (h2 : p ∣ d+(D+r)) : False :=
              hd ((Nat.dvd_add_right h1).mp (by rwa [show d+r+D = d+(D+r) by omega]))
            unfold f g
            simp only [rep d h, rep (d+D) (by omega), Nat.add_assoc d D r]
            by_cases h1 : p ∣ d+r
            · simp [h1, show ¬ p ∣ d+(D+r) from clash h1]
            · by_cases h2 : p ∣ d+(D+r) <;> simp [h1, h2]
          · have h := (tailMod p r hp).add (tailMod p (D+r) hp)
            rw [← add_div, one_add_one_eq_two] at h
            simpa only [g, Finset.sum_add_distrib, add_div] using h
      · apply vanish
        · simp [w, e, hit]
        · exact Eventually.of_forall fun d => iff_of_false
            (fun h => hit ⟨d,h⟩) (fun h => hit ⟨d+D,h⟩)
    · have once := tailOnce T x z N (fun ⟨p,hp⟩ => e ⟨p, (ha p).mpr hp⟩)
      apply vanish
      · simp [w, e]
      · obtain ⟨s,hs⟩ := eventually_atTop.mp once
        filter_upwards [eventually_ge_atTop s] with d h
        rw [hr,hr]
        exact iff_of_false (hs d h) (hs _ (by omega))
  refine (tendsto_finsetSum (Finset.Icc 1 N) (fun x _ => row x)).congr' ?_
  exact Eventually.of_forall fun H => by
    simp only [f, E, Nat.cast_sum, Finset.natCast_card_filter, div_eq_mul_inv, Finset.sum_mul]
