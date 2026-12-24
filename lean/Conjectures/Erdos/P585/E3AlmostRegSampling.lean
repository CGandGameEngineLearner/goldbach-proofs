import Mathlib
import Conjectures.Erdos.P585.E3AlmostRegCore

namespace Conjectures.Erdos.P585

open Finset

/-!
# External Theorem E3: Case II Equalized Randomized Sampling Module

Provides the K_{4,4}-free overlap counting bounds (`card_large_overlap_le_16`,
`card_overlap_ge3_le`) and the core equalized non-uniform product-Bernoulli sampling step
(`case2_random_sampling`) for Janzer-Sudakov Theorem 5.3.
-/

section Case2RandomSampling

private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hps (le_trans hfa hga)

private lemma choose3_mul6 (k : ℕ) :
    6 * k.choose 3 = k * (k - 1) * (k - 2) := by
  by_cases hk : k < 3
  · interval_cases k <;> decide
  · push Not at hk
    have h1 := Nat.descFactorial_eq_factorial_mul_choose k 3
    have hfact : Nat.factorial 3 = 6 := by decide
    rw [hfact] at h1
    rw [← h1]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
    ring

/-- Double-counting bound for the `ℓ > r / 2` overlap regime under K_{4,4}-freeness:
at most 16 other neighbors `w' ≠ w` of `u` share more than `r / 2` additional neighbors with `w`. -/
private lemma card_large_overlap_le_16 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (adj : α → β → Prop) [DecidableRel adj]
    (hfree : BipK44Free A B adj) (r : ℕ) (hr : 10 ≤ r)
    {u : α} (huA : u ∈ A) {w : β} (hwB : w ∈ B) (hadj_uw : adj u w)
    (hdegw : degR A adj w ≤ r) :
    let Tw := (A.filter (fun z => adj z w)).erase u
    (B.filter (fun w' => adj u w' ∧ w' ≠ w ∧ r / 2 < (Tw.filter (fun z => adj z w')).card)).card ≤ 16 := by
  intro Tw
  let Big : Finset β :=
    B.filter (fun w' => adj u w' ∧ w' ≠ w ∧ r / 2 < (Tw.filter (fun z => adj z w')).card)
  let F3 : Finset (Finset α) := Tw.powersetCard 3
  have hTw_card : Tw.card ≤ r - 1 := by
    have hu_in : u ∈ A.filter (fun z => adj z w) := Finset.mem_filter.mpr ⟨huA, hadj_uw⟩
    have h1 : Tw.card + 1 = (A.filter (fun z => adj z w)).card := Finset.card_erase_add_one hu_in
    change Tw.card + 1 = degR A adj w at h1
    omega
  have hleft :
      Big.card * (r / 2 + 1).choose 3 ≤
        ∑ w' ∈ Big, ∑ S ∈ F3, (if ∀ z ∈ S, adj z w' then (1 : ℕ) else 0) := by
    have h1 : ∀ w' ∈ Big,
        (r / 2 + 1).choose 3 ≤ ∑ S ∈ F3, (if ∀ z ∈ S, adj z w' then (1 : ℕ) else 0) := by
      intro w' hw'
      rw [Finset.sum_boole, Nat.cast_id]
      have hfilt : F3.filter (fun S => ∀ z ∈ S, adj z w') = (Tw.filter (fun z => adj z w')).powersetCard 3 := by
        ext S
        simp only [F3, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨fun x hx => ⟨h1 hx, h3 x hx⟩, h2⟩,
          fun ⟨h1, h2⟩ => ⟨⟨fun x hx => (h1 hx).1, h2⟩, fun x hx => (h1 hx).2⟩⟩
      rw [hfilt, Finset.card_powersetCard]
      have hgt := (Finset.mem_filter.mp hw').2.2.2
      exact Nat.choose_le_choose 3 (by omega)
    calc
      Big.card * (r / 2 + 1).choose 3 = ∑ _w' ∈ Big, (r / 2 + 1).choose 3 := by simp
      _ ≤ ∑ w' ∈ Big, ∑ S ∈ F3, (if ∀ z ∈ S, adj z w' then (1 : ℕ) else 0) := Finset.sum_le_sum h1
  have hright :
      ∑ S ∈ F3, ∑ w' ∈ Big, (if ∀ z ∈ S, adj z w' then (1 : ℕ) else 0) ≤ 2 * (r - 1).choose 3 := by
    have hle : ∀ S ∈ F3, ∑ w' ∈ Big, (if ∀ z ∈ S, adj z w' then (1 : ℕ) else 0) ≤ 2 := by
      intro S hS
      rw [Finset.sum_boole, Nat.cast_id]
      obtain ⟨hSTw, hS3⟩ := Finset.mem_powersetCard.mp hS
      have hu_nS : u ∉ S := fun huS => (Finset.notMem_erase u _) (hSTw huS)
      by_contra hgt
      push Not at hgt
      obtain ⟨T0, hT0sub, hT0card⟩ := Finset.exists_subset_card_eq hgt
      have hw_nT0 : w ∉ T0 := fun hwT0 => (Finset.mem_filter.mp (Finset.mem_filter.mp (hT0sub hwT0)).1).2.2.1 rfl
      let S4 : Finset α := insert u S
      let T4 : Finset β := insert w T0
      have hS4_sub : S4 ⊆ A := by
        refine Finset.insert_subset_iff.mpr ⟨huA, ?_⟩
        exact Finset.Subset.trans hSTw (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.filter_subset _ A))
      have hT4_sub : T4 ⊆ B := by
        refine Finset.insert_subset_iff.mpr ⟨hwB, ?_⟩
        exact Finset.Subset.trans hT0sub (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ B))
      refine hfree S4 hS4_sub (by rw [Finset.card_insert_of_notMem hu_nS, hS3])
        T4 hT4_sub (by rw [Finset.card_insert_of_notMem hw_nT0, hT0card]) ?_
      intro z hz x hx
      rcases Finset.mem_insert.mp hx with rfl | hxT0
      · rcases Finset.mem_insert.mp hz with rfl | hzS
        · exact hadj_uw
        · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hSTw hzS))).2
      · have hx_filt := Finset.mem_filter.mp (hT0sub hxT0)
        rcases Finset.mem_insert.mp hz with rfl | hzS
        · exact (Finset.mem_filter.mp hx_filt.1).2.1
        · exact hx_filt.2 z hzS
    calc
      ∑ S ∈ F3, ∑ w' ∈ Big, (if ∀ z ∈ S, adj z w' then (1 : ℕ) else 0)
          ≤ ∑ _S ∈ F3, 2 := Finset.sum_le_sum hle
      _ = F3.card * 2 := by simp
      _ = 2 * Tw.card.choose 3 := by rw [Finset.card_powersetCard, mul_comm]
      _ ≤ 2 * (r - 1).choose 3 := Nat.mul_le_mul_left 2 (Nat.choose_le_choose 3 hTw_card)
  rw [Finset.sum_comm] at hleft
  have hcomb : Big.card * (r / 2 + 1).choose 3 ≤ 2 * (r - 1).choose 3 := le_trans hleft hright
  have h6_big : 6 * (Big.card * (r / 2 + 1).choose 3) ≤ 6 * (2 * (r - 1).choose 3) :=
    Nat.mul_le_mul_left 6 hcomb
  have hlhs : 6 * (Big.card * (r / 2 + 1).choose 3) =
      Big.card * ((r / 2 + 1) * (r / 2) * (r / 2 - 1)) := by
    have h1 := choose3_mul6 (r / 2 + 1)
    have h2 : r / 2 + 1 - 1 = r / 2 := by omega
    have h3 : r / 2 + 1 - 2 = r / 2 - 1 := by omega
    rw [h2, h3] at h1
    nlinarith only [h1]
  have hrhs : 6 * (2 * (r - 1).choose 3) = 2 * ((r - 1) * (r - 2) * (r - 3)) := by
    have h1 := choose3_mul6 (r - 1)
    have h2 : r - 1 - 1 = r - 2 := by omega
    have h3 : r - 1 - 2 = r - 3 := by omega
    rw [h2, h3] at h1
    nlinarith only [h1]
  rw [hlhs, hrhs] at h6_big
  have hprod_le : (r - 1) * (r - 2) * (r - 3) ≤ 8 * ((r / 2 + 1) * (r / 2) * (r / 2 - 1)) := by
    have ha : r - 1 ≤ 2 * (r / 2 + 1) := by omega
    have hb : r - 2 ≤ 2 * (r / 2) := by omega
    have hc : r - 3 ≤ 2 * (r / 2 - 1) := by omega
    have h1 : (r - 1) * (r - 2) ≤ (2 * (r / 2 + 1)) * (2 * (r / 2)) := Nat.mul_le_mul ha hb
    have h2 : (r - 1) * (r - 2) * (r - 3) ≤ (2 * (r / 2 + 1)) * (2 * (r / 2)) * (2 * (r / 2 - 1)) :=
      Nat.mul_le_mul h1 hc
    nlinarith only [h2]
  have hpos_den : 0 < (r / 2 + 1) * (r / 2) * (r / 2 - 1) := by
    have h1 : 0 < r / 2 + 1 := by omega
    have h2 : 0 < r / 2 := by omega
    have h3 : 0 < r / 2 - 1 := by omega
    positivity
  change Big.card ≤ 16
  exact Nat.le_of_mul_le_mul_right (by nlinarith only [h6_big, hprod_le]) hpos_den

/-- Count pairs `(w, w')` with `w ≠ w'` in `N(u)` sharing at least 3 other neighbors with `w`:
at most `3 * r^3` such `w'` for each `w`. -/
private lemma card_overlap_ge3_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (adj : α → β → Prop) [DecidableRel adj]
    (hfree : BipK44Free A B adj) (r : ℕ)
    {u : α} (huA : u ∈ A) {w : β}
    (hdegw : degR A adj w ≤ r) :
    let Tw := (A.filter (fun z => adj z w)).erase u
    (B.filter (fun w' => adj u w' ∧ w' ≠ w ∧ 3 ≤ (Tw.filter (fun z => adj z w')).card)).card ≤
      3 * r ^ 3 := by
  intro Tw
  let Med : Finset β :=
    B.filter (fun w' => adj u w' ∧ w' ≠ w ∧ 3 ≤ (Tw.filter (fun z => adj z w')).card)
  let F3 : Finset (Finset α) := Tw.powersetCard 3
  have hsub : Med ⊆ F3.biUnion (fun S => B.filter (fun w' => adj u w' ∧ ∀ z ∈ S, adj z w')) := by
    intro w' hw'
    obtain ⟨hw'B, huw', _, hge3⟩ := Finset.mem_filter.mp hw'
    obtain ⟨S, hSsub, hS3⟩ := Finset.exists_subset_card_eq hge3
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hSsub (Finset.filter_subset _ Tw), hS3⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hw'B, huw', fun z hz => (Finset.mem_filter.mp (hSsub hz)).2⟩
  have hpiece : ∀ S ∈ F3, (B.filter (fun w' => adj u w' ∧ ∀ z ∈ S, adj z w')).card ≤ 3 := by
    intro S hS
    obtain ⟨hSTw, hS3⟩ := Finset.mem_powersetCard.mp hS
    have hu_nS : u ∉ S := fun huS => (Finset.notMem_erase u _) (hSTw huS)
    by_contra hgt
    push Not at hgt
    obtain ⟨T4, hT4sub, hT4card⟩ := Finset.exists_subset_card_eq hgt
    let S4 : Finset α := insert u S
    have hS4_sub : S4 ⊆ A :=
      Finset.insert_subset_iff.mpr ⟨huA,
        Finset.Subset.trans hSTw (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.filter_subset _ A))⟩
    refine hfree S4 hS4_sub (by rw [Finset.card_insert_of_notMem hu_nS, hS3])
      T4 (Finset.Subset.trans hT4sub (Finset.filter_subset _ B)) hT4card ?_
    intro z hz x hx
    have hx_f := Finset.mem_filter.mp (hT4sub hx)
    rcases Finset.mem_insert.mp hz with rfl | hzS
    · exact hx_f.2.1
    · exact hx_f.2.2 z hzS
  have hTw_le : Tw.card ≤ r :=
    le_trans (Finset.card_le_card (Finset.erase_subset _ _)) hdegw
  have hchoose_le : r.choose 3 ≤ r ^ 3 := by
    have h1 := choose3_mul6 r
    have h2 : r * (r - 1) * (r - 2) ≤ r * r * r :=
      Nat.mul_le_mul (Nat.mul_le_mul_left r (Nat.sub_le r 1)) (Nat.sub_le r 2)
    have h3 : r * r * r = r ^ 3 := by ring
    omega
  calc
    Med.card
        ≤ (F3.biUnion (fun S => B.filter (fun w' => adj u w' ∧ ∀ z ∈ S, adj z w'))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ S ∈ F3, (B.filter (fun w' => adj u w' ∧ ∀ z ∈ S, adj z w')).card := Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ F3, 3 := Finset.sum_le_sum hpiece
    _ = 3 * Tw.card.choose 3 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, mul_comm]
    _ ≤ 3 * r.choose 3 := Nat.mul_le_mul_left 3 (Nat.choose_le_choose 3 hTw_le)
    _ ≤ 3 * r ^ 3 := Nat.mul_le_mul_left 3 hchoose_le

/-- Algebraic setup for the equalized sampling parameter `q` in Case II. -/
private lemma case2_q_bounds (r r' : ℕ) (hr : 1000 ≤ r) (hr'_eq : r' = r / 28)
    (tm : ℝ) (htm : 100 * (r : ℝ) ≤ tm) :
    let Dm1 : ℝ := (2 : ℝ) ^ (tm * (1 + 1 / (20 * (r : ℝ))))
    let Dlow : ℝ := (2 : ℝ) ^ tm / 2800
    let q : ℝ := (r' : ℝ) ^ (1 / ((r - 1 : ℕ) : ℝ)) * Dlow ^ (-(r : ℝ) / ((r - 1 : ℕ) : ℝ))
    (2 : ℝ) ^ (tm - 12) ≤ Dlow ∧
    1 ≤ Dlow ∧
    0 < q ∧
    (q * Dlow) ^ r = q * (r' : ℝ) ∧
    (q * Dlow) ^ (r - 1) = (r' : ℝ) / Dlow ∧
    q * Dm1 ≤ (1 : ℝ) / 1000 ∧
    q * Dlow ≤ 1 := by
  intro Dm1 Dlow q
  have hr1000 : (1000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hr'_ge : 35 ≤ r' := by omega
  have hr'_pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast (by omega : 0 < r')
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
  have htm_pos : 0 < tm := by linarith
  have hDm_pos : 0 < (2 : ℝ) ^ tm := Real.rpow_pos_of_pos (by norm_num) _
  have hDm1_pos : 0 < Dm1 := Real.rpow_pos_of_pos (by norm_num) _
  have hDlow_pos : 0 < Dlow := div_pos hDm_pos (by norm_num)
  have hDlow_lb : (2 : ℝ) ^ (tm - 12) ≤ Dlow := by
    dsimp only [Dlow]
    rw [Real.rpow_sub (by norm_num)]
    have h212 : (2800 : ℝ) ≤ (2 : ℝ) ^ (12 : ℝ) := by
      have : (2 : ℝ) ^ (12 : ℝ) = (2 : ℝ) ^ (12 : ℕ) := Real.rpow_natCast 2 12
      rw [this]; norm_num
    exact div_le_div_of_nonneg_left (le_of_lt hDm_pos) (by norm_num) h212
  have hDlow_ge1 : 1 ≤ Dlow := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (tm - 12) := Real.one_le_rpow (by norm_num) (by linarith)
    linarith
  have hq_pos : 0 < q := mul_pos (Real.rpow_pos_of_pos hr'_pos _) (Real.rpow_pos_of_pos hDlow_pos _)
  have hq_eq : q ^ (r - 1) * Dlow ^ r = (r' : ℝ) := by
    have h1 : q ^ (r - 1) = (r' : ℝ) * Dlow ^ (-(r : ℝ)) := by
      dsimp only [q]
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (le_of_lt hr'_pos), ← Real.rpow_mul (le_of_lt hDlow_pos)]
      have hc1 : (1 / ((r - 1 : ℕ) : ℝ)) * ((r - 1 : ℕ) : ℝ) = 1 :=
        one_div_mul_cancel (ne_of_gt hr1_pos)
      have hc2 : (-(r : ℝ) / ((r - 1 : ℕ) : ℝ)) * ((r - 1 : ℕ) : ℝ) = -(r : ℝ) :=
        div_mul_cancel₀ _ (ne_of_gt hr1_pos)
      rw [hc1, hc2, Real.rpow_one]
    rw [h1, mul_assoc, ← Real.rpow_natCast Dlow r, ← Real.rpow_add hDlow_pos]
    simp
  have hqDlow_r : (q * Dlow) ^ r = q * (r' : ℝ) := by
    have hr_succ : r = (r - 1) + 1 := by omega
    calc
      (q * Dlow) ^ r = q ^ ((r - 1) + 1) * Dlow ^ r := by rw [mul_pow, ← hr_succ]
      _ = q * (q ^ (r - 1) * Dlow ^ r) := by rw [pow_succ]; ring
      _ = q * (r' : ℝ) := by rw [hq_eq]
  have hqDlow_r1 : (q * Dlow) ^ (r - 1) = (r' : ℝ) / Dlow := by
    rw [mul_pow, eq_div_iff (ne_of_gt hDlow_pos)]
    have hr_succ : r = (r - 1) + 1 := by omega
    calc
      q ^ (r - 1) * Dlow ^ (r - 1) * Dlow = q ^ (r - 1) * Dlow ^ ((r - 1) + 1) := by
        rw [pow_succ]; ring
      _ = (r' : ℝ) := by rw [← hr_succ, hq_eq]
  have hqDm1_tiny : q * Dm1 ≤ (2 : ℝ) ^ (-(80 : ℝ)) := by
    have hpow_le : (q * Dm1) ^ (r - 1) ≤ ((2 : ℝ) ^ (-(80 : ℝ))) ^ (r - 1) := by
      have h1 : (q * Dm1) ^ (r - 1) = (r' : ℝ) * Dm1 ^ (r - 1) / Dlow ^ r := by
        rw [mul_pow, eq_div_iff (ne_of_gt (pow_pos hDlow_pos r))]
        calc
          q ^ (r - 1) * Dm1 ^ (r - 1) * Dlow ^ r = (q ^ (r - 1) * Dlow ^ r) * Dm1 ^ (r - 1) := by ring
          _ = (r' : ℝ) * Dm1 ^ (r - 1) := by rw [hq_eq]
      rw [h1]
      have hr'_le_pow : (r' : ℝ) ≤ (2 : ℝ) ^ (r : ℝ) := by
        have hnat : r' ≤ 2 ^ r := le_trans (by omega : r' ≤ r) (le_of_lt (Nat.lt_two_pow_self))
        have hr_c : (r' : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast hnat
        rwa [← Real.rpow_natCast] at hr_c
      have hDm1_pow : Dm1 ^ (r - 1) = (2 : ℝ) ^ (((r - 1 : ℕ) : ℝ) * (tm * (1 + 1 / (20 * (r : ℝ))))) := by
        dsimp only [Dm1]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        ring_nf
      have hDlow_pow : (2 : ℝ) ^ ((r : ℝ) * (tm - 12)) ≤ Dlow ^ r := by
        calc
          (2 : ℝ) ^ ((r : ℝ) * (tm - 12)) = ((2 : ℝ) ^ (tm - 12)) ^ (r : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
          _ ≤ Dlow ^ r := pow_le_pow_left₀ (by positivity) hDlow_lb r
      have hrhs_eq : ((2 : ℝ) ^ (-(80 : ℝ))) ^ (r - 1) = (2 : ℝ) ^ (-(80 : ℝ) * ((r - 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      rw [hrhs_eq]
      have hnum_le :
          (r' : ℝ) * Dm1 ^ (r - 1) ≤ (2 : ℝ) ^ ((r : ℝ) + ((r - 1 : ℕ) : ℝ) * (tm * (1 + 1 / (20 * (r : ℝ))))) := by
        rw [Real.rpow_add (by norm_num), ← hDm1_pow]
        exact mul_le_mul_of_nonneg_right hr'_le_pow (by positivity)
      have hdiv_le :
          (r' : ℝ) * Dm1 ^ (r - 1) / Dlow ^ r ≤
            (2 : ℝ) ^ ((r : ℝ) + ((r - 1 : ℕ) : ℝ) * (tm * (1 + 1 / (20 * (r : ℝ)))) - (r : ℝ) * (tm - 12)) := by
        rw [Real.rpow_sub (by norm_num)]
        exact div_le_div₀ (by positivity) hnum_le (by positivity) hDlow_pow
      refine le_trans hdiv_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hr1_cast]
      have hterm : ((r : ℝ) - 1) * (tm * (1 + 1 / (20 * (r : ℝ)))) ≤ ((r : ℝ) - 19 / 20) * tm := by
        have h1 : ((r : ℝ) - 1) * (1 + 1 / (20 * (r : ℝ))) = (r : ℝ) - 19 / 20 - 1 / (20 * (r : ℝ)) := by
          field_simp [ne_of_gt hr_pos]; ring
        have h2 : (r : ℝ) - 19 / 20 - 1 / (20 * (r : ℝ)) ≤ (r : ℝ) - 19 / 20 := by
          have : 0 < 1 / (20 * (r : ℝ)) := by positivity
          linarith
        nlinarith only [h1, h2, htm_pos]
      nlinarith only [hterm, htm, hr_pos]
    have hroot := Real.rpow_le_rpow (by positivity) hpow_le (by positivity : (0 : ℝ) ≤ 1 / ((r - 1 : ℕ) : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (ne_of_gt hr1_pos), Real.rpow_one, Real.rpow_one] at hroot
    exact hroot
  have hqDm1_le_inv1000 : q * Dm1 ≤ (1 : ℝ) / 1000 := by
    have h1 : (2 : ℝ) ^ (-(80 : ℝ)) ≤ (2 : ℝ) ^ (-(10 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (-(10 : ℝ)) = (1 : ℝ) / 1024 := by
      rw [Real.rpow_neg (by norm_num)]
      have h10 : (2 : ℝ) ^ (10 : ℝ) = (2 : ℝ) ^ (10 : ℕ) := Real.rpow_natCast 2 10
      rw [h10]; norm_num
    exact le_trans hqDm1_tiny (le_trans h1 (by rw [h2]; norm_num))
  have hqDlow_le1 : q * Dlow ≤ 1 := by
    have h1 : Dlow ≤ Dm1 := by
      dsimp only [Dlow, Dm1]
      have h2 : (2 : ℝ) ^ tm ≤ (2 : ℝ) ^ (tm * (1 + 1 / (20 * (r : ℝ)))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : 0 ≤ tm * (1 / (20 * (r : ℝ))) := by positivity
          linarith)
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left h1 (le_of_lt hq_pos)) (by linarith)
  exact ⟨hDlow_lb, hDlow_ge1, hq_pos, hqDlow_r, hqDlow_r1, hqDm1_le_inv1000, hqDlow_le1⟩

/-- Product-Bernoulli inclusion probabilities for singletons and pairs of clones in `B4`. -/
private lemma case2_bernoulli_probs {V : Type*} [DecidableEq V]
    (A4 : Finset V) (B4 : Finset (V × ℕ)) (adj4 : V → (V × ℕ) → Prop) [DecidableRel adj4]
    (p : V → ℝ) (q Dlow : ℝ) (r r' : ℕ)
    (hq_pos : 0 < q) (hDlow_pos : 0 < Dlow) (hqDlow_le1 : q * Dlow ≤ 1)
    (hqDlow_r : (q * Dlow) ^ r = q * (r' : ℝ))
    (hp_lb : ∀ u ∈ A4, q * Dlow ≤ p u)
    (hdegB4_ub : ∀ w ∈ B4, degR A4 adj4 w ≤ r) :
    let nbA : (V × ℕ) → Finset V := fun w => A4.filter (fun u => adj4 u w)
    let ρ : (V × ℕ) → ℝ := fun w => (q * Dlow) ^ r / (∏ u ∈ nbA w, p u)
    let Wprod : Finset V → Finset (V × ℕ) → ℝ :=
      fun U Vk => bernoulliWeight A4 p U * bernoulliWeight B4 ρ Vk
    (∀ w ∈ B4, 0 ≤ ρ w ∧ ρ w ≤ 1) ∧
    (∀ w ∈ B4,
      ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
        Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk then (1 : ℝ) else 0) = q * (r' : ℝ)) ∧
    (∀ w ∈ B4, ∀ w' ∈ B4, w ≠ w' →
      ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
        Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0) =
          (q * (r' : ℝ)) ^ 2 / (∏ z ∈ nbA w ∩ nbA w', p z)) := by
  intro nbA ρ Wprod
  have hp_pos : ∀ u ∈ A4, 0 < p u :=
    fun u hu => lt_of_lt_of_le (mul_pos hq_pos hDlow_pos) (hp_lb u hu)
  have hprod_pos : ∀ w ∈ B4, 0 < ∏ u ∈ nbA w, p u :=
    fun w _ => Finset.prod_pos (fun u hu => hp_pos u (Finset.mem_filter.mp hu).1)
  have hρ_range : ∀ w ∈ B4, 0 ≤ ρ w ∧ ρ w ≤ 1 := by
    intro w hw
    refine ⟨div_nonneg (by positivity) (le_of_lt (hprod_pos w hw)), ?_⟩
    dsimp only [ρ]
    rw [div_le_one (hprod_pos w hw)]
    have h1 : (q * Dlow) ^ (nbA w).card ≤ ∏ u ∈ nbA w, p u := by
      calc
        (q * Dlow) ^ (nbA w).card = ∏ _u ∈ nbA w, (q * Dlow) := by simp
        _ ≤ ∏ u ∈ nbA w, p u :=
          prod_le_prod_nonneg (nbA w) _ p (fun _ _ => by positivity)
            (fun u hu => hp_lb u (Finset.mem_filter.mp hu).1)
    have h2 : (q * Dlow) ^ r ≤ (q * Dlow) ^ (nbA w).card :=
      pow_le_pow_of_le_one (by positivity) hqDlow_le1 (hdegB4_ub w hw)
    exact le_trans h2 h1
  have hB'_prob : ∀ w ∈ B4,
      ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
        Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk then (1 : ℝ) else 0) = q * (r' : ℝ) := by
    intro w hw
    have hfac : ∀ U Vk,
        Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk then (1 : ℝ) else 0) =
          (bernoulliWeight A4 p U * (if nbA w ⊆ U then (1 : ℝ) else 0)) *
            (bernoulliWeight B4 ρ Vk * (if w ∈ Vk then (1 : ℝ) else 0)) := by
      intro U Vk
      dsimp only [Wprod]
      by_cases h1 : nbA w ⊆ U <;> by_cases h2 : w ∈ Vk <;> simp [h1, h2]
    simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [sum_bernoulliWeight_subset A4 p (nbA w) (Finset.filter_subset _ A4),
      sum_bernoulliWeight_mem B4 ρ hw]
    dsimp only [ρ]
    rw [mul_div_cancel₀ _ (ne_of_gt (hprod_pos w hw)), hqDlow_r]
  have hB'_pair_prob : ∀ w ∈ B4, ∀ w' ∈ B4, w ≠ w' →
      ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
        Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0) =
          (q * (r' : ℝ)) ^ 2 / (∏ z ∈ nbA w ∩ nbA w', p z) := by
    intro w hw w' hw' hne
    have hfac : ∀ U Vk,
        Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0) =
          (bernoulliWeight A4 p U * (if nbA w ∪ nbA w' ⊆ U then (1 : ℝ) else 0)) *
            (bernoulliWeight B4 ρ Vk * (if w ∈ Vk ∧ w' ∈ Vk then (1 : ℝ) else 0)) := by
      intro U Vk
      dsimp only [Wprod]
      have hiff : (nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk) ↔
          (nbA w ∪ nbA w' ⊆ U) ∧ (w ∈ Vk ∧ w' ∈ Vk) := by
        rw [Finset.union_subset_iff]; tauto
      by_cases h1 : nbA w ∪ nbA w' ⊆ U <;> by_cases h2 : w ∈ Vk ∧ w' ∈ Vk
      · have h12 : nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk := hiff.mpr ⟨h1, h2⟩
        simp [h12, h1]
      · have hn : ¬ (nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk) := fun h => h2 (hiff.mp h).2
        simp [hn, h2]
      · have hn : ¬ (nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk) := fun h => h1 (hiff.mp h).1
        simp [hn, h1]
      · have hn : ¬ (nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk) := fun h => h1 (hiff.mp h).1
        simp [hn, h1]
    simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [sum_bernoulliWeight_subset A4 p (nbA w ∪ nbA w')
          (Finset.union_subset (Finset.filter_subset _ A4) (Finset.filter_subset _ A4)),
      sum_bernoulliWeight_pair B4 ρ hw hw' hne]
    have hpi := Finset.prod_union_inter (s₁ := nbA w) (s₂ := nbA w') (f := p)
    have hinter_pos : 0 < ∏ z ∈ nbA w ∩ nbA w', p z :=
      Finset.prod_pos (fun z hz => hp_pos z (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).1)
    have hunion_eq : ∏ z ∈ nbA w ∪ nbA w', p z =
        (∏ z ∈ nbA w, p z) * (∏ z ∈ nbA w', p z) / (∏ z ∈ nbA w ∩ nbA w', p z) := by
      rw [eq_div_iff (ne_of_gt hinter_pos)]
      exact hpi
    rw [hunion_eq]
    dsimp only [ρ]
    have hp1 := ne_of_gt (hprod_pos w hw)
    have hp2 := ne_of_gt (hprod_pos w' hw')
    have hpi_ne := ne_of_gt hinter_pos
    rw [← hqDlow_r]
    field_simp [hp1, hp2, hpi_ne]
  exact ⟨hρ_range, hB'_prob, hB'_pair_prob⟩

/-- Per-vertex second-moment bound `E[1_{u ∈ U} * deg_{B'}(u)^2] ≤ p(u) * (2 * r'^2)`. -/
private lemma case2_second_moment_u {V : Type*} [DecidableEq V]
    (A4 : Finset V) (B4 : Finset (V × ℕ)) (adj4 : V → (V × ℕ) → Prop) [DecidableRel adj4]
    (hfree4 : BipK44Free A4 B4 adj4)
    (r r' : ℕ) (hr : 1000 ≤ r) (hr'_eq : r' = r / 28)
    (tm q : ℝ) (htm : 100 * (r : ℝ) ≤ tm)
    (hq_pos : 0 < q)
    (hDlow_lb : (2 : ℝ) ^ (tm - 12) ≤ (2 : ℝ) ^ tm / 2800)
    (hDlow_ge1 : 1 ≤ (2 : ℝ) ^ tm / 2800)
    (hqDlow_le1 : q * ((2 : ℝ) ^ tm / 2800) ≤ 1)
    (hqDlow_r1 : (q * ((2 : ℝ) ^ tm / 2800)) ^ (r - 1) = (r' : ℝ) / ((2 : ℝ) ^ tm / 2800))
    (hdegA4_lb : ∀ u ∈ A4, (2 : ℝ) ^ tm / 2800 ≤ (degL B4 adj4 u : ℝ))
    (hdegB4_ub : ∀ w ∈ B4, degR A4 adj4 w ≤ r)
    (hcodeg4 : ∀ u ∈ A4, ∀ u' ∈ A4, u ≠ u' →
      (codegL B4 adj4 u u' : ℝ) ≤ 4 * ((2 : ℝ) ^ (tm * (1 + 1 / (20 * (r : ℝ))))) ^ ((3 : ℝ) / 4))
    (Wprod : Finset V → Finset (V × ℕ) → ℝ)
    (hB'_prob : ∀ w ∈ B4,
      ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
        Wprod U Vk * (if A4.filter (fun u => adj4 u w) ⊆ U ∧ w ∈ Vk then (1 : ℝ) else 0) = q * (r' : ℝ))
    (hB'_pair_prob : ∀ w ∈ B4, ∀ w' ∈ B4, w ≠ w' →
      ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
        Wprod U Vk *
          (if A4.filter (fun u => adj4 u w) ⊆ U ∧ w ∈ Vk ∧
              A4.filter (fun u => adj4 u w') ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0) =
          (q * (r' : ℝ)) ^ 2 /
            (∏ z ∈ A4.filter (fun u => adj4 u w) ∩ A4.filter (fun u => adj4 u w'),
              q * (degL B4 adj4 z : ℝ)))
    {u : V} (huA : u ∈ A4) :
    let B'of : Finset V → Finset (V × ℕ) → Finset (V × ℕ) :=
      fun U Vk => B4.filter (fun w => A4.filter (fun z => adj4 z w) ⊆ U ∧ w ∈ Vk)
    ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
      Wprod U Vk * (if u ∈ U then (degL (B'of U Vk) adj4 u : ℝ) ^ 2 else 0) ≤
        (q * (degL B4 adj4 u : ℝ)) * (2 * (r' : ℝ) ^ 2) := by
  intro B'of
  let Dm1 : ℝ := (2 : ℝ) ^ (tm * (1 + 1 / (20 * (r : ℝ))))
  let Dlow : ℝ := (2 : ℝ) ^ tm / 2800
  let p : V → ℝ := fun z => q * (degL B4 adj4 z : ℝ)
  let nbA : (V × ℕ) → Finset V := fun w => A4.filter (fun z => adj4 z w)
  have hr1000 : (1000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hr'_ge : 35 ≤ r' := by omega
  have hr'_pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast (by omega : 0 < r')
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
  have hDlow_pos : 0 < Dlow := lt_of_lt_of_le (by norm_num) hDlow_ge1
  have hp_lb : ∀ z ∈ A4, q * Dlow ≤ p z :=
    fun z hz => mul_le_mul_of_nonneg_left (hdegA4_lb z hz) (le_of_lt hq_pos)
  have hp_pos : ∀ z ∈ A4, 0 < p z :=
    fun z hz => lt_of_lt_of_le (mul_pos hq_pos hDlow_pos) (hp_lb z hz)
  let Nu : Finset (V × ℕ) := B4.filter (fun w => adj4 u w)
  have hNu_ge : Dlow ≤ (Nu.card : ℝ) := hdegA4_lb u huA
  have hdeg_pos : (0 : ℝ) < (Nu.card : ℝ) := by linarith
  have hsq_eq : ∀ U Vk,
      (if u ∈ U then (degL (B'of U Vk) adj4 u : ℝ) ^ 2 else 0) =
        ∑ w ∈ Nu, ∑ w' ∈ Nu,
          if nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0 := by
    intro U Vk
    have h1 : ∀ w ∈ Nu, nbA w ⊆ U → u ∈ U :=
      fun w hw hsub => hsub (Finset.mem_filter.mpr ⟨huA, (Finset.mem_filter.mp hw).2⟩)
    have hfilt : Nu.filter (fun w => nbA w ⊆ U ∧ w ∈ Vk) = (B'of U Vk).filter (fun w => adj4 u w) := by
      ext w
      simp only [Nu, B'of, nbA, Finset.mem_filter]
      tauto
    by_cases huU : u ∈ U
    · simp only [huU, ↓reduceIte]
      have hdeg_sum : (degL (B'of U Vk) adj4 u : ℝ) =
          ∑ w ∈ Nu, if nbA w ⊆ U ∧ w ∈ Vk then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole, hfilt]; rfl
      rw [hdeg_sum, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun w' _ => ?_)
      by_cases hA : nbA w ⊆ U ∧ w ∈ Vk <;> by_cases hB : nbA w' ⊆ U ∧ w' ∈ Vk <;> simp [hA, hB]
    · simp only [huU, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero (fun w hw => Finset.sum_eq_zero (fun w' _ => ?_))
      have hnot : ¬ (nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk) :=
        fun h => huU (h1 w hw h.1)
      simp [hnot]
  have hswap :
      ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
        Wprod U Vk * (if u ∈ U then (degL (B'of U Vk) adj4 u : ℝ) ^ 2 else 0) =
        ∑ w ∈ Nu, ∑ w' ∈ Nu,
          ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
            Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0) := by
    simp_rw [hsq_eq, Finset.mul_sum]
    calc
      ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset, ∑ w ∈ Nu, ∑ w' ∈ Nu,
          Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0)
          = ∑ U ∈ A4.powerset, ∑ w ∈ Nu, ∑ Vk ∈ B4.powerset, ∑ w' ∈ Nu,
              Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ w ∈ Nu, ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset, ∑ w' ∈ Nu,
            Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0) :=
        Finset.sum_comm
      _ = ∑ w ∈ Nu, ∑ U ∈ A4.powerset, ∑ w' ∈ Nu, ∑ Vk ∈ B4.powerset,
            Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
      _ = ∑ w ∈ Nu, ∑ w' ∈ Nu, ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
            Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [hswap]
  have hper_w : ∀ w ∈ Nu,
      ∑ w' ∈ Nu, ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
        Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0) ≤
          q * (r' : ℝ) +
            (q * (r' : ℝ)) ^ 2 / p u * ((Nu.card : ℝ) +
              (8 * (r : ℝ) ^ 2 * (4 * Dm1 ^ ((3 : ℝ) / 4))) * Dlow ^ (2 / ((r - 1 : ℕ) : ℝ)) +
              (3 * (r : ℝ) ^ 3) * Dlow ^ (((r / 2 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) +
              16 * (Dlow / (r' : ℝ))) := by
    intro w hw
    have hwB := (Finset.mem_filter.mp hw).1
    have hadj_uw := (Finset.mem_filter.mp hw).2
    let Tw : Finset V := (nbA w).erase u
    have hu_nbw : u ∈ nbA w := Finset.mem_filter.mpr ⟨huA, hadj_uw⟩
    let S0 := Nu.filter (fun w' => w' ≠ w ∧ (Tw.filter (fun z => adj4 z w')).card = 0)
    let S12 := Nu.filter (fun w' => w' ≠ w ∧ (1 ≤ (Tw.filter (fun z => adj4 z w')).card ∧
      (Tw.filter (fun z => adj4 z w')).card ≤ 2))
    let S3 := Nu.filter (fun w' => w' ≠ w ∧ (3 ≤ (Tw.filter (fun z => adj4 z w')).card ∧
      (Tw.filter (fun z => adj4 z w')).card ≤ r / 2))
    let S4 := Nu.filter (fun w' => w' ≠ w ∧ r / 2 < (Tw.filter (fun z => adj4 z w')).card)
    have hterm_bound : ∀ w' ∈ Nu,
        ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
          Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0) ≤
            (if w' = w then q * (r' : ℝ) else 0) +
            (if w' ∈ S0 then (q * (r' : ℝ)) ^ 2 / p u else 0) +
            (if w' ∈ S12 then (q * (r' : ℝ)) ^ 2 / p u * Dlow ^ (2 / ((r - 1 : ℕ) : ℝ)) else 0) +
            (if w' ∈ S3 then (q * (r' : ℝ)) ^ 2 / p u * Dlow ^ (((r / 2 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) else 0) +
            (if w' ∈ S4 then (q * (r' : ℝ)) ^ 2 / p u * (Dlow / (r' : ℝ)) else 0) := by
      intro w' hw'
      have hw'B := (Finset.mem_filter.mp hw').1
      have hadj_uw' := (Finset.mem_filter.mp hw').2
      by_cases heq : w' = w
      · subst heq
        have hdiag :
            ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
              Wprod U Vk * (if nbA w' ⊆ U ∧ w' ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0) =
                q * (r' : ℝ) := by
          convert hB'_prob w' hw'B using 3 with U _ Vk _
          have : (nbA w' ⊆ U ∧ w' ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk) ↔ (nbA w' ⊆ U ∧ w' ∈ Vk) := by tauto
          simp [this, nbA]
        rw [hdiag]
        simp only [↓reduceIte]
        have hn0 : w' ∉ S0 := fun h => (Finset.mem_filter.mp h).2.1 rfl
        have hn12 : w' ∉ S12 := fun h => (Finset.mem_filter.mp h).2.1 rfl
        have hn3 : w' ∉ S3 := fun h => (Finset.mem_filter.mp h).2.1 rfl
        have hn4 : w' ∉ S4 := fun h => (Finset.mem_filter.mp h).2.1 rfl
        simp [hn0, hn12, hn3, hn4]
      · rw [hB'_pair_prob w hwB w' hw'B (Ne.symm heq)]
        have hinter_eq : nbA w ∩ nbA w' = insert u (Tw.filter (fun z => adj4 z w')) := by
          ext z
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_filter, Tw, Finset.mem_erase, nbA]
          constructor
          · rintro ⟨⟨hzA, hzw⟩, ⟨_, hzw'⟩⟩
            by_cases hzu : z = u
            · exact Or.inl hzu
            · exact Or.inr ⟨⟨hzu, hzA, hzw⟩, hzw'⟩
          · rintro (rfl | ⟨⟨_, hzA, hzw⟩, hzw'⟩)
            · exact ⟨⟨huA, hadj_uw⟩, ⟨huA, hadj_uw'⟩⟩
            · exact ⟨⟨hzA, hzw⟩, ⟨hzA, hzw'⟩⟩
        have hu_nin : u ∉ Tw.filter (fun z => adj4 z w') :=
          fun h => Finset.notMem_erase u _ (Finset.mem_filter.mp h).1
        let ℓ : ℕ := (Tw.filter (fun z => adj4 z w')).card
        have hprod_ge : p u * (q * Dlow) ^ ℓ ≤ ∏ z ∈ nbA w ∩ nbA w', p z := by
          rw [hinter_eq, Finset.prod_insert hu_nin]
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (hp_pos u huA))
          calc
            (q * Dlow) ^ ℓ = ∏ _z ∈ Tw.filter (fun z => adj4 z w'), (q * Dlow) := by simp [ℓ]
            _ ≤ ∏ z ∈ Tw.filter (fun z => adj4 z w'), p z :=
              prod_le_prod_nonneg (Tw.filter (fun z => adj4 z w')) _ p (fun _ _ => by positivity)
                (fun z hz => hp_lb z (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hz).1)).1)
        have hpair_le :
            (q * (r' : ℝ)) ^ 2 / (∏ z ∈ nbA w ∩ nbA w', p z) ≤
              (q * (r' : ℝ)) ^ 2 / p u * ((q * Dlow) ^ ℓ)⁻¹ := by
          have h1 : (q * (r' : ℝ)) ^ 2 / (∏ z ∈ nbA w ∩ nbA w', p z) ≤
              (q * (r' : ℝ)) ^ 2 / (p u * (q * Dlow) ^ ℓ) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (hp_pos u huA) (by positivity)) hprod_ge
          have h2 : (q * (r' : ℝ)) ^ 2 / (p u * (q * Dlow) ^ ℓ) =
              (q * (r' : ℝ)) ^ 2 / p u * ((q * Dlow) ^ ℓ)⁻¹ := by ring
          linarith
        have hinv_le : ∀ k : ℕ, ℓ ≤ k → k ≤ r - 1 →
            ((q * Dlow) ^ ℓ)⁻¹ ≤ (Dlow / (r' : ℝ)) ^ ((k : ℝ) / ((r - 1 : ℕ) : ℝ)) := by
          intro k hℓk _
          have h1 : (q * Dlow) ^ k ≤ (q * Dlow) ^ ℓ :=
            pow_le_pow_of_le_one (by positivity) hqDlow_le1 hℓk
          have h2 : ((q * Dlow) ^ ℓ)⁻¹ ≤ ((q * Dlow) ^ k)⁻¹ :=
            inv_anti₀ (by positivity) h1
          have h3 : ((q * Dlow) ^ k)⁻¹ = (Dlow / (r' : ℝ)) ^ ((k : ℝ) / ((r - 1 : ℕ) : ℝ)) := by
            have hbase : (q * Dlow)⁻¹ = (Dlow / (r' : ℝ)) ^ (1 / ((r - 1 : ℕ) : ℝ)) := by
              have hp : ((q * Dlow)⁻¹) ^ (r - 1) = Dlow / (r' : ℝ) := by
                rw [inv_pow, hqDlow_r1, inv_div]
              have hrt := congrArg (fun x : ℝ => x ^ (1 / ((r - 1 : ℕ) : ℝ))) hp
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
                mul_one_div_cancel (ne_of_gt hr1_pos), Real.rpow_one] at hrt
              exact hrt
            rw [← inv_pow, hbase, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            ring_nf
          linarith
        have hDlow_div_le : ∀ e : ℝ, 0 ≤ e → (Dlow / (r' : ℝ)) ^ e ≤ Dlow ^ e := by
          intro e he
          exact Real.rpow_le_rpow (by positivity)
            (div_le_self (le_of_lt hDlow_pos) (by exact_mod_cast (by omega : 1 ≤ r'))) he
        have hℓ_le_r1 : ℓ ≤ r - 1 := by
          have h1 : ℓ ≤ Tw.card := Finset.card_filter_le _ _
          have h2 : Tw.card + 1 = (nbA w).card := Finset.card_erase_add_one hu_nbw
          have h3 : (nbA w).card ≤ r := hdegB4_ub w hwB
          omega
        have hbase_nn : 0 ≤ (q * (r' : ℝ)) ^ 2 / p u := div_nonneg (sq_nonneg _) (le_of_lt (hp_pos u huA))
        have hnn0 : 0 ≤ (if w' = w then q * (r' : ℝ) else 0) := by simp [heq]
        have hnn1 : 0 ≤ (if w' ∈ S0 then (q * (r' : ℝ)) ^ 2 / p u else 0) := by split_ifs <;> positivity
        have hnn2 : 0 ≤ (if w' ∈ S12 then (q * (r' : ℝ)) ^ 2 / p u * Dlow ^ (2 / ((r - 1 : ℕ) : ℝ)) else 0) := by
          split_ifs <;> positivity
        have hnn3 : 0 ≤ (if w' ∈ S3 then (q * (r' : ℝ)) ^ 2 / p u * Dlow ^ (((r / 2 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) else 0) := by
          split_ifs <;> positivity
        have hnn4 : 0 ≤ (if w' ∈ S4 then (q * (r' : ℝ)) ^ 2 / p u * (Dlow / (r' : ℝ)) else 0) := by
          split_ifs <;> positivity
        by_cases hℓ0 : ℓ = 0
        · have hm : w' ∈ S0 := Finset.mem_filter.mpr ⟨hw', heq, hℓ0⟩
          have hval : ((q * Dlow) ^ ℓ)⁻¹ = 1 := by simp [hℓ0]
          rw [hval, mul_one] at hpair_le
          have hite : (if w' ∈ S0 then (q * (r' : ℝ)) ^ 2 / p u else 0) = (q * (r' : ℝ)) ^ 2 / p u := by
            simp [hm]
          linarith
        · by_cases hℓ12 : ℓ ≤ 2
          · have hm : w' ∈ S12 := Finset.mem_filter.mpr ⟨hw', heq, by omega, hℓ12⟩
            have hbound := le_trans (hinv_le 2 hℓ12 (by omega)) (by
              have := hDlow_div_le (2 / ((r - 1 : ℕ) : ℝ)) (by positivity)
              simpa using this)
            have hite : (if w' ∈ S12 then (q * (r' : ℝ)) ^ 2 / p u * Dlow ^ (2 / ((r - 1 : ℕ) : ℝ)) else 0) =
                (q * (r' : ℝ)) ^ 2 / p u * Dlow ^ (2 / ((r - 1 : ℕ) : ℝ)) := by simp [hm]
            have hm2 := mul_le_mul_of_nonneg_left hbound hbase_nn
            linarith
          · by_cases hℓ3 : ℓ ≤ r / 2
            · have hm : w' ∈ S3 := Finset.mem_filter.mpr ⟨hw', heq, by omega, hℓ3⟩
              have hbound := le_trans (hinv_le (r / 2) hℓ3 (by omega))
                (hDlow_div_le (((r / 2 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) (by positivity))
              have hite : (if w' ∈ S3 then (q * (r' : ℝ)) ^ 2 / p u * Dlow ^ (((r / 2 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) else 0) =
                  (q * (r' : ℝ)) ^ 2 / p u * Dlow ^ (((r / 2 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) := by simp [hm]
              have hm2 := mul_le_mul_of_nonneg_left hbound hbase_nn
              linarith
            · have hm : w' ∈ S4 := Finset.mem_filter.mpr ⟨hw', heq, by omega⟩
              have hbound := hinv_le (r - 1) hℓ_le_r1 (le_refl _)
              rw [div_self (ne_of_gt hr1_pos), Real.rpow_one] at hbound
              have hite : (if w' ∈ S4 then (q * (r' : ℝ)) ^ 2 / p u * (Dlow / (r' : ℝ)) else 0) =
                  (q * (r' : ℝ)) ^ 2 / p u * (Dlow / (r' : ℝ)) := by simp [hm]
              have hm2 := mul_le_mul_of_nonneg_left hbound hbase_nn
              linarith
    have hS0_card : (S0.card : ℝ) ≤ (Nu.card : ℝ) := by exact_mod_cast Finset.card_filter_le Nu _
    have hS12_card : (S12.card : ℝ) ≤ 8 * (r : ℝ) ^ 2 * (4 * Dm1 ^ ((3 : ℝ) / 4)) := by
      have hsub12 : S12 ⊆ Tw.biUnion (fun z => B4.filter (fun w' => adj4 u w' ∧ adj4 z w')) := by
        intro w' hw'
        obtain ⟨hw'Nu, _, hge1, _⟩ := Finset.mem_filter.mp hw'
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (Tw.filter (fun z => adj4 z w')).card)
        obtain ⟨hzTw, hzw'⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_biUnion.mpr ⟨z, hzTw,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw'Nu).1, (Finset.mem_filter.mp hw'Nu).2, hzw'⟩⟩
      have h1 : (S12.card : ℝ) ≤ ∑ z ∈ Tw, (codegL B4 adj4 u z : ℝ) := by
        have hnat : S12.card ≤ ∑ z ∈ Tw, codegL B4 adj4 u z :=
          le_trans (Finset.card_le_card hsub12) Finset.card_biUnion_le
        exact_mod_cast hnat
      have h2 : ∑ z ∈ Tw, (codegL B4 adj4 u z : ℝ) ≤ (Tw.card : ℝ) * (4 * Dm1 ^ ((3 : ℝ) / 4)) := by
        calc
          ∑ z ∈ Tw, (codegL B4 adj4 u z : ℝ)
              ≤ ∑ _z ∈ Tw, (4 * Dm1 ^ ((3 : ℝ) / 4)) := by
            refine Finset.sum_le_sum (fun z hz => ?_)
            have hz_er := Finset.mem_erase.mp hz
            exact hcodeg4 u huA z (Finset.mem_filter.mp hz_er.2).1 (Ne.symm hz_er.1)
          _ = (Tw.card : ℝ) * (4 * Dm1 ^ ((3 : ℝ) / 4)) := by simp
      have hTw_le : (Tw.card : ℝ) ≤ (r : ℝ) := by
        have : Tw.card ≤ r := le_trans (Finset.card_le_card (Finset.erase_subset _ _)) (hdegB4_ub w hwB)
        exact_mod_cast this
      have hle_r2 : (r : ℝ) ≤ 8 * (r : ℝ) ^ 2 := by nlinarith only [hr1000]
      have hnn : 0 ≤ 4 * Dm1 ^ ((3 : ℝ) / 4) := by positivity
      nlinarith only [h1, h2, hTw_le, hle_r2, hnn]
    have hS3_card : (S3.card : ℝ) ≤ 3 * (r : ℝ) ^ 3 := by
      have hsub3 : S3 ⊆ B4.filter (fun w' => adj4 u w' ∧ w' ≠ w ∧ 3 ≤ (Tw.filter (fun z => adj4 z w')).card) := by
        intro w' hw'
        obtain ⟨hw'Nu, hne, hge3, _⟩ := Finset.mem_filter.mp hw'
        obtain ⟨hw'B, huw'⟩ := Finset.mem_filter.mp hw'Nu
        exact Finset.mem_filter.mpr ⟨hw'B, huw', hne, hge3⟩
      have hnat := le_trans (Finset.card_le_card hsub3)
        (card_overlap_ge3_le A4 B4 adj4 hfree4 r huA (hdegB4_ub w hwB))
      exact_mod_cast hnat
    have hS4_card : (S4.card : ℝ) ≤ 16 := by
      have hsub4 : S4 ⊆ B4.filter (fun w' => adj4 u w' ∧ w' ≠ w ∧ r / 2 < (Tw.filter (fun z => adj4 z w')).card) := by
        intro w' hw'
        obtain ⟨hw'Nu, hne, hgt⟩ := Finset.mem_filter.mp hw'
        obtain ⟨hw'B, huw'⟩ := Finset.mem_filter.mp hw'Nu
        exact Finset.mem_filter.mpr ⟨hw'B, huw', hne, hgt⟩
      have hnat := le_trans (Finset.card_le_card hsub4)
        (card_large_overlap_le_16 A4 B4 adj4 hfree4 r (by omega) huA hwB hadj_uw (hdegB4_ub w hwB))
      exact_mod_cast hnat
    have hsum_all := Finset.sum_le_sum hterm_bound
    simp_rw [Finset.sum_add_distrib] at hsum_all
    have hdiag_sum : ∑ w' ∈ Nu, (if w' = w then q * (r' : ℝ) else 0) = q * (r' : ℝ) := by
      simp [Finset.sum_ite_eq', hw]
    have hsum_ind : ∀ (T : Finset (V × ℕ)) (c : ℝ), T ⊆ Nu →
        ∑ w' ∈ Nu, (if w' ∈ T then c else 0) = (T.card : ℝ) * c := by
      intro T c hT
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hT, Finset.sum_const, nsmul_eq_mul]
    rw [hdiag_sum,
      hsum_ind S0 _ (Finset.filter_subset _ _),
      hsum_ind S12 _ (Finset.filter_subset _ _),
      hsum_ind S3 _ (Finset.filter_subset _ _),
      hsum_ind S4 _ (Finset.filter_subset _ _)] at hsum_all
    have hbase_nn : 0 ≤ (q * (r' : ℝ)) ^ 2 / p u := div_nonneg (sq_nonneg _) (le_of_lt (hp_pos u huA))
    have hb1 : (S0.card : ℝ) * ((q * (r' : ℝ)) ^ 2 / p u) ≤ (q * (r' : ℝ)) ^ 2 / p u * (Nu.card : ℝ) := by
      nlinarith only [hS0_card, hbase_nn]
    have hb2 : (S12.card : ℝ) * ((q * (r' : ℝ)) ^ 2 / p u * Dlow ^ (2 / ((r - 1 : ℕ) : ℝ))) ≤
        (q * (r' : ℝ)) ^ 2 / p u * ((8 * (r : ℝ) ^ 2 * (4 * Dm1 ^ ((3 : ℝ) / 4))) * Dlow ^ (2 / ((r - 1 : ℕ) : ℝ))) := by
      have hnn : 0 ≤ (q * (r' : ℝ)) ^ 2 / p u * Dlow ^ (2 / ((r - 1 : ℕ) : ℝ)) := by positivity
      nlinarith only [hS12_card, hnn]
    have hb3 : (S3.card : ℝ) * ((q * (r' : ℝ)) ^ 2 / p u * Dlow ^ (((r / 2 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ))) ≤
        (q * (r' : ℝ)) ^ 2 / p u * ((3 * (r : ℝ) ^ 3) * Dlow ^ (((r / 2 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ))) := by
      have hnn : 0 ≤ (q * (r' : ℝ)) ^ 2 / p u * Dlow ^ (((r / 2 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) := by positivity
      nlinarith only [hS3_card, hnn]
    have hb4 : (S4.card : ℝ) * ((q * (r' : ℝ)) ^ 2 / p u * (Dlow / (r' : ℝ))) ≤
        (q * (r' : ℝ)) ^ 2 / p u * (16 * (Dlow / (r' : ℝ))) := by
      have hnn : 0 ≤ (q * (r' : ℝ)) ^ 2 / p u * (Dlow / (r' : ℝ)) := by positivity
      nlinarith only [hS4_card, hnn]
    linarith
  have hsum_u := Finset.sum_le_sum hper_w
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_u
  have herr1 : (r' : ℝ) ^ 2 * (8 * (r : ℝ) ^ 2 * (4 * Dm1 ^ ((3 : ℝ) / 4))) *
      Dlow ^ (2 / ((r - 1 : ℕ) : ℝ)) / Dlow ≤ 1 := by
    have h32r4 : 32 * (r' : ℝ) ^ 2 * (r : ℝ) ^ 2 ≤ (2 : ℝ) ^ (6 * (r : ℝ)) := by
      have hr4_pos : 0 < 32 * (r' : ℝ) ^ 2 * (r : ℝ) ^ 2 := by positivity
      have hlog_le : Real.log (32 * (r' : ℝ) ^ 2 * (r : ℝ) ^ 2) ≤ 4 * (r : ℝ) := by
        have h1 : 32 * (r' : ℝ) ^ 2 * (r : ℝ) ^ 2 ≤ (2 : ℝ) ^ 5 * (r : ℝ) ^ 4 := by
          have hr'le : (r' : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : r' ≤ r)
          have hsq : (r' : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hr'le 2
          nlinarith only [hsq, sq_nonneg (r : ℝ)]
        have hlog2_le : Real.log 2 < 0.7 := by
          have := Real.log_two_lt_d9; linarith
        have hlogr_le : Real.log (r : ℝ) ≤ (r : ℝ) - 1 := Real.log_le_sub_one_of_pos hr_pos
        calc
          Real.log (32 * (r' : ℝ) ^ 2 * (r : ℝ) ^ 2)
              ≤ Real.log ((2 : ℝ) ^ 5 * (r : ℝ) ^ 4) := Real.log_le_log hr4_pos h1
          _ = 5 * Real.log 2 + 4 * Real.log (r : ℝ) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
            norm_num
          _ ≤ 4 * (r : ℝ) := by nlinarith only [hlog2_le, hlogr_le, hr1000]
      have hexp1 : 32 * (r' : ℝ) ^ 2 * (r : ℝ) ^ 2 ≤ Real.exp (4 * (r : ℝ)) := by
        rw [← Real.exp_log hr4_pos]
        exact Real.exp_le_exp.mpr hlog_le
      have hexp2 : Real.exp (4 * (r : ℝ)) ≤ (2 : ℝ) ^ (6 * (r : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        apply Real.exp_le_exp.mpr
        have hlog2 := Real.log_two_gt_d9
        nlinarith only [hlog2, hr_pos]
      exact le_trans hexp1 hexp2
    have hDm1_34 : Dm1 ^ ((3 : ℝ) / 4) ≤ (2 : ℝ) ^ ((0.76 : ℝ) * tm) := by
      dsimp only [Dm1]
      rw [← Real.rpow_mul (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h1 : 1 / (20 * (r : ℝ)) ≤ 0.01 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have htm_nn : 0 ≤ tm := by linarith
      nlinarith only [h1, htm_nn]
    have hDlow_neg : Dlow ^ (2 / ((r - 1 : ℕ) : ℝ)) / Dlow ≤ (2 : ℝ) ^ (-(0.99 : ℝ) * (tm - 12)) := by
      have hpow_eq : Dlow ^ (2 / ((r - 1 : ℕ) : ℝ)) / Dlow =
          Dlow ^ (2 / ((r - 1 : ℕ) : ℝ) - 1) := by
        rw [Real.rpow_sub hDlow_pos, Real.rpow_one]
      rw [hpow_eq]
      have hexp_le : 2 / ((r - 1 : ℕ) : ℝ) - 1 ≤ -(0.99 : ℝ) := by
        have : 2 / ((r - 1 : ℕ) : ℝ) ≤ 0.01 := by
          rw [div_le_iff₀ hr1_pos]
          have : (999 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 999 ≤ r - 1)
          linarith
        linarith
      have h1 : Dlow ^ (2 / ((r - 1 : ℕ) : ℝ) - 1) ≤ Dlow ^ (-(0.99 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hDlow_ge1 hexp_le
      have h2 : Dlow ^ (-(0.99 : ℝ)) ≤ ((2 : ℝ) ^ (tm - 12)) ^ (-(0.99 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hDlow_lb (by norm_num)
      have h3 : ((2 : ℝ) ^ (tm - 12)) ^ (-(0.99 : ℝ)) = (2 : ℝ) ^ (-(0.99 : ℝ) * (tm - 12)) := by
        rw [← Real.rpow_mul (by norm_num)]; ring_nf
      linarith
    calc
      (r' : ℝ) ^ 2 * (8 * (r : ℝ) ^ 2 * (4 * Dm1 ^ ((3 : ℝ) / 4))) *
          Dlow ^ (2 / ((r - 1 : ℕ) : ℝ)) / Dlow
          = (32 * (r' : ℝ) ^ 2 * (r : ℝ) ^ 2) * Dm1 ^ ((3 : ℝ) / 4) *
              (Dlow ^ (2 / ((r - 1 : ℕ) : ℝ)) / Dlow) := by ring
      _ ≤ (2 : ℝ) ^ (6 * (r : ℝ)) * (2 : ℝ) ^ ((0.76 : ℝ) * tm) *
            (2 : ℝ) ^ (-(0.99 : ℝ) * (tm - 12)) := by
        have h12 := mul_le_mul h32r4 hDm1_34 (by positivity) (by positivity)
        exact mul_le_mul h12 hDlow_neg (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (6 * (r : ℝ) + (0.76 : ℝ) * tm + -(0.99 : ℝ) * (tm - 12)) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      _ ≤ (2 : ℝ) ^ (0 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith
      _ = 1 := Real.rpow_zero 2
  have herr2 : (r' : ℝ) ^ 2 * (3 * (r : ℝ) ^ 3) *
      Dlow ^ (((r / 2 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) / Dlow ≤ 1 := by
    have h3r5 : 3 * (r' : ℝ) ^ 2 * (r : ℝ) ^ 3 ≤ (2 : ℝ) ^ (9 * (r : ℝ)) := by
      have hr5_pos : 0 < 3 * (r' : ℝ) ^ 2 * (r : ℝ) ^ 3 := by positivity
      have hlog_le : Real.log (3 * (r' : ℝ) ^ 2 * (r : ℝ) ^ 3) ≤ 6 * (r : ℝ) := by
        have h1 : 3 * (r' : ℝ) ^ 2 * (r : ℝ) ^ 3 ≤ 3 * (r : ℝ) ^ 5 := by
          have hr'le : (r' : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : r' ≤ r)
          have hsq : (r' : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hr'le 2
          nlinarith only [hsq, pow_nonneg (le_of_lt hr_pos) 3]
        have hlog3 : Real.log 3 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
        have hlogr : Real.log (r : ℝ) ≤ (r : ℝ) - 1 := Real.log_le_sub_one_of_pos hr_pos
        calc
          Real.log (3 * (r' : ℝ) ^ 2 * (r : ℝ) ^ 3)
              ≤ Real.log (3 * (r : ℝ) ^ 5) := Real.log_le_log hr5_pos h1
          _ = Real.log 3 + 5 * Real.log (r : ℝ) := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
            norm_num
          _ ≤ 6 * (r : ℝ) := by nlinarith only [hlog3, hlogr, hr1000]
      have hexp1 : 3 * (r' : ℝ) ^ 2 * (r : ℝ) ^ 3 ≤ Real.exp (6 * (r : ℝ)) := by
        rw [← Real.exp_log hr5_pos]
        exact Real.exp_le_exp.mpr hlog_le
      have hexp2 : Real.exp (6 * (r : ℝ)) ≤ (2 : ℝ) ^ (9 * (r : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        apply Real.exp_le_exp.mpr
        have hlog2 := Real.log_two_gt_d9
        nlinarith only [hlog2, hr_pos]
      exact le_trans hexp1 hexp2
    have hDlow_neg : Dlow ^ (((r / 2 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) / Dlow ≤
        (2 : ℝ) ^ (-(0.49 : ℝ) * (tm - 12)) := by
      have hpow_eq : Dlow ^ (((r / 2 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) / Dlow =
          Dlow ^ (((r / 2 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ) - 1) := by
        rw [Real.rpow_sub hDlow_pos, Real.rpow_one]
      rw [hpow_eq]
      have hexp_le : ((r / 2 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ) - 1 ≤ -(0.49 : ℝ) := by
        have : ((r / 2 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ) ≤ 0.51 := by
          rw [div_le_iff₀ hr1_pos]
          have h1 : (2 * (r / 2) : ℕ) ≤ r := Nat.mul_div_le r 2
          have h1r : 2 * ((r / 2 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast h1
          have h2r : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          linarith
        linarith
      have h1 := Real.rpow_le_rpow_of_exponent_le hDlow_ge1 hexp_le
      have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) hDlow_lb (by norm_num : -(0.49 : ℝ) ≤ 0)
      have h3 : ((2 : ℝ) ^ (tm - 12)) ^ (-(0.49 : ℝ)) = (2 : ℝ) ^ (-(0.49 : ℝ) * (tm - 12)) := by
        rw [← Real.rpow_mul (by norm_num)]; ring_nf
      linarith
    calc
      (r' : ℝ) ^ 2 * (3 * (r : ℝ) ^ 3) * Dlow ^ (((r / 2 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) / Dlow
          = (3 * (r' : ℝ) ^ 2 * (r : ℝ) ^ 3) *
              (Dlow ^ (((r / 2 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) / Dlow) := by ring
      _ ≤ (2 : ℝ) ^ (9 * (r : ℝ)) * (2 : ℝ) ^ (-(0.49 : ℝ) * (tm - 12)) :=
        mul_le_mul h3r5 hDlow_neg (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (9 * (r : ℝ) + -(0.49 : ℝ) * (tm - 12)) := (Real.rpow_add (by norm_num) _ _).symm
      _ ≤ (2 : ℝ) ^ (0 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith
      _ = 1 := Real.rpow_zero 2
  have hfin :
      (Nu.card : ℝ) * (q * (r' : ℝ) +
        (q * (r' : ℝ)) ^ 2 / p u * ((Nu.card : ℝ) +
          (8 * (r : ℝ) ^ 2 * (4 * Dm1 ^ ((3 : ℝ) / 4))) * Dlow ^ (2 / ((r - 1 : ℕ) : ℝ)) +
          (3 * (r : ℝ) ^ 3) * Dlow ^ (((r / 2 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) +
          16 * (Dlow / (r' : ℝ)))) ≤ p u * (2 * (r' : ℝ) ^ 2) := by
    have hpu_eq : p u = q * (Nu.card : ℝ) := rfl
    have hrew :
        (Nu.card : ℝ) * (q * (r' : ℝ) +
          (q * (r' : ℝ)) ^ 2 / p u * ((Nu.card : ℝ) +
            (8 * (r : ℝ) ^ 2 * (4 * Dm1 ^ ((3 : ℝ) / 4))) * Dlow ^ (2 / ((r - 1 : ℕ) : ℝ)) +
            (3 * (r : ℝ) ^ 3) * Dlow ^ (((r / 2 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) +
            16 * (Dlow / (r' : ℝ)))) =
          p u * ((r' : ℝ) + (r' : ℝ) ^ 2 +
            ((r' : ℝ) ^ 2 * (8 * (r : ℝ) ^ 2 * (4 * Dm1 ^ ((3 : ℝ) / 4))) *
              Dlow ^ (2 / ((r - 1 : ℕ) : ℝ)) / (Nu.card : ℝ)) +
            ((r' : ℝ) ^ 2 * (3 * (r : ℝ) ^ 3) *
              Dlow ^ (((r / 2 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) / (Nu.card : ℝ)) +
            16 * (r' : ℝ) * (Dlow / (Nu.card : ℝ))) := by
      rw [hpu_eq]
      field_simp [ne_of_gt hq_pos, ne_of_gt hdeg_pos, ne_of_gt hr'_pos]
      ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (hp_pos u huA))
    have he1 : (r' : ℝ) ^ 2 * (8 * (r : ℝ) ^ 2 * (4 * Dm1 ^ ((3 : ℝ) / 4))) *
        Dlow ^ (2 / ((r - 1 : ℕ) : ℝ)) / (Nu.card : ℝ) ≤ 1 :=
      le_trans (div_le_div_of_nonneg_left (by positivity) hDlow_pos hNu_ge) herr1
    have he2 : (r' : ℝ) ^ 2 * (3 * (r : ℝ) ^ 3) *
        Dlow ^ (((r / 2 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) / (Nu.card : ℝ) ≤ 1 :=
      le_trans (div_le_div_of_nonneg_left (by positivity) hDlow_pos hNu_ge) herr2
    have he3 : 16 * (r' : ℝ) * (Dlow / (Nu.card : ℝ)) ≤ 16 * (r' : ℝ) := by
      have h1 : Dlow / (Nu.card : ℝ) ≤ 1 := (div_le_one hdeg_pos).mpr hNu_ge
      nlinarith only [h1, hr'_pos]
    have hr'35 : (35 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'_ge
    nlinarith only [he1, he2, he3, hr'35]
  exact le_trans hsum_u hfin

/-- Expected edge-loss bound from clone collisions `Z_v ≥ 2`. -/
private lemma case2_clone_collision_loss {V : Type*} [DecidableEq V]
    (B_orig A4 : Finset V) (B4 : Finset (V × ℕ))
    (hB4_proj : ∀ w ∈ B4, w.1 ∈ B_orig)
    (adj4 : V → (V × ℕ) → Prop) [DecidableRel adj4]
    (r r' : ℕ) (hr : 1000 ≤ r) (hr'_eq : r' = r / 28)
    (q Dm1 : ℝ) (hq_pos : 0 < q) (hqDm1_le : q * Dm1 ≤ (1 : ℝ) / 1000)
    (hdegB4_lb : ∀ w ∈ B4, r' ≤ degR A4 adj4 w)
    (hclone_cnt : ∀ v ∈ B_orig, ((B4.filter (fun w => w.1 = v)).card : ℝ) ≤ Dm1 / (r : ℝ))
    (hclone_disj : ∀ w₁ ∈ B4, ∀ w₂ ∈ B4, w₁.1 = w₂.1 → w₁ ≠ w₂ →
      Disjoint (A4.filter (fun u => adj4 u w₁)) (A4.filter (fun u => adj4 u w₂)))
    (Wprod : Finset V → Finset (V × ℕ) → ℝ)
    (hB'_pair_prob : ∀ w ∈ B4, ∀ w' ∈ B4, w ≠ w' →
      ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
        Wprod U Vk *
          (if A4.filter (fun u => adj4 u w) ⊆ U ∧ w ∈ Vk ∧
              A4.filter (fun u => adj4 u w') ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0) =
          (q * (r' : ℝ)) ^ 2 /
            (∏ z ∈ A4.filter (fun u => adj4 u w) ∩ A4.filter (fun u => adj4 u w'),
              q * (degL B4 adj4 z : ℝ))) :
    let B'of : Finset V → Finset (V × ℕ) → Finset (V × ℕ) :=
      fun U Vk => B4.filter (fun w => A4.filter (fun u => adj4 u w) ⊆ U ∧ w ∈ Vk)
    let Zv : Finset V → Finset (V × ℕ) → V → ℕ :=
      fun U Vk v => ((B'of U Vk).filter (fun w => w.1 = v)).card
    ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
      Wprod U Vk * (∑ v ∈ B_orig, (r : ℝ) * ((Zv U Vk v : ℝ) * ((Zv U Vk v : ℝ) - 1))) ≤
        (1 / 8) * (r' : ℝ) * q * (bipEdges A4 B4 adj4 : ℝ) := by
  intro B'of Zv
  let nbA : (V × ℕ) → Finset V := fun w => A4.filter (fun u => adj4 u w)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr'_pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast (by omega : 0 < r')
  have hr_le29 : (r : ℝ) ≤ 29 * (r' : ℝ) := by exact_mod_cast (by omega : r ≤ 29 * r')
  have hper_v : ∀ v ∈ B_orig,
      ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
        Wprod U Vk * ((Zv U Vk v : ℝ) * ((Zv U Vk v : ℝ) - 1)) ≤
          ((B4.filter (fun w => w.1 = v)).card : ℝ) * (q * (r' : ℝ)) * (1 / 1000) := by
    intro v hv
    let Cv : Finset (V × ℕ) := B4.filter (fun w => w.1 = v)
    have hzz : ∀ U Vk,
        (Zv U Vk v : ℝ) * ((Zv U Vk v : ℝ) - 1) =
          ∑ w ∈ Cv, ∑ w' ∈ Cv.erase w,
            if nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0 := by
      intro U Vk
      have hfilt : Cv.filter (fun w => nbA w ⊆ U ∧ w ∈ Vk) = (B'of U Vk).filter (fun w => w.1 = v) := by
        ext w; simp only [Cv, B'of, nbA, Finset.mem_filter]; tauto
      have hz_eq : (Zv U Vk v : ℝ) = ∑ w ∈ Cv, if nbA w ⊆ U ∧ w ∈ Vk then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole, hfilt]
      have hsq : (Zv U Vk v : ℝ) ^ 2 =
          ∑ w ∈ Cv, ∑ w' ∈ Cv,
            if nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0 := by
        rw [hz_eq, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun w' _ => ?_)
        by_cases h1 : nbA w ⊆ U ∧ w ∈ Vk <;> by_cases h2 : nbA w' ⊆ U ∧ w' ∈ Vk <;> simp [h1, h2]
      have hsplit : ∀ w ∈ Cv,
          ∑ w' ∈ Cv, (if nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0) =
            (if nbA w ⊆ U ∧ w ∈ Vk then (1 : ℝ) else 0) +
              ∑ w' ∈ Cv.erase w, (if nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0) := by
        intro w hw
        rw [← Finset.add_sum_erase Cv _ hw]
        congr 1
        have : (nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w ⊆ U ∧ w ∈ Vk) ↔ (nbA w ⊆ U ∧ w ∈ Vk) := by tauto
        simp [this]
      have hsum_split :
          (Zv U Vk v : ℝ) ^ 2 = (Zv U Vk v : ℝ) +
            ∑ w ∈ Cv, ∑ w' ∈ Cv.erase w,
              if nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0 := by
        rw [hsq, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← hz_eq]
      linarith
    have hswap :
        ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset, Wprod U Vk * ((Zv U Vk v : ℝ) * ((Zv U Vk v : ℝ) - 1)) =
          ∑ w ∈ Cv, ∑ w' ∈ Cv.erase w,
            ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
              Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0) := by
      simp_rw [hzz, Finset.mul_sum]
      calc
        ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset, ∑ w ∈ Cv, ∑ w' ∈ Cv.erase w,
            Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0)
            = ∑ U ∈ A4.powerset, ∑ w ∈ Cv, ∑ Vk ∈ B4.powerset, ∑ w' ∈ Cv.erase w,
                Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ w ∈ Cv, ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset, ∑ w' ∈ Cv.erase w,
              Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0) :=
          Finset.sum_comm
        _ = ∑ w ∈ Cv, ∑ U ∈ A4.powerset, ∑ w' ∈ Cv.erase w, ∑ Vk ∈ B4.powerset,
              Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
        _ = ∑ w ∈ Cv, ∑ w' ∈ Cv.erase w, ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
              Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    rw [hswap]
    have hterm : ∀ w ∈ Cv, ∀ w' ∈ Cv.erase w,
        ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
          Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0) =
            (q * (r' : ℝ)) ^ 2 := by
      intro w hw w' hw'
      have hwB := (Finset.mem_filter.mp hw).1
      have hw'er := Finset.mem_erase.mp hw'
      have hw'B := (Finset.mem_filter.mp hw'er.2).1
      have hdisj := hclone_disj w hwB w' hw'B
        ((Finset.mem_filter.mp hw).2.trans (Finset.mem_filter.mp hw'er.2).2.symm)
        hw'er.1.symm
      rw [hB'_pair_prob w hwB w' hw'B hw'er.1.symm]
      have hinter_empty : nbA w ∩ nbA w' = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
      rw [hinter_empty, Finset.prod_empty, div_one]
    have hsum_eq :
        ∑ w ∈ Cv, ∑ w' ∈ Cv.erase w,
          ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
            Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0) ≤
          ((Cv.card : ℝ) * (q * (r' : ℝ))) ^ 2 := by
      calc
        ∑ w ∈ Cv, ∑ w' ∈ Cv.erase w,
            ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
              Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk ∧ nbA w' ⊆ U ∧ w' ∈ Vk then (1 : ℝ) else 0)
            = ∑ w ∈ Cv, ∑ _w' ∈ Cv.erase w, (q * (r' : ℝ)) ^ 2 :=
          Finset.sum_congr rfl (fun w hw => Finset.sum_congr rfl (fun w' hw' => hterm w hw w' hw'))
        _ ≤ ∑ _w ∈ Cv, ∑ _w' ∈ Cv, (q * (r' : ℝ)) ^ 2 :=
          Finset.sum_le_sum (fun w _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => sq_nonneg _))
        _ = ((Cv.card : ℝ) * (q * (r' : ℝ))) ^ 2 := by simp; ring
    have hμ_le : (Cv.card : ℝ) * (q * (r' : ℝ)) ≤ 1 / 1000 := by
      have h1 : (Cv.card : ℝ) ≤ Dm1 / (r : ℝ) := hclone_cnt v hv
      have h2 : (r' : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : r' ≤ r)
      have h3 : (Cv.card : ℝ) * (q * (r' : ℝ)) ≤ (Dm1 / (r : ℝ)) * (q * (r : ℝ)) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (le_of_lt hq_pos)) (by positivity)
          (le_trans (Nat.cast_nonneg _) h1)
      have h4 : (Dm1 / (r : ℝ)) * (q * (r : ℝ)) = q * Dm1 := by
        field_simp [ne_of_gt hr_pos]
      linarith
    have hμ_nn : 0 ≤ (Cv.card : ℝ) * (q * (r' : ℝ)) := by positivity
    nlinarith only [hsum_eq, hμ_le, hμ_nn]
  have hswap :
      ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
        Wprod U Vk * (∑ v ∈ B_orig, (r : ℝ) * ((Zv U Vk v : ℝ) * ((Zv U Vk v : ℝ) - 1))) =
        (r : ℝ) * ∑ v ∈ B_orig, ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
          Wprod U Vk * ((Zv U Vk v : ℝ) * ((Zv U Vk v : ℝ) - 1)) := by
    calc
      ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
          Wprod U Vk * (∑ v ∈ B_orig, (r : ℝ) * ((Zv U Vk v : ℝ) * ((Zv U Vk v : ℝ) - 1)))
          = ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset, ∑ v ∈ B_orig,
              (r : ℝ) * (Wprod U Vk * ((Zv U Vk v : ℝ) * ((Zv U Vk v : ℝ) - 1))) := by
        refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      _ = ∑ U ∈ A4.powerset, ∑ v ∈ B_orig, ∑ Vk ∈ B4.powerset,
            (r : ℝ) * (Wprod U Vk * ((Zv U Vk v : ℝ) * ((Zv U Vk v : ℝ) - 1))) :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ v ∈ B_orig, ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
            (r : ℝ) * (Wprod U Vk * ((Zv U Vk v : ℝ) * ((Zv U Vk v : ℝ) - 1))) :=
        Finset.sum_comm
      _ = (r : ℝ) * ∑ v ∈ B_orig, ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
            Wprod U Vk * ((Zv U Vk v : ℝ) * ((Zv U Vk v : ℝ) - 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun _ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
  rw [hswap]
  have hsum_clones : ∑ v ∈ B_orig, ((B4.filter (fun w => w.1 = v)).card : ℝ) = (B4.card : ℝ) := by
    have hnat : ∑ v ∈ B_orig, (B4.filter (fun w => w.1 = v)).card = B4.card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext w
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hw, _⟩ => hw, fun hw => ⟨w.1, hB4_proj w hw, hw, rfl⟩⟩
      · intro v₁ _ v₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        exact hne ((Finset.mem_filter.mp hw₁).2.symm.trans (Finset.mem_filter.mp hw₂).2)
    exact_mod_cast hnat
  have hB4_le : (B4.card : ℝ) * (r' : ℝ) ≤ (bipEdges A4 B4 adj4 : ℝ) := by
    have hnat : B4.card * r' ≤ bipEdges A4 B4 adj4 := by
      rw [bipEdges_eq_sum_degR]
      calc
        B4.card * r' = ∑ _w ∈ B4, r' := by simp
        _ ≤ ∑ w ∈ B4, degR A4 adj4 w := Finset.sum_le_sum (fun w hw => hdegB4_lb w hw)
    exact_mod_cast hnat
  have he4_nn : (0 : ℝ) ≤ (bipEdges A4 B4 adj4 : ℝ) := Nat.cast_nonneg _
  calc
    (r : ℝ) * ∑ v ∈ B_orig, ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
        Wprod U Vk * ((Zv U Vk v : ℝ) * ((Zv U Vk v : ℝ) - 1))
        ≤ (r : ℝ) * ∑ v ∈ B_orig,
            ((B4.filter (fun w => w.1 = v)).card : ℝ) * (q * (r' : ℝ)) * (1 / 1000) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_v) (le_of_lt hr_pos)
    _ = (r : ℝ) * ((B4.card : ℝ) * (q * (r' : ℝ)) * (1 / 1000)) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, hsum_clones]
    _ ≤ (29 * (r' : ℝ)) * (q * (bipEdges A4 B4 adj4 : ℝ) * (1 / 1000)) := by
      have h1 : (B4.card : ℝ) * (q * (r' : ℝ)) * (1 / 1000) ≤
          q * (bipEdges A4 B4 adj4 : ℝ) * (1 / 1000) := by
        nlinarith only [hB4_le, hq_pos]
      exact mul_le_mul hr_le29 h1 (by positivity) (by positivity)
    _ ≤ (1 / 8) * (r' : ℝ) * q * (bipEdges A4 B4 adj4 : ℝ) := by
      have hnn : 0 ≤ (r' : ℝ) * q * (bipEdges A4 B4 adj4 : ℝ) := by positivity
      linarith

/-- Deterministic cleanup from a positive-score sampled pair `(U, B')` to a bounded-degree
bipartite subgraph `(U', B1', adj_out)` of `G`. -/
private lemma case2_extract_clean {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (B_orig A4 U : Finset V) (B4 B' : Finset (V × ℕ))
    (hU_sub : U ⊆ A4) (hB'_sub : B' ⊆ B4) (hB4_proj : ∀ w ∈ B4, w.1 ∈ B_orig)
    (adj4 : V → (V × ℕ) → Prop) [DecidableRel adj4]
    (hadj4_G : ∀ u ∈ A4, ∀ w ∈ B4, adj4 u w → G.Adj u w.1)
    (r r' : ℕ) (hr_pos_n : 0 < r) (hr'_pos_n : 0 < r')
    (hdegB4_ub : ∀ w ∈ B4, degR A4 adj4 w ≤ r)
    (hscore_pos :
      0 < (bipEdges U B' adj4 : ℝ) -
        (∑ u ∈ A4, (if u ∈ U then (degL B' adj4 u : ℝ) ^ 2 else 0) / (16 * (r' : ℝ))) -
        (∑ v ∈ B_orig, (r : ℝ) *
          (((B'.filter (fun w => w.1 = v)).card : ℝ) *
            (((B'.filter (fun w => w.1 = v)).card : ℝ) - 1))) -
        ((r' : ℝ) / 4) * ((U.card : ℝ) + (B'.card : ℝ))) :
    ∃ (U' : Finset V) (B1' : Finset V) (adj_out : V → V → Prop) (_ : DecidableRel adj_out),
      U' ⊆ A4 ∧ B1' ⊆ B_orig ∧
      (∀ u ∈ U', ∀ v ∈ B1', adj_out u v → G.Adj u v) ∧
      0 < U'.card + B1'.card ∧
      (r' : ℝ) / 2 < (2 * (bipEdges U' B1' adj_out : ℝ)) / ((U'.card + B1'.card : ℕ) : ℝ) ∧
      (∀ u ∈ U', (degL B1' adj_out u : ℝ) ≤ 16 * (r' : ℝ)) ∧
      (∀ v ∈ B1', (degR U' adj_out v : ℝ) ≤ (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos_n
  have hr'_pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast hr'_pos_n
  let Z : V → ℕ := fun v => (B'.filter (fun w => w.1 = v)).card
  let U' : Finset V := U.filter (fun u => (degL B' adj4 u : ℝ) ≤ 16 * (r' : ℝ))
  let B1' : Finset V := B_orig.filter (fun v => Z v = 1)
  let B'_clean : Finset (V × ℕ) := B'.filter (fun w => Z w.1 = 1)
  let adj_out : V → V → Prop := fun u v => ∃ w ∈ B'_clean, w.1 = v ∧ adj4 u w
  have hB'_clean_inj : ∀ w₁ ∈ B'_clean, ∀ w₂ ∈ B'_clean, w₁.1 = w₂.1 → w₁ = w₂ := by
    intro w₁ hw₁ w₂ hw₂ hfst
    have hZ1 : (B'.filter (fun w => w.1 = w₁.1)).card = 1 := (Finset.mem_filter.mp hw₁).2
    have hm1 : w₁ ∈ B'.filter (fun w => w.1 = w₁.1) :=
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw₁).1, rfl⟩
    have hm2 : w₂ ∈ B'.filter (fun w => w.1 = w₁.1) :=
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw₂).1, hfst.symm⟩
    exact Finset.card_le_one.mp (le_of_eq hZ1) w₁ hm1 w₂ hm2
  have hdegL_out_le : ∀ u ∈ U', degL B1' adj_out u ≤ degL B' adj4 u := by
    intro u _
    unfold degL
    have hsub_img : B1'.filter (fun v => adj_out u v) ⊆ (B'.filter (fun w => adj4 u w)).image Prod.fst := by
      intro v hv
      obtain ⟨_, w, hw_cl, rfl, hadj⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw_cl).1, hadj⟩, rfl⟩
    exact le_trans (Finset.card_le_card hsub_img) Finset.card_image_le
  have hdegR_out_le : ∀ v ∈ B1', degR U' adj_out v ≤ r := by
    intro v hv
    have hZ1 : (B'.filter (fun w => w.1 = v)).card = 1 := (Finset.mem_filter.mp hv).2
    obtain ⟨w₀, hw₀_mem⟩ := Finset.card_pos.mp (by omega : 0 < (B'.filter (fun w => w.1 = v)).card)
    obtain ⟨hw₀B', hw₀_fst⟩ := Finset.mem_filter.mp hw₀_mem
    have hw₀B4 : w₀ ∈ B4 := hB'_sub hw₀B'
    have hsub_u : U'.filter (fun u => adj_out u v) ⊆ A4.filter (fun u => adj4 u w₀) := by
      intro u hu
      obtain ⟨huU', w, hw_cl, hwfst, hadj⟩ := Finset.mem_filter.mp hu
      have hw_eq : w = w₀ :=
        hB'_clean_inj w hw_cl w₀ (Finset.mem_filter.mpr ⟨hw₀B', by dsimp only [Z]; rw [hw₀_fst]; exact hZ1⟩)
          (hwfst.trans hw₀_fst.symm)
      subst hw_eq
      exact Finset.mem_filter.mpr ⟨hU_sub (Finset.filter_subset _ U huU'), hadj⟩
    exact le_trans (Finset.card_le_card hsub_u) (hdegB4_ub w₀ hw₀B4)
  have hEdge_out_eq : bipEdges U' B1' adj_out = bipEdges U' B'_clean adj4 := by
    unfold bipEdges degL
    refine Finset.sum_congr rfl (fun u _ => ?_)
    symm
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      obtain ⟨hw_cl, hadj⟩ := Finset.mem_filter.mp hw
      have hwB4 : w ∈ B4 := hB'_sub (Finset.mem_filter.mp hw_cl).1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hB4_proj w hwB4, (Finset.mem_filter.mp hw_cl).2⟩, w, hw_cl, rfl, hadj⟩
    · intro w₁ hw₁ w₂ hw₂ hfst
      exact hB'_clean_inj w₁ (Finset.mem_filter.mp hw₁).1 w₂ (Finset.mem_filter.mp hw₂).1 hfst
    · intro v hv
      obtain ⟨_, w, hw_cl, rfl, hadj⟩ := Finset.mem_filter.mp hv
      exact ⟨w, Finset.mem_filter.mpr ⟨hw_cl, hadj⟩, rfl⟩
  have hB1'_le : B1'.card ≤ B'.card := by
    have hsub_img : B1' ⊆ B'.image Prod.fst := by
      intro v hv
      have hZ1 : (B'.filter (fun w => w.1 = v)).card = 1 := (Finset.mem_filter.mp hv).2
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (B'.filter (fun w => w.1 = v)).card)
      exact Finset.mem_image.mpr ⟨w, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
    exact le_trans (Finset.card_le_card hsub_img) Finset.card_image_le
  have hEdge_lb :
      (bipEdges U B' adj4 : ℝ) -
        (∑ u ∈ A4, (if u ∈ U then (degL B' adj4 u : ℝ) ^ 2 else 0) / (16 * (r' : ℝ))) -
        (∑ v ∈ B_orig, (r : ℝ) * ((Z v : ℝ) * ((Z v : ℝ) - 1))) ≤
        (bipEdges U' B1' adj_out : ℝ) := by
    rw [hEdge_out_eq]
    have hloss1 : (bipEdges U B' adj4 : ℝ) - (bipEdges U' B' adj4 : ℝ) ≤
        ∑ u ∈ A4, (if u ∈ U then (degL B' adj4 u : ℝ) ^ 2 else 0) / (16 * (r' : ℝ)) := by
      have hsplit :
          (bipEdges U B' adj4 : ℝ) = (bipEdges U' B' adj4 : ℝ) +
            ∑ u ∈ U.filter (fun u => ¬ (degL B' adj4 u : ℝ) ≤ 16 * (r' : ℝ)), (degL B' adj4 u : ℝ) := by
        have hnat := Finset.sum_filter_add_sum_filter_not U
          (fun u => (degL B' adj4 u : ℝ) ≤ 16 * (r' : ℝ)) (fun u => degL B' adj4 u)
        unfold bipEdges
        dsimp only [U']
        exact_mod_cast hnat.symm
      rw [hsplit]
      have hsub1 :
          ∑ u ∈ U.filter (fun u => ¬ (degL B' adj4 u : ℝ) ≤ 16 * (r' : ℝ)), (degL B' adj4 u : ℝ) ≤
            ∑ u ∈ A4, (if u ∈ U then (degL B' adj4 u : ℝ) ^ 2 else 0) / (16 * (r' : ℝ)) := by
        calc
          ∑ u ∈ U.filter (fun u => ¬ (degL B' adj4 u : ℝ) ≤ 16 * (r' : ℝ)), (degL B' adj4 u : ℝ)
              ≤ ∑ u ∈ U.filter (fun u => ¬ (degL B' adj4 u : ℝ) ≤ 16 * (r' : ℝ)),
                  (if u ∈ U then (degL B' adj4 u : ℝ) ^ 2 else 0) / (16 * (r' : ℝ)) := by
            refine Finset.sum_le_sum (fun u hu => ?_)
            obtain ⟨huU, hgt⟩ := Finset.mem_filter.mp hu
            simp only [huU, ↓reduceIte]
            rw [le_div_iff₀ (by positivity)]
            push Not at hgt
            nlinarith only [hgt, hr'_pos]
          _ ≤ ∑ u ∈ A4, (if u ∈ U then (degL B' adj4 u : ℝ) ^ 2 else 0) / (16 * (r' : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Subset.trans (Finset.filter_subset _ U) hU_sub)
              (fun _ _ _ => by split_ifs <;> positivity)
      linarith
    have hloss2 : (bipEdges U' B' adj4 : ℝ) - (bipEdges U' B'_clean adj4 : ℝ) ≤
        ∑ v ∈ B_orig, (r : ℝ) * ((Z v : ℝ) * ((Z v : ℝ) - 1)) := by
      have hsplit :
          (bipEdges U' B' adj4 : ℝ) = (bipEdges U' B'_clean adj4 : ℝ) +
            ∑ w ∈ B'.filter (fun w => ¬ Z w.1 = 1), (degR U' adj4 w : ℝ) := by
        rw [bipEdges_eq_sum_degR, bipEdges_eq_sum_degR]
        have hnat := Finset.sum_filter_add_sum_filter_not B' (fun w => Z w.1 = 1) (fun w => degR U' adj4 w)
        dsimp only [B'_clean]
        exact_mod_cast hnat.symm
      rw [hsplit]
      have hbad_le :
          ∑ w ∈ B'.filter (fun w => ¬ Z w.1 = 1), (degR U' adj4 w : ℝ) ≤
            ∑ v ∈ B_orig, (r : ℝ) * ((Z v : ℝ) * ((Z v : ℝ) - 1)) := by
        have hstep1 :
            ∑ w ∈ B'.filter (fun w => ¬ Z w.1 = 1), (degR U' adj4 w : ℝ) ≤
              ∑ _w ∈ B'.filter (fun w => ¬ Z w.1 = 1), (r : ℝ) := by
          refine Finset.sum_le_sum (fun w hw => ?_)
          have hwB4 : w ∈ B4 := hB'_sub (Finset.mem_filter.mp hw).1
          have h1 : degR U' adj4 w ≤ degR A4 adj4 w :=
            degR_le_of_subset (Finset.Subset.trans (Finset.filter_subset _ U) hU_sub) adj4 w
          exact_mod_cast le_trans h1 (hdegB4_ub w hwB4)
        have hstep2 :
            (B'.filter (fun w => ¬ Z w.1 = 1)).card ≤
              ∑ v ∈ B_orig, (Z v) * (Z v - 1) := by
          have hsub_u : B'.filter (fun w => ¬ Z w.1 = 1) ⊆
              (B_orig.filter (fun v => 2 ≤ Z v)).biUnion (fun v => B'.filter (fun w => w.1 = v)) := by
            intro w hw
            obtain ⟨hwB', hne1⟩ := Finset.mem_filter.mp hw
            have hwB4 : w ∈ B4 := hB'_sub hwB'
            have hge1 : 1 ≤ Z w.1 :=
              Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwB', rfl⟩⟩
            exact Finset.mem_biUnion.mpr ⟨w.1,
              Finset.mem_filter.mpr ⟨hB4_proj w hwB4, by omega⟩,
              Finset.mem_filter.mpr ⟨hwB', rfl⟩⟩
          calc
            (B'.filter (fun w => ¬ Z w.1 = 1)).card
                ≤ ((B_orig.filter (fun v => 2 ≤ Z v)).biUnion
                    (fun v => B'.filter (fun w => w.1 = v))).card := Finset.card_le_card hsub_u
            _ ≤ ∑ v ∈ B_orig.filter (fun v => 2 ≤ Z v), Z v := Finset.card_biUnion_le
            _ ≤ ∑ v ∈ B_orig.filter (fun v => 2 ≤ Z v), Z v * (Z v - 1) := by
              refine Finset.sum_le_sum (fun v hv => ?_)
              have h2 : 2 ≤ Z v := (Finset.mem_filter.mp hv).2
              have h1 : 1 ≤ Z v - 1 := by omega
              nlinarith only [h1]
            _ ≤ ∑ v ∈ B_orig, Z v * (Z v - 1) :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        have hstep2r :
            ((B'.filter (fun w => ¬ Z w.1 = 1)).card : ℝ) * (r : ℝ) ≤
              ∑ v ∈ B_orig, (r : ℝ) * ((Z v : ℝ) * ((Z v : ℝ) - 1)) := by
          have hcast_term : ∀ v ∈ B_orig,
              ((Z v * (Z v - 1) : ℕ) : ℝ) = (Z v : ℝ) * ((Z v : ℝ) - 1) := by
            intro v _
            by_cases hz0 : Z v = 0
            · rw [hz0]; norm_num
            · rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
          have h2r : ((B'.filter (fun w => ¬ Z w.1 = 1)).card : ℝ) ≤
              ∑ v ∈ B_orig, (Z v : ℝ) * ((Z v : ℝ) - 1) := by
            have h := (Nat.cast_le (α := ℝ)).mpr hstep2
            rw [Nat.cast_sum] at h
            rwa [Finset.sum_congr rfl hcast_term] at h
          rw [← Finset.mul_sum, mul_comm]
          exact mul_le_mul_of_nonneg_left h2r (le_of_lt hr_pos)
        rw [Finset.sum_const, nsmul_eq_mul] at hstep1
        linarith
      linarith
    linarith
  have hscore_out : ((r' : ℝ) / 4) * ((U'.card : ℝ) + (B1'.card : ℝ)) < (bipEdges U' B1' adj_out : ℝ) := by
    have hU'_le : (U'.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ U)
    have hB1'_le_r : (B1'.card : ℝ) ≤ (B'.card : ℝ) := by exact_mod_cast hB1'_le
    change (bipEdges U B' adj4 : ℝ) -
        (∑ u ∈ A4, (if u ∈ U then (degL B' adj4 u : ℝ) ^ 2 else 0) / (16 * (r' : ℝ))) -
        (∑ v ∈ B_orig, (r : ℝ) * ((Z v : ℝ) * ((Z v : ℝ) - 1))) ≤
        (bipEdges U' B1' adj_out : ℝ) at hEdge_lb
    nlinarith only [hscore_pos, hEdge_lb, hU'_le, hB1'_le_r, hr'_pos]
  have hE_out_pos : 0 < bipEdges U' B1' adj_out := by
    have hnn : 0 ≤ ((r' : ℝ) / 4) * ((U'.card : ℝ) + (B1'.card : ℝ)) :=
      mul_nonneg (div_nonneg (le_of_lt hr'_pos) (by norm_num))
        (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hpos_r : (0 : ℝ) < (bipEdges U' B1' adj_out : ℝ) := lt_of_le_of_lt hnn hscore_out
    exact_mod_cast hpos_r
  have hcard_out_pos : 0 < U'.card + B1'.card := by
    by_contra h0
    have hU0 : U' = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hU0] at hE_out_pos
    unfold bipEdges at hE_out_pos
    rw [Finset.sum_empty] at hE_out_pos
    omega
  refine ⟨U', B1', adj_out, inferInstance, Finset.Subset.trans (Finset.filter_subset _ U) hU_sub,
    Finset.filter_subset _ B_orig, ?_, hcard_out_pos, ?_, ?_, ?_⟩
  · intro u hu v _ hadj
    obtain ⟨w, hw_cl, rfl, hadj4⟩ := hadj
    exact hadj4_G u (hU_sub (Finset.filter_subset _ U hu)) w
      (hB'_sub (Finset.mem_filter.mp hw_cl).1) hadj4
  · have hpos_r : (0 : ℝ) < ((U'.card + B1'.card : ℕ) : ℝ) := by exact_mod_cast hcard_out_pos
    rw [lt_div_iff₀ hpos_r]
    push_cast
    linarith
  · intro u hu
    have h1 : (degL B1' adj_out u : ℝ) ≤ (degL B' adj4 u : ℝ) := by exact_mod_cast hdegL_out_le u hu
    exact le_trans h1 (Finset.mem_filter.mp hu).2
  · intro v hv
    exact_mod_cast hdegR_out_le v hv

/-- Core Case II randomized extraction: equalized non-uniform product-Bernoulli sampling
on cloned bipartite graph `(A4, B4, adj4)` with second-moment control. -/
lemma case2_random_sampling {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A_orig B_orig A4 : Finset V) (B4 : Finset (V × ℕ))
    (_hdisj_orig : Disjoint A_orig B_orig) (_hA4_sub : A4 ⊆ A_orig)
    (hB4_proj : ∀ w ∈ B4, w.1 ∈ B_orig)
    (adj4 : V → (V × ℕ) → Prop) [DecidableRel adj4]
    (hadj4_G : ∀ u ∈ A4, ∀ w ∈ B4, adj4 u w → G.Adj u w.1)
    (hfree4 : BipK44Free A4 B4 adj4)
    (r r' : ℕ) (hr : 1000 ≤ r) (hr'_eq : r' = r / 28)
    (tm : ℝ) (htm : 100 * (r : ℝ) ≤ tm)
    (hE4_pos : 0 < bipEdges A4 B4 adj4)
    (hdegA4 : ∀ u ∈ A4, (2 : ℝ) ^ tm / 2800 ≤ (degL B4 adj4 u : ℝ) ∧
      (degL B4 adj4 u : ℝ) ≤ (2 : ℝ) ^ (tm * (1 + 1 / (20 * (r : ℝ)))))
    (hdegB4 : ∀ w ∈ B4, r' ≤ degR A4 adj4 w ∧ degR A4 adj4 w ≤ r)
    (hcodeg4 : ∀ u ∈ A4, ∀ u' ∈ A4, u ≠ u' →
      (codegL B4 adj4 u u' : ℝ) ≤ 4 * ((2 : ℝ) ^ (tm * (1 + 1 / (20 * (r : ℝ))))) ^ ((3 : ℝ) / 4))
    (hclone_cnt : ∀ v ∈ B_orig,
      ((B4.filter (fun w => w.1 = v)).card : ℝ) ≤
        (2 : ℝ) ^ (tm * (1 + 1 / (20 * (r : ℝ)))) / (r : ℝ))
    (hclone_disj : ∀ w₁ ∈ B4, ∀ w₂ ∈ B4, w₁.1 = w₂.1 → w₁ ≠ w₂ →
      Disjoint (A4.filter (fun u => adj4 u w₁)) (A4.filter (fun u => adj4 u w₂))) :
    ∃ (U' : Finset V) (B1' : Finset V) (adj_out : V → V → Prop) (_ : DecidableRel adj_out),
      U' ⊆ A4 ∧ B1' ⊆ B_orig ∧
      (∀ u ∈ U', ∀ v ∈ B1', adj_out u v → G.Adj u v) ∧
      0 < U'.card + B1'.card ∧
      (r' : ℝ) / 2 < (2 * (bipEdges U' B1' adj_out : ℝ)) / ((U'.card + B1'.card : ℕ) : ℝ) ∧
      (∀ u ∈ U', (degL B1' adj_out u : ℝ) ≤ 16 * (r' : ℝ)) ∧
      (∀ v ∈ B1', (degR U' adj_out v : ℝ) ≤ (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr'_pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast (by omega : 0 < r')
  let Dm1 : ℝ := (2 : ℝ) ^ (tm * (1 + 1 / (20 * (r : ℝ))))
  let Dlow : ℝ := (2 : ℝ) ^ tm / 2800
  let q : ℝ := (r' : ℝ) ^ (1 / ((r - 1 : ℕ) : ℝ)) * Dlow ^ (-(r : ℝ) / ((r - 1 : ℕ) : ℝ))
  obtain ⟨hDlow_lb, hDlow_ge1, hq_pos, hqDlow_r, hqDlow_r1, hqDm1_le_inv1000, hqDlow_le1⟩ :=
    case2_q_bounds r r' hr hr'_eq tm htm
  have hDlow_pos : 0 < Dlow := lt_of_lt_of_le (by norm_num) hDlow_ge1
  have hqDm1_le1 : q * Dm1 ≤ 1 := le_trans hqDm1_le_inv1000 (by norm_num)
  let p : V → ℝ := fun u => q * (degL B4 adj4 u : ℝ)
  have hp_range : ∀ u ∈ A4, 0 ≤ p u ∧ p u ≤ 1 := by
    intro u hu
    refine ⟨by dsimp only [p]; positivity, ?_⟩
    dsimp only [p]
    exact le_trans (mul_le_mul_of_nonneg_left (hdegA4 u hu).2 (le_of_lt hq_pos)) hqDm1_le1
  have hp_lb : ∀ u ∈ A4, q * Dlow ≤ p u :=
    fun u hu => mul_le_mul_of_nonneg_left (hdegA4 u hu).1 (le_of_lt hq_pos)
  let nbA : (V × ℕ) → Finset V := fun w => A4.filter (fun u => adj4 u w)
  let ρ : (V × ℕ) → ℝ := fun w => (q * Dlow) ^ r / (∏ u ∈ nbA w, p u)
  let Wprod : Finset V → Finset (V × ℕ) → ℝ :=
    fun U Vk => bernoulliWeight A4 p U * bernoulliWeight B4 ρ Vk
  obtain ⟨hρ_range, hB'_prob, hB'_pair_prob⟩ :=
    case2_bernoulli_probs A4 B4 adj4 p q Dlow r r' hq_pos hDlow_pos hqDlow_le1 hqDlow_r
      hp_lb (fun w hw => (hdegB4 w hw).2)
  let B'of : Finset V → Finset (V × ℕ) → Finset (V × ℕ) :=
    fun U Vk => B4.filter (fun w => nbA w ⊆ U ∧ w ∈ Vk)
  let Zv : Finset V → Finset (V × ℕ) → V → ℕ :=
    fun U Vk v => ((B'of U Vk).filter (fun w => w.1 = v)).card
  have hE_Xu_sq : ∀ u ∈ A4,
      ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
        Wprod U Vk * (if u ∈ U then (degL (B'of U Vk) adj4 u : ℝ) ^ 2 else 0) ≤
          p u * (2 * (r' : ℝ) ^ 2) :=
    fun u hu =>
      case2_second_moment_u A4 B4 adj4 hfree4 r r' hr hr'_eq tm q htm hq_pos hDlow_lb hDlow_ge1
        hqDlow_le1 hqDlow_r1 (fun z hz => (hdegA4 z hz).1) (fun w hw => (hdegB4 w hw).2)
        hcodeg4 Wprod hB'_prob hB'_pair_prob hu
  have hE_lossClone :
      ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
        Wprod U Vk * (∑ v ∈ B_orig, (r : ℝ) * ((Zv U Vk v : ℝ) * ((Zv U Vk v : ℝ) - 1))) ≤
          (1 / 8) * (r' : ℝ) * q * (bipEdges A4 B4 adj4 : ℝ) :=
    case2_clone_collision_loss B_orig A4 B4 hB4_proj adj4 r r' hr hr'_eq q Dm1 hq_pos
      hqDm1_le_inv1000 (fun w hw => (hdegB4 w hw).1) hclone_cnt hclone_disj Wprod hB'_pair_prob
  let e4 : ℝ := (bipEdges A4 B4 adj4 : ℝ)
  have he4_pos : 0 < e4 := by dsimp only [e4]; exact_mod_cast hE4_pos
  have hE_U : ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset, Wprod U Vk * (U.card : ℝ) = q * e4 := by
    have hcard : ∀ U ∈ A4.powerset, (U.card : ℝ) = ∑ u ∈ A4, if u ∈ U then (1 : ℝ) else 0 := by
      intro U hU
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hU)]
    calc
      ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset, Wprod U Vk * (U.card : ℝ)
          = ∑ U ∈ A4.powerset, bernoulliWeight A4 p U * (U.card : ℝ) *
              ∑ Vk ∈ B4.powerset, bernoulliWeight B4 ρ Vk := by
        refine Finset.sum_congr rfl (fun U _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun Vk _ => by dsimp only [Wprod]; ring)
      _ = ∑ U ∈ A4.powerset, bernoulliWeight A4 p U * (U.card : ℝ) := by
        simp_rw [sum_bernoulliWeight, mul_one]
      _ = ∑ U ∈ A4.powerset, ∑ u ∈ A4, bernoulliWeight A4 p U * (if u ∈ U then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl (fun U hU => by rw [hcard U hU, Finset.mul_sum])
      _ = ∑ u ∈ A4, ∑ U ∈ A4.powerset, bernoulliWeight A4 p U * (if u ∈ U then (1 : ℝ) else 0) :=
        Finset.sum_comm
      _ = ∑ u ∈ A4, p u := Finset.sum_congr rfl (fun u hu => sum_bernoulliWeight_mem A4 p hu)
      _ = q * e4 := by
        dsimp only [p, e4]; rw [← Finset.mul_sum]; unfold bipEdges; push_cast; rfl
  have hE_B' : ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset, Wprod U Vk * ((B'of U Vk).card : ℝ) ≤ q * e4 := by
    have hcard : ∀ U Vk, ((B'of U Vk).card : ℝ) =
        ∑ w ∈ B4, if nbA w ⊆ U ∧ w ∈ Vk then (1 : ℝ) else 0 := by
      intro U Vk
      rw [Finset.sum_boole]
    have h1 :
        ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset, Wprod U Vk * ((B'of U Vk).card : ℝ) =
          (B4.card : ℝ) * (q * (r' : ℝ)) := by
      simp_rw [hcard, Finset.mul_sum]
      calc
        ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset, ∑ w ∈ B4,
            Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk then (1 : ℝ) else 0)
            = ∑ U ∈ A4.powerset, ∑ w ∈ B4, ∑ Vk ∈ B4.powerset,
                Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ w ∈ B4, ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
              Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk then (1 : ℝ) else 0) := Finset.sum_comm
        _ = ∑ _w ∈ B4, (q * (r' : ℝ)) := Finset.sum_congr rfl hB'_prob
        _ = (B4.card : ℝ) * (q * (r' : ℝ)) := by simp
    rw [h1]
    have hB4_r' : (B4.card : ℝ) * (r' : ℝ) ≤ e4 := by
      have hnat : B4.card * r' ≤ bipEdges A4 B4 adj4 := by
        rw [bipEdges_eq_sum_degR]
        calc
          B4.card * r' = ∑ _w ∈ B4, r' := by simp
          _ ≤ ∑ w ∈ B4, degR A4 adj4 w := Finset.sum_le_sum (fun w hw => (hdegB4 w hw).1)
      dsimp only [e4]
      exact_mod_cast hnat
    nlinarith only [hB4_r', hq_pos]
  have hE_edges :
      ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset, Wprod U Vk * (bipEdges U (B'of U Vk) adj4 : ℝ) =
        (r' : ℝ) * q * e4 := by
    have hedge_eq : ∀ U ∈ A4.powerset, ∀ Vk,
        (bipEdges U (B'of U Vk) adj4 : ℝ) =
          ∑ w ∈ B4, (degR A4 adj4 w : ℝ) * (if nbA w ⊆ U ∧ w ∈ Vk then (1 : ℝ) else 0) := by
      intro U hU Vk
      rw [bipEdges_eq_sum_degR]
      have hdeg_same : ∀ w ∈ B'of U Vk, degR U adj4 w = degR A4 adj4 w := by
        intro w hw
        have hsub : nbA w ⊆ U := (Finset.mem_filter.mp hw).2.1
        have hUsub : U ⊆ A4 := Finset.mem_powerset.mp hU
        unfold degR
        congr 1
        ext u
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨hUsub h.1, h.2⟩, fun h => ⟨hsub (Finset.mem_filter.mpr h), h.2⟩⟩
      have hsum1 : (∑ w ∈ B'of U Vk, (degR U adj4 w : ℝ)) =
          ∑ w ∈ B'of U Vk, (degR A4 adj4 w : ℝ) :=
        Finset.sum_congr rfl (fun w hw => by exact_mod_cast hdeg_same w hw)
      have hcast : ((∑ w ∈ B'of U Vk, degR U adj4 w : ℕ) : ℝ) = ∑ w ∈ B'of U Vk, (degR U adj4 w : ℝ) := by
        push_cast; rfl
      rw [hcast, hsum1]
      dsimp only [B'of]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      split_ifs <;> ring
    have hswap :
        ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset, Wprod U Vk * (bipEdges U (B'of U Vk) adj4 : ℝ) =
          ∑ w ∈ B4, (degR A4 adj4 w : ℝ) *
            ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
              Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk then (1 : ℝ) else 0) := by
      calc
        ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset, Wprod U Vk * (bipEdges U (B'of U Vk) adj4 : ℝ)
            = ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset, ∑ w ∈ B4,
                (degR A4 adj4 w : ℝ) * (Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl (fun U hU => Finset.sum_congr rfl (fun Vk _ => ?_))
          rw [hedge_eq U hU Vk, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun _ _ => by ring)
        _ = ∑ U ∈ A4.powerset, ∑ w ∈ B4, ∑ Vk ∈ B4.powerset,
              (degR A4 adj4 w : ℝ) * (Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk then (1 : ℝ) else 0)) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ w ∈ B4, ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
              (degR A4 adj4 w : ℝ) * (Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk then (1 : ℝ) else 0)) :=
          Finset.sum_comm
        _ = ∑ w ∈ B4, (degR A4 adj4 w : ℝ) *
              ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
                Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl (fun w _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
    rw [hswap]
    have hsum_degR : ∑ w ∈ B4, (degR A4 adj4 w : ℝ) = e4 := by
      dsimp only [e4]; rw [bipEdges_eq_sum_degR]; push_cast; rfl
    calc
      ∑ w ∈ B4, (degR A4 adj4 w : ℝ) *
          ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
            Wprod U Vk * (if nbA w ⊆ U ∧ w ∈ Vk then (1 : ℝ) else 0)
          = ∑ w ∈ B4, (degR A4 adj4 w : ℝ) * (q * (r' : ℝ)) :=
        Finset.sum_congr rfl (fun w hw => by rw [hB'_prob w hw])
      _ = e4 * (q * (r' : ℝ)) := by rw [← Finset.sum_mul, hsum_degR]
      _ = (r' : ℝ) * q * e4 := by ring
  have hE_lossU :
      ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
        Wprod U Vk * (∑ u ∈ A4, (if u ∈ U then (degL (B'of U Vk) adj4 u : ℝ) ^ 2 else 0) / (16 * (r' : ℝ))) ≤
          (1 / 8) * (r' : ℝ) * q * e4 := by
    have hswap :
        ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
          Wprod U Vk * (∑ u ∈ A4, (if u ∈ U then (degL (B'of U Vk) adj4 u : ℝ) ^ 2 else 0) / (16 * (r' : ℝ))) =
          (∑ u ∈ A4, ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
            Wprod U Vk * (if u ∈ U then (degL (B'of U Vk) adj4 u : ℝ) ^ 2 else 0)) / (16 * (r' : ℝ)) := by
      rw [Finset.sum_div]
      calc
        ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
            Wprod U Vk * (∑ u ∈ A4, (if u ∈ U then (degL (B'of U Vk) adj4 u : ℝ) ^ 2 else 0) / (16 * (r' : ℝ)))
            = ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset, ∑ u ∈ A4,
                (Wprod U Vk * (if u ∈ U then (degL (B'of U Vk) adj4 u : ℝ) ^ 2 else 0)) / (16 * (r' : ℝ)) := by
          refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
        _ = ∑ U ∈ A4.powerset, ∑ u ∈ A4, ∑ Vk ∈ B4.powerset,
              (Wprod U Vk * (if u ∈ U then (degL (B'of U Vk) adj4 u : ℝ) ^ 2 else 0)) / (16 * (r' : ℝ)) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ u ∈ A4, ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
              (Wprod U Vk * (if u ∈ U then (degL (B'of U Vk) adj4 u : ℝ) ^ 2 else 0)) / (16 * (r' : ℝ)) :=
          Finset.sum_comm
        _ = ∑ u ∈ A4, (∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
              Wprod U Vk * (if u ∈ U then (degL (B'of U Vk) adj4 u : ℝ) ^ 2 else 0)) / (16 * (r' : ℝ)) := by
          refine Finset.sum_congr rfl (fun _ _ => ?_)
          simp_rw [← Finset.sum_div]
    rw [hswap, div_le_iff₀ (by positivity)]
    have hsum_p : ∑ u ∈ A4, p u = q * e4 := by
      dsimp only [p, e4]; rw [← Finset.mul_sum]; unfold bipEdges; push_cast; rfl
    calc
      ∑ u ∈ A4, ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
          Wprod U Vk * (if u ∈ U then (degL (B'of U Vk) adj4 u : ℝ) ^ 2 else 0)
          ≤ ∑ u ∈ A4, p u * (2 * (r' : ℝ) ^ 2) := Finset.sum_le_sum hE_Xu_sq
      _ = (q * e4) * (2 * (r' : ℝ) ^ 2) := by rw [← Finset.sum_mul, hsum_p]
      _ = (1 / 8) * (r' : ℝ) * q * e4 * (16 * (r' : ℝ)) := by ring
  let score : Finset V → Finset (V × ℕ) → ℝ := fun U Vk =>
    (bipEdges U (B'of U Vk) adj4 : ℝ) -
      (∑ u ∈ A4, (if u ∈ U then (degL (B'of U Vk) adj4 u : ℝ) ^ 2 else 0) / (16 * (r' : ℝ))) -
      (∑ v ∈ B_orig, (r : ℝ) * ((Zv U Vk v : ℝ) * ((Zv U Vk v : ℝ) - 1))) -
      ((r' : ℝ) / 4) * ((U.card : ℝ) + ((B'of U Vk).card : ℝ))
  have hE_score_pos :
      0 < ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset, Wprod U Vk * score U Vk := by
    have hexp :
        ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset, Wprod U Vk * score U Vk =
          (∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset, Wprod U Vk * (bipEdges U (B'of U Vk) adj4 : ℝ)) -
          (∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
            Wprod U Vk * (∑ u ∈ A4, (if u ∈ U then (degL (B'of U Vk) adj4 u : ℝ) ^ 2 else 0) / (16 * (r' : ℝ)))) -
          (∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset,
            Wprod U Vk * (∑ v ∈ B_orig, (r : ℝ) * ((Zv U Vk v : ℝ) * ((Zv U Vk v : ℝ) - 1)))) -
          ((r' : ℝ) / 4) * (
            (∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset, Wprod U Vk * (U.card : ℝ)) +
            (∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset, Wprod U Vk * ((B'of U Vk).card : ℝ))) := by
      dsimp only [score]
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib]
      have hU_pull :
          ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset, Wprod U Vk * ((r' : ℝ) / 4 * (U.card : ℝ)) =
            (r' : ℝ) / 4 * ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset, Wprod U Vk * (U.card : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => ?_)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      have hB_pull :
          ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset, Wprod U Vk * ((r' : ℝ) / 4 * ((B'of U Vk).card : ℝ)) =
            (r' : ℝ) / 4 * ∑ U ∈ A4.powerset, ∑ Vk ∈ B4.powerset, Wprod U Vk * ((B'of U Vk).card : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => ?_)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hU_pull, hB_pull]
    rw [hexp, hE_edges, hE_U]
    have hpos_qe : 0 < (r' : ℝ) * q * e4 := mul_pos (mul_pos hr'_pos hq_pos) he4_pos
    nlinarith only [hE_lossU, hE_lossClone, hE_B', hpos_qe, hr'_pos]
  obtain ⟨U, hU_sub, Vk, _hVk_sub, hscore_pos⟩ :=
    exists_pair_subset_of_sum_bernoulliWeight_pos hp_range hρ_range hE_score_pos
  exact case2_extract_clean G B_orig A4 U B4 (B'of U Vk) hU_sub (Finset.filter_subset _ B4) hB4_proj
    adj4 hadj4_G r r' (by omega) (by omega) (fun w hw => (hdegB4 w hw).2) hscore_pos

end Case2RandomSampling

end Conjectures.Erdos.P585
