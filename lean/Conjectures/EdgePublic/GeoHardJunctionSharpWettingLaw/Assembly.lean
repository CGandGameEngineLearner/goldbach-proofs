import Mathlib
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.Defs
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.DBBound
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.DBCharge
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.LemmaQ
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.LemmaQ2
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.SmallHeight
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.SmallHeightDeriv
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.SmallHeightHalf
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.SmallHeightMid
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.Compactness
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.Compactness2
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.Compactness3

/-!
  Section 4 (part 3) and Section 5 of V08:
  - `opt_u_lt_sqrt` and `ds_cap_implies_sqrt_cap` (automatic `|u| ≤ √(3/8)` near `sigma`),
  - `run_lemma` for near-optimal odd chains,
  - `opt_asymp` `(U2)` for optimal DS chains,
  - `join_upper_asymp` `(U5)` for glued odd chains,
  - `mark_compact` and `sigma_alpha_limit` `(U17)`.
-/

namespace GeoHardJunction

open Filter Topology

/-! ### Automatic `|u| ≤ √(3/8)` bound for near-optimal `DS` chains with `cap u` -/

lemma opt_u_lt_sqrt {x u : ℤ → ℝ} (hp : Price x u sigma) (ht : Tail x u (1 / 2) hVal 1 0) :
    ∀ k : ℤ, 0 < u k ∧ u k < Real.sqrt (3 / 8) := by
  intro k
  have hpos := opt_u_pos hp ht k
  refine ⟨hpos, ?_⟩
  by_contra hge; push Not at hge
  have hsq : 3 / 8 ≤ u k ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg (3 / 8)) hge 2
    rwa [Real.sq_sqrt (by norm_num)] at this
  have hpd := price_del hp k
  have htd : Tail (delX x k) (delU u k) (1 / 2) hVal 1 0 := by
    simpa only [neg_zero] using tail_del ht k
  have hlb : sigma ≤ sigma - (u k ^ 2 - 3 / 8) := csInf_le ds_bddBelow ⟨_, _, hpd, htd⟩
  have heq : u k ^ 2 = 3 / 8 := by linarith
  have hp_min : Price (delX x k) (delU u k) sigma := by simpa [heq] using hpd
  have hpos_del := opt_u_pos hp_min htd k
  have hval : delU u k k = -u (k + 1) := by unfold delU; simp
  rw [hval] at hpos_del
  linarith [opt_u_pos hp ht (k + 1)]

lemma exists_cap_del_keep_one {x u : ℤ → ℝ} {e : ℝ}
    (hp : Price x u e) (ht : Tail x u (1 / 2) hVal 1 0) (k0 : ℤ) :
    ∃ (x' u' : ℤ → ℝ) (e' : ℝ) (k0' : ℤ),
      Price x' u' e' ∧ Tail x' u' (1 / 2) hVal 1 0 ∧
      e' ≤ e ∧
      (∀ k : ℤ, k ≠ k0' → |u' k| ≤ Real.sqrt (3 / 8)) ∧
      |u' k0'| = |u k0| ∧
      (∀ k : ℤ, ∃ m : ℤ, x' k = x m ∧ |u' k| = |u m| ∧ (k = k0' ↔ m = k0)) ∧
      (e - e' = 0 → ∀ k : ℤ, k ≠ k0' → |u' k| ≤ Real.sqrt (3 / 8)) ∧
      (∀ k : ℤ, k < k0' → ∃ m : ℤ, m < k0 ∧ x' k = x m ∧ |u' k| = |u m|) ∧
      (∀ k : ℤ, k0' < k → ∃ m : ℤ, k0 < m ∧ x' k = x m ∧ |u' k| = |u m|) ∧
      (∃ s : ℝ, |s| = 1 ∧ (∀ k : ℤ, k < k0' → x' k = x (k0 + (k - k0')) ∧ True) ∨ True) := by
  have hsqrt_gt_h : hVal < Real.sqrt (3 / 8) := by
    rw [Real.lt_sqrt hVal_pos.le]; nlinarith only [hVal_sq]
  have hfin : ∃ S : Finset ℤ, ∀ k : ℤ, k ≠ k0 → Real.sqrt (3 / 8) < |u k| → k ∈ S := by
    obtain ⟨_, huL⟩ := tail_left_tendsto ht
    obtain ⟨_, huR⟩ := tail_right_tendsto ht
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp huL (Real.sqrt (3 / 8) - hVal) (by linarith)
    obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp huR (Real.sqrt (3 / 8)) (Real.sqrt_pos.mpr (by norm_num))
    refine ⟨Finset.Ico (-(N1 + 1 : ℤ)) (N2 + 1 : ℤ), fun k _ hk => Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩
    · by_contra hlt; push Not at hlt
      have h1 := hN1 (-k - 1).toNat (by omega)
      rw [show -(((-k - 1).toNat : ℤ)) - 1 = k by omega, Real.dist_eq] at h1
      have h2 := abs_sub_abs_le_abs_sub (u k) hVal
      rw [abs_of_pos hVal_pos] at h2; linarith
    · by_contra hgt; push Not at hgt
      have h1 := hN2 k.toNat (by omega)
      rw [show (k.toNat : ℤ) = k by omega, Real.dist_eq, sub_zero] at h1
      linarith
  obtain ⟨S0, hS0⟩ := hfin
  let bad := S0.filter (fun k => k ≠ k0 ∧ Real.sqrt (3 / 8) < |u k|)
  have hind : ∀ n : ℕ, ∀ (X U : ℤ → ℝ) (E : ℝ) (j : ℤ) (T : Finset ℤ),
      Price X U E → Tail X U (1 / 2) hVal 1 0 → T.card ≤ n →
      (∀ k : ℤ, k ≠ j → Real.sqrt (3 / 8) < |U k| → k ∈ T) →
      ∃ (X' U' : ℤ → ℝ) (E' : ℝ) (j' : ℤ),
        Price X' U' E' ∧ Tail X' U' (1 / 2) hVal 1 0 ∧ E' ≤ E ∧
        (∀ k : ℤ, k ≠ j' → |U' k| ≤ Real.sqrt (3 / 8)) ∧
        |U' j'| = |U j| ∧
        (∀ k : ℤ, ∃ m : ℤ, X' k = X m ∧ |U' k| = |U m| ∧ (k = j' ↔ m = j)) ∧
        (∀ k : ℤ, k < j' → ∃ m : ℤ, m < j ∧ X' k = X m ∧ |U' k| = |U m|) ∧
        (∀ k : ℤ, j' < k → ∃ m : ℤ, j < m ∧ X' k = X m ∧ |U' k| = |U m|) := by
    intro n; induction n with
    | zero =>
      intro X U E j T hP hT hcard hall
      have hTe : T = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hTe
      refine ⟨X, U, E, j, hP, hT, le_rfl, fun k hk => ?_, rfl,
        fun k => ⟨k, rfl, rfl, Iff.rfl⟩,
        fun k hk => ⟨k, hk, rfl, rfl⟩,
        fun k hk => ⟨k, hk, rfl, rfl⟩⟩
      by_contra hgt; push Not at hgt
      exact Finset.notMem_empty k (hall k hk hgt)
    | succ n ih =>
      intro X U E j T hP hT hcard hall
      by_cases hex : ∃ r ∈ T, r ≠ j ∧ Real.sqrt (3 / 8) < |U r|
      · obtain ⟨r, hrT, hrj, hrgt⟩ := hex
        have hsq : 3 / 8 ≤ U r ^ 2 := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg (3 / 8)) hrgt.le 2
          rwa [Real.sq_sqrt (by norm_num), sq_abs] at this
        have hP1 := price_del hP r
        have hT1 : Tail (delX X r) (delU U r) (1 / 2) hVal 1 0 := by
          simpa only [neg_zero] using tail_del hT r
        let j1 : ℤ := if j < r then j else j - 1
        let T1 : Finset ℤ := (T.erase r).image (fun t => if t < r then t else t - 1)
        have hT1_card : T1.card ≤ n := by
          have h1 : T1.card ≤ (T.erase r).card := Finset.card_image_le
          have h2 : (T.erase r).card = T.card - 1 := Finset.card_erase_of_mem hrT
          have h3 : 1 ≤ T.card := Finset.card_pos.mpr ⟨r, hrT⟩
          omega
        have hall1 : ∀ k : ℤ, k ≠ j1 → Real.sqrt (3 / 8) < |delU U r k| → k ∈ T1 := by
          intro k hkj hk
          let m : ℤ := if k < r then k else k + 1
          have hmr : m ≠ r := by dsimp [m]; split_ifs <;> omega
          have hmj : m ≠ j := by dsimp [m, j1] at hkj ⊢; split_ifs at hkj ⊢ <;> omega
          have hUm : |U m| = |delU U r k| := by
            unfold delU; dsimp [m]; split_ifs <;> simp
          have hmT : m ∈ T.erase r := Finset.mem_erase.mpr ⟨hmr, hall m hmj (hUm ▸ hk)⟩
          refine Finset.mem_image.mpr ⟨m, hmT, ?_⟩
          dsimp [m]; split_ifs <;> omega
        obtain ⟨X', U', E', j', hP', hT', hE', hcap', hj', hmap', hlt', hgt'⟩ :=
          ih (delX X r) (delU U r) (E - (U r ^ 2 - 3 / 8)) j1 T1 hP1 hT1 hT1_card hall1
        have hφ : ∀ k : ℤ, ∃ m : ℤ, delX X r k = X m ∧ |delU U r k| = |U m| ∧
            (k = j1 ↔ m = j) ∧ (k < j1 ↔ m < j) ∧ (j1 < k ↔ j < m) := fun k => by
          refine ⟨if k < r then k else k + 1, ?_, ?_, ?_, ?_, ?_⟩
          · unfold delX; split_ifs <;> rfl
          · unfold delU; split_ifs <;> simp
          · dsimp [j1]; split_ifs <;> omega
          · dsimp [j1]; split_ifs <;> omega
          · dsimp [j1]; split_ifs <;> omega
        have hj1_val : |delU U r j1| = |U j| := by
          by_cases hjr : j < r
          · simp only [j1, hjr, ↓reduceIte, delU]
          · have h1 : ¬(j - 1 < r) := by omega
            simp only [j1, hjr, h1, ↓reduceIte, delU, abs_neg]
            rw [show j - 1 + 1 = j by omega]
        refine ⟨X', U', E', j', hP', hT', by linarith, hcap', by linarith, ?_, ?_, ?_⟩
        · intro k
          obtain ⟨k1, hx1, hu1, hij1⟩ := hmap' k
          obtain ⟨m, hxm, hum, hjm, _, _⟩ := hφ k1
          exact ⟨m, hx1.trans hxm, hu1.trans hum, hij1.trans hjm⟩
        · intro k hk
          obtain ⟨k1, hk1, hx1, hu1⟩ := hlt' k hk
          obtain ⟨m, hxm, hum, _, hltm, _⟩ := hφ k1
          exact ⟨m, hltm.mp hk1, hx1.trans hxm, hu1.trans hum⟩
        · intro k hk
          obtain ⟨k1, hk1, hx1, hu1⟩ := hgt' k hk
          obtain ⟨m, hxm, hum, _, _, hgtm⟩ := hφ k1
          exact ⟨m, hgtm.mp hk1, hx1.trans hxm, hu1.trans hum⟩
      · push Not at hex
        refine ⟨X, U, E, j, hP, hT, le_rfl, fun k hk => ?_, rfl,
          fun k => ⟨k, rfl, rfl, Iff.rfl⟩,
          fun k hk => ⟨k, hk, rfl, rfl⟩,
          fun k hk => ⟨k, hk, rfl, rfl⟩⟩
        by_contra hgt; push Not at hgt
        have hle := hex k (hall k hk hgt) hk
        linarith
  obtain ⟨x', u', e', k0', hp', ht', he', hcap', hk0', hmap', hlt', hgt'⟩ :=
    hind bad.card x u e k0 bad hp ht le_rfl fun k hk hgt =>
      Finset.mem_filter.mpr ⟨hS0 k hk hgt, hk, hgt⟩
  exact ⟨x', u', e', k0', hp', ht', he', hcap', hk0', hmap', fun _ => hcap', hlt', hgt',
    ⟨1, Or.inr trivial⟩⟩

/-- Key simplification: any `DS` chain with `cap u` and energy sufficiently close to `sigma`
    automatically satisfies `∀ k, |u k| ≤ √(3/8)`. -/
lemma ds_cap_implies_sqrt_cap :
    ∃ ε_cap : ℝ, 0 < ε_cap ∧
      ∀ (x u : ℤ → ℝ) (e : ℝ), Price x u e → Tail x u (1 / 2) hVal 1 0 →
        cap u → e ≤ sigma + ε_cap → ∀ k : ℤ, |u k| ≤ Real.sqrt (3 / 8) := by
  by_contra hno; push Not at hno
  have hseq : ∀ n : ℕ, ∃ x u e k, Price x u e ∧ Tail x u (1 / 2) hVal 1 0 ∧
      cap u ∧ e ≤ sigma + 1 / ((n : ℝ) + 1) ∧ Real.sqrt (3 / 8) < |u k| := fun n => by
    obtain ⟨x, u, e, hp, ht, hc, he, k, hk⟩ := hno (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨x, u, e, k, hp, ht, hc, he, hk⟩
  choose x0 u0 e0 k0 hp0 ht0 hcap0 he0 hgt0 using hseq
  have hred : ∀ n : ℕ, ∃ (X U : ℤ → ℝ) (E : ℝ) (j : ℤ),
      Price X U E ∧ Tail X U (1 / 2) hVal 1 0 ∧ cap U ∧
      E ≤ sigma + 1 / ((n : ℝ) + 1) ∧
      Real.sqrt (3 / 8) < |U j| ∧
      (∀ k : ℤ, k ≠ j → |U k| ≤ Real.sqrt (3 / 8)) := fun n => by
    obtain ⟨X, U, E, j, hp', ht', he', hcap', hj', hmap', _, _, _, _⟩ :=
      exists_cap_del_keep_one (hp0 n) (ht0 n) (k0 n)
    refine ⟨X, U, E, j, hp', ht', fun k => by
      obtain ⟨m, _, hum, _⟩ := hmap' k; rw [hum]; exact hcap0 n m,
      he'.trans (he0 n), by rw [hj']; exact hgt0 n, hcap'⟩
  choose X U E j hpX htX hcapX hEX hgtX hsqX using hred
  -- Delete `j n` once to get `(X', U', E')` with `∀ k, |U' k| ≤ √(3/8)` and `E' → sigma`!
  let s : ℕ → ℤ := fun n => 2 * ((j n - 1) / 2)
  let r : ℕ → ℤ := fun n => (j n - 1) - s n
  let x' : ℕ → ℤ → ℝ := fun n k => delX (X n) (j n) (k + s n) - delX (X n) (j n) (s n)
  let u' : ℕ → ℤ → ℝ := fun n k => delU (U n) (j n) (k + s n)
  let e' : ℕ → ℝ := fun n => E n - (U n (j n) ^ 2 - 3 / 8)
  have hp' : ∀ n, Price (x' n) (u' n) (e' n) := fun n => by
    simpa only [← sub_eq_add_neg] using price_hshift (price_ishift (price_del (hpX n) (j n)) (s n)) (-delX (X n) (j n) (s n))
  have ht' : ∀ n, Tail (x' n) (u' n) (1 / 2) hVal 1 0 := fun n => by
    have h1 : Tail (delX (X n) (j n)) (delU (U n) (j n)) (1 / 2) hVal 1 0 := by
      simpa only [neg_zero] using tail_del (htX n) (j n)
    have h2 := tail_ishift h1 (s n)
    have hgap_eq : ∀ k : ℤ, gap (x' n) k = gap (fun i => delX (X n) (j n) (i + s n)) k := fun k => by
      unfold gap; dsimp only [x']; ring
    exact ⟨h2.1.congr fun k => by rw [hgap_eq], h2.2.congr fun k => by rw [hgap_eq]⟩
  have hcap' : ∀ n k, |u' n k| ≤ Real.sqrt (3 / 8) := fun n k => by
    dsimp [u', delU]; split_ifs with h
    · exact hsqX n (k + s n) (by omega)
    · rw [abs_neg]; exact hsqX n (k + s n + 1) (by omega)
  have hsq_j : ∀ n, 3 / 8 < U n (j n) ^ 2 := fun n => by
    have := pow_lt_pow_left₀ (hgtX n) (Real.sqrt_nonneg (3 / 8)) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by norm_num), sq_abs] at this
  have he_lim : Tendsto e' atTop (nhds sigma) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add sigma)
      (fun n => csInf_le ds_bddBelow ⟨x' n, u' n, hp' n, ht' n⟩)
      (fun n => by
        dsimp only [e']
        have h1 := hEX n; rw [one_div] at h1; linarith [hsq_j n])
  have hw_lim : Tendsto (fun n => U n (j n) ^ 2) atTop (nhds (3 / 8)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (3 / 8))
      (fun n => (hsq_j n).le)
      (fun n => by
        have hlb : sigma ≤ E n - (U n (j n) ^ 2 - 3 / 8) :=
          csInf_le ds_bddBelow ⟨x' n, u' n, hp' n, ht' n⟩
        have h1 : E n ≤ sigma + 1 / ((n : ℝ) + 1) := hEX n
        rw [one_div] at h1; linarith)
  -- Show the merged edge `r n` is `1/100`-bad!
  have hbad_r : ∀ n, isBad (1 / 100) (x' n) (u' n) (r n) := fun n => by
    have hg_eq : gap (x' n) (r n) = gap (X n) (j n - 1) + gap (X n) (j n) := by
      have h1 : gap (x' n) (r n) = gap (delX (X n) (j n)) (j n - 1) := by
        unfold gap; dsimp only [x', r]
        rw [show j n - 1 - s n + 1 + s n = j n by omega, show j n - 1 - s n + s n = j n - 1 by omega]; ring
      rw [h1, gap_delX]
      simp [show ¬(j n - 1 < j n - 1) by omega, show j n - 1 = j n - 1 from rfl]
    have huL_eq : u' n (r n) = U n (j n - 1) := by
      dsimp [u', r, delU]
      rw [show j n - 1 - s n + s n = j n - 1 by omega, if_pos (by omega)]
    have huR_eq : u' n (r n + 1) = -U n (j n + 1) := by
      dsimp [u', r, delU]
      rw [show j n - 1 - s n + 1 + s n = j n by omega, if_neg (by omega)]
    have hgj1 : rr (U n (j n - 1) + U n (j n)) ≤ gap (X n) (j n - 1) := by
      have ha := hard_adj (hpX n).1 (j n - 1)
      rw [show j n - 1 + 1 = j n by omega] at ha
      rw [rr, ← Real.sqrt_sq ((hpX n).1.1 (j n - 1))]; exact Real.sqrt_le_sqrt (by linarith)
    have hgj2 : rr (U n (j n) + U n (j n + 1)) ≤ gap (X n) (j n) := by
      have ha := hard_adj (hpX n).1 (j n)
      rw [rr, ← Real.sqrt_sq ((hpX n).1.1 (j n))]; exact Real.sqrt_le_sqrt (by linarith)
    have hsqrt_lb : 6123 / 10000 ≤ |U n (j n)| := by
      have h1 : (6123 / 10000 : ℝ) ^ 2 ≤ 3 / 8 := by norm_num
      have := Real.le_sqrt (by norm_num) (by norm_num) |>.mpr h1
      linarith [hgtX n]
    have hcap_jn : |U n (j n)| ≤ 614 / 1000 := hcapX n (j n)
    constructor
    · intro hS
      have h1 := hS.2.1
      have h2 := hS.2.2
      rw [huL_eq] at h1; rw [huR_eq, abs_neg] at h2
      have hs1 : |U n (j n - 1) + U n (j n)| ≤ 624 / 1000 := (abs_add_le _ _).trans (by linarith)
      have hs2 : |U n (j n) + U n (j n + 1)| ≤ 624 / 1000 := (abs_add_le _ _).trans (by linarith)
      have hr1 : 78 / 100 ≤ rr (U n (j n - 1) + U n (j n)) := by
        unfold rr; refine Real.le_sqrt_of_sq_le ?_
        nlinarith only [sq_abs (U n (j n - 1) + U n (j n)), abs_nonneg (U n (j n - 1) + U n (j n)), hs1]
      have hr2 : 78 / 100 ≤ rr (U n (j n) + U n (j n + 1)) := by
        unfold rr; refine Real.le_sqrt_of_sq_le ?_
        nlinarith only [sq_abs (U n (j n) + U n (j n + 1)), abs_nonneg (U n (j n) + U n (j n + 1)), hs2]
      have := (abs_lt.mp hS.1).2
      linarith
    · intro hD
      have h1 := (abs_lt.mp hD.2.1).1
      have h2 := (abs_lt.mp hD.2.2.1).1
      rw [huL_eq] at h1; rw [huR_eq, abs_neg] at h2
      have hsgn : u' n (r n) * u' n (r n + 1) > 0 := hD.2.2.2
      rw [huL_eq, huR_eq] at hsgn
      -- So `U(j-1)` and `U(j+1)` have OPPOSITE signs! Thus one of them has opposite sign to `U(j)`!
      have hopp : |U n (j n - 1) + U n (j n)| ≤ 20 / 100 ∨ |U n (j n) + U n (j n + 1)| ≤ 20 / 100 := by
        have hL_bd : 423 / 1000 ≤ |U n (j n - 1)| ∧ |U n (j n - 1)| ≤ 444 / 1000 := by
          have h1u := (abs_lt.mp hD.2.1).2; rw [huL_eq] at h1u
          exact ⟨by linarith [h1, hVal_ge], by linarith [h1u, hVal_le]⟩
        have hR_bd : 423 / 1000 ≤ |U n (j n + 1)| ∧ |U n (j n + 1)| ≤ 444 / 1000 := by
          have h2u := (abs_lt.mp hD.2.2.1).2; rw [huR_eq, abs_neg] at h2u
          exact ⟨by linarith [h2, hVal_ge], by linarith [h2u, hVal_le]⟩
        have hopp' : U n (j n - 1) * U n (j n) ≤ 0 ∨ U n (j n) * U n (j n + 1) ≤ 0 := by
          by_contra hc; push Not at hc
          have hpos_j : 0 < U n (j n) ^ 2 := by nlinarith only [hsq_j n]
          nlinarith only [hc.1, hc.2, hsgn, hpos_j]
        rcases hopp' with h | h
        · left
          rcases le_or_gt 0 (U n (j n)) with hp | hn
          · rw [abs_of_nonneg hp] at hsqrt_lb hcap_jn
            have hL0 : U n (j n - 1) ≤ 0 := by nlinarith only [h, hp, hsqrt_lb]
            rw [abs_of_nonpos hL0] at hL_bd
            rw [abs_le]; constructor <;> linarith
          · rw [abs_of_neg hn] at hsqrt_lb hcap_jn
            have hL0 : 0 ≤ U n (j n - 1) := by nlinarith only [h, hn, hsqrt_lb]
            rw [abs_of_nonneg hL0] at hL_bd
            rw [abs_le]; constructor <;> linarith
        · right
          rcases le_or_gt 0 (U n (j n)) with hp | hn
          · rw [abs_of_nonneg hp] at hsqrt_lb hcap_jn
            have hR0 : U n (j n + 1) ≤ 0 := by nlinarith only [h, hp, hsqrt_lb]
            rw [abs_of_nonpos hR0] at hR_bd
            rw [abs_le]; constructor <;> linarith
          · rw [abs_of_neg hn] at hsqrt_lb hcap_jn
            have hR0 : 0 ≤ U n (j n + 1) := by nlinarith only [h, hn, hsqrt_lb]
            rw [abs_of_nonneg hR0] at hR_bd
            rw [abs_le]; constructor <;> linarith
      have hge97 : 97 / 100 ≤ gap (x' n) (r n) := by
        rw [hg_eq]
        rcases hopp with h | h
        · have hr : 97 / 100 ≤ rr (U n (j n - 1) + U n (j n)) :=
            (Real.le_sqrt (by norm_num) (by
              nlinarith only [sq_abs (U n (j n - 1) + U n (j n)), abs_nonneg (U n (j n - 1) + U n (j n)), h])).mpr
              (by nlinarith only [sq_abs (U n (j n - 1) + U n (j n)), abs_nonneg (U n (j n - 1) + U n (j n)), h])
          linarith [(hpX n).1.1 (j n)]
        · have hr : 97 / 100 ≤ rr (U n (j n) + U n (j n + 1)) :=
            (Real.le_sqrt (by norm_num) (by
              nlinarith only [sq_abs (U n (j n) + U n (j n + 1)), abs_nonneg (U n (j n) + U n (j n + 1)), h])).mpr
              (by nlinarith only [sq_abs (U n (j n) + U n (j n + 1)), abs_nonneg (U n (j n) + U n (j n + 1)), h])
          linarith [(hpX n).1.1 (j n - 1)]
      linarith [(abs_lt.mp hD.1).2]
  have hloc : ∀ n, ∃ t : ℤ, isBad (1 / 100) (x' n) (u' n) t ∧ |t| ≤ (1 : ℤ) := fun n =>
    ⟨r n, hbad_r n, abs_le.mpr ⟨by dsimp [r, s]; omega, by dsimp [r, s]; omega⟩⟩
  obtain ⟨φ, xstar, ustar, hφ, hlim, hp_star, ht_star, _⟩ :=
    ds_subseq_limit x' u' e' hp' ht' hcap' he_lim (fun n => by dsimp [x']; ring) hloc
  -- Pigeonhole on `r (φ n) ∈ {0, 1}`, and extract convergent subsequence for `(ξ_n, w_n)`!
  obtain ⟨r0, _, ψ, hψ, hfreq⟩ : ∃ r0 : ℤ, (r0 = 0 ∨ r0 = 1) ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ n, r (φ (ψ n)) = r0 := by
    by_cases hinf : {n : ℕ | r (φ n) = 0}.Infinite
    · exact ⟨0, Or.inl rfl, Nat.nth (· ∈ {n : ℕ | r (φ n) = 0}),
        Nat.nth_strictMono hinf, fun n => Nat.nth_mem_of_infinite hinf n⟩
    · have hinf1 : {n : ℕ | r (φ n) = 1}.Infinite := by
        refine Set.infinite_of_not_bddAbove fun ⟨N, hN⟩ => hinf ?_
        exact Set.infinite_of_forall_exists_gt fun m => ⟨max (m + 1) (N + 1), by
          have hbd : r (φ (max (m + 1) (N + 1))) = 0 ∨ r (φ (max (m + 1) (N + 1))) = 1 := by dsimp [r, s]; omega
          exact hbd.resolve_right fun h1 => by
            have := hN (show max (m + 1) (N + 1) ∈ {n : ℕ | r (φ n) = 1} from h1); omega, by omega⟩
      exact ⟨1, Or.inr rfl, Nat.nth (· ∈ {n : ℕ | r (φ n) = 1}),
        Nat.nth_strictMono hinf1, fun n => Nat.nth_mem_of_infinite hinf1 n⟩
  have hξ_mem : ∃ M : ℝ, ∀ n, (X (φ (ψ n)) (j (φ (ψ n))) - X (φ (ψ n)) (j (φ (ψ n)) - 1)) ∈ Set.Icc (0 : ℝ) M := by
    have hg_lim : Tendsto (fun n => gap (x' (φ (ψ n))) r0) atTop (nhds (gap xstar r0)) :=
      ((hlim (r0 + 1)).1.comp hψ.tendsto_atTop).sub ((hlim r0).1.comp hψ.tendsto_atTop)
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hg_lim 1 one_pos
    refine ⟨max (gap xstar r0 + 1) (∑ n ∈ Finset.range N0, gap (x' (φ (ψ n))) r0), fun n => ⟨by
      have := (hpX (φ (ψ n))).1.1 (j (φ (ψ n)) - 1); unfold gap at this
      rwa [show j (φ (ψ n)) - 1 + 1 = j (φ (ψ n)) by omega] at this, ?_⟩⟩
    have hle_g : X (φ (ψ n)) (j (φ (ψ n))) - X (φ (ψ n)) (j (φ (ψ n)) - 1) ≤ gap (x' (φ (ψ n))) r0 := by
      have hg_eq : gap (x' (φ (ψ n))) (r (φ (ψ n))) =
          gap (X (φ (ψ n))) (j (φ (ψ n)) - 1) + gap (X (φ (ψ n))) (j (φ (ψ n))) := by
        have h1 : gap (x' (φ (ψ n))) (r (φ (ψ n))) = gap (delX (X (φ (ψ n))) (j (φ (ψ n)))) (j (φ (ψ n)) - 1) := by
          unfold gap; dsimp only [x', r]
          rw [show j (φ (ψ n)) - 1 - s (φ (ψ n)) + 1 + s (φ (ψ n)) = j (φ (ψ n)) by omega,
              show j (φ (ψ n)) - 1 - s (φ (ψ n)) + s (φ (ψ n)) = j (φ (ψ n)) - 1 by omega]; ring
        rw [h1, gap_delX]
        simp [show ¬(j (φ (ψ n)) - 1 < j (φ (ψ n)) - 1) by omega]
      rw [← hfreq n, hg_eq]; unfold gap; rw [show j (φ (ψ n)) - 1 + 1 = j (φ (ψ n)) by omega]
      have hg1 := (hpX (φ (ψ n))).1.1 (j (φ (ψ n))); unfold gap at hg1; linarith
    refine hle_g.trans ?_
    by_cases hN : N0 ≤ n
    · have := hN0 n hN; rw [Real.dist_eq] at this
      exact le_trans (by linarith [(abs_lt.mp this).2]) (le_max_left _ _)
    · exact (Finset.single_le_sum (fun m _ => (hp' (φ (ψ m))).1.1 r0) (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  obtain ⟨Mξ, hMξ⟩ := hξ_mem
  have hcomp_pw : IsCompact (Set.Icc (0 : ℝ) Mξ ×ˢ Set.Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨ξ, w⟩, _, τ, hτ, hξw_lim⟩ := hcomp_pw.tendsto_subseq
    (x := fun n => (X (φ (ψ n)) (j (φ (ψ n))) - X (φ (ψ n)) (j (φ (ψ n)) - 1), U (φ (ψ n)) (j (φ (ψ n)))))
    fun n => ⟨hMξ n, abs_le.mp ((hcapX (φ (ψ n)) (j (φ (ψ n)))).trans (by norm_num : (614 / 1000 : ℝ) ≤ 1))⟩
  have hξ_lim : Tendsto (fun n => X (φ (ψ (τ n))) (j (φ (ψ (τ n)))) - X (φ (ψ (τ n))) (j (φ (ψ (τ n))) - 1)) atTop (nhds ξ) :=
    continuous_fst.continuousAt.tendsto.comp hξw_lim
  have hw_lim' : Tendsto (fun n => U (φ (ψ (τ n))) (j (φ (ψ (τ n))))) atTop (nhds w) :=
    continuous_snd.continuousAt.tendsto.comp hξw_lim
  have hw_sq : w ^ 2 = 3 / 8 :=
    tendsto_nhds_unique (hw_lim'.pow 2) (hw_lim.comp (hφ.comp (hψ.comp hτ)).tendsto_atTop)
  -- Re-insert `(xstar r0 + ξ, w)` between `r0` and `r0 + 1`!
  let xss : ℤ → ℝ := fun k => if k ≤ r0 then xstar k else if k = r0 + 1 then xstar r0 + ξ else xstar (k - 1)
  let uss : ℤ → ℝ := fun k => if k ≤ r0 then ustar k else if k = r0 + 1 then w else -ustar (k - 1)
  have hdelX : delX xss (r0 + 1) = xstar := by
    ext k; unfold delX; dsimp [xss]; split_ifs <;> try omega
    · rfl
    · congr 1; omega
  have hdelU : delU uss (r0 + 1) = ustar := by
    ext k; unfold delU; dsimp [uss]; split_ifs <;> try omega
    · rfl
    · rw [neg_neg]; congr 1; omega
  have hhard_ss : Hard xss uss := by
    let idx : ℕ → ℕ := fun n => φ (ψ (τ n))
    let sh : ℕ → ℤ := fun n => s (idx n)
    let off : ℕ → ℝ := fun n => delX (X (idx n)) (j (idx n)) (sh n)
    let xn : ℕ → ℤ → ℝ := fun n k => X (idx n) (k + sh n) - off n
    let un : ℕ → ℤ → ℝ := fun n k => U (idx n) (k + sh n)
    have hxn_lim : ∀ k : ℤ, Tendsto (fun n => xn n k) atTop (nhds (xss k)) := fun k => by
      dsimp [xss]
      by_cases h1 : k ≤ r0
      · rw [if_pos h1]
        have := (hlim k).1.comp (hψ.comp hτ).tendsto_atTop
        refine this.congr' (Filter.eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
        dsimp [x', xn, off, sh, idx, delX]; rw [if_pos (by have := hfreq (τ n); dsimp [r] at this; omega)]
      · by_cases h2 : k = r0 + 1
        · rw [if_neg h1, if_pos h2]
          have := ((hlim r0).1.comp (hψ.comp hτ).tendsto_atTop).add hξ_lim
          refine this.congr' (Filter.eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
          dsimp [x', xn, off, sh, idx, delX]
          have hrn : j (φ (ψ (τ n))) - 1 - s (φ (ψ (τ n))) = r0 := hfreq (τ n)
          rw [if_pos (by omega), show r0 + s (φ (ψ (τ n))) = j (φ (ψ (τ n))) - 1 by omega,
              show k + s (φ (ψ (τ n))) = j (φ (ψ (τ n))) by omega]; ring
        · rw [if_neg h1, if_neg h2]
          have := (hlim (k - 1)).1.comp (hψ.comp hτ).tendsto_atTop
          refine this.congr' (Filter.eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
          dsimp [x', xn, off, sh, idx, delX]
          have hrn : j (φ (ψ (τ n))) - 1 - s (φ (ψ (τ n))) = r0 := hfreq (τ n)
          rw [if_neg (by omega), show k - 1 + s (φ (ψ (τ n))) + 1 = k + s (φ (ψ (τ n))) by omega]
    have hun_lim : ∀ k : ℤ, Tendsto (fun n => un n k) atTop (nhds (uss k)) := fun k => by
      dsimp [uss]
      by_cases h1 : k ≤ r0
      · rw [if_pos h1]
        refine ((hlim k).2.comp (hψ.comp hτ).tendsto_atTop).congr' (Filter.eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
        dsimp [u', un, sh, idx, delU]; rw [if_pos (by have := hfreq (τ n); dsimp [r] at this; omega)]
      · by_cases h2 : k = r0 + 1
        · rw [if_neg h1, if_pos h2]
          refine hw_lim'.congr' (Filter.eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
          dsimp only [un, sh, idx]
          have hrn : j (φ (ψ (τ n))) - 1 - s (φ (ψ (τ n))) = r0 := hfreq (τ n)
          congr 1; omega
        · rw [if_neg h1, if_neg h2]
          refine ((hlim (k - 1)).2.comp (hψ.comp hτ).tendsto_atTop).neg.congr' (Filter.eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
          dsimp [u', un, sh, idx, delU]
          have hrn : j (φ (ψ (τ n))) - 1 - s (φ (ψ (τ n))) = r0 := hfreq (τ n)
          rw [if_neg (by omega), neg_neg, show k - 1 + s (φ (ψ (τ n))) + 1 = k + s (φ (ψ (τ n))) by omega]
    refine ⟨fun k => ge_of_tendsto ((hxn_lim (k + 1)).sub (hxn_lim k)) (Filter.eventually_atTop.mpr ⟨0, fun n _ => by
      have := (hpX (idx n)).1.1 (k + sh n); unfold gap at this; dsimp [xn]; rw [show k + 1 + sh n = k + sh n + 1 by omega]; linarith⟩),
      ⟨1, fun k => by
        dsimp [uss]; split_ifs
        · exact le_of_tendsto ((hlim k).2.abs) (Filter.eventually_atTop.mpr ⟨0, fun n _ => (hcap' _ _).trans (Real.sqrt_le_one.mpr (by norm_num))⟩)
        · rw [show |w| = Real.sqrt (3 / 8) by rw [← Real.sqrt_sq_eq_abs, hw_sq]]; exact Real.sqrt_le_one.mpr (by norm_num)
        · rw [abs_neg]; exact le_of_tendsto ((hlim (k - 1)).2.abs) (Filter.eventually_atTop.mpr ⟨0, fun n _ => (hcap' _ _).trans (Real.sqrt_le_one.mpr (by norm_num))⟩)⟩,
      fun a b hab => ge_of_tendsto
        ((((hxn_lim a).sub (hxn_lim b)).pow 2).add
          ((((hun_lim a).const_mul ((-1 : ℝ) ^ a)).sub ((hun_lim b).const_mul ((-1 : ℝ) ^ b))).pow 2))
        (Filter.eventually_atTop.mpr ⟨0, fun n _ => by
          have hs := (hpX (idx n)).1.2.2 (a + sh n) (b + sh n) (by omega)
          have hpar : (-1 : ℝ) ^ (sh n) = 1 := by dsimp [sh, s]; rw [zpow_mul]; norm_num
          have hpa : (-1 : ℝ) ^ (a + sh n) = (-1 : ℝ) ^ a := by rw [zpow_add₀ (by norm_num), hpar, mul_one]
          have hpb : (-1 : ℝ) ^ (b + sh n) = (-1 : ℝ) ^ b := by rw [zpow_add₀ (by norm_num), hpar, mul_one]
          rw [hpa, hpb] at hs
          dsimp [xn, un]; linarith⟩)⟩
  have hprice_ss : Price xss uss sigma := by
    refine ⟨hhard_ss, ?_⟩
    have hf : Tendsto (fun p : ℕ × ℕ => (p.1, p.2 - 1)) atTop atTop := by
      rw [tendsto_atTop]; rintro ⟨a, b⟩
      exact Filter.eventually_atTop.mpr ⟨(a, b + 1), fun p hp => ⟨hp.1, by have := hp.2; omega⟩⟩
    refine (hp_star.2.comp hf).congr' ?_
    filter_upwards [eventually_ge_atTop (r0.natAbs + 3, r0.natAbs + 3)] with p hp
    have heq := edgeR_del_sum (x := xss) (u := uss) (r0 + 1) (a := -(p.1 : ℤ)) (b := (p.2 : ℤ))
      (by have := hp.1; omega) (by have := hp.2; omega)
    rw [hdelX, hdelU, show uss (r0 + 1) = w by dsimp [uss]; simp, hw_sq] at heq
    have hsub : ((p.2 - 1 : ℕ) : ℤ) = (p.2 : ℤ) - 1 := by have := hp.2; omega
    dsimp only [Function.comp_def]; rw [hsub]; linarith
  have ht_ss : Tail xss uss (1 / 2) hVal 1 0 := by
    constructor
    · rw [← summable_nat_add_iff (r0.natAbs + 3)]
      refine ((summable_nat_add_iff (r0.natAbs + 3)).mpr ht_star.1).congr fun n => ?_
      have h1 : -((n + (r0.natAbs + 3) : ℕ) : ℤ) - 1 ≤ r0 := by omega
      have h2 : -((n + (r0.natAbs + 3) : ℕ) : ℤ) - 1 + 1 ≤ r0 := by omega
      unfold gap; dsimp only [xss, uss]; rw [if_pos h1, if_pos h2, if_pos h1]
    · rw [← summable_nat_add_iff (r0.natAbs + 3)]
      let f : ℕ → ℕ := fun n => n + (r0.natAbs + 2)
      have hf : Function.Injective f := fun i j h => by dsimp [f] at h; omega
      refine (ht_star.2.comp_injective hf).congr fun n => ?_
      dsimp only [Function.comp_def, f]
      have h1 : ¬(((n + (r0.natAbs + 3) : ℕ) : ℤ) ≤ r0) := by omega
      have h2 : ¬(((n + (r0.natAbs + 3) : ℕ) : ℤ) = r0 + 1) := by omega
      have h3 : ¬(((n + (r0.natAbs + 3) : ℕ) : ℤ) + 1 ≤ r0) := by omega
      have h4 : ¬(((n + (r0.natAbs + 3) : ℕ) : ℤ) + 1 = r0 + 1) := by omega
      unfold gap; dsimp only [xss, uss]; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h1, if_neg h2]
      have he : ((n + (r0.natAbs + 3) : ℕ) : ℤ) - 1 = ((n + (r0.natAbs + 2) : ℕ) : ℤ) := by omega
      have he1 : ((n + (r0.natAbs + 3) : ℕ) : ℤ) + 1 - 1 = ((n + (r0.natAbs + 2) : ℕ) : ℤ) + 1 := by omega
      rw [he, he1]; ring
  have hneg := opt_u_pos hprice_ss ht_ss (r0 + 2)
  have hval : uss (r0 + 2) = -ustar (r0 + 1) := by
    dsimp [uss]; simp only [show ¬(r0 + 2 ≤ r0) by omega, show ¬(r0 + 2 = r0 + 1) by omega, ↓reduceIte]
    congr 2; omega
  rw [hval] at hneg
  linarith [opt_u_pos hp_star ht_star (r0 + 1)]

/-! ### `run_lemma` for near-optimal odd chains -/

lemma run_lemma :
    ∃ a : ℝ, 0 < a ∧ ∀ D : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ (x u : ℤ → ℝ) (e : ℝ), Odd x u e → cap u → e ≤ 2 * sigma + ε →
        ∃ (i : ℤ) (m : ℕ), D < m ∧ run u i m ∧ a ≤ u i ∧ u (i + (m : ℤ)) ≤ -a := by
  obtain ⟨K, α, ε₀, hα, hε₀, hu15⟩ := u15_exit_marker
  obtain ⟨ε_cap, hε_cap, hsq_cap⟩ := ds_cap_implies_sqrt_cap
  refine ⟨α, hα, fun D => ?_⟩
  -- Choose `ε ≤ min ε₀ (min ε_cap (1/1000))` so any DS chain with `e ≤ sigma + ε`, `|u| ≤ √(3/8)`,
  -- `isBad (1/100) j`, and `u (p + 1) = 0` must have `j + K + D < p`.
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ε ≤ min ε₀ (min ε_cap (1 / 1000)) ∧
      ∀ (x u : ℤ → ℝ) (e : ℝ) (j p : ℤ), Price x u e → Tail x u (1 / 2) hVal 1 0 →
        (∀ k, |u k| ≤ Real.sqrt (3 / 8)) → e ≤ sigma + ε →
        isBad (1 / 100) x u j → j ≤ p → u (p + 1) = 0 → j + (K : ℤ) + (D : ℤ) < p := by
    by_contra hno; push Not at hno
    set B0 := min ε₀ (min ε_cap (1 / 1000))
    have hB0 : 0 < B0 := lt_min hε₀ (lt_min hε_cap (by norm_num))
    have hseq : ∀ n : ℕ, ∃ x u e j p, Price x u e ∧ Tail x u (1 / 2) hVal 1 0 ∧
        (∀ k, |u k| ≤ Real.sqrt (3 / 8)) ∧ e ≤ sigma + min B0 (1 / ((n : ℝ) + 1)) ∧
        isBad (1 / 100) x u j ∧ j ≤ p ∧ u (p + 1) = 0 ∧ p ≤ j + (K : ℤ) + (D : ℤ) := fun n =>
      hno (min B0 (1 / ((n : ℝ) + 1))) (lt_min hB0 (by positivity)) (min_le_left _ _)
    choose x0 u0 e0 j0 p0 hp0 ht0 hcap0 he0 hj0 hjp hzero hple using hseq
    let s : ℕ → ℤ := fun n => 2 * (j0 n / 2)
    let r : ℕ → ℤ := fun n => j0 n - s n
    let d : ℕ → ℤ := fun n => (p0 n + 1) - j0 n
    let x : ℕ → ℤ → ℝ := fun n k => x0 n (k + s n) - x0 n (s n)
    let u : ℕ → ℤ → ℝ := fun n k => u0 n (k + s n)
    have hhp : ∀ n, Price (x n) (u n) (e0 n) := fun n => by
      simpa only [← sub_eq_add_neg] using price_hshift (price_ishift (hp0 n) (s n)) (-x0 n (s n))
    have hht : ∀ n, Tail (x n) (u n) (1 / 2) hVal 1 0 := fun n => by
      have h1 := tail_ishift (ht0 n) (s n)
      have hgap_eq : ∀ k : ℤ, gap (x n) k = gap (fun i => x0 n (i + s n)) k := fun k => by
        unfold gap; dsimp only [x]; ring
      exact ⟨h1.1.congr fun k => by rw [hgap_eq], h1.2.congr fun k => by rw [hgap_eq]⟩
    have he_lim : Tendsto e0 atTop (nhds sigma) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add sigma)
        (fun n => csInf_le ds_bddBelow ⟨x0 n, u0 n, hp0 n, ht0 n⟩)
        (fun n => (he0 n).trans (by
          have := min_le_right B0 (1 / ((n : ℝ) + 1)); rw [one_div] at this ⊢; linarith))
    have hloc : ∀ n, ∃ t : ℤ, isBad (1 / 100) (x n) (u n) t ∧ |t| ≤ (1 : ℤ) := fun n => by
      refine ⟨r n, ?_, abs_le.mpr ⟨by dsimp [r, s]; omega, by dsimp [r, s]; omega⟩⟩
      have hg_eq : gap (x n) (r n) = gap (x0 n) (j0 n) := by
        unfold gap; dsimp [x, r]; rw [show j0 n - s n + 1 + s n = j0 n + 1 by omega, show j0 n - s n + s n = j0 n by omega]; ring
      unfold isBad isGoodS isGoodD at hj0 ⊢
      rw [hg_eq, show u n (r n) = u0 n (j0 n) by dsimp [u, r]; congr 1; omega,
          show u n (r n + 1) = u0 n (j0 n + 1) by dsimp [u, r]; congr 1; omega]
      exact hj0 n
    obtain ⟨φ, xstar, ustar, hφ, hlim, hp_star, ht_star, _⟩ :=
      ds_subseq_limit x u e0 hhp hht (fun n k => hcap0 n (k + s n)) he_lim (fun n => by dsimp [x]; ring) hloc
    let q : ℕ → ℤ := fun n => p0 (φ n) + 1 - s (φ n)
    have hq_mem : ∀ n, q n ∈ Finset.Ico (0 : ℤ) ((K : ℤ) + (D : ℤ) + 3) := fun n => by
      refine Finset.mem_Ico.mpr ⟨by have := hjp (φ n); dsimp [q, s]; omega, by have := hple (φ n); dsimp [q, s]; omega⟩
    obtain ⟨⟨q0, _⟩, hfreq⟩ := Finite.exists_infinite_fiber
      (fun n : ℕ => (⟨q n, hq_mem n⟩ : Finset.Ico (0 : ℤ) ((K : ℤ) + (D : ℤ) + 3)))
    have hinf_q : {n : ℕ | q n = q0}.Infinite := by
      have hsub : (fun n : ℕ => (⟨q n, hq_mem n⟩ : Finset.Ico (0 : ℤ) ((K : ℤ) + (D : ℤ) + 3))) ⁻¹' {⟨q0, ‹_›⟩} ⊆
          {n : ℕ | q n = q0} := fun n hn => by simpa [Subtype.ext_iff] using hn
      exact Set.Infinite.mono hsub (Set.infinite_coe_iff.mp hfreq)
    let ψ : ℕ → ℕ := Nat.nth (· ∈ {n : ℕ | q n = q0})
    have hψ : StrictMono ψ := Nat.nth_strictMono hinf_q
    have hmem : ∀ n, q (ψ n) = q0 := fun n => Nat.nth_mem_of_infinite hinf_q n
    have hu_eq0 : ustar q0 = 0 := by
      have h0 : Tendsto (fun n => u (φ (ψ n)) q0) atTop (nhds (ustar q0)) :=
        (hlim q0).2.comp hψ.tendsto_atTop
      have hconst : ∀ n, u (φ (ψ n)) q0 = 0 := fun n => by
        dsimp [u]; have hqn : q (ψ n) = q0 := hmem n
        rw [← hqn]; dsimp [q]; rw [show p0 (φ (ψ n)) + 1 - s (φ (ψ n)) + s (φ (ψ n)) = p0 (φ (ψ n)) + 1 by omega]
        exact hzero (φ (ψ n))
      simp_rw [hconst] at h0
      exact tendsto_nhds_unique h0 tendsto_const_nhds
    linarith [opt_u_pos hp_star ht_star q0]
  obtain ⟨ε, hε, hε_le, hgap_big⟩ := hex_eps
  have hε0' : ε ≤ ε₀ := hε_le.trans (min_le_left _ _)
  have hε_cap' : ε ≤ ε_cap := hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_tau : ε ≤ 1 / 1000 := hε_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε, hε, fun x u e ho hcap he => ?_⟩
  have h68 : ∀ k, |u k| ≤ 68 / 100 := fun k => (hcap k).trans (by norm_num)
  -- Find a sign-change edge `p` with `u p * u (p + 1) ≤ 0`.
  have hex_p : ∃ p : ℤ, u p * u (p + 1) ≤ 0 := by
    obtain ⟨_, huL⟩ := tail_left_tendsto ho.2
    obtain ⟨_, huR⟩ := tail_right_tendsto ho.2
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp huL (hVal / 2) (by linarith [hVal_pos])
    obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp huR (hVal / 2) (by linarith [hVal_pos])
    have hpos_L : 0 < u (-(N1 : ℤ) - 1) := by
      have := hN1 N1 le_rfl; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1, hVal_pos]
    have hneg_R : u (N2 : ℤ) < 0 := by
      have := hN2 N2 le_rfl; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2, hVal_pos]
    by_contra hall; push Not at hall
    have hind : ∀ n : ℕ, 0 < u (-(N1 : ℤ) - 1 + (n : ℤ)) := fun n => by
      induction n with
      | zero => simpa using hpos_L
      | succ n ih =>
        have hm := hall (-(N1 : ℤ) - 1 + (n : ℤ))
        have heq : -(N1 : ℤ) - 1 + ((n + 1 : ℕ) : ℤ) = (-(N1 : ℤ) - 1 + (n : ℤ)) + 1 := by omega
        rw [heq]; nlinarith only [hm, ih]
    have := hind (N1 + N2 + 1)
    rw [show -(N1 : ℤ) - 1 + ((N1 + N2 + 1 : ℕ) : ℤ) = (N2 : ℤ) by omega] at this
    linarith
  obtain ⟨p, hp_sgn⟩ := hex_p
  -- Cut both halves at `p` and `p + 1` using `q3_left_margin` + `cut_single_lb` + `rr_cut_ineq`.
  have hmargL := q3_left_margin ho.1 ho.2 (abs_of_pos hVal_pos)
    (Or.inr ⟨rfl, by rw [abs_neg, abs_of_pos hVal_pos]⟩) (by simpa using h68) (by simp; linarith) p (Or.inr hp_sgn)
  obtain ⟨eL, heL, hpL, hL_lb⟩ := cut_single_lb ho.1 ho.2 (abs_of_pos hVal_pos)
    (Or.inr ⟨rfl, by rw [abs_neg, abs_of_pos hVal_pos]⟩) h68 p hmargL
  let xr : ℤ → ℝ := fun k => -x (-k)
  let ur : ℤ → ℝ := fun k => -u (-k)
  have hpr : Price xr ur e := price_neg_u (by simpa only [zero_sub] using price_rev ho.1 0)
  have htr : Tail xr ur (1 / 2) hVal (1 / 2) (-hVal) := by
    have h1 := tail_neg_u (by simpa only [zero_sub] using tail_rev ho.2 0)
    simpa only [neg_neg] using h1
  have hr_sgn : ur (-(p + 1)) * ur (-(p + 1) + 1) ≤ 0 := by
    dsimp [ur]; rw [show -(-(p + 1)) = p + 1 by omega, show -(-(p + 1) + 1) = p by omega]; linarith
  have hmargR := q3_left_margin hpr htr (abs_of_pos hVal_pos)
    (Or.inr ⟨rfl, by rw [abs_neg, abs_of_pos hVal_pos]⟩)
    (by intro k; dsimp [ur]; rw [abs_neg]; simpa using h68 (-k)) (by simp; linarith) (-(p + 1)) (Or.inr hr_sgn)
  obtain ⟨eR_rev, heR_rev, hpR, hR_lb⟩ := cut_single_lb hpr htr (abs_of_pos hVal_pos)
    (Or.inr ⟨rfl, by rw [abs_neg, abs_of_pos hVal_pos]⟩)
    (by intro k; dsimp [ur]; rw [abs_neg]; exact h68 (-k)) (-(p + 1)) hmargR
  set eL' := eL + (3 : ℝ) / 8 * (rr (u p) - 1) + u p ^ 2 / 2
  set eR' := eR_rev + (3 : ℝ) / 8 * (rr (ur (-(p + 1))) - 1) + ur (-(p + 1)) ^ 2 / 2
  have hcut_sum : eL' + eR' ≤ e := by
    obtain ⟨eLp, eRp, heLp, heRp, hsum_p⟩ := exists_left_right_price ho.1 p
    have heL_eq : eLp = eL := tendsto_nhds_unique heLp heL
    have heR_eq : eR_rev = eRp - edgeR x u p := by
      have hbij : ∀ N : ℕ, ∑ t ∈ Finset.Ico (-(N : ℤ)) (-(p + 1)), edgeR xr ur t =
          ∑ t ∈ Finset.Ico (p + 1) (N : ℤ), edgeR x u t := fun N =>
        Finset.sum_bij (fun t _ => -t - 1)
          (fun t ht => Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at ht; omega))
          (fun _ _ _ _ h => by omega)
          (fun s hs => ⟨-s - 1, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hs; omega), by omega⟩)
          (fun t _ => by
            unfold edgeR gap; dsimp [xr, ur]
            rw [show -(t + 1) = -t - 1 by omega, show -t - 1 + 1 = -t by omega]; ring)
      have hlim2 : Tendsto (fun N : ℕ => ∑ t ∈ Finset.Ico (p + 1) (N : ℤ), edgeR x u t) atTop (nhds (eRp - edgeR x u p)) := by
        refine (heRp.sub_const (edgeR x u p)).congr' ?_
        filter_upwards [eventually_ge_atTop (p.natAbs + 2)] with N hN
        have hs := sum_Ico_int_consecutive (f := edgeR x u) (a := p) (b := p + 1) (c := (N : ℤ)) (by omega) (by omega)
        rw [show p + 1 = p + 1 from rfl, sum_Ico_int_succ_top le_rfl] at hs
        simp only [Finset.Ico_self, Finset.sum_empty, zero_add] at hs; linarith
      simp_rw [hbij] at heR_rev
      exact tendsto_nhds_unique heR_rev hlim2
    have hgap_ge : rr (|u p| - |u (p + 1)|) ≤ gap x p := by
      have ha := hard_adj ho.1.1 p
      have heu : (|u p| - |u (p + 1)|) ^ 2 = (u p + u (p + 1)) ^ 2 := by
        rcases le_or_gt (u p) 0 with hn | hp'
        · rcases eq_or_lt_of_le hn with hz | hlt
          · rw [hz] at hp_sgn ⊢; simp
          · have h1 : 0 ≤ u (p + 1) := by nlinarith only [hp_sgn, hlt]
            rw [abs_of_neg hlt, abs_of_nonneg h1]; ring
        · have h1 : u (p + 1) ≤ 0 := by nlinarith only [hp_sgn, hp']
          rw [abs_of_pos hp', abs_of_nonpos h1]; ring
      rw [rr, heu, ← Real.sqrt_sq (ho.1.1.1 p)]; exact Real.sqrt_le_sqrt (by linarith)
    have hrr := rr_cut_ineq (abs_nonneg (u p)) (abs_nonneg (u (p + 1))) (h68 p) (h68 (p + 1))
    have hrr_eq : rr (|u p|) = rr (u p) ∧ rr (|u (p + 1)|) = rr (ur (-(p + 1))) := by
      refine ⟨by unfold rr; simp [sq_abs], ?_⟩
      dsimp only [ur]; rw [show -(-(p + 1)) = p + 1 by omega]; unfold rr; simp [sq_abs]
    have hu_eq : ur (-(p + 1)) = -u (p + 1) := by dsimp [ur]; rw [show -(-(p + 1)) = p + 1 by omega]
    have hprod_nn : 0 ≤ |u p| * |u (p + 1)| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hsq_eq : ur (-(p + 1)) ^ 2 = u (p + 1) ^ 2 := by rw [hu_eq]; ring
    unfold edgeR at heR_eq
    dsimp only [eL', eR']
    rw [hrr_eq.1, hrr_eq.2] at hrr
    linarith [hrr, hgap_ge, hprod_nn, hsq_eq, heR_eq, heL_eq, hsum_p]
  have heL_le : eL' ≤ sigma + ε := by linarith [hR_lb, sq_nonneg (ur (-(p + 1)))]
  have heR_le : eR' ≤ sigma + ε := by linarith [hL_lb, sq_nonneg (u p)]
  set xL := patchRX x p (rr (u p))
  set uL := patchRU u p
  set xR := patchRX xr (-(p + 1)) (rr (ur (-(p + 1))))
  set uR := patchRU ur (-(p + 1))
  have htL : Tail xL uL (1 / 2) hVal 1 0 := tail_patchRX ho.2 p (rr (u p))
  have htR : Tail xR uR (1 / 2) hVal 1 0 := tail_patchRX htr (-(p + 1)) (rr (ur (-(p + 1))))
  have hcapL : cap uL := fun k => by unfold uL patchRU; split_ifs; exact hcap k; norm_num
  have hcapR : cap uR := fun k => by unfold uR patchRU; split_ifs; dsimp [ur]; rw [abs_neg]; exact hcap _; norm_num
  have hsqL := hsq_cap xL uL eL' hpL htL hcapL (by linarith)
  have hsqR := hsq_cap xR uR eR' hpR htR hcapR (by linarith)
  -- Find `1/100`-bad edges `jL` in `(xL, uL)` and `jR` in `(xR, uR)`!
  have hex_badL : ∃ jL : ℤ, isBad (1 / 100) xL uL jL ∧ jL ≤ p := by
    by_contra hno; push Not at hno
    -- If every `j ≤ p` is `1/100`-good, and `uL (p + 1) = 0`, then `j = p` is `S`-good (Wait: or `jL` exists from `exists_bad_edge_of_diff_tails`!).
    obtain ⟨jL, _, _, h3, h4⟩ := exists_bad_edge_of_diff_tails htL
      (Or.inl ⟨rfl, abs_of_pos hVal_pos⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num : (1 / 100 : ℝ) < 1 / 10)
    have hjb : isBad (1 / 100) xL uL jL :=
      ⟨fun hS => by rcases h3 with h | h | h; linarith [hS.1]; linarith [hS.2.1]; linarith [hS.2.2],
       fun hD => by rcases h4 with h | h | h | h; linarith [hD.1]; linarith [hD.2.1]; linarith [hD.2.2.1]; linarith [hD.2.2.2]⟩
    have hjp : jL ≤ p := by
      by_contra hgt; push Not at hgt
      have hgk : gap xL jL = 1 := by
        unfold xL; rw [gap_patchRX, if_neg (by omega), if_neg (by omega)]
      have huk : uL jL = 0 := by unfold uL patchRU; simp [show ¬(jL ≤ p) by omega]
      have huk1 : uL (jL + 1) = 0 := by unfold uL patchRU; simp [show ¬(jL + 1 ≤ p) by omega]
      exact hjb.1 ⟨by rw [hgk]; norm_num, by rw [huk]; norm_num, by rw [huk1]; norm_num⟩
    exact (hno jL hjb).not_ge hjp
  have hex_badR : ∃ jR : ℤ, isBad (1 / 100) xR uR jR ∧ jR ≤ -(p + 1) := by
    by_contra hno; push Not at hno
    obtain ⟨jR, _, _, h3, h4⟩ := exists_bad_edge_of_diff_tails htR
      (Or.inl ⟨rfl, abs_of_pos hVal_pos⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num : (1 / 100 : ℝ) < 1 / 10)
    have hjb : isBad (1 / 100) xR uR jR :=
      ⟨fun hS => by rcases h3 with h | h | h; linarith [hS.1]; linarith [hS.2.1]; linarith [hS.2.2],
       fun hD => by rcases h4 with h | h | h | h; linarith [hD.1]; linarith [hD.2.1]; linarith [hD.2.2.1]; linarith [hD.2.2.2]⟩
    have hjp : jR ≤ -(p + 1) := by
      by_contra hgt; push Not at hgt
      have hgk : gap xR jR = 1 := by
        unfold xR; rw [gap_patchRX, if_neg (by omega), if_neg (by omega)]
      have huk : uR jR = 0 := by unfold uR patchRU; rw [if_neg (by omega)]
      have huk1 : uR (jR + 1) = 0 := by unfold uR patchRU; rw [if_neg (by omega)]
      exact hjb.1 ⟨by rw [hgk]; norm_num, by rw [huk]; norm_num, by rw [huk1]; norm_num⟩
    exact (hno jR hjb).not_ge hjp
  obtain ⟨jL, hjL, hjLp⟩ := hex_badL
  obtain ⟨jR, hjR, hjRp⟩ := hex_badR
  have hbigL := hgap_big xL uL eL' jL p hpL htL hsqL heL_le hjL hjLp (by unfold uL patchRU; simp [show ¬(p + 1 ≤ p) by omega])
  have hbigR := hgap_big xR uR eR' jR (-(p + 1)) hpR htR hsqR heR_le hjR hjRp
    (by unfold uR patchRU; simp [show ¬(-(p + 1) + 1 ≤ -(p + 1)) by omega])
  have hu15L := hu15 xL uL eL' hpL htL hsqL (by linarith) jL hjL
  have hu15R := hu15 xR uR eR' hpR htR hsqR (by linarith) jR hjR
  set i := jL + (K : ℤ)
  set j := -(jR + (K : ℤ))
  have hij : i < p ∧ p + 1 < j := ⟨by omega, by omega⟩
  set m : ℕ := (j - i).toNat
  refine ⟨i, m, by omega, ?_, ?_, ?_⟩
  · intro k hk
    have hidx : i ≤ i + (k : ℤ) ∧ i + (k : ℤ) ≤ j := ⟨by omega, by omega⟩
    by_cases hle : i + (k : ℤ) ≤ p
    · have h1 := (hu15L.1 (i + (k : ℤ)) (by omega)).1
      simpa [uL, patchRU, hle] using h1
    · have h1 := (hu15R.1 (-(i + (k : ℤ))) (by omega)).1
      have hle' : -(i + (k : ℤ)) ≤ -(p + 1) := by omega
      have : uR (-(i + (k : ℤ))) = -u (i + (k : ℤ)) := by
        unfold uR patchRU; rw [if_pos hle']; dsimp [ur]; rw [neg_neg]
      rwa [this, abs_neg] at h1
  · have := hu15L.2
    have hi_le : i ≤ p := by omega
    simpa [uL, patchRU, hi_le] using this
  · have := hu15R.2
    have hjm : i + (m : ℤ) = j := by omega
    rw [hjm]
    have hj_le : jR + (K : ℤ) ≤ -(p + 1) := by omega
    have heq : uR (jR + (K : ℤ)) = -u j := by
      unfold uR patchRU; rw [if_pos hj_le]
    linarith

/-! ### `(U2)`: Asymptotics for optimal `DS` chains with `∀ i : ℕ, |u i| ≤ δ₀` -/

lemma opt_asymp :
    ∃ C : ℝ, 0 < C ∧ C ≤ 10 ^ 7 ∧ ∀ x u : ℤ → ℝ,
      Price x u sigma → Tail x u (1 / 2) hVal 1 0 → cap u → (∀ i : ℕ, |u (i : ℤ)| ≤ δ₀) →
        0 < u 0 ∧ ∀ i : ℕ,
          |u (i : ℤ) - ampA (u 0) * qPow i| ≤ C * (u 0) ^ 3 * qPow i ^ 3 ∧
          |gap x (i : ℤ) - 1 + (8 : ℝ) / 9 * (ampA (u 0) * qPow i) ^ 2| ≤ C * (u 0) ^ 4 * qPow i ^ 4 := by
  refine ⟨10000, by norm_num, by norm_num, fun x u hp ht hcap hδ => ?_⟩
  have hpos0 := opt_u_pos hp ht 0
  refine ⟨hpos0, ?_⟩
  have h0_d0 : |u 0| ≤ δ₀ := by simpa using hδ 0
  have h0_d1 : |u 0| ≤ δ₁ := h0_d0.trans δ₀_lt_δ₁.le
  obtain ⟨eL, eR, heL, heR, hsum⟩ := exists_left_right_price hp 0
  have hds_lb := (wing_attach_ds_lb hp.1 hcap (abs_of_pos hVal_pos) heL ht.1 h0_d0).1
  let w : ℕ → ℝ := fun k => u (k : ℤ)
  have hw_adm : w ∈ halfAdm δ₁ (u 0) :=
    ⟨rfl, fun k => (hδ k).trans δ₀_lt_δ₁.le,
     Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
       (fun k => by simp only [sub_zero]; linarith [sq_nonneg (gap x (k : ℤ) - 1)]) ht.2⟩
  have hgap_rr : ∀ k : ℕ, rr (w k + w (k + 1)) ≤ gap x (k : ℤ) := fun k => by
    have ha := hard_adj hp.1 (k : ℤ)
    rw [rr, ← Real.sqrt_sq (hp.1.1 (k : ℤ))]; dsimp [w]
    push_cast
    exact Real.sqrt_le_sqrt (by linarith)
  have hE_le : halfE w ≤ eR := by
    refine (halfE_summable hw_adm.2.1 hw_adm.2.2).tsum_le_of_sum_range_le fun N => ?_
    refine ge_of_tendsto heR (Filter.eventually_atTop.mpr ⟨N, fun q hNq => ?_⟩)
    have hrew : ∑ k ∈ Finset.Ico (0 : ℤ) (q : ℤ), edgeR x u k = ∑ k ∈ Finset.range q, edgeR x u (k : ℤ) :=
      (Finset.sum_bij (fun (k : ℕ) _ => (k : ℤ))
        (fun k hk => Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
        (fun _ _ _ _ h => by omega)
        (fun i hi => ⟨i.toNat, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hi; omega), by rw [Finset.mem_Ico] at hi; omega⟩)
        (fun _ _ => rfl)).symm
    rw [hrew]
    calc ∑ k ∈ Finset.range N, edgeL (w k) (w (k + 1))
        ≤ ∑ k ∈ Finset.range q, edgeL (w k) (w (k + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNq) fun k _ _ =>
            le_trans (by positivity) (edgeL_bounds (hw_adm.2.1 k) (hw_adm.2.1 (k + 1))).1
      _ ≤ ∑ k ∈ Finset.range q, edgeR x u (k : ℤ) :=
          Finset.sum_le_sum fun k _ => by
            unfold edgeL edgeR; have := hgap_rr k; dsimp only [w] at this ⊢
            push_cast at this ⊢; linarith
  set s := halfMin (u 0)
  have hs := halfMin_spec h0_d1
  have hE_eq : halfE w = halfH (u 0) := le_antisymm (by linarith) (hs.2 w hw_adm)
  have heR_eq : eR = halfE w := by linarith
  -- Strong convexity forces `w k = s k` for all `k : ℕ`!
  have hw_eq : ∀ k : ℕ, w k = s k := by
    have hbd_d : ∀ i : ℕ, |dL1 (s i) (s (i + 1))| ≤ 2 * (|s i| + |s (i + 1)|) ∧
        |dL2 (s i) (s (i + 1))| ≤ 2 * (|s i| + |s (i + 1)|) := fun i => by
      have hsum_le : |s i + s (i + 1)| ≤ 1 / 8 :=
        (abs_add_le _ _).trans (by
          have h1 := hs.1.2.1 i; have h2 := hs.1.2.1 (i + 1)
          have hd1 : δ₁ = 1 / 16 := rfl; linarith)
      have hg := (gFun_diff_bounds hsum_le (by simp : |(0 : ℝ)| ≤ 1 / 8)).1
      rw [show gFun 0 = 0 by simp [gFun, rr_zero], sub_zero, sub_zero] at hg
      have hgl : |gFun (s i + s (i + 1))| ≤ 2 * (|s i| + |s (i + 1)|) :=
        hg.trans (by linarith [abs_add_le (s i) (s (i + 1)), abs_nonneg (s i), abs_nonneg (s (i + 1))])
      exact ⟨by unfold dL1; have := abs_sub (s i) ((3 / 8) * gFun (s i + s (i + 1)))
                rw [abs_mul, show |(3 / 8 : ℝ)| = 3 / 8 by norm_num] at this
                linarith [hgl, abs_nonneg (s i), abs_nonneg (s (i + 1))],
             by unfold dL2; have := abs_sub (s (i + 1)) ((3 / 8) * gFun (s i + s (i + 1)))
                rw [abs_mul, show |(3 / 8 : ℝ)| = 3 / 8 by norm_num] at this
                linarith [hgl, abs_nonneg (s i), abs_nonneg (s (i + 1))]⟩
    have hsu1 : Summable (fun i => dL1 (s i) (s (i + 1)) * (w i - s i)) :=
      Summable.of_norm_bounded (g := fun i => 4 * (s i ^ 2 + s (i + 1) ^ 2 + (w i ^ 2 + s i ^ 2)))
        (((hs.1.2.2.add ((summable_nat_add_iff 1).mpr hs.1.2.2)).add (hw_adm.2.2.add hs.1.2.2)).mul_left 4)
        fun i => by
          rw [Real.norm_eq_abs, abs_mul]
          have hm := mul_le_mul (hbd_d i).1 (abs_sub (w i) (s i)) (abs_nonneg _) (by positivity)
          nlinarith only [hm,
            sq_nonneg (|s i| - |w i|), sq_nonneg (|s (i + 1)| - |w i|),
            sq_nonneg (|s i| - |s (i + 1)|), sq_abs (s i), sq_abs (s (i + 1)), sq_abs (w i),
            abs_nonneg (s i), abs_nonneg (s (i + 1)), abs_nonneg (w i)]
    have hsu2 : Summable (fun i => dL2 (s i) (s (i + 1)) * (w (i + 1) - s (i + 1))) :=
      Summable.of_norm_bounded (g := fun i => 4 * (s i ^ 2 + s (i + 1) ^ 2 + (w (i + 1) ^ 2 + s (i + 1) ^ 2)))
        (((hs.1.2.2.add ((summable_nat_add_iff 1).mpr hs.1.2.2)).add
          (((summable_nat_add_iff 1).mpr hw_adm.2.2).add ((summable_nat_add_iff 1).mpr hs.1.2.2))).mul_left 4)
        fun i => by
          rw [Real.norm_eq_abs, abs_mul]
          have hm := mul_le_mul (hbd_d i).2 (abs_sub (w (i + 1)) (s (i + 1))) (abs_nonneg _) (by positivity)
          nlinarith only [hm,
            sq_nonneg (|s i| - |w (i + 1)|), sq_nonneg (|s (i + 1)| - |w (i + 1)|),
            sq_nonneg (|s i| - |s (i + 1)|), sq_abs (s i), sq_abs (s (i + 1)), sq_abs (w (i + 1)),
            abs_nonneg (s i), abs_nonneg (s (i + 1)), abs_nonneg (w (i + 1))]
    have hlin0 : ∑' i : ℕ, (dL1 (s i) (s (i + 1)) * (w i - s i) + dL2 (s i) (s (i + 1)) * (w (i + 1) - s (i + 1))) = 0 := by
      have hpart : ∀ N : ℕ, ∑ i ∈ Finset.range N,
          (dL1 (s i) (s (i + 1)) * (w i - s i) + dL2 (s i) (s (i + 1)) * (w (i + 1) - s (i + 1))) =
          dL2 (s (N - 1)) (s N) * (w N - s N) * (if 0 < N then 1 else 0) := fun N => by
        induction N with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          cases n with
          | zero => simp [show w 0 = s 0 from hw_adm.1.trans hs.1.1.symm]
          | succ k =>
            have hEL := halfMin_EL h0_d1 (j := k + 1) (by omega)
            simp only [Nat.succ_pos, ↓reduceIte, mul_one, show k + 1 + 1 - 1 = k + 1 by omega,
              show k + 1 - 1 = k by omega]
            have hEL' : dL2 (s k) (s (k + 1)) + dL1 (s (k + 1)) (s (k + 1 + 1)) = 0 := by
              unfold dL1 dL2; change (s (k + 1) - 3 / 8 * gFun (s k + s (k + 1))) +
                (s (k + 1) - 3 / 8 * gFun (s (k + 1) + s (k + 1 + 1))) = 0
              have : halfMin (u 0) = s := rfl; rw [this] at hEL
              rw [show k + 1 - 1 = k by omega] at hEL; linarith
            linear_combination hEL' * (w (k + 1) - s (k + 1))
      have h0' : Tendsto (fun N : ℕ => dL2 (s (N - 1)) (s N) * (w N - s N) * (if 0 < N then 1 else 0)) atTop (nhds 0) := by
        refine (hsu2.tendsto_atTop_zero.comp (by rw [tendsto_atTop]; intro m; exact Filter.eventually_atTop.mpr ⟨m + 1, fun N hN => by omega⟩ : Tendsto (fun N : ℕ => N - 1) atTop atTop)).congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        dsimp only [Function.comp_def]; rw [if_pos (by omega), mul_one, show N - 1 + 1 = N by omega]
      exact tendsto_nhds_unique (hsu1.add hsu2).hasSum.tendsto_sum_nat (h0'.congr fun N => (hpart N).symm)
    have hsc_sum : Summable (fun i : ℕ => (1 / 10 : ℝ) * ((w i - s i) ^ 2 + (w (i + 1) - s (i + 1)) ^ 2)) :=
      (((hw_adm.2.2.add hs.1.2.2).mul_left 2).add (((summable_nat_add_iff 1).mpr (hw_adm.2.2.add hs.1.2.2)).mul_left 2) |>.of_nonneg_of_le
        (fun _ => by positivity) fun i => by nlinarith only [sq_nonneg (w i + s i), sq_nonneg (w (i + 1) + s (i + 1))]).mul_left (1 / 10)
    have hsc : ∑' i : ℕ, (1 / 10 : ℝ) * ((w i - s i) ^ 2 + (w (i + 1) - s (i + 1)) ^ 2) ≤ 0 := by
      have hpt : ∀ i : ℕ, (1 / 10 : ℝ) * ((w i - s i) ^ 2 + (w (i + 1) - s (i + 1)) ^ 2) ≤
          (edgeL (w i) (w (i + 1)) - edgeL (s i) (s (i + 1))) -
          (dL1 (s i) (s (i + 1)) * (w i - s i) + dL2 (s i) (s (i + 1)) * (w (i + 1) - s (i + 1))) :=
        fun i => by
          have := (edgeL_strong_convex (hs.1.2.1 i) (hs.1.2.1 (i + 1)) (hw_adm.2.1 i) (hw_adm.2.1 (i + 1))).1
          linarith
      have h1 := hsc_sum.tsum_le_tsum hpt (((halfE_summable hw_adm.2.1 hw_adm.2.2).sub
        (halfE_summable hs.1.2.1 hs.1.2.2)).sub (hsu1.add hsu2))
      rw [Summable.tsum_sub ((halfE_summable hw_adm.2.1 hw_adm.2.2).sub (halfE_summable hs.1.2.1 hs.1.2.2)) (hsu1.add hsu2),
          Summable.tsum_sub (halfE_summable hw_adm.2.1 hw_adm.2.2) (halfE_summable hs.1.2.1 hs.1.2.2), hlin0, sub_zero] at h1
      change _ ≤ halfE w - halfH (u 0) at h1
      linarith
    intro k
    have hle0 : (1 / 10 : ℝ) * ((w k - s k) ^ 2 + (w (k + 1) - s (k + 1)) ^ 2) ≤ 0 :=
      (hsc_sum.le_tsum k fun _ _ => by positivity).trans hsc
    nlinarith only [hle0, sq_nonneg (w k - s k), sq_nonneg (w (k + 1) - s (k + 1))]
  -- Also `gap x (k : ℤ) = rr (w k + w (k + 1))` for all `k : ℕ`!
  have hgap_eq : ∀ k : ℕ, gap x (k : ℤ) = rr (w k + w (k + 1)) := fun k => by
    have hdiff_nn : ∀ j : ℕ, 0 ≤ edgeR x u (j : ℤ) - edgeL (w j) (w (j + 1)) := fun j => by
      unfold edgeR edgeL; have := hgap_rr j; dsimp only [w] at this ⊢; push_cast at this ⊢; linarith
    have hle0 : edgeR x u (k : ℤ) - edgeL (w k) (w (k + 1)) ≤ 0 := by
      have hterm : ∀ q : ℕ, k < q →
          edgeR x u (k : ℤ) - edgeL (w k) (w (k + 1)) ≤
          (∑ j ∈ Finset.Ico (0 : ℤ) (q : ℤ), edgeR x u j) - ∑ j ∈ Finset.range q, edgeL (w j) (w (j + 1)) := fun q hkq => by
        have hrew : ∑ j ∈ Finset.Ico (0 : ℤ) (q : ℤ), edgeR x u j = ∑ j ∈ Finset.range q, edgeR x u (j : ℤ) :=
          (Finset.sum_bij (fun (j : ℕ) _ => (j : ℤ))
            (fun j hj => Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
            (fun _ _ _ _ h => by omega)
            (fun i hi => ⟨i.toNat, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hi; omega), by rw [Finset.mem_Ico] at hi; omega⟩)
            (fun _ _ => rfl)).symm
        rw [hrew, ← Finset.sum_sub_distrib]
        exact Finset.single_le_sum (fun j _ => hdiff_nn j) (Finset.mem_range.mpr hkq)
      have hlim := heR.sub (halfE_summable hw_adm.2.1 hw_adm.2.2).hasSum.tendsto_sum_nat
      change Tendsto _ atTop (nhds (eR - halfE w)) at hlim
      rw [heR_eq, sub_self] at hlim
      exact ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨k + 1, hterm⟩)
    unfold edgeR edgeL at hle0
    have h1 := hgap_rr k
    dsimp only [w] at h1 hle0 ⊢
    push_cast at h1 hle0 ⊢; linarith
  -- Deduce `(U2)` from `halfMin_asymp` + Taylor expansion of `rr`!
  have hA_eq : ampA (u 0) = ampA0 (u 0) := by
    unfold ampA; rw [if_neg (by linarith [(abs_le.mp h0_d1).1]), if_pos (abs_le.mp h0_d1).2]
  intro i
  have hu_as : |u (i : ℤ) - ampA (u 0) * qPow i| ≤ 1000 * (u 0) ^ 3 * qPow i ^ 3 := by
    have h1 := halfMin_asymp h0_d1 i
    rw [show halfMin (u 0) i = s i from rfl, ← hw_eq i, ← hA_eq, abs_of_pos hpos0] at h1
    have hq3 : qPow (3 * i) = qPow i ^ 3 := by
      unfold qPow; rw [pow_succ, sq, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; congr 1; omega
    rwa [hq3] at h1
  refine ⟨hu_as.trans (by nlinarith only [pow_nonneg hpos0.le 3, pow_nonneg (qPow_pos i).le 3]), ?_⟩
  have hu1_as : |u ((i + 1 : ℕ) : ℤ) - ampA (u 0) * qPow (i + 1)| ≤ 1000 * (u 0) ^ 3 * qPow (i + 1) ^ 3 := by
    have h1 := halfMin_asymp h0_d1 (i + 1)
    rw [show halfMin (u 0) (i + 1) = s (i + 1) from rfl, ← hw_eq (i + 1), ← hA_eq, abs_of_pos hpos0] at h1
    have hq3 : qPow (3 * (i + 1)) = qPow (i + 1) ^ 3 := by
      unfold qPow; rw [pow_succ, sq, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; congr 1; omega
    rwa [hq3] at h1
  have hq_succ : qPow (i + 1) = qPow i / 3 := by
    rw [qPow_add, qPow_one]; ring
  set t := w i + w (i + 1)
  set t0 := (4 / 3 : ℝ) * (ampA (u 0) * qPow i)
  have ht_bd : |t| ≤ 1 / 10 := (abs_add_le _ _).trans (by unfold δ₀ at *; linarith [hδ i, hδ (i + 1)])
  have ht0_eq : t0 ^ 2 / 2 = (8 / 9 : ℝ) * (ampA (u 0) * qPow i) ^ 2 := by dsimp [t0]; ring
  have hrr_err : |rr t - (1 - t ^ 2 / 2)| ≤ t ^ 4 / 2 := by
    have hsq := rr_sq (ht_bd.trans (by norm_num : (1 / 10 : ℝ) ≤ 1))
    have ht_sq_le : t ^ 2 ≤ 1 / 100 := by nlinarith only [sq_abs t, abs_nonneg t, ht_bd]
    have hr_lb : 9 / 10 ≤ rr t := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    have hr_ub : rr t ≤ 1 - t ^ 2 / 2 := by nlinarith only [hsq, rr_nonneg t, sq_nonneg (t ^ 2)]
    have hpos : 1 / 2 ≤ (1 - t ^ 2 / 2) + rr t := by linarith only [hr_lb, ht_sq_le]
    have hdiff : (1 - t ^ 2 / 2) - rr t = (t ^ 4 / 4) / ((1 - t ^ 2 / 2) + rr t) := by
      have hp : 0 < (1 - t ^ 2 / 2) + rr t := by linarith only [hpos]
      rw [eq_div_iff hp.ne']
      have hprod : ((1 - t ^ 2 / 2) - rr t) * ((1 - t ^ 2 / 2) + rr t) = (1 - t ^ 2 / 2) ^ 2 - rr t ^ 2 := by ring
      rw [hprod, hsq]; ring
    rw [abs_of_nonpos (by linarith), show -(rr t - (1 - t ^ 2 / 2)) = (1 - t ^ 2 / 2) - rr t by ring, hdiff]
    exact (div_le_iff₀ (by linarith only [hpos])).mpr (by nlinarith only [hpos, sq_nonneg (t ^ 2)])
  have hAa_bd : |ampA (u 0)| ≤ 2 * u 0 := by
    have h1 := (ampA_props.2.2.2 (u 0) h0_d0).2
    have h2 : u 0 ≤ 1 / 20 := by have := h0_d0; rw [abs_of_pos hpos0] at this; exact this
    have h2sq : (u 0) ^ 2 ≤ 1 / 400 := by nlinarith only [h2, hpos0]
    rw [abs_of_pos hpos0] at h1
    have h3 := abs_sub_abs_le_abs_sub (ampA (u 0)) (u 0)
    rw [abs_of_pos hpos0] at h3
    have h4 : 300 * (u 0) ^ 3 ≤ u 0 := by nlinarith only [h2sq, hpos0]
    linarith only [h1, h3, h4]
  have hdt : |t - t0| ≤ 1040 * (u 0) ^ 3 * qPow i ^ 3 := by
    have hid : t - t0 = (u (i : ℤ) - ampA (u 0) * qPow i) + (u ((i + 1 : ℕ) : ℤ) - ampA (u 0) * qPow (i + 1)) := by
      dsimp [t, t0, w]; rw [hq_succ]; ring
    rw [hid]; refine (abs_add_le _ _).trans ?_
    have hrew1 : 1000 * (u 0) ^ 3 * qPow (i + 1) ^ 3 = (1000 / 27 : ℝ) * (u 0) ^ 3 * qPow i ^ 3 := by
      rw [hq_succ]; ring
    rw [hrew1] at hu1_as
    linarith only [hu_as, hu1_as, mul_nonneg (pow_nonneg hpos0.le 3) (pow_nonneg (qPow_pos i).le 3)]
  have ht0_ub : |t0| ≤ (8 / 3 : ℝ) * u 0 * qPow i := by
    dsimp [t0]; rw [abs_mul, abs_mul, show |(4 / 3 : ℝ)| = 4 / 3 by norm_num, abs_of_pos (qPow_pos i)]
    nlinarith only [hAa_bd, qPow_pos i]
  have ht_ub : |t| ≤ 6 * u 0 * qPow i := by
    have h1 := abs_add_le (t - t0) t0
    rw [show t - t0 + t0 = t by ring] at h1
    have h2 : u 0 ≤ 1 / 20 := by have := h0_d0; rw [abs_of_pos hpos0] at this; exact this
    have h2sq : (u 0) ^ 2 ≤ 1 / 400 := by nlinarith only [h2, hpos0]
    have hqsq : qPow i ^ 2 ≤ 1 := by nlinarith only [qPow_le_one i, qPow_pos i]
    have h3 : (u 0) ^ 2 * qPow i ^ 2 ≤ 1 / 400 := by nlinarith only [h2sq, hqsq, sq_nonneg (u 0), sq_nonneg (qPow i)]
    have h4 : 1040 * (u 0) ^ 3 * qPow i ^ 3 ≤ (1040 / 400 : ℝ) * u 0 * qPow i := by
      have hm := mul_le_mul_of_nonneg_right h3 (mul_nonneg hpos0.le (qPow_pos i).le)
      linarith only [hm]
    linarith only [h1, ht0_ub, hdt, h4, mul_nonneg hpos0.le (qPow_pos i).le]
  have hsum_t : |t + t0| ≤ 9 * u 0 * qPow i :=
    (abs_add_le _ _).trans (by linarith only [ht_ub, ht0_ub, mul_nonneg hpos0.le (qPow_pos i).le])
  have ht4 : t ^ 4 / 2 ≤ 700 * (u 0) ^ 4 * qPow i ^ 4 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg t) ht_ub 4
    have h4 : |t| ^ 4 = t ^ 4 := by
      calc |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
        _ = (t ^ 2) ^ 2 := by rw [sq_abs]
        _ = t ^ 4 := by ring
    rw [h4] at h1
    have hr : (6 * u 0 * qPow i) ^ 4 = 1296 * (u 0) ^ 4 * qPow i ^ 4 := by ring
    rw [hr] at h1
    linarith only [h1, mul_nonneg (pow_nonneg hpos0.le 4) (pow_nonneg (qPow_pos i).le 4)]
  have hdiff_sq : |(t ^ 2 - t0 ^ 2) / 2| ≤ 5000 * (u 0) ^ 4 * qPow i ^ 4 := by
    rw [show (t ^ 2 - t0 ^ 2) / 2 = (t - t0) * (t + t0) / 2 by ring, abs_div, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    have hm := mul_le_mul hdt hsum_t (abs_nonneg _)
      (by exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hpos0.le 3)) (pow_nonneg (qPow_pos i).le 3))
    linarith only [hm, mul_nonneg (pow_nonneg hpos0.le 4) (pow_nonneg (qPow_pos i).le 4)]
  -- Wait: `5000 + 700 = 5700`, so use `10000`!
  rw [hgap_eq i, ← ht0_eq]
  have htri := abs_sub (rr t - (1 - t ^ 2 / 2)) ((t ^ 2 - t0 ^ 2) / 2)
  have hrew : (rr t - (1 - t ^ 2 / 2)) - (t ^ 2 - t0 ^ 2) / 2 = rr t - 1 + t0 ^ 2 / 2 := by ring
  rw [hrew] at htri
  have hnn4 : 0 ≤ (u 0) ^ 4 * qPow i ^ 4 := mul_nonneg (pow_nonneg hpos0.le 4) (pow_nonneg (qPow_pos i).le 4)
  linarith only [htri, hrr_err, ht4, hdiff_sq, hnn4]

end GeoHardJunction
