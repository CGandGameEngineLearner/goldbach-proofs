import Mathlib
import Conjectures.EdgePublic.TothGreenKernelDurationMixture
import Conjectures.EdgePublic.TothJointBridgesEndPieces.TorusBootstrap
import Conjectures.EdgePublic.TothJointBridgesEndPieces.SinglePathTail
import Conjectures.EdgePublic.TothJointBridgesEndPieces.TwoSlicePins
import Conjectures.EdgePublic.TothJointBridgesEndPieces.MultiClockCoupling
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RWKernelBridge
import Conjectures.EdgePublic.TothJointBridgesEndPieces.PathTraceCylinder
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RealBadContact
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RefBadContact
import Conjectures.EdgePublic.TothJointBridgesEndPieces.MeasureTVExtension
import Conjectures.EdgePublic.TothJointBridgesEndPieces.MultiTimeEngine
import Conjectures.EdgePublic.TothJointBridgesEndPieces.MultiTimePathCoupling

open scoped Matrix Classical
open MeasureTheory

private lemma returnRate_le_of_eq18_jbe {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q C₁ : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s : Fin (TothJBE.numLayers d N)) (T : Finset (TothJBE.Tor d L)) (hT : T.Nonempty)
    (hEq : TothJBE.cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        TothJBE.ipT (TothJBE.UextP hL hd hN β q (TothJBE.softPins d L N ∪ TothJBE.testPins s T) s ω *ᵥ TothJBE.etaT T)
          (TothJBE.mkKilledDataP hL hd hN hβ hq0 hq1 (TothJBE.softPins d L N ∪ TothJBE.testPins s T) s T hT ω).f) /
        (T.card : ℝ) +
      TothJBE.cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        TothJBE.dirichletTP hL hd hN β q (TothJBE.softPins d L N ∪ TothJBE.testPins s T) s ω
          ((TothJBE.mkKilledDataP hL hd hN hβ hq0 hq1 (TothJBE.softPins d L N ∪ TothJBE.testPins s T) s T hT ω).f -
            TothJBE.etaT T)) /
        (2 * (T.card : ℝ)) ≤
      C₁ * (T.card : ℝ) * β ^ (-(d : ℝ) / 2)) :
    TothJBE.returnRate hL hd hN β q s T ≤ C₁ * (T.card : ℝ) * β ^ (-(d : ℝ) / 2) := by
  have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hD_nn : 0 ≤ TothJBE.cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      TothJBE.dirichletTP hL hd hN β q (TothJBE.softPins d L N ∪ TothJBE.testPins s T) s ω
        ((TothJBE.mkKilledDataP hL hd hN hβ hq0 hq1 (TothJBE.softPins d L N ∪ TothJBE.testPins s T) s T hT ω).f -
          TothJBE.etaT T)) /
      (2 * (T.card : ℝ)) := by
    apply div_nonneg _ (by positivity)
    apply TothJBE.cfgExp_nonneg hβ hN hq0.le hq1.le; intro ω
    have hsq : TothJBE.normSqT ((TothJBE.mkKilledDataP hL hd hN hβ hq0 hq1
        (TothJBE.softPins d L N ∪ TothJBE.testPins s T) s T hT ω).f - TothJBE.etaT T) =
        TothJBE.ipT ((TothJBE.mkKilledDataP hL hd hN hβ hq0 hq1
          (TothJBE.softPins d L N ∪ TothJBE.testPins s T) s T hT ω).f - TothJBE.etaT T)
          ((TothJBE.mkKilledDataP hL hd hN hβ hq0 hq1
            (TothJBE.softPins d L N ∪ TothJBE.testPins s T) s T hT ω).f - TothJBE.etaT T) := by
      unfold TothJBE.normSqT TothJBE.ipT; simp_rw [sq]
    exact le_trans (mul_nonneg hq0.le (hsq ▸ TothJBE.normSqT_nonneg _))
      ((TothJBE.mkKilledDataP hL hd hN hβ hq0 hq1
        (TothJBE.softPins d L N ∪ TothJBE.testPins s T) s T hT ω).hD_coercive _)
  have hrate_eq : TothJBE.cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      TothJBE.ipT (TothJBE.UextP hL hd hN β q (TothJBE.softPins d L N ∪ TothJBE.testPins s T) s ω *ᵥ TothJBE.etaT T)
        (TothJBE.mkKilledDataP hL hd hN hβ hq0 hq1 (TothJBE.softPins d L N ∪ TothJBE.testPins s T) s T hT ω).f) /
      (T.card : ℝ) = TothJBE.returnRate hL hd hN β q s T := by
    rw [← TothJBE.card_mul_returnRate_eq_cfgExp_ip_Uf hL hd hN hβ hq0 hq1 s T hT]
    exact mul_div_cancel_left₀ _ hTpos.ne'
  linarith only [hEq, hD_nn, hrate_eq]

private lemma summable_kernel_nat {d : ℕ} (hd3 : 3 ≤ d) {β : ℝ} (hβ1 : 1 ≤ β) (z : Fin d → ℤ) :
    Summable (fun k : ℕ => TothGreen.kernel (((k : ℝ) + 1) * β) z) := by
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hs_gt1 : 1 < (d : ℝ) / 2 := by linarith
  have hsum_p : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-((d : ℝ) / 2))) :=
    TothGreen.powers (by linarith only [hs_gt1])
  refine (hsum_p.mul_left (β ^ (-((d : ℝ) / 2)))).of_nonneg_of_le
    (fun k => TothGreen.kernel_nn (by positivity) z) (fun k => ?_)
  have hle := TothGreen.kernel_le (TothGreen.mesh_lower hβ1 k) z
  rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
    Real.mul_rpow (by positivity) (zero_le_one.trans hβ1)] at hle
  exact hle.trans_eq (mul_comm _ _)

private lemma seam_return_set_bound {d m : ℕ} (_hd3 : 3 ≤ d) (_hm1 : 1 ≤ m)
    {β : ℝ} (hβ1 : 1 ≤ β)
    (bt : TothJBE.BootToolkit d) {C₁ L₀ : ℝ} (hC₁ : 0 < C₁)
    (hBootL : ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N), 6 ∣ N →
      L₀ ≤ (L : ℝ) → max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d) ≤ (N : ℝ) →
      ∀ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1), 1 / (L : ℝ) ≤ q →
      (∀ (s_l : Fin (TothJBE.numLayers d N)) (F : Finset (TothJBE.Tor d L)),
        F.Nonempty → TothJBE.sparseT (3 * (bt.fc.M_sp : ℝ)) F →
        TothJBE.cfgProb (L := L) (N := N) (hd := bt.hd) β q
          (fun ω => F ⊆ TothJBE.blockedEAt hL bt.hd hN s_l ω) ≤ (β ^ (-(9 : ℝ) / 10)) ^ F.card) ∧
      (∀ (P : Finset (TothJBE.VNet d L N)) (_hSoft : TothJBE.softPins d L N ⊆ P)
        (s₀ : Fin (TothJBE.numLayers d N)) (T₀ : Finset (TothJBE.Tor d L))
        (_hTest : TothJBE.testPins s₀ T₀ ⊆ P) (hT₀ : T₀.Nonempty),
        TothJBE.cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
          TothJBE.ipT (TothJBE.UextP hL bt.hd hN β q P s₀ ω *ᵥ TothJBE.etaT T₀)
            (TothJBE.mkKilledDataP hL bt.hd hN (lt_of_lt_of_le zero_lt_one hβ1) hq0 hq1 P s₀ T₀ hT₀ ω).f) /
          (T₀.card : ℝ) +
        TothJBE.cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
          TothJBE.dirichletTP hL bt.hd hN β q P s₀ ω
            ((TothJBE.mkKilledDataP hL bt.hd hN (lt_of_lt_of_le zero_lt_one hβ1) hq0 hq1 P s₀ T₀ hT₀ ω).f - TothJBE.etaT T₀)) /
          (2 * (T₀.card : ℝ)) ≤
        C₁ * (T₀.card : ℝ) * β ^ (-(d : ℝ) / 2)) ∧
      (∀ (s_l : Fin (TothJBE.numLayers d N)) (x : TothJBE.Tor d L),
        TothJBE.cfgProb (L := L) (N := N) (hd := bt.hd) β q
          (fun ω => x ∈ TothJBE.blockedEAt hL bt.hd hN s_l ω) ≤ C₁ * β ^ (-(d : ℝ) / 2)))
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ)
    (hbells_ran : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hcount_m : ∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card))
    (hcount_law : ∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ))
    (hπdef : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      μ {ω | ¬ (∀ x y, π t ω x = y ↔
        (∃ a : ℝ, a ≤ t ∧
          Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
            p.1 < r.1 ∧
            (∀ e, TothJBE.touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
            ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = TothJBE.tipZ e) ∨ (p.2 = TothJBE.tipZ e ∧ r.2 = e.1))) (0, x) (a, y) ∧
          ∀ e, TothJBE.touchesZ e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0)
    (T A' : Finset (Fin d → ℤ)) (hTm : T.card = m) (hAT : A' ⊆ T) (hAne : A'.Nonempty) :
    let orbit := fun ω n (x : Fin d → ℤ) => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) n x
    let hit := fun ω (T' : Finset (Fin d → ℤ)) x y (j : ℕ) =>
      0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T'
    let C_seam : ℝ := (max 1 (C₁ * ((m + 2 : ℝ) ^ 2))) ^ (m + 2)
    (μ {ω | ∃ j : (Fin d → ℤ) → ℕ, ∀ x ∈ A', ∃ y ∈ T, hit ω T x y (j x)}).toReal ≤
      2 * C_seam * β ^ (-((A'.card : ℝ) * ((d : ℝ) / 2))) := by
  intro orbit hit C_seam
  have hβpos : 0 < β := by linarith
  have hCseam_pos : 0 < C_seam := by dsimp only [C_seam]; positivity
  let ε : ℝ := C_seam * β ^ (-((A'.card : ℝ) * ((d : ℝ) / 2)))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨q, L_coup, hq0, hq_max, hLc100, hD5_L⟩ :=
    TothJBE.exists_D5_seam_coupling bt.hd hβpos Ω μ bells hbells_ran hcount_m hcount_law
      π hπdef T A' ∅ hAT (Finset.disjoint_empty_left T) hε (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hq1 : q < 1 := lt_of_le_of_lt hq_max (by norm_num)
  let L_req : ℝ := max (max L_coup L₀) (1 / q)
  let kL : ℕ := max 1 (Nat.ceil L_req)
  let L : ℕ := 2 * kL
  have hLpos : 0 < L := by dsimp only [L, kL]; omega
  have : NeZero L := ⟨hLpos.ne'⟩
  have hLeven : Even L := ⟨kL, by omega⟩
  have hL_ge : L_req ≤ (L : ℝ) := by
    have h1 : L_req ≤ (kL : ℝ) :=
      (Nat.le_ceil L_req).trans (by exact_mod_cast le_max_right 1 (Nat.ceil L_req))
    exact h1.trans (by exact_mod_cast (show kL ≤ 2 * kL by omega))
  have h1q : 1 / (L : ℝ) ≤ q := by
    have hle : 1 / q ≤ (L : ℝ) := (le_max_right _ _).trans hL_ge
    rw [div_le_iff₀ (Nat.cast_pos.mpr hLpos)]
    linarith [(div_le_iff₀ hq0).mp hle]
  obtain ⟨hTcard, hAcard, hFcard, hAT0, hdisj0, N_coup, _, hD5_N⟩ :=
    hD5_L hLeven (((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge)
  let N_req : ℝ := max N_coup (max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d))
  let kN : ℕ := max 1 (Nat.ceil N_req)
  let N : ℕ := 6 * kN
  have hNpos : 0 < N := by dsimp only [N, kN]; omega
  have hN6 : 6 ∣ N := ⟨kN, rfl⟩
  have hN_ge : N_req ≤ (N : ℝ) := by
    have h1 : N_req ≤ (kN : ℝ) :=
      (Nat.le_ceil N_req).trans (by exact_mod_cast le_max_right 1 (Nat.ceil N_req))
    exact h1.trans (by exact_mod_cast (show kN ≤ 6 * kN by omega))
  have hcoup := hD5_N hNpos ((le_max_left _ _).trans hN_ge)
  obtain ⟨_, hEq18, _⟩ := hBootL hLeven hNpos hN6
    (((le_max_right _ _).trans (le_max_left _ _)).trans hL_ge) ((le_max_right _ _).trans hN_ge) hq0 hq1 h1q
  let T₀ : Finset (TothJBE.Tor d L) := T.image (TothJBE.redT (L := L))
  let A₀ : Finset (TothJBE.Tor d L) := A'.image (TothJBE.redT (L := L))
  let F₀ : Finset (TothJBE.Tor d L) := (∅ : Finset (Fin d → ℤ)).image (TothJBE.redT (L := L))
  have hfin := TothJBE.same_slice_new_pins_D5 hLeven bt.hd hNpos hβpos hq0 hq1 hC₁ hEq18
    m ⟨0, TothJBE.numLayers_pos bt.hd hNpos⟩ T₀ A₀ F₀
    (by change T₀.card = T.card at hTcard; rw [hTcard, hTm]) hAT0 (hAne.image _) (by simp [F₀]) hdisj0
  change A₀.card = A'.card at hAcard
  change F₀.card = (∅ : Finset (Fin d → ℤ)).card at hFcard
  rw [hAcard, hFcard] at hfin
  simp only [Finset.card_empty, Nat.cast_zero, add_zero] at hfin
  have hset_eq : {ω | ∃ j : (Fin d → ℤ) → ℕ, (∀ x ∈ A', ∃ y ∈ T, hit ω T x y (j x)) ∧
      ∀ z ∈ (∅ : Finset (Fin d → ℤ)), ∃ x ∈ A', ∃ n : ℕ, n < j x ∧ π 0 ω (orbit ω n x) = z} =
      {ω | ∃ j : (Fin d → ℤ) → ℕ, ∀ x ∈ A', ∃ y ∈ T, hit ω T x y (j x)} := by
    ext ω; simp
  rw [hset_eq] at hcoup
  dsimp only [ε, C_seam] at hcoup ⊢
  linarith only [hcoup, hfin]

set_option maxHeartbeats 690000 in
private lemma d4_entropy_tail_bound {d m : ℕ} (hd3 : 3 ≤ d) (hm1 : 1 ≤ m)
    {β : ℝ} (hβ1 : 1 ≤ β)
    (bt : TothJBE.BootToolkit d) {C₁ L₀ A₀_rw C_rw C_D4 : ℝ} (hC₁ : 0 < C₁) (hCD4 : 0 < C_D4)
    (hRwNash_all : ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N) {β' : ℝ}, 0 < β' →
      8 * (d : ℝ) * β' ≤ (N : ℝ) →
      ∀ (ω : TothJBE.SwCfg d L N bt.hd) (x₀ : Fin d → ℤ) {A_r : ℝ}, A₀_rw ≤ A_r →
      ∀ {R_lift : ℕ}, A_r + 2 ≤ (R_lift : ℝ) → (R_lift : ℝ) < (L : ℝ) / 2 →
      ∀ (s_start : Fin (TothJBE.numLayers d N)) {R : ℕ}, 2 ≤ R →
      ∀ x ∈ TothJBE.boxT x₀ A_r, ∀ y ∈ TothJBE.boxT x₀ A_r,
        TothJBE.extSegBox hL bt.hd hN β' Finset.univ ω x₀ A_r s_start (2 * d * R) y x ≤
          C_rw * ((R : ℝ) * β' / (N : ℝ)) ^ (-(d : ℝ) / 2))
    (hFinD4 : ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N), 6 ∣ N →
      ∀ {β' q : ℝ}, (hβ'1 : 1 ≤ β') → (hq0 : 0 < q) → (hq1 : q < 1) →
      q ≤ β' ^ (-(2 * (d : ℝ))) →
      max (8 * (d : ℝ) * β') ((d : ℝ) * (L : ℝ) ^ d * β' * β' ^ (2 * d)) ≤ (N : ℝ) →
      β' ^ (-(9 : ℝ) / 10) ≤ bt.fc.p₀_sp →
      β' ^ (2 * d) / q ≤ (L : ℝ) →
      (∀ (ω : TothJBE.SwCfg d L N bt.hd) (x₀ : Fin d → ℤ) {A_r : ℝ}, A₀_rw ≤ A_r →
        ∀ {R_lift : ℕ}, A_r + 2 ≤ (R_lift : ℝ) → (R_lift : ℝ) < (L : ℝ) / 2 →
        ∀ (s_start : Fin (TothJBE.numLayers d N)) {R : ℕ}, 2 ≤ R →
        ∀ x ∈ TothJBE.boxT x₀ A_r, ∀ y ∈ TothJBE.boxT x₀ A_r,
          TothJBE.extSegBox hL bt.hd hN β' Finset.univ ω x₀ A_r s_start (2 * d * R) y x ≤
            C_rw * ((R : ℝ) * β' / (N : ℝ)) ^ (-(d : ℝ) / 2)) →
      (∀ (s_l : Fin (TothJBE.numLayers d N)) (F : Finset (TothJBE.Tor d L)),
        F.Nonempty → TothJBE.sparseT (3 * (bt.fc.M_sp : ℝ)) F →
        TothJBE.cfgProb (L := L) (N := N) (hd := bt.hd) β' q
          (fun ω => F ⊆ TothJBE.blockedEAt hL bt.hd hN s_l ω) ≤ (β' ^ (-(9 : ℝ) / 10)) ^ F.card) →
      (∀ (s' : Fin (TothJBE.numLayers d N)) (x : TothJBE.Tor d L),
        TothJBE.cfgProb (L := L) (N := N) (hd := bt.hd) β' q
          (fun ω => x ∈ TothJBE.blockedEAt hL bt.hd hN s' ω) ≤ (2 * C₁) * β' ^ (-(d : ℝ) / 2)) →
      (∀ (s' : Fin (TothJBE.numLayers d N)) (T' : Finset (TothJBE.Tor d L)),
        T'.Nonempty → T'.card ≤ 2 →
        TothJBE.returnRate hL bt.hd hN β' q s' T' ≤ (2 * C₁) * β' ^ (-(d : ℝ) / 2)) →
      ∀ (T₀ A₀ : Finset (TothJBE.Tor d L)),
        (hT₀ : T₀.Nonempty) → T₀.card ≤ m → A₀ ⊆ T₀ → A₀.Nonempty →
      (TothJBE.cfgExp (L := L) (N := N) (hd := bt.hd) β' q (fun ω =>
          TothJBE.ipT (TothJBE.Uext hL bt.hd hN β' q ⟨0, TothJBE.numLayers_pos bt.hd hN⟩ T₀ ω *ᵥ TothJBE.etaT T₀)
            (TothJBE.mkKilledData hL bt.hd hN (lt_of_lt_of_le zero_lt_one hβ'1) hq0 hq1
              ⟨0, TothJBE.numLayers_pos bt.hd hN⟩ T₀ hT₀ ω).f) / (T₀.card : ℝ) +
        TothJBE.cfgExp (L := L) (N := N) (hd := bt.hd) β' q (fun ω =>
          TothJBE.dirichletT hL bt.hd hN β' q ⟨0, TothJBE.numLayers_pos bt.hd hN⟩ T₀ ω
            ((TothJBE.mkKilledData hL bt.hd hN (lt_of_lt_of_le zero_lt_one hβ'1) hq0 hq1
              ⟨0, TothJBE.numLayers_pos bt.hd hN⟩ T₀ hT₀ ω).f - TothJBE.etaT T₀)) / (2 * (T₀.card : ℝ)) ≤
        (2 * C₁) * (T₀.card : ℝ) * β' ^ (-(d : ℝ) / 2)) →
      ∀ (N_ent : ℕ), m ≤ N_ent →
        (N_ent : ℝ) ≤ β' ^ ((((d : ℝ) / 2 - 1) / (4 * ((d : ℝ) / 2) * ((m : ℝ) + 3))) / 4) →
        100 * (((N_ent ^ 2 : ℕ) : ℝ) * (max (max bt.A₀_all A₀_rw) bt.C_prop * β') + 1) ≤ (L : ℝ) →
      let s₀ : Fin (TothJBE.numLayers d N) := ⟨0, TothJBE.numLayers_pos bt.hd hN⟩
      let P := TothJBE.softPins d L N ∪ TothJBE.testPins s₀ T₀
      TothJBE.cfgProb (L := L) (N := N) (hd := bt.hd) β' q (fun ω =>
        (∀ a ∈ A₀, TothJBE.nextPinV hL bt.hd hN P ω (Sum.inl (s₀, a)) ∈ TothJBE.testPins s₀ T₀) ∧
        N_ent * (TothJBE.numLayers d N + 1) < ∑ a ∈ A₀, TothJBE.hitStep hL bt.hd hN P ω (Sum.inl (s₀, a))) ≤
        C_D4 * β' ^ (-((A₀.card : ℝ) * ((d : ℝ) / 2))) * (N_ent : ℝ) ^ (1 - (d : ℝ) / 2))
    (hp_le : β ^ (-(9 : ℝ) / 10) ≤ bt.fc.p₀_sp)
    (hBootL : ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N), 6 ∣ N →
      L₀ ≤ (L : ℝ) → max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d) ≤ (N : ℝ) →
      ∀ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1), 1 / (L : ℝ) ≤ q →
      (∀ (s_l : Fin (TothJBE.numLayers d N)) (F : Finset (TothJBE.Tor d L)),
        F.Nonempty → TothJBE.sparseT (3 * (bt.fc.M_sp : ℝ)) F →
        TothJBE.cfgProb (L := L) (N := N) (hd := bt.hd) β q
          (fun ω => F ⊆ TothJBE.blockedEAt hL bt.hd hN s_l ω) ≤ (β ^ (-(9 : ℝ) / 10)) ^ F.card) ∧
      (∀ (P : Finset (TothJBE.VNet d L N)) (_hSoft : TothJBE.softPins d L N ⊆ P)
        (s₀ : Fin (TothJBE.numLayers d N)) (T₀ : Finset (TothJBE.Tor d L))
        (_hTest : TothJBE.testPins s₀ T₀ ⊆ P) (hT₀ : T₀.Nonempty),
        TothJBE.cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
          TothJBE.ipT (TothJBE.UextP hL bt.hd hN β q P s₀ ω *ᵥ TothJBE.etaT T₀)
            (TothJBE.mkKilledDataP hL bt.hd hN (lt_of_lt_of_le zero_lt_one hβ1) hq0 hq1 P s₀ T₀ hT₀ ω).f) /
          (T₀.card : ℝ) +
        TothJBE.cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
          TothJBE.dirichletTP hL bt.hd hN β q P s₀ ω
            ((TothJBE.mkKilledDataP hL bt.hd hN (lt_of_lt_of_le zero_lt_one hβ1) hq0 hq1 P s₀ T₀ hT₀ ω).f - TothJBE.etaT T₀)) /
          (2 * (T₀.card : ℝ)) ≤
        C₁ * (T₀.card : ℝ) * β ^ (-(d : ℝ) / 2)) ∧
      (∀ (s_l : Fin (TothJBE.numLayers d N)) (x : TothJBE.Tor d L),
        TothJBE.cfgProb (L := L) (N := N) (hd := bt.hd) β q
          (fun ω => x ∈ TothJBE.blockedEAt hL bt.hd hN s_l ω) ≤ C₁ * β ^ (-(d : ℝ) / 2)))
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ)
    (hbells_ran : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hcount_m : ∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card))
    (hcount_law : ∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ))
    (hπdef : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      μ {ω | ¬ (∀ x y, π t ω x = y ↔
        (∃ a : ℝ, a ≤ t ∧
          Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
            p.1 < r.1 ∧
            (∀ e, TothJBE.touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
            ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = TothJBE.tipZ e) ∨ (p.2 = TothJBE.tipZ e ∧ r.2 = e.1))) (0, x) (a, y) ∧
          ∀ e, TothJBE.touchesZ e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0)
    (T A : Finset (Fin d → ℤ)) (hTm : T.card = m) (hAT : A ⊆ T) (hAne : A.Nonempty)
    (N_ent : ℕ) (hNm : m ≤ N_ent)
    (hN_le : (N_ent : ℝ) ≤ β ^ ((((d : ℝ) / 2 - 1) / (4 * ((d : ℝ) / 2) * ((m : ℝ) + 3))) / 4)) :
    let orbit := fun ω n (x : Fin d → ℤ) => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) n x
    let hit := fun ω (T' : Finset (Fin d → ℤ)) x y (j : ℕ) =>
      0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T'
    (μ {ω | ∃ j : (Fin d → ℤ) → ℕ, (∀ x ∈ A, ∃ y ∈ T, hit ω T x y (j x)) ∧
      N_ent < ∑ x ∈ A, j x}).toReal ≤
      2 * C_D4 * β ^ (-((A.card : ℝ) * ((d : ℝ) / 2))) * (N_ent : ℝ) ^ (1 - (d : ℝ) / 2) := by
  intro orbit hit
  have hβpos : 0 < β := by linarith
  have hNpos : (0 : ℝ) < (N_ent : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hm1 hNm)
  let q_max : ℝ := min (1 / 2) (β ^ (-(2 * (d : ℝ))))
  have hqmax0 : 0 < q_max := lt_min (by norm_num) (Real.rpow_pos_of_pos hβpos _)
  have hqmax1 : q_max < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let ε : ℝ := C_D4 * β ^ (-((A.card : ℝ) * ((d : ℝ) / 2))) * (N_ent : ℝ) ^ (1 - (d : ℝ) / 2)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨q, L_coup, hq0, hq_max, _, hD4_L⟩ :=
    TothJBE.exists_D4_coupling bt.hd hβpos Ω μ bells hbells_ran hcount_m hcount_law
      π hπdef T A hAT N_ent hε hqmax0 hqmax1
  have hq1 : q < 1 := lt_of_le_of_lt hq_max hqmax1
  have hq_le : q ≤ β ^ (-(2 * (d : ℝ))) := hq_max.trans (min_le_right _ _)
  let C_A_big : ℝ := max (max bt.A₀_all A₀_rw) bt.C_prop
  let L_req : ℝ := max (max L_coup L₀)
    (max (max (1 / q) (β ^ (2 * d) / q)) (100 * (((N_ent ^ 2 : ℕ) : ℝ) * (C_A_big * β) + 1)))
  let kL : ℕ := max 1 (Nat.ceil L_req)
  let L : ℕ := 2 * kL
  have hLpos : 0 < L := by dsimp only [L, kL]; omega
  have : NeZero L := ⟨hLpos.ne'⟩
  have hLeven : Even L := ⟨kL, by omega⟩
  have hL_ge : L_req ≤ (L : ℝ) := by
    have h1 : L_req ≤ (kL : ℝ) :=
      (Nat.le_ceil L_req).trans (by exact_mod_cast le_max_right 1 (Nat.ceil L_req))
    exact h1.trans (by exact_mod_cast (show kL ≤ 2 * kL by omega))
  have h1q : 1 / (L : ℝ) ≤ q := by
    have hle : 1 / q ≤ (L : ℝ) :=
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hL_ge
    rw [div_le_iff₀ (Nat.cast_pos.mpr hLpos)]; linarith [(div_le_iff₀ hq0).mp hle]
  obtain ⟨hTcard, hAcard, hAT0, N_coup, _, hD4_N⟩ :=
    hD4_L hLeven (((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge)
  let N_req : ℝ := max N_coup (max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ (2 * d)))
  let kN : ℕ := max 1 (Nat.ceil N_req)
  let N : ℕ := 6 * kN
  have hNposN : 0 < N := by dsimp only [N, kN]; omega
  have hN6 : 6 ∣ N := ⟨kN, rfl⟩
  have hN_ge : N_req ≤ (N : ℝ) := by
    have h1 : N_req ≤ (kN : ℝ) :=
      (Nat.le_ceil N_req).trans (by exact_mod_cast le_max_right 1 (Nat.ceil N_req))
    exact h1.trans (by exact_mod_cast (show kN ≤ 6 * kN by omega))
  have hβd_le : β ^ d ≤ β ^ (2 * d) := pow_le_pow_right₀ hβ1 (by omega)
  have hN_ged : max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d) ≤ (N : ℝ) :=
    max_le ((le_max_left _ _).trans ((le_max_right _ _).trans hN_ge))
      ((mul_le_mul_of_nonneg_left hβd_le (by positivity)).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hN_ge)))
  have hcoup := hD4_N hNposN ((le_max_left _ _).trans hN_ge)
  obtain ⟨hBoot_all, hEq18, hBlk1⟩ := hBootL hLeven hNposN hN6
    (((le_max_right _ _).trans (le_max_left _ _)).trans hL_ge) hN_ged hq0 hq1 h1q
  let T₀ : Finset (TothJBE.Tor d L) := T.image (TothJBE.redT (L := L))
  let A₀ : Finset (TothJBE.Tor d L) := A.image (TothJBE.redT (L := L))
  have hAne0 : A₀.Nonempty := hAne.image _
  have hTne0 : T₀.Nonempty := hAne0.mono hAT0
  have hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ) := (le_max_left _ _).trans hN_ged
  have hBlk1' : ∀ (s' : Fin (TothJBE.numLayers d N)) (x : TothJBE.Tor d L),
      TothJBE.cfgProb (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => x ∈ TothJBE.blockedEAt hLeven bt.hd hNposN s' ω) ≤ (2 * C₁) * β ^ (-(d : ℝ) / 2) :=
    fun s' x => (hBlk1 s' x).trans (mul_le_mul_of_nonneg_right (by linarith only [hC₁]) (Real.rpow_nonneg hβpos.le _))
  have hRet2' : ∀ (s' : Fin (TothJBE.numLayers d N)) (T' : Finset (TothJBE.Tor d L)),
      T'.Nonempty → T'.card ≤ 2 →
      TothJBE.returnRate hLeven bt.hd hNposN β q s' T' ≤ (2 * C₁) * β ^ (-(d : ℝ) / 2) := by
    intro s' T' hT'ne hT'2
    have h1 := returnRate_le_of_eq18_jbe hLeven bt.hd hNposN hβpos hq0 hq1 s' T' hT'ne
      (hEq18 (TothJBE.softPins d L N ∪ TothJBE.testPins s' T') Finset.subset_union_left s' T'
        Finset.subset_union_right hT'ne)
    have hT'R : (T'.card : ℝ) ≤ 2 := by exact_mod_cast hT'2
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hT'R hC₁.le).trans_eq (mul_comm _ _)) (Real.rpow_nonneg hβpos.le _))
  have hEq18' := hEq18 (TothJBE.softPins d L N ∪ TothJBE.testPins ⟨0, TothJBE.numLayers_pos bt.hd hNposN⟩ T₀)
    Finset.subset_union_left ⟨0, TothJBE.numLayers_pos bt.hd hNposN⟩ T₀ Finset.subset_union_right hTne0
  have hEq18_2 : TothJBE.cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
        TothJBE.ipT (TothJBE.Uext hLeven bt.hd hNposN β q ⟨0, TothJBE.numLayers_pos bt.hd hNposN⟩ T₀ ω *ᵥ TothJBE.etaT T₀)
          (TothJBE.mkKilledData hLeven bt.hd hNposN hβpos hq0 hq1
            ⟨0, TothJBE.numLayers_pos bt.hd hNposN⟩ T₀ hTne0 ω).f) / (T₀.card : ℝ) +
      TothJBE.cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
        TothJBE.dirichletT hLeven bt.hd hNposN β q ⟨0, TothJBE.numLayers_pos bt.hd hNposN⟩ T₀ ω
          ((TothJBE.mkKilledData hLeven bt.hd hNposN hβpos hq0 hq1
            ⟨0, TothJBE.numLayers_pos bt.hd hNposN⟩ T₀ hTne0 ω).f - TothJBE.etaT T₀)) / (2 * (T₀.card : ℝ)) ≤
      (2 * C₁) * (T₀.card : ℝ) * β ^ (-(d : ℝ) / 2) :=
    hEq18'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hC₁]) (Nat.cast_nonneg _)) (Real.rpow_nonneg hβpos.le _))
  have hfin := hFinD4 hLeven hNposN hN6 hβ1 hq0 hq1 hq_le ((le_max_right _ _).trans hN_ge) hp_le
    (((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hL_ge)
    (fun ω x₀ _ hA _ hRA hRL s_start _ hR x hx y hy =>
      hRwNash_all hLeven hNposN hβpos hN_big ω x₀ hA hRA hRL s_start hR x hx y hy)
    hBoot_all hBlk1' hRet2' T₀ A₀ hTne0 (by change T₀.card = T.card at hTcard; rw [hTcard, hTm]) hAT0 hAne0 hEq18_2 N_ent hNm hN_le
    (((le_max_right _ _).trans (le_max_right _ _)).trans hL_ge)
  change A₀.card = A.card at hAcard
  rw [hAcard] at hfin
  dsimp only [ε] at hcoup
  linarith only [hcoup, hfin]

set_option maxHeartbeats 2100000 in
theorem Conjectures.EdgePublic.TothJointBridgesEndPieces : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∀ m : ℕ, ∃ C b : ℝ, 0 < C ∧ 1 < b ∧ ∀ β : ℝ, b ≤ β →

let X := (Fin d → ℤ)
let E := X × Fin d
let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (bells : E → Ω → Finset ℝ),
let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
  ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
(∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
(∀ e s t, Measurable (count e s t)) →
(∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
  (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
  (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
  (μ {ω | ∀ i, count (edge i) (a i) (b i) ω = k i}).toReal =
    ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
let quiet := fun (ω : Ω) (x : X) (s t : ℝ) =>
  ∀ e, touches e x → ∀ u ∈ bells e ω, s < u → u < t → False
let step := fun (ω : Ω) (p r : ℝ × X) =>
  p.1 < r.1 ∧ quiet ω p.2 p.1 r.1 ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))

∀ π : ℝ → Ω → Equiv.Perm X,
(∀ t x, Measurable (fun ω => π t ω x)) →
(∀ t : ℝ, 0 ≤ t → t ≤ β →
 μ {ω | ¬ (∀ x y, π t ω x = y ↔
   (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0,x) (a,y) ∧
    ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
let orbit := fun ω n (x : X) => Nat.iterate (π β ω : X → X) n x
let hit := fun ω (T : Finset X) x y (j : ℕ) =>
  0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x

let Dir := Fin d × Bool
∀ (Ξ : Type) [MeasurableSpace Ξ] (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
 (N : Dir → ℝ → Ξ → ℕ),
(∀ i, Measurable (N i 0)) → (∀ i t, Measurable (N i t)) →
(∀ i ξ, N i 0 ξ = 0) → (∀ i ξ, Monotone (fun t => N i t ξ)) →
(∀ (n : ℕ) (e : Fin n → Dir) (a b : Fin n → ℝ) (k : Fin n → ℕ),
 (∀ i, 0 ≤ a i ∧ a i < b i) →
 (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
 (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
 ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)) →
let rw := fun (x : X) ξ t i => x i + (N (i,true) t ξ : ℤ) - N (i,false) t ξ
let G := fun (x y : X) => ∑' i : ℕ, (ν {ξ | rw x ξ (((i:ℝ)+1)*β) = y}).toReal

let s := (d:ℝ)/2
let δ := (s-1)/(4*s*((m:ℝ)+3))
let κ := δ*min 1 (s-1)/8
let h := β^(1-δ)
∀ (r : ℕ) (T : Finset X) (a b : Fin r → X), T.card = m →
 Function.Injective a → Function.Injective b → (∀ i, a i ∈ T ∧ b i ∈ T) →
let J := Fin r → ℕ
let Y := Fin r → ℚ → X
let time := fun (j : J) i => ((j i:ℝ)+1)*β
let phase := fun (j : J) i (q : ℚ) => max 0 (min (time j i) (q:ℝ))
let actual := fun (ω : Ω) (j : J) i q =>
 let t := phase j i q
 let k := ⌊t/β⌋₊
 π (t-k*β) ω (orbit ω k (a i))
let graph := fun (ω : Ω) (j : J) =>
 (∀ i, hit ω T (a i) (b i) (j i+1)) ∧
 (∀ x ∈ T, x ∉ Set.range a → ∀ k : ℕ, 0 < k → orbit ω k x ∉ T)
let left := fun ω i => π h ω (a i)
let right := fun ω i (t : ℝ) => π (β-t) ω ((π β ω).symm (b i))
let mid := fun j i => time j i-2*h
let wt := fun (j : J) => ∏ i, (ν {ξ | rw (a i) ξ (time j i) = b i}).toReal
∀ (ρ : J → Ω → MeasureTheory.Measure Y),
(∀ j ω, MeasureTheory.IsProbabilityMeasure (ρ j ω)) →
(∀ j B, MeasurableSet B → Measurable (fun ω => ρ j ω B)) →
(∀ j ω (F : Fin r → Finset ℚ) (z : Y),
 (ρ j ω {y | ∀ i, ∀ q ∈ F i, y i q = z i q}).toReal =
  ∏ i, let walk := fun ξ => rw (left ω i) ξ
       let ends := fun ξ => walk ξ (mid j i) = right ω i h
       (ν {ξ | ends ξ ∧ ∀ q ∈ F i,
          let t := phase j i q
          (if t ≤ h then π t ω (a i) else if time j i-h ≤ t
           then right ω i (time j i-t) else walk ξ (t-h)) = z i q}).toReal /
       (ν {ξ | ends ξ}).toReal) →
∀ B : Set (J × Y), MeasurableSet B →
 |(μ {ω | ∃ j, graph ω j ∧ (j,actual ω j) ∈ B}).toReal -
  ∑' j : J, wt j * MeasureTheory.integral μ
    (fun ω => (ρ j ω {y | (j,y) ∈ B}).toReal)| ≤ C*β^(-((r:ℝ)*s)-κ))) := by
  intro d hd3 m
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨2, 2, by norm_num, by norm_num, ?_⟩
    intro β hβ X E tip touches Ω _ μ _ bells count _ _ _ quiet step π _ _ orbit hit free
      Dir Ξ _ ν _ N_p _ _ _ _ _ rw G s δ κ h r T a b hTm _ _ habT
      J Y time phase actual graph left right mid wt ρ hρ_prob _ _ B _
    have hT_emp : T = ∅ := Finset.card_eq_zero.mp hTm
    have hr0 : r = 0 := by
      by_contra hne
      have := (habT ⟨0, Nat.pos_of_ne_zero hne⟩).1
      rw [hT_emp] at this; exact Finset.notMem_empty _ this
    subst hr0
    let j₀ : J := Fin.elim0
    let y₀ : Y := Fin.elim0
    have hJ_uniq : ∀ j : J, j = j₀ := fun j => Subsingleton.elim j j₀
    have hY_uniq : ∀ y : Y, y = y₀ := fun y => Subsingleton.elim y y₀
    have hwt0 : wt j₀ = 1 := by simp [wt]
    have hβpos : 0 < β := by linarith
    by_cases hmem : (j₀, y₀) ∈ B
    · have hreal : {ω | ∃ j, graph ω j ∧ (j, actual ω j) ∈ B} = Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        refine ⟨j₀, ⟨fun i => i.elim0, fun x hx => (hT_emp ▸ hx |> Finset.notMem_empty x).elim⟩, ?_⟩
        rw [hY_uniq (actual ω j₀)]; exact hmem
      have href : (∑' j : J, wt j * ∫ ω, (ρ j ω {y | (j, y) ∈ B}).toReal ∂μ) = 1 := by
        rw [tsum_eq_single j₀ (fun j hne => (hne (hJ_uniq j)).elim), hwt0, one_mul]
        have hslice : {y : Y | (j₀, y) ∈ B} = Set.univ := by
          ext y; simp [hY_uniq y, hmem]
        rw [hslice]
        have hprob : ∀ ω, (ρ j₀ ω Set.univ).toReal = 1 := fun ω => by
          have := hρ_prob j₀ ω; simp
        simp_rw [hprob]; simp
      rw [hreal, href, measure_univ, ENNReal.toReal_one, sub_self, abs_zero]
      positivity
    · have hreal : {ω | ∃ j, graph ω j ∧ (j, actual ω j) ∈ B} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨j, _, hjB⟩
        rw [hJ_uniq j, hY_uniq (actual ω j₀)] at hjB; exact hmem hjB
      have href : (∑' j : J, wt j * ∫ ω, (ρ j ω {y | (j, y) ∈ B}).toReal ∂μ) = 0 := by
        rw [tsum_eq_single j₀ (fun j hne => (hne (hJ_uniq j)).elim)]
        have hslice : {y : Y | (j₀, y) ∈ B} = ∅ := by
          ext y; simp [hY_uniq y, hmem]
        rw [hslice]; simp
      rw [hreal, href, measure_empty, ENNReal.toReal_zero, sub_self, abs_zero]
      positivity
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hd : 0 < d := by omega
    have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    let s₀ : ℝ := (d : ℝ) / 2
    let δ₀ : ℝ := (s₀ - 1) / (4 * s₀ * ((m : ℝ) + 3))
    let κ₀ : ℝ := δ₀ * min 1 (s₀ - 1) / 8
    have hs_gt1 : 1 < s₀ := by dsimp only [s₀]; linarith
    have hδ_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
    have hδ_le : δ₀ ≤ 1 / 12 := by
      dsimp only [δ₀]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith only [hs_gt1, hm_nn]
    have hκ_pos : 0 < κ₀ := by
      have : 0 < min (1 : ℝ) (s₀ - 1) := lt_min zero_lt_one (by linarith)
      dsimp only [κ₀]; positivity
    have hκ_lt_s : κ₀ < s₀ := by
      have hmin1 : min (1 : ℝ) (s₀ - 1) ≤ 1 := min_le_left _ _
      dsimp only [κ₀]; nlinarith only [hδ_le, hδ_pos, hmin1, hs_gt1]
    have hκ_le_halfδ : κ₀ ≤ δ₀ / 2 := by
      have hmin1 : min (1 : ℝ) (s₀ - 1) ≤ 1 := min_le_left _ _
      dsimp only [κ₀]; nlinarith only [hδ_pos, hmin1]
    have hκ_le_qtrδ : κ₀ ≤ δ₀ * (s₀ - 1) / 4 := by
      have hmin2 : min (1 : ℝ) (s₀ - 1) ≤ s₀ - 1 := min_le_right _ _
      dsimp only [κ₀]; nlinarith only [hs_gt1, hδ_pos, hmin2]
    -- Collect all toolkit constants depending ONLY on `(d, m)`!
    obtain ⟨bt, B₀, C₁, _, hC₁, hBoot⟩ := TothJBE.torus_bootstrap_and_eq18 hd3
    obtain ⟨A₀_rw, C_rw, hA0rw, hCrw, hRwNash_all⟩ := TothJBE.rwSegBox_pointwise_nash hd3
    obtain ⟨C_D4, hCD4, hFinD4⟩ := TothJBE.finite_torus_D4_bound hd3 m hm1 bt (by positivity : 0 < 2 * C₁) hA0rw hCrw
    let C_seam : ℝ := (max 1 (C₁ * ((m + 2 : ℝ) ^ 2))) ^ (m + 2)
    have hCseam_pos : 0 < C_seam := by dsimp only [C_seam]; positivity
    obtain ⟨C_trunc, hCtrunc, hProdTrunc⟩ := TothJBE.prod_green_trunc_err hd3 m hm1
    obtain ⟨C_sh, b_sh, hCsh, _, hShiftL1⟩ := TothJBE.multitime_shift_L1_bound hd3 m hm1
    obtain ⟨C_real, b_real, hCreal, _, hRealBad⟩ := TothJBE.real_bad_contact_bound hd3 m hm1 bt hC₁
    obtain ⟨C_ref, b_ref, A₀_2p, hCref, _, _, hRefBad⟩ := TothJBE.ref_bad_contact_bound hd3 m hm1
    let C : ℝ := (2 * C_D4 + C_trunc) * (2 : ℝ) ^ (s₀ - 1) +
      2 * (m : ℝ) * C_seam + C_sh + C_real + C_ref + 1
    let b : ℝ := max (max (max B₀ 100) (max b_sh (max b_real b_ref)))
      (max (bt.fc.p₀_sp ^ (-(10 : ℝ) / 9))
        (max ((max 4 (2 * (m : ℝ) + 2)) ^ (4 / δ₀)) ((4 : ℝ) ^ (1 / δ₀))))
    have hCpos : 0 < C := by dsimp only [C]; positivity
    have hb1 : 1 < b := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 100)
      (((le_max_right B₀ 100).trans (le_max_left _ _)).trans (le_max_left _ _))
    refine ⟨C, b, hCpos, hb1, ?_⟩
    intro β hβ_b X E tip touches Ω _ μ _ bells count hbells_ran hcount_m hcount_law
      quiet step π hπm hπdef orbit hit free Dir Ξ _ ν _ N_p _ hNm hN0 hNmono hNlaw
      rw G s δ κ h r T a b_pt hTm ha_inj hb_inj habT
      J Y time phase actual graph left right mid wt ρ hρ_prob hρ_m hρ_cyl B hBm
    change 1 < s at hs_gt1
    change 0 < δ at hδ_pos
    change δ ≤ 1 / 12 at hδ_le
    change κ < s at hκ_lt_s
    change κ ≤ δ / 2 at hκ_le_halfδ
    change κ ≤ δ * (s - 1) / 4 at hκ_le_qtrδ
    -- Unpack lower bounds on `β`
    have hβ_B0 : B₀ ≤ β := (((le_max_left B₀ 100).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ_b
    have hβ_100 : 100 ≤ β := (((le_max_right B₀ 100).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ_b
    have hβ_bsh : b_sh ≤ β := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ_b
    have hβ_breal : b_real ≤ β :=
      ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ_b
    have hβ_bref : b_ref ≤ β :=
      ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ_b
    have hβ1 : 1 ≤ β := by linarith
    have hβpos : 0 < β := by linarith
    have hp_le : β ^ (-(9 : ℝ) / 10) ≤ bt.fc.p₀_sp := by
      have hbp : bt.fc.p₀_sp ^ (-(10 : ℝ) / 9) ≤ β :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hβ_b
      have h1 := (Real.rpow_le_rpow_iff_of_neg hβpos
        (Real.rpow_pos_of_pos bt.fc.hp₀_pos _) (by norm_num : (-(9 : ℝ) / 10) < 0)).mpr hbp
      rw [← Real.rpow_mul bt.fc.hp₀_pos.le] at h1
      have hexp : (-(10 : ℝ) / 9) * (-(9 : ℝ) / 10) = 1 := by norm_num
      rw [hexp, Real.rpow_one] at h1; exact h1
    have hβδ4_ge : max 4 (2 * (m : ℝ) + 2) ≤ β ^ (δ / 4) := by
      have h1 : (max 4 (2 * (m : ℝ) + 2)) ^ (4 / δ) ≤ β :=
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ_b
      have h2 := Real.rpow_le_rpow (by positivity) h1 (show 0 ≤ δ / 4 by positivity)
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ max 4 (2 * (m : ℝ) + 2))] at h2
      have hexp : (4 / δ) * (δ / 4) = 1 := by
        rw [div_mul_div_comm, mul_comm (4 : ℝ), div_self (by positivity)]
      rw [hexp, Real.rpow_one] at h2; exact h2
    have h4h_le_β : 4 * h ≤ β := by
      have h1 : (4 : ℝ) ^ (1 / δ) ≤ β :=
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ_b
      have h2 := Real.rpow_le_rpow (by positivity) h1 hδ_pos.le
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), one_div_mul_cancel hδ_pos.ne', Real.rpow_one] at h2
      have hmul : β ^ (1 - δ) * β ^ δ = β := by rw [← Real.rpow_add hβpos]; simp
      have h4le : 4 * h ≤ β ^ (1 - δ) * β ^ δ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hβpos.le _)
      exact h4le.trans_eq hmul
    have hh_ge2 : 2 ≤ h := by
      have h1 : (2 : ℝ) ≤ (100 : ℝ) ^ (1 - δ) := by
        have h100 : (2 : ℝ) ≤ (100 : ℝ) ^ ((1 : ℝ) / 4) := by
          have : (2 : ℝ) ^ (4 : ℝ) ≤ 100 := by norm_num
          have hpow := Real.rpow_le_rpow (by norm_num) this (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hpow; norm_num at hpow; exact hpow
        exact h100.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hδ_le]))
      exact h1.trans (Real.rpow_le_rpow (by norm_num) hβ_100 (by linarith only [hδ_le]))
    have hh_pos : 0 < h := by linarith
    obtain ⟨L₀, _, hBootL⟩ := hBoot hβ1 hβ_B0
    -- Handle `r = 0` separately using `seam_return_set_bound`!
    by_cases hr0 : r = 0
    · subst hr0
      let j₀ : J := Fin.elim0
      let y₀ : Y := Fin.elim0
      have hJ_uniq : ∀ j : J, j = j₀ := fun j => Subsingleton.elim j j₀
      have hY_uniq : ∀ y : Y, y = y₀ := fun y => Subsingleton.elim y y₀
      have hwt0 : wt j₀ = 1 := by simp [wt]
      by_cases hmem : (j₀, y₀) ∈ B
      · have hreal : {ω | ∃ j, graph ω j ∧ (j, actual ω j) ∈ B} =
            {ω | ∀ x ∈ T, ∀ k : ℕ, 0 < k → orbit ω k x ∉ T} := by
          ext ω; simp only [Set.mem_ofPred_eq, graph]
          constructor
          · rintro ⟨j, ⟨_, hno⟩, _⟩ x hx k hk
            exact hno x hx (by simp) k hk
          · intro hno
            refine ⟨j₀, ⟨fun i => i.elim0, fun x hx _ k hk => hno x hx k hk⟩, ?_⟩
            rw [hY_uniq (actual ω j₀)]; exact hmem
        have href : (∑' j : J, wt j * ∫ ω, (ρ j ω {y | (j, y) ∈ B}).toReal ∂μ) = 1 := by
          rw [tsum_eq_single j₀ (fun j hne => (hne (hJ_uniq j)).elim), hwt0, one_mul]
          have hslice : {y : Y | (j₀, y) ∈ B} = Set.univ := by ext y; simp [hY_uniq y, hmem]
          rw [hslice]
          have hprob : ∀ ω, (ρ j₀ ω Set.univ).toReal = 1 := fun ω => by
            have := hρ_prob j₀ ω; simp
          simp_rw [hprob]; simp
        have hGm : MeasurableSet {ω | ∀ x ∈ T, ∀ k : ℕ, 0 < k → orbit ω k x ∉ T} := by
          have heq : {ω | ∀ x ∈ T, ∀ k : ℕ, 0 < k → orbit ω k x ∉ T} =
              ⋂ x ∈ T, ⋂ k : ℕ, ((fun ω => orbit ω (k + 1) x) ⁻¹' (T : Set X)ᶜ) := by
            ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff,
              Finset.mem_coe]
            exact ⟨fun h x hx k => h x hx (k + 1) (Nat.succ_pos k),
              fun h x hx k hk => by cases k with | zero => omega | succ k => exact h x hx k⟩
          rw [heq]
          refine Finset.measurableSet_biInter T fun x _ => MeasurableSet.iInter fun k => ?_
          have hm_orb : ∀ n y, Measurable (fun ω => orbit ω n y) := by
            intro n; induction n with
            | zero => intro y; exact measurable_const
            | succ n ih =>
              intro y
              have hrew : (fun ω => orbit ω (n + 1) y) = fun ω => π β ω (orbit ω n y) := by
                funext ω; exact Function.iterate_succ_apply' (π β ω : X → X) n y
              rw [hrew]
              refine measurable_to_countable' fun z => ?_
              have hpre : (fun ω => π β ω (orbit ω n y)) ⁻¹' {z} =
                  ⋃ w : X, ((fun ω => orbit ω n y) ⁻¹' {w}) ∩ ((fun ω => π β ω w) ⁻¹' {z}) := by
                ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
                exact ⟨fun h => ⟨orbit ω n y, rfl, h⟩, fun ⟨w, hw, h⟩ => hw ▸ h⟩
              rw [hpre]
              exact MeasurableSet.iUnion fun w =>
                ((ih y) (MeasurableSet.singleton w)).inter ((hπm β w) (MeasurableSet.singleton z))
          exact (hm_orb (k + 1) x) (T.measurableSet.compl)
        rw [hreal, href]
        have hcompl : 1 - (μ {ω | ∀ x ∈ T, ∀ k : ℕ, 0 < k → orbit ω k x ∉ T}).toReal =
            (μ {ω | ∃ x ∈ T, ∃ k : ℕ, 0 < k ∧ orbit ω k x ∈ T}).toReal := by
          have hce : ({ω | ∀ x ∈ T, ∀ k : ℕ, 0 < k → orbit ω k x ∉ T} : Set Ω)ᶜ =
              {ω | ∃ x ∈ T, ∃ k : ℕ, 0 < k ∧ orbit ω k x ∈ T} := by
            ext ω; simp
          rw [← hce, measure_compl hGm (measure_ne_top μ _), measure_univ,
            ENNReal.toReal_sub_of_le ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
              ENNReal.one_ne_top, ENNReal.toReal_one]
        have hle1 : (μ {ω | ∀ x ∈ T, ∀ k : ℕ, 0 < k → orbit ω k x ∉ T}).toReal ≤ 1 :=
          (ENNReal.toReal_mono ENNReal.one_ne_top
            ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)).trans_eq ENNReal.toReal_one
        rw [abs_sub_comm, abs_of_nonneg (by linarith), hcompl]
        -- Union bound over `x ∈ T` using `seam_return_set_bound` on `{x}`
        have hsub_u : {ω | ∃ x ∈ T, ∃ k : ℕ, 0 < k ∧ orbit ω k x ∈ T} ⊆
            ⋃ x ∈ T, {ω | ∃ j : X → ℕ, ∀ x' ∈ ({x} : Finset X), ∃ y ∈ T, hit ω T x' y (j x')} := by
          intro ω ⟨x, hxT, k, hk0, hkx⟩
          refine Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hxT, ?_⟩⟩
          let kmin := Nat.find (⟨k, hk0, hkx⟩ : ∃ n, 0 < n ∧ orbit ω n x ∈ T)
          have hkmin_spec := Nat.find_spec (⟨k, hk0, hkx⟩ : ∃ n, 0 < n ∧ orbit ω n x ∈ T)
          refine ⟨fun _ => kmin, fun x' hx' => ?_⟩
          rw [Finset.mem_singleton.mp hx']
          refine ⟨orbit ω kmin x, hkmin_spec.2, hkmin_spec.1, rfl, fun k' hk'0 hk'lt hmem' => ?_⟩
          exact Nat.find_min (⟨k, hk0, hkx⟩ : ∃ n, 0 < n ∧ orbit ω n x ∈ T) hk'lt ⟨hk'0, hmem'⟩
        have hmu_u : (μ {ω | ∃ x ∈ T, ∃ k : ℕ, 0 < k ∧ orbit ω k x ∈ T}).toReal ≤
            ∑ x ∈ T, (μ {ω | ∃ j : X → ℕ, ∀ x' ∈ ({x} : Finset X), ∃ y ∈ T, hit ω T x' y (j x')}).toReal := by
          have h1 := (measure_mono (μ := μ) hsub_u).trans (measure_biUnion_finset_le T _)
          have h2 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top μ _) h1
          rwa [ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _)] at h2
        have hper_x : ∀ x ∈ T,
            (μ {ω | ∃ j : X → ℕ, ∀ x' ∈ ({x} : Finset X), ∃ y ∈ T, hit ω T x' y (j x')}).toReal ≤
              2 * C_seam * β ^ (-κ) := by
          intro x hx
          have hb := seam_return_set_bound hd3 hm1 hβ1 bt hC₁ hBootL Ω μ bells hbells_ran hcount_m
            hcount_law π hπdef T {x} hTm (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)
          simp only [Finset.card_singleton, Nat.cast_one, one_mul] at hb
          exact hb.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hβ1 (neg_le_neg hκ_lt_s.le)) (by positivity))
        calc (μ {ω | ∃ x ∈ T, ∃ k : ℕ, 0 < k ∧ orbit ω k x ∈ T}).toReal
            ≤ ∑ _ ∈ T, 2 * C_seam * β ^ (-κ) := hmu_u.trans (Finset.sum_le_sum hper_x)
          _ = 2 * (m : ℝ) * C_seam * β ^ (-κ) := by rw [Finset.sum_const, hTm, nsmul_eq_mul]; ring
          _ ≤ C * β ^ (-((0 : ℕ) * s) - κ) := by
              simp only [Nat.cast_zero, zero_mul, neg_zero, zero_sub]
              exact mul_le_mul_of_nonneg_right (by
                have hh : 0 ≤ (2 * C_D4 + C_trunc) * (2 : ℝ) ^ (s₀ - 1) := by positivity
                dsimp only [C]
                linarith only [hh, hCsh, hCreal, hCref])
                (Real.rpow_nonneg hβpos.le _)
      · have hreal : {ω | ∃ j, graph ω j ∧ (j, actual ω j) ∈ B} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨j, _, hjB⟩; rw [hJ_uniq j, hY_uniq (actual ω j₀)] at hjB; exact hmem hjB
        have href : (∑' j : J, wt j * ∫ ω, (ρ j ω {y | (j, y) ∈ B}).toReal ∂μ) = 0 := by
          rw [tsum_eq_single j₀ (fun j hne => (hne (hJ_uniq j)).elim)]
          have hslice : {y : Y | (j₀, y) ∈ B} = ∅ := by ext y; simp [hY_uniq y, hmem]
          rw [hslice]; simp
        rw [hreal, href, measure_empty, ENNReal.toReal_zero, sub_self, abs_zero]
        positivity
    -- ============================================================================
    -- MAIN CASE: `1 ≤ r ≤ m`
    -- ============================================================================
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    let A : Finset X := Finset.univ.image a
    have hA_sub_T : A ⊆ T := by
      intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (habT i).1
    have hAcard : A.card = r := by
      rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin]
    have hrm : r ≤ m := by rw [← hAcard, ← hTm]; exact Finset.card_le_card hA_sub_T
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    -- `wt` kernel formula, nonnegativity, and summability
    have hwt_ker : ∀ j : J, wt j = ∏ i : Fin r, TothGreen.kernel (((j i : ℝ) + 1) * β) (fun k => b_pt i k - a i k) := by
      intro j; apply Finset.prod_congr rfl; intro i _
      exact TothJBE.rw_prob_eq_kernel Ξ ν N_p hNm hN0 hNlaw (a i) (b_pt i) (t := ((j i : ℝ) + 1) * β) (by positivity)
    have hwt_nn : ∀ j : J, 0 ≤ wt j := fun j => by
      rw [hwt_ker]; exact Finset.prod_nonneg fun i _ => TothJBE.kernel_nonneg (by positivity) _
    have hwt_sum : Summable wt := by
      have h1 := TothJBE.summable_pi_prod_fin
        (fun (i : Fin r) (k : ℕ) => TothGreen.kernel (((k : ℝ) + 1) * β) (fun dir => b_pt i dir - a i dir))
        (fun i k => TothJBE.kernel_nonneg (by positivity) _)
        (fun i => summable_kernel_nat hd3 hβ1 _)
      exact h1.congr fun j => (hwt_ker j).symm
    have hwt_tsum : (∑' j : J, wt j) = ∏ i : Fin r, G (a i) (b_pt i) := by
      have h1 := TothJBE.tsum_pi_prod_fin
        (fun (i : Fin r) (k : ℕ) => TothGreen.kernel (((k : ℝ) + 1) * β) (fun dir => b_pt i dir - a i dir))
        (fun i k => TothJBE.kernel_nonneg (by positivity) _)
        (fun i => summable_kernel_nat hd3 hβ1 _)
      rw [show (∑' j : J, wt j) = ∑' j : J, ∏ i : Fin r,
          TothGreen.kernel (((j i : ℝ) + 1) * β) (fun dir => b_pt i dir - a i dir) from tsum_congr hwt_ker, h1]
      apply Finset.prod_congr rfl; intro i _
      apply tsum_congr; intro k
      exact (TothJBE.rw_prob_eq_kernel Ξ ν N_p hNm hN0 hNlaw (a i) (b_pt i) (t := ((k : ℝ) + 1) * β) (by positivity)).symm
    -- Step 1: Reduce arbitrary `MeasurableSet B` to finite cylinders `(Q, S_fin)` via `tv_bound_of_fin_cylinders`!
    let μ₁ := TothJBE.realMeasure μ (β := β) π T a b_pt
    let μ₂ := TothJBE.refMeasure μ wt ρ hρ_m
    have : IsFiniteMeasure μ₁ := TothJBE.isFiniteMeasure_realMeasure μ (β := β) π hπm T a b_pt (fun i => (habT i).2)
    have : IsFiniteMeasure μ₂ := TothJBE.isFiniteMeasure_refMeasure μ wt hwt_nn hwt_sum ρ hρ_prob hρ_m
    have hreal_B := TothJBE.realMeasure_apply μ (β := β) π hπm T a b_pt (fun i => (habT i).2) B hBm
    have href_B := TothJBE.refMeasure_toReal μ wt hwt_nn hwt_sum ρ hρ_prob hρ_m B hBm
    rw [← hreal_B, ← href_B]
    refine TothJBE.tv_bound_of_fin_cylinders μ₁ μ₂ ?_ B hBm
    intro Q S_fin
    have hSm : MeasurableSet (TothJBE.pathProjQ (d := d) (r := r) Q ⁻¹' (S_fin : Set (J × (Fin r → ↥Q → X)))) :=
      S_fin.finite_toSet.measurableSet.preimage (TothJBE.measurable_pathProjQ (d := d) (r := r) Q)
    rw [TothJBE.realMeasure_apply μ (β := β) π hπm T a b_pt (fun i => (habT i).2) _ hSm,
      TothJBE.refMeasure_toReal μ wt hwt_nn hwt_sum ρ hρ_prob hρ_m _ hSm]
    -- Setup truncation `N_ent = ⌊β^(δ/4)⌋₊` and split `S_fin = S_trunc ∪ S_tail`
    let N_ent : ℕ := Nat.floor (β ^ (δ / 4))
    have hm_le_Nent : m ≤ N_ent := Nat.le_floor (le_trans
      (show (m : ℝ) ≤ 2 * (m : ℝ) + 2 by linarith only [Nat.cast_nonneg (α := ℝ) m])
      ((le_max_right _ _).trans hβδ4_ge))
    have hNe1 : 1 ≤ N_ent := le_trans hm1 hm_le_Nent
    have hN_le : (N_ent : ℝ) ≤ β ^ (δ / 4) := Nat.floor_le (by positivity)
    have hN_ge_half : β ^ (δ / 4) / 2 ≤ (N_ent : ℝ) := by
      have hge4 : (4 : ℝ) ≤ β ^ (δ / 4) := (le_max_left _ _).trans hβδ4_ge
      have hlt := Nat.lt_floor_add_one (β ^ (δ / 4))
      linarith only [hge4, hlt]
    have hNent_rpow : (N_ent : ℝ) ^ (1 - s) ≤ (2 : ℝ) ^ (s - 1) * β ^ (-κ) := by
      have h1 : (N_ent : ℝ) ^ (1 - s) ≤ (β ^ (δ / 4) / 2) ^ (1 - s) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hN_ge_half (sub_nonpos.mpr hs_gt1.le)
      have h2 : (β ^ (δ / 4) / 2) ^ (1 - s) = (2 : ℝ) ^ (s - 1) * β ^ (-(δ * (s - 1) / 4)) := by
        rw [Real.div_rpow (Real.rpow_nonneg hβpos.le _) (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul hβpos.le]
        rw [div_eq_mul_inv _ ((2 : ℝ) ^ (1 - s)), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        have he1 : -(1 - s) = s - 1 := by ring
        have he2 : (δ / 4) * (1 - s) = -(δ * (s - 1) / 4) := by ring
        rw [he1, he2, mul_comm]
      have h3 : β ^ (-(δ * (s - 1) / 4)) ≤ β ^ (-κ) :=
        Real.rpow_le_rpow_of_exponent_le hβ1 (neg_le_neg hκ_le_qtrδ)
      calc (N_ent : ℝ) ^ (1 - s) ≤ (2 : ℝ) ^ (s - 1) * β ^ (-(δ * (s - 1) / 4)) := h1.trans_eq h2
        _ ≤ (2 : ℝ) ^ (s - 1) * β ^ (-κ) := mul_le_mul_of_nonneg_left h3 (by positivity)
    let J_trunc : Finset J :=
      (Fintype.piFinset fun _ : Fin r => Finset.range N_ent).filter
        (fun j => ∑ i : Fin r, (j i + 1) ≤ N_ent)
    let S_trunc : Finset (J × (Fin r → ↥Q → X)) := S_fin.filter fun p => p.1 ∈ J_trunc
    let graph0 : Ω → J → Prop := fun ω j => ∀ i : Fin r, hit ω T (a i) (b_pt i) (j i + 1)
    let w_end : J → Ω → ℝ := fun j ω =>
      ∏ i : Fin r, (ν {ξ | rw (left ω i) ξ (mid j i) = right ω i h}).toReal
    -- Step 2a: Real tail bound (comparing `S_fin` to `S_trunc` under `graph`)
    have hReal_tail :
        |(μ {ω | ∃ j, graph ω j ∧ TothJBE.pathProjQ (d := d) (r := r) Q (j, actual ω j) ∈ (S_fin : Set (J × (Fin r → ↥Q → X)))}).toReal -
         (μ {ω | ∃ j, graph ω j ∧ (j, fun i (q : ↥Q) => actual ω j i q.1) ∈ S_trunc}).toReal| ≤
        2 * C_D4 * (2 : ℝ) ^ (s - 1) * β ^ (-((r : ℝ) * s) - κ) := by
      let E_all : Set Ω := {ω | ∃ j, graph ω j ∧ TothJBE.pathProjQ (d := d) (r := r) Q (j, actual ω j) ∈ (S_fin : Set (J × (Fin r → ↥Q → X)))}
      let E_tr : Set Ω := {ω | ∃ j, graph ω j ∧ (j, fun i (q : ↥Q) => actual ω j i q.1) ∈ S_trunc}
      let E_d4 : Set Ω := {ω | ∃ j : X → ℕ, (∀ x ∈ A, ∃ y ∈ T, hit ω T x y (j x)) ∧ N_ent < ∑ x ∈ A, j x}
      have hsub_tr : E_tr ⊆ E_all := fun ω ⟨j, hg, hmem⟩ => ⟨j, hg, (Finset.mem_filter.mp hmem).1⟩
      have hsub_d4 : E_all ⊆ E_tr ∪ E_d4 := by
        intro ω ⟨j, hg, hmemS⟩
        by_cases hjtr : j ∈ J_trunc
        · exact Or.inl ⟨j, hg, Finset.mem_filter.mpr ⟨hmemS, hjtr⟩⟩
        · right
          have hgt : N_ent < ∑ i : Fin r, (j i + 1) := by
            by_contra hle; push Not at hle; apply hjtr
            refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, hle⟩
            have := (Finset.single_le_sum (f := fun i' : Fin r => j i' + 1) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ i)).trans hle
            omega
          let eA : Fin r ≃ ↥A := Equiv.ofBijective
            (fun i => ⟨a i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
            ⟨fun i₁ i₂ h => ha_inj (congrArg Subtype.val h),
             fun ⟨x, hx⟩ => by obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx; exact ⟨i, Subtype.ext hi⟩⟩
          refine ⟨fun x => if hx : x ∈ A then j (eA.symm ⟨x, hx⟩) + 1 else 0, ?_, ?_⟩
          · intro x hx
            simp only [dite_eq_left hx]
            let i := eA.symm ⟨x, hx⟩
            have hxi : a i = x := congrArg Subtype.val (Equiv.apply_symm_apply eA ⟨x, hx⟩)
            refine ⟨b_pt i, (habT i).2, ?_⟩
            have hhit := hg.1 i
            rw [hxi] at hhit
            exact hhit
          · have hsum_eq : (∑ x ∈ A, if hx : x ∈ A then j (eA.symm ⟨x, hx⟩) + 1 else 0) =
                ∑ i : Fin r, (j i + 1) := by
              rw [← Finset.sum_coe_sort A, ← eA.sum_comp]
              apply Finset.sum_congr rfl; intro i _
              rw [dite_eq_left (eA i).2]
              exact congrArg (fun q => j q + 1) (eA.symm_apply_apply i)
            rw [hsum_eq]; exact hgt
      have hle1 : (μ E_tr).toReal ≤ (μ E_all).toReal :=
        ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (μ := μ) hsub_tr)
      have hle2 : (μ E_all).toReal ≤ (μ E_tr).toReal + (μ E_d4).toReal := by
        have h1 := (measure_mono (μ := μ) hsub_d4).trans (measure_union_le _ _)
        have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) h1
        rwa [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at h2
      have hd4 := d4_entropy_tail_bound hd3 hm1 hβ1 bt hC₁ hCD4 hRwNash_all hFinD4 hp_le hBootL
        Ω μ bells hbells_ran hcount_m hcount_law π hπdef T A hTm hA_sub_T hAne N_ent hm_le_Nent hN_le
      rw [hAcard] at hd4
      rw [abs_of_nonneg (sub_nonneg.mpr hle1)]
      calc (μ E_all).toReal - (μ E_tr).toReal ≤ (μ E_d4).toReal := by linarith only [hle2]
        _ ≤ 2 * C_D4 * β ^ (-((r : ℝ) * s)) * (N_ent : ℝ) ^ (1 - s) := hd4
        _ ≤ 2 * C_D4 * β ^ (-((r : ℝ) * s)) * ((2 : ℝ) ^ (s - 1) * β ^ (-κ)) :=
            mul_le_mul_of_nonneg_left hNent_rpow (by positivity)
        _ = 2 * C_D4 * (2 : ℝ) ^ (s - 1) * β ^ (-((r : ℝ) * s) - κ) := by
            rw [sub_eq_add_neg (-((r : ℝ) * s)) κ, Real.rpow_add hβpos]; ring
    -- Step 2b: Reference tail bound (comparing `∑' j` on `S_fin` to `∑ j ∈ J_trunc` on `S_trunc`)
    have hRef_tail :
        |(∑' j : J, wt j * ∫ ω, (ρ j ω {y | (j, y) ∈ TothJBE.pathProjQ (d := d) (r := r) Q ⁻¹' (S_fin : Set (J × (Fin r → ↥Q → X)))}).toReal ∂μ) -
         (∑ j ∈ J_trunc, wt j * ∫ ω, (ρ j ω {y | (j, fun i (q : ↥Q) => y i q.1) ∈ S_trunc}).toReal ∂μ)| ≤
        C_trunc * (2 : ℝ) ^ (s - 1) * β ^ (-((r : ℝ) * s) - κ) := by
      let f : J → ℝ := fun j => wt j * ∫ ω, (ρ j ω {y | (j, y) ∈ TothJBE.pathProjQ (d := d) (r := r) Q ⁻¹' (S_fin : Set (J × (Fin r → ↥Q → X)))}).toReal ∂μ
      have hf_nn : ∀ j, 0 ≤ f j := fun j => mul_nonneg (hwt_nn j) (integral_nonneg fun _ => ENNReal.toReal_nonneg)
      have hf_le_wt : ∀ j, f j ≤ wt j := fun j => by
        refine mul_le_of_le_one_right (hwt_nn j) ?_
        have hslice_m : MeasurableSet {y : Y | (j, y) ∈ TothJBE.pathProjQ (d := d) (r := r) Q ⁻¹' (S_fin : Set (J × (Fin r → ↥Q → X)))} :=
          hSm.preimage (show Measurable (fun y : Y => (j, y)) from measurable_const.prodMk measurable_id)
        have hint : Integrable (fun ω => (ρ j ω {y | (j, y) ∈ TothJBE.pathProjQ (d := d) (r := r) Q ⁻¹' (S_fin : Set (J × (Fin r → ↥Q → X)))}).toReal) μ :=
          Integrable.of_bound ((hρ_m j _ hslice_m).ennreal_toReal).aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun ω => by
              have := hρ_prob j ω
              rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
              exact (ENNReal.toReal_mono ENNReal.one_ne_top
                ((measure_mono (μ := ρ j ω) (Set.subset_univ _)).trans_eq measure_univ)).trans_eq ENNReal.toReal_one)
        calc ∫ ω, (ρ j ω {y | (j, y) ∈ TothJBE.pathProjQ (d := d) (r := r) Q ⁻¹' (S_fin : Set (J × (Fin r → ↥Q → X)))}).toReal ∂μ
            ≤ ∫ _ : Ω, (1 : ℝ) ∂μ := integral_mono hint (integrable_const 1) fun ω => by
                have := hρ_prob j ω
                exact (ENNReal.toReal_mono ENNReal.one_ne_top
                  ((measure_mono (μ := ρ j ω) (Set.subset_univ _)).trans_eq measure_univ)).trans_eq ENNReal.toReal_one
          _ = 1 := by simp
      have hf_sum : Summable f := hwt_sum.of_nonneg_of_le hf_nn hf_le_wt
      have htr_eq : (∑ j ∈ J_trunc, wt j * ∫ ω, (ρ j ω {y | (j, fun i (q : ↥Q) => y i q.1) ∈ S_trunc}).toReal ∂μ) =
          ∑ j ∈ J_trunc, f j := by
        apply Finset.sum_congr rfl; intro j hj
        have he : {y : Y | (j, fun i (q : ↥Q) => y i q.1) ∈ S_trunc} =
            {y : Y | (j, y) ∈ TothJBE.pathProjQ (d := d) (r := r) Q ⁻¹' (S_fin : Set (J × (Fin r → ↥Q → X)))} := by
          ext y; simp [S_trunc, TothJBE.pathProjQ, hj]
        unfold f; rw [he]
      rw [htr_eq]
      have hle_wt_tail : |(∑' j : J, f j) - ∑ j ∈ J_trunc, f j| ≤
          (∑' j : J, wt j) - ∑ j ∈ J_trunc, wt j := by
        have hsub : ∀ a b : ℝ, a + b - a = b := fun a b => by ring
        rw [← hf_sum.sum_add_tsum_compl (s := J_trunc), ← hwt_sum.sum_add_tsum_compl (s := J_trunc),
          hsub, hsub]
        rw [abs_of_nonneg (tsum_nonneg (fun j : ↥((J_trunc : Set J)ᶜ) => hf_nn j.1))]
        exact (hf_sum.subtype _).tsum_le_tsum (fun j => hf_le_wt j.1) (hwt_sum.subtype _)
      -- Relate `(∑' j, wt j) - ∑ j ∈ J_trunc, wt j` to `prod_green_trunc_err`
      let eA : Fin r ≃ ↥A := Equiv.ofBijective
        (fun i => ⟨a i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
        ⟨fun i₁ i₂ h => ha_inj (congrArg Subtype.val h),
         fun ⟨x, hx⟩ => by obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx; exact ⟨i, Subtype.ext hi⟩⟩
      let φ : X → X := fun x => if hx : x ∈ A then b_pt (eA.symm ⟨x, hx⟩) else 0
      have hφ_a : ∀ i : Fin r, φ (a i) = b_pt i := fun i => by
        dsimp only [φ]; rw [dite_eq_left (show a i ∈ A from (eA i).2)]
        have : eA.symm (eA i) = i := Equiv.symm_apply_apply eA i
        exact congrArg b_pt this
      have heA (i : Fin r) : (eA i).1 = a i := rfl
      have hGprod : (∑' j : J, wt j) = ∏ x ∈ A, ∑' k : ℕ, TothGreen.kernel (((k : ℝ) + 1) * β) (fun dir => φ x dir - x dir) := by
        rw [hwt_tsum, ← Finset.prod_coe_sort A, ← eA.prod_comp]
        apply Finset.prod_congr rfl; intro i _
        simp only [heA, hφ_a]
        apply tsum_congr; intro k
        exact TothJBE.rw_prob_eq_kernel Ξ ν N_p hNm hN0 hNlaw (a i) (b_pt i) (t := ((k : ℝ) + 1) * β) (by positivity)
      have hJsum : (∑ j ∈ J_trunc, wt j) =
          ∑ jA ∈ TothJBE.lapTuples A N_ent,
            ∏ x : ↥A, TothGreen.kernel ((jA x : ℝ) * β) (fun dir => φ x.1 dir - x.1 dir) := by
        refine Finset.sum_bij (fun j _ => fun x : ↥A => j (eA.symm x) + 1) ?_ ?_ ?_ ?_
        · intro j hj
          have hsum := (Finset.mem_filter.mp hj).2
          rw [TothJBE.mem_lapTuples]
          refine ⟨fun x => ⟨Nat.succ_pos _, (Finset.single_le_sum (f := fun i => j i + 1)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (eA.symm x))).trans hsum⟩, ?_⟩
          rw [← eA.sum_comp]; simpa using hsum
        · intro j₁ _ j₂ _ heq; funext i
          have := congrFun heq (eA i); simp at this; omega
        · intro jA hjA
          have ⟨hpos, hsum⟩ := TothJBE.mem_lapTuples.mp hjA
          refine ⟨fun i => jA (eA i) - 1, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, ?_⟩
            · have ⟨h1, h2⟩ := hpos (eA i); omega
            · have hrew : (∑ i : Fin r, (jA (eA i) - 1 + 1)) = ∑ x : ↥A, jA x := by
                rw [← eA.sum_comp]; apply Finset.sum_congr rfl; intro i _; have := (hpos (eA i)).1; omega
              rw [hrew]; exact hsum
          · funext x; have := (hpos x).1; simp; omega
        · intro j _
          rw [hwt_ker, ← eA.prod_comp]
          apply Finset.prod_congr rfl; intro i _
          simp only [Equiv.symm_apply_apply, heA, hφ_a, Nat.cast_add, Nat.cast_one]
      have htr_err := (hProdTrunc hβ1 A φ hAne (by omega) N_ent hm_le_Nent).2
      rw [hAcard] at htr_err
      calc |(∑' j : J, f j) - ∑ j ∈ J_trunc, f j|
          ≤ (∑' j : J, wt j) - ∑ j ∈ J_trunc, wt j := hle_wt_tail
        _ ≤ C_trunc * β ^ (-((r : ℝ) * s)) * (N_ent : ℝ) ^ (1 - s) := by rwa [← hGprod, ← hJsum] at htr_err
        _ ≤ C_trunc * β ^ (-((r : ℝ) * s)) * ((2 : ℝ) ^ (s - 1) * β ^ (-κ)) :=
            mul_le_mul_of_nonneg_left hNent_rpow (by positivity)
        _ = C_trunc * (2 : ℝ) ^ (s - 1) * β ^ (-((r : ℝ) * s) - κ) := by
            rw [sub_eq_add_neg (-((r : ℝ) * s)) κ, Real.rpow_add hβpos]; ring
    -- Step 3: Drop `∀ x ∈ T, x ∉ Set.range a → ∀ k > 0, orbit ω k x ∉ T` (`graph` → `graph0`)
    have hDrop_extra :
        |(μ {ω | ∃ j, graph ω j ∧ (j, fun i (q : ↥Q) => actual ω j i q.1) ∈ S_trunc}).toReal -
         (μ {ω | ∃ j, graph0 ω j ∧ (j, fun i (q : ↥Q) => actual ω j i q.1) ∈ S_trunc}).toReal| ≤
        2 * (m : ℝ) * C_seam * β ^ (-((r : ℝ) * s) - κ) := by
      let E_g : Set Ω := {ω | ∃ j, graph ω j ∧ (j, fun i (q : ↥Q) => actual ω j i q.1) ∈ S_trunc}
      let E_g0 : Set Ω := {ω | ∃ j, graph0 ω j ∧ (j, fun i (q : ↥Q) => actual ω j i q.1) ∈ S_trunc}
      let E_ex : X → Set Ω := fun x₀ =>
        {ω | ∃ j : X → ℕ, ∀ x ∈ insert x₀ A, ∃ y ∈ T, hit ω T x y (j x)}
      have hsub1 : E_g ⊆ E_g0 := fun ω ⟨j, hg, hmem⟩ => ⟨j, hg.1, hmem⟩
      have hsub2 : E_g0 ⊆ E_g ∪ ⋃ x₀ ∈ T \ A, E_ex x₀ := by
        intro ω ⟨j, hg0, hmem⟩
        by_cases hno : ∀ x ∈ T, x ∉ Set.range a → ∀ k : ℕ, 0 < k → orbit ω k x ∉ T
        · exact Or.inl ⟨j, ⟨hg0, hno⟩, hmem⟩
        · right
          push Not at hno
          obtain ⟨x₀, hx₀T, hx₀na, k, hk0, hkx⟩ := hno
          have hx₀_sdiff : x₀ ∈ T \ A := Finset.mem_sdiff.mpr ⟨hx₀T, fun hxA => by
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hxA; exact hx₀na ⟨i, hi⟩⟩
          refine Set.mem_iUnion.mpr ⟨x₀, Set.mem_iUnion.mpr ⟨hx₀_sdiff, ?_⟩⟩
          let kmin := Nat.find (⟨k, hk0, hkx⟩ : ∃ n, 0 < n ∧ orbit ω n x₀ ∈ T)
          have hkmin_spec := Nat.find_spec (⟨k, hk0, hkx⟩ : ∃ n, 0 < n ∧ orbit ω n x₀ ∈ T)
          let eA : Fin r ≃ ↥A := Equiv.ofBijective
            (fun i => ⟨a i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
            ⟨fun i₁ i₂ h => ha_inj (congrArg Subtype.val h),
             fun ⟨x, hx⟩ => by obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx; exact ⟨i, Subtype.ext hi⟩⟩
          refine ⟨fun x => if x = x₀ then kmin else if hx : x ∈ A then j (eA.symm ⟨x, hx⟩) + 1 else 0, ?_⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with hxx | hxA
          · subst x
            simp only
            refine ⟨orbit ω kmin x₀, hkmin_spec.2, hkmin_spec.1, rfl, fun k' hk'0 hk'lt hmem' => ?_⟩
            exact Nat.find_min (⟨k, hk0, hkx⟩ : ∃ n, 0 < n ∧ orbit ω n x₀ ∈ T) hk'lt ⟨hk'0, hmem'⟩
          · have hne : x ≠ x₀ := fun heq => by
              subst heq; exact (Finset.mem_sdiff.mp hx₀_sdiff).2 hxA
            simp only [ite_eq_right hne, dite_eq_left hxA]
            let i := eA.symm ⟨x, hxA⟩
            have hxi : a i = x := congrArg Subtype.val (Equiv.apply_symm_apply eA ⟨x, hxA⟩)
            refine ⟨b_pt i, (habT i).2, ?_⟩
            have hhit := hg0 i
            rw [hxi] at hhit
            exact hhit
      have hle1 : (μ E_g).toReal ≤ (μ E_g0).toReal :=
        ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (μ := μ) hsub1)
      have hle2 : (μ E_g0).toReal ≤ (μ E_g).toReal + ∑ x₀ ∈ T \ A, (μ (E_ex x₀)).toReal := by
        have h1 := (measure_mono (μ := μ) hsub2).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_biUnion_finset_le (T \ A) E_ex)))
        have hnt : (∑ x₀ ∈ T \ A, μ (E_ex x₀)) ≠ ⊤ :=
          ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top μ _
        have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, hnt⟩) h1
        rw [ENNReal.toReal_add (measure_ne_top μ _) hnt,
          ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _)] at h2
        exact h2
      have hper_x0 : ∀ x₀ ∈ T \ A, (μ (E_ex x₀)).toReal ≤ 2 * C_seam * β ^ (-((r : ℝ) * s) - κ) := by
        intro x₀ hx₀
        have ⟨hx₀T, hx₀nA⟩ := Finset.mem_sdiff.mp hx₀
        have hb := seam_return_set_bound hd3 hm1 hβ1 bt hC₁ hBootL Ω μ bells hbells_ran hcount_m
          hcount_law π hπdef T (insert x₀ A) hTm (Finset.insert_subset_iff.mpr ⟨hx₀T, hA_sub_T⟩)
          (Finset.insert_nonempty x₀ A)
        rw [Finset.card_insert_of_notMem hx₀nA, hAcard] at hb
        rw [Nat.cast_add, Nat.cast_one] at hb
        exact hb.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hβ1 (by change -(((r : ℝ) + 1) * s) ≤ -((r : ℝ) * s) - κ; linarith only [hκ_lt_s])) (by positivity))
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle1)]
      have hcard_sd : ((T \ A).card : ℝ) ≤ (m : ℝ) := by
        rw [← hTm]; exact_mod_cast Finset.card_le_card Finset.sdiff_subset
      calc (μ E_g0).toReal - (μ E_g).toReal
          ≤ ∑ x₀ ∈ T \ A, (μ (E_ex x₀)).toReal := by linarith only [hle2]
        _ ≤ ∑ _ ∈ T \ A, 2 * C_seam * β ^ (-((r : ℝ) * s) - κ) := Finset.sum_le_sum hper_x0
        _ = ((T \ A).card : ℝ) * (2 * C_seam * β ^ (-((r : ℝ) * s) - κ)) := by simp
        _ ≤ (m : ℝ) * (2 * C_seam * β ^ (-((r : ℝ) * s) - κ)) :=
            mul_le_mul_of_nonneg_right hcard_sd (by positivity)
        _ = 2 * (m : ℝ) * C_seam * β ^ (-((r : ℝ) * s) - κ) := by ring
    -- Step 4: L¹ end-piece shift (`wt j` → `w_end j ω` on `J_trunc`)
    have hShift :
        |(∑ j ∈ J_trunc, wt j * ∫ ω, (ρ j ω {y | (j, fun i (q : ↥Q) => y i q.1) ∈ S_trunc}).toReal ∂μ) -
         (∑ j ∈ J_trunc, ∫ ω, w_end j ω * (ρ j ω {y | (j, fun i (q : ↥Q) => y i q.1) ∈ S_trunc}).toReal ∂μ)| ≤
        C_sh * β ^ (-((r : ℝ) * s) - κ) := by
      have hper_j : ∀ j ∈ J_trunc,
          |wt j * ∫ ω, (ρ j ω {y | (j, fun i (q : ↥Q) => y i q.1) ∈ S_trunc}).toReal ∂μ -
           ∫ ω, w_end j ω * (ρ j ω {y | (j, fun i (q : ↥Q) => y i q.1) ∈ S_trunc}).toReal ∂μ| ≤
          ∫ ω, |wt j - w_end j ω| ∂μ := by
        intro j _
        let g : Ω → ℝ := fun ω => (ρ j ω {y | (j, fun i (q : ↥Q) => y i q.1) ∈ S_trunc}).toReal
        have hslice_m : MeasurableSet {y : Y | (j, fun i (q : ↥Q) => y i q.1) ∈ S_trunc} :=
          S_trunc.finite_toSet.measurableSet.preimage
            ((TothJBE.measurable_pathProjQ (d := d) (r := r) Q).comp
              (show Measurable (fun y : Y => (j, y)) from measurable_const.prodMk measurable_id))
        have hgm : Measurable g := (hρ_m j _ hslice_m).ennreal_toReal
        have hg_b : ∀ ω, 0 ≤ g ω ∧ g ω ≤ 1 := fun ω => by
          have := hρ_prob j ω
          exact ⟨ENNReal.toReal_nonneg, (ENNReal.toReal_mono ENNReal.one_ne_top
            ((measure_mono (μ := ρ j ω) (Set.subset_univ _)).trans_eq measure_univ)).trans_eq ENNReal.toReal_one⟩
        have hwend_eq : ∀ ω, w_end j ω = ∏ i : Fin r,
            TothGreen.kernel (mid j i) (fun k => right ω i h k - left ω i k) := fun ω => by
          apply Finset.prod_congr rfl; intro i _
          have hmid_pos : 0 < mid j i := by
            have : (1 : ℝ) ≤ (j i : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) (j i)]
            dsimp only [mid, time]; nlinarith only [this, hβpos, h4h_le_β, hh_pos]
          exact TothJBE.rw_prob_eq_kernel Ξ ν N_p hNm hN0 hNlaw (left ω i) (right ω i h) hmid_pos
        have hwend_m : Measurable (w_end j) := by
          have heq : w_end j = fun ω => ∏ i : Fin r,
              TothGreen.kernel (mid j i) (fun k => right ω i h k - left ω i k) := funext hwend_eq
          rw [heq]
          refine Finset.measurable_prod Finset.univ fun i _ => ?_
          have hpair : Measurable (fun ω => (left ω i, right ω i h)) :=
            (hπm h (a i)).prodMk (TothJBE.measurable_right_eval π hπm β h (b_pt i))
          let g := fun p : X × X => TothGreen.kernel (mid j i) (fun k => p.2 k - p.1 k)
          have hg : Measurable (g ∘ (fun ω => (left ω i, right ω i h))) :=
            (measurable_of_countable g).comp hpair
          exact hg
        have hwend_b : ∀ ω, |w_end j ω| ≤ 1 := fun ω => by
          have hmid_nn : ∀ i : Fin r, 0 ≤ mid j i := fun i => by
            have : (1 : ℝ) ≤ (j i : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) (j i)]
            dsimp only [mid, time]; nlinarith only [this, hβpos, h4h_le_β, hh_pos]
          rw [hwend_eq, abs_of_nonneg (Finset.prod_nonneg fun i _ => TothJBE.kernel_nonneg (hmid_nn i) _)]
          exact Finset.prod_le_one₀ (fun i _ => TothJBE.kernel_nonneg (hmid_nn i) _)
            (fun i _ => TothJBE.kernel_le_one (hmid_nn i) _)
        have hwt_b : |wt j| ≤ 1 := by
          rw [hwt_ker, abs_of_nonneg (Finset.prod_nonneg fun i _ => TothJBE.kernel_nonneg (by positivity) _)]
          exact Finset.prod_le_one₀ (fun i _ => TothJBE.kernel_nonneg (by positivity) _)
            (fun i _ => TothJBE.kernel_le_one (by positivity) _)
        have hint1 : Integrable (fun ω => wt j * g ω) μ :=
          Integrable.of_bound (measurable_const.mul hgm).aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun ω => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_b ω).1]
              exact (mul_le_of_le_one_right (abs_nonneg _) (hg_b ω).2).trans hwt_b)
        have hint2 : Integrable (fun ω => w_end j ω * g ω) μ :=
          Integrable.of_bound (hwend_m.mul hgm).aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun ω => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_b ω).1]
              exact (mul_le_of_le_one_right (abs_nonneg _) (hg_b ω).2).trans (hwend_b ω))
        have hint_abs : Integrable (fun ω => |wt j - w_end j ω|) μ :=
          Integrable.of_bound (measurable_const.sub hwend_m).abs.aestronglyMeasurable 2
            (Filter.Eventually.of_forall fun ω => by
              rw [Real.norm_eq_abs, abs_abs]
              exact (abs_sub _ _).trans (by linarith only [hwt_b, hwend_b ω]))
        rw [← integral_const_mul, ← integral_sub hint1 hint2]
        refine (abs_integral_le_integral_abs).trans ?_
        refine integral_mono (hint1.sub hint2).abs hint_abs fun ω => ?_
        rw [show wt j * g ω - w_end j ω * g ω = (wt j - w_end j ω) * g ω by ring,
          abs_mul, abs_of_nonneg (hg_b ω).1]
        exact mul_le_of_le_one_right (abs_nonneg _) (hg_b ω).2
      have hL1 := hShiftL1 hβ_bsh Ω μ bells hbells_ran hcount_m hcount_law π hπm hπdef
        Ξ ν N_p hNm hN0 hNmono hNlaw hr1 hrm a b_pt ha_inj
      have hsqrt_le : Real.sqrt (h / β) ≤ β ^ (-κ) := by
        have heq : h / β = β ^ (-δ) := by
          dsimp only [h]
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hβpos]; congr 1; ring
        rw [heq, Real.sqrt_eq_rpow, ← Real.rpow_mul hβpos.le]
        exact Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hκ_le_halfδ])
      rw [← Finset.sum_sub_distrib]
      calc |∑ j ∈ J_trunc, (wt j * ∫ ω, (ρ j ω {y | (j, fun i (q : ↥Q) => y i q.1) ∈ S_trunc}).toReal ∂μ -
              ∫ ω, w_end j ω * (ρ j ω {y | (j, fun i (q : ↥Q) => y i q.1) ∈ S_trunc}).toReal ∂μ)|
          ≤ ∑ j ∈ J_trunc, |wt j * ∫ ω, (ρ j ω {y | (j, fun i (q : ↥Q) => y i q.1) ∈ S_trunc}).toReal ∂μ -
              ∫ ω, w_end j ω * (ρ j ω {y | (j, fun i (q : ↥Q) => y i q.1) ∈ S_trunc}).toReal ∂μ| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ J_trunc, ∫ ω, |wt j - w_end j ω| ∂μ := Finset.sum_le_sum hper_j
        _ ≤ C_sh * β ^ (-((r : ℝ) * s)) * Real.sqrt (h / β) := hL1
        _ ≤ C_sh * β ^ (-((r : ℝ) * s)) * β ^ (-κ) := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = C_sh * β ^ (-((r : ℝ) * s) - κ) := by rw [sub_eq_add_neg, Real.rpow_add hβpos]; ring
    -- Step 5: Main path-level comparison between `P_real_graph0(S_trunc)` and `P_ref'(S_trunc)`
    have hMain :
        |(μ {ω | ∃ j, graph0 ω j ∧ (j, fun i (q : ↥Q) => actual ω j i q.1) ∈ S_trunc}).toReal -
         (∑ j ∈ J_trunc, ∫ ω, w_end j ω * (ρ j ω {y | (j, fun i (q : ↥Q) => y i q.1) ∈ S_trunc}).toReal ∂μ)| ≤
        (C_real + C_ref) * β ^ (-((r : ℝ) * s) - κ) := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hS_tr_prop : ∀ p ∈ S_trunc, ∑ i : Fin r, (p.1 i + 1) ≤ N_ent :=
        fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2).2
      obtain ⟨L_path, _, hPath_L⟩ :=
        TothJBE.multitime_path_disc_coupling hd3 hr1 hβpos hh_pos h4h_le_β N_ent hNe1
          Ω μ bells hbells_ran hcount_m hcount_law π hπm hπdef
          Ξ ν N_p hNm hN0 hNmono hNlaw T a b_pt ha_inj hb_inj habT
          ρ hρ_prob hρ_m hρ_cyl Q S_trunc hS_tr_prop (show 0 < ε / 2 by positivity)
      let q : ℝ := min (1 / 2) (β ^ (-(((m + 7 : ℕ) * d + 4 : ℕ) : ℝ)))
      have hq0 : 0 < q := lt_min (by norm_num) (Real.rpow_pos_of_pos hβpos _)
      have hq1 : q < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hq_le : q ≤ β ^ (-(((m + 7 : ℕ) * d + 4 : ℕ) : ℝ)) := min_le_right _ _
      have hNe_pos : (0 : ℝ) < (N_ent : ℝ) := Nat.cast_pos.mpr hNe1
      let L_exp_ref : ℝ := 4 * Real.sqrt ((N_ent : ℝ) * β) *
        Real.log (1 + 8 * (d : ℝ) * Real.exp 1 * ((N_ent : ℝ) * β) ^ s)
      let L_2p : ℝ := ((4 * (max (Nat.ceil A₀_2p) (2 * Nat.ceil (5 * (d : ℝ) * β)) + 5) + 4 : ℕ) : ℝ)
      let L_req : ℝ := max (max (max L_path L₀) (max (1 / q) (β ^ d / q)))
        (max (max (100 * (2 * (max bt.A₀_all bt.C_prop * β) + 1)) L_2p)
             (max (4 * Real.sqrt ((N_ent : ℝ) * β) + 1) (L_exp_ref + 1)))
      let kL : ℕ := max 2 (Nat.ceil L_req)
      let L : ℕ := 2 * kL
      have hLpos : 0 < L := by dsimp only [L, kL]; omega
      have : NeZero L := ⟨hLpos.ne'⟩
      have hLeven : Even L := ⟨kL, by omega⟩
      have hL4 : 4 ≤ L := by dsimp only [L, kL]; omega
      have hL_ge : L_req ≤ (L : ℝ) := by
        have h1 : L_req ≤ (kL : ℝ) :=
          (Nat.le_ceil L_req).trans (by exact_mod_cast le_max_right 2 (Nat.ceil L_req))
        exact h1.trans (by exact_mod_cast (show kL ≤ 2 * kL by omega))
      have h1q : 1 / (L : ℝ) ≤ q := by
        have hle : 1 / q ≤ (L : ℝ) :=
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hL_ge
        rw [div_le_iff₀ (Nat.cast_pos.mpr hLpos)]; linarith only [(div_le_iff₀ hq0).mp hle]
      obtain ⟨hT0_card, hA0_card, hA0_sub_T0, hφ0_inj, hφ0_T0, N_path, _, hPath_N⟩ :=
        hPath_L hLeven hL4 ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL_ge)
      let N_rw_ref : ℝ := 16 * (d : ℝ) * ((N_ent : ℝ) * β) * β * ((N_ent : ℝ) * β) ^ s
      let N_req : ℝ := max (max N_path (max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d)))
        (max (max (16 * (d : ℝ) * β ^ 3) (12 * β)) (N_rw_ref + 1))
      let kN : ℕ := max 1 (Nat.ceil N_req)
      let N : ℕ := 6 * kN
      have hNposN : 0 < N := by dsimp only [N, kN]; omega
      have hN6 : 6 ∣ N := ⟨kN, rfl⟩
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNposN
      have hN_ge : N_req ≤ (N : ℝ) := by
        have h1 : N_req ≤ (kN : ℝ) :=
          (Nat.le_ceil N_req).trans (by exact_mod_cast le_max_right 1 (Nat.ceil N_req))
        exact h1.trans (by exact_mod_cast (show kN ≤ 6 * kN by omega))
      obtain ⟨hrh2, h4rh, P_disc, hReal_coup, hRef_coup⟩ :=
        hPath_N hNposN ((le_max_left _ _).trans (le_max_left _ _) |>.trans hN_ge)
      let r_h : ℕ := Nat.floor (h * (N : ℝ) / β)
      let h_disc : ℝ := (r_h : ℝ) * (β / (N : ℝ))
      have hh_disc_le : h_disc ≤ h := by
        have hfl : (r_h : ℝ) ≤ h * (N : ℝ) / β := Nat.floor_le (by positivity)
        calc h_disc ≤ (h * (N : ℝ) / β) * (β / (N : ℝ)) := mul_le_mul_of_nonneg_right hfl (by positivity)
          _ = h := by field_simp [hβpos.ne', hNpos.ne']
      have hh_disc_ge : h / 2 ≤ h_disc := by
        have hfl : h * (N : ℝ) / β - 1 ≤ (r_h : ℝ) := by
          have := Nat.lt_floor_add_one (h * (N : ℝ) / β); linarith only [this]
        have h12β : 12 * β ≤ (N : ℝ) :=
          (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hN_ge
        have hβN : β / (N : ℝ) ≤ 1 := by rw [div_le_one hNpos]; linarith only [h12β, hβpos]
        have hge' : h - β / (N : ℝ) ≤ h_disc := by
          calc h - β / (N : ℝ) = (h * (N : ℝ) / β - 1) * (β / (N : ℝ)) := by
                field_simp [hβpos.ne', hNpos.ne']
            _ ≤ h_disc := mul_le_mul_of_nonneg_right hfl (by positivity)
        linarith only [hge', hβN, hh_ge2]
      let T₀ : Finset (TothJBE.Tor d L) := T.image (TothJBE.redT (L := L))
      let A₀ : Finset (TothJBE.Tor d L) := (Finset.univ.image a).image (TothJBE.redT (L := L))
      let φ₀ : TothJBE.Tor d L → TothJBE.Tor d L := fun u =>
        if hx : ∃ i : Fin r, TothJBE.redT (L := L) (a i) = u then
          TothJBE.redT (L := L) (b_pt (Classical.choose hx)) else u
      have hAne0 : A₀.Nonempty := Finset.card_pos.mp (lt_of_lt_of_eq hr1 hA0_card.symm)
      have hT0m : T₀.card ≤ m := (hT0_card.trans hTm).le
      -- Discrete triangle inequality via `abs_realPath_sub_refPath_le`
      have hDisc_tv := TothJBE.abs_realPath_sub_refPath_le hLeven hd hNposN hβpos
        (show 1 ≤ r_h by omega) (show 2 * r_h ≤ N by omega) T₀ A₀ φ₀ hφ0_T0 N_ent P_disc
      -- Apply `real_bad_contact_bound`
      obtain ⟨hBoot_all, hEq18, _⟩ := hBootL hLeven hNposN hN6
        ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL_ge)
        (((le_max_right _ _).trans (le_max_left _ _)).trans hN_ge) hq0 hq1 h1q
      have hReal_b := hRealBad hLeven hNposN hN6 hβ_breal
        hh_disc_ge (hh_disc_le.trans (by linarith only [hh_pos] : h ≤ 2 * h))
        hq0 hq1 hq_le
        (((le_max_right _ _).trans (le_max_left _ _)).trans hN_ge)
        ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hN_ge)
        hp_le
        ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL_ge)
        ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hL_ge)
        hBoot_all hEq18 (show 1 ≤ r_h by omega) (show 2 * r_h ≤ N by omega)
        rfl hNe1 hN_le T₀ A₀ φ₀ hT0m hA0_sub_T0 hAne0 hφ0_T0
      rw [hA0_card] at hReal_b
      -- Apply `ref_bad_contact_bound`
      have hL2p_lt : 4 * (max (Nat.ceil A₀_2p) (2 * Nat.ceil (5 * (d : ℝ) * β)) + 5) < L := by
        have h1 : L_2p ≤ (L : ℝ) :=
          ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL_ge)
        have h2 : 4 * (max (Nat.ceil A₀_2p) (2 * Nat.ceil (5 * (d : ℝ) * β)) + 5) + 4 ≤ L := by
          exact Nat.cast_le.mp h1
        omega
      have hLtail_le : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ) := by
        have h1 : 4 * Real.sqrt ((N_ent : ℝ) * β) + 1 ≤ (L : ℝ) :=
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
        linarith only [h1]
      have hN_ref_max : max (8 * (d : ℝ) * β) (12 * β) ≤ (N : ℝ) :=
        max_le (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN_ge)
          ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hN_ge)
      have herr_ref : (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
          4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)))) ≤
          ((N_ent : ℝ) * β) ^ (-s) := by
        have hpart1 : (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ))) ≤ ((N_ent : ℝ) * β) ^ (-s) / 2 := by
          have hNrw : N_rw_ref + 1 ≤ (N : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hN_ge
          have hpos_rpow : 0 < ((N_ent : ℝ) * β) ^ s := by positivity
          rw [Real.rpow_neg (by positivity), ← one_div, div_div]
          have hrew : (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ))) =
              (8 * (d : ℝ) * ((N_ent : ℝ) * β) * β) / (N : ℝ) := by ring
          rw [hrew, div_le_div_iff₀ hNpos (by positivity)]
          dsimp only [N_rw_ref] at hNrw; linarith only [hNrw]
        have hpart2 : (d : ℝ) * (4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)))) ≤
            ((N_ent : ℝ) * β) ^ (-s) / 2 := by
          have hLexp : L_exp_ref + 1 ≤ (L : ℝ) :=
            (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
          have hsq_pos : 0 < 4 * Real.sqrt ((N_ent : ℝ) * β) := by positivity
          have harg_pos : 0 < 1 + 8 * (d : ℝ) * Real.exp 1 * ((N_ent : ℝ) * β) ^ s := by positivity
          have hratio : Real.log (1 + 8 * (d : ℝ) * Real.exp 1 * ((N_ent : ℝ) * β) ^ s) ≤
              (L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)) := by
            rw [le_div_iff₀ hsq_pos]
            dsimp only [L_exp_ref] at hLexp; linarith only [hLexp]
          have hexp : Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β))) ≤
              (8 * (d : ℝ) * Real.exp 1 * ((N_ent : ℝ) * β) ^ s)⁻¹ := by
            rw [neg_div, Real.exp_neg]
            have h1 : 8 * (d : ℝ) * Real.exp 1 * ((N_ent : ℝ) * β) ^ s ≤
                Real.exp ((L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β))) := by
              have h2 := (Real.exp_log harg_pos).symm.le.trans (Real.exp_le_exp.mpr hratio)
              linarith only [h2]
            exact inv_anti₀ (by positivity) h1
          have hrew_rhs : ((N_ent : ℝ) * β) ^ (-s) / 2 =
              (d : ℝ) * (4 * Real.exp 1 * (8 * (d : ℝ) * Real.exp 1 * ((N_ent : ℝ) * β) ^ s)⁻¹) := by
            rw [Real.rpow_neg (by positivity)]
            have hd_ne : (d : ℝ) ≠ 0 := by positivity
            have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
            have hp_ne : ((N_ent : ℝ) * β) ^ s ≠ 0 := (Real.rpow_pos_of_pos (by positivity) s).ne'
            field_simp [hd_ne, he_ne, hp_ne]; ring
          rw [hrew_rhs]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity)
        rw [mul_add]; linarith only [hpart1, hpart2]
      have hRef_b := hRefBad hLeven hL4 hNposN hβ_bref
        hh_disc_ge (hh_disc_le.trans (by linarith only [hh_pos] : h ≤ 2 * h))
        hrh2 h4rh rfl hNe1 hN_le hL2p_lt hLtail_le hN_ref_max herr_ref
        T₀ A₀ φ₀ hT0m hA0_sub_T0 hAne0 hφ0_inj hφ0_T0
      rw [hA0_card] at hRef_b
      -- Triangle inequality!
      have htri1 := abs_sub_le
        (μ {ω | ∃ j, graph0 ω j ∧ (j, fun i (q : ↥Q) => actual ω j i q.1) ∈ S_trunc}).toReal
        (TothJBE.edgeProb (L := L) (N := N) (hd := hd) β (fun ωe =>
          ∃ jA, ∃ hjA : jA ∈ TothJBE.lapTuples A₀ N_ent,
            TothJBE.torusWitness hLeven hd T₀ A₀ φ₀ ωe jA ∧
            P_disc jA (TothJBE.realFullPath hLeven hd hNposN r_h (by omega) (by omega) A₀ φ₀ jA
              (fun x => ((TothJBE.mem_lapTuples.mp hjA).1 x).1) ωe)))
        (∑ j ∈ J_trunc, ∫ ω, w_end j ω * (ρ j ω {y | (j, fun i (q : ↥Q) => y i q.1) ∈ S_trunc}).toReal ∂μ)
      have htri2 := abs_sub_le
        (TothJBE.edgeProb (L := L) (N := N) (hd := hd) β (fun ωe =>
          ∃ jA, ∃ hjA : jA ∈ TothJBE.lapTuples A₀ N_ent,
            TothJBE.torusWitness hLeven hd T₀ A₀ φ₀ ωe jA ∧
            P_disc jA (TothJBE.realFullPath hLeven hd hNposN r_h (by omega) (by omega) A₀ φ₀ jA
              (fun x => ((TothJBE.mem_lapTuples.mp hjA).1 x).1) ωe)))
        (∑ jA ∈ TothJBE.lapTuples A₀ N_ent,
          ∑ ωL : TothJBE.EdgeCfg d L N hd, ∑ ωR : TothJBE.EdgeCfg d L N hd,
            ∑ B_mid : TothJBE.MidBits d L N r_h A₀ jA,
              if TothJBE.MatchEnd hLeven hd hNposN r_h (by omega) (by omega) A₀ φ₀ jA ωL ωR B_mid ∧
                 (∀ hjA : jA ∈ TothJBE.lapTuples A₀ N_ent,
                   P_disc jA (TothJBE.refFullPath hLeven hd hNposN r_h (by omega) (by omega) A₀ φ₀ jA
                     (fun x => ((TothJBE.mem_lapTuples.mp hjA).1 x).1) ωL ωR B_mid)) then
                TothJBE.edgeMass β ωL * TothJBE.edgeMass β ωR * TothJBE.midBitMass β r_h A₀ jA B_mid
              else 0)
        (∑ j ∈ J_trunc, ∫ ω, w_end j ω * (ρ j ω {y | (j, fun i (q : ↥Q) => y i q.1) ∈ S_trunc}).toReal ∂μ)
      rw [abs_sub_comm] at hRef_coup
      change _ ≤ C_real * β ^ (-((r : ℝ) * s) - κ) at hReal_b
      change _ ≤ C_ref * β ^ (-((r : ℝ) * s) - κ) at hRef_b
      have hdisc := hDisc_tv.trans (add_le_add hReal_b hRef_b)
      have hsecond := htri2.trans (add_le_add hdisc hRef_coup)
      exact (htri1.trans (add_le_add hReal_coup hsecond)).trans_eq (by ring)
    -- Step 6: Combine all 5 bounds via triangle inequality!
    set P1 := (μ {ω | ∃ j, graph ω j ∧ TothJBE.pathProjQ (d := d) (r := r) Q (j, actual ω j) ∈ (S_fin : Set (J × (Fin r → ↥Q → X)))}).toReal
    set P2 := (μ {ω | ∃ j, graph ω j ∧ (j, fun i (q : ↥Q) => actual ω j i q.1) ∈ S_trunc}).toReal
    set P3 := (μ {ω | ∃ j, graph0 ω j ∧ (j, fun i (q : ↥Q) => actual ω j i q.1) ∈ S_trunc}).toReal
    set P4 := ∑ j ∈ J_trunc, ∫ ω, w_end j ω * (ρ j ω {y | (j, fun i (q : ↥Q) => y i q.1) ∈ S_trunc}).toReal ∂μ
    set P5 := ∑ j ∈ J_trunc, wt j * ∫ ω, (ρ j ω {y | (j, fun i (q : ↥Q) => y i q.1) ∈ S_trunc}).toReal ∂μ
    set P6 := ∑' j : J, wt j * ∫ ω, (ρ j ω {y | (j, y) ∈ TothJBE.pathProjQ (d := d) (r := r) Q ⁻¹' (S_fin : Set (J × (Fin r → ↥Q → X)))}).toReal ∂μ
    have h1 := abs_sub_le P1 P2 P6
    have h2 := abs_sub_le P2 P3 P6
    have h3 := abs_sub_le P3 P4 P6
    have h4 := abs_sub_le P4 P5 P6
    rw [abs_sub_comm P4 P5] at h4
    rw [abs_sub_comm P5 P6] at h4
    have hsum_le :
        (2 * C_D4 * (2 : ℝ) ^ (s - 1) + C_trunc * (2 : ℝ) ^ (s - 1) +
          2 * (m : ℝ) * C_seam + C_sh + (C_real + C_ref)) * β ^ (-((r : ℝ) * s) - κ) ≤
        C * β ^ (-((r : ℝ) * s) - κ) :=
      mul_le_mul_of_nonneg_right (by dsimp only [C, s, s₀]; linarith only [show (0 : ℝ) < 1 by norm_num]) (Real.rpow_nonneg hβpos.le _)
    change |P1 - P6| ≤ C * β ^ (-((r : ℝ) * s) - κ)
    have h46 := h4.trans (add_le_add hShift hRef_tail)
    have h36 := h3.trans (add_le_add hMain h46)
    have h26 := h2.trans (add_le_add hDrop_extra h36)
    exact (h1.trans (add_le_add hReal_tail h26)).trans ((le_of_eq (by ring)).trans hsum_le)
