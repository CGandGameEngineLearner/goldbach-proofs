import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.OrderedRoundProducts

namespace TothOCW

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section

/-! ## Section 3: First-Moment Bound on `∑ aRound` Under Bootstrap Hypothesis -/

/-- Auxiliary: number of `v ∈ boxT x₀ A` within `rhoT v w ≤ R_nb` is at most `(2 * R_nb + 1)^d`. -/
private lemma card_boxT_near_le {d L : ℕ} [NeZero L] {x₀ : Fin d → ℤ} {A : ℝ}
    (hLA : A + 1 < (L : ℝ) / 4) (w : Tor d L) (hw : rhoT w (redT x₀) < (L : ℝ) / 4) (R_nb : ℕ) :
    ((boxT x₀ A).filter (fun v => rhoT w v ≤ (R_nb : ℝ))).card ≤ (2 * R_nb + 1) ^ d := by
  rw [← card_cubeZ (liftT x₀ w) R_nb]
  refine Finset.card_le_card_of_injOn (liftT x₀) ?_ (fun a _ b _ h => liftT_injective x₀ h)
  intro v hv
  have hv1 := (Finset.mem_filter.mp hv).1
  have hv2 := (Finset.mem_filter.mp hv).2
  have hvA : rhoT v (redT x₀) < (L : ℝ) / 4 := lt_of_le_of_lt (Finset.mem_filter.mp hv1).2 (by linarith)
  rw [Finset.mem_coe, mem_cubeZ_iff_rhoZ_le, rhoZ_liftT_eq_rhoT hvA hw, rhoT_symm]
  exact hv2

/-- Alive marginal probability of the round walk at round `r` and site `v`. -/
private noncomputable def probAlive {d L N : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N) (β : ℝ)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) (u : Tor d L) (r : ℕ) (v : Tor d L) : ℝ :=
  ∑ ξ : BitWalk d r, wWalk (pEdge β N) r ξ *
    if (∀ t (ht : t ≤ r), roundWalkPos hL hd hN P ω x₀ A lay ξ u t ht ∈ boxT x₀ A) ∧
      roundWalkPos hL hd hN P ω x₀ A lay ξ u r le_rfl = v then (1 : ℝ) else 0

/-- Marginalize `∑ ξ, wWalk * ∑ r, aRound r X_r` into `∑ r, ∑ v ∈ boxT, probAlive r v * aRound r v`. -/
private lemma sum_aRound_eq_sum_probAlive {d L N : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N) (β : ℝ)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) (u : Tor d L) (R : ℕ) :
    ∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
      ∑ r : Fin R, aRound hL hd hN β P ω x₀ A lay r.val
        (roundWalkPos hL hd hN P ω x₀ A lay ξ u r.val r.isLt.le) =
    ∑ r : Fin R, ∑ v ∈ boxT x₀ A,
      probAlive hL hd hN β P ω x₀ A lay u r.val v * aRound hL hd hN β P ω x₀ A lay r.val v := by
  set p : ℝ := pEdge β N
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r _
  let R₁ : ℕ := r.val
  let R₂ : ℕ := R - r.val
  have hR_eq : R₁ + R₂ = R := by have := r.isLt; dsimp only [R₁, R₂]; omega
  let eW : BitWalk d (R₁ + R₂) ≃ BitWalk d R := Equiv.piCongrLeft (fun _ => BitRound d) (finCongr hR_eq)
  have heW_apply : ∀ (ζ : BitWalk d (R₁ + R₂)) (k : Fin R), eW ζ k = ζ ⟨k.val, by omega⟩ := fun ζ k => by
    dsimp only [eW]; rw [Equiv.piCongrLeft_apply_eq_cast]; rfl
  have heW_wt : ∀ ζ : BitWalk d (R₁ + R₂), wWalk p R (eW ζ) = wWalk p (R₁ + R₂) ζ := fun ζ => by
    unfold wWalk; symm; refine Fintype.prod_equiv (finCongr hR_eq) _ _ (fun k => ?_)
    rw [heW_apply]; rfl
  have heW_pos : ∀ (ζ : BitWalk d (R₁ + R₂)) (t : ℕ) (ht : t ≤ R),
      roundWalkPos hL hd hN P ω x₀ A lay (eW ζ) u t ht =
        roundWalkPos hL hd hN P ω x₀ A lay ζ u t (by omega) := by
    intro ζ t; induction t with
    | zero => intro _; rfl
    | succ t iht => intro ht; dsimp only [roundWalkPos]; rw [heW_apply, iht (by omega)]
  rw [← Fintype.sum_equiv eW _ _ (fun _ => rfl)]
  simp_rw [heW_wt, heW_pos]
  rw [sum_wWalk_append (R₁ := R₁) (R₂ := R₂)]
  have hmarg : ∀ ξ₁ : BitWalk d R₁,
      (∑ ξ₂ : BitWalk d R₂, wWalk p R₂ ξ₂ *
        aRound hL hd hN β P ω x₀ A lay r.val
          (roundWalkPos hL hd hN P ω x₀ A lay (Fin.append ξ₁ ξ₂) u r.val (by dsimp only [R₁]; omega))) =
      aRound hL hd hN β P ω x₀ A lay r.val (roundWalkPos hL hd hN P ω x₀ A lay ξ₁ u R₁ le_rfl) := by
    intro ξ₁
    have hpos : ∀ ξ₂ : BitWalk d R₂,
        roundWalkPos hL hd hN P ω x₀ A lay (Fin.append ξ₁ ξ₂) u r.val (by dsimp only [R₁]; omega) =
        roundWalkPos hL hd hN P ω x₀ A lay ξ₁ u R₁ le_rfl :=
      fun ξ₂ => roundWalkPos_append_left (R₁ := R₁) (R₂ := R₂) hL hd hN P ω x₀ A lay ξ₁ ξ₂ u R₁ le_rfl
    simp_rw [hpos, ← Finset.sum_mul, wWalk_sum_eq_one, one_mul]
  simp_rw [hmarg]
  dsimp only [probAlive]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro ξ₁ _
  simp_rw [mul_assoc]; rw [← Finset.mul_sum]; congr 1
  set xr := roundWalkPos hL hd hN P ω x₀ A lay ξ₁ u R₁ le_rfl
  by_cases hall : ∀ t (ht : t ≤ R₁), roundWalkPos hL hd hN P ω x₀ A lay ξ₁ u t ht ∈ boxT x₀ A
  · have hxr_in : xr ∈ boxT x₀ A := hall R₁ le_rfl
    have hpick : ∀ v ∈ boxT x₀ A,
        (if (∀ t (ht : t ≤ R₁), roundWalkPos hL hd hN P ω x₀ A lay ξ₁ u t ht ∈ boxT x₀ A) ∧ xr = v then (1 : ℝ) else 0) *
          aRound hL hd hN β P ω x₀ A lay r.val v =
        if v = xr then aRound hL hd hN β P ω x₀ A lay r.val xr else 0 := by
      intro v _; by_cases hv : v = xr
      · subst hv; simp [hall]
      · simp [hall, hv, Ne.symm hv]
    rw [Finset.sum_congr rfl hpick, Finset.sum_ite_eq' (boxT x₀ A) xr, if_pos hxr_in]
  · push Not at hall
    obtain ⟨t₀, ht₀, hnot_in⟩ := hall
    have hxr_out : xr ∉ boxT x₀ A := by
      have hstuck : ∀ (t : ℕ) (ht : t ≤ R₁), t₀ ≤ t → roundWalkPos hL hd hN P ω x₀ A lay ξ₁ u t ht ∉ boxT x₀ A := by
        intro t; induction t with
        | zero => intro ht hle; cases Nat.eq_zero_of_le_zero hle; exact hnot_in
        | succ t iht =>
          intro ht hle
          rcases Nat.eq_or_lt_of_le hle with rfl | hlt
          · exact hnot_in
          · have hprev := iht (by omega) (by omega)
            dsimp only [roundWalkPos, stepRound]; rwa [if_neg hprev]
      exact hstuck R₁ le_rfl ht₀
    have hzero : aRound hL hd hN β P ω x₀ A lay r.val xr = 0 := by unfold aRound; rw [if_pos hxr_out]
    rw [hzero]; symm; apply Finset.sum_eq_zero; intro v _
    split_ifs with hc
    · exact absurd (hc.1 t₀ ht₀) hnot_in
    · simp

private lemma cube_of_discrete_radius {d : ℕ} {x y : Fin d → ℤ} {r : ℝ}
    (h : rhoZ x y ≤ r) : x ∈ cubeZ y ⌊r⌋₊ := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi : ‖(x i : ℝ) - (y i : ℝ)‖ ≤ r :=
    (norm_le_pi_norm (fun j => (x j : ℝ) - (y j : ℝ)) i).trans h
  rw [Real.norm_eq_abs] at hi
  have he : (x i - y i).natAbs ≤ ⌊r⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
    exact hi
  rw [Finset.mem_Icc]
  omega

set_option maxHeartbeats 3200000 in
/-- Under `GoodExposureD7` on `A_big = C_A * β^s` (with `A = A_big - 2*d`) and the bootstrap hypothesis
`‖X_r(i) - u(i)‖_{L^P} ≤ K * (β^(1/4) + √(r*β/N))` for all `r ≤ R`, we obtain the uniform first-moment bound
`E[∑_{r < R} aRound r X_r] ≤ C_b * β^(1/16) + C_out * K^P * β^(2*s^2 + 1 - ν * P)`! -/
lemma exp_sum_aRound_le_of_hyp {d L N : ℕ} [NeZero L] (bt : BootToolkit d)
    (hL : Even L) (hN : 0 < N) {β C_A C_d7 : ℝ} (hβ16 : 16 ≤ β) (hCA1 : 1 ≤ C_A) (hCd7 : 0 < C_d7)
    (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (x₀ : Fin d → ℤ)
    (ω : SwCfg d L N bt.hd)
    (hA_nash : bt.A₀_nash ≤ C_A * β ^ ((d : ℝ) / 2))
    (hA_big_ge : 4 * (d : ℝ) + 4 ≤ C_A * β ^ ((d : ℝ) / 2))
    (hLA : 100 * (C_A * β ^ ((d : ℝ) / 2) + 1) ≤ (L : ℝ))
    (hGood : GoodExposureD7 bt hL hN β s₀ T₀ x₀ (C_A * β ^ ((d : ℝ) / 2)) C_d7 ω)
    (dir : Bool) {pMom : ℕ} (hpMom : 1 ≤ pMom) {K : ℝ} (hK : 0 < K)
    {R : ℕ} (hR_time : (R : ℝ) * β / (N : ℝ) ≤ 2 * β ^ ((d : ℝ) / 2))
    (hBoot : ∀ (r₀ : Fin N) (u : Tor d L), u ∈ boxT x₀ (C_A * β ^ ((d : ℝ) / 2) - 2 * (d : ℝ)) →
      u ∉ blockedAtLayer hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀)
        (holeLayerDir dir (cycLayer s₀ (2 * d * r₀.val)) 0) ω →
      ∀ (r : ℕ), r ≤ R → ∀ i : Fin d,
        (∑ ξ : BitWalk d r, wWalk (pEdge β N) r ξ *
          |(liftT x₀ (roundWalkPos hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀) ω x₀
              (C_A * β ^ ((d : ℝ) / 2) - 2 * (d : ℝ)) (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ u r le_rfl) i : ℝ) -
           (liftT x₀ u i : ℝ)| ^ pMom) ^ (1 / (pMom : ℝ)) ≤
        K * (β ^ ((1 : ℝ) / 4) + Real.sqrt ((r : ℝ) * β / (N : ℝ)))) :
    let s : ℝ := (d : ℝ) / 2
    let A_big : ℝ := C_A * β ^ s
    let A : ℝ := A_big - 2 * (d : ℝ)
    let ν : ℝ := 1 / (32 * (d : ℝ))
    let C_in : ℝ := (8 * (d : ℝ) + 1) * (4 * (d : ℝ) + 3) ^ d * (4 * (d : ℝ) + 6) ^ d * C_d7 *
      (4 + bt.C_pt * 2 ^ s * (1 + 1 / (s - 1) + 5 * 2 ^ s))
    let C_out : ℝ := (d : ℝ) * (8 + 5 * C_d7 * (3 * C_A) ^ d)
    ∀ (r₀ : Fin N) (u : Tor d L), u ∈ boxT x₀ A →
      u ∉ blockedAtLayer hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀)
        (holeLayerDir dir (cycLayer s₀ (2 * d * r₀.val)) 0) ω →
      ∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
        ∑ r : Fin R, aRound hL bt.hd hN β (softPins d L N ∪ testPins s₀ T₀) ω x₀ A
          (layDir dir (cycLayer s₀ (2 * d * r₀.val))) r.val
          (roundWalkPos hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀) ω x₀ A
            (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ u r.val r.isLt.le) ≤
        C_in * β ^ ((1 : ℝ) / 16) + C_out * K ^ pMom * β ^ (2 * s ^ 2 + 1 - ν * (pMom : ℝ)) := by
  intro s A_big A ν C_in C_out r₀ u hu hu_nb
  set P := softPins d L N ∪ testPins s₀ T₀
  set s_start := cycLayer s₀ (2 * d * r₀.val)
  set lay := layDir dir s_start
  set p := pEdge β N
  have hd3 : 3 ≤ d := bt.hd3
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hβ1 : 1 ≤ β := by linarith
  have hβ0 : 0 < β := by linarith
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hs_ge : (3 : ℝ) / 2 ≤ s := by dsimp only [s]; linarith
  have hs1 : 1 < s := by linarith
  have hp0 : 0 ≤ p := (pEdge_pos hβ0 hN).le
  have hp1 : p ≤ 1 := pEdge_lt_one.le
  have hp_div : p ≤ β / (N : ℝ) := pEdge_le_div
  have hA_big_pos : 0 < A_big := by dsimp only [A_big]; positivity
  have hA_nn : 0 ≤ A := by dsimp only [A]; linarith
  have hA_lt_L4 : A_big + 2 * (d : ℝ) + 4 < (L : ℝ) / 4 := by linarith
  -- Unit time block size `R_u = ⌊N / β⌋`:
  let R_u : ℕ := Nat.floor ((N : ℝ) / β)
  have hNdiv_ge : 24 ≤ (N : ℝ) / β := by
    rw [le_div_iff₀ hβ0]; nlinarith only [hdR, hN_big, hβ0]
  have hRu_le : (R_u : ℝ) * β ≤ (N : ℝ) := by
    have h1 : (R_u : ℝ) ≤ (N : ℝ) / β := Nat.floor_le (by positivity)
    exact (le_div_iff₀ hβ0).mp h1
  have hRu_ge : (N : ℝ) / (2 * β) ≤ (R_u : ℝ) := by
    have h1 : (N : ℝ) / β - 1 < (R_u : ℝ) := Nat.sub_one_lt_floor _
    have hhalf : (N : ℝ) / (2 * β) = ((N : ℝ) / β) / 2 := by ring
    linarith
  have hRu_ge12 : 12 ≤ R_u := by
    have hhalf : (N : ℝ) / (2 * β) = ((N : ℝ) / β) / 2 := by ring
    have : (12 : ℝ) ≤ (R_u : ℝ) := by linarith
    exact_mod_cast this
  have hRu_pos : 0 < R_u := by omega
  have hRu_p_le : (R_u : ℝ) * p ≤ 1 := by
    calc (R_u : ℝ) * p ≤ (R_u : ℝ) * (β / (N : ℝ)) := mul_le_mul_of_nonneg_left hp_div (Nat.cast_nonneg _)
      _ = ((R_u : ℝ) * β) / (N : ℝ) := by ring
      _ ≤ (N : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hRu_le hN0.le
      _ = 1 := div_self hN0.ne'
  -- Step 1: Marginal probability of being alive at round `r` and at site `v` is independent of suffix bits:
  let pAlive : ℕ → Tor d L → ℝ := probAlive hL bt.hd hN β P ω x₀ A lay u
  have hpAlive_nn : ∀ r v, 0 ≤ pAlive r v := fun r v =>
    Finset.sum_nonneg (fun ξ _ => mul_nonneg (wWalk_nonneg hp0 hp1 r ξ) (by split_ifs <;> norm_num))
  have hpAlive_le1 : ∀ r v, pAlive r v ≤ 1 := fun r v => by
    calc pAlive r v ≤ ∑ ξ : BitWalk d r, wWalk p r ξ * 1 :=
          Finset.sum_le_sum (fun ξ _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (wWalk_nonneg hp0 hp1 r ξ))
      _ = 1 := by simp [wWalk_sum_eq_one]
  -- Nash decay bound on `pAlive r v` for `r ≥ 2` and `r * β / N ≥ 1`:
  have hpAlive_nash : ∀ (r : ℕ), 2 ≤ r → 1 ≤ (r : ℝ) * β / (N : ℝ) →
      ∀ v ∈ boxT x₀ A,
        pAlive r v ≤ bt.C_pt * ((r : ℝ) * β / (N : ℝ)) ^ (-s) := by
    intro r hr2 hrt1 v hv
    by_cases hv_nb : v ∉ blockedAtLayer hL bt.hd hN P (holeLayerDir dir s_start (2 * d * r)) ω
    · have h1 := roundWalk_alive_prob_le_extSegBoxSeq hL bt.hd hN hβ0 P ω x₀
        (A := A) (A_big := A_big) (by dsimp only [A]; linarith) lay r hu v
      have hu_big : u ∈ boxT x₀ A_big := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by linarith [(Finset.mem_filter.mp hu).2, show (0 : ℝ) ≤ 2 * (d : ℝ) by positivity]⟩
      have hv_big : v ∈ boxT x₀ A_big := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by linarith [(Finset.mem_filter.mp hv).2, show (0 : ℝ) ≤ 2 * (d : ℝ) by positivity]⟩
      have h2 := extSegBoxSeq_layDir_nash_le bt hL hN hβ1 hN_big hA_nash hLA s₀ T₀ x₀ ω hGood
        dir r₀ hr2 hrt1 hu_big hv_big hu_nb hv_nb
      have hneg : -(d : ℝ) / 2 = -s := by dsimp only [s]; ring
      rw [hneg] at h2; exact h1.trans h2
    · -- If `v` IS blocked at layer `2*d*r`, then `pAlive r v = 0` by `roundWalkPos_hole_of_alive`!
      have hzero : pAlive r v = 0 := by
        apply Finset.sum_eq_zero; intro ξ _
        have hfalse : ¬ ((∀ t (ht : t ≤ r), roundWalkPos hL bt.hd hN P ω x₀ A lay ξ u t ht ∈ boxT x₀ A) ∧
            roundWalkPos hL bt.hd hN P ω x₀ A lay ξ u r le_rfl = v) := by
          rintro ⟨hall, hend⟩
          have hhole := roundWalkPos_hole_of_alive hL bt.hd hN s₀ T₀ ω x₀ A dir s_start ξ hu_nb r le_rfl
            (fun t ht => hall t (by omega))
          rw [hend] at hhole; exact hv_nb hhole
        simp [hfalse]
      rw [hzero]; have := bt.hC_pt; positivity
  -- Markov tail bound on `pAlive r` outside radius `r_rad`:
  have hpAlive_markov : ∀ (r : ℕ), r ≤ R → ∀ {r_rad : ℝ}, 0 < r_rad →
      (∑ v ∈ (boxT x₀ A).filter (fun v => r_rad < rhoZ (liftT x₀ v) (liftT x₀ u)), pAlive r v) ≤
        (d : ℝ) * (K * (β ^ ((1 : ℝ) / 4) + Real.sqrt ((r : ℝ) * β / (N : ℝ))) / r_rad) ^ pMom := by
    intro r hrR r_rad hrad_pos
    have hsum_eq : ∑ v ∈ (boxT x₀ A).filter (fun v => r_rad < rhoZ (liftT x₀ v) (liftT x₀ u)), pAlive r v =
        ∑ ξ : BitWalk d r, wWalk p r ξ *
          if (∀ t (ht : t ≤ r), roundWalkPos hL bt.hd hN P ω x₀ A lay ξ u t ht ∈ boxT x₀ A) ∧
              r_rad < rhoZ (liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A lay ξ u r le_rfl)) (liftT x₀ u)
          then 1 else 0 := by
      dsimp only [pAlive, probAlive]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro ξ _; rw [← Finset.mul_sum]; congr 1
      set xr := roundWalkPos hL bt.hd hN P ω x₀ A lay ξ u r le_rfl
      by_cases hall : ∀ t (ht : t ≤ r), roundWalkPos hL bt.hd hN P ω x₀ A lay ξ u t ht ∈ boxT x₀ A
      · have hxr_in : xr ∈ boxT x₀ A := hall r le_rfl
        have hpick : ∀ v ∈ (boxT x₀ A).filter (fun v => r_rad < rhoZ (liftT x₀ v) (liftT x₀ u)),
            (if (∀ t (ht : t ≤ r), roundWalkPos hL bt.hd hN P ω x₀ A lay ξ u t ht ∈ boxT x₀ A) ∧ xr = v then (1 : ℝ) else 0) =
            if v = xr then 1 else 0 := by
          intro v _; by_cases hv : v = xr
          · subst hv; simp [hall]
          · simp [hall, hv, Ne.symm hv]
        rw [Finset.sum_congr rfl hpick, Finset.sum_ite_eq']
        by_cases hgt : r_rad < rhoZ (liftT x₀ xr) (liftT x₀ u)
        · simp [hall, hxr_in, hgt]
        · simp [hall, hxr_in, hgt]
      · simp [hall]
    rw [hsum_eq]
    have hpt : ∀ ξ : BitWalk d r,
        (if (∀ t (ht : t ≤ r), roundWalkPos hL bt.hd hN P ω x₀ A lay ξ u t ht ∈ boxT x₀ A) ∧
            r_rad < rhoZ (liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A lay ξ u r le_rfl)) (liftT x₀ u)
          then (1 : ℝ) else 0) ≤
        (∑ i : Fin d, |(liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A lay ξ u r le_rfl) i : ℝ) - (liftT x₀ u i : ℝ)| ^ pMom) /
          r_rad ^ pMom := by
      intro ξ
      split_ifs with hcond
      · rw [one_le_div (pow_pos hrad_pos pMom)]
        exact (pow_le_pow_left₀ hrad_pos.le hcond.2.le pMom).trans
          (rhoZ_pow_le_sum_coord_pow _ _ hpMom)
      · exact div_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) pMom) (pow_nonneg hrad_pos.le pMom)
    calc ∑ ξ : BitWalk d r, wWalk p r ξ * _
        ≤ ∑ ξ : BitWalk d r, wWalk p r ξ *
            ((∑ i : Fin d, |(liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A lay ξ u r le_rfl) i : ℝ) - (liftT x₀ u i : ℝ)| ^ pMom) /
              r_rad ^ pMom) :=
          Finset.sum_le_sum (fun ξ _ => mul_le_mul_of_nonneg_left (hpt ξ) (wWalk_nonneg hp0 hp1 r ξ))
      _ = (∑ i : Fin d, ∑ ξ : BitWalk d r, wWalk p r ξ *
            |(liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A lay ξ u r le_rfl) i : ℝ) - (liftT x₀ u i : ℝ)| ^ pMom) /
          r_rad ^ pMom := by
          rw [Finset.sum_div]; simp_rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]; rw [Finset.sum_comm]
      _ ≤ (∑ _i : Fin d, (K * (β ^ ((1 : ℝ) / 4) + Real.sqrt ((r : ℝ) * β / (N : ℝ)))) ^ pMom) / r_rad ^ pMom := by
          apply div_le_div_of_nonneg_right _ (pow_nonneg hrad_pos.le pMom)
          apply Finset.sum_le_sum; intro i _
          have hb := hBoot r₀ u hu hu_nb r hrR i
          have hnn : 0 ≤ ∑ ξ : BitWalk d r, wWalk p r ξ *
              |(liftT x₀ (roundWalkPos hL bt.hd hN P ω x₀ A lay ξ u r le_rfl) i : ℝ) - (liftT x₀ u i : ℝ)| ^ pMom :=
            Finset.sum_nonneg fun ξ _ => mul_nonneg (wWalk_nonneg hp0 hp1 r ξ) (pow_nonneg (abs_nonneg _) pMom)
          have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) hb pMom
          have hp0R : (0 : ℝ) < (pMom : ℝ) := by exact_mod_cast (show 0 < pMom by omega)
          rw [← Real.rpow_natCast _ pMom, ← Real.rpow_mul hnn, one_div_mul_cancel hp0R.ne', Real.rpow_one] at hpow
          exact hpow
      _ = (d : ℝ) * (K * (β ^ ((1 : ℝ) / 4) + Real.sqrt ((r : ℝ) * β / (N : ℝ))) / r_rad) ^ pMom := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow]; ring
  -- Step 2: Rewrite the LHS expectation as `∑ r : Fin R, ∑ v ∈ boxT x₀ A, pAlive r.val v * aRound r.val v`:
  have hlhs_eq : ∑ ξ : BitWalk d R, wWalk p R ξ *
        ∑ r : Fin R, aRound hL bt.hd hN β P ω x₀ A lay r.val
          (roundWalkPos hL bt.hd hN P ω x₀ A lay ξ u r.val r.isLt.le) =
      ∑ r : Fin R, ∑ v ∈ boxT x₀ A, pAlive r.val v * aRound hL bt.hd hN β P ω x₀ A lay r.val v :=
    sum_aRound_eq_sum_probAlive hL bt.hd hN β P ω x₀ A lay u R
  rw [hlhs_eq]
  -- Step 3: Partition `r : Fin R` into unit blocks `l ∈ Fin L_blk`, `L_blk = R / R_u + 1`!
  let L_blk : ℕ := R / R_u + 1
  have hLblk_le : (L_blk : ℝ) ≤ 4 * β ^ s + 1 := by
    have hdiv : ((R / R_u : ℕ) : ℝ) ≤ (R : ℝ) / (R_u : ℝ) := Nat.cast_div_le
    have hR_le : (R : ℝ) ≤ 2 * β ^ s * ((N : ℝ) / β) := by
      have := (div_le_iff₀ hN0).mp hR_time
      have hβne : β ≠ 0 := hβ0.ne'
      calc (R : ℝ) = ((R : ℝ) * β) / β := by field_simp
        _ ≤ (2 * β ^ s * (N : ℝ)) / β := div_le_div_of_nonneg_right this hβ0.le
        _ = 2 * β ^ s * ((N : ℝ) / β) := by ring
    have hquot : (R : ℝ) / (R_u : ℝ) ≤ 4 * β ^ s := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hRu_pos)]
      calc (R : ℝ) ≤ 2 * β ^ s * ((N : ℝ) / β) := hR_le
        _ = 4 * β ^ s * ((N : ℝ) / (2 * β)) := by ring
        _ ≤ 4 * β ^ s * (R_u : ℝ) := mul_le_mul_of_nonneg_left hRu_ge (by positivity)
    dsimp only [L_blk]; push_cast; linarith only [hdiv,hquot]
  -- Split each round `r` at radius `r_rad l := β^ν * (β^(1/4) + √(l + 2))` where `l = r / R_u`:
  let rRad : ℕ → ℝ := fun l => β ^ ν * (β ^ ((1 : ℝ) / 4) + Real.sqrt ((l : ℝ) + 2))
  have hrRad_ge1 : ∀ l, 1 ≤ rRad l := fun l => by
    dsimp only [rRad]
    have h1 : 1 ≤ β ^ ν := Real.one_le_rpow hβ1 (by dsimp only [ν]; positivity)
    have h2 : 1 ≤ β ^ ((1 : ℝ) / 4) := Real.one_le_rpow hβ1 (by norm_num)
    have h3 : 0 ≤ Real.sqrt ((l : ℝ) + 2) := Real.sqrt_nonneg _
    nlinarith only [h1,h2,h3]
  have hrRad_pos : ∀ l, 0 < rRad l := fun l => by linarith [hrRad_ge1 l]
  -- Useful upper bound on `(1 + (rRad l + 2*d + 1) / √β)^d`:
  have hvol_le : ∀ l : ℕ,
      (1 + (rRad l + 2 * (d : ℝ) + 1) / Real.sqrt β) ^ d ≤
        (4 * (d : ℝ) + 6) ^ d * β ^ ((1 : ℝ) / 32) * (1 + (((l : ℝ) + 2) / β) ^ s) := by
    intro l
    have hβν_ge1 : 1 ≤ β ^ ν := Real.one_le_rpow hβ1 (by dsimp only [ν]; positivity)
    have hsqβ_ge1 : 1 ≤ Real.sqrt β := by rw [Real.le_sqrt (by norm_num) hβ0.le]; linarith
    have hβq_le : β ^ ((1 : ℝ) / 4) / Real.sqrt β ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr hβ0), Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
    have h2d_le : (2 * (d : ℝ) + 1) / Real.sqrt β ≤ 2 * (d : ℝ) + 1 :=
      div_le_self (by positivity) hsqβ_ge1
    have hbase : 1 + (rRad l + 2 * (d : ℝ) + 1) / Real.sqrt β ≤
        (2 * (d : ℝ) + 3) * β ^ ν * (1 + Real.sqrt (((l : ℝ) + 2) / β)) := by
      have hdiv_rad : rRad l / Real.sqrt β ≤ β ^ ν * (1 + Real.sqrt (((l : ℝ) + 2) / β)) := by
        dsimp only [rRad]
        rw [mul_div_assoc, add_div, ← Real.sqrt_div (by positivity : (0 : ℝ) ≤ (l : ℝ) + 2)]
        exact mul_le_mul_of_nonneg_left (sum_mono_pair hβq_le le_rfl) (by positivity)
      have h1 : 1 + (rRad l + 2 * (d : ℝ) + 1) / Real.sqrt β =
          1 + (2 * (d : ℝ) + 1) / Real.sqrt β + rRad l / Real.sqrt β := by ring
      rw [h1]
      have hnn : 0 ≤ Real.sqrt (((l : ℝ) + 2) / β) := Real.sqrt_nonneg _
      have hmul := one_le_mul_of_one_le_of_one_le hβν_ge1 (show 1 ≤ 1 + Real.sqrt (((l : ℝ) + 2) / β) by linarith only [hnn])
      have hdiff := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 2 * (d : ℝ) + 2 by positivity)
      linarith only [h2d_le, hdiv_rad, hdiff]
    have hpow_d := pow_le_pow_left₀ (by positivity) hbase d
    have hνd : (β ^ ν) ^ d = β ^ ((1 : ℝ) / 32) := by
      rw [← Real.rpow_natCast (β ^ ν) d, ← Real.rpow_mul hβ0.le]
      congr 1; dsimp only [ν]; field_simp
    have h1x_pow : (1 + Real.sqrt (((l : ℝ) + 2) / β)) ^ d ≤ 2 ^ d * (1 + (((l : ℝ) + 2) / β) ^ s) := by
      set x := Real.sqrt (((l : ℝ) + 2) / β)
      have hx0 : 0 ≤ x := Real.sqrt_nonneg _
      have hxd : x ^ d = (((l : ℝ) + 2) / β) ^ s := by
        dsimp only [x, s]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      have hmax : (1 + x) ^ d ≤ (2 * max 1 x) ^ d := by
        apply pow_le_pow_left₀ (by positivity)
        linarith only [le_max_left 1 x, le_max_right 1 x]
      refine hmax.trans ?_
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total 1 x with h | h
      · rw [max_eq_right h, hxd]; linarith
      · rw [max_eq_left h, one_pow]; linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ ((l : ℝ) + 2) / β) s]
    calc (1 + (rRad l + 2 * (d : ℝ) + 1) / Real.sqrt β) ^ d
        ≤ ((2 * (d : ℝ) + 3) * β ^ ν * (1 + Real.sqrt (((l : ℝ) + 2) / β))) ^ d := hpow_d
      _ = (2 * (d : ℝ) + 3) ^ d * (β ^ ν) ^ d * (1 + Real.sqrt (((l : ℝ) + 2) / β)) ^ d := by rw [mul_pow, mul_pow]
      _ ≤ (2 * (d : ℝ) + 3) ^ d * β ^ ((1 : ℝ) / 32) * (2 ^ d * (1 + (((l : ℝ) + 2) / β) ^ s)) := by
          rw [hνd]; exact mul_le_mul_of_nonneg_left h1x_pow (by positivity)
      _ = ((2 * (d : ℝ) + 3) * 2) ^ d * β ^ ((1 : ℝ) / 32) * (1 + (((l : ℝ) + 2) / β) ^ s) := by rw [mul_pow]; ring
      _ = (4 * (d : ℝ) + 6) ^ d * β ^ ((1 : ℝ) / 32) * (1 + (((l : ℝ) + 2) / β) ^ s) := by congr 2; ring
  -- Helper: `(D7)` counts for `nearBlocked` at a single round `r` and `nearForced` across a block of `R_u` rounds!
  have huA : rhoT u (redT x₀) ≤ A := (Finset.mem_filter.mp hu).2
  have hu_lt_L4 : rhoT u (redT x₀) < (L : ℝ) / 4 := by linarith
  have huZ_le : rhoZ (liftT x₀ u) x₀ ≤ A_big + 1 := by rw [rhoZ_liftT]; dsimp only [A] at huA; linarith
  have hnb_card_in : ∀ (r : ℕ) (rad : ℝ), 1 ≤ rad →
      (((boxT x₀ A).filter (fun v => rhoZ (liftT x₀ v) (liftT x₀ u) ≤ rad ∧
          nearBlocked hL bt.hd hN P ω lay r v)).card : ℝ) ≤
        2 * (d : ℝ) * (4 * (d : ℝ) + 3) ^ d * C_d7 * β ^ ((1 : ℝ) / 32) *
          (1 + (rad + 2 * (d : ℝ) + 1) / Real.sqrt β) ^ d := by
    intro r rad hrad1
    let S_j : Fin (2 * d) → Finset (Tor d L) := fun j =>
      let s_j := lay (2 * d * r + j.val)
      let W_j := (cubeZ x₀ (Nat.floor (A_big + 1))).filter (fun wZ =>
        rhoZ wZ (liftT x₀ u) ≤ rad + 2 * (d : ℝ) + 1 ∧ redT (L := L) wZ ∈ blockedAtLayer hL bt.hd hN P s_j ω)
      W_j.biUnion (fun wZ => (boxT x₀ A).filter (fun v => rhoT (redT (L := L) wZ) v ≤ (2 * d + 1 : ℕ)))
    have hcov : (boxT x₀ A).filter (fun v => rhoZ (liftT x₀ v) (liftT x₀ u) ≤ rad ∧
        nearBlocked hL bt.hd hN P ω lay r v) ⊆ Finset.univ.biUnion S_j := by
      intro v hv
      have hv1 := (Finset.mem_filter.mp hv).1
      have hv_rad := (Finset.mem_filter.mp hv).2.1
      obtain ⟨j, w, hw_rho, hw_blk⟩ := (Finset.mem_filter.mp hv).2.2
      have hvA : rhoT v (redT x₀) ≤ A := (Finset.mem_filter.mp hv1).2
      have hw_x0 : rhoT w (redT x₀) ≤ A_big + 1 := by
        have htri := rhoT_tri w v (redT x₀)
        dsimp only [A] at hvA; linarith
      have hw_lt : rhoT w (redT x₀) < (L : ℝ) / 4 := by linarith
      have hv_lt : rhoT v (redT x₀) < (L : ℝ) / 4 := by dsimp only [A] at hvA; linarith
      have hwZ_cube : liftT x₀ w ∈ cubeZ x₀ (Nat.floor (A_big + 1)) := by
        exact cube_of_discrete_radius (by rw [rhoZ_liftT]; exact hw_x0)
      have hwZ_rad : rhoZ (liftT x₀ w) (liftT x₀ u) ≤ rad + 2 * (d : ℝ) + 1 := by
        have htri := rhoZ_tri (liftT x₀ w) (liftT x₀ v) (liftT x₀ u)
        rw [rhoZ_liftT_eq_rhoT hw_lt hv_lt] at htri
        linarith
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_biUnion.mpr ⟨liftT x₀ w, ?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨hwZ_cube, hwZ_rad, by rwa [redT_liftT]⟩
      · refine Finset.mem_filter.mpr ⟨hv1, ?_⟩
        rw [redT_liftT]; push_cast; exact hw_rho
    have hcard_j : ∀ j : Fin (2 * d), ((S_j j).card : ℝ) ≤
        (4 * (d : ℝ) + 3) ^ d * C_d7 * β ^ ((1 : ℝ) / 32) * (1 + (rad + 2 * (d : ℝ) + 1) / Real.sqrt β) ^ d := by
      intro j
      dsimp only [S_j]
      set s_j := lay (2 * d * r + j.val)
      set W_j := (cubeZ x₀ (Nat.floor (A_big + 1))).filter (fun wZ =>
        rhoZ wZ (liftT x₀ u) ≤ rad + 2 * (d : ℝ) + 1 ∧ redT (L := L) wZ ∈ blockedAtLayer hL bt.hd hN P s_j ω)
      have hbi : (W_j.biUnion (fun wZ => (boxT x₀ A).filter (fun v => rhoT (redT (L := L) wZ) v ≤ (2 * d + 1 : ℕ)))).card ≤
          W_j.card * (2 * (2 * d + 1) + 1) ^ d := by
        refine (Finset.card_biUnion_le).trans ?_
        calc ∑ wZ ∈ W_j, ((boxT x₀ A).filter (fun v => rhoT (redT (L := L) wZ) v ≤ (2 * d + 1 : ℕ))).card
            ≤ ∑ _wZ ∈ W_j, (2 * (2 * d + 1) + 1) ^ d := by
              apply Finset.sum_le_sum; intro wZ hwZ
              have hmem := (Finset.mem_filter.mp hwZ).1
              have hrz : rhoZ wZ x₀ ≤ A_big + 1 :=
                (mem_cubeZ_iff_rhoZ_le.mp hmem).trans (Nat.floor_le (by linarith))
              have hlt : rhoT (redT (L := L) wZ) (redT x₀) < (L : ℝ) / 4 := by
                rw [rhoT_redT_eq_rhoZ (by linarith)]; linarith
              exact card_boxT_near_le (by dsimp only [A]; linarith) (redT wZ) hlt (2 * d + 1)
          _ = W_j.card * (2 * (2 * d + 1) + 1) ^ d := by rw [Finset.sum_const, smul_eq_mul]
      have hW_d7 : (W_j.card : ℝ) ≤ C_d7 * β ^ ((1 : ℝ) / 32) * (1 + (rad + 2 * (d : ℝ) + 1) / Real.sqrt β) ^ d :=
        hGood.2.1 s_j (liftT x₀ u) huZ_le (rad + 2 * (d : ℝ) + 1) (by linarith)
      have hcast : ((S_j j).card : ℝ) ≤ (W_j.card : ℝ) * (4 * (d : ℝ) + 3) ^ d := by
        have h1 : ((S_j j).card : ℝ) ≤ (W_j.card : ℝ) * ((2 * (2 * d + 1) + 1 : ℕ) : ℝ) ^ d := by
          exact_mod_cast hbi
        refine h1.trans_eq ?_
        push_cast
        ring
      calc ((S_j j).card : ℝ) ≤ (W_j.card : ℝ) * (4 * (d : ℝ) + 3) ^ d := hcast
        _ ≤ (C_d7 * β ^ ((1 : ℝ) / 32) * (1 + (rad + 2 * (d : ℝ) + 1) / Real.sqrt β) ^ d) * (4 * (d : ℝ) + 3) ^ d :=
            mul_le_mul_of_nonneg_right hW_d7 (by positivity)
        _ = _ := by ring
    have hsum_j : (((Finset.univ.biUnion S_j).card : ℕ) : ℝ) ≤ ∑ j : Fin (2 * d), ((S_j j).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc (((boxT x₀ A).filter _).card : ℝ)
        ≤ (((Finset.univ.biUnion S_j).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_le_card hcov
      _ ≤ ∑ j : Fin (2 * d), ((S_j j).card : ℝ) := hsum_j
      _ ≤ ∑ _j : Fin (2 * d), ((4 * (d : ℝ) + 3) ^ d * C_d7 * β ^ ((1 : ℝ) / 32) *
            (1 + (rad + 2 * (d : ℝ) + 1) / Real.sqrt β) ^ d) := Finset.sum_le_sum (fun j _ => hcard_j j)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hnf_block_in : ∀ (r_off : ℕ) (rad : ℝ), 1 ≤ rad →
      (∑ m : Fin R_u, (((boxT x₀ A).filter (fun v => rhoZ (liftT x₀ v) (liftT x₀ u) ≤ rad ∧
          nearForced hL bt.hd hN P ω lay (r_off + m.val) v)).card : ℝ)) ≤
        (4 * (d : ℝ) + 3) ^ d * C_d7 * β ^ ((1 : ℝ) / 32) *
          (1 + (rad + 2 * (d : ℝ) + 1) / Real.sqrt β) ^ d := by
    intro r_off rad hrad1
    obtain ⟨r_blk, e, he⟩ := layDir_block_equiv_fwd bt.hd hN dir s₀ r₀ r_off R_u
    let fj : Fin R_u × Fin (2 * d) → ℝ := fun q =>
      let s_q := lay (2 * d * (r_off + q.1.val) + q.2.val)
      (((cubeZ x₀ (Nat.floor (A_big + 1))).filter (fun wZ =>
        rhoZ wZ (liftT x₀ u) ≤ rad + 2 * (d : ℝ) + 1 ∧
        ω (Sum.inl (edgeSwOf hL bt.hd s_q (redT wZ))) = true ∧
        (redT (L := L) wZ ∈ blockedAtLayer hL bt.hd hN P s_q ω ∨
         mate (layerM bt.hd s_q) (redT wZ) ∈ blockedAtLayer hL bt.hd hN P s_q ω))).card : ℝ)
    have hstep_m : ∀ m : Fin R_u,
        (((boxT x₀ A).filter (fun v => rhoZ (liftT x₀ v) (liftT x₀ u) ≤ rad ∧
          nearForced hL bt.hd hN P ω lay (r_off + m.val) v)).card : ℝ) ≤
        (4 * (d : ℝ) + 3) ^ d * ∑ j : Fin (2 * d), fj (m, j) := by
      intro m
      let S_j : Fin (2 * d) → Finset (Tor d L) := fun j =>
        let s_q := lay (2 * d * (r_off + m.val) + j.val)
        let W_j := (cubeZ x₀ (Nat.floor (A_big + 1))).filter (fun wZ =>
          rhoZ wZ (liftT x₀ u) ≤ rad + 2 * (d : ℝ) + 1 ∧
          ω (Sum.inl (edgeSwOf hL bt.hd s_q (redT wZ))) = true ∧
          (redT (L := L) wZ ∈ blockedAtLayer hL bt.hd hN P s_q ω ∨
           mate (layerM bt.hd s_q) (redT wZ) ∈ blockedAtLayer hL bt.hd hN P s_q ω))
        W_j.biUnion (fun wZ => (boxT x₀ A).filter (fun v => rhoT (redT (L := L) wZ) v ≤ (2 * d + 1 : ℕ)))
      have hcov : (boxT x₀ A).filter (fun v => rhoZ (liftT x₀ v) (liftT x₀ u) ≤ rad ∧
          nearForced hL bt.hd hN P ω lay (r_off + m.val) v) ⊆ Finset.univ.biUnion S_j := by
        intro v hv
        have hv1 := (Finset.mem_filter.mp hv).1
        have hv_rad := (Finset.mem_filter.mp hv).2.1
        obtain ⟨j, w, hw_rho, hw_sw, hw_blk⟩ := (Finset.mem_filter.mp hv).2.2
        have hvA : rhoT v (redT x₀) ≤ A := (Finset.mem_filter.mp hv1).2
        have hw_x0 : rhoT w (redT x₀) ≤ A_big + 1 := by
          have htri := rhoT_tri w v (redT x₀); dsimp only [A] at hvA; linarith
        have hw_lt : rhoT w (redT x₀) < (L : ℝ) / 4 := by linarith
        have hv_lt : rhoT v (redT x₀) < (L : ℝ) / 4 := by dsimp only [A] at hvA; linarith
        have hwZ_cube : liftT x₀ w ∈ cubeZ x₀ (Nat.floor (A_big + 1)) := by
          exact cube_of_discrete_radius (by rw [rhoZ_liftT]; exact hw_x0)
        have hwZ_rad : rhoZ (liftT x₀ w) (liftT x₀ u) ≤ rad + 2 * (d : ℝ) + 1 := by
          have htri := rhoZ_tri (liftT x₀ w) (liftT x₀ v) (liftT x₀ u)
          rw [rhoZ_liftT_eq_rhoT hw_lt hv_lt] at htri; linarith
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_biUnion.mpr ⟨liftT x₀ w, ?_, ?_⟩⟩
        · exact Finset.mem_filter.mpr ⟨hwZ_cube, hwZ_rad, by rwa [redT_liftT], by rwa [redT_liftT]⟩
        · refine Finset.mem_filter.mpr ⟨hv1, ?_⟩; rw [redT_liftT]; push_cast; exact hw_rho
      have hcard_j : ∀ j : Fin (2 * d), ((S_j j).card : ℝ) ≤ (4 * (d : ℝ) + 3) ^ d * fj (m, j) := by
        intro j; dsimp only [S_j, fj]
        set s_q := lay (2 * d * (r_off + m.val) + j.val)
        set W_j := (cubeZ x₀ (Nat.floor (A_big + 1))).filter (fun wZ =>
          rhoZ wZ (liftT x₀ u) ≤ rad + 2 * (d : ℝ) + 1 ∧
          ω (Sum.inl (edgeSwOf hL bt.hd s_q (redT wZ))) = true ∧
          (redT (L := L) wZ ∈ blockedAtLayer hL bt.hd hN P s_q ω ∨
           mate (layerM bt.hd s_q) (redT wZ) ∈ blockedAtLayer hL bt.hd hN P s_q ω))
        have hbi : (W_j.biUnion (fun wZ => (boxT x₀ A).filter (fun v => rhoT (redT (L := L) wZ) v ≤ (2 * d + 1 : ℕ)))).card ≤
            W_j.card * (2 * (2 * d + 1) + 1) ^ d := by
          refine Finset.card_biUnion_le.trans ?_
          calc ∑ wZ ∈ W_j, ((boxT x₀ A).filter (fun v => rhoT (redT (L := L) wZ) v ≤ (2 * d + 1 : ℕ))).card
              ≤ ∑ _wZ ∈ W_j, (2 * (2 * d + 1) + 1) ^ d := by
                apply Finset.sum_le_sum; intro wZ hwZ
                have hrz : rhoZ wZ x₀ ≤ A_big + 1 :=
                  (mem_cubeZ_iff_rhoZ_le.mp (Finset.mem_filter.mp hwZ).1).trans (Nat.floor_le (by linarith))
                have hlt : rhoT (redT (L := L) wZ) (redT x₀) < (L : ℝ) / 4 := by
                  rw [rhoT_redT_eq_rhoZ (by linarith)]; linarith
                exact card_boxT_near_le (by dsimp only [A]; linarith) (redT wZ) hlt (2 * d + 1)
            _ = W_j.card * (2 * (2 * d + 1) + 1) ^ d := by rw [Finset.sum_const, smul_eq_mul]
        have hcast : ((S_j j).card : ℝ) ≤ (W_j.card : ℝ) * (4 * (d : ℝ) + 3) ^ d := by
          have h1 : ((S_j j).card : ℝ) ≤ (W_j.card : ℝ) * ((2 * (2 * d + 1) + 1 : ℕ) : ℝ) ^ d := by
            exact_mod_cast hbi
          refine h1.trans_eq ?_
          push_cast
          ring
        linarith
      calc (((boxT x₀ A).filter _).card : ℝ)
          ≤ (((Finset.univ.biUnion S_j).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_le_card hcov
        _ ≤ ∑ j : Fin (2 * d), ((S_j j).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ j : Fin (2 * d), (4 * (d : ℝ) + 3) ^ d * fj (m, j) := Finset.sum_le_sum (fun j _ => hcard_j j)
        _ = (4 * (d : ℝ) + 3) ^ d * ∑ j : Fin (2 * d), fj (m, j) := (Finset.mul_sum _ _ _).symm
    have hsum_fj : ∑ m : Fin R_u, ∑ j : Fin (2 * d), fj (m, j) ≤
        C_d7 * β ^ ((1 : ℝ) / 32) * (1 + (rad + 2 * (d : ℝ) + 1) / Real.sqrt β) ^ d := by
      rw [← Fintype.sum_prod_type']
      have hrew := Fintype.sum_equiv e fj
        (fun i : Fin (2 * d * R_u) =>
          let s_i := cycLayer (cycLayer s₀ (2 * d * r_blk.val)) i.val
          (((cubeZ x₀ (Nat.floor (A_big + 1))).filter (fun wZ =>
            rhoZ wZ (liftT x₀ u) ≤ rad + 2 * (d : ℝ) + 1 ∧
            ω (Sum.inl (edgeSwOf hL bt.hd s_i (redT wZ))) = true ∧
            (redT (L := L) wZ ∈ blockedAtLayer hL bt.hd hN P s_i ω ∨
             mate (layerM bt.hd s_i) (redT wZ) ∈ blockedAtLayer hL bt.hd hN P s_i ω))).card : ℝ))
        (fun ⟨m, j⟩ => by dsimp only [fj,lay]; rw [he m j])
      rw [hrew]
      have hcount := hGood.2.2 r_blk R_u hRu_le (liftT x₀ u) huZ_le (rad + 2 * (d : ℝ) + 1) (by linarith)
      rw [← Fin.sum_univ_eq_sum_range] at hcount
      exact hcount
    calc ∑ m : Fin R_u, _ ≤ ∑ m : Fin R_u, (4 * (d : ℝ) + 3) ^ d * ∑ j : Fin (2 * d), fj (m, j) :=
          Finset.sum_le_sum (fun m _ => hstep_m m)
      _ = (4 * (d : ℝ) + 3) ^ d * ∑ m : Fin R_u, ∑ j : Fin (2 * d), fj (m, j) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := (mul_le_mul_of_nonneg_left hsum_fj (by positivity :
        0 ≤ (4 * (d : ℝ) + 3) ^ d)).trans_eq (by ring)
  -- Helper: number of rounds in block `r_off` that have ANY `v ∈ boxT x₀ A` with `nearForced`:
  have hnf_block_any : ∀ (r_off : ℕ),
      (∑ m : Fin R_u, if ∃ v ∈ boxT x₀ A, nearForced hL bt.hd hN P ω lay (r_off + m.val) v then (1 : ℝ) else 0) ≤
        C_d7 * β ^ ((1 : ℝ) / 32) * (1 + (A_big + 1) / Real.sqrt β) ^ d := by
    intro r_off
    obtain ⟨r_blk, e, he⟩ := layDir_block_equiv_fwd bt.hd hN dir s₀ r₀ r_off R_u
    let gj : Fin R_u × Fin (2 * d) → ℝ := fun q =>
      let s_q := lay (2 * d * (r_off + q.1.val) + q.2.val)
      (((cubeZ x₀ (Nat.floor (A_big + 1))).filter (fun wZ =>
        rhoZ wZ x₀ ≤ A_big + 1 ∧
        ω (Sum.inl (edgeSwOf hL bt.hd s_q (redT wZ))) = true ∧
        (redT (L := L) wZ ∈ blockedAtLayer hL bt.hd hN P s_q ω ∨
         mate (layerM bt.hd s_q) (redT wZ) ∈ blockedAtLayer hL bt.hd hN P s_q ω))).card : ℝ)
    have hpt_m : ∀ m : Fin R_u,
        (if ∃ v ∈ boxT x₀ A, nearForced hL bt.hd hN P ω lay (r_off + m.val) v then (1 : ℝ) else 0) ≤
        ∑ j : Fin (2 * d), gj (m, j) := by
      intro m; split_ifs with hex
      · obtain ⟨v, hv, j, w, hw_rho, hw_sw, hw_blk⟩ := hex
        have hvA : rhoT v (redT x₀) ≤ A := (Finset.mem_filter.mp hv).2
        have hw_x0 : rhoT w (redT x₀) ≤ A_big + 1 := by
          have htri := rhoT_tri w v (redT x₀); dsimp only [A] at hvA; linarith
        have hwZ_cube : liftT x₀ w ∈ cubeZ x₀ (Nat.floor (A_big + 1)) := by
          exact cube_of_discrete_radius (by rw [rhoZ_liftT]; exact hw_x0)
        have hwZ_mem : liftT x₀ w ∈ (cubeZ x₀ (Nat.floor (A_big + 1))).filter (fun wZ =>
            rhoZ wZ x₀ ≤ A_big + 1 ∧
            ω (Sum.inl (edgeSwOf hL bt.hd (lay (2 * d * (r_off + m.val) + j.val)) (redT wZ))) = true ∧
            (redT (L := L) wZ ∈ blockedAtLayer hL bt.hd hN P (lay (2 * d * (r_off + m.val) + j.val)) ω ∨
             mate (layerM bt.hd (lay (2 * d * (r_off + m.val) + j.val))) (redT wZ) ∈
               blockedAtLayer hL bt.hd hN P (lay (2 * d * (r_off + m.val) + j.val)) ω)) :=
          Finset.mem_filter.mpr ⟨hwZ_cube, by rw [rhoZ_liftT]; linarith, by rwa [redT_liftT], by rwa [redT_liftT]⟩
        have h1 : (1 : ℝ) ≤ gj (m, j) := by
          dsimp only [gj]; exact_mod_cast Finset.card_pos.mpr ⟨liftT x₀ w, hwZ_mem⟩
        exact h1.trans (Finset.single_le_sum (f := fun i => gj (m,i)) (fun _ _ => by dsimp only [gj]; positivity) (Finset.mem_univ j))
      · exact Finset.sum_nonneg (fun _ _ => by dsimp only [gj]; positivity)
    calc ∑ m : Fin R_u, _ ≤ ∑ m : Fin R_u, ∑ j : Fin (2 * d), gj (m, j) := Finset.sum_le_sum (fun m _ => hpt_m m)
      _ = ∑ q : Fin R_u × Fin (2 * d), gj q := (Fintype.sum_prod_type' _).symm
      _ ≤ _ := by
          have hrew := Fintype.sum_equiv e gj
            (fun i : Fin (2 * d * R_u) =>
              let s_i := cycLayer (cycLayer s₀ (2 * d * r_blk.val)) i.val
              (((cubeZ x₀ (Nat.floor (A_big + 1))).filter (fun wZ =>
                rhoZ wZ x₀ ≤ A_big + 1 ∧
                ω (Sum.inl (edgeSwOf hL bt.hd s_i (redT wZ))) = true ∧
                (redT (L := L) wZ ∈ blockedAtLayer hL bt.hd hN P s_i ω ∨
                 mate (layerM bt.hd s_i) (redT wZ) ∈ blockedAtLayer hL bt.hd hN P s_i ω))).card : ℝ))
            (fun ⟨m, j⟩ => by dsimp only [gj,lay]; rw [he m j])
          rw [hrew]
          have hcount := hGood.2.2 r_blk R_u hRu_le x₀ (by rw [rhoZ_self]; linarith) (A_big + 1) (by linarith)
          rw [← Fin.sum_univ_eq_sum_range] at hcount
          exact hcount
  -- Step 4: Bound `∑_{r : Fin R} ∑_{v ∈ boxT x₀ A} pAlive r v * aRound r v` by splitting into `L_blk` blocks!
  let blockSum : ℕ → ℝ := fun l =>
    ∑ m : Fin R_u, if hlt : l * R_u + m.val < R then
      ∑ v ∈ boxT x₀ A, pAlive (l * R_u + m.val) v * aRound hL bt.hd hN β P ω x₀ A lay (l * R_u + m.val) v
    else 0
  have hpart_blk : ∑ r : Fin R, ∑ v ∈ boxT x₀ A, pAlive r.val v * aRound hL bt.hd hN β P ω x₀ A lay r.val v ≤
      ∑ l : Fin L_blk, blockSum l.val := by
    let fR : ℕ → ℝ := fun r => if r < R then
      ∑ v ∈ boxT x₀ A, pAlive r v * aRound hL bt.hd hN β P ω x₀ A lay r v else 0
    have hfR_nn : ∀ r, 0 ≤ fR r := fun r => by
      dsimp only [fR]; split_ifs
      · exact Finset.sum_nonneg fun v _ => mul_nonneg (hpAlive_nn r v)
          ((aRound_bounds hL bt.hd hN hβ0 hN_big P ω x₀ A lay r v).1)
      · exact le_rfl
    have heq_rhs : ∑ l : Fin L_blk, blockSum l.val = ∑ q : Fin L_blk × Fin R_u, fR (q.1.val * R_u + q.2.val) := by
      rw [Fintype.sum_prod_type]
      simp [blockSum, fR]
    rw [heq_rhs]
    let emb : Fin R → Fin L_blk × Fin R_u := fun r =>
      (⟨r.val / R_u, Nat.lt_succ_of_le (Nat.div_le_div_right r.isLt.le)⟩,
       ⟨r.val % R_u, Nat.mod_lt _ hRu_pos⟩)
    have hemb_inj : Function.Injective emb := fun r₁ r₂ h => by
      have h1 : r₁.val / R_u = r₂.val / R_u := congrArg (fun q => q.1.val) h
      have h2 : r₁.val % R_u = r₂.val % R_u := congrArg (fun q => q.2.val) h
      have hd1 := Nat.div_add_mod r₁.val R_u; have hd2 := Nat.div_add_mod r₂.val R_u
      rw [h1, h2] at hd1; exact Fin.ext (by omega)
    have heq_lhs : ∑ r : Fin R, ∑ v ∈ boxT x₀ A, pAlive r.val v * aRound hL bt.hd hN β P ω x₀ A lay r.val v =
        ∑ q ∈ (Finset.univ : Finset (Fin R)).image emb, fR (q.1.val * R_u + q.2.val) := by
      rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
      apply Finset.sum_congr rfl; intro r _
      have hdiv : (r.val / R_u) * R_u + r.val % R_u = r.val := by
        rw [mul_comm]; exact Nat.div_add_mod r.val R_u
      dsimp only [emb, fR]; rw [hdiv, if_pos r.isLt]
    rw [heq_lhs]
    exact Finset.sum_le_univ_sum_of_nonneg (fun q => hfR_nn _)
  -- Bound each block `l < L_blk` by splitting `boxT x₀ A` into inside `rRad l` and outside `rRad l`:
  have hblock_split : ∀ l : ℕ,
      let M_l : ℝ := if l < 2 then 1 else bt.C_pt * 2 ^ s * (l : ℝ) ^ (-s)
      blockSum l ≤
        M_l * ((8 * (d : ℝ) + 1) * (4 * (d : ℝ) + 3) ^ d * C_d7 * β ^ ((1 : ℝ) / 32) *
          (1 + (rRad l + 2 * (d : ℝ) + 1) / Real.sqrt β) ^ d) +
        ((d : ℝ) * K ^ pMom * β ^ (-(ν * (pMom : ℝ)))) *
          ((4 * p * (R_u : ℝ)) + C_d7 * β ^ ((1 : ℝ) / 32) * (1 + (A_big + 1) / Real.sqrt β) ^ d) := by
    intro l M_l
    have hMl_nn : 0 ≤ M_l := by dsimp only [M_l]; split_ifs; norm_num; have := bt.hC_pt; positivity
    -- Inside `rRad l`: `pAlive (l*R_u + m) v ≤ M_l`!
    have hprob_Ml : ∀ (m : Fin R_u), ∀ v ∈ boxT x₀ A, pAlive (l * R_u + m.val) v ≤ M_l := by
      intro m v hv; dsimp only [M_l]; split_ifs with hl2
      · exact hpAlive_le1 _ v
      · have hr2 : 2 ≤ l * R_u + m.val := by
          have : 2 * 12 ≤ l * R_u := Nat.mul_le_mul (by omega) hRu_ge12; omega
        have hlpos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
        have hrt_ge : (l : ℝ) / 2 ≤ ((l * R_u + m.val : ℕ) : ℝ) * β / (N : ℝ) := by
          have h1 : (l : ℝ) * ((N : ℝ) / (2 * β)) ≤ ((l * R_u + m.val : ℕ) : ℝ) := by
            push_cast
            have hm0 : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg _
            have hmul := mul_le_mul_of_nonneg_left hRu_ge hlpos.le
            linarith
          have h2 : (l : ℝ) / 2 * (N : ℝ) ≤ ((l * R_u + m.val : ℕ) : ℝ) * β := by
            have hβne : β ≠ 0 := hβ0.ne'
            calc (l : ℝ) / 2 * (N : ℝ) = ((l : ℝ) * ((N : ℝ) / (2 * β))) * β := by field_simp
              _ ≤ ((l * R_u + m.val : ℕ) : ℝ) * β := mul_le_mul_of_nonneg_right h1 hβ0.le
          exact (le_div_iff₀ hN0).mpr h2
        have hrt1 : 1 ≤ ((l * R_u + m.val : ℕ) : ℝ) * β / (N : ℝ) := by
          have hl2R : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (show 2 ≤ l by omega)
          linarith
        refine (hpAlive_nash _ hr2 hrt1 v hv).trans ?_
        rw [mul_assoc bt.C_pt]
        apply mul_le_mul_of_nonneg_left _ bt.hC_pt.le
        have hpow := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (l : ℝ) / 2) hrt_ge (by linarith : -s ≤ 0)
        refine hpow.trans_eq ?_
        rw [Real.div_rpow hlpos.le (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_inv_eq_mul]; ring
    -- Outside `rRad l`: Markov bound gives `≤ d * K^pMom * β^(-ν * pMom)`!
    have hmark_out : ∀ (m : Fin R_u), l * R_u + m.val < R →
        (∑ v ∈ (boxT x₀ A).filter (fun v => rRad l < rhoZ (liftT x₀ v) (liftT x₀ u)),
          pAlive (l * R_u + m.val) v) ≤ (d : ℝ) * K ^ pMom * β ^ (-(ν * (pMom : ℝ))) := by
      intro m hlt
      have h1 := hpAlive_markov (l * R_u + m.val) hlt.le (hrRad_pos l)
      refine h1.trans ?_
      have ht_le : ((l * R_u + m.val : ℕ) : ℝ) * β / (N : ℝ) ≤ (l : ℝ) + 2 := by
        have hnat : l * R_u + m.val ≤ (l + 1) * R_u := by
          have := m.isLt; rw [Nat.add_mul, one_mul]; omega
        have hR' : ((l * R_u + m.val : ℕ) : ℝ) ≤ ((l : ℝ) + 1) * (R_u : ℝ) := by exact_mod_cast hnat
        calc ((l * R_u + m.val : ℕ) : ℝ) * β / (N : ℝ)
            ≤ (((l : ℝ) + 1) * (R_u : ℝ)) * β / (N : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hR' hβ0.le) hN0.le
          _ = ((l : ℝ) + 1) * ((R_u : ℝ) * β / (N : ℝ)) := by ring
          _ ≤ ((l : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hN0).mpr hRu_le) (by positivity)
          _ ≤ (l : ℝ) + 2 := by linarith
      have hden_pos : 0 < β ^ ((1 : ℝ) / 4) + Real.sqrt ((l : ℝ) + 2) := by positivity
      have hfrac : K * (β ^ ((1 : ℝ) / 4) + Real.sqrt (((l * R_u + m.val : ℕ) : ℝ) * β / (N : ℝ))) / rRad l ≤
          K * β ^ (-ν) := by
        dsimp only [rRad]
        have hnum : K * (β ^ ((1 : ℝ) / 4) + Real.sqrt (((l * R_u + m.val : ℕ) : ℝ) * β / (N : ℝ))) ≤
            K * (β ^ ((1 : ℝ) / 4) + Real.sqrt ((l : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left (sum_mono_pair le_rfl (Real.sqrt_le_sqrt ht_le)) hK.le
        calc K * (β ^ ((1 : ℝ) / 4) + Real.sqrt (((l * R_u + m.val : ℕ) : ℝ) * β / (N : ℝ))) /
              (β ^ ν * (β ^ ((1 : ℝ) / 4) + Real.sqrt ((l : ℝ) + 2)))
            ≤ (K * (β ^ ((1 : ℝ) / 4) + Real.sqrt ((l : ℝ) + 2))) /
              (β ^ ν * (β ^ ((1 : ℝ) / 4) + Real.sqrt ((l : ℝ) + 2))) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = K / β ^ ν := mul_div_mul_right _ _ hden_pos.ne'
          _ = K * β ^ (-ν) := by rw [div_eq_mul_inv, Real.rpow_neg hβ0.le]
      have hpow := pow_le_pow_left₀ (by positivity) hfrac pMom
      rw [mul_pow, ← Real.rpow_natCast (β ^ (-ν)) pMom, ← Real.rpow_mul hβ0.le, neg_mul] at hpow
      calc (d : ℝ) * (K * (β ^ ((1 : ℝ) / 4) + Real.sqrt (((l * R_u + m.val : ℕ) : ℝ) * β / (N : ℝ))) / rRad l) ^ pMom
          ≤ (d : ℝ) * (K ^ pMom * β ^ (-(ν * (pMom : ℝ)))) := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg d)
        _ = _ := by ring
    -- Split each `m : Fin R_u` into `in` (≤ rRad l) + `out` (> rRad l):
    have hsplit_m : ∀ m : Fin R_u,
        (if hlt : l * R_u + m.val < R then
          ∑ v ∈ boxT x₀ A, pAlive (l * R_u + m.val) v * aRound hL bt.hd hN β P ω x₀ A lay (l * R_u + m.val) v
        else 0) ≤
        M_l * (4 * p * (((boxT x₀ A).filter (fun v => rhoZ (liftT x₀ v) (liftT x₀ u) ≤ rRad l ∧
            nearBlocked hL bt.hd hN P ω lay (l * R_u + m.val) v)).card : ℝ) +
          (((boxT x₀ A).filter (fun v => rhoZ (liftT x₀ v) (liftT x₀ u) ≤ rRad l ∧
            nearForced hL bt.hd hN P ω lay (l * R_u + m.val) v)).card : ℝ)) +
        ((d : ℝ) * K ^ pMom * β ^ (-(ν * (pMom : ℝ)))) *
          (4 * p + if ∃ v ∈ boxT x₀ A, nearForced hL bt.hd hN P ω lay (l * R_u + m.val) v then 1 else 0) := by
      intro m
      by_cases hlt : l * R_u + m.val < R
      · rw [dif_pos hlt]
        rw [← Finset.sum_filter_add_sum_filter_not (boxT x₀ A) (fun v => rhoZ (liftT x₀ v) (liftT x₀ u) ≤ rRad l)]
        have hin_le : ∑ v ∈ (boxT x₀ A).filter (fun v => rhoZ (liftT x₀ v) (liftT x₀ u) ≤ rRad l),
            pAlive (l * R_u + m.val) v * aRound hL bt.hd hN β P ω x₀ A lay (l * R_u + m.val) v ≤
            M_l * (4 * p * (((boxT x₀ A).filter (fun v => rhoZ (liftT x₀ v) (liftT x₀ u) ≤ rRad l ∧
                nearBlocked hL bt.hd hN P ω lay (l * R_u + m.val) v)).card : ℝ) +
              (((boxT x₀ A).filter (fun v => rhoZ (liftT x₀ v) (liftT x₀ u) ≤ rRad l ∧
                nearForced hL bt.hd hN P ω lay (l * R_u + m.val) v)).card : ℝ)) := by
          have ha_pt : ∀ v ∈ (boxT x₀ A).filter (fun v => rhoZ (liftT x₀ v) (liftT x₀ u) ≤ rRad l),
              pAlive (l * R_u + m.val) v * aRound hL bt.hd hN β P ω x₀ A lay (l * R_u + m.val) v ≤
              M_l * ((if nearBlocked hL bt.hd hN P ω lay (l * R_u + m.val) v then 4 * p else 0) +
                (if nearForced hL bt.hd hN P ω lay (l * R_u + m.val) v then 1 else 0)) := by
            intro v hv
            have hv1 := (Finset.mem_filter.mp hv).1
            have ha_le : aRound hL bt.hd hN β P ω x₀ A lay (l * R_u + m.val) v ≤
                (if nearBlocked hL bt.hd hN P ω lay (l * R_u + m.val) v then 4 * p else 0) +
                (if nearForced hL bt.hd hN P ω lay (l * R_u + m.val) v then 1 else 0) := by
              unfold aRound; rw [if_neg (not_not.mpr hv1)]
              split_ifs <;> linarith
            exact mul_le_mul (hprob_Ml m v hv1) ha_le
              ((aRound_bounds hL bt.hd hN hβ0 hN_big P ω x₀ A lay _ v).1) hMl_nn
          refine (Finset.sum_le_sum ha_pt).trans ?_
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          apply mul_le_mul_of_nonneg_left _ hMl_nn
          have h1 : (∑ v ∈ (boxT x₀ A).filter (fun v => rhoZ (liftT x₀ v) (liftT x₀ u) ≤ rRad l),
              if nearBlocked hL bt.hd hN P ω lay (l * R_u + m.val) v then 4 * p else 0) =
              4 * p * (((boxT x₀ A).filter (fun v => rhoZ (liftT x₀ v) (liftT x₀ u) ≤ rRad l ∧
                nearBlocked hL bt.hd hN P ω lay (l * R_u + m.val) v)).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          have h2 : (∑ v ∈ (boxT x₀ A).filter (fun v => rhoZ (liftT x₀ v) (liftT x₀ u) ≤ rRad l),
              if nearForced hL bt.hd hN P ω lay (l * R_u + m.val) v then (1 : ℝ) else 0) =
              (((boxT x₀ A).filter (fun v => rhoZ (liftT x₀ v) (liftT x₀ u) ≤ rRad l ∧
                nearForced hL bt.hd hN P ω lay (l * R_u + m.val) v)).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [h1, h2]
        have hout_le : ∑ v ∈ (boxT x₀ A).filter (fun v => ¬ rhoZ (liftT x₀ v) (liftT x₀ u) ≤ rRad l),
            pAlive (l * R_u + m.val) v * aRound hL bt.hd hN β P ω x₀ A lay (l * R_u + m.val) v ≤
            ((d : ℝ) * K ^ pMom * β ^ (-(ν * (pMom : ℝ)))) *
              (4 * p + if ∃ v ∈ boxT x₀ A, nearForced hL bt.hd hN P ω lay (l * R_u + m.val) v then 1 else 0) := by
          have hfilt_eq : (boxT (L := L) x₀ A).filter (fun v => ¬ rhoZ (liftT x₀ v) (liftT x₀ u) ≤ rRad l) =
              (boxT (L := L) x₀ A).filter (fun v => rRad l < rhoZ (liftT x₀ v) (liftT x₀ u)) := by
            ext v; simp only [Finset.mem_filter, not_le]
          rw [hfilt_eq]
          have ha_out : ∀ v ∈ (boxT x₀ A).filter (fun v => rRad l < rhoZ (liftT x₀ v) (liftT x₀ u)),
              aRound hL bt.hd hN β P ω x₀ A lay (l * R_u + m.val) v ≤
              4 * p + if ∃ w ∈ boxT x₀ A, nearForced hL bt.hd hN P ω lay (l * R_u + m.val) w then 1 else 0 := by
            intro v hv
            have hv1 := (Finset.mem_filter.mp hv).1
            unfold aRound; rw [if_neg (not_not.mpr hv1)]
            by_cases hnf : nearForced hL bt.hd hN P ω lay (l * R_u + m.val) v
            · rw [if_pos hnf, if_pos ⟨v, hv1, hnf⟩]; linarith
            · rw [if_neg hnf]; split_ifs <;> linarith
          calc ∑ v ∈ (boxT x₀ A).filter (fun v => rRad l < rhoZ (liftT x₀ v) (liftT x₀ u)),
                pAlive (l * R_u + m.val) v * aRound hL bt.hd hN β P ω x₀ A lay (l * R_u + m.val) v
              ≤ ∑ v ∈ (boxT x₀ A).filter (fun v => rRad l < rhoZ (liftT x₀ v) (liftT x₀ u)),
                  pAlive (l * R_u + m.val) v *
                    (4 * p + if ∃ w ∈ boxT x₀ A, nearForced hL bt.hd hN P ω lay (l * R_u + m.val) w then 1 else 0) :=
                Finset.sum_le_sum (fun v hv => mul_le_mul_of_nonneg_left (ha_out v hv) (hpAlive_nn _ v))
            _ = (∑ v ∈ (boxT x₀ A).filter (fun v => rRad l < rhoZ (liftT x₀ v) (liftT x₀ u)),
                  pAlive (l * R_u + m.val) v) *
                  (4 * p + if ∃ w ∈ boxT x₀ A, nearForced hL bt.hd hN P ω lay (l * R_u + m.val) w then 1 else 0) :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_right (hmark_out m hlt) (by split_ifs <;> linarith)
        exact sum_mono_pair hin_le hout_le
      · rw [dif_neg hlt]
        apply add_nonneg
        · exact mul_nonneg hMl_nn (by positivity)
        · exact mul_nonneg (by positivity) (by split_ifs <;> linarith)
    calc blockSum l
        ≤ ∑ m : Fin R_u, (M_l * (4 * p * (((boxT x₀ A).filter (fun v => rhoZ (liftT x₀ v) (liftT x₀ u) ≤ rRad l ∧
              nearBlocked hL bt.hd hN P ω lay (l * R_u + m.val) v)).card : ℝ) +
            (((boxT x₀ A).filter (fun v => rhoZ (liftT x₀ v) (liftT x₀ u) ≤ rRad l ∧
              nearForced hL bt.hd hN P ω lay (l * R_u + m.val) v)).card : ℝ)) +
          ((d : ℝ) * K ^ pMom * β ^ (-(ν * (pMom : ℝ)))) *
            (4 * p + if ∃ v ∈ boxT x₀ A, nearForced hL bt.hd hN P ω lay (l * R_u + m.val) v then 1 else 0)) :=
          Finset.sum_le_sum (fun m _ => hsplit_m m)
      _ = M_l * (4 * p * (∑ m : Fin R_u, (((boxT x₀ A).filter (fun v => rhoZ (liftT x₀ v) (liftT x₀ u) ≤ rRad l ∧
              nearBlocked hL bt.hd hN P ω lay (l * R_u + m.val) v)).card : ℝ)) +
            (∑ m : Fin R_u, (((boxT x₀ A).filter (fun v => rhoZ (liftT x₀ v) (liftT x₀ u) ≤ rRad l ∧
              nearForced hL bt.hd hN P ω lay (l * R_u + m.val) v)).card : ℝ))) +
          ((d : ℝ) * K ^ pMom * β ^ (-(ν * (pMom : ℝ)))) *
            ((4 * p * (R_u : ℝ)) + ∑ m : Fin R_u,
              if ∃ v ∈ boxT x₀ A, nearForced hL bt.hd hN P ω lay (l * R_u + m.val) v then 1 else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
            Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; ring
      _ ≤ _ := by
          apply sum_mono_pair
          · apply mul_le_mul_of_nonneg_left _ hMl_nn
            have hnb_sum : 4 * p * (∑ m : Fin R_u, (((boxT x₀ A).filter (fun v => rhoZ (liftT x₀ v) (liftT x₀ u) ≤ rRad l ∧
                  nearBlocked hL bt.hd hN P ω lay (l * R_u + m.val) v)).card : ℝ)) ≤
                8 * (d : ℝ) * (4 * (d : ℝ) + 3) ^ d * C_d7 * β ^ ((1 : ℝ) / 32) *
                  (1 + (rRad l + 2 * (d : ℝ) + 1) / Real.sqrt β) ^ d := by
              calc 4 * p * ∑ m : Fin R_u, _
                  ≤ 4 * p * ∑ _m : Fin R_u, (2 * (d : ℝ) * (4 * (d : ℝ) + 3) ^ d * C_d7 * β ^ ((1 : ℝ) / 32) *
                      (1 + (rRad l + 2 * (d : ℝ) + 1) / Real.sqrt β) ^ d) :=
                    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hnb_card_in _ (rRad l) (hrRad_ge1 l)) (by positivity)
                _ = ((R_u : ℝ) * p) * (8 * (d : ℝ) * (4 * (d : ℝ) + 3) ^ d * C_d7 * β ^ ((1 : ℝ) / 32) *
                      (1 + (rRad l + 2 * (d : ℝ) + 1) / Real.sqrt β) ^ d) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
                _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hRu_p_le (by positivity)
                _ = _ := one_mul _
            have hnf_sum := hnf_block_in (l * R_u) (rRad l) (hrRad_ge1 l)
            linarith only [hnb_sum, hnf_sum]
          · apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact sum_mono_pair le_rfl (hnf_block_any (l * R_u))
  -- Step 5: Sum `hblock_split` over `l : Fin L_blk`!
  -- First, bound the inside sum over `l : Fin L_blk`:
  have hsum_in : ∑ l : Fin L_blk,
        (if l.val < 2 then 1 else bt.C_pt * 2 ^ s * (l.val : ℝ) ^ (-s)) *
          ((8 * (d : ℝ) + 1) * (4 * (d : ℝ) + 3) ^ d * C_d7 * β ^ ((1 : ℝ) / 32) *
            (1 + (rRad l.val + 2 * (d : ℝ) + 1) / Real.sqrt β) ^ d) ≤
      C_in * β ^ ((1 : ℝ) / 16) := by
    let B_fac : ℝ := (8 * (d : ℝ) + 1) * (4 * (d : ℝ) + 3) ^ d * (4 * (d : ℝ) + 6) ^ d * C_d7
    have hB_nn : 0 ≤ B_fac := by dsimp only [B_fac]; positivity
    have hβ16_eq : β ^ ((1 : ℝ) / 32) * β ^ ((1 : ℝ) / 32) = β ^ ((1 : ℝ) / 16) := by
      rw [← Real.rpow_add hβ0]; congr 1; norm_num
    have hterm_l : ∀ l : Fin L_blk,
        (if l.val < 2 then 1 else bt.C_pt * 2 ^ s * (l.val : ℝ) ^ (-s)) *
          ((8 * (d : ℝ) + 1) * (4 * (d : ℝ) + 3) ^ d * C_d7 * β ^ ((1 : ℝ) / 32) *
            (1 + (rRad l.val + 2 * (d : ℝ) + 1) / Real.sqrt β) ^ d) ≤
        B_fac * β ^ ((1 : ℝ) / 16) *
          (if l.val < 2 then 2 else bt.C_pt * 2 ^ s * ((l.val : ℝ) ^ (-s) + 2 ^ s * β ^ (-s))) := by
      intro l
      have hv := hvol_le l.val
      have hfac_eq : ((8 * (d : ℝ) + 1) * (4 * (d : ℝ) + 3) ^ d * C_d7 * β ^ ((1 : ℝ) / 32)) *
          ((4 * (d : ℝ) + 6) ^ d * β ^ ((1 : ℝ) / 32) * (1 + (((l.val : ℝ) + 2) / β) ^ s)) =
          B_fac * β ^ ((1 : ℝ) / 16) * (1 + (((l.val : ℝ) + 2) / β) ^ s) := by
        dsimp only [B_fac]
        calc _ = ((8 * (d : ℝ) + 1) * (4 * (d : ℝ) + 3) ^ d * (4 * (d : ℝ) + 6) ^ d * C_d7) *
              (β ^ ((1 : ℝ) / 32) * β ^ ((1 : ℝ) / 32)) * (1 + (((l.val : ℝ) + 2) / β) ^ s) := by ring
          _ = _ := by rw [hβ16_eq]
      have hstep1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (8 * (d : ℝ) + 1) * (4 * (d : ℝ) + 3) ^ d * C_d7 * β ^ ((1 : ℝ) / 32)))
        (show 0 ≤ (if l.val < 2 then 1 else bt.C_pt * 2 ^ s * (l.val : ℝ) ^ (-s)) by
          have := bt.hC_pt
          split <;> positivity)
      rw [hfac_eq] at hstep1
      refine hstep1.trans ?_
      split_ifs with hl2
      · rw [one_mul]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hle1 : ((l.val : ℝ) + 2) / β ≤ 1 := by
          rw [div_le_one hβ0]
          have : (l.val : ℝ) ≤ 1 := by exact_mod_cast (show l.val ≤ 1 by omega)
          linarith
        have hrp1 : (((l.val : ℝ) + 2) / β) ^ s ≤ 1 := Real.rpow_le_one (by positivity) hle1 (by linarith)
        linarith
      · have hlpos : (0 : ℝ) < (l.val : ℝ) := Nat.cast_pos.mpr (by omega)
        have hl2R : (2 : ℝ) ≤ (l.val : ℝ) := by exact_mod_cast (show 2 ≤ l.val by omega)
        have hrat : (l.val : ℝ) ^ (-s) * (((l.val : ℝ) + 2) / β) ^ s ≤ 2 ^ s * β ^ (-s) := by
          rw [Real.div_rpow (by positivity) hβ0.le, div_eq_mul_inv, ← Real.rpow_neg hβ0.le, ← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [Real.rpow_neg hlpos.le, ← div_eq_inv_mul, ← Real.div_rpow (by positivity) hlpos.le]
          apply Real.rpow_le_rpow (by positivity) _ (by linarith)
          rw [div_le_iff₀ hlpos]; linarith
        have hmul_le : (l.val : ℝ) ^ (-s) * (1 + (((l.val : ℝ) + 2) / β) ^ s) ≤ (l.val : ℝ) ^ (-s) + 2 ^ s * β ^ (-s) := by
          linarith [hrat]
        have hrew : bt.C_pt * 2 ^ s * (l.val : ℝ) ^ (-s) * (B_fac * β ^ ((1 : ℝ) / 16) * (1 + (((l.val : ℝ) + 2) / β) ^ s)) =
            B_fac * β ^ ((1 : ℝ) / 16) * (bt.C_pt * 2 ^ s * ((l.val : ℝ) ^ (-s) * (1 + (((l.val : ℝ) + 2) / β) ^ s))) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul_le (by have := bt.hC_pt; positivity)) (by positivity)
    -- Elementary `p`-series bound `∑_{l=2}^{L_blk-1} l^(-s) ≤ 1 + 1 / (s - 1)`:
    have hpser : ∑ l ∈ (Finset.univ : Finset (Fin L_blk)).filter (fun l => ¬ l.val < 2), (l.val : ℝ) ^ (-s) ≤
        1 + 1 / (s - 1) := by
      have htele : ∀ n : ℕ, 2 ≤ n →
          (n : ℝ) ^ (-s) ≤ (((n - 1 : ℕ) : ℝ) ^ (1 - s) - (n : ℝ) ^ (1 - s)) / (s - 1) := by
        intro n hn
        have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn_eq : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hcont : ContinuousOn (fun t : ℝ => t ^ (1 - s)) (Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ)) :=
          ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (lt_of_lt_of_le hn1 ht.1).ne')
        have hderiv : ∀ t ∈ Set.Ioo ((n - 1 : ℕ) : ℝ) (n : ℝ),
            HasDerivAt (fun x : ℝ => x ^ (1 - s)) ((1 - s) * t ^ (-s)) t := fun t ht => by
          have ht0 : 0 < t := lt_trans hn1 ht.1
          simpa [show (1 - s) - 1 = -s by ring] using (hasDerivAt_id t).rpow_const (p := 1 - s) (Or.inl ht0.ne')
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (1 - s))
          (fun t => (1 - s) * t ^ (-s)) (by linarith : ((n - 1 : ℕ) : ℝ) < (n : ℝ)) hcont hderiv
        have hξ0 : 0 < ξ := lt_trans hn1 hξ.1
        have hle_n : (n : ℝ) ^ (-s) ≤ ξ ^ (-s) := Real.rpow_le_rpow_of_nonpos hξ0 hξ.2.le (by linarith)
        have hdiff : (n : ℝ) ^ (1 - s) - ((n - 1 : ℕ) : ℝ) ^ (1 - s) = (1 - s) * ξ ^ (-s) := by
          have hden : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by linarith
          rw [hden, div_one] at hslope; exact hslope.symm
        rw [le_div_iff₀ (by linarith : 0 < s - 1)]; linarith only [hdiff, mul_le_mul_of_nonneg_right hle_n (sub_nonneg.mpr hs1.le)]
      have hsub_range : ∑ l ∈ (Finset.univ : Finset (Fin L_blk)).filter (fun l => ¬ l.val < 2), (l.val : ℝ) ^ (-s) ≤
          ∑ n ∈ Finset.Ico 2 L_blk, (((n - 1 : ℕ) : ℝ) ^ (1 - s) - (n : ℝ) ^ (1 - s)) / (s - 1) := by
        have hrew : ∑ l ∈ (Finset.univ : Finset (Fin L_blk)).filter (fun l => ¬ l.val < 2), (l.val : ℝ) ^ (-s) =
            ∑ n ∈ Finset.Ico 2 L_blk, (n : ℝ) ^ (-s) := by
          refine Finset.sum_bij (fun l _ => l.val) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro l hl; exact Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hl).2; omega, l.isLt⟩
          · intro a _ b _ h; exact Fin.ext h
          · intro n hn; exact ⟨⟨n, (Finset.mem_Ico.mp hn).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              exact not_lt.mpr (Finset.mem_Ico.mp hn).1⟩, rfl⟩
        rw [hrew]; exact Finset.sum_le_sum (fun n hn => htele n (Finset.mem_Ico.mp hn).1)
      refine hsub_range.trans ?_
      rw [← Finset.sum_div]
      have hsum_tele : ∑ n ∈ Finset.Ico 2 L_blk, (((n - 1 : ℕ) : ℝ) ^ (1 - s) - (n : ℝ) ^ (1 - s)) ≤ 1 := by
        by_cases hL2 : L_blk ≤ 2
        · have hempty : Finset.Ico 2 L_blk = ∅ := Finset.Ico_eq_empty_of_le hL2
          rw [hempty, Finset.sum_empty]; norm_num
        · have hrew2 : ∑ n ∈ Finset.Ico 2 L_blk, (((n - 1 : ℕ) : ℝ) ^ (1 - s) - (n : ℝ) ^ (1 - s)) =
              ∑ k ∈ Finset.range (L_blk - 2), (((k + 1 : ℕ) : ℝ) ^ (1 - s) - ((k + 2 : ℕ) : ℝ) ^ (1 - s)) := by
            refine Finset.sum_bij (fun n _ => n - 2) ?_ ?_ ?_ ?_
            · intro n hn; have := Finset.mem_Ico.mp hn; exact Finset.mem_range.mpr (by omega)
            · intro a ha b hb h; have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega
            · intro k hk; exact ⟨k + 2, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩
            · intro n hn; have := (Finset.mem_Ico.mp hn).1
              congr 2 <;> congr 1 <;> omega
          rw [hrew2]
          have ht := Finset.sum_range_sub' (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (1 - s)) (L_blk - 2)
          have hsub_eq : ∑ k ∈ Finset.range (L_blk - 2), (((k + 1 : ℕ) : ℝ) ^ (1 - s) - ((k + 2 : ℕ) : ℝ) ^ (1 - s)) =
              ((1 : ℕ) : ℝ) ^ (1 - s) - (((L_blk - 2 + 1 : ℕ) : ℝ) ^ (1 - s)) := by
            simpa [Nat.add_assoc] using ht
          rw [hsub_eq, Nat.cast_one, Real.one_rpow]
          linarith [Real.rpow_nonneg (Nat.cast_nonneg (L_blk - 2 + 1)) (1 - s)]
      have hdiv_le : (∑ n ∈ Finset.Ico 2 L_blk, (((n - 1 : ℕ) : ℝ) ^ (1 - s) - (n : ℝ) ^ (1 - s))) / (s - 1) ≤
          1 / (s - 1) := div_le_div_of_nonneg_right hsum_tele (by linarith)
      linarith
    calc ∑ l : Fin L_blk, _
        ≤ ∑ l : Fin L_blk, B_fac * β ^ ((1 : ℝ) / 16) *
            (if l.val < 2 then 2 else bt.C_pt * 2 ^ s * ((l.val : ℝ) ^ (-s) + 2 ^ s * β ^ (-s))) :=
          Finset.sum_le_sum (fun l _ => hterm_l l)
      _ = B_fac * β ^ ((1 : ℝ) / 16) * ∑ l : Fin L_blk,
            (if l.val < 2 then 2 else bt.C_pt * 2 ^ s * ((l.val : ℝ) ^ (-s) + 2 ^ s * β ^ (-s))) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ B_fac * β ^ ((1 : ℝ) / 16) * (4 + bt.C_pt * 2 ^ s * (1 + 1 / (s - 1) + 5 * 2 ^ s)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin L_blk => l.val < 2)]
          have hlt2_sum : (∑ l ∈ (Finset.univ : Finset (Fin L_blk)).filter (fun l => l.val < 2),
              if l.val < 2 then (2 : ℝ) else bt.C_pt * 2 ^ s * ((l.val : ℝ) ^ (-s) + 2 ^ s * β ^ (-s))) ≤ 4 := by
            have h1 : ∀ l ∈ (Finset.univ : Finset (Fin L_blk)).filter (fun l => l.val < 2),
                (if l.val < 2 then (2 : ℝ) else bt.C_pt * 2 ^ s * ((l.val : ℝ) ^ (-s) + 2 ^ s * β ^ (-s))) = 2 :=
              fun l hl => if_pos (Finset.mem_filter.mp hl).2
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
            have hcard2 : ((Finset.univ : Finset (Fin L_blk)).filter (fun l => l.val < 2)).card ≤ 2 := by
              have hinj : Set.InjOn (fun l : Fin L_blk => l.val) ((Finset.univ : Finset (Fin L_blk)).filter (fun l => l.val < 2)) :=
                fun a _ b _ h => Fin.ext h
              have hsub : ((Finset.univ : Finset (Fin L_blk)).filter (fun l => l.val < 2)).image (fun l => l.val) ⊆ Finset.range 2 := by
                intro n hn; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hn
                exact Finset.mem_range.mpr (Finset.mem_filter.mp hl).2
              rw [← Finset.card_image_of_injOn hinj]
              exact (Finset.card_le_card hsub).trans (by simp)
            have hcard2R : (((Finset.univ : Finset (Fin L_blk)).filter (fun l => l.val < 2)).card : ℝ) ≤ 2 := by
              exact_mod_cast hcard2
            linarith
          have hge2_sum : (∑ l ∈ (Finset.univ : Finset (Fin L_blk)).filter (fun l => ¬ l.val < 2),
              if l.val < 2 then (2 : ℝ) else bt.C_pt * 2 ^ s * ((l.val : ℝ) ^ (-s) + 2 ^ s * β ^ (-s))) ≤
              bt.C_pt * 2 ^ s * (1 + 1 / (s - 1) + 5 * 2 ^ s) := by
            have h1 : ∀ l ∈ (Finset.univ : Finset (Fin L_blk)).filter (fun l => ¬ l.val < 2),
                (if l.val < 2 then (2 : ℝ) else bt.C_pt * 2 ^ s * ((l.val : ℝ) ^ (-s) + 2 ^ s * β ^ (-s))) =
                bt.C_pt * 2 ^ s * ((l.val : ℝ) ^ (-s) + 2 ^ s * β ^ (-s)) :=
              fun l hl => if_neg (Finset.mem_filter.mp hl).2
            rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_add_distrib]
            apply mul_le_mul_of_nonneg_left _ (by have := bt.hC_pt; positivity)
            apply sum_mono_pair hpser
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard_le : (((Finset.univ : Finset (Fin L_blk)).filter (fun l => ¬ l.val < 2)).card : ℝ) ≤ 5 * β ^ s := by
              have h1 : ((Finset.univ : Finset (Fin L_blk)).filter (fun l => ¬ l.val < 2)).card ≤ L_blk := by
                simpa using Finset.card_filter_le (Finset.univ : Finset (Fin L_blk)) _
              have h1R : (((Finset.univ : Finset (Fin L_blk)).filter (fun l => ¬ l.val < 2)).card : ℝ) ≤ (L_blk : ℝ) := by
                exact_mod_cast h1
              have hβs1 : 1 ≤ β ^ s := Real.one_le_rpow hβ1 (by linarith)
              linarith [hLblk_le]
            calc _ ≤ (5 * β ^ s) * (2 ^ s * β ^ (-s)) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
              _ = 5 * 2 ^ s * (β ^ s * β ^ (-s)) := by ring
              _ = 5 * 2 ^ s := by rw [← Real.rpow_add hβ0, add_neg_cancel, Real.rpow_zero, mul_one]
          exact sum_mono_pair hlt2_sum hge2_sum
      _ = C_in * β ^ ((1 : ℝ) / 16) := by dsimp only [C_in, B_fac]; ring
  -- Second, bound the outside sum over `l : Fin L_blk`:
  have hsum_out : ∑ _l : Fin L_blk, ((d : ℝ) * K ^ pMom * β ^ (-(ν * (pMom : ℝ)))) *
        ((4 * p * (R_u : ℝ)) + C_d7 * β ^ ((1 : ℝ) / 32) * (1 + (A_big + 1) / Real.sqrt β) ^ d) ≤
      C_out * K ^ pMom * β ^ (2 * s ^ 2 + 1 - ν * (pMom : ℝ)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hL5 : (L_blk : ℝ) ≤ 5 * β ^ s := by
      have hβs1 : 1 ≤ β ^ s := Real.one_le_rpow hβ1 (by linarith); linarith [hLblk_le]
    -- Wait: `(L_blk) * (4 * p * R_u) ≤ 5 * β^s * 4 = 20 * β^s`! Let's bound `4 * p * R_u ≤ 4` cleanly, wait:
    -- `C_out` has `8` instead of `20`, let's check: `4 * p * R_u ≤ 4`, so `5 * β^s * 4 = 20 * β^s`,
    -- and since `β ≥ 16` and `s ≥ 3/2`, `20 * β^s ≤ 8 * β^(2*s^2 + 1)` because `β^(2*s^2 + 1 - s) ≥ 16^4 > 3`!
    have hβ_big : 20 * β ^ s ≤ 8 * β ^ (2 * s ^ 2 + 1) := by
      have hexp : (1 : ℝ) ≤ 2 * s ^ 2 + 1 - s := by nlinarith only [hs_ge]
      have h1 : 16 ≤ β ^ (2 * s ^ 2 + 1 - s) := by
        calc (16 : ℝ) ≤ β := hβ16
          _ = β ^ (1 : ℝ) := (Real.rpow_one β).symm
          _ ≤ β ^ (2 * s ^ 2 + 1 - s) := Real.rpow_le_rpow_of_exponent_le hβ1 hexp
      have hsplit : β ^ (2 * s ^ 2 + 1) = β ^ s * β ^ (2 * s ^ 2 + 1 - s) := by
        rw [← Real.rpow_add hβ0]; congr 1; ring
      rw [hsplit]; nlinarith only [h1, Real.rpow_pos_of_pos hβ0 s]
    have hA_vol : (1 + (A_big + 1) / Real.sqrt β) ^ d ≤ (3 * C_A) ^ d * β ^ ((d : ℝ) * (s - 1 / 2)) := by
      have hβsm_ge1 : 1 ≤ β ^ (s - 1 / 2) := Real.one_le_rpow hβ1 (by linarith)
      have hsq_ge1 : 1 ≤ Real.sqrt β := by rw [Real.le_sqrt (by norm_num) hβ0.le]; linarith
      have hAdiv : A_big / Real.sqrt β = C_A * β ^ (s - 1 / 2) := by
        dsimp only [A_big]; rw [Real.sqrt_eq_rpow, mul_div_assoc, Real.rpow_sub hβ0]
      have hbase : 1 + (A_big + 1) / Real.sqrt β ≤ 3 * C_A * β ^ (s - 1 / 2) := by
        rw [add_div, hAdiv]
        have h1sq : 1 / Real.sqrt β ≤ 1 := div_le_one_of_le₀ hsq_ge1 (by positivity)
        linarith only [h1sq, one_le_mul_of_one_le_of_one_le hCA1 hβsm_ge1]
      calc (1 + (A_big + 1) / Real.sqrt β) ^ d ≤ (3 * C_A * β ^ (s - 1 / 2)) ^ d :=
            pow_le_pow_left₀ (by positivity) hbase d
        _ = (3 * C_A) ^ d * (β ^ (s - 1 / 2)) ^ d := mul_pow _ _ _
        _ = (3 * C_A) ^ d * β ^ ((d : ℝ) * (s - 1 / 2)) := by
            rw [← Real.rpow_natCast (β ^ (s - 1 / 2)) d, ← Real.rpow_mul hβ0.le]; congr 2; ring
    have hterm2 : 5 * β ^ s * (C_d7 * β ^ ((1 : ℝ) / 32) * (1 + (A_big + 1) / Real.sqrt β) ^ d) ≤
        5 * C_d7 * (3 * C_A) ^ d * β ^ (2 * s ^ 2 + 1) := by
      calc 5 * β ^ s * (C_d7 * β ^ ((1 : ℝ) / 32) * (1 + (A_big + 1) / Real.sqrt β) ^ d)
          ≤ 5 * β ^ s * (C_d7 * β ^ ((1 : ℝ) / 32) * ((3 * C_A) ^ d * β ^ ((d : ℝ) * (s - 1 / 2)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA_vol (by positivity)) (by positivity)
        _ = 5 * C_d7 * (3 * C_A) ^ d * (β ^ s * β ^ ((1 : ℝ) / 32) * β ^ ((d : ℝ) * (s - 1 / 2))) := by ring
        _ ≤ 5 * C_d7 * (3 * C_A) ^ d * β ^ (2 * s ^ 2 + 1) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [← Real.rpow_add hβ0, ← Real.rpow_add hβ0]
            apply Real.rpow_le_rpow_of_exponent_le hβ1
            have hd_eq : (d : ℝ) = 2 * s := by dsimp only [s]; ring
            rw [hd_eq]; linarith only
    have hcomb_blk : (L_blk : ℝ) * ((4 * p * (R_u : ℝ)) + C_d7 * β ^ ((1 : ℝ) / 32) * (1 + (A_big + 1) / Real.sqrt β) ^ d) ≤
        (8 + 5 * C_d7 * (3 * C_A) ^ d) * β ^ (2 * s ^ 2 + 1) := by
      have h1 : (L_blk : ℝ) * (4 * p * (R_u : ℝ)) ≤ 20 * β ^ s := by
        have h4 : 4 * p * (R_u : ℝ) ≤ 4 := by linarith [hRu_p_le]
        calc (L_blk : ℝ) * (4 * p * (R_u : ℝ)) ≤ (5 * β ^ s) * 4 :=
              mul_le_mul hL5 h4 (by positivity) (by positivity)
          _ = 20 * β ^ s := by ring
      have h2 : (L_blk : ℝ) * (C_d7 * β ^ ((1 : ℝ) / 32) * (1 + (A_big + 1) / Real.sqrt β) ^ d) ≤
          5 * C_d7 * (3 * C_A) ^ d * β ^ (2 * s ^ 2 + 1) :=
        (mul_le_mul_of_nonneg_right hL5 (by positivity)).trans hterm2
      rw [mul_add]; linarith only [h1, hβ_big, h2]
    have hpow_comb : β ^ (-(ν * (pMom : ℝ))) * β ^ (2 * s ^ 2 + 1) = β ^ (2 * s ^ 2 + 1 - ν * (pMom : ℝ)) := by
      rw [← Real.rpow_add hβ0]; congr 1; ring
    calc (L_blk : ℝ) * (((d : ℝ) * K ^ pMom * β ^ (-(ν * (pMom : ℝ)))) *
            ((4 * p * (R_u : ℝ)) + C_d7 * β ^ ((1 : ℝ) / 32) * (1 + (A_big + 1) / Real.sqrt β) ^ d))
        = ((d : ℝ) * K ^ pMom * β ^ (-(ν * (pMom : ℝ)))) *
            ((L_blk : ℝ) * ((4 * p * (R_u : ℝ)) + C_d7 * β ^ ((1 : ℝ) / 32) * (1 + (A_big + 1) / Real.sqrt β) ^ d)) := by ring
      _ ≤ ((d : ℝ) * K ^ pMom * β ^ (-(ν * (pMom : ℝ)))) *
            ((8 + 5 * C_d7 * (3 * C_A) ^ d) * β ^ (2 * s ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left hcomb_blk (by positivity)
      _ = C_out * K ^ pMom * (β ^ (-(ν * (pMom : ℝ))) * β ^ (2 * s ^ 2 + 1)) := by dsimp only [C_out]; ring
      _ = _ := by rw [hpow_comb]
  refine hpart_blk.trans ?_
  calc ∑ l : Fin L_blk, blockSum l.val
      ≤ ∑ l : Fin L_blk,
          ((if l.val < 2 then 1 else bt.C_pt * 2 ^ s * (l.val : ℝ) ^ (-s)) *
            ((8 * (d : ℝ) + 1) * (4 * (d : ℝ) + 3) ^ d * C_d7 * β ^ ((1 : ℝ) / 32) *
              (1 + (rRad l.val + 2 * (d : ℝ) + 1) / Real.sqrt β) ^ d) +
          ((d : ℝ) * K ^ pMom * β ^ (-(ν * (pMom : ℝ)))) *
            ((4 * p * (R_u : ℝ)) + C_d7 * β ^ ((1 : ℝ) / 32) * (1 + (A_big + 1) / Real.sqrt β) ^ d)) :=
        Finset.sum_le_sum (fun l _ => hblock_split l.val)
    _ = (∑ l : Fin L_blk, _) + (∑ _l : Fin L_blk, _) := Finset.sum_add_distrib
    _ ≤ C_in * β ^ ((1 : ℝ) / 16) + C_out * K ^ pMom * β ^ (2 * s ^ 2 + 1 - ν * (pMom : ℝ)) :=
        sum_mono_pair hsum_in hsum_out

end
end TothOCW
