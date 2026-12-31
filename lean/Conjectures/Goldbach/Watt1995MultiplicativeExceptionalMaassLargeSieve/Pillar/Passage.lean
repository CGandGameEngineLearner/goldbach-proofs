import Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieve.Pillar.Smooth
-- SPDX-License-Identifier: Apache-2.0

/-! ### Pass -/

/-! Mellin inversion for a sharp interval in the completed frequency. -/

noncomputable section
namespace WattSpec
open Finset Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open WattMean (piece piece_slot elevation debit phase)
open scoped ComplexConjugate FourierTransform

variable {δ R C K L U V H A Q : ℝ} {r s M N m n k : ℕ} {T : Finset ℕ} {ε : ℤ}

lemma trace_piece (hr : 0 < r) (hs : 0 < s) (hC : 0 < C)
    (hM : 1 ≤ M) (hl : k ≤ M) (hT : Slot T N) (F : ℕ → ℝ → ℂ) (G : ℝ → ℂ) (d : ℕ → ℂ) (ξ η : ℝ) :
    ∑ m ∈ piece M k, ∑ n ∈ T, ∑ c ∈ spanC C, (curved r s M N C ε d m n c) *
       (𝓕 (F n) ξ * 𝓕 G η) * wave ((ξ-η)*coord C c + η*(2*shift M m)) =
      𝓕 G η * trace r s ε (scale r s C M N) (linear (-(ξ-η))) (piece M k) T
        (WattMean.phase M (-(ξ+η))) (rtCoeff N F d ξ η) := by
  rw [trace,mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [geom_sum hr hs hC (piece_slot hM hl) hT hm hn,mul_sum,mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [triple_phase (shift M m) (shift N n),WattMean.phase,neg_mul (ξ+η),wave_conj,
    rtCoeff,curved,linear]
  ring

def logPiece (r s M k : ℕ) (C : ℝ) (ε : ℤ) (T : Finset ℕ)
    (d : ℕ → ℂ) (F : ℕ → ℝ → ℂ) (G : ℝ → ℂ) :=
  ∑ m ∈ piece M k, ∑ n ∈ T, ∑ c ∈ spanC C,
    d n * kernel r s c ε m n * G (2*shift M m-coord C c) * F n (coord C c)

lemma logPiece_eq (hM : 1 ≤ M) (hl : k ≤ M) (hT : Slot T N)
    (F : ℕ → ℝ → ℂ) (G : ℝ → ℂ) (d : ℕ → ℂ) (hf : ∀ n ∈ T, ∀ u, F n u ≠ 0 → |u| ≤ 2) :
    logPiece r s M k C ε T d F G =
      ∑ m ∈ piece M k, ∑ n ∈ T, ∑ c ∈ spanC C,
        (curved r s M N C ε d m n c) *
          G (2*shift M m - coord C c) * F n (coord C c) := by
  refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => sum_congr rfl fun c _ => ?_
  by_cases h : F n (coord C c) = 0
  · rw [h,mul_zero,mul_zero]
  have hv : |shift M m + shift N n - coord C c| ≤ 4 :=
    (abs_sub ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans
      (by linarith [(piece_slot hM hl).shift_le hm,hT.shift_le hn,hf n hn _ h]))
  rw [curved,cut_one hv,mul_one]

lemma separate_piece {J : ℝ} (M k : ℕ) (T W : Finset ℕ) (a : ℕ → ℕ → ℕ → ℂ) (x : ℕ → ℝ)
    (F : ℕ → ℝ → ℂ) (G : ℝ → ℂ) (hf : ∀ n ∈ T, Envelope₁₀ (F n) K) (hg : Envelope₁₀ G L)
    (h : ∀ ξ η, ‖∑ m ∈ piece M k, ∑ n ∈ T, ∑ c ∈ W, a m n c *
       (𝓕 (F n) ξ * 𝓕 G η) * wave ((ξ-η)*x c + η*(2*shift M m))‖ ≤
      J * cap₈ ξ * major₁₀ K ξ * (cap₈ η * major₁₀ L η)) :
    ‖∑ m ∈ piece M k, ∑ n ∈ T, ∑ c ∈ W,
      a m n c * G (2*shift M m - x c) * F n (x c)‖ ≤ J * tax₁₀ L * tax₁₀ K := by
  have h' := separate_shift₁₀ (J:=J) (K:=K) (L:=L) (piece M k ×ˢ T ×ˢ W)
    (fun p => a p.1 p.2.1 p.2.2) (fun p => x p.2.2) (fun p => 2*shift M p.1)
    (fun p => F p.2.1) (fun _ => G) (fun p hp => hf _ (mem_product.mp (mem_product.mp hp).2).1)
    (fun _ _ => hg) (by simpa only [sum_product] using h)
  simpa only [sum_product] using h'

variable {F : ℕ → ℝ → ℂ} {d : ℕ → ℂ}

lemma right10 (hF : ∀ n ∈ T, Envelope₁₀ (F n) K)
    (hd : coeffSq T d ≤ N*V^2) (ξ η : ℝ) :
    coeffSq T (rtCoeff N F d ξ η) ≤ N*(V*major₁₀ K ξ)^2 := by
  calc
    _ ≤ ∑ n ∈ T, ‖d n‖^2 * (major₁₀ K ξ)^2 := by
      refine sum_le_sum fun n hn => ?_
      rw [rtCoeff,norm_mul,norm_wave,mul_one,norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) ((hF n hn).hat ξ) 2) (sq_nonneg _)
    _ ≤ _ := by
      rw [←sum_mul,mul_pow V,←mul_assoc]
      exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)


set_option maxHeartbeats 800000 in
lemma averaged_trace (hR : 0 < R) (h : WattMean.Uniform δ R)
    (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s) (he : |ε| = 1)
    (hQ : 0 < Q) (hq : (↑(r*s:ℕ):ℝ) ≤ 4*Q)
    {X : ℝ} (hx : 0 < X) (hM : 1 ≤ M) (hl : k ≤ M) (hT : Slot T N)
    (hv : 0 ≤ V) (hd : coeffSq T d ≤ N*V^2)
    (ξ : ℝ) {φ : ℝ → ℂ} (ht : WattMean.Test6 φ K) :
    ‖trace r s ε X φ (piece M k) T (WattMean.phase M ξ) d‖ ≤
      K * R * (6*(1+|ξ|)) * V * Real.sqrt (debit hM Q k (r*s)) *
        WattMean.profile δ X Q (r*s) M N := by
  have h₀ := Nat.mul_pos hr hs
  have he' := WattMean.elevation_pos Q hM
  have ht' := h hr hs hrs he hx he' (piece_slot hM hl) hT (WattMean.phase M ξ) d ht
  have h₁ := WattMean.debit_sqrt hM hQ hl h₀ hq ε ξ δ
  have h₂ := pay_sq hv hd δ (r*s)
  have hf := WattMean.front_nn X
  have hg := one_pos.trans_le (WattMean.loss_one (1/X) (elevation Q M) (height (r*s) N))
  have hk := ht.nn
  have hn := size_nn δ (r*s) M
  have hb := mul_nonneg hf hg.le
  refine ht'.trans ?_
  unfold WattMean.weight
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hb) h₂
    (Real.sqrt_nonneg _) (by positivity)) (by positivity : 0 ≤ K*R)).trans_eq ?_
  unfold WattMean.profile WattMean.mainPower
  ring

set_option maxHeartbeats 900000 in
theorem piece_bound (hR : 0 < R) (h : WattMean.Uniform δ R)
    (hH : 0 < H) (ht : ∀ ξ, WattMean.Test6 (linear ξ) (H*(1+|ξ|)^6))
    (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s) (he : |ε| = 1) (hC : 0 < C)
    (hQ : 0 < Q) (hq : (↑(r*s:ℕ):ℝ) ≤ 4*Q)
    (hM : 1 ≤ M) (hl : k ≤ M) (hT : Slot T N) (F : ℕ → ℝ → ℂ) (G : ℝ → ℂ) (d : ℕ → ℂ)
    (hf : ∀ n ∈ T, ∀ u, F n u ≠ 0 → |u| ≤ 2)
    (hk : 0 ≤ K) (hF : ∀ n ∈ T, Envelope₁₀ (F n) K) (hG : Envelope₁₀ G L)
    (hv : 0 ≤ V) (hd : coeffSq T d ≤ N*V^2) :
    ‖logPiece r s M k C ε T d F G‖ ≤
      H * R * 6 * V * Real.sqrt (debit hM Q k (r*s)) *
        WattMean.profile δ (scale r s C M N) Q (r*s) M N * tax₁₀ L * tax₁₀ K := by
  rw [logPiece_eq hM hl hT F G d hf]
  refine separate_piece _ _ _ _ _ _ F G hF hG ?_
  intro ξ η
  rw [trace_piece hr hs hC hM hl hT,norm_mul]
  have hv' := mul_nonneg hv (major₁₀_nn hk ξ)
  have hx := scale_pos hr hs hC hM hT.one
  have hp := WattMean.profile_nn δ (scale r s C M N) Q (r*s) M N
  have h₁ := major₁₀_nn hk ξ
  have h₂ := major₁₀_nn hG.nn η
  have h₃ := averaged_trace hR h hr hs hrs he hQ hq hx hM hl hT hv'
    (right10 hF hd ξ η) (-(ξ+η)) (ht (-(ξ-η)))
  refine (mul_le_mul (hG.hat η) h₃ (norm_nonneg _) h₂).trans ?_
  let P := WattMean.profile δ (scale r s C M N) Q (r*s) M N
  let D := Real.sqrt (debit hM Q k (r*s))
  have hP : 0 ≤ P := hp
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  calc
    _ = H*R*6*V*D*P*major₁₀ K ξ*major₁₀ L η * ((1+|-(ξ-η)|)^6*(1+|-(ξ+η)|)) := by
      unfold P D; ring
    _ ≤ H*R*6*V*D*P*major₁₀ K ξ*major₁₀ L η * (cap₈ ξ * cap₈ η) :=
      mul_le_mul_of_nonneg_left (modulation₁₀ ξ η) (by positivity)
    _ = _ := by unfold P D; ring

end WattSpec
end

/-! ### PieceBlock -/

/-! The bound with the interval cost, before summation over levels. -/

noncomputable section
namespace WattSum
open Finset MeasureTheory WattEnergy WattSpec
open WattMean (debit piece piece_slot)
open Goldbach.Dyadic2k.HighModulus.BilateralLocal

variable {B : ℕ → ℝ} {M N m n r s k : ℕ} {S T : Finset ℕ} {σ : ℤ}
variable {δ V L R A K H J η : ℝ}

namespace Box
variable (p : Box)

lemma piece_eq (a : Data B) (hM : 1 ≤ M) (hl : k ≤ M) (σ : ℤ)
    (r s : ℕ) (T : Finset ℕ) (d : ℕ → ℂ) (y : ℝ) :
    logSum r s p.C (σ*a.sign) (piece M k) T d (p.rightWave a r s y) (p.leftWave σ s y) =
    logPiece r s M k p.C (σ*a.sign) T d (p.rightWave a r s y) (p.leftWave σ s y M) := by
  refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => sum_congr rfl fun c hc => ?_
  have h₀ : m ∈ lane M := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp ((piece_slot hM hl).sub hm)
    rw [lane,mem_Ico]; omega
  rw [mul_assoc (d n * _),mul_assoc (d n * _),p.shifted_wave a hM h₀]

lemma piece_slot_bound (a : Data B)
    (hR : 0 < R) (h : WattMean.Uniform δ R)
    (hH : 0 < H) (ht : ∀ ξ, WattMean.Test6 (linear ξ) (H*(1+|ξ|)^6))
    (hK : 0 < K) (hf : ∀ (r s : ℕ) (x y : ℝ), Envelope₁₀ (a.zLog r s x y) K)
    (hg : ∀ L ξ, |ξ| ≤ L → Envelope₁₀ (twist ξ) (A*(1+L)^10))
    (hr : 0 < r) (hs : s ∈ band p.S) (hrs : r.Coprime s) (hσ : |σ| = 1)
    (hq : (↑(r*s:ℕ):ℝ) ≤ 4*p.Q)
    (hM : 1 ≤ M) (hl : k ≤ M) (hT : Slot T N) (hw : (M:ℝ) ≤ p.window η)
    {d : ℕ → ℂ} (hv : 0 ≤ V) (hd : coeffSq T d ≤ N*V^2) :
    ‖p.block a σ r s (piece M k) T d‖ ≤ p.D * Real.sqrt r *
      (H * R * 6 * V * Real.sqrt (debit hM p.Q k (r*s)) *
        WattMean.profile δ (scale r s p.C M N) p.Q (r*s) M N *
        tax₁₀ (A*(1+45*p.X^η)^10) * tax₁₀ K * 2) := by
  have hs' : 0 < s := (mem_Icc.mp (band_sub _ hs)).1
  have he : |σ*a.sign| = 1 := by rw [abs_mul,hσ,one_mul]; rcases a.hs with h'|h' <;> simp [h']
  rw [p.block_eq a hr hσ,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg p.dp.le (Real.sqrt_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg p.dp.le (Real.sqrt_nonneg _))
  rw [show (2:ℝ) = volume.real ys by rw [ys,Real.volume_real_Icc]; norm_num]
  refine norm_setIntegral_le_of_norm_le_const (by rw [ys,Real.volume_Icc]; exact ENNReal.ofReal_lt_top) ?_
  intro y hy
  rw [p.piece_eq a hM hl]
  exact piece_bound hR h hH ht hr hs' hrs he p.cp p.Q_pos hq hM hl hT _ _ _
    (fun _ _ _ hh => a.zLog_active _ _ _ _ hh) hK.le
    (fun n _ => hf _ _ _ _) (hg _ _ (p.tone_le hs hσ hw hy)) hv hd

end Box

def PieceBound (B : ℕ → ℝ) (η K : ℝ) : Prop :=
  ∀ {p : Box} {r s M N : ℕ} (hp : p.Dyad η r s M N), r.Coprime s →
    ∀ {k : ℕ}, k ≤ M → ∀ {U : Finset ℕ}, Slot U N →
      ∀ {T : ℝ}, Allowance (27*p.X) T → ∀ (a : Data B) {σ : ℤ}, |σ| = 1 →
      ∀ {d : ℕ → ℂ} {V : ℝ}, 0 ≤ V → coeffSq U d ≤ N*V^2 →
      ‖p.block a σ r s (piece M k) U d‖ ≤
        K * V * T * (p.X^η)^18 * Real.sqrt p.N * Real.sqrt p.meanPrice *
          Real.sqrt (debit hp.ml p.Q k (r*s)) / Real.sqrt p.Q

set_option maxHeartbeats 700000 in
lemma piece_blocks (hB : ∀ i, 0 < B i) (hR : 0 < R) (h : WattMean.Uniform η R) :
    ∃ K : ℝ, 0 < K ∧ PieceBound B η K := by
  obtain ⟨H,hH,ht⟩ := WattMean.linear6
  obtain ⟨A,hA,hg⟩ := twist_ten
  obtain ⟨K,hK,hf⟩ := Data.zLog_ten hB
  have h₁ := Box.Dyad.meanFactor_pos
  let J := H * R * 6 * Box.Dyad.meanFactor * tax₁₀ (A*46^10) * tax₁₀ K * 2
  refine ⟨J,by unfold J tax₁₀; positivity,?_⟩
  intro p r s M N hp hrs k hl U hU T hT a σ hσ d V hv hd
  have h₂ := hT.pos
  have h₃ := hp.Z_pos
  have h₄ := p.dp
  have h₅ := p.Q_pos
  have h₆ := WattMean.profile_nn η (WattSpec.scale r s p.C M N) p.Q (r*s) M N
  have h₇ : 0 < tax₁₀ K := by unfold tax₁₀; positivity
  have h₈ : tax₁₀ (A*(1+45*p.X^η)^10) ≤ tax₁₀ (A*46^10) * (p.X^η)^10 := by
    have hx : 1+45*p.X^η ≤ 46*p.X^η := by linarith only [hp.Z_one]
    refine le_trans (b:=tax₁₀ (A*(46*p.X^η)^10)) ?_ ?_
    · unfold tax₁₀
      gcongr
    · exact le_of_eq (by unfold tax₁₀; ring)
  rw [le_div_iff₀ (by positivity)]
  have hb := p.piece_slot_bound a hR h hH ht hK (hf a) hg hp.rp hp.col hrs hσ hp.qu
    hp.ml hl hU hp.mu hv hd
  have ht' := tax₁₀_nn (by positivity : 0 ≤ A*(1+45*p.X^η)^10)
  refine (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)).trans ?_
  let P := WattMean.profile η (WattSpec.scale r s p.C M N) p.Q (r*s) M N
  let W := Real.sqrt (debit hp.ml p.Q k (r*s))
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  calc
    _ = (H*R*6*V*W*tax₁₀ K*2) *
        ((p.D*Real.sqrt r*Real.sqrt p.Q*P) * tax₁₀ (A*(1+45*p.X^η)^10)) := by unfold P W; ring
    _ ≤ (H*R*6*V*W*tax₁₀ K*2) *
        ((Box.Dyad.meanFactor*T*(p.X^η)^8*Real.sqrt p.N*Real.sqrt p.meanPrice) *
        (tax₁₀ (A*46^10) * (p.X^η)^10)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hp.mean_profile_le hT) h₈ ht' (by positivity))
        (by positivity)
    _ = _ := by unfold J W; ring

end WattSum
end

/-! ### PieceSum -/

/-! The interval partition stays fixed when summing the level prices. -/

noncomputable section
namespace WattSum
open Finset WattEnergy WattSpec
open WattMean (debit piece levelC)
variable {p : Box} {M k : ℕ} {η K T C Y : ℝ}

lemma dyadic_piece (ht : Allowance (27*p.X) T) (hy : 1 ≤ Y) (hy' : Y ≤ 6*p.X^2)
    (f : ℕ → ℂ) (hk : 0 ≤ K)
    (h : ∀ {M k : ℕ}, 0 < M → k ≤ M → (M:ℝ) ≤ Y → ‖∑ i ∈ piece M k, f i‖ ≤ K) :
    ‖∑ i ∈ small Y, f i‖ ≤ 16*T*K := by
  let I := range (Nat.log 2 ⌊Y⌋₊+1)
  have hi (i : ℕ) (hi : i ∈ small Y) : Nat.log 2 i ∈ I :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp hi).2))
  rw [←sum_fiberwise_of_maps_to (g := Nat.log 2) (t:=I) hi]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ I, K := by
      refine sum_le_sum fun j hj => ?_
      have hY : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using hy)
      have hM : 2^j ≤ ⌊Y⌋₊ := Nat.pow_le_of_le_log (Nat.ne_of_gt hY)
          (Nat.le_of_lt_succ (mem_range.mp hj))
      have h₀ : 0 < (2:ℕ)^j := by positivity
      have eq : (small Y).filter (fun i => Nat.log 2 i = j) =
          piece (2^j) (min (2*2^j) (⌊Y⌋₊+1) - 2^j) := by
        ext i
        simp only [small,mem_filter,mem_Icc,piece,mem_Ico]
        constructor
        · rintro ⟨⟨hi,hy⟩,he⟩
          have hl := Nat.pow_log_le_self 2 (Nat.ne_of_gt hi)
          have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) i
          rw [he] at hl
          rw [he,pow_succ'] at hu
          omega
        · intro hi
          exact ⟨by omega,Nat.log_eq_of_pow_le_of_lt_pow hi.1 (by rw [pow_succ']; omega)⟩
      rw [eq]
      exact h h₀ (by omega) ((Nat.cast_le.mpr hM).trans (Nat.floor_le (zero_le_one.trans hy)))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, show I.card = _ from card_range _,Nat.cast_add,Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (log_count ht hy hy') hk

namespace Box

lemma sum_debit_sqrt (hc : 0 < C) (h : WattMean.Standard η C) (he : 0 < η)
    (he' : η ≤ 1) (ht : Allowance (27*p.X) T)
    (hm : 0 < M) (hl : k ≤ M) (hmu : (M:ℝ) ≤ p.window η) :
    Real.sqrt (∑ x ∈ p.levels, debit hm p.Q k (level x)) ≤
      Real.sqrt (64*levelC C) * T * p.X^η * Real.sqrt p.Q := by
  have h₁ := WattMean.levelC_pos hc
  have h₂ := ht.pos
  have h₃ := p.xp
  have h₄ := p.Q_pos
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, (sum_level_debit hc h he he' ht hm hl hmu).trans ?_⟩
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt h₄.le,Real.sq_sqrt (by positivity)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_self_pow₀ ht.one (by decide)) (by positivity))
    (sq_nonneg _)) h₄.le

lemma levels_mean (hc : 0 < C) (h : WattMean.Standard η C) (he : 0 < η)
    (he' : η ≤ 1) (ht : Allowance (27*p.X) T)
    (hm : 0 < M) (hl : k ≤ M) (hmu : (M:ℝ) ≤ p.window η)
    (w : ℕ × ℕ → ℝ) (z : ℕ × ℕ → ℂ) (hk : 0 ≤ K)
    (hz : ∀ x ∈ p.levels, ‖z x‖ ≤ K * w x * Real.sqrt (debit hm p.Q k (level x)) /
      Real.sqrt p.Q) :
    ‖∑ x ∈ p.levels, z x‖ ≤ K * Real.sqrt (∑ x ∈ p.levels, (w x)^2) *
      Real.sqrt (64*levelC C) * T * p.X^η := by
  have hq := p.Q_pos
  let u := fun x => Real.sqrt (debit hm p.Q k (level x))
  have hu : ∑ x ∈ p.levels, (u x)^2 = ∑ x ∈ p.levels, debit hm p.Q k (level x) :=
    sum_congr rfl fun x _ => Real.sq_sqrt (WattMean.debit_nn hm hq k _)
  calc
    _ ≤ ∑ x ∈ p.levels, K * w x * u x / Real.sqrt p.Q :=
      (norm_sum_le _ _).trans (sum_le_sum hz)
    _ = K * (∑ x ∈ p.levels, w x * u x) / Real.sqrt p.Q := by
      simp only [mul_sum,sum_div,mul_assoc]
    _ ≤ K * (Real.sqrt (∑ x ∈ p.levels, (w x)^2) * Real.sqrt (∑ x ∈ p.levels, (u x)^2)) /
         Real.sqrt p.Q := by
      gcongr
      exact Real.sum_mul_le_sqrt_mul_sqrt _ w u
    _ ≤ K * (Real.sqrt (∑ x ∈ p.levels, (w x)^2) *
        (Real.sqrt (64*levelC C) * T * p.X^η * Real.sqrt p.Q)) / Real.sqrt p.Q := by
      rw [hu]
      gcongr
      exact sum_debit_sqrt hc h he he' ht hm hl hmu
    _ = _ := by field_simp

end Box
end WattSum
end

/-! ### Price -/

/-! The uniform analytic estimate. The residual factor is displayed explicitly. -/

noncomputable section
namespace WattSum
open WattSpec Finset

variable {θ ε η : ℝ}

lemma power_cost {x H T : ℝ} (hx : 1 ≤ x) (hT : 1 ≤ T) (hH : 0 < H)
    (ht : T^5 ≤ H*x^(ε/2)) (hη : η ≤ ε/28) :
    T^4 * (x^η)^14 ≤ H*x^ε := by
  have hx' := one_pos.trans_le hx
  rw [←Real.rpow_mul_natCast hx'.le]
  have h : η * (↑(14:ℕ):ℝ) ≤ ε/2 := by push_cast; linarith
  calc
    _ ≤ H*x^(ε/2) * x^(ε/2) :=
      mul_le_mul ((pow_le_pow_right₀ hT (by decide)).trans ht)
        (Real.rpow_le_rpow_of_exponent_le hx h) (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc,←Real.rpow_add hx',add_halves]

def Box.quoted (p : Box) (A ε : ℝ) (w : Table) :=
  p.X^ε * Real.sqrt (p.mass w) * Real.sqrt p.N * Real.sqrt A

lemma Box.quoted_nn (p : Box) (A ε : ℝ) (w : Table) : 0 ≤ p.quoted A ε w := by
  have := p.xp
  unfold quoted
  positivity

lemma Box.quoted_mono (p : Box) {A A' : ℝ} (h : A ≤ A') (ε : ℝ) (w : Table) :
    p.quoted A ε w ≤ p.quoted A' ε w := by
  have := p.xp
  unfold quoted
  gcongr

theorem spectral_modes (hg : Spectrum θ) (hθ : 0 ≤ θ) (hθ' : 2*θ ≤ 1)
    (he : 0 < ε) (hη : 0 < η) (hη' : η ≤ 1) (hη'' : η ≤ ε/28)
    {B : ℕ → ℝ} (hb : ∀ j, 0 < B j) :
    ∃ L : ℝ, 0 < L ∧ ∀ p : Box, p.core η → ∀ (a : Data B) w,
      ‖p.trunc η a w‖ ≤ L * p.quoted (p.expense θ) ε w := by
  obtain ⟨R,hR,h⟩ := hg.trace_bound hθ hη hη'
  obtain ⟨K,hK,hb'⟩ := blocks hb hR h hθ hθ'
  obtain ⟨H,hH,hH'⟩ := admissible (by positivity : 0 < ε/2)
  refine ⟨1024*K*H,by positivity,fun p hp a w => ?_⟩
  obtain ⟨T,ht,hT⟩ := hH' p
  refine (Box.trunc_bound hp hη hη' ht hK hb' a w).trans ?_
  rw [mul_assoc (1024*K) (T^4)]
  calc
    _ ≤ 1024*K*(H*p.X^ε) * Real.sqrt (p.mass w) * Real.sqrt p.N *
        Real.sqrt (p.expense θ) := by
      gcongr (1024*K*?_)*_*_*_
      exact power_cost p.hX ht.one hH hT hη''
    _ = _ := by unfold Box.quoted; ring

def BoundAt (A : Box → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℕ → ℝ, (∀ j, 0 < B j) → ∃ K : ℝ, 0 < K ∧
    ∀ p : Box, ∀ a : Data B, ∀ w, ‖p.form a w‖ ≤ K * p.quoted (A p) ε w

theorem spectral_form (hg : Spectrum θ) (hθ : 0 ≤ θ) (hθ' : 2*θ ≤ 1) :
    BoundAt (fun p => max p.budget (p.expense θ)) := by
  intro ε he B hb
  let η := min 1 (ε/28)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨K,hK,hk⟩ := spectral_modes hg hθ hθ' he hη (min_le_left ..) (min_le_right ..) hb
  obtain ⟨L,hL,hl⟩ := (zero_valid (P:=fun _ => True) he).add (remainder_valid he hη) B hb
  obtain ⟨J,hJ,hj⟩ := (estimate_iff.mp complementary ε he) B hb
  refine ⟨K+L+J,by positivity,fun p a w => ?_⟩
  let Y := max p.budget (p.expense θ)
  have hz : 0 ≤ p.quoted Y ε w := p.quoted_nn ..
  have h₀ : p.normal ε w ≤ p.quoted Y ε w := p.quoted_mono (le_max_left ..) ε w
  by_cases hh : p.Tight
  · have hi : ‖p.trunc η a w‖ ≤ K * p.quoted Y ε w := by
      rcases le_or_gt 1 (p.window η) with hw|hw
      · exact (hk p ⟨hh,hw⟩ a w).trans
          (mul_le_mul_of_nonneg_left (p.quoted_mono (le_max_right ..) ε w) hK.le)
      · have ht : p.top η = 0 := 
          Nat.lt_one_iff.mp ((Nat.floor_lt (p.window_pos η).le).mpr (by simpa using hw))
        have hzero : p.trunc η a w = 0 := by simp [Box.trunc,Box.inFreq,ht]
        rw [hzero,norm_zero]
        positivity
    have hd : ‖p.dual a w 0 + p.distant η a w‖ ≤ L * p.quoted Y ε w :=
      (hl p trivial a w).trans (mul_le_mul_of_nonneg_left h₀ hL.le)
    rw [p.split_trunc,add_right_comm,add_comm]
    refine (norm_add_le ..).trans ((add_le_add hi hd).trans ?_)
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hJ.le) hz
  · refine (hj p hh a w).trans ?_
    exact mul_le_mul (le_add_of_nonneg_left (add_pos hK hL).le) h₀ (p.normal_nn ..) (by positivity)

theorem BoundAt.on {A : Box → ℝ} (h : BoundAt A) {P : Box → Prop}
    (ha : ∀ p, P p → A p ≤ p.budget) : Estimate P := by
  rw [estimate_iff]
  intro ε he B hb
  obtain ⟨K,hK,hk⟩ := h ε he B hb
  exact ⟨K,hK,fun p hp a w => (hk p a w).trans
    (mul_le_mul_of_nonneg_left (p.quoted_mono (ha p hp) ε w) hK.le)⟩

theorem spectral_range (hg : Spectrum θ) (hθ : 0 ≤ θ) (hθ' : 2*θ ≤ 1) :
    Estimate (fun p => p.expense θ ≤ p.budget) :=
  (spectral_form hg hθ hθ').on (fun _ hp => max_le le_rfl hp)

theorem quarter_form : BoundAt (fun p => max p.budget (p.expense (1/4))) :=
  spectral_form selberg (by norm_num) (by norm_num)

theorem quarter_range : Estimate (fun p => p.expense (1/4) ≤ p.budget) :=
  spectral_range selberg (by norm_num) (by norm_num)

end WattSum
end

/-! ### Residual -/

/-! Consequences of the unconditional estimate, and a smaller equivalent problem. -/

noncomputable section
namespace WattSum
open WattSpec
namespace Box
variable {θ : ℝ} (p : Box)

lemma expense_le (h : p.excess^(2*θ) ≤ p.penalty) : p.expense θ ≤ p.budget := by
  have := p.width_pos
  have := p.Q_pos
  have := p.np
  refine le_trans ?_ p.off_le
  change p.width * (p.Q+p.N) * _ ≤ p.penalty*(p.Q+p.N)*p.width
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ p.width*(p.Q+p.N))).trans_eq (by ring)

lemma rectangle_ge : p.Q^2 ≤ p.rectangle := by
  rw [sq]
  exact mul_le_mul (le_add_of_nonneg_right p.H_pos.le) (le_add_of_nonneg_right p.np.le)
    p.Q_pos.le (add_pos p.Q_pos p.H_pos).le

lemma excess_le : p.excess ≤ max 1 (p.C^2/p.R) := by
  have := p.rp
  have := p.sp
  have := p.Q_pos
  unfold excess
  refine max_le_max le_rfl ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) p.rectangle_ge).trans_eq ?_
  unfold Q
  field_simp

lemma expense_of_short (θ : ℝ) (h : p.C^2 ≤ p.R) : p.expense θ ≤ p.budget := by
  have h₀ : p.excess = 1 :=
    le_antisymm (p.excess_le.trans (max_le le_rfl ((div_le_one p.rp).mpr h))) p.excess_one
  exact p.expense_le (by rw [h₀,Real.one_rpow]; exact p.onePenalty)

def stubborn (p : Box) : Prop :=
  p.Tight ∧ p.budget < p.expense (1/4)

lemma stubborn.long {p : Box} (hp : p.stubborn) : p.R < p.C^2 :=
  lt_of_not_ge fun h => hp.2.not_ge (p.expense_of_short _ h)

lemma stubborn.high {p : Box} (hp : p.stubborn) :
    p.penalty < Real.sqrt p.excess := by
  by_contra! h
  refine hp.2.not_ge (p.expense_le ?_)
  rw [show (2:ℝ)*(1/4) = 1/2 by norm_num,←Real.sqrt_eq_rpow]
  exact h

end Box

theorem short_c : Estimate (fun p => p.C^2 ≤ p.R) :=
  quarter_range.weaken fun p hp => p.expense_of_short _ hp

theorem selberg_implies (h : Spectrum 0) : Issued := by
  rw [restate]
  exact (spectral_range h le_rfl (by norm_num)).weaken (fun p _ =>
    p.expense_le (by rw [mul_zero,Real.rpow_zero]; exact p.onePenalty))

theorem outside_residual : Estimate (fun p => ¬p.stubborn) := by
  refine (complementary.union quarter_range).weaken ?_
  intro p hp
  by_cases hh : p.Tight
  · exact .inr (le_of_not_gt fun h => hp ⟨hh,h⟩)
  · exact .inl hh

theorem stubborn_iff : Issued ↔ Estimate Box.stubborn := by
  rw [restate]
  exact ⟨fun h => h.weaken (fun _ _ => trivial),fun h =>
    (h.union outside_residual).weaken (fun p _ => Classical.em p.stubborn)⟩

def Residual : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
    Valid ε (fun p => p.stubborn ∧ 1 ≤ p.window η) (modes η)

theorem residual_finite_iff : Issued ↔ Residual := by
  rw [stubborn_iff,estimate_iff]
  constructor
  · exact fun h ε he => ⟨1,one_pos,((valid_iff_finite he one_pos).mp
      (h ε he)).weaken (fun _ h => h.1)⟩
  intro h ε he
  obtain ⟨η,hη,hh⟩ := h ε he
  refine (valid_iff_finite he hη).mpr ?_
  exact (hh.union (empty_valid ε η)).weaken fun p hp =>
      (le_or_gt 1 (p.window η)).imp_left (fun hw => ⟨hp,hw⟩)

end WattSum
end

/-! ### Height -/

/-! Trading the additional height M for a better density factor on the whole box. -/

noncomputable section
namespace WattSpec

variable {u χ : ℝ} {q r s M N : ℕ} {C : ℝ}

lemma rem_area [NeZero q] (hr : 0 < r) (hs : 0 < s) (hC : 0 < C) (hm : 0 < M) (hn : 0 < N)
    (hu : (M:ℝ)*area q M N ≤ u) (hc : 1 ≤ χ) (he : 4*(s:ℝ)^2*C^2*r ≤ u*χ) :
    (M:ℝ)*area q M N * rem q M N (scale r s C M N) ≤ u*χ := by
  have hp := mul_pos (Nat.cast_pos.mpr hm) (area_pos q hm hn)
  have hm' := one_pos.trans_le (top_one (q:=q) M)
  have hn' := height_pos q N
  have htu : (M:ℝ)*area q M N ≤ u*χ := hu.trans (le_mul_of_one_le_right (hp.le.trans hu) hc)
  let X := scale r s C M N
  unfold rem
  rw [mul_max_of_nonneg _ _ hp.le,mul_one]
  apply max_le htu
  rw [←mul_div_assoc, div_le_iff₀ (by positivity),depth,mul_max_of_nonneg _ _ hp.le,mul_one]
  apply max_le (htu.trans (le_mul_of_one_le_right (hp.le.trans htu)
    (one_le_mul_of_one_le_of_one_le (top_one _) (height_one ..))))
  calc
    _ ≤ (M:ℝ) * (2*(M*height q M) * (2*(N*height q N))) * (4*Real.pi/X)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul (height_sum q M hm) (height_sum q N hn)
        (by positivity) (by have := height_pos q M; positivity)) (Nat.cast_nonneg _)) (sq_nonneg _)
    _ = 4*((4*Real.pi/X)^2 * ((M:ℝ)*N))*(top q M*height q N) := by rw [top_eq q hm]; ring
    _ = (4*s^2*C^2*r)*(top q M*height q N) := by
      rw [show (4*Real.pi/X)^2 * ((M:ℝ)*N) = s^2*C^2*r from scale_inv_sq hr hs hC hm hn]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)

def strength (δ θ X : ℝ) (q M N : ℕ) :=
  rem q M N X ^ θ * size δ q M * size δ q N

lemma strength_nn (δ θ X : ℝ) (q M N : ℕ) : 0 ≤ strength δ θ X q M N := by
  have := rem_pos q M N X
  unfold strength size
  positivity

lemma strength_sq (δ θ X : ℝ) {q : ℕ} (hq : 0 < q) (M N : ℕ) :
    strength δ θ X q M N ^ 2 =
      (((M:ℝ)*q)^δ*((N:ℝ)*q)^δ) * ((N:ℝ)/q^2) *
      ((M:ℝ)*area q M N * rem q M N X ^ (2*θ)) := by
  rw [strength,mul_pow,mul_pow,size_sq δ hq,size_sq δ hq,
    two_mul,Real.rpow_add (rem_pos ..),area]
  field_simp

end WattSpec

namespace WattSum.Box
open WattSpec
variable (p : Box)

def ratio := max 1 (p.Q*p.C*p.D / p.rectangle)
def smoothPrice (θ : ℝ) := p.width*(p.Q+p.N)*p.ratio^(2*θ)

lemma ratio_one : 1 ≤ p.ratio := le_max_left ..
lemma ratio_pos : 0 < p.ratio := one_pos.trans_le p.ratio_one
lemma smoothPrice_pos (θ : ℝ) : 0 < p.smoothPrice θ :=
  mul_pos (mul_pos p.width_pos (add_pos p.Q_pos p.np)) (Real.rpow_pos_of_pos p.ratio_pos _)

lemma smooth_xeq (θ : ℝ) :
    p.D^2*p.R*p.Q * (p.N/p.Q^2) * (p.H*p.rectangle*p.ratio^(2*θ)) = p.N*p.smoothPrice θ := by
  have := p.rp
  have := p.sp
  have := p.dp
  unfold smoothPrice rectangle width Q H
  field_simp
  ring

variable {p : Box} {η θ T : ℝ} {r s M L : ℕ}
namespace Dyad
variable (h : p.Dyad η r s M L)

include h
lemma smoother : (M:ℝ)*area (r*s) M L ≤ 192*(p.X^η)^2*(p.H*p.rectangle) := by
  have := area_pos (r*s) h.ml h.ll
  exact (mul_le_mul h.mu h.area_bound this.le (p.window_pos _).le).trans_eq (by rw [window]; ring)

lemma smooth_height : 4*(s:ℝ)^2*p.C^2*r ≤ 192*(p.X^η)^2*(p.H*p.rectangle)*p.ratio := by
  have h₀ := p.rectangle_pos
  have h₁ := p.ratio_pos
  have h₂ := p.sp
  have h₃ := p.rp
  have h₅ := p.cp
  have h₆ := p.dp
  have h₇ := p.H_pos
  have h₄ : p.Q*p.C*p.D ≤ p.rectangle*p.ratio :=
    (div_le_iff₀' h₀).mp (le_max_right ..)
  calc
    _ ≤ 4*(2*p.S)^2*p.C^2*(2*p.R) := by gcongr; exact h.sr; exact h.rr
    _ = 32*p.H*(p.Q*p.C*p.D) := by unfold Q H; field_simp; norm_num
    _ ≤ 32*p.H*(p.rectangle*p.ratio) := by gcongr
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_right (show 32 ≤ 192*(p.X^η)^2 by
        linarith only [one_le_pow₀ (n:=2) h.Z_one]) (show 0 ≤ p.H*(p.rectangle*p.ratio) by positivity)
      linarith only [this]

lemma smooth_area_paid (hθ : 0 ≤ θ) (hθ' : 2*θ ≤ 1) :
    (M:ℝ)*area (r*s) M L * WattSpec.rem (r*s) M L (WattSpec.scale r s p.C M L) ^ (2*θ) ≤
      192*(p.X^η)^2*(p.H*p.rectangle)*p.ratio^(2*θ) := by
  let _ : NeZero (r*s) := ⟨h.qp.ne'⟩
  exact pay_excess (mul_pos (Nat.cast_pos.mpr h.ml) (area_pos _ h.ml h.ll)) h.smoother
    (rem_one ..) p.ratio_one (by positivity) hθ'
    (rem_area h.rp h.sp p.cp h.ml h.ll h.smoother p.ratio_one h.smooth_height)

lemma L_q : (L:ℝ)/(↑(r*s:ℕ):ℝ)^2 ≤ 243*(p.N/p.Q^2) := by
  have := p.Q_pos
  have := p.np
  refine (div_le_div₀ (by positivity) h.lu (by positivity : 0 < (p.Q/9)^2)
    (pow_le_pow_left₀ (by positivity) h.ql 2)).trans_eq ?_
  field_simp; ring

lemma strength_le (hθ : 0 ≤ θ) (hθ' : 2*θ ≤ 1) :
    p.D * Real.sqrt r * Real.sqrt p.Q * strength η θ (scale r s p.C M L) (r*s) M L ≤
      8000 * (p.X^η)^4 * Real.sqrt p.N * Real.sqrt (p.smoothPrice θ) := by
  have hx := h.Z_pos
  have hr := p.rp
  have hq := p.Q_pos
  have hn := p.np
  have he := p.smoothPrice_pos θ
  have ha := area_pos (r*s) h.ml h.ll
  have hb := WattSpec.rem_pos (r*s) M L (scale r s p.C M L)
  have ht := p.H_pos
  have hu := p.rectangle_pos
  have hv := p.ratio_pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt hq.le,
    strength_sq _ _ _ h.qp,mul_pow,mul_pow,Real.sq_sqrt hn.le,Real.sq_sqrt he.le]
  calc
    _ ≤ p.D^2 * (2*p.R) * p.Q *
        ((24*(p.X^η)^3 * (24*(p.X^η)^3)) * (243*(p.N/p.Q^2)) *
          (192*(p.X^η)^2*(p.H*p.rectangle)*p.ratio^(2*θ))) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.rr (sq_nonneg _)) hq.le)
        (mul_le_mul (mul_le_mul (mul_le_mul h.M_loss h.L_loss (by positivity) (by positivity))
          h.L_q (by positivity) (by positivity)) (h.smooth_area_paid hθ hθ') (by positivity)
          (by positivity)) (by positivity) (by positivity)
    _ = (2*24^2*243*192) * (p.X^η)^8 * (p.N*p.smoothPrice θ) := by
      rw [←p.smooth_xeq θ]
      ring
    _ ≤ 8000^2 * (p.X^η)^8 * (p.N*p.smoothPrice θ) := by gcongr; norm_num
    _ = _ := by ring

lemma premium_le (ht : WattEnergy.Allowance (27*p.X) T) (hθ : 0 ≤ θ) (hθ' : 2*θ ≤ 1) :
    p.D * Real.sqrt r * Real.sqrt p.Q * premium η θ (scale r s p.C M L) (r*s) M L ≤
      factor * T * (p.X^η)^8 * Real.sqrt p.N * Real.sqrt (p.smoothPrice θ) := by
  let Y := scale r s p.C M L
  have hy : 0 < Y := h.scale_pos
  have hw : 1+Y ≤ 401*p.X^η := by linarith only [h.Z_one,show Y ≤ _ from h.scale_hi]
  have := p.dp
  have := h.Z_pos
  have := ht.pos
  have hp := strength_nn η θ Y (r*s) M L
  calc
    _ = (1 + |Real.log Y|)*(1+Y)^4 *
        (p.D * Real.sqrt r * Real.sqrt p.Q * strength η θ Y (r*s) M L) := by
      unfold premium strength Y
      ring
    _ ≤ 401*T*(401*p.X^η)^4 * (8000*(p.X^η)^4*Real.sqrt p.N * Real.sqrt (p.smoothPrice θ)) := by
      exact mul_le_mul (mul_le_mul (h.scale_log ht) (pow_le_pow_left₀ (by positivity) hw 4)
        (by positivity) (by positivity)) (h.strength_le hθ hθ') (by positivity) (by positivity)
    _ = _ := by unfold factor; ring

end Dyad
end WattSum.Box
end

/-! ### Cover -/

/-! Replacing a sharp cutoff by a partition of unity. The price of the change
is bounded using only the absolute tail of the original sum. -/

noncomputable section
namespace WattSum
open WattEnergy WattSpec Finset

variable {p : Box} {η T Y K E : ℝ} {B : ℕ → ℝ} {σ : ℤ}

lemma patch_sum (f : ℕ → ℂ) (j : ℕ) :
    ∑ i ∈ range (j+1), ∑ m ∈ lane (2^i), patchAt (2^i) m * f m =
    ∑ m ∈ Icc (1:ℕ) (2*2^j), (rho ((m:ℝ)/2^j):ℂ) * f m := by
  let J := Icc (1:ℕ) (2*2^j)
  have e (i : ℕ) (hi : i ∈ range (j+1)) :
      ∑ m ∈ lane (2^i), patchAt (2^i) m * f m = ∑ m ∈ J, patchAt (2^i) m * f m := by
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    have hp := one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n:=i)
    refine sum_subset (fun m hm => ?_) (fun m _ hm => by rw [patchAt_zero hp hm,zero_mul])
    obtain ⟨h₁,_,h₂⟩ := lane_mem hp hm
    exact mem_Icc.mpr ⟨h₁,h₂.le.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hi'))⟩
  rw [sum_congr rfl e,sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [←sum_mul,telescope (mem_Icc.mp hm).1]

lemma cover (ht : Allowance (27*p.X) T) (hy : 1 ≤ Y) (hy' : Y ≤ 6*p.X^2)
    (f : ℕ → ℂ) (hk : 0 ≤ K)
    (h : ∀ M : ℕ, 1 ≤ M → (M:ℝ) ≤ 2*Y → ‖∑ m ∈ lane M, patchAt M m * f m‖ ≤ K)
    (h' : ∀ S : Finset ℕ, (∀ m ∈ S, Y < (m:ℝ)) → ∑ m ∈ S, ‖f m‖ ≤ E) :
    ‖∑ m ∈ small Y, f m‖ ≤ 17*T*K+E := by
  let j := Nat.log 2 ⌊Y⌋₊ + 1
  let J := Icc (1:ℕ) (2*2^j)
  have h₀ : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using hy)
  have hj : ⌊Y⌋₊ < 2^j := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hj' : (2:ℝ)^j ≤ 2*Y := by
    unfold j
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left ((show (2:ℝ)^Nat.log 2 ⌊Y⌋₊ ≤ ⌊Y⌋₊ by
      exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt h₀)).trans
      (Nat.floor_le (zero_le_one.trans hy))) (by norm_num)
  have hin : small Y ⊆ J := by
    intro m hm
    obtain ⟨hl,hu⟩ := mem_Icc.mp hm
    exact mem_Icc.mpr ⟨hl,by omega⟩
  let g := fun m : ℕ => (rho ((m:ℝ)/2^j):ℂ)*f m
  have hb : ‖∑ m ∈ J, g m‖ ≤ 17*T*K := by
    unfold J g
    rw [←patch_sum]
    refine (norm_sum_le ..).trans ?_
    calc
      _ ≤ ∑ _i ∈ range (j+1), K := by
        refine sum_le_sum fun i hi => h _ (one_le_pow₀ (by decide)) ?_
        rw [Nat.cast_pow,Nat.cast_ofNat]
        exact (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ))
          (Nat.le_of_lt_succ (mem_range.mp hi))).trans hj'
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,card_range]
        refine mul_le_mul_of_nonneg_right ?_ hk
        unfold j
        push_cast
        linarith [log_count ht hy hy',ht.one]
  have hde : (∑ m ∈ small Y, f m) = (∑ m ∈ J, g m) - ∑ m ∈ J \ small Y, g m := by
    rw [sum_sdiff_eq_sub hin,sub_sub_cancel]
    refine sum_congr rfl fun m hm => ?_
    have hhi : (m:ℝ)/2^j ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast ((mem_Icc.mp hm).2.trans hj.le))
    simp [g,rho_one hhi]
  rw [hde]
  refine (norm_sub_le ..).trans (add_le_add hb ((norm_sum_le ..).trans ?_))
  refine (sum_le_sum (g:=fun m => ‖f m‖) ?_).trans (h' _ ?_)
  · intro m _
    unfold g
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (rho_norm _)
  · intro m hm
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hm
    exact lt_of_not_ge fun hh => hn (mem_Icc.mpr ⟨(mem_Icc.mp hu).1,Nat.le_floor hh⟩)

namespace Box
variable (p : Box)

lemma tail_nat (a : Data B) (w : Table) (hB : ∀ k, 0 < B k)
    (ht : Allowance (27*p.X) T) (hη : 0 < η) (hσ : |σ| = 1)
    (S : Finset ℕ) (hs : ∀ m ∈ S, p.window η < (m:ℝ)) :
    ∑ m ∈ S, ‖p.dual a w (σ*m)‖ ≤ tailLoss B η * T * Real.sqrt (p.mass w) * zeta₂ := by
  let L := tailLoss B η * T * Real.sqrt (p.mass w)
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg (tailLoss_pos hB η).le ht.pos.le) (Real.sqrt_nonneg _)
  let f : ℕ → ℤ := fun m => σ*m
  have hp : σ ≠ 0 := by rintro rfl; norm_num at hσ
  have hi : Set.InjOn f S := by
    intro x _ y _ h
    exact_mod_cast mul_left_cancel₀ hp h
  calc
    _ ≤ ∑ m ∈ S, L * (1/(f m:ℝ)^2) := by
      refine sum_le_sum fun m hm => p.dual_tail a w hB ht hη ?_
      rw [Int.cast_mul,Int.cast_natCast,abs_mul,←Int.cast_abs,hσ,
        Int.cast_one,one_mul,abs_of_nonneg (Nat.cast_nonneg m)]
      exact hs m hm
    _ = ∑ j ∈ S.image f, L * (1/(j:ℝ)^2) := (sum_image hi (f:=fun j : ℤ => L * (1/(j:ℝ)^2))).symm
    _ ≤ ∑' j : ℤ, L * (1/(j:ℝ)^2) :=
      (zeta₂_sum.mul_left L).sum_le_tsum _ (fun _ _ => by positivity)
    _ = _ := by rw [tsum_mul_left]; rfl

end Box
end WattSum
end

/-! ### SmoothLevel -/

/-! An estimate for a smooth row summed over levels. -/

noncomputable section
namespace WattSum
open Finset WattSpec WattEnergy Goldbach.Dyadic2k.HighModulus.BilateralLocal

variable {η θ T R : ℝ} {B : ℕ → ℝ}

lemma sq_of_sup {S : Finset ℕ} {M : ℕ} {d : ℕ → ℂ} {V : ℝ} (hS : Slot S M)
    (hd : ∀ m ∈ S, ‖d m‖ ≤ V) : coeffSq S d ≤ M*V^2 := by
  calc
    _ ≤ ∑ _ ∈ S, V^2 := sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hd i hi) _
    _ = (S.card:ℝ)*V^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by gcongr; exact hS.card

def LaneBound (B : ℕ → ℝ) (η θ K : ℝ) : Prop :=
  ∀ {p : Box} {r s M L : ℕ}, p.Dyad η r s M L → r.Coprime s →
    ∀ {U : Finset ℕ}, Slot U L → U ⊆ small p.nLen →
      ∀ {T : ℝ}, Allowance (27*p.X) T → ∀ (a : Data B) {σ : ℤ}, |σ| = 1 →
      ‖p.smoothBlock a σ r s M U (p.gamma a)‖ ≤
        K * T^2 * (p.X^η)^16 * Real.sqrt p.N * Real.sqrt (p.smoothPrice θ) / Real.sqrt p.Q

lemma smooth_blocks (hB : ∀ i, 0 < B i) (hR : 0 < R) (h : SmoothBound η θ R)
    (hθ : 0 ≤ θ) (hθ' : 2*θ ≤ 1) : ∃ K : ℝ, 0 < K ∧ LaneBound B η θ K := by
  obtain ⟨H,hH,ht⟩ := linear_test
  obtain ⟨A,hA,hg⟩ := twist_long
  obtain ⟨K,hK,hf⟩ := Data.zLog_long hB
  obtain ⟨W,hW,hw⟩ := row_bound
  have h₀ := hB 0
  have h₁ := Box.Dyad.factor_pos
  let J := H * R * W * (B 0)^2 * Box.Dyad.factor * tax₈ (A*46^8) * tax₈ K * 2
  refine ⟨J,by unfold J tax₈; positivity,?_⟩
  intro p r s M L hp hrs U hU hu T hT a σ hσ
  have h₂ := hT.pos
  have h₃ := hp.Z_pos
  have h₄ := p.dp
  have h₅ := p.Q_pos
  have h₆ := premium_nn η θ (WattSpec.scale r s p.C M L) (r*s) M L
  have h₇ : 0 < tax₈ K := by unfold tax₈; positivity
  have h₈ : tax₈ (A*(1+45*p.X^η)^8) ≤ tax₈ (A*46^8) * (p.X^η)^8 := by
    have hx : 1+45*p.X^η ≤ 46*p.X^η := by linarith only [hp.Z_one]
    refine le_trans (b:=tax₈ (A*(46*p.X^η)^8)) ?_ ?_
    · unfold tax₈
      gcongr
    · exact le_of_eq (by unfold tax₈; ring)
  rw [le_div_iff₀ (by positivity)]
  have hb := p.smooth_slot a hR h hH ht hW hw hK (hf a) hA hg hp.rp hp.col hrs hσ hp.ml hU hp.mu
    (by positivity : 0 ≤ T*(B 0)^2) (sq_of_sup hU fun n hn => p.gamma_bound a hT n (hu hn))
  have ht' := tax₈_nn (by positivity : 0 ≤ A*(1+45*p.X^η)^8)
  have ht'' := tax₈_nn (by positivity : 0 ≤ A*46^8)
  refine (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)).trans ?_
  let P := premium η θ (WattSpec.scale r s p.C M L) (r*s) M L
  calc
    _ = (H*R*W*(T*(B 0)^2)*tax₈ K*2) *
        ((p.D*Real.sqrt r*Real.sqrt p.Q*P) * tax₈ (A*(1+45*p.X^η)^8)) := by unfold P; ring
    _ ≤ (H*R*W*(T*(B 0)^2)*tax₈ K*2) *
        ((Box.Dyad.factor*T*(p.X^η)^8*Real.sqrt p.N*Real.sqrt (p.smoothPrice θ)) *
        (tax₈ (A*46^8) * (p.X^η)^8)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hp.premium_le hT hθ hθ') h₈ ht' (by positivity))
        (by positivity)
    _ = _ := by unfold J; ring

namespace Box
variable (p : Box) {r s M : ℕ} {σ : ℤ} {K : ℝ}
def piece (a : Data B) (σ : ℤ) (M r s : ℕ) :=
  p.smoothBlock a σ r s M (small p.nLen) (p.gamma a)

lemma sum_patch (a : Data B) (w : Table) (σ : ℤ) (M : ℕ) :
    ∑ m ∈ lane M, patchAt M m * p.dual a w (σ*m) =
      ∑ x ∈ p.levels, w x.1 x.2 * p.piece a σ M x.1 x.2 := by
  let F := fun (x : ℕ × ℕ) (m n : ℕ) =>
    w x.1 x.2 * (patchAt M m * p.gamma a n * p.column a (σ*m) n x.1 x.2)
  have h (m n : ℕ) : ∑ x ∈ p.levels, F x m n =
      patchAt M m * ∑ r ∈ band p.R, ∑ s ∈ band p.S, p.coeff a w n r s * p.column a (σ*m) n r s := by
    rw [levels,sum_filter,sum_product,mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    by_cases hc : r.Coprime s
    · simp only [F,coeff,ite_eq_left hc]
      ring
    · simp only [F,coeff,ite_eq_right hc,zero_mul,mul_zero]
  symm
  calc
    _ = ∑ x ∈ p.levels, ∑ m ∈ lane M, ∑ n ∈ small p.nLen, F x m n := by
      simp only [piece,smoothBlock,F,mul_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      rw [sum_comm,dual,pair,mul_sum]
      exact sum_congr rfl fun n _ => h m n

variable {p}

lemma piece_bound (hp : p.Hard) (hη : 0 < η) (hη' : η ≤ 1)
    (hr : r ∈ band p.R) (hs : s ∈ band p.S) (hrs : r.Coprime s)
    (ht : Allowance (27*p.X) T) (hk : 0 < K) (h : LaneBound B η θ K)
    (a : Data B) (hσ : |σ| = 1) (hM : 1 ≤ M) (hm : (M:ℝ) ≤ p.window η) :
    ‖p.piece a σ M r s‖ ≤
      16*K*T^3*(p.X^η)^16*Real.sqrt p.N*Real.sqrt (p.smoothPrice θ) / Real.sqrt p.Q := by
  have hx := p.xp
  have hz := ht.pos
  have hn : 1 ≤ p.nLen := by rw [nLen_eq]; linarith [p.hN]
  have hn' : p.nLen ≤ 6*p.X^2 := by
    rw [nLen_eq]
    exact mul_le_mul (by norm_num) (p.N_le_X.trans (le_self_pow₀ p.hX (by decide)))
      p.np.le (by norm_num)
  let f := fun (n m : ℕ) => patchAt M m * p.gamma a n * p.column a (σ*m) n r s
  let K' := K*T^2*(p.X^η)^16*Real.sqrt p.N*Real.sqrt (p.smoothPrice θ) / Real.sqrt p.Q
  have hb {L : ℕ} {U : Finset ℕ} (hU : Slot U L) (hl : (L:ℝ) ≤ p.nLen)
      (hj : U ⊆ small p.nLen) : ‖∑ n ∈ U, ∑ m ∈ lane M, f n m‖ ≤ K' := by
    rw [sum_comm]
    exact h ⟨hη,hη',hp.small_turn,hr,hs,hM,hm,hU.one,hl.trans_eq p.nLen_eq⟩ hrs hU hj ht a hσ
  rw [piece,smoothBlock,sum_comm]
  refine (dyadic ht hn hn' (fun n => ∑ m ∈ lane M, f n m) (by unfold K'; positivity : 0 ≤ K') hb).trans_eq ?_
  unfold K'
  ring

lemma patch_bound (hp : p.Hard) (hη : 0 < η) (hη' : η ≤ 1)
    (ht : Allowance (27*p.X) T) (hk : 0 < K) (h : LaneBound B η θ K)
    (a : Data B) (w : Table) (hσ : |σ| = 1) (hM : 1 ≤ M) (hm : (M:ℝ) ≤ p.window η) :
    ‖∑ m ∈ lane M, patchAt M m * p.dual a w (σ*m)‖ ≤
      2*(16*K*T^3*(p.X^η)^16*Real.sqrt p.N*Real.sqrt (p.smoothPrice θ))*Real.sqrt (p.mass w) := by
  rw [p.sum_patch]
  exact p.levels_bound w _ (by have := p.xp; have := ht.pos; positivity)
    (fun _ hr _ hs hrs => piece_bound hp hη hη' hr hs hrs ht hk h a hσ hM hm)

end Box
end WattSum
end

/-! ### SmoothModes -/

/-! The finite Poisson bound after inserting the smooth left weights. -/

noncomputable section
namespace WattSum
open WattSpec WattEnergy Finset

variable {θ ε δ η T H K : ℝ} {p : Box} {B : ℕ → ℝ}

lemma smooth_absorb {x : ℝ} (hx : 1 ≤ x) (hT : 1 ≤ T) (hH : 0 < H)
    (ht : T^5 ≤ H*x^(ε/2)) (hη : η ≤ ε/32) :
    T^4 * (x^η)^16 ≤ H*x^ε := by
  have hx' := one_pos.trans_le hx
  rw [←Real.rpow_mul_natCast hx'.le]
  have h : η * (↑(16:ℕ):ℝ) ≤ ε/2 := by push_cast; linarith
  calc
    _ ≤ H*x^(ε/2) * x^(ε/2) :=
      mul_le_mul ((pow_le_pow_right₀ hT (by decide)).trans ht)
        (Real.rpow_le_rpow_of_exponent_le hx h) (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc,←Real.rpow_add hx',add_halves]

namespace Box

lemma double_window (hx : 2 ≤ p.X^δ) : 2*p.window δ ≤ p.window (δ+δ) := by
  rw [window,window,Real.rpow_add p.xp]
  have h₁ := p.H_pos
  have h₂ := p.xp
  exact (mul_le_mul_of_nonneg_right hx (show 0 ≤ 6*p.H*p.X^δ by positivity)).trans_eq (by ring)

lemma window_upper (p : Box) (hδ : δ ≤ 1) : p.window δ ≤ 6*p.X^2 := by
  rw [window,sq,←mul_assoc 6]
  have := p.xp
  exact mul_le_mul (mul_le_mul_of_nonneg_left p.H_le_X (by norm_num))
    (Real.rpow_le_self_of_one_le p.hX hδ) (by have := p.xp; positivity) (by positivity)

lemma smooth_frequencies (hp : p.core δ) (hδ : 0 < δ) (hδ' : δ+δ ≤ 1) (hx : 2 ≤ p.X^δ)
    (ht : Allowance (27*p.X) T) (hk : 0 < K) (h : LaneBound B (δ+δ) θ K)
    (hb : ∀ i, 0 < B i) (a : Data B) (w : Table) :
    ‖p.trunc δ a w‖ ≤ 1088*K*(T^4*(p.X^(δ+δ))^16) * Real.sqrt (p.mass w) * Real.sqrt p.N *
      Real.sqrt (p.smoothPrice θ) + 2*(tailLoss B δ * T * Real.sqrt (p.mass w) * zeta₂) := by
  have h' (σ : ℤ) (hσ : |σ| = 1) :
      ‖p.portion δ a w σ‖ ≤ 17*T*(2*(16*K*T^3*(p.X^(δ+δ))^16 *
        Real.sqrt p.N*Real.sqrt (p.smoothPrice θ))*Real.sqrt (p.mass w)) +
        tailLoss B δ*T*Real.sqrt (p.mass w)*zeta₂ := by
    rw [p.portion_eq]
    have := ht.pos
    have := p.xp
    exact cover ht hp.2 (p.window_upper (by linarith)) _ (by positivity)
      (fun M hM hm => patch_bound hp.1.1 (by positivity) hδ' ht hk h a w hσ hM
        (hm.trans (double_window hx))) (p.tail_nat a w hb ht hδ hσ)
  rw [p.trunc_eq]
  refine (norm_add_le ..).trans ((add_le_add (h' 1 (by norm_num)) (h' (-1) (by norm_num))).trans_eq ?_)
  ring

def totalPrice (p : Box) (θ : ℝ) := max p.budget (p.smoothPrice θ)
lemma normal_total (p : Box) (w : Table) (ε θ : ℝ) :
    p.normal ε w ≤ p.quoted (p.totalPrice θ) ε w := p.quoted_mono (le_max_left ..) ε w
lemma smooth_total (p : Box) (w : Table) (ε θ : ℝ) :
    p.quoted (p.smoothPrice θ) ε w ≤ p.quoted (p.totalPrice θ) ε w :=
  p.quoted_mono (le_max_right ..) ε w

lemma price_modes (hp : p.core δ) (hδ : 0 < δ) (hδ' : δ+δ ≤ 1) (hx : 2 ≤ p.X^δ)
    (ht : Allowance (27*p.X) T) (hk : 0 < K) (h : LaneBound B (δ+δ) θ K)
    (hb : ∀ i, 0 < B i) (a : Data B) (w : Table)
    (hH : 0 < H) (hT : T^4*(p.X^(δ+δ))^16 ≤ H*p.X^ε) :
    ‖p.trunc δ a w‖ ≤ (1088*K*H + 2*tailLoss B δ*H*zeta₂) * p.quoted (p.totalPrice θ) ε w := by
  have hl := tailLoss_pos hb δ
  have hZ := zeta₂_nn
  have hT' : T ≤ H*p.X^ε :=
    ((le_self_pow₀ ht.one (by decide : (4:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀
        (Real.one_le_rpow p.hX (by positivity : 0 ≤ δ+δ))))).trans hT
  rw [add_mul]
  refine (smooth_frequencies hp hδ hδ' hx ht hk h hb a w).trans (add_le_add ?_ ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (p.smooth_total ..) (by positivity : 0 ≤ 1088*K*H))
    unfold quoted
    rw [←mul_assoc (1088*K*H),←mul_assoc (1088*K*H),←mul_assoc (1088*K*H),
      mul_assoc (1088*K) H]
    gcongr
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((p.low_normal w ε).trans (p.normal_total w ε θ)) (by positivity : 0 ≤ 2*tailLoss B δ*H*zeta₂))
    have := ht.pos
    refine le_trans (b:=2*(tailLoss B δ*(H*p.X^ε)*Real.sqrt (p.mass w)*zeta₂)) ?_ ?_
    · gcongr
    · exact le_of_eq (by ring)

end Box

theorem smooth_modes (hg : Spectrum θ) (hθ : 0 ≤ θ) (hθ' : 2*θ ≤ 1)
    (he : 0 < ε) (hδ : 0 < δ) (hδ' : δ+δ ≤ 1) (hδ'' : δ+δ ≤ ε/32)
    (hb : ∀ j, 0 < B j) :
    ∃ L : ℝ, 0 < L ∧ ∀ p : Box, p.core δ → 2 ≤ p.X^δ → ∀ (a : Data B) w,
      ‖p.trunc δ a w‖ ≤ L * p.quoted (p.totalPrice θ) ε w := by
  obtain ⟨R,hR,h⟩ := hg.smooth_bound hθ (by positivity) hδ'
  obtain ⟨K,hK,hb'⟩ := smooth_blocks hb hR h hθ hθ'
  obtain ⟨H,hH,hH'⟩ := admissible (by positivity : 0 < ε/2)
  have hl := tailLoss_pos hb δ
  have hz := zeta₂_nn
  refine ⟨1088*K*H + 2*tailLoss B δ*H*zeta₂,by positivity,fun p hp hx a w => ?_⟩
  obtain ⟨T,ht,hT⟩ := hH' p
  exact Box.price_modes hp hδ hδ' hx ht hK hb' hb a w hH (smooth_absorb p.hX ht.one hH hT hδ'')

end WattSum
end

/-! ### SmoothForm -/

/-! A second unconditional estimate and the common hard region for both estimates. -/

noncomputable section
namespace WattSum
open WattSpec
variable {p : Box} {δ θ ε : ℝ}

namespace Box
variable (p : Box)

lemma base_le : p.width * (p.Q+p.N) ≤ p.budget := by
  simpa only [expense_zero] using p.expense_le (θ:=0)
    (by rw [mul_zero,Real.rpow_zero]; exact p.onePenalty)

lemma expense_X : max p.budget (p.expense (1/4)) ≤ p.X*p.budget := by
  have hx := p.hX
  have hb := p.budget_pos
  have hc := (le_mul_of_one_le_left p.cp.le p.Q_one).trans p.qcd_le_X
  have h : p.excess ≤ p.X^2 := p.excess_le.trans (max_le (one_le_pow₀ hx)
    ((div_le_self (sq_nonneg _) p.hr).trans (pow_le_pow_left₀ p.cp.le hc 2)))
  have hp : p.excess^(2*(1/4:ℝ)) ≤ p.X := by
    rw [show (2:ℝ)*(1/4) = 1/2 by norm_num,←Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨p.xp.le,h⟩
  exact max_le (le_mul_of_one_le_left hb.le hx)
    ((mul_le_mul p.base_le hp (Real.rpow_nonneg p.excess_pos.le _) hb.le).trans_eq (mul_comm ..))

lemma expense_bounded (hδ : 0 < δ) (hx : p.X^δ < 2) (w : Table) (ε : ℝ) :
    p.quoted (max p.budget (p.expense (1/4))) ε w ≤
      Real.sqrt (2^δ⁻¹) * p.normal ε w := by
  have h : p.X ≤ 2^δ⁻¹ :=
    (Real.rpow_rpow_inv p.xp.le hδ.ne').symm.trans_le
      (Real.rpow_le_rpow (Real.rpow_nonneg p.xp.le _) hx.le (by positivity))
  refine (p.quoted_mono (p.expense_X.trans (mul_le_mul_of_nonneg_right h p.budget_pos.le)) ε w).trans_eq ?_
  unfold quoted normal
  rw [Real.sqrt_mul (by positivity)]
  ring

end Box

theorem smooth_form (hg : Spectrum θ) (hθ : 0 ≤ θ) (hθ' : 2*θ ≤ 1) :
    BoundAt (fun p => p.totalPrice θ) := by
  intro ε he B hb
  let δ := min (1/2) (ε/64)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ+δ ≤ 1 := by unfold δ; linarith [min_le_left ((1:ℝ)/2) (ε/64)]
  have hδ'' : δ+δ ≤ ε/32 := by unfold δ; linarith [min_le_right ((1:ℝ)/2) (ε/64)]
  obtain ⟨K,hK,hk⟩ := smooth_modes hg hθ hθ' he hδ hδ' hδ'' hb
  obtain ⟨L,hL,hl⟩ := (zero_valid (P:=fun _ => True) he).add (remainder_valid he hδ) B hb
  obtain ⟨J,hJ,hj⟩ := (estimate_iff.mp complementary ε he) B hb
  obtain ⟨U,hU,hu⟩ := quarter_form ε he B hb
  let D := U * Real.sqrt (2^δ⁻¹)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨K+L+J+D,by positivity,fun p a w => ?_⟩
  have hz := p.quoted_nn (p.totalPrice θ) ε w
  have h₀ := p.normal_total w ε θ
  rcases lt_or_ge (p.X^δ) 2 with hx|hx
  · refine (hu p a w).trans ((mul_le_mul_of_nonneg_left
      (p.expense_bounded hδ hx w ε) hU.le).trans ?_)
    rw [←mul_assoc U]
    exact mul_le_mul (le_add_of_nonneg_left (by positivity)) h₀ (p.normal_nn ..) (by positivity)
  by_cases hh : p.Tight
  · have hi : ‖p.trunc δ a w‖ ≤ K * p.quoted (p.totalPrice θ) ε w := by
      rcases le_or_gt 1 (p.window δ) with hw|hw
      · exact hk p ⟨hh,hw⟩ hx a w
      · have ht : p.top δ = 0 :=
          Nat.lt_one_iff.mp ((Nat.floor_lt (p.window_pos δ).le).mpr (by simpa using hw))
        have hzero : p.trunc δ a w = 0 := by simp [Box.trunc,Box.inFreq,ht]
        rw [hzero,norm_zero]
        positivity
    have hd : ‖p.dual a w 0 + p.distant δ a w‖ ≤ L * p.quoted (p.totalPrice θ) ε w :=
      (hl p trivial a w).trans (mul_le_mul_of_nonneg_left h₀ hL.le)
    rw [p.split_trunc,add_right_comm,add_comm]
    refine (norm_add_le ..).trans ((add_le_add hi hd).trans ?_)
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hD,hJ]) hz
  · exact (hj p hh a w).trans
      (mul_le_mul (by linarith only [hK,hL,hD]) h₀ (p.normal_nn ..) (by positivity))

theorem smooth_range (hg : Spectrum θ) (hθ : 0 ≤ θ) (hθ' : 2*θ ≤ 1) :
    Estimate (fun p => p.smoothPrice θ ≤ p.budget) :=
  (smooth_form hg hθ hθ').on fun p h => max_le le_rfl h

theorem smooth_quarter : BoundAt (fun p => p.totalPrice (1/4)) :=
  smooth_form selberg (by norm_num) (by norm_num)

theorem smooth_quarter_range : Estimate (fun p => p.smoothPrice (1/4) ≤ p.budget) :=
  smooth_range selberg (by norm_num) (by norm_num)

namespace Box
variable (p : Box)
lemma price_short (h : p.Q*p.C*p.D ≤ p.rectangle) (θ : ℝ) : p.smoothPrice θ ≤ p.budget := by
  have hp : p.ratio = 1 := max_eq_left ((div_le_one p.rectangle_pos).mpr h)
  rw [smoothPrice,hp,Real.one_rpow,mul_one]
  exact p.base_le

lemma short_product (h : p.C*p.D ≤ p.Q) : p.Q*p.C*p.D ≤ p.rectangle := by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h p.Q_pos.le).trans ((sq _).symm.trans_le p.rectangle_ge)

def hardCore (p : Box) : Prop := p.stubborn ∧ p.budget < p.smoothPrice (1/4)

lemma hardCore.long_product {p : Box} (h : p.hardCore) : p.Q < p.C*p.D :=
  lt_of_not_ge fun hh => h.2.not_ge (p.price_short (p.short_product hh) _)

end Box

theorem product_range : Estimate (fun p => p.C*p.D ≤ p.Q) :=
  smooth_quarter_range.weaken fun p hp => p.price_short (p.short_product hp) _

theorem outside_core : Estimate (fun p => ¬p.hardCore) := by
  refine (outside_residual.union smooth_quarter_range).weaken fun p hp => ?_
  by_cases h : p.stubborn
  · exact .inr (le_of_not_gt fun hh => hp ⟨h,hh⟩)
  exact .inl h

theorem hardCore_iff : Issued ↔ Estimate Box.hardCore := by
  rw [restate]
  exact ⟨fun h => h.weaken (fun _ _ => trivial),fun h =>
    (h.union outside_core).weaken (fun p _ => Classical.em p.hardCore)⟩

def SmoothResidual := ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
  Valid ε (fun p => p.hardCore ∧ 1 ≤ p.window δ) (modes δ)

theorem smooth_residual_iff : Issued ↔ SmoothResidual := by
  rw [hardCore_iff,estimate_iff]
  constructor
  · exact fun h ε he => ⟨1,one_pos,((valid_iff_finite he one_pos).mp
      (h ε he)).weaken (fun _ h => h.1)⟩
  intro h ε he
  obtain ⟨η,hη,hh⟩ := h ε he
  refine (valid_iff_finite he hη).mpr ?_
  exact (hh.union (empty_valid ε η)).weaken fun p hp =>
      (le_or_gt 1 (p.window η)).imp_left (fun hw => ⟨hp,hw⟩)

end WattSum
end

/-! ### MeanModes -/

/-! The sharp interval decomposition of the finite Poisson sum. -/

noncomputable section
namespace WattSum
open Finset WattEnergy WattSpec
open WattMean (debit piece levelC)
variable {p : Box} {M k L : ℕ} {η K T C Y ε : ℝ} {B : ℕ → ℝ}

namespace Box

lemma piece_pair (ht : Allowance (27*p.X) T) (hη : η ≤ 1) (hw : 1 ≤ p.window η)
    (hy : 1 ≤ Y) (hy' : Y ≤ 6*p.X^2)
    (f : ℕ × ℕ → ℕ → ℕ → ℂ) (hk : 0 ≤ K)
    (h : ∀ {M k L : ℕ} {U : Finset ℕ},
      0 < M → k ≤ M → (M:ℝ) ≤ p.window η → Slot U L → (L:ℝ) ≤ Y → U ⊆ small Y →
      ‖∑ x ∈ p.levels, ∑ m ∈ WattMean.piece M k, ∑ n ∈ U, f x m n‖ ≤ K) :
    ‖∑ x ∈ p.levels, ∑ m ∈ small (p.window η), ∑ n ∈ small Y, f x m n‖ ≤
      16*T*(16*T*K) := by
  rw [sum_comm]
  refine dyadic_piece ht hw (p.window_le_X hη) _ (by have := ht.pos; positivity) ?_
  intro M k hM hk' hmu
  have he (S U : Finset ℕ) :
      ∑ m ∈ S, ∑ x ∈ p.levels, ∑ n ∈ U, f x m n =
      ∑ n ∈ U, ∑ m ∈ S, ∑ x ∈ p.levels, f x m n := by
    rw [sum_comm (s:=U)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he]
  refine dyadic ht hy hy' _ hk ?_
  intro L U hU hlu hu
  rw [←he,sum_comm]
  exact h hM hk' hmu hU hlu hu

lemma mean_half (hp : p.core η) (hη : 0 < η) (hη' : η ≤ 1)
    (ht : Allowance (27*p.X) T) (hc : 0 < C) (h : WattMean.Standard η C)
    (hk : 0 < K) (hb : PieceBound B η K)
    (a : Data B) (w : Table) {σ : ℤ} (hσ : |σ| = 1) :
    ‖p.portion η a w σ‖ ≤ 256*K*(B 0)^2*Real.sqrt (64*levelC C)*(T^5*(p.X^η)^19) *
      Real.sqrt (p.mass w) * Real.sqrt p.N * Real.sqrt p.meanPrice := by
  have hx := p.xp
  have hz := ht.pos
  have hn : 1 ≤ p.nLen := by rw [nLen_eq]; linarith [p.hN]
  have hn' : p.nLen ≤ 6*p.X^2 := by
    rw [nLen_eq]
    exact mul_le_mul (by norm_num) (p.N_le_X.trans (le_self_pow₀ p.hX (by decide)))
      p.np.le (by norm_num)
  let f := fun (x : ℕ × ℕ) (m n : ℕ) =>
    w x.1 x.2 * (p.gamma a n * p.column a (σ*m) n x.1 x.2)
  let K' := K * (T*(B 0)^2) * T * (p.X^η)^18 * Real.sqrt p.N * Real.sqrt p.meanPrice
  have hK' : 0 ≤ K' := by unfold K'; positivity
  have hb' {M k L : ℕ} {U : Finset ℕ}
      (hM : 0 < M) (hl : k ≤ M) (hm : (M:ℝ) ≤ p.window η)
      (hU : Slot U L) (hlu : (L:ℝ) ≤ p.nLen) (hu : U ⊆ small p.nLen) :
      ‖∑ x ∈ p.levels, ∑ m ∈ WattMean.piece M k, ∑ n ∈ U, f x m n‖ ≤
      K' * Real.sqrt (p.mass w) * Real.sqrt (64*levelC C) * T * p.X^η := by
    rw [←p.levels_mass]
    refine levels_mean hc h hη hη' ht hM hl hm (fun x => ‖w x.1 x.2‖) _ hK' ?_
    intro x hxx
    obtain ⟨hx',hrs⟩ := mem_filter.mp hxx
    obtain ⟨hr,hs⟩ := mem_product.mp hx'
    have hd : p.Dyad η x.1 x.2 M L :=
      ⟨hη,hη',hp.1.1.small_turn,hr,hs,hM,hm,hU.one,hlu.trans_eq p.nLen_eq⟩
    have he := hb hd hrs hl hU ht a hσ (by positivity : 0 ≤ T*(B 0)^2)
      (sq_of_sup hU fun n hh => p.gamma_bound a ht n (hu hh))
    simp only [f,←mul_sum]
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left he (norm_nonneg (w x.1 x.2))).trans_eq
      (by unfold K' level; ring)
  have he : p.portion η a w σ =
      ∑ x ∈ p.levels, ∑ m ∈ small (p.window η), ∑ n ∈ small p.nLen, f x m n := by
    simp only [portion,half,block,f,mul_sum]
  rw [he]
  refine (piece_pair ht hη' hp.2 hn hn' f (by positivity) hb').trans_eq ?_
  unfold K'
  ring

lemma trunc_mean (hp : p.core η) (hη : 0 < η) (hη' : η ≤ 1)
    (ht : Allowance (27*p.X) T) (hc : 0 < C) (h : WattMean.Standard η C)
    (hk : 0 < K) (hb : PieceBound B η K)
    (a : Data B) (w : Table) :
    ‖p.trunc η a w‖ ≤ 512*K*(B 0)^2*Real.sqrt (64*levelC C)*(T^5*(p.X^η)^19) *
      Real.sqrt (p.mass w) * Real.sqrt p.N * Real.sqrt p.meanPrice := by
  have hi := fun {σ : ℤ} (hσ : |σ| = 1) =>
    mean_half hp hη hη' ht hc h hk hb a w hσ
  rw [p.trunc_eq]
  refine (norm_add_le ..).trans ((add_le_add (hi (σ:=1) (by norm_num))
    (hi (σ:=-1) (by norm_num))).trans_eq ?_)
  ring

end Box

lemma power_mean {x H : ℝ} (hx : 1 ≤ x) (hH : 0 < H)
    (ht : T^5 ≤ H*x^(ε/2)) (hη : η ≤ ε/38) :
    T^5 * (x^η)^19 ≤ H*x^ε := by
  have hx' := one_pos.trans_le hx
  rw [←Real.rpow_mul_natCast hx'.le]
  have h : η * (↑(19:ℕ):ℝ) ≤ ε/2 := by push_cast; linarith
  calc
    _ ≤ H*x^(ε/2) * x^(ε/2) :=
      mul_le_mul ht (Real.rpow_le_rpow_of_exponent_le hx h) (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc,←Real.rpow_add hx',add_halves]

theorem mean_modes (he : 0 < ε) (hη : 0 < η) (hη' : η ≤ 1) (hη'' : η ≤ ε/38)
    (hb : ∀ j, 0 < B j) :
    ∃ L : ℝ, 0 < L ∧ ∀ p : Box, p.core η → ∀ (a : Data B) w,
      ‖p.trunc η a w‖ ≤ L * p.quoted p.meanPrice ε w := by
  obtain ⟨R,hR,h⟩ := WattMean.uniform_bound hη hη'
  obtain ⟨K,hK,hb'⟩ := piece_blocks hb hR h
  obtain ⟨C,hC,hc⟩ := WattMean.uniform hη
  obtain ⟨H,hH,hH'⟩ := admissible (by positivity : 0 < ε/2)
  have := hb 0
  have := WattMean.levelC_pos hC
  refine ⟨512*K*(B 0)^2*Real.sqrt (64*levelC C)*H,by positivity,fun p hp a w => ?_⟩
  obtain ⟨T,ht,hT⟩ := hH' p
  refine (Box.trunc_mean hp hη hη' ht hC hc hK hb' a w).trans ?_
  calc
    _ ≤ 512*K*(B 0)^2*Real.sqrt (64*levelC C)*(H*p.X^ε) * Real.sqrt (p.mass w) *
        Real.sqrt p.N * Real.sqrt p.meanPrice := by
      gcongr (_*?_)*_*_*_
      exact power_mean p.hX hH hT hη''
    _ = _ := by unfold Box.quoted; ring

end WattSum
end

/-! ### MeanForm -/

/-! The mean estimate for the original sum and the remaining range. -/

noncomputable section
namespace WattSum

theorem mean_form : BoundAt (fun p => max p.budget p.extra) := by
  intro ε he B hb
  let η := min 1 (ε/38)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨K,hK,hk⟩ := mean_modes he hη (min_le_left ..) (min_le_right ..) hb
  obtain ⟨L,hL,hl⟩ := (zero_valid (P:=fun _ => True) he).add (remainder_valid he hη) B hb
  obtain ⟨J,hJ,hj⟩ := (estimate_iff.mp complementary ε he) B hb
  refine ⟨K+L+J,by positivity,fun p a w => ?_⟩
  let Y := max p.budget p.extra
  have hz : 0 ≤ p.quoted Y ε w := p.quoted_nn ..
  have h₀ : p.normal ε w ≤ p.quoted Y ε w := p.quoted_mono (le_max_left ..) ε w
  by_cases hh : p.Tight
  · have hi : ‖p.trunc η a w‖ ≤ K * p.quoted Y ε w := by
      rcases le_or_gt 1 (p.window η) with hw|hw
      · exact (hk p ⟨hh,hw⟩ a w).trans
          (mul_le_mul_of_nonneg_left (p.quoted_mono (max_le (p.base_le.trans (le_max_left ..)) (le_max_right ..)) ε w) hK.le)
      · have ht : p.top η = 0 := 
          Nat.lt_one_iff.mp ((Nat.floor_lt (p.window_pos η).le).mpr (by simpa using hw))
        have hzero : p.trunc η a w = 0 := by simp [Box.trunc,Box.inFreq,ht]
        rw [hzero,norm_zero]
        positivity
    have hd : ‖p.dual a w 0 + p.distant η a w‖ ≤ L * p.quoted Y ε w :=
      (hl p trivial a w).trans (mul_le_mul_of_nonneg_left h₀ hL.le)
    rw [p.split_trunc,add_right_comm,add_comm]
    refine (norm_add_le ..).trans ((add_le_add hi hd).trans ?_)
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hJ.le) hz
  · refine (hj p hh a w).trans ?_
    exact mul_le_mul (le_add_of_nonneg_left (add_pos hK hL).le) h₀ (p.normal_nn ..) (by positivity)

theorem mean_range : Estimate (fun p => p.extra ≤ p.budget) :=
  mean_form.on fun _ h => max_le le_rfl h

namespace Box
variable {p : Box}

lemma extra_short (h : p.C^2 ≤ p.R*(p.Q+p.N)) : p.extra ≤ p.budget := by
  have hr := p.rp
  have hs := p.sp
  have hd := p.dp
  have hc := p.cp
  have hq := p.Q_pos
  have hn := p.np
  have h₀ : p.C ≤ Real.sqrt (p.R*(p.Q+p.N)) := (Real.le_sqrt hc.le (by positivity)).mpr h
  refine le_trans ?_ p.base_le
  calc
    _ = p.C*p.S*(p.D*(p.C*Real.sqrt (p.R*(p.Q+p.N)))) := by unfold extra; ring
    _ ≤ p.C*p.S*(p.D*(Real.sqrt (p.R*(p.Q+p.N))*Real.sqrt (p.R*(p.Q+p.N)))) := by gcongr
    _ = p.C*p.S*(p.D*p.R)*(p.Q+p.N) := by rw [Real.mul_self_sqrt (by positivity)]; ring
    _ ≤ _ := by unfold width; gcongr; exact le_add_of_nonneg_left hc.le

lemma extra_low (h : p.D^2*p.R ≤ p.Q+p.N) : p.extra ≤ p.budget := by
  have hr := p.rp
  have hs := p.sp
  have hd := p.dp
  have hc := p.cp
  have hq := p.Q_pos
  have hn := p.np
  have h₀ : p.D*Real.sqrt (p.R*(p.Q+p.N)) ≤ p.Q+p.N := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),←mul_assoc,sq (p.Q+p.N)]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  refine le_trans ?_ p.base_le
  calc
    _ = p.C*p.S*p.C*(p.D*Real.sqrt (p.R*(p.Q+p.N))) := by unfold extra; ring
    _ ≤ p.C*p.S*p.C*(p.Q+p.N) := by gcongr
    _ ≤ _ := by unfold width; gcongr; exact le_add_of_nonneg_right (by positivity)

def peak (p : Box) : Prop := p.hardCore ∧ p.budget < p.extra

lemma peak.wide (h : p.peak) : p.R*(p.Q+p.N) < p.C^2 :=
  lt_of_not_ge fun hh => h.2.not_ge (extra_short hh)

lemma peak.tall (h : p.peak) : p.Q+p.N < p.D^2*p.R :=
  lt_of_not_ge fun hh => h.2.not_ge (extra_low hh)

end Box

theorem balanced : Estimate
    (fun p => p.C^2 ≤ p.R*(p.Q+p.N) ∨ p.D^2*p.R ≤ p.Q+p.N) :=
  mean_range.weaken fun _ h => h.elim Box.extra_short Box.extra_low

theorem outside_peak : Estimate (fun p => ¬p.peak) := by
  refine (outside_core.union mean_range).weaken fun p hp => ?_
  by_cases h : p.hardCore
  · exact .inr (le_of_not_gt fun hh => hp ⟨h,hh⟩)
  exact .inl h

theorem peak_iff : Issued ↔ Estimate Box.peak := by
  rw [restate]
  exact ⟨fun h => h.weaken (fun _ _ => trivial),fun h =>
    (h.union outside_peak).weaken (fun p _ => Classical.em p.peak)⟩

def MeanResidual := ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
  Valid ε (fun p => p.peak ∧ 1 ≤ p.window δ) (modes δ)

theorem mean_residual_iff : Issued ↔ MeanResidual := by
  rw [peak_iff,estimate_iff]
  constructor
  · exact fun h ε he => ⟨1,one_pos,((valid_iff_finite he one_pos).mp
      (h ε he)).weaken (fun _ h => h.1)⟩
  intro h ε he
  obtain ⟨η,hη,hh⟩ := h ε he
  refine (valid_iff_finite he hη).mpr ?_
  exact (hh.union (empty_valid ε η)).weaken fun p hp =>
      (le_or_gt 1 (p.window η)).imp_left (fun hw => ⟨hp,hw⟩)

end WattSum
end
