import Mathlib
import Conjectures.EdgePublic.TothJointBridgesEndPieces.LayeredNetwork
import Conjectures.EdgePublic.TothJointBridgesEndPieces.ExposureKernel
import Conjectures.EdgePublic.TothJointBridgesEndPieces.DiscreteHeat
import Conjectures.EdgePublic.TothJointBridgesEndPieces.TorusBootstrap
import Conjectures.EdgePublic.TothJointBridgesEndPieces.MultiClockBase
import Conjectures.EdgePublic.TothJointBridgesEndPieces.TwoSlicePins
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RWApproxCoupling
import Conjectures.EdgePublic.TothJointBridgesEndPieces.WalkMGF
import Conjectures.EdgePublic.TothJointBridgesEndPieces.TraceCylinder

/-!
# Real Bad-Contact Bound (`edgeProb (torusPrescribedTrunc ∧ ¬ GoodReal)`)

Implements the §16.4 real-system contact bound showing that
`edgeProb (torusPrescribedTrunc ∧ ¬ GoodReal) ≤ C_real * β^(-|A₀|*s - κ)`:
1. `edgeProb_roundDisp_rhoT_le`: 3-case displacement tail valid for any `0 ≤ M ≤ N`, removing
   any `t ≥ 1` or `R ≤ 4*t` restriction at checkpoints.
2. `badReal_implies_two_strand_mate`: deterministic bijection showing that failure of `SwDisj`
   on `torusPrescribedTrunc` forces two distinct strands `(a₁, k₁) ≠ (a₂, k₂)` to be matched
   mates at some layer `s` in Band `L`, Band `R`, or Band `M`.
3. `Loc`: all-points localization on `nbhdT T₀ (2 * R_all)` with super-polynomial tail bound.
4. Reduction on `Loc` to extra-pin hitting events bounded by `same_slice_new_pins_D5` (Bands `L`/`R`)
   and `inter_slice_new_pins_D5` (Band `M`), yielding `real_bad_contact_bound`.
-/

namespace TothJBE

open scoped Matrix Classical

noncomputable section

/-! ## Section 1: Elementary Tails, Torus Neighborhoods, and Displacement Bounds -/

/-- Super-polynomial decay of `exp(-c * x^α)` vs `x^(-P)` for `x ≥ 1`. -/
lemma exp_neg_rpow_le_rpow {c α P : ℝ} (hc : 0 < c) (hα : 0 < α) (hP : 0 ≤ P) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → Real.exp (-c * x ^ α) ≤ C * x ^ (-P) := by
  let k : ℕ := Nat.ceil (P / α)
  have hkα : P ≤ (k : ℝ) * α := by
    have h1 : P / α ≤ (k : ℝ) := Nat.le_ceil (P / α)
    exact (div_le_iff₀ hα).mp h1
  let C : ℝ := (k.factorial : ℝ) / c ^ k
  refine ⟨C, by positivity, ?_⟩
  intro x hx1
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have harg_nn : 0 ≤ c * x ^ α := by positivity
  have hfac := Real.pow_div_factorial_le_exp (c * x ^ α) harg_nn k
  have hpow : (c * x ^ α) ^ k = c ^ k * x ^ ((k : ℝ) * α) := by
    rw [mul_pow, ← Real.rpow_natCast (x ^ α) k, ← Real.rpow_mul hxpos.le, mul_comm α]
  rw [hpow] at hfac
  have hinv := mul_le_mul_of_nonneg_left hfac (Real.exp_pos (-(c * x ^ α))).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hinv
  have hC1 : Real.exp (-(c * x ^ α)) * x ^ ((k : ℝ) * α) ≤ C := by
    have hmul := mul_le_mul_of_nonneg_right hinv (show (0 : ℝ) ≤ (k.factorial : ℝ) / c ^ k by positivity)
    have hsimp : Real.exp (-(c * x ^ α)) * (c ^ k * x ^ ((k : ℝ) * α) / (k.factorial : ℝ)) *
        ((k.factorial : ℝ) / c ^ k) = Real.exp (-(c * x ^ α)) * x ^ ((k : ℝ) * α) := by
      have hne1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hne2 : c ^ k ≠ 0 := (pow_pos hc k).ne'
      field_simp [hne1, hne2]
    rw [hsimp, one_mul] at hmul
    exact hmul
  have hgeP : x ^ P ≤ x ^ ((k : ℝ) * α) := Real.rpow_le_rpow_of_exponent_le hx1 hkα
  have hC2 : Real.exp (-(c * x ^ α)) * x ^ P ≤ C :=
    (mul_le_mul_of_nonneg_left hgeP (Real.exp_pos _).le).trans hC1
  have hfin := mul_le_mul_of_nonneg_right hC2 (Real.rpow_pos_of_pos hxpos (-P)).le
  rw [mul_assoc, ← Real.rpow_add hxpos, add_neg_cancel, Real.rpow_zero, mul_one] at hfin
  simpa only [neg_mul] using hfin

/-- Closed `rhoT`-ball of radius `R` around `u` on the torus `Tor d L`. -/
def ballT {d L : ℕ} [NeZero L] (u : Tor d L) (R : ℝ) : Finset (Tor d L) :=
  Finset.univ.filter (fun v => rhoT v u ≤ R)

lemma mem_ballT {d L : ℕ} [NeZero L] {u v : Tor d L} {R : ℝ} :
    v ∈ ballT u R ↔ rhoT v u ≤ R := by
  simp [ballT]

lemma ballT_card_le {d L : ℕ} [NeZero L] (u : Tor d L) {R : ℝ} (hR : 0 ≤ R) :
    (ballT u R).card ≤ (2 * Nat.floor R + 1) ^ d := by
  let x₀ : Fin d → ℤ := fun i => ((u i).val : ℤ)
  have hred : redT (L := L) x₀ = u := by funext i; simp [redT, x₀]
  have heq : ballT u R = boxT x₀ R := by
    ext v; simp [ballT, boxT, hred]
  rw [heq]
  exact boxT_card_le x₀ hR

lemma ballT_card_le_pow {d L : ℕ} [NeZero L] (u : Tor d L) {R : ℝ} (hR : 1 ≤ R) :
    ((ballT u R).card : ℝ) ≤ (3 * R) ^ d := by
  have h1 : ((ballT u R).card : ℝ) ≤ ((2 * Nat.floor R + 1 : ℕ) : ℝ) ^ d := by
    exact_mod_cast ballT_card_le u (by linarith)
  have h2 : ((2 * Nat.floor R + 1 : ℕ) : ℝ) ≤ 3 * R := by
    push_cast
    have hf : (Nat.floor R : ℝ) ≤ R := Nat.floor_le (by linarith)
    linarith
  exact h1.trans (pow_le_pow_left₀ (by positivity) h2 d)

/-- `R`-neighborhood of a finite torus subset `T₀`. -/
def nbhdT {d L : ℕ} [NeZero L] (T₀ : Finset (Tor d L)) (R : ℝ) : Finset (Tor d L) :=
  T₀.biUnion (fun x => ballT x R)

lemma mem_nbhdT {d L : ℕ} [NeZero L] {T₀ : Finset (Tor d L)} {u : Tor d L} {R : ℝ} :
    u ∈ nbhdT T₀ R ↔ ∃ x ∈ T₀, rhoT u x ≤ R := by
  simp [nbhdT, mem_ballT]

lemma nbhdT_card_le {d L : ℕ} [NeZero L] (T₀ : Finset (Tor d L)) {R : ℝ} (hR : 1 ≤ R) :
    ((nbhdT T₀ R).card : ℝ) ≤ (T₀.card : ℝ) * (3 * R) ^ d := by
  have h1 : ((nbhdT T₀ R).card : ℝ) ≤ ∑ x ∈ T₀, ((ballT x R).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  refine h1.trans ?_
  calc ∑ x ∈ T₀, ((ballT x R).card : ℝ)
      ≤ ∑ _x ∈ T₀, (3 * R) ^ d := Finset.sum_le_sum (fun x _ => ballT_card_le_pow x hR)
    _ = (T₀.card : ℝ) * (3 * R) ^ d := by simp

/-- Distance bound `rhoT (seqWalk ... x k) x ≤ max_i |seqDisp i| ≤ seqJumps`. -/
lemma rhoT_seqWalk_le_exists_coord {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (seq : Fin K → Fin (numLayers d N)) (x : Tor d L)
    (k : ℕ) (hk : k ≤ K) {R : ℝ} (hRpos : 0 < R)
    (hge : R ≤ rhoT (seqWalk hL hd ωe seq x k hk) x) :
    ∃ i : Fin d, R ≤ |(seqDisp hL hd ωe seq x k hk i : ℝ)| := by
  let x₀ : Fin d → ℤ := fun i => ((x i).val : ℤ)
  let dz : Fin d → ℤ := seqDisp hL hd ωe seq x k hk
  have hred : redT (L := L) x₀ = x := by funext i; simp [redT, x₀]
  have hw : seqWalk hL hd ωe seq x k hk = redT (L := L) (x₀ + dz) := by
    rw [seqWalk_eq_add_redT_seqDisp]
    funext i
    change x i + redT (L := L) dz i = redT (L := L) (x₀ + dz) i
    rw [← congrFun hred i]; simp only [Pi.add_apply, redT, Int.cast_add]
  have hrho : rhoT (seqWalk hL hd ωe seq x k hk) x ≤ rhoZ (x₀ + dz) x₀ := by
    rw [hw, ← hred]; exact rhoT_redT_le_rhoZ (x₀ + dz) x₀
  by_contra hnot; push Not at hnot
  have hlt : rhoZ (x₀ + dz) x₀ < R := by
    unfold rhoZ
    rw [pi_norm_lt_iff hRpos]
    intro i; rw [Real.norm_eq_abs]
    have hsub : ((x₀ + dz) i : ℝ) - (x₀ i : ℝ) = (dz i : ℝ) := by simp
    rw [hsub]; exact hnot i
  linarith

lemma rhoT_seqWalk_le_seqJumps {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (seq : Fin K → Fin (numLayers d N)) (x : Tor d L)
    (k : ℕ) (hk : k ≤ K) :
    rhoT (seqWalk hL hd ωe seq x k hk) x ≤ (seqJumps hL hd ωe seq x k hk : ℝ) := by
  by_cases h0 : rhoT (seqWalk hL hd ωe seq x k hk) x = 0
  · rw [h0]; positivity
  · have hpos : 0 < rhoT (seqWalk hL hd ωe seq x k hk) x := lt_of_le_of_ne (rhoT_nonneg _ _) (Ne.symm h0)
    obtain ⟨i, hi⟩ := rhoT_seqWalk_le_exists_coord hL hd ωe seq x k hk hpos le_rfl
    have habs : |(seqDisp hL hd ωe seq x k hk i : ℝ)| = ((seqDisp hL hd ωe seq x k hk i).natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
    have hnat : ((seqDisp hL hd ωe seq x k hk i).natAbs : ℝ) ≤ (seqJumps hL hd ωe seq x k hk : ℝ) := by
      exact_mod_cast seqDisp_natAbs_le_seqJumps hL hd ωe seq x k hk i
    linarith

/-- Combined 3-case displacement tail valid for ALL `0 ≤ M ≤ N` with `M * (β / N) ≤ T` (`1 ≤ T`). -/
lemma edgeProb_roundDisp_rhoT_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β T H : ℝ} (hβ : 0 < β) (hT1 : 1 ≤ T) (hH1 : 1 ≤ H)
    (s₀ : Fin (numLayers d N)) (hs₀ : s₀.val % (2 * d) = 0)
    (M : ℕ) (hMN : M ≤ N) (hMt : (M : ℝ) * (β / (N : ℝ)) ≤ T)
    (hRN : 2 * (Real.sqrt T * H) * β ≤ (N : ℝ))
    (fwd : Bool) (x : Tor d L) :
    let seq := if fwd then fwdRoundSeq s₀ M else bwdRoundSeq s₀ M
    edgeProb (L := L) (N := N) (hd := hd) β
      (fun ωe => Real.sqrt T * H ≤ rhoT (seqWalk hL hd ωe seq x (2 * d * M) le_rfl) x) ≤
      2 * (d : ℝ) * Real.exp 1 * Real.exp (-H / (8 * (d : ℝ))) := by
  intro seq
  let R : ℝ := Real.sqrt T * H
  let t : ℝ := (M : ℝ) * (β / (N : ℝ))
  have hsqrt1 : 1 ≤ Real.sqrt T := by
    have : Real.sqrt 1 ≤ Real.sqrt T := Real.sqrt_le_sqrt hT1
    simpa using this
  have hR_ge_H : H ≤ R := by dsimp only [R]; nlinarith
  have hRpos : 0 < R := by linarith
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hcoord : ∀ i : Fin d,
      edgeProb (L := L) (N := N) (hd := hd) β
        (fun ωe => R ≤ |(seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ)|) ≤
        2 * Real.exp 1 * Real.exp (-H / (8 * (d : ℝ))) := by
    intro i
    by_cases hM0 : M = 0
    · subst hM0
      have h0 : edgeProb (L := L) (N := N) (hd := hd) β
          (fun ωe => R ≤ |(seqDisp hL hd ωe seq x (2 * d * 0) le_rfl i : ℝ)|) = 0 := by
        unfold edgeProb; apply Finset.sum_eq_zero; intro ωe _
        simp [seqDisp, show ¬ R ≤ 0 by linarith]
      rw [h0]; positivity
    · have ht_pos : 0 < t := by
        have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
        dsimp only [t]; positivity
      by_cases hcase1 : R ≤ 4 * t
      · have hsg := edgeProb_roundDisp_ge_le hL hd hN hβ s₀ hs₀ M hMN fwd x i hRpos hcase1 hRN
        refine hsg.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
        have hRsq : R ^ 2 = T * H ^ 2 := by
          dsimp only [R]; rw [mul_pow, Real.sq_sqrt (by linarith)]
        have h1 : H / (8 * (d : ℝ)) ≤ H ^ 2 / 8 := by
          have hHsq : H ≤ H ^ 2 := by nlinarith
          have h8d : 8 ≤ 8 * (d : ℝ) := by linarith
          calc H / (8 * (d : ℝ)) ≤ H / 8 := div_le_div_of_nonneg_left (by linarith) (by norm_num) h8d
            _ ≤ H ^ 2 / 8 := div_le_div_of_nonneg_right hHsq (by norm_num)
        have h2 : H ^ 2 / 8 ≤ R ^ 2 / (8 * t) := by
          rw [hRsq, div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith [sq_nonneg H]
        rw [neg_div, neg_div]; linarith
      · by_cases hcase2 : R ≤ 8 * (d : ℝ) * t
        · let R' : ℝ := 4 * t
          have hR'lt : R' ≤ R := by linarith
          have hR'pos : 0 < R' := by positivity
          have hR'N : 2 * R' * β ≤ (N : ℝ) := by nlinarith
          have hmono := edgeProb_mono hβ hN (E₁ := fun ωe => R ≤ |(seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ)|)
            (E₂ := fun ωe => R' ≤ |(seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ)|)
            (fun ωe h => hR'lt.trans h)
          have hsg := edgeProb_roundDisp_ge_le hL hd hN hβ s₀ hs₀ M hMN fwd x i hR'pos le_rfl hR'N
          refine (hmono.trans hsg).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
          have hsimp : -R' ^ 2 / (8 * t) = -2 * t := by dsimp only [R']; field_simp [ht_pos.ne']; ring
          rw [hsimp]
          have h1 : H / (8 * (d : ℝ)) ≤ 2 * t := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith
          rw [neg_div]; linarith
        · have hinj : Function.Injective seq := by
            dsimp only [seq]; cases fwd
            · exact bwdRoundSeq_injective hMN
            · exact fwdRoundSeq_injective hMN
          have hmono := edgeProb_mono hβ hN
            (E₁ := fun ωe => R ≤ |(seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ)|)
            (E₂ := fun ωe => R ≤ (seqJumps hL hd ωe seq x (2 * d * M) le_rfl : ℝ))
            (fun ωe h => by
              have habs : |(seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ)| =
                  ((seqDisp hL hd ωe seq x (2 * d * M) le_rfl i).natAbs : ℝ) := by
                rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
              have hle : ((seqDisp hL hd ωe seq x (2 * d * M) le_rfl i).natAbs : ℝ) ≤
                  (seqJumps hL hd ωe seq x (2 * d * M) le_rfl : ℝ) := by
                exact_mod_cast seqDisp_natAbs_le_seqJumps hL hd ωe seq x (2 * d * M) le_rfl i
              linarith)
          have hch := edgeProb_seqJumps_ge_le hL hd hβ hN hinj x (2 * d * M) le_rfl (lam := 1) (R := R) zero_le_one
          have hexp_le : -(1 : ℝ) * R + ((2 * d * M : ℕ) : ℝ) * pEdge β N * (Real.exp 1 - 1) ≤
              -H / (8 * (d : ℝ)) := by
            have hp_le : pEdge β N ≤ β / (N : ℝ) := pEdge_le_div
            have he_le : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
            have he_nn : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have hterm : ((2 * d * M : ℕ) : ℝ) * pEdge β N * (Real.exp 1 - 1) ≤ 4 * (d : ℝ) * t := by
              have hc : ((2 * d * M : ℕ) : ℝ) = 2 * (d : ℝ) * (M : ℝ) := by push_cast; ring
              rw [hc]
              calc 2 * (d : ℝ) * (M : ℝ) * pEdge β N * (Real.exp 1 - 1)
                  ≤ 2 * (d : ℝ) * (M : ℝ) * (β / (N : ℝ)) * 2 :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hp_le (by positivity)) he_le he_nn (by positivity)
                _ = 4 * (d : ℝ) * t := by dsimp only [t]; ring
            have h1 : H / (8 * (d : ℝ)) ≤ R / 2 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
            rw [neg_div]; linarith
          have h2e : 1 ≤ 2 * Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc edgeProb (L := L) (N := N) (hd := hd) β
                (fun ωe => R ≤ |(seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ)|)
              ≤ Real.exp (-(1 : ℝ) * R + ((2 * d * M : ℕ) : ℝ) * pEdge β N * (Real.exp 1 - 1)) := hmono.trans hch
            _ ≤ Real.exp (-H / (8 * (d : ℝ))) := Real.exp_le_exp.mpr hexp_le
            _ ≤ (2 * Real.exp 1) * Real.exp (-H / (8 * (d : ℝ))) :=
                le_mul_of_one_le_left (Real.exp_pos _).le h2e
  have hsub := edgeProb_mono hβ hN
    (E₁ := fun ωe => R ≤ rhoT (seqWalk hL hd ωe seq x (2 * d * M) le_rfl) x)
    (E₂ := fun ωe => ∃ i ∈ (Finset.univ : Finset (Fin d)), R ≤ |(seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ)|)
    (fun ωe h => by
      obtain ⟨i, hi⟩ := rhoT_seqWalk_le_exists_coord hL hd ωe seq x (2 * d * M) le_rfl hRpos h
      exact ⟨i, Finset.mem_univ i, hi⟩)
  refine (hsub.trans (edgeProb_biUnion_le hβ hN Finset.univ _)).trans ?_
  calc ∑ i : Fin d, edgeProb (L := L) (N := N) (hd := hd) β
          (fun ωe => R ≤ |(seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ)|)
      ≤ ∑ _i : Fin d, (2 * Real.exp 1 * Real.exp (-H / (8 * (d : ℝ)))) :=
        Finset.sum_le_sum (fun i _ => hcoord i)
    _ = 2 * (d : ℝ) * Real.exp 1 * Real.exp (-H / (8 * (d : ℝ))) := by simp; ring

/-- Unit-time chunk jump tail: if `K ≤ 2 * d * r₁` with `r₁ * (β / N) ≤ 1`, then
`edgeProb (8 * d * H ≤ seqJumps) ≤ exp(-H)`. -/
lemma edgeProb_chunk_jumps_le {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β H : ℝ} (hβ : 0 < β) (hH1 : 1 ≤ H)
    {r₁ : ℕ} (hr₁ : (r₁ : ℝ) * (β / (N : ℝ)) ≤ 1) (hK : K ≤ 2 * d * r₁)
    {seq : Fin K → Fin (numLayers d N)} (hinj : Function.Injective seq) (x : Tor d L) :
    edgeProb (L := L) (N := N) (hd := hd) β
      (fun ωe => 8 * (d : ℝ) * H ≤ (seqJumps hL hd ωe seq x K le_rfl : ℝ)) ≤
      Real.exp (-H) := by
  have hch := edgeProb_seqJumps_ge_le hL hd hβ hN hinj x K le_rfl (lam := 1) (R := 8 * (d : ℝ) * H) zero_le_one
  refine hch.trans (Real.exp_le_exp.mpr ?_)
  have hp_le : pEdge β N ≤ β / (N : ℝ) := pEdge_le_div
  have he_le : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
  have he_nn : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hKR : (K : ℝ) ≤ 2 * (d : ℝ) * (r₁ : ℝ) := by exact_mod_cast hK
  have hterm : (K : ℝ) * pEdge β N * (Real.exp 1 - 1) ≤ 4 * (d : ℝ) := by
    calc (K : ℝ) * pEdge β N * (Real.exp 1 - 1)
        ≤ (2 * (d : ℝ) * (r₁ : ℝ)) * (β / (N : ℝ)) * 2 :=
          mul_le_mul (mul_le_mul hKR hp_le (pEdge_pos hβ hN).le (by positivity)) he_le he_nn (by positivity)
      _ = 4 * (d : ℝ) * ((r₁ : ℝ) * (β / (N : ℝ))) := by ring
      _ ≤ 4 * (d : ℝ) * 1 := mul_le_mul_of_nonneg_left hr₁ (by positivity)
      _ = 4 * (d : ℝ) := mul_one _
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  nlinarith

/-! ## Section 2: Deterministic Strand Decomposition & `¬ GoodReal → Two-Strand Mate` -/

/-- Seam starting position of track `a` at lap `k`. -/
def seamStart {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (a : Tor d L) (k : ℕ) : Tor d L :=
  ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[k]) a

/-- Position of strand `(a, k)` at layer `s ≤ numLayers d N`. -/
def strandPos {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (a : Tor d L) (k s : ℕ) (hs : s ≤ numLayers d N) : Tor d L :=
  segPermE hL hd ωe 0 s (by omega) (seamStart hL hd ωe a k)

lemma segPermE_add_real {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (a k₁ k₂ : ℕ) (h : a + (k₁ + k₂) ≤ numLayers d N) :
    segPermE hL hd ωe (a + k₁) k₂ (by omega) * segPermE hL hd ωe a k₁ (by omega) =
      segPermE hL hd ωe a (k₁ + k₂) h := by
  induction k₂ with
  | zero => simp [segPermE, segPerm]
  | succ k₂ ih =>
    have h1 : segPermE hL hd ωe (a + k₁) (k₂ + 1) (by omega) =
        layerPermE hL hd ωe ⟨a + k₁ + k₂, by omega⟩ * segPermE hL hd ωe (a + k₁) k₂ (by omega) := rfl
    have h2 : segPermE hL hd ωe a (k₁ + (k₂ + 1)) h =
        layerPermE hL hd ωe ⟨a + (k₁ + k₂), by omega⟩ * segPermE hL hd ωe a (k₁ + k₂) (by omega) := rfl
    rw [h1, mul_assoc, ih (by omega), h2]
    congr 2; apply Fin.ext; dsimp only; omega

lemma strandPos_zero {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (a : Tor d L) (k : ℕ) :
    strandPos hL hd ωe a k 0 (Nat.zero_le _) = seamStart hL hd ωe a k := rfl

lemma strandPos_full {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (a : Tor d L) (k : ℕ) :
    strandPos hL hd ωe a k (numLayers d N) le_rfl = seamStart hL hd ωe a (k + 1) := by
  unfold strandPos seamStart
  rw [Function.iterate_succ_apply']; rfl

lemma strandPos_advance {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (a : Tor d L) (k s₁ s₂ : ℕ) (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ numLayers d N) :
    segPermE hL hd ωe s₁ (s₂ - s₁) (by omega) (strandPos hL hd ωe a k s₁ (h12.trans h2)) =
      strandPos hL hd ωe a k s₂ h2 := by
  unfold strandPos
  rw [← Equiv.Perm.mul_apply]
  have hadd := segPermE_add_real hL hd ωe 0 s₁ (s₂ - s₁) (by omega)
  simp only [Nat.zero_add] at hadd
  rw [hadd]
  have hsum : s₁ + (s₂ - s₁) = s₂ := by omega
  generalize_proofs hp1; revert hp1; rw [hsum]; intro hp1; rfl

lemma seamStart_ne_of_ne {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    {T₀ A₀ : Finset (Tor d L)} (hAT : A₀ ⊆ T₀) {φ₀ : Tor d L → Tor d L}
    {ωe : EdgeCfg d L N hd} {j : ↥A₀ → ℕ}
    (hwit : torusWitness hL hd T₀ A₀ φ₀ ωe j)
    {a₁ a₂ : ↥A₀} {k₁ k₂ : ℕ} (hk₁ : k₁ < j a₁) (hk₂ : k₂ < j a₂)
    (hne : (a₁, k₁) ≠ (a₂, k₂)) :
    seamStart hL hd ωe a₁.1 k₁ ≠ seamStart hL hd ωe a₂.1 k₂ := by
  intro heq
  unfold seamStart at heq
  have hinj : ∀ k : ℕ, Function.Injective ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[k]) :=
    fun k => (edgeTorusPerm hL hd ωe).injective.iterate k
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hsplit : k₂ = k₁ + (k₂ - k₁) := by omega
    rw [hsplit, Function.iterate_add_apply] at heq
    have h1 := hinj k₁ heq
    have hmem : ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[k₂ - k₁]) a₂.1 ∈ T₀ := by
      rw [← h1]; exact hAT a₁.2
    exact (hwit a₂).2.2 (k₂ - k₁) (by omega) (by omega) hmem
  · exact hne (Prod.ext (Subtype.ext (hinj k₁ heq)) rfl)
  · have hsplit : k₁ = k₂ + (k₁ - k₂) := by omega
    rw [hsplit, Function.iterate_add_apply] at heq
    have h1 := hinj k₂ heq
    have hmem : ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[k₁ - k₂]) a₁.1 ∈ T₀ := by
      rw [h1]; exact hAT a₂.2
    exact (hwit a₁).2.2 (k₁ - k₂) (by omega) (by omega) hmem

lemma seamStart_succ_ne_of_ne {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    {T₀ A₀ : Finset (Tor d L)} (hAT : A₀ ⊆ T₀) {φ₀ : Tor d L → Tor d L}
    {ωe : EdgeCfg d L N hd} {j : ↥A₀ → ℕ}
    (hwit : torusWitness hL hd T₀ A₀ φ₀ ωe j)
    {a₁ a₂ : ↥A₀} {k₁ k₂ : ℕ} (hk₁ : k₁ < j a₁) (hk₂ : k₂ < j a₂)
    (hne : (a₁, k₁) ≠ (a₂, k₂)) :
    seamStart hL hd ωe a₁.1 (k₁ + 1) ≠ seamStart hL hd ωe a₂.1 (k₂ + 1) := by
  intro heq
  unfold seamStart at heq
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
  exact seamStart_ne_of_ne hL hd hAT hwit hk₁ hk₂ hne ((edgeTorusPerm hL hd ωe).injective heq)

lemma strandPos_ne_of_ne {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    {T₀ A₀ : Finset (Tor d L)} (hAT : A₀ ⊆ T₀) {φ₀ : Tor d L → Tor d L}
    {ωe : EdgeCfg d L N hd} {j : ↥A₀ → ℕ}
    (hwit : torusWitness hL hd T₀ A₀ φ₀ ωe j)
    {a₁ a₂ : ↥A₀} {k₁ k₂ : ℕ} (hk₁ : k₁ < j a₁) (hk₂ : k₂ < j a₂)
    (hne : (a₁, k₁) ≠ (a₂, k₂)) (s : ℕ) (hs : s ≤ numLayers d N) :
    strandPos hL hd ωe a₁.1 k₁ s hs ≠ strandPos hL hd ωe a₂.1 k₂ s hs := by
  intro heq
  exact seamStart_ne_of_ne hL hd hAT hwit hk₁ hk₂ hne ((segPermE hL hd ωe 0 s (by omega)).injective heq)

private lemma eq_or_mate_of_edgeSwOf_eq_real {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    {s : Fin (numLayers d N)} {u v : Tor d L}
    (h : edgeSwOf hL hd s u = edgeSwOf hL hd s v) :
    v = u ∨ v = mate (layerM hd s) u := by
  have h1 := congrArg (fun e => e.1.2) h
  dsimp only [edgeSwOf] at h1
  split_ifs at h1 with hu hv1 hv2
  · dsimp only at h1; exact Or.inl h1.symm
  · dsimp only at h1
    have hmv : mate (layerM hd s) v = prevT v (mdir (layerM hd s)) := by simp [mate, hv1]
    rw [← hmv] at h1
    exact Or.inr ((mate_invol hL (layerM hd s) v).symm.trans (congrArg (mate (layerM hd s)) h1.symm))
  · dsimp only at h1
    have hmu : mate (layerM hd s) u = prevT u (mdir (layerM hd s)) := by simp [mate, hu]
    rw [← hmu] at h1
    exact Or.inr h1.symm
  · dsimp only at h1
    have hmu : mate (layerM hd s) u = prevT u (mdir (layerM hd s)) := by simp [mate, hu]
    have hmv : mate (layerM hd s) v = prevT v (mdir (layerM hd s)) := by simp [mate, hv2]
    rw [← hmu, ← hmv] at h1
    exact Or.inl ((mate_invol hL (layerM hd s) v).symm.trans
      ((congrArg (mate (layerM hd s)) h1.symm).trans (mate_invol hL (layerM hd s) u)))

/-- Exact identification of `realMidWalk` with `strandPos` at lap `k = (S_h + t) / S`,
layer `s = (S_h + t) % S`. -/
lemma realMidWalk_eq_strandPos {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {r_h : ℕ} (h2rh : 2 * r_h ≤ N) (ωe : EdgeCfg d L N hd) (a : Tor d L)
    {ka t : ℕ} (hka : 1 ≤ ka) (ht : t < midLen d N r_h ka) :
    let S := numLayers d N
    let k := (2 * d * r_h + t) / S
    let s := (2 * d * r_h + t) % S
    k < ka ∧
    (s < 2 * d * r_h → 1 ≤ k) ∧
    (2 * d * (N - r_h) ≤ s → k + 1 < ka) ∧
    realMidWalk hL hd hN r_h ωe (uEnd hL hd hN r_h ωe a) t =
      strandPos hL hd ωe a k s (le_of_lt (Nat.mod_lt _ (numLayers_pos hd hN))) := by
  intro S k s
  have hSpos : 0 < S := numLayers_pos hd hN
  have hSh_le : 2 * d * r_h ≤ S := Nat.mul_le_mul_left (2 * d) (by omega)
  have hdivmod : k * S + s = 2 * d * r_h + t := by
    have := Nat.div_add_mod (2 * d * r_h + t) S
    dsimp only [k, s]; linarith
  have hs_lt : s < S := Nat.mod_lt _ hSpos
  have hsum_R : 2 * d * (N - r_h) + 2 * d * r_h = S := by
    unfold S numLayers
    have : (N - r_h) + r_h = N := Nat.sub_add_cancel (by omega)
    calc 2 * d * (N - r_h) + 2 * d * r_h = 2 * d * ((N - r_h) + r_h) := by ring
      _ = 2 * d * N := by rw [this]
  have h2Sh : 2 * (2 * d * r_h) ≤ ka * S := by
    have : 2 * (2 * d * r_h) ≤ S := by unfold S numLayers; nlinarith
    exact this.trans (Nat.le_mul_of_pos_left S hka)
  have hbound : 2 * d * r_h + t < ka * S - 2 * d * r_h := by
    have ht' : t < ka * S - 2 * (2 * d * r_h) := ht
    omega
  have hk_lt : k < ka := by
    have : k * S < ka * S := by omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hL_imp : s < 2 * d * r_h → 1 ≤ k := by
    intro hsL
    by_contra hk0
    have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hk_eq, zero_mul, zero_add] at hdivmod; omega
  have hR_imp : 2 * d * (N - r_h) ≤ s → k + 1 < ka := by
    intro hsR
    by_contra hge
    have hk_eq : k + 1 = ka := by omega
    have hmul : k * S + S = ka * S := by rw [← hk_eq]; ring
    omega
  refine ⟨hk_lt, hL_imp, hR_imp, ?_⟩
  by_cases hk0 : k = 0
  · have ht_eq : 2 * d * r_h + t = s := by rw [hk0, zero_mul, zero_add] at hdivmod; exact hdivmod.symm
    have hadd := realMidWalk_add hL hd hN r_h ωe (uEnd hL hd hN r_h ωe a) 0 t
    simp only [Nat.zero_add, realMidWalk] at hadd
    rw [hadd, uEnd_eq_segPermE hL hd hN (by omega) ωe a]
    have hseq : (fun j : Fin t => midLayer hd hN r_h j.val) =
        fun j : Fin t => ⟨2 * d * r_h + j.val, by have := j.isLt; show 2 * d * r_h + j.val < S; omega⟩ := by
      funext j; apply Fin.ext; dsimp only [midLayer]
      rw [Nat.mod_eq_of_lt (by have := j.isLt; show 2 * d * r_h + j.val < S; omega)]
    rw [hseq, seqWalk_fwd_eq_segPermE hL hd ωe (2 * d * r_h) t (by show 2 * d * r_h + t ≤ S; omega) _ _ le_rfl,
      ← Equiv.Perm.mul_apply]
    have hseg := segPermE_add_real hL hd ωe 0 (2 * d * r_h) t (by show 0 + (2 * d * r_h + t) ≤ S; omega)
    simp only [Nat.zero_add] at hseg
    rw [hseg]
    unfold strandPos seamStart
    rw [hk0, Function.iterate_zero_apply]
    have : ∀ (k₁ k₂ : ℕ) (hk₁ : 0 + k₁ ≤ numLayers d N) (hk₂ : 0 + k₂ ≤ numLayers d N), k₁ = k₂ →
        segPermE hL hd ωe 0 k₁ hk₁ a = segPermE hL hd ωe 0 k₂ hk₂ a := by rintro _ _ _ _ rfl; rfl
    exact this _ _ _ _ ht_eq
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have htsplit : t = (k * S - 2 * d * r_h) + s := by
      have : 2 * d * r_h ≤ k * S := hSh_le.trans (Nat.le_mul_of_pos_left S hk1)
      omega
    have hmod0 : (2 * d * r_h + (k * S - 2 * d * r_h)) % S = 0 := by
      have : 2 * d * r_h ≤ k * S := hSh_le.trans (Nat.le_mul_of_pos_left S hk1)
      rw [Nat.add_sub_of_le this, Nat.mul_mod_left]
    have hlhs : realMidWalk hL hd hN r_h ωe (uEnd hL hd hN r_h ωe a) t =
        realMidWalk hL hd hN r_h ωe (uEnd hL hd hN r_h ωe a) ((k * S - 2 * d * r_h) + s) :=
      congrArg _ htsplit
    rw [hlhs, realMidWalk_add, realMidWalk_at_seam hL hd hN (by omega) ωe a k hk1]
    have hseq : (fun j : Fin s => midLayer hd hN r_h ((k * S - 2 * d * r_h) + j.val)) =
        fun j : Fin s => ⟨0 + j.val, by have := j.isLt; show 0 + j.val < S; omega⟩ := by
      funext j; apply Fin.ext; dsimp only [midLayer]
      rw [show 2 * d * r_h + (k * S - 2 * d * r_h + j.val) = (2 * d * r_h + (k * S - 2 * d * r_h)) + j.val by omega,
        Nat.add_mod, hmod0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (lt_trans j.isLt hs_lt), Nat.zero_add]
    rw [hseq, seqWalk_fwd_eq_segPermE hL hd ωe 0 s (by show 0 + s ≤ S; omega) _ _ le_rfl]
    rfl

/-- Any switch in `Q_L_all` belongs to some lap-`0` strand in Band `L`. -/
lemma mem_Q_L_all_implies_strand {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {r_h : ℕ} (hrN : r_h ≤ N) (A₀ : Finset (Tor d L)) (ωe : EdgeCfg d L N hd)
    {e : EdgeSw d L N hd} (he : e ∈ Q_L_all hL hd hN r_h A₀ ωe) :
    ∃ (a₂ : ↥A₀) (s : Fin (numLayers d N)), s.val < 2 * d * r_h ∧
      e = edgeSwOf hL hd s (strandPos hL hd ωe a₂.1 0 s.val (le_of_lt s.isLt)) := by
  obtain ⟨a₂, ha₂, hea⟩ := Finset.mem_biUnion.mp he
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hea
  have hval : (fwdEndSeq hd hN r_h t).val = t.val := fwdEndSeq_val hd hN hrN t
  refine ⟨⟨a₂, ha₂⟩, fwdEndSeq hd hN r_h t, by rw [hval]; exact t.isLt, ?_⟩
  congr 1
  have hseq : fwdEndSeq hd hN r_h = fun j : Fin (2 * d * r_h) =>
      ⟨0 + j.val, by unfold numLayers; have := j.isLt; nlinarith⟩ := by
    funext j; apply Fin.ext; rw [fwdEndSeq_val hd hN hrN j]; dsimp only; omega
  rw [hseq, seqWalk_fwd_eq_segPermE hL hd ωe 0 (2 * d * r_h) (by unfold numLayers; nlinarith) a₂ t.val (le_of_lt t.isLt)]
  unfold strandPos seamStart; rw [Function.iterate_zero_apply]
  have : ∀ (k₁ k₂ : ℕ) (hk₁ : 0 + k₁ ≤ numLayers d N) (hk₂ : 0 + k₂ ≤ numLayers d N), k₁ = k₂ →
      segPermE hL hd ωe 0 k₁ hk₁ a₂ = segPermE hL hd ωe 0 k₂ hk₂ a₂ := by rintro _ _ _ _ rfl; rfl
  exact this _ _ _ _ (by simp)

/-- Any switch in `Q_R_all` on `torusWitness` belongs to some final-lap strand in Band `R`. -/
lemma mem_Q_R_all_implies_strand {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {r_h : ℕ} (hr1 : 1 ≤ r_h) (hrN : r_h ≤ N)
    {T₀ A₀ : Finset (Tor d L)} {φ₀ : Tor d L → Tor d L}
    {ωe : EdgeCfg d L N hd} {j : ↥A₀ → ℕ}
    (hwit : torusWitness hL hd T₀ A₀ φ₀ ωe j)
    {e : EdgeSw d L N hd} (he : e ∈ Q_R_all hL hd hN r_h hr1 hrN A₀ φ₀ ωe) :
    ∃ (a₂ : ↥A₀) (s : Fin (numLayers d N)), 2 * d * (N - r_h) ≤ s.val ∧
      e = edgeSwOf hL hd s (strandPos hL hd ωe a₂.1 (j a₂ - 1) s.val (le_of_lt s.isLt)) := by
  obtain ⟨a₂, ha₂, hea⟩ := Finset.mem_biUnion.mp he
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hea
  let a₂' : ↥A₀ := ⟨a₂, ha₂⟩
  let s := bwdEndSeq hd hN r_h hr1 hrN t
  have hs_val : s.val = 2 * d * N - 1 - t.val := bwdEndSeq_val hd hN hr1 hrN t
  have hsum_R : 2 * d * (N - r_h) + 2 * d * r_h = numLayers d N := by
    unfold numLayers
    have : (N - r_h) + r_h = N := Nat.sub_add_cancel hrN
    calc 2 * d * (N - r_h) + 2 * d * r_h = 2 * d * ((N - r_h) + r_h) := by ring
      _ = 2 * d * N := by rw [this]
  have hSh_le : 2 * d * r_h ≤ 2 * d * N := Nat.mul_le_mul_left (2 * d) hrN
  have ht_lt : t.val < 2 * d * N := lt_of_lt_of_le t.isLt hSh_le
  have hs_ge : 2 * d * (N - r_h) ≤ s.val := by
    unfold numLayers at hsum_R; have := t.isLt; omega
  refine ⟨a₂', s, hs_ge, ?_⟩
  -- Compare `seqWalk bwd (φ₀ a₂) t.val` with `layerPermE s (strandPos a₂ (j a₂' - 1) s.val)`:
  have hpos_eq : seqWalk hL hd ωe (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a₂) t.val (le_of_lt t.isLt) =
      layerPermE hL hd ωe s (strandPos hL hd ωe a₂ (j a₂' - 1) s.val (le_of_lt s.isLt)) := by
    have hpref : seqWalk hL hd ωe (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a₂) t.val (le_of_lt t.isLt) =
        (segPermE hL hd ωe (s.val + 1) t.val (by unfold numLayers; omega))⁻¹ (φ₀ a₂) := by
      have hseq_sub : ∀ (m : ℕ) (hm : m ≤ t.val),
          seqWalk hL hd ωe (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a₂) m (hm.trans (le_of_lt t.isLt)) =
          seqWalk hL hd ωe (fun i : Fin t.val => ⟨(s.val + 1) + t.val - 1 - i.val, by
            unfold numLayers; have := i.isLt; omega⟩) (φ₀ a₂) m hm := by
        intro m hm; induction m with
        | zero => rfl
        | succ m ihm =>
          rw [seqWalk, seqWalk, ihm (by omega)]
          congr 2; apply Fin.ext
          rw [bwdEndSeq_val hd hN hr1 hrN]; dsimp only
          omega
      rw [hseq_sub t.val le_rfl]
      exact seqWalk_bwd_eq_segPermE_inv hL hd ωe (s.val + 1) t.val (by unfold numLayers; omega) (φ₀ a₂)
    rw [hpref]
    change (segPermE hL hd ωe (s.val + 1) t.val _).symm (φ₀ a₂) = _
    rw [Equiv.symm_apply_eq]
    have h1 : layerPermE hL hd ωe s (strandPos hL hd ωe a₂ (j a₂' - 1) s.val (le_of_lt s.isLt)) =
        strandPos hL hd ωe a₂ (j a₂' - 1) (s.val + 1) (by omega) := by
      unfold strandPos
      have hstep : segPermE hL hd ωe 0 (s.val + 1) (by omega) =
          layerPermE hL hd ωe s * segPermE hL hd ωe 0 s.val (by omega) := by
        change layerPermE hL hd ωe ⟨0 + s.val, _⟩ * segPermE hL hd ωe 0 s.val _ = _
        congr 2; apply Fin.ext; simp
      rw [hstep, Equiv.Perm.mul_apply]
    rw [h1]
    have hfull := strandPos_advance hL hd ωe a₂ (j a₂' - 1) (s.val + 1) (numLayers d N) (by omega) le_rfl
    have hsub_eq : numLayers d N - (s.val + 1) = t.val := by unfold numLayers; omega
    have hadv : segPermE hL hd ωe (s.val + 1) t.val (by unfold numLayers; omega)
        (strandPos hL hd ωe a₂ (j a₂' - 1) (s.val + 1) (by omega)) =
        strandPos hL hd ωe a₂ (j a₂' - 1) (numLayers d N) le_rfl := by
      rw [← hfull]
      have : ∀ (k₁ k₂ : ℕ) (hk₁ : (s.val + 1) + k₁ ≤ numLayers d N) (hk₂ : (s.val + 1) + k₂ ≤ numLayers d N),
          k₁ = k₂ → segPermE hL hd ωe (s.val + 1) k₁ hk₁ (strandPos hL hd ωe a₂ (j a₂' - 1) (s.val + 1) (by omega)) =
          segPermE hL hd ωe (s.val + 1) k₂ hk₂ (strandPos hL hd ωe a₂ (j a₂' - 1) (s.val + 1) (by omega)) := by
        rintro _ _ _ _ rfl; rfl
      exact this _ _ _ _ hsub_eq.symm
    rw [hadv, strandPos_full]
    have hj1 : j a₂' - 1 + 1 = j a₂' := Nat.sub_add_cancel (hwit a₂').1
    symm; change seamStart hL hd ωe a₂' (j a₂' - 1 + 1) = φ₀ a₂'
    rw [hj1]; exact (hwit a₂').2.1
  rw [hpos_eq, layerPermE_apply]
  by_cases hbit : ωe (edgeSwOf hL hd s (strandPos hL hd ωe a₂ (j a₂' - 1) s.val (le_of_lt s.isLt)))
  · simp only [hbit, ite_true]; exact edgeSwOf_mate hL hd s _
  · simp only [hbit, Bool.false_eq_true, ite_false]; rfl

/-- Deterministic real bad-contact dichotomy: on `torusPrescribedTrunc ∧ ¬ GoodReal`,
two distinct strands `(a₁, k₁) ≠ (a₂, k₂)` are matched mates at some layer `s` in Band `L`, `R`, or `M`. -/
lemma badReal_implies_two_strand_mate {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {r_h : ℕ} (hr1 : 1 ≤ r_h) (h2rh : 2 * r_h ≤ N)
    {T₀ A₀ : Finset (Tor d L)} (hAT : A₀ ⊆ T₀) {φ₀ : Tor d L → Tor d L}
    (N_ent : ℕ) {ωe : EdgeCfg d L N hd}
    (htrunc : torusPrescribedTrunc hL hd T₀ A₀ φ₀ N_ent ωe)
    (hbad : ¬ GoodReal hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ N_ent ωe) :
    ∃ j ∈ lapTuples A₀ N_ent, torusWitness hL hd T₀ A₀ φ₀ ωe j ∧
      ((∃ (a₁ a₂ : ↥A₀) (k₁ k₂ : ℕ) (s : Fin (numLayers d N)),
          k₁ < j a₁ ∧ k₂ < j a₂ ∧ (a₁, k₁) ≠ (a₂, k₂) ∧ 1 ≤ k₁ ∧ s.val < 2 * d * r_h ∧
          strandPos hL hd ωe a₂.1 k₂ s.val (le_of_lt s.isLt) =
            mate (layerM hd s) (strandPos hL hd ωe a₁.1 k₁ s.val (le_of_lt s.isLt))) ∨
       (∃ (a₁ a₂ : ↥A₀) (k₁ k₂ : ℕ) (s : Fin (numLayers d N)),
          k₁ < j a₁ ∧ k₂ < j a₂ ∧ (a₁, k₁) ≠ (a₂, k₂) ∧ k₁ + 1 < j a₁ ∧ 2 * d * (N - r_h) ≤ s.val ∧
          strandPos hL hd ωe a₂.1 k₂ s.val (le_of_lt s.isLt) =
            mate (layerM hd s) (strandPos hL hd ωe a₁.1 k₁ s.val (le_of_lt s.isLt))) ∨
       (∃ (a₁ a₂ : ↥A₀) (k₁ k₂ : ℕ) (s : Fin (numLayers d N)),
          k₁ < j a₁ ∧ k₂ < j a₂ ∧ (a₁, k₁) ≠ (a₂, k₂) ∧ 2 * d * r_h ≤ s.val ∧ s.val < 2 * d * (N - r_h) ∧
          strandPos hL hd ωe a₂.1 k₂ s.val (le_of_lt s.isLt) =
            mate (layerM hd s) (strandPos hL hd ωe a₁.1 k₁ s.val (le_of_lt s.isLt)))) := by
  obtain ⟨j, hj, hwit⟩ := htrunc
  refine ⟨j, hj, hwit, ?_⟩
  have hnotDisj : ¬ SwDisj hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωe ωe (realMidBits hL hd hN r_h ωe A₀ j) :=
    fun hd' => hbad ⟨j, hj, hwit, hd'⟩
  unfold SwDisj at hnotDisj
  have hcase : (∃ (a : ↥A₀) (t : Fin (midLen d N r_h (j a))),
      midSw hL hd hN r_h (uEnd hL hd hN r_h ωe a.1) (realMidBits hL hd hN r_h ωe A₀ j a) t ∈
        Q_L_all hL hd hN r_h A₀ ωe) ∨
    (∃ (a : ↥A₀) (t : Fin (midLen d N r_h (j a))),
      midSw hL hd hN r_h (uEnd hL hd hN r_h ωe a.1) (realMidBits hL hd hN r_h ωe A₀ j a) t ∈
        Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ ωe) ∨
    (∃ (p₁ p₂ : (a : ↥A₀) × Fin (midLen d N r_h (j a))), p₁ ≠ p₂ ∧
      midSw hL hd hN r_h (uEnd hL hd hN r_h ωe p₁.1.1) (realMidBits hL hd hN r_h ωe A₀ j p₁.1) p₁.2 =
        midSw hL hd hN r_h (uEnd hL hd hN r_h ωe p₂.1.1) (realMidBits hL hd hN r_h ωe A₀ j p₂.1) p₂.2) := by
    by_contra hnone; push Not at hnone
    exact hnotDisj ⟨hnone.1, hnone.2.1, fun p₁ p₂ heq => by
      by_contra hne; exact hnone.2.2 p₁ p₂ hne heq⟩
  -- Helper: decode any `midSw` of `(a, t)` into `(k, s)` with `strandPos`:
  have hmid_decode : ∀ (a : ↥A₀) (t : Fin (midLen d N r_h (j a))),
      let k := (2 * d * r_h + t.val) / numLayers d N
      let s := midLayer hd hN r_h t.val
      k < j a ∧ (s.val < 2 * d * r_h → 1 ≤ k) ∧ (2 * d * (N - r_h) ≤ s.val → k + 1 < j a) ∧
      midSw hL hd hN r_h (uEnd hL hd hN r_h ωe a.1) (realMidBits hL hd hN r_h ωe A₀ j a) t =
        edgeSwOf hL hd s (strandPos hL hd ωe a.1 k s.val (le_of_lt s.isLt)) := by
    intro a t
    have hrm := realMidWalk_eq_strandPos hL hd hN h2rh ωe a.1 (hwit a).1 t.isLt
    refine ⟨hrm.1, hrm.2.1, hrm.2.2.1, ?_⟩
    unfold midSw; rw [midWalk_realMidBits, hrm.2.2.2]; rfl
  rcases hcase with ⟨a₁, t₁, heL⟩ | ⟨a₁, t₁, heR⟩ | ⟨p₁, p₂, hpne, hpeq⟩
  · -- Mid hits Q_L:
    obtain ⟨hk₁, hL₁, _, hsw₁⟩ := hmid_decode a₁ t₁
    rw [hsw₁] at heL
    obtain ⟨a₂, s₂, hs₂L, heq_sw⟩ := mem_Q_L_all_implies_strand hL hd hN (by omega) A₀ ωe heL
    have hs_eq : midLayer hd hN r_h t₁.val = s₂ := by
      have := congrArg (fun e => e.1.1) heq_sw
      rwa [edgeSwOf_layer, edgeSwOf_layer] at this
    subst hs_eq
    set k₁ := (2 * d * r_h + t₁.val) / numLayers d N
    have hk₁_pos : 1 ≤ k₁ := hL₁ hs₂L
    have hne_pair : (a₁, k₁) ≠ (a₂, 0) := fun h => by have := congrArg Prod.snd h; omega
    have hpos_ne := strandPos_ne_of_ne hL hd hAT hwit hk₁ (hwit a₂).1 hne_pair _ (le_of_lt (midLayer hd hN r_h t₁.val).isLt)
    rcases eq_or_mate_of_edgeSwOf_eq_real hL hd heq_sw with heq_pos | hmate
    · exact absurd heq_pos.symm hpos_ne
    · exact Or.inl ⟨a₁, a₂, k₁, 0, midLayer hd hN r_h t₁.val, hk₁, (hwit a₂).1, hne_pair, hk₁_pos, hs₂L, hmate⟩
  · -- Mid hits Q_R:
    obtain ⟨hk₁, _, hR₁, hsw₁⟩ := hmid_decode a₁ t₁
    rw [hsw₁] at heR
    obtain ⟨a₂, s₂, hs₂R, heq_sw⟩ := mem_Q_R_all_implies_strand hL hd hN hr1 (by omega) hwit heR
    have hs_eq : midLayer hd hN r_h t₁.val = s₂ := by
      have := congrArg (fun e => e.1.1) heq_sw
      rwa [edgeSwOf_layer, edgeSwOf_layer] at this
    subst hs_eq
    set k₁ := (2 * d * r_h + t₁.val) / numLayers d N
    have hk₁_lt : k₁ + 1 < j a₁ := hR₁ hs₂R
    have hk₂_lt : j a₂ - 1 < j a₂ := by have := (hwit a₂).1; omega
    have hne_pair : (a₁, k₁) ≠ (a₂, j a₂ - 1) := by
      intro h; have ha := congrArg Prod.fst h; have hk := congrArg Prod.snd h
      subst ha; dsimp only at hk; omega
    have hpos_ne := strandPos_ne_of_ne hL hd hAT hwit hk₁ hk₂_lt hne_pair _ (le_of_lt (midLayer hd hN r_h t₁.val).isLt)
    rcases eq_or_mate_of_edgeSwOf_eq_real hL hd heq_sw with heq_pos | hmate
    · exact absurd heq_pos.symm hpos_ne
    · exact Or.inr (Or.inl ⟨a₁, a₂, k₁, j a₂ - 1, midLayer hd hN r_h t₁.val, hk₁, hk₂_lt, hne_pair, hk₁_lt, hs₂R, hmate⟩)
  · -- Two distinct midSw steps collide:
    obtain ⟨hk₁, hL₁, hR₁, hsw₁⟩ := hmid_decode p₁.1 p₁.2
    obtain ⟨hk₂, _, _, hsw₂⟩ := hmid_decode p₂.1 p₂.2
    rw [hsw₁, hsw₂] at hpeq
    have hs_eq : midLayer hd hN r_h p₁.2.val = midLayer hd hN r_h p₂.2.val := by
      have := congrArg (fun e => e.1.1) hpeq
      rwa [edgeSwOf_layer, edgeSwOf_layer] at this
    set s := midLayer hd hN r_h p₁.2.val
    set k₁ := (2 * d * r_h + p₁.2.val) / numLayers d N
    set k₂ := (2 * d * r_h + p₂.2.val) / numLayers d N
    have hne_pair : (p₁.1, k₁) ≠ (p₂.1, k₂) := by
      intro h; apply hpne
      have ha : p₁.1 = p₂.1 := congrArg Prod.fst h
      have hk : k₁ = k₂ := congrArg Prod.snd h
      have hmod : (2 * d * r_h + p₁.2.val) % numLayers d N = (2 * d * r_h + p₂.2.val) % numLayers d N :=
        congrArg Fin.val hs_eq
      have hval : p₁.2.val = p₂.2.val := by
        have h1 := Nat.div_add_mod (2 * d * r_h + p₁.2.val) (numLayers d N)
        have h2 := Nat.div_add_mod (2 * d * r_h + p₂.2.val) (numLayers d N)
        dsimp only [k₁, k₂] at hk; rw [hk, hmod] at h1; omega
      cases p₁; cases p₂; dsimp only at ha hval; subst ha
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hval))
    have hpeq' : edgeSwOf hL hd s (strandPos hL hd ωe p₁.1.1 k₁ s.val (le_of_lt s.isLt)) =
        edgeSwOf hL hd s (strandPos hL hd ωe p₂.1.1 k₂ s.val (le_of_lt s.isLt)) := by
      have : ∀ (s₁ s₂ : Fin (numLayers d N)), s₁ = s₂ →
          edgeSwOf hL hd s₁ (strandPos hL hd ωe p₂.1.1 k₂ s₁.val (le_of_lt s₁.isLt)) =
          edgeSwOf hL hd s₂ (strandPos hL hd ωe p₂.1.1 k₂ s₂.val (le_of_lt s₂.isLt)) := by
        rintro s₁ _ rfl; rfl
      exact hpeq.trans (this _ _ hs_eq.symm)
    have hpos_ne := strandPos_ne_of_ne hL hd hAT hwit hk₁ hk₂ hne_pair s.val (le_of_lt s.isLt)
    rcases eq_or_mate_of_edgeSwOf_eq_real hL hd hpeq' with heq_pos | hmate
    · exact absurd heq_pos.symm hpos_ne
    · by_cases hsL : s.val < 2 * d * r_h
      · exact Or.inl ⟨p₁.1, p₂.1, k₁, k₂, s, hk₁, hk₂, hne_pair, hL₁ hsL, hsL, hmate⟩
      · by_cases hsR : 2 * d * (N - r_h) ≤ s.val
        · exact Or.inr (Or.inl ⟨p₁.1, p₂.1, k₁, k₂, s, hk₁, hk₂, hne_pair, hR₁ hsR, hsR, hmate⟩)
        · exact Or.inr (Or.inr ⟨p₁.1, p₂.1, k₁, k₂, s, hk₁, hk₂, hne_pair, by omega, by omega, hmate⟩)

/-! ## Section 3: All-Points Localization Event `Loc` and Pin Reduction -/

/-- Forward segment of length `min (2*d*r₁) (S - start)` starting at `start = 2*d*r_start`. -/
def fwdChunkSeq {d N : ℕ} (hd : 0 < d) (hN : 0 < N) (r_start r₁ : ℕ) :
    Fin (min (2 * d * r₁) (numLayers d N - 2 * d * r_start)) → Fin (numLayers d N) :=
  fun t => ⟨2 * d * r_start + t.val, by
    have := t.isLt; have h1 : t.val < numLayers d N - 2 * d * r_start := lt_of_lt_of_le this (min_le_right _ _)
    omega⟩

lemma fwdChunkSeq_injective {d N : ℕ} (hd : 0 < d) (hN : 0 < N) (r_start r₁ : ℕ) :
    Function.Injective (fwdChunkSeq hd hN r_start r₁) := by
  intro i j h; apply Fin.ext
  have := congrArg Fin.val h; dsimp only [fwdChunkSeq] at this; omega

/-- All-points localization event on `B_loc = nbhdT T₀ (2 * R_all)` with checkpoint step `r₁`
and tail scale `H`. -/
def LocEvent {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (T₀ : Finset (Tor d L)) (r_h r₁ K_N : ℕ) (h2rh : 2 * r_h ≤ N)
    (β h H R_all : ℝ) (ωe : EdgeCfg d L N hd) : Prop :=
  let B_loc := nbhdT T₀ (2 * R_all)
  let R₁ := 8 * (d : ℝ) * H
  (∀ u ∈ B_loc, ∀ ℓ ∈ Finset.range (K_N + 1),
    rhoT (segPermE hL hd ωe 0 (2 * d * min N (ℓ * r₁))
      (by unfold numLayers; rw [zero_add]; exact Nat.mul_le_mul_left _ (min_le_left _ _)) u) u ≤
      Real.sqrt β * H) ∧
  (∀ u ∈ B_loc, ∀ ℓ ∈ Finset.range (K_N + 1),
    rhoT (segPermE hL hd ωe 0 (2 * d * min r_h (ℓ * r₁))
      (by unfold numLayers; rw [zero_add]; exact Nat.mul_le_mul_left _ ((min_le_left _ _).trans (by omega))) u) u ≤
      Real.sqrt h * H) ∧
  (∀ u ∈ B_loc, ∀ ℓ ∈ Finset.Icc 1 K_N,
    let M := min r_h (ℓ * r₁)
    rhoT ((segPermE hL hd ωe (2 * d * (N - M)) (2 * d * M) (by
      unfold numLayers
      have hMN : M ≤ N := (min_le_left _ _).trans (by omega)
      have : (N - M) + M = N := Nat.sub_add_cancel hMN
      nlinarith))⁻¹ u) u ≤ Real.sqrt h * H) ∧
  (∀ u ∈ B_loc, ∀ ℓ ∈ Finset.range (K_N + 1),
    let r_st := min N (ℓ * r₁)
    (seqJumps hL hd ωe (fwdChunkSeq hd hN r_st r₁) u _ le_rfl : ℝ) ≤ R₁) ∧
  (∀ u ∈ B_loc, ∀ ℓ ∈ Finset.Icc 1 K_N,
    let M := min r_h (ℓ * r₁)
    (seqJumps hL hd ωe (fwdChunkSeq hd hN (N - M) r₁) u _ le_rfl : ℝ) ≤ R₁)

/-- Tail probability bound on `¬ LocEvent`. -/
lemma edgeProb_not_LocEvent_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β h H R_all : ℝ} (hβ1 : 1 ≤ β) (hh1 : 1 ≤ h) (hH1 : 1 ≤ H) (hRall1 : 1 ≤ R_all)
    (T₀ : Finset (Tor d L)) {r_h r₁ K_N : ℕ} (hr1 : 1 ≤ r_h) (h2rh : 2 * r_h ≤ N)
    (hr₁_pos : 1 ≤ r₁) (hr₁_le : (r₁ : ℝ) * (β / (N : ℝ)) ≤ 1)
    (hh_eq : h = (r_h : ℝ) * (β / (N : ℝ)))
    (hRN_β : 2 * (Real.sqrt β * H) * β ≤ (N : ℝ))
    (hRN_h : 2 * (Real.sqrt h * H) * β ≤ (N : ℝ)) :
    edgeProb (L := L) (N := N) (hd := hd) β
      (fun ωe => ¬ LocEvent hL hd hN T₀ r_h r₁ K_N h2rh β h H R_all ωe) ≤
      10 * (d : ℝ) * Real.exp 1 * ((K_N + 1 : ℕ) : ℝ) * (T₀.card : ℝ) * (6 * R_all) ^ d *
        Real.exp (-H / (8 * (d : ℝ))) := by
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  let B_loc := nbhdT T₀ (2 * R_all)
  let R₁ := 8 * (d : ℝ) * H
  let p₀ : ℝ := 2 * (d : ℝ) * Real.exp 1 * Real.exp (-H / (8 * (d : ℝ)))
  have hp₀_nn : 0 ≤ p₀ := by dsimp only [p₀]; positivity
  have hexp_le_p₀ : Real.exp (-H) ≤ p₀ := by
    dsimp only [p₀]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h1 : -H ≤ -H / (8 * (d : ℝ)) := by
      have : H / (8 * (d : ℝ)) ≤ H := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      rw [neg_div]; linarith
    have h2 : 1 ≤ 2 * (d : ℝ) * Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); nlinarith
    exact (Real.exp_le_exp.mpr h1).trans (le_mul_of_one_le_left (Real.exp_pos _).le h2)
  -- Helper for forward round displacement bound:
  have hfwd_bound : ∀ (u : Tor d L) (M : ℕ) (hMN : M ≤ N) {T : ℝ}, 1 ≤ T →
      (M : ℝ) * (β / (N : ℝ)) ≤ T → 2 * (Real.sqrt T * H) * β ≤ (N : ℝ) →
      edgeProb (L := L) (N := N) (hd := hd) β
        (fun ωe => ¬ (rhoT (segPermE hL hd ωe 0 (2 * d * M)
          (by unfold numLayers; rw [zero_add]; exact Nat.mul_le_mul_left _ hMN) u) u ≤ Real.sqrt T * H)) ≤ p₀ := by
    intro u M hMN T hT1 hMt hRN
    have heq_walk : ∀ ωe : EdgeCfg d L N hd,
        segPermE hL hd ωe 0 (2 * d * M) (by unfold numLayers; rw [zero_add]; exact Nat.mul_le_mul_left _ hMN) u =
          seqWalk hL hd ωe (fwdRoundSeq (sLStart hd hN) M) u (2 * d * M) le_rfl := by
      intro ωe
      have hseq : fwdRoundSeq (sLStart hd hN) M = fun j : Fin (2 * d * M) =>
          ⟨0 + j.val, by unfold numLayers; have := j.isLt; have := Nat.mul_le_mul_left (2 * d) hMN; omega⟩ := by
        funext j; apply Fin.ext; dsimp only [fwdRoundSeq, cycLayer, sLStart]
        simp only [Nat.zero_add]
        exact Nat.mod_eq_of_lt (lt_of_lt_of_le j.isLt (Nat.mul_le_mul_left (2 * d) hMN))
      rw [hseq, seqWalk_fwd_eq_segPermE hL hd ωe 0 (2 * d * M)
        (by unfold numLayers; rw [zero_add]; exact Nat.mul_le_mul_left _ hMN) u (2 * d * M) le_rfl]
    refine (edgeProb_mono hβpos hN (fun ωe h => by
      rw [heq_walk ωe] at h; exact le_of_not_ge h)).trans ?_
    simpa only [ite_true] using edgeProb_roundDisp_rhoT_le hL hd hN hβpos hT1 hH1
      (sLStart hd hN) (by simp [sLStart]) M hMN hMt hRN true u
  -- Helper for backward Band-R displacement bound:
  have hbwd_bound : ∀ (u : Tor d L) (M : ℕ) (hM1 : 1 ≤ M) (hMr : M ≤ r_h),
      edgeProb (L := L) (N := N) (hd := hd) β
        (fun ωe => ¬ (rhoT ((segPermE hL hd ωe (2 * d * (N - M)) (2 * d * M) (by
          unfold numLayers; have hMN : M ≤ N := hMr.trans (by omega)
          have : (N - M) + M = N := Nat.sub_add_cancel hMN; nlinarith))⁻¹ u) u ≤ Real.sqrt h * H)) ≤ p₀ := by
    intro u M hM1 hMr
    have hMN : M ≤ N := hMr.trans (by omega)
    let sM : Fin (numLayers d N) := ⟨2 * d * (N - M), by
      unfold numLayers; exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)⟩
    have hsM_mod : sM.val % (2 * d) = 0 := by dsimp only [sM]; exact Nat.mul_mod_right _ _
    have hsumM : 2 * d * (N - M) + 2 * d * M = numLayers d N := by
      unfold numLayers; have : (N - M) + M = N := Nat.sub_add_cancel hMN
      calc 2 * d * (N - M) + 2 * d * M = 2 * d * ((N - M) + M) := by ring
        _ = 2 * d * N := by rw [this]
    have heq_walk : ∀ ωe : EdgeCfg d L N hd,
        (segPermE hL hd ωe (2 * d * (N - M)) (2 * d * M) (by omega))⁻¹ u =
          seqWalk hL hd ωe (bwdRoundSeq sM M) u (2 * d * M) le_rfl := by
      intro ωe
      have hseq : bwdRoundSeq sM M = fun j : Fin (2 * d * M) =>
          ⟨2 * d * (N - M) + 2 * d * M - 1 - j.val, by have := j.isLt; omega⟩ := by
        funext j; apply Fin.ext; dsimp only [bwdRoundSeq, cycLayer, sM]
        rw [Nat.mod_eq_of_lt (by have := j.isLt; omega)]; have := j.isLt; omega
      rw [hseq, seqWalk_bwd_eq_segPermE_inv]
    have hMt : (M : ℝ) * (β / (N : ℝ)) ≤ h := by
      rw [hh_eq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hMr) (by positivity)
    refine (edgeProb_mono hβpos hN (fun ωe h => by
      rw [heq_walk ωe] at h; exact le_of_not_ge h)).trans ?_
    simpa only [Bool.false_eq_true, ite_false] using edgeProb_roundDisp_rhoT_le hL hd hN hβpos hh1 hH1
      sM hsM_mod M hMN hMt hRN_h false u
  -- Helper for chunk jump bound:
  have hchk_bound : ∀ (u : Tor d L) (r_st : ℕ),
      edgeProb (L := L) (N := N) (hd := hd) β
        (fun ωe => ¬ ((seqJumps hL hd ωe (fwdChunkSeq hd hN r_st r₁) u _ le_rfl : ℝ) ≤ R₁)) ≤ p₀ := by
    intro u r_st
    refine (edgeProb_mono hβpos hN (fun ωe h => le_of_not_ge h)).trans ?_
    exact (edgeProb_chunk_jumps_le hL hd hN hβpos hH1 hr₁_le (min_le_left _ _)
      (fwdChunkSeq_injective hd hN r_st r₁) u).trans hexp_le_p₀
  -- Union bound over the 5 families:
  have hcard_Icc : ((Finset.Icc 1 K_N).card : ℝ) ≤ ((K_N + 1 : ℕ) : ℝ) := by
    have : (Finset.Icc 1 K_N).card ≤ K_N + 1 := by simp [Nat.card_Icc]
    exact_mod_cast this
  have hcard_rng : ((Finset.range (K_N + 1)).card : ℝ) ≤ ((K_N + 1 : ℕ) : ℝ) := by
    simp
  have hfam : ∀ (S : Finset ℕ) (C_S : ℝ), (S.card : ℝ) ≤ C_S →
      ∀ (P : Tor d L → ℕ → EdgeCfg d L N hd → Prop),
      (∀ u ∈ B_loc, ∀ i ∈ S, edgeProb (L := L) (N := N) (hd := hd) β (fun ωe => ¬ P u i ωe) ≤ p₀) →
      edgeProb (L := L) (N := N) (hd := hd) β (fun ωe => ¬ (∀ u ∈ B_loc, ∀ i ∈ S, P u i ωe)) ≤
        (B_loc.card : ℝ) * C_S * p₀ := by
    intro S C_S hSC P hbd
    have h1 := edgeProb_mono hβpos hN (E₁ := fun ωe => ¬ (∀ u ∈ B_loc, ∀ i ∈ S, P u i ωe))
      (E₂ := fun ωe => ∃ u ∈ B_loc, ∃ i ∈ S, ¬ P u i ωe)
      (fun ωe h => by push Not at h; exact h)
    refine h1.trans ((edgeProb_biUnion_le hβpos hN B_loc _).trans ?_)
    calc ∑ u ∈ B_loc, edgeProb (L := L) (N := N) (hd := hd) β (fun ωe => ∃ i ∈ S, ¬ P u i ωe)
        ≤ ∑ u ∈ B_loc, ∑ i ∈ S, edgeProb (L := L) (N := N) (hd := hd) β (fun ωe => ¬ P u i ωe) :=
          Finset.sum_le_sum (fun u _ => edgeProb_biUnion_le hβpos hN S _)
      _ ≤ ∑ _u ∈ B_loc, ∑ _i ∈ S, p₀ :=
          Finset.sum_le_sum (fun u hu => Finset.sum_le_sum (fun i hi => hbd u hu i hi))
      _ = (B_loc.card : ℝ) * (S.card : ℝ) * p₀ := by simp; ring
      _ ≤ (B_loc.card : ℝ) * C_S * p₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSC (Nat.cast_nonneg _)) hp₀_nn
  have hsplit5 : edgeProb (L := L) (N := N) (hd := hd) β
        (fun ωe => ¬ LocEvent hL hd hN T₀ r_h r₁ K_N h2rh β h H R_all ωe) ≤
      5 * (B_loc.card : ℝ) * ((K_N + 1 : ℕ) : ℝ) * p₀ := by
    let P1f : Tor d L → ℕ → EdgeCfg d L N hd → Prop := fun u ℓ ωe =>
      rhoT (segPermE hL hd ωe 0 (2 * d * min N (ℓ * r₁)) (by unfold numLayers; rw [zero_add]; exact Nat.mul_le_mul_left _ (min_le_left _ _)) u) u ≤ Real.sqrt β * H
    let P2f : Tor d L → ℕ → EdgeCfg d L N hd → Prop := fun u ℓ ωe =>
      rhoT (segPermE hL hd ωe 0 (2 * d * min r_h (ℓ * r₁)) (by unfold numLayers; rw [zero_add]; exact Nat.mul_le_mul_left _ ((min_le_left _ _).trans (by omega))) u) u ≤ Real.sqrt h * H
    let P3f : Tor d L → ℕ → EdgeCfg d L N hd → Prop := fun u ℓ ωe =>
      rhoT ((segPermE hL hd ωe (2 * d * (N - min r_h (ℓ * r₁))) (2 * d * min r_h (ℓ * r₁)) (by
        unfold numLayers; have hMN : min r_h (ℓ * r₁) ≤ N := (min_le_left _ _).trans (by omega)
        have : (N - min r_h (ℓ * r₁)) + min r_h (ℓ * r₁) = N := Nat.sub_add_cancel hMN; nlinarith))⁻¹ u) u ≤ Real.sqrt h * H
    let P4f : Tor d L → ℕ → EdgeCfg d L N hd → Prop := fun u ℓ ωe =>
      (seqJumps hL hd ωe (fwdChunkSeq hd hN (min N (ℓ * r₁)) r₁) u _ le_rfl : ℝ) ≤ R₁
    let P5f : Tor d L → ℕ → EdgeCfg d L N hd → Prop := fun u ℓ ωe =>
      (seqJumps hL hd ωe (fwdChunkSeq hd hN (N - min r_h (ℓ * r₁)) r₁) u _ le_rfl : ℝ) ≤ R₁
    let P1 : EdgeCfg d L N hd → Prop := fun ωe => ∀ u ∈ B_loc, ∀ ℓ ∈ Finset.range (K_N + 1), P1f u ℓ ωe
    let P2 : EdgeCfg d L N hd → Prop := fun ωe => ∀ u ∈ B_loc, ∀ ℓ ∈ Finset.range (K_N + 1), P2f u ℓ ωe
    let P3 : EdgeCfg d L N hd → Prop := fun ωe => ∀ u ∈ B_loc, ∀ ℓ ∈ Finset.Icc 1 K_N, P3f u ℓ ωe
    let P4 : EdgeCfg d L N hd → Prop := fun ωe => ∀ u ∈ B_loc, ∀ ℓ ∈ Finset.range (K_N + 1), P4f u ℓ ωe
    let P5 : EdgeCfg d L N hd → Prop := fun ωe => ∀ u ∈ B_loc, ∀ ℓ ∈ Finset.Icc 1 K_N, P5f u ℓ ωe
    have hnot_or : ∀ ωe, ¬ LocEvent hL hd hN T₀ r_h r₁ K_N h2rh β h H R_all ωe →
        (((¬ P1 ωe ∨ ¬ P2 ωe) ∨ ¬ P3 ωe) ∨ ¬ P4 ωe) ∨ ¬ P5 ωe := by
      intro ωe h; by_contra hno; push Not at hno
      exact h ⟨hno.1.1.1.1, hno.1.1.1.2, hno.1.1.2, hno.1.2, hno.2⟩
    have hu : edgeProb (L := L) (N := N) (hd := hd) β
          (fun ωe => ¬ LocEvent hL hd hN T₀ r_h r₁ K_N h2rh β h H R_all ωe) ≤
        edgeProb (L := L) (N := N) (hd := hd) β (fun ωe => ¬ P1 ωe) +
        edgeProb (L := L) (N := N) (hd := hd) β (fun ωe => ¬ P2 ωe) +
        edgeProb (L := L) (N := N) (hd := hd) β (fun ωe => ¬ P3 ωe) +
        edgeProb (L := L) (N := N) (hd := hd) β (fun ωe => ¬ P4 ωe) +
        edgeProb (L := L) (N := N) (hd := hd) β (fun ωe => ¬ P5 ωe) := by
      have hm := edgeProb_mono hβpos hN hnot_or
      have hu1 := edgeProb_union_le hβpos hN (fun ωe => ((¬ P1 ωe ∨ ¬ P2 ωe) ∨ ¬ P3 ωe) ∨ ¬ P4 ωe) (fun ωe => ¬ P5 ωe)
      have hu2 := edgeProb_union_le hβpos hN (fun ωe => (¬ P1 ωe ∨ ¬ P2 ωe) ∨ ¬ P3 ωe) (fun ωe => ¬ P4 ωe)
      have hu3 := edgeProb_union_le hβpos hN (fun ωe => ¬ P1 ωe ∨ ¬ P2 ωe) (fun ωe => ¬ P3 ωe)
      have hu4 := edgeProb_union_le hβpos hN (fun ωe => ¬ P1 ωe) (fun ωe => ¬ P2 ωe)
      linarith only [hm, hu1, hu2, hu3, hu4]
    have hb1 : edgeProb (L := L) (N := N) (hd := hd) β (fun ωe => ¬ P1 ωe) ≤
        (B_loc.card : ℝ) * ((K_N + 1 : ℕ) : ℝ) * p₀ := by
      refine (edgeProb_mono hβpos hN ?_).trans
        (hfam (Finset.range (K_N + 1)) ((K_N + 1 : ℕ) : ℝ) hcard_rng P1f fun u _ ℓ _ => ?_)
      · intro _ h; exact h
      · refine (edgeProb_mono hβpos hN ?_).trans
          (hfwd_bound u (min N (ℓ * r₁)) (min_le_left _ _) hβ1 (by
            have hle : ((min N (ℓ * r₁) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast min_le_left N (ℓ * r₁)
            calc ((min N (ℓ * r₁) : ℕ) : ℝ) * (β / (N : ℝ)) ≤ (N : ℝ) * (β / (N : ℝ)) :=
                  mul_le_mul_of_nonneg_right hle (by positivity)
              _ = β := mul_div_cancel₀ β (Nat.cast_ne_zero.mpr (by omega))) hRN_β)
        intro _ h; exact h
    have hb2 : edgeProb (L := L) (N := N) (hd := hd) β (fun ωe => ¬ P2 ωe) ≤
        (B_loc.card : ℝ) * ((K_N + 1 : ℕ) : ℝ) * p₀ := by
      refine (edgeProb_mono hβpos hN ?_).trans
        (hfam (Finset.range (K_N + 1)) ((K_N + 1 : ℕ) : ℝ) hcard_rng P2f fun u _ ℓ _ => ?_)
      · intro _ h; exact h
      · refine (edgeProb_mono hβpos hN ?_).trans
          (hfwd_bound u (min r_h (ℓ * r₁)) ((min_le_left _ _).trans (by omega)) hh1 (by
            rw [hh_eq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left r_h (ℓ * r₁)) (by positivity)) hRN_h)
        intro _ h; exact h
    have hb3 : edgeProb (L := L) (N := N) (hd := hd) β (fun ωe => ¬ P3 ωe) ≤
        (B_loc.card : ℝ) * ((K_N + 1 : ℕ) : ℝ) * p₀ := by
      refine (edgeProb_mono hβpos hN ?_).trans
        (hfam (Finset.Icc 1 K_N) ((K_N + 1 : ℕ) : ℝ) hcard_Icc P3f fun u _ ℓ hℓ => ?_)
      · intro _ h; exact h
      · refine (edgeProb_mono hβpos hN ?_).trans
          (hbwd_bound u (min r_h (ℓ * r₁)) (by
            have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
            have : 1 ≤ ℓ * r₁ := Nat.mul_pos hℓ1 hr₁_pos
            exact le_min hr1 this) (min_le_left _ _))
        intro _ h; exact h
    have hb4 : edgeProb (L := L) (N := N) (hd := hd) β (fun ωe => ¬ P4 ωe) ≤
        (B_loc.card : ℝ) * ((K_N + 1 : ℕ) : ℝ) * p₀ := by
      exact hfam (Finset.range (K_N + 1)) _ hcard_rng P4f
        (fun u _ ℓ _ => hchk_bound u (min N (ℓ * r₁)))
    have hb5 : edgeProb (L := L) (N := N) (hd := hd) β (fun ωe => ¬ P5 ωe) ≤
        (B_loc.card : ℝ) * ((K_N + 1 : ℕ) : ℝ) * p₀ := by
      exact hfam (Finset.Icc 1 K_N) _ hcard_Icc P5f
        (fun u _ ℓ _ => hchk_bound u (N - min r_h (ℓ * r₁)))
    linarith only [hu, hb1, hb2, hb3, hb4, hb5]
  have hB_card : (B_loc.card : ℝ) ≤ (T₀.card : ℝ) * (6 * R_all) ^ d := by
    have h := nbhdT_card_le T₀ (R := 2 * R_all) (by linarith)
    simpa only [show 3 * (2 * R_all) = 6 * R_all by ring] using h
  refine hsplit5.trans ?_
  calc 5 * (B_loc.card : ℝ) * ((K_N + 1 : ℕ) : ℝ) * p₀
      ≤ 5 * ((T₀.card : ℝ) * (6 * R_all) ^ d) * ((K_N + 1 : ℕ) : ℝ) * p₀ := by
        have hnn : 0 ≤ ((K_N + 1 : ℕ) : ℝ) * p₀ := by positivity
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_card (by norm_num : (0 : ℝ) ≤ 5)) hnn
        linarith only [hmul]
    _ = 10 * (d : ℝ) * Real.exp 1 * ((K_N + 1 : ℕ) : ℝ) * (T₀.card : ℝ) * (6 * R_all) ^ d *
          Real.exp (-H / (8 * (d : ℝ))) := by dsimp only [p₀]; ring

/-- Deterministic localization consequences on `LocEvent`:
1. Every seam start `seamStart a k` (`k ≤ N_ent`) lies in `nbhdT T₀ R_all`.
2. Every strand position in Band `L` stays within `R_h` of `seamStart a k`.
3. Every strand position in Band `R` stays within `R_h` of `seamStart a (k + 1)`.
4. Every strand position at layer `s` stays within `R₁` of its checkpoint `s_ℓ = 2*d*(ℓ*r₁)`. -/
lemma LocEvent_drift_bounds {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {T₀ A₀ : Finset (Tor d L)} (hAT : A₀ ⊆ T₀)
    {r_h r₁ K_N N_ent : ℕ} (hr1 : 1 ≤ r_h) (h2rh : 2 * r_h ≤ N)
    (hr₁_pos : 1 ≤ r₁) (hKN : N ≤ K_N * r₁)
    {β h H : ℝ} (hβ1 : 1 ≤ β) (hh1 : 1 ≤ h) (hhβ : h ≤ β) (hH1 : 1 ≤ H)
    {ωe : EdgeCfg d L N hd}
    (hLoc : LocEvent hL hd hN T₀ r_h r₁ K_N h2rh β h H ((N_ent : ℝ) * ((8 * (d : ℝ) + 1) * Real.sqrt β * H)) ωe) :
    let R₁ := 8 * (d : ℝ) * H
    let R_h := (8 * (d : ℝ) + 1) * Real.sqrt h * H
    let R_lap := (8 * (d : ℝ) + 1) * Real.sqrt β * H
    let R_all := (N_ent : ℝ) * R_lap
    (∀ a ∈ A₀, ∀ k ≤ N_ent, rhoT (seamStart hL hd ωe a k) a ≤ (k : ℝ) * (Real.sqrt β * H) ∧
      seamStart hL hd ωe a k ∈ nbhdT T₀ R_all) ∧
    (∀ a ∈ A₀, ∀ k < N_ent, ∀ (s : Fin (numLayers d N)), s.val < 2 * d * r_h →
      rhoT (strandPos hL hd ωe a k s.val (le_of_lt s.isLt)) (seamStart hL hd ωe a k) ≤ R_h) ∧
    (∀ a ∈ A₀, ∀ k < N_ent, ∀ (s : Fin (numLayers d N)), 2 * d * (N - r_h) ≤ s.val →
      rhoT (strandPos hL hd ωe a k s.val (le_of_lt s.isLt)) (seamStart hL hd ωe a (k + 1)) ≤ R_h) ∧
    (∀ a ∈ A₀, ∀ k < N_ent, ∀ (s : Fin (numLayers d N)),
      let ℓ := (s.val / (2 * d)) / r₁
      let s_ℓ := 2 * d * (ℓ * r₁)
      ℓ ≤ K_N ∧ s_ℓ ≤ s.val ∧
      strandPos hL hd ωe a k s_ℓ (by
        unfold numLayers; have h1 : ℓ * r₁ ≤ s.val / (2 * d) := Nat.div_mul_le_self _ _
        have h2 : s.val / (2 * d) < N := Nat.div_lt_of_lt_mul (by unfold numLayers at s; exact s.isLt)
        dsimp only [s_ℓ]; exact Nat.mul_le_mul_left (2 * d) (h1.trans h2.le)) ∈ nbhdT T₀ (2 * R_all) ∧
      rhoT (strandPos hL hd ωe a k s.val (le_of_lt s.isLt))
        (strandPos hL hd ωe a k s_ℓ (by
          unfold numLayers; have h1 : ℓ * r₁ ≤ s.val / (2 * d) := Nat.div_mul_le_self _ _
          have h2 : s.val / (2 * d) < N := Nat.div_lt_of_lt_mul (by unfold numLayers at s; exact s.isLt)
          dsimp only [s_ℓ]; exact Nat.mul_le_mul_left (2 * d) (h1.trans h2.le))) ≤ R₁) := by
  intro R₁ R_h R_lap R_all
  obtain ⟨hL1, hL2, hL3, hL4, hL5⟩ := hLoc
  have hsqrtβ_ge1 : 1 ≤ Real.sqrt β := by simpa using Real.sqrt_le_sqrt hβ1
  have hsqrth_ge1 : 1 ≤ Real.sqrt h := by simpa using Real.sqrt_le_sqrt hh1
  have hlap_ge : Real.sqrt β * H ≤ R_lap := by
    dsimp only [R_lap]; have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have h1 : (0 : ℝ) ≤ Real.sqrt β * H := by positivity
    nlinarith
  have hstep_full : ∀ u ∈ nbhdT T₀ (2 * R_all), rhoT (edgeTorusPerm hL hd ωe u) u ≤ Real.sqrt β * H := by
    intro u hu
    have h1 := hL1 u hu K_N (Finset.mem_range.mpr (Nat.lt_succ_self K_N))
    have hmin : min N (K_N * r₁) = N := min_eq_left hKN
    have heq : segPermE hL hd ωe 0 (2 * d * min N (K_N * r₁))
        (by unfold numLayers; rw [zero_add]; exact Nat.mul_le_mul_left _ (min_le_left _ _)) u = edgeTorusPerm hL hd ωe u := by
      have hlen : 2 * d * min N (K_N * r₁) = numLayers d N := by rw [hmin]
      have : ∀ (k : ℕ) (hk : 0 + k ≤ numLayers d N), k = numLayers d N →
          segPermE hL hd ωe 0 k hk u = edgeTorusPerm hL hd ωe u := by
        rintro _ _ rfl; rfl
      exact this _ _ hlen
    rwa [heq] at h1
  have hseam : ∀ a ∈ A₀, ∀ k ≤ N_ent,
      rhoT (seamStart hL hd ωe a k) a ≤ (k : ℝ) * (Real.sqrt β * H) ∧
      seamStart hL hd ωe a k ∈ nbhdT T₀ R_all := by
    intro a ha k
    induction k with
    | zero =>
      intro _
      have h0 : seamStart hL hd ωe a 0 = a := rfl
      refine ⟨by rw [h0, rhoT_self]; simp, ?_⟩
      rw [h0, mem_nbhdT]; exact ⟨a, hAT ha, by rw [rhoT_self]; dsimp only [R_all, R_lap]; positivity⟩
    | succ k ih =>
      intro hk
      have hN_ge : ((k + 1 : ℕ) : ℝ) * (Real.sqrt β * H) ≤ R_all := by
        dsimp only [R_all]
        exact mul_le_mul (by exact_mod_cast hk) hlap_ge (by positivity) (Nat.cast_nonneg N_ent)
      obtain ⟨hd_prev, hmem_prev⟩ := ih (by omega)
      have hmem2 : seamStart hL hd ωe a k ∈ nbhdT T₀ (2 * R_all) := by
        rw [mem_nbhdT] at hmem_prev ⊢
        obtain ⟨x, hx, hrx⟩ := hmem_prev
        exact ⟨x, hx, by linarith [show 0 ≤ R_all by dsimp only [R_all, R_lap]; positivity]⟩
      have hstep := hstep_full _ hmem2
      have hsucc : seamStart hL hd ωe a (k + 1) = edgeTorusPerm hL hd ωe (seamStart hL hd ωe a k) := by
        unfold seamStart; rw [Function.iterate_succ_apply']
      have htri : rhoT (seamStart hL hd ωe a (k + 1)) a ≤ ((k + 1 : ℕ) : ℝ) * (Real.sqrt β * H) := by
        rw [hsucc]
        have := rhoT_tri (edgeTorusPerm hL hd ωe (seamStart hL hd ωe a k)) (seamStart hL hd ωe a k) a
        push_cast; linarith
      refine ⟨htri, ?_⟩
      rw [mem_nbhdT]; exact ⟨a, hAT ha, htri.trans hN_ge⟩
  -- Helper: advancing within a forward chunk from `2*d*r_st` to `s` moves by `≤ R₁`:
  have hchunk_rho : ∀ (w : Tor d L) (r_st s : ℕ) (h1 : 2 * d * r_st ≤ s) (hs : s < numLayers d N)
      (h2 : s - 2 * d * r_st ≤ 2 * d * r₁),
      (seqJumps hL hd ωe (fwdChunkSeq hd hN r_st r₁) w _ le_rfl : ℝ) ≤ R₁ →
      rhoT (segPermE hL hd ωe (2 * d * r_st) (s - 2 * d * r_st) (by omega) w) w ≤ R₁ := by
    intro w r_st s h1 hs h2 hjR
    set K_c := min (2 * d * r₁) (numLayers d N - 2 * d * r_st)
    have hleK : s - 2 * d * r_st ≤ K_c := le_min h2 (by omega)
    have hseq_eq : segPermE hL hd ωe (2 * d * r_st) (s - 2 * d * r_st) (by omega) w =
        seqWalk hL hd ωe (fwdChunkSeq hd hN r_st r₁) w (s - 2 * d * r_st) hleK := by
      have haux : ∀ (m : ℕ) (hm : m ≤ K_c),
          seqWalk hL hd ωe (fwdChunkSeq hd hN r_st r₁) w m hm =
            segPermE hL hd ωe (2 * d * r_st) m (by
              have : m ≤ numLayers d N - 2 * d * r_st := hm.trans (min_le_right _ _); omega) w := by
        intro m hm; induction m with
        | zero => rfl
        | succ m ihm => simp only [seqWalk, segPermE, segPerm, Equiv.Perm.mul_apply, ihm (by omega)]; rfl
      exact (haux (s - 2 * d * r_st) hleK).symm
    rw [hseq_eq]
    have hrho := rhoT_seqWalk_le_seqJumps hL hd ωe (fwdChunkSeq hd hN r_st r₁) w (s - 2 * d * r_st) hleK
    have hmono : (seqJumps hL hd ωe (fwdChunkSeq hd hN r_st r₁) w (s - 2 * d * r_st) hleK : ℝ) ≤
        (seqJumps hL hd ωe (fwdChunkSeq hd hN r_st r₁) w K_c le_rfl : ℝ) := by
      exact_mod_cast seqJumps_mono hL hd ωe (fwdChunkSeq hd hN r_st r₁) w hleK le_rfl
    linarith
  -- Part 4 (arbitrary layer `s` checkpoint `s_ℓ`):
  have hpart4 : ∀ a ∈ A₀, ∀ k < N_ent, ∀ (s : Fin (numLayers d N)),
      let ℓ := (s.val / (2 * d)) / r₁
      let s_ℓ := 2 * d * (ℓ * r₁)
      ℓ ≤ K_N ∧ s_ℓ ≤ s.val ∧
      strandPos hL hd ωe a k s_ℓ (by
        unfold numLayers; dsimp only [s_ℓ]
        have h1 : ℓ * r₁ ≤ s.val / (2 * d) := Nat.div_mul_le_self _ _
        have h2 : s.val / (2 * d) < N := Nat.div_lt_of_lt_mul (by unfold numLayers at s; exact s.isLt)
        exact Nat.mul_le_mul_left (2 * d) (le_of_lt (lt_of_le_of_lt h1 h2))) ∈ nbhdT T₀ (2 * R_all) ∧
      rhoT (strandPos hL hd ωe a k s.val (le_of_lt s.isLt))
        (strandPos hL hd ωe a k s_ℓ (by
          unfold numLayers; dsimp only [s_ℓ]
          have h1 : ℓ * r₁ ≤ s.val / (2 * d) := Nat.div_mul_le_self _ _
          have h2 : s.val / (2 * d) < N := Nat.div_lt_of_lt_mul (by unfold numLayers at s; exact s.isLt)
          exact Nat.mul_le_mul_left (2 * d) (le_of_lt (lt_of_le_of_lt h1 h2)))) ≤ R₁ := by
    intro a ha k hk s ℓ s_ℓ
    have hsr_lt : s.val / (2 * d) < N := Nat.div_lt_of_lt_mul (by unfold numLayers at s; exact s.isLt)
    have hℓr_le : ℓ * r₁ ≤ s.val / (2 * d) := Nat.div_mul_le_self _ _
    have hℓr_ltN : ℓ * r₁ < N := lt_of_le_of_lt hℓr_le hsr_lt
    have hℓ_le : ℓ ≤ K_N := by
      by_contra hgt
      have h1 : K_N * r₁ < ℓ * r₁ := Nat.mul_lt_mul_of_pos_right (by omega) hr₁_pos
      omega
    have hsℓ_le : s_ℓ ≤ s.val := by
      have : 2 * d * (s.val / (2 * d)) ≤ s.val := Nat.mul_div_le s.val (2 * d)
      have : 2 * d * (ℓ * r₁) ≤ 2 * d * (s.val / (2 * d)) := Nat.mul_le_mul_left _ hℓr_le
      omega
    have hdiff_le : s.val - s_ℓ ≤ 2 * d * r₁ := by
      have h1 : s.val / (2 * d) < (ℓ + 1) * r₁ := by
        have := Nat.lt_mul_div_succ (s.val / (2 * d)) hr₁_pos
        dsimp only [ℓ]; nlinarith
      have h2 : s.val < 2 * d * (s.val / (2 * d) + 1) := by
        have := Nat.lt_mul_div_succ s.val (by positivity : 0 < 2 * d)
        linarith
      have h3 : s.val / (2 * d) + 1 ≤ ℓ * r₁ + r₁ := by nlinarith
      have h4 : 2 * d * (s.val / (2 * d) + 1) ≤ 2 * d * (ℓ * r₁) + 2 * d * r₁ := by nlinarith
      dsimp only [s_ℓ]; omega
    have hu_mem := (hseam a ha k (le_of_lt hk)).2
    have hu_mem2 : seamStart hL hd ωe a k ∈ nbhdT T₀ (2 * R_all) := by
      rw [mem_nbhdT] at hu_mem ⊢
      obtain ⟨x, hx, hrx⟩ := hu_mem
      exact ⟨x, hx, by linarith [show 0 ≤ R_all by dsimp only [R_all, R_lap]; positivity]⟩
    have hchk1 := hL1 _ hu_mem2 ℓ (Finset.mem_range.mpr (by omega))
    have hminN : min N (ℓ * r₁) = ℓ * r₁ := min_eq_right (le_of_lt hℓr_ltN)
    have hw_eq : segPermE hL hd ωe 0 (2 * d * min N (ℓ * r₁))
        (by unfold numLayers; rw [zero_add]; exact Nat.mul_le_mul_left (2 * d) (min_le_left N (ℓ * r₁))) (seamStart hL hd ωe a k) =
        strandPos hL hd ωe a k s_ℓ (by unfold numLayers; dsimp only [s_ℓ]; exact Nat.mul_le_mul_left (2 * d) hℓr_ltN.le) := by
      unfold strandPos
      have : ∀ (k₁ k₂ : ℕ) (hk₁ : 0 + k₁ ≤ numLayers d N) (hk₂ : 0 + k₂ ≤ numLayers d N), k₁ = k₂ →
          segPermE hL hd ωe 0 k₁ hk₁ (seamStart hL hd ωe a k) =
          segPermE hL hd ωe 0 k₂ hk₂ (seamStart hL hd ωe a k) := by rintro _ _ _ _ rfl; rfl
      exact this _ _ _ _ (by dsimp only [s_ℓ]; rw [hminN])
    rw [hw_eq] at hchk1
    have hw_mem2 : strandPos hL hd ωe a k s_ℓ (by unfold numLayers; dsimp only [s_ℓ]; exact Nat.mul_le_mul_left (2 * d) hℓr_ltN.le) ∈ nbhdT T₀ (2 * R_all) := by
      rw [mem_nbhdT] at hu_mem ⊢
      obtain ⟨x, hx, hrx⟩ := hu_mem
      have h1N : (1 : ℝ) ≤ (N_ent : ℝ) := by exact_mod_cast (show 1 ≤ N_ent by omega)
      have hβ_le : Real.sqrt β * H ≤ R_all := by
        dsimp only [R_all]; calc Real.sqrt β * H = 1 * (Real.sqrt β * H) := (one_mul _).symm
          _ ≤ (N_ent : ℝ) * R_lap := mul_le_mul h1N hlap_ge (by positivity) (by positivity)
      exact ⟨x, hx, (rhoT_tri _ _ _).trans (by linarith)⟩
    refine ⟨hℓ_le, hsℓ_le, hw_mem2, ?_⟩
    have hj4 := hL4 _ hw_mem2 ℓ (Finset.mem_range.mpr (by omega))
    have hj4' : (seqJumps hL hd ωe (fwdChunkSeq hd hN (ℓ * r₁) r₁)
        (strandPos hL hd ωe a k s_ℓ (by unfold numLayers; dsimp only [s_ℓ]; exact Nat.mul_le_mul_left (2 * d) hℓr_ltN.le)) _ le_rfl : ℝ) ≤ R₁ := by
      dsimp only at hj4
      have hsub : ∀ (r₁' r₂' : ℕ), r₁' = r₂' →
          (seqJumps hL hd ωe (fwdChunkSeq hd hN r₁' r₁)
            (strandPos hL hd ωe a k s_ℓ (by unfold numLayers; dsimp only [s_ℓ]; exact Nat.mul_le_mul_left (2 * d) hℓr_ltN.le))
            (min (2 * d * r₁) (numLayers d N - 2 * d * r₁')) le_rfl : ℝ) ≤ R₁ →
          (seqJumps hL hd ωe (fwdChunkSeq hd hN r₂' r₁)
            (strandPos hL hd ωe a k s_ℓ (by unfold numLayers; dsimp only [s_ℓ]; exact Nat.mul_le_mul_left (2 * d) hℓr_ltN.le))
            (min (2 * d * r₁) (numLayers d N - 2 * d * r₂')) le_rfl : ℝ) ≤ R₁ := by
        rintro r₁' _ rfl h; exact h
      exact hsub _ _ hminN hj4
    rw [← strandPos_advance hL hd ωe a k s_ℓ s.val hsℓ_le (le_of_lt s.isLt)]
    exact hchunk_rho _ (ℓ * r₁) s.val hsℓ_le s.isLt hdiff_le hj4'
  refine ⟨hseam, ?_, ?_, hpart4⟩
  · -- Part 2 (Band L drift ≤ R_h):
    intro a ha k hk s hsL
    obtain ⟨hℓ_le, hsℓ_le, _, hchk_step⟩ := hpart4 a ha k hk s
    set ℓ := (s.val / (2 * d)) / r₁
    set s_ℓ := 2 * d * (ℓ * r₁)
    have hℓr_lt_rh : ℓ * r₁ < r_h := by
      have h1 : ℓ * r₁ ≤ s.val / (2 * d) := Nat.div_mul_le_self _ _
      have h2 : s.val / (2 * d) < r_h := Nat.div_lt_of_lt_mul hsL
      omega
    have hmin_rh : min r_h (ℓ * r₁) = ℓ * r₁ := min_eq_right (le_of_lt hℓr_lt_rh)
    have hu_mem := (hseam a ha k (le_of_lt hk)).2
    have hu_mem2 : seamStart hL hd ωe a k ∈ nbhdT T₀ (2 * R_all) := by
      rw [mem_nbhdT] at hu_mem ⊢
      obtain ⟨x, hx, hrx⟩ := hu_mem
      exact ⟨x, hx, by linarith [show 0 ≤ R_all by dsimp only [R_all, R_lap]; positivity]⟩
    have hchk2 := hL2 _ hu_mem2 ℓ (Finset.mem_range.mpr (by omega))
    have hw_eq : segPermE hL hd ωe 0 (2 * d * min r_h (ℓ * r₁))
        (by unfold numLayers; rw [zero_add]; exact Nat.mul_le_mul_left (2 * d) ((min_le_left r_h (ℓ * r₁)).trans (show r_h ≤ N by omega))) (seamStart hL hd ωe a k) =
        strandPos hL hd ωe a k s_ℓ (by unfold numLayers; dsimp only [s_ℓ]; exact Nat.mul_le_mul_left (2 * d) (le_of_lt (lt_of_lt_of_le hℓr_lt_rh (show r_h ≤ N by omega)))) := by
      unfold strandPos
      have : ∀ (k₁ k₂ : ℕ) (hk₁ : 0 + k₁ ≤ numLayers d N) (hk₂ : 0 + k₂ ≤ numLayers d N), k₁ = k₂ →
          segPermE hL hd ωe 0 k₁ hk₁ (seamStart hL hd ωe a k) =
          segPermE hL hd ωe 0 k₂ hk₂ (seamStart hL hd ωe a k) := by rintro _ _ _ _ rfl; rfl
      exact this _ _ _ _ (by dsimp only [s_ℓ]; rw [hmin_rh])
    rw [hw_eq] at hchk2
    have htri := rhoT_tri (strandPos hL hd ωe a k s.val (le_of_lt s.isLt))
      (strandPos hL hd ωe a k s_ℓ (by unfold numLayers; dsimp only [s_ℓ]; exact Nat.mul_le_mul_left (2 * d) (le_of_lt (lt_of_lt_of_le hℓr_lt_rh (show r_h ≤ N by omega))))) (seamStart hL hd ωe a k)
    have hRh_ge : Real.sqrt h * H + R₁ ≤ R_h := by
      dsimp only [R_h, R₁]
      calc Real.sqrt h * H + 8 * (d : ℝ) * H
          ≤ Real.sqrt h * H + 8 * (d : ℝ) * (Real.sqrt h * H) := by
            linarith [mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (show (0 : ℝ) ≤ H by linarith) hsqrth_ge1)
              (show (0 : ℝ) ≤ 8 * (d : ℝ) by positivity)]
        _ = (8 * (d : ℝ) + 1) * Real.sqrt h * H := by ring
    linarith
  · -- Part 3 (Band R drift ≤ R_h):
    intro a ha k hk s hsR
    have hsr_lt : s.val / (2 * d) < N := Nat.div_lt_of_lt_mul (by unfold numLayers at s; exact s.isLt)
    have hsr_ge : N - r_h ≤ s.val / (2 * d) :=
      (Nat.le_div_iff_mul_le (by positivity : 0 < 2 * d)).mpr (by rw [mul_comm]; exact hsR)
    set M_b := N - 1 - s.val / (2 * d)
    have hMb_lt : M_b < r_h := by omega
    set ℓ_b := M_b / r₁ + 1
    have hℓb_le : ℓ_b ≤ K_N := by
      by_contra hgt
      have h1 : K_N * r₁ ≤ (M_b / r₁) * r₁ := Nat.mul_le_mul_right r₁ (by omega)
      have h2 : (M_b / r₁) * r₁ ≤ M_b := Nat.div_mul_le_self _ _
      omega
    set M := min r_h (ℓ_b * r₁)
    have hM_ge : M_b + 1 ≤ M := by
      have h1 : M_b < ℓ_b * r₁ := by
        have := Nat.lt_mul_div_succ M_b hr₁_pos
        dsimp only [ℓ_b]; nlinarith
      exact le_min (by omega) (by omega)
    have hM_le_rh : M ≤ r_h := min_le_left _ _
    have hM_le_add : M ≤ M_b + r₁ := by
      have h1 : M ≤ ℓ_b * r₁ := min_le_right _ _
      have h2 : (M_b / r₁) * r₁ ≤ M_b := Nat.div_mul_le_self _ _
      have h3 : ℓ_b * r₁ = (M_b / r₁) * r₁ + r₁ := by dsimp only [ℓ_b]; ring
      omega
    set s_hi := 2 * d * (N - M)
    have hshi_le_S : s_hi ≤ numLayers d N := by
      unfold numLayers; dsimp only [s_hi]; exact Nat.mul_le_mul_left (2 * d) (Nat.sub_le N M)
    have hshi_le : s_hi ≤ s.val := by
      have h1 : N - M ≤ s.val / (2 * d) := by omega
      have h2 : 2 * d * (N - M) ≤ 2 * d * (s.val / (2 * d)) := Nat.mul_le_mul_left _ h1
      have h3 : 2 * d * (s.val / (2 * d)) ≤ s.val := Nat.mul_div_le _ _
      omega
    have hdiff_le : s.val - s_hi ≤ 2 * d * r₁ := by
      have h1 : s.val < 2 * d * (s.val / (2 * d) + 1) := by
        have := Nat.lt_mul_div_succ s.val (by positivity : 0 < 2 * d); linarith
      have h2 : s.val / (2 * d) + 1 ≤ (N - M) + r₁ := by omega
      have h3 : 2 * d * (s.val / (2 * d) + 1) ≤ 2 * d * (N - M) + 2 * d * r₁ := by nlinarith
      dsimp only [s_hi]; omega
    have hu'_mem := (hseam a ha (k + 1) (by omega)).2
    have hu'_mem2 : seamStart hL hd ωe a (k + 1) ∈ nbhdT T₀ (2 * R_all) := by
      rw [mem_nbhdT] at hu'_mem ⊢
      obtain ⟨x, hx, hrx⟩ := hu'_mem
      exact ⟨x, hx, by linarith [show 0 ≤ R_all by dsimp only [R_all, R_lap]; positivity]⟩
    have hMN : M ≤ N := hM_le_rh.trans (show r_h ≤ N by omega)
    have hw_inv : (segPermE hL hd ωe (2 * d * (N - M)) (2 * d * M) (by
        unfold numLayers
        exact le_of_eq (calc 2 * d * (N - M) + 2 * d * M = 2 * d * ((N - M) + M) := by rw [← Nat.mul_add]
          _ = 2 * d * N := by rw [Nat.sub_add_cancel hMN])))⁻¹ (seamStart hL hd ωe a (k + 1)) =
        strandPos hL hd ωe a k s_hi hshi_le_S := by
      change (segPermE hL hd ωe s_hi (2 * d * M) _).symm _ = _
      rw [Equiv.symm_apply_eq]
      have hadv := strandPos_advance hL hd ωe a k s_hi (numLayers d N) hshi_le_S le_rfl
      have hsubM : numLayers d N - s_hi = 2 * d * M := by
        unfold numLayers; dsimp only [s_hi]
        calc 2 * d * N - 2 * d * (N - M) = 2 * d * (N - (N - M)) := (Nat.mul_sub_left_distrib _ _ _).symm
          _ = 2 * d * M := by rw [Nat.sub_sub_self hMN]
      rw [← strandPos_full, ← hadv]
      have hseg_eq : ∀ (k₁ k₂ : ℕ) (hk₁ : s_hi + k₁ ≤ numLayers d N) (hk₂ : s_hi + k₂ ≤ numLayers d N),
          k₁ = k₂ → segPermE hL hd ωe s_hi k₁ hk₁ = segPermE hL hd ωe s_hi k₂ hk₂ := by
        rintro k₁ _ hk₁ hk₂ rfl; rfl
      exact congrArg (fun p : Equiv.Perm (Tor d L) => p (strandPos hL hd ωe a k s_hi hshi_le_S))
        (hseg_eq _ _ _ _ hsubM)
    have hchk3 := hL3 _ hu'_mem2 ℓ_b (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hℓb_le⟩)
    dsimp only at hchk3
    rw [hw_inv] at hchk3
    have hw_mem2 : strandPos hL hd ωe a k s_hi hshi_le_S ∈ nbhdT T₀ (2 * R_all) := by
      rw [mem_nbhdT] at hu'_mem ⊢
      obtain ⟨x, hx, hrx⟩ := hu'_mem
      have h1N : (1 : ℝ) ≤ (N_ent : ℝ) := by exact_mod_cast (show 1 ≤ N_ent by omega)
      have hh_le_β : Real.sqrt h * H ≤ R_all := by
        have hhr : Real.sqrt h ≤ Real.sqrt β := Real.sqrt_le_sqrt hhβ
        have h1 : Real.sqrt h * H ≤ Real.sqrt β * H := mul_le_mul_of_nonneg_right hhr (by linarith)
        have h2 : Real.sqrt β * H ≤ R_all := by
          dsimp only [R_all]
          calc Real.sqrt β * H = 1 * (Real.sqrt β * H) := (one_mul _).symm
            _ ≤ (N_ent : ℝ) * R_lap := mul_le_mul h1N hlap_ge (by positivity) (by positivity)
        linarith
      exact ⟨x, hx, (rhoT_tri _ _ _).trans (by linarith)⟩
    have hj5 := hL5 _ hw_mem2 ℓ_b (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hℓb_le⟩)
    have hstep := hchunk_rho (strandPos hL hd ωe a k s_hi hshi_le_S) (N - M) s.val hshi_le s.isLt hdiff_le hj5
    rw [strandPos_advance hL hd ωe a k s_hi s.val hshi_le (le_of_lt s.isLt)] at hstep
    have htri := rhoT_tri (strandPos hL hd ωe a k s.val (le_of_lt s.isLt))
      (strandPos hL hd ωe a k s_hi hshi_le_S) (seamStart hL hd ωe a (k + 1))
    have hRh_ge : Real.sqrt h * H + R₁ ≤ R_h := by
      dsimp only [R_h, R₁]
      calc Real.sqrt h * H + 8 * (d : ℝ) * H
          ≤ Real.sqrt h * H + 8 * (d : ℝ) * (Real.sqrt h * H) := by
            linarith [mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (show (0 : ℝ) ≤ H by linarith) hsqrth_ge1)
              (show (0 : ℝ) ≤ 8 * (d : ℝ) by positivity)]
        _ = (8 * (d : ℝ) + 1) * Real.sqrt h * H := by ring
    linarith


end
end TothJBE
