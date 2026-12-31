import Mathlib
import Conjectures.EdgePublic.TothGreenKernelDurationMixture
import Conjectures.EdgePublic.TothJointBridgesEndPieces.TraceCylinder
import Conjectures.EdgePublic.TothJointBridgesEndPieces.PathTraceCylinder
import Conjectures.EdgePublic.TothJointBridgesEndPieces.TwoParticleNash
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RealLoc
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RefBadHelpers
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RefBadCasesA
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RefBadCasesB

/-!
# Reference Bad-Contact Master Bound (§16.5)

Assembles `RefBadHelpers` + `RefBadCases` to prove `ref_bad_contact_bound`:
```
∑ j ∈ lapTuples A₀ N_ent,
  ∑ ωL, ∑ ωR, ∑ B,
    if MatchEnd j ωL ωR B ∧ ¬ GoodSysAt j ωL ωR B then
      edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0
≤ C_ref * β ^ (-((A₀.card : ℝ) * s) - κ)
```
with constants `(C_ref, b_ref)` depending ONLY on `(d, m)`.
-/

namespace TothJBE

open scoped Matrix Classical

noncomputable section

/-! ## Section 1: Reference Chunk Grid & Localization `RefLoc` -/

/-- Reference chunk start round `refRStart(N, r_h, r₁, k, l, c)` in `[0, k*N - 2*r_h]`. -/
def refRStart (N r_h r₁ k l c : ℕ) : ℕ :=
  min (k * N - 2 * r_h) (max r_h (l * N + min N (c * r₁)) - r_h)

/-- Reference chunk end round `refREnd(N, r_h, r₁, k, l, c)` in `[0, k*N - 2*r_h]`. -/
def refREnd (N r_h r₁ k l c : ℕ) : ℕ :=
  min (k * N - 2 * r_h) (max r_h (l * N + min N ((c + 1) * r₁)) - r_h)

lemma refRStart_le_refREnd (N r_h r₁ k l c : ℕ) :
    refRStart N r_h r₁ k l c ≤ refREnd N r_h r₁ k l c := by
  unfold refRStart refREnd
  have h1 : min N (c * r₁) ≤ min N ((c + 1) * r₁) :=
    min_le_min_left N (Nat.mul_le_mul_right r₁ (Nat.le_succ c))
  exact min_le_min_left _ (Nat.sub_le_sub_right (max_le_max_left r_h (Nat.add_le_add_left h1 _)) _)

lemma refREnd_le_midRounds (N r_h r₁ k l c : ℕ) :
    refREnd N r_h r₁ k l c ≤ k * N - 2 * r_h :=
  min_le_left _ _

lemma refREnd_sub_refRStart_le (N r_h r₁ k l c : ℕ) :
    refREnd N r_h r₁ k l c - refRStart N r_h r₁ k l c ≤ r₁ := by
  unfold refRStart refREnd
  have hdiff : min N ((c + 1) * r₁) - min N (c * r₁) ≤ r₁ := by
    have : (c + 1) * r₁ = c * r₁ + r₁ := by ring
    omega
  omega

/-- Band L chunk layer slice `[2*d*(c*r₁), min (2*d*r_h) (2*d*((c+1)*r₁)))`. -/
def chunkLSeq {d N : ℕ} (hd : 0 < d) (hN : 0 < N) (r_h r₁ c : ℕ) :
    Fin (min (2 * d * r_h) (2 * d * ((c + 1) * r₁)) - 2 * d * (c * r₁)) → Fin (numLayers d N) :=
  fun t => fwdEndSeq hd hN r_h ⟨2 * d * (c * r₁) + t.val, by
    have := t.isLt
    have h1 : 2 * d * (c * r₁) + t.val < min (2 * d * r_h) (2 * d * ((c + 1) * r₁)) := by omega
    exact lt_of_lt_of_le h1 (min_le_left _ _)⟩

/-- Band R chunk layer slice along `bwdEndSeq`, covering backward rounds `[u_lo, u_hi)`. -/
def chunkRSeq {d N : ℕ} (hd : 0 < d) (hN : 0 < N) (r_h : ℕ) (hr1 : 1 ≤ r_h) (hrN : r_h ≤ N)
    (r₁ c : ℕ) :
    Fin (2 * d * (min r_h (N - min N (c * r₁)) - (N - min N ((c + 1) * r₁)))) → Fin (numLayers d N) :=
  fun t => bwdEndSeq hd hN r_h hr1 hrN ⟨2 * d * (N - min N ((c + 1) * r₁)) + t.val, by
    have := t.isLt
    have h1 : min r_h (N - min N (c * r₁)) ≤ r_h := min_le_left _ _
    have h2 : N - min N ((c + 1) * r₁) ≤ min r_h (N - min N (c * r₁)) ∨
        min r_h (N - min N (c * r₁)) - (N - min N ((c + 1) * r₁)) = 0 := by omega
    rcases h2 with h2 | h2
    · have : 2 * d * (N - min N ((c + 1) * r₁)) + t.val < 2 * d * min r_h (N - min N (c * r₁)) := by
        have hmul : 2 * d * (min r_h (N - min N (c * r₁)) - (N - min N ((c + 1) * r₁))) =
            2 * d * min r_h (N - min N (c * r₁)) - 2 * d * (N - min N ((c + 1) * r₁)) :=
          Nat.mul_sub_left_distrib _ _ _
        omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_left _ h1)
    · have hz : 2 * d * (min r_h (N - min N (c * r₁)) - (N - min N ((c + 1) * r₁))) = 0 := by
        rw [h2, mul_zero]
      omega⟩

/-- Helper: `seqWalk` on a subslice of `seq` equals advancing `seqWalk` from the slice start. -/
lemma seqWalk_subslice {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (seq : Fin K → Fin (numLayers d N)) (x : Tor d L)
    (a len : ℕ) (hlen : a + len ≤ K) (k : ℕ) (hk : k ≤ len) :
    seqWalk hL hd ωe (fun t : Fin len => seq ⟨a + t.val, by omega⟩)
      (seqWalk hL hd ωe seq x a (by omega)) k hk =
    seqWalk hL hd ωe seq x (a + k) (by omega) := by
  induction k with
  | zero => simp [seqWalk]
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := by omega
    rw [seqWalk, ih (by omega)]
    have h2 : seqWalk hL hd ωe seq x (a + (k + 1)) (by omega) =
        layerPermE hL hd ωe (seq ⟨a + k, by omega⟩) (seqWalk hL hd ωe seq x (a + k) (by omega)) := rfl
    rw [h2]

/-- Band L localization event on `ωL`. -/
def RefLocL {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (r_h r₁ K_N : ℕ) (A₀ : Finset (Tor d L)) (R_jmp : ℝ) (ωL : EdgeCfg d L N hd) : Prop :=
  ∀ a : ↥A₀, ∀ c ∈ Finset.range K_N, ∀ hcr : c * r₁ < r_h,
    (seqJumps hL hd ωL (chunkLSeq hd hN r_h r₁ c)
      (seqWalk hL hd ωL (fwdEndSeq hd hN r_h) a.1 (2 * d * (c * r₁))
        (Nat.mul_le_mul_left _ (le_of_lt hcr))) _ le_rfl : ℝ) ≤ R_jmp

/-- Band R localization event on `ωR`. -/
def RefLocR {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (r_h : ℕ) (hr1 : 1 ≤ r_h) (hrN : r_h ≤ N) (r₁ K_N : ℕ)
    (A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L) (R_jmp : ℝ) (ωR : EdgeCfg d L N hd) : Prop :=
  ∀ a : ↥A₀, ∀ c ∈ Finset.range K_N, ∀ hcr : N - r_h < min N ((c + 1) * r₁),
    (seqJumps hL hd ωR (chunkRSeq hd hN r_h hr1 hrN r₁ c)
      (seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a.1)
        (2 * d * (N - min N ((c + 1) * r₁))) (Nat.mul_le_mul_left _ (by omega))) _ le_rfl : ℝ) ≤ R_jmp

/-- Middle-walk localization event on `B`. -/
def RefLocM {d L N : ℕ} [NeZero L] (r_h r₁ K_N : ℕ) (h2rh : 2 * r_h ≤ N)
    (A₀ : Finset (Tor d L)) (j : ↥A₀ → ℕ) (hj_pos : ∀ a : ↥A₀, 1 ≤ j a)
    (R_jmp : ℝ) (B : MidBits d L N r_h A₀ j) : Prop :=
  ∀ a : ↥A₀, ∀ l ∈ Finset.range (j a), ∀ c ∈ Finset.range K_N,
    (chunkTrueCount (2 * d * refRStart N r_h r₁ (j a) l c)
      (2 * d * refREnd N r_h r₁ (j a) l c)
      (by rw [midLen_eq_rounds (hj_pos a) h2rh]
          exact Nat.mul_le_mul_left _ (refREnd_le_midRounds N r_h r₁ (j a) l c)) (B a) : ℝ) ≤ R_jmp

set_option maxHeartbeats 1300000 in
/-- Bound on `refMassAt (MatchEnd ∧ ¬ (RefLocL ∧ RefLocR ∧ RefLocM))`. -/
theorem refMassAt_not_RefLoc_le {d m L N : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β H : ℝ} (hβ8 : 8 ≤ β) (hH1 : 1 ≤ H)
    {r_h r₁ K_N N_ent : ℕ} (hr1 : 1 ≤ r_h) (h4rh : 4 * r_h ≤ N)
    (hr₁_le : (r₁ : ℝ) * (β / (N : ℝ)) ≤ 1)
    (hKer : ∀ (s₀ : Fin (numLayers d N)), s₀.val % (2 * d) = 0 →
      ∀ (M : ℕ), 1 ≤ (M : ℝ) * (β / (N : ℝ)) → (M : ℝ) * (β / (N : ℝ)) ≤ (N_ent : ℝ) * β →
      ∀ v u : Tor d L, rwSegMat (L := L) hd β s₀ (2 * d * M) v u ≤
        2 * ((M : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2)))
    (A₀ : Finset (Tor d L)) (hAm : A₀.card ≤ m) (φ₀ : Tor d L → Tor d L)
    {j : ↥A₀ → ℕ} (hj : j ∈ lapTuples A₀ N_ent) :
    let s : ℝ := (d : ℝ) / 2
    let R_jmp : ℝ := 8 * (d : ℝ) * H
    let hj_pos : ∀ a : ↥A₀, 1 ≤ j a := fun a => ((mem_lapTuples.mp hj).1 a).1
    refMassAt β r_h A₀ j (fun ωL ωR B =>
        MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
        ¬ (RefLocL hL hd hN r_h r₁ K_N A₀ R_jmp ωL ∧
           RefLocR hL hd hN r_h hr1 (by omega) r₁ K_N A₀ φ₀ R_jmp ωR ∧
           RefLocM r_h r₁ K_N (by omega) A₀ j hj_pos R_jmp B)) ≤
      (2 * (2 : ℝ) ^ s) ^ m * (2 * (m : ℝ) + 2 * (16 / 3 : ℝ) ^ s * (m : ℝ) * (N_ent : ℝ)) *
        (K_N : ℝ) * Real.exp (-H) * ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) := by
  intro s R_jmp hj_pos
  have href_step (a₀ : ↥A₀) (l c : ℕ) : 2 * d * refREnd N r_h r₁ (j a₀) l c ≤ midLen d N r_h (j a₀) := by
    rw [midLen_eq_rounds (hj_pos a₀) (by omega)]
    exact Nat.mul_le_mul_left _ (refREnd_le_midRounds N r_h r₁ (j a₀) l c)
  have hβpos : 0 < β := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hp_le : pEdge β N ≤ β / (N : ℝ) := pEdge_le_div
  have hexp_tail : ∀ K : ℕ, K ≤ 2 * d * r₁ →
      Real.exp (-(R_jmp - (Real.exp 1 - 1) * (K : ℝ) * pEdge β N)) ≤ Real.exp (-H) := by
    intro K hK
    apply Real.exp_le_exp.mpr
    have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hK_p : (K : ℝ) * pEdge β N ≤ 2 * (d : ℝ) := by
      have hKR : (K : ℝ) ≤ 2 * (d : ℝ) * (r₁ : ℝ) := by exact_mod_cast hK
      calc (K : ℝ) * pEdge β N ≤ (2 * (d : ℝ) * (r₁ : ℝ)) * (β / (N : ℝ)) :=
            mul_le_mul hKR hp_le (pEdge_pos hβpos hN).le (by positivity)
        _ = 2 * (d : ℝ) * ((r₁ : ℝ) * (β / (N : ℝ))) := by ring
        _ ≤ 2 * (d : ℝ) * 1 := mul_le_mul_of_nonneg_left hr₁_le (by positivity)
        _ = 2 * (d : ℝ) := mul_one _
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h1 : (Real.exp 1 - 1) * ((K : ℝ) * pEdge β N) ≤ 4 * (d : ℝ) := by
      have hh := mul_le_mul (show Real.exp 1 - 1 ≤ 2 by linarith only [he3]) hK_p
        (mul_nonneg (Nat.cast_nonneg K) (pEdge_pos hβpos hN).le) (by norm_num)
      linarith only [hh]
    dsimp only [R_jmp]; nlinarith only [h1, hd1, hH1]
  -- Split into `¬ RefLocL`, `¬ RefLocR`, `¬ RefLocM`:
  have hsplit : ∀ ωL ωR B,
      (MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
       ¬ (RefLocL hL hd hN r_h r₁ K_N A₀ R_jmp ωL ∧
          RefLocR hL hd hN r_h hr1 (by omega) r₁ K_N A₀ φ₀ R_jmp ωR ∧
          RefLocM r_h r₁ K_N (by omega) A₀ j hj_pos R_jmp B)) →
      ((MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧ ¬ RefLocL hL hd hN r_h r₁ K_N A₀ R_jmp ωL) ∨
       (MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧ ¬ RefLocR hL hd hN r_h hr1 (by omega) r₁ K_N A₀ φ₀ R_jmp ωR)) ∨
      (MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧ ¬ RefLocM r_h r₁ K_N (by omega) A₀ j hj_pos R_jmp B) := by
    intro ωL ωR B ⟨hM, hnot⟩
    by_cases h1 : RefLocL hL hd hN r_h r₁ K_N A₀ R_jmp ωL
    · by_cases h2 : RefLocR hL hd hN r_h hr1 (by omega) r₁ K_N A₀ φ₀ R_jmp ωR
      · exact Or.inr ⟨hM, fun h3 => hnot ⟨h1, h2, h3⟩⟩
      · exact Or.inl (Or.inr ⟨hM, h2⟩)
    · exact Or.inl (Or.inl ⟨hM, h1⟩)
  refine (refMassAt_mono hβpos hN r_h A₀ j hsplit).trans ?_
  refine (refMassAt_union_le hβpos hN r_h A₀ j _ _).trans ?_
  have h12 := refMassAt_union_le hβpos hN r_h A₀ j
    (fun ωL ωR B => MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧ ¬ RefLocL hL hd hN r_h r₁ K_N A₀ R_jmp ωL)
    (fun ωL ωR B => MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧ ¬ RefLocR hL hd hN r_h hr1 (by omega) r₁ K_N A₀ φ₀ R_jmp ωR)
  -- Helper: bound `∑ B (MatchEnd)` uniformly by `(2*2^s)^m * W j`:
  have hB_match_le : ∀ ωL ωR : EdgeCfg d L N hd,
      (∑ B : MidBits d L N r_h A₀ j,
        if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B then midBitMass β r_h A₀ j B else 0) ≤
      (2 * (2 : ℝ) ^ s) ^ m * ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) := by
    intro ωL ωR
    have hprod_eq : (∑ B : MidBits d L N r_h A₀ j,
          if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B then midBitMass β r_h A₀ j B else 0) =
        ∏ b : ↥A₀, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j b))
          (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ b.1)) (uEnd hL hd hN r_h ωL b.1) := by
      have hrew : ∀ B : MidBits d L N r_h A₀ j,
          (if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B then midBitMass β r_h A₀ j B else 0) =
          ∏ b : ↥A₀, if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL b.1) (B b) (midLen d N r_h (j b)) le_rfl =
              vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ b.1) then singleMidMass β N (B b) else 0 := by
        intro B
        by_cases hM : MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B
        · simp only [hM, ite_true]; unfold midBitMass; exact Finset.prod_congr rfl (fun b _ => by simp [hM b])
        · simp only [hM, ite_false]; unfold MatchEnd at hM; push Not at hM
          obtain ⟨b₀, hb0⟩ := hM
          exact (Finset.prod_eq_zero (Finset.mem_univ b₀) (by simp [hb0])).symm
      simp_rw [hrew]
      rw [← Fintype.prod_sum (fun (b : ↥A₀) (bits : Fin (midLen d N r_h (j b)) → Bool) =>
        if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL b.1) bits (midLen d N r_h (j b)) le_rfl =
          vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ b.1) then singleMidMass β N bits else 0)]
      apply Finset.prod_congr rfl; intro b _
      exact sum_singleMidMass_eq_rwSegMat hL hd hN β (by omega : r_h < N) _ _ _
    rw [hprod_eq]
    exact prod_rwSegMat_subset_le hL hd hN hβ8 hr1 h4rh hKer A₀ hAm φ₀ hj ωL ωR Finset.univ
  -- Part A: `¬ RefLocL`:
  have hL_prob : edgeProb (L := L) (N := N) (hd := hd) β (fun ωL => ¬ RefLocL hL hd hN r_h r₁ K_N A₀ R_jmp ωL) ≤
      (m : ℝ) * (K_N : ℝ) * Real.exp (-H) := by
    have hinc : ∀ ωL, ¬ RefLocL hL hd hN r_h r₁ K_N A₀ R_jmp ωL →
        ∃ a ∈ (Finset.univ : Finset ↥A₀), ∃ c ∈ Finset.range K_N, ∃ hcr : c * r₁ < r_h,
          R_jmp < (seqJumps hL hd ωL (chunkLSeq hd hN r_h r₁ c)
            (seqWalk hL hd ωL (fwdEndSeq hd hN r_h) a.1 (2 * d * (c * r₁))
              (Nat.mul_le_mul_left _ (le_of_lt hcr))) _ le_rfl : ℝ) := by
      intro ωL h; unfold RefLocL at h; push Not at h
      obtain ⟨a, c, hc, hcr, hgt⟩ := h; exact ⟨a, Finset.mem_univ _, c, hc, hcr, hgt⟩
    refine (edgeProb_mono hβpos hN hinc).trans ((edgeProb_biUnion_le hβpos hN Finset.univ _).trans ?_)
    have hper_a : ∀ a : ↥A₀,
        edgeProb (L := L) (N := N) (hd := hd) β (fun ωL => ∃ c ∈ Finset.range K_N, ∃ hcr : c * r₁ < r_h,
          R_jmp < (seqJumps hL hd ωL (chunkLSeq hd hN r_h r₁ c)
            (seqWalk hL hd ωL (fwdEndSeq hd hN r_h) a.1 (2 * d * (c * r₁))
              (Nat.mul_le_mul_left _ (le_of_lt hcr))) _ le_rfl : ℝ)) ≤
        (K_N : ℝ) * Real.exp (-H) := by
      intro a
      refine (edgeProb_biUnion_le hβpos hN (Finset.range K_N) _).trans ?_
      have hper_c : ∀ c ∈ Finset.range K_N,
          edgeProb (L := L) (N := N) (hd := hd) β (fun ωL => ∃ hcr : c * r₁ < r_h,
            R_jmp < (seqJumps hL hd ωL (chunkLSeq hd hN r_h r₁ c)
              (seqWalk hL hd ωL (fwdEndSeq hd hN r_h) a.1 (2 * d * (c * r₁))
                (Nat.mul_le_mul_left _ (le_of_lt hcr))) _ le_rfl : ℝ)) ≤ Real.exp (-H) := by
        intro c _
        by_cases hcr : c * r₁ < r_h
        · refine (edgeProb_mono hβpos hN (E₂ := fun ωL =>
            R_jmp < (seqJumps hL hd ωL (chunkLSeq hd hN r_h r₁ c)
              (seqWalk hL hd ωL (fwdEndSeq hd hN r_h) a.1 (2 * d * (c * r₁))
                (Nat.mul_le_mul_left _ (le_of_lt hcr))) _ le_rfl : ℝ)) (fun _ ⟨_, h⟩ => h)).trans ?_
          let seq₁ : Fin (2 * d * (c * r₁)) → Fin (numLayers d N) := fun t =>
            fwdEndSeq hd hN r_h ⟨t.val, lt_of_lt_of_le t.isLt (Nat.mul_le_mul_left _ (le_of_lt hcr))⟩
          have hwalk_eq : ∀ ωL, seqWalk hL hd ωL (fwdEndSeq hd hN r_h) a.1 (2 * d * (c * r₁))
              (Nat.mul_le_mul_left _ (le_of_lt hcr)) = seqWalk hL hd ωL seq₁ a.1 (2 * d * (c * r₁)) le_rfl := by
            intro ωL
            have hgen : ∀ k (hk : k ≤ 2 * d * (c * r₁)),
                seqWalk hL hd ωL (fwdEndSeq hd hN r_h) a.1 k (hk.trans (Nat.mul_le_mul_left _ (le_of_lt hcr))) =
                seqWalk hL hd ωL seq₁ a.1 k hk := by
              intro k hk; induction k with
              | zero => rfl
              | succ k ih => rw [seqWalk, seqWalk, ih (by omega)]
            exact hgen _ le_rfl
          simp_rw [hwalk_eq]
          have hinj2 : Function.Injective (chunkLSeq hd hN r_h r₁ c) := by
            intro i₁ i₂ h; apply Fin.ext
            have hval := congrArg Fin.val h
            dsimp only [chunkLSeq] at hval
            rw [fwdEndSeq_val hd hN (by omega), fwdEndSeq_val hd hN (by omega)] at hval
            exact Nat.add_left_cancel hval
          have hbd := edgeProb_disj_seqJumps_gt_le hL hd hN hβpos
            (fun e => e.1.1.val < 2 * d * (c * r₁)) seq₁ (chunkLSeq hd hN r_h r₁ c) hinj2
            (fun t x => by rw [edgeSwOf_layer]; dsimp only [seq₁]; rw [fwdEndSeq_val hd hN (by omega)]; exact t.isLt)
            (fun t x => by rw [edgeSwOf_layer]; dsimp only [chunkLSeq]; rw [fwdEndSeq_val hd hN (by omega)]; exact Nat.not_lt.mpr (Nat.le_add_right ..))
            a.1 R_jmp
          refine hbd.trans (hexp_tail _ ?_)
          have : 2 * d * ((c + 1) * r₁) = 2 * d * (c * r₁) + 2 * d * r₁ := by ring
          omega
        · have h0 : edgeProb (L := L) (N := N) (hd := hd) β (fun ωL => ∃ hcr : c * r₁ < r_h,
              R_jmp < (seqJumps hL hd ωL (chunkLSeq hd hN r_h r₁ c)
                (seqWalk hL hd ωL (fwdEndSeq hd hN r_h) a.1 (2 * d * (c * r₁))
                  (Nat.mul_le_mul_left _ (le_of_lt hcr))) _ le_rfl : ℝ)) = 0 := by
            unfold edgeProb; apply Finset.sum_eq_zero; intro ωL _
            exact ite_eq_right (fun ⟨h, _⟩ => hcr h)
          rw [h0]; exact (Real.exp_pos _).le
      exact (Finset.sum_le_sum hper_c).trans (by simp)
    refine (Finset.sum_le_sum (fun a _ => hper_a a)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_right K_N hAm) (by positivity)
  -- Part B: `¬ RefLocR`:
  have hR_prob : edgeProb (L := L) (N := N) (hd := hd) β (fun ωR => ¬ RefLocR hL hd hN r_h hr1 (by omega) r₁ K_N A₀ φ₀ R_jmp ωR) ≤
      (m : ℝ) * (K_N : ℝ) * Real.exp (-H) := by
    have hinc : ∀ ωR, ¬ RefLocR hL hd hN r_h hr1 (by omega) r₁ K_N A₀ φ₀ R_jmp ωR →
        ∃ a ∈ (Finset.univ : Finset ↥A₀), ∃ c ∈ Finset.range K_N, ∃ hcr : N - r_h < min N ((c + 1) * r₁),
          R_jmp < (seqJumps hL hd ωR (chunkRSeq hd hN r_h hr1 (by omega) r₁ c)
            (seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (φ₀ a.1)
              (2 * d * (N - min N ((c + 1) * r₁))) (Nat.mul_le_mul_left _ (by omega))) _ le_rfl : ℝ) := by
      intro ωR h; unfold RefLocR at h; push Not at h
      obtain ⟨a, c, hc, hcr, hgt⟩ := h; exact ⟨a, Finset.mem_univ _, c, hc, hcr, hgt⟩
    refine (edgeProb_mono hβpos hN hinc).trans ((edgeProb_biUnion_le hβpos hN Finset.univ _).trans ?_)
    have hper_a : ∀ a : ↥A₀,
        edgeProb (L := L) (N := N) (hd := hd) β (fun ωR => ∃ c ∈ Finset.range K_N, ∃ hcr : N - r_h < min N ((c + 1) * r₁),
          R_jmp < (seqJumps hL hd ωR (chunkRSeq hd hN r_h hr1 (by omega) r₁ c)
            (seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (φ₀ a.1)
              (2 * d * (N - min N ((c + 1) * r₁))) (Nat.mul_le_mul_left _ (by omega))) _ le_rfl : ℝ)) ≤
        (K_N : ℝ) * Real.exp (-H) := by
      intro a
      refine (edgeProb_biUnion_le hβpos hN (Finset.range K_N) _).trans ?_
      have hper_c : ∀ c ∈ Finset.range K_N,
          edgeProb (L := L) (N := N) (hd := hd) β (fun ωR => ∃ hcr : N - r_h < min N ((c + 1) * r₁),
            R_jmp < (seqJumps hL hd ωR (chunkRSeq hd hN r_h hr1 (by omega) r₁ c)
              (seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (φ₀ a.1)
                (2 * d * (N - min N ((c + 1) * r₁))) (Nat.mul_le_mul_left _ (by omega))) _ le_rfl : ℝ)) ≤ Real.exp (-H) := by
        intro c _
        by_cases hcr : N - r_h < min N ((c + 1) * r₁)
        · refine (edgeProb_mono hβpos hN (E₂ := fun ωR =>
            R_jmp < (seqJumps hL hd ωR (chunkRSeq hd hN r_h hr1 (by omega) r₁ c)
              (seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (φ₀ a.1)
                (2 * d * (N - min N ((c + 1) * r₁))) (Nat.mul_le_mul_left _ (by omega))) _ le_rfl : ℝ)) (fun _ ⟨_, h⟩ => h)).trans ?_
          set u_lo := N - min N ((c + 1) * r₁)
          let seq₁ : Fin (2 * d * u_lo) → Fin (numLayers d N) := fun t =>
            bwdEndSeq hd hN r_h hr1 (by omega) ⟨t.val, lt_of_lt_of_le t.isLt (Nat.mul_le_mul_left _ (by omega))⟩
          have hwalk_eq : ∀ ωR, seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (φ₀ a.1)
              (2 * d * u_lo) (Nat.mul_le_mul_left _ (by omega)) = seqWalk hL hd ωR seq₁ (φ₀ a.1) (2 * d * u_lo) le_rfl := by
            intro ωR
            have hgen : ∀ k (hk : k ≤ 2 * d * u_lo),
                seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (φ₀ a.1) k (hk.trans (Nat.mul_le_mul_left _ (by omega))) =
                seqWalk hL hd ωR seq₁ (φ₀ a.1) k hk := by
              intro k hk; induction k with
              | zero => rfl
              | succ k ih => rw [seqWalk, seqWalk, ih (by omega)]
            exact hgen _ le_rfl
          have hinj2 : Function.Injective (chunkRSeq hd hN r_h hr1 (by omega) r₁ c) := by
            intro i₁ i₂ h; apply Fin.ext
            have hval := congrArg Fin.val h
            dsimp only [chunkRSeq] at hval
            rw [bwdEndSeq_val hd hN hr1 (by omega), bwdEndSeq_val hd hN hr1 (by omega)] at hval
            change 2*d*N - 1 - (2*d*u_lo+i₁.val) = 2*d*N - 1 - (2*d*u_lo+i₂.val) at hval
            have h1 : i₁.val < 2 * d * (min r_h (N - min N (c * r₁)) - u_lo) := i₁.isLt
            have h2 : i₂.val < 2 * d * (min r_h (N - min N (c * r₁)) - u_lo) := i₂.isLt
            have hu1 : 2 * d * u_lo + i₁.val < 2 * d * N := by
              have : min r_h (N - min N (c * r₁)) ≤ r_h := min_le_left _ _
              have : 2 * d * (min r_h (N - min N (c * r₁)) - u_lo) ≤ 2 * d * r_h - 2 * d * u_lo := by
                rw [Nat.mul_sub_left_distrib]; exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ this) _
              have := Nat.mul_le_mul_left (2*d) (show r_h ≤ N by omega)
              omega
            have hu2 : 2 * d * u_lo + i₂.val < 2 * d * N := by
              have : min r_h (N - min N (c * r₁)) ≤ r_h := min_le_left _ _
              have : 2 * d * (min r_h (N - min N (c * r₁)) - u_lo) ≤ 2 * d * r_h - 2 * d * u_lo := by
                rw [Nat.mul_sub_left_distrib]; exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ this) _
              have := Nat.mul_le_mul_left (2*d) (show r_h ≤ N by omega)
              omega
            omega
          have hbd := edgeProb_disj_seqJumps_gt_le hL hd hN hβpos
            (fun e => 2 * d * N - 2 * d * u_lo ≤ e.1.1.val) seq₁ (chunkRSeq hd hN r_h hr1 (by omega) r₁ c) hinj2
            (fun t x => by
              rw [edgeSwOf_layer]; dsimp only [seq₁]; rw [bwdEndSeq_val hd hN hr1 (by omega)]
              change 2*d*N - 2*d*u_lo ≤ 2*d*N - 1 - t.val
              have := t.isLt; omega)
            (fun t x => by
              rw [edgeSwOf_layer]; dsimp only [chunkRSeq]; rw [bwdEndSeq_val hd hN hr1 (by omega)]
              change ¬ 2*d*N - 2*d*u_lo ≤ 2*d*N - 1 - (2*d*u_lo+t.val)
              have : 2 * d * u_lo < 2 * d * N := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
              omega)
            (φ₀ a.1) R_jmp
          refine le_trans ?_ (hbd.trans (hexp_tail _ ?_))
          · apply edgeProb_mono hβpos hN
            intro ωR h
            rw [← hwalk_eq ωR]
            exact h
          have hdiff : min r_h (N - min N (c * r₁)) - u_lo ≤ r₁ := by
            have : (c + 1) * r₁ = c * r₁ + r₁ := by ring
            dsimp only [u_lo]; omega
          exact Nat.mul_le_mul_left (2 * d) hdiff
        · have h0 : edgeProb (L := L) (N := N) (hd := hd) β (fun ωR => ∃ hcr : N - r_h < min N ((c + 1) * r₁),
              R_jmp < (seqJumps hL hd ωR (chunkRSeq hd hN r_h hr1 (by omega) r₁ c)
                (seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (φ₀ a.1)
                  (2 * d * (N - min N ((c + 1) * r₁))) (Nat.mul_le_mul_left _ (by omega))) _ le_rfl : ℝ)) = 0 := by
            unfold edgeProb; apply Finset.sum_eq_zero; intro ωR _
            exact ite_eq_right (fun ⟨h, _⟩ => hcr h)
          rw [h0]; exact (Real.exp_pos _).le
      exact (Finset.sum_le_sum hper_c).trans (by simp)
    refine (Finset.sum_le_sum (fun a _ => hper_a a)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_right K_N hAm) (by positivity)
  have hMassL : refMassAt β r_h A₀ j (fun ωL ωR B =>
        MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧ ¬ RefLocL hL hd hN r_h r₁ K_N A₀ R_jmp ωL) ≤
      (2 * (2 : ℝ) ^ s) ^ m * (m : ℝ) * (K_N : ℝ) * Real.exp (-H) * ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) := by
    unfold refMassAt
    have hinner : ∀ ωL ωR : EdgeCfg d L N hd,
        (∑ B : MidBits d L N r_h A₀ j,
          if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧ ¬ RefLocL hL hd hN r_h r₁ K_N A₀ R_jmp ωL then
            edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) ≤
        (if ¬ RefLocL hL hd hN r_h r₁ K_N A₀ R_jmp ωL then edgeMass β ωL else 0) * edgeMass β ωR *
          ((2 * (2 : ℝ) ^ s) ^ m * ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s)) := by
      intro ωL ωR
      by_cases hnot : ¬ RefLocL hL hd hN r_h r₁ K_N A₀ R_jmp ωL
      · simp only [hnot, not_false_eq_true, and_true, ite_true]
        have hpull : (∑ B : MidBits d L N r_h A₀ j,
              if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B then
                edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) =
            edgeMass β ωL * edgeMass β ωR * ∑ B : MidBits d L N r_h A₀ j,
              if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B then midBitMass β r_h A₀ j B else 0 := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro B _; split_ifs <;> ring
        rw [hpull]
        exact mul_le_mul_of_nonneg_left (hB_match_le ωL ωR) (mul_nonneg (edgeMass_nonneg hβpos hN _) (edgeMass_nonneg hβpos hN _))
      · simp [hnot]
    refine (Finset.sum_le_sum (fun ωL _ => Finset.sum_le_sum (fun ωR _ =>
      le_trans (le_of_eq (Finset.sum_congr rfl (fun B _ => ?_))) (hinner ωL ωR)))).trans ?_
    · exact (ite_eq_ite _ _ _).mpr trivial
    simp only [← Finset.sum_mul, ← Finset.mul_sum, sum_edgeMass_eq_one (d := d) (L := L) (N := N) (hd := hd) β, mul_one]
    have h1 : edgeProb (L := L) (N := N) (hd := hd) β (fun ωL => ¬ RefLocL hL hd hN r_h r₁ K_N A₀ R_jmp ωL) =
        ∑ ωL : EdgeCfg d L N hd, if ¬ RefLocL hL hd hN r_h r₁ K_N A₀ R_jmp ωL then edgeMass β ωL else 0 := by
      unfold edgeProb; apply Finset.sum_congr rfl; intro ω _
      exact (ite_eq_ite _ _ _).mpr trivial
    rw [← h1]
    have hW_nn : 0 ≤ (2 * (2 : ℝ) ^ s) ^ m * ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) :=
      mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _))
    exact (mul_le_mul_of_nonneg_right hL_prob hW_nn).trans_eq (by ring)
  have hMassR : refMassAt β r_h A₀ j (fun ωL ωR B =>
        MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧ ¬ RefLocR hL hd hN r_h hr1 (by omega) r₁ K_N A₀ φ₀ R_jmp ωR) ≤
      (2 * (2 : ℝ) ^ s) ^ m * (m : ℝ) * (K_N : ℝ) * Real.exp (-H) * ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) := by
    unfold refMassAt
    have hinner : ∀ ωL ωR : EdgeCfg d L N hd,
        (∑ B : MidBits d L N r_h A₀ j,
          if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧ ¬ RefLocR hL hd hN r_h hr1 (by omega) r₁ K_N A₀ φ₀ R_jmp ωR then
            edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) ≤
        edgeMass β ωL * (if ¬ RefLocR hL hd hN r_h hr1 (by omega) r₁ K_N A₀ φ₀ R_jmp ωR then edgeMass β ωR else 0) *
          ((2 * (2 : ℝ) ^ s) ^ m * ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s)) := by
      intro ωL ωR
      by_cases hnot : ¬ RefLocR hL hd hN r_h hr1 (by omega) r₁ K_N A₀ φ₀ R_jmp ωR
      · simp only [hnot, not_false_eq_true, and_true, ite_true]
        have hpull : (∑ B : MidBits d L N r_h A₀ j,
              if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B then
                edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) =
            edgeMass β ωL * edgeMass β ωR * ∑ B : MidBits d L N r_h A₀ j,
              if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B then midBitMass β r_h A₀ j B else 0 := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro B _; split_ifs <;> ring
        rw [hpull]
        exact mul_le_mul_of_nonneg_left (hB_match_le ωL ωR) (mul_nonneg (edgeMass_nonneg hβpos hN _) (edgeMass_nonneg hβpos hN _))
      · simp [hnot]
    refine (Finset.sum_le_sum (fun ωL _ => Finset.sum_le_sum (fun ωR _ =>
      le_trans (le_of_eq (Finset.sum_congr rfl (fun B _ => ?_))) (hinner ωL ωR)))).trans ?_
    · exact (ite_eq_ite _ _ _).mpr trivial
    simp only [← Finset.sum_mul, ← Finset.mul_sum, sum_edgeMass_eq_one (d := d) (L := L) (N := N) (hd := hd) β, one_mul]
    have h1 : edgeProb (L := L) (N := N) (hd := hd) β (fun ωR => ¬ RefLocR hL hd hN r_h hr1 (by omega) r₁ K_N A₀ φ₀ R_jmp ωR) =
        ∑ ωR : EdgeCfg d L N hd, if ¬ RefLocR hL hd hN r_h hr1 (by omega) r₁ K_N A₀ φ₀ R_jmp ωR then edgeMass β ωR else 0 := by
      unfold edgeProb; apply Finset.sum_congr rfl; intro ω _
      exact (ite_eq_ite _ _ _).mpr trivial
    rw [← h1]
    have hW_nn : 0 ≤ (2 * (2 : ℝ) ^ s) ^ m * ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) :=
      mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _))
    exact (mul_le_mul_of_nonneg_right hR_prob hW_nn).trans_eq (by ring)
  -- Part C: `¬ RefLocM`:
  have hMassM : refMassAt β r_h A₀ j (fun ωL ωR B =>
        MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧ ¬ RefLocM r_h r₁ K_N (by omega) A₀ j hj_pos R_jmp B) ≤
      (2 * (2 : ℝ) ^ s) ^ m * (2 * (16 / 3 : ℝ) ^ s * (m : ℝ) * (N_ent : ℝ)) *
        (K_N : ℝ) * Real.exp (-H) * ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) := by
    have hinc : ∀ ωL ωR B,
        (MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧ ¬ RefLocM r_h r₁ K_N (by omega) A₀ j hj_pos R_jmp B) →
        ∃ a₀ ∈ (Finset.univ : Finset ↥A₀), ∃ l ∈ Finset.range (j a₀), ∃ c ∈ Finset.range K_N,
          MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
          R_jmp < (chunkTrueCount (2 * d * refRStart N r_h r₁ (j a₀) l c)
            (2 * d * refREnd N r_h r₁ (j a₀) l c) (href_step a₀ l c) (B a₀) : ℝ) := by
      intro ωL ωR B ⟨hM, hnot⟩
      unfold RefLocM at hnot; push Not at hnot
      obtain ⟨a₀, l, hl, c, hc, hgt⟩ := hnot
      exact ⟨a₀, Finset.mem_univ _, l, hl, c, hc, hM, hgt⟩
    refine (refMassAt_mono hβpos hN r_h A₀ j hinc).trans ((refMassAt_biUnion_le hβpos hN Finset.univ r_h A₀ j _).trans ?_)
    have hper_a : ∀ a₀ : ↥A₀,
        refMassAt β r_h A₀ j (fun ωL ωR B =>
          ∃ l ∈ Finset.range (j a₀), ∃ c ∈ Finset.range K_N,
            MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
            R_jmp < (chunkTrueCount (2 * d * refRStart N r_h r₁ (j a₀) l c)
              (2 * d * refREnd N r_h r₁ (j a₀) l c) (href_step a₀ l c) (B a₀) : ℝ)) ≤
        (2 * (2 : ℝ) ^ s) ^ m * (2 * (16 / 3 : ℝ) ^ s * (N_ent : ℝ)) * (K_N : ℝ) * Real.exp (-H) *
          ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) := by
      intro a₀
      have hja1 : 1 ≤ j a₀ := hj_pos a₀
      have hjaN : j a₀ ≤ N_ent := ((mem_lapTuples.mp hj).1 a₀).2
      refine (refMassAt_biUnion_le hβpos hN (Finset.range (j a₀)) r_h A₀ j _).trans ?_
      have hper_l : ∀ l ∈ Finset.range (j a₀),
          refMassAt β r_h A₀ j (fun ωL ωR B => ∃ c ∈ Finset.range K_N,
            MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
            R_jmp < (chunkTrueCount (2 * d * refRStart N r_h r₁ (j a₀) l c)
              (2 * d * refREnd N r_h r₁ (j a₀) l c) (href_step a₀ l c) (B a₀) : ℝ)) ≤
          (2 * (2 : ℝ) ^ s) ^ m * (2 * (16 / 3 : ℝ) ^ s) * (K_N : ℝ) * Real.exp (-H) *
            ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) := by
        intro l _
        refine (refMassAt_biUnion_le hβpos hN (Finset.range K_N) r_h A₀ j _).trans ?_
        have hper_c : ∀ c ∈ Finset.range K_N,
            refMassAt β r_h A₀ j (fun ωL ωR B =>
              MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
              R_jmp < (chunkTrueCount (2 * d * refRStart N r_h r₁ (j a₀) l c)
                (2 * d * refREnd N r_h r₁ (j a₀) l c) (href_step a₀ l c) (B a₀) : ℝ)) ≤
            (2 * (2 : ℝ) ^ s) ^ m * (2 * (16 / 3 : ℝ) ^ s) * Real.exp (-H) *
              ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) := by
          intro c _
          set rS := refRStart N r_h r₁ (j a₀) l c
          set rE := refREnd N r_h r₁ (j a₀) l c
          have hrSE : rS ≤ rE := refRStart_le_refREnd N r_h r₁ (j a₀) l c
          have hrE_le : rE ≤ j a₀ * N - 2 * r_h := refREnd_le_midRounds N r_h r₁ (j a₀) l c
          have hrDiff : rE - rS ≤ r₁ := refREnd_sub_refRStart_le N r_h r₁ (j a₀) l c
          -- Either initial segment `rS` or suffix `(j a₀ * N - 2*r_h - rE)` has duration `≥ (3/16) * j a₀ * β ≥ 1`:
          set rSuf := j a₀ * N - 2 * r_h - rE
          have hsum_dur : (3 / 8 : ℝ) * ((j a₀ : ℝ) * β) ≤ ((rS : ℝ) + (rSuf : ℝ)) * (β / (N : ℝ)) := by
            have h1 : rS + (rE - rS) + rSuf = j a₀ * N - 2 * r_h := by dsimp only [rSuf]; omega
            have h2 : (rS : ℝ) + (rSuf : ℝ) = ((j a₀ * N - 2 * r_h : ℕ) : ℝ) - ((rE - rS : ℕ) : ℝ) := by
              have : ((rS + (rE - rS) + rSuf : ℕ) : ℝ) = ((j a₀ * N - 2 * r_h : ℕ) : ℝ) := by exact_mod_cast h1
              push_cast at this; linarith
            have h3 : ((j a₀ * N - 2 * r_h : ℕ) : ℝ) = (j a₀ : ℝ) * (N : ℝ) - 2 * (r_h : ℝ) := by
              rw [Nat.cast_sub (by nlinarith : 2 * r_h ≤ j a₀ * N), Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
            have h4 : ((rE - rS : ℕ) : ℝ) * (β / (N : ℝ)) ≤ 1 :=
              (mul_le_mul_of_nonneg_right (by exact_mod_cast hrDiff) (by positivity)).trans hr₁_le
            have h5 : (4 * r_h : ℝ) ≤ (N : ℝ) := by exact_mod_cast h4rh
            have h6 : (1 : ℝ) ≤ (j a₀ : ℝ) := by exact_mod_cast hja1
            rw [h2, sub_mul, h3]
            have hmain : (j a₀ : ℝ) * β / 2 ≤ ((j a₀ : ℝ) * (N : ℝ) - 2 * (r_h : ℝ)) * (β / (N : ℝ)) := by
              calc (j a₀ : ℝ) * β / 2 = ((j a₀ : ℝ) * (N : ℝ) / 2) * (β / (N : ℝ)) := by field_simp [hNpos.ne']
                _ ≤ ((j a₀ : ℝ) * (N : ℝ) - 2 * (r_h : ℝ)) * (β / (N : ℝ)) :=
                  mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
            nlinarith
          have hmax_dur : (3 / 16 : ℝ) * ((j a₀ : ℝ) * β) ≤ (rS : ℝ) * (β / (N : ℝ)) ∨
              (3 / 16 : ℝ) * ((j a₀ : ℝ) * β) ≤ (rSuf : ℝ) * (β / (N : ℝ)) := by
            rw [add_mul] at hsum_dur
            rcases le_total ((rS : ℝ) * (β / (N : ℝ))) ((rSuf : ℝ) * (β / (N : ℝ))) with h | h <;>
              [right; left] <;> linarith
          have hjaβ_pos : 0 < (j a₀ : ℝ) * β := by have : (1 : ℝ) ≤ (j a₀ : ℝ) := (by exact_mod_cast hja1); positivity
          have h16pow : ((3 / 16 : ℝ) * ((j a₀ : ℝ) * β)) ^ (-s) = (16 / 3 : ℝ) ^ s * ((j a₀ : ℝ) * β) ^ (-s) := by
            rw [Real.mul_rpow (by norm_num) hjaβ_pos.le]
            have : (3 / 16 : ℝ) ^ (-s) = (16 / 3 : ℝ) ^ s := by
              rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]; norm_num
            rw [this]
          have hneg_s : -s ≤ 0 := by dsimp only [s]; linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity]
          have hKer_disj : ∀ u v : Tor d L,
              (∀ w : Tor d L, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * rS) w u ≤
                2 * (16 / 3 : ℝ) ^ s * ((j a₀ : ℝ) * β) ^ (-s)) ∨
              (∀ w : Tor d L, rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * rE))
                (midLen d N r_h (j a₀) - 2 * d * rE) v w ≤
                2 * (16 / 3 : ℝ) ^ s * ((j a₀ : ℝ) * β) ^ (-s)) := by
            intro u v
            rcases hmax_dur with hPre | hSuf
            · left; intro w
              have hs0 : (midLayer hd hN r_h 0).val % (2 * d) = 0 := by
                dsimp only [midLayer]; rw [Nat.add_zero, Nat.mod_eq_of_lt (show 2 * d * r_h < numLayers d N from Nat.mul_lt_mul_of_pos_left (show r_h < N by omega) (by positivity))]
                exact Nat.mul_mod_right _ _
              have ht1 : 1 ≤ (rS : ℝ) * (β / (N : ℝ)) := by
                have : (1 : ℝ) ≤ (j a₀ : ℝ) := (by exact_mod_cast hja1); nlinarith
              have htm : (rS : ℝ) * (β / (N : ℝ)) ≤ (N_ent : ℝ) * β := by
                have : rS ≤ N_ent * N := le_trans (hrSE.trans hrE_le) (le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_right N hjaN))
                have hR : (rS : ℝ) ≤ (N_ent : ℝ) * (N : ℝ) := by exact_mod_cast this
                calc _ ≤ ((N_ent : ℝ) * (N : ℝ)) * (β / (N : ℝ)) := mul_le_mul_of_nonneg_right hR (by positivity)
                  _ = (N_ent : ℝ) * β := by field_simp [hNpos.ne']
              refine (hKer _ hs0 rS ht1 htm w u).trans ?_
              have hp := Real.rpow_le_rpow_of_nonpos (by positivity) hPre hneg_s
              rw [h16pow] at hp
              exact (mul_le_mul_of_nonneg_left hp (by norm_num)).trans_eq (by ring)
            · right; intro w
              have hsE : (midLayer hd hN r_h (2 * d * rE)).val % (2 * d) = 0 := by
                dsimp only [midLayer]
                have : 2 * d * r_h + 2 * d * rE = 2 * d * (r_h + rE) := by ring
                rw [this]; unfold numLayers
                rw [Nat.mod_mod_of_dvd _ (dvd_mul_right (2 * d) N), Nat.mul_mod_right]
              have hlen : midLen d N r_h (j a₀) - 2 * d * rE = 2 * d * rSuf := by
                rw [midLen_eq_rounds hja1 (by omega), ← Nat.mul_sub_left_distrib]
              rw [hlen]
              have ht1 : 1 ≤ (rSuf : ℝ) * (β / (N : ℝ)) := by
                have : (1 : ℝ) ≤ (j a₀ : ℝ) := (by exact_mod_cast hja1); nlinarith
              have htm : (rSuf : ℝ) * (β / (N : ℝ)) ≤ (N_ent : ℝ) * β := by
                have : rSuf ≤ N_ent * N := le_trans (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_right N hjaN))
                have hR : (rSuf : ℝ) ≤ (N_ent : ℝ) * (N : ℝ) := by exact_mod_cast this
                calc _ ≤ ((N_ent : ℝ) * (N : ℝ)) * (β / (N : ℝ)) := mul_le_mul_of_nonneg_right hR (by positivity)
                  _ = (N_ent : ℝ) * β := by field_simp [hNpos.ne']
              refine (hKer _ hsE rSuf ht1 htm v w).trans ?_
              have hp := Real.rpow_le_rpow_of_nonpos (by positivity) hSuf hneg_s
              rw [h16pow] at hp
              exact (mul_le_mul_of_nonneg_left hp (by norm_num)).trans_eq (by ring)
          have hinner : ∀ ωL ωR : EdgeCfg d L N hd,
              (∑ B : MidBits d L N r_h A₀ j,
                if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
                   R_jmp < (chunkTrueCount (2 * d * rS) (2 * d * rE) (href_step a₀ l c) (B a₀) : ℝ) then
                  midBitMass β r_h A₀ j B else 0) ≤
              (2 * (2 : ℝ) ^ s) ^ m * (2 * (16 / 3 : ℝ) ^ s) * Real.exp (-H) *
                ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) := by
            intro ωL ωR
            let g : (Fin (midLen d N r_h (j a₀)) → Bool) → ℝ := fun b₀ =>
              if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) b₀ (midLen d N r_h (j a₀)) le_rfl =
                   vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₀.1) ∧
                 R_jmp < (chunkTrueCount (2 * d * rS) (2 * d * rE) (href_step a₀ l c) b₀ : ℝ) then 1 else 0
            have hrew : (∑ B : MidBits d L N r_h A₀ j,
                  if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
                     R_jmp < (chunkTrueCount (2 * d * rS) (2 * d * rE) (href_step a₀ l c) (B a₀) : ℝ) then
                    midBitMass β r_h A₀ j B else 0) =
                ∑ B : MidBits d L N r_h A₀ j,
                  if ∀ b : ↥A₀, b ≠ a₀ →
                      midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL b.1) (B b) (midLen d N r_h (j b)) le_rfl =
                        vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ b.1) then
                    midBitMass β r_h A₀ j B * g (B a₀) else 0 := by
              apply Finset.sum_congr rfl; intro B _
              by_cases hrest : ∀ b : ↥A₀, b ≠ a₀ →
                  midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL b.1) (B b) (midLen d N r_h (j b)) le_rfl =
                    vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ b.1)
              · rw [ite_eq_left hrest]; dsimp only [g]
                by_cases hc : midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (midLen d N r_h (j a₀)) le_rfl =
                      vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₀.1) ∧
                    R_jmp < (chunkTrueCount (2 * d * rS) (2 * d * rE) (href_step a₀ l c) (B a₀) : ℝ)
                · have hM : MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B := fun b => by
                    by_cases hba : b = a₀
                    · subst hba; exact hc.1
                    · exact hrest b hba
                  rw [ite_eq_left ⟨hM, hc.2⟩, ite_eq_left hc, mul_one]
                · have hnot : ¬ (MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
                      R_jmp < (chunkTrueCount (2 * d * rS) (2 * d * rE) (href_step a₀ l c) (B a₀) : ℝ)) :=
                    fun ⟨hM, hgt⟩ => hc ⟨hM a₀, hgt⟩
                  rw [ite_eq_right hnot, ite_eq_right hc, mul_zero]
              · rw [ite_eq_right hrest, ite_eq_right]
                exact fun h => hrest (fun b _ => h.1 b)
            rw [hrew, sum_midBits_erase_one hL hd hN β hr1 (by omega) A₀ φ₀ j ωL ωR a₀ g]
            have hg_le : (∑ b₀ : Fin (midLen d N r_h (j a₀)) → Bool, singleMidMass β N b₀ * g b₀) ≤
                2 * (16 / 3 : ℝ) ^ s * ((j a₀ : ℝ) * β) ^ (-s) * Real.exp (-H) := by
              have hch := sum_singleMidMass_bad_chunk_le (M := midLen d N r_h (j a₀)) hL hd hN hβpos r_h
                (uEnd hL hd hN r_h ωL a₀.1) (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₀.1))
                (Nat.mul_le_mul_left _ hrSE)
                (by rw [midLen_eq_rounds hja1 (by omega)]; exact Nat.mul_le_mul_left _ hrE_le)
                (by positivity) (hKer_disj _ _) (R := R_jmp)
              have hrewg : (∑ b₀ : Fin (midLen d N r_h (j a₀)) → Bool, singleMidMass β N b₀ * g b₀) =
                  ∑ b₀ : Fin (midLen d N r_h (j a₀)) → Bool,
                    if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) b₀ (midLen d N r_h (j a₀)) le_rfl =
                         vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₀.1) ∧
                       R_jmp < (chunkTrueCount (2 * d * rS) (2 * d * rE) (href_step a₀ l c) b₀ : ℝ) then
                      singleMidMass β N b₀ else 0 := by
                apply Finset.sum_congr rfl; intro b₀ _; dsimp only [g]; split_ifs <;> ring
              rw [hrewg]
              refine hch.trans (mul_le_mul_of_nonneg_left (hexp_tail _ ?_) (by positivity))
              rw [← Nat.mul_sub_left_distrib]; exact Nat.mul_le_mul_left (2 * d) hrDiff
            have hprod_le := prod_rwSegMat_subset_le hL hd hN hβ8 hr1 h4rh hKer A₀ hAm φ₀ hj ωL ωR (Finset.univ.erase a₀)
            have hg_nn : 0 ≤ ∑ b₀ : Fin (midLen d N r_h (j a₀)) → Bool, singleMidMass β N b₀ * g b₀ :=
              Finset.sum_nonneg (fun b₀ _ => mul_nonneg (singleMidMass_nonneg hβpos hN b₀) (by dsimp only [g]; split_ifs <;> norm_num))
            calc _ ≤ ((2 * (2 : ℝ) ^ s) ^ m * ∏ b ∈ Finset.univ.erase a₀, ((j b : ℝ) * β) ^ (-s)) *
                      (2 * (16 / 3 : ℝ) ^ s * ((j a₀ : ℝ) * β) ^ (-s) * Real.exp (-H)) :=
                    mul_le_mul hprod_le hg_le hg_nn (by positivity)
              _ = (2 * (2 : ℝ) ^ s) ^ m * (2 * (16 / 3 : ℝ) ^ s) * Real.exp (-H) *
                    (((j a₀ : ℝ) * β) ^ (-s) * ∏ b ∈ Finset.univ.erase a₀, ((j b : ℝ) * β) ^ (-s)) := by ring
              _ = _ := by rw [Finset.mul_prod_erase Finset.univ (fun b : ↥A₀ => ((j b : ℝ) * β) ^ (-s)) (Finset.mem_univ a₀)]
          unfold refMassAt
          have hpull : ∀ ωL ωR : EdgeCfg d L N hd,
              (∑ B : MidBits d L N r_h A₀ j,
                if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
                   R_jmp < (chunkTrueCount (2 * d * rS) (2 * d * rE) (href_step a₀ l c) (B a₀) : ℝ) then
                  edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) =
              edgeMass β ωL * edgeMass β ωR *
                ∑ B : MidBits d L N r_h A₀ j,
                  if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
                     R_jmp < (chunkTrueCount (2 * d * rS) (2 * d * rE) (href_step a₀ l c) (B a₀) : ℝ) then
                    midBitMass β r_h A₀ j B else 0 := by
            intro ωL ωR; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro B _; split_ifs <;> ring
          refine (Finset.sum_congr rfl (fun ωL _ => Finset.sum_congr rfl (fun ωR _ =>
            Eq.trans ?_ (hpull ωL ωR)))).le.trans ?_
          · apply Finset.sum_congr rfl; intro B _
            exact (ite_eq_ite _ _ _).mpr trivial
          calc _ ≤ ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, edgeMass β ωL * edgeMass β ωR *
                  ((2 * (2 : ℝ) ^ s) ^ m * (2 * (16 / 3 : ℝ) ^ s) * Real.exp (-H) *
                    ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s)) :=
                Finset.sum_le_sum (fun ωL _ => Finset.sum_le_sum (fun ωR _ =>
                  mul_le_mul_of_nonneg_left (hinner ωL ωR) (mul_nonneg (edgeMass_nonneg hβpos hN ωL) (edgeMass_nonneg hβpos hN ωR))))
            _ = _ := by simp only [← Finset.sum_mul, ← Finset.mul_sum, sum_edgeMass_eq_one (d := d) (L := L) (N := N) (hd := hd) β, mul_one, one_mul]
        refine (Finset.sum_le_sum hper_c).trans ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; apply le_of_eq; ring
      refine (Finset.sum_le_sum hper_l).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hjaNR : (j a₀ : ℝ) ≤ (N_ent : ℝ) := by exact_mod_cast hjaN
      have hW_nn : 0 ≤ ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) :=
        Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _)
      exact (mul_le_mul_of_nonneg_right hjaNR (by positivity)).trans_eq (by ring)
    refine (Finset.sum_le_sum (fun a₀ _ => hper_a a₀)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hW_nn : 0 ≤ ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) :=
      Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _)
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hAm : (A₀.card : ℝ) ≤ (m : ℝ)) (by positivity)).trans_eq (by ring)
  linarith only [h12, hMassL, hMassR, hMassM]

/-! ## Section 2: Geometric Reduction `MatchEnd ∧ ¬ GoodSysAt ∧ RefLoc → Proximity Cases` -/

set_option maxHeartbeats 1450000 in
/-- Under `RefLoc`, any switch collision (`¬ SwDisj`) forces check-round proximity `rhoT ≤ 2 * R_jmp + 1`
in one of the 4 cases: Band L hit, Band R hit, same-track middle collision, or diff-track middle collision. -/
lemma not_SwDisj_of_RefLoc {d L N : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {r_h r₁ K_N : ℕ} (hr1 : 1 ≤ r_h) (h4rh : 4 * r_h ≤ N)
    (hr₁_pos : 1 ≤ r₁) (hN_cov : N ≤ K_N * r₁)
    (A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L)
    (j : ↥A₀ → ℕ) (hj_pos : ∀ a : ↥A₀, 1 ≤ j a)
    {R_jmp : ℝ} (ωL ωR : EdgeCfg d L N hd) (B : MidBits d L N r_h A₀ j)
    (hLocL : RefLocL hL hd hN r_h r₁ K_N A₀ R_jmp ωL)
    (hLocR : RefLocR hL hd hN r_h hr1 (by omega) r₁ K_N A₀ φ₀ R_jmp ωR)
    (hLocM : RefLocM r_h r₁ K_N (by omega) A₀ j hj_pos R_jmp B)
    (hnot : ¬ SwDisj hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B) :
    (∃ a ∈ (Finset.univ : Finset ↥A₀), ∃ b ∈ (Finset.univ : Finset ↥A₀),
      ∃ l, ∃ hl_mem : l ∈ Finset.Ico 1 (j a), ∃ c ∈ Finset.range K_N, ∃ hcr : c * r₁ < r_h,
        rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) (2 * d * (l * N + c * r₁ - r_h))
          (by rw [midLen_eq_rounds (hj_pos a) (by omega)]
              have := Finset.mem_Ico.mp hl_mem
              have h1 : l * N + N ≤ j a * N := by calc l * N + N = (l + 1) * N := by ring
                _ ≤ j a * N := Nat.mul_le_mul_right _ (by omega)
              exact Nat.mul_le_mul_left _ (by omega)))
          (seqWalk hL hd ωL (fwdEndSeq hd hN r_h) b.1 (2 * d * (c * r₁))
            (Nat.mul_le_mul_left _ (le_of_lt hcr))) ≤ 2 * R_jmp + 1) ∨
    (∃ a ∈ (Finset.univ : Finset ↥A₀), ∃ b ∈ (Finset.univ : Finset ↥A₀),
      ∃ l, ∃ hl_mem : l ∈ Finset.range (j a - 1), ∃ c ∈ Finset.range K_N, ∃ hcr : N - r_h < min N ((c + 1) * r₁),
        rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a)
          (2 * d * (l * N + min N ((c + 1) * r₁) - r_h))
          (by rw [midLen_eq_rounds (hj_pos a) (by omega)]
              have hl := Finset.mem_range.mp hl_mem
              have h1 : (l + 1) * N + N ≤ j a * N := by
                have h2 : l + 2 ≤ j a := by omega
                calc (l + 1) * N + N = (l + 2) * N := by ring
                  _ ≤ j a * N := Nat.mul_le_mul_right _ h2
              exact Nat.mul_le_mul_left _ (by
                rw [Nat.succ_mul] at h1; omega)))
          (seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (φ₀ b.1)
            (2 * d * (N - min N ((c + 1) * r₁))) (Nat.mul_le_mul_left _ (by omega))) ≤ 2 * R_jmp + 1) ∨
    (∃ a ∈ (Finset.univ : Finset ↥A₀), ∃ l₁ ∈ Finset.range (j a), ∃ l₂, ∃ hl_mem : l₂ ∈ Finset.Ioo l₁ (j a),
      ∃ c ∈ Finset.range K_N,
        let r_lo := if l₁ = 0 then max r_h (min N (c * r₁)) else min N (c * r₁)
        ∃ hle : l₂ * N + r_lo ≤ j a * N - r_h,
          rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) (2 * d * (l₂ * N + r_lo - r_h))
            (by rw [midLen_eq_rounds (hj_pos a) (by omega)]; exact Nat.mul_le_mul_left _ (by omega)))
            (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) (2 * d * (l₁ * N + r_lo - r_h))
            (by rw [midLen_eq_rounds (hj_pos a) (by omega)]
                have := Finset.mem_Ioo.mp hl_mem
                have : l₁ * N ≤ l₂ * N := Nat.mul_le_mul_right N (le_of_lt this.1)
                exact Nat.mul_le_mul_left _ (by omega))) ≤ 2 * R_jmp + 1) ∨
    (∃ a₁ ∈ (Finset.univ : Finset ↥A₀), ∃ a₂ ∈ (Finset.univ : Finset ↥A₀), a₁ ≠ a₂ ∧
      ∃ l₁ ∈ Finset.range (j a₁), ∃ l₂ ∈ Finset.range (j a₂), ∃ c ∈ Finset.range K_N,
        let r_lo := if l₁ = 0 ∨ l₂ = 0 then max r_h (min N (c * r₁)) else min N (c * r₁)
        ∃ hle1 : l₁ * N + r_lo ≤ j a₁ * N - r_h, ∃ hle2 : l₂ * N + r_lo ≤ j a₂ * N - r_h,
          rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) (2 * d * (l₁ * N + r_lo - r_h))
            (by rw [midLen_eq_rounds (hj_pos a₁) (by omega)]; exact Nat.mul_le_mul_left _ (by omega)))
            (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) (2 * d * (l₂ * N + r_lo - r_h))
            (by rw [midLen_eq_rounds (hj_pos a₂) (by omega)]; exact Nat.mul_le_mul_left _ (by omega))) ≤ 2 * R_jmp + 1) := by
  have h2d_pos : 0 < 2 * d := by positivity
  have hS_pos : 0 < numLayers d N := numLayers_pos hd hN
  -- Helper: distance from any step `t` in `[2*d*refRStart, 2*d*refREnd]` to either endpoint is `≤ R_jmp`:
  have hmid_dist : ∀ (a : ↥A₀) (l : ℕ) (hl : l < j a) (c : ℕ) (hc : c < K_N)
      (t₁ t₂ : ℕ) (hlo : 2 * d * refRStart N r_h r₁ (j a) l c ≤ t₁) (h12 : t₁ ≤ t₂)
      (hhi : t₂ ≤ 2 * d * refREnd N r_h r₁ (j a) l c)
      (ht2 : t₂ ≤ midLen d N r_h (j a)),
      rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t₂ ht2)
        (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t₁ (h12.trans ht2)) ≤ R_jmp := by
    intro a l hl c hc t₁ t₂ hlo h12 hhi ht2
    have hE_le : 2 * d * refREnd N r_h r₁ (j a) l c ≤ midLen d N r_h (j a) := by
      rw [midLen_eq_rounds (hj_pos a) (by omega)]
      exact Nat.mul_le_mul_left _ (refREnd_le_midRounds N r_h r₁ (j a) l c)
    have h1 := rhoT_midWalk_sub_le_chunkTrueCount hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) h12 ht2
    have hcnt_mono : chunkTrueCount t₁ t₂ ht2 (B a) ≤
        chunkTrueCount (2 * d * refRStart N r_h r₁ (j a) l c)
          (2 * d * refREnd N r_h r₁ (j a) l c) hE_le (B a) := by
      unfold chunkTrueCount
      set S_sub := (Finset.univ : Finset (Fin (t₂ - t₁))).filter (fun i => B a ⟨t₁ + i.val, by omega⟩ = true)
      set S_big := (Finset.univ : Finset (Fin (2 * d * refREnd N r_h r₁ (j a) l c -
        2 * d * refRStart N r_h r₁ (j a) l c))).filter
        (fun i => B a ⟨2 * d * refRStart N r_h r₁ (j a) l c + i.val, by omega⟩ = true)
      let f : Fin (t₂ - t₁) → Fin (2 * d * refREnd N r_h r₁ (j a) l c - 2 * d * refRStart N r_h r₁ (j a) l c) :=
        fun i => ⟨(t₁ - 2 * d * refRStart N r_h r₁ (j a) l c) + i.val, by omega⟩
      have hf_inj : Set.InjOn f (S_sub : Set _) := fun i₁ _ i₂ _ h =>
        Fin.ext (by have := congrArg Fin.val h; dsimp only [f] at this; omega)
      have hf_maps : Set.MapsTo f (S_sub : Set _) (S_big : Set _) := fun i hi => by
        simp only [Finset.mem_coe, S_sub, S_big, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        convert hi using 2; apply Fin.ext; dsimp only [f]; omega
      exact Finset.card_le_card_of_injOn f hf_maps hf_inj
    have hloc := hLocM a l (Finset.mem_range.mpr hl) c (Finset.mem_range.mpr hc)
    exact h1.trans ((Nat.cast_le.mpr hcnt_mono).trans hloc)
  have hindex (a : ↥A₀) {i : ℕ} (hi : i ≤ j a * N - 2 * r_h) :
      2 * d * i ≤ midLen d N r_h (j a) := by
    rw [midLen_eq_rounds (hj_pos a) (by omega)]
    exact Nat.mul_le_mul_left _ hi
  by_cases hC1 : ∃ a : ↥A₀, ∃ t : Fin (midLen d N r_h (j a)),
      midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t ∈ Q_L_all hL hd hN r_h A₀ ωL
  · -- Case 1: Hit Band L
    left
    obtain ⟨a, t, hmemL⟩ := hC1
    unfold Q_L_all at hmemL
    obtain ⟨b_val, hb_mem, hmem_sw⟩ := Finset.mem_biUnion.mp hmemL
    set b : ↥A₀ := ⟨b_val, hb_mem⟩
    unfold seqTouchedSw at hmem_sw
    obtain ⟨t_L, _, hsw_eq⟩ := Finset.mem_image.mp hmem_sw
    have ⟨hlay_eq, hrho_col⟩ := eq_layer_and_rhoT_le_one_of_edgeSwOf_eq hL hd hsw_eq.symm
    have hval_eq : (2 * d * r_h + t.val) % numLayers d N = t_L.val := by
      have := congrArg Fin.val hlay_eq
      dsimp only [midLayer] at this
      rwa [fwdEndSeq_val hd hN (by omega)] at this
    set l := (2 * d * r_h + t.val) / numLayers d N
    set r := t_L.val / (2 * d)
    set c := r / r₁
    have htL_lt : t_L.val < 2 * d * r_h := t_L.isLt
    have hr_lt_rh : r < r_h := Nat.div_lt_of_lt_mul htL_lt
    have hr_lt_N : r < N := lt_of_lt_of_le hr_lt_rh (by omega)
    have hc_lt : c < K_N := by
      by_contra hge
      have h1 : K_N * r₁ ≤ c * r₁ := Nat.mul_le_mul_right r₁ (by omega)
      have h2 : c * r₁ ≤ r := Nat.div_mul_le_self r r₁
      omega
    have hcr_le : c * r₁ ≤ r := Nat.div_mul_le_self r r₁
    have hcr_lt_rh : c * r₁ < r_h := lt_of_le_of_lt hcr_le hr_lt_rh
    have hr_lt_c1 : r < (c + 1) * r₁ := by
      have := Nat.lt_mul_div_succ r hr₁_pos; dsimp only [c]; nlinarith
    have hdiv_t : 2 * d * r_h + t.val = l * numLayers d N + t_L.val := by
      rw [← hval_eq, mul_comm l]
      exact (Nat.div_add_mod _ _).symm
    have hl_ge1 : 1 ≤ l := by
      apply Nat.pos_of_ne_zero
      intro h
      rw [h, zero_mul, zero_add] at hdiv_t
      omega
    have hl_lt : l < j a := by
      have ht_lt : t.val < j a * numLayers d N - 2 * (2 * d * r_h) := t.isLt
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm (numLayers d N)]; omega)
    have hstep_le : 2 * d * (l * N + c * r₁ - r_h) ≤ t.val := by
      have h1 : 2 * d * (c * r₁) ≤ t_L.val := le_trans (Nat.mul_le_mul_left _ hcr_le) (Nat.mul_div_le _ _)
      have h2 : 2 * d * r_h + 2 * d * (l * N + c * r₁ - r_h) = l * numLayers d N + 2 * d * (c * r₁) := by
        unfold numLayers
        have : r_h ≤ l * N + c * r₁ := by nlinarith
        rw [← Nat.mul_add, Nat.add_sub_of_le this]; ring
      omega
    have ht_le_end : t.val ≤ 2 * d * refREnd N r_h r₁ (j a) l c := by
      have h1 : t_L.val < 2 * d * min N ((c + 1) * r₁) := by
        have hr1_lt : r + 1 ≤ min N ((c + 1) * r₁) := le_min (by omega) (by omega)
        have hmul : t_L.val < 2 * d * (r + 1) := by
          have := Nat.lt_mul_div_succ t_L.val h2d_pos; dsimp only [r]; linarith
        exact lt_of_lt_of_le hmul (Nat.mul_le_mul_left _ hr1_lt)
      have ht_mid : t.val ≤ 2 * d * (j a * N - 2 * r_h) := by
        rw [← midLen_eq_rounds (hj_pos a) (by omega)]; exact le_of_lt t.isLt
      unfold refREnd
      rw [← Nat.mul_min_mul_left]
      refine le_min ht_mid ?_
      have hge : r_h ≤ l * N + min N ((c + 1) * r₁) :=
        le_trans (show r_h ≤ N by omega) (le_trans (Nat.le_mul_of_pos_left N hl_ge1) (Nat.le_add_right ..))
      rw [max_eq_right hge]
      have h3 : 2 * d * r_h + 2 * d * (l * N + min N ((c + 1) * r₁) - r_h) =
          l * numLayers d N + 2 * d * min N ((c + 1) * r₁) := by
        unfold numLayers
        have hge : r_h ≤ l * N + min N ((c + 1) * r₁) := by nlinarith
        rw [← Nat.mul_add, Nat.add_sub_of_le hge]; ring
      omega
    have hstart_eq : refRStart N r_h r₁ (j a) l c = l * N + c * r₁ - r_h := by
      unfold refRStart
      have hmin : min N (c * r₁) = c * r₁ := min_eq_right (le_of_lt (lt_of_lt_of_le hcr_lt_rh (by omega)))
      rw [hmin]
      have hge : r_h ≤ l * N + c * r₁ := by nlinarith
      rw [max_eq_right hge]
      have h1' : l * N + N ≤ j a * N := by calc l * N + N = (l + 1) * N := by ring
        _ ≤ j a * N := Nat.mul_le_mul_right _ (by omega)
      exact min_eq_right (by omega)
    have hdist_M := hmid_dist a l hl_lt c hc_lt (2 * d * (l * N + c * r₁ - r_h)) t.val
      (by rw [hstart_eq]) hstep_le ht_le_end (le_of_lt t.isLt)
    have hdist_L : rhoT (seqWalk hL hd ωL (fwdEndSeq hd hN r_h) b.1 t_L.val (le_of_lt t_L.isLt))
        (seqWalk hL hd ωL (fwdEndSeq hd hN r_h) b.1 (2 * d * (c * r₁)) (Nat.mul_le_mul_left _ (le_of_lt hcr_lt_rh))) ≤ R_jmp := by
      have h1 : 2 * d * (c * r₁) ≤ t_L.val := le_trans (Nat.mul_le_mul_left _ hcr_le) (Nat.mul_div_le _ _)
      have h2 : t_L.val ≤ min (2 * d * r_h) (2 * d * ((c + 1) * r₁)) := by
        refine le_min (le_of_lt htL_lt) ?_
        have hmul : t_L.val < 2 * d * (r + 1) := by
          have := Nat.lt_mul_div_succ t_L.val h2d_pos; dsimp only [r]; linarith
        exact le_of_lt (lt_of_lt_of_le hmul (Nat.mul_le_mul_left _ (by omega)))
      have hsub := seqWalk_subslice hL hd ωL (fwdEndSeq hd hN r_h) b.1 (2 * d * (c * r₁))
        (min (2 * d * r_h) (2 * d * ((c + 1) * r₁)) - 2 * d * (c * r₁))
        (by omega) (t_L.val - 2 * d * (c * r₁)) (by omega)
      have hadd : 2 * d * (c * r₁) + (t_L.val - 2 * d * (c * r₁)) = t_L.val := Nat.add_sub_cancel' h1
      have hsub' : seqWalk hL hd ωL (fwdEndSeq hd hN r_h) b.1 t_L.val (le_of_lt t_L.isLt) =
          seqWalk hL hd ωL (chunkLSeq hd hN r_h r₁ c)
            (seqWalk hL hd ωL (fwdEndSeq hd hN r_h) b.1 (2 * d * (c * r₁))
              (Nat.mul_le_mul_left _ (le_of_lt hcr_lt_rh))) (t_L.val - 2 * d * (c * r₁)) (by omega) := by
        convert hsub.symm using 2 <;> first | rfl | omega
      rw [hsub']
      refine (rhoT_seqWalk_le_seqJumps hL hd ωL (chunkLSeq hd hN r_h r₁ c) _ _ _).trans ?_
      refine le_trans ?_ (hLocL b c (Finset.mem_range.mpr hc_lt) hcr_lt_rh)
      exact Nat.cast_le.mpr (seqJumps_mono hL hd ωL _ _ (by omega) le_rfl)
    refine ⟨a, Finset.mem_univ _, b, Finset.mem_univ _, l, Finset.mem_Ico.mpr ⟨hl_ge1, hl_lt⟩,
      c, Finset.mem_range.mpr hc_lt, hcr_lt_rh, ?_⟩
    have ht1 := rhoT_tri (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) (2 * d * (l * N + c * r₁ - r_h)) (le_trans hstep_le (le_of_lt t.isLt)))
      (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t.val (le_of_lt t.isLt))
      (seqWalk hL hd ωL (fwdEndSeq hd hN r_h) b.1 (2 * d * (c * r₁)) (Nat.mul_le_mul_left _ (le_of_lt hcr_lt_rh)))
    have ht2 := rhoT_tri (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t.val (le_of_lt t.isLt))
      (seqWalk hL hd ωL (fwdEndSeq hd hN r_h) b.1 t_L.val (le_of_lt t_L.isLt))
      (seqWalk hL hd ωL (fwdEndSeq hd hN r_h) b.1 (2 * d * (c * r₁)) (Nat.mul_le_mul_left _ (le_of_lt hcr_lt_rh)))
    rw [rhoT_symm] at hdist_M
    linarith only [ht1, ht2, hdist_M, hrho_col, hdist_L]
  · by_cases hC2 : ∃ a : ↥A₀, ∃ t : Fin (midLen d N r_h (j a)),
        midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t ∈ Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ ωR
    · -- Case 2: Hit Band R
      right; left
      obtain ⟨a, t, hmemR⟩ := hC2
      unfold Q_R_all at hmemR
      obtain ⟨b_val, hb_mem, hmem_sw⟩ := Finset.mem_biUnion.mp hmemR
      set b : ↥A₀ := ⟨b_val, hb_mem⟩
      unfold seqTouchedSw at hmem_sw
      obtain ⟨t_R, _, hsw_eq⟩ := Finset.mem_image.mp hmem_sw
      have ⟨hlay_eq, hrho_col⟩ := eq_layer_and_rhoT_le_one_of_edgeSwOf_eq hL hd hsw_eq.symm
      have hval_eq : (2 * d * r_h + t.val) % numLayers d N = 2 * d * N - 1 - t_R.val := by
        have := congrArg Fin.val hlay_eq
        dsimp only [midLayer] at this
        rwa [bwdEndSeq_val hd hN hr1 (by omega)] at this
      set l := (2 * d * r_h + t.val) / numLayers d N
      set s_R := 2 * d * N - 1 - t_R.val
      set r := s_R / (2 * d)
      set c := r / r₁
      have htR_lt : t_R.val < 2 * d * r_h := t_R.isLt
      have hsR_ge : 2 * d * (N - r_h) ≤ s_R := by
        have : 2 * d * (N - r_h) + 2 * d * r_h = 2 * d * N := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        dsimp only [s_R]; omega
      have hr_ge : N - r_h ≤ r := (Nat.le_div_iff_mul_le h2d_pos).mpr (by rw [mul_comm]; exact hsR_ge)
      have htRN : t_R.val < 2 * d * N :=
        lt_of_lt_of_le htR_lt (Nat.mul_le_mul_left _ (by omega))
      have hr_lt_N : r < N := Nat.div_lt_of_lt_mul (by dsimp only [s_R]; omega)
      have hc_lt : c < K_N := by
        by_contra hge
        have h1 : K_N * r₁ ≤ c * r₁ := Nat.mul_le_mul_right r₁ (by omega)
        have h2 : c * r₁ ≤ r := Nat.div_mul_le_self r r₁
        omega
      have hcr_le : c * r₁ ≤ r := Nat.div_mul_le_self r r₁
      have hr_lt_c1 : r < min N ((c + 1) * r₁) := by
        refine lt_min hr_lt_N ?_
        have := Nat.lt_mul_div_succ r hr₁_pos; dsimp only [c]; nlinarith
      have hcr_gt : N - r_h < min N ((c + 1) * r₁) := lt_of_le_of_lt hr_ge hr_lt_c1
      have hdiv_t : 2 * d * r_h + t.val = l * numLayers d N + s_R := by
        rw [← hval_eq, mul_comm l]
        exact (Nat.div_add_mod _ _).symm
      have hl_lt : l < j a - 1 := by
        have ht_lt : t.val < j a * numLayers d N - 2 * (2 * d * r_h) := t.isLt
        have hlt1 : l * numLayers d N + s_R < j a * numLayers d N := by omega
        have hlt2 : l < j a := by
          by_contra hge
          have : j a * numLayers d N ≤ l * numLayers d N := Nat.mul_le_mul_right _ (by omega)
          omega
        by_contra hnot_lt
        have hleq : l = j a - 1 := by omega
        have hja1 : 1 ≤ j a := hj_pos a
        have hmul : j a * numLayers d N = l * numLayers d N + numLayers d N := by
          rw [hleq]; cases h : j a with | zero => omega | succ k => simp [Nat.succ_mul]
        have hsR_lt : s_R < numLayers d N - 2 * d * r_h := by omega
        unfold numLayers at hsR_lt
        have : 2 * d * (N - r_h) = 2 * d * N - 2 * d * r_h := Nat.mul_sub_left_distrib _ _ _
        omega
      have hhi_eq : refREnd N r_h r₁ (j a) l c = l * N + min N ((c + 1) * r₁) - r_h := by
        unfold refREnd
        have hge : r_h ≤ l * N + min N ((c + 1) * r₁) := by omega
        rw [max_eq_right hge]
        have h1 : (l + 2) * N ≤ j a * N := Nat.mul_le_mul_right N (by have := Nat.zero_le l; omega)
        have h2 : min N ((c + 1) * r₁) ≤ N := min_le_left _ _
        rw [Nat.add_mul] at h1
        exact min_eq_right (by omega)
      have ht_ge_start : 2 * d * refRStart N r_h r₁ (j a) l c ≤ t.val := by
        have h1 : refRStart N r_h r₁ (j a) l c ≤ max r_h (l * N + min N (c * r₁)) - r_h := min_le_right _ _
        have h2 : 2 * d * min N (c * r₁) ≤ s_R := by
          have : min N (c * r₁) ≤ r := le_trans (min_le_right _ _) hcr_le
          exact le_trans (Nat.mul_le_mul_left _ this) (Nat.mul_div_le _ _)
        have h3 : 2 * d * r_h + 2 * d * (max r_h (l * N + min N (c * r₁)) - r_h) ≤ l * numLayers d N + s_R := by
          unfold numLayers
          by_cases hge : r_h ≤ l * N + min N (c * r₁)
          · rw [max_eq_right hge, ← Nat.mul_add, Nat.add_sub_of_le hge]; nlinarith
          · rw [max_eq_left (le_of_not_ge hge), Nat.sub_self, mul_zero, add_zero]
            have : 2 * d * r_h ≤ 2 * d * (N - r_h) := Nat.mul_le_mul_left _ (by omega)
            omega
        have h4 : 2 * d * refRStart N r_h r₁ (j a) l c ≤ 2 * d * (max r_h (l * N + min N (c * r₁)) - r_h) :=
          Nat.mul_le_mul_left _ h1
        omega
      have ht_le_end : t.val ≤ 2 * d * (l * N + min N ((c + 1) * r₁) - r_h) := by
        have h1 : s_R < 2 * d * min N ((c + 1) * r₁) := by
          have hmul : s_R < 2 * d * (r + 1) := by
            have := Nat.lt_mul_div_succ s_R h2d_pos; dsimp only [r]; linarith
          exact lt_of_lt_of_le hmul (Nat.mul_le_mul_left _ (by omega))
        have h2 : 2 * d * r_h + 2 * d * (l * N + min N ((c + 1) * r₁) - r_h) =
            l * numLayers d N + 2 * d * min N ((c + 1) * r₁) := by
          unfold numLayers
          have hge : r_h ≤ l * N + min N ((c + 1) * r₁) := by omega
          rw [← Nat.mul_add, Nat.add_sub_of_le hge]; ring
        omega
      have hdist_M := hmid_dist a l (by omega) c hc_lt t.val (2 * d * (l * N + min N ((c + 1) * r₁) - r_h))
        ht_ge_start ht_le_end (by rw [hhi_eq]) (by
          rw [midLen_eq_rounds (hj_pos a) (by omega), ← hhi_eq]
          exact Nat.mul_le_mul_left _ (refREnd_le_midRounds N r_h r₁ (j a) l c))
      have hdist_R : rhoT (seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (φ₀ b.1) t_R.val (le_of_lt t_R.isLt))
          (seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (φ₀ b.1)
            (2 * d * (N - min N ((c + 1) * r₁))) (Nat.mul_le_mul_left _ (by omega))) ≤ R_jmp := by
        set u_lo := N - min N ((c + 1) * r₁)
        set u_hi := min r_h (N - min N (c * r₁))
        have h1 : 2 * d * u_lo ≤ t_R.val := by
          have hsR_lt : s_R < 2 * d * min N ((c + 1) * r₁) := by
            have := Nat.lt_mul_div_succ s_R h2d_pos
            exact lt_of_lt_of_le this (Nat.mul_le_mul_left (2*d) hr_lt_c1)
          have hmul : 2 * d * u_lo + 2 * d * min N ((c + 1) * r₁) = 2 * d * N := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (min_le_left _ _)]
          dsimp only [s_R] at hsR_lt; omega
        have h2 : t_R.val ≤ 2 * d * u_hi := by
          have hle1 : t_R.val ≤ 2 * d * r_h := le_of_lt htR_lt
          have hle2 : t_R.val ≤ 2 * d * (N - min N (c * r₁)) := by
            have hsR_ge' : 2 * d * min N (c * r₁) ≤ s_R := by
              have : min N (c * r₁) ≤ r := le_trans (min_le_right _ _) hcr_le
              exact le_trans (Nat.mul_le_mul_left _ this) (Nat.mul_div_le _ _)
            have hmul : 2 * d * (N - min N (c * r₁)) + 2 * d * min N (c * r₁) = 2 * d * N := by
              rw [← Nat.mul_add, Nat.sub_add_cancel (min_le_left _ _)]
            dsimp only [s_R] at hsR_ge'; omega
          have hmin : 2 * d * u_hi = min (2 * d * r_h) (2 * d * (N - min N (c * r₁))) := by
            dsimp only [u_hi]; exact (Nat.mul_min_mul_left _ _ _).symm
          rw [hmin]; exact le_min hle1 hle2
        have hu_le : u_lo ≤ u_hi := by
          have : 2 * d * u_lo ≤ 2 * d * u_hi := h1.trans h2
          exact Nat.le_of_mul_le_mul_left this h2d_pos
        have hsub := seqWalk_subslice hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (φ₀ b.1)
          (2 * d * u_lo) (2 * d * (u_hi - u_lo))
          (by rw [← Nat.mul_add, Nat.add_sub_cancel' hu_le]; exact Nat.mul_le_mul_left _ (min_le_left _ _))
          (t_R.val - 2 * d * u_lo) (by rw [Nat.mul_sub_left_distrib (2*d) u_hi u_lo]; exact Nat.sub_le_sub_right h2 _)
        have hsub' : seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (φ₀ b.1) t_R.val (le_of_lt t_R.isLt) =
            seqWalk hL hd ωR (chunkRSeq hd hN r_h hr1 (by omega) r₁ c)
              (seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (φ₀ b.1) (2 * d * u_lo)
                (Nat.mul_le_mul_left _ (by omega))) (t_R.val - 2 * d * u_lo) (by rw [Nat.mul_sub_left_distrib (2*d) u_hi u_lo]; exact Nat.sub_le_sub_right h2 _) := by
          convert hsub.symm using 2 <;> first | rfl | omega
        rw [hsub']
        refine (rhoT_seqWalk_le_seqJumps hL hd ωR (chunkRSeq hd hN r_h hr1 (by omega) r₁ c) _ _ _).trans ?_
        refine le_trans ?_ (hLocR b c (Finset.mem_range.mpr hc_lt) hcr_gt)
        exact Nat.cast_le.mpr (seqJumps_mono hL hd ωR _ _
          (by rw [Nat.mul_sub_left_distrib (2*d) u_hi u_lo]; exact Nat.sub_le_sub_right h2 _) le_rfl)
      refine ⟨a, Finset.mem_univ _, b, Finset.mem_univ _, l, Finset.mem_range.mpr hl_lt,
        c, Finset.mem_range.mpr hc_lt, hcr_gt, ?_⟩
      have ht1 := rhoT_tri (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a)
          (2 * d * (l * N + min N ((c + 1) * r₁) - r_h)) (hindex a (by rw [← hhi_eq]; exact refREnd_le_midRounds ..)))
        (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t.val (le_of_lt t.isLt))
        (seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (φ₀ b.1)
          (2 * d * (N - min N ((c + 1) * r₁))) (Nat.mul_le_mul_left _ (by omega)))
      have ht2 := rhoT_tri (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t.val (le_of_lt t.isLt))
        (seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (φ₀ b.1) t_R.val (le_of_lt t_R.isLt))
        (seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (φ₀ b.1)
          (2 * d * (N - min N ((c + 1) * r₁))) (Nat.mul_le_mul_left _ (by omega)))
      linarith only [ht1, ht2, hdist_M, hrho_col, hdist_R]
    · -- Case 3 & 4: Two distinct middle steps share a switch
      have hnot_inj : ¬ Function.Injective (fun p : (a : ↥A₀) × Fin (midLen d N r_h (j a)) =>
          midSw hL hd hN r_h (uEnd hL hd hN r_h ωL p.1.1) (B p.1) p.2) := by
        intro hinj; apply hnot
        refine ⟨fun a t hm => hC1 ⟨a, t, hm⟩, fun a t hm => hC2 ⟨a, t, hm⟩, hinj⟩
      unfold Function.Injective at hnot_inj; push Not at hnot_inj
      obtain ⟨⟨a₁, t₁⟩, ⟨a₂, t₂⟩, hsw_eq, hp_ne⟩ := hnot_inj
      have ⟨hlay_eq, hrho_col⟩ := eq_layer_and_rhoT_le_one_of_edgeSwOf_eq hL hd hsw_eq
      have hmod_eq : (2 * d * r_h + t₁.val) % numLayers d N = (2 * d * r_h + t₂.val) % numLayers d N := by
        simpa [midLayer] using congrArg Fin.val hlay_eq
      set s_rem := (2 * d * r_h + t₁.val) % numLayers d N
      set l₁ := (2 * d * r_h + t₁.val) / numLayers d N
      set l₂ := (2 * d * r_h + t₂.val) / numLayers d N
      set r := s_rem / (2 * d)
      set c := r / r₁
      have hsrem_lt : s_rem < numLayers d N := Nat.mod_lt _ hS_pos
      have hr_lt_N : r < N := Nat.div_lt_of_lt_mul (by unfold numLayers at hsrem_lt; exact hsrem_lt)
      have hc_lt : c < K_N := by
        by_contra hge
        have h1 : K_N * r₁ ≤ c * r₁ := Nat.mul_le_mul_right r₁ (by omega)
        have h2 : c * r₁ ≤ r := Nat.div_mul_le_self r r₁
        omega
      have hcr_le : c * r₁ ≤ r := Nat.div_mul_le_self r r₁
      have hr_lt_c1 : r < min N ((c + 1) * r₁) := by
        refine lt_min hr_lt_N ?_
        have := Nat.lt_mul_div_succ r hr₁_pos; dsimp only [c]; nlinarith
      have hdiv1 : 2 * d * r_h + t₁.val = l₁ * numLayers d N + s_rem := by
        rw [mul_comm l₁]; exact (Nat.div_add_mod _ _).symm
      have hdiv2 : 2 * d * r_h + t₂.val = l₂ * numLayers d N + s_rem := by
        rw [hmod_eq, mul_comm l₂]; exact (Nat.div_add_mod _ _).symm
      have hl1_lt : l₁ < j a₁ := by
        have ht1_lt : t₁.val < j a₁ * numLayers d N - 2 * (2 * d * r_h) := t₁.isLt
        exact Nat.div_lt_of_lt_mul (by rw [mul_comm (numLayers d N)]; omega)
      have hl2_lt : l₂ < j a₂ := by
        have ht2_lt : t₂.val < j a₂ * numLayers d N - 2 * (2 * d * r_h) := t₂.isLt
        exact Nat.div_lt_of_lt_mul (by rw [mul_comm (numLayers d N)]; omega)
      have hbd_r : ∀ (a : ↥A₀) (t : Fin (midLen d N r_h (j a))) (l : ℕ),
          2 * d * r_h + t.val = l * numLayers d N + s_rem →
          (l = 0 → r_h ≤ r) ∧ l * N + r < j a * N - r_h := by
        intro a t l hdiv
        have ht_lt : t.val < j a * numLayers d N - 2 * (2 * d * r_h) := t.isLt
        have h2Sh : 2 * (2 * d * r_h) ≤ j a * numLayers d N := by unfold numLayers; have := hj_pos a; nlinarith
        refine ⟨fun hl0 => ?_, ?_⟩
        · rw [hl0, zero_mul, zero_add] at hdiv
          exact (Nat.le_div_iff_mul_le h2d_pos).mpr (by rw [mul_comm]; omega)
        · have h1 : 2 * d * (l * N + r) ≤ 2 * d * r_h + t.val := by
            have : 2 * d * r ≤ s_rem := Nat.mul_div_le _ _
            unfold numLayers at hdiv; nlinarith
          have h2 : 2 * d * r_h + t.val < 2 * d * (j a * N - r_h) := by
            unfold numLayers at ht_lt h2Sh
            have : 2 * d * (j a * N - r_h) = j a * (2 * d * N) - 2 * d * r_h := by
              rw [Nat.mul_sub_left_distrib]; ring_nf
            omega
          exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2)
      have hbr1 := hbd_r a₁ t₁ l₁ hdiv1
      have hbr2 := hbd_r a₂ t₂ l₂ hdiv2
      -- Helper: for any `r_lo` with `min N (c * r₁) ≤ r_lo ≤ r`, `(l, r_lo)` lies inside `[refRStart, refREnd]` and `2*d*(l*N + r_lo - r_h) ≤ t.val`:
      have hdist_rlo : ∀ (a : ↥A₀) (t : Fin (midLen d N r_h (j a))) (l : ℕ) (hl : l < j a),
          2 * d * r_h + t.val = l * numLayers d N + s_rem →
          ∀ r_lo : ℕ, min N (c * r₁) ≤ r_lo → r_lo ≤ r → r_h ≤ l * N + r_lo →
          ∀ _hend : l * N + r_lo ≤ j a * N - r_h,
          rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t.val (le_of_lt t.isLt))
            (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) (2 * d * (l * N + r_lo - r_h))
              (by rw [midLen_eq_rounds (hj_pos a) (by omega)]; exact Nat.mul_le_mul_left _ (by omega))) ≤ R_jmp := by
        intro a t l hl hdiv r_lo hlo1 hlo2 hge_rh hle_end
        have hst1 : 2 * d * refRStart N r_h r₁ (j a) l c ≤ 2 * d * (l * N + r_lo - r_h) := by
          apply Nat.mul_le_mul_left
          unfold refRStart
          exact le_trans (min_le_right _ _) (Nat.sub_le_sub_right (max_le hge_rh (Nat.add_le_add_left hlo1 _)) _)
        have h12 : 2 * d * (l * N + r_lo - r_h) ≤ t.val := by
          have h1 : 2 * d * r_lo ≤ s_rem := le_trans (Nat.mul_le_mul_left _ hlo2) (Nat.mul_div_le _ _)
          have h2 : 2 * d * r_h + 2 * d * (l * N + r_lo - r_h) = l * numLayers d N + 2 * d * r_lo := by
            unfold numLayers; rw [← Nat.mul_add, Nat.add_sub_of_le hge_rh]; ring
          omega
        have hhi : t.val ≤ 2 * d * refREnd N r_h r₁ (j a) l c := by
          have hs_lt : s_rem < 2 * d * min N ((c + 1) * r₁) := by
            have := Nat.lt_mul_div_succ s_rem h2d_pos
            exact lt_of_lt_of_le this (Nat.mul_le_mul_left (2*d) hr_lt_c1)
          have ht_le : t.val < 2 * d * (l * N + min N ((c + 1) * r₁) - r_h) := by
            have hge : r_h ≤ l * N + min N ((c + 1) * r₁) := le_trans hge_rh (Nat.add_le_add_left (le_of_lt (lt_of_le_of_lt hlo2 hr_lt_c1)) _)
            have h2 : 2 * d * r_h + 2 * d * (l * N + min N ((c + 1) * r₁) - r_h) =
                l * numLayers d N + 2 * d * min N ((c + 1) * r₁) := by
              unfold numLayers; rw [← Nat.mul_add, Nat.add_sub_of_le hge]; ring
            omega
          have ht_mid : t.val ≤ 2 * d * (j a * N - 2 * r_h) := by
            rw [← midLen_eq_rounds (hj_pos a) (by omega)]; exact le_of_lt t.isLt
          unfold refREnd
          rw [← Nat.mul_min_mul_left]
          refine le_min ht_mid (le_of_lt (lt_of_lt_of_le ht_le ?_))
          apply Nat.mul_le_mul_left
          exact Nat.sub_le_sub_right (le_max_right _ _) _
        exact hmid_dist a l hl c hc_lt _ t.val hst1 h12 hhi (le_of_lt t.isLt)
      by_cases ha_eq : a₁ = a₂
      · -- Case 3: Same track (`a₁ = a₂`), so `l₁ ≠ l₂`; WLOG `l₁ < l₂`
        right; right; left
        subst ha_eq
        have ht_ne : t₁.val ≠ t₂.val := fun h => hp_ne (Sigma.ext rfl (heq_of_eq (Fin.ext h)))
        have hl_ne : l₁ ≠ l₂ := fun hl => ht_ne (by rw [hl] at hdiv1; omega)
        -- Symmetric wrapper for ordered `l_a < l_b`:
        have hord : ∀ (ta tb : Fin (midLen d N r_h (j a₁))) (la lb : ℕ),
            la < lb → lb < j a₁ →
            2 * d * r_h + ta.val = la * numLayers d N + s_rem →
            2 * d * r_h + tb.val = lb * numLayers d N + s_rem →
            rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) ta.val (le_of_lt ta.isLt))
              (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) tb.val (le_of_lt tb.isLt)) ≤ 1 →
            ∃ a ∈ (Finset.univ : Finset ↥A₀), ∃ l₁ ∈ Finset.range (j a), ∃ l₂, ∃ hlmem : l₂ ∈ Finset.Ioo l₁ (j a),
              ∃ c ∈ Finset.range K_N,
                let r_lo := if l₁ = 0 then max r_h (min N (c * r₁)) else min N (c * r₁)
                ∃ hle : l₂ * N + r_lo ≤ j a * N - r_h,
                  rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) (2 * d * (l₂ * N + r_lo - r_h)) (hindex a (by omega)))
                    (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) (2 * d * (l₁ * N + r_lo - r_h))
                      (hindex a (by have := Nat.mul_le_mul_right N (le_of_lt (Finset.mem_Ioo.mp hlmem).1); omega))) ≤ 2 * R_jmp + 1 := by
          intro ta tb la lb hlab hlb hda hdb hcol
          have hbra := hbd_r a₁ ta la hda
          have hbrb := hbd_r a₁ tb lb hdb
          let r_lo := if la = 0 then max r_h (min N (c * r₁)) else min N (c * r₁)
          have hlo1 : min N (c * r₁) ≤ r_lo := by
            dsimp only [r_lo]; split_ifs; exact le_max_right _ _; exact le_rfl
          have hlo2 : r_lo ≤ r := by
            dsimp only [r_lo]; split_ifs with h0
            · exact max_le (hbra.1 h0) (le_trans (min_le_right _ _) hcr_le)
            · exact le_trans (min_le_right _ _) hcr_le
          have hge_a : r_h ≤ la * N + r_lo := by
            dsimp only [r_lo]; split_ifs with h0
            · rw [h0, zero_mul, zero_add]; exact le_max_left _ _
            · have := Nat.le_mul_of_pos_left N (Nat.pos_of_ne_zero h0); omega
          have hge_b : r_h ≤ lb * N + r_lo := by
            have := Nat.le_mul_of_pos_left N (show 0 < lb by omega)
            omega
          have hle_b : lb * N + r_lo ≤ j a₁ * N - r_h := le_trans (Nat.add_le_add_left hlo2 _) (le_of_lt hbrb.2)
          have hle_a : la * N + r_lo ≤ j a₁ * N - r_h := le_trans (Nat.add_le_add_left hlo2 _) (le_of_lt hbra.2)
          have hda' := hdist_rlo a₁ ta la (lt_trans hlab hlb) hda r_lo hlo1 hlo2 hge_a hle_a
          have hdb' := hdist_rlo a₁ tb lb hlb hdb r_lo hlo1 hlo2 hge_b hle_b
          refine ⟨a₁, Finset.mem_univ _, la, Finset.mem_range.mpr (lt_trans hlab hlb),
            lb, Finset.mem_Ioo.mpr ⟨hlab, hlb⟩, c, Finset.mem_range.mpr hc_lt, hle_b, ?_⟩
          have ht1 := rhoT_tri (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) (2 * d * (lb * N + r_lo - r_h)) (hindex a₁ (by omega)))
            (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) tb.val (le_of_lt tb.isLt))
            (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) (2 * d * (la * N + r_lo - r_h)) (hindex a₁ (by omega)))
          have ht2 := rhoT_tri (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) tb.val (le_of_lt tb.isLt))
            (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) ta.val (le_of_lt ta.isLt))
            (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) (2 * d * (la * N + r_lo - r_h)) (hindex a₁ (by omega)))
          rw [rhoT_symm] at hdb' hcol
          linarith only [ht1, ht2, hda', hdb', hcol]
        rcases lt_or_gt_of_ne hl_ne with hlt | hgt
        · exact hord t₁ t₂ l₁ l₂ hlt hl2_lt hdiv1 hdiv2 hrho_col
        · rw [rhoT_symm] at hrho_col
          exact hord t₂ t₁ l₂ l₁ hgt hl1_lt hdiv2 hdiv1 hrho_col
      · -- Case 4: Different tracks (`a₁ ≠ a₂`)
        right; right; right
        let r_lo := if l₁ = 0 ∨ l₂ = 0 then max r_h (min N (c * r₁)) else min N (c * r₁)
        have hlo1 : min N (c * r₁) ≤ r_lo := by
          dsimp only [r_lo]; split_ifs; exact le_max_right _ _; exact le_rfl
        have hlo2 : r_lo ≤ r := by
          dsimp only [r_lo]; split_ifs with h0
          · refine max_le ?_ (le_trans (min_le_right _ _) hcr_le)
            rcases h0 with h | h; exact hbr1.1 h; exact hbr2.1 h
          · exact le_trans (min_le_right _ _) hcr_le
        have hge1 : r_h ≤ l₁ * N + r_lo := by
          dsimp only [r_lo]; split_ifs with h0
          · exact le_trans (le_max_left _ _) (Nat.le_add_left _ _)
          · have := Nat.le_mul_of_pos_left N (Nat.pos_of_ne_zero (fun h : l₁ = 0 => h0 (Or.inl h))); omega
        have hge2 : r_h ≤ l₂ * N + r_lo := by
          dsimp only [r_lo]; split_ifs with h0
          · exact le_trans (le_max_left _ _) (Nat.le_add_left _ _)
          · have := Nat.le_mul_of_pos_left N (Nat.pos_of_ne_zero (fun h : l₂ = 0 => h0 (Or.inr h))); omega
        have hle1 : l₁ * N + r_lo ≤ j a₁ * N - r_h := le_trans (Nat.add_le_add_left hlo2 _) (le_of_lt hbr1.2)
        have hle2 : l₂ * N + r_lo ≤ j a₂ * N - r_h := le_trans (Nat.add_le_add_left hlo2 _) (le_of_lt hbr2.2)
        have hd1 := hdist_rlo a₁ t₁ l₁ hl1_lt hdiv1 r_lo hlo1 hlo2 hge1 hle1
        have hd2 := hdist_rlo a₂ t₂ l₂ hl2_lt hdiv2 r_lo hlo1 hlo2 hge2 hle2
        refine ⟨a₁, Finset.mem_univ _, a₂, Finset.mem_univ _, ha_eq,
          l₁, Finset.mem_range.mpr hl1_lt, l₂, Finset.mem_range.mpr hl2_lt,
          c, Finset.mem_range.mpr hc_lt, hle1, hle2, ?_⟩
        have ht1 := rhoT_tri (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) (2 * d * (l₁ * N + r_lo - r_h)) (hindex a₁ (by omega)))
          (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) t₁.val (le_of_lt t₁.isLt))
          (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) (2 * d * (l₂ * N + r_lo - r_h)) (hindex a₂ (by omega)))
        have ht2 := rhoT_tri (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) t₁.val (le_of_lt t₁.isLt))
          (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) t₂.val (le_of_lt t₂.isLt))
          (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) (2 * d * (l₂ * N + r_lo - r_h)) (hindex a₂ (by omega)))
        rw [rhoT_symm] at hd1
        linarith only [ht1, ht2, hd1, hrho_col, hd2]

/-! ## Section 3: Main Reference Bad-Contact Bound (`ref_bad_contact_bound`) -/

end
end TothJBE
