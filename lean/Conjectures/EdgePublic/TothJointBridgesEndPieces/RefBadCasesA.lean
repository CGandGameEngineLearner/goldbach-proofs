import Mathlib
import Conjectures.EdgePublic.TothGreenKernelDurationMixture
import Conjectures.EdgePublic.TothJointBridgesEndPieces.TraceCylinder
import Conjectures.EdgePublic.TothJointBridgesEndPieces.PathTraceCylinder
import Conjectures.EdgePublic.TothJointBridgesEndPieces.TwoParticleNash
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RealLoc
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RefBadHelpers

/-!
# Per-Tuple Reference Bad-Contact Case Bounds (§16.5)

Provides `refMassAt`, marginalization helpers (`sum_midBits_erase_one`, `sum_midBits_erase_two`),
1-time / 2-time `midWalk` matrix identities, and the 6 clean per-tuple bounds for fixed
`j ∈ lapTuples A₀ N_ent`:
1. `refMassAt_earlyHit_le`
2. `refMassAt_hitL_le`
3. `refMassAt_hitR_le`
4. `refMassAt_sameMid_le`
5. `refMassAt_diffMid_bulk_le` (when either track is `≥ r_h` rounds from both endpoints)
6. `refMassAt_diffMid_nearEnd_le` (both tracks near Band L or both near Band R, via `TwoParticleNash`)
-/

namespace TothJBE

open scoped Matrix Classical

noncomputable section

/-! ## Section 1: `refMassAt` & Switch-Split Conditional Jump Tail -/

/-- Reference mass of an event `E ωL ωR B` at fixed lap tuple `j`. -/
def refMassAt {d L N : ℕ} [NeZero L] {hd : 0 < d} (β : ℝ)
    (r_h : ℕ) (A₀ : Finset (Tor d L)) (j : ↥A₀ → ℕ)
    (E : EdgeCfg d L N hd → EdgeCfg d L N hd → MidBits d L N r_h A₀ j → Prop) : ℝ :=
  ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
    if E ωL ωR B then edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0

lemma refMassAt_nonneg {d L N : ℕ} [NeZero L] {hd : 0 < d} {β : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (r_h : ℕ) (A₀ : Finset (Tor d L)) (j : ↥A₀ → ℕ)
    (E : EdgeCfg d L N hd → EdgeCfg d L N hd → MidBits d L N r_h A₀ j → Prop) :
    0 ≤ refMassAt β r_h A₀ j E :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by
    split_ifs
    · exact mul_nonneg (mul_nonneg (edgeMass_nonneg hβ hN _) (edgeMass_nonneg hβ hN _))
        (midBitMass_nonneg hβ hN _ _ _ _)
    · exact le_rfl)))

lemma refMassAt_mono {d L N : ℕ} [NeZero L] {hd : 0 < d} {β : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (r_h : ℕ) (A₀ : Finset (Tor d L)) (j : ↥A₀ → ℕ)
    {E₁ E₂ : EdgeCfg d L N hd → EdgeCfg d L N hd → MidBits d L N r_h A₀ j → Prop}
    (h : ∀ ωL ωR B, E₁ ωL ωR B → E₂ ωL ωR B) :
    refMassAt β r_h A₀ j E₁ ≤ refMassAt β r_h A₀ j E₂ := by
  unfold refMassAt
  apply Finset.sum_le_sum; intro ωL _
  apply Finset.sum_le_sum; intro ωR _
  apply Finset.sum_le_sum; intro B _
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h ωL ωR B h1) h2
  · exact mul_nonneg (mul_nonneg (edgeMass_nonneg hβ hN _) (edgeMass_nonneg hβ hN _))
      (midBitMass_nonneg hβ hN _ _ _ _)
  · exact le_rfl

lemma refMassAt_union_le {d L N : ℕ} [NeZero L] {hd : 0 < d} {β : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (r_h : ℕ) (A₀ : Finset (Tor d L)) (j : ↥A₀ → ℕ)
    (E₁ E₂ : EdgeCfg d L N hd → EdgeCfg d L N hd → MidBits d L N r_h A₀ j → Prop) :
    refMassAt β r_h A₀ j (fun ωL ωR B => E₁ ωL ωR B ∨ E₂ ωL ωR B) ≤
      refMassAt β r_h A₀ j E₁ + refMassAt β r_h A₀ j E₂ := by
  unfold refMassAt
  rw [← Finset.sum_add_distrib]; apply Finset.sum_le_sum; intro ωL _
  rw [← Finset.sum_add_distrib]; apply Finset.sum_le_sum; intro ωR _
  rw [← Finset.sum_add_distrib]; apply Finset.sum_le_sum; intro B _
  have hnn : 0 ≤ edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B :=
    mul_nonneg (mul_nonneg (edgeMass_nonneg hβ hN _) (edgeMass_nonneg hβ hN _))
      (midBitMass_nonneg hβ hN _ _ _ _)
  by_cases h1 : E₁ ωL ωR B <;> by_cases h2 : E₂ ωL ωR B <;> simp [h1, h2, hnn]

lemma refMassAt_biUnion_le {d L N : ℕ} [NeZero L] {hd : 0 < d} {β : ℝ} (hβ : 0 < β) (hN : 0 < N)
    {ι : Type*} (S : Finset ι) (r_h : ℕ) (A₀ : Finset (Tor d L)) (j : ↥A₀ → ℕ)
    (E : ι → EdgeCfg d L N hd → EdgeCfg d L N hd → MidBits d L N r_h A₀ j → Prop) :
    refMassAt β r_h A₀ j (fun ωL ωR B => ∃ i ∈ S, E i ωL ωR B) ≤
      ∑ i ∈ S, refMassAt β r_h A₀ j (E i) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
    unfold refMassAt; simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    refine (refMassAt_mono hβ hN r_h A₀ j (fun ωL ωR B ⟨i, hi, hE⟩ => ?_)).trans
      ((refMassAt_union_le hβ hN r_h A₀ j _ _).trans (add_le_add le_rfl ih))
    rcases Finset.mem_insert.mp hi with rfl | hiS
    · exact Or.inl hE
    · exact Or.inr ⟨i, hiS, hE⟩

/-- If two switches `edgeSwOf s₁ x₁ = edgeSwOf s₂ x₂` agree, then `s₁ = s₂` and `rhoT x₁ x₂ ≤ 1`. -/
lemma eq_layer_and_rhoT_le_one_of_edgeSwOf_eq {d L N : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) {s₁ s₂ : Fin (numLayers d N)} {x₁ x₂ : Tor d L}
    (h : edgeSwOf hL hd s₁ x₁ = edgeSwOf hL hd s₂ x₂) :
    s₁ = s₂ ∧ rhoT x₁ x₂ ≤ 1 := by
  have hs : s₁ = s₂ := by
    have h1 := edgeSwOf_layer hL hd s₁ x₁
    have h2 := edgeSwOf_layer hL hd s₂ x₂
    rw [h] at h1; exact h1.symm.trans h2
  subst hs
  refine ⟨rfl, ?_⟩
  have hanc : (if isAnchor (layerM hd s₁) x₁ then x₁ else mate (layerM hd s₁) x₁) =
      (if isAnchor (layerM hd s₁) x₂ then x₂ else mate (layerM hd s₁) x₂) := by
    have hv := congrArg (fun e : EdgeSw d L N hd => e.1.2) h
    by_cases h1 : isAnchor (layerM hd s₁) x₁ <;> by_cases h2 : isAnchor (layerM hd s₁) x₂ <;>
      simpa [edgeSwOf, mate, h1, h2] using hv
  by_cases ha1 : isAnchor (layerM hd s₁) x₁ <;> by_cases ha2 : isAnchor (layerM hd s₁) x₂
  · simp only [ha1, ha2, ite_true] at hanc; rw [hanc, rhoT_self]; norm_num
  · simp only [ha1, ha2, ite_true, Bool.false_eq_true, ite_false] at hanc
    rw [hanc]; exact rhoT_mate_le_one (layerM hd s₁) x₂
  · simp only [ha1, ha2, ite_true, Bool.false_eq_true, ite_false] at hanc
    have hx1 : x₁ = mate (layerM hd s₁) x₂ := by
      have := congrArg (mate (layerM hd s₁)) hanc; rwa [mate_invol hL] at this
    rw [hx1]; exact rhoT_mate_le_one (layerM hd s₁) x₂
  · simp only [ha1, ha2, Bool.false_eq_true, ite_false] at hanc
    have hx1 : x₁ = x₂ := by
      have := congrArg (mate (layerM hd s₁)) hanc
      rwa [mate_invol hL, mate_invol hL] at this
    rw [hx1, rhoT_self]; norm_num

/-- Product-measure conditional jump bound for disjoint switch subsets. -/
lemma edgeProb_disj_seqJumps_gt_le {d L N K₁ K₂ : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N) {β : ℝ} (hβ : 0 < β)
    (P_sw : EdgeSw d L N hd → Prop)
    (seq₁ : Fin K₁ → Fin (numLayers d N)) (seq₂ : Fin K₂ → Fin (numLayers d N))
    (hseq₂_inj : Function.Injective seq₂)
    (h1_in : ∀ (t : Fin K₁) (x : Tor d L), P_sw (edgeSwOf hL hd (seq₁ t) x))
    (h2_out : ∀ (t : Fin K₂) (x : Tor d L), ¬ P_sw (edgeSwOf hL hd (seq₂ t) x))
    (x : Tor d L) (R : ℝ) :
    edgeProb (L := L) (N := N) (hd := hd) β
      (fun ωe => R < (seqJumps hL hd ωe seq₂ (seqWalk hL hd ωe seq₁ x K₁ le_rfl) K₂ le_rfl : ℝ)) ≤
      Real.exp (-(R - (Real.exp 1 - 1) * (K₂ : ℝ) * pEdge β N)) := by
  have hwalk1_dep : ∀ ω₁ ω₂ : EdgeCfg d L N hd, (∀ e, P_sw e → ω₁ e = ω₂ e) →
      seqWalk hL hd ω₁ seq₁ x K₁ le_rfl = seqWalk hL hd ω₂ seq₁ x K₁ le_rfl := by
    intro ω₁ ω₂ hag
    have hgen : ∀ (k : ℕ) (hk : k ≤ K₁),
        seqWalk hL hd ω₁ seq₁ x k hk = seqWalk hL hd ω₂ seq₁ x k hk := by
      intro k hk; induction k with
      | zero => rfl
      | succ k ih =>
        rw [seqWalk, seqWalk, ih (by omega), layerPermE_apply, layerPermE_apply]
        rw [hag _ (h1_in ⟨k, by omega⟩ _)]
    exact hgen K₁ le_rfl
  have hwalk2_dep : ∀ (y : Tor d L) (ω₁ ω₂ : EdgeCfg d L N hd), (∀ e, ¬ P_sw e → ω₁ e = ω₂ e) →
      seqJumps hL hd ω₁ seq₂ y K₂ le_rfl = seqJumps hL hd ω₂ seq₂ y K₂ le_rfl := by
    intro y ω₁ ω₂ hag
    have hgen : ∀ (k : ℕ) (hk : k ≤ K₂),
        seqWalk hL hd ω₁ seq₂ y k hk = seqWalk hL hd ω₂ seq₂ y k hk ∧
        seqJumps hL hd ω₁ seq₂ y k hk = seqJumps hL hd ω₂ seq₂ y k hk := by
      intro k hk; induction k with
      | zero => exact ⟨rfl, rfl⟩
      | succ k ih =>
        obtain ⟨hw, hj⟩ := ih (by omega)
        have hbit := hag _ (h2_out ⟨k, by omega⟩ (seqWalk hL hd ω₁ seq₂ y k (by omega)))
        refine ⟨?_, ?_⟩
        · rw [seqWalk, seqWalk, hw, layerPermE_apply, layerPermE_apply]; rw [← hw, hbit]
        · rw [seqJumps, seqJumps, hj, ← hw, hbit]
    exact (hgen K₂ le_rfl).2
  let Φ : EdgeCfg d L N hd × EdgeCfg d L N hd → EdgeCfg d L N hd × EdgeCfg d L N hd := fun p =>
    (fun e => if P_sw e then p.1 e else p.2 e,
     fun e => if P_sw e then p.2 e else p.1 e)
  have hΦ_invol : ∀ p, Φ (Φ p) = p := fun ⟨ω₁, ω₂⟩ => by
    apply Prod.ext <;> funext e <;> by_cases h : P_sw e <;> simp [Φ, h]
  have hΦ_mass : ∀ p, edgeMass β (Φ p).1 * edgeMass β (Φ p).2 = edgeMass β p.1 * edgeMass β p.2 :=
    fun ⟨ω₁, ω₂⟩ => by
      unfold edgeMass; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro e _; by_cases h : P_sw e <;> simp [Φ, h, mul_comm]
  have hfactor : edgeProb (L := L) (N := N) (hd := hd) β
        (fun ωe => R < (seqJumps hL hd ωe seq₂ (seqWalk hL hd ωe seq₁ x K₁ le_rfl) K₂ le_rfl : ℝ)) =
      ∑ ω₁ : EdgeCfg d L N hd, edgeMass β ω₁ *
        edgeProb (L := L) (N := N) (hd := hd) β
          (fun ω₂ => R < (seqJumps hL hd ω₂ seq₂ (seqWalk hL hd ω₁ seq₁ x K₁ le_rfl) K₂ le_rfl : ℝ)) := by
    unfold edgeProb
    calc ∑ ω₁ : EdgeCfg d L N hd,
            (if R < (seqJumps hL hd ω₁ seq₂ (seqWalk hL hd ω₁ seq₁ x K₁ le_rfl) K₂ le_rfl : ℝ) then
              edgeMass β ω₁ else 0)
        = ∑ p : EdgeCfg d L N hd × EdgeCfg d L N hd,
            if R < (seqJumps hL hd p.1 seq₂ (seqWalk hL hd p.1 seq₁ x K₁ le_rfl) K₂ le_rfl : ℝ) then
              edgeMass β p.1 * edgeMass β p.2 else 0 := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro ω₁ _
          by_cases h : R < (seqJumps hL hd ω₁ seq₂ (seqWalk hL hd ω₁ seq₁ x K₁ le_rfl) K₂ le_rfl : ℝ)
          · simp only [h, ite_true, ← Finset.mul_sum, sum_edgeMass_eq_one (L := L), mul_one]
          · simp [h]
      _ = ∑ p : EdgeCfg d L N hd × EdgeCfg d L N hd,
            if R < (seqJumps hL hd (Φ p).1 seq₂ (seqWalk hL hd (Φ p).1 seq₁ x K₁ le_rfl) K₂ le_rfl : ℝ) then
              edgeMass β (Φ p).1 * edgeMass β (Φ p).2 else 0 :=
          (Finset.sum_bij (fun p _ => Φ p) (fun _ _ => Finset.mem_univ _)
            (fun p₁ _ p₂ _ h => by rw [← hΦ_invol p₁, ← hΦ_invol p₂, h])
            (fun q _ => ⟨Φ q, Finset.mem_univ _, hΦ_invol q⟩) (fun _ _ => rfl)).symm
      _ = ∑ p : EdgeCfg d L N hd × EdgeCfg d L N hd,
            if R < (seqJumps hL hd p.2 seq₂ (seqWalk hL hd p.1 seq₁ x K₁ le_rfl) K₂ le_rfl : ℝ) then
              edgeMass β p.1 * edgeMass β p.2 else 0 := by
          apply Finset.sum_congr rfl; intro ⟨ω₁, ω₂⟩ _
          rw [hΦ_mass]
          have hw1 : seqWalk hL hd (Φ (ω₁, ω₂)).1 seq₁ x K₁ le_rfl = seqWalk hL hd ω₁ seq₁ x K₁ le_rfl :=
            hwalk1_dep _ _ (fun e he => by simp [Φ, he])
          have hj2 : seqJumps hL hd (Φ (ω₁, ω₂)).1 seq₂ (seqWalk hL hd ω₁ seq₁ x K₁ le_rfl) K₂ le_rfl =
              seqJumps hL hd ω₂ seq₂ (seqWalk hL hd ω₁ seq₁ x K₁ le_rfl) K₂ le_rfl :=
            hwalk2_dep _ _ _ (fun e he => by simp [Φ, he])
          rw [hw1, hj2]
      _ = ∑ ω₁ : EdgeCfg d L N hd, edgeMass β ω₁ *
            ∑ ω₂ : EdgeCfg d L N hd,
              if R < (seqJumps hL hd ω₂ seq₂ (seqWalk hL hd ω₁ seq₁ x K₁ le_rfl) K₂ le_rfl : ℝ) then
                edgeMass β ω₂ else 0 := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro ω₁ _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω₂ _; split_ifs <;> ring
  rw [hfactor]
  have hinner : ∀ ω₁ : EdgeCfg d L N hd,
      edgeProb (L := L) (N := N) (hd := hd) β
        (fun ω₂ => R < (seqJumps hL hd ω₂ seq₂ (seqWalk hL hd ω₁ seq₁ x K₁ le_rfl) K₂ le_rfl : ℝ)) ≤
      Real.exp (-(R - (Real.exp 1 - 1) * (K₂ : ℝ) * pEdge β N)) := by
    intro ω₁
    have hch := edgeProb_seqJumps_ge_le hL hd hβ hN hseq₂_inj
      (seqWalk hL hd ω₁ seq₁ x K₁ le_rfl) K₂ le_rfl (lam := 1) (R := R) zero_le_one
    refine (edgeProb_mono hβ hN (fun ω₂ h => le_of_lt h)).trans (hch.trans_eq ?_)
    congr 1; ring
  calc ∑ ω₁ : EdgeCfg d L N hd, edgeMass β ω₁ * _
      ≤ ∑ ω₁ : EdgeCfg d L N hd, edgeMass β ω₁ *
          Real.exp (-(R - (Real.exp 1 - 1) * (K₂ : ℝ) * pEdge β N)) :=
        Finset.sum_le_sum (fun ω₁ _ => mul_le_mul_of_nonneg_left (hinner ω₁) (edgeMass_nonneg hβ hN ω₁))
    _ = Real.exp (-(R - (Real.exp 1 - 1) * (K₂ : ℝ) * pEdge β N)) := by
        rw [← Finset.sum_mul, sum_edgeMass_eq_one (L := L), one_mul]

/-! ## Section 2: `MidBits` Marginalization & 1-Time / 2-Time `midWalk` Matrix Formulas -/

/-- Factor out all `b ≠ a₀` tracks of `MidBits` under `MatchEnd`. -/
lemma sum_midBits_erase_one {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) {r_h : ℕ} (hr1 : 1 ≤ r_h) (hrN : r_h < N)
    (A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L)
    (j : ↥A₀ → ℕ) (ωL ωR : EdgeCfg d L N hd) (a₀ : ↥A₀)
    (g : (Fin (midLen d N r_h (j a₀)) → Bool) → ℝ) :
    (∑ B : MidBits d L N r_h A₀ j,
      (if ∀ b : ↥A₀, b ≠ a₀ →
          midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL b.1) (B b) (midLen d N r_h (j b)) le_rfl =
            vEnd hL hd hN r_h hr1 (le_of_lt hrN) ωR (φ₀ b.1) then
        midBitMass β r_h A₀ j B * g (B a₀) else 0)) =
    (∏ b ∈ Finset.univ.erase a₀,
      rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j b))
        (vEnd hL hd hN r_h hr1 (le_of_lt hrN) ωR (φ₀ b.1)) (uEnd hL hd hN r_h ωL b.1)) *
    (∑ b₀ : Fin (midLen d N r_h (j a₀)) → Bool, singleMidMass β N b₀ * g b₀) := by
  let F : (b : ↥A₀) → (Fin (midLen d N r_h (j b)) → Bool) → ℝ := fun b x =>
    if h : b = a₀ then
      singleMidMass β N x * g (h ▸ x)
    else
      if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL b.1) x (midLen d N r_h (j b)) le_rfl =
          vEnd hL hd hN r_h hr1 (le_of_lt hrN) ωR (φ₀ b.1) then singleMidMass β N x else 0
  have hrew : ∀ B : MidBits d L N r_h A₀ j,
      (if ∀ b : ↥A₀, b ≠ a₀ →
          midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL b.1) (B b) (midLen d N r_h (j b)) le_rfl =
            vEnd hL hd hN r_h hr1 (le_of_lt hrN) ωR (φ₀ b.1) then
        midBitMass β r_h A₀ j B * g (B a₀) else 0) =
      ∏ b : ↥A₀, F b (B b) := by
    intro B
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀)]
    have ha0 : F a₀ (B a₀) = singleMidMass β N (B a₀) * g (B a₀) := by simp [F]
    rw [ha0]
    by_cases hall : ∀ b : ↥A₀, b ≠ a₀ →
        midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL b.1) (B b) (midLen d N r_h (j b)) le_rfl =
          vEnd hL hd hN r_h hr1 (le_of_lt hrN) ωR (φ₀ b.1)
    · rw [ite_eq_left hall]
      unfold midBitMass
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀)]
      have hprod : ∏ b ∈ Finset.univ.erase a₀, F b (B b) =
          ∏ b ∈ Finset.univ.erase a₀, singleMidMass β N (B b) := by
        apply Finset.prod_congr rfl; intro b hb
        have hne : b ≠ a₀ := (Finset.mem_erase.mp hb).1
        simp [F, hne, hall b hne]
      rw [hprod]; ring
    · rw [ite_eq_right hall]
      push Not at hall; obtain ⟨b₁, hb1ne, hb1fail⟩ := hall
      have h0 : ∏ b ∈ Finset.univ.erase a₀, F b (B b) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hb1ne, Finset.mem_univ _⟩) (by simp [F, hb1ne, hb1fail])
      rw [h0, mul_zero]
  simp_rw [hrew]
  rw [← Fintype.prod_sum F, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀), mul_comm]
  congr 1
  · apply Finset.prod_congr rfl; intro b hb
    have hne : b ≠ a₀ := (Finset.mem_erase.mp hb).1
    simp_rw [F, dif_neg hne]
    exact sum_singleMidMass_eq_rwSegMat hL hd hN β hrN _ _ _
  · apply Finset.sum_congr rfl; intro b₀ _; simp [F]

/-- Factor out all `b ∉ {a₁, a₂}` tracks of `MidBits` under `MatchEnd` (for `a₁ ≠ a₂`). -/
lemma sum_midBits_erase_two {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) {r_h : ℕ} (hr1 : 1 ≤ r_h) (hrN : r_h < N)
    (A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L)
    (j : ↥A₀ → ℕ) (ωL ωR : EdgeCfg d L N hd) {a₁ a₂ : ↥A₀} (hne : a₁ ≠ a₂)
    (g : (Fin (midLen d N r_h (j a₁)) → Bool) → (Fin (midLen d N r_h (j a₂)) → Bool) → ℝ) :
    (∑ B : MidBits d L N r_h A₀ j,
      (if ∀ b : ↥A₀, b ≠ a₁ → b ≠ a₂ →
          midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL b.1) (B b) (midLen d N r_h (j b)) le_rfl =
            vEnd hL hd hN r_h hr1 (le_of_lt hrN) ωR (φ₀ b.1) then
        midBitMass β r_h A₀ j B * g (B a₁) (B a₂) else 0)) =
    (∏ b ∈ (Finset.univ.erase a₁).erase a₂,
      rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j b))
        (vEnd hL hd hN r_h hr1 (le_of_lt hrN) ωR (φ₀ b.1)) (uEnd hL hd hN r_h ωL b.1)) *
    (∑ b₁ : Fin (midLen d N r_h (j a₁)) → Bool, ∑ b₂ : Fin (midLen d N r_h (j a₂)) → Bool,
      singleMidMass β N b₁ * singleMidMass β N b₂ * g b₁ b₂) := by
  let S_rest : Finset ↥A₀ := (Finset.univ.erase a₁).erase a₂
  let RestType := (b : ↥S_rest) → (Fin (midLen d N r_h (j b.1)) → Bool)
  let eSplit : MidBits d L N r_h A₀ j ≃
      (Fin (midLen d N r_h (j a₁)) → Bool) × (Fin (midLen d N r_h (j a₂)) → Bool) × RestType :=
    { toFun := fun B => (B a₁, B a₂, fun b => B b.1)
      invFun := fun p b =>
        if h1 : b = a₁ then h1 ▸ p.1
        else if h2 : b = a₂ then h2 ▸ p.2.1
        else p.2.2 ⟨b, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩⟩
      left_inv := fun B => by
        funext b; by_cases h1 : b = a₁
        · subst h1; simp
        · by_cases h2 : b = a₂
          · subst h2; simp [h1]
          · simp [h1, h2]
      right_inv := fun ⟨b₁, b₂, br⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp
        · simp [hne.symm]
        · funext ⟨b, hb⟩
          have h2 : b ≠ a₂ := (Finset.mem_erase.mp hb).1
          have h1 : b ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
          simp [h1, h2] }
  rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hterm : ∀ b₁ b₂ br,
      (if ∀ b : ↥A₀, b ≠ a₁ → b ≠ a₂ →
          midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL b.1) (eSplit.symm (b₁, b₂, br) b)
              (midLen d N r_h (j b)) le_rfl =
            vEnd hL hd hN r_h hr1 (le_of_lt hrN) ωR (φ₀ b.1) then
        midBitMass β r_h A₀ j (eSplit.symm (b₁, b₂, br)) *
          g (eSplit.symm (b₁, b₂, br) a₁) (eSplit.symm (b₁, b₂, br) a₂) else 0) =
      (singleMidMass β N b₁ * singleMidMass β N b₂ * g b₁ b₂) *
      ∏ b : ↥S_rest,
        if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL b.1.1) (br b) (midLen d N r_h (j b.1)) le_rfl =
            vEnd hL hd hN r_h hr1 (le_of_lt hrN) ωR (φ₀ b.1.1) then singleMidMass β N (br b) else 0 := by
    intro b₁ b₂ br
    have ha1 : eSplit.symm (b₁, b₂, br) a₁ = b₁ := by simp [eSplit]
    have ha2 : eSplit.symm (b₁, b₂, br) a₂ = b₂ := by simp [eSplit, hne.symm]
    have hmass : midBitMass β r_h A₀ j (eSplit.symm (b₁, b₂, br)) =
        singleMidMass β N b₁ * singleMidMass β N b₂ * ∏ b : ↥S_rest, singleMidMass β N (br b) := by
      unfold midBitMass
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₁)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase a₁) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
      rw [ha1, ha2, ← Finset.prod_coe_sort S_rest]
      have hpr : ∏ b : ↥S_rest, singleMidMass β N (eSplit.symm (b₁, b₂, br) b.1) =
          ∏ b : ↥S_rest, singleMidMass β N (br b) := by
        apply Finset.prod_congr rfl; intro ⟨b, hb⟩ _
        have h2 : b ≠ a₂ := (Finset.mem_erase.mp hb).1
        have h1 : b ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
        simp [eSplit, h1, h2]
      rw [hpr]; ring
    rw [ha1, ha2, hmass]
    by_cases hall : ∀ b : ↥S_rest,
        midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL b.1.1) (br b) (midLen d N r_h (j b.1)) le_rfl =
          vEnd hL hd hN r_h hr1 (le_of_lt hrN) ωR (φ₀ b.1.1)
    · have hall' : ∀ b : ↥A₀, b ≠ a₁ → b ≠ a₂ →
          midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL b.1) (eSplit.symm (b₁, b₂, br) b)
              (midLen d N r_h (j b)) le_rfl =
            vEnd hL hd hN r_h hr1 (le_of_lt hrN) ωR (φ₀ b.1) := by
        intro b h1 h2
        have hb : b ∈ S_rest := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩
        have heq : eSplit.symm (b₁, b₂, br) b = br ⟨b, hb⟩ := by simp [eSplit, h1, h2]
        rw [heq]; exact hall ⟨b, hb⟩
      rw [ite_eq_left hall']
      have hpr : (∏ b : ↥S_rest,
          if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL b.1.1) (br b) (midLen d N r_h (j b.1)) le_rfl =
              vEnd hL hd hN r_h hr1 (le_of_lt hrN) ωR (φ₀ b.1.1) then singleMidMass β N (br b) else 0) =
          ∏ b : ↥S_rest, singleMidMass β N (br b) :=
        Finset.prod_congr rfl (fun b _ => by simp [hall b])
      rw [hpr]; ring
    · have hnot' : ¬ ∀ b : ↥A₀, b ≠ a₁ → b ≠ a₂ →
          midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL b.1) (eSplit.symm (b₁, b₂, br) b)
              (midLen d N r_h (j b)) le_rfl =
            vEnd hL hd hN r_h hr1 (le_of_lt hrN) ωR (φ₀ b.1) := by
        intro h; apply hall; intro ⟨b, hb⟩
        have h2 : b ≠ a₂ := (Finset.mem_erase.mp hb).1
        have h1 : b ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
        have heq : eSplit.symm (b₁, b₂, br) b = br ⟨b, hb⟩ := by simp [eSplit, h1, h2]
        simpa [heq] using h b h1 h2
      push Not at hall; obtain ⟨b₀, hb0⟩ := hall
      have h0 : (∏ b : ↥S_rest,
          if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL b.1.1) (br b) (midLen d N r_h (j b.1)) le_rfl =
              vEnd hL hd hN r_h hr1 (le_of_lt hrN) ωR (φ₀ b.1.1) then singleMidMass β N (br b) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ b₀) (by simp [hb0])
      rw [ite_eq_right hnot', h0]; ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, mul_comm _ (∑ br : RestType, _)]
  congr 1
  rw [← Fintype.prod_sum (fun b : ↥S_rest => fun bits : Fin (midLen d N r_h (j b.1)) → Bool =>
    if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL b.1.1) bits (midLen d N r_h (j b.1)) le_rfl =
        vEnd hL hd hN r_h hr1 (le_of_lt hrN) ωR (φ₀ b.1.1) then singleMidMass β N bits else 0),
    ← Finset.prod_coe_sort S_rest]
  apply Finset.prod_congr rfl; intro b _
  exact sum_singleMidMass_eq_rwSegMat hL hd hN β hrN _ _ _

/-- Single intermediate-time exact matrix product for `midWalk`. -/
lemma sum_singleMidMass_one_mid_eq {d L N M : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N) (β : ℝ) (r_h : ℕ)
    {m : ℕ} (hm : m ≤ M) (u z v : Tor d L) :
    (∑ b : Fin M → Bool,
      if midWalk hL hd hN r_h u b m hm = z ∧ midWalk hL hd hN r_h u b M le_rfl = v then
        singleMidMass β N b else 0) =
    rwSegMat (L := L) hd β (midLayer hd hN r_h 0) m z u *
    rwSegMat (L := L) hd β (midLayer hd hN r_h m) (M - m) v z := by
  let mv : Fin 3 → ℕ := ![0, m, M]
  let wv : Fin 3 → Tor d L := ![u, z, v]
  have hmv0 : mv 0 = 0 := rfl
  have hmv_mono : Monotone mv := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [mv] at hab ⊢ <;> omega
  have hmt := sum_singleMidMass_multitime_eq_prod_rwSegMat hL hd hN β r_h mv hmv0 hmv_mono wv
  have hlast : mv (Fin.last 2) = M := rfl
  rw [Fin.prod_univ_two] at hmt
  simp [mv, wv, Fin.forall_fin_succ, and_assoc, mul_assoc] at hmt
  refine Eq.trans ?_ hmt
  apply Finset.sum_congr rfl; intro bits _
  exact (ite_eq_ite _ _ _).mpr trivial

/-- Two intermediate-time exact matrix product for `midWalk`. -/
lemma sum_singleMidMass_two_mid_eq {d L N M : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N) (β : ℝ) (r_h : ℕ)
    {m₁ m₂ : ℕ} (h12 : m₁ ≤ m₂) (hm₂ : m₂ ≤ M) (u w₁ w₂ v : Tor d L) :
    (∑ b : Fin M → Bool,
      if midWalk hL hd hN r_h u b m₁ (h12.trans hm₂) = w₁ ∧
         midWalk hL hd hN r_h u b m₂ hm₂ = w₂ ∧
         midWalk hL hd hN r_h u b M le_rfl = v then
        singleMidMass β N b else 0) =
    rwSegMat (L := L) hd β (midLayer hd hN r_h 0) m₁ w₁ u *
    rwSegMat (L := L) hd β (midLayer hd hN r_h m₁) (m₂ - m₁) w₂ w₁ *
    rwSegMat (L := L) hd β (midLayer hd hN r_h m₂) (M - m₂) v w₂ := by
  let mv : Fin 4 → ℕ := ![0, m₁, m₂, M]
  let wv : Fin 4 → Tor d L := ![u, w₁, w₂, v]
  have hmv0 : mv 0 = 0 := rfl
  have hmv_mono : Monotone mv := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [mv] at hab ⊢ <;> omega
  have hmt := sum_singleMidMass_multitime_eq_prod_rwSegMat hL hd hN β r_h mv hmv0 hmv_mono wv
  rw [Fin.prod_univ_three] at hmt
  simp [mv, wv, Fin.forall_fin_succ, and_assoc, mul_assoc] at hmt
  try simp only [mul_assoc]
  refine Eq.trans ?_ hmt
  apply Finset.sum_congr rfl; intro bits _
  exact (ite_eq_ite _ _ _).mpr trivial

/-! ## Section 3: The 6 Clean Per-`j` Case Bounds -/

/-- Helper: product of `rwSegMat (midLen (j b))` over any `S ⊆ Finset.univ` bounded by
`(2 * 2^s)^m * ∏ b ∈ S, (j b * β)^(-s)`. -/
lemma prod_rwSegMat_subset_le {d m L N : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ8 : 8 ≤ β) {r_h N_ent : ℕ} (hr1 : 1 ≤ r_h) (h4rh : 4 * r_h ≤ N)
    (hKer : ∀ (s₀ : Fin (numLayers d N)), s₀.val % (2 * d) = 0 →
      ∀ (M : ℕ), 1 ≤ (M : ℝ) * (β / (N : ℝ)) → (M : ℝ) * (β / (N : ℝ)) ≤ (N_ent : ℝ) * β →
      ∀ v u : Tor d L, rwSegMat (L := L) hd β s₀ (2 * d * M) v u ≤
        2 * ((M : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2)))
    (A₀ : Finset (Tor d L)) (hAm : A₀.card ≤ m) (φ₀ : Tor d L → Tor d L)
    {j : ↥A₀ → ℕ} (hj : j ∈ lapTuples A₀ N_ent)
    (ωL ωR : EdgeCfg d L N hd) (S : Finset ↥A₀) :
    (∏ b ∈ S, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j b))
        (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ b.1)) (uEnd hL hd hN r_h ωL b.1)) ≤
      (2 * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ m * ∏ b ∈ S, ((j b : ℝ) * β) ^ (-((d : ℝ) / 2)) := by
  have hβpos : 0 < β := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hs0 : (midLayer hd hN r_h 0).val % (2 * d) = 0 := by
    dsimp only [midLayer]
    rw [Nat.add_zero, Nat.mod_eq_of_lt (show 2 * d * r_h < numLayers d N from Nat.mul_lt_mul_of_pos_left (show r_h < N by omega) (by positivity))]
    exact Nat.mul_mod_right _ _
  have hfactor : ∀ b ∈ S,
      rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j b))
        (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ b.1)) (uEnd hL hd hN r_h ωL b.1) ≤
      (2 * (2 : ℝ) ^ ((d : ℝ) / 2)) * ((j b : ℝ) * β) ^ (-((d : ℝ) / 2)) := by
    intro b _
    have hjb1 : 1 ≤ j b := ((mem_lapTuples.mp hj).1 b).1
    have hjbN : j b ≤ N_ent := ((mem_lapTuples.mp hj).1 b).2
    have hlen : midLen d N r_h (j b) = 2 * d * (j b * N - 2 * r_h) :=
      midLen_eq_rounds hjb1 (by omega)
    rw [hlen]
    set M := j b * N - 2 * r_h
    have h2rh_le : 2 * r_h ≤ j b * N := by nlinarith
    have hM_ge : (j b : ℝ) * β / 2 ≤ (M : ℝ) * (β / (N : ℝ)) := by
      have h1 : ((j b * N : ℕ) : ℝ) - (2 * r_h : ℝ) = (M : ℝ) := by
        dsimp only [M]; rw [Nat.cast_sub h2rh_le]; push_cast; ring
      have h2 : (4 * r_h : ℝ) ≤ (N : ℝ) := by exact_mod_cast h4rh
      have h3 : (1 : ℝ) ≤ (j b : ℝ) := by exact_mod_cast hjb1
      rw [← h1, Nat.cast_mul]
      have hnum : (j b : ℝ) * (N : ℝ) / 2 ≤ (j b : ℝ) * (N : ℝ) - 2 * (r_h : ℝ) := by nlinarith
      calc (j b : ℝ) * β / 2 = ((j b : ℝ) * (N : ℝ) / 2) * (β / (N : ℝ)) := by field_simp [hNpos.ne']
        _ ≤ ((j b : ℝ) * (N : ℝ) - 2 * (r_h : ℝ)) * (β / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
    have ht1 : 1 ≤ (M : ℝ) * (β / (N : ℝ)) := by
      have h3 : (1 : ℝ) ≤ (j b : ℝ) := by exact_mod_cast hjb1
      linarith [show (4 : ℝ) ≤ (j b : ℝ) * β / 2 by nlinarith]
    have ht_max : (M : ℝ) * (β / (N : ℝ)) ≤ (N_ent : ℝ) * β := by
      have hle : M ≤ N_ent * N := le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_right N hjbN)
      have hleR : (M : ℝ) ≤ (N_ent : ℝ) * (N : ℝ) := by exact_mod_cast hle
      calc (M : ℝ) * (β / (N : ℝ)) ≤ ((N_ent : ℝ) * (N : ℝ)) * (β / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hleR (by positivity)
        _ = (N_ent : ℝ) * β := by field_simp [hNpos.ne']
    refine (hKer _ hs0 M ht1 ht_max _ _).trans ?_
    have hjb_pos : (0 : ℝ) < (j b : ℝ) * β := by
      have : (1 : ℝ) ≤ (j b : ℝ) := (by exact_mod_cast hjb1); positivity
    have hpow := Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < (j b : ℝ) * β / 2 by positivity)
      hM_ge (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2))
    rw [Real.div_rpow hjb_pos.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv _ ((2 : ℝ) ^ (-((d : ℝ) / 2))),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, mul_comm _ ((2 : ℝ) ^ ((d : ℝ) / 2))] at hpow
    calc 2 * ((M : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2))
        ≤ 2 * ((2 : ℝ) ^ ((d : ℝ) / 2) * ((j b : ℝ) * β) ^ (-((d : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ = (2 * (2 : ℝ) ^ ((d : ℝ) / 2)) * ((j b : ℝ) * β) ^ (-((d : ℝ) / 2)) := by ring
  have hprod := Finset.prod_le_prod₀ (fun b _ => rwSegMat_nonneg hd hN hβpos _ _ _ _) hfactor
  rw [Finset.prod_mul_distrib, Finset.prod_const] at hprod
  refine hprod.trans ?_
  have hC1 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ ((d : ℝ) / 2) := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by positivity)
    linarith
  have hScard : S.card ≤ m := le_trans (Finset.card_le_univ S) (by simpa using hAm)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1 hScard)
    (Finset.prod_nonneg (fun b _ => Real.rpow_nonneg (by positivity) _))

/-- Helper: single-track round-aligned 1-midpoint bound for `refMassAt`. -/
lemma refMassAt_single_mid_target_le {d m L N : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ8 : 8 ≤ β) {r_h N_ent : ℕ} (hr1 : 1 ≤ r_h) (h4rh : 4 * r_h ≤ N)
    (hKer : ∀ (s₀ : Fin (numLayers d N)), s₀.val % (2 * d) = 0 →
      ∀ (M : ℕ), 1 ≤ (M : ℝ) * (β / (N : ℝ)) → (M : ℝ) * (β / (N : ℝ)) ≤ (N_ent : ℝ) * β →
      ∀ v u : Tor d L, rwSegMat (L := L) hd β s₀ (2 * d * M) v u ≤
        2 * ((M : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2)))
    (A₀ : Finset (Tor d L)) (hAm : A₀.card ≤ m) (φ₀ : Tor d L → Tor d L)
    {j : ↥A₀ → ℕ} (hj : j ∈ lapTuples A₀ N_ent)
    (a₀ : ↥A₀) (m_r : ℕ) (hm_le : m_r ≤ j a₀ * N - 2 * r_h)
    (zFun : EdgeCfg d L N hd → EdgeCfg d L N hd → Tor d L)
    {B_prod : ℝ} (hBp_nn : 0 ≤ B_prod)
    (hMid_le : ∀ ωL ωR,
      rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m_r) (zFun ωL ωR) (uEnd hL hd hN r_h ωL a₀.1) *
      rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m_r)) (midLen d N r_h (j a₀) - 2 * d * m_r)
        (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₀.1)) (zFun ωL ωR) ≤
      B_prod * ((j a₀ : ℝ) * β) ^ (-((d : ℝ) / 2))) :
    have hm_step : 2 * d * m_r ≤ midLen d N r_h (j a₀) := by
      rw [midLen_eq_rounds ((mem_lapTuples.mp hj).1 a₀).1 (by omega)]
      exact Nat.mul_le_mul_left _ hm_le
    refMassAt β r_h A₀ j (fun ωL ωR B =>
        MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
        midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m_r) hm_step = zFun ωL ωR) ≤
      (2 * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ m * B_prod * ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-((d : ℝ) / 2)) := by
  intro hm_step
  have hβpos : 0 < β := by linarith
  have hinner : ∀ ωL ωR : EdgeCfg d L N hd,
      (∑ B : MidBits d L N r_h A₀ j,
        if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
           midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m_r) hm_step = zFun ωL ωR then
          midBitMass β r_h A₀ j B else 0) ≤
      (2 * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ m * B_prod * ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-((d : ℝ) / 2)) := by
    intro ωL ωR
    let g : (Fin (midLen d N r_h (j a₀)) → Bool) → ℝ := fun b₀ =>
      if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) b₀ (2 * d * m_r) hm_step = zFun ωL ωR ∧
         midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) b₀ (midLen d N r_h (j a₀)) le_rfl =
           vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₀.1) then 1 else 0
    have hrew : (∑ B : MidBits d L N r_h A₀ j,
          if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
             midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m_r) hm_step = zFun ωL ωR then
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
      · have hiff : (MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
            midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m_r) hm_step = zFun ωL ωR) ↔
            (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m_r) hm_step = zFun ωL ωR ∧
             midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (midLen d N r_h (j a₀)) le_rfl =
               vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₀.1)) := by
          constructor
          · rintro ⟨hm, hz⟩; exact ⟨hz, hm a₀⟩
          · rintro ⟨hz, ha⟩; refine ⟨fun b => ?_, hz⟩
            by_cases hba : b = a₀
            · subst hba; exact ha
            · exact hrest b hba
        rw [ite_eq_left hrest]; dsimp only [g]
        by_cases hcond : midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m_r) hm_step = zFun ωL ωR ∧
            midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (midLen d N r_h (j a₀)) le_rfl =
              vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₀.1)
        · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond, mul_one]
        · have hnot : ¬ (MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
              midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m_r) hm_step = zFun ωL ωR) :=
            fun h => hcond (hiff.mp h)
          rw [ite_eq_right hnot, ite_eq_right hcond, mul_zero]
      · have hnot : ¬ (MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
            midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m_r) hm_step = zFun ωL ωR) :=
          fun h => hrest (fun b _ => h.1 b)
        rw [ite_eq_right hrest, ite_eq_right hnot]
    rw [hrew, sum_midBits_erase_one hL hd hN β hr1 (by omega) A₀ φ₀ j ωL ωR a₀ g]
    have hg_sum : (∑ b₀ : Fin (midLen d N r_h (j a₀)) → Bool, singleMidMass β N b₀ * g b₀) =
        rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m_r) (zFun ωL ωR) (uEnd hL hd hN r_h ωL a₀.1) *
        rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m_r)) (midLen d N r_h (j a₀) - 2 * d * m_r)
          (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₀.1)) (zFun ωL ωR) := by
      rw [← sum_singleMidMass_one_mid_eq hL hd hN β r_h hm_step]
      apply Finset.sum_congr rfl; intro b₀ _; dsimp only [g]; split_ifs <;> ring
    rw [hg_sum]
    have hprod_le := prod_rwSegMat_subset_le hL hd hN hβ8 hr1 h4rh hKer A₀ hAm φ₀ hj ωL ωR (Finset.univ.erase a₀)
    have hmid_nn : 0 ≤ rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m_r) (zFun ωL ωR) (uEnd hL hd hN r_h ωL a₀.1) *
        rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m_r)) (midLen d N r_h (j a₀) - 2 * d * m_r)
          (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₀.1)) (zFun ωL ωR) :=
      mul_nonneg (rwSegMat_nonneg hd hN hβpos _ _ _ _) (rwSegMat_nonneg hd hN hβpos _ _ _ _)
    calc _ ≤ ((2 * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ m * ∏ b ∈ Finset.univ.erase a₀, ((j b : ℝ) * β) ^ (-((d : ℝ) / 2))) *
              (B_prod * ((j a₀ : ℝ) * β) ^ (-((d : ℝ) / 2))) :=
            mul_le_mul hprod_le (hMid_le ωL ωR) hmid_nn (by positivity)
      _ = (2 * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ m * B_prod *
            (((j a₀ : ℝ) * β) ^ (-((d : ℝ) / 2)) * ∏ b ∈ Finset.univ.erase a₀, ((j b : ℝ) * β) ^ (-((d : ℝ) / 2))) := by ring
      _ = (2 * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ m * B_prod * ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-((d : ℝ) / 2)) := by
            rw [← Finset.mul_prod_erase Finset.univ (fun b : ↥A₀ => ((j b : ℝ) * β) ^ (-((d : ℝ) / 2))) (Finset.mem_univ a₀)]
  unfold refMassAt
  have hpull : ∀ ωL ωR : EdgeCfg d L N hd,
      (∑ B : MidBits d L N r_h A₀ j,
        if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
           midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m_r) hm_step = zFun ωL ωR then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) =
      edgeMass β ωL * edgeMass β ωR *
        ∑ B : MidBits d L N r_h A₀ j,
          if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
             midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m_r) hm_step = zFun ωL ωR then
            midBitMass β r_h A₀ j B else 0 := by
    intro ωL ωR; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro B _; split_ifs <;> ring
  refine (Finset.sum_congr rfl (fun ωL _ => Finset.sum_congr rfl (fun ωR _ =>
    Eq.trans ?_ (hpull ωL ωR)))).le.trans ?_
  · apply Finset.sum_congr rfl; intro B _
    exact (ite_eq_ite _ _ _).mpr trivial
  calc ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, edgeMass β ωL * edgeMass β ωR * _
      ≤ ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, edgeMass β ωL * edgeMass β ωR *
          ((2 * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ m * B_prod * ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-((d : ℝ) / 2))) :=
        Finset.sum_le_sum (fun ωL _ => Finset.sum_le_sum (fun ωR _ =>
          mul_le_mul_of_nonneg_left (hinner ωL ωR) (mul_nonneg (edgeMass_nonneg hβpos hN ωL) (edgeMass_nonneg hβpos hN ωR))))
    _ = (2 * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ m * B_prod * ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-((d : ℝ) / 2)) := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum, sum_edgeMass_eq_one (d := d) (L := L)
          (N := N) (hd := hd) β, mul_one, one_mul]

set_option maxHeartbeats 600000 in
/-- Bound 1 (Early seam hit): `refMassAt (MatchEnd ∧ ¬ ∀ a, midNoEarlyHit a)`. -/
theorem refMassAt_earlyHit_le {d m L N : ℕ} [NeZero L]
    (hd3 : 3 ≤ d) (hL : Even L) (hN : 0 < N)
    {β : ℝ} (hβ8 : 8 ≤ β) {r_h N_ent : ℕ} (hr1 : 1 ≤ r_h) (h4rh : 4 * r_h ≤ N)
    (hKer : ∀ (s₀ : Fin (numLayers d N)), s₀.val % (2 * d) = 0 →
      ∀ (M : ℕ), 1 ≤ (M : ℝ) * (β / (N : ℝ)) → (M : ℝ) * (β / (N : ℝ)) ≤ (N_ent : ℝ) * β →
      ∀ v u : Tor d L, rwSegMat (L := L) (by omega) β s₀ (2 * d * M) v u ≤
        2 * ((M : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2)))
    (T₀ A₀ : Finset (Tor d L)) (hTm : T₀.card ≤ m) (hAT : A₀ ⊆ T₀) (φ₀ : Tor d L → Tor d L)
    {j : ↥A₀ → ℕ} (hj : j ∈ lapTuples A₀ N_ent) :
    let hd : 0 < d := by omega
    let s : ℝ := (d : ℝ) / 2
    let Z : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s)
    refMassAt β r_h A₀ j (fun ωL ωR B =>
        MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
        ¬ ∀ a : ↥A₀, midNoEarlyHit hL hd hN r_h (by omega) T₀ (uEnd hL hd hN r_h ωL a.1) (j a) (B a)) ≤
      (2 * (2 : ℝ) ^ s) ^ m * (m : ℝ) ^ 2 * 4 * (2 : ℝ) ^ (3 * s + 1) * Z * β ^ (-s) *
        ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) := by
  have hd : 0 < d := by omega
  let s : ℝ := (d : ℝ) / 2
  have hs1 : 1 < s := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    dsimp only [s]; linarith
  let Z : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s)
  have hZ_nn : 0 ≤ Z := tsum_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
  have hβpos : 0 < β := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hAm : A₀.card ≤ m := (Finset.card_le_card hAT).trans hTm
  -- Union bound over `a₀ : ↥A₀`, `l ∈ Ico 1 (j a₀)`, `z ∈ T₀`:
  have hinc : ∀ ωL ωR B,
      (MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
       ¬ ∀ a : ↥A₀, midNoEarlyHit hL hd hN r_h (by omega) T₀ (uEnd hL hd hN r_h ωL a.1) (j a) (B a)) →
      ∃ a₀ ∈ (Finset.univ : Finset ↥A₀), ∃ l ∈ Finset.Ico 1 (j a₀), ∃ z ∈ T₀,
        MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
        ∃ hk, midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * (l * N - r_h)) hk = z := by
    intro ωL ωR B ⟨hM, hnot⟩
    unfold midNoEarlyHit at hnot; push Not at hnot
    obtain ⟨a₀, l, hlpos, hlj, hzT⟩ := hnot
    refine ⟨a₀, Finset.mem_univ _, l, Finset.mem_Ico.mpr ⟨hlpos, hlj⟩, _, hzT, hM, ?_⟩
    have hstep_eq : l * numLayers d N - 2 * d * r_h = 2 * d * (l * N - r_h) := by
      unfold numLayers; rw [Nat.mul_sub_left_distrib]; ring_nf
    have hm : 2 * d * (l * N - r_h) ≤ midLen d N r_h (j a₀) := by
      rw [midLen_eq_rounds ((mem_lapTuples.mp hj).1 a₀).1 (by omega)]
      have hmul := Nat.mul_le_mul_right N hlj
      rw [Nat.succ_mul] at hmul
      exact Nat.mul_le_mul_left _ (by omega)
    refine ⟨hm, ?_⟩
    congr 1; exact hstep_eq.symm
  refine (refMassAt_mono hβpos hN r_h A₀ j hinc).trans ?_
  refine (refMassAt_biUnion_le hβpos hN Finset.univ r_h A₀ j _).trans ?_
  have hper_a : ∀ a₀ : ↥A₀,
      refMassAt β r_h A₀ j (fun ωL ωR B =>
        ∃ l ∈ Finset.Ico 1 (j a₀), ∃ z ∈ T₀,
          MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
          ∃ hk, midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * (l * N - r_h)) hk = z) ≤
      (2 * (2 : ℝ) ^ s) ^ m * (m : ℝ) * 4 * (2 : ℝ) ^ (3 * s + 1) * Z * β ^ (-s) *
        ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) := by
    intro a₀
    refine (refMassAt_biUnion_le hβpos hN (Finset.Ico 1 (j a₀)) r_h A₀ j _).trans ?_
    have hja_le : j a₀ ≤ N_ent := ((mem_lapTuples.mp hj).1 a₀).2
    have hper_l : ∀ l ∈ Finset.Ico 1 (j a₀),
        refMassAt β r_h A₀ j (fun ωL ωR B =>
          ∃ z ∈ T₀, MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
            ∃ hk, midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * (l * N - r_h)) hk = z) ≤
        (2 * (2 : ℝ) ^ s) ^ m * (m : ℝ) * (4 * (2 : ℝ) ^ (2 * s) * β ^ (-s) *
          (l : ℝ) ^ (-s) * ((j a₀ - l : ℕ) : ℝ) ^ (-s) * ((j a₀ : ℝ)) ^ s) *
          ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) := by
      intro l hl
      have hl1 : 1 ≤ l := (Finset.mem_Ico.mp hl).1
      have hlj : l < j a₀ := (Finset.mem_Ico.mp hl).2
      have hjl1 : 1 ≤ j a₀ - l := by omega
      have hmr_le : l * N - r_h ≤ j a₀ * N - 2 * r_h := by
        have h1 : l * N + N ≤ j a₀ * N := by
          calc l * N + N = (l + 1) * N := by ring
            _ ≤ j a₀ * N := Nat.mul_le_mul_right _ (by omega)
        omega
      refine (refMassAt_biUnion_le hβpos hN T₀ r_h A₀ j _).trans ?_
      have hper_z : ∀ z ∈ T₀,
          refMassAt β r_h A₀ j (fun ωL ωR B =>
            MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
            ∃ hk, midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * (l * N - r_h)) hk = z) ≤
          (2 * (2 : ℝ) ^ s) ^ m * (4 * (2 : ℝ) ^ (2 * s) * β ^ (-s) *
            (l : ℝ) ^ (-s) * ((j a₀ - l : ℕ) : ℝ) ^ (-s) * ((j a₀ : ℝ)) ^ s) *
            ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) := by
        intro z _
        refine (refMassAt_mono hβpos hN r_h A₀ j ?_).trans (refMassAt_single_mid_target_le hL hd hN hβ8 hr1 h4rh hKer A₀ hAm φ₀ hj a₀ (l * N - r_h) hmr_le
          (fun _ _ => z) (by positivity) ?_)
        · rintro ωL ωR B ⟨hm, hk, heq⟩; exact ⟨hm, heq⟩
        intro ωL ωR
        have hs0 : (midLayer hd hN r_h 0).val % (2 * d) = 0 := by
          dsimp only [midLayer]; rw [Nat.add_zero, Nat.mod_eq_of_lt (show 2 * d * r_h < numLayers d N from Nat.mul_lt_mul_of_pos_left (show r_h < N by omega) (by positivity))]
          exact Nat.mul_mod_right _ _
        have hsm : (midLayer hd hN r_h (2 * d * (l * N - r_h))).val % (2 * d) = 0 := by
          dsimp only [midLayer]
          have hadd : 2 * d * r_h + 2 * d * (l * N - r_h) = 2 * d * (l * N) := by
            rw [← Nat.mul_add, Nat.add_sub_of_le (by nlinarith)]
          rw [hadd]; unfold numLayers
          have hmod : (2 * d * (l * N)) % (2 * d * N) = 0 := by
            have : 2 * d * (l * N) = (2 * d * N) * l := by ring
            rw [this, Nat.mul_mod_right]
          rw [hmod]; simp
        have hrem_len : midLen d N r_h (j a₀) - 2 * d * (l * N - r_h) = 2 * d * ((j a₀ - l) * N - r_h) := by
          rw [midLen_eq_rounds ((mem_lapTuples.mp hj).1 a₀).1 (by omega), ← Nat.mul_sub_left_distrib]
          congr 1
          have hmul : (j a₀ - l) * N = j a₀ * N - l * N := Nat.sub_mul _ _ _
          have h1 : l * N ≥ r_h := by nlinarith
          have h2 : j a₀ * N - l * N ≥ N := by
            have : l * N + N ≤ j a₀ * N := by calc l * N + N = (l + 1) * N := by ring
              _ ≤ j a₀ * N := Nat.mul_le_mul_right _ (by omega)
            omega
          omega
        rw [hrem_len]
        have hseg_bd : ∀ k : ℕ, 1 ≤ k → k ≤ N_ent → ∀ (s_l : Fin (numLayers d N)), s_l.val % (2 * d) = 0 →
            ∀ v u : Tor d L, rwSegMat (L := L) hd β s_l (2 * d * (k * N - r_h)) v u ≤
              2 * (2 : ℝ) ^ s * ((k : ℝ) * β) ^ (-s) := by
          intro k hk1 hkN s_l hsl v u
          have hkN_ge : r_h ≤ k * N := by nlinarith
          have hge : (k : ℝ) * β / 2 ≤ ((k * N - r_h : ℕ) : ℝ) * (β / (N : ℝ)) := by
            have h1 : ((k * N - r_h : ℕ) : ℝ) = (k : ℝ) * (N : ℝ) - (r_h : ℝ) := by
              rw [Nat.cast_sub hkN_ge, Nat.cast_mul]
            have h2 : (4 * r_h : ℝ) ≤ (N : ℝ) := by exact_mod_cast h4rh
            have h3 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            rw [h1]
            calc (k : ℝ) * β / 2 = ((k : ℝ) * (N : ℝ) / 2) * (β / (N : ℝ)) := by field_simp [hNpos.ne']
              _ ≤ ((k : ℝ) * (N : ℝ) - (r_h : ℝ)) * (β / (N : ℝ)) :=
                mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
          have ht1 : 1 ≤ ((k * N - r_h : ℕ) : ℝ) * (β / (N : ℝ)) := by
            have h3 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            linarith [show (4 : ℝ) ≤ (k : ℝ) * β / 2 by nlinarith]
          have hle : ((k * N - r_h : ℕ) : ℝ) * (β / (N : ℝ)) ≤ (N_ent : ℝ) * β := by
            have : (k * N - r_h : ℕ) ≤ N_ent * N := le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_right N hkN)
            have hR : ((k * N - r_h : ℕ) : ℝ) ≤ (N_ent : ℝ) * (N : ℝ) := by exact_mod_cast this
            calc _ ≤ ((N_ent : ℝ) * (N : ℝ)) * (β / (N : ℝ)) := mul_le_mul_of_nonneg_right hR (by positivity)
              _ = (N_ent : ℝ) * β := by field_simp [hNpos.ne']
          refine (hKer s_l hsl (k * N - r_h) ht1 hle v u).trans ?_
          have hkβ : 0 < (k : ℝ) * β := by have : (1 : ℝ) ≤ (k : ℝ) := (by exact_mod_cast hk1); positivity
          have hpow := Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < (k : ℝ) * β / 2 by positivity)
            hge (show -s ≤ 0 from neg_nonpos.mpr (by dsimp only [s]; positivity))
          rw [Real.div_rpow hkβ.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv _ ((2 : ℝ) ^ (-s)),
            ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, mul_comm _ ((2 : ℝ) ^ s)] at hpow
          calc 2 * (((k * N - r_h : ℕ) : ℝ) * (β / (N : ℝ))) ^ (-s)
              ≤ 2 * ((2 : ℝ) ^ s * ((k : ℝ) * β) ^ (-s)) := mul_le_mul_of_nonneg_left hpow (by norm_num)
            _ = 2 * (2 : ℝ) ^ s * ((k : ℝ) * β) ^ (-s) := by ring
        have h1 := hseg_bd l hl1 (by omega) _ hs0 z (uEnd hL hd hN r_h ωL a₀.1)
        have h2 := hseg_bd (j a₀ - l) hjl1 (by omega) _ hsm (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₀.1)) z
        have hmul := mul_le_mul h1 h2 (rwSegMat_nonneg hd hN hβpos _ _ _ _) (by positivity)
        refine hmul.trans_eq ?_
        have hja_pos : (0 : ℝ) < (j a₀ : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [Real.mul_rpow (Nat.cast_nonneg l) hβpos.le,
            Real.mul_rpow (Nat.cast_nonneg (j a₀ - l)) hβpos.le,
            Real.mul_rpow (Nat.cast_nonneg (j a₀)) hβpos.le]
        have hcancel : (j a₀ : ℝ) ^ s * (j a₀ : ℝ) ^ (-s) = 1 := by
          rw [← Real.rpow_add hja_pos, add_neg_cancel, Real.rpow_zero]
        have h2s : (2 : ℝ) ^ s * (2 : ℝ) ^ s = (2 : ℝ) ^ (2 * s) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        calc 2 * (2 : ℝ) ^ s * ((l : ℝ) ^ (-s) * β ^ (-s)) *
              (2 * (2 : ℝ) ^ s * (((j a₀ - l : ℕ) : ℝ) ^ (-s) * β ^ (-s)))
            = 4 * ((2 : ℝ) ^ s * (2 : ℝ) ^ s) * β ^ (-s) *
                (l : ℝ) ^ (-s) * ((j a₀ - l : ℕ) : ℝ) ^ (-s) * 1 * β ^ (-s) := by ring
          _ = 4 * (2 : ℝ) ^ (2 * s) * β ^ (-s) *
                (l : ℝ) ^ (-s) * ((j a₀ - l : ℕ) : ℝ) ^ (-s) * ((j a₀ : ℝ) ^ s * (j a₀ : ℝ) ^ (-s)) * β ^ (-s) := by
                rw [h2s, hcancel]
          _ = _ := by ring
      refine (Finset.sum_le_sum hper_z).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hTmR : (T₀.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hTm
      calc (T₀.card : ℝ) * ((2 * (2 : ℝ) ^ s) ^ m * (4 * (2 : ℝ) ^ (2 * s) * β ^ (-s) *
              (l : ℝ) ^ (-s) * ((j a₀ - l : ℕ) : ℝ) ^ (-s) * ((j a₀ : ℝ)) ^ s) *
              ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s))
          ≤ (m : ℝ) * ((2 * (2 : ℝ) ^ s) ^ m * (4 * (2 : ℝ) ^ (2 * s) * β ^ (-s) *
              (l : ℝ) ^ (-s) * ((j a₀ - l : ℕ) : ℝ) ^ (-s) * ((j a₀ : ℝ)) ^ s) *
              ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s)) :=
            mul_le_mul_of_nonneg_right hTmR (by
              have : 0 ≤ ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) :=
                Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _)
              positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum hper_l).trans ?_
    have hfactor : (∑ l ∈ Finset.Ico 1 (j a₀),
          (2 * (2 : ℝ) ^ s) ^ m * (m : ℝ) * (4 * (2 : ℝ) ^ (2 * s) * β ^ (-s) *
            (l : ℝ) ^ (-s) * ((j a₀ - l : ℕ) : ℝ) ^ (-s) * (j a₀ : ℝ) ^ s) *
            ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s)) =
        ((2 * (2 : ℝ) ^ s) ^ m * (m : ℝ) * 4 * (2 : ℝ) ^ (2 * s) * β ^ (-s) * (j a₀ : ℝ) ^ s *
          ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s)) *
        ∑ l ∈ Finset.Ico 1 (j a₀), (l : ℝ) ^ (-s) * ((j a₀ - l : ℕ) : ℝ) ^ (-s) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _; ring
    rw [hfactor]
    have hsp := sum_split_rpow_le hs1 (j a₀)
    have hja_pos : (0 : ℝ) < (j a₀ : ℝ) := Nat.cast_pos.mpr ((mem_lapTuples.mp hj).1 a₀).1
    have hcancel : (j a₀ : ℝ) ^ s * (j a₀ : ℝ) ^ (-s) = 1 := by
      rw [← Real.rpow_add hja_pos, add_neg_cancel, Real.rpow_zero]
    have hpow2 : (2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (s + 1) = (2 : ℝ) ^ (3 * s + 1) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    calc _ ≤ ((2 * (2 : ℝ) ^ s) ^ m * (m : ℝ) * 4 * (2 : ℝ) ^ (2 * s) * β ^ (-s) * (j a₀ : ℝ) ^ s *
              ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s)) *
              ((2 : ℝ) ^ (s + 1) * Z * (j a₀ : ℝ) ^ (-s)) :=
            mul_le_mul_of_nonneg_left hsp (by
              have : 0 ≤ ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) :=
                Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _)
              positivity)
      _ = (2 * (2 : ℝ) ^ s) ^ m * (m : ℝ) * 4 * ((2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (s + 1)) * Z * β ^ (-s) *
            ((j a₀ : ℝ) ^ s * (j a₀ : ℝ) ^ (-s)) * ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) := by ring
      _ = (2 * (2 : ℝ) ^ s) ^ m * (m : ℝ) * 4 * (2 : ℝ) ^ (3 * s + 1) * Z * β ^ (-s) *
            ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) := by rw [hpow2, hcancel, mul_one]
  refine (Finset.sum_le_sum (fun a₀ _ => hper_a a₀)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hAmR : (A₀.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hAm
  calc (A₀.card : ℝ) * ((2 * (2 : ℝ) ^ s) ^ m * (m : ℝ) * 4 * (2 : ℝ) ^ (3 * s + 1) * Z * β ^ (-s) *
          ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s))
      ≤ (m : ℝ) * ((2 * (2 : ℝ) ^ s) ^ m * (m : ℝ) * 4 * (2 : ℝ) ^ (3 * s + 1) * Z * β ^ (-s) *
          ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s)) :=
        mul_le_mul_of_nonneg_right hAmR (by
          have : 0 ≤ ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) :=
            Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _)
          positivity)
    _ = _ := by ring

private lemma ref_min_sub_val_eq {L : ℕ} [NeZero L] (a b : ZMod L) :
    min (a - b).val (L - (a - b).val) = min (deltaL a b) (L - deltaL a b) := by
  have ha : a.val < L := ZMod.val_lt a
  have hb : b.val < L := ZMod.val_lt b
  have hsub : (a - b).val = if b.val ≤ a.val then a.val - b.val else L + a.val - b.val := by
    have hLpos : 0 < L := NeZero.pos L
    have h1 : (a - b).val = (a.val + (L - b.val)) % L := by
      rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val]
      by_cases hb0 : b = 0
      · subst hb0; simp [ZMod.val_zero, Nat.mod_eq_of_lt ha]
      · simp [hb0]
    rw [h1]
    split_ifs with h
    · have : a.val + (L - b.val) = L + (a.val - b.val) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  unfold deltaL
  rw [hsub]
  split_ifs <;> omega


lemma rhoT_sub_zero {d L : ℕ} [NeZero L] (x y : Tor d L) :
    rhoT (x - y) 0 = rhoT x y := by
  unfold rhoT
  congr 1
  funext i
  rw [min_deltaL_cast, min_deltaL_cast, ← ref_min_sub_val_eq (x i) (y i)]
  simp only [Pi.sub_apply, Pi.zero_apply, deltaL, ZMod.val_zero, Nat.cast_zero, sub_zero, Int.natAbs_natCast]

lemma ref_ball_card_le {d L : ℕ} [NeZero L] (x : Tor d L) {R : ℝ} (h : 1 ≤ R) :
    ((ballT x R).card : ℝ) ≤ (6 * R) ^ d :=
  (ballT_card_le_pow x h).trans (pow_le_pow_left₀ (by positivity) (by linarith) _)

/-- Helper for 1-midpoint proximity (`rhoT (midWalk a₀ (2*d*m_r)) (center ωL ωR) ≤ R_ball`) when
BOTH sides have duration `≥ T_min ≥ 1`, and their sum is `j a₀ * β - 2*h ≥ j a₀ * β / 2`. -/
theorem refMassAt_single_mid_ball_le {d m L N : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β T_min R_ball : ℝ} (hβ8 : 8 ≤ β) (hTmin1 : 1 ≤ T_min) (hR1 : 1 ≤ R_ball)
    {r_h N_ent : ℕ} (hr1 : 1 ≤ r_h) (h4rh : 4 * r_h ≤ N)
    (hKer : ∀ (s₀ : Fin (numLayers d N)), s₀.val % (2 * d) = 0 →
      ∀ (M : ℕ), 1 ≤ (M : ℝ) * (β / (N : ℝ)) → (M : ℝ) * (β / (N : ℝ)) ≤ (N_ent : ℝ) * β →
      ∀ v u : Tor d L, rwSegMat (L := L) hd β s₀ (2 * d * M) v u ≤
        2 * ((M : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2)))
    (A₀ : Finset (Tor d L)) (hAm : A₀.card ≤ m) (φ₀ : Tor d L → Tor d L)
    {j : ↥A₀ → ℕ} (hj : j ∈ lapTuples A₀ N_ent)
    (a₀ : ↥A₀) (m_r : ℕ) (hm_le : m_r ≤ j a₀ * N - 2 * r_h)
    (hPre_ge : T_min ≤ (m_r : ℝ) * (β / (N : ℝ)))
    (hSuf_ge : T_min ≤ ((j a₀ * N - 2 * r_h - m_r : ℕ) : ℝ) * (β / (N : ℝ)))
    (center : EdgeCfg d L N hd → EdgeCfg d L N hd → Tor d L) :
    have hm_step : 2 * d * m_r ≤ midLen d N r_h (j a₀) := by
      rw [midLen_eq_rounds ((mem_lapTuples.mp hj).1 a₀).1 (by omega)]
      exact Nat.mul_le_mul_left _ hm_le
    refMassAt β r_h A₀ j (fun ωL ωR B =>
        MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
        rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m_r) hm_step)
          (center ωL ωR) ≤ R_ball) ≤
      (2 * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ m * (6 * R_ball) ^ d * (4 * (4 : ℝ) ^ ((d : ℝ) / 2) * T_min ^ (-((d : ℝ) / 2))) *
        ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-((d : ℝ) / 2)) := by
  intro hm_step
  have hβpos : 0 < β := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let s : ℝ := (d : ℝ) / 2
  -- Union bound over offset `v ∈ ballT 0 R_ball` (so `z = center ωL ωR + v`):
  have hinc : ∀ ωL ωR B,
      (MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
       rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m_r) hm_step)
         (center ωL ωR) ≤ R_ball) →
      ∃ v ∈ ballT (0 : Tor d L) R_ball,
        MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
        midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m_r) hm_step =
          center ωL ωR + v := by
    intro ωL ωR B ⟨hM, hrho⟩
    refine ⟨midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m_r) hm_step - center ωL ωR,
      ?_, hM, by abel⟩
    rw [mem_ballT]
    have hsub0 : rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m_r) hm_step - center ωL ωR) 0 =
        rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m_r) hm_step) (center ωL ωR) := by
      exact rhoT_sub_zero _ _
    rwa [hsub0]
  refine (refMassAt_mono hβpos hN r_h A₀ j hinc).trans ?_
  refine (refMassAt_biUnion_le hβpos hN (ballT (0 : Tor d L) R_ball) r_h A₀ j _).trans ?_
  have hper_v : ∀ v ∈ ballT (0 : Tor d L) R_ball,
      refMassAt β r_h A₀ j (fun ωL ωR B =>
        MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
        midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m_r) hm_step = center ωL ωR + v) ≤
      (2 * (2 : ℝ) ^ s) ^ m * (4 * (4 : ℝ) ^ s * T_min ^ (-s)) *
        ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) := by
    intro v _
    refine refMassAt_single_mid_target_le hL hd hN hβ8 hr1 h4rh hKer A₀ hAm φ₀ hj a₀ m_r hm_le
      (fun ωL ωR => center ωL ωR + v) (by positivity) ?_
    intro ωL ωR
    have hs0 : (midLayer hd hN r_h 0).val % (2 * d) = 0 := by
      dsimp only [midLayer]; rw [Nat.add_zero, Nat.mod_eq_of_lt (show 2 * d * r_h < numLayers d N from Nat.mul_lt_mul_of_pos_left (show r_h < N by omega) (by positivity))]
      exact Nat.mul_mod_right _ _
    have hsm : (midLayer hd hN r_h (2 * d * m_r)).val % (2 * d) = 0 := by
      dsimp only [midLayer]
      have hadd : 2 * d * r_h + 2 * d * m_r = 2 * d * (r_h + m_r) := by ring
      rw [hadd]; unfold numLayers
      have hdv : 2 * d ∣ 2 * d * N := dvd_mul_right (2 * d) N
      rw [Nat.mod_mod_of_dvd _ hdv, Nat.mul_mod_right]
    have hrem : midLen d N r_h (j a₀) - 2 * d * m_r = 2 * d * (j a₀ * N - 2 * r_h - m_r) := by
      rw [midLen_eq_rounds ((mem_lapTuples.mp hj).1 a₀).1 (by omega), ← Nat.mul_sub_left_distrib]
    rw [hrem]
    set t₁ : ℝ := (m_r : ℝ) * (β / (N : ℝ))
    set t₂ : ℝ := ((j a₀ * N - 2 * r_h - m_r : ℕ) : ℝ) * (β / (N : ℝ))
    have hja1 : 1 ≤ j a₀ := ((mem_lapTuples.mp hj).1 a₀).1
    have hjaN : j a₀ ≤ N_ent := ((mem_lapTuples.mp hj).1 a₀).2
    have ht1_le : t₁ ≤ (N_ent : ℝ) * β := by
      have : m_r ≤ N_ent * N := le_trans hm_le (le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_right N hjaN))
      have hR : (m_r : ℝ) ≤ (N_ent : ℝ) * (N : ℝ) := by exact_mod_cast this
      calc t₁ ≤ ((N_ent : ℝ) * (N : ℝ)) * (β / (N : ℝ)) := mul_le_mul_of_nonneg_right hR (by positivity)
        _ = (N_ent : ℝ) * β := by field_simp [hNpos.ne']
    have ht2_le : t₂ ≤ (N_ent : ℝ) * β := by
      have : j a₀ * N - 2 * r_h - m_r ≤ N_ent * N :=
        le_trans (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_right N hjaN))
      have hR : ((j a₀ * N - 2 * r_h - m_r : ℕ) : ℝ) ≤ (N_ent : ℝ) * (N : ℝ) := by exact_mod_cast this
      calc t₂ ≤ ((N_ent : ℝ) * (N : ℝ)) * (β / (N : ℝ)) := mul_le_mul_of_nonneg_right hR (by positivity)
        _ = (N_ent : ℝ) * β := by field_simp [hNpos.ne']
    have hk1 := hKer _ hs0 m_r (hTmin1.trans hPre_ge) ht1_le (center ωL ωR + v) (uEnd hL hd hN r_h ωL a₀.1)
    have hk2 := hKer _ hsm (j a₀ * N - 2 * r_h - m_r) (hTmin1.trans hSuf_ge) ht2_le
      (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₀.1)) (center ωL ωR + v)
    have hmul := mul_le_mul hk1 hk2 (rwSegMat_nonneg hd hN hβpos _ _ _ _) (by positivity)
    have hsum_t : (j a₀ : ℝ) * β / 2 ≤ t₁ + t₂ := by
      have h1 : (m_r : ℝ) + ((j a₀ * N - 2 * r_h - m_r : ℕ) : ℝ) = ((j a₀ * N - 2 * r_h : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_sub_cancel' hm_le
      have h2 : ((j a₀ * N - 2 * r_h : ℕ) : ℝ) = (j a₀ : ℝ) * (N : ℝ) - 2 * (r_h : ℝ) := by
        rw [Nat.cast_sub (by nlinarith : 2 * r_h ≤ j a₀ * N), Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      have h3 : (4 * r_h : ℝ) ≤ (N : ℝ) := by exact_mod_cast h4rh
      have h4 : (1 : ℝ) ≤ (j a₀ : ℝ) := by exact_mod_cast hja1
      have hnum : (j a₀ : ℝ) * (N : ℝ) / 2 ≤ (j a₀ : ℝ) * (N : ℝ) - 2 * (r_h : ℝ) := by nlinarith
      calc (j a₀ : ℝ) * β / 2 = ((j a₀ : ℝ) * (N : ℝ) / 2) * (β / (N : ℝ)) := by field_simp [hNpos.ne']
        _ ≤ ((j a₀ : ℝ) * (N : ℝ) - 2 * (r_h : ℝ)) * (β / (N : ℝ)) := mul_le_mul_of_nonneg_right hnum (by positivity)
        _ = t₁ + t₂ := by rw [← h2, ← h1, add_mul]
    have hmax : (j a₀ : ℝ) * β / 4 ≤ t₁ ∨ (j a₀ : ℝ) * β / 4 ≤ t₂ := by
      rcases le_total t₁ t₂ with h | h <;> [right; left] <;> linarith
    have hjaβ_pos : 0 < (j a₀ : ℝ) * β := by have : (1 : ℝ) ≤ (j a₀ : ℝ) := (by exact_mod_cast hja1); positivity
    have h4pow : ((j a₀ : ℝ) * β / 4) ^ (-s) = (4 : ℝ) ^ s * ((j a₀ : ℝ) * β) ^ (-s) := by
      rw [Real.div_rpow hjaβ_pos.le (by norm_num : (0 : ℝ) ≤ 4), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), neg_neg, mul_comm]
    have hTpos : 0 < T_min := lt_of_lt_of_le zero_lt_one hTmin1
    have hneg_s : -s ≤ 0 := neg_nonpos.mpr (by dsimp only [s]; positivity)
    refine hmul.trans ?_
    rcases hmax with h1 | h2
    · have hp1 : t₁ ^ (-s) ≤ (4 : ℝ) ^ s * ((j a₀ : ℝ) * β) ^ (-s) := by
        rw [← h4pow]; exact Real.rpow_le_rpow_of_nonpos (by positivity) h1 hneg_s
      have hp2 : t₂ ^ (-s) ≤ T_min ^ (-s) := Real.rpow_le_rpow_of_nonpos hTpos hSuf_ge hneg_s
      have hpr := mul_le_mul hp1 hp2 (Real.rpow_nonneg (by positivity) _) (by positivity)
      calc 2 * t₁ ^ (-s) * (2 * t₂ ^ (-s)) = 4 * (t₁ ^ (-s) * t₂ ^ (-s)) := by ring
        _ ≤ 4 * ((4 : ℝ) ^ s * ((j a₀ : ℝ) * β) ^ (-s) * T_min ^ (-s)) := mul_le_mul_of_nonneg_left hpr (by norm_num)
        _ = 4 * (4 : ℝ) ^ s * T_min ^ (-s) * ((j a₀ : ℝ) * β) ^ (-s) := by ring
    · have hp1 : t₁ ^ (-s) ≤ T_min ^ (-s) := Real.rpow_le_rpow_of_nonpos hTpos hPre_ge hneg_s
      have hp2 : t₂ ^ (-s) ≤ (4 : ℝ) ^ s * ((j a₀ : ℝ) * β) ^ (-s) := by
        rw [← h4pow]; exact Real.rpow_le_rpow_of_nonpos (by positivity) h2 hneg_s
      have hpr := mul_le_mul hp1 hp2 (Real.rpow_nonneg (by positivity) _) (by positivity)
      calc 2 * t₁ ^ (-s) * (2 * t₂ ^ (-s)) = 4 * (t₁ ^ (-s) * t₂ ^ (-s)) := by ring
        _ ≤ 4 * (T_min ^ (-s) * ((4 : ℝ) ^ s * ((j a₀ : ℝ) * β) ^ (-s))) := mul_le_mul_of_nonneg_left hpr (by norm_num)
        _ = 4 * (4 : ℝ) ^ s * T_min ^ (-s) * ((j a₀ : ℝ) * β) ^ (-s) := by ring
  refine (Finset.sum_le_sum hper_v).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard := ref_ball_card_le (0 : Tor d L) hR1
  calc ((ballT (0 : Tor d L) R_ball).card : ℝ) * ((2 * (2 : ℝ) ^ s) ^ m *
          (4 * (4 : ℝ) ^ s * T_min ^ (-s)) * ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s))
      ≤ (6 * R_ball) ^ d * ((2 * (2 : ℝ) ^ s) ^ m *
          (4 * (4 : ℝ) ^ s * T_min ^ (-s)) * ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s)) :=
        mul_le_mul_of_nonneg_right hcard (by
          have : 0 ≤ ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) :=
            Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _)
          positivity)
    _ = _ := by ring

end
end TothJBE
