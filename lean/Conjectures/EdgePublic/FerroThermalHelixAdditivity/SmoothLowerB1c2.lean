import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothLowerB1c

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy
open FerroSpinGap

/-!
Window lower bound Case B1, Part 3a (continued):
`block_proj_energy_bound`, split from `SmoothLowerB1c.lean` to stay well under CI v4 file-size limits.
-/

namespace FerroHelix

section LowerB1c2

private abbrev Ed (l : ℕ) := Conjectures.EdgePublic.FerroSingleDeficitEntropy.E (torus l)
private abbrev tp {l : ℕ} (e : Ed l) : Conjectures.EdgePublic.FerroSingleDeficitEntropy.X (torus l) :=
  Conjectures.EdgePublic.FerroSingleDeficitEntropy.tip e

namespace BlockPart

variable {l z : ℕ} (P : BlockPart l z)

private lemma swapState_cross_pauli_eq (i1 i2 : P.Idx) (a1 : P.site i1) (a2 : P.site i2)
    (hne : P.equiv ⟨i1, a1⟩ ≠ P.equiv ⟨i2, a2⟩) (ψ : CState l) :
    swapState (P.equiv ⟨i1, a1⟩) (P.equiv ⟨i2, a2⟩) ψ =
    (1 / 2 : ℂ) • (ψ + ∑ a : Fin 3, fun A =>
      ∑ r1 : Fin 2, pauli a (indB A (P.equiv ⟨i1, a1⟩)) r1 *
        ∑ r2 : Fin 2, pauli a (indB (if r1 = 1 then insert (P.equiv ⟨i1, a1⟩) A else A.erase (P.equiv ⟨i1, a1⟩)) (P.equiv ⟨i2, a2⟩)) r2 *
          ψ (if r2 = 1 then insert (P.equiv ⟨i2, a2⟩) (if r1 = 1 then insert (P.equiv ⟨i1, a1⟩) A else A.erase (P.equiv ⟨i1, a1⟩))
             else (if r1 = 1 then insert (P.equiv ⟨i1, a1⟩) A else A.erase (P.equiv ⟨i1, a1⟩)).erase (P.equiv ⟨i2, a2⟩))) := by
  have h := swapStateB_eq_pauli (P.equiv ⟨i1, a1⟩) (P.equiv ⟨i2, a2⟩) hne ψ
  exact h

/-- Exact Hopf-integrand evaluation of `cinner ψ (actAll g ψ)` and `cinner ψ (actAll g (HState l ψ))`
for a block-product state `ψ = prodState (fun i => actAllB (rotMat x (ω (slab i))) (φ i))`! -/
private lemma cont_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ × ℝ → ℂ)
    (hf : ∀ x ∈ s, Continuous (f x)) : Continuous (fun q => ∑ x ∈ s, f x q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have : (fun q => ∑ x ∈ insert a t, f x q) = fun q => f a q + ∑ x ∈ t, f x q :=
      funext fun q => Finset.sum_insert ha
    rw [this]; exact (hf a (Finset.mem_insert_self a t)).add (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private lemma cont_prod_c {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ × ℝ → ℂ)
    (hf : ∀ x ∈ s, Continuous (f x)) : Continuous (fun q => ∏ x ∈ s, f x q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have : (fun q => ∏ x ∈ insert a t, f x q) = fun q => f a q * ∏ x ∈ t, f x q :=
      funext fun q => Finset.prod_insert ha
    rw [this]; exact (hf a (Finset.mem_insert_self a t)).mul (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private lemma cont_cinner_actAll {l : ℕ} (ψ φ : CState l) :
    Continuous (fun q : ℝ × ℝ × ℝ => cinner ψ (actAll (su2 q.1 q.2.1 q.2.2) φ)) := by
  unfold cinner actAll
  exact cont_sum_c Finset.univ (fun A q => star (ψ A) * ∑ C : Config (torus l),
      (∏ y : X (torus l), su2 q.1 q.2.1 q.2.2 (ind A y) (ind C y)) * φ C) fun A _ =>
    continuous_const.mul (cont_sum_c Finset.univ (fun C q =>
      (∏ y : X (torus l), su2 q.1 q.2.1 q.2.2 (ind A y) (ind C y)) * φ C) fun C _ =>
      (cont_prod_c Finset.univ (fun y q => su2 q.1 q.2.1 q.2.2 (ind A y) (ind C y)) fun y _ =>
        continuous_su2_entry (ind A y) (ind C y)).mul continuous_const)

theorem block_proj_energy_bound
    (ω : Fin z → ℂ) (hω : ∀ s, ‖ω s‖ = 1)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (φ : ∀ i : P.Idx, Finset (P.site i) → ℝ)
    (hsupp : ∀ i (S : Finset (P.site i)), S.card ≠ P.deg i → φ i S = 0)
    (htop : ∀ i, LpB (fun S => (φ i S : ℂ)) = 0)
    (hmass_pos : ∀ i, 0 < ∑ S : Finset (P.site i), φ i S ^ 2)
    (p : ℕ) (hp : 2 * p ≤ V (torus l))
    (hIg_pos : 0 < (hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
      ∏ s : Fin z, (polyF x (ω s) α β γ) ^ P.slabM s)).re)
    (hdel_bd : ∀ s1 s2 : Fin z,
      ‖hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
        ∏ s : Fin z, (polyF x (ω s) α β γ) ^ (P.slabM s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0)))‖ ≤
      10 * (hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
        ∏ s : Fin z, (polyF x (ω s) α β γ) ^ P.slabM s)).re) :
    let φR : ∀ i : P.Idx, Finset (P.site i) → ℂ := fun i => actAllB (rotMat x (ω (P.slab i))) (fun S => (φ i S : ℂ))
    let ψ : CState l := P.prodState φR
    let Ig := (hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
      ∏ s : Fin z, (polyF x (ω s) α β γ) ^ P.slabM s)).re
    let mB : P.Idx → ℝ := fun i => ∑ S : Finset (P.site i), φ i S ^ 2
    let eInt : P.Idx → ℝ := fun i =>
      (1 / 4 : ℝ) * ∑ e : Ed l, P.edgeIntEnergy φ i e
    let dB : P.Idx → ℝ := fun i =>
      (1 / 2 : ℝ) * ∑ e ∈ Finset.univ.filter (fun e : Ed l =>
          (P.equiv.symm e.1).1 ≠ (P.equiv.symm (tp e)).1),
        ∑ S ∈ Finset.univ.filter (fun S : Finset (P.site i) =>
          (∃ a, P.equiv ⟨i, a⟩ = e.1 ∧ a ∈ S) ∨ (∃ a, P.equiv ⟨i, a⟩ = tp e ∧ a ∈ S)),
          φ i S ^ 2
    let twist : ℝ :=
      ∑ e ∈ Finset.univ.filter (fun e : Ed l =>
          (P.equiv.symm e.1).1 ≠ (P.equiv.symm (tp e)).1),
        5 * x * (1 - x) * ‖ω (P.slab (P.equiv.symm (tp e)).1) - ω (P.slab (P.equiv.symm e.1).1)‖ ^ 2
    cnormSq (projS l p ψ) = ((V (torus l) - 2 * p + 1 : ℕ) : ℝ) * Ig * ∏ i : P.Idx, mB i ∧
    hFormC (projS l p ψ) / cnormSq (projS l p ψ) ≤
      (∑ i : P.Idx, (eInt i + dB i) / mB i) + twist := by
  intro φR ψ Ig mB eInt dB twist
  have hRu : ∀ s : Fin z, (rotMat x (ω s))ᴴ * rotMat x (ω s) = 1 := fun s => rotMat_unitary hx0 hx1 (hω s)
  have hRdet : ∀ s : Fin z, rotMat x (ω s) 0 0 * rotMat x (ω s) 1 1 - rotMat x (ω s) 0 1 * rotMat x (ω s) 1 0 = 1 :=
    fun s => rotMat_det hx0 hx1 (hω s)
  have hgdet : ∀ α β γ : ℝ, su2 α β γ 0 0 * su2 α β γ 1 1 - su2 α β γ 0 1 * su2 α β γ 1 0 = 1 :=
    fun α β γ => su2_det α β γ
  have hsuppc : ∀ i (S : Finset (P.site i)), S.card ≠ P.deg i → (φ i S : ℂ) = 0 :=
    fun i S hS => by rw [hsupp i S hS, Complex.ofReal_zero]
  have hci_self : ∀ i : P.Idx, cinnerB (fun S => (φ i S : ℂ)) (fun S => (φ i S : ℂ)) = (mB i : ℂ) := fun i => by
    unfold cinnerB; dsimp [mB]; push_cast
    exact Finset.sum_congr rfl fun S _ => by rw [Complex.conj_ofReal, sq]
  have hblk_diag : ∀ (i : P.Idx) (α β γ : ℝ),
      cinnerB (φR i) (actAllB (su2 α β γ) (φR i)) =
      (polyF x (ω (P.slab i)) α β γ) ^ (P.blkSize i) * (mB i : ℂ) := fun i α β γ => by
    have hne : Nonempty (P.site i) := Fintype.card_pos_iff.mp (by have := P.hk i; omega)
    obtain ⟨a0⟩ := hne
    have h := actAllB_rot_swap (rotMat x (ω (P.slab i))) (su2 α β γ)
      (hRu (P.slab i)) (hRdet (P.slab i)) (hgdet α β γ)
      (by have := P.hk i; omega) (hsuppc i) (htop i) a0 a0
    have hsw : swapStateB a0 a0 (fun S : Finset (P.site i) => (φ i S : ℂ)) = fun S => (φ i S : ℂ) := by
      funext S; unfold swapStateB; simp [Equiv.swap_self]
    have hswR : swapStateB a0 a0 (φR i) = φR i := by
      funext S; unfold swapStateB; simp [Equiv.swap_self]
    rw [hsw, hswR, rotMat_quad_eq_polyF, hci_self i] at h
    exact h
  have hprod_poly : ∀ α β γ : ℝ,
      ∏ i : P.Idx, (polyF x (ω (P.slab i)) α β γ) ^ (P.blkSize i) =
      ∏ s : Fin z, (polyF x (ω s) α β γ) ^ P.slabM s := fun α β γ => by
    rw [← Finset.prod_fiberwise_of_maps_to (g := P.slab) (fun _ _ => Finset.mem_univ _)]
    exact Finset.prod_congr rfl fun s _ => by
      rw [Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]]
      exact Finset.prod_pow_eq_pow_sum _ _ _
  have hprod_poly_erase1 : ∀ (i0 : P.Idx) (α β γ : ℝ),
      (polyF x (ω (P.slab i0)) α β γ) ^ (P.blkSize i0 - 1) *
        ∏ i ∈ Finset.univ.erase i0, (polyF x (ω (P.slab i)) α β γ) ^ (P.blkSize i) =
      ∏ s : Fin z, (polyF x (ω s) α β γ) ^ (P.slabM s - if s = P.slab i0 then 1 else 0) := fun i0 α β γ => by
    have hfib : (∏ i ∈ Finset.univ.erase i0, (polyF x (ω (P.slab i)) α β γ) ^ (P.blkSize i)) =
        ∏ s : Fin z, ∏ i ∈ (Finset.univ.erase i0).filter (fun i => P.slab i = s),
          (polyF x (ω s) α β γ) ^ (P.blkSize i) := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := P.slab) (fun _ _ => Finset.mem_univ _)]
      exact Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [hfib, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (P.slab i0))]
    conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (P.slab i0))]
    simp only [ite_true]
    have hrest : ∏ s ∈ Finset.univ.erase (P.slab i0),
          ∏ i ∈ (Finset.univ.erase i0).filter (fun i => P.slab i = s), (polyF x (ω s) α β γ) ^ (P.blkSize i) =
        ∏ s ∈ Finset.univ.erase (P.slab i0), (polyF x (ω s) α β γ) ^ (P.slabM s - if s = P.slab i0 then 1 else 0) :=
      Finset.prod_congr rfl fun s hs => by
        have hne : s ≠ P.slab i0 := (Finset.mem_erase.mp hs).1
        have hfilt : (Finset.univ.erase i0).filter (fun i => P.slab i = s) =
            Finset.univ.filter (fun i => P.slab i = s) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          exact ⟨fun h => h.2, fun h => ⟨fun e => hne (e ▸ h).symm, h⟩⟩
        rw [hfilt, Finset.prod_pow_eq_pow_sum, ite_eq_right hne, Nat.sub_zero]; rfl
    rw [← mul_assoc, hrest]; congr 1
    have hfilt0 : Finset.univ.filter (fun i => P.slab i = P.slab i0) =
        insert i0 ((Finset.univ.erase i0).filter (fun i => P.slab i = P.slab i0)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_and, and_true]
      by_cases h : i = i0 <;> simp [h]
    have hnm : i0 ∉ (Finset.univ.erase i0).filter (fun i => P.slab i = P.slab i0) := by simp
    have hsum_eq : P.slabM (P.slab i0) = P.blkSize i0 +
        ∑ i ∈ (Finset.univ.erase i0).filter (fun i => P.slab i = P.slab i0), P.blkSize i := by
      unfold slabM; rw [hfilt0, Finset.sum_insert hnm]
    have hb1 : 1 ≤ P.blkSize i0 := by unfold blkSize; have := P.hk i0; omega
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]; congr 1; omega
  have hprod_poly_erase2 : ∀ (i1 i2 : P.Idx), i1 ≠ i2 → ∀ (α β γ : ℝ),
      (polyF x (ω (P.slab i1)) α β γ) ^ (P.blkSize i1 - 1) *
      (polyF x (ω (P.slab i2)) α β γ) ^ (P.blkSize i2 - 1) *
        ∏ i ∈ (Finset.univ.erase i1).erase i2, (polyF x (ω (P.slab i)) α β γ) ^ (P.blkSize i) =
      ∏ s : Fin z, (polyF x (ω s) α β γ) ^ (P.slabM s - (if s = P.slab i1 then 1 else 0) - (if s = P.slab i2 then 1 else 0)) :=
    fun i1 i2 h12 α β γ => by
      have hfib : (∏ i ∈ (Finset.univ.erase i1).erase i2, (polyF x (ω (P.slab i)) α β γ) ^ (P.blkSize i)) =
          ∏ s : Fin z, ∏ i ∈ ((Finset.univ.erase i1).erase i2).filter (fun i => P.slab i = s),
            (polyF x (ω s) α β γ) ^ (P.blkSize i) := by
        rw [← Finset.prod_fiberwise_of_maps_to (g := P.slab) (fun _ _ => Finset.mem_univ _)]
        exact Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      have hb1 : 1 ≤ P.blkSize i1 := by unfold blkSize; have := P.hk i1; omega
      have hb2 : 1 ≤ P.blkSize i2 := by unfold blkSize; have := P.hk i2; omega
      rw [hfib]
      by_cases hs : P.slab i1 = P.slab i2
      · set s0 := P.slab i1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s0)]
        conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s0)]
        have hrest : ∏ s ∈ Finset.univ.erase s0,
              ∏ i ∈ ((Finset.univ.erase i1).erase i2).filter (fun i => P.slab i = s), (polyF x (ω s) α β γ) ^ (P.blkSize i) =
            ∏ s ∈ Finset.univ.erase s0, (polyF x (ω s) α β γ) ^ (P.slabM s - (if s = P.slab i1 then 1 else 0) - (if s = P.slab i2 then 1 else 0)) :=
          Finset.prod_congr rfl fun s hse => by
            have hne1 : s ≠ P.slab i1 := (Finset.mem_erase.mp hse).1
            have hne2 : s ≠ P.slab i2 := hs ▸ hne1
            have hf : ((Finset.univ.erase i1).erase i2).filter (fun i => P.slab i = s) =
                Finset.univ.filter (fun i => P.slab i = s) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
              exact ⟨fun h => h.2, fun h => ⟨⟨fun e => hne2 (e ▸ h).symm, fun e => hne1 (e ▸ h).symm⟩, h⟩⟩
            rw [hf, Finset.prod_pow_eq_pow_sum, ite_eq_right hne1, ite_eq_right hne2, Nat.sub_zero, Nat.sub_zero]; rfl
        rw [← mul_assoc, hrest]; congr 1
        rw [← hs, Finset.prod_pow_eq_pow_sum, ← pow_add, ← pow_add]; congr 1
        have hfilt0 : Finset.univ.filter (fun i => P.slab i = s0) =
            insert i1 (insert i2 (((Finset.univ.erase i1).erase i2).filter (fun i => P.slab i = s0))) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_and, and_true]
          by_cases e1 : i = i1
          · subst e1; simp [s0]
          · by_cases e2 : i = i2
            · subst e2; simp [hs.symm, s0]
            · simp [e1, e2]
        have hm_sum : P.slabM s0 = P.blkSize i1 + P.blkSize i2 +
            ∑ i ∈ ((Finset.univ.erase i1).erase i2).filter (fun i => P.slab i = s0), P.blkSize i := by
          unfold slabM; rw [hfilt0, Finset.sum_insert (by simp [h12]), Finset.sum_insert (by simp)]; ring
        simp only [ite_true]; omega
      · set s1 := P.slab i1; set s2 := P.slab i2
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s1),
          ← Finset.mul_prod_erase (Finset.univ.erase s1) _ (Finset.mem_erase.mpr ⟨Ne.symm hs, Finset.mem_univ _⟩)]
        conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s1),
          ← Finset.mul_prod_erase (Finset.univ.erase s1) _ (Finset.mem_erase.mpr ⟨Ne.symm hs, Finset.mem_univ _⟩)]
        have hrest : ∏ s ∈ (Finset.univ.erase s1).erase s2,
              ∏ i ∈ ((Finset.univ.erase i1).erase i2).filter (fun i => P.slab i = s), (polyF x (ω s) α β γ) ^ (P.blkSize i) =
            ∏ s ∈ (Finset.univ.erase s1).erase s2, (polyF x (ω s) α β γ) ^ (P.slabM s - (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0)) :=
          Finset.prod_congr rfl fun s hse => by
            have hne2 : s ≠ s2 := (Finset.mem_erase.mp hse).1
            have hne1 : s ≠ s1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hse).2).1
            have hf : ((Finset.univ.erase i1).erase i2).filter (fun i => P.slab i = s) =
                Finset.univ.filter (fun i => P.slab i = s) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
              exact ⟨fun h => h.2, fun h => ⟨⟨fun e => hne2 (e ▸ h).symm, fun e => hne1 (e ▸ h).symm⟩, h⟩⟩
            rw [hf, Finset.prod_pow_eq_pow_sum, ite_eq_right hne1, ite_eq_right hne2, Nat.sub_zero, Nat.sub_zero]; rfl
        have hs1_eq : P.slabM s1 = P.blkSize i1 +
            ∑ i ∈ ((Finset.univ.erase i1).erase i2).filter (fun i => P.slab i = s1), P.blkSize i := by
          unfold slabM
          have hf : Finset.univ.filter (fun i => P.slab i = s1) =
              insert i1 (((Finset.univ.erase i1).erase i2).filter (fun i => P.slab i = s1)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_and, and_true]
            by_cases e1 : i = i1
            · subst e1; simp [s1]
            · by_cases e2 : i = i2
              · subst e2; simp [e1, s1, s2, Ne.symm hs]
              · simp [e1, e2]
          rw [hf, Finset.sum_insert (by simp)]
        have hs2_eq : P.slabM s2 = P.blkSize i2 +
            ∑ i ∈ ((Finset.univ.erase i1).erase i2).filter (fun i => P.slab i = s2), P.blkSize i := by
          unfold slabM
          have hf : Finset.univ.filter (fun i => P.slab i = s2) =
              insert i2 (((Finset.univ.erase i1).erase i2).filter (fun i => P.slab i = s2)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_and, and_true]
            by_cases e2 : i = i2
            · subst e2; simp [s2]
            · by_cases e1 : i = i1
              · subst e1; simp [e2, s1, s2, hs]
              · simp [e1, e2]
          rw [hf, Finset.sum_insert (by simp)]
        have hre1 : (polyF x (ω s1) α β γ) ^ (P.blkSize i1 - 1) *
            (∏ i ∈ ((Finset.univ.erase i1).erase i2).filter (fun i => P.slab i = s1), (polyF x (ω s1) α β γ) ^ (P.blkSize i)) =
            (polyF x (ω s1) α β γ) ^ (P.slabM s1 - (if s1 = s1 then 1 else 0) - (if s1 = s2 then 1 else 0)) := by
          rw [Finset.prod_pow_eq_pow_sum, ← pow_add]; congr 1; simp only [ite_true, hs, ite_false]; omega
        have hre2 : (polyF x (ω s2) α β γ) ^ (P.blkSize i2 - 1) *
            (∏ i ∈ ((Finset.univ.erase i1).erase i2).filter (fun i => P.slab i = s2), (polyF x (ω s2) α β γ) ^ (P.blkSize i)) =
            (polyF x (ω s2) α β γ) ^ (P.slabM s2 - (if s2 = s1 then 1 else 0) - (if s2 = s2 then 1 else 0)) := by
          rw [Finset.prod_pow_eq_pow_sum, ← pow_add]; congr 1; simp only [Ne.symm hs, ite_false, ite_true]; omega
        rw [hrest, ← hre1, ← hre2]; ring
  have hprod_mB_pos : 0 < ∏ i : P.Idx, mB i := Finset.prod_pos fun i _ => hmass_pos i
  have hK_pos : (0 : ℝ) < (V (torus l) - 2 * p + 1 : ℕ) := by exact_mod_cast Nat.succ_pos _
  -- Part 1: Exact norm `cnormSq (projS l p ψ)`.
  have hnorm_fn : ∀ α β γ : ℝ,
      cinner ψ (actAll (su2 α β γ) ψ) =
      ((∏ i : P.Idx, mB i : ℝ) : ℂ) * ∏ s : Fin z, (polyF x (ω s) α β γ) ^ P.slabM s := fun α β γ => by
    rw [P.actAll_prodState_eq, P.cinner_prodState_eq]
    simp_rw [hblk_diag _ α β γ, Finset.prod_mul_distrib, hprod_poly α β γ]
    push_cast; ring
  have hnorm_eq : cnormSq (projS l p ψ) = ((V (torus l) - 2 * p + 1 : ℕ) : ℝ) * Ig * ∏ i : P.Idx, mB i := by
    rw [cnormSq_projS_eq hp ψ]
    have hpull : hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
          cinner ψ (actAll (su2 α β γ) ψ)) =
        ((∏ i : P.Idx, mB i : ℝ) : ℂ) * hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
          ∏ s : Fin z, (polyF x (ω s) α β γ) ^ P.slabM s) :=
      (congrArg hopfInt (funext fun α => funext fun β => funext fun γ => by
        rw [hnorm_fn α β γ]; ring)).trans (hopfInt_const_mul' _ _)
    refine (congrArg (fun z : ℂ => ((V (torus l) - 2 * p + 1 : ℕ) : ℝ) * z.re) hpull).trans ?_
    rw [Complex.re_ofReal_mul]; dsimp [Ig]; ring
  refine ⟨hnorm_eq, ?_⟩
  -- Part 2: Energy upper bound via intra-block + cross-block decomposition.
  have hnorm_pos : 0 < cnormSq (projS l p ψ) := by rw [hnorm_eq]; positivity
  let edgeTerm : Ed l → ℝ := fun e =>
    ((1 / 2 : ℝ) * (hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
      (cinner ψ (actAll (su2 α β γ) ψ) - cinner ψ (actAll (su2 α β γ) (swapState e.1 (tp e) ψ))))).re)
  have hE_sum : hFormC (projS l p ψ) = ((V (torus l) - 2 * p + 1 : ℕ) : ℝ) * ∑ e : Ed l, edgeTerm e := by
    rw [hFormC_projS_eq hp ψ]; congr 1
    have hact_H : ∀ α β γ : ℝ,
        cinner ψ (actAll (su2 α β γ) (HState l ψ)) =
        ∑ e : Ed l, (1 / 2 : ℂ) *
          (cinner ψ (actAll (su2 α β γ) ψ) - cinner ψ (actAll (su2 α β γ) (swapState e.1 (tp e) ψ))) := by
      intro α β γ; unfold HState
      have hlin_a : ∀ (u v : CState l), actAll (su2 α β γ) (u + v) = actAll (su2 α β γ) u + actAll (su2 α β γ) v :=
        fun u v => funext fun A => by
          change ∑ B : Config (torus l), (∏ x, su2 α β γ (ind A x) (ind B x)) * (u B + v B) =
            (∑ B : Config (torus l), (∏ x, su2 α β γ (ind A x) (ind B x)) * u B) +
            (∑ B : Config (torus l), (∏ x, su2 α β γ (ind A x) (ind B x)) * v B)
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
      have hlin_s : ∀ (c : ℂ) (u : CState l), actAll (su2 α β γ) (c • u) = c • actAll (su2 α β γ) u :=
        fun c u => funext fun A => by
          change ∑ B : Config (torus l), (∏ x, su2 α β γ (ind A x) (ind B x)) * (c * u B) =
            c * ∑ B : Config (torus l), (∏ x, su2 α β γ (ind A x) (ind B x)) * u B
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      have hlin_f : ∀ (s : Finset (Ed l)) (u : Ed l → CState l),
          actAll (su2 α β γ) (fun A => ∑ e ∈ s, u e A) = fun A => ∑ e ∈ s, actAll (su2 α β γ) (u e) A := fun s u => by
        induction s using Finset.induction_on with
        | empty =>
          funext A; change ∑ B : Config (torus l), (∏ x, su2 α β γ (ind A x) (ind B x)) * 0 = 0
          simp only [mul_zero, Finset.sum_const_zero]
        | @insert a t ha ih =>
          have hadd : (fun A : Config (torus l) => ∑ e ∈ insert a t, u e A) = u a + (fun A => ∑ e ∈ t, u e A) :=
            funext fun A => Finset.sum_insert ha
          refine (congrArg (actAll (su2 α β γ)) hadd).trans ((hlin_a _ _).trans ?_)
          have ih' := congrArg (actAll (su2 α β γ) (u a) + ·) ih
          refine ih'.trans (funext fun A => ?_)
          change _ + _ = ∑ e ∈ insert a t, actAll (su2 α β γ) (u e) A
          exact (Finset.sum_insert ha).symm
      have hH_eq : HState l ψ = (1 / 2 : ℂ) • (fun A : Config (torus l) => ∑ e : Ed l, (ψ A - swapState e.1 (tp e) ψ A)) := rfl
      have hstep_H : cinner ψ (actAll (su2 α β γ) (HState l ψ)) =
          cinner ψ ((1 / 2 : ℂ) • (fun A : Config (torus l) => ∑ e : Ed l, actAll (su2 α β γ) (fun B => ψ B - swapState e.1 (tp e) ψ B) A)) := by
        rw [hH_eq, hlin_s]
        exact congrArg (fun f => cinner ψ ((1 / 2 : ℂ) • f)) (hlin_f Finset.univ (fun e B => ψ B - swapState e.1 (tp e) ψ B))
      refine hstep_H.trans ?_; unfold cinner
      refine (Finset.sum_congr rfl fun A _ => by
        change star (ψ A) * ((1 / 2 : ℂ) * ∑ e : Ed l, actAll (su2 α β γ) (fun B => ψ B - swapState e.1 (tp e) ψ B) A) =
          ∑ e : Ed l, (1 / 2 : ℂ) * (star (ψ A) * actAll (su2 α β γ) (fun B => ψ B - swapState e.1 (tp e) ψ B) A)
        rw [← mul_assoc, mul_comm (star (ψ A)) (1 / 2 : ℂ), mul_assoc, Finset.mul_sum, Finset.mul_sum]).trans ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
      have hsub : actAll (su2 α β γ) (fun A => ψ A - swapState e.1 (tp e) ψ A) =
          fun A => actAll (su2 α β γ) ψ A - actAll (su2 α β γ) (swapState e.1 (tp e) ψ) A := by
        funext A; unfold actAll; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hsub]; dsimp only
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hpull : hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
          cinner ψ (actAll (su2 α β γ) (HState l ψ))) =
        ∑ e : Ed l, (1 / 2 : ℂ) * hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
          (cinner ψ (actAll (su2 α β γ) ψ) - cinner ψ (actAll (su2 α β γ) (swapState e.1 (tp e) ψ)))) := by
      have hrew : (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
            cinner ψ (actAll (su2 α β γ) (HState l ψ))) =
          fun α β γ => ∑ e : Ed l, (1 / 2 : ℂ) * ((star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
            (cinner ψ (actAll (su2 α β γ) ψ) - cinner ψ (actAll (su2 α β γ) (swapState e.1 (tp e) ψ)))) := by
        funext α β γ; rw [hact_H α β γ, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew]; exact hopfInt_lin_finset Finset.univ (fun _ => (1 / 2 : ℂ))
        (fun e α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
          (cinner ψ (actAll (su2 α β γ) ψ) - cinner ψ (actAll (su2 α β γ) (swapState e.1 (tp e) ψ))))
        (fun e _ => (continuous_su2_00_star.pow _).mul
          ((cont_cinner_actAll ψ ψ).sub (cont_cinner_actAll ψ (swapState e.1 (tp e) ψ))))
    rw [hpull, Complex.re_sum]; refine Finset.sum_congr rfl fun e _ => ?_
    dsimp [edgeTerm]; rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  -- Bound each intra-block edge exactly.
  have hintra_bd : ∀ (e : Ed l) (i : P.Idx),
      (P.equiv.symm e.1).1 = i → (P.equiv.symm (tp e)).1 = i →
      edgeTerm e = (1 / 4 : ℝ) * P.edgeIntEnergy φ i e * (∏ j : P.Idx, mB j) / mB i * Ig := by
    intro e i hi1 hi2
    set a1 : P.site i := hi1 ▸ (P.equiv.symm e.1).2
    set a2 : P.site i := hi2 ▸ (P.equiv.symm (tp e)).2
    have he1 : P.equiv.symm e.1 = ⟨i, a1⟩ := Sigma.ext hi1 (eqRec_heq hi1 _).symm
    have he2 : P.equiv.symm (tp e) = ⟨i, a2⟩ := Sigma.ext hi2 (eqRec_heq hi2 _).symm
    have hpe1 : e.1 = P.equiv ⟨i, a1⟩ := by rw [← he1, Equiv.apply_symm_apply]
    have hpe2 : tp e = P.equiv ⟨i, a2⟩ := by rw [← he2, Equiv.apply_symm_apply]
    have hsw_val : ∀ α β γ : ℝ,
        cinner ψ (actAll (su2 α β γ) (swapState e.1 (tp e) ψ)) =
        (cinnerB (fun S => (φ i S : ℂ)) (swapStateB a1 a2 (fun S => (φ i S : ℂ))) *
          ∏ j ∈ Finset.univ.erase i, (mB j : ℂ)) *
        ∏ s : Fin z, (polyF x (ω s) α β γ) ^ P.slabM s := fun α β γ => by
      rw [hpe1, hpe2, P.swapState_same_prodState i a1 a2 φR, P.actAll_prodState_eq, P.cinner_prodState_eq,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [dite_true]
      have hhi := actAllB_rot_swap (rotMat x (ω (P.slab i))) (su2 α β γ)
        (hRu (P.slab i)) (hRdet (P.slab i)) (hgdet α β γ)
        (by have := P.hk i; omega) (hsuppc i) (htop i) a1 a2
      rw [rotMat_quad_eq_polyF] at hhi
      have hrest : ∏ j ∈ Finset.univ.erase i,
            cinnerB (φR j) (actAllB (su2 α β γ) (if h : j = i then h ▸ swapStateB a1 a2 (h.symm ▸ φR i) else φR j)) =
          ∏ j ∈ Finset.univ.erase i, ((polyF x (ω (P.slab j)) α β γ) ^ (P.blkSize j) * (mB j : ℂ)) :=
        Finset.prod_congr rfl fun j hj => by
          rw [dite_eq_right (Finset.mem_erase.mp hj).1]; exact hblk_diag j α β γ
      dsimp only [φR] at hrest ⊢
      have hhi' : cinnerB (actAllB (rotMat x (ω (P.slab i))) fun S => (φ i S : ℂ))
            (actAllB (su2 α β γ) (swapStateB a1 a2 (actAllB (rotMat x (ω (P.slab i))) fun S => (φ i S : ℂ)))) =
          (polyF x (ω (P.slab i)) α β γ) ^ P.blkSize i *
            cinnerB (fun S => (φ i S : ℂ)) (swapStateB a1 a2 fun S => (φ i S : ℂ)) :=
        hhi.trans (by dsimp only [blkSize])
      rw [hhi', hrest, Finset.prod_mul_distrib, ← hprod_poly α β γ,
        ← Finset.mul_prod_erase Finset.univ (fun j => (polyF x (ω (P.slab j)) α β γ) ^ P.blkSize j) (Finset.mem_univ i)]
      ring
    have hdiff_c : ∀ α β γ : ℝ,
        cinner ψ (actAll (su2 α β γ) ψ) - cinner ψ (actAll (su2 α β γ) (swapState e.1 (tp e) ψ)) =
        (((1 / 2 : ℝ) * P.edgeIntEnergy φ i e * (∏ j : P.Idx, mB j) / mB i : ℝ) : ℂ) *
          ∏ s : Fin z, (polyF x (ω s) α β γ) ^ P.slabM s := fun α β γ => by
      rw [hnorm_fn α β γ, hsw_val α β γ]
      have hre_sw : (cinnerB (fun S => (φ i S : ℂ)) (fun S => (φ i S : ℂ)) -
            cinnerB (fun S => (φ i S : ℂ)) (swapStateB a1 a2 (fun S => (φ i S : ℂ)))) =
          (((1 / 2 : ℝ) * P.edgeIntEnergy φ i e : ℝ) : ℂ) := by
        rw [P.edgeIntEnergy_eq φ i e a1 a2 he1 he2]
        unfold cinnerB swapStateB
        have hperm : ∑ S : Finset (P.site i), (φ i (S.image (Equiv.swap a1 a2))) ^ 2 =
            ∑ S : Finset (P.site i), (φ i S) ^ 2 :=
          (Finset.sum_congr rfl fun (S : Finset (P.site i)) _ => by
            congr 2; ext x; simp only [Equiv.finsetCongr_apply, Finset.mem_map_equiv, Finset.mem_image]
            exact ⟨by rintro ⟨a, ha, rfl⟩; rwa [Equiv.symm_apply_apply],
              fun hx => ⟨Equiv.swap a1 a2 x, hx, Equiv.swap_apply_self _ _ _⟩⟩).trans
            (Equiv.sum_comp (Equiv.swap a1 a2).finsetCongr (fun S => (φ i S) ^ 2))
        have hreal : (1 / 2 : ℝ) * ∑ S : Finset (P.site i), (φ i (S.image (Equiv.swap a1 a2)) - φ i S) ^ 2 =
            (∑ S : Finset (P.site i), φ i S ^ 2) - ∑ S : Finset (P.site i), φ i S * φ i (S.image (Equiv.swap a1 a2)) := by
          have hexp : ∑ S : Finset (P.site i), (φ i (S.image (Equiv.swap a1 a2)) - φ i S) ^ 2 =
              (∑ S : Finset (P.site i), φ i (S.image (Equiv.swap a1 a2)) ^ 2) +
              (∑ S : Finset (P.site i), φ i S ^ 2) -
              2 * ∑ S : Finset (P.site i), φ i S * φ i (S.image (Equiv.swap a1 a2)) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rw [hexp, hperm]; ring
        rw [hreal]; push_cast; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun (S : Finset (P.site i)) _ => by rw [Complex.star_def, Complex.conj_ofReal]; ring
      have hprod_eq : (∏ j : P.Idx, mB j) / mB i = ∏ j ∈ Finset.univ.erase i, mB j := by
        rw [← Finset.mul_prod_erase Finset.univ mB (Finset.mem_univ i),
          mul_div_cancel_left₀ _ (hmass_pos i).ne']
      rw [mul_div_assoc ((1 / 2 : ℝ) * P.edgeIntEnergy φ i e), hprod_eq]
      have hfac : ((∏ j : P.Idx, mB j : ℝ) : ℂ) -
            cinnerB (fun S => (φ i S : ℂ)) (swapStateB a1 a2 (fun S => (φ i S : ℂ))) *
              ∏ j ∈ Finset.univ.erase i, (mB j : ℂ) =
          (cinnerB (fun S => (φ i S : ℂ)) (fun S => (φ i S : ℂ)) -
            cinnerB (fun S => (φ i S : ℂ)) (swapStateB a1 a2 (fun S => (φ i S : ℂ)))) *
              ∏ j ∈ Finset.univ.erase i, (mB j : ℂ) := by
        rw [hci_self i, sub_mul, Complex.ofReal_prod,
          ← Finset.mul_prod_erase Finset.univ (fun j => (mB j : ℂ)) (Finset.mem_univ i)]
      calc _ = (((∏ j : P.Idx, mB j : ℝ) : ℂ) -
                cinnerB (fun S => (φ i S : ℂ)) (swapStateB a1 a2 (fun S => (φ i S : ℂ))) *
                  ∏ j ∈ Finset.univ.erase i, (mB j : ℂ)) * ∏ s, (polyF x (ω s) α β γ) ^ P.slabM s := by ring
        _ = (((1 / 2 : ℝ) * P.edgeIntEnergy φ i e : ℝ) : ℂ) * (∏ j ∈ Finset.univ.erase i, (mB j : ℂ)) *
              ∏ s, (polyF x (ω s) α β γ) ^ P.slabM s := by rw [hfac, hre_sw]
        _ = _ := by push_cast; ring
    dsimp [edgeTerm]
    have hpull : hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
          (cinner ψ (actAll (su2 α β γ) ψ) - cinner ψ (actAll (su2 α β γ) (swapState e.1 (tp e) ψ)))) =
        (((1 / 2 : ℝ) * P.edgeIntEnergy φ i e * (∏ j : P.Idx, mB j) / mB i : ℝ) : ℂ) *
          hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
            ∏ s : Fin z, (polyF x (ω s) α β γ) ^ P.slabM s) :=
      (congrArg hopfInt (funext fun α => funext fun β => funext fun γ => by
        rw [hdiff_c α β γ]; ring)).trans (hopfInt_const_mul' _ _)
    simp_rw [← Complex.star_def]
    refine (congrArg (fun z : ℂ => (1 / 2 : ℝ) * z.re) hpull).trans ?_
    rw [Complex.re_ofReal_mul]; dsimp [Ig]; ring
  -- Bound each cross-block edge using Pauli Fierz + `hdel_bd`.
  have hcross_bd : ∀ e : Ed l, (P.equiv.symm e.1).1 ≠ (P.equiv.symm (tp e)).1 →
      edgeTerm e ≤
      (1 / 2 : ℝ) * (∏ j : P.Idx, mB j) * Ig *
        ((∑ S ∈ Finset.univ.filter (fun S : Finset (P.site (P.equiv.symm e.1).1) => (P.equiv.symm e.1).2 ∈ S),
            φ (P.equiv.symm e.1).1 S ^ 2) / mB (P.equiv.symm e.1).1 +
         (∑ S ∈ Finset.univ.filter (fun S : Finset (P.site (P.equiv.symm (tp e)).1) => (P.equiv.symm (tp e)).2 ∈ S),
            φ (P.equiv.symm (tp e)).1 S ^ 2) / mB (P.equiv.symm (tp e)).1) +
      5 * x * (1 - x) * ‖ω (P.slab (P.equiv.symm (tp e)).1) - ω (P.slab (P.equiv.symm e.1).1)‖ ^ 2 *
        (∏ j : P.Idx, mB j) * Ig := by
    intro e hne
    set i1 := (P.equiv.symm e.1).1; set a1 := (P.equiv.symm e.1).2
    set i2 := (P.equiv.symm (tp e)).1; set a2 := (P.equiv.symm (tp e)).2
    have hpe1 : e.1 = P.equiv ⟨i1, a1⟩ := (Equiv.apply_symm_apply P.equiv e.1).symm
    have hpe2 : tp e = P.equiv ⟨i2, a2⟩ := (Equiv.apply_symm_apply P.equiv (tp e)).symm
    have hne_xy : e.1 ≠ tp e := fun he => hne (congrArg (fun u => (P.equiv.symm u).1) he)
    let occ1 : ℝ := ∑ S ∈ Finset.univ.filter (fun S : Finset (P.site i1) => a1 ∈ S), φ i1 S ^ 2
    let occ2 : ℝ := ∑ S ∈ Finset.univ.filter (fun S : Finset (P.site i2) => a2 ∈ S), φ i2 S ^ 2
    let ρ1 : ℝ := occ1 / mB i1; let ρ2 : ℝ := occ2 / mB i2
    have hm1 := hmass_pos i1; have hm2 := hmass_pos i2
    have hρ1_0 : 0 ≤ ρ1 := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm1.le
    have hρ2_0 : 0 ≤ ρ2 := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm2.le
    have hρ1_1 : ρ1 ≤ 1 := (div_le_one hm1).mpr (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)
    have hρ2_1 : ρ2 ≤ 1 := (div_le_one hm2).mpr (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)
    have hpauli_sum : ∀ α β γ : ℝ,
        cinner ψ (actAll (su2 α β γ) ψ) - cinner ψ (actAll (su2 α β γ) (swapState e.1 (tp e) ψ)) =
        (((1 - (1 - 2 * ρ1) * (1 - 2 * ρ2)) / 2 * (∏ j : P.Idx, mB j) : ℝ) : ℂ) *
          (∏ s : Fin z, (polyF x (ω s) α β γ) ^ P.slabM s) +
        (((1 - 2 * ρ1) * (1 - 2 * ρ2) * x * (1 - x) * ‖ω (P.slab i2) - ω (P.slab i1)‖ ^ 2 *
          (∏ j : P.Idx, mB j) : ℝ) : ℂ) *
          (∏ s : Fin z, (polyF x (ω s) α β γ) ^ (P.slabM s - (if s = P.slab i1 then 1 else 0) - (if s = P.slab i2 then 1 else 0))) := by
      intro α β γ
      let siteOp (a : Fin 3) : CState l :=
        P.prodState (fun i =>
          if h1 : i = i1 then h1 ▸ actSiteB (pauli a) a1 (h1.symm ▸ φR i1)
          else if h2 : i = i2 then h2 ▸ actSiteB (pauli a) a2 (h2.symm ▸ φR i2)
          else φR i)
      have hsw_eq : swapState e.1 (tp e) ψ = (1 / 2 : ℂ) • (ψ + ∑ a : Fin 3, siteOp a) := by
        have h := swapStateB_eq_pauli e.1 (tp e) hne_xy ψ
        change swapStateB e.1 (tp e) ψ = _
        rw [h]; congr 2; refine Finset.sum_congr rfl fun a _ => ?_
        have hs2 := P.actSite_prodState_eq (pauli a) i2 a2 φR
        have hs1 := P.actSite_prodState_eq (pauli a) i1 a1
          (fun i => if h2 : i = i2 then h2 ▸ actSiteB (pauli a) a2 (h2.symm ▸ φR i2) else φR i)
        change (fun A => ∑ r1 : Fin 2, pauli a (indB A e.1) r1 *
            (fun B => ∑ r2 : Fin 2, pauli a (indB B (tp e)) r2 *
              ψ (if r2 = 1 then insert (tp e) B else B.erase (tp e)))
            (if r1 = 1 then insert e.1 A else A.erase e.1)) = siteOp a
        have hstep1 : (fun A => ∑ r1 : Fin 2, pauli a (indB A e.1) r1 *
              (fun B => ∑ r2 : Fin 2, pauli a (indB B (tp e)) r2 *
                ψ (if r2 = 1 then insert (tp e) B else B.erase (tp e)))
              (if r1 = 1 then insert e.1 A else A.erase e.1)) =
            actSiteB (pauli a) (P.equiv ⟨i1, a1⟩)
              (actSiteB (pauli a) (P.equiv ⟨i2, a2⟩) (P.prodState φR)) := by
          rw [← hpe1, ← hpe2]; rfl
        have hs2' : actSiteB (pauli a) (P.equiv ⟨i2, a2⟩) (P.prodState φR) = _ := hs2
        have hs1' : actSiteB (pauli a) (P.equiv ⟨i1, a1⟩)
            (P.prodState fun i => if h2 : i = i2 then h2 ▸ actSiteB (pauli a) a2 (h2.symm ▸ φR i2) else φR i) = _ := hs1
        rw [hstep1, hs2', hs1']; dsimp [siteOp]; congr 1; funext i
        by_cases hi1 : i = i1
        · subst hi1; simp [hne]
        · by_cases hi2 : i = i2 <;> simp [hi1, hi2, hne.symm]
      have hact_site : ∀ a : Fin 3,
          cinner ψ (actAll (su2 α β γ) (siteOp a)) =
          (∑ i : Fin 2, ∑ j : Fin 2, star (rotMat x (ω (P.slab i1)) i 0) * (su2 α β γ * pauli a) i j * rotMat x (ω (P.slab i1)) j 0) *
          (∑ i : Fin 2, ∑ j : Fin 2, star (rotMat x (ω (P.slab i2)) i 0) * (su2 α β γ * pauli a) i j * rotMat x (ω (P.slab i2)) j 0) *
          (((1 - 2 * ρ1) * (1 - 2 * ρ2) * (∏ j : P.Idx, mB j) : ℝ) : ℂ) *
          (∏ s : Fin z, (polyF x (ω s) α β γ) ^ (P.slabM s - (if s = P.slab i1 then 1 else 0) - (if s = P.slab i2 then 1 else 0))) := by
        intro a; dsimp [siteOp]; rw [P.actAll_prodState_eq, P.cinner_prodState_eq,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i1),
          ← Finset.mul_prod_erase (Finset.univ.erase i1) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
        simp only [dite_true, hne.symm, dite_false]
        have hu1 := actAllB_rot_traceless (rotMat x (ω (P.slab i1))) (su2 α β γ) (pauli a)
          (hRu (P.slab i1)) (hRdet (P.slab i1)) (hgdet α β γ) (pauli_traceless a)
          (P.hk i1) (hsuppc i1) (htop i1) a1
        have hu2 := actAllB_rot_traceless (rotMat x (ω (P.slab i2))) (su2 α β γ) (pauli a)
          (hRu (P.slab i2)) (hRdet (P.slab i2)) (hgdet α β γ) (pauli_traceless a)
          (P.hk i2) (hsuppc i2) (htop i2) a2
        have hq1 := rotMat_quad_eq_polyF x (ω (P.slab i1)) α β γ
        have hq2 := rotMat_quad_eq_polyF x (ω (P.slab i2)) α β γ
        dsimp only at hu1 hu2
        rw [hq1, hci_self i1] at hu1
        rw [hq2, hci_self i2] at hu2
        have hd1 : (∑ S ∈ Finset.univ.filter (fun S : Finset (P.site i1) => a1 ∈ S), star (φ i1 S : ℂ) * (φ i1 S : ℂ)) = (occ1 : ℂ) := by
          dsimp [occ1]; push_cast; exact Finset.sum_congr rfl fun S _ => by rw [Complex.conj_ofReal, sq]
        have hd2 : (∑ S ∈ Finset.univ.filter (fun S : Finset (P.site i2) => a2 ∈ S), star (φ i2 S : ℂ) * (φ i2 S : ℂ)) = (occ2 : ℂ) := by
          dsimp [occ2]; push_cast; exact Finset.sum_congr rfl fun S _ => by rw [Complex.conj_ofReal, sq]
        rw [hd1] at hu1; rw [hd2] at hu2
        have hrest : ∏ i ∈ (Finset.univ.erase i1).erase i2,
              cinnerB (φR i) (actAllB (su2 α β γ) (if h1 : i = i1 then h1 ▸ actSiteB (pauli a) a1 (h1.symm ▸ φR i1)
                else if h2 : i = i2 then h2 ▸ actSiteB (pauli a) a2 (h2.symm ▸ φR i2) else φR i)) =
            (∏ i ∈ (Finset.univ.erase i1).erase i2, (polyF x (ω (P.slab i)) α β γ) ^ (P.blkSize i)) *
            (∏ i ∈ (Finset.univ.erase i1).erase i2, (mB i : ℂ)) := by
          rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i hi => ?_
          have hni2 : i ≠ i2 := (Finset.mem_erase.mp hi).1
          have hni1 : i ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          rw [dite_eq_right hni1, dite_eq_right hni2]; exact hblk_diag i α β γ
        have hm1_e : (mB i1 : ℂ) - 2 * (occ1 : ℂ) = (((1 - 2 * ρ1) * mB i1 : ℝ) : ℂ) := by
          have : mB i1 - 2 * occ1 = (1 - 2 * ρ1) * mB i1 := by
            dsimp [ρ1]; rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hm1.ne']
          exact_mod_cast this
        have hm2_e : (mB i2 : ℂ) - 2 * (occ2 : ℂ) = (((1 - 2 * ρ2) * mB i2 : ℝ) : ℂ) := by
          have : mB i2 - 2 * occ2 = (1 - 2 * ρ2) * mB i2 := by
            dsimp [ρ2]; rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hm2.ne']
          exact_mod_cast this
        have hm_all : (mB i1 : ℂ) * (mB i2 : ℂ) * ∏ i ∈ (Finset.univ.erase i1).erase i2, (mB i : ℂ) =
            ((∏ j : P.Idx, mB j : ℝ) : ℂ) := by
          rw [Complex.ofReal_prod,
            ← Finset.mul_prod_erase Finset.univ (fun j => (mB j : ℂ)) (Finset.mem_univ i1),
            ← Finset.mul_prod_erase (Finset.univ.erase i1) (fun j => (mB j : ℂ)) (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
          ring
        have hblk1 : Fintype.card (P.site i1) - 2 * P.deg i1 - 1 = P.blkSize i1 - 1 := by unfold blkSize; rfl
        have hblk2 : Fintype.card (P.site i2) - 2 * P.deg i2 - 1 = P.blkSize i2 - 1 := by unfold blkSize; rfl
        rw [hblk1] at hu1; rw [hblk2] at hu2
        rw [hu1, hu2, hm1_e, hm2_e, hrest, ← hprod_poly_erase2 i1 i2 hne α β γ]
        calc _ = (∑ i, ∑ j, star (rotMat x (ω (P.slab i1)) i 0) * (su2 α β γ * pauli a) i j * rotMat x (ω (P.slab i1)) j 0) *
                (∑ i, ∑ j, star (rotMat x (ω (P.slab i2)) i 0) * (su2 α β γ * pauli a) i j * rotMat x (ω (P.slab i2)) j 0) *
                (((1 - 2 * ρ1) * (1 - 2 * ρ2) : ℝ) : ℂ) *
                ((mB i1 : ℂ) * (mB i2 : ℂ) * ∏ i ∈ (Finset.univ.erase i1).erase i2, (mB i : ℂ)) *
                (polyF x (ω (P.slab i1)) α β γ ^ (P.blkSize i1 - 1) * polyF x (ω (P.slab i2)) α β γ ^ (P.blkSize i2 - 1) *
                  ∏ i ∈ (Finset.univ.erase i1).erase i2, polyF x (ω (P.slab i)) α β γ ^ P.blkSize i) := by
                push_cast; ring
          _ = _ := by rw [hm_all, hprod_poly_erase2 i1 i2 hne α β γ]; simp only [Complex.ofReal_mul, Complex.star_def]; ring
      have hlin_sw : cinner ψ (actAll (su2 α β γ) (swapState e.1 (tp e) ψ)) =
          (1 / 2 : ℂ) * (cinner ψ (actAll (su2 α β γ) ψ) + ∑ a : Fin 3, cinner ψ (actAll (su2 α β γ) (siteOp a))) := by
        have hact_add : ∀ u v : CState l, actAll (su2 α β γ) (u + v) = actAll (su2 α β γ) u + actAll (su2 α β γ) v :=
          fun u v => funext fun A => by
            unfold actAll; change ∑ B, _ * (u B + v B) = _
            simp_rw [mul_add, Finset.sum_add_distrib]; rfl
        have hact_smul : ∀ (c : ℂ) (u : CState l), actAll (su2 α β γ) (c • u) = c • actAll (su2 α β γ) u :=
          fun c u => funext fun A => by
            unfold actAll; change ∑ B, _ * (c * u B) = c * ∑ B, _
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        have hci_add : ∀ u v : CState l, cinner ψ (u + v) = cinner ψ u + cinner ψ v :=
          fun u v => by
            unfold cinner; change ∑ A, star (ψ A) * (u A + v A) = _
            simp_rw [mul_add, Finset.sum_add_distrib]; rfl
        have hci_smul : ∀ (c : ℂ) (u : CState l), cinner ψ (c • u) = c * cinner ψ u :=
          fun c u => by
            unfold cinner; change ∑ A, star (ψ A) * (c * u A) = c * ∑ A, _
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        have hsum3 : (∑ a : Fin 3, siteOp a) = siteOp 0 + (siteOp 1 + siteOp 2) := by
          funext A; change ∑ a : Fin 3, siteOp a A = _; rw [Fin.sum_univ_three]; change _ = siteOp 0 A + (siteOp 1 A + siteOp 2 A); ring
        rw [hsw_eq, hsum3, hact_smul (1 / 2 : ℂ), hact_add, hact_add, hact_add]
        exact (hci_smul (1 / 2 : ℂ) _).trans (congrArg ((1 / 2 : ℂ) * ·)
          ((hci_add _ _).trans (by
            rw [Fin.sum_univ_three]
            exact congrArg (cinner ψ (actAll (su2 α β γ) ψ) + ·)
              ((hci_add _ _).trans ((congrArg (cinner ψ (actAll (su2 α β γ) (siteOp 0)) + ·) (hci_add _ _)).trans (add_assoc _ _ _).symm)))))
      rw [hlin_sw]; simp_rw [hact_site, ← Finset.sum_mul]
      have hfierz : ∑ a : Fin 3,
          (∑ i : Fin 2, ∑ j : Fin 2, star (rotMat x (ω (P.slab i1)) i 0) * (su2 α β γ * pauli a) i j * rotMat x (ω (P.slab i1)) j 0) *
          (∑ i : Fin 2, ∑ j : Fin 2, star (rotMat x (ω (P.slab i2)) i 0) * (su2 α β γ * pauli a) i j * rotMat x (ω (P.slab i2)) j 0) =
          polyF x (ω (P.slab i1)) α β γ * polyF x (ω (P.slab i2)) α β γ -
          2 * ((x * (1 - x) * ‖ω (P.slab i2) - ω (P.slab i1)‖ ^ 2 : ℝ) : ℂ) := by
        have h := pauli_fierz (su2 α β γ) (fun i => rotMat x (ω (P.slab i1)) i 0) (fun i => rotMat x (ω (P.slab i2)) i 0)
        have hdet_r := detV_rotMat hx0 hx1 (ω (P.slab i1)) (ω (P.slab i2))
        rw [rotMat_quad_eq_polyF, rotMat_quad_eq_polyF, hgdet α β γ, mul_one, mul_assoc 2, hdet_r] at h
        exact h
      rw [show (∑ a : Fin 3,
          (∑ i : Fin 2, ∑ j : Fin 2, star (rotMat x (ω (P.slab i1)) i 0) * (su2 α β γ * pauli a) i j * rotMat x (ω (P.slab i1)) j 0) *
          (∑ i : Fin 2, ∑ j : Fin 2, star (rotMat x (ω (P.slab i2)) i 0) * (su2 α β γ * pauli a) i j * rotMat x (ω (P.slab i2)) j 0)) =
          polyF x (ω (P.slab i1)) α β γ * polyF x (ω (P.slab i2)) α β γ -
          2 * ((x * (1 - x) * ‖ω (P.slab i2) - ω (P.slab i1)‖ ^ 2 : ℝ) : ℂ) from hfierz, hnorm_fn α β γ]
      have hpow_re : (polyF x (ω (P.slab i1)) α β γ) ^ (P.blkSize i1) *
          (polyF x (ω (P.slab i2)) α β γ) ^ (P.blkSize i2) *
          ∏ i ∈ (Finset.univ.erase i1).erase i2, (polyF x (ω (P.slab i)) α β γ) ^ (P.blkSize i) =
          ∏ s : Fin z, (polyF x (ω s) α β γ) ^ P.slabM s := by
        rw [← hprod_poly α β γ,
          ← Finset.mul_prod_erase Finset.univ (fun i => (polyF x (ω (P.slab i)) α β γ) ^ P.blkSize i) (Finset.mem_univ i1),
          ← Finset.mul_prod_erase (Finset.univ.erase i1) (fun i => (polyF x (ω (P.slab i)) α β γ) ^ P.blkSize i)
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
        ring
      have hsub_pow : polyF x (ω (P.slab i1)) α β γ * polyF x (ω (P.slab i2)) α β γ *
            ∏ s : Fin z, (polyF x (ω s) α β γ) ^ (P.slabM s - (if s = P.slab i1 then 1 else 0) - (if s = P.slab i2 then 1 else 0)) =
          ∏ s : Fin z, (polyF x (ω s) α β γ) ^ P.slabM s := by
        rw [← hprod_poly_erase2 i1 i2 hne α β γ, ← hpow_re]
        have hb1 : 1 ≤ P.blkSize i1 := by unfold blkSize; have := P.hk i1; omega
        have hb2 : 1 ≤ P.blkSize i2 := by unfold blkSize; have := P.hk i2; omega
        have hp1 : polyF x (ω (P.slab i1)) α β γ * (polyF x (ω (P.slab i1)) α β γ) ^ (P.blkSize i1 - 1) =
            (polyF x (ω (P.slab i1)) α β γ) ^ P.blkSize i1 := by
          conv_rhs => rw [show P.blkSize i1 = (P.blkSize i1 - 1) + 1 by omega, pow_succ]; ring
        have hp2 : polyF x (ω (P.slab i2)) α β γ * (polyF x (ω (P.slab i2)) α β γ) ^ (P.blkSize i2 - 1) =
            (polyF x (ω (P.slab i2)) α β γ) ^ P.blkSize i2 := by
          conv_rhs => rw [show P.blkSize i2 = (P.blkSize i2 - 1) + 1 by omega, pow_succ]; ring
        calc _ = (polyF x (ω (P.slab i1)) α β γ * (polyF x (ω (P.slab i1)) α β γ) ^ (P.blkSize i1 - 1)) *
                  (polyF x (ω (P.slab i2)) α β γ * (polyF x (ω (P.slab i2)) α β γ) ^ (P.blkSize i2 - 1)) *
                  ∏ i ∈ (Finset.univ.erase i1).erase i2, (polyF x (ω (P.slab i)) α β γ) ^ P.blkSize i := by ring
          _ = _ := by rw [hp1, hp2]
      calc _ = (1 / 2 : ℂ) * (((∏ j : P.Idx, mB j : ℝ) : ℂ) * ∏ s, (polyF x (ω s) α β γ) ^ P.slabM s) -
                (1 / 2 : ℂ) * (((1 - 2 * ρ1) * (1 - 2 * ρ2) * (∏ j : P.Idx, mB j) : ℝ) : ℂ) *
                  (polyF x (ω (P.slab i1)) α β γ * polyF x (ω (P.slab i2)) α β γ *
                    ∏ s, (polyF x (ω s) α β γ) ^ (P.slabM s - (if s = P.slab i1 then 1 else 0) - (if s = P.slab i2 then 1 else 0))) +
                (((1 - 2 * ρ1) * (1 - 2 * ρ2) * x * (1 - x) * ‖ω (P.slab i2) - ω (P.slab i1)‖ ^ 2 *
                  (∏ j : P.Idx, mB j) : ℝ) : ℂ) *
                  ∏ s, (polyF x (ω s) α β γ) ^ (P.slabM s - (if s = P.slab i1 then 1 else 0) - (if s = P.slab i2 then 1 else 0)) := by
              push_cast; ring
        _ = _ := by rw [hsub_pow]; push_cast; ring
    dsimp [edgeTerm]
    set c1 : ℝ := (1 - (1 - 2 * ρ1) * (1 - 2 * ρ2)) / 2 * (∏ j : P.Idx, mB j)
    set c2 : ℝ := (1 - 2 * ρ1) * (1 - 2 * ρ2) * x * (1 - x) * ‖ω (P.slab i2) - ω (P.slab i1)‖ ^ 2 * (∏ j : P.Idx, mB j)
    have hpull : hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
          (cinner ψ (actAll (su2 α β γ) ψ) - cinner ψ (actAll (su2 α β γ) (swapState e.1 (tp e) ψ)))) =
        (c1 : ℂ) * hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
          ∏ s : Fin z, (polyF x (ω s) α β γ) ^ P.slabM s) +
        (c2 : ℂ) * hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
          ∏ s : Fin z, (polyF x (ω s) α β γ) ^ (P.slabM s - (if s = P.slab i1 then 1 else 0) - (if s = P.slab i2 then 1 else 0))) := by
      have hrew : (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
            (cinner ψ (actAll (su2 α β γ) ψ) - cinner ψ (actAll (su2 α β γ) (swapState e.1 (tp e) ψ)))) =
          fun α β γ => (c1 : ℂ) * ((star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) * ∏ s, (polyF x (ω s) α β γ) ^ P.slabM s) +
            (c2 : ℂ) * ((star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
              ∏ s, (polyF x (ω s) α β γ) ^ (P.slabM s - (if s = P.slab i1 then 1 else 0) - (if s = P.slab i2 then 1 else 0))) :=
        funext fun α => funext fun β => funext fun γ => by rw [hpauli_sum α β γ]; ring
      rw [hrew, hopfInt_add _ _ (continuous_const.mul (continuous_prod_pow_polyF x ω _ _))
        (continuous_const.mul (continuous_prod_pow_polyF x ω _ _)),
        hopfInt_const_mul', hopfInt_const_mul']
    refine (congrArg (fun z : ℂ => (1 / 2 : ℝ) * z.re) hpull).trans_le ?_
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have hc1_le : c1 ≤ (ρ1 + ρ2) * (∏ j : P.Idx, mB j) := by
      dsimp [c1]
      have : (1 - (1 - 2 * ρ1) * (1 - 2 * ρ2)) / 2 = ρ1 + ρ2 - 2 * ρ1 * ρ2 := by ring
      rw [this]; nlinarith only [mul_nonneg hρ1_0 hρ2_0, hprod_mB_pos]
    have hc2_re : c2 * (hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
          ∏ s : Fin z, (polyF x (ω s) α β γ) ^ (P.slabM s - (if s = P.slab i1 then 1 else 0) - (if s = P.slab i2 then 1 else 0)))).re ≤
        10 * x * (1 - x) * ‖ω (P.slab i2) - ω (P.slab i1)‖ ^ 2 * (∏ j : P.Idx, mB j) * Ig := by
      have habs_ρ : |(1 - 2 * ρ1) * (1 - 2 * ρ2)| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
          (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
      have hc2_abs : |c2| ≤ x * (1 - x) * ‖ω (P.slab i2) - ω (P.slab i1)‖ ^ 2 * (∏ j : P.Idx, mB j) := by
        have hr_nn : 0 ≤ x * (1 - x) * ‖ω (P.slab i2) - ω (P.slab i1)‖ ^ 2 * (∏ j : P.Idx, mB j) :=
          mul_nonneg (mul_nonneg (mul_nonneg hx0 (by linarith)) (sq_nonneg _)) hprod_mB_pos.le
        rw [show c2 = ((1 - 2 * ρ1) * (1 - 2 * ρ2)) * (x * (1 - x) * ‖ω (P.slab i2) - ω (P.slab i1)‖ ^ 2 * (∏ j : P.Idx, mB j)) by dsimp [c2]; ring,
          abs_mul, abs_of_nonneg hr_nn]
        exact mul_le_of_le_one_left hr_nn habs_ρ
      have hre_le := (Complex.abs_re_le_norm _).trans (hdel_bd (P.slab i1) (P.slab i2))
      calc _ ≤ |c2 * (hopfInt _).re| := le_abs_self _
        _ = |c2| * |(hopfInt _).re| := abs_mul _ _
        _ ≤ (x * (1 - x) * ‖ω (P.slab i2) - ω (P.slab i1)‖ ^ 2 * (∏ j : P.Idx, mB j)) * (10 * Ig) :=
            mul_le_mul hc2_abs hre_le (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have ht1 := mul_le_mul_of_nonneg_right hc1_le hIg_pos.le
    dsimp [Ig, ρ1, ρ2, occ1, occ2] at ht1 hc2_re ⊢
    linarith only [ht1, hc2_re]
  -- Sum over all edges `e : Ed l` and divide by `cnormSq (projS l p ψ)`.
  have hsum_le : ∑ e : Ed l, edgeTerm e ≤
      ((∏ j : P.Idx, mB j) * Ig) * ((∑ i : P.Idx, (eInt i + dB i) / mB i) + twist) := by
    let Eint := Finset.univ.filter (fun e : Ed l => (P.equiv.symm e.1).1 = (P.equiv.symm (tp e)).1)
    let Ecr := Finset.univ.filter (fun e : Ed l => (P.equiv.symm e.1).1 ≠ (P.equiv.symm (tp e)).1)
    have hsplit : ∑ e : Ed l, edgeTerm e = (∑ e ∈ Eint, edgeTerm e) + (∑ e ∈ Ecr, edgeTerm e) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
    have hsum_int : ∑ e ∈ Eint, edgeTerm e = ((∏ j : P.Idx, mB j) * Ig) * ∑ i : P.Idx, eInt i / mB i := by
      have hfib : ∑ e ∈ Eint, edgeTerm e = ∑ i : P.Idx, ∑ e ∈ Eint.filter (fun e => (P.equiv.symm e.1).1 = i), edgeTerm e := by
        symm
        exact Finset.sum_fiberwise_of_maps_to (s := Eint) (t := Finset.univ)
          (g := fun e : Ed l => (P.equiv.symm e.1).1) (fun _ _ => Finset.mem_univ _) edgeTerm
      rw [hfib, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      have heq_e : ∑ e ∈ Eint.filter (fun e => (P.equiv.symm e.1).1 = i), edgeTerm e =
          ∑ e ∈ Eint.filter (fun e => (P.equiv.symm e.1).1 = i),
            (1 / 4 : ℝ) * P.edgeIntEnergy φ i e * (∏ j : P.Idx, mB j) / mB i * Ig :=
        Finset.sum_congr rfl fun e he => by
          have hi1 := (Finset.mem_filter.mp he).2
          have hi2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.symm.trans hi1
          exact hintra_bd e i hi1 hi2
      rw [heq_e]
      have hfull : ∑ e ∈ Eint.filter (fun e => (P.equiv.symm e.1).1 = i), P.edgeIntEnergy φ i e =
          ∑ e : Ed l, P.edgeIntEnergy φ i e :=
        Finset.sum_subset (Finset.subset_univ _) fun e _ hn =>
          P.edgeIntEnergy_ne φ i e fun ⟨h1, h2⟩ => hn (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.trans h2.symm⟩, h1⟩)
      dsimp [eInt]
      calc _ = ((1 / 4 : ℝ) * (∑ e ∈ Eint.filter (fun e => (P.equiv.symm e.1).1 = i), P.edgeIntEnergy φ i e)) *
                ((∏ j : P.Idx, mB j) * Ig / mB i) := by
              rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [hfull]; ring
    have hsum_cr : ∑ e ∈ Ecr, edgeTerm e ≤ ((∏ j : P.Idx, mB j) * Ig) * ((∑ i : P.Idx, dB i / mB i) + twist) := by
      refine (Finset.sum_le_sum fun e he => hcross_bd e (Finset.mem_filter.mp he).2).trans_eq ?_
      rw [Finset.sum_add_distrib]
      have hocc_eq : ∀ e ∈ Ecr,
          (∑ S ∈ Finset.univ.filter (fun S : Finset (P.site (P.equiv.symm e.1).1) => (P.equiv.symm e.1).2 ∈ S),
              φ (P.equiv.symm e.1).1 S ^ 2) / mB (P.equiv.symm e.1).1 +
          (∑ S ∈ Finset.univ.filter (fun S : Finset (P.site (P.equiv.symm (tp e)).1) => (P.equiv.symm (tp e)).2 ∈ S),
              φ (P.equiv.symm (tp e)).1 S ^ 2) / mB (P.equiv.symm (tp e)).1 =
          ∑ i : P.Idx, (∑ S ∈ Finset.univ.filter (fun S : Finset (P.site i) =>
            (∃ a, P.equiv ⟨i, a⟩ = e.1 ∧ a ∈ S) ∨ (∃ a, P.equiv ⟨i, a⟩ = tp e ∧ a ∈ S)), φ i S ^ 2) / mB i := by
        intro e he
        have hne := (Finset.mem_filter.mp he).2
        set i1 := (P.equiv.symm e.1).1; set a1 := (P.equiv.symm e.1).2
        set i2 := (P.equiv.symm (tp e)).1; set a2 := (P.equiv.symm (tp e)).2
        have hpe1 : e.1 = P.equiv ⟨i1, a1⟩ := (Equiv.apply_symm_apply P.equiv e.1).symm
        have hpe2 : tp e = P.equiv ⟨i2, a2⟩ := (Equiv.apply_symm_apply P.equiv (tp e)).symm
        have h0 : ∀ i : P.Idx, i ≠ i1 → i ≠ i2 →
            Finset.univ.filter (fun S : Finset (P.site i) =>
              (∃ a, P.equiv ⟨i, a⟩ = e.1 ∧ a ∈ S) ∨ (∃ a, P.equiv ⟨i, a⟩ = tp e ∧ a ∈ S)) = ∅ :=
          fun i h1 h2 => by
            ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            rintro (⟨a, ha, _⟩ | ⟨a, ha, _⟩)
            · exact h1 (Sigma.mk.inj (P.equiv.injective (ha.trans hpe1))).1
            · exact h2 (Sigma.mk.inj (P.equiv.injective (ha.trans hpe2))).1
        have hf1 : Finset.univ.filter (fun S : Finset (P.site i1) =>
              (∃ a, P.equiv ⟨i1, a⟩ = e.1 ∧ a ∈ S) ∨ (∃ a, P.equiv ⟨i1, a⟩ = tp e ∧ a ∈ S)) =
            Finset.univ.filter (fun S : Finset (P.site i1) => a1 ∈ S) := by
          ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨a, ha, hS⟩ | ⟨a, ha, _⟩)
            · have : a = a1 := eq_of_heq (Sigma.mk.inj (P.equiv.injective (ha.trans hpe1))).2; rwa [← this]
            · exact absurd (Sigma.mk.inj (P.equiv.injective (ha.trans hpe2))).1 hne
          · intro hS; left; exact ⟨a1, hpe1.symm, hS⟩
        have hf2 : Finset.univ.filter (fun S : Finset (P.site i2) =>
              (∃ a, P.equiv ⟨i2, a⟩ = e.1 ∧ a ∈ S) ∨ (∃ a, P.equiv ⟨i2, a⟩ = tp e ∧ a ∈ S)) =
            Finset.univ.filter (fun S : Finset (P.site i2) => a2 ∈ S) := by
          ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨a, ha, _⟩ | ⟨a, ha, hS⟩)
            · exact absurd (Sigma.mk.inj (P.equiv.injective (ha.trans hpe1))).1.symm hne
            · have : a = a2 := eq_of_heq (Sigma.mk.inj (P.equiv.injective (ha.trans hpe2))).2; rwa [← this]
          · intro hS; right; exact ⟨a2, hpe2.symm, hS⟩
        symm
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i1),
          ← Finset.add_sum_erase (Finset.univ.erase i1) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
          Finset.sum_eq_zero (s := (Finset.univ.erase i1).erase i2) fun i hi => by
            rw [h0 i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1,
              Finset.sum_empty, zero_div],
          hf1, hf2]
        ring
      have hd_part : ∑ e ∈ Ecr, (1 / 2 : ℝ) * (∏ j : P.Idx, mB j) * Ig *
            ((∑ S ∈ Finset.univ.filter (fun S : Finset (P.site (P.equiv.symm e.1).1) => (P.equiv.symm e.1).2 ∈ S),
                φ (P.equiv.symm e.1).1 S ^ 2) / mB (P.equiv.symm e.1).1 +
             (∑ S ∈ Finset.univ.filter (fun S : Finset (P.site (P.equiv.symm (tp e)).1) => (P.equiv.symm (tp e)).2 ∈ S),
                φ (P.equiv.symm (tp e)).1 S ^ 2) / mB (P.equiv.symm (tp e)).1) =
          ((∏ j : P.Idx, mB j) * Ig) * ∑ i : P.Idx, dB i / mB i := by
        rw [show ∑ e ∈ Ecr, _ = ((1 / 2 : ℝ) * (∏ j : P.Idx, mB j) * Ig) *
            ∑ e ∈ Ecr, ∑ i : P.Idx, (∑ S ∈ Finset.univ.filter (fun S : Finset (P.site i) =>
              (∃ a, P.equiv ⟨i, a⟩ = e.1 ∧ a ∈ S) ∨ (∃ a, P.equiv ⟨i, a⟩ = tp e ∧ a ∈ S)), φ i S ^ 2) / mB i by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e he => by rw [hocc_eq e he]]
        rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [dB]; rw [← Finset.sum_div]; ring
      have ht_part : ∑ e ∈ Ecr, 5 * x * (1 - x) * ‖ω (P.slab (P.equiv.symm (tp e)).1) - ω (P.slab (P.equiv.symm e.1).1)‖ ^ 2 *
            (∏ j : P.Idx, mB j) * Ig = ((∏ j : P.Idx, mB j) * Ig) * twist := by
        dsimp [twist]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hd_part, ht_part]; ring
    rw [hsplit, hsum_int]
    have hadd : ∑ i : P.Idx, (eInt i + dB i) / mB i = (∑ i, eInt i / mB i) + (∑ i, dB i / mB i) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => add_div _ _ _
    rw [hadd]; linarith only [hsum_cr]
  rw [div_le_iff₀ hnorm_pos, hE_sum, hnorm_eq]
  calc ((V (torus l) - 2 * p + 1 : ℕ) : ℝ) * ∑ e : Ed l, edgeTerm e
      ≤ ((V (torus l) - 2 * p + 1 : ℕ) : ℝ) * (((∏ j : P.Idx, mB j) * Ig) * ((∑ i : P.Idx, (eInt i + dB i) / mB i) + twist)) :=
        mul_le_mul_of_nonneg_left hsum_le hK_pos.le
    _ = _ := by ring

end BlockPart

end LowerB1c2

end FerroHelix
