import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.BoxBoundary
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.HermiteLeakage
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.AGL.Tile
import Conjectures.Erdos.P388.Part012
import Conjectures.Erdos.P388.Part042
import Conjectures.Erdos.P388.Part047
import Conjectures.Erdos.P388.Part104
import Conjectures.Erdos.P388.Part105
import Conjectures.Erdos.P388.Part106
import Conjectures.Erdos.P388.Part108
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.GammaCost
section FileGammaCost
section
noncomputable section

namespace Consecutive.Gamma.Correction

open NumberField Real OAI.NumberTheory.ABC.Transport.Hermite
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

variable {m ν b M : ℕ} {K : Type} [Field K] {H : ℝ}

def mixingCost (m ν M : ℕ) : ℝ := log (1 + (m : ℝ) * ν * M)

theorem mixingCost_nonneg (m ν M : ℕ) : 0 ≤ mixingCost m ν M :=
  Real.log_nonneg (le_add_of_nonneg_right (by positivity))

theorem lift_cost [NeZero M] (U : Matrix (Slot m ν) (Slot m ν) (ZMod M)) :
    RowCost K (liftMatrix (𝓞 K) U) (mixingCost m ν M) := by
  intro v i
  have h (j : Slot m ν) : v (liftMatrix (𝓞 K) U i j) ≤ (M : ℝ) := by
    simp only [liftMatrix, Matrix.map_apply, map_natCast, InfinitePlace.map_natCast]
    exact Nat.cast_le.mpr (ZMod.val_lt _).le
  apply (Finset.sum_le_sum (fun j _ => h j)).trans
  rw [mixingCost, Real.exp_log (by positivity), Finset.sum_const, Finset.card_univ,
    show Fintype.card (Slot m ν) = m*ν by simp [Slot], nsmul_eq_mul, Nat.cast_mul]
  exact le_add_of_nonneg_left zero_le_one

theorem patch_cost (b : ℕ) {U : Matrix (Slot m ν) (Slot m ν) (𝓞 K)}
    (hU : RowCost K U H) (hH : 0 ≤ H) : RowCost K (patch b U) H := by
  intro v i
  by_cases hi : i.2.val + b ≤ ν
  · simpa only [patch, Matrix.of_apply, hi, ite_true] using hU v i
  · have h1 : RowCost K (1 : Matrix (Slot m ν) (Slot m ν) (𝓞 K)) H := RowCost.one.mono hH
    simpa only [patch, Matrix.of_apply, hi, ite_false] using h1 v i

def layerCost (m ν M : ℕ) (H : ℝ) : ℝ :=
  10 * m * ν * (log (2 + m) + H) + 2 * mixingCost m ν M

theorem layerCost_nonneg (m ν M : ℕ) (hH : 0 ≤ H) : 0 ≤ layerCost m ν M H := by
  have h := mixingCost_nonneg m ν M
  have hlog : 0 ≤ log (2 + (m : ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
  unfold layerCost
  positivity

theorem corrected_cost [NeZero M] (φ : 𝓞 K →+* ZMod M) (x : 𝓞 K)
    (hH : 0 ≤ H) (hx : ∀ v : InfinitePlace K, v x ≤ exp H) :
    RowCost K (corrected m ν b φ x) (layerCost m ν M H) := by
  have h0 : RowCost K (matrix (m := m) (ν := ν) x)
      (10 * m * ν * (log (2 + m) + H)) := by
    have hr := Hermite.row_cleared (m := m) (ν := ν) x 1 hH (fun v =>
      ⟨hx v, by simpa only [map_one] using (one_le_exp hH)⟩)
    rwa [Hermite.cleared_eq (one_mul x), one_pow, one_smul] at hr
  apply patch_cost b _ (layerCost_nonneg _ _ _ hH)
  unfold mixed normalize
  exact ((RowCost.mul (lift_cost _) h0).mul (lift_cost _)).mono
    (le_of_eq (by unfold layerCost; ring))

end Consecutive.Gamma.Correction
end
end
end FileGammaCost

-- Runs.GammaPacket
section FileGammaPacket
section
noncomputable section

namespace Consecutive.Gamma.Correction

open Polynomial NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder
  OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Transport.Hermite
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

variable {s t D q m ν b M p : ℕ} {a σ : ℝ} {S : Shape s t}

structure Fits (s : ℕ) (a σ : ℝ) (q D m ν : ℕ) : Prop where
  pos : 0 < σ
  small : σ ≤ a / (2 * (s : ℝ)^3)
  large : (s : ℝ)^3 ≤ σ * q
  orders : (ν : ℝ) ≤ σ * q
  degree : D * (4 * (s : ℝ)^2 * q) ≤ (2 * (s : ℝ)^3 * σ / a) * (m * ν)

theorem fits_standard (hs : 2 ≤ s) (ha : 0 < a) (ha' : a ≤ 1/4) (hσ : 0 < σ)
    (hσ' : σ ≤ a / (2 * (s : ℝ)^3)) (hq : (s : ℝ)^3 ≤ σ * q) (D : ℕ) :
    Fits s a σ q D (Hermite.nodes σ D) (Hermite.copies σ q) ∧ 0 < Hermite.copies σ q := by
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have ha1 : a ≤ 1 := ha'.trans (by norm_num)
  have hq1 : 1 ≤ σ * q :=
    (one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans hs')).trans hq
  have hm : 2 * D / σ^2 ≤ Hermite.nodes σ D := Nat.le_ceil _
  have hν : σ * q / 2 ≤ Hermite.copies σ q := (Nat.div_two_lt_floor hq1).le
  refine ⟨⟨hσ, hσ', hq, Nat.floor_le (by positivity), ?_⟩, Nat.floor_pos.mpr hq1⟩
  calc
    _ = D * (2 * 2 * (s : ℝ)^2 * q) := by norm_num
    _ ≤ D * (2 * s * (s : ℝ)^2 * q) := by gcongr
    _ = (2 * (s : ℝ)^3 * σ / 1) * (2 * D / σ^2 * (σ * q / 2)) := by field_simp
    _ ≤ _ := by gcongr

def interpolationLoss (s : ℕ) (a σ : ℝ) := 10 * (s : ℝ)^3 * σ / a

def layerLoss (s ν b : ℕ) (a σ : ℝ) :=
  interpolationLoss s a σ + (b : ℝ) / ν * (8 * (s : ℝ)^2 / a) ^ (s^3 : ℕ)

section Reduction

variable [Fact p.Prime] [NeZero t]

theorem packet_rank (fit : Fits s a σ q D m ν) (P : Packet (Reduct s t p) p)
    (supp : Supports S P a q) (large : m ≤ p)
    {g : G s (Polynomial (W p t (ZMod p)))} (hg : Horizontal S g D) (x : (W p t (ZMod p))) :
    Leaks P (fun j : Slot m ν => Unitriangular.map (evalRingHom (j.1.val : (W p t (ZMod p)))) g)
      (fun j => Unitriangular.map (evalRingHom (x + j.1.val)) g)
      (matrix (W.base x)) (interpolationLoss s a σ) := by
  obtain ⟨plus, sub, size, lift⟩ := supp.curve σ fit.pos fit.small fit.large
  choose w hw hw0 hws using lift g D hg 0
  let node (z : ℤ) := Unitriangular.map (evalRingHom (z : (W p t (ZMod p)))) g
  let line : Line (ZMod p) P.V P.B ν (D * (4 * s^2 * q)) (4 * (s : ℝ)^3 * σ / a) :=
    { F := P.F ∘ node
      π := P.π
      left_inv := fun _ => P.left_inv _
      plus := plus ∘ node
      sub := fun _ => sub _
      size := fun _ => size _
      w := w
      degree := hw
      constantCoeff := fun b v => by
        rw [coeff_zero_eq_eval_zero]
        simpa only [Function.comp_apply, node, Int.cast_zero, map_zero] using hw0 b v
      samples := fun b z h lh => by
        simpa only [Function.comp_apply, node, map_intCast] using hws b (z : (W p t (ZMod p))) h
          ((show (h : ℝ) + 1 ≤ ν by exact_mod_cast lh).trans fit.orders) }
  have hinj : Function.Injective (fun j : Fin m => (j.val : ZMod p)) :=
    fun i j e => Fin.ext (CharP.natCast_injOn_Iio _ p
      (i.isLt.trans_le large) (j.isLt.trans_le large) e)
  obtain ⟨n, hn⟩ := cast_surjective p t x
  change (n : (W p t (ZMod p))) = x at hn
  subst x
  rw [map_intCast]
  suffices bound : Leaks P (fun j : Slot m ν => node j.1.val)
      (fun j => node (n + j.1.val)) (matrix (n : ZMod p)) (interpolationLoss s a σ) by
    simpa only [node, Int.cast_natCast, Int.cast_add] using bound
  apply (line.rank_bound m n hinj).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [show Fintype.card (Slot m ν) = m * ν by simp [OAI.NumberTheory.ABC.Transport.Hermite.Slot], interpolationLoss]
  push_cast
  exact (add_le_add_right fit.degree _).trans (le_of_eq (by ring))

end Reduction

variable {K R : Type} [Field K] [CommRing R] [Algebra (𝓞 K) R] [NeZero t]
    [NeZero M] [Nontrivial (ZMod M)] {H : ℝ}

theorem corrected_good (fit : Fits s a σ q D m ν) (hν : 0 < ν)
    (P : Families s t) (str : P.Strong S a q)
    {g : G s (Polynomial R)} (hg : Horizontal S g D)
    (φ : 𝓞 K →+* ZMod M) {x : 𝓞 K} (hφ : (φ x)^b = 0)
    (hunit : IsUnit (matrix (m := m) (ν := ν) (0 : ZMod M)).det)
    (hH : 0 ≤ H) (hx : ∀ v : InfinitePlace K, v x ≤ Real.exp H) :
    Good K P (fun j : Slot m ν => Unitriangular.map (evalRingHom (j.1.val : R)) g)
      (fun j => Unitriangular.map (evalRingHom (algebraMap (𝓞 K) R x + j.1.val)) g)
      (corrected m ν b φ x) (layerCost m ν M H) (layerLoss s ν b a σ) := by
  refine Good.mk' (corrected_det φ hφ hunit) (corrected_cost φ x hH hx) ?_
  filter_upwards [eventually_ge_atTop m] with p hp _ ρ k
  refine leaks_corrected φ (residue K ρ) hunit ?_ ?_ ?_ hν (str p).dim
  · intro i j e
    simp only [e]
  · intro i j e
    simp only [e]
  · simpa only [← eval_map_curve, map_natCast, map_add, map_mul,
      eval_C_matrix, residue, RingHom.comp_apply] using packet_rank fit _ (str p) hp
        ((hg.map ρ).left k) (ρ (algebraMap (𝓞 K) R x))

end Consecutive.Gamma.Correction
end
end
end FileGammaPacket

-- Runs.GammaFixedSweep
section FileGammaFixedSweep
section
noncomputable section

namespace Consecutive.Gamma.Correction

open Polynomial NumberField OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder
  OAI.NumberTheory.ABC.Transport.Hermite
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC.Transport (Match EvenFibers)

variable {s t N q m ν b M : ℕ} [NeZero t] {K R : Type} [Field K] [CommRing R]
    [Algebra (𝓞 K) R] {φ : 𝓞 K →+* ZMod M} {P : Family s t}
    {cost loss δ ε : ℝ} {f : ℤ →+* R} {η : R}

def FixedLines (φ : 𝓞 K →+* ZMod M) (P : Family s t) (f : ℤ →+* R) (η : R)
    (N m ν : ℕ) (cost loss : ℝ) : Prop :=
  ∀ U : ℤ[X], U.natDegree ≤ N →
    FixedRide φ P (fun j : Slot m ν => mask s (U.map f) (j.1.val : R))
      (fun j => mask s (U.map f) (η + j.1.val)) cost loss

theorem fixed_lines [NeZero M] [Nontrivial (ZMod M)] [NeZero s]
    {S : Shape s t} {a σ H : ℝ} (fit : Fits s a σ q (N+s) m ν) (hν : 0 < ν)
    (str : Families.Strong S P a q) (f : ℤ →+* R)
    {x : 𝓞 K} (hφ : (φ x)^b = 0)
    (hunit : IsUnit (matrix (m := m) (ν := ν) (0 : ZMod M)).det)
    (hH : 0 ≤ H) (hx : ∀ v : InfinitePlace K, v x ≤ Real.exp H) :
    FixedLines φ P f (algebraMap (𝓞 K) R x) N m ν (layerCost m ν M H) (layerLoss s ν b a σ) := by
  intro U hU
  have hd : (U.map f).natDegree ≤ N := natDegree_map_le.trans hU
  have hg := horizontal_of_degree S (U.map f) hd
  have hneg : (φ (-x)) ^ b = 0 := by rw [map_neg, neg_pow, hφ, mul_zero]
  refine ⟨?_, ?_⟩
  · simpa only [eval_curve] using FixedTrip.mk
      (corrected_good fit hν P str hg φ hφ hunit hH hx) (corrected_map φ hφ hunit)
  · have back := FixedTrip.mk (corrected_good fit hν P str
      (hg.translate (algebraMap (𝓞 K) R x)) φ hneg hunit hH
      (fun v => by simpa [← v.norm_embedding_eq] using hx v))
      (corrected_map φ hneg hunit)
    simpa only [eval_taylor_curve, eval_curve, map_neg,
      ← add_comm (algebraMap (𝓞 K) R x), add_neg_cancel_left] using back

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {h : ι → G s ℤ} {p : κ → ℤ[X]} {Q : ℤ[X]}

theorem fixed_sweep (lines : FixedLines φ P f η N m ν cost loss)
    (hQ : Q.natDegree ≤ N) (hp : ∀ k, (p k).natDegree ≤ N)
    (hm : ∀ j : Fin m, Match (nodeEquiv s Q (j.val : ℤ) ∘ labels h p) (labels h p) δ) :
    FixedRide φ P (repeated m ν (points f h p Q 0)) (repeated m ν (points f h p Q η))
      cost (2 * δ + loss) := by
  have hm' (j : Fin m) := simultaneous_node_match f (j := j.val)
    (h := h) (p := p) (Q := Q) (δ := δ) (hm j)
  choose e he using hm'
  let E : Equiv.Perm ((ι × κ) × Slot m ν) := Equiv.prodCongrLeft fun j => e j.1
  have start (x : R) : FixedRide φ P (samples m ν f h p Q x)
      (repeated m ν (points f h p Q x) ∘ E) 0 δ := by
    apply FixedRide.columns
    intro j
    apply FixedRide.agree
    apply (Nat.cast_le.mpr _).trans (he j.1)
    exact Nat.card_le_card_of_injective _
      (Subtype.impEmbedding _ _ (fun _ hne => ⟨x, hne⟩)).injective
  have along : FixedRide φ P (samples m ν f h p Q 0) (samples m ν f h p Q η) cost loss := by
    apply FixedRide.batch
    intro u
    have line := lines _ (natDegree_add_le_of_degree_le (hp u.2) hQ)
    simpa only [samples, zero_add, points, Function.comp_apply, labels, realize] using
      line.translate (Unitriangular.map f (h u.1))
  have both := (((start 0).symm.trans along).trans (start η)).reindex E.symm
  simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at both
  exact both.mono (le_of_eq (by ring)) (le_of_eq (by ring))

def input (m ν : ℕ) (f : ℤ →+* R) (h : ι → G s ℤ) (κ : Type) :
    (ι × κ) × Slot m ν → G s R := fun a => Unitriangular.map f (h a.1.1)

theorem fixed_diagram [NeZero s] {c : R}
    (lines : FixedLines φ P f η N m ν cost loss)
    (h0 : X ^ s ∣ Q) (hx : (X - C η) ^ s ∣ Q.map f - C c)
    (hQ : Q.natDegree ≤ N) (hp : ∀ k, (p k).natDegree ≤ N)
    (hinit : ∀ k, Match (fun i => h i * mask s (p k) 0) h ε)
    (hm : ∀ U : ℤ[X], U = Q ∨ U = 0 → ∀ j : Fin m,
      Match (nodeEquiv s U (j.val : ℤ) ∘ labels h p) (labels h p) δ) :
    FixedRide φ P (input m ν f h κ)
      (central s ((-(s.factorial : R)) ^ (s-1) * c) * input m ν f h κ ·)
      (2 * cost) (2 * ε + 2 * (2 * δ + loss)) := by
  choose e he using hinit
  let E : Equiv.Perm ((ι × κ) × Slot m ν) :=
    (Equiv.prodCongrLeft e).prodCongr (Equiv.refl _)
  have first : FixedRide φ P (repeated m ν (points f h p 0 0)) (input m ν f h κ ∘ E) 0 ε := by
    apply FixedRide.columns
    intro j
    apply FixedRide.columns
    intro k
    apply FixedRide.agree
    apply (Nat.cast_le.mpr _).trans (he k)
    refine Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ ?_).injective
    intro i hne heq
    apply hne
    have eh := congrArg (Unitriangular.map f) heq
    simpa only [repeated, points, Function.comp_apply, realize, labels, add_zero, map_mul,
      mask_map, map_zero, input, E, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.prodCongrLeft_apply] using eh
  have forward := fixed_sweep lines hQ hp (hm Q (Or.inl rfl))
  have back := fixed_sweep lines (show (0 : ℤ[X]).natDegree ≤ N by simp) hp (hm 0 (Or.inr rfl))
  obtain ⟨e0, eη⟩ := points_endpoints f h p h0 hx
  rw [e0, eη] at forward
  have back' := (back.symm.trans first).translate (central s ((-(s.factorial : R)) ^ (s-1) * c))
  have all := ((first.symm.trans forward).trans back').reindex E.symm
  change FixedRide φ P ((input m ν f h κ ∘ E) ∘ E.symm)
    (((central s ((-(s.factorial : R)) ^ (s-1) * c) * input m ν f h κ ·) ∘ E) ∘ E.symm) _ _ at all
  simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at all
  exact all.mono (le_of_eq (by ring)) (le_of_eq (by ring))

end Consecutive.Gamma.Correction
end
end
end FileGammaFixedSweep

-- Runs.GammaHermite
section FileGammaHermite
section
noncomputable section

namespace Consecutive.Gamma

open Polynomial NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC.Transport (Match)

variable {s t N m ν : ℕ} [NeZero t] {R K : Type} [CommRing R] [Field K] [Algebra (𝓞 K) R]

def Lines (K : Type) [Field K] [Algebra (𝓞 K) R] (P : Family s t) (f : ℤ →+* R)
    (η : R) (N m ν : ℕ) (cost loss : ℝ) : Prop :=
  ∀ U : ℤ[X], U.natDegree ≤ N → Ride K P
    (fun j : Fin m × Fin ν => mask s (U.map f) (j.1.val : R))
    (fun j => mask s (U.map f) (η + j.1.val)) cost loss

theorem eventually_lines (S : Shape s t) {a σ : ℝ} (hs : 2 ≤ s)
    (ha : 0 < a) (ha' : a ≤ 1/4) (hσ : 0 < σ) (hσ' : σ ≤ a / (2 * (s : ℝ)^3)) :
    ∀ᶠ q : ℕ in atTop, 0 < Hermite.copies σ q ∧
      ∀ P : Families s t, P.Strong S a q →
      ∀ (K : Type) [Field K] [NumberField K] {R : Type} [CommRing R] [Algebra (𝓞 K) R]
        (f : ℤ →+* R) (N : ℕ) (η : R) (H : ℝ), 0 ≤ H →
        (∃ x y : 𝓞 K, y ≠ 0 ∧ algebraMap (𝓞 K) R y * η = algebraMap (𝓞 K) R x ∧
          ∀ v : InfinitePlace K, v x ≤ Real.exp H ∧ v y ≤ Real.exp H) →
        let m := Hermite.nodes σ (N+s)
        let ν := Hermite.copies σ q
        Lines K P f η N m ν (10 * m * ν * (Real.log (2 + m) + H))
          (10 * (s : ℝ)^3 * σ / a) := by
  let : NeZero s := ⟨by omega⟩
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop hσ
  filter_upwards [Hermite.interpolationBound S hs ha ha' hσ hσ',
    ht.eventually (eventually_ge_atTop 1)] with q hq hq'
  refine ⟨Nat.floor_pos.mpr hq', ?_⟩
  intro P hP K _ _ R _ _ f N η H hH hη m ν U hU
  have hd : (U.map f).natDegree ≤ N := natDegree_map_le.trans hU
  simpa only [eval_curve] using
    hq P hP K (horizontal_of_degree S (U.map f) hd) η H hH hη

variable [NeZero s] [NeZero m] [NeZero ν] {P : Family s t}
    {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {f : ℤ →+* R} {h : ι → G s ℤ} {p : κ → ℤ[X]} {Q : ℤ[X]} {η b : R}
    {cost loss δ₀ δ₁ δ₂ : ℝ}

theorem shuttle_of_matches (lines : Lines K P f η N m ν cost loss)
    (h0 : X ^ s ∣ Q) (hx : (X - C η) ^ s ∣ Q.map f - C b)
    (hQ : Q.natDegree ≤ N) (hp : ∀ k, (p k).natDegree ≤ N)
    (hinit : ∀ k, Match (fun i => h i * mask s (p k) 0) h δ₀)
    (hblock : ∀ j : Fin m, Match (fun i => h i * block s (j.val : ℤ)) h δ₁)
    (hoffset : ∀ U : ℤ[X], U = Q ∨ U = 0 → ∀ j : Fin m,
      Match (fun k => offset U (j.val : ℤ) (p k)) p δ₂) :
    Shuttle K P (fun i => Unitriangular.map f (h i))
      (fun i => central s ((-(s.factorial : R)) ^ (s-1) * b) * Unitriangular.map f (h i))
      (2 * cost) (2 * δ₀ + 2 * (2 * (δ₁ + δ₂) + loss))
      (Fintype.card ((ι × κ) × Fin m × Fin ν)) := by
  have via (U : ℤ[X]) (hU : U = Q ∨ U = 0) :
      Ride K P (repeated m ν (points f h p U 0)) (repeated m ν (points f h p U η))
        cost (2 * (δ₁ + δ₂) + loss) := by
    have hd : U.natDegree ≤ N := by rcases hU with rfl|rfl; exact hQ; simp
    exact sweep f η (fun j : Fin m => node_match (j := j.val) (hblock j) (hoffset U hU j))
      (fun k => lines _ (natDegree_add_le_of_degree_le (hp k) hd))
  exact shuttle_of_sweeps f h0 hx hinit (via Q (Or.inl rfl)) (via 0 (Or.inr rfl))

end Consecutive.Gamma
end
end
end FileGammaHermite

-- Runs.GammaBox
section FileGammaBox
section
noncomputable section

namespace Consecutive.Gamma

open Polynomial Finset OAI.NumberTheory.Transcendence
open OAI.NumberTheory.ABC.Transport (Match)

variable {A B N r : ℕ}

theorem match_of_width {ι X Y : Type} [Fintype ι] [Fintype X]
    (w d : ι → ℕ) (e : X ≃ ((i : ι) → Fin (w i)))
    {x y : X → Y} (hx : Function.Injective x) (hA : 0 < A)
    (hw : ∀ i, A * Fintype.card ι * 2 * d i ≤ w i)
    (hi : ∀ z, (∀ i, d i ≤ (e z i).val ∧ (e z i).val + d i < w i) →
      ∃ u, y u = x z) : Match x y (1 / (A : ℝ)) := by
  let bad (v : ∀ i, Fin (w i)) := ∃ i, (v i).val < d i ∨ w i ≤ (v i).val + d i
  have hb : Rare A bad := Rare.exists fun i =>
    Rare.eval (Z := fun j => Fin (w j)) (y := i) (Rare.fin_boundary (hw i))
  apply Match.of_partial hx (fun z => bad (e z))
  · apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hA)
    rw [← mul_assoc, mul_one_div_cancel (Nat.cast_ne_zero.mpr hA.ne'), one_mul,
      ← Nat.cast_mul, Nat.cast_le, ← Nat.card_eq_fintype_card]
    exact hb.equiv e
  · intro z hz
    apply hi z
    intro i
    exact ⟨le_of_not_gt (fun h => hz ⟨i, Or.inl h⟩), lt_of_not_ge (fun h => hz ⟨i, Or.inr h⟩)⟩

def radius (N B r i : ℕ) := B * r ^ (N-i)

def width (N B r : ℕ) (i : Fin (N+1)) := 2 * radius N B r i.val + 1

abbrev CoeffBox (N B r : ℕ) := (i : Fin (N+1)) → Fin (width N B r i)

instance coeffBox_nonempty : Nonempty (CoeffBox N B r) :=
  ⟨fun _ => ⟨0, Nat.succ_pos _⟩⟩

def poly (a : CoeffBox N B r) : ℤ[X] :=
  ∑ i : Fin (N+1), monomial i.val ((a i).val - (radius N B r i.val : ℤ))

theorem poly_coeff (a : CoeffBox N B r) (i : Fin (N+1)) :
    (poly a).coeff i.val = (a i).val - (radius N B r i.val : ℤ) := by
  simp [poly, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Fin.val_inj]

theorem poly_degree (a : CoeffBox N B r) : (poly a).natDegree ≤ N :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)

theorem poly_injective : Function.Injective (poly : CoeffBox N B r → ℤ[X]) := by
  intro x y h
  funext i
  apply Fin.ext
  have he := congrArg (fun Q : ℤ[X] => Q.coeff i.val) h
  simpa only [poly_coeff, sub_left_inj, Int.natCast_inj] using he

theorem poly_bound (a : CoeffBox N B r) (i : ℕ) :
    ((poly a).coeff i).natAbs ≤ radius N B r i := by
  by_cases hi : i < N + 1
  · let k : Fin (N+1) := ⟨i, hi⟩
    have hk := (a k).isLt
    unfold width at hk
    change ((poly a).coeff k.val).natAbs ≤ radius N B r k.val
    rw [poly_coeff]
    omega
  · rw [coeff_eq_zero_of_natDegree_lt ((poly_degree a).trans_lt (by omega))]
    simp

theorem exists_poly {P : ℤ[X]} (hd : P.natDegree ≤ N)
    (hb : ∀ i : Fin (N+1), (P.coeff i.val).natAbs ≤ radius N B r i.val) :
    ∃ a : CoeffBox N B r, poly a = P := by
  let a : CoeffBox N B r := fun i =>
    ⟨(P.coeff i.val + (radius N B r i.val : ℤ)).toNat, by
      unfold width
      have := hb i
      omega⟩
  refine ⟨a, ?_⟩
  ext i
  by_cases hi : i < N + 1
  · let k : Fin (N+1) := ⟨i, hi⟩
    change (poly a).coeff k.val = P.coeff k.val
    rw [poly_coeff]
    have := hb k
    simp only [a]
    omega
  · rw [coeff_eq_zero_of_natDegree_lt ((poly_degree a).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))]

theorem coeffBox_card (N B r : ℕ) :
    Fintype.card (CoeffBox N B r) = ∏ i : Fin (N+1), width N B r i := by
  simp only [CoeffBox, Fintype.card_pi, Fintype.card_fin]

theorem radius_le (hr : 0 < r) (i : ℕ) : radius N B r i ≤ B * r ^ N :=
  Nat.mul_le_mul_left B (Nat.pow_le_pow_right hr (Nat.sub_le _ _))

theorem coeffBox_card_le (hr : 0 < r) :
    Fintype.card (CoeffBox N B r) ≤ (2 * (B * r ^ N) + 1) ^ (N+1) := by
  rw [coeffBox_card]
  calc
    _ ≤ ∏ _i : Fin (N+1), (2 * (B * r ^ N) + 1) := by
      exact Finset.prod_le_prod (fun i _ => Nat.add_le_add_right
        (Nat.mul_le_mul_left 2 (radius_le hr i.val)) 1)
    _ = _ := by simp

end Consecutive.Gamma
end
end
end FileGammaBox

-- Runs.GammaStrips
section FileGammaStrips
section
noncomputable section

namespace Consecutive.Gamma

open Polynomial Finset
open OAI.NumberTheory.ABC.Transport (Match)
open Consecutive.Flat (mass coeff_le_mass)

variable {A B N r m j : ℕ} {Q : ℤ[X]}

def shiftTerm (P : ℤ[X]) (j i k : ℕ) : ℤ :=
  ((k+i).choose i : ℤ) * P.coeff (k+i) * (j : ℤ) ^ k

theorem offset_delta {P : ℤ[X]} (hd : (P + Q).natDegree ≤ N) (i j : ℕ) :
    (offset Q (j : ℤ) P).coeff i - P.coeff i =
      ∑ k ∈ range N, shiftTerm (P + Q) j i (k+1) := by
  have hl : (hasseDeriv i (P + Q)).natDegree < N + 1 :=
    Nat.lt_succ_of_le ((natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans hd))
  rw [offset, coeff_sub, taylor_coeff, eval_eq_sum_range' hl, sum_range_succ']
  simp only [hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_zero,
    mul_one, shiftTerm, coeff_add]
  ring

theorem radius_step {i k : ℕ} (hk : k+i ≤ N) :
    r ^ k * radius N B r (k+i) = radius N B r i := by
  rw [radius, radius, mul_left_comm, ← pow_add, show k + (N-(k+i)) = N-i by omega]

theorem shifted_coeff_le (a : CoeffBox N B r) (hQ : mass Q ≤ B) (hr : 0 < r) (n : ℕ) :
    ((poly a + Q).coeff n).natAbs ≤ 2 * radius N B r n := by
  have hB : B ≤ radius N B r n := Nat.le_mul_of_pos_right _ (pow_pos hr _)
  rw [coeff_add, two_mul]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (poly_bound a n)
    ((coeff_le_mass Q n).trans (hQ.trans hB)))

def ratioBound (A N m : ℕ) := 2 * A * (N+1)^2 * (N*m)

theorem term_bound (hA : 0 < A) (hr : 0 < r) (hratio : ratioBound A N m ≤ r)
    (hj : j ≤ m) (hd : Q.natDegree ≤ N) (hQ : mass Q ≤ B)
    (a : CoeffBox N B r) (i : ℕ) {k : ℕ} (hk : 0 < k) :
    A * (N+1)^2 * (shiftTerm (poly a + Q) j i k).natAbs ≤ radius N B r i := by
  by_cases hn : k+i ≤ N
  · have hc : (k+i).choose i ≤ N ^ k := by
      rw [← Nat.choose_symm_add]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hn _)
    have hp : 2 * A * (N+1)^2 * (N*m)^k ≤ r ^ k := by
      calc
        _ ≤ (2 * A * (N+1)^2)^k * (N*m)^k := by
          apply Nat.mul_le_mul_right
          simpa using Nat.pow_le_pow_right (show 0 < 2 * A * (N+1)^2 by positivity)
            (show 1 ≤ k from hk)
        _ ≤ r ^ k := by rw [← mul_pow]; exact Nat.pow_le_pow_left hratio _
    rw [shiftTerm, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
      Int.natAbs_pow, Int.natAbs_natCast]
    calc
      _ ≤ A * (N+1)^2 * (N^k * (2 * radius N B r (k+i)) * m^k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hc (shifted_coeff_le a hQ hr _))
          (Nat.pow_le_pow_left hj _))
      _ = (2 * A * (N+1)^2 * (N*m)^k) * radius N B r (k+i) := by rw [mul_pow]; ring
      _ ≤ r^k * radius N B r (k+i) := Nat.mul_le_mul_right _ hp
      _ = _ := radius_step hn
  · have hp := natDegree_add_le_of_degree_le (poly_degree a) hd
    rw [shiftTerm, coeff_eq_zero_of_natDegree_lt (hp.trans_lt (lt_of_not_ge hn))]
    simp

theorem offset_bound (hA : 0 < A) (hr : 0 < r) (hratio : ratioBound A N m ≤ r)
    (hj : j ≤ m) (hd : Q.natDegree ≤ N) (hQ : mass Q ≤ B)
    (a : CoeffBox N B r) (i : ℕ) :
    ((offset Q (j : ℤ) (poly a)).coeff i - (poly a).coeff i).natAbs ≤
      radius N B r i / (A * (N+1)) := by
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  rw [mul_comm, offset_delta (natDegree_add_le_of_degree_le (poly_degree a) hd)]
  apply (Nat.mul_le_mul_left _ (Int.natAbs_sum_le _ _)).trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _k ∈ range N, radius N B r i / (N+1) := by
      refine Finset.sum_le_sum fun k _ => (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr ?_
      rw [mul_right_comm, mul_assoc A, ← sq]
      exact term_bound hA hr hratio hj hd hQ a i (Nat.succ_pos k)
    _ ≤ radius N B r i := by
      rw [sum_const, card_range, smul_eq_mul]
      exact (Nat.mul_le_mul_right _ (Nat.le_succ N)).trans (Nat.mul_div_le _ _)

theorem match_offset (hA : 0 < A) (hr : 0 < r) (hratio : ratioBound A N m ≤ r)
    (hj : j ≤ m) (hd : Q.natDegree ≤ N) (hQ : mass Q ≤ B) :
    Match (fun a : CoeffBox N B r => offset Q (j : ℤ) (poly a)) poly (1 / (A : ℝ)) := by
  let d (i : Fin (N+1)) := radius N B r i.val / (A * (N+1))
  refine match_of_width (width N B r) d (Equiv.refl _) ((offsetEquiv Q (j : ℤ)).injective.comp
    poly_injective) hA ?_ ?_
  · intro i
    rw [Fintype.card_fin, mul_right_comm, mul_comm _ 2]
    exact (Nat.mul_le_mul_left 2 (Nat.mul_div_le _ _)).trans (Nat.le_succ _)
  · intro a ha
    exact exists_poly (offset_degree _ (poly_degree a) hd) (fun i => by
      have hp := offset_bound hA hr hratio hj hd hQ a i.val
      rw [poly_coeff] at hp
      have hi : d i ≤ (a i).val ∧ (a i).val + d i < width N B r i := ha i
      simp only [width, d] at hi
      omega)

end Consecutive.Gamma
end
end
end FileGammaStrips

-- Runs.GammaMasks
section FileGammaMasks
section
noncomputable section

namespace Consecutive.Gamma

open Polynomial Finset Real OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.Transport (Match Box boxWidth)

variable {s A N B r m j T : ℕ} {L : ℝ}

theorem entry_init_bound (a : CoeffBox N B r) (hr : 0 < r) (u : Root s) :
    (entry (mask s (poly a) 0) u).natAbs ≤ s.factorial ^ s * (B * r ^ N) := by
  rw [mask_zero, entry_column]
  split
  · have hi : u.i.val < s := by have := u.lt; omega
    rw [jet, eval_iterate_derivative, taylor_zero, Int.natAbs_mul, Int.natAbs_pow,
      Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast, ← mul_assoc]
    refine Nat.mul_le_mul ?_ ((poly_bound a _).trans (radius_le hr _))
    calc
      _ ≤ s.factorial ^ (s-1-u.i.val) * s.factorial :=
        Nat.mul_le_mul_left _ (Nat.factorial_le hi.le)
      _ ≤ _ := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right (Nat.factorial_pos _) (by omega)
  · simp

theorem entry_block_bound (hj : j ≤ m) (hm : 0 < m) (u : Root s) :
    (entry (block s (j : ℤ)) u).natAbs ≤ s.factorial ^ s * m ^ s := by
  rw [entry_block]
  split
  · simp
  · rw [expTerm, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast]
    exact Nat.mul_le_mul ((Nat.div_le_self _ _).trans
        (Nat.pow_le_pow_right (Nat.factorial_pos _) u.step_le))
      ((Nat.pow_le_pow_left hj _).trans (Nat.pow_le_pow_right hm u.step_le))

def maskBound (s N B r m : ℕ) := s.factorial ^ s * max (B * r ^ N) (m ^ s)

theorem box_injective : Function.Injective (Box.val : Box s L → G s ℤ) := by
  intro x y h
  apply Box.equivCoord.injective
  change x.coord = y.coord
  funext u
  apply Fin.ext
  have he := congrArg (fun g : G s ℤ => entry g u) h
  simpa only [Box.entry_val, Int.natCast_inj] using he

theorem box_exists {g : G s ℤ} (h : ∀ u, 0 ≤ entry g u ∧ entry g u < boxWidth L u) :
    ∃ a : Box s L, a.val = g := by
  let a : Box s L := ⟨fun u => ⟨(entry g u).toNat, by have := h u; omega⟩⟩
  refine ⟨a, entry_ext fun u => ?_⟩
  rw [Box.entry_val]
  exact Int.toNat_of_nonneg (h u).1

def maskMargin (L : ℝ) (T : ℕ) (u : Root s) : ℕ :=
  ⌊((s : ℝ)+2) * T * exp (((u.step : ℝ)-1) * L)⌋₊

theorem mask_displacement (hL : 0 ≤ L) (x : Box s L) {z : G s ℤ}
    (hz : ∀ u, (entry z u).natAbs ≤ T) (u : Root s) :
    (entry (x.val * z) u - entry x.val u).natAbs ≤ maskMargin L T u := by
  let E := exp (((u.step : ℝ)-1) * L)
  have he : 1 ≤ E := one_le_exp (mul_nonneg (sub_nonneg.mpr
    (by exact_mod_cast u.step_pos)) hL)
  have hz' (v : Root s) : |((entry z v : ℤ) : ℝ)| ≤ T := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs, Nat.cast_le]
    exact hz v
  have hsum : ∑ k : u.Mid, |((entry x.val (u.left k) : ℤ) : ℝ) * (entry z (u.right k) : ℤ)| ≤
      ((s : ℝ)+1) * (E * T) := by
    calc
      _ ≤ ∑ _k : u.Mid, E * T := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        apply mul_le_mul _ (hz' _) (abs_nonneg _) (by unfold E; positivity)
        rw [Box.entry_val, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
        apply (Box.coord_lt x _).le.trans
        apply exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right _ hL
        rw [le_sub_iff_add_le]
        exact_mod_cast u.step_left_lt k
      _ ≤ _ := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast u.card_mid_le)
          (by unfold E; positivity)
  apply Nat.le_floor
  rw [Nat.cast_natAbs, Int.cast_abs, entry_mul, Int.cast_sub, Int.cast_add, Int.cast_add,
    Int.cast_sum, add_assoc, add_sub_cancel_left]
  simp only [Int.cast_mul]
  apply (abs_add_le _ _).trans
  apply (add_le_add (hz' u) ((Finset.abs_sum_le_sum_abs _ _).trans hsum)).trans
  change (T : ℝ) + _ ≤ ((s : ℝ) + 2) * T * E
  nlinarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) T)]

theorem match_mask (hA : 0 < A) (hL : 0 ≤ L) {z : G s ℤ}
    (hz : ∀ u, (entry z u).natAbs ≤ T)
    (hw : (A : ℝ) * (s : ℝ)^2 * 2 * (s+2) * T ≤ exp L) :
    Match (fun x : Box s L => x.val * z) Box.val (1 / (A : ℝ)) := by
  apply match_of_width (fun u : Root s => boxWidth L u) (maskMargin L T) Box.equivCoord
    ((mul_left_injective z).comp box_injective) hA
  · intro u
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ (A : ℝ) * (s : ℝ)^2 * 2 * ((s+2) * T * exp (((u.step : ℝ)-1) * L)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast Root.card_le s) (by positivity))
          (by positivity)) (Nat.floor_le (by positivity)) (by positivity) (by positivity)
      _ = ((A : ℝ) * (s : ℝ)^2 * 2 * (s+2) * T) * exp (((u.step : ℝ)-1) * L) := by ring
      _ ≤ exp L * exp (((u.step : ℝ)-1) * L) :=
        mul_le_mul_of_nonneg_right hw (exp_pos _).le
      _ = exp (u.step * L) := by rw [← exp_add]; congr 1; ring
      _ ≤ _ := Nat.le_ceil _
  · intro x hx
    apply box_exists
    intro u
    have h := mask_displacement hL x hz u
    rw [Box.entry_val] at h
    have hu : maskMargin L T u ≤ (x.coord u).val ∧
        (x.coord u).val + maskMargin L T u < boxWidth L u := hx u
    simp only [Function.comp_apply]
    omega

end Consecutive.Gamma
end
end
end FileGammaMasks

-- Runs.GammaShuttle
section FileGammaShuttle
section
noncomputable section

namespace Consecutive.Gamma

open Polynomial NumberField Real Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC.Transport (Match Box)
open Consecutive.Flat (TwoPoint mass)

variable {s t N m ν B r A : ℕ} [NeZero s] [NeZero t]
    {L cost loss : ℝ} {R K : Type} [CommRing R] [Field K] [Algebra (𝓞 K) R]
    {P : Family s t} {f : ℤ →+* R} {η b : R} {Q : ℤ[X]}

def length (s : ℕ) (L : ℝ) (N B r m ν : ℕ) :=
  Fintype.card ((Box s L × CoeffBox N B r) × Fin m × Fin ν)

omit [NeZero s] in
theorem length_eq (s : ℕ) (L : ℝ) (N B r m ν : ℕ) :
    length s L N B r m ν =
      Fintype.card (Box s L) * (∏ i : Fin (N+1), width N B r i) * (m*ν) := by
  simp only [length, Fintype.card_prod, Fintype.card_fin, coeffBox_card]

structure Widths (s : ℕ) (L : ℝ) (N B r m A : ℕ) : Prop where
  scale : 0 ≤ L
  loss_pos : 0 < A
  ratio_pos : 0 < r
  ratio : ratioBound A N m ≤ r
  mask : (A : ℝ) * (s : ℝ)^2 * 2 * (s+2) * maskBound s N B r m ≤ exp L

variable [NeZero m] [NeZero ν]

theorem shuttle_of_boxes (lines : Lines K P f η N m ν cost loss)
    (w : Widths s L N B r m A) (h0 : X ^ s ∣ Q)
    (hx : (X - C η) ^ s ∣ Q.map f - C b) (hd : Q.natDegree ≤ N) (hB : mass Q ≤ B) :
    Shuttle K P (fun x : Box s L => Unitriangular.map f x.val)
      (fun x : Box s L => central s ((-(s.factorial : R)) ^ (s-1) * b) * Unitriangular.map f x.val)
      (2 * cost) (10 / A + 2 * loss) (length s L N B r m ν) := by
  have hinit (a : CoeffBox N B r) :
      Match (fun x : Box s L => x.val * mask s (poly a) 0) Box.val (1 / (A : ℝ)) :=
    match_mask w.loss_pos w.scale (fun u => (entry_init_bound a w.ratio_pos u).trans
      (Nat.mul_le_mul_left _ (le_max_left _ _))) w.mask
  have hblock (j : Fin m) :
      Match (fun x : Box s L => x.val * block s (j.val : ℤ)) Box.val (1 / (A : ℝ)) :=
    match_mask w.loss_pos w.scale (fun u => (entry_block_bound j.isLt.le (NeZero.pos m) u).trans
      (Nat.mul_le_mul_left _ (le_max_right _ _))) w.mask
  have hoffset (U : ℤ[X]) (hU : U = Q ∨ U = 0) (j : Fin m) :
      Match (fun a : CoeffBox N B r => offset U (j.val : ℤ) (poly a)) poly (1 / (A : ℝ)) := by
    apply match_offset w.loss_pos w.ratio_pos w.ratio j.isLt.le
    · rcases hU with rfl|rfl; exact hd; simp
    · rcases hU with rfl|rfl; exact hB; simp
  have sh := shuttle_of_matches lines h0 hx hd poly_degree hinit hblock hoffset
  exact sh.mono le_rfl (le_of_eq (by ring))

def target (f : ℤ →+* R) (s D : ℕ) (F U : ℤ[X]) (α : R) (y : ℤ) : R :=
  (D : R) * (s.factorial : R) ^ (s-1) *
    ((F.derivative.map f).eval α ^ (2*s) * (U.map f).eval α - f y)

variable {F U : ℤ[X]} {u y : ℤ} {α : R} {D : ℕ}

theorem shuttle_of_flat (lines : Lines K P f (α - f u) N m ν cost loss)
    (w : Widths s L N B r m A) (cert : TwoPoint F U Q u y s D)
    (hα : (F.map f).eval α = 0) (hd : Q.natDegree ≤ N) (hB : mass Q ≤ B) :
    Shuttle K P (fun x : Box s L => Unitriangular.map f x.val)
      (fun x : Box s L => central s (target f s D F U α y) * Unitriangular.map f x.val)
      (2 * cost) (10 / A + 2 * loss) (length s L N B r m ν) := by
  have heq (b : R) : (-(s.factorial : R)) ^ (s-1) * ((-1 : R) ^ (s-1) * D * b) =
      (D : R) * (s.factorial : R) ^ (s-1) * b := by
    calc
      _ = ((-(s.factorial : R)) ^ (s-1) * (-1 : R) ^ (s-1)) * D * b := by ring
      _ = _ := by rw [← mul_pow, neg_mul_neg, mul_one]; ring
  simpa only [heq, target] using
    shuttle_of_boxes lines w cert.zero (cert.endpoint f hα) hd hB

theorem eventually_shuttle (S : Shape s t) {a σ : ℝ} (hs : 2 ≤ s)
    (ha : 0 < a) (ha' : a ≤ 1/4) (hσ : 0 < σ) (hσ' : σ ≤ a / (2 * (s : ℝ)^3)) :
    ∀ᶠ q : ℕ in atTop, ∀ P : Families s t, P.Strong S a q →
      ∀ (K : Type) [Field K] [NumberField K] {R : Type} [CommRing R] [Algebra (𝓞 K) R]
        (f : ℤ →+* R) {F U Q : ℤ[X]} {u y : ℤ} {D : ℕ} {α : R} {H : ℝ},
        TwoPoint F U Q u y s D → (F.map f).eval α = 0 → 0 ≤ H →
        (∃ x z : 𝓞 K, z ≠ 0 ∧
          algebraMap (𝓞 K) R z * (α - f u) = algebraMap (𝓞 K) R x ∧
          ∀ v : InfinitePlace K, v x ≤ exp H ∧ v z ≤ exp H) →
        ∀ {N B r A : ℕ} {L : ℝ}, Q.natDegree ≤ N → mass Q ≤ B →
        let m := Hermite.nodes σ (N+s)
        let ν := Hermite.copies σ q
        Widths s L N B r m A →
        Shuttle K P (fun x : Box s L => Unitriangular.map f x.val)
          (fun x : Box s L => central s (target f s D F U α y) * Unitriangular.map f x.val)
          (2 * (10 * m * ν * (Real.log (2 + m) + H)))
          (10 / A + 2 * (10 * (s : ℝ)^3 * σ / a)) (length s L N B r m ν) := by
  filter_upwards [eventually_lines S hs ha ha' hσ hσ'] with q hq
  intro P hP K _ _ R _ _ f F U Q u y D α H cert hα hH hη N B r A L hd hB m ν w
  have hm : 0 < m := by unfold m Hermite.nodes; positivity
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero ν := ⟨hq.1.ne'⟩
  exact shuttle_of_flat (hq.2 P hP K f N _ H hH hη) w cert hα hd hB

end Consecutive.Gamma
end
end
end FileGammaShuttle

-- Runs.GammaIntegral
section FileGammaIntegral
section
noncomputable section

namespace Consecutive.Gamma

open Polynomial NumberField Real OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket Correction
open OAI.NumberTheory.ABC.Transport (Match Box EvenFibers)
open Consecutive.Flat (TwoPoint mass)

variable {s t N m ν B r A q b M ℓ D : ℕ} [NeZero s] [NeZero t]
    {L cost loss a σ H : ℝ} {R K : Type} [CommRing R] [Field K] [Algebra (𝓞 K) R]
    {P : Family s t} {S : Shape s t} {f : ℤ →+* R} {η c : R} {Q : ℤ[X]}

abbrev Index (s : ℕ) (L : ℝ) (N B r m ν : ℕ) :=
  (Box s L × CoeffBox N B r) × Fin m × Fin ν

def projection (u : Index s L N B r m ν) : Box s L := u.1.1

omit [NeZero s] in
theorem projection_even :
    EvenFibers (projection : Index s L N B r m ν → Box s L) :=
  EvenFibers.fst.comp EvenFibers.fst

def expanded (s : ℕ) (L : ℝ) (N B r m ν : ℕ) (f : ℤ →+* R) :
    Index s L N B r m ν → G s R :=
  input m ν f Box.val (CoeffBox N B r)

theorem fixed_of_boxes {φ : 𝓞 K →+* ZMod M} (lines : FixedLines φ P f η N m ν cost loss)
    (w : Widths s L N B r m A) (hm : 0 < m) (h0 : X ^ s ∣ Q)
    (hx : (X - C η) ^ s ∣ Q.map f - C c) (hd : Q.natDegree ≤ N) (hB : mass Q ≤ B) :
    FixedRide φ P (expanded s L N B r m ν f)
      (central s ((-(s.factorial : R)) ^ (s-1) * c) * expanded s L N B r m ν f ·)
      (2 * cost) (10 / A + 2 * loss) := by
  have hinit (u : CoeffBox N B r) :
      Match (fun x : Box s L => x.val * mask s (poly u) 0) Box.val (1 / (A : ℝ)) :=
    match_mask w.loss_pos w.scale (fun v => (entry_init_bound u w.ratio_pos v).trans
      (Nat.mul_le_mul_left _ (le_max_left _ _))) w.mask
  have hblock (j : Fin m) :
      Match (fun x : Box s L => x.val * block s (j.val : ℤ)) Box.val (1 / (A : ℝ)) :=
    match_mask w.loss_pos w.scale (fun v => (entry_block_bound j.isLt.le hm v).trans
      (Nat.mul_le_mul_left _ (le_max_right _ _))) w.mask
  have hoffset (U : ℤ[X]) (hU : U = Q ∨ U = 0) (j : Fin m) :
      Match (fun u : CoeffBox N B r => offset U (j.val : ℤ) (poly u)) poly (1 / (A : ℝ)) := by
    apply match_offset w.loss_pos w.ratio_pos w.ratio j.isLt.le
    · rcases hU with rfl|rfl; exact hd; simp
    · rcases hU with rfl|rfl; exact hB; simp
  have trip := fixed_diagram lines h0 hx hd poly_degree hinit
    (fun U hU j => node_match (j := j.val) (hblock j) (hoffset U hU j))
  exact trip.mono le_rfl (le_of_eq (by ring))

theorem nilpotent_of_dvd {z : ZMod (ℓ^b)} (hz : (ℓ : ZMod (ℓ^b)) ∣ z) : z ^ b = 0 := by
  obtain ⟨u, rfl⟩ := hz
  rw [mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

variable [Fact ℓ.Prime] {F U : ℤ[X]} {u y : ℤ} {α : R} {x : 𝓞 K}

theorem integral_transport (fit : Fits s a σ q (N+s) m ν) (hm : 0 < m) (hν : 0 < ν)
    (str : Families.Strong S P a q) (w : Widths s L N B r m A)
    (φ : 𝓞 K →+* ZMod (ℓ^b)) (hb : 0 < b) (hℓ : m ≤ ℓ)
    (hx : algebraMap (𝓞 K) R x = α - f u) (hφ : (ℓ : ZMod (ℓ^b)) ∣ φ x)
    (hH : 0 ≤ H) (hv : ∀ v : InfinitePlace K, v x ≤ exp H)
    (cert : TwoPoint F U Q u y s D) (hα : (F.map f).eval α = 0)
    (hd : Q.natDegree ≤ N) (hB : mass Q ≤ B) :
    FixedRide φ P (expanded s L N B r m ν f)
      (central s (target f s D F U α y) * expanded s L N B r m ν f ·)
      (2 * layerCost m ν (ℓ^b) H) (10 / A + 2 * layerLoss s ν b a σ) := by
  let : Fact (1 < ℓ^b) := ⟨Nat.one_lt_pow hb.ne' (Fact.out : ℓ.Prime).one_lt⟩
  have lines := fixed_lines fit hν str f (nilpotent_of_dvd hφ) (basis_unit hℓ hb) hH hv
  rw [hx] at lines
  have heq (c : R) : (-(s.factorial : R)) ^ (s-1) * ((-1 : R) ^ (s-1) * D * c) =
      (D : R) * (s.factorial : R) ^ (s-1) * c := by
    calc
      _ = ((-(s.factorial : R)) ^ (s-1) * (-1 : R) ^ (s-1)) * D * c := by ring
      _ = _ := by rw [← mul_pow, neg_mul_neg, mul_one]; ring
  simpa only [heq, target] using
    fixed_of_boxes lines w hm cert.zero (cert.endpoint f hα) hd hB

theorem integral_standard (hs : 2 ≤ s) (ha : 0 < a) (ha' : a ≤ 1/4)
    (hσ : 0 < σ) (hσ' : σ ≤ a / (2 * (s : ℝ)^3)) (hq : (s : ℝ)^3 ≤ σ * q)
    (str : Families.Strong S P a q)
    (φ : 𝓞 K →+* ZMod (ℓ^b)) (hb : 0 < b)
    (hx : algebraMap (𝓞 K) R x = α - f u) (hφ : (ℓ : ZMod (ℓ^b)) ∣ φ x)
    (hH : 0 ≤ H) (hv : ∀ v : InfinitePlace K, v x ≤ exp H)
    (cert : TwoPoint F U Q u y s D) (hα : (F.map f).eval α = 0)
    (hd : Q.natDegree ≤ N) (hB : mass Q ≤ B) :
    let m := Hermite.nodes σ (N+s)
    let ν := Hermite.copies σ q
    m ≤ ℓ → Widths s L N B r m A →
    FixedRide φ P (expanded s L N B r m ν f)
      (central s (target f s D F U α y) * expanded s L N B r m ν f ·)
      (2 * layerCost m ν (ℓ^b) H) (10 / A + 2 * layerLoss s ν b a σ) := by
  intro m ν hℓ w
  have hm : 0 < m := by unfold m Hermite.nodes; positivity
  obtain ⟨fit, hν⟩ := fits_standard hs ha ha' hσ hσ' hq (N+s)
  exact integral_transport fit hm hν str w φ hb hℓ hx hφ hH hv cert hα hd hB

theorem shuttle_of_fixed [NeZero m] [NeZero ν] {φ : 𝓞 K →+* ZMod M}
    (h : FixedRide φ P (expanded s L N B r m ν f)
      (central s c * expanded s L N B r m ν f ·) cost loss) :
    Shuttle K P (fun x : Box s L => Unitriangular.map f x.val)
      (fun x : Box s L => central s c * Unitriangular.map f x.val)
      cost loss (length s L N B r m ν) :=
  Shuttle.of_ride (projection_even (N := N) (B := B) (r := r) (m := m) (ν := ν))
    projection_even h.ride

end Consecutive.Gamma
end
end
end FileGammaIntegral

-- Runs.GammaBudget
section FileGammaBudget
section
noncomputable section

namespace Consecutive.Gamma

open Real Correction
open OAI.NumberTheory.ABC.Decoder (Root)
open OAI.NumberTheory.ABC.Transport (Box)
open OAI.NumberTheory.ABC.Transport.BoxAux (ceil_exp_le)

variable {s N A m ν r b B ℓ : ℕ} {L : ℝ}

def boxRatio (A N m : ℕ) := max 1 (ratioBound A N m)

def boxScale (s A N B r m : ℕ) : ℝ :=
  log (1 + (A : ℝ) * (s : ℝ)^2 * 2 * (s+2) * maskBound s N B r m)

theorem widths_of_scale (hA : 0 < A) (hr : 0 < r) (hr' : ratioBound A N m ≤ r)
    (hL : boxScale s A N B r m ≤ L) : Widths s L N B r m A := by
  have hnn : 0 ≤ boxScale s A N B r m :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  refine ⟨hnn.trans hL, hA, hr, hr', ?_⟩
  apply le_trans _ (Real.exp_le_exp.mpr hL)
  rw [boxScale, Real.exp_log (by positivity)]
  exact le_add_of_nonneg_left zero_le_one

theorem widths_canonical (s N B m : ℕ) (hA : 0 < A) :
    Widths s (boxScale s A N B (boxRatio A N m) m) N B (boxRatio A N m) m A :=
  widths_of_scale hA (Nat.one_pos.trans_le (le_max_left _ _)) (le_max_right _ _) le_rfl

theorem log_mask_card (s : ℕ) (hL : 0 ≤ L) :
    log (Fintype.card (Box s L)) ≤ (s : ℝ)^2 * (1 + s * L) := by
  apply (Real.log_le_iff_le_exp (by exact_mod_cast Fintype.card_pos)).mpr
  rw [Fintype.card_congr Box.equivCoord, Fintype.card_pi, Nat.cast_prod]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∏ _u : Root s, exp (1 + (s : ℝ) * L) := by
      apply Finset.prod_le_prod₀ (by intros; positivity)
      intro u _
      exact (ceil_exp_le (mul_nonneg (Nat.cast_nonneg _) hL)).trans
        (exp_le_exp.mpr (add_le_add_right (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr u.step_le) hL) _))
    _ ≤ _ := by
      rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul, exp_le_exp]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Root.card_le s) (by positivity)

theorem log_coeff_card (N B : ℕ) (hr : 0 < r) :
    log (Fintype.card (CoeffBox N B r)) ≤
      ((N : ℝ)+1) * (log (2 * (B : ℝ) + 1) + N * log r) := by
  have hp : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have h1 : (1 : ℝ) ≤ (r : ℝ)^N := one_le_pow₀ (by exact_mod_cast hr)
  apply (log_le_log (by exact_mod_cast Fintype.card_pos)
    (Nat.cast_le.mpr (coeffBox_card_le hr))).trans
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_add_one, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [add_mul, one_mul, mul_assoc]
  exact add_le_add_right h1 _

theorem log_length_le (w : Widths s L N B r m A) (hm : 0 < m) (hν : 0 < ν) :
    log (length s L N B r m ν) ≤
      (s : ℝ)^2 * (1 + s * L) +
      ((N : ℝ)+1) * (log (2 * (B : ℝ) + 1) + N * log r) + (log m + log ν) := by
  have hc : 0 < Fintype.card (CoeffBox N B r) := Fintype.card_pos
  have hb : 0 < Fintype.card (Box s L) := Fintype.card_pos
  rw [length_eq, ← coeffBox_card, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  exact add_le_add (add_le_add (log_mask_card s w.scale) (log_coeff_card N B w.ratio_pos)) le_rfl

theorem mixingCost_le (m ν b : ℕ) (hℓ : 0 < ℓ) :
    mixingCost m ν (ℓ^b) ≤ log (1 + (m : ℝ)*ν) + b * log ℓ := by
  have he : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have h1 : (1 : ℝ) ≤ (ℓ : ℝ)^b := one_le_pow₀ (by exact_mod_cast hℓ)
  rw [mixingCost, Nat.cast_pow, ← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [add_mul, one_mul]
  exact add_le_add_left h1 _

theorem layerCost_le (m ν b : ℕ) (H : ℝ) (hℓ : 0 < ℓ) :
    layerCost m ν (ℓ^b) H ≤
      10 * m * ν * (log (2 + m) + H) + 2 * (log (1 + (m : ℝ)*ν) + b * log ℓ) := add_le_add_right (mul_le_mul_of_nonneg_left (mixingCost_le m ν b hℓ) (by norm_num)) _

end Consecutive.Gamma
end
end
end FileGammaBudget

-- Runs.GammaPullback
section FileGammaPullback
section
noncomputable section

namespace Consecutive.Gamma.Correction

open NumberField OAI.NumberTheory.ABC.Decoder
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open OAI.NumberTheory.ABC.Transport (EvenFibers Box)
open OAI.LinearAlgebra

variable {s t M : ℕ} [NeZero t] {K R : Type} [Field K] [CommRing R] [Algebra (𝓞 K) R]
    {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {φ : 𝓞 K →+* ZMod M} {P : Family s t} {x y : ι → G s R} {h δ : ℝ}

theorem FixedRide.pullback (r : FixedRide φ P x y h δ) {f : κ → ι} (hf : EvenFibers f) :
    FixedRide φ P (x ∘ f) (y ∘ f) h δ := by
  obtain ⟨e, he⟩ := hf.exists_prod
  let d := Fintype.card κ / Fintype.card ι
  have u : FixedRide φ P (fun i : ι × Fin d => x i.1) (fun i => y i.1) h δ :=
    FixedRide.columns fun _ => r
  have eq : f = fun j => (e j).1 := funext fun j => (he j).symm
  rw [eq]
  exact u.reindex e

theorem FixedRide.enlarge {f : κ → ι} (r : FixedRide φ P (x ∘ f) (y ∘ f) h δ)
    (hf : EvenFibers f) {g : τ → ι} (hg : EvenFibers g)
    (hd : Fintype.card κ ∣ Fintype.card τ) :
    FixedRide φ P (x ∘ g) (y ∘ g) h δ := by
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd hd
  obtain ⟨e, he⟩ := hg.exists_perm (hf.comp ha)
  rw [funext he]
  exact (r.pullback ha).reindex e

theorem FixedRide.on_masks [NeZero s] {N B ρ m ν : ℕ} {L : ℝ} {c : R} {f : ℤ →+* R}
    (r : FixedRide φ P (expanded s L N B ρ m ν f)
      (central s c * expanded s L N B ρ m ν f ·) h δ)
    {g : τ → Box s L} (hg : EvenFibers g) (hd : length s L N B ρ m ν ∣ Fintype.card τ) :
    FixedRide φ P (fun i => Unitriangular.map f (g i).val)
      (fun i => central s c * Unitriangular.map f (g i).val) h δ :=
  FixedRide.enlarge (x := fun z : Box s L => Unitriangular.map f z.val)
    (y := fun z : Box s L => central s c * Unitriangular.map f z.val)
    (f := projection (s := s) (L := L) (N := N) (B := B) (r := ρ) (m := m) (ν := ν))
    r projection_even hg hd

end Consecutive.Gamma.Correction
end
end
end FileGammaPullback

-- Runs.GammaFibre
section FileGammaFibre
section
noncomputable section

namespace Consecutive.Gamma

open Polynomial NumberField Real OAI.NumberTheory.ABC.Decoder
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
  Consecutive.Flat Consecutive.Fibre Correction

variable {s t N m ν B r A q b ℓ d : ℕ}
    {L a σ : ℝ} {R K : Type} [CommRing R] [Field K] [Algebra (𝓞 K) R]

theorem target_eq (F U : ℤ[X]) (u k y : ℤ) (ℓ s : ℕ) (α : R) :
    target (Int.castRingHom R) s (denominator F u ℓ s) F (C k * U) α y =
      scaleAt F u k ℓ s α * atRoot U α - (((multiplier F u ℓ s : ℤ) * y : ℤ) : R) := by
  simp only [target, scaleAt, atRoot, Flat.multiplier, Polynomial.map_mul, map_C,
    eval_mul, eval_C, Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
    Nat.cast_pow, Int.cast_pow]
  ring

variable [hℓ : Fact ℓ.Prime] [NeZero s] [NeZero t] {P : Family s t} {S : Shape s t}
    {x u k c : ℤ} {z : ℤ_[ℓ]} {β : 𝓞 K} {U : ℤ[X]}

theorem fibre_transport (place : Place ℓ d s x c u k z)
    (hβ : atRoot (fibrePolynomial ℤ d c) β = 0)
    (φ : 𝓞 K →+* ZMod (ℓ^b)) (hb : 0 < b) (hl : m ≤ ℓ)
    (hφ : (ℓ : ZMod (ℓ^b)) ∣ φ (β - (u : 𝓞 K)))
    (fit : Fits s a σ q (N+s) m ν) (hm : 0 < m) (hν : 0 < ν)
    (str : Families.Strong S P a q) (w : Widths s L N B r m A)
    (hd : degreeCost s * d ≤ N) (hU : U.natDegree ≤ d)
    (hB : ℓ ^ (fibreCost s * d * totalCost s) * (1 + mass U) ≤ B) :
    let F := fibrePolynomial ℤ d c
    let α := algebraMap (𝓞 K) R β
    let Xs := expanded s L N B r m ν (Int.castRingHom R)
    ∃ y : ℤ, 0 ≤ y ∧ y < (ℓ : ℤ) ^ (2*s) ∧
      (ℓ : ℤ) ^ (2*s) ∣ (multiplier F u ℓ s : ℤ) * y - U.eval x ∧
      ((multiplier F u ℓ s : ℤ) * y).natAbs ≤ ℓ ^ (proxyCost s * d) ∧
      FixedRide φ P
        (central s (((multiplier F u ℓ s : ℤ) * y : ℤ) : R) * Xs ·)
        (central s (scaleAt F u k ℓ s α * atRoot U α) * Xs ·)
        (2 * layerCost m ν (ℓ^b) (shiftCost s * log (ℓ : ℝ)))
        (10 / A + 2 * layerLoss s ν b a σ) := by
  intro F α Xs
  obtain ⟨y, Q, hy, hy', _, hproxy, cert, hdeg, hmass, _⟩ := place.flatten hU
  refine ⟨y, hy, hy', hproxy, place.proxy_bound hy hy', ?_⟩
  have hα : atRoot F α = 0 := by
    rw [show α = _ from rfl, ← map_atRoot]
    exact (congrArg _ hβ).trans (map_zero _)
  have hx : algebraMap (𝓞 K) R (β - (u : 𝓞 K)) = α - Int.castRingHom R u := by
    rw [map_sub, map_intCast]
    rfl
  have hH : 0 ≤ (shiftCost s : ℝ) * log (ℓ : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hℓ.out.pos))
  have ride := integral_transport fit hm hν str w φ hb hl hx hφ hH
    (place.transport_height hβ) cert hα (hdeg.trans hd) (hmass.trans hB)
  rw [target_eq] at ride
  have r' := ride.translate (central s (((multiplier F u ℓ s : ℤ) * y : ℤ) : R))
  simpa only [F, α, Xs, ← mul_assoc, ← central_add, add_sub_cancel] using r'

end Consecutive.Gamma
end
end
end FileGammaFibre

-- Runs.GammaEmbed
section FileGammaEmbed
section
noncomputable section

namespace Consecutive.Gamma

open NumberField Filter OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

variable {s t : ℕ} [NeZero t] {E K : Type} [Field E] [Field K]
    {ι : Type} [Fintype ι] {P : Family s t} {h δ : ℝ}

theorem good_map (f : E →+* K) (g : 𝓞 E →+* 𝓞 K) (hg : ∀ x, (g x : K) = f x)
    {x y : ι → G s (𝓞 E)} {U : Matrix ι ι (𝓞 E)} (hU : Good E P x y U h δ) :
    Good K P (Unitriangular.map g ∘ x) (Unitriangular.map g ∘ y) (U.map g) h δ := by
  have hinj : Function.Injective g := by
    intro a b he
    apply RingOfIntegers.coe_injective
    apply f.injective
    rw [← hg, ← hg, he]
  constructor
  · intro _
    change (g.mapMatrix U).det ≠ 0
    rw [← g.map_det]
    exact (map_ne_zero_iff g hinj).mpr hU.det_ne
  · intro v i
    simpa only [Matrix.map_apply, hg, InfinitePlace.comap_apply] using hU.row (v.comap f) i
  · filter_upwards [hU.leaks] with p hp _ ψ a
    have hm : (U.map g).map (residue K ψ) = U.map (residue E (ψ.comp g)) := rfl
    rw [hm]
    simp only [Function.comp_apply, ← Unitriangular.map_comp]
    exact hp (ψ.comp g) a

end Consecutive.Gamma
end
end
end FileGammaEmbed
