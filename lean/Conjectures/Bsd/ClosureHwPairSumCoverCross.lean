import Mathlib
import Conjectures.Bsd.ClosureHwPairFiberTentKernel
import Conjectures.Bsd.ClosureHwStripMomentMass

/- Slot-pair summation with exact cover cross-term decomposition for
the two-color scalar bound behind `ClutchGameSupply`, replacing the
band-split sqrt factor.  The total reward is the sum over all slot
pairs of the fiber rewards, at most the pair sum of the coefficient
times the tent kernel, at most `(Cp / 5)` times the pair sum of
`m_j m_k b_j b_k exp ((x_k - x_j) / 2)` with `Cp` depending only on
`S`; cover is exactly the cross-term pair sum with factors
`(1 - exp (-ell_j)) ell_k`.  The remaining obstruction is the
per-pair ratio between these two pair sums at small `ell`. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly

namespace ClosureHwPairSumCoverCrossAux

lemma strip_b_ge (q : Strip) : 1000 ≤ q.b := by
  have h := q.bank
  have hc := q.clip
  linarith only [h, hc]

lemma coeff_absorb (q q' : Strip) :
    q.m * q'.m * q.b * q'.b + 3 * (q.m * q'.m) ≤
      2 * (q.m * q'.m * q.b * q'.b) := by
  have hb : (1000 : ℝ) ≤ q.b := strip_b_ge q
  have hb' : (1000 : ℝ) ≤ q'.b := strip_b_ge q'
  have hmm : (0 : ℝ) ≤ q.m * q'.m :=
    mul_nonneg q.weight.le q'.weight.le
  have hprod : (3 : ℝ) ≤ q.b * q'.b := by
    calc (3 : ℝ) ≤ 1000 * 1000 := by norm_num
      _ ≤ q.b * q'.b :=
          mul_le_mul hb hb' (by norm_num) (by linarith only [hb])
  have h1 : 3 * (q.m * q'.m) ≤ (q.m * q'.m) * (q.b * q'.b) :=
    by rw [mul_comm 3 (q.m * q'.m)]; exact mul_le_mul_of_nonneg_left hprod hmm
  have h2 : q.m * q'.m * q.b * q'.b = (q.m * q'.m) * (q.b * q'.b) := by
    ring
  linarith only [h1, h2]

lemma coeff_nonneg (q q' : Strip) :
    (0 : ℝ) ≤ q.m * q'.m * q.b * q'.b + 3 * (q.m * q'.m) := by
  have hb : (0 : ℝ) ≤ q.b := by linarith only [strip_b_ge q]
  have hb' : (0 : ℝ) ≤ q'.b := by linarith only [strip_b_ge q']
  have h1 : (0 : ℝ) ≤ q.m * q'.m * q.b * q'.b :=
    mul_nonneg (mul_nonneg (mul_nonneg q.weight.le q'.weight.le) hb) hb'
  have h2 : (0 : ℝ) ≤ 3 * (q.m * q'.m) :=
    mul_nonneg (by norm_num) (mul_nonneg q.weight.le q'.weight.le)
  linarith only [h1, h2]

lemma cc_nonneg (q q' : Strip) :
    (0 : ℝ) ≤ q.m * q'.m * q.b * q'.b := by
  have hb : (0 : ℝ) ≤ q.b := by linarith only [strip_b_ge q]
  have hb' : (0 : ℝ) ≤ q'.b := by linarith only [strip_b_ge q']
  exact mul_nonneg (mul_nonneg (mul_nonneg q.weight.le q'.weight.le) hb) hb'

end ClosureHwPairSumCoverCrossAux

open ClosureHwPairSumCoverCrossAux in
theorem Conjectures.Bsd.ClosureHwPairSumCoverCross : ∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ Cp Cz : ℝ, 0 < Cp ∧ 0 < Cz ∧ ∃ n : ℕ, ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color), L.reward R χ = ∑ j, ∑ k, (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ∧ L.reward R χ ≤ ∑ j, ∑ k, (((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) + 3 * ((L.slot j).m * (L.slot k).m)) * Conjectures.Bsd.SeedTests.Window.kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) ∧ L.reward R χ ≤ (Cp / 10) * ∑ j, ∑ k, (((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) + 3 * ((L.slot j).m * (L.slot k).m)) * Real.exp (((L.slot k).x - (L.slot j).x) / 2) ∧ L.reward R χ ≤ (Cp / 5) * ∑ j, ∑ k, ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) * Real.exp (((L.slot k).x - (L.slot j).x) / 2) ∧ L.cover = ∑ j, ∑ k, (((L.slot j).m * (L.slot j).b) * ((L.slot k).m * (L.slot k).b) * Real.exp (((L.slot k).x - (L.slot j).x) / 2) * (1 - Real.exp (-(L.slot j).ℓ)) * (L.slot k).ℓ) ∧ (∀ j k : I × Bool, (((L.slot j).m * (L.slot j).b) * ((L.slot k).m * (L.slot k).b) * Real.exp (((L.slot k).x - (L.slot j).x) / 2) * (1 - Real.exp (-(L.slot j).ℓ)) * (L.slot k).ℓ) ≤ L.cover) ∧ (∀ j k : I × Bool, ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) + 3 * ((L.slot j).m * (L.slot k).m) ≤ 2 * ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b)) := by
  intro S hKF
  obtain ⟨Cp, Cz, hCp, hCz, n, hmain⟩ :=
    Conjectures.Bsd.ClosureHwPairFiberTentKernel S hKF
  refine ⟨Cp, Cz, hCp, hCz, n, fun θ => ?_⟩
  obtain ⟨R, hgauss, hpair⟩ := hmain θ
  refine ⟨R, hgauss, ?_⟩
  intro I E _ _ _ L hL χ
  classical
  -- fiber partition of the total reward
  have hpart : L.reward R χ =
      ∑ j, ∑ k, (∑ a ∈ (Finset.univ.filter
          (fun a => (L.step a).low = j ∧ (L.step a).high = k)),
        (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) := by
    unfold Layout.reward
    calc (∑ a, (L.slot (L.step a).low).reward (L.slot (L.step a).high)
            L.d R χ (L.step a).q)
        = ∑ jk ∈ (Finset.univ : Finset (I × Bool)) ×ˢ
              (Finset.univ : Finset (I × Bool)),
            ∑ a ∈ Finset.univ.filter
                (fun a => ((L.step a).low, (L.step a).high) = jk),
              (L.slot (L.step a).low).reward (L.slot (L.step a).high)
                L.d R χ (L.step a).q :=
          (Finset.sum_fiberwise_of_maps_to
            (g := fun a => ((L.step a).low, (L.step a).high))
            (fun a _ => Finset.mem_product.mpr
              ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
            (fun a => (L.slot (L.step a).low).reward
              (L.slot (L.step a).high) L.d R χ (L.step a).q)).symm
      _ = ∑ j, ∑ k, (∑ a ∈ (Finset.univ.filter
              (fun a => (L.step a).low = j ∧ (L.step a).high = k)),
            (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr ?_ fun a ha => ?_
          · refine Finset.filter_congr fun a _ => ?_
            constructor
            · intro h1
              exact ⟨(Prod.ext_iff.mp h1).1, (Prod.ext_iff.mp h1).2⟩
            · rintro ⟨h1, h2⟩
              exact Prod.ext h1 h2
          · rw [Finset.mem_filter] at ha
            rw [ha.2.1, ha.2.2]
  have hpair_bound : ∀ j k : I × Bool,
      (∑ a ∈ (Finset.univ.filter
          (fun a => (L.step a).low = j ∧ (L.step a).high = k)),
        (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
      (((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) +
        3 * ((L.slot j).m * (L.slot k).m)) *
        kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) :=
    fun j k => (hpair L hL χ j k).2.2.1
  have hkernel_bound : ∀ j k : I × Bool,
      kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) ≤
        Cp * Real.exp (((L.slot k).x - (L.slot j).x) / 2) / 10 :=
    fun j k => (hpair L hL χ j k).2.2.2.2.2.1
  have hsum_kernel : L.reward R χ ≤
      ∑ j, ∑ k, (((L.slot j).m * (L.slot k).m * (L.slot j).b *
          (L.slot k).b) + 3 * ((L.slot j).m * (L.slot k).m)) *
        kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) := by
    rw [hpart]
    exact Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => hpair_bound j k
  have hsum_exp : L.reward R χ ≤
      (Cp / 10) * ∑ j, ∑ k, (((L.slot j).m * (L.slot k).m *
          (L.slot j).b * (L.slot k).b) +
        3 * ((L.slot j).m * (L.slot k).m)) *
        Real.exp (((L.slot k).x - (L.slot j).x) / 2) := by
    refine hsum_kernel.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hc := coeff_nonneg (L.slot j) (L.slot k)
    have h1 := mul_le_mul_of_nonneg_left (hkernel_bound j k) hc
    calc (((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) +
            3 * ((L.slot j).m * (L.slot k).m)) *
          kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x)
        ≤ (((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) +
            3 * ((L.slot j).m * (L.slot k).m)) *
          (Cp * Real.exp (((L.slot k).x - (L.slot j).x) / 2) / 10) := h1
      _ = (Cp / 10) * ((((L.slot j).m * (L.slot k).m * (L.slot j).b *
            (L.slot k).b) + 3 * ((L.slot j).m * (L.slot k).m)) *
          Real.exp (((L.slot k).x - (L.slot j).x) / 2)) := by ring
  have hsum_cc : L.reward R χ ≤
      (Cp / 5) * ∑ j, ∑ k, ((L.slot j).m * (L.slot k).m *
          (L.slot j).b * (L.slot k).b) *
        Real.exp (((L.slot k).x - (L.slot j).x) / 2) := by
    refine hsum_exp.trans ?_
    have hCp10 : (0 : ℝ) ≤ Cp / 10 := by linarith only [hCp]
    calc (Cp / 10) * ∑ j, ∑ k, (((L.slot j).m * (L.slot k).m *
              (L.slot j).b * (L.slot k).b) +
            3 * ((L.slot j).m * (L.slot k).m)) *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2)
        ≤ (Cp / 10) * ∑ j, ∑ k, (2 * ((L.slot j).m * (L.slot k).m *
              (L.slot j).b * (L.slot k).b)) *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hCp10
          refine Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => ?_
          exact mul_le_mul_of_nonneg_right
            (coeff_absorb (L.slot j) (L.slot k)) (Real.exp_pos _).le
      _ = (Cp / 5) * ∑ j, ∑ k, ((L.slot j).m * (L.slot k).m *
              (L.slot j).b * (L.slot k).b) *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
  -- cover cross-term decomposition
  have hmoment_neg : ∀ j : I × Bool,
      (L.slot j).moment (-1 / 2) =
        (L.slot j).m * (L.slot j).b * Real.exp (-(L.slot j).x / 2) *
          (1 - Real.exp (-(L.slot j).ℓ)) := by
    intro j
    exact (Conjectures.Bsd.ClosureHwStripMomentMass.1 (L.slot j)).2.2.1
  have hmoment_pos : ∀ k : I × Bool,
      (L.slot k).moment (1 / 2) =
        (L.slot k).m * (L.slot k).b * Real.exp ((L.slot k).x / 2) *
          (L.slot k).ℓ := by
    intro k
    exact (Conjectures.Bsd.ClosureHwStripMomentMass.1 (L.slot k)).2.1
  have hcross_eq : ∀ j k : I × Bool,
      (L.slot j).moment (-1 / 2) * (L.slot k).moment (1 / 2) =
        ((L.slot j).m * (L.slot j).b) * ((L.slot k).m * (L.slot k).b) *
          Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
          (1 - Real.exp (-(L.slot j).ℓ)) * (L.slot k).ℓ := by
    intro j k
    rw [hmoment_neg j, hmoment_pos k]
    have hexp : Real.exp (-(L.slot j).x / 2) *
        Real.exp ((L.slot k).x / 2) =
        Real.exp (((L.slot k).x - (L.slot j).x) / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc (L.slot j).m * (L.slot j).b * Real.exp (-(L.slot j).x / 2) *
            (1 - Real.exp (-(L.slot j).ℓ)) *
          ((L.slot k).m * (L.slot k).b * Real.exp ((L.slot k).x / 2) *
            (L.slot k).ℓ)
        = (((L.slot j).m * (L.slot j).b) * ((L.slot k).m * (L.slot k).b) *
            (1 - Real.exp (-(L.slot j).ℓ)) * (L.slot k).ℓ) *
          (Real.exp (-(L.slot j).x / 2) * Real.exp ((L.slot k).x / 2)) := by
          ring
      _ = ((L.slot j).m * (L.slot j).b) * ((L.slot k).m * (L.slot k).b) *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
            (1 - Real.exp (-(L.slot j).ℓ)) * (L.slot k).ℓ := by
          rw [hexp]; ring
  have hcover_eq : L.cover =
      ∑ j, ∑ k, ((L.slot j).m * (L.slot j).b) *
        ((L.slot k).m * (L.slot k).b) *
        Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
        (1 - Real.exp (-(L.slot j).ℓ)) * (L.slot k).ℓ := by
    have hcover : L.cover =
        (∑ j, (L.slot j).moment (-1 / 2)) *
          (∑ k, (L.slot k).moment (1 / 2)) := rfl
    rw [hcover, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => hcross_eq j k
  have hcross_nonneg : ∀ j k : I × Bool, (0 : ℝ) ≤
      ((L.slot j).m * (L.slot j).b) * ((L.slot k).m * (L.slot k).b) *
        Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
        (1 - Real.exp (-(L.slot j).ℓ)) * (L.slot k).ℓ := by
    intro j k
    have hb_j : (0 : ℝ) ≤ (L.slot j).b := by
      linarith only [strip_b_ge (L.slot j)]
    have hb_k : (0 : ℝ) ≤ (L.slot k).b := by
      linarith only [strip_b_ge (L.slot k)]
    have h1 : (0 : ℝ) ≤ 1 - Real.exp (-(L.slot j).ℓ) := by
      have he : Real.exp (-(L.slot j).ℓ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith only [(L.slot j).pos])
      linarith only [he]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (L.slot j).weight.le hb_j)
      (mul_nonneg (L.slot k).weight.le hb_k)) (Real.exp_pos _).le) h1)
      (L.slot k).pos.le
  have hcross_le : ∀ j k : I × Bool,
      ((L.slot j).m * (L.slot j).b) * ((L.slot k).m * (L.slot k).b) *
          Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
          (1 - Real.exp (-(L.slot j).ℓ)) * (L.slot k).ℓ ≤ L.cover := by
    intro j k
    rw [hcover_eq]
    refine le_trans ?_ (Finset.single_le_sum
      (fun j' _ => Finset.sum_nonneg fun k' _ => hcross_nonneg j' k')
      (Finset.mem_univ j))
    exact Finset.single_le_sum (fun k' _ => hcross_nonneg j k')
      (Finset.mem_univ k)
  exact ⟨hpart, hsum_kernel, hsum_exp, hsum_cc, hcover_eq, hcross_le,
    fun j k => coeff_absorb (L.slot j) (L.slot k)⟩
