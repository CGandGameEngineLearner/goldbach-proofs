module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.Isometry
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.AddBound2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.InstCompleteSpaceSub
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.OfApply

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework.LatticeIntegralIntervalSubLeftTheory
open L2Point ShiftLattice RealValuedLattice
variable {L : Type*} [Lattice L] [ShiftLattice L]

private theorem tendstoGtAtTop_84 {S : Set L} (ne : S.Nonempty) {M : L} (hM : IsLUB S M) {J : ℕ → L}
    (le : ∀ n, J n ≤ M) (h : ∀ x ∈ S, Tendsto (fun n => rel x (J n)) atTop (𝓝 0)) :
    Tendsto (fun n => rankDistance (J n) M) atTop (𝓝 0) := by
  have hSupClosureEqSupClosureMin : supClosure S ⊆ {x | Tendsto (fun n => rel x (J n)) atTop (𝓝 0)} := supClosure_min h fun x hx y hy =>
    squeeze_zero (fun _ => relNonneg ..) (fun _ => relBound_13 ..) (by simpa using Tendsto.add hx hy)
  have lub := isLUB_supClosure.2 hM
  obtain ⟨M', hValSupClosedSupClosure, val'⟩ := existsIsLUB supClosed_supClosure.directedOn (ne.mono subset_supClosure)
    ⟨val M, by rintro _ ⟨x, hx, rfl⟩; exact strictMonotoneLe (lub.1 hx)⟩
  obtain rfl := lub.unique hValSupClosedSupClosure
  refine tendsto_order.2 ⟨fun ε hε => Eventually.of_forall fun n => hε.trans_le (valueNonneg_8 ..), fun ε hε => ?_⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, isOpenMemTarget, -⟩ := val'.exists_between (sub_lt_self _ (half_pos hε))
  filter_upwards [(hSupClosureEqSupClosureMin hx).eventually_lt_const (half_pos hε)] with n hn
  rw [subIdentity_3 (le n)]
  linarith [subEqRel x (J n), relNonneg (J n) x]

variable (F G : L2Point L) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)
include hτ

private theorem grpOverEqENNReal : ∃ M : L2Point L, IsLUB (range fun s => (term F G τ s).pt) M.pt := by
  have upper : (F.submoduleEqTop G).pt ∈ upperBounds (range fun s => (term F G τ s).pt) := by
    rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with h | h
    · have := F.monotoneGtShift (mul_nonpos_of_nonneg_of_nonpos hτ.1 h)
      simp only [shiftEqA] at this
      exact (inf_le_left.trans this).trans le_sup_left
    · have := G.monotoneGtShift (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sub_nonneg.2 hτ.2)) h)
      simp only [shiftEqA] at this
      exact (inf_le_right.trans this).trans le_sup_right
  have upper' := upper
  rw [← upperBounds_supClosure] at upper'
  obtain ⟨m, lub, -⟩ := existsIsLUB (s := supClosure (range fun s => (term F G τ s).pt))
    supClosed_supClosure.directedOn ((range_nonempty _).mono subset_supClosure)
    ⟨val (F.submoduleEqTop G).pt, by rintro _ ⟨x, hx, rfl⟩; exact strictMonotoneLe (upper' hx)⟩
  rw [isLUB_supClosure] at lub
  have fin := integrableOnGtRel_3 (lub.1 (mem_range_self 0)) (lub.2 upper)
  refine ⟨⟨m, fun r hr => lub.2 ?_, fin.1, fin.2⟩, lub⟩
  rintro _ ⟨s, rfl⟩
  exact ((term F G τ s).chain r hr).trans ((ShiftLattice.shift r).monotone (lub.1 (mem_range_self s)))

private theorem distBound_252 {M : L2Point L} (hM : IsLUB (range fun s => (term F G τ s).pt) M.pt) (H : L2Point L) :
    dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 := by
  have factorialBound : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have small : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose a δ k pos cellInProof start stop sum using fun n : ℕ =>
    addLeENNReal (continuousGtDist F G H τ) (continuousInProof_15 F G H τ)
      (neg_lt_self (n.cast_add_one_pos (α := ℝ))) hτ (Nat.one_div_pos_of_nat (n := n))
  have lim : Tendsto (fun n => rankDistance (of_applyInProof F G τ (a n) (δ n) (k n)).pt M.pt) atTop (𝓝 0) := by
    refine tendstoGtAtTop_84 (range_nonempty _) hM (fun n => ofApplyLeENNReal F G fun j _ => hM.1 (mem_range_self _)) ?_
    rintro _ ⟨t, rfl⟩
    refine squeeze_zero' (Eventually.of_forall fun _ => relNonneg ..) ?_
      (by simpa only [zero_mul] using small.mul_const (rank L))
    filter_upwards [factorialBound.eventually_ge_atTop (|t| + 1), small.eventually_le_const one_pos] with n signIdentity one
    obtain ⟨j, hj, isOpenMemTarget⟩ := addBound_134 (a := a n) (t := t) (k := k n) (pos n)
      (by linarith [start n, neg_abs_le t]) (by linarith [stop n, le_abs_self t])
    refine (relBound _ (termLeOfApply F G τ _ _ hj)).trans ((relLeRank_2 F G hτ ..).trans ?_)
    exact mul_le_mul_of_nonneg_right (isOpenMemTarget.trans (cellInProof n)) rankNonneg
  have bound := ((tendstoGtLog_3 F G H τ).comp factorialBound).add small
  refine le_of_forall_pos_le_add fun ε hε => distLeC lim H ?_
  filter_upwards [bound.eventually_le_const (add_lt_add_right hε _)] with n hn
  exact (distBound_155 F G H hτ _ (pos n).le _).trans ((sum n).trans hn)

theorem isLUBLeDist : ∃ M : L2Point L,
    IsLUB (range fun s => ShiftLattice.shift (τ * s) F.pt ⊓ ShiftLattice.shift (-(1 - τ) * s) G.pt) M.pt ∧
    ∀ H, dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2 :=
  (grpOverEqENNReal F G hτ).imp fun _ hM => ⟨hM, distBound_252 F G hτ hM⟩

end ArithmeticProofFramework.LatticeIntegralIntervalSubLeftTheory
