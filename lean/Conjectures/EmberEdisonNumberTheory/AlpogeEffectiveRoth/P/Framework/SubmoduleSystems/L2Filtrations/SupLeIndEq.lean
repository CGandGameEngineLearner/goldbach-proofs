module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.AppEqRel

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework

namespace RealValuedLattice
variable {L L' : Type*} [Lattice L] [RealValuedLattice L] [Lattice L'] [RealValuedLattice L']

theorem relBound_77 (a b : L) : rel a b ≤ rankDistance a b := by linarith [relIdentity_2 a b, relNonneg b a]

theorem relBound_60 (a b a' b' : L) : rel a b ≤ rel a' b' + rankDistance a a' + rankDistance b b' := by
  linarith [relBound_2 a a' b, relBound_2 a' b' b, relBound_77 a a', relBound_77 b' b, supCommInfCommEq b b']

section Extend
variable {P : L → L' → Prop} (short : ∀ {a a' b b'}, P a a' → P b b' → rel a' b' ≤ rel a b)
  (dense : ∀ a, a ∈ isAlgClosedIsLocalRing {b | ∃ b', P b b'})
include short

theorem addLeAddShortLe {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') : rankDistance a' b' ≤ rankDistance a b := by
  rw [relIdentity_2, relIdentity_2]
  exact add_le_add (short ha hb) (short hb ha)

include dense

theorem existsDenseOneDivPosOfNat_2 (a : L) : ∃ c : L', ∀ x x', P x x' → rankDistance c x' ≤ rankDistance a x := by
  choose b hb isOpenMemTarget using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := existsLimSig b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    linarith [addLeAddShortLe short (hb' m) (hb' n), relBound_4 (b m) a (b n), supCommInfCommEq (b m) a, isOpenMemTarget m, isOpenMemTarget n,
      hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (rankDistance a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  linarith [addLeAddShortLe short (hb' n) hx, relBound_4 c (b' n) x', supCommInfCommEq c (b' n), relBound_4 (b n) a x,
    supCommInfCommEq (b n) a, isOpenMemTarget n]

theorem existsShortDense (val_eq : ∀ {a a'}, P a a' → val a' = val a) :
    ∃ f : L →o L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  choose f hf using existsDenseOneDivPosOfNat_2 short dense
  refine ⟨⟨f, fun a b hab => aLeB (le_of_forall_pos_le_add fun ε hε => ?_)⟩, fun a a' h =>
    aEqB_5 (le_antisymm ((hf a a a' h).trans_eq (valueEqZero_30 a)) (valueNonneg_8 _ _)), fun a => ?_⟩
  · obtain ⟨x, ⟨x', hx⟩, isOpenMemTarget⟩ := dense a (ε / 4) (by positivity)
    obtain ⟨y, ⟨y', hy⟩, valuationIff_2⟩ := dense b (ε / 4) (by positivity)
    linarith [relBound_60 (f a) (f b) x' y', short hx hy, relBound_60 x y a b, relEqZero hab, hf a x x' hx,
      hf b y y' hy, supCommInfCommEq x a, supCommInfCommEq y b]
  · refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, isOpenMemTarget⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (subBound (f a) x')
    have h₂ := abs_le.1 (subBound a x)
    change |val (f a) - val a| ≤ _
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
end Extend

theorem cBound_5 {s : Set L} (dense : ∀ a, a ∈ isAlgClosedIsLocalRing s) {f : L → ℝ} {c : ℝ}
    (hf : ∀ a, ∀ ε > 0, ∃ δ > 0, ∀ b, rankDistance a b < δ → f a ≤ f b + ε) (h : ∀ a ∈ s, f a ≤ c) (a : L) : f a ≤ c :=
  le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨δ, hδ, isOpenMemTarget⟩ := hf a ε hε
    obtain ⟨b, hb, hab⟩ := dense a δ hδ
    linarith [isOpenMemTarget b hab, h b hb]

end RealValuedLattice

namespace CompleteRankLattice
variable {L L' : Type*} [CompleteRankLattice L] [CompleteRankLattice L']

theorem supLeIndEq {f : L → L'} (hf : Monotone f) (hvImpl : ∀ a, val (f a) = val a) {x a b : L} (ha : a ≤ x) (hb : b ≤ x)
    (sum : val x ≤ val a + val b) (ind : Disjoint (f a) (f b)) : f x = f a ⊔ f b := by
  refine (RealValuedLattice.aEqB_3 (sup_le (hf ha) (hf hb)) ?_).symm
  have := RealValuedLattice.val_sup_add_val_inf (f a) (f b)
  rw [ind.eq_bot, val_bot, hvImpl, hvImpl] at this
  rw [hvImpl]
  linarith

end CompleteRankLattice

end ArithmeticProofFramework
