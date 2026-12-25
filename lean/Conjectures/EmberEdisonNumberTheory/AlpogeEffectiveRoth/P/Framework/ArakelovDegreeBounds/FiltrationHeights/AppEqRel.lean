module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework

namespace RealValuedLattice
variable {L L' L'' : Type*} [Lattice L] [RealValuedLattice L] [Lattice L'] [RealValuedLattice L'] [Lattice L''] [RealValuedLattice L'']

theorem subLeSubLeMapSupLe {f : L → L'} (hf : Monotone f)
    (hvImpl : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) : rankDistance (f a) (f b) ≤ rankDistance a b :=
  (sub_le_sub (strictMonotoneLe (hf.le_map_sup a b)) (strictMonotoneLe (hf.map_inf_le a b))).trans (hvImpl _ _ inf_le_sup)

theorem leAntisymmLeOfForallPosLeAddEq {s : Set L} (dense : ∀ a, a ∈ isAlgClosedIsLocalRing s) {f g : L → L'} (hf : ∀ a b, rankDistance (f a) (f b) ≤ rankDistance a b)
    (hg : ∀ a b, rankDistance (g a) (g b) ≤ rankDistance a b) (h : ∀ a ∈ s, f a = g a) (a : L) : f a = g a := by
  refine aEqB_5 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (valueNonneg_8 _ _))
  obtain ⟨b, hb, hab⟩ := dense a (ε / 2) (half_pos hε)
  have h₁ := relBound_4 (f a) (f b) (g a)
  have h₂ := hg a b
  rw [← h b hb, supCommInfCommEq] at h₂
  linarith [hf a b]

section Extend
variable {P : L → L' → Prop} (val_eq : ∀ {a a'}, P a a' → val a' = val a)
  (inf : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊓ b) (a' ⊓ b')) (dense : ∀ a, a ∈ isAlgClosedIsLocalRing {b | ∃ b', P b b'})
include val_eq inf

theorem valEqInfEq {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') : rankDistance a' b' = rankDistance a b := by
  rw [addIdentity_27, addIdentity_27, val_eq ha, val_eq hb, val_eq (inf ha hb)]

include dense

theorem existsDenseOneDivPosOfNat (a : L) : ∃ c : L', ∀ x x', P x x' → rankDistance c x' ≤ rankDistance a x := by
  choose b hb isOpenMemTarget using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := existsLimSig b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [valEqInfEq val_eq inf (hb' m) (hb' n)]
    linarith [relBound_4 (b m) a (b n), supCommInfCommEq (b m) a, isOpenMemTarget m, isOpenMemTarget n, hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (rankDistance a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  have e := valEqInfEq val_eq inf (hb' n) hx
  linarith [relBound_4 c (b' n) x', supCommInfCommEq c (b' n), relBound_4 (b n) a x, supCommInfCommEq (b n) a, isOpenMemTarget n]

theorem appEqRel : ∃ f : L → L', (∀ a a', P a a' → f a = a') ∧ (∀ a, val (f a) = val a) ∧
    ∀ a b, f (a ⊓ b) = f a ⊓ f b := by
  choose f hf using existsDenseOneDivPosOfNat val_eq inf dense
  have ext : ∀ a a', P a a' → f a = a' := fun a a' h =>
    aEqB_5 (le_antisymm ((hf a a a' h).trans_eq (valueEqZero_30 a)) (valueNonneg_8 _ _))
  have evalBoundInProof : ∀ a b, rankDistance (f a) (f b) ≤ rankDistance a b := fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x, ⟨x', hx⟩, isOpenMemTarget⟩ := dense b (ε / 2) (half_pos hε)
    linarith [relBound_4 (f a) x' (f b), supCommInfCommEq x' (f b), hf a x x' hx, hf b x x' hx, relBound_4 a b x]
  refine ⟨f, ext, fun a => ?_, fun a b => ?_⟩
  · refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, isOpenMemTarget⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (subBound (f a) x')
    have h₂ := abs_le.1 (subBound a x)
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
  · refine leAntisymmLeOfForallPosLeAddEq dense (f := fun a => f (a ⊓ b)) (g := fun a => f a ⊓ f b)
      (fun _ _ => (evalBoundInProof _ _).trans (relIdentityAddLeAddLe ..)) (fun _ _ => (relIdentityAddLeAddLe ..).trans (evalBoundInProof _ _)) ?_ a
    rintro a ⟨a', ha⟩
    simp only [inf_comm a, inf_comm (f a)]
    refine leAntisymmLeOfForallPosLeAddEq dense (f := fun b => f (b ⊓ a)) (g := fun b => f b ⊓ f a)
      (fun _ _ => (evalBoundInProof _ _).trans (relIdentityAddLeAddLe ..)) (fun _ _ => (relIdentityAddLeAddLe ..).trans (evalBoundInProof _ _)) ?_ b
    rintro b ⟨b', hb⟩
    rw [ext _ _ (inf hb ha), ext _ _ ha, ext _ _ hb]
end Extend
end RealValuedLattice

end ArithmeticProofFramework
