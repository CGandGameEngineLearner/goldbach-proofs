module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.StabSpecialLinearGroup
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DerivationIntermediateFieldCondition

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def AntiCondition (P : ℤ → M.Sub Unit) (n : ℕ) (f : M.toSubmoduleSystem.subalgebraEnd) : Prop := ∀ j, (P j).subInProof_3 f ≤ P (j - n)

namespace AntiCondition
variable {P : ℤ → M.Sub Unit} {m n : ℕ} {f g : M.toSubmoduleSystem.subalgebraEnd}

theorem mono (anti : Antitone P) (h : AntiCondition P m f) (hmn : m ≤ n) : AntiCondition P n f :=
  fun j => (h j).trans (anti (by omega))

theorem ackMembership : AntiCondition P 0 1 := by
  rintro j _ ⟨x, hx, rfl⟩
  rw [Nat.cast_zero, sub_zero]
  exact hx

theorem aevalIff : AntiCondition P n 0 := by
  rintro j _ ⟨x, -, rfl⟩
  exact (P _).1.zero_mem

theorem add (hf : AntiCondition P n f) (hg : AntiCondition P n g) : AntiCondition P n (f + g) := by
  rintro j _ ⟨x, hx, rfl⟩
  exact (P _).1.add_mem (hf j ⟨x, hx, rfl⟩) (hg j ⟨x, hx, rfl⟩)

theorem smul (c : K) (hf : AntiCondition P n f) : AntiCondition P n (c • f) := by
  rintro j _ ⟨x, hx, rfl⟩
  exact (P _).1.smul_mem c (hf j ⟨x, hx, rfl⟩)

theorem mul (hf : AntiCondition P m f) (hg : AntiCondition P n g) : AntiCondition P (m + n) (f * g) := by
  rintro j _ ⟨x, hx, rfl⟩
  have := hf (j - n) ⟨_, hg j ⟨x, hx, rfl⟩, rfl⟩
  rwa [show j - n - m = j - (m + n : ℕ) by push_cast; ring] at this
end AntiCondition

variable (G : SubalgebraEndIdemSupportIdentityData_2 M) {P : ℤ → M.Sub Unit}

theorem sumMembership_36 {n : ℕ} {J : Type} (s : Finset J) {f : J → ℤ → K} (h : ∀ a ∈ s, AntiCondition P n (G.instMulIdentityCard (f a))) :
    AntiCondition P n (G.instMulIdentityCard (∑ a ∈ s, f a)) := by
  refine Finset.sum_induction f (fun g => AntiCondition P n (G.instMulIdentityCard g)) (fun g g' hg hg' => ?_) ?_ h
  · rw [G.addIdentity_109]; exact hg.add hg'
  · rw [← zero_smul K (0 : ℤ → K), G.smulMulAssocMulIdentityEq, zero_smul]; exact AntiCondition.aevalIff

theorem stabEqOne (a b : ℤ) : stabInProof_2 K a b 0 = 1 := by
  funext i; simp [stabInProof_2]

theorem addIdentity_211 (n : ℕ) : stabInProof_2 K (-1) 0 (n + 1) = stabInProof_2 K (-1) (-1) n + stabInProof_2 K (-1) (-1) (n + 1) := by
  funext i
  simp only [stabInProof_2, Pi.add_apply]
  rw [← Int.cast_add, ← Ring.choose_succ_succ]
  congr 2
  ring

theorem addEqRange_7 (n : ℕ) : stabInProof_2 K 1 1 (n + 1) =
    (-1 : K) • ∑ a ∈ Finset.range (n + 1), stabInProof_2 K 1 1 a * stabInProof_2 K (-1) (-1) (n + 1 - a) := by
  funext i
  have h := Ring.add_choose_eq (r := 1 * i + 1) (s := -1 * i + -1) (n + 1) (Commute.all _ _)
  rw [show 1 * i + 1 + (-1 * i + -1) = 0 by ring, Ring.choose_zero_succ,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self, Ring.choose_zero_right,
    mul_one] at h
  simp only [stabInProof_2, Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, neg_one_smul]
  rw [eq_neg_of_add_eq_zero_right h.symm]
  push_cast
  rfl

theorem oneIdentityAckMembership (anti : Antitone P) (h : ∀ n, AntiCondition P n (G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n))) (n : ℕ) :
    AntiCondition P n (G.instMulIdentityCard (stabInProof_2 K (-1) 0 n)) := by
  cases n with
  | zero => rw [stabEqOne, G.oneIdentity_22]; exact AntiCondition.ackMembership
  | succ n => rw [addIdentity_211, G.addIdentity_109]; exact ((h n).mono anti n.le_succ).add (h (n + 1))

theorem strongInductionOnOneIdentity (h : ∀ n, AntiCondition P n (G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n))) (n : ℕ) :
    AntiCondition P n (G.instMulIdentityCard (stabInProof_2 K 1 1 n)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [stabEqOne, G.oneIdentity_22]; exact AntiCondition.ackMembership
    | succ n =>
      rw [addEqRange_7, G.smulMulAssocMulIdentityEq]
      refine (sumMembership_36 G _ fun a ha => ?_).smul _
      have ha := Finset.mem_range.1 ha
      have := (ih a ha).mul (h (n + 1 - a))
      rwa [Nat.add_sub_cancel' ha.le, ← G.mulIdentity_91] at this

end ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
