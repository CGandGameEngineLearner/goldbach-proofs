
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HerbrandWD.HerbrandTower
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.NormNum

/-! Explicit subgroup chains and checks of both clocks, including the tail. -/

noncomputable section
namespace LFInfra.HerbrandWD
namespace Regression

variable {G : Type*} [Group G] [Finite G] (H L : Subgroup G)

def series (h : L ≤ H) : Lower G where
  level t := if t ≤ 1 then ⊤ else if t ≤ 3 then H else if t ≤ 5 then L else ⊥
  anti x y hxy := by
    dsimp only
    split_ifs <;> first | exact h | exact le_rfl | exact le_top | exact bot_le | linarith
  terminal := ⟨6, by norm_num⟩

theorem series_values (h : L ≤ H) :
    let F := series H L h
    let u := 1 + 2 * ((Nat.card H : ℝ) / Nat.card G)
    let v := u + 2 * ((Nat.card L : ℝ) / Nat.card G)
    F.phi 1 = 1 ∧ F.phi 3 = u ∧ F.phi 5 = v ∧ F.phi 7 = v + 2 * (1 / Nat.card G : ℝ) := by
  let F := series H L h
  have h0 : F.level 0 = ⊤ := by norm_num [F, series]
  have e₁ := F.affine_on (a := 0) (b := 1) (A := ⊤) (by norm_num)
    (fun t ht => by simp [F, series, ht.2.le])
  have e₂ := F.affine_on (a := 1) (b := 3) (A := H) (by norm_num)
    (fun t ht => by simp [F, series, not_le.mpr ht.1, ht.2.le])
  have e₃ := F.affine_on (a := 3) (b := 5) (A := L) (by norm_num)
    (fun t ht => by
      simp [F, series, show ¬ t ≤ 1 by linarith [ht.1], not_le.mpr ht.1, ht.2.le])
  have e₄ := F.affine_on (a := 5) (b := 7) (A := ⊥) (by norm_num)
    (fun t ht => by
      simp [F, series, show ¬ t ≤ 1 by linarith [ht.1], show ¬ t ≤ 3 by linarith [ht.1],
        not_le.mpr ht.1])
  have hg : (Nat.card G : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  norm_num [Lower.slope, h0, Subgroup.card_top, Subgroup.card_bot, div_self hg] at e₁ e₂ e₃ e₄
  exact ⟨e₁, by linarith, by linarith, by rw [one_div]; linarith⟩

theorem restrict_series (h : L ≤ H) :
    (series H L h).restrict H = series ⊤ (L.subgroupOf H) le_top := by
  have e : ((series H L h).restrict H).level = (series ⊤ (L.subgroupOf H) le_top).level := by
    funext t
    simp only [Lower.restrict, series]
    split_ifs <;> simp [Subgroup.top_subgroupOf, Subgroup.subgroupOf_self, Subgroup.bot_subgroupOf]
  generalize (series H L h).restrict H = F at *
  generalize series ⊤ (L.subgroupOf H) le_top = F' at *
  cases F
  cases F'
  congr

variable [H.Normal]

def Checkpoint (F : Lower G) (t u v : ℝ) : Prop :=
  F.phi t = v ∧ (F.restrict H).phi t = u ∧ (F.quotient H).phi u = v ∧
  F.psi v = t ∧ (F.quotient H).psi v = u ∧ (F.restrict H).psi u = t ∧
  (F.quotient H).upper v = (F.level t).map (QuotientGroup.mk' H)

theorem checkpoint (F : Lower G) (t u v : ℝ) (hG : F.phi t = v)
    (hH : (F.restrict H).phi t = u) : Checkpoint H F t u v := by
  have hQ : (F.quotient H).phi u = v := by rw [← hH, ← F.phi_tower, hG]
  have hp : F.psi v = t := by rw [← hG, Lower.psi_phi]
  refine ⟨hG, hH, hQ, hp, by rw [← hQ, Lower.psi_phi], by rw [← hH, Lower.psi_phi], ?_⟩
  rw [Lower.upper_quotient, Lower.upper, hp]

abbrev C4 := Multiplicative (ZMod 4)
abbrev C2 := Multiplicative (ZMod 2)
def evenC4 : Subgroup C4 := Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))

theorem card_even : Nat.card evenC4 = 2 := by
  rw [evenC4, Nat.card_zpowers]
  exact orderOf_eq_prime (by decide) (by decide)

theorem card_C4 : Nat.card C4 = 4 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

def quotientC2 : (C4 ⧸ evenC4) ≃* C2 := by
  have hc : Nat.card (C4 ⧸ evenC4) = 2 := by
    rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, card_C4, card_even]
  letI := isCyclic_of_prime_card hc
  apply mulEquivOfCyclicCardEq
  rw [hc, Nat.card_congr (Multiplicative.toAdd (α := ZMod 2)), Nat.card_zmod]

def projection : C4 →* C2 := quotientC2.toMonoidHom.comp (QuotientGroup.mk' evenC4)

theorem projection_onto : Function.Surjective projection :=
  quotientC2.surjective.comp (QuotientGroup.mk'_surjective _)

theorem projection_kernel : projection.ker = evenC4 := by
  ext x
  rw [MonoidHom.mem_ker]
  change quotientC2 (QuotientGroup.mk' evenC4 x) = 1 ↔ _
  rw [map_eq_one_iff _ quotientC2.injective]
  exact QuotientGroup.eq_one_iff x

abbrev D4 := DihedralGroup 4
def rotations : Subgroup D4 := Subgroup.zpowers (DihedralGroup.r 1)
def halfTurns : Subgroup D4 := Subgroup.center D4

theorem card_rotations : Nat.card rotations = 4 := by
  rw [rotations, Nat.card_zpowers, DihedralGroup.orderOf_r_one]

theorem card_halfTurns : Nat.card halfTurns = 2 := by
  rw [halfTurns, DihedralGroup.center_eq_closure_of_even_ne_two (by decide) (by decide),
    Nat.card_zpowers]
  exact orderOf_eq_prime (by decide) (by decide)

theorem half_le : halfTurns ≤ rotations := by
  rw [halfTurns, DihedralGroup.center_eq_closure_of_even_ne_two (by decide) (by decide),
    Subgroup.zpowers_le, rotations, ← DihedralGroup.r_one_pow]
  exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _

theorem rotations_normal : rotations.Normal := by
  apply Subgroup.normal_of_index_eq_two
  rw [Subgroup.index_eq_card_div, DihedralGroup.nat_card, card_rotations]

end Regression
end LFInfra.HerbrandWD
