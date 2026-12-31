
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.Reciprocity


noncomputable section
namespace LanglandsGaloisGeo.HasseArfSatake

namespace Counterexample

abbrev C6 := Multiplicative (ZMod 6)

def wild : Subgroup C6 := Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 6) ^ 2)

theorem wild_card : Nat.card wild = 3 := by
  rw [wild, Nat.card_zpowers, orderOf_pow' _ (by decide), orderOf_ofAdd_eq_addOrderOf,
    ZMod.addOrderOf_one]
  rfl

def F : Filtration C6 where
  lower i := if i = 0 then ⊤ else if i = 1 then wild else ⊥
  anti := by
    intro i j hij
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  stop := 2
  ends := by simp

theorem half : F.tick 1 = 1/2 := by
  rw [F.tick_succ, F.tick_zero, zero_add, Filtration.slope,
    show F.lower 0 = ⊤ from rfl, show F.lower 1 = wild from rfl, wild_card,
    Subgroup.card_top, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  norm_num

theorem half_jump : F.Jump (1/2) := by
  refine (F.jump_iff _).mpr ⟨1, half.symm, ?_⟩
  change ⊥ < wild
  exact bot_lt_iff_ne_bot.mpr ((Subgroup.one_lt_card_iff_ne_bot _).mp (by rw [wild_card]; decide))

theorem fractional_line :
    ∃ χ : C6 →* ℂˣ, Primary χ ∧ F.swan χ = 1/2 ∧ F.artin χ = 3/2 := by
  obtain ⟨χ,hp,hs,ha⟩ := F.detect_jump half_jump
  exact ⟨χ,hp,hs,by rw [ha]; norm_num⟩

theorem failure : ¬ F.HasseArf := by
  intro h
  obtain ⟨n, hn⟩ := h _ half_jump
  cases n with
  | zero => norm_num at hn
  | succ n => rw [Nat.cast_succ] at hn; linarith [Nat.cast_nonneg (α := ℚ) n]

/-- This abstract witness matches even a terminating subgroup filtration at
every integer. No claim is made that these are units of a local field. -/
def units (n : ℕ) : Subgroup C6 := if n = 0 then ⊤ else ⊥

theorem integer_transfer (n : ℕ) :
    (F.upper n : Set C6) = (MonoidHom.id C6) '' (units n : Set C6) := by
  have hh : F.upper n = units n := by
    cases n with
    | zero =>
      rw [Nat.cast_zero, ← F.tick_zero, F.upper_tick]
      rfl
    | succ n =>
      rw [F.upper_index]
      apply F.terminal
      change 1 < F.index _
      apply Nat.lt_of_not_ge
      intro h
      have := F.index_le.mp h
      rw [half, Nat.cast_succ] at this
      linarith [Nat.cast_nonneg (α := ℚ) n]
  simp [hh]

theorem no_full_transfer {U : Type*} [Group U] (u : ℕ → Set U) (θ : U →* C6) :
    ¬ ∀ r : ℚ, 0 ≤ r → (F.upper r : Set C6) = θ '' u ⌈r⌉₊ :=
  fun h => failure (F.hasseArf_of_reciprocity u θ h)

end Counterexample
end LanglandsGaloisGeo.HasseArfSatake
