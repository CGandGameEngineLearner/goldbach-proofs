
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.Characters
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.ValClassification


noncomputable section
namespace LanglandsGaloisGeo.HasseArfSatake

namespace Filtration

variable {G : Type*} [Group G]

def oneStep (J : Subgroup G) (b : ℕ) : Filtration G where
  lower i := if i ≤ b then J else ⊥
  anti := by
    intro i j h
    dsimp only
    split_ifs <;> first | exact le_rfl | exact bot_le | omega
  stop := b+1
  ends := by simp

variable [Finite G]

theorem tick_flat (F : Filtration G) {i : ℕ} (h : F.lower i = F.lower 0) :
    F.tick i = i := by
  have h' (j : ℕ) (hj : j ∈ Finset.range i) : F.slope (j+1) = 1 := by
    have he := le_antisymm (F.anti (Nat.zero_le (j+1)))
      (h.symm.le.trans (F.anti (show j+1 ≤ i from Finset.mem_range.mp hj)))
    rw [slope, he, div_self (Nat.cast_pos.mpr Nat.card_pos).ne']
  rw [tick, Finset.sum_congr rfl h']
  simp

theorem oneStep_jump (J : Subgroup G) (b : ℕ) (v : ℚ) :
    (oneStep J b).Jump v ↔ J ≠ ⊥ ∧ v = b := by
  have ht : (oneStep J b).tick b = b :=
    tick_flat _ (by simp [oneStep])
  rw [jump_iff]
  constructor
  · rintro ⟨i, rfl, hi⟩
    have he : i = b := by
      rcases lt_trichotomy i b with h|h|h
      · simp [oneStep, h.le, show i+1 ≤ b from h] at hi
      · exact h
      · simp [oneStep, h.not_ge, show ¬i+1 ≤ b by omega] at hi
    subst i
    exact ⟨fun h => by simp [oneStep,h] at hi, ht⟩
  · rintro ⟨h, rfl⟩
    exact ⟨b, ht.symm, by simpa [oneStep] using (bot_lt_iff_ne_bot.mpr h)⟩

theorem prime_order (F : Filtration G) (hp : (Nat.card G).Prime) :
    F.HasseArf := by
  have : Fact (Nat.card G).Prime := ⟨hp⟩
  intro v hv
  obtain ⟨i,rfl,h⟩ := (F.jump_iff v).mp hv
  have he := (F.lower i).eq_bot_or_eq_top_of_prime_card.resolve_left
    (ne_bot_of_gt h)
  exact ⟨i, F.tick_flat (he.trans (top_unique (he.symm.le.trans
    (F.anti (Nat.zero_le i)))).symm)⟩

end Filtration

namespace Valuation
open IntermediateField Filtration

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {v : AddValuation L (WithTop ℤ)} {e n m p : ℕ} {t ζ : K} {y : L}

def Realizes (K : Type*) [Field K] [Algebra K L] (v : AddValuation L (WithTop ℤ))
    (F : Filtration (L ≃ₐ[K] L)) : Prop :=
  ∀ s i, s ∈ F.lower i ↔ LowerAt v s i

variable [FiniteDimensional K L]

theorem break_of_lower (b : ℕ) (hc : 1 < Nat.card (L ≃ₐ[K] L))
    (hl : ∀ s : L ≃ₐ[K] L, ∀ i, LowerAt v s i ↔ s = 1 ∨ i ≤ b) :
    ∃ F, Realizes K v F ∧ ∀ r : ℚ, F.Jump r ↔ r = b := by
  refine ⟨oneStep ⊤ b, fun s i => ?_, fun r => ?_⟩
  · rw [hl]
    by_cases hi : i ≤ b <;> simp [oneStep,hi]
  · have h : (⊤ : Subgroup (L ≃ₐ[K] L)) ≠ ⊥ :=
      (Subgroup.one_lt_card_iff_ne_bot _).mp (by rwa [Subgroup.card_top])
    simp [oneStep_jump,h]

variable [Fact p.Prime] [CharP K p]

theorem artinSchreier_upper (hv : Scaled K v e) (he : 0 < e)
    (hπ : ∃ π : L, v π = 1) (ht : v (algebraMap K L t) = ↑(e : ℤ))
    (hgen : K⟮y⟯ = ⊤) (hm : 0 < m) (hc : m.Coprime p)
    (h : y ^ p - y = (algebraMap K L t ^ m)⁻¹) :
    ∃ F, Realizes K v F ∧ ∀ r : ℚ, F.Jump r ↔ r = m := by
  obtain ⟨_, hcard, _, hl⟩ := artinSchreier_lower hv he hπ ht hgen hm hc h
  exact break_of_lower m (by rw [hcard]; exact (Fact.out (p := p.Prime)).one_lt) hl

theorem kummer_upper (hv : Scaled K v e) (he : 0 < e)
    (hπ : ∃ π : L, v π = 1) (ht : v (algebraMap K L t) = ↑(e : ℤ))
    (hgen : K⟮y⟯ = ⊤) (hn : 1 < n) (hc : n.Coprime p)
    (hζ : IsPrimitiveRoot ζ n) (h : y ^ n = algebraMap K L t) :
    ∃ F, Realizes K v F ∧ ∀ r : ℚ, F.Jump r ↔ r = 0 := by
  obtain ⟨_, hcard, _, hl⟩ := kummer_lower hv he hπ ht hgen (by omega) hc hζ h
  simpa using break_of_lower 0 (by rwa [hcard]) hl

theorem kummer_hasseArf (hπ : ∃ π : L, v π = 1) (hgen : K⟮y⟯ = ⊤)
    (hn : 0 < n) (hc : n.Coprime p) {a : K} (hy : y ^ n = algebraMap K L a)
    {F : Filtration (L ≃ₐ[K] L)} (real : Realizes K v F) :
    ∀ r : ℚ, F.Jump r ↔ F.lower 0 ≠ ⊥ ∧ r = 0 := by
  have ht (i : ℕ) (hi : 0 < i) : F.lower i = ⊥ := by
    ext s
    rw [real, kummer_tame hπ hgen hn hc hy s i hi, Subgroup.mem_bot]
  intro r
  rw [F.jump_iff]
  constructor
  · rintro ⟨i, rfl, hd⟩
    cases i with
    | zero => exact ⟨ne_bot_of_gt hd, F.tick_zero⟩
    | succ i => rw [ht (i+1) (by omega)] at hd; exact (not_lt_bot hd).elim
  · rintro ⟨h, rfl⟩
    exact ⟨0, F.tick_zero.symm, (ht 1 (by decide)).trans_lt (bot_lt_iff_ne_bot.mpr h)⟩

open HahnSeries
variable {k : Type*} [Field k] [Finite k] [CharP k p] [Algebra k⟦ℤ⟧ L]
  [FiniteDimensional k⟦ℤ⟧ L]

theorem artinSchreier_all (hv : ExtendsOrder k v e)
    (he : 0 < e) (hπ : ∃ π : L, v π = 1) (hgen : k⟦ℤ⟧⟮y⟯ = ⊤)
    {f : k⟦ℤ⟧} (h : y ^ p - y = algebraMap k⟦ℤ⟧ L f) :
    ∃ F, Realizes k⟦ℤ⟧ v F ∧ ∀ r : ℚ, F.Jump r ↔
      0 < reducedPole p f ∧ r = reducedPole p f := by
  obtain ⟨_, hc, hl⟩ := artinSchreier_laurent hv he hπ hgen h
  by_cases hr : 0 < reducedPole p f
  · simp only [hr, true_and] at hl ⊢
    exact break_of_lower _ (by rw [(hc hr).1]; exact (Fact.out (p := p.Prime)).one_lt) hl
  · refine ⟨oneStep ⊥ 0, fun s i => ?_, fun r => ?_⟩
    · simp [hl, hr, oneStep]
    · simp [oneStep_jump, hr]

end Valuation
end LanglandsGaloisGeo.HasseArfSatake
