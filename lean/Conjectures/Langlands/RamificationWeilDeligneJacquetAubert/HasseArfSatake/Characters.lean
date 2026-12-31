
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.Separation


noncomputable section
namespace LanglandsGaloisGeo.HasseArfSatake

namespace Filtration
open scoped Classical

variable {G : Type*} [Group G] (F : Filtration G)

/-- Tame codimension and the usual weighted sum of wild codimensions.
For a line the fixed subspace has dimension zero or one. -/
def tame (χ : G →* ℂˣ) : ℚ := if F.lower 0 ≤ χ.ker then 0 else 1

def swan (χ : G →* ℂˣ) : ℚ :=
  ∑ i ∈ Finset.range F.stop, if F.lower (i+1) ≤ χ.ker then 0 else F.slope (i+1)

def artin (χ : G →* ℂˣ) : ℚ := F.swan χ + F.tame χ

theorem unramified {χ : G →* ℂˣ} (h : F.lower 0 ≤ χ.ker) :
    F.swan χ = 0 ∧ F.artin χ = 0 := by
  have hz : F.swan χ = 0 := Finset.sum_eq_zero fun _ _ =>
    ite_eq_left ((F.anti (Nat.zero_le _)).trans h)
  exact ⟨hz, by simp [artin, tame, hz, h]⟩

theorem last_active {χ : G →* ℂˣ} (h : ¬ F.lower 0 ≤ χ.ker) :
    ∃ i, ¬ F.lower i ≤ χ.ker ∧ F.lower (i+1) ≤ χ.ker := by
  have ex : ∃ n, F.lower n ≤ χ.ker := ⟨_, F.ends.trans_le bot_le⟩
  have e := Nat.find_spec ex
  have ne : Nat.find ex ≠ 0 := fun eq => h (eq ▸ e)
  exact ⟨Nat.find ex - 1, Nat.find_min ex (by omega), by rwa [Nat.sub_add_cancel (by omega)]⟩

theorem swan_at {χ : G →* ℂˣ} {n : ℕ}
    (h : ¬ F.lower n ≤ χ.ker) (hn : F.lower (n+1) ≤ χ.ker) :
    F.swan χ = F.tick n := by
  have lt : n < F.stop := lt_of_not_ge fun he => h ((F.terminal he).trans_le bot_le)
  unfold swan tick
  symm
  refine Eq.trans ?_ (Finset.sum_subset (Finset.range_mono lt.le) ?_)
  · apply Finset.sum_congr rfl
    intro i hi
    exact (ite_eq_right fun he => h ((F.anti (Finset.mem_range.mp hi)).trans he)).symm
  · intro i _ hi
    exact ite_eq_left ((F.anti (Nat.succ_le_succ (le_of_not_gt (mt Finset.mem_range.mpr hi)))).trans hn)

theorem artin_at {χ : G →* ℂˣ} {n : ℕ}
    (h : ¬ F.lower n ≤ χ.ker) (hn : F.lower (n+1) ≤ χ.ker) :
    F.artin χ = F.tick n + 1 := by
  have h0 : ¬ F.lower 0 ≤ χ.ker := fun he => h ((F.anti (Nat.zero_le _)).trans he)
  rw [artin, F.swan_at h hn, tame, ite_eq_right h0]

variable [Finite G]

theorem last_jump {χ : G →* ℂˣ} {n : ℕ}
    (h : ¬ F.lower n ≤ χ.ker) (hn : F.lower (n+1) ≤ χ.ker) :
    F.Jump (F.tick n) :=
  (F.jump_iff _).mpr ⟨n, rfl, lt_of_le_not_ge (F.anti n.le_succ) fun he => h (he.trans hn)⟩

/-- The upper cut is visible in any quotient through which the line factors.
The endpoint is included. -/
theorem active_iff {χ : G →* ℂˣ} (h : ¬ F.lower 0 ≤ χ.ker) (v : ℚ) :
    ¬ F.upper v ≤ χ.ker ↔ v ≤ F.swan χ := by
  obtain ⟨n, ha, hb⟩ := F.last_active h
  rw [F.swan_at ha hb, F.upper_index, ← F.index_le]
  exact ⟨fun he => le_of_not_gt fun ht => he ((F.anti ht).trans hb),
    fun hi he => ha ((F.anti hi).trans he)⟩

theorem HasseArf.lines (h : F.HasseArf) (χ : G →* ℂˣ) :
    Natural (F.swan χ) ∧ Natural (F.artin χ) := by
  by_cases hu : F.lower 0 ≤ χ.ker
  · obtain ⟨a,b⟩ := F.unramified hu
    rw [a,b]
    exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  obtain ⟨i, hi, hj⟩ := F.last_active hu
  obtain ⟨m, hm⟩ := h _ (F.last_jump hi hj)
  rw [F.swan_at hi hj, F.artin_at hi hj, hm]
  exact ⟨⟨m, rfl⟩, ⟨m+1, by simp⟩⟩

section Abelian
variable {A : Type*} [CommGroup A] [Finite A] (D : Filtration A)

theorem detect_jump {v : ℚ} (hv : D.Jump v) :
    ∃ χ : A →* ℂˣ, Primary χ ∧ D.swan χ = v ∧ D.artin χ = v+1 := by
  obtain ⟨i, rfl, h⟩ := (D.jump_iff v).mp hv
  obtain ⟨χ, hp, ha, hb⟩ := separate h
  exact ⟨χ, hp, D.swan_at ha hb, D.artin_at ha hb⟩

theorem primary_swan_iff :
    D.HasseArf ↔ ∀ χ : A →* ℂˣ, Primary χ → Natural (D.swan χ) := by
  refine ⟨fun h χ _ => (h.lines D χ).1, fun h v hv => ?_⟩
  obtain ⟨χ, hp, rfl, _⟩ := D.detect_jump hv
  exact h χ hp

theorem primary_artin_iff :
    D.HasseArf ↔ ∀ χ : A →* ℂˣ, Primary χ → Natural (D.artin χ) := by
  refine ⟨fun h χ _ => (h.lines D χ).2, fun h v hv => ?_⟩
  obtain ⟨χ, hp, _, ha⟩ := D.detect_jump hv
  obtain ⟨m, hm⟩ := h χ hp
  rw [ha] at hm
  cases m with
  | zero => have := hv.1; simp only [Nat.cast_zero] at hm; linarith
  | succ n => exact ⟨n, by rw [Nat.cast_succ] at hm; linarith⟩

theorem serre_swan : D.HasseArf ↔ ∀ χ : A →* ℂˣ, Natural (D.swan χ) :=
  ⟨fun h χ => (h.lines D χ).1, fun h => D.primary_swan_iff.mpr fun χ _ => h χ⟩

theorem serre_artin : D.HasseArf ↔ ∀ χ : A →* ℂˣ, Natural (D.artin χ) :=
  ⟨fun h χ => (h.lines D χ).2, fun h => D.primary_artin_iff.mpr fun χ _ => h χ⟩

end Abelian
end Filtration
end LanglandsGaloisGeo.HasseArfSatake
