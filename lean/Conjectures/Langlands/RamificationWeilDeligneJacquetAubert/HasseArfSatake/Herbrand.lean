
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring



noncomputable section
namespace LanglandsGaloisGeo.HasseArfSatake

/-- Lower groups at integer indices. No total ramification assumption. -/
structure Filtration (G : Type*) [Group G] where
  lower : ℕ → Subgroup G
  anti : Antitone lower
  stop : ℕ
  ends : lower stop = ⊥

def Natural (v : ℚ) : Prop := ∃ n : ℕ, v = n

namespace Filtration

variable {G : Type*} [Group G] [Finite G] (F : Filtration G)

omit [Finite G] in
theorem terminal {n : ℕ} (hn : F.stop ≤ n) : F.lower n = ⊥ :=
  le_bot_iff.mp ((F.anti hn).trans_eq F.ends)

def slope (i : ℕ) : ℚ := Nat.card (F.lower i) / (Nat.card (F.lower 0) : ℚ)

theorem slope_pos (i : ℕ) : 0 < F.slope i :=
  div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)

/-- Upper time at a lower integer. -/
def tick (n : ℕ) : ℚ := ∑ i ∈ Finset.range n, F.slope (i + 1)

omit [Finite G] in
@[simp] theorem tick_zero : F.tick 0 = 0 := by simp [tick]

omit [Finite G] in
theorem tick_succ (i : ℕ) : F.tick (i + 1) = F.tick i + F.slope (i + 1) :=
  Finset.sum_range_succ _ _

theorem increasing : StrictMono F.tick :=
  strictMono_nat_of_lt_succ fun i => (F.tick_succ i).symm ▸
    lt_add_of_pos_right _ (F.slope_pos (i + 1))

theorem tick_nonneg (i : ℕ) : 0 ≤ F.tick i :=
  F.tick_zero ▸ F.increasing.monotone (Nat.zero_le i)

theorem cofinal (v : ℚ) : ∃ n, v ≤ F.tick n := by
  let e : ℚ := Nat.card (F.lower 0)
  have he : 0 < e := Nat.cast_pos.mpr Nat.card_pos
  let n := ⌈v * e⌉₊
  refine ⟨n, le_trans ((le_div_iff₀ he).mpr (Nat.le_ceil (v * e))) ?_⟩
  calc
    (n : ℚ) / e = ∑ _i ∈ Finset.range n, 1 / e := by simp [div_eq_mul_inv]
    _ ≤ F.tick n := Finset.sum_le_sum fun i _ =>
      div_le_div_of_nonneg_right (by exact_mod_cast
        (show 1 ≤ Nat.card (F.lower (i+1)) from Nat.card_pos)) he.le

def index (v : ℚ) := Nat.find (F.cofinal v)

theorem le_tick (v : ℚ) : v ≤ F.tick (F.index v) := Nat.find_spec (F.cofinal v)

theorem index_le {v : ℚ} {i : ℕ} : F.index v ≤ i ↔ v ≤ F.tick i :=
  ⟨fun h => (F.le_tick v).trans (F.increasing.monotone h), Nat.find_min' (F.cofinal v)⟩

theorem index_mono : Monotone F.index :=
  fun _ _ h => F.index_le.mpr (h.trans (F.le_tick _))

@[simp] theorem index_tick (i : ℕ) : F.index (F.tick i) = i :=
  le_antisymm (F.index_le.mpr le_rfl) (F.increasing.le_iff_le.mp (F.le_tick _))

/-- Linear interpolation on (i-1,i], extended to negative inputs by slope one. -/
def phi (x : ℚ) : ℚ := F.tick ⌈x⌉₊ - (⌈x⌉₊ - x) * F.slope ⌈x⌉₊

def psi (v : ℚ) : ℚ :=
  (F.index v : ℚ) - (F.tick (F.index v) - v) / F.slope (F.index v)

theorem ceil_psi (v : ℚ) : ⌈F.psi v⌉₊ = F.index v := by
  have b : F.psi v ≤ (F.index v : ℚ) :=
    sub_le_self _ (div_nonneg (sub_nonneg.mpr (F.le_tick v)) (F.slope_pos _).le)
  apply le_antisymm (Nat.ceil_le.mpr b)
  generalize hi : F.index v = i
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    apply Nat.lt_ceil.mpr
    have low : F.tick i < v := lt_of_not_ge fun h => by
      have := F.index_le.mpr h
      omega
    have bound : (F.tick (i+1) - v) / F.slope (i+1) < 1 := by
      rw [div_lt_iff₀ (F.slope_pos _), F.tick_succ]
      linarith
    unfold psi
    rw [hi, Nat.cast_succ]
    linarith

@[simp] theorem phi_psi (v : ℚ) : F.phi (F.psi v) = v := by
  rw [phi, F.ceil_psi, psi, sub_sub_cancel, div_mul_cancel₀ _ (F.slope_pos _).ne',
    sub_sub_cancel]

theorem index_phi (x : ℚ) : F.index (F.phi x) = ⌈x⌉₊ := by
  apply le_antisymm (F.index_le.mpr
    (sub_le_self _ (mul_nonneg (sub_nonneg.mpr (Nat.le_ceil x)) (F.slope_pos _).le)))
  suffices ∀ i : ℕ, ⌈x⌉₊ = i → i ≤ F.index (F.phi x) from this _ rfl
  intro i hi
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    have h : (i : ℚ) < x := Nat.lt_ceil.mp (by omega)
    have hlt : F.tick i < F.phi x := by
      rw [phi, hi, F.tick_succ, Nat.cast_succ]
      linarith [mul_lt_mul_of_pos_right (show (i : ℚ) + 1 - x < 1 by linarith)
        (F.slope_pos (i+1))]
    exact Nat.lt_of_not_ge fun h' => hlt.not_ge (F.index_le.mp h')

@[simp] theorem psi_phi (x : ℚ) : F.psi (F.phi x) = x := by
  rw [psi, F.index_phi, phi, sub_sub_cancel, mul_div_cancel_right₀ _ (F.slope_pos _).ne',
    sub_sub_cancel]

def upper (v : ℚ) := F.lower ⌈F.psi v⌉₊

theorem upper_index (v : ℚ) : F.upper v = F.lower (F.index v) := by
  rw [upper, F.ceil_psi]

@[simp] theorem upper_tick (i : ℕ) : F.upper (F.tick i) = F.lower i := by
  rw [F.upper_index, F.index_tick]

theorem upper_anti : Antitone F.upper := by
  intro v w h
  rw [F.upper_index, F.upper_index]
  exact F.anti (F.index_mono h)

/-- For a decreasing filtration this is equivalent to change arbitrarily close on
the right. In particular, crossing a later jump is insufficient. -/
def Jump (v : ℚ) : Prop := 0 ≤ v ∧ ∀ w > v, F.upper w ≠ F.upper v

theorem jump_iff (v : ℚ) :
    F.Jump v ↔ ∃ i, v = F.tick i ∧ F.lower (i+1) < F.lower i := by
  constructor
  · intro h
    let i := F.index v
    have eq : v = F.tick i := (F.le_tick v).eq_or_lt.resolve_right fun hh =>
      h.2 _ hh ((F.upper_tick i).trans (F.upper_index v).symm)
    refine ⟨i, eq, lt_of_le_of_ne (F.anti i.le_succ) ?_⟩
    have ht := F.increasing i.lt_succ_self
    apply fun e => h.2 (F.tick (i+1)) (eq.symm ▸ ht) ?_
    rw [F.upper_tick, F.upper_index v]
    exact e
  · rintro ⟨i, rfl, hi⟩
    refine ⟨F.tick_nonneg i, fun w hw => ?_⟩
    rw [F.upper_tick, F.upper_index]
    exact (lt_of_le_of_lt (F.anti (Nat.lt_of_not_ge fun h =>
      hw.not_ge (F.index_le.mp h))) hi).ne

def HasseArf : Prop := ∀ v, F.Jump v → Natural v

end Filtration
end LanglandsGaloisGeo.HasseArfSatake
