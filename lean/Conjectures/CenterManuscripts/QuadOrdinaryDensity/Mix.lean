import Conjectures.CenterManuscripts.QuadOrdinaryDensity.Char
import Conjectures.CenterManuscripts.QuadOrdinaryDensity.Limit

/- Apache-2.0. Mix the strata and isolate the numerical inequality. -/
namespace OrdinaryQ
open Filter Topology

def band (a b : ℕ) : Event := fun m => a ∣ m ∧ ¬ b ∣ m
def part (a : ℕ) : Event := fun m => V m ∧ a ∣ m

theorem band_state {B : ℕ} (hb : 0 < B) (i j : ℕ) (hij : i ≤ j) :
    State B {2} (band (2^i) (2^j)) (1/(2:ℝ)^i-1/(2:ℝ)^j) := by
  refine ⟨hb,(power_law i).diff (power_law j) (fun _ h => dvd_trans (pow_dvd_pow 2 hij) h),
    by simp [Nat.prime_two],?_⟩
  intro m _ q hq ho
  simp at hq
  omega

theorem divide_part (s : Sample) (a b B : ℕ) (hd : a ∣ b)
    (h : ∀ m, 0 < m → a ∣ m → ¬ b ∣ m → (V m ↔ Win m B)) :
    mass s (part a) = mass s (part b) + mass s (good B (band a b)) := by
  rw [split_mass s (part a) (fun x => b ∣ x)]
  congr 1
  · apply mass_same
    exact fun _ _ => ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,dvd_trans hd e.2⟩,e.2⟩⟩
  apply mass_same
  intro x hx
  exact ⟨fun e => ⟨⟨e.1.2,e.2⟩,(h x hx e.1.2 e.2).mp e.1.1⟩,
    fun e => ⟨⟨(h x hx e.1.1 e.1.2).mpr e.2,e.1.1⟩,e.1.2⟩⟩

theorem mixture (crit : Criterion) (s : Sample) :
    mass s V = 1/128 + mass s (good 32 (band 64 128)) +
      mass s (good 16 (band 32 64)) + mass s (good 4 (band 16 32)) +
      mass s (good 1 (band 2 16)) := by
  have h2 : mass s V = mass s (part 2) := mass_same s
    (fun _ hm => ⟨fun hv => ⟨hv,odd_fail crit hm hv⟩,fun e => e.1⟩)
  have h128 : mass s (part 128) = 1/128 := by
    rw [mass_same s (F:=fun x => 128 ∣ x)
      (fun _ hm => ⟨fun e => e.2,fun e => ⟨high crit hm e,e⟩⟩),mult_mass s 128 (by decide)]
    norm_num
  have h16 (m : ℕ) (hm : 0 < m) (h : 2 ∣ m) (h' : ¬ 16 ∣ m) : V m ↔ Win m 1 := by
    rw [classify crit hm]
    grind
  rw [h2, divide_part s 2 16 1 (by decide) h16,
    divide_part s 16 32 4 (by decide) (fun _ hm => Layer.a4.iff_win crit hm),
    divide_part s 32 64 16 (by decide) (fun _ hm => Layer.a5.iff_win crit hm),
    divide_part s 64 128 32 (by decide) (fun _ hm => Layer.a6.iff_win crit hm), h128]

theorem unique_mass (crit : Criterion) (s t : Sample) : mass s V = mass t V := by
  have eq (B : ℕ) (hb : 0 < B) (i j : ℕ) (h : i ≤ j) :
      mass s (good B (band (2^i) (2^j))) = mass t (good B (band (2^i) (2^j))) :=
    le_antisymm (same_good s t (band_state hb i j h)) (same_good t s (band_state hb i j h))
  rw [mixture crit,mixture crit]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) rfl (eq 32 (by decide) 6 7 (by decide))) (eq 16 (by decide) 5 6 (by decide)))
    (eq 4 (by decide) 4 5 (by decide))) (eq 1 (by decide) 1 4 (by decide))

theorem density_exists (crit : Criterion) : ∃ d : ℝ, Tendsto (freq V) atTop (𝓝 d) :=
  mass_converges (unique_mass crit)

end OrdinaryQ
