import Conjectures.EdgePublic.FerroTrueOrbitDensity.Joint

noncomputable section
namespace FTOD
open Filter MeasureTheory Finset
open scoped Classical Topology

structure Scale where
  r : ℕ → ℕ
  l : ℕ → ℕ
  le : ∀ j, r j ≤ l j
  grows : Tendsto r atTop atTop

namespace Scale
variable (s : Scale)

def block (j : ℕ) := boxSites (s.r j) (s.l j)
def size (j : ℕ) : ℝ := (s.block j).card
def expect (β : ℝ) (j : ℕ) (f : Sample (s.l j) → ℝ) :=
  ∑ w, law (s.l j) β w * f w

def Short (β : ℝ) (k : ℕ) : Prop :=
  Tendsto (fun j => s.expect β j (fun w => shortSpin (s.block j) k w ^ 2)) atTop (𝓝 0)

def Tail (β m : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun j => s.expect β j
    (fun w => if m+δ < |meanSpin (s.block j) w| then 1 else 0)) atTop (𝓝 0)

def EvenLimit (β m : ℝ) (q : ℕ) : Prop :=
  Tendsto (fun j => s.expect β j (fun w => meanSpin (s.block j) w ^ (2*q+2)))
    atTop (𝓝 (m^(2*q+2)/(2*(q:ℝ)+3)))

def MixedLimit (β m p : ℝ) (k q : ℕ) : Prop :=
  Tendsto (fun j => s.expect β j (fun w =>
    liveShare (s.block j) k w * meanSpin (s.block j) w ^ (2*q)))
    atTop (𝓝 (p * m^(2*q)/(2*(q:ℝ)+1)))

def SquareFloor (β m : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
    m^2 - δ ≤ 3 * s.expect β j (fun w => meanSpin (s.block j) w ^ 2)

theorem box_card (j : ℕ) : (s.block j).card = V (s.r j) := boxSites_card (s.le j)

theorem vol (j : ℕ) : s.size j = (V (s.r j) : ℝ) := by rw [size, box_card]

theorem pos (j : ℕ) : 0 < s.size j := by rw [vol]; exact volume_pos _

theorem grows_l : Tendsto s.l atTop atTop :=
  tendsto_atTop_mono s.le s.grows

theorem limits {β m p : ℝ} {k q : ℕ}
    (hs : s.Short β k) (ht : s.Tail β m)
    (he : s.EvenLimit β m q) (hp : s.MixedLimit β m p k q) :
    BlockLimits β m p k q :=
  ⟨s.l, s.block, hs, ht, he, hp⟩

end Scale
end FTOD
