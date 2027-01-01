import Mathlib
import Conjectures.EdgePublic.FerroStripMaximumTail

noncomputable section

namespace FTOD

open Filter MeasureTheory
open scoped Classical

abbrev Z := Fin 3 → ℤ
abbrev X (l : ℕ) := Fin 3 → ZMod (l+3)
abbrev V (l : ℕ) := (l+3)^3
abbrev tau (l : ℕ) := FSM.tau (l+3)
abbrev md (l : ℕ) := FSM.md (l+3)

def weight {A : Type} [Fintype A] (h : ℝ) (σ : Equiv.Perm A) : ℝ :=
  ∏ x, (2 * Real.cosh (h * (Function.minimalPeriod σ x : ℝ) / 2)) ^
    ((1 : ℝ) / Function.minimalPeriod σ x)

def total (l : ℕ) (β : ℝ) := FSM.totf (tau l) (β / 2)

def part (l : ℕ) (β h : ℝ) : ℝ := total l β (weight h)

def av (l : ℕ) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) : ℝ :=
  total l β (fun σ => weight 0 σ * f σ) / part l β 0

def mass (l : ℕ) (β : ℝ) (σ : Equiv.Perm (X l)) : ℝ :=
  weight 0 σ * FSM.ww (tau l) (β / 2) σ / part l β 0

def press (β h : ℝ) (l : ℕ) : ℝ :=
  Real.log (part l β h) / (V l : ℝ) - 3 * β / 2

def Mag (β m : ℝ) : Prop := ∃ P : ℝ → ℝ,
  (∀ h, Tendsto (press β h) atTop (nhds (P h))) ∧
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧
    ∀ h : ℝ, 0 < h → h < d → |(P h - P 0) / h - m| < ε

def Alive {A : Type} (σ : Equiv.Perm A) (x : A) (k : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ k → (σ ^ j) x ≠ x

def Esc {A : Type} (σ : Equiv.Perm A) (x : A) : Prop :=
  ∀ j : ℕ, 0 < j → (σ ^ j) x ≠ x

def Cub (r : ℕ) (x : Fin 3 → Fin (r+1)) : Z := fun i => (x i).val

def avg (f : Z → ℝ) (r : ℕ) (z : Z) : ℝ :=
  (∑ x : Fin 3 → Fin (r+1), f (z + Cub r x)) / ((r : ℝ) + 1)^3

def Cyl {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (π : Ω → Equiv.Perm Z) (β : ℝ) : Prop :=
  ∀ (B : Finset Z) (f : Z → Z), Tendsto (fun l => av l β
    (fun σ => if ∀ x ∈ B, σ (md l x) = md l (f x) then 1 else 0))
    atTop (nhds (μ {ω | ∀ x ∈ B, π ω x = f x}).toReal)

end FTOD

end

noncomputable section

namespace FTOD

open Finset Function
open scoped Classical

theorem per_pos {A : Type} [Fintype A] (σ : Equiv.Perm A) (x : A) :
    0 < minimalPeriod σ x :=
  minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x)

theorem weight_pos {A : Type} [Fintype A] (h : ℝ) (σ : Equiv.Perm A) :
    0 < weight h σ :=
  prod_pos fun _ _ => Real.rpow_pos_of_pos (mul_pos (by norm_num) (Real.cosh_pos _)) _

theorem weight_zero (l : ℕ) (σ : Equiv.Perm (X l)) :
    weight 0 σ = FSM.f0 (l+3) σ := by
  simpa [weight, FSM.f0] using FSM.colorCount (C := Bool) σ

theorem part_zero (l : ℕ) {β : ℝ} (hb : 0 < β) : 0 < part l β 0 := by
  have he : (weight 0 : Equiv.Perm (X l) → ℝ) = FSM.f0 (l+3) := funext (weight_zero l)
  unfold part total
  rw [he]
  exact FSM.W_pos (l+3) _ (by positivity)

theorem mass_nonneg (l : ℕ) {β : ℝ} (hb : 0 < β) (σ : Equiv.Perm (X l)) :
    0 ≤ mass l β σ :=
  div_nonneg (mul_nonneg (weight_pos 0 σ).le (FSM.ww_nonneg _ (by positivity) _))
    (part_zero l hb).le

theorem av_eq (l : ℕ) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) :
    av l β f = ∑ σ, mass l β σ * f σ := by
  unfold av total mass
  rw [FSM.tot_eq, Finset.sum_div]
  refine sum_congr rfl fun σ _ => ?_
  ring

theorem av_one (l : ℕ) {β : ℝ} (hb : 0 < β) : av l β (fun _ => 1) = 1 := by
  simp only [av, mul_one]
  exact div_self (part_zero l hb).ne'

theorem mass_sum (l : ℕ) {β : ℝ} (hb : 0 < β) : ∑ σ, mass l β σ = 1 := by
  simpa only [av_eq, mul_one] using av_one l hb

end FTOD

end

noncomputable section
namespace FTOD

open Finset Function
open scoped Classical

variable {l : ℕ} {β : ℝ}

theorem av_mono (hb : 0 < β) {f g : Equiv.Perm (X l) → ℝ}
    (h : ∀ σ, f σ ≤ g σ) : av l β f ≤ av l β g := by
  rw [av_eq, av_eq]
  exact sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (h σ) (mass_nonneg l hb σ)

theorem av_const (l : ℕ) (hb : 0 < β) (x : ℝ) : av l β (fun _ => x) = x := by
  rw [av_eq, ← sum_mul, mass_sum l hb, one_mul]

theorem av_sum {ι : Type} (l : ℕ) (β : ℝ) (s : Finset ι)
    (f : ι → Equiv.Perm (X l) → ℝ) :
    av l β (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, av l β (f i) := by
  simp only [av_eq, mul_sum]
  rw [sum_comm]

theorem av_mul (l : ℕ) (β r : ℝ) (f : Equiv.Perm (X l) → ℝ) :
    av l β (fun σ => r * f σ) = r * av l β f := by
  rw [av_eq, av_eq, mul_sum]
  exact sum_congr rfl fun σ _ => mul_left_comm _ _ _

theorem av_sub (l : ℕ) (β : ℝ) (f g : Equiv.Perm (X l) → ℝ) :
    av l β (fun σ => f σ - g σ) = av l β f - av l β g := by
  simp only [av_eq, mul_sub, sum_sub_distrib]

theorem av_shift (l : ℕ) (β : ℝ) (x : X l) (f : Equiv.Perm (X l) → ℝ) :
    av l β f = av l β (fun σ => f (Equiv.addRight x * σ * (Equiv.addRight x)⁻¹)) := by
  let ρ : Equiv.Perm (X l) := Equiv.addRight x
  let s : (X l × Fin 3) ≃ (X l × Fin 3) := ρ.prodCongr (Equiv.refl _)
  have hs : ∀ e, tau l (s e) = ρ * tau l e * ρ⁻¹ := by
    intro e
    have ht : FSM.tip (s e) = ρ (FSM.tip e) := by
      funext i
      simp only [FSM.tip, s, ρ, Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight,
        Equiv.refl_apply, Pi.add_apply]
      ring
    unfold tau FSM.tau
    rw [ht, show (s e).1 = ρ e.1 from rfl, Equiv.swap_apply_apply]
  have hw : (weight 0 : Equiv.Perm (X l) → ℝ) = FSM.f0 (l+3) := funext (weight_zero l)
  unfold av total
  rw [hw]
  apply congrArg (fun a : ℝ => a / part l β 0)
  have e := FSM.tot_conj (tau l) ρ s hs (β / 2) (fun σ => FSM.f0 (l+3) σ * f σ)
  simp only [FSM.f0_conj] at e
  exact e

theorem alive_shift {A : Type} (σ ρ : Equiv.Perm A) (x : A) (k : ℕ) :
    Alive (ρ * σ * ρ⁻¹) (ρ x) k ↔ Alive σ x k := by
  unfold Alive
  have hi : ρ⁻¹ (ρ x) = x := ρ.symm_apply_apply x
  simp only [conj_pow, Equiv.Perm.mul_apply, hi, ne_eq, ρ.injective.eq_iff]

def longProb (l : ℕ) (β : ℝ) (k : ℕ) : ℝ :=
  av l β fun σ => if Alive σ 0 k then 1 else 0

theorem av_alive (l : ℕ) (β : ℝ) (x : X l) (k : ℕ) :
    av l β (fun σ => if Alive σ x k then 1 else 0) = longProb l β k := by
  rw [av_shift l β x]
  unfold longProb
  refine congrArg (av l β) (funext fun σ => ?_)
  have hh := alive_shift σ (Equiv.addRight x) 0 k
  rw [show Equiv.addRight x (0 : X l) = x by simp] at hh
  simp only [hh]

theorem volume_card (l : ℕ) : Fintype.card (X l) = V l := by
  simp [X, V, ZMod.card]

end FTOD

end
