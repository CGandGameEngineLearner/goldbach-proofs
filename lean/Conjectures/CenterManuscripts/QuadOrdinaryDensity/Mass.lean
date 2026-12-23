import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Topology.Ultrafilter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Apache-2.0. Finite additivity along arbitrary ultrafilters at infinity. -/
namespace OrdinaryQ
open Filter Topology Finset
noncomputable section
open scoped Classical

abbrev Event := ℕ → Prop

def freq (E : Event) (x : ℕ) := (((Icc 1 x).filter E).card : ℝ) / x

structure Sample where
  u : Ultrafilter ℕ
  top : (u : Filter ℕ) ≤ atTop

def mass (s : Sample) (E : Event) := limUnder (s.u : Filter ℕ) (freq E)

theorem freq_bound (E : Event) (x : ℕ) : freq E x ∈ Set.Icc (0:ℝ) 1 := by
  have h : ((Icc 1 x).filter E).card ≤ x := by
    simpa using card_filter_le (Icc 1 x) E
  unfold freq
  constructor
  · positivity
  by_cases hx : x = 0
  · simp [hx]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < x)).2 (by rw [one_mul]; exact_mod_cast h)

theorem mass_lim (s : Sample) (E : Event) :
    Tendsto (freq E) (s.u : Filter ℕ) (𝓝 (mass s E)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds (s.u.map (freq E))
    (le_principal_iff.mpr (show ∀ᶠ x in (s.u.map (freq E) : Filter ℝ), x ∈ Set.Icc (0:ℝ) 1
      from eventually_map.mpr (Eventually.of_forall (freq_bound E))))
  exact ⟨x,hx⟩

theorem mass_nonneg (s : Sample) (E : Event) : 0 ≤ mass s E :=
  ge_of_tendsto (mass_lim s E) (Eventually.of_forall fun x => (freq_bound E x).1)

theorem mass_mono (s : Sample) {E F : Event} (h : ∀ x : ℕ, 0 < x → E x → F x) :
    mass s E ≤ mass s F := by
  apply le_of_tendsto_of_tendsto (mass_lim s E) (mass_lim s F)
  filter_upwards with x
  apply div_le_div_of_nonneg_right _ (by positivity : (0:ℝ) ≤ x)
  exact Nat.cast_le.mpr (card_le_card (fun y hy => by
    obtain ⟨h1,h2⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨h1,h y (mem_Icc.mp h1).1 h2⟩))

theorem mass_same (s : Sample) {E F : Event} (h : ∀ x : ℕ, 0 < x → (E x ↔ F x)) :
    mass s E = mass s F :=
  le_antisymm (mass_mono s fun x hx => (h x hx).mp) (mass_mono s fun x hx => (h x hx).mpr)

theorem split_mass (s : Sample) (E H : Event) :
    mass s E = mass s (fun x => E x ∧ H x) + mass s (fun x => E x ∧ ¬ H x) := by
  apply tendsto_nhds_unique (mass_lim s E)
  refine ((mass_lim s _).add (mass_lim s _)).congr' ?_
  filter_upwards with x
  simp only [freq, ← add_div, ← Nat.cast_add]
  have h := card_filter_add_card_filter_not (s:=(Icc 1 x).filter E) H
  simp only [filter_filter] at h
  convert congrArg (fun n : ℕ => (n:ℝ) / x) h using 1; congr

theorem mult_mass (s : Sample) (a : ℕ) (ha : 0 < a) :
    mass s (fun x => a ∣ x) = 1/(a:ℝ) := by
  have h1 := (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_mod_div_atTop_nhds_zero_nat ha)
  have h2 := (h1.div_const (a:ℝ)).mono_left s.top
  rw [sub_zero] at h2
  apply tendsto_nhds_unique (mass_lim s _)
  refine h2.congr' (Eventually.filter_mono s.top ?_)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with x hx
  have hI : Icc 1 x = Ioc 0 x := by ext; simp; omega
  unfold freq
  rw [hI]
  refine Eq.trans (b := ((x/a:ℕ):ℝ)/(x:ℝ)) ?_ ?_
  swap
  · convert congrArg (fun n : ℕ => (n:ℝ) / x) (Nat.Ioc_filter_dvd_card_eq_div x a).symm using 1; congr
  have he := congrArg (fun n : ℕ => (n:ℝ)) (Nat.mod_add_div x a)
  push_cast at he
  field_simp
  linarith

theorem mass_converges {E : Event} (h : ∀ s t : Sample, mass s E = mass t E) :
    ∃ d : ℝ, Tendsto (freq E) atTop (𝓝 d) := by
  let s : Sample := ⟨Ultrafilter.of (atTop : Filter ℕ), Ultrafilter.of_le _⟩
  refine ⟨mass s E, (tendsto_iff_ultrafilter _ _ _).mpr ?_⟩
  intro u hu
  rw [h s ⟨u,hu⟩]
  exact mass_lim ⟨u,hu⟩ E

end
end OrdinaryQ
