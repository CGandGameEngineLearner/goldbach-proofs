import Conjectures.Bsd.ClosureHwCelltestsRadial.Part1
import Conjectures.Bsd.ClosureHwCellscoreRestrict

noncomputable section
open Conjectures.Bsd.SeedTests.Window MeasureTheory Filter Finset Real
namespace SupportNoLoss

private lemma payoff_nonneg (P : Palette) (X h u v : ℝ) (a : Two)
    (hX : 1 ≤ X) (hcap : P.cap ≤ 4*X^4) (hh : |h| ≤ 1) :
    0 ≤ P.payoff X h a u v := by
  have bound (s : Style) : |P.C s| ≤ 8*X^4 := by
    rw [abs_of_pos (P.C_pos s)]
    linarith [P.C_le s]
  have bbank (s : Style) : bank X ≤ P.b X s := by
    unfold Palette.b
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (P.z_lower s.1) (bank_nonneg X)
  have hb : (bank X)^2 ≤ P.b X a.1*P.b X a.2 := by
    rw [sq]; exact mul_le_mul (bbank _) (bbank _) (bank_nonneg _) ((bank_nonneg _).trans (bbank _))
  have cc := mul_le_mul (bound a.1) (bound a.2) (abs_nonneg _) (by positivity)
  have main : |h * (clip (P.C a.1) u * clip (P.C a.2) v)| ≤ 1 * (8*X^4*(8*X^4)) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul hh (mul_le_mul ((clip_le_left _ _).trans (bound _))
      ((clip_le_left _ _).trans (bound _)) (abs_nonneg _) (by positivity)) (by positivity) zero_le_one
  have hj := jitter_pos X
  have err : |jitWeight X * (clip (P.C a.1 / jitter X) u * clip (P.C a.2 / jitter X) v)| ≤
      (8*X^4*(8*X^4))/3 := by
    rw [abs_mul, abs_of_nonneg (jitWeight_nonneg X), abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (clip_le_left _ _) (clip_le_left _ _) (abs_nonneg _) (abs_nonneg _))
      (jitWeight_nonneg X))
    rw [abs_div, abs_div, abs_of_pos hj, jitWeight]
    calc
      _ = |P.C a.1| * |P.C a.2| / 3 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right cc (by norm_num)
  unfold Palette.payoff
  refine mul_nonneg (P.ff_pos _).le ?_
  unfold bank at hb
  nlinarith only [hb, (abs_le.mp main).1, (abs_le.mp err).1, show 0 ≤ X^8 by positivity]

private lemma layout_mono {S T : Set Nat.Primes} {θ : Nat.Primes → ℝ} {χ : Color}
    {spin : Bool} {P : Palette} {X U D c ζ g : ℝ}
    (hTS : T ⊆ S) (hX : 1 ≤ X) (hcap : P.cap ≤ 4*X^4) (hζ : |ζ| ≤ 1)
    (h : LayoutBound S θ χ spin P X U D c ζ g) :
    LayoutBound T θ χ spin P X U D c ζ g := by
  classical
  obtain ⟨R,hR⟩ := h
  let R' : Tracks T θ := ⟨fun p hp => R.rail p (hTS hp)⟩
  have cell (x y i t : ℝ) (a : Two) (hi : |i| ≤ 1) :
      P.cellScore X R' χ x y i t a ≤ P.cellScore X R χ x y i t a := by
    have eq := Conjectures.Bsd.ClosureHwCellscoreRestrict S T hTS θ R R' (fun p hp => rfl)
      χ P X x y i t a
    have hnonneg : 0 ≤ ∑ q ∈ (patch S (y-x) \ patch T (y-x)),
        weight q * P.reward X R χ q x y i t a := by
      apply sum_nonneg
      intro q _
      apply mul_nonneg (weight_pos q).le
      unfold Palette.reward
      apply integral_nonneg
      intro z
      apply payoff_nonneg P X _ _ _ _ hX hcap
      rw [abs_mul,hue,abs_pow]
      split <;> simpa using hi
    linarith
  have echo (x y i t : ℝ) (a : Two) (hi : |i| ≤ 1) :
      P.echoScore X R' χ ζ g x y i t a ≤ P.echoScore X R χ ζ g x y i t a := by
    have hhi : |ζ*i| ≤ 1 := by
      rw [abs_mul]
      simpa using mul_le_mul hζ hi (abs_nonneg _) zero_le_one
    unfold Palette.echoScore
    exact add_le_add (cell _ _ _ _ _ hi)
      (mul_le_mul_of_nonneg_left (add_le_add (cell _ _ _ _ _ hhi) (cell _ _ _ _ _ hhi))
        (Real.exp_pos _).le)
  have sort (x y i t : ℝ) (a : Two) (hi : |i| ≤ 1) :
      P.sortedScore X R' χ ζ g x y i t a ≤ P.sortedScore X R χ ζ g x y i t a := by
    unfold Palette.sortedScore
    split <;> exact echo _ _ _ _ _ hi
  refine ⟨R',?_⟩
  intro n s x m σ hx hsep hm t a
  refine le_trans ?_ (hR n s x m σ hx hsep hm t a)
  unfold off
  apply sum_le_sum
  intro p hp
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hm _).le (hm _).le)
  apply add_le_add _ (le_rfl : width^2*c-X⁻¹/4 ≤ width^2*c-X⁻¹/4)
  apply sort
  unfold mark
  split <;> norm_num

private lemma bound_mono {S T : Set Nat.Primes} {θ : Nat.Primes → ℝ} {χ : Color}
    {spin : Bool} {P : Palette} {X U D c ζ : ℝ}
    (hTS : T ⊆ S) (hX : 1 ≤ X) (hcap : P.cap ≤ 4*X^4) (hζ : |ζ| ≤ 1)
    (h : CellBound S θ χ spin P X U D c ζ) : CellBound T θ χ spin P X U D c ζ := by
  obtain ⟨L,δ,hδ,hL⟩ := h
  refine ⟨L,δ,hδ,?_⟩
  intro p hp hpL k hk hkδ
  exact layout_mono hTS hX hcap hζ (hL p (hTS hp) hpL k hk hkδ)

private lemma tests_mono {S T : Set Nat.Primes} {θ : Nat.Primes → ℝ} {χ : Color} {r : ℕ}
    (hTS : T ⊆ S) (h : CellTests S θ χ r) : CellTests T θ χ r := by
  have hbig : ∀ᶠ X : ℝ in atTop, 1 ≤ X := eventually_ge_atTop 1
  have short_mono (χ' : Color) (hs : CellShort S θ χ') : CellShort T θ χ' := by
    filter_upwards [hbig,hs] with X hX hshort
    intro P hcap hn ζ hζ
    have hh : |ζ| ≤ 1 := by rcases hζ with rfl|rfl <;> norm_num
    exact bound_mono hTS hX hcap hh (hshort P hcap hn ζ hζ)
  refine ⟨short_mono clear h.raw, short_mono χ h.twist, ?_⟩
  intro c hc
  obtain ⟨c',hc',k,hk,hl⟩ := h.long c hc
  refine ⟨c',hc',k,hk,?_⟩
  filter_upwards [hbig,hl] with X hX hlong
  intro P hcap hlow hn
  obtain ⟨h1,h2⟩ := hlong P hcap hlow hn
  exact ⟨bound_mono hTS hX hcap (by norm_num) h1, bound_mono hTS hX hcap (by norm_num) h2⟩

end SupportNoLoss
open SupportNoLoss

theorem Conjectures.Bsd.ClosureHwSupportNoLoss : (∀ (P : Conjectures.Bsd.SeedTests.Window.Palette) (X h u v : ℝ) (a : Conjectures.Bsd.SeedTests.Window.Two),
  1 ≤ X → P.cap ≤ 4 * X ^ 4 → |h| ≤ 1 → 0 ≤ P.payoff X h a u v) ∧
(∀ (S T : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Conjectures.Bsd.SeedTests.Window.Color)
  (spin : Bool) (P : Conjectures.Bsd.SeedTests.Window.Palette) (X U D c ζ g : ℝ),
  T ⊆ S → 1 ≤ X → P.cap ≤ 4 * X ^ 4 → |ζ| ≤ 1 →
  Conjectures.Bsd.SeedTests.Window.LayoutBound S θ χ spin P X U D c ζ g →
  Conjectures.Bsd.SeedTests.Window.LayoutBound T θ χ spin P X U D c ζ g) ∧
(∀ (S T : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Conjectures.Bsd.SeedTests.Window.Color)
  (spin : Bool) (P : Conjectures.Bsd.SeedTests.Window.Palette) (X U D c ζ : ℝ),
  T ⊆ S → 1 ≤ X → P.cap ≤ 4 * X ^ 4 → |ζ| ≤ 1 →
  Conjectures.Bsd.SeedTests.Window.CellBound S θ χ spin P X U D c ζ →
  Conjectures.Bsd.SeedTests.Window.CellBound T θ χ spin P X U D c ζ) ∧
(∀ (S T : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Conjectures.Bsd.SeedTests.Window.Color) (r : ℕ),
  T ⊆ S → Conjectures.Bsd.SeedTests.Window.CellTests S θ χ r →
  Conjectures.Bsd.SeedTests.Window.CellTests T θ χ r) ∧
(∀ (S T : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Conjectures.Bsd.SeedTests.Window.Color) (r : ℕ),
  Sᶜ.Finite → Tᶜ.Finite → Conjectures.Bsd.SeedTests.Window.CellTests S θ χ r →
  ∃ A : Set Nat.Primes, A ⊆ T ∧ Aᶜ.Finite ∧ Conjectures.Bsd.SeedTests.Window.CellTests A θ χ r) := by
  refine ⟨payoff_nonneg, ?_, ?_, ?_, ?_⟩
  · intro S T θ χ spin P X U D c ζ g; exact layout_mono
  · intro S T θ χ spin P X U D c ζ; exact bound_mono
  · intro S T θ χ r; exact tests_mono
  · intro S T θ χ r hs ht h
    refine ⟨S ∩ T, Set.inter_subset_right, ?_, tests_mono Set.inter_subset_left h⟩
    rw [Set.compl_inter]
    exact hs.union ht
