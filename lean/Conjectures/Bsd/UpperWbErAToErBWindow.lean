import Mathlib
import Conjectures.Bsd.ClosureUpperWaveBV1

open Filter MeasureTheory Real ProbabilityTheory
open scoped Topology

private abbrev ErA_Palette := Conjectures.Bsd.ErUpperMegaA.Window.Palette
private abbrev ErB_Palette := Conjectures.Bsd.ErUpperMegaB.Window.Palette
private abbrev ErA_Rail := Conjectures.Bsd.ErUpperMegaA.Window.Rail
private abbrev ErB_Rail := Conjectures.Bsd.ErUpperMegaB.Window.Rail
private abbrev ErA_Tracks := Conjectures.Bsd.ErUpperMegaA.Window.Tracks
private abbrev ErB_Tracks := Conjectures.Bsd.ErUpperMegaB.Window.Tracks

private def erBToAPalette (P : ErB_Palette) : ErA_Palette :=
  { n := P.n, np := P.np, c := P.c, meas := P.meas,
    cap := P.cap, mem := P.mem, base := P.base, prob := P.prob }

private def erAToBTracks {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (R : ErA_Tracks S θ) : ErB_Tracks S θ :=
  { rail := fun p hp =>
      { μ := (R.rail p hp).μ
        marginal := (R.rail p hp).marginal
        invariant := (R.rail p hp).invariant } }

private lemma er_wrap_eq (P : ErB_Palette) (x : ℝ) :
    Conjectures.Bsd.ErUpperMegaB.Window.Palette.wrap P x =
    Conjectures.Bsd.ErUpperMegaA.Window.Palette.wrap (erBToAPalette P) x := rfl

private lemma er_atStyle_eq (P : ErB_Palette) (t : ℝ) (a : ℝ × ℝ) :
    Conjectures.Bsd.ErUpperMegaB.Window.Palette.atStyle P t a =
    Conjectures.Bsd.ErUpperMegaA.Window.Palette.atStyle (erBToAPalette P) t a := rfl

private lemma er_z_eq (P : ErB_Palette) (x : ℝ) :
    Conjectures.Bsd.ErUpperMegaB.Window.Palette.z P x =
    Conjectures.Bsd.ErUpperMegaA.Window.Palette.z (erBToAPalette P) x := rfl

private lemma er_C_eq (P : ErB_Palette) (a : ℝ × ℝ) :
    Conjectures.Bsd.ErUpperMegaB.Window.Palette.C P a =
    Conjectures.Bsd.ErUpperMegaA.Window.Palette.C (erBToAPalette P) a := rfl

private lemma er_norm_eq (P : ErB_Palette) :
    Conjectures.Bsd.ErUpperMegaB.Window.Palette.norm P =
    Conjectures.Bsd.ErUpperMegaA.Window.Palette.norm (erBToAPalette P) := rfl

private lemma er_f_eq (P : ErB_Palette) (x : ℝ) :
    Conjectures.Bsd.ErUpperMegaB.Window.Palette.f P x =
    Conjectures.Bsd.ErUpperMegaA.Window.Palette.f (erBToAPalette P) x := rfl

private lemma er_b_eq (P : ErB_Palette) (X : ℝ) (a : ℝ × ℝ) :
    Conjectures.Bsd.ErUpperMegaB.Window.Palette.b P X a =
    Conjectures.Bsd.ErUpperMegaA.Window.Palette.b (erBToAPalette P) X a := rfl

private lemma er_fb_eq (P : ErB_Palette) (X : ℝ) (a : ℝ × ℝ) :
    Conjectures.Bsd.ErUpperMegaB.Window.Palette.fb P X a =
    Conjectures.Bsd.ErUpperMegaA.Window.Palette.fb (erBToAPalette P) X a := rfl

private lemma er_ff_eq (P : ErB_Palette) (a : (ℝ × ℝ) × (ℝ × ℝ)) :
    Conjectures.Bsd.ErUpperMegaB.Window.Palette.ff P a =
    Conjectures.Bsd.ErUpperMegaA.Window.Palette.ff (erBToAPalette P) a := rfl

private lemma er_payoff_eq (P : ErB_Palette) (X h : ℝ) (a : (ℝ × ℝ) × (ℝ × ℝ)) (u v : ℝ) :
    Conjectures.Bsd.ErUpperMegaB.Window.Palette.payoff P X h a u v =
    Conjectures.Bsd.ErUpperMegaA.Window.Palette.payoff (erBToAPalette P) X h a u v := rfl

private lemma er_moment_eq (P : ErB_Palette) (X : ℝ) (a : ℝ × ℝ) (g : ℝ → ℝ) :
    Conjectures.Bsd.ErUpperMegaB.Window.Palette.moment P X a g =
    Conjectures.Bsd.ErUpperMegaA.Window.Palette.moment (erBToAPalette P) X a g := rfl

private lemma er_charge_eq (P : ErB_Palette) (X d : ℝ) (a : (ℝ × ℝ) × (ℝ × ℝ)) :
    Conjectures.Bsd.ErUpperMegaB.Window.Palette.charge P X d a =
    Conjectures.Bsd.ErUpperMegaA.Window.Palette.charge (erBToAPalette P) X d a := rfl

private lemma er_strip_eq {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (R : ErA_Tracks S θ) (p : Nat.Primes) (s : Set ℝ) :
    Conjectures.Bsd.ErUpperMegaB.Window.Tracks.strip (erAToBTracks R) p s =
    Conjectures.Bsd.ErUpperMegaA.Window.Tracks.strip R p s := by
  unfold Conjectures.Bsd.ErUpperMegaB.Window.Tracks.strip
    Conjectures.Bsd.ErUpperMegaA.Window.Tracks.strip
    Conjectures.Bsd.ErUpperMegaA.Window.Rail.strip
  by_cases h : p ∈ S
  · simp [h, erAToBTracks]
  · simp [h]

private lemma er_reward_eq {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (P : ErB_Palette) (X : ℝ) (R : ErA_Tracks S θ) (χ : Nat.Primes → Bool)
    (q : Nat.Primes × Bool) (x y i t : ℝ) (a : (ℝ × ℝ) × (ℝ × ℝ)) :
    Conjectures.Bsd.ErUpperMegaB.Window.Palette.reward P X (erAToBTracks R) χ q x y i t a =
    Conjectures.Bsd.ErUpperMegaA.Window.Palette.reward (erBToAPalette P) X R χ q x y i t a := by
  unfold Conjectures.Bsd.ErUpperMegaB.Window.Palette.reward
    Conjectures.Bsd.ErUpperMegaA.Window.Palette.reward
  rw [er_strip_eq]
  rfl

private lemma er_cellScore_eq {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (P : ErB_Palette) (X : ℝ) (R : ErA_Tracks S θ) (χ : Nat.Primes → Bool)
    (x y i t : ℝ) (a : (ℝ × ℝ) × (ℝ × ℝ)) :
    Conjectures.Bsd.ErUpperMegaB.Window.Palette.cellScore P X (erAToBTracks R) χ x y i t a =
    Conjectures.Bsd.ErUpperMegaA.Window.Palette.cellScore (erBToAPalette P) X R χ x y i t a := by
  unfold Conjectures.Bsd.ErUpperMegaB.Window.Palette.cellScore
    Conjectures.Bsd.ErUpperMegaA.Window.Palette.cellScore
  rw [er_charge_eq]
  congr 1
  rw [tsum_eq_sum (s := Conjectures.Bsd.ErUpperMegaA.Window.patch S (y - x))]
  · refine Finset.sum_congr rfl fun q hq => ?_
    have hmem : q.1 ∈ S ∧ |y - x - Conjectures.Bsd.ErUpperMegaA.Window.shift q| ≤ 1 := by
      simpa [Conjectures.Bsd.ErUpperMegaA.Window.patch] using hq
    have hmemB : q.1 ∈ S ∧ |y - x - Conjectures.Bsd.ErUpperMegaB.Window.shift q| ≤ 1 := hmem
    rw [if_pos hmemB, er_reward_eq]
    rfl
  · intro q hq
    have hn : ¬ (q.1 ∈ S ∧ |y - x - Conjectures.Bsd.ErUpperMegaA.Window.shift q| ≤ 1) := by
      simpa [Conjectures.Bsd.ErUpperMegaA.Window.patch] using hq
    have hnB : ¬ (q.1 ∈ S ∧ |y - x - Conjectures.Bsd.ErUpperMegaB.Window.shift q| ≤ 1) := hn
    exact if_neg hnB

private lemma er_echoScore_eq {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (P : ErB_Palette) (X : ℝ) (R : ErA_Tracks S θ) (χ : Nat.Primes → Bool)
    (ζ g x y i t : ℝ) (a : (ℝ × ℝ) × (ℝ × ℝ)) :
    Conjectures.Bsd.ErUpperMegaB.Window.Palette.echoScore P X (erAToBTracks R) χ ζ g x y i t a =
    Conjectures.Bsd.ErUpperMegaA.Window.Palette.echoScore (erBToAPalette P) X R χ ζ g x y i t a := by
  unfold Conjectures.Bsd.ErUpperMegaB.Window.Palette.echoScore
    Conjectures.Bsd.ErUpperMegaA.Window.Palette.echoScore
  simp only [er_cellScore_eq]

private lemma er_sortedScore_eq {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (P : ErB_Palette) (X : ℝ) (R : ErA_Tracks S θ) (χ : Nat.Primes → Bool)
    (ζ g x y i t : ℝ) (a : (ℝ × ℝ) × (ℝ × ℝ)) :
    Conjectures.Bsd.ErUpperMegaB.Window.Palette.sortedScore P X (erAToBTracks R) χ ζ g x y i t a =
    Conjectures.Bsd.ErUpperMegaA.Window.Palette.sortedScore (erBToAPalette P) X R χ ζ g x y i t a := by
  unfold Conjectures.Bsd.ErUpperMegaB.Window.Palette.sortedScore
    Conjectures.Bsd.ErUpperMegaA.Window.Palette.sortedScore
  simp only [er_echoScore_eq]

private lemma er_layoutBound_transfer {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    {χ : Nat.Primes → Bool} {spin : Bool} {P : ErB_Palette} {X U D c ζ g : ℝ}
    (h : Conjectures.Bsd.ErUpperMegaA.Window.LayoutBound S θ χ spin (erBToAPalette P) X U D c ζ g) :
    Conjectures.Bsd.ErUpperMegaB.Window.LayoutBound S θ χ spin P X U D c ζ g := by
  obtain ⟨R, hR⟩ := h
  refine ⟨erAToBTracks R, ?_⟩
  intro n s x m σ hx hsep hm t a
  have hsepA : Conjectures.Bsd.ErUpperMegaA.Window.Separated s x :=
    { spaced := hsep.spaced, avoid := hsep.avoid }
  have hbound := hR n s x m σ hx hsepA hm t a
  simpa only [Conjectures.Bsd.ErUpperMegaB.Window.off,
    Conjectures.Bsd.ErUpperMegaA.Window.off,
    er_sortedScore_eq,
    Conjectures.Bsd.ErUpperMegaB.Window.mark,
    Conjectures.Bsd.ErUpperMegaA.Window.mark,
    Conjectures.Bsd.ErUpperMegaB.Window.width,
    Conjectures.Bsd.ErUpperMegaA.Window.width] using hbound

private lemma er_cellBound_transfer {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    {χ : Nat.Primes → Bool} {spin : Bool} {P : ErB_Palette} {X U D c ζ : ℝ}
    (h : Conjectures.Bsd.ErUpperMegaA.Window.CellBound S θ χ spin (erBToAPalette P) X U D c ζ) :
    Conjectures.Bsd.ErUpperMegaB.Window.CellBound S θ χ spin P X U D c ζ := by
  obtain ⟨T, δ, hδ, hT⟩ := h
  exact ⟨T, δ, hδ, fun p hp hlog k hk hcos => er_layoutBound_transfer (hT p hp hlog k hk hcos)⟩

private lemma er_cellShort_transfer {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    {χ : Nat.Primes → Bool}
    (h : Conjectures.Bsd.ErUpperMegaA.Window.CellShort S θ χ) :
    Conjectures.Bsd.ErUpperMegaB.Window.CellShort S θ χ := by
  refine h.mono ?_
  intro X hX P hcap hn ζ hζ
  exact er_cellBound_transfer (hX (erBToAPalette P) hcap hn ζ hζ)

private lemma er_cellLong_transfer {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    {χ : Nat.Primes → Bool} {r : ℕ}
    (h : Conjectures.Bsd.ErUpperMegaA.Window.CellLong S θ χ r) :
    Conjectures.Bsd.ErUpperMegaB.Window.CellLong S θ χ r := by
  intro c hc
  obtain ⟨c', hc', k, hk, hev⟩ := h c hc
  refine ⟨c', hc', k, hk, hev.mono ?_⟩
  intro X hX P hcap hlower hn
  obtain ⟨h1, h2⟩ := hX (erBToAPalette P) hcap hlower hn
  exact ⟨er_cellBound_transfer h1, er_cellBound_transfer h2⟩

theorem Conjectures.Bsd.UpperWbErAToErBWindow : (Conjectures.Bsd.UpperWaveBV1.WaveBErAToErBWindow) := by
  intro S θ χ r h
  exact {
    raw := er_cellShort_transfer h.raw
    twist := er_cellShort_transfer h.twist
    long := er_cellLong_transfer h.long
  }
