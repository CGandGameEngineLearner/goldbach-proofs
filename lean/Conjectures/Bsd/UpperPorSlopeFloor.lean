import Mathlib
import Conjectures.Bsd.ClosureUpperPorEchoV1

open Filter
open scoped Topology

namespace Conjectures.Bsd.UpperPorSlopeFloorAux

open Conjectures.Bsd.UpperPorEchoV1.Por

theorem aux_congr (s : SuperSlope) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a = b) :
    s.f ⟨a, ha⟩ = s.f ⟨b, hb⟩ := by
  subst h
  rfl

theorem aux_add (s : SuperSlope) (x y z : {x : ℝ // 0 < x}) (h : x.1 + y.1 = z.1) :
    x.1 * s.f x + y.1 * s.f y ≤ z.1 * s.f z := by
  obtain ⟨z, hz⟩ := z
  dsimp only at h
  subst h
  exact s.add x y

theorem aux_floor_le (s : SuperSlope) (x : {x : ℝ // 0 < x}) : s.floor ≤ s.f x := by
  unfold SuperSlope.floor
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro v ⟨y, rfl⟩
    exact s.nn y
  · exact ⟨x, rfl⟩

theorem aux_mult (s : SuperSlope) (x : {x : ℝ // 0 < x}) :
    ∀ n : ℕ, ∀ y : {x : ℝ // 0 < x}, (n : ℝ) * x.1 ≤ y.1 →
      (n : ℝ) * (x.1 * s.f x) ≤ y.1 * s.f y := by
  intro n
  induction n with
  | zero =>
    intro y _
    simp only [Nat.cast_zero, zero_mul]
    exact mul_nonneg y.2.le (s.nn y)
  | succ n ih =>
    intro y hy
    have hx := x.2
    have hfx := s.nn x
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast at hy ⊢
    have hxy : x.1 ≤ y.1 := by nlinarith
    rcases eq_or_lt_of_le hxy with h | h
    · have hn : (n : ℝ) * x.1 ≤ 0 := by linarith
      have h3 : (n : ℝ) * (x.1 * s.f x) ≤ 0 := by
        have e : (n : ℝ) * (x.1 * s.f x) = ((n : ℝ) * x.1) * s.f x := by ring
        rw [e]
        exact mul_nonpos_of_nonpos_of_nonneg hn hfx
      have hyx : y = x := Subtype.ext h.symm
      subst hyx
      linarith
    · have hpos : 0 < y.1 - x.1 := sub_pos.mpr h
      have h1 := ih ⟨y.1 - x.1, hpos⟩ (by dsimp only; linarith)
      have h2 := aux_add s x ⟨y.1 - x.1, hpos⟩ y (by dsimp only; ring)
      dsimp only at h1 h2
      linarith

theorem aux_pack (s : SuperSlope) (x y : {x : ℝ // 0 < x}) :
    (y.1 - x.1) * s.f x ≤ y.1 * s.f y := by
  have hx := x.2
  have hy := y.2
  have hfx := s.nn x
  have h1 : ((⌊y.1 / x.1⌋₊ : ℕ) : ℝ) ≤ y.1 / x.1 := Nat.floor_le (div_nonneg hy.le hx.le)
  have h2 : y.1 / x.1 < ((⌊y.1 / x.1⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1' : ((⌊y.1 / x.1⌋₊ : ℕ) : ℝ) * x.1 ≤ y.1 := by
    rwa [le_div_iff₀ hx] at h1
  have h2' : y.1 < (((⌊y.1 / x.1⌋₊ : ℕ) : ℝ) + 1) * x.1 := by
    rwa [div_lt_iff₀ hx] at h2
  have key := aux_mult s x ⌊y.1 / x.1⌋₊ y h1'
  have h3 : (y.1 - x.1) ≤ ((⌊y.1 / x.1⌋₊ : ℕ) : ℝ) * x.1 := by linarith
  have h4 : (y.1 - x.1) * s.f x ≤ (((⌊y.1 / x.1⌋₊ : ℕ) : ℝ) * x.1) * s.f x :=
    mul_le_mul_of_nonneg_right h3 hfx
  have e : (((⌊y.1 / x.1⌋₊ : ℕ) : ℝ) * x.1) * s.f x
      = ((⌊y.1 / x.1⌋₊ : ℕ) : ℝ) * (x.1 * s.f x) := by ring
  linarith

theorem aux_slope (s : SuperSlope) (C D : ℝ)
    (hCD : ∀ y : {x : ℝ // 0 < x}, y.1 * s.f y ≤ y.1 * C + D)
    (x : {x : ℝ // 0 < x}) : s.f x ≤ C := by
  by_contra hcon
  rw [not_le] at hcon
  have hx := x.2
  have hε : 0 < s.f x - C := sub_pos.mpr hcon
  obtain ⟨n, hn⟩ := exists_nat_gt (D / ((s.f x - C) * x.1))
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpos : 0 < ((n : ℝ) + 1) * x.1 := by positivity
  have h1 := aux_mult s x (n + 1) ⟨((n : ℝ) + 1) * x.1, hpos⟩ (by push_cast; exact le_rfl)
  have h2 := hCD ⟨((n : ℝ) + 1) * x.1, hpos⟩
  have h3 : D < n * ((s.f x - C) * x.1) := (div_lt_iff₀ (mul_pos hε hx)).mp hn
  dsimp only at h1 h2
  push_cast at h1
  have h4 : 0 ≤ (s.f x - C) * x.1 := (mul_pos hε hx).le
  nlinarith

theorem aux_small (s : SuperSlope) (a : ℝ) (ha : s.floor < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : {x : ℝ // 0 < x}, x.1 < δ → s.f x < a := by
  have hne : ({v : ℝ | ∃ x : {x : ℝ // 0 < x}, s.f x = v}).Nonempty :=
    ⟨s.f ⟨1, one_pos⟩, ⟨_, rfl⟩⟩
  obtain ⟨b, ⟨x0, hx0⟩, hb⟩ := exists_lt_of_csInf_lt hne ha
  subst hx0
  have hx0pos := x0.2
  have hb0 := s.nn x0
  have hapos : 0 < a := lt_of_le_of_lt hb0 hb
  refine ⟨x0.1 * (a - s.f x0) / a, div_pos (mul_pos hx0pos (sub_pos.mpr hb)) hapos, ?_⟩
  intro x hx
  have hx' : x.1 * a < x0.1 * (a - s.f x0) := (lt_div_iff₀ hapos).mp hx
  have hxpos := x.2
  have hxlt : x.1 < x0.1 := by nlinarith
  have hp := aux_pack s x x0
  by_contra hcon
  rw [not_lt] at hcon
  have hm : 0 ≤ (x0.1 - x.1) * (s.f x - a) :=
    mul_nonneg (sub_nonneg.mpr hxlt.le) (sub_nonneg.mpr hcon)
  nlinarith

theorem aux_limit (s : SuperSlope) {ι : Type*} (l : Filter ι) (z : ι → {x : ℝ // 0 < x})
    (hz : Tendsto (fun i => (z i).1) l (𝓝 0)) :
    Tendsto (fun i => s.f (z i)) l (𝓝 s.floor) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards with i
    exact lt_of_lt_of_le ha (aux_floor_le s (z i))
  · intro a ha
    obtain ⟨δ, hδ, hsmall⟩ := aux_small s a ha
    have hev := (tendsto_order.1 hz).2 δ hδ
    filter_upwards [hev] with i hi
    exact hsmall (z i) hi

theorem aux_const (s : SuperSlope)
    (hd : ∀ x : {x : ℝ // 0 < x},
        (x.1 + x.1) * s.f ⟨x.1 + x.1, add_pos x.2 x.2⟩ = x.1 * s.f x + x.1 * s.f x)
    (x : {x : ℝ // 0 < x}) : s.f x = s.floor := by
  have hdouble : ∀ y : {x : ℝ // 0 < x}, s.f ⟨y.1 + y.1, add_pos y.2 y.2⟩ = s.f y := by
    intro y
    have h := hd y
    have hy := y.2
    have hne : (y.1 + y.1) ≠ 0 := by positivity
    have h' : (y.1 + y.1) * s.f ⟨y.1 + y.1, add_pos y.2 y.2⟩ = (y.1 + y.1) * s.f y := by
      rw [h]; ring
    exact mul_left_cancel₀ hne h'
  obtain ⟨x, hx⟩ := x
  have hiter : ∀ n : ℕ, ∀ h : 0 < x * (1 / 2 : ℝ) ^ n, s.f ⟨x * (1 / 2 : ℝ) ^ n, h⟩ = s.f ⟨x, hx⟩ := by
    intro n
    induction n with
    | zero =>
      intro h
      exact aux_congr s _ _ h hx (by ring)
    | succ n ih =>
      intro h
      have h' : 0 < x * (1 / 2 : ℝ) ^ n := by positivity
      calc s.f ⟨x * (1 / 2 : ℝ) ^ (n + 1), h⟩
          = s.f ⟨x * (1 / 2 : ℝ) ^ (n + 1) + x * (1 / 2 : ℝ) ^ (n + 1), add_pos h h⟩ :=
            (hdouble ⟨x * (1 / 2 : ℝ) ^ (n + 1), h⟩).symm
        _ = s.f ⟨x * (1 / 2 : ℝ) ^ n, h'⟩ := aux_congr s _ _ _ _ (by ring)
        _ = s.f ⟨x, hx⟩ := ih h'
  apply le_antisymm _ (aux_floor_le s ⟨x, hx⟩)
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨δ, hδ, hsmall⟩ := aux_small s (s.f ⟨x, hx⟩) hcon
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ hx) (by norm_num : (1 / 2 : ℝ) < 1)
  have hpos : 0 < x * (1 / 2 : ℝ) ^ n := by positivity
  have hlt : x * (1 / 2 : ℝ) ^ n < δ := by
    have := (lt_div_iff₀ hx).mp hn
    linarith [mul_comm x ((1 / 2 : ℝ) ^ n)]
  have hfin := hsmall ⟨x * (1 / 2 : ℝ) ^ n, hpos⟩ hlt
  rw [hiter n hpos] at hfin
  exact lt_irrefl _ hfin

end Conjectures.Bsd.UpperPorSlopeFloorAux

theorem Conjectures.Bsd.UpperPorSlopeFloor : (Conjectures.Bsd.UpperPorEchoV1.Por.PePorSlopeFloor) := by
  intro s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Conjectures.Bsd.UpperPorSlopeFloorAux.aux_floor_le s
  · exact Conjectures.Bsd.UpperPorSlopeFloorAux.aux_pack s
  · exact Conjectures.Bsd.UpperPorSlopeFloorAux.aux_slope s
  · exact Conjectures.Bsd.UpperPorSlopeFloorAux.aux_small s
  · intro ι l z hz
    exact Conjectures.Bsd.UpperPorSlopeFloorAux.aux_limit s l z hz
  · exact Conjectures.Bsd.UpperPorSlopeFloorAux.aux_const s
