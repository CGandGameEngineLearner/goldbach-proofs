import Conjectures.TriangleLogSaving.Dc07.Defs

namespace Lanes
open Wdg Real
variable {K Z N D : ℕ} {X V d δ : ℝ}

private theorem floorBudget {R L : ℝ} {n : ℕ} (hl : 0 < L)
    (lo : 128*10^10*L^3 ≤ R) (hi : R ≤ n*(128*10^10*L^3)) :
    ∃ t : ℕ, 0 < t ∧ t ≤ n ∧ (t:ℝ)*128*10^10*L^3 ≤ R ∧ R ≤ (t:ℝ)*256*10^10*L^3 := by
  let B := 128*10^10*L^3
  have hb : 0 < B := by unfold B; positivity
  have h1 : 1 ≤ R/B := (le_div_iff₀ hb).2 (by simpa using lo)
  let t := ⌊R/B⌋₊
  have ht : 1 ≤ t := Nat.le_floor (by simpa using h1)
  have hf : (t:ℝ) ≤ R/B := Nat.floor_le (by linarith)
  have he : R/B < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h2 : (t:ℝ) ≤ n := hf.trans ((div_le_iff₀ hb).2 hi)
  refine ⟨t,ht,by exact_mod_cast h2,?_,?_⟩
  · have := (le_div_iff₀ hb).1 hf
    unfold B at this
    linarith
  · have := (div_le_iff₀ hb).1 (show R/B ≤ 2*t by linarith)
    unfold B at this
    linarith

theorem budget (g : Site K Z N D X V d δ) (gs : sg N ≤ 100*log Z)
    (hp : (N:ℝ) ≤ 10^9*(gold N).card*(log Z)^2) :
    ∃ t : ℕ, 0 < t ∧ t ≤ (gold N).card ∧
      (t:ℝ)*128*10^10*(log Z)^3 ≤ sg N*X*min (δ^2) (1/(K:ℝ)) ∧
      sg N*X*min (δ^2) (1/(K:ℝ)) ≤ (t:ℝ)*256*10^10*(log Z)^3 := by
  let L := log Z
  have hk : (1000000:ℝ) ≤ K := by exact_mod_cast g.k
  have hl : 1000000 ≤ L := hk.trans g.l
  have h1 : 1 ≤ L := by linarith
  have h0 : 0 < L := by linarith
  have hk0 : (0:ℝ) < K := by linarith
  have hx : L^16 ≤ X := by
    calc
      _ = L^8 * L^8 := by ring
      _ ≤ V*d := by
        have hV : L^8 ≤ V := g.room
        have hd : L^8 ≤ d := by linarith [g.gap,g.vp]
        gcongr
        exact g.vp.le
      _ = X := g.prod
  have hx0 : 0 ≤ X := le_trans (by positivity) hx
  have hs : 0 ≤ sg N := by linarith [g.one]
  apply floorBudget h0
  · have hm : 1/(144*L^4) ≤ min (δ^2) (1/(K:ℝ)) := by
      apply le_min
      · apply (div_le_iff₀ (by positivity : 0 < 144*L^4)).2
        have hb : 1 ≤ 12*L^2*δ := g.lower
        nlinarith only [one_le_pow₀ hb (n := 2)]
      · have hb : L^1 ≤ L^4 := pow_le_pow_right₀ h1 (by decide)
        have hkl : (K:ℝ) ≤ L := g.l
        exact one_div_le_one_div_of_le hk0 (by rw [pow_one] at hb; linarith)
    calc
      _ ≤ 1*L^16*(1/(144*L^4)) := by
        have hb : (1000000:ℝ)^9 ≤ L^9 := by gcongr
        field_simp
        linarith
      _ ≤ _ := by have := g.one; gcongr
  · have hm : min (δ^2) (1/(K:ℝ)) ≤ 1 :=
      (min_le_right _ _).trans ((div_le_iff₀ hk0).2 (by linarith))
    have hx' : X ≤ 10^9*(gold N).card*L^2 := by
      rw [g.half] at hp
      exact le_trans (by linarith : X ≤ 2*X) hp
    calc
      _ ≤ 100*L*(10^9*(gold N).card*L^2)*1 := by gcongr
      _ ≤ _ := by linarith [show 0 ≤ ((gold N).card:ℝ)*L^3 by positivity]

end Lanes
