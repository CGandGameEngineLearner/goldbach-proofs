import Conjectures.TriangleLogSaving.Gv03.Unsmooth
import Conjectures.TriangleLogSaving.Gv03.Bon
import Conjectures.TriangleLogSaving.Gv03.Geom
import Conjectures.TriangleLogSaving.Gv03.Mass

open Finset Filter Real
namespace CellP

private theorem lawRate : ∀ᶠ n : ℕ in atTop, 0 ≤ rate n ∧ rate n ≤ 24 := by
  filter_upwards [geom] with n hn
  obtain ⟨_, ht, _, _, _, _, _, hu, hl, _⟩ := hn
  have hr : 0 ≤ rat (oddP (boundP n)) := by
    apply prod_nonneg
    intro p hp
    have hp2 : (2:ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (mem_of_mem_erase hp)).two_le
    linarith [one_div_le_one_div_of_le (by norm_num) hp2]
  have hx : 0 ≤ extent n := (Nat.cast_nonneg _).trans hl
  have ht' : 0 < tau n := by linarith
  refine ⟨mul_nonneg hx hr, (mul_le_mul hu (mass n ht) hr (by positivity)).trans ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ ht']
  linarith

private theorem lawTw (n x : ℕ) (hx : x ∈ bigB n) :
    0 ≤ tw (n-x) ∧ log n - 2 ≤ tw (n-x) ∧ tw (n-x) ≤ log n := by
  obtain ⟨hx', hp⟩ := mem_filter.mp hx
  have h := (mem_Ico.mp hx').2
  unfold finish at h
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm : (1:ℝ) ≤ (↑(n-x : ℕ):ℝ) := by exact_mod_cast hp.one_le
  have hm' : (0:ℝ) < (↑(n-x : ℕ):ℝ) := by linarith
  rw [tw, ite_eq_left hp]
  refine ⟨Real.log_nonneg hm, ?_, Real.log_le_log hm' (Nat.cast_le.mpr (Nat.sub_le ..))⟩
  have hl : (n:ℝ) ≤ 2 * (↑(n-x : ℕ):ℝ) := by
    exact_mod_cast (show n ≤ 2*(n-x) by omega)
  have hh := Real.log_le_log hn hl
  rw [Real.log_mul (by norm_num) hm'.ne'] at hh
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem law (hm : ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ n : ℕ in atTop,
  |(∑ x ∈ bigB n, tw (n-x) * ((seen n x - 1).choose k : ℝ)) -
    (seg n).card * expo (rate n) k| ≤ δ * (seg n).card)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ x ∈ bigB n, 0 < seen n x)
    (j : ℕ) (ε : ℝ) (he : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    |(((bigB n).filter (fun x => seen n x = j+1)).card:ℝ) -
       (bigB n).card * (Real.exp (-rate n) * expo (rate n) j)| ≤ ε * (bigB n).card := by
  refine unsmooth bigB (fun n => (bigB n).filter (fun x => seen n x = j+1))
    (fun n x => tw (n-x)) (fun n => (seg n).card) (fun n => log n)
    (fun n => Real.exp (-rate n) * expo (rate n) j)
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) ?_ ?_ ?_ ε he
  · filter_upwards [geom, lawRate] with n hn hr
    obtain ⟨hn, _, _, _, _, _, hc, _⟩ := hn
    have hpos : 0 < (seg n).card := by omega
    have hr0 := hr.1
    refine ⟨by positivity, ?_, filter_subset _ _, fun x hx => (lawTw n x hx).2⟩
    unfold expo
    positivity
  · intro δ hd
    simpa [expo] using hm 0 δ hd
  · intro δ hd
    have hbon := bon bigB (fun n x => seen n x - 1) (fun n x => tw (n-x))
      (fun n => (seg n).card) rate (by
        filter_upwards [lawRate] with n hr
        exact ⟨by positivity, hr.1, hr.2, fun x hx => (lawTw n x hx).1⟩) hm j δ hd
    filter_upwards [hbon, hs] with n h hn
    have eq : (bigB n).filter (fun x => seen n x = j+1) =
        (bigB n).filter (fun x => seen n x - 1 = j) := by
      apply filter_congr
      intro x hx
      have := hn x hx
      omega
    rw [eq]
    exact h

end CellP
