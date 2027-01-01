import Conjectures.TriangleLogSaving.Mv04.InnerSmall
import Conjectures.TriangleLogSaving.Mv04.InnerAP

noncomputable section
namespace MVFour.Inn
open Finset Filter OAI.LargePrimeGaps
open scoped Classical

variable {M N X q : ℕ}

def bt (X N : ℕ) (i : Fin N) : ℂ :=
  if root X < i.val ∧ i.val.Prime then 1 else 0

lemma bt_le (X N : ℕ) (i : Fin N) : ‖bt X N i‖ ≤ 1 := by
  unfold bt
  split <;> simp

lemma row_eq (X : ℕ) (a : Fin M → ℂ) (t : Fin M → ℕ)
    (χ : DirichletCharacter ℂ q) (m : Fin M) (N : ℕ) :
    (∑ n : Fin N, if n.val < t m then
        a m * bt X N n * χ (m.val : ZMod q) * χ (n.val : ZMod q) else 0) =
      a m * χ (m.val : ZMod q) *
        (∑ n ∈ (Ioc (root X) (min N (t m) - 1)).filter Nat.Prime, χ (n:ZMod q)) := by
  let S := univ.filter (fun n : Fin N => n.val < t m ∧ root X < n.val ∧ n.val.Prime)
  have he : (∑ n ∈ S, χ (n.val : ZMod q)) =
      ∑ n ∈ (Ioc (root X) (min N (t m) - 1)).filter Nat.Prime, χ (n:ZMod q) := by
    refine sum_bij (fun n _ => n.val) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro n hn
      obtain ⟨h1,h2,h3⟩ := (mem_filter.mp hn).2
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h2, by omega⟩, h3⟩
    · intro i _ j _ h
      exact Fin.ext h
    · intro n hn
      obtain ⟨hle,hp⟩ := mem_filter.mp hn
      obtain ⟨h1, h2⟩ := mem_Ioc.mp hle
      exact ⟨⟨n, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega, h1,hp⟩, rfl⟩
  rw [← he, mul_sum, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : n.val < t m
  · by_cases h : root X < n.val ∧ n.val.Prime <;> simp [bt,hn,h]
  · simp [hn]

lemma small_tw {C D : ℝ} (hC : 0 < C) (htw : Tw C) (hX : 8 ≤ X) (hN : N ≤ X)
    (hq : q ∈ mods X) (hqX : q ≤ X) (χ : DirichletCharacter ℂ q)
    (h1 : χ.conductor ≠ 1) (hD : (χ.conductor : ℝ) ≤ D)
    (u : ℕ) (hu : u ≤ N) :
    ‖∑ p ∈ (Ioc (root X) u).filter Nat.Prime, χ (p:ZMod q)‖ ≤
      D * (C * Real.sqrt (N:ℝ) * (3 * Real.log (X:ℝ))^2) := by
  have hq0 : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
  have hd : 0 < χ.conductor := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hq0
  have : NeZero χ.conductor := ⟨hd.ne'⟩
  have hD0 := (Nat.cast_nonneg χ.conductor).trans hD
  by_cases hlu : root X ≤ u
  · have hχ : χ.primitiveCharacter ≠ 1 := by
      intro h
      apply h1
      rw [← χ.primitiveCharacter_isPrimitive, h, DirichletCharacter.conductor_one]
    have he : (∑ p ∈ (Ioc (root X) u).filter Nat.Prime, χ (p:ZMod q)) =
        ∑ p ∈ (Ioc (root X) u).filter Nat.Prime, χ.primitiveCharacter (p:ZMod χ.conductor) := by
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨hh,hpp⟩ := mem_filter.mp hp
      have hc := cop hq hpp (mem_Ioc.mp hh).1
      simpa only [Int.cast_natCast] using (χ.primitiveCharacter_apply_of_isCoprime hc.isCoprime).symm
    rw [he]
    refine (htw _ _ _ hd (root_lb hX) hlu _ hχ).trans ?_
    have h1d : (1:ℝ) ≤ χ.conductor := by exact_mod_cast hd
    have h2u : (2:ℝ) ≤ u := by exact_mod_cast (root_lb hX).trans hlu
    have h1' : 1 ≤ 2 * (χ.conductor:ℝ) * u := by nlinarith
    have h0 := Real.log_nonneg h1'
    have hlog : Real.log (2 * (χ.conductor:ℝ) * u) ≤ 3 * Real.log (X:ℝ) := by
      calc
        _ ≤ Real.log ((X:ℝ)^3) := by
          refine Real.log_le_log (by linarith only [h1']) ?_
          rw [show (X:ℝ)^3 = X * (X:ℝ) * X by ring]
          have hdX := (Nat.le_of_dvd hq0 χ.conductor_dvd_level).trans hqX
          have huX := hu.trans hN
          have hx2 : 2 ≤ (X:ℝ) := by exact_mod_cast (show 2 ≤ X by omega)
          gcongr
        _ = _ := by rw [Real.log_pow]; norm_num
    gcongr
  · rw [Ioc_eq_empty_of_le (le_of_not_ge hlu), filter_empty, sum_empty, norm_zero]
    positivity

lemma low_uniform {C D : ℝ} (hC : 0 < C) (htw : Tw C) (hX : 8 ≤ X) (hN : N ≤ X)
    (hq : q ∈ mods X) (hqX : q ≤ X) (χ : DirichletCharacter ℂ q)
    (h1 : χ.conductor ≠ 1) (hD : (χ.conductor : ℝ) ≤ D)
    (a : Fin M → ℂ) (t : Fin M → ℕ) (ha : ∀ i, ‖a i‖ ≤ 7) :
    ‖triangularCharacterSum a (bt X N) t χ‖ ≤
      (M:ℝ) * (7 * (D * (C * Real.sqrt (N:ℝ) * (3 * Real.log (X:ℝ))^2))) := by
  have hq0 : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
  have : NeZero q := ⟨hq0.ne'⟩
  unfold triangularCharacterSum
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin M, 7 * (D * (C * Real.sqrt (N:ℝ) * (3 * Real.log (X:ℝ))^2)) := by
      refine sum_le_sum fun m _ => ?_
      rw [row_eq, norm_mul, norm_mul]
      exact mul_le_mul
        ((mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans (ha m))
        (small_tw hC htw hX hN hq hqX χ h1 hD _ (by omega)) (norm_nonneg _) (by norm_num)
    _ = _ := by simp
end MVFour.Inn
