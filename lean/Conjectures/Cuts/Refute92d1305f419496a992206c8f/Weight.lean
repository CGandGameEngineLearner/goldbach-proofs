import Conjectures.Cuts.Refute92d1305f419496a992206c8f.WeightBase
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Bridge
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Size

-- Uses our verified GR05 comparison weights and DC04 Fourier estimate through Bridge.
open Finset Real
open scoped Classical
noncomputable section
namespace AsymG
open Crown

private theorem zeroWeight {n x : ℕ} (hyn : 2*Y n < n) (hx : x ∈ band n) :
    Crown.compare n 0 x = psi n x - pw x := by
  have hl := (mem_Icc.mp hx).1
  unfold AsymG.lo at hl
  have hy : Y n < x := by omega
  have hp : x.Prime → clean n x := by
    intro h p hmem hd
    obtain ⟨hpy, hpp⟩ := Nat.mem_primesLE.mp hmem
    rcases (Nat.dvd_prime h).mp hd with rfl | rfl
    · exact hpp.ne_one rfl
    · omega
  simp only [Crown.compare, psi, add_zero, Int.toNat_natCast]
  by_cases ht : clean n x
  · simp [rough, ht]
  · simp [rough, ht, pw, mt hp ht]

private theorem splitWeight {n D : ℕ} (hyn : 2*Y n < n) (d : ℤ) :
    model n D d - corr (J n D) (band n) (shifted n D) pw d =
      corr (J n D) (band n) (Crown.compare n D) pw d +
      corr (band n) (J n D) (Crown.compare n 0) (phi n D) (-d) := by
  unfold model corr
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y hy => ?_
  simp only [zeroWeight hyn hy, show ((x:ℤ)-y = -d) = ((y:ℤ)-x = d) from propext (by omega)]
  split
  · simp only [phi, shifted, Crown.compare, ← Nat.cast_add, Int.toNat_natCast]
    ring
  · ring

private theorem phiBound {n D x : ℕ} (hc : cash n ≤ log n) :
    |phi n D x| ≤ log n := by
  have hp : 0 ≤ cash n := by
    refine prod_nonneg fun p h => div_nonneg (by positivity) (sub_nonneg.mpr ?_)
    exact_mod_cast (Nat.mem_primesLE.mp h).2.one_lt.le
  have hl := hp.trans hc
  unfold phi rough
  split_ifs <;> simp [abs_of_nonneg hp, hl, hc]

private theorem weightSum {n : ℕ} {S : Finset ℕ} (hS : S ⊆ band n)
    (f : ℕ → ℝ) (hf : ∀ x ∈ S, |f x| ≤ log n) :
    (∑ x ∈ S, (f x)^2) ≤ n * (log n)^2 := by
  have sub : S ⊆ Icc 1 n := by
    intro x hx
    obtain ⟨hl, hu⟩ := mem_Icc.mp (hS hx)
    unfold AsymG.lo at hl
    unfold hiB at hu
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hs : S.card ≤ n := by simpa using card_le_card sub
  calc
    _ ≤ ∑ _x ∈ S, (log n)^2 := sum_le_sum fun x hx => by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hf x hx) 2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (sq_nonneg _)

private theorem weightNum {n : ℕ} (g : Room n) :
    z n 70 ^ 2 * (n * (log n)^2) = vol n 108 := by
  have aux : z n 70 * log n = z n 54 := by
    rw [g.zz,g.zz,g.logeq, show 70 = 54+16 by decide, pow_add]
    have := g.tp
    field_simp
  calc
    _ = (z n 70 * log n) * (z n 70 * log n) * n := by ring
    _ = _ := by rw [aux, ← g.z0]; exact g.three 54 54 0

theorem weight {n D : ℕ} (g : Room n) (hc : cash n ≤ log n)
    (hb : ∀ h : ℤ, |h| ≤ (n:ℤ) → ∀ l u : ℕ, n ≤ 2*l → u ≤ n →
      ∀ α : ℝ, ‖∑ z ∈ Icc l u, (Crown.compare n h z:ℂ)*wave α z‖ * (level n)^30 ≤ n)
    (hyn : 2*Y n < n) (hd : D ≤ n) :
    ∑ d ∈ W n, (corr (J n D) (band n) (shifted n D) pw d - model n D d)^2 ≤ vol n 100 := by
  have limits (x : ℕ) (hx : x ∈ band n) : 1 ≤ x ∧ x ≤ n := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hx
    unfold AsymG.lo at h₁
    unfold hiB at h₂
    omega
  have sub : J n D ⊆ band n :=
    Icc_subset_Icc (le_refl _) (Nat.sub_le _ _)
  have one (h : ℤ) (hh : |h| ≤ (n:ℤ)) (u : ℕ) (hu : u ≤ hiB n)
      (S : Finset ℕ) (hs : S ⊆ band n) (f : ℕ → ℝ) (hf : ∀ x ∈ S, |f x| ≤ log n) :
      ∑ d ∈ W n, (corr (Icc (AsymG.lo n) u) S (Crown.compare n h) f d)^2 ≤ vol n 108 := by
    have un : u ≤ n := by unfold hiB at hu; omega
    have fl := hb h hh (AsymG.lo n) u (by unfold AsymG.lo; omega) un
    have bnd := bridge (Icc (AsymG.lo n) u) S (n := n)
      (fun _ hx => (mem_Icc.mp hx).2.trans un) (fun x hx => (limits x (hs hx)).2)
      (Crown.compare n h) f (z n 70) (by
        intro a
        refine le_trans ?_ (g.zm (show 70 ≤ 16*30 by decide))
        rw [g.zz, pow_mul, ← g.logeq]
        have hp : 0 < log n := by rw [g.logeq]; exact pow_pos g.tp _
        exact (le_div_iff₀ (pow_pos hp _)).mpr (fl a))
    exact bnd.trans ((mul_le_mul_of_nonneg_left (weightSum hs f hf) (sq_nonneg _)).trans_eq
      (weightNum g))
  let P := corr (J n D) (band n) (Crown.compare n D) pw
  let Q := corr (band n) (J n D) (Crown.compare n 0) (phi n D)
  have hp : ∑ d ∈ W n, (P d)^2 ≤ vol n 108 := by
    refine one D (by rw [abs_of_nonneg (by positivity : (0:ℤ) ≤ D)]; omega) _ (Nat.sub_le _ D) _ (Subset.refl _) pw ?_
    intro x hx
    obtain ⟨hl,hu⟩ := limits x hx
    have lx := log_nonneg (show (1:ℝ) ≤ x by exact_mod_cast hl)
    have ux := log_le_log (show (0:ℝ) < x by exact_mod_cast (show 0 < x by omega))
      (show (x:ℝ) ≤ n by exact_mod_cast hu)
    unfold pw
    split
    · rwa [abs_of_nonneg lx]
    · rw [abs_zero]; exact lx.trans ux
  have hq : ∑ d ∈ W n, (Q (-d))^2 ≤ vol n 108 := by
    have eq : (∑ d ∈ W n, (Q (-d))^2) = ∑ d ∈ W n, (Q d)^2 := by
      have negW (d : ℤ) (hd : d ∈ W n) : -d ∈ W n := by
        simp only [W, mem_Icc] at hd ⊢
        omega
      exact sum_nbij' Neg.neg Neg.neg negW negW (fun d _ => neg_neg d)
        (fun d _ => neg_neg d) (fun _ _ => rfl)
    rw [eq]
    exact one 0 (by simp) _ le_rfl _ sub (phi n D) (fun _ _ => phiBound hc)
  calc
    _ ≤ ∑ d ∈ W n, (2*(P d)^2 + 2*(Q (-d))^2) := by
      refine sum_le_sum fun d _ => ?_
      rw [← neg_sq, neg_sub, splitWeight hyn]
      change (P d + Q (-d))^2 ≤ _
      nlinarith only [sq_nonneg (P d - Q (-d))]
    _ ≤ 4 * vol n 108 := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      linarith only [hp,hq]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (show 4 ≤ T n by linarith only [g.big])
      (g.vp 108).le).trans (g.vstep (by decide))

end AsymG
