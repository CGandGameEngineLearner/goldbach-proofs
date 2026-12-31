import Conjectures.TriangleLogSaving.Dc04.Factors
import Conjectures.TriangleLogSaving.Dc04.AP

open Finset
open scoped Classical
noncomputable section
namespace DR

private theorem apCollect (k : ℕ) {ι : Type} (S : Finset ι) (f : ι → ℝ)
    {T B : ℕ} (hb : Scale T B) {d : ℕ} (hc : S.card ≤ T^k)
    (hf : ∀ i ∈ S, |f i| * (T:ℝ)^(d+k) ≤ B) :
    |∑ i ∈ S, f i| * (T:ℝ)^d ≤ B := by
  have ht := hb.pos
  have hr : 0 < (T:ℝ) := by exact_mod_cast ht
  have hp : 0 < (T:ℝ)^k := pow_pos hr k
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [mul_assoc, ← pow_add]
  calc
    _ ≤ (∑ i ∈ S, |f i|) * (T:ℝ)^(d+k) :=
      mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (pow_nonneg (Nat.cast_nonneg T) _)
    _ ≤ ∑ _i ∈ S, (B:ℝ) := by rw [sum_mul]; exact sum_le_sum hf
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (Nat.cast_nonneg B)

private theorem apOne {T B : ℕ} (hb : Scale T B) (hap : AP T B) (p n l u : ℕ)
    (hp : p.Prime) (hP : T^400 < p) (hl : l ≤ u) (hu : u ≤ B) (hn : p*u ≤ n)
    {s : Finset ℕ} (hs : s ∈ mods (T^400)) :
    |(∑ q ∈ Ico l u, wt q * term s (n-p*q)) -
      ((u-l:ℕ):ℝ) * shift s n| * (T:ℝ)^3600 ≤ B := by
  let b := prodP s
  let c (a : ℕ) := term s (n+b-(p*a) % b)
  let W (a : ℕ) := ∑ q ∈ (Ico l u).filter (fun q => q % b = a), wt q
  let V (a : ℕ) := if a.Coprime b then ((u-l:ℕ):ℝ)/b.totient else 0
  have hb' : 0 < b := prodP_pos hs
  have hcop := (Nat.coprime_of_lt_prime hb'.ne' ((prodP_le hs).trans_lt hP) hp).symm
  have hw : (∑ q ∈ Ico l u, wt q * term s (n-p*q)) = ∑ a ∈ range b, W a * c a := by
    rw [← sum_fiberwise_of_maps_to (g := fun q => q % b) (t := range b)
      (fun q _ => mem_range.mpr (Nat.mod_lt q hb'))]
    apply sum_congr rfl
    intro a _
    unfold W
    rw [sum_mul]
    apply sum_congr rfl
    intro q hq
    obtain ⟨hqu,rfl⟩ := mem_filter.mp hq
    apply congrArg (wt q * ·)
    apply term_congr hs
    have hsub := (Nat.mul_le_mul_left p (mem_Ico.mp hqu).2.le).trans hn
    have hsub' : (p * (q % b)) % b ≤ n+b := by have := Nat.mod_lt (p*(q % b)) hb'; omega
    apply (ZMod.natCast_eq_natCast_iff _ _ b).mp
    rw [Nat.cast_sub hsub, Nat.cast_sub hsub', Nat.cast_add, ZMod.natCast_self, add_zero,
      ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_mod]
  have hv : (∑ a ∈ range b, V a * c a) = ((u-l:ℕ):ℝ)*shift s n := by
    have hφ := Nat.totient_pos.mpr hb'
    simp only [V, ite_mul, zero_mul, ← sum_filter, ← mul_sum]
    rw [show (∑ a ∈ (range b).filter (fun a => a.Coprime b), c a) =
      (b.totient:ℝ)*shift s n from factor_avg hs n p hcop]
    field_simp
  rw [hw, ← hv, ← sum_sub_distrib]
  apply apCollect 400 _ _ hb (by rw [card_range]; exact prodP_le hs)
  intro a ha
  have h := hap b a l u hb' (prodP_le hs) hl hu
  rw [Nat.mod_eq_of_lt (mem_range.mp ha)] at h
  rw [← sub_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _)
    (show |c a| ≤ 1 from term_bound hs _)) (pow_nonneg (Nat.cast_nonneg T) _)).trans h

theorem principal {T B : ℕ} (hb : Scale T B) (hap : AP T B) (p n l u : ℕ)
    (hp : p.Prime) (hP : T^400 < p) (hl : l ≤ u) (hu : u ≤ B) (hn : p*u ≤ n) :
    |(∑ q ∈ Ico l u, wt q * approx (T^400) (n-p*q)) -
      ((u-l:ℕ):ℝ) * series (T^400) n| * (T:ℝ)^20 ≤ B := by
  simp only [approx, series, mul_sum]
  rw [sum_comm, ← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hb.one (by decide : 20 ≤ 3200)) (abs_nonneg _)).trans
  exact apCollect 400 _ _ hb (mods_card _) fun _ hs => apOne hb hap p n l u hp hP hl hu hn hs

end DR
