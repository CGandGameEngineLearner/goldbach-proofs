import Conjectures.TriangleLogSaving.Eg05.UnitWave

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05.Fourier

variable {k L : ℕ} [NeZero k] [NeZero L]

lemma reduce_zero (t : ZMod (k*L)) : reduce t = 0 ↔ (k:ZMod (k*L))*t = 0 := by
  rw [← ZMod.natCast_zmod_val t,reduce,map_natCast,← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff,ZMod.natCast_eq_zero_iff]
  exact (Nat.mul_dvd_mul_iff_left (NeZero.pos k)).symm

lemma ord_reduce (t : ZMod (k*L)) :
    addOrderOf (reduce t) = addOrderOf t / (addOrderOf t).gcd k := by
  rw [← addOrderOf_nsmul,nsmul_eq_mul]
  have ho (q : ℕ) : addOrderOf (reduce t) ∣ q ↔ addOrderOf ((k:ZMod (k*L))*t) ∣ q := by
    have he : reduce ((q:ZMod (k*L))*t) = (q:ZMod L)*reduce t := by
      rw [reduce,reduce,map_mul,map_natCast]
    rw [order_test,order_test,← he,reduce_zero,mul_left_comm]
  exact Nat.dvd_antisymm ((ho _).mpr (dvd_refl _)) ((ho _).mp (dvd_refl _))

lemma reduce_order_dvd (t : ZMod (k*L)) : addOrderOf (reduce t) ∣ addOrderOf t := by
  rw [ord_reduce]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

lemma reduce_order_le (t : ZMod (k*L)) : addOrderOf t ≤ k*addOrderOf (reduce t) := by
  rw [ord_reduce,mul_comm k (_/_)]
  exact le_trans (Nat.div_mul_cancel (Nat.gcd_dvd_left (addOrderOf t) k)).symm.le
    (Nat.mul_le_mul_left _ (Nat.gcd_le_right _ (NeZero.pos _)))

def cover (u : ZMod L) (r : ZMod k) : ZMod (k*L) := (u.val:ZMod (k*L)) + r.val*L

omit [NeZero k] in
@[simp] lemma reduce_cover (u : ZMod L) (r : ZMod k) : reduce (cover u r) = u := by
  rw [reduce,cover,map_add,map_natCast,map_mul,map_natCast,map_natCast,
    ZMod.natCast_zmod_val,ZMod.natCast_self,mul_zero,add_zero]

lemma cover_inj (u : ZMod L) : Function.Injective (cover u (k:=k)) := by
  intro r s e
  have he : (↑(r.val*L:ℕ):ZMod (k*L)) = ↑(s.val*L:ℕ) := by
    rw [Nat.cast_mul,Nat.cast_mul]
    exact add_left_cancel e
  have hl := NeZero.pos L
  have h' := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right r.val_lt hl),
    ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right s.val_lt hl)] at h'
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_right hl h')

lemma cover_bound (u : ZMod L) (r : ZMod k) :
    addOrderOf (cover u r) ≤ k*addOrderOf u := by
  simpa only [reduce_cover] using reduce_order_le (cover u r)

lemma cover_wave (u : ZMod L) (r : ZMod k) (z : ℤ) :
    wave (cover u r) z = wave (u.val:ZMod (k*L)) z * wave r z := by
  rw [cover,add_wave]
  have he : wave ((↑r.val:ZMod (k*L))*(L:ZMod (k*L))) z = wave r z := by
    have h1 : ((z*((r.val:ℤ)*L):ℤ):ZMod (k*L)) =
        (z:ZMod (k*L))*((r.val:ZMod (k*L))*(L:ZMod (k*L))) := by push_cast <;> rfl
    have h2 : ((z*(r.val:ℤ):ℤ):ZMod k) = (z:ZMod k)*r := by
      rw [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
    rw [wave,wave,← h1,← h2,ZMod.stdAddChar_coe,ZMod.stdAddChar_coe]
    congr 1
    push_cast
    have h1 : (k:ℂ) ≠ 0 := NeZero.ne _
    have h2 : (L:ℂ) ≠ 0 := NeZero.ne _
    field_simp
  rw [he]

lemma cover_average (u : ZMod L) (z y : ℤ) :
    (∑ r : ZMod k, wave (cover u r + (y:ZMod (k*L))) z)/(k:ℂ) =
      if (k:ℤ) ∣ z then wave (u+(y:ZMod L)) (z/k) else 0 := by
  have h0 : (∑ r : ZMod k, wave r z)/(k:ℂ) = if (k:ℤ) ∣ z then 1 else 0 := by
    simpa only [Fintype.expect_eq_sum_div_card,ZMod.card,ZMod.intCast_zmod_eq_zero_iff_dvd]
      using (avg_wave (L:=k) z)
  simp_rw [add_wave,cover_wave]
  rw [← sum_mul,← mul_sum,mul_div_right_comm,mul_div_assoc,h0]
  split
  · rename_i h
    have he : reduce ((u.val:ZMod (k*L))+(y:ZMod (k*L))) = u+(y:ZMod L) := by
      rw [reduce,map_add,map_natCast,map_intCast,ZMod.natCast_zmod_val]
    rw [mul_one,← add_wave,← add_wave,← he,reduce_wave,Int.mul_ediv_cancel' h]
  · rw [mul_zero,zero_mul]

lemma amp_cover (hk : k.Prime) (u : ZMod L) :
    ∑ r : ZMod k, amplitude (cover u r) ≤ 3 * amplitude u := by
  let good (r : ZMod k) := (addOrderOf (cover u r)).Coprime k
  let S := univ.filter good
  have hs : S.card ≤ 1 := by
    rw [card_le_one]
    intro r hr s hs
    have hd := order_diff (u:=cover u r) (v:=cover u s) (dvd_refl _) (dvd_refl _)
    have hc : (addOrderOf (cover u r-cover u s)).Coprime k :=
      (Nat.Coprime.mul_left (mem_filter.mp hr).2 (mem_filter.mp hs).2).of_dvd_left hd
    have he : reduce (cover u r-cover u s) = 0 := by
      rw [reduce,map_sub,← reduce,← reduce,reduce_cover,reduce_cover,sub_self]
    exact cover_inj u (sub_eq_zero.mp (order_cancel hc ((reduce_zero _).mp he)))
  have ha := amp_pos u
  have hb : (1:ℝ) < k := by exact_mod_cast hk.one_lt
  have hp : 0 < (k:ℝ)-1 := by linarith only [hb]
  have hu (r : ZMod k) : amplitude (cover u r) ≤
      (if good r then amplitude u else 0) + amplitude u / ((k:ℝ)-1) := by
    split
    · have hd := amp_monotone (reduce_order_dvd (cover u r))
      rw [reduce_cover] at hd
      exact hd.trans (le_add_of_nonneg_right (by positivity))
    · rename_i hn
      have h1 : k ∣ addOrderOf (cover u r) :=
        by_contra fun h => hn (hk.coprime_iff_not_dvd.mpr h).symm
      have h2 := ord_reduce (cover u r)
      rw [reduce_cover,Nat.gcd_eq_right h1] at h2
      have h3 : addOrderOf u * k = addOrderOf (cover u r) :=
        by rw [h2,Nat.div_mul_cancel h1]
      have h4 : (↑(addOrderOf u).totient:ℝ)*((k:ℝ)-1) ≤ (↑(addOrderOf (cover u r)).totient:ℝ) := by
        have h5 := Nat.totient_super_multiplicative (addOrderOf u) k
        rw [h3,Nat.totient_prime hk] at h5
        have hh : (↑(k-1:ℕ):ℝ) = k-1 := by rw [Nat.cast_sub hk.one_le,Nat.cast_one]
        rw [← hh]
        exact_mod_cast h5
      rw [zero_add,amplitude,amplitude,div_div]
      have h6 := Nat.totient_pos.mpr (addOrderOf_pos u)
      exact one_div_le_one_div_of_le (by positivity) h4
  apply le_trans (sum_le_sum fun r _ => hu r)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    card_univ,ZMod.card]
  have h1 := mul_le_mul_of_nonneg_right (by exact_mod_cast hs : (S.card:ℝ) ≤ 1) ha.le
  have h2 : (k:ℝ)*(amplitude u/((k:ℝ)-1)) ≤ 2 * amplitude u := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_right (by exact_mod_cast hk.two_le : (2:ℝ) ≤ k) ha.le]
  exact (add_le_add h1 h2).trans_eq (by ring)

end EG05.Fourier
end
