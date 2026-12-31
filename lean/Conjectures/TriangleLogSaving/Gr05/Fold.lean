import Conjectures.TriangleLogSaving.Gr05.AP

open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Crown

theorem box_size {l h N d b : ℕ} (hh : h ≤ 15*N) (hd : 0 < d) (hN : d ≤ N) : ((box l h d b).card:ℝ) ≤ 20*N/(d:ℝ) := by
  have hc : (box l h d b).card ≤ (range (h/d+1)).card := by
    apply card_le_card_of_injOn (fun z => z/d)
    · intro z hz
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (inBox.mp hz).1).2))
    · intro z hz y hy he
      change z/d = y/d at he
      have hm : z % d = y % d := (inBox.mp hz).2.trans (inBox.mp hy).2.symm
      calc z = z % d + d*(z/d) := (Nat.mod_add_div z d).symm
           _ = y := by rw [he, hm, Nat.mod_add_div]
  rw [card_range] at hc
  apply (le_div_iff₀ (by positivity)).mpr
  have h' := Nat.div_mul_le_self h d
  exact_mod_cast (Nat.mul_le_mul_right d hc).trans (show (h/d+1)*d ≤ 20*N by
    rw [Nat.add_mul, one_mul]; omega)

private theorem foldPhase {α β : ℝ} {q : ℕ} (hq : 0 < q) (a : ℤ)
    (he : α = β + (a:ℝ)/q) {z t : ℕ} (hz : z ≡ t [MOD q]) :
    wave α z = wave ((a:ℝ)/q) t * wave β z := by
  obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd.mp hz.symm
  have h : (z:ℝ) - t = q * (k:ℝ) := by exact_mod_cast hk
  have hp : (q:ℝ) ≠ 0 := by positivity
  have e : α*z = (a:ℝ)/q*t + β*z + ((a*k:ℤ):ℝ) := by
    rw [he, Int.cast_mul]
    field_simp
    linear_combination (a:ℝ) * h
  unfold wave
  rw [e, ← Complex.exp_add]
  conv_rhs => rw [← mul_one (Complex.exp _), ← Complex.exp_int_mul_two_pi_mul_I (a*k), ← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  ring

theorem fold {l h d q b : ℕ} (hd : 0 < d) (hq : 0 < q) (f : ℕ → ℂ) (α β : ℝ) (a : ℤ)
    (he : α = β + (a:ℝ)/q) :
    let m := d*q
    let J := (range m).filter (fun t => t % d = b % d)
    J.card = q ∧
    ‖∑ z ∈ box l h d b, f z * wave α z‖ ≤ ∑ t ∈ J, ‖∑ z ∈ box l h m t, f z * wave β z‖ := by
  intro m J
  have hm : 0 < m := Nat.mul_pos hd hq
  constructor
  · rw [← card_range q]
    refine card_bij (fun z _ => z/d) ?_ ?_ ?_
    · intro z hz
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (by
        rw [Nat.mul_comm q]; exact mem_range.mp (mem_filter.mp hz).1))
    · intro z hz y hy heq
      have eq := (mem_filter.mp hz).2.trans (mem_filter.mp hy).2.symm
      calc z = z % d + d*(z/d) := (Nat.mod_add_div z d).symm
           _ = y := by rw [heq, eq, Nat.mod_add_div]
    · intro i hi
      have hl := Nat.mul_le_mul_left d (Nat.succ_le_of_lt (mem_range.mp hi))
      rw [Nat.mul_succ] at hl
      refine ⟨b % d + d*i, mem_filter.mpr ⟨mem_range.mpr (by
        unfold m; have := Nat.mod_lt b hd; omega), by simp⟩, ?_⟩
      rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt (Nat.mod_lt b hd), zero_add]
  have maps : ∀ z ∈ box l h d b, z % m ∈ J := by
    intro z hz
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt z hm),
      (Nat.mod_mod_of_dvd z (show d ∣ m from dvd_mul_right d q)).trans (mem_filter.mp hz).2⟩
  rw [← sum_fiberwise_of_maps_to maps]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun t ht => le_of_eq ?_
  have et : (box l h d b).filter (fun z => z % m = t) = box l h m t := by
    ext z
    rw [mem_filter, inBox, inBox]
    have ht' := Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ht).1)
    change (_ ∧ _) ∧ z % m = t ↔ _ ∧ z % m = t % m
    rw [ht']
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,
      ((show z ≡ t [MOD m] by change z % m = t % m; rw [ht']; exact h.2).of_dvd
        (dvd_mul_right d q)).trans (mem_filter.mp ht).2⟩,h.2⟩⟩
  rw [et]
  have eq : (∑ z ∈ box l h m t, f z * wave α z) =
      wave ((a:ℝ)/q) t * ∑ z ∈ box l h m t, f z * wave β z := by
    rw [mul_sum]
    refine sum_congr rfl fun z hz => ?_
    rw [foldPhase hq a he ((inBox.mp hz).2.of_dvd (dvd_mul_left q d)), mul_left_comm]
  rw [eq, norm_mul, show ‖wave ((a:ℝ)/q) t‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]

end Crown
