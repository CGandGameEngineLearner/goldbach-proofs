import Conjectures.TriangleLogSaving.Gp01.Defs

open Finset Filter Real
open scoped Topology
namespace ConeM

private theorem layers (s : Finset ℕ) (b : ℕ) (hb : ∀ p ∈ s, p ≤ b) :
    (∑ p ∈ s, (p : ℝ)^3) =
      ∑ i ∈ range (b^3), ((s.filter fun p => i < p^3).card : ℝ) := by
  simp only [← sum_boole]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  have eq : (range (b^3)).filter (fun i => i < p^3) = range (p^3) := by
    ext i
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp fun h => h.trans_le (Nat.pow_le_pow_left (hb p hp) _)
  rw [sum_boole, eq, card_range, Nat.cast_pow]

private theorem weighted (a b : ℕ) (w e : ℝ)
    (hf : ∀ i j : ℕ, Ioc i j ⊆ Ioc a b → Fine w (Ioc i j) e) :
    |(∑ p ∈ (Ioc a b).filter Nat.Prime, (p : ℝ)^3) * w -
      ∑ p ∈ Ioc a b, (p : ℝ)^3| ≤ (b : ℝ)^3 * e := by
  rw [layers _ b (fun _ hp => (mem_Ioc.mp (mem_filter.mp hp).1).2),
    layers (Ioc a b) b (fun _ hp => (mem_Ioc.mp hp).2), sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range (b^3), e := by
      refine sum_le_sum fun i _ => ?_
      have eq : (Ioc a b).filter (fun p => i < p^3) =
          Ioc (max a (Nat.nthRoot 3 i)) b := by
        ext p
        simp only [mem_filter, mem_Ioc, max_lt_iff, Nat.nthRoot_lt_iff (by decide : 3 ≠ 0)]
        tauto
      have hs := hf (max a (Nat.nthRoot 3 i)) b (by rw [← eq]; exact filter_subset _ _)
      rw [filter_comm, eq]
      exact hs
    _ = _ := by simp

private theorem allCubes (a b : ℕ) (hab : a ≤ b) :
    (∑ p ∈ Ioc a b, (p : ℝ)^3) =
      ((b : ℝ) * (b+1))^2 / 4 - ((a : ℝ) * (a+1))^2 / 4 := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [← insert_Ioc_right_eq_Ioc_add_one hab, sum_insert (by simp), ih]
    push_cast
    ring

private theorem endLimit (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun x : ℕ => (((cut a x : ℝ) * (cut a x + 1))^2 / 4) / (x:ℝ)^2)
      atTop (𝓝 (a^2/4)) := by
  have hs : Tendsto (fun x : ℕ => Real.sqrt x) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun x : ℕ => (cut a x : ℝ) / Real.sqrt x)
      atTop (𝓝 (Real.sqrt a)) := by
    simpa only [cut, Real.sqrt_mul ha, Function.comp_def] using
      (tendsto_nat_floor_mul_div_atTop (Real.sqrt_nonneg a)).comp hs
  have hu := ((ht.mul (ht.add (tendsto_inv_atTop_zero.comp hs))).pow 2).div_const 4
  rw [add_zero, ← sq, Real.sq_sqrt ha] at hu
  refine hu.congr' (Eventually.of_forall fun x => ?_)
  change (((cut a x : ℝ) / √x) * ((cut a x : ℝ) / √x + (√x)⁻¹))^2 / 4 = _
  rw [← one_div, ← add_div, div_mul_div_comm, Real.mul_self_sqrt (by positivity), div_pow]
  ring

theorem cube (c d : ℝ) (hc : 1/4 ≤ c) (h : c < d) (hd : d ≤ 1)
    (fine : ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℕ in atTop, ∀ i j : ℕ,
      Ioc i j ⊆ slab c d x → Fine (Real.log x / 2) (Ioc i j) (δ * Real.sqrt x)) :
    Tendsto (fun x : ℕ => (∑ p ∈ (slab c d x).filter Nat.Prime, (p:ℝ)^3) *
      (Real.log x / 2) / (x:ℝ)^2) atTop (𝓝 ((d^2-c^2)/4)) := by
  have hc0 : 0 ≤ c := by linarith
  have hd0 := hc0.trans h.le
  have ht : Tendsto (fun x : ℕ => (∑ p ∈ slab c d x, (p:ℝ)^3) / (x:ℝ)^2)
      atTop (𝓝 ((d^2-c^2)/4)) := by
    rw [sub_div]
    refine ((endLimit d hd0).sub (endLimit c hc0)).congr' (Eventually.of_forall fun x => ?_)
    have hab : cut c x ≤ cut d x := Nat.floor_mono
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h.le (by positivity)))
    simp only [slab, allCubes _ _ hab, sub_div]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [fine (ε/2) (half_pos hε), Metric.tendsto_nhds.mp ht (ε/2) (half_pos hε),
    eventually_gt_atTop 0] with x hf ht' hx
  refine lt_of_le_of_lt (dist_triangle _ ((∑ p ∈ slab c d x, (p:ℝ)^3) / (x:ℝ)^2) _) ?_
  refine lt_of_lt_of_eq (add_lt_add_of_le_of_lt ?_ ht') (add_halves ε)
  have hb : (cut d x : ℝ) ≤ √x :=
    (Nat.floor_le (Real.sqrt_nonneg _)).trans (Real.sqrt_le_sqrt
      (mul_le_of_le_one_left (by positivity) hd))
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ (x:ℝ)^2),
    div_le_iff₀ (by positivity)]
  refine (weighted _ _ _ _ hf).trans ?_
  calc
    _ ≤ (√x)^3 * (ε/2 * √x) := by gcongr
    _ = ε/2 * (x:ℝ)^2 := by
      calc
        _ = ε/2 * ((√x)^2)^2 := by ring
        _ = _ := by rw [Real.sq_sqrt (by positivity)]

end ConeM
