import Conjectures.TriangleLogSaving.Gr05.SquareAux

open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Crown
namespace SqAux

private def shift (h : ℤ) (z : ℕ) := ((z:ℤ)+h).toNat
private def shifts (N : ℕ) := Icc (-2*(N:ℤ)) (2*N)
private def win (N : ℕ) (h : ℤ) :=
  Icc (max (13*N) ((13:ℤ)*N-h).toNat) (min (15*N) ((15:ℤ)*N-h).toNat)

private theorem memW {N : ℕ} (hn : 0 < N) {h : ℤ} {z : ℕ} :
    z ∈ win N h ↔ z ∈ cent N ∧ shift h z ∈ cent N := by
  simp only [win, cent, mem_Icc, shift]
  omega

private theorem changeSum {N : ℕ} (hn : 0 < N) (f : ℕ → ℕ → ℝ) :
    (∑ z ∈ cent N, ∑ w ∈ cent N, f z w) =
    ∑ h ∈ shifts N, ∑ z ∈ win N h, f z (shift h z) := by
  rw [← sum_product', sum_sigma']
  refine sum_nbij' (fun p => ⟨(p.2:ℤ)-p.1,p.1⟩) (fun p => (p.2,shift p.1 p.2))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨z,w⟩ ha
    simp only [mem_product, cent, mem_Icc] at ha
    simp only [mem_sigma, memW hn, shifts, cent, shift, mem_Icc]
    omega
  · rintro ⟨h,z⟩ ha
    exact mem_product.mpr ((memW hn).mp (mem_sigma.mp ha).2)
  · rintro ⟨z,w⟩ _
    simp [shift]
  · rintro ⟨h,z⟩ ha
    have hw := ((memW hn).mp (mem_sigma.mp ha).2).2
    simp only [cent, mem_Icc, shift] at hw
    have hh : (shift h z:ℤ)-z = h := by unfold shift; omega
    simp only [hh]
  · rintro ⟨z,w⟩ _
    simp [shift]

private def oneArm (N n : ℕ) (h : ℤ) (z : ℕ) :=
  ∑ u ∈ off N, pay N n z u * pay N n (shift h z) u

private def left (N n : ℕ) (h : ℤ) (x : ℕ) :=
  if shift h x ∈ area N then
    pw x * pw (n-x) * pw (shift h x) * pw (n-shift h x) else 0

private def right (N : ℕ) (h : ℤ) (x : ℕ) :=
  if shift h x ∈ area N then pw x * pw (shift h x) else 0

private theorem convArm {N n : ℕ} (hn : 0 < N) (h : ℤ) (z : ℕ) (hz : z ∈ win N h) :
    oneArm N n h z =
    ∑ x ∈ area N, ∑ y ∈ area N, if x+y=2*z then left N n h x*right N h y else 0 := by
  have hw := (memW hn).mp hz
  simp only [cent, mem_Icc, shift] at hw
  unfold oneArm
  rw [← sum_product', ← sum_filter]
  let s := (off N).filter fun u => hi N z u ∈ area N ∧ lo N z u ∈ area N
  rw [← sum_subset (show s ⊆ off N from filter_subset _ _) (by
    intro u hu hne
    have hno : ¬(hi N z u ∈ area N ∧ lo N z u ∈ area N) := fun h => hne (mem_filter.mpr ⟨hu,h⟩)
    rw [pay, ite_eq_right hno, zero_mul])]
  refine sum_nbij' (fun u => (hi N z u,lo N z u)) (fun p => p.1+4*N-z)
    ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [s, mem_filter, off, hi, lo, area, mem_Icc] at hu
    simp only [mem_filter, mem_product, area, mem_Icc, hi, lo]
    omega
  · rintro ⟨x,y⟩ hp
    simp only [mem_filter, mem_product, area, mem_Icc] at hp
    simp only [s, mem_filter, off, hi, lo, area, mem_Icc]
    omega
  · intro u _
    unfold hi
    omega
  · rintro ⟨x,y⟩ hp
    simp only [mem_filter, mem_product, area, mem_Icc] at hp
    apply Prod.ext <;> simp only [hi, lo] <;> omega
  · intro u hu
    have ha := (mem_filter.mp hu).2
    have hb := (mem_filter.mp hu).1
    simp only [off, mem_Icc] at hb
    have hx : hi N (shift h z) u = shift h (hi N z u) := by unfold shift hi; omega
    have hy : lo N (shift h z) u = shift h (lo N z u) := by unfold shift lo; omega
    rw [pay, ite_eq_left ha, pay, hx, hy]
    unfold left right
    split_ifs <;> first | ring1 | tauto

private theorem rearrange {N : ℕ} (hn : 0 < N) (n : ℕ) :
    (∑ u ∈ off N, ∑ v ∈ off N, (cash N * (prizes N n u v (rough N))^2 -
      prizes N n u v pw * prizes N n u v (rough N))) =
    ∑ h ∈ shifts N, ∑ z ∈ win N h, compare N h z * oneArm N n h z ^ 2 := by
  let t := off N ×ˢ off N
  let d := fun z w => (cash N*rough N z-pw z)*rough N w
  let p := fun z w u => pay N n z u * pay N n w u
  rw [← sum_product']
  calc
    _ = ∑ a ∈ t, ∑ z ∈ cent N, ∑ w ∈ cent N,
        d z w * (p z w a.1 * p z w a.2) := by
      refine sum_congr rfl fun a _ => ?_
      simp only [sq, prizes, sum_mul_sum]
      simp only [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
      unfold d p
      ring
    _ = ∑ z ∈ cent N, ∑ w ∈ cent N, d z w * (∑ u ∈ off N, p z w u)^2 := by
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [sq, sum_mul_sum, ← sum_product', mul_sum]
    _ = _ := changeSum hn _

private theorem oneShift {N n : ℕ} (hn : 23 ≤ N) (hl : 100 ≤ level N) (ht : n ∈ targ N)
    (hu : Uniform N) (h : ℤ) (hh : h ∈ shifts N) :
    (∑ z ∈ win N h, compare N h z * oneArm N n h z ^ 2) ≤
      (100*N:ℕ)*((2*level N)^4)^2*((100*N:ℕ)*((2*level N)^4)^2*((N:ℝ)/level N^30)) := by
  have hp : 0 < N := by omega
  have hlp : 0 < level N := by linarith
  have hl1 : 1 ≤ 2*level N := by linarith
  have hw (x : ℕ) (hx : x ≤ 23*N) : |pw x| ≤ 2*level N := by
    unfold pw
    split
    next hpr =>
      have h1 : (1:ℝ) ≤ x := by exact_mod_cast hpr.one_lt.le
      rw [abs_of_nonneg (log_nonneg h1)]
      calc
        _ ≤ log ((N:ℝ)^2) := log_le_log (by linarith) (by
          exact_mod_cast (hx.trans ((Nat.mul_le_mul_right N hn).trans_eq (sq N).symm)))
        _ = _ := by rw [log_pow]; norm_num [level]
    next => simp; linarith
  have hnt := (mem_Icc.mp ht).2
  have hf : ∀ x ∈ area N, |left N n h x| ≤ (2*level N)^4 := by
    intro x hx
    unfold left
    split
    next hx' =>
      have ha := (mem_Icc.mp hx).2
      have hb := (mem_Icc.mp hx').2
      simp only [abs_mul]
      convert mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul (hw x (by omega)) (hw (n-x) (by omega))
          (abs_nonneg _) (by positivity)) (abs_nonneg (pw (shift h x))))
        (abs_nonneg (pw (n-shift h x))) |>.trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (hw (shift h x) (by omega)) (by positivity))
          (hw (n-shift h x) (by omega)) (abs_nonneg _) (by positivity)) using 1
      ring
    next => rw [abs_zero]; positivity
  have hg : ∀ x ∈ area N, |right N h x| ≤ (2*level N)^4 := by
    intro x hx
    unfold right
    split
    next hx' =>
      have ha := (mem_Icc.mp hx).2
      have hb := (mem_Icc.mp hx').2
      rw [abs_mul]
      exact (mul_le_mul (hw x (by omega)) (hw (shift h x) (by omega))
        (abs_nonneg _) (by positivity)).trans ((sq _).symm.le.trans
          (pow_le_pow_right₀ hl1 (by decide : 2 ≤ 4)))
    next => rw [abs_zero]; positivity
  have hm : 0 < 100*N := by omega
  have hs : ∀ x ∈ area N, ∀ y ∈ area N, x+y < 100*N := by
    simp only [area,mem_Icc]; intros; omega
  have hz : ∀ z ∈ win N h, 2*z < 100*N := by
    intro z hzz
    have := (mem_Icc.mp ((memW hp).mp hzz).1).2
    omega
  have ha : ∀ α : ℝ, ‖∑ z ∈ win N h, (compare N h z : ℂ)*wave α z‖ ≤
      (N:ℝ)/level N^30 := by
    intro α
    apply (le_div_iff₀ (by positivity)).mpr
    exact hu h (by rw [abs_le]; simp only [shifts,mem_Icc] at hh; omega)
      _ _ (le_max_left _ _) (min_le_left _ _) α
  have ht1 := twist hm hs hz hf hg (convArm hp h) (by positivity) ha
  have ht2 := twist hm hs hz hf hg (convArm hp h) (by positivity) ht1 0
  simp only [wave, zero_mul, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one,
    ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, mul_assoc, ← sq] at ht2
  apply (le_abs_self _).trans
  simpa only [mul_assoc] using ht2

private theorem num {N : ℕ} (hn : 23 ≤ N) (hl : 100 ≤ level N) :
    ((shifts N).card:ℝ) * ((100*N:ℕ)*((2*level N)^4)^2*
      ((100*N:ℕ)*((2*level N)^4)^2*((N:ℝ)/level N^30))) ≤ (N:ℝ)^4/(level N)^7 := by
  have hlp : 0 < level N := by linarith
  have hc : ((shifts N).card:ℝ) ≤ 5*N := by
    have : (shifts N).card ≤ 5*N := by rw [shifts, Int.card_Icc]; omega
    exact_mod_cast this
  apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
  push_cast
  field_simp
  nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hl 7]

end SqAux
open SqAux

theorem square : ∀ᶠ N : ℕ in atTop, Uniform N → ∀ n ∈ targ N,
  (∑ u ∈ off N, ∑ v ∈ off N, cash N * (prizes N n u v (rough N))^2) ≤
    (∑ u ∈ off N, ∑ v ∈ off N, prizes N n u v pw * prizes N n u v (rough N)) +
    (N:ℝ)^4/(level N)^7 := by
  filter_upwards [eventually_ge_atTop 23,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 100)] with N hn hl
  intro hu n ht
  rw [← sub_le_iff_le_add', ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  rw [rearrange (by omega)]
  refine (sum_le_sum (oneShift hn hl ht hu)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact num hn hl

end Crown
