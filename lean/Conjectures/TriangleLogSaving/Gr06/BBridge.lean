import Conjectures.TriangleLogSaving.Gr05.Gather
import Conjectures.TriangleLogSaving.Dc04.Fourier

-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 Bridge with its original credits.
-- Orthogonality and the finite Fourier estimate adapted from our DC04 Fourier and GR05 SquareAux.
open Finset Filter Real
open scoped BigOperators Classical Topology ComplexConjugate
noncomputable section
namespace EngineV
open Crown DR

private theorem epow (x : ℝ) (n : ℕ) : e (x*n) = e x ^ n := by
  unfold e
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring1

private theorem orth {M x y : ℕ} (hm : 0 < M) (hx : x < M) (hy : y < M) :
    (∑ j ∈ range M, e ((j:ℝ)/M*x) * conj (e ((j:ℝ)/M*y))) =
      if x = y then (M:ℂ) else 0 := by
  let a := (1:ℝ)/M
  have ha : a*M = 1 := one_div_mul_cancel (by positivity)
  have root : IsPrimitiveRoot (e a) M := by
    convert Complex.isPrimitiveRoot_exp M hm.ne' using 1
    unfold e a
    push_cast
    congr 1
    ring1
  have sub (b c : ℝ) : e (b-c) = e b * conj (e c) := by
    rw [sub_eq_add_neg, e_add, e_neg, Complex.star_def]
  rw [sum_congr (s₂ := range M) (g := fun j : ℕ => e (a*x-a*y)^j) rfl (by
    intro j _
    rw [← epow, ← sub]
    unfold a
    congr 1
    ring1)]
  split
  next h => simp [h, e]
  next h =>
    have ne : e (a*x-a*y) ≠ 1 := by
      intro he
      apply h
      apply root.pow_inj hx hy
      rw [← epow, ← epow]
      calc
        _ = e (a*x-a*y + a*y) := by rw [sub_add_cancel]
        _ = _ := by rw [e_add, he, one_mul]
    rw [geom_sum_eq ne, ← epow, mul_comm, mul_sub, ← mul_assoc, ← mul_assoc,
      mul_comm (M:ℝ), ha, one_mul, one_mul, sub, e_nat, e_nat, map_one]
    simp

private def trig (M : ℕ) (s : Finset ℕ) (f : ℕ → ℝ) (a : ℝ) (j : ℕ) :=
  ∑ x ∈ s, (f x : ℂ) * e ((j:ℝ)/M*(a*x))

private lemma trigSq {N d : ℕ} (hn : 1 ≤ N) (hd : 1 ≤ d)
    {a : ℤ} (ha : a ≠ 0) (haa : |a| ≤ 20)
    {s : Finset ℕ} (hs : ∀ i ∈ s, i < N/d+1)
    {f : ℕ → ℝ} (hf : ∀ i ∈ s, |f i| ≤ 1) :
    (∑ j ∈ range (100*N), ‖trig (100*N) s f (-(d:ℝ)*a) j‖^2) ≤
      ((100*N : ℕ):ℝ) * ((N/d+1 : ℕ):ℝ) := by
  let M := 100*N
  have hm : 0 < M := by unfold M; omega
  let u (x : ℕ) := (20*(N:ℤ)-d*a*x).toNat
  have hu (x : ℕ) (hx : x ∈ s) : (u x : ℤ) = 20*(N:ℤ)-d*a*x ∧ u x < M := by
    have dx : (d:ℤ)*x ≤ N := by
      have hdx := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp
        (Nat.lt_succ_iff.mp (hs x hx))
      rw [Nat.mul_comm] at hdx
      exact_mod_cast hdx
    have h : |(d:ℤ)*a*x| ≤ 20*N := by
      rw [mul_comm (d:ℤ), mul_assoc, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d:ℤ)*x)]
      exact mul_le_mul haa dx (by positivity) (by norm_num)
    obtain ⟨_,_⟩ := abs_le.mp h
    unfold u M
    omega
  have eq : (∑ j ∈ range M, ‖trig M s f (-(d:ℝ)*a) j‖^2) =
      (M:ℝ) * ∑ x ∈ s, (f x)^2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_pow, trig, map_sum, map_mul, Complex.conj_ofReal]
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_comm, sum_eq_single_of_mem x hx]
    · simp_rw [show ∀ j : ℕ, (f x : ℂ)*e ((j:ℝ)/M*(-(d:ℝ)*a*x)) *
          (f x * conj (e ((j:ℝ)/M*(-(d:ℝ)*a*x))) ) =
          (f x : ℂ)^2 from by
            intro j
            rw [mul_mul_mul_comm, Complex.mul_conj]
            simp [Complex.normSq_eq_norm_sq, norm_e, sq]]
      simp [mul_comm]
    · intro y hy hne
      have ne : u y ≠ u x := by
        intro h
        have hxy := (hu y hy).1.symm.trans ((congrArg Nat.cast h).trans (hu x hx).1)
        exact hne (Int.ofNat_inj.mp (mul_left_cancel₀
          (show (d:ℤ)*a ≠ 0 by exact mul_ne_zero (by positivity) ha)
          (by omega)))
      have phase (z : ℕ) (hz : z ∈ s) : (u z:ℝ) = 20*N - d*(a:ℝ)*z := by
        exact_mod_cast (hu z hz).1
      simp_rw [show ∀ j : ℕ, (f y : ℂ)*e ((j:ℝ)/M*(-(d:ℝ)*a*y)) *
          (f x * conj (e ((j:ℝ)/M*(-(d:ℝ)*a*x))) ) =
          ((f y : ℂ)*f x)*(e ((j:ℝ)/M*u y)*conj (e ((j:ℝ)/M*u x))) from by
            intro j
            rw [mul_mul_mul_comm, phase y hy, phase x hx, ← Complex.star_def,
              ← e_neg, ← e_neg, ← e_add, ← e_add]
            congr 2
            ring1]
      rw [← mul_sum, orth hm (hu y hy).2 (hu x hx).2, ite_eq_right ne, mul_zero]
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _x ∈ s, (1:ℝ) := sum_le_sum fun x hx => by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hf x hx) 2
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (card_le_card (show s ⊆ range (N/d+1) from
        fun x hx => mem_range.mpr (hs x hx))).trans_eq (card_range _)

private def sig (N d M : ℕ) (c : ℤ) (j : ℕ) :=
  (∑ z ∈ strip (8*N) (15*N) d (-c), (delta N z:ℂ)*wave ((j:ℝ)/M) z) *
    e (-((j:ℝ)/M*c))

private lemma recover {N d : ℕ} (hn : 1 ≤ N) (c a b : ℤ) (x y : ℕ)
    (hr : c + (d:ℤ)*(a*x+b*y) ∈ Set.Icc (8*(N:ℤ)) (15*N)) :
    let M := 100*N
    (∑ j ∈ range M, sig N d M c j * e ((j:ℝ)/M*(-(d:ℝ)*a*x)) *
      e ((j:ℝ)/M*(-(d:ℝ)*b*y))) =
    (M:ℂ) * delta N (c + (d:ℤ)*(a*x+b*y)).toNat := by
  intro M
  let w := (c + (d:ℤ)*(a*x+b*y)).toNat
  obtain ⟨hl,hu⟩ := hr
  have hw : (w:ℤ) = c + (d:ℤ)*(a*x+b*y) := by unfold w; omega
  have hw' : (w:ℝ) = c + (d:ℝ)*(a*x+b*y) := by exact_mod_cast hw
  have hwm : w < M := by unfold M; omega
  have hmem : w ∈ strip (8*N) (15*N) d (-c) := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, a*x+b*y, ?_⟩
    rw [hw]
    ring1
  simp only [sig, sum_mul]
  rw [sum_comm]
  have aux (z j : ℕ) :
      (delta N z:ℂ)*wave ((j:ℝ)/M) z * e (-((j:ℝ)/M*c)) *
        e ((j:ℝ)/M*(-(d:ℝ)*a*x)) * e ((j:ℝ)/M*(-(d:ℝ)*b*y)) =
      (delta N z:ℂ)*(e ((j:ℝ)/M*z)*conj (e ((j:ℝ)/M*w))) := by
    change (delta N z:ℂ)*e ((j:ℝ)/M*z) * _ * _ * _ = _
    rw [← Complex.star_def, ← e_neg, hw', mul_assoc, mul_assoc, mul_assoc,
      ← e_add, ← e_add, ← e_add, ← e_add]
    congr 2
    ring1
  simp_rw [aux, ← mul_sum]
  rw [sum_eq_single_of_mem w hmem]
  · rw [orth (by omega) hwm hwm, ite_eq_left rfl, mul_comm]
  · intro z hz hne
    have hz' := mem_Icc.mp (mem_filter.mp hz).1
    rw [orth (by omega) (by unfold M; omega) hwm, ite_eq_right hne, mul_zero]

theorem bridge {N d : ℕ} (hn : 1 ≤ N) (hd : 1 ≤ d) (hd' : d ≤ N)
    (err : ℝ) (he : 0 ≤ err)
    (bound : ∀ (b : ℤ) (α : ℝ), ‖∑ z ∈ strip (8*N) (15*N) d b, (delta N z:ℂ)*wave α z‖ ≤ err)
    (a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (haa : |a| ≤ 20) (hbb : |b| ≤ 20)
    (s t : Finset ℕ) (hs : ∀ i ∈ s, i < N/d+1) (ht : ∀ j ∈ t, j < N/d+1)
    (rangeZ : ∀ i ∈ s, ∀ j ∈ t, c + (d:ℤ)*(a*i+b*j) ∈ Set.Icc (8*(N:ℤ)) (15*N))
    (f g : ℕ → ℝ) (hf : ∀ i ∈ s, |f i| ≤ 1) (hg : ∀ j ∈ t, |g j| ≤ 1) :
    |∑ i ∈ s, ∑ j ∈ t, delta N (c + (d:ℤ)*(a*i+b*j)).toNat * f i * g j| ≤
       10*((N:ℝ)/d)*err := by
  let M := 100*N
  let F := trig M s f (-(d:ℝ)*a)
  let G := trig M t g (-(d:ℝ)*b)
  have hM : (0:ℝ) < M := by unfold M; positivity
  have inv : (∑ j ∈ range M, sig N d M c j * (F j * G j)) =
      (M:ℂ) * ↑(∑ i ∈ s, ∑ j ∈ t, delta N (c + (d:ℤ)*(a*i+b*j)).toNat * f i * g j) := by
    conv_rhs => rw [sum_comm]
    simp only [F, G, trig, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y hy => ?_
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    simp_rw [show ∀ j : ℕ, sig N d M c j *
        ((f x:ℂ)*e ((j:ℝ)/M*(-(d:ℝ)*a*x))*((g y:ℂ)*e ((j:ℝ)/M*(-(d:ℝ)*b*y)))) =
        ((f x:ℂ)*g y)*(sig N d M c j * e ((j:ℝ)/M*(-(d:ℝ)*a*x)) *
          e ((j:ℝ)/M*(-(d:ℝ)*b*y))) from by intro; ring1]
    rw [← mul_sum, recover hn c a b x y (rangeZ x hx y hy)]
    ring1
  have hFG : (∑ j ∈ range M, ‖F j * G j‖) ≤ (M:ℝ) * ((N/d+1 : ℕ):ℝ) := by
    have hle : (∑ j ∈ range M, ‖F j * G j‖) ≤ ∑ j ∈ range M,
        (‖F j‖^2 + ‖G j‖^2)/2 := by
      refine sum_le_sum fun j _ => ?_
      rw [norm_mul]
      nlinarith [sq_nonneg (‖F j‖ - ‖G j‖)]
    rw [← sum_div, sum_add_distrib] at hle
    refine hle.trans ?_
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by
      rw [mul_two]
      exact add_le_add (trigSq hn hd ha haa hs hf) (trigSq hn hd hb hbb ht hg))
  have size : ((N/d+1 : ℕ):ℝ) ≤ 10*((N:ℝ)/d) := by
    rw [Nat.cast_add, Nat.cast_one]
    have h1 : (1:ℝ) ≤ (N:ℝ)/d := (one_le_div (by positivity)).mpr (by exact_mod_cast hd')
    linarith [show ((N/d : ℕ):ℝ) ≤ (N:ℝ)/d from Nat.cast_div_le]
  apply le_of_mul_le_mul_left _ hM
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← Complex.norm_natCast M, ← norm_mul, ← inv]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range M, err * ‖F j * G j‖ := sum_le_sum fun j _ => by
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [sig, norm_mul, norm_e, mul_one]
      exact bound _ _
    _ ≤ _ := by
      rw [← mul_sum, Complex.norm_natCast]
      refine (mul_le_mul_of_nonneg_left (hFG.trans
        (mul_le_mul_of_nonneg_left size hM.le)) he).trans_eq ?_
      ring1

end EngineV
