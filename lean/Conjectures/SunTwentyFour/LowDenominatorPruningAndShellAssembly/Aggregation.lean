import Mathlib
import Conjectures.Goldbach.DivisorCountSubpower
import Conjectures.SunTwentyFour.FixedNLargeSquarePartElimination

noncomputable section
open Finset SunD
open scoped ArithmeticFunction.Moebius
namespace SunLow

def modSet (Y : ℕ) := (Icc 1 Y).filter (fun d => d.Coprime L)
def invError (R : ℕ → ℝ) (d : ℕ) : ℝ :=
  (1 / (d:ℝ)) * ∑ r ∈ d.divisors, ((μ (d/r) : ℤ) : ℝ) * r * R r

lemma invBound (Y : ℕ) (R C : ℕ → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hc : ∀ d ∈ modSet Y, |C d| ≤ H) :
    |∑ d ∈ modSet Y, C d * invError R d| ≤
      H * ((∑ r ∈ modSet Y, |R r|) * logM Y 0) := by
  let F := fun r : ℕ => if r.Coprime L then |R r| else 0
  have hn (r : ℕ) : 0 ≤ F r := by unfold F; split <;> positivity
  have h := hyperbola F (mass 0) hn (mass_nn _) Y
  have ht : (∑ n ∈ Icc 1 Y, mass 0 n) ≤ logM Y 0 := moment 0 Y
  have he : ∑ r ∈ Icc 1 Y, F r = ∑ r ∈ modSet Y, |R r| := by
    rw [modSet,sum_filter]
  rw [← he]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left ht (sum_nonneg fun i _ => hn i))) hH))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (show modSet Y ⊆ Icc 1 Y from filter_subset _ _)
      (fun i _ _ => sum_nonneg fun j _ => mul_nonneg (hn j) (mass_nn _ _))) hH)
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [abs_mul]
  refine mul_le_mul (hc d hd) ?_ (abs_nonneg _) hH
  rw [invError, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / d)]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hdvd := (Nat.mem_divisors.mp hr).1
  have hd0 := (Nat.mem_divisors.mp hr).2
  have hr0 := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hd0)
  have hcop := (mem_filter.mp hd).2.of_dvd_left hdvd
  have hm : |((μ (d/r) : ℤ) : ℝ)| ≤ 1 := by
    rw [← Int.cast_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) r)]
  simp only [F, ite_eq_left hcop,mass,pow_zero]
  calc
    _ ≤ 1 / (d:ℝ) * (1 * r * |R r|) := by gcongr
    _ = _ := by
      have hq : (r:ℝ) * ((d/r:ℕ):ℝ) = d := by exact_mod_cast Nat.mul_div_cancel' hdvd
      rw [← hq]
      have hqr : 0 < d/r := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hdvd)
        (Nat.pos_of_ne_zero hd0)
      field_simp

def LocalEstimate (N r : ℕ) (x H : ℝ) : Prop :=
  ∃ m a b c : ℕ, r = m * (a^2*b^3*c) ∧ c ∣ N^2 ∧
    |x| ≤ H * Real.sqrt r * (r:ℝ) * (mass 0 m * mass 0 a * mass 0 b)

abbrev Idx := ((ℕ × ℕ) × ℕ) × ℕ

def evalIdx (j : Idx) := j.1.1.1 * (j.1.1.2^2 * j.1.2^3 * j.2)
def weight (j : Idx) := mass 0 j.1.1.1 * mass 0 j.1.1.2 * mass 0 j.1.2
lemma weight_nn (j : Idx) : 0 ≤ weight j :=
  mul_nonneg (mul_nonneg (mass_nn _ _) (mass_nn _ _)) (mass_nn _ _)

def indices (Y N : ℕ) := ((Icc 1 Y ×ˢ Icc 1 Y) ×ˢ Icc 1 Y) ×ˢ (N^2).divisors

lemma weight_sum_le (Y N : ℕ) :
    ∑ j ∈ indices Y N, weight j ≤ logM Y 0 ^ 3 * tau (N^2) := by
  let S := Icc 1 Y
  have h : ∑ i ∈ S, mass 0 i ≤ logM Y 0 := moment _ _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg fun i _ => mass_nn _ _) h 3) (tau_nonneg (N^2)))
  unfold indices weight tau
  simp only [sum_product, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul]
  unfold S
  ring

lemma local_sum {Y N : ℕ} (hN : 0 < N) (R : ℕ → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hh : ∀ r ∈ modSet Y, LocalEstimate N r (R r) H) :
    ∑ r ∈ modSet Y, |R r| ≤ H * Real.sqrt Y * Y * (logM Y 0 ^ 3 * tau (N^2)) := by
  have h (r : ℕ) (hr : r ∈ modSet Y) :
      ∃ j ∈ indices Y N, evalIdx j = r ∧ |R r| ≤ H * Real.sqrt Y * Y * weight j := by
    obtain ⟨m,a,b,c,he,hc,hb⟩ := hh r hr
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hr).1
    have hj {i : ℕ} (hi : i ∣ r) : i ∈ Icc 1 Y :=
      mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hi h1,(Nat.le_of_dvd h1 hi).trans h2⟩
    have hmid : a^2 * b^3 ∣ r :=
      (dvd_mul_right _ c).trans (by rw [he];exact dvd_mul_left _ _)
    have ha := (dvd_pow_self a (by decide : 2 ≠ 0)).trans ((dvd_mul_right _ _).trans hmid)
    have hd := (dvd_pow_self b (by decide : 3 ≠ 0)).trans ((dvd_mul_left _ _).trans hmid)
    refine ⟨(((m,a),b),c),mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr
      ⟨hj (by rw [he]; exact dvd_mul_right _ _),hj ha⟩,hj hd⟩,
      Nat.mem_divisors.mpr ⟨hc,by positivity⟩⟩,he.symm,hb.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by gcongr) (weight_nn (((m,a),b),c))
  choose! j hj he hb using h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight_sum_le Y N) (by positivity))
  rw [mul_sum]
  refine sum_le_sum_of_injOn j ?_ ?_ hb (fun q _ _ => mul_nonneg (by positivity) (weight_nn q))
  · intro a ha b hb' hab
    exact (he _ ha).symm.trans ((congrArg evalIdx hab).trans (he _ hb'))
  · intro q hq
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hq
    exact hj r hr

lemma uniform {δ : ℝ} (hd : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ P : ℕ, 1 ≤ P →
      1 ≤ D*(P:ℝ)^δ ∧ ∀ n : ℕ, 1 ≤ n → n ≤ 2*P^4 →
        tau n ≤ D*(P:ℝ)^δ ∧ logM n 0 ≤ D*(P:ℝ)^δ := by
  let e := δ/4
  have he : 0 < e := by unfold e; positivity
  obtain ⟨K,hK,h⟩ := Conjectures.Goldbach.DivisorCountSubpower e he
  refine ⟨1 + (K+1/e)*2^e,by positivity,?_⟩
  intro P hP
  have hp : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hh := Real.one_le_rpow hp hd.le
  have hx : (0:ℝ) < P := zero_lt_one.trans_le hp
  rw [add_mul,one_mul]
  refine ⟨hh.trans (le_add_of_nonneg_right (by positivity)),?_⟩
  intro n hn hle
  have h' : (n:ℝ)^e ≤ (2:ℝ)^e * P^δ := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg n)
      (show (n:ℝ) ≤ 2*(P:ℝ)^4 by exact_mod_cast hle) he.le).trans_eq ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (pow_nonneg hx.le 4),← Real.rpow_natCast_mul hx.le,
      show (↑(4:ℕ):ℝ)*e = δ by unfold e; push_cast; ring]
  have h1 := mul_le_mul_of_nonneg_left h' hK.le
  have h2 := mul_le_mul_of_nonneg_left h' (show 0 ≤ 1/e by positivity)
  constructor
  · unfold tau
    nlinarith only [h n hn,h1,h2,hh,show 0 ≤ 1/e*(n:ℝ)^e by positivity]
  · simp only [logM,pow_zero,pow_one]
    have h3 := Real.log_le_rpow_div (Nat.cast_nonneg n) he
    rw [div_eq_inv_mul] at h3
    rw [one_div] at h2 ⊢
    nlinarith only [hh,h2,h3,show 0 ≤ K*(2:ℝ)^e * (P:ℝ)^δ by positivity]

lemma mono_estimate {N r : ℕ} {x H K : ℝ} (hh : LocalEstimate N r x H) (hk : H ≤ K) :
    LocalEstimate N r x K := by
  obtain ⟨m,a,b,c,he,hd,h⟩ := hh
  refine ⟨m,a,b,c,he,hd,h.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by gcongr)
    (mul_nonneg (mul_nonneg (mass_nn _ _) (mass_nn _ _)) (mass_nn _ _))

def Cost (r : ℕ) (K : ℝ) (j : ℕ) := K * tau r ^ j * logM r 0 ^ 2

theorem aggregate {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K) (j k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (P N Y : ℕ) (R C : ℕ → ℝ),
      1 ≤ P → 1 ≤ N → N ≤ 2*P^4 → 1 ≤ Y → Y ≤ 2*P^4 →
      (∀ d : ℕ, |C d| ≤ tau d ^ k) →
      (∀ r ∈ modSet Y, LocalEstimate N r (R r) (Cost r K j)) →
      |∑ d ∈ modSet Y, C d * invError R d| ≤ M * (Y:ℝ)^((3:ℝ)/2) * (P:ℝ)^ε := by
  let l := k+j+8
  have hl : (0:ℝ) < l := by unfold l; positivity
  let δ := ε / l
  have hd : 0 < δ := div_pos hε hl
  obtain ⟨D,hD,h⟩ := uniform hd
  refine ⟨K*D^l,by positivity,?_⟩
  intro P N Y R C hP hN hNP hY hYP hc hr
  let Z := D*(P:ℝ)^δ
  have hz : 0 < Z := zero_lt_one.trans_le (h P hP).1
  have ht (r : ℕ) (hmem : r ∈ modSet Y) : tau r ≤ Z ∧ logM r 0 ≤ Z := by
    obtain ⟨hx,hy⟩ := mem_Icc.mp (mem_filter.mp hmem).1
    exact (h P hP).2 _ hx (hy.trans hYP)
  have hh (r : ℕ) (hmem : r ∈ modSet Y) :
      LocalEstimate N r (R r) (K*Z^j*Z^2) := by
    apply mono_estimate (hr r hmem)
    unfold Cost
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (tau_nonneg _) (ht r hmem).1 j) hK.le)
      (pow_le_pow_left₀ (logM_nn _ _) (ht r hmem).2 2) (sq_nonneg _) (by positivity)
  have hi := invBound Y R C (pow_nonneg hz.le k) fun d hmem =>
    (hc d).trans (pow_le_pow_left₀ (tau_nonneg _) (ht d hmem).1 _)
  have ha := local_sum hN R (by positivity : 0 ≤ K*Z^j*Z^2) hh
  have hb : logM Y 0 ≤ Z := ((h P hP).2 _ hY hYP).2
  have hn : tau (N^2) ≤ Z^2 := (tau_pow N 2).trans
    (pow_le_pow_left₀ (tau_nonneg _) ((h P hP).2 N hN hNP).1 2)
  have ht' := mul_le_mul (pow_le_pow_left₀ (logM_nn _ _) hb 3) hn
    (tau_nonneg _) (by positivity)
  refine hi.trans (le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (ha.trans (mul_le_mul_of_nonneg_left ht' (by positivity))) hb
    (logM_nn _ _) (by positivity)) (pow_nonneg hz.le k)) ?_)
  have hy : (0:ℝ) < Y := by exact_mod_cast hY
  have hy' : (Y:ℝ)^((3:ℝ)/2) = Real.sqrt Y * Y := by
    rw [show (3:ℝ)/2=1/2+1 by ring, Real.rpow_add hy,Real.rpow_one,Real.sqrt_eq_rpow]
  have hZ : Z^l = D^l * (P:ℝ)^ε := by
    unfold Z
    rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _), show δ * (l:ℝ) = ε from
      div_mul_cancel₀ _ hl.ne']
  rw [hy']
  calc
    _ = K * (Real.sqrt Y * Y) * Z^l := by unfold l; rw [pow_add,pow_add];ring
    _ ≤ _ := by rw [hZ]; exact le_of_eq (by ring)

end SunLow
