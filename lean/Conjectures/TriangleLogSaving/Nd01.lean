import Mathlib
import Conjectures.TriangleLogSaving.Nd02
import Conjectures.TriangleLogSaving.Nd03

noncomputable section
open Real Finset
open scoped Classical

namespace TentMajorant

lemma initial {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
    exp (-x) ≤ Real.sinc x := by
  rcases hx.eq_or_lt with rfl|hp
  · simp
  rw [Real.sinc_of_ne_zero hp.ne', exp_neg]
  refine le_trans (inv_anti₀ (by positivity : 0 < x+1) (add_one_le_exp x)) ?_
  rw [inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div,le_div_iff₀ hp]
  have he := mul_le_mul_of_nonneg_left (sin_ge_sub_cube hx) (by positivity : 0 ≤ x+1)
  linarith [mul_nonneg (pow_nonneg hx 2) (show 0 ≤ 6-x*(x+1) by nlinarith)]

lemma middle {a y : ℝ} (ha : 1 ≤ a) (hy : 1/2 ≤ y)
    (hy' : y ≤ 1) (h : 1 ≤ a*(1-y)) :
    exp (-(π*a*y)) ≤ Real.sinc (π*y) := by
  have hp : 0 < y := by linarith
  have ha' : 0 < a := by linarith
  rw [Real.sinc_of_ne_zero (by positivity),exp_neg]
  have hh : 2*(1-y) ≤ sin (π*y) := by
    rw [← sin_pi_sub]
    have he := mul_le_sin (x := π-π*y) (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    exact (le_of_eq (by field_simp)).trans he
  refine le_trans (inv_anti₀ (by positivity : 0 < π*a*y+1) (add_one_le_exp (π*a*y))) ?_
  rw [inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have h0 : 0 ≤ π*y := by positivity
  linarith [mul_le_mul_of_nonneg_left h h0,
    mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ π*a*y+1)]

lemma small {a y : ℝ} (ha : 1 ≤ a) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (h : 1 ≤ a*(1-y)) : exp (-(2*π*a*y)) ≤ Real.sinc (π*y)^2 := by
  have he : exp (-(π*a*y)) ≤ Real.sinc (π*y) := by
    rcases le_total y (1/2) with hs|hs
    · refine le_trans ?_ (initial (by positivity) (by nlinarith [pi_lt_four,pi_pos]))
      rw [exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ π*y)]
    · exact middle ha hs hy' h
  rw [show -(2*π*a*y) = (↑(2:ℕ):ℝ)* (-(π*a*y)) by push_cast; ring,exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le he 2


def scale := 2*exp (2*π)
lemma scale_pos : 0 < scale := by unfold scale; positivity

lemma tail {a y : ℝ} (ha : 1 ≤ a) (hy : 1 ≤ y) :
    exp (-(2*π*a*y)) * y^2 ≤ exp (-(2*π*a)) := by
  have hm : y ≤ exp (π*a*(y-1)) := by
    apply le_trans _ (add_one_le_exp _)
    have h : 1 ≤ π*a := one_le_mul_of_one_le_of_one_le (by linarith [pi_gt_three]) ha
    linarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hy)]
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ y) hm 2)
    (exp_pos (-(2*π*a*y))).le)
  rw [← exp_nat_mul, ← exp_add]
  exact (congrArg exp (by push_cast; ring)).le

lemma majorant {a y t : ℝ} (ha : 1 ≤ a) (ht : |t| ≤ y) :
    (exp (-(2*π*a*y)) - Real.sinc (π*y)^2)*(1+t^2) ≤ scale*exp (-(2*π*a)) := by
  have h0 := (abs_nonneg t).trans ht
  have ht' : t^2 ≤ y^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) ht 2
  have he : 2 ≤ scale := by
    unfold scale; linarith [one_le_exp_iff.mpr (by positivity : (0:ℝ) ≤ 2*π)]
  rcases le_total y 1 with hy|hy
  · by_cases h : 1 ≤ a*(1-y)
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (small ha h0 hy h))
        (by positivity)) (mul_nonneg scale_pos.le (exp_pos _).le)
    have hh : exp (-(2*π*a*y)) ≤ exp (2*π)*exp (-(2*π*a)) := by
      rw [← exp_add,exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) pi_pos.le]
    refine le_trans (mul_le_mul
      ((sub_le_self _ (sq_nonneg _)).trans hh)
      (by nlinarith : 1+t^2 ≤ 2) (by positivity) (by positivity)) ?_
    unfold scale; exact (by ring : _ = _).le
  have h : 1+t^2 ≤ 2*y^2 := by nlinarith
  refine le_trans (mul_le_mul (sub_le_self _ (sq_nonneg _)) h (by positivity) (exp_pos _).le) ?_
  linarith [tail ha hy,mul_le_mul_of_nonneg_right he (exp_pos (-(2*π*a))).le]

end TentMajorant
end

noncomputable section
open Real MeasureTheory Filter Finset
open scoped Classical Topology
open SpectralWindows TentSpectrum TentMajorant

namespace ResonantGrid

def Sparse {ι : Type*} [Fintype ι] (x : ι → ℝ) :=
  ∀ t : ℝ, (univ.filter fun i => t ≤ x i ∧ x i < t+1).card ≤ 4

variable {ι : Type*} [Fintype ι] {x : ι → ℝ}

lemma closed_card (hx : Sparse x) (a : ℝ) :
    (univ.filter fun i => a ≤ x i ∧ x i ≤ a+1).card ≤ 8 := by
  let I (b : ℝ) := univ.filter fun i => b ≤ x i ∧ x i < b+1
  apply le_trans _ ((card_union_le (I a) (I (a+1))).trans (Nat.add_le_add (hx a) (hx (a+1))))
  apply card_le_card
  intro i hi
  simp only [I,mem_union,mem_filter,mem_univ,true_and] at *
  rcases lt_or_ge (x i) (a+1) with h | h
  · exact Or.inl ⟨hi.1,h⟩
  · exact Or.inr ⟨h, by linarith [hi.2]⟩

lemma belt_card (hx : Sparse x) (a k : ℝ) :
    (univ.filter fun i => k ≤ |a-x i| ∧ |a-x i| < k+1).card ≤ 16 := by
  let I (b : ℝ) := univ.filter fun i => b ≤ x i ∧ x i ≤ b+1
  apply le_trans _ ((card_union_le (I (a+k)) (I (a-k-1))).trans
    (Nat.add_le_add (closed_card hx _) (closed_card hx _)))
  apply card_le_card
  intro i hi
  simp only [I,mem_union,mem_filter,mem_univ,true_and] at *
  rcases le_total 0 (a-x i) with h|h
  · rw [abs_of_nonneg h] at hi
    exact Or.inr ⟨by linarith [hi.2],by linarith [hi.1]⟩
  · rw [abs_of_nonpos h] at hi
    exact Or.inl ⟨by linarith [hi.1],by linarith [hi.2]⟩


def mass := 16*(1-exp (-(2*π)))⁻¹

lemma mass_pos : 0 < mass := by
  have h : exp (-(2*π)) < 1 := exp_lt_one_iff.mpr (by linarith [pi_pos])
  unfold mass
  exact mul_pos (by norm_num) (inv_pos.mpr (sub_pos.mpr h))

lemma point_mass (hx : Sparse x) (a : ℝ) :
    (∑ i, decay (2*π) (a-x i)) ≤ mass := by
  let K := fun i => ⌊|a-x i|⌋₊
  let U := univ.image K
  let b := exp (-(2*π))
  have h0 : 0 ≤ b := (exp_pos _).le
  have h1 : b < 1 := exp_lt_one_iff.mpr (by linarith [pi_pos])
  have hm (i) (_ : i ∈ univ) : K i ∈ U := mem_image_of_mem _ (mem_univ i)
  have hu : (∑ k ∈ U, b^k) ≤ (1-b)⁻¹ := by
    rw [← tsum_geometric_of_lt_one h0 h1]
    exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun _ _ => pow_nonneg h0 _
  rw [← sum_fiberwise_of_maps_to hm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 16))
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  have hz (i) (hi : i ∈ univ.filter fun i => K i = k) :
      k ≤ |a-x i| ∧ |a-x i| < k+1 := by
    rw [← (mem_filter.mp hi).2]
    exact ⟨Nat.floor_le (abs_nonneg _),Nat.lt_floor_add_one _⟩
  have ht : (univ.filter fun i => K i = k).card ≤ 16 :=
    (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ i,hz i hi⟩).trans (belt_card hx a k)
  refine (sum_le_card_nsmul _ _ (b^k) ?_).trans ?_
  · intro i hi
    rw [decay,show b^k = exp (↑k * -(2*π)) from (exp_nat_mul _ k).symm,exp_le_exp,mul_comm]
    exact mul_le_mul_of_nonpos_right (hz i hi).1 (by linarith [pi_pos])
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (pow_nonneg h0 _)

def form (x : ι → ℝ) (w : ℝ → ℝ) :=
  ∑ i, ∑ j, wave 2 (x i - x j) * w (x i - x j)

lemma mass_bound (hx : Sparse x) :
    form x (decay (2*π)) ≤ Fintype.card ι * mass := by
  have h (i : ι) :
      (∑ j, wave 2 (x i - x j)*decay (2*π) (x i - x j)) ≤ mass := by
    refine le_trans (sum_le_sum fun j _ => ?_) (point_mass hx (x i))
    exact mul_le_of_le_one_left (exp_pos _).le (cos_le_one _)
  simpa [form] using sum_le_sum (s := univ) (fun i _ => h i)


def power (x : ι → ℝ) (t : ℝ) := energy x (fun _ => 1) (wave t)

lemma spectral {w : ℝ → ℝ} (x : ι → ℝ) (hw : Integrable w) :
    Integrable (fun t => shift w 2 t * power x t) ∧
      (∫ t, shift w 2 t * power x t) = 2*form x (CT w) := by
  obtain ⟨hi,he⟩ := energy_spectral x (fun _ => 1) (shift_int hw 2)
  refine ⟨hi,he.trans ?_⟩
  rw [shifted_energy _ _ hw]
  simp only [energy,form,one_mul,mul_comm (CT w _)]

lemma mod_compare {w v z : ℝ → ℝ} (x : ι → ℝ)
    (hw : Integrable w) (hv : Integrable v) (hz : Integrable z) (B : ℝ)
    (hb : ∀ t, w t - v t ≤ B * z t) :
    form x (CT w) - form x (CT v) ≤ B*form x (CT z) := by
  obtain ⟨iw,ew⟩ := spectral x hw
  obtain ⟨iv,ev⟩ := spectral x hv
  obtain ⟨iz,ez⟩ := spectral x hz
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [mul_sub,← ew,← ev,mul_left_comm _ B,← ez, ← integral_sub iw iv,← integral_const_mul]
  apply integral_mono (iw.sub iv) (iz.const_mul _)
  intro t
  simp only [Pi.sub_apply,← sub_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (energy_wave x (fun _ => 1) _)
  unfold shift
  linarith [hb (t-2),hb (t+2)]

def E (r L : ℝ) := exp (-2*π*L/r)

lemma pointwise {r L : ℝ} (hr : 1 ≤ r) (hL : r ≤ L) (t : ℝ) :
    decay (2*π*L) t - sync r t ≤ (π*scale*E r L)*pool t := by
  have hr' : 0 < r := by linarith
  have h := majorant (a:=L/r) (y:=r*|t|) ((one_le_div hr').mpr hL)
    (le_mul_of_one_le_left (abs_nonneg t) hr)
  have hs : Real.sinc (π*(r*|t|))^2 = sync r t := by
    rcases le_total 0 t with ht|ht
    · simp [sync,abs_of_nonneg ht]
    · simp [sync,abs_of_nonpos ht]
  rw [hs,show -(2*π*(L/r)*(r*|t|)) = -(2*π*L)*|t| by field_simp,
    show -(2*π*(L/r)) = -2*π*L/r by ring] at h
  rw [decay]
  convert (le_div_iff₀ (by positivity : 0 < 1+t^2)).mpr h using 1
  unfold E pool
  field_simp


lemma CT_sync {r : ℝ} (hr : 0 < r) : CT (sync r) = tent r := by
  have hi := sync_int hr
  rw [← CT_tent hr] at hi ⊢
  exact cosine_inversion (tent_cont r) (tent_int hr) (by simp [tent]) hi

def excess (x : ι → ℝ) (r L : ℝ) :=
  (form x (lorentz (2*π*L)) - form x (tent r)) / Fintype.card ι

lemma upper_bound (hx : Sparse x) [Nonempty ι] {r L : ℝ} (hr : 1 ≤ r) (hL : r ≤ L) :
    excess x r L ≤ (π*scale*mass)*E r L := by
  have hr' : 0 < r := by linarith
  have hL' : 0 < L := hr'.trans_le hL
  have h := mod_compare x (decay_int (by positivity : 0 < 2*π*L)) (sync_int hr')
    pool_int _ (pointwise hr hL)
  rw [funext (CT_decay (by positivity : 0 < 2*π*L)),CT_sync hr',CT_pool] at h
  have hB : 0 ≤ π*scale*E r L := by have := scale_pos; unfold E; positivity
  rw [excess,div_le_iff₀ (by positivity)]
  exact h.trans ((mul_le_mul_of_nonneg_left (mass_bound hx) hB).trans_eq (by ring))


/-- Adding a point at the end of a Toeplitz matrix adds its last row
    and last column, counting the corner once. -/
lemma extend (F : ℕ → ℕ → ℝ) (hs : ∀ i j, F i j = F j i) (M : ℕ) :
    (∑ i ∈ range (M+1), ∑ j ∈ range (M+1), F i j) =
      (∑ i ∈ range M, ∑ j ∈ range M, F i j) + 2*(∑ i ∈ range (M+1), F M i) - F M M := by
  rw [sum_range_succ]
  simp_rw [sum_range_succ, hs M, sum_add_distrib]
  ring

lemma circle_sum {D : ℕ} (hd : 1 < (D:ℝ)) :
    (∑ k ∈ range D, cos (2*π*k/D)) = 0 := by
  have hp : 0 < (D:ℝ) := by linarith
  have hs : 0 < sin (π / D) := sin_pos_of_pos_of_lt_pi (by positivity)
    ((div_lt_iff₀ hp).mpr (lt_mul_of_one_lt_right pi_pos hd))
  let f (n : ℕ) := sin (2*π*n/D-π/D)
  have he (n : ℕ) : f (n+1) - f n = 2*sin (π/D) * cos (2*π*n/D) := by
    unfold f
    rw [sin_sub_sin]
    push_cast
    rw [show (2*π*((n:ℝ)+1)/D-π/D-(2*π*n/D-π/D))/2 = π/D by ring,
      show (2*π*((n:ℝ)+1)/D-π/D+(2*π*n/D-π/D))/2 = 2*π*n/D by ring]
  have hh := sum_range_sub f D
  simp_rw [he] at hh
  rw [← mul_sum,show f D = f 0 by
    unfold f
    rw [Nat.cast_zero, mul_zero,zero_div,zero_sub,mul_div_cancel_right₀ _ hp.ne',
      sub_eq_neg_add,sin_add_two_pi],sub_self] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by positivity)

structure Grid where
  r : ℕ
  h : 1 ≤ r

namespace Grid

variable (g : Grid)

def D := 2*g.r+1
def step := (g.r:ℝ)/g.D
def omega := 2 + 1/(g.r:ℝ)
def point (i : ℕ) := i*g.step
def pts (M : ℕ) (i : Fin M) := g.point i

lemma hr : 1 ≤ (g.r:ℝ) := by exact_mod_cast g.h
lemma rp : 0 < (g.r:ℝ) := lt_of_lt_of_le zero_lt_one g.hr
lemma hd : 1 < (g.D:ℝ) := by unfold D; push_cast; linarith [g.hr]
lemma dp : 0 < (g.D:ℝ) := by linarith [g.hd]

lemma step_bounds : 1/3 ≤ g.step ∧ g.step ≤ 1 := by
  rw [step,le_div_iff₀ g.dp,div_le_iff₀ g.dp]
  unfold D; push_cast
  constructor <;> linarith [g.hr]

lemma step_pos : 0 < g.step := lt_of_lt_of_le (by norm_num) g.step_bounds.1

lemma resonance : g.omega * g.step = 1 := by
  have hr' := g.rp
  unfold omega step D
  push_cast
  field_simp

lemma pos (i : ℕ) : 0 ≤ g.point i := mul_nonneg (Nat.cast_nonneg _) g.step_pos.le

lemma cap {M : ℕ} (i : Fin M) : g.pts M i ≤ M := by
  exact (mul_le_of_le_one_right (Nat.cast_nonneg i.val) g.step_bounds.2).trans
    (by exact_mod_cast i.isLt.le)

lemma inj (M : ℕ) : Function.Injective (g.pts M) := by
  intro i j h
  apply Fin.ext
  exact_mod_cast mul_right_cancel₀ g.step_pos.ne' h


lemma sparse (M : ℕ) : Sparse (g.pts M) := by
  intro t
  let S := univ.filter fun i => t ≤ g.pts M i ∧ g.pts M i < t+1
  change S.card ≤ 4
  rcases S.eq_empty_or_nonempty with he|he
  · simp [he]
  let b := S.min' he
  have hl : t ≤ b.val * g.step := (mem_filter.mp (S.min'_mem he)).2.1
  have hm : Set.MapsTo (@Fin.val M) (S : Set (Fin M)) ((Ico b.val (b.val+4)) : Set ℕ) := by
    intro i hi
    refine mem_Ico.mpr ⟨S.min'_le i hi,?_⟩
    by_contra! hn
    have hh : (b.val:ℝ)+4 ≤ i.val := by exact_mod_cast hn
    have hr : i.val*g.step < t+1 := (mem_filter.mp hi).2.2
    linarith [mul_le_mul_of_nonneg_right hh g.step_pos.le,g.step_bounds.1]
  simpa using card_le_card_of_injOn _ hm Fin.val_injective.injOn

def entry (i j : ℕ) := wave 2 (g.point i - g.point j) * tent g.r (g.point i - g.point j)
def lag (k : ℕ) := cos (2*π*k/g.D) * max (1 - (k:ℝ)/g.D) 0 / g.r

lemma symm (i j : ℕ) : g.entry i j = g.entry j i := by
  rw [entry,entry, ← neg_sub (g.point j)]
  simp only [wave,tent,mul_neg,neg_mul,cos_neg,abs_neg]

lemma entry_lag {i j : ℕ} (h : j ≤ i) : g.entry i j = g.lag (i-j) := by
  let k := i-j
  have he : g.point i - g.point j = k*g.step := by
    unfold point k; rw [Nat.cast_sub h, sub_mul]
  have ht : wave 2 ((k:ℝ)*g.step) = cos (2*π*k/g.D) := by
    rw [wave,show 2*π*(k*g.step)*2 = -(2*π*k/g.D)+k*(2*π) by
      have e : (g.D:ℝ) = 2*g.r+1 := by unfold D; push_cast; rfl
      have := g.dp
      rw [step]
      field_simp
      rw [e]; ring,cos_add_nat_mul_two_pi,cos_neg]
  have hd : (k:ℝ)*g.step / g.r = (k:ℝ)/g.D := by
    have := g.rp
    unfold step; field_simp
  rw [entry,he,ht,tent,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) g.step_pos.le),
    hd, ← mul_div_assoc]
  rfl


lemma lag_zero : g.lag 0 = 1/g.r := by simp [lag]

lemma lag_far {k : ℕ} (hk : g.D ≤ k) : g.lag k = 0 := by
  have hh : (g.D:ℝ) ≤ k := by exact_mod_cast hk
  rw [lag,max_eq_right (sub_nonpos.mpr ((one_le_div g.dp).mpr hh)),mul_zero,zero_div]

lemma lag_pair {k : ℕ} (hk : k ≤ g.D) :
    g.lag k + g.lag (g.D-k) = cos (2*π*k/g.D) / g.r := by
  have hp := g.dp
  have hh : (k:ℝ) ≤ g.D := by exact_mod_cast hk
  have hs : 2*π*((g.D:ℝ)-k)/g.D = -(2*π*k/g.D) + 2*π := by field_simp; ring
  rw [lag,lag,Nat.cast_sub hk,hs,cos_add_two_pi,cos_neg,
    max_eq_left (sub_nonneg.mpr ((div_le_one hp).mpr hh)),
    max_eq_left (sub_nonneg.mpr ((div_le_one hp).mpr (by simp)))]
  rw [← add_div, ← mul_add,sub_div,div_self hp.ne']
  ring

lemma row_cancel {M : ℕ} (hM : g.D ≤ M) :
    2 * (∑ i ∈ range (M+1), g.entry M i) = g.entry M M := by
  have he : (∑ i ∈ range (M+1), g.entry M i) = ∑ k ∈ range (g.D+1), g.lag k := by
    refine (sum_congr rfl (g := fun i => g.lag (M-i)) (fun i hi =>
      g.entry_lag (Nat.le_of_lt_succ (mem_range.mp hi)))).trans ?_
    rw [sum_flip]
    symm
    apply sum_subset (range_mono (Nat.succ_le_succ hM))
    intro k _ hk
    rw [mem_range,not_lt] at hk
    exact g.lag_far (by omega)
  rw [he,g.entry_lag le_rfl,Nat.sub_self,g.lag_zero,two_mul]
  conv_lhs => rhs; rw [← sum_flip]
  rw [← sum_add_distrib]
  rw [show (∑ k ∈ range (g.D+1), (g.lag k + g.lag (g.D-k))) =
      (∑ k ∈ range (g.D+1), cos (2*π*k/g.D)/g.r) from
      sum_congr rfl fun k hk => g.lag_pair (Nat.le_of_lt_succ (mem_range.mp hk))]
  rw [← sum_div,sum_range_succ,circle_sum g.hd,
    mul_div_cancel_right₀ _ g.dp.ne',cos_two_pi,zero_add]

lemma grid_sum (M : ℕ) :
    form (g.pts M) (tent g.r) = ∑ i ∈ range M, ∑ j ∈ range M, g.entry i j := by
  change (∑ i : Fin M, ∑ j : Fin M, g.entry i j) = _
  simp_rw [Fin.sum_univ_eq_sum_range]
  exact Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range M, g.entry i j) M

lemma boundary {M : ℕ} (hM : g.D ≤ M) :
    form (g.pts M) (tent g.r) = form (g.pts g.D) (tent g.r) := by
  rw [grid_sum,grid_sum]
  induction M, hM using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    rw [extend _ g.symm,ih,g.row_cancel h,add_sub_cancel_right]


def band (M : ℕ) := Set.Icc g.omega (g.omega + 1/(12*M))

lemma coherent {M : ℕ} (hm : 0 < (M:ℝ)) {t : ℝ} (ht : t ∈ g.band M)
    (i j : Fin M) : 1/2 ≤ wave t (g.pts M i - g.pts M j) := by
  let d := g.pts M i - g.pts M j
  have hd : |d| ≤ M := by
    apply abs_le.mpr
    unfold d
    have hi : 0 ≤ g.pts M i := g.pos _
    have hj : 0 ≤ g.pts M j := g.pos _
    constructor <;> linarith [g.cap i,g.cap j]
  have he : g.omega * d = (i.val:ℝ) - j.val := by
    unfold d pts point
    rw [mul_sub,mul_left_comm g.omega,mul_left_comm g.omega, g.resonance]
    ring
  have he' : 2*π*d*t = 2*π*d*(t-g.omega) + ↑((i.val:ℤ)-j.val) * (2*π) := by
    push_cast
    rw [← he]
    ring
  change 1/2 ≤ wave t d
  rw [wave,he',cos_add_int_mul_two_pi]
  have ha : |t-g.omega| ≤ 1/(12*M) := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2]
  have hb : |2*π*d*(t-g.omega)| ≤ 1 := by
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2*π)]
    calc
      _ ≤ 2*π*M*(1/(12*M)) := by gcongr
      _ ≤ 1 := by field_simp; linarith [pi_lt_four]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at h2
  exact le_trans (by linarith) one_sub_sq_div_two_le_cos

lemma band_power {M : ℕ} (hm : 0 < (M:ℝ)) {t : ℝ} (ht : t ∈ g.band M) :
    (M:ℝ)^2/2 ≤ power (g.pts M) t := by
  have h (i j : Fin M) : 1/2 ≤ wave t (g.pts M i - g.pts M j) := g.coherent hm ht i j
  unfold power energy
  simp only [one_mul]
  refine le_trans ?_ (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j)
  simp
  ring_nf
  exact le_rfl

lemma band_weight {M : ℕ} (hm : 0 < (M:ℝ)) {t L : ℝ} (ht : t ∈ g.band M)
    (hl : 0 < L) (hb : 2*π*L ≤ M) :
    E g.r L * exp (-1) ≤ shift (decay (2*π*L)) 2 t := by
  have hr := g.rp
  have ht' : 2 + 1/(g.r:ℝ) ≤ t := ht.1
  have ht0 : 0 ≤ t-2 := by linarith [one_div_pos.mpr hr]
  have ht1 : t ≤ 2 + 1/(g.r:ℝ) + 1/(12*M) := ht.2
  apply le_trans _ (le_add_of_nonneg_right (exp_pos _).le)
  rw [E, ← exp_add,decay,abs_of_nonneg ht0,exp_le_exp]
  have hx : 2*π*L*(1/(12*M)) ≤ 1 := by field_simp; linarith
  have hz := mul_le_mul_of_nonneg_left ht1 (by positivity : 0 ≤ 2*π*L)
  simp only [div_eq_mul_inv] at hx hz ⊢
  linarith


def gain := exp (-1)/96
lemma gain_pos : 0 < gain := by unfold gain; positivity

lemma growth {M : ℕ} {L : ℝ} (hl : 0 < L) (hb : 2*π*L ≤ M) :
    2*gain*E g.r L*M ≤ form (g.pts M) (lorentz (2*π*L)) := by
  let F := fun t => shift (decay (2*π*L)) 2 t * power (g.pts M) t
  have h0 : 0 < 2*π*L := by positivity
  have hm := h0.trans_le hb
  obtain ⟨hi,he⟩ := spectral (g.pts M) (decay_int h0)
  rw [funext (CT_decay h0)] at he
  have hn (t : ℝ) : 0 ≤ F t := mul_nonneg
    (add_nonneg (exp_pos _).le (exp_pos _).le) (energy_wave _ _ _)
  have hui (t : ℝ) (ht : t ∈ g.band M) :
      E g.r L * exp (-1) * ((M:ℝ)^2/2) ≤ F t :=
    mul_le_mul (g.band_weight hm ht hl hb) (g.band_power hm ht) (by positivity)
      (add_nonneg (exp_pos _).le (exp_pos _).le)
  have h := (setIntegral_ge_of_const_le_real measurableSet_Icc
    isCompact_Icc.measure_lt_top.ne hui hi.integrableOn).trans (setIntegral_le_integral hi (ae_of_all _ hn))
  rw [he,volume_real_Icc,add_sub_cancel_left,max_eq_left (by positivity),
    show E g.r L * exp (-1) * ((M:ℝ)^2/2) * (1/(12*M)) =
      4*gain*E g.r L*M by unfold gain; field_simp; ring] at h
  linarith

lemma arbitrarily_large {L : ℝ} (hl : 0 < L) (b : ℕ) :
    ∃ M ≥ b, 1 ≤ M ∧ gain*E g.r L ≤ excess (g.pts M) g.r L := by
  let B := form (g.pts g.D) (tent g.r)
  have hp : 0 < gain*E g.r L := mul_pos gain_pos (exp_pos _)
  obtain ⟨m,hm⟩ := exists_nat_gt (max (2*π*L) (B/(gain*E g.r L)))
  let M := max (max m g.D) b
  have hs : (m:ℝ) ≤ M := by exact_mod_cast (show m ≤ M by unfold M; omega)
  have hh := (le_max_left _ _).trans (hm.le.trans hs)
  have hu := (div_le_iff₀ hp).mp ((le_max_right _ _).trans (hm.le.trans hs))
  have hm' : 0 < (M:ℝ) := lt_of_lt_of_le (by positivity : 0 < 2*π*L) hh
  have hd : g.D ≤ M := by unfold M; omega
  refine ⟨M,le_max_right _ _,by exact_mod_cast hm',?_⟩
  rw [excess, Fintype.card_fin,le_div_iff₀ hm', g.boundary hd]
  unfold B at hu
  linarith [g.growth hl hh]

end Grid


lemma read_gap {r L : ℝ} (hl : 0 < L) {M : ℕ} (x : Fin M → ℝ) :
    (∑ i, ∑ j, let d := x i - x j; cos (4*π*d) * (1/(π*L*(1+(d/L)^2)) - max (1-|d|/r) 0/r)) / (M:ℝ) =
      excess x r L := by
  have he (d : ℝ) : 1/(π*L*(1+(d/L)^2)) = lorentz (2*π*L) d := by
    unfold lorentz
    field_simp
  have hw (d : ℝ) : cos (4*π*d) = wave 2 d := by
    rw [wave, show 2*π*d*2 = 4*π*d by ring]
  simp only [excess,form,Fintype.card_fin,← sum_sub_distrib,← mul_sub,tent,he,hw]

end ResonantGrid
end

open ResonantGrid

theorem Conjectures.TriangleLogSaving.Nd01 : (open scoped Classical in
open MeasureTheory Filter Topology in
let pts := fun (M : ℕ) (x : Fin M → ℝ) =>
  Function.Injective x ∧ ∀ i, 0 ≤ x i ∧ x i ≤ M
let valid := fun (M : ℕ) (x : Fin M → ℝ) =>
  1 ≤ M ∧ pts M x ∧ ∀ t : ℝ,
   ((Finset.univ : Finset (Fin M)).filter fun i => t ≤ x i ∧ x i < t+1).card ≤ 4
let gap := fun (M : ℕ) (x : Fin M → ℝ) (R : ℕ) (L : ℝ) =>
  (∑ i, ∑ j, let d := x i - x j; Real.cos (4*Real.pi*d) *
              (1/(Real.pi*L*(1+(d/L)^2)) - max (1-|d|/(R:ℝ)) 0/(R:ℝ))) / (M:ℝ)
∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ R : ℕ, 1 ≤ R → ∀ L : ℝ, (R:ℝ) ≤ L →
    let E := Real.exp (-2*Real.pi*L/(R:ℝ))
    (∀ M : ℕ, ∀ x : Fin M → ℝ, valid M x → gap M x R L ≤ C*E) ∧
    (∀ b : ℕ, ∃ M ≥ b, ∃ x : Fin M → ℝ, valid M x ∧ c*E ≤ gap M x R L)) := by
  intro pts valid gap
  refine ⟨Grid.gain,Real.pi*TentMajorant.scale*mass,Grid.gain_pos,
    mul_pos (mul_pos Real.pi_pos TentMajorant.scale_pos) mass_pos,?_⟩
  intro R hR L hL e
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hl : 0 < L := by linarith
  have he (M : ℕ) (x : Fin M → ℝ) : gap M x R L = excess x R L := read_gap hl x
  constructor
  · intro M x hx
    have : NeZero M := ⟨Nat.ne_of_gt hx.1⟩
    rw [he]
    exact upper_bound hx.2.2 hr hL
  intro b
  let g : Grid := ⟨R,hR⟩
  obtain ⟨M,hM,hm,hs⟩ := g.arbitrarily_large hl b
  refine ⟨M,hM,g.pts M,⟨hm,⟨g.inj M, fun i => ⟨g.pos _,g.cap i⟩⟩,g.sparse M⟩,?_⟩
  rw [he]
  exact hs
