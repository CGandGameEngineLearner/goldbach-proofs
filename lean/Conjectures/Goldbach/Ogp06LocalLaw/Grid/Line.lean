import Conjectures.Goldbach.Ogp06LocalLaw.Decay.Block

section
/-!
Normalized horizontal translates at height 1/X. The sampling weight is
the square of the damped Fourier coefficient, truncated just above X.
-/
noncomputable section
open Finset Filter OGP.Gain.Pairs
open scoped Classical Real ComplexConjugate
namespace OGP.Grid

def atHeight (X x : ℝ) : ℂ := x + Complex.I / X

def lineVal (k : ℕ) (a : ℕ → ℂ) (X x : ℝ) :=
  series a (atHeight X x) / (↑(X^((k:ℝ)/2)) : ℂ)

def amp (k : ℕ) (a : ℕ → ℂ) (X : ℝ) (n : ℕ) : ℂ :=
  a n * Real.exp (-(2*π*n/X)) / (↑(X^((k:ℝ)/2)) : ℂ)

def tone (n : ℕ) (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * n * x)

def cut (X : ℝ) := ⌊X^((11:ℝ)/10)⌋₊

def poly (k : ℕ) (a : ℕ → ℂ) (X x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 (cut X), amp k a X n * tone n x

def dataAt (k : ℕ) (a : ℕ → ℂ) (X : ℝ) : Sample :=
  ⟨Icc 1 (cut X),fun n => ‖amp k a X n‖^2,fun _ _ => sq_nonneg _⟩

variable {N k : ℕ} {a : ℕ → ℂ} {X : ℝ}

lemma height_im (X x : ℝ) : (atHeight X x).im = 1/X := by
  simp [atHeight,Complex.div_ofReal_im]

lemma height_pos (hX : 0 < X) (x : ℝ) : 0 < (atHeight X x).im := by
  rw [height_im]; positivity

lemma tone_norm (n : ℕ) (x : ℝ) : ‖tone n x‖ = 1 := by
  simp [tone,Complex.norm_exp]

lemma tone_add (n : ℕ) (x y : ℝ) : tone n (x+y) = tone n x * tone n y := by
  rw [tone,tone,tone,Complex.ofReal_add,mul_add,Complex.exp_add]

lemma tone_rat (n m q : ℕ) : tone n (m/q) = DeltaShift.phase q ((n:ℤ)*m) := by
  rw [tone,DeltaShift.phase]
  push_cast
  congr 1
  ring

lemma split_tone (k : ℕ) (a : ℕ → ℂ) (X x : ℝ) (n : ℕ) :
    amp k a X n * tone n x =
      term a (atHeight X x) n / (↑(X^((k:ℝ)/2)) : ℂ) := by
  rw [amp,tone,term,atHeight,Complex.ofReal_exp,div_mul_eq_mul_div,mul_assoc,
    ← Complex.exp_add]
  push_cast
  congr 3
  simp only [div_eq_mul_inv,mul_add]
  linear_combination -(2*(Real.pi:ℂ)*n*(X:ℂ)⁻¹)*Complex.I_sq

lemma line_hasSum (f : Wave N k a) (hX : 0 < X) (x : ℝ) :
    HasSum (fun n => amp k a X n * tone n x) (lineVal k a X x) := by
  simp_rw [split_tone]
  exact (f.summ _ (height_pos hX x)).hasSum.div_const _

lemma amp_norm (k : ℕ) (a : ℕ → ℂ) (hX : 0 < X) (n : ℕ) :
    ‖amp k a X n‖ = ‖a n‖ * Real.exp (-(2*π*n/X)) / X^((k:ℝ)/2) := by
  rw [amp,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),abs_of_pos (by positivity)]

lemma half_square (X : ℝ) (hX : 0 ≤ X) (k : ℕ) : (X^((k:ℝ)/2))^2 = X^k := by
  rw [← Real.rpow_mul_natCast hX,Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.rpow_natCast]

lemma weight_eq (k : ℕ) (a : ℕ → ℂ) (hX : 0 < X) (n : ℕ) :
    (dataAt k a X).w n = ‖a n‖^2 * Real.exp (-(4*π*n/X)) / X^k := by
  change ‖amp k a X n‖^2 = _
  rw [amp_norm k a hX,div_pow,mul_pow,half_square X hX.le,← Real.exp_nat_mul]
  push_cast
  ring_nf

lemma line_bound (f : Wave N k a) :
    ∃ J : ℝ, 0 < J ∧ ∀ X : ℝ, 0 < X → ∀ x : ℝ, ‖lineVal k a X x‖ ≤ J := by
  obtain ⟨J,hJ,h⟩ := f.bound
  refine ⟨J,hJ,fun X hX x => ?_⟩
  have hb := h _ (height_pos hX x)
  rwa [height_im,one_div,Real.inv_rpow hX.le,← div_eq_mul_inv,← Complex.norm_of_nonneg
    (by positivity : 0 ≤ X^((k:ℝ)/2)),← norm_div] at hb

end OGP.Grid
end
end

section
/-! Uniform square sum, pointwise damping and monotonicity after rescaling. -/
noncomputable section
open Finset Filter OGP.Gain.Pairs
open scoped Classical Real
namespace OGP.Grid

variable {N k : ℕ} {a : ℕ → ℂ} {X Y : ℝ}

lemma squares (f : Wave N k a) :
    ∃ B : ℝ, 0 < B ∧ ∀ X : ℝ, 0 < X → ∀ S : Finset ℕ, ∑ n ∈ S, (dataAt k a X).w n ≤ B := by
  obtain ⟨B,hB,h⟩ := f.int_upper
  refine ⟨B,hB,fun X hX S => ?_⟩
  have hy : 0 < X⁻¹ := by positivity
  have hs := f.parseval _ hy
  have ht := (hs.summable.sum_le_tsum S (fun _ _ => by positivity)).trans_eq hs.tsum_eq
  have hb := ht.trans (h _ hy)
  rw [inv_pow,div_inv_eq_mul] at hb
  simp_rw [weight_eq k a hX,div_eq_mul_inv (4*π*_) X]
  rw [← sum_div,div_le_iff₀ (by positivity)]
  exact hb

lemma total_limit (f : Wave N k a) :
    ∃ B : ℝ, 0 < B ∧ ∀ X : ℝ, 0 < X → (dataAt k a X).total ≤ B := by
  obtain ⟨B,hB,h⟩ := squares f
  exact ⟨B,hB,fun X hX => h X hX _⟩

lemma amp_uniform (f : Wave N k a) :
    ∃ B : ℝ, 0 < B ∧ ∀ X : ℝ, 0 < X → ∀ n : ℕ, ‖amp k a X n‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := squares f
  refine ⟨√B,by positivity,fun X hX n => (Real.le_sqrt (norm_nonneg _) hB.le).mpr ?_⟩
  have hs := h X hX {n}
  rw [sum_singleton] at hs
  exact hs

lemma amp_decay (f : Wave N k a) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 0 < X → ∀ n : ℕ,
      ‖amp k a X n‖ ≤ C * Real.exp (-(π*(n/X))) := by
  obtain ⟨B,hB,h⟩ := amp_uniform f
  refine ⟨B*(2:ℝ)^((k:ℝ)/2),by positivity,fun X hX n => ?_⟩
  have hh : 0 < 2*X := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h _ hh n) (by positivity : 0 ≤ (2:ℝ)^((k:ℝ)/2)))
    (Real.exp_pos _).le)
  rw [amp_norm k a hX,amp_norm k a hh,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hX.le]
  have he : Real.exp (-(2*π*n/X)) =
      Real.exp (-(2*π*n/(2*X))) * Real.exp (-(π*(n/X))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  apply le_of_eq
  field_simp

lemma total_scaled (k : ℕ) (a : ℕ → ℂ) (hx : 0 < X) :
    X^k * (dataAt k a X).total = ∑ n ∈ Icc 1 (cut X), ‖a n‖^2 * Real.exp (-(4*π*n/X)) := by
  rw [Sample.total,mul_sum]
  change (∑ n ∈ Icc 1 (cut X), X^k * (dataAt k a X).w n) = _
  exact sum_congr rfl fun n _ => by rw [weight_eq _ _ hx,mul_div_cancel₀ _ (by positivity)]

lemma monotone_total (k : ℕ) (a : ℕ → ℂ) (hx : 0 < X) (hxy : X ≤ Y) :
    X^k * (dataAt k a X).total ≤ Y^k * (dataAt k a Y).total := by
  rw [total_scaled k a hx,total_scaled k a (hx.trans_le hxy)]
  have hsub : Icc 1 (cut X) ⊆ Icc 1 (cut Y) := Icc_subset_Icc_right
    (Nat.floor_mono (Real.rpow_le_rpow hx.le hxy (by norm_num : (0:ℝ) ≤ 11/10)))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (f := fun n => ‖a n‖^2 * Real.exp (-(4*π*n/Y))) fun _ _ _ => by positivity)
  exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (by positivity) hx hxy))) (sq_nonneg _)

end OGP.Grid
end
end

section
/-! Uniform approximation of the horizontal translate by a short polynomial. -/
noncomputable section
open Finset Filter OGP.Gain.Pairs
open scoped Classical Real Topology
namespace OGP.Grid

variable {N k n : ℕ} {a : ℕ → ℂ} {X : ℝ}

lemma outside (hx : 0 < X) (hn : cut X < n) : X^(1/10:ℝ) < n/X := by
  rw [lt_div_iff₀ hx,← Real.rpow_add_one hx.ne',show (1:ℝ)/10+1 = 11/10 by norm_num]
  exact (Nat.floor_lt (by positivity)).mp hn

lemma damping_power {n X : ℝ} (hx : 0 < X) (hn : X^(1/10:ℝ) < n/X) :
    X*n^2 ≤ (n/X)^32 := by
  have hu : X ≤ (n/X)^10 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hn.le 10)
    rw [← Real.rpow_mul_natCast hx.le,Nat.cast_ofNat,show (1:ℝ)/10*10=1 by norm_num,Real.rpow_one]
  calc
    _ = X^3*(n/X)^2 := by field_simp
    _ ≤ ((n/X)^10)^3*(n/X)^2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hu _) (sq_nonneg _)
    _ = _ := by ring

lemma tail_point (f : Wave N k a) :
    ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, cut X < n → ‖amp k a X n‖ ≤ (1/X) * (1/(n:ℝ)^2) := by
  obtain ⟨C,hC,h⟩ := amp_decay f
  obtain ⟨U,_,hb⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly hC.le Real.pi_pos zero_lt_one
    (α := ((32:ℕ):ℝ))
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (show (0:ℝ)<1/10 by norm_num)).eventually_ge_atTop U] with X hx hX n hn
  have hn0 : 0 < n := (Nat.zero_le _).trans_lt hn
  have ht := outside hx hn
  have he := hb (n/X) (hX.trans ht.le)
  rw [Real.rpow_one,Real.rpow_natCast] at he
  refine (h _ hx n).trans ?_
  rw [Real.exp_neg,← div_eq_mul_inv,div_mul_div_comm,one_mul,div_le_div_iff₀
    (Real.exp_pos _) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_left (damping_power hx ht) hC.le).trans he

lemma tail_uniform (f : Wave N k a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop, ∀ x : ℝ, ‖poly k a X x - lineVal k a X x‖ ≤ B/X := by
  let g (n : ℕ) := 1 / (n:ℝ)^2
  have hg (n : ℕ) : 0 ≤ g n := by unfold g; positivity
  have hs : Summable g := Real.summable_one_div_nat_pow.mpr (by decide)
  have hpos : 0 ≤ ∑' n, g n := tsum_nonneg hg
  refine ⟨1 + ∑' n, g n,by positivity,?_⟩
  filter_upwards [tail_point f,eventually_gt_atTop 0] with X h hx x
  let c := fun n => amp k a X n * tone n x
  let I := Icc 1 (cut X)
  have ht : Tendsto (fun S : Finset ℕ => ∑ n ∈ S, c n) atTop (𝓝 (lineVal k a X x)) :=
    line_hasSum f hx x
  rw [norm_sub_rev]
  refine le_of_tendsto ((ht.sub_const (poly k a X x)).norm) ?_
  filter_upwards [eventually_ge_atTop I] with S hS
  change ‖(∑ n ∈ S, c n) - ∑ n ∈ I, c n‖ ≤ _
  rw [← sum_sdiff_eq_sub hS]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ S \ I, (1/X)*g n := by
      refine sum_le_sum fun n hn => ?_
      rcases Nat.eq_zero_or_pos n with rfl|h0
      · simp [c,amp,f.zero,g]
      have hu : cut X < n := lt_of_not_ge fun hn' =>
        (mem_sdiff.mp hn).2 (mem_Icc.mpr ⟨h0,hn'⟩)
      unfold c
      rw [norm_mul,tone_norm,mul_one]
      exact h n hu
    _ = 1/X * ∑ n ∈ S \ I, g n := (mul_sum _ _ _).symm
    _ ≤ 1/X * ∑' n, g n := mul_le_mul_of_nonneg_left
      (hs.sum_le_tsum _ fun n _ => hg n) (by positivity)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div,one_mul]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hx.le

structure Bounds (k : ℕ) (a : ℕ → ℂ) (J X : ℝ) : Prop where
  one : 1 ≤ J
  raw : ∀ x, ‖lineVal k a X x‖ ≤ J
  truncated : ∀ x, ‖poly k a X x‖ ≤ J
  error : ∀ x, ‖poly k a X x - lineVal k a X x‖ ≤ J/X
  total : (dataAt k a X).total ≤ J

theorem bounds (f : Wave N k a) : ∃ J : ℝ, 1 ≤ J ∧ ∀ᶠ X : ℝ in atTop, Bounds k a J X := by
  obtain ⟨B,hB,h⟩ := tail_uniform f
  obtain ⟨C,hC,h'⟩ := line_bound f
  obtain ⟨D,hD,h''⟩ := total_limit f
  let J := 1+B+C+D
  have hJ : 1 ≤ J := by unfold J; linarith
  refine ⟨J,hJ,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with X he hx
  have hp := zero_lt_one.trans_le hx
  refine ⟨hJ,fun x => (h' X hp x).trans ?_,?_,fun x => (he x).trans ?_,(h'' X hp).trans ?_⟩
  · unfold J; linarith
  · intro x
    refine (norm_le_norm_sub_add _ (lineVal k a X x)).trans ?_
    unfold J
    linarith only [he x,h' X hp x,div_le_self hB.le hx,hD]
  · exact div_le_div_of_nonneg_right (by unfold J; linarith) hp.le
  · unfold J; linarith

end OGP.Grid
end
end

section
/-! At a rational point with denominator a multiple of the level, the new
horizontal translate is a translate of the same normalized function. -/
noncomputable section
open Finset Filter
open scoped Classical Real ComplexConjugate
namespace OGP.Grid

def scale (Q : ℕ) (X : ℝ) := (Q:ℝ)^2 / X

lemma scale_pos {Q : ℕ} {X : ℝ} (hq : 0 < Q) (hx : 0 < X) : 0 < scale Q X := by
  unfold scale; positivity

lemma scale_mul (d Q : ℕ) (X : ℝ) : scale (d*Q) X = (d:ℝ)^2 * scale Q X := by
  rw [scale,scale,Nat.cast_mul,mul_pow,mul_div_assoc]

variable {N k Q c u : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {X : ℝ}

lemma scale_factor (hq : 0 < Q) (hx : 0 < X) (k : ℕ) :
    (X/Q)^k * (scale Q X)^((k:ℝ)/2) = X^((k:ℝ)/2) := by
  have hp : 0 < (Q:ℝ) := by positivity
  have he : (X/Q)^k = ((X/Q)^2)^((k:ℝ)/2) := by
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ X/Q),Nat.cast_ofNat,
      show 2*((k:ℝ)/2) = k by ring,Real.rpow_natCast]
  rw [he,← Real.mul_rpow (sq_nonneg _) (scale_pos hq hx).le]
  congr 1
  rw [scale]
  field_simp

lemma denominator (hq : 0 < Q) (hx : 0 < X) (c : ℕ) :
    (Q:ℂ) * atHeight (scale Q X) (c/(Q:ℝ)) + (-(c:ℂ)) =
      Complex.I * (↑(X/Q) : ℂ) := by
  have hn : (Q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hn' := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [atHeight,scale]
  push_cast
  field_simp
  ring

lemma action (hq : 0 < Q) (hx : 0 < X) {v : ℤ}
    (hd : (u:ℤ)*(-c)-v*Q = 1) :
    ((u:ℂ)*atHeight (scale Q X) (c/(Q:ℝ)) + v) /
      ((Q:ℂ) * atHeight (scale Q X) (c/(Q:ℝ)) + (-(c:ℂ))) =
      atHeight X (u/(Q:ℝ)) := by
  have hn : (Q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hn' := Complex.ofReal_ne_zero.mpr hx.ne'
  have he : (u:ℂ)*(-c)-(v:ℂ)*Q = 1 := by exact_mod_cast hd
  rw [denominator hq hx,atHeight,scale,atHeight]
  push_cast
  field_simp
  linear_combination -(Q:ℂ)*he - (Q:ℂ)*Complex.I_sq

lemma transform (f : Form N k χ a) (hq : 0 < Q) (hx : 0 < X) (hN : N ∣ Q)
    (huc : (c:ℤ)*u ≡ -1 [ZMOD (Q:ℤ)]) :
    ‖χ (-(c:ZMod N))‖ = 1 ∧
    lineVal k a X (u/(Q:ℝ)) = χ (-(c:ZMod N)) * Complex.I^k *
      lineVal k a (scale Q X) (c/(Q:ℝ)) := by
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp huc
  have hd : (u:ℤ)*(-c)-v*Q = 1 := by linear_combination hv
  have hw := Int.natCast_dvd_natCast.mpr hN
  constructor
  · simpa only [Int.cast_neg,Int.cast_natCast] using char_unit χ hd hw
  have h := f.modular _ _ _ _ hd hw _ (height_pos (scale_pos hq hx) (c/(Q:ℝ)))
  push_cast at h
  rw [action hq hx hd,denominator hq hx,mul_pow] at h
  have hp := scale_pos hq hx
  have h₁ : (↑(X^((k:ℝ)/2)) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : X^((k:ℝ)/2) ≠ 0)
  have h₂ : (↑((scale Q X)^((k:ℝ)/2)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have he : (↑(X/Q) : ℂ)^k * (↑((scale Q X)^((k:ℝ)/2)) : ℂ) = (↑(X^((k:ℝ)/2)) : ℂ) := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_mul,scale_factor hq hx]
  rw [lineVal,lineVal,h]
  field_simp
  linear_combination χ (-(c:ZMod N)) *
    series a (atHeight (scale Q X) (c/(Q:ℝ))) * he

end OGP.Grid
end
end

section
/-!
The offset 1/N makes both denominators multiples of the level.
For the two translates the lower right entries can be chosen in ratio d.
-/
noncomputable section
open Finset Filter MaassReduction.Harcos
open scoped Classical Real ComplexConjugate
namespace OGP.Grid

variable {N q d b m c j A : ℕ}

lemma combined_unit (hd : d.Coprime N) (hb : b.Coprime d) :
    (d+b*N).Coprime (d*N) :=
  Nat.coprime_mul_iff_right.mpr
    ⟨Nat.coprime_self_add_left.mpr (hb.mul_left hd.symm), (Nat.coprime_add_mul_right_left _ _ _).mpr hd⟩

def invCondition (N d q m j : ℕ) : Prop :=
  ((1:ℕ):ZMod q) * (↑(d*N))^2 * m * j = -1

def matchD (Q c u : ℕ) := (c:ℤ)*u ≡ -1 [ZMOD (Q:ℤ)]

def aligned (N d b q A m j : ℕ) : Prop :=
  matchD (q*(d*N)) (d*N*j+q*A) (m*(d*N)+(d+b*N)*q)

lemma aligned_second (he : aligned N d b q A m j) :
    matchD (q*N) (d*(d*N*j+q*A)) (m*N+q) := by
  unfold aligned matchD at he
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp he
  refine Int.modEq_iff_dvd.mpr ⟨d*v+(b:ℤ)*(d*N*j+q*A),?_⟩
  push_cast at hv ⊢
  linear_combination hv

lemma choose_grid (hq : q.Prime) (hN : 0 < N) (hN' : N < q) (hd : 0 < d)
    (hd' : d < q) (hc : d.Coprime N) (hb : b.Coprime d) :
    ∃ (e : Equiv.Perm (ZMod q)) (A : ℕ), ∀ m ∈ range q, m ≠ 0 →
      aligned N d b q A m (e m).val := by
  let : Fact q.Prime := ⟨hq⟩
  have hu := (Crt.prime_coprime hq hd hd').mul_right (Crt.prime_coprime hq hN hN')
  obtain ⟨e,he⟩ := Crt.permutation (N := 1) (Nat.coprime_one_right _) hu
  obtain ⟨A,hA⟩ := Crt.choose_shift (N := 1) (Nat.mul_pos hd hN) (Nat.coprime_one_right _)
    hu (combined_unit hc hb)
  refine ⟨e,A,fun m hm h => ?_⟩
  have hm' : (m:ZMod q) ≠ 0 := fun hh => h (by
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hm),ZMod.val_zero] using congrArg ZMod.val hh)
  have hj : invCondition N d q m (e m).val := by
    rw [invCondition,ZMod.natCast_val,ZMod.cast_id]
    exact he _ hm'
  have hi := (Crt.congruences hu hA hj).1
  simp only [Nat.cast_one,one_mul] at hi
  unfold aligned matchD
  push_cast
  exact hi

lemma forward_rat (hN : 0 < N) (hq : 0 < q) (hd : 0 < d) (m b : ℕ) :
    ((m*(d*N)+(d+b*N)*q:ℕ):ℝ)/(↑(q*(d*N)):ℝ) = (m:ℝ)/q + 1/N + (b:ℝ)/d := by
  push_cast
  field_simp
  ring

lemma base_rat (hN : 0 < N) (hq : 0 < q) (m : ℕ) :
    ((m*N+q:ℕ):ℝ)/(↑(q*N):ℝ) = (m:ℝ)/q + 1/N := by
  push_cast
  field_simp

lemma back_rat (hN : 0 < N) (hq : 0 < q) (hd : 0 < d) (j A : ℕ) :
    ((d*N*j+q*A:ℕ):ℝ)/(↑(q*(d*N)):ℝ) = (j:ℝ)/q + A/(↑(d*N):ℝ) ∧
    ((d*(d*N*j+q*A):ℕ):ℝ)/(↑(q*N):ℝ) = (d:ℝ)^2*((j:ℝ)/q + A/(↑(d*N):ℝ)) := by
  push_cast
  constructor <;> field_simp

end OGP.Grid
end
end

section
/-! Transport of the product, including the character and weight factors. -/
noncomputable section
open Finset Filter MaassReduction.Harcos
open scoped Classical Real ComplexConjugate
namespace OGP.Grid

def cross (P : ℝ → ℂ) (N d b q m : ℕ) :=
  P ((m:ℝ)/q+1/N+(b:ℝ)/d) * conj (P ((m:ℝ)/q+1/N))

def dual (P R : ℝ → ℂ) (d q : ℕ) (t : ℝ) (j : ℕ) :=
  P ((j:ℝ)/q+t) * conj (R ((d:ℝ)^2*((j:ℝ)/q+t)))

variable {N k q d b m j A : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {X : ℝ}

lemma cancel_factor {w : ℂ} (hw : ‖w‖ = 1) (k : ℕ) (v x y : ℂ) :
    (w * Complex.I ^ k * x) * conj (v * w * Complex.I ^ k * y) = conj v * (x * conj y) := by
  have h1 : ‖w * Complex.I ^ k‖ = 1 := by rw [norm_mul,norm_pow,hw,Complex.norm_I,one_pow,one_mul]
  have he : w * Complex.I ^ k * conj (w * Complex.I ^ k) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h1,one_pow,Complex.ofReal_one]
  rw [mul_assoc v w,map_mul,map_mul]
  calc
    _ = (w * Complex.I ^ k * conj (w * Complex.I ^ k)) * (conj v * (x * conj y)) := by ring
    _ = _ := by rw [he,one_mul]

lemma transport (f : Form N k χ a) (hx : 0 < X) (hq : 0 < q) (hd : 0 < d)
    (he : aligned N d b q A m j) :
    let Y := scale (q*N) X
    cross (lineVal k a X) N d b q m =
      conj (χ (d:ZMod N)) *
        dual (lineVal k a ((d:ℝ)^2 * Y)) (lineVal k a Y) d q (A/(↑(d*N):ℝ)) j := by
  intro Y
  have hN := f.level
  obtain ⟨hw,h₁⟩ := transform f (Nat.mul_pos hq (Nat.mul_pos hd hN)) hx
    (dvd_mul_of_dvd_right (dvd_mul_left N d) q) he
  have h₂ := (transform f (Nat.mul_pos hq hN) hx (dvd_mul_left N q) (aligned_second he)).2
  have ht := back_rat hN hq hd j A
  have hs : scale (q*(d*N)) X = (d:ℝ)^2 * Y := by
    rw [show q*(d*N) = d*(q*N) by ring,scale_mul]
  rw [forward_rat hN hq hd,ht.1,hs] at h₁
  rw [base_rat hN hq,ht.2,Nat.cast_mul d,← mul_neg,map_mul] at h₂
  rw [cross,h₁,h₂,dual]
  exact cancel_factor hw k (χ (d:ZMod N)) _ _

lemma character_unit (χ : DirichletCharacter ℂ N) (hc : d.Coprime N) :
    ‖conj (χ (d:ZMod N))‖ = 1 := by
  rw [Complex.norm_conj]
  have hu := (ZMod.isUnit_iff_coprime d N).mpr hc
  exact χ.unit_norm_eq_one hu.unit

theorem transport_grid (f : Form N k χ a) (hx : 0 < X) (hq : q.Prime) (hN : N < q)
    (hd : 0 < d) (hd' : d < q) (hc : d.Coprime N) (hb : b.Coprime d) :
    let Y := scale (q*N) X
    ∃ (e : Equiv.Perm (ZMod q)) (t : ℝ), ∀ m ∈ range q, m ≠ 0 →
      cross (lineVal k a X) N d b q m = conj (χ (d:ZMod N)) *
        dual (lineVal k a ((d:ℝ)^2 * Y)) (lineVal k a Y) d q t (e m).val := by
  intro Y
  obtain ⟨e,A,he⟩ := choose_grid hq f.level hN hd hd' hc hb
  exact ⟨e,A/(↑(d*N):ℝ),fun m hm hm' => transport f hx hq.pos hd (he m hm hm')⟩

end OGP.Grid
end
end

section
/-!
Finite Fourier analysis of products on rational grids. The fibre grouping
is adapted from MaassReduction.Harcos.phase_grid (Goldbach-Proofs,
Apache-2.0). The two heights and the frequency multiplier are independent.
-/
noncomputable section
open Finset Filter MaassReduction.Harcos DeltaShift
open scoped Classical Real ComplexConjugate
namespace OGP.Grid

def sampled (k : ℕ) (a : ℕ → ℂ) (X Y : ℝ) (r d b : ℕ) (t : ℝ) (q m : ℕ) :=
  poly k a X ((m:ℝ)/q + t + (b:ℝ)/d) * conj (poly k a Y (r*((m:ℝ)/q+t)))

def baseFreq (k : ℕ) (a : ℕ → ℂ) (X Y : ℝ) (r d b : ℕ) :=
  ∑ i ∈ Icc 1 (cut X), ∑ j ∈ Icc 1 (cut Y), if i = r*j then
    amp k a X i * conj (amp k a Y j) * phase d ((i:ℤ)*b) else 0

lemma tone_mul (n r : ℕ) (x : ℝ) : tone n (r*x) = tone (r*n) x := by
  unfold tone
  push_cast
  congr 1
  ring

lemma tone_cancel (n : ℕ) (x : ℝ) : tone n x * conj (tone n x) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,tone_norm,one_pow,Complex.ofReal_one]

lemma frequency_term (i j r d b q m : ℕ) (t : ℝ) (u v : ℂ) :
    (u * tone i ((m:ℝ)/q+t+(b:ℝ)/d)) * conj (v * tone j (r*((m:ℝ)/q+t))) =
    (u * conj v * phase d ((i:ℤ)*b) * (tone i t * conj (tone (r*j) t))) *
      phase q (((i:ℤ)-↑(r*j:ℕ))*m) := by
  rw [tone_mul,tone_add,tone_add,tone_add,tone_rat,tone_rat,tone_rat,
    sub_mul,sub_eq_add_neg,phase_add,phase_neg]
  simp only [map_mul]
  ring

theorem spectrum_product (k : ℕ) (a : ℕ → ℂ) (X Y : ℝ) (r d b : ℕ) (t : ℝ)
    {D : ℕ} (hx : cut X ≤ D) (hy : r*cut Y ≤ D) :
    ∃ c : ℤ → ℂ, c 0 = baseFreq k a X Y r d b ∧
      ∀ q : ℕ, evaluate D c q = sampled k a X Y r d b t q := by
  let S := Icc 1 (cut X) ×ˢ Icc 1 (cut Y)
  let l (v : ℕ × ℕ) := (v.1:ℤ) - ↑(r*v.2:ℕ)
  let w (v : ℕ × ℕ) := amp k a X v.1 * conj (amp k a Y v.2) * phase d ((v.1:ℤ)*b) *
    (tone v.1 t * conj (tone (r*v.2) t))
  have hm (v) (hv : v ∈ S) : l v ∈ DeltaShift.spectrum D := by
    obtain ⟨hi,hj⟩ := mem_product.mp hv
    have h₁ := (mem_Icc.mp hi).2.trans hx
    have h₂ := (Nat.mul_le_mul_left r (mem_Icc.mp hj).2).trans hy
    rw [DeltaShift.spectrum,mem_Icc]
    unfold l
    omega
  refine ⟨fun z => ∑ v ∈ S.filter (fun v => l v = z), w v,?_,?_⟩
  · dsimp only [S]
    rw [sum_filter,sum_product,baseFreq]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    dsimp only [l,w]
    simp only [sub_eq_zero,Int.ofNat_inj]
    split
    next h => rw [h,tone_cancel,mul_one]
    · rfl
  intro q
  funext m
  let F (v : ℕ × ℕ) := w v * phase q (l v * m)
  rw [sampled,poly,poly,map_sum,sum_mul_sum,evaluate]
  refine Eq.trans (b := ∑ v ∈ S, F v) ?_ ?_
  · rw [← sum_fiberwise_of_maps_to hm F]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun v hv => by rw [← (mem_filter.mp hv).2]
  · dsimp only [S]
    rw [sum_product]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      (frequency_term i j r d b q m t _ _).symm

end OGP.Grid
end
end

section
/-! Identification of the zero frequency and exact quadrature on the shorter side. -/
noncomputable section
open Finset Filter MaassReduction.Harcos DeltaShift OGP.Gain.Pairs
open scoped Classical Real ComplexConjugate
namespace OGP.Grid

def mode (k : ℕ) (a : ℕ → ℂ) (X : ℝ) (d b : ℕ) :=
  fourierMass (dataAt k a X).s (dataAt k a X).w d b

def main (k : ℕ) (a : ℕ → ℂ) (Y : ℝ) (d : ℕ) :=
  baseFreq k a ((d:ℝ)^2 * Y) Y (d^2) 1 0

lemma base_mode (k : ℕ) (a : ℕ → ℂ) (X : ℝ) (d b : ℕ) :
    baseFreq k a X X 1 d b = mode k a X d b := by
  rw [baseFreq,mode,fourierMass]
  refine sum_congr rfl fun n hn => ?_
  change n ∈ Icc 1 (cut X) at hn
  rw [sum_eq_single_of_mem n hn]
  · rw [one_mul,ite_eq_left rfl,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rfl
  · exact fun j _ h => ite_eq_right (by rw [one_mul]; exact h.symm)

lemma main_one (k : ℕ) (a : ℕ → ℂ) (X : ℝ) :
    main k a X 1 = mode k a X 1 0 := by
  rw [main,Nat.cast_one,one_pow,one_mul,one_pow,base_mode]

lemma mode_zero (k : ℕ) (a : ℕ → ℂ) (X : ℝ) :
    mode k a X 1 0 = (dataAt k a X).total := by
  simp only [mode,fourierMass,Nat.cast_zero,mul_zero,phase_zero,mul_one,
    Sample.total,Complex.ofReal_sum]

theorem cross_modes (k : ℕ) (a : ℕ → ℂ) (X : ℝ) (N d b : ℕ) :
    ∃ c : ℤ → ℂ, c 0 = mode k a X d b ∧
      ∀ q : ℕ, evaluate (cut X) c q = cross (poly k a X) N d b q := by
  obtain ⟨c,hc,he⟩ := spectrum_product k a X X 1 d b (1/N) le_rfl (by rw [one_mul])
  refine ⟨c,hc.trans (base_mode _ _ _ _ _),fun q => ?_⟩
  rw [he]
  funext m
  rw [sampled,cross,Nat.cast_one,one_mul]

lemma exact_mode {D q : ℕ} (h : D < q) (c : ℤ → ℂ) :
    average q (evaluate D c q) = c 0 := by
  have hq := (Nat.zero_le _).trans_lt h
  rw [quadrature _ _ hq]
  have h0 : (0:ℤ) ∈ (DeltaShift.spectrum D).filter (fun i => (q:ℤ) ∣ i) :=
    mem_filter.mpr ⟨mem_Icc.mpr (by omega),dvd_zero _⟩
  refine sum_eq_single_of_mem _ h0 ?_
  intro j hj hj0
  obtain ⟨hj,hd⟩ := mem_filter.mp hj
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  have hu := Nat.le_of_dvd (Int.natAbs_pos.mpr hj0) (Int.natCast_dvd.mp hd)
  omega

theorem dual_average (k : ℕ) (a : ℕ → ℂ) (Y : ℝ) (d q : ℕ) (t : ℝ)
    (h₁ : cut ((d:ℝ)^2 * Y) < q) (h₂ : d^2 * cut Y < q) :
    average q (dual (poly k a ((d:ℝ)^2 * Y)) (poly k a Y) d q t) = main k a Y d := by
  let D := max (cut ((d:ℝ)^2 * Y)) (d^2 * cut Y)
  obtain ⟨c,hc,he⟩ := spectrum_product k a ((d:ℝ)^2 * Y) Y (d^2) 1 0 t
    (D := D) (le_max_left _ _) (le_max_right _ _)
  have hu := exact_mode (max_lt h₁ h₂) c
  rw [he,hc] at hu
  have hf : sampled k a ((d:ℝ)^2 * Y) Y (d^2) 1 0 t q =
      dual (poly k a ((d:ℝ)^2 * Y)) (poly k a Y) d q t := by
    funext m
    rw [sampled,dual,Nat.cast_zero,zero_div,add_zero,Nat.cast_pow]
  rw [hf] at hu
  exact hu

end OGP.Grid
end
end

section
/-! Comparison on both sides of the rational transformation. The sole
unmatched point of a prime grid has weight 1/q. -/
noncomputable section
open Finset Filter MaassReduction.Harcos DeltaShift
open scoped Classical Real ComplexConjugate
namespace OGP.Grid

variable {q N k d b : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {J R X Y : ℝ}

lemma avg_compare [NeZero q] (e : Equiv.Perm (ZMod q)) (f g : ℕ → ℂ) {B E : ℝ}
    (he : 0 ≤ E) (h₀ : ‖f 0‖ ≤ B) (hg : ∀ j, ‖g j‖ ≤ B)
    (h : ∀ m ∈ range q, m ≠ 0 → ‖f m - g (e m).val‖ ≤ E) :
    ‖average q f - average q g‖ ≤ 2*B/q + E := by
  have hq : 0 < q := NeZero.pos _
  have hn : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  let F (m : ℕ) := f m - g (e m).val
  rw [average,average,← Crt.range_sum e g,← sub_div,← sum_sub_distrib,norm_div,
    Complex.norm_natCast,div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne']
  have hz := mem_range.mpr hq
  have hsum : ‖∑ m ∈ (range q).erase 0, F m‖ ≤ E*q := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ E ?_).trans ?_)
    · exact fun m hm => h m (mem_erase.mp hm).2 (mem_erase.mp hm).1
    rw [nsmul_eq_mul,mul_comm E]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_erase_le.trans_eq (card_range _))) he
  change ‖∑ m ∈ range q, F m‖ ≤ _
  rw [← add_sum_erase _ F hz,two_mul]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h₀ (hg _))) hsum)

lemma prod_approx {x y u v : ℂ} (hR : 0 < R) (hx : ‖x‖ ≤ J) (hv : ‖v‖ ≤ J)
    (hxu : ‖x-u‖ ≤ J/R) (hyv : ‖y-v‖ ≤ J/R) :
    ‖x * conj y - u * conj v‖ ≤ 2*J^2/R := by
  have hj : 0 ≤ J := (norm_nonneg x).trans hx
  rw [show x * conj y - u * conj v = x * conj (y-v) + (x-u) * conj v by rw [map_sub]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
  exact (add_le_add (mul_le_mul hx hyv (norm_nonneg _) hj)
    (mul_le_mul hxu hv (norm_nonneg _) (by positivity))).trans_eq (by ring)

lemma product_bd {x y : ℂ} (hx : ‖x‖ ≤ J) (hy : ‖y‖ ≤ J) :
    ‖x * conj y‖ ≤ J^2 := by
  rw [norm_mul,Complex.norm_conj,sq]
  exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

lemma Bounds.restrict (h : Bounds k a J X) (hr : 0 < R) (hx : R ≤ X) (x : ℝ) :
    ‖poly k a X x - lineVal k a X x‖ ≤ J/R :=
  (h.error x).trans (div_le_div_of_nonneg_left (zero_le_one.trans h.one) hr hx)

lemma cross_bd (h : Bounds k a J X) (N d b q m : ℕ) :
    ‖cross (poly k a X) N d b q m‖ ≤ J^2 := by
  unfold cross
  exact product_bd (h.truncated _) (h.truncated _)

lemma cross_err (h : Bounds k a J X) (hr : 0 < R) (hx : R ≤ X) (N d b q m : ℕ) :
    ‖cross (poly k a X) N d b q m - cross (lineVal k a X) N d b q m‖ ≤ 2*J^2/R := by
  unfold cross
  exact prod_approx hr (h.truncated _) (h.raw _) (h.restrict hr hx _) (h.restrict hr hx _)

lemma dual_err (h : Bounds k a J X) (h' : Bounds k a J Y) (hr : 0 < R) (hx : R ≤ X) (hy : R ≤ Y)
    (d q : ℕ) (t : ℝ) (m : ℕ) :
    ‖dual (lineVal k a X) (lineVal k a Y) d q t m - dual (poly k a X) (poly k a Y) d q t m‖ ≤
      2*J^2/R := by
  rw [norm_sub_rev]
  unfold dual
  exact prod_approx hr (h.truncated _) (h'.raw _) (h.restrict hr hx _) (h'.restrict hr hy _)

lemma near_dual (f : Form N k χ a) (hq : q.Prime) (hN : N < q) (hd : 0 < d)
    (hd' : d < q) (hc : d.Coprime N) (hb : b.Coprime d) (hr : 0 < R)
    (hx : R ≤ X) (hy : R ≤ Y) (he : Y = scale (q*N) X)
    (h₁ : Bounds k a J X) (h₂ : Bounds k a J Y) (h₃ : Bounds k a J ((d:ℝ)^2 * Y)) :
    ∃ t : ℝ, ‖average q (cross (poly k a X) N d b q) -
      average q (fun j => conj (χ (d:ZMod N)) *
        dual (poly k a ((d:ℝ)^2 * Y)) (poly k a Y) d q t j)‖ ≤
        2*J^2/q + 4*J^2/R := by
  obtain ⟨e,t,ht⟩ := transport_grid f (hr.trans_le hx) hq hN hd hd' hc hb
  rw [← he] at ht
  have hc' := character_unit χ hc
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hz : R ≤ (d:ℝ)^2*Y := hy.trans
    (le_mul_of_one_le_left (hr.trans_le hy).le (one_le_pow₀ hd1))
  let : NeZero q := ⟨hq.ne_zero⟩
  let F := cross (poly k a X) N d b q
  let G (j) := conj (χ (d:ZMod N)) * dual (poly k a ((d:ℝ)^2 * Y)) (poly k a Y) d q t j
  refine ⟨t,avg_compare (E := 4*J^2/R) (B := J^2) e F G (by positivity)
    (cross_bd h₁ N d b q 0) (fun j => ?_) ?_⟩
  · unfold G
    rw [norm_mul,hc',one_mul,dual]
    exact product_bd (h₃.truncated _) (h₂.truncated _)
  intro m hm hm0
  refine (norm_sub_le_norm_sub_add_norm_sub (F m) (cross (lineVal k a X) N d b q m)
    (G (e m).val)).trans ?_
  refine (add_le_add (cross_err h₁ hr hx N d b q m) ?_).trans_eq
    (show 2*J^2/R + 2*J^2/R = 4*J^2/R by ring)
  unfold G
  rw [ht m hm hm0,← mul_sub,norm_mul,hc',one_mul]
  exact dual_err h₃ h₂ hr hz hy d q t _

end OGP.Grid
end
end

section
/-! Most prime grids see the zero mode accurately. A single choice suffices
for any two phases at the same denominator. -/
noncomputable section
open Finset Filter MaassReduction.Harcos DeltaShift
open scoped Classical Real ComplexConjugate
namespace OGP.Grid

variable {q N k d b : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {J R X Y : ℝ}

lemma average_mul (q : ℕ) (z : ℂ) (f : ℕ → ℂ) :
    average q (fun m => z * f m) = z * average q f := by
  rw [average,average,← mul_sum,mul_div_assoc]

theorem sampled_main (f : Form N k χ a) (hq : q.Prime) (hN : N < q) (hd : 0 < d)
    (hd' : d < q) (hc : d.Coprime N) (hb : b.Coprime d) (hr : 0 < R)
    (hx : R ≤ X) (hy : R ≤ Y) (he : Y = scale (q*N) X)
    (h₁ : Bounds k a J X) (h₂ : Bounds k a J Y) (h₃ : Bounds k a J ((d:ℝ)^2 * Y))
    (hc₁ : cut ((d:ℝ)^2 * Y) < q) (hc₂ : d^2 * cut Y < q) (hrq : R ≤ q) :
    ‖average q (cross (poly k a X) N d b q) - conj (χ (d:ZMod N)) * main k a Y d‖ ≤
       6*J^2/R := by
  obtain ⟨t,ht⟩ := near_dual f hq hN hd hd' hc hb hr hx hy he h₁ h₂ h₃
  rw [average_mul,dual_average k a Y d q t hc₁ hc₂] at ht
  exact ht.trans ((add_le_add (div_le_div_of_nonneg_left (by positivity) hr hrq)
    le_rfl).trans_eq (by ring))

def residual (k : ℕ) (a : ℕ → ℂ) (X : ℝ) (N d b q : ℕ) :=
  ‖average q (cross (poly k a X) N d b q) - mode k a X d b‖

lemma residual_sum (h : Bounds k a J X) (N d b : ℕ) {P : Finset ℕ} {L : ℕ}
    (hD : cut X ≤ L^2) (hp : ∀ r ∈ P, Nat.Prime r ∧ L < r) {S : ℝ}
    (hs : 0 ≤ S) (hS : 2 * (cut X:ℝ) + 1 ≤ S^2) :
    ∑ q ∈ P, residual k a X N d b q ≤ S * J^2 := by
  obtain ⟨c,hc,he⟩ := cross_modes k a X N d b
  refine le_trans ?_ ((alias_total hD hp c).trans (coeff_norm (sq_nonneg J)
    (fun r m _ => by rw [he]; exact cross_bd h N d b r m) hs hS))
  refine sum_le_sum fun q hq => ?_
  have hz : (0:ℤ) ∈ (DeltaShift.spectrum (cut X)).filter (fun j => (q:ℤ) ∣ j) :=
    mem_filter.mpr ⟨mem_Icc.mpr (by omega), dvd_zero _⟩
  rw [residual,← he,← hc,quadrature _ _ (hp q hq).1.pos,← add_sum_erase _ c hz,add_sub_cancel_left]
  exact norm_sum_le _ _

structure Plenty (R X : ℝ) (P : Finset ℕ) : Prop where
  pos : 0 < R
  card : R^57 ≤ P.card
  primes : ∀ q ∈ P, Nat.Prime q ∧ ⌊R^59⌋₊ < q
  radii : cut X ≤ ⌊R^59⌋₊^2
  cost : 2 * (cut X:ℝ) + 1 ≤ (2*R^56)^2

lemma Plenty.choose_two {P : Finset ℕ} (h : Plenty R X P) (B : Bounds k a J X)
    (N d b c : ℕ) :
    ∃ q ∈ P, residual k a X N d b q ≤ 4*J^2/R ∧ residual k a X N d c q ≤ 4*J^2/R := by
  have hr := h.pos
  have hp : P.Nonempty := card_pos.mp ((Nat.cast_pos (α := ℝ)).mp
    ((show 0 < R^57 by positivity).trans_le h.card))
  have hh (t : ℕ) := residual_sum B N d t h.radii h.primes (by positivity) h.cost
  have hu : (∑ q ∈ P, (residual k a X N d b q + residual k a X N d c q)) ≤
      ∑ _q ∈ P, 4*J^2/R := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    refine (add_le_add (hh b) (hh c)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.card (by positivity))
    apply le_of_eq
    field_simp
    ring
  obtain ⟨q,hq,hqq⟩ := exists_le_of_sum_le hp hu
  exact ⟨q,hq,(le_add_of_nonneg_right (norm_nonneg _)).trans hqq,
    (le_add_of_nonneg_left (norm_nonneg _)).trans hqq⟩

end OGP.Grid
end
end

section
/-! A supply of prime denominators on either side of a prescribed scale. -/
noncomputable section
open Finset Filter OGP.Gain.Pairs
open scoped Classical Real
namespace OGP.Grid

variable {R U V : ℝ}

def theta (x : ℝ) := ∑ n ∈ range (⌊x⌋₊+1), pl n

lemma grid_log (h : 16384 ≤ R) : Real.log (2*R^63) ≤ R := by
  have h₀ : 0 < R := by linarith
  have hs : 128 ≤ √R := (Real.le_sqrt (by norm_num) h₀.le).mpr (by norm_num; exact h)
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h₀)
  rw [Real.log_sqrt h₀.le] at hl
  have hu : 2*R^63 ≤ R^64 := by rw [pow_succ' R 63,mul_le_mul_iff_left₀ (by positivity)]; linarith
  refine (Real.log_le_log (by positivity) hu).trans ?_
  rw [Real.log_pow,Nat.cast_ofNat]
  nlinarith only [hl,Real.sq_sqrt h₀.le,mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg R)]

lemma grid_theta : ∀ᶠ R : ℝ in atTop, ∀ U : ℝ, 16 ≤ U → U ≤ R^63 →
    ‖theta U - (⌊U⌋₊:ℂ)‖ ≤ R^35 := by
  obtain ⟨C,hC,h⟩ := untwisted
  filter_upwards [eventually_ge_atTop C,eventually_ge_atTop 16384] with R hR hr U hu hv
  have h₀ : 1 ≤ R := by linarith
  have hu' : 16 ≤ ⌊U⌋₊ := Nat.le_floor (by push_cast; exact hu)
  have h1 : (1:ℝ) ≤ ⌊U⌋₊ := by exact_mod_cast (by omega : 1 ≤ ⌊U⌋₊)
  have hf := (Nat.floor_le (by linarith : 0 ≤ U)).trans hv
  have hs : (⌊U⌋₊:ℝ)^(1/2:ℝ) ≤ R^32 := by
    rw [← Real.sqrt_eq_rpow,Real.sqrt_le_iff]
    exact ⟨by positivity, by rw [← pow_mul]; exact hf.trans (pow_le_pow_right₀ h₀ (by decide))⟩
  have hl : Real.log (2*⌊U⌋₊) ≤ R :=
    (Real.log_le_log (by linarith) (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 2))).trans
      (grid_log hr)
  refine (h _ hu').trans ?_
  exact (mul_le_mul (mul_le_mul hR hs (by positivity) (by positivity))
    (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hl 2) (sq_nonneg _) (by positivity)).trans_eq
      (by ring)

lemma theta_diff (h : U ≤ V) :
    theta V - theta U = ∑ q ∈ band U V, (Real.log q:ℂ) := by
  have hs : range (⌊U⌋₊+1) ⊆ range (⌊V⌋₊+1) :=
    range_mono (Nat.succ_le_succ (Nat.floor_mono h))
  have he : range (⌊V⌋₊+1) \ range (⌊U⌋₊+1) = window U V := by
    apply Finset.ext; intro n
    simp only [Finset.mem_sdiff,mem_range,window,mem_Ioc]
    omega
  rw [theta,theta,← sum_sdiff_eq_sub hs,he,band,sum_filter]
  rfl

lemma theta_count (h : U ≤ V) (hu : 0 ≤ U) (hl : Real.log V ≤ R) :
    ‖theta V - theta U‖ ≤ (band U V).card * R := by
  rw [theta_diff h]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ R ?_).trans_eq (nsmul_eq_mul _ _))
  intro q hq
  obtain ⟨hq,_,hq'⟩ := (mem_band hu (hu.trans h)).mp hq
  have h1 : (1:ℝ) ≤ q := by exact_mod_cast hq.pos
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.log_nonneg h1)]
  exact (Real.log_le_log (zero_lt_one.trans_le h1) hq').trans hl

lemma many : ∀ᶠ R : ℝ in atTop, ∀ U V : ℝ, 16 ≤ U → V ≤ R^63 → R^59 ≤ V-U →
    R^57 ≤ (band U V).card := by
  filter_upwards [eventually_ge_atTop 16384,grid_theta] with R hr h U V hu hv hw
  have hr' : 1 ≤ R := by linarith
  have hr0 := zero_lt_one.trans_le hr'
  have huv : U ≤ V := sub_nonneg.mp ((by positivity : 0 ≤ R^59).trans hw)
  have hp : 0 < V := by linarith
  have hl : Real.log V ≤ R := by
    refine (Real.log_le_log hp hv).trans ?_
    exact (Real.log_le_log (by positivity : 0 < R^63) (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2))).trans
      (grid_log hr)
  have ht := (norm_sub_le_norm_sub_add_norm_sub (⌊V⌋₊:ℂ) (theta V) (⌊U⌋₊:ℂ)).trans
    (add_le_add ((norm_sub_rev _ _).le.trans (h V (hu.trans huv) hv))
      ((norm_sub_le_norm_sub_add_norm_sub _ (theta U) _).trans
        (add_le_add (theta_count huv (by linarith) hl) (h U hu (huv.trans hv)))))
  rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at ht
  have hh : 4*R^58 ≤ R^59 := by
    rw [pow_succ' R 58,mul_le_mul_iff_left₀ (by positivity)]
    linarith
  apply (mul_le_mul_iff_left₀ hr0).mp
  rw [← pow_succ,show 57+1 = 58 by decide]
  linarith only [ht,le_abs_self ((⌊V⌋₊:ℝ) - ⌊U⌋₊),Nat.floor_le (by linarith : 0 ≤ U),
    Nat.lt_floor_add_one V,hw,hh,pow_le_pow_right₀ hr' (by decide : 35 ≤ 58),
    one_le_pow₀ hr' (n := 58)]

end OGP.Grid
end
end

section
/-! The primal radius is below the square of the smallest grid size.
The two radii in the transformed product are smaller than a single grid. -/
noncomputable section
open Finset Filter OGP.Gain.Pairs
open scoped Classical Real
namespace OGP.Grid
variable {N d q : ℕ} {R X Y : ℝ}

lemma cut_le {m n : ℕ} (hr : 1 ≤ R) (hx : 0 ≤ X) (h : X ≤ R^m) (hm : m*11 ≤ n*10) :
    (cut X:ℝ) ≤ R^n := by
  refine (Nat.floor_le (Real.rpow_nonneg hx (11/10:ℝ))).trans
    ((Real.rpow_le_rpow hx h (by norm_num : (0:ℝ) ≤ 11/10)).trans ?_)
  rw [← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans hr),← Real.rpow_natCast R n]
  apply Real.rpow_le_rpow_of_exponent_le hr
  rw [← mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℝ)<10)]
  exact_mod_cast hm

lemma primal (hr : 16 ≤ R) (hx : 0 ≤ X) (hu : X ≤ 2*R^100) :
    cut X ≤ ⌊R^59⌋₊^2 ∧ 2*(cut X:ℝ)+1 ≤ (2*R^56)^2 := by
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 < R := by linarith
  have hm : X ≤ R^101 := hu.trans (by
    rw [pow_succ' R 100]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) (by positivity))
  have ht := cut_le (n := 112) hr1 hx hm (by decide)
  have h1 := one_le_pow₀ hr1 (n := 112)
  have hl : R^58 ≤ ⌊R^59⌋₊ := by
    have hl1 := one_le_pow₀ hr1 (n := 58)
    have h : 2*R^58 ≤ R^59 := by
      rw [pow_succ' R 58]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith only [h,hl1,Nat.lt_floor_add_one (R^59)]
  constructor
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_pow]
    refine ht.trans (le_trans ?_ (pow_le_pow_left₀ (by positivity) hl 2))
    rw [← pow_mul]
    exact pow_le_pow_right₀ hr1 (by decide)
  rw [mul_pow,← pow_mul,show 56*2=112 by decide]
  linarith only [ht,h1]

lemma dual_radii (hr : 1 ≤ R) (hd : (d:ℝ) ≤ R) (hy : 0 ≤ Y) (hy' : Y ≤ R^23)
    (hq : R^59 < q) :
    cut ((d:ℝ)^2 * Y) < q ∧ d^2 * cut Y < q := by
  have hr0 := zero_lt_one.trans_le hr
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg d) hd 2
  have ht : (d:ℝ)^2 * Y ≤ R^25 :=
    (mul_le_mul hs hy' hy (by positivity)).trans_eq (by ring)
  constructor
  · apply Nat.cast_lt (α := ℝ) |>.mp
    exact (cut_le hr (by positivity) ht (by decide : 25*11 ≤ 59*10)).trans_lt hq
  apply Nat.cast_lt (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_pow]
  refine lt_of_le_of_lt ?_ hq
  exact (mul_le_mul hs (cut_le hr hy hy' (by decide : 23*11 ≤ 57*10))
    (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)

lemma y_range {z : ℝ} (hr : 16 ≤ R) (hl : 1-1/R ≤ z) (hu : z ≤ 1+1/R) :
    R^21 ≤ z^2*R^22 ∧ z^2*R^22 ≤ R^23 := by
  have hp : 0 < R := by linarith
  have hinv : 1/R ≤ 1/2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hz : 1/4 ≤ z^2 := by nlinarith only [hl,hinv]
  have hz' : z^2 ≤ 4 := by nlinarith only [hl,hu,hinv]
  constructor
  · rw [pow_succ' R 21,← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by nlinarith only [hz,hr])
  rw [pow_succ' R 22]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end OGP.Grid
end
end
