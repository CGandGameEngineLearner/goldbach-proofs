import Conjectures.Goldbach.Ogp06LocalLaw.Bilinear.Dyads

section
/-!
Prime estimates for the exchange argument. The input is the verified
twisted von Mangoldt sum and the progression estimate at modulus one.
-/
noncomputable section
open Finset Filter GoldbachSubexp
open scoped Classical
namespace OGP.Gain.Pairs
open private GoldbachSubexp.norm_prime_power_tail_le
  GoldbachSubexpMajor.norm_nat_cpow_I GoldbachSubexpMajor.nat_mul_cpow from Conjectures.Goldbach.MoebiusShiftedPrimesSubexpShift

def pl (n : ℕ) : ℂ := if n.Prime then (Real.log n:ℂ) else 0

def phase (t : ℝ) (n : ℕ) := (n:ℂ)^((t:ℂ)*Complex.I)

def tw {Q : ℕ} (χ : DirichletCharacter ℂ Q) (t : ℝ) (n : ℕ) :=
  χ (n : ZMod Q) * phase t n

lemma phase_unit (t : ℝ) {n : ℕ} (hn : 0 < n) : ‖phase t n‖ = 1 :=
  GoldbachSubexpMajor.norm_nat_cpow_I hn t

lemma tw_mul {Q : ℕ} (χ : DirichletCharacter ℂ Q) (t : ℝ) (m n : ℕ) :
    tw χ t (m*n) = tw χ t m * tw χ t n := by
  rw [tw,tw,tw,phase,GoldbachSubexpMajor.nat_mul_cpow,Nat.cast_mul,map_mul]
  unfold phase
  ring

lemma tw_bd {Q : ℕ} (χ : DirichletCharacter ℂ Q) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖tw χ t n‖ ≤ 1 := by
  rw [tw,norm_mul,phase_unit t hn,mul_one]
  exact χ.norm_le_one _

lemma prime_tail {Q : ℕ} (χ : DirichletCharacter ℂ Q) (u : ℝ) {X : ℕ} (hX : 16 ≤ X) :
    ‖(∑ n ∈ range (X+1), twistedArchCoeff χ u n) -
        ∑ n ∈ range (X+1), pl n * tw χ u n‖ ≤ 2*(X:ℝ)^(1/2:ℝ)*(Real.log X)^2 := by
  simpa only [sum_filter,pl,tw,phase,ite_mul,zero_mul,mul_assoc] using
    GoldbachSubexp.norm_prime_power_tail_le χ u X hX

theorem untwisted : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 16 ≤ X →
    ‖(∑ n ∈ range (X+1), pl n) - X‖ ≤ C*(X:ℝ)^(1/2:ℝ)*Real.log (2*X)^2 := by
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.GrhProgressionError grh_goldbach
  refine ⟨C+2,by positivity,?_⟩
  intro X hX
  have h1 : (1:ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hu := h 1 0 X one_pos (by simp) (by omega)
  rw [filter_eq_self.mpr (fun k _ => by simp only [Nat.mod_one])] at hu
  simp at hu
  have ht := prime_tail (1 : DirichletCharacter ℂ 1) 0 hX
  simp only [twistedArchCoeff,GoldbachSmoothing.twistedCoefficient,Pi.mul_apply,
    tw,phase,DirichletCharacter.modOne_eq_one',Complex.ofReal_zero,zero_mul,one_mul,
    Complex.cpow_zero,mul_one] at ht
  rw [norm_sub_rev] at ht
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add_left ht _).trans ?_)
  rw [← Complex.ofReal_sum,← Complex.ofReal_natCast X,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs]
  have hll : Real.log X ^ 2 ≤ Real.log (2*X) ^ 2 := by gcongr; linarith
  rw [Real.sqrt_eq_rpow] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left hll
    (by positivity : 0 ≤ 2*(X:ℝ)^(1/2:ℝ))]

lemma phase_log {H X Q : ℕ} (hH : 16 ≤ H) (hq : 1 ≤ Q) (hqH : Q ≤ H)
    (hxH : X ≤ H) {u : ℝ} (hu : |u| ≤ (H:ℝ)^2) :
    Real.log (2*(Q:ℝ)*(2+|u|+X))^2 ≤ (6*Real.log H)^2 := by
  have h1 : (16:ℝ) ≤ H := by exact_mod_cast hH
  have hq' : 1 ≤ (Q:ℝ) := by exact_mod_cast hq
  have hH' : (1:ℝ) ≤ H := by linarith
  have hq'' : (Q:ℝ) ≤ H := by exact_mod_cast hqH
  have hx : (X:ℝ) ≤ H := by exact_mod_cast hxH
  have ha : (1:ℝ) ≤ 2*(Q:ℝ)*(2+|u|+X) := by
    nlinarith [abs_nonneg u, Nat.cast_nonneg (α := ℝ) X]
  have hb : 2+|u|+(X:ℝ) ≤ (H:ℝ)^3 := by
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (H:ℝ))]
  refine pow_le_pow_left₀ (Real.log_nonneg ha) ?_ 2
  calc
    _ ≤ Real.log ((H:ℝ)^6) := by
      apply Real.log_le_log (zero_lt_one.trans_le ha)
      rw [show (H:ℝ)^6=(H:ℝ)^3*(H:ℝ)^3 by ring]
      have hc : 2*(Q:ℝ) ≤ (H:ℝ)^3 := by
        nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (H:ℝ))]
      gcongr
    _ = _ := by rw [Real.log_pow]; norm_num

end OGP.Gain.Pairs
end
end

section
/-! Uniform power savings at and above a chosen logarithmic threshold. -/
noncomputable section
open Finset Filter GoldbachSubexp
open scoped Classical
namespace OGP.Gain.Pairs

def price (D : ℝ) := 4*(D+4)

lemma price_big {L X D : ℝ} (hL : 36 ≤ L) (hD : 1 ≤ D) (hx : L^price D ≤ X) :
    16 ≤ X ∧ L^D ≤ X ∧ X^(3/4:ℝ)*(6*L)^2 ≤ X/L^(D+1) := by
  have h1 : 1 ≤ L := by linarith
  have hl : 0 < L := by linarith
  have he := Real.rpow_le_rpow_of_exponent_le h1 (show D ≤ price D by unfold price; linarith)
  have hd := (Real.rpow_one L).symm.le.trans (Real.rpow_le_rpow_of_exponent_le h1 hD)
  have hxl := hd.trans (he.trans hx)
  have hxp := hl.trans_le hxl
  refine ⟨by linarith,he.trans hx,?_⟩
  have hs : L^(D+4) ≤ X^(1/4:ℝ) := by
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hx (by norm_num : 0 ≤ (1/4:ℝ)))
    rw [← Real.rpow_mul hl.le,show price D * (1/4) = D+4 by unfold price; ring]
  rw [le_div_iff₀ (by positivity),mul_assoc]
  calc
    _ ≤ X^(3/4:ℝ)*(L^3 * L^(D+1)) := by
      have hle : (6*L)^2 ≤ L^3 := by nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg L)]
      gcongr
    _ = X^(3/4:ℝ)*L^(D+4) := by
      rw [show L^3=L^(3:ℝ) by simp,← Real.rpow_add hl,show 3+(D+1)=D+4 by ring]
    _ ≤ X^(3/4:ℝ)*X^(1/4:ℝ) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = X := by rw [← Real.rpow_add hxp]; norm_num

structure Saving (D : ℝ) (H : ℕ) : Prop where
  plain : ∀ (X : ℕ), X ≤ H → (Real.log H)^price D ≤ (X:ℝ) →
    ‖(∑ n ∈ range (X+1), pl n) - X‖ ≤ X/(Real.log H)^D
  twist : ∀ (X Q : ℕ), X ≤ H → (Real.log H)^price D ≤ (X:ℝ) →
    1 ≤ Q → Q ≤ H → ∀ (χ : DirichletCharacter ℂ Q) (t : ℝ),
    |t| ≤ (H:ℝ)^2 → (χ ≠ 1 ∨ (Real.log H)^(D+1) ≤ |t|) →
    ‖∑ n ∈ range (X+1), pl n * tw χ t n‖ ≤ X/(Real.log H)^D

lemma factor_absorb {C L X : ℝ} (D : ℝ) (hl : 0 < L) (hx : 0 ≤ X) (hc : C ≤ L) :
    C * (X/L^(D+1)) ≤ X/L^D := by
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  rw [Real.rpow_add_one hl.ne']
  field_simp

lemma save_eventually {D : ℝ} (hd : 1 ≤ D) : ∀ᶠ H : ℕ in atTop, Saving D H := by
  obtain ⟨C,hC,hu⟩ := untwisted
  obtain ⟨B,hB,hb⟩ := grh_twisted_vonMangoldt_sum
  filter_upwards [eventually_ge_atTop 16,logs.eventually_ge_atTop C,
    logs.eventually_ge_atTop (2*B+2),logs.eventually_ge_atTop 36] with H hH hc hb' h36
  let L := Real.log H
  have hL : 36 ≤ L := h36
  have hl : 0 < L := by linarith
  have hsmall (X : ℕ) (hx : X ≤ H) (ha : L^price D ≤ (X:ℝ)) :
      16 ≤ X ∧ (X:ℝ)^(3/4:ℝ)*(6*L)^2 ≤ X/L^(D+1) ∧
      (X:ℝ)^(1/2:ℝ)*Real.log (2*X)^2 ≤ X/L^(D+1) ∧
      (X:ℝ)^(1/2:ℝ)*Real.log X^2 ≤ X/L^(D+1) := by
    obtain ⟨h16,_,hs⟩ := price_big hL hd ha
    have hx' : (1:ℝ) ≤ X := by linarith
    have hv : Real.log X ≤ L := Real.log_le_log (by linarith) (Nat.cast_le.mpr hx)
    have hxL : Real.log (2*X) ≤ 6*L := by
      rw [Real.log_mul (by norm_num) (by linarith : (X:ℝ) ≠ 0)]
      linarith [Real.log_two_lt_d9]
    have hd' := Real.log_nonneg hx'
    have ht : (X:ℝ)^(1/2:ℝ)*Real.log (2*X)^2 ≤ X/L^(D+1) := by
      refine le_trans ?_ hs
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx' (by norm_num))
        (pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ 2*(X:ℝ))) hxL 2)
        (sq_nonneg _) (by positivity)
    exact ⟨by exact_mod_cast h16,hs,ht,le_trans (by gcongr; linarith) ht⟩
  constructor
  · intro X hx ha
    obtain ⟨h16,_,hs,_⟩ := hsmall X hx ha
    refine (hu X h16).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hs hC.le).trans
      (factor_absorb D hl (Nat.cast_nonneg _) hc)
  intro X Q hx ha hq hq' χ t ht hcond
  have : NeZero Q := ⟨Nat.one_le_iff_ne_zero.mp hq⟩
  obtain ⟨h16,hs,_,htail⟩ := hsmall X hx ha
  have hu := hb Q χ X h16 t
  have hmain : (if χ = 1 then (X:ℝ)/(1+|t|) else 0) ≤ X/L^(D+1) := by
    split
    · refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_
      exact (hcond.resolve_left (not_not.mpr (by assumption))).trans (by linarith)
    · positivity
  have he := (mul_le_mul_of_nonneg_left (phase_log hH hq hq' hx ht)
    (by positivity : 0 ≤ (X:ℝ)^(3/4:ℝ))).trans hs
  have hv : ‖∑ n ∈ range (X+1), twistedArchCoeff χ t n‖ ≤
      B*(X/L^(D+1)+X/L^(D+1)) := by
    refine hu.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ he) hB.le)
    by_cases hχ : χ = 1 <;> simpa only [hχ,ite_true,ite_false] using hmain
  have hp := prime_tail χ t h16
  rw [norm_sub_rev] at hp
  refine (norm_le_norm_add_norm_sub (∑ n ∈ range (X+1), twistedArchCoeff χ t n) _).trans ?_
  rw [norm_sub_rev]
  refine (add_le_add hv hp).trans ?_
  refine le_trans ?_ (factor_absorb D hl (Nat.cast_nonneg X) hb')
  linarith only [htail]

end OGP.Gain.Pairs
end
end

section
/-!
The column associated with one inserted prime q. Its two terms have the same
mean on initial intervals. The logarithm in pl is essential for this identity.
-/
noncomputable section
open Finset Filter
open scoped Classical
namespace OGP.Gain.Pairs

def sem (q n : ℕ) : ℂ := if q ∣ n then pl (n/q) else 0

def diff (q n : ℕ) := sem q n - pl n / (q:ℂ)

lemma sum_sem {q : ℕ} (hq : 1 ≤ q) (X : ℕ) (g : ℕ → ℂ) :
    ∑ n ∈ range (X+1), sem q n * g n = ∑ p ∈ range (X/q+1), pl p * g (q*p) := by
  simp only [sem,ite_mul,zero_mul,← sum_filter]
  symm
  refine sum_nbij' (fun p => q*p) (fun n => n/q) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have h := (Nat.le_div_iff_mul_le hq).mp (Nat.le_of_lt_succ (mem_range.mp hp))
    exact mem_filter.mpr ⟨mem_range.mpr (by rw [mul_comm]; omega),dvd_mul_right _ _⟩
  · intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hn).1))))
  · exact fun p _ => Nat.mul_div_cancel_left p hq
  · exact fun n hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro p _
    rw [Nat.mul_div_cancel_left p hq]

lemma diff_plain {q : ℕ} (hq : 1 ≤ q) (X : ℕ) :
    ∑ n ∈ range (X+1), diff q n =
      (∑ n ∈ range (X/q+1), pl n) - (∑ n ∈ range (X+1), pl n) / q := by
  have h := sum_sem hq X (fun _ => 1)
  simp only [mul_one] at h
  rw [show diff q = fun n => sem q n - pl n / (q:ℂ) from rfl,sum_sub_distrib,h,sum_div]

lemma diff_twist {q Q : ℕ} (hq : 1 ≤ q) (X : ℕ) (χ : DirichletCharacter ℂ Q) (t : ℝ) :
    ∑ n ∈ range (X+1), diff q n * tw χ t n =
      tw χ t q * (∑ n ∈ range (X/q+1), pl n * tw χ t n) -
      (∑ n ∈ range (X+1), pl n * tw χ t n) / q := by
  simp only [diff,sub_mul,div_mul_eq_mul_div,sum_sub_distrib,← sum_div,sum_sem hq]
  rw [mul_sum]
  congr 1
  exact sum_congr rfl fun n _ => by rw [tw_mul]; ring

lemma nat_error (X q : ℕ) (hq : 1 ≤ q) :
    ‖((X/q:ℕ):ℂ) - (X:ℂ)/q‖ ≤ 1 := by
  have hq0 : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  rw [← Complex.ofReal_natCast (X/q),← Complex.ofReal_natCast X,← Complex.ofReal_natCast q,
    ← Complex.ofReal_div,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr Nat.cast_div_le)]
  have h := Nat.lt_floor_add_one ((X:ℝ)/q)
  rw [Nat.floor_div_eq_div] at h
  linarith

variable {D : ℝ} {H X q Q : ℕ}

lemma diff_low (hs : Saving D H) (hd : 1 ≤ D) (hl : 36 ≤ Real.log H)
    (hq : 1 ≤ q) (hx : X ≤ H) (hr : (Real.log H)^price D ≤ ((X/q:ℕ):ℝ)) :
    ‖∑ n ∈ range (X+1), diff q n‖ ≤ 3*((X:ℝ)/q)/(Real.log H)^D := by
  let L := Real.log H
  have hL : 0 < L := by unfold L; linarith
  have a := hs.plain _ ((Nat.div_le_self X q).trans hx) hr
  have b := hs.plain X hx (hr.trans (Nat.cast_le.mpr (Nat.div_le_self X q)))
  have c := nat_error X q hq
  have hxl : L^D ≤ (X:ℝ)/q := (price_big hl hd hr).2.1.trans Nat.cast_div_le
  have h1 : 1 ≤ ((X:ℝ)/q)/L^D := (le_div_iff₀ (by positivity)).mpr (by simpa)
  have ht : ‖(∑ n ∈ range (X+1), pl n) / (q:ℂ) - (X:ℂ)/q‖ ≤ (X/q:ℝ)/L^D := by
    rw [← sub_div,norm_div,Complex.norm_natCast,div_right_comm (X:ℝ) (q:ℝ)]
    exact div_le_div_of_nonneg_right b (Nat.cast_nonneg _)
  rw [norm_sub_rev] at ht
  rw [diff_plain hq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((X/q:ℕ):ℂ) _).trans
    ((add_le_add (a.trans (div_le_div_of_nonneg_right Nat.cast_div_le (by positivity)))
      ((norm_sub_le_norm_sub_add_norm_sub _ ((X:ℂ)/q) _).trans
        (add_le_add (c.trans h1) ht))).trans ?_)
  exact le_of_eq (by unfold L; ring)

lemma diff_high (hs : Saving D H) (hl : 0 < Real.log H)
    (hq : 1 ≤ q) (hx : X ≤ H) (hr : (Real.log H)^price D ≤ ((X/q:ℕ):ℝ))
    (hq1 : 1 ≤ Q) (hqH : Q ≤ H) (χ : DirichletCharacter ℂ Q) (t : ℝ)
    (ht : |t| ≤ (H:ℝ)^2) (hc : χ ≠ 1 ∨ (Real.log H)^(D+1) ≤ |t|) :
    ‖∑ n ∈ range (X+1), diff q n * tw χ t n‖ ≤ 2*((X:ℝ)/q)/(Real.log H)^D := by
  have a := hs.twist _ Q ((Nat.div_le_self X q).trans hx) hr hq1 hqH χ t ht hc
  have b := hs.twist X Q hx (hr.trans (Nat.cast_le.mpr (Nat.div_le_self X q))) hq1 hqH χ t ht hc
  rw [diff_twist hq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_div,Complex.norm_natCast]
  refine (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (tw_bd χ t hq)).trans
    (a.trans (div_le_div_of_nonneg_right Nat.cast_div_le (by positivity))))
    (div_le_div_of_nonneg_right b (Nat.cast_nonneg _))).trans ?_
  exact le_of_eq (by ring)

end OGP.Gain.Pairs
end
end

section
/-! A discrete Abel estimate and elementary phase variation on a dyadic interval. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace OGP.Gain.Pairs

lemma abel_short {M a b : ℕ} {R K : ℝ} (hM : 0 < M) (ha : M ≤ a) (hb : b ≤ 2*M)
    (hR : 0 ≤ R) (hK : 0 ≤ K) (f w : ℕ → ℂ)
    (hf : ∀ x ∈ Icc a b, ‖∑ n ∈ range (x+1), f n‖ ≤ R)
    (hw : ∀ n ∈ Ioc a b, ‖w n‖ ≤ 1)
    (hd : ∀ n ∈ Ioc a (b-1), ‖w (n+1) - w n‖ ≤ K/M) :
    ‖∑ n ∈ Ioc a b, f n * w n‖ ≤ (2+K)*R := by
  by_cases hab : b ≤ a
  · rw [Ioc_eq_empty_of_le hab,sum_empty,norm_zero]
    positivity
  have hab' := lt_of_not_ge hab
  have hh (x) (hx : x ∈ Icc a b) (n) (hn : n ∈ Ioc a b) :
      ‖w n * ∑ i ∈ range (x+1), f i‖ ≤ R := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw _ hn)).trans (hf _ hx)
  have he := sum_Ioc_by_parts w f hab'
  simp only [smul_eq_mul] at he
  simp_rw [mul_comm (f _) (w _)]
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_sum_le _ _)).trans ?_)
  have hi (i) (hi : i ∈ Ioc a (b-1)) :
      ‖(w (i+1)-w i) * ∑ j ∈ range (i+1), f j‖ ≤ K/M * R := by
    rw [norm_mul]
    have h := mem_Ioc.mp hi
    exact mul_le_mul (hd i hi) (hf i (mem_Icc.mpr ⟨by omega,by omega⟩))
      (norm_nonneg _) (by positivity)
  refine (add_le_add (add_le_add (hh b (mem_Icc.mpr ⟨hab'.le,le_rfl⟩) b
    (mem_Ioc.mpr ⟨hab',le_rfl⟩)) (hh a (mem_Icc.mpr ⟨le_rfl,hab'.le⟩) (a+1)
      (mem_Ioc.mpr ⟨by omega,by omega⟩))) (sum_le_card_nsmul _ _ _ hi)).trans ?_
  rw [nsmul_eq_mul,Nat.card_Ioc]
  have hc : ((b-1-a:ℕ):ℝ) ≤ M := by exact_mod_cast (show b-1-a ≤ M by omega)
  refine (add_le_add_right (mul_le_mul_of_nonneg_right hc (by positivity)) _).trans_eq ?_
  field_simp
  ring

lemma exp_step (a b : ℝ) :
    ‖Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b)‖ ≤ |a-b| := by
  have he : Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b) =
      Complex.exp (Complex.I*b) * (Complex.exp (Complex.I*((a-b:ℝ):ℂ))-1) := by
    rw [mul_sub,mul_one,← Complex.exp_add,Complex.ofReal_sub]
    congr 2
    ring
  rw [he,norm_mul,Complex.norm_exp,Complex.I_mul_re,Complex.ofReal_im,neg_zero,
    Real.exp_zero,one_mul,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := (a-b)/2)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]; ring)

lemma phase_exp {n : ℕ} (hn : 0 < n) (t : ℝ) :
    phase t n = Complex.exp (Complex.I * ((Real.log n * t:ℝ):ℂ)) := by
  have hp : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [phase,Complex.cpow_def_of_ne_zero hp,Complex.ofReal_mul,
    Complex.ofReal_log (Nat.cast_nonneg _),Complex.ofReal_natCast]
  congr 1
  ring

lemma log_step {n : ℕ} (hn : 0 < n) :
    0 ≤ Real.log (n+1:ℕ) - Real.log n ∧
    Real.log (n+1:ℕ) - Real.log n ≤ 1/(n:ℝ) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < ((n+1:ℕ):ℝ)/n)
  rw [Real.log_div (by positivity) hp.ne'] at h
  refine ⟨sub_nonneg.mpr (Real.log_le_log hp (by simp)),h.trans_eq ?_⟩
  push_cast
  field_simp
  ring

lemma phase_step {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ‖phase t (n+1) - phase t n‖ ≤ |t|/n := by
  rw [phase_exp (Nat.succ_pos _),phase_exp hn]
  refine (exp_step _ _).trans ?_
  rw [← sub_mul,abs_mul,abs_of_nonneg (log_step hn).1]
  exact (mul_le_mul_of_nonneg_right (log_step hn).2 (abs_nonneg _)).trans_eq (by ring)

def invlog (n : ℕ) : ℂ := (Real.log n:ℂ)⁻¹

lemma invlog_bd {n : ℕ} (hl : 1 ≤ Real.log n) : ‖invlog n‖ ≤ 1 := by
  rw [invlog,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (zero_lt_one.trans_le hl)]
  exact inv_le_one_of_one_le₀ hl

lemma invlog_step {n : ℕ} (hn : 0 < n) (hl : 1 ≤ Real.log n) :
    ‖invlog (n+1) - invlog n‖ ≤ 1/(n:ℝ) := by
  have hs := log_step hn
  have hl' : 1 ≤ Real.log (n+1:ℕ) := by linarith [hs.1]
  have hp := zero_lt_one.trans_le hl
  have hp' := zero_lt_one.trans_le hl'
  rw [norm_sub_rev,invlog,invlog,← Complex.ofReal_inv,← Complex.ofReal_inv,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    inv_sub_inv hp.ne' hp'.ne',abs_of_nonneg (div_nonneg hs.1 (by positivity))]
  exact (div_le_self hs.1 (one_le_mul_of_one_le_of_one_le hl hl')).trans hs.2

def arch (t : ℝ) (n : ℕ) := phase t n * invlog n

lemma arch_step {n : ℕ} (hn : 0 < n) (hl : 1 ≤ Real.log n) (t : ℝ) :
    ‖arch t (n+1) - arch t n‖ ≤ (|t|+1)/n := by
  rw [arch,arch,show phase t (n+1) * invlog (n+1) - phase t n * invlog n =
    phase t (n+1)*(invlog (n+1)-invlog n) + (phase t (n+1)-phase t n)*invlog n by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,phase_unit t (Nat.succ_pos _),one_mul,add_comm,add_div]
  exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (invlog_bd hl)).trans
    (phase_step hn t)) (invlog_step hn hl)

end OGP.Gain.Pairs
end
end

section
/-!
High frequencies and non-principal characters are treated term by term.
For the principal character at small frequency, cancel the main terms
before introducing the Archimedean twist.
-/
noncomputable section
open Finset Filter
open scoped Classical
namespace OGP.Gain.Pairs

variable {D : ℝ} {H M a b q Q : ℕ}

lemma nonprincipal (hd : 1 ≤ D) (hs : Saving D H) (hl : 36 ≤ Real.log H)
    (ha : M ≤ a) (hb : b ≤ 2*M) (hh : 2*M ≤ H)
    (hq : 1 ≤ q) (hp : (Real.log H)^price D ≤ ((M/q:ℕ):ℝ))
    (hq1 : 1 ≤ Q) (hqH : Q ≤ H) (χ : DirichletCharacter ℂ Q) (t : ℝ)
    (ht : |t| ≤ (H:ℝ)^2) (hc : χ ≠ 1 ∨ (Real.log H)^(D+1) ≤ |t|) :
    ‖∑ n ∈ Ioc a b, diff q n * tw χ t n * invlog n‖ ≤
      12*((M:ℝ)/q)/(Real.log H)^D := by
  let L := Real.log H
  have hL : 0 < L := by unfold L; linarith
  have h16 : 16 ≤ M := (show 16 ≤ M/q by exact_mod_cast (price_big hl hd hp).1).trans
    (Nat.div_le_self _ _)
  have hmn (n) (hn : M ≤ n) : 1 ≤ Real.log n := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by
      have h16n : (16:ℝ) ≤ n := by exact_mod_cast (h16.trans hn)
      linarith [Real.exp_one_lt_d9])
  let R := 4*((M:ℝ)/q)/L^D
  refine (abel_short (M := M) (R := R) (K := 1) (by omega) ha hb
    (by unfold R; positivity) zero_le_one (fun n => diff q n * tw χ t n)
    invlog ?_ ?_ ?_).trans_eq (by unfold R L; ring)
  · intro x hx
    obtain ⟨hax,hxb⟩ := mem_Icc.mp hx
    have hmx := ha.trans hax
    have hxH := (hxb.trans hb).trans hh
    have hs' := diff_high hs hL hq hxH
      (hp.trans (Nat.cast_le.mpr (Nat.div_le_div_right hmx))) hq1 hqH χ t ht hc
    refine hs'.trans ?_
    have hx' : (x:ℝ) ≤ 2*M := by exact_mod_cast (hxb.trans hb)
    unfold R
    refine le_trans (b := 2*((2*(M:ℝ))/q)/L^D) ?_ (le_of_eq (by ring))
    gcongr
  · exact fun n hn => invlog_bd (hmn n (ha.trans (mem_Ioc.mp hn).1.le))
  · intro n hn
    have hle := ha.trans (mem_Ioc.mp hn).1.le
    exact (invlog_step (by omega) (hmn n hle)).trans
      (one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hle))

lemma prime_large {p : ℕ} (hp : p.Prime) (h : Q < p) (hq : 1 ≤ Q) :
    p.Coprime Q := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq h)

lemma low_support {n : ℕ} (hq : q.Prime) (h1 : 1 ≤ Q)
    (hQ : Q < q) (hQ' : Q < n/q) (hd : diff q n ≠ 0) : n.Coprime Q := by
  by_cases hp : n.Prime
  · exact prime_large hp (hQ'.trans_le (Nat.div_le_self n q)) h1
  have hs : q ∣ n ∧ (n/q).Prime := by
    by_contra h
    by_cases he : q ∣ n
    · have hne := mt (And.intro he) h
      simp [diff,pl,sem,he,hne,hp] at hd
    · simp [diff,pl,sem,he,hp] at hd
  rw [← Nat.mul_div_cancel' hs.1]
  exact (prime_large hq hQ h1).mul_left (prime_large hs.2 hQ' h1)

lemma principal (hd : 1 ≤ D) (hs : Saving D H) (hl : 36 ≤ Real.log H)
    (ha : M ≤ a) (hb : b ≤ 2*M) (hh : 2*M ≤ H)
    (hq : q.Prime) (hp : (Real.log H)^price D ≤ ((M/q:ℕ):ℝ))
    (hq1 : 1 ≤ Q) (hQ : Q < q) (hQ' : Q < M/q) (t : ℝ) :
    ‖∑ n ∈ Ioc a b, diff q n * tw (1 : DirichletCharacter ℂ Q) t n * invlog n‖ ≤
      (2+(|t|+1)) * (6*((M:ℝ)/q)/(Real.log H)^D) := by
  let L := Real.log H
  have hL : 0 < L := by unfold L; linarith
  have h16 : 16 ≤ M := (show 16 ≤ M/q by exact_mod_cast (price_big hl hd hp).1).trans
    (Nat.div_le_self _ _)
  have hmn (n) (hn : M ≤ n) : 1 ≤ Real.log n := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by
      have h16n : (16:ℝ) ≤ n := by exact_mod_cast (h16.trans hn)
      linarith [Real.exp_one_lt_d9])
  have he : (∑ n ∈ Ioc a b, diff q n * tw (1 : DirichletCharacter ℂ Q) t n * invlog n) =
      ∑ n ∈ Ioc a b, diff q n * arch t n := by
    refine sum_congr rfl fun n hn => ?_
    by_cases hu : diff q n = 0
    · rw [hu,zero_mul,zero_mul,zero_mul]
    have hc := low_support hq hq1 hQ
      (hQ'.trans_le (Nat.div_le_div_right (ha.trans (mem_Ioc.mp hn).1.le))) hu
    rw [tw,MulChar.one_apply ((ZMod.isUnit_iff_coprime n Q).mpr hc),one_mul,mul_assoc,arch]
  rw [he]
  refine abel_short (by omega : 0 < M) ha hb (by positivity) (by positivity) _ _ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hax,hxb⟩ := mem_Icc.mp hx
    have hmx := ha.trans hax
    have hxH := (hxb.trans hb).trans hh
    refine (diff_low hs hd hl hq.one_le hxH
      (hp.trans (Nat.cast_le.mpr (Nat.div_le_div_right hmx)))).trans ?_
    have hx' : (x:ℝ) ≤ 2*M := by exact_mod_cast (hxb.trans hb)
    refine le_trans (b := 3*((2*(M:ℝ))/q)/L^D) ?_ (le_of_eq (by unfold L;ring))
    gcongr
  · intro n hn
    have hle := ha.trans (mem_Ioc.mp hn).1.le
    exact unit_mul (phase_unit t (show 0 < n by omega)).le (invlog_bd (hmn n hle))
  · intro n hn
    have hle := ha.trans (mem_Ioc.mp hn).1.le
    exact (arch_step (by omega) (hmn n hle) t).trans
      (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (by omega))
        (Nat.cast_le.mpr hle))

end OGP.Gain.Pairs
end
end

section
/-! Combine the two frequency ranges. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace OGP.Gain.Pairs

lemma high_pay {D L Y : ℝ} (hl : 36 ≤ L) (hy : 0 ≤ Y) :
    12*Y/L^(D+4) ≤ Y/L^D := by
  have hp : 0 < L := by linarith
  rw [Real.rpow_add hp,← div_div,div_right_comm]
  exact div_le_div_of_nonneg_right (by
    rw [div_le_iff₀ (by positivity),mul_comm Y]
    have hle := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L) (show (1:ℝ) ≤ 4 by norm_num)
    rw [Real.rpow_one] at hle
    exact mul_le_mul_of_nonneg_right (by linarith) hy) (by positivity)

lemma low_pay {D L Y t : ℝ} (hl : 36 ≤ L) (hd : 1 ≤ D) (hy : 0 ≤ Y)
    (ht : |t| ≤ L^(D+4+1)) :
    (2+(|t|+1)) * (6*Y/L^(2*D+8)) ≤ Y/L^D := by
  have hp : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  have hu : 1 ≤ L^(D+4+1) := Real.one_le_rpow h1 (by linarith)
  have hb : (2+(|t|+1))*6 ≤ L^((D+4+1)+3) := by
    have hc := Real.rpow_le_rpow_of_exponent_le h1 (show (1:ℝ) ≤ 3 by norm_num)
    rw [Real.rpow_one] at hc
    rw [Real.rpow_add hp]
    nlinarith only [ht,hu,mul_le_mul_of_nonneg_left (hl.trans hc)
      (by positivity : 0 ≤ L^(D+4+1))]
  rw [← mul_div_assoc,← mul_assoc]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb hy) (by positivity)).trans_eq ?_
  rw [show 2*D+8=((D+4+1)+3)+D by ring, Real.rpow_add hp ((D+4+1)+3)]
  field_simp

def threshold (D B : ℝ) := price (2*D+8)+B

lemma single_prime {D B : ℝ} (hd : 1 ≤ D) (hb : 1 ≤ B) :
    ∀ᶠ H : ℕ in atTop, let L := Real.log H
    ∀ (M a b q Q : ℕ), M ≤ a → b ≤ 2*M → 2*M ≤ H → q.Prime →
      L^(threshold D B) ≤ q → L^(threshold D B) ≤ ((M/q:ℕ):ℝ) →
      1 ≤ Q → Q ≤ H → (Q:ℝ) ≤ L^B →
      ∀ (χ : DirichletCharacter ℂ Q) (t : ℝ), |t| ≤ (H:ℝ)^2 →
        ‖∑ m ∈ Ioc a b, diff q m * tw χ t m * invlog m‖ ≤ ((M:ℝ)/q)/L^D := by
  filter_upwards [logs.eventually_ge_atTop 36,
    save_eventually (by linarith : 1 ≤ D+4),
    save_eventually (by linarith : 1 ≤ 2*D+8)] with H hl hs hs'
  intro L M a b q Q hMa hbM hMH hq hq' hmq hQ hQH hQL χ t ht
  change 36 ≤ L at hl
  have h1 : 1 < L := by linarith
  have hlarge := Real.rpow_lt_rpow_of_exponent_lt h1
    (show B < threshold D B by unfold threshold price; linarith)
  have hP : L^price (D+4) ≤ ((M/q:ℕ):ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le h1.le (by unfold threshold price;linarith)).trans hmq
  have hP' : L^price (2*D+8) ≤ ((M/q:ℕ):ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le h1.le (by unfold threshold;linarith)).trans hmq
  by_cases hc : χ ≠ 1 ∨ L^(D+4+1) ≤ |t|
  · exact (nonprincipal (by linarith) hs hl hMa hbM hMH hq.one_le hP hQ hQH χ t ht hc).trans
      (high_pay hl (by positivity))
  push Not at hc
  rw [hc.1]
  exact (principal (by linarith) hs' hl hMa hbM hMH hq hP' hQ
    (Nat.cast_lt.mp ((hQL.trans_lt hlarge).trans_le hq'))
    (Nat.cast_lt.mp ((hQL.trans_lt hlarge).trans_le hmq)) t).trans
    (low_pay hl hd (by positivity) hc.2.le)

end OGP.Gain.Pairs
end
end

section
/-!
An interval of the short column, rescaled by a constant at least as
large as the harmonic mass of the inserted primes.
-/
noncomputable section
open Finset Filter ChowlaPoolTypeI
open scoped Classical
namespace OGP.Gain.Pairs

def mass (S : Finset ℕ) := ∑ q ∈ S, (1:ℝ)/q

def raw (S : Finset ℕ) (m : ℕ) := ∑ q ∈ S, diff q m * invlog m

def floorSize (H : ℕ) := Real.exp (Real.log H ^ (1/2:ℝ))

def slice : Family := fun H h M Z =>
  ∃ (S : Finset ℕ) (a b : ℕ) (J : ℝ), 0 < J ∧ mass S ≤ J ∧
   M ≤ a ∧ b ≤ 2*M ∧ 2*M ≤ H ∧ 0 < M ∧
   (∀ q ∈ S, q.Prime ∧ floorSize H ≤ q ∧ floorSize H ≤ ((M/q:ℕ):ℝ)) ∧
   ∀ m ∈ Ioc M (2*M), coeff h Z m = if m ∈ Ioc a b then raw S m / J else 0

lemma short_identity {Q h M a b : ℕ} {S : Finset ℕ} {J : ℝ} (Z : Column)
    (ha : M ≤ a) (hb : b ≤ 2*M)
    (hz : ∀ m ∈ Ioc M (2*M), coeff h Z m = if m ∈ Ioc a b then raw S m / J else 0)
    (χ : DirichletCharacter ℂ Q) (t : ℝ) :
    shortPoly M h Z 0 Q χ t =
      (M:ℂ)⁻¹ * ((∑ q ∈ S, ∑ m ∈ Ioc a b, diff q m * tw χ t m * invlog m) / J) := by
  unfold shortPoly
  congr 1
  rw [sum_comm (s := S),sum_div]
  symm
  have hsub : Ioc a b ⊆ Ioc M (2*M) := Ioc_subset_Ioc ha hb
  let f (m : ℕ) := χ (m:ZMod Q) * coeff h Z m * phase t m
  have eq (m : ℕ) :
      χ (m : ZMod Q) * (if m.Coprime h then (1 : ℂ) else 0) *
        Z.value m * (m:ℂ)^(((t+0:ℝ):ℂ)*Complex.I) = f m := by
    simp only [f,coeff,phase,add_zero,mul_assoc]
  simp_rw [eq]
  have hs (m) (hm : m ∈ Ioc M (2*M)) (hout : m ∉ Ioc a b) : f m = 0 := by
    dsimp only [f]; rw [hz m hm,ite_eq_right hout,mul_zero,zero_mul]
  rw [← sum_subset hsub hs]
  refine sum_congr rfl fun m hm => ?_
  dsimp only [f]; rw [hz _ (hsub hm),ite_eq_left hm,raw]
  simp only [sum_div,mul_sum,sum_mul,tw]
  exact sum_congr rfl fun q _ => by ring

lemma floor_big (K : ℝ) : ∀ᶠ H : ℕ in atTop, Real.log H ^ K ≤ floorSize H := by
  obtain ⟨L₀,_,hu⟩ := exp_rpow_beats_poly (C := 1) (α := K) (c := 1) (β := 1/2)
    zero_le_one zero_lt_one (by norm_num)
  filter_upwards [logs.eventually_ge_atTop L₀] with H hl
  simpa only [one_mul,floorSize] using hu _ hl

theorem saves : Saves slice := by
  intro B D hb hd
  filter_upwards [single_prime hd hb,logs.eventually_ge_atTop 1,log_slack B,
    floor_big (threshold D B),eventually_ge_atTop 1] with H hx hl hQB hp h1
  intro L h Q M Z _ _ _ hq hq' hz χ t ht
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hu : 1 ≤ (H:ℝ) := by exact_mod_cast h1
  have hQ : Q ≤ H := by
    have hpower := Real.one_le_rpow hu (by norm_num : (0:ℝ) ≤ 1/2)
    have hle : L^B ≤ (H:ℝ) := by
      have hb' := (le_div_iff₀ (by positivity : 0 < L^B)).mp (hpower.trans hQB)
      rwa [one_mul] at hb'
    exact Nat.cast_le.mp (hq'.trans hle)
  obtain ⟨S,a,b,J,hJ,hm,ha,hab,hH,hM,hs,hz⟩ := hz
  rw [short_identity Z ha hab hz χ t,norm_mul,norm_inv,Complex.norm_natCast,
    norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hJ]
  have hpos : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  rw [inv_mul_le_iff₀ hpos,div_le_iff₀ hJ]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ S, ((M:ℝ)/q)/L^D := by
      refine sum_le_sum fun q hqS => ?_
      obtain ⟨hpr,hl1,hl2⟩ := hs q hqS
      exact hx M a b q Q ha hab hH hpr (hp.trans hl1) (hp.trans hl2) hq hQ hq' χ t ht
    _ = M*L^(-D)*mass S := by
      rw [mass,Real.rpow_neg hL.le,mul_sum]
      exact sum_congr rfl fun q _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

end OGP.Gain.Pairs
end
end
