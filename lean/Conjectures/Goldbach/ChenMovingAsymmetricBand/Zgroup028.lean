import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup003

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.APMarked
section
noncomputable section
open Finset ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.AP

theorem promote_shift {p D : ℕ} (hp : 0<p) (ho : (2:ℕ).Coprime p)
    (w : ℕ → ℝ) (hc : ∀ d,w d≠0 → p.Coprime d) (n : ℕ) :
    realShift D (promote p w) n =
      if p ∣ n+2 then realShift (D/p) w n else 0 := by
  let f (d : ℕ) : ℝ := if (2:ℕ).Coprime d ∧ d∣n+2 then 1 else 0
  have h : realShift D (promote p w) n = ∑ d ∈ Icc 1 D,promote p w d * f d := by
    simp only [realShift,sum_filter,f,mul_ite,mul_one,mul_zero]
  rw [h,promote_sum p D w f hp]
  split
  · next hd =>
    rw [realShift,sum_filter]
    apply sum_congr rfl
    intro d _
    by_cases hw : w d=0
    · simp [hw]
    have he : p*d∣n+2 ↔ d∣n+2 :=
      ⟨fun h => (dvd_mul_left ..).trans h,(hc _ hw).mul_dvd_of_dvd_of_dvd hd⟩
    simp only [f,show (2:ℕ).Coprime (p*d) ↔ (2:ℕ).Coprime d from Nat.coprime_mul_iff_right.trans (and_iff_right ho),he,mul_ite,mul_one,mul_zero]
  · next hd =>
    apply sum_eq_zero
    intro d _
    simp [f,show ¬p*d∣n+2 from fun h => hd ((dvd_mul_right ..).trans h)]

theorem promote_mean {p D : ℕ} (hp : p.Prime) (ho : (2:ℕ).Coprime p)
    (w : ℕ → ℝ) (hc : ∀ d,w d≠0 → p.Coprime d) :
    realMean D (promote p w) = realMean (D/p) w / ((p:ℝ)-1) := by
  let f (d : ℕ) : ℝ := if (2:ℕ).Coprime d then 1/(d.totient:ℝ) else 0
  have h : realMean D (promote p w) = ∑ d ∈ Icc 1 D,promote p w d * f d := by
    simp only [realMean,sum_filter,f,mul_ite,mul_zero]
  rw [h,promote_sum p D w f hp.pos,realMean,sum_filter,sum_div]
  apply sum_congr rfl
  intro d _
  by_cases hw : w d=0
  · simp [hw]
  simp only [f,show (2:ℕ).Coprime (p*d) ↔ (2:ℕ).Coprime d from Nat.coprime_mul_iff_right.trans (and_iff_right ho),Nat.totient_mul (hc d hw),Nat.totient_prime hp,
    Nat.cast_mul,Nat.cast_sub hp.pos,Nat.cast_one]
  split <;> simp only [div_eq_mul_inv,mul_inv,mul_zero,zero_mul] <;> ring

def row (D : ℕ) : Row := ⟨D,bandEnd D 3⟩
def marked (D z p : ℕ) := promote p (coefficients (row (D/p)) true z)

theorem row_stop {D E : ℕ} (h : E≤D) : (row E).stop ≤ (row D).stop :=
  Nat.ceil_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr h) (by norm_num : (0:ℝ)≤1/3))

theorem row_size (D : ℕ) (hd : 1≤D) : (row D).stop ≤ D := by
  exact Nat.ceil_le.mpr ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hd)
    (by norm_num : (1:ℝ)/3≤1)).trans_eq (Real.rpow_one _))

theorem row_coprime {D z p : ℕ} (hp : p.Prime) (hb : (row D).stop≤p) :
    ∀ d,coefficients (row (D/p)) true z d≠0 → p.Coprime d := by
  intro d h
  apply hp.coprime_iff_not_dvd.mpr
  intro he
  exact (lt_irrefl p) ((coeff_prime _ _ h hp he).2.trans_le ((row_stop (Nat.div_le_self D p)).trans hb))

theorem marked_shift {D z p : ℕ} (hp : p.Prime) (ho : (2:ℕ).Coprime p)
    (hb : (row D).stop≤p) (n : ℕ) :
    realShift D (marked D z p) n =
      if p ∣ n+2 then (row (D/p)).shift true z n else 0 :=
  promote_shift hp.pos ho _ (row_coprime hp hb) _

theorem marked_mean {D z p : ℕ} (hz : 2≤z) (hp : p.Prime) (ho : (2:ℕ).Coprime p)
    (hb : (row D).stop≤p) :
    realMean D (marked D z p) = (row (D/p)).mean true z / ((p:ℝ)-1) := by
  rw [marked,promote_mean hp ho _ (row_coprime hp hb)]
  exact congrArg (fun x => x/((p:ℝ)-1)) (coeff_mean _ _ hz)

theorem marked_spec {D z p d : ℕ} (h : marked D z p d≠0) :
    p∣d ∧ coefficients (row (D/p)) true z (d/p) ≠ 0 := by
  unfold marked promote at h
  split at h
  · exact ⟨by assumption,h⟩
  · contradiction

theorem marked_inj {D z p q d : ℕ} (hp : p.Prime) (hb : (row D).stop≤p)
    (h : marked D z p d≠0) (h' : marked D z q d≠0) (hq : q.Prime) : p=q := by
  have ha := (marked_spec h).1
  obtain ⟨hc,hd⟩ := marked_spec h'
  rw [←Nat.mul_div_cancel' hc] at ha
  rcases hp.dvd_mul.mp ha with h₁|h₁
  · exact (Nat.prime_dvd_prime_iff_eq hp hq).mp h₁
  · exact False.elim ((lt_irrefl p)
      ((coeff_prime _ _ hd hp h₁).2.trans_le ((row_stop (Nat.div_le_self D q)).trans hb)))

end ChenMoving.AP
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.APMixture
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.AP

def marks (D z : ℕ) :=
  ((Icc (row D).stop (D-1)).filter Nat.Prime).filter (fun p => (z+1)^3 ≤ D/p)

def price (D p : ℕ) : ℝ := (5/9)*Real.log (D/p:ℕ)/Real.log D

def blend (D z d : ℕ) : ℝ := coefficients (row D) false z d -
  ∑ p ∈ marks D z, price D p * marked D z p d

theorem row_min {D z : ℕ} (ha : (z+1)^3≤D) : z+1≤(row D).stop := by
  have h : ((z+1:ℕ):ℝ)^3 ≤ D := by exact_mod_cast ha
  have he := Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ)≤1/3)
  rw [←Real.rpow_natCast_mul (by positivity)] at he
  norm_num at he
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_add,Nat.cast_one]
  exact he.trans (Nat.le_ceil _)

theorem row_two {z D : ℕ} (hz : 2≤z) (ha : (z+1)^3≤D) : 2≤D :=
  le_trans (by omega : 2≤z+1) ((Nat.le_self_pow (by decide : 3≠0) _).trans ha)

theorem mark_spec {z D p : ℕ} (h : p∈marks D z) :
    p.Prime ∧ (row D).stop≤p ∧ p<D ∧ (z+1)^3≤D/p := by
  obtain ⟨h₀,h₁⟩ := mem_filter.mp h
  obtain ⟨h₂,hp⟩ := mem_filter.mp h₀
  obtain ⟨hb,hd⟩ := mem_Icc.mp h₂
  have := hp.two_le
  exact ⟨hp,hb,by omega,h₁⟩

theorem mark_odd {z D p : ℕ} (hz : 2≤z) (ha : (z+1)^3≤D) (h : p∈marks D z) :
    (2:ℕ).Coprime p := by
  obtain ⟨hp,hb,_,_⟩ := mark_spec h
  exact (hp.coprime_iff_not_dvd.mpr (fun he => by
    have h₁ := Nat.le_of_dvd (by decide : 0<2) he
    have := row_min ha
    omega)).symm

theorem price_bounds {z D p : ℕ} (hz : 2≤z) (ha : (z+1)^3≤D) (h : p∈marks D z) :
    0≤price D p ∧ price D p≤1 := by
  have hD := row_two hz ha
  have he := row_two hz (mark_spec h).2.2.2
  have hl : 0<Real.log D := Real.log_pos (by exact_mod_cast (show 1<D by omega))
  have he' : 0<Real.log (D/p:ℕ) := Real.log_pos (by exact_mod_cast (show 1<D/p by omega))
  have hh := Real.log_le_log (show 0<((D/p:ℕ):ℝ) by positivity)
    (Nat.cast_le.mpr (Nat.div_le_self D p))
  unfold price
  exact ⟨by positivity,(div_le_iff₀ hl).mpr (by linarith only [he',hh])⟩

theorem marked_bounded {z D p : ℕ} (ha : (z+1)^3≤D) (h : p∈marks D z) (d : ℕ) :
    |marked D z p d| ≤ 1 ∧ (marked D z p d≠0 → ∀ r,r.Prime → r≤z → r.Coprime d) := by
  constructor
  · unfold marked promote
    split
    · exact coeff_small .. 
    · norm_num
  intro hm r hr hrz
  obtain ⟨hd,hc⟩ := marked_spec hm
  obtain ⟨hp,hb,_,_⟩ := mark_spec h
  apply hr.coprime_iff_not_dvd.mpr
  intro he
  rw [←Nat.mul_div_cancel' hd] at he
  rcases hr.dvd_mul.mp he with h₁|h₁
  · have := (Nat.prime_dvd_prime_iff_eq hr hp).mp h₁
    have := row_min ha
    omega
  · exact hrz.not_gt (coeff_prime _ _ hc hr h₁).1

theorem blend_bounded {z D : ℕ} (hz : 2≤z) (ha : (z+1)^3≤D) :
    bounded z D (blend D z) 2 := by
  refine ⟨by norm_num,fun d hd => ?_⟩
  obtain ⟨hl,hs⟩ := (coeff_bounded (row D) false z (le_refl 1)).2 d hd
  unfold blend
  by_cases h : ∃ p∈marks D z, marked D z p d≠0
  · obtain ⟨p,hp,hm⟩ := h
    have HH := (marked_bounded ha hp d)
    rw [sum_eq_single_of_mem p hp (fun q hq hne => by
      have he : marked D z q d=0 := by
        by_contra hc
        exact hne (marked_inj (mark_spec hp).1 (mark_spec hp).2.1 hm hc (mark_spec hq).1).symm
      rw [he,mul_zero])]
    refine ⟨(abs_sub ..).trans ?_,fun _ => HH.2 hm⟩
    obtain ⟨h₀,h₁⟩ := price_bounds hz ha hp
    rw [abs_mul,abs_of_nonneg h₀]
    exact (add_le_add hl (mul_le_mul h₁ HH.1 (abs_nonneg _) zero_le_one)).trans (by norm_num)
  · push Not at h
    rw [sum_eq_zero (fun p hp => by rw [h p hp,mul_zero]),sub_zero]
    exact ⟨hl.trans (by norm_num),hs⟩

theorem blend_shift (D z n : ℕ) :
    realShift D (blend D z) n = (row D).shift false z n -
      ∑ p ∈ marks D z, price D p * realShift D (marked D z p) n := by
  unfold realShift blend
  rw [sum_sub_distrib,sum_comm]
  simp_rw [mul_sum]
  rfl

theorem blend_mean {D z : ℕ} (hz : 2≤z) (ha : (z+1)^3≤D) :
    realMean D (blend D z) = (row D).mean false z -
      ∑ p ∈ marks D z, price D p * ((row (D/p)).mean true z / ((p:ℝ)-1)) := by
  unfold realMean blend
  simp_rw [sub_mul,sum_mul,mul_assoc]
  rw [sum_sub_distrib,sum_comm]
  refine congrArg₂ (·-·) (coeff_mean (row D) false hz) (sum_congr rfl ?_)
  intro p hp
  rw [←mul_sum]
  exact congrArg (price D p * ·) (marked_mean hz (mark_spec hp).1 (mark_odd hz ha hp) (mark_spec hp).2.1)

end ChenMoving.AP
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SwParams
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Sw
open ChenMoving.AP

def base (D : ℕ) : Row := ⟨D,bandEnd D 4⟩
def cap (D : ℕ) := ⌈(D:ℝ)^(692/1000:ℝ)⌉₊
def tags (D : ℕ) := (Ico (base D).stop (cap D)).filter Nat.Prime

structure Params (D z : ℕ) : Prop where
  pos : 2≤z
  main : (z+1)^4≤D
  forced : ∀ p∈tags D, (z+1)^3≤D/p

variable {D z p : ℕ}

theorem Params.cube (h : Params D z) : (z+1)^3≤D :=
  (Nat.pow_le_pow_right (by omega : 1≤z+1) (by decide : 3≤4)).trans h.main

theorem Params.two (h : Params D z) : 2≤D := row_two h.pos h.cube

theorem Params.floor (h : Params D z) : z+1≤(base D).stop := by
  have hs : ((z+1:ℕ):ℝ)^4 ≤ D := by exact_mod_cast h.main
  have he := Real.rpow_le_rpow (by positivity) hs (by norm_num : (0:ℝ)≤1/4)
  rw [←Real.rpow_natCast_mul (by positivity)] at he
  norm_num at he
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_add,Nat.cast_one]
  exact he.trans (Nat.le_ceil _)

theorem Params.size (h : Params D z) : (base D).stop≤D := by
  have hd := h.two
  exact Nat.ceil_le.mpr ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega : 1≤D))
    (by norm_num : (1:ℝ)/4≤1)).trans_eq (Real.rpow_one _))

theorem Params.order (h : Params D z) : (base D).stop≤cap D := by
  have hd := h.two
  exact Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega : 1≤D))
    (by norm_num : (1:ℝ)/4≤692/1000))

theorem tag {D p : ℕ} (hp : p∈tags D) : p.Prime ∧ (base D).stop≤p ∧ p<cap D :=
  ⟨(mem_filter.mp hp).2,mem_Ico.mp (mem_filter.mp hp).1⟩

theorem Params.odd (h : Params D z) (hp : p∈tags D) : (2:ℕ).Coprime p := by
  obtain ⟨hp,hb,_⟩ := tag hp
  have h₁ := h.floor
  have h₂ := h.pos
  exact (hp.coprime_iff_not_dvd.mpr (fun he => by
    have := Nat.le_of_dvd (by decide : 0<2) he
    omega)).symm

theorem fourth (D : ℕ) : D≤(base D).stop^4 := by
  have h : (D:ℝ)^(1/4:ℝ)≤(base D).stop := Nat.le_ceil _
  have ht := pow_le_pow_left₀ (by positivity) h 4
  rw [←Real.rpow_mul_natCast (by positivity)] at ht
  norm_num at ht
  exact_mod_cast ht

theorem tag_stop (hp : p∈tags D) : (row (D/p)).stop ≤ (base D).stop := by
  obtain ⟨h,hp',_⟩ := tag hp
  let a := (base D).stop
  have hh : D/p ≤ a^3 := by
    have hd : D≤p*a^3 := (fourth D).trans (by
      change a^4≤p*a^3
      rw [show (4:ℕ)=3+1 by rfl,pow_succ']
      exact Nat.mul_le_mul_right _ hp')
    exact (Nat.div_le_div_right hd).trans_eq (Nat.mul_div_cancel_left _ h.pos)
  have hs : ((D/p:ℕ):ℝ) ≤ (a:ℝ)^3 := by exact_mod_cast hh
  have he := Real.rpow_le_rpow (by positivity) hs (by norm_num : (0:ℝ)≤1/3)
  rw [←Real.rpow_natCast_mul (by positivity)] at he
  norm_num at he
  exact Nat.ceil_le.mpr he

theorem tag_free (hp : p∈tags D) : ∀ d,coefficients (row (D/p)) true z d≠0 → p.Coprime d := by
  intro d hd
  apply (tag hp).1.coprime_iff_not_dvd.mpr
  intro he
  exact (lt_irrefl p) ((coeff_prime _ _ hd (tag hp).1 he).2.trans_le
    ((tag_stop hp).trans (tag hp).2.1))

theorem tag_inj {q d : ℕ} (hp : p∈tags D) (hq : q∈tags D)
    (h : marked D z p d≠0) (h' : marked D z q d≠0) : p=q := by
  have ha := (marked_spec h).1
  obtain ⟨hc,hd⟩ := marked_spec h'
  rw [←Nat.mul_div_cancel' hc] at ha
  rcases (tag hp).1.dvd_mul.mp ha with h₁|h₁
  · exact (Nat.prime_dvd_prime_iff_eq (tag hp).1 (tag hq).1).mp h₁
  · exact False.elim ((lt_irrefl p)
      ((coeff_prime _ _ hd (tag hp).1 h₁).2.trans_le ((tag_stop hq).trans (tag hp).2.1)))
end ChenMoving.Sw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SwMix
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Sw
open ChenMoving.AP

def recipe (D z d : ℕ) : ℝ := coefficients (base D) false z d -
  ∑ p∈tags D, 1/2 * marked D z p d

theorem tag_bounded {D z p : ℕ} (h : Params D z) (hp : p∈tags D) (d : ℕ) :
    |marked D z p d| ≤ 1 ∧ (marked D z p d≠0 → ∀ r,r.Prime → r≤z → r.Coprime d) := by
  constructor
  · unfold marked promote
    split
    · exact coeff_small ..
    · norm_num
  intro hm r hr hrz
  obtain ⟨hd,hc⟩ := marked_spec hm
  apply hr.coprime_iff_not_dvd.mpr
  intro he
  rw [←Nat.mul_div_cancel' hd] at he
  rcases hr.dvd_mul.mp he with h₁|h₁
  · have := (Nat.prime_dvd_prime_iff_eq hr (tag hp).1).mp h₁
    have := h.floor
    have := (tag hp).2.1
    omega
  · exact hrz.not_gt (coeff_prime _ _ hc hr h₁).1

theorem recipe_bounded {D z : ℕ} (h : Params D z) : bounded z D (recipe D z) 2 := by
  refine ⟨by norm_num,fun d hd => ?_⟩
  obtain ⟨hl,hs⟩ := (coeff_bounded (base D) false z (le_refl 1)).2 d hd
  unfold recipe
  by_cases he : ∃ p∈tags D, marked D z p d≠0
  · obtain ⟨p,hp,hm⟩ := he
    have HH := tag_bounded h hp d
    rw [sum_eq_single_of_mem p hp (fun q hq hne => by
      have he : marked D z q d=0 := by
        by_contra hc
        exact hne (tag_inj hp hq hm hc).symm
      rw [he,mul_zero])]
    refine ⟨(abs_sub ..).trans ?_,fun _ => HH.2 hm⟩
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    linarith only [hl,HH.1]
  · push Not at he
    rw [sum_eq_zero (fun p hp => by rw [he p hp,mul_zero]),sub_zero]
    exact ⟨hl.trans (by norm_num),hs⟩

theorem recipe_shift (D z n : ℕ) :
    realShift D (recipe D z) n = (base D).shift false z n -
      ∑ p ∈ tags D, 1/2 * realShift D (marked D z p) n := by
  unfold realShift recipe
  rw [sum_sub_distrib,sum_comm]
  simp_rw [mul_sum]
  rfl

theorem tag_mean {D z p : ℕ} (h : Params D z) (hp : p∈tags D) :
    realMean D (marked D z p) = (row (D/p)).mean true z / ((p:ℝ)-1) := by
  rw [marked,promote_mean (tag hp).1 (h.odd hp) _ (tag_free hp)]
  exact congrArg (fun x => x/((p:ℝ)-1)) (coeff_mean _ _ h.pos)

theorem recipe_mean {D z : ℕ} (h : Params D z) :
    realMean D (recipe D z) = (base D).mean false z -
      1/2 * ∑ p ∈ tags D, ((row (D/p)).mean true z / ((p:ℝ)-1)) := by
  unfold realMean recipe
  simp_rw [sub_mul,sum_mul,mul_assoc]
  rw [sum_sub_distrib,sum_comm,mul_sum]
  refine congrArg₂ (·-·) (coeff_mean (base D) false h.pos) (sum_congr rfl ?_)
  intro p hp
  rw [←mul_sum]
  exact congrArg (1/2 * ·) (tag_mean h hp)
end ChenMoving.Sw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SwTest
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Sw
open ChenMoving.AP

def fee (D z n : ℕ) : ℝ := if ((base D).modulus z).Coprime (n+2)
    then max (1 - 1/2 * (((tags D).filter (·∣n+2)).card:ℝ)) 0 else 0

theorem fee_nonneg (D z n) : 0 ≤ fee D z n := by unfold fee;split;exact le_max_right ..;exact le_rfl

theorem fee_le (D z n) : fee D z n ≤ ind (((base D).modulus z).Coprime (n+2)) := by
  unfold fee ind
  split_ifs
  · exact max_le (sub_le_self _ (by positivity)) zero_le_one
  · exact le_rfl

theorem fee_cap (D z n) : fee D z n ≤ 1 := by
  apply (fee_le ..).trans
  unfold ind
  split <;> norm_num

theorem tag_sub {D p z m : ℕ} (hp : p∈tags D) (hc : ((base D).modulus z).Coprime m) :
    ((row (D/p)).modulus z).Coprime m := by
  by_contra h'
  obtain ⟨r,hr,hd,he⟩ := Nat.Prime.not_coprime_iff_dvd.mp h'
  obtain ⟨h₁,h₂,_⟩ := ((row (D/p)).factors z r).mp
    (Nat.mem_primeFactors.mpr ⟨hr,hd,((row (D/p)).squarefree z).ne_zero⟩)
  have hh := ((base D).factors z r).mpr ⟨h₁,h₂.trans_le (tag_stop hp),hr⟩
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,hr,(Nat.mem_primeFactors.mp hh).2.1,he⟩) hc

theorem tag_bound {D z p : ℕ} (h : Params D z) (hp : p∈tags D) (n : ℕ) :
    0 ≤ realShift D (marked D z p) n ∧
    (((base D).modulus z).Coprime (n+2) → p∣n+2 → 1 ≤ realShift D (marked D z p) n) := by
  have hd := row_two h.pos (h.forced p hp)
  have hu := ((row (D/p)).shift_bounds h.pos hd (row_size _ (by omega)) n).2
  rw [marked,promote_shift (tag hp).1.pos (h.odd hp) _ (tag_free hp)]
  constructor
  · split
    · exact le_trans (by unfold ind; split <;> norm_num) hu
    · exact le_rfl
  intro hc hv
  rw [ite_eq_left hv]
  exact le_trans (ite_eq_left (tag_sub hp hc)).ge hu

theorem fee_bounds {D z : ℕ} (h : Params D z) (n : ℕ) :
    0 ≤ fee D z n ∧ realShift D (recipe D z) n ≤ fee D z n ∧
      fee D z n ≤ realShift D (coefficients (base D) true z) n := by
  obtain ⟨hl,hu⟩ := (base D).shift_bounds h.pos h.two h.size n
  refine ⟨fee_nonneg ..,?_,(fee_le ..).trans hu⟩
  rw [recipe_shift]
  by_cases hc : ((base D).modulus z).Coprime (n+2)
  · have ha := hl.trans (ite_eq_left hc).le
    have hx : 1/2 * (((tags D).filter (·∣n+2)).card:ℝ) ≤
        ∑ p ∈ tags D, 1/2 * realShift D (marked D z p) n := by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [←sum_boole (s:=tags D) (p:=fun p => p∣n+2)]
      apply sum_le_sum
      intro p hp
      split
      · exact (tag_bound h hp n).2 hc (by assumption)
      · exact (tag_bound h hp n).1
    rw [fee,ite_eq_left hc]
    exact (sub_le_sub ha hx).trans (le_max_left _ _)
  have h₀ : 0 ≤ ∑ p ∈ tags D, 1/2 * realShift D (marked D z p) n :=
    sum_nonneg (fun p hp => mul_nonneg (by norm_num) (tag_bound h hp n).1)
  exact ((sub_le_self _ h₀).trans (hl.trans (ite_eq_right hc).le)).trans (fee_nonneg ..)
end ChenMoving.Sw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.APTest
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.AP

def debit (D z m : ℕ) : ℝ := ∑ p ∈ (marks D z).filter (·∣m), price D p

def passes (D z n : ℕ) := ((row D).modulus z).Coprime (n+2) ∧ debit D z (n+2)<1

theorem subrow {D E z m : ℕ} (h : E≤D) (hc : ((row D).modulus z).Coprime m) :
    ((row E).modulus z).Coprime m := by
  by_contra h'
  obtain ⟨p,hp,hd,he⟩ := Nat.Prime.not_coprime_iff_dvd.mp h'
  obtain ⟨h₁,h₂,_⟩ := ((row E).factors z p).mp
    (Nat.mem_primeFactors.mpr ⟨hp,hd,((row E).squarefree z).ne_zero⟩)
  have hh := ((row D).factors z p).mpr ⟨h₁,h₂.trans_le (row_stop h),hp⟩
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,(Nat.mem_primeFactors.mp hh).2.1,he⟩) hc

theorem mark_bound {D z p : ℕ} (hz : 2≤z) (ha : (z+1)^3≤D) (h : p∈marks D z) (n : ℕ) :
    0 ≤ realShift D (marked D z p) n ∧
    (((row D).modulus z).Coprime (n+2) → p∣n+2 → 1 ≤ realShift D (marked D z p) n) := by
  obtain ⟨hp,hb,_,hh⟩ := mark_spec h
  have hd := row_two hz hh
  have hu := ((row (D/p)).shift_bounds hz hd (row_size _ (by omega)) n).2
  rw [marked_shift hp (mark_odd hz ha h) hb]
  constructor
  · split
    · exact le_trans (by unfold ind; split <;> norm_num) hu
    · exact le_rfl
  intro hc hv
  rw [ite_eq_left hv]
  exact le_trans (ite_eq_left (subrow (Nat.div_le_self D p) hc)).ge hu

theorem test_bounds {D z : ℕ} (hz : 2≤z) (ha : (z+1)^3≤D) (n : ℕ) :
    0 ≤ ind (passes D z n) ∧ realShift D (blend D z) n ≤ ind (passes D z n) ∧
      ind (passes D z n) ≤ realShift D (coefficients (row D) true z) n := by
  have hd := row_two hz ha
  obtain ⟨hl,hu⟩ := (row D).shift_bounds hz hd (row_size _ (by omega)) n
  have h : 0 ≤ ind (passes D z n) := by unfold ind; split <;> norm_num
  rw [blend_shift]
  refine ⟨h,?_,le_trans ?_ hu⟩
  · have h₀ : 0 ≤ ∑ p ∈ marks D z, price D p * realShift D (marked D z p) n :=
      sum_nonneg (fun p hp => mul_nonneg (price_bounds hz ha hp).1 (mark_bound hz ha hp n).1)
    by_cases hc : ((row D).modulus z).Coprime (n+2)
    · have ha' := hl.trans (ite_eq_left hc).le
      by_cases ht : debit D z (n+2)<1
      · exact le_trans ((sub_le_self _ h₀).trans ha') (ite_eq_left (show passes D z n from ⟨hc,ht⟩)).ge
      have hx : debit D z (n+2) ≤ ∑ p ∈ marks D z, price D p * realShift D (marked D z p) n := by
        rw [debit,sum_filter]
        apply sum_le_sum
        intro p hp
        have he := (price_bounds hz ha hp).1
        split
        · next hv => exact le_mul_of_one_le_right he ((mark_bound hz ha hp n).2 hc hv)
        exact mul_nonneg he (mark_bound hz ha hp n).1
      exact (sub_nonpos.mpr (ha'.trans ((le_of_not_gt ht).trans hx))).trans h
    · exact ((sub_le_self _ h₀).trans (hl.trans (ite_eq_right hc).le)).trans h
  · unfold ind passes
    split_ifs <;> norm_num <;> tauto

end ChenMoving.AP
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.APPrice
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open ChenSquareSample.BrunCut
open scoped Classical
namespace ChenMoving.AP

theorem large_factors {D z n : ℕ} (hc : Clean z (n+2)) (ht : passes D z n) :
    ∀ p∈(n+2).primeFactors,(row D).stop≤p := by
  intro p hp
  obtain ⟨hpr,hpd,hp₀⟩ := Nat.mem_primeFactors.mp hp
  have hpz : z<p := lt_of_not_ge fun H => hc p (Nat.mem_primesLE.mpr ⟨H,hpr⟩) hpd
  by_contra! h'
  have hd := (Nat.mem_primeFactors.mp (((row D).factors z p).mpr ⟨hpz,h',hpr⟩)).2.1
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hpr,hd,hpd⟩) ht.1

theorem logK {z D : ℕ} (hz : 2≤z) (ha : (z+1)^3≤D) {p : ℕ} (hp : p.Prime)
    (hb : (row D).stop≤p) :
    Real.log D ≤ Real.log p + 3*Real.log (z+1:ℕ) +
      if p∈marks D z then Real.log (D/p:ℕ) else 0 := by
  have hd := row_two hz ha
  let K := (z+1)^3
  have hk : 2≤K := (by omega : 2≤z+1).trans (Nat.le_self_pow (by decide : 3≠0) _)
  have hd' : 0<(D:ℝ) := by positivity
  have hp' : 0<(p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hk' : 0<(K:ℝ) := by positivity
  have hh : Real.log K = 3*Real.log (z+1:ℕ) := by
    unfold K
    rw [Nat.cast_pow,Real.log_pow]
    norm_num
  rw [←hh,←Real.log_mul hp'.ne' hk'.ne',←Nat.cast_mul]
  split
  · next h =>
    have he : 2 ≤ D/p := row_two hz (mark_spec h).2.2.2
    have : 0<p := hp.pos
    rw [←Real.log_mul (by positivity) (by positivity),←Nat.cast_mul]
    apply Real.log_le_log hd'
    apply Nat.cast_le.mpr
    calc
      D ≤ (D/p+1)*p := (Nat.lt_mul_div_succ D hp.pos).le.trans_eq (mul_comm ..)
      _ ≤ (K*(D/p))*p := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  · next h =>
    rw [add_zero]
    apply Real.log_le_log hd'
    apply Nat.cast_le.mpr
    by_contra! h'
    have hs : K ≤ D/p := (Nat.le_div_iff_mul_le hp.pos).mpr ((mul_comm K p).le.trans h'.le)
    have he : p<D := lt_of_le_of_lt (Nat.le_mul_of_pos_right p (by omega : 0<K)) h'
    exact h (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hb,by omega⟩,hp⟩,hs⟩)

theorem charge {z D : ℕ} (hz : 2≤z) (ha : (z+1)^3≤D) {p : ℕ} (hp : p.Prime)
    (hb : (row D).stop≤p) :
    (Real.log D - 3*Real.log (z+1:ℕ)) - Real.log p ≤
      (9/5*Real.log D) * (if p∈marks D z then price D p else 0) := by
  have hd := row_two hz ha
  have hD := Real.log_pos (show (1:ℝ)<D by exact_mod_cast (show 1<D by omega))
  have h := logK hz ha hp hb
  split_ifs at h ⊢
  · rw [price,←mul_div_assoc]
    apply (le_div_iff₀ hD).mpr
    linarith only [mul_le_mul_of_nonneg_right h hD.le]
  · linarith only [h]

theorem debit_eq {D z m : ℕ} (hm : 0 < m) :
    debit D z m = ∑ p∈m.primeFactors,if p∈marks D z then price D p else 0 := by
  rw [←sum_filter,debit]
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [mem_filter,Nat.mem_primeFactors,hm.ne',ne_eq,not_false_eq_true,and_true]
  exact ⟨fun h => ⟨⟨(mark_spec h.1).1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

end ChenMoving.AP
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.APCard
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.AP

open BrunCut

theorem log_factors {m : ℕ} (hs : Squarefree m) :
    ∑ p ∈ m.primeFactors,Real.log p = Real.log m := by
  rw [←Real.log_prod (f:=fun p : ℕ => (p:ℝ)) (fun p hp =>
    (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos).ne'),←Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree hs]

theorem four {D z n : ℕ} (hz : 2≤z) (ha : (z+1)^3≤D)
    (hlog : 3*Real.log (z+1:ℕ) ≤ Real.log D/100)
    (hsz : Real.log (n+2:ℕ) ≤ 31/10*Real.log D)
    (hc : Clean z (n+2)) (ht : passes D z n) (hs : Squarefree (n+2)) :
    (n+2).primeFactorsList.length ≤ 4 := by
  have hd := row_two hz ha
  have hD := Real.log_pos (show (1:ℝ)<D by exact_mod_cast (show 1<D by omega))
  have hc' := sum_le_sum (s:=(n+2).primeFactors) (fun p hp =>
    charge hz ha (Nat.prime_of_mem_primeFactors hp) (large_factors hc ht p hp))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,log_factors hs,←mul_sum,←debit_eq (by omega : 0<n+2)] at hc'
  have he : (n+2).primeFactors.card = (n+2).primeFactorsList.length :=
    List.toFinset_card_of_nodup hs.nodup_primeFactorsList
  by_contra! hh
  have h₅ : (5:ℝ) ≤ (n+2).primeFactors.card := by exact_mod_cast (show 5 ≤ (n+2).primeFactors.card by omega)
  have h₁ := mul_le_mul_of_nonneg_right h₅ (show 0≤Real.log D-3*Real.log (z+1:ℕ) by linarith only [hlog,hD])
  have h₂ := mul_le_mul_of_nonneg_left ht.2.le (show 0≤(9/5)*Real.log D by positivity)
  linarith only [hc',hsz,hD,hlog,h₁,h₂]

end ChenMoving.AP
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.APBand
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.AP

theorem amplitude_pos : 0<amplitude := by unfold amplitude; positivity

def unitCost (D z : ℕ) := amplitude * Real.log (z+1:ℕ) / Real.log D

theorem unitCost_pos {D z : ℕ} (hz : 2≤z) (ha : (z+1)^3≤D) : 0<unitCost D z := by
  have hd := row_two hz ha
  exact div_pos (mul_pos amplitude_pos (Real.log_pos (by exact_mod_cast (show 1<z+1 by omega))))
    (Real.log_pos (by exact_mod_cast (show 1<D by omega)))

def band_ok (z : ℕ) := ∀ D : ℕ,(z+1)^3≤D →
  (67/100 * unitCost D z ≤ (row D).mean false z ∧
    (row D).mean true z ≤ 102/100 * unitCost D z)

theorem band_ok_eventually : ∀ᶠ z : ℕ in atTop, band_ok z := by
  let η := min (1/1000) (amplitude/1000)
  have hA := amplitude_pos
  have hη : 0<η := lt_min (by norm_num) (by positivity)
  have h₁ : η≤1/1000 := min_le_left _ _
  have h₂ : η≤amplitude/1000 := min_le_right _ _
  have h₃ : (1+η)^2 ≤ (1001/1000:ℝ)^2 := by gcongr; linarith
  have h₄ : 68/100*amplitude ≤ amplitude*Real.log ((3:ℝ)-1)-η*3 := by
    norm_num
    linarith only [h₂,hA,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hA.le]
  have hm : 0≤ amplitude*Real.log ((3:ℝ)-1)-η*3 := le_trans (by positivity) h₄
  have hmain : 67/100*amplitude ≤ (amplitude*Real.log (3-1)-η*3)/(1+η)^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [h₄,hA,mul_le_mul_of_nonneg_left h₃ hA.le]
  have hupper : (amplitude+3*η)*(1+η) ≤ 102/100*amplitude := by
    apply le_trans (mul_le_mul_of_nonneg_left (show 1+η≤1001/1000 by linarith only [h₁]) (by positivity))
    linarith only [h₂,hA]
  obtain ⟨A,hA'⟩ := scaled_lower_band hη (by norm_num : (2:ℝ)<3) (by norm_num) hm
  obtain ⟨B,hB'⟩ := scaled_upper_band hη
  filter_upwards [eventually_ge_atTop (max 2 (max A B))] with z hz
  intro D ha
  have hk := (Nat.le_self_pow (by decide : 3≠0) _).trans ha
  have hd := row_two (by omega) ha
  have hh : 0<Real.log D := Real.log_pos (by exact_mod_cast (show 1<D by omega))
  have hl := Real.log_natCast_nonneg (z+1)
  constructor
  · rw [unitCost,←mul_div_assoc,div_le_iff₀ hh,←mul_assoc]
    apply (mul_le_mul_of_nonneg_right hmain hl).trans
    exact hA' (z+1) D (by omega) (by omega) (row_min ha)
  · rw [unitCost,←mul_div_assoc,le_div_iff₀ hh,←mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right hupper hl)
    exact hB' (z+1) D (by omega) (by omega) 3 (by norm_num) le_rfl (row_min ha)

end ChenMoving.AP
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SwMean
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Sw
open ChenMoving.AP

theorem large_upper {η : ℝ} (hη : 0<η) :
    ∀ᶠ z : ℕ in atTop, ∀ D : ℕ, Params D z →
      (base D).mean true z * Real.log D ≤ (amplitude/3+η)*4*(1+η)*Real.log (z+1:ℕ) := by
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (band_log_ratio hη)
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp (upper_mean hη)
  filter_upwards [eventually_ge_atTop (max Y Z)] with z hz D h
  let P := (base D).modulus z
  let a := (base D).stop
  have ha : z+1 ≤ a := h.floor
  have hh := h.pos
  have hd := h.two
  have hD : z+1≤D := h.floor.trans h.size
  have hl := Real.log_pos (show (1:ℝ)<D by exact_mod_cast (show 1<D by omega))
  have ho (p) (hp : p∈P.primeFactors) : 2<p := hh.trans_lt (((base D).factors z p).mp hp).1
  have hP : 0<localProduct P := by
    apply prod_pos
    intro p hp
    have h₁ : (2:ℝ)<p := by exact_mod_cast ho p hp
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hb : a≤(row D).stop :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega : 1≤D))
      (by norm_num : (1:ℝ)/4≤1/3))
  have hu : (base D).mean true z ≤ (amplitude/3+η)*localProduct P :=
    hZ D (by omega) P ((base D).squarefree z) ho 3 (by norm_num) le_rfl
      ((by omega : 2≤a).trans hb) (fun p hp => (((base D).factors z p).mp hp).2.1.trans_le hb)
  have ht : (D:ℝ)^(1/4:ℝ)≤a := Nat.le_ceil _
  have he := Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) ht
  rw [Real.log_rpow (by positivity)] at he
  have hr : localProduct P * Real.log a ≤ (1+η)*Real.log (z+1:ℕ) :=
    (hY (z+1) (by omega) a ha).2
  have hA := amplitude_pos
  calc
    _ ≤ ((amplitude/3+η)*localProduct P)*(4*Real.log a) :=
      (mul_le_mul_of_nonneg_right hu hl.le).trans (mul_le_mul_of_nonneg_left
        (by linarith only [he]) (by positivity))
    _ = (amplitude/3+η)*4*(localProduct P*Real.log a) := by ring
    _ ≤ (amplitude/3+η)*4*((1+η)*Real.log (z+1:ℕ)) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by ring

structure Sharp (z : ℕ) : Prop where
  lower : ∀ D, Params D z → 1098/1000 * unitCost D z ≤ (base D).mean false z
  upper : ∀ D, Params D z → (base D).mean true z ≤ 135/100 * unitCost D z
  regular : ∀ D, (z+1)^3≤D → (row D).mean true z ≤ 1001/1000 * unitCost D z

theorem sharp_eventually : ∀ᶠ z : ℕ in atTop, Sharp z := by
  let η := min (1/100000) (amplitude/100000)
  have hA := amplitude_pos
  have hη : 0<η := lt_min (by norm_num) (by positivity)
  have h₁ : η≤1/100000 := min_le_left _ _
  have h₂ : η≤amplitude/100000 := min_le_right _ _
  have h₃ : (1+η)^2 ≤ (100001/100000:ℝ)^2 := by gcongr; linarith
  have h₄ : 10984/10000*amplitude ≤ amplitude*Real.log ((4:ℝ)-1)-η*4 := by
    norm_num
    linarith only [h₂,hA,mul_le_mul_of_nonneg_left Real.log_three_gt_d9.le hA.le]
  have hm : 0≤ amplitude*Real.log ((4:ℝ)-1)-η*4 := le_trans (by positivity) h₄
  have hmain : 1098/1000*amplitude ≤ (amplitude*Real.log (4-1)-η*4)/(1+η)^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [h₄,hA,mul_le_mul_of_nonneg_left h₃ hA.le]
  have hupper : (amplitude+3*η)*(1+η) ≤ 1001/1000*amplitude := by
    apply le_trans (mul_le_mul_of_nonneg_left (show 1+η≤100001/100000 by linarith only [h₁]) (by positivity))
    linarith only [h₂,hA]
  have hu : (amplitude/3+η)*4*(1+η) ≤ 135/100*amplitude := by
    apply le_trans (mul_le_mul_of_nonneg_left (show 1+η≤100001/100000 by linarith only [h₁]) (by positivity))
    linarith only [h₂,hA]
  obtain ⟨A,hA'⟩ := scaled_lower_band hη (by norm_num : (2:ℝ)<4) le_rfl hm
  obtain ⟨B,hB'⟩ := scaled_upper_band hη
  filter_upwards [eventually_ge_atTop (max 2 (max A B)),large_upper hη] with z hz hC
  have hl := Real.log_natCast_nonneg (z+1)
  have hlog {D : ℕ} (ha : (z+1)^3≤D) : 0<Real.log D := by
    have hd := row_two (by omega) ha
    exact Real.log_pos (by exact_mod_cast (show 1<D by omega))
  constructor
  · intro D h
    have hk := h.floor.trans h.size
    rw [unitCost,←mul_div_assoc,div_le_iff₀ (hlog h.cube),←mul_assoc]
    apply (mul_le_mul_of_nonneg_right hmain hl).trans
    exact hA' (z+1) D (by omega) (by omega) h.floor
  · intro D h
    rw [unitCost,←mul_div_assoc,le_div_iff₀ (hlog h.cube),←mul_assoc]
    exact (hC D h).trans (mul_le_mul_of_nonneg_right hu hl)
  · intro D ha
    have hk := (Nat.le_self_pow (by decide : 3≠0) _).trans ha
    rw [unitCost,←mul_div_assoc,le_div_iff₀ (hlog ha),←mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right hupper hl)
    exact hB' (z+1) D (by omega) (by omega) 3 (by norm_num) le_rfl (row_min ha)
end ChenMoving.Sw
end
end
