import Conjectures.Goldbach.Ogp06ModelSquare

-- Density
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

def meets (l : ℤ) (a b n : ℕ) : Prop := a ∣ n ∧ (b:ℤ) ∣ (n:ℤ) + l

def density (l : ℤ) (a b : ℕ) : ℝ :=
  if a.gcd b ∣ l.natAbs then 1 / (a.lcm b:ℝ) else 0

lemma density_nn (l : ℤ) (a b : ℕ) : 0 ≤ density l a b := by
  unfold density;split <;> positivity

lemma density_le (hl : l ≠ 0) (ha : 0 < a) (hb : 0 < b) :
    density l a b ≤ (l.natAbs:ℝ)/(a*b:ℝ) := by
  have ht : 0 < (a.lcm b:ℝ) := Nat.cast_pos.mpr (Nat.lcm_pos ha hb)
  unfold density
  split
  next hg =>
    have h : (a.gcd b:ℝ) ≤ l.natAbs := Nat.cast_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hl) hg)
    rw [div_le_div_iff₀ ht (by positivity),one_mul,product_lcm]
    exact mul_le_mul_of_nonneg_right h ht.le
  next => positivity

lemma meets_cond (h : meets l a b n) : a.gcd b ∣ l.natAbs :=
  gcd_shift h.1 h.2

lemma meets_class (hb : 0 < b) (hl : a.gcd b ∣ l.natAbs) :
    residue (a.lcm b) (meets l a b) := by
  obtain ⟨r,hr⟩ := class_for hb l
  have h1 : (b:ℤ) ∣ (r:ℤ)+l := (hr r).mpr Nat.ModEq.rfl
  have h2 : ((a.gcd b:ℕ):ℤ) ∣ l := Int.natAbs_dvd_natAbs.mp (by simpa using hl)
  have h3 := dvd_sub (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a b)) h1) h2
  rw [add_sub_cancel_right,Int.natCast_dvd_natCast] at h3
  obtain ⟨t,ht,ht'⟩ := Nat.chineseRemainder' (n:=a) (m:=b) h3.modEq_zero_nat.symm
  refine residue.join ⟨0,fun _ => Nat.modEq_zero_iff_dvd.symm⟩ ⟨r,hr⟩
    ⟨t,Nat.modEq_zero_iff_dvd.mp ht,(hr t).mpr ht'⟩

def meetsCount (l : ℤ) (a b X : ℕ) := ((Ioc 0 X).filter (meets l a b)).card

lemma count_err (ha : 0 < a) (hb : 0 < b) (l : ℤ) (X : ℕ) :
    |(meetsCount l a b X:ℝ) - X*density l a b| ≤ 1 := by
  by_cases he : a.gcd b ∣ l.natAbs
  · obtain ⟨r,hr⟩ := meets_class hb he
    have hh : (Ioc 0 X).filter (meets l a b) = AP X (a.lcm b) r := by
      ext;rw [mem_filter,AP,mem_filter,hr]
    rw [meetsCount,hh,density,ite_eq_left he,mul_one_div]
    exact ap_card (Nat.lcm_pos ha hb) X r
  · have hh : (Ioc 0 X).filter (meets l a b) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ h => he (meets_cond (mem_filter.mp h).2)
    simp [meetsCount,hh,density,he]
end Duo

end DM
end

-- FullClass
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma card_class (hd : 0 < d) (he : d ∣ N) (r : ℕ) :
    ((range N).filter (fun n => n ≡ r [MOD d])).card = N/d := by
  have hr := Nat.mod_lt r hd
  refine Eq.trans ?_ (card_range (N/d))
  refine card_nbij' (fun n => n/d) (fun k => (r % d)+d*k) ?_ ?_ ?_ ?_
  · intro n hn
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (by
      rw [mul_comm,Nat.mul_div_cancel' he]
      exact mem_range.mp (mem_filter.mp hn).1))
  · intro k hk
    refine mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩
    · have h := Nat.mul_le_mul_left d (show k+1 ≤ N/d from mem_range.mp hk)
      rw [Nat.mul_div_cancel' he,Nat.mul_succ] at h
      change (r % d)+d*k < N
      omega
    · rw [Nat.ModEq,Nat.add_mul_mod_self_left,Nat.mod_mod]
  · intro n hn
    have he : (n % d)=(r % d) := (mem_filter.mp hn).2
    simpa only [he] using Nat.mod_add_div n d
  · intro k _
    simp only [Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt hr,zero_add]

def freq (N : ℕ) (E : ℕ → Prop) := (∑ n ∈ range N, bit (E n)) / N

lemma freq_count (N : ℕ) (E : ℕ → Prop) [DecidablePred E] :
    freq N E = (((range N).filter E).card:ℝ) / N := by
  have h : (((range N).filter E).card:ℝ) = ∑ _n ∈ (range N).filter E, (1:ℝ) := by simp
  rw [freq,h,sum_filter]
  refine congrArg (fun v : ℝ => v / N) (sum_congr rfl (fun n _ => ?_))
  by_cases h : E n <;> simp [bit,h]

lemma prob_meets (ha : 0 < a) (hb : 0 < b) (hn : 0 < N) (hd : a.lcm b ∣ N) (l : ℤ) :
    freq N (meets l a b) = density l a b := by
  rw [freq_count,density]
  split
  next h =>
    obtain ⟨r,hr⟩ := meets_class hb h
    have hh : (range N).filter (meets l a b) = (range N).filter (fun n => n ≡ r [MOD a.lcm b]) := by
      ext n;rw [mem_filter,mem_filter,hr]
    rw [hh,card_class (Nat.lcm_pos ha hb) hd,Nat.cast_div_charZero hd,div_right_comm]
    rw [div_self (Nat.cast_pos.mpr hn).ne']
  next h =>
    have hh : (range N).filter (meets l a b) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ht => h (meets_cond (mem_filter.mp ht).2)
    simp [hh]
end Duo

end DM
end

-- ExactMass
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

def atLeast (p : ℕ) (z : ℤ) (j : ℕ) := (p:ℤ)^j ∣ z

def exactV (p : ℕ) (z : ℤ) (j : ℕ) :=
  (p:ℤ)^j ∣ z ∧ ¬ (p:ℤ)^(j+1) ∣ z

def bothV (l : ℤ) (p i j n : ℕ) := exactV p n i ∧ exactV p (n+l) j

def localMass (l : ℤ) (p i j : ℕ) := freq (p^(max i j+1)) (bothV l p i j)

lemma bit_and (E F : Prop) : bit (E ∧ F) = bit E * bit F := by
  by_cases he : E <;> by_cases hf : F <;> simp [bit,he,hf]

lemma bit_exact (p : ℕ) (z : ℤ) (i : ℕ) :
    bit (exactV p z i) = bit (atLeast p z i) - bit (atLeast p z (i+1)) := by
  by_cases h : (p:ℤ)^(i+1) ∣ z
  · have h1 := dvd_trans (pow_dvd_pow (p:ℤ) (Nat.le_succ i)) h
    simp [exactV,atLeast,bit,h,h1]
  by_cases h1 : (p:ℤ)^i ∣ z <;> simp [exactV,atLeast,bit,h,h1]

lemma bit_meets (l : ℤ) (p i j n : ℕ) :
    bit (meets l (p^i) (p^j) n) =
      bit (atLeast p n i) * bit (atLeast p (n+l) j) := by
  rw [← bit_and,meets,atLeast,atLeast,← Nat.cast_pow,← Nat.cast_pow,Int.natCast_dvd_natCast]

lemma bit_both (l : ℤ) (p i j n : ℕ) :
    bit (bothV l p i j n) =
      bit (meets l (p^i) (p^j) n) - bit (meets l (p^(i+1)) (p^j) n) -
      bit (meets l (p^i) (p^(j+1)) n) + bit (meets l (p^(i+1)) (p^(j+1)) n) := by
  simp only [bothV,bit_and,bit_exact,bit_meets]
  ring

lemma localMass_eq (hp : 0 < p) (l : ℤ) (i j : ℕ) :
    localMass l p i j =
      density l (p^i) (p^j) - density l (p^(i+1)) (p^j) -
      density l (p^i) (p^(j+1)) + density l (p^(i+1)) (p^(j+1)) := by
  let k := max i j+1
  have hd (a b : ℕ) (ha : a ≤ k) (hb : b ≤ k) :=
    prob_meets (pow_pos hp a) (pow_pos hp b) (pow_pos hp k)
      (Nat.lcm_dvd (pow_dvd_pow p ha) (pow_dvd_pow p hb)) l
  rw [← hd i j (by unfold k;omega) (by unfold k;omega),
    ← hd (i+1) j (by unfold k;omega) (by unfold k;omega),
    ← hd i (j+1) (by unfold k;omega) (by unfold k;omega),
    ← hd (i+1) (j+1) (by unfold k;omega) (by unfold k;omega)]
  simp only [localMass,k,freq,bit_both,sum_add_distrib,sum_sub_distrib,sub_div,add_div]

lemma localMass_nn (l : ℤ) (p i j : ℕ) : 0 ≤ localMass l p i j :=
  div_nonneg (sum_nonneg fun _ _ => bit_nn _) (Nat.cast_nonneg _)
end Duo

end DM
end

-- Difference
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma coeff_one (W : ℕ → ℝ) : coeff W 1 = W 1 := by
  simp [coeff]

lemma coeff_succ (hp : p.Prime) (W : ℕ → ℝ) (i : ℕ) :
    coeff W (p^(i+1)) = W (p^(i+1)) - W (p^i) := by
  have h := invert W (pow_pos hp.pos i)
  have h' := invert W (pow_pos hp.pos (i+1))
  rw [Nat.sum_divisors_prime_pow hp] at h h'
  rw [sum_range_succ,h] at h'
  exact eq_sub_of_add_eq' h'

lemma coeff_mul (hw : PosMul W) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    coeff W (a*b) = coeff W a * coeff W b := by
  let v : ArithmeticFunction ℝ := ⟨fun n => if n = 0 then 0 else W n,by simp⟩
  have he {n} (hn : 0 < n) : v n = W n := ite_eq_right hn.ne'
  have hv : v.IsMultiplicative := by
    refine ⟨(he Nat.one_pos).trans hw.one,?_⟩
    intro m n h
    rcases Nat.eq_zero_or_pos m with rfl|hm
    · simp
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp
    rw [he (Nat.mul_pos hm hn),he hm,he hn,hw.mul _ _ hm hn h]
  have hd (n : ℕ) (hn : 0 < n) : ((moebius:ArithmeticFunction ℝ)*v) n = coeff W n := by
    rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun a b =>
      (moebius:ArithmeticFunction ℝ) a * v b)]
    refine sum_congr rfl fun d h => ?_
    rw [he (Mark.pos_div hn (Nat.mem_divisors.mp h).1)]
    rfl
  rw [← hd _ (Nat.mul_pos ha hb),← hd a ha,← hd b hb]
  exact (isMultiplicative_moebius.intCast.mul hv).map_mul_of_coprime hc

lemma local_diff (hp : p.Prime) (W : ℕ → ℝ) (i : ℕ) :
    localW p (coeff W) (i+1) = localW p W (i+1) - localW p W i / p := by
  unfold localW
  rw [coeff_succ hp,sub_div,pow_succ (p:ℝ),div_div]

lemma sum_coeff (hp : p.Prime) (hs : Summable (localW p W)) :
    Summable (localW p (coeff W)) := by
  rw [← summable_nat_add_iff 1] at hs ⊢
  have h := ((summable_nat_add_iff 1).mp hs).div_const (p:ℝ)
  exact (hs.sub h).congr fun n => (local_diff hp W n).symm
end Duo

end DM
end

-- SeriesData
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

def blockTerm (l : ℤ) (p : ℕ) (W V : ℕ → ℝ) (i j : ℕ) (t : ℕ × ℕ) :=
  W (p^t.1) * V (p^t.2) * density l (p^(t.1+i)) (p^(t.2+j))

lemma density_mono_bd (hl : l ≠ 0) (hp : 0 < p) (a b i j : ℕ) :
    density l (p^(a+i)) (p^(b+j)) ≤ l.natAbs / ((p:ℝ)^a * p^b) := by
  refine (density_le hl (pow_pos hp _) (pow_pos hp _)).trans ?_
  simp only [Nat.cast_pow]
  have h : (1:ℝ) ≤ p := by exact_mod_cast hp
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (mul_le_mul (pow_le_pow_right₀ h (Nat.le_add_right a i))
      (pow_le_pow_right₀ h (Nat.le_add_right b j)) (by positivity) (by positivity))

lemma block_sum (hl : l ≠ 0) (hp : 0 < p) (hw : Summable (localW p W)) (hv : Summable (localW p V))
    (i j : ℕ) : Summable (blockTerm l p W V i j) := by
  have hs := (hw.abs.mul_of_nonneg hv.abs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).mul_left
    (l.natAbs:ℝ)
  refine hs.of_norm_bounded fun t => ?_
  rw [Real.norm_eq_abs,blockTerm,abs_mul,abs_mul,abs_of_nonneg (density_nn _ _ _)]
  refine (mul_le_mul_of_nonneg_left (density_mono_bd hl hp t.1 t.2 i j) (by positivity :
    0 ≤ |W (p^t.1)| * |V (p^t.2)|)).trans_eq ?_
  simp only [localW,abs_div,abs_pow,Nat.abs_cast]
  simp only [div_eq_mul_inv,mul_inv]
  ring

def blockSeries (l : ℤ) (p : ℕ) (W V : ℕ → ℝ) (i j : ℕ) :=
  ∑' t, blockTerm l p W V i j t

lemma tsum_shift₁ {f g : ℕ × ℕ → ℝ} (h : ∀ i j, f (i+1,j) = g (i,j))
    (he : ∀ j, f (0,j) = 0) : ∑' t, f t = ∑' t, g t := by
  let s (t : ℕ × ℕ) := (t.1+1,t.2)
  have hi : Function.Injective s := by rintro ⟨i,j⟩ ⟨a,b⟩;simp [s]
  have hs : Function.support f ⊆ Set.range s := by
    rintro ⟨_|i,j⟩ hh
    · exact (hh (he j)).elim
    exact ⟨(i,j),rfl⟩
  rw [← hi.tsum_eq hs]
  exact tsum_congr fun t => h t.1 t.2

lemma tsum_shift₂ {f g : ℕ × ℕ → ℝ} (h : ∀ i j, f (i,j+1) = g (i,j))
    (he : ∀ i, f (i,0) = 0) : ∑' t, f t = ∑' t, g t := by
  let s (t : ℕ × ℕ) := (t.1,t.2+1)
  have hi : Function.Injective s := by rintro ⟨i,j⟩ ⟨a,b⟩;simp [s]
  have hs : Function.support f ⊆ Set.range s := by
    rintro ⟨i,_|j⟩ hh
    · exact (hh (he i)).elim
    exact ⟨(i,j),rfl⟩
  rw [← hi.tsum_eq hs]
  exact tsum_congr fun t => h t.1 t.2
end Duo

end DM
end

-- SeriesShift
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma block_first (hl : l ≠ 0) (hp : p.Prime) (hw : Summable (localW p W))
    (hv : Summable (localW p V)) (j : ℕ) :
    blockSeries l p (coeff W) V 0 j = blockSeries l p W V 0 j - blockSeries l p W V 1 j := by
  rw [eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq]
  symm
  rw [blockSeries,blockSeries,← (block_sum hl hp.pos hw hv 0 j).tsum_sub
    (block_sum hl hp.pos (sum_coeff hp hw) hv 0 j)]
  refine tsum_shift₁ ?_ ?_
  · intro i k
    simp only [blockTerm,add_zero,coeff_succ hp];ring
  · intro k
    simp only [blockTerm,pow_zero,coeff_one,sub_self]

lemma block_second (hl : l ≠ 0) (hp : p.Prime) (hw : Summable (localW p W))
    (hv : Summable (localW p V)) (i : ℕ) :
    blockSeries l p W (coeff V) i 0 = blockSeries l p W V i 0 - blockSeries l p W V i 1 := by
  rw [eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq]
  symm
  rw [blockSeries,blockSeries,← (block_sum hl hp.pos hw hv i 0).tsum_sub
    (block_sum hl hp.pos hw (sum_coeff hp hv) i 0)]
  refine tsum_shift₂ ?_ ?_
  · intro k j
    simp only [blockTerm,add_zero,coeff_succ hp];ring
  · intro k
    simp only [blockTerm,pow_zero,coeff_one,sub_self]

def localJoint (W V : ℕ → ℝ) (l : ℤ) (p : ℕ) :=
  ∑' t : ℕ × ℕ, W (p^t.1)*V (p^t.2) * localMass l p t.1 t.2

lemma joint_expansion (hl : l ≠ 0) (hp : p.Prime)
    (hw : Summable (localW p W)) (hv : Summable (localW p V)) :
    localJoint W V l p = blockSeries l p (coeff W) (coeff V) 0 0 := by
  have hs := block_sum hl hp.pos hw hv
  rw [block_first hl hp hw (sum_coeff hp hv),block_second hl hp hw hv,
    block_second hl hp hw hv,sub_sub_sub_comm]
  unfold localJoint blockSeries
  rw [← (hs 0 0).tsum_sub (hs 1 0),← (hs 0 1).tsum_sub (hs 1 1),
    ← ((hs 0 0).sub (hs 1 0)).tsum_sub ((hs 0 1).sub (hs 1 1))]
  refine tsum_congr fun t => ?_
  simp only [localMass_eq hp.pos,blockTerm,add_zero]
  ring
end Duo

end DM
end

-- GoodFactors
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

def normLocal (W : ℕ → ℝ) (p : ℕ) := (1-1/(p:ℝ)) * ∑' i, localW p W i

lemma normLocal_eq (hp : p.Prime) (hw : Summable (localW p W)) :
    ∑' i, localW p (coeff W) i = normLocal W p := by
  have h := (summable_nat_add_iff 1).mpr hw
  rw [(sum_coeff hp hw).tsum_eq_zero_add,normLocal]
  simp only [local_diff hp]
  rw [h.tsum_sub (hw.div_const _),tsum_div_const]
  have he : localW p (coeff W) 0 = localW p W 0 := by simp [localW,coeff_one]
  rw [he,← add_sub_assoc,← hw.tsum_eq_zero_add]
  ring

lemma edge₁ (hw : PosMul W) (V : ℕ → ℝ) (l : ℤ) (p j : ℕ) :
    blockTerm l p (coeff W) (coeff V) 0 0 (0,j) = localW p (coeff V) j := by
  simp [blockTerm,localW,density,coeff_one,hw.one,Nat.lcm_one_left,div_eq_mul_inv]

lemma edge₂ (hv : PosMul V) (W : ℕ → ℝ) (l : ℤ) (p i : ℕ) :
    blockTerm l p (coeff W) (coeff V) 0 0 (i,0) = localW p (coeff W) i := by
  simp [blockTerm,localW,density,coeff_one,hv.one,Nat.lcm_one_right,div_eq_mul_inv]

lemma off_edge (hl : ¬p ∣ l.natAbs) (hi : i ≠ 0) (hj : j ≠ 0) (W V : ℕ → ℝ) :
    blockTerm l p W V 0 0 (i,j) = 0 := by
  have hh : ¬Nat.gcd (p^i) (p^j) ∣ l.natAbs :=
    fun h => hl (dvd_trans (Nat.dvd_gcd (dvd_pow_self p hi) (dvd_pow_self p hj)) h)
  simp [blockTerm,density,hh]

lemma good_formula (hl : l ≠ 0) (hp : p.Prime) (hd : ¬p ∣ l.natAbs)
    (hw : PosMul W) (hv : PosMul V) (hs : Summable (localW p W)) (ht : Summable (localW p V)) :
    localJoint W V l p = normLocal W p + normLocal V p - 1 := by
  have hu := block_sum hl hp.pos (sum_coeff hp hs) (sum_coeff hp ht) 0 0
  have he (i : ℕ) :
      (∑' j, blockTerm l p (coeff W) (coeff V) 0 0 (i+1,j)) = localW p (coeff W) (i+1) := by
    rw [tsum_eq_single 0 (fun j hj => off_edge hd (Nat.succ_ne_zero _) hj _ _),edge₂ hv]
  rw [joint_expansion hl hp hs ht,blockSeries,hu.tsum_prod,hu.prod.tsum_eq_zero_add]
  simp only [edge₁ hw,he,normLocal_eq hp ht]
  rw [← normLocal_eq hp hs,(sum_coeff hp hs).tsum_eq_zero_add]
  have h0 : localW p (coeff W) 0 = 1 := by simp [localW,coeff_one,hw.one]
  rw [h0];ring
end Duo

end DM
end

-- RatioBounds
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

def ratio (W V : ℕ → ℝ) (l : ℤ) (p : ℕ) :=
  if p.Prime then localJoint W V l p / (normLocal W p * normLocal V p) else 1

lemma normLocal_lb (hp : p.Prime) (hw : PosMul W) (hs : Summable (localW p W)) :
    1-1/(p:ℝ) ≤ normLocal W p := by
  have h1 : 1 ≤ ∑' i : ℕ, localW p W i := by
    have he := hs.le_tsum 0 (fun n _ => div_nonneg (hw.nn _) (by positivity))
    simpa [localW,hw.one] using he
  exact le_mul_of_one_le_right
    (sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hp.one_le) (Nat.cast_nonneg _))) h1

lemma normLocal_bounds (hp : p.Prime) (hw : PosMul W) (hs : Summable (localW p W))
    (he : geom W 4 p) (ht : (24:ℝ) ≤ p) :
    1/2 ≤ normLocal W p ∧ |normLocal W p - 1| ≤ 24/p := by
  have h1 := normLocal_lb hp hw hs
  have h2 : 1/(p:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h3 : 1/(p:ℝ) ≤ 24/p := div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  refine ⟨by linarith,abs_le.mpr ⟨by linarith,?_⟩⟩
  have hh : ∑' i, localW p W i ≤ 1 + 24/p := by
    rw [hs.tsum_eq_zero_add]
    have h0 : localW p W 0 = 1 := by simp [localW,hw.one]
    rw [h0]
    apply add_le_add le_rfl
    refine le_of_tendsto ((summable_nat_add_iff 1).mpr hs).tendsto_sum_tsum_nat
      (Eventually.of_forall fun N => ?_)
    have h4 := he.tail (by norm_num) hp (by linarith) (by norm_num : Real.log p * (1-1) ≤ 1) N
    simpa only [Sift.tail,Sift.tilt,Real.rpow_one,Nat.cast_pow,localW,
      show (6:ℝ)*4 = 24 by norm_num] using h4
  have hn : 0 ≤ ∑' i, localW p W i := tsum_nonneg fun _ => div_nonneg (hw.nn _) (by positivity)
  have hu : normLocal W p ≤ 1 + 24/p :=
    (mul_le_of_le_one_left hn (sub_le_self _ (by positivity : 0 ≤ 1/(p:ℝ)))).trans hh
  linarith

lemma ratio_err (hp : 0 < x) (h1 : 1/2 ≤ y) (h2 : 1/2 ≤ z)
    (hy : |y-1| ≤ 24/x) (hz : |z-1| ≤ 24/x) :
    |(y+z-1)/(y*z)-1| ≤ 2304/x^2 := by
  have he : 0 < y*z := mul_pos (by linarith) (by linarith)
  have hh : (1:ℝ)/4 ≤ y*z := by nlinarith
  rw [div_sub_one he.ne',show y+z-1-y*z = -((y-1)*(z-1)) by ring,abs_div,
    abs_of_pos he,abs_neg,abs_mul]
  refine (div_le_div₀ (by positivity) (mul_le_mul hy hz (abs_nonneg _) (by positivity))
    (by norm_num : (0:ℝ) < 1/4) hh).trans_eq ?_
  ring
end Duo

end DM
end

-- ProductData
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

def moments (W : ℕ → ℝ) := ∀ p : ℕ, p.Prime → Summable (localW p W)

def controlled (U : ℕ → ℝ) :=
  ∀ᶠ n : ℕ in atTop, |U n - 1| ≤ 2304 / (n:ℝ)^2

lemma ratio_control (hl : l ≠ 0) (hw : Profile W) (hv : Profile V)
    (hs : moments W) (ht : moments V) : controlled (ratio W V l) := by
  obtain ⟨a,ha⟩ := hw.ram
  obtain ⟨b,hb⟩ := hv.ram
  filter_upwards [eventually_gt_atTop l.natAbs,eventually_gt_atTop a,eventually_gt_atTop b,
    eventually_ge_atTop 24] with p hp he hu h24
  rw [ratio]
  split
  next h =>
    have hd : ¬p ∣ l.natAbs := fun h => hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hl) h)
    have h24' : (24:ℝ) ≤ p := by exact_mod_cast h24
    have h1 := normLocal_bounds h hw.toPosMul (hs p h) (square_geom (ha p he h)) h24'
    have h2 := normLocal_bounds h hv.toPosMul (ht p h) (square_geom (hb p hu h)) h24'
    rw [good_formula hl h hd hw.toPosMul hv.toPosMul (hs p h) (ht p h)]
    exact ratio_err (Nat.cast_pos.mpr h.pos) h1.1 h2.1 h1.2 h2.2
  next =>
    rw [sub_self,abs_zero]
    positivity

lemma controlled.sums (h : controlled U) : Summable (fun n => |U n - 1|) := by
  have ht := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 2304
  refine ht.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h] with n hn
  rwa [Real.norm_eq_abs,abs_abs,mul_one_div]

def run (U : ℕ → ℝ) (n : ℕ) := ∏ p ∈ range n, U p
def infinite (U : ℕ → ℝ) := limUnder atTop (run U)
def normBound (U : ℕ → ℝ) := Real.exp (∑' n, |U n - 1|)

lemma controlled.run_le (h : controlled U) (n : ℕ) :
    |run U n| ≤ normBound U := by
  have he := h.sums.sum_le_tsum (range n) (fun _ _ => abs_nonneg _)
  refine le_trans ?_ (Real.exp_le_exp.mpr he)
  rw [run,abs_prod,Real.exp_sum]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p _ => ?_
  have h1 := abs_add_le (U p - 1) 1
  rw [sub_add_cancel,abs_one] at h1
  exact h1.trans (Real.add_one_le_exp _)
end Duo

end DM
end
