import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup043

-- Screen
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

def bothClear (P : Finset ℕ) (l : ℤ) (n : ℕ) :=
  ∀ p ∈ P, ¬ p ∣ n ∧ ¬ (p:ℤ) ∣ (n:ℤ)+l

def sift (H m r : ℕ) (l : ℤ) (P : Finset ℕ) := (AP H m r).filter (bothClear P l)

def rate (P : Finset ℕ) := ∏ p ∈ P, (1-2/(p:ℝ))

lemma rate_range (hp : primes P) : 0 ≤ rate P ∧ rate P ≤ 1 := by
  have h (p) (hx : p ∈ P) : 0 ≤ 1-2/(p:ℝ) := sub_nonneg.mpr
    (div_le_one_of_le₀ (by exact_mod_cast (hp p hx).two_le) (Nat.cast_nonneg _))
  exact ⟨prod_nonneg h,prod_le_one₀ h (fun _ _ => sub_le_self _ (by positivity))⟩

lemma rate_hi (hp : primes P) : rate P ≤ Real.exp (-2*Sound.invs P) := by
  rw [Sound.invs,mul_sum,Real.exp_sum]
  refine prod_le_prod₀ (fun p h => sub_nonneg.mpr (div_le_one_of_le₀
    (by exact_mod_cast (hp p h).two_le) (Nat.cast_nonneg _))) fun p _ => ?_
  exact le_trans (le_of_eq (by ring)) (Real.add_one_le_exp _)

lemma extended {t : ℕ} (hc : m.Coprime p) (H r : ℕ) (l : ℤ) (P : Finset ℕ) :
    ∃ u : ℕ, ((sift H m r l P).filter fun n => n ≡ t [MOD p]) =
      sift H (m*p) u l P := by
  obtain ⟨u,hm,hp⟩ := Nat.chineseRemainder hc r t
  refine ⟨u,?_⟩
  ext n
  simp only [sift,AP,mem_filter,← Nat.modEq_and_modEq_iff_modEq_mul hc]
  exact ⟨fun ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ => ⟨⟨h1,h2.trans hm.symm,h4.trans hp.symm⟩,h3⟩,
    fun ⟨⟨h1,h2,h3⟩,h4⟩ => ⟨⟨⟨h1,h2.trans hm⟩,h4⟩,h3.trans hp⟩⟩

lemma sieve_split (hp : p.Prime) (hl : ¬ p ∣ l.natAbs) (hc : m.Coprime p)
    (H r : ℕ) (P : Finset ℕ) :
    ∃ u v : ℕ, ((sift H m r l (insert p P)).card:ℝ) =
      (sift H m r l P).card - ((sift H (m*p) u l P).card:ℝ) - (sift H (m*p) v l P).card := by
  obtain ⟨t,ht⟩ := class_for hp.pos l
  obtain ⟨u,hu⟩ := extended (t:=0) hc H r l P
  obtain ⟨v,hv⟩ := extended (t:=t) hc H r l P
  let A := sift H m r l P
  have he : sift H m r l (insert p P) =
      A.filter (fun n => ¬p ∣ n ∧ ¬(p:ℤ) ∣ (n:ℤ)+l) := by
    ext n;simp only [A,sift,mem_filter,bothClear,forall_mem_insert];tauto
  refine ⟨u,v,?_⟩
  rw [he,← hu,← hv]
  change ((A.filter _).card:ℝ) = (A.card:ℝ) - ((A.filter _).card:ℝ) - ((A.filter _).card:ℝ)
  have hc' (s : Finset ℕ) : (s.card:ℝ) = ∑ _n ∈ s, (1:ℝ) := by simp
  simp only [hc',sum_filter,← sum_sub_distrib,Nat.modEq_zero_iff_dvd,← ht]
  refine sum_congr rfl fun n _ => ?_
  have hne : ¬ (p ∣ n ∧ (p:ℤ) ∣ (n:ℤ)+l) := by
    rintro ⟨h1,h2⟩
    apply hl
    simpa using gcd_shift h1 h2
  split_ifs <;> norm_num <;> tauto
end Twin

end DM
end

-- ScreenCost
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

def err (X T Z σ : ℝ) (P : Finset ℕ) :=
  (T+X*(Z/T)^σ)*Real.exp (6*Sound.invs P)

lemma err_base (hx : 0 ≤ x) (ht : 1 ≤ T) (hz : 0 ≤ Z) (σ : ℝ) (P : Finset ℕ) :
    1 ≤ err x T Z σ P := by
  have h1 : 1 ≤ T+x*(Z/T)^σ := ht.trans (le_add_of_nonneg_right (by positivity))
  exact one_le_mul_of_one_le_of_one_le h1
    (Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) (Mark.invs_nn _)))

lemma err_full (hx : 0 ≤ x) (ht : 1 ≤ T) (hz : T ≤ Z) (hs : 0 ≤ σ) (P : Finset ℕ) :
    x+1 ≤ err x T Z σ P := by
  have h1 := Real.one_le_rpow ((one_le_div (zero_lt_one.trans_le ht)).mpr hz) hs
  have h2 := le_mul_of_one_le_right hx h1
  exact (show x+1 ≤ T+x*(Z/T)^σ by linarith).trans
    (le_mul_of_one_le_right (by linarith)
      (Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) (Mark.invs_nn _))))

lemma err_step (hx : 0 ≤ x) (ht : 0 < T) (hz : 0 ≤ Z) (hp : 0 < (p:ℝ))
    (hs : (p:ℝ)^σ ≤ 3) (hn : p ∉ P) :
    err x T Z σ P + err (x/p) (T/p) Z σ P + err (x/p) (T/p) Z σ P ≤
      err x T Z σ (insert p P) := by
  have he : (Z/(T/p))^σ = (Z/T)^σ * (p:ℝ)^σ := by
    rw [show Z/(T/p) = Z/T*p by field_simp, Real.mul_rpow (by positivity) hp.le]
  have h1 : (T+x*(Z/T)^σ) + (T/p+x/p*((Z/T)^σ*(p:ℝ)^σ)) +
      (T/p+x/p*((Z/T)^σ*(p:ℝ)^σ)) ≤
      (T+x*(Z/T)^σ) * (6*(1/(p:ℝ))+1) := by
    have h2 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ x*(Z/T)^σ)
    field_simp
    linarith
  unfold err
  rw [he,← add_mul,← add_mul,Sound.invs,Sound.invs,sum_insert hn,mul_add 6,Real.exp_add,
    ← mul_assoc (T+x*(Z/T)^σ) (Real.exp _) (Real.exp _)]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact h1.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))

lemma err_merge {a b c A D E F : ℝ} (hp : 0 < (p:ℝ))
    (ha : |a-A| ≤ E) (hb : |b-A/p| ≤ F) (hc : |c-A/p| ≤ F)
    (he : E+F+F ≤ D) : |a-b-c - (1-2/(p:ℝ))*A| ≤ D := by
  rw [show a-b-c-(1-2/(p:ℝ))*A = (a-A)-(b-A/p)-(c-A/p) by field_simp;ring]
  exact (abs_sub ..).trans ((add_le_add
    ((abs_sub ..).trans (add_le_add ha hb)) hc).trans he)
end Twin

end DM
end

-- ScreenLaw
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

lemma sift_err (hz : 0 ≤ Z) (hs : 0 ≤ σ) (hp : primes P) (hm : 0 < m)
    (hT : 1 ≤ T) (ha : ∀ p ∈ P, ¬p ∣ l.natAbs ∧ m.Coprime p ∧ (p:ℝ) ≤ Z ∧ (p:ℝ)^σ ≤ 3)
    (H r : ℕ) :
    |((sift H m r l P).card:ℝ) - rate P * ((H:ℝ)/m)| ≤ err (H/m) T Z σ P := by
  induction P using Finset.induction_on generalizing m r T with
  | empty =>
    have he : sift H m r l ∅ = AP H m r := by ext;simp [sift,bothClear]
    rw [he,rate,prod_empty,one_mul]
    exact (ap_card hm _ _).trans (err_base (by positivity) hT hz _ _)
  | @insert p P hn ih =>
    rcases le_total T Z with ht|ht
    · refine le_trans ?_ (err_full (by positivity) hT ht hs _)
      have hcard := (Nat.cast_le.mpr (card_le_card
        (show sift H m r l (insert p P) ⊆ AP H m r from filter_subset _ _)) :
          ((sift H m r l (insert p P)).card:ℝ) ≤ _)
      have hlim := (abs_le.mp (ap_card hm H r)).2
      obtain ⟨h1,h2⟩ := rate_range hp
      have h3 := mul_le_of_le_one_left (by positivity : 0 ≤ (H:ℝ)/m) h2
      have h4 := mul_nonneg h1 (by positivity : 0 ≤ (H:ℝ)/m)
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (sift H m r l (insert p P)).card]
    obtain ⟨hl,hc,hz',hσ⟩ := ha p (mem_insert_self _ _)
    have hpr := hp p (mem_insert_self _ _)
    have hpos : 0 < (p:ℝ) := Nat.cast_pos.mpr hpr.pos
    have hP : primes P := fun q hq => hp q (mem_insert_of_mem hq)
    have hq := fun q (h : q ∈ P) => ha q (mem_insert_of_mem h)
    have hc' (q : ℕ) (h : q ∈ P) : (m*p).Coprime q :=
      (hq q h).2.1.mul_left (hpr.coprime_iff_not_dvd.mpr
        (mt (Nat.prime_dvd_prime_iff_eq hpr (hP q h)).mp (ne_of_mem_of_not_mem h hn).symm))
    have h' (a : ℕ) :
        |((sift H (m*p) a l P).card:ℝ) - rate P * ((H:ℝ)/m)/p| ≤
          err (H/m/p) (T/p) Z σ P := by
      rw [mul_div_assoc,div_div,← Nat.cast_mul]
      exact ih hP (Nat.mul_pos hm hpr.pos) ((one_le_div hpos).mpr (hz'.trans ht))
        (fun q h => ⟨(hq q h).1,hc' q h,(hq q h).2.2⟩) a
    obtain ⟨a,b,he⟩ := sieve_split hpr hl hc H r P
    rw [he,rate,prod_insert hn,mul_assoc]
    exact err_merge hpos (ih hP hm hT hq r) (h' a) (h' b)
      (err_step (by positivity) (zero_lt_one.trans_le hT) hz hpos hσ hn)
end Twin

end DM
end
