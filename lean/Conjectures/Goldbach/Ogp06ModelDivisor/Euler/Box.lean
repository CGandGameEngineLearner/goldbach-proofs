import Conjectures.Goldbach.Ogp06ModelDivisor.Mean.Periodic

section
noncomputable section
open Finset Filter 
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}


def numbers (S : Finset ℕ) (s : ℕ → Finset ℕ) :=
  (S.pi s).image (fun v => ∏ p ∈ S.attach, p.val^(v p.val p.property))

def smooth (S : Finset ℕ) (n : ℕ) := 0 < n ∧ n.primeFactors ⊆ S

def make (S : Finset ℕ) (v : ∀ p, p ∈ S → ℕ) :=
  ∏ p ∈ S.attach, p.val^(v p.val p.property)

lemma small_eq (h : smooth S n) : small S n = n := by
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization h.1.ne').symm
  symm
  refine prod_subset h.2 fun p _ hp => ?_
  have ht : n.factorization p = 0 := by
    by_contra hn
    exact hp (by rwa [← Nat.support_factorization,Finsupp.mem_support_iff])
  rw [ht,pow_zero]

lemma make_eq (h : smooth S n) : make S (fun p _ => n.factorization p) = n :=
  (prod_attach S (fun p => p^(n.factorization p))).trans (small_eq h)

variable {v z : ∀ p, p ∈ S → ℕ}

lemma make_pos (hs : PrimeSet S) (v : ∀ p, p ∈ S → ℕ) : 0 < make S v :=
  prod_pos fun p _ => pow_pos (hs _ p.property).pos _

lemma val_make (hs : PrimeSet S) (v : ∀ p, p ∈ S → ℕ) (hp : p ∈ S) :
    (make S v).factorization p = v p hp := by
  rw [make,Nat.factorization_prod (fun q _ => pow_ne_zero _ (hs _ q.property).ne_zero),
    Finsupp.finsetSum_apply,sum_eq_single_of_mem (⟨p,hp⟩ : S) (mem_attach _ _)]
  · exact Nat.factorization_pow_self (hs p hp)
  intro q hq hne
  have hh : q.val ≠ p := fun h => hne (Subtype.ext h)
  exact Nat.factorization_eq_zero_of_not_dvd ((hs p hp).coprime_iff_not_dvd.mp
    (((Nat.coprime_primes (hs p hp) (hs q q.property)).mpr hh.symm).pow_right _))

lemma make_inj (hs : PrimeSet S) : Function.Injective (make S) := by
  intro v z he
  funext p hp
  rw [← val_make hs v hp,← val_make hs z hp,he]

lemma make_smooth (hs : PrimeSet S) (v : ∀ p, p ∈ S → ℕ) : smooth S (make S v) := by
  refine ⟨make_pos hs v,fun p hp => ?_⟩
  obtain ⟨hp,ht,_⟩ := Nat.mem_primeFactors.mp hp
  by_contra hn
  refine hp.coprime_iff_not_dvd.mp (Nat.coprime_prod_right_iff.mpr ?_) ht
  intro q _
  exact ((Nat.coprime_primes hp (hs q q.property)).mpr
    (fun h => hn (h.symm ▸ q.property))).pow_right _

lemma mem_numbers (hs : PrimeSet S) :
    n ∈ numbers S s ↔ smooth S n ∧ ∀ p ∈ S, n.factorization p ∈ s p := by
  change n ∈ (S.pi s).image (make S) ↔ _
  constructor
  · intro hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    refine ⟨make_smooth hs v,fun p hp => ?_⟩
    rw [val_make hs v hp]
    exact mem_pi.mp hv p hp
  rintro ⟨hn,ht⟩
  exact mem_image.mpr ⟨fun p _ => n.factorization p,mem_pi.mpr ht,make_eq hn⟩

end OGP.Model
end
end

section
noncomputable section
open Finset Filter 
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}


def profile {α : Type*} [CommMonoid α] (S : Finset ℕ) (a : ℕ → ℕ → α) (n : ℕ) :=
  ∏ p ∈ S, a p (n.factorization p)

lemma euler {α : Type*} [CommSemiring α] (hs : PrimeSet S)
    (A : ℕ → ℕ → α) (s : ℕ → Finset ℕ) :
    (∑ n ∈ numbers S s, profile S A n) = ∏ p ∈ S, ∑ j ∈ s p, A p j := by
  change (∑ n ∈ (S.pi s).image (make S), profile S A n) = _
  rw [sum_image (make_inj hs).injOn,prod_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [profile,← prod_attach S]
  exact prod_congr rfl fun p _ => congrArg (A p.val) (val_make hs v p.property)

lemma euler_bound (hs : PrimeSet S) (ht : ∀ n ∈ T, smooth S n)
    (hp : ∀ p ∈ S, ∀ j, 0 ≤ A p j)
    (hb : ∀ p ∈ S, ∀ J : ℕ, ∑ j ∈ range J, A p j ≤ W p) :
    (∑ n ∈ T, profile S A n) ≤ ∏ p ∈ S, W p := by
  let L := T.sup id
  have hT : T ⊆ numbers S (fun _ => range L) := by
    intro n hn
    have h := ht n hn
    exact (mem_numbers hs).mpr ⟨h,fun p _ => mem_range.mpr
      ((Nat.factorization_lt p h.1.ne').trans_le (le_sup (f:=id) hn))⟩
  refine (sum_le_sum_of_subset_of_nonneg (f:=profile S A) hT (fun n _ _ => prod_nonneg (fun p h => hp p h _))).trans ?_
  rw [euler hs]
  exact Finset.prod_le_prod₀ (fun p h => sum_nonneg (fun j _ => hp p h j)) (fun p h => hb p h L)

lemma small_coprime_out (hs : PrimeSet S) (hp : p.Prime) (hn : p ∉ S) (n : ℕ) :
    p.Coprime (small S n) :=
  Nat.coprime_prod_right_iff.mpr fun q hq => ((Nat.coprime_primes hp (hs q hq)).mpr
    (fun he => hn (he.symm ▸ hq))).pow_right _

lemma model_eq (hw : Weight W) (hs : PrimeSet S) (n : ℕ) :
    model S W n = profile S (fun p j => W (p^j)) n := by
  induction S using Finset.induction_on with
  | empty => simp [model,small,profile,hw.one]
  | @insert p S hp ih =>
    have ht := hs.sub (subset_insert _ _)
    rw [profile,prod_insert hp,← show model S W n = ∏ q ∈ S, W (q^(n.factorization q)) from ih ht,
      model,model,small,prod_insert hp]
    exact hw.mul _ _ ((small_coprime_out ht (hs _ (mem_insert_self _ _)) hp n).pow_left _)

lemma weight_eq_profile (hw : Weight W) (hs : PrimeSet S) (hn : smooth S n) :
    W n = profile S (fun p j => W (p^j)) n := by
  simpa only [model,small_eq hn] using model_eq hw hs n

lemma profile_mul {α : Type*} [CommMonoid α] (S : Finset ℕ) (A B : ℕ → ℕ → α) (n : ℕ) :
    profile S (fun p j => A p j * B p j) n = profile S A n * profile S B n :=
  prod_mul_distrib

lemma profile_rpow (hn : smooth S n) (t : ℝ) :
    profile S (fun p j => ((p:ℝ)^j)^t) n = (n:ℝ)^t := by
  rw [profile,Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
  exact congrArg (fun q : ℝ => q^t) (by exact_mod_cast small_eq hn)

lemma profile_local (hw : Weight W) (hs : PrimeSet S) (hn : smooth S n) :
    profile S (fun p j => localW p W j) n = W n/n := by
  rw [profile,weight_eq_profile hw hs hn,profile]
  simp only [localW,prod_div_distrib]
  rw [show (∏ p ∈ S, (p:ℝ)^(n.factorization p)) = n by exact_mod_cast small_eq hn]

end OGP.Model
end
end

section
noncomputable section
open Finset Filter 
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}


def difference (A : ℕ → ℕ → ℝ) (p : ℕ) : ℕ → ℝ
  | 0 => A p 0
  | j+1 => A p (j+1) - A p j

def divisors (S : Finset ℕ) (n : ℕ) := n.divisors.filter (smooth S)

def divsum (S : Finset ℕ) (A : ℕ → ℕ → ℝ) (n : ℕ) :=
  ∑ d ∈ divisors S n, profile S A d

lemma diff_sum (A : ℕ → ℕ → ℝ) (p j : ℕ) :
    ∑ i ∈ range (j+1), difference A p i = A p j := by
  induction j with
  | zero => simp [difference]
  | succ j ih => rw [sum_range_succ,ih,difference,add_sub_cancel]

lemma smooth.le (h : smooth S m) (hn : 0 < n) :
    m ∣ n ↔ ∀ p ∈ S, m.factorization p ≤ n.factorization p := by
  rw [← Nat.factorization_le_iff_dvd h.1.ne' hn.ne',Finsupp.le_def]
  refine ⟨fun he p _ => he p,fun he p => ?_⟩
  by_cases ht : p ∈ S
  · exact he p ht
  have hp : m.factorization p = 0 := by
    by_contra h'
    exact ht (h.2 (by rwa [← Nat.support_factorization,Finsupp.mem_support_iff]))
  rw [hp];exact Nat.zero_le _

lemma divisors_eq (hs : PrimeSet S) (hn : 0 < n) :
    divisors S n = numbers S (fun p => range (n.factorization p+1)) := by
  ext m
  rw [divisors,mem_filter,Nat.mem_divisors,mem_numbers hs]
  simp only [mem_range,Nat.lt_succ_iff]
  exact ⟨fun h => ⟨h.2,(h.2.le hn).mp h.1.1⟩,fun h => ⟨⟨(h.1.le hn).mpr h.2,hn.ne'⟩,h.1⟩⟩

theorem invert (hs : PrimeSet S) (hn : 0 < n) (A : ℕ → ℕ → ℝ) :
    profile S A n = divsum S (difference A) n := by
  rw [divsum,divisors_eq hs hn,euler hs]
  simp only [diff_sum,profile]

def modelCoeff (W : ℕ → ℝ) := difference (fun p j => W (p^j))
def excludeCoeff := difference (fun _ j => if j = 0 then 1 else 0)

lemma expand_model (hw : Weight W) (hs : PrimeSet S) (hn : 0 < n) :
    model S W n = divsum S (modelCoeff W) n := by
  rw [model_eq hw hs n,invert hs hn]
  rfl

lemma exclude_values (p : ℕ) : excludeCoeff p 0 = 1 ∧ excludeCoeff p 1 = -1 ∧
    ∀ j : ℕ, 2 ≤ j → excludeCoeff p j = 0 := by
  refine ⟨by rfl,by norm_num [excludeCoeff,difference],?_⟩
  intro j hj
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hj
  simp [excludeCoeff,difference]

lemma expand_without (W : ℕ → ℝ) (hs : PrimeSet S) (hn : 0 < n) :
    without S W n = W n * divsum S excludeCoeff n := by
  rw [excludeCoeff,← invert hs hn,profile,without,mask]
  split
  next h =>
    have he (p : ℕ) (hp : p ∈ S) := Nat.factorization_eq_zero_of_not_dvd (h p hp)
    rw [prod_eq_one (fun p hp => ite_eq_left (he p hp)),mul_one]
  next h =>
    unfold avoid at h
    push Not at h
    obtain ⟨p,hp,hpn⟩ := h
    have h₁ := Nat.mem_primeFactors.mpr ⟨hs p hp,hpn,hn.ne'⟩
    rw [← Nat.support_factorization,Finsupp.mem_support_iff] at h₁
    rw [prod_eq_zero hp (ite_eq_right h₁),mul_zero]

end OGP.Model
end
end

section
noncomputable section
open Finset Filter 
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}


def rateAt (C : ℝ) (p j : ℕ) := (C/p)^j
def price (C : ℝ) (S : Finset ℕ) (d : ℕ) := profile S (rateAt C) d

def densityAt (W : ℕ → ℝ) (d : ℕ) (X : ℝ) := normSum (mask (fun n => d ∣ n) W) X

structure Multiple (S : Finset ℕ) (W : ℕ → ℝ) (B C : ℝ) : Prop where
  nn : ∀ n, 0 ≤ W n
  pos : 0 ≤ B
  one : 1 ≤ C
  cost : ∀ d : ℕ, smooth S d → ∀ X : ℝ, 0 < X → densityAt W d X ≤ B*price C S d

lemma price_pos (h : 0 ≤ C) (S : Finset ℕ) (d : ℕ) : 0 ≤ price C S d :=
  prod_nonneg fun _ _ => by unfold rateAt;positivity

lemma price_one (h : smooth S d) : price 1 S d = 1/d := by
  simp only [price,profile,rateAt,div_pow,one_pow,prod_div_distrib,prod_const_one,
    show (∏ p ∈ S, (p:ℝ)^(d.factorization p)) = d by exact_mod_cast small_eq h]

lemma price_le (h : smooth S d) (hc : 1 ≤ C) : 1/(d:ℝ) ≤ price C S d := by
  rw [← price_one h]
  exact Finset.prod_le_prod₀ (fun p _ => by unfold rateAt;positivity)
    (fun p _ => by unfold rateAt; gcongr)

lemma plain_density (hd : 0 < d) (hx : 0 < X) : densityAt plain d X ≤ 1/d := by
  let S := (Icc 1 ⌊X⌋₊).filter fun n => d ∣ n
  have h : S.card ≤ ⌊X⌋₊/d := by
    refine le_trans (b:=(Icc 1 (⌊X⌋₊/d)).card) ?_ (by simp [Nat.card_Icc])
    refine card_le_card_of_injOn (fun n => n/d) ?_ ?_
    · intro n hn
      obtain ⟨hn,h⟩ := mem_filter.mp hn
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hn).1 h) hd,
        Nat.div_le_div_right (mem_Icc.mp hn).2⟩
    intro n hn m hm he
    exact (Nat.div_mul_cancel (mem_filter.mp hn).2).symm.trans
      ((congrArg (fun i => i*d) he).trans (Nat.div_mul_cancel (mem_filter.mp hm).2))
  have he : ∑ n ∈ Icc 1 ⌊X⌋₊, mask (fun m => d ∣ m) plain n = (S.card:ℝ) := by
    have he : (S.card:ℝ) = ∑ _n ∈ S, (1:ℝ) := by simp
    rw [he]
    unfold S
    rw [sum_filter]
    exact sum_congr rfl fun n _ => by by_cases h : d ∣ n <;> simp [mask,plain,h]
  rw [densityAt,normSum,he,div_le_iff₀ hx,div_mul_eq_mul_div,one_mul]
  exact (Nat.cast_le.mpr h).trans (Nat.cast_div_le.trans
    (div_le_div_of_nonneg_right (Nat.floor_le hx.le) (by positivity)))

lemma plain_multiple (S : Finset ℕ) : Multiple S plain 1 1 := by
  refine ⟨plain_linear.nn,zero_le_one,le_rfl,fun d hd X hx => ?_⟩
  rw [price_one hd,one_mul]
  exact plain_density hd.1 hx

lemma cost_pow (j : ℕ) : ((j:ℝ)+1)^2 ≤ 4^j := by
  have he : (j:ℝ)+1 ≤ 2^j := by exact_mod_cast Nat.lt_two_pow_self (n:=j)
  exact (pow_le_pow_left₀ (by positivity) he 2).trans_eq (by
    rw [← pow_mul,mul_comm j,pow_mul];norm_num)

end OGP.Model
end
end

section
noncomputable section
open Finset Filter 
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}


lemma geometric_cap {x : ℝ} {i : ℕ} (hi : 0 < i) (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    Summable (fun j : ℕ => if i ≤ j then x^j else 0) ∧
    (∑' j : ℕ, if i ≤ j then x^j else 0) ≤ (2*x)^i := by
  let f := fun j : ℕ => if i ≤ j then x^j else 0
  have h := hasSum_geometric_of_lt_one hx (show x < 1 by linarith)
  have he : HasSum f (x^i * (1-x)⁻¹) := by
    have hz : ∑ j ∈ range i, f j = 0 := sum_eq_zero fun j hj => ite_eq_right
      (not_le_of_gt (mem_range.mp hj))
    rw [← add_zero (x^i * (1-x)⁻¹),← hz,← hasSum_nat_add_iff]
    refine (h.mul_left (x^i)).congr_fun fun j => ?_
    simp [f,pow_add,mul_comm]
  refine ⟨he.summable,he.tsum_eq.le.trans ?_⟩
  have hb : (1-x)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)];linarith
  rw [mul_pow,mul_comm (2^i)]
  exact mul_le_mul_of_nonneg_left (hb.trans (le_self_pow₀ (by norm_num) hi.ne')) (by positivity)

lemma zero_density (W : ℕ → ℝ) (hp : p.Prime) {r : ℕ}
    {i : ℕ} (hi : j < i) (X : ℝ) :
    normSum (mask (ascend p j (fun n => p^i*r ∣ n)) (OGP.cut p W)) X = 0 := by
  rw [normSum,sum_eq_zero,zero_div]
  intro m hm
  have hm' := (mem_Icc.mp hm).1
  rw [mask,ascend,OGP.cut]
  split
  next hd =>
    have hd' := (hp.pow_dvd_iff_le_factorization
      (Nat.mul_pos (pow_pos hp.pos j) hm').ne').mp ((dvd_mul_right _ _).trans hd)
    split
    · rfl
    next hn => rw [val_mul hp j hn] at hd';omega
  rfl

lemma inner_density (hw : Weight W) (hc : p.Coprime d)
    (i j : ℕ) (hx : 0 ≤ X) :
    normSum (mask (ascend p j (fun n => p^i*d ∣ n)) (OGP.cut p W)) X ≤ densityAt W d X := by
  refine normSum_mono ?_ hx
  intro m hm
  have h₁ := hw.pos m
  rw [mask,mask,ascend,OGP.cut]
  by_cases ht : p^i*d ∣ p^j*m
  · have h₂ : d ∣ m := (hc.symm.pow_right j).dvd_of_dvd_mul_left
      ((dvd_mul_left d (p^i)).trans ht)
    rw [ite_eq_left ht,ite_eq_left h₂];split <;> simp [h₁]
  rw [ite_eq_right ht]
  split <;> simp [h₁]

end OGP.Model
end
end

section
noncomputable section
open Finset Filter 
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}


def Good (W : ℕ → ℝ) (p : ℕ) := p.Prime ∧ 8 ≤ p ∧ ∀ j : ℕ, W (p^j) ≤ ((j:ℝ)+1)^2

lemma Good.local_bd (h : Good W p) (j : ℕ) :
    localW p W j ≤ (4/p : ℝ)^j := by
  rw [localW,div_pow]
  exact div_le_div_of_nonneg_right ((h.2.2 j).trans (cost_pow j)) (by positivity)

lemma Good.divisor (h : Good W p) (hw : Weight W) (hc : p.Coprime d)
    {i : ℕ} (hi : 0 < i) (hx : 0 < X) (hB : 0 ≤ B)
    (hb : ∀ Y : ℝ, 0 < Y → densityAt W d Y ≤ B) :
    densityAt W (p^i*d) X ≤ rateAt 8 p i * B := by
  have hp := h.1
  have hp' := hp.pos
  have hu : 4/(p:ℝ) ≤ 1/2 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    (by rw [one_mul];exact_mod_cast h.2.1)
  let g (j : ℕ) := if i ≤ j then (4/(p:ℝ))^j else 0
  obtain ⟨hs,ht⟩ := geometric_cap hi (by positivity) hu
  have hh : Layer p W W (OGP.cut p W) := by
    intro j m
    by_cases ht : p ∣ m
    · simp [OGP.cut,ht]
    simp [OGP.cut,ht,hw.mul _ _ ((hp.coprime_iff_not_dvd.mpr ht).pow_left j)]
  let V (j : ℕ) := mask (ascend p j (fun n => p^i*d ∣ n)) (OGP.cut p W)
  let f (j : ℕ) := localW p W j * normSum (V j) (X/↑(p^j:ℕ))
  have h₁ (j : ℕ) : 0 ≤ f j := mul_nonneg (hw.local_pos p j) (normSum_nn
    (((linear hw).remove p).mask_nn _) _ (by positivity))
  have h₂ (j : ℕ) : f j ≤ g j*B := by
    unfold f g V
    split
    next h' =>
      have hx' : 0 < X/↑(p^j:ℕ) := by positivity
      exact (mul_le_mul_of_nonneg_left ((inner_density hw hc i j hx'.le).trans (hb _ hx'))
        (hw.local_pos _ _)).trans (mul_le_mul_of_nonneg_right (h.local_bd j) hB)
    next h' => rw [zero_density W hp (lt_of_not_ge h'),mul_zero,zero_mul]
  rw [densityAt,hh.expand hp]
  have ht' : ∑' j, g j ≤ rateAt 8 p i := by
    rw [rateAt,show (8:ℝ)/p = 2*(4/p) by ring]
    exact ht
  refine ((Summable.of_nonneg_of_le h₁ h₂ (hs.mul_right B)).tsum_le_tsum h₂
    (hs.mul_right B)).trans ?_
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right ht' hB

end OGP.Model
end
end

section
noncomputable section
open Finset Filter 
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}


lemma remove_power (hd : smooth (insert p S) d) (hp : p.Prime) :
    ∃ m : ℕ, smooth S m ∧ p.Coprime m ∧ p^(d.factorization p)*m = d := by
  refine ⟨d/p^d.factorization p,⟨Nat.ordCompl_pos p hd.1.ne',?_⟩,
    Nat.coprime_ordCompl hp hd.1.ne',Nat.ordProj_mul_ordCompl_eq_self _ _⟩
  intro q hq
  obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp hq
  have hh := hd.2 (Nat.mem_primeFactors.mpr ⟨h₁,h₂.trans (Nat.ordCompl_dvd d p),hd.1.ne'⟩)
  rcases mem_insert.mp hh with rfl|hh
  · exact (Nat.not_dvd_ordCompl h₁ hd.1.ne' h₂).elim
  exact hh

lemma price_pow (hs : PrimeSet S) (hp : p.Prime) (h : p ∉ S)
    (hm : 0 < m) (hc : p.Coprime m) (j : ℕ) (C : ℝ) :
    price C (insert p S) (p^j*m) = rateAt C p j * price C S m := by
  rw [price,price,profile,profile,prod_insert h,val_mul hp j (hp.coprime_iff_not_dvd.mp hc)]
  congr 1
  refine prod_congr rfl fun q hq => ?_
  have hh : ¬ q ∣ p^j := avoid_pow hs hp h j q hq
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm.ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hh,zero_add]

lemma multiple_empty (h : Weight W) (hb : ∀ X : ℝ, 0 < X → normSum W X ≤ B)
    (hB : 0 ≤ B) : Multiple ∅ W B 8 := by
  refine ⟨h.pos,hB,by norm_num,fun d hd X hx => ?_⟩
  rw [price,profile,prod_empty,mul_one]
  exact ((linear h).mask_le _ hx.le).trans (hb _ hx)

lemma multiple_good (h : Weight W) (hb : ∀ X : ℝ, 0 < X → normSum W X ≤ B)
    (hB : 0 ≤ B) (hs : ∀ p ∈ S, Good W p) : Multiple S W B 8 := by
  induction S using Finset.induction_on with
  | empty => exact multiple_empty h hb hB
  | @insert p S hps ih =>
    have hh : ∀ q ∈ S, Good W q := fun q hq => hs q (mem_insert_of_mem hq)
    have hi := ih hh
    have hp := hs _ (mem_insert_self _ _)
    refine ⟨h.pos,hB,by norm_num,fun d hd X hx => ?_⟩
    obtain ⟨m,hm,hc,he⟩ := remove_power hd hp.1
    have hq : PrimeSet S := fun q hq => (hh q hq).1
    conv_lhs => rw [← he]
    conv_rhs => rw [← he]
    rw [price_pow hq hp.1 hps hm.1 hc]
    rcases (d.factorization p).eq_zero_or_pos with h₀|hj
    · rw [h₀,pow_zero,one_mul,rateAt,pow_zero,one_mul]
      exact hi.cost m hm X hx
    exact (hp.divisor h hc hj hx (mul_nonneg hB (price_pos (by norm_num) S m))
      (hi.cost m hm)).trans_eq (by ring)

end OGP.Model
end
end

section
noncomputable section
open Finset Filter 
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}


def tiltWeight (p : ℕ) (t : ℝ) (j : ℕ) := ((p:ℝ)^j)^t / (p:ℝ)^j

def expSum (A : ℕ → ℕ → ℝ) (p : ℕ) (t : ℝ) (j : ℕ) :=
  |A p j| * tiltWeight p t j

structure Tame (A : ℕ → ℕ → ℝ) : Prop where
  one : ∀ p : ℕ, p.Prime → A p 0 = 1
  summ : ∀ p : ℕ, p.Prime → ∃ t : ℝ, 0 < t ∧ Summable (expSum A p t)
  growth : ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j : ℕ, |A p j| ≤ K^j

lemma tiltWeight_nn (p : ℕ) (t : ℝ) (j : ℕ) : 0 ≤ tiltWeight p t j := by
  unfold tiltWeight;positivity

lemma expSum_nn (A : ℕ → ℕ → ℝ) (p : ℕ) (t : ℝ) (j : ℕ) : 0 ≤ expSum A p t j :=
  mul_nonneg (abs_nonneg _) (tiltWeight_nn _ _ _)

lemma tiltWeight_succ (p j : ℕ) (t : ℝ) :
    tiltWeight p t (j+1) = tiltWeight p t j * ((p:ℝ)^t/p) := by
  rw [tiltWeight,tiltWeight,pow_succ,Real.mul_rpow (by positivity) (by positivity),
    div_mul_div_comm]

lemma tiltWeight_pow (p j : ℕ) (t : ℝ) : tiltWeight p t j = ((p:ℝ)^t/p)^j := by
  induction j with
  | zero => simp [tiltWeight]
  | succ j ih => rw [tiltWeight_succ,ih,pow_succ]

lemma expSum_mono (hp : p.Prime) {x y : ℝ} (h : x ≤ y) (A : ℕ → ℕ → ℝ) (j : ℕ) :
    expSum A p x j ≤ expSum A p y j := by
  unfold expSum tiltWeight
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by exact_mod_cast hp.one_le)) h)
    (by positivity)) (abs_nonneg _)

lemma Tame.diff (h : Tame A) : Tame (difference A) := by
  refine ⟨fun p hp => h.one p hp,?_,?_⟩
  · intro p hp
    obtain ⟨u,hu,hs⟩ := h.summ p hp
    refine ⟨u,hu,?_⟩
    apply (summable_nat_add_iff 1).mp
    have h₁ := (summable_nat_add_iff 1).mpr hs
    have h₂ := hs.mul_right ((p:ℝ)^u/p)
    refine Summable.of_nonneg_of_le (fun j => expSum_nn _ _ _ _)
      (fun j => ?_) (h₁.add h₂)
    rw [expSum,expSum,expSum,difference,mul_assoc _ (tiltWeight p u j),
      ← tiltWeight_succ,← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_sub _ _) (tiltWeight_nn _ _ _)
  obtain ⟨K,hk,hg⟩ := h.growth
  have hk0 := zero_lt_one.trans_le hk
  refine ⟨2*K,by linarith,?_⟩
  filter_upwards [hg] with p hg hp j
  cases j with
  | zero => rw [difference,h.one _ hp,pow_zero,abs_one]
  | succ j =>
    rw [difference,mul_pow]
    refine (abs_sub _ _).trans ((add_le_add (hg hp _) (hg hp _)).trans ?_)
    have ht : K^j ≤ K^(j+1) := pow_le_pow_right₀ hk (Nat.le_succ _)
    refine (add_le_add le_rfl ht).trans ?_
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (Nat.succ_ne_zero _))
      (by positivity)

def atPowers (W : ℕ → ℝ) (p j : ℕ) := W (p^j)

lemma tame (f : Form N k χ a) : Tame (atPowers (wt k a)) := by
  refine ⟨fun p _ => by rw [atPowers,pow_zero,f.weights.one],?_,?_⟩
  · intro p hp
    obtain ⟨t,ht,h⟩ := f.exponential hp
    refine ⟨t,ht,h.congr (fun j => ?_)⟩
    rw [expSum,atPowers,abs_of_nonneg (wt_nonneg _),localW,tiltWeight]
    ring
  obtain ⟨P,hP⟩ := f.ramanujan
  refine ⟨4,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop P] with p hu hp j
  rw [atPowers,abs_of_nonneg (wt_nonneg _)]
  exact (hP p hu hp j).trans (cost_pow j)

end OGP.Model
end
end

section
noncomputable section
open Finset Filter 
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}


lemma geom_le_exp {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) (m : ℕ) :
    ∑ j ∈ range m, x^j ≤ Real.exp (2*x) := by
  have h := hasSum_geometric_of_lt_one hx (show x < 1 by linarith)
  refine ((h.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq h.tsum_eq).trans ?_
  refine le_trans ?_ (Real.add_one_le_exp (2*x))
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith only [hx,hu]

lemma geometric_local {K : ℝ} (hk : 1 ≤ K) (hp : p.Prime) (hu : 6*K ≤ p)
    (hv : (p:ℝ)^t ≤ 3) (h : ∀ j, |A p j| ≤ K^j) (m : ℕ) :
    (∑ j ∈ range m, expSum A p t j) ≤ Real.exp (6*K/p) := by
  have h₀ := zero_lt_one.trans_le hk
  have hp₀ := hp.pos
  have h₁ : 0 ≤ K*((p:ℝ)^t/p) := by positivity
  have h₂ : K*((p:ℝ)^t/p) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    nlinarith only [hu,h₀,hv]
  refine le_trans ?_ ((geom_le_exp h₁ h₂ m).trans (Real.exp_le_exp.mpr ?_))
  · refine sum_le_sum fun j _ => ?_
    rw [expSum,tiltWeight_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right (h j) (by positivity)
  rw [← mul_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity)]
  nlinarith only [h₀,hv]

lemma Tame.finite (h : Tame A) (S : Finset ℕ) :
    ∃ u C : ℝ, 0 < u ∧ 0 ≤ C ∧ ∀ p ∈ S, Nat.Prime p → ∀ t ≤ u, ∀ m : ℕ,
      (∑ j ∈ range m, expSum A p t j) ≤ Real.exp (C/p) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,0,one_pos,le_rfl,by simp⟩
  | @insert p S hp' ih =>
    obtain ⟨v,D,hv,hd,ht⟩ := ih
    by_cases hp : p.Prime
    · obtain ⟨u,hu,hs⟩ := h.summ p hp
      let B := ∑' j, expSum A p u j
      have hp₀ := hp.pos
      refine ⟨min v u,max D (B*p),lt_min hv hu,hd.trans (le_max_left _ _),?_⟩
      intro q hq hq' t ht' m
      rcases mem_insert.mp hq with rfl|hq
      · refine (sum_le_sum fun j _ => expSum_mono hp (ht'.trans (min_le_right _ _)) A j).trans
          ((hs.sum_le_tsum _ (fun j _ => expSum_nn _ _ _ _)).trans ?_)
        have he : B ≤ max D (B*(q:ℝ))/q := (le_div_iff₀ (by positivity)).mpr (le_max_right _ _)
        exact he.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
      exact (ht q hq hq' _ (ht'.trans (min_le_left _ _)) m).trans
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))
    exact ⟨v,D,hv,hd,fun q hq hq' => ht q
      ((mem_insert.mp hq).resolve_left (fun he => hp (he ▸ hq'))) hq'⟩

theorem Tame.uniform (h : Tame A) :
    ∃ u C : ℝ, 0 < u ∧ 0 < C ∧ ∀ p : ℕ, p.Prime → ∀ t ≤ u, (p:ℝ)^t ≤ 3 →
      ∀ m : ℕ, (∑ j ∈ range m, expSum A p t j) ≤ Real.exp (C/p) := by
  obtain ⟨K,hk,h'⟩ := h.growth
  obtain ⟨N,hN⟩ := eventually_atTop.mp h'
  obtain ⟨u,C,hu,hC,hc⟩ := h.finite (range (N+⌈6*K⌉₊))
  have hk₀ := zero_lt_one.trans_le hk
  refine ⟨u,max C (6*K),hu,lt_max_of_lt_right (by positivity),?_⟩
  intro p hp t ht hv m
  rcases lt_or_ge p (N+⌈6*K⌉₊) with hl|hl
  · exact (hc p (mem_range.mpr hl) hp t ht m).trans
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))
  have hq : 6*K ≤ p := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  exact (geometric_local hk hp hq hv (hN p (by omega) hp) m).trans
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))

end OGP.Model
end
end

section
noncomputable section
open Finset Filter 
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}


def priced (C : ℝ) (A : ℕ → ℕ → ℝ) (p j : ℕ) := A p j * C^j

def Rankin (S : Finset ℕ) (A : ℕ → ℕ → ℝ) (C t D : ℝ) :=
  ∀ T : Finset ℕ, (∀ n ∈ T, smooth S n) →
    ∑ n ∈ T, |profile S A n| * price C S n * (n:ℝ)^t ≤ D

lemma tame_model (f : Form N k χ a) : Tame (priced 1 (modelCoeff (wt k a))) := by
  have he : priced 1 (modelCoeff (wt k a)) = difference (atPowers (wt k a)) := by
    funext p j
    rw [priced,one_pow,mul_one]
    rfl
  rw [he]
  exact (tame f).diff

lemma tame_exclude : Tame (priced 8 excludeCoeff) := by
  refine ⟨fun p _ => by rw [priced,(exclude_values p).1,pow_zero,mul_one],?_,8,by norm_num,?_⟩
  · intro p hp
    refine ⟨1,one_pos,summable_of_ne_finset_zero (s:=range 2) ?_⟩
    intro j hj
    rw [expSum,priced,(exclude_values p).2.2 j (by rw [mem_range] at hj;omega),zero_mul,abs_zero,
      zero_mul]
  apply Eventually.of_forall
  intro p hp j
  rw [priced,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (8:ℝ)^j)]
  refine mul_le_of_le_one_left (by positivity) ?_
  obtain ⟨h₁,h₂,h₃⟩ := exclude_values p
  rcases j with _|(_|j)
  · rw [h₁,abs_one]
  · rw [h₂,abs_neg,abs_one]
  rw [h₃ _ (by omega),abs_zero]
  exact zero_le_one

lemma expSum_eq (hc : 0 ≤ C) (t : ℝ) (A : ℕ → ℕ → ℝ) (p j : ℕ) :
    expSum (priced C A) p t j = |A p j| * rateAt C p j * ((p:ℝ)^j)^t := by
  rw [expSum,priced,abs_mul,abs_of_nonneg (pow_nonneg hc j),tiltWeight,rateAt,div_pow]
  ring

lemma profile_charge (hc : 0 ≤ C) (t : ℝ) (A : ℕ → ℕ → ℝ) (hn : smooth S n) :
    |profile S A n| * price C S n * (n:ℝ)^t =
      profile S (fun p => expSum (priced C A) p t) n := by
  simp only [price,profile,expSum_eq hc,prod_mul_distrib,Finset.abs_prod]
  rw [← profile_rpow hn t]
  rfl

lemma Tame.rankin (h : Tame (priced C A)) (hc : 0 ≤ C) :
    ∃ u K : ℝ, 0 < u ∧ 0 < K ∧ ∀ t ≤ u, ∀ S : Finset ℕ, PrimeSet S →
      (∀ p ∈ S, (p:ℝ)^t ≤ 3) → Rankin S A C t (Real.exp (K*Gain.Pairs.mass S)) := by
  obtain ⟨u,K,hu,hK,h⟩ := h.uniform
  refine ⟨u,K,hu,hK,fun t ht S hs hv T hT => ?_⟩
  have he := euler_bound (A:=fun p => expSum (priced C A) p t) (W:=fun p => Real.exp (K/p))
    hs hT (fun p _ j => expSum_nn _ _ _ _) (fun p hp => h p (hs p hp) t ht (hv p hp))
  refine le_trans (le_of_eq (sum_congr rfl fun n hn => profile_charge hc t A (hT n hn)))
    (he.trans_eq ?_)
  rw [Gain.Pairs.mass,mul_sum,Real.exp_sum]
  simp [div_eq_mul_inv]

lemma Rankin.weaken (h : Rankin S A C t D) (h' : D ≤ R) : Rankin S A C t R :=
  fun T hT => (h T hT).trans h'

end OGP.Model
end
end

section
noncomputable section
open Finset Filter 
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}


def short (S : Finset ℕ) (Y : ℝ) := (Icc 1 ⌊Y⌋₊).filter (smooth S)

lemma short_mem (hy : 0 ≤ Y) : d ∈ short S Y ↔ smooth S d ∧ (d:ℝ) ≤ Y := by
  rw [short,mem_filter,mem_Icc,Nat.le_floor_iff hy]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1⟩⟩

lemma Rankin.zero (h : Rankin S A C t D) (hc : 0 ≤ C) (ht : 0 ≤ t) :
    Rankin S A C 0 D := by
  intro T hT
  refine le_trans (sum_le_sum fun n hn => ?_) (h T hT)
  rw [Real.rpow_zero,mul_one]
  exact le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) (price_pos hc _ _))
    (Real.one_le_rpow (by exact_mod_cast (hT n hn).1) ht)

lemma Rankin.le (h : Rankin S A C t D) (hc : 0 ≤ C) (ht : 0 ≤ t)
    (hT : ∀ n ∈ T, smooth S n) :
    ∑ n ∈ T, |profile S A n| * price C S n ≤ D := by
  simpa only [Real.rpow_zero,mul_one] using h.zero hc ht T hT

lemma Rankin.tail (h : Rankin S A C t D) (hc : 0 ≤ C) (ht : 0 ≤ t) (hy : 0 < Y)
    (hT : ∀ n ∈ T, smooth S n) (hb : ∀ n ∈ T, Y ≤ n) :
    ∑ n ∈ T, |profile S A n| * price C S n ≤ D/Y^t := by
  rw [le_div_iff₀ (by positivity),sum_mul]
  exact (sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hy.le (hb n hn) ht)
    (mul_nonneg (abs_nonneg _) (price_pos hc S n))).trans (h T hT)

lemma Rankin.l1 (h : Rankin S A C t D) (hc : 1 ≤ C) (ht : 0 ≤ t) (hy : 0 ≤ Y) :
    ∑ n ∈ short S Y, |profile S A n| ≤ D*Y := by
  have hh := h.le (zero_le_one.trans hc) ht (T:=short S Y)
    (fun _ hn => ((short_mem hy).mp hn).1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh hy)
  rw [sum_mul]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hs,hY⟩ := (short_mem hy).mp hn
  have hh : 0 < (n:ℝ) := Nat.cast_pos.mpr hs.1
  rw [mul_assoc]
  exact le_mul_of_one_le_right (abs_nonneg _) (le_trans
    (le_of_eq (one_div_mul_cancel hh.ne').symm)
    (mul_le_mul (price_le hs hc) hY hh.le (price_pos (zero_le_one.trans hc) _ _)))

end OGP.Model
end
end
