import Conjectures.TwinPrimes.F3bgcGeneralSliceSpectrumObstructions.AxesEnd
-- SPDX-License-Identifier: Apache-2.0

section
/-
SPDX-License-Identifier: Apache-2.0
Degree-weighted prime slots.  Their Dirichlet convolution is supported
on factorizations with a prescribed list of irreducibles.
-/

open Polynomial Finset EEJ FlatThree SliceShift GenRay
open scoped Classical
noncomputable section
namespace GenThree

variable {n k t h j m l : ℕ} {x y p d : R} {g : Modulus} {L : List ℕ}

abbrev primes (i : ℕ) := primeSet (M i)

theorem prime_mem : p ∈ primes j ↔ p.Monic ∧ p.natDegree = j ∧ Irreducible p := by
  rw [primes,primeSet,mem_filter,mMem,and_assoc]

theorem mon_step (hp : p ∈ primes j) : p ∈ M j := (mem_filter.mp hp).1

def slotsW : List ℕ → R → ℝ
  | [], _ => 1
  | i::L,x => ∑ p ∈ (primes i).filter (fun p => p ∣ x), (i:ℝ)*slotsW L (x/p)

theorem slots_nonneg (L : List ℕ) (x : R) : 0 ≤ slotsW L x := by
  induction L generalizing x with
  | nil => simp [slotsW]
  | cons i l ih =>
    rw [slotsW]
    exact sum_nonneg (fun _ _ => mul_nonneg (by positivity) (ih _))

theorem slots_le (hs : Small n k) (hx : x.Monic) (hd : x.natDegree ≤ 20*n)
    (hl : ∀ i ∈ L, i ≤ n) :
    slotsW L x ≤ 3^(L.length*(2*k)) := by
  induction L generalizing x with
  | nil => simp [slotsW]
  | cons i L ih =>
    have hi : (i:ℝ) ≤ 3^k := real_pow ((hl i (by simp)).trans
      ((Nat.le_succ _).trans hs.poly))
    have hc : ((primes i).filter fun p => p ∣ x).card ≤ 3^k := by
      refine (card_le_card ?_).trans (hs.div _ hx.ne_zero hd)
      intro p hp
      obtain ⟨hm,hp⟩ := mem_filter.mp hp
      exact (div_mem hx.ne_zero).mpr ⟨(prime_mem.mp hm).1,hp⟩
    rw [slotsW,List.length_cons]
    apply power_sum (j := k+L.length*(2*k)) hc _ (by rw [Nat.add_mul]; omega)
    intro p hp
    obtain ⟨hm,hp⟩ := mem_filter.mp hp
    obtain ⟨hq,_,hq'⟩ := mon_div hx (prime_mem.mp hm).1 hp
    rw [pow_add _ k]
    exact mul_le_mul hi (ih hq (by omega) (fun j hj => hl j (by simp [hj])))
      (slots_nonneg _ _) (by positivity)

theorem slots_strip (hd : d ≠ 0) (hl : ∀ i ∈ L, d.natDegree < i) (x : R) :
    slotsW L (d*x) = slotsW L x := by
  induction L generalizing x with
  | nil => rfl
  | cons i L ih =>
    have he : (primes i).filter (fun p => p ∣ d*x) = (primes i).filter (fun p => p ∣ x) := by
      refine filter_congr fun p hp => ?_
      obtain ⟨_,hh,hi⟩ := prime_mem.mp hp
      have hn : ¬p ∣ d := fun h => (hl i (by simp)).not_ge (hh ▸ natDegree_le_of_dvd h hd)
      exact ⟨fun h => (hi.prime.dvd_or_dvd h).resolve_left hn,fun h => dvd_mul_of_dvd_right h _⟩
    rw [slotsW,slotsW,he]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hh,hp⟩ := mem_filter.mp hp
    have hn := (prime_mem.mp hh).1.ne_zero
    have he' : d*x/p = d*(x/p) :=
      (EuclideanDomain.eq_div_of_mul_eq_left hn
        (by rw [mul_assoc,mul_comm (x/p),EuclideanDomain.mul_div_cancel' hn hp])).symm
    rw [he',ih (fun j hj => hl j (by simp [hj]))]

theorem slots_step (hx : x ∈ M h) (hs : slotsW (j::L) x ≠ 0) :
    ∃ p y : R, p ∈ primes j ∧ y ∈ M (h-j) ∧ x = p*y ∧ slotsW L y ≠ 0 := by
  rw [slotsW] at hs
  obtain ⟨p,hp,he⟩ := exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨hm,hp⟩ := mem_filter.mp hp
  exact ⟨p,x/p,hm,mDiv hx (mon_step hm) hp,
    (EuclideanDomain.mul_div_cancel' (prime_mem.mp hm).1.ne_zero hp).symm,
    right_ne_zero_of_mul he⟩

def Smooth (t : ℕ) (x : R) := ∀ p : R, Irreducible p → p ∣ x → p.natDegree < t

theorem smooth_small (hx : x ≠ 0) (hd : x.natDegree < t) : Smooth t x :=
  fun _ _ hp => (natDegree_le_of_dvd hp hx).trans_lt hd

theorem Smooth.mul (h₁ : Smooth t x) (h₂ : Smooth t y) : Smooth t (x*y) :=
  fun p hi hp => (hi.prime.dvd_or_dvd hp).elim (h₁ p hi) (h₂ p hi)

theorem Smooth.dvd (h : Smooth t y) (hd : x ∣ y) : Smooth t x :=
  fun _ hi hp => h _ hi (hp.trans hd)

theorem slots_smooth (hx : x ∈ M h) (hs : slotsW L x ≠ 0)
    (hl : ∀ i ∈ L, i < t) (hr : h < L.sum + t) : Smooth t x := by
  induction L generalizing x h with
  | nil =>
    rw [List.sum_nil,zero_add] at hr
    exact smooth_small (mMem.mp hx).1.ne_zero ((mMem.mp hx).2.trans_lt hr)
  | cons i L ih =>
    obtain ⟨p,y,hp,hy,rfl,he⟩ := slots_step hx hs
    obtain ⟨hm,hj,_⟩ := prime_mem.mp hp
    have hi := hl i (by simp)
    rw [List.sum_cons] at hr
    have ht := (mMem.mp hx).2
    rw [natDegree_mul hm.ne_zero (mMem.mp hy).1.ne_zero] at ht
    exact (smooth_small hm.ne_zero (hj.trans_lt hi)).mul (ih hy he
      (fun j hj => hl j (by simp [hj])) (by omega))

def primeRay (χ : GenRay.Char g l) (j : ℕ) : ℂ :=
  ∑ p ∈ primes j, (j:ℂ)*ray χ p

def prism (χ : GenRay.Char g l) (L : List ℕ) : ℂ :=
  (L.map (primeRay χ)).prod

def slotRay (χ : GenRay.Char g l) (L : List ℕ) (h : ℕ) : ℂ :=
  ∑ x ∈ M h, (slotsW L x : ℂ)*ray χ x

theorem slot_rec (χ : GenRay.Char g l) (L : List ℕ) (hj : j ≤ h) :
    slotRay χ (j::L) h = primeRay χ j * slotRay χ L (h-j) := by
  rw [slotRay,primeRay,sum_mul]
  simp only [slotsW,Complex.ofReal_sum,sum_mul,sum_filter,apply_ite Complex.ofReal,Complex.ofReal_zero,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hm,hd,_⟩ := prime_mem.mp hp
  rw [← sum_filter,full_mult hm (hd.trans_le hj),hd,
    sum_image (mul_right_injective₀ hm.ne_zero).injOn,slotRay,mul_sum]
  refine sum_congr rfl fun y hy => ?_
  have he : p*y/p = y :=
    (EuclideanDomain.eq_div_of_mul_eq_left hm.ne_zero (mul_comm y p)).symm
  rw [he,ray_mul χ hm (mMem.mp hy).1,Complex.ofReal_mul,Complex.ofReal_natCast]
  ring

theorem slot_trace (χ : GenRay.Char g l) (hl : L.sum ≤ h) :
    slotRay χ L h = prism χ L * rc χ (h-L.sum) := by
  induction L generalizing h with
  | nil => simp [prism,slotRay,slotsW,rc]
  | cons j L ih =>
    rw [List.sum_cons] at hl
    rw [slot_rec χ L (by omega),ih (by omega)]
    simp only [prism,List.map_cons,List.prod_cons,List.sum_cons,Nat.sub_sub,mul_assoc]

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Mixed-character estimates for products of weighted prime slots.
-/
open Polynomial Finset FlatThree SliceShift GenRay
open FqMonicThree FqMonicThree.TrueL FqMonicThree.TracePolynomial FqMonicThree.Jet
open scoped Classical
noncomputable section
namespace GenThree

variable {n k t h j m l : ℕ} {g : Modulus} {χ : GenRay.Char g l} {L : List ℕ}

theorem rc_zero (hc : χ ≠ 1) (hh : g.val.natDegree+l ≤ h) : rc χ h = 0 := by
  have he := rayCoeff_large_zero Base g.val l g.property χ hc h hh
  rw [rayCoeff,md_eq] at he
  exact he

theorem one_ray {x : R} (hm : x.Monic) :
    ray (1 : GenRay.Char g l) x = if IsCoprime x g.val then 1 else 0 := by
  split
  · rw [ray_monic _ hm ‹_›,MonoidHom.one_apply,Units.val_one]
  exact ray_bad _ ‹_›

def proper (j : ℕ) := (M j).filter fun p => ¬Irreducible p

theorem rv_split (χ : GenRay.Char g l) (j : ℕ) :
    rv χ j = primeRay χ j + ∑ x ∈ proper j, (polyMangoldt Base x:ℂ)*ray χ x := by
  rw [rv,← sum_filter_add_sum_filter_not (M j) Irreducible]
  exact congrArg (· + ∑ x ∈ proper j, (polyMangoldt Base x:ℂ)*ray χ x)
    (sum_congr rfl (fun p hp => by
      obtain ⟨hm,hd,hi⟩ := prime_mem.mp hp
      rw [polyMangoldt_eq_natDegree_of_irreducible hm hi, hd]))

theorem proper_bound (hj : 0 < j) :
    (∑ x ∈ proper j, (polyMangoldt Base x : ℝ)) ≤ (j:ℝ)*Real.sqrt (3^j) := by
  have hh := power_mass hj
  exact hh

theorem prime_error (χ : GenRay.Char g l) (hj : 0 < j) :
    ‖rv χ j - primeRay χ j‖ ≤ (j:ℝ)*Real.sqrt (3^j) := by
  rw [rv_split,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (proper_bound hj))
  intro x hx
  rw [norm_mul,Complex.norm_natCast]
  exact mul_le_of_le_one_right (by positivity) (norm_ray χ (mMem.mp (mem_filter.mp hx).1).1)

theorem prime_abs (χ : GenRay.Char g l) (hj : 0 < j) : ‖primeRay χ j‖ ≤ 3^j := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (j:ℝ) ?_).trans ?_)
  · intro p hp
    rw [norm_mul,Complex.norm_natCast]
    exact mul_le_of_le_one_right (by positivity) (norm_ray χ (prime_mem.mp hp).1)
  rw [nsmul_eq_mul]
  exact prime_upper hj

theorem prime_mass (hj : 0 < j) :
    ‖(3:ℂ)^j - ∑ _p ∈ primes j, (j:ℂ)‖ ≤ (j:ℝ)*Real.sqrt (3^j) := by
  have hh := monic_mangoldt_mass Base j hj
  rw [md_eq,Nat.card_eq_fintype_card,show Fintype.card Base = 3 from ZMod.card 3,
    ← sum_filter_add_sum_filter_not (M j) Irreducible] at hh
  have he : ∑ p ∈ primes j, polyMangoldt Base p = ∑ _p ∈ primes j, j := by
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hm,hd,hi⟩ := prime_mem.mp hp
    exact (polyMangoldt_eq_natDegree_of_irreducible hm hi).trans hd
  have eq : (3:ℂ)^j - ∑ _p ∈ primes j, (j:ℂ) =
      ∑ p ∈ proper j, (polyMangoldt Base p:ℂ) := by
    change ∑ p ∈ primes j, polyMangoldt Base p + ∑ p ∈ proper j, polyMangoldt Base p = _ at hh
    rw [he] at hh
    rw [sub_eq_iff_eq_add,add_comm]
    exact_mod_cast hh.symm
  rw [eq]
  refine (norm_sum_le _ _).trans ?_
  simp only [Complex.norm_natCast]
  exact proper_bound hj

theorem prime_principal (hs : Small n k) (hg : g.val.natDegree ≤ 20*n)
    (hj : 0 < j) (hn : j ≤ n) :
    ‖(3:ℂ)^j - primeRay (1 : GenRay.Char g l) j‖ ≤
      3^(3*k)*Real.sqrt (3^j) := by
  have he : (∑ _p ∈ primes j, (j:ℂ)) - primeRay (1 : GenRay.Char g l) j =
      ∑ _p ∈ (primes j).filter (fun p => p ∣ g.val), (j:ℂ) := by
    rw [primeRay,← sum_sub_distrib,sum_filter]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hm,_,hi⟩ := prime_mem.mp hp
    rw [one_ray hm,hi.coprime_iff_not_dvd]
    split_ifs <;> simp_all only [mul_zero,mul_one,sub_self,sub_zero]
  have hc : ((primes j).filter fun p => p ∣ g.val).card ≤ 3^k := by
    refine (card_le_card ?_).trans (hs.div _ g.property.ne_zero hg)
    intro p hp
    obtain ⟨hm,hp⟩ := mem_filter.mp hp
    exact (div_mem g.property.ne_zero).mpr ⟨(prime_mem.mp hm).1,hp⟩
  have h₁ : (j:ℝ) ≤ 3^k := real_pow (hn.trans ((Nat.le_succ _).trans hs.poly))
  have h₂ : (1:ℝ) ≤ Real.sqrt (3^j) := Real.one_le_sqrt.mpr (by exact one_le_pow₀ (by norm_num))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ _p ∈ primes j, (j:ℂ)) _).trans ?_
  rw [he,sum_const (s := (primes j).filter fun p => p ∣ g.val),nsmul_eq_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  have ht : (3:ℝ)^k+3^k*3^k ≤ 3^(3*k) := by
    rw [← pow_add]
    exact add_pow (by have := hs.big; omega) (by have := hs.big; omega)
  refine (add_le_add (prime_mass hj)
    (mul_le_mul (real_pow hc) h₁ (by positivity) (by positivity))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg _))
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg _))
    (le_mul_of_one_le_right (by positivity) h₂)

theorem prime_nontriv (hs : Small n k) (hg : g.val.natDegree+l ≤ 20*n)
    (hc : χ ≠ 1) (hj : 0 < j) (hn : j ≤ n) :
    ‖primeRay χ j‖ ≤ 3^(3*k)*Real.sqrt (3^j) := by
  have he : ((g.val.natDegree:ℝ)+l+j) ≤ 3^(3*k) := by
    have ht : g.val.natDegree+l+j ≤ 21*3^k := by have := hs.poly; omega
    have hu : (21:ℕ)*3^k ≤ 3^(3*k) := by
      refine (Nat.mul_le_mul_right _ (show 21 ≤ 3^3 by decide)).trans ?_
      rw [← pow_add]; exact nPow (by have := hs.big; omega)
    exact_mod_cast ht.trans hu
  have h := norm_sub_le (rv χ j) (rv χ j - primeRay χ j)
  rw [sub_sub_cancel] at h
  refine h.trans ((add_le_add (rv_nontriv hc hj) (prime_error χ hj)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)

theorem prism_cons (χ : GenRay.Char g l) (j : ℕ) (L : List ℕ) :
    prism χ (j::L) = primeRay χ j * prism χ L := rfl

theorem prism_nontriv (hs : Small n k) (hg : g.val.natDegree+l ≤ 20*n)
    (hc : χ ≠ 1) (hl : ∀ i ∈ L, 0 < i ∧ i ≤ n) :
    ‖prism χ L‖ ≤ 3^(L.length*(3*k))*Real.sqrt (3^L.sum) := by
  induction L with
  | nil => simp [prism]
  | cons j L ih =>
    obtain ⟨hj,hn⟩ := hl j (by simp)
    rw [prism_cons,norm_mul]
    refine (mul_le_mul (prime_nontriv hs hg hc hj hn) (ih (fun i hi => hl i (by simp [hi])))
      (norm_nonneg _) (by positivity)).trans ?_
    rw [List.length_cons,List.sum_cons,Nat.add_mul,one_mul,pow_add,pow_add,Real.sqrt_mul (by positivity)]
    exact le_of_eq (by ring)

theorem prism_principal (hs : Small n k) (hg : g.val.natDegree ≤ 20*n)
    (ht : 0 < t) (hk : 10*k ≤ t) (hl : ∀ i ∈ L, 3*t ≤ i ∧ i ≤ n) :
    (3:ℝ)^t * ‖(3:ℂ)^L.sum - prism (1 : GenRay.Char g l) L‖ ≤
      L.length * (3:ℝ)^L.sum := by
  induction L with
  | nil => simp [prism]
  | cons j L ih =>
    obtain ⟨hj,hn⟩ := hl j (by simp)
    have hj' : 0 < j := by omega
    have he : (3:ℝ)^t * ‖(3:ℂ)^j - primeRay (1 : GenRay.Char g l) j‖ ≤ 3^j := by
      refine (mul_le_mul_of_nonneg_left (prime_principal hs hg hj' hn) (by positivity)).trans ?_
      rw [← mul_assoc,← pow_add]
      conv_rhs => rw [← Real.mul_self_sqrt (by positivity : 0 ≤ (3:ℝ)^j)]
      exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (by
        rw [← pow_mul]; exact rPow (by omega))) (Real.sqrt_nonneg _)
    have hh := ih (fun i hi => hl i (by simp [hi]))
    let χ : GenRay.Char g l := 1
    rw [List.sum_cons,pow_add,prism_cons]
    rw [show (3:ℂ)^j*3^L.sum - primeRay χ j*prism χ L =
      (3^j-primeRay χ j)*3^L.sum + primeRay χ j*(3^L.sum-prism χ L) by ring]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : (0:ℝ) ≤ 3^t)).trans ?_
    rw [norm_mul,norm_mul,norm_pow,show ‖(3:ℂ)‖ = 3 by norm_num,mul_add,← mul_assoc,
      mul_left_comm ((3:ℝ)^t) ‖primeRay χ j‖]
    refine (add_le_add (mul_le_mul_of_nonneg_right he (by positivity))
      (mul_le_mul (prime_abs χ hj') hh (by positivity) (by positivity))).trans ?_
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,pow_add]
    exact le_of_eq (by ring)

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Principal mixed character.  Inclusion-exclusion compares two residual
degrees without evaluating any local densities.
-/

open Polynomial Finset FlatThree SliceShift GenRay
open FqMonicThree.Jet
open scoped Classical
noncomputable section
namespace GenThree

variable {n k t h j m l i : ℕ} {g : Modulus} {d : R} {L : List ℕ}

theorem char_count (g : Modulus) (l : ℕ) : ((chars g l).card : ℝ) = volume g l := by
  have he := dual_sum (g := g) (l := l) 1 1
  simp only [map_one,Units.val_one,sum_const,nsmul_eq_mul,mul_one,↓reduceIte] at he
  exact_mod_cast he

theorem volume_lower (hs : Small n k) (hg : g.val.natDegree ≤ n) (l : ℕ) :
    (3:ℝ)^(g.val.natDegree-100000*k) ≤ volume g l := by
  by_cases h : g.val.natDegree < 100000*k
  · rw [Nat.sub_eq_zero_of_le h.le,pow_zero]
    exact volume_ge_one g l
  let _ := finiteGroup g l
  let f (x : R) : GroupAt g l := if hc : IsCoprime x g.val then
    (residueUnit Base x g.val hc,1) else 1
  have he : Set.InjOn f (aux g.val.natDegree g.val : Set R) := by
    intro x hx y hy hf
    obtain ⟨hx,_,hc⟩ := aux_mem g.property.ne_zero hx
    obtain ⟨hy,_,hc'⟩ := aux_mem g.property.ne_zero hy
    rw [show f x = _ from dite_eq_left hc,show f y = _ from dite_eq_left hc'] at hf
    have hh := congrArg (fun u : GroupAt g l => (u.1 : AdjoinRoot g.val)) hf
    simp only [residueUnit_val] at hh
    exact sub_eq_zero.mp (sub_smol (by simpa using AdjoinRoot.mk_eq_mk.mp hh :
      g.val ∣ x-y-0) (mSub hx hy) (vZero _))
  refine (rPow (show g.val.natDegree-100000*k ≤ g.val.natDegree-2*k by omega)).trans ?_
  refine (aux_lower hs (le_of_not_gt h) hg g.property.ne_zero (by omega)).trans ?_
  unfold volume
  exact Nat.cast_le.mpr ((card_image_of_injOn he).symm.le.trans (card_le_univ _))

def hits (d : R) (h : ℕ) := ((M h).filter fun x => d ∣ x).card

theorem hits_eq (hd : d.Monic) (h : ℕ) :
    hits d h = if d.natDegree ≤ h then 3^(h-d.natDegree) else 0 := by
  split
  · exact full_count hd ‹_›
  rename_i hn
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hm,hx⟩ := mem_filter.mp hx
  exact hn ((natDegree_le_of_dvd hx (mMem.mp hm).1.ne_zero).trans_eq (mMem.mp hm).2)

theorem hits_diff (hd : d.Monic) (h t : ℕ) :
    ‖(3:ℂ)^t * (hits d h : ℂ) - (hits d (t+h) : ℂ)‖ ≤ (3:ℝ)^t := by
  rw [hits_eq hd,hits_eq hd]
  by_cases ht : d.natDegree ≤ h
  · rw [ite_eq_left ht,ite_eq_left (by omega)]
    push_cast
    rw [← pow_add,show t+(h-d.natDegree) = t+h-d.natDegree by omega,sub_self,norm_zero]
    positivity
  rw [ite_eq_right ht,Nat.cast_zero,mul_zero,zero_sub,norm_neg,Complex.norm_natCast]
  split
  · rw [Nat.cast_pow,Nat.cast_ofNat]
    exact rPow (by omega)
  simp

theorem cop_indicator (g : Modulus) (l : ℕ) {x : R} (hx : x.Monic) :
    ray (1 : GenRay.Char g l) x =
      ∑ d ∈ divs g.val, if d ∣ x then (mu d : ℂ) else 0 := by
  have hd : (divs g.val).filter (fun d => d ∣ x) = divs (overlap g.val x) := by
    ext d
    rw [mem_filter,div_mem g.property.ne_zero,div_mem (overlap_monic g.property x).ne_zero,
      overlap,common]
    exact ⟨fun h => ⟨h.1.1,dvd_gcd h.1.2 h.2⟩, fun h =>
      ⟨⟨h.1,h.2.trans (gcd_dvd_left _ _)⟩,h.2.trans (gcd_dvd_right _ _)⟩⟩
  have hc : overlap g.val x = 1 ↔ IsCoprime x g.val := by
    rw [← (overlap_monic g.property x).isUnit_iff,overlap,common,gcd_isUnit_iff,isCoprime_comm]
  rw [one_ray hx,← sum_filter,hd,← Complex.ofReal_sum,mu_divs (overlap_monic g.property x)]
  simp only [hc,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero]

theorem rc_principal (g : Modulus) (l h : ℕ) :
    rc (1 : GenRay.Char g l) h =
      ∑ d ∈ divs g.val, (mu d : ℂ)*(hits d h : ℂ) := by
  rw [rc,sum_congr rfl (fun x hx => cop_indicator g l (mMem.mp hx).1),sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,hits]

theorem rc_diff (hs : Small n k) (hg : g.val.natDegree ≤ 20*n) (l h t : ℕ) :
    ‖(3:ℂ)^t * rc (1 : GenRay.Char g l) h - rc (1 : GenRay.Char g l) (t+h)‖ ≤
      3^(k+t) := by
  rw [rc_principal,rc_principal,mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (power_sum (hs.div _ g.property.ne_zero hg) ?_ le_rfl)
  intro d hd
  rw [mul_left_comm,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (mu_le d)).trans
    (hits_diff ((div_mem g.property.ne_zero).mp hd).1 _ _)

def defect (χ : GenRay.Char g l) (L : List ℕ) (h : ℕ) :=
  slotRay χ L h - rc χ h

theorem principal_estimate (hs : Small n k) (hg : g.val.natDegree ≤ 20*n)
    (ht : 0 < t) (hk : 10*k ≤ t) (hl : ∀ j ∈ L, 3*t ≤ j ∧ j ≤ n)
    (hc : L.length ≤ 3^k) (hi : i+k+1 ≤ t) (hr : i+k+1+L.sum ≤ h) :
    3^i * ‖defect (1 : GenRay.Char g l) L h‖ ≤ (3:ℝ)^h := by
  let χ : GenRay.Char g l := 1
  have h₁ : 3^i * ‖prism χ L * rc χ (h-L.sum) - (3:ℂ)^L.sum * rc χ (h-L.sum)‖ ≤
      (3:ℝ)^(h-1) := by
    rw [← sub_mul,norm_mul,norm_sub_rev,← mul_assoc]
    have hp : 3^1 * ((3:ℝ)^i * ‖(3:ℂ)^L.sum - prism χ L‖) ≤ 3^L.sum := by
      apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 3^k by positivity)).mp
      rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add]
      refine (mul_le_mul_of_nonneg_right (rPow (by omega : k+1+i ≤ t)) (norm_nonneg _)).trans ?_
      exact (prism_principal hs hg ht hk hl).trans
        (mul_le_mul_of_nonneg_right (real_pow hc) (by positivity))
    apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 3^1 by positivity)).mp
    rw [← mul_assoc]
    refine (mul_le_mul hp (rc_triv χ _) (norm_nonneg _) (by positivity)).trans ?_
    rw [← pow_add,← pow_add]
    exact rPow (by omega)
  have h₂ := rc_diff hs hg l (h-L.sum) L.sum
  rw [Nat.add_sub_of_le (by omega)] at h₂
  rw [defect,slot_trace _ (by omega)]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _
    ((3:ℂ)^L.sum * rc χ (h-L.sum)) _) (by positivity : (0:ℝ) ≤ 3^i)).trans ?_
  rw [mul_add]
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by positivity))).trans ?_
  rw [← pow_add]
  exact add_pow (by omega) (by omega)

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Prime-slot discrepancies on unit classes with top coefficients fixed.
-/

open Polynomial Finset FlatThree SliceShift GenRay
open FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section
namespace GenThree

variable {n k t h j m l i H s : ℕ} {g : Modulus} {x y : R} {L : List ℕ}

def sameClass (d : R) (w : ℕ) (y x : R) := d ∣ x-y ∧ x-y ∈ V w

def classError (L : List ℕ) (d : R) (w h : ℕ) (y : R) :=
  ∑ x ∈ (M h).filter (sameClass d w y), (slotsW L x - 1)

theorem orthogonal (g : Modulus) (l : ℕ) (hy : y ∈ M h) (hc : IsCoprime y g.val)
    (hx : x ∈ M h) :
    ∑ χ ∈ chars g l, conj (ray χ y)*ray χ x =
      if sameClass g.val (h-l) y x then (volume g l : ℂ) else 0 := by
  by_cases hd : IsCoprime x g.val
  · simp_rw [ray_monic _ (mMem.mp hy).1 hc,ray_monic _ (mMem.mp hx).1 hd]
    rw [dual_sum]
    simp only [sameClass,mixed_eq g l hy hx hc hd,vMem]
  · have he : ¬sameClass g.val (h-l) y x := fun he => hd (cop_shift hc he.1)
    simp [ray_bad _ hd,he]

theorem spectral_identity (g : Modulus) (l : ℕ) (L : List ℕ)
    (hy : y ∈ M h) (hc : IsCoprime y g.val) :
    (volume g l : ℂ) * (classError L g.val (h-l) h y : ℂ) =
      ∑ χ ∈ chars g l, conj (ray χ y) * defect χ L h := by
  rw [classError,Complex.ofReal_sum,mul_sum,sum_filter]
  simp only [defect,slotRay,rc,← sum_sub_distrib,mul_sum]
  rw [sum_comm (s := chars g l)]
  refine sum_congr rfl fun x hx => ?_
  have he (χ : GenRay.Char g l) : conj (ray χ y)*((slotsW L x:ℂ)*ray χ x-ray χ x) =
      (conj (ray χ y)*ray χ x)*((slotsW L x:ℂ)-1) := by ring
  rw [sum_congr rfl (fun χ _ => he χ),← sum_mul,orthogonal g l hy hc hx]
  simp only [ite_mul,zero_mul,Complex.ofReal_sub,Complex.ofReal_one]

theorem regular_defect (hs : Small n k) (hg : g.val.natDegree + l ≤ h) (hn : h ≤ 20*n)
    (hl : ∀ j ∈ L, 3*t ≤ j ∧ j ≤ n) (ht : 0 < t) (hL : L.sum ≤ h)
    (hu : 2*(s+1+L.length*(3*k)+(h-L.sum))+L.sum ≤ 2*H)
    {χ : GenRay.Char g l} (hc : χ ≠ 1) :
    3^s * ‖defect χ L h‖ ≤ (3:ℝ)^(H-1) := by
  rw [defect,rc_zero hc hg,sub_zero,slot_trace _ hL,norm_mul]
  have hp := prism_nontriv hs (hg.trans hn) hc (L := L)
    (fun j hj => ⟨by have := (hl j hj).1; omega,(hl j hj).2⟩)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hp (rc_triv χ _) (norm_nonneg _)
    (by positivity)) (by positivity : (0:ℝ) ≤ 3^s)).trans ?_
  rw [mul_right_comm ((3:ℝ)^(L.length*(3*k))),← mul_assoc,← pow_add,← pow_add]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),← pow_mul,← pow_mul,← pow_add]
  exact rPow (by omega)

theorem main_defect (hs : Small n k) (hg : g.val.natDegree ≤ n)
    (hl : ∀ j ∈ L, 3*t ≤ j ∧ j ≤ n) (ht : 0 < t) (hk : 10*k ≤ t)
    (hc : L.length ≤ 3^k) (hi : i+k+1 ≤ t) (hr : i+k+1+L.sum ≤ h)
    (hu : s+h+100000*k+1 ≤ i+g.val.natDegree+H) :
    3^s * ‖defect (1 : GenRay.Char g l) L h‖ ≤ volume g l * 3^(H-1) := by
  have h₀ := principal_estimate (l := l) hs (hg.trans (by omega : n ≤ 20*n)) ht hk hl hc hi hr
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 3^i)).mp
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left h₀ (by positivity : (0:ℝ) ≤ 3^s)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (volume_lower hs hg l)
    (by positivity : (0:ℝ) ≤ 3^(H-1))) (by positivity))
  rw [← pow_add,← pow_add,← pow_add]
  exact rPow (by omega)

theorem character_error {C : ℝ} (g : Modulus) (l : ℕ) (L : List ℕ) (s : ℕ)
    (hy : y ∈ M h) (hc : IsCoprime y g.val) (hC : 0 ≤ C)
    (h₀ : 3^s * ‖defect (1 : GenRay.Char g l) L h‖ ≤ volume g l * C)
    (hr : ∀ χ : GenRay.Char g l, χ ≠ 1 → 3^s * ‖defect χ L h‖ ≤ C) :
    3^s * |classError L g.val (h-l) h y| ≤ C+C := by
  let E := fun χ : GenRay.Char g l => conj (ray χ y) * defect χ L h
  have he (χ : GenRay.Char g l) : ‖E χ‖ ≤ ‖defect χ L h‖ := by
    rw [show E χ = conj (ray χ y) * defect χ L h from rfl,norm_mul,RCLike.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_ray χ (mMem.mp hy).1)
  have h₁ : (3:ℝ)^s * ‖E 1‖ ≤ volume g l * C :=
    (mul_le_mul_of_nonneg_left (he 1) (by positivity)).trans h₀
  have h₂ : (∑ χ ∈ (chars g l).erase 1, (3:ℝ)^s * ‖E χ‖) ≤ volume g l * C := by
    refine (sum_le_card_nsmul _ _ C (fun χ hχ =>
      (mul_le_mul_of_nonneg_left (he χ) (by positivity)).trans (hr _ (mem_erase.mp hχ).1))).trans ?_
    rw [nsmul_eq_mul,← char_count]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset _ _))) hC
  apply (mul_le_mul_iff_right₀ (volume_pos g l)).mp
  have hv : ‖∑ χ ∈ chars g l, E χ‖ =
      volume g l * |classError L g.val (h-l) h y| := by
    unfold E
    rw [← spectral_identity g l L hy hc,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (volume_pos g l)]
  rw [mul_left_comm,← hv,mul_add]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : (0:ℝ) ≤ 3^s)).trans ?_
  rw [mul_sum,← add_sum_erase _ _ (mem_chars (g := g) (l := l) 1)]
  exact add_le_add h₁ h₂

structure MixedBudget (n k s t i H : ℕ) (L : List ℕ) (h D : ℕ) : Prop where
  small : Small n k
  mod_le : D ≤ n
  len_le : h ≤ 20*n
  top : D+H ≤ h
  pos : 0 < H
  slot : ∀ j ∈ L, 3*t ≤ j ∧ j ≤ n
  short : 10*k ≤ t
  count : L.length ≤ 3^k
  headroom : i+k+1 ≤ t
  rest : i+k+1+L.sum ≤ h
  principal : s+h+100000*k+1 ≤ i+D+H
  regular : 2*(s+1+L.length*(3*k)+(h-L.sum))+L.sum ≤ 2*H

theorem unit_error (g : Modulus) (hb : MixedBudget n k s t i H L h g.val.natDegree)
    (hy : y ∈ M h) (hc : IsCoprime y g.val) :
    3^s * |classError L g.val (g.val.natDegree+H) h y| ≤ (3:ℝ)^H := by
  let l := h-(g.val.natDegree+H)
  have ht := hb.top
  have hh : h-l = g.val.natDegree+H := by unfold l; omega
  have hd : g.val.natDegree+l ≤ h := by unfold l; omega
  have hp : 0 < t := by have := hb.short; have := hb.small.big; omega
  rw [← hh]
  exact (character_error g l L s hy hc (by positivity : (0:ℝ) ≤ 3^(H-1))
    (main_defect hb.small hb.mod_le hb.slot hp hb.short hb.count hb.headroom hb.rest hb.principal)
    (fun _ hχ => regular_defect hb.small hd hb.len_le hb.slot hp
      (by have := hb.rest; omega) hb.regular hχ)).trans
      (double_rPow (by have := hb.pos; omega))

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Transport to an arbitrary affine progression with small common factor.
-/

open Polynomial Finset FlatThree SliceShift EEJ GenRay
open scoped Classical
noncomputable section
namespace GenThree

variable {n k t h j m l i H s B : ℕ} {x y d p u : R} {L : List ℕ}

theorem nm_dvd (hx : x ≠ 0) : nm x ∣ x :=
  ⟨C x.leadingCoeff,(eq_C_nm hx).trans (mul_comm _ _)⟩

theorem dvd_nm (x : R) : x ∣ nm x := dvd_mul_left _ _

theorem class_image (hd : d.Monic) (hy : y ∈ M h) (hh : d.natDegree+H ≤ h) :
    (M h).filter (sameClass d (d.natDegree+H) y) = (V H).image (fun z => y+d*z) := by
  ext x
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨_,⟨z,hz⟩,hv⟩
    refine ⟨z,?_,by rw [← hz]; abel⟩
    rw [hz] at hv
    rcases eq_or_ne z 0 with rfl|hn
    · exact vZero _
    have ht := vLt hv (mul_ne_zero hd.ne_zero hn)
    rw [natDegree_mul hd.ne_zero hn] at ht
    exact vIff.mpr (.inr (by omega))
  · rintro ⟨z,hz,rfl⟩
    have hv := vMul (x := d) le_rfl hz (le_refl (d.natDegree+H))
    refine ⟨mAdd hy (vMono hv hh),?_⟩
    rw [sameClass,add_sub_cancel_left]
    exact ⟨dvd_mul_right _ _,hv⟩

theorem class_sum (L : List ℕ) (hd : d.Monic) (hy : y ∈ M h) (hh : d.natDegree+H ≤ h) :
    classError L d (d.natDegree+H) h y = ∑ z ∈ V H, (slotsW L (y+d*z)-1) := by
  rw [classError,class_image hd hy hh,sum_image]
  exact fun _ _ _ _ he => mul_left_cancel₀ hd.ne_zero (add_left_cancel he)

theorem strip_class (hd : d.Monic) (hy : y.Monic)
    (hl : ∀ j ∈ L, (overlap d y).natDegree < j)
    (hh : d.natDegree+H ≤ y.natDegree) :
    ∃ (g : Modulus) (z : R), g.val.natDegree = d.natDegree-(overlap d y).natDegree ∧
      z ∈ M (y.natDegree-(overlap d y).natDegree) ∧ IsCoprime z g.val ∧
      (∑ u ∈ V H, (slotsW L (y+d*u)-1)) =
        classError L g.val (g.val.natDegree+H) (y.natDegree-(overlap d y).natDegree) z := by
  let a := overlap d y
  have ha : a.Monic := overlap_monic hd y
  have hd' : a ∣ d := gcd_dvd_left _ _
  have hy' : a ∣ y := gcd_dvd_right _ _
  obtain ⟨hm,hx,he⟩ := mon_div hd ha hd'
  obtain ⟨hn,hz,hf⟩ := mon_div hy ha hy'
  have hg : y/a ∈ M (y.natDegree-a.natDegree) := mMem.mpr ⟨hn,by omega⟩
  refine ⟨⟨d/a,hm⟩,y/a,show (d/a).natDegree = d.natDegree-a.natDegree by omega,hg,
    (isCoprime_div_gcd_div_gcd_of_gcd_ne_zero ha.ne_zero).symm,?_⟩
  change _ = classError L (d/a) ((d/a).natDegree+H) (y.natDegree-a.natDegree) (y/a)
  rw [class_sum L hm hg (by omega)]
  refine sum_congr rfl fun u _ => ?_
  rw [← slots_strip ha.ne_zero hl (y/a+d/a*u), mul_add, ← mul_assoc a,hx,hz]

def omegaW (L : List ℕ) (y : R) := slotsW L (nm y)

theorem sum_scale {D : Type} [AddCommMonoid D] (H : ℕ) (hn : u ≠ 0)
    (hd : u.natDegree = 0) (f : R → D) :
    ∑ z ∈ V H, f (u*z) = ∑ z ∈ V H, f z := by
  have hi : Function.Injective (fun z => u*z) := mul_right_injective₀ hn
  have he : (V H).image (fun z => u*z) = V H := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) (card_image_of_injective _ hi).symm.le
    exact fun _ hz => vMul hd.le hz (by omega)
  exact (sum_image (s := V H) (f := f) hi.injOn).symm.trans (by rw [he])

theorem norm_class (hd : d ≠ 0) (hy : y ≠ 0) (hh : d.natDegree+H ≤ y.natDegree) (L : List ℕ) :
    (∑ z ∈ V H, (omegaW L (y+d*z)-1)) = ∑ z ∈ V H, (slotsW L (nm y+nm d*z)-1) := by
  let c := y.leadingCoeff⁻¹*d.leadingCoeff
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero (leadingCoeff_ne_zero.mpr hy))
    (leadingCoeff_ne_zero.mpr hd)
  rw [← sum_scale H (C_ne_zero.mpr hc) (natDegree_C c) (fun z => slotsW L (nm y+nm d*z)-1)]
  refine sum_congr rfl fun z hz => ?_
  have ht := (same_move hy (vMul le_rfl hz hh)).2.2
  have he : nm (y+d*z) = nm y+nm d*(C c*z) := by
    rw [nm,ht,show nm y = C y.leadingCoeff⁻¹*y from rfl,mul_add]
    congr 1
    rw [show C c = C y.leadingCoeff⁻¹*C d.leadingCoeff from map_mul _ _ _]
    conv_lhs => rhs; lhs; rw [eq_C_nm hd]
    ring
  rw [omegaW,he]

theorem average_error (hd : d ≠ 0) (hy : y ≠ 0) (hh : d.natDegree+H ≤ y.natDegree)
    (hc : ∀ a : R, a ∣ d → a ∣ y → a.natDegree ≤ B)
    (hl : ∀ j ∈ L, B < j)
    (hb : ∀ e ≤ B, e ≤ d.natDegree → MixedBudget n k s t i H L
      (y.natDegree-e) (d.natDegree-e)) :
    3^s * |∑ z ∈ V H, (omegaW L (y+d*z)-1)| ≤ (3:ℝ)^H := by
  let a := overlap (nm d) (nm y)
  have h₁ : a ∣ d := (gcd_dvd_left (nm d) (nm y)).trans (nm_dvd hd)
  have h₂ : a ∣ y := (gcd_dvd_right (nm d) (nm y)).trans (nm_dvd hy)
  have h₃ := hc a h₁ h₂
  have hh' : (nm d).natDegree+H ≤ (nm y).natDegree := by
    rwa [nm_natDegree hd,nm_natDegree hy]
  obtain ⟨g,z,hg,hz,hcop,he⟩ := strip_class (nm_monic hd) (nm_monic hy)
    (fun j hj => h₃.trans_lt (hl j hj)) hh'
  rw [norm_class hd hy hh,he]
  refine unit_error (n := n) (k := k) (t := t) (i := i) g ?_ hz hcop
  rw [hg,nm_natDegree hd,nm_natDegree hy]
  exact hb _ h₃ (natDegree_le_of_dvd h₁ hd)

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Choice of the large prime and the shorter slots, uniform throughout
each high degree window.
-/

open Polynomial Finset FlatThree SliceShift EEJ GenRay
open scoped Classical
noncomputable section
namespace GenThree

structure Scales (n k b s : ℕ) : Prop where
  small : Small n k
  large : 1000000000*s ≤ n
  bounded : n ≤ b*s
  tiny : 100000000*(b*(b*(2^b*k))) ≤ s

structure Zone (n k b s m D r : ℕ) : Prop extends Scales n k b s where
  upper : 3*m ≤ n
  level : 3*D+100000000*s ≤ 2*m
  radius : r = D/2+100*s

variable {n k b s m D r h e u : ℕ} {x y d : R}

theorem Scales.pos (a : Scales n k b s) : 0 < s := by
  have := a.small.pos
  have := a.bounded
  exact Nat.pos_of_mul_pos_left (by omega : 0 < b*s)

theorem Scales.bpos (a : Scales n k b s) : 0 < b := by
  have := a.small.pos
  have := a.bounded
  exact Nat.pos_of_mul_pos_right (by omega : 0 < b*s)

theorem Scales.bk (a : Scales n k b s) : 100000000*(b*k) ≤ s := by
  have hp := a.bpos
  have hg : 1 ≤ b*2^b := show 0 < b*2^b by positivity
  have he := Nat.mul_le_mul_right k hg
  rw [one_mul,mul_assoc] at he
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left b he)).trans a.tiny

theorem Scales.sk (a : Scales n k b s) : 100000000*k ≤ s := by
  have hg := Nat.mul_le_mul_right k a.bpos
  rw [Nat.succ_mul,zero_mul,zero_add] at hg
  exact (Nat.mul_le_mul_left _ hg).trans a.bk

theorem Scales.bs (a : Scales n k b s) : b ≤ s := by
  have hg := Nat.mul_le_mul_left b (show 1 ≤ k by have := a.small.big; omega)
  rw [mul_one] at hg
  have := a.bk
  omega

theorem Zone.space (a : Zone n k b s m D r) : r+30000000*s ≤ m := by
  have := a.level
  have := a.radius
  omega

theorem Zone.room (a : Zone n k b s m D r) : m+r ≤ n := by
  have := a.space
  have := a.upper
  omega

def copies (m r s : ℕ) := (m+r)/(10000*s)-5
def shortList (m r s : ℕ) := List.replicate (copies m r s) (10000*s)
def pattern (m r s : ℕ) : List ℕ := 30000*s :: shortList m r s

theorem shortList_eq {j : ℕ} (hj : j ∈ shortList m r s) : j = 10000*s :=
  (List.mem_replicate.mp hj).2

theorem pattern_cases {j : ℕ} (hj : j ∈ pattern m r s) : j = 30000*s ∨ j = 10000*s :=
  (List.mem_cons.mp hj).imp_right shortList_eq

theorem Zone.psize (a : Zone n k b s m D r) :
    let l := (pattern m r s).sum
    l+20000*s ≤ m+r ∧ m+r < l+30000*s := by
  have hp := a.pos
  have ha := a.space
  have hs : 0 < 10000*s := by omega
  have ht : 5 ≤ (m+r)/(10000*s) := (Nat.le_div_iff_mul_le hs).mpr (by omega)
  have h₀ := Nat.div_add_mod (m+r) (10000*s)
  have h₁ := Nat.mod_lt (m+r) hs
  dsimp only [pattern,shortList,copies]
  rw [List.sum_cons,List.sum_replicate,smul_eq_mul,Nat.sub_mul,
     mul_comm ((m+r)/(10000*s))]
  omega

theorem Zone.plen (a : Zone n k b s m D r) : (pattern m r s).length ≤ b := by
  have hp := a.pos
  have hb := a.bpos
  have hh := a.room.trans a.bounded
  have ht : (m+r)/(10000*s) ≤ b :=
    Nat.div_le_of_le_mul (hh.trans (by rw [mul_comm]; gcongr; omega))
  simp only [pattern,shortList,copies,List.length_cons,List.length_replicate]
  omega

theorem Zone.slot_bounds (a : Zone n k b s m D r) {j : ℕ} (hj : j ∈ pattern m r s) :
    10000*s ≤ j ∧ j ≤ n := by
  have := a.large
  rcases pattern_cases hj with h|h <;> omega

theorem Zone.budget (a : Zone n k b s m D r) (hx : m+r ≤ h+1000*s) (hy : h ≤ m+r)
    (hd : D ≤ u) (hu : u ≤ 2*r) (he : e ≤ 500*s) (het : e ≤ u) :
    MixedBudget n k s (3000*s) (2500*s) (m-r-1000*s) (pattern m r s) (h-e) (u-e) := by
  have ha := a.upper
  have hs := a.pos
  have hk := a.sk
  have hp := a.small.poly
  have hb := a.bs
  have hn := a.large
  have hr := a.radius
  have hm := a.space
  have hd' := a.level
  have hl := a.plen
  obtain ⟨h₁,h₂⟩ := a.psize
  have ht : (pattern m r s).length*(3*k) ≤ s := by
    have hw := Nat.mul_le_mul_right (3*k) hl
    rw [mul_left_comm b] at hw
    have := a.bk
    omega
  refine ⟨a.small,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · omega
  · omega
  · omega
  · omega
  · intro j hj
    obtain ⟨h₃,h₄⟩ := a.slot_bounds hj
    omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

def weight (m r s : ℕ) (x : R) : ℝ :=
  if m+r ≤ x.natDegree+1000*s then omegaW (pattern m r s) x else 0

theorem weight_pos (m r s : ℕ) (x : R) : 0 ≤ weight m r s x := by
  unfold weight omegaW
  split
  · exact slots_nonneg _ _
  · exact le_rfl

theorem Zone.nonzero (a : Zone n k b s m D r) (hx : m+r ≤ x.natDegree+1000*s) : x ≠ 0 := by
  intro he
  rw [he,natDegree_zero] at hx
  have := a.pos
  have := a.space
  omega

theorem Zone.sup (a : Zone n k b s m D r) (hx : x.natDegree ≤ m+r) :
    weight m r s x ≤ 3^(2*(b*k)) := by
  rw [weight]
  split
  next h =>
    have hn := a.nonzero h
    have hg := a.room
    refine (slots_le a.small (nm_monic hn) (by rw [nm_natDegree hn]; omega)
      (fun _ hi => (a.slot_bounds hi).2)).trans (rPow ?_)
    rw [← mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ a.plen)
  · positivity

theorem Zone.support (a : Zone n k b s m D r) (hx : x.natDegree ≤ m+r)
    (hw : weight m r s x ≠ 0) :
    x ≠ 0 ∧ ∃ p y : R, p ∈ primes (30000*s) ∧ x = p*y ∧ Smooth (30000*s) y := by
  rw [weight] at hw
  split at hw
  next h =>
    have hn := a.nonzero h
    have hm : nm x ∈ M x.natDegree := mMem.mpr ⟨nm_monic hn,nm_natDegree hn⟩
    obtain ⟨p,z,hp,hz,h₀,h₁⟩ := slots_step (L := shortList m r s) (j := 30000*s) hm hw
    have ht := a.pos
    have hu : Smooth (30000*s) z := by
      refine slots_smooth hz h₁ (fun i hi => ?_) ?_
      · rw [shortList_eq hi]
        omega
      · have hb := a.psize.2
        rw [pattern,List.sum_cons] at hb
        omega
    refine ⟨hn,p,C x.leadingCoeff*z,hp,?_,(smooth_small (C_ne_zero.mpr
      (leadingCoeff_ne_zero.mpr hn)) (by rw [natDegree_C]; omega)).mul hu⟩
    exact (eq_C_nm hn).trans (by rw [h₀]; ring)
  · contradiction

theorem Zone.mean (a : Zone n k b s m D r) (hx : m+r ≤ x.natDegree+1000*s)
    (hy : x.natDegree ≤ m+r) (hd : d ≠ 0) (hu : D ≤ d.natDegree) (hv : d.natDegree ≤ 2*r)
    (hc : ∀ g : R, g ∣ d → g ∣ x → g.natDegree ≤ 500*s) :
    3^s * |∑ z ∈ V (m-r-1000*s), (weight m r s (x+d*z)-1)| ≤ (3:ℝ)^(m-r-1000*s) := by
  have hn := a.nonzero hx
  have ht := a.space
  have hh : d.natDegree+(m-r-1000*s) ≤ x.natDegree := by omega
  have he (z : R) (hz : z ∈ V (m-r-1000*s)) :
      weight m r s (x+d*z)-1 = omegaW (pattern m r s) (x+d*z)-1 := by
    have he' := (same_move hn (vMul le_rfl hz hh)).2.1
    rw [weight,ite_eq_left (by rwa [he'])]
  rw [sum_congr rfl he]
  exact average_error hd hn hh hc
    (fun _ hj => by have := (a.slot_bounds hj).1; have := a.pos; omega)
    (fun _ he hl => a.budget hx hy hu hv he hl)

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Averages with a sparse set of exceptions.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

variable {A : Type} {S : Finset A} {g w H u : ℕ} {B : ℝ}

theorem real_card {n m : ℕ} (h : n * 3^u ≤ m) : (n:ℝ)*3^u ≤ m := by exact_mod_cast h

theorem abs_le_size (F : A → ℝ) (h : ∀ x ∈ S, |F x| ≤ B) :
    |∑ x ∈ S, F x| ≤ S.card * B := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul S _ B h

theorem scaled_size (F : A → ℝ) (g : ℕ) (h : ∀ x ∈ S, 3^g * |F x| ≤ B) :
    3^g * |∑ x ∈ S, F x| ≤ S.card * B := by
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [mul_sum]
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul S _ B h

theorem sparse_sum (F : A → ℝ) (P : A → Prop) [DecidablePred P] (hB : 0 ≤ B)
    (hs : (S.filter P).card * 3^u ≤ S.card) (hu : g+1+w ≤ u)
    (ha : ∀ x ∈ S, |F x| ≤ 3^w * B)
    (hg : ∀ x ∈ S, ¬P x → 3^(g+1)*|F x| ≤ B) :
    3^g * |∑ x ∈ S, F x| ≤ S.card * B := by
  let T := S.filter P
  let U := S.filter (fun x => ¬ P x)
  have ht : (3:ℝ)^(g+1) * |∑ x ∈ T, F x| ≤ S.card * B := by
    have h := abs_le_size (S := T) F (fun x hx => ha x (mem_filter.mp hx).1)
    refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 3^(g+1))).trans ?_
    rw [mul_left_comm,← mul_assoc ((3:ℝ)^(g+1)),← pow_add,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hB
    exact (mul_le_mul_of_nonneg_left (rPow hu) (by positivity : (0:ℝ) ≤ T.card)).trans
      (real_card hs)
  have hv : (3:ℝ)^(g+1) * |∑ x ∈ U, F x| ≤ S.card * B := by
    refine (scaled_size (S := U) F (g+1) (fun x hx => hg x (mem_filter.mp hx).1
      (mem_filter.mp hx).2)).trans ?_
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hB
  have he : (∑ x ∈ S, F x) = (∑ x ∈ T, F x)+(∑ x ∈ U, F x) :=
    (sum_filter_add_sum_filter_not S P F).symm
  rw [he]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
  rw [pow_succ] at ht hv
  linarith only [ht,hv,show 0 ≤ (S.card:ℝ)*B by positivity]

theorem av_translate [AddCommGroup A] [DecidableEq A] (S : Finset A) (F : A → ℝ)
    (shift : R → A) (H : ℕ) (ht : ∀ p ∈ S, ∀ z ∈ V H, p+shift z ∈ S) :
    ∑ p ∈ S, ∑ z ∈ V H, F (p+shift z) = 3^H * ∑ p ∈ S, F p := by
  rw [sum_comm]
  have he (z : R) (hz : z ∈ V H) : ∑ p ∈ S, F (p+shift z) = ∑ p ∈ S, F p :=
    sum_translate S F _ (fun p hp => ht p hp _ hz)
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,vCard]
  push_cast
  rfl

theorem orbit_save [AddCommGroup A] [DecidableEq A] (F : A → ℝ)
    (P : A → Prop) [DecidablePred P] (shift : R → A) (H : ℕ)
    (ht : ∀ p ∈ S, ∀ z ∈ V H, p+shift z ∈ S)
    (hs : (S.filter P).card * 3^u ≤ S.card) (hu : g+1+w ≤ u)
    (ha : ∀ x ∈ S, |F x| ≤ 3^w)
    (hg : ∀ x ∈ S, ¬P x → 3^(g+1)*|∑ z ∈ V H, F (x+shift z)| ≤ 3^H) :
    3^g * |∑ x ∈ S, F x| ≤ (S.card:ℝ) := by
  have he (p : A) (hp : p ∈ S) : |∑ z ∈ V H, F (p+shift z)| ≤ 3^w * 3^H := by
    refine (abs_le_size _ (fun z hz => ha _ (ht p hp z hz))).trans ?_
    rw [vCard,mul_comm]
    push_cast
    exact le_rfl
  have h := sparse_sum _ P (by positivity) hs hu he hg
  rw [av_translate S F shift H ht,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 3^H),
    mul_comm ((3:ℝ)^H),← mul_assoc] at h
  exact (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < 3^H)).mp h

theorem gain {i j : ℕ} {x y : ℝ} (h : 3^j*|x| ≤ y) (hi : i ≤ j) : 3^i*|x| ≤ y :=
  (mul_le_mul_of_nonneg_right (rPow hi) (abs_nonneg x)).trans h

theorem gain_mul {i j l : ℕ} {x y C : ℝ} (he : 3^j*|x| ≤ C) (hy : |y| ≤ 3^l)
    (hi : i+l ≤ j) : 3^i*|x*y| ≤ C := by
  rw [abs_mul,mul_comm |x|,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy
    (by positivity : (0:ℝ) ≤ 3^i)) (abs_nonneg x)).trans ?_
  rw [← pow_add]
  exact gain he hi

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Determinants of the short congruence directions.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

variable {n k b s m D r i j l N : ℕ} {x y d v g : R} {w z p : Pt}

def Touch (x y : R) (i : ℕ) := ∀ g : R, g ∣ x → g ∣ y → g.natDegree ≤ i

theorem Touch.symm (h : Touch x y i) : Touch y x i := fun g h₁ h₂ => h g h₂ h₁

theorem Touch.mono (h : Touch x y i) (he : i ≤ j) : Touch x y j :=
  fun g h₁ h₂ => (h g h₁ h₂).trans he

theorem Touch.dvd (h : Touch x y i) (he : g ∣ y) : Touch x g i :=
  fun _ h₁ h₂ => h _ h₁ (h₂.trans he)

theorem Touch.mul (h₁ : Touch d x i) (h₂ : Touch d y j) : Touch d (x*y) (i+j) := by
  intro a ha hb
  obtain ⟨u,t,hu,ht,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hb
  exact natDegree_mul_le.trans (Nat.add_le_add (h₁ _ ((dvd_mul_right _ _).trans ha) hu)
    (h₂ _ ((dvd_mul_left _ _).trans ha) ht))

theorem touch_small (d : R) (hx : x ≠ 0) (h : x.natDegree ≤ i) : Touch d x i :=
  fun _ _ h' => (natDegree_le_of_dvd h' hx).trans h

theorem Touch.enlarge (h : Touch d y i) (hd : d ∣ x) (hx : x ≠ 0)
    (he : x.natDegree ≤ d.natDegree+j) : Touch x y (i+j) := by
  obtain ⟨t,rfl⟩ := hd
  obtain ⟨hn,ht⟩ := mul_ne_zero_iff.mp hx
  rw [natDegree_mul hn ht] at he
  exact (h.symm.mul (touch_small y ht (by omega : t.natDegree ≤ j))).symm

structure Dir (d : R) (r s : ℕ) (w : Pt) : Prop where
  ne : w ≠ 0
  div : d ∣ G w
  upper : height w ≤ r
  lower : r ≤ height w+10*s
  content : (common w).natDegree ≤ 10*s

structure Base (D s : ℕ) (d v : R) : Prop where
  mem : d ∈ M D
  sf : Squarefree d
  gcd : Touch d v (10*s)

theorem Base.deg (a : Base D s d v) : d.natDegree = D := (mMem.mp a.mem).2

theorem area_cube (w p : Pt) : area w p ^ 3 = G w * p.2^3 - w.2^3 * G p := by
  rw [area, sub_pow_char, mul_pow, mul_pow]
  unfold G
  ring

theorem Dir.lower_gcd (a : Dir d r s w) (hd : Squarefree d) :
    Touch d w.2 (10*s) := by
  intro g hg ht
  have hf := hd.squarefree_of_dvd hg
  have hc : g ∣ w.1^3 := by
    have h₁ := hg.trans a.div
    have h₂ := dvd_mul_of_dvd_right (dvd_pow ht (by decide : 3 ≠ 0)) (X : R)
    rw [G] at h₁
    exact (dvd_add_left h₂).mp h₁
  exact (natDegree_le_of_dvd (show g ∣ common w from dvd_gcd (hf.isRadical 3 _ hc) ht)
    (common_ne a.ne)).trans a.content

theorem Dir.cross (a : Dir d r s w) (hd : Base D s d v) (hp : p ∈ sol N d v) :
    Touch d (area w p) (20*s) := by
  intro g hg hy
  have ht : g ∣ w.2^3 * G p := by
    have h := dvd_pow hy (by decide : 3 ≠ 0)
    rw [area_cube] at h
    exact (dvd_sub_right (dvd_mul_of_dvd_left (hg.trans a.div) _)).mp h
  have hu : g ∣ w.2^3 * v := by
    have h := dvd_mul_of_dvd_right (hg.trans (sol_mem.mp hp).2) (w.2^3)
    rw [mul_sub] at h
    exact (dvd_sub_right ht).mp h
  have hs := sf_pow_dvd (hd.sf.squarefree_of_dvd hg) hu
  exact ((a.lower_gcd hd.sf).mul hd.gcd g hg hs).trans (by omega)

theorem Dir.det (a : Dir d r s w) (c : Dir d r s z) (hd : Base D s d v)
    (he : area w z ≠ 0) : d ∣ area w z ∧ D ≤ (area w z).natDegree ∧
    (area w z).natDegree ≤ 2*r := by
  have ht := hd.sf.isRadical 3 _ (area_dvd_cube a.div c.div)
  refine ⟨ht,hd.deg.ge.trans (natDegree_le_of_dvd ht he),(area_degree ..).trans ?_⟩
  have := a.upper
  have := c.upper
  omega

theorem Dir.area_le (a : Dir d r s w) (hp : p ∈ sol N d v) :
    (area w p).natDegree ≤ N/3+r :=
  (area_degree ..).trans ((Nat.add_le_add a.upper (box_ht (sol_mem.mp hp).1)).trans
    (Nat.add_comm ..).le)

theorem Dir.act (a : Dir d r s w) (hp : p ∈ sol N d v) (hz : x ∈ V i)
    (hi : r+i ≤ N/3) : p+scale x w ∈ sol N d v :=
  sol_move hp a.div hz ((Nat.add_le_add_right a.upper _).trans hi)

theorem Dir.parallel (a : Dir d r s w) {S : Finset Pt} (h : ∀ z ∈ S, Dir d r s z)
    (hp : ∀ z ∈ S, area w z = 0) :
    S.card ≤ 3^(20*s+1) := by
  obtain ⟨u,t,hu,hw⟩ := primitive a.ne
  have hx := height_scale (common_ne a.ne) (basis_ne hu)
  rw [← hw] at hx
  have he (z : Pt) (hz : z ∈ S) : scale (area z t) u = z := by
    have hg := hp _ hz
    rw [hw,area_sc] at hg
    have hh := area_expand hu z
    rw [((mul_eq_zero.mp hg).resolve_left (common_ne a.ne)),scale_zero,add_zero] at hh
    exact hh
  have hi : Set.InjOn (fun z => area z t) (S : Set Pt) := by
    intro x hx y hy he'
    exact (he x hx).symm.trans ((congrArg (fun a => scale a u) he').trans (he y hy))
  rw [← card_image_of_injOn hi,← vCard]
  refine card_le_card (image_subset_iff.mpr fun z hz => vOfLe ?_)
  have hn : area z t ≠ 0 := by
    intro hh
    have hg := he z hz
    rw [hh,scale_zero] at hg
    exact (h _ hz).ne hg.symm
  have hl := height_scale hn (basis_ne hu)
  rw [he z hz] at hl
  have := (h z hz).upper
  have := a.lower
  have := a.content
  omega

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Cancellation of off-diagonal covariances by a transverse translation.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

variable {n k b s m D r i j N : ℕ} {x d v : R} {w z p : Pt} {S : Finset Pt}

def isLow (m r s : ℕ) (w p : Pt) := m+r > (area w p).natDegree+1000*s

theorem low_card (a : Zone n k b s (N/3) D r) (hd : Base D s d v)
    (hw : Dir d r s w) (hz : Dir d r s z) (he : area w z ≠ 0) :
    ((sol N d v).filter (isLow (N/3) r s w)).card * 3^(500*s) ≤ (sol N d v).card := by
  let t := N/3-r-500*s
  have h₁ := a.space
  have h₂ := a.radius
  have ht : t+r+500*s = N/3 := by unfold t; omega
  refine shift_average _ _ (V (500*s)) (fun u => scale (X^t*u) z)
    (vCard _) ?_ (j := 0) ?_ le_rfl
  · intro p hp u hu
    exact hz.act hp (vMul (natDegree_X_pow _).le hu le_rfl) (by omega)
  intro p _
  rw [pow_zero]
  have hl (x : R) (hx : isLow (N/3) r s w (p+scale (X^t*x) z)) :
      area w p + X^t*x*area w z ∈ V (N/3+r-1000*s) := by
    rw [isLow,area_add,area_scale] at hx
    exact vIff.mpr (.inr (by omega))
  have hh := (hw.det hz hd he).2.1
  refine card_le_one.mpr (fun x hx y hy => one_small (pow_ne_zero t X_ne_zero) he ?_
    (hl x (mem_filter.mp hx).2) (hl y (mem_filter.mp hy).2))
  rw [natDegree_X_pow]
  omega

def wt (m r s : ℕ) (w p : Pt) := weight m r s (area w p)
def err (m r s : ℕ) (w p : Pt) := wt m r s w p - 1

theorem wt_self (m r s : ℕ) (p w : Pt) (x : R) :
    wt m r s w (p+scale x w) = wt m r s w p := by
  rw [wt,wt,area_add,area_scale,area_self,mul_zero,add_zero]

theorem err_le (a : Zone n k b s (N/3) D r) (hw : Dir d r s w) (hp : p ∈ sol N d v) :
    |err (N/3) r s w p| ≤ 3^(2*(b*k)) := by
  have h₁ := a.sup (hw.area_le hp)
  have h₂ := weight_pos (N/3) r s (area w p)
  have h₃ : (1:ℝ) ≤ 3^(2*(b*k)) := one_le_pow₀ (by norm_num)
  rw [err,wt,abs_le]
  constructor <;> linarith

theorem err_shift (a : Zone n k b s (N/3) D r) (hd : Base D s d v)
    (hw : Dir d r s w) (hz : Dir d r s z) (he : area w z ≠ 0) (hp : p ∈ sol N d v)
    (hg : ¬isLow (N/3) r s w p) :
    3^s * |∑ u ∈ V (N/3-r-1000*s), err (N/3) r s w (p+scale u z)| ≤
      (3:ℝ)^(N/3-r-1000*s) := by
  obtain ⟨hh,hu,hv⟩ := hw.det hz hd he
  have hr := a.radius
  have hc := (hw.cross hd hp).enlarge (j := 200*s) hh he (by rw [hd.deg]; omega)
  simp only [err,wt,area_add,area_scale,mul_comm _ (area w z)]
  exact a.mean (le_of_not_gt hg) (hw.area_le hp) he hu hv (hc.mono (by omega))

def cov (N r s : ℕ) (d v : R) (w z : Pt) : ℝ :=
  ∑ p ∈ sol N d v, err (N/3) r s w p * err (N/3) r s z p

theorem cov_le (a : Zone n k b s (N/3) D r) (d v : R) (hw : Dir d r s w) (hz : Dir d r s z) :
    |cov N r s d v w z| ≤ 3^(4*(b*k)) * ((sol N d v).card:ℝ) := by
  rw [mul_comm]
  refine abs_le_size _ fun p hp => ?_
  rw [abs_mul,show 4*(b*k) = 2*(b*k)+2*(b*k) by omega,pow_add]
  exact mul_le_mul (err_le a hw hp) (err_le a hz hp) (abs_nonneg _) (by positivity)

theorem cov_gain (a : Zone n k b s (N/3) D r) (hd : Base D s d v)
    (hw : Dir d r s w) (hz : Dir d r s z) (he : area w z ≠ 0) :
    3^(40000*(b*k)+1)*|cov N r s d v w z| ≤ ((sol N d v).card:ℝ) := by
  have hk := a.bk
  have := a.sk
  have := a.small.big
  have hs := a.pos
  have ht := a.space
  unfold cov
  refine orbit_save _ _ (fun u => scale u z) (N/3-r-1000*s)
    (fun p hp _ hu => hz.act hp hu (by omega)) (low_card a hd hw hz he)
    (w := 4*(b*k)) (by omega) ?_ ?_
  · intro p hp
    rw [abs_mul,show 4*(b*k) = 2*(b*k)+2*(b*k) by omega,pow_add]
    exact mul_le_mul (err_le a hw hp) (err_le a hz hp) (abs_nonneg _) (by positivity)
  intro p hp hg
  have he' (x : R) : err (N/3) r s z (p+scale x z) = err (N/3) r s z p := by
    rw [err,err,wt_self]
  simp only [he',← sum_mul]
  exact gain_mul (err_shift a hd hw hz he hp hg) (err_le a hz hp) (by omega)

structure Spread (d : R) (r s : ℕ) (S : Finset Pt) : Prop where
  many : 3^(100*s) ≤ S.card
  all : ∀ w ∈ S, Dir d r s w

theorem Spread.par (c : Spread d r s S) (hs : 0 < s) (hw : w ∈ S) :
    (S.filter (fun z => area w z = 0)).card * 3^(70*s) ≤ S.card := by
  refine le_trans ?_ c.many
  refine (Nat.mul_le_mul_right _ ((c.all w hw).parallel (fun _ hz => c.all _ (mem_filter.mp hz).1)
    (fun _ hz => (mem_filter.mp hz).2))).trans ?_
  rw [← pow_add]
  exact nPow (by omega)

theorem Spread.transverse (c : Spread d r s S) (hs : 0 < s) (hw : w ∈ S) :
    ∃ z ∈ S, area w z ≠ 0 := by
  by_contra! hh
  have h := (c.all _ hw).parallel c.all hh
  have hl := c.many.trans h
  exact (not_lt.mpr hl) (pow_lt_pow_right₀ (by decide : 1 < (3:ℕ)) (by omega))

theorem cov_row (a : Zone n k b s (N/3) D r) (hd : Base D s d v)
    (c : Spread d r s S) (hw : w ∈ S) :
    3^(40000*(b*k))*|∑ z ∈ S, cov N r s d v w z| ≤ S.card * ((sol N d v).card:ℝ) :=
  sparse_sum _ _ (by positivity) (c.par a.pos hw) (w := 4*(b*k)) (by have := a.bk; have := a.pos; omega)
    (fun z hz => cov_le a d v (c.all _ hw) (c.all _ hz))
    (fun z hz he => cov_gain a hd (c.all _ hw) (c.all _ hz) he)

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
From pair cancellation to replacement by the prime-slot weights.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

variable {n k b s N D r i g : ℕ} {d v : R} {S : Finset Pt} {F : Pt → ℝ}

theorem square_cov (P S : Finset Pt) (E : Pt → Pt → ℝ) :
    ∑ p ∈ P, (∑ w ∈ S, E w p)^2 =
      ∑ w ∈ S, ∑ z ∈ S, ∑ p ∈ P, E w p * E z p := by
  simp only [pow_two,sum_mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

theorem cs_weight (P S : Finset Pt) (F T : Pt → ℝ)
    (hf : ∀ p ∈ P, |F p| ≤ 1)
    (ht : 3^(2*i) * |∑ p ∈ P, T p ^ 2| ≤ (S.card:ℝ)*(S.card*P.card)) :
    3^i * |∑ p ∈ P, F p * T p| ≤ (S.card:ℝ)*P.card := by
  have hsq : (∑ p ∈ P, F p ^ 2) ≤ (P.card:ℝ) := by
    have h (p : Pt) (hp : p ∈ P) : F p ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hf _ hp)
    simpa using sum_le_card_nsmul P _ 1 h
  have hz : 0 ≤ ∑ p ∈ P, T p ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  rw [abs_of_nonneg hz] at ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs,← pow_mul,mul_comm i]
  have he := (sum_mul_sq_le_sq_mul_sq P F T).trans (mul_le_mul_of_nonneg_right hsq hz)
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ P.card)).trans (by ring_nf; exact le_rfl)

theorem cov_sum (a : Zone n k b s (N/3) D r) (hd : Base D s d v)
    (c : Spread d r s S) (hf : ∀ p ∈ sol N d v, |F p| ≤ 1) :
    3^(20000*(b*k)) * |∑ p ∈ sol N d v, F p * ∑ w ∈ S, err (N/3) r s w p| ≤
      (S.card:ℝ)*(sol N d v).card := by
  refine cs_weight _ _ F _ hf ?_
  rw [square_cov,show 2*(20000*(b*k)) = 40000*(b*k) by omega]
  exact scaled_size _ _ (fun _ hw => cov_row a hd c hw)

theorem replacement_eq (P S : Finset Pt) (F : Pt → ℝ) (m r s : ℕ) :
    S.card * (∑ p ∈ P, F p) =
      (∑ w ∈ S, ∑ p ∈ P, wt m r s w p * F p) -
      ∑ p ∈ P, F p * ∑ w ∈ S, err m r s w p := by
  rw [sum_comm (s := S),mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [err,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_mul]
  ring

theorem transfer (a : Zone n k b s (N/3) D r) (hd : Base D s d v)
    (c : Spread d r s S) (hf : ∀ p ∈ sol N d v, |F p| ≤ 1)
    (hi : i+1 ≤ 20000*(b*k))
    (hw : ∀ w ∈ S, 3^(i+1)*|∑ p ∈ sol N d v, wt (N/3) r s w p * F p| ≤
      ((sol N d v).card:ℝ)) :
    3^i * |∑ p ∈ sol N d v, F p| ≤ ((sol N d v).card:ℝ) := by
  have hh : (0:ℝ) < S.card := Nat.cast_pos.mpr ((show 0 < (3:ℕ)^(100*s) by positivity).trans_le c.many)
  have h₁ := scaled_size _ (i+1) hw
  have h₂ := gain (cov_sum a hd c hf) hi
  apply (mul_le_mul_iff_right₀ hh).mp
  rw [mul_left_comm,← abs_of_pos hh,← abs_mul,abs_of_pos hh,replacement_eq _ _ _ (N/3) r s]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)).trans ?_
  rw [pow_succ] at h₁ h₂
  linarith only [h₁,h₂,show 0 ≤ (S.card:ℝ)*(sol N d v).card by positivity]

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Abundance of sufficiently primitive directions on average over moduli.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

variable {n k b s m D r i j N : ℕ} {d v : R} {S : Finset Pt} {w : Pt} {U : Finset R}

def lattice (d : R) (r : ℕ) := (FlatThree.sq (r+1)).filter fun w => d ∣ G w
def usable (d : R) (r s : ℕ) := (FlatThree.sq (r+1)).filter (Dir d r s)
def weak (r s : ℕ) := (FlatThree.sq (r+1)).filter fun w =>
  w ≠ 0 ∧ (height w + 10*s < r ∨ 10*s < (common w).natDegree)
def ample (d : R) (r s : ℕ) := 3^(100*s) ≤ (usable d r s).card

theorem ample.spread (h : ample d r s) : Spread d r s (usable d r s) :=
  ⟨h,fun _ hw => (mem_filter.mp hw).2⟩

theorem sq_max (hw : w ∈ FlatThree.sq (r+1)) : height w ≤ r := by
  rcases sq_iff.mp hw with h|h
  · simp [h,height]
  · omega

theorem lattice_min (hd : d ∈ M D) (r : ℕ) :
    3^(2*(r+1)) ≤ (lattice d r).card * 3^D := by
  obtain ⟨hm,rfl⟩ := mMem.mp hd
  have hc (x : R) (_ : x ∈ V d.natDegree) :
      ((FlatThree.sq (r+1)).filter (fun w => G w % d = x)).card ≤ (lattice d r).card := by
    let T := (FlatThree.sq (r+1)).filter (fun w => G w % d = x)
    change T.card ≤ _
    rcases T.eq_empty_or_nonempty with he|⟨z,hz⟩
    · simp [he]
    obtain ⟨hs,he⟩ := mem_filter.mp hz
    have hi : Function.Injective (fun w : Pt => w-z) := fun _ _ h => by simpa using congrArg (· + z) h
    rw [← card_image_of_injective T hi]
    refine card_le_card (image_subset_iff.mpr fun w hw => ?_)
    obtain ⟨hh,hg⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨sq_sub hh hs,?_⟩
    rw [G_sub,← eq_mod_iff,hg,he]
  have h := card_le_mul_card_image_of_maps_to (s := FlatThree.sq (r+1))
    (f := fun w => G w % d) (fun w _ => vMod hm _) _ hc
  rwa [sq_card,vCard] at h

theorem high_content (a : Zone n k b s m D r) (h : S ⊆ FlatThree.sq (r+1))
    (hn : ∀ w ∈ S, w ≠ 0) (ht : ∀ w ∈ S, 10*s < (common w).natDegree) :
    S.card ≤ 3^(2*r-8*s) := by
  have hs := a.pos
  have hr := a.radius
  have hk := a.sk
  have hc (w : Pt) (hw : w ∈ S) : (common w).natDegree ≤ r := by
    obtain ⟨u,t,hu,he⟩ := primitive (hn _ hw)
    have hl := height_scale (common_ne (hn _ hw)) (basis_ne hu)
    rw [← he] at hl
    have := sq_max (h hw)
    omega
  have hm (w : Pt) (hw : w ∈ S) : (common w).natDegree ∈ range (n+1) :=
    mem_range.mpr (by have := hc w hw; have := a.room; omega)
  refine pack _ hm (by rw [card_range]; exact a.small.poly)
    (j := 2*r+2-10*s) ?_ (by omega)
  intro j _
  let T := S.filter fun w => (common w).natDegree = j
  change T.card ≤ _
  rcases T.eq_empty_or_nonempty with he|⟨w,hw⟩
  · simp [he]
  obtain ⟨hw',hj⟩ := mem_filter.mp hw
  have h₁ := hc _ hw'
  have h₂ := ht _ hw'
  have he : T ⊆ (M j ×ˢ FlatThree.sq (r-j+1)).image (fun p => scale p.1 p.2) := by
    intro z hz
    obtain ⟨hz',he⟩ := mem_filter.mp hz
    obtain ⟨u,t,hu,hu'⟩ := primitive (hn _ hz')
    have hl := height_scale (common_ne (hn _ hz')) (basis_ne hu)
    rw [← hu'] at hl
    have := sq_max (h hz')
    exact mem_image.mpr ⟨(common z,u),mem_product.mpr
      ⟨mMem.mpr ⟨common_mon (hn _ hz'),he⟩,sq_iff.mpr (.inr (by change height u < r-j+1; omega))⟩,hu'.symm⟩
  refine (card_le_card he).trans (card_image_le.trans ?_)
  rw [card_product,mCard,sq_card,← pow_add]
  exact nPow (by omega)

theorem weak_count (a : Zone n k b s m D r) : (weak r s).card ≤ 3^(2*r-7*s) := by
  have hs := a.pos
  have hr := a.radius
  let H := (FlatThree.sq (r+1)).filter fun w => w ≠ 0 ∧ 10*s < (common w).natDegree
  have hh : H.card ≤ 3^(2*r-8*s) := high_content a (filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2)
  have he : weak r s ⊆ FlatThree.sq (r-10*s) ∪ H := by
    intro w hw
    obtain ⟨ht,hn,hl|hl⟩ := mem_filter.mp hw
    · exact mem_union.mpr (.inl (sq_iff.mpr (.inr (by omega))))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨ht,hn,hl⟩))
  refine (card_le_card he).trans ((card_union_le ..).trans ?_)
  rw [sq_card]
  have h₁ : (3:ℕ)^(2*(r-10*s)) ≤ 3^(2*r-8*s) := nPow (by omega)
  have h₂ : (3:ℕ)^(2*r-8*s+1) ≤ 3^(2*r-7*s) := nPow (by omega)
  rw [pow_succ] at h₂
  omega

theorem few_good (a : Zone n k b s m D r) (hd : d ∈ M D) (hf : ¬ ample d r s) :
    3^(2*r-D) ≤ ((weak r s).filter (fun w => d ∣ G w)).card := by
  have hs := a.pos
  have hr := a.radius
  let T := (weak r s).filter (fun w => d ∣ G w)
  have he : lattice d r ⊆ insert 0 (usable d r s ∪ T) := by
    intro w hw
    obtain ⟨hh,hg⟩ := mem_filter.mp hw
    rw [mem_insert,mem_union]
    by_cases hn : w = 0
    · exact .inl hn
    right
    by_cases ht : height w+10*s < r ∨ 10*s < (common w).natDegree
    · exact .inr (mem_filter.mpr ⟨mem_filter.mpr ⟨hh,hn,ht⟩,hg⟩)
    push Not at ht
    exact .inl (mem_filter.mpr ⟨hh,hn,hg,sq_max hh,ht.1,ht.2⟩)
  have hl : (3:ℕ)^(2*r-D+1) ≤ (lattice d r).card := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (3:ℕ)^D)
    rw [← pow_add]
    exact (nPow (by omega)).trans (lattice_min hd r)
  have h₁ : (3:ℕ)^(100*s) ≤ 3^(2*r-D) := nPow (by omega)
  have h₂ := (card_le_card he).trans (card_insert_le ..)
  have h₃ := card_union_le (usable d r s) T
  rw [pow_succ] at hl
  unfold ample at hf
  change _ ≤ T.card
  omega


theorem scarce_count (a : Zone n k b s m D r) (hu : U ⊆ M D)
    (hf : ∀ d ∈ U, ¬ample d r s) : U.card*3^(5*s) ≤ 3^D := by
  have h₁ : U.card*3^(2*r-D) ≤ (weak r s).card*3^k := by
    have he : (∑ d ∈ U, ((weak r s).filter (fun w => d ∣ G w)).card) =
        ∑ w ∈ weak r s, (U.filter (fun d => d ∣ G w)).card := by
      simp only [count_eq]
      rw [sum_comm]
    have ht (w : Pt) (hw : w ∈ weak r s) :
        (U.filter (fun d => d ∣ G w)).card ≤ 3^k := by
      obtain ⟨hh,hn,_⟩ := mem_filter.mp hw
      have hg := G_ne hn
      have hl : (G w).natDegree ≤ 20*n := (G_degree w).trans (by have := a.room; have := a.small.pos; have := sq_max hh; omega)
      refine (card_le_card ?_).trans (a.small.div _ hg hl)
      exact fun _ h => (div_mem hg).mpr
        ⟨(mMem.mp (hu (mem_filter.mp h).1)).1,(mem_filter.mp h).2⟩
    have hv := sum_le_sum (s := U) fun d hd => few_good a (hu hd) (hf d hd)
    rw [sum_const,smul_eq_mul,he] at hv
    exact hv.trans (by simpa only [smul_eq_mul] using sum_le_card_nsmul _ _ _ ht)
  have hr := a.radius
  have hk := a.sk
  have hp := a.pos
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (3:ℕ)^(2*r-D))
  rw [mul_right_comm,← pow_add]
  refine (Nat.mul_le_mul_right _ (h₁.trans (Nat.mul_le_mul_right _ (weak_count a)))).trans ?_
  rw [← pow_add,← pow_add]
  exact nPow (by omega)

theorem nontouch_count (a : Scales n k b s) (hv : v ≠ 0) (hh : v.natDegree ≤ 20*n)
    (hu : U ⊆ M D) (hf : ∀ d ∈ U, ¬Touch d v (10*s)) :
    U.card*3^(5*s) ≤ 3^D := by
  have hx (d : R) (hd : d ∈ U) : 10*s < (overlap d v).natDegree := by
    by_contra! hl
    exact hf d hd (fun _ h₁ h₂ => (natDegree_le_of_dvd (dvd_gcd h₁ h₂)
      (overlap_monic (mMem.mp (hu hd)).1 v).ne_zero).trans hl)
  rcases U.eq_empty_or_nonempty with he|⟨d,hd⟩
  · simp [he]
  have hd' : 10*s < D := (hx d hd).trans_le
    ((natDegree_le_of_dvd (gcd_dvd_left _ _) (mMem.mp (hu hd)).1.ne_zero).trans
      (mMem.mp (hu hd)).2.le)
  have hk := a.sk
  have hs := a.pos
  suffices U.card ≤ 3^(D-5*s) by
    rw [← Nat.sub_add_cancel (by omega : 5*s ≤ D),pow_add]
    exact Nat.mul_le_mul_right _ this
  refine cover (j := D+1-10*s) (fun d y => y ∣ d ∧ 10*s < y.natDegree)
    (a.small.div _ hv hh) ?_ ?_ (by omega)
  · intro x hh'
    exact ⟨overlap x v,(div_mem hv).mpr ⟨overlap_monic (mMem.mp (hu hh')).1 v,
      gcd_dvd_right _ _⟩,gcd_dvd_left _ _,hx _ hh'⟩
  intro y _ T hT
  refine packV (m := 10*s) (n := D+1) (fun x hx => vOfLe (mMem.mp (hu (hT _ hx).1)).2.le) ?_
  intro x hx z hz he
  by_contra hn
  have hi := natDegree_le_of_dvd (dvd_sub (hT _ hx).2.1 (hT _ hz).2.1) (sub_ne_zero.mpr hn)
  have := vLt he (sub_ne_zero.mpr hn)
  have := (hT _ hx).2.2
  omega

theorem sol_number (a : Zone n k b s (N/3) D r) (hd : d ∈ M D) (hs : Squarefree d) (v : R) :
    (sol N d v).card = 3^(size N-D) := by
  have := a.level
  have := ht_short hd
  exact (short_of_mem hd).sol_exact hd (by omega) (by omega) hs v

end GenThree
end
end
