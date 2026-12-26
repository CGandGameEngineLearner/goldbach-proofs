import Conjectures.Goldbach.Ogp06ModelDivisor.Joint.Sieve

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

def generalized (ρ : ℝ) (_p i : ℕ) :=
  ∏ j ∈ range i, (ρ+j)/(j+1:ℝ)

def tau (ρ : ℝ) := prodAt (generalized ρ)

lemma generalized_one (ρ : ℝ) (p : ℕ) : generalized ρ p 0 = 1 := by simp [generalized]

lemma generalized_prime (ρ : ℝ) (p : ℕ) : generalized ρ p 1 = ρ := by simp [generalized]

lemma generalized_step (ρ : ℝ) (p i : ℕ) :
    generalized ρ p (i+1) = generalized ρ p i * ((ρ+i)/(i+1:ℝ)) :=
  prod_range_succ _ _

lemma generalized_ge (hρ : 1 ≤ ρ) (p i : ℕ) : 1 ≤ generalized ρ p i := by
  refine one_le_prod₀ fun j _ => ?_
  rw [le_div_iff₀ (by positivity),one_mul]
  linarith

lemma generalized_bound (hρ : 1 ≤ ρ) (hm : ρ ≤ M) (p i : ℕ) :
    generalized ρ p i ≤ poly M p i := by
  induction i with
  | zero => rw [generalized_one,poly_one]
  | succ i ih =>
    have hx : 0 < (i:ℝ)+1 := by positivity
    have ht : 0 ≤ (ρ+i)/(i+1:ℝ) := div_nonneg (by linarith) hx.le
    have hh := one_add_mul_le_pow
      (a:=1/((i:ℝ)+1)) (by linarith [one_div_pos.mpr hx]) M
    have he : (ρ+i)/(i+1:ℝ) ≤ 1+M*(1/((i:ℝ)+1)) := by
      field_simp
      linarith
    rw [generalized_step]
    refine (mul_le_mul ih (he.trans hh) ht (poly_pos _ _ _).le).trans_eq ?_
    rw [poly,poly,← mul_pow]
    push_cast
    congr 1
    field_simp

lemma generalized_under (hρ : 1 ≤ ρ) (hm : ρ ≤ M) : Under (generalized ρ) (poly M) :=
  ⟨fun p _ => generalized_one _ p,fun p _ j => zero_le_one.trans (generalized_ge hρ p j),
    fun p _ => generalized_bound hρ hm p⟩

lemma tau_one (ρ : ℝ) : tau ρ 1 = 1 := by simp [tau,prodAt,profile]

lemma tau_ge (hρ : 1 ≤ ρ) (n : ℕ) : 1 ≤ tau ρ n := by
  unfold tau prodAt profile
  exact one_le_prod₀ fun p _ => generalized_ge hρ p (n.factorization p)

lemma tau_bound (hρ : 1 ≤ ρ) (hm : ρ ≤ M) (n : ℕ) :
    tau ρ n ≤ prodAt (poly M) n := (generalized_under hρ hm).prod_le _

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

def excess (A : ℕ → ℕ → ℝ) (S : Finset ℕ) := ∑ p ∈ S, (A p 1-1)/p

lemma load_add (A B : ℕ → ℕ → ℝ) (S : Finset ℕ) :
    loadSum A B S = excess A S + excess B S := by
  rw [loadSum,excess,excess,← sum_add_distrib]
  exact sum_congr rfl fun p _ => by unfold loadAt;ring

lemma excess_generalized (ρ : ℝ) (S : Finset ℕ) :
    excess (generalized ρ) S = (ρ-1)*Gain.Pairs.mass S := by
  rw [excess,Gain.Pairs.mass,mul_sum]
  simp only [generalized_prime,mul_one_div]

lemma excess_form (W : ℕ → ℝ) (S : Finset ℕ) :
    excess (atPowers W) S = unionMass W S - Gain.Pairs.mass S := by
  rw [excess,unionMass,Gain.Pairs.mass,← sum_sub_distrib]
  simp only [atPowers,pow_one,sub_div]

def scaledPrime (A : ℕ → ℕ → ℝ) (S : Finset ℕ) (B : ℝ) (p j : ℕ) :=
  if p ∈ S ∧ j ≠ 0 then B*A p j else A p j

lemma Under.scale (ha : Under A U) (S : Finset ℕ) (hb : 0 ≤ B) (hb' : B ≤ 1) :
    Under (scaledPrime A S B) U := by
  refine ⟨fun p hp => by simp [scaledPrime,ha.one p hp],fun p hp j => ?_,fun p hp j => ?_⟩
  · rw [scaledPrime];split
    · exact mul_nonneg hb (ha.nn _ hp j)
    exact ha.nn _ hp j
  rw [scaledPrime];split
  · exact (mul_le_of_le_one_left (ha.nn _ hp j) hb').trans (ha.le _ hp j)
  exact ha.le _ hp j

lemma excess_scaled (A : ℕ → ℕ → ℝ) (ht : S ⊆ T) (B : ℝ) :
    excess (scaledPrime A S B) T = excess A T + (B-1)*∑ p ∈ S, A p 1/p := by
  have he : (T.filter fun p => p ∈ S) = S := by
    ext p;exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨ht h,h⟩⟩
  conv_rhs => rhs;rhs;rw [← he,sum_filter]
  rw [excess,excess,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p ∈ S <;> simp [scaledPrime,hp]; ring

lemma prodAt_off (A : ℕ → ℕ → ℝ) (hn : avoid S n) (B : ℝ) :
    prodAt (scaledPrime A S B) n = prodAt A n := by
  unfold prodAt profile
  refine prod_congr rfl fun p hp => ?_
  have h : p ∉ S := fun h' => hn p h' (Nat.mem_primeFactors.mp hp).2.1
  rw [scaledPrime,ite_eq_right (fun e => h e.1)]

lemma powers_under (hw : Weight W) (J : ℕ) : Under (atPowers W) (major W J) := by
  refine ⟨fun p _ => by rw [atPowers,pow_zero,hw.one],fun _ _ j => hw.pos _,fun p _ j => ?_⟩
  exact (le_mul_of_one_le_left (hw.pos _) (poly_ge J p j)).trans (major_ge hw J p j)

lemma prodAt_wt (hw : Weight W) (hn : 0 < n) :
    prodAt (atPowers W) n = W n :=
  (weight_eq_profile hw (factors_prime n) ⟨hn,Subset.refl _⟩).symm

def retained (S : Finset ℕ) (A : ℕ → ℕ → ℝ) (p j : ℕ) := if p ∈ S then A p j else 1

lemma Under.retain (ha : Under A U) (hu : Rising U) (S : Finset ℕ) :
    Under (retained S A) U := by
  refine ⟨fun p hp => by simp [retained,ha.one p hp],fun p hp j => ?_,fun p hp j => ?_⟩
  · rw [retained];split
    · exact ha.nn _ hp j
    exact zero_le_one
  rw [retained];split
  · exact ha.le _ hp j
  exact hu.ge hp j

lemma excess_retained (A : ℕ → ℕ → ℝ) (ht : S ⊆ T) :
    excess (retained S A) T = excess A S := by
  refine (sum_subset ht ?_).symm.trans ?_
  · intro p _ hp
    simp [retained,hp]
  exact sum_congr rfl fun p hp => by simp [retained,hp]

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

def guardTau (ρ : ℝ) (S : Finset ℕ) := scaledPrime (generalized ρ) S 0

lemma guard_excess (ρ : ℝ) (ht : S ⊆ primes H) :
    excess (guardTau ρ S) (primes H) = (ρ-1)*Gain.Pairs.mass (primes H) - ρ*Gain.Pairs.mass S := by
  rw [guardTau,excess_scaled _ ht,excess_generalized]
  simp only [generalized_prime]
  rw [show ∑ p ∈ S, ρ/p = ρ*Gain.Pairs.mass S by simp [Gain.Pairs.mass,mul_sum,div_eq_mul_inv]]
  ring

lemma plain_close (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, |Gain.Pairs.mass (primes H)-center H| ≤ δ*center H := by
  obtain ⟨C,_,h⟩ := plain_mertens
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,center_top hd C] with H hh ht
  exact hh.trans ht

lemma tau_close (hρ : 1 ≤ ρ) (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, (ρ-1)*Gain.Pairs.mass (primes H) ≤ (ρ-1+ε)*center H := by
  have hρ' := zero_lt_one.trans_le hρ
  filter_upwards [plain_close (div_pos he hρ'),centers.eventually_ge_atTop 0] with H hH hy
  have hk := mul_le_mul_of_nonneg_left (abs_le.mp hH).2 (sub_nonneg.mpr hρ)
  have h₁ : (ρ-1)*(ε/ρ*center H) ≤ ε*center H := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right
      (sub_le_self ρ zero_le_one) (by positivity)) (mul_div_cancel₀ _ hρ'.ne').le) hy
  linarith only [hk,h₁]

def guarded (A : ℕ → ℕ → ℝ) (ρ : ℝ) (h : ℤ) (H : ℕ) (S : Finset ℕ) :=
  ∑ n ∈ (link h H).filter (fun n => avoid S (hop h n)), prodAt A n * tau ρ (hop h n)

lemma guarded_le (ha : Under A U) (hρ : 1 ≤ ρ) (hm : ρ ≤ M) (h : ℤ) (H : ℕ) (S : Finset ℕ) :
    guarded A ρ h H S ≤ jointSum h H (prodAt A) (prodAt (guardTau ρ S)) := by
  have hb := (generalized_under hρ hm).scale S le_rfl zero_le_one
  rw [guarded,sum_filter,jointSum]
  refine sum_le_sum fun n _ => ?_
  split
  next hh => rw [guardTau,prodAt_off _ hh];exact le_rfl
  exact mul_nonneg (ha.prod_nn _) (hb.prod_nn _)

theorem guarded_bound (hh : h ≠ 0) (hu : Rising U) (hρ : 1 ≤ ρ) (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ A : ℕ → ℕ → ℝ, Under A U → ∀ S : Finset ℕ, S ⊆ primes H →
    ∀ E : ℝ, excess A (primes H) - ρ*Gain.Pairs.mass S ≤ E*center H →
      guarded A ρ h H S ≤ rate H (ρ-1+E+ε) := by
  obtain ⟨M,hM⟩ := exists_nat_gt ρ
  filter_upwards [joint_log hh hu M (half_pos he),tau_close hρ (half_pos he)]
    with H hg ht A ha S hs E hE
  have hb : Under (guardTau ρ S) (poly M) := (generalized_under hρ hM.le).scale S le_rfl zero_le_one
  refine (guarded_le ha hρ hM.le h H S).trans ?_
  rw [show ρ-1+E+ε = (ρ-1+E+ε/2)+ε/2 by ring]
  refine hg A _ ha hb _ ?_
  rw [load_add,guard_excess _ hs]
  linarith only [ht,hE]

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

open ASingle ASingle.Atypical ChowlaPoolTypeI

def poolParam : ℝ := 4/5

lemma poolParam_pos : 0 < poolParam := by norm_num [poolParam]
lemma poolParam_lt : poolParam < 1 := by norm_num [poolParam]

def irregular (H k : ℕ) (n : ℕ) := ¬ Typical poolParam H k n

def atyp (A : ℕ → ℕ → ℝ) (ρ : ℝ) (h : ℤ) (H k : ℕ) :=
  ∑ n ∈ (link h H).filter (fun n => irregular H k (hop h n)), prodAt A n * tau ρ (hop h n)

lemma pool_cover (h : irregular H k n) :
    ∃ S ∈ options poolParam H k, avoid (remaining poolParam H S) n := by
  let S := (range (poolB poolParam H)).filter fun j => hitH poolParam H j n
  refine ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),lt_of_not_ge h⟩,fun p hp hd => ?_⟩
  obtain ⟨j,hj,hjp⟩ := mem_biUnion.mp hp
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  exact hj' (mem_filter.mpr ⟨hj,(hitH_iff_exists_poolH _ _ _ _).mpr ⟨p,hjp,hd⟩⟩)

lemma atyp_cover (hρ : 1 ≤ ρ) (ha : Under A U) (h : ℤ) (H k : ℕ) :
    atyp A ρ h H k ≤ ∑ S ∈ options poolParam H k, guarded A ρ h H (remaining poolParam H S) := by
  simp only [atyp,guarded,sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun n hn => ?_
  have hx := mul_nonneg (ha.prod_nn n) (zero_le_one.trans (tau_ge hρ (hop h n)))
  have he (S : Finset ℕ) (_ : S ∈ options poolParam H k) :
      0 ≤ if avoid (remaining poolParam H S) (hop h n) then prodAt A n*tau ρ (hop h n) else 0 := by
    split;exact hx;exact le_rfl
  split
  next hi =>
    obtain ⟨S,hS,hp⟩ := pool_cover hi
    exact (ite_eq_left hp).symm.le.trans (single_le_sum he hS)
  exact sum_nonneg he

lemma pool_data (k : ℕ) :
    ∀ᶠ H : ℕ in atTop, ((options poolParam H k).card:ℝ) ≤ log H ^ (1/10:ℝ) ∧
      ∀ S ∈ options poolParam H k, remaining poolParam H S ⊆ primes H ∧
        1/5*center H ≤ Gain.Pairs.mass (remaining poolParam H S) := by
  have h₀ := poolParam_pos
  have h₁ := poolParam_lt
  have h := pool_bounds (B:=1) h₀ h₁ k (ASingle.mertens_sharp (η := poolParam/16)
    h₀ h₁ (by positivity))
  filter_upwards [h,eventually_ge_atTop 16,(sizeAt_zoom (show (0:ℝ)<1/2 by norm_num)
    (by norm_num)).cap] with H h hH hs
  obtain ⟨hl,hc,hp⟩ := h
  rw [show poolParam/8=1/10 by norm_num [poolParam]] at hc
  refine ⟨by linarith [Nat.cast_nonneg (α:=ℝ) (options poolParam H k).card],fun S hS => ?_⟩
  obtain ⟨_,_,hlo,_⟩ := hp 1 le_rfl (by simpa using hl) S hS
  rw [show 1/2-3*poolParam/8=1/5 by norm_num [poolParam]] at hlo
  exact ⟨(Sieve.rem_small h₀ h₁ hH hl S).trans (primes_mono hs),hlo⟩

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

open ASingle.Atypical

lemma full_charge (hh : h ≠ 0) (hu : Rising U) (hρ : 1 ≤ ρ) (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ A : ℕ → ℕ → ℝ, Under A U →
    ∀ E : ℝ, excess A (primes H) ≤ E*center H →
      jointSum h H (prodAt A) (tau ρ) ≤ rate H (ρ-1+E+ε) := by
  filter_upwards [guarded_bound hh hu hρ he] with H hH A ha E hE
  have ht := hH A ha ∅ (empty_subset _) E (by simpa [Gain.Pairs.mass] using hE)
  simpa only [guarded,show ∀ n, avoid ∅ n by simp [avoid],filter_true,jointSum] using ht

theorem atyp_bound (hh : h ≠ 0) (hu : Rising U) (hρ : 1 ≤ ρ) (k : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ A : ℕ → ℕ → ℝ, Under A U →
    ∀ E : ℝ, excess A (primes H) ≤ E*center H →
      atyp A ρ h H k ≤ rate H (ρ-1+E-9/100) := by
  filter_upwards [guarded_bound hh hu hρ (show (0:ℝ)<1/100 by norm_num),
    pool_data k,logs.eventually_gt_atTop 0] with H hg hp hl A ha E hE
  let Y := rate H (ρ-1+(E-1/5)+1/100)
  have hx (S : Finset ℕ) (hS : S ∈ options poolParam H k) :
      guarded A ρ h H (remaining poolParam H S) ≤ Y := by
    obtain ⟨ht,hs⟩ := hp.2 S hS
    refine hg _ ha _ ht (E-1/5) ?_
    have hn : 0 ≤ Gain.Pairs.mass (remaining poolParam H S) := sum_nonneg fun _ _ => by positivity
    linarith only [hE,hs,le_mul_of_one_le_left hn hρ]
  refine (atyp_cover hρ ha h H k).trans ((sum_le_sum hx).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hp.1 (rate_nn _ _)).trans_eq ?_
  rw [mul_comm,rate_mul hl]
  congr 1
  ring

lemma form_excess (f : Form N k χ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, |excess (atPowers (wt k a)) (primes X)| ≤ C := by
  obtain ⟨B,hB,hb⟩ := weighted_mertens f
  obtain ⟨C,hC,hc⟩ := plain_mertens
  refine ⟨B+C,by positivity,?_⟩
  filter_upwards [hb,hc] with X h₁ h₂
  rw [excess_form]
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

lemma first_excess (f : Form N k χ a) (he : 0 < ε) (ha : 0 < α) :
    ∀ᶠ H : ℕ in atTop, ∀ X : ℝ, log H ^ α ≤ X →
      |excess (atPowers (wt k a)) (primes X)| ≤ ε*center H := by
  obtain ⟨C,_,h⟩ := form_excess f
  obtain ⟨x,hx⟩ := eventually_atTop.mp h
  filter_upwards [center_top he C,((tendsto_rpow_atTop ha).comp logs).eventually_ge_atTop x]
    with H hh ht X hX
  exact (hx X (ht.trans hX)).trans hh

end OGP.Model
end
end
