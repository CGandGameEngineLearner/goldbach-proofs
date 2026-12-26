import Conjectures.Goldbach.Ogp06ModelDivisor.Scale.Basic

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

def Capital (A : ℕ → ℕ → ℝ) (p : ℕ) (t : ℝ) :=
  ∃ B : ℝ, 0 < B ∧ ∀ j, |A p j| ≤ B*((p:ℝ)^(1-t))^j

lemma rpow_slope {x : ℝ} (hx : 0 < x) (t : ℝ) :
    x^(1-t) * (x^t/x) = 1 := by
  rw [← mul_div_assoc,← Real.rpow_add hx,sub_add_cancel,Real.rpow_one,div_self hx.ne']

lemma Tame.capital (ha : Tame A) (hp : p.Prime) : ∃ t : ℝ, 0 < t ∧ Capital A p t := by
  obtain ⟨t,ht,h⟩ := ha.summ p hp
  let B := ∑' j, expSum A p t j
  have hp' := hp.pos
  have hb : 0 ≤ B := tsum_nonneg (expSum_nn A p t)
  refine ⟨t,ht,B+1,by positivity,fun j => ?_⟩
  have h₁ := (h.le_tsum j (fun a _ => expSum_nn A p t a)).trans
    (le_add_of_nonneg_right (zero_le_one (α:=ℝ)))
  rw [expSum,tiltWeight_pow] at h₁
  refine le_of_mul_le_mul_right ?_ (show 0 < ((p:ℝ)^t/p)^j by positivity)
  rwa [mul_assoc,← mul_pow,rpow_slope (Nat.cast_pos.mpr hp.pos),one_pow,mul_one]

lemma Capital.mono (ha : Capital A p t) (hp : p.Prime) (he : E ≤ t) :
    Capital A p E := by
  obtain ⟨B,hb,h⟩ := ha
  refine ⟨B,hb,fun j => (h j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le)
    (by linarith : 1-t ≤ 1-E)) _) hb.le)⟩

lemma ratio_tilt (hp : p.Prime) (ht : 0 < t) :
    0 < (p:ℝ)^(1-t) * ((p:ℝ)^(t/2)/p) ∧ (p:ℝ)^(1-t) * ((p:ℝ)^(t/2)/p) < 1 := by
  have hp₀ : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hp₁ : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  refine ⟨by positivity,lt_of_lt_of_eq ?_ (rpow_slope hp₀ t)⟩
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right
    (Real.rpow_lt_rpow_of_exponent_lt hp₁ (by linarith : t/2 < t)) hp₀) (by positivity)

lemma Capital.sum (ha : Capital A p t) (hp : p.Prime) (ht : 0 < t) :
    Summable (expSum A p (t/2)) := by
  obtain ⟨B,hb,h⟩ := ha
  obtain ⟨hr,hr'⟩ := ratio_tilt hp ht
  refine Summable.of_nonneg_of_le (expSum_nn _ _ _) (fun j => ?_)
    ((hasSum_geometric_of_lt_one hr.le hr').summable.mul_left B)
  rw [expSum,tiltWeight_pow,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h j) (by positivity)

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

def poly (J : ℕ) (_p j : ℕ) := ((j:ℝ)+1)^J

def major (W : ℕ → ℝ) (J : ℕ) (p j : ℕ) :=
  poly J p j * ∑ i ∈ range (j+1), W (p^i)

lemma poly_one (J p : ℕ) : poly J p 0 = 1 := by simp [poly]

lemma poly_pos (J p j : ℕ) : 0 < poly J p j := by unfold poly; positivity

lemma poly_ge (J p j : ℕ) : 1 ≤ poly J p j := one_le_pow₀ (by simp)

lemma poly_add (M J p j : ℕ) : poly (M+J) p j = poly M p j * poly J p j := pow_add _ _ _

lemma poly_bound (J p j : ℕ) : poly J p j ≤ ((2:ℝ)^J)^j := by
  have he : (j:ℝ)+1 ≤ 2^j := by exact_mod_cast Nat.lt_two_pow_self (n:=j)
  rw [poly,← pow_mul,mul_comm J, pow_mul]
  gcongr

lemma poly_mono (J p : ℕ) : Monotone (poly J p) := by
  intro m n h
  unfold poly
  gcongr

lemma poly_step (J p : ℕ) (hj : 1 ≤ j) : poly J p j ≤ 2^J*(j:ℝ)^J := by
  rw [poly,← mul_pow]
  have : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  gcongr
  linarith

lemma poly_geo (J p : ℕ) {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    Summable (fun j : ℕ => poly J p j * x^j) := by
  have hs : Summable (fun j : ℕ => (j:ℝ)^J * x^j) :=
    summable_pow_mul_geometric_of_norm_lt_one J (by simpa [Real.norm_eq_abs,abs_of_nonneg hx])
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (poly_pos _ _ _).le (pow_nonneg hx _))
    (fun j => ?_) ((summable_nat_add_iff 1).mpr (hs.mul_left (2^J)))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (poly_step J p (by omega)) (by positivity)

lemma poly_sum (hp : p.Prime) (ht : 0 < t) (_hb : 0 ≤ B)
    (h : ∀ j, |A p j| ≤ B * poly J p j * ((p:ℝ)^(1-t))^j) :
    Summable (expSum A p (t/2)) := by
  obtain ⟨hr,hr'⟩ := ratio_tilt hp ht
  refine Summable.of_nonneg_of_le (expSum_nn _ _ _) (fun j => ?_)
    ((poly_geo J p hr.le hr').mul_left B)
  rw [expSum,tiltWeight_pow,mul_pow,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h j) (by positivity)

lemma poly_tame (J : ℕ) : Tame (poly J) := by
  refine ⟨fun p _ => poly_one _ _,fun p hp =>
    ⟨(1:ℝ)/2,by norm_num,poly_sum (J:=J) hp one_pos zero_le_one (fun j => ?_)⟩,
    2^J,one_le_pow₀ (by norm_num),Eventually.of_forall fun p _ j => ?_⟩
  · simp [abs_of_pos (poly_pos J p j)]
  rw [abs_of_pos (poly_pos J p j)]
  exact poly_bound J p j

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

lemma Tame.common_finite (ha : Tame A) (S : Finset ℕ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ p ∈ S, p.Prime → Capital A p t := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_pos,le_rfl,by simp⟩
  | @insert p S hp ih =>
    obtain ⟨t,ht,hu,h⟩ := ih
    by_cases hh : p.Prime
    · obtain ⟨u,h₁,h₂⟩ := ha.capital hh
      refine ⟨min t u,lt_min ht h₁,(min_le_left ..).trans hu,fun q hq hq' => ?_⟩
      rcases mem_insert.mp hq with rfl|h'
      · exact h₂.mono hh (min_le_right _ _)
      exact (h _ h' hq').mono hq' (min_le_left _ _)
    exact ⟨t,ht,hu,fun q hq hq' => h q
      ((mem_insert.mp hq).resolve_left (fun he => hh (he ▸ hq'))) hq'⟩

lemma Tame.common (ha : Tame A) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ p, p.Prime → Capital A p t := by
  obtain ⟨K,hK,h⟩ := ha.growth
  have ht : Tendsto (fun p : ℕ => (p:ℝ)^(1-(1:ℝ)/2)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨P,hP⟩ := eventually_atTop.mp (h.and (ht.eventually_ge_atTop K))
  obtain ⟨t,h₁,h₂,hh⟩ := ha.common_finite (range P)
  refine ⟨min t (1/2),lt_min h₁ (by norm_num),(min_le_left ..).trans h₂,fun p hp => ?_⟩
  rcases lt_or_ge p P with e|e
  · exact (hh p (mem_range.mpr e) hp).mono hp (min_le_left _ _)
  obtain ⟨h₃,h₄⟩ := hP p e
  apply Capital.mono _ hp (min_le_right _ _)
  refine ⟨1,one_pos,fun j => (h₃ hp j).trans ?_⟩
  rw [one_mul]
  exact pow_le_pow_left₀ (zero_le_one.trans hK) h₄ j

def raiseAbs (A : ℕ → ℕ → ℝ) (E : ℝ) (p j : ℕ) := |A p j| ^ E

lemma Capital.rpow (ha : Capital A p t) (hp : p.Prime) (he : 0 ≤ E) :
    Capital (raiseAbs A E) p (1-(1-t)*E) := by
  obtain ⟨B,hb,h⟩ := ha
  refine ⟨B^E,by positivity,fun j => ?_⟩
  rw [raiseAbs,abs_of_nonneg (by positivity : 0 ≤ |A p j| ^ E),sub_sub_cancel]
  refine (Real.rpow_le_rpow (abs_nonneg _) (h j) he).trans_eq ?_
  rw [Real.mul_rpow hb.le (by positivity),Real.rpow_mul (Nat.cast_nonneg p),
    Real.rpow_pow_comm (by positivity : 0 ≤ (p:ℝ)^(1-t))]

def bump (J : ℕ) := 1+(J:ℝ)⁻¹

lemma bump_gt (hJ : 0 < J) : 1 < bump J := by unfold bump; simp [hJ]

lemma Tame.bump (ha : Tame A) :
    ∃ J : ℕ, 0 < J ∧ Tame (raiseAbs A (OGP.Model.bump J)) := by
  obtain ⟨t,ht,h₁,h⟩ := ha.common
  obtain ⟨J,hJ⟩ := exists_nat_gt (1/t)
  have hj : 0 < (J:ℝ) := (show 0 < 1/t by positivity).trans hJ
  have hji : (J:ℝ)⁻¹ < t := by
    rw [← one_div,div_lt_iff₀ hj,mul_comm]
    exact (div_lt_iff₀ ht).mp hJ
  let u := OGP.Model.bump J
  have hu : 0 < u := zero_lt_one.trans (bump_gt (Nat.cast_pos.mp hj))
  have hv : 0 < 1-(1-t)*u := by
    unfold u OGP.Model.bump
    nlinarith only [hji,mul_pos ht (inv_pos.mpr hj)]
  refine ⟨J,Nat.cast_pos.mp hj,fun p hp => by simp [raiseAbs,ha.one p hp],
    fun p hp => ⟨_,half_pos hv,((h _ hp).rpow hp hu.le).sum hp hv⟩,?_⟩
  obtain ⟨K,hk,hg⟩ := ha.growth
  have hK := zero_le_one.trans hk
  refine ⟨K^u,Real.one_le_rpow hk hu.le,?_⟩
  filter_upwards [hg] with p h' hp j
  change |(|A p j| ^ u)| ≤ _
  rw [abs_of_nonneg (by positivity : 0 ≤ |A p j| ^ u),Real.rpow_pow_comm hK]
  exact Real.rpow_le_rpow (abs_nonneg _) (h' hp j) hu.le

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

structure Rising (A : ℕ → ℕ → ℝ) : Prop extends Tame A where
  mono : ∀ p, p.Prime → Monotone (A p)

lemma Rising.ge (h : Rising A) (hp : p.Prime) (j : ℕ) : 1 ≤ A p j :=
  (h.one p hp).symm.le.trans (h.mono p hp (Nat.zero_le _))

lemma Rising.pos (h : Rising A) (hp : p.Prime) (j : ℕ) : 0 < A p j :=
  zero_lt_one.trans_le (h.ge hp j)

lemma poly_envelope (J : ℕ) : Rising (poly J) :=
  ⟨poly_tame J,fun p _ => poly_mono _ p⟩

lemma major_monotone (h : Weight W) (J p : ℕ) : Monotone (major W J p) := by
  intro i j hij
  have h₁ : 0 ≤ ∑ b ∈ range (i+1), W (p^b) := sum_nonneg fun _ _ => h.pos _
  exact mul_le_mul (poly_mono _ _ hij)
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hij)) (fun _ _ _ => h.pos _))
    h₁ (poly_pos _ _ _).le

lemma major_ge (h : Weight W) (J p j : ℕ) : poly J p j * W (p^j) ≤ major W J p j :=
  mul_le_mul_of_nonneg_left (single_le_sum (f:=fun b => W (p^b)) (fun _ _ => h.pos _)
    (mem_range.mpr (Nat.lt_succ_self j))) (poly_pos _ _ _).le

lemma major_one (h : Weight W) (J p : ℕ) : major W J p 0 = 1 := by
  simp [major,poly_one,h.one]

lemma major_formula (h : Weight W) (_hp : p.Prime) (hx : 1 ≤ X) (hb : 0 ≤ B)
    (ha : ∀ i : ℕ, W (p^i) ≤ B*X^i) (J j : ℕ) :
    |major W J p j| ≤ B*poly (J+1) p j*X^j := by
  have hx' := zero_le_one.trans hx
  have hn := (major_one h J p).symm.le.trans (major_monotone h J p (Nat.zero_le j))
  rw [abs_of_nonneg (zero_le_one.trans hn),major]
  have hu := sum_le_card_nsmul (range (j+1)) (fun i => W (p^i)) (B*X^j)
    (fun i hi => (ha i).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hx (Nat.le_of_lt_succ (mem_range.mp hi))) hb))
  rw [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hu
  exact (mul_le_mul_of_nonneg_left hu (poly_pos _ _ _).le).trans_eq
    (by rw [poly,poly,pow_succ];ring)

lemma major_tame (f : Form N k χ a) (J : ℕ) : Rising (major (wt k a) J) := by
  have hw := f.weights
  refine ⟨⟨fun p _ => major_one hw J p,?_,?_⟩,fun p _ => major_monotone hw J p⟩
  · intro p hp
    obtain ⟨t,ht,h₁,h⟩ := (tame f).common
    obtain ⟨B,hb,h⟩ := h p hp
    have hx : 1 ≤ (p:ℝ)^(1-t) := Real.one_le_rpow (by exact_mod_cast hp.one_le)
      (sub_nonneg.mpr h₁)
    exact ⟨_,half_pos ht,poly_sum hp ht hb.le
      (major_formula hw hp hx hb.le (fun i => (le_abs_self _).trans (h i)) J)⟩
  obtain ⟨K,hk,hg⟩ := (tame f).growth
  have hK := zero_le_one.trans hk
  refine ⟨2^(J+1)*K,one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hk,?_⟩
  filter_upwards [hg] with p hg hp j
  have he (i : ℕ) : wt k a (p^i) ≤ 1*K^i := by
    rw [one_mul]
    exact (le_abs_self _).trans (hg hp i)
  refine (major_formula hw hp hk zero_le_one he J j).trans ?_
  rw [one_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (poly_bound _ _ _) (by positivity)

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

structure Under (A U : ℕ → ℕ → ℝ) : Prop where
  one : ∀ p, p.Prime → A p 0 = 1
  nn : ∀ p, p.Prime → ∀ j, 0 ≤ A p j
  le : ∀ p, p.Prime → ∀ j, A p j ≤ U p j

def pad (U : ℕ → ℕ → ℝ) (M : ℕ) (p j : ℕ) := poly M p j * U p j

lemma pad_major (W : ℕ → ℝ) (M J : ℕ) : pad (major W J) M = major W (M+J) := by
  funext p j
  rw [pad,major,major,poly_add,mul_assoc]

lemma pad_poly (M J : ℕ) : pad (poly J) M = poly (M+J) := by
  funext p j
  rw [pad,poly_add]

lemma Rising.pad (h : Rising U) (M : ℕ) : Rising (OGP.Model.pad U M) := by
  refine ⟨⟨fun p hp => by rw [OGP.Model.pad,poly_one,h.one _ hp,one_mul],?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨t,ht,h'⟩ := h.capital hp
    obtain ⟨B,hb,hg⟩ := h'
    refine ⟨_,half_pos ht,poly_sum (J:=M) hp ht hb.le fun j => ?_⟩
    rw [OGP.Model.pad,abs_mul,abs_of_pos (poly_pos _ _ _),mul_comm B, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg j) (poly_pos _ _ _).le
  · obtain ⟨K,hk,hg⟩ := h.growth
    refine ⟨2^M*K,one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hk,?_⟩
    filter_upwards [hg] with p hg hp j
    rw [OGP.Model.pad,abs_mul,abs_of_pos (poly_pos _ _ _),mul_pow]
    exact mul_le_mul (poly_bound _ _ _) (hg hp j) (abs_nonneg _) (by positivity)
  exact fun p hp _ _ he => mul_le_mul (poly_mono M p he) (h.mono p hp he)
    (h.pos hp _).le (poly_pos _ _ _).le

lemma Rising.under (h : Rising U) : Under U U :=
  ⟨h.one,fun _ hp _ => (h.pos hp _).le,fun _ _ _ => le_rfl⟩

lemma Rising.profile_ge (h : Rising U) (hs : PrimeSet S) (n : ℕ) : 1 ≤ profile S U n :=
  one_le_prod₀ fun _ hp => h.ge (hs _ hp) _

lemma Rising.sub (h : Rising U) (hs : PrimeSet S) (ht : T ⊆ S) (n : ℕ) :
    profile T U n ≤ profile S U n :=
  prod_le_prod_of_subset_of_one_le₀ ht (fun _ hp => (h.pos (hs _ (ht hp)) _).le)
    (fun _ hp _ => h.ge (hs _ hp) _)

lemma Under.pos (ha : Under A U) (hs : PrimeSet S) (n : ℕ) : 0 ≤ profile S A n :=
  prod_nonneg fun _ hp => ha.nn _ (hs _ hp) _

lemma Under.bound (ha : Under A U) (hs : PrimeSet S) (n : ℕ) :
    profile S A n ≤ profile S U n :=
  prod_le_prod₀ (fun _ hp => ha.nn _ (hs _ hp) _) (fun _ hp => ha.le _ (hs _ hp) _)

lemma Under.diff (ha : Under A U) (hu : Rising U) (hp : p.Prime) (j : ℕ) :
    |difference A p j| ≤ U p j := by
  cases j with
  | zero =>
    rw [difference,abs_of_nonneg (ha.nn _ hp _)]
    exact ha.le _ hp _
  | succ j =>
    rw [difference,abs_le]
    have h₁ := (ha.le _ hp j).trans (hu.mono p hp (Nat.le_succ j))
    exact ⟨by linarith only [h₁,ha.nn _ hp (j+1)],by linarith only [ha.le _ hp (j+1),ha.nn _ hp j]⟩

lemma Under.coeff (ha : Under A U) (hu : Rising U) (hs : PrimeSet S) (d : ℕ) :
    |profile S (difference A) d| ≤ profile S U d := by
  rw [profile,Finset.abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun p hp => ha.diff hu (hs p hp) _)

lemma Under.truncate (ha : Under A U) (hu : Rising U) (hs : PrimeSet S) (hn : 0 < n) :
    (∑ d ∈ divisors S n, |profile S (difference A) d|) ≤ profile S (pad U 1) n := by
  refine (sum_le_sum fun d _ => ha.coeff hu hs d).trans ?_
  rw [divisors_eq hs hn,euler hs,profile]
  refine prod_le_prod₀ (fun p hp => sum_nonneg fun _ _ => (hu.pos (hs p hp) _).le)
    (fun p hp => ?_)
  have h := sum_le_card_nsmul _ (U p) (U p (n.factorization p))
    (fun j hj => hu.mono p (hs _ hp) (Nat.le_of_lt_succ (mem_range.mp hj)))
  simpa only [card_range,nsmul_eq_mul,Nat.cast_succ,Nat.cast_add,Nat.cast_one,pad,poly,pow_one] using h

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

def prodAt (A : ℕ → ℕ → ℝ) (n : ℕ) := profile n.primeFactors A n

lemma factors_prime (n : ℕ) : PrimeSet n.primeFactors := fun _ hp => (Nat.mem_primeFactors.mp hp).1

lemma prodAt_eq (ha : ∀ p, p.Prime → A p 0 = 1) (hs : PrimeSet S)
    (hn : n.primeFactors ⊆ S) : prodAt A n = profile S A n := by
  refine prod_subset hn fun p hp h => ?_
  have h₁ : n.factorization p = 0 := by
    by_contra h'
    exact h (by rwa [← Nat.support_factorization,Finsupp.mem_support_iff])
  rw [h₁,ha p (hs _ hp)]

lemma prodAt_large (ha : ∀ p, p.Prime → A p 0 = 1) (hn : n ≤ H) :
    prodAt A n = profile (primes H) A n :=
  prodAt_eq ha (primeSet_primes H) (cover (Nat.cast_le.mpr hn))

lemma Rising.one_le (h : Rising A) (n : ℕ) : 1 ≤ prodAt A n :=
  h.profile_ge (factors_prime n) n

lemma Rising.le_prodAt (h : Rising A) (hs : PrimeSet S) (n : ℕ) :
    profile S A n ≤ prodAt A n := by
  have hh : PrimeSet (S ∪ n.primeFactors) := fun p hp =>
    (mem_union.mp hp).elim (hs p) (factors_prime n p)
  rw [prodAt_eq h.one hh subset_union_right]
  exact h.sub hh subset_union_left _

lemma short_full (H : ℕ) : short (primes H) H = Icc 1 H := by
  ext d
  rw [short_mem (Nat.cast_nonneg H),mem_Icc,Nat.cast_le]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,cover (Nat.cast_le.mpr h.2)⟩,h.2⟩⟩

lemma Tame.free (ha : Tame A) : Tame (priced 1 A) := by
  rwa [show priced 1 A = A by funext p j;simp [priced]]

lemma natural_zoom : Zoom (fun H : ℕ => (H:ℝ)) :=
  ⟨tendsto_natCast_atTop_atTop,Eventually.of_forall fun _ => le_rfl⟩

lemma Tame.total (ha : Tame A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ H : ℕ in atTop,
      ∑ n ∈ Icc 1 H, |prodAt A n| ≤ H*log H ^ K := by
  obtain ⟨K,hK,h⟩ := natural_zoom.rankin ha.free zero_le_one
  refine ⟨K,hK,?_⟩
  filter_upwards [h,natural_zoom.slope one_pos] with H hh ht
  have hx := (hh _ (Subset.refl _)).l1 le_rfl ht.1.le (Nat.cast_nonneg H)
  rw [short_full,mul_comm] at hx
  exact (le_of_eq (sum_congr rfl fun n hn => congrArg abs
    (prodAt_large ha.one (mem_Icc.mp hn).2))).trans hx

lemma prodAt_raise (A : ℕ → ℕ → ℝ) (E : ℝ) (n : ℕ) :
    |prodAt (raiseAbs A E) n| = |prodAt A n| ^ E := by
  simp only [prodAt,raiseAbs,profile,Finset.abs_prod,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.finsetProd_rpow _ _ (fun _ _ => abs_nonneg _) E

def Moment (W : ℕ → ℝ) (E : ℝ) :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ H : ℕ in atTop,
    ∑ n ∈ Icc 1 H, W n ^ E ≤ H*log H ^ K

lemma Rising.moment (h : Rising U) : ∃ J : ℕ, 0 < J ∧ Moment (prodAt U) (bump J) := by
  obtain ⟨J,hJ,h'⟩ := h.toTame.bump
  obtain ⟨K,hK,h⟩ := h'.total
  refine ⟨J,hJ,K,hK,?_⟩
  filter_upwards [h] with H hh
  have hab (n : ℕ) := abs_of_nonneg (zero_le_one.trans (‹Rising U›.one_le n))
  simpa only [prodAt_raise,hab] using hh

lemma poly_moment (J M : ℕ) : Moment (prodAt (poly J)) (M:ℝ) := by
  obtain ⟨K,hK,h⟩ := (poly_tame (J*M)).total
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with H hh
  refine (le_of_eq (sum_congr rfl fun n hn => ?_)).trans hh
  rw [abs_of_nonneg (zero_le_one.trans ((poly_envelope (J*M)).one_le n))]
  simp only [Real.rpow_natCast,prodAt,profile,poly,pow_mul,prod_pow]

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

def hop (h : ℤ) (n : ℕ) := ((n:ℤ)+h).toNat

def link (h : ℤ) (H : ℕ) := (Icc 1 H).filter fun n => hop h n ∈ Icc 1 H

lemma link_mem : n ∈ link h H ↔ (1 ≤ n ∧ n ≤ H) ∧ 1 ≤ hop h n ∧ hop h n ≤ H := by
  rw [link,mem_filter,mem_Icc,mem_Icc]

lemma link_left (h : ℤ) (H : ℕ) : link h H ⊆ Icc 1 H := filter_subset _ _

lemma link_right (hn : n ∈ link h H) : hop h n ∈ Icc 1 H := (mem_filter.mp hn).2

lemma link_eq (hn : n ∈ link h H) : (hop h n:ℤ) = n+h := by
  have := (link_mem.mp hn).2.1
  unfold hop at *
  omega

lemma link_inj (h : ℤ) (H : ℕ) : Set.InjOn (hop h) ↑(link h H) := by
  intro m hm n hn hmn
  have hm' := link_eq (show m ∈ link h H from hm)
  rw [hmn,link_eq (show n ∈ link h H from hn)] at hm'
  omega

lemma link_sub {X : ℕ} (hx : X+h.natAbs ≤ H) : Shift.indices h X ⊆ link h H := by
  intro n hn
  rw [Shift.indices,mem_filter,mem_Icc] at hn
  rw [link_mem]
  unfold hop
  omega

lemma link_symm (hn : n ∈ link h H) : hop (-h) (hop h n) = n := by
  rw [hop,link_eq hn]
  omega

lemma link_image (hs : S ⊆ link h H) : S.image (hop h) ⊆ Icc 1 H := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact link_right (hs hx)

lemma link_sum (hs : S ⊆ link h H) (W : ℕ → ℝ) (hw : ∀ n, 0 ≤ W n) :
    ∑ n ∈ S, W (hop h n) ≤ ∑ n ∈ Icc 1 H, W n := by
  rw [← sum_image ((link_inj h H).mono (show (S:Set ℕ) ⊆ ↑(link h H) from hs))]
  exact sum_le_sum_of_subset_of_nonneg (link_image hs) (fun n _ _ => hw n)

lemma link_count (h : ℤ) (H : ℕ) (S : Finset ℕ) :
    ((link h H).filter fun n => hop h n ∈ S).card ≤ S.card :=
  card_le_card_of_injOn (hop h) (fun _ hn => (mem_filter.mp hn).2)
    ((link_inj _ _).mono (fun _ hn => (mem_filter.mp hn).1))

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

def rate (H : ℕ) (E : ℝ) := (H:ℝ) * log H ^ E

lemma log_nn (H : ℕ) : 0 ≤ log H := by
  rcases H.eq_zero_or_pos with rfl|h
  · simp
  exact Real.log_nonneg (by exact_mod_cast h)

lemma rate_nn (H : ℕ) (E : ℝ) : 0 ≤ rate H E :=
  mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (log_nn H) _)

lemma rate_mono (hl : 1 ≤ log H) (he : E ≤ D) : rate H E ≤ rate H D :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl he) (Nat.cast_nonneg _)

lemma rate_compare (C : ℝ) (he : E < D) :
    ∀ᶠ H : ℕ in atTop, C * rate H E ≤ rate H D := by
  filter_upwards [compare_power C he] with H hh
  unfold rate
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)

lemma rate_mul (hl : 0 < log H) (E B : ℝ) :
    rate H E * log H ^ B = rate H (E+B) := by rw [rate,rate,mul_assoc,Real.rpow_add hl]

lemma rate_div (hl : 0 < log H) (E B : ℝ) :
    rate H E / log H ^ B = rate H (E-B) := by rw [rate,rate,mul_div_assoc,Real.rpow_sub hl]

lemma rate_mul_nat (hl : 0 < log H) (E B : ℝ) (J : ℕ) :
    rate H E * (log H ^ B)^J = rate H (E+B*J) := by
  rw [← Real.rpow_mul_natCast hl.le,rate_mul hl]

lemma rate_le (E : ℝ) (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, log H ^ E ≤ (H:ℝ)^δ := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (isLittleO_log_rpow_rpow_atTop E hd).eventuallyLE] with H hH
  simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (log_nn H) _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hH

lemma absorb_rate (C : ℝ) (E : ℝ) (hδ : δ < 1) :
    ∀ᶠ H : ℕ in atTop, C*(H:ℝ)^δ ≤ rate H E := by
  have hh : 0 < (1-δ)/2 := by linarith
  filter_upwards [rate_le (-E) hh,((tendsto_rpow_atTop hh).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop C,logs.eventually_gt_atTop 0,
    eventually_gt_atTop 0] with H h₁ h₂ hl hH
  have hp : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
  change C ≤ (H:ℝ)^((1-δ)/2) at h₂
  rw [rate,← div_inv_eq_mul (H:ℝ),← Real.rpow_neg hl.le,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (H:ℝ)^((1-δ)/2)*(H:ℝ)^δ*(H:ℝ)^((1-δ)/2) := by gcongr
    _ = _ := by rw [← Real.rpow_add hp,← Real.rpow_add hp,
      show (1-δ)/2+δ+(1-δ)/2=1 by ring,Real.rpow_one]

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

lemma bump_eq (hx : 0 ≤ X) (hJ : 0 < J) :
    X ^ bump J = X * X ^ ((J:ℝ)⁻¹) := by
  rcases hx.eq_or_lt with rfl|h
  · rw [Real.zero_rpow (zero_lt_one.trans (bump_gt hJ)).ne',zero_mul]
  rw [bump,Real.rpow_add h,Real.rpow_one]

lemma young_one (hJ : 0 < J) (hx : 0 ≤ X) (hy : 0 ≤ Y) (ht : 0 < t)
    (h : (t*Y)^J ≤ X) : X*Y ≤ X ^ bump J / t := by
  have hh := Real.rpow_le_rpow (pow_nonneg (mul_nonneg ht.le hy) _) h
    (show 0 ≤ (J:ℝ)⁻¹ by positivity)
  rw [Real.pow_rpow_inv_natCast (by positivity) hJ.ne'] at hh
  rw [bump_eq hx hJ,le_div_iff₀ ht,mul_assoc,mul_comm Y]
  exact mul_le_mul_of_nonneg_left hh hx

lemma young_two (h : X ≤ (t*Y)^J) (ht : 0 < t) (hy : t ≤ Y) :
    X*Y ≤ Y^(2*J+2) / t := by
  have hy' := ht.trans_le hy
  rw [le_div_iff₀ ht]
  calc
    _ ≤ (Y*Y)^J*Y*Y := by gcongr;exact h.trans (by gcongr)
    _ = _ := by rw [← sq,← pow_mul,← pow_succ,← pow_succ]

lemma young (hJ : 0 < J) (hx : 0 ≤ X) (hy : 0 ≤ Y) (ht : 0 < t) :
    X*Y ≤ X^bump J/t + Y^((2*J+2:ℕ):ℝ)/t + t^(2*J+1) := by
  rw [Real.rpow_natCast]
  rcases le_total ((t*Y)^J) X with h|h
  · exact (young_one hJ hx hy ht h).trans (by
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  rcases le_total t Y with he|he
  · exact (young_two h ht he).trans
      ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  calc
    _ ≤ (t*t)^J*t := by gcongr;exact h.trans (by gcongr)
    _ = _ := by rw [← sq,← pow_mul,← pow_succ]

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

def Sparse (F : ℕ → Finset ℕ) := ∀ E : ℝ, ∀ᶠ H : ℕ in atTop, ((F H).card:ℝ) ≤ rate H E

def Light (W V : ℕ → ℝ) :=
  ∀ E : ℝ, ∃ D : ℝ, ∀ᶠ H : ℕ in atTop, ∀ h : ℤ, ∀ S : Finset ℕ, S ⊆ link h H →
    (S.card:ℝ) ≤ rate H D → ∑ n ∈ S, W n * V (hop h n) ≤ rate H E

lemma Young_bound (hJ : 0 < J) (hw : ∀ n, 0 ≤ W n) (hv : ∀ n, 0 ≤ V n)
    (hs : S ⊆ link h H) (ht : 0 < t) :
    ∑ n ∈ S, W n * V (hop h n) ≤
      (∑ n ∈ Icc 1 H, W n ^ bump J)/t +
      (∑ n ∈ Icc 1 H, V n ^ ((2*J+2:ℕ):ℝ))/t + S.card * t^(2*J+1) := by
  refine (sum_le_sum fun n (_ : n ∈ S) => young hJ (hw n) (hv (hop h n)) ht).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div,← sum_div]
  exact add_le_add (add_le_add (div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (hs.trans (link_left _ _))
      (fun n _ _ => Real.rpow_nonneg (hw n) _)) ht.le)
    (div_le_div_of_nonneg_right (link_sum hs (fun n => V n ^ ((2*J+2:ℕ):ℝ))
      (fun n => Real.rpow_nonneg (hv n) _)) ht.le)) le_rfl

lemma light (hJ : 0 < J) (hw : ∀ n, 0 ≤ W n) (hv : ∀ n, 0 ≤ V n)
    (h₁ : Moment W (bump J)) (h₂ : Moment V ((2*J+2:ℕ):ℝ)) : Light W V := by
  obtain ⟨C,hC,h₁⟩ := h₁
  obtain ⟨B,hB,h₂⟩ := h₂
  intro E
  let K := B+C-E+1
  let D := E-1-K*(↑(2*J+1:ℕ):ℝ)
  refine ⟨D,?_⟩
  filter_upwards [h₁,h₂,logs.eventually_ge_atTop 1,
    rate_compare 3 (show E-1 < E by linarith)] with H h₁ h₂ hl hh h S hs hS
  have hl' := zero_lt_one.trans_le hl
  have ht : 0 < log H ^ K := by positivity
  refine (Young_bound hJ hw hv hs ht).trans (le_trans ?_ hh)
  have hp := div_le_div_of_nonneg_right h₁ ht.le
  have hq := div_le_div_of_nonneg_right h₂ ht.le
  change _ ≤ rate H C / log H ^ K at hp
  change _ ≤ rate H B / log H ^ K at hq
  rw [rate_div hl'] at hp hq
  have hr := mul_le_mul_of_nonneg_right hS (pow_nonneg ht.le (2*J+1))
  rw [rate_mul_nat hl',show D+K*↑(2*J+1:ℕ) = E-1 by unfold D;ring] at hr
  have h₃ := hp.trans (rate_mono hl (show C-K ≤ E-1 by unfold K;linarith))
  have h₄ := hq.trans (rate_mono hl (show B-K ≤ E-1 by unfold K;linarith))
  exact (add_le_add (add_le_add h₃ h₄) hr).trans_eq (by ring)

lemma Rising.light (hu : Rising U) (M : ℕ) : Light (prodAt U) (prodAt (poly M)) := by
  obtain ⟨J,hJ,h⟩ := hu.moment
  exact OGP.Model.light hJ (fun n => zero_le_one.trans (hu.one_le n))
    (fun n => zero_le_one.trans ((poly_envelope M).one_le n)) h (poly_moment _ _)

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

variable {F₁ F₂ : ℕ → Finset ℕ}

lemma Sparse.reduce (h : Sparse F₁) (hs : ∀ᶠ H in atTop, F₂ H ⊆ F₁ H) : Sparse F₂ := by
  intro E
  filter_upwards [h E,hs] with H hh ht
  exact (Nat.cast_le.mpr (card_le_card ht)).trans hh

lemma Sparse.union (h₁ : Sparse F₁) (h₂ : Sparse F₂) :
    Sparse (fun H => F₁ H ∪ F₂ H) := by
  intro E
  filter_upwards [h₁ (E-1),h₂ (E-1),rate_compare 2 (show E-1 < E by linarith)]
    with H h₁ h₂ hh
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  exact (add_le_add h₁ h₂).trans ((two_mul _).symm.le.trans hh)

def shiftedSet (h : ℤ) (F : ℕ → Finset ℕ) (H : ℕ) :=
  (link h H).filter fun n => hop h n ∈ F H

lemma Sparse.shift (h₁ : Sparse F₁) (h : ℤ) : Sparse (shiftedSet h F₁) := by
  intro E
  filter_upwards [h₁ E] with H hH
  exact (Nat.cast_le.mpr (link_count h H (F₁ H))).trans hH

lemma Light.sparse (g : Light W V) (hF : Sparse F₁) (E : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ h : ℤ, ∀ S : Finset ℕ, S ⊆ link h H → S ⊆ F₁ H →
      ∑ n ∈ S, W n * V (hop h n) ≤ rate H E := by
  obtain ⟨D,h⟩ := g E
  filter_upwards [hF D,h] with H hh hH h S hs hs'
  exact hH _ _ hs ((Nat.cast_le.mpr (card_le_card hs')).trans hh)

def spikes (W : ℕ → ℝ) (K : ℝ) (H : ℕ) :=
  (Icc 1 H).filter fun n => log H ^ K < W n

lemma Tame.large_count (h : Tame A) (E : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ H : ℕ in atTop,
    ((spikes (prodAt A) K H).card:ℝ) ≤ rate H E := by
  obtain ⟨C,hC,h⟩ := h.total
  let K := C + |E| + 1
  refine ⟨K,by unfold K;positivity,?_⟩
  filter_upwards [h,logs.eventually_ge_atTop 1] with H hh hl
  have hl' := zero_lt_one.trans_le hl
  have ha : ((spikes (prodAt A) K H).card:ℝ) * log H ^ K ≤ rate H C := by
    rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum (fun n hn => (mem_filter.mp hn).2.le.trans (le_abs_self _))).trans
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans hh)
  apply le_of_mul_le_mul_right _ (show 0 < log H ^ K by positivity)
  rw [rate_mul hl']
  exact ha.trans (rate_mono hl (show C ≤ E+K by unfold K;linarith [neg_le_abs E]))

end OGP.Model
end
end
