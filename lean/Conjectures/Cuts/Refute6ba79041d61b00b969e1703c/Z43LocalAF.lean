import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z42Rounded

section PartLocalAF
noncomputable section
namespace Shape
open Finset BH04
open scoped Classical

def Agree (N : ℕ) (f g : AF) := ∀ i ≤ N, f i = g i
variable {m n N M : ℕ} {f g u v : AF} {s t : Finset ℕ}

namespace Agree
lemma refl (N : ℕ) (f : AF) : Agree N f f := fun _ _ => rfl
lemma symm (h : Agree N f g) : Agree N g f := fun _ hi => (h _ hi).symm
lemma trans (h : Agree N f g) (k : Agree N g u) : Agree N f u :=
  fun i hi => (h i hi).trans (k i hi)
lemma mono (h : Agree N f g) (hle : M ≤ N) : Agree M f g := fun i hi => h i (hi.trans hle)
lemma mul (h : Agree N f g) (k : Agree N u v) : Agree N (f*u) (g*v) := by
  intro n hn
  rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨he,hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have ha : p.1 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) ⟨_,he.symm⟩
  have hb : p.2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) ⟨_,he.symm.trans (mul_comm ..)⟩
  rw [h _ (ha.trans hn),k _ (hb.trans hn)]
lemma prod {ι : Type} (s : Finset ι) (p q : ι → AF) (h : ∀ i ∈ s, Agree N (p i) (q i)) :
    Agree N (∏ i ∈ s, p i) (∏ i ∈ s, q i) := by
  induction s using Finset.induction_on with
  | empty => simp [Agree]
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))
lemma scan (h : Agree N f g) (b : Bool) (hn : n ≤ N) : scanAF b f n = scanAF b g n :=
  sum_congr rfl fun i hi => by rw [h _ ((mem_Icc.mp hi).2.trans hn)]
end Agree

lemma mu_far (hn : N < n) : Agree N (muAF n) 1 := by
  intro i hi
  by_cases he : i = 0
  · simp [he]
  rw [muAF_apply _ _ he,ArithmeticFunction.one_apply,ite_eq_right (hi.trans_lt hn).ne]
lemma geo_far (hn : N < n) (hh : 2 ≤ n) : Agree N (geoAF n) 1 := by
  have he := (mu_far hn).mul (Agree.refl N (geoAF n))
  rw [muAF_mul_geoAF hh,one_mul] at he
  exact he.symm
lemma change_far (hn : N < n) (hh : 2 ≤ n) : Agree N (changeAF n) 1 := by
  rw [changeAF];split
  · exact mu_far hn
  · exact geo_far hn hh

lemma changes_subset (hs : s ⊆ t) (ht : ∀ i ∈ t, 2 ≤ i) (he : ∀ i ∈ t, i ≤ N → i ∈ s) :
    Agree N (changes t) (changes s) := by
  have hd : Agree N (changes (t \ s)) 1 := by
    have hh := Agree.prod (t \ s) changeAF (fun _ => 1) (N:=N)
      (fun i hi => change_far (lt_of_not_ge fun hl => (mem_sdiff.mp hi).2 (he _ (mem_sdiff.mp hi).1 hl))
        (ht _ (mem_sdiff.mp hi).1))
    simpa only [changes,prod_const_one] using hh
  have hh := hd.mul (Agree.refl _ (changes s))
  rw [one_mul,changes,changes,prod_sdiff hs] at hh
  exact hh

def sectionAt (R : ℕ → Bool) (N : ℕ) := (Icc 2 N).filter fun n => R n = true
lemma mem_section {R : ℕ → Bool} : n ∈ sectionAt R N ↔ 2 ≤ n ∧ n ≤ N ∧ R n = true := by
  simp [sectionAt,and_assoc]
lemma section_stable (R : ℕ → Bool) (hm : m ≤ N) :
    Agree m (changes (sectionAt R N)) (changes (sectionAt R m)) := by
  apply changes_subset
  · intro i hi
    obtain ⟨h1,h2,h3⟩ := mem_section.mp hi
    exact mem_section.mpr ⟨h1,h2.trans hm,h3⟩
  · exact fun i hi => (mem_section.mp hi).1
  · exact fun i hi h => mem_section.mpr ⟨(mem_section.mp hi).1,h,(mem_section.mp hi).2.2⟩

def quotient (R : ℕ → Bool) : AF :=
  ⟨fun n => changes (sectionAt R n) n,by simp⟩
lemma local_quotient (R : ℕ → Bool) (N : ℕ) : Agree N (changes (sectionAt R N)) (quotient R) :=
  fun n hn => section_stable R hn n le_rfl
lemma quotient_one (R : ℕ → Bool) : quotient R 1 = 1 := by
  rw [←local_quotient R 1 1 le_rfl]
  simp [changes,sectionAt]
end Shape
end
end PartLocalAF

section PartInfinite
noncomputable section
namespace Shape
open Finset Filter
open scoped Classical Topology

def tested (C : ℝ) (f : AF) := ∀ b : Bool, ∀ m : ℕ, 1 ≤ m → |scanAF b f m| ≤ C * (m:ℝ)^thetaB
structure Initial (a : Plan) (C : ℝ) (R : ℕ → Bool) : Prop where
  valid : ∀ n, R n = true → eligible n
  forced : ∀ k n, n ∈ marks (a.block k).ω → R n = true
  small : ∀ N, ∑ n ∈ sectionAt R N, shadow n ≤ 1/50
  test : tested C (quotient R)

def FinitePass (a : Plan) (C : ℝ) (B : ℕ) (s : Finset ℕ) :=
  (∀ n ∈ s, eligible n) ∧ a.stock B ⊆ s ∧ (∑ n ∈ s, shadow n) ≤ 1/50 ∧
    ∀ b : Bool, ∀ m : ℕ, 1 ≤ m → m ≤ B+2 → |scanAF b (changes s) m| ≤ C*(m:ℝ)^thetaB

variable {a : Plan} {C : ℝ} {B N : ℕ} {s : Finset ℕ} {R : ℕ → Bool}

lemma FinitePass.slice (h : FinitePass a C B s) (he : ∀ n ≤ N, n ∈ s ↔ R n = true) :
    (∑ n ∈ sectionAt R N, shadow n) ≤ 1/50 ∧ Agree N (changes s) (quotient R) := by
  have hh : sectionAt R N ⊆ s := fun i hi =>
    (he i (mem_section.mp hi).2.1).mpr (mem_section.mp hi).2.2
  have hl (i : ℕ) (hi : i ∈ s) : 2 ≤ i := le_trans (by decide : 2 ≤ 10) (h.1 i hi).1
  exact ⟨(sum_le_sum_of_subset_of_nonneg hh (fun i _ _ => (shadow_pos i).le)).trans h.2.2.1,
    (changes_subset hh hl (fun i hi hu => mem_section.mpr ⟨hl i hi,hu,(he i hu).mp hi⟩)).trans
      (local_quotient R N)⟩

lemma diagonal (s : ℕ → Finset ℕ) :
    ∃ R : ℕ → Bool, ∀ N : ℕ, ∃ B ≥ N, ∀ n ≤ N, n ∈ s B ↔ R n = true := by
  let c : ℕ → ℕ → Bool := fun i n => decide (n ∈ s i)
  obtain ⟨R,u,hu,ht⟩ := CompactSpace.tendsto_subseq c
  have hm (n : ℕ) : ∀ᶠ i in atTop, n ∈ s (u i) ↔ R n = true := by
    have hh := tendsto_pi_nhds.mp ht n
    have hv : ∀ᶠ i in atTop, (c ∘ u) i n = R n :=
      hh.eventually (p:=fun b => b = R n) (by rw [nhds_discrete];simp)
    filter_upwards [hv] with i hi
    rw [←hi];simp [Function.comp,c]
  refine ⟨R,fun N => ?_⟩
  have he := (eventually_all_finset (range (N+1))).mpr (fun n _ => hm n)
  obtain ⟨i,h1,h2⟩ := ((hu.tendsto_atTop.eventually (eventually_ge_atTop N)).and he).exists
  exact ⟨u i,h1,fun n hn => h2 n (mem_range.mpr (Nat.lt_succ_of_le hn))⟩

theorem infinite_pass (h : ∀ B, ∃ s, FinitePass a C B s) :
    ∃ R : ℕ → Bool, Initial a C R := by
  choose s hs using h
  obtain ⟨R,hr⟩ := diagonal s
  refine ⟨R,?_,?_,?_,?_⟩
  · intro n hn
    obtain ⟨B,_,he⟩ := hr n
    exact (hs B).1 n ((he n le_rfl).mpr hn)
  · intro k n hn
    obtain ⟨B,hB,he⟩ := hr (n+k+1)
    exact (he n (by omega)).mp ((hs B).2.1 (a.mem_stock.mpr ⟨k,by omega,hn⟩))
  · intro N
    obtain ⟨B,_,he⟩ := hr N
    exact ((hs B).slice he).1
  · intro b m hm
    obtain ⟨B,hB,he⟩ := hr m
    rw [←((hs B).slice he).2.scan b le_rfl]
    exact (hs B).2.2.2 b m hm (by omega)

theorem Plan.start (a : Plan) (hRH : RiemannHypothesis) :
    ∃ (C : ℝ) (R : ℕ → Bool), 0 < C ∧ Initial a C R := by
  obtain ⟨p,hp,hc⟩ := p_exists
  have hs (B : ℕ) : ∃ s, FinitePass a (finalCost p) B s :=
    a.finite_tests hRH B (by omega : 2 ≤ B+2) hp hc
  obtain ⟨R,hR⟩ := infinite_pass hs
  exact ⟨_,_,finalCost_pos _,hR⟩
end Shape
end
end PartInfinite

section PartMassOne
noncomputable section
namespace Shape
open Finset BH04
open scoped Classical
variable {m n N M : ℕ}

def massOne (M : ℕ) (f : AF) := ∑ i ∈ Icc 1 M, |f i| / i
lemma mass_nn (M : ℕ) (f : AF) : 0 ≤ massOne M f := sum_nonneg fun i _ => by positivity
lemma mass_bound (f : AF) (h : N ≤ M) : massOne N f ≤ massOne M f :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h) (fun i _ _ => by positivity)
lemma mass_unit (M : ℕ) : massOne M 1 ≤ 1 := by
  by_cases hh : 1 ≤ M
  · rw [massOne,sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,hh⟩)]
    · simp
    · intro i _ hi;simp [hi]
  have : M = 0 := by omega
  simp [this,massOne]
lemma mass_add (M : ℕ) (f g : AF) : massOne M (f+g) ≤ massOne M f + massOne M g := by
  rw [massOne,massOne,massOne,←sum_add_distrib]
  exact sum_le_sum fun i _ => by
    rw [add_apply,←add_div];gcongr;exact abs_add_le ..
lemma mass_sub (M : ℕ) (f g : AF) : massOne M (f-g) ≤ massOne M f + massOne M g := by
  rw [massOne,massOne,massOne,←sum_add_distrib]
  exact sum_le_sum fun i _ => by
    rw [←add_div];exact div_le_div_of_nonneg_right (abs_sub ..) (by positivity)
lemma mass_mul (M : ℕ) (f g : AF) : massOne M (f*g) ≤ massOne M f * massOne M g := by
  calc
    _ ≤ ∑ i ∈ Icc 1 M, ∑ p ∈ i.divisorsAntidiagonal, (|f p.1| / p.1) * (|g p.2| / p.2) := by
      refine sum_le_sum fun i _ => ?_
      rw [ArithmeticFunction.mul_apply]
      apply (div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (Nat.cast_nonneg i)).trans
      rw [sum_div]
      exact sum_le_sum fun p hp => le_of_eq (by
        rw [abs_mul,div_mul_div_comm,←Nat.cast_mul,(Nat.mem_divisorsAntidiagonal.mp hp).1])
    _ = ∑ i ∈ Icc 1 M, (|f i| / i) * massOne (M/i) g := by
      rw [anti_switch M (fun i j => (|f i| / i) * (|g j| / j))]
      simp only [massOne,mul_sum]
    _ ≤ _ := by
      conv_rhs => lhs;unfold massOne
      rw [sum_mul]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mass_bound g (Nat.div_le_self ..)) (by positivity)

def stepAF (n : ℕ) : AF := 1-muAF n
lemma step_eq (hn : 2 ≤ n) (i : ℕ) : stepAF n i = if i = n then 1 else 0 := by
  by_cases hi : i = 0
  · subst i;simp [show 0 ≠ n by omega]
  change (1:AF) i - muAF n i = _
  rw [ArithmeticFunction.one_apply,muAF_apply n i hi]
  split_ifs <;> norm_num <;> omega

lemma mass_step (hn : 2 ≤ n) (M : ℕ) : massOne M (stepAF n) ≤ 1/n := by
  simp only [massOne,step_eq hn]
  by_cases hh : n ∈ Icc 1 M
  · rw [sum_eq_single_of_mem n hh]
    · simp
    · intro i _ hi;simp [hi]
  rw [sum_eq_zero fun i hi => by simp [show i ≠ n by rintro rfl;contradiction]]
  positivity

lemma geo_rec (hn : 2 ≤ n) : geoAF n = 1+stepAF n * geoAF n := by
  rw [stepAF,sub_mul,one_mul,muAF_mul_geoAF hn,add_sub_cancel]
lemma mass_geo (hn : 2 ≤ n) (M : ℕ) :
    massOne M (geoAF n) ≤ 1+2*(1/n:ℝ) := by
  have hh : massOne M (geoAF n) ≤ 1 + (1/n:ℝ)*massOne M (geoAF n) := by
    conv_lhs => rw [geo_rec hn]
    exact (mass_add M _ _).trans (add_le_add (mass_unit M) ((mass_mul M _ _).trans
      (mul_le_mul_of_nonneg_right (mass_step hn M) (mass_nn ..))))
  have hu : (1/n:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  have h2 : massOne M (geoAF n) ≤ 2 := by
    linarith [mul_le_mul_of_nonneg_right hu (mass_nn M (geoAF n))]
  linarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (1/n:ℝ))]
end Shape
end
end PartMassOne

section PartLightMass
noncomputable section
namespace Shape
open Finset BH04 Filter
open scoped Classical Topology
variable {n N M : ℕ} {a : Plan} {C : ℝ} {R : ℕ → Bool} {f : AF}

lemma shadow_ge (hn : 2 ≤ n) : (1:ℝ)/n ≤ shadow n := by
  have he : (1:ℝ)/n = Real.exp (-Real.log n) := by rw [Real.exp_neg,Real.exp_log (by positivity),one_div]
  rw [shadow,he]
  exact Real.exp_le_exp.mpr (by linarith [Real.log_natCast_nonneg n])
lemma mass_change (hn : 2 ≤ n) (M : ℕ) :
    massOne M (changeAF n) ≤ Real.exp (2 * shadow n) := by
  apply le_trans _ (Real.add_one_le_exp _)
  rw [changeAF];split
  · have he : muAF n = 1-stepAF n := by rw [stepAF,sub_sub_cancel]
    rw [he]
    exact (mass_sub M _ _).trans (by linarith [mass_unit M,mass_step hn M,shadow_ge hn,shadow_pos n])
  · exact (mass_geo hn M).trans (by linarith [shadow_ge hn])

lemma mass_product (M : ℕ) (s : Finset ℕ) (hs : ∀ n ∈ s, 2 ≤ n) :
    massOne M (changes s) ≤ Real.exp (2 * ∑ n ∈ s, shadow n) := by
  induction s using Finset.induction_on with
  | empty => simpa [changes] using mass_unit M
  | @insert i s hi ih =>
    rw [show changes (insert i s) = changeAF i * changes s from prod_insert hi,sum_insert hi,
      mul_add,Real.exp_add]
    exact (mass_mul M _ _).trans (mul_le_mul (mass_change (hs i (mem_insert_self ..)) M)
      (ih fun n hn => hs n (mem_insert_of_mem hn)) (mass_nn ..) (Real.exp_pos _).le)

lemma Initial.small_one (h : Initial a C R) (M : ℕ) :
    massOne M (quotient R) ≤ 1.1 := by
  have hh : massOne M (quotient R) = massOne M (changes (sectionAt R M)) :=
    sum_congr rfl fun n hn => by rw [local_quotient R M n (mem_Icc.mp hn).2]
  rw [hh]
  apply (mass_product M _ (fun n hn => (mem_section.mp hn).1)).trans
  apply (Real.exp_le_exp.mpr (show 2 * ∑ n ∈ sectionAt R M, shadow n ≤ 0.04 by
    linarith [h.small M])).trans
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

lemma summable_mass_one (h : ∀ M, massOne M f ≤ 1.1) :
    Summable (fun i : ℕ => |f i| / i) := by
  apply summable_of_sum_range_le (c:=1.1) (fun i => by positivity)
  intro n
  cases n with
  | zero => norm_num
  | succ n =>
    have he : range (n+1) = insert 0 (Icc 1 n) := by ext i;simp;omega
    rw [he,sum_insert (by simp),Nat.cast_zero,div_zero,zero_add]
    exact h n

lemma Initial.summable (h : Initial a C R) : Summable (fun i : ℕ => |quotient R i| / i) :=
  summable_mass_one h.small_one
end Shape
end
end PartLightMass
