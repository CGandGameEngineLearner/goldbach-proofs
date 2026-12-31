import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.RowSpaces

/-! Binomial support and the adjacent pairs of supported powers. -/

namespace PaleyDigits

open Finset

/-- The exponent set of the nonzero binomial coefficients. -/
def J (p d : ℕ) : Finset ℕ := (range (d+1)).filter (fun i ↦ ¬ p ∣ d.choose i)

/-- Every pair of adjacent supported powers is retained, including carries. -/
def I (p d : ℕ) : Finset ℕ := (J p d).filter (fun i ↦ i+1 ∈ J p d)

variable {p d i e j a m : ℕ}

lemma J_le (h : i ∈ J p d) : i ≤ d := by
  exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1)

lemma mem_I : i ∈ I p d ↔ i ∈ J p d ∧ i+1 ∈ J p d := mem_filter

lemma mem_J : i ∈ J p d ↔ ¬ p ∣ d.choose i := by
  refine ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨?_, h⟩⟩
  rw [mem_range]
  by_contra! hn
  exact h (by rw [Nat.choose_eq_zero_of_lt (by omega)]; exact dvd_zero _)

lemma J_compl (h : i ∈ J p d) : d-i ∈ J p d := by
  rw [mem_J, Nat.choose_symm (J_le h)]
  exact mem_J.mp h

section Lucas

variable [Fact p.Prime]

lemma small_choose (ha : a < p) : (¬ p ∣ a.choose i) ↔ i ≤ a := by
  constructor
  · exact fun h ↦ J_le (mem_J.mpr h)
  · intro hi h
    have hf : p ∣ a.factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial hi]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    exact ha.not_ge ((Fact.out : p.Prime).dvd_factorial.mp hf)

lemma J_split : i ∈ J p d ↔ i % p ≤ d % p ∧ i / p ∈ J p (d / p) := by
  have hp : p.Prime := Fact.out
  rw [mem_J, mem_J,
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := d)
      (k := i)).dvd_iff (dvd_refl p), hp.dvd_mul, not_or,
    small_choose (Nat.mod_lt _ hp.pos)]

lemma J_block (ha : a < p) :
    i ∈ J p (a+p*m) ↔ i % p ≤ a ∧ i / p ∈ J p m := by
  have h : 0 < p := (Fact.out : p.Prime).pos
  rw [J_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ h,
    Nat.div_eq_of_lt ha, zero_add]

lemma J_card_block (ha : a < p) :
    (J p (a+p*m)).card = (a+1)*(J p m).card := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [← card_range (a+1), ← card_product]
  refine card_bij' (fun i _ ↦ (i % p, i / p)) (fun uv _ ↦ uv.1 + p * uv.2)
    (fun i hi ↦ ?_) (fun uv huv ↦ ?_) (fun i _ ↦ Nat.mod_add_div i p) (fun uv huv ↦ ?_)
  · obtain ⟨h1,h2⟩ := (J_block ha).mp hi
    exact mem_product.mpr ⟨mem_range.mpr (by omega), h2⟩
  · obtain ⟨h1,h2⟩ := mem_product.mp huv
    have hu : uv.1 ≤ a := Nat.le_of_lt_succ (mem_range.mp h1)
    rw [J_block ha, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hp,
      Nat.mod_eq_of_lt (hu.trans_lt ha), Nat.div_eq_of_lt (hu.trans_lt ha), zero_add]
    exact ⟨hu,h2⟩
  · have hu : uv.1 ≤ a := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp huv).1)
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hp,
      Nat.mod_eq_of_lt (hu.trans_lt ha), Nat.div_eq_of_lt (hu.trans_lt ha), zero_add]

lemma J_div (h : i ∈ J p d) (j : ℕ) : i / p^j ∈ J p (d / p^j) := by
  induction j with
  | zero => simpa using h
  | succ j ih => simpa only [Nat.div_div_eq_div_mul, pow_succ] using (J_split.mp ih).2

lemma J_mod_pow_le (h : i ∈ J p d) (j : ℕ) : i % p^j ≤ d % p^j := by
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    have hsingle := (J_split.mp (J_div h j)).1
    have part : ∀ k, k % p^(j+1) = k % p^j + p^j * (k / p^j % p) := by
      intro k
      rw [pow_succ, ← Nat.mod_mul_right_div_self, ← Nat.mod_mod_of_dvd k
        (show p^j ∣ p^j*p from dvd_mul_right _ _)]
      exact (Nat.mod_add_div _ _).symm
    rw [part i, part d]
    exact Nat.add_le_add ih (Nat.mul_le_mul_left _ hsingle)

lemma twice_half (hp : 3 ≤ p) (e : ℕ) : 2 * ((p^e-1)/2) + 1 = p^e := by
  have hodd : Odd (p^e) := ((Fact.out : p.Prime).odd_of_ne_two (by omega)).pow
  obtain ⟨k,hk⟩ := hodd
  omega

lemma half_step (hp : 3 ≤ p) (e : ℕ) :
    (p^(e+1)-1)/2 = (p-1)/2 + p*((p^e-1)/2) := by
  have hp1 := twice_half hp 1
  rw [pow_one] at hp1
  have h := twice_half hp (e+1)
  rw [pow_succ'] at h
  have h' := congrArg (p * ·) (twice_half hp e)
  rw [pow_succ']
  nlinarith

lemma J_half_card (hp : 3 ≤ p) (e : ℕ) :
    (J p ((p^e-1)/2)).card = ((p+1)/2)^e := by
  induction e with
  | zero =>
    have hn : ¬ p ∣ 1 := (Fact.out : p.Prime).not_dvd_one
    simp [J, Finset.filter_singleton, hn]
  | succ e ih =>
    rw [half_step hp, J_card_block (by omega), ih, pow_succ',
      show (p-1)/2+1=(p+1)/2 by omega]

lemma d_split (hp : 3 ≤ p) (hd : 2*d=p^e+1) (_hj : 1 ≤ j) (hj' : j ≤ e) :
    d = (p^j+1)/2 + p^j*((p^(e-j)-1)/2) := by
  have hodd : 2*((p^j+1)/2)=p^j+1 := by
    have := twice_half hp j
    omega
  have h' := congrArg (p^j * ·) (twice_half hp (e-j))
  have hmul : p^j * p^(e-j) = p^e := by rw [← pow_add, Nat.add_sub_of_le hj']
  nlinarith

lemma d_low (hp : 3 ≤ p) (he : 1 ≤ e) (hd : 2*d=p^e+1) :
    d = (p+1)/2 + p*((p^(e-1)-1)/2) := by
  simpa only [pow_one] using d_split hp hd (le_refl 1) he

lemma J_mod (hp : 3 ≤ p) (he : 1 ≤ e) (hd : 2*d=p^e+1) (hi : i ∈ J p d) :
    i % p ≤ (p+1)/2 := by
  rw [d_low hp he hd, J_block (by omega)] at hi
  exact hi.1

lemma J_high (hp : 3 ≤ p) (hd : 2*d=p^e+1) (hi : i ∈ J p d)
    (hj : 1 ≤ j) (hj' : j ≤ e) : i / p^j ∈ J p ((p^(e-j)-1)/2) := by
  have hq : 3 ≤ p^j := hp.trans (Nat.le_self_pow (by omega) _)
  have v := J_div hi j
  rw [d_split hp hd hj hj', Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt (by omega), zero_add] at v
  exact v

lemma J_div_mod (hp : 3 ≤ p) (_he : 1 ≤ e) (hd : 2*d=p^e+1)
    (hi : i ∈ J p d) (hj : 1 ≤ j) (hj' : j < e) :
    i / p^j % p ≤ (p-1)/2 := by
  have h := J_high hp hd hi hj hj'.le
  rw [show e-j=e-j-1+1 by omega, half_step hp, J_block (by omega)] at h
  exact h.1

lemma J_minus_one_sub_I (hp : 3 ≤ p) (he : 1 ≤ e) (hd : 2*d=p^e+1) :
    J p (d-1) ⊆ I p d := by
  have hdm : d-1 = (p-1)/2 + p*((p^(e-1)-1)/2) := by
    rw [d_low hp he hd]
    omega
  intro i hi
  rw [hdm, J_block (by omega)] at hi
  rw [mem_I, d_low hp he hd, J_block (by omega), J_block (by omega)]
  have heq : i+1 = (i % p+1) + p*(i/p) := by
    have := Nat.mod_add_div i p
    omega
  have hb : i % p + 1 < p := by omega
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hb, zero_add]
  exact ⟨⟨by omega, hi.2⟩, ⟨by omega, hi.2⟩⟩

lemma card_I (hp : 3 ≤ p) (he : 1 ≤ e) (hd : 2*d=p^e+1) :
    ((p+1)/2)^e ≤ (I p d).card := by
  have hdm : d-1 = (p^e-1)/2 := by omega
  have h := card_le_card (J_minus_one_sub_I hp he hd)
  rwa [hdm, J_half_card hp] at h

end Lucas

lemma ternary_digit {t u m : ℕ} (hu : u ≤ 5) (ht : t ∈ J 3 m) :
    u + 9*t ∈ J 3 (5+9*m) := by
  rw [J_split, J_split]
  refine ⟨by omega, by omega, ?_⟩
  rwa [show (u+9*t)/3/3=t by omega, show (5+9*m)/3/3=m by omega]

/-- Five successive adjacent pairs in the first two trits, including the carry. -/
lemma card_I_three (he : 2 ≤ e) (hd : 2*d=3^e+1) :
    5*2^(e-2) ≤ (I 3 d).card := by
  have h := d_split (p := 3) (by omega) hd (j := 2) (by omega) he
  let m := (3^(e-2)-1)/2
  change d = 5 + 9*m at h
  have hc : (J 3 m).card = 2^(e-2) := J_half_card (p := 3) (by omega) (e-2)
  rw [h, ← hc, ← card_range 5, ← card_product]
  refine Finset.card_le_card_of_injOn (fun uv ↦ uv.1 + 9*uv.2) ?_ ?_
  · rintro ⟨u,t⟩ hut
    obtain ⟨hu,ht⟩ := mem_product.mp hut
    have hu5 : u < 5 := mem_range.mp hu
    change u+9*t ∈ I 3 (5+9*m)
    rw [mem_I, show u+9*t+1 = u+1+9*t by omega]
    exact ⟨ternary_digit (by omega) ht, ternary_digit (by omega) ht⟩
  · rintro ⟨u,t⟩ hut ⟨v,s⟩ hvs heq
    have hu : u < 5 := mem_range.mp (mem_product.mp hut).1
    have hv : v < 5 := mem_range.mp (mem_product.mp hvs).1
    change u+9*t = v+9*s at heq
    exact Prod.ext (by change u = v; omega) (by change t = s; omega)

end PaleyDigits

/-! Evaluation of the digit space and transfer across a signed marking. -/

noncomputable section
namespace PaleyDigits

open Polynomial Finset

variable {K : Type*} [Field K] {ι : Type*} {p d k : ℕ}

/-- The polynomial space supported on the exponent set of a binomial power. -/
def W (K : Type*) [Field K] (p d : ℕ) : Submodule K K[X] :=
  { add_mem' := fun hP hQ ↦ Polynomial.support_add.trans (Finset.union_subset hP hQ)
    carrier := {P | P.support ⊆ J p d}
    zero_mem' := by simp
    smul_mem' := fun c P hP ↦ (Polynomial.support_smul c P).trans hP }

lemma mem_W {P : K[X]} : P ∈ W K p d ↔ P.support ⊆ J p d := Iff.rfl

lemma degree_W {P : K[X]} (h : P ∈ W K p d) : P.natDegree ≤ d := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
  by_contra hne
  exact hi.not_ge (J_le ((mem_W.mp h) (mem_support_iff.mpr hne)))

lemma X_pow_mem_W (h : k ∈ J p d) : (X : K[X]) ^ k ∈ W K p d := by
  apply mem_W.mpr
  intro i hi
  by_cases he : i = k
  · exact he.symm ▸ h
  · exact False.elim ((mem_support_iff.mp hi) (by simp [coeff_X_pow, he]))

lemma shift_coeff (t : K) (d k : ℕ) :
    ((X-C t)^d).coeff k = (-t)^(d-k) * (d.choose k : K) := by
  rw [show X-C t = X+C (-t) by simp [sub_eq_add_neg], coeff_X_add_C_pow]

lemma shift_mem_W [CharP K p] (t : K) (d : ℕ) : (X-C t)^d ∈ W K p d := by
  apply mem_W.mpr
  intro i hi
  apply mem_J.mpr
  intro hd
  apply (mem_support_iff.mp hi)
  rw [shift_coeff, (CharP.cast_eq_zero_iff K p _).mpr hd, mul_zero]

/-- Evaluation at the marked abscissae. -/
def atNodes (x : ι → K) : K[X] →ₗ[K] (ι → K) := LinearMap.pi (fun i ↦ leval (x i))

lemma atNodes_apply (x : ι → K) (F : K[X]) (i : ι) : atNodes x F i = F.eval (x i) := rfl

variable [Fintype ι] {x y ε : ι → K}

lemma node_identity (hx : Function.Injective x) (hs : d < Fintype.card ι)
    {P Q : K[X]} (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (h : ∀ i, P.eval (x i) = Q.eval (x i)) : P = Q := by
  refine eq_of_degrees_lt_of_eval_index_eq univ hx.injOn ?_ ?_ (fun i _ ↦ h i)
  · rw [card_univ, Nat.cast_withBot]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (hP.trans_lt hs))
  · rw [card_univ, Nat.cast_withBot]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (hQ.trans_lt hs))

lemma W_injective (hx : Function.Injective x) (hs : d < Fintype.card ι) :
    Set.InjOn (atNodes x) (W K p d : Set K[X]) := by
  intro P hP Q hQ he
  exact node_identity hx hs (degree_W hP) (degree_W hQ) (fun i ↦ congrFun he i)

omit [Fintype ι] in
lemma sign_ne (he : ∀ i, ε i * ε i = 1) (i : ι) : ε i ≠ 0 := by
  intro h
  simpa [h] using he i

/-- The common kernel of the signed difference columns annihilates every
    signed monomial of supported degree. -/
lemma signed_hit [CharP K p] (hy : Function.Injective y) (hs : d < Fintype.card ι)
    (hε : ∀ i, ε i * ε i = 1)
    (hxy : ∀ i j, (x i - x j)^d = ε i * ε j * (y i - y j)^d)
    (hk : k ∈ J p d) :
    (fun i ↦ ε i * y i^k) ∈ (W K p d).map (atNodes x) := by
  classical
  by_contra h
  obtain ⟨f, hf, hV⟩ := Submodule.exists_le_ker_of_notMem h
  let c : ι → K := fun i ↦ f (Pi.single i 1)
  have rep : ∀ u : ι → K, f u = ∑ i, c i * u i := by
    intro u
    have eu : u = ∑ i, u i • (Pi.single i (1 : K) : ι → K) := by
      funext j
      simp [Pi.single_apply]
    conv_lhs => rw [eu]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  let P := ∑ i, C (c i * ε i) * (X-C (y i))^d
  have hP : P.natDegree ≤ d := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (by simp [natDegree_pow])
  have hzero : P = 0 := by
    apply node_identity hy hs hP (by simp)
    intro t
    have hv : f (atNodes x ((X-C (x t))^d)) = 0 :=
      hV (Submodule.mem_map.mpr ⟨_,shift_mem_W _ _,rfl⟩)
    rw [eval_zero, show (0:K) = ε t * (-1)^d * f (atNodes x ((X-C (x t))^d)) by rw [hv,mul_zero]]
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub, rep,
      Finset.mul_sum, atNodes_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hr : (-1 : K)^d * (x i - x t)^d = ε t * ε i * (y t-y i)^d := by
      rw [← mul_pow, neg_one_mul, neg_sub, hxy]
    calc
      _ = c i * ε t * (ε t * ε i * (y t - y i)^d) := by
        rw [show c i * ε t * (ε t * ε i * (y t-y i)^d) =
            c i * ε i * (y t-y i)^d * (ε t * ε t) by ring, hε, mul_one]
      _ = _ := by rw [← hr]; ring
  have hcoef : (-1 : K)^k * (d.choose k : K) * f (fun i ↦ ε i * y i^k) = P.coeff (d-k) := by
    simp only [P, finsetSum_coeff, coeff_C_mul, shift_coeff, Nat.choose_symm (J_le hk),
      Nat.sub_sub_self (J_le hk), rep, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [neg_pow (y i)]
    ring
  have hb : (d.choose k : K) ≠ 0 := fun h0 ↦ mem_J.mp hk ((CharP.cast_eq_zero_iff K p _).mp h0)
  apply hf
  rw [hzero, coeff_zero] at hcoef
  exact (mul_eq_zero.mp hcoef).resolve_left (mul_ne_zero (by simp) hb)

/-- The evaluated digit space is exactly the span of the signed monomials in
    the other coordinate. -/
theorem W_span_signed [CharP K p] (hx : Function.Injective x)
    (hy : Function.Injective y) (hs : d < Fintype.card ι) (hε : ∀ i, ε i * ε i = 1)
    (hxy : ∀ i j, (x i - x j)^d = ε i * ε j * (y i - y j)^d) :
    (W K p d).map (atNodes x) =
      Submodule.span K (Set.range (fun k : J p d ↦ fun i ↦ ε i * y i ^ k.val)) := by
  apply le_antisymm
  · let V := Submodule.span K (Set.range (fun k : J p d ↦ fun i ↦ ε i * y i ^ k.val))
    have hrev : ∀ i j, (y i - y j)^d = ε i * ε j * (x i - x j)^d := by
      intro i j
      rw [hxy, ← mul_assoc, mul_mul_mul_comm (ε i) (ε j), hε, hε, one_mul, one_mul]
    have hsingle : ∀ k ∈ J p d, (fun i ↦ x i ^ (k : ℕ)) ∈ V := by
      intro k hk
      obtain ⟨P,hP,he⟩ := Submodule.mem_map.mp (signed_hit hx hs hε hrev hk)
      have heq : (fun i ↦ x i ^ (k : ℕ)) =
          ∑ j ∈ P.support, P.coeff j • (fun i ↦ ε i * y i ^ j) := by
        funext i
        have he' : P.eval (y i) = ε i * x i^k := congrFun he i
        have h := congrArg (ε i * ·) he'
        change ε i * P.eval (y i) = ε i * (ε i * x i^k) at h
        rw [← mul_assoc, hε, one_mul, eval_eq_sum, Polynomial.sum_def, Finset.mul_sum] at h
        rw [← h, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [heq]
      exact V.sum_mem fun j hj ↦ V.smul_mem _ (Submodule.subset_span
        ⟨⟨j, mem_W.mp hP hj⟩, rfl⟩)
    rintro _ ⟨P,hP,rfl⟩
    have heq : atNodes x P = ∑ j ∈ P.support, P.coeff j • (fun i ↦ x i ^ j) := by
      funext i
      simp only [atNodes_apply, eval_eq_sum, Polynomial.sum_def, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
    rw [heq]
    exact V.sum_mem fun j hj ↦ V.smul_mem _ (hsingle j (mem_W.mp hP hj))
  · apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact signed_hit hy hs hε hxy k.property


omit [Fintype ι] in
/-- Membership by support agrees with the monomial span. -/
theorem W_span_X (K : Type*) [Field K] (p d : ℕ) :
    W K p d = Submodule.span K (Set.range fun k : J p d ↦ (X : K[X]) ^ k.val) := by
  apply le_antisymm
  · intro P hP
    rw [P.as_sum_support_C_mul_X_pow]
    apply Submodule.sum_mem
    intro i hi
    rw [C_mul']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, mem_W.mp hP hi⟩, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact X_pow_mem_W k.property

end PaleyDigits

/-! The independent projections and pointed combinations of a signed marking. -/

noncomputable section
namespace PaleyDigits

open Polynomial Finset

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {p d e : ℕ} {x y ε : ι → K}

/-- Any lifts of distinct signed powers of degrees at most d are independent. -/
lemma interp_indep {κ : Type*} [Fintype κ] {k : κ → ℕ} {A : κ → K[X]}
    (hy : Function.Injective y) (hs : d < Fintype.card ι)
    (hε : ∀ i, ε i * ε i = 1) (hkinj : Function.Injective k)
    (hk : ∀ i, k i ≤ d) (hA : ∀ i z, (A i).eval (x z) = ε z * y z ^ k i) :
    LinearIndependent K A := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let P := ∑ j, C (c j) * X ^ k j
  have hP : P.natDegree ≤ d := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_C_mul_le _ _).trans (by simpa only [natDegree_X_pow] using hk j)
  have hzero : P = 0 := by
    apply node_identity hy hs hP (by simp)
    intro z
    apply mul_left_cancel₀ (sign_ne hε z)
    have hz := congrArg (eval (x z)) hc
    simp only [eval_finsetSum, eval_smul, hA, eval_zero, smul_eq_mul] at hz
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_zero,
      mul_zero, Finset.mul_sum]
    rw [← hz]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcoef : P.coeff (k i) = c i := by
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single_of_mem i (mem_univ _), ite_eq_left rfl]
    intro j _ hj
    exact ite_eq_right (fun he ↦ hj (hkinj he.symm))
  rw [hzero, coeff_zero] at hcoef
  exact hcoef.symm

/-- Adjacent supported exponents lift to pairs whose two projections are
    independent. Each pair has slope y on the marking. -/
theorem exists_pairs [CharP K p] (hy : Function.Injective y)
    (hs : d < Fintype.card ι) (hε : ∀ i, ε i * ε i = 1)
    (hxy : ∀ i j, (x i - x j)^d = ε i * ε j * (y i - y j)^d) :
    ∃ A B : I p d → K[X], (∀ i, (A i).support ⊆ J p d) ∧
      (∀ i, (B i).support ⊆ J p d) ∧ LinearIndependent K A ∧ LinearIndependent K B ∧
      (∀ i z, (A i).eval (x z) = ε z * y z ^ i.val) ∧
      (∀ i z, (B i).eval (x z) = ε z * y z ^ (i.val+1)) ∧
      (∀ i z, (B i).eval (x z) = y z * (A i).eval (x z)) := by
  have hit : ∀ k : J p d, ∃ P : K[X], P.support ⊆ J p d ∧
      ∀ z, P.eval (x z) = ε z * y z ^ k.val := by
    intro k
    obtain ⟨P,hP,he⟩ := Submodule.mem_map.mp (signed_hit hy hs hε hxy k.property)
    exact ⟨P, mem_W.mp hP, fun z ↦ congrFun he z⟩
  choose P hP he using hit
  let A := fun i : I p d ↦ P ⟨i.val, (mem_I.mp i.property).1⟩
  let B := fun i : I p d ↦ P ⟨i.val + 1, (mem_I.mp i.property).2⟩
  have ea : ∀ i z, (A i).eval (x z) = ε z * y z ^ i.val := fun i ↦ he _
  have eb : ∀ i z, (B i).eval (x z) = ε z * y z ^ (i.val+1) := fun i ↦ he _
  refine ⟨A,B,fun _ ↦ hP _,fun _ ↦ hP _,?_,?_,ea,eb,?_⟩
  · exact interp_indep hy hs hε (k := fun i : I p d ↦ i.val) Subtype.val_injective
      (fun i ↦ J_le (mem_I.mp i.property).1) ea
  · exact interp_indep hy hs hε (k := fun i : I p d ↦ i.val+1)
      (fun i j hij ↦ Subtype.ext (Nat.succ.inj hij))
      (fun i ↦ J_le (mem_I.mp i.property).2) eb
  · intro i z
    rw [ea,eb,pow_succ]
    ring


/-- Evaluate a polynomial by summing over any finite superset of its support. -/
lemma eval_superset {P : K[X]} {s : Finset ℕ} (h : P.support ⊆ s) (a : K) :
    P.eval a = ∑ i : s, P.coeff i.val * a ^ i.val := by
  rw [Finset.sum_coe_sort s (fun j ↦ P.coeff j * a ^ j), eval_eq_sum, Polynomial.sum_def]
  apply Finset.sum_subset h
  intro i _ hi
  rw [notMem_support_iff.mp hi, zero_mul]

variable [CharP K p] [Fact p.Prime] {A B : I p d → K[X]}

/-- The distinguished combination associated with each marked point belongs
    to the pair span, with the same coefficients in both projections. -/
theorem pointed_pair (hp : 3 ≤ p) (he : 1 ≤ e) (hd : 2*d = p^e + 1)
    (hx : Function.Injective x) (hs : d < Fintype.card ι)
    (hxy : ∀ i j, (x i - x j)^d = ε i * ε j * (y i - y j)^d)
    (hA : ∀ i, (A i).support ⊆ J p d) (hB : ∀ i, (B i).support ⊆ J p d)
    (ha : ∀ i z, (A i).eval (x z) = ε z * y z ^ i.val)
    (hab : ∀ i z, (B i).eval (x z) = y z * (A i).eval (x z))
    (t : ι) :
    ∃ (L : K[X]) (c : I p d → K), L.support ⊆ J p d ∧
      (∀ z, L.eval (x z) = ε z * ε t * (y z - y t)^(d-1)) ∧
      (∑ i, c i • A i) = L ∧ (∑ i, c i • B i) = C (y t) * L + (X-C (x t))^d := by
  let T := (X - C (y t))^(d-1)
  have hT : T.support ⊆ I p d :=
    (mem_W.mp (shift_mem_W (p := p) (y t) (d-1))).trans (J_minus_one_sub_I hp he hd)
  let c := fun i : I p d ↦ ε t * T.coeff i.val
  let L := ∑ i, c i • A i
  have hL : L ∈ W K p d := (W K p d).sum_mem fun i _ ↦
    (W K p d).smul_mem _ (mem_W.mpr (hA i))
  have heL : ∀ z, L.eval (x z) = ε z * ε t * (y z - y t)^(d-1) := by
    intro z
    have htz : (y z - y t)^(d-1) = ∑ i : I p d, T.coeff i.val * y z ^ i.val := by
      rw [← eval_superset hT]
      simp [T]
    rw [htz, Finset.mul_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eval_smul, smul_eq_mul, ha]
    dsimp [c]
    ring
  refine ⟨L, c, mem_W.mp hL, heL, rfl, ?_⟩
  apply node_identity hx hs
  · exact degree_W ((W K p d).sum_mem fun i _ ↦
      (W K p d).smul_mem _ (mem_W.mpr (hB i)))
  · rw [C_mul']
    exact degree_W ((W K p d).add_mem ((W K p d).smul_mem _ hL) (shift_mem_W _ _))
  intro z
  have hz : (∑ i, c i • B i).eval (x z) = y z * L.eval (x z) := by
    simp only [L, eval_finsetSum, eval_smul, smul_eq_mul, hab, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hz, eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C, heL, hxy]
  rw [show (y z - y t)^d = (y z - y t)^(d-1) * (y z-y t) by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
  ring


/-- The pointed row belongs to the K-span of the original polynomial rows. -/
theorem pointed_row (hp : 3 ≤ p) (he : 1 ≤ e) (hd : 2*d = p^e + 1)
    (hx : Function.Injective x) (hs : d < Fintype.card ι)
    (hxy : ∀ i j, (x i - x j)^d = ε i * ε j * (y i - y j)^d)
    (hA : ∀ i, (A i).support ⊆ J p d) (hB : ∀ i, (B i).support ⊆ J p d)
    (ha : ∀ i z, (A i).eval (x z) = ε z * y z ^ i.val)
    (hab : ∀ i z, (B i).eval (x z) = y z * (A i).eval (x z))
    (t : ι) (q : ℕ) :
    ∃ L : K[X], L.support ⊆ J p d ∧
      (∀ z, L.eval (x z) = ε z * ε t * (y z - y t)^(d-1)) ∧
      (X^q-C (y t)) * L - (X-C (x t))^d ∈
        Submodule.span K (Set.range fun i ↦ X^q * A i - B i) := by
  obtain ⟨L,c,hL,heL,hcA,hcB⟩ := pointed_pair hp he hd hx hs hxy hA hB ha hab t
  refine ⟨L,hL,heL,?_⟩
  have hrow : (X^q-C (y t)) * L - (X-C (x t))^d =
      ∑ i, c i • (X^q * A i - B i) := by
    simp only [smul_sub, ← mul_smul_comm, Finset.sum_sub_distrib, ← Finset.mul_sum, hcA, hcB]
    ring
  rw [hrow]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

end PaleyDigits

/-! Splitting a polynomial into blocks of length b.  A shift in the inner
variable lifts to an ordinary shift until an exponent crosses a block edge. -/

noncomputable section

namespace PaleyShift

open Polynomial Polynomial.Bivariate PaleyRows Finset

variable {K : Type*} [Field K]

def blocks (b : ℕ) : K[X] →ₗ[K] K[X][Y] :=
  lsum (fun i => (LinearMap.id : K →ₗ[K] K).smulRight
    (C (X ^ (i % b) : K[X]) * Y ^ (i / b)))

lemma blocks_monomial (b i : ℕ) (a : K) :
    blocks b (monomial i a) = a • (C (X ^ (i % b)) * Y ^ (i / b) : K[X][Y]) := by
  rw [blocks, lsum_apply, sum_monomial_index]
  · rfl
  · simp

lemma blocks_eq_sum (b : ℕ) (P : K[X]) :
    blocks b P = ∑ i ∈ P.support, P.coeff i •
      (C (X ^ (i % b)) * Y ^ (i / b) : K[X][Y]) := by
  rw [blocks, lsum_apply, sum_def]
  rfl

lemma blocks_eval (b : ℕ) (P : K[X]) : eval (X ^ b) (blocks b P) = P := by
  have ex : P = ∑ i ∈ P.support, monomial i (P.coeff i) :=
    (sum_monomial_eq P).symm
  rw [ex, map_sum, eval_finsetSum]
  apply sum_congr rfl
  intro i _
  rw [blocks_monomial, eval_smul, eval_mul, eval_C, eval_X_pow, ← pow_mul,
    ← pow_add, Nat.mod_add_div, smul_eq_C_mul, C_mul_X_pow_eq_monomial]

lemma blocks_injective (b : ℕ) : Function.Injective (blocks (K := K) b) :=
  Function.LeftInverse.injective (g := fun P => eval (X ^ b) P) (blocks_eval b)

lemma xdeg_blocks_le {b a : ℕ} {P : K[X]}
    (h : ∀ i ∈ P.support, i % b ≤ a) : xdeg (blocks b P) ≤ a := by
  rw [xdeg, blocks_eq_sum, map_sum]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  simp only [map_smul, map_mul, map_pow, swap_Y, swap_X]
  refine (natDegree_smul_le _ _).trans (natDegree_mul_le.trans ?_)
  simpa [← map_pow] using h i hi

lemma ydeg_blocks_le {b a : ℕ} {P : K[X]}
    (h : ∀ i ∈ P.support, i / b ≤ a) : (blocks b P).natDegree ≤ a := by
  rw [blocks_eq_sum]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine (natDegree_smul_le _ _).trans (natDegree_mul_le.trans ?_)
  simpa using h i hi

lemma blocks_shift {b k : ℕ} {P : K[X]}
    (h : ∀ i ∈ P.support, i % b + k < b) :
    blocks b (X ^ k * P) = mulX k (blocks b P) := by
  have ex : P = ∑ i ∈ P.support, monomial i (P.coeff i) :=
    (sum_monomial_eq P).symm
  rw [ex, mul_sum, map_sum, map_sum, map_sum]
  apply sum_congr rfl
  intro i hi
  have hc := h i hi
  have hk : k < b := by omega
  have hr : (i + k) % b = i % b + k := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hc]
  have hq : (i + k) / b = i / b := by
    rw [Nat.add_div (by omega : 0 < b), Nat.mod_eq_of_lt hk,
      ite_eq_right (not_le_of_gt hc), Nat.div_eq_of_lt hk]
    simp
  rw [X_pow_mul_monomial, blocks_monomial, blocks_monomial, map_smul, mulX_apply,
    hr, hq, pow_add, map_mul, smul_eq_C_mul]
  congr 1
  ring

end PaleyShift

noncomputable section

namespace PaleyShift

open Polynomial Polynomial.Bivariate Finset

variable {K : Type*} [Field K] {b : ℕ}

lemma blocks_high_mul (hb : 0 < b) (k : ℕ) (P : K[X]) :
    blocks b (X^(b*k) * P) = Y^k * blocks b P := by
  have ex : P = ∑ i ∈ P.support, monomial i (P.coeff i) :=
    (sum_monomial_eq P).symm
  rw [ex, mul_sum, map_sum, map_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [X_pow_mul_monomial, blocks_monomial, blocks_monomial, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ hb, pow_add, mul_smul_comm]
  congr 1
  ring

lemma blocks_comp_mul (hb : 0 < b) (R P : K[X]) :
    blocks b (R.comp (X^b) * P) = R.map C * blocks b P := by
  have ex : R = ∑ i ∈ R.support, monomial i (R.coeff i) :=
    (sum_monomial_eq R).symm
  rw [ex, Polynomial.sum_comp, sum_mul, map_sum, Polynomial.map_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, ← pow_mul,
    mul_assoc, ← smul_eq_C_mul, map_smul, blocks_high_mul hb, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, mul_assoc,
    ← smul_eq_C_mul]
  ext j
  simp [smul_eq_C_mul]

end PaleyShift

/-! Each pointed combination, expressed in blocks, has a removable
    factor in the outer variable. -/

noncomputable section
namespace PaleyMixed

open Polynomial Polynomial.Bivariate Finset PaleyRows PaleyShift PaleyDigits

variable {K : Type*} [Field K] {a b d e j m p : ℕ}

lemma blocks_const {P : K[X]} (hP : P.natDegree < a) :
    blocks a P = C P := by
  have hd : (blocks a P).natDegree ≤ 0 := ydeg_blocks_le fun i hi ↦
    Nat.le_zero.mpr (Nat.div_eq_of_lt ((le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans_lt hP))
  have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
  have h := blocks_eval a P
  rw [he, eval_C] at h
  rw [he,h]

/-- The quotient by the common outer factor of the pointed row. -/
def innerRow (a b m : ℕ) (t : K) (L : K[X]) : K[X][Y] :=
  (Y - C (C (t^a)))^(m+1) * blocks a L - C ((X - C t)^b)

/-- The pointed combination factors after splitting into digit blocks. -/
theorem blocks_point [CharP K p] [Fact p.Prime] (t : K) (L : K[X])
    (ha : a = p^j) (hb : b < a) (hd : d = b+a*m) (hje : j ≤ e)
    (hm : p^(e-j) = m+(m+1)) :
    blocks a ((X^(p^e)-C (t^(p^e))) * L - (X-C t)^d) =
      (Y - C (C (t^a)))^m * innerRow a b m t L := by
  have hap : 0 < a := ha.symm ▸ pow_pos (Fact.out : p.Prime).pos j
  have aux : ∀ n, blocks a ((X^a-C (t^a))^n * L) =
      (Y-C (C (t^a)))^n * blocks a L := by
    intro n
    have h := blocks_comp_mul hap ((X-C (t^a))^n) L
    simpa only [pow_comp, sub_comp, X_comp, C_comp, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using h
  have hlow : blocks a ((X-C t)^d) = (Y-C (C (t^a)))^m * C ((X-C t)^b) := by
    rw [hd, add_comm, pow_add, pow_mul]
    rw [show (X-C t)^a = X^a-C (t^a) by rw [ha, sub_pow_char_pow, map_pow]]
    have h := blocks_comp_mul hap ((X-C (t^a))^m) ((X-C t)^b)
    rw [blocks_const (P := (X-C t)^b) (by simpa [natDegree_pow] using hb)] at h
    simpa only [pow_comp, sub_comp, X_comp, C_comp, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using h
  have hhigh : (X^(p^e)-C (t^(p^e))) = (X^a-C (t^a))^(p^(e-j)) := by
    rw [sub_pow_char_pow, ← map_pow, ← pow_mul, ← pow_mul, ha, ← pow_add, Nat.add_sub_of_le hje]
  rw [map_sub, hlow, hhigh, aux, hm, pow_add, innerRow, mul_sub, mul_assoc]


lemma innerRow_at (a b m : ℕ) (t : K) (L : K[X]) :
    eval (C (t^a)) (innerRow a b m t L) = -((X-C t)^b) := by
  simp [innerRow]

lemma innerRow_vanish [CharP K p] [Fact p.Prime] (t z : K) (L : K[X])
    (ha : a = p^j) (hb : b < a) (hb' : 0 < b) (hd : d = b+a*m)
    (hje : j ≤ e) (hm : p^(e-j) = m+(m+1))
    (h : (z^(p^e)-t^(p^e))*L.eval z = (z-t)^d) :
    eval z (eval (X^a) (innerRow a b m t L)) = 0 := by
  by_cases hzt : z = t
  · subst z
    simp [innerRow, zero_pow hb'.ne']
  have hpow : z^a-t^a ≠ 0 := by
    rw [ha]
    exact sub_ne_zero.mpr (fun he ↦ hzt ((iterateFrobenius K p j).injective he))
  apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero m hpow)
  have hev := congrArg (fun P ↦ eval z (eval (X^a) P))
    (blocks_point t L ha hb hd hje hm)
  simp only [blocks_eval, eval_sub, eval_pow, eval_X, eval_C, eval_mul, h, sub_self] at hev
  exact hev.symm

lemma innerRow_ydeg [Fact p.Prime] (hp : 3 ≤ p) (hd : 2*d=p^e+1)
    (hj : 1 ≤ j) (hje : j ≤ e) {L : K[X]} (hL : L.support ⊆ J p d) (t : K) :
    (innerRow (p^j) ((p^j+1)/2) ((p^(e-j)-1)/2) t L).natDegree ≤ p^(e-j) := by
  have hl := ydeg_blocks_le (P := L) (b := p^j)
    (fun i hi ↦ J_le (J_high hp hd (hL hi) hj hje))
  unfold innerRow
  apply (natDegree_sub_le _ _).trans
  refine max_le (natDegree_mul_le.trans ?_) (by simp)
  rw [natDegree_pow, natDegree_X_sub_C]
  have := twice_half hp (e-j)
  omega

lemma innerRow_xdeg [Fact p.Prime] (hp : 3 ≤ p) (hd : 2*d=p^e+1)
    (hj : 1 ≤ j) (hje : j ≤ e) {L : K[X]} (hL : L.support ⊆ J p d) (t : K) :
    xdeg (innerRow (p^j) ((p^j+1)/2) ((p^(e-j)-1)/2) t L) ≤ (p^j+1)/2 := by
  have hq : 3 ≤ p^j := hp.trans (Nat.le_self_pow (by omega) _)
  have hl : xdeg (blocks (p^j) L) ≤ (p^j+1)/2 := by
    apply xdeg_blocks_le
    intro i hi
    have h := J_mod_pow_le (hL hi) j
    rwa [d_split hp hd hj hje, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show (p^j+1)/2 < p^j by omega)] at h
  rw [xdeg, innerRow, map_sub, map_mul, map_pow, map_sub, swap_Y]
  apply (natDegree_sub_le _ _).trans
  refine max_le (natDegree_mul_le.trans ?_) ?_
  · rw [swap_C, Polynomial.map_C, ← map_sub C, ← map_pow C, natDegree_C, zero_add]
    exact hl
  · rw [swap_C, natDegree_map_eq_of_injective C_injective]
    simp [natDegree_pow]


/-- At every mark the stage contains an outer power times a relation.
    Its two degree bounds are those needed to pass to the mixed factor. -/
theorem pointed_factors [CharP K p] [Fact p.Prime]
    {ι : Type*} [Fintype ι] {x ε : ι → K} {A B : I p d → K[X]}
    (hp : 3 ≤ p) (hd : 2*d = p^e+1) (hj : 1 ≤ j) (hje : j ≤ e)
    (hx : Function.Injective x) (hs : d < Fintype.card ι)
    (hxy : ∀ i j, (x i - x j)^d = ε i * ε j * (x i^(p^e) - x j^(p^e))^d)
    (hA : ∀ i, (A i).support ⊆ J p d) (hB : ∀ i, (B i).support ⊆ J p d)
    (ha : ∀ i z, (A i).eval (x z) = ε z * (x z^(p^e)) ^ i.val)
    (hab : ∀ i z, (B i).eval (x z) = x z^(p^e) * (A i).eval (x z))
    (t : ι) :
    ∃ L : K[X], L.support ⊆ J p d ∧
      (∀ z, L.eval (x z) = ε z * ε t * (x z^(p^e) - x t^(p^e))^(d-1)) ∧
      let R := innerRow (p^j) ((p^j+1)/2) ((p^(e-j)-1)/2) (x t) L
      (Y-C (C (x t^(p^j))))^((p^(e-j)-1)/2) * R ∈
        (Submodule.span K (Set.range fun i ↦ X^(p^e) * A i - B i)).map (blocks (p^j)) ∧
      (∀ z, eval (x z) (eval (X^(p^j)) R) = 0) ∧
      xdeg R ≤ (p^j+1)/2 ∧ R.natDegree ≤ p^(e-j) ∧
      eval (C (x t^(p^j))) R = -((X-C (x t))^((p^j+1)/2)) := by
  obtain ⟨L,hL,heL,hr⟩ := pointed_row (y := fun z ↦ x z^(p^e))
    hp (hj.trans hje) hd hx hs hxy hA hB ha hab t (p^e)
  have hq : 3 ≤ p^j := hp.trans (Nat.le_self_pow (by omega) _)
  have hb : (p^j+1)/2 < p^j := by omega
  have hm : p^(e-j) = (p^(e-j)-1)/2+((p^(e-j)-1)/2+1) := by
    have := twice_half hp (e-j)
    omega
  refine ⟨L,hL,heL,Submodule.mem_map.mpr ⟨_,hr,?_⟩,?_,
    innerRow_xdeg hp hd hj hje hL _, innerRow_ydeg hp hd hj hje hL _, innerRow_at ..⟩
  · exact blocks_point _ _ rfl hb (d_split hp hd hj hje) hje hm
  intro z
  apply innerRow_vanish _ _ _ rfl hb (by omega) (d_split hp hd hj hje) hje hm
  rw [heL, hxy, show (x z^(p^e) - x t^(p^e))^d =
      (x z^(p^e) - x t^(p^e))^(d-1) * (x z^(p^e) - x t^(p^e)) by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
  ring

end PaleyMixed
