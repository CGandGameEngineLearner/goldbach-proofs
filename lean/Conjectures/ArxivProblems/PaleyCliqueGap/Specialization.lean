import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.DigitPairs

/-! Homogeneous substitution for a rational map. Both top coefficients
    and residue classes have elementary substitution formulas. -/

noncomputable section
namespace PaleyMixed

open Polynomial Finset

variable {K : Type*} [Field K] {A B P : K[X]} {r : ℕ}

/-- Substitute the ratio A/B in P and clear the r-th power of B. -/
def homogen (r : ℕ) (A B P : K[X]) : K[X] :=
  ∑ i ∈ P.support, C (P.coeff i) * (A^i * B^(r-i))

lemma homogen_degree (hA : A.natDegree ≤ r) (hB : B.natDegree ≤ r)
    (hP : P.natDegree ≤ r) : (homogen r A B P).natDegree ≤ r*r := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hir := (le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans hP
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  calc
    _ ≤ i*r + (r-i)*r := Nat.add_le_add
      (natDegree_pow_le_of_le i hA) (natDegree_pow_le_of_le (r-i) hB)
    _ = _ := by rw [← Nat.add_mul, Nat.add_sub_of_le hir]

lemma homogen_eval (hP : P.natDegree ≤ r) {z t : K} (h : A.eval z = t*B.eval z) :
    (homogen r A B P).eval z = P.eval t * B.eval z ^ r := by
  conv_rhs => rw [eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  rw [homogen, eval_finsetSum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hir := (le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans hP
  simp only [eval_mul, eval_C, eval_pow, h, mul_pow, mul_assoc, ← pow_add,
    Nat.add_sub_of_le hir]

lemma homogen_top (hA : A.natDegree ≤ r) (hB : B.natDegree ≤ r)
    (hP : P.natDegree ≤ r) {t : K} (h : A.coeff r = t*B.coeff r) :
    (homogen r A B P).coeff (r*r) = P.eval t * B.coeff r ^ r := by
  rw [homogen, finsetSum_coeff, eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hir := (le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans hP
  have he : r*r = i*r + (r-i)*r := by rw [← Nat.add_mul, Nat.add_sub_of_le hir]
  rw [he, coeff_C_mul, coeff_mul_add_eq_of_natDegree_le
    (natDegree_pow_le_of_le i hA) (natDegree_pow_le_of_le (r-i) hB),
    coeff_pow_of_natDegree_le hA, coeff_pow_of_natDegree_le hB, h]
  simp only [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hir]

lemma homogen_mod (hP : P.natDegree ≤ r) (A B : K[X]) (t : K) :
    A - C t * B ∣ homogen r A B P - C (P.eval t)*B^r := by
  rw [homogen, eval_eq_sum, Polynomial.sum_def, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i hi
  have hir := (le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans hP
  have hm : A - C t * B ∣ C (P.coeff i) * ((A^i-(C t * B)^i)*B^(r-i)) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (sub_dvd_pow_sub_pow _ _ i) _) _
  rwa [sub_mul, mul_sub, mul_pow, mul_assoc (C t ^ i), ← pow_add,
    Nat.add_sub_of_le hir, ← mul_assoc (C (P.coeff i)) (C t ^ i), ← map_pow, ← map_mul] at hm

lemma prime_power_scalar {t : K} {s : ℕ} (hd : P ∣ (X-C t)^s) :
    P = C P.leadingCoeff * (X-C t)^P.natDegree := by
  obtain ⟨i,_,hi⟩ := (dvd_prime_pow (prime_X_sub_C t) _).mp hd
  obtain ⟨u,hu⟩ := hi.symm
  obtain ⟨a,ha,hau⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← hau, mul_comm] at hu
  rw [← hu, natDegree_C_mul_of_isUnit ha, leadingCoeff_mul, leadingCoeff_C, natDegree_pow,
    natDegree_X_sub_C, mul_one, ((monic_X_sub_C _).pow i).leadingCoeff, mul_one]


/-- Cancel the polynomial gcd without losing any points where the
    denominator is nonzero. -/
lemma normalize_ratio {ι : Type*} {w t : ι → K} (hb : B ≠ 0)
    (hB : ∀ i, B.eval (w i) ≠ 0) (h : ∀ i, A.eval (w i) = t i * B.eval (w i)) :
    ∃ A' B' : K[X], IsCoprime A' B' ∧ A'.natDegree ≤ A.natDegree ∧
      B'.natDegree ≤ B.natDegree ∧ (∀ i, B'.eval (w i) ≠ 0) ∧
      ∀ i, A'.eval (w i) = t i * B'.eval (w i) := by
  classical
  let _ : GCDMonoid K[X] := IsBezout.toGCDDomain K[X]
  let G := GCDMonoid.gcd A B
  let A' := A/G
  let B' := B/G
  have hG : G ≠ 0 := gcd_ne_zero_of_right hb
  have hA' : G*A' = A := EuclideanDomain.mul_div_cancel' hG (GCDMonoid.gcd_dvd_left _ _)
  have hB' : G*B' = B := EuclideanDomain.mul_div_cancel' hG (GCDMonoid.gcd_dvd_right _ _)
  have hb' : ∀ i, G.eval (w i) ≠ 0 ∧ B'.eval (w i) ≠ 0 := by
    intro i
    rw [← mul_ne_zero_iff, ← eval_mul, hB']
    exact hB i
  refine ⟨A',B',isCoprime_div_gcd_div_gcd hb,?_,?_,fun i ↦ (hb' i).2,?_⟩
  · by_cases ha : A = 0
    · simp [A',ha]
    · exact natDegree_le_of_dvd ⟨G, by rw [mul_comm,hA']⟩ ha
  · exact natDegree_le_of_dvd ⟨G, by rw [mul_comm,hB']⟩ hb
  intro i
  apply mul_left_cancel₀ (hb' i).1
  rw [← eval_mul, hA', h, mul_left_comm, ← eval_mul, hB']

variable {U V : K[X]} {n : ℕ} {t z : K}

/-- A nonconstant Frobenius composition forces the expected lower degree
    and prevents the denominator from having full degree in the composition. -/
lemma compose_bound (hA : A.natDegree ≤ r) (hB : B.natDegree ≤ r)
    (hU : U.natDegree ≤ r) (hV : V.natDegree ≤ r)
    (hn : 0 < n) (h : homogen r A B U = X^n * homogen r A B V)
    (ha : A.eval z = t * B.eval z) (hb : B.eval z ≠ 0) (hv : V.eval t ≠ 0) :
    n ≤ r*r ∧ (homogen r A B V).coeff (r*r) = 0 := by
  have hd := homogen_degree hA hB hU
  have hne : homogen r A B V ≠ 0 := by
    intro he
    have hh := homogen_eval hV ha
    rw [he,eval_zero] at hh
    exact (mul_ne_zero hv (pow_ne_zero _ hb)) hh.symm
  rw [h, natDegree_mul (pow_ne_zero _ X_ne_zero) hne, natDegree_X_pow] at hd
  exact ⟨by omega, coeff_eq_zero_of_natDegree_lt (by omega)⟩

/-- The rational map in a Frobenius composition has a single finite point
    in each regular fiber, and the fiber polynomial has full degree. -/
lemma compose_fiber {p : ℕ} [CharP K p] [Fact p.Prime] {k : ℕ}
    (hr : r = max A.natDegree B.natDegree) (hcop : IsCoprime A B)
    (hU : U.natDegree ≤ r) (hV : V.natDegree ≤ r)
    (h : homogen r A B U = X^(p^k) * homogen r A B V)
    (ha : A.eval z = t * B.eval z) (hb : B.eval z ≠ 0)
    (hu : U.eval t = z^(p^k)*V.eval t) (hv : V.eval t ≠ 0) :
    (A-C t*B).coeff r ≠ 0 ∧
    A-C t*B = C ((A-C t*B).coeff r) * (X-C z)^r := by
  have hA : A.natDegree ≤ r := hr.symm ▸ le_max_left _ _
  have hB : B.natDegree ≤ r := hr.symm ▸ le_max_right _ _
  have hn : 0 < p^k := pow_pos (Fact.out : p.Prime).pos _
  obtain ⟨hl,htop⟩ := compose_bound hA hB hU hV hn h ha hb hv
  have hr' : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by rw [hr0, zero_mul] at hl; omega
  have hcr : (A-C t * B).coeff r ≠ 0 := by
    rw [coeff_sub, coeff_C_mul, sub_ne_zero]
    intro he
    have heB : B.coeff r ≠ 0 := by
      intro he0
      rw [he0, mul_zero] at he
      have hlt : ∀ F : K[X], F.natDegree ≤ r → F.coeff r = 0 → F.natDegree < r := by
        intro F hF hc
        apply lt_of_le_of_ne hF
        intro heq
        rw [← heq, coeff_natDegree, leadingCoeff_eq_zero] at hc
        simp [hc] at heq
        omega
      have h1 := hlt A hA he
      have h2 := hlt B hB he0
      omega
    rw [homogen_top hA hB hV he] at htop
    exact mul_ne_zero hv (pow_ne_zero _ heB) htop
  have hrd : (A-C t*B).natDegree = r :=
    le_antisymm ((natDegree_sub_le _ _).trans (max_le hA ((natDegree_C_mul_le _ _).trans hB)))
      (le_natDegree_of_ne_zero hcr)
  have hd : A-C t*B ∣ (X-C z)^(p^k) := by
    have hc : IsCoprime (A-C t*B) B := by simpa using hcop
    have hc' : IsCoprime (A-C t*B) (C (V.eval t)) :=
      ⟨0,C (V.eval t)⁻¹,by rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hv, map_one]⟩
    apply hc'.dvd_of_dvd_mul_right
    apply (hc.pow_right (n := r)).dvd_of_dvd_mul_right
    have hsub := dvd_sub (homogen_mod hU A B t)
      (dvd_mul_of_dvd_right (homogen_mod hV A B t) (X^(p^k)))
    rw [h, hu, map_mul] at hsub
    rw [sub_pow_char_pow, ← map_pow]
    convert hsub using 1
    ring
  refine ⟨hcr, ?_⟩
  have he := prime_power_scalar hd
  rwa [leadingCoeff, hrd] at he

end PaleyMixed

/-! A low-degree rational right inverse to a Frobenius power on sufficiently
    many marks yields a fractional linear relation with conjugation. -/

noncomputable section
namespace PaleyMixed

open Polynomial Finset PaleyDigits

variable {K : Type*} [Field K] {ι : Type*} {p e j k u r q : ℕ}

/-- The relation between a variable and its q-th power is fractional linear. -/
def HasMobius (x : ι → K) (q : ℕ) : Prop :=
  ∃ a b c d : K, a*d-b*c ≠ 0 ∧ (∀ i, c*x i+d ≠ 0) ∧
    ∀ i, x i^q * (c*x i+d) = a*x i+b

variable [Fintype ι] {x : ι → K}

lemma mobius_of_linear (hx : Function.Injective fun i ↦ x i^q)
    (hN : 1 < Fintype.card ι) (a b c d : K)
    (hcd : ∀ i, c*x i+d ≠ 0) (h : ∀ i, x i^q * (c*x i+d) = a*x i+b) :
    HasMobius x q := by
  refine ⟨a,b,c,d,?_,hcd,h⟩
  obtain ⟨i,j,hij⟩ := Fintype.one_lt_card_iff.mp hN
  intro hd
  have hz : (x i^q-x j^q)*((c*x i+d)*(c*x j+d)) = 0 := by
    calc
      _ = (x i^q*(c*x i+d))*(c*x j+d) - (x j^q*(c*x j+d))*(c*x i+d) := by ring
      _ = (a*d-b*c)*(x i-x j) := by rw [h i, h j]; ring
      _ = 0 := by rw [hd,zero_mul]
  exact mul_ne_zero (sub_ne_zero.mpr (hx.ne hij)) (mul_ne_zero (hcd i) (hcd j)) hz

variable [Fact p.Prime]

/-- The top base-p digit of r is always a supported position. -/
lemma top_digit (hlo : p^k ≤ r) (hhi : r < p^(k+1)) : p^k ∈ J p r := by
  have hp : p.Prime := Fact.out
  induction k generalizing r with
  | zero =>
    rw [pow_zero] at hlo ⊢
    rw [pow_one] at hhi
    rw [mem_J, small_choose hhi]
    exact hlo
  | succ k ih =>
    rw [J_split, pow_succ, Nat.mul_mod_left, Nat.mul_div_cancel _ hp.pos]
    refine ⟨Nat.zero_le _, ih ?_ ?_⟩
    · rw [Nat.le_div_iff_mul_le hp.pos]
      rwa [pow_succ] at hlo
    · rw [Nat.div_lt_iff_lt_mul hp.pos]
      rwa [pow_succ p (k+1)] at hhi

variable [CharP K p]

/-- Comparing a supported coefficient of a pure power with its top one. -/
lemma fiber_coefficient {P : K[X]} {b : ℕ} {z : K} (h : P = C (P.coeff r) * (X-C z)^r)
    (hb : b ≤ r) :
    P.coeff (r-b) = z^b * ((-1 : K)^b * (r.choose b : K) * P.coeff r) := by
  conv_lhs => rw [h]
  rw [coeff_C_mul, shift_coeff, Nat.sub_sub_self hb, Nat.choose_symm hb, neg_pow z]
  ring

/-- Interpolate a twisted rational composition and read all of its fibers. -/
theorem twisted_fibers {A B : K[X]} {w t : ι → K}
    (hA : A.natDegree ≤ u) (hB : B.natDegree ≤ u)
    (hb : ∀ i, B.eval (w i) ≠ 0) (h : ∀ i, A.eval (w i) = t i * B.eval (w i))
    (hw : Function.Injective w) (ψ : K →+* K)
    (hwψ : ∀ i, ψ (w i) = t i) (htψ : ∀ i, ψ (t i) = w i^(p^k))
    (hN : u*u + p^k < Fintype.card ι) :
    ∃ (A' B' : K[X]) (r : ℕ), p^k ≤ r*r ∧ r ≤ u ∧
      ∀ i, (A'-C (t i)*B').coeff r ≠ 0 ∧
        A'-C (t i)*B' = C ((A'-C (t i)*B').coeff r) * (X-C (w i))^r := by
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hN)
  have hbn : B ≠ 0 := fun hz ↦ hb i₀ (by rw [hz,eval_zero])
  obtain ⟨F,G,hcop,hF,hG,hg,hfg⟩ := normalize_ratio hbn hb h
  let r := max F.natDegree G.natDegree
  have hr : r ≤ u := max_le (hF.trans hA) (hG.trans hB)
  have hrF : F.natDegree ≤ r := le_max_left _ _
  have hrG : G.natDegree ≤ r := le_max_right _ _
  let U := F.map ψ
  let V := G.map ψ
  have hU : U.natDegree ≤ r := natDegree_map_le.trans hrF
  have hV : V.natDegree ≤ r := natDegree_map_le.trans hrG
  have hvt : ∀ i, V.eval (t i) = ψ (G.eval (w i)) := by
    intro i
    rw [← hwψ, show V = G.map ψ from rfl, eval_map_apply]
  have hv : ∀ i, V.eval (t i) ≠ 0 := fun i ↦ by
    rw [hvt]
    exact fun he ↦ hg i (ψ.injective (he.trans (map_zero ψ).symm))
  have hu : ∀ i, U.eval (t i) = w i^(p^k)*V.eval (t i) := by
    intro i
    rw [hvt, ← hwψ, show U = F.map ψ from rfl, eval_map_apply, hfg, map_mul, htψ]
  have hcomp : homogen r F G U = X^(p^k) * homogen r F G V := by
    have hr2 := Nat.mul_le_mul hr hr
    apply node_identity hw hN
    · exact (homogen_degree hrF hrG hU).trans (by omega)
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_X_pow]
      have := homogen_degree hrF hrG hV
      omega
    intro i
    rw [homogen_eval hU (hfg i), eval_mul, eval_X_pow, homogen_eval hV (hfg i), hu,
      mul_assoc]
  refine ⟨F,G,r,?_,hr,fun i ↦ compose_fiber rfl hcop hU hV hcomp
    (hfg i) (hg i) (hu i) (hv i)⟩
  exact (compose_bound hrF hrG hU hV (pow_pos (Fact.out : p.Prime).pos _) hcomp
    (hfg i₀) (hg i₀) (hv i₀)).1


/-- If U = x^(p^j) admits a small-degree rational inverse on many
    conjugation-periodic marks, then x^(p^e) is fractional linear in x. -/
theorem inverse_power {A B : K[X]} (hje : j ≤ e)
    (hx : Function.Injective x) (hfix : ∀ i, x i^(p^(e+e)) = x i)
    (hA : A.natDegree ≤ u) (hB : B.natDegree ≤ u)
    (hb : ∀ i, B.eval (x i^(p^j)) ≠ 0)
    (h : ∀ i, A.eval (x i^(p^j)) = x i * B.eval (x i^(p^j)))
    (hu : u < p^(e-j+1))
    (hN : u*u + p^(e-j)*p^(e-j) < Fintype.card ι) : HasMobius x (p^e) := by
  let w := fun i ↦ x i^(p^j)
  let ψ := iterateFrobenius K p (e+(e-j))
  have hw : Function.Injective w := (iterateFrobenius K p j).injective.comp hx
  have hwψ : ∀ i, ψ (w i) = x i := by
    intro i
    dsimp only [w,ψ]
    rw [iterateFrobenius_def, ← pow_mul, ← pow_add, show j+(e+(e-j)) = e+e by omega,
      hfix]
  have htψ : ∀ i, ψ (x i) = w i^(p^((e-j)+(e-j))) := by
    intro i
    dsimp only [w,ψ]
    rw [iterateFrobenius_def, ← pow_mul, ← pow_add, show j+(e-j+(e-j)) = e+(e-j) by omega]
  have hwq : ∀ i, (w i)^(p^(e-j)) = x i^(p^e) := by
    intro i
    dsimp only [w]
    rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hje]
  obtain ⟨F,G,r,hr,hr',hf⟩ := twisted_fibers hA hB hb h hw ψ hwψ htψ
    (by rw [pow_add]; exact hN)
  rw [pow_add] at hr
  have hrb : p^(e-j) ≤ r := by
    by_contra! hlt
    exact (Nat.mul_self_lt_mul_self hlt).not_ge hr
  let b := p^(e-j)
  let c := (-1 : K)^b * (r.choose b : K)
  have hc : c ≠ 0 := by
    apply mul_ne_zero (by simp)
    exact fun hz ↦ mem_J.mp (top_digit hrb (hr'.trans_lt hu))
      ((CharP.cast_eq_zero_iff K p _).mp hz)
  have hxq : Function.Injective fun i ↦ x i^(p^e) :=
    (iterateFrobenius K p e).injective.comp hx
  have hN' : 1 < Fintype.card ι := by
    have hpos : 0 < p^(e-j) * p^(e-j) :=
      Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (pow_pos (Fact.out : p.Prime).pos _)
    omega
  have den : ∀ i, -c * G.coeff r * x i + c * F.coeff r =
      c * (F-C (x i)*G).coeff r := by
    intro i
    rw [coeff_sub, coeff_C_mul]
    ring
  apply mobius_of_linear hxq hN' (-(G.coeff (r-b))) (F.coeff (r-b))
    (-c * G.coeff r) (c * F.coeff r)
  · intro i
    rw [den]
    exact mul_ne_zero hc (hf i).1
  intro i
  have hc' := fiber_coefficient (hf i).2 hrb
  rw [hwq] at hc'
  rw [den, show x i^(p^e) * (c * (F-C (x i)*G).coeff r) =
      (F-C (x i)*G).coeff (r-b) from hc'.symm, coeff_sub, coeff_C_mul]
  ring


/-- A proper positive intermediate Frobenius power cannot be rational
    in a higher one at this many distinct inputs. -/
theorem no_middle_power {A B : K[X]} (hk : 1 ≤ k) (hkj : k < j)
    (hx : Function.Injective x) (hA : A.natDegree ≤ u) (hB : B.natDegree ≤ u)
    (hb : ∀ i, B.eval (x i^(p^j)) ≠ 0)
    (h : ∀ i, A.eval (x i^(p^j)) = x i^(p^k) * B.eval (x i^(p^j)))
    (hN : u*p^(j-1)+1 < Fintype.card ι) : False := by
  let w := fun i ↦ x i^(p^k)
  have hw : Function.Injective w := (iterateFrobenius K p k).injective.comp hx
  let P := (X : K[X])^(p^(j-k))
  have he : ∀ i, P.eval (w i) = x i^(p^j) := by
    intro i
    dsimp only [P,w]
    rw [eval_X_pow, ← pow_mul, ← pow_add, Nat.add_sub_of_le hkj.le]
  have hd : P.natDegree ≤ p^(j-1) := by
    rw [show P = X^(p^(j-k)) from rfl,natDegree_X_pow]
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
  have hid : A.comp P = X * B.comp P := by
    apply node_identity hw hN
    · exact natDegree_comp_le.trans ((Nat.mul_le_mul hA hd).trans (Nat.le_succ _))
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_X, Nat.add_comm]
      exact Nat.add_le_add_right (natDegree_comp_le.trans (Nat.mul_le_mul hB hd)) _
    intro i
    rw [eval_mul, eval_X, eval_comp, eval_comp, he]
    exact h i
  have hP : derivative P = 0 := by
    rw [show P = X^(p^(j-k)) from rfl, derivative_X_pow, Nat.cast_pow,
      CharP.cast_eq_zero K p, zero_pow (by omega), map_zero, zero_mul]
  have hzero := congrArg derivative hid
  simp only [derivative_comp, derivative_mul, derivative_X, hP, zero_mul, mul_zero,
    one_mul, add_zero] at hzero
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hN)
  apply hb i
  rw [← he, ← eval_comp, ← hzero, eval_zero]

end PaleyMixed

/-! Leading coefficients of the pure specializations of a bivariate
    polynomial detect a fractional linear relation on most marks. -/

noncomputable section
namespace PaleyMixed

open Polynomial Polynomial.Bivariate Finset PaleyRows PaleyDigits

variable {K : Type*} [Field K] {ι : Type*} {p j e f u b : ℕ} {x : ι → K}
  {F : K[X][Y]}

lemma specialize_swap (P : K[X][Y]) (w : K) :
    eval (C w) P = (swap P).map (evalRingHom w) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [eval_add, map_add, Polynomial.map_add, hp, hq]
  | monomial i f =>
    have hc : (evalRingHom w).comp C = RingHom.id K := by
      ext t
      exact eval_C
    rw [swap_monomial, Polynomial.map_mul, Polynomial.map_map, hc, Polynomial.map_id, Polynomial.map_C,
      eval_monomial]
    simp [map_pow]

lemma specialize_coeff (P : K[X][Y]) (w : K) (f : ℕ) :
    (eval (C w) P).coeff f = ((swap P).coeff f).eval w := by
  rw [specialize_swap, coeff_map]
  rfl

lemma coeff_height (P : K[X][Y]) (f : ℕ) :
    ((swap P).coeff f).natDegree ≤ P.natDegree := by
  exact (xdeg_le_iff.mp (show xdeg (swap P) ≤ P.natDegree by
    rw [xdeg, swap_swap_apply])) f

lemma specialize_power {w t : K} (h : eval (C w) F ∣ (X-C t)^b)
    (hl : ((swap F).coeff (xdeg F)).eval w ≠ 0) :
    eval (C w) F = C ((eval (C w) F).coeff (xdeg F)) * (X-C t)^(xdeg F) := by
  have hd : (eval (C w) F).natDegree = xdeg F := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero (by rwa [specialize_coeff]))
    rw [specialize_swap]
    exact natDegree_map_le
  have hh := prime_power_scalar h
  rwa [leadingCoeff, hd] at hh

variable [Fintype ι]

lemma many_regular {P : K[X]} (hP : P ≠ 0) (hd : P.natDegree ≤ u)
    (hx : Function.Injective x) :
    ∃ s : Finset ι, Fintype.card ι ≤ s.card + u ∧ ∀ i ∈ s, P.eval (x i) ≠ 0 := by
  classical
  let B := univ.filter (fun i ↦ P.eval (x i) = 0)
  let T := univ.filter (fun i ↦ P.eval (x i) ≠ 0)
  have hb : B.card ≤ u := by
    by_contra! h
    have hi : Function.Injective (fun i : B ↦ x i.val) := hx.comp Subtype.val_injective
    exact hP (eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hi
      (fun i ↦ (mem_filter.mp i.property).2) (by rw [Fintype.card_coe]; omega))
  have hcnt : B.card + T.card = Fintype.card ι :=
    (Finset.card_filter_add_card_filter_not (s := univ) (fun i ↦ P.eval (x i)=0)).trans
      card_univ
  exact ⟨T,by omega,fun _ hi ↦ (mem_filter.mp hi).2⟩


variable [Fact p.Prime] [CharP K p]

/-- The highest base-p digit of the X-degree gives a nonzero binomial
    coefficient. Read off this term on each full-degree specialization. -/
theorem extract_power (hx : Function.Injective x)
    (hf : 0 < xdeg F) (hf' : xdeg F < p^j) (hu : F.natDegree ≤ u)
    (hs : ∀ i, eval (C (x i^(p^j))) F ∣ (X-C (x i))^b) :
    ∃ (k : ℕ) (A B : K[X]) (T : Finset ι), k < j ∧
      A.natDegree ≤ u ∧ B.natDegree ≤ u ∧ Fintype.card ι ≤ T.card + u ∧
      (∀ i ∈ T, B.eval (x i^(p^j)) ≠ 0) ∧
      (∀ i ∈ T, A.eval (x i^(p^j)) = x i^(p^k) * B.eval (x i^(p^j))) := by
  let f := xdeg F
  let k := Nat.log p f
  let D := (swap F).coeff f
  have hD : D ≠ 0 := by
    apply leadingCoeff_ne_zero.mpr
    intro hz
    rw [xdeg,hz,natDegree_zero] at hf
    omega
  have hw : Function.Injective fun i ↦ x i^(p^j) :=
    (iterateFrobenius K p j).injective.comp hx
  obtain ⟨T,hcnt,ht⟩ := many_regular hD ((coeff_height F f).trans hu) hw
  have hp : p.Prime := Fact.out
  have hlo : p^k ≤ f := Nat.pow_log_le_self p hf.ne'
  have hhi : f < p^(k+1) := Nat.lt_pow_succ_log_self hp.one_lt f
  have hkj : k < j := by
    by_contra! h
    exact hf'.not_ge ((Nat.pow_le_pow_right hp.pos h).trans hlo)
  let c := (-1 : K)^(p^k) * (f.choose (p^k) : K)
  have hc : c ≠ 0 := by
    apply mul_ne_zero (by simp)
    exact fun hz ↦ mem_J.mp (top_digit hlo hhi) ((CharP.cast_eq_zero_iff K p _).mp hz)
  refine ⟨k, (swap F).coeff (f-p^k), C c * D, T, hkj, (coeff_height _ _).trans hu,
    (natDegree_C_mul_le _ _).trans ((coeff_height _ _).trans hu), hcnt, ?_, ?_⟩
  · intro i hi
    rw [eval_mul, eval_C]
    exact mul_ne_zero hc (ht i hi)
  intro i hi
  have hv := fiber_coefficient (specialize_power (hs i) (ht i hi)) hlo
  rw [specialize_coeff, specialize_coeff] at hv
  rw [eval_mul, eval_C]
  exact hv

/-- Pure specializations at the marked U-coordinates force a fractional
    linear relation on all but at most u of the marks. -/
theorem pure_forces_mobius (hje : j ≤ e) (hx : Function.Injective x)
    (hfix : ∀ i, x i^(p^(e+e)) = x i)
    (hf : 0 < xdeg F) (hf' : xdeg F < p^j) (hu : F.natDegree ≤ u)
    (hs : ∀ i, eval (C (x i^(p^j))) F ∣ (X-C (x i))^b)
    (hub : u < p^(e-j+1))
    (hN : u*u + p^(e-j)*p^(e-j) + u < Fintype.card ι)
    (hN' : u*p^(j-1)+1 + u < Fintype.card ι) :
    ∃ T : Finset ι, Fintype.card ι ≤ T.card + u ∧
      HasMobius (fun i : T ↦ x i.val) (p^e) := by
  obtain ⟨k,A,B,T,hkj,hA,hB,hcnt,hb,h⟩ := extract_power hx hf hf' hu hs
  have hxs : Function.Injective fun i : T ↦ x i.val := hx.comp Subtype.val_injective
  by_cases hk : k = 0
  · simp only [hk, pow_zero, pow_one] at h
    refine ⟨T,hcnt,inverse_power hje hxs (fun i ↦ hfix i.val) hA hB
      (fun i ↦ hb i.val i.property) (fun i ↦ h i.val i.property) hub ?_⟩
    rw [Fintype.card_coe]
    omega
  · exfalso
    apply no_middle_power (by omega : 1 ≤ k) hkj hxs hA hB
      (fun i ↦ hb i.val i.property) (fun i ↦ h i.val i.property)
    rw [Fintype.card_coe]
    omega

end PaleyMixed

/-! Mixed factors of polynomial rows with a pointed relation at each mark. -/

noncomputable section
namespace PaleyMixed

open Polynomial Polynomial.Bivariate Finset PaleyRows

variable {K : Type*} [Field K] {ι : Type*} {p j e a b m u M D : ℕ}
  {x : ι → K} {V : Submodule K K[X][Y]} {F : K[X][Y]}

/-- The only pointed-row data needed to exclude common mixed factors. -/
def HasPointed (V : Submodule K K[X][Y]) (x : ι → K) (a b m : ℕ) : Prop :=
  ∀ i, ∃ R : K[X][Y], (Y-C (C (x i^a)))^m * R ∈ V ∧
    eval (C (x i^a)) R = -((X-C (x i))^b)

/-- The outer factor is irrelevant to an irreducible component of
    positive inner degree. -/
lemma fiber_of_pointed (hpt : HasPointed V x a b m)
    (hF : Irreducible F) (hf : 0 < xdeg F) (hdiv : ∀ P ∈ rowModule V, F ∣ P) :
    ∀ i, eval (C (x i^a)) F ∣ (X-C (x i))^b := by
  intro i
  obtain ⟨R,hR,he⟩ := hpt i
  have hd := hdiv _ (Submodule.subset_span hR)
  have hnd : ¬ F ∣ (Y-C (C (x i^a)))^m := by
    intro h
    have hl := xdeg_dvd (hF.prime.dvd_of_dvd_pow h) (X_sub_C_ne_zero _)
    rw [xdeg, xdeg, map_sub, swap_Y, swap_C_C, ← map_sub C, natDegree_C] at hl
    exact hf.not_ge hl
  have hr := (hF.prime.dvd_or_dvd hd).resolve_left hnd
  have hd' : eval (C (x i^a)) F ∣ eval (C (x i^a)) R := eval_dvd hr
  rwa [he, dvd_neg] at hd'

variable [Fintype ι] [Fact p.Prime] [CharP K p]

/-- A common mixed factor in the indicated degree range would give a
    forbidden fractional linear relation on almost all marks. -/
theorem no_mixed [Module.Finite K V] (hje : j ≤ e)
    (hx : Function.Injective x) (hfix : ∀ i, x i^(p^(e+e)) = x i)
    (hpt : HasPointed V x (p^j) b m)
    (hr : 0 < rowRank V) (hM : ∀ P ∈ V, xdeg P ≤ M) (hD : ∀ P ∈ V, P.natDegree ≤ D)
    (hMj : M < p^j) (hDu : D+1 ≤ rowRank V + u)
    (hub : u < p^(e-j+1))
    (hN : u*u + p^(e-j)*p^(e-j) + u < Fintype.card ι)
    (hN' : u*p^(j-1)+1 + u < Fintype.card ι)
    (hnm : ∀ T : Finset ι, Fintype.card ι ≤ T.card+u →
      ¬ HasMobius (fun i : T ↦ x i.val) (p^e)) :
    ∀ F : K[X][Y], Irreducible F → 0 < xdeg F → 0 < F.natDegree →
      (∀ P ∈ rowModule V, F ∣ P) → False := by
  intro F hF hf _ hdiv
  obtain ⟨hm,hd⟩ := mixed_factor_bounds V hr hM hD hF.ne_zero hdiv
  have hs := fiber_of_pointed hpt hF hf hdiv
  obtain ⟨T,ht,hmob⟩ := pure_forces_mobius hje hx hfix hf (hm.trans_lt hMj)
    (by omega : F.natDegree ≤ u) hs hub hN hN'
  exact hnm T ht hmob

end PaleyMixed

/-! Shifted spans of digit pairs carry the pointed data. -/

noncomputable section
namespace PaleyMixed

open Polynomial Polynomial.Bivariate PaleyRows PaleyShift PaleyDigits

variable {K : Type*} [Field K] {p j e d : ℕ} [CharP K p] [Fact p.Prime]

/-- Every shift stage of the polynomial pair construction has the
    pure-specialization input for mixed factor exclusion. -/
theorem pointed_shifts {ι : Type*} [Fintype ι] {x ε : ι → K} {A B : I p d → K[X]}
    (hp : 3 ≤ p) (hd : 2*d = p^e+1) (hj : 1 ≤ j) (hje : j ≤ e)
    (hx : Function.Injective x) (hs : d < Fintype.card ι)
    (hxy : ∀ i j, (x i - x j)^d = ε i * ε j * (x i^(p^e) - x j^(p^e))^d)
    (hA : ∀ i, (A i).support ⊆ J p d) (hB : ∀ i, (B i).support ⊆ J p d)
    (ha : ∀ i z, (A i).eval (x z) = ε z * (x z^(p^e)) ^ i.val)
    (hab : ∀ i z, (B i).eval (x z) = x z^(p^e) * (A i).eval (x z))
    (s : ℕ) :
    HasPointed (shifts ((Submodule.span K (Set.range fun i ↦ X^(p^e) * A i - B i)).map
      (blocks (p^j))) s) x (p^j) ((p^j+1)/2) ((p^(e-j)-1)/2) := by
  intro t
  obtain ⟨L,_,_,hr,_,_,_,he⟩ := pointed_factors hp hd hj hje hx hs hxy hA hB ha hab t
  have hm := mem_shifts hr (Nat.zero_le s)
  rw [mulX_zero, LinearMap.id_apply] at hm
  exact ⟨_,hm,he⟩

end PaleyMixed
