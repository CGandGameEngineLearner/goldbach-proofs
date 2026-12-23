import Conjectures.Bsd.LfunctionRational.Part14

noncomputable section
open Real Complex Polynomial Filter
namespace AtlasRSLocal

private lemma energy {t : ℝ} {u : ℕ → ℝ}
    (h0 : u 0 = 2) (h1 : u 1 = t)
    (hr : ∀ k, u (k+2) = t*u (k+1)-u k) (k : ℕ) :
    (u k)^2 + (u (k+1))^2-t*u k*u (k+1)=4-t^2 := by
  induction k with
  | zero => rw [h0,h1]; ring
  | succ k ih =>
    change (u (k+1))^2 + (u (k+2))^2-t*u (k+1)*u (k+2)=4-t^2
    rw [hr]
    linear_combination ih

private lemma squared_rec {t : ℝ} {u : ℕ → ℝ}
    (h0 : u 0 = 2) (h1 : u 1 = t)
    (hr : ∀ k, u (k+2) = t*u (k+1)-u k) (k : ℕ) :
    (u (k+2))^2-2 = (t^2-2)*((u (k+1))^2-2)-((u k)^2-2) := by
  rw [hr]
  linear_combination 2 * energy h0 h1 hr k

private def localPoly (d : ℝ) : Polynomial ℂ := (1-X)^2*(1-C (d:ℂ)*X+X^2)

private lemma hasSum_sq {t : ℝ} {u : ℕ → ℝ}
    (h0 : u 0 = 2) (h1 : u 1 = t)
    (hr : ∀ k, u (k+2) = t*u (k+1)-u k)
    (hb : ∀ k, |u k| ≤ 2) (z : ℂ) (hz : ‖z‖ < 1) :
    (localPoly (t^2-2)).eval z ≠ 0 ∧
      HasSum (fun k : ℕ => (u (k+1) : ℂ)^2*z^k)
      (-(localPoly (t^2-2)).derivative.eval z / (localPoly (t^2-2)).eval z) := by
  let d : ℂ := ((t^2-2 : ℝ) : ℂ)
  let v : ℕ → ℂ := fun k => (((u k)^2-2 : ℝ) : ℂ)
  have hv0 : v 0 = 2 := by norm_num [v,h0]
  have hv1 : v 1 = d := by simp [v,d,h1]
  have hvr (k : ℕ) : v (k+2) = d*v (k+1)-v k := by
    dsimp [v,d]; exact_mod_cast squared_rec h0 h1 hr k
  have hv2 : v 2 = d^2-2 := by rw [hvr 0, hv1,hv0]; ring
  have hbound (k : ℕ) : ‖v k‖ ≤ 2 := by
    dsimp [v]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    have h := sq_le_sq₀ (abs_nonneg (u k)) (by norm_num : (0:ℝ)≤2) |>.mpr (hb k)
    rw [sq_abs] at h
    constructor <;> nlinarith [sq_nonneg (u k)]
  have hs (j : ℕ) : Summable (fun k : ℕ => v (k+j)*z^k) := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left 2)
    intro k; rw [norm_mul,norm_pow]; gcongr; exact hbound _
  let S (j : ℕ) : ℂ := ∑' k : ℕ, v (k+j)*z^k
  have hshift (j : ℕ) : S j = v j + z*S (j+1) := by
    unfold S
    rw [Summable.tsum_eq_zero_add (hs j)]
    simp only [zero_add,pow_zero,mul_one,add_assoc,pow_succ]
    congr 1
    rw [← tsum_mul_left]
    congr 1
    ext k; ring
  have hS3 : S 3 = d*S 2-S 1 := by
    unfold S
    have heq (k : ℕ) : v (k+3)*z^k = d*(v (k+2)*z^k)-v (k+1)*z^k := by
      rw [show k+3=(k+1)+2 by omega,hvr]; ring
    simp_rw [heq]
    rw [Summable.tsum_sub ((hs 2).mul_left _) (hs 1),tsum_mul_left]
  let Q := 1-d*z+z^2
  have hS : Q*S 1 = d-2*z := by
    have hA := hshift 1
    have hB := hshift 2
    rw [hv1] at hA
    rw [hv2,hS3] at hB
    dsimp [Q]
    linear_combination (1-d*z)*hA + z*hB
  have hQ : Q ≠ 0 := by
    intro hq
    rw [hq,zero_mul] at hS
    have hd : d = 2*z := by linear_combination -hS
    have he : z^2=1 := by dsimp [Q] at hq; rw [hd] at hq; linear_combination -hq
    have hh := congrArg norm he
    rw [norm_pow,norm_one] at hh
    nlinarith [norm_nonneg z]
  have hz1 : 1-z≠0 := by
    intro h
    have he : z=1 := by linear_combination -h
    rw [he,norm_one] at hz
    exact (lt_irrefl _ hz)
  have hEval : (localPoly (t^2-2)).eval z = (1-z)^2*Q := by
    simp [localPoly,Q,d]
  refine ⟨by rw [hEval]; exact mul_ne_zero (pow_ne_zero _ hz1) hQ,?_⟩
  have hGF : S 1 = (d-2*z)/Q := (eq_div_iff hQ).mpr (by simpa [mul_comm] using hS)
  have hs1 : HasSum (fun k : ℕ => v (k+1)*z^k) (S 1) := (hs 1).hasSum
  have hgeo := (hasSum_geometric_of_norm_lt_one hz).mul_left (2:ℂ)
  have heq (k : ℕ) : (u (k+1):ℂ)^2*z^k = 2*z^k+v (k+1)*z^k := by
    dsimp [v]; push_cast; ring
  simp_rw [heq]
  convert hgeo.add hs1 using 1
  rw [hGF,hEval]
  have hder : (localPoly (t^2-2)).derivative.eval z = -2*(1-z)*Q + (1-z)^2*(-d+2*z) := by
    simp [localPoly,derivative_mul,derivative_pow,Q,d]
  rw [hder]
  field_simp
  ring


private def normU (p : ℕ → ℝ) (a s : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 2 else (2*p k-a*p (k-1))/s^k

private lemma normRec (p : ℕ → ℝ) (a s : ℝ) (hs : 0<s)
    (hp0 : p 0 = 1) (hp1 : p 1 = a)
    (hpr : ∀ k, p (k+2) = a*p (k+1)-s^2*p k) :
    normU p a s 0=2 ∧ normU p a s 1=a/s ∧
      ∀ k, normU p a s (k+2) = (a/s)*normU p a s (k+1)-normU p a s k := by
  let w (k : ℕ) := p k / s^k
  have hw0 : w 0 = 1 := by simp [w,hp0]
  have hw1 : w 1 = a/s := by simp [w,hp1]
  have hwr (k : ℕ) : w (k+2) = (a/s)*w (k+1)-w k := by
    dsimp [w]
    rw [hpr k, pow_succ s (k+1),pow_succ s k]
    field_simp
  have hlink (k : ℕ) : normU p a s (k+1)=2*w (k+1)-(a/s)*w k := by
    simp only [normU,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel, w, pow_succ s k]
    field_simp
  refine ⟨by simp [normU], by rw [hlink 0,hw0,hw1]; ring,?_⟩
  intro k
  cases k with
  | zero =>
    rw [show 0+2=1+1 by omega, hlink 1, hwr 0,hlink 0,hw0,hw1]
    norm_num [normU]; ring
  | succ k =>
    change normU p a s ((k+2)+1) = a/s*normU p a s ((k+1)+1)-normU p a s (k+1)
    rw [hlink (k+2), hlink (k+1), hlink k, show k+2+1=(k+1)+2 by omega, hwr (k+1), hwr k]
    ring

private lemma normU_bound (p : ℕ → ℝ) (a s : ℝ) (hs : 0<s)
    (hm : ∀ k, |p (k+1) - a/2*p k| ≤ s^(k+1)) :
    ∀ k, |normU p a s k| ≤ 2 := by
  intro k
  cases k with
  | zero => norm_num [normU]
  | succ k =>
    simp only [normU, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, abs_div,abs_of_pos (pow_pos hs _)]
    apply (div_le_iff₀ (pow_pos hs _)).mpr
    rw [show 2*p (k+1)-a*p k = 2*(p (k+1)-a/2*p k) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (hm k) (by norm_num)

private lemma trace_sq_bound {t : ℝ} (ht : |t| ≤ 2) : |t^2-2| ≤ 2 := by
  rw [abs_le]
  have htt := (sq_le_sq₀ (abs_nonneg t) (by norm_num : (0:ℝ)≤2)).mpr ht
  rw [sq_abs] at htt
  constructor <;> nlinarith [sq_nonneg t]

private def coeff (good : Nat.Primes → Prop) (u : Nat.Primes → ℕ → ℝ) (n : ℕ) : ℝ :=
  if h : Nat.Prime n.minFac then
    Set.indicator {q : Nat.Primes | good q}
      (fun q => ArithmeticFunction.vonMangoldt n*(u q (n.factorization q.val))^2)
      (⟨n.minFac,h⟩ : Nat.Primes)
  else 0

private lemma coeff_bounds (good : Nat.Primes → Prop) (u : Nat.Primes → ℕ → ℝ)
    (hb : ∀ q, good q → ∀ k, |u q k| ≤ 2) (n : ℕ) :
    0 ≤ coeff good u n ∧ coeff good u n ≤ 4*Real.log (n:ℝ) := by
  classical
  have hvm : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have hlog := hvm.trans (ArithmeticFunction.vonMangoldt_le_log (n := n))
  by_cases hp : Nat.Prime n.minFac
  · let q : Nat.Primes := ⟨n.minFac,hp⟩
    rw [coeff, dite_eq_left hp]
    by_cases hg : good q
    · rw [Set.indicator_of_mem (show q ∈ {q | good q} from hg)]
      refine ⟨mul_nonneg hvm (sq_nonneg _),?_⟩
      have hh := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤2)).mpr (hb q hg (n.factorization q.val))
      rw [sq_abs] at hh
      calc
        _ ≤ ArithmeticFunction.vonMangoldt n * 2^2 := mul_le_mul_of_nonneg_left hh hvm
        _ ≤ _ := by norm_num; linarith [ArithmeticFunction.vonMangoldt_le_log (n := n)]
    · rw [Set.indicator_of_notMem (show q ∉ {q | good q} from hg)]
      exact ⟨le_rfl, by positivity⟩
  · rw [coeff,dite_eq_right hp]
    exact ⟨le_rfl, by positivity⟩

private lemma coeff_nonprimepow (good : Nat.Primes → Prop) (u : Nat.Primes → ℕ → ℝ)
    (n : ℕ) (hn : ¬IsPrimePow n) : coeff good u n = 0 := by
  classical
  unfold coeff
  split
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]
    simp
  · rfl

private lemma coeff_good_pow (good : Nat.Primes → Prop) (u : Nat.Primes → ℕ → ℝ)
    (q : Nat.Primes) (hg : good q) (k : ℕ) :
    coeff good u (q.val^(k+1)) = Real.log (q.val : ℝ) * (u q (k+1))^2 := by
  have hmf := q.property.pow_minFac (Nat.add_one_ne_zero k)
  have hp : Nat.Prime (q.val^(k+1)).minFac := by rw [hmf]; exact q.property
  rw [coeff,dite_eq_left hp]
  have hq : (⟨(q.val^(k+1)).minFac,hp⟩ : Nat.Primes) = q := Subtype.ext hmf
  rw [hq, Set.indicator_of_mem (show q ∈ {q | good q} from hg),
    ArithmeticFunction.vonMangoldt_apply_pow (Nat.add_one_ne_zero k),
    ArithmeticFunction.vonMangoldt_apply_prime q.property, Nat.factorization_pow_self q.property]

private lemma coeff_bad_pow (good : Nat.Primes → Prop) (u : Nat.Primes → ℕ → ℝ)
    (q : Nat.Primes) (hg : ¬good q) (k : ℕ) :
    coeff good u (q.val^(k+1)) = 0 := by
  have hmf := q.property.pow_minFac (Nat.add_one_ne_zero k)
  have hp : Nat.Prime (q.val^(k+1)).minFac := by rw [hmf]; exact q.property
  rw [coeff,dite_eq_left hp]
  have hq : (⟨(q.val^(k+1)).minFac,hp⟩ : Nat.Primes) = q := Subtype.ext hmf
  rw [hq, Set.indicator_of_notMem (show q ∉ {q | good q} from hg)]
end AtlasRSLocal

open AtlasRSLocal OAI.NumberTheory.RankCircuits.XL.Classic

theorem Conjectures.Bsd.ClosureHwAtlasRsLocalStage : ∀ (A : OAI.NumberTheory.RankCircuits.XL.Classic.Atlas),
  let t : Nat.Primes → ℝ := fun q => (A.trace q : ℝ) / Real.sqrt (q.val : ℝ)
  let d : Nat.Primes → ℝ := fun q => t q ^ 2 - 2
  let u : Nat.Primes → ℕ → ℝ := fun q k =>
    if k = 0 then 2 else
      (2 * (A.pp q k : ℝ) - (A.trace q : ℝ) * (A.pp q (k - 1) : ℝ)) /
        Real.sqrt (q.val : ℝ) ^ k
  let P : Nat.Primes → Polynomial ℂ := fun q =>
    (1 - Polynomial.X)^2 *
      (1 - Polynomial.C (d q : ℂ) * Polynomial.X + Polynomial.X^2)
  let a : ℕ → ℝ := fun n =>
    if h : Nat.Prime n.minFac then
      Set.indicator {q : Nat.Primes | A.good q}
        (fun q => ArithmeticFunction.vonMangoldt n * (u q (n.factorization q.val))^2)
        (⟨n.minFac, h⟩ : Nat.Primes)
    else 0
  (∀ q : Nat.Primes, A.good q →
    u q 0 = 2 ∧ u q 1 = t q ∧
    ∀ k : ℕ, u q (k+2) = t q * u q (k+1) - u q k) ∧
  (∀ q : Nat.Primes, A.good q →
    |d q| ≤ 2 ∧ ∀ k : ℕ, |u q k| ≤ 2) ∧
  (∀ q : Nat.Primes, A.good q → ∀ k : ℕ,
    (u q (k+2))^2 - 2 =
      d q * ((u q (k+1))^2 - 2) - ((u q k)^2 - 2)) ∧
  (∀ q : Nat.Primes, A.good q → ∀ z : ℂ, ‖z‖ < 1 →
    (P q).eval z ≠ 0 ∧
    HasSum (fun k : ℕ => (u q (k+1) : ℂ)^2 * z^k)
      (-(P q).derivative.eval z / (P q).eval z)) ∧
  ((∀ n : ℕ, 0 ≤ a n ∧ a n ≤ 4 * Real.log (n : ℝ)) ∧
    (∀ n : ℕ, ¬IsPrimePow n → a n = 0) ∧
    (∀ q : Nat.Primes, A.good q → ∀ k : ℕ,
      a (q.val^(k+1)) = Real.log (q.val : ℝ) * (u q (k+1))^2) ∧
    (∀ q : Nat.Primes, ¬A.good q → ∀ k : ℕ, a (q.val^(k+1)) = 0) ∧
    (∀ q : Nat.Primes, A.good q →
      a q.val = Real.log (q.val : ℝ) * (A.trace q : ℝ)^2 / (q.val : ℝ))) := by
  intro A
  let t (q : Nat.Primes) : ℝ := (A.trace q : ℝ)/Real.sqrt (q.val : ℝ)
  let u (q : Nat.Primes) : ℕ → ℝ := normU (fun k => (A.pp q k : ℝ)) (A.trace q : ℝ)
    (Real.sqrt (q.val : ℝ))
  have hpos (q : Nat.Primes) : 0 < Real.sqrt (q.val : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast q.property.pos)
  have hrec (q : Nat.Primes) (hq : A.good q) :
      u q 0=2 ∧ u q 1=t q ∧ ∀ k : ℕ, u q (k+2) = t q*u q (k+1)-u q k := by
    apply normRec _ _ _ (hpos q) (by simp) (by simp)
    intro k
    rw [Atlas.pp]
    simp [Atlas.det,hq,Real.sq_sqrt (by positivity : 0 ≤ (q.val:ℝ))]
  have hu (q : Nat.Primes) (hq : A.good q) : ∀ k, |u q k| ≤ 2 :=
    normU_bound _ _ _ (hpos q) (A.pp_midpoint q hq)
  have ht (q : Nat.Primes) : |t q| ≤ 2 := by
    dsimp [t]
    rw [abs_div,abs_of_pos (hpos q)]
    exact (div_le_iff₀ (hpos q)).mpr (A.trace_bound q)
  refine ⟨hrec, ?_, ?_, ?_, ?_⟩
  · intro q hq
    exact ⟨trace_sq_bound (ht q),hu q hq⟩
  · intro q hq k
    obtain ⟨hzero,hone,hr⟩ := hrec q hq
    exact squared_rec hzero hone hr k
  · intro q hq z hz
    obtain ⟨hzero,hone,hr⟩ := hrec q hq
    exact hasSum_sq hzero hone hr (hu q hq) z hz
  · refine ⟨coeff_bounds A.good u hu, coeff_nonprimepow A.good u, coeff_good_pow A.good u,
      coeff_bad_pow A.good u, ?_⟩
    intro q hq
    change coeff A.good u q.val = _
    have h := coeff_good_pow A.good u q hq 0
    rw [zero_add,pow_one,(hrec q hq).2.1] at h
    rw [h]
    dsimp [t]
    rw [div_pow, Real.sq_sqrt (by positivity : 0≤(q.val:ℝ))]
    ring
