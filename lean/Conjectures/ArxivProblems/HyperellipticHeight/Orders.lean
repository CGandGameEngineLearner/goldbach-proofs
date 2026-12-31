import Mathlib
import Conjectures.ArxivProblems.HyperellipticHeight.Graphs

/-!
# Simultaneous divisibility

Measure contact on two graphs together. Compare auxiliary choices,
control factors at nonrational roots and express the two successive
conditions by coefficient maps.
-/

/-! Testing equal orders on both graphs. A single test per graph suffices. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q k a b j : ℕ}

namespace Deck

variable {A : Deck K q k} {H V W : Rad A.U}

def Test (A : Deck K q k) (V : Rad A.U) : Prop :=
  ∀ i, A.probe i V ≠ 0 ∧ A.probe i (star V) = 0

def Level (A : Deck K q k) (j : ℕ) (H : Rad A.U) : Prop :=
  ∀ V, A.Test V → put A.U (cross K q ^ j) ∣ H * V^j

def Quiet (A : Deck K q k) (j : ℕ) (i : Bool) (H : Rad A.U) : Prop :=
  ∀ V, A.Test V → ∀ Z, H * V^j = put A.U (cross K q ^ j) * Z → A.probe i Z = 0

lemma level_zero (A : Deck K q k) (H : Rad A.U) : A.Level 0 H := by
  intro V _
  rw [pow_zero,map_one]
  exact one_dvd _

lemma compare (i : Bool) {Z Z' : Rad A.U}
    (hv : H * V^j = put A.U (cross K q ^ j) * Z)
    (hw : H * W^j = put A.U (cross K q ^ j) * Z') :
    A.probe i Z * (A.probe i W)^j = A.probe i Z' * (A.probe i V)^j := by
  have hh : Z * W^j = Z' * V^j := by
    apply put_cancel (pow_ne_zero j (cross_ne K q))
    rw [← mul_assoc,← mul_assoc,← hv,← hw]
    ac_rfl
  rw [← map_pow,← map_pow,← map_mul,← map_mul,hh]

lemma quiet_of_one {Z : Rad A.U} {i : Bool} (ht : A.Test V)
    (hv : H * V^j = put A.U (cross K q ^ j) * Z)
    (hz : A.probe i Z = 0) : A.Quiet j i H := by
  intro W _ Z' hw
  have h := compare (A := A) i hv hw
  rw [hz,zero_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (pow_ne_zero j (ht i).1)

lemma rise (hl : A.Level j H) (h0 : A.Quiet j false H) (h1 : A.Quiet j true H) :
    A.Level (j+1) H := by
  intro V ht
  obtain ⟨Z,hz⟩ := hl V ht
  have h : put A.U (cross K q) ∣ Z*V := by
    apply A.detect
    intro i
    have hq : A.Quiet j i H := by cases i; exact h0; exact h1
    have hs : star (Z*V) = star V * star Z := star_mul Z V
    rw [map_mul, hq V ht Z hz, hs,map_mul,(ht i).2,zero_mul,zero_mul]
    exact ⟨rfl,rfl⟩
  rw [pow_succ,map_mul,pow_succ,← mul_assoc,hz,mul_assoc]
  exact mul_dvd_mul_left _ h

end Deck

lemma scalar_pair {U : K[X][Y]} (x : K) (H : Rad U) :
    x • H = put U (C (C x)) * H := by
  apply QuadraticAlgebra.ext
  · rw [QuadraticAlgebra.re_smul,put_re,Algebra.smul_def]
    rfl
  rw [QuadraticAlgebra.im_smul,put_im,Algebra.smul_def]
  rfl

lemma put_quotient {V : Type*} [AddCommGroup V] [Module K V] {U : K[X][Y]}
    {L : K[X][Y]} (hL : L ≠ 0) (T : Rad U) (M : V →ₗ[K] Rad U)
    (h : ∀ v, put U L ∣ M v * T) :
    ∃ B : V →ₗ[K] Rad U, ∀ v, M v * T = put U L * B v := by
  choose g hg using h
  have hadd (v w : V) : g (v+w) = g v + g w := by
    apply put_cancel hL
    rw [← hg,mul_add,← hg,← hg,map_add,add_mul]
  have hsmul (x : K) (v : V) : g (x • v) = x • g v := by
    apply put_cancel hL
    rw [← hg, map_smul, scalar_pair, scalar_pair, mul_left_comm (put U L), ← hg,
      mul_assoc]
  exact ⟨{ toFun := g, map_add' := hadd, map_smul' := hsmul },hg⟩

namespace Deck

variable {A : Deck K q k} {V : Rad A.U}

lemma Level.linear {Z : Type*} [AddCommGroup Z] [Module K Z] {M : Z →ₗ[K] Rad A.U}
    (h : ∀ v, A.Level j (M v)) (ht : A.Test V) :
    ∃ B : Z →ₗ[K] Rad A.U,
      ∀ v, M v * V^j = put A.U (cross K q ^ j) * B v :=
  put_quotient (pow_ne_zero j (cross_ne K q)) _ _ (fun v => h v V ht)

end Deck
end PaleyWeil

end

/-! Cancellation away from both graph factors and the norm bound. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q k a b j : ℕ} {P Q : K[X][Y]}

def Away (q : ℕ) (P : K[X][Y]) := ∀ i, readAt q i P ≠ 0

lemma Away.power (h : Away q P) (n : ℕ) : Away q (P^n) := by
  intro i
  rw [map_pow]
  exact pow_ne_zero n (h i)

lemma Away.cancel (hp : Away q P) (hq : 1 < q) (hd : cross K q ^ j ∣ P * Q) :
    cross K q ^ j ∣ Q := by
  induction j generalizing Q with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ j ih =>
    have h := (dvd_pow_self (cross K q) (Nat.succ_ne_zero j)).trans hd
    have he (i : Bool) : readAt q i Q = 0 := by
      have hc : readAt q i (cross K q) = 0 := by
        cases i
        · exact (graph_zero K q).1
        exact (graph_zero K q).2
      have ht := map_dvd (readAt q i) h
      rw [hc,zero_dvd_iff,map_mul] at ht
      exact (mul_eq_zero.mp ht).resolve_left (hp i)
    obtain ⟨R,hR⟩ := cross_of_zero hq (he false) (he true)
    rw [pow_succ',hR,mul_left_comm] at hd
    rw [pow_succ',hR]
    exact mul_dvd_mul_left _ (ih ((mul_dvd_mul_iff_left (cross_ne K q)).mp hd))

lemma Away.remove (hp : Away q P) (hq : 1 < q) (hd : P ∣ cross K q ^ j * Q) :
    P ∣ Q := by
  obtain ⟨R,hr⟩ := hd
  obtain ⟨S,hs⟩ := hp.cancel hq (show cross K q ^ j ∣ P*R from ⟨Q,hr.symm⟩)
  refine ⟨S,mul_left_cancel₀ (pow_ne_zero j (cross_ne K q)) ?_⟩
  rw [hr,hs,mul_left_comm]

lemma Away.pair (hp : Away q P) (hq : 1 < q) {U : K[X][Y]} {H : Rad U}
    (h : put U P ∣ put U (cross K q ^ j) * H) :
    put U P ∣ H := by
  rw [put_dvd,put_re,put_im] at h
  exact put_dvd.mpr ⟨hp.remove hq h.1,hp.remove hq h.2⟩

namespace Deck

variable {A : Deck K q k} {H V Z : Rad A.U}

lemma Test.away (ht : A.Test V) (j : ℕ) : Away q (V^j).re := by
  intro i hz
  by_cases hj : j=0
  · rw [hj,pow_zero,QuadraticAlgebra.re_one,map_one] at hz
    exact one_ne_zero hz
  have hzero : A.probe i (star (V^j))=0 := by
    have hs : star (V^j) = star V ^ j := star_pow V j
    rw [hs,map_pow,(ht i).2,zero_pow hj]
  change atRoot _ _ (A.eq i) (star (V^j)) = 0 at hzero
  rw [atRoot_star,hz,zero_sub,neg_eq_zero] at hzero
  apply pow_ne_zero j (ht i).1
  rw [← map_pow,probe_def,hz,hzero,add_zero]

lemma Level.restrict {R : K[X][Y]} {Z : Rad A.U}
    (h : A.Level j H) (ht : A.Test V)
    (hs : put A.U R = H * Z) :
    cross K q ^ j ∣ R := by
  obtain ⟨W,hw⟩ := h V ht
  have he : put A.U R * V^j = put A.U (cross K q ^ j) * (W * Z) := by
    rw [← mul_assoc, ← hw, hs]
    ac_rfl
  have hr := congrArg QuadraticAlgebra.re he
  rw [put_re,put_re] at hr
  exact (ht.away j).cancel A.big ⟨_, (mul_comm _ _).trans hr⟩

lemma Level.norm_dvd (h : A.Level j H) (ht : A.Test V) :
    cross K q ^ j ∣ H.norm :=
  h.restrict ht (QuadraticAlgebra.algebraMap_norm_eq_mul_star H)

end Deck
end PaleyWeil

end

/-! Weighted degree bounds on quadratic sections and on their leading restrictions. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q k a b j : ℕ}

lemma remove_box {P : K[X][Y]} (hq : 0 < q)
    (h : cross K q ^ j * P ∈ box K a) :
    P ∈ box K (a-j*(q+1)) := by
  by_cases hp : P=0
  · rw [hp]; exact (box K _).zero_mem
  obtain ⟨hy,hx⟩ := cross_degree K hq
  have hn := pow_ne_zero j (cross_ne K q)
  rw [mem_box,xdeg,map_mul,natDegree_mul ((map_ne_zero_iff _ swap.injective).mpr hn)
        ((map_ne_zero_iff _ swap.injective).mpr hp),natDegree_mul hn hp,
        map_pow,natDegree_pow,natDegree_pow,hy] at h
  change (swap (cross K q)).natDegree = _ at hx
  rw [hx] at h
  change (swap P).natDegree ≤ _ ∧ P.natDegree ≤ _
  omega

namespace Deck

variable {A : Deck K q k} {H V Z : Rad A.U}

structure Fits (A : Deck K q k) (a : ℕ) (H : Rad A.U) : Prop where
  lo : k ≤ a
  fst : H.re ∈ box K a
  snd : H.im ∈ box K (a-k)

lemma Fits.star (h : A.Fits a H) : A.Fits a (star H) := by
  exact ⟨h.lo, by rw [star_pair]; exact h.fst,
    by rw [QuadraticAlgebra.im_star]; exact (box K _).neg_mem h.snd⟩

lemma Fits.mul (h : A.Fits a H) (v : A.Fits b V) : A.Fits (a+b) (H*V) := by
  have ha := h.lo
  have hb := v.lo
  constructor
  · omega
  · rw [QuadraticAlgebra.re_mul]
    apply (box K _).add_mem (mul_mem_box h.fst v.fst)
    have t := mul_mem_box (mul_mem_box A.ht h.snd) v.snd
    rwa [show k+k+(a-k)+(b-k) = a+b by omega] at t
  rw [QuadraticAlgebra.im_mul,zero_mul,zero_mul,add_zero]
  apply (box K _).add_mem
  · rw [show a+b-k=a+(b-k) by omega]
    exact mul_mem_box h.fst v.snd
  rw [show a+b-k=a-k+b by omega]
  exact mul_mem_box h.snd v.fst

lemma Fits.shift (h : A.Fits a H) (v : A.Fits b V) (j : ℕ) :
    A.Fits (a+j*b) (H*V^j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Nat.succ_mul,← add_assoc,pow_succ,← mul_assoc]
    exact ih.mul v

lemma Fits.norm (h : A.Fits a H) : H.norm ∈ box K (a+a) := by
  have hh := (h.mul h.star).fst
  rwa [← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
       QuadraticAlgebra.algebraMap_re] at hh

lemma Fits.divide (h : A.Fits a H) (v : A.Fits b V) (hb : q+1 ≤ b)
    (he : H*V^j = put A.U (cross K q ^ j) * Z) :
    A.Fits (a+j*(b-(q+1))) Z := by
  have t := h.shift v j
  rw [he] at t
  have r := t.fst
  have s := t.snd
  rw [put_re] at r
  rw [put_im] at s
  have h0 : 0 < q := lt_trans Nat.zero_lt_one A.big
  have le := Nat.mul_le_mul_left j hb
  refine ⟨h.lo.trans (Nat.le_add_right _ _),?_,?_⟩
  · convert remove_box h0 r using 2
    rw [Nat.mul_sub]; omega
  convert remove_box h0 s using 2
  rw [Nat.mul_sub]; omega

lemma Fits.height (h : A.Fits a H) (i : Bool) :
    (A.probe i H).natDegree ≤ (q+1)*a := by
  have hs := h.lo
  rw [probe_def]
  apply (natDegree_add_le _ _).trans
  refine max_le (read_box h.fst _ _) (natDegree_mul_le.trans ?_)
  apply (Nat.add_le_add (A.deg i) (read_box h.snd q i)).trans
  rw [← Nat.mul_add,Nat.add_sub_of_le hs]

end Deck
end PaleyWeil

end

/-! Two independent sources of forced divisors in the polynomial images. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q k a b j : ℕ}

namespace Deck

variable {A : Deck K q k} {H V W : Rad A.U}

lemma branch_orders {P : K[X][Y]} (hp : P ∣ A.U) (hr : P ∣ V.re)
    (H : Rad A.U) (j : ℕ) :
    P^((j+1)/2) ∣ (H*V^j).re ∧ P^(j/2) ∣ (H*V^j).im := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,← mul_assoc,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul (H*V^j) V,
        zero_mul,zero_mul,add_zero]
    have he : (j+1+1)/2 = j/2+1 := by omega
    have more : P^(j/2) ∣ (H*V^j).re :=
      (pow_dvd_pow P (by omega : j/2 ≤ (j+1)/2)).trans ih.1
    have h1 : P^(j/2+1) ∣ (H*V^j).im * V.re := by
      rw [pow_succ]
      exact mul_dvd_mul ih.2 hr
    refine ⟨?_,dvd_add (ih.1.mul_right _) ((pow_dvd_pow P (by omega : (j+1)/2 ≤ j/2+1)).trans h1)⟩
    rw [he]
    apply dvd_add
    · rw [pow_succ]
      exact mul_dvd_mul more hr
    rw [pow_succ']
    exact (mul_dvd_mul hp ih.2).mul_right _

lemma forced_branch {i : Bool} {P : K[X][Y]} {Z : Rad A.U}
    (ha : Away q P) (hp : P ∣ A.U) (hr : P ∣ V.re)
    (hd : readAt q i P ∣ A.root i)
    (he : H * V^j = put A.U (cross K q ^ j) * Z) :
    (readAt q i P)^((j+1)/2) ∣ A.probe i Z := by
  obtain ⟨r,s⟩ := branch_orders hp hr H j
  rw [he,put_re] at r
  rw [he,put_im] at s
  have r' := map_dvd (readAt q i) ((ha.power _).remove A.big r)
  have s' := map_dvd (readAt q i) ((ha.power _).remove A.big s)
  rw [map_pow] at r' s'
  rw [probe_def]
  apply dvd_add r'
  apply (pow_dvd_pow _ (by omega : (j+1)/2 ≤ j/2+1)).trans
  rw [pow_succ']
  exact mul_dvd_mul hd s'

lemma forced_aux {i : Bool} {R R' D : K[X]} {Z : Rad A.U}
    (hl : A.Level j H) (ht : A.Test V) (hw : A.Test W)
    (hc : IsCoprime R R')
    (hv : A.probe i V = D*R) (hu : A.probe i W = D*R')
    (hz : H * V^j = put A.U (cross K q ^ j) * Z) :
    R^j ∣ A.probe i Z := by
  obtain ⟨Z',hz'⟩ := hl W hw
  have h := compare (A := A) i hz hz'
  have hD : D ≠ 0 := (mul_ne_zero_iff.mp (hv ▸ (ht i).1 : D*R ≠ 0)).1
  rw [hu,hv,mul_pow,mul_pow,mul_left_comm,mul_left_comm (A.probe i Z')] at h
  have e := mul_left_cancel₀ (pow_ne_zero j hD) h
  exact (hc.pow (m := j) (n := j)).dvd_of_dvd_mul_right ⟨_,e.trans (mul_comm _ _)⟩

end Deck
end PaleyWeil

end

/-! Polynomial data for the two projections and their common fibers. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q k a b j : ℕ}

namespace Deck

variable {A : Deck K q k} {H V W : Rad A.U}

variable {l h r t : ℕ} {i : Bool}

/-- The two test sections on a graph have relatively prime auxiliary
multipliers. Only the first section needs a degree bound. -/
structure Sample (A : Deck K q k) (i : Bool) (l h r : ℕ) where
  V : Rad A.U
  W : Rad A.U
  tv : A.Test V
  tw : A.Test W
  fits : A.Fits l V
  P : K[X][Y]
  away : Away q P
  rad : P ∣ A.U
  real : P ∣ V.re
  root : readAt q i P ∣ A.root i
  hp : (readAt q i P).natDegree = h
  np : ∀ z : K, (readAt q i P).eval z ≠ 0
  R : K[X]
  R' : K[X]
  D : K[X]
  rel : IsCoprime R R'
  relP : IsCoprime R (readAt q i P)
  v : A.probe i V = D*R
  w : A.probe i W = D*R'
  deg : R.natDegree = r
  nr : ∀ z : K, R.eval z ≠ 0

namespace Sample

variable (T : A.Sample i l h r)

def factor (j : ℕ) : K[X] := T.R^j * (readAt q i T.P)^((j+1)/2)

lemma divides {Z : Rad A.U} (hl : A.Level j H)
    (he : H * T.V^j = put A.U (cross K q ^ j) * Z) :
    T.factor j ∣ A.probe i Z :=
  T.relP.pow.mul_dvd
    (forced_aux hl T.tv T.tw T.rel T.v T.w he)
    (forced_branch T.away T.rad T.real T.root he)

lemma free (j : ℕ) (x : K) : (T.factor j).eval x ≠ 0 := by
  rw [factor,eval_mul,eval_pow,eval_pow]
  exact mul_ne_zero (pow_ne_zero _ (T.nr x)) (pow_ne_zero _ (T.np x))

lemma factor_degree (j : ℕ) : (T.factor j).natDegree = j*r+((j+1)/2)*h := by
  have ht : T.factor j ≠ 0 := fun e => T.free j 0 (by rw [e,eval_zero])
  rw [factor] at ht ⊢
  obtain ⟨hr,hp⟩ := mul_ne_zero_iff.mp ht
  rw [natDegree_mul hr hp,natDegree_pow,natDegree_pow,T.deg,T.hp]

end Sample

/-- Simultaneous restrictions, including the possible agreement at infinity. -/
structure Data (A : Deck K q k) (l h r t : ℕ) where
  large : q+1 ≤ l
  sample : ∀ i : Bool, A.Sample i l h r
  common : Finset K
  val : ∀ z ∈ common, ∀ H : Rad A.U,
    A.probe false H = 0 → (A.probe true H).eval z = 0
  size : common.card ≤ t
  top : common.card < t → t=common.card+1 ∧
    ∀ {a : ℕ} {H : Rad A.U}, A.Fits a H →
      (A.probe false H).coeff ((q+1)*a) = (A.probe true H).coeff ((q+1)*a)

end Deck
end PaleyWeil

end

/-! Counting only coefficients above the forced zeros. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q k a h r l j t : ℕ}

lemma branch_deg (S : Finset K) : (branch S).natDegree = S.card := by
  rw [branch,natDegree_prod_of_monic]
  · simp
  exact fun i _ => monic_X_sub_C i

lemma forced_low {f D : K[X]} {S : Finset K} (hd : D ∣ f)
    (hn : ∀ x ∈ S, D.eval x ≠ 0) (hs : ∀ x ∈ S, f.eval x = 0)
    (hf : f ≠ 0) : D.natDegree + S.card ≤ f.natDegree := by
  obtain ⟨g,rfl⟩ := hd
  obtain ⟨hD,hg⟩ := mul_ne_zero_iff.mp hf
  have hb : branch S ∣ g := by
    apply branch_dvd
    intro x hx
    have hz := hs x hx
    rw [eval_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (hn x hx)
  rw [natDegree_mul hD hg]
  exact Nat.add_le_add_left ((branch_deg S).ge.trans (natDegree_le_of_dvd hb hg)) _

lemma detect_coefficients {f : K[X]} {d b n : ℕ}
    (lo : f ≠ 0 → b+n ≤ f.natDegree)
    (hi : f.natDegree ≤ d) (ht : n < t → t=n+1 ∧ f.coeff d=0)
    (hz : ∀ i : Fin (d+1-b-t), f.coeff (b+n+i.val)=0) : f=0 := by
  by_contra hn
  have hlo := lo hn
  have hu : f.natDegree + (t-n) ≤ d := by
    by_cases he : n < t
    · obtain ⟨he,ht⟩ := ht he
      have hh := top_zero hn hi ht
      omega
    omega
  have hh := hz ⟨f.natDegree-(b+n),by omega⟩
  dsimp only at hh
  rw [Nat.add_sub_of_le hlo,coeff_natDegree,leadingCoeff_eq_zero] at hh
  exact hn hh

namespace Deck

def cost (q l h r a j t : ℕ) : ℕ :=
  (q+1)*(a+j*(l-(q+1)))+1-(j*r+((j+1)/2)*h)-t

variable {A : Deck K q k} {H Z : Rad A.U}

lemma Sample.low {i : Bool} {S : Finset K} (T : A.Sample i l h r)
    (hl : A.Level j H) (he : H * T.V^j = put A.U (cross K q ^ j) * Z)
    (hs : ∀ x ∈ S, (A.probe i Z).eval x = 0) (hn : A.probe i Z ≠ 0) :
    j*r+((j+1)/2)*h+S.card ≤ (A.probe i Z).natDegree := by
  rw [← T.factor_degree]
  exact forced_low (T.divides hl he) (fun x _ => T.free j x) hs hn

lemma Data.first (D : A.Data l h r t)
    (hf : A.Fits a H) (hl : A.Level j H)
    (he : H*(D.sample false).V^j = put A.U (cross K q ^ j) * Z)
    (hz : ∀ i : Fin (cost q l h r a j 0),
      (A.probe false Z).coeff (j*r+((j+1)/2)*h+i.val) = 0) :
    A.Quiet j false H := by
  have hu := (hf.divide (D.sample false).fits D.large he).height false
  refine quiet_of_one (D.sample false).tv he ?_
  refine detect_coefficients (b := j*r+((j+1)/2)*h) (n := 0) (t := 0) ?_ hu
    (by omega) ?_
  · intro hn
    have ht := natDegree_le_of_dvd ((D.sample false).divides hl he) hn
    rwa [Sample.factor_degree] at ht
  simp only [add_zero]
  exact hz

lemma Data.second (D : A.Data l h r t)
    (hf : A.Fits a H) (hl : A.Level j H) (h0 : A.Quiet j false H)
    (he : H*(D.sample true).V^j = put A.U (cross K q ^ j) * Z)
    (hz : ∀ i : Fin (cost q l h r a j t),
      (A.probe true Z).coeff (j*r+((j+1)/2)*h+D.common.card+i.val) = 0) :
    A.Quiet j true H := by
  have hu := hf.divide (D.sample true).fits D.large he
  have hv := h0 _ (D.sample true).tv Z he
  have hc (x : K) (hx : x ∈ D.common) := D.val x hx Z hv
  apply quiet_of_one (D.sample true).tv he
  refine detect_coefficients ((D.sample true).low hl he hc) (hu.height true) (t := t) ?_ hz
  intro hlt
  obtain ⟨ht,heq⟩ := D.top hlt
  exact ⟨ht,by rw [← heq hu,hv,coeff_zero]⟩

end Deck
end PaleyWeil

end
