import Mathlib
import Conjectures.ArxivProblems.HyperellipticHeight.Descent

/-!
# Rational branch points and the common difference character

Transport the identity through extension of scalars. For odd degree
the leading coefficients on the finite branch lines compare all
differences, including pairs that share no vertex.
-/

/-! Base change preserves the two graph orders and the primitive coordinate. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q d k v w : ℕ} {F G : K[X]} {A B : K[X][Y]}

variable {M : Type*} [Field M] (ι : K →+* M)

def extend : K[X][Y] →+* M[X][Y] := mapRingHom (mapRingHom ι)

lemma extend_C (J : K[X]) : extend ι (C J) = C (J.map ι) := by
  change (C J).map (mapRingHom ι) = _
  rw [Polynomial.map_C,coe_mapRingHom]

lemma extend_Y : extend ι Y = Y := Polynomial.map_X _

lemma extend_swap (P : K[X][Y]) : extend ι (swap P) = swap (extend ι P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add,hP,hQ]
  | monomial n J =>
    have hc : extend ι (swap (C J)) = swap (C (J.map ι)) := by
      rw [swap_C,swap_C]
      have h : (mapRingHom ι).comp C = (C : M →+* M[X]).comp ι := by
        ext x
        rw [RingHom.comp_apply,RingHom.comp_apply,coe_mapRingHom,Polynomial.map_C]
      change (J.map C).map _ = _
      rw [Polynomial.map_map,h,Polynomial.map_map]
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,swap_Y,map_mul,hc,
        map_pow,extend_C,Polynomial.map_X,map_mul,extend_C,map_pow,extend_Y,
        map_mul,map_pow,swap_Y]

lemma extend_grid (F G : K[X]) : extend ι (grid F G) = grid (F.map ι) (G.map ι) := by
  rw [grid,grid,map_mul,extend_C,extend_swap,extend_C]

lemma extend_cross (q : ℕ) : extend ι (cross K q) = cross M q := by
  have ha : extend ι (axis K q) = axis M q := by
    rw [axis,axis,map_sub,extend_Y,extend_C,Polynomial.map_pow,Polynomial.map_X]
  rw [cross,cross,map_mul,map_neg,extend_swap,ha]

lemma read_extend (q : ℕ) (i : Bool) (P : K[X][Y]) :
    readAt q i (extend ι P) = (readAt q i P).map ι := by
  have h (Q : K[X][Y]) : collapse q (extend ι Q) = (collapse q Q).map ι := by
    have e := map_mapRingHom_eval_map ι Q (X^q)
    rw [Polynomial.map_pow,Polynomial.map_X] at e
    exact e
  cases i
  · exact h P
  rw [read_last,← extend_swap,h,read_last]

lemma CrossNorm.extend_field (H : CrossNorm q v F G) :
    CrossNorm q v (F.map ι) (G.map ι) := by
  obtain ⟨P,Q,hp,he⟩ := H
  refine ⟨extend ι P,extend ι Q,?_,?_⟩
  · intro i
    rw [read_extend]
    exact (Polynomial.map_ne_zero_iff ι.injective).mpr (hp i)
  have hh := congrArg (extend ι) he
  rwa [map_sub,map_pow,map_mul,map_pow,map_pow,extend_grid,extend_cross] at hh
end PaleyWeil

end

/-! From the odd norm on the geometric fiber to rational splitting. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] {q d k v w : ℕ} {F G : K[X]} {A B : K[X][Y]}

variable {M : Type*} [Field M] [IsAlgClosed M] {p n : ℕ}

lemma over_closure [Fact p.Prime] [CharP K p] (ι : K →+* M)
    (ho : ringChar K ≠ 2) (hq : 1 < q) (hpow : q=p^n)
    (hf : F.Separable) (hg : G.Separable) (hs : 5 ≤ F.natDegree) (ht : 5 ≤ G.natDegree)
    (he : ∃ v, 0 < v ∧ CrossNorm q v F G) :
    ∃ v, Odd v ∧ CrossNorm q v (F.map ι) (G.map ι) := by
  have : CharP M p := charP_of_injective_ringHom ι.injective p
  have h2 : ringChar M ≠ 2 := by rw [ringChar.eq M p,← ringChar.eq K p];exact ho
  have hi : Function.Injective (fun x : M => x^q) := by
    rw [hpow]
    exact (iterateFrobenius M p n).injective
  obtain ⟨v,hv,h⟩ := he
  refine descend h2 hq hi hf.map hg.map ?_ ?_ ⟨v,hv,h.extend_field ι⟩
  · rwa [natDegree_map_eq_of_injective ι.injective]
  rwa [natDegree_map_eq_of_injective ι.injective]

lemma splits_from_norm [Fintype K] {G : M[X]} (ι : K →+* M) (hc : Fintype.card K=q*q)
    (hf : F.Separable) (hv : Odd v) (H : CrossNorm q v (F.map ι) G) :
    F.Splits := by
  have hs : (X^(q*q)-X : K[X]).Splits := by
    rw [splits_iff_card_roots,← hc,FiniteField.roots_X_pow_card_sub_X,card_val,card_univ,
      natDegree_X_pow_sub_X Fintype.one_lt_card]
  have hn := X_pow_sub_X_ne_zero (R := K) (show 1 < q*q by rw [← hc];exact Fintype.one_lt_card)
  apply hs.of_dvd hn
  rw [← Polynomial.map_dvd_map' ι]
  have hn' := (Polynomial.map_ne_zero_iff ι.injective).mpr hn
  have hf' : (F.map ι).Separable := hf.map
  refine (IsAlgClosed.splits _).dvd_of_roots_le_roots hf'.ne_zero
    ((Multiset.le_iff_subset (nodup_roots hf')).mpr ?_)
  intro z hz
  obtain ⟨A,B,_,hA⟩ := H
  have hr := rational_line hv (show (F.map ι).eval z = 0 from
    (mem_roots hf'.ne_zero).mp hz) hA
  apply (mem_roots hn').mpr
  rw [IsRoot.def,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,eval_sub,
    eval_X_pow,eval_X,pow_mul,hr,sub_self]
end PaleyWeil

end

/-! Converting an odd power at the two graphs to a quadratic sign. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q d k a b h u x δ : ℕ} {F G : K[X]}

/-- Every oriented difference on the support has the same quadratic sign. -/
def Uniform (S : Finset K) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ z ∈ S, ∀ t ∈ S, z ≠ t →
    quadraticChar K (x-y) = quadraticChar K (z-t)

lemma cast_char {M : Type*} [Field M] (ι : K →+* M) (ho : ringChar K ≠ 2)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (he : ι (quadraticChar K x) = ι (quadraticChar K y)) :
    quadraticChar K x = quadraticChar K y := by
  have h (a : K) (ha : a ≠ 0) : quadraticChar K a ∈ ({0,1,-1} : Set ℤ) :=
    Or.inr (quadraticChar_dichotomy ha)
  exact Int.cast_injOn_of_ringChar_ne_two ho (h x hx) (h y hy) (ι.injective he)

namespace SquareField

variable (L : SquareField K q d)

omit [DecidableEq K] in
include L in
lemma half_field : q*d = Fintype.card K / 2 + d := by
  have hq := L.big
  have hh := L.half
  have ht : 2*(q*d)+1=q*q+2*d := by
    linarith only [hh,congrArg (fun n => q*n) hh]
  rw [L.card]
  omega

include L in
lemma euler_odd {v : ℕ} (hv : Odd v) {z : K} (hz : z ≠ 0) :
    (z^q)^(d*v) = (quadraticChar K z : K) * z^(d*v) := by
  have h : (quadraticChar K z : K)^v = (quadraticChar K z : K) := by
    rcases quadraticChar_dichotomy hz with h|h
    · rw [h,Int.cast_one,one_pow]
    rw [h,Int.cast_neg,Int.cast_one,hv.neg_one_pow]
  rw [pow_mul,← pow_mul z q d,L.half_field,pow_add,
    ← quadraticChar_eq_pow_of_char_ne_two' L.odd,mul_pow,h,pow_mul]

omit [DecidableEq K] in
lemma bar_roots (F : K[X]) (x : K) (hx : F.eval x=0) :
    (L.bar F).eval (x^q)=0 := by
  rw [L.bar_eval,hx,zero_pow (show q ≠ 0 by have := L.big;omega)]

omit [DecidableEq K] in
include L in
lemma sub_field (x y : K) : x^q-y^q=(x-y)^q := by rw [← L.act,← L.act,← L.act,map_sub]

end SquareField
end PaleyWeil

end

/-! Recovering the branch points and all their signs over the given finite field. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q d k a b h u x δ : ℕ} {F G : K[X]}

namespace SquareField

variable (L : SquareField K q d)

variable {M : Type*} [Field M] {v : ℕ}

include L in
lemma transfer_uniform (ι : K →+* M) (hv : Odd v)
    {c e : M} (hc : c^2=1)
    (hh : ∀ x y, (F.map ι).eval x=0 → ((L.bar F).map ι).eval y=0 →
        c*(y-x^q)^(d*v)=e*(x-y^q)^(d*v)) :
    Uniform (zerosOf F) := by
  have aux (x y : K) (hx : x ∈ zerosOf F) (hy : y ∈ zerosOf F) (hne : x ≠ y) :
      c*ι (quadraticChar K (x-y)) = e*ι ((-1:K)^(d*v)) := by
    have h₁ : (F.map ι).eval (ι y) = 0 := by
      rw [eval_map_apply,(zeros_iff _ _).mp hy,map_zero]
    have h₂ : ((L.bar F).map ι).eval (ι (x^q)) = 0 := by
      rw [eval_map_apply,L.bar_roots F x ((zeros_iff _ _).mp hx),map_zero]
    have he := hh (ι y) (ι (x^q)) h₁ h₂
    have hxy := sub_ne_zero.mpr hne
    rw [← map_pow,← map_pow,L.twice,← map_sub,← map_sub,L.sub_field,← map_pow,← map_pow,
      L.euler_odd hv hxy,show y-x = (-1:K)*(x-y) by ring,mul_pow,
      map_mul,map_mul,← mul_assoc,← mul_assoc] at he
    exact mul_right_cancel₀ ((map_ne_zero_iff ι ι.injective).mpr (pow_ne_zero _ hxy)) he
  intro x hx y hy hxy z hz t ht hzt
  have hn : c ≠ 0 := by intro h; rw [h,zero_pow (by decide : 2 ≠ 0)] at hc;exact zero_ne_one hc
  exact cast_char ι L.odd (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hzt)
    (mul_left_cancel₀ hn ((aux x y hx hy hxy).trans (aux z t hz ht hzt).symm))

include L in
lemma geometric_result {p n : ℕ} [Fact p.Prime] [CharP K p]
    (hq : q=p^n) (H : Shape F k δ) (hk : 3 ≤ k) (he : total F δ = bound q k) :
    F.Splits ∧ (δ=1 → Uniform (zerosOf F)) := by
  let ι := algebraMap K (AlgebraicClosure K)
  have hf := PerfectField.separable_iff_squarefree.mpr H.free
  have hg := PerfectField.separable_iff_squarefree.mpr (L.bar_free H.free)
  have h₁ : 5 ≤ F.natDegree := by have := H.degree; have := H.cap;omega
  have h₂ : 5 ≤ (L.bar F).natDegree := by rwa [L.bar_degree]
  obtain ⟨v,hv,W⟩ := over_closure ι L.odd L.big hq hf hg h₁ h₂ (L.exact_norm H he)
  refine ⟨splits_from_norm ι L.card hf hv W,?_⟩
  intro hδ
  have ho : Odd F.natDegree := ⟨k-1,by have := H.degree;omega⟩
  have hp : CharP (AlgebraicClosure K) p := charP_of_injective_ringHom ι.injective _
  have hpow (y : AlgebraicClosure K) : (X-C y)^q=X^q-C (y^q) := by
    rw [hq,sub_pow_expChar_pow,map_pow]
  obtain ⟨A,B,_,hA⟩ := W
  obtain ⟨c,e,hc,_,hs⟩ := fixed_signs (lt_trans Nat.zero_lt_one L.big) L.half hpow
    (Polynomial.map_ne_zero_iff ι.injective |>.mpr hf.ne_zero)
    (Polynomial.map_ne_zero_iff ι.injective |>.mpr hg.ne_zero)
    (by rwa [natDegree_map_eq_of_injective ι.injective])
    (by rwa [natDegree_map_eq_of_injective ι.injective,L.bar_degree]) hv hA
  exact L.transfer_uniform ι hv hc hs

include L in
theorem branches {p n : ℕ} [Fact p.Prime] [CharP K p]
    (hq : q=p^n) (H : Shape F k δ) (hk : 3 ≤ k) (he : |total F δ| = bound q k) :
    F.Splits ∧ (δ=1 → Uniform (zerosOf F)) := by
  obtain ⟨a,ha,hh⟩ := L.positive_twist F δ
  obtain ⟨hs,hu⟩ := L.geometric_result hq (H.scale ha) hk (hh.trans he)
  rw [zeros_scale _ ha] at hu
  exact ⟨hs.of_dvd (H.scale ha).free.ne_zero (dvd_mul_left _ _),hu⟩

end SquareField
end PaleyWeil

end

/-! A split branch set determines the absolute sum. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {F : K[X]} {S T : Finset K}
  {q d k δ : ℕ} {a x y : K}

omit [Fintype K] [DecidableEq K] in
lemma branch_free (S : Finset K) : Squarefree (branch S) :=
  ((separable_prod_X_sub_C_iff' (f := fun z : K => z) (s := S)).mpr
    (fun _ _ _ _ h => h)).squarefree

lemma zeros_branch (S : Finset K) : zerosOf (branch S) = S := by
  ext x
  rw [zeros_iff,branch_eval]

lemma zero_bag (hf : Squarefree F) : (zerosOf F).val=F.roots := by
  have hs : zerosOf F = F.roots.toFinset := by
    ext x
    rw [zeros_iff,Multiset.mem_toFinset,mem_roots hf.ne_zero,IsRoot.def]
  rw [hs,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr]
  exact nodup_roots (PerfectField.separable_iff_squarefree.mpr hf)

lemma count_zeros (hf : Squarefree F) (hs : F.Splits) :
    (zerosOf F).card = F.natDegree := by
  rw [← card_val,zero_bag hf,hs.natDegree_eq_card_roots]

lemma from_branch (hf : Squarefree F) (hs : F.Splits) :
    F = C F.leadingCoeff * branch (zerosOf F) := by
  unfold branch Finset.prod
  rw [zero_bag hf]
  exact hs.eq_prod_roots

lemma abs_char (hx : a ≠ 0) : |quadraticChar K a|=1 := by
  rcases quadraticChar_dichotomy hx with h|h <;> simp [h]

lemma abs_scale (ha : a ≠ 0) (F : K[X]) (δ : ℕ) :
    |total (C a*F) δ| = |total F δ| := by
  rw [total_scale,abs_mul,abs_char ha,one_mul]

lemma abs_branch (hf : Squarefree F) (hs : F.Splits) (δ : ℕ) :
    |total (branch (zerosOf F)) δ| = |total F δ| := by
  exact (abs_scale (leadingCoeff_ne_zero.mpr hf.ne_zero) _ δ).symm.trans
    (congrArg (fun P => |total P δ|) (from_branch hf hs).symm)
end PaleyWeil

end
