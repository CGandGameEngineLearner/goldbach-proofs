import Mathlib

open MvPolynomial

noncomputable section
namespace UnitsTest
variable {K : Type} [Field K] [CharZero K] {r : ℕ}

def φ : (MvPolynomial (Option (Fin r)) K) →ₐ[K] Polynomial K := aeval fun s => s.elim Polynomial.X (fun _ => 0)
def E (g : (MvPolynomial (Option (Fin r)) K)) : K := Polynomial.eval 2 (φ g)
def D (g : (MvPolynomial (Option (Fin r)) K)) : K := Polynomial.eval 2 (Polynomial.derivative (φ g))
def Q (n : ℕ) (g : (MvPolynomial (Option (Fin r)) K)) : Prop := 2*D g = (n:K)*E g
def good (w : (FractionRing (MvPolynomial (Option (Fin r)) K))) : Prop := ∃ (n : ℕ) (g : (MvPolynomial (Option (Fin r)) K)), (algebraMap (MvPolynomial (Option (Fin r)) K) (FractionRing (MvPolynomial (Option (Fin r)) K))) g = w * (algebraMap (MvPolynomial (Option (Fin r)) K) (FractionRing (MvPolynomial (Option (Fin r)) K))) (X none : (MvPolynomial (Option (Fin r)) K)) ^ n ∧ Q n g

theorem E_mul (g h : (MvPolynomial (Option (Fin r)) K)) : E (g*h) = E g * E h := by simp [E]
theorem D_mul (g h : (MvPolynomial (Option (Fin r)) K)) : D (g*h) = D g * E h + E g * D h := by
  simp [E,D,Polynomial.derivative_mul]
theorem qm {g h : (MvPolynomial (Option (Fin r)) K)} {n m : ℕ} (hg : Q n g) (hh : Q m h) : Q (n+m) (g*h) := by
  unfold Q at *
  rw [E_mul,D_mul,Nat.cast_add]
  linear_combination E h*hg + E g*hh

theorem qp (n : ℕ) : Q n ((X none : (MvPolynomial (Option (Fin r)) K))^n) := by
  induction n with
  | zero => simp [Q,D]
  | succ n ih =>
    rw [pow_succ]
    exact qm ih (by simp [Q,D,E,φ])

theorem ga {x y : (FractionRing (MvPolynomial (Option (Fin r)) K))} (hx : good x) (hy : good y) : good (x+y) := by
  obtain ⟨n,g,hg,pg⟩ := hx
  obtain ⟨m,h,hh,ph⟩ := hy
  refine ⟨n+m,g*(X none : (MvPolynomial (Option (Fin r)) K))^m+(X none : (MvPolynomial (Option (Fin r)) K))^n*h,?_,?_⟩
  · rw [map_add,map_mul,map_mul,hg,hh,map_pow,map_pow,pow_add]
    ring
  have a := qm pg (qp m)
  have b := qm (qp n) ph
  unfold Q at *
  simpa only [D,E,map_add,Polynomial.eval_add,mul_add] using congrArg₂ (· + ·) a b

theorem gm {x y : (FractionRing (MvPolynomial (Option (Fin r)) K))} (hx : good x) (hy : good y) : good (x*y) := by
  obtain ⟨n,g,hg,pg⟩ := hx
  obtain ⟨m,h,hh,ph⟩ := hy
  refine ⟨n+m,g*h,?_,qm pg ph⟩
  rw [map_mul,hg,hh,pow_add]
  ring

theorem gen (g : (MvPolynomial (Option (Fin r)) K)) : good (((algebraMap (MvPolynomial (Option (Fin r)) K) (FractionRing (MvPolynomial (Option (Fin r)) K))) (X none : (MvPolynomial (Option (Fin r)) K))-2)^2 * (algebraMap (MvPolynomial (Option (Fin r)) K) (FractionRing (MvPolynomial (Option (Fin r)) K))) g / (algebraMap (MvPolynomial (Option (Fin r)) K) (FractionRing (MvPolynomial (Option (Fin r)) K))) (X none : (MvPolynomial (Option (Fin r)) K))) := by
  have hu : (algebraMap (MvPolynomial (Option (Fin r)) K) (FractionRing (MvPolynomial (Option (Fin r)) K))) (X none : (MvPolynomial (Option (Fin r)) K)) ≠ 0 := fun h => prime_X.ne_zero
    ((IsFractionRing.injective (MvPolynomial (Option (Fin r)) K) (FractionRing (MvPolynomial (Option (Fin r)) K))) (h.trans (map_zero (algebraMap (MvPolynomial (Option (Fin r)) K) (FractionRing (MvPolynomial (Option (Fin r)) K)))).symm))
  refine ⟨1,((X none : (MvPolynomial (Option (Fin r)) K))-2)^2*g,?_,?_⟩
  · rw [pow_one,div_mul_cancel₀ _ hu,map_mul,map_pow,map_sub,map_ofNat]
  · simp [Q,D_mul,E_mul,D,E,φ,Polynomial.derivative_mul,Polynomial.derivative_pow]

theorem gc (k : K) : good (algebraMap K (FractionRing (MvPolynomial (Option (Fin r)) K)) k) := by
  refine ⟨0,C k,?_,?_⟩
  · rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Option (Fin r)) K) (FractionRing (MvPolynomial (Option (Fin r)) K)),MvPolynomial.algebraMap_eq,pow_zero,mul_one]
  · simp [Q,D,φ,Polynomial.algebraMap_eq]

theorem unit {x y : (FractionRing (MvPolynomial (Option (Fin r)) K))} (hx : good x) (hy : good y) (e : x*y=1) :
    ∃ k : K, k ≠ 0 ∧ x = algebraMap K (FractionRing (MvPolynomial (Option (Fin r)) K)) k := by
  classical
  obtain ⟨n,g,hg,pg⟩ := hx
  obtain ⟨m,h,hh,_⟩ := hy
  have eq : (X none : (MvPolynomial (Option (Fin r)) K))^(n+m) = g*h := by
    apply IsFractionRing.injective (MvPolynomial (Option (Fin r)) K) (FractionRing (MvPolynomial (Option (Fin r)) K))
    rw [map_mul,hg,hh,map_pow,pow_add]
    linear_combination -((algebraMap (MvPolynomial (Option (Fin r)) K) (FractionRing (MvPolynomial (Option (Fin r)) K))) (X none : (MvPolynomial (Option (Fin r)) K)) ^ n * (algebraMap (MvPolynomial (Option (Fin r)) K) (FractionRing (MvPolynomial (Option (Fin r)) K))) (X none : (MvPolynomial (Option (Fin r)) K)) ^ m)*e
  obtain ⟨j,_,hj⟩ := (dvd_prime_pow prime_X (n+m)).mp (show g ∣ (X none : (MvPolynomial (Option (Fin r)) K))^(n+m) from ⟨h,eq⟩)
  obtain ⟨v,hv⟩ := hj.symm
  have hvu := MvPolynomial.isUnit_iff.mp v.isUnit
  let k := (v:(MvPolynomial (Option (Fin r)) K)).coeff 0
  have hk : k ≠ 0 := hvu.1.ne_zero
  have hv' : (v:(MvPolynomial (Option (Fin r)) K)) = C k := by
    apply MvPolynomial.ext
    intro i
    rw [coeff_C]
    by_cases hi : i=0
    · subst i; simp [k]
    rw [if_neg (Ne.symm hi)]
    exact (hvu.2 i hi).eq_zero
  rw [hv'] at hv
  have q : Q j g := by
    rw [← hv, ← Nat.add_zero j] 
    exact qm (qp j) (show Q 0 (C k : (MvPolynomial (Option (Fin r)) K)) by simp [Q,D,φ,Polynomial.algebraMap_eq])
  have ne : E g ≠ 0 := by
    rw [← hv,E_mul]
    simp [E,φ,Polynomial.algebraMap_eq,hk]
  have hn : j = n := by
    have ht : (j:K) = (n:K) := mul_right_cancel₀ ne (Eq.trans (Eq.symm q) pg)
    exact_mod_cast ht
  subst j
  refine ⟨k,hk,?_⟩
  have hu : (algebraMap (MvPolynomial (Option (Fin r)) K) (FractionRing (MvPolynomial (Option (Fin r)) K))) (X none : (MvPolynomial (Option (Fin r)) K)) ≠ 0 := fun h => prime_X.ne_zero
    ((IsFractionRing.injective (MvPolynomial (Option (Fin r)) K) (FractionRing (MvPolynomial (Option (Fin r)) K))) (h.trans (map_zero (algebraMap (MvPolynomial (Option (Fin r)) K) (FractionRing (MvPolynomial (Option (Fin r)) K)))).symm))
  apply mul_right_cancel₀ (pow_ne_zero n hu)
  rw [← hg,← hv,map_mul,map_pow,IsScalarTower.algebraMap_apply K (MvPolynomial (Option (Fin r)) K) (FractionRing (MvPolynomial (Option (Fin r)) K)),
    MvPolynomial.algebraMap_eq,mul_comm]

end UnitsTest
end
open UnitsTest

theorem Conjectures.CenterManuscripts.QuarticConstantUnits : (
by
  classical
  exact ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (i e r : ℕ), r = 1 ∨ r = 2 → let inc := algebraMap (MvPolynomial (Option (Fin r)) K) (FractionRing (MvPolynomial (Option (Fin r)) K)); let u := inc (MvPolynomial.X none); let z := fun j : Fin r => inc (MvPolynomial.X (some j)); let t := u-2; let w := ∑ j, (z j)^2; let c := 73*(5*((i+((e+w)^2+e))^2+i)+3); let x := t^2*(1+c*t)/u; let y := t^4/u; let A := Algebra.adjoin K (insert x (insert y (Set.range z))); ∀ b : A, IsUnit b → ∃ k : K, k ≠ 0 ∧ b.val = algebraMap K (FractionRing (MvPolynomial (Option (Fin r)) K)) k
) := by
  intro K _ _ _ i e r _ inc u z t w c x y A b hb
  let U := (X none : MvPolynomial (Option (Fin r)) K)
  let V := ∑ j : Fin r, (X (some j) : MvPolynomial (Option (Fin r)) K)^2
  let C' := 73*(5*((i+((e+V)^2+e))^2+i)+3)
  have gc' : inc C' = c := by
    simp only [C',c,V,w,z,map_add,map_mul,map_ofNat,map_natCast,map_pow,map_sum]
  have gx : good x := by
    have h := gen (1+C'*(U-2))
    change good ((u-2)^2*inc (1+C'*(U-2))/u) at h
    rw [map_add,map_one,map_mul,gc',map_sub,map_ofNat] at h
    exact h
  have gy : good y := by
    have h := gen ((U-2)^2)
    change good ((u-2)^2*inc ((U-2)^2)/u) at h
    rw [map_pow,map_sub,map_ofNat] at h
    change good (t^4/u)
    rw [show t^4=t^2*t^2 by ring]
    exact h
  have all (a : A) : good a.val := by
    apply Algebra.adjoin_induction (p:=fun v _ => good v) _ _ _ _ a.property
    · rintro v (rfl|rfl|⟨j,rfl⟩)
      · exact gx
      · exact gy
      · refine ⟨0,X (some j),by simp [z,inc],?_⟩
        simp [Q,D,φ]
    · exact fun k => gc k
    · exact fun _ _ _ _ p q => ga p q
    · exact fun _ _ _ _ p q => gm p q
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp hb
  exact UnitsTest.unit (all b) (all d) (congrArg Subtype.val hd)
