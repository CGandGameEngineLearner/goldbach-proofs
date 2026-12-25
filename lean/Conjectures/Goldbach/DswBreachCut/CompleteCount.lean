import Conjectures.Goldbach.DswBreachCut.RectangleSaving

noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Types
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

open Filter UniqueFactorizationMonoid
open Conjectures.Goldbach.DswProp26Bridge
open Zone
variable {T : F[X]} {η κ : ℝ} {ds : Multiset ℕ} {S : Finset (M F z)}

variable {u v l E w : ℕ} {Q D : F[X]} {a : F}

open OddTwin.AsymmetricRough
variable {α β : Multiset ℕ} {P U : F[X]}


def countAt (d : ℕ) (Q D h : F[X]) : ℂ :=
  ∑ J : M F d, if Q ∣ D*J.val-h then (1:ℂ) else 0

omit [Fintype F] in
lemma coprime_needed {R : F[X]} (hc : IsCoprime h Q) (hd : Q ∣ D*R-h) : IsCoprime D Q := by
  obtain ⟨x,y,he⟩ := hc
  obtain ⟨z,hz⟩ := hd
  refine ⟨x*R,y-x*z,?_⟩
  rw [← he,show h = D*R-Q*z by linear_combination -hz]
  ring

omit [Fintype F] in
lemma bezout_iff {R x y : F[X]} (hb : x*D+y*Q=1) :
    Q ∣ D*R-h ↔ Q ∣ R-x*h := by
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨x*t+y*R,?_⟩
    linear_combination x*ht - R*hb
  rintro ⟨t,ht⟩
  refine ⟨D*t-y*h,?_⟩
  linear_combination D*ht + h*hb

lemma complete (hm : Q.Monic) (hd : Q.natDegree ≤ d) (hc : IsCoprime h Q) :
    countAt d Q D h =
      if IsCoprime D Q then (Fintype.card F:ℂ)^(d-Q.natDegree) else 0 := by
  rw [countAt]
  split
  · rename_i hD
    obtain ⟨x,y,hxy⟩ := hD
    let e : M F d ≃ V F d := Polynomial.monicEquivDegreeLT d
    rw [← Equiv.sum_comp e.symm]
    have he : ∀ t : V F d, (Q ∣ D*(e.symm t).val-h) ↔ Q ∣ t.val-(x*h-X^d) := by
      intro t
      rw [bezout_iff hxy]
      change Q ∣ X^d+t.val-x*h ↔ _
      rw [show X^d+t.val-x*h = t.val-(x*h-X^d) by ring]
    simp only [he,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Switch.residue_exact hm hd,
      Nat.cast_pow]
  rename_i hD
  exact sum_eq_zero fun J _ => ite_eq_right fun hj => hD (coprime_needed hc hj)

lemma constant_branch (hr : Region n u v (2*E)) (hw : W.natDegree ≤ E) (ht : T.natDegree ≤ E)
    (hm : T.Monic) (A : M F (n-v)) (J : M F u) (hc : IsCoprime h (T*A.val)) :
    countAt (n-(u+W.natDegree)) (T*A.val) (W*J.val) h =
      if IsCoprime (W*J.val) (T*A.val) then
        (Fintype.card F:ℂ)^(v-(u+W.natDegree+T.natDegree)) else 0 := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := hr
  have he : (T*A.val).natDegree = T.natDegree+(n-v) := by
    rw [hm.natDegree_mul A.property.1,A.property.2]
  rw [complete (hm.mul A.property.1) (by omega) hc,he,
    show n-(u+W.natDegree)-(T.natDegree+(n-v))=v-(u+W.natDegree+T.natDegree) by omega]


end DswBreach.Types
