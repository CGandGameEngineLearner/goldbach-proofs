import FiniteCoeffs145
namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

variable (u : L → GLPoints n L) (P : Fin n → Fin n → Polynomial A)

theorem curve (hu : ∀ x, (u x)⁻¹ = u (-x))
    (hp : ∀ i j x, (u x).val i j = ((P i j).map A.val.toRingHom).eval x) :
    ∃ w : K → Matrix.GeneralLinearGroup (Fin n) A,
    (∀ x, up A (w x) = u (algebraMap K L x)) ∧
    ∀ x i j, (w x).val i j = (P i j).eval (algebraMap K A x) := by
  have he (x : K) (i j : Fin n) : (u (algebraMap K L x)).val i j =
      A.val.toRingHom ((P i j).eval (algebraMap K A x)) := by
    rw [hp,Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply A.val.toRingHom (algebraMap K A x)
  have hl (x : K) (i j : Fin n) : (u (algebraMap K L x)).val i j ∈ A := by
    rw [he]
    exact Subtype.property _
  have hm (x : K) (s : MatrixSlot n) : entriesInv (u (algebraMap K L x)) s ∈ A := by
    unfold entriesInv
    rw [hu,← map_neg]
    split <;> exact hl _ _ _
  choose w hw using fun x => lift_matrix _ (hm x)
  refine ⟨w,hw,fun x i j => Subtype.ext ?_⟩
  exact (congrArg (fun g => g.val i j) (hw x)).trans (he x i j)

#print axioms curve

open MvPolynomial

theorem inverse_poly (Q : MvPolynomial (Fin n × Fin n) A)
    (w : K → Matrix.GeneralLinearGroup (Fin n) A)
    (hq : ∀ x : K, eval (fun b => (up A (w x)).val b.1 b.2)
      (MvPolynomial.map A.val.toRingHom Q) = algebraMap K L x) :
    ∀ x, eval (fun b => (down f (w x)).val b.1 b.2) (MvPolynomial.map f.toRingHom Q) = x := by
  intro x
  let g : Fin n × Fin n → A := fun b => (w x).val b.1 b.2
  have h : eval g Q = algebraMap K A x := by
    apply Subtype.ext
    have e := hq x
    rw [eval_map] at e
    exact (eval₂_comp A.val.toRingHom g Q).trans e
  rw [eval_map]
  exact (eval₂_comp f.toRingHom g Q).symm.trans ((congrArg f h).trans (f.commutes x))

theorem forward_poly (q : Polynomial A) (x : K) :
    f (q.eval (algebraMap K A x)) = (q.map f.toRingHom).eval x := by
  rw [Polynomial.eval_map]
  have e := Polynomial.eval₂_at_apply (p := q) f.toRingHom (algebraMap K A x)
  rw [show f.toRingHom (algebraMap K A x) = x from f.commutes x] at e
  exact e.symm

#print axioms inverse_poly
#print axioms forward_poly
