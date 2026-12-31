import Conjectures.LanglandsBridges.EisensteinFamilyRegularJets

open Conjectures.LanglandsBridges
namespace LiuEisenstein
noncomputable section
abbrev TorusRing (n : ℕ) := AddMonoidAlgebra ℂ (Fin n → ℤ)
variable {n : ℕ}

def atOne (n : ℕ) : TorusRing n →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ _ 1

/-- The convergence set is open for the complex topology, and need not
contain the identity or be a Zariski open set. -/
structure Chart (n : ℕ) where
  Ω : Set (Fin n → ℂ)
  op : IsOpen Ω
  ne : Ω.Nonempty
  nz : ∀ x : Ω, ∀ i, x.val i ≠ 0
  ev : Ω → TorusRing n →ₐ[ℂ] ℂ
  monomial : ∀ x m c, ev x (AddMonoidAlgebra.single m c) = c * ∏ j, x.val j ^ m j

/-- The interpolation theorem implies uniqueness of Laurent identities
by considering the two equations u(1)=0, u(0)=r. -/
theorem Chart.separates (D : Chart n) {p q : TorusRing n}
    (h : ∀ x, D.ev x p = D.ev x q) : p = q := by
  classical
  let R := TorusRing n
  let m : Bool → R := fun a => if a then 1 else 0
  let b : Bool → R := fun a => if a then 0 else p - q
  have th := EisensteinFamilyRegularJets n D.Ω R (FractionRing R)
    (AlgEquiv.refl) D.ev Unit Empty Unit Bool R
    m b (fun _ _ => 0) (fun _ _ _ => 0) (fun _ => 0) (fun _ => Unit)
    (fun _ _ _ => 0) D.op D.ne D.nz D.monomial
  have hu : ∀ x : D.Ω, ∃ u : R → ℂ,
      ((∀ a d : R, u (a+d) = u a + u d) ∧
       (∀ a d : R, u (a • d) = D.ev x a * u d) ∧
       (∀ w, u (m w) = D.ev x (b w))) ∧
      (∀ v : R → ℂ, ((∀ a d : R, v (a+d) = v a + v d) ∧
       (∀ a d : R, v (a • d) = D.ev x a * v d) ∧
       (∀ w, v (m w) = D.ev x (b w))) → v = u) ∧
      ∀ _ _ : Unit, u 0 = 0 := by
    intro x
    refine ⟨fun _ => 0,⟨by simp,by simp,?_⟩,?_,by simp⟩
    · intro w
      cases w <;> simp [b,h x]
    · intro v hv
      have e : v 1 = 0 := by simpa [m,b] using hv.2.2 true
      funext a
      simpa [e] using hv.2.1 a 1
  obtain ⟨f,hf,_⟩ := th hu (fun _ q => nomatch q)
  have e := ((hf f).mpr rfl).2.2 false
  have hh : algebraMap R (FractionRing R) (p-q) = 0 := by simpa [b,m] using e.symm
  exact sub_eq_zero.mp ((IsFractionRing.injective R (FractionRing R)) (hh.trans (map_zero _).symm))

/-- Use an exponential arc from 1 to a point x of the convergence set.
At t = 1 the sum of coefficients recovers evaluation at x, so the arc
cannot kill any regularized matrix coefficient nonzero at x. -/
theorem Chart.arc (D : Chart n) (x : D.Ω) :
    ∃ γ : TorusRing n →ₐ[ℂ] PowerSeries ℂ, ∀ p,
      PowerSeries.constantCoeff (γ p) = atOne n p ∧
      HasSum (fun l => PowerSeries.coeff l (γ p)) (D.ev x p) := by
  classical
  let L (m : Fin n → ℤ) : ℂ := ∑ j, m j * Complex.log (x.val j)
  let e : Multiplicative (Fin n → ℤ) →* PowerSeries ℂ :=
    { toFun := fun m => PowerSeries.rescale (L m.toAdd) (PowerSeries.exp ℂ)
      map_one' := by change PowerSeries.rescale (L 0) _ = _; simp [L]
      map_mul' := by
        intro a b
        have add : L (a.toAdd + b.toAdd) = L a.toAdd + L b.toAdd := by
          simp [L,add_mul,Finset.sum_add_distrib]
        exact (congrArg (fun z => PowerSeries.rescale z (PowerSeries.exp ℂ)) add).trans
          (PowerSeries.exp_mul_exp_eq_exp_add _ _).symm }
  let γ := AddMonoidAlgebra.lift ℂ (PowerSeries ℂ) _ e
  refine ⟨γ,fun p => ?_⟩
  have he : ∑ v ∈ p.coeff.support, AddMonoidAlgebra.single v (p.coeff v) = p :=
    AddMonoidAlgebra.sum_coeff_single p
  rw [← he, map_sum, map_sum, map_sum, map_sum]
  constructor
  · apply Finset.sum_congr rfl
    intro v _
    simp [γ,atOne,AddMonoidAlgebra.lift_single,e,← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  · simp only [map_sum]
    apply hasSum_sum
    intro v _
    have hx : (∏ j, x.val j ^ v j) = Complex.exp (L v) := by
      rw [show L v = _ from rfl,Complex.exp_sum]
      apply Finset.prod_congr rfl
      intro j _
      rw [Complex.exp_int_mul,Complex.exp_log (D.nz x j)]
    rw [D.monomial,hx,Complex.exp_eq_exp_ℂ]
    refine ((NormedSpace.expSeries_div_hasSum_exp (L v)).mul_left (p.coeff v)).congr_fun ?_
    intro i
    simp [γ,AddMonoidAlgebra.lift_single,e,PowerSeries.coeff_rescale,PowerSeries.coeff_exp,
      div_eq_mul_inv]

end
end LiuEisenstein
#print axioms LiuEisenstein.Chart.separates
#print axioms LiuEisenstein.Chart.arc
