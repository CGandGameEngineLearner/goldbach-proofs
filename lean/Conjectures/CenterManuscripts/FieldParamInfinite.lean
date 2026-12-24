import Mathlib

open Filter
namespace SpecializeLine

variable {K σ : Type} [Field K]

lemma defined (r : RatFunc K) :
    ∀ᶠ a : K in cofinite, Polynomial.eval₂ (RingHom.id K) a r.denom ≠ 0 := by
  simp only [Polynomial.eval₂_id]
  exact Polynomial.finite_setOfPred_isRoot r.denom_ne_zero |>.subset fun a h =>
    show r.denom.eval a = 0 from not_not.mp h

lemma commutes (x : σ → RatFunc K) (p : MvPolynomial σ K) :
    ∀ᶠ a : K in cofinite, MvPolynomial.aeval (fun i => RatFunc.eval (RingHom.id K) a (x i)) p =
      RatFunc.eval (RingHom.id K) a (MvPolynomial.aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C b => simp [RatFunc.algebraMap_eq_C]
  | add p q hp hq =>
    filter_upwards [hp, hq, defined (MvPolynomial.aeval x p), defined (MvPolynomial.aeval x q)]
      with a h k u v
    rw [map_add, map_add, RatFunc.eval_add _ _ u v, h, k]
  | mul_X p i hp =>
    filter_upwards [hp, defined (MvPolynomial.aeval x p), defined (x i)] with a h u v
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, RatFunc.eval_mul _ _ u v, h]

lemma avoids {r : RatFunc K} (hr : ¬ IsAlgebraic K r) (c : K) :
    ∀ᶠ a : K in cofinite, RatFunc.eval (RingHom.id K) a r ≠ c := by
  let y := RatFunc.C (-c)
  have hne : r + y ≠ 0 := by
    intro h
    apply hr
    rw [eq_neg_of_add_eq_zero_left h]
    simpa [y, RatFunc.algebraMap_eq_C] using
      (isAlgebraic_algebraMap (A := RatFunc K) c)
  have hnum : ∀ᶠ a : K in cofinite, (r + y).num.eval a ≠ 0 :=
    (Polynomial.finite_setOfPred_isRoot (RatFunc.num_ne_zero hne)).subset fun a h =>
      show (r + y).num.eval a = 0 from not_not.mp h
  filter_upwards [defined r, defined y, defined (r+y), hnum] with a hx hy hz hw
  intro ha
  have h0 : RatFunc.eval (RingHom.id K) a (r+y) = 0 := by
    rw [RatFunc.eval_add _ _ hx hy, ha, RatFunc.eval_C]
    simp
  exact div_ne_zero hw (by rwa [Polynomial.eval₂_id] at hz) (by
    simpa only [RatFunc.eval, Polynomial.eval₂_id] using h0)

end SpecializeLine

theorem Conjectures.CenterManuscripts.FieldParamInfinite : (by
  classical
  exact let family := fun {k : Type} [Field k] (p : MvPolynomial (Fin 2) k) (x : Fin 2 → RatFunc k) => MvPolynomial.aeval x p = 0 ∧ ¬ (IsAlgebraic k (x 0) ∧ IsAlgebraic k (x 1)); ∀ (K : Type) [Field K] [NumberField K] (h : MvPolynomial (Fin 2) K), (∃ x, family h x) → {u : K × K | MvPolynomial.aeval ![u.1,u.2] h = 0}.Infinite) := by
  intro family K _ _ h hx
  classical
  obtain ⟨x, he, hn⟩ := hx
  obtain ⟨i, hi⟩ : ∃ i, ¬ IsAlgebraic K (x i) := by
    by_contra! hall
    exact hn ⟨hall 0, hall 1⟩
  intro hf
  let f (u : K × K) := ![u.1,u.2] i
  have havoid : ∀ᶠ a : K in cofinite, ∀ u ∈ {u : K × K | MvPolynomial.aeval ![u.1,u.2] h = 0},
      RatFunc.eval (RingHom.id K) a (x i) ≠ f u :=
    (eventually_all_finite hf).mpr fun u _ => SpecializeLine.avoids hi _
  obtain ⟨a, ha, hb⟩ := ((SpecializeLine.commutes x h).and havoid).exists
  let v := fun j => RatFunc.eval (RingHom.id K) a (x j)
  have hv : ![v 0,v 1] = v := by funext j; fin_cases j <;> rfl
  apply hb (v 0, v 1)
  · change MvPolynomial.aeval ![v 0,v 1] h = 0
    rw [hv, show MvPolynomial.aeval v h = _ from ha, he, RatFunc.eval_zero]
  · exact (congrFun hv i).symm
