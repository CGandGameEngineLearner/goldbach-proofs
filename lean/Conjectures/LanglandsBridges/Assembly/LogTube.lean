import Conjectures.LanglandsBridges.Assembly.Core.TorusArc

/-!
A single unbounded log tube for varying torus characters. Unlike a fixed-depth
box this gives a continuous radius arbitrarily near zero on the *same* chart.
The evaluation homomorphism follows the construction of FC1328.chamber in
Conjectures.LanglandsBridges.BridgeV1FunctionFieldChamberConvergence.
-/
namespace LiuEisenstein.LogTube
noncomputable section
open Filter Topology
variable {n : ℕ}

/-- At fixed transverse width the error in the logarithm of a monomial
is bounded by the one-norm of its integral exponent. -/
theorem monomial_bound (D : Chart n) (η : Fin n → ℝ) (x : D.Ω) (t : ℝ)
    (h : ∀ j, |Real.log ‖x.val j‖ + t * η j| < 1) (v : Fin n → ℤ) :
    ‖∏ j, x.val j ^ v j‖ ≤ Real.exp ((∑ j, |(v j : ℝ)|) - t * ∑ j, η j * (v j : ℝ)) := by
  rw [norm_prod, Finset.mul_sum, ← Finset.sum_sub_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) ?_
  intro j _
  rw [norm_zpow]
  have hp := norm_pos_iff.mpr (D.nz x j)
  apply (Real.log_le_iff_le_exp (zpow_pos hp _)).mp
  rw [Real.log_zpow]
  have bound := mul_le_mul_of_nonneg_left (h j).le (abs_nonneg (v j : ℝ))
  rw [← abs_mul, mul_one] at bound
  nlinarith [le_trans (le_abs_self _) bound]

/-- The open set contains the whole positive-real ray past T, on which the
chosen logarithmic coordinate recovers the actual depth. -/
theorem rayChart (η : Fin n → ℝ) (k : Fin n) (hk : η k ≠ 0) (T : ℝ) :
    ∃ (D : Chart n) (τ : D.Ω → ℝ), Continuous τ ∧ (∀ x, T < τ x) ∧
      (∀ t : ℝ, T < t → ∃ x : D.Ω, τ x = t ∧ ∀ j, x.val j = (Real.exp (-(t * η j)) : ℂ)) ∧
      ∀ x j, |Real.log ‖x.val j‖ + τ x * η j| < 1 := by
  let depth := fun z : Fin n → ℂ => -Real.log ‖z k‖ / η k
  let Ω := {z : Fin n → ℂ | T < depth z ∧ ∀ j, z j ≠ 0 ∧ |Real.log ‖z j‖ + depth z * η j| < 1}
  have op : IsOpen Ω := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have ck : ContinuousAt (fun z : Fin n → ℂ => z k) x := (continuous_apply k).continuousAt
    have cd : ContinuousAt depth x := by
      exact ((ck.norm.log (norm_ne_zero_iff.mpr (hx.2 k).1)).neg).div_const _
    change ∀ᶠ z in 𝓝 x, T < depth z ∧ ∀ j, z j ≠ 0 ∧ |Real.log ‖z j‖ + depth z * η j| < 1
    refine (cd.eventually (lt_mem_nhds hx.1)).and (eventually_all.mpr fun j => ?_)
    have cj : ContinuousAt (fun z : Fin n → ℂ => z j) x := (continuous_apply j).continuousAt
    have cy : ContinuousAt (fun z : Fin n → ℂ => |Real.log ‖z j‖ + depth z * η j|) x :=
      ((cj.norm.log (norm_ne_zero_iff.mpr (hx.2 j).1)).add (cd.mul continuousAt_const)).abs
    exact (cj.eventually_ne (hx.2 j).1).and (cy.eventually (gt_mem_nhds (hx.2 j).2))
  let ray := fun (t : ℝ) (j : Fin n) => (Real.exp (-(t * η j)) : ℂ)
  have logRay (t : ℝ) (j) : Real.log ‖ray t j‖ = -(t * η j) := by
    simp only [ray, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.log_exp]
  have recover (t : ℝ) : depth (ray t) = t := by
    unfold depth
    rw [logRay, neg_neg, mul_div_cancel_right₀ _ hk]
  have mem (t : ℝ) (ht : T < t) : ray t ∈ Ω := by
    refine ⟨by rwa [recover],fun j => ⟨Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne', ?_⟩⟩
    rw [logRay, recover, neg_add_cancel, abs_zero]; exact zero_lt_one
  have ne : Ω.Nonempty := ⟨ray (T+1), mem _ (by linarith)⟩
  let ψ (x : Ω) : Multiplicative (Fin n → ℤ) →* ℂ :=
    { toFun := fun v => ∏ j, x.val j ^ v.toAdd j
      map_one' := by simp
      map_mul' := by
        intro a b
        change (∏ j, x.val j ^ (a.toAdd j + b.toAdd j)) = _
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => zpow_add₀ (x.property.2 j).1 _ _ }
  let D : Chart n := {
    Ω := Ω, op := op, ne := ne
    nz := fun x j => (x.property.2 j).1
    ev := fun x => AddMonoidAlgebra.lift ℂ ℂ (Fin n → ℤ) (ψ x)
    monomial := by
      intro x m c
      rw [AddMonoidAlgebra.lift_single, smul_eq_mul]
      rfl }
  refine ⟨D,fun x => depth x.val, ?_, fun x => x.property.1, ?_,fun x j => (x.property.2 j).2⟩
  · have ck : Continuous (fun z : D.Ω => z.val k) := (continuous_apply k).comp continuous_subtype_val
    exact ((ck.norm.log fun z => norm_ne_zero_iff.mpr (D.nz z k)).neg).div_const _
  · intro t ht
    exact ⟨⟨ray t,mem t ht⟩,recover t, fun _ => rfl⟩

/-- One chart and one continuous positive depth work simultaneously for all
series sharing the same geometric rate bound q B. -/
theorem exists_chart (η : Fin n → ℝ) (hne : ∃ j, η j ≠ 0) (q : ℕ) (B : ℝ)
    (hq : 1 ≤ q) (hB : 0 < B) :
    ∃ (D : Chart n) (τ : D.Ω → ℝ), Continuous τ ∧ (∀ x, 0 < τ x) ∧
      (∀ t : ℝ, ∃ x, t < τ x) ∧
      (∀ x j, |Real.log ‖x.val j‖ + τ x * η j| < 1) ∧
      Continuous (fun x => Real.exp (-τ x / 2)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ x, Real.exp (-τ x / 2) < ε) ∧
      ∀ x, (q : ℝ) * B * Real.exp (-τ x / 2) < 1 := by
  obtain ⟨k,hk⟩ := hne
  let T := max 0 (2 * Real.log ((q : ℝ) * B))
  obtain ⟨D,τ,cont,lb,ray,tube⟩ := rayChart η k hk T
  have deep (t : ℝ) : ∃ x, t < τ x := by
    obtain ⟨x,hx,_⟩ := ray (max t T + 1) (by linarith [le_max_right t T])
    exact ⟨x,by rw [hx]; linarith [le_max_left t T]⟩
  refine ⟨D,τ,cont,fun x => lt_of_le_of_lt (le_max_left _ _) (lb x),deep,tube,
    (cont.neg.div_const 2).rexp,?_,?_⟩
  · intro ε hε
    obtain ⟨x,hx⟩ := deep (-2 * Real.log ε)
    refine ⟨x, ?_⟩
    rw [← Real.exp_log hε, Real.exp_lt_exp]
    linarith
  · intro x
    have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have h : 2 * Real.log ((q : ℝ) * B) < τ x := lt_of_le_of_lt (le_max_right _ _) (lb x)
    rw [← Real.exp_log (mul_pos hq' hB), ← Real.exp_add, Real.exp_lt_one_iff]
    linarith

#print axioms monomial_bound
#print axioms rayChart
#print axioms exists_chart
end
end LiuEisenstein.LogTube
