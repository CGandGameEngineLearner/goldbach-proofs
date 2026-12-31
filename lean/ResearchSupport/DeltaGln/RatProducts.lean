import ResearchSupport.DeltaGln.RatTwists
import ResearchSupport.DeltaGln.RatRescale

/-! Read gln's rational Euler and gamma factors in the notation of DeltaCompleted. -/
set_option autoImplicit false
noncomputable section
namespace GoldbachGL.Rational
open Complex DeltaEuler DeltaGamma
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial)
open GeneralLinearForms.SelbergMembership (ig)
open scoped Classical ComplexConjugate

theorem arch_factor (m r : ℕ) (s : ℂ) : ig (archParams m r) s = mixedArch m r s := by
  unfold ig archParams mixedArch
  rw [Multiset.map_add, Multiset.prod_add, Multiset.map_bind, Multiset.prod_bind]
  congr 1
  · rw [← Finset.range_val, ← Finset.prod_eq_multiset_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have shift : ((m : ℂ) - 2*j) * (11 : ℕ) / 2 = (pairShift m j : ℂ) := by
      have h : 2*j ≤ m := by omega
      rw [pairShift, ofReal_div, ofReal_mul, ofReal_natCast, Nat.cast_sub h]
      push_cast
      ring
    rw [shift]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton]
    rw [← add_assoc, ← mul_inv, Gammaℝ_mul_Gammaℝ_add_one]
  · by_cases h : 2 ∣ m
    · simp [h, Nat.dvd_iff_mod_eq_zero.mp h]
    · simp [h, mt Nat.dvd_iff_mod_eq_zero.mpr h]

theorem prime_factor (m : ℕ) {d : ℕ} (ψ : DirichletCharacter ℂ d) (p : Nat.Primes) (s : ℂ) :
    factor deltaAngle m ψ s p =
      (eulerFactorPolynomial (twistedRoots m ψ p) (((p : ℕ) : ℂ)^(-s)))⁻¹ := by
  have hu : unitRoot (deltaAngle p) ∈ two (2 * (Real.cos (deltaAngle p) : ℂ)) 1 := by
    rw [DeltaEuler.two_cos]
    exact Multiset.mem_cons_self ..
  rw [factor_satake _ _ _ _ _ hu]
  by_cases h : (p : ℕ) ∣ d
  · rw [satakeInv_bad m ψ p h]
    simp [twistedRoots, h, eulerFactorPolynomial]
  · simp only [twistedRoots, ite_eq_right h, eulerFactorPolynomial, satakeInv,
      localRoots, Multiset.map_map, Function.comp_def]

theorem completedEuler {m d j : ℕ} {β : ℕ → Multiset ℂ} {Ξ : ℂ → ℂ} {n : ℝ → ℕ}
    (ψ : DirichletCharacter ℂ d) (hf : ∀ p : Nat.Primes, β p = twistedRoots m ψ p)
    (h : (completedData m d j β Ξ n).Ok (m+1)) :
    EulerOn deltaAngle m ψ
      (fun s => unscale (Real.sqrt ((d : ℝ)^(m+1))) Ξ s * mixedArch m j s) := by
  intro s hs
  have u := h.euler s hs
  have hL : (completedData m d j β Ξ n).L s =
      unscale (Real.sqrt ((d : ℝ)^(m+1))) Ξ s * mixedArch m j s := by
    simp only [GeneralLinearForms.B.LFunctionData.L,
      Multiset.map_zero, Multiset.prod_zero, mul_one, unscale, arch_factor, div_mul_eq_mul_div]
  rw [hL] at u
  refine u.congr_fun fun p => ?_
  change factor deltaAngle m ψ s p =
    (eulerFactorPolynomial (β p) (((p : ℕ) : ℂ)^(-s)))⁻¹
  rw [hf p]
  exact prime_factor m ψ p s

theorem mixedOfData {m d : ℕ} {ψ : DirichletCharacter ℂ d} (hd : 0 < d)
    (h : ClosedData m ψ) : MixedCompletedAt deltaAngle m ψ := by
  obtain ⟨j,β,Ξ,n,hj,hβ,h⟩ := h
  let C := (d : ℝ)^(m+1)
  have hc : 0 < C := pow_pos (Nat.cast_pos.2 hd) _
  have hq := Real.sqrt_pos.2 hc
  obtain ⟨η,hη,eqn⟩ := h.eqn
  have he := completedEuler ψ hβ h
  refine ⟨j, unscale (Real.sqrt C) Ξ, fun z => conj (unscale (Real.sqrt C) Ξ (conj z)),
    η, hj, holo_unscale hq h.order.1, order_unscale hq h.order.2,
    he, dual_mixed he, hη, reflected_unscale hc eqn, ?_⟩
  intro s hz
  have hn : (Real.sqrt C : ℂ)^s ≠ 0 :=
    cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hq.ne'))
  exact h.zeros s ((div_eq_zero_iff.mp hz).resolve_right hn)

theorem completed : CompletedFamily deltaAngle := fun _ hm _ hd ψ hp =>
  (mixedOfData hd (closedData hm hd ψ hp)).completed

end GoldbachGL.Rational
