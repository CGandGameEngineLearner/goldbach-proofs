import New.Congruences.FirstOrder.RibetLayerPresentation
import New.Congruences.FirstOrder.SelmerLayerFitting

/-! # The cyclic group and the signed polynomial of the actual odd layer -/

noncomputable section

namespace New.OddPart.SelmerLayer

open New Polynomial NumberField New.BrumerStark New.Selmer
open scoped MonoidAlgebra

variable {p b : ℕ} [ThePrime p] {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
local notation "F" => maximalRealSubfield E
local notation "cyc" => cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (p ^ b)

variable (p E b)

/-- An admissible set of smoothing and generator data quantified by the cofinal Selmer caller. -/
structure LayerRibetDatum where
  symbol : Ideal (𝓞 F) →* ℤ
  relative : IsRelSymbol p E symbol
  q : FinPlace F
  frob : (ZMod (p ^ b))ˣ × ℤˣ
  norm_frob : (frob.1 : ZMod (p ^ b)) = (q.q : ZMod (p ^ b))
  sign_frob : (frob.2 : ℤ) = symbol q.asIdeal
  large : ∀ r : ℕ, r.Prime → (r : 𝓞 F) ∈ q.asIdeal → Module.finrank ℚ F + 1 < r
  away : (p : 𝓞 F) ∉ q.asIdeal
  value : (ZMod (p ^ b))ˣ × ℤˣ → ℂ
  value_at_zero : ∀ t, IsDirichletValue (classCoeff p symbol b t) 0 (value t)
  coeff : (ZMod (p ^ b))ˣ × ℤˣ → ℤ
  smoothing : ∀ t, (coeff t : ℂ) = value t - (q.q : ℂ) * value (t * frob⁻¹)
  gal : Gal(Ω/E)
  order : ℕ
  positive : 0 < order
  generates : ∀ x : Gal(Ω/E), ∃ i : ℕ, (gal^i)⁻¹ * x ∈ layerKer p E b
  order_iff : ∀ i : ℕ, gal^i ∈ layerKer p E b ↔ order ∣ i

namespace LayerRibetDatum

variable {p E b}

variable (D : LayerRibetDatum (p := p) (E := E) (b := b))

abbrev generator : (cyc).range := (cyc).rangeRestrict D.gal

theorem cyclic : ∀ a : (cyc).range, ∃ i : ℕ, a = D.generator ^ i := by
  rintro ⟨_,x,rfl⟩
  obtain ⟨i,hi⟩ := D.generates x
  refine ⟨i, Subtype.ext ?_⟩
  change cyc x = (cyc D.gal) ^ i
  change cyc ((D.gal^i)⁻¹ * x) = 1 at hi
  rw [map_mul, map_inv, map_pow, inv_mul_eq_one] at hi
  exact hi.symm

theorem order_generator (i : ℕ) : D.generator ^ i = 1 ↔ D.order ∣ i := by
  rw [← D.order_iff, layerKer, MonoidHom.mem_ker, map_pow]
  exact Subtype.ext_iff

/-- The signed integer coefficient already has the two conjugation readings combined.
Its index is an actual element of the cyclotomic image. -/
def signed (a : (cyc).range) : ℤ_[p] :=
  ((D.coeff (a.val, 1) - D.coeff (-a.val, -1) : ℤ) : ℤ_[p])

def polynomial : ℤ_[p][X] :=
  ∑ i : Fin D.order, C (((D.coeff (layerClass p E b (D.gal ^ (i : ℕ)) false) -
    D.coeff (layerClass p E b (D.gal ^ (i : ℕ)) true) : ℤ)) : ℤ_[p]) * X ^ (i : ℕ)

local instance : NeZero (p^b) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

/-- The integral minus Stickelberger element on the cyclotomic image. -/
noncomputable def thetaSharp : (ℤ_[p])[(cyc).range] := by
  classical
  let := Fintype.ofFinite (cyc).range
  exact stickelbergerElemSharpR D.signed

/-- The polynomial in the odd endpoint evaluates to the positive powers (the sharp
convention). Every element of the image occurs once, also at the trivial layer. -/
theorem eval_polynomial : evalGen ℤ_[p] D.generator D.polynomial = D.thetaSharp := by
  classical
  let := Fintype.ofFinite (cyc).range
  have ho : orderOf D.generator = D.order :=
    Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((D.order_generator _).2 dvd_rfl))
      ((D.order_generator _).1 (pow_orderOf_eq_one _))
  let e : Fin D.order ≃ (cyc).range := Equiv.ofBijective (fun i : Fin D.order ↦ D.generator ^ (i : ℕ))
    ⟨fun i j hij ↦ Fin.ext (by
      have h := pow_eq_pow_iff_modEq.1 hij
      simpa [ho, Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using h),
     fun a ↦ by
      obtain ⟨i, rfl⟩ := D.cyclic a
      exact ⟨⟨i % D.order, Nat.mod_lt _ D.positive⟩, by
        change D.generator ^ (i % D.order) = D.generator ^ i
        rw [← ho, pow_mod_orderOf]⟩⟩
  unfold polynomial thetaSharp stickelbergerElemSharpR
  rw [map_sum]
  apply Fintype.sum_equiv e
  intro i
  change _ = MonoidAlgebra.single (D.generator ^ (i : ℕ)) (D.signed _)
  rw [map_mul, evalGen_X_pow]
  rw [show evalGen ℤ_[p] D.generator (C _) = MonoidAlgebra.single 1 _ from aeval_C _ _,
    MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul, mul_one]
  congr 1
  simp [signed, layerClass, e, generator]
  rfl

/-- The actual module acted on by X in the layer. We deplete at all p-primes and
smooth at the primes above q. The arithmetic comparison of place sets is required
by the dual rows and the analytic Euler factors in the presentation. -/
abbrev selmer := Module.AEval' (tensorEnd ℤ_[p] (Sel.minusAct (placesDividing (layerField p E b) p)
  (layerPlacesAbove p E b D.q) (layerTwistAut b D.q 1 true)
  (layerTwistAut b D.q D.gal false) (layerTwistAut_mul_conj b D.q D.gal)))

instance selmerFinite : Module.Finite ℤ_[p][X] D.selmer := by
  have := finite_brumerStark_rayClassGroup (H := layerField p E b) (finite_layerPlacesAbove b D.q)
  have hS : (placesDividing (layerField p E b) p \ layerPlacesAbove p E b D.q).Finite :=
    (New.finite_natCast_mem (K := layerField p E b) p).subset Set.sdiff_subset
  exact Sel.finite_aeval_minus hS (layerTwistAut b D.q 1 true) (layerTwistAut b D.q D.gal false)
    (layerTwistAut_mul_conj b D.q D.gal) ℤ_[p]

abbrev Presentation :=
  RibetLayerPresentation D.positive D.cyclic D.order_generator D.selmer D.thetaSharp

end LayerRibetDatum
end New.OddPart.SelmerLayer
end
