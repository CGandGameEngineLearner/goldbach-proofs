import Mathlib
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Conjugacy
import Conjectures.LanglandsBridges.V4HyperspecialHopfMatrixModel
import Conjectures.LanglandsBridges.V4TwistedMatrixAdelicDiscreteness
import Conjectures.Liuxiv.UnipotentRadicalCriterion

/-!
# Geometric fibres of a hyperspecial model

The compact ball in the valued completion controls the local ring. For the
geometric fibres, formal smoothness lifts a zero product through each
infinitesimal thickening of a polynomial presentation. The order of a power
series and Krull intersection then reduce the domain statement to idempotents.

For the group statement we use matrix coordinates, a cocharacter with maximal
weight separation, and the closure of a scalar orbit in a simple representation.
A linear functional fixed by the unipotent subgroup detects every nonzero
point of a minimal cone. Krull's principal ideal theorem makes the orbit of
each such point a singleton. Passing to simple subquotients and then to a
regular open set eliminates the central elements of p-power order.

The local compactness input is TMA.box. The matrix realization uses HopfD.
The algebraic group computations use LiuWeyl's matrix and tangent space
lemmas. The common fixed vector argument uses the Liuxiv criterion.
-/

section
/- Compact DVRs. The nested coset argument follows the proof of adic completeness
in Mathlib.NumberTheory.LocalField.Basic (Andrew Yang, Apache-2.0). -/
namespace HypFib
open IsLocalRing
open scoped Pointwise

theorem compactHenselOfBall (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [CompactSpace R] :
    HenselianLocalRing R := by
  let I := maximalIdeal R
  have : IsAdicComplete I R := by
    refine { prec' := ?_ }
    intro f hf
    let A (n : ℕ) := f n +ᵥ ((I ^ n : Ideal R) : Set R)
    have dec (n : ℕ) : A (n+1) ⊆ A n := by
      apply (Set.vadd_set_subset_vadd_set_iff.mpr
        (Ideal.pow_le_pow_right (I := I) n.le_succ)).trans
      simpa [A] using (hf n.le_succ).symm
    have cl (n : ℕ) : IsClosed (A n) :=
      (IsNoetherianRing.isClosed_ideal (I ^ n)).vadd (f n)
    obtain ⟨z,hz⟩ := (cl 0).isCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      A dec (by simp [A]) cl
    refine ⟨z, fun n => ?_⟩
    obtain ⟨y,hy,rfl⟩ := Set.mem_iInter.mp hz n
    simpa [SModEq.sub_mem] using hy
  refine { is_henselian := ?_ }
  intro f hf x hx hx'
  exact HenselianRing.is_henselian (I := I) f hf x hx (hx'.map (Ideal.Quotient.mk I))

theorem compactValuedOfBall (K Γ : Type) [Field K] [LinearOrderedCommGroupWithZero Γ]
    [Valued K Γ] [(Valued.v (R := K)).IsNontrivial]
    [CompactSpace (Valued.integer K)] :
    IsDiscreteValuationRing (Valued.integer K) ∧
    HenselianLocalRing (Valued.integer K) ∧
    Finite (ResidueField (Valued.integer K)) := by
  let W := (Valued.integer K)
  have : IsDiscreteValuationRing W := Valued.integer.isDiscreteValuationRing_of_compactSpace
  refine ⟨inferInstance, compactHenselOfBall W, ?_⟩
  change Finite (↥W ⧸ (maximalIdeal W).toAddSubgroup)
  apply (maximalIdeal W).toAddSubgroup.quotient_finite_of_isOpen
  have e : ((maximalIdeal W).toAddSubgroup : Set W) =
      (fun x : W => (x : K)) ⁻¹' {x : K | Valued.v.restrict x < 1} := by
    ext x
    exact ((show x ∈ maximalIdeal W ↔ ¬IsUnit x from Iff.rfl).trans Valuation.Integer.not_isUnit_iff_valuation_lt_one).trans
      Valued.v.restrict_lt_one_iff.symm
  rw [e]
  exact (Valued.isOpen_ball K 1).preimage continuous_subtype_val

end HypFib
end

section
namespace HypFib
open Filter Topology IsLocalRing

variable {E Γ K : Type} [Field E] [Field K] [LinearOrderedCommGroupWithZero Γ] [Valued E Γ]

/-- Passing to a subfield with its own value group only needs continuity
    of the inverse on the compact image of the unit ball. -/
theorem compactComap (j : K →+* E)
    (hc : IsCompact ((Set.range j) ∩ ((Valued.v (R := E)).valuationSubring : Set E)))
    (hnt : ∃ a, 1 < Valued.v (j a)) :
    let O := (Valued.v (R := E)).valuationSubring.comap j
    IsDiscreteValuationRing O ∧ HenselianLocalRing O ∧ Finite (ResidueField O) := by
  classical
  let w := (Valued.v (R := E)).comap j
  letI : Valued K Γ := Valued.mk' w
  have hn : (Valued.v (R := K)).IsNontrivial :=
    Valuation.IsNontrivial_iff_exists_one_lt.mpr hnt
  let S := Set.range j ∩ ((Valued.v (R := E)).valuationSubring : Set E)
  have hs : CompactSpace S := isCompact_iff_compactSpace.mp hc
  choose f hf using (show ∀ x : S, ∃ a, j a = x.val from fun x => x.property.1)
  have cf : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    intro U hU
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp hU
    obtain ⟨r,s,hr,hs',he⟩ := Valuation.restrict_exists_div_eq w γ
    let t : K := r/s
    have et : w.restrict t = γ.val := (map_div₀ _ r s).trans he
    have ht : 0 < Valued.v (j t) := by
      change 0 < w (r/s)
      rw [map_div₀]
      exact div_pos hr hs'
    let D := {a : E | Valued.v.restrict (a - x.val) < Valued.v.restrict (j t)}
    have hD : D ∈ 𝓝 x.val := by
      apply Valued.mem_nhds.mpr
      refine ⟨Units.mk0 (Valued.v.restrict (j t)) ?_, Set.Subset.rfl⟩
      have ht' : j t ≠ 0 := by
        intro e
        rw [e, map_zero] at ht
        exact lt_irrefl _ ht
      simp [ht']
    have hv : ContinuousAt (fun y : S => y.val) x := continuous_subtype_val.continuousAt
    apply mem_of_superset (hv.preimage_mem_nhds hD)
    intro y hy
    apply hγ
    change w.restrict (f y - f x) < γ.val
    rw [← et, Valuation.restrict_lt_iff]
    change Valued.v (j (f y - f x)) < Valued.v (j t)
    rw [map_sub, hf, hf]
    exact (Valuation.restrict_lt_iff _).mp hy
  have heq : Set.range f = (Valued.integer K : Set K) := by
    ext a
    constructor
    · rintro ⟨x,rfl⟩
      change Valued.v (j (f x)) ≤ 1
      rw [hf]
      exact x.property.2
    · intro ha
      let x : S := ⟨j a, ⟨⟨a,rfl⟩,ha⟩⟩
      exact ⟨x,j.injective (hf x)⟩
  have hcomp : CompactSpace (Valued.integer K) :=
    isCompact_iff_compactSpace.mp (heq ▸ isCompact_range cf)
  exact compactValuedOfBall K Γ

end HypFib
end

section
namespace HypFib
open IsLocalRing

variable {E Γ F : Type} [Field E] [Field F] [LinearOrderedCommGroupWithZero Γ] [Valued E Γ]

theorem boxField (i : F →+* E) (v : ValuationSubring F) [IsDiscreteValuationRing v]
    (hv : ∀ a, i a ∈ (Valued.v (R := E)).valuationSubring ↔ a ∈ v)
    (hbox : ∃ B : Set E, IsCompact B ∧ ∀ a, a ∈ v → i a ∈ B) :
    let D := Subfield.closure (closure (Set.range i))
    let O := (Valued.v (R := E)).valuationSubring.comap D.subtype
    IsDiscreteValuationRing O ∧ HenselianLocalRing O ∧ Finite (ResidueField O) := by
  let D := Subfield.closure (closure (Set.range i))
  let W := (Valued.v (R := E)).valuationSubring
  have hr : Set.range D.subtype = closure (Set.range i) := by
    have he : D ≤ i.fieldRange.topologicalClosure := Subfield.closure_le.mpr Set.Subset.rfl
    ext x
    exact ⟨by rintro ⟨a,rfl⟩; exact he a.property, fun hx =>
      ⟨⟨x,Subfield.subset_closure hx⟩, rfl⟩⟩
  apply compactComap D.subtype
  · rw [hr]
    obtain ⟨B, hB, hiB⟩ := hbox
    refine hB.of_isClosed_subset
      (isClosed_closure.inter (Valued.isClosed_valuationSubring E)) ?_
    rintro x ⟨hx,hx'⟩
    rw [← hB.isClosed.closure_eq]
    apply mem_closure_iff.mpr
    intro o ho hxo
    obtain ⟨_, ⟨hz, hw⟩, a, rfl⟩ :=
      mem_closure_iff.mp hx (o ∩ (W : Set E)) (ho.inter (Valued.isOpen_valuationSubring E))
        ⟨hxo,hx'⟩
    exact ⟨i a, hz, hiB a ((hv a).mp hw)⟩
  · obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible v
    have ht0 : (t : F) ≠ 0 := fun e => ht.ne_zero (Subtype.ext e)
    let a := (t : F)⁻¹
    have ha : a ∉ v := by
      intro ha
      have hu : IsUnit t := isUnit_iff_exists_inv.mpr
        ⟨⟨a,ha⟩, Subtype.ext (mul_inv_cancel₀ ht0)⟩
      exact ht.not_isUnit hu
    have hi : i a ∈ D := Subfield.subset_closure (subset_closure ⟨a,rfl⟩)
    exact ⟨⟨i a,hi⟩, lt_of_not_ge (fun h => ha ((hv a).mp h))⟩

end HypFib
end

section
namespace HypFib
theorem localRingFacts : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let B := AlgebraicClosure F
    ∀ (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
      (V : ValuationSubring B),
    let E := V.valuation.Completion
    let OE := (Valued.v (R := E)).valuationSubring
    let inc := fun x : B => (↑(WithVal.toVal V.valuation x) : E)
    let D := Subfield.closure (closure (Set.range fun x : F => inc (algebraMap F B x)))
    let O := OE.comap D.subtype
    let κ := IsLocalRing.ResidueField O
    V.comap (algebraMap F B) = v.val →
    IsDiscreteValuationRing O ∧ HenselianLocalRing O ∧ Finite κ) := by
  intro p hp F hF ha hff B v V E OE inc D O κ hv
  letI : IsDiscreteValuationRing v.val := v.property
  exact boxField (TMA.emb V) v.val (TMA.memV v V hv) (TMA.box v V hv (ZMod p))

end HypFib
end

section
namespace HypFib

theorem connected_domain (A : Type) [CommRing A] [Nontrivial A] [IsNoetherianRing A]
    (hc : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    (hl : ∀ (m : Ideal A), m.IsMaximal → ∀ a b : A, a * b = 0 →
      (∀ n : ℕ, a ∈ m ^ n) ∨ (∀ n : ℕ, b ∈ m ^ n)) : IsDomain A := by
  suffices h : NoZeroDivisors A from @NoZeroDivisors.to_isDomain A _ _ h
  constructor
  intro a b hab
  let I : Ideal A := (Submodule.span A ({a} : Set A)).annihilator
  have hI (x : A) : x ∈ I ↔ x * a = 0 := Submodule.mem_annihilator_span_singleton a x
  have hsup : I ⊔ I.annihilator = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨hi, hj⟩ := sup_le_iff.mp hle
    have hu (x : A) (hx : ∀ n : ℕ, x ∈ m ^ n) : ∃ r : m, (r : A) * x = x := by
      apply (Ideal.mem_iInf_smul_pow_eq_bot_iff m x).mp
      rw [Submodule.mem_iInf]
      intro i
      rw [smul_eq_mul, Ideal.mul_top]
      exact hx i
    have hsmall : I ≤ m • I := by
      intro x hx
      rcases hl m hm x a ((hI x).mp hx) with h | h
      · obtain ⟨r, hr⟩ := hu x h
        exact hr ▸ (show (r : A) * x ∈ m • I from Ideal.mul_mem_mul r.property hx)
      · obtain ⟨r, hr⟩ := hu a h
        have hr' : 1 - (r : A) ∈ I := (hI _).mpr (by rw [sub_mul, one_mul, hr, sub_self])
        exact False.elim (hm.ne_top (m.eq_top_iff_one.mpr
          (by simpa using m.add_mem (hi hr') r.property)))
    obtain ⟨r, hr, hh⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul
      m I (IsNoetherian.noetherian I) hsmall
    have hJ : 1 - r ∈ I.annihilator := by
      apply Submodule.mem_annihilator.mpr
      intro x hx
      rw [sub_smul, one_smul, hh x hx, sub_self]
    exact hm.ne_top (m.eq_top_iff_one.mpr (by simpa using m.add_mem (hj hJ) hr))
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp
    (show (1 : A) ∈ I ⊔ I.annihilator by rw [hsup]; exact Submodule.mem_top)
  have he : u * u = u := by
    have hz : v * u = 0 := Submodule.mem_annihilator.mp hv u hu
    simpa only [add_mul, hz, add_zero, one_mul] using congrArg (· * u) huv
  rcases hc u he with h | h
  · subst u
    rw [zero_add] at huv
    subst v
    right
    simpa using Submodule.mem_annihilator.mp hv b ((hI b).mpr (by rw [mul_comm, hab]))
  · subst u
    left
    simpa using (hI 1).mp hu

end HypFib
end

section
namespace HypFib

theorem lift_zero_product {k A B : Type} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.FormallySmooth k A]
    (f : B →ₐ[k] A) (hf : Function.Surjective f) (a b : A) (hab : a * b = 0)
    (n : ℕ) (hn : n ≠ 0) :
    ∃ p q : B, f p = a ∧ f q = b ∧ p * q ∈ (RingHom.ker f) ^ n := by
  let I := RingHom.ker f
  let π := Ideal.Quotient.mk (I ^ n)
  let g : (B ⧸ I ^ n) →ₐ[k] A := Ideal.Quotient.liftₐ (I ^ n) f
    (fun _ hx => RingHom.mem_ker.mp (Ideal.pow_le_self hn hx))
  have hπ (x : B) : g (π x) = f x := rfl
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨y, rfl⟩ := hf x
    exact ⟨π y, hπ y⟩
  have hk : IsNilpotent (RingHom.ker g) := by
    have hle : RingHom.ker g ≤ I.map π := by
      intro x hx
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.mem_map_of_mem π (show y ∈ I from hx)
    refine ⟨n, le_bot_iff.mp ?_⟩
    refine (Ideal.pow_right_mono hle n).trans ?_
    rw [← Ideal.map_pow, Ideal.map_quotient_self]
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k A) g hg hk
  have hs (x : A) : g (s x) = x := Algebra.FormallySmooth.liftOfSurjective_apply _ _ _ _ x
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (s a)
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (s b)
  refine ⟨p, q, (congrArg g hp).trans (hs a), (congrArg g hq).trans (hs b), ?_⟩
  change p * q ∈ I ^ n
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, hp, hq, ← map_mul, hab, map_zero]

end HypFib
end

section
namespace HypFib
open MvPolynomial

theorem centred_presentation (k A : Type) [Field k] [IsAlgClosed k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (m : Ideal A) (hm : m.IsMaximal) :
    ∃ f : MvPolynomial m k →ₐ[k] A, Function.Surjective f ∧
      RingHom.ker f ≤ idealOfVars m k ∧ (idealOfVars m k).map f ≤ m := by
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  let : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  let ι : (A ⧸ m) →ₐ[k] k := IsAlgClosed.lift
  let φ : A →ₐ[k] k := ι.comp (Ideal.Quotient.mkₐ k m)
  have hφ (x : A) : φ x = 0 ↔ x ∈ m := by
    change ι (Ideal.Quotient.mk m x) = 0 ↔ _
    have hi : Function.Injective ι := ι.injective
    rw [← map_zero ι, hi.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  let f : MvPolynomial m k →ₐ[k] A := aeval (fun i : m => (i : A))
  have hf (i : m) : f (X i) = i.val := aeval_X _ _
  have hfC (a : k) : f (C a) = algebraMap k A a := aeval_C _ _
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x
    have hx : x - algebraMap k A (φ x) ∈ m := by
      rw [← hφ, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
    exact ⟨X (⟨_, hx⟩ : m) + C (φ x), by rw [map_add, hf, hfC]; exact sub_add_cancel _ _⟩
  · let J := idealOfVars m k
    have hh (p : MvPolynomial m k) : p - C (φ (f p)) ∈ J := by
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [hfC, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
        exact J.zero_mem
      | add p q hp hq =>
        rw [map_add, map_add, map_add, add_sub_add_comm]
        exact J.add_mem hp hq
      | mul_X p i _ =>
        rw [map_mul, map_mul, hf, (hφ _).mpr i.property, mul_zero, map_zero, sub_zero]
        exact J.mul_mem_left p (Ideal.subset_span (Set.mem_range_self i))
    intro p hp
    have he : f p = 0 := RingHom.mem_ker.mp hp
    simpa only [he, map_zero, sub_zero] using hh p
  · rw [Ideal.map_le_iff_le_comap]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (Ideal.mem_comap.mpr (show f (X i) ∈ m by rw [hf]; exact i.property))

end HypFib
end

section
namespace HypFib
open MvPolynomial
variable {σ k : Type} [Field k]

theorem order_iff (p : MvPolynomial σ k) (n : ℕ) :
    p ∈ idealOfVars σ k ^ n ↔ n ≤ (p : MvPowerSeries σ k).order := by
  rw [mem_pow_idealOfVars_iff']
  constructor
  · intro h
    exact MvPowerSeries.nat_le_order (fun d hd => by rw [coeff_coe, h d hd])
  · intro h d hd
    rw [← coeff_coe]
    exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hd) h)

theorem vars_product (p q : MvPolynomial σ k) (i j : ℕ)
    (h : p * q ∈ idealOfVars σ k ^ (i + j)) :
    p ∈ idealOfVars σ k ^ i ∨ q ∈ idealOfVars σ k ^ j := by
  rw [order_iff, coe_mul, MvPowerSeries.order_mul, Nat.cast_add] at h
  rw [order_iff, order_iff]
  by_contra! h'
  exact (ENat.add_lt_add h'.1 h'.2).not_ge h

end HypFib
end

section
namespace HypFib
open MvPolynomial

theorem geometricDomain (k A : Type) [Field k] [IsAlgClosed k] [CommRing A]
    [Algebra k A] [Algebra.Smooth k A] [Nontrivial A]
    (hc : ∀ e : A, e * e = e → e = 0 ∨ e = 1) : IsDomain A := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  apply connected_domain A hc
  intro m hm a b hab
  obtain ⟨f, hf, hker, hmap⟩ := centred_presentation k A m hm
  have descend (x : MvPolynomial m k) (n : ℕ) (hx : x ∈ idealOfVars m k ^ n) :
      f x ∈ m ^ n := by
    have h := Ideal.mem_map_of_mem f hx
    rw [Ideal.map_pow] at h
    exact Ideal.pow_right_mono hmap n h
  by_contra! h
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
  obtain ⟨p, q, hp, hq, hpq⟩ := lift_zero_product f hf a b hab (i + (j+1)) (Nat.succ_ne_zero _)
  rcases vars_product p q i (j+1) (Ideal.pow_right_mono hker _ hpq) with h | h
  · exact hi (hp ▸ descend p i h)
  · exact hj (hq ▸ descend q j (Ideal.pow_le_pow_right (Nat.le_succ j) h))

end HypFib
end

section
namespace HypFib
open scoped TensorProduct

theorem domain_fibre (R A k : Type) [CommRing R] [CommRing A] [HopfAlgebra R A]
    [Algebra.Smooth R A] [Field k] [Algebra R k] [IsAlgClosed k]
    (hc : ∀ e : k ⊗[R] A, e * e = e → e = 0 ∨ e = 1) : IsDomain (k ⊗[R] A) := by
  let ε := Algebra.TensorProduct.lift (AlgHom.id R k)
    ((Algebra.ofId R k).comp (Bialgebra.counitAlgHom R A)) (fun x y => Commute.all _ _)
  have : Nontrivial (k ⊗[R] A) := domain_nontrivial ε (map_zero ε) (map_one ε)
  exact geometricDomain k _ hc

theorem domain_generic (R A L : Type) [CommRing R] [CommRing A] [HopfAlgebra R A]
    [Algebra.Smooth R A] [Field L] [Algebra R L] [IsAlgClosed L]
    (hinj : Function.Injective (algebraMap R L))
    (hc : ∀ e : L ⊗[R] A, e * e = e → e = 0 ∨ e = 1) : IsDomain A := by
  have : IsDomain (L ⊗[R] A) := domain_fibre R A L hc
  exact Function.Injective.isDomain (Algebra.TensorProduct.includeRight : A →ₐ[R] L ⊗[R] A)
    (Algebra.TensorProduct.includeRight_injective hinj)

end HypFib
end

section
namespace HypFib
open LiuWeyl LiuWeyl.WY LiuWeyl.WG

variable {G k : Type} [Group G] [Field k] {n : ℕ}
variable (f : G →* (M k n)ˣ)

def locus (N : Subgroup G) : Set (M k n) :=
  (fun x => (f x).val) '' (N : Set G)

lemma rho_inv (x : G) : (f x⁻¹).val = ((f x).val)⁻¹ := by
  rw [map_inv, Matrix.coe_units_inv]

lemma locus_group (N : Subgroup G) : GroupData (locus f N) := by
  constructor
  · exact ⟨1, N.one_mem, by simp only [map_one, Units.val_one]⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨(f x).isUnit, ⟨x⁻¹, N.inv_mem hx, rho_inv f x⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨x*y, N.mul_mem hx hy, by simp only [map_mul, Units.val_mul]⟩

lemma locus_units (N : Subgroup G) : units (locus f N) :=
  fun _ hx => (locus_group f N).det hx

lemma locus_mem (N : Subgroup G) {x : G} (hx : x ∈ N) : (f x).val ∈ locus f N :=
  ⟨x, hx, rfl⟩

lemma locus_conj (N : Subgroup G) (hn : N.Normal) (a : G) {z : M k n}
    (hz : z ∈ locus f N) : (f a).val * z * ((f a).val)⁻¹ ∈ locus f N := by
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨_, hn.conj_mem x hx a, by simp only [map_mul, Units.val_mul, rho_inv]⟩

def principal (N : Subgroup G) : Subgroup G where
  carrier := {x | (f x).val ∈ component (locus f N)}
  one_mem' := by
    change (f 1).val ∈ component (locus f N)
    rw [map_one]
    exact (comp_group (locus_group f N)).one
  mul_mem' := by
    intro x y hx hy
    change (f (x*y)).val ∈ component (locus f N)
    rw [map_mul]
    exact ((comp_group (locus_group f N)).group _ hx).2.2 _ hy
  inv_mem' := by
    intro x hx
    change (f x⁻¹).val ∈ component (locus f N)
    rw [rho_inv]
    exact ((comp_group (locus_group f N)).group _ hx).2.1

lemma principal_locus (N : Subgroup G) :
    locus f (principal f N) = component (locus f N) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hx
  · intro z hz
    obtain ⟨x, _, rfl⟩ := comp_sub hz
    exact ⟨x, hz, rfl⟩

lemma principal_normal (N : Subgroup G) (hn : N.Normal) : (principal f N).Normal := by
  constructor
  intro x hx a
  obtain ⟨S, hs, hi, ho, hz⟩ := (show (f x).val ∈ component (locus f N) from hx)
  let c : M k n → M k n := fun z => (f a).val * z * ((f a).val)⁻¹
  have hc : ratMat c := ((ratMat.const _).mul ratMat.id).mul (ratMat.const _)
  refine (show (f (a*x*a⁻¹)).val ∈ component (locus f N) from ?_)
  refine ⟨c '' S, ?_, irr_image hi (units_sub (locus_group f N) hs) hc, ?_,
    (f x).val, hz, ?_⟩
  · rintro _ ⟨z, hu, rfl⟩
    exact locus_conj f N hn a (hs hu)
  · refine ⟨1, ho, ?_⟩
    unfold c
    rw [mul_one, ← Matrix.coe_units_inv, Units.mul_inv]
  · unfold c
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, rho_inv]

lemma principal_le (hf : Function.Injective f) (N : Subgroup G) : principal f N ≤ N := by
  intro x hx
  have hz : (f x).val ∈ component (locus f N) := hx
  obtain ⟨y, hy, he⟩ := comp_sub hz
  exact (hf (Units.ext he)) ▸ (show y ∈ N from hy)

lemma central_of_principal (hi : irred (locus f ⊤)) (N : Subgroup G) (hn : N.Normal)
    (ho : principal f N = ⊥) (x : G) (hx : x ∈ N) (y : G) : Commute y x := by
  let c := fun z : M k n => z * (f x).val * z⁻¹ * (f x⁻¹).val
  have hc : ratMat c :=
    ((ratMat.id.mul (ratMat.const _)).mul ratMat.inv).mul (ratMat.const _)
  have he (a : G) : c (f a).val = (f (a*x*a⁻¹*x⁻¹)).val := by
    unfold c
    rw [map_mul, map_mul, map_mul, Units.val_mul, Units.val_mul, Units.val_mul, rho_inv f a]
  have h : y*x*y⁻¹*x⁻¹ ∈ principal f N := by
    refine (show (f (y*x*y⁻¹*x⁻¹)).val ∈ component (locus f N) from ?_)
    refine ⟨c '' locus f ⊤, ?_, irr_image hi (locus_units f ⊤) hc, ?_,
      (f y).val, locus_mem f ⊤ (Subgroup.mem_top y), he y⟩
    · rintro _ ⟨_, ⟨a, _, rfl⟩, rfl⟩
      rw [he]
      exact locus_mem f N (N.mul_mem (hn.conj_mem x hx a) (N.inv_mem hx))
    · refine ⟨(f 1).val, locus_mem f ⊤ (Subgroup.mem_top 1), ?_⟩
      rw [he, one_mul, inv_one, mul_one, mul_inv_cancel, map_one] <;> rfl
  rw [ho, Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
  exact h

end HypFib
end

section
namespace HypFib

theorem uniform_nil {n : ℕ} {k : Type} [Field k]
    (hn : 0 < n) (x : (Matrix (Fin n) (Fin n) k)ˣ) (hp : Nat.Prime (ringChar k))
    (h : ∃ r : ℕ, x ^ (ringChar k ^ r) = 1) : (x.val - 1) ^ n = 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  have : Fact (ringChar k).Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := h
  let a := x.val - 1
  have ha : a ^ (ringChar k ^ r) = 0 := by
    unfold a
    rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _), one_pow,
      ← Units.val_pow_eq_pow_val, hr, Units.val_one, sub_self]
  have hz : (Matrix.toLin' a) ^ (ringChar k ^ r) = 0 := by
    rw [← Matrix.toLin'_pow, ha, map_zero]
  apply Matrix.toLin'.injective
  change Matrix.toLin' (a ^ n) = Matrix.toLin' 0
  rw [Matrix.toLin'_pow, map_zero]
  have hh := Module.End.ker_pow_le_ker_pow_finrank (Matrix.toLin' a) (ringChar k ^ r)
  rw [hz, LinearMap.ker_zero, Module.finrank_pi, Fintype.card_fin, top_le_iff] at hh
  exact LinearMap.ker_eq_top.mp hh

end HypFib
end

section
namespace HypFib
open LiuWeyl LiuWeyl.WY LiuWeyl.WG

variable {G k : Type} [Group G] [Field k] {n : ℕ}
variable (f : G →* (M k n)ˣ)

lemma at_point {S : Set (M k n)} (hu : units S)
    {x : M k n} (hx : IsUnit x.det) (h : point S x)
    {p : M k n → k} (hp : rational p) (hz : ∀ y ∈ S, p y = 0) : p x = 0 := by
  obtain ⟨d, q, hq⟩ := hp
  apply (hx.pow d).mul_right_eq_zero.mp
  rw [← hq x hx]
  apply h
  intro y hy
  rw [← ev_self, hq y (hu y hy), hz y hy, mul_zero]

lemma on_locus (N : Subgroup G) {x : G} (hx : point (locus f N) (f x).val)
    {p : M k n → k} (hp : rational p) (hz : ∀ y ∈ N, p (f y).val = 0) :
    p (f x).val = 0 := by
  apply at_point (locus_units f N) (locus_units f ⊤ _ (locus_mem f ⊤ (Subgroup.mem_top x))) hx hp
  rintro _ ⟨y, hy, rfl⟩
  exact hz y hy

def hull (N : Subgroup G) : Subgroup G where
  carrier := {x | point (locus f N) (f x).val}
  one_mem' := rational_point (locus_mem f N N.one_mem)
  inv_mem' := by
    intro x hx p hp
    rw [rho_inv]
    apply on_locus f N (x := x) hx (ratMat.inv.ev p)
    intro y hy
    change ev ((f y).val)⁻¹ p = 0
    rw [← rho_inv]
    exact rational_point (locus_mem f N (N.inv_mem hy)) p hp
  mul_mem' := by
    intro x y hx hy p hp
    rw [map_mul, Units.val_mul]
    apply on_locus f N (x := x) hx ((ratMat.id.mul (ratMat.const (f y).val)).ev p)
    intro a ha
    apply on_locus f N (x := y) hy (((ratMat.const (f a).val).mul ratMat.id).ev p)
    intro b hb
    exact (show ev ((f a).val * (f b).val) p = 0 by
      rw [← Units.val_mul, ← map_mul]
      exact rational_point (locus_mem f N (N.mul_mem ha hb)) p hp)

lemma le_hull (N : Subgroup G) : N ≤ hull f N :=
  fun _ hx => rational_point (locus_mem f N hx)

lemma normal_hull (N : Subgroup G) (hn : N.Normal) : (hull f N).Normal := by
  constructor
  intro x hx a p hp
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, rho_inv]
  apply on_locus f N (x := x) hx
    ((((ratMat.const (f a).val).mul ratMat.id).mul (ratMat.const ((f a).val)⁻¹)).ev p)
  intro y hy
  exact rational_point (locus_conj f N hn a (locus_mem f N hy)) p hp

lemma irred_hull (N : Subgroup G) (hi : irred (locus f N)) :
    irred (locus f (hull f N)) := by
  have he (p : P k n) : zero (locus f (hull f N)) p ↔ zero (locus f N) p := by
    constructor
    · rintro h _ ⟨x, hx, rfl⟩
      exact h _ (locus_mem f _ (le_hull f N hx))
    · rintro h _ ⟨x, hx, rfl⟩
      exact (ev_self (f x).val p).symm.trans ((show point (locus f N) (f x).val from hx) p h)
  intro p q
  rw [he, he, he]
  exact hi p q

lemma rat_power (m : ℕ) : ratMat (fun x : M k n => (x - 1)^m) := by
  have ha : ratMat (fun x : M k n => x - 1) := by
    intro i j
    simp only [Matrix.sub_apply, sub_eq_add_neg]
    exact (rat_entry i j).add (rat_const _)
  induction m with
  | zero =>
    simp only [pow_zero]
    exact ratMat.const _
  | succ m ih =>
    simp only [pow_succ]
    exact ih.mul ha

lemma nil_hull (N : Subgroup G) (hn : 0 < n) (hp : Nat.Prime (ringChar k))
    (hu : ∀ y ∈ N, ∃ r : ℕ, y ^ (ringChar k ^ r) = 1)
    (x : G) (hx : x ∈ hull f N) : ((f x).val - 1)^n = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  apply on_locus f N (x := x) hx (rat_power n i j)
  intro y hy
  have hh : ∃ r : ℕ, (f y) ^ (ringChar k ^ r) = 1 := by
    obtain ⟨r, hr⟩ := hu y hy
    exact ⟨r, by rw [← map_pow, hr, map_one]⟩
  exact congrArg (fun a : M k n => a i j) (uniform_nil hn (f y) hp hh)

end HypFib
end

section
namespace HypFib
open LiuWeyl LiuWeyl.WY LiuWeyl.WG

variable {G k : Type} [Group G] [Field k] {n : ℕ}
variable (f : G →* (M k n)ˣ)

open scoped TensorProduct
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] [Algebra R k]
variable (u : G → A →ₐ[R] k) (w : IX n → A)

noncomputable def baseEval (x : G) : k ⊗[R] A →ₐ[k] k :=
  Algebra.TensorProduct.lift (AlgHom.id k k) (u x) (fun _ _ => Commute.all _ _)

noncomputable def polyLift (k : Type) [Field k] [Algebra R k] :
    P k n →ₐ[k] (k ⊗[R] A) :=
  MvPolynomial.aeval (fun i => (1 : k) ⊗ₜ[R] w i)

lemma polyEval (hw : ∀ x i, u x (w i) = coords (f x).val i) (x : G) (q : P k n) :
    baseEval u x (polyLift (R := R) w k q) = ev (f x).val q := by
  rw [polyLift, WG.eval_map, ev_self]
  congr 2
  funext i
  simp only [baseEval, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, one_mul, hw]

lemma eval_surjective (hu : Function.Surjective u) :
    Function.Surjective (baseEval u) := by
  intro e
  obtain ⟨x, he⟩ := hu ((e.restrictScalars R).comp Algebra.TensorProduct.includeRight)
  refine ⟨x, ?_⟩
  apply AlgHom.ext
  intro t
  induction t with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul c a =>
    rw [baseEval, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, he]
    change c * e ((1 : k) ⊗ₜ[R] a) = e (c ⊗ₜ[R] a)
    rw [← smul_eq_mul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

lemma irred_all [IsAlgClosed k] [Algebra.Smooth R A] [IsDomain (k ⊗[R] A)]
    (hu : Function.Surjective u) (hw : ∀ x i, u x (w i) = coords (f x).val i) :
    irred (locus f ⊤) := by
  have hh (p : P k n) : zero (locus f ⊤) p ↔ polyLift (R := R) w k p = 0 := by
    constructor
    · intro hz
      apply IsNilpotent.eq_zero
      apply WC.nil_of_points k
      intro e
      obtain ⟨x, rfl⟩ := eval_surjective u hu e
      rw [polyEval f u w hw, ev_self]
      exact hz _ (locus_mem f ⊤ (Subgroup.mem_top x))
    · rintro he _ ⟨x, _, rfl⟩
      change MvPolynomial.eval (coords (f x).val) p = 0
      rw [← ev_self, ← polyEval f u w hw, he, map_zero]
  intro p q
  rw [hh, hh, hh, map_mul]
  exact mul_eq_zero.mp

lemma closed_hull (hw : ∀ x i, u x (w i) = coords (f x).val i) (N : Subgroup G) (y : G)
    (hy : ∀ (l : ℕ) (c : Fin l → k) (a : Fin l → A),
      (∀ x ∈ hull f N, ∑ i, c i * u x (a i) = 0) → ∑ i, c i * u y (a i) = 0) :
    y ∈ hull f N := by
  intro p hp
  obtain ⟨l, c, a, he⟩ := TensorProduct.exists_sum_tmul_eq (polyLift (R := R) w k p)
  have hr (x : G) : ev (f x).val p = ∑ i, c i * u x (a i) := by
    rw [← polyEval f u w hw, he, map_sum]
    rfl
  rw [hr]
  apply hy
  intro x hx
  rw [← hr]
  exact (show point (locus f N) (f x).val from hx) p hp

end HypFib
end

section
namespace HypFib
open LiuWeyl LiuWeyl.WY LiuWeyl.WG

variable {G k : Type} [Group G] [Field k] {n : ℕ}
variable (f : G →* (M k n)ˣ)

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] [Algebra R k]
variable (u : G → A →ₐ[R] k)

def regTest : Prop :=
  ∀ a : A, ∃ q : M k n → k, rational q ∧ ∀ x, q (f x).val = u x a

lemma connected_test (hreg : regTest f u) (N : Subgroup G) (hi : irred (locus f N))
    (l : ℕ) (c : Fin l → k) (a : Fin l → A)
    (he : ∀ x ∈ N, ∑ i, c i * u x (a i) = 0 ∨ ∑ i, c i * u x (a i) = 1) :
    (∀ x ∈ N, ∑ i, c i * u x (a i) = 0) ∨ (∀ x ∈ N, ∑ i, c i * u x (a i) = 1) := by
  choose q hq eq using hreg
  let t := fun z => ∑ i, c i * q (a i) z
  have ht : rational t := rat_sum Finset.univ
    (fun i z => c i * q (a i) z) (fun i => (rat_const _).mul (hq _))
  have et (x : G) : t (f x).val = ∑ i, c i * u x (a i) := by simp only [t, eq]
  have hr := ht.add (rat_const (-1))
  have hz : ∀ z ∈ locus f N, t z * (t z + -1) = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    change t (f x).val * (t (f x).val + -1) = 0
    rw [et]
    rcases he x hx with h|h <;> simp only [h, zero_mul, add_neg_cancel, mul_zero]
  rcases irred_rational hi (locus_units f N) ht hr hz with h|h
  · exact Or.inl (fun x hx => (et x).symm.trans (h _ (locus_mem f N hx)))
  · right
    intro x hx
    rw [← et, ← sub_eq_zero, sub_eq_add_neg]
    exact h _ (locus_mem f N hx)

def cellClosed (N : Subgroup G) : Prop :=
  ∀ y : G, (∀ (l : ℕ) (c : Fin l → k) (a : Fin l → A),
      (∀ x ∈ N, ∑ i, c i * u x (a i) = 0) → ∑ i, c i * u y (a i) = 0) → y ∈ N

def cellConnected (N : Subgroup G) : Prop :=
  ∀ (l : ℕ) (c : Fin l → k) (a : Fin l → A),
    (∀ x ∈ N, ∑ i, c i * u x (a i) = 0 ∨ ∑ i, c i * u x (a i) = 1) →
    (∀ x ∈ N, ∑ i, c i * u x (a i) = 0) ∨ (∀ x ∈ N, ∑ i, c i * u x (a i) = 1)

def pGroup (p : ℕ) (N : Subgroup G) : Prop := ∀ x ∈ N, ∃ r : ℕ, x ^ (p ^ r) = 1

theorem irredTrivial (hn : 0 < n) (hf : Function.Injective f)
    (hp : Nat.Prime (ringChar k)) (hreg : regTest f u)
    (w : IX n → A) (hw : ∀ x i, u x (w i) = coords (f x).val i)
    (hred : ∀ N : Subgroup G, N.Normal → cellClosed u N → cellConnected u N →
      pGroup (ringChar k) N → N = ⊥)
    (N : Subgroup G) (hN : N.Normal) (hi : irred (locus f N))
    (hu : pGroup (ringChar k) N) : N = ⊥ := by
  apply le_bot_iff.mp
  refine (le_hull f N).trans (le_of_eq (hred _ (normal_hull f N hN)
    (closed_hull f u w hw N) (connected_test f u hreg _ (irred_hull f N hi)) ?_))
  intro x hx
  have hnil := nil_hull f N hn hp hu x hx
  have : NeZero n := ⟨hn.ne'⟩
  have : Fact (ringChar k).Prime := ⟨hp⟩
  have he := pow_eq_zero_of_le
    (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hp.two_le n)) hnil
  rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _), one_pow, sub_eq_zero] at he
  refine ⟨n, hf ?_⟩
  rw [map_pow, map_one]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact he

lemma normal_central (hf : Function.Injective f) (hi : irred (locus f ⊤))
    (ht : ∀ N : Subgroup G, N.Normal → irred (locus f N) → pGroup (ringChar k) N → N = ⊥)
    (N : Subgroup G) (hN : N.Normal) (hu : pGroup (ringChar k) N)
    (x : G) (hx : x ∈ N) (y : G) : Commute y x := by
  apply central_of_principal f hi N hN _ x hx y
  exact ht _ (principal_normal f N hN) (by rw [principal_locus]; exact comp_irred (locus_group f N))
    (fun a ha => hu a (principal_le f hf N ha))

end HypFib
end

section
namespace HypFib
open LiuWeyl LiuWeyl.WY LiuWeyl.WG

variable {G k : Type} [Group G] [Field k] {n : ℕ}
variable (f : G →* (M k n)ˣ)

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] [Algebra R k]
variable (u : G → A →ₐ[R] k)

noncomputable def both (x : M k n) (i : Bool × IX n) : k :=
  if i.1 then x i.2.1 i.2.2 else x⁻¹ i.2.1 i.2.2

lemma rat_both (i : Bool × IX n) : rational (fun z : M k n => both z i) := by
  rcases i with ⟨_|_, i, j⟩
  · exact rat_inv i j
  · exact rat_entry i j

lemma rat_polynomial (φ : R →+* k) (p : MvPolynomial (Bool × IX n) R) :
    rational (fun z : M k n => MvPolynomial.eval₂ φ (both z) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval₂_C]
    exact rat_const _
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact hp.mul (rat_both _)

lemma reg_generators (v : Bool × IX n → A)
    (hv : Function.Surjective (MvPolynomial.aeval v : MvPolynomial (Bool × IX n) R →ₐ[R] A))
    (hw : ∀ x i, both (f x).val i = u x (v i)) : regTest f u := by
  intro a
  obtain ⟨p, rfl⟩ := hv a
  refine ⟨_, rat_polynomial (algebraMap R k) p, ?_⟩
  intro x
  have h : (MvPolynomial.aeval (both (f x).val) : MvPolynomial (Bool × IX n) R →ₐ[R] k) =
      (u x).comp (MvPolynomial.aeval v) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hw]
  exact DFunLike.congr_fun h p

lemma closed_generators (J : Ideal (MvPolynomial (Bool × IX n) k))
    (hJ : ∀ z : (M k n)ˣ, (∃ x, f x = z) ↔
      ∀ p ∈ J, MvPolynomial.eval (both z.val) p = 0) : WG.closed (locus f ⊤) := by
  intro z hz hp
  suffices ∃ x, f x = hz.unit by
    obtain ⟨x, hx⟩ := this
    exact ⟨x, Subgroup.mem_top _, (congrArg Units.val hx).trans hz.unit_spec⟩
  apply (hJ _).mpr
  intro p h
  have hr : rational (fun y : M k n => MvPolynomial.eval (both y) p) :=
    rat_polynomial (RingHom.id k) p
  rw [hz.unit_spec]
  refine at_point (locus_units f ⊤) ((Matrix.isUnit_iff_isUnit_det _).mp hz) hp hr ?_
  rintro _ ⟨x, _, rfl⟩
  exact (hJ (f x)).mp ⟨x, rfl⟩ p h

end HypFib
end

section
/-! Density for the block centralizer of a cocharacter over a locally finite field.
The jet and coordinate calculus is from LiuWeyl.WG.  There is no hypothesis
of reductivity, of a maximal torus, or of connectedness of the centralizer. -/

noncomputable section
namespace GroupRoute
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC
variable {k : Type} [Field k] {n : ℕ} {G S : Set (M k n)} {w : Fin n → ℤ}

def cut (S : Set (M k n)) (p : P k n) := {x | x ∈ S ∧ ev x p ≠ 0}

theorem cut_irred (hne : S.Nonempty) : ∃ p, (cut S p).Nonempty ∧ irred (cut S p) := by
  let A : Set (Ideal (P k n)) :=
    {J | ∃ p, (cut S p).Nonempty ∧ I (cut S p) = J}
  have ha : A.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨_,1,⟨x,hx,by rw [map_one]; exact one_ne_zero⟩,rfl⟩
  obtain ⟨J,⟨p,hp,rfl⟩,hm⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian (P k n) (P k n)) A ha
  refine ⟨p,hp,?_⟩
  intro a b hab
  by_cases hz : zero (cut S p) a
  · exact Or.inl hz
  right
  unfold zero at hz
  push Not at hz
  obtain ⟨x,hx,hxa⟩ := hz
  have hn : (cut S (p*a)).Nonempty :=
    ⟨x,hx.1,by rw [map_mul]; exact mul_ne_zero hx.2 (by rw [ev_self]; exact hxa)⟩
  have hs : cut S (p*a) ⊆ cut S p := by
    rintro y ⟨hy,he⟩
    rw [map_mul] at he
    exact ⟨hy,left_ne_zero_of_mul he⟩
  have hl : I (cut S p) ≤ I (cut S (p*a)) :=
    fun _ hf => mem_I.mpr fun y hy => mem_I.mp hf y (hs hy)
  have he := eq_of_le_of_not_lt hl (hm _ ⟨p*a,hn,rfl⟩)
  rw [← mem_I,he,mem_I]
  intro y hy
  have e := hab y (hs hy)
  rw [map_mul,← ev_self y a] at e
  have t := hy.2
  rw [map_mul] at t
  exact (mul_eq_zero.mp e).resolve_left (right_ne_zero_of_mul t)

theorem point_cut {p : P k n} {x v : M k n} (hp : ev x p ≠ 0)
    (hv : point S (path x v)) : point (cut S p) (path x v) := by
  intro f hf
  have hu : IsUnit (ev (path x v) p) := by
    apply eps_unit (show 0 < 2 by decide)
    change drop k (ev (path x v) p) ≠ 0
    rw [ev_map,path_drop]
    exact hp
  have he := hv (p*f) (by
    intro y hy
    rw [map_mul,← ev_self y p]
    by_cases h : ev y p = 0
    · rw [h,zero_mul]
    rw [hf y ⟨hy,h⟩,mul_zero])
  rw [map_mul] at he
  exact hu.mul_right_eq_zero.mp he

theorem dense_full [PerfectField k] (hi : irred G) (hne : S.Nonempty) (hs : S ⊆ G)
    (hall : ∀ x ∈ S, fullPath G S x) : ∀ f, zero S f → zero G f := by
  obtain ⟨p,hp,hir⟩ := cut_irred hne
  have hc : cut S p ⊆ G := fun _ hx => hs hx.1
  have hfull : ∀ f : P k n, ¬zero (cut S p) f →
      ∃ x ∈ cut S p, ev x f ≠ 0 ∧ fullPath G (cut S p) x := by
    intro f hf
    unfold zero at hf
    push Not at hf
    obtain ⟨x,hx,he⟩ := hf
    exact ⟨x,hx,by rw [ev_self]; exact he,fun v hv => point_cut hx.2 (hall _ hx.1 v hv)⟩
  exact fun f hf => path_dense hp hc hi hir hfull f (fun _ hx => hf _ hx.1)

/-- A matrix whose power separates the prescribed blocks.
The exponent may depend on the matrix. -/
def splitPow (G : Set (M k n)) (w : Fin n → ℤ) : Set (M k n) :=
  {a | a ∈ levi G w ∧ ∃ m : ℕ, WY.diag (a^m) ∧
      ∀ i j, w i ≠ w j → (a^m) i i ≠ (a^m) j j}

def periodic (G : Set (M k n)) : Prop := ∀ a ∈ G, ∃ m : ℕ, 0 < m ∧ a^m = 1

abbrev off (w : Fin n → ℤ) := {b : IX n // w b.1 ≠ w b.2}

def sepFactor (m : ℕ) (b : off w) : P k n :=
  MvPolynomial.X (b.val.1,b.val.1)^m - MvPolynomial.X (b.val.2,b.val.2)^m

theorem sep_nonzero [Infinite k] {m : ℕ} (hm : 0 < m) (b : off w) :
    ¬zero (Set.range (pt (k:=k) w)) (sepFactor m b) := by
  intro hz
  have e : w b.val.1 * (m:ℤ) = w b.val.2 * (m:ℤ) := by
    apply zpow_eq_ext (k:=k)
    intro c
    have h := hz _ ⟨c,rfl⟩
    rw [zpow_mul,zpow_mul,zpow_natCast,zpow_natCast]
    simpa only [sepFactor,map_sub,map_pow,MvPolynomial.eval_X,coords,pt,
      Matrix.diagonal_apply_eq,sub_eq_zero,Units.val_pow_eq_pow_val] using h
  exact b.property (mul_right_cancel₀ (by exact_mod_cast hm.ne' : (m:ℤ) ≠ 0) e)

theorem splitPow_dense [Infinite k] (h : GroupData G) (hp : periodic G) (hw : co G w)
    {f : P k n} (hf : zero (splitPow G w) f) : zero (levi G w) f := by
  classical
  intro c hc
  obtain ⟨m,hm,hm'⟩ := hp c hc.1
  let T' := Set.range (pt (k:=k) w)
  let d : P k n := ∏ b : off w, sepFactor m b
  have hd : ¬zero T' d :=
    irr_prod (irr_pt w) _ _ (Set.range_nonempty _) (fun b _ => sep_nonzero hm b)
  have hz : zero T' (MvPolynomial.bind₁ (left c) f) := by
    apply irr_cut (irr_pt w) hd
    rintro _ ⟨⟨r,rfl⟩,hr⟩
    rw [← ev_self,left_eval,show c.map (algebraMap k k) = c from rfl,ev_self]
    apply hf
    refine ⟨((levi_group h w).group _ hc).2.2 _ (levi_co hw w r),m,?_⟩
    rw [(block_commute.mp hc.2 r).mul_pow,hm',one_mul]
    have e : (pt w r)^m = Matrix.diagonal (fun i => ((r ^ w i : kˣ) : k)^m) := by
      rw [pt,Matrix.diagonal_pow]
      rfl
    rw [e]
    refine ⟨fun i j hij => by simp [hij],?_⟩
    intro i j hij
    rw [Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq]
    have hprod : (∏ b : off w, ev (k:=k) (pt w r) (sepFactor (k:=k) m b)) ≠ 0 := by
      rw [← map_prod]
      exact hr
    have hb := (Finset.prod_ne_zero_iff.mp hprod) ⟨(i,j),hij⟩ (Finset.mem_univ _)
    simpa only [sepFactor,map_sub,map_pow,ev,MvPolynomial.aeval_X,coords,pt,
      Matrix.diagonal_apply_eq,ne_eq,sub_eq_zero] using hb
  have e := hz (pt w 1) ⟨1,rfl⟩
  rw [← ev_self,left_eval,show c.map (algebraMap k k) = c from rfl,
    show pt w (1:kˣ) = 1 by simp [pt],mul_one,ev_self] at e
  exact e

theorem pow_mem (h : GroupData G) {a : M k n} (ha : a ∈ G) (m : ℕ) : a^m ∈ G := by
  induction m with
  | zero => simpa using h.one
  | succ m ih => rw [pow_succ]; exact (h.group _ ih).2.2 _ ha

theorem diff_pow (h : GroupData G) {a y : M k n} (ha : a ∈ G) (hy : lie G y)
    (m : ℕ) : ∃ z, lie G z ∧ adjDiff a z = adjDiff (a^m) y := by
  induction m with
  | zero => exact ⟨0,lie_0 h,by simp [adjDiff]⟩
  | succ m ih =>
    obtain ⟨z,hz,he⟩ := ih
    let u := (a^m)⁻¹*y*a^m
    have hm := pow_mem h ha m
    have hu : lie G u := by
      have hu' := lie_conj h hy (h.group _ hm).2.1
      rw [Matrix.nonsing_inv_nonsing_inv _ (h.det hm)] at hu'
      exact hu'
    refine ⟨z+u,lie_plus hz hu,?_⟩
    have e : adjDiff a (z+u) = adjDiff a z + adjDiff a u := by
      simp only [adjDiff,Matrix.mul_add,Matrix.add_mul]
      abel
    rw [e,he,pow_succ]
    simp only [adjDiff,u,Matrix.mul_inv_rev,Matrix.mul_assoc]
    abel

/- Eliminate only the off-block entries. This is the block version of the
   coordinate elimination in LiuWeyl.WG.adj_decomp. -/
theorem block_diff (h : GroupData G) {t v : M k n} (ht : T G t)
    (hr : ∀ i j, w i ≠ w j → t i i ≠ t j j) (hv : lie G v) :
    ∃ y, lie G y ∧ ∃ u, lie G u ∧ block w u ∧ v = adjDiff t y + u := by
  classical
  have step (F : Finset (off w)) : ∃ y, lie G y ∧ ∃ u, lie G u ∧
      v = adjDiff t y + u ∧ ∀ b ∈ F, u b.val.1 b.val.2 = 0 := by
    induction F using Finset.induction_on with
    | empty => exact ⟨0,lie_0 h,v,hv,by simp [adjDiff],by simp⟩
    | @insert b F _ ih =>
      obtain ⟨y,hy,u,hu,he,hu0⟩ := ih
      have hn := adjDiff_nz h ht (hr _ _ b.property)
      let c := (t⁻¹ b.val.1 b.val.1 * t b.val.2 b.val.2 - 1)⁻¹
      refine ⟨y+c • u,lie_linear _ _ hy hu c,u+(-c) • adjDiff t u,
        lie_linear _ _ hu (adjDiff_lie h ht.1 hu) (-c),?_,?_⟩
      · rw [he]
        simp only [adjDiff,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
          neg_smul,smul_sub]
        abel
      · intro j hj
        rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,adjDiff_entry h ht]
        rcases Finset.mem_insert.mp hj with rfl|hj
        · dsimp only [c]
          rw [neg_mul,← mul_assoc,inv_mul_cancel₀ hn,one_mul,add_neg_cancel]
        · rw [hu0 _ hj,mul_zero,mul_zero,add_zero]
  obtain ⟨y,hy,u,hu,he,hu0⟩ := step Finset.univ
  exact ⟨y,hy,u,hu,fun i j hij => hu0 ⟨(i,j),hij⟩ (Finset.mem_univ _),he⟩

theorem split_diff (h : GroupData G) {a v : M k n} (ha : a ∈ splitPow G w)
    (hv : lie G v) : ∃ y, lie G y ∧ ∃ u, lie G u ∧ block w u ∧
      a*v = y*a - a*y + a*u := by
  obtain ⟨ha,m,hd,hs⟩ := ha
  obtain ⟨y,hy,u,hu,hb,he⟩ := block_diff h ⟨pow_mem h ha.1 m,hd⟩ hs hv
  obtain ⟨z,hz,he'⟩ := diff_pow h ha.1 hy m
  refine ⟨z,hz,u,hu,hb,?_⟩
  rw [he,← he',Matrix.mul_add,adjDiff_mul (h.det ha.1)]

theorem sweep_full [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : WG.closed G)
    (hp : periodic G) (hw : co G w) {q : P k n} {x : M k n}
    (hx : x ∈ sweep G (cut (splitPow G w) q) ad) :
    fullPath G (sweep G (cut (splitPow G w) q) ad) x := by
  obtain ⟨g,hg,a,⟨ha,hq⟩,rfl⟩ := hx
  intro v hv
  obtain ⟨y,hy,u,hu,hb,he⟩ := split_diff h ha (path_back h hg ha.1.1 hv)
  rw [Matrix.mul_nonsing_inv_cancel_left _ _ (h.det ha.1.1)] at he
  have hj := path_point (levi_group h w) ha.1 (lie_levi h hi hc hw hu hb)
  have hj' : point (splitPow G w) (path a (a*u)) :=
    fun _ hf => hj _ (splitPow_dense h hp hw hf)
  have hz := point_ad h (path_point h hg hy) (path_unit (h.det hg) _) (point_cut hq hj')
  unfold ad at hz
  rw [path_conj (h.det hg),← he] at hz
  have hg' : g*ad g⁻¹ v*g⁻¹ = v := ad_right (h.det hg) v
  rw [hg'] at hz
  exact hz

theorem sweep_data [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : WG.closed G)
    (hp : periodic G) (hw : co G w) {q : P k n} (hq : ¬zero (levi G w) q) :
    let R := cut (splitPow G w) q
    R.Nonempty ∧ sweep G R ad ⊆ G ∧ irred (sweep G R ad) ∧
      ∀ f, zero (sweep G R ad) f → zero G f := by
  let R := cut (splitPow G w) q
  have hn : R.Nonempty := by
    have hz : ¬zero (splitPow G w) q := fun he => hq (splitPow_dense h hp hw he)
    unfold zero at hz
    push Not at hz
    obtain ⟨a,ha,he⟩ := hz
    exact ⟨a,ha,by rw [ev_self]; exact he⟩
  have hs : sweep G R ad ⊆ G := by
    rintro _ ⟨g,hg,a,ha,rfl⟩
    exact (h.group _ ((h.group _ hg).2.2 _ ha.1.1.1)).2.2 _ (h.group _ hg).2.1
  have he : (sweep G R ad).Nonempty := ⟨_,1,h.one,_,hn.choose_spec,rfl⟩
  have hd := dense_full hi he hs (fun _ hx => sweep_full h hi hc hp hw hx)
  refine ⟨hn,hs,?_,hd⟩
  intro f g hz
  exact (hi f g (hd _ hz)).imp (fun hf x hx => hf _ (hs hx)) (fun hg x hx => hg _ (hs hx))

end GroupRoute
end
end

section
namespace HypFib
open LiuWeyl LiuWeyl.WY LiuWeyl.WG

theorem finite_field_periodic (K : Type) [Field K] [Finite K] {n : ℕ}
    {S : Set (M (AlgebraicClosure K) n)} (h : GroupData S) :
    GroupRoute.periodic S := by
  classical
  intro a ha
  let k := AlgebraicClosure K
  let s := Set.range (coords a)
  let B := Algebra.adjoin K s
  have : Module.Finite K B := Algebra.finite_adjoin_of_finite_of_isIntegral
    (Set.finite_range (coords a)) (fun x _ => Algebra.IsIntegral.isIntegral x)
  have : Finite B := Module.finite_of_finite K
  let b : M B n := Matrix.of fun i j => ⟨a i j, Algebra.subset_adjoin
    (show a i j ∈ s from ⟨(i,j), rfl⟩)⟩
  let x := ((h.group a ha).1).unit
  have ho : IsOfFinOrder x := by
    by_contra h'
    have hin : Function.Injective (fun m : ℕ => x ^ m) := injective_pow_iff_not_isOfFinOrder.mpr h'
    have hi : Function.Injective (fun m : ℕ => b ^ m) := by
      intro i j he
      apply hin
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val]
      have eq := congrArg (fun z : M B n => z.map B.val.toRingHom) he
      simp only [Matrix.map_pow] at eq
      exact eq
    have : Finite ℕ := Finite.of_injective _ hi
    exact not_finite ℕ
  obtain ⟨m, hm, he⟩ := ho.exists_pow_eq_one
  exact ⟨m, hm, (Units.val_pow_eq_pow_val x m).symm.trans (congrArg Units.val he)⟩

end HypFib
end

section
namespace HypFib
open LiuWeyl LiuWeyl.WY LiuWeyl.WG

def MatrixClaim (k : Type) [Field k] : Prop :=
  ∀ (G : Type) [Group G] (n : ℕ) (_ : 0 < n) (f : G →* (M k n)ˣ),
    Function.Injective f → Nat.Prime (ringChar k) → irred (locus f ⊤) →
    WG.closed (locus f ⊤) → GroupRoute.periodic (locus f ⊤) →
    (∀ N : Subgroup G, N.Normal → irred (locus f N) → pGroup (ringChar k) N → N = ⊥) →
    ∀ z : G, (∀ x : G, Commute x z) → (∃ r : ℕ, z ^ (ringChar k ^ r) = 1) → z = 1

end HypFib
end

section
namespace HypFib
open LiuWeyl LiuWeyl.WY LiuWeyl.WG
open scoped TensorProduct

lemma both_unit {k : Type} [Field k] {m : ℕ} (x : (M k m)ˣ) :
    both x.val = HopfD.pt x := by
  funext i
  unfold both HopfD.pt
  rw [← Matrix.coe_units_inv]
  rfl

theorem noNormalHopf {R A : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [CommRing A] [HopfAlgebra R A] [IsDomain A] [Algebra.Smooth R A]
    (K : Type) [Field K] [Finite K] [Algebra R (AlgebraicClosure K)]
    [IsDomain ((AlgebraicClosure K) ⊗[R] A)] (hmat : MatrixClaim (AlgebraicClosure K)) :
    let k := AlgebraicClosure K
    let P := HopfD.Points R A k
    let u := fun x : Pˣ => x.val.ofConv
    (∀ N : Subgroup Pˣ, N.Normal → cellClosed u N → cellConnected u N →
      pGroup (ringChar k) N → N = ⊥) →
    ∀ N : Subgroup Pˣ, N.Normal → pGroup (ringChar k) N → N = ⊥ := by
  classical
  intro k P u hred
  have : Module.Free R A := HopfD.freeHopf (Bialgebra.counitAlgHom R A)
  obtain ⟨m,U,pos,hg,law⟩ := HopfD.findU (R := R) (A := A)
  obtain ⟨S,e,he,hS⟩ := HopfD.imageU (k := k) U law hg
  let f : Pˣ →* (M k m)ˣ := S.subtype.comp e.toMonoidHom
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hu : Function.Surjective u := by
    intro a
    obtain ⟨x,hx⟩ := HopfD.unitP k (WithConv.toConv a)
    exact ⟨x, congrArg WithConv.ofConv hx⟩
  have hw (x : Pˣ) (i : IX m) : u x (HopfD.pt U (true,i)) = coords (f x).val i :=
    (he x (true,i)).symm
  have reg : regTest f u := reg_generators f u (HopfD.pt U) hg
    (fun x i => by rw [both_unit]; exact he x i)
  have hi := irred_all f u _ hu hw
  have hc : WG.closed (locus f ⊤) := by
    apply closed_generators f ((HopfD.rel R (HopfD.pt U)).map (MvPolynomial.map (algebraMap R k)))
    intro z
    rw [both_unit, ← hS]
    constructor
    · rintro ⟨x, rfl⟩
      exact (e x).property
    · intro hz
      obtain ⟨x, hx⟩ := e.surjective ⟨z,hz⟩
      exact ⟨x, congrArg Subtype.val hx⟩
  have hp := HopfD.charp K
  have ht := irredTrivial f u pos hf hp reg _ hw hred
  intro N hn hU
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro z hz
  exact hmat Pˣ m pos f hf hp hi hc (finite_field_periodic K (locus_group f ⊤)) ht z
    (normal_central f hf hi ht N hn hU z hz) (hU z hz)

end HypFib
end

section
/-! Specialize a family of commutator equations along the open image.
The auxiliary entries are needed because the separating power of a
representative need not be bounded over all field-valued points. -/
noncomputable section
namespace GroupRoute
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {w : Fin n → ℤ}

theorem comm_pow (a y : M k n) (m : ℕ) :
    ∃ z : M k n, z*a-a*z = y*a^m-a^m*y := by
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ m ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z*a+a^m*y,?_⟩
    calc
      _ = (z*a-a*z)*a + a^m*(y*a-a*y) := by
        simp only [Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
        rw [← Matrix.mul_assoc a (a^m) y,← pow_succ' a m,pow_succ,Matrix.mul_assoc (a^m) a y]
        abel
      _ = _ := by
        rw [hz,pow_succ]
        simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
        abel

theorem comm_diag {t : M k n} (hd : WY.diag t) (i j : Fin n) (hne : t i i ≠ t j j) :
    ∃ y : M k n, y*t-t*y = Matrix.single i j 1 := by
  let y : M k n := Matrix.single i j (t j j - t i i)⁻¹
  have hr (p q : Fin n) : (y*t) p q = y p q * t q q := by
    conv_lhs => rw [diag_eq hd, Matrix.mul_diagonal]
  have hl (p q : Fin n) : (t*y) p q = t p p * y p q := by
    conv_lhs => rw [diag_eq hd, Matrix.diagonal_mul]
  refine ⟨y,?_⟩
  ext p q
  rw [Matrix.sub_apply,hr,hl]
  by_cases e : i = p ∧ j = q
  · obtain ⟨rfl,rfl⟩ := e
    dsimp only [y]
    rw [Matrix.single_apply_same,Matrix.single_apply_same,mul_comm (t i i),
      ← mul_sub,inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm)]
  · simp only [y,Matrix.single_apply_of_ne _ _ _ _ _ e,zero_mul,mul_zero,sub_zero]

theorem comm_off {a : M k n} (ha : a ∈ splitPow G w) (b : off w) :
    ∃ z : M k n, z*a-a*z = Matrix.single b.val.1 b.val.2 1 := by
  obtain ⟨_,m,hd,hs⟩ := ha
  obtain ⟨y,hy⟩ := comm_diag hd _ _ (hs _ _ b.property)
  obtain ⟨z,hz⟩ := comm_pow a y m
  exact ⟨z,hz.trans hy⟩

theorem comm_block {a : M k n} (h : ∀ b : off w,
    ∃ z : M k n, z*a-a*z = Matrix.single b.val.1 b.val.2 1)
    (x : M k n) (hx : Commute x a) : block w x := by
  intro i j hij
  obtain ⟨z,hz⟩ := h ⟨(j,i),Ne.symm hij⟩
  change z*a-a*z = Matrix.single j i (1:k) at hz
  have he := congrArg (fun y : M k n => (y*x).trace) hz
  change ((z*a-a*z)*x).trace = (Matrix.single j i (1:k)*x).trace at he
  rw [Matrix.sub_mul,Matrix.trace_sub,Matrix.mul_assoc z a x,← hx.eq,
    ← Matrix.mul_assoc z x a,Matrix.trace_mul_cycle z x a,sub_self,Matrix.trace_single_mul,
    one_smul] at he
  exact he.symm

def regular (G : Set (M k n)) (w : Fin n → ℤ) (q : P k n) :=
  {a | a ∈ levi G w ∧ ev a q ≠ 0 ∧ ∀ x, Commute x a → block w x}

/-- Conjugates of an arbitrary nonempty principal open of the block
centralizer contain a principal open of the ambient group. On this open
we can additionally require that every commuting matrix respects the blocks. -/
theorem open_blocks [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : WG.closed G)
    (hp : periodic G) (hw : co G w) {q : P k n} (hq : ¬zero (levi G w) q) :
    ∃ f : P k n, ¬zero G f ∧ ∀ x ∈ G, ev x f ≠ 0 → x ∈ sweep G (regular G w q) ad := by
  classical
  let R := cut (splitPow G w) q
  obtain ⟨hn,hs,hir,hd⟩ := sweep_data h hi hc hp hw hq
  let D := ↥G × ↥R
  have : Nonempty D := ⟨(⟨1,h.one⟩,⟨hn.choose,hn.choose_spec⟩)⟩
  let Y (b : off w) (d : D) : M k n := (comm_off d.2.property.1 b).choose
  let Z : (Bool × Bool) ⊕ off w → D → M k n
    | .inl i,d => if i.1 then (if i.2 then d.1.val else d.1.val⁻¹)
                    else (if i.2 then d.2.val else d.2.val⁻¹)
    | .inr b,d => Y b d
  obtain ⟨B,_,_,_,u,X,b,hu,hX,hb⟩ := mat_coords Z (fun d => (ev d.2.val q)⁻¹)
  let g := X (.inl (true,true))
  let a := X (.inl (false,true))
  have hg (d : D) : g.map (u d) = d.1.val := hX d (.inl (true,true))
  have ha (d : D) : a.map (u d) = d.2.val := hX d (.inl (false,true))
  have hY (i : off w) (d : D) : (X (.inr i)).map (u d) = Y i d := hX d (.inr i)
  have hgu : IsUnit g.det := hu.unit (y := X (.inl (true,false))) (by
    intro d
    rw [hg,hX]
    exact Matrix.mul_nonsing_inv _ (h.det d.1.property))
  have hau : IsUnit a.det := hu.unit (y := X (.inl (false,false))) (by
    intro d
    rw [ha,hX]
    exact Matrix.mul_nonsing_inv _ (h.det d.2.property.1.1.1))
  have hg' : point G g := hu.pt fun d => by rw [hg]; exact d.1.property
  have ha' : point (levi G w) a := hu.pt fun d => by rw [ha]; exact d.2.property.1.1
  have hq' : ev a q * b = 1 := hu.eq fun d => by
    rw [map_mul,hb,ev_map,ha,map_one,mul_inv_cancel₀ d.2.property.2]
  have hy (i : off w) :
      X (.inr i)*a-a*X (.inr i) = Matrix.single i.val.1 i.val.2 (1:B) := by
    apply hu.mat
    intro d
    rw [Matrix.map_sub _ (map_sub _),Matrix.map_mul,Matrix.map_mul,ha,hY,
      Matrix.map_single,map_one]
    exact (comm_off d.2.property.1 i).choose_spec
  have heq : Set.range (fun d => (ad g a).map (u d)) = sweep G R ad := by
    ext y
    simp only [ad_map hgu,hg,ha,Set.mem_range]
    constructor
    · rintro ⟨d,rfl⟩
      exact ⟨_,d.1.property,_,d.2.property,rfl⟩
    · rintro ⟨x,hx,t,ht,rfl⟩
      exact ⟨(⟨x,hx⟩,⟨t,ht⟩),rfl⟩
  obtain ⟨f,hf,hopen⟩ := hu.open_sweep (ad g a) heq hir
  refine ⟨f,fun hz => hf (fun _ hx => hz _ (hs hx)),?_⟩
  intro x hx he'
  have hpt : point (sweep G R ad) x :=
    fun p hz => rational_point hx p (hd p hz)
  obtain ⟨e,he⟩ := hopen x hpt he'
  have hne : ev (a.map e) q ≠ 0 := by
    intro hz
    have hh := congrArg e hq'
    rw [map_mul,ev_map,hz,zero_mul,map_one] at hh
    exact zero_ne_one hh
  refine ⟨g.map e,hc _ (map_unit hgu e) (point_map hg' e),a.map e,
    ⟨levi_closed hc w _ (map_unit hau e) (point_map ha' e),hne,comm_block ?_⟩,
    (ad_map hgu _ _).symm.trans he⟩
  intro i
  refine ⟨(X (.inr i)).map e,?_⟩
  have hh := congrArg (fun m : M B n => m.map e) (hy i)
  simpa only [Matrix.map_sub _ (map_sub _),Matrix.map_mul,Matrix.map_single,map_one] using hh

end GroupRoute
end
end

section
/-! A finite covering of the block centralizer by translates of diagonal
matrices is enough for triviality of all central p-elements. -/
noncomputable section
namespace GroupRoute
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {w : Fin n → ℤ}

theorem meet_open (hi : irred G) {f g : P k n} (hf : ¬zero G f) (hg : ¬zero G g) :
    ∃ x ∈ G, ev x f ≠ 0 ∧ ev x g ≠ 0 := by
  have hn : ¬zero G (f*g) := fun hz => (hi _ _ hz).elim hf hg
  unfold zero at hn
  push Not at hn
  obtain ⟨x,hx,he⟩ := hn
  rw [← ev_self,map_mul] at he
  exact ⟨x,hx,left_ne_zero_of_mul he,right_ne_zero_of_mul he⟩

theorem translated_meet (h : GroupData G) (hi : irred G) {f : P k n} (hf : ¬zero G f)
    {z : M k n} (hz : z ∈ G) :
    ∃ x ∈ G, ev x f ≠ 0 ∧ ev (z*x) f ≠ 0 := by
  have hn : ¬zero G (MvPolynomial.bind₁ (left z) f) := by
    intro he
    apply hf
    intro x hx
    have hzx := he _ ((h.group _ (h.group _ hz).2.1).2.2 _ hx)
    rw [← ev_self,left_eval,show z.map (algebraMap k k) = z from rfl,
      Matrix.mul_nonsing_inv_cancel_left _ _ (h.det hz),ev_self] at hzx
    exact hzx
  obtain ⟨x,hx,he,he'⟩ := meet_open hi hf hn
  rw [left_eval,show z.map (algebraMap k k) = z from rfl] at he'
  exact ⟨x,hx,he,he'⟩

theorem exclude_coset (h : GroupData G) {u : M k n} (hu : u ∈ G) :
    ∃ q : P k n, ev (1 : M k n) q ≠ 0 ∧
      ∀ a ∈ G, ev a q ≠ 0 → WY.diag (u*a) → WY.diag a := by
  by_cases hd : WY.diag u
  · refine ⟨1,by rw [map_one]; exact one_ne_zero,?_⟩
    intro a ha _ hua
    have ht : T G u := ⟨hu,hd⟩
    have ht' : T G (u*a) := ⟨(h.group _ hu).2.2 _ ha,hua⟩
    have he := ((tor_group h).group _ ((tor_group h).group _ ht).2.1).2.2 _ ht'
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ (h.det hu)] at he
    exact he.2
  unfold WY.diag at hd
  push Not at hd
  obtain ⟨i,j,hij,huij⟩ := hd
  refine ⟨MvPolynomial.bind₁ (left u) (MvPolynomial.X (i,j)),?_,?_⟩
  · rw [left_eval,show u.map (algebraMap k k) = u from rfl,mul_one,ev_self,MvPolynomial.eval_X]
    exact huij
  intro a _ he hdiag
  rw [left_eval,show u.map (algebraMap k k) = u from rfl,ev_self,MvPolynomial.eval_X] at he
  exact (he (hdiag i j hij)).elim

theorem avoid_finite (h : GroupData G) (B : Finset (M k n)) (hb : ∀ u ∈ B, u ∈ G) :
    ∃ q : P k n, ev (1 : M k n) q ≠ 0 ∧
      ∀ a ∈ G, ev a q ≠ 0 → (∃ u ∈ B, WY.diag (u*a)) → WY.diag a := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    refine ⟨1,by rw [map_one]; exact one_ne_zero,?_⟩
    rintro a _ _ ⟨u,hu,_⟩
    exact (Finset.notMem_empty _ hu).elim
  | @insert u B _ ih =>
    obtain ⟨f,hf,hf'⟩ := exclude_coset h (hb u (Finset.mem_insert_self _ _))
    obtain ⟨g,hg,hg'⟩ := ih (fun v hv => hb v (Finset.mem_insert_of_mem hv))
    refine ⟨f*g,by rw [map_mul]; exact mul_ne_zero hf hg,?_⟩
    rintro a ha he ⟨v,hv,hd⟩
    rw [map_mul] at he
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact hf' a ha (left_ne_zero_of_mul he) hd
    · exact hg' a ha (right_ne_zero_of_mul he) ⟨v,hv,hd⟩

theorem ad_nat_pow {g : M k n} (hg : IsUnit g.det) (a : M k n) (m : ℕ) :
    (ad g a)^m = ad g (a^m) := by
  induction m with
  | zero => rw [pow_zero,pow_zero,ad,mul_one,Matrix.mul_nonsing_inv _ hg]
  | succ m ih => rw [pow_succ,pow_succ,ih,ad_product hg]

variable (p : ℕ) [Fact p.Prime] [CharP k p]

theorem diag_p_root {a : M k n} (hd : WY.diag a) (ha : a^p = 1) : a = 1 := by
  apply diag_ext hd (fun i j hij => Matrix.one_apply_ne hij)
  intro i
  apply frobenius_inj k p
  change (a i i)^p = ((1 : M k n) i i)^p
  rw [Matrix.one_apply_eq,one_pow]
  rw [diag_eq hd,Matrix.diagonal_pow] at ha
  have he := congrArg (fun y : M k n => y i i) ha
  simpa only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,Pi.pow_apply] using he

theorem diag_coprime (hp : periodic G) {a : M k n} (ha : a ∈ G) (hd : WY.diag a) :
    Nat.Coprime p (orderOf a) := by
  have hprime : p.Prime := Fact.out
  apply hprime.coprime_iff_not_dvd.mpr
  rintro ⟨d,he⟩
  obtain ⟨m,hm,hm'⟩ := hp a ha
  have ho : 0 < orderOf a := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one hm') hm
  have hd' : 0 < d := by
    by_contra! hz
    have hz' : d = 0 := Nat.eq_zero_of_le_zero hz
    rw [he,hz',mul_zero] at ho
    exact (lt_irrefl _ ho)
  have hlt : d < orderOf a := by
    rw [he]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hprime.one_lt hd'
  apply pow_ne_one_of_lt_orderOf hd'.ne' hlt
  apply diag_p_root p
  · rw [diag_eq hd,Matrix.diagonal_pow]
    exact fun i j hij => Matrix.diagonal_apply_ne _ hij
  rw [← pow_mul,Nat.mul_comm,← he,pow_orderOf_eq_one]

theorem central_trivial [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : WG.closed G)
    (hp : periodic G) (hw : co G w) (U : Set (M k n)) (hu : U.Finite) (hus : U ⊆ G)
    (hcover : ∀ a ∈ levi G w, ∃ u ∈ U, WY.diag (u*a))
    {z : M k n} (hz : z ∈ G) (hcomm : ∀ x ∈ G, Commute z x)
    {r : ℕ} (hzp : z^(p^r) = 1) : z = 1 := by
  classical
  obtain ⟨q,hq,hq'⟩ := avoid_finite h hu.toFinset
    (fun u hmem => hus (hu.mem_toFinset.mp hmem))
  have hq0 : ¬zero (levi G w) q :=
    fun he => hq ((ev_self _ _).trans (he _ (levi_group h w).one))
  obtain ⟨f,hf,ho⟩ := open_blocks h hi hc hp hw hq0
  have hperiod (x : M k n) (hx : x ∈ G) (he : ev x f ≠ 0) :
      ∃ m : ℕ, Nat.Coprime p m ∧ x^m = 1 := by
    obtain ⟨g,hg,a,⟨ha,hne,_⟩,rfl⟩ := ho x hx he
    obtain ⟨u,hu',hdiag⟩ := hcover a ha
    have hd := hq' a ha.1 hne ⟨u,hu.mem_toFinset.mpr hu',hdiag⟩
    refine ⟨_,diag_coprime p hp ha.1 hd,?_⟩
    rw [ad_nat_pow (h.det hg),pow_orderOf_eq_one,ad,mul_one,Matrix.mul_nonsing_inv _ (h.det hg)]
  obtain ⟨x,hx,he,he'⟩ := translated_meet h hi hf hz
  obtain ⟨m,hm,hxm⟩ := hperiod x hx he
  obtain ⟨l,hl,hzl⟩ := hperiod _ ((h.group _ hz).2.2 _ hx) he'
  have hzm : z^(m*l) = 1 := by
    have heq : (z*x)^(m*l) = 1 := by rw [Nat.mul_comm,pow_mul,hzl,one_pow]
    rw [(hcomm x hx).mul_pow,pow_mul x,hxm,one_pow,mul_one] at heq
    exact heq
  have hcp : Nat.Coprime (m*l) p := Nat.coprime_mul_iff_left.mpr ⟨hm.symm,hl.symm⟩
  have hdvd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hzm) (orderOf_dvd_of_pow_eq_one hzp)
  rw [(hcp.pow_right r).gcd_eq_one] at hdvd
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hdvd)

end GroupRoute
end
end

section
/-! Two cocharacters with a common scalar exponent can be aligned inside
a closed subgroup containing their images, even if that subgroup is disconnected. -/
noncomputable section
namespace GroupRoute
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC
variable {k : Type} [Field k] {n : ℕ} {G H : Set (M k n)} {w : Fin n → ℤ}

theorem component_closed (s : GroupData H) (hc : WG.closed H) : WG.closed (component H) := by
  intro x hx hp
  have hs : x ∈ H := hc x hx (fun f hf => hp f (fun _ hy => hf _ (comp_sub hy)))
  let R := insert x (component H)
  have hl : R ⊆ H := Set.insert_subset hs comp_sub
  have hz {f : P k n} (hf : zero (component H) f) : zero R f := by
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl|hy
    · rw [← ev_self]; exact hp _ hf
    exact hf y hy
  have hi : irred R := by
    intro f g hfg
    exact (comp_irred s f g (fun _ hy => hfg _ (Set.mem_insert_of_mem _ hy))).imp hz hz
  exact ⟨R,hl,hi,Set.mem_insert_of_mem _ (comp_group s).one,Set.mem_insert _ _⟩

theorem ad_closed (hc : WG.closed H) {g : M k n} (hg : IsUnit g.det) :
    WG.closed (ad g '' H) := by
  intro x hx hp
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr hg
  have hi : IsUnit (ad g⁻¹ x) := by
    rw [ad,Matrix.nonsing_inv_nonsing_inv _ hg]
    exact ((Matrix.isUnit_nonsing_inv_iff.mpr hu).mul hx).mul hu
  refine ⟨ad g⁻¹ x,hc _ hi ?_,ad_right hg x⟩
  intro f hf
  rw [← conj_eval]
  apply hp
  rintro _ ⟨a,ha,rfl⟩
  rw [← ev_self,conj_eval,ad_left hg,ev_self]
  exact hf a ha

theorem co_component [Infinite k] (hw : co H w) : co (component H) w := by
  intro c
  refine ⟨_,?_,irr_pt w,⟨1,?_⟩,Set.mem_range_self _⟩
  · rintro _ ⟨b,rfl⟩
    exact hw b
  simp [pt]

theorem ad_co_component [Infinite k] {g : M k n} (hg : IsUnit g.det)
    (hgT : ∀ c : kˣ, g⁻¹ * pt w c * g ∈ H) : co (ad g '' component H) w := by
  intro c
  refine ⟨ad g⁻¹ (pt w c),?_,ad_right hg _⟩
  have his : units (Set.range (pt (k:=k) w)) := by
    rintro _ ⟨b,rfl⟩
    rw [pt,Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (b ^ w i).ne_zero)
  refine ⟨_,?_,irr_ad (irr_pt w) his g⁻¹,?_,⟨pt w c,Set.mem_range_self _,rfl⟩⟩
  · rintro _ ⟨_,⟨b,rfl⟩,rfl⟩
    rw [ad,Matrix.nonsing_inv_nonsing_inv _ hg]
    exact hgT b
  · exact ⟨pt w 1,Set.mem_range_self _,by
      rw [ad,Matrix.nonsing_inv_nonsing_inv _ hg,show pt w (1:kˣ) = 1 by simp [pt],
        Matrix.mul_one,Matrix.nonsing_inv_mul _ hg]⟩

theorem scalar_diag {a : M k n} (h : ∀ x : M k n, block w x → Commute x a) :
    WY.diag a := by
  intro i j hij
  let d : M k n := Matrix.diagonal (fun l => if l = i then 1 else 0)
  have hd : WY.diag d := fun l m hlm => Matrix.diagonal_apply_ne _ hlm
  have he := congrArg (fun y : M k n => y i j) (h d (block_diag hd w)).eq
  simpa [d,Matrix.diagonal_mul,Matrix.mul_diagonal,hij.symm] using he

theorem scalar_same {a : M k n} (h : ∀ x : M k n, block w x → Commute x a)
    {i j : Fin n} (hij : w i = w j) : a i i = a j j := by
  have hb : block w (Matrix.single i j (1:k)) := by
    intro l m hlm
    apply Matrix.single_apply_of_ne
    rintro ⟨rfl,rfl⟩
    exact hlm hij
  exact (diag_comm (scalar_diag h)).mp (h _ hb) i j (by rw [Matrix.single_apply_same]; exact one_ne_zero)

theorem comm_ad {g a b : M k n} (hg : IsUnit g.det) (hc : Commute a b) :
    Commute (ad g a) (ad g b) := by
  change ad g a * ad g b = ad g b * ad g a
  rw [← ad_product hg,← ad_product hg,hc.eq]

theorem eval_pow (x : M k n) (m : ℕ) :
    ((genericMatrix k n)^m).map (ev (k:=k) x) = x^m := by
  induction m with
  | zero => rw [pow_zero,pow_zero,Matrix.map_one _ (map_zero _) (map_one _)]
  | succ m ih =>
    have hgen : (genericMatrix k n).map (ev (k:=k) x) = x := generic_eval x
    rw [pow_succ,pow_succ,Matrix.map_mul,ih,hgen]

def gapFactor (m : ℕ) (b : off w) : P k n :=
  ((genericMatrix k n)^m) b.val.1 b.val.1 - ((genericMatrix k n)^m) b.val.2 b.val.2

theorem eval_gap (x : M k n) (m : ℕ) (b : off w) :
    ev x (gapFactor (k:=k) m b) = (x^m) b.val.1 b.val.1 - (x^m) b.val.2 b.val.2 := by
  rw [gapFactor,map_sub,← eval_pow x m]
  rfl

theorem gap_polynomial [Infinite k] {m : ℕ} (hm : 0 < m) (w : Fin n → ℤ) :
    ∃ q : P k n, (∀ H : Set (M k n), co H w → ¬zero (levi H w) q) ∧
      ∀ a : M k n, ev a q ≠ 0 → ∀ i j, w i ≠ w j → (a^m) i i ≠ (a^m) j j := by
  classical
  let q : P k n := ∏ b : off w, gapFactor m b
  refine ⟨q,?_,?_⟩
  · intro H hw hz
    have hn : ¬zero (Set.range (pt (k:=k) w)) q := by
      apply irr_prod (irr_pt w) _ _ (Set.range_nonempty _)
      intro b _ hb
      apply sep_nonzero (k:=k) hm b
      rintro _ ⟨c,rfl⟩
      have e := hb _ ⟨c,rfl⟩
      rw [← ev_self,eval_gap,pt,Matrix.diagonal_pow] at e
      simpa only [sepFactor,map_sub,map_pow,MvPolynomial.eval_X,coords,pt,
        Matrix.diagonal_apply_eq,Pi.pow_apply] using e
    apply hn
    rintro _ ⟨c,rfl⟩
    exact hz _ (levi_co hw w c)
  · intro a ha i j hij
    have he : (∏ b : off w, ev (k:=k) a (gapFactor (k:=k) m b)) ≠ 0 := by
      rw [← map_prod]
      exact ha
    have hne := (Finset.prod_ne_zero_iff.mp he) ⟨(i,j),hij⟩ (Finset.mem_univ _)
    rw [eval_gap] at hne
    exact sub_ne_zero.mp hne

theorem transfer_blocks {d a b : M k n} (hd : IsUnit d.det) {e : ℕ}
    (ha : ∀ x : M k n, block w x → Commute x (a^e))
    (hb : ∀ x : M k n, block w x → Commute x (b^e))
    (hr : ∀ i j, w i ≠ w j → (b^e) i i ≠ (b^e) j j) (he : ad d a = b)
    (x : M k n) (hx : block w x) : block w (ad d x) := by
  have hcomm := comm_ad hd (ha x hx)
  rw [← ad_nat_pow hd,he] at hcomm
  intro i j hij
  by_contra hne
  exact hr i j hij ((diag_comm (scalar_diag hb)).mp hcomm i j hne)

/- As in LiuWeyl.WG.tori_conj, compare an open image with a dense family
in the conjugate subgroup. The common power distinguishes whole blocks. -/
theorem blocks_conj [IsAlgClosed k] (h : GroupData G) (hp : periodic G)
    (hH : GroupData H) (hc : WG.closed H) (hs : H ⊆ G) (hw : co H w)
    {g : M k n} (hg : g ∈ G) (hgT : ∀ c : kˣ, g⁻¹ * pt w c * g ∈ H)
    {e : ℕ} (he : 0 < e)
    (hpow : ∀ a ∈ levi G w, ∀ x : M k n, block w x → Commute x (a^e)) :
    ∃ s ∈ H, ∀ x : M k n, block w x → block w (ad (g*s) x) ∧ block w (ad (g*s)⁻¹ x) := by
  let C := component H
  let J := ad g '' C
  have hu := h.det hg
  have sC : GroupData C := comp_group hH
  have hC : C ⊆ G := comp_sub.trans hs
  have hci : irred C := comp_irred hH
  have hcc : WG.closed C := component_closed hH hc
  have hwC : co C w := co_component hw
  have sJ : GroupData J := ad_group sC hu
  have hJ : J ⊆ G := by
    rintro _ ⟨a,ha,rfl⟩
    exact (h.group _ ((h.group _ hg).2.2 _ (hC ha))).2.2 _ (h.group _ hg).2.1
  have hji : irred J := irr_ad hci (units_sub sC (Set.Subset.refl _)) g
  have hjc : WG.closed J := ad_closed hcc hu
  have hwJ : co J w := ad_co_component hu hgT
  obtain ⟨q,hq,hgap⟩ := gap_polynomial (k:=k) he w
  obtain ⟨f,hf,ho⟩ := open_blocks sC hci hcc (fun a ha => hp a (hC ha)) hwC (hq C hwC)
  obtain ⟨_,_,_,hd⟩ := sweep_data sJ hji hjc (fun a ha => hp a (hJ ha)) hwJ (hq J hwJ)
  have hz : ¬zero (sweep J (cut (splitPow J w) q) ad) (conj g⁻¹ f) := by
    intro hz
    apply hf
    intro a ha
    have hh := hd _ hz _ ⟨a,ha,rfl⟩
    rwa [← ev_self,conj_eval,ad_left hu,ev_self] at hh
  unfold zero at hz
  push Not at hz
  obtain ⟨_,⟨_,⟨a,ha,rfl⟩,r,hr,rfl⟩,hne⟩ := hz
  rw [← ev_self,conj_eval] at hne
  have har : ad (ad g a) r ∈ J :=
    (sJ.group _ ((sJ.group _ ⟨a,ha,rfl⟩).2.2 _ hr.1.1.1)).2.2 _
      (sJ.group _ ⟨a,ha,rfl⟩).2.1
  have hx : ad g⁻¹ (ad (ad g a) r) ∈ C := by
    obtain ⟨y,hy,heq⟩ := har
    rw [← heq,ad_left hu]
    exact hy
  obtain ⟨b,hb,t,ht,heq⟩ := ho _ hx hne
  have htr : ad (g*(a⁻¹*b)) t = r := by
    have he' : g*(a⁻¹*b) = (ad g a)⁻¹*(g*b) := by
      rw [ad,Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.nonsing_inv_nonsing_inv _ hu]
      simp only [Matrix.mul_assoc]
      rw [Matrix.nonsing_inv_mul_cancel_left _ _ hu]
    rw [he',ad_mul,ad_mul g b,heq,ad_right hu,ad_left (sJ.det ⟨a,ha,rfl⟩)]
  have hab : a⁻¹*b ∈ H := comp_sub ((sC.group _ (sC.group _ ha).2.1).2.2 _ hb)
  have hd' := h.det ((h.group _ hg).2.2 _ (hs hab))
  have hrt : ad (g*(a⁻¹*b))⁻¹ r = t := by rw [← htr,ad_left hd']
  have htG : t ∈ levi G w := ⟨hC ht.1.1,ht.1.2⟩
  have hrG : r ∈ levi G w := ⟨hJ hr.1.1.1,hr.1.1.2⟩
  refine ⟨a⁻¹*b,hab,?_⟩
  intro x hx'
  have hui := h.det (h.group _ ((h.group _ hg).2.2 _ (hs hab))).2.1
  exact ⟨transfer_blocks hd' (hpow t htG) (hpow r hrG) (hgap r hr.2) htr x hx',
    transfer_blocks hui (hpow r hrG) (hpow t htG) (hgap t ht.2.1) hrt x hx'⟩

theorem blocks_scalar [IsAlgClosed k] (h : GroupData G) (hp : periodic G)
    (hH : GroupData H) (hc : WG.closed H) (hs : H ⊆ G) (hw : co H w)
    {g : M k n} (hg : g ∈ G) (hgT : ∀ c : kˣ, g⁻¹ * pt w c * g ∈ H)
    {e : ℕ} (he : 0 < e)
    (hpow : ∀ a ∈ levi G w, ∀ x : M k n, block w x → Commute x (a^e)) :
    ∃ s ∈ H, (∀ x : M k n, block w x → block w (ad (g*s) x) ∧ block w (ad (g*s)⁻¹ x)) ∧
      ∀ (t : kˣ) (x : M k n), block w x → Commute x (ad (g*s) (pt w t)) ∧
        Commute x (ad (g*s)⁻¹ (pt w t)) := by
  obtain ⟨s,hs',hb⟩ := blocks_conj h hp hH hc hs hw hg hgT he hpow
  refine ⟨s,hs',hb,?_⟩
  intro t x hx
  have hgs := (h.group _ hg).2.2 _ (hs hs')
  have hf := comm_ad (h.det hgs) (block_commute.mp (hb x hx).2 t)
  have hr := comm_ad (h.det (h.group _ hgs).2.1) (block_commute.mp (hb x hx).1 t)
  rw [ad_right (h.det hgs)] at hf
  rw [ad_left (h.det hgs)] at hr
  exact ⟨hf,hr⟩

end GroupRoute
end
end

section
namespace HypFib
open LiuWeyl LiuWeyl.WY LiuWeyl.WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {ι : Type}

def regularOn (G : Set (M k n)) (φ : M k n → k) : Prop :=
  ∃ F, rational F ∧ ∀ x ∈ G, F x = φ x

lemma regularOn.const (a : k) : regularOn G (fun _ => a) :=
  ⟨_, rat_const a, fun _ _ => rfl⟩

lemma regularOn.add {a b : M k n → k} (ha : regularOn G a) (hb : regularOn G b) :
    regularOn G (fun x => a x + b x) := by
  obtain ⟨f,hf,haf⟩ := ha
  obtain ⟨g,hg,hbg⟩ := hb
  exact ⟨_, hf.add hg, fun x hx => congrArg₂ (· + ·) (haf x hx) (hbg x hx)⟩

lemma regularOn.mul {a b : M k n → k} (ha : regularOn G a) (hb : regularOn G b) :
    regularOn G (fun x => a x * b x) := by
  obtain ⟨f,hf,haf⟩ := ha
  obtain ⟨g,hg,hbg⟩ := hb
  exact ⟨_, hf.mul hg, fun x hx => congrArg₂ (· * ·) (haf x hx) (hbg x hx)⟩

lemma regularOn.zero_prod (h : GroupData G) (hi : irred G)
    {a b : M k n → k} (ha : regularOn G a) (hb : regularOn G b)
    (hz : ∀ x ∈ G, a x * b x = 0) :
    (∀ x ∈ G, a x = 0) ∨ ∀ x ∈ G, b x = 0 := by
  obtain ⟨f,hf,haf⟩ := ha
  obtain ⟨g,hg,hbg⟩ := hb
  rcases irred_rational hi (fun _ hx => h.det hx) hf hg
    (fun x hx => by rw [haf x hx, hbg x hx, hz x hx]) with he|he
  · exact Or.inl fun x hx => (haf x hx).symm.trans (he x hx)
  · exact Or.inr fun x hx => (hbg x hx).symm.trans (he x hx)

open MvPolynomial
noncomputable def rays (G : Set (M k n)) (r : M k n → ι → k) (s : k × ↥G) (i : ι) :=
  s.1 * r s.2 i

lemma scalar_eval (x : ι → k) (p : MvPolynomial ι k) :
    ∃ f : Polynomial k, ∀ a : k, f.eval a = eval (fun i => a * x i) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C c, by simp⟩
  | add p q hp hq =>
    obtain ⟨f,hf⟩ := hp
    obtain ⟨g,hg⟩ := hq
    exact ⟨f+g, fun a => by rw [Polynomial.eval_add, hf, hg, map_add]⟩
  | mul_X p i hp =>
    obtain ⟨f,hf⟩ := hp
    exact ⟨f*(Polynomial.X*Polynomial.C (x i)), fun a => by
      rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
        hf, map_mul, eval_X]⟩

lemma prime_line [Infinite k] (x : ι → k) (p q : MvPolynomial ι k)
    (h : ∀ a, eval (fun i => a * x i) (p*q) = 0) :
    (∀ a, eval (fun i => a * x i) p = 0) ∨ (∀ a, eval (fun i => a * x i) q = 0) := by
  obtain ⟨f,hf⟩ := scalar_eval x p
  obtain ⟨g,hg⟩ := scalar_eval x q
  have hz : f*g = 0 := by
    apply Polynomial.funext
    intro a
    rw [Polynomial.eval_mul, hf, hg, ← map_mul, h, Polynomial.eval_zero]
  rcases mul_eq_zero.mp hz with he|he
  · exact Or.inl (fun a => by rw [← hf, he, Polynomial.eval_zero])
  · exact Or.inr (fun a => by rw [← hg, he, Polynomial.eval_zero])

lemma prime_rays [Infinite k] (h : GroupData G) (hi : irred G) (r : M k n → ι → k)
    (hr : ∀ i, regularOn G (fun x => r x i)) : primeRange (rays G r) := by
  have reg (p : MvPolynomial ι k) (a : k) :
      regularOn G (fun x => eval (fun i => a * r x i) p) := by
    induction p using MvPolynomial.induction_on with
    | C c => simp only [eval_C]; exact regularOn.const _
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p i hp =>
      simp only [map_mul, eval_X]
      exact hp.mul ((regularOn.const _).mul (hr i))
  intro p q hz
  by_cases hp : van (rays G r) p
  · exact Or.inl hp
  unfold van at hp
  push Not at hp
  obtain ⟨⟨a, x, hx⟩, hp⟩ := hp
  right
  rintro ⟨b, y, hy⟩
  have he := regularOn.zero_prod h hi (reg p a) (reg q b) (by
    intro z hZ
    rcases prime_line (r z) p q (fun c => hz (c,⟨z,hZ⟩)) with hh|hh
    · rw [hh, zero_mul]
    · rw [hh, mul_zero])
  exact (he.resolve_left (fun h' => hp (h' x hx))) y hy

end HypFib
end

section
namespace HypFib
open LiuWeyl LiuWeyl.WY LiuWeyl.WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {ι : Type}

variable (G : Set (M k n)) (V : Type) [AddCommGroup V] [Module k V]

structure Rep where
  act : M k n → Module.End k V
  one : act 1 = 1
  mul : ∀ a ∈ G, ∀ b ∈ G, act (a*b) = act a * act b
  reg : ∀ (v : V) (l : V →ₗ[k] k), regularOn G (fun g => l (act g v))

variable {G V}

def Stable (ρ : Rep G V) (E : Submodule k V) : Prop :=
  ∀ g ∈ G, ∀ v ∈ E, ρ.act g v ∈ E

def Simple (ρ : Rep G V) : Prop :=
  ∀ E : Submodule k V, Stable ρ E → E = ⊥ ∨ E = ⊤

def Fixing (ρ : Rep G V) (U : Set (M k n)) : Prop :=
  ∀ a ∈ U, ∀ v : V, ρ.act a v = v

end HypFib
end

section
namespace HypFib
open LiuWeyl LiuWeyl.WY LiuWeyl.WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {ι : Type}
variable {V : Type} [AddCommGroup V] [Module k V]
variable {w : Fin n → ℤ} (ρ : Rep G V) (b : Module.Basis ι k V)

noncomputable def vec (b : Module.Basis ι k V) (v : V) (i : ι) : k := b.repr v i

def Pure (w : Fin n → ℤ) (v : V) : Prop :=
  ∀ t : kˣ, ∃ c : k, ρ.act (pt w t) v = c • v

def Degenerates (w : Fin n → ℤ) (v y : V) : Prop :=
  ∀ p : MvPolynomial ι k,
    (∀ (t : kˣ) (c : k), MvPolynomial.eval (vec b (c • ρ.act (pt w t) v)) p = 0) →
    MvPolynomial.eval (vec b y) p = 0

end HypFib
end

section
namespace HypFib
open LiuWeyl LiuWeyl.WY LiuWeyl.WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {ι : Type}

lemma regularOn.specialize (h : GroupData G) (hc : WG.closed G)
    {S B : Type} [CommRing B] [Algebra k B] {u : S → B →ₐ[k] k}
    (hu : separating u) (x : M B n) (a b : B) (hx : ∀ s, x.map (u s) ∈ G)
    (hd : IsUnit x.det) {r : M k n → k} (hr : regularOn G r)
    (he : ∀ s, u s b = u s a * r (x.map (u s))) (e : B →ₐ[k] k) :
    e b = e a * r (x.map e) := by
  obtain ⟨F, ⟨d,q,hq⟩, hF⟩ := hr
  have hz : ev x (detPoly k n) ^ d * b = a * ev x q := by
    apply hu.eq
    intro s
    rw [map_mul, map_mul, map_pow, ev_map, ev_map, ev_detPoly, hq _ (h.det (hx s)), he s,
      hF _ (hx s), mul_left_comm]
  have hxe := hc _ (map_unit hd e) (point_map (hu.pt hx) e)
  have eq := congrArg e hz
  rw [map_mul, map_mul, map_pow, ev_map, ev_map, ev_detPoly, hq _ (h.det hxe), hF _ hxe,
    mul_left_comm (e a)] at eq
  exact ((h.det hxe).pow d).mul_right_inj.mp eq

open MvPolynomial

lemma open_rays [IsAlgClosed k] [Finite ι] (h : GroupData G) (hi : irred G) (hc : WG.closed G)
    (r : M k n → ι → k) (hr : ∀ i, regularOn G (fun x => r x i)) :
    ∃ p : MvPolynomial ι k, ¬van (rays G r) p ∧
      ∀ y, limitOf (rays G r) y → eval y p ≠ 0 → y ∈ Set.range (rays G r) := by
  classical
  let D := k × ↥G
  have : Nonempty D := ⟨(1,⟨1,h.one⟩)⟩
  let q : Option (ι ⊕ (Bool × IX n)) → D → k
    | none => Prod.fst
    | some (.inl i) => fun s => rays G r s i
    | some (.inr (true,i)) => fun s => coords s.2.val i
    | some (.inr (false,i)) => fun s => coords s.2.val⁻¹ i
  obtain ⟨B, _, _, _, u, v, hu, hv⟩ := finite_coords q
  let X : Bool → M B n := fun b => Matrix.of fun i j => v (some (.inr (b,i,j)))
  let V : ι → B := fun i => v (some (.inl i))
  have hx (s : D) : (X true).map (u s) = s.2.val := Matrix.ext fun i j =>
    hv s (some (.inr (true,i,j)))
  have hy (s : D) : (X false).map (u s) = s.2.val⁻¹ := Matrix.ext fun i j =>
    hv s (some (.inr (false,i,j)))
  have hg (s : D) : (X true).map (u s) ∈ G := (hx s).symm ▸ s.2.property
  have hd : IsUnit (X true).det := hu.unit (y := X false) (fun s => by
    rw [hx, hy, Matrix.mul_nonsing_inv _ (h.det s.2.property)])
  have hray : (fun s i => u s (V i)) = rays G r := funext fun s =>
    funext fun i => hv s (some (.inl i))
  have hp := prime_rays h hi r hr
  rw [← hray] at hp
  obtain ⟨p, hp, ho⟩ := open_image u hu V hp
  rw [hray] at hp ho
  refine ⟨p, hp, ?_⟩
  intro y hl hn
  obtain ⟨e, he⟩ := ho y hl hn
  have hxe := hc _ (map_unit hd e) (point_map (hu.pt hg) e)
  refine ⟨(e (v none), ⟨_,hxe⟩), ?_⟩
  funext i
  have hz (s : D) : u s (V i) = u s (v none) * r ((X true).map (u s)) i := by
    rw [hx, hv s none]
    exact hv s (some (.inl i))
  exact (regularOn.specialize h hc hu _ _ _ hg hd (hr i) hz e).symm.trans (he i)

end HypFib
end

section
namespace HypFib
open LiuWeyl LiuWeyl.WY LiuWeyl.WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {ι : Type}

lemma krull_cut {R : Type} [CommRing R] [IsNoetherianRing R]
    {I J m : Ideal R} (hi : I.IsPrime) (hj : J.IsPrime) (hm : m.IsPrime)
    (hij : I ≤ J) (hjm : J < m) {p : R}
    (hr : (I ⊔ Ideal.span {p}).radical = m) : J = I := by
  have he : Ideal.span (insert p (I : Set R)) = I ⊔ Ideal.span {p} := by
    rw [Ideal.span_insert, Ideal.span_eq, sup_comm]
  have hp : m ∈ (Ideal.span (insert p (I : Set R))).minimalPrimes := by
    rw [he]
    refine ⟨⟨hm, hr ▸ Ideal.le_radical⟩, ?_⟩
    intro Q hQ _
    rw [← hr]
    exact hQ.1.isRadical.radical_le_iff.mpr hQ.2
  have hh := Ideal.mem_minimalPrimes_span_of_mem_minimalPrimes_span_insert hjm p
    (I : Set R) hp (I : Set R) hij
    (by rw [he,hr]; exact hij.trans hjm.le)
  rw [Ideal.span_eq] at hh
  exact le_antisymm (hh.2 ⟨hi,le_rfl⟩ hij) hij

open MvPolynomial

def vanish {S : Type} (r : S → ι → k) : Ideal (MvPolynomial ι k) :=
  vanishingIdeal k (Set.range r)

lemma mem_vanish {S : Type} (r : S → ι → k) (p : MvPolynomial ι k) :
    p ∈ vanish r ↔ van r p := by
  simp only [vanish, mem_vanishingIdeal_iff, Set.forall_mem_range, aeval_eq_eval, van]

lemma prime_vanish {S : Type} [Nonempty S] {r : S → ι → k} (hp : primeRange r) :
    (vanish r).IsPrime := by
  constructor
  · intro ht
    have hz := (mem_vanish r 1).mp ((Ideal.eq_top_iff_one _).mp ht)
    obtain ⟨s⟩ := ‹Nonempty S›
    exact one_ne_zero ((map_one _).symm.trans (hz s))
  · intro a b
    rw [mem_vanish, mem_vanish, mem_vanish]
    exact hp a b

lemma only_origin [IsAlgClosed k] [Finite ι] {S : Type} {r : S → ι → k}
    (h0 : (0 : ι → k) ∈ Set.range r) (p : MvPolynomial ι k) (hp : eval 0 p = 0)
    (hl : ∀ y, limitOf r y → eval y p = 0 → y = 0) :
    (vanish r ⊔ Ideal.span {p}).radical = vanishingIdeal k ({0} : Set (ι → k)) := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
  apply congrArg (vanishingIdeal k)
  apply Set.eq_singleton_iff_unique_mem.mpr
  constructor
  · rw [← Set.singleton_subset_iff, le_zeroLocus_iff_le_vanishingIdeal, sup_le_iff]
    refine ⟨vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr h0), ?_⟩
    rw [Ideal.span_singleton_le_iff_mem, mem_vanishingIdeal_singleton_iff, aeval_eq_eval]
    exact hp
  · intro y hy
    apply hl y
    · intro f hf
      rw [← aeval_eq_eval]
      exact hy _ ((show vanish r ≤ vanish r ⊔ Ideal.span {p} from le_sup_left) ((mem_vanish r f).mpr hf))
    · rw [← aeval_eq_eval]
      exact hy _ ((show Ideal.span {p} ≤ vanish r ⊔ Ideal.span {p} from le_sup_right)
        (Ideal.subset_span (Set.mem_singleton p)))

end HypFib
end

section
namespace HypFib
open LiuWeyl LiuWeyl.WY LiuWeyl.WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {ι : Type}
variable {V : Type} [AddCommGroup V] [Module k V]
variable {w : Fin n → ℤ} (ρ : Rep G V) (b : Module.Basis ι k V)

open MvPolynomial

lemma vec_zero : vec b 0 = 0 := by
  funext i
  simp [vec]

lemma vec_smul (c : k) (v : V) (i : ι) : vec b (c • v) i = c * vec b v i := by
  simp [vec]

lemma vec_inj : Function.Injective (vec b) := by
  intro x y he
  exact b.repr.injective (Finsupp.ext (congrFun he))

variable [Fintype ι]

lemma vec_onto : Function.Surjective (vec b) :=
  b.equivFun.surjective

noncomputable def lin (b : Module.Basis ι k V) (f : V →ₗ[k] k) : MvPolynomial ι k :=
  ∑ i, X i * C (f (b i))

lemma lin_eval (f : V →ₗ[k] k) (v : V) : eval (vec b v) (lin b f) = f v := by
  have he := congrArg f (b.sum_repr v)
  simpa only [lin, map_sum, map_mul, eval_X, eval_C, vec,
    map_smul, smul_eq_mul] using he

lemma vec_pol (T : Module.End k V) (p : MvPolynomial ι k) :
    ∃ q : MvPolynomial ι k, ∀ y, eval (vec b y) q = eval (vec b (T y)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c, by simp⟩
  | add p q hp hq =>
    obtain ⟨r, hr⟩ := hp
    obtain ⟨s, hs⟩ := hq
    exact ⟨r+s, fun y => by rw [map_add, map_add, hr, hs]⟩
  | mul_X p i hp =>
    obtain ⟨r, hr⟩ := hp
    exact ⟨r * lin b ((b.coord i).comp T), fun y => by
      rw [map_mul, map_mul, eval_X, hr, lin_eval]; rfl⟩

def cone (v : V) : Set V := {y | ∃ g ∈ G, ∃ c : k, y = c • ρ.act g v}

lemma cone_self (h : GroupData G) (v : V) : v ∈ cone ρ v :=
  ⟨1, h.one, 1, by rw [ρ.one, one_smul]; rfl⟩

lemma cone_zero (h : GroupData G) (v : V) : 0 ∈ cone ρ v :=
  ⟨1, h.one, 0, by rw [zero_smul]⟩

lemma cone_smul_act (h : GroupData G) {v y : V} (hy : y ∈ cone ρ v)
    {a : M k n} (ha : a ∈ G) (c : k) : c • ρ.act a y ∈ cone ρ v := by
  obtain ⟨g,hg,d,rfl⟩ := hy
  refine ⟨a*g, (h.group _ ha).2.2 _ hg, c*d, ?_⟩
  rw [map_smul, smul_smul, ρ.mul a ha g hg]
  rfl

lemma cone_back (h : GroupData G) {v y : V} (hy : y ∈ cone ρ v) (hne : y ≠ 0) :
    v ∈ cone ρ y := by
  obtain ⟨g,hg,c,rfl⟩ := hy
  have hc : c ≠ 0 := by intro he; exact hne (he ▸ zero_smul _ _)
  refine ⟨g⁻¹, (h.group _ hg).2.1, c⁻¹, ?_⟩
  rw [map_smul, inv_smul_smul₀ hc, ← Module.End.mul_apply, ← ρ.mul _ (h.group _ hg).2.1 _ hg,
    Matrix.nonsing_inv_mul _ (h.det hg), ρ.one]
  rfl

noncomputable def orbitRay (v : V) := rays G (fun g => vec b (ρ.act g v))

lemma ray_coe (v : V) (s : k × ↥G) : orbitRay ρ b v s = vec b (s.1 • ρ.act s.2 v) :=
  funext fun i => (vec_smul b _ _ _).symm

lemma range_orbit (v : V) : Set.range (orbitRay ρ b v) = vec b '' cone ρ v := by
  ext y
  constructor
  · rintro ⟨⟨c, g, hg⟩, rfl⟩
    exact ⟨_, ⟨g,hg,c,rfl⟩, (ray_coe ρ b v (c,⟨g,hg⟩)).symm⟩
  · rintro ⟨_, ⟨g,hg,c,rfl⟩, rfl⟩
    exact ⟨(c,⟨g,hg⟩), ray_coe ρ b v (c,⟨g,hg⟩)⟩

noncomputable def coneIdeal (v : V) := vanish (orbitRay ρ b v)

lemma mem_coneIdeal (v : V) (p : MvPolynomial ι k) :
    p ∈ coneIdeal ρ b v ↔ ∀ y ∈ cone ρ v, eval (vec b y) p = 0 := by
  unfold coneIdeal vanish
  rw [range_orbit]
  simp only [mem_vanishingIdeal_iff, Set.forall_mem_image, aeval_eq_eval]

lemma prime_orbit [Infinite k] (h : GroupData G) (hi : irred G) (v : V) :
    primeRange (orbitRay ρ b v) :=
  prime_rays h hi _ (fun i => ρ.reg v (b.coord i))

lemma cone_prime [Infinite k] (h : GroupData G) (hi : irred G) (v : V) :
    (coneIdeal ρ b v).IsPrime := by
  have : Nonempty (k × ↥G) := ⟨(1,⟨1,h.one⟩)⟩
  exact prime_vanish (prime_orbit ρ b h hi v)

end HypFib
end

section
namespace HypFib
open LiuWeyl LiuWeyl.WY LiuWeyl.WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {ι : Type}
variable {V : Type} [AddCommGroup V] [Module k V]
variable {w : Fin n → ℤ} (ρ : Rep G V) (b : Module.Basis ι k V)

open MvPolynomial

def ClosedCone (v : V) : Prop :=
  ∀ y : V, (∀ p ∈ coneIdeal ρ b v, eval (vec b y) p = 0) → y ∈ cone ρ v

lemma orbit_mono (h : GroupData G) {v y : V}
    (hy : ∀ p ∈ coneIdeal ρ b v, eval (vec b y) p = 0) [Fintype ι] :
    coneIdeal ρ b v ≤ coneIdeal ρ b y := by
  intro p hp
  apply (mem_coneIdeal ρ b y p).mpr
  rintro _ ⟨a,ha,c,rfl⟩
  obtain ⟨q, hq⟩ := vec_pol b (c • ρ.act a) p
  refine (hq y).symm.trans (hy q ?_)
  apply (mem_coneIdeal ρ b v q).mpr
  intro z hz
  rw [hq]
  exact (mem_coneIdeal ρ b v p).mp hp _ (cone_smul_act ρ h hz ha c)

variable [Fintype ι] [IsAlgClosed k]

lemma cone_open (h : GroupData G) (hi : irred G) (hc : WG.closed G) (v : V) :
    ∃ p : MvPolynomial ι k, p ∉ coneIdeal ρ b v ∧
      ∀ y, (∀ q ∈ coneIdeal ρ b v, eval (vec b y) q = 0) →
        eval (vec b y) p ≠ 0 → y ∈ cone ρ v := by
  obtain ⟨p,hp,ho⟩ := open_rays h hi hc (fun g => vec b (ρ.act g v))
    (fun i => ρ.reg v (b.coord i))
  refine ⟨p, fun he => hp ((mem_vanish (orbitRay ρ b v) p).mp he), ?_⟩
  intro y hy he
  have hl : limitOf (orbitRay ρ b v) (vec b y) :=
    fun q hq => hy q ((mem_vanish _ _).mpr hq)
  have hh : vec b y ∈ Set.range (orbitRay ρ b v) := ho _ hl he
  rw [range_orbit] at hh
  obtain ⟨z,hz,eq⟩ := hh
  exact (vec_inj b eq) ▸ hz

lemma orbit_equal_mem (h : GroupData G) (hi : irred G) (hc : WG.closed G)
    {v y : V} (hv : v ≠ 0) (he : coneIdeal ρ b v = coneIdeal ρ b y) : y ∈ cone ρ v := by
  obtain ⟨p,hp,ho⟩ := cone_open ρ b h hi hc y
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero k hv
  have ha : lin b l ∉ coneIdeal ρ b v := by
    intro ha
    exact hl ((lin_eval b l v).symm.trans ((mem_coneIdeal ρ b v _).mp ha _ (cone_self ρ h v)))
  rw [← he] at hp ho
  have hprod : p * lin b l ∉ coneIdeal ρ b v :=
    fun hh => ((cone_prime ρ b h hi v).mem_or_mem hh).elim hp ha
  rw [mem_coneIdeal] at hprod
  push Not at hprod
  obtain ⟨z,hz,hz'⟩ := hprod
  rw [map_mul, lin_eval] at hz'
  have hzy := ho z (fun q hq => (mem_coneIdeal ρ b v q).mp hq z hz)
    (left_ne_zero_of_mul hz')
  have hn : z ≠ 0 := by
    intro e
    exact right_ne_zero_of_mul hz' (e ▸ map_zero _)
  obtain ⟨a,ha,c,hc'⟩ := cone_back ρ h hzy hn
  rw [hc']
  exact cone_smul_act ρ h hz ha c

theorem minimal_cone [Nontrivial V] (h : GroupData G) (hi : irred G) (hc : WG.closed G) :
    ∃ v : V, v ≠ 0 ∧ ClosedCone ρ b v := by
  let T := {J : Ideal (MvPolynomial ι k) | ∃ v, v ≠ 0 ∧ coneIdeal ρ b v = J}
  have ht : T.Nonempty := by
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    exact ⟨_,v,hv,rfl⟩
  obtain ⟨J,⟨v,hv,rfl⟩,hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr
      (inferInstance : IsNoetherian (MvPolynomial ι k) (MvPolynomial ι k)) T ht
  refine ⟨v,hv,?_⟩
  intro y hy
  by_cases h0 : y = 0
  · exact h0.symm ▸ cone_zero ρ h v
  have le := orbit_mono ρ b h hy
  exact orbit_equal_mem ρ b h hi hc hv (eq_of_le_of_not_lt le (hmax _ ⟨y,h0,rfl⟩))

end HypFib
end

section
namespace HypFib
open LiuWeyl LiuWeyl.WY LiuWeyl.WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {ι : Type}
variable {V : Type} [AddCommGroup V] [Module k V]
variable {w : Fin n → ℤ} (ρ : Rep G V) (b : Module.Basis ι k V)

open MvPolynomial
variable [Fintype ι] [IsAlgClosed k]

lemma fibre_unique {S : Type} (r : S → V)
    (hprime : primeRange (vec b ∘ r))
    (v : V) (hv : ∀ c : k, ∃ s, r s = c • v) (l : V →ₗ[k] k) (hl : l v ≠ 0)
    (hs : ∀ y, limitOf (vec b ∘ r) (vec b y) → l y = 0 → y = 0)
    (s : S) (he : l (r s) = l v) : r s = v := by
  have : Nonempty S := ⟨s⟩
  let d := fun c : k => vec b (c • v)
  have hd : primeRange d := by
    intro p q
    have de : d = fun c i => c * vec b v i := funext fun c => funext (vec_smul b c v)
    rw [de]
    exact prime_line (vec b v) p q
  have hd0 : (0 : ι → k) ∈ Set.range d := ⟨0, by simp only [d,zero_smul,vec_zero]⟩
  have hsub : Set.range d ⊆ Set.range (vec b ∘ r) := by
    rintro _ ⟨c,rfl⟩
    obtain ⟨x,hx⟩ := hv c
    exact ⟨x, congrArg (vec b) hx⟩
  let m := vanishingIdeal k ({0} : Set (ι → k))
  have he0 : eval (0 : ι → k) (lin b l) = 0 := by
    rw [← vec_zero b, lin_eval, map_zero]
  have hlt : vanish d < m := by
    refine lt_of_le_not_ge (vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr hd0)) ?_
    intro he'
    have hm : lin b l ∈ m := by
      unfold m
      rw [mem_vanishingIdeal_singleton_iff, aeval_eq_eval]
      exact he0
    have hz := (mem_vanish d _).mp (he' hm) 1
    unfold d at hz
    rw [one_smul, lin_eval] at hz
    exact hl hz
  have horigin : (vanish (vec b ∘ r) ⊔ Ideal.span {lin b l}).radical = m := by
    apply only_origin (hsub hd0) _ he0
    intro y hy hy0
    obtain ⟨z, rfl⟩ := vec_onto b y
    rw [lin_eval] at hy0
    rw [hs _ hy hy0, vec_zero]
  have heq : vanish d = vanish (vec b ∘ r) := krull_cut
    (prime_vanish hprime) (prime_vanish hd) (by unfold m; infer_instance)
    (vanishingIdeal_anti_mono hsub) hlt horigin
  apply vec_inj b
  funext i
  let p : MvPolynomial ι k := C (l v) * X i - C (vec b v i) * lin b l
  have evalp (x : V) : eval (vec b x) p = l v * vec b x i - vec b v i * l x := by
    simp only [p, map_sub, map_mul, eval_C, eval_X, lin_eval]
  have hlin : p ∈ vanish d := by
    apply (mem_vanish d p).mpr
    intro c
    unfold d
    rw [evalp, vec_smul, map_smul, smul_eq_mul]
    ring
  rw [heq] at hlin
  have hz : eval (vec b (r s)) p = 0 := (mem_vanish _ _).mp hlin s
  rw [evalp, he, sub_eq_zero, mul_comm (vec b v i)] at hz
  exact mul_left_cancel₀ hl hz

end HypFib
end

section
namespace HypFib
open LiuWeyl LiuWeyl.WY LiuWeyl.WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {ι : Type}
variable {V : Type} [AddCommGroup V] [Module k V]
variable {w : Fin n → ℤ} (ρ : Rep G V) (b : Module.Basis ι k V)

def Invar (U : Set (M k n)) (l : V →ₗ[k] k) : Prop :=
  ∀ a ∈ U, ∀ v, l (ρ.act a v) = l v

def Detected (U : Set (M k n)) (v : V) : Prop :=
  ∃ l : V →ₗ[k] k, Invar ρ U l ∧ l v ≠ 0

end HypFib
end

section
namespace HypFib
open LiuWeyl LiuWeyl.WY LiuWeyl.WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {ι : Type}
variable {V : Type} [AddCommGroup V] [Module k V]
variable {w : Fin n → ℤ} (ρ : Rep G V) (b : Module.Basis ι k V)

open MvPolynomial
variable {U : Set (M k n)}

def subrep (hs : U ⊆ G) : Rep U V where
  act := ρ.act
  one := ρ.one
  mul := fun x hx y hy => ρ.mul x (hs hx) y (hs hy)
  reg := by
    intro v l
    obtain ⟨f, hf, he⟩ := ρ.reg v l
    exact ⟨f, hf, fun x hx => he x (hs hx)⟩

lemma orbitRay_invariant (hs : U ⊆ G) (x : V) {l : V →ₗ[k] k} (hl : Invar ρ U l)
    (s : k × ↥U) :
    l (s.1 • (subrep ρ hs).act s.2.val x) = s.1 * l x := by
  rw [map_smul, smul_eq_mul]
  exact congrArg (s.1 * ·) (hl s.2.val s.2.property x)

variable [Fintype ι] [IsAlgClosed k]

lemma vertex_fibre (h : GroupData G) (hs : U ⊆ G) {v : V} (hv : ClosedCone ρ b v)
    (hdet : ∀ x ∈ cone ρ v, x ≠ 0 → Detected ρ U x) {x : V} (hx : x ∈ cone ρ v)
    (l : V →ₗ[k] k) (hl : Invar ρ U l) (hlx : l x ≠ 0) (z : V)
    (hz : limitOf (orbitRay (subrep ρ hs) b x) (vec b z)) (hlz : l z = 0) : z = 0 := by
  have hm : z ∈ cone ρ v := by
    apply hv
    intro p hp
    apply hz p
    intro s
    rw [ray_coe]
    exact (mem_coneIdeal ρ b v p).mp hp _ (cone_smul_act ρ h hx (hs s.2.property) s.1)
  by_contra hn
  obtain ⟨q, hq, hqz⟩ := hdet z hm hn
  let p := C (l x) * lin b q - C (q x) * lin b l
  have he (a : V) : eval (vec b a) p = l x * q a - q x * l a := by
    simp only [p, map_sub, map_mul, eval_C, lin_eval]
  have ht : van (orbitRay (subrep ρ hs) b x) p := by
    intro s
    rw [ray_coe, he, orbitRay_invariant ρ hs x hq s, orbitRay_invariant ρ hs x hl s]
    ring
  have hh := hz p ht
  rw [he, hlz, mul_zero, sub_zero] at hh
  exact (mul_ne_zero hlx hqz) hh

lemma fixed_by_detection (h : GroupData G) (hu : GroupData U) (hs : U ⊆ G) (hi : irred U)
    {v : V} (hv : ClosedCone ρ b v)
    (hdet : ∀ x ∈ cone ρ v, x ≠ 0 → Detected ρ U x) {x : V} (hx : x ∈ cone ρ v)
    (a : M k n) (ha : a ∈ U) : ρ.act a x = x := by
  by_cases hn : x = 0
  · rw [hn, map_zero]
  obtain ⟨l, hl, hlx⟩ := hdet x hx hn
  let r : (k × ↥U) → V := fun s => s.1 • ρ.act s.2.val x
  have he : vec b ∘ r = orbitRay (subrep ρ hs) b x :=
    by funext s; exact (ray_coe (subrep ρ hs) b x s).symm
  have hp : primeRange (vec b ∘ r) := by
    rw [he]
    exact prime_orbit (subrep ρ hs) b hu hi x
  have ho (c : k) : ∃ s, r s = c • x :=
    ⟨(c,⟨1,hu.one⟩), by change c • ρ.act 1 x = c • x; rw [ρ.one]; rfl⟩
  have eq : r (1,⟨a,ha⟩) = ρ.act a x := one_smul k _
  have hvz (z : V) (hz : limitOf (vec b ∘ r) (vec b z)) (h0 : l z = 0) : z = 0 := by
    rw [he] at hz
    exact vertex_fibre ρ b h hs hv hdet hx l hl hlx z hz h0
  exact eq.symm.trans (fibre_unique b r hp x ho l hlx hvz _ (by rw [eq, hl a ha]))

end HypFib
end

section
/-! Conjugate the two cocharacters inside the stabilizer of a line.
The resulting transporter preserves the prescribed weight-block relation. -/
noncomputable section
namespace GroupRoute
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC HypFib
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {w : Fin n → ℤ}
variable {V : Type} [AddCommGroup V] [Module k V]

def rayStab (ρ : Rep G V) (v : V) : Set (M k n) :=
  {a | a ∈ G ∧ ∃ c : k, ρ.act a v = c • v}

theorem inv_act (h : GroupData G) (ρ : Rep G V) {a : M k n} (ha : a ∈ G) (v : V) :
    ρ.act a⁻¹ (ρ.act a v) = v := by
  change (ρ.act a⁻¹ * ρ.act a) v = v
  rw [← ρ.mul _ (h.group _ ha).2.1 a ha,Matrix.nonsing_inv_mul _ (h.det ha),ρ.one] <;> rfl

theorem act_nonzero (h : GroupData G) (ρ : Rep G V) {a : M k n} (ha : a ∈ G)
    {v : V} (hv : v ≠ 0) : ρ.act a v ≠ 0 := by
  intro he
  have hh := inv_act h ρ ha v
  rw [he,map_zero] at hh
  exact hv hh.symm

theorem ray_group (h : GroupData G) (ρ : Rep G V) {v : V} (hv : v ≠ 0) :
    GroupData (rayStab ρ v) := by
  refine ⟨⟨h.one,1,by rw [ρ.one,one_smul]; rfl⟩,?_⟩
  rintro a ⟨ha,c,he⟩
  refine ⟨(h.group _ ha).1,⟨(h.group _ ha).2.1,c⁻¹,?_⟩,?_⟩
  · have hc : c ≠ 0 := by
      intro hz
      rw [hz,zero_smul] at he
      exact act_nonzero h ρ ha hv he
    have hh := inv_act h ρ ha v
    rw [he,map_smul] at hh
    exact (inv_smul_smul₀ hc _).symm.trans (congrArg (fun z => c⁻¹ • z) hh)
  rintro b ⟨hb,d,he'⟩
  refine ⟨(h.group _ ha).2.2 _ hb,d*c,?_⟩
  rw [ρ.mul a ha b hb,mul_apply_eq_comp,he',map_smul,he,smul_smul]

theorem ray_closed (h : GroupData G) (hc : WG.closed G) (ρ : Rep G V) (v : V) :
    WG.closed (rayStab ρ v) := by
  intro a hu hp
  have hs : rayStab ρ v ⊆ G := fun _ hx => hx.1
  have ha : a ∈ G := hc a hu (fun f hf => hp f (fun _ hx => hf _ (hs hx)))
  refine ⟨ha,?_⟩
  have hspan : ρ.act a v ∈ Submodule.span k ({v} : Set V) := by
    by_contra hnot
    obtain ⟨l,hl,hker⟩ := Submodule.exists_le_ker_of_notMem hnot
    obtain ⟨F,hF,he⟩ := ρ.reg v l
    have he' (g : M k n) (hg : g ∈ G) : F g = l (ρ.act g v) := he g hg
    apply hl
    rw [← he' a ha]
    apply HypFib.at_point (units_sub h hs) (h.det ha) hp hF
    rintro b ⟨hb,c,hb'⟩
    rw [he' b hb,hb']
    exact hker (Submodule.mem_span_singleton.mpr ⟨c,rfl⟩)
  obtain ⟨c,he⟩ := Submodule.mem_span_singleton.mp hspan
  exact ⟨c,he.symm⟩

theorem pure_transport [IsAlgClosed k] (h : GroupData G) (hc : WG.closed G) (hp : periodic G)
    (hw : co G w) {e : ℕ} (he : 0 < e)
    (hpow : ∀ a ∈ levi G w, ∀ x : M k n, block w x → Commute x (a^e))
    (ρ : Rep G V) {v y : V} (hv : v ≠ 0) (hy : y ≠ 0)
    (pv : HypFib.Pure ρ w v) (py : HypFib.Pure ρ w y) (hvy : y ∈ cone ρ v) :
    ∃ g ∈ G, (∀ x : M k n, block w x → block w (ad g x) ∧ block w (ad g⁻¹ x)) ∧
      ∃ c : k, ρ.act g v = c • y ∧ c ≠ 0 := by
  obtain ⟨a,ha,c,hca⟩ := hvy
  have hc' : c ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at hca
    exact hy hca
  have he' : ρ.act a v = c⁻¹ • y := by rw [hca,inv_smul_smul₀ hc']
  have hsub : rayStab ρ v ⊆ G := fun _ hx => hx.1
  have ht : co (rayStab ρ v) w := fun t => ⟨hw t,pv t⟩
  have hat (t : kˣ) : a⁻¹ * pt w t * a ∈ rayStab ρ v := by
    have ha' := (h.group _ ha).2.1
    have hm := (h.group _ ha').2.2 _ (hw t)
    obtain ⟨d,hd⟩ := py t
    have hel : ρ.act (pt w t) (ρ.act a v) = d • ρ.act a v := by
      rw [he',map_smul,hd,smul_comm]
    refine ⟨(h.group _ hm).2.2 _ ha,d,?_⟩
    rw [ρ.mul _ hm _ ha,ρ.mul _ ha' _ (hw t),mul_apply_eq_comp,mul_apply_eq_comp,
      hel,map_smul,inv_act h ρ ha]
  obtain ⟨s,hs,hb⟩ := blocks_conj h hp (ray_group h ρ hv) (ray_closed h hc ρ v)
    hsub ht ha hat he hpow
  obtain ⟨d,hd⟩ := hs.2
  have hd' : d ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at hd
    exact act_nonzero h ρ hs.1 hv hd
  refine ⟨a*s,(h.group _ ha).2.2 _ hs.1,hb,d*c⁻¹,?_,mul_ne_zero hd' (inv_ne_zero hc')⟩
  rw [ρ.mul _ ha _ hs.1,mul_apply_eq_comp,hd,map_smul,he',smul_smul]

end GroupRoute
end
end

