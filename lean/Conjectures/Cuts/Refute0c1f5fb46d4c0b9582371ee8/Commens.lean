import Mathlib

noncomputable section
namespace AX
open IsDedekindDomain HeightOneSpectrum IsLocalRing
open scoped WithZero

abbrev k := ZMod 2
abbrev F := RatFunc k
local instance : DecidableEq (RatFunc k) := Classical.decEq _
abbrev Ainf := (RatFunc.inftyValuation k).valuationSubring.toSubring
abbrev Afin := FunctionField.ringOfIntegers k F
abbrev FinP := HeightOneSpectrum Afin
abbrev InfP := HeightOneSpectrum Ainf

local instance : IsDedekindDomain Ainf :=
  inferInstanceAs (IsDedekindDomain (RatFunc.inftyValuation k).valuationSubring)

local instance : IsFractionRing Ainf F :=
  inferInstanceAs (IsFractionRing (RatFunc.inftyValuation k).valuationSubring F)

local instance : IsLocalRing Ainf :=
  inferInstanceAs (IsLocalRing (RatFunc.inftyValuation k).valuationSubring)

local instance : Subsingleton InfP :=
  ⟨fun x y => HeightOneSpectrum.ext
    ((eq_maximalIdeal x.isMaximal).trans (eq_maximalIdeal y.isMaximal).symm)⟩

private theorem monic_nonzero {p : Polynomial k} (hp : p ≠ 0) : p.Monic := by
  have h : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  exact h _ (Polynomial.leadingCoeff_ne_zero.mpr hp)

private theorem finite_fin (v : FinP) : Finite (Afin ⧸ v.asIdeal) := by
  have : Ring.HasFiniteQuotients (Polynomial k) := by
    constructor
    intro I hI
    obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    have := (monic_nonzero hp0).finite_quotient
    have : Finite (Polynomial k ⧸ Ideal.span {p}) := Module.finite_of_finite k
    exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective
      ((Ideal.span_singleton_le_iff_mem I).mpr hp))
  have := Ring.HasFiniteQuotients.of_module_finite (Polynomial k) Afin
  exact Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

/-- A nonzero residue at infinity is one, since the base field has two elements. -/
private theorem at_infinity (x : F) (h : RatFunc.inftyValuation k x = 1) :
    RatFunc.inftyValuation k (x - 1) < 1 := by
  have hx : x ≠ 0 := by
    intro he
    rw [he, map_zero] at h
    exact zero_ne_one h
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_ne_zero k hx,
    WithZero.exp_eq_one, RatFunc.intDegree, sub_eq_zero] at h
  have hdeg : x.num.natDegree = x.denom.natDegree := by exact_mod_cast h
  have hd : x.num.degree = x.denom.degree := by
    rw [Polynomial.degree_eq_natDegree (RatFunc.num_ne_zero hx),
      Polynomial.degree_eq_natDegree x.denom_ne_zero, hdeg]
  have hd' := Polynomial.degree_sub_lt_left hd (RatFunc.num_ne_zero hx)
    ((monic_nonzero (RatFunc.num_ne_zero hx)).leadingCoeff.trans x.monic_denom.leadingCoeff.symm)
  have he : x - 1 = algebraMap (Polynomial k) F (x.num - x.denom) /
      algebraMap (Polynomial k) F x.denom := by
    rw [map_sub, sub_div, RatFunc.num_div_denom,
      div_self (RatFunc.algebraMap_ne_zero x.denom_ne_zero)]
  rw [he, map_div₀]
  by_cases hz : x.num - x.denom = 0
  · simp [hz]
  have hd'' : (x.num - x.denom).natDegree < x.denom.natDegree :=
    (Polynomial.natDegree_lt_natDegree hz hd').trans_eq hdeg
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial k hz,
    RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial k x.denom_ne_zero,
    div_lt_one₀ WithZero.exp_pos, WithZero.exp_lt_exp]
  exact_mod_cast hd''

private theorem finite_inf (w : InfP) : Finite (Ainf ⧸ w.asIdeal) := by
  rw [eq_maximalIdeal w.isMaximal]
  apply Finite.of_surjective (fun t : Bool => if t then (1 : Ainf ⧸ maximalIdeal Ainf) else 0)
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hx : RatFunc.inftyValuation k x.val ≤ 1 := x.property
  rcases hx.lt_or_eq with h | h
  · refine ⟨false, Eq.symm (Ideal.Quotient.eq_zero_iff_mem.mpr ?_)⟩
    exact (Valuation.mem_maximalIdeal_iff _ (RatFunc.inftyValuation k)).mpr h
  · refine ⟨true, ?_⟩
    change 1 = Ideal.Quotient.mk _ x
    rw [← map_one (Ideal.Quotient.mk _), eq_comm, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    exact (Valuation.mem_maximalIdeal_iff _ (RatFunc.inftyValuation k)).mpr (at_infinity _ h)

section Local

variable {R : Type} [CommRing R] [IsDedekindDomain R]
  (L : Type) [Field L] [Algebra R L] [IsFractionRing R L] (v : HeightOneSpectrum R)

/-- Global integers represent all residue classes of the completed local ring. -/
private theorem residue_finite (hv : Finite (R ⧸ v.asIdeal)) :
    Finite (ResidueField (v.adicCompletionIntegers L)) := by
  let O := v.adicCompletionIntegers L
  let f := (residue O).comp (algebraMap R O)
  have hker : ∀ a ∈ v.asIdeal, f a = 0 := by
    intro a ha
    apply (residue_eq_zero_iff _).mpr
    apply (Valuation.mem_maximalIdeal_iff _ _).mpr
    change Valued.v ((algebraMap R L a : L) : v.adicCompletion L) < 1
    rw [valuedAdicCompletion_eq_valuation', valuation_of_algebraMap]
    exact (v.intValuation_lt_one_iff_mem a).mpr ha
  apply Finite.of_surjective (Ideal.Quotient.lift v.asIdeal f hker)
  apply Ideal.Quotient.lift_surjective_of_surjective
  intro z
  obtain ⟨x, rfl⟩ := residue_surjective z
  have hnhds : {y : v.adicCompletion L | Valued.v (y - x.val) < 1} ∈ nhds x.val := by
    apply Valued.mem_nhds.mpr
    exact ⟨1, fun _ h => (Valued.v.restrict_lt_one_iff).mp h⟩
  obtain ⟨y, hy⟩ := (v.denseRange_algebraMap L).mem_nhds hnhds
  change Valued.v ((y : v.adicCompletion L) - x.val) < 1 at hy
  have hy' : v.valuation L y ≤ 1 := by
    rw [← v.valuedAdicCompletion_eq_valuation']
    exact (sub_add_cancel (y : v.adicCompletion L) x.val) ▸
      (Valued.v.map_add ((y : v.adicCompletion L) - x.val) x.val).trans
        (max_le hy.le x.property)
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hy' 1
  refine ⟨a, ?_⟩
  change residue O (algebraMap R O a) = residue O x
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  apply (Valuation.mem_maximalIdeal_iff _ _).mpr
  change Valued.v (((algebraMap R L a : L) : v.adicCompletion L) - x.val) < 1
  have ha' : Valued.v (((algebraMap R L a : L) : v.adicCompletion L) -
      (y : v.adicCompletion L)) < 1 := by
    change Valued.v (algebraMap L (v.adicCompletion L) (algebraMap R L a) -
      algebraMap L (v.adicCompletion L) y) < 1
    rw [← map_sub]
    exact (v.valuedAdicCompletion_eq_valuation' _).trans_lt ha
  rw [← sub_add_sub_cancel _ (y : v.adicCompletion L) x.val]
  exact lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt ha' hy)

private theorem local_modulus (hv : Finite (R ⧸ v.asIdeal)) (a : v.adicCompletion L) :
    ∃ I : Ideal (v.adicCompletionIntegers L), Finite (v.adicCompletionIntegers L ⧸ I) ∧
      ∀ x ∈ I, a * (x : v.adicCompletion L) ∈ v.adicCompletionIntegers L := by
  have := residue_finite L v hv
  let O := v.adicCompletionIntegers L
  have h : ∃ b : O, b ≠ 0 ∧ a * (b : v.adicCompletion L) ∈ O := by
    by_cases ha : a ∈ O
    · exact ⟨1, one_ne_zero, by simpa using ha⟩
    have ha0 : a ≠ 0 := fun h => ha (h ▸ O.zero_mem)
    exact ⟨⟨a⁻¹, (O.mem_or_inv_mem a).resolve_left ha⟩,
      fun h => inv_ne_zero ha0 (congrArg Subtype.val h), by
        change a * a⁻¹ ∈ O
        rw [mul_inv_cancel₀ ha0]
        exact O.one_mem⟩
  obtain ⟨b, hb, hab⟩ := h
  refine ⟨Ideal.span {b}, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible O
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
      (s := Ideal.span {b}) (by simp [hb]) hp
    apply IsLocalRing.finite_quotient_iff.mpr
    exact ⟨n, by rw [hp.maximalIdeal_eq, Ideal.span_singleton_pow, hn]⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    change a * (b.val * y.val) ∈ O
    rw [← mul_assoc]
    exact O.mul_mem _ _ hab y.property

end Local

private theorem finite_kernel {B C : Type} [CommRing B] [CommRing C] [Finite C]
    (f : B →+* C) : Finite (B ⧸ RingHom.ker f) :=
  Finite.of_injective _ (RingHom.quotientKerEquivRange f).injective

private theorem collect {B ι : Type} [CommRing B] [Finite ι] (P : ι → B → Prop)
    (h : ∀ i, ∃ I : Ideal B, Finite (B ⧸ I) ∧ ∀ x ∈ I, P i x) :
    ∃ I : Ideal B, Finite (B ⧸ I) ∧ ∀ x ∈ I, ∀ i, P i x := by
  choose I hI hP using h
  let f := RingHom.pi fun i => Ideal.Quotient.mk (I i)
  refine ⟨RingHom.ker f, finite_kernel f, ?_⟩
  intro x hx i
  exact hP i x (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (RingHom.mem_ker.mp hx) i))

private theorem pulled_modulus {B R : Type} [CommRing B] [CommRing R] [IsDedekindDomain R]
    (L : Type) [Field L] [Algebra R L] [IsFractionRing R L] (v : HeightOneSpectrum R)
    (hv : Finite (R ⧸ v.asIdeal)) (a : v.adicCompletion L)
    (f : B →+* v.adicCompletionIntegers L) :
    ∃ I : Ideal B, Finite (B ⧸ I) ∧ ∀ x ∈ I,
      a * (f x : v.adicCompletion L) ∈ v.adicCompletionIntegers L := by
  obtain ⟨I, hI, h⟩ := local_modulus L v hv a
  let g := (Ideal.Quotient.mk I).comp f
  exact ⟨RingHom.ker g, finite_kernel g, fun x hx =>
    h _ (Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hx))⟩

abbrev A := IsDedekindDomain.FiniteAdeleRing Afin F × (∀ w : InfP, w.adicCompletion F)
-- Keep the problem statement’s implicit place arguments verbatim.
abbrev O_A : Subring A :=
  {/- 逐处取整 -/carrier := { a : A | (∀ v : FinP, a.1 v ∈ v.adicCompletionIntegers F) ∧ (∀ w : InfP, a.2 w ∈ w.adicCompletionIntegers F) }
   /- 乘法封闭 -/mul_mem' := fun ha hb => ⟨fun v => Subring.mul_mem _ (ha.1 v) (hb.1 v), fun w => Subring.mul_mem _ (ha.2 w) (hb.2 w)⟩
   /- 乘法单位 -/one_mem' := ⟨fun _ => Subring.one_mem _, fun _ => Subring.one_mem _⟩
   /- 加法封闭 -/add_mem' := fun ha hb => ⟨fun v => Subring.add_mem _ (ha.1 v) (hb.1 v), fun w => Subring.add_mem _ (ha.2 w) (hb.2 w)⟩
   /- 加法单位 -/zero_mem' := ⟨fun _ => Subring.zero_mem _, fun _ => Subring.zero_mem _⟩
   /- 取负封闭 -/neg_mem' := fun ha => ⟨fun v => Subring.neg_mem _ (ha.1 v), fun w => Subring.neg_mem _ (ha.2 w)⟩ }
abbrev G := Matrix.GeneralLinearGroup (Fin 2) A
abbrev K0 : Subgroup G := (Matrix.GeneralLinearGroup.map O_A.subtype).range

private def finEval (v : FinP) : O_A →+* v.adicCompletionIntegers F where
  toFun x := ⟨x.val.1 v, x.property.1 v⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def infEval (w : InfP) : O_A →+* w.adicCompletionIntegers F where
  toFun x := ⟨x.val.2 w, x.property.2 w⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Only finitely many local conditions are needed to clear a given adele. -/
private theorem adele_modulus (a : A) :
    ∃ I : Ideal O_A, Finite (O_A ⧸ I) ∧ ∀ x ∈ I, a * (x : A) ∈ O_A := by
  let S : Set FinP := {v | a.1 v ∉ v.adicCompletionIntegers F}
  have hS : S.Finite := Filter.eventually_cofinite.mp a.1.cofinite_mem_adicCompletionIntegers
  have : Finite S := hS.to_subtype
  let P : (S ⊕ InfP) → O_A → Prop
    | .inl v, x => a.1 v.val * x.val.1 v.val ∈ v.val.adicCompletionIntegers F
    | .inr w, x => a.2 w * x.val.2 w ∈ w.adicCompletionIntegers F
  have hP : ∀ i, ∃ I : Ideal O_A, Finite (O_A ⧸ I) ∧ ∀ x ∈ I, P i x := by
    rintro (v | w)
    · exact pulled_modulus F v.val (finite_fin v.val) (a.1 v.val) (finEval v.val)
    · exact pulled_modulus F w (finite_inf w) (a.2 w) (infEval w)
  obtain ⟨I, hI, h⟩ := collect P hP
  refine ⟨I, hI, fun x hx => ⟨fun v => ?_, fun w => h x hx (.inr w)⟩⟩
  by_cases hv : a.1 v ∈ v.adicCompletionIntegers F
  · exact Subring.mul_mem _ hv (x.property.1 v)
  · exact h x hx (.inl ⟨v, hv⟩)

section Matrices

variable {B n : Type} [CommRing B] [Fintype n] [DecidableEq n]
  (O : Subring B)

private theorem integral_unit (z : Matrix.GeneralLinearGroup n B)
    (h : ∀ i j, z.val i j ∈ O) (h' : ∀ i j, (z⁻¹).val i j ∈ O) :
    z ∈ (Matrix.GeneralLinearGroup.map O.subtype).range := by
  let b : Matrix n n O := fun i j => ⟨z.val i j, h i j⟩
  let c : Matrix n n O := fun i j => ⟨z.inv i j, h' i j⟩
  let f : Matrix n n O →+* Matrix n n B := O.subtype.mapMatrix
  have hi : Function.Injective f := Matrix.map_injective O.subtype_injective
  refine ⟨⟨b, c, hi ?_, hi ?_⟩, Units.ext rfl⟩
  · rw [map_mul, map_one]
    exact z.val_inv
  · rw [map_mul, map_one]
    exact z.inv_val

private theorem conjugate_entries (g : Matrix.GeneralLinearGroup n B)
    (I : Ideal O) (hI : ∀ x ∈ I, ∀ i r s j, (g.inv i r * g.val s j) * (x : B) ∈ O)
    (u : Matrix.GeneralLinearGroup n O)
    (hu : u ∈ (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker) (i j : n) :
    (g⁻¹ * Matrix.GeneralLinearGroup.map O.subtype u * g).val i j ∈ O := by
  have hm : (Ideal.Quotient.mk I).mapMatrix (u.val - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]
    exact congrArg Units.val (MonoidHom.mem_ker.mp hu)
  have hmem (r s : n) : (u.val - 1) r s ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact congrArg (fun M : Matrix n n (O ⧸ I) => M r s) hm
  have he : (g⁻¹ * Matrix.GeneralLinearGroup.map O.subtype u * g).val =
      g.inv * O.subtype.mapMatrix (u.val - 1) * g.val + 1 := by
    rw [map_sub, map_one, mul_sub, sub_mul, mul_one, g.inv_val, sub_add_cancel]
    rfl
  rw [he, Matrix.add_apply]
  refine O.add_mem ?_ ?_
  · rw [Matrix.mul_apply]
    refine O.sum_mem fun s _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine O.sum_mem fun r _ => ?_
    rw [mul_right_comm]
    exact hI _ (hmem r s) i r s j
  · rw [Matrix.one_apply]
    split
    · exact O.one_mem
    · exact O.zero_mem

/-- A finite ring quotient cuts out a principal congruence subgroup small enough
for conjugation by the given matrix. -/
private theorem finite_index_integral
    (hO : ∀ a : B, ∃ I : Ideal O, Finite (O ⧸ I) ∧ ∀ x ∈ I, a * (x : B) ∈ O)
    (g : Matrix.GeneralLinearGroup n B) :
    let K := (Matrix.GeneralLinearGroup.map (n := n) O.subtype).range
    ((K.map (MulAut.conj g).toMonoidHom).subgroupOf K).FiniteIndex := by
  let P (t : n × n × n × n) (x : O) :=
    (g.inv t.1 t.2.1 * g.val t.2.2.1 t.2.2.2) * (x : B) ∈ O
  obtain ⟨I, hI, h⟩ := collect P (fun t => hO (g.inv t.1 t.2.1 * g.val t.2.2.1 t.2.2.2))
  let f := Matrix.GeneralLinearGroup.map (n := n) O.subtype
  let ρ := Matrix.GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)
  have hρ : ρ.ker.FiniteIndex := Subgroup.finiteIndex_ker ρ
  have he := conjugate_entries O g I (fun x hx i r s j => h x hx (i, r, s, j))
  change ((f.range.map (MulAut.conj g).toMonoidHom).subgroupOf f.range).FiniteIndex
  rw [← Subgroup.isFiniteRelIndex_iff_finiteIndex]
  suffices hrel : (f.range.map (MulAut.conj g).toMonoidHom).IsFiniteRelIndex
      ((⊤ : Subgroup (Matrix.GeneralLinearGroup n O)).map f) by
    rw [Subgroup.map_top] at hrel
    exact hrel
  rw [← Subgroup.isFiniteRelIndex_comap_iff, Subgroup.isFiniteRelIndex_top_iff]
  apply Subgroup.finiteIndex_of_le (H := ρ.ker)
  intro u hu
  rw [Subgroup.mem_comap, Subgroup.map_equiv_eq_comap_symm', Subgroup.mem_comap]
  change g⁻¹ * f u * g ∈ f.range
  apply integral_unit O _ (he u hu)
  rw [show (g⁻¹ * f u * g)⁻¹ = g⁻¹ * f u⁻¹ * g by
    simp only [mul_inv_rev, inv_inv, map_inv, mul_assoc]]
  exact he u⁻¹ (ρ.ker.inv_mem hu)

end Matrices

theorem K0_conj_finiteIndex (g : G) :
    ((K0.map (MulAut.conj g).toMonoidHom).subgroupOf K0).FiniteIndex :=
  finite_index_integral O_A adele_modulus g

theorem K_conj_finiteIndex (g : G) (K : Subgroup G) (_hK : K ≤ K0)
    (h : (K.subgroupOf K0).FiniteIndex) :
    ((K.map (MulAut.conj g).toMonoidHom).subgroupOf K0).FiniteIndex := by
  rw [← Subgroup.isFiniteRelIndex_iff_finiteIndex] at h ⊢
  exact (h.map (MulAut.conj g).toMonoidHom).trans
    (Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr (K0_conj_finiteIndex g))

end AX
end
