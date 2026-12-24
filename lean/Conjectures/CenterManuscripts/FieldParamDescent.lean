import Mathlib

open Polynomial IntermediateField
namespace FunctionDescent

noncomputable section
variable {K L σ : Type} [Field K] [Field L]

def extend (f : K →+* L) : RatFunc K →+* RatFunc L :=
  IsFractionRing.map (j := Polynomial.mapRingHom f) (Polynomial.map_injective f f.injective)

lemma poly (f : K →+* L) (p : Polynomial K) :
    extend f (algebraMap _ _ p) = algebraMap _ _ (p.map f) := by
  unfold extend IsFractionRing.map
  exact IsLocalization.map_eq _ _

lemma scalar (f : K →+* L) (a : K) :
    extend f (algebraMap _ _ a) = algebraMap _ _ (f a) := by
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, poly, Polynomial.map_C,
    RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

lemma variable_fixed (f : K →+* L) :
    extend f RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, poly, Polynomial.map_X, RatFunc.algebraMap_X]

lemma components (f : K →+* L) (r : RatFunc K) :
    (extend f r).num = r.num.map f ∧ (extend f r).denom = r.denom.map f := by
  have hd := r.monic_denom.map f
  have he : extend f r = algebraMap _ _ (r.num.map f) / algebraMap _ _ (r.denom.map f) := by
    rw [← poly, ← poly, ← map_div₀, RatFunc.num_div_denom]
  have hc : IsCoprime (r.num.map f) (r.denom.map f) :=
    r.isCoprime_num_denom.map (Polynomial.mapRingHom f)
  have h := (RatFunc.num_mul_eq_mul_denom_iff hd.ne_zero).mpr he
  have heq : (extend f r).denom = r.denom.map f := by
    apply Polynomial.eq_of_monic_of_associated (RatFunc.monic_denom _) hd
    apply associated_of_dvd_dvd
    · exact (RatFunc.denom_dvd hd.ne_zero).mpr ⟨_, he⟩
    · apply hc.symm.dvd_of_dvd_mul_left
      rw [← h]
      exact dvd_mul_left _ _
  rw [heq] at h
  exact ⟨mul_right_cancel₀ hd.ne_zero h, heq⟩

lemma transport (f : K →+* L) (x : σ → RatFunc K) (p : MvPolynomial σ K) :
    MvPolynomial.aeval (extend f ∘ x) (MvPolynomial.map f p) =
      extend f (MvPolynomial.aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.map_C, MvPolynomial.aeval_C, scalar]
  | add p q i j => simp only [map_add, i, j]
  | mul_X p j i => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X,
      i, Function.comp_apply]

lemma generates (f : K →+* L) (x : σ → RatFunc K) (h : adjoin K (Set.range x) = ⊤) :
    adjoin L (Set.range (extend f ∘ x)) = ⊤ := by
  let E := adjoin L (Set.range (extend f ∘ x))
  have hx : RatFunc.X ∈ adjoin K (Set.range x) := by rw [h]; trivial
  have hx' : extend f RatFunc.X ∈ E := by
    generalize (RatFunc.X : RatFunc K) = z at hx ⊢
    induction hx using IntermediateField.adjoin_induction with
    | mem y hy => obtain ⟨i,rfl⟩ := hy; exact subset_adjoin L _ ⟨i,rfl⟩
    | algebraMap a => rw [scalar]; exact E.algebraMap_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact E.add_mem ha hb
    | inv _ _ ha => rw [map_inv₀]; exact E.inv_mem ha
    | mul _ _ _ _ ha hb => rw [map_mul]; exact E.mul_mem ha hb
  rw [variable_fixed] at hx'
  apply top_unique
  rw [← RatFunc.adjoin_X]
  exact adjoin_simple_le_iff.mpr hx'

variable [Algebra K L] [IsGalois K L]

lemma polynomial_fixed (p : Polynomial L)
    (hp : ∀ e : L ≃ₐ[K] L, p.map e.toRingEquiv.toRingHom = p) :
    ∃ q : Polynomial K, q.map (algebraMap K L) = p := by
  apply (Polynomial.mem_map_range (algebraMap K L)).mpr
  intro n
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro e
  have he := congrArg (fun x : Polynomial L => x.coeff n) (hp e)
  simp only [Polynomial.coeff_map] at he
  exact he

lemma descend (r : RatFunc L)
    (h : ∀ e : L ≃ₐ[K] L, extend e.toRingEquiv.toRingHom r = r) :
    ∃ s : RatFunc K, extend (algebraMap K L) s = r := by
  obtain ⟨p, hp⟩ := polynomial_fixed (K := K) r.num fun e =>
    (components _ r).1.symm.trans (congrArg RatFunc.num (h e))
  obtain ⟨q, hq⟩ := polynomial_fixed (K := K) r.denom fun e =>
    (components _ r).2.symm.trans (congrArg RatFunc.denom (h e))
  refine ⟨algebraMap _ _ p / algebraMap _ _ q, ?_⟩
  rw [map_div₀, poly, poly, hp, hq, RatFunc.num_div_denom]

omit [IsGalois K L] in
lemma nontrivial {y : σ → RatFunc K}
    (h : adjoin L (Set.range (extend (algebraMap K L) ∘ y)) = ⊤)
    (ha : ∀ i, IsAlgebraic K (y i)) : False := by
  let f := algebraMap K L
  have hall : ∀ z ∈ adjoin L (Set.range (extend f ∘ y)), IsAlgebraic L z := by
    intro z hz
    induction hz using IntermediateField.adjoin_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      apply IsAlgebraic.ringHom_of_comp_eq f (extend f) (ha i) f.injective
      ext c
      exact (scalar f c).symm
    | algebraMap a => exact isAlgebraic_algebraMap a
    | add _ _ _ _ ha hb => exact ha.add hb
    | inv _ _ ha => exact ha.inv
    | mul _ _ _ _ ha hb => exact ha.mul hb
  exact RatFunc.transcendental_X (hall RatFunc.X (by unfold f; rw [h]; trivial))

end
end FunctionDescent

open FunctionDescent

set_option maxHeartbeats 800000 in
theorem Conjectures.CenterManuscripts.FieldParamDescent : (by
  classical
  exact let family := fun {k : Type} [Field k] (p : MvPolynomial (Fin 2) k) (x : Fin 2 → RatFunc k) => MvPolynomial.aeval x p = 0 ∧ ¬ (IsAlgebraic k (x 0) ∧ IsAlgebraic k (x 1)); let norm := fun {k : Type} [Field k] (p : MvPolynomial (Fin 2) k) (u : Fin 2 → k) (j : Fin 2) (x : Fin 2 → RatFunc k) => MvPolynomial.aeval x p = 0 ∧ IntermediateField.adjoin k (Set.range x) = ⊤ ∧ (∀ a, (x a).denom.eval 0 ≠ 0 ∧ (x a).num.eval 0 = u a * (x a).denom.eval 0) ∧ (Polynomial.X : Polynomial k)^3 ∣ (x j).num - (Polynomial.C (u j) + Polynomial.X) * (x j).denom; ∀ (K : Type) [Field K] [NumberField K] (h : MvPolynomial (Fin 2) K), let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) h; ∀ (u : Fin 2 → K) (j : Fin 2), (∃! x, norm f (fun a => algebraMap K L (u a)) j x) → ∃ y, family h y) := by
  classical
  intro family norm K _ _ h L f u j hx
  obtain ⟨x, ⟨hz, hg, he, hd⟩, uniq⟩ := hx
  have hfix (e : L ≃ₐ[K] L) : extend e.toRingEquiv.toRingHom ∘ x = x := by
    let t := e.toRingEquiv.toRingHom
    have hc (a : K) : t (algebraMap K L a) = algebraMap K L a := e.commutes a
    apply uniq
    refine ⟨?_, generates t x hg, ?_, ?_⟩
    · have hm : MvPolynomial.map t f = f := by
        unfold f
        rw [MvPolynomial.map_map]
        have : t.comp (algebraMap K L) = algebraMap K L := RingHom.ext hc
        rw [this]
      rw [← hm, transport, hz, map_zero]
    · intro a
      have h0 (p : Polynomial L) : (p.map t).eval 0 = t (p.eval 0) := by
        simp
      change (extend t (x a)).denom.eval 0 ≠ 0 ∧
        (extend t (x a)).num.eval 0 = algebraMap K L (u a) * (extend t (x a)).denom.eval 0
      rw [(components _ _).2, (components _ _).1, h0, h0, (he a).2, map_mul, hc]
      exact ⟨(map_ne_zero_iff t t.injective).mpr (he a).1, rfl⟩
    · have hdt := map_dvd (Polynomial.mapRingHom t) hd
      simp only [Polynomial.coe_mapRingHom, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C, hc] at hdt
      change (X : Polynomial L)^3 ∣ (extend t (x j)).num -
        (C (algebraMap K L (u j)) + X) * (extend t (x j)).denom
      rw [(components _ _).1, (components _ _).2]
      exact hdt
  choose y hy using fun i => descend (K := K) (x i) fun e => congrFun (hfix e) i
  have hxy : extend (algebraMap K L) ∘ y = x := funext hy
  refine ⟨y, ?_, ?_⟩
  · apply (extend (algebraMap K L)).injective
    rw [map_zero, ← transport, hxy]
    exact hz
  · intro halg
    rw [← hxy] at hg
    apply FunctionDescent.nontrivial hg
    intro i
    fin_cases i
    · exact halg.1
    · exact halg.2
