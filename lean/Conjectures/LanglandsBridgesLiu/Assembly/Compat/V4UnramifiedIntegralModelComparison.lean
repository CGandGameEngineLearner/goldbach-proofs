-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedIntegralModelComparison.
-- Source revision 578e535535c53c13b13acd41c6a8bd1bfa124c2b, original SHA256 9185beb05212769835470f45946503bec8361f961b3ad24f2a776896cddecf39.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4IntegralAutomorphismInnerNormalization

namespace V4UIMC
noncomputable section
open MvPolynomial IsLocalRing V4UMPA

/-- Integral matrix-unit defining polynomials over `ℤ` for `GL_n`. -/
def unitEqsZ (n : ℕ) : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ) :=
  {p | ∃ i j : Fin n,
    p = (∑ k : Fin n, X (true, i, k) * X (false, k, j)) - (if i = j then 1 else 0) ∨
    p = (∑ k : Fin n, X (false, i, k) * X (true, k, j)) - (if i = j then 1 else 0)}

lemma mem_unitEqsZ_iff {R : Type} [Field R] {n : ℕ} (x : Bool × Fin n × Fin n → R) :
    (∀ p ∈ unitEqsZ n, eval₂ (Int.castRingHom R) x p = 0) ↔
      ∃ g : (Matrix (Fin n) (Fin n) R)ˣ, matPt g = x := by
  constructor
  · intro hx
    let A : Matrix (Fin n) (Fin n) R := fun i j => x (true, i, j)
    let B : Matrix (Fin n) (Fin n) R := fun i j => x (false, i, j)
    have hAB : A * B = 1 := by
      ext i j
      have h := hx _ ⟨i, j, Or.inl rfl⟩
      simp only [eval₂_sub, eval₂_sum, eval₂_mul, eval₂_X, sub_eq_zero] at h
      have hr : eval₂ (Int.castRingHom R) x (if i = j then (1 : MvPolynomial _ ℤ) else 0) =
          (1 : Matrix (Fin n) (Fin n) R) i j := by
        split_ifs with hij <;> simp [Matrix.one_apply, hij]
      exact h.trans hr
    have hBA : B * A = 1 := by
      ext i j
      have h := hx _ ⟨i, j, Or.inr rfl⟩
      simp only [eval₂_sub, eval₂_sum, eval₂_mul, eval₂_X, sub_eq_zero] at h
      have hr : eval₂ (Int.castRingHom R) x (if i = j then (1 : MvPolynomial _ ℤ) else 0) =
          (1 : Matrix (Fin n) (Fin n) R) i j := by
        split_ifs with hij <;> simp [Matrix.one_apply, hij]
      exact h.trans hr
    refine ⟨⟨A, B, hAB, hBA⟩, ?_⟩
    funext ⟨bl, i, j⟩; cases bl <;> rfl
  · rintro ⟨g, rfl⟩ p ⟨i, j, rfl | rfl⟩
    · simp only [eval₂_sub, eval₂_sum, eval₂_mul, eval₂_X, sub_eq_zero]
      have hl : ∑ k : Fin n, matPt g (true, i, k) * matPt g (false, k, j) = (g.val * g.inv) i j := rfl
      rw [hl, g.val_inv]
      split_ifs with hij <;> simp [Matrix.one_apply, hij]
    · simp only [eval₂_sub, eval₂_sum, eval₂_mul, eval₂_X, sub_eq_zero]
      have hl : ∑ k : Fin n, matPt g (false, i, k) * matPt g (true, k, j) = (g.inv * g.val) i j := rfl
      rw [hl, g.inv_val]
      split_ifs with hij <;> simp [Matrix.one_apply, hij]

/-- Construct a `(ZMod p)`-linear retraction `r : E →ₗ[ZMod p] OL` of an injective ring hom `incl`. -/
lemma exists_zmod_retraction {p : ℕ} [Fact p.Prime] {OL E : Type}
    [CommRing OL] [CharP OL p] [Field E] [CharP E p]
    (incl : OL →+* E) (hinj : Function.Injective incl) :
    letI : Algebra (ZMod p) OL := ZMod.algebra OL p
    letI : Algebra (ZMod p) E := ZMod.algebra E p
    ∃ r : E →ₗ[ZMod p] OL, ∀ c : OL, r (incl c) = c := by
  letI : Algebra (ZMod p) OL := ZMod.algebra OL p
  letI : Algebra (ZMod p) E := ZMod.algebra E p
  have hcomp : incl.comp (algebraMap (ZMod p) OL) = algebraMap (ZMod p) E :=
    RingHom.ext fun c => by
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective c
      simp [map_intCast]
  let inclL : OL →ₗ[ZMod p] E :=
    { toFun := incl
      map_add' := incl.map_add
      map_smul' := fun c x => by
        change incl (algebraMap (ZMod p) OL c * x) = algebraMap (ZMod p) E c * incl x
        rw [map_mul, ← hcomp]; rfl }
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range inclL)
  let e : OL ≃ₗ[ZMod p] LinearMap.range inclL := LinearEquiv.ofInjective inclL hinj
  let r : E →ₗ[ZMod p] OL := e.symm.toLinearMap.comp (Submodule.projectionOnto _ W hW)
  refine ⟨r, fun c => ?_⟩
  have hmem : inclL c ∈ LinearMap.range inclL := ⟨c, rfl⟩
  have hproj : Submodule.projectionOnto (LinearMap.range inclL) W hW (inclL c) = ⟨inclL c, hmem⟩ :=
    Submodule.projectionOnto_apply_left hW ⟨inclL c, hmem⟩
  change e.symm (Submodule.projectionOnto (LinearMap.range inclL) W hW (inclL c)) = c
  rw [hproj]
  exact e.symm_apply_apply c

/-- Coefficientwise `(ZMod p)`-linear retraction descends ideal membership over `ℤ`-defined generators
from `E` to `OL`. -/
lemma mem_span_int_of_mem_span_int_field {p : ℕ} [Fact p.Prime] {σ OL E : Type}
    [CommRing OL] [CharP OL p] [Field E] [CharP E p]
    (incl : OL →+* E) (hinj : Function.Injective incl)
    (SZ : Set (MvPolynomial σ ℤ)) (Q : MvPolynomial σ OL)
    (hQ : MvPolynomial.map incl Q ∈ Ideal.span (MvPolynomial.map (Int.castRingHom E) '' SZ)) :
    Q ∈ Ideal.span (MvPolynomial.map (Int.castRingHom OL) '' SZ) := by
  classical
  letI : Algebra (ZMod p) OL := ZMod.algebra OL p
  letI : Algebra (ZMod p) E := ZMod.algebra E p
  obtain ⟨r, hr⟩ := exists_zmod_retraction (p := p) incl hinj
  let mapR (Q : MvPolynomial σ E) : MvPolynomial σ OL :=
    ∑ μ ∈ Q.support, monomial μ (r (Q.coeff μ))
  have hcoeff : ∀ (a : MvPolynomial σ E) μ, (mapR a).coeff μ = r (a.coeff μ) := fun a μ => by
    dsimp only [mapR]; rw [coeff_sum]
    by_cases hμ : μ ∈ a.support
    · rw [Finset.sum_eq_single μ (fun ν _ hne => by simp [coeff_monomial, hne])
        (fun hm => (hm hμ).elim), coeff_monomial, ite_eq_left rfl]
    · rw [Finset.sum_eq_zero fun ν hν => by simp [coeff_monomial, show ν ≠ μ from fun h => hμ (h ▸ hν)],
        notMem_support_iff.mp hμ, map_zero]
  have hmapR_zero : mapR 0 = 0 := by ext μ; simp [hcoeff]
  have hmapR_add : ∀ a b, mapR (a + b) = mapR a + mapR b := fun a b => by
    ext μ
    change (mapR (a + b)).coeff μ = (mapR a).coeff μ + (mapR b).coeff μ
    rw [hcoeff, show (a + b).coeff μ = a.coeff μ + b.coeff μ from Finsupp.add_apply _ _ _,
      map_add, hcoeff, hcoeff]
  have hmapR_incl : ∀ P : MvPolynomial σ OL, mapR (MvPolynomial.map incl P) = P := fun P => by
    ext μ; rw [hcoeff, coeff_map, hr]
  have hsmul_int : ∀ (R : Type) [CommRing R] [Algebra (ZMod p) R] (x : R) (z : ℤ),
      x * (z : R) = ((z : ZMod p)) • x := fun R _ _ x z => by
    rw [Algebra.smul_def, map_intCast, mul_comm]
  have hmul_mon : ∀ (a : MvPolynomial σ E) (ν : σ →₀ ℕ) (z : ℤ),
      mapR (a * monomial ν (z : E)) = mapR a * monomial ν (z : OL) := fun a ν z => by
    ext μ; rw [hcoeff]
    have hL : (a * monomial ν (z : E)).coeff μ =
        if ν ≤ μ then a.coeff (μ - ν) * (z : E) else 0 := by
      rw [mul_comm, coeff_monomial_mul']; split_ifs <;> simp [mul_comm]
    have hR : (mapR a * monomial ν (z : OL)).coeff μ =
        if ν ≤ μ then (mapR a).coeff (μ - ν) * (z : OL) else 0 := by
      rw [mul_comm, coeff_monomial_mul']; split_ifs <;> simp [mul_comm]
    rw [hL, hR]
    split_ifs with hν
    · rw [hsmul_int E, map_smul, hcoeff, hsmul_int OL]
    · simp [map_zero]
  have hmul_Z : ∀ (a : MvPolynomial σ E) (s : MvPolynomial σ ℤ),
      mapR (a * MvPolynomial.map (Int.castRingHom E) s) =
        mapR a * MvPolynomial.map (Int.castRingHom OL) s := fun a s => by
    refine MvPolynomial.induction_on' s (fun ν z => ?_) (fun s₁ s₂ h₁ h₂ => ?_)
    · rw [map_monomial, map_monomial, show (Int.castRingHom E) z = (z : E) from rfl,
        show (Int.castRingHom OL) z = (z : OL) from rfl]
      exact hmul_mon a ν z
    · rw [map_add, mul_add, hmapR_add, h₁, h₂, map_add, mul_add]
  have hsub : ∀ q ∈ Ideal.span (MvPolynomial.map (Int.castRingHom E) '' SZ),
      ∀ a : MvPolynomial σ E,
        mapR (a * q) ∈ Ideal.span (MvPolynomial.map (Int.castRingHom OL) '' SZ) := fun q hq => by
    refine Submodule.span_induction (fun x hx a => ?_) (fun a => by rw [mul_zero, hmapR_zero]; exact Ideal.zero_mem _)
      (fun x y _ _ hx hy a => by rw [mul_add, hmapR_add]; exact Ideal.add_mem _ (hx a) (hy a))
      (fun b x _ hx a => by
        rw [smul_eq_mul, ← mul_assoc]
        exact hx (a * b)) hq
    rcases hx with ⟨s, hs, rfl⟩
    rw [hmul_Z]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨s, hs, rfl⟩)
  have h := hsub _ hQ 1
  rw [one_mul, hmapR_incl] at h
  exact h

/-- If `Q : MvPolynomial (Z n) OL` vanishes on `P = {g | eqs g}`, then for any field `T`,
`ξ : OL →+* T`, and `y` satisfying `eqs y`, `eval₂ ξ (matPt y) Q = 0`. -/
lemma eval₂_eq_zero_of_vanish_P {p n : ℕ} [Fact p.Prime] {OL E : Type}
    [CommRing OL] [CharP OL p] [Field E] [IsAlgClosed E] [CharP E p]
    (incl : OL →+* E) (hinj : Function.Injective incl)
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (P : Subgroup (Matrix (Fin n) (Fin n) E)ˣ)
    (hP : ∀ g, g ∈ P ↔ ∀ s ∈ S, eval₂ (Int.castRingHom E) (matPt g) s = 0)
    (Q : MvPolynomial (Bool × Fin n × Fin n) OL)
    (hQ : ∀ g ∈ P, eval₂ incl (matPt g) Q = 0)
    {T : Type} [Field T] (ξ : OL →+* T) (y : (Matrix (Fin n) (Fin n) T)ˣ)
    (hy : ∀ s ∈ S, eval₂ (Int.castRingHom T) (matPt y) s = 0) :
    eval₂ ξ (matPt y) Q = 0 := by
  let SZ : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ) := S ∪ unitEqsZ n
  let IE : Ideal (MvPolynomial (Bool × Fin n × Fin n) E) :=
    Ideal.span (MvPolynomial.map (Int.castRingHom E) '' SZ)
  have hzero : MvPolynomial.zeroLocus E IE = {x | ∃ g ∈ P, matPt g = x} := by
    ext x
    change (∀ f ∈ IE, aeval x f = 0) ↔ ∃ g ∈ P, matPt g = x
    constructor
    · intro hx
      have hunit : ∀ s ∈ unitEqsZ n, eval₂ (Int.castRingHom E) x s = 0 := fun s hs => by
        have h := hx _ (Ideal.subset_span ⟨s, Or.inr hs, rfl⟩)
        simpa [aeval_def, eval₂_id, eval_map] using h
      obtain ⟨g, rfl⟩ := (mem_unitEqsZ_iff x).mp hunit
      refine ⟨g, (hP g).mpr fun s hs => ?_, rfl⟩
      have h := hx _ (Ideal.subset_span ⟨s, Or.inl hs, rfl⟩)
      simpa [aeval_def, eval₂_id, eval_map] using h
    · rintro ⟨g, hg, rfl⟩ f hf
      refine Submodule.span_induction (fun r hr => ?_) (by simp)
        (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun r a _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero]) hf
      rcases hr with ⟨s, hs | hs, rfl⟩
      · simpa [aeval_def, eval₂_id, eval_map] using (hP g).mp hg s hs
      · simpa [aeval_def, eval₂_id, eval_map] using (mem_unitEqsZ_iff (matPt g)).mpr ⟨g, rfl⟩ s hs
  have hrad : MvPolynomial.map incl Q ∈ IE.radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := E) IE, hzero]
    rintro _ ⟨g, hg, rfl⟩
    simpa [aeval_def, eval₂_id, eval_map] using hQ g hg
  obtain ⟨N, hN⟩ := hrad
  have hN_OL : Q ^ N ∈ Ideal.span (MvPolynomial.map (Int.castRingHom OL) '' SZ) :=
    mem_span_int_of_mem_span_int_field (p := p) incl hinj SZ (Q ^ N) (by rw [map_pow]; exact hN)
  have hkill : ∀ f ∈ Ideal.span (MvPolynomial.map (Int.castRingHom OL) '' SZ),
      eval₂ ξ (matPt y) f = 0 := fun f hf => by
    refine Submodule.span_induction (fun r hr => ?_) (by simp)
      (fun a b _ _ ha hb => by rw [eval₂_add, ha, hb, add_zero])
      (fun r a _ ha => by rw [smul_eq_mul, eval₂_mul, ha, mul_zero]) hf
    rcases hr with ⟨s, hs | hs, rfl⟩
    · rw [eval₂_map, show ξ.comp (Int.castRingHom OL) = Int.castRingHom T from RingHom.ext_int _ _]
      exact hy s hs
    · rw [eval₂_map, show ξ.comp (Int.castRingHom OL) = Int.castRingHom T from RingHom.ext_int _ _]
      exact (mem_unitEqsZ_iff (matPt y)).mpr ⟨y, rfl⟩ s hs
  exact eq_zero_of_pow_eq_zero ((eval₂_pow _ _).symm.trans (hkill _ hN_OL))

/-- Two-variable version of `eval₂_eq_zero_of_vanish_P` for `P × P`. -/
lemma eval₂_eq_zero_of_vanish_PP {p n : ℕ} [Fact p.Prime] {OL E : Type}
    [CommRing OL] [CharP OL p] [Field E] [IsAlgClosed E] [CharP E p]
    (incl : OL →+* E) (hinj : Function.Injective incl)
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (P : Subgroup (Matrix (Fin n) (Fin n) E)ˣ)
    (hP : ∀ g, g ∈ P ↔ ∀ s ∈ S, eval₂ (Int.castRingHom E) (matPt g) s = 0)
    (Q : MvPolynomial ((Bool × Fin n × Fin n) ⊕ (Bool × Fin n × Fin n)) OL)
    (hQ : ∀ g ∈ P, ∀ h ∈ P, eval₂ incl (Sum.elim (matPt g) (matPt h)) Q = 0)
    {T : Type} [Field T] (ξ : OL →+* T) (y w : (Matrix (Fin n) (Fin n) T)ˣ)
    (hy : ∀ s ∈ S, eval₂ (Int.castRingHom T) (matPt y) s = 0)
    (hw : ∀ s ∈ S, eval₂ (Int.castRingHom T) (matPt w) s = 0) :
    eval₂ ξ (Sum.elim (matPt y) (matPt w)) Q = 0 := by
  let SZ : Set (MvPolynomial ((Bool × Fin n × Fin n) ⊕ (Bool × Fin n × Fin n)) ℤ) :=
    (rename Sum.inl '' (S ∪ unitEqsZ n)) ∪ (rename Sum.inr '' (S ∪ unitEqsZ n))
  let IE : Ideal (MvPolynomial ((Bool × Fin n × Fin n) ⊕ (Bool × Fin n × Fin n)) E) :=
    Ideal.span (MvPolynomial.map (Int.castRingHom E) '' SZ)
  have hzero : MvPolynomial.zeroLocus E IE =
      {x | ∃ g ∈ P, ∃ h ∈ P, Sum.elim (matPt g) (matPt h) = x} := by
    ext x
    change (∀ f ∈ IE, aeval x f = 0) ↔ ∃ g ∈ P, ∃ h ∈ P, Sum.elim (matPt g) (matPt h) = x
    constructor
    · intro hx
      have hunitL : ∀ s ∈ unitEqsZ n, eval₂ (Int.castRingHom E) (x ∘ Sum.inl) s = 0 := fun s hs => by
        have h := hx _ (Ideal.subset_span ⟨rename Sum.inl s, Or.inl ⟨s, Or.inr hs, rfl⟩, rfl⟩)
        simpa [aeval_def, eval₂_id, eval_map, map_rename, eval₂_rename] using h
      have hunitR : ∀ s ∈ unitEqsZ n, eval₂ (Int.castRingHom E) (x ∘ Sum.inr) s = 0 := fun s hs => by
        have h := hx _ (Ideal.subset_span ⟨rename Sum.inr s, Or.inr ⟨s, Or.inr hs, rfl⟩, rfl⟩)
        simpa [aeval_def, eval₂_id, eval_map, map_rename, eval₂_rename] using h
      obtain ⟨g, hg_eq⟩ := (mem_unitEqsZ_iff (x ∘ Sum.inl)).mp hunitL
      obtain ⟨h, hh_eq⟩ := (mem_unitEqsZ_iff (x ∘ Sum.inr)).mp hunitR
      refine ⟨g, (hP g).mpr fun s hs => ?_, h, (hP h).mpr fun s hs => ?_, ?_⟩
      · have h0 := hx _ (Ideal.subset_span ⟨rename Sum.inl s, Or.inl ⟨s, Or.inl hs, rfl⟩, rfl⟩)
        simpa [aeval_def, eval₂_id, eval_map, map_rename, eval₂_rename, hg_eq] using h0
      · have h0 := hx _ (Ideal.subset_span ⟨rename Sum.inr s, Or.inr ⟨s, Or.inl hs, rfl⟩, rfl⟩)
        simpa [aeval_def, eval₂_id, eval_map, map_rename, eval₂_rename, hh_eq] using h0
      · funext z; cases z with
        | inl i => exact congrFun hg_eq i
        | inr i => exact congrFun hh_eq i
    · rintro ⟨g, hg, h, hh, rfl⟩ f hf
      refine Submodule.span_induction (fun r hr => ?_) (by simp)
        (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun r a _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero]) hf
      rcases hr with ⟨_, h1 | h2, rfl⟩
      · rcases h1 with ⟨s, hs | hs, rfl⟩
        · simpa [aeval_def, eval₂_id, eval_map, map_rename, eval₂_rename, Function.comp_def] using (hP g).mp hg s hs
        · simpa [aeval_def, eval₂_id, eval_map, map_rename, eval₂_rename, Function.comp_def] using (mem_unitEqsZ_iff (matPt g)).mpr ⟨g, rfl⟩ s hs
      · rcases h2 with ⟨s, hs | hs, rfl⟩
        · simpa [aeval_def, eval₂_id, eval_map, map_rename, eval₂_rename, Function.comp_def] using (hP h).mp hh s hs
        · simpa [aeval_def, eval₂_id, eval_map, map_rename, eval₂_rename, Function.comp_def] using (mem_unitEqsZ_iff (matPt h)).mpr ⟨h, rfl⟩ s hs
  have hrad : MvPolynomial.map incl Q ∈ IE.radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := E) IE, hzero]
    rintro _ ⟨g, hg, h, hh, rfl⟩
    simpa [aeval_def, eval₂_id, eval_map] using hQ g hg h hh
  obtain ⟨N, hN⟩ := hrad
  have hN_OL : Q ^ N ∈ Ideal.span (MvPolynomial.map (Int.castRingHom OL) '' SZ) :=
    mem_span_int_of_mem_span_int_field (p := p) incl hinj SZ (Q ^ N) (by rw [map_pow]; exact hN)
  have hkill : ∀ f ∈ Ideal.span (MvPolynomial.map (Int.castRingHom OL) '' SZ),
      eval₂ ξ (Sum.elim (matPt y) (matPt w)) f = 0 := fun f hf => by
    refine Submodule.span_induction (fun r hr => ?_) (by simp)
      (fun a b _ _ ha hb => by rw [eval₂_add, ha, hb, add_zero])
      (fun r a _ ha => by rw [smul_eq_mul, eval₂_mul, ha, mul_zero]) hf
    rcases hr with ⟨_, h1 | h2, rfl⟩
    · rcases h1 with ⟨s, hs | hs, rfl⟩
      · rw [eval₂_map, show ξ.comp (Int.castRingHom OL) = Int.castRingHom T from RingHom.ext_int _ _, eval₂_rename]
        exact hy s hs
      · rw [eval₂_map, show ξ.comp (Int.castRingHom OL) = Int.castRingHom T from RingHom.ext_int _ _, eval₂_rename]
        exact (mem_unitEqsZ_iff (matPt y)).mpr ⟨y, rfl⟩ s hs
    · rcases h2 with ⟨s, hs | hs, rfl⟩
      · rw [eval₂_map, show ξ.comp (Int.castRingHom OL) = Int.castRingHom T from RingHom.ext_int _ _, eval₂_rename]
        exact hw s hs
      · rw [eval₂_map, show ξ.comp (Int.castRingHom OL) = Int.castRingHom T from RingHom.ext_int _ _, eval₂_rename]
        exact (mem_unitEqsZ_iff (matPt w)).mpr ⟨w, rfl⟩ s hs
  exact eq_zero_of_pow_eq_zero ((eval₂_pow _ _).symm.trans (hkill _ hN_OL))

/-- Expand any `R : MvPolynomial (σ ⊕ τ) O` as a finite sum `∑ ν ∈ S, rename inl (c ν) * rename inr (monomial ν 1)`. -/
private lemma split_vars_sum {O σ τ : Type} [CommRing O] (R : MvPolynomial (σ ⊕ τ) O) :
    ∃ (S : Finset (τ →₀ ℕ)) (c : (τ →₀ ℕ) → MvPolynomial σ O),
      R = ∑ ν ∈ S, rename Sum.inl (c ν) * rename Sum.inr (monomial ν 1) := by
  classical
  refine MvPolynomial.induction_on' R (fun μ a => ?_) (fun R₁ R₂ h₁ h₂ => ?_)
  · let μL : σ →₀ ℕ := μ.comapDomain Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)
    let μR : τ →₀ ℕ := μ.comapDomain Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)
    have hμ : μL.mapDomain Sum.inl + μR.mapDomain Sum.inr = μ := by
      ext z; cases z with
      | inl i =>
        rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective μL i,
          Finsupp.mapDomain_of_notMem_range μR (Sum.inl i) (by rintro ⟨j, h⟩; cases h), add_zero]
        exact Finsupp.comapDomain_apply _ _ _ i
      | inr j =>
        rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective μR j,
          Finsupp.mapDomain_of_notMem_range μL (Sum.inr j) (by rintro ⟨i, h⟩; cases h), zero_add]
        exact Finsupp.comapDomain_apply _ _ _ j
    refine ⟨{μR}, fun _ => monomial μL a, ?_⟩
    rw [Finset.sum_singleton, rename_monomial, rename_monomial, monomial_mul, mul_one, hμ]
  · obtain ⟨S₁, c₁, hR₁⟩ := h₁
    obtain ⟨S₂, c₂, hR₂⟩ := h₂
    let f₁ : (τ →₀ ℕ) → MvPolynomial σ O := fun ν => if ν ∈ S₁ then c₁ ν else 0
    let f₂ : (τ →₀ ℕ) → MvPolynomial σ O := fun ν => if ν ∈ S₂ then c₂ ν else 0
    refine ⟨S₁ ∪ S₂, fun ν => f₁ ν + f₂ ν, ?_⟩
    rw [hR₁, hR₂]
    have hs₁ : ∑ ν ∈ S₁, rename Sum.inl (c₁ ν) * rename Sum.inr (monomial ν 1) =
        ∑ ν ∈ S₁ ∪ S₂, rename Sum.inl (f₁ ν) * rename Sum.inr (monomial ν 1) := by
      rw [← Finset.sum_subset Finset.subset_union_left (fun ν _ hν => by simp [f₁, hν])]
      exact Finset.sum_congr rfl fun ν hν => by simp [f₁, hν]
    have hs₂ : ∑ ν ∈ S₂, rename Sum.inl (c₂ ν) * rename Sum.inr (monomial ν 1) =
        ∑ ν ∈ S₁ ∪ S₂, rename Sum.inl (f₂ ν) * rename Sum.inr (monomial ν 1) := by
      rw [← Finset.sum_subset Finset.subset_union_right (fun ν _ hν => by simp [f₂, hν])]
      exact Finset.sum_congr rfl fun ν hν => by simp [f₂, hν]
    rw [hs₁, hs₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ν _ => by rw [map_add, add_mul]

/-- Subring closure of `MvPolynomial.eval₂`. -/
lemma eval₂_mem_subring {R S σ : Type} [CommRing R] [CommRing S] (T : Subring S)
    (φ : R →+* S) (x : σ → S) (hφ : ∀ r : R, φ r ∈ T) (hx : ∀ i : σ, x i ∈ T)
    (p : MvPolynomial σ R) : eval₂ φ x p ∈ T := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [eval₂_C]; exact hφ r
  | add p₁ p₂ h₁ h₂ => rw [eval₂_add]; exact T.add_mem h₁ h₂
  | mul_X p₁ i h₁ => rw [eval₂_mul, eval₂_X]; exact T.mul_mem h₁ (hx i)

/-- Two-variable vanishing descent over a DVR `O` with `π * f ∈ J → f ∈ J`:
any `R : MvPolynomial (Z m ⊕ Z m) O` vanishing on `ρ(H) × ρ(H)` lies in `map inl J ⊔ map inr J`. -/
lemma mem_sup_J_of_vanish_HH {D : Type} [Field D] {O : Subring D}
    [IsDiscreteValuationRing O] {π : O} (hπ_ne : (π : D) ≠ 0)
    (hval : ∀ x : D, x ≠ 0 → ∃ k0 : ℕ, π.val ^ k0 * x ∈ O)
    {m : ℕ} {H : Type} (embD : H → Bool × Fin m × Fin m → D)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) O))
    (hJ_iff : ∀ f, f ∈ J ↔ ∀ x : H, eval₂ O.subtype (embD x) f = 0)
    (R : MvPolynomial ((Bool × Fin m × Fin m) ⊕ (Bool × Fin m × Fin m)) O)
    (hR : ∀ x z : H, eval₂ O.subtype (Sum.elim (embD x) (embD z)) R = 0) :
    R ∈ Ideal.map (rename Sum.inl) J ⊔ Ideal.map (rename Sum.inr) J := by
  classical
  let Zm := Bool × Fin m × Fin m
  obtain ⟨S_supp, S_c, hR_split⟩ := split_vars_sum R
  let Qmod := MvPolynomial Zm O ⧸ J
  have hsmul_mk : ∀ (a : O) (f : MvPolynomial Zm O), a • Ideal.Quotient.mk J f = Ideal.Quotient.mk J (C a * f) :=
    fun a f => by rw [show a • Ideal.Quotient.mk J f = Ideal.Quotient.mk J (a • f) from rfl, smul_eq_C_mul]
  have htf : ∀ (a : O) (q : Qmod), a ≠ 0 → a • q = 0 → q = 0 := by
    intro a q ha h0
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [hsmul_mk, Ideal.Quotient.eq_zero_iff_mem] at h0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine (hJ_iff f).mpr fun x => ?_
    have hx := (hJ_iff _).mp h0 x
    rw [eval₂_mul, eval₂_C] at hx
    exact (mul_eq_zero.mp hx).resolve_left (fun h => ha (Subtype.ext h))
  let W : Submodule O Qmod :=
    Submodule.span O ((S_supp.image fun ν => Ideal.Quotient.mk J (S_c ν) : Finset Qmod) : Set Qmod)
  haveI : Module.Finite O W := Module.Finite.span_of_finite O (Finset.finite_toSet _)
  haveI : Module.IsTorsionFree O W :=
    ⟨fun a ha w₁ w₂ h => by
      have h0 : a • (w₁ - w₂) = 0 := by rw [smul_sub, sub_eq_zero]; exact h
      have hval : (w₁ - w₂).val = 0 := htf a (w₁ - w₂).val (by
        intro hz; exact one_ne_zero (ha.left (by rw [hz, zero_mul, zero_mul] : a * 1 = a * 0)))
        (congrArg Subtype.val h0)
      exact sub_eq_zero.mp (Subtype.ext hval)⟩
  let b := Module.Free.chooseBasis O W
  haveI : Finite (Module.Free.ChooseBasisIndex O W) := Module.Finite.finite_basis b
  letI : Fintype (Module.Free.ChooseBasisIndex O W) := Fintype.ofFinite _
  let ι := Module.Free.ChooseBasisIndex O W
  choose P hP using fun i : ι => Ideal.Quotient.mk_surjective (b i).val
  have hcoeff_mem : ∀ ν ∈ S_supp, Ideal.Quotient.mk J (S_c ν) ∈ W := fun ν hν =>
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hν))
  let a_coord : (Zm →₀ ℕ) → ι → O := fun ν i =>
    if hν : ν ∈ S_supp then b.repr ⟨Ideal.Quotient.mk J (S_c ν), hcoeff_mem ν hν⟩ i else 0
  have hdiff_mem : ∀ ν ∈ S_supp,
      S_c ν - ∑ i : ι, C (a_coord ν i) * P i ∈ J := fun ν hν => by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, sub_eq_zero]
    have hrep := b.sum_repr ⟨Ideal.Quotient.mk J (S_c ν), hcoeff_mem ν hν⟩
    have hval := congrArg Subtype.val hrep.symm
    rw [Submodule.coe_sum] at hval
    refine hval.trans (Finset.sum_congr rfl fun i _ => ?_)
    have ha_eq : a_coord ν i = b.repr ⟨Ideal.Quotient.mk J (S_c ν), hcoeff_mem ν hν⟩ i := by
      dsimp only [a_coord]; rw [dite_eq_left hν]
    rw [ha_eq]
    change b.repr _ i • (b i).val = _
    rw [← hP i, hsmul_mk]
  let Q_t : ι → MvPolynomial Zm O := fun i => ∑ ν ∈ S_supp, monomial ν (a_coord ν i)
  have hR_eq : R = (∑ ν ∈ S_supp,
        rename Sum.inl (S_c ν - ∑ i : ι, C (a_coord ν i) * P i) * rename Sum.inr (monomial ν 1)) +
      ∑ i : ι, rename Sum.inl (P i) * rename Sum.inr (Q_t i) := by
    have hswap : ∑ ν ∈ S_supp, ∑ i : ι, rename Sum.inl (C (a_coord ν i) * P i) * rename Sum.inr (monomial ν 1) =
        ∑ i : ι, rename Sum.inl (P i) * rename Sum.inr (Q_t i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [Q_t]; rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      have hmn : monomial ν (a_coord ν i) = C (a_coord ν i) * monomial ν (1 : O) := by
        rw [C_mul_monomial, mul_one]
      rw [hmn, map_mul, map_mul, rename_C, rename_C]
      ring
    rw [hR_split, ← hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_sub, map_sum, sub_mul, Finset.sum_mul, sub_add_cancel]
  have hQ_mem : ∀ i : ι, Q_t i ∈ J := by
    have hall : ∀ z : H, ∀ i : ι, eval₂ O.subtype (embD z) (Q_t i) = 0 := fun z => by
      have hsum_x : ∀ x : H, ∑ i : ι, eval₂ O.subtype (embD z) (Q_t i) * eval₂ O.subtype (embD x) (P i) = 0 := fun x => by
        have h0 := hR x z
        rw [hR_eq, eval₂_add, eval₂_sum, eval₂_sum] at h0
        have h1 : ∑ ν ∈ S_supp,
            eval₂ O.subtype (Sum.elim (embD x) (embD z))
              (rename Sum.inl (S_c ν - ∑ i : ι, C (a_coord ν i) * P i) * rename Sum.inr (monomial ν 1)) = 0 :=
          Finset.sum_eq_zero fun ν hν => by
            rw [eval₂_mul, eval₂_rename, show Sum.elim (embD x) (embD z) ∘ Sum.inl = embD x from rfl,
              (hJ_iff _).mp (hdiff_mem ν hν) x, zero_mul]
        rw [h1, zero_add] at h0
        convert h0 using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [eval₂_mul, eval₂_rename, eval₂_rename, mul_comm]; rfl
      choose k_z hk_z using fun i : ι =>
        if hz0 : eval₂ O.subtype (embD z) (Q_t i) = 0 then ⟨0, by simp [hz0]⟩
        else hval _ hz0
      let K0 : ℕ := Finset.univ.sup k_z
      have hmem_O : ∀ i : ι, π.val ^ K0 * eval₂ O.subtype (embD z) (Q_t i) ∈ O := fun i => by
        have hle : k_z i ≤ K0 := Finset.le_sup (Finset.mem_univ i)
        rw [show π.val ^ K0 * eval₂ O.subtype (embD z) (Q_t i) =
            π.val ^ (K0 - k_z i) * (π.val ^ k_z i * eval₂ O.subtype (embD z) (Q_t i)) by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]]
        exact O.mul_mem (O.pow_mem π.2 _) (hk_z i)
      let cO : ι → O := fun i => ⟨_, hmem_O i⟩
      have hlin_mem : ∑ i : ι, C (cO i) * P i ∈ J := (hJ_iff _).mpr fun x => by
        rw [eval₂_sum]
        have := congrArg (π.val ^ K0 * ·) (hsum_x x)
        rw [mul_zero, Finset.mul_sum] at this
        convert this using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [eval₂_mul, eval₂_C]; change (π.val ^ K0 * eval₂ O.subtype (embD z) (Q_t i)) * _ = _; ring
      have hlin_0 : ∑ i : ι, cO i • b i = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum, show ∑ i : ι, (cO i • b i).val = Ideal.Quotient.mk J (∑ i : ι, C (cO i) * P i) by
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ => by
            change cO i • (b i).val = _
            rw [← hP i, hsmul_mk]]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hlin_mem
      have hcO_0 : ∀ i : ι, cO i = 0 :=
        Fintype.linearIndependent_iff.mp b.linearIndependent cO hlin_0
      intro i
      have h1 : π.val ^ K0 * eval₂ O.subtype (embD z) (Q_t i) = 0 := congrArg Subtype.val (hcO_0 i)
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero K0 hπ_ne)
    exact fun i => (hJ_iff _).mpr fun z => hall z i
  rw [hR_eq]
  refine Ideal.add_mem _ (Ideal.sum_mem _ fun ν hν => Ideal.mul_mem_right _ _ ?_)
    (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ ?_)
  · exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (hdiff_mem ν hν))
  · exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (hQ_mem i))

/-- Standalone two-variable `J_OL` vanishing descent so the entry theorem runs well under 200k hb. -/
private lemma eval₂_pair_kill_OL
    {D L E : Type} [Field D] [Field L] [Field E]
    (i_D_L : D →+* L) (i_L_E : L →+* E) (hi_L_E : Function.Injective i_L_E)
    (OE : ValuationSubring E)
    (O : Subring D) (hO_eq : ∀ x : D, x ∈ O ↔ i_L_E (i_D_L x) ∈ OE)
    (OL : Subring L) (hOL_eq : ∀ x : L, x ∈ OL ↔ i_L_E x ∈ OE)
    [IsDiscreteValuationRing O] {π : O} (hπ_ne : (π : D) ≠ 0)
    (hval_D : ∀ x : D, x ≠ 0 → ∃ k0 : ℕ, π.val ^ k0 * x ∈ O)
    (j : O →+* OL) (hj_val : ∀ x : O, (j x).1 = i_D_L x.1)
    {ι_b : Type} [Fintype ι_b] (b_OL : ι_b → OL)
    (hb_coord : ∀ x : L, ∃ c : ι_b → D,
      i_L_E x = ∑ i : ι_b, i_L_E (i_D_L (c i)) * i_L_E (b_OL i).1 ∧
      (i_L_E x ∈ OE ↔ ∀ i : ι_b, i_L_E (i_D_L (c i)) ∈ OE))
    (hb_li : ∀ c : ι_b → D, ∑ i : ι_b, i_L_E (i_D_L (c i)) * i_L_E (b_OL i).1 = 0 → ∀ i, c i = 0)
    {m : ℕ} {H : Type} (embD : H → Bool × Fin m × Fin m → D)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) O))
    (hJ_iff : ∀ f, f ∈ J ↔ ∀ x : H, eval₂ O.subtype (embD x) f = 0)
    {T : Type} [Field T] (ξ : OL →+* T)
    (px pz : Bool × Fin m × Fin m → T)
    (hx : ∀ p ∈ J, eval₂ (ξ.comp j) px p = 0)
    (hz : ∀ p ∈ J, eval₂ (ξ.comp j) pz p = 0)
    (Q : MvPolynomial ((Bool × Fin m × Fin m) ⊕ (Bool × Fin m × Fin m)) OL)
    (hQ : ∀ x z : H, eval₂ (i_L_E.comp OL.subtype)
      (Sum.elim (fun i => i_L_E (i_D_L (embD x i))) (fun i => i_L_E (i_D_L (embD z i)))) Q = 0) :
    eval₂ ξ (Sum.elim px pz) Q = 0 := by
  classical
  let incl := i_L_E.comp OL.subtype
  have hOL_c : ∀ c : OL, ∃ cf : ι_b → O, c = ∑ i : ι_b, j (cf i) * b_OL i := fun c => by
    obtain ⟨cf, hcf_eq, hcf_mem⟩ := hb_coord c.1
    have hm : ∀ i, cf i ∈ O := fun i => (hO_eq (cf i)).mpr ((hcf_mem.mp ((hOL_eq c.1).mp c.2)) i)
    refine ⟨fun i => ⟨cf i, hm i⟩, Subtype.ext (hi_L_E ?_)⟩
    rw [hcf_eq, show (∑ i : ι_b, j ⟨cf i, hm i⟩ * b_OL i).1 =
      ∑ i : ι_b, (j ⟨cf i, hm i⟩).1 * (b_OL i).1 from map_sum OL.subtype _ _, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hj_val]
  choose cf hcf using hOL_c
  let R_i : ι_b → MvPolynomial ((Bool × Fin m × Fin m) ⊕ (Bool × Fin m × Fin m)) O := fun i =>
    ∑ μ ∈ Q.support, monomial μ (cf (Q.coeff μ) i)
  have hQ_eq : Q = ∑ i : ι_b, C (b_OL i) * MvPolynomial.map j (R_i i) := by
    ext μ; rw [coeff_sum]
    have hRHS : ∑ i : ι_b, (C (b_OL i) * MvPolynomial.map j (R_i i)).coeff μ =
        ∑ i : ι_b, j (cf (Q.coeff μ) i) * b_OL i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_C_mul, coeff_map]
      have hc : (R_i i).coeff μ = cf (Q.coeff μ) i := by
        dsimp only [R_i]; rw [coeff_sum]
        by_cases hμ : μ ∈ Q.support
        · rw [Finset.sum_eq_single μ (fun ν _ hne => by simp [coeff_monomial, hne])
            (fun hm => (hm hμ).elim), coeff_monomial, ite_eq_left rfl]
        · rw [Finset.sum_eq_zero fun ν hν => by simp [coeff_monomial, show ν ≠ μ from fun h => hμ (h ▸ hν)]]
          have h0 : Q.coeff μ = 0 := notMem_support_iff.mp hμ
          rw [h0]
          have hsum0 := congrArg (fun u : OL => i_L_E u.1) (hcf 0).symm
          rw [show (0 : OL).1 = 0 from rfl, map_zero,
            show i_L_E (∑ k : ι_b, j (cf 0 k) * b_OL k).1 =
              ∑ k : ι_b, i_L_E (i_D_L (cf 0 k).1) * i_L_E (b_OL k).1 from by
              rw [show (∑ k : ι_b, j (cf 0 k) * b_OL k).1 = ∑ k : ι_b, (j (cf 0 k)).1 * (b_OL k).1 from
                map_sum OL.subtype _ _, map_sum]
              exact Finset.sum_congr rfl fun k _ => by rw [map_mul, hj_val]] at hsum0
          exact (Subtype.ext (hb_li (fun k => (cf 0 k).1) hsum0 i)).symm
      rw [hc, mul_comm]
    rw [hRHS, ← hcf (Q.coeff μ)]
  have hR_van : ∀ i : ι_b, ∀ x' z' : H,
      eval₂ O.subtype (Sum.elim (embD x') (embD z')) (R_i i) = 0 := fun i x' z' => by
    have h0 := hQ x' z'
    rw [hQ_eq, eval₂_sum] at h0
    have hsum : ∑ k : ι_b, i_L_E (i_D_L (eval₂ O.subtype (Sum.elim (embD x') (embD z')) (R_i k))) *
        i_L_E (b_OL k).1 = 0 := by
      refine (Finset.sum_congr rfl fun k _ => ?_).trans h0
      rw [eval₂_mul, eval₂_C, eval₂_map, mul_comm]
      congr 1
      have hm : (i_L_E.comp OL.subtype).comp j = i_L_E.comp (i_D_L.comp O.subtype) :=
        RingHom.ext fun a => by change i_L_E (j a).1 = _; rw [hj_val]; rfl
      rw [hm]
      have hhom := MvPolynomial.hom_eval₂ (R_i k) O.subtype (i_L_E.comp i_D_L) (Sum.elim (embD x') (embD z'))
      refine hhom.trans ?_
      congr 1; funext u; cases u <;> rfl
    exact hb_li (fun k => eval₂ O.subtype (Sum.elim (embD x') (embD z')) (R_i k)) hsum i
  rw [hQ_eq, eval₂_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [eval₂_mul, eval₂_C, eval₂_map]
  have hmem := mem_sup_J_of_vanish_HH (O := O) (π := π) hπ_ne hval_D embD J hJ_iff (R_i i) (hR_van i)
  have hkill : ∀ w0 ∈ Ideal.map (rename Sum.inl) J ⊔ Ideal.map (rename Sum.inr) J,
      eval₂ (ξ.comp j) (Sum.elim px pz) w0 = 0 := fun w0 hw0 => by
    obtain ⟨u, hu, w1, hw1, hsum⟩ := Submodule.mem_sup.mp hw0
    rw [← hsum, eval₂_add]
    have hu0 : eval₂ (ξ.comp j) (Sum.elim px pz) u = 0 :=
      Submodule.span_induction (fun r ⟨r0, hr0, hre⟩ => by
        rw [← hre, eval₂_rename]; exact hx r0 hr0) (by simp)
        (fun a b _ _ ha hb => by rw [eval₂_add, ha, hb, add_zero])
        (fun r a _ ha => by rw [smul_eq_mul, eval₂_mul, ha, mul_zero]) hu
    have hw0' : eval₂ (ξ.comp j) (Sum.elim px pz) w1 = 0 :=
      Submodule.span_induction (fun r ⟨r0, hr0, hre⟩ => by
        rw [← hre, eval₂_rename]; exact hz r0 hr0) (by simp)
        (fun a b _ _ ha hb => by rw [eval₂_add, ha, hb, add_zero])
        (fun r a _ ha => by rw [smul_eq_mul, eval₂_mul, ha, mul_zero]) hw1
    rw [hu0, hw0', add_zero]
  rw [hkill _ hmem, mul_zero]

private lemma dvr_assoc_facts_d3
    {E Γ₀ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ₀] [Valued E Γ₀]
    {D : Subfield E} (O : Subring D)
    (hO_eq : ∀ x : D, x ∈ O ↔ Valued.v (R := E) x.val ≤ 1)
    [IsDiscreteValuationRing O]
    (π π₀ : O) (hπ_irr : Irreducible π) (hπ₀_irr : Irreducible π₀)
    (hπ₀_lt : Valued.v (R := E) π₀.val.val < 1)
    (hval_D0 : ∀ x : D, x.val ≠ 0 → ∃ k0 : ℤ, Valued.v x.val = Valued.v π₀.val.val ^ k0)
    (hcof0 : ∀ γ : (Valued.v (R := E)).ValueGroup₀, 0 < γ → ∃ k0 : ℕ, Valued.v.restrict π₀.val.val ^ k0 < γ) :
    π.val.val ≠ 0 ∧
    Valued.v (R := E) π.val.val < 1 ∧
    (∀ x : D, x.val ≠ 0 → ∃ k0 : ℤ, Valued.v x.val = Valued.v π.val.val ^ k0) ∧
    (∀ x : D, x ≠ 0 → ∃ k0 : ℕ, (⟨π.val.val, π.val.2⟩ : D) ^ k0 * x ∈ O) ∧
    (∀ γ : (Valued.v (R := E)).ValueGroup₀, 0 < γ → ∃ k0 : ℕ, Valued.v.restrict π.val.val ^ k0 < γ) := by
  have hπ_assoc : Associated π π₀ :=
    IsDiscreteValuationRing.associated_of_irreducible O hπ_irr hπ₀_irr
  have hπ_ne : π.val.val ≠ 0 := fun h0 => hπ_irr.ne_zero (Subtype.ext (Subtype.ext h0))
  have hv_π_eq : Valued.v (R := E) π.val.val = Valued.v (R := E) π₀.val.val := by
    obtain ⟨u, hu⟩ := hπ_assoc
    have h1 : π₀.val.val = π.val.val * u.val.val.val := congrArg (fun z : O => z.val.val) hu.symm
    have h2 : Valued.v (R := E) u.val.val.val = 1 := by
      have hmul : Valued.v (R := E) (u.val.val.val * u.inv.val.val) = 1 := by
        rw [show u.val.val.val * u.inv.val.val = 1 from congrArg (fun z : O => z.val.val) u.mul_inv, map_one]
      rw [map_mul] at hmul
      exact le_antisymm ((hO_eq u.val.val).mp u.val.2) (by
        by_contra hlt; push Not at hlt
        exact ne_of_lt ((mul_le_mul' le_rfl ((hO_eq u.inv.val).mp u.inv.2)).trans_lt (by simpa using hlt)) hmul)
    rw [h1, map_mul, h2, mul_one]
  have hπ_lt : Valued.v (R := E) π.val.val < 1 := hv_π_eq ▸ hπ₀_lt
  have hval_D_int : ∀ x : D, x.val ≠ 0 → ∃ k0 : ℤ, Valued.v x.val = Valued.v π.val.val ^ k0 :=
    fun x hx => by obtain ⟨k0, hk0⟩ := hval_D0 x hx; exact ⟨k0, hv_π_eq ▸ hk0⟩
  have hval_D_nat : ∀ x : D, x ≠ 0 → ∃ k0 : ℕ, (⟨π.val.val, π.val.2⟩ : D) ^ k0 * x ∈ O := fun x hx => by
    obtain ⟨k0, hk0⟩ := hval_D_int x (fun h0 => hx (Subtype.ext h0))
    by_cases hpos : 0 ≤ k0
    · refine ⟨0, (hO_eq _).mpr ?_⟩; simp only [pow_zero, one_mul]
      rw [hk0, ← Int.toNat_of_nonneg hpos, zpow_natCast]
      exact pow_le_one₀ zero_le hπ_lt.le
    · refine ⟨(-k0).toNat, (hO_eq _).mpr ?_⟩
      change Valued.v (R := E) (π.val.val ^ (-k0).toNat * x.val) ≤ 1
      rw [map_mul, map_pow, hk0, ← zpow_natCast, Int.toNat_of_nonneg (by omega),
        ← zpow_add₀ ((Valuation.ne_zero_iff (Valued.v (R := E))).mpr hπ_ne)]
      simp
  have hcof : ∀ γ : (Valued.v (R := E)).ValueGroup₀, 0 < γ → ∃ k0 : ℕ, Valued.v.restrict π.val.val ^ k0 < γ :=
    fun γ hγ => by
      obtain ⟨k0, hk0⟩ := hcof0 γ hγ
      obtain ⟨u, hu⟩ := hπ_assoc
      have h1 : π₀.val.val = π.val.val * u.val.val.val := congrArg (fun z : O => z.val.val) hu.symm
      have hu1 : Valued.v.restrict u.val.val.val = 1 := by
        have hmul : Valued.v.restrict (u.val.val.val * u.inv.val.val) = 1 := by
          rw [show u.val.val.val * u.inv.val.val = 1 from congrArg (fun z : O => z.val.val) u.mul_inv, map_one]
        rw [map_mul] at hmul
        have hle1 : Valued.v.restrict u.val.val.val ≤ 1 := (Valued.v.restrict_le_one_iff).mpr ((hO_eq u.val.val).mp u.val.2)
        have hle2 : Valued.v.restrict u.inv.val.val ≤ 1 := (Valued.v.restrict_le_one_iff).mpr ((hO_eq u.inv.val).mp u.inv.2)
        exact le_antisymm hle1 (by
          by_contra hlt; push Not at hlt
          exact ne_of_lt ((mul_le_mul' le_rfl hle2).trans_lt (by simpa using hlt)) hmul)
      have hres : Valued.v.restrict π₀.val.val = Valued.v.restrict π.val.val := by
        rw [h1, map_mul, hu1, mul_one]
      exact ⟨k0, hres ▸ hk0⟩
  exact ⟨hπ_ne, hπ_lt, hval_D_int, hval_D_nat, hcof⟩

private lemma prove_graph_d3
    {p n m : ℕ} [Fact p.Prime] {E D : Type} [Field E] [IsAlgClosed E] [CharP E p] [Field D]
    (i_D_E : D →+* E) (O : Subring D) (OL : Type) [CommRing OL] [CharP OL p]
    (inclL : OL →+* E) (hinclL_inj : Function.Injective inclL) (j : O →+* OL)
    (hj_eq : ∀ r : O, inclL (j r) = i_D_E r.val)
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (P : Subgroup (Matrix (Fin n) (Fin n) E)ˣ)
    (hP : ∀ g, g ∈ P ↔ ∀ s ∈ S, eval₂ (Int.castRingHom E) (matPt g) s = 0)
    {H : Type} [Group H] (sub : ∀ x : H, (Matrix (Fin n) (Fin n) E)ˣ) (hsub : ∀ x : H, sub x ∈ P)
    (hsub_mul : ∀ x z : H, sub (x * z) = sub x * sub z) (hsub_inv : ∀ x : H, sub x⁻¹ = (sub x)⁻¹)
    (hsub_one : sub 1 = 1)
    (ρ : H →* (Matrix (Fin m) (Fin m) D)ˣ)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) O))
    (hJ_iff : ∀ p0, p0 ∈ J ↔ ∀ x : H, eval₂ O.subtype (matPt (ρ x)) p0 = 0)
    (a : (Matrix (Fin n) (Fin n) E)ˣ) (ha_mem_P : a ∈ P)
    (f : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin m × Fin m) OL)
    (h : Bool × Fin m × Fin m → MvPolynomial (Bool × Fin n × Fin n) OL)
    (hfg : ∀ x : H,
      (∀ i, matPt (a * sub x * a⁻¹) i = eval₂ inclL (fun k => i_D_E (matPt (ρ x) k)) (f i)) ∧
      (∀ i, i_D_E (matPt (ρ x) i) = eval₂ inclL (matPt (a * sub x * a⁻¹)) (h i)))
    (T : Type) [Field T] (ξ : OL →+* T)
    (U V₀ : Type) [Group U] [Group V₀]
    (eU : U ≃* (Matrix (Fin m) (Fin m) T)ˣ) (eV : V₀ ≃* (Matrix (Fin n) (Fin n) T)ˣ)
    (hU_eq : U = (Matrix (Fin m) (Fin m) T)ˣ) (hV_eq : V₀ = (Matrix (Fin n) (Fin n) T)ˣ)
    (hJ_OL_kill : ∀ (Q : MvPolynomial (Bool × Fin m × Fin m) OL),
      (∀ x : H, eval₂ inclL (fun k => i_D_E (matPt (ρ x) k)) Q = 0) →
      ∀ x : (Matrix (Fin m) (Fin m) T)ˣ,
        (∀ p0 ∈ J, eval₂ (ξ.comp j) (matPt x) p0 = 0) → eval₂ ξ (matPt x) Q = 0)
    (hJ_OL_pair_kill : ∀ (Q : MvPolynomial ((Bool × Fin m × Fin m) ⊕ (Bool × Fin m × Fin m)) OL),
      (∀ x z : H, eval₂ inclL (Sum.elim (fun k => i_D_E (matPt (ρ x) k)) (fun k => i_D_E (matPt (ρ z) k))) Q = 0) →
      ∀ x z : (Matrix (Fin m) (Fin m) T)ˣ,
        (∀ p0 ∈ J, eval₂ (ξ.comp j) (matPt x) p0 = 0) →
        (∀ p0 ∈ J, eval₂ (ξ.comp j) (matPt z) p0 = 0) → eval₂ ξ (Sum.elim (matPt x) (matPt z)) Q = 0)
    (hI_OL_kill : ∀ (Q : MvPolynomial (Bool × Fin n × Fin n) OL),
      (∀ x : H, eval₂ inclL (matPt (a * sub x * a⁻¹)) Q = 0) →
      ∀ y : (Matrix (Fin n) (Fin n) T)ˣ,
        (∀ s ∈ S, eval₂ (Int.castRingHom T) (matPt y) s = 0) → eval₂ ξ (matPt y) Q = 0)
    (hI_OL_pair_kill : ∀ (Q : MvPolynomial ((Bool × Fin n × Fin n) ⊕ (Bool × Fin n × Fin n)) OL),
      (∀ x z : H, eval₂ inclL (Sum.elim (matPt (a * sub x * a⁻¹)) (matPt (a * sub z * a⁻¹))) Q = 0) →
      ∀ y w : (Matrix (Fin n) (Fin n) T)ˣ,
        (∀ s ∈ S, eval₂ (Int.castRingHom T) (matPt y) s = 0) →
        (∀ s ∈ S, eval₂ (Int.castRingHom T) (matPt w) s = 0) →
        eval₂ ξ (Sum.elim (matPt y) (matPt w)) Q = 0) :
    let Z := fun r0 : ℕ => Bool × Fin r0 × Fin r0
    let src := fun x : (Matrix (Fin m) (Fin m) T)ˣ => ∀ p0 ∈ J, eval₂ (ξ.comp j) (matPt x) p0 = 0
    let eqsT := fun y : (Matrix (Fin n) (Fin n) T)ˣ => ∀ s ∈ S, eval₂ (Int.castRingHom T) (matPt y) s = 0
    let graph := fun (x : (Matrix (Fin m) (Fin m) T)ˣ) (y : (Matrix (Fin n) (Fin n) T)ˣ) =>
      src x ∧ eqsT y ∧ (∀ i, matPt y i = eval₂ ξ (matPt x) (f i)) ∧ (∀ i, matPt x i = eval₂ ξ (matPt y) (h i))
    (∀ x, src x → ∃! y, graph x y) ∧
    (∀ y, eqsT y → ∃! x, graph x y) ∧
    graph 1 1 ∧
    (∀ x y, graph x y → graph x⁻¹ y⁻¹) ∧
    (∀ x y z w, graph x y → graph z w → graph (x * z) (y * w)) := by
  let _ := U; let _ := V₀; let _ := eU; let _ := eV; let _ := hU_eq; let _ := hV_eq
  let Z := fun r0 : ℕ => Bool × Fin r0 × Fin r0
  let emb : H → Z m → E := fun x k => i_D_E (matPt (ρ x) k)
  let cH : H → (Matrix (Fin n) (Fin n) E)ˣ := fun x => a * sub x * a⁻¹
  have hcH_mem : ∀ x : H, cH x ∈ P := fun x => P.mul_mem (P.mul_mem ha_mem_P (hsub x)) (P.inv_mem ha_mem_P)
  have hcH_mul : ∀ x z : H, cH (x * z) = cH x * cH z := fun x z => by
    dsimp only [cH]; rw [hsub_mul]; group
  have hcH_inv : ∀ x : H, cH x⁻¹ = (cH x)⁻¹ := fun x => by
    dsimp only [cH]; rw [hsub_inv]; group
  have hcH_one : cH 1 = 1 := by dsimp only [cH]; rw [hsub_one]; group
  have hbind : ∀ {R0 σ τ : Type} [CommRing R0] (φ : OL →+* R0) (g : σ → R0)
      (s : τ → MvPolynomial σ OL) (q : MvPolynomial τ OL),
      eval₂ φ g (bind₁ s q) = eval₂ φ (fun i => eval₂ φ g (s i)) q := fun φ g s q => by
    change eval₂Hom φ g (bind₁ s q) = eval₂Hom φ (fun i => eval₂Hom φ g (s i)) q
    rw [MvPolynomial.eval₂Hom_bind₁]
  let matMulPoly : ∀ {r0 : ℕ}, Z r0 → MvPolynomial (Z r0 ⊕ Z r0) OL := fun i =>
    if i.1 then ∑ k0 : Fin _, X (Sum.inl (true, i.2.1, k0)) * X (Sum.inr (true, k0, i.2.2))
    else ∑ k0 : Fin _, X (Sum.inr (false, i.2.1, k0)) * X (Sum.inl (false, k0, i.2.2))
  have heval_mul : ∀ {R0 : Type} [Field R0] {r0 : ℕ} (φ : OL →+* R0)
      (x z : (Matrix (Fin r0) (Fin r0) R0)ˣ) (i : Z r0),
      eval₂ φ (Sum.elim (matPt x) (matPt z)) (matMulPoly i) = matPt (x * z) i := fun φ x z ⟨bl, i, j0⟩ => by
    cases bl
    · change eval₂ φ _ (∑ k0 : Fin _, X (Sum.inr (false, i, k0)) * X (Sum.inl (false, k0, j0))) =
        (z.inv * x.inv) i j0
      rw [eval₂_sum, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k0 _ => by rw [eval₂_mul, eval₂_X, eval₂_X]; rfl
    · change eval₂ φ _ (∑ k0 : Fin _, X (Sum.inl (true, i, k0)) * X (Sum.inr (true, k0, j0))) =
        (x.val * z.val) i j0
      rw [eval₂_sum, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k0 _ => by rw [eval₂_mul, eval₂_X, eval₂_X]; rfl
  let matInvPoly : ∀ {r0 : ℕ}, Z r0 → MvPolynomial (Z r0) OL := fun i => X (!i.1, i.2.1, i.2.2)
  have heval_inv : ∀ {R0 : Type} [Field R0] {r0 : ℕ} (φ : OL →+* R0)
      (x : (Matrix (Fin r0) (Fin r0) R0)ˣ) (i : Z r0),
      eval₂ φ (matPt x) (matInvPoly i) = matPt x⁻¹ i := fun φ x ⟨bl, i, j0⟩ => by
    cases bl <;> simp [matInvPoly, matPt]
  have hmul_emb : ∀ x z : H, ∀ i : Z m,
      eval₂ inclL (Sum.elim (emb x) (emb z)) (matMulPoly i) = emb (x * z) i := fun x z ⟨bl, r1, r2⟩ => by
    change _ = i_D_E (matPt (ρ (x * z)) _); rw [map_mul]
    cases bl
    · change eval₂ inclL _ (∑ k0 : Fin m, X (Sum.inr (false, r1, k0)) * X (Sum.inl (false, k0, r2))) =
        i_D_E (((ρ z).inv * (ρ x).inv) r1 r2)
      rw [eval₂_sum, Matrix.mul_apply, map_sum]
      exact Finset.sum_congr rfl fun k0 _ => by rw [eval₂_mul, eval₂_X, eval₂_X, map_mul]; rfl
    · change eval₂ inclL _ (∑ k0 : Fin m, X (Sum.inl (true, r1, k0)) * X (Sum.inr (true, k0, r2))) =
        i_D_E (((ρ x).val * (ρ z).val) r1 r2)
      rw [eval₂_sum, Matrix.mul_apply, map_sum]
      exact Finset.sum_congr rfl fun k0 _ => by rw [eval₂_mul, eval₂_X, eval₂_X, map_mul]; rfl
  have hinv_emb : ∀ x : H, ∀ i : Z m,
      eval₂ inclL (emb x) (matInvPoly i) = emb x⁻¹ i := fun x ⟨bl, r1, r2⟩ => by
    change _ = i_D_E (matPt (ρ x⁻¹) _); rw [map_inv]
    cases bl <;> simp [matInvPoly, emb, matPt]
  have hJ_ev : ∀ p0 ∈ J, ∀ x : H, eval₂ inclL (emb x) (MvPolynomial.map j p0) = 0 := fun p0 hp0 x => by
    rw [eval₂_map, show inclL.comp j = i_D_E.comp O.subtype from RingHom.ext hj_eq]
    rw [show emb x = fun i => i_D_E (matPt (ρ x) i) from rfl,
      ← MvPolynomial.hom_eval₂ p0 O.subtype i_D_E (matPt (ρ x)), (hJ_iff p0).mp hp0 x, map_zero]
  have hev_one_Z : ∀ {R0 : Type} [CommRing R0] {r0 : ℕ} (φ : ℤ →+* R0) (u : (Matrix (Fin r0) (Fin r0) R0)ˣ)
      (hu : u = 1) (s : MvPolynomial (Z r0) ℤ),
      eval₂ φ (fun i : Z r0 => if i.1 then u.val i.2.1 i.2.2 else u.inv i.2.1 i.2.2) s =
        φ (eval₂ (RingHom.id ℤ) (fun i : Z r0 => if i.2.1 = i.2.2 then 1 else 0) s) := by
    intro R0 _ r0 φ u hu s; subst hu
    rw [MvPolynomial.hom_eval₂, show φ.comp (RingHom.id ℤ) = φ from rfl]
    congr 1; funext ⟨bl, r1, r2⟩; cases bl <;> by_cases h1 : r1 = r2 <;> simp [Matrix.one_apply, h1]
  have hev_one_O : ∀ {R0 : Type} [CommRing R0] {r0 : ℕ} (φ : O →+* R0) (u : (Matrix (Fin r0) (Fin r0) R0)ˣ)
      (hu : u = 1) (s : MvPolynomial (Z r0) O),
      eval₂ φ (fun i : Z r0 => if i.1 then u.val i.2.1 i.2.2 else u.inv i.2.1 i.2.2) s =
        φ (eval₂ (RingHom.id O) (fun i : Z r0 => if i.2.1 = i.2.2 then 1 else 0) s) := by
    intro R0 _ r0 φ u hu s; subst hu
    rw [MvPolynomial.hom_eval₂, show φ.comp (RingHom.id O) = φ from rfl]
    congr 1; funext ⟨bl, r1, r2⟩; cases bl <;> by_cases h1 : r1 = r2 <;> simp [Matrix.one_apply, h1]
  have hev_one_OL : ∀ {R0 : Type} [CommRing R0] {r0 : ℕ} (φ : OL →+* R0) (u : (Matrix (Fin r0) (Fin r0) R0)ˣ)
      (hu : u = 1) (s : MvPolynomial (Z r0) OL),
      eval₂ φ (fun i : Z r0 => if i.1 then u.val i.2.1 i.2.2 else u.inv i.2.1 i.2.2) s =
        φ (eval₂ (RingHom.id OL) (fun i : Z r0 => if i.2.1 = i.2.2 then 1 else 0) s) := by
    intro R0 _ r0 φ u hu s; subst hu
    rw [MvPolynomial.hom_eval₂, show φ.comp (RingHom.id OL) = φ from rfl]
    congr 1; funext ⟨bl, r1, r2⟩; cases bl <;> by_cases h1 : r1 = r2 <;> simp [Matrix.one_apply, h1]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `∀ x, src x → ∃! y, graph x y`.
    intro x hx
    let A1 : Matrix (Fin n) (Fin n) T := fun i j0 => eval₂ ξ (matPt x) (f (true, i, j0))
    let B1 : Matrix (Fin n) (Fin n) T := fun i j0 => eval₂ ξ (matPt x) (f (false, i, j0))
    have hAB : A1 * B1 = 1 := by
      ext i j0
      have h0 := hJ_OL_kill ((∑ k0 : Fin n, f (true, i, k0) * f (false, k0, j0)) -
        if i = j0 then 1 else 0) (fun x' => by
        rw [eval₂_sub, eval₂_sum]
        have hl : ∑ k0 : Fin n, eval₂ inclL (emb x') (f (true, i, k0) * f (false, k0, j0)) =
            ((cH x').val * (cH x').inv) i j0 := by
          rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k0 _ => by
            rw [eval₂_mul, ← (hfg x').1, ← (hfg x').1]; rfl
        rw [hl, (cH x').val_inv]; split_ifs with hij <;> simp [Matrix.one_apply, hij]) x hx
      rw [eval₂_sub, eval₂_sum, sub_eq_zero] at h0
      have hl : ∑ k0 : Fin n, eval₂ ξ (matPt x) (f (true, i, k0) * f (false, k0, j0)) = (A1 * B1) i j0 := by
        rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k0 _ => eval₂_mul _ _
      have hr : eval₂ ξ (matPt x) (if i = j0 then (1 : MvPolynomial (Z m) OL) else 0) = (1 : Matrix (Fin n) (Fin n) T) i j0 := by
        split_ifs with hij <;> simp [Matrix.one_apply, hij]
      exact hl.symm.trans (h0.trans hr)
    have hBA : B1 * A1 = 1 := by
      ext i j0
      have h0 := hJ_OL_kill ((∑ k0 : Fin n, f (false, i, k0) * f (true, k0, j0)) -
        if i = j0 then 1 else 0) (fun x' => by
        rw [eval₂_sub, eval₂_sum]
        have hl : ∑ k0 : Fin n, eval₂ inclL (emb x') (f (false, i, k0) * f (true, k0, j0)) =
            ((cH x').inv * (cH x').val) i j0 := by
          rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k0 _ => by
            rw [eval₂_mul, ← (hfg x').1, ← (hfg x').1]; rfl
        rw [hl, (cH x').inv_val]; split_ifs with hij <;> simp [Matrix.one_apply, hij]) x hx
      rw [eval₂_sub, eval₂_sum, sub_eq_zero] at h0
      have hl : ∑ k0 : Fin n, eval₂ ξ (matPt x) (f (false, i, k0) * f (true, k0, j0)) = (B1 * A1) i j0 := by
        rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k0 _ => eval₂_mul _ _
      have hr : eval₂ ξ (matPt x) (if i = j0 then (1 : MvPolynomial (Z m) OL) else 0) = (1 : Matrix (Fin n) (Fin n) T) i j0 := by
        split_ifs with hij <;> simp [Matrix.one_apply, hij]
      exact hl.symm.trans (h0.trans hr)
    let y : (Matrix (Fin n) (Fin n) T)ˣ := ⟨A1, B1, hAB, hBA⟩
    have hy_f : ∀ i, matPt y i = eval₂ ξ (matPt x) (f i) := fun ⟨bl, i, j0⟩ => by cases bl <;> rfl
    refine ⟨y, ⟨hx, fun s hs => ?_, hy_f, fun i => ?_⟩, fun y' hy' => ?_⟩
    · have h0 := hJ_OL_kill (bind₁ f (MvPolynomial.map (Int.castRingHom OL) s)) (fun x' => by
        rw [hbind, eval₂_map, show inclL.comp (Int.castRingHom OL) = Int.castRingHom E from RingHom.ext_int _ _,
          show (fun i => eval₂ inclL (emb x') (f i)) = matPt (cH x') from funext fun i => ((hfg x').1 i).symm]
        exact (hP _).mp (hcH_mem x') s hs) x hx
      rw [hbind, eval₂_map, show ξ.comp (Int.castRingHom OL) = Int.castRingHom T from RingHom.ext_int _ _,
        show (fun i => eval₂ ξ (matPt x) (f i)) = matPt y from funext fun i => (hy_f i).symm] at h0
      exact h0
    · have h0 := hJ_OL_kill (bind₁ f (h i) - X i) (fun x' => by
        rw [eval₂_sub, hbind, eval₂_X,
          show (fun j0 => eval₂ inclL (emb x') (f j0)) = matPt (cH x') from funext fun j0 => ((hfg x').1 j0).symm,
          ← (hfg x').2 i, sub_self]) x hx
      rw [eval₂_sub, hbind, eval₂_X,
        show (fun j0 => eval₂ ξ (matPt x) (f j0)) = matPt y from funext fun j0 => (hy_f j0).symm, sub_eq_zero] at h0
      exact h0.symm
    · exact Units.ext (Matrix.ext fun i j0 => (hy'.2.2.1 (true, i, j0)).trans (hy_f (true, i, j0)).symm)
  · -- `∀ y, eqsT y → ∃! x, graph x y`.
    intro y hy
    let A1 : Matrix (Fin m) (Fin m) T := fun i j0 => eval₂ ξ (matPt y) (h (true, i, j0))
    let B1 : Matrix (Fin m) (Fin m) T := fun i j0 => eval₂ ξ (matPt y) (h (false, i, j0))
    have hAB : A1 * B1 = 1 := by
      ext i j0
      have h0 := hI_OL_kill ((∑ k0 : Fin m, h (true, i, k0) * h (false, k0, j0)) -
        if i = j0 then 1 else 0) (fun x' => by
        rw [eval₂_sub, eval₂_sum]
        have hl : ∑ k0 : Fin m, eval₂ inclL (matPt (cH x')) (h (true, i, k0) * h (false, k0, j0)) =
            i_D_E (((ρ x').val * (ρ x').inv) i j0) := by
          rw [Matrix.mul_apply, map_sum]; exact Finset.sum_congr rfl fun k0 _ => by
            rw [eval₂_mul, ← (hfg x').2, ← (hfg x').2, map_mul]; rfl
        rw [hl, (ρ x').val_inv]; split_ifs with hij <;> simp [Matrix.one_apply, hij]) y hy
      rw [eval₂_sub, eval₂_sum, sub_eq_zero] at h0
      have hl : ∑ k0 : Fin m, eval₂ ξ (matPt y) (h (true, i, k0) * h (false, k0, j0)) = (A1 * B1) i j0 := by
        rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k0 _ => eval₂_mul _ _
      have hr : eval₂ ξ (matPt y) (if i = j0 then (1 : MvPolynomial (Z n) OL) else 0) = (1 : Matrix (Fin m) (Fin m) T) i j0 := by
        split_ifs with hij <;> simp [Matrix.one_apply, hij]
      exact hl.symm.trans (h0.trans hr)
    have hBA : B1 * A1 = 1 := by
      ext i j0
      have h0 := hI_OL_kill ((∑ k0 : Fin m, h (false, i, k0) * h (true, k0, j0)) -
        if i = j0 then 1 else 0) (fun x' => by
        rw [eval₂_sub, eval₂_sum]
        have hl : ∑ k0 : Fin m, eval₂ inclL (matPt (cH x')) (h (false, i, k0) * h (true, k0, j0)) =
            i_D_E (((ρ x').inv * (ρ x').val) i j0) := by
          rw [Matrix.mul_apply, map_sum]; exact Finset.sum_congr rfl fun k0 _ => by
            rw [eval₂_mul, ← (hfg x').2, ← (hfg x').2, map_mul]; rfl
        rw [hl, (ρ x').inv_val]; split_ifs with hij <;> simp [Matrix.one_apply, hij]) y hy
      rw [eval₂_sub, eval₂_sum, sub_eq_zero] at h0
      have hl : ∑ k0 : Fin m, eval₂ ξ (matPt y) (h (false, i, k0) * h (true, k0, j0)) = (B1 * A1) i j0 := by
        rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k0 _ => eval₂_mul _ _
      have hr : eval₂ ξ (matPt y) (if i = j0 then (1 : MvPolynomial (Z n) OL) else 0) = (1 : Matrix (Fin m) (Fin m) T) i j0 := by
        split_ifs with hij <;> simp [Matrix.one_apply, hij]
      exact hl.symm.trans (h0.trans hr)
    let x : (Matrix (Fin m) (Fin m) T)ˣ := ⟨A1, B1, hAB, hBA⟩
    have hx_h : ∀ i, matPt x i = eval₂ ξ (matPt y) (h i) := fun ⟨bl, i, j0⟩ => by cases bl <;> rfl
    refine ⟨x, ⟨fun p0 hp0 => ?_, hy, fun i => ?_, hx_h⟩, fun x' hx' => ?_⟩
    · have h0 := hI_OL_kill (bind₁ h (MvPolynomial.map j p0)) (fun x' => by
        rw [hbind, show (fun j0 => eval₂ inclL (matPt (cH x')) (h j0)) = emb x' from
          funext fun j0 => ((hfg x').2 j0).symm]
        exact hJ_ev p0 hp0 x') y hy
      rw [hbind, eval₂_map, show (fun j0 => eval₂ ξ (matPt y) (h j0)) = matPt x from
        funext fun j0 => (hx_h j0).symm] at h0
      exact h0
    · have h0 := hI_OL_kill (bind₁ h (f i) - X i) (fun x' => by
        rw [eval₂_sub, hbind, eval₂_X,
          show (fun j0 => eval₂ inclL (matPt (cH x')) (h j0)) = emb x' from funext fun j0 => ((hfg x').2 j0).symm,
          ← (hfg x').1 i, sub_self]) y hy
      rw [eval₂_sub, hbind, eval₂_X,
        show (fun j0 => eval₂ ξ (matPt y) (h j0)) = matPt x from funext fun j0 => (hx_h j0).symm, sub_eq_zero] at h0
      exact h0.symm
    · exact Units.ext (Matrix.ext fun i j0 => (hx'.2.2.2 (true, i, j0)).trans (hx_h (true, i, j0)).symm)
  · -- `graph 1 1`.
    refine ⟨fun p0 hp0 => ?_, fun s hs => ?_, fun i => ?_, fun i => ?_⟩
    · have h0 := (hJ_iff p0).mp hp0 1
      have hO0 : eval₂ (RingHom.id O) (fun i : Z m => if i.2.1 = i.2.2 then 1 else 0) p0 = 0 :=
        Subtype.ext ((hev_one_O O.subtype (ρ 1) (map_one ρ) p0).symm.trans h0)
      exact (hev_one_O (ξ.comp j) 1 rfl p0).trans (by rw [hO0, map_zero])
    · have h0 := (hP 1).mp P.one_mem s hs
      let z0 : ℤ := eval₂ (RingHom.id ℤ) (fun i : Z n => if i.2.1 = i.2.2 then 1 else 0) s
      have hE : (z0 : E) = 0 := (hev_one_Z (Int.castRingHom E) 1 rfl s).symm.trans h0
      have hdvd : (p : ℤ) ∣ z0 := (CharP.intCast_eq_zero_iff E p z0).mp hE
      haveI : CharP T p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
        (by rw [← map_natCast ξ, CharP.cast_eq_zero OL p, map_zero])
      exact (hev_one_Z (Int.castRingHom T) 1 rfl s).trans ((CharP.intCast_eq_zero_iff T p z0).mpr hdvd)
    · have h0 : matPt (cH 1) i = eval₂ inclL (emb 1) (f i) := (hfg 1).1 i
      rw [hcH_one] at h0
      have h1 : inclL (eval₂ (RingHom.id OL) (fun i : Z m => if i.2.1 = i.2.2 then 1 else 0) (f i)) =
          inclL (if i.2.1 = i.2.2 then 1 else 0) := by
        rw [← hev_one_OL inclL 1 rfl (f i)]
        have heq_e : (fun k : Z m => if k.1 then (1 : (Matrix (Fin m) (Fin m) E)ˣ).val k.2.1 k.2.2 else
            (1 : (Matrix (Fin m) (Fin m) E)ˣ).inv k.2.1 k.2.2) = emb 1 := funext fun ⟨bl, r1, r2⟩ => by
          change _ = i_D_E (matPt (ρ 1) _); rw [map_one]
          cases bl <;> by_cases h' : r1 = r2 <;> simp [matPt, Matrix.one_apply, h']
        rw [heq_e, ← h0]
        rcases i with ⟨bl, r1, r2⟩; cases bl <;> by_cases h' : r1 = r2 <;> simp [matPt, Matrix.one_apply, h']
      have h2 := congrArg ξ (hinclL_inj h1)
      have h3 : matPt (1 : (Matrix (Fin n) (Fin n) T)ˣ) i = ξ (if i.2.1 = i.2.2 then 1 else 0) := by
        rcases i with ⟨bl, r1, r2⟩; cases bl <;> by_cases h' : r1 = r2 <;> simp [matPt, Matrix.one_apply, h']
      exact h3.trans (h2.symm.trans (hev_one_OL ξ 1 rfl (f i)).symm)
    · have h0 : emb 1 i = eval₂ inclL (matPt (cH 1)) (h i) := (hfg 1).2 i
      rw [hcH_one] at h0
      have h1 : inclL (eval₂ (RingHom.id OL) (fun i : Z n => if i.2.1 = i.2.2 then 1 else 0) (h i)) =
          inclL (if i.2.1 = i.2.2 then 1 else 0) := by
        rw [← hev_one_OL inclL 1 rfl (h i)]
        have h' : emb 1 i = inclL (if i.2.1 = i.2.2 then 1 else 0) := by
          change i_D_E (matPt (ρ 1) i) = _; rw [map_one]
          rcases i with ⟨bl, r1, r2⟩; cases bl <;> by_cases h1' : r1 = r2 <;> simp [matPt, Matrix.one_apply, h1']
        exact h0.symm.trans h'
      have h2 := congrArg ξ (hinclL_inj h1)
      have h3 : matPt (1 : (Matrix (Fin m) (Fin m) T)ˣ) i = ξ (if i.2.1 = i.2.2 then 1 else 0) := by
        rcases i with ⟨bl, r1, r2⟩; cases bl <;> by_cases h' : r1 = r2 <;> simp [matPt, Matrix.one_apply, h']
      exact h3.trans (h2.symm.trans (hev_one_OL ξ 1 rfl (h i)).symm)
  · -- `graph x y → graph x⁻¹ y⁻¹`.
    rintro x y ⟨hx, hy, hxy_f, hxy_h⟩
    refine ⟨fun p0 hp0 => ?_, fun s hs => ?_, fun i => ?_, fun i => ?_⟩
    · have h0 := hJ_OL_kill (bind₁ matInvPoly (MvPolynomial.map j p0)) (fun x' => by
        rw [hbind, show (fun j0 => eval₂ inclL (emb x') (matInvPoly j0)) = emb x'⁻¹ from funext (hinv_emb x')]
        exact hJ_ev p0 hp0 x'⁻¹) x hx
      rw [hbind, eval₂_map, show (fun j0 => eval₂ ξ (matPt x) (matInvPoly j0)) = matPt x⁻¹ from
        funext (heval_inv ξ x)] at h0
      exact h0
    · have h0 := hI_OL_kill (bind₁ matInvPoly (MvPolynomial.map (Int.castRingHom OL) s)) (fun x' => by
        rw [hbind, eval₂_map, show inclL.comp (Int.castRingHom OL) = Int.castRingHom E from RingHom.ext_int _ _,
          show (fun j0 => eval₂ inclL (matPt (cH x')) (matInvPoly j0)) = matPt (cH x'⁻¹) from
            funext fun j0 => (heval_inv inclL _ j0).trans (by rw [hcH_inv])]
        exact (hP _).mp (hcH_mem x'⁻¹) s hs) y hy
      rw [hbind, eval₂_map, show ξ.comp (Int.castRingHom OL) = Int.castRingHom T from RingHom.ext_int _ _,
        show (fun j0 => eval₂ ξ (matPt y) (matInvPoly j0)) = matPt y⁻¹ from funext (heval_inv ξ y)] at h0
      exact h0
    · have h0 := hJ_OL_kill (bind₁ matInvPoly (f i) - f (!i.1, i.2.1, i.2.2)) (fun x' => by
        rw [eval₂_sub, hbind, show (fun j0 => eval₂ inclL (emb x') (matInvPoly j0)) = emb x'⁻¹ from
            funext (hinv_emb x'), ← (hfg x'⁻¹).1 i, ← (hfg x').1 (!i.1, i.2.1, i.2.2),
          show a * sub x'⁻¹ * a⁻¹ = (a * sub x' * a⁻¹)⁻¹ from hcH_inv x']
        rcases i with ⟨bl, r1, r2⟩; cases bl <;> simp [matPt]) x hx
      rw [eval₂_sub, hbind, show (fun j0 => eval₂ ξ (matPt x) (matInvPoly j0)) = matPt x⁻¹ from
        funext (heval_inv ξ x), ← hxy_f (!i.1, i.2.1, i.2.2), sub_eq_zero] at h0
      exact (show matPt y⁻¹ i = matPt y (!i.1, i.2.1, i.2.2) from by
        rcases i with ⟨bl, r1, r2⟩; cases bl <;> simp [matPt]).trans h0.symm
    · have h0 := hI_OL_kill (bind₁ matInvPoly (h i) - h (!i.1, i.2.1, i.2.2)) (fun x' => by
        rw [eval₂_sub, hbind, show (fun j0 => eval₂ inclL (matPt (cH x')) (matInvPoly j0)) = matPt (cH x'⁻¹) from
            funext fun j0 => (heval_inv inclL _ j0).trans (by rw [hcH_inv]),
          ← (hfg x'⁻¹).2 i, ← (hfg x').2 (!i.1, i.2.1, i.2.2),
          show i_D_E (matPt (ρ x'⁻¹) i) = i_D_E (matPt (ρ x') (!i.1, i.2.1, i.2.2)) by
            rw [map_inv]
            rcases i with ⟨bl, r1, r2⟩; cases bl <;> simp [matPt], sub_self]) y hy
      rw [eval₂_sub, hbind, show (fun j0 => eval₂ ξ (matPt y) (matInvPoly j0)) = matPt y⁻¹ from
        funext (heval_inv ξ y), ← hxy_h (!i.1, i.2.1, i.2.2), sub_eq_zero] at h0
      exact (show matPt x⁻¹ i = matPt x (!i.1, i.2.1, i.2.2) from by
        rcases i with ⟨bl, r1, r2⟩; cases bl <;> simp [matPt]).trans h0.symm
  · -- `graph x y → graph z w → graph (x*z) (y*w)`.
    rintro x y z w ⟨hx, hy, hxy_f, hxy_h⟩ ⟨hz, hw, hzw_f, hzw_h⟩
    refine ⟨fun p0 hp0 => ?_, fun s hs => ?_, fun i => ?_, fun i => ?_⟩
    · have h0 := hJ_OL_pair_kill (bind₁ matMulPoly (MvPolynomial.map j p0)) (fun x' z' => by
        rw [hbind, show (fun j0 => eval₂ inclL (Sum.elim (emb x') (emb z')) (matMulPoly j0)) = emb (x' * z') from
          funext (hmul_emb x' z')]
        exact hJ_ev p0 hp0 (x' * z')) x z hx hz
      rw [hbind, eval₂_map, show (fun j0 => eval₂ ξ (Sum.elim (matPt x) (matPt z)) (matMulPoly j0)) =
        matPt (x * z) from funext (heval_mul ξ x z)] at h0
      exact h0
    · have h0 := hI_OL_pair_kill (bind₁ matMulPoly (MvPolynomial.map (Int.castRingHom OL) s)) (fun x' z' => by
        rw [hbind, eval₂_map, show inclL.comp (Int.castRingHom OL) = Int.castRingHom E from RingHom.ext_int _ _,
          show (fun j0 => eval₂ inclL (Sum.elim (matPt (cH x')) (matPt (cH z'))) (matMulPoly j0)) =
            matPt (cH (x' * z')) from funext fun j0 => (heval_mul inclL _ _ j0).trans (by rw [hcH_mul])]
        exact (hP _).mp (hcH_mem (x' * z')) s hs) y w hy hw
      rw [hbind, eval₂_map, show ξ.comp (Int.castRingHom OL) = Int.castRingHom T from RingHom.ext_int _ _,
        show (fun j0 => eval₂ ξ (Sum.elim (matPt y) (matPt w)) (matMulPoly j0)) = matPt (y * w) from
          funext (heval_mul ξ y w)] at h0
      exact h0
    · have h0 := hJ_OL_pair_kill (bind₁ matMulPoly (f i) -
        bind₁ (Sum.elim (fun j0 => rename Sum.inl (f j0)) (fun j0 => rename Sum.inr (f j0))) (matMulPoly i))
        (fun x' z' => by
          rw [eval₂_sub, hbind, hbind,
            show (fun j0 => eval₂ inclL (Sum.elim (emb x') (emb z')) (matMulPoly j0)) = emb (x' * z') from
              funext (hmul_emb x' z'), ← (hfg (x' * z')).1 i,
            show (fun j0 => eval₂ inclL (Sum.elim (emb x') (emb z'))
              (Sum.elim (fun j0 => rename Sum.inl (f j0)) (fun j0 => rename Sum.inr (f j0)) j0)) =
              Sum.elim (matPt (cH x')) (matPt (cH z')) from funext fun j0 => by
                cases j0 with
                | inl j0 => rw [Sum.elim_inl, eval₂_rename]; exact ((hfg x').1 j0).symm
                | inr j0 => rw [Sum.elim_inr, eval₂_rename]; exact ((hfg z').1 j0).symm,
            heval_mul inclL (cH x') (cH z') i, ← hcH_mul, sub_self]) x z hx hz
      rw [eval₂_sub, hbind, hbind,
        show (fun j0 => eval₂ ξ (Sum.elim (matPt x) (matPt z)) (matMulPoly j0)) = matPt (x * z) from
          funext (heval_mul ξ x z),
        show (fun j0 => eval₂ ξ (Sum.elim (matPt x) (matPt z))
          (Sum.elim (fun j0 => rename Sum.inl (f j0)) (fun j0 => rename Sum.inr (f j0)) j0)) =
          Sum.elim (matPt y) (matPt w) from funext fun j0 => by
            cases j0 with
            | inl j0 => rw [Sum.elim_inl, eval₂_rename]; exact (hxy_f j0).symm
            | inr j0 => rw [Sum.elim_inr, eval₂_rename]; exact (hzw_f j0).symm,
        heval_mul ξ y w i, sub_eq_zero] at h0
      exact h0.symm
    · have h0 := hI_OL_pair_kill (bind₁ matMulPoly (h i) -
        bind₁ (Sum.elim (fun j0 => rename Sum.inl (h j0)) (fun j0 => rename Sum.inr (h j0))) (matMulPoly i))
        (fun x' z' => by
          rw [eval₂_sub, hbind, hbind,
            show (fun j0 => eval₂ inclL (Sum.elim (matPt (cH x')) (matPt (cH z'))) (matMulPoly j0)) =
              matPt (cH (x' * z')) from funext fun j0 => (heval_mul inclL _ _ j0).trans (by rw [hcH_mul]),
            ← (hfg (x' * z')).2 i,
            show (fun j0 => eval₂ inclL (Sum.elim (matPt (cH x')) (matPt (cH z')))
              (Sum.elim (fun j0 => rename Sum.inl (h j0)) (fun j0 => rename Sum.inr (h j0)) j0)) =
              Sum.elim (emb x') (emb z') from funext fun j0 => by
                cases j0 with
                | inl j0 => rw [Sum.elim_inl, eval₂_rename]; exact ((hfg x').2 j0).symm
                | inr j0 => rw [Sum.elim_inr, eval₂_rename]; exact ((hfg z').2 j0).symm,
            hmul_emb x' z' i, sub_self]) y w hy hw
      rw [eval₂_sub, hbind, hbind,
        show (fun j0 => eval₂ ξ (Sum.elim (matPt y) (matPt w)) (matMulPoly j0)) = matPt (y * w) from
          funext (heval_mul ξ y w),
        show (fun j0 => eval₂ ξ (Sum.elim (matPt y) (matPt w))
          (Sum.elim (fun j0 => rename Sum.inl (h j0)) (fun j0 => rename Sum.inr (h j0)) j0)) =
          Sum.elim (matPt x) (matPt z) from funext fun j0 => by
            cases j0 with
            | inl j0 => rw [Sum.elim_inl, eval₂_rename]; exact (hxy_h j0).symm
            | inr j0 => rw [Sum.elim_inr, eval₂_rename]; exact (hzw_h j0).symm,
        heval_mul ξ x z i, sub_eq_zero] at h0
      exact h0.symm

private lemma run_density_d3
    {p n : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (V : ValuationSubring (AlgebraicClosure F))
    [CharP V.valuation.Completion p]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hn : 0 < n)
    (hg : ∀ x, x ∈ G ↔ ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure F)) (matPt x) f = 0)
    (hirr : ∀ f h, (∀ g ∈ G, MvPolynomial.eval (matPt g) (f * h) = 0) →
      (∀ g ∈ G, MvPolynomial.eval (matPt g) f = 0) ∨ (∀ g ∈ G, MvPolynomial.eval (matPt g) h = 0))
    (hred : ∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val - 1) ^ n = 0) → N = ⊥)
    (ho : IsOpen (σ.ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)))
    (hs : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ x ∈ G,
      ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (H P : Subgroup (Matrix (Fin n) (Fin n) V.valuation.Completion)ˣ)
    (hP : ∀ z, z ∈ P ↔ ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom V.valuation.Completion) (matPt z) f = 0)
    (hH : ∀ x, x ∈ H ↔
      (∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom V.valuation.Completion) (matPt x) f = 0) ∧
      x.val ∈ closure {a : Matrix (Fin n) (Fin n) V.valuation.Completion | ∃ b : Matrix (Fin n) (Fin n) (AlgebraicClosure F),
        ((∀ i j, IsSeparable F (b i j)) ∧ ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ i j, b (σ g i) (σ g j) = g (b i j)) ∧
        ∀ i j, a i j = (↑(WithVal.toVal V.valuation (b i j)) : V.valuation.Completion)})
    (π : (Valued.v (R := V.valuation.Completion)).valuationSubring.comap
      (Subfield.closure (closure (Set.range fun x : F => (↑(WithVal.toVal V.valuation (algebraMap F (AlgebraicClosure F) x)) : V.valuation.Completion)))).subtype)
    (hO_dvr : IsDiscreteValuationRing ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap
      (Subfield.closure (closure (Set.range fun x : F => (↑(WithVal.toVal V.valuation (algebraMap F (AlgebraicClosure F) x)) : V.valuation.Completion)))).subtype))
    (hO_comp : IsAdicComplete (IsLocalRing.maximalIdeal ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap
      (Subfield.closure (closure (Set.range fun x : F => (↑(WithVal.toVal V.valuation (algebraMap F (AlgebraicClosure F) x)) : V.valuation.Completion)))).subtype))
      ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap
      (Subfield.closure (closure (Set.range fun x : F => (↑(WithVal.toVal V.valuation (algebraMap F (AlgebraicClosure F) x)) : V.valuation.Completion)))).subtype))
    (hπ_irr : Irreducible π) (hπ_ne : π.val.val ≠ 0) (hπ_lt : Valued.v (R := V.valuation.Completion) π.val.val < 1)
    (hval_D_int : ∀ x : Subfield.closure (closure (Set.range fun x : F => (↑(WithVal.toVal V.valuation (algebraMap F (AlgebraicClosure F) x)) : V.valuation.Completion))),
      x.val ≠ 0 → ∃ k0 : ℤ, Valued.v x.val = Valued.v π.val.val ^ k0)
    (hcof : ∀ γ : (Valued.v (R := V.valuation.Completion)).ValueGroup₀, 0 < γ → ∃ k0 : ℕ, Valued.v.restrict π.val.val ^ k0 < γ)
    (a : (Matrix (Fin n) (Fin n) V.valuation.Completion)ˣ) (ha_mem_P : a ∈ P) :
    (∀ Q : MvPolynomial (Bool × Fin n × Fin n) V.valuation.Completion,
      (∀ x : H, eval (matPt (a * x.val * a⁻¹)) Q = 0) → ∀ g ∈ P, eval (matPt g) Q = 0) ∧
    (∀ Q : MvPolynomial ((Bool × Fin n × Fin n) ⊕ (Bool × Fin n × Fin n)) V.valuation.Completion,
      (∀ x z : H, eval (Sum.elim (matPt (a * x.val * a⁻¹)) (matPt (a * z.val * a⁻¹))) Q = 0) →
      ∀ g ∈ P, ∀ h0 ∈ P, eval (Sum.elim (matPt g) (matPt h0)) Q = 0) := by
  let E := V.valuation.Completion
  let Z := Bool × Fin n × Fin n
  haveI : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p (Fact.out : p.Prime).ne_zero
  haveI : CharP (AlgebraicClosure F) p := charP_of_injective_ringHom (algebraMap F (AlgebraicClosure F)).injective p
  haveI : IsAlgClosed E := IAN.closed_inc V
  obtain ⟨ι_B, G₀, _, _, _, _, b₁, G₁E, P', _, _, hP'_eq_S, hP'_eq_G1, _, _, hM_G₁E, _,
    hvan_G, _, hvan_P'_G, _⟩ := const_split_model V S G hn hg hirr hred
  have hP_eq_P' : P = P' := by ext z; exact (hP z).trans (hP'_eq_S z).symm
  have hP_prime : (vanIdeal P).IsPrime := by
    rw [hP_eq_P']
    let bE : (Matrix (Fin n) (Fin n) E)ˣ := um ((IAN.inc V).comp ι_B) b₁
    refine ⟨fun h1 => one_ne_zero (by
      have h0 : eval (matPt (1 : (Matrix (Fin n) (Fin n) E)ˣ)) (1 : MvPolynomial Z E) = 0 :=
        (h1 ▸ Submodule.mem_top : (1 : MvPolynomial Z E) ∈ vanIdeal P') 1 P'.one_mem
      rwa [map_one] at h0), fun {u w} huw => ?_⟩
    have hconj : ∀ r : MvPolynomial Z E, r ∈ vanIdeal P' ↔ conjPoly bE r ∈ vanIdeal G₁E :=
      fun r => ⟨fun hr z hz => by
          have h0 := eval₂_conjPoly (RingHom.id E) bE z r
          rw [show eval (matPt z) (conjPoly bE r) = eval₂ (RingHom.id E) (matPt z) (conjPoly bE r) from rfl, h0]
          exact hr _ (by rw [hP'_eq_G1]; exact ⟨z, hz, rfl⟩),
        fun hr y hy => by
          rw [hP'_eq_G1] at hy; obtain ⟨z, hz, rfl⟩ := hy
          exact (eval₂_conjPoly (RingHom.id E) bE z r).symm.trans (hr z hz)⟩
    have hmul : conjPoly bE u * conjPoly bE w ∈ vanIdeal G₁E := by
      have : conjPoly bE (u * w) = conjPoly bE u * conjPoly bE w := map_mul (MvPolynomial.bind₁ _) u w
      rw [← this]; exact (hconj _).mp huw
    rcases hM_G₁E.1 _ _ hmul with hu | hw
    · exact Or.inl ((hconj u).mpr hu)
    · exact Or.inr ((hconj w).mpr hw)
  have hdense_P : vanIdeal H = vanIdeal P :=
    rational_dense_of_descent V S G σ ι_B G₀ P H hg hirr ho hs hP hH
      hvan_G (hP_eq_P' ▸ hvan_P'_G) hP_prime hπ_irr hO_dvr hO_comp hπ_ne hπ_lt hval_D_int hcof
  have hvan_aH : ∀ Q : MvPolynomial Z E,
      (∀ x : H, eval (matPt (a * x.val * a⁻¹)) Q = 0) → ∀ g ∈ P, eval (matPt g) Q = 0 := by
    intro Q hQ g hg
    have hconj_H : conjPoly a Q ∈ vanIdeal H := fun x hx =>
      (eval₂_conjPoly (RingHom.id E) a x Q).trans (hQ ⟨x, hx⟩)
    rw [hdense_P] at hconj_H
    have hmem : a⁻¹ * g * a ∈ P := P.mul_mem (P.mul_mem (P.inv_mem ha_mem_P) hg) ha_mem_P
    have h0 := hconj_H (a⁻¹ * g * a) hmem
    have heq : a * (a⁻¹ * g * a) * a⁻¹ = g := by group
    have h1 := eval₂_conjPoly (RingHom.id E) a (a⁻¹ * g * a) Q
    rw [show ICv.mp (RingHom.id E) a = a from Units.ext rfl, heq] at h1
    exact h1.symm.trans h0
  refine ⟨hvan_aH, fun Q hQ g hg h0 hh0 => ?_⟩
  have hstep1 : ∀ z : H, ∀ g' ∈ P, eval (Sum.elim (matPt g') (matPt (a * z.val * a⁻¹))) Q = 0 := fun z => by
    let Q1 : MvPolynomial Z E := eval₂Hom (C : E →+* MvPolynomial Z E)
      (Sum.elim X (fun i => C (matPt (a * z.val * a⁻¹) i))) Q
    have hQ1 : ∀ y : (Matrix (Fin n) (Fin n) E)ˣ, eval (matPt y) Q1 = eval (Sum.elim (matPt y) (matPt (a * z.val * a⁻¹))) Q := fun y => by
      dsimp only [Q1]
      have := MvPolynomial.hom_eval₂ Q (C : E →+* MvPolynomial Z E)
        (eval₂Hom (RingHom.id E) (matPt y)) (Sum.elim X (fun i => C (matPt (a * z.val * a⁻¹) i)))
      refine this.trans ?_
      congr 1
      · ext r; exact eval₂_C _ _ r
      · funext i; cases i <;> simp
    exact fun g' hg' => (hQ1 g').symm.trans (hvan_aH Q1 (fun x => (hQ1 _).trans (hQ x z)) g' hg')
  let Q2 : MvPolynomial Z E := eval₂Hom (C : E →+* MvPolynomial Z E)
    (Sum.elim (fun i => C (matPt g i)) X) Q
  have hQ2 : ∀ y : (Matrix (Fin n) (Fin n) E)ˣ, eval (matPt y) Q2 = eval (Sum.elim (matPt g) (matPt y)) Q := fun y => by
    dsimp only [Q2]
    have := MvPolynomial.hom_eval₂ Q (C : E →+* MvPolynomial Z E)
      (eval₂Hom (RingHom.id E) (matPt y)) (Sum.elim (fun i => C (matPt g i)) X)
    refine this.trans ?_
    congr 1
    · ext r; exact eval₂_C _ _ r
    · funext i; cases i <;> simp
  exact (hQ2 h0).symm.trans (hvan_aH Q2 (fun z => (hQ2 _).trans (hstep1 z g hg)) h0 hh0)

private lemma finish_graph_d3
    {p n m : ℕ} [Fact p.Prime] {E : Type} [Field E] [IsAlgClosed E] [CharP E p]
    (OE : ValuationSubring E)
    (D L : Subfield E) (hDL : D ≤ L)
    (O : Subring D) (hO_dvr : IsDiscreteValuationRing O) (hO_eq : ∀ x : D, x ∈ O ↔ x.val ∈ OE)
    (OL : Subring L) (hOL_eq : ∀ x : L, x ∈ OL ↔ x.val ∈ OE)
    (j : O →+* OL) (hj_eq : ∀ r : O, (j r).val.val = r.val.val)
    (π : O) (hπ_ne : π.val.val ≠ 0)
    (hval_D_nat : ∀ x : D, x ≠ 0 → ∃ k0 : ℕ, (⟨π.val.val, π.val.2⟩ : D) ^ k0 * x ∈ O)
    {ι_b : Type} [Fintype ι_b] (b_OL : ι_b → OL)
    (hb_coord : ∀ x : L, ∃ c : ι_b → D, x.val = ∑ i : ι_b, (c i).val * (b_OL i).val.val ∧
      (x.val ∈ OE ↔ ∀ i : ι_b, (c i).val ∈ OE))
    (hb_li : ∀ c : ι_b → D, ∑ i : ι_b, (c i).val * (b_OL i).val.val = 0 → ∀ i, c i = 0)
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (P : Subgroup (Matrix (Fin n) (Fin n) E)ˣ)
    (hP : ∀ g, g ∈ P ↔ ∀ s ∈ S, eval₂ (Int.castRingHom E) (matPt g) s = 0)
    {H : Type} [Group H] (sub : H → (Matrix (Fin n) (Fin n) E)ˣ) (hsub : ∀ x : H, sub x ∈ P)
    (hsub_mul : ∀ x z : H, sub (x * z) = sub x * sub z) (hsub_inv : ∀ x : H, sub x⁻¹ = (sub x)⁻¹)
    (hsub_one : sub 1 = 1)
    (ρ : H →* (Matrix (Fin m) (Fin m) D)ˣ)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) O))
    (hJ_iff : ∀ p0, p0 ∈ J ↔ ∀ x : H, eval₂ O.subtype (matPt (ρ x)) p0 = 0)
    (a : (Matrix (Fin n) (Fin n) E)ˣ) (ha_mem_P : a ∈ P)
    (hvan_aH : ∀ Q : MvPolynomial (Bool × Fin n × Fin n) E,
      (∀ x : H, eval (matPt (a * sub x * a⁻¹)) Q = 0) → ∀ g ∈ P, eval (matPt g) Q = 0)
    (hvan_aHH : ∀ Q : MvPolynomial ((Bool × Fin n × Fin n) ⊕ (Bool × Fin n × Fin n)) E,
      (∀ x z : H, eval (Sum.elim (matPt (a * sub x * a⁻¹)) (matPt (a * sub z * a⁻¹))) Q = 0) →
      ∀ g ∈ P, ∀ h0 ∈ P, eval (Sum.elim (matPt g) (matPt h0)) Q = 0)
    (f : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin m × Fin m) OL)
    (h : Bool × Fin m × Fin m → MvPolynomial (Bool × Fin n × Fin n) OL)
    (hfg : ∀ x : H,
      (∀ i, matPt (a * sub x * a⁻¹) i = eval₂ (L.subtype.comp OL.subtype) (fun k => D.subtype (matPt (ρ x) k)) (f i)) ∧
      (∀ i, D.subtype (matPt (ρ x) i) = eval₂ (L.subtype.comp OL.subtype) (matPt (a * sub x * a⁻¹)) (h i)))
    (T : Type) [Field T] (ξ : OL →+* T) :
    let Z := fun r0 : ℕ => Bool × Fin r0 × Fin r0
    let src := fun x : (Matrix (Fin m) (Fin m) T)ˣ => ∀ p0 ∈ J, eval₂ (ξ.comp j) (matPt x) p0 = 0
    let eqsT := fun y : (Matrix (Fin n) (Fin n) T)ˣ => ∀ s ∈ S, eval₂ (Int.castRingHom T) (matPt y) s = 0
    let graph := fun (x : (Matrix (Fin m) (Fin m) T)ˣ) (y : (Matrix (Fin n) (Fin n) T)ˣ) =>
      src x ∧ eqsT y ∧ (∀ i, matPt y i = eval₂ ξ (matPt x) (f i)) ∧ (∀ i, matPt x i = eval₂ ξ (matPt y) (h i))
    (∀ x, src x → ∃! y, graph x y) ∧
    (∀ y, eqsT y → ∃! x, graph x y) ∧
    graph 1 1 ∧
    (∀ x y, graph x y → graph x⁻¹ y⁻¹) ∧
    (∀ x y z w, graph x y → graph z w → graph (x * z) (y * w)) := by
  letI : IsDiscreteValuationRing O := hO_dvr
  let inclL : OL →+* E := L.subtype.comp OL.subtype
  have hinclL_inj : Function.Injective inclL := L.subtype_injective.comp OL.subtype_injective
  haveI : CharP OL p := inclL.charP hinclL_inj p
  let emb : H → Bool × Fin m × Fin m → E := fun x k => D.subtype (matPt (ρ x) k)
  have hJ_OL_kill : ∀ (Q : MvPolynomial (Bool × Fin m × Fin m) OL),
      (∀ x : H, eval₂ inclL (emb x) Q = 0) →
      ∀ x : (Matrix (Fin m) (Fin m) T)ˣ,
        (∀ p0 ∈ J, eval₂ (ξ.comp j) (matPt x) p0 = 0) → eval₂ ξ (matPt x) Q = 0 := fun Q hQ x hx => by
    have hmem : Q ∈ Ideal.map (MvPolynomial.map j) J :=
      mem_map_J_of_vanish_OL (Subfield.inclusion hDL) L.subtype L.subtype_injective OE O hO_eq OL hOL_eq
        j (fun r => Subtype.ext (hj_eq r)) b_OL hb_coord hb_li (fun x => matPt (ρ x)) J hJ_iff Q hQ
    refine Submodule.span_induction (fun r hr => ?_) (eval₂_zero _ _)
      (fun u w _ _ hu hw => by rw [eval₂_add, hu, hw, add_zero])
      (fun u r _ hr => by rw [smul_eq_mul, eval₂_mul, hr, mul_zero]) hmem
    rcases hr with ⟨r0, hr0, rfl⟩
    rw [eval₂_map]; exact hx r0 hr0
  have hJ_OL_pair_kill : ∀ (Q : MvPolynomial ((Bool × Fin m × Fin m) ⊕ (Bool × Fin m × Fin m)) OL),
      (∀ x z : H, eval₂ inclL (Sum.elim (emb x) (emb z)) Q = 0) →
      ∀ x z : (Matrix (Fin m) (Fin m) T)ˣ,
        (∀ p0 ∈ J, eval₂ (ξ.comp j) (matPt x) p0 = 0) →
        (∀ p0 ∈ J, eval₂ (ξ.comp j) (matPt z) p0 = 0) → eval₂ ξ (Sum.elim (matPt x) (matPt z)) Q = 0 :=
    fun Q hQ x z hx hz =>
      eval₂_pair_kill_OL (Subfield.inclusion hDL) L.subtype L.subtype_injective OE O hO_eq OL hOL_eq
        (π := π) (fun h0 => hπ_ne (congrArg Subtype.val h0)) hval_D_nat j (fun r => Subtype.ext (hj_eq r))
        b_OL hb_coord hb_li (fun x => matPt (ρ x)) J hJ_iff ξ (matPt x) (matPt z) hx hz Q hQ
  have hI_OL_kill : ∀ (Q : MvPolynomial (Bool × Fin n × Fin n) OL),
      (∀ x : H, eval₂ inclL (matPt (a * sub x * a⁻¹)) Q = 0) →
      ∀ y : (Matrix (Fin n) (Fin n) T)ˣ,
        (∀ s ∈ S, eval₂ (Int.castRingHom T) (matPt y) s = 0) → eval₂ ξ (matPt y) Q = 0 := fun Q hQ y hy => by
    have h1 : ∀ x : H, eval (matPt (a * sub x * a⁻¹)) (MvPolynomial.map inclL Q) = 0 := fun x => by
      simpa [eval_map] using hQ x
    exact eval₂_eq_zero_of_vanish_P (p := p) inclL hinclL_inj S P hP Q
      (fun g hg => by simpa [eval_map] using hvan_aH (MvPolynomial.map inclL Q) h1 g hg) ξ y hy
  have hI_OL_pair_kill : ∀ (Q : MvPolynomial ((Bool × Fin n × Fin n) ⊕ (Bool × Fin n × Fin n)) OL),
      (∀ x z : H, eval₂ inclL (Sum.elim (matPt (a * sub x * a⁻¹)) (matPt (a * sub z * a⁻¹))) Q = 0) →
      ∀ y w : (Matrix (Fin n) (Fin n) T)ˣ,
        (∀ s ∈ S, eval₂ (Int.castRingHom T) (matPt y) s = 0) →
        (∀ s ∈ S, eval₂ (Int.castRingHom T) (matPt w) s = 0) →
        eval₂ ξ (Sum.elim (matPt y) (matPt w)) Q = 0 := fun Q hQ y w hy hw => by
    have h1 : ∀ x z : H, eval (Sum.elim (matPt (a * sub x * a⁻¹)) (matPt (a * sub z * a⁻¹)))
        (MvPolynomial.map inclL Q) = 0 := fun x z => by
      simpa [eval_map] using hQ x z
    exact eval₂_eq_zero_of_vanish_PP (p := p) inclL hinclL_inj S P hP Q
      (fun g hg h0 hh0 => by simpa [eval_map] using hvan_aHH (MvPolynomial.map inclL Q) h1 g hg h0 hh0) ξ y w hy hw
  exact prove_graph_d3 D.subtype O OL inclL hinclL_inj j hj_eq S P hP
    sub hsub hsub_mul hsub_inv hsub_one ρ J hJ_iff a ha_mem_P
    f h hfg T ξ _ _ (MulEquiv.refl _) (MulEquiv.refl _) rfl rfl
    hJ_OL_kill hJ_OL_pair_kill hI_OL_kill hI_OL_pair_kill

private lemma run_steps23_d3
    {p n : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
    (V : ValuationSubring (AlgebraicClosure F))
    [CharP V.valuation.Completion p]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hn : 0 < n)
    (hv : V.comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (hg : ∀ x, x ∈ G ↔ ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure F)) (matPt x) f = 0)
    (hirr : ∀ f h, (∀ g ∈ G, MvPolynomial.eval (matPt g) (f * h) = 0) →
      (∀ g ∈ G, MvPolynomial.eval (matPt g) f = 0) ∨ (∀ g ∈ G, MvPolynomial.eval (matPt g) h = 0))
    (hred : ∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val - 1) ^ n = 0) → N = ⊥)
    (ho : IsOpen (σ.ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)))
    (hs : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ x ∈ G,
      ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (H P : Subgroup (Matrix (Fin n) (Fin n) V.valuation.Completion)ˣ)
    (hP : ∀ z, z ∈ P ↔ ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom V.valuation.Completion) (matPt z) f = 0)
    (hH : ∀ x, x ∈ H ↔
      (∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom V.valuation.Completion) (matPt x) f = 0) ∧
      x.val ∈ closure {a : Matrix (Fin n) (Fin n) V.valuation.Completion | ∃ b : Matrix (Fin n) (Fin n) (AlgebraicClosure F),
        ((∀ i j, IsSeparable F (b i j)) ∧ ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ i j, b (σ g i) (σ g j) = g (b i j)) ∧
        ∀ i j, a i j = (↑(WithVal.toVal V.valuation (b i j)) : V.valuation.Completion)})
    (d : ℕ) (hd : 0 < d) (a : (Matrix (Fin n) (Fin n) V.valuation.Completion)ˣ) (ha_eqs : a ∈ P) :
    let E := V.valuation.Completion
    let OE := (Valued.v (R := E)).valuationSubring
    let D := Subfield.closure (closure (Set.range fun x : F => (↑(WithVal.toVal V.valuation (algebraMap F (AlgebraicClosure F) x)) : E)))
    let O := OE.comap D.subtype
    let q := Nat.card (IsLocalRing.ResidueField O)
    let L := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d) = x})
    let OL := OE.comap L.subtype
    ∃ (π : O) (ι_b : Type) (_ : Fintype ι_b) (b_OL : ι_b → OL),
      Nat.card (IsLocalRing.ResidueField OL) = q ^ d ∧
      IsDiscreteValuationRing O.toSubring ∧
      π.val.val ≠ 0 ∧
      (∀ x : D, x ≠ 0 → ∃ k0 : ℕ, (⟨π.val.val, π.val.2⟩ : D) ^ k0 * x ∈ O.toSubring) ∧
      (∀ x : L, ∃ c : ι_b → D, x.val = ∑ i : ι_b, (c i).val * (b_OL i).val.val ∧
        (x.val ∈ OE ↔ ∀ i : ι_b, (c i).val ∈ OE)) ∧
      (∀ c : ι_b → D, ∑ i : ι_b, (c i).val * (b_OL i).val.val = 0 → ∀ i, c i = 0) ∧
      (∀ Q : MvPolynomial (Bool × Fin n × Fin n) E,
        (∀ x : H, eval (matPt (a * x.val * a⁻¹)) Q = 0) → ∀ g ∈ P, eval (matPt g) Q = 0) ∧
      (∀ Q : MvPolynomial ((Bool × Fin n × Fin n) ⊕ (Bool × Fin n × Fin n)) E,
        (∀ x z : H, eval (Sum.elim (matPt (a * x.val * a⁻¹)) (matPt (a * z.val * a⁻¹))) Q = 0) →
        ∀ g ∈ P, ∀ h0 ∈ P, eval (Sum.elim (matPt g) (matPt h0)) Q = 0) := by
  intro E OE D O q L OL
  haveI : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p (Fact.out : p.Prime).ne_zero
  haveI : CharP (AlgebraicClosure F) p := charP_of_injective_ringHom (algebraMap F (AlgebraicClosure F)).injective p
  haveI : IsAlgClosed E := IAN.closed_inc V
  haveI : Finite (IsLocalRing.ResidueField v.val) := LB4.residue_finite F (ZMod p) v
  obtain ⟨_, π₀, hπ₀_irr, hO_dvr, hO_comp, _, _, hπ₀_lt, hval_D0, hcof0⟩ := complete_dvr_O v V hv
  obtain ⟨_, π, _, _, _, _, _, _, hπ_irr, _, _, _, hOL_ext⟩ := complete_dvr_and_ol_ps_ext v V hv
  letI : IsDiscreteValuationRing O := hO_dvr
  obtain ⟨_, _, _, ι_b, hι_b_fin, b_OL, _, _, _, _, _, hcard_OL, _, _, _, hb_coord, hb_li⟩ := hOL_ext d hd
  obtain ⟨hπ_ne, hπ_lt, hval_D_int, hval_D_nat, hcof⟩ :=
    dvr_assoc_facts_d3 O.toSubring (fun _ => Iff.rfl) π π₀ hπ_irr hπ₀_irr hπ₀_lt hval_D0 hcof0
  obtain ⟨hvan_aH, hvan_aHH⟩ :=
    run_density_d3 V S G σ hn hg hirr hred ho hs H P hP hH
      π hO_dvr hO_comp hπ_irr hπ_ne hπ_lt hval_D_int hcof a ha_eqs
  exact ⟨π, ι_b, hι_b_fin, b_OL, hcard_OL, hO_dvr, hπ_ne, hval_D_nat, hb_coord, hb_li, hvan_aH, hvan_aHH⟩

private lemma run_steps234_d3
    {p n m : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
    (V : ValuationSubring (AlgebraicClosure F))
    [CharP V.valuation.Completion p]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hn : 0 < n)
    (hv : V.comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (hg : ∀ x, x ∈ G ↔ ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure F)) (matPt x) f = 0)
    (hirr : ∀ f h, (∀ g ∈ G, MvPolynomial.eval (matPt g) (f * h) = 0) →
      (∀ g ∈ G, MvPolynomial.eval (matPt g) f = 0) ∨ (∀ g ∈ G, MvPolynomial.eval (matPt g) h = 0))
    (hred : ∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val - 1) ^ n = 0) → N = ⊥)
    (ho : IsOpen (σ.ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)))
    (hs : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ x ∈ G,
      ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (H : Subgroup (Matrix (Fin n) (Fin n) V.valuation.Completion)ˣ) (K' : Subgroup H)
    (hH : ∀ x, x ∈ H ↔
      (∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom V.valuation.Completion) (matPt x) f = 0) ∧
      x.val ∈ closure {a : Matrix (Fin n) (Fin n) V.valuation.Completion | ∃ b : Matrix (Fin n) (Fin n) (AlgebraicClosure F),
        ((∀ i j, IsSeparable F (b i j)) ∧ ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ i j, b (σ g i) (σ g j) = g (b i j)) ∧
        ∀ i j, a i j = (↑(WithVal.toVal V.valuation (b i j)) : V.valuation.Completion)})
    (P : Subgroup (Matrix (Fin n) (Fin n) V.valuation.Completion)ˣ)
    (sub : ∀ x : H, x.val ∈ P)
    (hP : ∀ z, z ∈ P ↔ ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom V.valuation.Completion) (matPt z) f = 0)
    (ρ : H →* (Matrix (Fin m) (Fin m) (Subfield.closure (closure (Set.range fun x : F =>
      (↑(WithVal.toVal V.valuation (algebraMap F (AlgebraicClosure F) x)) : V.valuation.Completion)))))ˣ)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m)
      ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap
        (Subfield.closure (closure (Set.range fun x : F =>
          (↑(WithVal.toVal V.valuation (algebraMap F (AlgebraicClosure F) x)) : V.valuation.Completion)))).subtype)))
    (hJ_iff : ∀ f, f ∈ J ↔ ∀ x : H, MvPolynomial.eval₂
      ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap
        (Subfield.closure (closure (Set.range fun x : F =>
          (↑(WithVal.toVal V.valuation (algebraMap F (AlgebraicClosure F) x)) : V.valuation.Completion)))).subtype).subtype
      (matPt (ρ x)) f = 0)
    (hK'_iff : ∀ x : H, x ∈ K' ↔ ∀ i : Bool × Fin m × Fin m, matPt (ρ x) i ∈
      (Valued.v (R := V.valuation.Completion)).valuationSubring.comap
        (Subfield.closure (closure (Set.range fun x : F =>
          (↑(WithVal.toVal V.valuation (algebraMap F (AlgebraicClosure F) x)) : V.valuation.Completion)))).subtype)
    (d : ℕ) (hd : 0 < d) (a : (Matrix (Fin n) (Fin n) V.valuation.Completion)ˣ) (ha_eqs : a ∈ P) :
    let E := V.valuation.Completion
    let OE := (Valued.v (R := E)).valuationSubring
    let D := Subfield.closure (closure (Set.range fun x : F => (↑(WithVal.toVal V.valuation (algebraMap F (AlgebraicClosure F) x)) : E)))
    let O := OE.comap D.subtype
    let q := Nat.card (IsLocalRing.ResidueField O)
    let L := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d) = x})
    let OL := OE.comap L.subtype
    let inclL := L.subtype.comp OL.subtype
    let Z := fun r0 : ℕ => Bool × Fin r0 × Fin r0
    let emb := fun (x : H) (i : Z m) => D.subtype (matPt (ρ x) i)
    ∀ (f : Z n → MvPolynomial (Z m) OL) (h : Z m → MvPolynomial (Z n) OL),
    (∀ x : H,
      (∀ i, matPt (a * x.val * a⁻¹) i = eval₂ inclL (emb x) (f i)) ∧
      (∀ i, emb x i = eval₂ inclL (matPt (a * x.val * a⁻¹)) (h i))) →
    Nat.card (IsLocalRing.ResidueField OL) = q ^ d ∧
    ∃ (j : O →+* OL),
      (∀ t : O, inclL (j t) = D.subtype (O.subtype t)) ∧
      (∀ s ∈ S, eval₂ (Int.castRingHom E) (matPt a) s = 0) ∧
      (∀ x : H,
        let y := a * x.val * a⁻¹
        (∀ s ∈ S, eval₂ (Int.castRingHom E) (matPt y) s = 0) ∧
        (∀ i, matPt y i = eval₂ inclL (emb x) (f i)) ∧
        (∀ i, emb x i = eval₂ inclL (matPt y) (h i)) ∧
        (x ∈ K' ↔ ∀ i, matPt y i ∈ OE)) ∧
      ∀ (T : Type) [Field T] (ξ : OL →+* T),
        let U := (Matrix (Fin m) (Fin m) T)ˣ
        let V₀ := (Matrix (Fin n) (Fin n) T)ˣ
        let src := fun x : U => ∀ p0 ∈ J, eval₂ (ξ.comp j) (matPt x) p0 = 0
        let eqsT := fun y : V₀ => ∀ s ∈ S, eval₂ (Int.castRingHom T) (matPt y) s = 0
        let graph := fun (x : U) (y : V₀) =>
          src x ∧ eqsT y ∧ (∀ i, matPt y i = eval₂ ξ (matPt x) (f i)) ∧ (∀ i, matPt x i = eval₂ ξ (matPt y) (h i))
        (∀ x, src x → ∃! y, graph x y) ∧
        (∀ y : V₀, eqsT y → ∃! x, graph x y) ∧
        graph 1 1 ∧
        (∀ x y, graph x y → graph x⁻¹ y⁻¹) ∧
        ∀ x y z w, graph x y → graph z w → graph (x * z) (y * w) := by
  intro E OE D O q L OL inclL Z emb f h hfg
  haveI : Finite (IsLocalRing.ResidueField v.val) := by
    haveI : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p (Fact.out : p.Prime).ne_zero
    exact LB4.residue_finite F (ZMod p) v
  obtain ⟨π, ι_b, hι_b_fin, b_OL, hcard_OL, hO_dvr, hπ_ne, hval_D_nat, hb_coord, hb_li, hvan_aH, hvan_aHH⟩ :=
    run_steps23_d3 v V S G σ hn hv hg hirr hred ho hs H P hP hH d hd a ha_eqs
  letI : Fintype ι_b := hι_b_fin
  have hDL : D ≤ L := fun _ hx => Subfield.subset_closure (Or.inl ⟨⟨_, hx⟩, rfl⟩)
  let j : O →+* OL := (Subfield.inclusion hDL).comp O.subtype |>.codRestrict OL (fun x => x.2)
  refine ⟨hcard_OL, j, fun _ => rfl, (hP a).mp ha_eqs, fun x => ?_, fun T _ ξ => ?_⟩
  · have hmemP : a * x.val * a⁻¹ ∈ P := P.mul_mem (P.mul_mem ha_eqs (sub x)) (P.inv_mem ha_eqs)
    refine ⟨(hP _).mp hmemP, (hfg x).1, (hfg x).2, ?_⟩
    constructor
    · intro hx i
      change matPt (a * x.val * a⁻¹) i ∈ OE
      rw [(hfg x).1 i]
      exact eval₂_mem_subring OE.toSubring inclL (emb x) (fun r => r.2) (fun j0 => (hK'_iff x).mp hx j0) (f i)
    · intro hy; refine (hK'_iff x).mpr fun i => ?_
      change emb x i ∈ OE
      rw [(hfg x).2 i]
      exact eval₂_mem_subring OE.toSubring inclL (matPt (a * x.val * a⁻¹)) (fun r => r.2) (fun j0 => hy j0) (h i)
  · haveI : IsAlgClosed E := IAN.closed_inc V
    exact finish_graph_d3 OE D L hDL O.toSubring hO_dvr (fun _ => Iff.rfl) OL.toSubring (fun _ => Iff.rfl) j (fun _ => rfl)
      π hπ_ne hval_D_nat b_OL hb_coord hb_li S P hP
      (fun x : H => x.val) (fun x => sub x) (fun _ _ => rfl) (fun _ => rfl) rfl
      ρ J hJ_iff a ha_eqs hvan_aH hvan_aHH f h hfg T ξ

end
end V4UIMC

theorem Conjectures.LanglandsBridges.V4UnramifiedIntegralModelComparison : (by
  classical
  exact
    ∀ (p n : ℕ) [Fact p.Prime] (F : Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let I := Fin n
    let M := fun R : Type => Matrix I I R
    let Z := fun m : ℕ => Bool × Fin m × Fin m
    let pt := fun {R : Type} [Field R] {m : ℕ} (x : (Matrix (Fin m) (Fin m) R)ˣ) (i : Z m) =>
      if i.1 then x.val i.2.1 i.2.2 else x.inv i.2.1 i.2.2
    ∀ (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
      (V : ValuationSubring B) (S : Set (MvPolynomial (Z n) ℤ))
      (G : Subgroup (M B)ˣ) (σ : Γ →* Equiv.Perm I),
    let E := V.valuation.Completion
    let OE := (Valued.v (R := E)).valuationSubring
    let inc := fun x : B => (↑(WithVal.toVal V.valuation x) : E)
    let D := Subfield.closure (closure (Set.range fun x : F => inc (algebraMap F B x)))
    let O := OE.comap D.subtype
    let κ := IsLocalRing.ResidueField O
    let k := AlgebraicClosure κ
    let red := (algebraMap κ k).comp (IsLocalRing.residue O)
    let eqs := fun {R : Type} [Field R] (g : (M R)ˣ) =>
      ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom R) (pt g) f = 0
    let van := fun f : MvPolynomial (Z n) B => ∀ g ∈ G, MvPolynomial.eval (pt g) f = 0
    let desc := fun a : M B => (∀ i j, IsSeparable F (a i j)) ∧
      ∀ g : Γ, ∀ i j, a (σ g i) (σ g j) = g (a i j)
    let loc := closure {a : M E | ∃ b, desc b ∧ ∀ i j, a i j = inc (b i j)}
    0 < n → V.comap (algebraMap F B) = v.val →
    (∀ x, x ∈ G ↔ eqs x) →
    (∀ f h, van (f*h) → van f ∨ van h) →
    (∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val - 1)^n = 0) → N = ⊥) →
    IsOpen (σ.ker : Set Γ) →
    (∀ g : Γ, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j) →
    (∀ g ∈ V.inertiaSubgroup F, σ g.val = 1) →
    ∀ (H : Subgroup (M E)ˣ) (K' : Subgroup H),
    (∀ x, x ∈ H ↔ eqs x ∧ x.val ∈ loc) →
    ∀ (m : ℕ) (ρ : H →* (Matrix (Fin m) (Fin m) D)ˣ)
      (J : Ideal (MvPolynomial (Z m) O))
      (R : Subgroup (Matrix (Fin m) (Fin m) k)ˣ),
    let fiber := Ideal.map (MvPolynomial.map red) J
    let emb := fun (x : H) (i : Z m) => D.subtype (pt (ρ x) i)
    0 < m →
    (∀ i : Z m, ∃ f : MvPolynomial (Z n) E,
      ∀ x : H, emb x i = MvPolynomial.eval (pt x.val) f) →
    (∀ i : Z n, ∃ f : MvPolynomial (Z m) E,
      ∀ x : H, pt x.val i = MvPolynomial.eval (emb x) f) →
    (∀ f, f ∈ J ↔ ∀ x : H, MvPolynomial.eval₂ O.subtype (pt (ρ x)) f = 0) →
    fiber.IsPrime →
    (∀ y, y ∈ R ↔ ∀ f ∈ fiber, MvPolynomial.eval (pt y) f = 0) →
    (∀ N : Subgroup R, N.Normal → (∀ x ∈ N, (x.val.val - 1)^m = 0) → N = ⊥) →
    (∀ x : H, x ∈ K' ↔ ∀ i : Z m, pt (ρ x) i ∈ O) →
    ∃ d : ℕ,
      let q := Nat.card κ
      let L := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d) = x})
      let OL := OE.comap L.subtype
      let inclL := L.subtype.comp OL.subtype
      0 < d ∧ Nat.card (IsLocalRing.ResidueField OL) = q ^ d ∧
      ∃ (j : O →+* OL) (a : (M E)ˣ)
        (f : Z n → MvPolynomial (Z m) OL) (h : Z m → MvPolynomial (Z n) OL),
        (∀ t : O, inclL (j t) = D.subtype (O.subtype t)) ∧ eqs a ∧
        (∀ x : H,
          let y := a*x.val*a⁻¹
          eqs y ∧
          (∀ i, pt y i = MvPolynomial.eval₂ inclL (emb x) (f i)) ∧
          (∀ i, emb x i = MvPolynomial.eval₂ inclL (pt y) (h i)) ∧
          (x ∈ K' ↔ ∀ i, pt y i ∈ OE)) ∧
        ∀ (T : Type) [Field T] (ξ : OL →+* T),
          let U := (Matrix (Fin m) (Fin m) T)ˣ
          let V₀ := (M T)ˣ
          let src := fun x : U => ∀ p ∈ J, MvPolynomial.eval₂ (ξ.comp j) (pt x) p = 0
          let graph := fun (x : U) (y : V₀) =>
            src x ∧ eqs y ∧
            (∀ i, pt y i = MvPolynomial.eval₂ ξ (pt x) (f i)) ∧
            (∀ i, pt x i = MvPolynomial.eval₂ ξ (pt y) (h i))
          (∀ x, src x → ∃! y, graph x y) ∧
          (∀ y : V₀, eqs y → ∃! x, graph x y) ∧
          graph 1 1 ∧
          (∀ x y, graph x y → graph x⁻¹ y⁻¹) ∧
          ∀ x y z w, graph x y → graph z w → graph (x*z) (y*w)) := by
  classical
  open MvPolynomial V4UMPA V4UIMC in
  intro p n hp F fF alg ff B Γ I M Z pt v V S G σ E OE in0 D O κ k red eqs van desc loc
    hn hv hg hirr hred ho hs hi H K' hH m ρ J R fiber emb
    hm hf_fwd hf_bwd hJ_iff hfib_prime hR_eq hR_red hK'_iff
  haveI : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  haveI : CharP B p := charP_of_injective_ringHom (algebraMap F B).injective p
  haveI : CharP E p := charP_of_injective_ringHom (IAN.inc V).injective p
  haveI : IsAlgClosed E := IAN.closed_inc V
  haveI : Finite (IsLocalRing.ResidueField v.val) := LB4.residue_finite F (ZMod p) v
  -- 1. Apply Domino 1 and IAN inner normalization.
  obtain ⟨P, sub, e, hP, he_poly, hf_poly, d₀, hd₀, f₀, h₀, hfg₀⟩ :=
    Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism
      p n F v V S G σ hn hv hg hirr hred ho hs hi H hH m ρ J R
      hm hf_fwd hf_bwd hJ_iff hfib_prime hR_eq hR_red
  letI : Algebra B E := (IAN.inc V).toAlgebra
  have hq_ex : ∃ t : ℕ, Nat.card κ = p ^ t := IAN.count_res p V (algebraMap F B) v.val hv
  choose P₁ h₁_e using he_poly
  choose P₂ h₂_e using hf_poly
  have he' : IAN.Pol (G := P) e := ⟨P₁, fun x i => h₁_e i x⟩
  have hf' : IAN.Pol (G := P) e.symm := ⟨P₂, fun x i => h₂_e i x⟩
  obtain ⟨l, hl, a₀, A, hb, hc, ht, ha₀⟩ := IAN.extend_norm p hP hg hirr hred e he' hf'
  obtain ⟨d, hd, a, f, h, ha_eqs, hfg⟩ :=
    IAN.transform p hP OE D (Nat.card κ) hq_ex H sub emb e l hl a₀ A hb hc ht ha₀ d₀ hd₀ f₀ h₀ hfg₀
  -- 2-4. Factor DVR basis, density, and all 5 fiber-graph laws into `run_steps234_d3`.
  obtain ⟨hcard_OL, j, hj_eq, ha_s, hx_iff, hgraph⟩ :=
    V4UIMC.run_steps234_d3 v V S G σ hn hv hg hirr hred ho hs H K' hH P sub hP
      ρ J hJ_iff hK'_iff d hd a ha_eqs f h hfg
  exact ⟨d, hd, hcard_OL, j, a, f, h, hj_eq, ha_s, hx_iff, hgraph⟩
