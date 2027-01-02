import Mathlib
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.Envelope
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.Forms
import Conjectures.LanglandsBridges.V4TwistedSatakeSectionConvolution.Weyl
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.Reduction

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs on GitHub (Goldbach contributors).
Verified source files and SHA-256 digests
lean/Conjectures/LanglandsBridges/V4OnePlaceSiegelCover/Descent.lean 4b360235ccf789e0f16351598a2356fca059e2a84736924c194ab0bcb0bc4164
Modifications for this proof: renamed the overlapping C3, PI or InnerForms namespaces where applicable,
selected lemmas needed for this argument and adjusted their imports and references.
Licensed under Apache-2.0, see LICENSE in the root of goldbach-proofs.
https://www.apache.org/licenses/LICENSE-2.0
-/
open LocalGeo100
/-!
Descent of the permuted matrix model over the function field.
The arguments use EnvB.fixedSpan and RadA.extendInj from the registered V4
modules and InnerFormsIntegral100.change_span, change_ideal and chart_cut from
GeneralizedRamanujan.InnerAdelicPresentation. The Frobenius descent applies
to the full vanishing ideal. The final results compare the local groups
and their integral levels under the change of basis.
-/

section
namespace SieD
noncomputable section
open TMA EnvB Field
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
variable {σ : G F →* Equiv.Perm I}

def Col (σ : G F →* Equiv.Perm I) (j : I) (x : I → B F) : Prop :=
  fixed σ x ∧ ∀ i, x i ≠ 0 → ∃ g, σ g j = i

lemma spanCol (p : ℕ) [Fact p.Prime] [CharP F p] (ho : IsOpen (σ.ker : Set (G F)))
    (j : I) : Pi.single j 1 ∈ Submodule.span (B F) {x | Col σ j x} := by
  classical
  obtain ⟨L,hL,hsl,hl⟩ := RadA.finitePart p ho
  let W := L →ₐ[F] B F
  let : Fintype W := Fintype.ofFinite _
  choose l h using RadA.lifts L
  let y : W → I → B F := fun a => Pi.single (σ (l a) j) (1 : B F)
  have hy (a : W) (z : L) : a z ∈ EnvB.sc F := by
    rw [← h]
    exact gSep _ _ (mem_separableClosure_iff.mpr (hsl z))
  have eq : σ (l L.val) = 1 := (agree hl (h:=1) (h L.val)).trans (map_one _)
  have ey : y L.val = Pi.single j (1 : B F) := by simp [y,eq]
  rw [←ey]
  apply orbitIncl _ L y
  intro t
  apply Submodule.subset_span
  change Col σ j _
  rw [show (∑ a : W, a t • y a) = fun i => ∑ a : W, (a t • y a) i by
    funext i;rw [Finset.sum_apply]]
  constructor
  · apply fixedSum
    · intro a i
      simp only [y,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
      split <;> simp [hy,zero_mem]
    intro g
    let e := (AlgEquiv.refl : (↥L) ≃ₐ[F] (↥L)).arrowCongr g
    refine ⟨e,fun a i => ?_⟩
    have re : σ (l (e a)) = σ g * σ (l a) := by
      rw [←map_mul]
      apply agree hl
      intro z
      rw [AlgEquiv.mul_apply,h,h]
      rfl
    have he : e a t = g (a t) := rfl
    simp [y,re,Equiv.Perm.mul_apply,Pi.single_apply,he,apply_ite g]
  · intro i hi
    by_contra hn
    apply hi
    apply Finset.sum_eq_zero
    intro a _
    have ne : i ≠ σ (l a) j := fun h => hn ⟨l a,h.symm⟩
    simp [y,ne]

lemma detImprove (A : M I (B F)) (hd : A.det ≠ 0) (j : I)
    (hj : ∀ i, A i j = (1 : M I (B F)) i j)
    (h : Pi.single j 1 ∈ Submodule.span (B F) {x | Col σ j x}) :
    ∃ x, Col σ j x ∧ (A.updateCol j x).det ≠ 0 := by
  by_contra! hn
  let d : (I → B F) →ₗ[B F] B F :=
    { toFun := fun x => (A.updateCol j x).det
      map_add' := Matrix.det_updateCol_add A j
      map_smul' := Matrix.det_updateCol_smul A j }
  have hz : Submodule.span (B F) {x | Col σ j x} ≤ LinearMap.ker d :=
    Submodule.span_le.mpr (fun x hx => hn x hx)
  have eq : Pi.single j (1 : B F) = fun i => A i j := by
    funext i
    rw [hj,Matrix.one_apply,Pi.single_apply]
  have hc : (A.updateCol j (Pi.single j 1)).det = 0 := hz h
  rw [eq,Matrix.updateCol_eq_self] at hc
  exact hd hc

theorem basis (p : ℕ) [Fact p.Prime] [CharP F p]
    (σ : G F →* Equiv.Perm I) (ho : IsOpen (σ.ker : Set (G F))) :
    ∃ c : U I (B F), (∀ i j, IsSeparable F (c.val i j)) ∧
      (∀ g i j, c.val (σ g i) j = g (c.val i j)) ∧
      (∀ i j, c.val i j ≠ 0 → ∃ g, σ g j = i) := by
  have main (s : Finset I) : ∃ A : M I (B F), A.det ≠ 0 ∧
      (∀ j ∈ s, Col σ j (fun i => A i j)) ∧ ∀ j ∉ s, ∀ i, A i j = (1 : M I (B F)) i j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by simp,by simp,by simp⟩
    | @insert j s hj ih =>
      obtain ⟨A,hd,hc,hi⟩ := ih
      obtain ⟨x,hx,he⟩ := detImprove A hd j (hi j hj) (spanCol p ho j)
      refine ⟨A.updateCol j x,he,?_,?_⟩
      · intro k hk
        by_cases h : k = j
        · subst k
          simpa only [Matrix.updateCol_self] using hx
        · simp only [Matrix.updateCol_ne h]
          exact hc k ((Finset.mem_insert.mp hk).resolve_left h)
      · intro k hk i
        rw [Finset.mem_insert,not_or] at hk
        rw [Matrix.updateCol_ne hk.1,hi k hk.2]
  obtain ⟨A,hd,hc,_⟩ := main Finset.univ
  have h (j : I) := hc j (Finset.mem_univ _)
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A hd,
    fun i j => mem_separableClosure_iff.mp ((h j).1.1 i),
    fun g i j => (h j).1.2 g i,fun i j => (h j).2 i⟩

variable {c : U I (B F)}

lemma gal_inv (hc : ∀ g i j, c.val (σ g i) j = g (c.val i j)) (g : G F) :
    g.toRingEquiv.toRingHom.mapMatrix c.inv = c.inv.submatrix id (σ g) := by
  let f : M I (B F) →+* M I (B F) := g.toRingEquiv.toRingHom.mapMatrix
  have he : f c.val = c.val.submatrix (σ g) id := Matrix.ext (fun i j => (hc g i j).symm)
  change f c.inv = _
  have hv : f c.val * f c.inv = 1 := by rw [←map_mul,c.val_inv,map_one]
  have hw : f c.val * c.inv.submatrix id (σ g) = 1 := by
    rw [he,Matrix.submatrix_mul _ _ (σ g) id (σ g) Function.bijective_id |>.symm,
      c.val_inv,Matrix.submatrix_one_equiv]
  exact (Matrix.inv_eq_right_inv hv).symm.trans (Matrix.inv_eq_right_inv hw)

lemma gal_conj (hc : ∀ g i j, c.val (σ g i) j = g (c.val i j)) (g : G F)
    (x : M I (B F)) :
    g.toRingEquiv.toRingHom.mapMatrix (c.val*x*c.inv) =
      (c.val*g.toRingEquiv.toRingHom.mapMatrix x*c.inv).submatrix (σ g) (σ g) := by
  have he : g.toRingEquiv.toRingHom.mapMatrix c.val = c.val.submatrix (σ g) id :=
    Matrix.ext (fun i j => (hc g i j).symm)
  rw [map_mul,map_mul,he,gal_inv hc g,
    Matrix.submatrix_mul _ c.inv (σ g) id (σ g) Function.bijective_id,
    Matrix.submatrix_mul c.val _ (σ g) id id Function.bijective_id]
  rfl

lemma sep_inv (hs : ∀ i j, IsSeparable F (c.val i j)) : ∀ i j, IsSeparable F (c.inv i j) := by
  let K := separableClosure F (B F)
  let y : M I K := Matrix.of fun i j => ⟨c.val i j,mem_separableClosure_iff.mpr (hs i j)⟩
  let e := algebraMap K (B F)
  have hd : (e.mapMatrix y).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp c.isUnit).ne_zero
  have he : c.inv = e.mapMatrix y⁻¹ :=
    (Matrix.inv_eq_right_inv c.val_inv).symm.trans (TMA.minv e y hd).2
  rw [he]
  exact fun i j => mem_separableClosure_iff.mp (y⁻¹ i j).property

omit [DecidableEq I] in
lemma sep_mul {x y : M I (B F)} (hx : ∀ i j, IsSeparable F (x i j))
    (hy : ∀ i j, IsSeparable F (y i j)) : ∀ i j, IsSeparable F ((x*y) i j) := by
  intro i j
  rw [Matrix.mul_apply,←mem_separableClosure_iff]
  exact sum_mem fun k _ => mul_mem (mem_separableClosure_iff.mpr (hx i k))
    (mem_separableClosure_iff.mpr (hy k j))

theorem rational_iff (hs : ∀ i j, IsSeparable F (c.val i j))
    (hc : ∀ g i j, c.val (σ g i) j = g (c.val i j)) (x : M I (B F)) :
    fixM (fun _ => 1) σ x ↔
      ∃ y : M I F, x = c.val * (algebraMap F (B F)).mapMatrix y * c.inv := by
  rw [RadA.fix_eq]
  constructor
  · intro h
    let z := c.inv * x * c.val
    have hz : ∀ i j, IsSeparable F (z i j) := sep_mul (sep_mul (sep_inv hs) h.1) hs
    have he : c.val*z*c.inv = x := by
      unfold z
      rw [←mul_assoc,←mul_assoc,c.val_inv,one_mul,mul_assoc,c.val_inv,mul_one]
    have hg (g : G F) : g.toRingEquiv.toRingHom.mapMatrix z = z := by
      have h' : g.toRingEquiv.toRingHom.mapMatrix x = x.submatrix (σ g) (σ g) :=
        Matrix.ext fun i j => (h.2 g i j).symm
      have h'' := gal_conj hc g z
      rw [he,h'] at h''
      have e : c.val * g.toRingEquiv.toRingHom.mapMatrix z * c.inv = x := by
        ext i j
        obtain ⟨u,rfl⟩ := (σ g).surjective i
        obtain ⟨v,rfl⟩ := (σ g).surjective j
        exact congrArg (fun m : M I (B F) => m u v) h''.symm
      apply c.isUnit.mul_right_inj.mp
      exact c⁻¹.isUnit.mul_left_inj.mp (e.trans he.symm)
    choose y hy using fun i j => TMA.rational (hz i j)
      (fun g => congrArg (fun m : M I (B F) => m i j) (hg g))
    have ey : (algebraMap F (B F)).mapMatrix (Matrix.of y) = z := Matrix.ext hy
    exact ⟨Matrix.of y,by rw [ey,he]⟩
  · rintro ⟨y,rfl⟩
    let z := (algebraMap F (B F)).mapMatrix y
    have hz : ∀ i j, IsSeparable F (z i j) := fun i j =>
      mem_separableClosure_iff.mp (IntermediateField.algebraMap_mem _ (y i j))
    refine ⟨sep_mul (sep_mul hs hz) (sep_inv hs),?_⟩
    intro g i j
    have h : g.toRingEquiv.toRingHom.mapMatrix z = z :=
      Matrix.ext fun u v => g.commutes (y u v)
    have hh := gal_conj hc g z
    rw [h] at hh
    exact congrArg (fun m : M I (B F) => m i j) hh.symm

end
end SieD
end

section
namespace SieD
noncomputable section
open TMA EnvB Field
open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100
open MvPolynomial
variable {F K L I : Type} [Field F] [Field K] [Field L] [Fintype I] [DecidableEq I]
variable {n : ℕ}

lemma descendFrob {T : Type} (p : ℕ) [Fact p.Prime] [CharP K p] (ι : F →+* K)
    (V J : Ideal (MvPolynomial T K))
    (hF : ∀ f ∈ V, MvPolynomial.map (frobenius K p) f ∈ V)
    (hι : ∀ f : MvPolynomial T F, MvPolynomial.map ι f ∈ V → MvPolynomial.map ι f ∈ J) :
    V ≤ J := by
  classical
  intro f hf
  generalize he : f.support.card = m
  induction m using Nat.strong_induction_on generalizing f with
  | ind m ih =>
    by_cases hz : f = 0
    · rw [hz]
      exact J.zero_mem
    obtain ⟨a,ha⟩ := support_nonempty.mpr hz
    have hn := mem_support_iff.mp ha
    let q := (f.coeff a)⁻¹ • f
    have hq : q ∈ V := by
      rw [show q = _ from smul_eq_C_mul f (f.coeff a)⁻¹]
      exact V.mul_mem_left _ hf
    have hq' : q.support ⊆ f.support := support_smul
    have ha' : q.coeff a = 1 := by rw [show q = _ from smul_eq_C_mul f (f.coeff a)⁻¹,
      coeff_C_mul,inv_mul_cancel₀ hn]
    suffices h : q ∈ J by
      have hm := J.mul_mem_left (C (f.coeff a)) h
      rwa [show q = _ from smul_eq_C_mul f (f.coeff a)⁻¹,←mul_assoc,←map_mul,
        mul_inv_cancel₀ hn,map_one,one_mul] at hm
    let d := q - MvPolynomial.map (frobenius K p) q
    have hd : d ∈ V := V.sub_mem hq (hF q hq)
    have hd' : d.support ⊆ q.support := (support_sub T _ _).trans
      (Finset.union_subset (Finset.Subset.refl _) (support_map_subset _ _))
    have da : d.coeff a = 0 := by simp [d,coeff_map,ha']
    have hless (u : MvPolynomial T K) (hu : u ∈ V) (hus : u.support ⊆ f.support)
        (b : T →₀ ℕ) (hb : b ∈ f.support) (hu0 : u.coeff b = 0) : u ∈ J := by
      have hl : u.support.card < m := by
        rw [←he]
        exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hus).mpr
          ⟨b,hb,fun h => (mem_support_iff.mp h) hu0⟩)
      exact ih _ hl hu rfl
    have dj : d ∈ J := hless d hd (hd'.trans hq') a ha da
    by_cases h0 : d = 0
    · have hx : q ∈ Set.range (MvPolynomial.map ι) := by
        rw [mem_range_map_iff_coeffs_subset]
        intro z hz
        obtain ⟨b,_,rfl⟩ := mem_coeffs_iff.mp hz
        have hb : frobenius K p (q.coeff b) = q.coeff b := by
          rw [←coeff_map]
          exact congrArg (fun z : MvPolynomial T K => z.coeff b) (sub_eq_zero.mp h0).symm
        exact RingHom.mem_fieldRange.mp
          ((show (⊥ : Subfield K) ≤ ι.fieldRange from bot_le)
            ((Subfield.mem_bot_iff_pow_eq_self K p).mpr hb))
      obtain ⟨t,ht⟩ := hx
      rw [←ht] at hq ⊢
      exact hι _ hq
    obtain ⟨b,hb⟩ := support_nonempty.mpr h0
    let s := q.coeff b / d.coeff b
    have hs : s • d ∈ V := by rw [smul_eq_C_mul];exact V.mul_mem_left _ hd
    have hj : s • d ∈ J := by rw [smul_eq_C_mul];exact J.mul_mem_left _ dj
    have hz' : (q - s • d).coeff b = 0 := by
      rw [coeff_sub,coeff_smul b s d,smul_eq_mul,div_mul_cancel₀ _ (mem_support_iff.mp hb),sub_self]
    have hs' : (q - s • d).support ⊆ f.support :=
      (support_sub T _ _).trans (Finset.union_subset hq' (support_smul.trans (hd'.trans hq')))
    exact (sub_add_cancel q (s • d)) ▸ J.add_mem
      (hless _ (V.sub_mem hq hs) hs' b (hq' (hd' hb)) hz') hj

lemma eval_natural {R D : Type} [CommRing R] [CommRing D]
    (e : R →+* D) (f : K →+* R) (x : ICv.G I R) (q : MvPolynomial (ICv.Z I) K) :
    e (eval₂ f (ICv.coord x) q) = eval₂ (e.comp f) (ICv.coord (ICv.mp e x)) q := by
  have h : e ∘ ICv.coord x = ICv.coord (ICv.mp e x) := by
    funext i
    rw [Function.comp_apply]
    unfold ICv.coord
    split <;> rfl
  rw [eval₂_comp_left,h]

lemma eval_lift [IsAlgClosed K] {S : Set (MvPolynomial (ICv.Z I) ℤ)}
    {G₀ : Subgroup (U I K)} (hG : ∀ x, x ∈ G₀ ↔ ICv.good S x)
    (ι : K →+* L) (q : MvPolynomial (ICv.Z I) K)
    (hq : ∀ x ∈ G₀, eval (ICv.coord x) q = 0) (x : U I L) (hx : ICv.good S x) :
    eval₂ ι (ICv.coord x) q = 0 := by
  classical
  by_contra hn
  let _ := ι.toAlgebra
  let z := eval₂ ι (ICv.coord x) q
  let D := insert z⁻¹ (Set.range (ICv.coord x))
  let A := Algebra.adjoin K D
  have : Algebra.FiniteType K A := Algebra.FiniteType.adjoin_of_finite
    ((Set.finite_range _).insert _)
  let a := A.val.toRingHom
  have ai : Function.Injective a := Subtype.val_injective
  obtain ⟨y,hy⟩ := ICv.lift A x (fun t => Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Set.mem_range_self t)))
  have cy : ICv.good S y := fun f hf => ai (by rw [ICv.evmap,hy,hx _ hf,map_zero])
  obtain ⟨ψ⟩ := RadA.spPoint K A
  let b := ψ.toRingHom
  have gy := (hG _).mpr (ICv.go b cy)
  let t := eval₂ (algebraMap K A) (ICv.coord y) q
  have he : a t = z := by
    rw [show t = _ from rfl,eval_natural,show ICv.mp a y = x from hy]
    rfl
  have hb : b t = 0 := by
    unfold t
    rw [eval_natural,show b.comp (algebraMap K A) = RingHom.id K from RingHom.ext ψ.commutes]
    exact hq _ gy
  let r : A := ⟨z⁻¹, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have hu : t*r = 1 := ai (by rw [map_mul,he,map_one];exact mul_inv_cancel₀ hn)
  have h := congrArg b hu
  rw [map_mul,hb,zero_mul,map_one] at h
  exact zero_ne_one h

lemma frob_stable (p : ℕ) [Fact p.Prime] [CharP K p] [IsAlgClosed K]
    {S : Set (MvPolynomial (ICv.Z I) ℤ)} {G₀ : Subgroup (U I K)}
    (hG : ∀ x, x ∈ G₀ ↔ ICv.good S x) :
    ∀ f ∈ vanI (pts G₀), MvPolynomial.map (frobenius K p) f ∈ vanI (pts G₀) := by
  intro f hf
  apply EnvB.memI.mpr
  intro x hx
  let e := frobeniusEquiv K p
  let y := ICv.mp e.symm.toRingHom x
  have hy : y ∈ G₀ := (hG _).mpr (ICv.go _ ((hG _).mp hx))
  have he : ICv.mp (frobenius K p) y = x := by
    apply Units.ext
    exact Matrix.ext (fun i j => e.apply_symm_apply (x.val i j))
  have hv : eval₂ (RingHom.id K) (ICv.coord y) f = 0 := by
    simpa only [aeval_eq_eval] using! (EnvB.memI.mp hf y hy)
  have hz := eval_natural (frobenius K p) (RingHom.id K) y f
  rw [he,hv,map_zero,RingHom.comp_id] at hz
  rw [aeval_eq_eval,MvPolynomial.eval_map]
  exact hz.symm

end
end SieD
end

section
namespace SieD
noncomputable section
open TMA EnvB Field IntermediateField
open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100
open MvPolynomial hiding map
open Matrix.GeneralLinearGroup InnerFormsIntegral100
variable {F K L : Type} [Field F] [Field K] [Field L] {n : ℕ}
variable {σ : G F →* Equiv.Perm (Fin n)} {c : MatGroup n (B F)}
variable {S : Set (MvPolynomial (MatrixSlot n) ℤ)} {G₀ : Subgroup (MatGroup n (B F))}

def chart (G₀ : Subgroup (MatGroup n (B F))) (c : MatGroup n (B F)) :=
  {x : MatGroup n (B F) | c * x * c⁻¹ ∈ G₀}

lemma chart_stable (hG : ∀ x, x ∈ G₀ ↔ ICv.good S x)
    (hp : ∀ g : G F, ∀ x ∈ G₀, ∃ y ∈ G₀, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hc : ∀ g i j, c.val (σ g i) j = g (c.val i j))
    (g : G F) (x) (hx : x ∈ chart G₀ c) :
    map g.toRingEquiv.toRingHom x ∈ chart G₀ c := by
  let f := g.toRingEquiv.toRingHom
  let z := c*x*c⁻¹
  have ha : ICv.mp f z ∈ G₀ := (hG _).mpr (ICv.go _ ((hG z).mp hx))
  obtain ⟨y,hy,he⟩ := hp g _ ha
  suffices h : c * map f x * c⁻¹ = y by
    change c * map f x * c⁻¹ ∈ G₀
    rwa [h]
  apply Units.ext
  ext i j
  obtain ⟨u,rfl⟩ := (σ g).surjective i
  obtain ⟨v,rfl⟩ := (σ g).surjective j
  rw [he]
  exact congrArg (fun m : M (Fin n) (B F) => m u v) (gal_conj hc g x.val).symm

lemma chart_span (p : ℕ) [Fact p.Prime] [CharP F p] (hG : ∀ x, x ∈ G₀ ↔ ICv.good S x)
    (hs : SepEntries c)
    (ht : ∀ (g : G F) x, x ∈ chart G₀ c → map g.toRingEquiv.toRingHom x ∈ chart G₀ c) :
    vanI (EnvB.pts G₀) ≤ Ideal.comap (changeVars c c⁻¹) (extIdeal (chart G₀ c)) := by
  let A := B F
  let s := Set.range (fun t : Fin n × Fin n => c.val t.1 t.2)
  let E := IntermediateField.adjoin F s
  have : Finite s := Set.finite_range _
  have : FiniteDimensional F E := finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have : Algebra.IsSeparable F E := by
    apply (le_separableClosure_iff F A E).mp
    apply adjoin_le_iff.mpr
    rintro _ ⟨t,rfl⟩
    exact mem_separableClosure_iff.mpr (hs _ _)
  obtain ⟨v,hv⟩ := lift_matrix E.val.toRingHom c (fun i j =>
    ⟨⟨_,subset_adjoin F s (show c.val i j ∈ s from ⟨(i,j),rfl⟩)⟩,rfl⟩)
  apply descendFrob p (base F) _ _ (frob_stable p hG)
  intro u hu
  let q := changeVars v v⁻¹ (MvPolynomial.map (algebraMap F E) u)
  have hq : MvPolynomial.map E.val.toRingHom q = changeVars c c⁻¹ (MvPolynomial.map (base F) u) := by
    unfold q
    rw [change_map, map_inv, hv, MvPolynomial.map_map]
    rfl
  rw [Ideal.mem_comap, ←hq]
  apply poly_descent _ ht
  intro x hx
  rw [hq,change_ev]
  simpa only [aeval_eq_eval] using! (EnvB.memI.mp hu (c*x*c⁻¹) hx)

lemma chart_ideal (p : ℕ) [Fact p.Prime] [CharP F p] (hG : ∀ x, x ∈ G₀ ↔ ICv.good S x)
    (hs : SepEntries c)
    (ht : ∀ (g : G F) x, x ∈ chart G₀ c → map g.toRingEquiv.toRingHom x ∈ chart G₀ c)
    (u : Reg n (B F)) (hu : ∀ x ∈ chart G₀ c, eval (entriesInv x) u = 0) :
    u ∈ extIdeal (chart G₀ c) := by
  have h : changeVars c⁻¹ c u ∈ vanI (EnvB.pts G₀) := by
    apply EnvB.memI.mpr
    intro y hy
    rw [aeval_eq_eval]
    change eval (entriesInv y) (changeVars c⁻¹ c u) = 0
    rw [change_ev]
    apply hu
    change c * (c⁻¹ * y * c) * c⁻¹ ∈ G₀
    rwa [←mul_assoc,mul_inv_cancel_left,mul_inv_cancel_right]
  have hh := Ideal.mem_comap.mp (chart_span p hG hs ht h)
  rw [show changeVars c c⁻¹ (changeVars c⁻¹ c u) = u by
    simpa only [inv_inv] using change_cancel c c⁻¹ u] at hh
  exact hh

lemma chart_zeros (p : ℕ) [Fact p.Prime] [CharP F p] (hG : ∀ x, x ∈ G₀ ↔ ICv.good S x)
    (hs : SepEntries c)
    (ht : ∀ (g : G F) x, x ∈ chart G₀ c → map g.toRingEquiv.toRingHom x ∈ chart G₀ c)
    [Algebra F L] (i : B F →ₐ[F] L) (x : MatGroup n L) :
    (∀ u ∈ eqns (chart G₀ c), eval₂ (algebraMap F L) (entriesInv x) u = 0) ↔
      ICv.good S (map i.toRingHom c * x * (map i.toRingHom c)⁻¹) := by
  let y := map i.toRingHom c * x * (map i.toRingHom c)⁻¹
  let ev (z : MatGroup n L) := eval₂Hom i.toRingHom (entriesInv z)
  constructor
  · intro hx
    have hi : extIdeal (chart G₀ c) ≤ RingHom.ker (ev x) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨u,hu,rfl⟩
      exact (base_eq i x u).trans (hx u hu)
    intro u hu
    let q := MvPolynomial.map (Int.castRingHom (B F)) u
    have hv : q ∈ vanI (EnvB.pts G₀) := by
      apply EnvB.memI.mpr
      intro z hz
      rw [aeval_eq_eval]
      exact (eval_map _ _ u).trans ((hG _).mp hz u hu)
    have h := hi (Ideal.mem_comap.mp (chart_span p hG hs ht hv))
    rw [RingHom.mem_ker] at h
    unfold ev q at h
    rw [change_points,map_inv,eval₂Hom_map_hom,RingHom.ext_int (i.toRingHom.comp (Int.castRingHom (B F))) (Int.castRingHom L)] at h
    exact h
  · intro hy u hu
    let q := changeVars c⁻¹ c (MvPolynomial.map (base F) u)
    have hq (z) (hz : z ∈ G₀) : eval (entriesInv z) q = 0 := by
      unfold q
      rw [change_ev]
      apply hu
      change c * (c⁻¹ * z * c) * c⁻¹ ∈ G₀
      rwa [←mul_assoc,mul_inv_cancel_left,mul_inv_cancel_right]
    have h : ev y q = 0 := eval_lift hG i.toRingHom q hq y hy
    unfold ev q y at h
    rw [change_points,map_inv,←mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right,base_eq] at h
    exact h

lemma chart_ext (p : ℕ) [Fact p.Prime] [CharP F p] (hG : ∀ x, x ∈ G₀ ↔ ICv.good S x)
    (hs : SepEntries c)
    (ht : ∀ (g : G F) x, x ∈ chart G₀ c → map g.toRingEquiv.toRingHom x ∈ chart G₀ c)
    [Algebra F K] [Algebra F L] (i : B F →ₐ[F] L)
    (j : K →ₐ[F] L) (x : MatGroup n K) :
    (∀ u ∈ eqns (chart G₀ c), eval₂ (algebraMap F K) (entriesInv x) u = 0) ↔
      ICv.good S (map i.toRingHom c * map j.toRingHom x * (map i.toRingHom c)⁻¹) := by
  rw [← chart_zeros p hG hs ht i]
  have e : entriesInv (map j.toRingHom x) = j.toRingHom ∘ entriesInv x := by
    funext t
    unfold entriesInv
    rw [← map_inv,Function.comp_apply]
    split <;> rfl
  rw [e]
  have he : j.toRingHom.comp (algebraMap F K) = algebraMap F L := RingHom.ext fun a => j.commutes a
  apply forall_congr'
  intro u
  apply forall_congr'
  intro _
  rw [←he,←eval₂_comp_left]
  exact (map_eq_zero_iff _ j.injective).symm

lemma chart_group (p : ℕ) [Fact p.Prime] [CharP F p] (hG : ∀ x, x ∈ G₀ ↔ ICv.good S x)
    (hs : SepEntries c)
    (ht : ∀ (g : G F) x, x ∈ chart G₀ c → map g.toRingEquiv.toRingHom x ∈ chart G₀ c)
    (K : Type) [Field K] [Algebra F K] :
    ∃ U₀ : Subgroup (MatGroup n K), ∀ x,
      x ∈ U₀ ↔ ∀ u ∈ eqns (chart G₀ c), eval₂ (algebraMap F K) (entriesInv x) u = 0 := by
  let L := AlgebraicClosure K
  let i : B F →ₐ[F] L := IsAlgClosed.lift
  let j := IsScalarTower.toAlgHom F K L
  let _ := i.toRingHom.toAlgebra
  obtain ⟨Q,hQ⟩ := ICv.groupE i.toRingHom S G₀ hG
  refine ⟨Q.comap ((MulAut.conj (map i.toRingHom c)).toMonoidHom.comp (map j.toRingHom)),?_⟩
  intro x
  rw [chart_ext p hG hs ht i j]
  exact hQ _

theorem build (p : ℕ) [Fact p.Prime] [CharP F p] (hG : ∀ x, x ∈ G₀ ↔ ICv.good S x)
    (hp : ∀ g : G F, ∀ x ∈ G₀, ∃ y ∈ G₀, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hs : SepEntries c) (hc : ∀ g i j, c.val (σ g i) j = g (c.val i j)) :
    ∃ H : GroupModel F n, (∀ x, x ∈ H.geom ↔ c*x*c⁻¹ ∈ G₀) ∧
      (∀ {L : Type} [Field L] [Algebra F L] (i : B F →ₐ[F] L) (x : MatGroup n L),
        x ∈ H.points L ↔ ICv.good S (map i.toRingHom c * x * (map i.toRingHom c)⁻¹)) := by
  have ht := chart_stable hG hp hc
  let U₀ (K : Type) [Field K] [Algebra F K] := (chart_group p hG hs ht K).choose
  have hU (K : Type) [Field K] [Algebra F K] (x : MatGroup n K) :
      x ∈ U₀ K ↔ ∀ u ∈ eqns (chart G₀ c), eval₂ (algebraMap F K) (entriesInv x) u = 0 :=
    (chart_group p hG hs ht K).choose_spec x
  have hm (x : MatGroup n (B F)) : x ∈ U₀ (B F) ↔ c*x*c⁻¹ ∈ G₀ := by
    rw [hU,chart_zeros p hG hs ht (AlgHom.id F (B F)),hG]
    change ICv.good S (map (RingHom.id _) c*x*(map (RingHom.id _) c)⁻¹) ↔ _
    rw [InnerFormsIntegral100.id_map]
  let H : GroupModel F n :=
    { equations := eqns (chart G₀ c)
      points := U₀
      cut := hU
      geometricIdeal := fun u hu => chart_ideal p hG hs ht u
        (fun x hx => hu x ((hm x).mpr hx)) }
  exact ⟨H,hm,fun {L} _ _ i x => (hU L x).trans (chart_zeros p hG hs ht i x)⟩

end
end SieD
end

section
namespace SieD
noncomputable section
open TMA Field
open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100
open MvPolynomial hiding map
open Matrix.GeneralLinearGroup InnerFormsIntegral100

variable {n r : ℕ} {K F : Type} [Field K] [Field F]
variable {H G₀ : Subgroup (MatGroup n K)} {c : MatGroup n K}
variable {w : Fin n → SatakeData.Lattice r} {D : Finset (SatakeData.Lattice r × SatakeData.Lattice r)}

lemma conj_mem (hc : ∀ x, x ∈ H ↔ c*x*c⁻¹ ∈ G₀) (y : MatGroup n K) :
    c⁻¹*y*c ∈ H ↔ y ∈ G₀ := by
  rw [hc,←mul_assoc,mul_inv_cancel_left,mul_inv_cancel_right]

lemma irr_conj (hm : SatakeData.model G₀ w D) (hc : ∀ x, x ∈ H ↔ c*x*c⁻¹ ∈ G₀) :
    ZIrreducible H := by
  rintro p q ⟨x,hx,hp⟩ ⟨y,hy,hq⟩
  by_contra hn
  have hv : SatakeData.vanish G₀ (changeVars c⁻¹ c p * changeVars c⁻¹ c q) := by
    intro z hz
    change eval (entriesInv z) _ = 0
    rw [map_mul,change_ev,change_ev]
    by_contra h
    exact hn ⟨_,(conj_mem hc _).mpr hz,(mul_ne_zero_iff.mp h).1,(mul_ne_zero_iff.mp h).2⟩
  rcases hm.1 _ _ hv with h|h
  · have e : eval (entriesInv (c*x*c⁻¹)) (changeVars c⁻¹ c p) = 0 := h _ ((hc x).mp hx)
    rw [change_ev,←mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right] at e
    exact hp e
  · have e : eval (entriesInv (c*y*c⁻¹)) (changeVars c⁻¹ c q) = 0 := h _ ((hc y).mp hy)
    rw [change_ev,←mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right] at e
    exact hq e

lemma nil_power {x : M (Fin n) K} (hx : IsNilpotent x) : x^n = 0 := by
  have he := sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hx).eq_zero
  simpa only [he,Fintype.card_fin,map_pow,Polynomial.aeval_X] using x.aeval_self_charpoly

lemma no_normal_conj (hm : SatakeData.model G₀ w D) (hc : ∀ x, x ∈ H ↔ c*x*c⁻¹ ∈ G₀)
    (N : Subgroup (MatGroup n K)) (hn : NormalIn N H) (hu : AllUnipotent N) :
    N = ⊥ := by
  let f := (MulAut.conj c⁻¹).toMonoidHom.comp G₀.subtype
  have hf (x : G₀) : f x = c⁻¹*x.val*c := by
    change MulAut.conj c⁻¹ x.val = _
    rw [MulAut.conj_apply,inv_inv]
  have hn' : (N.comap f).Normal := by
    constructor
    intro x hx g
    change f (g*x*g⁻¹) ∈ N
    rw [map_mul,map_mul,map_inv]
    apply hn.2 _ _ _ hx
    rw [hf]
    exact (conj_mem hc _).mpr g.property
  have hu' (x : G₀) (hx : x ∈ N.comap f) : (x.val.val - 1)^n = 0 := by
    let e := MulSemiringAction.toRingHom (ConjAct (MatGroup n K))
      (M (Fin n) K) (ConjAct.toConjAct c)
    have h : e (f x).val = x.val.val := by
      change (c * f x * c⁻¹).val = _
      rw [hf,←mul_assoc,mul_inv_cancel_left,mul_inv_cancel_right]
    have h' := (hu (f x) hx).map e
    rw [map_sub,h,map_one] at h'
    exact nil_power h'
  have hz := hm.2.2.1 (N.comap f) hn' hu'
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro y hy
  let x : G₀ := ⟨c*y*c⁻¹,(hc y).mp (hn.1 hy)⟩
  have h : f x = y := by
    rw [hf]
    change c⁻¹ * (c*y*c⁻¹) * c = y
    rw [←mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right]
  have hx : x ∈ N.comap f := by
    change f x ∈ N
    rwa [h]
  have he : x = 1 := (Subgroup.eq_bot_iff_forall _).mp hz x hx
  rw [he,map_one] at h
  exact h.symm

theorem reductive (hm : SatakeData.model G₀ w D) (hc : ∀ x, x ∈ H ↔ c*x*c⁻¹ ∈ G₀)
    (hz : ZClosed H) : GeomReductive H :=
  ⟨hz,irr_conj hm hc,fun N _ _ hn hu => no_normal_conj hm hc N hn hu⟩

theorem model (p : ℕ) [Fact p.Prime] [CharP F p]
    {σ : G F →* Equiv.Perm (Fin n)} {c : MatGroup n (B F)}
    {S : Set (MvPolynomial (MatrixSlot n) ℤ)} {G₀ : Subgroup (MatGroup n (B F))}
    (hG : ∀ x, x ∈ G₀ ↔ ICv.good S x) (hm : SatakeData.model G₀ w D)
    (hp : ∀ g : G F, ∀ x ∈ G₀, ∃ y ∈ G₀, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hs : SepEntries c) (hc : ∀ g i j, c.val (σ g i) j = g (c.val i j)) :
    ∃ H : GroupModel F n, GeomReductive H.geom ∧ (∀ x, x ∈ H.geom ↔ c*x*c⁻¹ ∈ G₀) ∧
      (∀ {L : Type} [Field L] [Algebra F L] (i : B F →ₐ[F] L) (x : MatGroup n L),
        x ∈ H.points L ↔ ICv.good S (map i.toRingHom c * x * (map i.toRingHom c)⁻¹)) := by
  obtain ⟨A,ha,hA⟩ := build p hG hp hs hc
  exact ⟨A,reductive hm ha (modelClosed A),ha,hA⟩

end
end SieD
end

section
namespace SieD
noncomputable section
open TMA UniformSpace
open Filter (cofinite)
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3Integral100
open Matrix.GeneralLinearGroup
variable {F : Type} [Field F] {n : ℕ}

section Scalar
variable (v : Place F) (V : ValuationSubring (B F)) (hv : V.comap (algebraMap F (B F)) = v.val)

def inc : LocalField v →+* E V := Completion.extensionHom (inc₀ v V) (uc v V hv).continuous

theorem inc_cont : Continuous (inc v V hv) := Completion.continuous_extension

theorem inc_at (a : F) : inc v V hv (embedLocal v a) = emb V a :=
  Completion.extensionHom_coe _ _ (WithVal.toVal _ a)

lemma dense_local : DenseRange (embedLocal v) := by
  apply (show DenseRange (Completion.coe' (α := WithVal v.val.valuation)) from Completion.denseRange_coe).comp
  · exact (WithVal.equiv _).symm.surjective.denseRange
  · exact Completion.continuous_coe _

lemma dense_matrix : DenseRange ((embedLocal v).mapMatrix : M (Fin n) F → M (Fin n) (LocalField v)) := by
  exact DenseRange.piMap (X := fun _ : Fin n => Fin n → F) (Y := fun _ => Fin n → LocalField v)
    (f := fun _ => Pi.map (fun _ : Fin n => embedLocal v))
    (fun _ => DenseRange.piMap fun _ => dense_local v)

lemma inc_int (x : LocalField v) : inc v V hv x ∈ O V ↔ x ∈ LocalIntegers v := by
  refine (dense_local v).induction_on (p := fun x => inc v V hv x ∈ O V ↔ x ∈ LocalIntegers v) x ?_ ?_
  · have ho : IsOpen ((inc v V hv) ⁻¹' (O V : Set (E V))) :=
      (Valued.isOpen_valuationSubring _).preimage (inc_cont v V hv)
    have hc : IsClosed ((inc v V hv) ⁻¹' (O V : Set (E V))) :=
      (Valued.isClosed_valuationSubring _).preimage (inc_cont v V hv)
    have ho' : IsOpen (LocalIntegers v : Set (LocalField v)) := Valued.isOpen_valuationSubring _
    have hc' : IsClosed (LocalIntegers v : Set (LocalField v)) := Valued.isClosed_valuationSubring _
    convert (hc.inter hc').union (ho.isClosed_compl.inter ho'.isClosed_compl) using 1
    ext y
    simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_inter_iff,Set.mem_preimage,
      Set.mem_compl_iff,SetLike.mem_coe]
    tauto
  · intro a
    rw [inc_at,memV v V hv]
    change a ∈ v.val ↔ Valued.v (embedLocal v a) ≤ 1
    rw [localValue,v.val.valuation_le_one_iff]

lemma inc_range (hcmp : IsCompact (LocalIntegers v : Set (LocalField v))) (z : E V)
    (hz : z ∈ closure (Set.range (emb V))) : ∃ x, inc v V hv x = z := by
  obtain ⟨a,ha,hi⟩ := TMA.clear v V hv z
  let b := a.val
  have hb : b ≠ 0 := fun h => ha (Subtype.ext h)
  have hz' : emb V b * z ∈ closure (Set.range (emb V)) := by
    refine map_mem_closure (f:=fun t => emb V b * t) (continuous_const.mul continuous_id) hz ?_
    rintro _ ⟨t,rfl⟩
    exact ⟨b*t,map_mul _ _ _⟩
  have h : emb V b * z ∈ inc v V hv '' (LocalIntegers v : Set (LocalField v)) := by
    apply closure_minimal _ (hcmp.image (inc_cont v V hv)).isClosed
      ((Valued.isOpen_valuationSubring (E V)).inter_closure ⟨hi,hz'⟩)
    rintro _ ⟨ht,t,rfl⟩
    exact ⟨embedLocal v t,(inc_int v V hv _).mp (by rw [inc_at];exact ht),inc_at v V hv t⟩
  obtain ⟨x,_,hx⟩ := h
  refine ⟨x / embedLocal v b,?_⟩
  rw [map_div₀,inc_at,hx,mul_div_cancel_left₀ _ ((map_ne_zero _).mpr hb)]

end Scalar

section Change
variable (c : MatGroup n (B F)) (v : Place F)
    (V : ValuationSubring (B F)) (hv : V.comap (algebraMap F (B F)) = v.val)

def changeBasis : MatGroup n (LocalField v) →* MatGroup n (E V) :=
  (MulAut.conj (map (coeV V) c)).toMonoidHom.comp (map (inc v V hv))

theorem change_eq (x : MatGroup n (LocalField v)) :
    SieD.changeBasis c v V hv x = map (coeV V) c * map (inc v V hv) x * (map (coeV V) c)⁻¹ := rfl

theorem change_cont : Continuous (SieD.changeBasis c v V hv) := by
  have hc : Continuous (map (inc v V hv) : MatGroup n (LocalField v) → MatGroup n (E V)) :=
    Units.continuous_map (continuous_id.matrix_map (inc_cont v V hv))
  exact (continuous_const.mul hc).mul continuous_const

theorem change_inj : Function.Injective (SieD.changeBasis c v V hv) := by
  intro x y h
  rw [change_eq,change_eq,mul_left_inj,mul_right_inj] at h
  apply Units.ext
  exact Matrix.ext (fun i j => (inc v V hv).injective
    (congrArg (fun z : MatGroup n (E V) => z.val i j) h))

theorem change_at (T : MatGroup n F) :
    SieD.changeBasis c v V hv (InnerTransport.Pure.Reduction.atLocal v T) =
      map (coeV V) (c * map (algebraMap F (B F)) T * c⁻¹) := by
  have h : map (inc v V hv) (InnerTransport.Pure.Reduction.atLocal v T) =
      map (coeV V) (map (algebraMap F (B F)) T) :=
    Units.ext (Matrix.ext fun i j => inc_at v V hv (T.val i j))
  rw [change_eq,h,map_mul,map_mul,map_inv]

lemma int_iff (hc : intPair (O V) (map (coeV V) c)) (x : MatGroup n (LocalField v)) :
    x ∈ integralGL (LocalIntegers v) n ↔ intPair (O V) (SieD.changeBasis c v V hv x) := by
  let b := map (coeV V) c
  have regiff (t : MatGroup n (LocalField v)) :
      reg (LocalIntegers v) t.val ↔ reg (O V) (SieD.changeBasis c v V hv t).val := by
    have h : reg (LocalIntegers v) t.val ↔ reg (O V) (map (inc v V hv) t).val :=
      ⟨fun h i j => (inc_int v V hv _).mpr (h i j),fun h i j => (inc_int v V hv _).mp (h i j)⟩
    rw [h,change_eq]
    constructor
    · intro hx
      exact rmul (rmul hc.1 hx) hc.2
    · intro hx
      have h' : reg (O V) (b⁻¹ * (b * map (inc v V hv) t * b⁻¹) * b).val :=
        rmul (rmul hc.2 hx) hc.1
      rwa [←mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right] at h'
  change (reg (LocalIntegers v) x.val ∧ reg (LocalIntegers v) (x⁻¹).val) ↔ _
  rw [regiff,regiff,map_inv]
  rfl

theorem change_integral (p : ℕ) [Fact p.Prime]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (V : Place F → ValuationSubring (B F)) (hv : ∀ v, (V v).comap (algebraMap F (B F)) = v.val) :
    ∀ᶠ v in cofinite, ∀ x : MatGroup n (LocalField v), x ∈ integralGL (LocalIntegers v) n ↔
      intPair (O (V v)) (SieD.changeBasis c v (V v) (hv v) x) := by
  filter_upwards [eReg (ZMod p) V hv c.val,eReg (ZMod p) V hv c.inv] with v ha hb
  exact int_iff c v (V v) (hv v) ⟨ha,hb⟩

end Change
end
end SieD
end

section
namespace SieD
noncomputable section
open TMA UniformSpace
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3Integral100
open Matrix.GeneralLinearGroup
variable {F : Type} [Field F] {n : ℕ}
variable {σ : G F →* Equiv.Perm (Fin n)} {c : MatGroup n (B F)}
variable (v : Place F) (V : ValuationSubring (B F)) (hv : V.comap (algebraMap F (B F)) = v.val)

lemma image_at (z : M (Fin n) F) :
    (inc v V hv).mapMatrix ((embedLocal v).mapMatrix z) = (emb V).mapMatrix z :=
  Matrix.ext fun i j => inc_at v V hv (z i j)

lemma source_iff (hs : SepEntries c) (hc : ∀ g i j, c.val (σ g i) j = g (c.val i j))
    (x : M (Fin n) (E V)) :
    x ∈ source (fun _ => 1) σ (coeV V) ↔
      ∃ z : M (Fin n) F, x = iso (map (coeV V) c) ((emb V).mapMatrix z) := by
  have h (z : M (Fin n) F) :
      (coeV V).mapMatrix (c.val * (algebraMap F (B F)).mapMatrix z * c.inv) =
        iso (map (coeV V) c) ((emb V).mapMatrix z) := by
    rw [map_mul,map_mul]
    rfl
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨z,rfl⟩ := (rational_iff hs hc y).mp hy
    exact ⟨z,h z⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,(rational_iff hs hc _).mpr ⟨z,rfl⟩,(h z).symm⟩

lemma change_source (hs : SepEntries c) (hc : ∀ g i j, c.val (σ g i) j = g (c.val i j))
    (x : MatGroup n (LocalField v)) :
    (SieD.changeBasis c v V hv x).val ∈ closure (source (fun _ => 1) σ (coeV V)) := by
  let f := fun z : M (Fin n) (LocalField v) =>
    iso (map (coeV V) c) ((inc v V hv).mapMatrix z)
  have h : Continuous f := (TMA.cd _).comp (continuous_id.matrix_map (inc_cont v V hv))
  refine map_mem_closure (f := f) h (dense_matrix v x.val) ?_
  rintro _ ⟨z,rfl⟩
  exact (source_iff V hs hc _).mpr ⟨z,congrArg (iso (map (coeV V) c)) (image_at v V hv z)⟩

lemma change_lift (hs : SepEntries c) (hc : ∀ g i j, c.val (σ g i) j = g (c.val i j))
    (hcmp : IsCompact (LocalIntegers v : Set (LocalField v)))
    (x : MatGroup n (E V)) (hx : x.val ∈ closure (source (fun _ => 1) σ (coeV V))) :
    ∃ y, SieD.changeBasis c v V hv y = x := by
  let b := map (coeV V) c
  let y := b⁻¹*x*b
  have hm (i j : Fin n) : y.val i j ∈ closure (Set.range (emb V)) := by
    let f := fun z => iso b⁻¹ z i j
    have h : Continuous f := (TMA.cd b⁻¹).matrix_elem _ _
    refine map_mem_closure (f := f) h hx ?_
    intro z hz
    obtain ⟨u,rfl⟩ := (source_iff V hs hc z).mp hz
    have he : iso b⁻¹ (iso b ((emb V).mapMatrix u)) = (emb V).mapMatrix u := by
      simpa only [inv_inv] using undo' b⁻¹ ((emb V).mapMatrix u)
    exact ⟨u i j,congrArg (fun m : M (Fin n) (E V) => m i j) he.symm⟩
  obtain ⟨t,ht⟩ := InnerFormsIntegral100.lift_matrix (inc v V hv) y
    (fun i j => inc_range v V hv hcmp _ (hm i j))
  refine ⟨t,?_⟩
  rw [change_eq,ht]
  change b * (b⁻¹*x*b) * b⁻¹ = x
  rw [←mul_assoc,mul_inv_cancel_left,mul_inv_cancel_right]

variable {H : GroupModel F n} {S : Set (MvPolynomial (MatrixSlot n) ℤ)}
variable {Hᵥ : Subgroup (MatGroup n (E V))}

theorem change_mem (hs : SepEntries c) (hc : ∀ g i j, c.val (σ g i) j = g (c.val i j))
    (hM : ∀ {L : Type} [Field L] [Algebra F L] (i : B F →ₐ[F] L) (x : MatGroup n L),
        x ∈ H.points L ↔ ICv.good S (map i.toRingHom c * x * (map i.toRingHom c)⁻¹))
    (hh : ∀ x, x ∈ Hᵥ ↔ ICv.good S x ∧ x.val ∈ closure (source (fun _ => 1) σ (coeV V)))
    (x : MatGroup n (LocalField v)) :
    x ∈ H.localPoints v ↔ SieD.changeBasis c v V hv x ∈ Hᵥ := by
  let _ : Algebra F (LocalField v) := (embedLocal v).toAlgebra
  let _ : Algebra F (E V) := (emb V).toAlgebra
  let i : B F →ₐ[F] E V := { toRingHom := coeV V, commutes' := fun a => rfl }
  let j : LocalField v →ₐ[F] E V := { toRingHom := inc v V hv, commutes' := inc_at v V hv }
  rw [hh,and_iff_left (change_source v V hv hs hc x)]
  exact (modelBaseChange H j x).symm.trans (hM i _)

theorem change_surj (hs : SepEntries c) (hc : ∀ g i j, c.val (σ g i) j = g (c.val i j))
    (hM : ∀ {L : Type} [Field L] [Algebra F L] (i : B F →ₐ[F] L) (x : MatGroup n L),
        x ∈ H.points L ↔ ICv.good S (map i.toRingHom c * x * (map i.toRingHom c)⁻¹))
    (hh : ∀ x, x ∈ Hᵥ ↔ ICv.good S x ∧ x.val ∈ closure (source (fun _ => 1) σ (coeV V)))
    (hcmp : IsCompact (LocalIntegers v : Set (LocalField v)))
    (x : MatGroup n (E V)) (hx : x ∈ Hᵥ) :
    ∃ y ∈ H.localPoints v, SieD.changeBasis c v V hv y = x := by
  obtain ⟨y,hy⟩ := change_lift v V hv hs hc hcmp x ((hh x).mp hx).2
  exact ⟨y,(change_mem v V hv hs hc hM hh y).mpr (by rwa [hy]),hy⟩

end
end SieD
end
