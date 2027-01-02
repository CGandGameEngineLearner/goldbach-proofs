import Mathlib
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.Unimodular
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.DvrIndex
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.AdDet
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.LocalAlgebra
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.LocalAlgebra2
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.LocalVanish
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.LocalCongruence
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.LocalCongruence2
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.LocalLie
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.LocalHaarCoords
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.LocalHaarConj
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.LocalHaarHelpers
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.LocalHaarStep6
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.LocalChartSubgroups
import Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterOfHv5
import Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterOfHv2
import Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.OrdComplete
import Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterPart4

/-!
Local commensurability index equality at every place `v : P` and existence of a
bi-invariant Haar measure on the adelic group `A = ∏'_v (H v, K v)`.
-/

namespace V4LRU.LocalHaar
noncomputable section

open MvPolynomial Filter Topology MeasureTheory Liuxiv Liuxiv.FunctionFieldIdeleDivisor
open scoped BigOperators Classical RestrictedProduct

/-- Helper: valuation of a finite sum bounded by `B`. -/
private lemma val_sum_le {R Γ α : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation R Γ) (S : Finset α) (f : α → R) (B : Γ)
    (hf : ∀ x ∈ S, v (f x) ≤ B) : v (∑ x ∈ S, f x) ≤ B := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.sum_insert hx]
    exact (v.map_add _ _).trans (max_le (hf x (Finset.mem_insert_self x S))
      (ih fun y hy => hf y (Finset.mem_insert_of_mem hy)))

/-- Helper: `coeff 1` of a polynomial evaluated along `t ↦ a + t * b` equals the directional
derivative `∑ j, eval a (pderiv j q) * b j`. -/
private lemma coeff1_chain {σ : Type*} [Fintype σ] {R : Type*} [CommRing R]
    (a b : σ → R) (q : MvPolynomial σ R) :
    (eval₂ Polynomial.C (fun j => Polynomial.C (a j) + Polynomial.X * Polynomial.C (b j)) q).coeff 1 =
    ∑ j : σ, eval a (pderiv j q) * b j :=
  V4LRU.AdDet.coeff1_eq_sum_pderiv a b q

/-- Helper: a `ZMod p`-linearly independent family of matrices stays `L`-linearly independent,
hence remains `L`-linearly independent after applying an invertible `L`-matrix `Cmat`. -/
private lemma conj_li_over_field {p n m : ℕ} [Fact p.Prime] {L : Type*} [Field L]
    [Algebra (ZMod p) L]
    (b : Fin m → Matrix (Fin n) (Fin n) (ZMod p)) (hb_li : LinearIndependent (ZMod p) b)
    (eL : Fin m → Matrix (Fin n) (Fin n) L)
    (Cmat : (Matrix (Fin m) (Fin m) L)ˣ)
    (he_eq : ∀ k, eL k = ∑ l : Fin m, Cmat.val k l • (b l).map (algebraMap (ZMod p) L)) :
    LinearIndependent L eL := by
  classical
  let bL : Fin m → Matrix (Fin n) (Fin n) L := fun l => (b l).map (algebraMap (ZMod p) L)
  have hbL_li : LinearIndependent L bL := by
    rw [Fintype.linearIndependent_iff]; intro d hd l
    obtain ⟨W1, hc1⟩ := Submodule.exists_isCompl (Submodule.span (ZMod p) (Set.range b))
    let p0 := Submodule.projectionOnto _ W1 hc1
    let bb := Module.Basis.span hb_li
    let ℓ : Matrix (Fin n) (Fin n) (ZMod p) →ₗ[ZMod p] ZMod p := (bb.coord l).comp p0
    have hℓ : ∀ l0, ℓ (b l0) = if l0 = l then 1 else 0 := fun l0 => by
      have hp : p0 (b l0) = bb l0 := by
        have h1 : p0 (b l0) = ⟨b l0, Submodule.subset_span ⟨l0, rfl⟩⟩ :=
          Submodule.projectionOnto_apply_left hc1 ⟨b l0, Submodule.subset_span ⟨l0, rfl⟩⟩
        rw [h1]; exact (Module.Basis.span_apply hb_li l0).symm
      change bb.repr (p0 (b l0)) l = _
      rw [hp, bb.repr_self, Finsupp.single_apply]
    let ℓM : Matrix (Fin n) (Fin n) L →ₗ[L] L :=
      { toFun := fun M => ∑ i, ∑ j, algebraMap (ZMod p) L (ℓ (Matrix.single i j 1)) * M i j
        map_add' := fun M1 M2 => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun s M => by
          simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring }
    have hℓ_b : ∀ l0, ℓM (bL l0) = if l0 = l then 1 else 0 := fun l0 => by
      have hdecomp : b l0 = ∑ i, ∑ j, b l0 i j • Matrix.single i j (1 : ZMod p) := by
        ext i j
        rw [Matrix.sum_apply, Finset.sum_eq_single i]
        · rw [Matrix.sum_apply, Finset.sum_eq_single j]
          · simp
          · intro j' _ hj'; simp [hj']
          · intro h; exact absurd (Finset.mem_univ j) h
        · intro i' _ hi'
          rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun j' _ => by simp [hi']
        · intro h; exact absurd (Finset.mem_univ i) h
      have hmap : algebraMap (ZMod p) L (ℓ (b l0)) = if l0 = l then 1 else 0 := by
        rw [hℓ l0]; by_cases h : l0 = l <;> simp [h]
      have hstep : ∑ i, ∑ j, algebraMap (ZMod p) L (ℓ (Matrix.single i j 1)) * bL l0 i j =
          algebraMap (ZMod p) L (∑ i, ∑ j, b l0 i j * ℓ (Matrix.single i j 1)) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, mul_comm]; rfl
      change ∑ i, ∑ j, algebraMap (ZMod p) L (ℓ (Matrix.single i j 1)) * bL l0 i j = _
      rw [hstep, ← hmap]; congr 1
      conv_rhs => rw [hdecomp, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
    have h0 := congrArg ℓM hd
    rw [map_sum, map_zero] at h0
    simp_rw [map_smul, smul_eq_mul, hℓ_b] at h0
    simpa using h0
  rw [Fintype.linearIndependent_iff]; intro c hc k
  have heq_sum : ∑ l : Fin m, (∑ j : Fin m, c j * Cmat.val j l) • bL l = 0 := by
    ext i j'
    have h1 := congrFun (congrFun hc i) j'
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h1 ⊢
    calc ∑ l, (∑ j, c j * Cmat.val j l) * bL l i j'
        = ∑ j, c j * ∑ l, Cmat.val j l * bL l i j' := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ j, c j * eL j i j' := Finset.sum_congr rfl fun j _ => by
          congr 1; have := congrFun (congrFun (he_eq j) i) j'
          simpa [bL, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using this.symm
      _ = 0 := h1
  have hmul0 : ∀ l, ∑ j, c j * Cmat.val j l = 0 := fun l =>
    Fintype.linearIndependent_iff.mp hbL_li _ heq_sum l
  have hzero : c k = ∑ l, (∑ j, c j * Cmat.val j l) * Cmat.inv l k := by
    calc c k = ∑ j, c j * (1 : Matrix (Fin m) (Fin m) L) j k := by simp [Matrix.one_apply]
      _ = ∑ j, c j * (∑ l, Cmat.val j l * Cmat.inv l k) := by rw [← Cmat.val_inv]; rfl
      _ = ∑ l, (∑ j, c j * Cmat.val j l) * Cmat.inv l k := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hzero]; exact Finset.sum_eq_zero fun l _ => by rw [hmul0 l, zero_mul]

/-- Helper: each Galois-fixed matrix `e k` over `L` is an `F`-linear combination of a
Galois-fixed `L`-basis `eFull` of `M_n(L)`. -/
private lemma exists_e_to_full {n m dFull : ℕ}
    {F : Type} [Field F]
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (e : Fin m → Matrix (Fin n) (Fin n) (AlgebraicClosure F))
    (he_L : ∀ k i j, e k i j ∈ L)
    (he_fix : ∀ k (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F),
      (Matrix.of fun i j => g (e k (σ g⁻¹ i) (σ g⁻¹ j))) = e k)
    (eFull : Fin dFull → Matrix (Fin n) (Fin n) (AlgebraicClosure F))
    (heFull_L : ∀ k i j, eFull k i j ∈ L)
    (heFull_fix : ∀ k (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F),
      (Matrix.of fun i j => g (eFull k (σ g⁻¹ i) (σ g⁻¹ j))) = eFull k)
    (heFull_li : LinearIndependent L (fun k i j => (⟨eFull k i j, heFull_L k i j⟩ : L)))
    (heFull_span : Submodule.span L (Set.range (fun k i j => (⟨eFull k i j, heFull_L k i j⟩ : L))) = ⊤) :
    ∃ A_mat : Matrix (Fin m) (Fin dFull) F,
      ∀ k, e k = ∑ l : Fin dFull, algebraMap F (AlgebraicClosure F) (A_mat k l) • eFull l := by
  classical
  let B := AlgebraicClosure F
  let Γ := B ≃ₐ[F] B
  let eFullL : Fin dFull → Matrix (Fin n) (Fin n) L :=
    fun l => Matrix.of fun i j => ⟨eFull l i j, heFull_L l i j⟩
  have hli : LinearIndependent L eFullL := heFull_li
  have hsp : ⊤ ≤ Submodule.span L (Set.range eFullL) := le_of_eq heFull_span.symm
  let bFL : Module.Basis (Fin dFull) L (Matrix (Fin n) (Fin n) L) := Module.Basis.mk hli hsp
  have hval_sum : ∀ (s : Finset (Fin dFull)) (f : Fin dFull → L),
      (∑ x ∈ s, f x).val = ∑ x ∈ s, (f x).val := fun s f => map_sum L.val f s
  have hrow : ∀ k : Fin m, ∃ a : Fin dFull → F,
      e k = ∑ l : Fin dFull, algebraMap F B (a l) • eFull l := fun k => by
    let ekL : Matrix (Fin n) (Fin n) L := Matrix.of fun i j => ⟨e k i j, he_L k i j⟩
    let cL : Fin dFull → L := fun l => bFL.repr ekL l
    have hek_eq : ekL = ∑ l, cL l • eFullL l := by
      rw [← bFL.sum_repr ekL]
      exact Finset.sum_congr rfl fun l _ => by
        change (bFL.repr ekL l) • bFL l = cL l • eFullL l
        rw [Module.Basis.mk_apply]
    have hcF : ∀ l, ∃ a : F, algebraMap F L a = cL l := fun l => by
      have hmem : cL l ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[F] L)) := by
        intro ⟨gL, _⟩
        let g0 : Γ := AlgEquiv.liftNormal gL B
        have hsum : e k = ∑ j, g0 (cL j).val • eFull j := by
          calc e k = Matrix.of fun i j => g0 (e k (σ g0⁻¹ i) (σ g0⁻¹ j)) := (he_fix k g0).symm
            _ = ∑ j, g0 (cL j).val • (Matrix.of fun i j' => g0 (eFull j (σ g0⁻¹ i) (σ g0⁻¹ j'))) := by
                ext i j'
                have h := congrArg (fun M : Matrix (Fin n) (Fin n) L =>
                  g0 (M (σ g0⁻¹ i) (σ g0⁻¹ j')).val) hek_eq
                change g0 (e k (σ g0⁻¹ i) (σ g0⁻¹ j')) =
                  (∑ j, g0 (cL j).val • Matrix.of fun i j' => g0 (eFull j (σ g0⁻¹ i) (σ g0⁻¹ j'))) i j'
                rw [Matrix.sum_apply]
                have hrhs : g0 ((∑ j, cL j • eFullL j) (σ g0⁻¹ i) (σ g0⁻¹ j')).val =
                    ∑ j, g0 (cL j).val * g0 (eFull j (σ g0⁻¹ i) (σ g0⁻¹ j')) := by
                  rw [Matrix.sum_apply, show ((∑ c, (cL c • eFullL c) (σ g0⁻¹ i) (σ g0⁻¹ j')).val) =
                    ∑ c, ((cL c • eFullL c) (σ g0⁻¹ i) (σ g0⁻¹ j')).val from hval_sum _ _, map_sum]
                  exact Finset.sum_congr rfl fun j _ => by
                    rw [Matrix.smul_apply, smul_eq_mul, MulMemClass.coe_mul, map_mul]; rfl
                rw [hrhs] at h; exact h
            _ = ∑ j, g0 (cL j).val • eFull j := Finset.sum_congr rfl fun j _ => by rw [heFull_fix j g0]
        have hdiff : ∑ j, (cL j - gL (cL j)) • eFullL j = 0 := by
          ext i j'
          rw [Matrix.sum_apply, Matrix.zero_apply]
          have hsub : ∑ j, ((cL j - gL (cL j)) • eFullL j) i j' =
              (∑ j, cL j * eFullL j i j') - (∑ j, gL (cL j) * eFullL j i j') := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by
              rw [Matrix.smul_apply, smul_eq_mul, sub_mul]
          rw [hsub]
          have h1 : ∑ j, cL j * eFullL j i j' = ekL i j' := by
            have := congrFun (congrFun hek_eq i) j'
            rw [Matrix.sum_apply] at this
            exact (Finset.sum_congr rfl fun j _ => by rw [Matrix.smul_apply, smul_eq_mul]).symm.trans this.symm
          have h2 : ∑ j, gL (cL j) * eFullL j i j' = ekL i j' := by
            apply Subtype.ext
            rw [show ((∑ j, gL (cL j) * eFullL j i j').val) = ∑ j, (gL (cL j) * eFullL j i j').val from hval_sum _ _]
            have := congrFun (congrFun hsum i) j'
            rw [Matrix.sum_apply] at this
            have hlhs : ∑ j, (gL (cL j) * eFullL j i j').val = ∑ j, (g0 (cL j).val • eFull j) i j' :=
              Finset.sum_congr rfl fun j _ => by
                rw [MulMemClass.coe_mul, Matrix.smul_apply, smul_eq_mul]
                have hc : (gL (cL j)).val = g0 (cL j).val := (AlgEquiv.liftNormal_commutes gL B (cL j)).symm
                rw [hc]; rfl
            exact hlhs.trans this.symm
          rw [h1, h2, sub_self]
        exact (sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hdiff l)).symm
      rw [IsGalois.fixedField_top] at hmem; exact hmem
    choose a ha using hcF
    refine ⟨a, ?_⟩
    ext i j
    have h1 := congrArg (fun x : L => x.val) (congrFun (congrFun hek_eq i) j)
    rw [Matrix.sum_apply, show ((∑ c, (cL c • eFullL c) i j).val) = ∑ c, ((cL c • eFullL c) i j).val from hval_sum _ _] at h1
    rw [Matrix.sum_apply]
    exact h1.trans (Finset.sum_congr rfl fun l _ => by
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.smul_apply, smul_eq_mul, MulMemClass.coe_mul, ← ha l]; rfl)
  choose a ha using hrow
  exact ⟨Matrix.of a, ha⟩

/-- Helper: left-inverse projection matrix `P_mat` over `F` recovering `e`-coordinates from `eFull`-coordinates. -/
private lemma exists_proj_e_F {n m dFull : ℕ}
    {F K Ev : Type} [Field F] [Field K] [Field Ev]
    (L : IntermediateField F (AlgebraicClosure F))
    (inc : AlgebraicClosure F →+* Ev) (ι : K →+* Ev) (eF : F →+* K)
    (hι_eF : ∀ x : F, ι (eF x) = inc (algebraMap F (AlgebraicClosure F) x))
    (e : Fin m → Matrix (Fin n) (Fin n) (AlgebraicClosure F))
    (he_L : ∀ k i j, e k i j ∈ L)
    (he_li_L : LinearIndependent L (fun k i j => (⟨e k i j, he_L k i j⟩ : L)))
    (eFull : Fin dFull → Matrix (Fin n) (Fin n) (AlgebraicClosure F))
    (A_mat : Matrix (Fin m) (Fin dFull) F)
    (he_to_full : ∀ k, e k = ∑ l : Fin dFull, algebraMap F (AlgebraicClosure F) (A_mat k l) • eFull l)
    (coeffEv : Fin dFull → Matrix (Fin n) (Fin n) Ev)
    (hdual_Ev : ∀ k l, ∑ i : Fin n, ∑ j : Fin n, coeffEv k i j * ((eFull l).map inc) i j = if l = k then 1 else 0) :
    let eEv : Fin m → Matrix (Fin n) (Fin n) Ev := fun k => (e k).map inc
    let eFullEv : Fin dFull → Matrix (Fin n) (Fin n) Ev := fun k => (eFull k).map inc
    ∃ P_mat : Matrix (Fin m) (Fin dFull) F,
      (∀ j k, ∑ l, P_mat j l * A_mat k l = if j = k then 1 else 0) ∧
      ∀ (c : Fin dFull → K) (M : Matrix (Fin n) (Fin n) Ev),
        (∃ d : Fin m → Ev, M = ∑ j, d j • eEv j) →
        M = ∑ l, ι (c l) • eFullEv l →
        (∃ d : Fin m → K, M = ∑ j, ι (d j) • eEv j ∧
          ∀ j, d j = ∑ l, eF (P_mat j l) * c l) := by
  classical
  intro eEv eFullEv
  have hrows_li : LinearIndependent F (fun k : Fin m => fun l : Fin dFull => A_mat k l) := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    have h0 : ∑ j : Fin m, algebraMap F L (c j) • (fun i i' => (⟨e j i i', he_L j i i'⟩ : L)) = 0 := by
      ext i i'
      have hval : (∑ j : Fin m, algebraMap F L (c j) • (fun i i' => (⟨e j i i', he_L j i i'⟩ : L))) i i' =
          ⟨∑ j, algebraMap F (AlgebraicClosure F) (c j) * e j i i',
            L.sum_mem fun j _ => L.mul_mem (L.algebraMap_mem (c j)) (he_L j i i')⟩ := by
        apply Subtype.ext
        have h1 : (∑ j : Fin m, algebraMap F L (c j) • (fun i i' => (⟨e j i i', he_L j i i'⟩ : L))) i i' =
            ∑ j : Fin m, algebraMap F L (c j) * ⟨e j i i', he_L j i i'⟩ := by
          rw [Finset.sum_apply, Finset.sum_apply]
          exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
        rw [h1]
        exact (map_sum L.val _ _).trans (Finset.sum_congr rfl fun j _ => by
          change L.val (algebraMap F L (c j) * ⟨e j i i', he_L j i i'⟩) = _
          rw [map_mul]; rfl)
      have hsum0 : ∑ j, algebraMap F (AlgebraicClosure F) (c j) * e j i i' = 0 := by
        calc ∑ j, algebraMap F (AlgebraicClosure F) (c j) * e j i i'
            = ∑ j, algebraMap F (AlgebraicClosure F) (c j) *
                ∑ l, algebraMap F (AlgebraicClosure F) (A_mat j l) * eFull l i i' :=
              Finset.sum_congr rfl fun j _ => by
                congr 1; have := congrFun (congrFun (he_to_full j) i) i'
                rw [Matrix.sum_apply] at this
                exact this.trans (Finset.sum_congr rfl fun l _ => by
                  rw [Matrix.smul_apply, smul_eq_mul])
          _ = ∑ l, algebraMap F (AlgebraicClosure F) (∑ j, c j * A_mat j l) * eFull l i i' := by
              simp_rw [Finset.mul_sum, map_sum, map_mul, Finset.sum_mul]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          _ = 0 := Finset.sum_eq_zero fun l _ => by
              have hl := congrFun hc l
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hl
              rw [hl, map_zero, zero_mul]
      rw [hval]; exact hsum0
    exact (algebraMap F L).injective ((Fintype.linearIndependent_iff.mp he_li_L _ h0 k).trans (map_zero _).symm)
  obtain ⟨r0, eqvA, hdetA⟩ := ICCDL.exists_pivot_cols A_mat hrows_li
  let A0 : Matrix (Fin m) (Fin m) F := Matrix.of fun k j => A_mat k (eqvA (Sum.inr j))
  let P_mat : Matrix (Fin m) (Fin dFull) F :=
    Matrix.of fun k l => match eqvA.symm l with
      | Sum.inl _ => 0
      | Sum.inr j => (Matrix.transpose A0)⁻¹ k j
  have hdetAT : IsUnit (Matrix.transpose A0).det := by rwa [Matrix.det_transpose]
  have hPA : ∀ j k, ∑ l, P_mat j l * A_mat k l = if j = k then 1 else 0 := fun j k => by
    rw [← Equiv.sum_comp eqvA, Fintype.sum_sum_type]
    have h0 : ∑ i : Fin r0, P_mat j (eqvA (Sum.inl i)) * A_mat k (eqvA (Sum.inl i)) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [P_mat]
    rw [h0, zero_add]
    have h1 : ∑ q : Fin m, P_mat j (eqvA (Sum.inr q)) * A_mat k (eqvA (Sum.inr q)) =
        ((Matrix.transpose A0)⁻¹ * Matrix.transpose A0) j k := by
      simp [P_mat, A0, Matrix.mul_apply]
    rw [h1, Matrix.nonsing_inv_mul (Matrix.transpose A0) hdetAT, Matrix.one_apply]
  refine ⟨P_mat, hPA, fun c M hd hM => ?_⟩
  obtain ⟨dEv, hdEv⟩ := hd
  have hcoord_gen : ∀ (l : Fin dFull) (t : Fin dFull → Ev),
      ∑ i, ∑ i', coeffEv l i i' * (∑ l', t l' • eFullEv l') i i' = t l := fun l t => by
    have h1 : ∑ i, ∑ i', coeffEv l i i' * (∑ l', t l' • eFullEv l') i i' =
        ∑ l', t l' * ∑ i, ∑ i', coeffEv l i i' * eFullEv l' i i' := by
      trans ∑ i, ∑ i', ∑ l', coeffEv l i i' * (t l' * eFullEv l' i i')
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by
          rw [Matrix.sum_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l' _ => by rw [Matrix.smul_apply, smul_eq_mul]
      · trans ∑ i, ∑ l', ∑ i', coeffEv l i i' * (t l' * eFullEv l' i i')
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l' _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i' _ => by ring
    rw [h1]
    have h2 : ∑ l', t l' * ∑ i, ∑ i', coeffEv l i i' * eFullEv l' i i' =
        ∑ l', t l' * (if l' = l then 1 else 0) :=
      Finset.sum_congr rfl fun l' _ => congrArg (t l' * ·) (hdual_Ev l l')
    rw [h2, Finset.sum_eq_single l]
    · simp
    · intro l' _ hl'; rw [if_neg hl', mul_zero]
    · intro h0; exact absurd (Finset.mem_univ l) h0
  have hcd : ∀ l, ι (c l) = ∑ j, ι (eF (A_mat j l)) * dEv j := fun l => by
    have hsum_eq : ∑ l', ι (c l') • eFullEv l' = ∑ l', (∑ j, ι (eF (A_mat j l')) * dEv j) • eFullEv l' := by
      calc ∑ l', ι (c l') • eFullEv l'
          = M := hM.symm
        _ = ∑ j, dEv j • eEv j := hdEv
        _ = ∑ j, dEv j • ∑ l', ι (eF (A_mat j l')) • eFullEv l' :=
            Finset.sum_congr rfl fun j _ => by
              congr 1; ext i i'
              have h := congrArg inc (congrFun (congrFun (he_to_full j) i) i')
              rw [Matrix.sum_apply, map_sum] at h
              rw [Matrix.sum_apply]
              exact h.trans (Finset.sum_congr rfl fun l' _ => by
                rw [Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.smul_apply, smul_eq_mul, hι_eF]; rfl)
        _ = ∑ l', (∑ j, ι (eF (A_mat j l')) * dEv j) • eFullEv l' := by
            ext i i'
            simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have h1 := hcoord_gen l (fun l' => ι (c l'))
    rw [hsum_eq, hcoord_gen l] at h1
    exact h1.symm
  let d : Fin m → K := fun j => ∑ l, eF (P_mat j l) * c l
  have hd_eq : ∀ j : Fin m, dEv j = ι (d j) := fun j => by
    dsimp [d]; rw [map_sum]
    calc dEv j = ∑ k, ι (eF (if j = k then 1 else 0)) * dEv k := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hk; rw [if_neg hk.symm, map_zero, map_zero, zero_mul]
            · intro h0; exact absurd (Finset.mem_univ j) h0
      _ = ∑ k, ι (eF (∑ l, P_mat j l * A_mat k l)) * dEv k :=
          Finset.sum_congr rfl fun k _ => by rw [hPA j k]
      _ = ∑ l, ι (eF (P_mat j l)) * ∑ k, ι (eF (A_mat k l)) * dEv k := by
          simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ l, ι (eF (P_mat j l) * c l) :=
          Finset.sum_congr rfl fun l _ => by rw [map_mul, ← hcd l]
  exact ⟨d, by rw [hdEv]; exact Finset.sum_congr rfl fun j _ => by rw [hd_eq j], fun _ => rfl⟩

/-- Helper: bilinear multiplication/inverse/Lipschitz coordinate bounds on `Hv` derived from
structure constants `μFull` of `eFull` and projection matrix `P_mat`. -/
private lemma step4_bilinear_bounds {n m dFull : ℕ}
    {F K Ev : Type} [Field F] [Field K] [Field Ev]
    [Valued K (WithZero (Multiplicative ℤ))]
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (inc : AlgebraicClosure F →+* Ev) (ι : K →+* Ev) (eF : F →+* K)
    (hι_eF : ∀ x : F, ι (eF x) = inc (algebraMap F (AlgebraicClosure F) x))
    (e : Fin m → Matrix (Fin n) (Fin n) (AlgebraicClosure F))
    (eFull : Fin dFull → Matrix (Fin n) (Fin n) (AlgebraicClosure F))
    (heFull_L : ∀ k i j, eFull k i j ∈ L)
    (heFull_fix : ∀ k (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F),
      (Matrix.of fun i j => g (eFull k (σ g⁻¹ i) (σ g⁻¹ j))) = eFull k)
    (heFull_li : LinearIndependent L (fun k i j => (⟨eFull k i j, heFull_L k i j⟩ : L)))
    (heFull_span : Submodule.span L (Set.range (fun k i j => (⟨eFull k i j, heFull_L k i j⟩ : L))) = ⊤)
    (A_mat : Matrix (Fin m) (Fin dFull) F)
    (he_to_full : ∀ k, e k = ∑ l : Fin dFull, algebraMap F (AlgebraicClosure F) (A_mat k l) • eFull l)
    (P_mat : Matrix (Fin m) (Fin dFull) F)
    (coeffEv : Fin dFull → Matrix (Fin n) (Fin n) Ev)
    (lc : Set (Matrix (Fin n) (Fin n) Ev))
    (hlc_iff : ∀ M : Matrix (Fin n) (Fin n) Ev,
      M ∈ lc ↔ ∃ c : Fin dFull → K, M = ∑ k : Fin dFull, ι (c k) • (eFull k).map inc)
    (hcoord_sum_Ev : ∀ (c : Fin dFull → K) (k : Fin dFull),
      ∑ i : Fin n, ∑ j : Fin n, coeffEv k i j * (∑ l, ι (c l) • (eFull l).map inc) i j = ι (c k))
    (Hv : Subgroup (Matrix (Fin n) (Fin n) Ev)ˣ)
    (hsub_lc : ∀ x : ↥Hv, x.val.val - 1 ∈ lc ∧ x.val.inv - 1 ∈ lc)
    (c1Of c2Of : ↥Hv → Fin dFull → K)
    (hc1_def : ∀ (x : ↥Hv) (l : Fin dFull), ι (c1Of x l) = ∑ i, ∑ j, coeffEv l i j * (x.val.val - 1) i j)
    (hc2_def : ∀ (x : ↥Hv) (l : Fin dFull), ι (c2Of x l) = ∑ i, ∑ j, coeffEv l i j * (x.val.inv - 1) i j)
    (d1Of d2Of : ↥Hv → Fin m → K)
    (hd1_def : ∀ x k, d1Of x k = ∑ l, eF (P_mat k l) * c1Of x l)
    (hd2_def : ∀ x k, d2Of x k = ∑ l, eF (P_mat k l) * c2Of x l)
    (hd1_eq : ∀ x : ↥Hv, x.val.val - 1 = ∑ k, ι (d1Of x k) • (e k).map inc) :
    let wOf : ↥Hv → Fin m ⊕ Fin m → K := fun x => Sum.elim (d1Of x) (d2Of x)
    ∃ C_Q : ℕ,
      (∀ (x y : ↥Hv) (M : ℕ),
        (∀ z, Valued.v (wOf x z) ≤ WithZero.exp (-(M : ℤ))) →
        (∀ z, Valued.v (wOf y z) ≤ WithZero.exp (-(M : ℤ))) →
        ∀ z, Valued.v (wOf (x * y) z - wOf x z - wOf y z) ≤ WithZero.exp (-((M : ℤ) * 2 - C_Q))) ∧
      (∀ (x : ↥Hv) (D : ℤ),
        (∀ z, Valued.v (wOf x z) ≤ WithZero.exp D) →
        ∀ z, Valued.v (wOf x⁻¹ z + wOf x z) ≤ WithZero.exp (2 * D + C_Q)) ∧
      (∀ (x y : ↥Hv) (M : ℕ),
        (∀ z, Valued.v (wOf x z) ≤ WithZero.exp (-(M : ℤ))) →
        (∀ z, Valued.v (wOf y z) ≤ WithZero.exp (-(M : ℤ))) →
        ∀ Δw : WithZero (Multiplicative ℤ),
        (∀ z, Valued.v (wOf y z - wOf x z) ≤ Δw) →
        ∀ z, Valued.v (wOf (x⁻¹ * y) z - (wOf y z - wOf x z)) ≤
          WithZero.exp (-((M : ℤ) - C_Q)) * Δw) := by
  classical
  let eEv : Fin m → Matrix (Fin n) (Fin n) Ev := fun k => (e k).map inc
  let eFullEv : Fin dFull → Matrix (Fin n) (Fin n) Ev := fun k => (eFull k).map inc
  obtain ⟨μFull, hμFull⟩ := V4LRU.LocalHaarCoords.structure_consts_full L σ eFull heFull_L heFull_fix heFull_li heFull_span
  let μ_eff : Fin m → Fin m → Fin m → K := fun k l j =>
    eF (∑ p : Fin dFull, ∑ q : Fin dFull, ∑ r : Fin dFull, P_mat j r * A_mat k p * A_mat l q * μFull p q r)
  have hc1_mul : ∀ x y : ↥Hv, ∀ r, c1Of (x * y) r = c1Of x r + c1Of y r + ∑ p, ∑ q, eF (μFull p q r) * c1Of x p * c1Of y q :=
    fun x y r => ι.injective (by
      have hxy : ((x * y).val.val - 1) = (x.val.val - 1) + (y.val.val - 1) + (x.val.val - 1) * (y.val.val - 1) := by
        change x.val.val * y.val.val - 1 = _; noncomm_ring
      have hcx : x.val.val - 1 = ∑ p, ι (c1Of x p) • eFullEv p := by
        obtain ⟨c, hc⟩ := (hlc_iff _).mp (hsub_lc x).1
        have : c = c1Of x := funext fun l => ι.injective (by rw [hc1_def x l, hc, hcoord_sum_Ev c l])
        rwa [this] at hc
      have hcy : y.val.val - 1 = ∑ q, ι (c1Of y q) • eFullEv q := by
        obtain ⟨c, hc⟩ := (hlc_iff _).mp (hsub_lc y).1
        have : c = c1Of y := funext fun l => ι.injective (by rw [hc1_def y l, hc, hcoord_sum_Ev c l])
        rwa [this] at hc
      have hprod : (x.val.val - 1) * (y.val.val - 1) =
          ∑ r', ι (∑ p, ∑ q, eF (μFull p q r') * c1Of x p * c1Of y q) • eFullEv r' := by
        rw [hcx, hcy]
        ext i j
        simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_mul, Finset.mul_sum, map_sum, map_mul]
        have h1 : ∀ p q, (eFullEv p * eFullEv q) i j = ∑ r', ι (eF (μFull p q r')) * eFullEv r' i j := fun p q => by
          have h := congrArg inc (congrFun (congrFun (hμFull p q) i) j)
          rw [Matrix.mul_apply, map_sum, Matrix.sum_apply, map_sum] at h
          calc (eFullEv p * eFullEv q) i j
              = ∑ t, inc (eFull p i t * eFull q t j) := by
                rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun t _ => by rw [map_mul]; rfl
            _ = ∑ r', inc ((algebraMap F (AlgebraicClosure F) (μFull p q r') • eFull r') i j) := h
            _ = ∑ r', ι (eF (μFull p q r')) * eFullEv r' i j :=
                Finset.sum_congr rfl fun r' _ => by
                  rw [Matrix.smul_apply, smul_eq_mul, map_mul, hι_eF]; rfl
        calc _
            = ∑ p, ∑ q, ι (c1Of x p) * ι (c1Of y q) * (eFullEv p * eFullEv q) i j := by
              trans ∑ q, ∑ t, ∑ p, ι (c1Of x p) * eFullEv p i t * (ι (c1Of y q) * eFullEv q t j)
              · exact Finset.sum_comm
              · trans ∑ q, ∑ p, ∑ t, ι (c1Of x p) * eFullEv p i t * (ι (c1Of y q) * eFullEv q t j)
                · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
                  rw [Matrix.mul_apply, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun t _ => by ring
          _ = ∑ r', ∑ p, ∑ q, ι (eF (μFull p q r')) * ι (c1Of x p) * ι (c1Of y q) * eFullEv r' i j := by
              simp_rw [h1, Finset.mul_sum]
              trans ∑ p, ∑ r', ∑ q, ι (c1Of x p) * ι (c1Of y q) * (ι (eF (μFull p q r')) * eFullEv r' i j)
              · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' _ => ?_
                exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have hcoord_lin : ∀ (t : Fin dFull → K),
          ∑ i, ∑ j, coeffEv r i j * (∑ r', ι (t r') • eFullEv r') i j = ι (t r) := fun t => hcoord_sum_Ev t r
      rw [hc1_def (x * y) r, hxy, map_add, map_add, ← hcoord_lin (c1Of x), ← hcoord_lin (c1Of y),
        ← hcoord_lin (fun r' => ∑ p, ∑ q, eF (μFull p q r') * c1Of x p * c1Of y q),
        ← hcx, ← hcy, ← hprod]
      simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib])
  have hc_inv1 : ∀ x : ↥Hv, c1Of x⁻¹ = c2Of x := fun x => funext fun l => ι.injective (by
    rw [hc1_def, hc2_def]; rfl)
  have hc_inv2 : ∀ x : ↥Hv, c2Of x⁻¹ = c1Of x := fun x => funext fun l => ι.injective (by
    rw [hc2_def, hc1_def]; rfl)
  have hcd_eq : ∀ x : ↥Hv, ∀ p, c1Of x p = ∑ k, eF (A_mat k p) * d1Of x k := fun x p => ι.injective (by
    have hcx : x.val.val - 1 = ∑ k, ι (d1Of x k) • ∑ p', ι (eF (A_mat k p')) • eFullEv p' := by
      rw [hd1_eq x]; exact Finset.sum_congr rfl fun k _ => by
        congr 1; ext i j
        have h := congrArg inc (congrFun (congrFun (he_to_full k) i) j)
        rw [Matrix.sum_apply, map_sum] at h
        rw [Matrix.sum_apply]
        exact h.trans (Finset.sum_congr rfl fun p' _ => by
          rw [Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.smul_apply, smul_eq_mul, hι_eF]; rfl)
    rw [hc1_def x p, hcx]
    have hsum : ∑ k, ι (d1Of x k) • ∑ p', ι (eF (A_mat k p')) • eFullEv p' =
        ∑ p', ι (∑ k, eF (A_mat k p') * d1Of x k) • eFullEv p' := by
      ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
        Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum, hcoord_sum_Ev])
  have hd1_mul : ∀ x y : ↥Hv, ∀ j, d1Of (x * y) j = d1Of x j + d1Of y j + ∑ k, ∑ l, μ_eff k l j * d1Of x k * d1Of y l :=
    fun x y j => by
      rw [hd1_def (x * y) j, hd1_def x j, hd1_def y j]
      simp_rw [hc1_mul x y, mul_add, Finset.sum_add_distrib]; congr 1
      simp_rw [hcd_eq x, hcd_eq y, μ_eff, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
      trans ∑ k : Fin m, ∑ l : Fin m, ∑ r : Fin dFull, ∑ p : Fin dFull, ∑ q : Fin dFull,
          eF (P_mat j r) * eF (A_mat k p) * eF (A_mat l q) * eF (μFull p q r) * d1Of x k * d1Of y l
      · calc _
            = ∑ r : Fin dFull, ∑ p : Fin dFull, ∑ q : Fin dFull, ∑ k : Fin m, ∑ l : Fin m,
                eF (P_mat j r) * eF (A_mat k p) * eF (A_mat l q) * eF (μFull p q r) * d1Of x k * d1Of y l := by
              refine Finset.sum_congr rfl fun r _ => ?_
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
          _ = ∑ k : Fin m, ∑ l : Fin m, ∑ r : Fin dFull, ∑ p : Fin dFull, ∑ q : Fin dFull,
                eF (P_mat j r) * eF (A_mat k p) * eF (A_mat l q) * eF (μFull p q r) * d1Of x k * d1Of y l := by
              let T := fun (r p q : Fin dFull) (k l : Fin m) =>
                eF (P_mat j r) * eF (A_mat k p) * eF (A_mat l q) * eF (μFull p q r) * d1Of x k * d1Of y l
              calc ∑ r, ∑ p, ∑ q, ∑ k, ∑ l, T r p q k l
                  = ∑ r, ∑ p, ∑ k, ∑ q, ∑ l, T r p q k l := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ r, ∑ k, ∑ p, ∑ q, ∑ l, T r p q k l := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ k, ∑ r, ∑ p, ∑ q, ∑ l, T r p q k l := Finset.sum_comm
                _ = ∑ k, ∑ r, ∑ p, ∑ l, ∑ q, T r p q k l := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ k, ∑ r, ∑ l, ∑ p, ∑ q, T r p q k l := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ k, ∑ l, ∑ r, ∑ p, ∑ q, T r p q k l := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        trans ∑ p, ∑ q, ∑ r, eF (P_mat j r) * eF (A_mat k p) * eF (A_mat l q) * eF (μFull p q r) * d1Of x k * d1Of y l
        · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
  have hd_inv1 : ∀ x : ↥Hv, d1Of x⁻¹ = d2Of x := fun x => funext fun j => by rw [hd1_def, hd2_def, hc_inv1]
  have hd_inv2 : ∀ x : ↥Hv, d2Of x⁻¹ = d1Of x := fun x => funext fun j => by rw [hd2_def, hd1_def, hc_inv2]
  have hd2_mul : ∀ x y : ↥Hv, ∀ j, d2Of (x * y) j = d2Of y j + d2Of x j + ∑ k, ∑ l, μ_eff k l j * d2Of y k * d2Of x l :=
    fun x y j => by
      have := hd1_mul y⁻¹ x⁻¹ j
      rw [← mul_inv_rev, hd_inv1, hd_inv1, hd_inv1] at this; exact this
  have hd_one : ∀ j, d1Of 1 j = 0 ∧ d2Of 1 j = 0 := fun j => by
    have h0 : ∀ l, c1Of 1 l = 0 ∧ c2Of 1 l = 0 := fun l =>
      ⟨ι.injective (by simp [hc1_def]), ι.injective (by simp [hc2_def])⟩
    exact ⟨by rw [hd1_def]; exact Finset.sum_eq_zero fun l _ => by simp [(h0 l).1],
      by rw [hd2_def]; exact Finset.sum_eq_zero fun l _ => by simp [(h0 l).2]⟩
  exact V4LRU.LocalHaarCoords.bilinear_coord_bounds d1Of d2Of μ_eff hd1_mul hd2_mul hd_inv1 hd_inv2 hd_one

/-- Step 5 helper: Newton-Hensel implicit root `vStar`, linear approximation, uniqueness,
Lipschitz bound, and clearing-denominators vanishing of `Q_F`. -/
private lemma step5_hensel_core {m s r' : ℕ}
    {F K B Ev : Type} [Field F] [Field K] [Field B] [Field Ev]
    [Valued K (WithZero (Multiplicative ℤ))] [CompleteSpace K]
    {ΓE : Type} [LinearOrderedCommGroupWithZero ΓE] [Valued Ev ΓE]
    [Algebra F B]
    (inc : B →+* Ev) (ι : K →+* Ev) (eF : F →+* K)
    (hι_eF : ∀ a, ι (eF a) = inc (algebraMap F B a))
    {γ : ΓE} (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1)
    (hι_bd : ∀ (x : K) (k : ℤ), Valued.v x ≤ WithZero.exp k → Valued.v (ι x) ≤ γ ^ (-k))
    (harch : ∀ x : Ev, x ≠ 0 → ∃ k : ℕ, γ ^ k < Valued.v x ∧ Valued.v x < γ ^ (-(k : ℤ)))
    (π : Kˣ) (hπ_v : Valued.v π.val = WithZero.exp (-1))
    (Q_F : Ideal (MvPolynomial (Fin m ⊕ Fin m) F))
    (f : Fin s → MvPolynomial (Fin m ⊕ Fin m) F)
    (Ggen : Finset (MvPolynomial (Fin m ⊕ Fin m) F))
    (eqv : (Fin r' ⊕ Fin s) ≃ (Fin m ⊕ Fin m))
    (J0F : Matrix (Fin s) (Fin s) F)
    (hJ0F_def : ∀ k j, J0F k j = eval 0 (pderiv (eqv (Sum.inr j)) (f k)))
    (hJ0F_det : IsUnit J0F.det)
    (hQF_ev0 : ∀ h ∈ Q_F, eval 0 h = 0)
    (hf_mem : ∀ k, f k ∈ Q_F)
    (hGgen : Q_F = Ideal.span (Ggen : Set (MvPolynomial (Fin m ⊕ Fin m) F)))
    (hGgen_clear : ∀ h ∈ Ggen, ∃ δ : MvPolynomial (Fin m ⊕ Fin m) B,
      eval 0 δ ≠ 0 ∧
      δ * MvPolynomial.map (algebraMap F B) h ∈
        Ideal.span (Set.range fun k => MvPolynomial.map (algebraMap F B) (f k))) :
    let fK : Fin s → MvPolynomial (Fin r' ⊕ Fin s) K := fun k => rename eqv.symm (MvPolynomial.map eF (f k))
    let J0K : Matrix (Fin s) (Fin s) K := Matrix.of fun b a => eval 0 (pderiv (Sum.inr a) (fK b))
    ∃ (vStar : (Fin r' → K) → Fin s → K) (M0 C_vstar C_lin M_uniq M_lip C_lip : ℕ),
      (∀ k, eval 0 (fK k) = 0) ∧
      (∀ u : Fin r' → K, (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M0 : ℤ))) →
        (∀ b, eval (Sum.elim u (vStar u)) (fK b) = 0)) ∧
      (∀ u : Fin r' → K, ∀ M : ℕ, C_vstar ≤ M →
        (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M : ℤ))) →
        ∀ a, Valued.v (vStar u a) ≤ WithZero.exp (-((M : ℤ) - C_vstar))) ∧
      (∀ u : Fin r' → K, ∀ M : ℕ, M0 ≤ M →
        (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M : ℤ))) →
        ∀ a, Valued.v (vStar u a) ≤ WithZero.exp (-((M : ℤ) - C_lip))) ∧
      (∀ u : Fin r' → K, ∀ M : ℕ, M0 ≤ M →
        (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M : ℤ))) →
        let v1 := fun a => eval u (-∑ b, C (J0K⁻¹ a b) * bind₁ (Sum.elim X 0) (fK b))
        ∀ a, Valued.v (vStar u a - v1 a) ≤ WithZero.exp (-((M : ℤ) * 2 - C_lin))) ∧
      (∀ u v₁ v₂,
        (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M_uniq : ℤ))) →
        (∀ a, Valued.v (v₁ a) ≤ WithZero.exp (-(M_uniq : ℤ))) →
        (∀ a, Valued.v (v₂ a) ≤ WithZero.exp (-(M_uniq : ℤ))) →
        (∀ b, eval (Sum.elim u v₁) (fK b) = 0) →
        (∀ b, eval (Sum.elim u v₂) (fK b) = 0) →
        v₁ = v₂) ∧
      (∀ u₁ u₂ v₁ v₂ Δ,
        (∀ i, Valued.v (u₁ i) ≤ WithZero.exp (-(M_lip : ℤ))) →
        (∀ i, Valued.v (u₂ i) ≤ WithZero.exp (-(M_lip : ℤ))) →
        (∀ a, Valued.v (v₁ a) ≤ WithZero.exp (-(M_lip : ℤ))) →
        (∀ a, Valued.v (v₂ a) ≤ WithZero.exp (-(M_lip : ℤ))) →
        (∀ i, Valued.v (u₁ i - u₂ i) ≤ Δ) →
        (∀ b, eval (Sum.elim u₁ v₁) (fK b) = 0) →
        (∀ b, eval (Sum.elim u₂ v₂) (fK b) = 0) →
        ∀ a, Valued.v (v₁ a - v₂ a) ≤ WithZero.exp (C_lip : ℤ) * Δ) ∧
      (∀ u : Fin r' → K, ∀ M : ℕ, M0 ≤ M →
        (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M : ℤ))) →
        let wK := fun z : Fin m ⊕ Fin m => Sum.elim u (vStar u) (eqv.symm z)
        ∀ h ∈ Q_F.map (MvPolynomial.map (algebraMap F B)), eval₂ inc (ι ∘ wK) h = 0) ∧
      M_uniq ≤ M0 ∧ M_lip ≤ M0 ∧ C_vstar + M_uniq ≤ M0 ∧ C_vstar + M_lip ≤ M0 := by
  classical
  intro fK J0K
  have hfK0 : ∀ k, eval 0 (fK k) = 0 := fun k => by
    dsimp [fK]; rw [eval_rename, show (0 : Fin r' ⊕ Fin s → K) ∘ eqv.symm = 0 from rfl,
      eval_zero, constantCoeff_eq, coeff_map, ← constantCoeff_eq, ← eval_zero]
    have := congrArg eF (hQF_ev0 (f k) (hf_mem k)); rwa [map_zero] at this
  have hJ0K_eq : J0K = J0F.map eF := by
    ext b a; dsimp [J0K, fK]; rw [hJ0F_def b a]
    rw [eval_zero, eval_zero, constantCoeff_eq, constantCoeff_eq, coeff_pderiv, coeff_pderiv,
      zero_add, zero_add]
    have h0 : (0 : (Fin r' ⊕ Fin s) →₀ ℕ) (Sum.inr a) = 0 := rfl
    have h0' : (0 : (Fin m ⊕ Fin m) →₀ ℕ) (eqv (Sum.inr a)) = 0 := rfl
    simp only [h0, h0', Nat.cast_zero, zero_add, mul_one]
    have hren := coeff_rename_mapDomain eqv.symm eqv.symm.injective (MvPolynomial.map eF (f b))
      (Finsupp.single (eqv (Sum.inr a)) 1)
    rw [Finsupp.mapDomain_single, Equiv.symm_apply_apply] at hren
    rw [hren, coeff_map]
  have hJ0K : IsUnit J0K.det := by
    rw [hJ0K_eq, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hJ0F_det.map eF
  obtain ⟨vIter, N0, vStar, hvIter_mem, hres, hv_spec⟩ :=
    ICCDL.newton_hensel π hπ_v fK hfK0 J0K (fun _ _ => rfl) hJ0K
  obtain ⟨C0_raw, hC0_raw⟩ := (hv_spec 0 (fun _ => by simp)).2.2 0
  have hv0_bd : ∃ C_v0 : ℕ, ∀ u' : Fin r' → K, ∀ M : ℕ,
      (∀ i, Valued.v (u' i) ≤ WithZero.exp (-(M : ℤ))) →
      ∀ a, Valued.v (eval u' (vIter 0 a)) ≤ WithZero.exp (-((M : ℤ) - C_v0)) := by
    choose fn0 hfn0 using fun t : Fin s × (Fin r' →₀ ℕ) =>
      V4LRU.LocalHaarCoords.hex_nat_val ((vIter 0 t.1).coeff t.2)
    let Ssup := (Finset.univ : Finset (Fin s)).biUnion fun a => (vIter 0 a).support.image fun β => (a, β)
    let C_v0 : ℕ := Ssup.sup fn0
    refine ⟨C_v0, fun u' M hu a => ?_⟩
    rw [eval_eq']
    refine V4LRU.LocalHaarCoords.val_sum_le Valued.v _ _ _ fun β hβ => ?_
    rw [map_mul, map_prod]
    have hcoeff : Valued.v ((vIter 0 a).coeff β) ≤ WithZero.exp (C_v0 : ℤ) :=
      (hfn0 (a, β)).trans (WithZero.exp_le_exp.mpr (by
        exact_mod_cast Finset.le_sup (f := fn0)
          (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_image_of_mem _ hβ⟩)))
    have hdeg : 1 ≤ ∑ i : Fin r', β i := by
      have h1 : 1 ≤ β.sum (fun _ e => e) := hvIter_mem 0 a β hβ
      have hs : ∑ i ∈ β.support, β i = ∑ i : Fin r', β i :=
        Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
      exact hs ▸ h1
    have hmon : ∏ i : Fin r', Valued.v (u' i ^ β i) ≤ WithZero.exp (-(M : ℤ)) := by
      have hp : ∏ i : Fin r', Valued.v (u' i ^ β i) ≤
          ∏ i : Fin r', WithZero.exp (-((M : ℤ) * (β i : ℤ))) :=
        Finset.prod_le_prod' fun i _ => by
          rw [map_pow]
          exact (pow_le_pow_left' (hu i) (β i)).trans_eq (by rw [← WithZero.exp_nsmul]; congr 1; ring)
      refine hp.trans ?_
      have heq : ∀ T : Finset (Fin r'), ∏ i ∈ T, WithZero.exp (-((M : ℤ) * (β i : ℤ))) =
          WithZero.exp (-((M : ℤ) * (∑ i ∈ T, β i : ℕ))) := fun T => by
        induction T using Finset.induction_on with
        | empty => simp
        | insert i T hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← WithZero.exp_add]
          congr 1; push_cast; ring
      rw [heq Finset.univ]; refine WithZero.exp_le_exp.mpr ?_
      have : (1 : ℤ) ≤ ((∑ i : Fin r', β i : ℕ) : ℤ) := by exact_mod_cast hdeg
      nlinarith
    exact (mul_le_mul' hcoeff hmon).trans_eq (by rw [← WithZero.exp_add]; congr 1; ring)
  obtain ⟨C_v0, hv0_bd⟩ := hv0_bd
  let C_vstar : ℕ := max C0_raw C_v0
  have hvStar_raw : ∀ u : Fin r' → K, ∀ M : ℕ, C_vstar ≤ M →
      (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M : ℤ))) →
      ∀ a, Valued.v (vStar u a) ≤ WithZero.exp (-((M : ℤ) - C_vstar)) := fun u M hM hu a => by
    have h1 := hC0_raw u M (le_trans (le_max_left _ _) hM) hu a
    have h2 := hv0_bd u M hu a
    rw [show vStar u a = (vStar u a - eval u (vIter 0 a)) + eval u (vIter 0 a) by ring]
    exact (Valued.v.map_add _ _).trans (max_le
      (h1.trans (WithZero.exp_le_exp.mpr (by dsimp [C_vstar] at *; omega)))
      (h2.trans (WithZero.exp_le_exp.mpr (by dsimp [C_vstar] at *; omega))))
  obtain ⟨C1_raw, hC1_raw⟩ := (hv_spec 0 (fun _ => by simp)).2.2 1
  obtain ⟨M_lin, C_lin, hlin_approx⟩ :=
    V4LRU.LocalCongruence2.linear_approx_of_powIdeal2 fK hfK0 J0K (fun _ _ => rfl) hJ0K
      (vIter 1) (hvIter_mem 1) (hres 1) vStar N0 C1_raw (fun u M hM hu a => hC1_raw u M (le_trans (le_max_right _ _) hM) hu a)
  obtain ⟨M_δ, hclear⟩ := V4LRU.LocalHaarCoords.eval_QF_zero_of_clear inc ι eF hι_eF
    hγ_pos hγ_lt1 hι_bd harch Q_F f Ggen hGgen hGgen_clear eqv
  obtain ⟨M_uniq, huniq⟩ := V4LRU.LocalCongruence.unique_root_small fK J0K (fun _ _ => rfl) hJ0K
  obtain ⟨M_lip, C_lip, hlip⟩ := V4LRU.LocalCongruence2.lipschitz_root_small fK J0K (fun _ _ => rfl) hJ0K
  let M0 : ℕ := max (max N0 (M_δ + C_vstar)) (max M_lin (max C1_raw (max (M_uniq + C_vstar) (M_lip + C_vstar))))
  refine ⟨vStar, M0, C_vstar, C_lin, M_uniq, M_lip, C_lip, hfK0,
    fun u hu => (hv_spec u (fun i => (hu i).trans (WithZero.exp_le_exp.mpr (by dsimp [M0]; omega)))).1,
    hvStar_raw, ?_, ?_, huniq, hlip, ?_,
    by dsimp [M0]; omega, by dsimp [M0]; omega, by dsimp [M0]; omega, by dsimp [M0]; omega⟩
  · intro u M hM hu a
    have hv_small : ∀ a', Valued.v (vStar u a') ≤ WithZero.exp (-(M_lip : ℤ)) := fun a' =>
      (hvStar_raw u M (by dsimp [M0] at hM; omega) hu a').trans (WithZero.exp_le_exp.mpr (by dsimp [M0] at hM; omega))
    have hfK0' : ∀ b : Fin s, eval (Sum.elim (0 : Fin r' → K) (0 : Fin s → K)) (fK b) = 0 := fun b => by
      have : Sum.elim (0 : Fin r' → K) (0 : Fin s → K) = 0 := funext fun t => by cases t <;> rfl
      rw [this]; exact hfK0 b
    have h := (hlip u 0 (vStar u) 0 (WithZero.exp (-(M : ℤ)))
      (fun i => (hu i).trans (WithZero.exp_le_exp.mpr (by dsimp [M0] at hM; omega)))
      (fun _ => by simp) hv_small (fun _ => by simp)
      (fun i => by simpa using hu i)
      (hv_spec u (fun i => (hu i).trans (WithZero.exp_le_exp.mpr (by dsimp [M0] at hM; omega)))).1
      hfK0' a)
    simpa [sub_zero, ← WithZero.exp_add, add_comm, sub_eq_add_neg] using h
  · intro u M hM hu
    exact hlin_approx u M (by dsimp [M0] at hM; omega) hu
  · intro u M hM hu wK h hh
    have hv_spec_u := hv_spec u (fun i => (hu i).trans (WithZero.exp_le_exp.mpr (by dsimp [M0] at hM; omega)))
    have hwK_bd : ∀ z : Fin m ⊕ Fin m, Valued.v (wK z) ≤ WithZero.exp (-(M_δ : ℤ)) := fun z =>
      Sum.casesOn (motive := fun t => Valued.v (Sum.elim u (vStar u) t) ≤ WithZero.exp (-(M_δ : ℤ))) (eqv.symm z)
        (fun i => (hu i).trans (WithZero.exp_le_exp.mpr (by dsimp [M0] at hM; omega)))
        (fun a => (hvStar_raw u M (by dsimp [M0] at hM; omega) hu a).trans
          (WithZero.exp_le_exp.mpr (by dsimp [M0] at hM; omega)))
    exact hclear wK hwK_bd (fun b => by
      have : wK ∘ eqv = Sum.elim u (vStar u) := funext fun t => by simp [wK]
      rw [this]; exact hv_spec_u.1 b) h hh

/-- Step 7 helper: finish local commensurability from `lieG_basis_and_ad_det`, `desc_ad_matrix`,
and the Step 5 Hensel bounds. -/
private lemma step7_commensurable_finish {n m s r' dFull : ℕ}
    {F K B Ev ΓE : Type} [Field F] [Field K] [Field B] [Field Ev]
    [Valued K (WithZero (Multiplicative ℤ))] [CompleteSpace K]
    [LinearOrderedCommGroupWithZero ΓE] [Valued Ev ΓE]
    [Algebra F B]
    (inc : B →+* Ev) (ι : K →+* Ev) (eF : F →+* K)
    (hι_eF : ∀ a, ι (eF a) = inc (algebraMap F B a))
    {γ : ΓE} (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1)
    (hval_iff : ∀ (x : K) (k : ℤ), Valued.v (ι x) ≤ γ ^ (-k) ↔ Valued.v x ≤ WithZero.exp k)
    (harch : ∀ x : Ev, x ≠ 0 → ∃ k : ℕ, γ ^ k < Valued.v x ∧ Valued.v x < γ ^ (-(k : ℤ)))
    (π : Kˣ) (hπ_v : Valued.v π.val = WithZero.exp (-1))
    (hfin_res : Finite (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring))
    (e : Fin m → Matrix (Fin n) (Fin n) B)
    (eFull : Fin dFull → Matrix (Fin n) (Fin n) B)
    (A_mat : Matrix (Fin m) (Fin dFull) F)
    (P_mat : Matrix (Fin m) (Fin dFull) F)
    (coeffEv : Fin dFull → Matrix (Fin n) (Fin n) Ev)
    (he_to_full : ∀ k, e k = ∑ l, algebraMap F B (A_mat k l) • eFull l)
    (hPA : ∀ j k, ∑ l, P_mat j l * A_mat k l = if j = k then 1 else 0)
    (hdual_Ev : ∀ l l', ∑ i, ∑ j, coeffEv l i j * (eFull l').map inc i j = if l = l' then 1 else 0)
    (hcoord_sum_Ev : ∀ (t : Fin dFull → K) (l : Fin dFull),
      ∑ i, ∑ j, coeffEv l i j * (∑ l', ι (t l') • (eFull l').map inc) i j = ι (t l))
    (f : Fin s → MvPolynomial (Fin m ⊕ Fin m) F)
    (hf0 : ∀ b, eval 0 (f b) = 0)
    (eqv : (Fin r' ⊕ Fin s) ≃ (Fin m ⊕ Fin m))
    (J0F : Matrix (Fin s) (Fin s) F)
    (hJ0F_def : ∀ k j, J0F k j = eval 0 (pderiv (eqv (Sum.inr j)) (f k)))
    (cCol : Fin r' → Fin m ⊕ Fin m → F)
    (hcCol_inl : ∀ j i, cCol j (eqv (Sum.inl i)) = if i = j then 1 else 0)
    (hcCol_inr : ∀ j a, cCol j (eqv (Sum.inr a)) = -∑ b : Fin s, J0F⁻¹ a b * eval 0 (pderiv (eqv (Sum.inl j)) (f b)))
    (hcCol_neg : ∀ j k, cCol j (Sum.inr k) = -cCol j (Sum.inl k))
    (Hv : Subgroup (Matrix (Fin n) (Fin n) Ev)ˣ)
    (Kv : Subgroup ↥Hv) (hKv_cpt : IsCompact (Kv : Set Hv))
    (hKv : ∀ g : Hv, g ∈ Kv ↔ ∀ i j,
      g.val.val i j ∈ (Valued.v (R := Ev)).valuationSubring ∧
      g.val.inv i j ∈ (Valued.v (R := Ev)).valuationSubring)
    (g : ↥Hv)
    (c1Of c2Of : ↥Hv → Fin dFull → K)
    (hc1_def : ∀ x l, ι (c1Of x l) = ∑ i, ∑ j, coeffEv l i j * (x.val.val - 1) i j)
    (hc2_def : ∀ x l, ι (c2Of x l) = ∑ i, ∑ j, coeffEv l i j * (x.val.inv - 1) i j)
    (d1Of d2Of : ↥Hv → Fin m → K)
    (hd1_def : ∀ x k, d1Of x k = ∑ l, eF (P_mat k l) * c1Of x l)
    (hd2_def : ∀ x k, d2Of x k = ∑ l, eF (P_mat k l) * c2Of x l)
    (hd1_eq : ∀ x : ↥Hv, x.val.val - 1 = ∑ k, ι (d1Of x k) • (e k).map inc)
    (hd2_eq : ∀ x : ↥Hv, x.val.inv - 1 = ∑ k, ι (d2Of x k) • (e k).map inc)
    (hcont_u : ∀ i, Continuous (fun x : ↥Hv => Sum.elim (d1Of x) (d2Of x) (eqv (Sum.inl i))))
    (hcont_w : ∀ z, Continuous (fun x : ↥Hv => Sum.elim (d1Of x) (d2Of x) z))
    (C_Q : ℕ)
    (hw_mul : ∀ x y : ↥Hv, ∀ M : ℕ,
      (∀ z, Valued.v (Sum.elim (d1Of x) (d2Of x) z) ≤ WithZero.exp (-(M : ℤ))) →
      (∀ z, Valued.v (Sum.elim (d1Of y) (d2Of y) z) ≤ WithZero.exp (-(M : ℤ))) →
      ∀ z, Valued.v (Sum.elim (d1Of (x * y)) (d2Of (x * y)) z -
        Sum.elim (d1Of x) (d2Of x) z - Sum.elim (d1Of y) (d2Of y) z) ≤
        WithZero.exp (-((M : ℤ) * 2 - C_Q)))
    (hw_inv : ∀ (x : ↥Hv) (D : ℤ),
      (∀ z, Valued.v (Sum.elim (d1Of x) (d2Of x) z) ≤ WithZero.exp D) →
      ∀ z, Valued.v (Sum.elim (d1Of x⁻¹) (d2Of x⁻¹) z + Sum.elim (d1Of x) (d2Of x) z) ≤
        WithZero.exp (2 * D + C_Q))
    (hdiff_w : ∀ (x y : ↥Hv) (M : ℕ),
      (∀ z, Valued.v (Sum.elim (d1Of x) (d2Of x) z) ≤ WithZero.exp (-(M : ℤ))) →
      (∀ z, Valued.v (Sum.elim (d1Of y) (d2Of y) z) ≤ WithZero.exp (-(M : ℤ))) →
      ∀ Δw : WithZero (Multiplicative ℤ),
      (∀ z, Valued.v (Sum.elim (d1Of y) (d2Of y) z - Sum.elim (d1Of x) (d2Of x) z) ≤ Δw) →
      ∀ z, Valued.v (Sum.elim (d1Of (x⁻¹ * y)) (d2Of (x⁻¹ * y)) z -
        (Sum.elim (d1Of y) (d2Of y) z - Sum.elim (d1Of x) (d2Of x) z)) ≤
        WithZero.exp (-((M : ℤ) - C_Q)) * Δw)
    (vStar : (Fin r' → K) → Fin s → K)
    (M0 C_vstar C_lin M_uniq M_lip C_lip : ℕ)
    (hM_uniq_le : M_uniq ≤ M0) (hM_lip_le : M_lip ≤ M0)
    (hC_uniq_le : C_vstar + M_uniq ≤ M0) (hC_lip_le : C_vstar + M_lip ≤ M0)
    (hfK0 : ∀ k, eval 0 (rename eqv.symm (MvPolynomial.map eF (f k))) = 0)
    (hv_van : ∀ u : Fin r' → K, (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M0 : ℤ))) →
      ∀ b, eval (Sum.elim u (vStar u)) (rename eqv.symm (MvPolynomial.map eF (f b))) = 0)
    (hvStar_raw : ∀ u : Fin r' → K, ∀ M : ℕ, C_vstar ≤ M →
      (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M : ℤ))) →
      ∀ a, Valued.v (vStar u a) ≤ WithZero.exp (-((M : ℤ) - C_vstar)))
    (hvStar_bd : ∀ u : Fin r' → K, ∀ M : ℕ, M0 ≤ M →
      (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M : ℤ))) →
      ∀ a, Valued.v (vStar u a) ≤ WithZero.exp (-((M : ℤ) - C_lip)))
    (hlin_approx : ∀ u : Fin r' → K, ∀ M : ℕ, M0 ≤ M →
      (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M : ℤ))) →
      let fK := fun k => rename eqv.symm (MvPolynomial.map eF (f k))
      let J0K := Matrix.of fun b a => eval 0 (pderiv (Sum.inr a) (fK b))
      let v1 := fun a => eval u (-∑ b, C (J0K⁻¹ a b) * bind₁ (Sum.elim X 0) (fK b))
      ∀ a, Valued.v (vStar u a - v1 a) ≤ WithZero.exp (-((M : ℤ) * 2 - C_lin)))
    (huniq : ∀ u v₁ v₂,
      (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M_uniq : ℤ))) →
      (∀ a, Valued.v (v₁ a) ≤ WithZero.exp (-(M_uniq : ℤ))) →
      (∀ a, Valued.v (v₂ a) ≤ WithZero.exp (-(M_uniq : ℤ))) →
      (∀ b, eval (Sum.elim u v₁) (rename eqv.symm (MvPolynomial.map eF (f b))) = 0) →
      (∀ b, eval (Sum.elim u v₂) (rename eqv.symm (MvPolynomial.map eF (f b))) = 0) →
      v₁ = v₂)
    (hlip : ∀ u₁ u₂ v₁ v₂ Δ,
      (∀ i, Valued.v (u₁ i) ≤ WithZero.exp (-(M_lip : ℤ))) →
      (∀ i, Valued.v (u₂ i) ≤ WithZero.exp (-(M_lip : ℤ))) →
      (∀ a, Valued.v (v₁ a) ≤ WithZero.exp (-(M_lip : ℤ))) →
      (∀ a, Valued.v (v₂ a) ≤ WithZero.exp (-(M_lip : ℤ))) →
      (∀ i, Valued.v (u₁ i - u₂ i) ≤ Δ) →
      (∀ b, eval (Sum.elim u₁ v₁) (rename eqv.symm (MvPolynomial.map eF (f b))) = 0) →
      (∀ b, eval (Sum.elim u₂ v₂) (rename eqv.symm (MvPolynomial.map eF (f b))) = 0) →
      ∀ a, Valued.v (v₁ a - v₂ a) ≤ WithZero.exp (C_lip : ℤ) * Δ)
    (hfK_van_x : ∀ x : ↥Hv, ∀ b : Fin s,
      eval (Sum.elim (fun i => Sum.elim (d1Of x) (d2Of x) (eqv (Sum.inl i)))
        (fun a => Sum.elim (d1Of x) (d2Of x) (eqv (Sum.inr a))))
        (rename eqv.symm (MvPolynomial.map eF (f b))) = 0)
    (MgK : (Matrix (Fin r') (Fin r') K)ˣ)
    (hdet : MgK.val.det = 1)
    (hMgK_eq : ∀ j, g.val.val * (∑ k, algebraMap F B (cCol j (Sum.inl k)) • e k).map inc * g.val.inv =
      ∑ i, ι (MgK.val i j) • (∑ k, algebraMap F B (cCol i (Sum.inl k)) • e k).map inc)
    (hMgKinv_eq : ∀ j, g.val⁻¹.val * (∑ k, algebraMap F B (cCol j (Sum.inl k)) • e k).map inc * g.val⁻¹.inv =
      ∑ i, ι (MgK.inv i j) • (∑ k, algebraMap F B (cCol i (Sum.inl k)) • e k).map inc)
    (hxOf_Hv : ∀ u : Fin r' → K, ∀ M : ℕ, M0 ≤ M →
      (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M : ℤ))) →
      let wK := fun z : Fin m ⊕ Fin m => Sum.elim u (vStar u) (eqv.symm z)
      let A1 : Matrix (Fin n) (Fin n) Ev := 1 + ∑ k : Fin m, ι (wK (Sum.inl k)) • (e k).map inc
      let A2 : Matrix (Fin n) (Fin n) Ev := 1 + ∑ k : Fin m, ι (wK (Sum.inr k)) • (e k).map inc
      ∃ xU : ↥Hv, xU.val.val = A1 ∧ xU.val.inv = A2) :
    let Kg : Subgroup ↥Hv := Kv.map (MulAut.conj g).toMonoidHom
    Nat.card (↥Kv ⧸ (Kv ⊓ Kg).subgroupOf Kv) =
    Nat.card (↥Kg ⧸ (Kv ⊓ Kg).subgroupOf Kg) := by
  classical
  let eEv : Fin m → Matrix (Fin n) (Fin n) Ev := fun k => (e k).map inc
  let eFullEv : Fin dFull → Matrix (Fin n) (Fin n) Ev := fun k => (eFull k).map inc
  let wOf : ↥Hv → Fin m ⊕ Fin m → K := fun x => Sum.elim (d1Of x) (d2Of x)
  let uOf : ↥Hv → Fin r' → K := fun x i => wOf x (eqv (Sum.inl i))
  let vOf : ↥Hv → Fin s → K := fun x a => wOf x (eqv (Sum.inr a))
  let fK : Fin s → MvPolynomial (Fin r' ⊕ Fin s) K := fun k => rename eqv.symm (MvPolynomial.map eF (f k))
  let J0K : Matrix (Fin s) (Fin s) K := Matrix.of fun b a => eval 0 (pderiv (Sum.inr a) (fK b))
  choose NeE hNeE using fun t : Fin m × Fin n × Fin n =>
    V4LRU.LocalHaarCoords.hex_nat_val_E hγ_pos hγ_lt1 harch (inc (e t.1 t.2.1 t.2.2))
  let CeE : ℕ := Finset.univ.sup NeE
  have hCeE : ∀ k i j, Valued.v (eEv k i j) ≤ γ ^ (-(CeE : ℤ)) := fun k i j =>
    (hNeE (k, i, j)).trans (zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (by
      have := Finset.le_sup (f := NeE) (Finset.mem_univ (k, i, j)); omega))
  choose Ns' hNs' using fun t : Fin r' × Fin r' => V4LRU.LocalHaarCoords.hex_nat_val (MgK.val t.1 t.2)
  choose Ns2 hNs2 using fun t : Fin r' × Fin r' => V4LRU.LocalHaarCoords.hex_nat_val (MgK.inv t.1 t.2)
  let s' : ℕ := max (Finset.univ.sup Ns') (Finset.univ.sup Ns2)
  have hMg_bd : ∀ i j, Valued.v (MgK.val i j) ≤ WithZero.exp (s' : ℤ) ∧
      Valued.v (MgK.inv i j) ≤ WithZero.exp (s' : ℤ) := fun i j =>
    ⟨(hNs' (i, j)).trans (WithZero.exp_le_exp.mpr (by
        have := Finset.le_sup (f := Ns') (Finset.mem_univ (i, j)); dsimp [s']; omega)),
     (hNs2 (i, j)).trans (WithZero.exp_le_exp.mpr (by
        have := Finset.le_sup (f := Ns2) (Finset.mem_univ (i, j)); dsimp [s']; omega))⟩
  let M_base : ℕ := max (max M0 CeE) (max (max M_uniq M_lip) (C_vstar + M_uniq + M_lip))
  have hlin_H : ∀ x : ↥Hv, ∀ M : ℕ, M_base ≤ M →
      (∀ z, Valued.v (wOf x z) ≤ WithZero.exp (-(M : ℤ))) →
      let v1 := fun a => eval (uOf x) (-∑ b, C (J0K⁻¹ a b) * bind₁ (Sum.elim X 0) (fK b))
      ∀ a, Valued.v (wOf x (eqv (Sum.inr a)) - v1 a) ≤ WithZero.exp (-((M : ℤ) * 2 - C_lin)) :=
    fun x M hM hx a => by
      have hv_eq : vOf x = vStar (uOf x) := huniq (uOf x) (vOf x) (vStar (uOf x))
        (fun i => (hx (eqv (Sum.inl i))).trans (WithZero.exp_le_exp.mpr (by dsimp [M_base] at hM; omega)))
        (fun a' => (hx (eqv (Sum.inr a'))).trans (WithZero.exp_le_exp.mpr (by dsimp [M_base] at hM; omega)))
        (fun a' => (hvStar_raw (uOf x) M (by dsimp [M_base] at hM; omega)
          (fun i => hx (eqv (Sum.inl i))) a').trans (WithZero.exp_le_exp.mpr (by dsimp [M_base] at hM; omega)))
        (hfK_van_x x) (hv_van (uOf x) (fun i => (hx (eqv (Sum.inl i))).trans
          (WithZero.exp_le_exp.mpr (by dsimp [M_base] at hM; omega))))
      change Valued.v (vOf x a - _) ≤ _; rw [hv_eq]
      exact hlin_approx (uOf x) M (by dsimp [M_base] at hM; omega) (fun i => hx (eqv (Sum.inl i))) a
  have hd_inv1 : ∀ x : ↥Hv, d1Of x⁻¹ = d2Of x := fun x => funext fun k => by
    rw [hd1_def, hd2_def]; exact Finset.sum_congr rfl fun l _ => by
      congr 1; exact ι.injective (by rw [hc1_def, hc2_def]; rfl)
  obtain ⟨C_g1, hcg1⟩ := V4LRU.LocalHaarConj.conj_coord_bounds inc ι eF hι_eF hγ_pos hγ_lt1 hval_iff harch
    e eFull coeffEv A_mat P_mat he_to_full hPA (fun k l => by rw [hdual_Ev k l]; by_cases h : k = l <;> simp [h, eq_comm]) f eqv J0F hJ0F_def hf0
    cCol hcCol_inl hcCol_inr hcCol_neg
    Subtype.val (fun _ _ => rfl) (fun _ => rfl) c1Of c2Of hc1_def hc2_def d1Of d2Of
    hd1_def hd2_def hd1_eq hd2_eq M_base C_lin C_Q hlin_H
    (fun x D hx k => by simpa [hd_inv1] using hw_inv x D hx (Sum.inl k)) g MgK.val hMgK_eq
  obtain ⟨C_g2, hcg2⟩ := V4LRU.LocalHaarConj.conj_coord_bounds inc ι eF hι_eF hγ_pos hγ_lt1 hval_iff harch
    e eFull coeffEv A_mat P_mat he_to_full hPA (fun k l => by rw [hdual_Ev k l]; by_cases h : k = l <;> simp [h, eq_comm]) f eqv J0F hJ0F_def hf0
    cCol hcCol_inl hcCol_inr hcCol_neg
    Subtype.val (fun _ _ => rfl) (fun _ => rfl) c1Of c2Of hc1_def hc2_def d1Of d2Of
    hd1_def hd2_def hd1_eq hd2_eq M_base C_lin C_Q hlin_H
    (fun x D hx k => by simpa [hd_inv1] using hw_inv x D hx (Sum.inl k)) g⁻¹ MgK.inv hMgKinv_eq
  have hd_one : ∀ j, d1Of 1 j = 0 ∧ d2Of 1 j = 0 := fun j => by
    have h0 : ∀ l, c1Of 1 l = 0 ∧ c2Of 1 l = 0 := fun l =>
      ⟨ι.injective (by simp [hc1_def]), ι.injective (by simp [hc2_def])⟩
    exact ⟨by rw [hd1_def]; exact Finset.sum_eq_zero fun l _ => by simp [(h0 l).1],
      by rw [hd2_def]; exact Finset.sum_eq_zero fun l _ => by simp [(h0 l).2]⟩
  refine V4LRU.LocalChartSubgroups.commensurable_of_bounds π hπ_v hfin_res Kv hKv_cpt g
    (fun i => eqv (Sum.inl i)) uOf wOf (fun _ _ => rfl) hcont_u hcont_w
    M_base s' C_lip C_Q C_Q C_lip (max C_g1 C_g2) MgK (by rw [hdet, map_one]) hMg_bd
    (fun z => by cases z <;> simp [wOf, hd_one])
    (fun x hx => (hKv x).mpr fun i j => by
      have h1 : ∀ (d : Fin m → K), (∀ k, Valued.v (d k) ≤ WithZero.exp (-(M_base : ℤ))) →
          Valued.v ((1 + ∑ k, ι (d k) • eEv k) i j) ≤ 1 := fun d hd => by
        rw [Matrix.add_apply, Matrix.sum_apply]
        refine (Valued.v.map_add _ _).trans (max_le (by by_cases hij : i = j <;> simp [Matrix.one_apply, hij])
          (val_sum_le Valued.v _ _ 1 fun k _ => by
            rw [Matrix.smul_apply, smul_eq_mul, map_mul]
            exact (mul_le_mul' ((hval_iff (d k) (-(M_base : ℤ))).mpr (hd k)) (hCeE k i j)).trans (by
              rw [neg_neg, ← zpow_add₀ hγ_pos.ne']
              simpa using zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (show (0 : ℤ) ≤ (M_base : ℤ) + -(CeE : ℤ) by
                dsimp [M_base]; omega))))
      refine ⟨?_, ?_⟩
      · rw [eq_add_of_sub_eq' (hd1_eq x)]; exact h1 (d1Of x) fun k => hx (Sum.inl k)
      · rw [eq_add_of_sub_eq' (hd2_eq x)]; exact h1 (d2Of x) fun k => hx (Sum.inr k))
    (fun x M hM hw hu z => by
      rcases eqv.surjective z with ⟨t, rfl⟩
      cases t with
      | inl i => exact (hu i).trans (WithZero.exp_le_exp.mpr (by omega))
      | inr a =>
        have hfK0' : ∀ b : Fin s, eval (Sum.elim (0 : Fin r' → K) (0 : Fin s → K)) (fK b) = 0 := fun b => by
          have : Sum.elim (0 : Fin r' → K) (0 : Fin s → K) = 0 := funext fun t => by cases t <;> rfl
          rw [this]; exact hfK0 b
        have h := hlip (uOf x) 0 (vOf x) 0 (WithZero.exp (-(M : ℤ)))
          (fun i => (hu i).trans (WithZero.exp_le_exp.mpr (by dsimp [M_base] at hM; omega)))
          (fun _ => by simp)
          (fun a' => (hw (eqv (Sum.inr a'))).trans (WithZero.exp_le_exp.mpr (by dsimp [M_base] at hM; omega)))
          (fun _ => by simp) (fun i => by simpa using hu i) (hfK_van_x x) hfK0' a
        simpa [sub_zero, ← WithZero.exp_add, add_comm, sub_eq_add_neg] using h)
    (fun x y M _ hx hy z => hw_mul x y M hx hy z)
    (fun x M _ hx z => (hw_inv x (-(M : ℤ)) hx z).trans (WithZero.exp_le_exp.mpr (by omega)))
    (fun x y M hM hx hy Δu hdu z => by
      have hdw : ∀ w, Valued.v (wOf y w - wOf x w) ≤ WithZero.exp (C_lip : ℤ) * Δu := fun w => by
        rcases eqv.surjective w with ⟨t, rfl⟩
        cases t with
        | inl i =>
          exact (hdu i).trans (by
            calc Δu = 1 * Δu := (one_mul _).symm
              _ ≤ WithZero.exp (C_lip : ℤ) * Δu := mul_le_mul' (by
                  rw [show (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 from rfl, WithZero.exp_le_exp]
                  omega) le_rfl)
        | inr a =>
          exact hlip (uOf y) (uOf x) (vOf y) (vOf x) Δu
            (fun i => (hy (eqv (Sum.inl i))).trans (WithZero.exp_le_exp.mpr (by dsimp [M_base] at hM; omega)))
            (fun i => (hx (eqv (Sum.inl i))).trans (WithZero.exp_le_exp.mpr (by dsimp [M_base] at hM; omega)))
            (fun a' => (hy (eqv (Sum.inr a'))).trans (WithZero.exp_le_exp.mpr (by dsimp [M_base] at hM; omega)))
            (fun a' => (hx (eqv (Sum.inr a'))).trans (WithZero.exp_le_exp.mpr (by dsimp [M_base] at hM; omega)))
            hdu (hfK_van_x y) (hfK_van_x x) a
      exact (hdiff_w x y M hx hy _ hdw z).trans_eq (by
        rw [← mul_assoc, ← WithZero.exp_add]; congr 2; ring))
    (fun x M hM hx => ⟨fun z => ((hcg1 x M hM hx).1 z).trans (WithZero.exp_le_exp.mpr (by omega)),
      fun i => ((hcg1 x M hM hx).2 i).trans (WithZero.exp_le_exp.mpr (by omega))⟩)
    (fun x M hM hx => ⟨fun z => ((hcg2 x M hM hx).1 z).trans (WithZero.exp_le_exp.mpr (by omega)),
      fun i => ((hcg2 x M hM hx).2 i).trans (WithZero.exp_le_exp.mpr (by omega))⟩)
    (fun u M hM hu => by
      let wK : Fin m ⊕ Fin m → K := fun z => Sum.elim u (vStar u) (eqv.symm z)
      obtain ⟨xU, hx1, hx2⟩ := hxOf_Hv u M (by dsimp [M_base] at hM; omega) hu
      have hA1_sub : xU.val.val - 1 = ∑ k, ι (wK (Sum.inl k)) • eEv k := by
        rw [hx1]; exact add_sub_cancel_left _ _
      have hA2_sub : xU.val.inv - 1 = ∑ k, ι (wK (Sum.inr k)) • eEv k := by
        rw [hx2]; exact add_sub_cancel_left _ _
      have hd_rec : ∀ (Mmat : Matrix (Fin n) (Fin n) Ev) (cX : Fin dFull → K) (dT : Fin m → K),
          (∀ l, ι (cX l) = ∑ i, ∑ j, coeffEv l i j * Mmat i j) →
          Mmat = ∑ k, ι (dT k) • eEv k →
          (fun k => ∑ l, eF (P_mat k l) * cX l) = dT := fun Mmat cX dT hcX hMmat => funext fun k => by
        have hcX_eq : ∀ l, cX l = ∑ j, eF (A_mat j l) * dT j := fun l => ι.injective (by
          rw [hcX l, hMmat]
          have hsum : ∑ j, ι (dT j) • eEv j = ∑ l', ι (∑ j, eF (A_mat j l') * dT j) • eFullEv l' := by
            ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
              Finset.mul_sum, Finset.sum_mul]
            have he_s : ∀ j', eEv j' i j = ∑ l', ι (eF (A_mat j' l')) * eFullEv l' i j := fun j' => by
              have h := congrArg inc (congrFun (congrFun (he_to_full j') i) j)
              rw [Matrix.sum_apply, map_sum] at h
              exact h.trans (Finset.sum_congr rfl fun l' _ => by
                change inc (algebraMap F B (A_mat j' l') * eFull l' i j) = _
                rw [map_mul, hι_eF]; rfl)
            simp_rw [he_s, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          rw [hsum, hcoord_sum_Ev])
        simp_rw [hcX_eq, Finset.mul_sum]; rw [Finset.sum_comm]
        calc ∑ j, ∑ l, eF (P_mat k l) * (eF (A_mat j l) * dT j)
            = ∑ j, eF (∑ l, P_mat k l * A_mat j l) * dT j :=
              Finset.sum_congr rfl fun j _ => by
                rw [map_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
          _ = dT k := by simp_rw [hPA k]; simp
      have hw_eq : wOf xU = wK := funext fun z => by
        cases z with
        | inl k =>
          change d1Of xU k = wK (Sum.inl k); rw [funext (hd1_def xU)]
          exact congrFun (hd_rec _ (c1Of xU) (fun j => wK (Sum.inl j)) (hc1_def xU) hA1_sub) k
        | inr k =>
          change d2Of xU k = wK (Sum.inr k); rw [funext (hd2_def xU)]
          exact congrFun (hd_rec _ (c2Of xU) (fun j => wK (Sum.inr j)) (hc2_def xU) hA2_sub) k
      refine ⟨xU, funext fun i => by change wOf xU (eqv (Sum.inl i)) = u i; rw [hw_eq]; simp [wK], fun z => ?_⟩
      rw [hw_eq]; dsimp [wK]; cases eqv.symm z with
      | inl i => exact (hu i).trans (WithZero.exp_le_exp.mpr (by dsimp [M_base] at hM; omega))
      | inr a =>
        exact (hvStar_bd u M (by dsimp [M_base] at hM; omega) hu a).trans
          (WithZero.exp_le_exp.mpr (by dsimp [M_base] at hM; omega)))

private lemma lc_one_and_sub {n : ℕ} {F B Ev : Type} [Field F] [Field B] [Field Ev]
    [Algebra F B] [TopologicalSpace Ev] [ContinuousAdd Ev]
    (σ : (B ≃ₐ[F] B) →* Equiv.Perm (Fin n)) (inc : B →+* Ev) :
    let lc : Set (Matrix (Fin n) (Fin n) Ev) :=
      closure {a | ∃ y : Matrix (Fin n) (Fin n) B,
        ((∀ i j, IsSeparable F (y i j)) ∧ ∀ g0 : B ≃ₐ[F] B, ∀ i j, y (σ g0 i) (σ g0 j) = g0 (y i j)) ∧
        ∀ i j, a i j = inc (y i j)}
    (1 : Matrix (Fin n) (Fin n) Ev) ∈ lc ∧
    (∀ M : Matrix (Fin n) (Fin n) Ev, M ∈ lc → M - 1 ∈ lc) := by
  intro lc
  have h1_lc : (1 : Matrix (Fin n) (Fin n) Ev) ∈ lc :=
    subset_closure ⟨1, ⟨fun i j => by
        by_cases hij : i = j
        · subst hij; rw [Matrix.one_apply_eq]; exact (separableClosure F B).one_mem
        · rw [Matrix.one_apply_ne hij]; exact (separableClosure F B).zero_mem,
      fun g0 i j => by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]⟩,
      fun i j => by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]⟩
  have hneg1 : (-1 : Matrix (Fin n) (Fin n) Ev) ∈ lc :=
    subset_closure ⟨-1, ⟨fun i j => by
        by_cases hij : i = j
        · simp only [Matrix.neg_apply, Matrix.one_apply, hij, ite_true]
          exact (separableClosure F B).neg_mem (separableClosure F B).one_mem
        · simp only [Matrix.neg_apply, Matrix.one_apply, hij, ite_false, neg_zero]
          exact (separableClosure F B).zero_mem,
      fun g0 i j => by by_cases hij : i = j <;> simp [hij]⟩,
      fun i j => by by_cases hij : i = j <;> simp [hij]⟩
  have hadd_lc : ∀ a b : Matrix (Fin n) (Fin n) Ev, a ∈ lc → b ∈ lc → a + b ∈ lc := fun a b ha hb => by
    let S0 := {M : Matrix (Fin n) (Fin n) Ev | ∃ y : Matrix (Fin n) (Fin n) B,
      ((∀ i j, IsSeparable F (y i j)) ∧ ∀ g0 : B ≃ₐ[F] B, ∀ i j, y (σ g0 i) (σ g0 j) = g0 (y i j)) ∧
      ∀ i j, M i j = inc (y i j)}
    have hS_add : ∀ u v, u ∈ S0 → v ∈ S0 → u + v ∈ S0 := by
      rintro u v ⟨yu, ⟨hsu, hfu⟩, hu⟩ ⟨yv, ⟨hsv, hfv⟩, hv⟩
      exact ⟨yu + yv, ⟨fun i j => (separableClosure F B).add_mem (hsu i j) (hsv i j),
        fun g0 i j => by simp [map_add, hfu g0 i j, hfv g0 i j]⟩,
        fun i j => by simp [map_add, hu i j, hv i j]⟩
    have h1 : ∀ u ∈ S0, u + b ∈ closure S0 := fun u hu => by
      have hc : Continuous (fun z : Matrix (Fin n) (Fin n) Ev => u + z) := continuous_const.add continuous_id
      exact closure_mono (by rintro _ ⟨v, hv, rfl⟩; exact hS_add u v hu hv)
        (image_closure_subset_closure_image hc ⟨b, hb, rfl⟩)
    have hc2 : Continuous (fun z : Matrix (Fin n) (Fin n) Ev => z + b) := continuous_id.add continuous_const
    exact closure_mono (fun _ => id) (by
      rw [← closure_closure (s := S0)]
      exact closure_mono (by rintro _ ⟨u, hu, rfl⟩; exact h1 u hu)
        (image_closure_subset_closure_image hc2 ⟨a, ha, rfl⟩))
  exact ⟨h1_lc, fun M hM => by simpa [sub_eq_add_neg] using hadd_lc M (-1) hM hneg1⟩

private lemma eval₂_eval₂' {σ τ R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : S →+* T) (g : τ → T) (h : R →+* S) (k : σ → MvPolynomial τ S) (q : MvPolynomial σ R) :
    eval₂ f g (eval₂ (C.comp h) k q) = eval₂ (f.comp h) (fun z => eval₂ f g (k z)) q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X p i ih => simp [ih]

private lemma span_e_of_Hv {p n m : ℕ} [Fact p.Prime] {F B Ev : Type}
    [Field F] [Field B] [CharP B p] [Field Ev] [CharP Ev p] [Algebra F B]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (b : Fin m → Matrix (Fin n) (Fin n) (ZMod p))
    (hb_span_all : ∀ (E : Type) [Field E] [CharP E p] (g : (Matrix (Fin n) (Fin n) E)ˣ),
      (∀ q ∈ S, eval₂ (Int.castRingHom E) (ICCDL.cdMat g.val g.inv) q = 0) →
      g.val ∈ Submodule.span E (Set.range fun k => (b k).map (ZMod.castHom (dvd_refl p) E)) ∧
      g.inv ∈ Submodule.span E (Set.range fun k => (b k).map (ZMod.castHom (dvd_refl p) E)))
    (L : IntermediateField F B)
    (e : Fin m → Matrix (Fin n) (Fin n) B)
    (Cmat : (Matrix (Fin m) (Fin m) L)ˣ)
    (he_eq : ∀ k, e k = ∑ l : Fin m, (Cmat.val k l).val • (b l).map (ZMod.castHom (dvd_refl p) B))
    (aF : Fin m → F) (h1_eqF : (1 : Matrix (Fin n) (Fin n) B) = ∑ k, algebraMap F B (aF k) • e k)
    (inc : B →+* Ev)
    (g : (Matrix (Fin n) (Fin n) Ev)ˣ)
    (hgS : ∀ q ∈ S, eval₂ (Int.castRingHom Ev) (ICCDL.cdMat g.val g.inv) q = 0) :
    (∃ d : Fin m → Ev, g.val - 1 = ∑ k, d k • (e k).map inc) ∧
    (∃ d : Fin m → Ev, g.inv - 1 = ∑ k, d k • (e k).map inc) := by
  let eEv : Fin m → Matrix (Fin n) (Fin n) Ev := fun k => (e k).map inc
  obtain ⟨hv_sp, hi_sp⟩ := hb_span_all Ev g hgS
  have hb_to_e : ∀ l : Fin m, (b l).map (ZMod.castHom (dvd_refl p) Ev) =
      ∑ k : Fin m, inc (Cmat.inv l k).val • eEv k := fun l => by
    ext i j
    simp only [eEv, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
      he_eq, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc (ZMod.castHom (dvd_refl p) Ev) (b l i j)
        = ∑ t : Fin m, inc (∑ k : Fin m, (Cmat.inv l k).val * (Cmat.val k t).val) *
            (ZMod.castHom (dvd_refl p) Ev) (b t i j) := by
          have h1 : ∀ t, ∑ k : Fin m, (Cmat.inv l k).val * (Cmat.val k t).val =
              if l = t then (1 : B) else 0 := fun t => by
            have := congrFun (congrFun Cmat.inv_val l) t
            have hval : ((Cmat.inv * Cmat.val) l t).val = ∑ k, (Cmat.inv l k).val * (Cmat.val k t).val := by
              change L.val (∑ k, Cmat.inv l k * Cmat.val k t) = _; simp [map_sum, map_mul]
            rw [← hval, this]; by_cases hlt : l = t <;> simp [Matrix.one_apply, hlt]
          simp_rw [h1]; simp
      _ = _ := Finset.sum_congr rfl fun t _ => by
          rw [map_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by
            rw [map_mul, show inc (ZMod.castHom (dvd_refl p) B (b t i j)) =
              ZMod.castHom (dvd_refl p) Ev (b t i j) from
                congrFun (congrArg DFunLike.coe (RingHom.ext_zmod (inc.comp (ZMod.castHom (dvd_refl p) B))
                  (ZMod.castHom (dvd_refl p) Ev))) (b t i j)]; ring
  have hcv : ∀ M : Matrix (Fin n) (Fin n) Ev,
      M ∈ Submodule.span Ev (Set.range fun l => (b l).map (ZMod.castHom (dvd_refl p) Ev)) →
      ∃ d : Fin m → Ev, M - 1 = ∑ k, d k • eEv k := fun M hM => by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hM
    have hc' : M = ∑ l : Fin m, c l • (b l).map (ZMod.castHom (dvd_refl p) Ev) := by
      rw [← hc]; exact Finsupp.sum_fintype c _ fun _ => zero_smul _ _
    refine ⟨fun k => (∑ l, c l * inc (Cmat.inv l k).val) - inc (algebraMap F B (aF k)), ?_⟩
    rw [hc']; ext i j
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib, hb_to_e, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · have := congrArg inc (congrFun (congrFun h1_eqF i) j)
      rw [Matrix.sum_apply, map_sum] at this
      have hlhs : inc ((1 : Matrix (Fin n) (Fin n) B) i j) = (1 : Matrix (Fin n) (Fin n) Ev) i j := by
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      rw [hlhs] at this
      exact this.trans (Finset.sum_congr rfl fun k _ => by
        rw [Matrix.smul_apply, smul_eq_mul, map_mul]; rfl)
  exact ⟨hcv _ hv_sp, hcv _ hi_sp⟩

private lemma step5_hxOf_S {n m s r' : ℕ} {B K Ev : Type}
    [Field B] [Field K] [Field Ev]
    [Valued K (WithZero (Multiplicative ℤ))]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (e : Fin m → Matrix (Fin n) (Fin n) B)
    (inc : B →+* Ev) (ι : K →+* Ev)
    (Q_F_B : Ideal (MvPolynomial (Fin m ⊕ Fin m) B))
    (eqv : (Fin r' ⊕ Fin s) ≃ (Fin m ⊕ Fin m))
    (vStar : (Fin r' → K) → Fin s → K) (M0 : ℕ)
    (hS_in : ∀ q ∈ S,
      eval₂Hom C (fun z : Bool × Fin n × Fin n =>
        if z.1 then C ((1 : Matrix (Fin n) (Fin n) B) z.2.1 z.2.2) +
            ∑ k : Fin m, C (e k z.2.1 z.2.2) * X (Sum.inl k)
        else C ((1 : Matrix (Fin n) (Fin n) B) z.2.1 z.2.2) +
            ∑ k : Fin m, C (e k z.2.1 z.2.2) * X (Sum.inr k)) (MvPolynomial.map (Int.castRingHom B) q) ∈ Q_F_B)
    (hmat_in : ∀ q ∈ ICCDL.matrixUnitEqs B n,
      eval₂Hom C (fun z : Bool × Fin n × Fin n =>
        if z.1 then C ((1 : Matrix (Fin n) (Fin n) B) z.2.1 z.2.2) +
            ∑ k : Fin m, C (e k z.2.1 z.2.2) * X (Sum.inl k)
        else C ((1 : Matrix (Fin n) (Fin n) B) z.2.1 z.2.2) +
            ∑ k : Fin m, C (e k z.2.1 z.2.2) * X (Sum.inr k)) q ∈ Q_F_B)
    (hkill_Q_all : ∀ u : Fin r' → K, ∀ M : ℕ, M0 ≤ M →
      (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M : ℤ))) →
      let wK := fun z : Fin m ⊕ Fin m => Sum.elim u (vStar u) (eqv.symm z)
      ∀ h ∈ Q_F_B, eval₂ inc (ι ∘ wK) h = 0) :
    ∀ u : Fin r' → K, ∀ M : ℕ, M0 ≤ M →
      (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M : ℤ))) →
      let wK := fun z : Fin m ⊕ Fin m => Sum.elim u (vStar u) (eqv.symm z)
      let A1 : Matrix (Fin n) (Fin n) Ev := 1 + ∑ k : Fin m, ι (wK (Sum.inl k)) • (e k).map inc
      let A2 : Matrix (Fin n) (Fin n) Ev := 1 + ∑ k : Fin m, ι (wK (Sum.inr k)) • (e k).map inc
      A1 * A2 = 1 ∧ A2 * A1 = 1 ∧
        ∀ q ∈ S, eval₂ (Int.castRingHom Ev) (ICCDL.cdMat A1 A2) q = 0 := by
  intro u M hM hu wK A1 A2
  let φB : Bool × Fin n × Fin n → MvPolynomial (Fin m ⊕ Fin m) B := fun z =>
    if z.1 then C ((1 : Matrix (Fin n) (Fin n) B) z.2.1 z.2.2) +
        ∑ k : Fin m, C (e k z.2.1 z.2.2) * X (Sum.inl k)
    else C ((1 : Matrix (Fin n) (Fin n) B) z.2.1 z.2.2) +
        ∑ k : Fin m, C (e k z.2.1 z.2.2) * X (Sum.inr k)
  have hkill_Q := hkill_Q_all u M hM hu
  have hφ_ev : ∀ q : MvPolynomial (Bool × Fin n × Fin n) B,
      eval₂ inc (ι ∘ wK) (eval₂Hom C φB q) = eval₂ inc (ICCDL.cdMat A1 A2) q := fun q => by
    change eval₂ inc (ι ∘ wK) (eval₂ (C.comp (RingHom.id B)) φB q) = _
    rw [eval₂_eval₂']
    have hφ : (fun z : Bool × Fin n × Fin n => eval₂ inc (ι ∘ wK) (φB z)) = ICCDL.cdMat A1 A2 :=
      funext fun ⟨bl, i, j⟩ => by
        cases bl
        · simp only [φB, A1, A2, ICCDL.cdMat, Bool.false_eq_true, ite_false,
            eval₂_add, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X,
            Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Function.comp_apply]
          congr 1
          · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
          · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        · simp only [φB, A1, A2, ICCDL.cdMat, ite_true,
            eval₂_add, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X,
            Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Function.comp_apply]
          congr 1
          · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
          · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [show inc.comp (RingHom.id B) = inc from rfl, hφ]
  have h12 : A1 * A2 = 1 := by
    ext i j; have h0 := hkill_Q _ (hmat_in _ ⟨i, j, Or.inl rfl⟩)
    rw [hφ_ev] at h0; by_cases hij : i = j <;>
      simpa [Matrix.mul_apply, Matrix.one_apply, ICCDL.cdMat, hij, sub_eq_zero] using h0
  have h21 : A2 * A1 = 1 := by
    ext i j; have h0 := hkill_Q _ (hmat_in _ ⟨i, j, Or.inr rfl⟩)
    rw [hφ_ev] at h0; by_cases hij : i = j <;>
      simpa [Matrix.mul_apply, Matrix.one_apply, ICCDL.cdMat, hij, sub_eq_zero] using h0
  refine ⟨h12, h21, fun q hq => ?_⟩
  have h0 := hkill_Q _ (hS_in q hq)
  rw [hφ_ev, eval₂_map] at h0
  have hEq : inc.comp (Int.castRingHom B) = Int.castRingHom Ev := RingHom.ext_int _ _
  rwa [hEq] at h0

private lemma step7_van_x {p n m s r' : ℕ} [Fact p.Prime] {F B K Ev : Type}
    [Field F] [Field B] [IsAlgClosed B] [CharP B p] [Algebra F B] [Field K] [Field Ev]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ)
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S, eval₂ (Int.castRingHom B) (ICCDL.cdMat g.val g.inv) q = 0)
    (inc : B →+* Ev) (ι : K →+* Ev) (eF : F →+* K)
    (hι_eF : ∀ a, ι (eF a) = inc (algebraMap F B a))
    (e : Fin m → Matrix (Fin n) (Fin n) B)
    (J0 : Ideal (MvPolynomial (Bool × Fin n × Fin n) (ZMod p)))
    (Q_F : Ideal (MvPolynomial (Fin m ⊕ Fin m) F))
    (f : Fin s → MvPolynomial (Fin m ⊕ Fin m) F)
    (ΨB : Fin m ⊕ Fin m → MvPolynomial (Bool × Fin n × Fin n) B)
    (eqv : (Fin r' ⊕ Fin s) ≃ (Fin m ⊕ Fin m))
    (hJ0_eq_vn : ∀ q : MvPolynomial (Bool × Fin n × Fin n) B,
      q ∈ J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) B)) ↔
      ∀ g ∈ G, eval (ICCDL.cdMat g.val g.inv) q = 0)
    (hQ_to_J0 : ∀ h ∈ Q_F.map (MvPolynomial.map (algebraMap F B)),
      eval₂ C ΨB h ∈ J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) B)))
    (hΦΨ : ∀ z : Fin m ⊕ Fin m,
      eval₂Hom C (fun w : Bool × Fin n × Fin n =>
        if w.1 then C ((1 : Matrix (Fin n) (Fin n) B) w.2.1 w.2.2) +
            ∑ k : Fin m, C (e k w.2.1 w.2.2) * X (Sum.inl k)
        else C ((1 : Matrix (Fin n) (Fin n) B) w.2.1 w.2.2) +
            ∑ k : Fin m, C (e k w.2.1 w.2.2) * X (Sum.inr k)) (ΨB z) = X z)
    (hf_mem : ∀ b, f b ∈ Q_F)
    (Hv : Subgroup (Matrix (Fin n) (Fin n) Ev)ˣ)
    (hHvS : ∀ x : ↥Hv, ∀ q ∈ S, eval₂ (Int.castRingHom Ev) (ICCDL.cdMat x.val.val x.val.inv) q = 0)
    (d1Of d2Of : ↥Hv → Fin m → K)
    (hd1_eq : ∀ x : ↥Hv, x.val.val - 1 = ∑ k, ι (d1Of x k) • (e k).map inc)
    (hd2_eq : ∀ x : ↥Hv, x.val.inv - 1 = ∑ k, ι (d2Of x k) • (e k).map inc) :
    ∀ x : ↥Hv, ∀ b : Fin s,
      eval (Sum.elim (fun i => Sum.elim (d1Of x) (d2Of x) (eqv (Sum.inl i)))
        (fun a => Sum.elim (d1Of x) (d2Of x) (eqv (Sum.inr a))))
        (rename eqv.symm (MvPolynomial.map eF (f b))) = 0 := by
  intro x b
  let wOf := Sum.elim (d1Of x) (d2Of x)
  let φB : Bool × Fin n × Fin n → MvPolynomial (Fin m ⊕ Fin m) B := fun w =>
    if w.1 then C ((1 : Matrix (Fin n) (Fin n) B) w.2.1 w.2.2) +
        ∑ k : Fin m, C (e k w.2.1 w.2.2) * X (Sum.inl k)
    else C ((1 : Matrix (Fin n) (Fin n) B) w.2.1 w.2.2) +
        ∑ k : Fin m, C (e k w.2.1 w.2.2) * X (Sum.inr k)
  have hQ_van : ∀ h ∈ Q_F.map (MvPolynomial.map (algebraMap F B)), eval₂ inc (ι ∘ wOf) h = 0 := fun h hh => by
    let q : MvPolynomial (Bool × Fin n × Fin n) B := eval₂ C ΨB h
    have hq_van : ∀ y ∈ G, eval (ICCDL.cdMat y.val y.inv) q = 0 := (hJ0_eq_vn q).mp (hQ_to_J0 h hh)
    have h0 := V4LRU.LocalLie.eval_eq_zero_of_van_G S G hS inc q hq_van x.val (hHvS x)
    have heq : eval₂ inc (ICCDL.cdMat x.val.val x.val.inv) q = eval₂ inc (ι ∘ wOf) h := by
      change eval₂ inc (ICCDL.cdMat x.val.val x.val.inv) (eval₂ (C.comp (RingHom.id B)) ΨB h) = _
      rw [eval₂_eval₂']
      have hψ : (fun z : Fin m ⊕ Fin m => eval₂ inc (ICCDL.cdMat x.val.val x.val.inv) (ΨB z)) = ι ∘ wOf :=
        funext fun z => by
          have h1 := congrArg (eval₂ inc (ι ∘ wOf)) (hΦΨ z)
          simp only [eval₂_X] at h1
          have h2 : eval₂ inc (ι ∘ wOf) (eval₂Hom C φB (ΨB z)) = eval₂ inc (ICCDL.cdMat x.val.val x.val.inv) (ΨB z) := by
            change eval₂ inc (ι ∘ wOf) (eval₂ (C.comp (RingHom.id B)) φB (ΨB z)) = _
            rw [eval₂_eval₂']
            have hφ : (fun w : Bool × Fin n × Fin n => eval₂ inc (ι ∘ wOf) (φB w)) = ICCDL.cdMat x.val.val x.val.inv :=
              funext fun ⟨bl, i, j⟩ => by
                cases bl
                · have := congrFun (congrFun (hd2_eq x) i) j
                  have hx2 : x.val.inv i j = (1 : Matrix (Fin n) (Fin n) Ev) i j + ∑ k, ι (d2Of x k) * inc (e k i j) := by
                    have h1 : x.val.inv i j = (∑ c, ι (d2Of x c) * inc (e c i j)) + (1 : Matrix (Fin n) (Fin n) Ev) i j := by
                      simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] using eq_add_of_sub_eq this
                    rw [h1, add_comm]
                  simp only [φB, wOf, ICCDL.cdMat, Bool.false_eq_true, ite_false,
                    eval₂_add, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, Function.comp_apply, hx2]
                  congr 1
                  · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
                  · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
                · have := congrFun (congrFun (hd1_eq x) i) j
                  have hx1 : x.val.val i j = (1 : Matrix (Fin n) (Fin n) Ev) i j + ∑ k, ι (d1Of x k) * inc (e k i j) := by
                    have h1 : x.val.val i j = (∑ c, ι (d1Of x c) * inc (e c i j)) + (1 : Matrix (Fin n) (Fin n) Ev) i j := by
                      simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] using eq_add_of_sub_eq this
                    rw [h1, add_comm]
                  simp only [φB, wOf, ICCDL.cdMat, ite_true,
                    eval₂_add, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, Function.comp_apply, hx1]
                  congr 1
                  · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
                  · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
            rw [show inc.comp (RingHom.id B) = inc from rfl, hφ]
          rw [← h2, h1]
      rw [show inc.comp (RingHom.id B) = inc from rfl, hψ]
    rwa [heq] at h0
  refine ι.injective ?_
  rw [map_zero, eval_rename, eval_map]
  have h0 := hQ_van _ (Ideal.mem_map_of_mem _ (hf_mem b))
  rw [eval₂_map] at h0
  have hc : inc.comp (algebraMap F B) = ι.comp eF := RingHom.ext fun t => (hι_eF t).symm
  rw [hc] at h0
  rw [← h0, hom_eval₂]; congr 1; funext z
  exact Sum.casesOn (motive := fun t => ι (Sum.elim (fun i => wOf (eqv (Sum.inl i))) (fun a => wOf (eqv (Sum.inr a))) t) = ι (wOf (eqv t)))
    (eqv.symm z) (fun _ => by simp) (fun _ => by simp) |> fun h => by simpa [wOf] using h

private lemma add_span_lc {n m dFull : ℕ} {F B K Ev : Type}
    [Field F] [Field B] [Algebra F B] [Field K] [Field Ev]
    (inc : B →+* Ev) (ι : K →+* Ev) (eF : F →+* K)
    (hι_eF : ∀ a, ι (eF a) = inc (algebraMap F B a))
    (e : Fin m → Matrix (Fin n) (Fin n) B)
    (eFull : Fin dFull → Matrix (Fin n) (Fin n) B)
    (A_mat : Matrix (Fin m) (Fin dFull) F)
    (he_to_full : ∀ k, e k = ∑ l, algebraMap F B (A_mat k l) • eFull l)
    (lc : Set (Matrix (Fin n) (Fin n) Ev))
    (hlc_iff : ∀ M : Matrix (Fin n) (Fin n) Ev,
      M ∈ lc ↔ ∃ c : Fin dFull → K, M = ∑ l, ι (c l) • (eFull l).map inc)
    (h1_lc : (1 : Matrix (Fin n) (Fin n) Ev) ∈ lc)
    (d : Fin m → K) :
    (1 + ∑ k : Fin m, ι (d k) • (e k).map inc) ∈ lc := by
  obtain ⟨c1, hc1⟩ := (hlc_iff 1).mp h1_lc
  refine (hlc_iff _).mpr ⟨fun l => c1 l + ∑ k, d k * eF (A_mat k l), ?_⟩
  ext i j
  simp only [hc1, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    map_add, map_sum, map_mul, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  trans ∑ k, ∑ l, ι (d k) * (ι (eF (A_mat k l)) * inc (eFull l i j))
  · refine Finset.sum_congr rfl fun k _ => ?_
    have h := congrArg inc (congrFun (congrFun (he_to_full k) i) j)
    rw [Matrix.sum_apply, map_sum] at h
    rw [h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by
      change ι (d k) * inc (algebraMap F B (A_mat k l) * eFull l i j) = _
      rw [map_mul, hι_eF]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma cont_coords {n m dFull r' s : ℕ} {F K Ev : Type}
    [Field F] [Field K] [Field Ev]
    [TopologicalSpace K] [IsTopologicalRing K] [TopologicalSpace Ev] [IsTopologicalRing Ev]
    (ι : K →+* Ev) (hind_ι : Topology.IsInducing ι) (eF : F →+* K)
    (P_mat : Matrix (Fin m) (Fin dFull) F)
    (coeffEv : Fin dFull → Matrix (Fin n) (Fin n) Ev)
    (eqv : (Fin r' ⊕ Fin s) ≃ (Fin m ⊕ Fin m))
    (Hv : Subgroup (Matrix (Fin n) (Fin n) Ev)ˣ)
    (c1Of c2Of : ↥Hv → Fin dFull → K)
    (hc1_def : ∀ x l, ι (c1Of x l) = ∑ i, ∑ j, coeffEv l i j * (x.val.val - 1) i j)
    (hc2_def : ∀ x l, ι (c2Of x l) = ∑ i, ∑ j, coeffEv l i j * (x.val.inv - 1) i j) :
    let d1Of : ↥Hv → Fin m → K := fun x k => ∑ l, eF (P_mat k l) * c1Of x l
    let d2Of : ↥Hv → Fin m → K := fun x k => ∑ l, eF (P_mat k l) * c2Of x l
    (∀ z, Continuous (fun x : ↥Hv => Sum.elim (d1Of x) (d2Of x) z)) ∧
    (∀ i, Continuous (fun x : ↥Hv => Sum.elim (d1Of x) (d2Of x) (eqv (Sum.inl i)))) := by
  intro d1Of d2Of
  have hcont_sum : ∀ {ιT α : Type} [TopologicalSpace α] [AddCommMonoid α] [ContinuousAdd α]
      (s : Finset ιT) (f : ιT → ↥Hv → α), (∀ i ∈ s, Continuous (f i)) → Continuous (fun x => ∑ i ∈ s, f i x) := by
    intro ιT α _ _ _ s f hf
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hcont_m1 : ∀ i j, Continuous (fun x : ↥Hv => (x.val.val - 1) i j) := fun i j =>
    ((continuous_apply j).comp ((continuous_apply i).comp
      ((Units.continuous_val (M := Matrix (Fin n) (Fin n) Ev)).comp continuous_subtype_val))).sub continuous_const
  have hcont_m2 : ∀ i j, Continuous (fun x : ↥Hv => (x.val.inv - 1) i j) := fun i j =>
    ((continuous_apply j).comp ((continuous_apply i).comp
      ((Units.continuous_val (M := Matrix (Fin n) (Fin n) Ev)).comp (continuous_inv.comp continuous_subtype_val)))).sub
      continuous_const
  have hcont_c1 : ∀ l, Continuous (fun x : ↥Hv => c1Of x l) := fun l => by
    rw [hind_ι.continuous_iff]
    have hfn : (fun x : ↥Hv => ι (c1Of x l)) = fun x => ∑ i, ∑ j, coeffEv l i j * (x.val.val - 1) i j :=
      funext fun x => hc1_def x l
    change Continuous (fun x : ↥Hv => ι (c1Of x l))
    rw [hfn]
    exact hcont_sum (α := Ev) _ _ fun i _ => hcont_sum (α := Ev) _ _ fun j _ =>
      continuous_const.mul (hcont_m1 i j)
  have hcont_c2 : ∀ l, Continuous (fun x : ↥Hv => c2Of x l) := fun l => by
    rw [hind_ι.continuous_iff]
    have hfn : (fun x : ↥Hv => ι (c2Of x l)) = fun x => ∑ i, ∑ j, coeffEv l i j * (x.val.inv - 1) i j :=
      funext fun x => hc2_def x l
    change Continuous (fun x : ↥Hv => ι (c2Of x l))
    rw [hfn]
    exact hcont_sum (α := Ev) _ _ fun i _ => hcont_sum (α := Ev) _ _ fun j _ =>
      continuous_const.mul (hcont_m2 i j)
  have hcont_w : ∀ z, Continuous (fun x : ↥Hv => Sum.elim (d1Of x) (d2Of x) z) := fun z => by
    cases z with
    | inl k => exact hcont_sum (α := K) _ _ fun l _ => continuous_const.mul (hcont_c1 l)
    | inr k => exact hcont_sum (α := K) _ _ fun l _ => continuous_const.mul (hcont_c2 l)
  exact ⟨hcont_w, fun i => hcont_w (eqv (Sum.inl i))⟩

private lemma local_commensurable_step67 {p n r m s r' dFull : ℕ} [Fact p.Prime]
    {F K Ev V0G : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [CharP F p] [CharP (AlgebraicClosure F) p]
    [Field K] [Valued K (WithZero (Multiplicative ℤ))] [CompleteSpace K]
    [Field Ev] [CharP Ev p]
    [LinearOrderedCommGroupWithZero V0G] [Valued Ev V0G]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (w : Fin n → Fin r → ℤ) (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S, eval₂ (Int.castRingHom (AlgebraicClosure F)) (ICCDL.cdMat g.val g.inv) q = 0)
    (hmd : V4LRU.RootData.Model (AlgebraicClosure F) G w D)
    (b : Fin m → Matrix (Fin n) (Fin n) (ZMod p))
    (hb_span_all : ∀ (E : Type) [Field E] [CharP E p] (g : (Matrix (Fin n) (Fin n) E)ˣ),
      (∀ q ∈ S, eval₂ (Int.castRingHom E) (ICCDL.cdMat g.val g.inv) q = 0) →
      g.val ∈ Submodule.span E (Set.range fun k => (b k).map (ZMod.castHom (dvd_refl p) E)) ∧
      g.inv ∈ Submodule.span E (Set.range fun k => (b k).map (ZMod.castHom (dvd_refl p) E)))
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (e : Fin m → Matrix (Fin n) (Fin n) (AlgebraicClosure F))
    (he_L : ∀ k i j, e k i j ∈ L)
    (he_li_L : LinearIndependent L (fun k i j => (⟨e k i j, he_L k i j⟩ : L)))
    (he_fix : ∀ k (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F), (Matrix.of fun i j => g (e k (σ g⁻¹ i) (σ g⁻¹ j))) = e k)
    (Cmat : (Matrix (Fin m) (Fin m) L)ˣ)
    (he_eq : ∀ k, e k = ∑ l : Fin m, (Cmat.val k l).val • (b l).map (ZMod.castHom (dvd_refl p) (AlgebraicClosure F)))
    (eFull : Fin dFull → Matrix (Fin n) (Fin n) (AlgebraicClosure F))
    (heFull_L : ∀ k i j, eFull k i j ∈ L)
    (heFull_fix : ∀ k (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F), (Matrix.of fun i j => g (eFull k (σ g⁻¹ i) (σ g⁻¹ j))) = eFull k)
    (A_mat : Matrix (Fin m) (Fin dFull) F) (P_mat : Matrix (Fin m) (Fin dFull) F)
    (he_to_full : ∀ k, e k = ∑ l, algebraMap F (AlgebraicClosure F) (A_mat k l) • eFull l)
    (hPA : ∀ k j, ∑ l, P_mat k l * A_mat j l = if k = j then 1 else 0)
    (inc : AlgebraicClosure F →+* Ev) (ι : K →+* Ev) (eF : F →+* K)
    (hι_eF : ∀ a, ι (eF a) = inc (algebraMap F (AlgebraicClosure F) a))
    (γ : V0G) (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1)
    (hι_bd : ∀ x k, Valued.v x ≤ WithZero.exp k → Valued.v (ι x) ≤ γ ^ (-k))
    (hval_iff : ∀ x k, Valued.v (ι x) ≤ γ ^ (-k) ↔ Valued.v x ≤ WithZero.exp k)
    (harch : ∀ x : Ev, x ≠ 0 → ∃ k : ℕ, γ ^ k < Valued.v x ∧ Valued.v x < γ ^ (-(k : ℤ)))
    (π : Kˣ) (hπ_v : Valued.v π.val = WithZero.exp (-1 : ℤ)) (hπ_ι : Valued.v (ι π.val) = γ)
    (hfin_res : Finite (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring))
    (coeffEv : Fin dFull → Matrix (Fin n) (Fin n) Ev)
    (hdual_Ev : ∀ k l, ∑ i, ∑ j, coeffEv k i j * (eFull l).map inc i j = if l = k then 1 else 0)
    (hcoord_sum_Ev : ∀ (c : Fin dFull → K) l,
      ∑ i, ∑ j, coeffEv l i j * (∑ k, ι (c k) • (eFull k).map inc) i j = ι (c l))
    (lc : Set (Matrix (Fin n) (Fin n) Ev))
    (hlc_eq : lc = closure {a | ∃ y : Matrix (Fin n) (Fin n) (AlgebraicClosure F),
      ((∀ i j, IsSeparable F (y i j)) ∧
        ∀ g0 : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ i j,
          y (σ g0 i) (σ g0 j) = g0 (y i j)) ∧
      ∀ i j, a i j = inc (y i j)})
    (hlc_iff : ∀ M, M ∈ lc ↔ ∃ c : Fin dFull → K, M = ∑ l, ι (c l) • (eFull l).map inc)
    (h1_lc : (1 : Matrix (Fin n) (Fin n) Ev) ∈ lc)
    (hproj_e_Ev : ∀ (c : Fin dFull → K) (M : Matrix (Fin n) (Fin n) Ev),
      (∃ d : Fin m → Ev, M = ∑ k, d k • (e k).map inc) →
      M = ∑ l, ι (c l) • (eFull l).map inc →
      ∃ d : Fin m → K, M = ∑ k, ι (d k) • (e k).map inc ∧
        ∀ k, d k = ∑ l, eF (P_mat k l) * c l)
    (J0 : Ideal (MvPolynomial (Bool × Fin n × Fin n) (ZMod p)))
    (Q_F : Ideal (MvPolynomial (Fin m ⊕ Fin m) F))
    (f : Fin s → MvPolynomial (Fin m ⊕ Fin m) F)
    (Ggen : Finset (MvPolynomial (Fin m ⊕ Fin m) F))
    (ΨB : Fin m ⊕ Fin m → MvPolynomial (Bool × Fin n × Fin n) (AlgebraicClosure F))
    (eqv : (Fin r' ⊕ Fin s) ≃ (Fin m ⊕ Fin m))
    (J0F : Matrix (Fin s) (Fin s) F)
    (hJ0F_def : ∀ b a, J0F b a = eval 0 (pderiv (eqv (Sum.inr a)) (f b)))
    (hJ0F_det : IsUnit J0F.det)
    (hJ0_eq_vn : ∀ q : MvPolynomial (Bool × Fin n × Fin n) (AlgebraicClosure F),
      q ∈ J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) (AlgebraicClosure F))) ↔
      ∀ g ∈ G, eval (ICCDL.cdMat g.val g.inv) q = 0)
    (hmat_in : ∀ q ∈ ICCDL.matrixUnitEqs (AlgebraicClosure F) n,
      eval₂Hom C (fun z : Bool × Fin n × Fin n =>
        if z.1 then C ((1 : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) z.2.1 z.2.2) +
            ∑ k : Fin m, C (e k z.2.1 z.2.2) * X (Sum.inl k)
        else C ((1 : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) z.2.1 z.2.2) +
            ∑ k : Fin m, C (e k z.2.1 z.2.2) * X (Sum.inr k)) q ∈
        Q_F.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
    (hQF_ev0 : ∀ h ∈ Q_F, eval 0 h = 0)
    (hf_mem : ∀ b, f b ∈ Q_F)
    (hGgen : Q_F = Ideal.span (Ggen : Set (MvPolynomial (Fin m ⊕ Fin m) F)))
    (hGgen_clear : ∀ h ∈ Ggen,
      ∃ δ : MvPolynomial (Fin m ⊕ Fin m) (AlgebraicClosure F),
        eval 0 δ ≠ 0 ∧
        δ * MvPolynomial.map (algebraMap F (AlgebraicClosure F)) h ∈
          Ideal.span (Set.range fun k => MvPolynomial.map (algebraMap F (AlgebraicClosure F)) (f k)))
    (hΦΨ : ∀ z : Fin m ⊕ Fin m,
      eval₂Hom C (fun w : Bool × Fin n × Fin n =>
        if w.1 then C ((1 : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) w.2.1 w.2.2) +
            ∑ k : Fin m, C (e k w.2.1 w.2.2) * X (Sum.inl k)
        else C ((1 : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) w.2.1 w.2.2) +
            ∑ k : Fin m, C (e k w.2.1 w.2.2) * X (Sum.inr k)) (ΨB z) = X z)
    (hQ_to_J0 : ∀ h ∈ Q_F.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))),
      eval₂ C ΨB h ∈ J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) (AlgebraicClosure F))))
    (hΨ_ev1 : ∀ z, eval (ICCDL.cdMat (1 : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) 1) (ΨB z) = 0)
    (Hv : Subgroup (Matrix (Fin n) (Fin n) Ev)ˣ)
    (Kv : Subgroup ↥Hv)
    (hHv : ∀ g, g ∈ Hv ↔ (∀ q ∈ S, eval₂ (Int.castRingHom Ev) (ICCDL.cdMat g.val g.inv) q = 0) ∧ g.val ∈ lc)
    (hKv : ∀ g : Hv, g ∈ Kv ↔ ∀ i j,
      g.val.val i j ∈ (Valued.v (R := Ev)).valuationSubring ∧
      g.val.inv i j ∈ (Valued.v (R := Ev)).valuationSubring)
    (hKv_cpt : IsCompact (Kv : Set Hv))
    (g : ↥Hv)
    (c1Of c2Of : ↥Hv → Fin dFull → K)
    (hc1_def : ∀ x l, ι (c1Of x l) = ∑ i, ∑ j, coeffEv l i j * (x.val.val - 1) i j)
    (hc2_def : ∀ x l, ι (c2Of x l) = ∑ i, ∑ j, coeffEv l i j * (x.val.inv - 1) i j)
    (d1Of d2Of : ↥Hv → Fin m → K)
    (hd1_def : ∀ x k, d1Of x k = ∑ l, eF (P_mat k l) * c1Of x l)
    (hd2_def : ∀ x k, d2Of x k = ∑ l, eF (P_mat k l) * c2Of x l)
    (hd1_eq : ∀ x : ↥Hv, x.val.val - 1 = ∑ k, ι (d1Of x k) • (e k).map inc)
    (hd2_eq : ∀ x : ↥Hv, x.val.inv - 1 = ∑ k, ι (d2Of x k) • (e k).map inc)
    (hcont_u : ∀ i, Continuous (fun x : ↥Hv => Sum.elim (d1Of x) (d2Of x) (eqv (Sum.inl i))))
    (hcont_w : ∀ z, Continuous (fun x : ↥Hv => Sum.elim (d1Of x) (d2Of x) z))
    (C_Q : ℕ)
    (hw_mul : ∀ x y : ↥Hv, ∀ M : ℕ,
      (∀ z, Valued.v (Sum.elim (d1Of x) (d2Of x) z) ≤ WithZero.exp (-(M : ℤ))) →
      (∀ z, Valued.v (Sum.elim (d1Of y) (d2Of y) z) ≤ WithZero.exp (-(M : ℤ))) →
      ∀ z, Valued.v (Sum.elim (d1Of (x * y)) (d2Of (x * y)) z -
        Sum.elim (d1Of x) (d2Of x) z - Sum.elim (d1Of y) (d2Of y) z) ≤
        WithZero.exp (-((M : ℤ) * 2 - C_Q)))
    (hw_inv : ∀ (x : ↥Hv) (D : ℤ),
      (∀ z, Valued.v (Sum.elim (d1Of x) (d2Of x) z) ≤ WithZero.exp D) →
      ∀ z, Valued.v (Sum.elim (d1Of x⁻¹) (d2Of x⁻¹) z + Sum.elim (d1Of x) (d2Of x) z) ≤
        WithZero.exp (2 * D + C_Q))
    (hdiff_w : ∀ (x y : ↥Hv) (M : ℕ),
      (∀ z, Valued.v (Sum.elim (d1Of x) (d2Of x) z) ≤ WithZero.exp (-(M : ℤ))) →
      (∀ z, Valued.v (Sum.elim (d1Of y) (d2Of y) z) ≤ WithZero.exp (-(M : ℤ))) →
      ∀ Δw : WithZero (Multiplicative ℤ),
      (∀ z, Valued.v (Sum.elim (d1Of y) (d2Of y) z - Sum.elim (d1Of x) (d2Of x) z) ≤ Δw) →
      ∀ z, Valued.v (Sum.elim (d1Of (x⁻¹ * y)) (d2Of (x⁻¹ * y)) z -
        (Sum.elim (d1Of y) (d2Of y) z - Sum.elim (d1Of x) (d2Of x) z)) ≤
        WithZero.exp (-((M : ℤ) - C_Q)) * Δw)
    (vStar : (Fin r' → K) → Fin s → K)
    (M0 C_vstar C_lin M_uniq M_lip C_lip : ℕ)
    (hM_uniq_le : M_uniq ≤ M0) (hM_lip_le : M_lip ≤ M0)
    (hC_uniq_le : C_vstar + M_uniq ≤ M0) (hC_lip_le : C_vstar + M_lip ≤ M0)
    (hfK0 : ∀ k, eval 0 (rename eqv.symm (MvPolynomial.map eF (f k))) = 0)
    (hv_van : ∀ u : Fin r' → K, (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M0 : ℤ))) →
      ∀ b, eval (Sum.elim u (vStar u)) (rename eqv.symm (MvPolynomial.map eF (f b))) = 0)
    (hvStar_raw : ∀ u : Fin r' → K, ∀ M : ℕ, C_vstar ≤ M →
      (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M : ℤ))) →
      ∀ a, Valued.v (vStar u a) ≤ WithZero.exp (-((M : ℤ) - C_vstar)))
    (hvStar_bd : ∀ u : Fin r' → K, ∀ M : ℕ, M0 ≤ M →
      (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M : ℤ))) →
      ∀ a, Valued.v (vStar u a) ≤ WithZero.exp (-((M : ℤ) - C_lip)))
    (hlin_approx : ∀ u : Fin r' → K, ∀ M : ℕ, M0 ≤ M →
      (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M : ℤ))) →
      let fK := fun k => rename eqv.symm (MvPolynomial.map eF (f k))
      let J0K := Matrix.of fun b a => eval 0 (pderiv (Sum.inr a) (fK b))
      let v1 := fun a => eval u (-∑ b, C (J0K⁻¹ a b) * bind₁ (Sum.elim X 0) (fK b))
      ∀ a, Valued.v (vStar u a - v1 a) ≤ WithZero.exp (-((M : ℤ) * 2 - C_lin)))
    (huniq : ∀ u v₁ v₂,
      (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M_uniq : ℤ))) →
      (∀ a, Valued.v (v₁ a) ≤ WithZero.exp (-(M_uniq : ℤ))) →
      (∀ a, Valued.v (v₂ a) ≤ WithZero.exp (-(M_uniq : ℤ))) →
      (∀ b, eval (Sum.elim u v₁) (rename eqv.symm (MvPolynomial.map eF (f b))) = 0) →
      (∀ b, eval (Sum.elim u v₂) (rename eqv.symm (MvPolynomial.map eF (f b))) = 0) →
      v₁ = v₂)
    (hlip : ∀ u₁ u₂ v₁ v₂ Δ,
      (∀ i, Valued.v (u₁ i) ≤ WithZero.exp (-(M_lip : ℤ))) →
      (∀ i, Valued.v (u₂ i) ≤ WithZero.exp (-(M_lip : ℤ))) →
      (∀ a, Valued.v (v₁ a) ≤ WithZero.exp (-(M_lip : ℤ))) →
      (∀ a, Valued.v (v₂ a) ≤ WithZero.exp (-(M_lip : ℤ))) →
      (∀ i, Valued.v (u₁ i - u₂ i) ≤ Δ) →
      (∀ b, eval (Sum.elim u₁ v₁) (rename eqv.symm (MvPolynomial.map eF (f b))) = 0) →
      (∀ b, eval (Sum.elim u₂ v₂) (rename eqv.symm (MvPolynomial.map eF (f b))) = 0) →
      ∀ a, Valued.v (v₁ a - v₂ a) ≤ WithZero.exp (C_lip : ℤ) * Δ)
    (hxOf_S : ∀ u : Fin r' → K, ∀ M : ℕ, M0 ≤ M →
      (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M : ℤ))) →
      let wK := fun z : Fin m ⊕ Fin m => Sum.elim u (vStar u) (eqv.symm z)
      let A1 : Matrix (Fin n) (Fin n) Ev := 1 + ∑ k : Fin m, ι (wK (Sum.inl k)) • (e k).map inc
      let A2 : Matrix (Fin n) (Fin n) Ev := 1 + ∑ k : Fin m, ι (wK (Sum.inr k)) • (e k).map inc
      A1 * A2 = 1 ∧ A2 * A1 = 1 ∧
        ∀ q ∈ S, eval₂ (Int.castRingHom Ev) (ICCDL.cdMat A1 A2) q = 0) :
    let Kg : Subgroup ↥Hv := Kv.map (MulAut.conj g).toMonoidHom
    Nat.card (↥Kv ⧸ (Kv ⊓ Kg).subgroupOf Kv) =
    Nat.card (↥Kg ⧸ (Kv ⊓ Kg).subgroupOf Kg) := by
  classical
  have hs_eq : s = m + m - r' := by
    have h := Fintype.card_congr eqv; simp at h; omega
  subst hs_eq
  let B := AlgebraicClosure F
  obtain ⟨cCol, hcCol_inl, hcCol_inr, hcCol_neg', MgK, hdet, hMgK_eq, hMgKinv_eq⟩ :=
    V4LRU.LocalHaarStep6.desc_ad_step6 S w D G σ hS hmd b hb_span_all L e he_L he_li_L he_fix Cmat he_eq
      eFull A_mat P_mat he_to_full inc ι eF hι_eF γ hγ_pos hγ_lt1 hι_bd harch π hπ_v hπ_ι
      lc hlc_eq hlc_iff hproj_e_Ev J0 Q_F f Ggen ΨB eqv J0F hJ0F_def hJ0F_det hJ0_eq_vn hmat_in hQF_ev0 hf_mem
      hGgen hGgen_clear hΦΨ hQ_to_J0 hΨ_ev1 vStar M0 C_lin hlin_approx hxOf_S
      g.val ((hHv g.val).mp g.property).1 ((hHv g.val⁻¹).mp (Hv.inv_mem g.property)).1
      ((hHv g.val).mp g.property).2 ((hHv g.val⁻¹).mp (Hv.inv_mem g.property)).2
  have hfK_van_x := step7_van_x S G hS inc ι eF hι_eF e J0 Q_F f ΨB eqv
    hJ0_eq_vn hQ_to_J0 hΦΨ hf_mem Hv (fun x => ((hHv x.val).mp x.property).1) d1Of d2Of hd1_eq hd2_eq
  exact step7_commensurable_finish inc ι eF hι_eF hγ_pos hγ_lt1 hval_iff harch π hπ_v hfin_res
    e eFull A_mat P_mat coeffEv he_to_full hPA (fun k l => by rw [hdual_Ev k l]; by_cases h : k = l <;> simp [h, eq_comm]) hcoord_sum_Ev
    f (fun b => hQF_ev0 (f b) (hf_mem b)) eqv J0F hJ0F_def
    cCol hcCol_inl hcCol_inr hcCol_neg'
    Hv Kv hKv_cpt hKv g c1Of c2Of hc1_def hc2_def d1Of d2Of hd1_def hd2_def
    hd1_eq hd2_eq hcont_u hcont_w C_Q hw_mul hw_inv hdiff_w
    vStar M0 C_vstar C_lin M_uniq M_lip C_lip hM_uniq_le hM_lip_le hC_uniq_le hC_lip_le
    hfK0 hv_van hvStar_raw hvStar_bd hlin_approx huniq hlip hfK_van_x MgK hdet hMgK_eq hMgKinv_eq
    (fun u M hM hu => by
      let wK : Fin m ⊕ Fin m → K := fun z => Sum.elim u (vStar u) (eqv.symm z)
      obtain ⟨h12, h21, hS_u⟩ := hxOf_S u M hM hu
      have hA1_lc := add_span_lc inc ι eF hι_eF e eFull A_mat he_to_full lc hlc_iff h1_lc (fun k => wK (Sum.inl k))
      exact ⟨⟨⟨1 + ∑ k, ι (wK (Sum.inl k)) • (e k).map inc, 1 + ∑ k, ι (wK (Sum.inr k)) • (e k).map inc, h12, h21⟩,
        (hHv _).mpr ⟨hS_u, hA1_lc⟩⟩, rfl, rfl⟩)

/-- Local commensurability index equality `[K v : K v ∩ g K v g⁻¹] = [g K v g⁻¹ : K v ∩ g K v g⁻¹]`
at a single place `v`, via coordinate congruence subgroups `U_M`, `DvrIndex.dvr_lattice_index`,
and `LocalVanish.ad_det_eq_one_local`. -/
theorem local_commensurable_at_v (p n r : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [CharP F p] [CharP (AlgebraicClosure F) p]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (w : Fin n → Fin r → ℤ) (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S, eval₂ (Int.castRingHom (AlgebraicClosure F)) (ICCDL.cdMat g.val g.inv) q = 0)
    (hmd : V4LRU.RootData.Model (AlgebraicClosure F) G w D)
    (hσ_open : IsOpen (σ.ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)))
    (hσ_G : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ x ∈ G,
      ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (m : ℕ) (b : Fin m → Matrix (Fin n) (Fin n) (ZMod p))
    (hb_li : LinearIndependent (ZMod p) b)
    (hb_span_all : ∀ (E : Type) [Field E] [CharP E p] (g : (Matrix (Fin n) (Fin n) E)ˣ),
      (∀ q ∈ S, eval₂ (Int.castRingHom E) (ICCDL.cdMat g.val g.inv) q = 0) →
      g.val ∈ Submodule.span E (Set.range fun k => (b k).map (ZMod.castHom (dvd_refl p) E)) ∧
      g.inv ∈ Submodule.span E (Set.range fun k => (b k).map (ZMod.castHom (dvd_refl p) E)))
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (hσ_fix : ∀ g ∈ L.fixingSubgroup, σ g = 1)
    (e : Fin m → Matrix (Fin n) (Fin n) (AlgebraicClosure F))
    (he_L : ∀ k i j, e k i j ∈ L)
    (he_sep : ∀ k i j, IsSeparable F (e k i j))
    (he_fix : ∀ k (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F),
      (Matrix.of fun i j => g (e k (σ g⁻¹ i) (σ g⁻¹ j))) = e k)
    (Cmat : (Matrix (Fin m) (Fin m) L)ˣ)
    (he_eq : ∀ k, e k = ∑ l : Fin m, (Cmat.val k l).val • (b l).map (ZMod.castHom (dvd_refl p) (AlgebraicClosure F)))
    (dFull : ℕ) (eFull : Fin dFull → Matrix (Fin n) (Fin n) (AlgebraicClosure F))
    (heFull_L : ∀ k i j, eFull k i j ∈ L)
    (heFull_sep : ∀ k i j, IsSeparable F (eFull k i j))
    (heFull_fix : ∀ k (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F),
      (Matrix.of fun i j => g (eFull k (σ g⁻¹ i) (σ g⁻¹ j))) = eFull k)
    (heFull_li : LinearIndependent L (fun k i j => (⟨eFull k i j, heFull_L k i j⟩ : L)))
    (heFull_span : Submodule.span L (Set.range (fun k i j => (⟨eFull k i j, heFull_L k i j⟩ : L))) = ⊤)
    (v0 : {v : ValuationSubring F // IsDiscreteValuationRing v})
    (V : ValuationSubring (AlgebraicClosure F))
    (hcomap : V.comap (algebraMap F (AlgebraicClosure F)) = v0.val)
    (Hv : Subgroup (Matrix (Fin n) (Fin n) V.valuation.Completion)ˣ)
    (Kv : Subgroup ↥Hv)
    (hHv : let inc : AlgebraicClosure F →+* V.valuation.Completion :=
             UniformSpace.Completion.coeRingHom.comp (WithVal.equiv V.valuation).symm.toRingHom
           let lc : Set (Matrix (Fin n) (Fin n) V.valuation.Completion) :=
             closure {a | ∃ y : Matrix (Fin n) (Fin n) (AlgebraicClosure F),
               ((∀ i j, IsSeparable F (y i j)) ∧
                 ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ i j, y (σ g i) (σ g j) = g (y i j)) ∧
               ∀ i j, a i j = inc (y i j)}
           ∀ g, g ∈ Hv ↔ (∀ q ∈ S, eval₂ (Int.castRingHom V.valuation.Completion) (ICCDL.cdMat g.val g.inv) q = 0) ∧
             g.val ∈ lc)
    (hKv : ∀ g : Hv, g ∈ Kv ↔ ∀ i j,
      g.val.val i j ∈ (Valued.v (R := V.valuation.Completion)).valuationSubring ∧
      g.val.inv i j ∈ (Valued.v (R := V.valuation.Completion)).valuationSubring)
    (hKv_oc : IsOpen (Kv : Set Hv) ∧ IsCompact (Kv : Set Hv))
    (g : ↥Hv) :
    let Kg : Subgroup ↥Hv := Kv.map (MulAut.conj g).toMonoidHom
    Nat.card (↥Kv ⧸ (Kv ⊓ Kg).subgroupOf Kv) =
    Nat.card (↥Kg ⧸ (Kv ⊓ Kg).subgroupOf Kg) := by
  classical
  let B := AlgebraicClosure F
  let Γ := B ≃ₐ[F] B
  let Ev := V.valuation.Completion
  let Z := Bool × Fin n × Fin n
  let inc : B →+* Ev :=
    UniformSpace.Completion.coeRingHom.comp (WithVal.equiv V.valuation).symm.toRingHom
  let lc : Set (Matrix (Fin n) (Fin n) Ev) :=
    closure {a | ∃ y : Matrix (Fin n) (Fin n) B,
      ((∀ i j, IsSeparable F (y i j)) ∧ ∀ g0 : Γ, ∀ i j, y (σ g0 i) (σ g0 j) = g0 (y i j)) ∧
      ∀ i j, a i j = inc (y i j)}
  letI : Algebra (ZMod p) F :=
    ((algebraMap (RatFunc (ZMod p)) F).comp
      (algebraMap (ZMod p) (RatFunc (ZMod p)))).toAlgebra
  haveI : CharP Ev p := by
    letI : Algebra F Ev := (inc.comp (algebraMap F B)).toAlgebra
    exact charP_of_injective_algebraMap (algebraMap F Ev).injective p
  letI : Algebra (ZMod p) B := ZMod.algebra B p
  letI : Algebra (RatFunc (ICCDL.constSubfield p F)) F := (ICCDL.constRatFuncHom p F).toAlgebra
  have hkF := ICCDL.isGlobalFunctionField_constSubfield p F
  let vP : GlobalFunctionFieldPlace (ICCDL.constSubfield p F) F := ICCDL.placeEquiv hkF v0
  have hcomap_vP : V.comap (algebraMap F B) = vP.valSubring := by
    have heq : vP.valSubring = v0.val := by
      have := (ICCDL.placeEquiv hkF).symm_apply_apply v0
      exact congrArg Subtype.val this
    exact hcomap.trans heq.symm
  -- Step 1: Coordinate chart at 1 (with d = 1)
  let d1 : Γ → G := fun _ => 1
  obtain ⟨J0, aF, Q_F, s, f, Ggen, ΨB, hJ0_prime, hJ0_eq_vn, hJ0_van, h1_eqF, hS_in, hmat_in,
    hQF_ev0, hf_mem, hf_li, hGgen, hGgen_clear, hΦΨ, hQ_to_J0, hΨΦ_mem_J0, hΨΦ_van, hΨ_ev1⟩ :=
    ICCDL.coord_chart_at_one p n F S G d1 σ hS hmd.1 hmd.2.1 hσ_G m b hb_li hb_span_all
      L e he_L (fun k g0 => by simpa [d1] using he_fix k g0) Cmat he_eq
  let eEv : Fin m → Matrix (Fin n) (Fin n) Ev := fun k => (e k).map inc
  let φB : Z → MvPolynomial (Fin m ⊕ Fin m) B := fun z =>
    if z.1 then C ((1 : Matrix (Fin n) (Fin n) B) z.2.1 z.2.2) +
        ∑ k : Fin m, C (e k z.2.1 z.2.2) * X (Sum.inl k)
    else C ((1 : Matrix (Fin n) (Fin n) B) z.2.1 z.2.2) +
        ∑ k : Fin m, C (e k z.2.1 z.2.2) * X (Sum.inr k)
  let ΦB : MvPolynomial Z B →+* MvPolynomial (Fin m ⊕ Fin m) B := eval₂Hom C φB
  let φE : Z → MvPolynomial (Fin m ⊕ Fin m) Ev := fun z =>
    if z.1 then C ((1 : Matrix (Fin n) (Fin n) Ev) z.2.1 z.2.2) +
        ∑ k : Fin m, C (eEv k z.2.1 z.2.2) * X (Sum.inl k)
    else C ((1 : Matrix (Fin n) (Fin n) Ev) z.2.1 z.2.2) +
        ∑ k : Fin m, C (eEv k z.2.1 z.2.2) * X (Sum.inr k)
  let ΦE : MvPolynomial Z Ev →+* MvPolynomial (Fin m ⊕ Fin m) Ev := eval₂Hom C φE
  have hΦ_comm : (MvPolynomial.map inc).comp ΦB = ΦE.comp (MvPolynomial.map inc) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [ΦB, ΦE]
    · rintro ⟨bl, i, j⟩
      cases bl <;> by_cases hij : i = j <;>
        simp [ΦB, ΦE, φB, φE, eEv, Matrix.one_apply, hij, map_sum, map_mul, map_add]
  -- Pivot columns of JF
  let eFin : (Fin m ⊕ Fin m) ≃ Fin (m + m) := finSumFinEquiv
  let JF : Matrix (Fin s) (Fin (m + m)) F :=
    Matrix.of fun k j => eval 0 (pderiv (eFin.symm j) (f k))
  have hJF_li : LinearIndependent F (fun k : Fin s => fun j : Fin (m + m) => JF k j) := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    refine Fintype.linearIndependent_iff.mp hf_li c ?_ k
    funext j; have := congrFun hc (eFin j)
    simpa [JF, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  obtain ⟨r', eqv0, hJ0_det⟩ := ICCDL.exists_pivot_cols JF hJF_li
  let eqv : (Fin r' ⊕ Fin s) ≃ (Fin m ⊕ Fin m) := eqv0.trans eFin.symm
  let J0F : Matrix (Fin s) (Fin s) F := Matrix.of fun k j => eval 0 (pderiv (eqv (Sum.inr j)) (f k))
  have hJ0F_det : IsUnit J0F.det := hJ0_det
  -- Step 2: Complete field K, embedding ι : K →+* Ev, and loc v ≃ K^{dFull}
  obtain ⟨K, instFK, instVK, instCK, ι, eF, γ, π, gFv,
    hγ_pos, hγ_lt1, hgFv_pos, hgFv_lt1, hι_eF, hι_bd, harch, hπ_v, hπ_ι, hdense⟩ :=
    ICCDL.ordCompleteField_bridge p F vP V hcomap_vP
  letI := instFK
  letI := instVK
  letI := instCK
  have hval_inc : ∀ x : B, Valued.v (inc x) = V.valuation x :=
    V4LRU.LocalAlgebra.val_inc V
  have hpow_lt : ∀ ε : V.ValueGroup, 0 < ε → ∃ k : ℕ, γ ^ k < ε := fun ε hε => by
    obtain ⟨b0, hb0⟩ := ValuationSubring.valuation_surjective V ε
    have hb0_ne : inc b0 ≠ 0 := fun h0 => by
      have : Valued.v (inc b0) = 0 := by rw [h0, map_zero]
      rw [hval_inc, hb0] at this; exact hε.ne' this
    obtain ⟨k, hk, _⟩ := harch (inc b0) hb0_ne
    exact ⟨k, by rwa [hval_inc, hb0] at hk⟩
  obtain ⟨hval_iff, _, hind_ι⟩ :=
    V4LRU.LocalAlgebra.isClosedEmbedding_of_ord_map ι hγ_pos hγ_lt1 hι_bd hpow_lt π hπ_v hπ_ι
  let eFullEv : Fin dFull → Matrix (Fin n) (Fin n) Ev := fun k => (eFull k).map inc
  obtain ⟨coeffEv, hdual_Ev, hlc_iff, hcoord_sum_Ev, hcoord_K⟩ :=
    V4LRU.LocalAlgebra.loc_eq_K_span (p := p) L σ hσ_fix inc ι eF hι_eF hγ_pos hγ_lt1 hι_bd hpow_lt harch
      π hπ_v hπ_ι hdense eFull heFull_L heFull_sep heFull_fix heFull_li heFull_span
  -- Dual functionals to e over L (and F-linear relation between e and eFull)
  obtain ⟨A_mat, he_to_full⟩ := exists_e_to_full σ L e he_L he_fix eFull heFull_L heFull_fix heFull_li heFull_span
  let e_to_full : Fin m → Fin dFull → F := fun k l => A_mat k l
  have he_li_L : LinearIndependent L (fun k i j => (⟨e k i j, he_L k i j⟩ : L)) :=
    conj_li_over_field b hb_li (fun k i j => (⟨e k i j, he_L k i j⟩ : L)) Cmat fun k => by
      ext i j
      have := congrFun (congrFun (he_eq k) i) j
      have hcast : ∀ z : ZMod p, ZMod.castHom (dvd_refl p) B z = (algebraMap (ZMod p) L z).val := fun z =>
        congrFun (congrArg DFunLike.coe (RingHom.ext_zmod
          (ZMod.castHom (dvd_refl p) B) (L.val.toRingHom.comp (algebraMap (ZMod p) L)))) z
      rw [Matrix.sum_apply] at this ⊢
      have hsum_val : (∑ l : Fin m, (Cmat.val k l • (b l).map (algebraMap (ZMod p) L)) i j).val =
          ∑ l : Fin m, ((Cmat.val k l • (b l).map (algebraMap (ZMod p) L)) i j).val := map_sum L.val _ _
      rw [hsum_val]
      exact this.trans (Finset.sum_congr rfl fun l _ => by
        rw [Matrix.smul_apply, smul_eq_mul, Matrix.smul_apply, smul_eq_mul, MulMemClass.coe_mul,
          Matrix.map_apply, Matrix.map_apply, hcast])
  obtain ⟨P_mat, hPA, hproj_e_Ev⟩ :=
    exists_proj_e_F L inc ι eF hι_eF e he_L he_li_L eFull A_mat he_to_full coeffEv hdual_Ev
  -- Step 3: Coordinate maps c1Of, c2Of, d1Of, d2Of, wOf, uOf, vOf on Hv
  obtain ⟨h1_lc, hsub1_lc⟩ := lc_one_and_sub σ inc
  have hsub_lc : ∀ x : ↥Hv, x.val.val - 1 ∈ lc ∧ x.val.inv - 1 ∈ lc := fun x =>
    ⟨hsub1_lc _ ((hHv x.val).mp x.property).2,
     hsub1_lc _ ((hHv x.val⁻¹).mp (Hv.inv_mem x.property)).2⟩
  have h1_in_e : ∃ a : Fin m → F, (1 : Matrix (Fin n) (Fin n) B) = ∑ k, algebraMap F B (a k) • e k := by
    exact ⟨aF, h1_eqF⟩
  have hspan_e : ∀ x : ↥Hv,
      (∃ d : Fin m → Ev, x.val.val - 1 = ∑ k, d k • eEv k) ∧
      (∃ d : Fin m → Ev, x.val.inv - 1 = ∑ k, d k • eEv k) := fun x =>
    span_e_of_Hv S b hb_span_all L e Cmat he_eq aF h1_eqF inc x.val ((hHv x.val).mp x.property).1
  have hc1_ex : ∀ x : ↥Hv, ∀ l : Fin dFull, ∃ a : K, ι a = ∑ i, ∑ j, coeffEv l i j * (x.val.val - 1) i j :=
    fun x l => (hcoord_K _ (hsub_lc x).1 l).imp fun _ h => h.symm
  have hc2_ex : ∀ x : ↥Hv, ∀ l : Fin dFull, ∃ a : K, ι a = ∑ i, ∑ j, coeffEv l i j * (x.val.inv - 1) i j :=
    fun x l => (hcoord_K _ (hsub_lc x).2 l).imp fun _ h => h.symm
  choose c1Of hc1_def using hc1_ex
  choose c2Of hc2_def using hc2_ex
  let d1Of : ↥Hv → Fin m → K := fun x k => ∑ l, eF (P_mat k l) * c1Of x l
  let d2Of : ↥Hv → Fin m → K := fun x k => ∑ l, eF (P_mat k l) * c2Of x l
  let wOf : ↥Hv → Fin m ⊕ Fin m → K := fun x => Sum.elim (d1Of x) (d2Of x)
  let uOf : ↥Hv → Fin r' → K := fun x i => wOf x (eqv (Sum.inl i))
  let vOf : ↥Hv → Fin s → K := fun x a => wOf x (eqv (Sum.inr a))
  have hd1_eq : ∀ x : ↥Hv, x.val.val - 1 = ∑ k, ι (d1Of x k) • eEv k := fun x => by
    obtain ⟨c, hc⟩ := (hlc_iff _).mp (hsub_lc x).1
    have hceq : c = c1Of x := funext fun l => ι.injective (by
      rw [hc1_def x l, hc, hcoord_sum_Ev c l])
    rw [hceq] at hc
    obtain ⟨d, hd, hdeq⟩ := hproj_e_Ev (c1Of x) _ (hspan_e x).1 hc
    have : d = d1Of x := funext hdeq
    rwa [this] at hd
  have hd2_eq : ∀ x : ↥Hv, x.val.inv - 1 = ∑ k, ι (d2Of x k) • eEv k := fun x => by
    obtain ⟨c, hc⟩ := (hlc_iff _).mp (hsub_lc x).2
    have hceq : c = c2Of x := funext fun l => ι.injective (by
      rw [hc2_def x l, hc, hcoord_sum_Ev c l])
    rw [hceq] at hc
    obtain ⟨d, hd, hdeq⟩ := hproj_e_Ev (c2Of x) _ (hspan_e x).2 hc
    have : d = d2Of x := funext hdeq
    rwa [this] at hd
  obtain ⟨hcont_w, hcont_u⟩ := cont_coords ι hind_ι eF P_mat coeffEv
    (eqv.trans (Equiv.refl _)) Hv c1Of c2Of hc1_def hc2_def
  -- Step 4: Structure constants of eFull and bilinear coordinate bounds on Hv
  obtain ⟨C_Q, hw_mul, hw_inv, hdiff_w⟩ :=
    step4_bilinear_bounds L σ inc ι eF hι_eF e eFull heFull_L heFull_fix heFull_li heFull_span
      A_mat he_to_full P_mat coeffEv lc hlc_iff hcoord_sum_Ev Hv hsub_lc c1Of c2Of hc1_def hc2_def
      d1Of d2Of (fun _ _ => rfl) (fun _ _ => rfl) hd1_eq
  -- Step 5: Newton-Hensel, clearing denominators, uniqueness, Lipschitz, and Lie basis
  obtain ⟨vStar, M0, C_vstar, C_lin, M_uniq, M_lip, C_lip, hfK0, hv_van, hvStar_raw, hvStar_bd,
      hlin_approx, huniq, hlip, hkill_Q_all, hM_uniq_le, hM_lip_le, hC_uniq_le, hC_lip_le⟩ :=
    step5_hensel_core inc ι eF hι_eF hγ_pos hγ_lt1 hι_bd harch π hπ_v Q_F f Ggen eqv J0F
      (fun _ _ => rfl) hJ0F_det hQF_ev0 hf_mem hGgen hGgen_clear
  have hxOf_S := step5_hxOf_S S e inc ι (Q_F.map (MvPolynomial.map (algebraMap F B))) eqv vStar M0
    hS_in hmat_in hkill_Q_all
  have hval_le1 : ∀ a : F, Valued.v (eF a) ≤ 1 ↔ a ∈ v0.val := fun a => by
    have h1 := hval_iff (eF a) 0
    simp only [neg_zero, zpow_zero, WithZero.exp_zero] at h1
    rw [← h1, hι_eF, hval_inc]
    have h2 : V.valuation (algebraMap F B a) ≤ 1 ↔ algebraMap F B a ∈ V :=
      ValuationSubring.valuation_le_one_iff V _
    rw [h2, ← ValuationSubring.mem_comap, hcomap]
  have hfin_v0 : Finite (v0.val ⧸ IsLocalRing.maximalIdeal v0.val) := by
    haveI : Finite vP.localResidueField := vP.localResidueField_finite hkF
    have heq : vP.valSubring = v0.val := congrArg Subtype.val ((ICCDL.placeEquiv hkF).symm_apply_apply v0)
    rw [← heq]
    exact Finite.of_equiv vP.localResidueField vP.localResidueEquiv.toEquiv
  have hfin_res : Finite (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) :=
    (V4LRU.LocalHaarHelpers.finite_residue_of_dense eF v0.val hfin_v0 hval_le1 hdense).1
  exact local_commensurable_step67 S w D G σ hS hmd b hb_span_all L e he_L he_li_L he_fix Cmat he_eq
    eFull heFull_L heFull_fix A_mat P_mat he_to_full hPA inc ι eF hι_eF γ hγ_pos hγ_lt1
    hι_bd hval_iff harch π hπ_v hπ_ι hfin_res coeffEv hdual_Ev hcoord_sum_Ev lc rfl hlc_iff h1_lc
    hproj_e_Ev J0 Q_F f Ggen ΨB eqv J0F (fun _ _ => rfl) hJ0F_det hJ0_eq_vn hmat_in hQF_ev0 hf_mem
    hGgen hGgen_clear hΦΨ hQ_to_J0 hΨ_ev1 Hv Kv hHv hKv hKv_oc.2 g c1Of c2Of hc1_def hc2_def
    d1Of d2Of (fun _ _ => rfl) (fun _ _ => rfl) hd1_eq hd2_eq hcont_u hcont_w C_Q hw_mul hw_inv hdiff_w
    vStar M0 C_vstar C_lin M_uniq M_lip C_lip hM_uniq_le hM_lip_le hC_uniq_le hC_lip_le
    hfK0 hv_van hvStar_raw hvStar_bd hlin_approx huniq hlip hxOf_S

end
end V4LRU.LocalHaar
