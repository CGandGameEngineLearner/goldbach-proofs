import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.DivisorsRR
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.WeilReciprocityRF

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 2 (Tame Symbol, Steinberg Relation, Fiber Structure & Charpoly Helpers)

Foundation for Weil reciprocity on the smooth plane quartic `Q_f`:
1. Characteristic-polynomial helpers `charpoly_short_exact`, `charpoly_algEquiv`,
   `charpoly_prod_eq_mul`, `charpoly_pi_eq_prod`.
2. `normRes`, `evalDiv`, and `tameSym` on `Q_f`, with bimultiplicativity, skew-symmetry,
   Steinberg relation `tameSym_steinberg`, `tameSym_neg_self`, and disjoint-support formula
   `finprod_tameSym_of_disjoint`.
3. Projection formula at infinity `prod_tameSym_inf_ofRF`.
4. Finite-place fiber infrastructure over `p : HeightOneSpectrum (Polynomial F)`:
   `placesOver p`, `ramIdx p w`, `inertiaIdx w`, `sum_ramIdx_mul_inertiaIdx_eq_three`,
   `ordAt_fin_ofRF`, `sum_inertiaIdx_mul_ordAt_eq_ordRF_norm`, local uniformizers
   `exists_local_uniformizer_over`, quotient-power exact sequences (`norm_quot_pow_eq_pow`,
   `charpoly_quot_pow_eq_pow`), and CRT isomorphism `quotSpecGenEquivPi`.
-/

namespace BdmtvSplitCartan13
namespace Stage2

open scoped Classical

/-! ## 1. Characteristic-Polynomial Multiplicativity Helpers -/

/-- Characteristic-polynomial multiplicativity on a short exact sequence of finite-dimensional
vector spaces `0 → V1 →[i] V →[π] V2 → 0` with commuting endomorphisms `T1, T, T2`. -/
theorem charpoly_short_exact {F V V1 V2 : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup V1] [Module F V1] [FiniteDimensional F V1]
    [AddCommGroup V2] [Module F V2] [FiniteDimensional F V2]
    (i : V1 →ₗ[F] V) (π : V →ₗ[F] V2)
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hexact : LinearMap.ker π = LinearMap.range i)
    (T : V →ₗ[F] V) (T1 : V1 →ₗ[F] V1) (T2 : V2 →ₗ[F] V2)
    (h1 : T ∘ₗ i = i ∘ₗ T1) (h2 : π ∘ₗ T = T2 ∘ₗ π) :
    T.charpoly = T1.charpoly * T2.charpoly := by
  let b1 : Module.Basis (Fin (Module.finrank F V1)) F V1 := Module.finBasis F V1
  let b2 : Module.Basis (Fin (Module.finrank F V2)) F V2 := Module.finBasis F V2
  let s : Fin (Module.finrank F V2) → V := fun j => Classical.choose (hπ (b2 j))
  have hs : ∀ j, π (s j) = b2 j := fun j => Classical.choose_spec (hπ (b2 j))
  let vfam : Fin (Module.finrank F V1) ⊕ Fin (Module.finrank F V2) → V :=
    Sum.elim (fun k => i (b1 k)) s
  have hli : LinearIndependent F vfam := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_split : ∑ k, c (Sum.inl k) • i (b1 k) + ∑ j, c (Sum.inr j) • s j = 0 := by
      simpa [vfam, Fintype.sum_sum_type] using hc
    have hπ_sum : ∑ j, c (Sum.inr j) • b2 j = 0 := by
      have h0 := congrArg π hc_split
      rw [map_add, map_zero, map_sum, map_sum] at h0
      have hleft : ∑ k, π (c (Sum.inl k) • i (b1 k)) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        rw [map_smul]
        have hker : i (b1 k) ∈ LinearMap.ker π := by rw [hexact]; exact ⟨b1 k, rfl⟩
        rw [LinearMap.mem_ker.mp hker, smul_zero]
      rw [hleft, zero_add] at h0
      simpa [map_smul, hs] using h0
    have hcr : ∀ j, c (Sum.inr j) = 0 := Fintype.linearIndependent_iff.mp b2.linearIndependent _ hπ_sum
    have hcl_sum : ∑ k, c (Sum.inl k) • b1 k = 0 := by
      have hright : ∑ j, c (Sum.inr j) • s j = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hcr j, zero_smul]
      rw [hright, add_zero] at hc_split
      apply hi
      rw [map_sum, map_zero]
      simpa [map_smul] using hc_split
    have hcl : ∀ k, c (Sum.inl k) = 0 := Fintype.linearIndependent_iff.mp b1.linearIndependent _ hcl_sum
    rintro (k | j)
    · exact hcl k
    · exact hcr j
  have hsp : ⊤ ≤ Submodule.span F (Set.range vfam) := by
    intro v _
    let w2 : V := ∑ j, (b2.repr (π v) j) • s j
    have hdiff_ker : v - w2 ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, map_sub, map_sum]
      have hw2 : ∑ j, π ((b2.repr (π v) j) • s j) = π v := by simp [map_smul, hs]
      rw [hw2, sub_self]
    rw [hexact] at hdiff_ker
    rcases hdiff_ker with ⟨u, hu⟩
    have hv_eq : v = ∑ k, (b1.repr u k) • vfam (Sum.inl k) +
        ∑ j, (b2.repr (π v) j) • vfam (Sum.inr j) := by
      have hu_eq : i u = ∑ k, (b1.repr u k) • i (b1 k) := by
        conv_lhs => rw [← b1.sum_repr u]
        rw [map_sum]
        exact Finset.sum_congr rfl fun k _ => map_smul i _ _
      calc v = (v - w2) + w2 := by abel
        _ = i u + w2 := by rw [hu]
        _ = ∑ k, (b1.repr u k) • vfam (Sum.inl k) +
            ∑ j, (b2.repr (π v) j) • vfam (Sum.inr j) := by rw [hu_eq]; rfl
    rw [hv_eq]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun k _ => ?_) (Submodule.sum_mem _ fun j _ => ?_)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl k, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
  let b : Module.Basis (Fin (Module.finrank F V1) ⊕ Fin (Module.finrank F V2)) F V :=
    Module.Basis.mk hli hsp
  have hb_inl : ∀ k, b (Sum.inl k) = i (b1 k) := fun k => by simp [b, vfam]
  have hb_inr : ∀ j, b (Sum.inr j) = s j := fun j => by simp [b, vfam]
  have hT_inl : ∀ k, T (b (Sum.inl k)) = ∑ m, (b1.repr (T1 (b1 k)) m) • b (Sum.inl m) := by
    intro k
    rw [hb_inl]
    have hcomp : T (i (b1 k)) = i (T1 (b1 k)) := LinearMap.congr_fun h1 (b1 k)
    rw [hcomp]
    conv_lhs => rw [← b1.sum_repr (T1 (b1 k))]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, hb_inl]
  let B : Matrix (Fin (Module.finrank F V1)) (Fin (Module.finrank F V2)) F :=
    Matrix.of fun m j => b.repr (T (b (Sum.inr j))) (Sum.inl m)
  have hmat : LinearMap.toMatrix b b T =
      Matrix.fromBlocks (LinearMap.toMatrix b1 b1 T1) B 0
        (LinearMap.toMatrix b2 b2 T2) := by
    ext r c
    cases r with
    | inl m =>
      cases c with
      | inl k =>
        rw [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₁, LinearMap.toMatrix_apply,
          hT_inl k, map_sum, Finset.sum_apply', Finset.sum_eq_single m]
        · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_eq_same, mul_one]
        · intro x _ hxm
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self,
            Finsupp.single_eq_of_ne (fun h => hxm (Sum.inl.inj h).symm), mul_zero]
        · intro h; exact absurd (Finset.mem_univ m) h
      | inr j =>
        rw [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂]; rfl
    | inr l =>
      cases c with
      | inl k =>
        rw [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
          hT_inl k, map_sum, Finset.sum_apply']
        apply Finset.sum_eq_zero
        intro x _
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self,
          Finsupp.single_eq_of_ne (by intro h; cases h), mul_zero]
      | inr j =>
        rw [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₂, LinearMap.toMatrix_apply]
        have hrepr := congrArg π (b.sum_repr (T (b (Sum.inr j))))
        rw [map_sum, Fintype.sum_sum_type] at hrepr
        have hleft0 : ∑ k, π ((b.repr (T (b (Sum.inr j))) (Sum.inl k)) • b (Sum.inl k)) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          rw [map_smul, hb_inl]
          have hker : i (b1 k) ∈ LinearMap.ker π := by rw [hexact]; exact ⟨b1 k, rfl⟩
          rw [LinearMap.mem_ker.mp hker, smul_zero]
        rw [hleft0, zero_add] at hrepr
        have hright : ∑ p, (b.repr (T (b (Sum.inr j))) (Sum.inr p)) • b2 p = T2 (b2 j) := by
          have hcomp : π (T (s j)) = T2 (π (s j)) := LinearMap.congr_fun h2 (s j)
          rw [hb_inr, hcomp, hs] at hrepr
          simpa [map_smul, hb_inr, hs] using hrepr
        have hcoeff := congrArg (fun v => b2.repr v l) hright
        rw [map_sum, Finset.sum_apply', Finset.sum_eq_single l] at hcoeff
        · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, b2.repr_self, Finsupp.single_eq_same, mul_one] at hcoeff
          exact hcoeff
        · intro x _ hxl
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul, b2.repr_self,
            Finsupp.single_eq_of_ne hxl.symm, mul_zero]
        · intro h; exact absurd (Finset.mem_univ l) h
  rw [← LinearMap.charpoly_toMatrix T b, hmat, Matrix.charpoly_fromBlocks_zero₂₁,
    LinearMap.charpoly_toMatrix T1 b1, LinearMap.charpoly_toMatrix T2 b2]

/-- Characteristic polynomial of left multiplication is invariant under `AlgEquiv`. -/
theorem charpoly_lmul_algEquiv {F A B : Type*} [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B]
    (e : A ≃ₐ[F] B) (x : A) :
    (Algebra.lmul F B (e x)).charpoly = (Algebra.lmul F A x).charpoly := by
  let b := Module.finBasis F A
  let b' := b.map e.toLinearEquiv
  rw [← LinearMap.charpoly_toMatrix (Algebra.lmul F B (e x)) b',
    ← LinearMap.charpoly_toMatrix (Algebra.lmul F A x) b]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  change (b.map e.toLinearEquiv).repr (e x * e (b j)) i = b.repr (x * b j) i
  rw [← map_mul, Module.Basis.map_repr]
  change b.repr (e.symm (e (x * b j))) i = b.repr (x * b j) i
  rw [AlgEquiv.symm_apply_apply]

/-- Characteristic polynomial of left multiplication on a binary product. -/
theorem charpoly_lmul_prod {F A B : Type*} [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B]
    (x : A × B) :
    (Algebra.lmul F (A × B) x).charpoly =
      (Algebra.lmul F A x.1).charpoly * (Algebra.lmul F B x.2).charpoly :=
  charpoly_short_exact (LinearMap.inl F A B) (LinearMap.snd F A B)
    (fun a1 a2 h => by simpa using congrArg Prod.fst h)
    (fun b => ⟨(0, b), rfl⟩)
    (by
      ext ⟨a, b⟩
      simp only [LinearMap.mem_ker, LinearMap.snd_apply, LinearMap.mem_range, LinearMap.inl_apply,
        Prod.mk.injEq]
      exact ⟨fun hb => ⟨a, rfl, hb.symm⟩, fun ⟨_, _, hb⟩ => hb.symm⟩)
    (Algebra.lmul F (A × B) x) (Algebra.lmul F A x.1) (Algebra.lmul F B x.2)
    (by apply LinearMap.ext; intro a; ext <;> simp)
    (by apply LinearMap.ext; intro p; rfl)

/-- Characteristic polynomial of left multiplication on a finite product of finite-dimensional
`F`-algebras equals the product of component characteristic polynomials. -/
theorem charpoly_lmul_pi {F ι : Type*} [Field F] [Fintype ι]
    (B : ι → Type*) [∀ i, Ring (B i)] [∀ i, Algebra F (B i)]
    [∀ i, FiniteDimensional F (B i)] (x : ∀ i, B i) :
    (Algebra.lmul F (∀ i, B i) x).charpoly = ∏ i : ι, (Algebra.lmul F (B i) (x i)).charpoly := by
  suffices h : ∀ (s : Finset ι) (y : ∀ i : ↥s, B i.1),
      (Algebra.lmul F (∀ i : ↥s, B i.1) y).charpoly =
        ∏ i ∈ s.attach, (Algebra.lmul F (B i.1) (y i)).charpoly by
    let e : (∀ i : ι, B i) ≃ₐ[F] (∀ i : ↥(Finset.univ : Finset ι), B i.1) :=
      { toFun := fun f i => f i.1
        invFun := fun f i => f ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    rw [← charpoly_lmul_algEquiv e x, h Finset.univ (e x)]
    exact Finset.prod_attach Finset.univ (fun i => (Algebra.lmul F (B i) (x i)).charpoly)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro y
    rw [Finset.attach_empty, Finset.prod_empty]
    have hsub : Subsingleton (∀ i : ↥(∅ : Finset ι), B i.1) :=
      ⟨fun a b => funext fun i => absurd i.2 (Finset.notMem_empty _)⟩
    have hfin0 : Module.finrank F (∀ i : ↥(∅ : Finset ι), B i.1) = 0 :=
      Module.finrank_zero_of_subsingleton
    let b0 : Module.Basis (Fin 0) F (∀ i : ↥(∅ : Finset ι), B i.1) :=
      (Module.finBasis F (∀ i : ↥(∅ : Finset ι), B i.1)).reindex (finCongr hfin0)
    rw [← LinearMap.charpoly_toMatrix _ b0]
    exact Matrix.charpoly_isEmpty
  | insert a s ha ih =>
    intro y
    let e : (∀ i : ↥(insert a s), B i.1) ≃ₐ[F] (B a × (∀ i : ↥s, B i.1)) :=
      { toFun := fun f => (f ⟨a, Finset.mem_insert_self a s⟩,
          fun i => f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        invFun := fun p i =>
          if hia : i.1 = a then cast (congrArg B hia.symm) p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hia⟩
        left_inv := fun f => by
          ext ⟨i, hi⟩
          by_cases hia : i = a
          · subst hia; simp
          · simp [hia]
        right_inv := fun ⟨ba, fs⟩ => by
          apply Prod.ext
          · simp
          · funext i
            have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
            simp [hne]
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    rw [← charpoly_lmul_algEquiv e y, charpoly_lmul_prod, ih (e y).2]
    have hprod : ∏ i ∈ (insert a s).attach, (Algebra.lmul F (B i.1) (y i)).charpoly =
        (Algebra.lmul F (B a) (y ⟨a, Finset.mem_insert_self a s⟩)).charpoly *
        ∏ i ∈ s.attach, (Algebra.lmul F (B i.1) (y ⟨i.1, Finset.mem_insert_of_mem i.2⟩)).charpoly := by
      have h1 := Finset.prod_attach (insert a s)
        (fun i => if hi : i ∈ insert a s then (Algebra.lmul F (B i) (y ⟨i, hi⟩)).charpoly else 1)
      have h2 := Finset.prod_attach s
        (fun i => if hi : i ∈ insert a s then (Algebra.lmul F (B i) (y ⟨i, hi⟩)).charpoly else 1)
      have hL : ∏ i ∈ (insert a s).attach, (Algebra.lmul F (B i.1) (y i)).charpoly =
          ∏ i ∈ insert a s, (if hi : i ∈ insert a s then (Algebra.lmul F (B i) (y ⟨i, hi⟩)).charpoly else 1) := by
        rw [← h1]; exact Finset.prod_congr rfl fun i _ => by simp [i.2]
      have hR : ∏ i ∈ s.attach, (Algebra.lmul F (B i.1) (y ⟨i.1, Finset.mem_insert_of_mem i.2⟩)).charpoly =
          ∏ i ∈ s, (if hi : i ∈ insert a s then (Algebra.lmul F (B i) (y ⟨i, hi⟩)).charpoly else 1) := by
        rw [← h2]; exact Finset.prod_congr rfl fun i _ => by simp [Finset.mem_insert_of_mem i.2]
      rw [hL, hR, Finset.prod_insert ha]
      simp
    rw [hprod]; rfl

/-! ## 2. `normRes`, `evalDiv`, `tameSym`, and Steinberg Relation on `Q_f` -/

/-- Norm of the residue of `g : QfFuncField F` at a place `v : Place F`. -/
noncomputable def normRes {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) (g : QfFuncField F) : F :=
  match v with
  | Sum.inl w => Algebra.norm F (resAtFin w g)
  | Sum.inr p => (infEmb F p g).coeff 0

theorem normRes_one {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (v : Place F) :
    normRes v 1 = 1 := by
  cases v with
  | inl w => simp [normRes, resAtFin_one]
  | inr p => simp [normRes]

theorem normRes_const {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (v : Place F) (c : F) :
    normRes v (algebraMap F (QfFuncField F) c) = c ^ placeDeg v := by
  cases v with
  | inl w =>
    have : Module.Finite F (QfAffRing F ⧸ w.asIdeal) := qfAffRing_quot_finite w.asIdeal
    have hres : resAtFin w (algebraMap F (QfFuncField F) c) =
        algebraMap F (QfAffRing F ⧸ w.asIdeal) c := by
      rw [IsScalarTower.algebraMap_apply F (QfAffRing F) (QfFuncField F), resAtFin_algebraMap]
      rfl
    simp only [normRes, hres, Algebra.norm_algebraMap, placeDeg]
  | inr p =>
    simp only [normRes, infEmb_algebraMap_F, placeDeg, pow_one, HahnSeries.C_apply,
      HahnSeries.coeff_single]
    simp

theorem normRes_neg_one {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (v : Place F) :
    normRes v (-1) = (-1 : F) ^ placeDeg v := by
  have hm1 : (-1 : QfFuncField F) = algebraMap F (QfFuncField F) (-1) := by simp
  rw [hm1, normRes_const]

theorem normRes_mul {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (v : Place F)
    {f g : (QfFuncField F)ˣ} (hf : 0 ≤ ordAt v f) (hg : 0 ≤ ordAt v g) :
    normRes v (f.val * g.val) = normRes v f.val * normRes v g.val := by
  cases v with
  | inl w =>
    simp only [normRes]
    rw [resAtFin_mul w (fun _ => hf) (fun _ => hg), map_mul]
  | inr p =>
    simp only [normRes, map_mul]
    have hsf : infEmb F p f.val ≠ 0 := fun h => f.ne_zero (infEmb_injective F p (by rwa [map_zero]))
    have hsg : infEmb F p g.val ≠ 0 := fun h => g.ne_zero (infEmb_injective F p (by rwa [map_zero]))
    exact laurent_coeff_zero_mul
      (laurent_coeff_lt_zero_of_order_nonneg hsf hf)
      (laurent_coeff_lt_zero_of_order_nonneg hsg hg)

theorem normRes_inv {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (v : Place F)
    {f : (QfFuncField F)ˣ} (hf : ordAt v f = 0) :
    normRes v f⁻¹.val = (normRes v f.val)⁻¹ := by
  have hfinv : ordAt v f⁻¹ = 0 := by rw [ordAt_inv, hf, neg_zero]
  have hprod : normRes v f.val * normRes v f⁻¹.val = 1 := by
    rw [← normRes_mul v (le_of_eq hf.symm) (le_of_eq hfinv.symm), Units.mul_inv, normRes_one]
  exact (inv_eq_of_mul_eq_one_right hprod).symm

theorem normRes_ne_zero {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (v : Place F)
    {f : (QfFuncField F)ˣ} (hf : ordAt v f = 0) :
    normRes v f.val ≠ 0 := by
  intro hz
  have hprod : normRes v f.val * normRes v f⁻¹.val = 1 := by
    rw [← normRes_mul v (le_of_eq hf.symm) (by rw [ordAt_inv, hf, neg_zero]),
      Units.mul_inv, normRes_one]
  rw [hz, zero_mul] at hprod
  exact zero_ne_one hprod

theorem normRes_zpow {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (v : Place F)
    {f : (QfFuncField F)ˣ} (hf : ordAt v f = 0) (n : ℤ) :
    normRes v (f ^ n).val = (normRes v f.val) ^ n := by
  have hpow : ∀ k : ℕ, normRes v (f ^ k).val = (normRes v f.val) ^ k := by
    intro k
    induction k with
    | zero => simp [normRes_one]
    | succ m ih =>
      have hm : 0 ≤ ordAt v (f ^ m) := by rw [ordAt_pow, hf, mul_zero]
      rw [pow_succ, Units.val_mul, normRes_mul v hm (le_of_eq hf.symm), ih, pow_succ]
  cases n with
  | ofNat k =>
    change normRes v (f ^ (k : ℤ)).val = (normRes v f.val) ^ (k : ℤ)
    rw [zpow_natCast, zpow_natCast]; exact hpow k
  | negSucc k =>
    rw [zpow_negSucc, normRes_inv v (by rw [ordAt_pow, hf, mul_zero]), hpow (k + 1), zpow_negSucc]

/-- If `ord_v(f) = 0` and `ord_v(g) > 0`, then `f + g ≠ 0`, `ord_v(f + g) = 0`, and
`normRes v (f + g) = normRes v f`. -/
theorem normRes_add_of_ord_pos {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (v : Place F)
    {f g : (QfFuncField F)ˣ} (hf : ordAt v f = 0) (hg : 0 < ordAt v g) :
    ∃ hfg : f.val + g.val ≠ 0,
      ordAt v (Units.mk0 (f.val + g.val) hfg) = 0 ∧ normRes v (f.val + g.val) = normRes v f.val := by
  have hfg : f.val + g.val ≠ 0 := by
    intro h0
    have hfeq : f = -g := by
      ext; exact eq_neg_of_add_eq_zero_left h0
    have ho := congrArg (ordAt v) hfeq
    rw [hf, ordAt_neg] at ho
    omega
  have hge : 0 ≤ ordAt v (Units.mk0 (f.val + g.val) hfg) := by
    have h1 := ordAt_add_ge v f.ne_zero g.ne_zero hfg
    change min (ordAt v f) (ordAt v g) ≤ ordAt v (Units.mk0 (f.val + g.val) hfg) at h1
    omega
  have hle : ordAt v (Units.mk0 (f.val + g.val) hfg) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hsum : (f.val + g.val) + (-g.val) = f.val := by ring
    have h1 := ordAt_add_ge v hfg (neg_ne_zero.mpr g.ne_zero) (by rw [hsum]; exact f.ne_zero)
    have hng : ordAt v (Units.mk0 (-g.val) (neg_ne_zero.mpr g.ne_zero)) = ordAt v g := by
      have : Units.mk0 (-g.val) (neg_ne_zero.mpr g.ne_zero) = -g := by ext; rfl
      rw [this, ordAt_neg]
    have hf' : Units.mk0 ((f.val + g.val) + -g.val) (by rw [hsum]; exact f.ne_zero) = f := by
      ext; exact hsum
    rw [hng, hf', hf] at h1
    omega
  have hord0 : ordAt v (Units.mk0 (f.val + g.val) hfg) = 0 := le_antisymm hle hge
  refine ⟨hfg, hord0, ?_⟩
  cases v with
  | inl w =>
    simp only [normRes]
    have hg0 : resAtFin w g.val = 0 :=
      (resAtFin_eq_zero_iff w (fun _ => le_of_lt hg)).mpr (fun hg0' => by
        have hgu : Units.mk0 g.val hg0' = g := by ext; rfl
        change 0 < ordAt (Place.fin w) g at hg
        rw [hgu]; omega)
    rw [resAtFin_add w (fun _ => le_of_eq hf.symm) (fun _ => le_of_lt hg), hg0, add_zero]
  | inr p =>
    simp only [normRes, map_add, HahnSeries.coeff_add]
    have hsg : infEmb F p g.val ≠ 0 := fun h => g.ne_zero (infEmb_injective F p (by rwa [map_zero]))
    have hg0 : (infEmb F p g.val).coeff 0 = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop (by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hsg]
        exact WithTop.coe_lt_coe.mpr hg)
    rw [hg0, add_zero]

/-- Evaluation `f(D) = ∏_{v ∈ supp(D)} normRes(v, f)^{D(v)}` of a function `f : (QfFuncField F)ˣ`
at a divisor `D : Div F` (meaningful when `supp(div f)` and `supp(D)` are disjoint). -/
noncomputable def evalDiv {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f : (QfFuncField F)ˣ) (D : Div F) : F :=
  ∏ v ∈ D.support, (normRes v f.val) ^ (D v)

theorem evalDiv_zero {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (f : (QfFuncField F)ˣ) :
    evalDiv f 0 = 1 := by
  simp [evalDiv]

theorem evalDiv_single {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f : (QfFuncField F)ˣ) (v : Place F) (n : ℤ) :
    evalDiv f (Finsupp.single v n) = (normRes v f.val) ^ n := by
  by_cases hn : n = 0
  · subst hn; simp [evalDiv]
  · simp [evalDiv, Finsupp.support_single, hn]

theorem evalDiv_add {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f : (QfFuncField F)ˣ) {D1 D2 : Div F}
    (h1 : ∀ v ∈ D1.support, ordAt v f = 0) (h2 : ∀ v ∈ D2.support, ordAt v f = 0) :
    evalDiv f (D1 + D2) = evalDiv f D1 * evalDiv f D2 := by
  let S := D1.support ∪ D2.support
  have hS1 : D1.support ⊆ S := Finset.subset_union_left
  have hS2 : D2.support ⊆ S := Finset.subset_union_right
  have hS12 : (D1 + D2).support ⊆ S := Finsupp.support_add
  have heq1 : evalDiv f D1 = ∏ v ∈ S, (normRes v f.val) ^ (D1 v) :=
    Finset.prod_subset hS1 fun v _ hv => by rw [Finsupp.notMem_support_iff.mp hv, zpow_zero]
  have heq2 : evalDiv f D2 = ∏ v ∈ S, (normRes v f.val) ^ (D2 v) :=
    Finset.prod_subset hS2 fun v _ hv => by rw [Finsupp.notMem_support_iff.mp hv, zpow_zero]
  have heq12 : evalDiv f (D1 + D2) = ∏ v ∈ S, (normRes v f.val) ^ ((D1 + D2) v) :=
    Finset.prod_subset hS12 fun v _ hv => by rw [Finsupp.notMem_support_iff.mp hv, zpow_zero]
  rw [heq1, heq2, heq12, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v hv => ?_
  have hord : ordAt v f = 0 := by
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · exact h1 v hv1
    · exact h2 v hv2
  rw [Finsupp.add_apply, zpow_add₀ (normRes_ne_zero v hord)]

theorem evalDiv_zsmul {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f : (QfFuncField F)ˣ) (n : ℤ) {D : Div F} (_hD : ∀ v ∈ D.support, ordAt v f = 0) :
    evalDiv f (n • D) = (evalDiv f D) ^ n := by
  by_cases hn : n = 0
  · subst hn; simp [evalDiv]
  · have hsupp : (n • D).support = D.support := by
      ext v
      simp only [Finsupp.mem_support_iff, Finsupp.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero,
        not_or]
      exact ⟨fun h => h.2, fun h => ⟨hn, h⟩⟩
    unfold evalDiv
    rw [hsupp, ← Finset.prod_zpow]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

theorem evalDiv_mul {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f g : (QfFuncField F)ˣ) {D : Div F}
    (hf : ∀ v ∈ D.support, ordAt v f = 0) (hg : ∀ v ∈ D.support, ordAt v g = 0) :
    evalDiv (f * g) D = evalDiv f D * evalDiv g D := by
  unfold evalDiv
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v hv => ?_
  rw [Units.val_mul, normRes_mul v (le_of_eq (hf v hv).symm) (le_of_eq (hg v hv).symm), mul_zpow]

/-- The tame symbol at a place `v : Place F` of `Q_f`. -/
noncomputable def tameSym {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) (f g : (QfFuncField F)ˣ) : F :=
  ((-1 : F) ^ (ordAt v f * ordAt v g)) ^ placeDeg v *
    normRes v (f ^ ordAt v g * g ^ (-ordAt v f)).val

theorem tameSym_eq_one_of_ord_zero {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) {f g : (QfFuncField F)ˣ} (hf : ordAt v f = 0) (hg : ordAt v g = 0) :
    tameSym v f g = 1 := by
  simp [tameSym, hf, hg, normRes_one]

theorem tameSym_one_left {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) (g : (QfFuncField F)ˣ) : tameSym v 1 g = 1 := by
  simp [tameSym, ordAt_one, normRes_one]

theorem tameSym_mul_left {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) (f1 f2 g : (QfFuncField F)ˣ) :
    tameSym v (f1 * f2) g = tameSym v f1 g * tameSym v f2 g := by
  simp only [tameSym, ordAt_mul]
  have h1 : 0 ≤ ordAt v (f1 ^ ordAt v g * g ^ (-ordAt v f1)) := by
    rw [ordAt_mul, ordAt_zpow, ordAt_zpow]; linarith
  have h2 : 0 ≤ ordAt v (f2 ^ ordAt v g * g ^ (-ordAt v f2)) := by
    rw [ordAt_mul, ordAt_zpow, ordAt_zpow]; linarith
  have hu : (f1 * f2) ^ ordAt v g * g ^ (-(ordAt v f1 + ordAt v f2)) =
      (f1 ^ ordAt v g * g ^ (-ordAt v f1)) * (f2 ^ ordAt v g * g ^ (-ordAt v f2)) := by
    rw [mul_zpow, neg_add, zpow_add]; ac_rfl
  rw [hu, Units.val_mul, normRes_mul v h1 h2, add_mul, zpow_add₀ (neg_ne_zero.mpr one_ne_zero),
    mul_pow]
  ring

theorem tameSym_symm {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) (f g : (QfFuncField F)ˣ) :
    tameSym v f g = (tameSym v g f)⁻¹ := by
  simp only [tameSym]
  have hinv_u : (g ^ ordAt v f * f ^ (-ordAt v g))⁻¹ =
      f ^ ordAt v g * g ^ (-ordAt v f) := by
    rw [mul_inv, ← zpow_neg, ← zpow_neg, neg_neg, mul_comm]
  have hord0 : ordAt v (g ^ ordAt v f * f ^ (-ordAt v g)) = 0 := by
    rw [ordAt_mul, ordAt_zpow, ordAt_zpow]; ring
  rw [← hinv_u, normRes_inv v hord0, mul_inv]
  congr 1
  rw [mul_comm (ordAt v f) (ordAt v g), ← inv_pow, ← zpow_neg]
  congr 1
  have hneg : ((-1 : F) ^ (ordAt v g * ordAt v f))⁻¹ = (-1 : F) ^ (ordAt v g * ordAt v f) := by
    rcases Int.even_or_odd (ordAt v g * ordAt v f) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, ← two_mul, zpow_mul]; norm_num
    · rw [hk, zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_mul]; norm_num
  rw [← zpow_neg] at hneg
  exact hneg.symm

theorem tameSym_mul_right {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) (f g1 g2 : (QfFuncField F)ˣ) :
    tameSym v f (g1 * g2) = tameSym v f g1 * tameSym v f g2 := by
  rw [tameSym_symm, tameSym_mul_left, mul_inv, ← tameSym_symm, ← tameSym_symm]

theorem tameSym_inv_left {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) (f g : (QfFuncField F)ˣ) :
    tameSym v f⁻¹ g = (tameSym v f g)⁻¹ := by
  have h := tameSym_mul_left v f f⁻¹ g
  rw [mul_inv_cancel, tameSym_one_left] at h
  exact (inv_eq_of_mul_eq_one_right h.symm).symm

theorem tameSym_inv_right {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) (f g : (QfFuncField F)ˣ) :
    tameSym v f g⁻¹ = (tameSym v f g)⁻¹ := by
  rw [tameSym_symm, tameSym_inv_left, ← tameSym_symm]

theorem tameSym_ne_zero {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) (f g : (QfFuncField F)ˣ) : tameSym v f g ≠ 0 := by
  simp only [tameSym]
  refine mul_ne_zero (pow_ne_zero _ (zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) ?_
  refine normRes_ne_zero v ?_
  rw [ordAt_mul, ordAt_zpow, ordAt_zpow]; ring

theorem hasFiniteMulSupport_tameSym {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f g : (QfFuncField F)ˣ) :
    Function.HasFiniteMulSupport (fun v : Place F => tameSym v f g) := by
  refine ((ordAt_finite_support f).union (ordAt_finite_support g)).subset ?_
  intro v hv
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  have h1 : ordAt v f = 0 := not_ne_iff.mp hnot.1
  have h2 : ordAt v g = 0 := not_ne_iff.mp hnot.2
  exact hv (tameSym_eq_one_of_ord_zero v h1 h2)

/-- Helper: `(-1 : F) ^ (n * n) = (-1 : F) ^ n` for any `n : ℤ`. -/
theorem neg_one_zpow_sq {F : Type*} [Field F] (n : ℤ) :
    (-1 : F) ^ (n * n) = (-1 : F) ^ n := by
  rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h1 : n * n = 2 * (2 * k * k) := by rw [hk]; ring
    have h2 : n = 2 * k := by omega
    rw [h1, h2, zpow_mul (a := (-1 : F)) 2 (2 * k * k), zpow_mul (a := (-1 : F)) 2 k]
    norm_num
  · have h1 : n * n = 2 * (2 * k * k + 2 * k) + 1 := by rw [hk]; ring
    rw [h1, hk, zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_add₀ (neg_ne_zero.mpr one_ne_zero),
      zpow_mul (a := (-1 : F)) 2 (2 * k * k + 2 * k), zpow_mul (a := (-1 : F)) 2 k]
    norm_num

/-- `tameSym v f (-f) = 1` at every place `v`. -/
theorem tameSym_neg_self {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) (f : (QfFuncField F)ˣ) :
    tameSym v f (-f) = 1 := by
  simp only [tameSym, ordAt_neg]
  have hu : f ^ ordAt v f * (-f) ^ (-ordAt v f) = (-1 : (QfFuncField F)ˣ) ^ (-ordAt v f) := by
    have hnf : -f = (-1 : (QfFuncField F)ˣ) * f := by ext; simp
    rw [hnf, mul_zpow, mul_comm ((-1 : (QfFuncField F)ˣ) ^ (-ordAt v f)), ← mul_assoc,
      ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
  rw [hu, normRes_zpow v (by rw [ordAt_neg, ordAt_one]), Units.val_neg, Units.val_one,
    normRes_neg_one, neg_one_zpow_sq, ← zpow_natCast ((-1 : F) ^ ordAt v f) (placeDeg v),
    ← zpow_natCast (-1 : F) (placeDeg v), ← zpow_mul, ← zpow_mul,
    ← zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]
  have h0 : ordAt v f * (placeDeg v : ℤ) + (placeDeg v : ℤ) * (-ordAt v f) = 0 := by ring
  rw [h0, zpow_zero]

/-- **Steinberg relation**: `tameSym v f (1 - f) = 1` at every place `v` whenever `1 - f ≠ 0`. -/
theorem tameSym_steinberg {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (v : Place F) (f : (QfFuncField F)ˣ) (h1mf : 1 - f.val ≠ 0) :
    tameSym v f (Units.mk0 (1 - f.val) h1mf) = 1 := by
  let g := Units.mk0 (1 - f.val) h1mf
  change tameSym v f g = 1
  rcases lt_trichotomy (ordAt v f) 0 with hlt | heq | hgt
  · -- Case `ord_v(f) < 0`: write `1 - f = (-f) * (1 - f⁻¹)`
    have h1mfi : 1 - f⁻¹.val ≠ 0 := by
      intro h0
      have hfi : f⁻¹.val = 1 := (sub_eq_zero.mp h0).symm
      have hf1 : f.val = 1 := by
        have := f.mul_inv; rw [hfi, mul_one] at this; exact this
      exact h1mf (by rw [hf1, sub_self])
    have hord_nfi : 0 < ordAt v (-f⁻¹) := by rw [ordAt_neg, ordAt_inv]; omega
    obtain ⟨h1mfi', hord_u, hnr_u⟩ := normRes_add_of_ord_pos v (f := 1) (g := -f⁻¹) (ordAt_one v) hord_nfi
    let u := Units.mk0 ((1 : (QfFuncField F)ˣ).val + (-f⁻¹).val) h1mfi'
    have hord_u' : ordAt v u = 0 := hord_u
    have hg_eq : g = (-f) * u := by
      ext
      change 1 - f.val = (-f.val) * (1 + -f⁻¹.val)
      have hff : f.val * f⁻¹.val = 1 := f.mul_inv
      linear_combination -hff
    rw [hg_eq, tameSym_mul_right, tameSym_neg_self, one_mul]
    simp only [tameSym, hord_u', mul_zero, zpow_zero, one_pow, one_mul]
    rw [normRes_zpow v hord_u', show u.val = (1 : (QfFuncField F)ˣ).val + (-f⁻¹).val from rfl,
      hnr_u, Units.val_one, normRes_one, one_zpow]
  · -- Case `ord_v(f) = 0`
    have hg_nn : 0 ≤ ordAt v g := by
      have h1 := ordAt_add_ge v (one_ne_zero : (1 : QfFuncField F) ≠ 0) (neg_ne_zero.mpr f.ne_zero)
        (by simpa [sub_eq_add_neg] using h1mf)
      have ho1 : ordAt v (Units.mk0 (1 : QfFuncField F) one_ne_zero) = 0 := ordAt_one v
      have hof : ordAt v (Units.mk0 (-f.val) (neg_ne_zero.mpr f.ne_zero)) = 0 := by
        have : Units.mk0 (-f.val) (neg_ne_zero.mpr f.ne_zero) = -f := by ext; rfl
        rw [this, ordAt_neg, heq]
      have hg' : Units.mk0 ((1 : QfFuncField F) + -f.val) (by simpa [sub_eq_add_neg] using h1mf) = g := by
        ext; simp [g, sub_eq_add_neg]
      rw [ho1, hof, hg'] at h1
      simpa using h1
    rcases eq_or_lt_of_le hg_nn with hg0 | hg_pos
    · exact tameSym_eq_one_of_ord_zero v heq hg0.symm
    · have hord_ng : 0 < ordAt v (-g) := by rw [ordAt_neg]; exact hg_pos
      obtain ⟨hsum, _, hnr⟩ := normRes_add_of_ord_pos v (f := 1) (g := -g) (ordAt_one v) hord_ng
      have hf_eq : (1 : (QfFuncField F)ˣ).val + (-g).val = f.val := by
        change 1 + -(1 - f.val) = f.val; ring
      rw [hf_eq, Units.val_one, normRes_one] at hnr
      simp only [tameSym, heq, zero_mul, zpow_zero, one_pow, one_mul, neg_zero, mul_one]
      rw [normRes_zpow v heq, hnr, one_zpow]
  · -- Case `ord_v(f) > 0`
    have hord_nf : 0 < ordAt v (-f) := by rw [ordAt_neg]; exact hgt
    obtain ⟨hsum, hord_g, hnr_g⟩ := normRes_add_of_ord_pos v (f := 1) (g := -f) (ordAt_one v) hord_nf
    have hg_eq : g = Units.mk0 ((1 : (QfFuncField F)ˣ).val + (-f).val) hsum := by
      ext; simp [g, sub_eq_add_neg]
    rw [hg_eq]
    simp only [tameSym, hord_g, mul_zero, zpow_zero, one_pow, one_mul]
    rw [normRes_zpow v hord_g, Units.val_mk0, hnr_g, Units.val_one, normRes_one, one_zpow]

/-- Disjointness formula: when `supp(divFuncRaw f)` and `supp(divFuncRaw g)` are disjoint,
`∏ᶠ v, tameSym v f g = evalDiv f (divFuncRaw g) * (evalDiv g (divFuncRaw f))⁻¹`. -/
theorem finprod_tameSym_of_disjoint {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {f g : (QfFuncField F)ˣ}
    (hdisj : Disjoint (divFuncRaw f).support (divFuncRaw g).support) :
    ∏ᶠ v : Place F, tameSym v f g =
      evalDiv f (divFuncRaw g) * (evalDiv g (divFuncRaw f))⁻¹ := by
  have hsupp : Function.mulSupport (fun v : Place F => tameSym v f g) ⊆
      ↑((divFuncRaw g).support ∪ (divFuncRaw f).support) := by
    intro v hv
    rw [Finset.mem_coe, Finset.mem_union]
    by_contra hnot
    rw [not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff,
      divFuncRaw_apply, divFuncRaw_apply] at hnot
    exact hv (tameSym_eq_one_of_ord_zero v hnot.2 hnot.1)
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp, Finset.prod_union hdisj.symm]
  have hG : ∏ v ∈ (divFuncRaw g).support, tameSym v f g = evalDiv f (divFuncRaw g) := by
    unfold evalDiv
    refine Finset.prod_congr rfl fun v hv => ?_
    have hf0 : ordAt v f = 0 := by
      have hnot : v ∉ (divFuncRaw f).support := Finset.disjoint_right.mp hdisj hv
      simpa [divFuncRaw_apply] using Finsupp.notMem_support_iff.mp hnot
    simp only [tameSym, hf0, zero_mul, zpow_zero, one_pow, one_mul, neg_zero, mul_one,
      divFuncRaw_apply]
    exact normRes_zpow v hf0 (ordAt v g)
  have hF : ∏ v ∈ (divFuncRaw f).support, tameSym v f g = (evalDiv g (divFuncRaw f))⁻¹ := by
    unfold evalDiv
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun v hv => ?_
    have hg0 : ordAt v g = 0 := by
      have hnot : v ∉ (divFuncRaw g).support := Finset.disjoint_left.mp hdisj hv
      simpa [divFuncRaw_apply] using Finsupp.notMem_support_iff.mp hnot
    simp only [tameSym, hg0, mul_zero, zpow_zero, one_pow, one_mul, divFuncRaw_apply]
    rw [normRes_zpow v hg0 (-ordAt v f), zpow_neg]
  rw [hG, hF]

/-! ## 3. Projection Formula at Infinity -/

/-- Embedding of units `(RatFunc F)ˣ →* (QfFuncField F)ˣ`. -/
noncomputable def ofRF {F : Type*} [Field F] : (RatFunc F)ˣ →* (QfFuncField F)ˣ :=
  Units.map (algebraMap (RatFunc F) (QfFuncField F)).toMonoidHom

/-- Norm of units `(QfFuncField F)ˣ →* (RatFunc F)ˣ`. -/
noncomputable def normU {F : Type*} [Field F] : (QfFuncField F)ˣ →* (RatFunc F)ˣ :=
  Units.map (qfFuncFieldNorm F)

theorem ordAt_inf_ofRF {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (p : InfPlace) (s : (RatFunc F)ˣ) :
    ordAt (Place.inf p) (ofRF s) = ordRF (PlaceRF.inf F) s := by
  simp only [ordAt, ordRF, ofRF, Units.coe_map]
  change (infEmb F p (AdjoinRoot.of (qfPolyY_ratFunc F) s.val)).order = _
  rw [infEmb_of]

theorem ordRF_inf_normU {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (f : (QfFuncField F)ˣ) :
    ordRF (PlaceRF.inf F) (normU f) =
      ordAt (Place.inf .P0) f + ordAt (Place.inf .P1) f + ordAt (Place.inf .P2) f := by
  simp only [ordRF, ordAt, normU, Units.coe_map]
  rw [infEmb_norm]
  have hne : ∀ p : InfPlace, infEmb F p f.val ≠ 0 :=
    fun p h => f.ne_zero (infEmb_injective F p (by rwa [map_zero]))
  rw [HahnSeries.order_mul (mul_ne_zero (hne .P0) (hne .P1)) (hne .P2),
    HahnSeries.order_mul (hne .P0) (hne .P1)]

/-- **Projection formula at `∞`**: the product of tame symbols at `P0, P1, P2` equals the
`RatFunc` tame symbol of `(N f, s)` at `∞`. -/
theorem prod_tameSym_inf_ofRF {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f : (QfFuncField F)ˣ) (s : (RatFunc F)ˣ) :
    tameSym (Place.inf .P0) f (ofRF s) * tameSym (Place.inf .P1) f (ofRF s) *
      tameSym (Place.inf .P2) f (ofRF s) =
      tameSymRF (PlaceRF.inf F) (normU f) s := by
  simp only [tameSym, tameSymRF, placeDeg, placeDegRF, pow_one, ordAt_inf_ofRF, ordRF_inf_normU]
  let m := ordRF (PlaceRF.inf F) s
  let n0 := ordAt (Place.inf .P0) f
  let n1 := ordAt (Place.inf .P1) f
  let n2 := ordAt (Place.inf .P2) f
  let h : InfPlace → LaurentSeries F := fun p =>
    infEmb F p (f ^ m * ofRF s ^ (-ordAt (Place.inf p) f)).val
  have hh_ne : ∀ p : InfPlace, h p ≠ 0 := fun p h0 =>
    (f ^ m * ofRF s ^ (-ordAt (Place.inf p) f)).ne_zero (infEmb_injective F p (by rwa [map_zero]))
  have hh_ord : ∀ p : InfPlace, 0 ≤ (h p).order := fun p => by
    change 0 ≤ ordAt (Place.inf p) (f ^ m * ofRF s ^ (-ordAt (Place.inf p) f))
    rw [ordAt_mul, ordAt_zpow, ordAt_zpow, ordAt_inf_ofRF]; linarith
  have hh_nn : ∀ p : InfPlace, ∀ k < 0, (h p).coeff k = 0 :=
    fun p => laurent_coeff_lt_zero_of_order_nonneg (hh_ne p) (hh_ord p)
  have hprod_nn : ∀ k < 0, (h .P0 * h .P1).coeff k = 0 := by
    have h01_ne : h .P0 * h .P1 ≠ 0 := mul_ne_zero (hh_ne .P0) (hh_ne .P1)
    have h01_ord : 0 ≤ (h .P0 * h .P1).order := by
      rw [HahnSeries.order_mul (hh_ne .P0) (hh_ne .P1)]
      exact add_nonneg (hh_ord .P0) (hh_ord .P1)
    exact laurent_coeff_lt_zero_of_order_nonneg h01_ne h01_ord
  have hprod_coeff : (h .P0).coeff 0 * (h .P1).coeff 0 * (h .P2).coeff 0 =
      (h .P0 * h .P1 * h .P2).coeff 0 := by
    rw [laurent_coeff_zero_mul hprod_nn (hh_nn .P2), laurent_coeff_zero_mul (hh_nn .P0) (hh_nn .P1)]
  have hprod_eq : h .P0 * h .P1 * h .P2 =
      ratFuncToLaurent F (normU f ^ m * s ^ (-(n0 + n1 + n2))).val := by
    have hval : ∀ p : InfPlace, h p =
        (infEmb F p f.val) ^ m * (ratFuncToLaurent F s.val) ^ (-ordAt (Place.inf p) f) := by
      intro p
      simp only [h, Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀]
      congr 2
      change infEmb F p (AdjoinRoot.of (qfPolyY_ratFunc F) s.val) = _
      exact infEmb_of F p s.val
    rw [hval .P0, hval .P1, hval .P2, Units.val_mul, Units.val_zpow_eq_zpow_val,
      Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, map_zpow₀]
    change _ = (ratFuncToLaurent F (qfFuncFieldNorm F f.val)) ^ m *
      (ratFuncToLaurent F s.val) ^ (-(n0 + n1 + n2))
    rw [infEmb_norm, mul_zpow, mul_zpow]
    have hs_ne : ratFuncToLaurent F s.val ≠ 0 :=
      fun h0 => s.ne_zero ((ratFuncToLaurent F).injective (by rwa [map_zero]))
    have hneg : -(n0 + n1 + n2) = -n0 + -n1 + -n2 := by ring
    rw [hneg, zpow_add₀ hs_ne, zpow_add₀ hs_ne]
    ring
  have hsign : (-1 : F) ^ (n0 * m) * (-1 : F) ^ (n1 * m) * (-1 : F) ^ (n2 * m) =
      (-1 : F) ^ ((n0 + n1 + n2) * m) := by
    have h1 : (n0 + n1 + n2) * m = n0 * m + n1 * m + n2 * m := by ring
    rw [h1, zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]
  change (-1 : F) ^ (n0 * m) * (h .P0).coeff 0 * ((-1 : F) ^ (n1 * m) * (h .P1).coeff 0) *
      ((-1 : F) ^ (n2 * m) * (h .P2).coeff 0) =
      (-1 : F) ^ ((n0 + n1 + n2) * m) *
        (ratFuncToLaurent F (normU f ^ m * s ^ (-(n0 + n1 + n2))).val).coeff 0
  rw [← hprod_eq, ← hprod_coeff, ← hsign]
  ring

/-! ## 4. Finite-Place Fiber Infrastructure Over `p : HeightOneSpectrum (Polynomial F)` -/

/-- Comap of any nonzero ideal of `QfAffRing F` to `Polynomial F` is nonzero. -/
theorem under_poly_ne_bot_of_ne_bot {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {I : Ideal (QfAffRing F)} (hI : I ≠ ⊥) :
    Ideal.under (Polynomial F) I ≠ ⊥ := by
  have : Algebra.IsIntegral (Polynomial F) (QfAffRing F) :=
    Algebra.IsIntegral.of_finite (Polynomial F) (QfAffRing F)
  obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  exact Ideal.under_ne_bot_of_algebraic_mem hx_ne hx_mem
    (Algebra.IsIntegral.isIntegral (R := Polynomial F) x).isAlgebraic

/-- Every quotient `QfAffRing F ⧸ I` by a nonzero ideal `I ≠ ⊥` is finite-dimensional over `F`. -/
theorem qfAffRing_quot_finite_of_ne_bot {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (I : Ideal (QfAffRing F)) (hI : I ≠ ⊥) :
    Module.Finite F (QfAffRing F ⧸ I) := by
  let qm : QfAffRing F →+* (QfAffRing F ⧸ I) := Ideal.Quotient.mk I
  let pIdeal : Ideal (Polynomial F) := Ideal.under (Polynomial F) I
  have hp_ne : pIdeal ≠ ⊥ := under_poly_ne_bot_of_ne_bot hI
  obtain ⟨pY, hpY_eq⟩ := IsPrincipalIdealRing.principal pIdeal
  have hpY_span : pIdeal = Ideal.span ({pY} : Set (Polynomial F)) := by
    simpa [Submodule.span_singleton_eq_range] using hpY_eq
  have hpY_ne : pY ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_zero] at hpY_span
    exact hp_ne hpY_span
  have hfin_kY : Module.Finite F (Polynomial F ⧸ pIdeal) := by
    rw [hpY_span]
    exact polyQuot_finiteDimensional hpY_ne
  let _ : Algebra (Polynomial F ⧸ pIdeal) (QfAffRing F ⧸ I) :=
    (Ideal.Quotient.lift pIdeal (qm.comp (algebraMap (Polynomial F) (QfAffRing F)))
      fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h).toAlgebra
  have hfin_Q : Module.Finite (Polynomial F ⧸ pIdeal) (QfAffRing F ⧸ I) := by
    let pbA := AdjoinRoot.powerBasis' (qfPolyY_monic F)
    refine Module.Finite.of_fg_top ⟨Finset.image (fun i : Fin pbA.dim => qm (pbA.gen ^ (i : ℕ)))
      Finset.univ, ?_⟩
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    have ha : a = ∑ i : Fin pbA.dim, pbA.basis.repr a i • pbA.basis i :=
      (pbA.basis.sum_repr a).symm
    rw [ha, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [pbA.basis_eq_pow, Algebra.smul_def, map_mul]
    have hsm : qm (algebraMap (Polynomial F) (QfAffRing F) (pbA.basis.repr a i)) *
        qm (pbA.gen ^ (i : ℕ)) =
        (Ideal.Quotient.mk pIdeal (pbA.basis.repr a i)) • qm (pbA.gen ^ (i : ℕ)) := rfl
    rw [hsm]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have : IsScalarTower F (Polynomial F ⧸ pIdeal) (QfAffRing F ⧸ I) := by
    refine ⟨fun c u z => ?_⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    change qm (algebraMap (Polynomial F) (QfAffRing F) (c • p)) * qm a =
      c • (qm (algebraMap (Polynomial F) (QfAffRing F) p) * qm a)
    rw [Polynomial.smul_eq_C_mul, map_mul, map_mul, mul_assoc]
    change qm (algebraMap F (QfAffRing F) c) * _ = _
    rw [Algebra.smul_def]
    rfl
  exact Module.Finite.trans (Polynomial F ⧸ pIdeal) (QfAffRing F ⧸ I)

/-- Comap of a maximal ideal of `QfAffRing F` to `Polynomial F` is maximal. -/
theorem under_poly_isMaximal {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) :
    (Ideal.under (Polynomial F) w.asIdeal).IsMaximal := by
  have : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
  have hint : (algebraMap (Polynomial F) (QfAffRing F)).IsIntegral :=
    Algebra.isIntegral_def.mp (Algebra.IsIntegral.of_finite (Polynomial F) (QfAffRing F))
  exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap (Polynomial F) (QfAffRing F))
    hint w.asIdeal

/-- Comap of a nonzero prime of `QfAffRing F` to `Polynomial F` is nonzero. -/
theorem under_poly_ne_bot {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) :
    Ideal.under (Polynomial F) w.asIdeal ≠ ⊥ :=
  under_poly_ne_bot_of_ne_bot w.ne_bot

/-- The height-one prime of `Polynomial F` lying under `w : HeightOneSpectrum (QfAffRing F)`. -/
noncomputable def underPoly {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) :
    IsDedekindDomain.HeightOneSpectrum (Polynomial F) where
  asIdeal := Ideal.under (Polynomial F) w.asIdeal
  isPrime := (under_poly_isMaximal w).isPrime
  ne_bot := under_poly_ne_bot w

/-- The ideal `(specGen p) · QfAffRing F`. -/
noncomputable def spanSpecGen {F : Type*} [Field F]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) : Ideal (QfAffRing F) :=
  Ideal.span ({algebraMap (Polynomial F) (QfAffRing F) (specGen p)} : Set (QfAffRing F))

theorem spanSpecGen_ne_bot {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) : spanSpecGen p ≠ ⊥ := by
  apply mt Ideal.span_singleton_eq_bot.mp
  intro h0
  have h1 := congrArg (algebraMap (QfAffRing F) (QfFuncField F)) h0
  rw [map_zero, ← IsScalarTower.algebraMap_apply (Polynomial F) (QfAffRing F) (QfFuncField F),
    IsScalarTower.algebraMap_apply (Polynomial F) (RatFunc F) (QfFuncField F)] at h1
  have h2 : algebraMap (Polynomial F) (RatFunc F) (specGen p) = 0 :=
    (algebraMap (RatFunc F) (QfFuncField F)).injective (by rwa [map_zero])
  exact specGen_ne_zero p (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero]))

/-- Finite set of primes `w` of `QfAffRing F` lying over `p : HeightOneSpectrum (Polynomial F)`. -/
noncomputable def placesOver {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) :
    Finset (IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) :=
  (Ideal.finite_factors (by rw [Ideal.zero_eq_bot]; exact spanSpecGen_ne_bot p)).toFinset

theorem mem_placesOver_iff {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F))
    (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) :
    w ∈ placesOver p ↔ underPoly w = p := by
  rw [placesOver, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Ideal.dvd_iff_le,
    spanSpecGen, Ideal.span_singleton_le_iff_mem]
  constructor
  · intro hmem
    have hle : p.asIdeal ≤ (underPoly w).asIdeal := by
      rw [asIdeal_eq_span_specGen p, Ideal.span_singleton_le_iff_mem]
      exact hmem
    have hmax : p.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime p.ne_bot p.isPrime
    exact IsDedekindDomain.HeightOneSpectrum.ext (hmax.eq_of_le (underPoly w).isPrime.ne_top hle).symm
  · intro heq
    have hmem : specGen p ∈ (underPoly w).asIdeal := by
      rw [heq, asIdeal_eq_span_specGen p]
      exact Ideal.subset_span rfl
    exact hmem

/-- Ramification index `e_w = multiplicity w (spanSpecGen p)`. -/
noncomputable def ramIdx {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F))
    (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) : ℕ :=
  multiplicity w.asIdeal (spanSpecGen p)

/-- Inertia degree `f_w = w.asIdeal.inertiaDeg (Polynomial F)`. -/
noncomputable def inertiaIdx {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) : ℕ :=
  w.asIdeal.inertiaDeg (Polynomial F)

theorem ramIdx_pos {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)}
    {w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)} (hw : w ∈ placesOver p) :
    1 ≤ ramIdx p w := by
  have hdvd : w.asIdeal ∣ spanSpecGen p := by
    rw [placesOver, Set.Finite.mem_toFinset] at hw; exact hw
  have hfin : FiniteMultiplicity w.asIdeal (spanSpecGen p) :=
    FiniteMultiplicity.of_prime_left w.prime (spanSpecGen_ne_bot p)
  exact (hfin.pow_dvd_iff_le_multiplicity).mp (by simpa using hdvd)

theorem ramIdx_eq_zero_of_notMem {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)}
    {w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)} (hw : w ∉ placesOver p) :
    ramIdx p w = 0 := by
  rw [placesOver, Set.Finite.mem_toFinset] at hw
  exact multiplicity_eq_zero_of_not_dvd hw

/-- Factorization `spanSpecGen p = ∏ w ∈ placesOver p, w.asIdeal ^ ramIdx p w`. -/
theorem spanSpecGen_eq_prod {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) :
    spanSpecGen p = ∏ w ∈ placesOver p, w.asIdeal ^ ramIdx p w := by
  conv_lhs => rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity (spanSpecGen_ne_bot p)]
  exact finprod_eq_prod_of_mulSupport_subset
    (f := fun w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F) => w.asIdeal ^ ramIdx p w)
    (fun w hw => by
      rw [Function.mem_mulSupport] at hw
      by_contra hnot
      exact hw (by rw [ramIdx_eq_zero_of_notMem hnot, pow_zero]))

/-- Degree relation `placeDeg (Place.fin w) = placeDegRF (PlaceRF.fin p) * inertiaIdx w`. -/
theorem placeDeg_fin_eq_mul_inertiaIdx {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)}
    {w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)} (hw : w ∈ placesOver p) :
    placeDeg (Place.fin w) = placeDegRF (PlaceRF.fin p) * inertiaIdx w := by
  have hunder : Ideal.under (Polynomial F) w.asIdeal = p.asIdeal :=
    congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal ((mem_placesOver_iff p w).mp hw)
  have hmax : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
  have hp_max : p.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime p.ne_bot p.isPrime
  have : Module.Finite F (Polynomial F ⧸ p.asIdeal) := by
    rw [asIdeal_eq_span_specGen p]; exact polyQuot_finiteDimensional (specGen_ne_zero p)
  have : Module.Finite F (QfAffRing F ⧸ w.asIdeal) := qfAffRing_quot_finite w.asIdeal
  have : w.asIdeal.LiesOver p.asIdeal := ⟨hunder.symm⟩
  have hfin_tower : Module.Finite (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal) :=
    Module.Finite.of_restrictScalars_finite F (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal)
  rw [placeDegRF_fin_eq_finrank p]
  change Module.finrank F (QfAffRing F ⧸ w.asIdeal) =
    Module.finrank F (Polynomial F ⧸ p.asIdeal) * w.asIdeal.inertiaDeg (Polynomial F)
  rw [← Module.finrank_mul_finrank F (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal)]
  congr 1
  exact (Ideal.inertiaDeg_eq_of_isMaximal p.asIdeal w.asIdeal).symm

theorem inertiaIdx_pos {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) : 1 ≤ inertiaIdx w := by
  have hdeg := placeDeg_pos (Place.fin w)
  have heq := placeDeg_fin_eq_mul_inertiaIdx ((mem_placesOver_iff (underPoly w) w).mpr rfl)
  by_contra h0
  have hi0 : inertiaIdx w = 0 := by omega
  rw [hi0, mul_zero] at heq
  omega

/-- Fundamental degree identity `∑ w ∈ placesOver p, ramIdx p w * inertiaIdx w = 3`. -/
theorem sum_ramIdx_mul_inertiaIdx_eq_three {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) :
    ∑ w ∈ placesOver p, ramIdx p w * inertiaIdx w = 3 := by
  have hdeg := degDiv_idealDiv_eq_finrank_relNorm (spanSpecGen_ne_bot p)
  let nVal : Polynomial F := Algebra.intNorm (Polynomial F) (QfAffRing F)
    (algebraMap (Polynomial F) (QfAffRing F) (specGen p))
  have hrel_sp : Ideal.relNorm (Polynomial F) (spanSpecGen p) =
      Ideal.span ({nVal} : Set (Polynomial F)) :=
    Ideal.relNorm_singleton (Polynomial F) (algebraMap (Polynomial F) (QfAffRing F) (specGen p))
  rw [hrel_sp] at hdeg
  have hintN : nVal = (specGen p) ^ 3 := by
    dsimp only [nVal]
    rw [Algebra.intNorm_eq_norm, Algebra.norm_algebraMap]
    let pbA := AdjoinRoot.powerBasis' (qfPolyY_monic F)
    have hdim : Module.finrank (Polynomial F) (QfAffRing F) = 3 := by
      rw [Module.finrank_eq_card_basis pbA.basis, Fintype.card_fin, AdjoinRoot.powerBasis'_dim,
        qfPolyY_natDegree]
    rw [hdim]
  rw [hintN] at hdeg
  have hfin_rhs : Module.finrank F (Polynomial F ⧸ Ideal.span ({(specGen p) ^ 3} : Set (Polynomial F))) =
      3 * (specGen p).natDegree := by
    have hne3 : (specGen p) ^ 3 ≠ 0 := pow_ne_zero 3 (specGen_ne_zero p)
    have := polyQuot_finiteDimensional hne3
    rw [Module.finrank_eq_card_basis (polyQuotBasis _ hne3), Fintype.card_fin,
      Polynomial.natDegree_pow, mul_comm]
  rw [hfin_rhs] at hdeg
  have hlhs : degDiv (idealDiv (spanSpecGen p) (spanSpecGen_ne_bot p)) =
      ∑ w ∈ placesOver p, (placeDeg (Place.fin w) : ℤ) * (ramIdx p w : ℤ) := by
    rw [degDiv_apply]
    have hsupp : (idealDiv (spanSpecGen p) (spanSpecGen_ne_bot p)).support ⊆
        (placesOver p).image Place.fin := by
      intro v hv
      rw [Finsupp.mem_support_iff] at hv
      cases v with
      | inr q => exact absurd (idealDiv_apply_inf (spanSpecGen_ne_bot p) q) hv
      | inl w =>
        rw [Finset.mem_image]
        refine ⟨w, ?_, rfl⟩
        by_contra hnot
        exact hv (by simp [idealDiv_apply_fin, show multiplicity w.asIdeal (spanSpecGen p) = 0 from
          ramIdx_eq_zero_of_notMem hnot])
    rw [Finset.sum_subset hsupp (fun _ _ hv => by rw [Finsupp.notMem_support_iff.mp hv, mul_zero]),
      Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [idealDiv_apply_fin]; rfl
  rw [hlhs] at hdeg
  have hsum_nat : (∑ w ∈ placesOver p, ramIdx p w * inertiaIdx w) * (specGen p).natDegree =
      3 * (specGen p).natDegree := by
    zify
    rw [Nat.cast_mul, Nat.cast_ofNat] at hdeg
    rw [Finset.sum_mul, ← hdeg]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [placeDeg_fin_eq_mul_inertiaIdx hw, placeDegRF, Nat.cast_mul]
    ring
  have hdeg_pos : 0 < (specGen p).natDegree := by
    have hne0 : (specGen p).natDegree ≠ 0 := fun h0 =>
      (specGen_irreducible p).not_isUnit (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc =>
          specGen_ne_zero p (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, Polynomial.C_0])))
    omega
  exact Nat.eq_of_mul_eq_mul_right hdeg_pos hsum_nat

/-- Valuation pullback formula: `ordAt (Place.fin w) (ofRF s) = ramIdx p w * ordRF (PlaceRF.fin p) s`
for `w ∈ placesOver p`. -/
theorem ordAt_fin_ofRF {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)}
    {w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)} (hw : w ∈ placesOver p)
    (s : (RatFunc F)ˣ) :
    ordAt (Place.fin w) (ofRF s) = (ramIdx p w : ℤ) * ordRF (PlaceRF.fin p) s := by
  have hpoly : ∀ (q : Polynomial F) (hq : q ≠ 0),
      let uq : (RatFunc F)ˣ := Units.mk0 (algebraMap (Polynomial F) (RatFunc F) q)
        (fun h => hq (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rw [h, map_zero])))
      ordAt (Place.fin w) (ofRF uq) = (ramIdx p w : ℤ) * ordRF (PlaceRF.fin p) uq := by
    intro q hq uq
    have hfin_p : FiniteMultiplicity p.asIdeal (Ideal.span ({q} : Set (Polynomial F))) :=
      FiniteMultiplicity.of_prime_left p.prime (mt Ideal.span_singleton_eq_bot.mp hq)
    let k := multiplicity p.asIdeal (Ideal.span ({q} : Set (Polynomial F)))
    have hdvd : (specGen p) ^ k ∣ q := by
      have h1 : p.asIdeal ^ k ∣ Ideal.span ({q} : Set (Polynomial F)) :=
        (hfin_p.pow_dvd_iff_le_multiplicity).mpr le_rfl
      rw [asIdeal_eq_span_specGen p, Ideal.span_singleton_pow, Ideal.dvd_iff_le,
        Ideal.span_singleton_le_span_singleton] at h1
      exact h1
    rcases hdvd with ⟨r, hr⟩
    have hr_ne : r ≠ 0 := fun h => hq (by rw [hr, h, mul_zero])
    have hr_notMem : r ∉ p.asIdeal := by
      intro hmem
      have hdvd1 : specGen p ∣ r := by
        rw [asIdeal_eq_span_specGen p, Ideal.mem_span_singleton] at hmem; exact hmem
      have hdvd_k1 : p.asIdeal ^ (k + 1) ∣ Ideal.span ({q} : Set (Polynomial F)) := by
        rw [asIdeal_eq_span_specGen p, Ideal.span_singleton_pow, Ideal.dvd_iff_le,
          Ideal.span_singleton_le_span_singleton, pow_succ, hr]
        exact mul_dvd_mul_left _ hdvd1
      have hle := (hfin_p.pow_dvd_iff_le_multiplicity).mp hdvd_k1
      omega
    have hr_notMem_w : algebraMap (Polynomial F) (QfAffRing F) r ∉ w.asIdeal := by
      intro hmem
      have hunder : r ∈ (underPoly w).asIdeal := hmem
      rw [(mem_placesOver_iff p w).mp hw] at hunder
      exact hr_notMem hunder
    have ha_ne : algebraMap (Polynomial F) (QfAffRing F) q ≠ 0 := fun h =>
      hq (IsFractionRing.injective (Polynomial F) (RatFunc F) (by
        have h1 := congrArg (algebraMap (QfAffRing F) (QfFuncField F)) h
        rw [map_zero, ← IsScalarTower.algebraMap_apply (Polynomial F) (QfAffRing F) (QfFuncField F),
          IsScalarTower.algebraMap_apply (Polynomial F) (RatFunc F) (QfFuncField F)] at h1
        have h2 : algebraMap (Polynomial F) (RatFunc F) q = 0 :=
          (algebraMap (RatFunc F) (QfFuncField F)).injective (by rw [h1, map_zero])
        rw [h2, map_zero]))
    have hof_eq : ofRF uq = Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F)
        (algebraMap (Polynomial F) (QfAffRing F) q))
        (fun h => ha_ne (affToFuncField_injective F (by rwa [map_zero]))) := by
      ext
      change algebraMap (RatFunc F) (QfFuncField F) (algebraMap (Polynomial F) (RatFunc F) q) = _
      rw [← IsScalarTower.algebraMap_apply (Polynomial F) (RatFunc F) (QfFuncField F),
        IsScalarTower.algebraMap_apply (Polynomial F) (QfAffRing F) (QfFuncField F)]
      rfl
    rw [hof_eq, ordAt_fin_algebraMap w ha_ne, ordRF_fin_algebraMap p hq]
    have hI_eq : Ideal.span ({algebraMap (Polynomial F) (QfAffRing F) q} : Set (QfAffRing F)) =
        spanSpecGen p ^ k * Ideal.span ({algebraMap (Polynomial F) (QfAffRing F) r} : Set (QfAffRing F)) := by
      dsimp only [spanSpecGen]
      rw [hr, map_mul, map_pow, Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
    have hfin_I : FiniteMultiplicity w.asIdeal
        (spanSpecGen p ^ k * Ideal.span ({algebraMap (Polynomial F) (QfAffRing F) r} : Set (QfAffRing F))) :=
      FiniteMultiplicity.of_prime_left w.prime (by
        rw [← hI_eq]; exact mt Ideal.span_singleton_eq_bot.mp ha_ne)
    have hmult_r : multiplicity w.asIdeal
        (Ideal.span ({algebraMap (Polynomial F) (QfAffRing F) r} : Set (QfAffRing F))) = 0 :=
      multiplicity_eq_zero_of_not_dvd (by
        rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hr_notMem_w)
    rw [hI_eq, multiplicity_mul w.prime hfin_I, multiplicity_pow w.prime, hmult_r, add_zero,
      Nat.cast_mul, mul_comm]
    rfl
  let un := Units.mk0 (algebraMap (Polynomial F) (RatFunc F) s.val.num)
    (fun h => RatFunc.num_ne_zero s.ne_zero
      (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rw [h, map_zero])))
  let ud := Units.mk0 (algebraMap (Polynomial F) (RatFunc F) s.val.denom)
    (fun h => RatFunc.denom_ne_zero s.val
      (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rw [h, map_zero])))
  have hs_eq : s = un * ud⁻¹ := by
    ext
    change s.val = algebraMap (Polynomial F) (RatFunc F) s.val.num *
      (algebraMap (Polynomial F) (RatFunc F) s.val.denom)⁻¹
    rw [← div_eq_mul_inv]
    exact (RatFunc.num_div_denom s.val).symm
  rw [hs_eq, map_mul, map_inv, ordAt_mul, ordAt_inv, ordRF_mul, ordRF_inv,
    hpoly s.val.num (RatFunc.num_ne_zero s.ne_zero),
    hpoly s.val.denom (RatFunc.denom_ne_zero s.val)]
  ring

section
noncomputable local instance {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] [FaithfulSMul R K] :
    Algebra (FractionRing R) K := FractionRing.liftAlgebra R K
private lemma isSeparable_frac_qfAffRing (F : Type*) [Field F] :
    Algebra.IsSeparable (FractionRing (Polynomial F)) (FractionRing (QfAffRing F)) := by
  let e1 : RatFunc F ≃ₐ[Polynomial F] FractionRing (Polynomial F) :=
    IsLocalization.algEquiv (nonZeroDivisors (Polynomial F)) (RatFunc F) (FractionRing (Polynomial F))
  let e2 : QfFuncField F ≃ₐ[QfAffRing F] FractionRing (QfAffRing F) :=
    IsLocalization.algEquiv (nonZeroDivisors (QfAffRing F)) (QfFuncField F) (FractionRing (QfAffRing F))
  have hcomm : ∀ r : RatFunc F,
      e2 (algebraMap (RatFunc F) (QfFuncField F) r) =
        algebraMap (FractionRing (Polynomial F)) (FractionRing (QfAffRing F)) (e1 r) := by
    intro r
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial F) r
    rw [map_div₀, map_div₀, map_div₀, map_div₀]
    have hstep : ∀ u : Polynomial F,
        e2 (algebraMap (RatFunc F) (QfFuncField F) (algebraMap (Polynomial F) (RatFunc F) u)) =
          algebraMap (FractionRing (Polynomial F)) (FractionRing (QfAffRing F))
            (e1 (algebraMap (Polynomial F) (RatFunc F) u)) := by
      intro u
      rw [e1.commutes, ← IsScalarTower.algebraMap_apply (Polynomial F) (RatFunc F) (QfFuncField F),
        IsScalarTower.algebraMap_apply (Polynomial F) (QfAffRing F) (QfFuncField F),
        e2.commutes, ← IsScalarTower.algebraMap_apply (Polynomial F) (QfAffRing F)
          (FractionRing (QfAffRing F)),
        IsScalarTower.algebraMap_apply (Polynomial F) (FractionRing (Polynomial F))
          (FractionRing (QfAffRing F))]
    rw [hstep p, hstep q]
  constructor
  intro z
  let w : QfFuncField F := e2.symm z
  have hP_sep : (minpoly (RatFunc F) w).Separable := Algebra.IsSeparable.isSeparable (RatFunc F) w
  have hP_root : Polynomial.aeval z ((minpoly (RatFunc F) w).map e1.toRingHom) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap (FractionRing (Polynomial F)) (FractionRing (QfAffRing F))).comp
        e1.toRingHom = e2.toRingHom.comp (algebraMap (RatFunc F) (QfFuncField F)) :=
      RingHom.ext fun r => (hcomm r).symm
    have hzw : e2.toRingHom w = z := e2.apply_symm_apply z
    rw [hcomp, ← hzw, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval (RatFunc F) w,
      map_zero]
  exact hP_sep.map.of_dvd (minpoly.dvd _ z hP_root)

end

/-- `Algebra.intNorm` on `QfAffRing F` agrees with `qfFuncFieldNorm F`. -/
theorem algebraMap_intNorm_eq_norm {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (a : QfAffRing F) :
    algebraMap (Polynomial F) (RatFunc F) (Algebra.intNorm (Polynomial F) (QfAffRing F) a) =
      qfFuncFieldNorm F (algebraMap (QfAffRing F) (QfFuncField F) a) := by
  rw [Algebra.intNorm_eq_norm]
  let pbA := AdjoinRoot.powerBasis' (qfPolyY_monic F)
  let pbK := AdjoinRoot.powerBasis (qfPolyY_ratFunc_monic F).ne_zero
  have hdimA : pbA.dim = 3 := by simp [pbA, qfPolyY_natDegree]
  have hdimK : pbK.dim = 3 := by simp [pbK, qfPolyY_ratFunc_natDegree]
  let bA : Module.Basis (Fin 3) (Polynomial F) (QfAffRing F) := pbA.basis.reindex (finCongr hdimA)
  let bK : Module.Basis (Fin 3) (RatFunc F) (QfFuncField F) := pbK.basis.reindex (finCongr hdimK)
  rw [Algebra.norm_eq_matrix_det bA, qfFuncFieldNorm, Algebra.norm_eq_matrix_det bK, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  have hmap_b : ∀ k : Fin 3, algebraMap (QfAffRing F) (QfFuncField F) (bA k) = bK k := by
    intro k
    have h1 : bA k = (AdjoinRoot.root (qfPolyY F)) ^ (k : ℕ) := by
      simp [bA, pbA, AdjoinRoot.powerBasis'_gen]
    have h2 : bK k = (AdjoinRoot.root (qfPolyY_ratFunc F)) ^ (k : ℕ) := by
      simp [bK, pbK, AdjoinRoot.powerBasis_gen]
    rw [h1, h2, map_pow]
    exact congrArg (· ^ (k : ℕ)) (affToFuncField_root F)
  have hmulA : a * bA j = ∑ k : Fin 3, Algebra.leftMulMatrix bA a k j • bA k := by
    conv_lhs => rw [← bA.sum_repr (a * bA j)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.leftMulMatrix_eq_repr_mul]
  have hmulK : algebraMap (QfAffRing F) (QfFuncField F) a * bK j =
      ∑ k : Fin 3, algebraMap (Polynomial F) (RatFunc F) (Algebra.leftMulMatrix bA a k j) • bK k := by
    rw [← hmap_b j, ← map_mul, hmulA, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hmap_b k]
    congr 1
    exact affToFuncField_of F _
  rw [Algebra.leftMulMatrix_eq_repr_mul bK, hmulK, map_sum, Finset.sum_apply', Finset.sum_eq_single i]
  · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, bK.repr_self, Finsupp.single_eq_same, mul_one]
  · intro l _ hli
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, bK.repr_self,
      Finsupp.single_eq_of_ne hli.symm, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

section
noncomputable local instance {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] [FaithfulSMul R K] :
    Algebra (FractionRing R) K := FractionRing.liftAlgebra R K
/-- Norm valuation formula: `∑ w ∈ placesOver p, inertiaIdx w * ord_w(f) = ord_p(N f)`. -/
theorem sum_inertiaIdx_mul_ordAt_eq_ordRF_norm {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) (f : (QfFuncField F)ˣ) :
    ∑ w ∈ placesOver p, (inertiaIdx w : ℤ) * ordAt (Place.fin w) f =
      ordRF (PlaceRF.fin p) (normU f) := by
  have : Algebra.IsSeparable (FractionRing (Polynomial F)) (FractionRing (QfAffRing F)) :=
    isSeparable_frac_qfAffRing F
  have hAff : ∀ (a : QfAffRing F) (ha : a ≠ 0),
      let ua : (QfFuncField F)ˣ := Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) a)
        (fun h => ha (affToFuncField_injective F (by rwa [map_zero])))
      ∑ w ∈ placesOver p, (inertiaIdx w : ℤ) * ordAt (Place.fin w) ua =
        ordRF (PlaceRF.fin p) (normU ua) := by
    intro a ha ua
    let I := Ideal.span ({a} : Set (QfAffRing F))
    have hI : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha
    have hI0 : I ≠ 0 := by rw [Ideal.zero_eq_bot]; exact hI
    let S := (Ideal.finite_factors hI0).toFinset
    have hprod : ∏ w ∈ S, w.asIdeal ^ multiplicity w.asIdeal I = I := by
      conv_rhs => rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity hI]
      exact (finprod_eq_prod_of_mulSupport_subset
        (f := fun w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F) =>
          w.asIdeal ^ multiplicity w.asIdeal I)
        (fun w hw => by
          rw [Function.mem_mulSupport] at hw
          rw [Finset.mem_coe, Set.Finite.mem_toFinset]
          by_contra hndvd
          exact hw (by rw [multiplicity_eq_zero_of_not_dvd hndvd, pow_zero]))).symm
    have hrel : Ideal.relNorm (Polynomial F) I =
        ∏ w ∈ S, (underPoly w).asIdeal ^ (inertiaIdx w * multiplicity w.asIdeal I) := by
      conv_lhs => rw [← hprod]
      rw [map_prod]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [map_pow]
      have hmax : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
      have hp_max : (underPoly w).asIdeal.IsMaximal := under_poly_isMaximal w
      have : w.asIdeal.LiesOver (underPoly w).asIdeal := ⟨rfl⟩
      rw [Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal (underPoly w).asIdeal, ← pow_mul]
      rfl
    have hN_ne : Algebra.intNorm (Polynomial F) (QfAffRing F) a ≠ 0 := by
      intro h0
      have h1 := algebraMap_intNorm_eq_norm a
      rw [h0, map_zero] at h1
      exact (normU ua).ne_zero h1.symm
    have hnu : normU ua = Units.mk0
        (algebraMap (Polynomial F) (RatFunc F) (Algebra.intNorm (Polynomial F) (QfAffRing F) a))
        (fun h => hN_ne (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rw [h, map_zero]))) := by
      ext; exact (algebraMap_intNorm_eq_norm a).symm
    rw [hnu, ordRF_fin_algebraMap p hN_ne, ← Ideal.relNorm_singleton (R := Polynomial F), hrel]
    have hmult_prod : ∀ (T : Finset (IsDedekindDomain.HeightOneSpectrum (QfAffRing F))),
        multiplicity p.asIdeal (∏ w ∈ T, (underPoly w).asIdeal ^ (inertiaIdx w * multiplicity w.asIdeal I)) =
          ∑ w ∈ T, if underPoly w = p then inertiaIdx w * multiplicity w.asIdeal I else 0 := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, Finset.sum_empty, Ideal.one_eq_top]
        exact multiplicity_eq_zero_of_not_dvd (by
          rw [Ideal.dvd_iff_le]; intro h; exact p.isPrime.ne_top (top_le_iff.mp h))
      | insert w s hw ih =>
        rw [Finset.prod_insert hw, Finset.sum_insert hw]
        have hne_s : ∏ u ∈ s, (underPoly u).asIdeal ^ (inertiaIdx u * multiplicity u.asIdeal I) ≠ ⊥ := by
          rw [← Ideal.zero_eq_bot]
          exact Finset.prod_ne_zero_iff.mpr fun u _ =>
            pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact (underPoly u).ne_bot)
        have hfin_ws : FiniteMultiplicity p.asIdeal
            ((underPoly w).asIdeal ^ (inertiaIdx w * multiplicity w.asIdeal I) *
              ∏ u ∈ s, (underPoly u).asIdeal ^ (inertiaIdx u * multiplicity u.asIdeal I)) :=
          FiniteMultiplicity.of_prime_left p.prime (mul_ne_zero (pow_ne_zero _ (underPoly w).ne_bot) hne_s)
        rw [multiplicity_mul p.prime hfin_ws, ih, multiplicity_pow p.prime]
        congr 1
        by_cases hwp : underPoly w = p
        · simp only [hwp, ↓reduceIte]
          rw [multiplicity_self (FiniteMultiplicity.of_prime_left p.prime p.ne_bot), mul_one]
        · simp only [hwp, ↓reduceIte]
          have hndvd : ¬ p.asIdeal ∣ (underPoly w).asIdeal := by
            rw [Ideal.dvd_iff_le]; intro hle
            have hmax := under_poly_isMaximal w
            exact hwp (IsDedekindDomain.HeightOneSpectrum.ext (hmax.eq_of_le p.isPrime.ne_top hle))
          rw [multiplicity_eq_zero_of_not_dvd hndvd, mul_zero]
    rw [hmult_prod S, Nat.cast_sum]
    have hsum_eq : ∑ w ∈ placesOver p, (inertiaIdx w : ℤ) * ordAt (Place.fin w) ua =
        ∑ w ∈ S, (if underPoly w = p then (inertiaIdx w * multiplicity w.asIdeal I : ℕ) else 0 : ℤ) := by
      let U := placesOver p ∪ S
      have h1 : ∑ w ∈ placesOver p, (inertiaIdx w : ℤ) * ordAt (Place.fin w) ua =
          ∑ w ∈ U, if underPoly w = p then (inertiaIdx w : ℤ) * (multiplicity w.asIdeal I : ℤ) else 0 := by
        rw [← Finset.sum_subset Finset.subset_union_left]
        · refine Finset.sum_congr rfl fun w hw => ?_
          have hwp : underPoly w = p := (mem_placesOver_iff p w).mp hw
          simp only [hwp, ↓reduceIte]
          congr 1
          exact ordAt_fin_algebraMap w ha
        · intro w _ hnot
          have hwp : underPoly w ≠ p := mt (mem_placesOver_iff p w).mpr hnot
          simp only [hwp, ↓reduceIte]
      have h2 : ∑ w ∈ S, (if underPoly w = p then (inertiaIdx w * multiplicity w.asIdeal I : ℕ) else 0 : ℤ) =
          ∑ w ∈ U, if underPoly w = p then (inertiaIdx w : ℤ) * (multiplicity w.asIdeal I : ℤ) else 0 := by
        rw [← Finset.sum_subset Finset.subset_union_right]
        · refine Finset.sum_congr rfl fun w _ => ?_
          split_ifs <;> simp
        · intro w _ hnot
          have h0 : multiplicity w.asIdeal I = 0 := by
            rw [Set.Finite.mem_toFinset] at hnot
            exact multiplicity_eq_zero_of_not_dvd hnot
          simp [h0]
      rw [h1, h2]
    rw [hsum_eq]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := QfAffRing F) f.val
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; rw [map_zero, zero_div] at hab; exact f.ne_zero hab.symm
  let ua := Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) a)
    (fun h => ha0 (affToFuncField_injective F (by rwa [map_zero])))
  let ub := Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) b)
    (fun h => hb0 (affToFuncField_injective F (by rwa [map_zero])))
  have hf_eq : f = ua * ub⁻¹ := by
    ext; change f.val = algebraMap (QfAffRing F) (QfFuncField F) a *
      (algebraMap (QfAffRing F) (QfFuncField F) b)⁻¹
    rw [← div_eq_mul_inv]; exact hab.symm
  rw [hf_eq, map_mul, map_inv, ordRF_mul, ordRF_inv, ← hAff a ha0, ← hAff b hb0,
    ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ordAt_mul, ordAt_inv]; ring

end

/-- Helper: product of pairwise coprime ideals equals their infimum. -/
theorem finset_prod_eq_iInf_of_pairwise_isCoprime {R ι : Type*} [CommRing R]
    (s : Finset ι) (f : ι → Ideal R) (hcop : Set.Pairwise (↑s) (Function.onFun IsCoprime f)) :
    ∏ i ∈ s, f i = ⨅ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.iInf_insert]
    have hcop_s : Set.Pairwise (↑s) (Function.onFun IsCoprime f) :=
      hcop.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    rw [← ih hcop_s]
    have hcop_prod : IsCoprime (f a) (∏ i ∈ s, f i) := by
      have hsub : ∀ t : Finset ι, (∀ i ∈ t, IsCoprime (f a) (f i)) → IsCoprime (f a) (∏ i ∈ t, f i) := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; exact isCoprime_one_right
        | insert b t hb iht =>
          intro h
          rw [Finset.prod_insert hb]
          exact (h b (Finset.mem_insert_self b t)).mul_right
            (iht fun i hi => h i (Finset.mem_insert_of_mem hi))
      exact hsub s fun i hi =>
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    exact Ideal.mul_eq_inf_of_isCoprime hcop_prod

/-- CRT local uniformizer existence: for any `w ∈ placesOver p`, there exists `π ∈ QfAffRing F`
with `ord_w(π) = 1` and `ord_{w'}(π) = 0` for all `w' ∈ placesOver p \ {w}`. -/
theorem exists_local_uniformizer_over {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F))
    {w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)} (hw : w ∈ placesOver p) :
    ∃ (π : QfAffRing F) (hπ : π ≠ 0),
      ordAt (Place.fin w) (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) π)
        (fun h => hπ (affToFuncField_injective F (by rwa [map_zero])))) = 1 ∧
      ∀ w' ∈ placesOver p, w' ≠ w →
        ordAt (Place.fin w') (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) π)
          (fun h => hπ (affToFuncField_injective F (by rwa [map_zero])))) = 0 := by
  obtain ⟨u0, hu0_ne, hu0_ord⟩ := exists_uniformizer_fin w
  let J : ↥(placesOver p) → Ideal (QfAffRing F) := fun v =>
    if v.1 = w then w.asIdeal ^ 2 else v.1.asIdeal
  have hcop : Pairwise (Function.onFun IsCoprime J) := by
    intro v1 v2 hne
    have hne' : v1.1 ≠ v2.1 := fun h => hne (Subtype.ext h)
    have hmax1 : v1.1.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime v1.1.ne_bot v1.1.isPrime
    have hmax2 : v2.1.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime v2.1.ne_bot v2.1.isPrime
    have hcop12 : IsCoprime v1.1.asIdeal v2.1.asIdeal :=
      Ideal.isCoprime_iff_sup_eq.mpr (hmax1.coprime_of_ne hmax2
        (fun h => hne' (IsDedekindDomain.HeightOneSpectrum.ext h)))
    dsimp only [Function.onFun, J]
    by_cases h1 : v1.1 = w
    · have h2 : v2.1 ≠ w := fun h => hne' (h1.trans h.symm)
      simp only [h1, h2, ↓reduceIte]
      rw [← h1]
      simpa using hcop12.pow (m := 2) (n := 1)
    · by_cases h2 : v2.1 = w
      · simp only [h1, h2, ↓reduceIte]
        rw [← h2]
        simpa using hcop12.pow (m := 1) (n := 2)
      · simp only [h1, h2, ↓reduceIte]; exact hcop12
  let e := Ideal.quotientInfRingEquivPiQuotient J hcop
  let target : ∀ v : ↥(placesOver p), QfAffRing F ⧸ J v := fun v =>
    if hv : v.1 = w then Ideal.Quotient.mk (J v) u0 else Ideal.Quotient.mk (J v) 1
  obtain ⟨q, hq⟩ := e.surjective target
  obtain ⟨π, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hπ_w : π - u0 ∈ w.asIdeal ^ 2 := by
    have h0 := congrFun hq ⟨w, hw⟩
    have hJ : J ⟨w, hw⟩ = w.asIdeal ^ 2 := by simp [J]
    have hmk : Ideal.Quotient.mk (J ⟨w, hw⟩) π = Ideal.Quotient.mk (J ⟨w, hw⟩) u0 := by
      change Ideal.Quotient.mk (J ⟨w, hw⟩) π = target ⟨w, hw⟩ at h0
      simpa [target] using h0
    rw [Ideal.Quotient.eq, hJ] at hmk
    exact hmk
  have hπ_in_w : π ∈ w.asIdeal := by
    have hu0_mem : u0 ∈ w.asIdeal := by
      rw [ordAt_fin_algebraMap w hu0_ne] at hu0_ord
      have hfin : FiniteMultiplicity w.asIdeal (Ideal.span ({u0} : Set (QfAffRing F))) :=
        FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp hu0_ne)
      have hdvd : w.asIdeal ^ 1 ∣ Ideal.span ({u0} : Set (QfAffRing F)) :=
        (hfin.pow_dvd_iff_le_multiplicity).mpr (by omega)
      rwa [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hdvd
    have h1 : π - u0 ∈ w.asIdeal := Ideal.pow_le_self (by norm_num) hπ_w
    simpa using Ideal.add_mem w.asIdeal h1 hu0_mem
  have hπ_not2 : π ∉ w.asIdeal ^ 2 := by
    intro h2
    have hu0_2 : u0 ∈ w.asIdeal ^ 2 := by
      have : u0 = π - (π - u0) := by ring
      rw [this]
      exact Ideal.sub_mem _ h2 hπ_w
    rw [ordAt_fin_algebraMap w hu0_ne] at hu0_ord
    have hfin : FiniteMultiplicity w.asIdeal (Ideal.span ({u0} : Set (QfAffRing F))) :=
      FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp hu0_ne)
    have hge2 : 2 ≤ multiplicity w.asIdeal (Ideal.span ({u0} : Set (QfAffRing F))) :=
      (hfin.pow_dvd_iff_le_multiplicity).mp (by rwa [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem])
    omega
  have hπ_ne : π ≠ 0 := by rintro rfl; exact hπ_not2 (Ideal.zero_mem _)
  refine ⟨π, hπ_ne, ?_, ?_⟩
  · rw [ordAt_fin_algebraMap w hπ_ne]
    have hfin : FiniteMultiplicity w.asIdeal (Ideal.span ({π} : Set (QfAffRing F))) :=
      FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp hπ_ne)
    have hge1 : 1 ≤ multiplicity w.asIdeal (Ideal.span ({π} : Set (QfAffRing F))) :=
      (hfin.pow_dvd_iff_le_multiplicity).mp (by rwa [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem])
    have hlt2 : ¬ 2 ≤ multiplicity w.asIdeal (Ideal.span ({π} : Set (QfAffRing F))) := by
      rw [← hfin.pow_dvd_iff_le_multiplicity, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact hπ_not2
    have heq1 : multiplicity w.asIdeal (Ideal.span ({π} : Set (QfAffRing F))) = 1 := by omega
    rw [heq1]; rfl
  · intro w' hw' hne
    rw [ordAt_fin_algebraMap w' hπ_ne]
    have h0 := congrFun hq ⟨w', hw'⟩
    have hJ : J ⟨w', hw'⟩ = w'.asIdeal := by simp [J, hne]
    have hmk : Ideal.Quotient.mk (J ⟨w', hw'⟩) π = Ideal.Quotient.mk (J ⟨w', hw'⟩) 1 := by
      change Ideal.Quotient.mk (J ⟨w', hw'⟩) π = target ⟨w', hw'⟩ at h0
      simpa [target, hne] using h0
    rw [Ideal.Quotient.eq, hJ] at hmk
    have hnot : π ∉ w'.asIdeal := fun hmem =>
      w'.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (by
        have : (1 : QfAffRing F) = π - (π - 1) := by ring
        rw [this]; exact Ideal.sub_mem _ hmem hmk))
    rw [multiplicity_eq_zero_of_not_dvd (by rwa [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem])]; rfl

/-! ## 5. Quotient Powers `QfAffRing F ⧸ w^e` and CRT Decomposition -/

/-- Exactness of `0 → A/w →[· π^k] A/w^(k+1) → A/w^k → 0` for a uniformizer `π` of `w`. -/
theorem quot_pow_exact_aux {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) {π : QfAffRing F} (hπ : π ≠ 0)
    (hπ_ord : ordAt (Place.fin w) (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) π)
      (fun h => hπ (affToFuncField_injective F (by rwa [map_zero])))) = 1)
    (k : ℕ) :
    (∀ x : QfAffRing F, x ∈ w.asIdeal → π ^ k * x ∈ w.asIdeal ^ (k + 1)) ∧
    (∀ x : QfAffRing F, π ^ k * x ∈ w.asIdeal ^ (k + 1) → x ∈ w.asIdeal) ∧
    (∀ y : QfAffRing F, y ∈ w.asIdeal ^ k → ∃ x : QfAffRing F, y - π ^ k * x ∈ w.asIdeal ^ (k + 1)) := by
  have hmult_π : multiplicity w.asIdeal (Ideal.span ({π} : Set (QfAffRing F))) = 1 := by
    rw [ordAt_fin_algebraMap w hπ] at hπ_ord; omega
  have hfin_π : FiniteMultiplicity w.asIdeal (Ideal.span ({π} : Set (QfAffRing F))) :=
    FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp hπ)
  have hπ_mem : π ∈ w.asIdeal := by
    have hdvd : w.asIdeal ^ 1 ∣ Ideal.span ({π} : Set (QfAffRing F)) :=
      (hfin_π.pow_dvd_iff_le_multiplicity).mpr (by omega)
    rwa [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hdvd
  have h1 : ∀ x : QfAffRing F, x ∈ w.asIdeal → π ^ k * x ∈ w.asIdeal ^ (k + 1) := by
    intro x hx
    rw [pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hπ_mem k) hx
  have h2 : ∀ x : QfAffRing F, π ^ k * x ∈ w.asIdeal ^ (k + 1) → x ∈ w.asIdeal := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; exact Ideal.zero_mem _
    · have hne : π ^ k * x ≠ 0 := mul_ne_zero (pow_ne_zero k hπ) hx0
      have hfin_prod : FiniteMultiplicity w.asIdeal (Ideal.span ({π ^ k * x} : Set (QfAffRing F))) :=
        FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp hne)
      have hge : k + 1 ≤ multiplicity w.asIdeal (Ideal.span ({π ^ k * x} : Set (QfAffRing F))) :=
        (hfin_prod.pow_dvd_iff_le_multiplicity).mp (by
          rwa [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem])
      have hspan : Ideal.span ({π ^ k * x} : Set (QfAffRing F)) =
          Ideal.span ({π} : Set (QfAffRing F)) ^ k * Ideal.span ({x} : Set (QfAffRing F)) := by
        rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
      rw [hspan] at hfin_prod hge
      rw [multiplicity_mul w.prime hfin_prod, multiplicity_pow w.prime, hmult_π, mul_one] at hge
      have hfin_x : FiniteMultiplicity w.asIdeal (Ideal.span ({x} : Set (QfAffRing F))) :=
        FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp hx0)
      have hdvd_x : w.asIdeal ^ 1 ∣ Ideal.span ({x} : Set (QfAffRing F)) :=
        (hfin_x.pow_dvd_iff_le_multiplicity).mpr (by omega)
      rwa [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hdvd_x
  have h3 : ∀ y : QfAffRing F, y ∈ w.asIdeal ^ k →
      ∃ x : QfAffRing F, y - π ^ k * x ∈ w.asIdeal ^ (k + 1) := by
    intro y hy
    have hsup : Ideal.span ({π ^ k} : Set (QfAffRing F)) ⊔ w.asIdeal ^ (k + 1) = w.asIdeal ^ k := by
      have hle : Ideal.span ({π ^ k} : Set (QfAffRing F)) ⊔ w.asIdeal ^ (k + 1) ≤ w.asIdeal ^ k :=
        sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow hπ_mem k))
          (Ideal.pow_le_pow_right (Nat.le_succ k))
      have hne_s : Ideal.span ({π ^ k} : Set (QfAffRing F)) ⊔ w.asIdeal ^ (k + 1) ≠ ⊥ := by
        intro hbot
        have hmem : π ^ k ∈ Ideal.span ({π ^ k} : Set (QfAffRing F)) ⊔ w.asIdeal ^ (k + 1) :=
          (le_sup_left : Ideal.span ({π ^ k} : Set (QfAffRing F)) ≤ _) (Ideal.subset_span rfl)
        rw [hbot] at hmem
        exact pow_ne_zero k hπ hmem
      apply idealDiv_injective hne_s (pow_ne_zero k w.ne_bot)
      ext v
      cases v with
      | inr _ => simp [idealDiv_apply_inf]
      | inl u =>
        simp only [idealDiv_apply_fin]
        have hfin_lhs : FiniteMultiplicity u.asIdeal
            (Ideal.span ({π ^ k} : Set (QfAffRing F)) ⊔ w.asIdeal ^ (k + 1)) :=
          FiniteMultiplicity.of_prime_left u.prime hne_s
        have hfin_rhs : FiniteMultiplicity u.asIdeal (w.asIdeal ^ k) :=
          FiniteMultiplicity.of_prime_left u.prime (pow_ne_zero k w.ne_bot)
        have hle_m : multiplicity u.asIdeal (w.asIdeal ^ k) ≤
            multiplicity u.asIdeal (Ideal.span ({π ^ k} : Set (QfAffRing F)) ⊔ w.asIdeal ^ (k + 1)) := by
          apply (hfin_lhs.pow_dvd_iff_le_multiplicity).mp
          exact Ideal.dvd_iff_le.mpr (le_trans hle (Ideal.dvd_iff_le.mp
            ((hfin_rhs.pow_dvd_iff_le_multiplicity).mpr le_rfl)))
        have hge_m : multiplicity u.asIdeal (Ideal.span ({π ^ k} : Set (QfAffRing F)) ⊔ w.asIdeal ^ (k + 1)) ≤
            multiplicity u.asIdeal (w.asIdeal ^ k) := by
          by_cases huw : u = w
          · rcases huw with rfl
            have hmult_wk : multiplicity u.asIdeal (u.asIdeal ^ k) = k := by
              rw [multiplicity_pow u.prime,
                multiplicity_self (FiniteMultiplicity.of_prime_left u.prime u.ne_bot), mul_one]
            rw [hmult_wk]
            by_contra hgt
            have hdvd : u.asIdeal ^ (k + 1) ∣ Ideal.span ({π ^ k} : Set (QfAffRing F)) ⊔ u.asIdeal ^ (k + 1) :=
              (hfin_lhs.pow_dvd_iff_le_multiplicity).mpr (by omega)
            have hmem : π ^ k ∈ u.asIdeal ^ (k + 1) :=
              (Ideal.dvd_iff_le.mp hdvd)
                ((le_sup_left : Ideal.span ({π ^ k} : Set (QfAffRing F)) ≤ _) (Ideal.subset_span rfl))
            have h1' := h2 1 (by simpa using hmem)
            exact u.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1')
          · have hndvd : ¬ u.asIdeal ∣ w.asIdeal := by
              rw [Ideal.dvd_iff_le]; intro hle'
              have hmax : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
              exact huw (IsDedekindDomain.HeightOneSpectrum.ext (hmax.eq_of_le u.isPrime.ne_top hle')).symm
            have h0 : multiplicity u.asIdeal (w.asIdeal ^ (k + 1)) = 0 := by
              rw [multiplicity_pow u.prime, multiplicity_eq_zero_of_not_dvd hndvd, mul_zero]
            have h0' : multiplicity u.asIdeal (Ideal.span ({π ^ k} : Set (QfAffRing F)) ⊔ w.asIdeal ^ (k + 1)) = 0 := by
              apply multiplicity_eq_zero_of_not_dvd
              intro hdvd
              have hdvd' : u.asIdeal ^ 1 ∣ w.asIdeal ^ (k + 1) := by
                rw [pow_one]
                exact Ideal.dvd_iff_le.mpr (le_trans le_sup_right (Ideal.dvd_iff_le.mp hdvd))
              have hfin_k1 : FiniteMultiplicity u.asIdeal (w.asIdeal ^ (k + 1)) :=
                FiniteMultiplicity.of_prime_left u.prime (pow_ne_zero (k + 1) w.ne_bot)
              have hge1 := (hfin_k1.pow_dvd_iff_le_multiplicity).mp hdvd'
              omega
            omega
        exact congrArg Nat.cast (le_antisymm hge_m hle_m)
    rw [← hsup, Submodule.mem_sup] at hy
    rcases hy with ⟨a, ha, b, hb, hab⟩
    rw [Ideal.mem_span_singleton] at ha
    rcases ha with ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    have : y - π ^ k * x = b := by linear_combination -hab
    rw [this]; exact hb
  exact ⟨h1, h2, h3⟩

/-- `Algebra.norm F` on `QfAffRing F ⧸ w.asIdeal ^ e` equals the `e`-th power of `Algebra.norm F`
on `QfAffRing F ⧸ w.asIdeal`. -/
theorem norm_quot_pow_eq_pow {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) (e : ℕ) (a : QfAffRing F) :
    Algebra.norm F (Ideal.Quotient.mk (w.asIdeal ^ e) a) =
      (Algebra.norm F (Ideal.Quotient.mk w.asIdeal a)) ^ e := by
  obtain ⟨π, hπ, hπ_ord⟩ := exists_uniformizer_fin w
  induction e with
  | zero =>
    rw [pow_zero, pow_zero, Ideal.one_eq_top]
    have : Subsingleton (QfAffRing F ⧸ (⊤ : Ideal (QfAffRing F))) :=
      Ideal.Quotient.subsingleton_iff.mpr rfl
    have hfin0 : Module.finrank F (QfAffRing F ⧸ (⊤ : Ideal (QfAffRing F))) = 0 :=
      Module.finrank_zero_of_subsingleton
    have : FiniteDimensional F (QfAffRing F ⧸ (⊤ : Ideal (QfAffRing F))) :=
      qfAffRing_quot_finite_of_ne_bot ⊤ top_ne_bot
    let b0 : Module.Basis (Fin 0) F (QfAffRing F ⧸ (⊤ : Ideal (QfAffRing F))) :=
      (Module.finBasis F _).reindex (finCongr hfin0)
    rw [Algebra.norm_apply, ← LinearMap.det_toMatrix b0]
    exact Matrix.det_isEmpty
  | succ k ih =>
    have := qfAffRing_quot_finite_of_ne_bot w.asIdeal w.ne_bot
    have := qfAffRing_quot_finite_of_ne_bot (w.asIdeal ^ k) (pow_ne_zero k w.ne_bot)
    have := qfAffRing_quot_finite_of_ne_bot (w.asIdeal ^ (k + 1)) (pow_ne_zero (k + 1) w.ne_bot)
    obtain ⟨h1, h2, h3⟩ := quot_pow_exact_aux w hπ hπ_ord k
    have hle : w.asIdeal ^ (k + 1) ≤ w.asIdeal ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
    let πAlg : (QfAffRing F ⧸ w.asIdeal ^ (k + 1)) →ₐ[F] (QfAffRing F ⧸ w.asIdeal ^ k) :=
      Ideal.Quotient.liftₐ (w.asIdeal ^ (k + 1)) (Ideal.Quotient.mkₐ F (w.asIdeal ^ k))
        (fun r hr => by change Ideal.Quotient.mk _ r = 0; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle hr))
    let πMap : (QfAffRing F ⧸ w.asIdeal ^ (k + 1)) →ₗ[F] (QfAffRing F ⧸ w.asIdeal ^ k) :=
      πAlg.toLinearMap
    let iMap : (QfAffRing F ⧸ w.asIdeal) →ₗ[F] (QfAffRing F ⧸ w.asIdeal ^ (k + 1)) :=
      Submodule.liftQ (w.asIdeal.restrictScalars F)
        { toFun := fun r => Ideal.Quotient.mk (w.asIdeal ^ (k + 1)) (π ^ k * r)
          map_add' := fun r1 r2 => by rw [mul_add, map_add]
          map_smul' := fun c r => by
            change Ideal.Quotient.mk _ (π ^ k * (c • r)) = c • Ideal.Quotient.mk _ (π ^ k * r)
            rw [Algebra.smul_def, show π ^ k * (algebraMap F (QfAffRing F) c * r) =
              algebraMap F (QfAffRing F) c * (π ^ k * r) by ring, ← Algebra.smul_def]
            exact map_smul (Ideal.Quotient.mkₐ F _) c (π ^ k * r) }
        (fun r hr => by
          rw [LinearMap.mem_ker]
          change Ideal.Quotient.mk (w.asIdeal ^ (k + 1)) (π ^ k * r) = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (h1 r hr))
    have hi_inj : Function.Injective iMap := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      induction x using Quotient.inductionOn' with
      | h r =>
        change Ideal.Quotient.mk (w.asIdeal ^ (k + 1)) (π ^ k * r) = 0 at hx
        rw [Ideal.Quotient.eq_zero_iff_mem] at hx
        change Ideal.Quotient.mk w.asIdeal r = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (h2 r hx)
    have hπ_surj : Function.Surjective πMap := by
      intro y
      induction y using Quotient.inductionOn' with
      | h r => exact ⟨Ideal.Quotient.mk _ r, rfl⟩
    have hexact : LinearMap.ker πMap = LinearMap.range iMap := by
      ext x
      induction x using Quotient.inductionOn' with
      | h r =>
        simp only [LinearMap.mem_ker, LinearMap.mem_range]
        constructor
        · intro h0
          change Ideal.Quotient.mk (w.asIdeal ^ k) r = 0 at h0
          rw [Ideal.Quotient.eq_zero_iff_mem] at h0
          obtain ⟨u, hu⟩ := h3 r h0
          refine ⟨Ideal.Quotient.mk w.asIdeal u, ?_⟩
          change Ideal.Quotient.mk (w.asIdeal ^ (k + 1)) (π ^ k * u) = Ideal.Quotient.mk _ r
          rw [Ideal.Quotient.eq]
          have : π ^ k * u - r = -(r - π ^ k * u) := by ring
          rw [this]; exact Submodule.neg_mem _ hu
        · rintro ⟨y, hy⟩
          induction y using Quotient.inductionOn' with
          | h u =>
            change Ideal.Quotient.mk (w.asIdeal ^ (k + 1)) (π ^ k * u) = Ideal.Quotient.mk _ r at hy
            have hπeq := congrArg πMap hy
            change Ideal.Quotient.mk (w.asIdeal ^ k) (π ^ k * u) = Ideal.Quotient.mk (w.asIdeal ^ k) r at hπeq
            change Ideal.Quotient.mk (w.asIdeal ^ k) r = 0
            rw [← hπeq, Ideal.Quotient.eq_zero_iff_mem]
            have hπ_mem : π ∈ w.asIdeal := by
              have hfin_π : FiniteMultiplicity w.asIdeal (Ideal.span ({π} : Set (QfAffRing F))) :=
                FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp hπ)
              have hmult_π : multiplicity w.asIdeal (Ideal.span ({π} : Set (QfAffRing F))) = 1 := by
                rw [ordAt_fin_algebraMap w hπ] at hπ_ord; omega
              have hdvd : w.asIdeal ^ 1 ∣ Ideal.span ({π} : Set (QfAffRing F)) :=
                (hfin_π.pow_dvd_iff_le_multiplicity).mpr (by omega)
              rwa [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hdvd
            exact Ideal.mul_mem_right u _ (Ideal.pow_mem_pow hπ_mem k)
    rw [pow_succ (Algebra.norm F (Ideal.Quotient.mk w.asIdeal a)) k,
      mul_comm _ (Algebra.norm F (Ideal.Quotient.mk w.asIdeal a)), ← ih,
      Algebra.norm_apply, Algebra.norm_apply, Algebra.norm_apply]
    exact det_short_exact iMap πMap hi_inj hπ_surj hexact
      (Algebra.lmul F (QfAffRing F ⧸ w.asIdeal ^ (k + 1)) (Ideal.Quotient.mk _ a))
      (Algebra.lmul F (QfAffRing F ⧸ w.asIdeal) (Ideal.Quotient.mk _ a))
      (Algebra.lmul F (QfAffRing F ⧸ w.asIdeal ^ k) (Ideal.Quotient.mk _ a))
      (by
        apply LinearMap.ext; intro x
        induction x using Quotient.inductionOn' with
        | h r =>
          change Ideal.Quotient.mk (w.asIdeal ^ (k + 1)) (a * (π ^ k * r)) =
            Ideal.Quotient.mk (w.asIdeal ^ (k + 1)) (π ^ k * (a * r))
          congr 1; ring)
      (by
        apply LinearMap.ext; intro x
        induction x using Quotient.inductionOn' with
        | h r => rfl)

/-- `k_p`-algebra structure on `QfAffRing F ⧸ I` whenever `spanSpecGen p ≤ I`. -/
noncomputable abbrev quotKpAlgebra {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) (I : Ideal (QfAffRing F))
    (hle : spanSpecGen p ≤ I) :
    Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ I) :=
  RingHom.toAlgebra <|
    Ideal.Quotient.lift p.asIdeal
      ((Ideal.Quotient.mk I).comp (algebraMap (Polynomial F) (QfAffRing F)))
      (fun q hq => by
        rw [asIdeal_eq_span_specGen p, Ideal.mem_span_singleton] at hq
        rcases hq with ⟨r, rfl⟩
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, map_mul]
        exact Ideal.mul_mem_right _ I (hle (Ideal.subset_span rfl)))

theorem quotKpAlgebra_isScalarTower {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) (I : Ideal (QfAffRing F))
    (hle : spanSpecGen p ≤ I) :
    let _ : Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ I) := quotKpAlgebra p I hle
    IsScalarTower F (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ I) := by
  let _ : Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ I) := quotKpAlgebra p I hle
  refine ⟨fun c x y => ?_⟩
  induction x using Quotient.inductionOn' with
  | h q =>
    induction y using Quotient.inductionOn' with
    | h r =>
      have hcq : c • Ideal.Quotient.mk p.asIdeal q = Ideal.Quotient.mk p.asIdeal (Polynomial.C c * q) := by
        rw [← Polynomial.smul_eq_C_mul]
        exact (map_smul (Ideal.Quotient.mkₐ F p.asIdeal) c q).symm
      change (c • Ideal.Quotient.mk p.asIdeal q) • Ideal.Quotient.mk I r =
        c • (Ideal.Quotient.mk p.asIdeal q • Ideal.Quotient.mk I r)
      rw [hcq]
      change Ideal.Quotient.mk I (algebraMap (Polynomial F) (QfAffRing F) (Polynomial.C c * q)) *
          Ideal.Quotient.mk I r =
        c • (Ideal.Quotient.mk I (algebraMap (Polynomial F) (QfAffRing F) q) * Ideal.Quotient.mk I r)
      rw [← map_mul (Ideal.Quotient.mk I), map_mul (algebraMap (Polynomial F) (QfAffRing F)), mul_assoc]
      have hC : algebraMap (Polynomial F) (QfAffRing F) (Polynomial.C c) =
          algebraMap F (QfAffRing F) c := rfl
      rw [hC, ← Algebra.smul_def]
      exact map_smul (Ideal.Quotient.mkₐ F I) c _

/-- Characteristic polynomial of left multiplication on `QfAffRing F ⧸ w^e` over `k_p` (when
`e ≤ ramIdx p w`) equals the `e`-th power of the characteristic polynomial on `QfAffRing F ⧸ w`. -/
theorem charpoly_quot_pow_eq_pow {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F))
    {w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)} (hw : w ∈ placesOver p)
    (e : ℕ) (he : e ≤ ramIdx p w) (a : QfAffRing F) :
    let hle_e : spanSpecGen p ≤ w.asIdeal ^ e := by
      have hfin : FiniteMultiplicity w.asIdeal (spanSpecGen p) :=
        FiniteMultiplicity.of_prime_left w.prime (spanSpecGen_ne_bot p)
      exact Ideal.dvd_iff_le.mp ((hfin.pow_dvd_iff_le_multiplicity).mpr he)
    let hle_1 : spanSpecGen p ≤ w.asIdeal := by
      have hfin : FiniteMultiplicity w.asIdeal (spanSpecGen p) :=
        FiniteMultiplicity.of_prime_left w.prime (spanSpecGen_ne_bot p)
      have := (hfin.pow_dvd_iff_le_multiplicity).mpr (ramIdx_pos hw)
      rwa [pow_one, Ideal.dvd_iff_le] at this
    let _ : Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal ^ e) :=
      quotKpAlgebra p (w.asIdeal ^ e) hle_e
    let _ : Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal) :=
      quotKpAlgebra p w.asIdeal hle_1
    have : FiniteDimensional (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal ^ e) := by
      have := quotKpAlgebra_isScalarTower p (w.asIdeal ^ e) hle_e
      have : Module.Finite F (QfAffRing F ⧸ w.asIdeal ^ e) :=
        qfAffRing_quot_finite_of_ne_bot (w.asIdeal ^ e) (pow_ne_zero e w.ne_bot)
      exact Module.Finite.of_restrictScalars_finite F (Polynomial F ⧸ p.asIdeal) _
    have : FiniteDimensional (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal) := by
      have := quotKpAlgebra_isScalarTower p w.asIdeal hle_1
      have : Module.Finite F (QfAffRing F ⧸ w.asIdeal) :=
        qfAffRing_quot_finite_of_ne_bot w.asIdeal w.ne_bot
      exact Module.Finite.of_restrictScalars_finite F (Polynomial F ⧸ p.asIdeal) _
    (Algebra.lmul (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal ^ e)
      (Ideal.Quotient.mk (w.asIdeal ^ e) a)).charpoly =
      ((Algebra.lmul (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal)
        (Ideal.Quotient.mk w.asIdeal a)).charpoly) ^ e := by
  obtain ⟨π, hπ, hπ_ord⟩ := exists_uniformizer_fin w
  induction e with
  | zero =>
    intro hle_0 hle_1 _ _ _ _
    rw [pow_zero ((Algebra.lmul (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal)
      (Ideal.Quotient.mk w.asIdeal a)).charpoly)]
    have htop : w.asIdeal ^ 0 = ⊤ := by rw [pow_zero, Ideal.one_eq_top]
    have : Subsingleton (QfAffRing F ⧸ w.asIdeal ^ 0) :=
      Ideal.Quotient.subsingleton_iff.mpr htop
    have hfin0 : Module.finrank (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal ^ 0) = 0 :=
      Module.finrank_zero_of_subsingleton
    let b0 : Module.Basis (Fin 0) (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal ^ 0) :=
      (Module.finBasis (Polynomial F ⧸ p.asIdeal) _).reindex (finCongr hfin0)
    rw [← LinearMap.charpoly_toMatrix _ b0]
    exact Matrix.charpoly_isEmpty
  | succ k ih =>
    intro hle_k1 hle_1 _ _ _ _
    have hle_k : spanSpecGen p ≤ w.asIdeal ^ k :=
      le_trans hle_k1 (Ideal.pow_le_pow_right (Nat.le_succ k))
    let _ : Algebra (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal ^ k) :=
      quotKpAlgebra p (w.asIdeal ^ k) hle_k
    have : FiniteDimensional (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal ^ k) := by
      have := quotKpAlgebra_isScalarTower p (w.asIdeal ^ k) hle_k
      have : Module.Finite F (QfAffRing F ⧸ w.asIdeal ^ k) :=
        qfAffRing_quot_finite_of_ne_bot _ (pow_ne_zero k w.ne_bot)
      exact Module.Finite.of_restrictScalars_finite F (Polynomial F ⧸ p.asIdeal) _
    obtain ⟨h1, h2, h3⟩ := quot_pow_exact_aux w hπ hπ_ord k
    have hle_wk : w.asIdeal ^ (k + 1) ≤ w.asIdeal ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
    let πMap : (QfAffRing F ⧸ w.asIdeal ^ (k + 1)) →ₗ[Polynomial F ⧸ p.asIdeal]
        (QfAffRing F ⧸ w.asIdeal ^ k) :=
      { toFun := Ideal.Quotient.factor hle_wk
        map_add' := (Ideal.Quotient.factor hle_wk).map_add
        map_smul' := fun c x => by
          induction c using Quotient.inductionOn' with
          | h q =>
            induction x using Quotient.inductionOn' with
            | h r => rfl }
    let iMap : (QfAffRing F ⧸ w.asIdeal) →ₗ[Polynomial F ⧸ p.asIdeal]
        (QfAffRing F ⧸ w.asIdeal ^ (k + 1)) :=
      { toFun := Quotient.lift (fun r => Ideal.Quotient.mk (w.asIdeal ^ (k + 1)) (π ^ k * r))
          (fun r1 r2 hr => by
            have hmem : r1 - r2 ∈ w.asIdeal := (Submodule.quotientRel_def w.asIdeal).mp hr
            change Ideal.Quotient.mk (w.asIdeal ^ (k + 1)) (π ^ k * r1) =
              Ideal.Quotient.mk (w.asIdeal ^ (k + 1)) (π ^ k * r2)
            rw [Ideal.Quotient.eq, ← mul_sub]
            exact h1 (r1 - r2) hmem)
        map_add' := fun x1 x2 => by
          induction x1 using Quotient.inductionOn' with
          | h r1 =>
            induction x2 using Quotient.inductionOn' with
            | h r2 =>
              change Ideal.Quotient.mk _ (π ^ k * (r1 + r2)) =
                Ideal.Quotient.mk _ (π ^ k * r1) + Ideal.Quotient.mk _ (π ^ k * r2)
              rw [mul_add, map_add]
        map_smul' := fun c x => by
          induction c using Quotient.inductionOn' with
          | h q =>
            induction x using Quotient.inductionOn' with
            | h r =>
              change Ideal.Quotient.mk (w.asIdeal ^ (k + 1))
                (π ^ k * (algebraMap (Polynomial F) (QfAffRing F) q * r)) =
                Ideal.Quotient.mk (w.asIdeal ^ (k + 1))
                  (algebraMap (Polynomial F) (QfAffRing F) q * (π ^ k * r))
              congr 1; ring }
    have hi_inj : Function.Injective iMap := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      induction x using Quotient.inductionOn' with
      | h r =>
        change Ideal.Quotient.mk (w.asIdeal ^ (k + 1)) (π ^ k * r) = 0 at hx
        rw [Ideal.Quotient.eq_zero_iff_mem] at hx
        change Ideal.Quotient.mk w.asIdeal r = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (h2 r hx)
    have hπ_surj : Function.Surjective πMap := by
      intro y
      induction y using Quotient.inductionOn' with
      | h r => exact ⟨Ideal.Quotient.mk _ r, rfl⟩
    have hexact : LinearMap.ker πMap = LinearMap.range iMap := by
      ext x
      induction x using Quotient.inductionOn' with
      | h r =>
        simp only [LinearMap.mem_ker, LinearMap.mem_range]
        constructor
        · intro h0
          change Ideal.Quotient.mk (w.asIdeal ^ k) r = 0 at h0
          rw [Ideal.Quotient.eq_zero_iff_mem] at h0
          obtain ⟨u, hu⟩ := h3 r h0
          refine ⟨Ideal.Quotient.mk w.asIdeal u, ?_⟩
          change Ideal.Quotient.mk (w.asIdeal ^ (k + 1)) (π ^ k * u) = Ideal.Quotient.mk _ r
          rw [Ideal.Quotient.eq]
          have : π ^ k * u - r = -(r - π ^ k * u) := by ring
          rw [this]; exact Submodule.neg_mem _ hu
        · rintro ⟨y, hy⟩
          induction y using Quotient.inductionOn' with
          | h u =>
            change Ideal.Quotient.mk (w.asIdeal ^ (k + 1)) (π ^ k * u) = Ideal.Quotient.mk _ r at hy
            have hπeq := congrArg πMap hy
            change Ideal.Quotient.mk (w.asIdeal ^ k) (π ^ k * u) =
              Ideal.Quotient.mk (w.asIdeal ^ k) r at hπeq
            change Ideal.Quotient.mk (w.asIdeal ^ k) r = 0
            rw [← hπeq, Ideal.Quotient.eq_zero_iff_mem]
            have hπ_mem : π ∈ w.asIdeal := by
              have hfin_π : FiniteMultiplicity w.asIdeal (Ideal.span ({π} : Set (QfAffRing F))) :=
                FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp hπ)
              have hmult_π : multiplicity w.asIdeal (Ideal.span ({π} : Set (QfAffRing F))) = 1 := by
                rw [ordAt_fin_algebraMap w hπ] at hπ_ord; omega
              have hdvd : w.asIdeal ^ 1 ∣ Ideal.span ({π} : Set (QfAffRing F)) :=
                (hfin_π.pow_dvd_iff_le_multiplicity).mpr (by omega)
              rwa [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hdvd
            exact Ideal.mul_mem_right u _ (Ideal.pow_mem_pow hπ_mem k)
    have hih := ih (Nat.le_of_succ_le he)
    dsimp only at hih
    rw [pow_succ ((Algebra.lmul (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal)
      (Ideal.Quotient.mk w.asIdeal a)).charpoly) k, mul_comm _ (LinearMap.charpoly _), ← hih]
    exact charpoly_short_exact iMap πMap hi_inj hπ_surj hexact
      (Algebra.lmul (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal ^ (k + 1))
        (Ideal.Quotient.mk _ a))
      (Algebra.lmul (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal)
        (Ideal.Quotient.mk _ a))
      (Algebra.lmul (Polynomial F ⧸ p.asIdeal) (QfAffRing F ⧸ w.asIdeal ^ k)
        (Ideal.Quotient.mk _ a))
      (by
        apply LinearMap.ext; intro x
        induction x using Quotient.inductionOn' with
        | h r =>
          change Ideal.Quotient.mk (w.asIdeal ^ (k + 1)) (a * (π ^ k * r)) =
            Ideal.Quotient.mk (w.asIdeal ^ (k + 1)) (π ^ k * (a * r))
          congr 1; ring)
      (by
        apply LinearMap.ext; intro x
        induction x using Quotient.inductionOn' with
        | h r => rfl)

/-- CRT `F`-algebra isomorphism `QfAffRing F ⧸ spanSpecGen p ≃ₐ[F] Π w : placesOver p, A / w^{e_w}`. -/
noncomputable def quotSpecGenEquivPi {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) :
    (QfAffRing F ⧸ spanSpecGen p) ≃ₐ[F]
      (∀ w : ↥(placesOver p), QfAffRing F ⧸ w.1.asIdeal ^ ramIdx p w.1) := by
  let J : ↥(placesOver p) → Ideal (QfAffRing F) := fun w => w.1.asIdeal ^ ramIdx p w.1
  have hcop : Pairwise (Function.onFun IsCoprime J) := by
    intro w1 w2 hne
    have hne' : w1.1 ≠ w2.1 := fun h => hne (Subtype.ext h)
    have hmax1 : w1.1.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w1.1.ne_bot w1.1.isPrime
    have hmax2 : w2.1.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w2.1.ne_bot w2.1.isPrime
    have hcop12 : IsCoprime w1.1.asIdeal w2.1.asIdeal :=
      Ideal.isCoprime_iff_sup_eq.mpr (hmax1.coprime_of_ne hmax2
        (fun h => hne' (IsDedekindDomain.HeightOneSpectrum.ext h)))
    exact hcop12.pow
  have hinf_eq : spanSpecGen p = ⨅ w : ↥(placesOver p), J w := by
    rw [spanSpecGen_eq_prod p, finset_prod_eq_iInf_of_pairwise_isCoprime]
    · simp only [J, iInf_subtype]
    · intro w1 hw1 w2 hw2 hne
      exact hcop (i := ⟨w1, hw1⟩) (j := ⟨w2, hw2⟩) (fun h => hne (congrArg Subtype.val h))
  let e1 : (QfAffRing F ⧸ spanSpecGen p) ≃+* (QfAffRing F ⧸ ⨅ w : ↥(placesOver p), J w) :=
    Ideal.quotEquivOfEq hinf_eq
  let e2 := Ideal.quotientInfRingEquivPiQuotient J hcop
  let eRing := e1.trans e2
  exact
    { toRingEquiv := eRing
      commutes' := fun c => by
        funext w
        rfl }

theorem quotSpecGenEquivPi_apply {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) (a : QfAffRing F)
    (w : ↥(placesOver p)) :
    quotSpecGenEquivPi p (Ideal.Quotient.mk (spanSpecGen p) a) w =
      Ideal.Quotient.mk (w.1.asIdeal ^ ramIdx p w.1) a := rfl

end Stage2
end BdmtvSplitCartan13
