import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.HeckePoints

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 2: Simple-Root `T₂` Fiber / Norm-Residue Formulas & Cusp Eigenvectors

Builds on `Stage2.HeckePoints` to prove:
1. `T2Place_and_normRes_of_simple_roots`: at ANY point `P = mkPt x0 y0 z0` on `Q_f(F)` where
   `t2Den ≠ 0`, `t2P3 ≠ 0`, and `t2Cubic` splits into three distinct nonzero roots `(z k, y k)`:
   - `T2Place (ptPlace P) = ∑ k : Fin 3, Finsupp.single (ptPlace (Q k)) 1`
   - `normRes (ptPlace P) (t2Norm F g).val = ∏ k : Fin 3, normRes (ptPlace (Q k)) g.val`
2. Irreducibility of `cuspIdeal1 K13.ofOK` and exact cusp eigenvector relations:
   - `T2Div_cuspDiv1_K13 : T2Div (cuspDiv1 Stage3.K13.ofOK) = 3 • cuspDiv2 Stage3.K13.ofOK`
   - `T2Div_cuspDiv2_K13 : T2Div (cuspDiv2 Stage3.K13.ofOK) = 3 • cuspDiv1 Stage3.K13.ofOK`
   - `T2Endo_cuspDiffPic0_K13 : T2Endo (cuspDiffPic0 Stage3.K13.ofOK) = (-3 : ℤ) • cuspDiffPic0 Stage3.K13.ofOK`
   - `pi7Endo_cuspDiffPic0_K13 : pi7Endo (cuspDiffPic0 Stage3.K13.ofOK) = 0`
-/

namespace BdmtvSplitCartan13
namespace Stage2

open scoped Polynomial Classical

/-! ## Section 0: Abstract Commutative-Algebra Helpers (Zero Tower Overhead) -/

/-- Helper: applying a `Fin 3`-indexed sum of `Finsupp`s avoids `Finsupp.coe_finset_sum` lookups. -/
private lemma finsupp_sum_apply_fin3 {α β : Type*} [AddCommMonoid β] (f : Fin 3 → α →₀ β) (i : α) :
    (∑ j : Fin 3, f j) i = ∑ j : Fin 3, f j i := by
  simp [Fin.sum_univ_three]

/-- Any nontrivial `F`-algebra `Q` of `F`-dimension `1` is canonically isomorphic to `F`. -/
private noncomputable def algEquiv_of_finrank_one {F Q : Type*} [Field F] [CommRing Q]
    [Nontrivial Q] [Algebra F Q] (hfin : Module.finrank F Q = 1) : F ≃ₐ[F] Q :=
  AlgEquiv.ofBijective (Algebra.ofId F Q) <| by
    have hinj : Function.Injective (Algebra.ofId F Q).toLinearMap := (algebraMap F Q).injective
    have : Module.Finite F Q := Module.finite_of_finrank_pos (by omega)
    have hsurj : Function.Surjective (Algebra.ofId F Q).toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (Algebra.ofId F Q).toLinearMap) (by rw [Module.finrank_self, hfin])).mp hinj
    exact ⟨hinj, hsurj⟩

/-- Residue homomorphism `S →ₐ[F] F` with kernel `I` whenever `I` is maximal with `finrank F (S ⧸ I) = 1`. -/
private lemma exists_res_algHom {F S : Type*} [Field F] [CommRing S] [Algebra F S]
    (I : Ideal S) (hmax : I.IsMaximal) (hfin : Module.finrank F (S ⧸ I) = 1) :
    ∃ φ : S →ₐ[F] F, RingHom.ker φ.toRingHom = I := by
  have : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hmax.ne_top
  let e := algEquiv_of_finrank_one (F := F) (Q := S ⧸ I) hfin
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ F I), ?_⟩
  ext x
  change e.symm (Ideal.Quotient.mk I x) = 0 ↔ x ∈ I
  rw [map_eq_zero_iff e.symm e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

/-- Abstract CRT + determinant-modulo-maximal-ideal identity for a rank-3 free extension `S / R`
splitting into three distinct degree-1 maximal ideals `W 0, W 1, W 2` over `mR`. -/
private lemma redR_det_eq_prod_of_split {F R S : Type*} [Field F] [CommRing R] [CommRing S]
    [Algebra F R] [Algebra F S] [Algebra R S] [IsScalarTower F R S]
    (mR : Ideal R) (W : Fin 3 → Ideal S)
    (hW_max : ∀ k : Fin 3, (W k).IsMaximal)
    (hW_inj : Function.Injective W)
    (hW_comap : ∀ k : Fin 3, Ideal.comap (algebraMap R S) (W k) = mR)
    (redR : R →ₐ[F] F) (hredR_ker : RingHom.ker redR.toRingHom = mR)
    (φk : Fin 3 → S →ₐ[F] F) (hφk_ker : ∀ k : Fin 3, RingHom.ker (φk k).toRingHom = W k)
    (b : Module.Basis (Fin 3) R S) (a : S) :
    redR (Algebra.leftMulMatrix b a).det = ∏ k : Fin 3, φk k a := by
  let Im : Ideal S := Ideal.map (algebraMap R S) mR
  let Φ : S →ₐ[F] (Fin 3 → F) := AlgHom.pi φk
  have hIm_le : Im ≤ RingHom.ker Φ.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    change Φ (algebraMap R S r) = 0
    funext k
    change φk k (algebraMap R S r) = 0
    rw [← RingHom.mem_ker]; change algebraMap R S r ∈ RingHom.ker (φk k).toRingHom
    rw [hφk_ker k]
    change r ∈ Ideal.comap (algebraMap R S) (W k)
    rwa [hW_comap k]
  have hΦ_surj : Function.Surjective Φ := by
    have he_ex : ∀ k : Fin 3, ∃ ek : S, ∀ j : Fin 3, φk j ek = if j = k then 1 else 0 := by
      intro k
      have hpair : ∀ j : Fin 3, j ≠ k → ∃ x : S, x ∈ W j ∧ x ∉ W k := by
        intro j hjk
        by_contra hall
        push Not at hall
        exact hjk (hW_inj ((hW_max j).eq_of_le (hW_max k).ne_top hall))
      let js : Finset (Fin 3) := Finset.univ.erase k
      have hprod_ex : ∃ u : S, (∀ j ∈ js, u ∈ W j) ∧ u ∉ W k := by
        have hex_f : ∀ j : Fin 3, ∃ x : S, (j ≠ k → x ∈ W j) ∧ x ∉ W k := fun j => by
          by_cases hjk : j = k
          · exact ⟨1, fun h => absurd hjk h, fun h1 => (hW_max k).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)⟩
          · rcases hpair j hjk with ⟨x, hxj, hxk⟩; exact ⟨x, fun _ => hxj, hxk⟩
        choose xf hxf using hex_f
        refine ⟨∏ j ∈ js, xf j, fun j hj => ?_, ?_⟩
        · have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
          rw [← Finset.mul_prod_erase js xf hj]
          exact Ideal.mul_mem_right _ _ ((hxf j).1 hjk)
        · intro hmem
          have hmem' : ∃ j ∈ js, xf j ∈ W k := (hW_max k).isPrime.prod_mem_iff.mp hmem
          rcases hmem' with ⟨j, _, hjW⟩
          exact (hxf j).2 hjW
      rcases hprod_ex with ⟨u, hu_js, hu_k⟩
      have huk_ne : φk k u ≠ 0 := fun h0 => hu_k (by rw [← hφk_ker k]; exact h0)
      refine ⟨algebraMap F S (φk k u)⁻¹ * u, fun j => ?_⟩
      rw [map_mul, AlgHom.commutes]
      by_cases hjk : j = k
      · subst hjk; simp [inv_mul_cancel₀ huk_ne]
      · have hj_mem : j ∈ js := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
        have hj0 : φk j u = 0 := by
          change u ∈ RingHom.ker (φk j).toRingHom; rw [hφk_ker j]; exact hu_js j hj_mem
        simp [hjk, hj0]
    choose ek hek using he_ex
    intro f
    refine ⟨∑ k : Fin 3, algebraMap F S (f k) * ek k, ?_⟩
    funext j
    change φk j (∑ k : Fin 3, algebraMap F S (f k) * ek k) = f j
    rw [map_sum, Finset.sum_eq_single j]
    · rw [map_mul, AlgHom.commutes, hek j j]; simp
    · intro k _ hkj; rw [map_mul, hek k j]; simp [Ne.symm hkj]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have hΦ_alg : ∀ r : R, Φ (algebraMap R S r) = algebraMap F (Fin 3 → F) (redR r) := fun r => by
    have hr_sub : r - algebraMap F R (redR r) ∈ mR := by
      rw [← hredR_ker, RingHom.mem_ker]; change redR (r - algebraMap F R (redR r)) = 0
      rw [map_sub, AlgHom.commutes]; change redR r - redR r = 0; exact sub_self _
    have hker_s : algebraMap R S (r - algebraMap F R (redR r)) ∈ RingHom.ker Φ.toRingHom :=
      hIm_le (Ideal.mem_map_of_mem _ hr_sub)
    rw [RingHom.mem_ker] at hker_s
    change Φ (algebraMap R S (r - algebraMap F R (redR r))) = 0 at hker_s
    rw [map_sub, map_sub, ← IsScalarTower.algebraMap_apply F R S, Φ.commutes] at hker_s
    exact sub_eq_zero.mp hker_s
  let M : Matrix (Fin 3) (Fin 3) R := Algebra.leftMulMatrix b a
  let u : Fin 3 → (Fin 3 → F) := fun j => Φ (b j)
  let f_u : (Fin 3 → F) →ₗ[F] (Fin 3 → F) :=
    { toFun := fun c => ∑ j : Fin 3, c j • u j
      map_add' := fun c1 c2 => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  have hfu_surj : Function.Surjective f_u := by
    intro y
    rcases hΦ_surj y with ⟨x, rfl⟩
    refine ⟨fun j => redR (b.repr x j), ?_⟩
    have hx_eq : x = ∑ j : Fin 3, b.repr x j • b j := (b.sum_repr x).symm
    change ∑ j : Fin 3, redR (b.repr x j) • u j = Φ x
    conv_rhs => rw [hx_eq, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change redR (b.repr x j) • Φ (b j) = Φ (b.repr x j • b j)
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hΦ_alg]
  have hfu_inj : Function.Injective f_u :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f_u) rfl).mpr hfu_surj
  let e_u : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) := LinearEquiv.ofBijective f_u ⟨hfu_inj, hfu_surj⟩
  let eStd := Pi.basisFun F (Fin 3)
  let bu : Module.Basis (Fin 3) F (Fin 3 → F) := eStd.map e_u
  have hbu_apply : ∀ j : Fin 3, bu j = u j := fun j => by
    change ∑ i : Fin 3, (Pi.basisFun F (Fin 3) j i) • u i = u j
    rw [Finset.sum_eq_single j]
    · simp [Pi.basisFun_apply]
    · intro i _ hij; simp [Pi.basisFun_apply, Pi.single_eq_of_ne hij]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have hmat_eq : LinearMap.toMatrix bu bu (LinearMap.mulLeft F (Φ a)) = M.map redR := by
    ext i j
    have hmul_b : a * b j = ∑ i' : Fin 3, M i' j • b i' := by
      simpa only [M, Algebra.leftMulMatrix_eq_repr_mul] using (b.sum_repr (a * b j)).symm
    have hmul_u : Φ a * bu j = ∑ i' : Fin 3, redR (M i' j) • bu i' := by
      rw [hbu_apply j]
      change Φ a * Φ (b j) = _
      rw [← map_mul, hmul_b, map_sum]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [hbu_apply i', Algebra.smul_def, map_mul, hΦ_alg, Algebra.smul_def]
    rw [LinearMap.toMatrix_apply]
    change bu.repr (Φ a * bu j) i = redR (M i j)
    rw [hmul_u, map_sum, finsupp_sum_apply_fin3, Finset.sum_eq_single i]
    · simp [bu.repr_self]
    · intro i' _ hi'; simp [bu.repr_self, hi']
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  change redR.toRingHom M.det = ∏ k : Fin 3, φk k a
  rw [RingHom.map_det redR.toRingHom M]
  change (M.map redR).det = ∏ k : Fin 3, φk k a
  rw [← hmat_eq, LinearMap.det_toMatrix]
  rw [← LinearMap.det_toMatrix eStd]
  have hdiag : LinearMap.toMatrix eStd eStd (LinearMap.mulLeft F (Φ a)) = Matrix.diagonal (Φ a) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    change (Φ a * eStd j) i = if i = j then Φ a i else 0
    simp only [Pi.mul_apply, eStd, Pi.basisFun_apply, Pi.single_apply]
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.det_diagonal]; rfl

/-- Abstract congruence helper for `yT - y_k ∈ W`. -/
private lemma yT_sub_mem_W_abstract {F R S : Type*} [Field F] [CommRing R] [CommRing S]
    [Algebra F R] [Algebra F S] [Algebra R S] [IsScalarTower F R S]
    (mR : Ideal R) (W : Ideal S) (hcomap : Ideal.comap (algebraMap R S) W = mR)
    (zT : S) (d0R d1R d2R : R) (zk yk c0 c1 c2 : F)
    (hzW : zT - algebraMap F S zk ∈ W)
    (hd0 : d0R - algebraMap F R c0 ∈ mR)
    (hd1 : d1R - algebraMap F R c1 ∈ mR)
    (hd2 : d2R - algebraMap F R c2 ∈ mR)
    (hyk : yk = -(c0 + c1 * zk + c2 * zk ^ 2)) :
    -(algebraMap R S d0R + algebraMap R S d1R * zT + algebraMap R S d2R * zT ^ 2) -
      algebraMap F S yk ∈ W := by
  have hmax_le : ∀ r ∈ mR, algebraMap R S r ∈ W := fun r hr => by rwa [← hcomap] at hr
  let mkW : S →+* S ⧸ W := Ideal.Quotient.mk W
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change mkW _ = 0
  have h0 : mkW zT = mkW (algebraMap F S zk) :=
    sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hzW)
  have h1 : mkW (algebraMap R S d0R) = mkW (algebraMap F S c0) :=
    sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (by
      simpa only [map_sub, ← IsScalarTower.algebraMap_apply F R S] using hmax_le _ hd0))
  have h2 : mkW (algebraMap R S d1R) = mkW (algebraMap F S c1) :=
    sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (by
      simpa only [map_sub, ← IsScalarTower.algebraMap_apply F R S] using hmax_le _ hd1))
  have h3 : mkW (algebraMap R S d2R) = mkW (algebraMap F S c2) :=
    sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (by
      simpa only [map_sub, ← IsScalarTower.algebraMap_apply F R S] using hmax_le _ hd2))
  rw [hyk]
  simp only [map_sub, map_neg, map_add, map_mul, map_pow, h0, h1, h2, h3]
  ring

/-- Abstract ring-hom pushforward of cubic / `y`-relation zeros (avoids `AddHomClass` on `t2IntRing`). -/
private lemma map_cubic_zero_ring {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (d e1 e2 e3 z : A) (h : d * z ^ 3 - e1 * z ^ 2 + e2 * z - e3 = 0) :
    f d * f z ^ 3 - f e1 * f z ^ 2 + f e2 * f z - f e3 = 0 := by
  have h1 := congrArg f h
  simp only [map_sub, map_add, map_mul, map_pow, map_zero] at h1
  exact h1

private lemma map_yrel_zero_ring {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (p0 p1 p2 p3 y z : A) (h : p0 + p1 * z + p2 * z ^ 2 + p3 * y = 0) :
    f p0 + f p1 * f z + f p2 * f z ^ 2 + f p3 * f y = 0 := by
  have h1 := congrArg f h
  simp only [map_add, map_mul, map_pow, map_zero] at h1
  exact h1

/-! ## Section 1: General Simple-Root Fiber & Norm-Residue Formulas -/

/-- Helper: when `t2IntRing (ptPlace P)` splits completely into three distinct degree-1 primes
`Wf 0, Wf 1, Wf 2` lying over `ptPlace (Q k)`, `normRes (ptPlace P) (t2Norm F g) = ∏ k, normRes (ptPlace (Q k)) g`. -/
private lemma normRes_t2Norm_of_split_primes {F : Type*} [Field F] [CharZero F]
    (P : QfPoint F) (Q : Fin 3 → QfPoint F)
    (Wf : Fin 3 → IsDedekindDomain.HeightOneSpectrum (t2IntRing (ptPlace P)))
    (hWf_inj : Function.Injective Wf) (hWf_surj : Function.Surjective Wf)
    (hef_one : ∀ k : Fin 3, t2RamIdx (ptPlace P) (Wf k) = 1 ∧ t2InertiaDeg (ptPlace P) (Wf k) = 1)
    (hproj2_eq : ∀ k : Fin 3, t2Proj2Place (ptPlace P) (Wf k) = ptPlace (Q k))
    (g : (QfFuncField F)ˣ) (hg_ord : ∀ k : Fin 3, ordAt (ptPlace (Q k)) g = 0) :
    normRes (ptPlace P) (t2Norm F g).val = ∏ k : Fin 3, normRes (ptPlace (Q k)) g.val := by
  let v := ptPlace P
  let R := placeValRing v
  let S := t2IntRing v
  let mR : Ideal R := IsLocalRing.maximalIdeal R
  have hval_le : ∀ W : IsDedekindDomain.HeightOneSpectrum S,
      W.valuation (T2FuncField F) (t2Proj2 F g.val) ≤ 1 := by
    intro W
    rcases hWf_surj W with ⟨k, rfl⟩
    have hord0 : t2OrdAt v (Wf k) (t2Proj2U F g) = 0 := by
      rw [t2OrdAt_t2Proj2, hproj2_eq k, hg_ord k, mul_zero]
    have hne_v : (Wf k).valuation (T2FuncField F) (t2Proj2 F g.val) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (t2Proj2U F g).ne_zero
    rw [← WithZero.exp_log hne_v, ← WithZero.exp_zero, WithZero.exp_le_exp]
    change -(WithZero.log ((Wf k).valuation (T2FuncField F) (t2Proj2 F g.val))) = 0 at hord0
    omega
  obtain ⟨a, ha⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := S) (K := T2FuncField F) _ hval_le
  have ha_val : a.val = t2Proj2 F g.val := ha
  have hres_ex : ∀ k : Fin 3, ∃ φk : S →ₐ[F] F, RingHom.ker φk.toRingHom = (Wf k).asIdeal := fun k =>
    exists_res_algHom (Wf k).asIdeal
      (Ring.DimensionLEOne.maximalOfPrime (Wf k).ne_bot (Wf k).isPrime)
      (by rw [finrank_t2IntRing_quot, placeDeg_ptPlace, (hef_one k).2, mul_one])
  choose φk hφk using hres_ex
  let ck : Fin 3 → F := fun k => φk k a
  have hck : ∀ k : Fin 3, a - algebraMap F S (ck k) ∈ (Wf k).asIdeal := fun k => by
    rw [← hφk k, RingHom.mem_ker]
    change φk k (a - algebraMap F S (φk k a)) = 0
    rw [map_sub, AlgHom.commutes]; change φk k a - φk k a = 0; exact sub_self _
  have hck_eq : ∀ k : Fin 3, ck k = normRes (ptPlace (Q k)) g.val := by
    intro k
    have hdiff_sub : g.val - algebraMap F (QfFuncField F) (ck k) = 0 ∨
        ∃ h : g.val - algebraMap F (QfFuncField F) (ck k) ≠ 0,
          0 < ordAt (ptPlace (Q k)) (Units.mk0 _ h) := by
      by_cases h0 : g.val - algebraMap F (QfFuncField F) (ck k) = 0
      · exact Or.inl h0
      · right; refine ⟨h0, ?_⟩
        have hmemW : a - algebraMap F S (ck k) ∈ (Wf k).asIdeal := hck k
        have hneW : a - algebraMap F S (ck k) ≠ 0 := by
          intro ha0
          have h1 : t2Proj2 F (g.val - algebraMap F (QfFuncField F) (ck k)) = 0 := by
            rw [map_sub, (t2Proj2 F).commutes, ← ha_val]
            exact congrArg Subtype.val ha0
          exact h0 ((t2Proj2 F).injective (by
            change t2Proj2 F (g.val - algebraMap F (QfFuncField F) (ck k)) = t2Proj2 F 0; rw [h1, map_zero]))
        have hposW : 0 < t2OrdAt v (Wf k) (t2Proj2U F (Units.mk0 _ h0)) := by
          have hu : t2Proj2U F (Units.mk0 _ h0) =
              Units.mk0 (a - algebraMap F S (ck k)).val (fun hz => hneW (Subtype.ext hz)) := by
            ext
            change t2Proj2 F (g.val - algebraMap F (QfFuncField F) (ck k)) = a.val - algebraMap F (T2FuncField F) (ck k)
            rw [map_sub, (t2Proj2 F).commutes, ha_val]
          rw [hu, t2OrdAt_val v (Wf k) hneW]
          have hfin : FiniteMultiplicity (Wf k).asIdeal (Ideal.span ({a - algebraMap F S (ck k)} : Set S)) :=
            FiniteMultiplicity.of_prime_left (Wf k).prime (mt Ideal.span_singleton_eq_bot.mp hneW)
          have hge1 : 1 ≤ multiplicity (Wf k).asIdeal (Ideal.span ({a - algebraMap F S (ck k)} : Set S)) := by
            rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
              Ideal.span_singleton_le_iff_mem]
            exact hmemW
          omega
        rw [t2OrdAt_t2Proj2, hproj2_eq k] at hposW
        have he_pos : (0 : ℤ) < (t2Proj2RamIdx v (Wf k) : ℤ) := Nat.cast_pos.mpr (t2Proj2RamIdx_pos v (Wf k))
        nlinarith
    rcases hdiff_sub with h0 | ⟨hd_ne, hd_pos⟩
    · have hg_eq : g.val = algebraMap F (QfFuncField F) (ck k) := sub_eq_zero.mp h0
      rw [hg_eq, normRes_const, placeDeg_ptPlace, pow_one]
    · have hck_ne : ck k ≠ 0 := by
        intro hck0
        have hu : Units.mk0 (g.val - algebraMap F (QfFuncField F) (ck k)) hd_ne = g :=
          Units.ext (by change g.val - algebraMap F (QfFuncField F) (ck k) = g.val; rw [hck0, map_zero, sub_zero])
        rw [hu, hg_ord k] at hd_pos; omega
      have hckK : algebraMap F (QfFuncField F) (ck k) ≠ 0 :=
        fun h0 => hck_ne ((algebraMap F (QfFuncField F)).injective (by rwa [map_zero]))
      have hord_c : ordAt (ptPlace (Q k)) (Units.mk0 (algebraMap F (QfFuncField F) (ck k)) hckK) = 0 :=
        ordAt_const (ptPlace (Q k)) hck_ne
      obtain ⟨_, _, hres⟩ := normRes_add_of_ord_pos (ptPlace (Q k)) hord_c hd_pos
      dsimp only [Units.val_mk0] at hres
      have hsum : algebraMap F (QfFuncField F) (ck k) + (g.val - algebraMap F (QfFuncField F) (ck k)) = g.val := by
        ring
      rw [hsum, normRes_const, placeDeg_ptPlace, pow_one] at hres
      exact hres.symm
  have hrank3 : Module.finrank R S = 3 := by
    rw [← IsFractionRing.finrank_eq R (QfFuncField F) S (T2FuncField F), finrank_T2FuncField]
  let b0 := Module.Free.chooseBasis R S
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex R S) = 3 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, hrank3]
  let b : Module.Basis (Fin 3) R S := b0.reindex (Fintype.equivFinOfCardEq hcard)
  obtain ⟨redR, hredR_ker⟩ := exists_res_algHom mR inferInstance
    (by rw [finrank_placeValRing_quot, placeDeg_ptPlace])
  have hdet_eq : redR (Algebra.leftMulMatrix b a).det = ∏ k : Fin 3, ck k :=
    redR_det_eq_prod_of_split mR (fun k => (Wf k).asIdeal)
      (fun k => Ring.DimensionLEOne.maximalOfPrime (Wf k).ne_bot (Wf k).isPrime)
      (fun _ _ h => hWf_inj (IsDedekindDomain.HeightOneSpectrum.ext h))
      (fun k => t2Prime_comap_eq_maximalIdeal v (Wf k))
      redR hredR_ker φk hφk b a
  have hM_det : (Algebra.leftMulMatrix b a).det = Algebra.intNorm R S a := by
    let M := Algebra.leftMulMatrix b a
    have h1 : (M.det : R).val = Algebra.norm (QfFuncField F) a.val := by
      let hb_ext : Module.Basis (Fin 3) (QfFuncField F) (T2FuncField F) :=
        b.localizationLocalization (QfFuncField F) (nonZeroDivisors R) (T2FuncField F)
      have hnorm := Algebra.norm_eq_matrix_det hb_ext a.val
      have hmat_ext : Algebra.leftMulMatrix hb_ext a.val = M.map (algebraMap R (QfFuncField F)) := by
        ext i j
        rw [Algebra.leftMulMatrix_eq_repr_mul, Matrix.map_apply]
        have hmul_b : a * b j = ∑ i' : Fin 3, M i' j • b i' := by
          simpa only [M, Algebra.leftMulMatrix_eq_repr_mul] using (b.sum_repr (a * b j)).symm
        have hmul_K : a.val * hb_ext j = ∑ i' : Fin 3, algebraMap R (QfFuncField F) (M i' j) • hb_ext i' := by
          have hval := congrArg Subtype.val hmul_b
          change a.val * (b j).val = (∑ i' : Fin 3, M i' j • b i').val at hval
          rw [Fin.sum_univ_three] at hval ⊢
          have hmapR : ∀ r : R, (algebraMap R S r).val =
              algebraMap (QfFuncField F) (T2FuncField F) (algebraMap R (QfFuncField F) r) := fun _ => rfl
          have hmapS : ∀ s : S, s.val = algebraMap S (T2FuncField F) s := fun _ => rfl
          simpa only [Subalgebra.coe_add, Subalgebra.coe_mul, hmapR, hb_ext,
            Module.Basis.localizationLocalization_apply, Algebra.smul_def, ← hmapS] using hval
        rw [hmul_K, map_sum, finsupp_sum_apply_fin3, Finset.sum_eq_single i]
        · simp [hb_ext.repr_self]
        · intro i' _ hi'; simp [hb_ext.repr_self, hi']
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      rw [hnorm, hmat_ext]
      exact (RingHom.map_det (algebraMap R (QfFuncField F)) M).symm
    exact Subtype.ext (h1.trans (Algebra.algebraMap_intNorm (A := R) (K := QfFuncField F) (L := T2FuncField F) (B := S) a).symm)
  rw [hM_det] at hdet_eq
  let nR : R := Algebra.intNorm R S a
  have hnR_val : nR.val = (t2Norm F g).val := by
    rw [t2Norm_val, ← ha_val]
    exact Algebra.algebraMap_intNorm (A := R) (K := QfFuncField F) (L := T2FuncField F) (B := S) a
  have hsub_mR : nR - algebraMap F R (redR nR) ∈ mR := by
    rw [← hredR_ker, RingHom.mem_ker]; change redR (nR - algebraMap F R (redR nR)) = 0
    rw [map_sub, AlgHom.commutes]; change redR nR - redR nR = 0; exact sub_self _
  have hnormRes_eq : normRes v (t2Norm F g).val = redR nR := by
    rcases (mem_maximalIdeal_placeValRing_iff v _).mp hsub_mR with h0 | ⟨hd_ne, hd_pos⟩
    · have heq : (t2Norm F g).val = algebraMap F (QfFuncField F) (redR nR) := by
        rw [← hnR_val]; exact sub_eq_zero.mp h0
      rw [heq, normRes_const, placeDeg_ptPlace, pow_one]
    · have hprod_ne : redR nR ≠ 0 := by
        rw [hdet_eq]
        refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
        rw [hck_eq k]
        exact normRes_ne_zero (ptPlace (Q k)) (hg_ord k)
      have hrcK : algebraMap F (QfFuncField F) (redR nR) ≠ 0 :=
        fun h0 => hprod_ne ((algebraMap F (QfFuncField F)).injective (by rwa [map_zero]))
      have hord_c : ordAt v (Units.mk0 (algebraMap F (QfFuncField F) (redR nR)) hrcK) = 0 :=
        ordAt_const v hprod_ne
      obtain ⟨_, _, hres⟩ := normRes_add_of_ord_pos v hord_c hd_pos
      dsimp only [Units.val_mk0] at hres
      change normRes v (algebraMap F (QfFuncField F) (redR nR) +
        (nR.val - algebraMap F (QfFuncField F) (redR nR))) = _ at hres
      have hsum : algebraMap F (QfFuncField F) (redR nR) + (nR.val - algebraMap F (QfFuncField F) (redR nR)) =
          (t2Norm F g).val := by rw [hnR_val]; ring
      rw [hsum, normRes_const, placeDeg_ptPlace, pow_one] at hres
      exact hres
  rw [hnormRes_eq, hdet_eq]
  exact Finset.prod_congr rfl fun k _ => hck_eq k

/-- **General Unramified Point-Fiber Formula**:
At ANY point `P = mkPt x0 y0 z0` on `Q_f(F)` with `t2Den x0 y0 z0 ≠ 0`, `t2P3 x0 y0 z0 ≠ 0`,
and three pairwise distinct nonzero roots `z : Fin 3 → F` of `t2Cubic x0 y0 z0` with corresponding
`y : Fin 3 → F` satisfying `t2YRel x0 y0 z0 (y k) (z k) = 0`:
1. `T2Place (ptPlace P) = ∑ k : Fin 3, Finsupp.single (ptPlace (Q k)) 1`, where `Q k = mkAffPt (z k)⁻¹ (y k / z k)`.
2. For EVERY `g : (QfFuncField F)ˣ` regular at all three `Q k` (i.e. `ordAt (ptPlace (Q k)) g = 0`),
   `normRes (ptPlace P) (t2Norm F g).val = ∏ k : Fin 3, normRes (ptPlace (Q k)) g.val`! -/
theorem T2Place_and_normRes_of_simple_roots {F : Type*} [Field F] [CharZero F]
    {x0 y0 z0 : F} (hne : x0 ≠ 0 ∨ y0 ≠ 0 ∨ z0 ≠ 0) (hQ : qfPoly x0 y0 z0 = 0)
    (hden : t2Den x0 y0 z0 ≠ 0) (hp3 : t2P3 x0 y0 z0 ≠ 0)
    (z y : Fin 3 → F) (hz_ne : ∀ k : Fin 3, z k ≠ 0) (hz_inj : Function.Injective z)
    (hV1 : t2Den x0 y0 z0 * (z 0 + z 1 + z 2) = t2E1z x0 y0 z0)
    (hV2 : t2Den x0 y0 z0 * (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) = t2E2z x0 y0 z0)
    (hV3 : t2Den x0 y0 z0 * (z 0 * z 1 * z 2) = t2E3z x0 y0 z0)
    (hY : ∀ k : Fin 3, t2YRel x0 y0 z0 (y k) (z k) = 0) :
    let P := mkPt x0 y0 z0 hne hQ
    let hQk : ∀ k : Fin 3, qfPoly (z k)⁻¹ (y k / z k) 1 = 0 := fun k => by
      have hcub_k : t2Cubic x0 y0 z0 (z k) = 0 := by
        unfold t2Cubic; rw [← hV1, ← hV2, ← hV3]; fin_cases k <;> dsimp <;> ring
      have h1 : qfPoly 1 (y k) (z k) = 0 := t2_incidence_proj hQ hcub_k (hY k) hden hp3
      have h2 := qfPoly_homog (z k)⁻¹ 1 (y k) (z k)
      rw [h1, mul_zero, mul_one, ← div_eq_inv_mul, inv_mul_cancel₀ (hz_ne k)] at h2
      exact h2
    let Q : Fin 3 → QfPoint F := fun k => mkAffPt (z k)⁻¹ (y k / z k) (hQk k)
    T2Place (ptPlace P) = ∑ k : Fin 3, Finsupp.single (ptPlace (Q k)) (1 : ℤ) ∧
    ∀ (g : (QfFuncField F)ˣ), (∀ k : Fin 3, ordAt (ptPlace (Q k)) g = 0) →
      normRes (ptPlace P) (t2Norm F g).val = ∏ k : Fin 3, normRes (ptPlace (Q k)) g.val := by
  intro P hQk Q
  let v := ptPlace P
  let V_W := fun W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v) => t2PrimeDiscVal v W
  obtain ⟨t, ht, s, xR, yR, zR, hxR, hyR, hzR, hxM, hyM, hzM⟩ :=
    exists_local_coords_ptPlace hne hQ
  have hden_t : t2Den (t * x0) (t * y0) (t * z0) ≠ 0 := by
    rw [t2Den_homog]; exact mul_ne_zero (pow_ne_zero 3 ht) hden
  have hp3_t : t2P3 (t * x0) (t * y0) (t * z0) ≠ 0 := by
    rw [t2P3_homog]; exact mul_ne_zero (pow_ne_zero 3 ht) hp3
  have hden_sub := sub_mem_of_poly_eval v hxM hyM hzM (fun a b c => t2Den a b c) (fun f => map_t2Den_hp f)
  have he1_sub := sub_mem_of_poly_eval v hxM hyM hzM (fun a b c => t2E1z a b c) (fun f => map_t2E1z_hp f)
  have he2_sub := sub_mem_of_poly_eval v hxM hyM hzM (fun a b c => t2E2z a b c) (fun f => map_t2E2z_hp f)
  have he3_sub := sub_mem_of_poly_eval v hxM hyM hzM (fun a b c => t2E3z a b c) (fun f => map_t2E3z_hp f)
  have hp0_sub := sub_mem_of_poly_eval v hxM hyM hzM (fun a b c => t2P0 a b c) (fun f => map_t2P0_hp f)
  have hp1_sub := sub_mem_of_poly_eval v hxM hyM hzM (fun a b c => t2P1 a b c) (fun f => map_t2P1_hp f)
  have hp2_sub := sub_mem_of_poly_eval v hxM hyM hzM (fun a b c => t2P2 a b c) (fun f => map_t2P2_hp f)
  have hp3_sub := sub_mem_of_poly_eval v hxM hyM hzM (fun a b c => t2P3 a b c) (fun f => map_t2P3_hp f)
  obtain ⟨_, denInv, hden_mul, hdenInv_sub⟩ := isUnit_of_sub_mem_max v hden_t hden_sub
  obtain ⟨_, p3Inv, hp3_mul, hp3Inv_sub⟩ := isUnit_of_sub_mem_max v hp3_t hp3_sub
  have hden_v : (t2Den xR yR zR).val = t2Den (affXK F) (affYK F) 1 / s.val ^ 3 := by
    rw [show (t2Den xR yR zR).val = t2Den xR.val yR.val zR.val from map_t2Den_hp (placeValRing v).subtype xR yR zR,
      hxR, hyR, hzR, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, t2Den_homog, inv_pow, ← div_eq_inv_mul]
  have he1_v : (t2E1z xR yR zR).val = t2E1z (affXK F) (affYK F) 1 / s.val ^ 3 := by
    rw [show (t2E1z xR yR zR).val = t2E1z xR.val yR.val zR.val from map_t2E1z_hp (placeValRing v).subtype xR yR zR,
      hxR, hyR, hzR, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, t2E1z_homog, inv_pow, ← div_eq_inv_mul]
  have he2_v : (t2E2z xR yR zR).val = t2E2z (affXK F) (affYK F) 1 / s.val ^ 3 := by
    rw [show (t2E2z xR yR zR).val = t2E2z xR.val yR.val zR.val from map_t2E2z_hp (placeValRing v).subtype xR yR zR,
      hxR, hyR, hzR, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, t2E2z_homog, inv_pow, ← div_eq_inv_mul]
  have he3_v : (t2E3z xR yR zR).val = t2E3z (affXK F) (affYK F) 1 / s.val ^ 3 := by
    rw [show (t2E3z xR yR zR).val = t2E3z xR.val yR.val zR.val from map_t2E3z_hp (placeValRing v).subtype xR yR zR,
      hxR, hyR, hzR, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, t2E3z_homog, inv_pow, ← div_eq_inv_mul]
  have hp3_v : (t2P3 xR yR zR).val = t2P3 (affXK F) (affYK F) 1 / s.val ^ 3 := by
    rw [show (t2P3 xR yR zR).val = t2P3 xR.val yR.val zR.val from map_t2P3_hp (placeValRing v).subtype xR yR zR,
      hxR, hyR, hzR, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, t2P3_homog, inv_pow, ← div_eq_inv_mul]
  have hp0_v : (t2P0 xR yR zR).val = t2P0 (affXK F) (affYK F) 1 / s.val ^ 3 := by
    rw [show (t2P0 xR yR zR).val = t2P0 xR.val yR.val zR.val from map_t2P0_hp (placeValRing v).subtype xR yR zR,
      hxR, hyR, hzR, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, t2P0_homog, inv_pow, ← div_eq_inv_mul]
  have hp1_v : (t2P1 xR yR zR).val = t2P1 (affXK F) (affYK F) 1 / s.val ^ 3 := by
    rw [show (t2P1 xR yR zR).val = t2P1 xR.val yR.val zR.val from map_t2P1_hp (placeValRing v).subtype xR yR zR,
      hxR, hyR, hzR, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, t2P1_homog, inv_pow, ← div_eq_inv_mul]
  have hp2_v : (t2P2 xR yR zR).val = t2P2 (affXK F) (affYK F) 1 / s.val ^ 3 := by
    rw [show (t2P2 xR yR zR).val = t2P2 xR.val yR.val zR.val from map_t2P2_hp (placeValRing v).subtype xR yR zR,
      hxR, hyR, hzR, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, t2P2_homog, inv_pow, ← div_eq_inv_mul]
  let c1R : placeValRing v := t2E1z xR yR zR * denInv
  let c2R : placeValRing v := t2E2z xR yR zR * denInv
  let c3R : placeValRing v := t2E3z xR yR zR * denInv
  have hc1_val : c1R.val = t2E1z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1 :=
    ratio_val_deg3 v hden_v he1_v hden_mul
  have hc2_val : c2R.val = t2E2z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1 :=
    ratio_val_deg3 v hden_v he2_v hden_mul
  have hc3_val : c3R.val = t2E3z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1 :=
    ratio_val_deg3 v hden_v he3_v hden_mul
  have hz_int : t2ZRoot F ∈ t2IntRing v :=
    t2ZRoot_mem_t2IntRing_of_coeffs v c1R c2R c3R hc1_val hc2_val hc3_val
  let zT : t2IntRing v := ⟨t2ZRoot F, hz_int⟩
  have hmul_sub : ∀ {a b : placeValRing v} {a0 b0 : F},
      a - algebraMap F (placeValRing v) a0 ∈ IsLocalRing.maximalIdeal (placeValRing v) →
      b - algebraMap F (placeValRing v) b0 ∈ IsLocalRing.maximalIdeal (placeValRing v) →
      a * b - algebraMap F (placeValRing v) (a0 * b0) ∈ IsLocalRing.maximalIdeal (placeValRing v) := by
    intro a b a0 b0 ha hb
    have h1 : a * b - algebraMap F (placeValRing v) (a0 * b0) =
        (a - algebraMap F (placeValRing v) a0) * b +
        algebraMap F (placeValRing v) a0 * (b - algebraMap F (placeValRing v) b0) := by
      rw [map_mul]; ring
    rw [h1]; exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hb)
  have hc1_sub : c1R - algebraMap F (placeValRing v) (z 0 + z 1 + z 2) ∈ IsLocalRing.maximalIdeal (placeValRing v) := by
    have heq : t2E1z (t * x0) (t * y0) (t * z0) * (t2Den (t * x0) (t * y0) (t * z0))⁻¹ = z 0 + z 1 + z 2 := by
      rw [t2E1z_homog, t2Den_homog, ← hV1]; field_simp [pow_ne_zero 3 ht, hden]
    rw [← heq]; exact hmul_sub he1_sub hdenInv_sub
  have hc2_sub : c2R - algebraMap F (placeValRing v) (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) ∈
      IsLocalRing.maximalIdeal (placeValRing v) := by
    have heq : t2E2z (t * x0) (t * y0) (t * z0) * (t2Den (t * x0) (t * y0) (t * z0))⁻¹ =
        z 0 * z 1 + z 0 * z 2 + z 1 * z 2 := by
      rw [t2E2z_homog, t2Den_homog, ← hV2]; field_simp [pow_ne_zero 3 ht, hden]
    rw [← heq]; exact hmul_sub he2_sub hdenInv_sub
  have hc3_sub : c3R - algebraMap F (placeValRing v) (z 0 * z 1 * z 2) ∈ IsLocalRing.maximalIdeal (placeValRing v) := by
    have heq : t2E3z (t * x0) (t * y0) (t * z0) * (t2Den (t * x0) (t * y0) (t * z0))⁻¹ =
        z 0 * z 1 * z 2 := by
      rw [t2E3z_homog, t2Den_homog, ← hV3]; field_simp [pow_ne_zero 3 ht, hden]
    rw [← heq]; exact hmul_sub he3_sub hdenInv_sub
  have hex_W : ∀ k : Fin 3, ∃ W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v),
      zT - algebraMap F (t2IntRing v) (z k) ∈ W.asIdeal := by
    intro k
    let gk : t2IntRing v := zT - algebraMap F (t2IntRing v) (z k)
    have hgk_ne : gk ≠ 0 := by
      intro h0
      have h1 : t2ZRoot F = algebraMap (QfFuncField F) (T2FuncField F) (algebraMap F (QfFuncField F) (z k)) :=
        sub_eq_zero.mp (congrArg Subtype.val h0)
      have h2 := congrArg (fun u => u - algebraMap (QfFuncField F) (T2FuncField F) (algebraMap F (QfFuncField F) (z k))) h1
      rw [sub_self] at h2
      have hn := norm_t2ZRoot_sub (algebraMap F (QfFuncField F) (z k))
      rw [h2, Algebra.norm_zero] at hn
      have hp_root : (t2PolyK F).eval (algebraMap F (QfFuncField F) (z k)) = 0 :=
        neg_eq_zero.mp hn.symm
      exact (t2PolyK_irreducible F).not_isUnit (by
        have hdvd := Polynomial.dvd_iff_isRoot.mpr hp_root
        rcases (t2PolyK_irreducible F).dvd_iff.mp hdvd with hu | hassoc
        · exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by simp)
        · rcases hassoc with ⟨u, hu⟩
          have hd1 := congrArg Polynomial.natDegree hu
          rw [Polynomial.natDegree_mul (t2PolyK_monic F).ne_zero u.ne_zero, t2PolyK_natDegree,
            Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero, Polynomial.natDegree_X_sub_C] at hd1
          omega)
    have hgk_K : gk.val ≠ 0 := fun h0 => hgk_ne (Subtype.ext h0)
    let evR : placeValRing v :=
      -(algebraMap F (placeValRing v) (z k) ^ 3 - c1R * algebraMap F (placeValRing v) (z k) ^ 2 +
        c2R * algebraMap F (placeValRing v) (z k) - c3R)
    have hevR_val : evR.val = Algebra.norm (QfFuncField F) gk.val := by
      have hn := norm_t2ZRoot_sub (algebraMap F (QfFuncField F) (z k))
      have hgk_eq : gk.val = t2ZRoot F - algebraMap (QfFuncField F) (T2FuncField F) (algebraMap F (QfFuncField F) (z k)) := by
        change t2ZRoot F - algebraMap F (T2FuncField F) (z k) = _
        rw [IsScalarTower.algebraMap_apply F (QfFuncField F) (T2FuncField F)]
      rw [hgk_eq, hn]
      have hcoe_ev : evR.val = -(algebraMap F (QfFuncField F) (z k) ^ 3 - c1R.val * algebraMap F (QfFuncField F) (z k) ^ 2 +
          c2R.val * algebraMap F (QfFuncField F) (z k) - c3R.val) := rfl
      rw [hcoe_ev, hc1_val, hc2_val, hc3_val]
      simp only [t2PolyK, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    have hevR_max : evR ∈ IsLocalRing.maximalIdeal (placeValRing v) := by
      have h0 : z k ^ 3 - (z 0 + z 1 + z 2) * z k ^ 2 + (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) * z k -
          z 0 * z 1 * z 2 = 0 := by fin_cases k <;> dsimp <;> ring
      have hrew : evR =
          (c1R - algebraMap F (placeValRing v) (z 0 + z 1 + z 2)) * algebraMap F (placeValRing v) (z k) ^ 2 -
          (c2R - algebraMap F (placeValRing v) (z 0 * z 1 + z 0 * z 2 + z 1 * z 2)) * algebraMap F (placeValRing v) (z k) +
          (c3R - algebraMap F (placeValRing v) (z 0 * z 1 * z 2)) -
          algebraMap F (placeValRing v) (z k ^ 3 - (z 0 + z 1 + z 2) * z k ^ 2 +
            (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) * z k - z 0 * z 1 * z 2) := by
        simp only [evR, map_sub, map_add, map_mul, map_pow]; ring
      rw [hrew, h0, map_zero, sub_zero]
      exact Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hc1_sub)
        (Ideal.mul_mem_right _ _ hc2_sub)) hc3_sub
    have hnorm_pos : 0 < ordAt v (t2NormRaw F (Units.mk0 gk.val hgk_K)) := by
      have hev_ne : evR.val ≠ 0 := by
        rw [hevR_val]; exact mt Algebra.norm_eq_zero_iff.mp hgk_K
      rcases (mem_maximalIdeal_placeValRing_iff v evR).mp hevR_max with h0 | ⟨_, hp⟩
      · exact absurd h0 hev_ne
      · have hu : t2NormRaw F (Units.mk0 gk.val hgk_K) = Units.mk0 evR.val hev_ne :=
          Units.ext hevR_val.symm
        rwa [hu]
    rw [ordAt_norm_eq_sum] at hnorm_pos
    have hex_pos : ∃ W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v),
        0 < (t2InertiaDeg v W : ℤ) * t2OrdAt v W (Units.mk0 gk.val hgk_K) := by
      by_contra hall; push Not at hall
      have hle0 : ∑ W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v),
          (t2InertiaDeg v W : ℤ) * t2OrdAt v W (Units.mk0 gk.val hgk_K) ≤ 0 :=
        Finset.sum_nonpos fun W _ => hall W
      omega
    rcases hex_pos with ⟨W, hW⟩
    have hf_pos : (0 : ℤ) < (t2InertiaDeg v W : ℤ) := Nat.cast_pos.mpr (t2InertiaDeg_pos v W)
    have hord_pos : 0 < t2OrdAt v W (Units.mk0 gk.val hgk_K) := by nlinarith
    rw [t2OrdAt_val v W hgk_ne] at hord_pos
    have hfin : FiniteMultiplicity W.asIdeal (Ideal.span ({gk} : Set (t2IntRing v))) :=
      FiniteMultiplicity.of_prime_left W.prime (mt Ideal.span_singleton_eq_bot.mp hgk_ne)
    have hge1 : 1 ≤ multiplicity W.asIdeal (Ideal.span ({gk} : Set (t2IntRing v))) := by omega
    rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
      Ideal.span_singleton_le_iff_mem] at hge1
    exact ⟨W, hge1⟩
  choose Wf hWf using hex_W
  have hWf_inj : Function.Injective Wf := by
    intro j k hjk
    by_contra hne_jk
    have hj : zT - algebraMap F (t2IntRing v) (z j) ∈ (Wf k).asIdeal := hjk ▸ hWf j
    have hk : zT - algebraMap F (t2IntRing v) (z k) ∈ (Wf k).asIdeal := hWf k
    have hdiff : algebraMap F (t2IntRing v) (z k - z j) ∈ (Wf k).asIdeal := by
      have : algebraMap F (t2IntRing v) (z k - z j) =
          (zT - algebraMap F (t2IntRing v) (z j)) - (zT - algebraMap F (t2IntRing v) (z k)) := by
        rw [map_sub]; ring
      rw [this]; exact Ideal.sub_mem _ hj hk
    have hne_z : z k - z j ≠ 0 := sub_ne_zero.mpr fun h => hne_jk (hz_inj h.symm)
    exact (Wf k).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hdiff
      ((isUnit_iff_ne_zero.mpr hne_z).map (algebraMap F (t2IntRing v))))
  have hWf_surj : Function.Surjective Wf := by
    intro W
    by_contra hnot
    have hnot_img : W ∉ Finset.univ.image Wf := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨k, _, rfl⟩; exact hnot ⟨k, rfl⟩
    have hsum3 := sum_t2RamIdx_mul_t2InertiaDeg v
    have hsub : insert W (Finset.univ.image Wf) ⊆ Finset.univ := Finset.subset_univ _
    have hge4 : 4 ≤ ∑ U : IsDedekindDomain.HeightOneSpectrum (t2IntRing v),
        t2RamIdx v U * t2InertiaDeg v U := by
      calc 4 = ∑ _U ∈ insert W (Finset.univ.image Wf), 1 := by
            rw [Finset.sum_const, Finset.card_insert_of_notMem hnot_img,
              Finset.card_image_of_injective _ hWf_inj, Finset.card_fin]; norm_num
        _ ≤ ∑ U ∈ insert W (Finset.univ.image Wf), t2RamIdx v U * t2InertiaDeg v U :=
            Finset.sum_le_sum fun U _ => Nat.mul_pos (t2RamIdx_pos v U) (t2InertiaDeg_pos v U)
        _ ≤ ∑ U ∈ Finset.univ, t2RamIdx v U * t2InertiaDeg v U :=
            Finset.sum_le_sum_of_subset hsub
    omega
  have hef_one : ∀ k : Fin 3, t2RamIdx v (Wf k) = 1 ∧ t2InertiaDeg v (Wf k) = 1 := by
    have hsum3 := sum_t2RamIdx_mul_t2InertiaDeg v
    have hbij : ∑ k : Fin 3, t2RamIdx v (Wf k) * t2InertiaDeg v (Wf k) =
        ∑ U : IsDedekindDomain.HeightOneSpectrum (t2IntRing v), t2RamIdx v U * t2InertiaDeg v U :=
      Finset.sum_bij (fun k _ => Wf k) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => hWf_inj h) (fun W _ => by rcases hWf_surj W with ⟨k, rfl⟩; exact ⟨k, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hsum3, Fin.sum_univ_three] at hbij
    have h0 := Nat.mul_pos (t2RamIdx_pos v (Wf 0)) (t2InertiaDeg_pos v (Wf 0))
    have h1 := Nat.mul_pos (t2RamIdx_pos v (Wf 1)) (t2InertiaDeg_pos v (Wf 1))
    have h2 := Nat.mul_pos (t2RamIdx_pos v (Wf 2)) (t2InertiaDeg_pos v (Wf 2))
    intro k
    have hprod1 : t2RamIdx v (Wf k) * t2InertiaDeg v (Wf k) = 1 := by fin_cases k <;> dsimp <;> omega
    exact mul_eq_one.mp hprod1
  have hproj2_eq : ∀ k : Fin 3, t2Proj2Place v (Wf k) = ptPlace (Q k) := by
    intro k
    let W := Wf k
    have hW_mem_pos : ∀ a : t2IntRing v, a ∈ W.asIdeal →
        a.val = 0 ∨ ∃ h : a.val ≠ 0, 0 < t2OrdAt v W (Units.mk0 a.val h) := fun a ha => by
      by_cases ha0 : a = 0
      · exact Or.inl (by rw [ha0]; rfl)
      · right; refine ⟨fun h0 => ha0 (Subtype.ext h0), ?_⟩
        rw [t2OrdAt_val v W ha0]
        have hfin : FiniteMultiplicity W.asIdeal (Ideal.span ({a} : Set (t2IntRing v))) :=
          FiniteMultiplicity.of_prime_left W.prime (mt Ideal.span_singleton_eq_bot.mp ha0)
        have hge1 : 1 ≤ multiplicity W.asIdeal (Ideal.span ({a} : Set (t2IntRing v))) := by
          rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
            Ideal.span_singleton_le_iff_mem]
          exact ha
        omega
    let d0R : placeValRing v := t2P0 xR yR zR * p3Inv
    let d1R : placeValRing v := t2P1 xR yR zR * p3Inv
    let d2R : placeValRing v := t2P2 xR yR zR * p3Inv
    have hd0_val : d0R.val = t2P0 (affXK F) (affYK F) 1 / t2P3 (affXK F) (affYK F) 1 :=
      ratio_val_deg3 v hp3_v hp0_v hp3_mul
    have hd1_val : d1R.val = t2P1 (affXK F) (affYK F) 1 / t2P3 (affXK F) (affYK F) 1 :=
      ratio_val_deg3 v hp3_v hp1_v hp3_mul
    have hd2_val : d2R.val = t2P2 (affXK F) (affYK F) 1 / t2P3 (affXK F) (affYK F) 1 :=
      ratio_val_deg3 v hp3_v hp2_v hp3_mul
    let yT : t2IntRing v := -(algebraMap (placeValRing v) (t2IntRing v) d0R +
      algebraMap (placeValRing v) (t2IntRing v) d1R * zT +
      algebraMap (placeValRing v) (t2IntRing v) d2R * zT ^ 2)
    have hyT_val : yT.val = t2YRoot F := by
      change -(t2Proj1 F d0R.val + t2Proj1 F d1R.val * t2ZRoot F + t2Proj1 F d2R.val * t2ZRoot F ^ 2) = t2YRoot F
      rw [hd0_val, hd1_val, hd2_val]
      have hyrel := t2YRel_t2YRoot F; unfold t2YRel at hyrel
      have hp3' : t2Proj1 F (t2P3 (affXK F) (affYK F) 1) ≠ 0 :=
        fun h0 => t2P3K_ne_zero F ((t2Proj1 F).injective (by rwa [map_zero]))
      apply mul_left_cancel₀ hp3'
      simp only [mul_neg, mul_add, ← mul_assoc, ← map_mul]
      rw [mul_div_cancel₀ _ (t2P3K_ne_zero F), mul_div_cancel₀ _ (t2P3K_ne_zero F),
        mul_div_cancel₀ _ (t2P3K_ne_zero F)]
      rw [show t2Proj1 F (t2P0 (affXK F) (affYK F) 1) = t2P0 (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 by
          simpa using map_t2P0_hp (t2Proj1 F).toRingHom (affXK F) (affYK F) 1,
        show t2Proj1 F (t2P1 (affXK F) (affYK F) 1) = t2P1 (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 by
          simpa using map_t2P1_hp (t2Proj1 F).toRingHom (affXK F) (affYK F) 1,
        show t2Proj1 F (t2P2 (affXK F) (affYK F) 1) = t2P2 (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 by
          simpa using map_t2P2_hp (t2Proj1 F).toRingHom (affXK F) (affYK F) 1,
        show t2Proj1 F (t2P3 (affXK F) (affYK F) 1) = t2P3 (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 by
          simpa using map_t2P3_hp (t2Proj1 F).toRingHom (affXK F) (affYK F) 1]
      linear_combination -hyrel
    have hyT_sub : yT - algebraMap F (t2IntRing v) (y k) ∈ W.asIdeal := by
      have hd0 : d0R - algebraMap F (placeValRing v) (t2P0 x0 y0 z0 / t2P3 x0 y0 z0) ∈
          IsLocalRing.maximalIdeal (placeValRing v) := by
        have heq : t2P0 (t * x0) (t * y0) (t * z0) * (t2P3 (t * x0) (t * y0) (t * z0))⁻¹ =
            t2P0 x0 y0 z0 / t2P3 x0 y0 z0 := by
          rw [t2P0_homog, t2P3_homog]; field_simp [pow_ne_zero 3 ht, hp3]
        rw [← heq]; exact hmul_sub hp0_sub hp3Inv_sub
      have hd1 : d1R - algebraMap F (placeValRing v) (t2P1 x0 y0 z0 / t2P3 x0 y0 z0) ∈
          IsLocalRing.maximalIdeal (placeValRing v) := by
        have heq : t2P1 (t * x0) (t * y0) (t * z0) * (t2P3 (t * x0) (t * y0) (t * z0))⁻¹ =
            t2P1 x0 y0 z0 / t2P3 x0 y0 z0 := by
          rw [t2P1_homog, t2P3_homog]; field_simp [pow_ne_zero 3 ht, hp3]
        rw [← heq]; exact hmul_sub hp1_sub hp3Inv_sub
      have hd2 : d2R - algebraMap F (placeValRing v) (t2P2 x0 y0 z0 / t2P3 x0 y0 z0) ∈
          IsLocalRing.maximalIdeal (placeValRing v) := by
        have heq : t2P2 (t * x0) (t * y0) (t * z0) * (t2P3 (t * x0) (t * y0) (t * z0))⁻¹ =
            t2P2 x0 y0 z0 / t2P3 x0 y0 z0 := by
          rw [t2P2_homog, t2P3_homog]; field_simp [pow_ne_zero 3 ht, hp3]
        rw [← heq]; exact hmul_sub hp2_sub hp3Inv_sub
      have hyk_eq : y k = -(t2P0 x0 y0 z0 / t2P3 x0 y0 z0 +
          (t2P1 x0 y0 z0 / t2P3 x0 y0 z0) * z k + (t2P2 x0 y0 z0 / t2P3 x0 y0 z0) * z k ^ 2) := by
        have h := hY k; unfold t2YRel at h
        apply mul_left_cancel₀ hp3
        field_simp [hp3]; linear_combination h
      exact yT_sub_mem_W_abstract (IsLocalRing.maximalIdeal (placeValRing v)) W.asIdeal
        (t2Prime_comap_eq_maximalIdeal v W) zT d0R d1R d2R (z k) (y k) _ _ _ (hWf k) hd0 hd1 hd2 hyk_eq
    have hzT_nmem : zT ∉ W.asIdeal := by
      intro hmem
      have hzk_mem : algebraMap F (t2IntRing v) (z k) ∈ W.asIdeal := by
        have : algebraMap F (t2IntRing v) (z k) = zT - (zT - algebraMap F (t2IntRing v) (z k)) := by ring
        rw [this]; exact Ideal.sub_mem _ hmem (hWf k)
      exact W.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hzk_mem
        ((isUnit_iff_ne_zero.mpr (hz_ne k)).map (algebraMap F (t2IntRing v))))
    have hzT_ord0 : t2OrdAt v W (Units.mk0 (t2ZRoot F) (t2ZRoot_ne_zero F)) = 0 := by
      have hzT0 : zT ≠ 0 := fun h0 => t2ZRoot_ne_zero F (congrArg Subtype.val h0)
      change t2OrdAt v W (Units.mk0 zT.val _) = 0
      rw [t2OrdAt_val v W hzT0]
      have hndvd : ¬ W.asIdeal ∣ Ideal.span ({zT} : Set (t2IntRing v)) := by
        rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hzT_nmem
      rw [multiplicity_eq_zero_of_not_dvd hndvd]; rfl
    refine t2Proj2Place_eq_ptPlace_mkAffPt v W (z k)⁻¹ (y k / z k) (hQk k) ?_ ?_
    · rw [t2Proj2_affXK]
      have hrew : (t2ZRoot F)⁻¹ - algebraMap F (T2FuncField F) (z k)⁻¹ =
          -((t2ZRoot F)⁻¹ * algebraMap F (T2FuncField F) (z k)⁻¹) *
            (zT - algebraMap F (t2IntRing v) (z k)).val := by
        change _ = -((t2ZRoot F)⁻¹ * algebraMap F (T2FuncField F) (z k)⁻¹) *
          (t2ZRoot F - algebraMap F (T2FuncField F) (z k))
        have hc : algebraMap F (T2FuncField F) (z k)⁻¹ * algebraMap F (T2FuncField F) (z k) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ (hz_ne k), map_one]
        have hz1 : (t2ZRoot F)⁻¹ * t2ZRoot F = 1 := inv_mul_cancel₀ (t2ZRoot_ne_zero F)
        calc (t2ZRoot F)⁻¹ - algebraMap F (T2FuncField F) (z k)⁻¹
            = (t2ZRoot F)⁻¹ * 1 - 1 * algebraMap F (T2FuncField F) (z k)⁻¹ := by ring
          _ = (t2ZRoot F)⁻¹ * (algebraMap F (T2FuncField F) (z k)⁻¹ * algebraMap F (T2FuncField F) (z k)) -
                ((t2ZRoot F)⁻¹ * t2ZRoot F) * algebraMap F (T2FuncField F) (z k)⁻¹ := by rw [hc, hz1]
          _ = _ := by ring
      rw [hrew]
      rcases hW_mem_pos _ (hWf k) with h0 | ⟨hd_ne, hd_pos⟩
      · left; rw [h0, mul_zero]
      · right
        have hzk_ne : algebraMap F (T2FuncField F) (z k)⁻¹ ≠ 0 :=
          fun h0 => inv_ne_zero (hz_ne k) ((algebraMap F (T2FuncField F)).injective (by rwa [map_zero]))
        have hfac : -((t2ZRoot F)⁻¹ * algebraMap F (T2FuncField F) (z k)⁻¹) ≠ 0 :=
          neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero (t2ZRoot_ne_zero F)) hzk_ne)
        refine ⟨mul_ne_zero hfac hd_ne, ?_⟩
        have hu : Units.mk0 _ (mul_ne_zero hfac hd_ne) =
            -((Units.mk0 (t2ZRoot F) (t2ZRoot_ne_zero F))⁻¹ * Units.mk0 _ hzk_ne) * Units.mk0 _ hd_ne := by
          ext; simp [Units.val_neg]
        rw [hu, t2OrdAt_mul]
        have hneg : t2OrdAt v W (-((Units.mk0 (t2ZRoot F) (t2ZRoot_ne_zero F))⁻¹ * Units.mk0 _ hzk_ne)) =
            t2OrdAt v W ((Units.mk0 (t2ZRoot F) (t2ZRoot_ne_zero F))⁻¹ * Units.mk0 _ hzk_ne) :=
          (V_W W).val_neg _
        rw [hneg, t2OrdAt_mul, t2OrdAt_inv, hzT_ord0,
          t2OrdAt_algebraMap_base v W _ hzk_ne]; omega
    · rw [t2Proj2_affYK]
      have hrew : t2YRoot F / t2ZRoot F - algebraMap F (T2FuncField F) (y k / z k) =
          ((t2ZRoot F)⁻¹ * algebraMap F (T2FuncField F) (z k)⁻¹) *
            ((yT - algebraMap F (t2IntRing v) (y k)) * algebraMap F (t2IntRing v) (z k) -
             algebraMap F (t2IntRing v) (y k) * (zT - algebraMap F (t2IntRing v) (z k))).val := by
        change _ = ((t2ZRoot F)⁻¹ * algebraMap F (T2FuncField F) (z k)⁻¹) *
          ((yT.val - algebraMap F (T2FuncField F) (y k)) * algebraMap F (T2FuncField F) (z k) -
           algebraMap F (T2FuncField F) (y k) * (t2ZRoot F - algebraMap F (T2FuncField F) (z k)))
        rw [hyT_val, map_div₀]
        have hzk : algebraMap F (T2FuncField F) (z k) ≠ 0 :=
          fun h0 => hz_ne k ((algebraMap F (T2FuncField F)).injective (by rwa [map_zero]))
        have hzk' : algebraMap F (T2FuncField F) (z k)⁻¹ = (algebraMap F (T2FuncField F) (z k))⁻¹ :=
          map_inv₀ (algebraMap F (T2FuncField F)) (z k)
        rw [hzk']
        field_simp [t2ZRoot_ne_zero F, hzk]; ring
      rw [hrew]
      have hmem_num : (yT - algebraMap F (t2IntRing v) (y k)) * algebraMap F (t2IntRing v) (z k) -
          algebraMap F (t2IntRing v) (y k) * (zT - algebraMap F (t2IntRing v) (z k)) ∈ W.asIdeal :=
        Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hyT_sub) (Ideal.mul_mem_left _ _ (hWf k))
      rcases hW_mem_pos _ hmem_num with h0 | ⟨hd_ne, hd_pos⟩
      · left; rw [h0, mul_zero]
      · right
        have hzk_ne : algebraMap F (T2FuncField F) (z k)⁻¹ ≠ 0 :=
          fun h0 => inv_ne_zero (hz_ne k) ((algebraMap F (T2FuncField F)).injective (by rwa [map_zero]))
        have hfac : (t2ZRoot F)⁻¹ * algebraMap F (T2FuncField F) (z k)⁻¹ ≠ 0 :=
          mul_ne_zero (inv_ne_zero (t2ZRoot_ne_zero F)) hzk_ne
        refine ⟨mul_ne_zero hfac hd_ne, ?_⟩
        have hu : Units.mk0 _ (mul_ne_zero hfac hd_ne) =
            ((Units.mk0 (t2ZRoot F) (t2ZRoot_ne_zero F))⁻¹ * Units.mk0 _ hzk_ne) * Units.mk0 _ hd_ne := by
          ext; rfl
        rw [hu, t2OrdAt_mul, t2OrdAt_mul, t2OrdAt_inv, hzT_ord0,
          t2OrdAt_algebraMap_base v W _ hzk_ne]; omega
  refine ⟨?_, fun g hg_ord => normRes_t2Norm_of_split_primes P Q Wf hWf_inj hWf_surj hef_one hproj2_eq g hg_ord⟩
  unfold T2Place
  rw [← Finset.sum_bij (fun k _ => Wf k) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => hWf_inj h)
    (fun W _ => by rcases hWf_surj W with ⟨k, rfl⟩; exact ⟨k, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hdeg_s := t2SwapPair_deg ⟨v, Wf k⟩
  change placeDeg (t2Proj2Place v (Wf k)) * t2InertiaDeg (t2SwapPair ⟨v, Wf k⟩).1 (t2SwapPair ⟨v, Wf k⟩).2 =
    placeDeg v * t2InertiaDeg v (Wf k) at hdeg_s
  rw [hproj2_eq k, placeDeg_ptPlace, placeDeg_ptPlace, (hef_one k).2, one_mul, one_mul] at hdeg_s
  change ((t2InertiaDeg (t2SwapPair ⟨v, Wf k⟩).1 (t2SwapPair ⟨v, Wf k⟩).2 * t2RamIdx v (Wf k) : ℕ) : ℤ) •
    Finsupp.single (t2Proj2Place v (Wf k)) (1 : ℤ) = Finsupp.single (ptPlace (Q k)) (1 : ℤ)
  rw [hdeg_s, (hef_one k).1, hproj2_eq k]
  simp

/-! ## Section 2: Cusp Eigenvectors `T₂(C₁) = 3 C₂`, `T₂(C₂) = 3 C₁`, and `π₇([C₁ - C₂]) = 0` -/

private def cuspYNumCA : CuspAlg := ⟨⟨156, -65⟩, ⟨-25, 11⟩, ⟨-23, 10⟩⟩

private theorem cusp_units_CA :
    cusp13R1CA * (⟨⟨26, -13⟩, ⟨0, 0⟩, ⟨-2, 1⟩⟩ : CuspAlg) = 169 ∧
    cusp13R2CA * (⟨⟨52, 0⟩, ⟨-2, 4⟩, ⟨-3, 1⟩⟩ : CuspAlg) = 169 ∧
    cuspZrCA * (⟨⟨1053, -273⟩, ⟨-7, 27⟩, ⟨-100, 41⟩⟩ : CuspAlg) = 169 ∧
    cuspXrCA * (⟨⟨-1352, 663⟩, ⟨359, -146⟩, ⟨251, -110⟩⟩ : CuspAlg) = 169 ∧
    cuspYNumCA * cuspZrCA = 13 * cuspYrCA ∧
    (CuspAlg.ofOK ⟨-5, -4⟩ * cuspYNumCA ^ 2 + 13 * CuspAlg.ofOK ⟨10, 7⟩ * cuspYNumCA +
      169 * CuspAlg.ofOK ⟨-3, -2⟩) * cuspZrCA = 169 * cuspXrCA ∧
    (cusp13Y1CA ^ 3 + CuspAlg.ofOK ⟨-1, 1⟩ * cusp13Y1CA ^ 2 * cusp13R1CA +
      CuspAlg.ofOK ⟨-5, -5⟩ * cusp13Y1CA * cusp13R1CA ^ 2 + CuspAlg.ofOK ⟨1, 1⟩ * cusp13R1CA ^ 3 = 0) ∧
    (cusp13Y2CA ^ 3 + CuspAlg.ofOK ⟨-1, 1⟩ * cusp13Y2CA ^ 2 * cusp13R2CA +
      CuspAlg.ofOK ⟨-5, -5⟩ * cusp13Y2CA * cusp13R2CA ^ 2 + CuspAlg.ofOK ⟨1, 1⟩ * cusp13R2CA ^ 3 = 0) ∧
    (CuspAlg.ofOK ⟨-9, 4⟩ * cusp13Y1CA ^ 2 + CuspAlg.ofOK ⟨17, -7⟩ * cusp13Y1CA * cusp13R1CA +
      CuspAlg.ofOK ⟨-5, 2⟩ * cusp13R1CA ^ 2 = 13 * cusp13R1CA) ∧
    (CuspAlg.ofOK ⟨-9, 4⟩ * cusp13Y2CA ^ 2 + CuspAlg.ofOK ⟨17, -7⟩ * cusp13Y2CA * cusp13R2CA +
      CuspAlg.ofOK ⟨-5, 2⟩ * cusp13R2CA ^ 2 = 13 * cusp13R2CA) := by
  decide +kernel

/-- Abstract field-level cusp branch lemma: over ANY char-0 field `L` with `φ : K13 →+* L` and a root
`t : L` of `f1Mon`, any solution `(zBar, yBar)` of `t2Cubic Xc Yc Zc zBar = 0` and
`t2YRel Xc Yc Zc yBar zBar = 0` has `zBar ≠ 0` and `(zBar⁻¹, yBar / zBar)` satisfies the `C₂` equations! -/
private lemma cusp_branch_to_C2 {L : Type*} [Field L] [CharZero L]
    (φ : Stage3.K13 →+* L) {t zBar yBar : L}
    (hf1_t : Stage3.f1Mon.eval₂ (φ.comp Stage3.K13.ofOK) t = 0)
    (hcub_zBar : t2Cubic (Stage3.XrPoly.eval₂ (φ.comp Stage3.K13.ofOK) t)
      (Stage3.YrPoly.eval₂ (φ.comp Stage3.K13.ofOK) t)
      (Stage3.ZrPoly.eval₂ (φ.comp Stage3.K13.ofOK) t) zBar = 0)
    (hyrel_bar : t2YRel (Stage3.XrPoly.eval₂ (φ.comp Stage3.K13.ofOK) t)
      (Stage3.YrPoly.eval₂ (φ.comp Stage3.K13.ofOK) t)
      (Stage3.ZrPoly.eval₂ (φ.comp Stage3.K13.ofOK) t) yBar zBar = 0) :
    zBar ≠ 0 ∧
    (cuspPy.map (Stage3.K13.ofOK.comp Stage3.OK13.conj.toRingHom)).eval₂ φ (yBar / zBar) = 0 ∧
    (cuspXy.map (Stage3.K13.ofOK.comp Stage3.OK13.conj.toRingHom)).eval₂ φ (yBar / zBar) = zBar⁻¹ := by
  let ψ : Stage3.OK13 →+* L := φ.comp Stage3.K13.ofOK
  let ev := CuspAlg.evalHom ψ hf1_t
  have hev_ofOK : ∀ x : Stage3.OK13, ev (CuspAlg.ofOK x) = ψ x := fun x => CuspAlg.eval_ofOK ψ t x
  have h13_inv : (13 : L) * φ (Stage3.K13.ofOK 13)⁻¹ = 1 := by
    have h13K : Stage3.K13.ofOK 13 ≠ 0 := by rw [ne_eq, Stage3.K13.ofOK_eq_zero_iff]; decide
    have : (13 : L) = φ (Stage3.K13.ofOK 13) := by simp [map_ofNat]
    rw [this, ← map_mul, mul_inv_cancel₀ h13K, map_one]
  have ht2 := t2_cusp_C1_eq_3C2 φ hf1_t
  rcases ht2 with ⟨hcub_L, hyrel1_L, hyrel2_L, _, _, _, _, _, _, _, _, _, hden_u, hp3_u, _, _⟩
  set Xc : L := Stage3.XrPoly.eval₂ ψ t
  set Yc : L := Stage3.YrPoly.eval₂ ψ t
  set Zc : L := Stage3.ZrPoly.eval₂ ψ t
  have hbranch : (zBar = cuspR1 φ t ∧ yBar = cuspY1 φ t) ∨ (zBar = cuspR2 φ t ∧ yBar = cuspY2 φ t) := by
    have hfac := hcub_L zBar
    rw [hcub_zBar] at hfac
    have hprod0 : (zBar - cuspR1 φ t) * (zBar - cuspR2 φ t) ^ 2 = 0 := by
      have h1 : t2Den Xc Yc Zc * ((zBar - cuspR1 φ t) * (zBar - cuspR2 φ t) ^ 2) = 0 := by
        linear_combination -hfac
      exact (mul_eq_zero.mp h1).resolve_left hden_u.ne_zero
    rcases mul_eq_zero.mp hprod0 with h1 | h2
    · left
      have hz1 : zBar = cuspR1 φ t := sub_eq_zero.mp h1
      refine ⟨hz1, ?_⟩
      rw [hz1] at hyrel_bar
      have hdiff : t2P3 Xc Yc Zc * (yBar - cuspY1 φ t) = 0 := by
        unfold t2YRel at hyrel_bar hyrel1_L; linear_combination hyrel_bar - hyrel1_L
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hp3_u.ne_zero)
    · right
      have hz2 : zBar = cuspR2 φ t := sub_eq_zero.mp (by rw [sq, mul_self_eq_zero] at h2; exact h2)
      refine ⟨hz2, ?_⟩
      rw [hz2] at hyrel_bar
      have hdiff : t2P3 Xc Yc Zc * (yBar - cuspY2 φ t) = 0 := by
        unfold t2YRel at hyrel_bar hyrel2_L; linear_combination hyrel_bar - hyrel2_L
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hp3_u.ne_zero)
  have h13_inv' : (13 : L) * φ (13 : Stage3.K13)⁻¹ = 1 := by
    simpa only [map_ofNat] using h13_inv
  have h13R1 : ev cusp13R1CA = 13 * cuspR1 φ t := by
    simp only [ev, CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
      cusp13R1CA, cuspR1, ψ, RingHom.comp_apply, map_one]; rw [← mul_assoc, h13_inv, one_mul]; ring
  have h13R2 : ev cusp13R2CA = 13 * cuspR2 φ t := by
    simp only [ev, CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
      cusp13R2CA, cuspR2, ψ, RingHom.comp_apply, map_neg, map_ofNat]; rw [← mul_assoc, h13_inv', one_mul]; ring
  have h13Y1 : ev cusp13Y1CA = 13 * cuspY1 φ t := by
    simp only [ev, CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
      cusp13Y1CA, cuspY1, ψ, RingHom.comp_apply]; rw [← mul_assoc, h13_inv, one_mul]; ring
  have h13Y2 : ev cusp13Y2CA = 13 * cuspY2 φ t := by
    simp only [ev, CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
      cusp13Y2CA, cuspY2, ψ, map_zero, map_neg, map_one, map_ofNat]
    rw [← mul_assoc, h13_inv', one_mul]; ring
  have hzBar_ne : zBar ≠ 0 := by
    rcases hbranch with ⟨hz1, _⟩ | ⟨hz2, _⟩
    · have h1 := congrArg ev cusp_units_CA.1
      rw [map_mul, map_ofNat, h13R1, ← hz1] at h1
      intro h0; rw [h0, mul_zero, zero_mul] at h1; exact (by norm_num : (169 : L) ≠ 0) h1.symm
    · have h1 := congrArg ev cusp_units_CA.2.1
      rw [map_mul, map_ofNat, h13R2, ← hz2] at h1
      intro h0; rw [h0, mul_zero, zero_mul] at h1; exact (by norm_num : (169 : L) ≠ 0) h1.symm
  refine ⟨hzBar_ne, ?_⟩
  have hpy_form : ∀ u : L, (cuspPy.map (Stage3.K13.ofOK.comp Stage3.OK13.conj.toRingHom)).eval₂ φ u =
      u ^ 3 + ψ ⟨-1, 1⟩ * u ^ 2 + ψ ⟨-5, -5⟩ * u + ψ ⟨1, 1⟩ := fun u => by
    simp only [cuspPy, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, RingHom.comp_apply, Polynomial.eval₂_add,
      Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]; rfl
  have hxy_form : ∀ u : L, (cuspXy.map (Stage3.K13.ofOK.comp Stage3.OK13.conj.toRingHom)).eval₂ φ u =
      ψ ⟨-9, 4⟩ * u ^ 2 + ψ ⟨17, -7⟩ * u + ψ ⟨-5, 2⟩ := fun u => by
    simp only [cuspXy, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, RingHom.comp_apply, Polynomial.eval₂_add,
      Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]; rfl
  rw [hpy_form, hxy_form]
  rcases hbranch with ⟨hz1, hy1⟩ | ⟨hz2, hy2⟩
  · have hpy := congrArg ev cusp_units_CA.2.2.2.2.2.2.1
    have hxy := congrArg ev cusp_units_CA.2.2.2.2.2.2.2.2.1
    simp only [map_add, map_mul, map_pow, map_zero, map_ofNat, hev_ofOK, h13R1, h13Y1,
      ← hz1, ← hy1] at hpy hxy
    refine ⟨?_, ?_⟩
    · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (13 ^ 3 : L) ≠ 0) (pow_ne_zero 3 hzBar_ne))
      rw [mul_zero, div_pow, div_pow]
      have hpy' : (13 ^ 3 * zBar ^ 3) * ((yBar ^ 3 / zBar ^ 3) + ψ ⟨-1, 1⟩ * (yBar ^ 2 / zBar ^ 2) +
          ψ ⟨-5, -5⟩ * (yBar / zBar) + ψ ⟨1, 1⟩) =
          (13 * yBar) ^ 3 + ψ ⟨-1, 1⟩ * (13 * yBar) ^ 2 * (13 * zBar) +
          ψ ⟨-5, -5⟩ * (13 * yBar) * (13 * zBar) ^ 2 + ψ ⟨1, 1⟩ * (13 * zBar) ^ 3 := by
        field_simp [hzBar_ne]
      rw [hpy']; exact hpy
    · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (13 ^ 2 : L) ≠ 0) (pow_ne_zero 2 hzBar_ne))
      rw [div_pow]
      have hxy1 : (13 ^ 2 * zBar ^ 2) * (ψ ⟨-9, 4⟩ * (yBar ^ 2 / zBar ^ 2) + ψ ⟨17, -7⟩ * (yBar / zBar) +
          ψ ⟨-5, 2⟩) = ψ ⟨-9, 4⟩ * (13 * yBar) ^ 2 + ψ ⟨17, -7⟩ * (13 * yBar) * (13 * zBar) +
          ψ ⟨-5, 2⟩ * (13 * zBar) ^ 2 := by
        field_simp [hzBar_ne]
      have hxy2 : (13 ^ 2 * zBar ^ 2) * zBar⁻¹ = 13 * (13 * zBar) := by
        field_simp [hzBar_ne]
      rw [hxy1, hxy2]; exact hxy
  · have hpy := congrArg ev cusp_units_CA.2.2.2.2.2.2.2.1
    have hxy := congrArg ev cusp_units_CA.2.2.2.2.2.2.2.2.2
    simp only [map_add, map_mul, map_pow, map_zero, map_ofNat, hev_ofOK, h13R2, h13Y2,
      ← hz2, ← hy2] at hpy hxy
    refine ⟨?_, ?_⟩
    · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (13 ^ 3 : L) ≠ 0) (pow_ne_zero 3 hzBar_ne))
      rw [mul_zero, div_pow, div_pow]
      have hpy' : (13 ^ 3 * zBar ^ 3) * ((yBar ^ 3 / zBar ^ 3) + ψ ⟨-1, 1⟩ * (yBar ^ 2 / zBar ^ 2) +
          ψ ⟨-5, -5⟩ * (yBar / zBar) + ψ ⟨1, 1⟩) =
          (13 * yBar) ^ 3 + ψ ⟨-1, 1⟩ * (13 * yBar) ^ 2 * (13 * zBar) +
          ψ ⟨-5, -5⟩ * (13 * yBar) * (13 * zBar) ^ 2 + ψ ⟨1, 1⟩ * (13 * zBar) ^ 3 := by
        field_simp [hzBar_ne]
      rw [hpy']; exact hpy
    · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (13 ^ 2 : L) ≠ 0) (pow_ne_zero 2 hzBar_ne))
      rw [div_pow]
      have hxy1 : (13 ^ 2 * zBar ^ 2) * (ψ ⟨-9, 4⟩ * (yBar ^ 2 / zBar ^ 2) + ψ ⟨17, -7⟩ * (yBar / zBar) +
          ψ ⟨-5, 2⟩) = ψ ⟨-9, 4⟩ * (13 * yBar) ^ 2 + ψ ⟨17, -7⟩ * (13 * yBar) * (13 * zBar) +
          ψ ⟨-5, 2⟩ * (13 * zBar) ^ 2 := by
        field_simp [hzBar_ne]
      have hxy2 : (13 ^ 2 * zBar ^ 2) * zBar⁻¹ = 13 * (13 * zBar) := by
        field_simp [hzBar_ne]
      rw [hxy1, hxy2]; exact hxy

/-- `Stage3.f1Mon.map K13.ofOK` is irreducible over `K13` (proved from mod-7 irreducibility!). -/
theorem f1Mon_K13_irreducible : Irreducible (Stage3.f1Mon.map Stage3.K13.ofOK) := by
  have hmon : (Stage3.f1Mon.map Stage3.K13.ofOK).Monic := Stage3.f1Mon_monic.map Stage3.K13.ofOK
  have hdeg : (Stage3.f1Mon.map Stage3.K13.ofOK).natDegree = 3 := by
    rw [Stage3.f1Mon_monic.natDegree_map]
    unfold Stage3.f1Mon; compute_degree!
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun p q hpq => ?_⟩
  have hp0 : p ≠ 0 := fun h => hmon.ne_zero (by rw [hpq, h, zero_mul])
  have hq0 : q ≠ 0 := fun h => hmon.ne_zero (by rw [hpq, h, mul_zero])
  have hsum : p.natDegree + q.natDegree = 3 := by
    rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hdeg]
  by_cases hp : p.natDegree = 0
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero hp]
    refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 => hp0 ?_)
    rw [Polynomial.eq_C_of_natDegree_eq_zero hp, h0, map_zero]
  · by_cases hq : q.natDegree = 0
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq]
      refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 => hq0 ?_)
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq, h0, map_zero]
    · exfalso
      have hroot : ∃ r : Stage3.K13, (Stage3.f1Mon.map Stage3.K13.ofOK).eval r = 0 := by
        have hlin : p.natDegree = 1 ∨ q.natDegree = 1 := by omega
        rcases hlin with hp1 | hq1
        · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_natDegree_eq_one hp1
          exact ⟨r, by rw [hpq, Polynomial.eval_mul, hr, zero_mul]⟩
        · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_natDegree_eq_one hq1
          exact ⟨r, by rw [hpq, Polynomial.eval_mul, hr, mul_zero]⟩
      rcases hroot with ⟨r, hr⟩
      have hint : IsIntegral Stage3.OK13 r :=
        ⟨Stage3.f1Mon, Stage3.f1Mon_monic, by rwa [Polynomial.eval_map] at hr⟩
      obtain ⟨r0, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
      have hr0 : Stage3.f1Mon.eval r0 = 0 := by
        apply Stage3.K13.ofOK_injective
        rw [map_zero, ← Polynomial.eval₂_hom, ← Polynomial.eval_map]
        exact hr
      have hmod7 : Stage3.f1MonMod7.eval (Stage3.F49.toF49 r0) = 0 := by
        unfold Stage3.f1MonMod7
        rw [Polynomial.eval_map, Polynomial.eval₂_hom, hr0, map_zero]
      exact Stage3.f1MonMod7_no_root (Stage3.F49.toF49 r0) hmod7

/-- `cuspIdeal1 Stage3.K13.ofOK` is maximal (hence a single degree-3 height-one prime of `QfAffRing K13`)! -/
theorem cuspIdeal1_K13_isMaximal : (cuspIdeal1 Stage3.K13.ofOK).IsMaximal := by
  have hirr := f1Mon_K13_irreducible
  have hmax_f1 : (Ideal.span ({Stage3.f1Mon.map Stage3.K13.ofOK} : Set (Polynomial Stage3.K13))).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hirr
  let _ : Field (Polynomial Stage3.K13 ⧸ Ideal.span ({Stage3.f1Mon.map Stage3.K13.ofOK} : Set (Polynomial Stage3.K13))) :=
    Ideal.Quotient.field _
  let e1 := (Ideal.quotientKerAlgEquivOfSurjective (cuspEv_surjective Stage3.K13.ofOK)).trans
    (cuspQuotEquivF1 Stage3.K13.ofOK)
  have hdom : IsField (QfAffRing Stage3.K13 ⧸ cuspIdeal1 Stage3.K13.ofOK) :=
    show IsField (QfAffRing Stage3.K13 ⧸ RingHom.ker (cuspEv Stage3.K13.ofOK)) from
      e1.toRingEquiv.toMulEquiv.isField (Field.toIsField _)
  exact Ideal.Quotient.maximal_ideal_iff_isField_quotient _ |>.mpr hdom

/-- `cuspIdeal1 (K13.ofOK.comp OK13.conj)` (defining `C₂`) is also maximal! -/
theorem cuspIdeal2_K13_isMaximal :
    (cuspIdeal1 (Stage3.K13.ofOK.comp Stage3.OK13.conj.toRingHom)).IsMaximal := by
  have hirr2 : Irreducible (Stage3.f1Mon.map (Stage3.K13.ofOK.comp Stage3.OK13.conj.toRingHom)) := by
    have heq : Stage3.f1Mon.map (Stage3.K13.ofOK.comp Stage3.OK13.conj.toRingHom) =
        (Stage3.f1Mon.map Stage3.K13.ofOK).map Stage3.K13.sigma.toRingHom := by
      rw [Polynomial.map_map]; congr 1
      exact RingHom.ext fun x => (Stage3.K13.sigma_ofOK x).symm
    rw [heq]
    let eP : Polynomial Stage3.K13 ≃+* Polynomial Stage3.K13 := Polynomial.mapEquiv Stage3.K13.sigma
    exact (MulEquiv.irreducible_iff eP.toMulEquiv).mpr f1Mon_K13_irreducible
  have hmax_f2 : (Ideal.span ({Stage3.f1Mon.map (Stage3.K13.ofOK.comp Stage3.OK13.conj.toRingHom)} :
      Set (Polynomial Stage3.K13))).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hirr2
  let _ : Field (Polynomial Stage3.K13 ⧸
      Ideal.span ({Stage3.f1Mon.map (Stage3.K13.ofOK.comp Stage3.OK13.conj.toRingHom)} : Set (Polynomial Stage3.K13))) :=
    Ideal.Quotient.field _
  let e2 := (Ideal.quotientKerAlgEquivOfSurjective
      (cuspEv_surjective (Stage3.K13.ofOK.comp Stage3.OK13.conj.toRingHom))).trans
    (cuspQuotEquivF1 (Stage3.K13.ofOK.comp Stage3.OK13.conj.toRingHom))
  have hdom : IsField (QfAffRing Stage3.K13 ⧸ cuspIdeal1 (Stage3.K13.ofOK.comp Stage3.OK13.conj.toRingHom)) :=
    show IsField (QfAffRing Stage3.K13 ⧸ RingHom.ker (cuspEv (Stage3.K13.ofOK.comp Stage3.OK13.conj.toRingHom))) from
      e2.toRingEquiv.toMulEquiv.isField (Field.toIsField _)
  exact Ideal.Quotient.maximal_ideal_iff_isField_quotient _ |>.mpr hdom

/-- The single degree-3 finite places `cuspPlace1_K13` (`C₁`) and `cuspPlace2_K13` (`C₂`) over `K13`. -/
noncomputable def cuspPlace1_K13 : IsDedekindDomain.HeightOneSpectrum (QfAffRing Stage3.K13) :=
  ⟨cuspIdeal1 Stage3.K13.ofOK, cuspIdeal1_K13_isMaximal.isPrime, cuspIdeal1_ne_bot Stage3.K13.ofOK⟩

noncomputable def cuspPlace2_K13 : IsDedekindDomain.HeightOneSpectrum (QfAffRing Stage3.K13) :=
  ⟨cuspIdeal1 (Stage3.K13.ofOK.comp Stage3.OK13.conj.toRingHom),
    cuspIdeal2_K13_isMaximal.isPrime, cuspIdeal1_ne_bot _⟩

theorem cuspDiv1_K13_eq_single :
    cuspDiv1 Stage3.K13.ofOK = Finsupp.single (Place.fin cuspPlace1_K13) (1 : ℤ) := by
  ext v
  cases v with
  | inr p => simp [cuspDiv1, idealDiv_apply_inf]
  | inl w =>
    rw [cuspDiv1, idealDiv_apply_fin]
    by_cases hw : w = cuspPlace1_K13
    · subst hw
      rw [Finsupp.single_eq_same]
      have h1 : multiplicity cuspPlace1_K13.asIdeal cuspPlace1_K13.asIdeal = 1 := by
        simpa using multiplicity_pow_self cuspPlace1_K13.ne_bot cuspPlace1_K13.prime.not_isUnit 1
      change (multiplicity cuspPlace1_K13.asIdeal cuspPlace1_K13.asIdeal : ℤ) = 1
      rw [h1]; rfl
    · rw [Finsupp.single_eq_of_ne (fun h => hw (Sum.inl.inj h))]
      have hndvd : ¬ w.asIdeal ∣ cuspPlace1_K13.asIdeal := by
        rw [Ideal.dvd_iff_le]
        intro hle
        exact hw (IsDedekindDomain.HeightOneSpectrum.ext
          (cuspIdeal1_K13_isMaximal.eq_of_le w.isPrime.ne_top hle)).symm
      change (multiplicity w.asIdeal cuspPlace1_K13.asIdeal : ℤ) = 0
      rw [multiplicity_eq_zero_of_not_dvd hndvd]; rfl

theorem cuspDiv2_K13_eq_single :
    cuspDiv2 Stage3.K13.ofOK = Finsupp.single (Place.fin cuspPlace2_K13) (1 : ℤ) := by
  ext v
  cases v with
  | inr p => simp [cuspDiv2, cuspDiv1, idealDiv_apply_inf]
  | inl w =>
    rw [cuspDiv2, cuspDiv1, idealDiv_apply_fin]
    by_cases hw : w = cuspPlace2_K13
    · subst hw
      rw [Finsupp.single_eq_same]
      have h1 : multiplicity cuspPlace2_K13.asIdeal cuspPlace2_K13.asIdeal = 1 := by
        simpa using multiplicity_pow_self cuspPlace2_K13.ne_bot cuspPlace2_K13.prime.not_isUnit 1
      change (multiplicity cuspPlace2_K13.asIdeal cuspPlace2_K13.asIdeal : ℤ) = 1
      rw [h1]; rfl
    · rw [Finsupp.single_eq_of_ne (fun h => hw (Sum.inl.inj h))]
      have hndvd : ¬ w.asIdeal ∣ cuspPlace2_K13.asIdeal := by
        rw [Ideal.dvd_iff_le]
        intro hle
        exact hw (IsDedekindDomain.HeightOneSpectrum.ext
          (cuspIdeal2_K13_isMaximal.eq_of_le w.isPrime.ne_top hle)).symm
      change (multiplicity w.asIdeal cuspPlace2_K13.asIdeal : ℤ) = 0
      rw [multiplicity_eq_zero_of_not_dvd hndvd]; rfl

theorem placeDeg_cuspPlace1_K13 : placeDeg (Place.fin cuspPlace1_K13) = 3 := by
  have h := degDiv_cuspDiv1 Stage3.K13.ofOK
  rw [cuspDiv1_K13_eq_single, degDiv_single, mul_one] at h
  exact Int.ofNat.inj h

theorem placeDeg_cuspPlace2_K13 : placeDeg (Place.fin cuspPlace2_K13) = 3 := by
  have h := degDiv_cuspDiv2 Stage3.K13.ofOK
  rw [cuspDiv2_K13_eq_single, degDiv_single, mul_one] at h
  exact Int.ofNat.inj h

/-- Abstract `QfAffRing K13 →ₐ[K13] L` coordinate evaluation on `cuspPlace1_K13` (zero `t2IntRing` tower!). -/
private lemma cusp_affToL_coords {L : Type*} [Field L] [CharZero L] [Algebra Stage3.K13 L]
    (affToL : QfAffRing Stage3.K13 →ₐ[Stage3.K13] L)
    (haffToL_ker : ∀ r ∈ cuspPlace1_K13.asIdeal, affToL r = 0) :
    let φ : Stage3.K13 →+* L := algebraMap Stage3.K13 L
    let ψ : Stage3.OK13 →+* L := φ.comp Stage3.K13.ofOK
    ∃ t : L,
      Stage3.f1Mon.eval₂ ψ t = 0 ∧
      Stage3.ZrPoly.eval₂ ψ t ≠ 0 ∧
      affToL (affX Stage3.K13) = Stage3.XrPoly.eval₂ ψ t / Stage3.ZrPoly.eval₂ ψ t ∧
      affToL (affY Stage3.K13) = Stage3.YrPoly.eval₂ ψ t / Stage3.ZrPoly.eval₂ ψ t ∧
      affToL (t2Den (affX Stage3.K13) (affY Stage3.K13) 1) ≠ 0 ∧
      affToL (t2P3 (affX Stage3.K13) (affY Stage3.K13) 1) ≠ 0 := by
  let φ : Stage3.K13 →+* L := algebraMap Stage3.K13 L
  let ψ : Stage3.OK13 →+* L := φ.comp Stage3.K13.ofOK
  let If1 := Ideal.span ({Stage3.f1Mon.map Stage3.K13.ofOK} : Set (Polynomial Stage3.K13))
  let quotToL : (QfAffRing Stage3.K13 ⧸ cuspPlace1_K13.asIdeal) →ₐ[Stage3.K13] L :=
    Ideal.Quotient.liftₐ cuspPlace1_K13.asIdeal affToL haffToL_ker
  let f1ToL : (Polynomial Stage3.K13 ⧸ If1) →ₐ[Stage3.K13] L :=
    quotToL.comp ((Ideal.quotientKerAlgEquivOfSurjective (cuspEv_surjective Stage3.K13.ofOK)).symm.toAlgHom.comp
      (cuspQuotEquivF1 Stage3.K13.ofOK).symm.toAlgHom)
  let t : L := f1ToL (Ideal.Quotient.mk If1 Polynomial.X)
  have hf1ToL_eval : ∀ p : Polynomial Stage3.OK13,
      f1ToL (Ideal.Quotient.mk If1 (p.map Stage3.K13.ofOK)) = p.eval₂ ψ t := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => simp only [Polynomial.map_add, map_add, Polynomial.eval₂_add, ih1, ih2]
    | monomial n c =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, map_mul, map_pow, Polynomial.eval₂_mul,
        Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
      have hC : f1ToL (Ideal.Quotient.mk If1 (Polynomial.C (Stage3.K13.ofOK c))) = ψ c := by
        change f1ToL (algebraMap Stage3.K13 (Polynomial Stage3.K13 ⧸ If1) (Stage3.K13.ofOK c)) = φ (Stage3.K13.ofOK c)
        exact f1ToL.commutes (Stage3.K13.ofOK c)
      rw [hC]
  have hf1_t : Stage3.f1Mon.eval₂ ψ t = 0 := by
    have h0 : Ideal.Quotient.mk If1 (Stage3.f1Mon.map Stage3.K13.ofOK) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have h1 := congrArg f1ToL h0
    rw [map_zero, hf1ToL_eval] at h1
    exact h1
  let ev := CuspAlg.evalHom ψ hf1_t
  have hev_ofOK : ∀ x : Stage3.OK13, ev (CuspAlg.ofOK x) = ψ x := fun x => CuspAlg.eval_ofOK ψ t x
  have h13_ne : (13 : L) ≠ 0 := by norm_num
  have h13_inv : (13 : L) * φ (Stage3.K13.ofOK 13)⁻¹ = 1 := by
    have h13K : Stage3.K13.ofOK 13 ≠ 0 := by rw [ne_eq, Stage3.K13.ofOK_eq_zero_iff]; decide
    have : (13 : L) = φ (Stage3.K13.ofOK 13) := by simp [map_ofNat]
    rw [this, ← map_mul, mul_inv_cancel₀ h13K, map_one]
  have hXr_ev : ev cuspXrCA = Stage3.XrPoly.eval₂ ψ t := by
    simp only [ev, CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
      cuspXrCA, Stage3.XrPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]; ring
  have hYr_ev : ev cuspYrCA = Stage3.YrPoly.eval₂ ψ t := by
    simp only [ev, CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
      cuspYrCA, Stage3.YrPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]; ring
  have hZr_ev : ev cuspZrCA = Stage3.ZrPoly.eval₂ ψ t := by
    simp only [ev, CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
      cuspZrCA, Stage3.ZrPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]; ring
  have hYNum_ev : ev cuspYNumCA = cuspYNum.eval₂ ψ t := by
    simp only [ev, CuspAlg.evalHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CuspAlg.eval,
      cuspYNumCA, cuspYNum, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]; ring
  have hZr_ne : Stage3.ZrPoly.eval₂ ψ t ≠ 0 := by
    have h1 := congrArg ev cusp_units_CA.2.2.1
    rw [map_mul, map_ofNat, hZr_ev] at h1
    intro h0; rw [h0, zero_mul] at h1; exact (by norm_num : (169 : L) ≠ 0) h1.symm
  have hL_coords : affToL (affX Stage3.K13) * Stage3.ZrPoly.eval₂ ψ t = Stage3.XrPoly.eval₂ ψ t ∧
      affToL (affY Stage3.K13) * Stage3.ZrPoly.eval₂ ψ t = Stage3.YrPoly.eval₂ ψ t := by
    have hY_eq : affToL (affY Stage3.K13) = φ (Stage3.K13.ofOK 13)⁻¹ * cuspYNum.eval₂ ψ t := by
      have h1 : affToL (affY Stage3.K13) =
          f1ToL ((cuspQuotEquivF1 Stage3.K13.ofOK) (cuspEv Stage3.K13.ofOK (affY Stage3.K13))) := by
        change affToL (affY Stage3.K13) =
          quotToL ((Ideal.quotientKerAlgEquivOfSurjective (cuspEv_surjective Stage3.K13.ofOK)).symm
            ((cuspQuotEquivF1 Stage3.K13.ofOK).symm
              ((cuspQuotEquivF1 Stage3.K13.ofOK) (cuspEv Stage3.K13.ofOK (affY Stage3.K13)))))
        rw [AlgEquiv.symm_apply_apply]
        have hq : (Ideal.quotientKerAlgEquivOfSurjective (cuspEv_surjective Stage3.K13.ofOK)).symm
            (cuspEv Stage3.K13.ofOK (affY Stage3.K13)) =
            Ideal.Quotient.mk (RingHom.ker (cuspEv Stage3.K13.ofOK)) (affY Stage3.K13) := by
          apply (Ideal.quotientKerAlgEquivOfSurjective (cuspEv_surjective Stage3.K13.ofOK)).injective
          rw [AlgEquiv.apply_symm_apply]; rfl
        rw [hq]; rfl
      rw [h1, cuspEv_affY]
      have h2 : (cuspQuotEquivF1 Stage3.K13.ofOK)
          (Ideal.Quotient.mk (Ideal.span ({cuspPy.map Stage3.K13.ofOK} : Set (Polynomial Stage3.K13))) Polynomial.X) =
          Ideal.Quotient.mk If1 (Polynomial.C (13 : Stage3.K13)⁻¹ * cuspYNum.map Stage3.K13.ofOK) := by
        change Polynomial.aeval (Ideal.Quotient.mk If1 (Polynomial.C (13 : Stage3.K13)⁻¹ * cuspYNum.map Stage3.K13.ofOK)) Polynomial.X = _
        simp
      rw [h2, map_mul, map_mul]
      have hC : f1ToL (Ideal.Quotient.mk If1 (Polynomial.C (13 : Stage3.K13)⁻¹)) = φ (Stage3.K13.ofOK 13)⁻¹ := by
        change f1ToL (algebraMap Stage3.K13 _ (13 : Stage3.K13)⁻¹) = φ (Stage3.K13.ofOK 13)⁻¹
        rw [f1ToL.commutes]; simp [map_ofNat]
      rw [hC, hf1ToL_eval]
    have hX_eq : affToL (affX Stage3.K13) = cuspXy.eval₂ ψ (affToL (affY Stage3.K13)) := by
      have hsub : affX Stage3.K13 - AdjoinRoot.of (qfPolyY Stage3.K13) (cuspXy.map Stage3.K13.ofOK) ∈
          cuspPlace1_K13.asIdeal := by
        change cuspEv Stage3.K13.ofOK (affX Stage3.K13 - AdjoinRoot.of (qfPolyY Stage3.K13) (cuspXy.map Stage3.K13.ofOK)) = 0
        rw [map_sub, cuspEv_affX, cuspEv_of, sub_self]
      have h0 := haffToL_ker _ hsub
      rw [map_sub] at h0
      rw [sub_eq_zero.mp h0]
      have hof : ∀ p : Polynomial Stage3.OK13,
          affToL (AdjoinRoot.of (qfPolyY Stage3.K13) (p.map Stage3.K13.ofOK)) =
            p.eval₂ ψ (affToL (affY Stage3.K13)) := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p1 p2 ih1 ih2 => simp only [Polynomial.map_add, map_add, Polynomial.eval₂_add, ih1, ih2]
        | monomial n c =>
          simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow,
            Polynomial.map_C, Polynomial.map_X, map_mul, map_pow, Polynomial.eval₂_mul,
            Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
          have hC : affToL (AdjoinRoot.of (qfPolyY Stage3.K13) (Polynomial.C (Stage3.K13.ofOK c))) = ψ c := by
            change affToL (algebraMap Stage3.K13 (QfAffRing Stage3.K13) (Stage3.K13.ofOK c)) = φ (Stage3.K13.ofOK c)
            exact affToL.commutes (Stage3.K13.ofOK c)
          rw [hC]; rfl
      exact hof cuspXy
    refine ⟨?_, ?_⟩
    · have hca := congrArg ev cusp_units_CA.2.2.2.2.2.1
      simp only [map_mul, map_add, map_pow, map_ofNat, hev_ofOK, hYNum_ev, hZr_ev, hXr_ev] at hca
      have hxy : 169 * cuspXy.eval₂ ψ (affToL (affY Stage3.K13)) =
          ψ ⟨-5, -4⟩ * cuspYNum.eval₂ ψ t ^ 2 + 13 * ψ ⟨10, 7⟩ * cuspYNum.eval₂ ψ t + 169 * ψ ⟨-3, -2⟩ := by
        rw [hY_eq]
        simp only [cuspXy, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
          Polynomial.eval₂_X, Polynomial.eval₂_C]
        linear_combination (ψ ⟨-5, -4⟩ * cuspYNum.eval₂ ψ t ^ 2 * (13 * φ (Stage3.K13.ofOK 13)⁻¹ + 1) +
          13 * ψ ⟨10, 7⟩ * cuspYNum.eval₂ ψ t) * h13_inv
      apply mul_left_cancel₀ (by norm_num : (169 : L) ≠ 0)
      rw [hX_eq, ← mul_assoc, hxy]; exact hca
    · have hca := congrArg ev cusp_units_CA.2.2.2.2.1
      simp only [map_mul, map_ofNat, hYNum_ev, hZr_ev, hYr_ev] at hca
      apply mul_left_cancel₀ h13_ne
      rw [hY_eq, ← mul_assoc, ← mul_assoc, h13_inv, one_mul]; exact hca
  have ht2 := t2_cusp_C1_eq_3C2 φ hf1_t
  rcases ht2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hden_u, hp3_u, _, _⟩
  set Xc : L := Stage3.XrPoly.eval₂ ψ t
  set Yc : L := Stage3.YrPoly.eval₂ ψ t
  set Zc : L := Stage3.ZrPoly.eval₂ ψ t
  have hxL_eq : affToL (affX Stage3.K13) = Xc / Zc := eq_div_of_mul_eq hZr_ne hL_coords.1
  have hyL_eq : affToL (affY Stage3.K13) = Yc / Zc := eq_div_of_mul_eq hZr_ne hL_coords.2
  have hden_aff_ne : affToL (t2Den (affX Stage3.K13) (affY Stage3.K13) 1) ≠ 0 := by
    rw [show affToL (t2Den (affX Stage3.K13) (affY Stage3.K13) 1) =
        t2Den (affToL (affX Stage3.K13)) (affToL (affY Stage3.K13)) 1 by
      simpa using map_t2Den_hp affToL.toRingHom (affX Stage3.K13) (affY Stage3.K13) 1]
    rw [hxL_eq, hyL_eq, div_eq_inv_mul, div_eq_inv_mul,
      show (1 : L) = Zc⁻¹ * Zc from (inv_mul_cancel₀ hZr_ne).symm, t2Den_homog]
    exact mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hZr_ne)) hden_u.ne_zero
  have hp3_aff_ne : affToL (t2P3 (affX Stage3.K13) (affY Stage3.K13) 1) ≠ 0 := by
    rw [show affToL (t2P3 (affX Stage3.K13) (affY Stage3.K13) 1) =
        t2P3 (affToL (affX Stage3.K13)) (affToL (affY Stage3.K13)) 1 by
      simpa using map_t2P3_hp affToL.toRingHom (affX Stage3.K13) (affY Stage3.K13) 1]
    rw [hxL_eq, hyL_eq, div_eq_inv_mul, div_eq_inv_mul,
      show (1 : L) = Zc⁻¹ * Zc from (inv_mul_cancel₀ hZr_ne).symm, t2P3_homog]
    exact mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hZr_ne)) hp3_u.ne_zero
  exact ⟨t, hf1_t, hZr_ne, hxL_eq, hyL_eq, hden_aff_ne, hp3_aff_ne⟩

/-- Abstract homogeneity cancellation for `t2Cubic` and `t2YRel` over a field `L`. -/
private lemma t2Cubic_yRel_scale {L : Type*} [Field L] {x y Xc Yc Zc zBar yBar : L}
    (hZc : Zc ≠ 0) (hx : x = Xc / Zc) (hy : y = Yc / Zc)
    (hcub : t2Den x y 1 * zBar ^ 3 - t2E1z x y 1 * zBar ^ 2 + t2E2z x y 1 * zBar - t2E3z x y 1 = 0)
    (hyrel : t2P0 x y 1 + t2P1 x y 1 * zBar + t2P2 x y 1 * zBar ^ 2 + t2P3 x y 1 * yBar = 0) :
    t2Cubic Xc Yc Zc zBar = 0 ∧ t2YRel Xc Yc Zc yBar zBar = 0 := by
  rw [hx, hy, div_eq_inv_mul, div_eq_inv_mul,
    show (1 : L) = Zc⁻¹ * Zc from (inv_mul_cancel₀ hZc).symm,
    t2Den_homog, t2E1z_homog, t2E2z_homog, t2E3z_homog] at hcub
  rw [hx, hy, div_eq_inv_mul, div_eq_inv_mul,
    show (1 : L) = Zc⁻¹ * Zc from (inv_mul_cancel₀ hZc).symm,
    t2P0_homog, t2P1_homog, t2P2_homog, t2P3_homog] at hyrel
  refine ⟨?_, ?_⟩
  · have hmul : Zc⁻¹ ^ 3 * t2Cubic Xc Yc Zc zBar = 0 := by unfold t2Cubic; linear_combination hcub
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 (inv_ne_zero hZc))
  · have hmul : Zc⁻¹ ^ 3 * t2YRel Xc Yc Zc yBar zBar = 0 := by unfold t2YRel; linear_combination hyrel
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 (inv_ne_zero hZc))

/-- Abstract clearing-denominators induction on `QfAffRing F` (zero `t2IntRing` tower!). -/
private lemma exists_mul_pow_in_S_of_proj2 {F S L : Type*} [Field F] [CharZero F]
    [CommRing S] [Algebra F S] [Field L] [Algebra F L]
    (ι : S →ₐ[F] T2FuncField F) (mkW : S →ₐ[F] L) (ev : QfAffRing F →ₐ[F] L)
    (zT yT : S) (hzT : ι zT = t2ZRoot F) (hyT : ι yT = t2YRoot F)
    (hzBar_ne : mkW zT ≠ 0)
    (hevX : ev (affX F) = (mkW zT)⁻¹) (hevY : ev (affY F) = mkW yT / mkW zT)
    (q : QfAffRing F) :
    ∃ (m : ℕ) (aS : S),
      ι aS = t2ZRoot F ^ m * t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) q) ∧
      mkW aS = mkW zT ^ m * ev q := by
  have hpoly : ∀ p : Polynomial F, ∃ (m : ℕ) (aS : S),
      ι aS = t2ZRoot F ^ m * t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) p)) ∧
      mkW aS = mkW zT ^ m * ev (AdjoinRoot.of (qfPolyY F) p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 =>
      rcases ih1 with ⟨m1, a1, ha1, hmk1⟩
      rcases ih2 with ⟨m2, a2, ha2, hmk2⟩
      refine ⟨m1 + m2, zT ^ m2 * a1 + zT ^ m1 * a2, ?_, ?_⟩
      · simp only [map_add, map_mul, map_pow, hzT, ha1, ha2, pow_add]; ring
      · simp only [map_add, map_mul, map_pow, hmk1, hmk2, pow_add]; ring
    | monomial n c =>
      refine ⟨n, algebraMap F S c * yT ^ n, ?_, ?_⟩
      · have hmon : AdjoinRoot.of (qfPolyY F) (Polynomial.monomial n c) =
            algebraMap F (QfAffRing F) c * (affY F) ^ n := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]; rfl
        rw [hmon, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, ι.commutes, hyT]
        have hc1 : t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) (algebraMap F (QfAffRing F) c)) =
            algebraMap F (T2FuncField F) c := by
          rw [← IsScalarTower.algebraMap_apply F (QfAffRing F) (QfFuncField F), (t2Proj2 F).commutes]
        rw [hc1]
        change algebraMap F (T2FuncField F) c * t2YRoot F ^ n =
          t2ZRoot F ^ n * (algebraMap F (T2FuncField F) c * (t2Proj2 F (affYK F)) ^ n)
        rw [t2Proj2_affYK, div_pow]
        field_simp [t2ZRoot_ne_zero F]
      · have hmon : AdjoinRoot.of (qfPolyY F) (Polynomial.monomial n c) =
            algebraMap F (QfAffRing F) c * (affY F) ^ n := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]; rfl
        rw [hmon, map_mul, map_mul, map_pow, map_pow, hevY, mkW.commutes, ev.commutes, div_pow]
        field_simp [hzBar_ne]
  induction q using AdjoinRoot.induction_on with
  | ih P =>
    induction P using Polynomial.induction_on' with
    | add P1 P2 ih1 ih2 =>
      rcases ih1 with ⟨m1, a1, ha1, hmk1⟩
      rcases ih2 with ⟨m2, a2, ha2, hmk2⟩
      refine ⟨m1 + m2, zT ^ m2 * a1 + zT ^ m1 * a2, ?_, ?_⟩
      · simp only [map_add, map_mul, map_pow, hzT, ha1, ha2, pow_add]; ring
      · simp only [map_add, map_mul, map_pow, hmk1, hmk2, pow_add]; ring
    | monomial n p =>
      rcases hpoly p with ⟨m, aS, haS, hmk⟩
      refine ⟨m + n, aS, ?_, ?_⟩
      · have hmk_eq : AdjoinRoot.mk (qfPolyY F) (Polynomial.monomial n p) =
            AdjoinRoot.of (qfPolyY F) p * (affX F) ^ n := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]; rfl
        rw [hmk_eq, map_mul, map_mul, map_pow, map_pow, pow_add, haS]
        change t2ZRoot F ^ m * _ =
          t2ZRoot F ^ m * t2ZRoot F ^ n * (_ * (t2Proj2 F (affXK F)) ^ n)
        rw [t2Proj2_affXK, inv_pow]
        field_simp [t2ZRoot_ne_zero F]
      · have hmk_eq : AdjoinRoot.mk (qfPolyY F) (Polynomial.monomial n p) =
            AdjoinRoot.of (qfPolyY F) p * (affX F) ^ n := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]; rfl
        rw [hmk_eq, map_mul, map_pow, hevX, pow_add, hmk, inv_pow]
        field_simp [hzBar_ne]

/-- **Exact Cusp Eigenvector `T₂(C₁) = 3 C₂`** in `Div K13`! -/
theorem T2Div_cuspDiv1_K13 :
    T2Div (cuspDiv1 Stage3.K13.ofOK) = (3 : ℤ) • cuspDiv2 Stage3.K13.ofOK := by
  rw [cuspDiv1_K13_eq_single, cuspDiv2_K13_eq_single, T2Div_single_one]
  refine T2Place_eq_three_smul_of_all_map_to (Place.fin cuspPlace1_K13) (Place.fin cuspPlace2_K13)
    (by rw [placeDeg_cuspPlace1_K13, placeDeg_cuspPlace2_K13]) fun W => ?_
  let v : Place Stage3.K13 := Place.fin cuspPlace1_K13
  let R := placeValRing v
  let S := t2IntRing v
  have : W.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime W.ne_bot W.isPrime
  let _ : Field (S ⧸ W.asIdeal) := Ideal.Quotient.field W.asIdeal
  let L := S ⧸ W.asIdeal
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap Stage3.K13 L).injective
  let φ : Stage3.K13 →+* L := algebraMap Stage3.K13 L
  let ψ : Stage3.OK13 →+* L := φ.comp Stage3.K13.ofOK
  have haff_mem_R : ∀ r : QfAffRing Stage3.K13, algebraMap (QfAffRing Stage3.K13) (QfFuncField Stage3.K13) r ∈ R := fun r => by
    by_cases hr : algebraMap (QfAffRing Stage3.K13) (QfFuncField Stage3.K13) r = 0
    · rw [hr]; exact R.zero_mem
    · have hr0 : r ≠ 0 := fun h0 => hr (by rw [h0, map_zero])
      rw [mem_placeValRing_iff v hr, ordAt_fin_algebraMap cuspPlace1_K13 hr0]; exact Nat.cast_nonneg _
  let affToR : QfAffRing Stage3.K13 →ₐ[Stage3.K13] R :=
    { toRingHom := (algebraMap (QfAffRing Stage3.K13) (QfFuncField Stage3.K13)).codRestrict R haff_mem_R
      commutes' c := Subtype.ext (IsScalarTower.algebraMap_apply Stage3.K13 (QfAffRing Stage3.K13) (QfFuncField Stage3.K13) c).symm }
  let affToL : QfAffRing Stage3.K13 →ₐ[Stage3.K13] L :=
    ((Ideal.Quotient.mkₐ Stage3.K13 W.asIdeal).comp (IsScalarTower.toAlgHom Stage3.K13 R S)).comp affToR
  have haffToL_ker : ∀ r ∈ cuspPlace1_K13.asIdeal, affToL r = 0 := by
    intro r hr
    change Ideal.Quotient.mk W.asIdeal (algebraMap R S (affToR r)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hr_max : affToR r ∈ IsLocalRing.maximalIdeal R := by
      rw [mem_maximalIdeal_placeValRing_iff]
      by_cases hr0 : r = 0
      · left; subst hr0; exact map_zero _
      · right
        have hrK : algebraMap (QfAffRing Stage3.K13) (QfFuncField Stage3.K13) r ≠ 0 :=
          fun h0 => hr0 (affToFuncField_injective Stage3.K13 (by rwa [map_zero]))
        refine ⟨hrK, ?_⟩
        change 0 < ordAt (Place.fin cuspPlace1_K13) (Units.mk0 (algebraMap (QfAffRing Stage3.K13) (QfFuncField Stage3.K13) r) hrK)
        rw [ordAt_fin_algebraMap cuspPlace1_K13 hr0]
        have hfin : FiniteMultiplicity cuspPlace1_K13.asIdeal (Ideal.span ({r} : Set (QfAffRing Stage3.K13))) :=
          FiniteMultiplicity.of_prime_left cuspPlace1_K13.prime (mt Ideal.span_singleton_eq_bot.mp hr0)
        have hge1 : 1 ≤ multiplicity cuspPlace1_K13.asIdeal (Ideal.span ({r} : Set (QfAffRing Stage3.K13))) := by
          rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
            Ideal.span_singleton_le_iff_mem]
          exact hr
        omega
    change affToR r ∈ Ideal.comap (algebraMap R S) W.asIdeal
    rwa [t2Prime_comap_eq_maximalIdeal v W]
  obtain ⟨t, hf1_t, hZr_ne, hxL_eq, hyL_eq, hden_aff_ne, hp3_aff_ne⟩ :=
    cusp_affToL_coords affToL haffToL_ker
  set Xc : L := Stage3.XrPoly.eval₂ ψ t
  set Yc : L := Stage3.YrPoly.eval₂ ψ t
  set Zc : L := Stage3.ZrPoly.eval₂ ψ t
  have hden_unit_R : IsUnit (affToR (t2Den (affX Stage3.K13) (affY Stage3.K13) 1)) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    have h0 : affToL (t2Den (affX Stage3.K13) (affY Stage3.K13) 1) = 0 := by
      change Ideal.Quotient.mk W.asIdeal (algebraMap R S (affToR _)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      change affToR _ ∈ Ideal.comap (algebraMap R S) W.asIdeal
      rwa [t2Prime_comap_eq_maximalIdeal v W]
    exact hden_aff_ne h0
  have hp3_unit_R : IsUnit (affToR (t2P3 (affX Stage3.K13) (affY Stage3.K13) 1)) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    have h0 : affToL (t2P3 (affX Stage3.K13) (affY Stage3.K13) 1) = 0 := by
      change Ideal.Quotient.mk W.asIdeal (algebraMap R S (affToR _)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      change affToR _ ∈ Ideal.comap (algebraMap R S) W.asIdeal
      rwa [t2Prime_comap_eq_maximalIdeal v W]
    exact hp3_aff_ne h0
  rcases hden_unit_R.exists_right_inv with ⟨denInv, hden_mul⟩
  rcases hp3_unit_R.exists_right_inv with ⟨p3Inv, hp3_mul⟩
  let c1R : R := affToR (t2E1z (affX Stage3.K13) (affY Stage3.K13) 1) * denInv
  let c2R : R := affToR (t2E2z (affX Stage3.K13) (affY Stage3.K13) 1) * denInv
  let c3R : R := affToR (t2E3z (affX Stage3.K13) (affY Stage3.K13) 1) * denInv
  have hdenInv_val : denInv.val = (t2Den (affXK Stage3.K13) (affYK Stage3.K13) 1)⁻¹ := by
    have hdm : (affToR (t2Den (affX Stage3.K13) (affY Stage3.K13) 1)).val * denInv.val = 1 :=
      congrArg Subtype.val hden_mul
    have hdv : (affToR (t2Den (affX Stage3.K13) (affY Stage3.K13) 1)).val =
        t2Den (affXK Stage3.K13) (affYK Stage3.K13) 1 := by
      change algebraMap (QfAffRing Stage3.K13) (QfFuncField Stage3.K13) (t2Den (affX Stage3.K13) (affY Stage3.K13) 1) = _
      rw [map_t2Den_hp, map_one]; rfl
    rw [hdv] at hdm; exact eq_inv_of_mul_eq_one_right hdm
  have hp3Inv_val : p3Inv.val = (t2P3 (affXK Stage3.K13) (affYK Stage3.K13) 1)⁻¹ := by
    have hdm : (affToR (t2P3 (affX Stage3.K13) (affY Stage3.K13) 1)).val * p3Inv.val = 1 :=
      congrArg Subtype.val hp3_mul
    have hdv : (affToR (t2P3 (affX Stage3.K13) (affY Stage3.K13) 1)).val =
        t2P3 (affXK Stage3.K13) (affYK Stage3.K13) 1 := by
      change algebraMap (QfAffRing Stage3.K13) (QfFuncField Stage3.K13) (t2P3 (affX Stage3.K13) (affY Stage3.K13) 1) = _
      rw [map_t2P3_hp, map_one]; rfl
    rw [hdv] at hdm; exact eq_inv_of_mul_eq_one_right hdm
  have hc1v : c1R.val = t2E1z (affXK Stage3.K13) (affYK Stage3.K13) 1 / t2Den (affXK Stage3.K13) (affYK Stage3.K13) 1 := by
    change (affToR _).val * denInv.val = _; rw [hdenInv_val, ← div_eq_mul_inv]; congr 1
    change algebraMap (QfAffRing Stage3.K13) (QfFuncField Stage3.K13) (t2E1z _ _ _) = _; rw [map_t2E1z_hp, map_one]; rfl
  have hc2v : c2R.val = t2E2z (affXK Stage3.K13) (affYK Stage3.K13) 1 / t2Den (affXK Stage3.K13) (affYK Stage3.K13) 1 := by
    change (affToR _).val * denInv.val = _; rw [hdenInv_val, ← div_eq_mul_inv]; congr 1
    change algebraMap (QfAffRing Stage3.K13) (QfFuncField Stage3.K13) (t2E2z _ _ _) = _; rw [map_t2E2z_hp, map_one]; rfl
  have hc3v : c3R.val = t2E3z (affXK Stage3.K13) (affYK Stage3.K13) 1 / t2Den (affXK Stage3.K13) (affYK Stage3.K13) 1 := by
    change (affToR _).val * denInv.val = _; rw [hdenInv_val, ← div_eq_mul_inv]; congr 1
    change algebraMap (QfAffRing Stage3.K13) (QfFuncField Stage3.K13) (t2E3z _ _ _) = _; rw [map_t2E3z_hp, map_one]; rfl
  have hz_int : t2ZRoot Stage3.K13 ∈ S :=
    t2ZRoot_mem_t2IntRing_of_coeffs v c1R c2R c3R hc1v hc2v hc3v
  let zT : S := ⟨t2ZRoot Stage3.K13, hz_int⟩
  let yT : S := -(algebraMap R S (affToR (t2P0 (affX Stage3.K13) (affY Stage3.K13) 1) * p3Inv) +
    algebraMap R S (affToR (t2P1 (affX Stage3.K13) (affY Stage3.K13) 1) * p3Inv) * zT +
    algebraMap R S (affToR (t2P2 (affX Stage3.K13) (affY Stage3.K13) 1) * p3Inv) * zT ^ 2)
  have hyT_val : yT.val = t2YRoot Stage3.K13 := by
    have hp0v : (affToR (t2P0 (affX Stage3.K13) (affY Stage3.K13) 1) * p3Inv).val =
        t2P0 (affXK Stage3.K13) (affYK Stage3.K13) 1 / t2P3 (affXK Stage3.K13) (affYK Stage3.K13) 1 := by
      change (affToR _).val * p3Inv.val = _; rw [hp3Inv_val, ← div_eq_mul_inv]; congr 1
      change algebraMap (QfAffRing Stage3.K13) (QfFuncField Stage3.K13) (t2P0 _ _ _) = _; rw [map_t2P0_hp, map_one]; rfl
    have hp1v : (affToR (t2P1 (affX Stage3.K13) (affY Stage3.K13) 1) * p3Inv).val =
        t2P1 (affXK Stage3.K13) (affYK Stage3.K13) 1 / t2P3 (affXK Stage3.K13) (affYK Stage3.K13) 1 := by
      change (affToR _).val * p3Inv.val = _; rw [hp3Inv_val, ← div_eq_mul_inv]; congr 1
      change algebraMap (QfAffRing Stage3.K13) (QfFuncField Stage3.K13) (t2P1 _ _ _) = _; rw [map_t2P1_hp, map_one]; rfl
    have hp2v : (affToR (t2P2 (affX Stage3.K13) (affY Stage3.K13) 1) * p3Inv).val =
        t2P2 (affXK Stage3.K13) (affYK Stage3.K13) 1 / t2P3 (affXK Stage3.K13) (affYK Stage3.K13) 1 := by
      change (affToR _).val * p3Inv.val = _; rw [hp3Inv_val, ← div_eq_mul_inv]; congr 1
      change algebraMap (QfAffRing Stage3.K13) (QfFuncField Stage3.K13) (t2P2 _ _ _) = _; rw [map_t2P2_hp, map_one]; rfl
    have halgR : ∀ r : R, algebraMap (placeValRing v) (QfFuncField Stage3.K13) r = r.val := fun _ => rfl
    change -(t2Proj1 Stage3.K13 (algebraMap (placeValRing v) (QfFuncField Stage3.K13) _) +
      t2Proj1 Stage3.K13 (algebraMap (placeValRing v) (QfFuncField Stage3.K13) _) * t2ZRoot Stage3.K13 +
      t2Proj1 Stage3.K13 (algebraMap (placeValRing v) (QfFuncField Stage3.K13) _) * t2ZRoot Stage3.K13 ^ 2) =
      t2YRoot Stage3.K13
    simp only [halgR]
    rw [hp0v, hp1v, hp2v]
    have hyrel := t2YRel_t2YRoot Stage3.K13; unfold t2YRel at hyrel
    have hp3' : t2Proj1 Stage3.K13 (t2P3 (affXK Stage3.K13) (affYK Stage3.K13) 1) ≠ 0 :=
      fun h0 => t2P3K_ne_zero Stage3.K13 ((t2Proj1 Stage3.K13).injective (by rwa [map_zero]))
    apply mul_left_cancel₀ hp3'
    simp only [mul_neg, mul_add, ← mul_assoc, ← map_mul]
    rw [mul_div_cancel₀ _ (t2P3K_ne_zero Stage3.K13), mul_div_cancel₀ _ (t2P3K_ne_zero Stage3.K13),
      mul_div_cancel₀ _ (t2P3K_ne_zero Stage3.K13)]
    rw [show t2Proj1 Stage3.K13 (t2P0 (affXK Stage3.K13) (affYK Stage3.K13) 1) =
          t2P0 (t2Proj1 Stage3.K13 (affXK Stage3.K13)) (t2Proj1 Stage3.K13 (affYK Stage3.K13)) 1 by
        simpa using map_t2P0_hp (t2Proj1 Stage3.K13).toRingHom (affXK Stage3.K13) (affYK Stage3.K13) 1,
      show t2Proj1 Stage3.K13 (t2P1 (affXK Stage3.K13) (affYK Stage3.K13) 1) =
          t2P1 (t2Proj1 Stage3.K13 (affXK Stage3.K13)) (t2Proj1 Stage3.K13 (affYK Stage3.K13)) 1 by
        simpa using map_t2P1_hp (t2Proj1 Stage3.K13).toRingHom (affXK Stage3.K13) (affYK Stage3.K13) 1,
      show t2Proj1 Stage3.K13 (t2P2 (affXK Stage3.K13) (affYK Stage3.K13) 1) =
          t2P2 (t2Proj1 Stage3.K13 (affXK Stage3.K13)) (t2Proj1 Stage3.K13 (affYK Stage3.K13)) 1 by
        simpa using map_t2P2_hp (t2Proj1 Stage3.K13).toRingHom (affXK Stage3.K13) (affYK Stage3.K13) 1,
      show t2Proj1 Stage3.K13 (t2P3 (affXK Stage3.K13) (affYK Stage3.K13) 1) =
          t2P3 (t2Proj1 Stage3.K13 (affXK Stage3.K13)) (t2Proj1 Stage3.K13 (affYK Stage3.K13)) 1 by
        simpa using map_t2P3_hp (t2Proj1 Stage3.K13).toRingHom (affXK Stage3.K13) (affYK Stage3.K13) 1]
    linear_combination -hyrel
  let mkW : S →ₐ[Stage3.K13] L := Ideal.Quotient.mkₐ Stage3.K13 W.asIdeal
  let zBar : L := mkW zT
  let yBar : L := mkW yT
  have hmk_aff : ∀ q : QfAffRing Stage3.K13, mkW.toRingHom (algebraMap R S (affToR q)) = affToL q :=
    fun _ => rfl
  have hmk_z : mkW.toRingHom zT = zBar := rfl
  have hmk_y : mkW.toRingHom yT = yBar := rfl
  have hmap_aff : ∀ q : QfAffRing Stage3.K13, affToL.toRingHom q = affToL q := fun _ => rfl
  have hcub_raw : t2Den (affToL (affX Stage3.K13)) (affToL (affY Stage3.K13)) 1 * zBar ^ 3 -
      t2E1z (affToL (affX Stage3.K13)) (affToL (affY Stage3.K13)) 1 * zBar ^ 2 +
      t2E2z (affToL (affX Stage3.K13)) (affToL (affY Stage3.K13)) 1 * zBar -
      t2E3z (affToL (affX Stage3.K13)) (affToL (affY Stage3.K13)) 1 = 0 := by
    have h0S : algebraMap R S (affToR (t2Den (affX Stage3.K13) (affY Stage3.K13) 1)) * zT ^ 3 -
        algebraMap R S (affToR (t2E1z (affX Stage3.K13) (affY Stage3.K13) 1)) * zT ^ 2 +
        algebraMap R S (affToR (t2E2z (affX Stage3.K13) (affY Stage3.K13) 1)) * zT -
        algebraMap R S (affToR (t2E3z (affX Stage3.K13) (affY Stage3.K13) 1)) = 0 := by
      apply Subtype.ext
      have h1 : ∀ (P : ∀ {A : Type _} [CommRing A], A → A → A → A)
          (hP : ∀ {A B : Type _} [CommRing A] [CommRing B] (f : A →+* B) (a b c : A), f (P a b c) = P (f a) (f b) (f c)),
          (algebraMap R S (affToR (P (affX Stage3.K13) (affY Stage3.K13) 1))).val =
            t2Proj1 Stage3.K13 (P (affXK Stage3.K13) (affYK Stage3.K13) 1) := fun P hP => by
        change t2Proj1 Stage3.K13 (algebraMap (QfAffRing Stage3.K13) (QfFuncField Stage3.K13) (P _ _ _)) = _
        rw [hP, map_one]; rfl
      simp only [Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, ZeroMemClass.coe_zero,
        h1 _ (fun f => map_t2Den_hp f), h1 _ (fun f => map_t2E1z_hp f),
        h1 _ (fun f => map_t2E2z_hp f), h1 _ (fun f => map_t2E3z_hp f)]
      rw [show t2Proj1 Stage3.K13 (t2Den (affXK Stage3.K13) (affYK Stage3.K13) 1) =
            t2Den (t2Proj1 Stage3.K13 (affXK Stage3.K13)) (t2Proj1 Stage3.K13 (affYK Stage3.K13)) 1 by
          simpa using map_t2Den_hp (t2Proj1 Stage3.K13).toRingHom (affXK Stage3.K13) (affYK Stage3.K13) 1,
        show t2Proj1 Stage3.K13 (t2E1z (affXK Stage3.K13) (affYK Stage3.K13) 1) =
            t2E1z (t2Proj1 Stage3.K13 (affXK Stage3.K13)) (t2Proj1 Stage3.K13 (affYK Stage3.K13)) 1 by
          simpa using map_t2E1z_hp (t2Proj1 Stage3.K13).toRingHom (affXK Stage3.K13) (affYK Stage3.K13) 1,
        show t2Proj1 Stage3.K13 (t2E2z (affXK Stage3.K13) (affYK Stage3.K13) 1) =
            t2E2z (t2Proj1 Stage3.K13 (affXK Stage3.K13)) (t2Proj1 Stage3.K13 (affYK Stage3.K13)) 1 by
          simpa using map_t2E2z_hp (t2Proj1 Stage3.K13).toRingHom (affXK Stage3.K13) (affYK Stage3.K13) 1,
        show t2Proj1 Stage3.K13 (t2E3z (affXK Stage3.K13) (affYK Stage3.K13) 1) =
            t2E3z (t2Proj1 Stage3.K13 (affXK Stage3.K13)) (t2Proj1 Stage3.K13 (affYK Stage3.K13)) 1 by
          simpa using map_t2E3z_hp (t2Proj1 Stage3.K13).toRingHom (affXK Stage3.K13) (affYK Stage3.K13) 1]
      exact t2Cubic_t2ZRoot Stage3.K13
    have h0L := map_cubic_zero_ring mkW.toRingHom _ _ _ _ zT h0S
    rw [hmk_aff, hmk_aff, hmk_aff, hmk_aff, hmk_z] at h0L
    have hd : affToL (t2Den (affX Stage3.K13) (affY Stage3.K13) 1) =
        t2Den (affToL (affX Stage3.K13)) (affToL (affY Stage3.K13)) 1 := by
      rw [← hmap_aff, map_t2Den_hp, map_one, hmap_aff, hmap_aff]
    have he1 : affToL (t2E1z (affX Stage3.K13) (affY Stage3.K13) 1) =
        t2E1z (affToL (affX Stage3.K13)) (affToL (affY Stage3.K13)) 1 := by
      rw [← hmap_aff, map_t2E1z_hp, map_one, hmap_aff, hmap_aff]
    have he2 : affToL (t2E2z (affX Stage3.K13) (affY Stage3.K13) 1) =
        t2E2z (affToL (affX Stage3.K13)) (affToL (affY Stage3.K13)) 1 := by
      rw [← hmap_aff, map_t2E2z_hp, map_one, hmap_aff, hmap_aff]
    have he3 : affToL (t2E3z (affX Stage3.K13) (affY Stage3.K13) 1) =
        t2E3z (affToL (affX Stage3.K13)) (affToL (affY Stage3.K13)) 1 := by
      rw [← hmap_aff, map_t2E3z_hp, map_one, hmap_aff, hmap_aff]
    rw [hd, he1, he2, he3] at h0L
    exact h0L
  have hyrel_raw : t2P0 (affToL (affX Stage3.K13)) (affToL (affY Stage3.K13)) 1 +
      t2P1 (affToL (affX Stage3.K13)) (affToL (affY Stage3.K13)) 1 * zBar +
      t2P2 (affToL (affX Stage3.K13)) (affToL (affY Stage3.K13)) 1 * zBar ^ 2 +
      t2P3 (affToL (affX Stage3.K13)) (affToL (affY Stage3.K13)) 1 * yBar = 0 := by
    have h0S : algebraMap R S (affToR (t2P0 (affX Stage3.K13) (affY Stage3.K13) 1)) +
        algebraMap R S (affToR (t2P1 (affX Stage3.K13) (affY Stage3.K13) 1)) * zT +
        algebraMap R S (affToR (t2P2 (affX Stage3.K13) (affY Stage3.K13) 1)) * zT ^ 2 +
        algebraMap R S (affToR (t2P3 (affX Stage3.K13) (affY Stage3.K13) 1)) * yT = 0 := by
      apply Subtype.ext
      have h1 : ∀ (P : ∀ {A : Type _} [CommRing A], A → A → A → A)
          (hP : ∀ {A B : Type _} [CommRing A] [CommRing B] (f : A →+* B) (a b c : A), f (P a b c) = P (f a) (f b) (f c)),
          (algebraMap R S (affToR (P (affX Stage3.K13) (affY Stage3.K13) 1))).val =
            t2Proj1 Stage3.K13 (P (affXK Stage3.K13) (affYK Stage3.K13) 1) := fun P hP => by
        change t2Proj1 Stage3.K13 (algebraMap (QfAffRing Stage3.K13) (QfFuncField Stage3.K13) (P _ _ _)) = _
        rw [hP, map_one]; rfl
      simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, ZeroMemClass.coe_zero, hyT_val,
        h1 _ (fun f => map_t2P0_hp f), h1 _ (fun f => map_t2P1_hp f),
        h1 _ (fun f => map_t2P2_hp f), h1 _ (fun f => map_t2P3_hp f)]
      rw [show t2Proj1 Stage3.K13 (t2P0 (affXK Stage3.K13) (affYK Stage3.K13) 1) =
            t2P0 (t2Proj1 Stage3.K13 (affXK Stage3.K13)) (t2Proj1 Stage3.K13 (affYK Stage3.K13)) 1 by
          simpa using map_t2P0_hp (t2Proj1 Stage3.K13).toRingHom (affXK Stage3.K13) (affYK Stage3.K13) 1,
        show t2Proj1 Stage3.K13 (t2P1 (affXK Stage3.K13) (affYK Stage3.K13) 1) =
            t2P1 (t2Proj1 Stage3.K13 (affXK Stage3.K13)) (t2Proj1 Stage3.K13 (affYK Stage3.K13)) 1 by
          simpa using map_t2P1_hp (t2Proj1 Stage3.K13).toRingHom (affXK Stage3.K13) (affYK Stage3.K13) 1,
        show t2Proj1 Stage3.K13 (t2P2 (affXK Stage3.K13) (affYK Stage3.K13) 1) =
            t2P2 (t2Proj1 Stage3.K13 (affXK Stage3.K13)) (t2Proj1 Stage3.K13 (affYK Stage3.K13)) 1 by
          simpa using map_t2P2_hp (t2Proj1 Stage3.K13).toRingHom (affXK Stage3.K13) (affYK Stage3.K13) 1,
        show t2Proj1 Stage3.K13 (t2P3 (affXK Stage3.K13) (affYK Stage3.K13) 1) =
            t2P3 (t2Proj1 Stage3.K13 (affXK Stage3.K13)) (t2Proj1 Stage3.K13 (affYK Stage3.K13)) 1 by
          simpa using map_t2P3_hp (t2Proj1 Stage3.K13).toRingHom (affXK Stage3.K13) (affYK Stage3.K13) 1]
      exact t2YRel_t2YRoot Stage3.K13
    have h0L := map_yrel_zero_ring mkW.toRingHom _ _ _ _ yT zT h0S
    rw [hmk_aff, hmk_aff, hmk_aff, hmk_aff, hmk_z, hmk_y] at h0L
    have hp0 : affToL (t2P0 (affX Stage3.K13) (affY Stage3.K13) 1) =
        t2P0 (affToL (affX Stage3.K13)) (affToL (affY Stage3.K13)) 1 := by
      rw [← hmap_aff, map_t2P0_hp, map_one, hmap_aff, hmap_aff]
    have hp1 : affToL (t2P1 (affX Stage3.K13) (affY Stage3.K13) 1) =
        t2P1 (affToL (affX Stage3.K13)) (affToL (affY Stage3.K13)) 1 := by
      rw [← hmap_aff, map_t2P1_hp, map_one, hmap_aff, hmap_aff]
    have hp2 : affToL (t2P2 (affX Stage3.K13) (affY Stage3.K13) 1) =
        t2P2 (affToL (affX Stage3.K13)) (affToL (affY Stage3.K13)) 1 := by
      rw [← hmap_aff, map_t2P2_hp, map_one, hmap_aff, hmap_aff]
    have hp3 : affToL (t2P3 (affX Stage3.K13) (affY Stage3.K13) 1) =
        t2P3 (affToL (affX Stage3.K13)) (affToL (affY Stage3.K13)) 1 := by
      rw [← hmap_aff, map_t2P3_hp, map_one, hmap_aff, hmap_aff]
    rw [hp0, hp1, hp2, hp3] at h0L
    exact h0L
  obtain ⟨hcub_zBar, hyrel_bar⟩ := t2Cubic_yRel_scale hZr_ne hxL_eq hyL_eq hcub_raw hyrel_raw
  obtain ⟨hzBar_ne, hC2_py, hC2_xy⟩ := cusp_branch_to_C2 φ hf1_t hcub_zBar hyrel_bar
  have hzT_nmem : zT ∉ W.asIdeal := fun hmem => hzBar_ne (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  have hzT_ord0 : t2OrdAt v W (Units.mk0 (t2ZRoot Stage3.K13) (t2ZRoot_ne_zero Stage3.K13)) = 0 := by
    have hzT0 : zT ≠ 0 := fun h0 => t2ZRoot_ne_zero Stage3.K13 (congrArg Subtype.val h0)
    change t2OrdAt v W (Units.mk0 zT.val _) = 0
    rw [t2OrdAt_val v W hzT0]
    have hndvd : ¬ W.asIdeal ∣ Ideal.span ({zT} : Set S) := by
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hzT_nmem
    rw [multiplicity_eq_zero_of_not_dvd hndvd]; rfl
  have hX_nn : 0 ≤ t2OrdAt v W (t2Proj2U Stage3.K13 (Units.mk0 (affXK Stage3.K13) (affXK_ne_zero Stage3.K13))) := by
    have hu : t2Proj2U Stage3.K13 (Units.mk0 (affXK Stage3.K13) (affXK_ne_zero Stage3.K13)) =
        (Units.mk0 (t2ZRoot Stage3.K13) (t2ZRoot_ne_zero Stage3.K13))⁻¹ := by
      ext; change t2Proj2 Stage3.K13 (affXK Stage3.K13) = (t2ZRoot Stage3.K13)⁻¹; rw [t2Proj2_affXK]
    rw [hu, t2OrdAt_inv, hzT_ord0, neg_zero]
  have hY_nn : 0 ≤ t2OrdAt v W (t2Proj2U Stage3.K13 (Units.mk0 (affYK Stage3.K13) (affYK_ne_zero Stage3.K13))) := by
    have hyT0 : yT ≠ 0 := fun h0 => by
      have h1 : t2YRoot Stage3.K13 = 0 := by rw [← hyT_val, h0]; rfl
      exact affYK_ne_zero Stage3.K13 ((t2Proj2 Stage3.K13).injective (by
        change t2Proj2 Stage3.K13 (affYK Stage3.K13) = t2Proj2 Stage3.K13 0; rw [t2Proj2_affYK, h1, zero_div, map_zero]))
    have hu : t2Proj2U Stage3.K13 (Units.mk0 (affYK Stage3.K13) (affYK_ne_zero Stage3.K13)) =
        Units.mk0 yT.val (fun h0 => hyT0 (Subtype.ext h0)) /
          Units.mk0 (t2ZRoot Stage3.K13) (t2ZRoot_ne_zero Stage3.K13) := by
      ext; change t2Proj2 Stage3.K13 (affYK Stage3.K13) = yT.val / t2ZRoot Stage3.K13
      rw [t2Proj2_affYK, hyT_val]
    rw [hu, t2OrdAt_div, hzT_ord0, sub_zero, t2OrdAt_val v W hyT0]; exact Nat.cast_nonneg _
  refine t2Proj2Place_eq_fin_of_ideal v W cuspPlace2_K13 hX_nn hY_nn fun r hr hr0 => ?_
  let ψ2 : CuspRing (Stage3.K13.ofOK.comp Stage3.OK13.conj.toRingHom) →ₐ[Stage3.K13] L :=
    Ideal.Quotient.liftₐ _ (Polynomial.aeval (yBar / zBar)) (fun p hp => by
      rw [Ideal.mem_span_singleton] at hp; rcases hp with ⟨u, rfl⟩
      rw [map_mul, Polynomial.aeval_def, hC2_py, zero_mul])
  let ev2 : QfAffRing Stage3.K13 →ₐ[Stage3.K13] L :=
    ψ2.comp (cuspEv (Stage3.K13.ofOK.comp Stage3.OK13.conj.toRingHom))
  have hev2_X : ev2 (affX Stage3.K13) = (mkW zT)⁻¹ := by
    change ψ2 (cuspEv _ (affX Stage3.K13)) = zBar⁻¹
    rw [cuspEv_affX]; change Polynomial.aeval (yBar / zBar) _ = _; rw [Polynomial.aeval_def, hC2_xy]
  have hev2_Y : ev2 (affY Stage3.K13) = mkW yT / mkW zT := by
    change ψ2 (cuspEv _ (affY Stage3.K13)) = yBar / zBar
    rw [cuspEv_affY]; change Polynomial.aeval (yBar / zBar) Polynomial.X = _; simp
  let ιS : S →ₐ[Stage3.K13] T2FuncField Stage3.K13 :=
    { toRingHom := S.val.toRingHom
      commutes' := fun c => rfl }
  rcases exists_mul_pow_in_S_of_proj2 ιS mkW ev2 zT yT rfl hyT_val hzBar_ne hev2_X hev2_Y r with
    ⟨m, aS, haS, hmk⟩
  have hr_ev0 : ev2 r = 0 := by
    change ψ2 (cuspEv (Stage3.K13.ofOK.comp Stage3.OK13.conj.toRingHom) r) = 0
    have h0 : cuspEv (Stage3.K13.ofOK.comp Stage3.OK13.conj.toRingHom) r = 0 := hr
    rw [h0, map_zero]
  rw [hr_ev0, mul_zero] at hmk
  have haS_mem : aS ∈ W.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp hmk
  have hrK : algebraMap (QfAffRing Stage3.K13) (QfFuncField Stage3.K13) r ≠ 0 :=
    fun h0 => hr0 (affToFuncField_injective Stage3.K13 (by rwa [map_zero]))
  have haS_ne : aS ≠ 0 := by
    intro h0
    have h1 : t2ZRoot Stage3.K13 ^ m * t2Proj2 Stage3.K13 (algebraMap (QfAffRing Stage3.K13) (QfFuncField Stage3.K13) r) = 0 := by
      rw [← haS, h0]; rfl
    rcases mul_eq_zero.mp h1 with hzm | hrt
    · exact pow_ne_zero m (t2ZRoot_ne_zero Stage3.K13) hzm
    · exact hrK ((t2Proj2 Stage3.K13).injective (by
        change t2Proj2 Stage3.K13 (algebraMap (QfAffRing Stage3.K13) (QfFuncField Stage3.K13) r) = t2Proj2 Stage3.K13 0
        rw [hrt, map_zero]))
  have haS_pos : 0 < t2OrdAt v W (Units.mk0 aS.val (fun h0 => haS_ne (Subtype.ext h0))) := by
    rw [t2OrdAt_val v W haS_ne]
    have hfin : FiniteMultiplicity W.asIdeal (Ideal.span ({aS} : Set S)) :=
      FiniteMultiplicity.of_prime_left W.prime (mt Ideal.span_singleton_eq_bot.mp haS_ne)
    have hge1 : 1 ≤ multiplicity W.asIdeal (Ideal.span ({aS} : Set S)) := by
      rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
        Ideal.span_singleton_le_iff_mem]
      exact haS_mem
    omega
  have hu : Units.mk0 aS.val (fun h0 => haS_ne (Subtype.ext h0)) =
      (Units.mk0 (t2ZRoot Stage3.K13) (t2ZRoot_ne_zero Stage3.K13)) ^ m *
        t2Proj2U Stage3.K13 (Units.mk0 _ hrK) := by
    ext; exact haS
  rw [hu, t2OrdAt_mul, t2OrdAt_pow, hzT_ord0, mul_zero, zero_add] at haS_pos
  exact haS_pos

/-- **Exact Conjugate Cusp Eigenvector `T₂(C₂) = 3 C₁`** in `Div K13`! -/
theorem T2Div_cuspDiv2_K13 :
    T2Div (cuspDiv2 Stage3.K13.ofOK) = (3 : ℤ) • cuspDiv1 Stage3.K13.ofOK := by
  have h1 := congrArg (mapDiv Stage3.K13.sigma.toRingHom) T2Div_cuspDiv1_K13
  rw [mapDiv_T2Div, map_zsmul] at h1
  have hsig1 : mapDiv Stage3.K13.sigma.toRingHom (cuspDiv1 Stage3.K13.ofOK) =
      cuspDiv2 Stage3.K13.ofOK := by
    have hred1 := redDiv_OK13_cuspDiv1 (Stage3.K13.ofOK.comp Stage3.OK13.conj.toRingHom)
    have hred2 := redDiv_OK13_cuspDiv1 Stage3.K13.ofOK
    have h_eq_ring : Stage3.K13.sigma.toRingHom.comp Stage3.K13.ofOK =
        Stage3.K13.ofOK.comp Stage3.OK13.conj.toRingHom :=
      RingHom.ext fun x => Stage3.K13.sigma_ofOK x
    rw [← hred2, redDiv_OK13, ← specDiv_comp_mapDiv (R := Stage3.OK13) Stage3.K13.ofOK Stage3.K13.sigma.toRingHom,
      h_eq_ring]
    exact hred1
  have hsig2 : mapDiv Stage3.K13.sigma.toRingHom (cuspDiv2 Stage3.K13.ofOK) =
      cuspDiv1 Stage3.K13.ofOK := by
    rw [← hsig1, ← mapDiv_comp]
    have hinv : Stage3.K13.sigma.toRingHom.comp Stage3.K13.sigma.toRingHom = RingHom.id Stage3.K13 :=
      RingHom.ext fun x => Stage3.K13.sigma_sigma x
    rw [hinv, mapDiv_id]
  rwa [hsig1, hsig2] at h1

theorem mkPic0_zsmul {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (n : ℤ) {D : Div F} (hD : degDiv D = 0) :
    mkPic0 (n • D) (by rw [map_zsmul, hD, smul_zero]) = n • mkPic0 D hD := by
  change (QuotientAddGroup.mk' (Prin F)) (n • (⟨D, hD⟩ : Div0 F)) = n • (QuotientAddGroup.mk' (Prin F)) ⟨D, hD⟩
  exact map_zsmul (QuotientAddGroup.mk' (Prin F)) n ⟨D, hD⟩

theorem T2Endo_cuspDiffPic0_K13 :
    T2Endo (cuspDiffPic0 Stage3.K13.ofOK) = (-3 : ℤ) • cuspDiffPic0 Stage3.K13.ofOK := by
  unfold cuspDiffPic0
  rw [T2Endo_mkPic0, ← mkPic0_zsmul]
  congr 1
  rw [map_sub, T2Div_cuspDiv1_K13, T2Div_cuspDiv2_K13, zsmul_sub, neg_zsmul]
  abel

theorem pi7Endo_cuspDiffPic0_K13 :
    pi7Endo (cuspDiffPic0 Stage3.K13.ofOK) = 0 := by
  rw [pi7Endo_apply, T2Endo_cuspDiffPic0_K13, neg_zsmul, neg_add_cancel]

end Stage2
end BdmtvSplitCartan13
