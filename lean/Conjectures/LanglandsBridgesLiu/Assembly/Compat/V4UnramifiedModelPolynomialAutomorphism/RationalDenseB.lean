-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.RationalDenseB.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 cc40d19c6866ae52e05528cfb25eb67b1497345ceba9e8b31028f8ed03200e4a.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.RationalDenseA
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.ModelExtend
import Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.IdealDescent
import Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.OriginSliceTools
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.FiberLift
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.AffineChart
import Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.NewtonOrigin

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing Filter Topology

/-- Helper: every element of `K₀ = AlgebraicClosure (ZMod p)` embeds separably into any
characteristic-`p` field `B` over `F`. -/
private lemma isSeparable_of_alg_zmod {p : ℕ} [Fact p.Prime] {F B : Type}
    [Field F] [CharP F p] [Field B] [Algebra F B]
    (ι : AlgebraicClosure (ZMod p) →+* B) (α : AlgebraicClosure (ZMod p)) :
    IsSeparable F (ι α) := by
  haveI : CharP B p := charP_of_injective_ringHom (algebraMap F B).injective p
  letI : Algebra (ZMod p) F := (ZMod.castHom (dvd_refl p) F).toAlgebra
  letI : Algebra (ZMod p) B := (ZMod.castHom (dvd_refl p) B).toAlgebra
  have hcomp : ι.comp (algebraMap (ZMod p) _) = algebraMap (ZMod p) B :=
    RingHom.ext fun x => by
      have h1 : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) x = (x.val : AlgebraicClosure (ZMod p)) := by
        rw [← map_natCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))), ZMod.natCast_zmod_val]
      have h2 : algebraMap (ZMod p) B x = (x.val : B) := by
        rw [← map_natCast (algebraMap (ZMod p) B), ZMod.natCast_zmod_val]
      rw [RingHom.comp_apply, h1, map_natCast, h2]
  let q : Polynomial (ZMod p) := minpoly (ZMod p) α
  have hq_sep : q.Separable := Algebra.IsSeparable.isSeparable (ZMod p) α
  have hq_ev : Polynomial.aeval (ι α) (q.map (algebraMap (ZMod p) F)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hc : (algebraMap F B).comp (algebraMap (ZMod p) F) = algebraMap (ZMod p) B :=
      RingHom.ext fun x => by
        have h1 : algebraMap (ZMod p) F x = (x.val : F) := by
          rw [← map_natCast (algebraMap (ZMod p) F), ZMod.natCast_zmod_val]
        have h2 : algebraMap (ZMod p) B x = (x.val : B) := by
          rw [← map_natCast (algebraMap (ZMod p) B), ZMod.natCast_zmod_val]
        rw [RingHom.comp_apply, h1, map_natCast, h2]
    rw [hc, ← hcomp, ← Polynomial.hom_eval₂]
    have h0 : Polynomial.aeval α q = 0 := minpoly.aeval (ZMod p) α
    rw [show Polynomial.eval₂ (algebraMap (ZMod p) _) α q = 0 from h0, map_zero]
  have hdvd : minpoly F (ι α) ∣ q.map (algebraMap (ZMod p) F) := minpoly.dvd F (ι α) hq_ev
  exact hq_sep.map.of_dvd hdvd

/-- Lift an `F`-algebra homomorphism `φ : E →ₐ[F] B` (with `B / F` algebraic and algebraically closed,
`E / F` algebraic) to an `F`-algebra automorphism `B ≃ₐ[F] B` extending `φ`. -/
private noncomputable def liftNormal_algEquiv {F E B : Type} [Field F] [Field E] [Field B]
    [Algebra F E] [Algebra F B] [Algebra E B] [IsScalarTower F E B]
    [Algebra.IsAlgebraic F E] [IsAlgClosure F B]
    (φ : E →ₐ[F] B) : B ≃ₐ[F] B :=
  by
  classical
  haveI : IsAlgClosed B := IsAlgClosure.isAlgClosed F
  haveI : Normal F B := IsAlgClosure.normal F B
  let gHom : B →ₐ[F] B := φ.liftNormal B
  have hg_surj : Function.Surjective gHom := fun y => by
    let p_y : Polynomial F := minpoly F y
    have hpy_ne : p_y.map (algebraMap F B) ≠ 0 :=
      Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := F) y))
    let R_y : Finset B := (p_y.map (algebraMap F B)).roots.toFinset
    have hmaps : Set.MapsTo gHom (R_y : Set B) (R_y : Set B) := fun x hx => by
      have hrx : Polynomial.aeval x p_y = 0 := by
        have := (Polynomial.mem_roots hpy_ne).mp (Multiset.mem_toFinset.mp hx)
        rwa [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at this
      have hrg : Polynomial.aeval (gHom x) p_y = 0 := by
        have := congrArg gHom hrx
        rwa [map_zero, ← Polynomial.aeval_algHom_apply] at this
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hpy_ne).mpr (by
          rwa [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap])))
    have hsurj_R : Set.SurjOn gHom (R_y : Set B) (R_y : Set B) :=
      Finset.surjOn_of_injOn_of_card_le gHom hmaps gHom.toRingHom.injective.injOn le_rfl
    have hy_mem : y ∈ (R_y : Set B) := Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hpy_ne).mpr (by
        rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]; exact minpoly.aeval F y)))
    obtain ⟨x, -, hx⟩ := hsurj_R hy_mem
    exact ⟨x, hx⟩
  exact AlgEquiv.ofBijective gHom ⟨gHom.toRingHom.injective, hg_surj⟩

private lemma minpoly_adjoin_gen_eq {M B : Type} [Field M] [Field B] [Algebra M B]
    {z : B} (hz : IsIntegral M z) :
    minpoly M (IntermediateField.adjoin.powerBasis hz).gen = minpoly M z := by
  let Mz := IntermediateField.adjoin M ({z} : Set B)
  let pb := IntermediateField.adjoin.powerBasis hz
  have hpb_g : Mz.val pb.gen = z := congrArg Subtype.val (IntermediateField.adjoin.powerBasis_gen hz)
  have hd1 : minpoly M pb.gen ∣ minpoly M z :=
    minpoly.dvd M pb.gen (Subtype.ext (by
      change Mz.val (Polynomial.aeval pb.gen (minpoly M z)) = 0
      rw [← Polynomial.aeval_algHom_apply, hpb_g]
      exact minpoly.aeval M z))
  have hd2 : minpoly M z ∣ minpoly M pb.gen :=
    minpoly.dvd M z (by
      have h := congrArg Mz.val (minpoly.aeval M pb.gen)
      rwa [map_zero, ← Polynomial.aeval_algHom_apply, hpb_g] at h)
  exact Polynomial.eq_of_monic_of_associated (minpoly.monic pb.isIntegral_gen) (minpoly.monic hz)
    (associated_of_dvd_dvd hd1 hd2)

/-- Given a finite Galois extension `M / F` inside `B = AlgebraicClosure F`, any element `z ∈ B`
that is separable over `F` and fixed by `M.fixingSubgroup` lies in `M`. -/
private lemma mem_of_isSeparable_fixed_by_fixingSubgroup {F B : Type}
    [Field F] [Field B] [Algebra F B] [IsAlgClosure F B]
    (M : IntermediateField F B) (z : B) (hz_sep : IsSeparable F z)
    (hfix : ∀ g ∈ M.fixingSubgroup, g z = z) : z ∈ M := by
  classical
  by_contra hnot
  haveI : IsAlgClosed B := IsAlgClosure.isAlgClosed F
  have hz_int : IsIntegral M z := Algebra.IsIntegral.isIntegral z
  let q : Polynomial M := minpoly M z
  have hq_sep : q.Separable :=
    (show (minpoly F z).Separable from hz_sep).map.of_dvd (minpoly.dvd M z (by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hc : (algebraMap M B).comp (algebraMap F M) = algebraMap F B :=
        IsScalarTower.algebraMap_eq F M B
      rw [hc]; exact minpoly.aeval F z))
  have hq_deg : 1 < q.natDegree := by
    by_contra hle; push Not at hle
    have hpos : 0 < q.natDegree := minpoly.natDegree_pos hz_int
    have h1 : q.natDegree = 1 := by omega
    have hmon := minpoly.monic hz_int
    have hlc : q.leadingCoeff = 1 := hmon.leadingCoeff
    have ha1 : q.coeff 1 = 1 := by
      have : q.leadingCoeff = q.coeff 1 := by rw [Polynomial.leadingCoeff, h1]
      exact this.symm.trans hlc
    have hc : q = Polynomial.X + Polynomial.C (q.coeff 0) := by
      ext k
      rcases k with _ | _ | k
      · simp
      · simp [ha1]
      · have h0' : q.coeff (k + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h0', Polynomial.coeff_add, Polynomial.coeff_X_of_ne_one (by omega),
          Polynomial.coeff_C_ne_zero (by omega), add_zero]
    have h0 := minpoly.aeval M z
    change Polynomial.aeval z q = 0 at h0
    rw [hc, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at h0
    have hz_eq : z = (-(q.coeff 0) : M).1 := by
      change z = algebraMap M B (-(q.coeff 0)); rw [map_neg]
      exact eq_neg_of_add_eq_zero_left h0
    exact hnot (hz_eq ▸ (-(q.coeff 0)).2)
  have hq_splits : (q.map (algebraMap M B)).Splits := IsAlgClosed.splits _
  have hcard_roots : (q.map (algebraMap M B)).roots.card = q.natDegree := by
    rw [← Polynomial.natDegree_map (algebraMap M B), hq_splits.natDegree_eq_card_roots]
  have hnodup : (q.map (algebraMap M B)).roots.Nodup :=
    Polynomial.nodup_roots hq_sep.map
  have hfin_card : (q.map (algebraMap M B)).roots.toFinset.card = q.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard_roots]
  have hz_mem : z ∈ (q.map (algebraMap M B)).roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hz_int)),
      Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval M z
  have hne_other : ((q.map (algebraMap M B)).roots.toFinset.erase z).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard_e := Finset.card_erase_of_mem hz_mem
    rw [hemp, Finset.card_empty, hfin_card] at hcard_e
    omega
  obtain ⟨z', hz'⟩ := hne_other
  have hz'_ne : z' ≠ z := Finset.ne_of_mem_erase hz'
  have hz'_root : Polynomial.aeval z' q = 0 := by
    have hr := Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hz')
    rwa [Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hz_int)),
      Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at hr
  -- Extend `M(z) ≃ₐ[M] M(z')` sending `z ↦ z'` to `g : B ≃ₐ[M] B`!
  let Mz := IntermediateField.adjoin M ({z} : Set B)
  let Mz' := IntermediateField.adjoin M ({z'} : Set B)
  have hz_int_M : IsIntegral M z := hz_int
  have hz'_int_M : IsIntegral M z' := Algebra.IsIntegral.isIntegral (R := M) z'
  let pb := IntermediateField.adjoin.powerBasis hz_int_M
  let pb' := IntermediateField.adjoin.powerBasis hz'_int_M
  have hmin_eq : minpoly M pb.gen = minpoly M pb'.gen := by
    rw [minpoly_adjoin_gen_eq hz_int_M, minpoly_adjoin_gen_eq hz'_int_M]
    exact minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hz_int_M) hz'_root (minpoly.monic hz_int_M)
  let e1 : Mz ≃ₐ[M] Mz' := pb.equivOfMinpoly pb' hmin_eq
  haveI : IsAlgClosure M B :=
    { isAlgClosed := IsAlgClosure.isAlgClosed F
      isAlgebraic := ⟨fun x => (IsIntegral.tower_top (Algebra.IsIntegral.isIntegral (R := F) x)).isAlgebraic⟩ }
  let φ : Mz →ₐ[M] B := Mz'.val.comp e1.toAlgHom
  let gM : B ≃ₐ[M] B := liftNormal_algEquiv φ
  let g : B ≃ₐ[F] B := gM.restrictScalars F
  have hg_fix : g ∈ M.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro m hm
    exact gM.commutes ⟨m, hm⟩
  have hgz : g z = z' := by
    have hcomm := AlgHom.liftNormal_commutes φ B ⟨z, IntermediateField.mem_adjoin_simple_self M z⟩
    have he1z : (e1 ⟨z, IntermediateField.mem_adjoin_simple_self M z⟩).1 = z' := by
      have : (⟨z, IntermediateField.mem_adjoin_simple_self M z⟩ : Mz) = pb.gen := rfl
      rw [this, PowerBasis.equivOfMinpoly_gen]; rfl
    exact hcomm.trans he1z
  exact hz'_ne (hgz.symm.trans (hfix g hg_fix))

/-- Extract the coordinate dual functionals `invE` for an `M`-basis `e` of `Matrix (Fin n) (Fin n) M`. -/
private lemma exists_dual_matrix_basis {M : Type} [Field M] {n : ℕ}
    (e : Fin (n * n) → Matrix (Fin n) (Fin n) M)
    (hspan : ∀ A : Matrix (Fin n) (Fin n) M, ∃ c : Fin (n * n) → M, A = ∑ a, c a • e a) :
    ∃ invE : Fin n → Fin n → Fin (n * n) → M,
      (∀ a b : Fin (n * n), ∑ i : Fin n, ∑ j : Fin n, invE i j a * e b i j = if a = b then 1 else 0) ∧
      (∀ (R : Type) [CommRing R] (φ : M →+* R) (A : Matrix (Fin n) (Fin n) R) (i j : Fin n),
        ∑ a : Fin (n * n), (∑ u : Fin n, ∑ v : Fin n, φ (invE u v a) * A u v) * φ (e a i j) = A i j) := by
  classical
  have hsp_top : Submodule.span M (Set.range e) = ⊤ := by
    apply le_antisymm le_top; intro A _
    obtain ⟨c, rfl⟩ := hspan A
    exact sum_mem fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hcard : Fintype.card (Fin (n * n)) = Module.finrank M (Matrix (Fin n) (Fin n) M) := by
    simp [Module.finrank_matrix, Fintype.card_fin]
  have hli : LinearIndependent M e :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hsp_top.ge hcard
  let B : Module.Basis (Fin (n * n)) M (Matrix (Fin n) (Fin n) M) := Module.Basis.mk hli hsp_top.ge
  let invE : Fin n → Fin n → Fin (n * n) → M := fun i j a => B.repr (Matrix.single i j 1) a
  have hdual : ∀ a b : Fin (n * n), ∑ i : Fin n, ∑ j : Fin n, invE i j a * e b i j =
      if a = b then 1 else 0 := fun a b => by
    have heq : e b = ∑ i : Fin n, ∑ j : Fin n, e b i j • Matrix.single i j (1 : M) := by
      ext u v; rw [Matrix.sum_apply, Finset.sum_eq_single u]
      · rw [Matrix.sum_apply, Finset.sum_eq_single v]
        · simp [Matrix.single_apply]
        · intro j _ hne; simp [Matrix.single_apply, hne]
        · intro h; exact (h (Finset.mem_univ v)).elim
      · intro i _ hne; rw [Matrix.sum_apply]
        exact Finset.sum_eq_zero fun j _ => by simp [Matrix.single_apply, hne]
      · intro h; exact (h (Finset.mem_univ u)).elim
    have hrep := congrArg (fun f => f a) (congrArg B.repr heq)
    have hLb : B.repr (e b) a = if a = b then 1 else 0 := by
      have : e b = B b := (Module.Basis.mk_apply hli hsp_top.ge b).symm
      rw [this, B.repr_self, Finsupp.single_apply]; by_cases hab : a = b <;> simp [hab, eq_comm]
    rw [hLb, map_sum] at hrep
    have hR : (∑ i : Fin n, B.repr (∑ j : Fin n, e b i j • Matrix.single i j (1 : M))) a =
        ∑ i : Fin n, ∑ j : Fin n, invE i j a * e b i j := by
      change (Finsupp.lapply (R := M) a) (∑ i : Fin n, B.repr (∑ j : Fin n, e b i j • Matrix.single i j (1 : M))) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (B.repr (e b i j • Matrix.single i j (1 : M))) a = _
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    exact hR.symm.trans hrep.symm
  have hrecon_M : ∀ (u v i j : Fin n),
      ∑ a : Fin (n * n), invE u v a * e a i j = if u = i ∧ v = j then 1 else 0 := fun u v i j => by
    have h := congrArg (fun A : Matrix (Fin n) (Fin n) M => A i j)
      (B.sum_repr (Matrix.single u v (1 : M)))
    rw [Matrix.sum_apply] at h
    have hL : ∑ a : Fin (n * n), (B.repr (Matrix.single u v 1) a • B a) i j =
        ∑ a : Fin (n * n), invE u v a * e a i j :=
      Finset.sum_congr rfl fun a _ => by
        change B.repr (Matrix.single u v 1) a * B a i j = _
        rw [Module.Basis.mk_apply]
    rw [hL] at h
    simpa [Matrix.single_apply] using h
  refine ⟨invE, hdual, fun R _ φ A i j => ?_⟩
  calc ∑ a : Fin (n * n), (∑ u : Fin n, ∑ v : Fin n, φ (invE u v a) * A u v) * φ (e a i j)
      = ∑ a : Fin (n * n), ∑ u : Fin n, ∑ v : Fin n, φ (invE u v a) * A u v * φ (e a i j) :=
          Finset.sum_congr rfl fun a _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun u _ => Finset.sum_mul _ _ _
    _ = ∑ u : Fin n, ∑ a : Fin (n * n), ∑ v : Fin n, φ (invE u v a) * A u v * φ (e a i j) :=
          Finset.sum_comm
    _ = ∑ u : Fin n, ∑ v : Fin n, ∑ a : Fin (n * n), φ (invE u v a) * A u v * φ (e a i j) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ u : Fin n, ∑ v : Fin n, (∑ a : Fin (n * n), φ (invE u v a * e a i j)) * A u v :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by rw [map_mul]; ring
    _ = ∑ u : Fin n, ∑ v : Fin n, φ (if u = i ∧ v = j then 1 else 0) * A u v :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
            rw [← map_sum, hrecon_M u v i j]
    _ = A i j := by
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j]
            · simp
            · intro v _ hne; simp [hne]
            · intro h; exact (h (Finset.mem_univ j)).elim
          · intro u _ hne
            exact Finset.sum_eq_zero fun v _ => by simp [hne]
          · intro h; exact (h (Finset.mem_univ i)).elim

/-- For any field homomorphism `ι : M →+* B`, an ideal `I` of `M[σ]` contracts back to itself
from `Ideal.map (MvPolynomial.map ι) I`. -/
private lemma ideal_map_mem_iff_of_field {M B σ : Type} [Field M] [Field B]
    (ι : M →+* B) (I : Ideal (MvPolynomial σ M)) (p : MvPolynomial σ M) :
    MvPolynomial.map ι p ∈ Ideal.map (MvPolynomial.map ι) I → p ∈ I := by
  classical
  letI : Algebra M B := ι.toAlgebra
  have hproj_ex : ∃ φ : B →ₗ[M] M, φ 1 = 1 := by
    let e := Module.Basis.ofVectorSpace M B
    let c := e.repr 1
    have hc_ne : c ≠ 0 := fun h0 => by
      have := congrArg e.repr.symm h0
      simp [c] at this
    have ⟨α, hα⟩ : ∃ α, c α ≠ 0 := by
      by_contra h; push Not at h; exact hc_ne (Finsupp.ext h)
    refine ⟨(c α)⁻¹ • (Finsupp.lapply α).comp e.repr.toLinearMap, ?_⟩
    change (c α)⁻¹ * c α = 1
    exact inv_mul_cancel₀ hα
  obtain ⟨φ, hφ1⟩ := hproj_ex
  let π : MvPolynomial σ B → MvPolynomial σ M :=
    fun q => ∑ μ ∈ q.support, monomial μ (φ (q.coeff μ))
  have hπ_coeff : ∀ (q : MvPolynomial σ B) (μ : σ →₀ ℕ), (π q).coeff μ = φ (q.coeff μ) := by
    intro q μ; dsimp only [π]; rw [coeff_sum]
    by_cases hμ : μ ∈ q.support
    · rw [Finset.sum_eq_single μ]
      · simp [coeff_monomial]
      · intro ν _ hne; simp [coeff_monomial, hne]
      · intro h; exact (h hμ).elim
    · rw [notMem_support_iff.mp hμ, map_zero]
      exact Finset.sum_eq_zero fun ν hν => by
        simp [coeff_monomial, show ν ≠ μ from fun h => hμ (h ▸ hν)]
  have hπ_add : ∀ q₁ q₂, π (q₁ + q₂) = π q₁ + π q₂ := fun q₁ q₂ => by
    ext μ; rw [hπ_coeff]
    change φ (q₁.coeff μ + q₂.coeff μ) = (π q₁).coeff μ + (π q₂).coeff μ
    rw [map_add, hπ_coeff, hπ_coeff]
  have hπ_mul : ∀ (q : MvPolynomial σ B) (f : MvPolynomial σ M),
      π (q * MvPolynomial.map ι f) = π q * f := fun q f => by
    ext μ; rw [hπ_coeff, coeff_mul, coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [coeff_map, hπ_coeff]
    change φ (q.coeff x.1 * algebraMap M B (f.coeff x.2)) = φ (q.coeff x.1) * f.coeff x.2
    rw [mul_comm (q.coeff x.1), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hπ_mem : ∀ q ∈ Ideal.map (MvPolynomial.map ι) I, π q ∈ I := fun q hq =>
    Submodule.span_induction
      (by rintro _ ⟨f, hf, rfl⟩
          have heq : π (MvPolynomial.map ι f) = f := by
            ext μ; rw [hπ_coeff, coeff_map]
            have : ι (f.coeff μ) = f.coeff μ • (1 : B) := by rw [Algebra.smul_def, mul_one]; rfl
            rw [this, map_smul, hφ1, smul_eq_mul, mul_one]
          rwa [heq])
      (by have : π 0 = 0 := by ext μ; simp [hπ_coeff]
          rw [this]; exact I.zero_mem)
      (fun a b _ _ ha hb => by rw [hπ_add]; exact I.add_mem ha hb)
      (fun r a _ ha => by
        rw [smul_eq_mul]
        have h1 : ∀ s ∈ Ideal.map (MvPolynomial.map ι) I, ∀ q : MvPolynomial σ B, π (q * s) ∈ I := by
          intro s hs
          refine Submodule.span_induction
            (by rintro _ ⟨f, hf, rfl⟩ q; rw [hπ_mul]; exact I.mul_mem_left _ hf)
            (fun q => by
              have : π (q * 0) = 0 := by ext μ; simp [hπ_coeff]
              rw [this]; exact I.zero_mem)
            (fun s₁ s₂ _ _ h₁ h₂ q => by rw [mul_add, hπ_add]; exact I.add_mem (h₁ q) (h₂ q))
            (fun t s₁ _ h₁ q => by
              rw [smul_eq_mul, show q * (t * s₁) = (q * t) * s₁ by ring]; exact h₁ (q * t))
            hs
        exact h1 a (by assumption) r)
      hq
  intro hp
  have heq : π (MvPolynomial.map ι p) = p := by
    ext μ; rw [hπ_coeff, coeff_map]
    have : ι (p.coeff μ) = p.coeff μ • (1 : B) := by rw [Algebra.smul_def, mul_one]; rfl
    rw [this, map_smul, hφ1, smul_eq_mul, mul_one]
  exact heq ▸ hπ_mem _ hp

/-- Chain rule for `leftMulPoly x₀` at `1` (mapping `1 ↦ x₀`). -/
lemma leftMulPoly_full_row_rank {B : Type} [Field B] {n c' : ℕ}
    (x₀ : (Matrix (Fin n) (Fin n) B)ˣ)
    (g : Fin c' → MvPolynomial (Bool × Fin n × Fin n) B)
    (cols : Fin c' ↪ Bool × Fin n × Fin n)
    (hdet : eval (matPt x₀) (Matrix.of fun i j : Fin c' => pderiv (cols j) (g i)).det ≠ 0) :
    LinearIndependent B (fun i : Fin c' => fun z : Bool × Fin n × Fin n =>
      eval (matPt 1) (pderiv z (leftMulPoly x₀ (g i)))) := by
  have hev_eq : ∀ q, eval (matPt 1) (leftMulPoly x₀ q) = eval (matPt x₀) q := fun q => by
    have h := eval₂_leftMulPoly (RingHom.id B) x₀ 1 q
    have h1 : Units.map ((RingHom.id B).mapMatrix.toMonoidHom) x₀ * 1 = x₀ := by
      ext u v; change (x₀ * 1).val u v = x₀.val u v; simp
    rw [h1] at h; exact (by simpa [eval₂_id] using h : eval (matPtL 1) (leftMulPoly x₀ q) = eval (matPtL x₀) q)
  -- Express `pderiv (bl, u, v) q (x₀)` in terms of `pderiv (bl, _, _) (leftMulPoly x₀ q) (1)`!
  have hcomp_id : ∀ q, leftMulPoly x₀⁻¹ (leftMulPoly x₀ q) = q := fun q => by
    rw [leftMulPoly_comp, mul_inv_cancel]
    induction q using MvPolynomial.induction_on with
    | C r => simp [leftMulPoly]
    | add a b ha hb => rw [map_add, ha, hb]
    | mul_X a z ha =>
      rw [map_mul, ha]; congr 1
      rcases z with ⟨bl, i, j⟩
      cases bl <;> simp [leftMulPoly, Matrix.one_apply]
  -- Chain rule for `leftMulPoly x₀⁻¹` evaluated at `x₀`:
  have hchain : ∀ (p : MvPolynomial (Bool × Fin n × Fin n) B) (bl : Bool) (i j : Fin n),
      eval (matPt x₀) (pderiv (bl, i, j) (leftMulPoly x₀⁻¹ p)) =
      if bl then
        ∑ u : Fin n, x₀.inv u i * eval (matPt 1) (pderiv (true, u, j) p)
      else
        ∑ u : Fin n, x₀.val j u * eval (matPt 1) (pderiv (false, i, u) p) := by
    intro p bl i j
    induction p using MvPolynomial.induction_on with
    | C r => cases bl <;> simp [leftMulPoly]
    | add a b ha hb =>
      rw [map_add, map_add, map_add, ha, hb]
      cases bl <;> simp [map_add, mul_add, Finset.sum_add_distrib]
    | mul_X a z ha =>
      have hev_inv : ∀ q, eval (matPt x₀) (leftMulPoly x₀⁻¹ q) = eval (matPt 1) q := fun q => by
        have h := eval₂_leftMulPoly (RingHom.id B) x₀⁻¹ x₀ q
        have h1 : Units.map ((RingHom.id B).mapMatrix.toMonoidHom) x₀⁻¹ * x₀ = 1 := by
          ext u v; change (x₀⁻¹ * x₀).val u v = (1 : Matrix (Fin n) (Fin n) B) u v; simp
        rw [h1] at h; exact (by simpa [eval₂_id] using h : eval (matPtL x₀) (leftMulPoly x₀⁻¹ q) = eval (matPtL 1) q)
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        ha, hev_inv a, hev_inv (X z)]
      have hX_case : eval (matPt x₀) (pderiv (bl, i, j) (leftMulPoly x₀⁻¹ (X z))) =
          if bl then ∑ u : Fin n, x₀.inv u i * eval (matPt 1) (pderiv (true, u, j) (X z))
          else ∑ u : Fin n, x₀.val j u * eval (matPt 1) (pderiv (false, i, u) (X z)) := by
        rcases z with ⟨bl', r, s⟩
        cases bl'
        · rw [leftMulPoly, aeval_X]; simp only [Bool.false_eq_true, ite_false, map_sum, map_mul]
          cases bl
          · simp only [Bool.false_eq_true, ite_false]
            have hL : ∑ u : Fin n, eval (matPt x₀) (pderiv (false, i, j) (X (false, r, u) * C ((x₀⁻¹).inv u s))) =
                if r = i then (x₀⁻¹).inv j s else 0 := by
              rw [Finset.sum_eq_single j]
              · rw [pderiv_mul, pderiv_C, mul_zero, add_zero, pderiv_X]
                by_cases hr : r = i
                · subst hr; simp
                · have hne : (false, r, j) ≠ (false, i, j) := fun h => hr (congrArg (fun x => x.2.1) h)
                  simp [hr, hne]
              · intro u _ hne; rw [pderiv_mul, pderiv_C, mul_zero, add_zero, pderiv_X]
                have hne' : (false, r, u) ≠ (false, i, j) := fun h => hne (congrArg (fun x => x.2.2) h)
                simp [hne']
              · intro h; exact (h (Finset.mem_univ j)).elim
            have hR : ∑ u : Fin n, x₀.val j u * eval (matPt 1) (pderiv (false, i, u) (X (false, r, s))) =
                if r = i then x₀.val j s else 0 := by
              by_cases hr : r = i
              · subst hr; rw [if_pos rfl, Finset.sum_eq_single s]
                · simp [pderiv_X]
                · intro u _ hne; simp [pderiv_X, hne.symm]
                · intro h; exact (h (Finset.mem_univ s)).elim
              · rw [if_neg hr]; exact Finset.sum_eq_zero fun u _ => by
                  have hne' : (false, r, s) ≠ (false, i, u) := fun h => hr (congrArg (fun x => x.2.1) h)
                  simp [pderiv_X, hne']
            exact hL.trans hR.symm
          · simp only [ite_true]
            have hL : ∑ u : Fin n, eval (matPt x₀) (pderiv (true, i, j) (X (false, r, u) * C ((x₀⁻¹).inv u s))) = 0 :=
              Finset.sum_eq_zero fun u _ => by
                rw [pderiv_mul, pderiv_C, mul_zero, add_zero, pderiv_X]; simp
            have hR : ∑ u : Fin n, x₀.inv u i * eval (matPt 1) (pderiv (true, u, j) (X (false, r, s))) = 0 :=
              Finset.sum_eq_zero fun u _ => by simp [pderiv_X]
            exact hL.trans hR.symm
        · rw [leftMulPoly, aeval_X]; simp only [ite_true, map_sum, map_mul]
          cases bl
          · simp only [Bool.false_eq_true, ite_false]
            have hL : ∑ u : Fin n, eval (matPt x₀) (pderiv (false, i, j) (C ((x₀⁻¹).val r u) * X (true, u, s))) = 0 :=
              Finset.sum_eq_zero fun u _ => by
                rw [pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_X]; simp
            have hR : ∑ u : Fin n, x₀.val j u * eval (matPt 1) (pderiv (false, i, u) (X (true, r, s))) = 0 :=
              Finset.sum_eq_zero fun u _ => by simp [pderiv_X]
            exact hL.trans hR.symm
          · simp only [ite_true]
            have hL : ∑ u : Fin n, eval (matPt x₀) (pderiv (true, i, j) (C ((x₀⁻¹).val r u) * X (true, u, s))) =
                if s = j then x₀.inv r i else 0 := by
              rw [Finset.sum_eq_single i]
              · rw [pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_X]
                by_cases hs : s = j
                · subst hs; simp
                · have hne : (true, i, s) ≠ (true, i, j) := fun h => hs (congrArg (fun x => x.2.2) h)
                  simp [hs, hne]
              · intro u _ hne; rw [pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_X]
                have hne' : (true, u, s) ≠ (true, i, j) := fun h => hne (congrArg (fun x => x.2.1) h)
                simp [hne']
              · intro h; exact (h (Finset.mem_univ i)).elim
            have hR : ∑ u : Fin n, x₀.inv u i * eval (matPt 1) (pderiv (true, u, j) (X (true, r, s))) =
                if s = j then x₀.inv r i else 0 := by
              by_cases hs : s = j
              · subst hs; rw [if_pos rfl, Finset.sum_eq_single r]
                · simp [pderiv_X]
                · intro u _ hne; simp [pderiv_X, hne.symm]
                · intro h; exact (h (Finset.mem_univ r)).elim
              · rw [if_neg hs]; exact Finset.sum_eq_zero fun u _ => by
                  have hne' : (true, r, s) ≠ (true, u, j) := fun h => hs (congrArg (fun x => x.2.2) h)
                  simp [pderiv_X, hne']
            exact hL.trans hR.symm
      rw [hX_case]
      cases bl <;> simp only [ite_true, Bool.false_eq_true, ite_false,
        Derivation.leibniz, map_add, smul_eq_mul, map_mul, mul_add, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      · congr 1
        · exact Finset.sum_congr rfl fun u _ => by ring
        · exact Finset.sum_congr rfl fun u _ => by ring
      · congr 1
        · exact Finset.sum_congr rfl fun u _ => by ring
        · exact Finset.sum_congr rfl fun u _ => by ring
  rw [Fintype.linearIndependent_iff]
  intro v hv
  have hv_orig : ∀ (bl : Bool) (i j : Fin n),
      ∑ k : Fin c', v k * eval (matPt x₀) (pderiv (bl, i, j) (g k)) = 0 := by
    intro bl i j
    have heq : ∀ k, g k = leftMulPoly x₀⁻¹ (leftMulPoly x₀ (g k)) := fun k => (hcomp_id (g k)).symm
    have h1 : ∀ k, eval (matPt x₀) (pderiv (bl, i, j) (g k)) =
        if bl then ∑ u : Fin n, x₀.inv u i * eval (matPt 1) (pderiv (true, u, j) (leftMulPoly x₀ (g k)))
        else ∑ u : Fin n, x₀.val j u * eval (matPt 1) (pderiv (false, i, u) (leftMulPoly x₀ (g k))) :=
      fun k => by conv_lhs => rw [heq k]; exact hchain (leftMulPoly x₀ (g k)) bl i j
    simp_rw [h1]
    cases bl
    · simp only [Bool.false_eq_true, ite_false, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun u _ => ?_
      have hu := congrFun hv (false, i, u)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hu
      rw [show ∑ k : Fin c', v k * (x₀.val j u * eval (matPt 1) (pderiv (false, i, u) (leftMulPoly x₀ (g k)))) =
        x₀.val j u * ∑ k : Fin c', v k * eval (matPt 1) (pderiv (false, i, u) (leftMulPoly x₀ (g k))) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring, hu, mul_zero]
    · simp only [ite_true, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun u _ => ?_
      have hu := congrFun hv (true, u, j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hu
      rw [show ∑ k : Fin c', v k * (x₀.inv u i * eval (matPt 1) (pderiv (true, u, j) (leftMulPoly x₀ (g k)))) =
        x₀.inv u i * ∑ k : Fin c', v k * eval (matPt 1) (pderiv (true, u, j) (leftMulPoly x₀ (g k))) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring, hu, mul_zero]
  let J : Matrix (Fin c') (Fin c') B :=
    Matrix.of fun k l => eval (matPt x₀) (pderiv (cols l) (g k))
  have hJT_u : IsUnit J.transpose.det := by
    rw [Matrix.det_transpose]
    refine isUnit_iff_ne_zero.mpr ?_
    have hm : J = (eval (matPt x₀)).mapMatrix (Matrix.of fun i j : Fin c' => pderiv (cols j) (g i)) := rfl
    rw [hm, ← RingHom.map_det]
    exact hdet
  have hmul0 : J.transpose.mulVec v = 0 := by
    funext l
    rcases hcl : cols l with ⟨bl, i, j⟩
    change ∑ k : Fin c', J k l * v k = 0
    exact (Finset.sum_congr rfl fun k _ => by
      change eval (matPt x₀) (pderiv (cols l) (g k)) * v k = _
      rw [hcl, mul_comm]).trans (hv_orig bl i j)
  have hv0 : v = 0 := by
    have := congrArg (J.transpose⁻¹).mulVec hmul0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J.transpose hJT_u, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact this
  intro k; exact congrFun hv0 k

/-- Given a prime vanishing ideal `vanIdeal G` over an algebraically closed field `B`, find a
smooth slice `(c', cols', g', D')` centered at `1 ∈ G`. -/
private lemma exists_smooth_slice_at_one {B : Type} [Field B] [IsAlgClosed B] {n : ℕ}
    (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ)
    [(vanIdeal G).IsPrime] :
    ∃ (c' : ℕ) (cols' : Fin c' ↪ Bool × Fin n × Fin n)
      (g' : Fin c' → MvPolynomial (Bool × Fin n × Fin n) B)
      (D' : MvPolynomial (Bool × Fin n × Fin n) B),
      (∀ i, g' i ∈ vanIdeal G) ∧
      eval (matPt 1) D' ≠ 0 ∧
      (∀ h ∈ vanIdeal G, ∃ M : ℕ, D' ^ M * h ∈ Ideal.span (Set.range g')) ∧
      eval (matPt 1) (Matrix.of fun i j : Fin c' => pderiv (cols' j) (g' i)).det ≠ 0 := by
  classical
  obtain ⟨c, cols, g, D, hg_mem, hD_not, hD_span, hdet_not⟩ :=
    exists_jac_slice_prime (vanIdeal G)
  have hprod_not : D * (Matrix.of fun i j : Fin c => pderiv (cols j) (g i)).det ∉ vanIdeal G :=
    fun hm => ((inferInstance : (vanIdeal G).IsPrime).mem_or_mem hm).elim hD_not hdet_not
  have hx0_ex : ∃ x₀ ∈ G, eval (matPt x₀) D ≠ 0 ∧
      eval (matPt x₀) (Matrix.of fun i j : Fin c => pderiv (cols j) (g i)).det ≠ 0 := by
    by_contra hall; push Not at hall
    apply hprod_not; intro x₀ hx₀
    rw [map_mul]
    by_cases h1 : eval (matPt x₀) D = 0
    · rw [h1, zero_mul]
    · rw [hall x₀ hx₀ h1, mul_zero]
  obtain ⟨x₀, hx₀, hDx₀, hdetx₀⟩ := hx0_ex
  let g_tr : Fin c → MvPolynomial (Bool × Fin n × Fin n) B := fun i => leftMulPoly x₀ (g i)
  let D_tr : MvPolynomial (Bool × Fin n × Fin n) B := leftMulPoly x₀ D
  have hev_tr : ∀ (x : (Matrix (Fin n) (Fin n) B)ˣ) p,
      eval (matPt x) (leftMulPoly x₀ p) = eval (matPt (x₀ * x)) p := fun x p => by
    have h := eval₂_leftMulPoly (RingHom.id B) x₀ x p
    have h1 : Units.map ((RingHom.id B).mapMatrix.toMonoidHom) x₀ * x = x₀ * x := by
      ext u v; change (x₀ * x).val u v = (x₀ * x).val u v; rfl
    rw [h1] at h; exact (by simpa [eval₂_id] using h : eval (matPtL x) (leftMulPoly x₀ p) = eval (matPtL (x₀ * x)) p)
  have hgt_mem : ∀ i, g_tr i ∈ vanIdeal G := fun i x hx => by
    rw [hev_tr]; exact hg_mem i (x₀ * x) (G.mul_mem hx₀ hx)
  have hDt_1 : eval (matPt 1) D_tr ≠ 0 := by
    rw [hev_tr, mul_one]; exact hDx₀
  have hDt_span : ∀ h ∈ vanIdeal G, ∃ M : ℕ, D_tr ^ M * h ∈ Ideal.span (Set.range g_tr) := by
    intro h hh
    have hinv_mem : leftMulPoly x₀⁻¹ h ∈ vanIdeal G := fun x hx => by
      have h1 := eval₂_leftMulPoly (RingHom.id B) x₀⁻¹ x h
      have h2 : eval (matPt x) (leftMulPoly x₀⁻¹ h) = eval (matPt (x₀⁻¹ * x)) h := by
        have h3 : Units.map ((RingHom.id B).mapMatrix.toMonoidHom) x₀⁻¹ * x = x₀⁻¹ * x := by
          ext u v; change (x₀⁻¹ * x).val u v = (x₀⁻¹ * x).val u v; rfl
        rw [h3] at h1; exact (by simpa [eval₂_id] using h1 : eval (matPtL x) (leftMulPoly x₀⁻¹ h) = eval (matPtL (x₀⁻¹ * x)) h)
      rw [h2]; exact hh (x₀⁻¹ * x) (G.mul_mem (G.inv_mem hx₀) hx)
    obtain ⟨M, hM⟩ := hD_span _ hinv_mem
    have hmap := Submodule.span_induction
      (p := fun q _ => leftMulPoly x₀ q ∈ Ideal.span (Set.range g_tr))
      (by rintro _ ⟨i, rfl⟩; exact Ideal.subset_span ⟨i, rfl⟩)
      (by rw [map_zero]; exact Ideal.zero_mem _)
      (fun a b _ _ ha hb => by rw [map_add]; exact Ideal.add_mem _ ha hb)
      (fun r a _ ha => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha)
      hM
    have hcomp_id : ∀ q, leftMulPoly x₀ (leftMulPoly x₀⁻¹ q) = q := fun q => by
      rw [leftMulPoly_comp, inv_mul_cancel]
      induction q using MvPolynomial.induction_on with
      | C r => simp [leftMulPoly]
      | add a b ha hb => rw [map_add, ha, hb]
      | mul_X a z ha =>
        rw [map_mul, ha]; congr 1
        rcases z with ⟨bl, i, j⟩; cases bl <;> simp [leftMulPoly, Matrix.one_apply]
    rw [map_mul, map_pow, hcomp_id] at hmap
    exact ⟨M, hmap⟩
  have hli := leftMulPoly_full_row_rank x₀ g cols hdetx₀
  let row : Fin c → (Bool × Fin n × Fin n → B) := fun i z => eval (matPt 1) (pderiv z (g_tr i))
  obtain ⟨c', sel, cols', hdet', hspan_row⟩ := extract_row_basis row
  have hsel_inj : Function.Injective sel := by
    intro i j h
    by_contra hne
    have hrow : (fun l : Fin c' => row (sel i) (cols' l)) = (fun l : Fin c' => row (sel j) (cols' l)) := by
      rw [h]
    exact hdet'.ne_zero (Matrix.det_zero_of_row_eq hne hrow)
  have hcc : c' = c := by
    have hle1 : c' ≤ c := by simpa using Fintype.card_le_of_injective sel hsel_inj
    have hle2 : c ≤ c' := by
      have hsub : Submodule.span B (Set.range row) ≤ Submodule.span B (Set.range fun i : Fin c' => row (sel i)) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨a, rfl⟩
        obtain ⟨coeff, hcoeff⟩ := hspan_row a
        rw [hcoeff]
        exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have h1 := finrank_span_eq_card hli
      have h2 := finrank_span_le_card (R := B) (Set.range fun i : Fin c' => row (sel i))
      have h3 := Submodule.finrank_mono hsub
      have h4 : (Set.range fun i : Fin c' => row (sel i)).toFinset.card ≤ c' := by
        simpa using (Finset.card_image_le (s := Finset.univ) (f := fun i : Fin c' => row (sel i)))
      rw [Fintype.card_fin] at h1
      calc c = Module.finrank B (Submodule.span B (Set.range row)) := h1.symm
        _ ≤ Module.finrank B (Submodule.span B (Set.range fun i : Fin c' => row (sel i))) := h3
        _ ≤ (Set.range fun i : Fin c' => row (sel i)).toFinset.card := by simpa using h2
        _ ≤ c' := h4
    omega
  refine ⟨c', cols', fun i => g_tr (sel i), D_tr, fun i => hgt_mem (sel i), hDt_1, ?_, ?_⟩
  · intro h hh
    obtain ⟨M, hM⟩ := hDt_span h hh
    refine ⟨M, ?_⟩
    have hsel_surj : Function.Surjective sel := by
      have hbij := (Fintype.bijective_iff_injective_and_card sel).mpr ⟨hsel_inj, by simp [hcc]⟩
      exact hbij.2
    have hrange : Set.range (fun i : Fin c' => g_tr (sel i)) = Set.range g_tr := by
      ext p; constructor
      · rintro ⟨i, rfl⟩; exact ⟨sel i, rfl⟩
      · rintro ⟨j, rfl⟩; obtain ⟨i, rfl⟩ := hsel_surj j; exact ⟨i, rfl⟩
    rwa [hrange]
  · have hm : (eval (matPt 1)).mapMatrix (Matrix.of fun i j : Fin c' => pderiv (cols' j) (g_tr (sel i))) =
        Matrix.of fun i j : Fin c' => row (sel i) (cols' j) := rfl
    rw [RingHom.map_det (eval (matPt 1)) (Matrix.of fun i j : Fin c' => pderiv (cols' j) (g_tr (sel i))), hm]
    exact hdet'.ne_zero

/-- Helper factored out of `rational_dense_of_descent` to keep each lemma well under 200k heartbeats:
the chart ideal `I_chart := Ideal.map (affineChartHom e 1) I_M` is `Gal(M/F)`-stable. -/
private lemma chart_gal_stable
    {F B : Type} [Field F] [Field B] [Algebra F B]
    {n : ℕ} {M : IntermediateField F B} [IsGalois F M]
    (σ : (B ≃ₐ[F] B) →* Equiv.Perm (Fin n))
    (ρM : (M ≃ₐ[F] M) →* Equiv.Perm (Fin n))
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ)
    (hG_eq : ∀ x, x ∈ G ↔ ∀ f ∈ S, eval₂ (Int.castRingHom B) (matPt x) f = 0)
    (hσ_stab : ∀ (g : B ≃ₐ[F] B), ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (I_M : Ideal (MvPolynomial (Bool × Fin n × Fin n) M))
    (hvanG_M : vanIdeal G = Ideal.map (MvPolynomial.map M.val.toRingHom) I_M)
    (liftAut : (M ≃ₐ[F] M) → (B ≃ₐ[F] B))
    (hlift_eq : ∀ (g : M ≃ₐ[F] M) (x : M), liftAut g x.1 = (g x).1)
    (hρM_lift : ∀ g : M ≃ₐ[F] M, ρM g = σ (liftAut g))
    (e : Fin (n * n) → Matrix (Fin n) (Fin n) M)
    (invE : Fin n → Fin n → Fin (n * n) → M)
    (he_desc : ∀ a (g : M ≃ₐ[F] M) i j, e a (ρM g i) (ρM g j) = g (e a i j))
    (hdual : ∀ a b : Fin (n * n), ∑ i : Fin n, ∑ j : Fin n, invE i j a * e b i j = if a = b then 1 else 0)
    (hrecon : ∀ u v i j, ∑ a, invE u v a * e a i j = if u = i ∧ v = j then 1 else 0)
    (g : M ≃ₐ[F] M) (q : MvPolynomial (Bool × Fin (n * n)) M)
    (hq : q ∈ Ideal.map (affineChartHom e 1) I_M) :
    MvPolynomial.map g.toRingHom q ∈ Ideal.map (affineChartHom e 1) I_M := by
  let τ : MvPolynomial (Bool × Fin n × Fin n) M →+* MvPolynomial (Bool × Fin n × Fin n) M :=
    eval₂Hom (C.comp g.toRingHom) fun z => X (z.1, ρM g z.2.1, ρM g z.2.2)
  have hcomm : ∀ p, MvPolynomial.map g.toRingHom (affineChartHom e 1 p) = affineChartHom e 1 (τ p) := by
    intro p; induction p using MvPolynomial.induction_on with
    | C r => simp [affineChartHom, τ]
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | mul_X a z ha =>
      rw [map_mul, map_mul, map_mul, map_mul, ha]; congr 1
      rcases z with ⟨bl, i, j⟩
      have hL1 : affineChartHom e 1 (X (bl, i, j)) =
          C ((1 : Matrix (Fin n) (Fin n) M) i j) + ∑ a, C (e a i j) * X (bl, a) := aeval_X _ _
      have hR1 : τ (X (bl, i, j)) = X (bl, ρM g i, ρM g j) := eval₂Hom_X' _ _ _
      rw [hL1, hR1, show affineChartHom e 1 (X (bl, ρM g i, ρM g j)) =
          C ((1 : Matrix (Fin n) (Fin n) M) (ρM g i) (ρM g j)) + ∑ a, C (e a (ρM g i) (ρM g j)) * X (bl, a) from aeval_X _ _,
        map_add, map_C, map_sum]
      congr 1
      · by_cases hij : i = j
        · subst hij; simp [Matrix.one_apply]
        · have hne : ρM g i ≠ ρM g j := fun h => hij ((ρM g).injective h)
          simp [Matrix.one_apply, hij, hne]
      · exact Finset.sum_congr rfl fun a _ => by
          rw [map_mul, map_C, map_X]; change C (g (e a i j)) * X (bl, a) = _
          rw [he_desc a g i j]
  have hτ_I_M : ∀ p ∈ I_M, τ p ∈ I_M := fun p hp => by
    apply ideal_map_mem_iff_of_field M.val.toRingHom I_M
    rw [← hvanG_M]; intro y hy
    let gB : B ≃ₐ[F] B := liftAut g
    obtain ⟨w, hw, hw_eq⟩ := hσ_stab gB⁻¹ y hy
    let z : (Matrix (Fin n) (Fin n) B)ˣ := ICv.mp gB⁻¹.toRingHom w
    have hzG : z ∈ G := (hG_eq z).mpr fun f hf => by
      have h0 := (hG_eq w).mp hw f hf
      have hpt : matPt z = fun i => gB⁻¹.toRingEquiv.toRingHom (matPt w i) := by
        funext ⟨bl, i, j⟩; cases bl <;> simp [matPt, z, ICv.mp]
      rw [hpt]
      have hev := MvPolynomial.hom_eval₂ f (Int.castRingHom B) gB⁻¹.toRingHom (matPt w)
      rw [RingHom.ext_int (gB⁻¹.toRingHom.comp (Int.castRingHom B)) (Int.castRingHom B)] at hev
      rw [← hev, h0, map_zero]
    have hmat_val : ∀ i j, gB (z.val i j) = y.val (σ gB i) (σ gB j) := fun i j => by
      have h1 : gB (z.val i j) = w.val i j := by
        change gB (gB⁻¹ (w.val i j)) = w.val i j; exact gB.apply_symm_apply _
      rw [h1]
      have h2 := hw_eq (σ gB i) (σ gB j)
      simpa [← map_mul] using h2
    have hmat_inv : ∀ i j, gB (z.inv i j) = y.inv (σ gB i) (σ gB j) := by
      let Y_inv : Matrix (Fin n) (Fin n) B := Matrix.of fun i j => gB (z.inv ((σ gB)⁻¹ i) ((σ gB)⁻¹ j))
      have hmul1 : Y_inv * y.val = 1 := by
        ext i k; rw [Matrix.mul_apply, Matrix.one_apply]
        have hsum : ∑ j, gB (z.inv ((σ gB)⁻¹ i) ((σ gB)⁻¹ j)) * y.val j k =
            gB (∑ j, z.inv ((σ gB)⁻¹ i) ((σ gB)⁻¹ j) * z.val ((σ gB)⁻¹ j) ((σ gB)⁻¹ k)) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul]; congr 1
          have := hmat_val ((σ gB)⁻¹ j) ((σ gB)⁻¹ k)
          simpa [Equiv.apply_symm_apply] using this.symm
        change ∑ j, gB (z.inv ((σ gB)⁻¹ i) ((σ gB)⁻¹ j)) * y.val j k = _
        rw [hsum]
        have hre := Fintype.sum_equiv (σ gB)⁻¹ _ (fun j => z.inv ((σ gB)⁻¹ i) j * z.val j ((σ gB)⁻¹ k))
          (fun _ => rfl)
        rw [hre, ← Matrix.mul_apply, show z.inv * z.val = 1 from z.inv_mul,
          Matrix.one_apply, apply_ite gB, map_one, map_zero]
        simp [(σ gB)⁻¹.injective.eq_iff]
      have hY_eq : Y_inv = y.inv := by
        have := congrArg (· * y.inv) hmul1
        simpa [Matrix.mul_assoc, show y.val * y.inv = 1 from y.mul_inv] using this
      intro i j
      have := congrArg (fun M : Matrix (Fin n) (Fin n) B => M (σ gB i) (σ gB j)) hY_eq
      simpa [Y_inv, Equiv.symm_apply_apply] using this
    have hpt_eq : ∀ bl i j, gB (matPt z (bl, i, j)) = matPt y (bl, σ gB i, σ gB j) := by
      intro bl i j; cases bl
      · exact hmat_inv i j
      · exact hmat_val i j
    have hp0 : eval (matPt z) (MvPolynomial.map M.val.toRingHom p) = 0 :=
      (hvanG_M ▸ Ideal.mem_map_of_mem _ hp : MvPolynomial.map M.val.toRingHom p ∈ vanIdeal G) z hzG
    have h0 := congrArg gB hp0; rw [map_zero] at h0
    rw [← h0, eval_map, eval_map]
    have hL : ∀ q, eval₂ M.val.toRingHom (matPt y) (τ q) =
        eval₂ (M.val.toRingHom.comp g.toRingHom) (fun z => matPt y (z.1, ρM g z.2.1, ρM g z.2.2)) q := fun q => by
      induction q using MvPolynomial.induction_on with
      | C r =>
        rw [show τ (C r) = C (g r) from eval₂Hom_C _ _ r, eval₂_C, eval₂_C]; rfl
      | add a b ha hb => rw [map_add, eval₂_add, eval₂_add, ha, hb]
      | mul_X a u ha =>
        rw [map_mul, eval₂_mul, eval₂_mul, ha, eval₂Hom_X', eval₂_X, eval₂_X]
    rw [hL p]
    have hR : gB (eval₂ M.val.toRingHom (matPt z) p) =
        eval₂ (gB.toRingHom.comp M.val.toRingHom) (fun u => gB (matPt z u)) p :=
      MvPolynomial.hom_eval₂ p M.val.toRingHom gB.toRingHom (matPt z)
    rw [hR]
    congr 1
    · ext x; exact (hlift_eq g x).symm
    · funext ⟨bl, i, j⟩; rw [hρM_lift g]; exact (hpt_eq bl i j).symm
  have hpre : affineChartInv invE 1 q ∈ I_M := by
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact I_M.zero_mem)
      (fun a b _ _ ha hb => by rw [map_add]; exact I_M.add_mem ha hb)
      (fun r a _ ha => by rw [smul_eq_mul, map_mul]; exact I_M.mul_mem_left _ ha) hq
    rintro _ ⟨p, hp, rfl⟩
    rwa [affineChart_left_inv e invE 1 hrecon]
  have hq_eq : q = affineChartHom e 1 (affineChartInv invE 1 q) :=
    (affineChart_right_inv e invE 1 hdual q).symm
  rw [hq_eq, hcomm]
  exact Ideal.mem_map_of_mem _ (hτ_I_M _ hpre)

/-- Clear denominators of a multivariate polynomial over a DVR fraction field `D`. -/
private lemma scale_mvpoly_to_O {E D : Type} [Field E] {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]
    [Valued E Γ₀] (OE : ValuationSubring E) (hOE_eq : OE = (Valued.v (R := E)).valuationSubring)
    {σ : Type} [Field D] (i_D_E : D →+* E) (hi_D_E : Function.Injective i_D_E)
    (O : ValuationSubring D) (hO_mem : ∀ x : D, Valued.v (i_D_E x) ≤ 1 → x ∈ O)
    (π : O) (hπ_ne : i_D_E π.val ≠ 0) (hπ_lt : Valued.v (i_D_E π.val) < 1)
    (hval_D : ∀ x : D, i_D_E x ≠ 0 → ∃ k : ℤ, Valued.v (i_D_E x) = Valued.v (i_D_E π.val) ^ k)
    (p : MvPolynomial σ D) :
    ∃ (k : ℕ) (pO : MvPolynomial σ O), MvPolynomial.map O.subtype pO = C (π.val ^ k) * p := by
  classical
  have hk_ex : ∀ μ : σ →₀ ℕ, ∃ k : ℕ, π.val ^ k * p.coeff μ ∈ O := fun μ => by
    by_cases h0 : p.coeff μ = 0
    · exact ⟨0, by rw [h0, mul_zero]; exact O.zero_mem⟩
    · obtain ⟨e_v, he_v⟩ := hval_D (p.coeff μ) (fun h => h0 (hi_D_E (by rwa [map_zero])))
      refine ⟨(-e_v).toNat, hO_mem _ ?_⟩
      rw [map_mul, map_mul, map_pow, map_pow, he_v, ← zpow_natCast, ← zpow_add₀ ((Valuation.ne_zero_iff Valued.v).mpr hπ_ne)]
      have hnn : 0 ≤ ((-e_v).toNat : ℤ) + e_v := by omega
      rw [show ((-e_v).toNat : ℤ) + e_v = ((((-e_v).toNat : ℤ) + e_v).toNat : ℤ) from
        (Int.toNat_of_nonneg hnn).symm, zpow_natCast]
      exact pow_le_one' hπ_lt.le _
  choose kμ hkμ using hk_ex
  let K : ℕ := p.support.sup kμ
  have hcoeff_O : ∀ μ, π.val ^ K * p.coeff μ ∈ O := fun μ => by
    by_cases hμ : μ ∈ p.support
    · have hle : kμ μ ≤ K := Finset.le_sup hμ
      have hfac : π.val ^ K * p.coeff μ = π.val ^ (K - kμ μ) * (π.val ^ kμ μ * p.coeff μ) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      rw [hfac]; exact O.toSubring.mul_mem (O.toSubring.pow_mem π.2 (K - kμ μ)) (hkμ μ)
    · rw [notMem_support_iff.mp hμ, mul_zero]; exact O.zero_mem
  let pO : MvPolynomial σ O := ∑ μ ∈ p.support, monomial μ ⟨π.val ^ K * p.coeff μ, hcoeff_O μ⟩
  refine ⟨K, pO, ?_⟩
  ext μ; rw [coeff_map, coeff_C_mul]; dsimp only [pO]; rw [coeff_sum]
  by_cases hμ : μ ∈ p.support
  · rw [Finset.sum_eq_single μ]
    · simp [coeff_monomial]
    · intro ν _ hne; simp [coeff_monomial, hne]
    · intro h; exact (h hμ).elim
  · rw [notMem_support_iff.mp hμ, mul_zero, Finset.sum_eq_zero]
    · simp
    · intro ν hν; simp [coeff_monomial, show ν ≠ μ from fun h => hμ (h ▸ hν)]

/-- Factored helper for the `hs_ne` branch of `rational_dense_step7`, with abstract fields
`F, B, E` so `isDefEq` never unfolds `V.valuation.Completion` or `D, O`. -/
private lemma rational_dense_pt_zero
    {n c d : ℕ} {F B E : Type} [Field F] [Field B] [Field E]
    (ι_FB : F →+* B) (inc : B →+* E)
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ)
    (P H : Subgroup (Matrix (Fin n) (Fin n) E)ˣ)
    (hP_eq : ∀ x, x ∈ P ↔ ∀ f ∈ S, eval₂ (Int.castRingHom _) (matPt x) f = 0)
    (loc : Set (Matrix (Fin n) (Fin n) E))
    (hH_of_loc : ∀ x : (Matrix (Fin n) (Fin n) E)ˣ,
      (∀ f ∈ S, eval₂ (Int.castRingHom _) (matPt x) f = 0) → x.val ∈ loc → x ∈ H)
    (hvan_P : vanIdeal P = Ideal.map (MvPolynomial.map inc) (vanIdeal G))
    (eB : Fin (n * n) → Matrix (Fin n) (Fin n) B)
    (B_F : Finset (MvPolynomial (Bool × Fin (n * n)) F))
    (hgen_chart : Ideal.map (affineChartHom eB 1) (vanIdeal G) =
      Ideal.span (MvPolynomial.map ι_FB '' (B_F : Set _)))
    (e_split : Fin c ⊕ Fin d ≃ Bool × Fin (n * n))
    (f_F : Fin c → MvPolynomial (Bool × Fin (n * n)) F)
    (s_B : MvPolynomial (Bool × Fin (n * n)) B)
    (hs_span : ∀ f ∈ B_F, s_B * MvPolynomial.map ι_FB f ∈
      Ideal.span (Set.range fun i => MvPolynomial.map ι_FB (f_F i)))
    (ptE : Fin c ⊕ Fin d → E)
    (hzero_fF : ∀ i, eval (ptE ∘ e_split.symm) (MvPolynomial.map (inc.comp ι_FB) (f_F i)) = 0)
    (hs_ne : eval ptE (MvPolynomial.rename e_split.symm (MvPolynomial.map inc s_B)) ≠ 0)
    (hX_loc : (Matrix.of fun i j => (1 : Matrix (Fin n) (Fin n) E) i j +
      ∑ a, inc (eB a i j) * ptE (e_split.symm (true, a))) ∈ loc)
    {q : MvPolynomial (Bool × Fin n × Fin n) E} (hq : q ∈ vanIdeal H) :
    eval ptE (MvPolynomial.rename e_split.symm (affineChartHom (fun a => (eB a).map inc) 1 q)) = 0 := by
  classical
  let ι_FE : F →+* E := inc.comp ι_FB
  let eE : Fin (n * n) → Matrix (Fin n) (Fin n) E := fun a => (eB a).map inc
  let ptZ : Bool × Fin (n * n) → E := ptE ∘ e_split.symm
  have hzero_BF : ∀ f ∈ B_F, eval ptZ (MvPolynomial.map ι_FE f) = 0 := by
    intro f hf
    have hmem_E : MvPolynomial.map inc (s_B * MvPolynomial.map ι_FB f) ∈
        Ideal.span (Set.range fun i => MvPolynomial.map inc (MvPolynomial.map ι_FB (f_F i))) :=
      Submodule.span_induction
        (p := fun r _ => MvPolynomial.map inc r ∈
          Ideal.span (Set.range fun i => MvPolynomial.map inc (MvPolynomial.map ι_FB (f_F i))))
        (by rintro _ ⟨i, rfl⟩; exact Ideal.subset_span ⟨i, rfl⟩)
        (by rw [map_zero]; exact Ideal.zero_mem _)
        (fun a b _ _ ha hb => by rw [map_add]; exact Ideal.add_mem _ ha hb)
        (fun r a _ ha => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha)
        (hs_span f hf)
    have hprod0 : eval ptZ (MvPolynomial.map inc s_B) * eval ptZ (MvPolynomial.map ι_FE f) = 0 := by
      have h0 : eval ptZ (MvPolynomial.map inc (s_B * MvPolynomial.map ι_FB f)) = 0 :=
        Submodule.span_induction
          (p := fun r _ => eval ptZ r = 0)
          (by rintro _ ⟨i, rfl⟩; dsimp only; rw [MvPolynomial.map_map]; exact hzero_fF i)
          (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
          (fun r a _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero]) hmem_E
      rwa [map_mul, map_mul, MvPolynomial.map_map] at h0
    have hsZ_ne : eval ptZ (MvPolynomial.map inc s_B) ≠ 0 := by
      rwa [eval_rename] at hs_ne
    exact (mul_eq_zero.mp hprod0).resolve_left hsZ_ne
  have hzero_P : ∀ r ∈ vanIdeal P, eval (fun z : Bool × Fin n × Fin n =>
      (1 : Matrix (Fin n) (Fin n) E) z.2.1 z.2.2 + ∑ a, eE a z.2.1 z.2.2 * ptZ (z.1, a)) r = 0 := by
    intro r hr
    have h1 : affineChartHom eE 1 r ∈ Ideal.span (MvPolynomial.map ι_FE '' (B_F : Set _)) := by
      rw [hvan_P] at hr
      refine Submodule.span_induction
        (p := fun w _ => affineChartHom eE 1 w ∈ Ideal.span (MvPolynomial.map ι_FE '' (B_F : Set _)))
        ?_ (by rw [map_zero]; exact Ideal.zero_mem _)
        (fun a b _ _ ha hb => by rw [map_add]; exact Ideal.add_mem _ ha hb)
        (fun s a _ ha => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha) hr
      rintro _ ⟨pB, hpB, rfl⟩
      dsimp only [eE]
      rw [show (1 : Matrix (Fin n) (Fin n) E) = (1 : Matrix (Fin n) (Fin n) B).map inc by
            ext i j; simp [Matrix.one_apply, apply_ite inc],
          ← map_affineChartHom inc eB 1 pB]
      have hm : affineChartHom eB 1 pB ∈ Ideal.span (MvPolynomial.map ι_FB '' (B_F : Set _)) :=
        hgen_chart ▸ Ideal.mem_map_of_mem _ hpB
      refine Submodule.span_induction
        (p := fun w _ => MvPolynomial.map inc w ∈ Ideal.span (MvPolynomial.map ι_FE '' (B_F : Set _)))
        (by rintro _ ⟨f, hf, rfl⟩; rw [MvPolynomial.map_map]; exact Ideal.subset_span ⟨f, hf, rfl⟩)
        (by rw [map_zero]; exact Ideal.zero_mem _)
        (fun a b _ _ ha hb => by rw [map_add]; exact Ideal.add_mem _ ha hb)
        (fun s a _ ha => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha) hm
    have h0 : eval ptZ (affineChartHom eE 1 r) = 0 :=
      Submodule.span_induction
        (p := fun w _ => eval ptZ w = 0)
        (by rintro _ ⟨f, hf, rfl⟩; exact hzero_BF f hf)
        (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun s a _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero]) h1
    have hev := eval₂_affineChartHom (RingHom.id E) eE 1 ptZ r
    simpa [eval₂_id] using hev.symm.trans h0
  let x_val : Bool × Fin n × Fin n → E := fun z =>
    (1 : Matrix (Fin n) (Fin n) E) z.2.1 z.2.2 + ∑ a, eE a z.2.1 z.2.2 * ptZ (z.1, a)
  have hXY : ∀ r ∈ unitEqs E n, eval x_val r = 0 := fun r hr =>
    hzero_P r (fun x _ => (mem_unitEqs_iff (matPt x)).mpr ⟨x, rfl⟩ r hr)
  obtain ⟨xH, hpt_xH⟩ := (mem_unitEqs_iff x_val).mp hXY
  have hxH_val : xH.val = Matrix.of fun i j => (1 : Matrix (Fin n) (Fin n) E) i j +
      ∑ a, inc (eB a i j) * ptE (e_split.symm (true, a)) := by
    ext i j; exact congrFun hpt_xH (true, i, j)
  have hxH_P : ∀ f ∈ S, eval₂ (Int.castRingHom E) (matPt xH) f = 0 := fun f hf => by
    rw [hpt_xH]
    have hmem : MvPolynomial.map (Int.castRingHom E) f ∈ vanIdeal P := fun x hx => by
      rw [eval_map]; exact (hP_eq x).mp hx f hf
    have := hzero_P _ hmem
    rwa [eval_map] at this
  have hxH_mem : xH ∈ H := hH_of_loc xH hxH_P (hxH_val ▸ hX_loc)
  have hq0 := hq xH hxH_mem
  have hev := eval₂_affineChartHom (RingHom.id E) eE 1 ptZ q
  simp only [eval₂_id, RingHom.id_apply] at hev
  rw [eval_rename, show ptE ∘ e_split.symm = ptZ from rfl]
  change eval ptZ (affineChartHom eE 1 q) = eval x_val q at hev
  rw [← hpt_xH] at hev
  exact hev.trans hq0

private lemma eval_fF_of_fO
    {F D E σ τ : Type} [Field F] [Field D] [Field E]
    (e_split : σ ≃ τ) (O : ValuationSubring D)
    (i_D_E : D →+* E) (F_to_D : F →+* D) (ι_FE : F →+* E)
    (hcomp : ∀ r, i_D_E (F_to_D r) = ι_FE r)
    (π : O) (hπ_ne : i_D_E π.val ≠ 0) (K : ℕ)
    (f_O : MvPolynomial σ O) (f_F : MvPolynomial τ F)
    (hf_O : MvPolynomial.map O.subtype f_O =
      C (π.val ^ K) * MvPolynomial.rename e_split.symm (MvPolynomial.map F_to_D f_F))
    (ptO : σ → O) (h0 : eval ptO f_O = 0) :
    eval ((fun z => i_D_E (ptO z).val) ∘ e_split.symm) (MvPolynomial.map ι_FE f_F) = 0 := by
  let ptE : σ → E := fun z => i_D_E (ptO z).val
  have h1 : eval ptE (MvPolynomial.map (i_D_E.comp O.subtype) f_O) = 0 := by
    rw [eval_map]
    have h := (MvPolynomial.hom_eval₂ f_O (RingHom.id O) (i_D_E.comp O.subtype) ptO).symm
    rw [RingHom.comp_id] at h
    exact h.trans (by rw [show eval₂ (RingHom.id O) ptO f_O = eval ptO f_O from rfl, h0, map_zero])
  have hfE_eq : MvPolynomial.map (i_D_E.comp O.subtype) f_O =
      C (i_D_E π.val ^ K) * MvPolynomial.rename e_split.symm (MvPolynomial.map ι_FE f_F) := by
    rw [← MvPolynomial.map_map, hf_O, map_mul, map_C, map_pow]
    congr 1
    rw [MvPolynomial.map_rename, MvPolynomial.map_map]
    exact congrArg (fun φ : F →+* E => MvPolynomial.rename e_split.symm (MvPolynomial.map φ f_F))
      (RingHom.ext hcomp)
  rw [hfE_eq, map_mul, eval_C, eval_rename] at h1
  exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hπ_ne)

private lemma rational_dense_hX_loc
    {n c d : ℕ} {B E D : Type} [Field B] [Field E] [Field D]
    (inc : B →+* E) (i_D_E : D →+* E)
    (loc : Set (Matrix (Fin n) (Fin n) E))
    (hloc_0 : (0 : Matrix (Fin n) (Fin n) E) ∈ loc)
    (hloc_1 : (1 : Matrix (Fin n) (Fin n) E) ∈ loc)
    (hloc_add : ∀ {a b}, a ∈ loc → b ∈ loc → a + b ∈ loc)
    (hloc_smul : ∀ (x : D) {a}, a ∈ loc → i_D_E x • a ∈ loc)
    (e : Fin (n * n) → Matrix (Fin n) (Fin n) B)
    (he_loc : ∀ a, (e a).map inc ∈ loc)
    (e_split : Fin c ⊕ Fin d ≃ Bool × Fin (n * n))
    (ptD : Fin c ⊕ Fin d → D) :
    (Matrix.of fun i j => (1 : Matrix (Fin n) (Fin n) E) i j +
      ∑ a, inc (e a i j) * i_D_E (ptD (e_split.symm (true, a)))) ∈ loc := by
  have hX_eq : (Matrix.of fun i j => (1 : Matrix (Fin n) (Fin n) E) i j +
      ∑ a, inc (e a i j) * i_D_E (ptD (e_split.symm (true, a)))) =
      1 + ∑ a : Fin (n * n), i_D_E (ptD (e_split.symm (true, a))) • (e a).map inc := by
    ext i j; simp only [Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, mul_comm, Matrix.map_apply]
  rw [hX_eq]
  refine hloc_add hloc_1 ?_
  have hsum : ∀ T : Finset (Fin (n * n)),
      (∑ a ∈ T, i_D_E (ptD (e_split.symm (true, a))) • (e a).map inc) ∈ loc := by
    intro T; induction T using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact hloc_0
    | @insert a T ha ih =>
      rw [Finset.sum_insert ha]
      exact hloc_add (hloc_smul (ptD (e_split.symm (true, a))) (he_loc a)) ih
  exact hsum Finset.univ

/-- Steps 6b-7 factored out of `rational_dense_of_descent` with abstract fields to avoid
`whnf` unfolding `V.valuation.Completion` and `Subfield.closure`. -/
private lemma rational_dense_step7
    {n c d : ℕ} {F B E Γ₀ : Type} [Field F] [Field B] [Field E]
    [LinearOrderedCommGroupWithZero Γ₀] [Valued E Γ₀]
    (ι_FB : F →+* B) (inc : B →+* E)
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ)
    (P H : Subgroup (Matrix (Fin n) (Fin n) E)ˣ)
    (loc : Set (Matrix (Fin n) (Fin n) E))
    (hP_eq : ∀ x, x ∈ P ↔ ∀ f ∈ S, eval₂ (Int.castRingHom _) (matPt x) f = 0)
    (hH_of_loc : ∀ x : (Matrix (Fin n) (Fin n) E)ˣ,
      (∀ f ∈ S, eval₂ (Int.castRingHom _) (matPt x) f = 0) → x.val ∈ loc → x ∈ H)
    (hvan_P : vanIdeal P = Ideal.map (MvPolynomial.map inc) (vanIdeal G))
    [(vanIdeal P).IsPrime]
    (D : Subfield E)
    (O : ValuationSubring D)
    (π : O)
    (hπ_irr : Irreducible π)
    [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O]
    (hπ_ne : π.val.val ≠ 0) (hπ_lt : Valued.v π.val.val < 1)
    (hcof : ∀ (γ : (Valued.v (R := E)).ValueGroup₀), 0 < γ →
      ∃ m : ℕ, Valued.v.restrict π.val.val ^ m < γ)
    (hO_val_le : ∀ x : O, Valued.v x.val.val ≤ 1)
    (hloc_0 : (0 : Matrix (Fin n) (Fin n) E) ∈ loc)
    (hloc_1 : (1 : Matrix (Fin n) (Fin n) E) ∈ loc)
    (hloc_add : ∀ {a b}, a ∈ loc → b ∈ loc → a + b ∈ loc)
    (hloc_smul : ∀ (x : D) {a}, a ∈ loc → x.val • a ∈ loc)
    (e : Fin (n * n) → Matrix (Fin n) (Fin n) B)
    (invE : Fin n → Fin n → Fin (n * n) → B)
    (he_loc : ∀ a, (e a).map inc ∈ loc)
    (hdual : ∀ a b : Fin (n * n), ∑ i : Fin n, ∑ j : Fin n, invE i j a * e b i j = if a = b then 1 else 0)
    (hrecon : ∀ u v i j, ∑ a, invE u v a * e a i j = if u = i ∧ v = j then 1 else 0)
    (B_F : Finset (MvPolynomial (Bool × Fin (n * n)) F))
    (hgen_chart : Ideal.map (affineChartHom e 1) (vanIdeal G) =
      Ideal.span (MvPolynomial.map ι_FB '' (B_F : Set _)))
    (piv : Fin c ↪ Bool × Fin (n * n))
    (e_split : Fin c ⊕ Fin d ≃ Bool × Fin (n * n))
    (he_split_inl : ∀ j, e_split (Sum.inl j) = piv j)
    (f_F : Fin c → MvPolynomial (Bool × Fin (n * n)) F)
    (J₀_F : Matrix (Fin c) (Fin c) F)
    (s_B : MvPolynomial (Bool × Fin (n * n)) B)
    (hf_mem : ∀ i, f_F i ∈ B_F)
    (hf_0 : ∀ i, eval (0 : Bool × Fin (n * n) → F) (f_F i) = 0)
    (hJ₀_F : ∀ i j, J₀_F i j = eval (0 : Bool × Fin (n * n) → F) (pderiv (piv j) (f_F i)))
    (hdet_F : IsUnit J₀_F.det)
    (hs_B0 : eval (0 : Bool × Fin (n * n) → B) s_B ≠ 0)
    (hs_span : ∀ f ∈ B_F, s_B * MvPolynomial.map ι_FB f ∈
      Ideal.span (Set.range fun i => MvPolynomial.map ι_FB (f_F i)))
    (K_i : Fin c → ℕ)
    (f_O : Fin c → MvPolynomial (Fin c ⊕ Fin d) O)
    (F_to_D : F →+* D)
    (hF_to_D_val : ∀ r, (F_to_D r).val = inc (ι_FB r))
    (hf_O : ∀ i, MvPolynomial.map O.subtype (f_O i) =
      C (π.val ^ K_i i) * MvPolynomial.rename e_split.symm (MvPolynomial.map F_to_D (f_F i))) :
    vanIdeal H ≤ vanIdeal P := by
  classical
  let fF : F →+* E := inc.comp ι_FB
  let ι_FE : F →+* E := inc.comp ι_FB
  let f_FD : Fin c → MvPolynomial (Fin c ⊕ Fin d) D := fun i =>
    MvPolynomial.rename e_split.symm (MvPolynomial.map F_to_D (f_F i))
  have hf_O0 : ∀ i, eval (0 : Fin c ⊕ Fin d → O) (f_O i) = 0 := fun i => by
    apply Subtype.ext; apply Subtype.ext
    change D.subtype (O.subtype (eval 0 (f_O i))) = 0
    have h1 : O.subtype (eval 0 (f_O i)) = eval 0 (MvPolynomial.map O.subtype (f_O i)) := by
      rw [eval_map]; exact MvPolynomial.hom_eval₂ (f_O i) (RingHom.id O) O.subtype 0
    rw [h1, hf_O i, map_mul, eval_C]
    have h2 : eval (0 : Fin c ⊕ Fin d → D) (f_FD i) = F_to_D (eval 0 (f_F i)) := by
      dsimp only [f_FD]
      rw [eval_rename, show (0 : Fin c ⊕ Fin d → D) ∘ e_split.symm = 0 from rfl, eval_map]
      have h := MvPolynomial.hom_eval₂ (f_F i) (RingHom.id F) F_to_D 0
      rw [RingHom.comp_id, show (fun z => F_to_D ((0 : Bool × Fin (n * n) → F) z)) = (0 : Bool × Fin (n * n) → D) from
        funext fun _ => map_zero F_to_D] at h
      exact h.symm
    rw [h2, hf_0 i, map_zero, mul_zero]; rfl
  let J₀_O : Matrix (Fin c) (Fin c) O := Matrix.of fun i j => eval 0 (pderiv (Sum.inl j) (f_O i))
  have hJ₀_det_eq : ∃ (s₀ : ℕ) (u₀ : Oˣ), J₀_O.det = u₀.val * π ^ s₀ := by
    have hne : J₀_O.det ≠ 0 := by
      have hmap : (D.subtype.comp O.subtype).mapMatrix J₀_O =
          Matrix.of fun i j => π.val.val ^ K_i i * fF (J₀_F i j) := by
        ext i j
        change D.subtype (O.subtype (eval 0 (pderiv (Sum.inl j) (f_O i)))) = _
        have h1 : O.subtype (eval 0 (pderiv (Sum.inl j) (f_O i))) =
            eval 0 (pderiv (Sum.inl j) (MvPolynomial.map O.subtype (f_O i))) := by
          rw [MvPolynomial.pderiv_map, eval_map]
          have h := MvPolynomial.hom_eval₂ (pderiv (Sum.inl j) (f_O i)) (RingHom.id O) O.subtype 0
          rw [RingHom.comp_id, show (fun z => O.subtype ((0 : Fin c ⊕ Fin d → O) z)) = (0 : Fin c ⊕ Fin d → D) from
            funext fun _ => map_zero O.subtype] at h
          exact h
        rw [h1, hf_O i, pderiv_mul, pderiv_C, zero_mul, zero_add, map_mul, eval_C]
        have h2 : eval (0 : Fin c ⊕ Fin d → D) (pderiv (Sum.inl j) (f_FD i)) = F_to_D (J₀_F i j) := by
          dsimp only [f_FD]
          rw [show pderiv (Sum.inl j) (MvPolynomial.rename e_split.symm (MvPolynomial.map F_to_D (f_F i))) =
              MvPolynomial.rename e_split.symm (pderiv (piv j) (MvPolynomial.map F_to_D (f_F i))) from by
                have hpx : e_split.symm (piv j) = Sum.inl j := by
                  rw [← he_split_inl j]; exact e_split.symm_apply_apply _
                have h := MvPolynomial.pderiv_rename e_split.symm.injective (piv j) (MvPolynomial.map F_to_D (f_F i))
                rwa [hpx] at h]
          rw [eval_rename, show (0 : Fin c ⊕ Fin d → D) ∘ e_split.symm = 0 from rfl,
            MvPolynomial.pderiv_map, eval_map, hJ₀_F i j]
          have h := MvPolynomial.hom_eval₂ (pderiv (piv j) (f_F i)) (RingHom.id F) F_to_D 0
          rw [RingHom.comp_id, show (fun z => F_to_D ((0 : Bool × Fin (n * n) → F) z)) = (0 : Bool × Fin (n * n) → D) from
            funext fun _ => map_zero F_to_D] at h
          exact h.symm
        rw [h2]; change π.val.val ^ K_i i * (F_to_D (J₀_F i j)).val = _; rw [hF_to_D_val]; rfl
      intro h0
      have hd0 : ((D.subtype.comp O.subtype).mapMatrix J₀_O).det = 0 := by
        rw [← RingHom.map_det, h0, map_zero]
      rw [hmap] at hd0
      have hsc : (Matrix.of fun i j : Fin c => π.val.val ^ K_i i * fF (J₀_F i j)) =
          Matrix.diagonal (fun i => π.val.val ^ K_i i) * fF.mapMatrix J₀_F := by
        ext i j; simp [Matrix.diagonal_mul]
      rw [hsc, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det] at hd0
      rcases mul_eq_zero.mp hd0 with hp | hJ
      · exact (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ hπ_ne) hp
      · exact hdet_F.ne_zero (fF.injective (by rwa [map_zero]))
    exact IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne hπ_irr
  obtain ⟨s₀, u₀, hdet_O⟩ := hJ₀_det_eq
  -- Step 7: Show every `q ∈ vanIdeal H` lies in `vanIdeal P`.
  intro q hq
  let eE : Fin (n * n) → Matrix (Fin n) (Fin n) E := fun a => (e a).map inc
  let invEE : Fin n → Fin n → Fin (n * n) → E := fun u v a => inc (invE u v a)
  have hreconE : ∀ u v i j, ∑ a, invEE u v a * eE a i j = if u = i ∧ v = j then 1 else 0 := by
    intro u v i j
    have := congrArg inc (hrecon u v i j)
    simp only [map_sum, map_mul, apply_ite inc, map_one, map_zero] at this; exact this
  have hdualE : ∀ a b, ∑ i, ∑ j, invEE i j a * eE b i j = if a = b then 1 else 0 := by
    intro a b
    have := congrArg inc (hdual a b)
    simp only [map_sum, map_mul, apply_ite inc, map_one, map_zero] at this; exact this
  let q_chart : MvPolynomial (Fin c ⊕ Fin d) E :=
    MvPolynomial.rename e_split.symm (affineChartHom eE 1 q)
  let f_E : Fin c → MvPolynomial (Fin c ⊕ Fin d) E :=
    fun i => MvPolynomial.map (D.subtype.comp O.subtype) (f_O i)
  let s_E : MvPolynomial (Fin c ⊕ Fin d) E :=
    MvPolynomial.rename e_split.symm (MvPolynomial.map inc s_B)
  have hO_sub : ∀ x ∈ (fun r : O => r.val.val) '' Set.univ, Valued.v x ≤ 1 := by
    rintro _ ⟨r, -, rfl⟩; exact hO_val_le r
  have hO_inf : ((fun r : O => r.val.val) '' Set.univ).Infinite := by
    have hinj : Function.Injective (fun k : ℕ => π.val.val ^ k) := fun a b hab => by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h := congrArg Valued.v hab; rw [map_pow, map_pow] at h
        have hlt' := pow_lt_pow_right_of_lt_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff Valued.v).mpr hπ_ne)) hπ_lt hlt
        exact lt_irrefl _ (h ▸ hlt')
      · have h := congrArg Valued.v hab; rw [map_pow, map_pow] at h
        have hlt' := pow_lt_pow_right_of_lt_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff Valued.v).mpr hπ_ne)) hπ_lt hgt
        exact lt_irrefl _ (h.symm ▸ hlt')
    exact (Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨k, rfl⟩; exact ⟨π ^ k, trivial, by simp⟩)
  have hsol : ∀ α : ℕ, 2 * s₀ + 2 ≤ α → ∀ uE : Fin d → E,
      (∀ l, uE l ∈ (fun r : O => r.val.val) '' Set.univ) →
      ∃ yE : Fin c → E,
        (∀ j, Valued.v (yE j) ≤ Valued.v π.val.val ^ (α - s₀ - 1)) ∧
        (∀ i, eval (Sum.elim yE (fun l => π.val.val ^ α * uE l)) (f_E i) = 0) ∧
        (eval (Sum.elim yE (fun l => π.val.val ^ α * uE l)) s_E ≠ 0 →
          eval (Sum.elim yE (fun l => π.val.val ^ α * uE l)) q_chart = 0) := by
    intro α hα uE huE
    choose uO _ huO using huE
    obtain ⟨yO, hy_dvd, hy_f⟩ := newton_solution_near_origin hπ_irr f_O hf_O0 J₀_O (fun _ _ => rfl) hdet_O α hα uO
    let ptO : Fin c ⊕ Fin d → O := Sum.elim yO (fun l => π ^ α * uO l)
    let ptE : Fin c ⊕ Fin d → E := fun z => (ptO z).val.val
    have hptE_eq : ptE = Sum.elim (fun j => (yO j).val.val) (fun l => π.val.val ^ α * uE l) := by
      funext z; cases z with
      | inl j => rfl
      | inr l =>
        have h := huO l
        dsimp only at h
        change π.val.val ^ α * (uO l).val.val = π.val.val ^ α * uE l
        rw [h]
    have hmap_ev : ∀ (f : MvPolynomial (Fin c ⊕ Fin d) O) (x : Fin c ⊕ Fin d → O),
        eval (fun z => (x z).val.val) (MvPolynomial.map (D.subtype.comp O.subtype) f) = (eval x f).val.val :=
      fun f x => by
        rw [eval_map]
        exact (MvPolynomial.hom_eval₂ f (RingHom.id O) (D.subtype.comp O.subtype) x).symm
    refine ⟨fun j => (yO j).val.val, fun j => ?_, fun i => ?_, fun hs_ne => ?_⟩
    · obtain ⟨r, hr⟩ := hy_dvd j
      have : (yO j).val.val = π.val.val ^ (α - s₀ - 1) * r.val.val := by
        simpa using congrArg (fun x : O => x.val.val) hr
      dsimp only; rw [this, map_mul, map_pow]; exact mul_le_of_le_one_right zero_le (hO_val_le r)
    · rw [← hptE_eq, show f_E i = MvPolynomial.map (D.subtype.comp O.subtype) (f_O i) from rfl,
        hmap_ev (f_O i) ptO, show eval ptO (f_O i) = 0 from hy_f i]; rfl
    · rw [← hptE_eq] at hs_ne ⊢
      have hzero_fF : ∀ i, eval (ptE ∘ e_split.symm) (MvPolynomial.map ι_FE (f_F i)) = 0 := fun i =>
        eval_fF_of_fO e_split O D.subtype F_to_D ι_FE hF_to_D_val π hπ_ne (K_i i) (f_O i) (f_F i) (hf_O i) ptO (hy_f i)
      have hX_loc := rational_dense_hX_loc inc D.subtype loc
        hloc_0 hloc_1 hloc_add hloc_smul e he_loc e_split (fun z => (ptO z).val)
      exact rational_dense_pt_zero ι_FB inc S G P H hP_eq loc hH_of_loc
        hvan_P e B_F hgen_chart e_split f_F s_B hs_span ptE hzero_fF hs_ne hX_loc hq
  have hdet_E : IsUnit (Matrix.of fun i j : Fin c => eval (0 : Fin c ⊕ Fin d → E) (pderiv (Sum.inl j) (f_E i))).det := by
    have hmap : (D.subtype.comp O.subtype).mapMatrix J₀_O =
        Matrix.of fun i j : Fin c => eval (0 : Fin c ⊕ Fin d → E) (pderiv (Sum.inl j) (f_E i)) := by
      ext i j
      change D.subtype (O.subtype (eval 0 (pderiv (Sum.inl j) (f_O i)))) =
        eval 0 (pderiv (Sum.inl j) (MvPolynomial.map (D.subtype.comp O.subtype) (f_O i)))
      rw [MvPolynomial.pderiv_map, eval_map]
      exact MvPolynomial.hom_eval₂ _ (RingHom.id O) (D.subtype.comp O.subtype) 0
    rw [← hmap, ← RingHom.map_det, hdet_O, map_mul, map_pow]
    exact ((u₀.isUnit.map (D.subtype.comp O.subtype)).mul
      ((isUnit_iff_ne_zero.mpr hπ_ne).pow s₀))
  have hf_E0 : ∀ i, eval (0 : Fin c ⊕ Fin d → E) (f_E i) = 0 := fun i => by
    have := congrArg (fun x : O => x.val.val) (hf_O0 i)
    rw [show (0 : O).val.val = 0 from rfl] at this
    rw [← this, eval_map]
    have h := (MvPolynomial.hom_eval₂ (f_O i) (RingHom.id O) (D.subtype.comp O.subtype) 0).symm
    simpa [eval₂_id] using h
  have hs_E0 : eval (0 : Fin c ⊕ Fin d → E) s_E ≠ 0 := by
    dsimp only [s_E]; rw [eval_rename, show (0 : Fin c ⊕ Fin d → E) ∘ e_split.symm = 0 from rfl, eval_map]
    have h := MvPolynomial.hom_eval₂ s_B (RingHom.id B) inc (0 : Bool × Fin (n * n) → B)
    have hev : eval₂ inc 0 s_B = inc (eval 0 s_B) := by simpa [eval₂_id] using h.symm
    rw [hev]; exact fun h0 => hs_B0 (inc.injective (by rwa [map_zero]))
  obtain ⟨s', hs'_0, hs'_mem⟩ := slice_ideal_of_newton_solutions (Valued.v (R := E)).restrict
    (fun x hx => by
      rw [← map_one (Valued.v (R := E)).restrict]
      exact (Valuation.restrict_le_iff Valued.v).mpr (by simpa using hO_sub x hx))
    hO_inf hπ_ne
    (by
      rw [← map_one (Valued.v (R := E)).restrict]
      exact (Valuation.restrict_lt_iff Valued.v).mpr (by simpa using hπ_lt))
    hcof
    f_E hf_E0 (Matrix.of fun i j => eval 0 (pderiv (Sum.inl j) (f_E i))) (fun _ _ => rfl) hdet_E
    s_E q_chart hs_E0 (2 * s₀ + 2)
    (fun α hα uE huE => by
      obtain ⟨yE, hy_le, hy_f, hy_q⟩ := hsol α hα uE huE
      refine ⟨yE, fun j => ?_, hy_f, hy_q⟩
      rw [← map_pow]
      exact (Valuation.restrict_le_iff Valued.v).mpr (by simpa [map_pow] using hy_le j))
  have hs'_in_chart : MvPolynomial.rename e_split (s' * q_chart) ∈
      Ideal.map (affineChartHom eE 1) (vanIdeal P) := by
    have hfE_mem : ∀ i, MvPolynomial.rename e_split (f_E i) ∈ Ideal.map (affineChartHom eE 1) (vanIdeal P) := by
      intro i
      have hfeq : MvPolynomial.rename e_split (f_E i) =
          C (π.val.val ^ K_i i) * MvPolynomial.map ι_FE (f_F i) := by
        dsimp only [f_E]
        rw [show MvPolynomial.map (D.subtype.comp O.subtype) (f_O i) =
            MvPolynomial.map D.subtype (MvPolynomial.map O.subtype (f_O i)) from (MvPolynomial.map_map _ _ _).symm,
          hf_O i, map_mul, map_C, map_mul, rename_C]
        congr 1
        rw [MvPolynomial.map_rename, MvPolynomial.rename_rename,
          show e_split ∘ e_split.symm = id from funext e_split.apply_symm_apply,
          MvPolynomial.rename_id, MvPolynomial.map_map]
        exact congrArg (fun φ : F →+* E => MvPolynomial.map φ (f_F i)) (RingHom.ext hF_to_D_val)
      rw [hfeq]
      refine Ideal.mul_mem_left _ _ ?_
      have hm : MvPolynomial.map ι_FB (f_F i) ∈ Ideal.map (affineChartHom e 1) (vanIdeal G) :=
        hgen_chart ▸ Ideal.subset_span ⟨f_F i, Finset.mem_coe.mpr (hf_mem i), rfl⟩
      have hmap : MvPolynomial.map inc (MvPolynomial.map ι_FB (f_F i)) ∈
          Ideal.map (affineChartHom eE 1) (vanIdeal P) := by
        refine Submodule.span_induction
          (by rintro _ ⟨pB, hpB, rfl⟩
              rw [map_affineChartHom inc e 1 pB,
                show (1 : Matrix (Fin n) (Fin n) B).map inc = 1 by
                  ext u v; simp [Matrix.one_apply, apply_ite inc]]
              exact Ideal.mem_map_of_mem _ (hvan_P ▸ Ideal.mem_map_of_mem _ hpB))
          (by rw [map_zero]; exact Ideal.zero_mem _)
          (fun a b _ _ ha hb => by rw [map_add]; exact Ideal.add_mem _ ha hb)
          (fun r a _ ha => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha)
          hm
      rwa [MvPolynomial.map_map] at hmap
    refine Submodule.span_induction
      (p := fun r _ => MvPolynomial.rename e_split r ∈ Ideal.map (affineChartHom eE 1) (vanIdeal P))
      (by rintro _ ⟨i, rfl⟩; exact hfE_mem i)
      (by rw [map_zero]; exact Ideal.zero_mem _)
      (fun a b _ _ ha hb => by rw [map_add]; exact Ideal.add_mem _ ha hb)
      (fun r a _ ha => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha)
      hs'_mem
  rw [map_mul, show MvPolynomial.rename e_split q_chart = affineChartHom eE 1 q from by
    dsimp only [q_chart]; rw [MvPolynomial.rename_rename,
      show e_split ∘ e_split.symm = id from funext e_split.apply_symm_apply, MvPolynomial.rename_id]; rfl] at hs'_in_chart
  let s'' : MvPolynomial (Bool × Fin n × Fin n) E :=
    affineChartInv invEE 1 (MvPolynomial.rename e_split s')
  have hs''_q : s'' * q ∈ vanIdeal P := by
    have h1 : affineChartInv invEE 1 (MvPolynomial.rename e_split s' * affineChartHom eE 1 q) ∈ vanIdeal P :=
      Submodule.span_induction
        (by rintro _ ⟨p, hp, rfl⟩; rwa [affineChart_left_inv eE invEE 1 hreconE])
        (by rw [map_zero]; exact (vanIdeal P).zero_mem)
        (fun a b _ _ ha hb => by rw [map_add]; exact (vanIdeal P).add_mem ha hb)
        (fun r a _ ha => by rw [smul_eq_mul, map_mul]; exact (vanIdeal P).mul_mem_left _ ha)
        hs'_in_chart
    rwa [map_mul, affineChart_left_inv eE invEE 1 hreconE] at h1
  have hs''_not : s'' ∉ vanIdeal P := fun hm => by
    have h0 := hm 1 P.one_mem
    have hev : eval (matPt 1) s'' = eval (0 : Fin c ⊕ Fin d → E) s' := by
      have h := eval₂_affineChartHom (RingHom.id E) eE 1 0 s''
      have h0e : eval (0 : Bool × Fin (n * n) → E) (affineChartHom eE 1 s'') = eval (matPt 1) s'' := by
        have h1 : (fun z : Bool × Fin n × Fin n => if z.2.1 = z.2.2 then (1 : E) else 0) = matPt 1 := by
          funext ⟨bl, i, j⟩; cases bl <;> simp [matPt, Matrix.one_apply]
        rw [← h1]
        simpa only [eval₂_id, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
          RingHom.id_apply, Matrix.one_apply, ite_self] using h
      rw [← h0e, affineChart_right_inv eE invEE 1 hdualE, eval_rename]; rfl
    exact hs'_0 (hev.symm.trans h0)
  have hP_pr : (vanIdeal P).IsPrime := inferInstance
  exact (hP_pr.mem_or_mem hs''_q).resolve_left hs''_not

/-- Step 5 factored out of `rational_dense_of_descent` with abstract fields `F, B`. -/
private lemma rational_dense_step5
    {n : ℕ} {F B : Type} [Field F] [Field B] [IsAlgClosed B]
    (ι_FB : F →+* B)
    (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ)
    [(vanIdeal G).IsPrime]
    (eB : Fin (n * n) → Matrix (Fin n) (Fin n) B)
    (invEB : Fin n → Fin n → Fin (n * n) → B)
    (hdualB : ∀ a b, ∑ i, ∑ j, invEB i j a * eB b i j = if a = b then 1 else 0)
    (hreconB : ∀ u v i j, ∑ a, invEB u v a * eB a i j = if u = i ∧ v = j then 1 else 0)
    (B_F : Finset (MvPolynomial (Bool × Fin (n * n)) F))
    (hgen_chart : Ideal.map (affineChartHom eB 1) (vanIdeal G) =
      Ideal.span (MvPolynomial.map ι_FB '' (B_F : Set _))) :
    ∃ (c : ℕ) (piv : Fin c ↪ Bool × Fin (n * n))
      (f_F : Fin c → MvPolynomial (Bool × Fin (n * n)) F)
      (J₀_F : Matrix (Fin c) (Fin c) F)
      (s_B : MvPolynomial (Bool × Fin (n * n)) B),
      (∀ i, f_F i ∈ B_F) ∧
      (∀ i, eval (0 : Bool × Fin (n * n) → F) (f_F i) = 0) ∧
      (∀ i j, J₀_F i j = eval (0 : Bool × Fin (n * n) → F) (pderiv (piv j) (f_F i))) ∧
      IsUnit J₀_F.det ∧
      eval (0 : Bool × Fin (n * n) → B) s_B ≠ 0 ∧
      (∀ f ∈ B_F, s_B * MvPolynomial.map ι_FB f ∈
        Ideal.span (Set.range fun i => MvPolynomial.map ι_FB (f_F i))) := by
  classical
  let I_chart_B : Ideal (MvPolynomial (Bool × Fin (n * n)) B) :=
    Ideal.map (affineChartHom eB 1) (vanIdeal G)
  obtain ⟨c', cols', g_sm, D_sm, hgs_mem, hDs_1, hDs_span, _⟩ := exists_smooth_slice_at_one G
  have h0_evB : ∀ q, eval (0 : Bool × Fin (n * n) → B) (affineChartHom eB 1 q) = eval (matPt 1) q := by
    intro q
    have h := eval₂_affineChartHom (RingHom.id B) eB 1 0 q
    have h1 : (fun z : Bool × Fin n × Fin n => if z.2.1 = z.2.2 then (1 : B) else 0) = matPt 1 := by
      funext ⟨bl, i, j⟩; cases bl <;> simp [matPt, Matrix.one_apply]
    rw [← h1]
    simpa only [eval₂_id, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
      RingHom.id_apply, Matrix.one_apply, ite_self] using h
  have h0_chart : ∀ q ∈ I_chart_B, eval (0 : Bool × Fin (n * n) → B) q = 0 := fun q hq =>
    Submodule.span_induction
      (p := fun r _ => eval (0 : Bool × Fin (n * n) → B) r = 0)
      (by rintro _ ⟨p, hp, rfl⟩; rw [h0_evB]; exact hp 1 G.one_mem)
      (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun r a _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero]) hq
  let g'_sm : Fin c' → MvPolynomial (Bool × Fin (n * n)) B := fun i => affineChartHom eB 1 (g_sm i)
  let D'_sm : MvPolynomial (Bool × Fin (n * n)) B := affineChartHom eB 1 D_sm
  have hli_chart : LinearIndependent B (fun i : Fin c' => fun w : Bool × Fin (n * n) =>
      eval (0 : Bool × Fin (n * n) → B) (pderiv w (g'_sm i))) :=
    full_row_rank_affineChart eB invEB 1 hreconB g_sm cols' (by
      have : (fun z : Bool × Fin n × Fin n => (1 : Matrix (Fin n) (Fin n) B) z.2.1 z.2.2) = matPt 1 := by
        funext ⟨bl, i, j⟩; cases bl <;> simp [matPt]
      rwa [this])
  obtain ⟨c_s, sel_s, cols_s, hdet_s, hspan_s⟩ := extract_row_basis
    (fun i : Fin c' => fun w : Bool × Fin (n * n) => eval (0 : Bool × Fin (n * n) → B) (pderiv w (g'_sm i)))
  have hsel_s_inj : Function.Injective sel_s := fun i j h => by
    have hdet_T : IsUnit (Matrix.of fun a b : Fin c_s =>
        eval (0 : Bool × Fin (n * n) → B) (pderiv (cols_s b) (g'_sm (sel_s a)))).transpose.det := by
      rwa [Matrix.det_transpose]
    have hli_sel : LinearIndependent B (fun a : Fin c_s => fun w : Bool × Fin (n * n) =>
        eval (0 : Bool × Fin (n * n) → B) (pderiv w (g'_sm (sel_s a)))) := by
      rw [Fintype.linearIndependent_iff]; intro v hv
      have hm : (Matrix.of fun a b : Fin c_s =>
          eval (0 : Bool × Fin (n * n) → B) (pderiv (cols_s b) (g'_sm (sel_s a)))).transpose.mulVec v = 0 := by
        funext b; have := congrFun hv (cols_s b)
        simpa [Matrix.mulVec, dotProduct, mul_comm] using this
      have hv0 := congrArg ((Matrix.of fun a b : Fin c_s =>
          eval (0 : Bool × Fin (n * n) → B) (pderiv (cols_s b) (g'_sm (sel_s a)))).transpose⁻¹).mulVec hm
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_T, Matrix.one_mulVec, Matrix.mulVec_zero] at hv0
      intro a; exact congrFun hv0 a
    have hzero := (Fintype.linearIndependent_iff.mp hli_sel) (Pi.single i 1 - Pi.single j 1) (by
      funext w
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib,
        Pi.zero_apply]
      rw [Finset.sum_eq_single i (fun _ _ hne => by simp [Pi.single_eq_of_ne hne]) (fun hm => (hm (Finset.mem_univ i)).elim),
          Finset.sum_eq_single j (fun _ _ hne => by simp [Pi.single_eq_of_ne hne]) (fun hm => (hm (Finset.mem_univ j)).elim)]
      simp [h])
    by_contra hne; have hi := hzero i; simp [Pi.single_eq_of_ne hne] at hi
  have hcs_eq : c_s = c' := by
    have hle1 : c_s ≤ c' := by simpa using Fintype.card_le_of_injective sel_s hsel_s_inj
    have hle2 : c' ≤ c_s := by
      have hsub : Submodule.span B (Set.range fun i : Fin c' => fun w : Bool × Fin (n * n) =>
            eval (0 : Bool × Fin (n * n) → B) (pderiv w (g'_sm i))) ≤
          Submodule.span B (Set.range fun i : Fin c_s => fun w : Bool × Fin (n * n) =>
            eval (0 : Bool × Fin (n * n) → B) (pderiv w (g'_sm (sel_s i)))) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨a, rfl⟩
        obtain ⟨coeff, hcoeff⟩ := hspan_s a
        change (fun w => eval (0 : Bool × Fin (n * n) → B) (pderiv w (g'_sm a))) ∈ _
        rw [hcoeff]
        exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have h1 := finrank_span_eq_card hli_chart
      have h2 := finrank_span_le_card (R := B) (Set.range fun i : Fin c_s => fun w : Bool × Fin (n * n) =>
        eval (0 : Bool × Fin (n * n) → B) (pderiv w (g'_sm (sel_s i))))
      have h3 := Submodule.finrank_mono hsub
      have h4 : (Set.range fun i : Fin c_s => fun w : Bool × Fin (n * n) =>
          eval (0 : Bool × Fin (n * n) → B) (pderiv w (g'_sm (sel_s i)))).toFinset.card ≤ c_s := by
        rw [Set.toFinset_range]
        exact Finset.card_image_le.trans (by simp)
      rw [Fintype.card_fin] at h1
      calc c' = _ := h1.symm
        _ ≤ _ := h3
        _ ≤ _ := by simpa using h2
        _ ≤ c_s := h4
    omega
  have hsel_s_surj : Function.Surjective sel_s :=
    ((Fintype.bijective_iff_injective_and_card sel_s).mpr ⟨hsel_s_inj, by simp [hcs_eq]⟩).2
  have hD'_span : ∀ h ∈ I_chart_B, ∃ M : ℕ, D'_sm ^ M * h ∈ Ideal.span (Set.range fun i => g'_sm (sel_s i)) := by
    intro h hh
    have hpre : affineChartInv invEB 1 h ∈ vanIdeal G := by
      refine Submodule.span_induction
        (p := fun r _ => affineChartInv invEB 1 r ∈ vanIdeal G)
        ?_ (by rw [map_zero]; exact (vanIdeal G).zero_mem)
        (fun a b _ _ ha hb => by rw [map_add]; exact (vanIdeal G).add_mem ha hb)
        (fun r a _ ha => by rw [smul_eq_mul, map_mul]; exact (vanIdeal G).mul_mem_left _ ha) hh
      rintro _ ⟨p, hp, rfl⟩
      rwa [affineChart_left_inv eB invEB 1 hreconB]
    obtain ⟨M, hM⟩ := hDs_span _ hpre
    have hmap := Submodule.span_induction
      (p := fun q _ => affineChartHom eB 1 q ∈ Ideal.span (Set.range fun i => g'_sm (sel_s i)))
      (by rintro _ ⟨j, rfl⟩
          obtain ⟨i, rfl⟩ := hsel_s_surj j
          exact Ideal.subset_span ⟨i, rfl⟩)
      (by rw [map_zero]; exact Ideal.zero_mem _)
      (fun a b _ _ ha hb => by rw [map_add]; exact Ideal.add_mem _ ha hb)
      (fun r a _ ha => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha)
      hM
    rw [map_mul, map_pow, affineChart_right_inv eB invEB 1 hdualB] at hmap
    exact ⟨M, hmap⟩
  exact smooth_slice_from_generators ι_FB B_F I_chart_B hgen_chart h0_chart cols_s
    (fun i => g'_sm (sel_s i)) D'_sm
    (fun i => Ideal.mem_map_of_mem _ (hgs_mem (sel_s i)))
    (by rw [h0_evB]; exact hDs_1)
    hD'_span
    (by
      have hm : (eval (0 : Bool × Fin (n * n) → B)).mapMatrix
          (Matrix.of fun i j : Fin c_s => pderiv (cols_s j) (g'_sm (sel_s i))) =
          Matrix.of fun i j : Fin c_s => eval (0 : Bool × Fin (n * n) → B) (pderiv (cols_s j) (g'_sm (sel_s i))) := rfl
      rw [RingHom.map_det (eval (0 : Bool × Fin (n * n) → B)), hm]
      exact hdet_s.ne_zero)

/-- Main theorem of `RationalDenseB`: the `D`-rational points `H = P ∩ loc` are Zariski-dense
in `P` (i.e., `vanIdeal H = vanIdeal P`)! -/
theorem rational_dense_of_descent
    {p n : ℕ} [Fact p.Prime] {F : Type} [Field F] [CharP F p]
    (V : ValuationSubring (AlgebraicClosure F))
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (ι_B : AlgebraicClosure (ZMod p) →+* AlgebraicClosure F)
    (G₀ : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure (ZMod p)))ˣ)
    (P H : Subgroup (Matrix (Fin n) (Fin n) V.valuation.Completion)ˣ)
    (hG_eq : ∀ x, x ∈ G ↔ ∀ f ∈ S, eval₂ (Int.castRingHom _) (matPt x) f = 0)
    (hG_int : ∀ f h, (∀ g ∈ G, eval (matPt g) (f * h) = 0) →
      (∀ g ∈ G, eval (matPt g) f = 0) ∨ (∀ g ∈ G, eval (matPt g) h = 0))
    (hσ_open : IsOpen (σ.ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)))
    (hσ_stab : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hP_eq : ∀ x, x ∈ P ↔ ∀ f ∈ S, eval₂ (Int.castRingHom _) (matPt x) f = 0)
    (hH_eq : ∀ x, x ∈ H ↔ (∀ f ∈ S, eval₂ (Int.castRingHom _) (matPt x) f = 0) ∧
      x.val ∈ closure {a : Matrix (Fin n) (Fin n) V.valuation.Completion |
        ∃ b : Matrix (Fin n) (Fin n) (AlgebraicClosure F),
          ((∀ i j, IsSeparable F (b i j)) ∧
            ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
              ∀ i j, b (σ g i) (σ g j) = g (b i j)) ∧
          ∀ i j, a i j = IAN.inc V (b i j)})
    (hvan_G : vanIdeal G = Ideal.map (MvPolynomial.map ι_B) (vanIdeal G₀))
    (hvan_P : vanIdeal P = Ideal.map (MvPolynomial.map (IAN.inc V)) (vanIdeal G))
    (hP_prime : (vanIdeal P).IsPrime)
    {π : ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap
      (Subfield.closure (closure (Set.range fun x : F =>
        IAN.inc V (algebraMap F (AlgebraicClosure F) x)))).subtype)}
    (hπ_irr : Irreducible π)
    (hO_dvr : IsDiscreteValuationRing ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap
      (Subfield.closure (closure (Set.range fun x : F =>
        IAN.inc V (algebraMap F (AlgebraicClosure F) x)))).subtype))
    (hO_complete : IsAdicComplete (maximalIdeal ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap
      (Subfield.closure (closure (Set.range fun x : F =>
        IAN.inc V (algebraMap F (AlgebraicClosure F) x)))).subtype))
      ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap
        (Subfield.closure (closure (Set.range fun x : F =>
          IAN.inc V (algebraMap F (AlgebraicClosure F) x)))).subtype))
    (hπ_ne : π.val.val ≠ 0)
    (hπ_lt : Valued.v π.val.val < 1)
    (hval_D : ∀ x : Subfield.closure (closure (Set.range fun x : F =>
        IAN.inc V (algebraMap F (AlgebraicClosure F) x))),
      x.val ≠ 0 → ∃ k : ℤ, Valued.v x.val = Valued.v π.val.val ^ k)
    (hcof : ∀ γ : (Valued.v (R := V.valuation.Completion)).ValueGroup₀,
      0 < γ → ∃ m : ℕ, Valued.v.restrict π.val.val ^ m < γ) :
    vanIdeal H = vanIdeal P := by
  classical
  let B := AlgebraicClosure F
  let Γ := B ≃ₐ[F] B
  let E := V.valuation.Completion
  let inc : B →+* E := IAN.inc V
  let fF : F →+* E := inc.comp (algebraMap F B)
  let OE := (Valued.v (R := E)).valuationSubring
  let D : Subfield E := Subfield.closure (closure (Set.range fun x : F => inc (algebraMap F B x)))
  let O := OE.comap D.subtype
  let loc : Set (Matrix (Fin n) (Fin n) E) :=
    closure {a | ∃ b : Matrix (Fin n) (Fin n) B,
      ((∀ i j, IsSeparable F (b i j)) ∧ ∀ g : Γ, ∀ i j, b (σ g i) (σ g j) = g (b i j)) ∧
      ∀ i j, a i j = inc (b i j)}
  haveI : CharP B p := charP_of_injective_ringHom (algebraMap F B).injective p
  haveI : CharP E p := charP_of_injective_ringHom inc.injective p
  haveI : IsAlgClosed B := IsAlgClosure.isAlgClosed F
  haveI : IsAlgClosed E := IAN.closed_inc V
  haveI : IsDiscreteValuationRing O := hO_dvr
  haveI : IsAdicComplete (maximalIdeal O) O := hO_complete
  haveI : (vanIdeal G).IsPrime := by
    refine ⟨?_, fun {a b} hab => hG_int a b hab⟩
    intro htop
    have h1 : (1 : MvPolynomial (Bool × Fin n × Fin n) B) ∈ vanIdeal G := htop ▸ Submodule.mem_top
    have := h1 1 G.one_mem; simp at this
  haveI : (vanIdeal P).IsPrime := hP_prime
  -- Inclusion `vanIdeal P ≤ vanIdeal H` is trivial because `H ≤ P`.
  have hP_le_H : vanIdeal P ≤ vanIdeal H := fun q hq x hx =>
    hq x ((hP_eq x).mpr ((hH_eq x).mp hx).1)
  refine le_antisymm ?_ hP_le_H
  -- Step 1: Closure properties of `loc` and `D = closure (range fF)`.
  have hD_cl : (D : Set E) = closure (Set.range fF) := by
    let hcl_sub : Subfield E :=
      { carrier := closure (Set.range fF), add_mem' := fun {a b} ha hb =>
          map_mem_closure₂ continuous_add ha hb fun _ ⟨x, hx⟩ _ ⟨y, hy⟩ =>
            ⟨x + y, by rw [map_add, hx, hy]⟩
        zero_mem' := subset_closure ⟨0, map_zero fF⟩
        one_mem' := subset_closure ⟨1, map_one fF⟩
        neg_mem' := fun {a} ha =>
          map_mem_closure continuous_neg ha fun _ ⟨x, hx⟩ =>
            ⟨-x, by rw [map_neg, hx]⟩
        mul_mem' := fun {a b} ha hb =>
          map_mem_closure₂ continuous_mul ha hb fun _ ⟨x, hx⟩ _ ⟨y, hy⟩ =>
            ⟨x * y, by rw [map_mul, hx, hy]⟩
        inv_mem' := fun {a} ha => by
          by_cases h0 : a = 0
          · rw [h0, inv_zero]; exact subset_closure ⟨0, map_zero fF⟩
          · rw [mem_closure_iff_nhds]
            intro U hU
            have hpre : Inv.inv ⁻¹' U ∈ nhds a := (continuousAt_inv₀ h0).preimage_mem_nhds hU
            have hne_s : ({0} : Set E)ᶜ ∈ nhds a := isOpen_compl_singleton.mem_nhds h0
            obtain ⟨y, hyU, x, rfl⟩ := mem_closure_iff_nhds.mp ha _ (inter_mem hpre hne_s)
            exact ⟨(fF x)⁻¹, hyU.1, ⟨x⁻¹, map_inv₀ fF x⟩⟩ }
    exact Set.Subset.antisymm (show Subfield.closure (closure (Set.range fF)) ≤ hcl_sub from
      Subfield.closure_le.mpr Set.Subset.rfl) Subfield.subset_closure
  have hloc_add : ∀ {a b}, a ∈ loc → b ∈ loc → a + b ∈ loc := fun {a b} ha hb =>
    map_mem_closure₂ continuous_add ha hb fun _ ⟨ba, hda, hba⟩ _ ⟨bb, hdb, hbb⟩ =>
      ⟨ba + bb, ⟨fun i j => mem_separableClosure_iff.mp
            ((separableClosure F B).add_mem (mem_separableClosure_iff.mpr (hda.1 i j))
              (mem_separableClosure_iff.mpr (hdb.1 i j))),
          fun g i j => by
          change ba (σ g i) (σ g j) + bb (σ g i) (σ g j) = g (ba i j + bb i j)
          rw [map_add, hda.2 g i j, hdb.2 g i j]⟩,
        fun i j => by change _ + _ = inc (ba i j + bb i j); rw [map_add, hba i j, hbb i j]⟩
  have hloc_smul : ∀ (d : D) {a}, a ∈ loc → d.val • a ∈ loc := fun d {a} ha => by
    have hd : d.val ∈ closure (Set.range fF) := hD_cl ▸ d.2
    have hcont : Continuous (fun p : E × Matrix (Fin n) (Fin n) E => p.1 • p.2) := continuous_smul
    exact map_mem_closure₂ hcont hd ha fun _ ⟨r, hr⟩ _ ⟨b, hdb, hb⟩ =>
      ⟨algebraMap F B r • b,
        ⟨fun i j => mem_separableClosure_iff.mp ((separableClosure F B).mul_mem
            (IntermediateField.algebraMap_mem (separableClosure F B) r)
            (mem_separableClosure_iff.mpr (hdb.1 i j))),
          fun g i j => by
            change algebraMap F B r * b (σ g i) (σ g j) = g (algebraMap F B r * b i j)
            rw [map_mul, g.commutes r, hdb.2 g i j]⟩,
        fun i j => by
          change _ * _ = inc (algebraMap F B r * b i j)
          rw [map_mul, ← hr, hb i j]; rfl⟩
  have hloc_1 : (1 : Matrix (Fin n) (Fin n) E) ∈ loc := subset_closure
    ⟨1, ⟨fun i j => by
        by_cases h : i = j
        · subst h; rw [Matrix.one_apply_eq]; exact mem_separableClosure_iff.mp (separableClosure F B).one_mem
        · rw [Matrix.one_apply_ne h]; exact mem_separableClosure_iff.mp (separableClosure F B).zero_mem,
      fun g i j => by simp [Matrix.one_apply, (σ g).injective.eq_iff, apply_ite g]⟩,
      fun i j => by simp [Matrix.one_apply, apply_ite inc]⟩
  -- Step 2: Finite generating set `T₀` of `vanIdeal G₀`, finite Galois `M / F`.
  obtain ⟨T₀, hT₀⟩ := IsNoetherian.noetherian (vanIdeal G₀)
  let S_coeff : Finset B := T₀.biUnion fun p => p.support.image fun μ => ι_B (p.coeff μ)
  have hS_sep : ∀ z ∈ S_coeff, IsSeparable F z := fun z hz => by
    obtain ⟨p, -, hz'⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨μ, -, rfl⟩ := Finset.mem_image.mp hz'
    exact isSeparable_of_alg_zmod ι_B (p.coeff μ)
  let E_c : IntermediateField F B := IntermediateField.adjoin F (S_coeff : Set B)
  haveI : FiniteDimensional F E_c :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  let U : Subgroup Γ := σ.ker ⊓ E_c.fixingSubgroup
  have hU_open : IsOpen (U : Set Γ) :=
    IsOpen.inter hσ_open (IntermediateField.fixingSubgroup_isOpen E_c)
  obtain ⟨M, hM_fin, hM_gal, hM_sep, hM_fix⟩ := exists_finite_galois_ker U hU_open
  haveI : FiniteDimensional F M := hM_fin
  haveI : IsGalois F M := hM_gal
  have hS_in_M : ∀ z ∈ S_coeff, z ∈ M := fun z hz =>
    mem_of_isSeparable_fixed_by_fixingSubgroup M z (hS_sep z hz) fun g hg =>
      (IntermediateField.mem_fixingSubgroup_iff E_c g).mp (hM_fix hg).2 z
        (IntermediateField.subset_adjoin F _ hz)
  have hlift_T₀ : ∀ p ∈ T₀, ∃ pM : MvPolynomial (Bool × Fin n × Fin n) M,
      MvPolynomial.map M.val.toRingHom pM = MvPolynomial.map ι_B p := fun p hp => by
    have hcm : ∀ μ : Bool × Fin n × Fin n →₀ ℕ, ι_B (p.coeff μ) ∈ M := fun μ => by
      by_cases hμ : μ ∈ p.support
      · exact hS_in_M _ (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨μ, hμ, rfl⟩⟩)
      · rw [notMem_support_iff.mp hμ, map_zero]; exact M.zero_mem
    let pM : MvPolynomial (Bool × Fin n × Fin n) M :=
      ∑ μ ∈ p.support, monomial μ ⟨ι_B (p.coeff μ), hcm μ⟩
    refine ⟨pM, ?_⟩
    ext μ; rw [coeff_map, coeff_map]; dsimp only [pM]; rw [coeff_sum]
    by_cases hμ : μ ∈ p.support
    · rw [Finset.sum_eq_single μ]
      · simp [coeff_monomial]
      · intro ν _ hne; simp [coeff_monomial, hne]
      · intro h; exact (h hμ).elim
    · rw [notMem_support_iff.mp hμ, map_zero, Finset.sum_eq_zero]
      · simp
      · intro ν hν; simp [coeff_monomial, show ν ≠ μ from fun h => hμ (h ▸ hν)]
  choose pM_of hpM_of using fun p : T₀ => hlift_T₀ p.1 p.2
  let T_M : Finset (MvPolynomial (Bool × Fin n × Fin n) M) := T₀.attach.image pM_of
  let I_M : Ideal (MvPolynomial (Bool × Fin n × Fin n) M) := Ideal.span (T_M : Set _)
  have hvanG_M : vanIdeal G = Ideal.map (MvPolynomial.map M.val.toRingHom) I_M := by
    rw [hvan_G, ← hT₀, Ideal.map_span, Ideal.map_span]
    refine congrArg Ideal.span ?_
    ext q; constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' : p ∈ T₀ := hp
      exact ⟨pM_of ⟨p, hp'⟩, Finset.mem_image.mpr ⟨⟨p, hp'⟩, Finset.mem_attach _ _, rfl⟩,
        hpM_of ⟨p, hp'⟩⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨⟨p, hp⟩, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
      exact ⟨p, hp, (hpM_of ⟨p, hp⟩).symm⟩
  -- Step 3: Descend `σ` to `ρM : (M ≃ₐ[F] M) →* Perm (Fin n)` and build the descended matrix basis `e`.
  let liftAut : (M ≃ₐ[F] M) → Γ := fun g => liftNormal_algEquiv (M.val.comp g.toAlgHom)
  have hlift_eq : ∀ (g : M ≃ₐ[F] M) (x : M), liftAut g x.1 = (g x).1 :=
    fun g x => AlgHom.liftNormal_commutes (M.val.comp g.toAlgHom) B x
  have hker_fix : ∀ g : Γ, g ∈ M.fixingSubgroup → σ g = 1 := fun g hg => (hM_fix hg).1
  let ρM : (M ≃ₐ[F] M) →* Equiv.Perm (Fin n) :=
    { toFun := fun g => σ (liftAut g)
      map_one' := by
        apply hker_fix; rw [IntermediateField.mem_fixingSubgroup_iff]
        intro x hx; exact hlift_eq 1 ⟨x, hx⟩
      map_mul' := fun g₁ g₂ => by
        rw [← map_mul]
        have hd : (liftAut g₁ * liftAut g₂)⁻¹ * liftAut (g₁ * g₂) ∈ M.fixingSubgroup := by
          rw [IntermediateField.mem_fixingSubgroup_iff]
          intro x hx
          change (liftAut g₁ * liftAut g₂)⁻¹ (liftAut (g₁ * g₂) x) = x
          rw [hlift_eq (g₁ * g₂) ⟨x, hx⟩]
          have h12 : (liftAut g₁ * liftAut g₂) x = ((g₁ * g₂) ⟨x, hx⟩).1 := by
            change liftAut g₁ (liftAut g₂ x) = (g₁ (g₂ ⟨x, hx⟩)).1
            rw [hlift_eq g₂ ⟨x, hx⟩, hlift_eq g₁ (g₂ ⟨x, hx⟩)]
          rw [← h12]; exact (liftAut g₁ * liftAut g₂).symm_apply_apply x
        have h0 := hker_fix _ hd
        rw [map_mul, map_inv, inv_mul_eq_one] at h0
        exact h0.symm }
  have hρM_of_Γ : ∀ (gB : Γ) (g : M ≃ₐ[F] M), (∀ x : M, gB x.1 = (g x).1) → σ gB = ρM g := by
    intro gB g hg
    have hd : (liftAut g)⁻¹ * gB ∈ M.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      change (liftAut g)⁻¹ (gB x) = x
      rw [hg ⟨x, hx⟩, ← hlift_eq g ⟨x, hx⟩]
      exact (liftAut g).symm_apply_apply x
    have h0 := hker_fix _ hd
    rw [map_mul, map_inv, inv_mul_eq_one] at h0
    exact h0.symm
  obtain ⟨e, he_desc, _, he_span⟩ := galois_matrix_descent_basis ρM
  obtain ⟨invE, hdual, hrecon_all⟩ := exists_dual_matrix_basis e he_span
  have hrecon : ∀ u v i j, ∑ a, invE u v a * e a i j = if u = i ∧ v = j then 1 else 0 := fun u v i j => by
    have := hrecon_all M (RingHom.id M) (Matrix.single u v 1) i j
    have h1 : ∀ a, ∑ r : Fin n, ∑ s : Fin n, invE r s a * Matrix.single u v (1 : M) r s = invE u v a := fun a => by
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]
        · simp [Matrix.single_apply]
        · intro s _ hne; simp [Matrix.single_apply, hne.symm]
        · intro h; exact (h (Finset.mem_univ v)).elim
      · intro r _ hne; exact Finset.sum_eq_zero fun s _ => by simp [Matrix.single_apply, hne.symm]
      · intro h; exact (h (Finset.mem_univ u)).elim
    simp_rw [RingHom.id_apply, h1] at this
    simpa [Matrix.single_apply] using this
  have hM_stab : ∀ (hG : Γ) (x : M), hG x.1 ∈ M := fun hG x => by
    haveI : Normal F M := hM_gal.to_normal
    have hsp : ((minpoly F x.1).map (algebraMap F M)).Splits := by
      have hmin : minpoly F x = minpoly F x.1 := by
        refine (minpoly.algHom_eq M.val M.val.injective x).symm
      rw [← hmin]; exact hM_gal.to_normal.splits x
    have hrt : Polynomial.eval₂ (algebraMap M B) (hG x.1) ((minpoly F x.1).map (algebraMap F M)) = 0 := by
      rw [Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq F M B, ← Polynomial.aeval_def]
      have := congrArg hG (minpoly.aeval F x.1)
      rwa [map_zero, ← Polynomial.aeval_algHom_apply] at this
    have hprod := hsp.eq_prod_roots
    have hmon : ((minpoly F x.1).map (algebraMap F M)).Monic :=
      (minpoly.monic (Algebra.IsIntegral.isIntegral (R := F) x.1)).map _
    rw [hmon.leadingCoeff, map_one, one_mul] at hprod
    have h0 := congrArg (Polynomial.eval₂ (algebraMap M B) (hG x.1)) hprod
    rw [hrt, Polynomial.eval₂_multiset_prod] at h0
    obtain ⟨fac, hfac, hfac0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0.symm)
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hfac
    have hyeq : hG x.1 = (y : M).1 := sub_eq_zero.mp (by simpa using hfac0)
    exact hyeq ▸ y.2
  have he_desc_B : ∀ a (gB : Γ) i j, e a (σ gB i) (σ gB j) = gB (e a i j) := by
    intro a gB i j
    let gM : M ≃ₐ[F] M :=
      { toFun := fun x => ⟨gB x.1, hM_stab gB x⟩
        invFun := fun x => ⟨gB⁻¹ x.1, hM_stab gB⁻¹ x⟩
        left_inv := fun x => Subtype.ext (gB.symm_apply_apply x.1)
        right_inv := fun x => Subtype.ext (gB.apply_symm_apply x.1)
        map_mul' := fun x y => Subtype.ext (map_mul gB x.1 y.1)
        map_add' := fun x y => Subtype.ext (map_add gB x.1 y.1)
        commutes' := fun r => Subtype.ext (gB.commutes r) }
    rw [hρM_of_Γ gB gM (fun _ => rfl)]
    exact congrArg Subtype.val (he_desc a gM i j)
  -- Step 4: Chart `I_chart := map (affineChartHom e 1) I_M` is `Gal(M/F)`-stable, descend to `B_F`.
  let I_chart : Ideal (MvPolynomial (Bool × Fin (n * n)) M) :=
    Ideal.map (affineChartHom e 1) I_M
  have hchart_gal : ∀ (g : M ≃ₐ[F] M) (q : MvPolynomial (Bool × Fin (n * n)) M),
      q ∈ I_chart → MvPolynomial.map g.toRingHom q ∈ I_chart :=
    fun g q hq => chart_gal_stable σ ρM S G hG_eq hσ_stab I_M hvanG_M liftAut hlift_eq
      (fun _ => rfl) e invE he_desc hdual hrecon g q hq
  let N_deg : ℕ := T_M.sup fun p => (affineChartHom e 1 p).totalDegree
  let S_mon : Finset ((Bool × Fin (n * n)) →₀ ℕ) :=
    (Finset.univ : Finset (Bool × Fin (n * n) → Fin (N_deg + 1))).image fun f =>
      Finsupp.equivFunOnFinite.symm fun z => (f z).val
  have hmem_Smon : ∀ μ : (Bool × Fin (n * n)) →₀ ℕ,
      (∀ z, μ z ≤ N_deg) → μ ∈ S_mon := fun μ hμ =>
    Finset.mem_image.mpr ⟨fun z => ⟨μ z, Nat.lt_succ_of_le (hμ z)⟩, Finset.mem_univ _,
      Finsupp.ext fun z => by simp⟩
  let W_d : Submodule M (MvPolynomial (Bool × Fin (n * n)) M) :=
    { carrier := {q | q ∈ I_chart ∧ q.support ⊆ S_mon}, add_mem' := fun {a b} ha hb => ⟨I_chart.add_mem ha.1 hb.1,
        (MvPolynomial.support_add).trans (Finset.union_subset ha.2 hb.2)⟩
      zero_mem' := ⟨I_chart.zero_mem, by simp⟩
      smul_mem' := fun c {a} ha => ⟨MvPolynomial.smul_eq_C_mul a c ▸ I_chart.mul_mem_left (C c) ha.1,
        fun μ hμ => ha.2 (by
          rw [smul_eq_C_mul, mem_support_iff, coeff_C_mul] at hμ
          exact mem_support_iff.mpr fun h0 => hμ (by rw [h0, mul_zero]))⟩ }
  have hW_gal : ∀ (g : M ≃ₐ[F] M) q, q ∈ W_d → MvPolynomial.map g.toRingHom q ∈ W_d := fun g q hq =>
    ⟨hchart_gal g q hq.1, fun μ hμ => hq.2 (by
      rw [mem_support_iff, coeff_map] at hμ
      exact mem_support_iff.mpr fun h0 => hμ (by rw [h0, map_zero]))⟩
  obtain ⟨B_F, hBF_mem, hBF_span⟩ := galois_poly_subspace_descent S_mon W_d (fun _ h => h.2) hW_gal
  let ι_MB : M →+* B := M.val.toRingHom
  let ι_FB : F →+* B := algebraMap F B
  let ι_ME : M →+* E := inc.comp ι_MB
  let ι_FE : F →+* E := inc.comp ι_FB
  let I_chart_B : Ideal (MvPolynomial (Bool × Fin (n * n)) B) :=
    Ideal.map (affineChartHom (fun a => (e a).map ι_MB) 1) (vanIdeal G)
  have hgen_chart : I_chart_B = Ideal.span (MvPolynomial.map ι_FB '' (B_F : Set _)) := by
    apply le_antisymm
    · dsimp only [I_chart_B]; rw [hvanG_M]
      refine Ideal.map_le_iff_le_comap.mpr (Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr ?_))
      intro p hp
      rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_comap]
      change affineChartHom (fun a => (e a).map ι_MB) 1 (MvPolynomial.map ι_MB p) ∈ _
      rw [show (1 : Matrix (Fin n) (Fin n) B) = (1 : Matrix (Fin n) (Fin n) M).map ι_MB by
            ext i j; simp [Matrix.one_apply, apply_ite ι_MB],
          ← map_affineChartHom ι_MB e 1 p]
      have hsupp : (affineChartHom e 1 p).support ⊆ S_mon := fun μ hμ => hmem_Smon μ fun z => by
        have hle1 : μ z ≤ (affineChartHom e 1 p).totalDegree := by
          by_cases hz : μ z = 0
          · simp [hz]
          · exact Finset.le_sup_of_le hμ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hz))
        exact hle1.trans (Finset.le_sup (f := fun r => (affineChartHom e 1 r).totalDegree) hp)
      have hmemW : affineChartHom e 1 p ∈ W_d := ⟨Ideal.mem_map_of_mem _ (Ideal.subset_span hp), hsupp⟩
      have hsp := hBF_span _ hmemW
      exact Submodule.span_induction
        (by rintro _ ⟨f, hf, rfl⟩
            rw [MvPolynomial.map_map, show ι_MB.comp (algebraMap F M) = ι_FB from rfl]
            exact Ideal.subset_span ⟨f, hf, rfl⟩)
        (by rw [map_zero]; exact Ideal.zero_mem _)
        (fun a b _ _ ha hb => by rw [map_add]; exact Ideal.add_mem _ ha hb)
        (fun r a _ ha => by rw [MvPolynomial.smul_eq_C_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha)
        hsp
    · refine Ideal.span_le.mpr ?_
      rintro _ ⟨f, hf, rfl⟩
      have hmem : MvPolynomial.map (algebraMap F M) f ∈ I_chart := (hBF_mem f hf).1
      have hmap : MvPolynomial.map ι_MB (MvPolynomial.map (algebraMap F M) f) ∈ I_chart_B := by
        refine Submodule.span_induction
          (by rintro _ ⟨p, hp, rfl⟩
              rw [map_affineChartHom ι_MB e 1 p,
                show (1 : Matrix (Fin n) (Fin n) M).map ι_MB = 1 by
                  ext i j; simp [Matrix.one_apply, apply_ite ι_MB]]
              exact Ideal.mem_map_of_mem _ (hvanG_M ▸ Ideal.mem_map_of_mem _ hp))
          (by rw [map_zero]; exact Ideal.zero_mem _)
          (fun a b _ _ ha hb => by rw [map_add]; exact Ideal.add_mem _ ha hb)
          (fun r a _ ha => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha)
          hmem
      rwa [MvPolynomial.map_map, show ι_MB.comp (algebraMap F M) = ι_FB from rfl] at hmap
  -- Step 5: Smooth slice of `I_chart_B` at `0`.
  let eB : Fin (n * n) → Matrix (Fin n) (Fin n) B := fun a => (e a).map ι_MB
  let invEB : Fin n → Fin n → Fin (n * n) → B := fun u v a => ι_MB (invE u v a)
  have hreconB : ∀ u v i j, ∑ a, invEB u v a * eB a i j = if u = i ∧ v = j then 1 else 0 := by
    intro u v i j
    have := congrArg ι_MB (hrecon u v i j)
    simp only [map_sum, map_mul, apply_ite ι_MB, map_one, map_zero] at this
    exact this
  have hdualB : ∀ a b, ∑ i, ∑ j, invEB i j a * eB b i j = if a = b then 1 else 0 := by
    intro a b
    have := congrArg ι_MB (hdual a b)
    simp only [map_sum, map_mul, apply_ite ι_MB, map_one, map_zero] at this
    exact this
  obtain ⟨c, piv, f_F, J₀_F, s_B, hf_mem, hf_0, hJ₀_F, hdet_F, hs_B0, hs_span⟩ :=
    rational_dense_step5 ι_FB G eB invEB hdualB hreconB B_F hgen_chart
  -- Step 6: Reindex `Bool × Fin (n * n) ≃ Fin c ⊕ Fin d` and scale `f_F` into `O[Fin c ⊕ Fin d]`.
  let S_rem : Finset (Bool × Fin (n * n)) := Finset.univ \ (Finset.univ.image piv)
  let d := S_rem.card
  let e_rem : Fin d ≃ S_rem := (Fintype.equivFinOfCardEq (Fintype.card_coe S_rem)).symm
  let e_split : Fin c ⊕ Fin d ≃ Bool × Fin (n * n) :=
    { toFun := Sum.elim piv (fun l => (e_rem l).1)
      invFun := fun z => if h : ∃ j : Fin c, piv j = z then Sum.inl (Classical.choose h)
        else Sum.inr (e_rem.symm ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hm => by
          obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hm; exact h ⟨j, hj⟩⟩⟩)
      left_inv := fun s => by
        cases s with
        | inl j =>
          have h : ∃ j' : Fin c, piv j' = piv j := ⟨j, rfl⟩
          change (if h' : ∃ j' : Fin c, piv j' = piv j then Sum.inl (Classical.choose h') else _) = Sum.inl j
          rw [dite_eq_left h]
          exact congrArg Sum.inl (piv.injective (Classical.choose_spec h))
        | inr l =>
          have h : ¬ ∃ j : Fin c, piv j = (e_rem l).1 := by
            rintro ⟨j, hj⟩
            exact (Finset.mem_sdiff.mp (e_rem l).2).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
          change (if h' : ∃ j' : Fin c, piv j' = (e_rem l).1 then _ else Sum.inr (e_rem.symm ⟨(e_rem l).1, _⟩)) = Sum.inr l
          rw [dite_eq_right h]
          exact congrArg Sum.inr (e_rem.symm_apply_apply l)
      right_inv := fun z => by
        by_cases h : ∃ j : Fin c, piv j = z
        · simp only [dite_eq_left h, Sum.elim_inl, Classical.choose_spec h]
        · simp only [dite_eq_right h, Sum.elim_inr, Equiv.apply_symm_apply] }
  let F_to_D : F →+* D :=
    { toFun := fun r => ⟨fF r, Subfield.subset_closure (subset_closure ⟨r, rfl⟩)⟩
      map_one' := Subtype.ext (map_one fF)
      map_mul' := fun a b => Subtype.ext (map_mul fF a b)
      map_zero' := Subtype.ext (map_zero fF)
      map_add' := fun a b => Subtype.ext (map_add fF a b) }
  let f_FD : Fin c → MvPolynomial (Fin c ⊕ Fin d) D := fun i =>
    MvPolynomial.rename e_split.symm (MvPolynomial.map F_to_D (f_F i))
  have hscale_O : ∀ i : Fin c, ∃ (k : ℕ) (fO : MvPolynomial (Fin c ⊕ Fin d) O),
      MvPolynomial.map O.subtype fO = C (π.val ^ k) * f_FD i := fun i =>
    scale_mvpoly_to_O OE rfl D.subtype D.subtype_injective O (fun _ hx => hx) π hπ_ne hπ_lt hval_D (f_FD i)
  choose K_i f_O hf_O using hscale_O
  exact rational_dense_step7 ι_FB inc S G P H loc hP_eq
    (fun x hxP hxloc => (hH_eq x).mpr ⟨hxP, hxloc⟩) hvan_P D O π hπ_irr hπ_ne hπ_lt hcof
    (fun r => r.2)
    (subset_closure ⟨0, ⟨fun _ _ => mem_separableClosure_iff.mp (separableClosure F B).zero_mem, fun g _ _ => by simp⟩, fun _ _ => by simp⟩)
    hloc_1 hloc_add hloc_smul
    (fun a => (e a).map ι_MB) (fun u v a => ι_MB (invE u v a))
    (fun a => subset_closure ⟨(e a).map ι_MB, ⟨fun i j => hM_sep (e a i j), he_desc_B a⟩, fun _ _ => rfl⟩)
    hdualB hreconB B_F hgen_chart
    piv e_split (fun _ => rfl) f_F J₀_F s_B hf_mem hf_0 hJ₀_F hdet_F hs_B0 hs_span
    K_i f_O F_to_D (fun _ => rfl) hf_O
end
end V4UMPA
