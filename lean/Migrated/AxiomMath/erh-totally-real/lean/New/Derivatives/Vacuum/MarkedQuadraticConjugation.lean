import Lib.Shimura.AbelianScheme.CubeDedekindUniqueness
import New.Derivatives.Vacuum.AlgebraicThetaPowers
import New.Derivatives.Vacuum.FirstMapVacuumBound
import New.Derivatives.Vacuum.MarkedThetaConjugation
import New.Derivatives.Vacuum.StageConjugateBound
import New.Derivatives.Vacuum.TaylorPoint

/-!
# Unconditional Elimination of the Quadratic Origin Basis Hypothesis in CM-Theta Conjugation

For a skew-symmetric CM integer `r : 𝓞 E` (`star r = -r`, specifically `r = P.rEInt s`) and
`b := 2 * r`, the 1-variable skew-CM Appell–Humbert identities
* `(fockForm _).pullForm (cmActionFock (b + 1)) = (fockForm _).pullForm (cmActionFock b) + fockForm _`
* `stdLattice.semichar (finiteImage ((b + 1) • l)) = stdLattice.semichar (finiteImage (b • l)) * stdLattice.semichar (finiteImage l)`
hold identically on `idealLattice E Unit`.

Using `AlgebraicThetaPowers.exists_algebraic_theta_power` on consecutive degrees `2 * d` and
`2 * d + 1` (from `HasMarkedThetaPowers`) together with Dedekind-base rigidified Picard uniqueness
(`New.Pic.eq_zero_of_pull_abelian_fibre_eq_zero` in `CubeDedekindUniqueness`), the line bundle
`Q_b := (D.line.pull ((b + 1) • 𝟙 D.group).left).mul ((D.line.pull (b • 𝟙 D.group).left).mul D.line).inv`
admits an algebraic global frame `w_b` over `Spec (𝓞 K)`.

Evaluating `w_b` along conjugate origin formal arcs for `r = P.rEInt s` (where
`∀ p q : P.Φ s, Φ p (2 * P.rEInt s) + Φ q (2 * P.rEInt s) ≠ 0` because every `(Φ p (P.rEInt s)).im > 0`)
uniquely determines ALL degree-2 coefficients of `basisTaylor i` from the algebraic doubling and
skew-CM frames alone. This eliminates the entire quadratic origin basis hypothesis `hq` (and the
existential chart `i`) from `ERH.IntrinsicWeil.HasMarkedConjugateSections` and
`rawOneSidedCMThetaConjugation_of_marked_sections`, delivering an `hq`-free
`RawOneSidedCMThetaConjugation` and eventual-stage `HasOneSidedConjugateDatum` caller.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space New.ThetaTori New.Variety
open New.PointFn ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

/-! ## §1. Exact 1-variable skew-CM Appell–Humbert identities for `b = 2 * r` (`star r = -r`) -/

section SkewCMAppellHumbert

variable {E : Type} [Field E] [CMType E] [WeilData E]

omit [WeilData E] in
/-- For any skew-adjoint CM integer `b : 𝓞 E` (`star b = -b`), the Fock Hermitian form pulled back
along `b + 1` splits additively as the pullback along `b` plus the identity Fock form. -/
theorem fockForm_cmActionFock_add_one {b : 𝓞 E} (hb : star b = -b) :
    (fockForm (InfinitePlace E × Unit)).pullForm (cmActionFock E Unit (b + 1)) =
      (fockForm (InfinitePlace E × Unit)).pullForm (cmActionFock E Unit b) +
        fockForm (InfinitePlace E × Unit) := by
  ext u v
  change ∑ p : InfinitePlace E × Unit,
      star (Φ p.1 ((b + 1 : 𝓞 E) : E) * u p) * (Φ p.1 ((b + 1 : 𝓞 E) : E) * v p) =
    (∑ p : InfinitePlace E × Unit,
      star (Φ p.1 (b : E) * u p) * (Φ p.1 (b : E) * v p)) +
      ∑ p : InfinitePlace E × Unit, star (u p) * v p
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hst : star (Φ p.1 (b : E)) = -Φ p.1 (b : E) := by
    rw [← map_star_complex, ← coe_star_ringOfIntegers, hb]
    simp
  simp only [map_add, map_one, add_mul, one_mul, star_add, star_mul', hst]
  ring

omit [WeilData E] in
/-- For any skew-adjoint CM integer `b : 𝓞 E` (`star b = -b`), `fockForm` pulled back along `b + 1`
is strictly positive (`IsPosRiemann`), since `|Φ_p(b + 1)|^2 = |Φ_p(b)|^2 + 1 ≥ 1 > 0`. -/
theorem isPosRiemann_fockForm_cmActionFock_add_one {b : 𝓞 E} (hb : star b = -b) :
    IsPosRiemann ((fockForm (InfinitePlace E × Unit)).pullForm (cmActionFock E Unit (b + 1))) := by
  rw [fockForm_cmActionFock_add_one hb]
  refine ⟨fun u hu ↦ ?_⟩
  have hpos : 0 < (fockForm (InfinitePlace E × Unit)).riemannForm u (Complex.I • u) :=
    isPosRiemann_fockForm.riemannForm_pos u hu
  have hnn : 0 ≤ RealComplexForm.riemannForm
      ((fockForm (InfinitePlace E × Unit)).pullForm (cmActionFock E Unit b))
      u (Complex.I • u) := by
    rw [riemannForm_pullForm, map_smul]
    by_cases hbu : cmActionFock E Unit b u = 0
    · simp [hbu]
    · exact (isPosRiemann_fockForm.riemannForm_pos _ hbu).le
  rw [map_add]
  change 0 < RealComplexForm.riemannForm
      ((fockForm (InfinitePlace E × Unit)).pullForm (cmActionFock E Unit b)) u (Complex.I • u) +
    (fockForm (InfinitePlace E × Unit)).riemannForm u (Complex.I • u)
  linarith

private lemma smul_mem_idealLattice (a : 𝓞 E) {l : Unit → E} (hl : l ∈ idealLattice E Unit) :
    (a : E) • l ∈ idealLattice E Unit := by
  rw [mem_idealLattice] at hl ⊢
  intro u
  rw [finiteImage_smul_apply]
  exact mul_mem (algebraMap_mem_Ô.2 a.2) (hl u)

/-- For any `r : 𝓞 E` and `l ∈ idealLattice E Unit`, multiplying by `2 * r` kills the Heisenberg
bicharacter `β ((2 * r) • l) l`, giving exact multiplicativity of `stdLattice.semichar` on
`((2 * r) + 1) • l = (2 * r) • l + l`. -/
theorem semichar_finiteImage_two_mul_add_one (r : 𝓞 E) {l : Unit → E}
    (hl : l ∈ idealLattice E Unit) :
    stdLattice.semichar (finiteImage (((2 * r + 1 : 𝓞 E) : E) • l)) =
      stdLattice.semichar (finiteImage (((2 * r : 𝓞 E) : E) • l)) *
        stdLattice.semichar (finiteImage l) := by
  let x : Unit → 𝔸f E := finiteImage (((2 * r : 𝓞 E) : E) • l)
  let y : Unit → 𝔸f E := finiteImage l
  have hy : y ∈ stdLattice E Unit := mem_idealLattice.1 hl
  have hx : x ∈ stdLattice E Unit := mem_idealLattice.1 (smul_mem_idealLattice (2 * r) hl)
  have hsum : finiteImage (((2 * r + 1 : 𝓞 E) : E) • l) = x + y := by
    funext u
    simp only [x, y, Pi.add_apply, finiteImage_smul_apply, map_add, map_one, add_mul, one_mul]
  have hβ : (stdLattice.finHeisenberg E Unit).β x y = 1 := by
    change stdLattice.selfDualAddChar E (stdLattice.half * star y ⬝ᵥ x) = 1
    apply stdLattice.selfDualAddChar_eq_one_of_mem
    have hmul : stdLattice.half * star y ⬝ᵥ x =
        algebraMap E (𝔸f E) (r : E) * (star y ⬝ᵥ y) := by
      have hx_eq : x = algebraMap E (𝔸f E) (2 : E) • (algebraMap E (𝔸f E) (r : E) • y) := by
        funext u
        simp only [x, y, Pi.smul_apply, smul_eq_mul, finiteImage_smul_apply, map_mul, map_ofNat,
          mul_assoc]
      have h2 : stdLattice.half (E := E) * algebraMap E (𝔸f E) (2 : E) = 1 := by
        have h := stdLattice.two_mul_half (E := E)
        simpa [mul_comm, map_ofNat] using h
      rw [hx_eq, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, h2,
        one_mul]
    rw [hmul]
    exact mul_mem (algebraMap_mem_Ô.2 r.2) (stdLattice.star_dotProduct_mem hy hy)
  have hfin := stdLattice.finVac_add x hy
  rw [stdLattice.finVac_of_mem hx, stdLattice.finVac_of_mem hy,
    stdLattice.finVac_of_mem (add_mem hx hy), hβ, mul_one] at hfin
  rw [hsum, ← hfin]

/-- Exact Appell–Humbert multiplier factorization for `b = 2 * r` (`star r = -r`). -/
theorem ahMultiplier_two_mul_add_one {r : 𝓞 E} (hr : star r = -r)
    {l : Unit → E} (hl : l ∈ idealLattice E Unit) (z : InfinitePlace E × Unit → ℂ) :
    ahMultiplier (((2 * r + 1 : 𝓞 E) : E) • l) (cmActionFock E Unit (2 * r + 1) z) =
      ahMultiplier (((2 * r : 𝓞 E) : E) • l) (cmActionFock E Unit (2 * r) z) *
        ahMultiplier l z := by
  have hb : star (2 * r) = -(2 * r) := by rw [star_mul', star_ofNat, hr]; ring
  have hF := fockForm_cmActionFock_add_one hb
  have hF_apply (u v : InfinitePlace E × Unit → ℂ) :
      fockForm (InfinitePlace E × Unit) (cmActionFock E Unit (2 * r + 1) u)
          (cmActionFock E Unit (2 * r + 1) v) =
        fockForm (InfinitePlace E × Unit) (cmActionFock E Unit (2 * r) u)
          (cmActionFock E Unit (2 * r) v) +
        fockForm (InfinitePlace E × Unit) u v := by
    have := congrArg (fun B : RealComplexForm (InfinitePlace E × Unit → ℂ) ↦ B u v) hF
    exact this
  have hreal (a : 𝓞 E) : realImage ((a : E) • l) = cmActionFock E Unit a (realImage l) := by
    ext p
    exact realImage_smul_apply l (a : E) p
  simp only [ahMultiplier, semichar_finiteImage_two_mul_add_one r hl, mul_inv, hreal]
  rw [hF_apply (realImage l) z, hF_apply (realImage l) (realImage l)]
  have hexp :
      Complex.exp ((fockForm _ (cmActionFock E Unit (2 * r) (realImage l))
            (cmActionFock E Unit (2 * r) z) + fockForm _ (realImage l) z) +
          (fockForm _ (cmActionFock E Unit (2 * r) (realImage l))
            (cmActionFock E Unit (2 * r) (realImage l)) +
            fockForm _ (realImage l) (realImage l)) / 2) =
        Complex.exp (fockForm _ (cmActionFock E Unit (2 * r) (realImage l))
            (cmActionFock E Unit (2 * r) z) +
          fockForm _ (cmActionFock E Unit (2 * r) (realImage l))
            (cmActionFock E Unit (2 * r) (realImage l)) / 2) *
        Complex.exp (fockForm _ (realImage l) z +
          fockForm _ (realImage l) (realImage l) / 2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- Canonical Appell–Humbert character `ψ` splits multiplicatively along `2 * r + 1` on
`realLattice E Unit`. -/
theorem canonicalMultiplier_two_mul_add_one (r : 𝓞 E) {v : InfinitePlace E × Unit → ℂ}
    (hv : v ∈ realLattice E Unit) :
    let H := fockForm (InfinitePlace E × Unit)
    let ψ := canonicalMultiplier H (cmActionFock E Unit (traceOneStarInt E))
    ψ (cmActionFock E Unit (2 * r + 1) v) =
      ψ (cmActionFock E Unit (2 * r) v) * ψ v := by
  intro H ψ
  obtain ⟨l, hl, rfl⟩ := mem_realLattice.1 hv
  have hreal (a : 𝓞 E) : cmActionFock E Unit a (realImage l) = realImage ((a : E) • l) := by
    ext p
    exact (realImage_smul_apply l (a : E) p).symm
  dsimp only [ψ, H]
  rw [hreal (2 * r + 1), hreal (2 * r),
    canonicalMultiplier_realImage (cmActionFock_traceOneStarInt E Unit),
    canonicalMultiplier_realImage (cmActionFock_traceOneStarInt E Unit),
    canonicalMultiplier_realImage (cmActionFock_traceOneStarInt E Unit),
    semichar_finiteImage_two_mul_add_one r hl, mul_inv]

end SkewCMAppellHumbert

/-! ## §2. Dedekind-base algebraic skew-CM frame over `Spec (𝓞 K)` -/

section SkewCMFrame

variable {A : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A]
  {V : Type} [FinComplexSpace V] (u : Uniformisation A V)

local notation "e" => atGeneric (O := ℂ) u.expMap

private theorem generates_of_exp' {I J : Type} {M : LineBundle A.left I}
    (s : J → M.H0 ℂ) (gen : ∀ i z, LandsIn (e z) (M.opens i) →
      ∃ j, (s j).val i (.of ℂ) (e z) ≠ 0)
    (i : I) (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ A.left)
    (ht : LandsIn t (M.opens i)) : ∃ j, (s j).val i (.of K) t ≠ 0 := by
  choose r hr using fun j ↦ ((s j).property.1.1 i).exists_ofSection
  let U := ⨆ j, A.left.basicOpen (r j)
  have inside (k : Type) [Field k] {p : Spec (CommRingCat.of k) ⟶ A.left}
      (hp : LandsIn p (M.opens i)) (j : J) :
      p (IsLocalRing.closedPoint k) ∈ A.left.basicOpen (r j) ↔ (s j).val i _ p ≠ 0 := by
    rw [← landsIn_iff_mem, landsIn_basicOpen hp, hr j _ p hp, isUnit_iff_ne_zero]
  by_contra! bad
  let S : Set A.left := (M.opens i : Set A.left) ∩ (U : Set A.left)ᶜ
  have ne : S.Nonempty := by
    refine ⟨t (IsLocalRing.closedPoint K), landsIn_iff_mem.mp ht, ?_⟩
    intro h
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp h
    exact (inside K ht j).mp hj (bad j)
  obtain ⟨x, hx⟩ := exists_point_mem A ((M.opens i).isOpen.isLocallyClosed.inter
    U.isOpen.isClosed_compl.isLocallyClosed) ne
  obtain ⟨z, rfl⟩ := u.surjective x
  have base : e z = (u.expMap z).left := congrFun (atGeneric_eq _) z
  have pt : (IsLocalRing.closedPoint ℂ) = (default : Spec (CommRingCat.of ℂ)) := Subsingleton.elim _ _
  have hi : LandsIn (e z) (M.opens i) := landsIn_iff_mem.mpr (by rw [base, pt]; exact hx.1)
  obtain ⟨j, hj⟩ := gen i z hi
  exact hx.2 (TopologicalSpace.Opens.mem_iSup.mpr ⟨j, by simpa only [base, pt] using (inside ℂ hi j).mpr hj⟩)

private theorem exists_system_of_readings' {I J : Type} [Finite J]
    {M : LineBundle A.left I} {B : RealComplexForm V} {χ : V → ℂ} {a : V → I → ℂ}
    (h : HasThetaCoords u.lattice e M B χ a) (f : V → J → ℂ)
    (nz : ∀ z, ∃ j, f z j ≠ 0) (alg : ∀ j, (fun z ↦ f z j) ∈ (thetaEval h).range) :
    ∃ L : LineBundle A.left J, L.picClass = M.picClass ∧ L.IsLinearSystem ∧
      ∀ z, L.IsHomogeneousCoords (e z) (f z) := by
  choose s hs using alg
  have read (z i j) (hi : LandsIn (e z) (M.opens i)) :=
    (thetaEval_eq_iff h (s j) _).mp (hs j) i z (((h.hasFieldCoords z i).1).mp hi).ne_zero
  have gen := generates_of_exp' u s (by
    intro i z hi
    obtain ⟨j, hj⟩ := nz z
    exact ⟨j, (read z i j hi).trans_ne (div_ne_zero hj (((h.hasFieldCoords z i).1).mp hi).ne_zero)⟩)
  obtain ⟨p, cls, hc⟩ := M.exists_picClass_eq_pull_hyperplane (𝟙 _)
    (fun j ↦ (s j).property.1) (fun i K _ t ht ↦ by simpa using gen i K t (by simpa using ht))
  refine ⟨_, cls.symm, ProjSpace.isLinearSystem_hyperplaneBundle.pull p, fun z ↦ ?_⟩
  obtain ⟨i, hi⟩ := M.exists_landsIn (e z)
  have ha := ((h.hasFieldCoords z i).1).mp hi
  have coords := (hc i _ _ hi).smul ha
  convert coords using 1
  ext j
  change f z j = a z i * (s j).val i _ (e z)
  rw [read z i j hi]
  field_simp [ha.ne_zero]

private theorem eq_of_coords_on_exp' {I : Type} [Finite I] {M N : LineBundle A.left I}
    (hM : M.IsLinearSystem) (hN : N.IsLinearSystem) {f : V → I → ℂ}
    (mc : ∀ z, M.IsHomogeneousCoords (e z) (f z))
    (nc : ∀ z, N.IsHomogeneousCoords (e z) (f z)) : M = N := by
  let S := Spec (CommRingCat.of ℂ)
  let G : Over S := Over.mk (Limits.prod.snd : Limits.prod (ProjSpace I) S ⟶ S)
  obtain ⟨m, hm, mm⟩ := hM.exists_hom_projSpace A.hom
  obtain ⟨n, hn, nn⟩ := hN.exists_hom_projSpace A.hom
  let p : A ⟶ G := Over.homMk m hm
  let q : A ⟶ G := Over.homMk n hn
  let H := (ProjSpace.hyperplaneBundle I).pull (Limits.prod.fst : G.left ⟶ ProjSpace I)
  have emb : H.IsProjEmbedding G.hom := isProjEmbedding_projSpace
  have sep := isSeparatingFamily_atGeneric_of_surjective u.surjective
  rw [atGeneric_eq] at sep
  have step (z : V) : u.expMap z ≫ p = u.expMap z ≫ q := by
    apply Over.OverMorphism.ext
    apply emb.eq_of_isHomogeneousCoords (show (u.expMap z ≫ p).left ≫ G.hom = (u.expMap z ≫ q).left ≫ G.hom by simp)
    · exact LineBundle.IsHomogeneousCoords.pull_iff.mp (mm ▸ mc z)
    · exact LineBundle.IsHomogeneousCoords.pull_iff.mp (nn ▸ nc z)
    · exact H.exists_landsIn _
  have : IsProper G.hom := emb.isProper
  have same : m = n := congrArg CommaMorphism.left (sep.hom_ext step)
  exact mm.symm.trans (same ▸ nn)

private theorem class_eq_of_complete' {I J : Type} [Finite J] {M : LineBundle A.left I}
    {N : LineBundle A.left J} {B : RealComplexForm V} {χ : V → ℂ} {a : V → I → ℂ}
    (c : HasThetaCoords u.lattice e M B χ a)
    (complete : RealComplexForm.thetaSpace (L := u.lattice) χ B ≤ (thetaEval c).range)
    (lin : N.IsLinearSystem) {f : V → J → ℂ} (coords : ∀ z, N.IsHomogeneousCoords (e z) (f z))
    (mem : ∀ j, (fun z ↦ f z j) ∈ RealComplexForm.thetaSpace (L := u.lattice) χ B) :
    N.picClass = M.picClass := by
  obtain ⟨L, cls, gen, lc⟩ := exists_system_of_readings' u c f
    (fun z ↦ (coords z).exists_ne_zero) (fun j ↦ complete (mem j))
  exact (eq_of_coords_on_exp' u lin gen coords lc) ▸ cls

/-- Shifting `HasThetaCoords` along a form with the same `riemannForm` preserves the line bundle
and Appell–Humbert character. -/
private theorem hasThetaCoords_of_riemannForm_eq {I : Type} {N : LineBundle A.left I}
    {B B' : RealComplexForm V} {χ : V → ℂ} {θ : V → I → ℂ}
    (h : HasThetaCoords u.lattice e N B χ θ)
    (hB' : IsAppellHumbert (L := u.lattice) B' χ)
    (hform : B.riemannForm = B'.riemannForm) :
    ∃ θ' : V → I → ℂ, HasThetaCoords u.lattice e N B' χ θ' := by
  refine ⟨fun z i ↦ Complex.exp ((B' z z - B z z) / 2) * θ z i,
    h.isLinearSystem, hB', fun i ↦ ?_, fun z ↦ (h.hasFieldCoords z).smul (Complex.exp_ne_zero _).isUnit⟩
  simpa using h.isAppellHumbert.exp_mul_mem_thetaSpace hB' hform (fun _ _ ↦ rfl) (h.mem_thetaSpace i)

/-- Comparing a degree-`m` `HasThetaCoords` bundle `N` (`N.picClass = m • (M.line.pull π).picClass`)
against `G.chart` on `M.line` identifies the Appell–Humbert character `χ` of `N` with `ψ ^ m` on
`u.lattice = realLattice E Unit`. -/
private theorem character_eq_canonicalMultiplier_pow
    {K E : Type} [Field K] [Field E] [CMType E] [WeilData E] {η : K →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (G : GeometricFibreChart η M E)
    {I : Type} {N : LineBundle ((Over.pullback (complexBase η)).obj M.group).left I}
    {m : ℕ} {χ : (InfinitePlace E × Unit → ℂ) → ℂ} {θ : (InfinitePlace E × Unit → ℂ) → I → ℂ}
    (hcls : N.picClass = m • (M.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app M.group).left).picClass)
    (hN : HasThetaCoords G.uniformization.lattice (atGeneric (O := ℂ) G.uniformization.expMap) N
      (m • fockForm (InfinitePlace E × Unit)) χ θ) :
    let H := fockForm (InfinitePlace E × Unit)
    let ψ := canonicalMultiplier H (cmActionFock E Unit (traceOneStarInt E))
    ∀ l ∈ G.uniformization.lattice, χ l = ψ l ^ m := by
  intro H ψ
  let Y := (Over.pullback (complexBase η)).obj M.group
  let π := ((Over.mapPullbackAdj (complexBase η)).counit.app M.group).left
  let eY := atGeneric (O := ℂ) G.uniformization.expMap
  let L_ℂ := M.line.pull π
  have hL_pow : N.picClass = (L_ℂ.pow m).picClass := by
    rw [LineBundle.picClass_pow]
    exact hcls
  obtain ⟨w, hw⟩ := LineBundle.picClass_eq_iff.mp hL_pow
  have he_π (z : InfinitePlace E × Unit → ℂ) : eY z ≫ π = G.chart.point z := by
    change (G.uniformization.expMap z).left ≫ π = (G.chart.expMap z).left
    rw [G.exp_eq]
    exact (complexPointEquiv_left (Variety.isGroupBaseChange_counit (O := ℤ) (complexBase η))
      (G.uniformization.expMap z)).symm
  have hlands_L (z) (i : M.chart) :
      LandsIn (eY z) (L_ℂ.opens i) ↔ LandsIn (G.chart.point z) (M.line.opens i) := by
    rw [LineBundle.pull_opens, landsIn_preimage, he_π]
  choose I_N hI_N using fun z : InfinitePlace E × Unit → ℂ ↦ N.exists_landsIn (eY z)
  choose I_L hI_L using fun z : InfinitePlace E × Unit → ℂ ↦ M.line.exists_landsIn (G.chart.point z)
  let f (z : InfinitePlace E × Unit → ℂ) (i : I) (j : M.chart) : ℂ :=
    θ z i * w (i, fun _ ↦ j) (.of ℂ) (eY z) / G.chart.basis z j ^ m
  let F (z : InfinitePlace E × Unit → ℂ) : ℂ := f z (I_N z) (I_L z)
  have hpair (z) (i : I) (j : M.chart) (hi : LandsIn (eY z) (N.opens i))
      (hj : LandsIn (G.chart.point z) (M.line.opens j)) :
      LandsIn (eY z) ((N.mul (L_ℂ.pow m).inv).opens (i, fun _ ↦ j)) :=
    landsIn_inf.mpr ⟨hi, (landsIn_iInf _).mpr fun _ ↦ (hlands_L z j).2 hj⟩
  have hF (z) (i : I) (j : M.chart) (hi : LandsIn (eY z) (N.opens i))
      (hj : LandsIn (G.chart.point z) (M.line.opens j)) : F z = f z i j := by
    have hp1 := hpair z (I_N z) (I_L z) (hI_N z) (hI_L z)
    have hp2 := hpair z i j hi hj
    have htr := hw.1.2 _ _ (.of ℂ) (eY z) hp1 hp2
    simp only [L_ℂ, LineBundle.mul_transition, LineBundle.inv_transition, LineBundle.pow,
      LineBundle.pi_transition, LineBundle.pull_transition, PointFn.pull, Pi.mul_apply,
      Pi.pow_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin, he_π] at htr
    have hθ1 := (hN.hasFieldCoords z (I_N z)).1.mp (hI_N z)
    have hθ_rel : θ z i = N.transition (I_N z) i (.of ℂ) (eY z) * θ z (I_N z) := by
      have h1 := (hN.hasFieldCoords z (I_N z)).2 i hθ1
      rw [Ring.inverse_eq_inv] at h1
      change N.transition (I_N z) i (.of ℂ) (eY z) = θ z i * (θ z (I_N z))⁻¹ at h1
      rw [h1, inv_mul_cancel_right₀ hθ1.ne_zero]
    have hB_rel : G.chart.basis z j * M.line.transition j (I_L z) (.of ℂ) (G.chart.point z) =
        G.chart.basis z (I_L z) := G.chart.transition z j (I_L z) hj (hI_L z)
    have hB1 : G.chart.basis z (I_L z) ≠ 0 := G.chart.nonzero z (I_L z) (hI_L z)
    have hB2 : G.chart.basis z j ≠ 0 := G.chart.nonzero z j hj
    dsimp only [F, f]
    rw [div_eq_div_iff (pow_ne_zero m hB1) (pow_ne_zero m hB2), htr, hθ_rel, ← hB_rel, mul_pow]
    ring
  have hdiff : Differentiable ℂ F := by
    intro z
    let i := I_N z
    let j := I_L z
    have hp := hpair z i j (hI_N z) (hI_L z)
    obtain ⟨_, haw⟩ := G.uniformization.holomorphicAt z (hw.1.1 (i, fun _ ↦ j)) hp
    have hnear_i := (G.uniformization.holomorphicAt z (PointFn.isRegularOn_ofSection 0) (hI_N z)).1
    have hnear_j := (G.chart.holomorphic z (PointFn.isRegularOn_ofSection 0) (hI_L z)).1
    have hθ_an : AnalyticAt ℂ (fun x ↦ θ x i) z :=
      analyticAt_of_eventually_differentiableAt (.of_forall (hN.mem_thetaSpace i).1)
    have hnum_an : AnalyticAt ℂ (fun x ↦ θ x i * w (i, fun _ ↦ j) (.of ℂ) (eY x)) z :=
      hθ_an.mul haw
    have hden_an : AnalyticAt ℂ (fun x ↦ G.chart.basis x j ^ m) z :=
      (G.chart.analytic z j (hI_L z)).pow m
    refine (hnum_an.div hden_an (pow_ne_zero m (G.chart.nonzero z j (hI_L z)))).differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [hnear_i, hnear_j] with x hxi hxj
    exact hF x i j hxi hxj
  have h_ah_ψ : IsAppellHumbert (L := G.uniformization.lattice) H ψ :=
    G.lattice_eq ▸ isAppellHumbert_realLattice (cmActionFock_traceOneStarInt E Unit)
  have h_ah_ratio : IsAppellHumbert (L := G.uniformization.lattice) 0 (fun l ↦ χ l / ψ l ^ m) := by
    refine ⟨by simp, fun l hl ↦ ?_, fun l hl k hk ↦ ?_⟩
    · rw [norm_div, norm_pow, hN.isAppellHumbert.norm_eq_one l hl, h_ah_ψ.norm_eq_one l hl,
        one_pow, div_one]
    · have h1 := hN.isAppellHumbert.semicharacter l hl k hk
      have h2 := (h_ah_ψ.nsmul m).semicharacter l hl k hk
      simp only [Pi.pow_apply] at h2
      have hψl : ψ l ≠ 0 := h_ah_ψ.ne_zero hl
      have hψk : ψ k ≠ 0 := h_ah_ψ.ne_zero hk
      rw [map_zero]
      simp only [LinearMap.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      rw [h1, h2]
      dsimp only [H]
      have hexp_ne : Complex.exp (Real.pi * Complex.I * ((m • fockForm (InfinitePlace E × Unit)).riemannForm k l : ℂ)) ≠ 0 :=
        Complex.exp_ne_zero _
      field_simp [pow_ne_zero m hψl, pow_ne_zero m hψk, hexp_ne]
  have hper (l : InfinitePlace E × Unit → ℂ) (hl : l ∈ G.uniformization.lattice)
      (z : InfinitePlace E × Unit → ℂ) : F (z + l) = (χ l / ψ l ^ m) * F z := by
    have hlat : l ∈ realLattice E Unit := G.lattice_eq ▸ hl
    obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.1 hlat
    have he_per : eY (z + realImage γ) = eY z := G.uniformization.atGeneric_add_of_mem _ hl z
    have hpt_per : G.chart.point (z + realImage γ) = G.chart.point z := by
      rw [← he_π, ← he_π, he_per]
    let i := I_N z
    let j := I_L z
    rw [hF (z + realImage γ) i j (he_per.symm ▸ hI_N z) (hpt_per.symm ▸ hI_L z), hF z i j (hI_N z) (hI_L z)]
    dsimp only [f]
    have hθ_add := (hN.mem_thetaSpace i).2 (realImage γ) hl z
    dsimp only at hθ_add
    rw [he_per, hθ_add, G.chart.automorphy γ hγ z j (hI_L z)]
    have hψ_eq : ψ (realImage γ) = (stdLattice.semichar (finiteImage γ))⁻¹ :=
      canonicalMultiplier_realImage (cmActionFock_traceOneStarInt E Unit) γ
    have hexp_pow :
        Complex.exp ((m • H) (realImage γ) z + (m • H) (realImage γ) (realImage γ) / 2) =
          Complex.exp (H (realImage γ) z + H (realImage γ) (realImage γ) / 2) ^ m := by
      rw [← Complex.exp_nat_mul]
      congr 1
      simp only [H, _root_.smul_apply, nsmul_eq_mul]
      ring
    have hψ_ne : ψ (realImage γ) ≠ 0 := h_ah_ψ.ne_zero hl
    have hexp_ne : Complex.exp (H (realImage γ) z + H (realImage γ) (realImage γ) / 2) ≠ 0 :=
      Complex.exp_ne_zero _
    have hB_ne : G.chart.basis z j ≠ 0 := G.chart.nonzero z j (hI_L z)
    rw [ahMultiplier, ← hψ_eq, mul_pow, mul_pow, hexp_pow]
    have hpow_ne1 : ψ (realImage γ) ^ m ≠ 0 := pow_ne_zero m hψ_ne
    have hpow_ne2 : Complex.exp (H (realImage γ) z + H (realImage γ) (realImage γ) / 2) ^ m ≠ 0 :=
      pow_ne_zero m hexp_ne
    have hpow_ne3 : G.chart.basis z j ^ m ≠ 0 := pow_ne_zero m hB_ne
    set E_m := Complex.exp (H (realImage γ) z + H (realImage γ) (realImage γ) / 2) ^ m
    set P_m := ψ (realImage γ) ^ m
    set B_m := G.chart.basis z j ^ m
    change χ (realImage γ) * E_m * θ z i * w (i, fun _ ↦ j) (.of ℂ) (eY z) /
        (P_m * E_m * B_m) =
      χ (realImage γ) / P_m * (θ z i * w (i, fun _ ↦ j) (.of ℂ) (eY z) / B_m)
    field_simp [hpow_ne1, hpow_ne2, hpow_ne3]
  have hmem : F ∈ RealComplexForm.thetaSpace (L := G.uniformization.lattice) (fun l ↦ χ l / ψ l ^ m) 0 :=
    ⟨hdiff, fun l hl z ↦ by simpa using hper l hl z⟩
  have hconst (z : InfinitePlace E × Unit → ℂ) : F z = F 0 := by
    simpa using h_ah_ratio.apply_smul_of_nonpos hmem z (by simp) 1
  have hF0_ne : F 0 ≠ 0 := by
    obtain ⟨i, hi⟩ := (hN.hasFieldCoords 0).exists_ne_zero
    have hiL : LandsIn (eY 0) (N.opens i) := (hN.hasFieldCoords 0 i).1.mpr hi.isUnit
    rw [hF 0 i (I_L 0) hiL (hI_L 0)]
    dsimp only [f]
    exact div_ne_zero (mul_ne_zero hi (hw.2 _ _ _ (hpair 0 i (I_L 0) hiL (hI_L 0))).ne_zero)
      (pow_ne_zero m (G.chart.nonzero 0 (I_L 0) (hI_L 0)))
  intro l hl
  have h1 := hper l hl 0
  rw [zero_add, hconst l] at h1
  have hratio : χ l / ψ l ^ m = 1 :=
    mul_right_cancel₀ hF0_ne (h1.symm.trans (one_mul (F 0)).symm)
  exact (div_eq_one_iff_eq (pow_ne_zero m (h_ah_ψ.ne_zero hl))).1 hratio

set_option maxHeartbeats 400000 in
/-- **Dedekind-base algebraic skew-CM frame over `Spec (𝓞 K)`:**
For any `PrincipalThetaModel K` with `ParallelogramLaw`, CM action `[ModuleObj (𝓞 E) D.group]`,
CM-marked `GeometricFibreChart` `G` with `HasMarkedThetaPowers`, and skew-adjoint CM integer
`r : 𝓞 E` (`star r = -r`), the 1-variable skew-CM bundle
`(D.line.pull ((2 * r + 1) • 𝟙 D.group).left).mul ((D.line.pull ((2 * r) • 𝟙 D.group).left).mul D.line).inv`
admits a global algebraic frame over `Spec (𝓞 K)`. -/
theorem exists_skewCM_frame_of_markedThetaPowers
    {K E : Type} [Field K] [NumberField K] [Field E] [CMType E] [WeilData E]
    {η : K →+* ℂ} {D : PrincipalThetaModel K}
    (par : D.line.picClass.ParallelogramLaw)
    (G : GeometricFibreChart η (D.model par) E)
    (powers : HasMarkedThetaPowers (E := E) D G.uniformization)
    [ModuleObj (𝓞 E) (D.model par).group] (hG : G.IsCMMarked)
    (r : 𝓞 E) (hr : star r = -r) :
    let b : 𝓞 E := 2 * r
    let Q := (D.line.pull ((b + 1) • 𝟙 (D.model par).group).left).mul
      ((D.line.pull (b • 𝟙 (D.model par).group).left).mul D.line).inv
    ∃ w, Q.IsFrame w := by
  intro b Q
  have hb : star b = -b := by dsimp [b]; rw [star_mul', star_ofNat, hr]; ring
  let Y : Over (Spec (CommRingCat.of ℂ)) := (Over.pullback (complexBase η)).obj (D.model par).group
  let π := ((Over.mapPullbackAdj (complexBase η)).counit.app (D.model par).group).left
  let eY := atGeneric (O := ℂ) G.uniformization.expMap
  let L_ℂ : LineBundle Y.left D.chart := D.line.pull π
  let H₀ := fockForm (InfinitePlace E × Unit)
  let ψ₀ := canonicalMultiplier H₀ (cmActionFock E Unit (traceOneStarInt E))
  have hψ₀ : IsAppellHumbert (L := G.uniformization.lattice) H₀ ψ₀ :=
    G.lattice_eq ▸ isAppellHumbert_realLattice (cmActionFock_traceOneStarInt E Unit)
  -- Step 1: Extract `N` (degree `d ≥ 1`) and `L'` (degree `d + 1`) from `powers`.
  obtain ⟨_, d, J, _, N, hN_cls, emb, upper⟩ := powers
  let baseCM := New.Variety.isGroupBaseChange_counit (complexBase η) (A := (D.model par).group) (O := 𝓞 E)
  have fibrePar : Pic.ParallelogramLaw (A := Y) L_ℂ.picClass := by
    intro T x y
    have hpoint (z : T ⟶ Y) :
        Pic.atPoint (A := Y) (T := T) L_ℂ.picClass z =
          Pic.atPoint (A := (D.model par).group) (T := (Over.map (complexBase η)).obj T) D.line.picClass
            (baseCM.pointEquiv z) := baseCM.atPoint_picClass_pull z
    simp only [hpoint, map_add, map_sub, map_zero]
    exact par (baseCM.pointEquiv x) (baseCM.pointEquiv y)
  have parN : Pic.ParallelogramLaw (A := Y) N.picClass := by
    intro T x y
    rw [hN_cls]
    have hL_eq : (D.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app D.group).left).picClass =
        L_ℂ.picClass := rfl
    rw [hL_eq]
    have hpull_smul (z : T ⟶ Y) : Pic.pull z.left (d • L_ℂ.picClass) =
        d • Pic.pull z.left L_ℂ.picClass := map_nsmul (Pic.pull z.left) d L_ℂ.picClass
    change Pic.pull (x + y).left (d • L_ℂ.picClass) + Pic.pull (x - y).left (d • L_ℂ.picClass) +
        2 • Pic.pull (0 : T ⟶ Y).left (d • L_ℂ.picClass) =
      2 • (Pic.pull x.left (d • L_ℂ.picClass) + Pic.pull y.left (d • L_ℂ.picClass))
    rw [hpull_smul (x + y), hpull_smul (x - y), hpull_smul 0, hpull_smul x, hpull_smul y]
    simpa only [Pic.atPoint, nsmul_add, smul_comm d (2 : ℕ)] using congrArg (d • ·) (fibrePar x y)
  obtain ⟨B, χ, θ, hN_raw, posB⟩ := G.uniformization.appell_humbert emb parN
  let : IsPosRiemann B := posB
  obtain ⟨J', L', θ', T, α, hL'_cls, ⟨hL'_raw⟩, hRT⟩ := upper
  have hcomp : (N.pow (d + 1)).picClass = (L'.pow d).picClass := by
    rw [LineBundle.picClass_pow, LineBundle.picClass_pow, hN_cls, hL'_cls, smul_smul, smul_smul,
      Nat.mul_comm]
  have hN_lat : HasThetaCoords (realLattice E Unit) eY N B χ θ := G.lattice_eq ▸ hN_raw
  have hper_lat := G.uniformization.atGeneric_add_of_mem
  rw [G.lattice_eq] at hper_lat
  have hforms := ((hN_lat.pow (d + 1)).riemannForm_eq_of_isFrame (hL'_raw.pow d)
    (LineBundle.picClass_eq_iff.mp hcomp).choose_spec G.uniformization.holomorphicAt hper_lat).1
  have hRB : B.riemannForm = (d • H₀).riemannForm := by
    have hm : (d + 1) • B.riemannForm = (d + 1) • (d • H₀.riemannForm) := by
      simpa only [map_nsmul, hRT, smul_smul, Nat.mul_comm d (d + 1)] using hforms
    apply LinearMap.ext₂
    intro x y
    have he := congrArg (fun R : LinearMap.BilinForm ℝ (InfinitePlace E × Unit → ℂ) ↦ R x y) hm
    simp only [LinearMap.smul_apply, nsmul_eq_mul, map_nsmul] at he ⊢
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)) he
  have hd_ne : d ≠ 0 := by
    intro hd0
    have h0 : B.riemannForm = 0 := by rw [hRB, hd0, zero_smul, map_zero]
    have hne : (fun _ : InfinitePlace E × Unit ↦ (1 : ℂ)) ≠ 0 :=
      fun h ↦ one_ne_zero (congrFun h (Classical.arbitrary _, ()))
    have hpos := posB.riemannForm_pos _ hne
    rw [h0] at hpos
    simp at hpos
  -- Step 2: Shift `N` and `L'` to exact Fock forms `d • H₀`, `(d + 1) • H₀` and identify `χ = ψ₀^d`, `α = ψ₀^(d+1)`.
  have hAH_N : IsAppellHumbert (L := G.uniformization.lattice) (d • H₀) χ :=
    ⟨fun u v ↦ (hψ₀.nsmul d).re_symm u v, hN_raw.isAppellHumbert.norm_eq_one,
      fun l hl k hk ↦ by rw [← hRB]; exact hN_raw.isAppellHumbert.semicharacter l hl k hk⟩
  obtain ⟨θ_N, hN_fock⟩ := hasThetaCoords_of_riemannForm_eq G.uniformization hN_raw hAH_N hRB
  have hχ_eq : ∀ l ∈ G.uniformization.lattice, χ l = ψ₀ l ^ d :=
    character_eq_canonicalMultiplier_pow G hN_cls hN_fock
  have hN_std : HasThetaCoords G.uniformization.lattice eY N (d • H₀) (ψ₀ ^ d) θ_N :=
    ⟨hN_fock.isLinearSystem, hψ₀.nsmul d, fun i ↦
      ⟨(hN_fock.mem_thetaSpace i).1, fun l hl z ↦ by
        simpa [Pi.pow_apply, hχ_eq l hl] using (hN_fock.mem_thetaSpace i).2 l hl z⟩,
      hN_fock.hasFieldCoords⟩
  have hL'_u : HasThetaCoords G.uniformization.lattice eY L' T α θ' := G.lattice_eq.symm ▸ hL'_raw
  have hRT' : T.riemannForm = ((d + 1) • H₀).riemannForm := by
    rw [hRT, map_nsmul]
  have hAH_L' : IsAppellHumbert (L := G.uniformization.lattice) ((d + 1) • H₀) α :=
    ⟨fun u v ↦ (hψ₀.nsmul (d + 1)).re_symm u v, hL'_u.isAppellHumbert.norm_eq_one,
      fun l hl k hk ↦ by rw [← hRT']; exact hL'_u.isAppellHumbert.semicharacter l hl k hk⟩
  obtain ⟨θ_L', hL'_fock⟩ := hasThetaCoords_of_riemannForm_eq G.uniformization hL'_u hAH_L' hRT'
  have hα_eq : ∀ l ∈ G.uniformization.lattice, α l = ψ₀ l ^ (d + 1) :=
    character_eq_canonicalMultiplier_pow G hL'_cls hL'_fock
  have hL'_std : HasThetaCoords G.uniformization.lattice eY L' ((d + 1) • H₀) (ψ₀ ^ (d + 1)) θ_L' :=
    ⟨hL'_fock.isLinearSystem, hψ₀.nsmul (d + 1), fun i ↦
      ⟨(hL'_fock.mem_thetaSpace i).1, fun l hl z ↦ by
        simpa [Pi.pow_apply, hα_eq l hl] using (hL'_fock.mem_thetaSpace i).2 l hl z⟩,
      hL'_fock.hasFieldCoords⟩
  -- Replace `L'` by a finite-cover linear system `L'_fin` in the exact same Picard class `(d + 1) • L_ℂ.picClass`.
  have hL'_par : Pic.ParallelogramLaw (A := Y) L'.picClass := by
    intro T x y
    rw [hL'_cls]
    have hL_eq : (D.line.pull ((Over.mapPullbackAdj (complexBase η)).counit.app D.group).left).picClass =
        L_ℂ.picClass := rfl
    rw [hL_eq]
    have hpull_smul (z : T ⟶ Y) : Pic.pull z.left ((d + 1) • L_ℂ.picClass) =
        (d + 1) • Pic.pull z.left L_ℂ.picClass := map_nsmul (Pic.pull z.left) (d + 1) L_ℂ.picClass
    change Pic.pull (x + y).left ((d + 1) • L_ℂ.picClass) + Pic.pull (x - y).left ((d + 1) • L_ℂ.picClass) +
        2 • Pic.pull (0 : T ⟶ Y).left ((d + 1) • L_ℂ.picClass) =
      2 • (Pic.pull x.left ((d + 1) • L_ℂ.picClass) + Pic.pull y.left ((d + 1) • L_ℂ.picClass))
    rw [hpull_smul (x + y), hpull_smul (x - y), hpull_smul 0, hpull_smul x, hpull_smul y]
    simpa only [Pic.atPoint, nsmul_add, smul_comm (d + 1) (2 : ℕ)] using
      congrArg ((d + 1) • ·) (fibrePar x y)
  let : IsPosRiemann ((d + 1) • H₀) := isPosRiemann_fockForm.nsmul (Nat.succ_ne_zero d)
  have hL'_ran : RealComplexForm.thetaSpace (L := G.uniformization.lattice) (ψ₀ ^ (d + 1)) ((d + 1) • H₀) ≤
      (thetaEval hL'_std).range :=
    thetaSpace_le_range_of_parallelogram G.uniformization hL'_std hL'_par
  let T_d1 := RealComplexForm.thetaSpace (L := G.uniformization.lattice) (ψ₀ ^ (d + 1)) ((d + 1) • H₀)
  have : Module.Finite ℂ T_d1 := (hψ₀.nsmul (d + 1)).finite_thetaSpace
  let b_d1 := Module.finBasis ℂ T_d1
  have hb_d1_nz (z : InfinitePlace E × Unit → ℂ) : ∃ i, (b_d1 i).val z ≠ 0 := by
    let : IsPosRiemann H₀ := isPosRiemann_fockForm
    obtain ⟨f, hf, hfz⟩ := hψ₀.exists_mem_thetaSpace_nsmul_apply_ne_zero z (d + 1) (by omega)
    by_contra! hzero
    let p : T_d1 := ⟨f, hf⟩
    have heq := congrArg (fun t : T_d1 ↦ t.val z) (b_d1.sum_repr p)
    apply hfz
    change (∑ i, (b_d1.repr p i) • b_d1 i).val z = f z at heq
    rw [Submodule.coe_sum, Finset.sum_apply] at heq
    simpa only [SetLike.val_smul, Pi.smul_apply, hzero, smul_zero, Finset.sum_const_zero] using heq.symm
  obtain ⟨L'_fin, hL'_fin_cls, hL'_fin_lin, hL'_fin_coords⟩ :=
    exists_system_of_readings' G.uniformization hL'_std (fun z i ↦ (b_d1 i).val z) hb_d1_nz
      (fun i ↦ hL'_ran (b_d1 i).property)
  have hL'_fin_std : HasThetaCoords G.uniformization.lattice eY L'_fin ((d + 1) • H₀) (ψ₀ ^ (d + 1))
      (fun z i ↦ (b_d1 i).val z) :=
    ⟨hL'_fin_lin, hψ₀.nsmul (d + 1), fun i ↦ (b_d1 i).property, hL'_fin_coords⟩
  have hL'_fin_cls' : L'_fin.picClass = (d + 1) • L_ℂ.picClass := hL'_fin_cls.trans hL'_cls
  -- Step 3: Lift the CM action to `Y` and prove `(M_m.pull [b + 1]).picClass = ((M_m.pull [b]).mul M_m).picClass`
  -- for any finite-cover `HasThetaCoords` bundle `M_m` of degree `m ≥ 2`.
  have hcm_Y (a : 𝓞 E) (z : InfinitePlace E × Unit → ℂ) :
      G.uniformization.expMap (cmActionFock E Unit a z) = a • G.uniformization.expMap z := by
    apply baseCM.pointEquiv.injective
    have hsm : baseCM.pointEquiv (a • G.uniformization.expMap z) =
        a • baseCM.pointEquiv (G.uniformization.expMap z) := map_smul baseCM.pointEquiv a _
    rw [hsm]
    exact hG a z
  have hcm_eY (a : 𝓞 E) (z : InfinitePlace E × Unit → ℂ) :
      eY (cmActionFock E Unit a z) = eY z ≫ (a • 𝟙 Y).left := by
    change (G.uniformization.expMap (cmActionFock E Unit a z)).left =
      (G.uniformization.expMap z ≫ (a • 𝟙 Y)).left
    have h1 : G.uniformization.expMap z ≫ (a • 𝟙 Y) = a • G.uniformization.expMap z := by
      rw [ModuleObj.comp_smul, Category.comp_id]
    rw [h1, hcm_Y a z]
  have hcm_lat (a : 𝓞 E) (l : InfinitePlace E × Unit → ℂ) (hl : l ∈ G.uniformization.lattice) :
      cmActionFock E Unit a l ∈ G.uniformization.lattice := by
    rw [G.lattice_eq] at hl ⊢
    obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.1 hl
    have hreal : cmActionFock E Unit a (realImage γ) = realImage ((a : E) • γ) := by
      ext p; exact (realImage_smul_apply γ (a : E) p).symm
    rw [hreal]
    exact mem_realLattice.2 ⟨(a : E) • γ, smul_mem_idealLattice a hγ, rfl⟩
  let H_t := H₀.pullForm (cmActionFock E Unit (b + 1))
  let ψ_t := ψ₀ ∘ cmActionFock E Unit (b + 1)
  have h_target : IsAppellHumbert (L := G.uniformization.lattice) H_t ψ_t :=
    ⟨fun u v ↦ hψ₀.re_symm _ _, fun l hl ↦ hψ₀.norm_eq_one _ (hcm_lat (b + 1) l hl),
      fun l hl k hk ↦ by
        change ψ₀ (cmActionFock E Unit (b + 1) (l + k)) =
          ψ₀ (cmActionFock E Unit (b + 1) l) * ψ₀ (cmActionFock E Unit (b + 1) k) *
            Complex.exp (Real.pi * Complex.I * (H₀.riemannForm (cmActionFock E Unit (b + 1) k)
              (cmActionFock E Unit (b + 1) l) : ℂ))
        rw [map_add]
        exact hψ₀.semicharacter _ (hcm_lat (b + 1) l hl) _ (hcm_lat (b + 1) k hk)⟩
  let : IsPosRiemann H_t := isPosRiemann_fockForm_cmActionFock_add_one hb
  have hstep {I_m : Type} [Finite I_m] {M_m : LineBundle Y.left I_m}
      {θ_m : (InfinitePlace E × Unit → ℂ) → I_m → ℂ} {m : ℕ} (hm : 1 < m)
      (hM : HasThetaCoords G.uniformization.lattice eY M_m (m • H₀) (ψ₀ ^ m) θ_m) :
      (M_m.pull ((b + 1) • 𝟙 Y).left).picClass =
        ((M_m.pull (b • 𝟙 Y).left).mul M_m).picClass := by
    obtain ⟨_, _, C_m, _, hC_m, hC_ran⟩ :=
      exists_algebraic_theta_power G.uniformization hN_raw parN h_target m hm
    have hP1 := hM.pull (cmActionFock E Unit (b + 1)) (hcm_eY (b + 1)) (hcm_lat (b + 1))
    have hP2 := (hM.pull (cmActionFock E Unit b) (hcm_eY b) (hcm_lat b)).mul hM
    have hform1 : (m • H₀).pullForm (cmActionFock E Unit (b + 1)) = m • H_t := by
      ext u v
      simp [H_t, pullForm_apply_apply]
    have hform2 : (m • H₀).pullForm (cmActionFock E Unit b) + m • H₀ = m • H_t := by
      ext u v
      have h := congrArg (fun F : RealComplexForm (InfinitePlace E × Unit → ℂ) ↦ F u v)
        (fockForm_cmActionFock_add_one hb)
      simp only [_root_.add_apply, pullForm_apply_apply, _root_.smul_apply,
        nsmul_eq_mul, H_t] at h ⊢
      rw [h]
      ring
    have hcls1 : (M_m.pull ((b + 1) • 𝟙 Y).left).picClass = C_m.picClass := by
      refine class_eq_of_complete' G.uniformization hC_m hC_ran hP1.isLinearSystem
        hP1.hasFieldCoords fun i ↦ ?_
      have hmem := hP1.mem_thetaSpace i
      refine ⟨hmem.1, fun l hl z ↦ ?_⟩
      have h2 := hmem.2 l hl z
      rw [hform1] at h2
      exact h2
    have hcls2 : ((M_m.pull (b • 𝟙 Y).left).mul M_m).picClass = C_m.picClass := by
      refine class_eq_of_complete' G.uniformization hC_m hC_ran hP2.isLinearSystem
        hP2.hasFieldCoords fun i ↦ ?_
      have hmem := hP2.mem_thetaSpace i
      refine ⟨hmem.1, fun l hl z ↦ ?_⟩
      have hmul_ψ : ψ₀ (cmActionFock E Unit b l) ^ m * ψ₀ l ^ m = ψ_t l ^ m := by
        rw [← mul_pow]
        exact congrArg (· ^ m)
          (canonicalMultiplier_two_mul_add_one r (G.lattice_eq ▸ hl)).symm
      have h2 := hmem.2 l hl z
      rw [hform2] at h2
      rw [Pi.pow_apply, ← hmul_ψ]
      exact h2
    exact hcls1.trans hcls2.symm
  -- Step 4: Apply `hstep` to `N.pow 2` (degree `2 * d`) and `N.mul L'_fin` (degree `2 * d + 1`),
  -- then subtract to get the degree-1 identity on `L_ℂ`.
  let N_Y : LineBundle Y.left J := N
  have hN_cls' : N_Y.picClass = d • L_ℂ.picClass := hN_cls
  have hpull_cls {I_m : Type} (M_m : LineBundle Y.left I_m) (f : Y.left ⟶ Y.left) :
      (M_m.pull f).picClass = Pic.pull f M_m.picClass := (Pic.pull_picClass M_m f).symm
  have h2d_eq : (2 * d) • ((L_ℂ.pull ((b + 1) • 𝟙 Y).left).picClass -
      ((L_ℂ.pull (b • 𝟙 Y).left).picClass + L_ℂ.picClass)) = 0 := by
    have hpow := hN_std.pow 2
    have hf2 : (2 : ℕ) • (d • H₀) = (2 * d) • H₀ := by rw [smul_smul]
    have hψ2 : (ψ₀ ^ d) ^ 2 = ψ₀ ^ (2 * d) := by rw [← pow_mul, Nat.mul_comm d 2]
    have hA1 : HasThetaCoords G.uniformization.lattice eY (N_Y.pow 2) ((2 * d) • H₀) (ψ₀ ^ (2 * d))
        (fun z i ↦ ∏ k : Fin 2, θ_N z (i k)) :=
      ⟨hpow.isLinearSystem, hf2 ▸ hψ2 ▸ hpow.isAppellHumbert,
        fun i ↦ hf2 ▸ hψ2 ▸ hpow.mem_thetaSpace i, hpow.hasFieldCoords⟩
    have h1 := hstep (by omega : 1 < 2 * d) hA1
    have h1_lhs : ((N_Y.pow 2).pull ((b + 1) • 𝟙 Y).left).picClass =
        (2 * d) • (L_ℂ.pull ((b + 1) • 𝟙 Y).left).picClass := by
      rw [hpull_cls (N_Y.pow 2), hpull_cls L_ℂ, LineBundle.picClass_pow, hN_cls', smul_smul,
        map_nsmul]
    have h1_rhs : (((N_Y.pow 2).pull (b • 𝟙 Y).left).mul (N_Y.pow 2)).picClass =
        (2 * d) • ((L_ℂ.pull (b • 𝟙 Y).left).picClass + L_ℂ.picClass) := by
      rw [LineBundle.picClass_mul, hpull_cls (N_Y.pow 2), hpull_cls L_ℂ, LineBundle.picClass_pow,
        hN_cls', smul_smul, map_nsmul, smul_add]
    rw [h1_lhs, h1_rhs] at h1
    rw [smul_sub, sub_eq_zero]
    exact h1
  have h2d1_eq : (2 * d + 1) • ((L_ℂ.pull ((b + 1) • 𝟙 Y).left).picClass -
      ((L_ℂ.pull (b • 𝟙 Y).left).picClass + L_ℂ.picClass)) = 0 := by
    have hmul := hN_std.mul hL'_fin_std
    have hf : d • H₀ + (d + 1) • H₀ = (2 * d + 1) • H₀ := by rw [← add_smul]; congr 1; omega
    have hψf : ψ₀ ^ d * ψ₀ ^ (d + 1) = ψ₀ ^ (2 * d + 1) := by rw [← pow_add]; congr 1; omega
    have hA2 : HasThetaCoords G.uniformization.lattice eY (N_Y.mul L'_fin) ((2 * d + 1) • H₀)
        (ψ₀ ^ (2 * d + 1)) (fun z p ↦ θ_N z p.1 * (b_d1 p.2).val z) :=
      ⟨hmul.isLinearSystem, hf ▸ hψf ▸ hmul.isAppellHumbert,
        fun i ↦ hf ▸ hψf ▸ hmul.mem_thetaSpace i, hmul.hasFieldCoords⟩
    have h2 := hstep (by omega : 1 < 2 * d + 1) hA2
    have h2_lhs : ((N_Y.mul L'_fin).pull ((b + 1) • 𝟙 Y).left).picClass =
        (2 * d + 1) • (L_ℂ.pull ((b + 1) • 𝟙 Y).left).picClass := by
      rw [hpull_cls (N_Y.mul L'_fin), hpull_cls L_ℂ, LineBundle.picClass_mul, hN_cls', hL'_fin_cls',
        ← add_smul, show d + (d + 1) = 2 * d + 1 by omega, map_nsmul]
    have h2_rhs : (((N_Y.mul L'_fin).pull (b • 𝟙 Y).left).mul (N_Y.mul L'_fin)).picClass =
        (2 * d + 1) • ((L_ℂ.pull (b • 𝟙 Y).left).picClass + L_ℂ.picClass) := by
      rw [LineBundle.picClass_mul, hpull_cls (N_Y.mul L'_fin), hpull_cls L_ℂ, LineBundle.picClass_mul,
        hN_cls', hL'_fin_cls', ← add_smul, show d + (d + 1) = 2 * d + 1 by omega, map_nsmul,
        smul_add]
    rw [h2_lhs, h2_rhs] at h2
    rw [smul_sub, sub_eq_zero]
    exact h2
  have hfib_zero : (L_ℂ.pull ((b + 1) • 𝟙 Y).left).picClass -
      ((L_ℂ.pull (b • 𝟙 Y).left).picClass + L_ℂ.picClass) = 0 := by
    have hsub := congrArg₂ (· - ·) h2d1_eq h2d_eq
    rw [add_smul, one_smul, add_sub_cancel_left, sub_zero] at hsub
    exact hsub
  -- Step 5: Descend from the complex fibre `Y` to `Spec (𝓞 K)` via `CubeDedekindUniqueness`.
  let : ModuleObj (𝓞 E) D.group := ‹ModuleObj (𝓞 E) (D.model par).group›
  have hQ_pic_expand : Q.picClass =
      D.line.picClass.pull ((b + 1) • 𝟙 D.group).left +
        -(D.line.picClass.pull (b • 𝟙 D.group).left + D.line.picClass) := by
    change (D.line.pull ((b + 1) • 𝟙 D.group).left).picClass +
        -((D.line.pull (b • 𝟙 D.group).left).picClass + D.line.picClass) = _
    simp only [Pic.pull_picClass]
  have hQ_zero : Q.picClass.pull (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶ D.group).left = 0 := by
    have h0_line : D.line.picClass.pull (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶ D.group).left = 0 := by
      rw [Pic.pull_picClass]
      change (D.line.pull (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶ D.group).left).picClass =
        (LineBundle.one : LineBundle _ Unit).picClass
      rw [LineBundle.picClass_eq_iff]
      refine ⟨fun p ↦ D.rigidification p.1, ⟨fun p ↦ (D.rigidified.1.1 p.1).mono (by simp),
        fun p q R x hp hq ↦ ?_⟩, fun p R x hp ↦ D.rigidified.2 p.1 R x (by simpa using hp)⟩
      simpa using D.rigidified.1.2 p.1 q.1 R x (by simpa using hp) (by simpa using hq)
    have hcomp_zero (a : 𝓞 E) :
        (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶ D.group).left ≫ (a • 𝟙 D.group).left =
          (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶ D.group).left := by
      change (0 ≫ (a • 𝟙 D.group)).left = _
      simp
    rw [hQ_pic_expand, map_add, map_neg, map_add, ← Pic.pull_comp, ← Pic.pull_comp,
      hcomp_zero, hcomp_zero, h0_line]
    simp
  have hQ_fib : Q.picClass.pull ((Over.mapPullbackAdj (complexBase η)).counit.app D.group).left = 0 := by
    let πD : Y.left ⟶ D.group.left := ((Over.mapPullbackAdj (complexBase η)).counit.app (D.model par).group).left
    have hcomm (a : 𝓞 E) : πD ≫ (a • 𝟙 D.group).left = (a • 𝟙 Y).left ≫ πD := by
      change ((Over.mapPullbackAdj (complexBase η)).counit.app (D.model par).group ≫ (a • 𝟙 (D.model par).group)).left =
        ((Over.map (complexBase η)).map (a • 𝟙 Y) ≫ (Over.mapPullbackAdj (complexBase η)).counit.app (D.model par).group).left
      have h1 := baseCM.pointEquiv.map_smul a (𝟙 Y)
      have h2 : baseCM.pointEquiv (𝟙 Y) = (Over.mapPullbackAdj (complexBase η)).counit.app (D.model par).group := by
        change (Over.map (complexBase η)).map (𝟙 Y) ≫ _ = _
        simp
      have h3 : baseCM.pointEquiv (a • 𝟙 Y) =
          (Over.map (complexBase η)).map (a • 𝟙 Y) ≫
            (Over.mapPullbackAdj (complexBase η)).counit.app (D.model par).group := rfl
      rw [h3, h2] at h1
      rw [h1, ModuleObj.comp_smul]
      simp
    change Q.picClass.pull πD = 0
    rw [hQ_pic_expand, map_add, map_neg, map_add, ← Pic.pull_comp, ← Pic.pull_comp, hcomm, hcomm]
    have h0 : (Pic.pull πD) D.line.picClass = L_ℂ.picClass := Pic.pull_picClass D.line πD
    have h1 (a : 𝓞 E) : (Pic.pull ((a • 𝟙 Y).left ≫ πD)) D.line.picClass =
        (Pic.pull (a • 𝟙 Y).left) L_ℂ.picClass := by
      rw [Pic.pull_comp, h0]
    rw [h1 (b + 1), h1 b, h0]
    have hfib' : (Pic.pull ((b + 1) • 𝟙 Y).left) L_ℂ.picClass +
        -((Pic.pull (b • 𝟙 Y).left) L_ℂ.picClass + L_ℂ.picClass) = 0 := by
      simpa only [Pic.pull_picClass, sub_eq_add_neg] using hfib_zero
    exact hfib'
  have hj_inj : Function.Injective (η.comp (algebraMap (𝓞 K) K)) :=
    η.injective.comp (IsFractionRing.injective (𝓞 K) K)
  have hQ_pic : Q.picClass = 0 :=
    New.Pic.eq_zero_of_pull_abelian_fibre_eq_zero (η.comp (algebraMap (𝓞 K) K)) hj_inj D.group
      (IsPullback.of_hasPullback D.group.hom (complexBase η)) hQ_zero hQ_fib
  exact LineBundle.exists_isFrame_of_picClass_eq_zero hQ_pic

end SkewCMFrame

/-! ## §3. Power-series skew-CM identity and automatic conjugation of degree-1 and degree-2 origin basis coefficients -/

section QuadraticCoefficientConjugation

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
  {ι : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}

local notation "V₁" => InfinitePlace E × Unit → ℂ

private theorem point_cmAction [ModuleObj (𝓞 E) M.group] (C : SignedCharts ι M E)
    (hC : ∀ (a : 𝓞 E) z, C.expMap (cmActionFock E Unit a z) = a • C.expMap z)
    (a : 𝓞 E) (z : V₁) :
    C.point (cmActionFock E Unit a z) = C.point z ≫ (a • 𝟙 M.group).left := by
  change (C.expMap (cmActionFock E Unit a z)).left = (C.expMap z ≫ (a • 𝟙 M.group)).left
  rw [hC a z, ModuleObj.comp_smul, Category.comp_id]

private theorem skewCM_lands [ModuleObj (𝓞 E) M.group] (C : SignedCharts ι M E)
    (hC : ∀ (a : 𝓞 E) z, C.expMap (cmActionFock E Unit a z) = a • C.expMap z)
    (b : 𝓞 E) {z : V₁} {i j k : M.chart}
    (hi : LandsIn (C.point (cmActionFock E Unit (b + 1) z)) (M.line.opens i))
    (hj : LandsIn (C.point (cmActionFock E Unit b z)) (M.line.opens j))
    (hk : LandsIn (C.point z) (M.line.opens k)) :
    LandsIn (C.point z)
      (((M.line.pull ((b + 1) • 𝟙 M.group).left).mul
        ((M.line.pull (b • 𝟙 M.group).left).mul M.line).inv).opens (i, (j, k))) := by
  refine landsIn_inf.mpr ⟨landsIn_preimage.mpr ?_, landsIn_inf.mpr ⟨landsIn_preimage.mpr ?_, hk⟩⟩
  · rwa [← point_cmAction C hC (b + 1) z]
  · rwa [← point_cmAction C hC b z]

/-- Global constancy of the skew-CM frame ratio on any CM-marked `SignedCharts`:
`C.basis (cmActionFock (2 * r + 1) z) i * w (i, (j, k)) (C.point z) = c * C.basis (cmActionFock (2 * r) z) j * C.basis z k`. -/
theorem SignedCharts.skewCM_basis_eq [ModuleObj (𝓞 E) M.group] (C : SignedCharts ι M E)
    (hC : ∀ (a : 𝓞 E) z, C.expMap (cmActionFock E Unit a z) = a • C.expMap z)
    {r : 𝓞 E} (hr : star r = -r)
    {w : M.chart × M.chart × M.chart → PointFn M.X}
    (hw : ((M.line.pull ((2 * r + 1) • 𝟙 M.group).left).mul
      ((M.line.pull ((2 * r) • 𝟙 M.group).left).mul M.line).inv).IsFrame w) :
    ∃ c : ℂ, ∀ (z : V₁) i j k,
      LandsIn (C.point (cmActionFock E Unit (2 * r + 1) z)) (M.line.opens i) →
      LandsIn (C.point (cmActionFock E Unit (2 * r) z)) (M.line.opens j) →
      LandsIn (C.point z) (M.line.opens k) →
      C.basis (cmActionFock E Unit (2 * r + 1) z) i * w (i, (j, k)) (.of ℂ) (C.point z) =
        c * (C.basis (cmActionFock E Unit (2 * r) z) j * C.basis z k) := by
  let b : 𝓞 E := 2 * r
  choose J hJ using fun z : V₁ ↦ M.line.exists_landsIn (C.point z)
  let f (z : V₁) (i j k : M.chart) : ℂ :=
    C.basis (cmActionFock E Unit (b + 1) z) i * w (i, (j, k)) (.of ℂ) (C.point z) /
      (C.basis (cmActionFock E Unit b z) j * C.basis z k)
  let G (z : V₁) : ℂ := f z (J (cmActionFock E Unit (b + 1) z)) (J (cmActionFock E Unit b z)) (J z)
  have hG (z : V₁) (i j k : M.chart)
      (hi : LandsIn (C.point (cmActionFock E Unit (b + 1) z)) (M.line.opens i))
      (hj : LandsIn (C.point (cmActionFock E Unit b z)) (M.line.opens j))
      (hk : LandsIn (C.point z) (M.line.opens k)) : G z = f z i j k := by
    have hp1 := skewCM_lands C hC b (hJ (cmActionFock E Unit (b + 1) z))
      (hJ (cmActionFock E Unit b z)) (hJ z)
    have hp2 := skewCM_lands C hC b hi hj hk
    have htr := hw.1.2 _ _ (.of ℂ) (C.point z) hp1 hp2
    simp only [LineBundle.mul_transition, LineBundle.inv_transition, LineBundle.pull_transition,
      PointFn.pull, Pi.mul_apply, ← point_cmAction C hC] at htr
    have hti := C.transition (cmActionFock E Unit (b + 1) z) _ i (hJ _) hi
    have htj := C.transition (cmActionFock E Unit b z) j _ hj (hJ _)
    have htk := C.transition z k _ hk (hJ _)
    have hden1 : C.basis (cmActionFock E Unit b z) (J (cmActionFock E Unit b z)) * C.basis z (J z) ≠ 0 :=
      mul_ne_zero (C.nonzero _ _ (hJ _)) (C.nonzero _ _ (hJ _))
    have hden2 : C.basis (cmActionFock E Unit b z) j * C.basis z k ≠ 0 :=
      mul_ne_zero (C.nonzero _ _ hj) (C.nonzero _ _ hk)
    dsimp only [G, f]
    rw [div_eq_div_iff hden1 hden2, htr, ← hti, ← htj, ← htk]
    ring
  have hdiff : Differentiable ℂ G := by
    intro z
    let i := J (cmActionFock E Unit (b + 1) z)
    let j := J (cmActionFock E Unit b z)
    let k := J z
    have hp := skewCM_lands C hC b (hJ (cmActionFock E Unit (b + 1) z))
      (hJ (cmActionFock E Unit b z)) (hJ z)
    obtain ⟨hnear_w, haw⟩ := C.holomorphic z (hw.1.1 (i, (j, k))) hp
    have hcm_an (a : 𝓞 E) : AnalyticAt ℂ (cmActionFock E Unit a) z :=
      (cmActionFock E Unit a).analyticAt z
    have hbi : AnalyticAt ℂ (fun x ↦ C.basis (cmActionFock E Unit (b + 1) x) i) z :=
      (C.analytic _ i (hJ _)).comp (hcm_an (b + 1))
    have hbj : AnalyticAt ℂ (fun x ↦ C.basis (cmActionFock E Unit b x) j) z :=
      (C.analytic _ j (hJ _)).comp (hcm_an b)
    have hbk : AnalyticAt ℂ (fun x ↦ C.basis x k) z := C.analytic z k (hJ z)
    have hden_ne : C.basis (cmActionFock E Unit b z) j * C.basis z k ≠ 0 :=
      mul_ne_zero (C.nonzero _ _ (hJ _)) (C.nonzero _ _ (hJ _))
    refine ((hbi.mul haw).div (hbj.mul hbk) hden_ne).differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [hnear_w] with x hx
    obtain ⟨hxi, hxj⟩ := landsIn_inf.mp hx
    obtain ⟨hxj', hxk'⟩ := landsIn_inf.mp hxj
    exact hG x i j k (point_cmAction C hC (b + 1) x ▸ landsIn_preimage.mp hxi)
      (point_cmAction C hC b x ▸ landsIn_preimage.mp hxj') hxk'
  have hper (l : Unit → E) (hl : l ∈ idealLattice E Unit) (z : V₁) : G (z + realImage l) = G z := by
    let i := J (cmActionFock E Unit (b + 1) z)
    let j := J (cmActionFock E Unit b z)
    let k := J z
    have hpt (a : 𝓞 E) : C.point (cmActionFock E Unit a (z + realImage l)) =
        C.point (cmActionFock E Unit a z) := by
      have hreal : cmActionFock E Unit a (realImage l) = realImage ((a : E) • l) := by
        ext p; exact (realImage_smul_apply l (a : E) p).symm
      rw [map_add (cmActionFock E Unit a), hreal]
      change (C.expMap (cmActionFock E Unit a z + realImage ((a : E) • l))).left = _
      rw [map_add, C.period _ (smul_mem_idealLattice a hl), add_zero]
    have hpt0 : C.point (z + realImage l) = C.point z := by
      change (C.expMap (z + realImage l)).left = _
      rw [map_add, C.period l hl, add_zero]
    have hi' : LandsIn (C.point (cmActionFock E Unit (b + 1) (z + realImage l))) (M.line.opens i) :=
      (hpt (b + 1)).symm ▸ hJ _
    have hj' : LandsIn (C.point (cmActionFock E Unit b (z + realImage l))) (M.line.opens j) :=
      (hpt b).symm ▸ hJ _
    have hk' : LandsIn (C.point (z + realImage l)) (M.line.opens k) := hpt0.symm ▸ hJ _
    rw [hG _ i j k hi' hj' hk', hG z i j k (hJ _) (hJ _) (hJ _)]
    dsimp only [f]
    have hreal (a : 𝓞 E) : cmActionFock E Unit a (realImage l) = realImage ((a : E) • l) := by
      ext p; exact (realImage_smul_apply l (a : E) p).symm
    rw [hpt0, map_add (cmActionFock E Unit (b + 1)), map_add (cmActionFock E Unit b),
      hreal (b + 1), hreal b,
      C.automorphy _ (smul_mem_idealLattice (b + 1) hl) _ i (hJ _),
      C.automorphy _ (smul_mem_idealLattice b hl) _ j (hJ _),
      C.automorphy l hl z k (hJ _), ahMultiplier_two_mul_add_one hr hl z]
    have hne1 : ahMultiplier (((2 * r : 𝓞 E) : E) • l) (cmActionFock E Unit (2 * r) z) ≠ 0 :=
      mul_ne_zero (inv_ne_zero (semichar_ne_zero _)) (Complex.exp_ne_zero _)
    have hne2 : ahMultiplier l z ≠ 0 :=
      mul_ne_zero (inv_ne_zero (semichar_ne_zero _)) (Complex.exp_ne_zero _)
    have hden_ne : C.basis (cmActionFock E Unit b z) j * C.basis z k ≠ 0 :=
      mul_ne_zero (C.nonzero _ _ (hJ _)) (C.nonzero _ _ (hJ _))
    dsimp only [b]
    field_simp [hne1, hne2, hden_ne]
  have hmem : G ∈ RealComplexForm.thetaSpace (L := realLattice E Unit) 1 0 := by
    refine ⟨hdiff, fun l hl z ↦ ?_⟩
    obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.mp hl
    simpa using hper γ hγ z
  have hdata : IsAppellHumbert (L := realLattice E Unit) 0 1 := by simp [isAppellHumbert_iff]
  refine ⟨G 0, fun z i j k hi hj hk ↦ ?_⟩
  have hconst : G z = G 0 := by simpa using hdata.apply_smul_of_nonpos hmem z (by simp) 1
  exact (div_eq_iff (mul_ne_zero (C.nonzero _ _ hj) (C.nonzero _ _ hk))).mp
    ((hG z i j k hi hj hk).symm.trans hconst)

/-- Exact normalized `PowerSeries` equation for the skew-CM frame along any analytic origin arc. -/
theorem SignedCharts.basisTaylor_skewCM_frame [ModuleObj (𝓞 E) M.group] (C : SignedCharts ι M E)
    (hC : ∀ (a : 𝓞 E) z, C.expMap (cmActionFock E Unit a z) = a • C.expMap z)
    {r : 𝓞 E} (hr : star r = -r)
    {w : M.chart × M.chart × M.chart → PointFn M.X}
    (hw : ((M.line.pull ((2 * r + 1) • 𝟙 M.group).left).mul
      ((M.line.pull ((2 * r) • 𝟙 M.group).left).mul M.line).inv).IsFrame w)
    {i : M.chart} (hi : LandsIn (C.point 0) (M.line.opens i))
    {v : ℂ → V₁} (hv : AnalyticAt ℂ v 0) (hv0 : v 0 = 0)
    {t : Spec (CommRingCat.of (PowerSeries ℂ)) ⟶ M.X}
    (ht : IsTaylorArc (fun x ↦ C.point (v x)) t) :
    C.basisTaylor i (fun x ↦ cmActionFock E Unit (2 * r + 1) (v x)) *
      (PowerSeries.C (w (i, (i, i)) (.of ℂ) (C.point 0))⁻¹ * w (i, (i, i)) (.of _) t) =
      C.basisTaylor i (fun x ↦ cmActionFock E Unit (2 * r) (v x)) * C.basisTaylor i v := by
  let b : 𝓞 E := 2 * r
  obtain ⟨c, hc⟩ := C.skewCM_basis_eq hC hr hw
  have hi0 : LandsIn (C.point (v 0)) (M.line.opens i) := by simpa [hv0] using hi
  have hp0 : LandsIn (C.point 0)
      (((M.line.pull ((b + 1) • 𝟙 M.group).left).mul
        ((M.line.pull (b • 𝟙 M.group).left).mul M.line).inv).opens (i, (i, i))) :=
    skewCM_lands C hC b (by simpa using hi) (by simpa using hi) hi
  have hpv0 : LandsIn (C.point (v 0))
      (((M.line.pull ((b + 1) • 𝟙 M.group).left).mul
        ((M.line.pull (b • 𝟙 M.group).left).mul M.line).inv).opens (i, (i, i))) := by
    simpa [hv0] using hp0
  have hwt := (ht _ (w (i, (i, i))) (hw.1.1 (i, (i, i))) hpv0).2
  have hc0 := hc 0 i i i (by simpa using hi) (by simpa using hi) hi
  simp only [map_zero] at hc0
  have hB0_ne : C.basis 0 i ≠ 0 := C.nonzero 0 i hi
  have hw0_ne : w (i, (i, i)) (.of ℂ) (C.point 0) ≠ 0 := (hw.2 (i, (i, i)) _ _ hp0).ne_zero
  have hcm_an (a : 𝓞 E) : AnalyticAt ℂ (fun x ↦ C.basis (cmActionFock E Unit a (v x)) i / C.basis 0 i) 0 := by
    have h1 : AnalyticAt ℂ (fun x ↦ cmActionFock E Unit a (v x)) 0 :=
      (cmActionFock E Unit a).analyticAt 0 |>.comp_of_eq hv hv0
    have h2 : cmActionFock E Unit a (v 0) = 0 := by rw [hv0, map_zero]
    exact ((C.analytic 0 i hi).comp_of_eq h1 h2).div_const
  have hv_an : AnalyticAt ℂ (fun x ↦ C.basis (v x) i / C.basis 0 i) 0 :=
    ((C.analytic 0 i hi).comp_of_eq hv hv0).div_const
  have hw_hol := (C.holomorphic 0 (hw.1.1 (i, (i, i))) hp0)
  have hw_an : AnalyticAt ℂ (fun x ↦ w (i, (i, i)) (.of ℂ) (C.point (v x))) 0 :=
    hw_hol.2.comp_of_eq hv hv0
  have hnear_w : ∀ᶠ x in _root_.nhds (0 : ℂ),
      LandsIn (C.point (v x))
        (((M.line.pull ((b + 1) • 𝟙 M.group).left).mul
          ((M.line.pull (b • 𝟙 M.group).left).mul M.line).inv).opens (i, (i, i))) :=
    hv.continuousAt.tendsto.eventually (by rw [hv0]; exact hw_hol.1)
  have hprod_an : AnalyticAt ℂ (fun x ↦ (w (i, (i, i)) (.of ℂ) (C.point 0))⁻¹ * w (i, (i, i)) (.of ℂ) (C.point (v x))) 0 :=
    analyticAt_const.mul hw_an
  rw [SignedCharts.basisTaylor, SignedCharts.basisTaylor, SignedCharts.basisTaylor, hwt,
    ← taylorAtZero_const, ← taylorAtZero_mul analyticAt_const hw_an,
    ← taylorAtZero_mul (hcm_an (b + 1)) hprod_an,
    ← taylorAtZero_mul (hcm_an b) hv_an]
  apply New.MarkedFrame.taylorAtZero_eq_of_germ
  filter_upwards [hnear_w] with x hx
  obtain ⟨hxi, hxj⟩ := landsIn_inf.mp hx
  obtain ⟨hxj', hxk'⟩ := landsIn_inf.mp hxj
  have hcx := hc (v x) i i i (point_cmAction C hC (b + 1) (v x) ▸ landsIn_preimage.mp hxi)
    (point_cmAction C hC b (v x) ▸ landsIn_preimage.mp hxj') hxk'
  have hc_val : c = w (i, (i, i)) (.of ℂ) (C.point 0) / C.basis 0 i := by
    apply mul_right_cancel₀ (mul_ne_zero hB0_ne hB0_ne)
    rw [← hc0]
    field_simp [hB0_ne]
  rw [hc_val] at hcx
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hB0_ne hB0_ne) hw0_ne)
  calc
    C.basis (cmActionFock E Unit (b + 1) (v x)) i / C.basis 0 i *
        ((w (i, (i, i)) (.of ℂ) (C.point 0))⁻¹ * w (i, (i, i)) (.of ℂ) (C.point (v x))) *
        (C.basis 0 i * C.basis 0 i * w (i, (i, i)) (.of ℂ) (C.point 0))
      = C.basis 0 i * (C.basis (cmActionFock E Unit (b + 1) (v x)) i *
          w (i, (i, i)) (.of ℂ) (C.point (v x))) := by
        field_simp [hB0_ne, hw0_ne]
    _ = C.basis 0 i * (w (i, (i, i)) (.of ℂ) (C.point 0) / C.basis 0 i *
          (C.basis (cmActionFock E Unit b (v x)) i * C.basis (v x) i)) := by rw [hcx]
    _ = C.basis (cmActionFock E Unit b (v x)) i / C.basis 0 i *
          (C.basis (v x) i / C.basis 0 i) *
          (C.basis 0 i * C.basis 0 i * w (i, (i, i)) (.of ℂ) (C.point 0)) := by
        field_simp [hB0_ne, hw0_ne]

private theorem mapDomain_const_unit {X : Type} [Fintype X] (d : X →₀ ℕ) :
    Finsupp.mapDomain (fun _ : X ↦ ()) d () = ∑ x : X, d x := by
  induction d using Finsupp.induction with
  | zero => simp
  | single_add x k f _ _ ih =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_same, ih]
    simp [Finset.sum_add_distrib, Finsupp.single_apply]

private theorem coeff_one_alongLine {X : Type} [Fintype X] [DecidableEq X]
    (v : X → ℂ) (R : MvPowerSeries X ℂ) :
    PowerSeries.coeff 1 (New.MarkedFrame.alongLine v R) =
      ∑ x : X, MvPowerSeries.coeff (Finsupp.single x 1) R * v x := by
  change MvPowerSeries.coeff (Finsupp.single () 1)
      (MvPowerSeries.rename (fun _ : X ↦ ()) (MvPowerSeries.rescale v R)) = _
  rw [MvPowerSeries.coeff_rename]
  refine (Finset.sum_congr (s₂ := Finset.univ.image (fun x : X ↦ Finsupp.single x 1)) ?_
    fun _ _ ↦ rfl).trans ?_
  · ext d
    simp only [Set.Finite.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hd
      have hsum : ∑ x₀ : X, d x₀ = 1 := by
        have h1 := congrArg (fun f : Unit →₀ ℕ ↦ f ()) hd
        rw [mapDomain_const_unit, Finsupp.single_eq_same] at h1
        exact h1
      obtain ⟨x₀, -, hx⟩ : ∃ x₀ ∈ (Finset.univ : Finset X), d x₀ ≠ 0 := by
        by_contra! h0
        have := Finset.sum_eq_zero h0
        omega
      refine ⟨x₀, ?_⟩
      ext y
      by_cases hy : y = x₀
      · subst hy
        have hle : d y ≤ ∑ z : X, d z :=
          Finset.single_le_sum (fun z _ ↦ Nat.zero_le _) (Finset.mem_univ y)
        simp only [Finsupp.single_eq_same]
        omega
      · have hle : d x₀ + d y ≤ ∑ z : X, d z := by
          calc d x₀ + d y = ∑ z ∈ ({x₀, y} : Finset X), d z := by
                rw [Finset.sum_pair (Ne.symm hy)]
            _ ≤ ∑ z : X, d z :=
                Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
        rw [Finsupp.single_eq_of_ne hy]
        omega
    · rintro ⟨x₀, rfl⟩
      exact Finsupp.mapDomain_single
  · rw [Finset.sum_image (fun x₀ _ y _ h ↦ by
      have := congrArg (fun f : X →₀ ℕ ↦ f x₀) h
      by_contra hne
      simp [hne] at this)]
    refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
    rw [MvPowerSeries.coeff_rescale, Finsupp.prod_single_index (h := fun s m ↦ v s ^ m) (pow_zero _),
      pow_one, mul_comm]

private theorem coeff_two_alongLine {X : Type} [Fintype X] [DecidableEq X]
    (v : X → ℂ) (R : MvPowerSeries X ℂ) :
    2 * PowerSeries.coeff 2 (New.MarkedFrame.alongLine v R) =
      ∑ x : X, ∑ y : X,
        (if x = y then 2 * MvPowerSeries.coeff (Finsupp.single x 2) R * v x ^ 2
          else MvPowerSeries.coeff (Finsupp.single x 1 + Finsupp.single y 1) R * (v x * v y)) := by
  let g : (X →₀ ℕ) → ℂ := fun d ↦ MvPowerSeries.coeff d (MvPowerSeries.rescale v R)
  let S : Finset (X →₀ ℕ) :=
    (Finset.univ.image (fun x : X ↦ Finsupp.single x 2)) ∪
      (Finset.univ.image (fun p : X × X ↦ Finsupp.single p.1 1 + Finsupp.single p.2 1))
  have hmem_S (d : X →₀ ℕ) (hd : Finsupp.mapDomain (fun _ : X ↦ ()) d = Finsupp.single () 2) :
      d ∈ S := by
    have hsum : ∑ x : X, d x = 2 := by
      have h1 := congrArg (fun f : Unit →₀ ℕ ↦ f ()) hd
      rw [mapDomain_const_unit, Finsupp.single_eq_same] at h1
      exact h1
    by_cases h2 : ∃ x : X, d x = 2
    · obtain ⟨x, hx⟩ := h2
      refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨x, Finset.mem_univ _, ?_⟩)
      ext y
      by_cases hy : y = x
      · subst hy; simp [hx]
      · have hle : d x + d y ≤ ∑ z : X, d z := by
          calc d x + d y = ∑ z ∈ ({x, y} : Finset X), d z := by
                rw [Finset.sum_pair (Ne.symm hy)]
            _ ≤ ∑ z : X, d z := Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
        rw [Finsupp.single_eq_of_ne hy]
        omega
    · push Not at h2
      have hle1 (x : X) : d x ≤ 1 := by
        have hle : d x ≤ ∑ z : X, d z := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
        have hne := h2 x
        omega
      obtain ⟨x, -, hx⟩ : ∃ x ∈ (Finset.univ : Finset X), d x ≠ 0 := by
        by_contra! h0
        have := Finset.sum_eq_zero h0
        omega
      have hx1 : d x = 1 := by have := hle1 x; omega
      obtain ⟨y, hy_mem, hy⟩ : ∃ y ∈ Finset.univ.erase x, d y ≠ 0 := by
        by_contra! h0
        have hsum' : ∑ z : X, d z = d x := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), Finset.sum_eq_zero h0, add_zero]
        omega
      have hy_ne : y ≠ x := (Finset.mem_erase.1 hy_mem).1
      have hy1 : d y = 1 := by have := hle1 y; omega
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(x, y), Finset.mem_univ _, ?_⟩)
      ext z
      by_cases hzx : z = x
      · subst hzx; simp [Finsupp.single_eq_of_ne hy_ne.symm, hx1]
      · by_cases hzy : z = y
        · subst hzy; simp [Finsupp.single_eq_of_ne hzx, hy1]
        · have hle : d x + d y + d z ≤ ∑ w : X, d w := by
            have h3 : ({x, y, z} : Finset X).sum d = d x + d y + d z := by
              rw [Finset.sum_insert (by simp [hy_ne.symm, Ne.symm hzx]),
                Finset.sum_pair (Ne.symm hzy)]
              ring
            rw [← h3]
            exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
          have hdz : d z = 0 := by omega
          simp [Finsupp.single_eq_of_ne hzx, Finsupp.single_eq_of_ne hzy, hdz]
  have hS_valid (d : X →₀ ℕ) (hd : d ∈ S) :
      Finsupp.mapDomain (fun _ : X ↦ ()) d = Finsupp.single () 2 := by
    rcases Finset.mem_union.1 hd with h | h
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h
      rw [Finsupp.mapDomain_single]
    · obtain ⟨⟨x, y⟩, -, rfl⟩ := Finset.mem_image.1 h
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
        ← Finsupp.single_add]
  have hcoeff : PowerSeries.coeff 2 (New.MarkedFrame.alongLine v R) = ∑ d ∈ S, g d := by
    change MvPowerSeries.coeff (Finsupp.single () 2)
        (MvPowerSeries.rename (fun _ : X ↦ ()) (MvPowerSeries.rescale v R)) = _
    rw [MvPowerSeries.coeff_rename]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [Set.Finite.mem_toFinset]
    exact ⟨hmem_S d, hS_valid d⟩
  have hg_diag (x : X) : g (Finsupp.single x 2) = MvPowerSeries.coeff (Finsupp.single x 2) R * v x ^ 2 := by
    dsimp only [g]
    rw [MvPowerSeries.coeff_rescale, Finsupp.prod_single_index (h := fun s m ↦ v s ^ m) (pow_zero _),
      mul_comm]
  have hg_off (x y : X) (hxy : x ≠ y) :
      g (Finsupp.single x 1 + Finsupp.single y 1) =
        MvPowerSeries.coeff (Finsupp.single x 1 + Finsupp.single y 1) R * (v x * v y) := by
    have hdisj : Disjoint (Finsupp.single x 1).support (Finsupp.single y 1).support := by
      simp [hxy]
    dsimp only [g]
    rw [MvPowerSeries.coeff_rescale, Finsupp.prod_add_index_of_disjoint hdisj,
      Finsupp.prod_single_index (h := fun s m ↦ v s ^ m) (pow_zero _),
      Finsupp.prod_single_index (h := fun s m ↦ v s ^ m) (pow_zero _),
      pow_one, pow_one, mul_comm]
  rw [hcoeff, Finset.mul_sum]
  have h_eq :
      ∑ x : X, ∑ y : X,
          (if x = y then 2 * MvPowerSeries.coeff (Finsupp.single x 2) R * v x ^ 2
            else MvPowerSeries.coeff (Finsupp.single x 1 + Finsupp.single y 1) R * (v x * v y)) =
        ∑ p : X × X,
          (if p.1 = p.2 then 2 * g (Finsupp.single p.1 2)
            else g (Finsupp.single p.1 1 + Finsupp.single p.2 1)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with hxy
    · rw [hg_diag]; ring
    · rw [hg_off x y hxy]
  rw [h_eq]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (X × X))) (t := S)
    (g := fun p : X × X ↦ Finsupp.single p.1 1 + Finsupp.single p.2 1)
    (f := fun p : X × X ↦ if p.1 = p.2 then 2 * g (Finsupp.single p.1 2)
      else g (Finsupp.single p.1 1 + Finsupp.single p.2 1))
    (fun p _ ↦ Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, Finset.mem_univ _, rfl⟩))
  rw [← hfib]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  by_cases h2 : ∃ x : X, d = Finsupp.single x 2
  · obtain ⟨x, rfl⟩ := h2
    have hfilt : (Finset.univ.filter fun p : X × X ↦
        Finsupp.single p.1 1 + Finsupp.single p.2 1 = Finsupp.single x 2) = {(x, x)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro h
        have ha : a = x := by
          by_contra hne
          have h1 := congrArg (fun f : X →₀ ℕ ↦ f a) h
          simp [Finsupp.single_apply, hne] at h1
        have hb : b = x := by
          by_contra hne
          have h1 := congrArg (fun f : X →₀ ℕ ↦ f b) h
          simp [Finsupp.single_apply, hne] at h1
        exact ⟨ha, hb⟩
      · rintro ⟨rfl, rfl⟩
        rw [← Finsupp.single_add]
    rw [hfilt, Finset.sum_singleton]
    simp
  · push Not at h2
    have hmem2 : d ∈ Finset.univ.image (fun p : X × X ↦ Finsupp.single p.1 1 + Finsupp.single p.2 1) := by
      rcases Finset.mem_union.1 hd with h | h
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h
        exact absurd rfl (h2 x)
      · exact h
    obtain ⟨⟨x, y⟩, -, rfl⟩ := Finset.mem_image.1 hmem2
    have hxy : x ≠ y := by
      rintro rfl
      exact h2 x (Finsupp.single_add x 1 1).symm
    have hfilt : (Finset.univ.filter fun p : X × X ↦
        Finsupp.single p.1 1 + Finsupp.single p.2 1 = Finsupp.single x 1 + Finsupp.single y 1) =
        {(x, y), (y, x)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro h
        have hmem_a : a = x ∨ a = y := by
          by_contra hne
          push Not at hne
          have h1 := congrArg (fun f : X →₀ ℕ ↦ f a) h
          simp [Finsupp.single_apply, hne.1, hne.2] at h1
        have hmem_b : b = x ∨ b = y := by
          by_contra hne
          push Not at hne
          have h1 := congrArg (fun f : X →₀ ℕ ↦ f b) h
          simp [Finsupp.single_apply, hne.1, hne.2] at h1
        have hab : a ≠ b := by
          rintro rfl
          have h1 := congrArg (fun f : X →₀ ℕ ↦ f a) h
          rcases hmem_a with rfl | rfl
          · simp [hxy] at h1
          · simp [hxy.symm] at h1
        rcases hmem_a with rfl | rfl <;> rcases hmem_b with rfl | rfl
        · exact absurd rfl hab
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hab
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rfl
        · exact add_comm _ _
    have hpair_ne : (x, y) ≠ (y, x) := fun h ↦ hxy (congrArg Prod.fst h)
    rw [hfilt, Finset.sum_pair hpair_ne]
    simp only [hxy, hxy.symm, ↓reduceIte, add_comm (Finsupp.single y 1)]
    ring

private theorem coeff_one_alongLine_single {X : Type} [Fintype X] [DecidableEq X]
    (p : X) (u : X → ℂ) (R : MvPowerSeries X ℂ) :
    PowerSeries.coeff 1 (New.MarkedFrame.alongLine (u * Pi.single p 1) R) =
      MvPowerSeries.coeff (Finsupp.single p 1) R * u p := by
  rw [coeff_one_alongLine, Finset.sum_eq_single p]
  · simp
  · intro x _ hx; simp [hx]
  · intro hp; exact absurd (Finset.mem_univ p) hp

private theorem coeff_two_alongLine_single {X : Type} [Fintype X] [DecidableEq X]
    (p : X) (u : X → ℂ) (R : MvPowerSeries X ℂ) :
    PowerSeries.coeff 2 (New.MarkedFrame.alongLine (u * Pi.single p 1) R) =
      MvPowerSeries.coeff (Finsupp.single p 2) R * u p ^ 2 := by
  let v : X → ℂ := u * Pi.single p 1
  have hv (x : X) : v x = if x = p then u p else 0 := by
    by_cases hx : x = p
    · subst hx; simp [v]
    · simp [v, hx]
  have h := coeff_two_alongLine v R
  have hsum : (∑ x : X, ∑ y : X,
      if x = y then 2 * MvPowerSeries.coeff (Finsupp.single x 2) R * v x ^ 2
      else MvPowerSeries.coeff (Finsupp.single x 1 + Finsupp.single y 1) R * (v x * v y)) =
      2 * (MvPowerSeries.coeff (Finsupp.single p 2) R * u p ^ 2) := by
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single p]
      · simp [hv]; ring
      · intro y _ hy; simp [hv y, hy, Ne.symm hy]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      split_ifs <;> simp [hv x, hx]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  rw [hsum] at h
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h

private theorem coeff_one_alongLine_pair {X : Type} [Fintype X] [DecidableEq X]
    {p q : X} (hpq : p ≠ q) (u : X → ℂ) (R : MvPowerSeries X ℂ) :
    PowerSeries.coeff 1 (New.MarkedFrame.alongLine (u * (Pi.single p 1 + Pi.single q 1)) R) =
      MvPowerSeries.coeff (Finsupp.single p 1) R * u p +
        MvPowerSeries.coeff (Finsupp.single q 1) R * u q := by
  rw [coeff_one_alongLine, ← Finset.sum_subset (Finset.subset_univ {p, q}), Finset.sum_pair hpq]
  · simp [hpq, hpq.symm]
  · intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [hx.1, hx.2]

private theorem coeff_two_alongLine_pair {X : Type} [Fintype X] [DecidableEq X]
    {p q : X} (hpq : p ≠ q) (u : X → ℂ) (R : MvPowerSeries X ℂ) :
    PowerSeries.coeff 2 (New.MarkedFrame.alongLine (u * (Pi.single p 1 + Pi.single q 1)) R) =
      MvPowerSeries.coeff (Finsupp.single p 2) R * u p ^ 2 +
        MvPowerSeries.coeff (Finsupp.single q 2) R * u q ^ 2 +
        MvPowerSeries.coeff (Finsupp.single p 1 + Finsupp.single q 1) R * (u p * u q) := by
  let v : X → ℂ := u * (Pi.single p 1 + Pi.single q 1)
  have hv (x : X) : v x = if x = p then u p else if x = q then u q else 0 := by
    simp only [v, Pi.mul_apply, Pi.add_apply]
    split_ifs with h1 h2
    · subst h1; simp [hpq]
    · subst h2; simp [hpq.symm]
    · simp [h1, h2]
  have h := coeff_two_alongLine v R
  have hsum : (∑ x : X, ∑ y : X,
      if x = y then 2 * MvPowerSeries.coeff (Finsupp.single x 2) R * v x ^ 2
      else MvPowerSeries.coeff (Finsupp.single x 1 + Finsupp.single y 1) R * (v x * v y)) =
      2 * (MvPowerSeries.coeff (Finsupp.single p 2) R * u p ^ 2 +
        MvPowerSeries.coeff (Finsupp.single q 2) R * u q ^ 2 +
        MvPowerSeries.coeff (Finsupp.single p 1 + Finsupp.single q 1) R * (u p * u q)) := by
    have houter : ∀ x ∈ (Finset.univ : Finset X), x ∉ ({p, q} : Finset X) →
        (∑ y : X, if x = y then 2 * MvPowerSeries.coeff (Finsupp.single x 2) R * v x ^ 2
          else MvPowerSeries.coeff (Finsupp.single x 1 + Finsupp.single y 1) R * (v x * v y)) = 0 := by
      intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      split_ifs <;> simp [hv x, hx.1, hx.2]
    rw [← Finset.sum_subset (Finset.subset_univ {p, q}) houter, Finset.sum_pair hpq]
    have hinner (x : X) :
        (∑ y : X, if x = y then 2 * MvPowerSeries.coeff (Finsupp.single x 2) R * v x ^ 2
          else MvPowerSeries.coeff (Finsupp.single x 1 + Finsupp.single y 1) R * (v x * v y)) =
        (if x = p then 2 * MvPowerSeries.coeff (Finsupp.single x 2) R * v x ^ 2
          else MvPowerSeries.coeff (Finsupp.single x 1 + Finsupp.single p 1) R * (v x * v p)) +
        (if x = q then 2 * MvPowerSeries.coeff (Finsupp.single x 2) R * v x ^ 2
          else MvPowerSeries.coeff (Finsupp.single x 1 + Finsupp.single q 1) R * (v x * v q)) := by
      rw [← Finset.sum_subset (Finset.subset_univ {p, q}), Finset.sum_pair hpq]
      intro y _ hy
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      split_ifs with hxy
      · subst hxy; simp [hv x, hy.1, hy.2]
      · simp [hv y, hy.1, hy.2]
    rw [hinner p, hinner q]
    simp only [↓reduceIte, hpq, hpq.symm, hv p, hv q, add_comm (Finsupp.single q 1)]
    ring
  rw [hsum] at h
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h

private theorem coeff_one_mul (f g : PowerSeries ℂ) :
    PowerSeries.coeff 1 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 1 g + PowerSeries.coeff 1 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]

private theorem coeff_two_mul (f g : PowerSeries ℂ) :
    PowerSeries.coeff 2 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 2 g +
      PowerSeries.coeff 1 f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 2 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  ring

private theorem signedCharts_point_zero' {L F : Type} [Field L] [Field F] [CMType F] [WeilData F]
    {σ : L →+* ℂ} {N : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}
    (C : SignedCharts σ N F) : C.point 0 = complexBase σ ≫ N.origin := by
  let π : Over.mk (complexBase σ) ⟶ Over.mk (𝟙 _) := Over.homMk (complexBase σ)
  have h : π ≫ (0 : Over.mk (𝟙 _) ⟶ N.group) = 0 := by simp
  change (C.expMap 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ N.group)).left
  rw [map_zero, h]

/-- Degree-1 conjugation of `basisTaylor` from `N = 2` doubling (`2^1 - 4 = -2 ≠ 0`), requiring NO
quadratic hypothesis. -/
theorem SignedCharts.coeff_one_basisTaylor_eq
    {E' : Type} [Field E'] [CMType E'] [WeilData E']
    (C : SignedCharts ι M E) (τ : ℂ →+* ℂ) (C' : SignedCharts (τ.comp ι) M E')
    {i : M.chart} (hi : LandsIn (C.point 0) (M.line.opens i))
    {w : ℂ → V₁} {v : ℂ → (InfinitePlace E' × Unit → ℂ)}
    (hw : AnalyticAt ℂ w 0) (hv : AnalyticAt ℂ v 0) (hw0 : w 0 = 0) (hv0 : v 0 = 0)
    (hw₂ : ∀ z, w (2 * z) = 2 • w z) (hv₂ : ∀ z, v (2 * z) = 2 • v z)
    {t : Spec (CommRingCat.of (PowerSeries ℂ)) ⟶ M.X}
    (ht : IsTaylorArc (fun x ↦ C.point (w x)) t)
    (ht' : IsTaylorArc (fun x ↦ C'.point (v x)) (specMap (PowerSeries.map τ) ≫ t)) :
    τ (PowerSeries.coeff 1 (C.basisTaylor i w)) = PowerSeries.coeff 1 (C'.basisTaylor i v) := by
  let F := PowerSeries.map τ
  let W := M.frame 2 (fun _ ↦ i, i)
  have origin : specMap τ ≫ C.point 0 = C'.point 0 := by
    have base : specMap τ ≫ complexBase ι = complexBase (τ.comp ι) := (Spec.map_comp _ _).symm
    rw [signedCharts_point_zero' C, signedCharts_point_zero' C', ← Category.assoc, base]
  have hi' : LandsIn (C'.point 0) (M.line.opens i) := origin ▸ hi.comp _
  have hj := C.frame_lands (N := 2) hi (by simpa only [nsmul_zero] using hi)
  have rW := (M.cubical 2).1.1 (fun _ ↦ i, i)
  have htW := (ht _ W rW (by simpa only [hw0] using hj)).1
  have hT : W _ (specMap F ≫ t) = F (W _ t) := rW (CommRingCat.ofHom F) t htW
  have hZ : W _ (C'.point 0) = τ (W _ (C.point 0)) := origin ▸ rW (CommRingCat.ofHom τ) _ hj
  have hdoub₁ : PowerSeries.rescale 2 (C.basisTaylor i w) = C.basisTaylor i w ^ 4 *
      (PowerSeries.C (W _ (C.point 0))⁻¹ * W _ t) := by
    rw [← C.basisTaylor_double i hi hw hw0 ht, SignedCharts.basisTaylor, SignedCharts.basisTaylor,
      ← taylorAtZero_comp_mul]
    simp only [hw₂]
  have hdoub₂ : PowerSeries.rescale 2 (C'.basisTaylor i v) = C'.basisTaylor i v ^ 4 *
      (PowerSeries.C (W _ (C'.point 0))⁻¹ * W _ (specMap F ≫ t)) := by
    rw [← C'.basisTaylor_double i hi' hv hv0 ht', SignedCharts.basisTaylor, SignedCharts.basisTaylor,
      ← taylorAtZero_comp_mul]
    simp only [hv₂]
  let f₁ := F (C.basisTaylor i w)
  let f₂ := C'.basisTaylor i v
  let H := PowerSeries.C (τ (W _ (C.point 0)))⁻¹ * F (W _ t)
  have hf₁0 : PowerSeries.constantCoeff f₁ = 1 := by
    change τ (PowerSeries.constantCoeff (C.basisTaylor i w)) = 1
    simp [SignedCharts.basisTaylor, constantCoeff_taylorAtZero, hw0, C.nonzero _ _ hi]
  have hf₂0 : PowerSeries.constantCoeff f₂ = 1 := by
    simp [f₂, SignedCharts.basisTaylor, constantCoeff_taylorAtZero, hv0, C'.nonzero _ _ hi']
  have hH0 : PowerSeries.constantCoeff H = 1 := by
    have ct : PowerSeries.constantCoeff (W _ t) = W _ (C.point 0) := by
      rw [(ht _ W rW (by simpa only [hw0] using hj)).2, constantCoeff_taylorAtZero]
      exact congrArg (fun z ↦ W _ (C.point z)) hw0
    have nz := (map_ne_zero τ).2 (((M.cubical 2).2 _ _ _ hj).ne_zero)
    rw [map_mul, PowerSeries.constantCoeff_C]
    change _ * τ (PowerSeries.constantCoeff (W _ t)) = 1
    rw [ct, inv_mul_cancel₀ nz]
  have heq₁ : PowerSeries.rescale 2 f₁ = f₁ ^ 4 * H := by
    have h1 := congrArg F hdoub₁
    have hres : F (PowerSeries.rescale 2 (C.basisTaylor i w)) = PowerSeries.rescale 2 f₁ := by
      ext n
      simp only [F, f₁, PowerSeries.coeff_map, PowerSeries.coeff_rescale, map_mul, map_pow,
        map_ofNat]
    rw [hres, map_mul, map_pow, map_mul, PowerSeries.map_C, map_inv₀] at h1
    exact h1
  have heq₂ : PowerSeries.rescale 2 f₂ = f₂ ^ 4 * H := by
    simpa only [f₂, H, hT, hZ] using hdoub₂
  have hc_pow4 (f : PowerSeries ℂ) (hf0 : PowerSeries.constantCoeff f = 1) :
      PowerSeries.coeff 1 (f ^ 4) = 4 * PowerSeries.coeff 1 f := by
    have hf0' : PowerSeries.coeff 0 f = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hf0
    have h2 : f ^ 4 = (f * f) * (f * f) := by ring
    have hsq0 : PowerSeries.coeff 0 (f * f) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hf0, one_mul]
    rw [h2, coeff_one_mul, coeff_one_mul, hsq0, hf0']
    ring
  have hc_mul1 (f : PowerSeries ℂ) (hf0 : PowerSeries.constantCoeff f = 1) :
      PowerSeries.coeff 1 (f ^ 4 * H) = 4 * PowerSeries.coeff 1 f + PowerSeries.coeff 1 H := by
    have h0 : PowerSeries.coeff 0 (f ^ 4) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hf0, one_pow]
    have hH0' : PowerSeries.coeff 0 H = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hH0
    rw [coeff_one_mul, h0, hH0', hc_pow4 f hf0]
    ring
  have h1 := congrArg (PowerSeries.coeff 1) heq₁
  have h2 := congrArg (PowerSeries.coeff 1) heq₂
  rw [PowerSeries.coeff_rescale, hc_mul1 f₁ hf₁0] at h1
  rw [PowerSeries.coeff_rescale, hc_mul1 f₂ hf₂0] at h2
  have hdiff : (2 : ℂ) * PowerSeries.coeff 1 f₁ - 4 * PowerSeries.coeff 1 f₁ =
      (2 : ℂ) * PowerSeries.coeff 1 f₂ - 4 * PowerSeries.coeff 1 f₂ := by
    linear_combination h1 - h2
  change PowerSeries.coeff 1 f₁ = PowerSeries.coeff 1 f₂
  linear_combination -(1 / 2 : ℂ) * hdiff

set_option maxHeartbeats 400000 in
/-- **Automatic conjugation of ALL degree-2 origin basis coefficients from ONE algebraic skew-CM
frame `w` over `Spec (𝓞 K)`:**
Given `r : 𝓞 E` with `star r = -r` and `∀ p q, Φ p (r : E) + Φ q (r : E) ≠ 0`, plus a global
frame `w` of `(M.line.pull ((2 * r + 1) • 𝟙 M.group).left).mul ((M.line.pull ((2 * r) • 𝟙 M.group).left).mul M.line).inv`,
EVERY natural tangent ray `jetRay s n` satisfies
`σ (PowerSeries.coeff 2 (C.basisTaylor i (jetRay s n))) = PowerSeries.coeff 2 (D.basisTaylor i (jetRay (A.scale s) (n ∘ e⁻¹)))`. -/
theorem SignedCharts.coeff_two_basisTaylor_eq_of_skewCM_frame [NumberField K]
    [ModuleObj (𝓞 E) M.group]
    (C : SignedCharts ι M E) (σ : ℂ ≃+* ℂ)
    [WeilData (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)]
    (D : SignedCharts (σ.toRingHom.comp ι) M (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding))
    (A : C.CMTangentMarking σ D) (s : InfinitePlace E → ℂ)
    {r : 𝓞 E} (hr : star r = -r)
    (hr_sum : ∀ p q : InfinitePlace E, Φ p (r : E) + Φ q (r : E) ≠ 0)
    {w : M.chart × M.chart × M.chart → PointFn M.X}
    (hw : ((M.line.pull ((2 * r + 1) • 𝟙 M.group).left).mul
      ((M.line.pull ((2 * r) • 𝟙 M.group).left).mul M.line).inv).IsFrame w)
    {i : M.chart} (hi : LandsIn (C.point 0) (M.line.opens i)) :
    let e := placeEquivOfRingEquiv E σ
    ∀ n : InfinitePlace E × Unit → ℕ,
      σ (PowerSeries.coeff 2 (C.basisTaylor i (jetRay s n))) =
        PowerSeries.coeff 2
          (D.basisTaylor i (jetRay (A.scale s) (fun q ↦ n (e.symm q.1, q.2)))) := by
  intro e
  let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
  let s' : InfinitePlace E' → ℂ := A.scale s
  let b : 𝓞 E := 2 * r
  let b' : 𝓞 E' := ⟨(b : E), b.2⟩
  let r' : 𝓞 E' := ⟨(r : E), r.2⟩
  have hr' : star r' = -r' := Subtype.ext (congrArg Subtype.val hr)
  have hb'_eq : b' = 2 * r' := Subtype.ext rfl
  have hbase : specMap σ.toRingHom ≫ complexBase ι = complexBase (σ.toRingHom.comp ι) :=
    (Spec.map_comp _ _).symm
  have horigin : specMap σ.toRingHom ≫ C.point 0 = D.point 0 := by
    rw [signedCharts_point_zero' C, signedCharts_point_zero' D, ← Category.assoc, hbase]
  have hi' : LandsIn (D.point 0) (M.line.opens i) := horigin ▸ hi.comp _
  -- Step 1: Build multivariate Taylor series `R_C` and `R_D` for `C.basis (s * z) i / C.basis 0 i`
  -- and `D.basis (s' * z) i / D.basis 0 i`.
  have han_C : AnalyticAt ℂ (fun z : InfinitePlace E × Unit → ℂ ↦
      C.basis ((fun p ↦ s p.1) * z) i / C.basis 0 i) 0 :=
    ((C.analytic 0 i hi).comp_of_eq
      ((analyticAt_const (v := fun p : InfinitePlace E × Unit ↦ s p.1)).mul analyticAt_id)
      (by simp)).div_const
  obtain ⟨R_C, hR_C⟩ := New.MarkedFrame.exists_lineTaylor han_C
  have han_D : AnalyticAt ℂ (fun z : InfinitePlace E' × Unit → ℂ ↦
      D.basis ((fun p ↦ s' p.1) * z) i / D.basis 0 i) 0 :=
    ((D.analytic 0 i hi').comp_of_eq
      ((analyticAt_const (v := fun p : InfinitePlace E' × Unit ↦ s' p.1)).mul analyticAt_id)
      (by simp)).div_const
  obtain ⟨R_D, hR_D⟩ := New.MarkedFrame.exists_lineTaylor han_D
  have hline_C (v : InfinitePlace E × Unit → ℂ) :
      New.MarkedFrame.alongLine v R_C =
        C.basisTaylor i (fun z : ℂ ↦ fun p ↦ s p.1 * (z * v p)) := by
    refine (hR_C v).trans (congrArg taylorAtZero (funext fun z ↦ ?_))
    have hz : (fun p : InfinitePlace E × Unit ↦ s p.1) * (z • v) =
        fun p ↦ s p.1 * (z * v p) := by
      ext p; simp [Pi.mul_apply, Pi.smul_apply, mul_left_comm]
    dsimp only
    rw [hz]
  have hline_D (v : InfinitePlace E' × Unit → ℂ) :
      New.MarkedFrame.alongLine v R_D =
        D.basisTaylor i (fun z : ℂ ↦ fun p ↦ s' p.1 * (z * v p)) := by
    refine (hR_D v).trans (congrArg taylorAtZero (funext fun z ↦ ?_))
    have hz : (fun p : InfinitePlace E' × Unit ↦ s' p.1) * (z • v) =
        fun p ↦ s' p.1 * (z * v p) := by
      ext p; simp [Pi.mul_apply, Pi.smul_apply, mul_left_comm]
    dsimp only
    rw [hz]
  let Φ' : InfinitePlace E' → E' →+* ℂ := fun p ↦ @Φ E' _ _ p
  have hline_C_cm (a : 𝓞 E) (v : InfinitePlace E × Unit → ℂ) :
      C.basisTaylor i (fun z : ℂ ↦ cmActionFock E Unit a (fun p ↦ s p.1 * (z * v p))) =
        New.MarkedFrame.alongLine (fun p ↦ Φ p.1 (a : E) * v p) R_C := by
    rw [hline_C]
    congr 1; ext z p; simp [cmActionFock]; ring
  have hline_D_cm (a : 𝓞 E) (v : InfinitePlace E' × Unit → ℂ) :
      D.basisTaylor i (fun z : ℂ ↦ cmActionFock E' Unit ⟨(a : E), a.2⟩ (fun p ↦ s' p.1 * (z * v p))) =
        New.MarkedFrame.alongLine (fun p ↦ Φ' p.1 ((a : E) : E') * v p) R_D := by
    rw [hline_D]
    congr 1; ext z p
    change Φ' p.1 ((a : E) : E') * (s' p.1 * (z * v p)) = s' p.1 * (z * (Φ' p.1 ((a : E) : E') * v p))
    ring
  -- Helper: conjugate origin arcs along `jetRay` for any `n : InfinitePlace E × Unit → ℕ`.
  have harc (n : InfinitePlace E × Unit → ℕ) :
      ∃ t : Spec (CommRingCat.of (PowerSeries ℂ)) ⟶ M.X,
        IsTaylorArc (fun z ↦ C.point (jetRay s n z)) t ∧
        IsTaylorArc (fun z ↦ D.point (jetRay s' (fun q ↦ n (e.symm q.1, q.2)) z))
          (specMap (PowerSeries.map σ.toRingHom) ≫ t) := by
    let w_ray := jetRay s n
    let v_ray := jetRay s' (fun q ↦ n (e.symm q.1, q.2))
    have hw_an : AnalyticAt ℂ w_ray 0 := by
      have : w_ray = fun z : ℂ ↦ z • (fun p ↦ s p.1 * (n p : ℂ)) := by
        ext z p; simp [w_ray, jetRay]; ring
      rw [this]; exact analyticAt_id.smul analyticAt_const
    have hv_an : AnalyticAt ℂ v_ray 0 := by
      have : v_ray = fun z : ℂ ↦ z • (fun p ↦ s' p.1 * (n (e.symm p.1, p.2) : ℂ)) := by
        ext z p; simp [v_ray, jetRay]; ring
      rw [this]; exact analyticAt_id.smul analyticAt_const
    have hw0 : w_ray 0 = 0 := by ext p; simp [w_ray, jetRay]
    have hv0 : v_ray 0 = 0 := by ext p; simp [v_ray, jetRay]
    have hw2 (z : ℂ) : w_ray (2 * z) = 2 • w_ray z := by
      ext p; simp [w_ray, jetRay]; ring
    have hv2 (z : ℂ) : v_ray (2 * z) = 2 • v_ray z := by
      ext p; simp [v_ray, jetRay]; ring
    obtain ⟨t, ht⟩ := exists_taylorArc ((C.holomorphic (w_ray 0)).comp (g := w_ray) hw_an)
    obtain ⟨u, hu⟩ := exists_taylorArc ((D.holomorphic (v_ray 0)).comp (g := v_ray) hv_an)
    have hfirst : specMap (FormalRay.trunc 2) ≫ specMap (PowerSeries.map σ.toRingHom) ≫ t =
        specMap (FormalRay.trunc 2) ≫ u := by
      let w_vec (p : InfinitePlace E × Unit) := s p.1 * (n p : ℂ)
      have hcore := (C.exists_cm_tangent_scales σ D A.source_immersive A.target_immersive
        A.source_action A.target_action A.dimension).choose_spec.2 w_vec
      apply hcore t u
      · convert ht using 2; congr 1; ext p; simp [w_ray, jetRay, w_vec, mul_left_comm]
      · convert hu using 2; congr 1; ext p
        simp [v_ray, jetRay, w_vec, s', CMTangentMarking.scale, e, mul_left_comm, mul_comm,
          mul_assoc]
    have heq := C.map_originTaylorArc_of_tangent σ.toRingHom D hw2 hv2 hw0 hv0 ht hu hfirst
    exact ⟨t, ht, heq.symm ▸ hu⟩
  -- Step 2: Prove ALL degree-1 coefficients of `R_C` conjugate to `R_D`!
  let c₁ (p : InfinitePlace E × Unit) : ℂ := MvPowerSeries.coeff (Finsupp.single p 1) R_C
  let c₁' (q : InfinitePlace E' × Unit) : ℂ := MvPowerSeries.coeff (Finsupp.single q 1) R_D
  let eU : InfinitePlace E × Unit ≃ InfinitePlace E' × Unit := Equiv.prodCongr e (Equiv.refl Unit)
  have hc₁_eq (p : InfinitePlace E × Unit) : σ (c₁ p) = c₁' (eU p) := by
    let n : InfinitePlace E × Unit → ℕ := Pi.single p 1
    obtain ⟨t, ht, ht'⟩ := harc n
    have hw_an : AnalyticAt ℂ (jetRay s n) 0 := by
      have : jetRay s n = fun z : ℂ ↦ z • (fun q ↦ s q.1 * (n q : ℂ)) := by
        ext z q; simp [jetRay]; ring
      rw [this]; exact analyticAt_id.smul analyticAt_const
    have hv_an : AnalyticAt ℂ (jetRay s' (fun q ↦ n (e.symm q.1, q.2))) 0 := by
      have : jetRay s' (fun q ↦ n (e.symm q.1, q.2)) =
          fun z : ℂ ↦ z • (fun q ↦ s' q.1 * (n (e.symm q.1, q.2) : ℂ)) := by
        ext z q; simp [jetRay]; ring
      rw [this]; exact analyticAt_id.smul analyticAt_const
    have h1 := C.coeff_one_basisTaylor_eq σ.toRingHom D hi hw_an hv_an
      (by ext q; simp [jetRay]) (by ext q; simp [jetRay])
      (fun z ↦ by ext q; simp [jetRay]; ring)
      (fun z ↦ by ext q; simp [jetRay]; ring) ht ht'
    have hrayC : jetRay s n = fun z p' ↦ s p'.1 * (z * (Pi.single p (1 : ℂ) : InfinitePlace E × Unit → ℂ) p') := by
      ext z q; by_cases hq : q = p <;> simp [jetRay, n, hq]
    have hrayD : jetRay s' (fun q ↦ n (e.symm q.1, q.2)) =
        fun z q ↦ s' q.1 * (z * (Pi.single (eU p) (1 : ℂ) : InfinitePlace E' × Unit → ℂ) q) := by
      ext z ⟨q, ⟨⟩⟩
      by_cases hq : q = e p.1
      · subst hq
        have hp1 : (e.symm (e p.1), ()) = p := by rcases p with ⟨p1, ⟨⟩⟩; simp [e]
        have hp2 : (e p.1, PUnit.unit) = eU p := by rcases p with ⟨p1, ⟨⟩⟩; rfl
        have hs1 : (Pi.single (eU p) (1 : ℂ) : InfinitePlace E' × Unit → ℂ) (e p.1, PUnit.unit) = 1 := by
          rcases p with ⟨p1, ⟨⟩⟩
          exact Pi.single_eq_same (M := fun _ : InfinitePlace E' × Unit ↦ ℂ) (e p1, PUnit.unit) 1
        simp only [jetRay, n, hp1, Pi.single_eq_same, Nat.cast_one, mul_one, hs1]
      · have hq' : e.symm q ≠ p.1 := fun h ↦ hq ((e.symm_apply_eq).1 h)
        have hne1 : (e.symm q, ()) ≠ p := fun h ↦ hq' (congrArg Prod.fst h)
        have hne2 : (q, ()) ≠ eU p := fun h ↦ hq (congrArg Prod.fst h)
        simp [jetRay, n, hne1, hne2]
    rw [hrayC, ← hline_C, coeff_one_alongLine, hrayD, ← hline_D, coeff_one_alongLine] at h1
    simpa [c₁, c₁', Pi.single_apply] using h1
  -- Step 3: For any natural vector `n`, extract the skew-CM degree-2 identity relating `R_C` and `R_D`.
  have hskew_coeff2 (n : InfinitePlace E × Unit → ℕ) :
      let vC : InfinitePlace E × Unit → ℂ := fun p ↦ (n p : ℂ)
      let vD : InfinitePlace E' × Unit → ℂ := fun q ↦ (n (e.symm q.1, q.2) : ℂ)
      let bC : InfinitePlace E × Unit → ℂ := fun p ↦ Φ p.1 (b : E)
      let bD : InfinitePlace E' × Unit → ℂ := fun q ↦ Φ' q.1 ((b : E) : E')
      σ (PowerSeries.coeff 2 (New.MarkedFrame.alongLine (bC * vC) R_C) +
          PowerSeries.coeff 2 (New.MarkedFrame.alongLine vC R_C) -
          PowerSeries.coeff 2 (New.MarkedFrame.alongLine ((bC + 1) * vC) R_C) +
          PowerSeries.coeff 1 (New.MarkedFrame.alongLine (bC * vC) R_C) *
            PowerSeries.coeff 1 (New.MarkedFrame.alongLine vC R_C)) =
        PowerSeries.coeff 2 (New.MarkedFrame.alongLine (bD * vD) R_D) +
          PowerSeries.coeff 2 (New.MarkedFrame.alongLine vD R_D) -
          PowerSeries.coeff 2 (New.MarkedFrame.alongLine ((bD + 1) * vD) R_D) +
          PowerSeries.coeff 1 (New.MarkedFrame.alongLine (bD * vD) R_D) *
            PowerSeries.coeff 1 (New.MarkedFrame.alongLine vD R_D) := by
    intro vC vD bC bD
    obtain ⟨t, ht, ht'⟩ := harc n
    have hw_an : AnalyticAt ℂ (jetRay s n) 0 := by
      have : jetRay s n = fun z : ℂ ↦ z • (fun q ↦ s q.1 * (n q : ℂ)) := by
        ext z q; simp [jetRay]; ring
      rw [this]; exact analyticAt_id.smul analyticAt_const
    have hv_an : AnalyticAt ℂ (jetRay s' (fun q ↦ n (e.symm q.1, q.2))) 0 := by
      have : jetRay s' (fun q ↦ n (e.symm q.1, q.2)) =
          fun z : ℂ ↦ z • (fun q ↦ s' q.1 * (n (e.symm q.1, q.2) : ℂ)) := by
        ext z q; simp [jetRay]; ring
      rw [this]; exact analyticAt_id.smul analyticAt_const
    have hrayC0 : jetRay s n 0 = 0 := by ext q; simp [jetRay]
    have hrayD0 : jetRay s' (fun q ↦ n (e.symm q.1, q.2)) 0 = 0 := by ext q; simp [jetRay]
    have hskC := C.basisTaylor_skewCM_frame A.source_action hr hw hi hw_an hrayC0 ht
    have hskD := D.basisTaylor_skewCM_frame A.target_action hr' (hb'_eq ▸ hw) hi' hv_an hrayD0 ht'
    -- Frame `w` conjugates under `σ`:
    have hp0 := skewCM_lands C A.source_action b (by simpa using hi) (by simpa using hi) hi
    have hp_ray0 : LandsIn (C.point (jetRay s n 0))
        (((M.line.pull ((2 * r + 1) • 𝟙 M.group).left).mul
          ((M.line.pull ((2 * r) • 𝟙 M.group).left).mul M.line).inv).opens (i, (i, i))) := by
      rw [hrayC0]; exact hp0
    have hrt := (ht _ (w (i, (i, i))) (hw.1.1 (i, (i, i))) hp_ray0).1
    have hw_t : w (i, (i, i)) (.of (PowerSeries ℂ)) (specMap (PowerSeries.map σ.toRingHom) ≫ t) =
        PowerSeries.map σ.toRingHom (w (i, (i, i)) (.of (PowerSeries ℂ)) t) :=
      hw.1.1 (i, (i, i)) (CommRingCat.ofHom (PowerSeries.map σ.toRingHom)) t hrt
    have hw_0 : w (i, (i, i)) (.of ℂ) (D.point 0) = σ (w (i, (i, i)) (.of ℂ) (C.point 0)) :=
      horigin ▸ hw.1.1 (i, (i, i)) (CommRingCat.ofHom σ.toRingHom) (C.point 0) hp0
    let H_C : PowerSeries ℂ := PowerSeries.C (w (i, (i, i)) (.of ℂ) (C.point 0))⁻¹ *
      w (i, (i, i)) (.of (PowerSeries ℂ)) t
    let H_D : PowerSeries ℂ := PowerSeries.C (w (i, (i, i)) (.of ℂ) (D.point 0))⁻¹ *
      w (i, (i, i)) (.of (PowerSeries ℂ)) (specMap (PowerSeries.map σ.toRingHom) ≫ t)
    have hH_map : PowerSeries.map σ.toRingHom H_C = H_D := by
      simp only [H_C, H_D, map_mul, PowerSeries.map_C, map_inv₀, hw_t, hw_0]
      rfl
    have hH0_C : PowerSeries.coeff 0 H_C = 1 := by
      have ct : PowerSeries.constantCoeff (w (i, (i, i)) (.of (PowerSeries ℂ)) t) =
          w (i, (i, i)) (.of ℂ) (C.point 0) := by
        rw [(ht _ (w (i, (i, i))) (hw.1.1 (i, (i, i))) hp_ray0).2, constantCoeff_taylorAtZero]
        dsimp only
        rw [hrayC0]
      have nz : w (i, (i, i)) (.of ℂ) (C.point 0) ≠ 0 := (hw.2 (i, (i, i)) _ _ hp0).ne_zero
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_C, ct,
        inv_mul_cancel₀ nz]
    have hH0_D : PowerSeries.coeff 0 H_D = 1 := by
      have := congrArg (PowerSeries.coeff 0) hH_map
      rw [PowerSeries.coeff_map, hH0_C, map_one] at this
      exact this.symm
    -- Rewrite `basisTaylor` terms via `R_C` and `R_D`:
    have hb1C : (fun p ↦ Φ p.1 ((b + 1 : 𝓞 E) : E) * vC p) = (bC + 1) * vC := by
      ext p; simp [bC]
    have hb1D : (fun q ↦ Φ' q.1 (((b + 1 : 𝓞 E) : E) : E') * vD q) = (bD + 1) * vD := by
      ext q
      let bE' : E' := (b : E)
      have h1 : (((b + 1 : 𝓞 E) : E) : E') = bE' + (1 : E') := by
        change ((b + 1 : 𝓞 E) : E) = (b : E) + 1; push_cast; rfl
      change Φ' q.1 (((b + 1 : 𝓞 E) : E) : E') * vD q = (Φ' q.1 bE' + 1) * vD q
      rw [h1, map_add, map_one]
    have hC_eq : New.MarkedFrame.alongLine ((bC + 1) * vC) R_C * H_C =
        New.MarkedFrame.alongLine (bC * vC) R_C * New.MarkedFrame.alongLine vC R_C := by
      have := hskC
      rw [show jetRay s n = fun z p ↦ s p.1 * (z * vC p) from rfl, hline_C_cm (2 * r + 1) vC,
        hline_C_cm (2 * r) vC, ← hline_C vC] at this
      have hb_eq : (fun p ↦ Φ p.1 ((2 * r : 𝓞 E) : E) * vC p) = bC * vC := rfl
      have hb1_eq : (fun p ↦ Φ p.1 ((2 * r + 1 : 𝓞 E) : E) * vC p) = (bC + 1) * vC := hb1C
      rw [hb1_eq, hb_eq] at this
      exact this
    have hD_eq : New.MarkedFrame.alongLine ((bD + 1) * vD) R_D * H_D =
        New.MarkedFrame.alongLine (bD * vD) R_D * New.MarkedFrame.alongLine vD R_D := by
      have := hskD
      rw [show jetRay s' (fun q ↦ n (e.symm q.1, q.2)) = fun z q ↦ s' q.1 * (z * vD q) from rfl,
        show (2 * r' + 1 : 𝓞 E') = ⟨((2 * r + 1 : 𝓞 E) : E), (2 * r + 1 : 𝓞 E).2⟩ from rfl,
        show (2 * r' : 𝓞 E') = ⟨((2 * r : 𝓞 E) : E), (2 * r : 𝓞 E).2⟩ from rfl,
        hline_D_cm (2 * r + 1) vD, hline_D_cm (2 * r) vD, ← hline_D vD] at this
      have hb_eq : (fun q ↦ Φ' q.1 (((2 * r : 𝓞 E) : E) : E') * vD q) = bD * vD := rfl
      have hb1_eq : (fun q ↦ Φ' q.1 (((2 * r + 1 : 𝓞 E) : E) : E') * vD q) = (bD + 1) * vD := hb1D
      rw [hb1_eq, hb_eq] at this
      exact this
    -- Constant coefficients are 1:
    have h0C (u : InfinitePlace E × Unit → ℂ) : PowerSeries.coeff 0 (New.MarkedFrame.alongLine u R_C) = 1 := by
      rw [hline_C, SignedCharts.basisTaylor, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        constantCoeff_taylorAtZero]
      have hz : (fun p : InfinitePlace E × Unit ↦ s p.1 * (0 * u p)) = 0 := by ext p; simp
      rw [hz, div_self (C.nonzero 0 i hi)]
    have h0D (u : InfinitePlace E' × Unit → ℂ) : PowerSeries.coeff 0 (New.MarkedFrame.alongLine u R_D) = 1 := by
      rw [hline_D, SignedCharts.basisTaylor, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        constantCoeff_taylorAtZero]
      have hz : (fun p : InfinitePlace E' × Unit ↦ s' p.1 * (0 * u p)) = 0 := by ext p; simp
      rw [hz, div_self (D.nonzero 0 i hi')]
    -- Degree-1 coefficients of `H_C` and `H_D` are 0 by linearity of `coeff_one_alongLine`!
    have hH1_C : PowerSeries.coeff 1 H_C = 0 := by
      have h := congrArg (PowerSeries.coeff 1) hC_eq
      rw [coeff_one_mul _ H_C, coeff_one_mul (New.MarkedFrame.alongLine (bC * vC) R_C)] at h
      simp only [h0C, hH0_C] at h
      have hlin : PowerSeries.coeff 1 (New.MarkedFrame.alongLine ((bC + 1) * vC) R_C) =
          PowerSeries.coeff 1 (New.MarkedFrame.alongLine (bC * vC) R_C) +
          PowerSeries.coeff 1 (New.MarkedFrame.alongLine vC R_C) := by
        rw [coeff_one_alongLine, coeff_one_alongLine, coeff_one_alongLine, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply]; ring
      linear_combination h - hlin
    have hH1_D : PowerSeries.coeff 1 H_D = 0 := by
      have := congrArg (PowerSeries.coeff 1) hH_map
      rw [PowerSeries.coeff_map, hH1_C, map_zero] at this
      exact this.symm
    -- Degree-2 coefficients of `hC_eq` and `hD_eq`:
    have hC2 := congrArg (PowerSeries.coeff 2) hC_eq
    rw [coeff_two_mul _ H_C, coeff_two_mul (New.MarkedFrame.alongLine (bC * vC) R_C)] at hC2
    simp only [h0C, hH0_C, hH1_C] at hC2
    have hD2 := congrArg (PowerSeries.coeff 2) hD_eq
    rw [coeff_two_mul _ H_D, coeff_two_mul (New.MarkedFrame.alongLine (bD * vD) R_D)] at hD2
    simp only [h0D, hH0_D, hH1_D] at hD2
    have hH2_eq : σ (PowerSeries.coeff 2 H_C) = PowerSeries.coeff 2 H_D := by
      have := congrArg (PowerSeries.coeff 2) hH_map
      rwa [PowerSeries.coeff_map] at this
    have hH2C : PowerSeries.coeff 2 H_C =
        PowerSeries.coeff 2 (New.MarkedFrame.alongLine (bC * vC) R_C) +
          PowerSeries.coeff 2 (New.MarkedFrame.alongLine vC R_C) -
          PowerSeries.coeff 2 (New.MarkedFrame.alongLine ((bC + 1) * vC) R_C) +
          PowerSeries.coeff 1 (New.MarkedFrame.alongLine (bC * vC) R_C) *
            PowerSeries.coeff 1 (New.MarkedFrame.alongLine vC R_C) := by
      linear_combination hC2
    have hH2D : PowerSeries.coeff 2 H_D =
        PowerSeries.coeff 2 (New.MarkedFrame.alongLine (bD * vD) R_D) +
          PowerSeries.coeff 2 (New.MarkedFrame.alongLine vD R_D) -
          PowerSeries.coeff 2 (New.MarkedFrame.alongLine ((bD + 1) * vD) R_D) +
          PowerSeries.coeff 1 (New.MarkedFrame.alongLine (bD * vD) R_D) *
            PowerSeries.coeff 1 (New.MarkedFrame.alongLine vD R_D) := by
      linear_combination hD2
    rw [← hH2C, ← hH2D, hH2_eq]
  -- Step 4: Recover ALL diagonal degree-2 coefficients `c₂(p)` (`d = single p 2`) using `n = Pi.single p 1`.
  have hσ_Φ (p : InfinitePlace E) (x : E) : σ (Φ p x) = Φ' (e p) (x : E') :=
    CMType.conjBy_Phi σ p x
  have hdiag (p : InfinitePlace E × Unit) :
      σ (MvPowerSeries.coeff (Finsupp.single p 2) R_C) =
        MvPowerSeries.coeff (Finsupp.single (eU p) 2) R_D := by
    let n : InfinitePlace E × Unit → ℕ := Pi.single p 1
    have hnC : (fun q : InfinitePlace E × Unit ↦ (n q : ℂ)) = Pi.single p 1 := by
      ext q; by_cases hq : q = p <;> simp [n, hq]
    have hnD : (fun q : InfinitePlace E' × Unit ↦ (n (e.symm q.1, q.2) : ℂ)) = Pi.single (eU p) 1 := by
      ext ⟨q, ⟨⟩⟩
      by_cases hq : q = e p.1
      · subst hq
        have hp1 : (e.symm (e p.1), ()) = p := by rcases p with ⟨p1, ⟨⟩⟩; simp [e]
        have hp2 : (e p.1, PUnit.unit) = eU p := by rcases p with ⟨p1, ⟨⟩⟩; rfl
        have hs1 : (Pi.single (eU p) (1 : ℂ) : InfinitePlace E' × Unit → ℂ) (e p.1, PUnit.unit) = 1 := by
          rcases p with ⟨p1, ⟨⟩⟩
          exact Pi.single_eq_same (M := fun _ : InfinitePlace E' × Unit ↦ ℂ) (e p1, PUnit.unit) 1
        simp only [n, hp1, Pi.single_eq_same, Nat.cast_one, hs1]
      · have hq' : e.symm q ≠ p.1 := fun h ↦ hq ((e.symm_apply_eq).1 h)
        have hne1 : (e.symm q, ()) ≠ p := fun h ↦ hq' (congrArg Prod.fst h)
        have hne2 : (q, ()) ≠ eU p := fun h ↦ hq (congrArg Prod.fst h)
        simp [n, hne1, hne2]
    have h2 := hskew_coeff2 n
    dsimp only at h2
    rw [hnC, hnD] at h2
    have h1C : (Pi.single p (1 : ℂ) : InfinitePlace E × Unit → ℂ) = 1 * Pi.single p 1 := (one_mul _).symm
    have h1D : (Pi.single (eU p) (1 : ℂ) : InfinitePlace E' × Unit → ℂ) = 1 * Pi.single (eU p) 1 := (one_mul _).symm
    rw [coeff_two_alongLine_single, coeff_two_alongLine_single, coeff_one_alongLine_single,
      coeff_two_alongLine_single, coeff_two_alongLine_single, coeff_one_alongLine_single,
      h1C, coeff_two_alongLine_single, coeff_one_alongLine_single,
      h1D, coeff_two_alongLine_single, coeff_one_alongLine_single] at h2
    simp only [Pi.add_apply, Pi.one_apply, mul_one, one_pow, map_add, map_sub, map_mul, map_pow,
      map_one, hσ_Φ] at h2
    have hc1p : σ (MvPowerSeries.coeff (Finsupp.single p 1) R_C) =
        MvPowerSeries.coeff (Finsupp.single (eU p) 1) R_D := hc₁_eq p
    rw [hc1p] at h2
    have hbp_ne : (2 : ℂ) * Φ' (e p.1) ((b : E) : E') ≠ 0 := by
      have hrb : Φ' (e p.1) ((b : E) : E') = 2 * Φ' (e p.1) ((r : E) : E') := by
        let rE' : E' := (r : E)
        have h2r : ((b : E) : E') = (2 : E') * rE' := by
          change ((2 * r : 𝓞 E) : E) = 2 * (r : E); push_cast; rfl
        rw [h2r, map_mul, map_ofNat]
      rw [hrb]
      have hne : Φ' (e p.1) ((r : E) : E') ≠ 0 := by
        rw [← hσ_Φ p.1 (r : E)]
        exact (map_ne_zero σ.toRingHom).2 fun h0 ↦ hr_sum p.1 p.1 (by rw [h0, add_zero])
      exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hne)
    apply mul_left_cancel₀ hbp_ne
    have heq_p : (eU p).1 = e p.1 := rfl
    rw [heq_p] at h2
    linear_combination -h2
  -- Step 5: Recover ALL off-diagonal degree-2 coefficients `c₁₁(p, q)` (`p ≠ q`) using `n = Pi.single p 1 + Pi.single q 1`.
  have hoff (p q : InfinitePlace E × Unit) (hpq : p ≠ q) :
      σ (MvPowerSeries.coeff (Finsupp.single p 1 + Finsupp.single q 1) R_C) =
        MvPowerSeries.coeff (Finsupp.single (eU p) 1 + Finsupp.single (eU q) 1) R_D := by
    let n : InfinitePlace E × Unit → ℕ := Pi.single p 1 + Pi.single q 1
    have hnC : (fun x : InfinitePlace E × Unit ↦ (n x : ℂ)) = Pi.single p 1 + Pi.single q 1 := by
      ext x
      by_cases hxp : x = p
      · subst hxp; simp [n, hpq]
      · by_cases hxq : x = q
        · subst hxq; simp [n, hpq.symm]
        · simp [n, hxp, hxq]
    have hnD : (fun x : InfinitePlace E' × Unit ↦ (n (e.symm x.1, x.2) : ℂ)) =
        Pi.single (eU p) 1 + Pi.single (eU q) 1 := by
      ext ⟨x, ⟨⟩⟩
      have h1 (r₀ : InfinitePlace E × Unit) :
          ((Pi.single r₀ (1 : ℕ) : InfinitePlace E × Unit → ℕ) (e.symm x, ()) : ℂ) =
            (Pi.single (eU r₀) (1 : ℂ) : InfinitePlace E' × Unit → ℂ) (x, ()) := by
        by_cases hxr : x = e r₀.1
        · subst hxr
          have hr1 : (e.symm (e r₀.1), ()) = r₀ := by rcases r₀ with ⟨r1, ⟨⟩⟩; simp [e]
          have hr2 : (e r₀.1, PUnit.unit) = eU r₀ := by rcases r₀ with ⟨r1, ⟨⟩⟩; rfl
          have hs1 : (Pi.single (eU r₀) (1 : ℂ) : InfinitePlace E' × Unit → ℂ) (e r₀.1, PUnit.unit) = 1 := by
            rcases r₀ with ⟨r1, ⟨⟩⟩
            exact Pi.single_eq_same (M := fun _ : InfinitePlace E' × Unit ↦ ℂ) (e r1, PUnit.unit) 1
          simp only [hr1, Pi.single_eq_same, Nat.cast_one, hs1]
        · have hx' : e.symm x ≠ r₀.1 := fun h ↦ hxr ((e.symm_apply_eq).1 h)
          have hne1 : (e.symm x, ()) ≠ r₀ := fun h ↦ hx' (congrArg Prod.fst h)
          have hne2 : (x, ()) ≠ eU r₀ := fun h ↦ hxr (congrArg Prod.fst h)
          simp [hne1, hne2]
      simp only [n, Pi.add_apply, Nat.cast_add, h1 p, h1 q]
    have hpq' : eU p ≠ eU q := fun h ↦ hpq (eU.injective h)
    have h2 := hskew_coeff2 n
    dsimp only at h2
    rw [hnC, hnD] at h2
    have h1C : (Pi.single p (1 : ℂ) + Pi.single q 1 : InfinitePlace E × Unit → ℂ) =
        1 * (Pi.single p 1 + Pi.single q 1) := (one_mul _).symm
    have h1D : (Pi.single (eU p) (1 : ℂ) + Pi.single (eU q) 1 : InfinitePlace E' × Unit → ℂ) =
        1 * (Pi.single (eU p) 1 + Pi.single (eU q) 1) := (one_mul _).symm
    rw [coeff_two_alongLine_pair hpq, coeff_two_alongLine_pair hpq, coeff_one_alongLine_pair hpq,
      coeff_two_alongLine_pair hpq', coeff_two_alongLine_pair hpq', coeff_one_alongLine_pair hpq',
      h1C, coeff_two_alongLine_pair hpq, coeff_one_alongLine_pair hpq,
      h1D, coeff_two_alongLine_pair hpq', coeff_one_alongLine_pair hpq'] at h2
    simp only [Pi.add_apply, Pi.one_apply, mul_one, one_pow, map_add, map_sub, map_mul, map_pow,
      map_one, hσ_Φ, hdiag] at h2
    have hc1p : σ (MvPowerSeries.coeff (Finsupp.single p 1) R_C) =
        MvPowerSeries.coeff (Finsupp.single (eU p) 1) R_D := hc₁_eq p
    have hc1q : σ (MvPowerSeries.coeff (Finsupp.single q 1) R_C) =
        MvPowerSeries.coeff (Finsupp.single (eU q) 1) R_D := hc₁_eq q
    rw [hc1p, hc1q] at h2
    have hsum_ne : Φ' (e p.1) ((b : E) : E') + Φ' (e q.1) ((b : E) : E') ≠ 0 := by
      have hrb (x : InfinitePlace E) : Φ' (e x) ((b : E) : E') = 2 * Φ' (e x) ((r : E) : E') := by
        let rE' : E' := (r : E)
        have h2r : ((b : E) : E') = (2 : E') * rE' := by
          change ((2 * r : 𝓞 E) : E) = 2 * (r : E); push_cast; rfl
        rw [h2r, map_mul, map_ofNat]
      rw [hrb p.1, hrb q.1, ← mul_add, ← hσ_Φ p.1 (r : E), ← hσ_Φ q.1 (r : E), ← map_add]
      exact mul_ne_zero (by norm_num) ((map_ne_zero σ.toRingHom).2 (hr_sum p.1 q.1))
    apply mul_left_cancel₀ hsum_ne
    have heq_p : (eU p).1 = e p.1 := rfl
    have heq_q : (eU q).1 = e q.1 := rfl
    rw [heq_p, heq_q] at h2
    linear_combination -h2
  -- Step 6: Conclude `coeff 2` conjugation for EVERY `n : InfinitePlace E × Unit → ℕ`!
  intro n
  have hC_n : jetRay s n = fun z p ↦ s p.1 * (z * (n p : ℂ)) := rfl
  have hD_n : jetRay s' (fun q ↦ n (e.symm q.1, q.2)) =
      fun z q ↦ s' q.1 * (z * (n (e.symm q.1, q.2) : ℂ)) := rfl
  rw [hC_n, ← hline_C, hD_n, ← hline_D]
  apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
  have h2_eq : (2 : ℂ) * σ (PowerSeries.coeff 2 (New.MarkedFrame.alongLine (fun p ↦ (n p : ℂ)) R_C)) =
      σ (2 * PowerSeries.coeff 2 (New.MarkedFrame.alongLine (fun p ↦ (n p : ℂ)) R_C)) := by
    rw [map_mul, map_ofNat]
  rw [h2_eq, coeff_two_alongLine, coeff_two_alongLine, map_sum]
  refine Fintype.sum_equiv eU _ _ fun x ↦ ?_
  rw [map_sum]
  refine Fintype.sum_equiv eU _ _ fun y ↦ ?_
  have heU_symm (z : InfinitePlace E × Unit) : (e.symm (eU z).1, (eU z).2) = z := by
    rcases z with ⟨z1, ⟨⟩⟩
    change (e.symm (e z1), ()) = (z1, ())
    rw [e.symm_apply_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, map_mul, map_ofNat, map_pow, map_natCast, hdiag, heU_symm]
  · have hxy' : eU x ≠ eU y := fun h ↦ hxy (eU.injective h)
    simp only [hxy, hxy', ↓reduceIte, map_mul, map_natCast, hoff x y hxy, heU_symm]

end QuadraticCoefficientConjugation

end ERH.VacuumDescent.CubicalFibreModel

/-! ## §4. `hq`-free `RawOneSidedCMThetaConjugation` and eventual-stage `HasOneSidedConjugateDatum` caller -/

namespace ERH.IntrinsicWeil

open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel

/-- **`hq`-free marked conjugate charts for `RawOneSidedCMThetaConjugation`:**
Compared to `HasMarkedConjugateSections`, this predicate drops BOTH the chart existential
`∃ i, LandsIn (G.chart.point 0) (M.line.opens i)` AND the entire quadratic origin basis
hypothesis `hq : ∀ n, σ (coeff 2 (G.chart.basisTaylor i (jetRay ...))) = coeff 2 (D.chart.basisTaylor i (jetRay ...))`,
asking ONLY for:
1. the paired CM-marked conjugate chart `(ModuleObj (𝓞 (P.E s)) M.group, T, B, hG, hB)`, and
2. the marked tangent-scale height norm identification `∀ τ, Real.log (‖A.scale TM.s_upper (e τ)‖ ^ 2) = μ (σ|_F) τ`. -/
def HasMarkedConjugateCharts
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s)
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 TM.K)))}
    (G : GeometricFibreChart TM.K.val.toRingHom M (P.E s)) (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (hdim : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) M.group.hom) : Prop :=
  ∀ σ : ℂ ≃+* ℂ,
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    let e := placeEquivOfRingEquiv (P.E s) σ
    ∃ (_ : ModuleObj (𝓞 (P.E s)) M.group) (T : WeilData E')
      (B : GeometricFibreChart (σ.toRingHom.comp TM.K.val.toRingHom) M E')
      (hG : G.IsCMMarked) (hB : B.IsCMMarked),
      let a := (existsUnique_conjugateTorsionUnit σ G B hG hB).choose
      let A := G.tangentMarking_reframe σ B hG hB a hdim
      let _ : WeilData E' := T.reframe a
      ∀ τ, Real.log (‖A.scale TM.s_upper (e τ)‖ ^ 2) =
        μ (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ

/-- Every pair of CM places `(p, q)` satisfies `Φ p (P.rEInt s) + Φ q (P.rEInt s) ≠ 0`, because
both terms have strictly positive imaginary part `√((placeRow ·).embedding δ).re > 0`. -/
theorem phi_rEInt_add_ne_zero {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (p q : P.Φ s) :
    Φ p (P.rEInt s : P.E s) + Φ q (P.rEInt s : P.E s) ≠ 0 := by
  have him (v : P.Φ s) : 0 < (Φ v (P.rEInt s : P.E s)).im := by
    rw [P.coe_rEInt]
    exact P.phi_rE_im_pos s v
  intro h0
  have him0 := congrArg Complex.im h0
  rw [Complex.add_im, Complex.zero_im] at him0
  linarith [him p, him q]

/-- **Unconditional discharge of `HasMarkedConjugateSectionAt` (including `hq`) from `hq`-free
`HasMarkedConjugateCharts` + `HasMarkedThetaPowers` via the skew-CM `2 * P.rEInt s` frame:** -/
theorem hasMarkedConjugateSectionAt_of_cmMarked_charts
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s)
    {D₀ : PrincipalThetaModel TM.K} (law : D₀.line.picClass.ParallelogramLaw)
    (G : GeometricFibreChart TM.K.val.toRingHom (D₀.model law) (P.E s))
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (powers : HasMarkedThetaPowers (E := P.E s) D₀ G.uniformization)
    (hcharts : HasMarkedConjugateCharts TM G F μ powers.relativeDimension)
    (σ : ℂ ≃+* ℂ) :
    ∃ W : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding),
      HasMarkedConjugateSectionAt TM G.chart F μ σ W := by
  obtain ⟨action, T, B, hG, hB, hm⟩ := hcharts σ
  let : ModuleObj (𝓞 (P.E s)) (D₀.model law).group := action
  obtain ⟨w, hw⟩ := exists_skewCM_frame_of_markedThetaPowers law G powers hG (P.rEInt s) (P.star_rEInt)
  obtain ⟨i, hi⟩ := (D₀.model law).line.exists_landsIn (G.chart.point 0)
  let a := (existsUnique_conjugateTorsionUnit σ G B hG hB).choose
  let D := B.reframe a
  let A := G.tangentMarking_reframe σ B hG hB a powers.relativeDimension
  have hc := calibrated_division_centres σ G B hG hB
  let : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) := T.reframe a
  refine ⟨T.reframe a, action, D.chart, A, i, hi, hm, ?_, hc⟩
  exact G.chart.coeff_two_basisTaylor_eq_of_skewCM_frame σ D.chart A TM.s_upper
    P.star_rEInt (phi_rEInt_add_ne_zero P s) hw hi

theorem hasMarkedConjugateSections_of_cmMarked_charts
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s)
    {D₀ : PrincipalThetaModel TM.K} (law : D₀.line.picClass.ParallelogramLaw)
    (G : GeometricFibreChart TM.K.val.toRingHom (D₀.model law) (P.E s))
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (powers : HasMarkedThetaPowers (E := P.E s) D₀ G.uniformization)
    (hcharts : HasMarkedConjugateCharts TM G F μ powers.relativeDimension) :
    HasMarkedConjugateSections TM G F μ powers.relativeDimension :=
  hcharts

/-- **End-to-end `hq`-free constructor of `ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation`:**
Constructs the non-vacuous existential-`W` flagship target `RawOneSidedCMThetaConjugation` directly
from `HasMarkedConjugateCharts` (paired CM-marked conjugate chart + tangent-scale height norm),
discharging the quadratic origin basis coefficient, all torsion phases, the integral semicharacter,
and bottom-field descent automatically. -/
theorem rawOneSidedCMThetaConjugation_of_cmMarked_charts
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s)
    {D₀ : PrincipalThetaModel TM.K} (law : D₀.line.picClass.ParallelogramLaw)
    (G : GeometricFibreChart TM.K.val.toRingHom (D₀.model law) (P.E s))
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    {S : D₀.chart → PointFn D₀.group.left} (hS : D₀.line.IsSection S)
    (hsrc : G.chart.sectionFunction S = TM.F_vac)
    (powers : HasMarkedThetaPowers (E := P.E s) D₀ G.uniformization)
    (hcharts : HasMarkedConjugateCharts TM G F μ powers.relativeDimension) :
    RawOneSidedCMThetaConjugation P s TM.s_upper F μ :=
  rawOneSidedCMThetaConjugation_of_marked_sections TM law G F μ hS hsrc powers
    (hasMarkedConjugateSections_of_cmMarked_charts TM law G F μ powers hcharts)

/-- **Eventual-stage `HasOneSidedConjugateDatum` caller from `hq`-free `HasMarkedConjugateCharts`
(`EF-PLAN-001` Lane CONJUGATION deliverable `carbon-30 → carbon-5`):**
Consumes `HasMarkedConjugateCharts` from some stage `s₁` on, together with `hμ_const` + `hμ_det`
(via `carbon-5`'s `ConjugateDatum.eventually_hasOneSidedConjugateDatum_of_rawShimura_detHeight_and_cubicalSections`),
producing `∃ s₀, ∀ s ≥ s₀, ERH.HasOneSidedConjugateDatum P s (TM s).s_upper`. -/
theorem eventually_hasOneSidedConjugateDatum_of_cmMarked_charts_detHeight
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k}
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D₀ : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (law : ∀ s : ℕ, (D₀ s).line.picClass.ParallelogramLaw)
    (G : ∀ s : ℕ, GeometricFibreChart (TM s).K.val.toRingHom ((D₀ s).model (law s)) (P.E s))
    (hvac : ∀ s : ℕ, (G s).chart.sectionFunction (D₀ s).section = (TM s).F_vac)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D₀ s) (G s).uniformization)
    (J : FractionalIdeal (nonZeroDivisors (𝓞 P.F)) P.F) (hJ : J ≠ 0)
    (H : P.BottomCMType → ERH.VacuumDescent.SerreTensorHeight P.F)
    (hAvg : ERH.YuanZhangAveraged P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))))
    (sections : ∀ s : ℕ,
      ERH.VacuumDescent.CubicalFibreModel.ThetaModelSection P s (TM s) (H P.vacuumBottomCMType))
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)]
    (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    {s₁ : ℕ}
    (hμ_const : ∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
      avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂))
    (hμ_det : ∀ s : ℕ, s₁ ≤ s →
      ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
        2 * (H P.vacuumBottomCMType).height
            (ModuleCat.of (𝓞 P.F) (ERH.VacuumDescent.halfIdealModule P s)) +
          (1 / 2 : ℝ) * Real.log ((NumberField.discr (P.E s)).natAbs : ℝ) -
          (Module.finrank P.F (P.E s) : ℝ) / 2 *
            Real.log (((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ)))
    (hcharts : ∀ s : ℕ, s₁ ≤ s →
      HasMarkedConjugateCharts (TM s) (G s) (F s) (μ_emb s) (powers s).relativeDimension) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper :=
  ERH.ConjugateDatum.eventually_hasOneSidedConjugateDatum_of_rawShimura_detHeight_and_cubicalSections
    TM J hJ H hAvg sections F μ_emb hμ_const hμ_det
    (fun s hs ↦ rawOneSidedCMThetaConjugation_of_cmMarked_charts (TM s) (law s) (G s) (F s)
      (μ_emb s) (D₀ s).isSection (hvac s) (powers s) (hcharts s hs))

/-- **Zero-`ThetaModelSection`, zero-`h_prim` eventual-stage `HasOneSidedConjugateDatum` caller
directly matching `carbon-5` / `carbon-7` Wave 19 (`FirstMapVacuumBound`):**
Consumes `hq`-free `HasMarkedConjugateCharts` from some stage `s₁` on together with `hμ_avg`,
producing `∃ s₀, ∀ s ≥ s₀, ERH.HasOneSidedConjugateDatum P s (TM s).s_upper` directly through
`ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura`. -/
theorem eventually_hasOneSidedConjugateDatum_of_cmMarked_charts
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k}
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D₀ : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (law : ∀ s : ℕ, (D₀ s).line.picClass.ParallelogramLaw)
    (G : ∀ s : ℕ, GeometricFibreChart (TM s).K.val.toRingHom ((D₀ s).model (law s)) (P.E s))
    (hvac : ∀ s : ℕ, (G s).chart.sectionFunction (D₀ s).section = (TM s).F_vac)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D₀ s) (G s).uniformization)
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)]
    (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    {s₁ : ℕ}
    (hμ_avg : ∀ s : ℕ, s₁ ≤ s → ∀ τ : P.Φ s,
      avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) = -Real.log (P.bigOmega s))
    (hcharts : ∀ s : ℕ, s₁ ≤ s →
      HasMarkedConjugateCharts (TM s) (G s) (F s) (μ_emb s) (powers s).relativeDimension) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper :=
  ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile TM) F μ_emb hμ_avg
    (fun s hs ↦ rawOneSidedCMThetaConjugation_of_cmMarked_charts (TM s) (law s) (G s) (F s)
      (μ_emb s) (D₀ s).isSection (hvac s) (powers s) (hcharts s hs))

end ERH.IntrinsicWeil

end
