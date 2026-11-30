import New.Derivatives.Vacuum.MarkedSignedCommutator

/-!
# The Riemann form on division points of a conjugate abelian variety

Let `Y` be a complex abelian variety with a line bundle `N` satisfying the parallelogram law, and
`D` its conjugate by a ring homomorphism `σ : ℂ → ℂ` (`f : D ⟶ Y` over `Spec σ`, a base change of
group objects). Let `u`, `v` be uniformisations of `Y`, `D`, with Appell–Humbert forms `B_Y` for
`N` and `B_D` for the conjugate line bundle `N_D = f^*N` (analytic frames with their automorphy, as
produced by `exists_frame_of_parallelogram`). For `n`-division points `u(a)`, `u(b)` of `Y` and
points `a'`, `b'` above their conjugates,

`exp(2πi · n · E_D(a', b')) = σ(exp(2πi · n · E_Y(a, b)))`   (`power_riemannPhase_conj`).

In particular two division points commute for `N^n` if and only if their conjugates commute for
the conjugate line bundle (`power_riemannPhase_conj_eq_one_iff`): the conjugate of the radical of
the commutator pairing is the radical. This is step 3 of the chain for duality at every embedding
(`erh/designs/t4-p1-dual-model-and-hodge-pairing-erh-14.md` §20); the proof is Team C's
`exists_fibreCommutator_of_torsion`, `HasFibreCommutator.pull` and
`power_riemannPhase_of_fibreCommutator`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry New New.Variety New.Space Complex
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

/-- The pull-back of a tensor power is the tensor power of the pull-back. -/
theorem LineBundle.pull_pow' {X Y : Scheme} {I : Type} (L : LineBundle X I) (f : Y ⟶ X) (n : ℕ) :
    (L.pow n).pull f = (L.pull f).pow n := by
  apply LineBundle.ext
  · funext i
    apply SetLike.coe_injective
    simp [LineBundle.pow, TopologicalSpace.Opens.coe_iInf, Set.preimage_iInter]
  · funext i j R t
    simp [LineBundle.pow, PointFn.pull, Finset.prod_apply]

variable {Y D : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Y] [AddObj D]
    [ModuleObj ℤ Y] [ModuleObj ℤ D] {I : Type} {N : LineBundle Y.left I}
    {V W : Type} [FinComplexSpace V] [FinComplexSpace W]

/-- **The Riemann phase on conjugate division points is the conjugate of the Riemann phase.** -/
theorem power_riemannPhase_conj (par : N.picClass.ParallelogramLaw) (σ : ℂ →+* ℂ)
    {f : (Over.map (specMap σ)).obj D ⟶ Y} (H : IsGroupBaseChange (R := ℤ) (specMap σ) f)
    (u : Uniformisation Y V) (v : Uniformisation D W)
    (FY : AnalyticPowerFrame N (atGeneric (O := ℂ) u.expMap) 1)
    {BY : RealComplexForm V} {χY : V → ℂ} (dataY : IsAppellHumbert (L := u.lattice) BY χY)
    (shiftY : ∀ l ∈ u.lattice, ∀ z i, LandsIn (atGeneric (O := ℂ) u.expMap z) (N.opens i) →
      FY.value (z + l) i = χY l * exp (BY l z + BY l l / 2) * FY.value z i)
    {ND : LineBundle D.left I} (hND : ND = N.pull f.left)
    (FD : AnalyticPowerFrame ND (atGeneric (O := ℂ) v.expMap) 1)
    {BD : RealComplexForm W} {χD : W → ℂ} (dataD : IsAppellHumbert (L := v.lattice) BD χD)
    (shiftD : ∀ l ∈ v.lattice, ∀ z i,
      LandsIn (atGeneric (O := ℂ) v.expMap z) (ND.opens i) →
      FD.value (z + l) i = χD l * exp (BD l z + BD l l / 2) * FD.value z i)
    {n : ℕ} {a b : V} {a' b' : W} (ha : n • u.expMap a = 0) (hb : n • u.expMap b = 0)
    (ha' : v.expMap a' = H.pullSection (u.expMap a))
    (hb' : v.expMap b' = H.pullSection (u.expMap b)) :
    (n • BD).riemannPhase a' b' = σ ((n • BY).riemannPhase a b) := by
  obtain ⟨c, hc⟩ := exists_fibreCommutator_of_torsion (m := n) par ha hb
  have hY := power_riemannPhase_of_fibreCommutator u FY dataY shiftY n hc
  have hD := hc.pull σ H
  rw [LineBundle.pull_pow', ← ha', ← hb', ← hND] at hD
  have hD' := power_riemannPhase_of_fibreCommutator v FD dataD shiftD n hD
  rw [← hD', hY]

/-- **Conjugation preserves the commutation of division points.** -/
theorem power_riemannPhase_conj_eq_one_iff (par : N.picClass.ParallelogramLaw) (σ : ℂ →+* ℂ)
    {f : (Over.map (specMap σ)).obj D ⟶ Y} (H : IsGroupBaseChange (R := ℤ) (specMap σ) f)
    (u : Uniformisation Y V) (v : Uniformisation D W)
    (FY : AnalyticPowerFrame N (atGeneric (O := ℂ) u.expMap) 1)
    {BY : RealComplexForm V} {χY : V → ℂ} (dataY : IsAppellHumbert (L := u.lattice) BY χY)
    (shiftY : ∀ l ∈ u.lattice, ∀ z i, LandsIn (atGeneric (O := ℂ) u.expMap z) (N.opens i) →
      FY.value (z + l) i = χY l * exp (BY l z + BY l l / 2) * FY.value z i)
    {ND : LineBundle D.left I} (hND : ND = N.pull f.left)
    (FD : AnalyticPowerFrame ND (atGeneric (O := ℂ) v.expMap) 1)
    {BD : RealComplexForm W} {χD : W → ℂ} (dataD : IsAppellHumbert (L := v.lattice) BD χD)
    (shiftD : ∀ l ∈ v.lattice, ∀ z i,
      LandsIn (atGeneric (O := ℂ) v.expMap z) (ND.opens i) →
      FD.value (z + l) i = χD l * exp (BD l z + BD l l / 2) * FD.value z i)
    {n : ℕ} {a b : V} {a' b' : W} (ha : n • u.expMap a = 0) (hb : n • u.expMap b = 0)
    (ha' : v.expMap a' = H.pullSection (u.expMap a))
    (hb' : v.expMap b' = H.pullSection (u.expMap b)) :
    (n • BD).riemannPhase a' b' = 1 ↔ (n • BY).riemannPhase a b = 1 := by
  rw [power_riemannPhase_conj par σ H u v FY dataY shiftY hND FD dataD shiftD ha hb ha' hb']
  constructor
  · intro h
    exact σ.injective (h.trans (map_one σ).symm)
  · intro h
    rw [h, map_one]

end ERH.VacuumDescent.CubicalFibreModel
