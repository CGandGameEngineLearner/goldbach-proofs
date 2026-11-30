import New.Derivatives.Vacuum.MarkedTraceOneGraph
import Lib.Shimura.ArcExtension

/-! # Reading all integral deck translates in a signed analytic frame -/

noncomputable section
open CategoryTheory AlgebraicGeometry New New.Variety Complex
open Filter Topology
open scoped MonoidalCategory
namespace ERH.VacuumDescent.CubicalFibreModel

variable {V R I : Type} [FinComplexSpace V] [CommRing R] [ValuativeArc R]
    {A : Over (Spec (.of R))} [IsAbelianScheme A] (U : Uniformisation A V)
    {L : LineBundle A.left I} {B : RealComplexForm V} {χ : V → ℂ}

/-- The period law of a single nonzero entire section determines the period
law of its analytic trivialization at every point, also at its zeros. -/
theorem AnalyticPowerFrame.period_of_nonzeroSection
    (F : AnalyticPowerFrame L (atGeneric U.expMap) 1) (v : L.H0 R) (g : V → ℂ)
    (hol : ∀ z, AnalyticAt ℂ g z) (nz : g ≠ 0)
    (eval : ∀ z i, LandsIn (atGeneric U.expMap z) (L.opens i) →
      g z = F.value z i * v.val i _ (atGeneric U.expMap z))
    (l : V) (period : ∀ z, atGeneric U.expMap (z+l) = atGeneric U.expMap z)
    (m : V → ℂ) (continuous : Continuous m) (automorphy : ∀ z, g (z+l) = m z * g z) :
    ∀ z i, LandsIn (atGeneric U.expMap z) (L.opens i) → F.value (z+l) i = m z * F.value z i := by
  intro z i hi
  have near := (U.holomorphicAt z (L.regular i i) (landsIn_inf.mpr ⟨hi,hi⟩)).1
  have freq : ∃ᶠ w in 𝓝 z, g w ≠ 0 := by
    by_contra! zero
    apply nz
    funext w
    exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun x _ ↦ hol x) isPreconnected_univ (Set.mem_univ z) zero (Set.mem_univ w)
  have f₁ : ContinuousAt (fun w ↦ F.value (w+l) i) z :=
    (F.analytic (z+l) i ((period z).symm ▸ hi)).continuousAt.comp (f := fun w : V ↦ w+l) (continuousAt_id.add continuousAt_const)
  have f₂ : ContinuousAt (fun w ↦ m w * F.value w i) z := continuous.continuousAt.mul (F.analytic z i hi).continuousAt
  apply tendsto_nhds_unique_of_frequently_eq f₁ f₂
  apply (freq.and_eventually near).mono
  rintro w ⟨nonzero,inside⟩
  have hw := (landsIn_inf.mp inside).1
  have occupation : v.val i _ (atGeneric U.expMap w) ≠ 0 :=
    right_ne_zero_of_mul ((eval w i hw).symm ▸ nonzero)
  apply mul_right_cancel₀ occupation
  have eq := automorphy w
  rw [eval (w+l) i ((period w).symm ▸ hw),period w,eval w i hw,←mul_assoc] at eq
  exact eq

/-- A signed trivialization with Appell–Humbert periods compares any integral
lift of translation with the analytic theta shift by one scalar on every
section, including sections with zeros on the points of interest. -/
theorem AnalyticPowerFrame.translation_scalar
    (F : AnalyticPowerFrame L (atGeneric U.expMap) 1)
    (symmRe : ∀ a b, (B a b).re = (B b a).re)
    (unitχ : ∀ l ∈ U.lattice, ‖χ l‖ = 1)
    (period : ∀ l ∈ U.lattice, ∀ z i, LandsIn (atGeneric U.expMap z) (L.opens i) →
      F.value (z+l) i = χ l * exp (B l z + B l l / 2) * F.value z i)
    (read : L.H0 R → V → ℂ)
    (eval : ∀ s z i, LandsIn (atGeneric U.expMap z) (L.opens i) →
      read s z = F.value z i * s.val i _ (atGeneric U.expMap z))
    (a : V) (φ : Module.End R (L.H0 R)) (lift : IsTranslationLift L (U.expMap a) φ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ s, read (φ s) = c • B.thetaShift a (read s) := by
  let t := atGeneric U.expMap
  let f := (translation (U.expMap a)).left
  have fa (z : V) : t (z+a) = t z ≫ f := U.atGeneric_add a z
  have lands (z : V) (i : I) (h : LandsIn (t z) ((L.pull f).opens i)) :
      LandsIn (atGeneric U.expMap (z+a)) (L.opens i) := by
    change LandsIn (t (z+a)) _
    rw [fa]
    exact landsIn_preimage.mp h
  let S : AnalyticPowerFrame (L.pull f) t 1 :=
    { value := fun z i ↦ exp (-(B a z + B a a / 2)) * F.value (z+a) i
      unit := fun z i hi ↦ mul_ne_zero (exp_ne_zero _) (F.unit _ _ (lands z i hi))
      analytic := fun z i hi ↦ (((B a).analyticAt z).add analyticAt_const).neg.cexp.mul
        ((F.analytic _ _ (lands z i hi)).comp (f := fun w : V ↦ w+a) (analyticAt_id.add analyticAt_const))
      changeChart := fun z i j hi hj ↦ by
        rw [mul_assoc]
        exact congrArg (exp (-(B a z + B a a / 2)) * ·) (by
          simpa only [LineBundle.pull_transition,PointFn.pull,← fa] using
            F.changeChart (z+a) i j (lands z i hi) (lands z j hj)) }
  let Q := F.tensor S.dual
  obtain ⟨w,frame,values⟩ := lift
  have ratio (z l : V) (hl : l ∈ U.lattice) (i : I × I)
      (hi : LandsIn (t z) ((L.mul (L.pull f).inv).opens i)) : ‖Q.value (z+l) i‖ = ‖Q.value z i‖ := by
    obtain ⟨hx,hy⟩ := landsIn_inf.mp hi
    have hy' : LandsIn (t (z+a)) (L.opens i.2) := (fa z).symm ▸ landsIn_preimage.mp hy
    have Sval : S.value (z+l) i.2 =
        (χ l * exp (B l z + B l l / 2)) * exp (B l a - B a l) * S.value z i.2 := by
      change exp (-(B a (z+l) + _)) * F.value ((z+l)+a) _ = _ * (exp (-(B a z + _)) * _)
      rw [add_right_comm z l a,period l hl (z+a) _ hy',map_add,map_add]
      simp only [exp_add, exp_neg, exp_sub]
      field_simp
    have along : ‖exp (B l a - B a l)‖ = 1 := by simp [Complex.norm_exp, symmRe l a]
    change ‖F.value (z+l) i.1 * (S.value (z+l) i.2)⁻¹‖ = ‖F.value z i.1 * (S.value z i.2)⁻¹‖
    rw [period l hl z _ hx,Sval]
    simp only [norm_mul,norm_inv,along,mul_one,unitχ l hl,one_mul]
    field_simp
  obtain ⟨c,nz,scaled⟩ := Q.constant_of_periodic_norm U.lattice U.holomorphicAt
    (fun z l hl ↦ U.atGeneric_add_of_mem l hl z) ratio frame
  refine ⟨c,nz,fun s ↦ funext fun z ↦ ?_⟩
  obtain ⟨i,hi⟩ := L.exists_landsIn (t z)
  obtain ⟨j,hj⟩ := L.exists_landsIn (t (z+a))
  have inside : LandsIn (t z) ((L.mul (L.pull f).inv).opens (i,j)) :=
    landsIn_inf.mpr ⟨hi,landsIn_preimage.mpr (fa z ▸ hj)⟩
  have scale := scaled z (i,j) inside
  change F.value z i * (S.value z j)⁻¹ * w (i,j) _ (t z) = c at scale
  have r := values s i j (.of ℂ) (t z) hi (fa z ▸ hj)
  rw [← fa z] at r
  change read (φ s) z = c * (exp (-(B a z+B a a/2)) * read s (z+a))
  rw [eval _ z i hi,eval s (z+a) j hj,r]
  change F.value z i * (w (i,j) _ (t z) * _) =
    c * (exp (-(B a z+B a a/2)) * (F.value (z+a) j * _))
  have eq : F.value z i * w (i,j) _ (t z) = c * S.value z j := by
    rw [← scale]
    field_simp [S.unit z j (landsIn_preimage.mpr (fa z ▸ hj))]
  rw [← mul_assoc,eq]
  change c * (exp _ * F.value (z+a) j) * _ = _
  ring

end ERH.VacuumDescent.CubicalFibreModel
