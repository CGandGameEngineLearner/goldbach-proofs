import New.Derivatives.Divisibility.CartierKernelComponent
import Lib.CM.UniformizedKernelFibre

/-! # The strict Cartier law on the marked group and its special fibre -/

noncomputable section

open New New.MarkedFrame MvPowerSeries AlgebraicGeometry CategoryTheory PointFn AddMonObj
open scoped Classical MonoidalCategory

namespace ERH.CMCartierParameters

/-- Étale coordinates pull back along the chosen Cartesian square. Both
existence and uniqueness of the infinitesimal lifts use that square. -/
theorem etaleChart_on_fibre {X Y S T : Scheme.{0}} {f : X ⟶ S} {b : T ⟶ S}
    {g : Y ⟶ T} {j : Y ⟶ X} (H : IsPullback j g f b)
    {I : Type} {V : X.Opens} {z : I → Γ(X, V)} (hz : IsEtaleChart f V z) :
    IsEtaleChart g (j ⁻¹ᵁ V) (fun i ↦ j.appLE V _ le_rfl (z i)) := by
  intro C D ψ hψ t x l hx hxt hl
  have compat : (x ≫ j) ≫ f = Spec.map ψ ≫ t ≫ b := by
    rw [Category.assoc, H.w, ← Category.assoc, hxt, Category.assoc]
  have coord {R : CommRingCat} {v : Spec R ⟶ Y} (hv : LandsIn v (j ⁻¹ᵁ V)) (i : I) :=
    ofSection_appLE j le_rfl (z i) hv
  obtain ⟨u, ⟨hu, hc⟩, huniq⟩ := hz (x ≫ j) l (landsIn_preimage.mp hx) compat (by
    funext i; exact (congrFun hl i).trans (coord hx i))
  let v : Over.mk t ⟶ Over.mk g := Over.homMk (H.lift u.left t u.w) (H.lift_snd ..)
  have hvj : v.left ≫ j = u.left := H.lift_fst ..
  have hv : Spec.map ψ ≫ v.left = x := by
    apply H.hom_ext
    · rw [Category.assoc, hvj, hu]
    · exact (Category.assoc _ _ _).trans ((congrArg (Spec.map ψ ≫ ·) (show v.left ≫ g = t from v.w)).trans hxt.symm)
  refine ⟨v, ⟨hv, funext (fun i ↦ (coord (hψ.landsIn_of_comp (hv.symm ▸ hx)) i).trans
    (hvj.symm ▸ congrFun hc i))⟩, ?_⟩
  rintro v' ⟨hred, hcoords⟩
  have hin := hψ.landsIn_of_comp (hred.symm ▸ hx)
  let u' : Over.mk (t ≫ b) ⟶ Over.mk f := Over.homMk (v'.left ≫ j) (by
    change (v'.left ≫ j) ≫ f = t ≫ b
    rw [Category.assoc, H.w, ← Category.assoc, show v'.left ≫ g = t from v'.w])
  have he : u' = u := huniq u' ⟨by change Spec.map ψ ≫ v'.left ≫ j = _; rw [← Category.assoc, hred],
    funext (fun i ↦ (coord hin i).symm.trans (congrFun hcoords i))⟩
  apply Over.OverMorphism.ext
  exact H.hom_ext ((congrArg CommaMorphism.left he).trans hvj.symm) (v'.w.trans v.w.symm)

variable {I O : Type} [Fintype I] [CommRing O] [ValuativeArc O]
    {A : Over (Spec (CommRingCat.of O))} [IsAbelianScheme A] {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- A diagonal action on the analytic uniformisation pulls its Taylor point
back by the same diagonal substitution on the formal Lie variables. -/
theorem taylorPoint_diagonal {S : Scheme.{0}} {e : (I → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ S)}
    {x : Spec (CommRingCat.of (MvPowerSeries I ℂ)) ⟶ S} (hx : IsTaylorPoint e x)
    (f : S ⟶ S) (a : I → ℂ) (he : ∀ w, e (a * w) = e w ≫ f) :
    specMap (rescale a) ≫ x = x ≫ f := by
  apply IsTaylorPoint.unique (e := fun w ↦ e w ≫ f) _ (hx.comp_hom _)
  intro V h0
  have h₀ : LandsIn (e 0) V := by
    have he₀ : e 0 = e 0 ≫ f := by simpa only [mul_zero] using he 0
    exact he₀.symm ▸ h0
  refine ⟨(hx h₀).1.comp _, fun g hg v ↦ ?_⟩
  rw [hg (CommRingCat.ofHom (rescale a)) x (hx h₀).1]
  have hl (f : MvPowerSeries I ℂ) :
      alongLine v (rescale a f) = alongLine (a * v) f := by
    simp [alongLine, rescale_rescale, Pi.mul_def]
  change alongLine v (rescale a (g _ x)) = _
  rw [hl, (hx h₀).2 g hg]
  congr 1
  funext w
  rw [show w • (a * v) = a * (w • v) by ext i; simp [mul_left_comm], he]

/-- On the Taylor point of the exponential, integer multiplication is
scalar rescaling of the Lie coordinates. -/
theorem taylorPoint_nsmul (U : Uniformisation A (I → ℂ))
    (t : I → ℂ) {x : Spec (CommRingCat.of (MvPowerSeries I ℂ)) ⟶ A.left}
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x) (n : ℕ) :
    specMap (rescale (fun _ : I ↦ (n : ℂ))) ≫ x = x ≫ (n • 𝟙 A).left := by
  let e (w : I → ℂ) := atGeneric U.expMap (t * w)
  have he (w : I → ℂ) : e ((n : ℂ) • w) = e w ≫ (n • 𝟙 A).left := by
    have heq : t * ((n : ℂ) • w) = n • (t * w) := by
      ext i
      simp [Pi.mul_apply, Pi.smul_apply, nsmul_eq_mul, mul_left_comm]
    change atGeneric U.expMap (t * ((n : ℂ) • w)) = _
    rw [heq, atGeneric, map_nsmul]
    simp [e, atGeneric, ← Over.comp_left, comp_nsmul]
  exact taylorPoint_diagonal hx _ _ he

/-- The integral action of an endomorphism in the algebraic étale chart.
The diagonal entries need only describe its action on the exponential.
The integral series is the centered coordinate of the endomorphism on the
actual formal point. -/
theorem chartParam_rescale_of_endomorphism
    (U : Uniformisation A (I → ℂ)) (t : I → ℂ) {V : A.left.Opens} {z : I → Γ(A.left, V)}
    (β : O →+* valRingCp p) (hV : IsAffineOpen V) (hz : IsEtaleChart A.hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ A).left V)
    (hβ : ∀ a : O, (β a : ℂ_[p]) = ιₚ (algebraMap O ℂ a))
    {x : Spec (CommRingCat.of (MvPowerSeries I ℂ)) ⟶ A.left}
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x)
    {v : Spec (CommRingCat.of (MvPowerSeries I (valRingCp p))) ⟶ A.left}
    (hb : v ≫ A.hom = specMap ((MvPowerSeries.C : valRingCp p →+* MvPowerSeries I (valRingCp p)).comp β))
    (hv : LandsIn v V) (hc : ∀ i, ofSection (z i) _ v =
      MvPowerSeries.C (ofSection (z i) _ (integralZero (A := A) β)) + X i)
    (hzero : specMap (MvPowerSeries.constantCoeff : MvPowerSeries I (valRingCp p) →+* valRingCp p) ≫ v = integralZero (A := A) β)
    (f : A.left ⟶ A.left) (a : I → ℂ)
    (hf : integralZero (A := A) β ≫ f = integralZero (A := A) β)
    (ha : ∀ w, atGeneric U.expMap (t * (a * w)) = atGeneric U.expMap (t * w) ≫ f)
    (i : I) : rescale (fun j ↦ ιₚ (a j)) (chartParam z β x i) =
      (seriesToCp (ofSection (z i) _ (v ≫ f) -
       MvPowerSeries.C (ofSection (z i) _ (integralZero (A := A) β)))).subst (chartParam z β x) := by
  let g (j : I) := ofSection (z j)
  let c (j : I) := g j _ (integralZero (A := A) β)
  have h0x : LandsIn (atGeneric U.expMap (t * (0 : I → ℂ))) V := by
    rw [mul_zero, atGeneric_expMap_zero]; exact h₀.comp _
  have hxV := (hx h0x).1
  have hxf : LandsIn (x ≫ f) V := taylorPoint_diagonal hx f a ha ▸ hxV.comp _
  have hvf : LandsIn (v ≫ f) V := by
    apply New.MarkedFrame.landsIn_of_constantCoeff
    rw [← Category.assoc, hzero, hf]
    exact h₀.comp _
  obtain ⟨hT, he⟩ := exists_compare_chartParam (U := U) (t := t) hV hz h₀ hβ hx hb hv hc hzero
  let T := chartParam z β x
  let L (j : I) := g j _ (v ≫ f) - MvPowerSeries.C (c j)
  let j := i
  let ρ := coordinatePullback T hT
  have hcmp : ρ (g j _ (v ≫ f)) = MvPowerSeries.map ιₚ (g j _ (x ≫ f)) := by
    have hr := isRegularOn_ofSection (z j)
    apply (hr (CommRingCat.ofHom ρ) _ hvf).symm.trans
    apply Eq.trans _ (hr (CommRingCat.ofHom (MvPowerSeries.map ιₚ)) _ hxf)
    apply congrArg (g j _)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) he.symm).trans (Category.assoc _ _ _))
  have hxscale : g j _ (x ≫ f) = rescale a (g j _ x) := by
    rw [← taylorPoint_diagonal hx f a ha]
    exact isRegularOn_ofSection (z j) _ _ hxV
  have hρ (G : MvPowerSeries I (valRingCp p)) : ρ G = (seriesToCp G).subst T :=
    substAlgHom_apply (hasSubst_of_constantCoeff_zero hT) _
  change _ = (seriesToCp (L j)).subst T
  rw [← hρ]
  change rescale (fun i ↦ ιₚ (a i)) (MvPowerSeries.map ιₚ (g j _ x) - MvPowerSeries.C ((c j : valRingCp p) : ℂ_[p])) = ρ (L j)
  rw [show L j = g j _ (v ≫ f) - MvPowerSeries.C (c j) from rfl, map_sub ρ, hcmp, hxscale,
    show ρ (MvPowerSeries.C (c j)) = MvPowerSeries.C (c j : ℂ_[p]) from coordinatePullback_C T hT _,
    map_rescale, map_sub]
  congr 1
  rw [rescale_eq_subst, subst_C]

/-- Evaluate the actual `[p]` on the integral point cut out by the marked
étale coordinates, obtaining an integral `[p]`-multiplication series `G_p` for `chartParam z β x`. -/
theorem chartParam_rescale_prime
    (U : Uniformisation A (I → ℂ)) (t : I → ℂ) {V : A.left.Opens} {z : I → Γ(A.left, V)}
    (β : O →+* valRingCp p) (hV : IsAffineOpen V) (hz : IsEtaleChart A.hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ A).left V)
    (hβ : ∀ a : O, (β a : ℂ_[p]) = ιₚ (algebraMap O ℂ a))
    {x : Spec (CommRingCat.of (MvPowerSeries I ℂ)) ⟶ A.left}
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x)
    {v : Spec (CommRingCat.of (MvPowerSeries I (valRingCp p))) ⟶ A.left}
    (hb : v ≫ A.hom = specMap ((MvPowerSeries.C : valRingCp p →+* MvPowerSeries I (valRingCp p)).comp β))
    (hv : LandsIn v V) (hc : ∀ i, ofSection (z i) _ v =
      MvPowerSeries.C (ofSection (z i) _ (integralZero (A := A) β)) + X i)
    (hzero : specMap (MvPowerSeries.constantCoeff : MvPowerSeries I (valRingCp p) →+* valRingCp p) ≫ v = integralZero (A := A) β)
    (i : I) :
    rescale (fun _ : I ↦ (p : ℂ_[p])) (chartParam z β x i) =
      (seriesToCp (ofSection (z i) _ (v ≫ (p • 𝟙 A).left) -
        MvPowerSeries.C (ofSection (z i) _ (integralZero (A := A) β)))).subst (chartParam z β x) := by
  have act (w : I → ℂ) : atGeneric U.expMap (t * ((fun _ ↦ (p : ℂ)) * w)) =
      atGeneric U.expMap (t * w) ≫ (p • 𝟙 A).left := by
    have he : t * ((fun _ ↦ (p : ℂ)) * w) = p • (t * w) := by
      ext j
      simp [Pi.mul_apply, Pi.smul_apply, nsmul_eq_mul, mul_left_comm]
    rw [he, atGeneric, map_nsmul]
    simp [atGeneric, ← Over.comp_left, comp_nsmul]
  simpa only [map_natCast] using chartParam_rescale_of_endomorphism U t β hV hz h₀ hβ hx hb hv hc hzero
    (p • 𝟙 A).left (fun _ ↦ (p : ℂ)) (by simp [integralZero, ← Over.comp_left, comp_nsmul]) act i

section Reduction

open CommRingCat Module

local notation "κ" => IsLocalRing.ResidueField (valRingCp p)
local notation "r" => IsLocalRing.residue (valRingCp p)

omit [Fintype I] [ValuativeArc O] in
private theorem formalPoint_map_coefficients {B D : CommRingCat} (a : B ⟶ D)
    {S : Scheme.{0}} {V : S.Opens} {f : S ⟶ Spec (.of O)} {z : I → Γ(S, V)}
    (hV : IsAffineOpen V) (hz : IsEtaleChart f V z) (b : of O ⟶ B)
    (x₀ : Spec B ⟶ S) (h₀ : LandsIn x₀ V) (hbase : x₀ ≫ f = Spec.map b)
    (u : Spec (of (MvPowerSeries I B)) ⟶ S) (hu : LandsIn u V)
    (hub : u ≫ f = Spec.map (b ≫ ofHom MvPowerSeries.C))
    (huc : ∀ i, ofSection (z i) _ u = C (ofSection (z i) B x₀) + X i)
    (hu₀ : specMap (MvPowerSeries.constantCoeff : MvPowerSeries I B →+* B) ≫ u = x₀)
    (v : Spec (of (MvPowerSeries I D)) ⟶ S) (hv : LandsIn v V)
    (hvb : v ≫ f = Spec.map ((b ≫ a) ≫ ofHom MvPowerSeries.C))
    (hvc : ∀ i, ofSection (z i) _ v = C (ofSection (z i) D (Spec.map a ≫ x₀)) + X i)
    (hv₀ : specMap (MvPowerSeries.constantCoeff : MvPowerSeries I D →+* D) ≫ v = Spec.map a ≫ x₀) :
    v = specMap (MvPowerSeries.map a.hom) ≫ u := by
  let ρ : MvPowerSeries I B →+* MvPowerSeries I D := MvPowerSeries.map a.hom
  obtain ⟨_, _, uniq⟩ := existsUnique_formalPoint hV hz (b := b ≫ a)
    (show (Spec.map a ≫ x₀) ≫ f = Spec.map (b ≫ a) by rw [Category.assoc, hbase, Spec.map_comp])
    (h₀.comp _)
  apply (uniq v ⟨hvb, hv, hvc, hv₀⟩).trans
  symm
  apply uniq
  refine ⟨?_, hu.comp _, ?_, ?_⟩
  · rw [Category.assoc, hub, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro t
    change MvPowerSeries.map a.hom (C (b t)) = C (a (b t))
    simp only [MvPowerSeries.map_C]
  · intro i
    rw [isRegularOn_ofSection (z i) (ofHom ρ) _ hu,
      isRegularOn_ofSection (z i) a _ h₀, huc]
    change ρ (C _ + X i) = _
    simp only [ρ, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X]
  · rw [← Category.assoc, ← Spec.map_comp, ← hu₀, ← Category.assoc, ← Spec.map_comp]
    apply congrArg (· ≫ u)
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    change constantCoeff (MvPowerSeries.map a.hom s) = a (constantCoeff s)
    rw [constantCoeff_map]

omit [PadicPlace p] [Fintype I] [ValuativeArc O] in
/-- The centered formal coordinates of a multiple on the closed fibre are
the reductions of those on the integral model. The étale lifting property
compares the same pointed formal sections in every residue degree. -/
theorem specialFibre_nsmul_coordinates (β : O →+* valRingCp p)
    {V : A.left.Opens} {z : I → Γ(A.left, V)} (hV : IsAffineOpen V) (hz : IsEtaleChart A.hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec (of O))) ⟶ A).left V)
    {v : Spec (of (MvPowerSeries I (valRingCp p))) ⟶ A.left}
    (hb : v ≫ A.hom = specMap ((C : valRingCp p →+* MvPowerSeries I (valRingCp p)).comp β))
    (hv : LandsIn v V) (hc : ∀ i, ofSection (z i) _ v = C (ofSection (z i) _ (integralZero (A := A) β)) + X i)
    (hzero : specMap (MvPowerSeries.constantCoeff : MvPowerSeries I (valRingCp p) →+* valRingCp p) ≫ v =
      integralZero (A := A) β)
    {A₀ : Over (Spec (of κ))} [AddObj A₀] [ModuleObj ℤ A₀]
    {j : (Over.map (specMap ((IsLocalRing.residue (valRingCp p)).comp β))).obj A₀ ⟶ A}
    (H : IsGroupBaseChange (R := ℤ) (specMap ((IsLocalRing.residue (valRingCp p)).comp β)) j)
    (x : specOver κ (MvPowerSeries I κ) ⟶ A₀) (hx : LandsIn x.left (j.left ⁻¹ᵁ V))
    (hx₀ : specOver.map (originMap I κ) ≫ x = 0)
    (hxz : ∀ i, ofSection (j.left.appLE V _ le_rfl (z i)) _ x.left =
      C (ofSection (j.left.appLE V _ le_rfl (z i)) _ (0 : specOver κ κ ⟶ A₀).left) + X i)
    (n : ℕ) (i : I) :
    ofSection (j.left.appLE V _ le_rfl (z i)) _ (n • x).left -
      C (ofSection (j.left.appLE V _ le_rfl (z i)) _ (0 : specOver κ κ ⟶ A₀).left) =
    MvPowerSeries.map r (ofSection (z i) _ (v ≫ (n • 𝟙 A).left) -
      C (ofSection (z i) _ (integralZero (A := A) β))) := by
  let Z := (0 : specOver κ κ ⟶ A₀).left
  let x₀ := integralZero (A := A) β
  have hzj : Z ≫ j.left = specMap r ≫ x₀ := by
    have h := congrArg CommaMorphism.left (map_zero (H.pointEquiv (T := specOver κ κ)))
    change Z ≫ j.left = _ at h
    rw [h, show x₀ = specMap β ≫ (0 : 𝟙_ (Over _) ⟶ A).left from rfl, ← Category.assoc, ← Spec.map_comp]
    simp [Hom.zero_def, specOver]
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  have hZ : LandsIn Z (j.left ⁻¹ᵁ V) := landsIn_preimage.mpr (hzj.symm ▸ (h₀.comp _).comp _)
  have zc (i : I) : ofSection (j.left.appLE V _ le_rfl (z i)) _ Z = r (ofSection (z i) _ x₀) := by
    rw [ofSection_appLE j.left _ _ hZ, hzj]
    exact isRegularOn_ofSection (z i) (ofHom r) _ (h₀.comp _)
  have hpnt : x.left ≫ j.left = specMap (MvPowerSeries.map r) ≫ v := by
    apply formalPoint_map_coefficients (ofHom r) hV hz (ofHom β) x₀ (h₀.comp _) (by simp [x₀, integralZero]) v hv hb hc hzero _
      (landsIn_preimage.mp hx)
    · rw [Category.assoc, H.isPullback.w, ← Category.assoc, x.w]
      change Spec.map (ofHom (algebraMap κ (MvPowerSeries I κ))) ≫ specMap ((IsLocalRing.residue (valRingCp p)).comp β) = _
      rw [← Spec.map_comp]
      rfl
    · intro i
      rw [← ofSection_appLE j.left le_rfl _ hx, hxz, ← hzj, ← ofSection_appLE j.left le_rfl _ hZ]
    · rw [← Category.assoc, ← hzj]
      exact congrArg (· ≫ j.left) (congrArg CommaMorphism.left hx₀)
  have hnx : (n • x).left ≫ j.left = (specMap (MvPowerSeries.map r) ≫ v) ≫ (n • 𝟙 A).left := by
    have hm := congrArg CommaMorphism.left (map_nsmul H.pointEquiv n x)
    change (n • x).left ≫ j.left = (n • H.pointEquiv x).left at hm
    rw [hm, ← show H.pointEquiv x ≫ (n • 𝟙 A) = n • H.pointEquiv x by simp [comp_nsmul]]
    change (x.left ≫ j.left) ≫ _ = _
    rw [hpnt]
  have hnv : LandsIn (v ≫ (n • 𝟙 A).left) V := by
    apply New.MarkedFrame.landsIn_of_constantCoeff
    rw [← Category.assoc, hzero]
    simpa [integralZero, ← Over.comp_left, comp_nsmul] using (h₀.comp (specMap β))
  have hnxV : LandsIn (n • x).left (j.left ⁻¹ᵁ V) := by
    rw [landsIn_preimage, hnx, Category.assoc]; exact hnv.comp _
  rw [ofSection_appLE j.left _ _ hnxV, hnx, Category.assoc, zc]
  have he := isRegularOn_ofSection (z i) (ofHom (MvPowerSeries.map r : MvPowerSeries I (valRingCp p) →+* MvPowerSeries I κ)) _ hnv
  rw [he, map_sub, MvPowerSeries.map_C]
  rfl

/-- Construct the integral `[p]`-multiplication series `G_p` on the marked étale chart and bound
its special-fibre quotient dimension by `p ^ markedOrbitHeight E p` using the period rank and the
distinct geometric torsion points of the closed fibre. -/
theorem exists_primeLaw_degree_of_specialFibre
    {E : Type} [Field E] [CMType E]
    (U : Uniformisation A (I → ℂ)) (t : I → ℂ)
    {V : A.left.Opens} {z : I → Γ(A.left, V)} (β : O →+* valRingCp p)
    (hV : IsAffineOpen V) (hz : IsEtaleChart A.hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec (of O))) ⟶ A).left V)
    (hβ : ∀ a : O, (β a : ℂ_[p]) = ιₚ (algebraMap O ℂ a))
    {x : Spec (of (MvPowerSeries I ℂ)) ⟶ A.left}
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x)
    {A₀ : Over (Spec (of κ))} [AddObj A₀] [ModuleObj ℤ A₀]
    {j : (Over.map (specMap ((IsLocalRing.residue (valRingCp p)).comp β))).obj A₀ ⟶ A}
    (H : IsGroupBaseChange (R := ℤ) (specMap ((IsLocalRing.residue (valRingCp p)).comp β)) j)
    (hdim : finrank ℂ (I → ℂ) * 2 = finrank ℚ E)
    {J : Type} [Fintype J] (y : J → (specOver κ κ ⟶ A₀))
    (hy : Function.Injective y) (hkill : ∀ a, y a ≫ (p • 𝟙 A₀) = 0)
    (hcard : p ^ (finrank ℚ E - markedOrbitHeight E p) ≤ Fintype.card J) :
    ∃ G_p : I → MvPowerSeries I (valRingCp p),
      (∀ i, rescale (fun _ : I ↦ (p : ℂ_[p])) (chartParam z β x i) =
        (seriesToCp (G_p i)).subst (chartParam z β x)) ∧
      let Q := MvPowerSeries I κ ⧸ Ideal.span (Set.range fun i ↦ (G_p i).map (IsLocalRing.residue (valRingCp p)))
      FiniteDimensional κ Q ∧ finrank κ Q ≤ p ^ markedOrbitHeight E p := by
  obtain ⟨S₀, i₀, K, hdegree⟩ := CMGoodReduction.exists_nsmul_fibre_degree U
    (Fact.out (p := p.Prime)).ne_zero ((IsLocalRing.residue (valRingCp p)).comp β) H
  rw [hdim] at hdegree
  let x₀ := integralZero (A := A) β
  have hbase : x₀ ≫ A.hom = specMap β := by
    change (specMap β ≫ (0 : 𝟙_ (Over _) ⟶ A).left) ≫ A.hom = _
    simp
  obtain ⟨v, ⟨hb, hv, hc, hzero⟩, -⟩ := existsUnique_formalPoint hV hz (b := ofHom β) hbase (h₀.comp _)
  let L (i : I) := ofSection (z i) _ (v ≫ (p • 𝟙 A).left) - C (ofSection (z i) _ x₀)
  have hGp (i : I) : rescale (fun _ : I ↦ (p : ℂ_[p])) (chartParam z β x i) =
      (seriesToCp (L i)).subst (chartParam z β x) :=
    chartParam_rescale_prime U t β hV hz h₀ hβ hx hb hv hc hzero i
  have : IsAffineHom j.left := CategoryTheory.MorphismProperty.of_isPullback H.isPullback.flip inferInstance
  let z' (i : I) := j.left.appLE V _ le_rfl (z i)
  have hz₀ : LandsIn (0 : specOver κ κ ⟶ A₀).left (j.left ⁻¹ᵁ V) := by
    apply landsIn_preimage.mpr
    change LandsIn (H.pointEquiv (0 : specOver κ κ ⟶ A₀)).left V
    rw [map_zero]
    exact h₀.comp _
  refine ⟨L, hGp, ?_⟩
  apply formalKernelDegree_of_specialFibre (E := E) K (hV.preimage _) (z := z')
    (etaleChart_on_fibre H.isPullback hz) hz₀ L _ hdegree.le y hy hkill hcard
  intro u hu₀ huV huc i
  exact sub_eq_iff_eq_add'.mp (specialFibre_nsmul_coordinates β hV hz h₀ hb hv hc hzero H u huV hu₀ huc p i)


end Reduction

end ERH.CMCartierParameters
