import New.Derivatives.Vacuum.CubicalFrameRoot

/-!
# Signed charts from the reference polarization

The normalized Poincaré graph can be formed after passing from any positive
power of the reference line to an analytic frame on the universal cover.
The multiplication formula at an even multiple applies also to a nonsymmetric
reference line. The arbitrary semicharacter of the reference disappears when
the frame is evaluated on the graph.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry New New.Space NumberField Complex

namespace ERH.VacuumDescent.CubicalFibreModel

section Multiplication

variable {R : CommRingCat} [IsLocalRing R] {A T : Over (Spec R)} [AddObj A]

/-- Mumford, *Abelian Varieties*, §6. The multiplication formula at even
multiples, with the linear and quadratic terms kept separate. -/
theorem atPoint_even_mul_of_cube {c : Pic A.left} (cube : c.CubeLaw)
    (x : T ⟶ A) (d : ℕ) :
    c.atPoint ((2 * d) • x) =
      (2 * (d : ℤ)) • c.atPoint x + ((d : ℤ) * (2 * d - 1)) • c.pairing x x := by
  have bil (y z : T ⟶ A) : c.pairing (y + z) x = c.pairing y x + c.pairing z x := by
    unfold Pic.pairing
    linear_combination (norm := abel) cube y z x
  have mul (m : ℕ) : c.pairing (m • x) x = (m : ℤ) • c.pairing x x := by
    induction m with
    | zero => simp [Pic.pairing]
    | succ m ih => rw [succ_nsmul, bil, ih]; push_cast; module
  have step (m : ℕ) : c.atPoint ((m + 1) • x) =
      c.atPoint (m • x) + c.atPoint x + (m : ℤ) • c.pairing x x := by
    have h := mul m
    rw [Pic.pairing, Variety.atPoint_zero, add_zero] at h
    rw [succ_nsmul]
    linear_combination (norm := abel) h
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 2 * (d + 1) = 2 * d + 1 + 1 by omega, step, step, ih]
    push_cast
    module

end Multiplication

variable {V : Type} [FinComplexSpace V] {Y : Scheme.{0}}
    {t : V → (Spec (CommRingCat.of ℂ) ⟶ Y)}

/-- Classes admitting an analytic frame along a fixed map, expressed using
their algebraic representatives. -/
private def framedClasses (t : V → (Spec (CommRingCat.of ℂ) ⟶ Y)) : AddSubgroup (Pic Y) where
  carrier := {c | ∃ (I : Type) (L : LineBundle Y I), L.picClass = c ∧ Nonempty (AnalyticPowerFrame L t 1)}
  zero_mem' := ⟨Unit, LineBundle.one, rfl, ⟨⟨fun _ _ ↦ 1, fun _ _ _ ↦ one_ne_zero,
    fun _ _ _ ↦ analyticAt_const, fun _ _ _ _ _ ↦ by simp⟩⟩⟩
  add_mem' := by
    rintro _ _ ⟨_, L, rfl, ⟨B⟩⟩ ⟨_, M, rfl, ⟨C⟩⟩
    exact ⟨_, L.mul M, rfl, ⟨B.tensor C⟩⟩
  neg_mem' := by
    rintro _ ⟨_, L, rfl, ⟨B⟩⟩
    exact ⟨_, L.inv, rfl, ⟨B.dual⟩⟩

variable {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A]
    {I : Type} {L : LineBundle A.left I}

/-- Even for a nonsymmetric line, a frame of a positive power has an analytic
root on the same marked cover. Pull back by multiplication by `2d`: both
coefficients in the cube formula are multiples of `d`. Division on the
universal cover supplies the initial frame, and an entire unit fixes its power. -/
theorem exists_reference_power_lift (u : Uniformisation A V) (cube : L.picClass.CubeLaw)
    {d : ℕ} (hd : d ≠ 0) {J : Type} {N : LineBundle A.left J} (cls : N.picClass = d • L.picClass)
    (B : AnalyticPowerFrame N (atGeneric (O := ℂ) u.expMap) 1) :
    ∃ F : AnalyticPowerFrame L (atGeneric (O := ℂ) u.expMap) 1,
      ∃ w : ((Fin 1 → J) × (Fin d → I)) → PointFn A.left,
        ((N.pow 1).mul (L.pow d).inv).IsFrame w ∧
        ∀ z i j, LandsIn (atGeneric (O := ℂ) u.expMap z) (N.opens i) →
          LandsIn (atGeneric (O := ℂ) u.expMap z) (L.opens j) →
            F.value z j ^ d = B.value z i * w (fun _ ↦ i, fun _ ↦ j) _ (atGeneric (O := ℂ) u.expMap z) := by
  let t := atGeneric (O := ℂ) u.expMap
  let G := framedClasses t
  let c := L.picClass
  let x := 𝟙 A
  have mult (m : ℕ) (z : V) : t (m • z) = t z ≫ (m • x).left := by
    change (u.expMap (m • z)).left = (u.expMap z ≫ (m • 𝟙 A)).left
    simp [comp_nsmul]
  have hx : c.atPoint x = c := by simp [x, Pic.atPoint]
  have hc : d • c ∈ G := ⟨J, N, cls, ⟨B⟩⟩
  have h₂ : d • c.atPoint (2 • x) ∈ G := by
    let g : V →L[ℂ] V := 2 • ContinuousLinearMap.id ℂ V
    refine ⟨J, N.pull (2 • x).left, ?_, ⟨B.pullLinear _ g (mult 2)⟩⟩
    rw [← Pic.pull_picClass, cls, map_nsmul]
    rfl
  have hpair : d • c.pairing x x ∈ G := by
    simpa only [Pic.pairing, ← two_smul ℕ x, Variety.atPoint_zero, add_zero, smul_sub, hx] using
      G.sub_mem (G.sub_mem h₂ hc) hc
  have hmul : c.atPoint ((2 * d) • x) ∈ G := by
    rw [atPoint_even_mul_of_cube cube, hx]
    have a := G.zsmul_mem hc (2 : ℤ)
    have b := G.zsmul_mem hpair (2 * (d : ℤ) - 1)
    simpa only [← natCast_zsmul, smul_smul, mul_comm (2 * (d : ℤ) - 1)] using G.add_mem a b
  obtain ⟨_, M, hM, ⟨F⟩⟩ := hmul
  obtain ⟨D, _, _, _⟩ := F.exists_transport
    (show 1 • M.picClass = 1 • (L.pull ((2 * d) • x).left).picClass by
      rw [one_nsmul, one_nsmul]; exact hM) u.holomorphicAt
  let q (z : V) := ((2 * d : ℕ) : ℂ)⁻¹ • z
  have scaled (z : V) : (2 * d) • q z = z := by
    have h : ((2 * d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by decide) hd)
    rw [← Nat.cast_smul_eq_nsmul ℂ]; exact smul_inv_smul₀ h z
  have point (z : V) : t (q z) ≫ ((2 * d) • x).left = t z :=
    (mult _ _).symm.trans (congrArg t (scaled z))
  have lands {z : V} {i : I} (h : LandsIn (t z) (L.opens i)) :
      LandsIn (t (q z)) ((L.pull ((2 * d) • x).left).opens i) :=
    landsIn_preimage.mpr ((point z).symm ▸ h)
  let D' : AnalyticPowerFrame L t 1 :=
    { value := fun z i ↦ D.value (q z) i
      unit := fun z i hi ↦ D.unit _ i (lands hi)
      analytic := fun z i hi ↦ (D.analytic _ i (lands hi)).comp
        ((analyticAt_const (v := ((2 * d : ℕ) : ℂ)⁻¹)).smul (analyticAt_id (𝕜 := ℂ) (z := z)))
      changeChart := fun z i j hi hj ↦ by
        simpa only [LineBundle.pull_transition, PointFn.pull, point] using
          D.changeChart (q z) i j (lands hi) (lands hj) }
  obtain ⟨P, w, hw, eqn⟩ := B.exists_transport (show 1 • N.picClass = d • L.picClass by simpa using cls)
    u.holomorphicAt
  obtain ⟨C, hC⟩ := D'.exists_power_lift hd P u.holomorphicAt
  exact ⟨C, w, hw, fun z i j hi hj ↦ (hC z j hj).trans (eqn z i j hi hj)⟩


open New.ThetaTori

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- A marked projective power determines the linear part of each period
multiplier of the reference line. Its constant may have any characteristic. -/
theorem exists_reference_period_frame (u : Uniformisation A (InfinitePlace E × Unit → ℂ))
    (lat : u.lattice = realLattice E Unit) (cube : L.picClass.CubeLaw) {d : ℕ} (hd : d ≠ 0)
    (proj : HasPolarizedProjectivePower (E := E) L (atGeneric (O := ℂ) u.expMap) d) :
    ∃ F : AnalyticPowerFrame L (atGeneric (O := ℂ) u.expMap) 1,
      ∀ l ∈ realLattice E Unit, ∃ c : ℂ, c ≠ 0 ∧ ∀ z i,
        LandsIn (atGeneric (O := ℂ) u.expMap z) (L.opens i) →
        F.value (z + l) i = c * exp (fockForm (InfinitePlace E × Unit) l z) * F.value z i := by
  let t := atGeneric (O := ℂ) u.expMap
  let H := fockForm (InfinitePlace E × Unit)
  have hp : ∀ l ∈ realLattice E Unit, ∀ z, t (z + l) = t z := lat ▸ u.atGeneric_add_of_mem
  obtain ⟨J, N, a, T, α, hn, ⟨h⟩, hR⟩ := proj
  have hr : T.riemannForm = (d • H).riemannForm := by rw [map_nsmul]; exact hR
  have hH := (isHermitianAction_realLattice E Unit).isAppellHumbert.nsmul d
  have hα : IsAppellHumbert (L := realLattice E Unit) (d • H) α :=
    ⟨hH.re_symm, h.isAppellHumbert.norm_eq_one, fun l hl m hm ↦
      by rw [← hr]; exact h.isAppellHumbert.semicharacter l hl m hm⟩
  let a' z i := exp (((d • H) z z - T z z) / 2) * a z i
  have h' : HasThetaCoords (realLattice E Unit) t N (d • H) α a' :=
    ⟨h.isLinearSystem, hα, fun i ↦ h.isAppellHumbert.exp_mul_mem_thetaSpace hα hr (fun _ _ ↦ rfl)
      (h.mem_thetaSpace i), fun z ↦ (h.hasFieldCoords z).smul (exp_ne_zero _).isUnit⟩
  obtain ⟨F, w, _, hF⟩ := exists_reference_power_lift u cube hd hn (analyticFrameOfThetaCoords h')
  change ∀ z i j, LandsIn (t z) (N.opens i) → LandsIn (t z) (L.opens j) →
    F.value z j ^ d = a' z i * w (fun _ ↦ i, fun _ ↦ j) _ (t z) at hF
  refine ⟨F, fun l hl ↦ ?_⟩
  obtain ⟨r, hr'⟩ := IsAlgClosed.exists_pow_nat_eq (α l) (Nat.pos_of_ne_zero hd)
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hα.ne_zero hl (hr'.symm.trans (zero_pow hd))
  let m z := r * exp (H l z + H l l / 2)
  have hm (z) : AnalyticAt ℂ m z :=
    analyticAt_const.mul (((H l).analyticAt z).add analyticAt_const).cexp
  obtain ⟨ε, hε, eqn⟩ := F.period_of_power hd u.holomorphicAt (hp l hl) hm
    (fun z ↦ mul_ne_zero hr0 (exp_ne_zero _)) (by
      intro z i hi
      obtain ⟨j, hj⟩ := N.exists_landsIn (t z)
      have hnext := hF (z+l) j i ((hp l hl z).symm ▸ hj) ((hp l hl z).symm ▸ hi)
      change F.value (z + l) i ^ d = a' (z + l) j * w _ _ (t (z + l)) at hnext
      rw [hnext, hp l hl z, mul_pow, hF z j i hj hi]
      change a' (z + l) j * _ = _ * (a' z j * _)
      have shift : a' (z + l) j = α l * exp ((d • H) l z + (d • H) l l / 2) * a' z j :=
        (h'.mem_thetaSpace j).2 l hl z
      rw [shift]
      simp only [m, mul_pow, hr', ← exp_nat_mul, _root_.smul_apply, nsmul_eq_mul]
      rw [show (d : ℂ) * H l z + d * H l l / 2 = d * (H l z + H l l / 2) by ring]
      ring)
  have hε0 : ε ≠ 0 := by rintro rfl; simp [zero_pow hd] at hε
  refine ⟨ε * r * exp (H l l / 2), mul_ne_zero (mul_ne_zero hε0 hr0) (exp_ne_zero _), ?_⟩
  intro z i hi
  rw [eqn z i hi]
  simp only [m, exp_add]
  ring

/-- Passing to the trace-one graph cancels all constant factors of the
reference frame, leaving the signed Weil multiplier. -/
theorem exists_signedFrame_of_referenceFrame [ModuleObj (𝓞 E) A]
    (u : Uniformisation A (InfinitePlace E × Unit → ℂ)) (lat : u.lattice = realLattice E Unit)
    (cm : ∀ z, u.expMap (cmActionFock E Unit (traceOneStarInt E) z) = traceOneStarInt E • u.expMap z)
    (F : AnalyticPowerFrame L (atGeneric (O := ℂ) u.expMap) 1)
    (hF : ∀ l ∈ realLattice E Unit, ∃ c : ℂ, c ≠ 0 ∧ ∀ z i, LandsIn (atGeneric (O := ℂ) u.expMap z) (L.opens i) →
      F.value (z+l) i = c * exp (fockForm (InfinitePlace E × Unit) l z) * F.value z i)
    {J : Type} (M : LineBundle A.left J) (graph : M.picClass = traceOneGraphClass (E := E) L.picClass) :
    ∃ C : AnalyticPowerFrame M (atGeneric (O := ℂ) u.expMap) 1,
      ∀ γ ∈ idealLattice E Unit, ∀ z i, LandsIn (atGeneric (O := ℂ) u.expMap z) (M.opens i) →
        C.value (z + realImage γ) i = ahMultiplier γ z * C.value z i := by
  let H := fockForm (InfinitePlace E × Unit)
  let β := cmActionFock E Unit (traceOneStarInt E)
  let t := atGeneric (O := ℂ) u.expMap
  let b : A ⟶ A := traceOneStarInt E • 𝟙 A
  have hp : ∀ l ∈ realLattice E Unit, ∀ z, t (z + l) = t z := lat ▸ u.atGeneric_add_of_mem
  have herm := isHermitianAction_realLattice E Unit
  have adj (v z) : H (β v) z + H v (β z) = H v z := by
    have e := herm.adjoint (traceOneStarInt E) v z
    change H (β v) z = H v (cmActionFock E Unit (star (traceOneStarInt E)) z) at e
    rw [star_traceOneStarInt, map_sub, map_one] at e
    change H (β v) z = H v (z - β z) at e
    rw [e, map_sub]
    abel
  have pic : M.picClass + L.picClass + L.picClass.pull b.left = L.picClass.pull (𝟙 A + b).left := by
    rw [graph]
    change L.picClass.pairing b (𝟙 A) + _ + _ = _
    rw [Pic.pairing, Variety.atPoint_zero, add_zero, add_comm b]
    simp only [Pic.atPoint, Over.id_left, Pic.pull_id]
    abel
  obtain ⟨C, hC⟩ := exists_traceOne_graph_frame H herm.isAppellHumbert β (herm.map_mem _)
    adj b.left (𝟙 A + b).left
    (fun z ↦ by simp [atGeneric, cm, β, b, ← Over.comp_left])
    (fun z ↦ by simp [atGeneric, cm, β, b, ← Over.comp_left, comp_add])
    pic u.holomorphicAt hp F hF
  refine ⟨C, fun γ hγ z i hi ↦ ?_⟩
  have hβ (v : InfinitePlace E × Unit → ℂ) (x) :
      β v x = starRingEnd ℂ (New.Φ x.1 (WeilData.traceOne : E)) * v x := by
    simp [β, cmActionFock_apply, coe_traceOneStarInt, map_star_complex]
  simpa only [H, canonicalMultiplier_realImage hβ, ahMultiplier] using
    hC (realImage γ) (mem_realLattice.mpr ⟨γ, hγ, rfl⟩) z i hi

/-- The signed frame on the Poincaré graph of the reference polarization.
Only a power of the reference is presented projectively. Its polarization
is marked by the alternating form and its characteristic is unrestricted. -/
theorem exists_signedFrame_of_referencePower [ModuleObj (𝓞 E) A]
    (u : Uniformisation A (InfinitePlace E × Unit → ℂ)) (lat : u.lattice = realLattice E Unit)
    (cm : ∀ z, u.expMap (cmActionFock E Unit (traceOneStarInt E) z) = traceOneStarInt E • u.expMap z)
    (cube : L.picClass.CubeLaw) {d : ℕ} (hd : d ≠ 0)
    (proj : HasPolarizedProjectivePower (E := E) L (atGeneric (O := ℂ) u.expMap) d)
    {J : Type} (M : LineBundle A.left J) (graph : M.picClass = traceOneGraphClass (E := E) L.picClass) :
    ∃ C : AnalyticPowerFrame M (atGeneric (O := ℂ) u.expMap) 1,
      ∀ γ ∈ idealLattice E Unit, ∀ z i, LandsIn (atGeneric (O := ℂ) u.expMap z) (M.opens i) →
        C.value (z + realImage γ) i = ahMultiplier γ z * C.value z i := by
  obtain ⟨F, hF⟩ := exists_reference_period_frame u lat cube hd proj
  exact exists_signedFrame_of_referenceFrame u lat cm F hF M graph


variable {K : Type} [Field K] {σ : K →+* ℂ}

/-- The reference cube law and the graph class on the actual complex fibre. -/
theorem referenceGraph_baseChange
    (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))) [ModuleObj (𝓞 E) M.group]
    {J : Type} (R : LineBundle M.X J) (cube : R.picClass.CubeLaw)
    (graph : M.line.picClass = traceOneGraphClass (E := E) R.picClass)
    (σ : K →+* ℂ) :
    let A := (Over.pullback (complexBase σ)).obj M.group
    let π := ((Over.mapPullbackAdj (complexBase σ)).counit.app M.group).left
    Pic.CubeLaw (A := A) (R.pull π).picClass ∧
      (M.line.pull π).picClass = traceOneGraphClass (A := A) (E := E) (R.pull π).picClass := by
  let base := Variety.isGroupBaseChange_counit (O := 𝓞 E) (complexBase σ) (A := M.group)
  let π := ((Over.mapPullbackAdj (complexBase σ)).counit.app M.group).left
  have point {T : Over (Spec (CommRingCat.of ℂ))} (x : T ⟶ (Over.pullback (complexBase σ)).obj M.group) :
      Pic.atPoint (A := (Over.pullback (complexBase σ)).obj M.group) ((R.pull π).picClass) x =
        Pic.atPoint (A := M.group) R.picClass (base.pointEquiv x) := by
    change Pic.pull x.left (Pic.pull π R.picClass) = Pic.pull (x.left ≫ π) R.picClass
    rw [Pic.pull_comp]
  have cub : Pic.CubeLaw (A := (Over.pullback (complexBase σ)).obj M.group) (R.pull π).picClass := by
    intro T x y z
    simp only [point, map_add, map_zero]
    exact cube (base.pointEquiv x) (base.pointEquiv y) (base.pointEquiv z)
  have cls : (M.line.pull π).picClass = traceOneGraphClass (E := E)
      (A := (Over.pullback (complexBase σ)).obj M.group) (R.pull π).picClass := by
    rw [← Pic.pull_picClass, graph, ← Pic.pull_picClass]
    exact traceOneGraphClass_pull (E := E) (A := M.group) (c := R.picClass) base
  exact ⟨cub, cls⟩

/-- Evaluate the signed graph frame on the integral charts at the specified
complex embedding. The cube and reference class are pulled back from the same
integral model. Every integral section has integral torsion readings. -/
theorem exists_signedCharts_of_referencePower
    (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))) [ModuleObj (𝓞 E) M.group]
    {J : Type} (R : LineBundle M.X J) (cube : R.picClass.CubeLaw)
    (graph : M.line.picClass = traceOneGraphClass (E := E) R.picClass)
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj M.group) (InfinitePlace E × Unit → ℂ))
    (lat : u.lattice = realLattice E Unit)
    (cm : ∀ z, u.expMap (cmActionFock E Unit (traceOneStarInt E) z) = traceOneStarInt E • u.expMap z)
    {d : ℕ} (hd : d ≠ 0)
    (proj : HasPolarizedProjectivePower (E := E)
      (R.pull ((Over.mapPullbackAdj (complexBase σ)).counit.app M.group).left)
      (atGeneric (O := ℂ) u.expMap) d) :
    ∃ C : SignedCharts σ M E, C.expMap = markedExpMap u ∧
      ∀ (S : M.chart → PointFn M.X), M.line.IsSection S →
        ∀ γ : Unit → E, IsIntegral ℤ (ratShift γ (C.sectionFunction S) 0) := by
  obtain ⟨cub, cls⟩ := referenceGraph_baseChange M R cube graph σ
  obtain ⟨F, hF⟩ := exists_signedFrame_of_referencePower u lat cm cub hd proj _ cls
  exact exists_signedCharts_of_frame M u lat F hF

/-- Choose the integral graph once, before the embedding, projective power or
section. The marked power belongs to the reference polarization. -/
theorem exists_integralGraph_of_referencePower
    (A : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {J : Type} (R : LineBundle A.left J) (cube : R.picClass.CubeLaw) :
    ∃ (I : Type) (L : LineBundle A.left I) (r : I → PointFn (Spec (CommRingCat.of (𝓞 K))))
        (hr : (L.pull (0 : Over.mk (𝟙 _) ⟶ A).left).IsFrame r) (par : L.picClass.ParallelogramLaw),
      L.picClass = traceOneGraphClass (E := E) R.picClass ∧ (L.pull (-𝟙 A).left).IsIsomorphic L ∧
      ∀ {σ : K →+* ℂ} (u : Uniformisation ((Over.pullback (complexBase σ)).obj A)
          (InfinitePlace E × Unit → ℂ)) {d : ℕ}, d ≠ 0 → u.lattice = realLattice E Unit →
        (∀ z, u.expMap (cmActionFock E Unit (traceOneStarInt E) z) = traceOneStarInt E • u.expMap z) →
        HasPolarizedProjectivePower (E := E)
          (R.pull ((Over.mapPullbackAdj (complexBase σ)).counit.app A).left) (atGeneric (O := ℂ) u.expMap) d →
        ∃ C : SignedCharts σ (ofParallelogram A L r hr par) E, C.expMap = markedExpMap u ∧
          ∀ (S : I → PointFn A.left), L.IsSection S →
            ∀ γ : Unit → E, IsIntegral ℤ (ratShift γ (C.sectionFunction S) 0) := by
  obtain ⟨I, L, r, hL, hr, sym⟩ := exists_rigidified_symmetric_graphLine (E := E) cube
  have cub : L.picClass.CubeLaw := hL ▸ traceOneGraphClass_cubeLaw (E := E) cube
  have par := Pic.ParallelogramLaw.of_cubeLaw_of_isSymmetric cub
    (Pic.isSymmetric_of_pull_neg (LineBundle.picClass_eq_iff.2 sym))
  let : ModuleObj (𝓞 E) (ofParallelogram A L r hr par).group := inferInstanceAs (ModuleObj (𝓞 E) A)
  exact ⟨I, L, r, hr, par, hL, sym, fun u _ hd lat cm proj ↦
    exists_signedCharts_of_referencePower (ofParallelogram A L r hr par) R cube hL u lat cm hd proj⟩

end ERH.VacuumDescent.CubicalFibreModel
