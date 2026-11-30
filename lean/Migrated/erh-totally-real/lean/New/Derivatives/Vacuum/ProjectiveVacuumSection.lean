import New.Derivatives.Vacuum.ProjectiveSignedThetaDivisor

/-!
# Algebraic sections of the signed trace-one line

Dual-lattice translates of one nonzero coordinate span the theta space of
a marked projective power. This realizes invariant analytic chart readings as
algebraic sections of every representative of its Picard class. Sections on a
globally generated twist recover degree-one readings on the original cover.
With a single positive power, multiplication by its degree supplies a cover
on which the readings are algebraic.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space New.ThetaTori New.Variety
open Complex

namespace ERH.VacuumDescent.CubicalFibreModel

section Comparison

variable {V : Type} [FinComplexSpace V] {A : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A]
  {I J : Type} {M : LineBundle A.left I} {N : LineBundle A.left J}
  (u : Uniformisation A V) {B : RealComplexForm V} {χ : V → ℂ}
  {a : V → I → ℂ}

local notation "t" => atGeneric (O := ℂ) u.expMap

/-- Over the complex field a lift of each dual translation suffices to realize
every theta function as the exact evaluation of an algebraic section. -/
theorem thetaSpace_le_range_of_lifts (h : HasThetaCoords u.lattice t M B χ a)
    [IsPosRiemann B]
    (lifts : ∀ v ∈ RealComplexForm.dualLattice (L := u.lattice) B,
      ∃ Φ : Module.End ℂ (M.H0 ℂ), IsTranslationLift M (u.expMap v) Φ) :
    RealComplexForm.thetaSpace (L := u.lattice) χ B ≤ (thetaEval h).range := by
  obtain ⟨i, hi⟩ := (h.hasFieldCoords 0).exists_ne_zero
  let s := coordSection h.isLinearSystem i
  have hs : thetaEval h s = fun z ↦ a z i := thetaEval_coordSection h i
  have hn : (fun z ↦ a z i) ≠ 0 := ne_of_apply_ne (fun g ↦ g 0) hi
  refine h.isAppellHumbert.thetaSpace_le_of_thetaShift_mem (h.mem_thetaSpace i) hn _ ?_
  intro v hv
  obtain ⟨Φ, hΦ⟩ := lifts v hv
  obtain ⟨c, hc⟩ := exists_thetaEval_eq_smul_thetaShift u h v Φ hΦ
  have hc' := hc s
  rw [hs] at hc'
  have hne : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul, ← map_zero (thetaEval h)] at hc'
    have he := (thetaEval_injective u h) hc'
    have hz := hΦ.injective (he.trans (map_zero Φ).symm)
    exact hn (hs.symm.trans (hz ▸ map_zero (thetaEval h)))
  refine ⟨c⁻¹ • Φ s, ?_⟩
  rw [map_smul, hc', inv_smul_smul₀ hne]

/-- Algebraize an analytic section, specified by its invariant local readings,
on any representative of a projective theta class with surjective theta
evaluation. The returned section has the prescribed readings at every lift. -/
theorem exists_section_of_invariant_readings (h : HasThetaCoords u.lattice t M B χ a)
    (range : RealComplexForm.thetaSpace (L := u.lattice) χ B ≤ (thetaEval h).range)
    (cls : N.picClass = M.picClass) (c : V → J → ℂ)
    (analytic : ∀ z j, LandsIn (t z) (N.opens j) → AnalyticAt ℂ (c · j) z)
    (trans : ∀ z i j, LandsIn (t z) (N.opens i) → LandsIn (t z) (N.opens j) →
      c z i = N.transition i j _ (t z) * c z j)
    (period : ∀ l ∈ u.lattice, ∀ z j, LandsIn (t z) (N.opens j) → c (z + l) j = c z j) :
    ∃ s : N.H0 ℂ, ∀ z j, LandsIn (t z) (N.opens j) → s.val j (CommRingCat.of ℂ) (t z) = c z j := by
  classical
  obtain ⟨F, w, hw, readF⟩ := exists_isSectionLift (𝟙 A) (L := M) (N := N) (by simpa using cls)
  let Q := N.mul M.inv
  have frame : Q.IsFrame w := by simpa [Q] using hw
  let g (p : J × I) (z : V) := a z p.2 * c z p.1 / w p (CommRingCat.of ℂ) (t z)
  have unit (p : J × I) (z : V) (hp : LandsIn (t z) (Q.opens p)) :
      w p (CommRingCat.of ℂ) (t z) ≠ 0 := (frame.2 p _ _ hp).ne_zero
  have eqn (z : V) (p q : J × I) (hp : LandsIn (t z) (Q.opens p)) (hq : LandsIn (t z) (Q.opens q)) :
      g p z = g q z := by
    obtain ⟨hpN,hpM⟩ := landsIn_inf.mp hp
    obtain ⟨hqN,hqM⟩ := landsIn_inf.mp hq
    have ha := (h.hasFieldCoords z q.2).1.mp hqM
    have eqw := frame.1.2 p q (CommRingCat.of ℂ) (t z) hp hq
    change w p (.of ℂ) (t z) = (N.transition p.1 q.1 (.of ℂ) (t z) *
      M.transition q.2 p.2 (.of ℂ) (t z)) * w q (.of ℂ) (t z) at eqw
    rw [(h.hasFieldCoords z q.2).2 p.2 ha, Ring.inverse_eq_inv] at eqw
    apply (div_eq_div_iff (unit _ _ hp) (unit _ _ hq)).2
    rw [trans z p.1 q.1 hpN hqN, eqw]
    field_simp [ha.ne_zero]
  choose p hp using fun z ↦ Q.exists_landsIn (t z)
  let G (z : V) := g (p z) z
  have valG (z : V) (q : J × I) (hq : LandsIn (t z) (Q.opens q)) :
      G z = g q z := eqn z (p z) q (hp z) hq
  have hG : G ∈ RealComplexForm.thetaSpace (L := u.lattice) χ B := by
    constructor
    · intro z
      let q := p z
      have hz := hp z
      have hol := u.holomorphicAt z (frame.1.1 q) hz
      have an := (analyticAt_of_eventually_differentiableAt (.of_forall (h.mem_thetaSpace q.2).1)
        (p := z)).mul (analytic z q.1 (landsIn_inf.mp hz).1)
      exact ((an.div hol.2 (unit q z hz)).congr (hol.1.mono fun x hx ↦ (valG x q hx).symm)).differentiableAt
    · intro l hl z
      let q := p z
      have hz := hp z
      have shift := u.atGeneric_add_of_mem l hl z
      have hz' : LandsIn (t (z+l)) (Q.opens q) := shift.symm ▸ hz
      rw [valG _ q hz', valG z q hz]
      dsimp only [g]
      have ha : a (z+l) q.2 = χ l * exp (B l z + B l l / 2) * a z q.2 := (h.mem_thetaSpace q.2).2 l hl z
      rw [ha, period l hl z q.1 (landsIn_inf.mp hz).1, shift]
      ring
  obtain ⟨s, hs⟩ := range hG
  refine ⟨F s, fun z j hj ↦ ?_⟩
  obtain ⟨i, hi⟩ := M.exists_landsIn (t z)
  have hv := (h.hasFieldCoords z i).1.mp hi
  have hq : LandsIn (t z) (Q.opens (j,i)) := landsIn_inf.mpr ⟨hj, hi⟩
  have he := readF s j i (CommRingCat.of ℂ) (t z) hj (by simpa using hi)
  simp only [Over.id_left, Category.comp_id] at he
  rw [he, (thetaEval_eq_iff h s G).mp hs i z hv.ne_zero, valG z (j,i) hq]
  dsimp only [g]
  have hw0 : w (j,i) (.of ℂ) (atGeneric (O := ℂ) u.expMap z) ≠ 0 := unit (j,i) z hq
  field_simp [hv.ne_zero, hw0]

/-- A globally generated twist suffices to algebraize the original readings.
No finiteness, embedding, theta coordinates or prescribed polarization is
required of the lower system. Each coordinate is one on its own open. -/
theorem exists_section_of_generated_twist
    {K : Type} {P : LineBundle A.left K} (generated : P.IsLinearSystem)
    (h : HasThetaCoords u.lattice t M B χ a)
    (range : RealComplexForm.thetaSpace (L := u.lattice) χ B ≤ (thetaEval h).range)
    (cls : (N.mul P).picClass = M.picClass) (c : V → J → ℂ)
    (analytic : ∀ z j, LandsIn (t z) (N.opens j) → AnalyticAt ℂ (c · j) z)
    (trans : ∀ z i j, LandsIn (t z) (N.opens i) → LandsIn (t z) (N.opens j) →
      c z i = N.transition i j _ (t z) * c z j)
    (period : ∀ l ∈ u.lattice, ∀ z j, LandsIn (t z) (N.opens j) → c (z + l) j = c z j) :
    ∃ s : N.H0 ℂ, ∀ z j, LandsIn (t z) (N.opens j) → s.val j (CommRingCat.of ℂ) (t z) = c z j := by
  have exists_twist (k : K) : ∃ s : (N.mul P).H0 ℂ, ∀ z j,
      LandsIn (t z) (N.opens j ⊓ P.opens k) → s.val (j,k) (.of ℂ) (t z) = c z j := by
    let v := coordSection (R := ℂ) generated k
    obtain ⟨s, hs⟩ := exists_section_of_invariant_readings u h range cls
      (fun z p ↦ c z p.1 * v.val p.2 (.of ℂ) (t z))
      (fun z p hp ↦ (analytic z _ (landsIn_inf.mp hp).1).mul
        (u.holomorphicAt z (v.prop.1.1 _) (landsIn_inf.mp hp).2).2)
      (fun z p q hp hq ↦ by
        have ec := trans z p.1 q.1 (landsIn_inf.mp hp).1 (landsIn_inf.mp hq).1
        have ev := v.prop.1.2 p.2 q.2 (.of ℂ) (t z) (landsIn_inf.mp hp).2 (landsIn_inf.mp hq).2
        rw [ec, ev]
        simp only [LineBundle.mul_transition, Pi.mul_apply]
        ring)
      (fun l hl z p hp ↦ by rw [period l hl z p.1 (landsIn_inf.mp hp).1, u.atGeneric_add_of_mem l hl z])
    refine ⟨s, fun z j hj ↦ ?_⟩
    simpa only [v, coordSection_val, P.transition_self k _ _ (landsIn_inf.mp hj).2, mul_one] using hs z (j,k) hj
  choose s hs using exists_twist
  let sep := isSeparatingFamily_atGeneric_of_surjective u.surjective
  have localReg (i : J) (k : K) : ((s k).val (i,k)).IsRegularOn (N.opens i ⊓ P.opens k) :=
    (s k).prop.1.1 (i,k)
  have chart (i : J) : ∃ r : Γ(A.left, N.opens i), ∀ (k : K) (R : CommRingCat) (x : Spec R ⟶ A.left),
      LandsIn x (N.opens i) → LandsIn x (P.opens k) → PointFn.ofSection r R x = (s k).val (i,k) R x := by
    have glue := PointFn.exists_ofSection_glue (U := N.opens i) (𝟙 A.left) P.isOpenCover
      (fun k ↦ (s k).val (i,k)) (fun k ↦ by simpa using localReg i k) (fun k l R x y eq hN hk hl ↦ by
        simp only [Category.comp_id] at eq hN
        subst y
        refine sep.pointFn_ext ((localReg i k).mono inf_le_left) ((localReg i l).mono inf_le_right)
          (fun z hz ↦ (hs k z i (landsIn_inf.mp hz).1).trans (hs l z i (landsIn_inf.mp hz).2).symm) R x ?_
        exact landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨hN,hk⟩, landsIn_inf.mpr ⟨hN,hl⟩⟩)
    simpa only [Category.comp_id] using glue
  choose r hr using chart
  have read (z : V) (j : J) (hj : LandsIn (t z) (N.opens j)) :
      PointFn.ofSection (r j) (.of ℂ) (t z) = c z j := by
    obtain ⟨k,hk⟩ := P.exists_landsIn (t z)
    exact (hr j k _ _ hj hk).trans (hs k z j (landsIn_inf.mpr ⟨hj,hk⟩))
  refine ⟨⟨fun j ↦ PointFn.ofSection (r j), ⟨fun j ↦ PointFn.isRegularOn_ofSection _,
    fun i j R x hi hj ↦ ?_⟩, fun j R x hx ↦ PointFn.ofSection_eq_zero hx _⟩, read⟩
  refine sep.pointFn_ext ((PointFn.isRegularOn_ofSection (r i)).mono inf_le_left)
    (((N.regular i j).mul (PointFn.isRegularOn_ofSection (r j))).mono (by simp)) ?_ R x (landsIn_inf.mpr ⟨hi,hj⟩)
  intro z hz
  obtain ⟨hi',hj'⟩ := landsIn_inf.mp hz
  change PointFn.ofSection (r i) (.of ℂ) (t z) = N.transition i j (.of ℂ) (t z) * PointFn.ofSection (r j) (.of ℂ) (t z)
  rw [read _ _ hi', read _ _ hj', trans _ _ _ hi' hj']

end Comparison

section Physical

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {A : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A] {I : Type} {L : LineBundle A.left I}

local notation "W" => InfinitePlace E × Unit → ℂ
local notation "Λ" => realLattice E Unit
local notation "H" => fockForm (InfinitePlace E × Unit)

/-- The marked alternating form of a positive power, on its original
projective coordinates, suffices for surjectivity onto its theta space.
The characteristic of that presentation may be arbitrary. -/
theorem thetaSpace_le_range_of_marked_power (u : Uniformisation A W) (lat : u.lattice = Λ)
    (par : L.picClass.ParallelogramLaw) {d : ℕ} (hd : d ≠ 0)
    {J : Type} {N : LineBundle A.left J} (cls : N.picClass = d • L.picClass)
    {B : RealComplexForm W} {χ : W → ℂ} {b : W → J → ℂ}
    (h : HasThetaCoords u.lattice (atGeneric (O := ℂ) u.expMap) N B χ b)
    (form : B.riemannForm = (d • H).riemannForm) :
    RealComplexForm.thetaSpace (L := u.lattice) χ B ≤ (thetaEval h).range := by
  have hpos : IsPosRiemann (d • H) := isPosRiemann_fockForm.nsmul hd
  have : IsPosRiemann B := ⟨fun v hv ↦ form ▸ hpos.riemannForm_pos v hv⟩
  apply thetaSpace_le_range_of_lifts u h
  intro v hv
  have hv' : v ∈ RealComplexForm.dualLattice (L := u.lattice) (d • H) := by
    intro l hl
    rw [← form]
    exact hv l hl
  have hper : d • v ∈ u.lattice := by
    rw [lat] at hv' ⊢
    exact dualLattice_fockForm_le_realLattice
      (isAppellHumbert_realLattice (cmActionFock_traceOneStarInt E Unit)) (mem_dualLattice_nsmul.mp hv')
  have hv0 : d • u.expMap v = 0 := (u.expMap.map_nsmul d v).symm.trans ((u.eq_zero_iff _).mp hper)
  apply exists_isTranslationLift_iff.mpr
  rw [cls, par.nsmul_pairing_eq_pairing_nsmul, ← comp_nsmul, hv0, comp_zero]
  simp [Pic.pairing]

/-- A single marked projective power of degree d algebraizes the pullback of
any invariant analytic section by multiplication by d. Its algebraic coefficient
in each original pullback chart is the prescribed value at d z. -/
theorem exists_pullbackSection_of_projective_power (u : Uniformisation A W) (lat : u.lattice = Λ)
    (par : L.picClass.ParallelogramLaw) {d : ℕ} (hd : d ≠ 0)
    (proj : HasPolarizedProjectivePower (E := E) L (atGeneric (O := ℂ) u.expMap) d)
    (c : W → I → ℂ)
    (analytic : ∀ z i, LandsIn (atGeneric (O := ℂ) u.expMap z) (L.opens i) → AnalyticAt ℂ (c · i) z)
    (trans : ∀ z i j, LandsIn (atGeneric (O := ℂ) u.expMap z) (L.opens i) →
      LandsIn (atGeneric (O := ℂ) u.expMap z) (L.opens j) →
      c z i = L.transition i j _ (atGeneric (O := ℂ) u.expMap z) * c z j)
    (period : ∀ l ∈ u.lattice, ∀ z i, LandsIn (atGeneric (O := ℂ) u.expMap z) (L.opens i) →
      c (z + l) i = c z i) :
    ∃ s : (L.pull (d • 𝟙 A).left).H0 ℂ, ∀ z i, LandsIn (atGeneric (O := ℂ) u.expMap (d • z)) (L.opens i) →
      s.val i (CommRingCat.of ℂ) (atGeneric (O := ℂ) u.expMap z) = c (d • z) i := by
  let e := atGeneric (O := ℂ) u.expMap
  let m := (d • 𝟙 A).left
  have mult (z : W) : e z ≫ m = e (d • z) := by
    change (u.expMap z ≫ (d • 𝟙 A)).left = (u.expMap (d • z)).left
    simp only [comp_nsmul, Category.comp_id, map_nsmul]
  have lands (z : W) (i : I) : LandsIn (e z) ((L.pull m).opens i) ↔ LandsIn (e (d • z)) (L.opens i) := by
    rw [LineBundle.pull_opens, landsIn_preimage, mult]
  obtain ⟨J, N, b, T, α, cls, ⟨h⟩, hR⟩ := proj
  have h' : HasThetaCoords u.lattice e N T α b := lat ▸ h
  have hclass : (N.pow d).picClass = (d*d) • L.picClass := by rw [LineBundle.picClass_pow, cls, smul_smul]
  have hform : (d • T).riemannForm = ((d*d) • H).riemannForm := by rw [map_nsmul, map_nsmul, hR, smul_smul]
  have range := thetaSpace_le_range_of_marked_power u lat par (mul_ne_zero hd hd) hclass (h'.pow d) hform
  have eqcls : (L.pull m).picClass = (N.pow d).picClass := by
    rw [hclass]
    simpa only [m, Pic.pull_picClass, pow_two] using (Variety.pull_nsmul_eq_sq_smul par d)
  obtain ⟨s, hs⟩ := exists_section_of_invariant_readings u (h'.pow d) range eqcls
    (fun z i ↦ c (d • z) i)
    (fun z i hi ↦ (analytic _ i ((lands z i).1 hi)).comp
      (show AnalyticAt ℂ (fun w : W ↦ d • w) z from (d • ContinuousLinearMap.id ℂ W).analyticAt z))
    (fun z i j hi hj ↦ by
      change c (d • z) i = L.transition i j (.of ℂ) (e z ≫ m) * c (d • z) j
      rw [mult]
      exact trans (d • z) i j ((lands z i).1 hi) ((lands z j).1 hj))
    (fun l hl z i hi ↦ by
      rw [smul_add]
      exact period (d • l) (u.lattice.nsmul_mem hl d) (d • z) i ((lands z i).1 hi))
  exact ⟨s, fun z i hi ↦ hs z i ((lands z i).2 hi)⟩

end Physical

end ERH.VacuumDescent.CubicalFibreModel
