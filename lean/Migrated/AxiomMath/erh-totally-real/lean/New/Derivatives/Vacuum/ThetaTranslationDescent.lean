import New.Derivatives.Vacuum.ProjectiveVacuumSection
import New.Derivatives.Vacuum.IsogenyThetaSection

/-!
# Algebraic translations of a positive theta system

Two theta presentations with the same form and lattice character that become
isomorphic after multiplication are already isomorphic on the original variety.
The frame upstairs is a constant times the ratio of the two theta coordinates.
This ratio is invariant in the fibres, so the frame descends through the isogeny.
-/

noncomputable section

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry New New.Variety New.ThetaTori Complex
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

variable {V : Type} [FinComplexSpace V] {A : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A]
  (u : Uniformisation A V) {I J : Type} {L : LineBundle A.left I} {N : LineBundle A.left J}
  {B : RealComplexForm V} {χ ψ : V → ℂ} {a : V → I → ℂ} {b : V → J → ℂ}

local notation "e" => atGeneric (O := ℂ) u.expMap

/-- A frame constant on complex fibres of an isogeny descends as a frame,
including its unit property on points over arbitrary rings. -/
private theorem descendFrame {Y : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Y]
    (π : Y ⟶ A) [IsIsogeny π] (L : LineBundle A.left I) {w : I → PointFn Y.left}
    (hw : (L.pull π.left).IsFrame w)
    (constant : ∀ i (y z : ComplexPoint Y), y ≫ π = z ≫ π →
      LandsIn (y ≫ π).left (L.opens i) → w i _ y.left = w i _ z.left) :
    ∃ v, L.IsFrame v := by
  choose r hr using fun i ↦ (hw.1.1 i).exists_ofSection
  let f (i : I) := PointFn.ofSection (r i)
  have read (i : I) (R : CommRingCat) (x : Spec R ⟶ Y.left)
      (hx : LandsIn x ((L.pull π.left).opens i)) : f i R x = w i R x := hr i R x hx
  let s : (L.pull π.left).H0 ℂ := ⟨f, ⟨fun _ ↦ PointFn.isRegularOn_ofSection _, by
    intro i j R x hi hj
    rw [read _ _ _ hi, read _ _ _ hj]
    exact hw.1.2 _ _ _ _ hi hj⟩, fun _ _ _ hn ↦ PointFn.ofSection_eq_zero hn _⟩
  obtain ⟨v, hv⟩ := exists_section_of_isogeny L π s (by
    intro i y z eq hi
    have hj : LandsIn (z ≫ π).left (L.opens i) := eq ▸ hi
    change f i _ y.left = f i _ z.left
    rw [read _ _ _ (landsIn_preimage.mpr hi), read _ _ _ (landsIn_preimage.mpr hj)]
    exact constant i y z eq hi)
  let O := (LineBundle.one : LineBundle A.left Unit)
  have hws : ((L.mul O.inv).pull π.left).IsFrame (fun p ↦ w p.1) := by
    refine ⟨⟨fun p ↦ (hw.1.1 p.1).mono (by simp [O]), ?_⟩, ?_⟩
    · intro p q R x hp hq
      simpa [O] using hw.1.2 p.1 q.1 R x (by simpa [O] using hp) (by simpa [O] using hq)
    · intro p R x hp
      exact hw.2 p.1 R x (by simpa [O] using hp)
  refine ⟨v.val, v.property.1.isFrame_of_eq_mul π.left hws
    (show O.IsFrame 1 by simp [O, LineBundle.IsFrame, LineBundle.IsSection, PointFn.IsRegularOn]) ?_⟩
  intro i j R x hi _
  simpa only [Pi.one_apply, mul_one] using (hv i R x).trans (read i R x (landsIn_preimage.mpr hi))

/-- Descent detects equality of theta classes with the same analytic type.
The positive integer may depend on the pair of presentations. -/
theorem picClass_eq_of_multiple_thetaCoords
    (h : HasThetaCoords u.lattice e L B χ a) (g : HasThetaCoords u.lattice e N B ψ b)
    (character : ∀ l ∈ u.lattice, χ l = ψ l) {n : ℕ} (hn : n ≠ 0)
    (cls : (L.pull (n • 𝟙 A).left).picClass = (N.pull (n • 𝟙 A).left).picClass) :
    L.picClass = N.picClass := by
  let π := n • 𝟙 A
  let D := n • ContinuousLinearMap.id ℂ V
  have mult (z : V) : e (D z) = e z ≫ π.left := by
    change (u.expMap (n • z)).left = (u.expMap z ≫ (n • 𝟙 A)).left
    simp [comp_nsmul]
  have maps (l : V) (hl : l ∈ u.lattice) : D l ∈ u.lattice := u.lattice.nsmul_mem hl n
  let h' := h.pull D mult maps
  let g' := g.pull D mult maps
  obtain ⟨w, hw⟩ := LineBundle.picClass_eq_iff.mp cls
  obtain ⟨_, _, c, hc⟩ := h'.riemannForm_eq_of_isFrame g' hw u.holomorphicAt u.atGeneric_add_of_mem
  have : IsIsogeny π := isIsogeny_multiple_of_uniformisation u hn
  apply LineBundle.picClass_eq_iff.mpr
  apply descendFrame π (L.mul N.inv) (w := w) hw
  intro p y z eq inside
  obtain ⟨v, rfl⟩ := u.surjective y
  obtain ⟨v', rfl⟩ := u.surjective z
  have equiv : u.expMap (D v) = u.expMap (D v') := Over.OverMorphism.ext
    ((mult v).trans ((congrArg CommaMorphism.left eq).trans (mult v').symm))
  let l := D v - D v'
  have hl : l ∈ u.lattice := (u.eq_zero_iff _).mpr (by simpa [l, map_sub] using sub_eq_zero.mpr equiv)
  have addl : D v' + l = D v := by dsimp [l]; abel
  have lands : LandsIn (e (D v)) ((L.mul N.inv).opens p) := (mult v).symm ▸ inside
  obtain ⟨hi,hj⟩ := landsIn_inf.mp lands
  have eql : e (D v) = e (D v') := congrArg CommaMorphism.left equiv
  have hi' : LandsIn (e (D v')) (L.opens p.1) := eql ▸ hi
  have hj' : LandsIn (e (D v')) (N.opens p.2) := eql ▸ hj
  have read (x : V) (ha : a (D x) p.1 ≠ 0) (hb : b (D x) p.2 ≠ 0) :
      w p _ (e x) = c * b (D x) p.2 / a (D x) p.1 := by
    simpa [Function.comp_def] using hc p.1 p.2 x ha hb
  change w p _ (e v) = w p _ (e v')
  rw [read v ((h.hasFieldCoords _ _).1.mp hi).ne_zero ((g.hasFieldCoords _ _).1.mp hj).ne_zero,
    read v' ((h.hasFieldCoords _ _).1.mp hi').ne_zero ((g.hasFieldCoords _ _).1.mp hj').ne_zero]
  have ha : a (D v' + l) p.1 = χ l * exp (B l (D v') + B l l / 2) * a (D v') p.1 :=
    (h.mem_thetaSpace p.1).2 l hl (D v')
  have hb : b (D v' + l) p.2 = ψ l * exp (B l (D v') + B l l / 2) * b (D v') p.2 :=
    (g.mem_thetaSpace p.2).2 l hl (D v')
  rw [← addl, ha, hb, ← character l hl]
  field_simp [h.isAppellHumbert.ne_zero hl]

/-- The algebraic line of a positive theta system admits the translations of
its analytic dual lattice. The parallelogram law trivializes the difference
after multiplication by an annihilator of the translating point. -/
theorem exists_translationLift_of_thetaCoords (h : HasThetaCoords u.lattice e L B χ a)
    [IsPosRiemann B] (par : L.picClass.ParallelogramLaw) (v : V)
    (hv : v ∈ RealComplexForm.dualLattice (L := u.lattice) B) :
    ∃ F : Module.End ℂ (L.H0 ℂ), IsTranslationLift L (u.expMap v) F := by
  obtain ⟨n, hn, kill⟩ := h.isAppellHumbert.exists_nsmul_mem_of_mem_dualLattice
  let x := u.expMap v
  have zero : n • x = 0 := (u.expMap.map_nsmul n v).symm.trans ((u.eq_zero_iff _).mp (kill v hv))
  have character (l : V) (hl : l ∈ u.lattice) : χ l = χ l * B.riemannPhase l v := by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, B.riemannForm v l = k := hv l hl
    simp [riemannForm_swap v, hk, ← zsmul_eq_mul', exp_neg]
  apply exists_isSectionLift (translation x)
  apply picClass_eq_of_multiple_thetaCoords u h (h.pull_translate (u.atGeneric_add v)) character hn
  let p := toUnit A ≫ x
  have hz : n • p = 0 := by rw [← comp_nsmul, zero, comp_zero]
  have pairing : L.picClass.pairing (n • 𝟙 A) p = 0 := by
    rw [par.pairing_nsmul_left, pairing_comm (x := 𝟙 A), ← par.pairing_nsmul_left, hz]
    simp [Pic.pairing]
  have comp : (n • 𝟙 A) ≫ translation x = n • 𝟙 A + p := by simp [translation, p, comp_add]
  change L.picClass.atPoint (n • 𝟙 A) = L.picClass.atPoint ((n • 𝟙 A) ≫ translation x)
  rw [comp]
  exact (sub_eq_zero.mp (by simpa [Pic.pairing, p, atPoint_toUnit_comp_eq_zero, atPoint_zero] using pairing)).symm

/-- Every analytic theta function of the given positive system is the exact
reading of an algebraic section, irrespective of the polarization type. -/
theorem thetaSpace_le_range_of_parallelogram (h : HasThetaCoords u.lattice e L B χ a)
    [IsPosRiemann B] (par : L.picClass.ParallelogramLaw) :
    RealComplexForm.thetaSpace (L := u.lattice) χ B ≤ (thetaEval h).range :=
  thetaSpace_le_range_of_lifts u h (exists_translationLift_of_thetaCoords u h par)

end ERH.VacuumDescent.CubicalFibreModel
