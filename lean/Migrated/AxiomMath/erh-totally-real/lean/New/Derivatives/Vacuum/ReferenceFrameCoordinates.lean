import New.Derivatives.Vacuum.ReferencePolarizationFrame

/-! # Theta coordinates of a generated reference power -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space New.ThetaTori Complex

namespace ERH.VacuumDescent.CubicalFibreModel

variable {V : Type} [FinComplexSpace V] {Y : Scheme.{0}} {I : Type} {L : LineBundle Y I}
    {t : V → (Spec (CommRingCat.of ℂ) ⟶ Y)} {Λ : Submodule ℤ V} {B : RealComplexForm V} {χ : V → ℂ}

/-- Gluing the algebraic coordinate sections in a periodic frame gives
theta coordinates on the original cover, also at zeros of the individual
sections. The open charts themselves need only form a linear system. -/
theorem AnalyticPowerFrame.exists_thetaCoords (F : AnalyticPowerFrame L t 1)
    (ht : ∀ z, HolomorphicAt t z) (gen : L.IsLinearSystem)
    (hp : ∀ l ∈ Λ, ∀ z, t (z+l) = t z) (data : IsAppellHumbert (L := Λ) B χ)
    (shift : ∀ l ∈ Λ, ∀ z i, LandsIn (t z) (L.opens i) →
      F.value (z+l) i = χ l * exp (B l z + B l l / 2) * F.value z i) :
    ∃ θ : V → I → ℂ, Nonempty (HasThetaCoords Λ t L B χ θ) := by
  choose k hk using fun z ↦ L.exists_landsIn (t z)
  let θ (z : V) (j : I) := F.value z (k z) * L.transition (k z) j (.of ℂ) (t z)
  have eval (z) (i j) (hi : LandsIn (t z) (L.opens i)) :
      θ z j = F.value z i * L.transition i j (.of ℂ) (t z) := by
    have glue := (gen.isSection j).2 (k z) i (.of ℂ) (t z) (hk z) hi
    have frame := F.changeChart z (k z) i (hk z) hi
    simp only [pow_one] at frame
    dsimp only at glue
    change F.value z (k z) * _ = _
    rw [glue, ← mul_assoc, frame]
  refine ⟨θ, ⟨⟨gen, data, fun j ↦ ⟨fun z ↦ ?_, ?_⟩, fun z ↦ ?_⟩⟩⟩
  · let i := k z
    obtain ⟨near, hol⟩ := ht z (gen.isRegularOn_transition i j) (hk z)
    exact (((F.analytic z i (hk z)).mul hol).congr
      (near.mono fun w hw ↦ (eval w i j hw).symm)).differentiableAt
  · intro l hl z
    let i := k z
    change θ (z+l) j = χ l * exp (B l z + B l l / 2) * θ z j
    rw [eval (z+l) i j ((hp l hl z).symm ▸ hk z), shift l hl z i (hk z), hp l hl z, eval z i j (hk z), mul_assoc]
  · exact (gen.isHomogeneousCoords_transition (hk z)).smul (F.unit z _ (hk z)).isUnit

variable {E : Type} [Field E] [CMType E] [WeilData E] {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A]
    {J K : Type} {R : LineBundle A.left J} {N : LineBundle A.left K}

local notation "W" => InfinitePlace E × Unit → ℂ
local notation "H" => fockForm (InfinitePlace E × Unit)
local notation "Λ" => realLattice E Unit

/-- A marked normalized frame of the reference and global generation of a
power imply the polarized presentation used by the standalone graph theorem.
The coordinate sections are read in the transported frame of the same power. -/
theorem HasPolarizedProjectivePower.of_referenceFrame
    (u : Uniformisation A W) (lat : u.lattice = Λ)
    (F : AnalyticPowerFrame R (atGeneric (O := ℂ) u.expMap) 1) {χ : W → ℂ}
    (unitχ : ∀ l ∈ Λ, ‖χ l‖ = 1)
    (shift : ∀ l ∈ Λ, ∀ z i, LandsIn (atGeneric (O := ℂ) u.expMap z) (R.opens i) →
      F.value (z+l) i = χ l * exp (H l z + H l l / 2) * F.value z i)
    {d : ℕ} (cls : N.picClass = d • R.picClass) (gen : N.IsLinearSystem) :
    HasPolarizedProjectivePower (E := E) R (atGeneric (O := ℂ) u.expMap) d := by
  let t := atGeneric (O := ℂ) u.expMap
  have hp : ∀ l ∈ Λ, ∀ z, t (z+l) = t z := lat ▸ u.atGeneric_add_of_mem
  have herm := (isHermitianAction_realLattice E Unit).isAppellHumbert
  have data : IsAppellHumbert (L := Λ) H χ := by
    refine ⟨herm.re_symm, unitχ, fun l hl m hm ↦ ?_⟩
    obtain ⟨i, hi⟩ := R.exists_landsIn (t 0)
    have hli : LandsIn (t l) (R.opens i) := by
      simpa only [zero_add] using (show LandsIn (t (0+l)) (R.opens i) from (hp l hl 0).symm ▸ hi)
    have h₁ := shift (l+m) (add_mem hl hm) 0 i hi
    have h₂ := shift m hm l i hli
    have h₃ := shift l hl 0 i hi
    simp only [zero_add, map_zero] at h₁ h₃
    rw [h₃] at h₂
    have pair := herm.sub_eq_riemannForm (u := m) (v := l)
    have ex : (H (l+m) (l+m)) / 2 + Real.pi * Complex.I * riemannForm H m l =
        H m l + H m m / 2 + H l l / 2 := by
      simp only [map_add, _root_.add_apply]
      linear_combination -(1/2 : ℂ) * pair
    apply mul_right_cancel₀ (mul_ne_zero (exp_ne_zero (H (l+m) (l+m) / 2)) (F.unit 0 i hi))
    calc
      χ (l+m) * (exp (H (l+m) (l+m) / 2) * F.value 0 i) = F.value (l+m) i := by rw [← mul_assoc, ← h₁]
      _ = χ m * exp (H m l + H m m / 2) * (χ l * exp (H l l / 2) * F.value 0 i) := h₂
      _ = χ l * χ m * (exp (H m l + H m m / 2) * exp (H l l / 2)) * F.value 0 i := by ring
      _ = _ := by rw [← exp_add, ← ex, exp_add]; ring
  obtain ⟨D, w, _, hD⟩ := (F.pow d (by simp)).exists_transport
    (show d • R.picClass = 1 • N.picClass by simpa using cls.symm) u.holomorphicAt
  have dshift (l) (hl : l ∈ Λ) (z) (i) (hi : LandsIn (t z) (N.opens i)) :
      D.value (z+l) i = (χ^d) l * exp ((d • H) l z + (d • H) l l / 2) * D.value z i := by
    obtain ⟨j, hj⟩ := R.exists_landsIn (t z)
    have eqn (v) (hj' : LandsIn (t v) (R.opens j)) (hi' : LandsIn (t v) (N.opens i)) :
        D.value v i = F.value v j ^ d * w (fun _ ↦ j, fun _ ↦ i) _ (t v) := hD v j i hj' hi'
    rw [eqn (z+l) ((hp l hl z).symm ▸ hj) ((hp l hl z).symm ▸ hi), hp l hl z, shift l hl z j hj, eqn z hj hi]
    simp only [mul_pow, Pi.pow_apply, ← exp_nat_mul, _root_.smul_apply, nsmul_eq_mul]
    rw [show (d : ℂ) * (H l z + H l l / 2) = d * H l z + d * H l l / 2 by ring]
    ring
  obtain ⟨θ, coord⟩ := D.exists_thetaCoords u.holomorphicAt gen hp (data.nsmul d) dshift
  exact ⟨_, N, θ, _, _, cls, coord, map_nsmul ..⟩


/-- Read the marked projective power from ordinary algebraic sections of the
reference power without choosing a projective presentation ahead of time. -/
theorem HasPolarizedProjectivePower.of_generatingSections
    (u : Uniformisation A W) (lat : u.lattice = Λ)
    (F : AnalyticPowerFrame R (atGeneric (O := ℂ) u.expMap) 1) {χ : W → ℂ}
    (unitχ : ∀ l ∈ Λ, ‖χ l‖ = 1)
    (shift : ∀ l ∈ Λ, ∀ z i, LandsIn (atGeneric (O := ℂ) u.expMap z) (R.opens i) →
      F.value (z+l) i = χ l * exp (H l z + H l l / 2) * F.value z i)
    {d : ℕ} {κ : Type} [Finite κ] (s : κ → (Fin d → J) → PointFn A.left)
    (hs : ∀ j, (R.pow d).IsSection (s j))
    (generates : ∀ i (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ A.left),
      LandsIn t ((R.pow d).opens i) → ∃ j, s j i _ t ≠ 0) :
    HasPolarizedProjectivePower (E := E) R (atGeneric (O := ℂ) u.expMap) d := by
  obtain ⟨p, cls, _⟩ := LineBundle.exists_picClass_eq_pull_hyperplane (𝟙 A.left) hs
    (fun i K _ t hi ↦ generates i K t (by simpa using hi))
  exact .of_referenceFrame u lat F unitχ shift
    (cls.symm.trans (LineBundle.picClass_pow ..)) (ProjSpace.isLinearSystem_hyperplaneBundle.pull p)

/-- A map identifying the exponentials and the reference class carries
the marked presentation to the chosen fibre, with the very same functions and form. -/
theorem HasPolarizedProjectivePower.of_markedPullback
    {X Y : Scheme.{0}} {ι ι' : Type} {L : LineBundle X ι} {M : LineBundle Y ι'}
    {e : W → (Spec (CommRingCat.of ℂ) ⟶ X)} {e' : W → (Spec (CommRingCat.of ℂ) ⟶ Y)}
    {d : ℕ} (h : HasPolarizedProjectivePower (E := E) M e' d)
    (f : X ⟶ Y) (points : ∀ z, e z ≫ f = e' z) (cls : L.picClass = (M.pull f).picClass) :
    HasPolarizedProjectivePower (E := E) L e d := by
  obtain ⟨ι, N, a, B, χ, hc, ⟨coords⟩, form⟩ := h
  refine ⟨ι, N.pull f, a, B, χ, ?_, ⟨⟨coords.isLinearSystem.pull f, coords.isAppellHumbert,
    coords.mem_thetaSpace, fun z ↦ ?_⟩⟩, form⟩
  · rw [cls, ← Pic.pull_picClass, hc, map_nsmul, Pic.pull_picClass]
  · change N.IsHomogeneousCoords (e z ≫ f) (a z)
    rw [points]
    exact coords.hasFieldCoords z

end ERH.VacuumDescent.CubicalFibreModel
