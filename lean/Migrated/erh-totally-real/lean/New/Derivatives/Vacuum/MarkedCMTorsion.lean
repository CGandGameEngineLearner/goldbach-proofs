import New.Derivatives.Vacuum.CubicalFibreUniformisation

/-!
# Finite adelic labels on the marked CM uniformisation

In the torsion diagram of Milne, *The Fundamental Theorem of Complex
Multiplication*, 3.13(b), the horizontal maps are evaluated on the periods of
the chosen uniformisation. Here the finite class of a rational label is taken
after division by the Weil scale idele. Thus its kernel on the intrinsic host
is the inverse half-ideal used by the theta dictionary.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space New.Variety

namespace ERH.VacuumDescent.CubicalFibreModel

variable {E K : Type} [Field E] [CMType E] [WeilData E] [Field K]
  {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
  (u : Uniformisation ((Over.pullback (complexBase σ)).obj M.group) (InfinitePlace E × Unit → ℂ))
  (hL : u.lattice = realLattice E Unit)

/-- Each normalized finite label admits a rational representative in the theta coordinates. -/
theorem exists_markedLabel (t : AdelicTorsion E Unit) :
    ∃ γ : Unit → E, torsionClass (finiteImage γ) = t :=
  denseRange_finiteImage.exists_mem_open (isOpen_preimage_torsionClass {t}) (Quot.exists_rep t)

include hL

/-- Two rational lifts give the same point of the marked fibre exactly when
their normalized finite classes agree. -/
theorem markedExpMap_eq_iff_torsionClass (γ δ : Unit → E) :
    markedExpMap (σ := σ) (M := M) u (realImage γ) = markedExpMap u (realImage δ) ↔
      torsionClass (finiteImage γ) = torsionClass (finiteImage δ) := by
  let f := markedExpMap (σ := σ) (M := M) u
  have hker := (markedExpMapOfBaseChange_spec
    (New.Variety.isGroupBaseChange_counit (complexBase σ) (A := M.group)) u).2.1
  change f (realImageHom γ) = f (realImageHom δ) ↔ _
  rw [← sub_eq_zero, ← map_sub, ← map_sub, hker, hL, mem_realLattice]
  have h : (∃ x ∈ idealLattice E Unit, realImage x = realImageHom (γ - δ)) ↔
      γ - δ ∈ idealLattice E Unit := by
    constructor
    · rintro ⟨x, hx, he⟩
      exact injective_realImageHom he ▸ hx
    · exact fun hx ↦ ⟨_, hx, rfl⟩
  rw [h, mem_idealLattice, map_sub, torsionClass_eq_iff]
  rfl

/-- The map on finite adelic torsion associated to the specified exponential.
A rational representative exists by strong approximation; the exact period
calculation proves independence of the representative. -/
def markedTorsionPoint : AdelicTorsion E Unit →+ (Over.mk (complexBase σ) ⟶ M.group) := by
  let rep := fun t : AdelicTorsion E Unit ↦ (exists_markedLabel t).choose
  have spec (t) : torsionClass (finiteImage (rep t)) = t := (exists_markedLabel t).choose_spec
  let f := (markedExpMap (σ := σ) (M := M) u).comp realImageHom
  have eq_iff (a b : Unit → E) : f a = f b ↔
      torsionClass (finiteImage a) = torsionClass (finiteImage b) :=
    markedExpMap_eq_iff_torsionClass u hL a b
  refine { toFun := fun t ↦ f (rep t), map_zero' := ?_, map_add' := ?_ }
  · rw [← f.map_zero, eq_iff, spec, map_zero, map_zero]
  · intro t v
    rw [← f.map_add, eq_iff, spec, map_add, map_add, spec, spec]

/-- Evaluation at an actual rational theta translation. -/
theorem markedTorsionPoint_apply (γ : Unit → E) :
    markedTorsionPoint u hL (torsionClass (finiteImage γ)) =
      markedExpMap (σ := σ) (M := M) u (realImage γ) :=
  (markedExpMap_eq_iff_torsionClass u hL _ _).2 (exists_markedLabel _).choose_spec

theorem markedTorsionPoint_injective : Function.Injective (markedTorsionPoint u hL) := by
  intro a b
  obtain ⟨γ, rfl⟩ := exists_markedLabel a
  obtain ⟨δ, rfl⟩ := exists_markedLabel b
  rw [markedTorsionPoint_apply, markedTorsionPoint_apply]
  exact (markedExpMap_eq_iff_torsionClass u hL _ _).mp

/-- Every point killed by a nonzero level has exactly one adelic label, killed
by the very same level. This includes all powers of the residue characteristic
on the complex fibre. -/
theorem existsUnique_markedTorsionPoint_of_nsmul {N : ℕ} (hN : N ≠ 0)
    (x : Over.mk (complexBase σ) ⟶ M.group) (hx : N • x = 0) :
    ∃! t : AdelicTorsion E Unit, markedTorsionPoint u hL t = x ∧ N • t = 0 := by
  let h := New.Variety.isGroupBaseChange_counit (complexBase σ) (A := M.group)
  obtain ⟨_, kernel, onto⟩ := markedExpMapOfBaseChange_spec h u
  obtain ⟨z, rfl⟩ := onto x
  rw [← map_nsmul, kernel, hL] at hx
  obtain ⟨γ, _, hγ⟩ := mem_realLattice.mp hx
  let δ := (N : E)⁻¹ • γ
  have hδ : N • δ = γ := by
    rw [← Nat.cast_smul_eq_nsmul E, smul_inv_smul₀ (Nat.cast_ne_zero.mpr hN)]
  have hz : realImage δ = z := by
    apply nsmul_right_injective hN
    calc N • realImage δ = realImage (N • δ) := (map_nsmul realImageHom N δ).symm
         _ = N • z := hδ ▸ hγ
  refine ⟨torsionClass (finiteImage δ), ⟨?_, ?_⟩, fun t ht ↦ ?_⟩
  · rw [markedTorsionPoint_apply, hz]
  · apply markedTorsionPoint_injective u hL
    rw [map_nsmul, markedTorsionPoint_apply, hz, map_zero, ← map_nsmul]
    exact (kernel _).2 (hL.symm ▸ hx)
  · apply markedTorsionPoint_injective u hL
    rw [ht.1, markedTorsionPoint_apply, hz]

end ERH.VacuumDescent.CubicalFibreModel
namespace ERH.CMReciprocity

open New.Variety

variable {E : Type} [Field E] [NumberField E]

/-- An integral finite multiplier preserves the annihilating level of a label. -/
theorem nsmul_torsionClass_smul_eq_zero {N : ℕ} (a : Ô E) (x : Unit → 𝔸f E)
    (h : N • torsionClass x = 0) : N • torsionClass (a.val • x) = 0 := by
  rw [← map_nsmul, torsionClass_eq_zero] at h ⊢
  rw [smul_comm N a.val]
  exact stdLattice.smul_mem_stdLattice a.property h

/-- The finite annihilator is precisely the denominator in the rational
period lattice, with the Weil idele included in the label. -/
theorem nsmul_torsionClass_finiteImage_eq_zero_iff {F : Type} [Field F] [CMType F] [WeilData F]
    (N : ℕ) (γ : Unit → F) :
    N • torsionClass (finiteImage γ) = 0 ↔ (N : F) • γ ∈ idealLattice F Unit := by
  rw [← map_nsmul, torsionClass_eq_zero, Nat.cast_smul_eq_nsmul, mem_idealLattice, map_nsmul]
  rfl

/-- The normalized rank-one generator at a principal level in the finite adelic
coordinates of Milne 3.2(a). The physical half-ideal is already included in
the map from these coordinates to the marked points. -/
def divisionGenerator (c : 𝓞 E) : AdelicTorsion E Unit :=
  frameTorsionClass 1 (fun _ ↦ (c : E)⁻¹)

private theorem frame_zero_iff_integral (y : Unit → E) :
    frameTorsionClass 1 y = 0 ↔ IsIntegral ℤ (y ()) := by
  simp [frameTorsionClass, frameCoords, algebraMap_mem_Ô]
  exact ⟨fun h ↦ h (), fun h _ ↦ h⟩

theorem smul_divisionGenerator_eq_zero_iff (a c : 𝓞 E) (hc : c ≠ 0) :
    a • divisionGenerator c = 0 ↔ c ∣ a := by
  rw [divisionGenerator, ← map_smul, frame_zero_iff_integral]
  change IsIntegral ℤ ((a : E) * (c : E)⁻¹) ↔ _
  have hc' : (c : E) ≠ 0 := by exact_mod_cast hc
  constructor
  · intro h
    refine ⟨⟨_, h⟩, RingOfIntegers.ext ?_⟩
    change (a : E) = c * (a * (c : E)⁻¹)
    field_simp
  · rintro ⟨b, rfl⟩
    convert b.isIntegral_coe using 1
    push_cast
    field_simp

/-- Every class annihilated by the level is an integral multiple of this
generator, even when the physical period ideal is nonprincipal. -/
theorem exists_smul_divisionGenerator_iff (c : 𝓞 E) (hc : c ≠ 0)
    (t : AdelicTorsion E Unit) : (∃ a : 𝓞 E, a • divisionGenerator c = t) ↔ c • t = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    rw [smul_comm c a, (smul_divisionGenerator_eq_zero_iff c c hc).2 dvd_rfl, smul_zero]
  · obtain ⟨y, rfl⟩ := frameTorsionClass_surjective (g := 1) t
    rw [← map_smul, frame_zero_iff_integral]
    intro hy
    let a : 𝓞 E := ⟨(c : E) * y (), hy⟩
    refine ⟨a, ?_⟩
    rw [divisionGenerator, ← map_smul]
    congr 1
    funext i
    cases i
    change ((c : E) * y ()) * (c : E)⁻¹ = y ()
    field_simp [show (c : E) ≠ 0 by exact_mod_cast hc]

/-- A finite-level CM-linear map is determined by its value on one division
point. In particular an endomorphism is an actual integral scalar modulo the
level. This is the homothety step before comparing the isogeny and Galois
actions in Milne 3.2(a). -/
theorem exists_scalar_on_division (c : 𝓞 E) (hc : c ≠ 0)
    (f : Module.End (𝓞 E) (Submodule.torsionBy (𝓞 E) (AdelicTorsion E Unit) c)) :
    ∃ a : 𝓞 E, ∀ t, f t = a • t := by
  let gen : Submodule.torsionBy (𝓞 E) (AdelicTorsion E Unit) c :=
    ⟨divisionGenerator c, (smul_divisionGenerator_eq_zero_iff c c hc).2 dvd_rfl⟩
  obtain ⟨a, ha⟩ := (exists_smul_divisionGenerator_iff c hc (f gen)).2 (f gen).property
  have hgen : f gen = a • gen := Subtype.ext ha.symm
  refine ⟨a, fun t ↦ ?_⟩
  obtain ⟨b, hb⟩ := (exists_smul_divisionGenerator_iff c hc t).2 t.property
  have ht : b • gen = t := Subtype.ext hb
  rw [← ht, map_smul, hgen, smul_comm b a]

theorem scalar_on_division_eq_iff (a b c : 𝓞 E) (hc : c ≠ 0) :
    (∀ t : Submodule.torsionBy (𝓞 E) (AdelicTorsion E Unit) c, a • t = b • t) ↔ c ∣ a - b := by
  let gen : Submodule.torsionBy (𝓞 E) (AdelicTorsion E Unit) c :=
    ⟨divisionGenerator c, (smul_divisionGenerator_eq_zero_iff c c hc).2 dvd_rfl⟩
  constructor
  · intro h
    apply (smul_divisionGenerator_eq_zero_iff (a - b) c hc).1
    rw [sub_smul, sub_eq_zero]
    exact congrArg Subtype.val (h gen)
  · rintro ⟨d, hd⟩ t
    apply Subtype.ext
    change a • t.val = b • t.val
    rw [← sub_eq_zero, ← sub_smul, hd, mul_comm c d, mul_smul, show c • t.val = 0 from t.property, smul_zero]

/-- At a principal level the relative action of two isomorphisms of the
division group is an algebraic integer prime to that level. Its inverse
modulo the level is obtained from the inverse relative isomorphism. -/
theorem exists_coprime_scalar_on_division {V : Type*} [AddCommGroup V] [Module (𝓞 E) V]
    (c : 𝓞 E) (hc : c ≠ 0)
    (f g : Submodule.torsionBy (𝓞 E) (AdelicTorsion E Unit) c ≃ₗ[𝓞 E] V) :
    ∃ a b : 𝓞 E, IsCoprime a c ∧ c ∣ a * b - 1 ∧ (∀ t, f (a • t) = g t) ∧
      ∀ d : 𝓞 E, (∀ t, f (d • t) = g t) ↔ c ∣ d - a := by
  let e := g.trans f.symm
  obtain ⟨a, ha⟩ := exists_scalar_on_division c hc e.toLinearMap
  obtain ⟨b, hb⟩ := exists_scalar_on_division c hc e.symm.toLinearMap
  have hab : c ∣ a * b - 1 := (scalar_on_division_eq_iff (a * b) 1 c hc).1 (by
    intro t
    rw [one_smul, mul_smul, ← hb, ← ha]
    exact e.apply_symm_apply _)
  obtain ⟨k, hk⟩ := hab
  have acts (t) : f (a • t) = g t := by
    rw [← ha]
    exact f.apply_symm_apply _
  refine ⟨a, b, ⟨b, -k, ?_⟩, ⟨k, hk⟩, acts, fun d ↦ ?_⟩
  · linear_combination hk
  · rw [← scalar_on_division_eq_iff d a c hc]
    exact ⟨fun h t ↦ f.injective ((h t).trans (acts t).symm), fun h t ↦ (congrArg f (h t)).trans (acts t)⟩

/-- Strong approximation in the fractional ideal comparing two marked
periods. At level N, a single nonzero rational multiplier takes the source
lattice into the target lattice and has normalized multiplier congruent to
the specified integral idele. Here k is the source frame divided by the
target frame. -/
theorem exists_rational_frame_approx (k : (𝔸f E)ˣ) (a : (Ô E)ˣ) {N : ℕ} (hN : N ≠ 0) :
    ∃ q : Eˣ, ∃ z : Ô E,
      k.val * algebraMap E (𝔸f E) q.val = a.val.val + (N : 𝔸f E) * z.val := by
  let n := (isUnit_natCast_finAdele (E := E) hN).unit
  let u := Units.map (Ô E).subtype.toMonoidHom a
  let U : Set (𝔸f E) := {x | x ≠ 0 ∧ n.inv * (k.val * x - u.val) ∈ Ô E}
  have hopen : IsOpen U := isOpen_ne.inter (isOpen_Ô.preimage (by fun_prop))
  have hx : (k⁻¹ * u).val ∈ U := by
    refine ⟨(k⁻¹ * u).ne_zero, ?_⟩
    simp [Units.val_mul, ← mul_assoc]
  obtain ⟨q, hq⟩ := denseRange_algebraMap_finAdele.exists_mem_open hopen ⟨_, hx⟩
  refine ⟨Units.mk0 q (fun h ↦ hq.1 (by simp [h])), ⟨_, hq.2⟩, ?_⟩
  change k.val * algebraMap E (𝔸f E) q = u.val +
    (N : 𝔸f E) * (n.inv * (k.val * algebraMap E (𝔸f E) q - u.val))
  rw [← (isUnit_natCast_finAdele (E := E) hN).unit_spec, ← mul_assoc, n.val_inv, one_mul]
  abel

/-- One rational multiplier acts on every N-division label in two possibly
different half-ideal lattices. It also maps the full source period lattice
into the target. No principal period ideal is required. -/
theorem exists_rational_on_marked_level {E : Type} [Field E] [CMType E] [WeilData E] {pe : PlaceEmbedding E}
    [WeilData (WithPlaceEmbedding E pe)] (a : (Ô E)ˣ) {N : ℕ} (hN : N ≠ 0) :
    ∃ q : Eˣ,
      (∀ γ ∈ idealLattice E Unit, q.val • γ ∈ idealLattice (WithPlaceEmbedding E pe) Unit) ∧
      ∀ γ : Unit → E, (N : E) • γ ∈ idealLattice E Unit →
        torsionClass (E := E) (finiteImage (E := WithPlaceEmbedding E pe) (q.val • γ)) =
          torsionClass (a.val.val • finiteImage (E := E) γ) := by
  let α := WeilData.α (E := E)
  let β : (𝔸f E)ˣ := WeilData.α (E := WithPlaceEmbedding E pe)
  obtain ⟨q, z, hq⟩ := exists_rational_frame_approx (β⁻¹ * α) a hN
  have factor (γ : Unit → E) (i : Unit) :
      finiteImage (E := WithPlaceEmbedding E pe) (q.val • γ) i =
        (a.val.val + (N : 𝔸f E) * z.val) * finiteImage (E := E) γ i := by
    rw [← hq]
    change β.inv * algebraMap E (𝔸f E) (q.val * γ i) =
      (β.inv * α.val * algebraMap E (𝔸f E) q.val) * (α.inv * algebraMap E (𝔸f E) (γ i))
    rw [map_mul]
    linear_combination -(β.inv * algebraMap E (𝔸f E) q.val * algebraMap E (𝔸f E) (γ i)) * α.val_inv
  refine ⟨q, fun γ hγ i ↦ ?_, fun γ hγ ↦ torsionClass_eq_iff.mpr fun i ↦ ?_⟩
  · change finiteImage (E := WithPlaceEmbedding E pe) (q.val • γ) i ∈ Ô E
    rw [factor]
    exact mul_mem (add_mem a.val.property (mul_mem (natCast_mem _ _) z.property)) (hγ i)
  · change (show 𝔸f E from finiteImage (E := WithPlaceEmbedding E pe) (q.val • γ) i) -
      a.val.val * finiteImage (E := E) γ i ∈ Ô E
    have hNi : (N : 𝔸f E) * finiteImage (E := E) γ i ∈ Ô E := by
      have hi : finiteImage (E := E) ((N : E) • γ) i ∈ Ô E := hγ i
      change α.inv * algebraMap E (𝔸f E) ((N : E) * γ i) ∈ Ô E at hi
      change (N : 𝔸f E) * (α.inv * algebraMap E (𝔸f E) (γ i)) ∈ Ô E
      simpa only [map_mul, map_natCast, mul_left_comm] using hi
    rw [factor, add_mul, add_sub_cancel_left, mul_comm (N : 𝔸f E), mul_assoc]
    exact mul_mem z.property hNi

end ERH.CMReciprocity

namespace ERH.CMReciprocity

variable {E : Type} [Field E] [NumberField E]

/-- A finite adele is detected by its products with all finite vectors,
modulo the integral lattice. -/
theorem adelicScalar_ext {a b : 𝔸f E}
    (h : ∀ x : Unit → 𝔸f E, torsionClass (a • x) = torsionClass (b • x)) : a = b := by
  apply eq_of_sub_eq_zero
  apply eq_zero_of_forall_mul_integral
  intro x
  have hx := torsionClass_eq_iff.mp (h (fun _ ↦ x)) ()
  simpa [mul_sub, sub_mul, mul_comm x] using hx

/-- The scalar on the whole torsion group is a single integral finite adele.
Rank-one compactness gives its action on rational vectors. Evaluation at one
proves integrality, and strong approximation extends the identity to every
finite vector. -/
theorem existsUnique_integralAdelicScalar (f : Module.End (𝓞 E) (AdelicTorsion E Unit)) :
    ∃! a : Ô E, ∀ x : Unit → 𝔸f E, f (torsionClass x) = torsionClass (a.val • x) := by
  obtain ⟨m, hm⟩ := exists_matrix_torsionClass_eq (f.comp (frameTorsionClass 1))
  let a := m () ()
  have hr (r : E) : f (torsionClass (fun _ : Unit ↦ algebraMap E (𝔸f E) r)) =
      torsionClass (fun _ : Unit ↦ a * algebraMap E (𝔸f E) r) := by
    have frame : frameCoords (1 : GL Unit (𝔸f E)) (fun _ ↦ r) =
        fun _ ↦ algebraMap E (𝔸f E) r := by
      simp [frameCoords]
      rfl
    have h := (hm (fun _ ↦ r)).symm
    change f (torsionClass (frameCoords 1 (fun _ ↦ r))) =
      torsionClass (m.mulVec (frameCoords 1 (fun _ ↦ r))) at h
    rw [frame] at h
    refine h.trans (congrArg torsionClass ?_)
    funext i
    cases i
    simp [Matrix.mulVec, dotProduct, a]
  have ha : a ∈ Ô E := by
    have h1 : torsionClass (fun _ : Unit ↦ (1 : 𝔸f E)) = 0 :=
      torsionClass_eq_zero.mpr fun _ ↦ one_mem _
    have h0 : torsionClass (fun _ : Unit ↦ a) = 0 := by simpa [h1] using (hr 1).symm
    exact torsionClass_eq_zero.mp h0 ()
  have acts (x : Unit → 𝔸f E) : f (torsionClass x) = torsionClass (a • x) := by
    obtain ⟨r, h⟩ := exists_sub_mem_Ô (x ())
    have hx : torsionClass x = torsionClass (fun _ : Unit ↦ algebraMap E (𝔸f E) r) :=
      torsionClass_eq_iff.mpr fun _ ↦ h
    rw [hx, hr]
    apply torsionClass_eq_iff.mpr
    intro i
    cases i
    change a * algebraMap E (𝔸f E) r - a * x () ∈ Ô E
    rw [← mul_sub]
    exact mul_mem ha (by simpa using neg_mem h)
  exact ⟨⟨a, ha⟩, acts, fun _ hb ↦ Subtype.ext (adelicScalar_ext fun x ↦ (hb x).symm.trans (acts x))⟩

/-- An integral CM-linear isomorphism of the full torsion gives an integral
idele, with its inverse obtained from the inverse isomorphism. -/
theorem existsUnique_unitAdelicScalar (e : AdelicTorsion E Unit ≃ₗ[𝓞 E] AdelicTorsion E Unit) :
    ∃! a : (Ô E)ˣ, ∀ x : Unit → 𝔸f E, e (torsionClass x) = torsionClass (a.val.val • x) := by
  obtain ⟨a, ha, _⟩ := existsUnique_integralAdelicScalar e.toLinearMap
  obtain ⟨b, hb, _⟩ := existsUnique_integralAdelicScalar e.symm.toLinearMap
  have hab : a * b = 1 := by
    apply Subtype.ext
    apply adelicScalar_ext
    intro x
    change torsionClass ((a.val * b.val) • x) = torsionClass ((1 : 𝔸f E) • x)
    rw [mul_smul, ← ha, ← hb, one_smul]
    exact e.apply_symm_apply _
  refine ⟨⟨a, b, hab, mul_comm a b ▸ hab⟩, ha, fun c hc ↦ ?_⟩
  exact Units.ext (Subtype.ext (adelicScalar_ext fun x ↦ (hc x).symm.trans (ha x)))

end ERH.CMReciprocity

namespace ERH.VacuumDescent.CubicalFibreModel

variable {E K : Type} [Field E] [CMType E] [WeilData E] [Field K]
  {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
  [ModuleObj (𝓞 E) M.group]
  (u : Uniformisation ((Over.pullback (complexBase σ)).obj M.group) (InfinitePlace E × Unit → ℂ))
  (hL : u.lattice = realLattice E Unit)
  (hCM : ∀ (b : 𝓞 E) z, markedExpMap (M := M) (σ := σ) u
    (fun i ↦ Φ i.1 (b : E) * z i) = b • markedExpMap u z)

/-- The finite labelling is linear for the integral CM action of the model. -/
def markedTorsionLinear : AdelicTorsion E Unit →ₗ[𝓞 E] (Over.mk (complexBase σ) ⟶ M.group) where
  __ := markedTorsionPoint u hL
  map_smul' b t := by
    obtain ⟨γ, rfl⟩ := exists_markedLabel t
    have hfin : finiteImage ((b : E) • γ) = b • finiteImage γ := by
      rw [map_smul]
      rfl
    change markedTorsionPoint u hL (b • torsionClass (finiteImage γ)) = _
    rw [← map_smul, ← hfin, markedTorsionPoint_apply]
    change _ = b • markedTorsionPoint u hL (torsionClass (finiteImage γ))
    rw [markedTorsionPoint_apply, ← hCM]
    congr 1
    funext i
    exact realImage_smul_apply γ _ i

theorem mem_range_markedTorsionLinear_iff (x : Over.mk (complexBase σ) ⟶ M.group) :
    x ∈ (markedTorsionLinear u hL hCM).range ↔ ∃ N : ℕ, N ≠ 0 ∧ N • x = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨N, hn, ht⟩ := exists_nsmul_adelicTorsion_eq_zero t
    exact ⟨N, hn, by rw [← map_nsmul, ht, map_zero]⟩
  · rintro ⟨N, hn, hx⟩
    obtain ⟨t, ht, _⟩ := existsUnique_markedTorsionPoint_of_nsmul u hL hn x hx
    exact ⟨t, ht.1⟩

/-- Conjugating an algebraic point means precomposing it with the map on
spectra. The CM action on the integral scheme commutes with that operation. -/
def conjugatePointEquiv (τ : ℂ ≃+* ℂ) :
    (Over.mk (complexBase σ) ⟶ M.group) ≃ₗ[𝓞 E]
      (Over.mk (complexBase (τ.toRingHom.comp σ)) ⟶ M.group) := by
  let e : Over.mk (complexBase (τ.toRingHom.comp σ)) ≅ Over.mk (complexBase σ) :=
    Over.isoMk (Scheme.Spec.mapIso (τ.toCommRingCatIso.op)) ((Spec.map_comp _ _).symm)
  exact {
    toFun := fun x ↦ e.hom ≫ x
    invFun := fun y ↦ e.inv ≫ y
    left_inv := fun x ↦ e.inv_hom_id_assoc x
    right_inv := fun x ↦ e.hom_inv_id_assoc x
    map_add' := fun _ _ ↦ comp_add ..
    map_smul' := fun _ _ ↦ ModuleObj.comp_smul .. }

omit [CMType E] [WeilData E] in
theorem conjugatePointEquiv_left (τ : ℂ ≃+* ℂ) (x : Over.mk (complexBase σ) ⟶ M.group) :
    (conjugatePointEquiv (E := E) τ x).left = specMap τ.toRingHom ≫ x.left := rfl

end ERH.VacuumDescent.CubicalFibreModel
