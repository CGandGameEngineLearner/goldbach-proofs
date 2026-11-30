import New.Derivatives.Vacuum.ParallelogramFrame

/-! # The theta-group commutator on fibres of a parallelogram line

An algebraic translation isomorphism has a scalar coefficient in the
Appell–Humbert frame. Its normalized absolute value is periodic. Liouville's
theorem determines the coefficient up to its value at the origin.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry New Complex Variety

namespace ERH.VacuumDescent.CubicalFibreModel

variable {V : Type} [FinComplexSpace V] {Y : Scheme.{0}} {I : Type} {L : LineBundle Y I}
    {t : V → (Spec (CommRingCat.of ℂ) ⟶ Y)}

/-- Tensor the frame on the full chart cover of the algebraic tensor power. -/
def AnalyticPowerFrame.tensorPower (F : AnalyticPowerFrame L t 1) (n : ℕ) :
    AnalyticPowerFrame (L.pow n) t 1 where
  value z i := ∏ k, F.value z (i k)
  unit z i hi := Finset.prod_ne_zero_iff.mpr fun k _ ↦ F.unit z _ ((landsIn_iInf _).mp hi k)
  analytic z i hi := Finset.analyticAt_fun_prod _ fun k _ ↦ F.analytic z _ ((landsIn_iInf _).mp hi k)
  changeChart z i j hi hj := by
    simp only [pow_one, LineBundle.pow, LineBundle.pi_transition,
      Finset.prod_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by
      simpa only [pow_one] using F.changeChart z (i k) (j k) ((landsIn_iInf _).mp hi k) ((landsIn_iInf _).mp hj k)

private def inverseFrame {s : I → PointFn Y} (hs : L.IsFrame s) (ht : ∀ z, HolomorphicAt t z) :
    AnalyticPowerFrame L t 1 where
  value z i := (s i (.of ℂ) (t z))⁻¹
  unit z i hi := inv_ne_zero (hs.2 i _ _ hi).ne_zero
  analytic z i hi := ((ht z (hs.1.1 i) hi).2).inv (hs.2 i _ _ hi).ne_zero
  changeChart z i j hi hj := by
    rw [pow_one, hs.1.2 i j _ _ hi hj, mul_inv_rev]
    simp [(L.isUnit_transition hi hj).ne_zero]

section

variable {R : Type} [CommRing R] [ValuativeArc R] {A : Over (Spec (CommRingCat.of R))} [AddObj A] {N : LineBundle A.left I}
    (u : Uniformisation A V)

private def translatedFrame (F : AnalyticPowerFrame N (atGeneric (O := R) u.expMap) 1) (a : V) :
    AnalyticPowerFrame (N.pull (translation (u.expMap a)).left) (atGeneric (O := R) u.expMap) 1 where
  value z i := F.value (z+a) i
  unit z i hi := F.unit _ _ ((u.atGeneric_add a z).symm ▸ landsIn_preimage.mp hi)
  analytic z i hi := (F.analytic _ _ ((u.atGeneric_add a z).symm ▸ landsIn_preimage.mp hi)).comp
    ((analyticAt_id (𝕜 := ℂ) (z := z)).add (analyticAt_const (v := a)))
  changeChart z i j hi hj := by
    simpa only [LineBundle.pull_transition, PointFn.pull, ← u.atGeneric_add] using
      F.changeChart (z+a) i j ((u.atGeneric_add a z).symm ▸ landsIn_preimage.mp hi)
        ((u.atGeneric_add a z).symm ▸ landsIn_preimage.mp hj)

/-- Formula for an algebraic isomorphism with a translate, evaluated on the
specified fibres. Its only free scalar is independent of the point and charts. -/
theorem translationFrame_coefficient (F : AnalyticPowerFrame N (atGeneric (O := R) u.expMap) 1)
    {B : RealComplexForm V} {χ : V → ℂ} (data : IsAppellHumbert (L := u.lattice) B χ)
    (shift : ∀ l ∈ u.lattice, ∀ z i, LandsIn (atGeneric (O := R) u.expMap z) (N.opens i) →
      F.value (z+l) i = χ l * exp (B l z + B l l / 2) * F.value z i)
    (a : V) {w : I × I → PointFn A.left}
    (hw : (N.mul (N.pull (translation (u.expMap a)).left).inv).IsFrame w) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z i j, LandsIn (atGeneric (O := R) u.expMap z) (N.opens i) →
      LandsIn (atGeneric (O := R) u.expMap (z+a)) (N.opens j) →
      w (i,j) (.of ℂ) (atGeneric (O := R) u.expMap z) =
        c * exp (-B a z) * F.value (z+a) j / F.value z i := by
  let t := atGeneric (O := R) u.expMap
  let M := N.mul (N.pull (translation (u.expMap a)).left).inv
  let D := F.tensor (translatedFrame u F a).dual
  obtain ⟨g, hol, unit, coeff⟩ := D.exists_ratio (inverseFrame hw u.holomorphicAt) u.holomorphicAt
  have eqn z i j (hi : LandsIn (t z) (N.opens i)) (hj : LandsIn (t (z+a)) (N.opens j)) :
      g z * F.value (z+a) j = F.value z i * w (i,j) (.of ℂ) (t z) := by
    have h : LandsIn (t z) (M.opens (i,j)) :=
      landsIn_inf.mpr ⟨hi, landsIn_preimage.mpr ((u.atGeneric_add a z) ▸ hj)⟩
    have q := coeff z (i,j) h
    change g z * (w (i,j) _ (t z))⁻¹ = F.value z i * (F.value (z+a) j)⁻¹ at q
    field_simp [(hw.2 _ _ _ h).ne_zero, F.unit _ _ hj] at q
    exact q.trans (mul_comm ..)
  have period (l : V) (hl : l ∈ u.lattice) (z : V) :
      g (z+l) * exp (B l a) = g z := by
    obtain ⟨i, hi⟩ := N.exists_landsIn (t z)
    obtain ⟨j, hj⟩ := N.exists_landsIn (t (z+a))
    have perm : z + l + a = z + a + l := add_right_comm ..
    have per (v : V) : t (v+l) = t v := u.atGeneric_add_of_mem l hl v
    have q := eqn (z+l) i j ((per z).symm ▸ hi)
      (perm.symm ▸ (per (z+a)).symm ▸ hj)
    rw [perm, shift l hl (z+a) j hj, shift l hl z i hi, per z] at q
    rw [show B l (z+a) + B l l / 2 = (B l z + B l l / 2) + B l a by rw [map_add]; ring, exp_add] at q
    have hn : χ l ≠ 0 := norm_ne_zero_iff.mp (by rw [data.norm_eq_one l hl]; exact one_ne_zero)
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hn (exp_ne_zero (B l z + B l l / 2))) (F.unit _ _ hj))
    linear_combination q - (χ l * exp (B l z + B l l / 2)) * eqn z i j hi hj
  let f (z : V) := g z * exp (B a z)
  have hf : Differentiable ℂ f := fun z ↦ ((hol z).mul ((B a).analyticAt z).cexp).differentiableAt
  have compact : IsCompact (Set.range fun z ↦ ‖f z‖) := by
    refine IsZLattice.isCompact_range_of_periodic u.lattice _ hf.continuous.norm fun z l hl ↦ ?_
    have p := congrArg norm (period l hl z)
    simp only [norm_mul, norm_exp] at p
    simp only [f, map_add, exp_add, norm_mul, norm_exp]
    rw [data.re_symm a l]
    linear_combination Real.exp (B a z).re * p
  obtain ⟨C, hC⟩ := compact.bddAbove
  have const (z : V) := hf.apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.mpr ⟨C, Set.forall_mem_range.mpr fun v ↦ hC ⟨v,rfl⟩⟩) z 0
  have gz z : g z = g 0 * exp (-B a z) := by
    have e := const z
    simp only [f, map_zero, exp_zero, mul_one] at e
    rw [← e, exp_neg, mul_inv_cancel_right₀ (exp_ne_zero _)]
  refine ⟨g 0, unit 0, fun z i j hi hj ↦ (eq_div_iff (F.unit _ _ hi)).mpr ?_⟩
  rw [← gz, eqn z i j hi hj, mul_comm]

end

variable {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A] {N : LineBundle A.left I}
    (u : Uniformisation A V)

/-- The theta-group phase on the fibre at the identity. The two products
are the two composites to the common fibre at `x+y`. Witnesses are
algebraic isomorphisms of the line bundles on the whole variety. -/
def HasFibreCommutator (N : LineBundle A.left I) (x y : ComplexPoint A) (c : ℂ) : Prop :=
  ∃ (f g : I × I → PointFn A.left),
    (N.mul (N.pull (translation x).left).inv).IsFrame f ∧
    (N.mul (N.pull (translation y).left).inv).IsFrame g ∧
    ∃ i j k s, LandsIn (0 : ComplexPoint A).left (N.opens i) ∧ LandsIn x.left (N.opens j) ∧
      LandsIn y.left (N.opens k) ∧ LandsIn (x+y).left (N.opens s) ∧
      f (i,j) (.of ℂ) (0 : ComplexPoint A).left * g (j,s) (.of ℂ) x.left =
        c * (g (i,k) (.of ℂ) (0 : ComplexPoint A).left * f (k,s) (.of ℂ) y.left)

/-- The scalar computed on a single occupied fibre is the Fourier character
of the alternating form. This equality also holds when all global sections vanish. -/
theorem riemannPhase_of_fibreCommutator (F : AnalyticPowerFrame N (atGeneric (O := ℂ) u.expMap) 1)
    {B : RealComplexForm V} {χ : V → ℂ} (data : IsAppellHumbert (L := u.lattice) B χ)
    (shift : ∀ l ∈ u.lattice, ∀ z i, LandsIn (atGeneric (O := ℂ) u.expMap z) (N.opens i) →
      F.value (z+l) i = χ l * exp (B l z + B l l / 2) * F.value z i)
    {a b : V} {c : ℂ} (h : HasFibreCommutator N (u.expMap a) (u.expMap b) c) :
    c = B.riemannPhase a b := by
  obtain ⟨f, g, hf, hg, i, j, k, s, hi, hj, hk, hs, comp⟩ := h
  obtain ⟨p, hp, eqp⟩ := translationFrame_coefficient u F data shift a hf
  obtain ⟨q, hq, eqq⟩ := translationFrame_coefficient u F data shift b hg
  simp only [atGeneric_eq] at eqp eqq
  have hi' : LandsIn (u.expMap 0).left (N.opens i) := (map_zero u.expMap).symm ▸ hi
  have hs' : LandsIn (u.expMap (a+b)).left (N.opens s) := (map_add u.expMap a b).symm ▸ hs
  have e₁ := eqp 0 i j hi' (by simpa only [zero_add] using hj)
  have e₂ := eqq a j s hj hs'
  have e₃ := eqq 0 i k hi' (by simpa only [zero_add] using hk)
  have e₄ := eqp b k s hk (add_comm a b ▸ hs')
  simp only [map_zero, zero_add, neg_zero, exp_zero, mul_one] at e₁ e₃
  rw [add_comm b a] at e₄
  rw [e₁, e₂, e₃, e₄] at comp
  have red : exp (-B b a) = c * exp (-B a b) := by
    field_simp [F.unit _ _ hi', F.unit _ _ hj, F.unit _ _ hk, F.unit _ _ hs', hp, hq] at comp
    linear_combination comp
  rw [RealComplexForm.riemannPhase, coe_fourierChar_eq_exp, ← data.sub_eq_riemannForm, exp_sub]
  apply (eq_div_iff (exp_ne_zero _)).mpr
  simp only [exp_neg] at red
  field_simp at red
  linear_combination -red

/-- Commutators on tensor-power fibres read the Riemann form multiplied by the
power. The chosen charts may use different indices in every tensor factor. -/
theorem power_riemannPhase_of_fibreCommutator
    (F : AnalyticPowerFrame N (atGeneric (O := ℂ) u.expMap) 1)
    {B : RealComplexForm V} {χ : V → ℂ} (data : IsAppellHumbert (L := u.lattice) B χ)
    (shift : ∀ l ∈ u.lattice, ∀ z i, LandsIn (atGeneric (O := ℂ) u.expMap z) (N.opens i) →
      F.value (z+l) i = χ l * exp (B l z + B l l / 2) * F.value z i)
    (n : ℕ) {a b : V} {c : ℂ} (h : HasFibreCommutator (N.pow n) (u.expMap a) (u.expMap b) c) :
    c = (n • B).riemannPhase a b := by
  apply riemannPhase_of_fibreCommutator u (F.tensorPower n) (data.nsmul n) _ h
  intro l hl z i hi
  change (∏ k, F.value (z+l) (i k)) = _ * ∏ k, F.value z (i k)
  simp only [fun k ↦ shift l hl z (i k) ((landsIn_iInf _).mp hi k), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Pi.pow_apply, ← exp_nat_mul,
    _root_.smul_apply, nsmul_eq_mul]
  ring_nf

variable {Z : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Z] {P₀ : LineBundle Z.left I}

/-- Each division point lifts to the algebraic theta group of the corresponding
power. At the identity the quotient of the two composite fibre maps is a
well-defined scalar, since both maps are invertible. -/
theorem exists_fibreCommutator_of_torsion {m : ℕ} (par : P₀.picClass.ParallelogramLaw)
    {x y : ComplexPoint Z} (hx : m • x = 0) (hy : m • y = 0) :
    ∃ c, HasFibreCommutator (P₀.pow m) x y c := by
  let P := P₀.pow m
  have lift (z : ComplexPoint Z) (hz : m • z = 0) :
      ∃ f, (P.mul (P.pull (translation z).left).inv).IsFrame f := by
    have ex : ∃ Φ, IsTranslationLift P z Φ := by
      apply exists_isTranslationLift_iff.mpr
      rw [LineBundle.picClass_pow, par.nsmul_pairing_eq_pairing_nsmul, ← comp_nsmul, hz, comp_zero]
      simp [Pic.pairing]
    obtain ⟨_, f, hf, _⟩ := ex
    exact ⟨f, hf⟩
  obtain ⟨f, hf⟩ := lift x hx
  obtain ⟨g, hg⟩ := lift y hy
  obtain ⟨i, hi⟩ := P.exists_landsIn (0 : ComplexPoint Z).left
  obtain ⟨j, hj⟩ := P.exists_landsIn x.left
  obtain ⟨k, hk⟩ := P.exists_landsIn y.left
  obtain ⟨s, hs⟩ := P.exists_landsIn (x+y).left
  have tr (v z : ComplexPoint Z) : v.left ≫ (translation z).left = (v+z).left := by
    simp [← Over.comp_left, translation, comp_add]
  have hg' := (hg.2 (i,k) (.of ℂ) (0 : ComplexPoint Z).left
    (landsIn_inf.mpr ⟨hi, landsIn_preimage.mpr (by simpa only [tr, zero_add] using hk)⟩)).ne_zero
  have hf' := (hf.2 (k,s) (.of ℂ) y.left
    (landsIn_inf.mpr ⟨hk, landsIn_preimage.mpr (by simpa only [tr, add_comm y x] using hs)⟩)).ne_zero
  exact ⟨_, f, g, hf, hg, i, j, k, s, hi, hj, hk, hs, (div_mul_cancel₀ _ (mul_ne_zero hg' hf')).symm⟩

/-- On a uniformised abelian variety the parallelogram law produces a frame
and computes the actual algebraic theta-group commutators on every torsion
fibre of every tensor power in that same frame. -/
theorem exists_frame_with_fibrePairing (u : Uniformisation Z V) (N : LineBundle Z.left I)
    (par : N.picClass.ParallelogramLaw) :
    ∃ (B : RealComplexForm V) (χ : V → ℂ) (F : AnalyticPowerFrame N (atGeneric (O := ℂ) u.expMap) 1),
      IsAppellHumbert (L := u.lattice) B χ ∧
      (∀ l ∈ u.lattice, ∀ z i, F.value (z+l) i = χ l * exp (B l z + B l l / 2) * F.value z i) ∧
      ∀ (m : ℕ) (a b : V), m • u.expMap a = 0 → m • u.expMap b = 0 → ∀ c,
        HasFibreCommutator (N.pow m) (u.expMap a) (u.expMap b) c ↔ c = (m • B).riemannPhase a b := by
  obtain ⟨B, χ, F, data, shift⟩ := exists_frame_of_parallelogram u N par
  refine ⟨B, χ, F, data, shift, fun m a b ha hb c ↦ ?_⟩
  have phase {v : ℂ} (h : HasFibreCommutator (N.pow m) (u.expMap a) (u.expMap b) v) :=
    power_riemannPhase_of_fibreCommutator u F data (fun l hl z i _ ↦ shift l hl z i) m h
  refine ⟨phase, fun hc ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_fibreCommutator_of_torsion par ha hb
  exact ((phase hv).trans hc.symm) ▸ hv

end ERH.VacuumDescent.CubicalFibreModel
