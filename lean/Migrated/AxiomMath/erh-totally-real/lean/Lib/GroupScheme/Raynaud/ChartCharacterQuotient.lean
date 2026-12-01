import Lib.GroupScheme.Raynaud.ChartDeterminant
import Lib.General.Algebra.FittingIdealBaseChange

/-! # Separating a fundamental cotangent row in an integral Lie chart

A lifted residue-field generator separates the fundamental characters by
units. Imposing its eigenvalue on the integral chart quotient singles out
one cyclic Raynaud factor, with its full annihilator ideal.
-/

noncomputable section

namespace New.Raynaud

open Submodule Matrix

variable {R ι κ : Type} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- In a chart whose kernel cotangent is already presented by S, imposing
one scalar character adds the rows of the tangent matrix minus its scalar
eigenvalue to the relations. -/
def chartCharacterRelations (S : Submodule R (κ → R)) (m : Matrix κ κ R) (c : R) :
    Submodule R (κ → R) := S ⊔ LinearMap.range (m.transpose.mulVecLin - c • LinearMap.id)

private theorem expand_singles (v : κ → R) : ∑ k, v k • Pi.single k (1 : R) = v := by
  ext k
  simp [Pi.single_apply]

omit [DecidableEq κ] in
private theorem row_combination (m : Matrix κ κ R) (v : κ → R) :
    mᵀ.mulVecLin v = ∑ k, v k • m k := by
  funext i
  simp [vecMul, dotProduct, mul_comm]

omit [Fintype ι] in
/-- A diagonalization on the quotient, with unit separation from the chosen
character, computes the integral character quotient of the chart. -/
theorem chartCharacterEquiv {d w : ι → R} {S : Submodule R (κ → R)} {mat : Matrix κ κ R}
    (f : (κ → R) →ₗ[R] (Π i, R ⧸ Ideal.span {d i})) (hf : Function.Surjective f)
    (ker : LinearMap.ker f = S)
    (action : ∀ k i, f (mat k) i = w i • f (Pi.single k 1) i)
    (j : ι) (sep : ∀ k, k ≠ j → IsUnit (w k - w j)) :
    Nonempty (((κ → R) ⧸ chartCharacterRelations S mat (w j)) ≃ₗ[R] (R ⧸ Ideal.span {d j})) := by
  let g := (LinearMap.proj j).comp f
  have surj : Function.Surjective g := fun y ↦ by
    obtain ⟨v,hv⟩ := hf (Pi.single j y)
    exact ⟨v, by simp [g,hv]⟩
  let T := matᵀ.mulVecLin - w j • LinearMap.id
  have applyT (v : κ → R) (k : ι) : f (T v) k = (w k - w j) • f v k := by
    have decomp : ∑ i, v i • f (Pi.single i 1) k = f v k := by
      conv_rhs => rw [← expand_singles v, map_sum]
      simp
    change f (matᵀ.mulVecLin v - w j • v) k = _
    rw [map_sub, map_smul, row_combination, map_sum]
    simp only [Pi.sub_apply, Finset.sum_apply, map_smul, Pi.smul_apply, action, sub_smul]
    rw [← decomp, Finset.smul_sum]
    congr 1
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm (v i) (w k) _
  have sub : chartCharacterRelations S mat (w j) = g.ker := by
    apply le_antisymm
    · apply sup_le
      · rw [← ker]
        exact LinearMap.ker_le_ker_comp _ _
      · rintro _ ⟨v,rfl⟩
        change f (T v) j = 0
        rw [applyT, sub_self, zero_smul]
    · intro v hv
      have zero : f v j = 0 := hv
      have pre (k : ι) : ∃ y : R ⧸ Ideal.span {d k}, (w k - w j) • y = f v k := by
        by_cases eq : k = j
        · subst k
          exact ⟨0, by rw [zero, smul_zero]⟩
        · obtain ⟨u,hu⟩ := sep k eq
          refine ⟨u⁻¹ • f v k, ?_⟩
          rw [← hu, Units.smul_def, smul_smul, Units.mul_inv, one_smul]
      choose y hy using pre
      obtain ⟨v', hv'⟩ := hf y
      have diff : v - T v' ∈ S := by
        rw [← ker, LinearMap.mem_ker, map_sub, sub_eq_zero]
        exact funext fun i ↦ ((applyT v' i).trans ((congrArg ((w i - w j) • ·) (congrFun hv' i)).trans (hy i))).symm
      exact mem_sup.mpr ⟨v - T v', diff, T v', ⟨_, rfl⟩, sub_add_cancel _ _⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ sub).trans (LinearMap.quotKerEquivOfSurjective g surj)⟩

omit [DecidableEq ι] in
/-- The normalized Raynaud cotangent coordinates diagonalize the action of
a scalar on the entire quotient, including nilpotent coefficients. -/
theorem sectionMap_coordinates {A : Type} [CommRing A] [Algebra R A] (ε : A →ₐ[R] R)
    (x : ι → A) (hx : ∀ i, x i ∈ sectionIdeal ε) (d : ι → R)
    (e : (sectionIdeal ε).Cotangent ≃ₗ[R] (Π i, R ⧸ Ideal.span {d i}))
    (coords : ∀ (c : ι → R) (hc : ∑ i, c i • x i ∈ sectionIdeal ε),
      e ((sectionIdeal ε).toCotangent ⟨∑ i, c i • x i, hc⟩) =
        fun i ↦ Ideal.Quotient.mk (Ideal.span {d i}) (c i))
    (f : A →ₐ[R] A) (hf : ε.comp f = ε) (w : ι → R)
    (eig : ∀ i, f (x i) = w i • x i) (y : (sectionIdeal ε).Cotangent) (i : ι) :
    e (sectionMap ε f hf y) i = w i • e y i := by
  choose c hc using fun i ↦ Ideal.Quotient.mk_surjective (e y i)
  have mem (a : ι → R) : ∑ i, a i • x i ∈ sectionIdeal ε := by
    apply Ideal.sum_mem
    intro i _
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (hx i)
  have same : y = (sectionIdeal ε).toCotangent ⟨∑ i, c i • x i, mem c⟩ :=
    e.injective ((funext hc).symm.trans (coords c _).symm)
  rw [same, sectionMap_toCotangent, coords]
  have img : f (∑ i, c i • x i) = ∑ i, (w i * c i) • x i := by
    simp only [map_sum, map_smul, eig, smul_smul, mul_comm]
  have term (h : f (∑ i, c i • x i) ∈ sectionIdeal ε) :
      (⟨f (∑ i, c i • x i), h⟩ : sectionIdeal ε) =
      ⟨∑ i, (w i * c i) • x i, mem (fun i ↦ w i * c i)⟩ := Subtype.ext img
  calc
    _ = e ((sectionIdeal ε).toCotangent ⟨∑ i, (w i * c i) • x i, mem _⟩) i :=
      congrArg (fun t : sectionIdeal ε ↦ e ((sectionIdeal ε).toCotangent t) i) (term _)
    _ = _ := by rw [coords]; simp [Algebra.smul_def]

/-- A lift of a generator of the residue units separates all Frobenius
characters by units of the original local coefficient ring. -/
theorem unit_sub_of_tame_generator {F : Type} [Field F] [Fintype F] [IsLocalRing R]
    {p : ℕ} [Fact p.Prime] {r : ℕ+} (card : Fintype.card F = p ^ (r : ℕ))
    (ι : F →+* IsLocalRing.ResidueField R) (χ : MulChar F R)
    (lift : ∀ a, IsLocalRing.residue R (χ a) = ι a)
    (u : Fˣ) (hu : orderOf u = Nat.card Fˣ) :
    ∀ i j : Fin r, i ≠ j → IsUnit (χ u ^ p ^ (i : ℕ) - χ u ^ p ^ (j : ℕ)) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_units, card] at hu
  intro i j hne
  apply IsLocalRing.notMem_maximalIdeal.mp
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, map_pow, lift, ← map_pow, ← map_pow]
  intro h
  have eq : u ^ p ^ (i : ℕ) = u ^ p ^ (j : ℕ) := Units.ext (ι.injective (sub_eq_zero.mp h))
  have hp := (Fact.out : p.Prime)
  have hr : 2 ≤ (r : ℕ) := by
    have := i.isLt
    have := j.isLt
    have ne := mt Fin.ext hne
    omega
  have big (k : Fin r) : p ^ (k : ℕ) < orderOf u := by
    rw [hu]
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero r.ne_zero
    have hnpos : n ≠ 0 := by omega
    have hpown := Nat.one_lt_pow hnpos hp.one_lt
    have kbound : (k : ℕ) ≤ n := by have := k.isLt; omega
    have h₂ : p ^ n * 2 ≤ p ^ n * p := Nat.mul_le_mul_left _ hp.two_le
    have h₃ := Nat.pow_le_pow_right hp.pos kbound
    have power : p ^ (r : ℕ) = p ^ n * p := congrArg (p ^ ·) hn |>.trans (pow_succ _ _)
    omega
  have exps := pow_injOn_Iio_orderOf (x := u) (big i) (big j) eq
  exact hne (Fin.ext (Nat.pow_right_injective hp.two_le exps))

/-- A residue-unit generator yields a tame separator in the local ring. -/
theorem exists_tame_separator {F : Type} [Field F] [Fintype F] [IsLocalRing R]
    {p : ℕ} [Fact p.Prime] {r : ℕ+} (card : Fintype.card F = p ^ (r : ℕ))
    (ι : F →+* IsLocalRing.ResidueField R) (χ : MulChar F R)
    (lift : ∀ a, IsLocalRing.residue R (χ a) = ι a) :
    ∃ u : Fˣ, ∀ i j : Fin r, i ≠ j → IsUnit (χ u ^ p ^ (i : ℕ) - χ u ^ p ^ (j : ℕ)) := by
  classical
  obtain ⟨u,hu⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := Fˣ)).mp inferInstance
  exact ⟨u,unit_sub_of_tame_generator card ι χ lift u hu⟩

/-- Rows available from the prime ideal and from one scalar-character
equation, in the original coordinates of the smooth chart. -/
def chartCharacterRows {O : Type} [CommRing O] (I : Ideal O) (m : O → Matrix κ κ R)
    (a : O) (c : R) : Set (κ → R) :=
  Set.range (fun ai : I × κ ↦ m ai.1.val ai.2) ∪
    Set.range (fun k ↦ m a k - c • Pi.single k 1)

/-- Scalar-character relations are generated by the rows of the shifted
tangent matrix along with the original relations. -/
theorem chartCharacterRelations_eq_sup_rows (S : Submodule R (κ → R)) (m : Matrix κ κ R) (c : R) :
    chartCharacterRelations S m c = S ⊔ span R (Set.range fun k ↦ m k - c • Pi.single k 1) := by
  rw [chartCharacterRelations]
  congr 1
  let T := mᵀ.mulVecLin - c • LinearMap.id
  have single (k : κ) : T (Pi.single k 1) = m k - c • Pi.single k 1 := by
    change mᵀ.mulVecLin (Pi.single k 1) - _ = _
    congr 1
    ext l
    change mᵀ.mulVec (Pi.single k 1) l = _
    simp
  change T.range = _
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [← expand_singles v, map_sum]
    apply sum_mem
    intro k _
    rw [map_smul, single]
    exact smul_mem _ _ (subset_span ⟨k, rfl⟩)
  · apply span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact ⟨_, single k⟩

private theorem chartCharacterRelations_eq_span {O : Type} [CommRing O] (I : Ideal O)
    (m : O → Matrix κ κ R) (a : O) (c : R) :
    chartCharacterRelations (chartIdealRelations I m) (m a) c = span R (chartCharacterRows I m a c) := by
  rw [chartCharacterRelations_eq_sup_rows, chartCharacterRows, span_union, chartIdealRelations]

/-- A character Fitting ideal over a valuation ring is attained by one
maximal minor of the original ideal and character rows. This also applies
to nonprincipal order primes and to zero-dimensional chart spaces. -/
theorem exists_chartCharacter_minor {O : Type} [CommRing O] [IsDomain R] [ValuationRing R]
    (I : Ideal O) (m : O → Matrix κ κ R) (a : O) (c d : R)
    (hf : Selmer.fittingIdeal (chartCharacterRelations (chartIdealRelations I m) (m a) c) = Ideal.span {d}) :
    (∀ Q : Matrix κ κ R, (∀ k, Q k ∈ chartCharacterRows I m a c) → d ∣ Q.det) ∧
    ∃ Q : Matrix κ κ R, (∀ k, Q k ∈ chartCharacterRows I m a c) ∧ Associated Q.det d := by
  let rows := chartCharacterRows I m a c
  let D := det '' {Q : Matrix κ κ R | ∀ k, Q k ∈ rows}
  have eq : Ideal.span D = Ideal.span {d} := by
    rwa [chartCharacterRelations_eq_span, Selmer.fittingIdeal_span] at hf
  have div (x : R) (hx : x ∈ D) : d ∣ x :=
    Ideal.mem_span_singleton.mp (eq ▸ (Ideal.subset_span hx : x ∈ Ideal.span D))
  refine ⟨fun Q h ↦ div _ ⟨Q,h,rfl⟩, ?_⟩
  have nonempty : D.Nonempty :=
    ⟨_, (fun k ↦ m a k - c • Pi.single k 1), fun k ↦ Or.inr ⟨k,rfl⟩, rfl⟩
  have hit (v : R) (hv : v ∈ Ideal.span D) : ∃ x ∈ D, x ∣ v := by
    induction hv using Submodule.span_induction with
    | mem x hx => exact ⟨x,hx,dvd_refl _⟩
    | zero => exact ⟨_,nonempty.choose_spec,dvd_zero _⟩
    | add v w _ _ hv hw =>
      obtain ⟨x,hx,hv⟩ := hv
      obtain ⟨y,hy,hw⟩ := hw
      rcases ValuationRing.dvd_total x y with h | h
      · exact ⟨x,hx,dvd_add hv (h.trans hw)⟩
      · exact ⟨y,hy,dvd_add (h.trans hv) hw⟩
    | smul r v _ h =>
      obtain ⟨x,hx,hv⟩ := h
      exact ⟨x,hx,dvd_mul_of_dvd_right hv r⟩
  obtain ⟨_, ⟨Q,hQ,rfl⟩, h⟩ := hit d (eq.symm ▸ Ideal.subset_span (Set.mem_singleton d))
  exact ⟨Q,hQ,associated_of_dvd_dvd h (div _ ⟨Q,hQ,rfl⟩)⟩

end New.Raynaud
