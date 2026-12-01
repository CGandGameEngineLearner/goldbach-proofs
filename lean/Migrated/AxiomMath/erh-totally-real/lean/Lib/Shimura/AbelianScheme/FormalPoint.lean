import Lib.Shimura.AbelianScheme.TangentCoordinates

/-!
# The formal point of a scheme along étale coordinates

Let `f : X ⟶ Spec B` have étale coordinates `z` on an affine open `V` (`New.IsEtaleChart`), and let
`x₀ : Spec R ⟶ X` be a point landing in `V`. Then there is exactly one point
`y : Spec R[[T]] ⟶ X` over the constants `R → R[[T]]`, landing in `V`, that restricts to `x₀` at
`T = 0` and at which the coordinates take the values `z i (x₀) + T i`
(`New.existsUnique_formalPoint`). More generally the points with values in a power series ring
`R[[σ]]` over the constants, landing in `V` and with constant term `x₀`, correspond to the tuples of
power series with the constant terms `z i (x₀)`, by their coordinates
(`New.existsUnique_formalPoint_of_coords`). For a smooth group scheme and its zero section this is the formal
chart at the origin: every function regular near the origin is read as a power series in the
coordinates, with coefficients in `R`.

The proof is the usual one. The quotients of `R[[T]]` by the ideals `New.orderIdeal ι R n` of the
series without terms of degree `< n` are successive square-zero extensions, a point lifts uniquely
through each of them with the prescribed coordinates, and a compatible family of ring maps into
the quotients is a ring map into `R[[T]]` (`New.existsUnique_ringHom_of_compatible`).

## Relation to the literature

Known: the completion of a smooth scheme along a section is a formal affine space in étale
coordinates (EGA IV 17.12.2; Bosch–Lütkebohmert–Raynaud, *Néron models*, §2.2, Prop. 11).
-/

noncomputable section

namespace New

open MvPowerSeries

section OrderIdeal

variable (ι R : Type) [CommRing R]

/-- The ideal of the power series without terms of degree `< n`. -/
def orderIdeal (n : ℕ) : Ideal (MvPowerSeries ι R) where
  carrier := {f | ∀ d : ι →₀ ℕ, d.degree < n → coeff d f = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg d hd
    simp [hf d hd, hg d hd]
  smul_mem' := by
    classical
    intro g f hf d hd
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have h_le : x.2.degree ≤ d.degree := by
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, map_add]
      exact Nat.le_add_left _ _
    rw [hf x.2 (lt_of_le_of_lt h_le hd), mul_zero]

variable {ι R}

lemma mem_orderIdeal {n : ℕ} {f : MvPowerSeries ι R} :
    f ∈ orderIdeal ι R n ↔ ∀ d : ι →₀ ℕ, d.degree < n → coeff d f = 0 := Iff.rfl

lemma orderIdeal_antitone {m n : ℕ} (h : m ≤ n) : orderIdeal ι R n ≤ orderIdeal ι R m :=
  fun _ hf d hd ↦ hf d (lt_of_lt_of_le hd h)

/-- The product of series without terms of degree `< m` and `< n` has no terms of degree
`< m + n`. -/
lemma orderIdeal_mul_le (m n : ℕ) :
    orderIdeal ι R m * orderIdeal ι R n ≤ orderIdeal ι R (m + n) := by
  classical
  refine Ideal.mul_le.2 fun f hf g hg d hd ↦ ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have h_deg : x.1.degree + x.2.degree = d.degree := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, map_add]
  by_cases h1 : x.1.degree < m
  · rw [hf x.1 h1, zero_mul]
  · rw [hg x.2 (by omega), mul_zero]

/-- A power series is determined by its classes modulo the ideals `orderIdeal ι R n`. -/
lemma eq_of_forall_sub_mem_orderIdeal {f g : MvPowerSeries ι R}
    (h : ∀ n : ℕ, f - g ∈ orderIdeal ι R n) : f = g := by
  ext d
  have h0 := h (d.degree + 1) d (Nat.lt_succ_self _)
  rwa [map_sub, sub_eq_zero] at h0

/-- A sequence of power series that is compatible modulo the ideals `orderIdeal ι R n` has a
limit. -/
lemma exists_forall_sub_mem_orderIdeal (a : ℕ → MvPowerSeries ι R)
    (ha : ∀ n : ℕ, a (n + 1) - a n ∈ orderIdeal ι R n) :
    ∃ F : MvPowerSeries ι R, ∀ n : ℕ, F - a n ∈ orderIdeal ι R n := by
  have h_le (n m : ℕ) (h : n ≤ m) : a m - a n ∈ orderIdeal ι R n := by
    induction m, h using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have h1 : a (m + 1) - a n = (a (m + 1) - a m) + (a m - a n) := by ring
      rw [h1]
      exact add_mem (orderIdeal_antitone hm (ha m)) ih
  let F : MvPowerSeries ι R := fun d ↦ coeff d (a (d.degree + 1))
  refine ⟨F, fun n d hd ↦ ?_⟩
  have hFd : coeff d F = coeff d (a (d.degree + 1)) := rfl
  have h2 := h_le (d.degree + 1) n hd d (Nat.lt_succ_self _)
  rw [map_sub, sub_eq_zero] at h2
  rw [map_sub, hFd, sub_eq_zero]
  exact h2.symm

/-- **Ring maps into a power series ring from compatible ring maps into its truncations.** -/
theorem existsUnique_ringHom_of_compatible {A : Type} [CommRing A]
    (φ : ∀ n : ℕ, A →+* MvPowerSeries ι R ⧸ orderIdeal ι R n)
    (hφ : ∀ (n : ℕ) (a : A),
      Ideal.Quotient.factor (orderIdeal_antitone (Nat.le_succ n)) (φ (n + 1) a) = φ n a) :
    ∃! Φ : A →+* MvPowerSeries ι R, ∀ (n : ℕ) (a : A), Ideal.Quotient.mk _ (Φ a) = φ n a := by
  -- Representatives of the classes, and their limit.
  have h_rep (a : A) : ∃ F : MvPowerSeries ι R, ∀ n : ℕ, Ideal.Quotient.mk _ F = φ n a := by
    choose r hr using fun n : ℕ ↦ Ideal.Quotient.mk_surjective (φ n a)
    have h_comp (n : ℕ) : r (n + 1) - r n ∈ orderIdeal ι R n := by
      rw [← Ideal.Quotient.eq, hr n, ← hφ n a, ← hr (n + 1), Ideal.Quotient.factor_mk]
    obtain ⟨F, hF⟩ := exists_forall_sub_mem_orderIdeal r h_comp
    exact ⟨F, fun n ↦ by rw [← hr n]; exact Ideal.Quotient.eq.2 (hF n)⟩
  choose Φ hΦ using h_rep
  have h_ext {F G : MvPowerSeries ι R}
      (h : ∀ n : ℕ, Ideal.Quotient.mk (orderIdeal ι R n) F = Ideal.Quotient.mk _ G) : F = G :=
    eq_of_forall_sub_mem_orderIdeal fun n ↦ Ideal.Quotient.eq.1 (h n)
  refine ⟨{ toFun := Φ
            map_one' := h_ext fun n ↦ by rw [hΦ, map_one, map_one]
            map_mul' := fun a b ↦ h_ext fun n ↦ by rw [hΦ, map_mul, map_mul, hΦ, hΦ]
            map_zero' := h_ext fun n ↦ by rw [hΦ, map_zero, map_zero]
            map_add' := fun a b ↦ h_ext fun n ↦ by rw [hΦ, map_add, map_add, hΦ, hΦ] },
    fun n a ↦ hΦ a n, fun Ψ hΨ ↦ ?_⟩
  ext a : 1
  exact h_ext fun n ↦ by rw [hΨ n a]; exact (hΦ a n).symm

end OrderIdeal

section Truncations

open CategoryTheory AlgebraicGeometry CommRingCat

variable (ι : Type) (R : CommRingCat.{0})

/-- The ring of power series over `R` truncated below degree `n`. -/
abbrev truncRing (n : ℕ) : CommRingCat.{0} :=
  CommRingCat.of (MvPowerSeries ι R ⧸ orderIdeal ι R n)

/-- The class of a power series modulo the terms of degree `≥ n`. -/
def truncMk (n : ℕ) : CommRingCat.of (MvPowerSeries ι R) ⟶ truncRing ι R n :=
  ofHom (Ideal.Quotient.mk _)

/-- The transition map from the truncation below degree `n + 1` to the one below degree `n`. -/
def truncStep (n : ℕ) : truncRing ι R (n + 1) ⟶ truncRing ι R n :=
  ofHom (Ideal.Quotient.factor (orderIdeal_antitone (Nat.le_succ n)))

/-- The constants in a truncation. -/
def truncConst (n : ℕ) : R ⟶ truncRing ι R n :=
  ofHom ((Ideal.Quotient.mk _).comp MvPowerSeries.C)

/-- The constant term of a truncated series, for `1 ≤ n`. -/
def truncEval (n : ℕ) (hn : 1 ≤ n) : truncRing ι R n ⟶ R :=
  ofHom (Ideal.Quotient.lift (orderIdeal ι R n) (MvPowerSeries.constantCoeff (σ := ι) (R := R))
    fun f hf ↦ (MvPowerSeries.coeff_zero_eq_constantCoeff_apply f).symm.trans
      (hf 0 (by rw [map_zero]; exact hn)))

variable {ι R}

lemma truncMk_step (n : ℕ) : truncMk ι R (n + 1) ≫ truncStep ι R n = truncMk ι R n := rfl

lemma truncConst_step (n : ℕ) : truncConst ι R (n + 1) ≫ truncStep ι R n = truncConst ι R n := rfl

lemma truncStep_eval (n : ℕ) (hn : 1 ≤ n) :
    truncStep ι R n ≫ truncEval ι R n hn = truncEval ι R (n + 1) (Nat.le_succ_of_le hn) := by
  refine CommRingCat.hom_ext (RingHom.ext fun q ↦ ?_)
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  rfl

lemma truncMk_eval (n : ℕ) (hn : 1 ≤ n) :
    truncMk ι R n ≫ truncEval ι R n hn =
      ofHom (MvPowerSeries.constantCoeff (σ := ι) (R := R)) := rfl

lemma truncConst_eval (n : ℕ) (hn : 1 ≤ n) : truncConst ι R n ≫ truncEval ι R n hn = 𝟙 R := by
  refine CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_)
  simp only [truncConst, truncEval, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    RingHom.comp_apply, CommRingCat.hom_id, RingHom.id_apply]
  exact (Ideal.Quotient.lift_mk _ _ _).trans (MvPowerSeries.constantCoeff_C r)

/-- Below degree one a truncated series is its constant term. -/
lemma truncEval_const_one : truncEval ι R 1 le_rfl ≫ truncConst ι R 1 = 𝟙 (truncRing ι R 1) := by
  refine CommRingCat.hom_ext (RingHom.ext fun q ↦ ?_)
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  change Ideal.Quotient.mk (orderIdeal ι R 1) (MvPowerSeries.C (MvPowerSeries.constantCoeff f)) =
    Ideal.Quotient.mk _ f
  refine Ideal.Quotient.eq.2 fun d hd ↦ ?_
  have hd0 : d = 0 := by
    have h : d.degree = 0 := by omega
    exact (Finsupp.degree_eq_zero_iff d).1 h
  subst hd0
  simp

/-- For `1 ≤ n` the transition map between consecutive truncations is a square-zero extension. -/
lemma isSqZeroExt_truncStep (n : ℕ) (hn : 1 ≤ n) : IsSqZeroExt (truncStep ι R n) where
  coe_surjective q := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨Ideal.Quotient.mk _ f, rfl⟩
  mul_eq_zero {a c} ha hc := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective c
    have hf : f ∈ orderIdeal ι R n := Ideal.Quotient.eq_zero_iff_mem.1 ha
    have hg : g ∈ orderIdeal ι R n := Ideal.Quotient.eq_zero_iff_mem.1 hc
    rw [← map_mul]
    refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
    exact orderIdeal_antitone (by omega) (orderIdeal_mul_le n n (Ideal.mul_mem_mul hf hg))

end Truncations

section TruncPoints

open CategoryTheory AlgebraicGeometry CommRingCat Over

variable {ι σ : Type} {X : Scheme.{0}} {B R : CommRingCat.{0}} (f : X ⟶ Spec B) {V : X.Opens}
  (z : ι → Γ(X, V)) (b : B ⟶ R) (x₀ : Spec R ⟶ X) (l : ι → MvPowerSeries σ R)

/-- A point of `X` with values in the power series in the variables `σ` truncated below degree
`n`, over the constants, landing in `V`, with coordinates the classes of `l i` and constant term
`x₀`. -/
structure IsTruncPoint (n : ℕ) (hn : 1 ≤ n) (y : Spec (truncRing σ R n) ⟶ X) : Prop where
  comp_f : y ≫ f = Spec.map (b ≫ truncConst σ R n)
  lands : LandsIn y V
  coords : ∀ i : ι, PointFn.ofSection (z i) _ y = truncMk σ R n (l i)
  eval : Spec.map (truncEval σ R n hn) ≫ y = x₀

variable {f z b x₀ l}

/-- A truncated point restricts to a truncated point of lower order. -/
lemma IsTruncPoint.restrict {n : ℕ} (hn : 1 ≤ n) {y : Spec (truncRing σ R (n + 1)) ⟶ X}
    (h : IsTruncPoint f z b x₀ l (n + 1) (Nat.le_succ_of_le hn) y) :
    IsTruncPoint f z b x₀ l n hn (Spec.map (truncStep σ R n) ≫ y) where
  comp_f := by
    rw [Category.assoc, h.comp_f, ← Spec.map_comp, Category.assoc, truncConst_step]
  lands := h.lands.comp _
  coords i := by
    rw [PointFn.isRegularOn_ofSection (z i) (truncStep σ R n) y h.lands, h.coords i]
    rfl
  eval := by
    rw [← Category.assoc, ← Spec.map_comp, truncStep_eval, h.eval]

/-- Below degree one there is exactly one truncated point: the given point. -/
lemma existsUnique_truncPoint_one (hx₀ : x₀ ≫ f = Spec.map b) (h₀ : LandsIn x₀ V)
    (hl : ∀ i : ι, MvPowerSeries.constantCoeff (l i) = PointFn.ofSection (z i) R x₀) :
    ∃! y : Spec (truncRing σ R 1) ⟶ X, IsTruncPoint f z b x₀ l 1 le_rfl y := by
  refine ⟨Spec.map (truncConst σ R 1) ≫ x₀, ⟨?_, h₀.comp _, fun i ↦ ?_, ?_⟩, fun y hy ↦ ?_⟩
  · rw [Category.assoc, hx₀, ← Spec.map_comp]
  · rw [PointFn.isRegularOn_ofSection (z i) (truncConst σ R 1) x₀ h₀, ← hl i]
    refine Ideal.Quotient.eq.2 fun d hd ↦ ?_
    have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).1 (by omega)
    subst hd0
    simp
  · rw [← Category.assoc, ← Spec.map_comp, truncConst_eval, Spec.map_id, Category.id_comp]
  · have h1 : y = Spec.map (truncEval σ R 1 le_rfl ≫ truncConst σ R 1) ≫ y := by
      rw [truncEval_const_one, Spec.map_id, Category.id_comp]
    rw [h1, Spec.map_comp, Category.assoc, hy.eval]

/-- A truncated point lifts uniquely to the next order, along étale coordinates. -/
lemma existsUnique_truncPoint_succ (hz : IsEtaleChart f V z) {n : ℕ} (hn : 1 ≤ n)
    (h : ∃! y : Spec (truncRing σ R n) ⟶ X, IsTruncPoint f z b x₀ l n hn y) :
    ∃! y : Spec (truncRing σ R (n + 1)) ⟶ X,
      IsTruncPoint f z b x₀ l (n + 1) (Nat.le_succ_of_le hn) y := by
  obtain ⟨yn, hyn, hyn_unique⟩ := h
  have : IsSqZeroExt (truncStep σ R n) := isSqZeroExt_truncStep n hn
  have h_over : yn ≫ f = Spec.map (truncStep σ R n) ≫ Spec.map (b ≫ truncConst σ R (n + 1)) := by
    rw [hyn.comp_f, ← Spec.map_comp, Category.assoc, truncConst_step]
  have h_coords : (truncStep σ R n) ∘ (fun i : ι ↦ truncMk σ R (n + 1) (l i)) =
      (fun s ↦ PointFn.ofSection s (truncRing σ R n) yn) ∘ z := by
    funext i
    rw [Function.comp_apply, Function.comp_apply, hyn.coords i]
    rfl
  obtain ⟨y, ⟨hy1, hy2⟩, hy_unique⟩ := hz yn _ hyn.lands h_over h_coords
  refine ⟨y.left, ⟨Over.w y, (isSqZeroExt_truncStep n hn).landsIn_of_comp (hy1 ▸ hyn.lands),
    fun i ↦ congrFun hy2 i, ?_⟩, fun y' hy' ↦ ?_⟩
  · rw [← truncStep_eval n hn, Spec.map_comp, Category.assoc, hy1, hyn.eval]
  · have h_res : Spec.map (truncStep σ R n) ≫ y' = yn := hyn_unique _ (hy'.restrict hn)
    have h_eq := hy_unique (Over.homMk y' hy'.comp_f) ⟨h_res, funext fun i ↦ hy'.coords i⟩
    exact congrArg (fun w ↦ w.left) h_eq

/-- At every order there is exactly one truncated point. -/
lemma existsUnique_truncPoint (hz : IsEtaleChart f V z) (hx₀ : x₀ ≫ f = Spec.map b)
    (h₀ : LandsIn x₀ V)
    (hl : ∀ i : ι, MvPowerSeries.constantCoeff (l i) = PointFn.ofSection (z i) R x₀)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃! y : Spec (truncRing σ R n) ⟶ X, IsTruncPoint f z b x₀ l n hn y := by
  induction n, hn using Nat.le_induction with
  | base => exact existsUnique_truncPoint_one hx₀ h₀ hl
  | succ n hn ih => exact existsUnique_truncPoint_succ hz hn ih

end TruncPoints

section FormalPoint

open CategoryTheory AlgebraicGeometry CommRingCat Over

variable {ι σ : Type} {X : Scheme.{0}} {B R : CommRingCat.{0}} {f : X ⟶ Spec B} {V : X.Opens}
  {z : ι → Γ(X, V)} {b : B ⟶ R} {x₀ : Spec R ⟶ X}

private lemma sub_mem_orderIdeal_zero (F G : MvPowerSeries σ R) : F - G ∈ orderIdeal σ R 0 :=
  fun _ hd ↦ absurd hd (Nat.not_lt_zero _)

/-- **Formal points with prescribed coordinates.** Let `z` be étale coordinates for
`f : X ⟶ Spec B` on an affine open `V`, and `x₀ : Spec R ⟶ X` a point over `b : B ⟶ R` landing in
`V`. For power series `l i` in any variables `σ` over `R` whose constant terms are the coordinates
of `x₀`, there is exactly one point `y : Spec R[[σ]] ⟶ X` over the constants, landing in `V`, at
which the coordinate `z i` takes the value `l i`, and whose constant term is `x₀`. -/
theorem existsUnique_formalPoint_of_coords (hV : IsAffineOpen V) (hz : IsEtaleChart f V z)
    (hx₀ : x₀ ≫ f = Spec.map b) (h₀ : LandsIn x₀ V) (l : ι → MvPowerSeries σ R)
    (hl : ∀ i : ι, MvPowerSeries.constantCoeff (l i) = PointFn.ofSection (z i) R x₀) :
    ∃! y : Spec (CommRingCat.of (MvPowerSeries σ R)) ⟶ X,
      y ≫ f = Spec.map (b ≫ ofHom MvPowerSeries.C) ∧ LandsIn y V ∧
      (∀ i : ι, PointFn.ofSection (z i) _ y = l i) ∧
      Spec.map (ofHom (MvPowerSeries.constantCoeff (σ := σ) (R := R))) ≫ y = x₀ := by
  choose yT hyT hyT_unique using fun n : ℕ ↦
    existsUnique_truncPoint (l := l) hz hx₀ h₀ hl (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  have h_compat (n : ℕ) : Spec.map (truncStep σ R (n + 1)) ≫ yT (n + 1) = yT n :=
    hyT_unique n _ ((hyT (n + 1)).restrict _)
  -- The ring maps into the truncations given by the truncated points.
  let ev (n : ℕ) : Γ(X, V) →+* MvPowerSeries σ R ⧸ orderIdeal σ R (n + 1) :=
    (PointFn.evalSection (yT n) (hyT n).lands).hom
  have h_ev (n : ℕ) (s : Γ(X, V)) : ev n s = PointFn.ofSection s _ (yT n) :=
    (PointFn.ofSection_eq (hyT n).lands s).symm
  have h_ev_compat (n : ℕ) (s : Γ(X, V)) :
      Ideal.Quotient.factor (orderIdeal_antitone (Nat.le_succ (n + 1))) (ev (n + 1) s) =
        ev n s := by
    rw [h_ev, h_ev, ← h_compat n]
    exact (PointFn.isRegularOn_ofSection s (truncStep σ R (n + 1)) (yT (n + 1))
      (hyT (n + 1)).lands).symm
  let φ (n : ℕ) : Γ(X, V) →+* MvPowerSeries σ R ⧸ orderIdeal σ R n :=
    (Ideal.Quotient.factor (orderIdeal_antitone (Nat.le_succ n))).comp (ev n)
  have hφ (n : ℕ) (s : Γ(X, V)) :
      Ideal.Quotient.factor (orderIdeal_antitone (Nat.le_succ n)) (φ (n + 1) s) = φ n s := by
    change Ideal.Quotient.factor (orderIdeal_antitone (Nat.le_succ n))
        (Ideal.Quotient.factor (orderIdeal_antitone (Nat.le_succ (n + 1))) (ev (n + 1) s)) =
      Ideal.Quotient.factor (orderIdeal_antitone (Nat.le_succ n)) (ev n s)
    rw [h_ev_compat]
  obtain ⟨Φ, hΦ, -⟩ := existsUnique_ringHom_of_compatible φ hφ
  have hΦ' (n : ℕ) (s : Γ(X, V)) :
      Ideal.Quotient.mk (orderIdeal σ R (n + 1)) (Φ s) = ev n s := by
    rw [hΦ (n + 1) s]
    exact h_ev_compat n s
  let y : Spec (CommRingCat.of (MvPowerSeries σ R)) ⟶ X := Spec.map (ofHom Φ) ≫ hV.fromSpec
  have hy_lands : LandsIn y V := landsIn_fromSpec hV _
  have hy_val (s : Γ(X, V)) : PointFn.ofSection s _ y = Φ s :=
    PointFn.ofSection_map_fromSpec hV s (ofHom Φ)
  have hy_res (n : ℕ) : Spec.map (truncMk σ R (n + 1)) ≫ y = yT n := by
    refine PointFn.point_eq_of_ofSection_eq hV (hy_lands.comp _) (hyT n).lands fun s ↦ ?_
    rw [PointFn.isRegularOn_ofSection s (truncMk σ R (n + 1)) y hy_lands, hy_val, ← h_ev]
    exact hΦ' n s
  refine ⟨y, ⟨?_, hy_lands, fun i ↦ ?_, ?_⟩, fun y' ⟨hy'_f, hy'_lands, hy'_coords, hy'_eval⟩ ↦ ?_⟩
  · -- the structure morphism
    have hu : Spec.map (Spec.preimage (y ≫ f)) = y ≫ f := Spec.map_preimage _
    have h_u : Spec.preimage (y ≫ f) = b ≫ ofHom MvPowerSeries.C := by
      refine CommRingCat.hom_ext (RingHom.ext fun β ↦ eq_of_forall_sub_mem_orderIdeal fun n ↦ ?_)
      cases n with
      | zero => exact sub_mem_orderIdeal_zero _ _
      | succ m =>
        have h1 : Spec.preimage (y ≫ f) ≫ truncMk σ R (m + 1) = b ≫ truncConst σ R (m + 1) := by
          apply Spec.map_injective
          rw [Spec.map_comp, hu, ← Category.assoc, hy_res m, (hyT m).comp_f]
        exact Ideal.Quotient.eq.1 (congrArg (fun g ↦ g.hom β) h1)
    rw [← hu, h_u]
  · rw [hy_val]
    refine eq_of_forall_sub_mem_orderIdeal fun n ↦ ?_
    cases n with
    | zero => exact sub_mem_orderIdeal_zero _ _
    | succ m =>
      refine Ideal.Quotient.eq.1 ?_
      rw [hΦ' m, h_ev]
      exact (hyT m).coords i
  · rw [← truncMk_eval 1 le_rfl, Spec.map_comp, Category.assoc, hy_res 0, (hyT 0).eval]
  · -- uniqueness
    have h_res (n : ℕ) : Spec.map (truncMk σ R (n + 1)) ≫ y' = yT n := by
      refine hyT_unique n _ ⟨?_, hy'_lands.comp _, fun i ↦ ?_, ?_⟩
      · rw [Category.assoc, hy'_f, ← Spec.map_comp]
        rfl
      · rw [PointFn.isRegularOn_ofSection (z i) (truncMk σ R (n + 1)) y' hy'_lands, hy'_coords i]
      · rw [← Category.assoc, ← Spec.map_comp, truncMk_eval, hy'_eval]
    refine PointFn.point_eq_of_ofSection_eq hV hy'_lands hy_lands fun s ↦ ?_
    rw [hy_val]
    refine eq_of_forall_sub_mem_orderIdeal fun n ↦ ?_
    cases n with
    | zero => exact sub_mem_orderIdeal_zero _ _
    | succ m =>
      refine Ideal.Quotient.eq.1 ?_
      rw [hΦ' m, h_ev, ← h_res m]
      exact (PointFn.isRegularOn_ofSection s (truncMk σ R (m + 1)) y' hy'_lands).symm

/-- **The formal point along étale coordinates.** Let `z` be étale coordinates for
`f : X ⟶ Spec B` on an affine open `V`, and `x₀ : Spec R ⟶ X` a point over `b : B ⟶ R` landing in
`V`. There is exactly one point `y : Spec R[[T]] ⟶ X` over the constants, landing in `V`, at which
the coordinate `z i` takes the value `z i (x₀) + T i`, and whose constant term is `x₀`. -/
theorem existsUnique_formalPoint (hV : IsAffineOpen V) (hz : IsEtaleChart f V z)
    (hx₀ : x₀ ≫ f = Spec.map b) (h₀ : LandsIn x₀ V) :
    ∃! y : Spec (CommRingCat.of (MvPowerSeries ι R)) ⟶ X,
      y ≫ f = Spec.map (b ≫ ofHom MvPowerSeries.C) ∧ LandsIn y V ∧
      (∀ i : ι, PointFn.ofSection (z i) _ y =
        MvPowerSeries.C (PointFn.ofSection (z i) R x₀) + MvPowerSeries.X i) ∧
      Spec.map (ofHom (MvPowerSeries.constantCoeff (σ := ι) (R := R))) ≫ y = x₀ :=
  existsUnique_formalPoint_of_coords hV hz hx₀ h₀ _ fun i ↦ by simp

end FormalPoint

end New
