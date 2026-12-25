module

public import Mathlib

@[expose] public section

open scoped BigOperators
set_option linter.unusedSectionVars false
namespace ArithmeticProofFramework.ResidueGeometry.SymmCompCompSymmTheory
variable {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] {s : Finset σ} {P : Matrix σ σ R → Prop}

def CharZeroCondition_4 (s : Finset σ) (l l' : σ) (c : R) : Prop := l ≠ l' ∧ (l ∈ s → l' ∉ s → ¬IsUnit c)

structure MatrixAlgCondition (s : Finset σ) (P : Matrix σ σ R → Prop) : Prop where
  scale : ∀ g (l : σ) (β : Rˣ), P g → P (g.updateRow l ((β : R) • g l))
  add : ∀ g (l l' : σ) (c : R), CharZeroCondition_4 s l l' c → P g → P (g.updateRow l (g l + c • g l'))

theorem CharZeroCondition_4.existsCharZeroIsAlgClosed {l l' : σ} {c : R} (h : CharZeroCondition_4 s l l' c) : CharZeroCondition_4 s l l' (-c) :=
  ⟨h.1, fun hl hl' hc => h.2 hl hl' ((IsUnit.neg_iff c).1 hc)⟩

theorem isUnitMatrix_9 : MatrixAlgCondition s (IsUnit : Matrix σ σ R → Prop) where
  scale g l β h := by
    rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
    rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
    exact β.isUnit.mul h
  add g l l' c hc h := by
    rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
    rwa [Matrix.det_updateRow_add_smul_self g hc.1]

theorem MatrixAlgCondition.scaleMatrix (hP : MatrixAlgCondition s P) (g : Matrix σ σ R) (l : σ) (β : Rˣ)
    (h : P (g.updateRow l ((β : R) • g l))) : P g := by
  have := hP.scale _ l β⁻¹ h
  rwa [Matrix.updateRow_self, smul_smul, Units.inv_mul, one_smul, Matrix.updateRow_idem,
    Matrix.updateRow_eq_self] at this
theorem MatrixAlgCondition.matrixUpdateRowSelf (hP : MatrixAlgCondition s P) (g : Matrix σ σ R) {l l' : σ} {c : R} (hc : CharZeroCondition_4 s l l' c)
    (h : P (g.updateRow l (g l + c • g l'))) : P g := by
  have := hP.add _ l l' _ hc.existsCharZeroIsAlgClosed h
  rwa [Matrix.updateRow_self, Matrix.updateRow_ne hc.1.symm, neg_smul, add_neg_cancel_right, Matrix.updateRow_idem,
    Matrix.updateRow_eq_self] at this

theorem MatrixAlgCondition.matrixGtAdd_3 (hP : MatrixAlgCondition s P) (g : Matrix σ σ R) (j : σ) (c : σ → R) (u : Finset σ)
    (hu : ∀ l ∈ u, CharZeroCondition_4 s l j (c l)) (h : P g) :
    P (Matrix.of fun l => if l ∈ u then g l + c l • g j else g l) := by
  induction u using Finset.induction_on with
  | empty => exact h
  | insert i u hi ih =>
    have hj : j ∉ u := fun hj => (hu j (Finset.mem_insert_of_mem hj)).1 rfl
    have := hP.add _ i j _ (hu i (Finset.mem_insert_self _ _)) (ih fun l hl => hu l (Finset.mem_insert_of_mem hl))
    convert this using 1
    ext l k
    obtain rfl | hl := eq_or_ne l i
    · simp [hi, hj]
    · simp [hl]

structure MetricSpaceCountablePolynomialDep (s t : Finset σ) (g : Matrix σ σ R) : Prop where
  unit : IsUnit g
  block : ∀ l ∈ s, ∀ l' ∉ s, ¬IsUnit (g l l')
  done : ∀ j ∈ t, ∀ l, g l j = if l = j then 1 else 0

variable [IsLocalRing R] {t : Finset σ} {g : Matrix σ σ R}

theorem notIsUnit {a b : R} (ha : ¬IsUnit a) (hb : ¬IsUnit b) : ¬IsUnit (a + b) :=
  fun h => (IsLocalRing.isUnit_or_isUnit_of_isUnit_add h).elim ha hb

theorem MetricSpaceCountablePolynomialDep.wEqSpan (h : MetricSpaceCountablePolynomialDep s t g) {j : σ} (hj : j ∉ t) : ∃ l ∉ t, IsUnit (g l j) := by
  obtain ⟨u, rfl⟩ := h.unit
  have inv : ∀ a b, ∑ l, (u⁻¹).1 a l * u.1 l b = if a = b then 1 else 0 := fun a b => by
    rw [← Matrix.mul_apply, Units.inv_mul, Matrix.one_apply]
  have zero : ∀ l ∈ t, (u⁻¹).1 j l = 0 := fun l hl => by
    simpa [h.done l hl, ne_of_mem_of_not_mem hl hj |>.symm] using inv j l
  by_contra! none
  have mem : ∑ l, (u⁻¹).1 j l * u.1 l j ∈ IsLocalRing.maximalIdeal R := by
    refine Ideal.sum_mem _ fun l _ => ?_
    by_cases hl : l ∈ t
    · simp [zero l hl]
    · exact Ideal.mul_mem_left _ _ (none l hl)
  rw [inv, ite_eq_left rfl] at mem
  exact mem isUnit_one

omit [IsLocalRing R] in
theorem MetricSpaceCountablePolynomialDep.evalIff (h : MetricSpaceCountablePolynomialDep s t g) {l : σ} (hl : l ∉ t) (β : Rˣ) : MetricSpaceCountablePolynomialDep s t (g.updateRow l ((β : R) • g l)) where
  unit := (isUnitMatrix_9 (s := s)).scale g l β h.unit
  block i hi k hk := by
    obtain rfl | ne := eq_or_ne i l
    · simpa using h.block i hi k hk
    · simpa [ne] using h.block i hi k hk
  done j hj i := by
    obtain rfl | ne := eq_or_ne i l
    · simp [h.done j hj, (ne_of_mem_of_not_mem hj hl).symm]
    · simp [ne, h.done j hj]

theorem MetricSpaceCountablePolynomialDep.notIsUnit_2 (h : MetricSpaceCountablePolynomialDep s t g) {l l' : σ} {c : R} (hc : CharZeroCondition_4 s l l' c) (hl : l ∈ s) {k : σ}
    (hk : k ∉ s) : ¬IsUnit (g l k + c * g l' k) := by
  refine notIsUnit (h.block l hl k hk) fun hu => ?_
  by_cases hl' : l' ∈ s
  · exact h.block l' hl' k hk (isUnit_of_mul_isUnit_right hu)
  · exact hc.2 hl hl' (isUnit_of_mul_isUnit_left hu)

theorem MetricSpaceCountablePolynomialDep.add (h : MetricSpaceCountablePolynomialDep s t g) {l l' : σ} {c : R} (hc : CharZeroCondition_4 s l l' c) (hl' : l' ∉ t) :
    MetricSpaceCountablePolynomialDep s t (g.updateRow l (g l + c • g l')) where
  unit := (isUnitMatrix_9 (s := s)).add g l l' c hc h.unit
  block i hi k hk := by
    obtain rfl | ne := eq_or_ne i l
    · simpa using h.notIsUnit_2 hc hi hk
    · simpa [ne] using h.block i hi k hk
  done j hj i := by
    obtain rfl | ne := eq_or_ne i l
    · simp [h.done j hj, (ne_of_mem_of_not_mem hj hl').symm]
    · simp [ne, h.done j hj]

theorem MetricSpaceCountablePolynomialDep.clear (hP : MatrixAlgCondition s P) (h : MetricSpaceCountablePolynomialDep s t g) {j : σ} (hj : j ∉ t) (one : g j j = 1)
    (next : ∀ g', MetricSpaceCountablePolynomialDep s (insert j t) g' → P g') : P g := by
  have al : ∀ l ∈ Finset.univ.erase j, CharZeroCondition_4 s l j (g l j) := fun l hl =>
    ⟨Finset.ne_of_mem_erase hl, fun a b => h.block l a j b⟩
  let g' : Matrix σ σ R := Matrix.of fun l => if l ∈ Finset.univ.erase j then g l + (-g l j) • g j else g l
  have st : MetricSpaceCountablePolynomialDep s (insert j t) g' := by
    refine ⟨isUnitMatrix_9.matrixGtAdd_3 g j _ _ (fun l hl => (al l hl).existsCharZeroIsAlgClosed) h.unit, fun l hl k hk => ?_, fun k hk l => ?_⟩
    · obtain rfl | ne := eq_or_ne l j
      · simpa [g'] using h.block l hl k hk
      · simpa [g', ne] using h.notIsUnit_2 (al l (by simpa using ne)).existsCharZeroIsAlgClosed hl hk
    · obtain rfl | hk' := Finset.mem_insert.1 hk
      · obtain rfl | ne := eq_or_ne l k
        · simp [g', one]
        · simp [g', ne, one]
      · obtain rfl | ne := eq_or_ne l j
        · simp [g', h.done k hk']
        · simp [g', ne, h.done k hk', (ne_of_mem_of_not_mem hk' hj).symm]
  convert hP.matrixGtAdd_3 g' j (fun l => g l j) _ al (next g' st) using 1
  ext l k
  obtain rfl | ne := eq_or_ne l j
  · simp [g']
  · simp [g', ne]

theorem MetricSpaceCountablePolynomialDep.polynomialIdentity_2 (hP : MatrixAlgCondition s P) (h : MetricSpaceCountablePolynomialDep s t g) {j : σ} (hj : j ∉ t) (first : j ∈ s → ∀ l ∉ t, l ∈ s)
    (next : ∀ g', MetricSpaceCountablePolynomialDep s (insert j t) g' → P g') : P g := by
  have unit : ∀ g : Matrix σ σ R, MetricSpaceCountablePolynomialDep s t g → IsUnit (g j j) → P g := fun g h ⟨β, hβ⟩ =>
    hP.scaleMatrix g j β⁻¹ ((h.evalIff hj β⁻¹).clear hP hj (by simp [← hβ]) next)
  by_cases hu : IsUnit (g j j)
  · exact unit g h hu
  obtain ⟨l, hl, pivot⟩ := h.wEqSpan hj
  have al : CharZeroCondition_4 s j l (1 : R) := ⟨fun e => hu (e ▸ pivot), fun a b => (b (first a l hl)).elim⟩
  refine hP.matrixUpdateRowSelf g al (unit _ (h.add al hl) ?_)
  by_contra no
  refine notIsUnit no (fun hn => hu ((IsUnit.neg_iff _).1 hn)) ?_
  simpa using pivot

theorem MatrixAlgCondition.induction (hP : MatrixAlgCondition s P) (h1 : P 1) (hg : IsUnit g) (hs : ∀ l ∈ s, ∀ l' ∉ s, ¬IsUnit (g l l')) :
    P g := by
  suffices all : ∀ (k : ℕ) (t : Finset σ) (g : Matrix σ σ R), tᶜ.card = k → MetricSpaceCountablePolynomialDep s t g → P g from
    all _ ∅ g rfl ⟨hg, hs, by simp⟩
  intro k
  induction k with
  | zero =>
    intro t g ht h
    obtain rfl : t = Finset.univ := by simpa using ht
    convert h1
    ext l j
    rw [h.done j (Finset.mem_univ j), Matrix.one_apply]
  | succ k ih =>
    intro t g ht h
    obtain ⟨j, hj, first⟩ : ∃ j ∉ t, j ∈ s → ∀ l ∉ t, l ∈ s := by
      by_cases all : ∀ l ∉ t, l ∈ s
      · obtain ⟨j, hj⟩ := Finset.card_pos.1 (ht ▸ k.succ_pos : 0 < tᶜ.card)
        exact ⟨j, Finset.mem_compl.1 hj, fun _ => all⟩
      · push Not at all
        obtain ⟨j, hj, hj'⟩ := all
        exact ⟨j, hj, fun a => (hj' a).elim⟩
    refine h.polynomialIdentity_2 hP hj first fun g' => ih _ g' ?_
    rw [Finset.compl_insert, Finset.card_erase_of_mem (Finset.mem_compl.2 hj), ht, Nat.add_sub_cancel]

end ArithmeticProofFramework.ResidueGeometry.SymmCompCompSymmTheory
