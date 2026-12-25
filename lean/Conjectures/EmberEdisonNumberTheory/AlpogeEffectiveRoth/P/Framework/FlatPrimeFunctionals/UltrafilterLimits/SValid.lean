module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.UltrafilterLimits.UltrafilterFlat

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.FlatRealization.AddSubmonoidBddBelowTheory

variable {ρ κ ρ' κ' matrixInProof_984 realInProof_77 : Type} {I : Finset BinaryIndex} {E : Finset ℝ}

theorem isAdmissibleInProof_3 [DecidableEq ρ] [DecidableEq ρ'] {Q : PartitionPath BinaryIndex → Prop} {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'}
    (hs : s.IsAdmissible Q) (hs' : s'.IsAdmissible Q) : (s.directSum s').IsAdmissible Q := by
  refine ⟨fun i => by cases i; exacts [hs.1 _, hs'.1 _], fun j => ?_⟩
  rcases j with j | j
  · obtain ⟨i, hi⟩ := hs.2 j
    exact ⟨.inl i, fun j' => by cases j' <;> simp [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 j
    exact ⟨.inr i, fun j' => by cases j' <;> simp [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, hi]⟩

theorem isAdmissibleInProof [DecidableEq ρ] {Q : PartitionPath BinaryIndex → Prop} {x : ρ → PartitionPath BinaryIndex} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) :
    (FilteredColumnSystem.identitySystem x β).IsAdmissible Q := ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩

structure StepSubmoduleSystemCondition (s : FilteredColumnSystem BinaryIndex ρ κ) (s' : FilteredColumnSystem BinaryIndex ρ' κ') (e : ρ → ρ') (g : κ → κ') : Prop where
  v : ∀ j i, s.v j i = s'.v (e j) (g i)
  x : ∀ i, s.x i = s'.x (g i)
  β : ∀ i, s.β i = s'.β (g i)

theorem StepSubmoduleSystemCondition.mprInProof {ρ₁ κ₁ matrixInProof_992 keyInProof_6 : Type} {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} {t : FilteredColumnSystem BinaryIndex ρ₁ κ₁}
    {t' : FilteredColumnSystem BinaryIndex matrixInProof_992 keyInProof_6} {e : ρ → ρ'} {g : κ → κ'} {e₁ : ρ₁ → matrixInProof_992} {g₁ : κ₁ → keyInProof_6} (h : StepSubmoduleSystemCondition s s' e g)
    (h₁ : StepSubmoduleSystemCondition t t' e₁ g₁) : StepSubmoduleSystemCondition (s.directSum t) (s'.directSum t') (Sum.map e e₁) (Sum.map g g₁) where
  v j i := by cases j <;> cases i; exacts [h.v _ _, rfl, rfl, h₁.v _ _]
  x i := by cases i; exacts [h.x _, h₁.x _]
  β i := by cases i; exacts [h.β _, h₁.β _]

theorem StepSubmoduleSystemCondition.reflImpl (s : FilteredColumnSystem BinaryIndex ρ κ) : StepSubmoduleSystemCondition s s id id := ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem StepSubmoduleSystemCondition.le [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {f : ColumnFunctional BinaryIndex} (hf : MatrixIsAdmissibleCondition I E f) {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} (hs : s.IsAdmissible (LocalImpl I E))
    (hs' : s'.IsAdmissible (LocalImpl I E)) {e : ρ ≃ ρ'} {g : κ → κ'} (h : StepSubmoduleSystemCondition s s' e g) : f s ≤ f s' := by
  classical
  refine hf s' s ((1 : Matrix ρ' ρ' ℤ).submatrix e (Equiv.refl _)) ((1 : Matrix ρ' ρ' ℤ).submatrix (Equiv.refl _) e)
    ((1 : Matrix κ' κ' ℤ).submatrix (Equiv.refl _) g) hs' hs ?_ ?_ ?_ fun i i' hi => ?_
  · rw [Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_one_equiv]
  · rw [Matrix.one_submatrix_mul, Matrix.mul_submatrix_one]
    ext j i
    exact h.v j i
  · obtain rfl : i = g i' := by
      by_contra hNeInProof
      exact hi (Matrix.one_apply_ne hNeInProof)
    exact ⟨(h.x i').symm, (h.β i').le⟩

def subsemiringDep (s : FilteredColumnSystem BinaryIndex ρ κ) (s' : FilteredColumnSystem BinaryIndex ρ' κ') : Prop := ∃ (e : ρ ≃ ρ') (g : κ ≃ κ'), StepSubmoduleSystemCondition s s' e g

theorem subsemiringDep.reflImpl (s : FilteredColumnSystem BinaryIndex ρ κ) : subsemiringDep s s := ⟨.refl _, .refl _, StepSubmoduleSystemCondition.reflImpl s⟩

theorem subsemiringDep.symm {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} (h : subsemiringDep s s') : subsemiringDep s' s := by
  obtain ⟨e, g, h⟩ := h
  exact ⟨e.symm, g.symm, fun j i => by simp [h.v], fun i => by simp [h.x], fun i => by simp [h.β]⟩

theorem subsemiringDep.trans {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} {s'' : FilteredColumnSystem BinaryIndex matrixInProof_984 realInProof_77} (h : subsemiringDep s s') (h' : subsemiringDep s' s'') :
    subsemiringDep s s'' := by
  obtain ⟨e, g, h⟩ := h
  obtain ⟨e', g', h'⟩ := h'
  exact ⟨e.trans e', g.trans g', fun j i => (h.v j i).trans (h'.v _ _), fun i => (h.x i).trans (h'.x _),
    fun i => (h.β i).trans (h'.β _)⟩

theorem subsemiringDep.mprInProof {ρ₁ κ₁ matrixInProof_992 keyInProof_6 : Type} {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} {t : FilteredColumnSystem BinaryIndex ρ₁ κ₁}
    {t' : FilteredColumnSystem BinaryIndex matrixInProof_992 keyInProof_6} (h : subsemiringDep s s') (h₁ : subsemiringDep t t') : subsemiringDep (s.directSum t) (s'.directSum t') := by
  obtain ⟨e, g, h⟩ := h
  obtain ⟨e₁, g₁, h₁⟩ := h₁
  exact ⟨e.sumCongr e₁, g.sumCongr g₁, h.mprInProof h₁⟩

theorem subsemiringDep_25 (s : FilteredColumnSystem BinaryIndex ρ κ) (s' : FilteredColumnSystem BinaryIndex ρ' κ') : subsemiringDep (s.directSum s') (s'.directSum s) :=
  ⟨.sumComm _ _, .sumComm _ _, by rintro (j | j) (i | i) <;> rfl, by rintro (i | i) <;> rfl,
    by rintro (i | i) <;> rfl⟩

theorem subsemiringDepS (s : FilteredColumnSystem BinaryIndex ρ κ) (s' : FilteredColumnSystem BinaryIndex ρ' κ') (s'' : FilteredColumnSystem BinaryIndex matrixInProof_984 realInProof_77) :
    subsemiringDep ((s.directSum s').directSum s'') (s.directSum (s'.directSum s'')) :=
  ⟨.sumAssoc _ _ _, .sumAssoc _ _ _, by rintro ((j | j) | j) ((i | i) | i) <;> rfl,
    by rintro ((i | i) | i) <;> rfl, by rintro ((i | i) | i) <;> rfl⟩

def aevalEqZero_2 : FilteredColumnSystem BinaryIndex Empty Empty := FilteredColumnSystem.identitySystem Empty.elim Empty.elim

theorem isAdmissibleInProof_7 {Q : PartitionPath BinaryIndex → Prop} : aevalEqZero_2.IsAdmissible Q := isAdmissibleInProof (fun j => j.elim) _

theorem subsemiringDep_24 (s : FilteredColumnSystem BinaryIndex ρ κ) : subsemiringDep (aevalEqZero_2.directSum s) s :=
  ⟨.emptySum _ _, .emptySum _ _, by rintro (⟨⟨⟩⟩ | j) (⟨⟨⟩⟩ | i); rfl, by rintro (⟨⟨⟩⟩ | i); rfl,
    by rintro (⟨⟨⟩⟩ | i); rfl⟩

theorem subsemiringDep.eq [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {f : ColumnFunctional BinaryIndex} (hf : MatrixIsAdmissibleCondition I E f) {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} (hs : s.IsAdmissible (LocalImpl I E))
    (hs' : s'.IsAdmissible (LocalImpl I E)) (h : subsemiringDep s s') : f s = f s' := by
  obtain ⟨_, _, h₁⟩ := h.symm
  obtain ⟨_, _, h₂⟩ := h
  exact le_antisymm (h₂.le hf hs hs') (h₁.le hf hs' hs)

variable (I E) in
structure MatrixValidIsAdmissibleSData : Type 1 where
  {ρ : Type}
  {κ : Type}
  [sInProof_4 : Fintype ρ]
  [sInProof_3 : DecidableEq ρ]
  [sInProof_2 : Fintype κ]
  {s : FilteredColumnSystem BinaryIndex ρ κ}
  valid : s.IsAdmissible (LocalImpl I E)

attribute [instance] MatrixValidIsAdmissibleSData.sInProof_4 MatrixValidIsAdmissibleSData.sInProof_3 MatrixValidIsAdmissibleSData.sInProof_2

instance : Setoid (MatrixValidIsAdmissibleSData I E) := ⟨fun a b => subsemiringDep a.s b.s, fun a => subsemiringDep.reflImpl a.s, subsemiringDep.symm, subsemiringDep.trans⟩

variable (I E) in
def MvPolynomialSubringCondition : Type 1 := Quotient (inferInstance : Setoid (MatrixValidIsAdmissibleSData I E))

def idealInclusion [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.IsAdmissible (LocalImpl I E)) : MvPolynomialSubringCondition I E :=
  Quotient.mk _ ⟨hs⟩

@[elab_as_elim]
theorem MvPolynomialSubringCondition.adjoinEqTop {p : MvPolynomialSubringCondition I E → Prop} (a : MvPolynomialSubringCondition I E) (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.IsAdmissible (LocalImpl I E)), p (idealInclusion hs)) : p a :=
  Quotient.inductionOn a fun a => h a.valid

instance : Add (MvPolynomialSubringCondition I E) :=
  ⟨Quotient.map₂ (fun a b => ⟨isAdmissibleInProof_3 a.valid b.valid⟩) fun _ _ h _ _ h' => subsemiringDep.mprInProof h h'⟩

instance : Zero (MvPolynomialSubringCondition I E) := ⟨idealInclusion isAdmissibleInProof_7⟩

theorem idealInclusionIdentity_5 [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : FilteredColumnSystem BinaryIndex ρ κ}
    {s' : FilteredColumnSystem BinaryIndex ρ' κ'} (hs : s.IsAdmissible (LocalImpl I E)) (hs' : s'.IsAdmissible (LocalImpl I E)) :
    idealInclusion hs + idealInclusion hs' = idealInclusion (isAdmissibleInProof_3 hs hs') := rfl

theorem MvPolynomialSubringCondition.addIdentity_183 (a b c : MvPolynomialSubringCondition I E) : a + b + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c fun _ _ _ => Quotient.sound (subsemiringDepS _ _ _)

theorem MvPolynomialSubringCondition.addIdentity_185 (a b : MvPolynomialSubringCondition I E) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun _ _ => Quotient.sound (subsemiringDep_25 _ _)

theorem MvPolynomialSubringCondition.addEqA_2 (a : MvPolynomialSubringCondition I E) : 0 + a = a := Quotient.inductionOn a fun _ => Quotient.sound (subsemiringDep_24 _)

instance : AddCommMonoid (MvPolynomialSubringCondition I E) where
  add_assoc := MvPolynomialSubringCondition.addIdentity_183
  zero_add := MvPolynomialSubringCondition.addEqA_2
  add_zero a := (MvPolynomialSubringCondition.addIdentity_185 a 0).trans (MvPolynomialSubringCondition.addEqA_2 a)
  add_comm := MvPolynomialSubringCondition.addIdentity_185
  nsmul := nsmulRec

def quotientOutInProof (f : ColumnFunctional BinaryIndex) (a : MvPolynomialSubringCondition I E) : ℝ := f (Quotient.out a).s

theorem quotientOutIdentity [Fintype ρ] [DecidableEq ρ] [Fintype κ] {f : ColumnFunctional BinaryIndex} (hf : MatrixIsAdmissibleCondition I E f) {s : FilteredColumnSystem BinaryIndex ρ κ}
    (hs : s.IsAdmissible (LocalImpl I E)) : quotientOutInProof f (idealInclusion hs) = f s :=
  subsemiringDep.eq hf (Quotient.out (idealInclusion hs)).valid hs (Quotient.mk_out (⟨hs⟩ : MatrixValidIsAdmissibleSData I E))

def matrixInProof_282 (Δ : MvPolynomialSubringCondition I E → ℝ) : ColumnFunctional BinaryIndex := fun {ρ κ} s =>
  Δ (@Classical.epsilon _ ⟨0⟩ fun a => ∃ (_ : Fintype ρ) (_ : DecidableEq ρ) (_ : Fintype κ)
    (hs : s.IsAdmissible (LocalImpl I E)), a = idealInclusion hs)

theorem matrixEqIdealInclusion [Fintype ρ] [DecidableEq ρ] [Fintype κ] (Δ : MvPolynomialSubringCondition I E → ℝ) {s : FilteredColumnSystem BinaryIndex ρ κ}
    (hs : s.IsAdmissible (LocalImpl I E)) : matrixInProof_282 Δ s = Δ (idealInclusion hs) := by
  obtain ⟨_, _, _, hs', h⟩ := Classical.epsilon_spec (p := fun a => ∃ (_ : Fintype ρ) (_ : DecidableEq ρ)
    (_ : Fintype κ) (hs : s.IsAdmissible (LocalImpl I E)), a = idealInclusion hs) ⟨idealInclusion hs, _, _, _, hs, rfl⟩
  exact congrArg Δ (h.trans (Quotient.sound (subsemiringDep.reflImpl s)))

end ArithmeticProofFramework.FlatRealization.AddSubmonoidBddBelowTheory
