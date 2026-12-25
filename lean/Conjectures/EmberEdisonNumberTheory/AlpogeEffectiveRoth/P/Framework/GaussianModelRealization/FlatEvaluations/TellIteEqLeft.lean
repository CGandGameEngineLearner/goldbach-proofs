module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.Restrict
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.SelfSumOfIsEmpty

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PropDecidableFlatTheory

variable {A B ι κ : Type}

def HaveIPropDecidableCondition_2 (e : mvPolynomialMatrix A) (ψ : A → ∀ l, e.X l) : Prop :=
  ∀ ω z, e.T ω z = haveI := Classical.propDecidable (z = ψ ω); if z = ψ ω then 1 else 0

theorem notNotInProof {e : mvPolynomialMatrix A} {ψ : A → ∀ l, e.X l} (h1 : ∀ ω, e.T ω (ψ ω) = 1) (h0 : ∀ ω z, e.T ω z ≠ 0 → z = ψ ω) :
    HaveIPropDecidableCondition_2 e ψ := fun ω z => by
  split_ifs with h
  · rw [h, h1]
  · exact not_not.1 fun hNeInProof => h (h0 ω z hNeInProof)

theorem HaveIPropDecidableCondition_2.ackMembership {e : mvPolynomialMatrix A} {ψ : A → ∀ l, e.X l} (h : HaveIPropDecidableCondition_2 e ψ) (ω : A) : e.T ω (ψ ω) = 1 :=
  (h ω _).trans (ite_eq_left rfl)

theorem HaveIPropDecidableCondition_2.eq {e : mvPolynomialMatrix A} {ψ : A → ∀ l, e.X l} (h : HaveIPropDecidableCondition_2 e ψ) {ω : A} {z} (hz : e.T ω z ≠ 0) : z = ψ ω :=
  not_not.1 fun hNeInProof => hz ((h ω z).trans (ite_eq_right hNeInProof))

section tell
variable {e : mvPolynomialMatrix A} {ψ : A → ∀ l, e.X l} {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)]
  (lab : ∀ p, A → M p) (q : Q → EuclideanPlane)

def lab_8 (ψ : A → ∀ l, e.X l) (ω : A) : ∀ l, (e.labGtRec M lab q).X l := Sum.rec (ψ ω) fun p => lab p ω

theorem HaveIPropDecidableCondition_2.labGtRec (h : HaveIPropDecidableCondition_2 e ψ) : HaveIPropDecidableCondition_2 (e.labGtRec M lab q) (lab_8 M lab q ψ) := by
  refine notNotInProof (fun ω => (ite_eq_left fun _ => rfl).trans (h.ackMembership ω)) fun ω z hz => ?_
  have h1 : ∀ p, z (.inr p) = lab p ω := not_not.1 fun hNeInProof => hz (ite_eq_right hNeInProof)
  have h2 := h.eq fun h0 => hz ((ite_eq_left h1).trans h0)
  funext l
  rcases l with l | p
  exacts [congrFun h2 l, h1 p]

theorem labEqInl_2 (ω : A) : (e.labGtRec M lab q).supportLeUniv (lab_8 M lab q ψ ω) = e.supportLeUniv (ψ ω) :=
  congrArg (· + e.finsuppStrictBound) <| (Fintype.sum_sum_type _).trans <| (congrArg (_ + ·) sum_const_zero).trans (add_zero _)
end tell

section detEqFromCols
variable [Fintype ι] {a : ι → mvPolynomialMatrix A} {ψ : ∀ i, A → ∀ l, (a i).X l}

open Classical in
def recInProof_7 (a : ι → mvPolynomialMatrix A) (ψ : ∀ i, A → ∀ l, (a i).X l) (s : ι × A) : ∀ l, (mvPolynomialMatrix.detEqFromCols a).X l :=
  Option.rec s.1 fun p => if p.1 = s.1 then some (ψ p.1 s.2 p.2) else none

theorem recIdentity_6 (i : ι) (ω : A) (l : (a i).L) : recInProof_7 a ψ (i, ω) (some ⟨i, l⟩) = some (ψ i ω l) :=
  ite_eq_left rfl

theorem recEqNone {i j : ι} (h : j ≠ i) (ω : A) (l : (a j).L) : recInProof_7 a ψ (i, ω) (some ⟨j, l⟩) = none :=
  ite_eq_right h

theorem recInProof_14 (h : ∀ i, HaveIPropDecidableCondition_2 (a i) (ψ i)) : HaveIPropDecidableCondition_2 (mvPolynomialMatrix.detEqFromCols a) (recInProof_7 a ψ) := by
  classical
  refine notNotInProof (fun ⟨i, ω⟩ => ?_) fun ⟨i, ω⟩ z hz => ?_
  · refine (ite_eq_left rfl).trans ((ite_eq_left fun j l hj => recEqNone hj ω l).trans ?_)
    refine (sum_eq_single (ψ i ω) (fun x _ hNeInProof => ?_) (by simp)).trans
      ((ite_eq_left fun l => recIdentity_6 i ω l).trans ((h i).ackMembership ω))
    exact ite_eq_right fun hx => hNeInProof (funext fun l => Option.some.inj ((hx l).symm.trans (recIdentity_6 i ω l)))
  · have h1 : z none = i := not_not.1 fun hNeInProof => hz (ite_eq_right hNeInProof)
    have hz1Impl := fun h0 => hz ((ite_eq_left h1).trans h0)
    have h2 : ∀ j l, j ≠ i → z (some ⟨j, l⟩) = none := not_not.1 fun hNeInProof => hz1Impl (ite_eq_right hNeInProof)
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero fun h0 => hz1Impl ((ite_eq_left h2).trans h0)
    have h3 : ∀ l, z (some ⟨i, l⟩) = some (x l) := not_not.1 fun hNeInProof => hx (ite_eq_right hNeInProof)
    obtain rfl := (h i).eq fun h0 => hx ((ite_eq_left h3).trans h0)
    funext l
    rcases l with _ | ⟨j, l⟩
    · exact h1
    · by_cases hj : j = i
      · subst hj
        exact (h3 l).trans (recIdentity_6 j ω l).symm
      · exact (h2 j l hj).trans (recEqNone hj ω l).symm

theorem recIdentity_3 (i : ι) (ω : A) : (mvPolynomialMatrix.detEqFromCols a).supportLeUniv (recInProof_7 a ψ (i, ω)) = (a i).supportLeUniv (ψ i ω) := by
  classical
  refine (add_zero _).trans ((Fintype.sum_option _).trans ((add_comm _ _).trans (congrArg (· + (a i).finsuppStrictBound) ?_)))
  rw [Fintype.sum_sigma, sum_eq_single i (fun j _ hj => sum_eq_zero fun l _ => ?_) (by simp)]
  · exact sum_congr rfl fun l _ => congrArg (fun o : Option _ => o.elim 0 ((a i).wt l)) (recIdentity_6 i ω l)
  · exact congrArg (fun o : Option _ => o.elim 0 ((a j).wt l)) (recEqNone hj ω l)

theorem iIdentity_4 {i : ι} {ω : A} {s' : ι × A} {l : (a i).L}
    (h : recInProof_7 a ψ (i, ω) (some ⟨i, l⟩) = recInProof_7 a ψ s' (some ⟨i, l⟩)) : i = s'.1 ∧ ψ i ω l = ψ i s'.2 l := by
  obtain ⟨j, ω'⟩ := s'
  obtain rfl : i = j := not_not.1 fun hNeInProof => by
    cases ((recIdentity_6 i ω l).symm.trans h).trans (recEqNone hNeInProof ω' l)
  exact ⟨rfl, Option.some.inj (((recIdentity_6 i ω l).symm.trans h).trans (recIdentity_6 i ω' l))⟩

theorem recIdentity {a' : ι → mvPolynomialMatrix A} {ψ' : ∀ i, A → ∀ l, (a' i).X l} {j : ι} {l : (a j).L} {l' : (a' j).L}
    (hl : ∀ ω ω', ψ' j ω l' = ψ' j ω' l' → ψ j ω l = ψ j ω' l) {s s' : ι × A}
    (h : recInProof_7 a' ψ' s (some ⟨j, l'⟩) = recInProof_7 a' ψ' s' (some ⟨j, l'⟩)) :
    recInProof_7 a ψ s (some ⟨j, l⟩) = recInProof_7 a ψ s' (some ⟨j, l⟩) := by
  obtain ⟨i, ω⟩ := s
  obtain ⟨i', ω'⟩ := s'
  by_cases hi : j = i
  · subst hi
    obtain ⟨rfl, h2⟩ : j = i' ∧ _ := iIdentity_4 h
    exact (recIdentity_6 j ω l).trans ((congrArg some (hl _ _ h2)).trans (recIdentity_6 j ω' l).symm)
  · have hi' : j ≠ i' := by
      rintro rfl
      exact hi (iIdentity_4 h.symm).1
    exact (recEqNone hi ω l).trans (recEqNone hi' ω' l).symm
end detEqFromCols

section link
variable [Fintype A] [Fintype B] (s : ℝ) {t : mvPolynomialMatrix B} {u : mvPolynomialMatrix A} {χ : B → ∀ l, t.X l} {ψ : A → ∀ l, u.X l}

def recInProof_12 (k : B → A → ℚ) (χ : B → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (σ : B × A) : ∀ v, (integralIdentityIdentity_2 s t u k).X v :=
  Sum.rec (χ σ.1) (ψ σ.2)

theorem recGt_7 (k : B → A → ℚ) (ht : HaveIPropDecidableCondition_2 t χ) (hu : HaveIPropDecidableCondition_2 u ψ) :
    HaveIPropDecidableCondition (integralIdentityIdentity_2 s t u k) (fun σ => k σ.1 σ.2) (recInProof_12 s k χ ψ) := fun z => by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun β _ => sum_congr rfl fun α _ => ?_
  split_ifs with h
  · subst h
    exact (congrArg₂ (k β α * · * ·) (ht.ackMembership β) (hu.ackMembership α)).trans (by ring)
  · by_contra hNeInProof
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hNeInProof
    refine h (funext ?_)
    rintro (v | v)
    exacts [congrFun (ht.eq (right_ne_zero_of_mul h1)) v, congrFun (hu.eq h2) v]

theorem inlIdentity_5 (k : B → A → ℚ) (σ : B × A) :
    (integralIdentityIdentity_2 s t u k).supportLeUniv (recInProof_12 s k χ ψ σ) = t.supportLeUniv (χ σ.1) + u.supportLeUniv (ψ σ.2) :=
  (congrArg (· + (t.finsuppStrictBound + u.finsuppStrictBound)) (Fintype.sum_sum_type _)).trans (add_add_add_comm _ _ _ _)
end link

section pair
variable [Fintype A] (s : ℝ) {t u : mvPolynomialMatrix A} {χ : A → ∀ l, t.X l} {ψ : A → ∀ l, u.X l}

def recInProof_9 (χ : A → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (ω : A) : ∀ v, (evalEqZero s t u).X v := Sum.rec (χ ω) (ψ ω)

theorem recGt_4 (ht : HaveIPropDecidableCondition_2 t χ) (hu : HaveIPropDecidableCondition_2 u ψ) : HaveIPropDecidableCondition (evalEqZero s t u) (fun _ => 1) (recInProof_9 s χ ψ) := by
  classical
  have h := (recGt_7 s (fun β α => if β = α then 1 else 0) ht hu).restrictImpl (f := fun ω : A => (ω, ω))
    (fun _ _ h => congrArg Prod.fst h) fun σ hσ => ite_eq_right fun h => hσ ⟨σ.1, Prod.ext rfl h⟩
  have hμ : ((fun σ : A × A => if σ.1 = σ.2 then (1 : ℚ) else 0) ∘ fun ω : A => (ω, ω)) = fun _ => 1 :=
    funext fun _ => ite_eq_left rfl
  rw [hμ] at h
  exact h

theorem recEqLog (ω : A) :
    (evalEqZero s t u).supportLeUniv (recInProof_9 s χ ψ ω) = t.supportLeUniv (χ ω) + u.supportLeUniv (ψ ω) - s * Real.log (Fintype.card A) :=
  (addIdentity_55 _ _ _).trans (congrArg (· + _) (inlIdentity_5 s _ (ω, ω)))
end pair

section adjoinIdentity
variable [Fintype A] [Fintype ι] [Fintype κ] (s : ℝ) {b : κ → mvPolynomialMatrix A} {a : ι → mvPolynomialMatrix A} (m : Matrix κ ι ℚ)
  {χ : ∀ k, A → ∀ l, (b k).X l} {ψ : ∀ i, A → ∀ l, (a i).X l}

def adjoinIdentity_6 (χ : ∀ k, A → ∀ l, (b k).X l) (ψ : ∀ i, A → ∀ l, (a i).X l) (σ : (κ × ι) × A) :
    ∀ v, (adjoinIdentity s b a m).X v := Sum.rec (recInProof_7 b χ (σ.1.1, σ.2)) (recInProof_7 a ψ (σ.1.2, σ.2))

theorem adjoinIdentityGt (hb : ∀ k, HaveIPropDecidableCondition_2 (b k) (χ k)) (ha : ∀ i, HaveIPropDecidableCondition_2 (a i) (ψ i)) :
    HaveIPropDecidableCondition (adjoinIdentity s b a m) (fun σ => m σ.1.1 σ.1.2) (adjoinIdentity_6 s m χ ψ) := by
  classical
  have h := (recGt_7 s (fun β α => if β.2 = α.2 then m β.1 α.1 else 0) (recInProof_14 hb) (recInProof_14 ha)).restrictImpl
    (f := fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2)))
    (fun _ _ h => by simp only [Prod.ext_iff] at h ⊢; exact ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩)
    fun σ hσ => ite_eq_right fun h => hσ ⟨((σ.1.1, σ.2.1), σ.1.2), Prod.ext rfl (Prod.ext rfl h)⟩
  have hμ : ((fun σ : (κ × A) × ι × A => if σ.1.2 = σ.2.2 then m σ.1.1 σ.2.1 else 0) ∘
      fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2))) = fun σ => m σ.1.1 σ.1.2 :=
    funext fun _ => ite_eq_left rfl
  rw [hμ] at h
  exact h

theorem adjoinIdentityEqInl (σ : (κ × ι) × A) : (adjoinIdentity s b a m).supportLeUniv (adjoinIdentity_6 s m χ ψ σ) =
    (b σ.1.1).supportLeUniv (χ _ σ.2) + (a σ.1.2).supportLeUniv (ψ _ σ.2) - s * Real.log (Fintype.card A) := by
  rw [← recIdentity_3 (ψ := χ), ← recIdentity_3 (ψ := ψ)]
  exact (addIdentity_55 _ _ _).trans (congrArg (· + _) (inlIdentity_5 s _ ((σ.1.1, σ.2), (σ.1.2, σ.2))))

theorem labConditionGtLab {M : Type} {lab : A → M} {p : EuclideanPlane}
    (h : ∀ i, ∃ l, (a i).d l = p ∧ ∀ ω ω', ψ i ω l = ψ i ω' l → lab ω = lab ω') :
    LabCondition (adjoinIdentity s b a m) (adjoinIdentity_6 s m χ ψ) p fun σ => (σ.1.2, lab σ.2) := fun σ σ' hσ => by
  obtain ⟨l, hl, hlab⟩ := h σ.1.2
  obtain ⟨h1, h2⟩ := iIdentity_4 (hσ (.inr (some ⟨σ.1.2, l⟩)) hl)
  exact Prod.ext h1 (hlab _ _ h2)

theorem labConditionGtLab_2 {M : Type} {lab : A → M} {p : EuclideanPlane}
    (h : ∀ k, ∃ l, (b k).d l = p ∧ ∀ ω ω', χ k ω l = χ k ω' l → lab ω = lab ω') :
    LabCondition (adjoinIdentity s b a m) (adjoinIdentity_6 s m χ ψ) (p + !₂[0, s]) fun σ => (σ.1.1, lab σ.2) := fun σ σ' hσ => by
  obtain ⟨l, hl, hlab⟩ := h σ.1.1
  obtain ⟨h1, h2⟩ := iIdentity_4 (hσ (.inl (some ⟨σ.1.1, l⟩)) (congrArg (· + _) hl))
  exact Prod.ext h1 (hlab _ _ h2)
end adjoinIdentity

end ArithmeticProofFramework.FlatRealization.PropDecidableFlatTheory
