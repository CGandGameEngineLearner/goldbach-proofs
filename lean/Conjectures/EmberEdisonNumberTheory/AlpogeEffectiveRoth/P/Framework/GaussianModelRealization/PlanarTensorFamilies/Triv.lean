module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.IteNeRightIffReducible

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BlankFlatTheory

section tot
variable (a : kroneckerMapTraceEnd) {M : Type} [Fintype M] (v₀ : a.V)

theorem inlIdentity_6 {Q : Type} [Fintype Q] [DecidableEq Q] (c : a.X v₀ → M) (q : Q → EuclideanPlane) (z) :
    (a.recGt v₀ c q).supportLeUniv z = a.supportLeUniv fun v => z (.inl v) := by
  have : (a.recGt v₀ c q).supportLeUniv z = (∑ v, a.wt v (z (.inl v)) + ∑ _p : Q, 0) + a.finsuppStrictBound :=
    congrArg (· + a.finsuppStrictBound) (Fintype.sum_sum_type _)
  simpa [kroneckerMapTraceEnd.supportLeUniv] using this

theorem addIdentity_138 (g : a.X v₀ → ℝ) (x) : (a.recInProof_3 v₀ g).supportLeUniv x = a.supportLeUniv x + g (x v₀) := by
  have : (a.recInProof_3 v₀ g).supportLeUniv x = ∑ v : a.V, (a.wt v (x v) + if h : v = v₀ then g (h ▸ x v) else 0) + a.finsuppStrictBound := by
    congr!
  rw [this, sum_add_distrib, Finset.sum_dite_eq']
  simp only [mem_univ, ite_true, kroneckerMapTraceEnd.supportLeUniv]
  ring

theorem inlIdentity_14 (c : a.X v₀ → M) (Y : M → kroneckerMapTraceEnd) (z) : (a.recInl_2 v₀ c Y).supportLeUniv z =
    a.supportLeUniv (fun v => z (.inl v)) + (Y (c (z (.inl v₀)))).finsuppStrictBound +
      ∑ m, ∑ v, Option.elim (z (.inr ⟨m, v⟩)) 0 ((Y m).wt v) := by
  have : (a.recInl_2 v₀ c Y).supportLeUniv z =
      (∑ v : a.V, (a.wt v (z (.inl v)) + if h : v = v₀ then (Y (c (h ▸ z (.inl v)))).finsuppStrictBound else 0) +
        ∑ p : Σ m, (Y m).V, Option.elim (z (.inr p)) 0 ((Y p.1).wt p.2)) + a.finsuppStrictBound := by
    refine (congrArg (· + a.finsuppStrictBound) (Fintype.sum_sum_type _)).trans ?_
    congr!
  rw [this, sum_add_distrib, Finset.sum_dite_eq', Fintype.sum_sigma]
  simp only [mem_univ, ite_true, kroneckerMapTraceEnd.supportLeUniv]
  ring
end tot

def triv : kroneckerMapTraceEnd := kroneckerMapTraceEnd.mvPolynomialIdentity (V := Empty) Unit Empty.elim

theorem trivEqOne (x) : triv.T x = 1 := by simp [triv, kroneckerMapTraceEnd.mvPolynomialIdentity]

theorem trivNeZero : triv.T ≠ 0 := fun h => one_ne_zero ((trivEqOne fun u : Empty => u.elim).symm.trans (congrFun h _))

namespace subringInProof_5
variable {H : PostCarrier_2} {K K' : Type} [Fintype K] [Fintype K']

open Classical in
@[reducible] def cutOutInWeightGt (H : PostCarrier_2) (K : Type) [Fintype K] : subringInProof_5 H K where
  O := Unit
  Z := K
  T _ b k x := if b = k ∧ x = H.blank then 1 else 0
  w _ := 0

variable (P : subringInProof_5 H K') (Z : subringInProof_5 H K) (h s : ℝ)

def cardEqAlgebraMap : Bool → kroneckerMapTraceEnd := Bool.rec triv (P.recZMod h h)

def comapIdentity_2 : kroneckerMapTraceEnd := ((cutOutInWeightGt H K ⊞ Z).recZMod h s).recInl_2 .o (lab (cutOutInWeightGt H K) Z h s .o) (cardEqAlgebraMap P h)

def symDistinctRecZMod : kroneckerMapTraceEnd := ((P.symDistinct K ⊞ Z).recZMod h s).recGt .o (lab (P.symDistinct K) Z h s .o) H.d

def recInProof_10 (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (k : K) (x : ∀ l, H.X l) (β : H.L → Bool) :
    ∀ v, (symDistinctRecZMod P Z h s).X v := Sum.rec (weierstrassCurveSubmodule.recInProof_4 a b k x) β

def comapIdentity_18 (a : Unit ⊕ Z.O) (b : K ⊕ Z.Z) (k : K) (x : ∀ l, H.X l) (y : ∀ v, Option ((P.recZMod h h).X v)) :
    ∀ v, (comapIdentity_2 P Z h s).X v :=
  Sum.rec (weierstrassCurveSubmodule.recInProof_4 a b k x) fun p => match p with
    | ⟨false, e⟩ => e.elim
    | ⟨true, v⟩ => y v

theorem xEqRec (x : ∀ v, (symDistinctRecZMod P Z h s).X v) : ∃ a b k y β, x = recInProof_10 P Z h s a b k y β :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.hidImpl l)), fun l => x (.inr l), by
    funext v; rcases v with (_ | _ | _ | _) | _ <;> rfl⟩

theorem xEqComapIdentity_2 (x : ∀ v, (comapIdentity_2 P Z h s).X v) : ∃ a b k x' y, x = comapIdentity_18 P Z h s a b k x' y :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.hidImpl l)), fun v => x (.inr ⟨true, v⟩), by
    funext v
    rcases v with (_ | _ | _ | _) | ⟨_ | _, v⟩
    exacts [rfl, rfl, rfl, rfl, v.elim, rfl]⟩

def recZMod_2 (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (x : ∀ l, H.X l) (β : H.L → Bool) :
    ∀ v, Option ((P.recZMod h h).X v) :=
  weierstrassCurveSubmodule.rec a.getLeft? (b.getLeft?.map (·.1.1)) (b.getLeft?.map (·.1.2)) fun l => if β l then some (x l) else none

def blankInProof (x : ∀ l, H.X l) (β : H.L → Bool) : ∀ l, H.X l := fun l => if β l then H.blank l else x l

def split (x : ∀ v, (symDistinctRecZMod P Z h s).X v) : ∀ v, (comapIdentity_2 P Z h s).X v :=
  comapIdentity_18 P Z h s (Sum.map (fun _ => ()) id (x (.inl .o))) (Sum.map (·.2) id (x (.inl .z))) (x (.inl .t))
    (blankInProof (fun l => x (.inl (.hidImpl l))) fun l => x (.inr l))
    (recZMod_2 P Z h (x (.inl .o)) (x (.inl .z)) (fun l => x (.inl (.hidImpl l))) fun l => x (.inr l))

theorem recEqComapIdentity_4 (a b k x β) : split P Z h s (recInProof_10 P Z h s a b k x β) =
    comapIdentity_18 P Z h s (a.map (fun _ => ()) id) (b.map (·.2) id) k (blankInProof x β) (recZMod_2 P Z h a b x β) := rfl

theorem locComapIdentity : Loc (symDistinctRecZMod P Z h s) (comapIdentity_2 P Z h s) (split P Z h s) := by
  rintro ((_ | _ | _ | l) | ⟨_ | _, v⟩) x₁ x₂ e
  · exact congrArg (Sum.map (fun _ => ()) id) (e (.inl .o) rfl)
  · exact congrArg (Sum.map Prod.snd id) (e (.inl .z) rfl)
  · exact e (.inl .t) rfl
  · exact congrArg₂ (fun (β : Bool) (x : H.X l) => if β then H.blank l else x) (e (.inr l) rfl)
      (e (.inl (.hidImpl l)) rfl)
  · exact v.elim
  · rcases v with _ | _ | _ | l
    · exact congrArg Sum.getLeft? (e (.inl .o) rfl)
    · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.1)) (e (.inl .z) rfl)
    · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.2)) (e (.inl .z) rfl)
    · exact congrArg₂ (fun (β : Bool) (x : H.X l) => if β then some x else none) (e (.inr l) rfl)
        (e (.inl (.hidImpl l)) rfl)

theorem injectiveInProof_25 : Function.Injective (split P Z h s) := by
  intro x x' e
  obtain ⟨a, b, k, x, β, rfl⟩ := xEqRec P Z h s x
  obtain ⟨a', b', k', x', β', rfl⟩ := xEqRec P Z h s x'
  have a1 : a.map (fun _ => ()) id = a'.map (fun _ => ()) id := congrFun e (.inl .o)
  have a2 : a.getLeft? = a'.getLeft? := congrFun e (.inr ⟨true, .o⟩)
  have b1Impl : b.map (·.2) id = b'.map (·.2) id := congrFun e (.inl .z)
  have b2Impl : b.getLeft?.map (·.1.1) = b'.getLeft?.map (·.1.1) := congrFun e (.inr ⟨true, .z⟩)
  have b3Impl : b.getLeft?.map (·.1.2) = b'.getLeft?.map (·.1.2) := congrFun e (.inr ⟨true, .t⟩)
  have k1Impl : k = k' := congrFun e (.inl .t)
  have x1 : ∀ l, β l = β' l ∧ x l = x' l := fun l => by
    have e1 : (if β l then H.blank l else x l) = if β' l then H.blank l else x' l := congrFun e (.inl (.hidImpl l))
    have e2 : (if β l then some (x l) else none) = if β' l then some (x' l) else none :=
      congrFun e (.inr ⟨true, .hidImpl l⟩)
    cases h1 : β l <;> cases h2 : β' l <;> simp_all
  obtain rfl : a = a' := by rcases a with a | a <;> rcases a' with a' | a' <;> simp_all
  obtain rfl : b = b' := by
    rcases b with ⟨⟨_, _⟩, _⟩ | b <;> rcases b' with ⟨⟨_, _⟩, _⟩ | b' <;> simp_all
  obtain rfl : β = β' := funext fun l => (x1 l).1
  obtain rfl : x = x' := funext fun l => (x1 l).2
  rw [k1Impl]

open Classical in
theorem recEqIsLeft (a b k x β) : (symDistinctRecZMod P Z h s).T (recInProof_10 P Z h s a b k x β) =
    if ∀ l, β l = a.isLeft then (P.symDistinct K ⊞ Z).T a b k x else 0 := by
  exact ite_congr rfl (fun _ => rfl) fun _ => rfl

theorem comapIdentityInr {a b k x y a' b' k' x'} (hy : ∀ v, y v = some (weierstrassCurveSubmodule.recInProof_4 a' b' k' x' v)) :
    kroneckerMapTraceEnd.recInProof (X := fun m => (cardEqAlgebraMap P h m).X) true (cardEqAlgebraMap P h true).T (fun p => comapIdentity_18 P Z h s a b k x y (.inr p)) =
      P.T a' b' k' x' :=
  arithmeticActionIdentity_21 (X := fun m => (cardEqAlgebraMap P h m).X) (i := true) (x := weierstrassCurveSubmodule.recInProof_4 a' b' k' x')
    (by rintro (_ | _) l hj; exacts [l.elim, absurd rfl hj]) hy

theorem comapIdentityInr_2 {a b k x y} (hy : ∀ v, y v = none) :
    kroneckerMapTraceEnd.recInProof (X := fun m => (cardEqAlgebraMap P h m).X) false (cardEqAlgebraMap P h false).T (fun p => comapIdentity_18 P Z h s a b k x y (.inr p)) = 1 :=
  (arithmeticActionIdentity_21 (x := fun e : Empty => e.elim) (by rintro (_ | _) l hj; exacts [absurd rfl hj, hy l])
    fun e : Empty => e.elim).trans (trivEqOne _)

theorem comapIdentityIdentity_37 (a b k x y) : (comapIdentity_2 P Z h s).T (comapIdentity_18 P Z h s a b k x y) = (cutOutInWeightGt H K ⊞ Z).T a b k x *
    kroneckerMapTraceEnd.recInProof (X := fun m => (cardEqAlgebraMap P h m).X) a.isLeft (cardEqAlgebraMap P h a.isLeft).T fun p => comapIdentity_18 P Z h s a b k x y (.inr p) :=
  rfl

theorem inlIdentity_64 {a b k x y} (hx : (comapIdentity_2 P Z h s).T (comapIdentity_18 P Z h s a b k x y) ≠ 0) :
    (a = .inl () ∧ b = .inl k ∧ x = H.blank ∧ ∃ a' b' k' x', ∀ v, y v = some (weierstrassCurveSubmodule.recInProof_4 a' b' k' x' v)) ∨
      (∃ a' b', a = .inr a' ∧ b = .inr b' ∧ ∀ v, y v = none) := by
  classical
  rw [comapIdentityIdentity_37] at hx
  have h1 := left_ne_zero_of_mul hx
  have h2 := iteNeRightIffExistsNeZeroOfSumNeNe (right_ne_zero_of_mul hx)
  rcases a with a | a <;> rcases b with b | b
  · obtain ⟨rfl, rfl⟩ := (ite_ne_right_iff.1 h1).1
    obtain ⟨-, y', hy, -⟩ := h2
    obtain ⟨a', b', k', x', rfl⟩ := weierstrassCurveSubmodule.pointsNeMvPolynomial y'
    exact .inl ⟨rfl, rfl, rfl, a', b', k', x', hy⟩
  · exact absurd rfl h1
  · exact absurd rfl h1
  · exact .inr ⟨a, b, rfl, rfl, fun v => h2.1 true v (by simp)⟩

theorem recEqComapIdentity_2 (a b k' k x) : split P Z h s (recInProof_10 P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
    comapIdentity_18 P Z h s (.inl ()) (.inl k) k H.blank fun v => some (weierstrassCurveSubmodule.recInProof_4 a b k' x v) := by
  rw [recEqComapIdentity_4]
  congr 1
  funext v
  cases v <;> rfl

theorem recEqComapIdentity (a b k x) : split P Z h s (recInProof_10 P Z h s (.inr a) (.inr b) k x fun _ => false) =
    comapIdentity_18 P Z h s (.inr a) (.inr b) k x fun _ => none := by
  rw [recEqComapIdentity_4]
  congr 1
  funext v
  cases v <;> rfl

theorem recIdentity_5 (x) (hx : (comapIdentity_2 P Z h s).T x ≠ 0) : (∃ a b k' k y,
    x = split P Z h s (recInProof_10 P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true)) ∨
      ∃ a b k y, x = split P Z h s (recInProof_10 P Z h s (.inr a) (.inr b) k y fun _ => false) := by
  obtain ⟨a, b, k, x, y, rfl⟩ := xEqComapIdentity_2 P Z h s x
  rcases inlIdentity_64 P Z h s hx with ⟨rfl, rfl, rfl, a', b', k', x', hy⟩ | ⟨a', b', rfl, rfl, hy⟩
  · exact .inl ⟨a', b', k', k, x', by rw [recEqComapIdentity_2, funext hy]⟩
  · exact .inr ⟨a', b', k, x, by rw [recEqComapIdentity, funext hy]⟩

theorem recIdentity_2 (x) (hx : (symDistinctRecZMod P Z h s).T x ≠ 0) :
    (∃ a b k' k y, x = recInProof_10 P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true) ∨
      ∃ a b k y, x = recInProof_10 P Z h s (.inr a) (.inr b) k y fun _ => false := by
  classical
  obtain ⟨a, b, k, x, β, rfl⟩ := xEqRec P Z h s x
  rw [recEqIsLeft] at hx
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 hx
  obtain rfl : β = fun _ => a.isLeft := funext h1
  rcases a with a | a <;> rcases b with ⟨⟨b, k'⟩, k''⟩ | b
  · obtain rfl : k'' = k := (ite_ne_right_iff.1 h2).1
    exact .inl ⟨_, _, _, _, _, rfl⟩
  · exact absurd rfl h2
  · exact absurd rfl h2
  · exact .inr ⟨_, _, _, _, rfl⟩

theorem recEqComapIdentity_5 (a b k' k x) : (symDistinctRecZMod P Z h s).T (recInProof_10 P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
    (comapIdentity_2 P Z h s).T (split P Z h s (recInProof_10 P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true)) := by
  rw [recEqComapIdentity_2, comapIdentityIdentity_37, recEqIsLeft]
  exact Eq.trans (by simp) (congrArg _ (comapIdentityInr P Z h s fun _ => rfl).symm)

theorem recEqComapIdentity_3 (a b k x) : (symDistinctRecZMod P Z h s).T (recInProof_10 P Z h s (.inr a) (.inr b) k x fun _ => false) =
    (comapIdentity_2 P Z h s).T (split P Z h s (recInProof_10 P Z h s (.inr a) (.inr b) k x fun _ => false)) := by
  rw [recEqComapIdentity, comapIdentityIdentity_37, recEqIsLeft]
  exact Eq.trans (by simp) (congrArg _ (comapIdentityInr_2 P Z h s fun _ => rfl).symm)

theorem comapIdentityIdentity_28 (x) : (symDistinctRecZMod P Z h s).T x = (comapIdentity_2 P Z h s).T (split P Z h s x) := by
  by_cases h1 : (symDistinctRecZMod P Z h s).T x = 0
  · by_contra hNeInProof
    rcases recIdentity_5 P Z h s _ fun h2 => hNeInProof (h1.trans h2.symm) with ⟨a, b, k', k, y, e⟩ | ⟨a, b, k, y, e⟩
    · exact hNeInProof (injectiveInProof_25 P Z h s e ▸ recEqComapIdentity_5 P Z h s a b k' k y)
    · exact hNeInProof (injectiveInProof_25 P Z h s e ▸ recEqComapIdentity_3 P Z h s a b k y)
  · rcases recIdentity_2 P Z h s x h1 with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
    exacts [recEqComapIdentity_5 P Z h s a b k' k y, recEqComapIdentity_3 P Z h s a b k y]

theorem comapIdentityEqElim (a b k x y) : (comapIdentity_2 P Z h s).supportLeUniv (comapIdentity_18 P Z h s a b k x y) =
    (cutOutInWeightGt H K ⊞ Z).w a + ∑ l, H.wt l (x l) + ∑ v, (y v).elim 0 ((P.recZMod h h).wt v) := by
  have h0 : ∀ m, (cardEqAlgebraMap P h m).finsuppStrictBound = 0 := by rintro (_ | _) <;> rfl
  refine (inlIdentity_14 _ _ _ _ _).trans ?_
  rw [h0, add_zero, Fintype.sum_bool, ← recZModEqSum (cutOutInWeightGt H K ⊞ Z) h s a b k x]
  congr 1
  exact add_eq_left.2 (Fintype.sum_empty (ι := Empty) _)

theorem comapIdentityIdentity_32 (x) (hx : (symDistinctRecZMod P Z h s).T x ≠ 0) : (symDistinctRecZMod P Z h s).supportLeUniv x = (comapIdentity_2 P Z h s).supportLeUniv (split P Z h s x) := by
  refine (inlIdentity_6 _ _ _ _ _).trans ?_
  rcases recIdentity_2 P Z h s x hx with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
  · rw [recEqComapIdentity_2, comapIdentityEqElim]
    refine (recZModEqSum (P.symDistinct K ⊞ Z) h s _ _ _ _).trans ?_
    have := recZModEqSum P h h a b k' y
    simp only [kroneckerMapTraceEnd.supportLeUniv, add_zero] at this
    simp [H.hBlankEqZero, this]
  · rw [recEqComapIdentity, comapIdentityEqElim]
    refine (recZModEqSum (P.symDistinct K ⊞ Z) h s _ _ _ _).trans ?_
    simp

theorem zXConditionComapIdentity : (symDistinctRecZMod P Z h s).ZXCondition (comapIdentity_2 P Z h s) ∧ (comapIdentity_2 P Z h s).ZXCondition (symDistinctRecZMod P Z h s) :=
  pushInj (split P Z h s) (locComapIdentity P Z h s) (injectiveInProof_25 P Z h s) (comapIdentityIdentity_28 P Z h s)
    (fun x hx => by rcases recIdentity_5 P Z h s x hx with ⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ <;> exact ⟨_, e.symm⟩)
    (comapIdentityIdentity_32 P Z h s)

end subringInProof_5
end ArithmeticProofFramework.FlatRealization.BlankFlatTheory
