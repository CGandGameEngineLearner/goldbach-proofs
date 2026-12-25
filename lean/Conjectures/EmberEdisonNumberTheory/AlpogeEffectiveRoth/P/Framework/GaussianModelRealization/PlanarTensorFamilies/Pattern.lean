module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.ProdOrderEmb
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.FamBox

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IteNeRightIffFlatTheory
open kroneckerMapTraceEnd
open Flat (Vleft)
variable (F : Flat) (a : kroneckerMapTraceEnd) {M : Type} (v₀ : a.V) (c : a.X v₀ → M)

open Classical in
theorem iteNeRightIffNe {a : kroneckerMapTraceEnd} {v₀ : a.V} {c : a.X v₀ → M} {n : ℕ} {k : M → ℕ} {z : ∀ v, Fin n → a.X v}
    (hz : (lab a v₀ c n k).T z ≠ 0) : logLeFinrank c (z v₀) = k ∧ tensorPower n a.T z ≠ 0 := ite_ne_right_iff.1 hz

theorem lab_3 (n : ℕ) (k : M → ℕ) : (lab a v₀ c n k).MatrixTranslateIsSymmPhaseCases (pow a n) := by
  refine MatrixTranslateIsSymmPhaseCases.finiteRangeBddAbove (a := lab a v₀ c n k) (b := pow a n) id (fun _ => rfl)
    (fun v x => ∀ h : v = v₀, logLeFinrank c (h ▸ x) = k) (fun _ x => x) (fun z hz => ite_eq_left (hz v₀ rfl))
    (fun z hz v h => ?_) fun _ _ => le_rfl
  cases h
  exact (iteNeRightIffNe hz).1

theorem labLeZMod (ha : a.T ≠ 0) {n : ℕ} {k : M → ℕ} (h : (lab a v₀ c n k).T ≠ 0) :
    (lab a v₀ c n k).zMod_7 F ≤ n * a.zMod_7 F :=
  (MatrixTranslateIsSymmPhaseCases.zModBound F (lab_3 a v₀ c n k) h).trans_eq (mulIdentity_327 F ha n)

theorem addIdentity_138 (g : a.X v₀ → ℝ) (x : ∀ v, a.X v) : (a.recInProof_3 v₀ g).supportLeUniv x = a.supportLeUniv x + g (x v₀) := by
  have : (a.recInProof_3 v₀ g).supportLeUniv x = ∑ v, (a.wt v (x v) + if h : v = v₀ then g (h ▸ x v) else 0) + a.finsuppStrictBound := rfl
  rw [this, sum_add_distrib, sum_dite_eq', ite_eq_left (mem_univ _), supportLeUniv, add_right_comm]

variable [Fintype M]

theorem labIdentity_16 (g : M → ℝ) {n : ℕ} {k : M → ℕ} (h : (lab a v₀ c n k).T ≠ 0) :
    (lab (a.recInProof_3 v₀ fun x => g (c x)) v₀ c n k).zMod_7 F = (lab a v₀ c n k).zMod_7 F + ∑ m, k m * g m := by
  classical
  have coeffInProof_52 (z : ∀ v, Fin n → a.X v) (hz : (lab a v₀ c n k).T z ≠ 0) :
      (pow (a.recInProof_3 v₀ fun x => g (c x)) n).supportLeUniv z = (pow a n).supportLeUniv z + ∑ m, k m * g m := by
    refine (sumIdentity_138 ..).trans <| (sum_congr rfl fun i _ => addIdentity_138 a v₀ _ _).trans ?_
    rw [sum_add_distrib, sumIdentity_138, sumIdentity_28 c (z v₀) g, (iteNeRightIffNe hz).1]
    exact congrArg₂ (· + ·) rfl (sum_congr rfl fun _ _ => mul_comm ..)
  have h1 : (lab (a.recInProof_3 v₀ fun x => g (c x)) v₀ c n k).MatrixTranslateIsSymmPhaseCases ((lab a v₀ c n k).up (∑ m, k m * g m)) :=
    MatrixTranslateIsSymmPhaseCases.finiteRangeBddAbove (a := lab (a.recInProof_3 v₀ fun x => g (c x)) v₀ c n k) id (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun _ _ => rfl) (fun _ _ _ => trivial) fun z hz => ((coeffInProof_52 z hz).trans (add_assoc ..)).le
  have h2 : ((lab a v₀ c n k).up (∑ m, k m * g m)).MatrixTranslateIsSymmPhaseCases (lab (a.recInProof_3 v₀ fun x => g (c x)) v₀ c n k) :=
    MatrixTranslateIsSymmPhaseCases.finiteRangeBddAbove (b := lab (a.recInProof_3 v₀ fun x => g (c x)) v₀ c n k) id (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun _ _ => rfl) (fun _ _ _ => trivial) fun z hz => ((coeffInProof_52 z hz).trans (add_assoc ..)).ge
  exact (le_antisymm (MatrixTranslateIsSymmPhaseCases.zModBound F h1 h) (MatrixTranslateIsSymmPhaseCases.zModBound F h2 h)).trans (add_assoc ..).symm

variable (Y : M → kroneckerMapTraceEnd)

theorem inlIdentity_14 (z : ∀ v, (a.recInl_2 v₀ c Y).X v) : (a.recInl_2 v₀ c Y).supportLeUniv z = a.supportLeUniv (fun v => z (.inl v)) +
    ((Y (c (z (.inl v₀)))).finsuppStrictBound + ∑ p : Σ m, (Y m).V, (z (.inr p)).elim 0 ((Y p.1).wt p.2)) := by
  have : (a.recInl_2 v₀ c Y).supportLeUniv z = ∑ v : a.V ⊕ Σ m, (Y m).V, (a.recInl_2 v₀ c Y).wt v (z v) + a.finsuppStrictBound := rfl
  rw [this, Fintype.sum_sum_type, add_right_comm, ← add_assoc]
  exact congrArg (· + _) (addIdentity_138 a v₀ (fun x => (Y (c x)).finsuppStrictBound) fun v => z (.inl v))

variable {a v₀ c Y} {n : ℕ} {k : M → ℕ} {z : ∀ v, Fin n → (a.recInl_2 v₀ c Y).X v}

theorem pattern (hz : (lab (a.recInl_2 v₀ c Y) (.inl v₀) c n k).T z ≠ 0) :
    (∀ m, #(ringHomBound (fun i => c (z (.inl v₀) i)) m) = k m) ∧
      ∀ (p : Σ m, (Y m).V) i, z (.inr p) i ≠ none ↔ i ∈ ringHomBound (fun i => c (z (.inl v₀) i)) p.1 := by
  obtain ⟨h1, h2⟩ := iteNeRightIffNe hz
  refine ⟨congrFun h1, fun p i => ?_⟩
  rw [iffOrderEmbOfFin]
  exact iffIteNeRightIffExistsNeZeroOfSumNe (right_ne_zero_of_mul (prod_ne_zero_iff.1 h2 i (mem_univ i))) p

variable (h : ∀ m, #(ringHomBound (fun i => c (z (.inl v₀) i)) m) = k m)
  {ξ : ∀ p : Σ m, (Y m).V, Fin (k p.1) → (Y p.1).X p.2}
  (hc : ∀ p, OrderEmbOfFinCondition (ringHomBound (fun i => c (z (.inl v₀) i)) p.1) (h p.1) (z (.inr p)) (ξ p))
include hc

theorem labIdentity_14 : (lab (a.recInl_2 v₀ c Y) (.inl v₀) c n k).T z =
    (lab a v₀ c n k).T (fun v => z (.inl v)) * (productSubmodules fun m => pow (Y m) (k m)).T ξ := by
  refine (ite_eq_left (funext h)).trans (prod_mul_distrib.trans (congrArg₂ (· * ·) ?_ (productSubmodulesProdFiberwise Y h hc)))
  exact (ite_eq_left (funext h)).symm

theorem labIdentity_23 : (lab (a.recInl_2 v₀ c Y) (.inl v₀) c n k).supportLeUniv z =
    (lab a v₀ c n k).supportLeUniv (fun v => z (.inl v)) + (productSubmodules fun m => pow (Y m) (k m)).supportLeUniv ξ := by
  refine (sumIdentity_138 (a.recInl_2 v₀ c Y) n z).trans <| (sum_congr rfl fun i _ => inlIdentity_14 a v₀ c Y _).trans ?_
  exact sum_add_distrib.trans (congrArg₂ (· + ·) (sumIdentity_138 a n _).symm (elimEqProductSubmodules Y h hc))

omit hc
variable (a v₀ c Y n k)

theorem labGt_6 :
    ((lab a v₀ c n k).mul (productSubmodules fun m => pow (Y m) (k m))).MatrixTranslateIsSymmPhaseCases (lab (a.recInl_2 v₀ c Y) (.inl v₀) c n k) := by
  classical
  have key {z : ∀ v, Fin n → (a.recInl_2 v₀ c Y).X v} (hz : (lab (a.recInl_2 v₀ c Y) (.inl v₀) c n k).T z ≠ 0)
      {p : Σ m, (Y m).V} {ξ} (hξ : ∃ P h, OrderEmbOfFinCondition P h (z (.inr p)) ξ) :
      OrderEmbOfFinCondition (ringHomBound (fun i => c (z (.inl v₀) i)) p.1) ((pattern hz).1 p.1) (z (.inr p)) ξ := by
    obtain ⟨P, h, hP⟩ := hξ
    obtain rfl : P = ringHomBound (fun i => c (z (.inl v₀) i)) p.1 :=
      Finset.ext fun i => (hP.iffSomeNeNone i).symm.trans ((pattern hz).2 p i)
    exact hP
  refine MatrixTranslateIsSymmPhaseCases.eqvInProof_13 ⟨(a.recInl_2 v₀ c Y).V, (a.recInl_2 v₀ c Y).y, id, id, fun _ => rfl, fun _ => rfl,
    Sum.rec (fun v x z => z (.inl v) = x (.inl v)) fun p x z => ∃ P h, OrderEmbOfFinCondition P h (z (.inr p)) (x (.inr p)), ?_⟩
    (fun x z hz hA => ?_) (fun x z z' hz hz' hA hA' => ?_) fun x hx => ?_
  · rintro (v | p) x₁ x₂ z₁ z₂ h h'
    · exact congrArg₂ Eq (h' _ rfl) (h _ rfl)
    · exact congrArg₂ (fun η ξ => ∃ P h, OrderEmbOfFinCondition P h η ξ) (h' (.inr p) rfl) (h (.inr p) rfl)
  · have hx : (fun v => x (.inl v)) = fun v => z (.inl v) := funext fun v => (hA (.inl v)).symm
    have hc := fun p => key hz (hA (.inr p))
    exact ⟨((labIdentity_14 _ hc).trans (congrArg (· * _) (congrArg _ hx.symm))).symm,
      ((labIdentity_23 _ hc).trans <| Eq.symm <| (inlIdentity_4 ..).trans (congrArg (· + _) (congrArg _ hx))).ge⟩
  · funext o
    rcases o with v | p
    · exact (hA (.inl v)).trans (hA' (.inl v)).symm
    · have h1 := key hz (hA (.inr p))
      have h2 := key hz' (hA' (.inr p))
      have e : z (.inl v₀) = z' (.inl v₀) := (hA (.inl v₀)).trans (hA' (.inl v₀)).symm
      simp only [e] at h1
      exact h1.hcEq_2 h2
  · have h : ∀ m, #(ringHomBound (fun i => c (x (.inl v₀) i)) m) = k m :=
      congrFun (iteNeRightIffNe (left_ne_zero_of_mul hx)).1
    choose η hη using fun p : Σ m, (Y m).V => existsExtendOrderEmbOfFin (h p.1) (x (.inr p))
    let z : ∀ v, Fin n → (a.recInl_2 v₀ c Y).X v := Sum.rec (fun v => x (.inl v)) η
    refine ⟨z, (labIdentity_14 (z := z) h hη).trans_ne hx, ?_⟩
    rintro (v | p)
    · exact rfl
    · exact ⟨_, _, hη p⟩

open Classical in
def recGt_6 : kroneckerMapTraceEnd := a.recGt v₀ c fun p : Σ m, (Y m).V => (Y p.1).y p.2

variable {a v₀ c Y n k} in
theorem inrEqInl_3 {x : ∀ v, Fin n → (recGt_6 a v₀ c Y).X v}
    (hx : (lab (recGt_6 a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (p : Σ m, (Y m).V) :
    x (.inr p) = fun i => c (x (.inl v₀) i) := by
  classical
  exact funext fun i => (ite_ne_right_iff.1 (prod_ne_zero_iff.1 (iteNeRightIffNe hx).2 i (mem_univ i))).1 p

variable {a v₀ c Y n k} in
theorem labIdentity_17 {x : ∀ v, Fin n → (recGt_6 a v₀ c Y).X v}
    (hx : ∀ p, x (.inr p) = fun i => c (x (.inl v₀) i)) :
    (lab (recGt_6 a v₀ c Y) (.inl v₀) c n k).T x = (lab a v₀ c n k).T fun v => x (.inl v) := by
  have h : tensorPower n (recGt_6 a v₀ c Y).T x = tensorPower n a.T fun v => x (.inl v) :=
    prod_congr rfl fun i _ => ite_eq_left fun p => congrFun (hx p) i
  dsimp only
  rw [h]
  rfl

theorem labIdentity_15 (x : ∀ v, Fin n → (recGt_6 a v₀ c Y).X v) :
    (lab (recGt_6 a v₀ c Y) (.inl v₀) c n k).supportLeUniv x = (lab a v₀ c n k).supportLeUniv fun v => x (.inl v) := by
  classical
  exact (sumIdentity_138 _ n x).trans ((sum_congr rfl fun i _ => inlIdentity_6 ..).trans (sumIdentity_138 a n _).symm)

theorem labGt_7 : (lab (a.recInl_2 v₀ c Y) (.inl v₀) c n k).MatrixTranslateIsSymmPhaseCases
    ((lab (recGt_6 a v₀ c Y) (.inl v₀) c n k).mul (productSubmodules fun m => pow (Y m) (k m))) := by
  have key {z : ∀ v, Fin n → (a.recInl_2 v₀ c Y).X v} {x : ∀ v, Fin n → (recGt_6 a v₀ c Y).X v}
      (hx : (lab (recGt_6 a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (e : x (.inl v₀) = z (.inl v₀))
      {p : Σ m, (Y m).V} {ξ : Fin (k p.1) → (Y p.1).X p.2} (hξ : ∃ h, OrderEmbOfFinCondition (ringHomBound (x (.inr p)) p.1) h (z (.inr p)) ξ) :
      ∃ h, OrderEmbOfFinCondition (ringHomBound (fun i => c (z (.inl v₀) i)) p.1) h (z (.inr p)) ξ := by
    rwa [inrEqInl_3 hx, e] at hξ
  refine MatrixTranslateIsSymmPhaseCases.eqvInProof_13 ⟨(a.recInl_2 v₀ c Y).V, (a.recInl_2 v₀ c Y).y, id, Sum.elim id .inr, fun _ => rfl,
    Sum.rec (Sum.rec (fun _ => rfl) fun _ => rfl) fun _ => rfl,
    Sum.rec (fun v z x => x (.inl (.inl v)) = z (.inl v))
      fun p z x => ∃ h, OrderEmbOfFinCondition (ringHomBound (x (.inl (.inr p))) p.1) h (z (.inr p)) (x (.inr p)), ?_⟩
    (fun z x hx hA => ?_) (fun z x x' hx hx' hA hA' => ?_) fun z hz => ?_
  · rintro (v | p) z₁ z₂ x₁ x₂ h h'
    · exact congrArg₂ Eq (h' (.inl (.inl v)) rfl) (h _ rfl)
    · exact (congrArg₂ (fun η ξ => ∃ h, OrderEmbOfFinCondition (ringHomBound (x₁ (.inl (.inr p))) p.1) h η ξ) (h (.inr p) rfl)
        (h' (.inr p) rfl)).trans
        (congrArg (fun μ => ∃ h, OrderEmbOfFinCondition (ringHomBound μ p.1) h (z₂ (.inr p)) (x₂ (.inr p))) (h' (.inl (.inr p)) rfl))
  · have h0 := left_ne_zero_of_mul hx
    have e : (fun v => x (.inl (.inl v))) = fun v => z (.inl v) := funext fun v => hA (.inl v)
    have h : ∀ m, #(ringHomBound (fun i => c (z (.inl v₀) i)) m) = k m :=
      congrFun ((congrArg (logLeFinrank c) (hA (.inl v₀))).symm.trans (iteNeRightIffNe h0).1)
    have hc := fun p => (key h0 (hA (.inl v₀)) (hA (.inr p))).2
    exact ⟨(labIdentity_14 h hc).trans <| congrArg (· * _) <| Eq.symm <|
        (labIdentity_17 (inrEqInl_3 h0)).trans (congrArg _ e),
      ((labIdentity_23 h hc).trans <| Eq.symm <| (inlIdentity_4 ..).trans <| congrArg (· + _) <|
        (labIdentity_15 ..).trans (congrArg _ e)).le⟩
  · have e (v : a.V) : x (.inl (.inl v)) = x' (.inl (.inl v)) := (hA (.inl v)).trans (hA' (.inl v)).symm
    funext o
    rcases o with (v | p) | p
    · exact e v
    · exact (inrEqInl_3 (left_ne_zero_of_mul hx) p).trans <| Eq.trans
        (congrArg (fun w i => c (w i)) (e v₀)) (inrEqInl_3 (left_ne_zero_of_mul hx') p).symm
    · exact (key (left_ne_zero_of_mul hx) (hA (.inl v₀)) (hA (.inr p))).2.someInjectiveHcEq
        (key (left_ne_zero_of_mul hx') (hA' (.inl v₀)) (hA' (.inr p))).2
  · obtain ⟨h, hp⟩ := pattern hz
    choose ξ hξ using fun p : Σ m, (Y m).V => existsNeNoneIffExistsOrderEmbOfFin (h p.1) (hp p)
    let x : ∀ v, Fin n → (recGt_6 a v₀ c Y).X v := Sum.rec (fun v => z (.inl v)) fun _ i => c (z (.inl v₀) i)
    refine ⟨Sum.rec x ξ, fun h0 => hz ((labIdentity_14 h hξ).trans (Eq.trans ?_ h0)), ?_⟩
    · exact congrArg (· * _) (labIdentity_17 (x := x) fun _ => rfl).symm
    · rintro (v | p)
      · exact rfl
      · exact ⟨_, hξ p⟩

variable {a Y} (ha : a.T ≠ 0) (hY : ∀ m, (Y m).T ≠ 0)
include hY

theorem productSubmodulesNeZero_2 : (productSubmodules fun m => pow (Y m) (k m)).T ≠ 0 := productSubmodulesNeZero fun m => valueNeZero_8 (hY m) _

theorem productSubmodulesEqZMod : (productSubmodules fun m => pow (Y m) (k m)).zMod_7 F = ∑ m, k m * (Y m).zMod_7 F :=
  (productSubmodulesEqSum_2 F _ fun m => valueNeZero_8 (hY m) _).trans (sum_congr rfl fun m _ => mulIdentity_327 F (hY m) _)

include ha

theorem valueNeZero_149 : (a.recInl_2 v₀ c Y).T ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  choose ξ hξ using fun m => Function.ne_iff.1 (hY m)
  refine Function.ne_iff.2 ⟨Sum.rec x fun p => if p.1 = c (x v₀) then some (ξ p.1 p.2) else none,
    _root_.mul_ne_zero hx ?_⟩
  exact (arithmeticActionIdentity_21 (fun _ _ h => ite_eq_right h) fun _ => ite_eq_left rfl).trans_ne (hξ _)

theorem zModBound_14 : (a.recInProof_3 v₀ fun x => (Y (c x)).zMod_7 F).zMod_7 F ≤ (a.recInl_2 v₀ c Y).zMod_7 F := by
  refine sBound_14 F (a := a.recInProof_3 v₀ fun x => (Y (c x)).zMod_7 F) ha v₀ c fun n k h => ?_
  have h0 := valueNeZero_20 (a := lab a v₀ c n k) h (productSubmodulesNeZero_2 k hY)
  have hs := labGt_6 a v₀ c Y n k
  have h1 := (MatrixTranslateIsSymmPhaseCases.zModBound F hs h0).trans (labLeZMod F _ _ _ (valueNeZero_149 v₀ c ha hY) (MatrixTranslateIsSymmPhaseCases.lamNeZero hs h0))
  rw [submatrixIdentity_7 F (a := lab a v₀ c n k) h (productSubmodulesNeZero_2 k hY), productSubmodulesEqZMod F k hY] at h1
  exact (labIdentity_16 F a v₀ c (fun m => (Y m).zMod_7 F) h).trans_le h1

theorem zModLeRecGt :
    (a.recInl_2 v₀ c Y).zMod_7 F ≤ ((recGt_6 a v₀ c Y).recInProof_3 (.inl v₀) fun x => (Y (c x)).zMod_7 F).zMod_7 F := by
  have hB : (recGt_6 a v₀ c Y).T ≠ 0 := by
    classical
    exact MatrixTranslateIsSymmPhaseCases.lamNeZero (inrInlUniv ..) ha
  refine sBound_14 F (valueNeZero_149 v₀ c ha hY) (.inl v₀) c fun n k h => ?_
  have hs := labGt_7 a v₀ c Y n k
  have h0 : (lab (recGt_6 a v₀ c Y) (.inl v₀) c n k).T ≠ 0 := fun h0 =>
    MatrixTranslateIsSymmPhaseCases.lamNeZero hs h (funext fun x => mul_eq_zero_of_left (congrFun h0 _) _)
  have h1 := MatrixTranslateIsSymmPhaseCases.zModBound F hs h
  rw [submatrixIdentity_7 F h0 (productSubmodulesNeZero_2 k hY), productSubmodulesEqZMod F k hY] at h1
  exact (h1.trans_eq (labIdentity_16 F _ _ _ (fun m => (Y m).zMod_7 F) h0).symm).trans
    (labLeZMod F ((recGt_6 a v₀ c Y).recInProof_3 (.inl v₀) fun x => (Y (c x)).zMod_7 F) (.inl v₀) c hB h0)

omit ha hY in
theorem recGtInl {Q : Type} [Fintype Q] [DecidableEq Q] (q : Q → EuclideanPlane) (g : a.X v₀ → ℝ) :
    ((a.recGt v₀ c q).recInProof_3 (.inl v₀) g).MatrixTranslateIsSymmPhaseCases ((a.recInProof_3 v₀ g).recGt v₀ c q) :=
  MatrixTranslateIsSymmPhaseCases.finiteRangeBddAbove (a := (a.recGt v₀ c q).recInProof_3 (.inl v₀) g) (b := (a.recInProof_3 v₀ g).recGt v₀ c q) id (fun _ => rfl)
    (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ => trivial) fun z _ =>
    ((addIdentity_138 ..).trans <| Eq.symm <| (inlIdentity_6 (a.recInProof_3 v₀ g) v₀ c q z).trans <| (addIdentity_138 ..).trans <|
      congrArg (· + _) (inlIdentity_6 a v₀ c q z).symm).le

end ArithmeticProofFramework.FlatRealization.IteNeRightIffFlatTheory
