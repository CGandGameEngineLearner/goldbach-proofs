module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.ProductSubmodules
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.PolynomialBound2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.SSupBound2

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IteNeRightIffFlatTheory
open kroneckerMapTraceEnd SumFiberwiseProdNeZeroIffTheory
open Flat (Vleft)

theorem vleftBound_8 {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : Flat)
    {Γ I : Type} [Group Γ] [Fintype I] [DecidableEq I] [MulAction Γ I] [MulAction.IsPretransitive Γ I]
    (ρ : ∀ v, Γ →* Equiv.Perm (X v)) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0)
    (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) {wt : ∀ v, X v → ℝ} (hw : ∀ v g x, wt v (ρ v g x) = wt v x)
    (S : Finset V) (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) (hS' : ∀ v ∉ S, ∀ a, wt v a = 0)
    {u : V} (hu : u ∈ S) (c : ∀ v, X v → I) (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → EuclideanPlane) (q : V) :
    (polynomialGNonneg F.toTensorValuation y).sSupInProof_2 T wt + ((Vleft fun v : (insert q S : Finset V) => y v) - Vleft fun v : S => y v) *
      Real.log (Fintype.card I) ≤ (polynomialGNonneg F.toTensorValuation y).sSupInProof_2 (rationalInProof {u} q c T) fun v a => wt v a.1 := by
  have honeImpl {Y : V → Type} {J : Type} (R : (∀ v, Y v) → ℚ) (d : ∀ v, Y v → J) :
      ∀ x, R x ≠ 0 → ∀ v ∈ ({u} : Finset V), ∀ v' ∈ ({u} : Finset V), d v (x v) = d v' (x v') := by
    intro x _ v hvImpl v' hv'
    rw [mem_singleton.1 hvImpl, mem_singleton.1 hv']
  rw [← le_sub_iff_add_le]
  refine GNonnegMonoGNonnegData.sSupLeB _ h0 _ fun n τ hτ => ?_
  set b : V → ℝ := fun v => ∑ a, wt v a * τ v a
  have hres : IsRationalTensorRestriction (zMemRange (fun _ a => a) T n τ) (aevalEqRange T wt n b) := by
    refine prodBooleOneMul (fun v a => IteNeRightIffCondition a (τ v)) (fun _ a => a) (fun z hz => ?_) fun z hz => (valueNeZero_40 hz).1
    rw [unfoldGt, ite_eq_left hz, aevalEqRange, ite_eq_left fun v => (hz v).supportEqHeight (wt v)]
  have hCutEqMin := hres.lamNeZero hτ
  have : MulAction.IsPretransitive (Fin n → Γ) (Fin n → I) := ⟨fun ω ω' =>
    ⟨fun i => (MulAction.exists_smul_eq Γ (ω i) (ω' i)).choose,
      funext fun i => (MulAction.exists_smul_eq Γ (ω i) (ω' i)).choose_spec⟩⟩
  let ρ' (v : V) : (Fin n → Γ) →* Equiv.Perm (Fin n → X v) :=
    MonoidHom.mk' (fun g => Equiv.piCongrRight fun i => ρ v (g i)) fun g g' => by ext x i; simp
  let c' (v : V) (a : Fin n → X v) (i : Fin n) : I := c v (a i)
  have h1 := polynomialBound_4 F ρ' (aevalEqRange T wt n b) hCutEqMin (fun g x => by simp [aevalEqRange, tensorPower, ρ', hT, hw]) S
    (fun v hvImpl x a => ?_) hu c' (fun g x => funext fun i => hc (g i) (x i)) y q
  · have h2 := (polynomialGNonneg F.toTensorValuation y).addLeSSup_2 ((sumEqSingleMemUniv (singleton_nonempty u) (honeImpl T c) q).lamNeZero h0)
      (fun v a => wt v a.1)
      ((sumEqSingleMemUniv (c := c') (singleton_nonempty u) (honeImpl _ c') q).lamNeZero hCutEqMin)
      (fun v a => ∑ i, wt v (a.1 i) = b v) (fun _ a i => (a.1 i, a.2 i))
      (fun z hz => by
        rw [prodIteZeroFunextIffGt]
        simp only [rationalInProof, aevalEqRange, hz, implies_true, ite_true, c'])
      (fun z hz => (ite_ne_right_iff.1 (ite_ne_right_iff.1 hz).2).1) (w := ∑ v, b v)
      fun z hz => (sum_congr rfl fun v _ => (ite_ne_right_iff.1 (ite_ne_right_iff.1 hz).2).1 v).ge
    have h3 := F.finrankBound hres y
    have h4 : gNonneg wt τ = ∑ v, b v := rfl
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
    simp only [polynomialGNonnegEqPolynomial] at h2 ⊢
    linarith
  · have hwt (v' : V) : ∑ i, wt v' (Function.update x v a v' i) = ∑ i, wt v' (x v' i) := by
      by_cases h : v' = v
      · subst h
        simp only [hS' v' hvImpl]
      · rw [Function.update_of_ne h]
    have hAevalEqPow (i : Fin n) : T (fun v' => Function.update x v a v' i) = T fun v' => x v' i := by
      rw [← hS v hvImpl (fun v' => x v' i) (a i)]
      exact congrArg T (funext fun v' => Function.apply_update (fun v' (w : Fin n → X v') => w i) x v a v')
    simp only [aevalEqRange, tensorPower, hwt, hAevalEqPow]

variable (F : Flat) (a : kroneckerMapTraceEnd) {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V) (c : a.X v₀ → M)
  (q : Q → EuclideanPlane)

open Classical in
def inrInl_37 (D : Finset Q) (z : ∀ v, (a.recGt v₀ c q).X v) : ℚ :=
  if ∀ p ∈ D, z (.inr p) = c (z (.inl v₀)) then a.T fun v => z (.inl v) else 0

def disjSumInProof (S : Finset a.V) (D : Finset Q) : Finset (a.recGt v₀ c q).V := S.disjSum D

theorem inlIdentity_6 (z : ∀ v, (a.recGt v₀ c q).X v) : (a.recGt v₀ c q).supportLeUniv z = a.supportLeUniv fun v => z (.inl v) := by
  have : (a.recGt v₀ c q).supportLeUniv z = ∑ v : a.V ⊕ Q, (a.recGt v₀ c q).wt v (z v) + a.finsuppStrictBound := rfl
  rw [this, Fintype.sum_sum_type]
  exact congrArg (· + a.finsuppStrictBound) ((congrArg _ sum_const_zero).trans (add_zero _))

theorem inrInlIdentity_4 : inrInl_37 a v₀ c q univ = (a.recGt v₀ c q).T := by
  classical
  funext z
  exact if_congr ⟨fun h p => h p (mem_univ p), fun h p _ => h p⟩ rfl rfl

open Classical in
theorem inrInlEqInr_2 (D : Finset Q) (p : Q) (z : ∀ v, (a.recGt v₀ c q).X v) : inrInl_37 a v₀ c q (insert p D) z =
    if z (.inr p) = c (z (.inl v₀)) then inrInl_37 a v₀ c q D z else 0 :=
  (if_congr (forall_mem_insert ..) rfl rfl).trans (ite_and ..)

theorem disjSumEqInsert (S : Finset a.V) (D : Finset Q) (p : Q) :
    disjSumInProof a v₀ c q S (insert p D) = insert (.inr p) (disjSumInProof a v₀ c q S D) := by
  ext (v | v)
  · exact inl_mem_disjSum.trans ⟨fun h => mem_insert_of_mem (inl_mem_disjSum.2 h),
      fun h => (mem_insert.1 h).elim (fun h => nomatch h) inl_mem_disjSum.1⟩
  · exact inr_mem_disjSum.trans (mem_insert.trans <| Iff.symm <| mem_insert.trans <|
      or_congr Sum.inr_injective.eq_iff inr_mem_disjSum)

theorem vleftIdentity_7 (S : Finset a.V) :
    (Vleft fun v : disjSumInProof a v₀ c q S ∅ => (a.recGt v₀ c q).y v) = Vleft fun v : S => a.y v := by
  refine vleftIdentity_2 _ _ (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨v | v, hvImpl⟩, rfl⟩
    · exact ⟨⟨v, inl_mem_disjSum.1 hvImpl⟩, rfl⟩
    · exact absurd (inr_mem_disjSum.1 hvImpl) (notMem_empty v)
  · rintro _ ⟨v, rfl⟩
    exact ⟨⟨.inl v, inl_mem_disjSum.2 v.2⟩, rfl⟩

theorem vleftIdentity_10 (S : Finset a.V) :
    (Vleft fun v : disjSumInProof a v₀ c q S univ => (a.recGt v₀ c q).y v) = Vleft (Sum.elim (fun v : S => a.y v) q) := by
  refine vleftIdentity_2 _ _ (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨v | v, hvImpl⟩, rfl⟩
    · exact ⟨.inl ⟨v, inl_mem_disjSum.1 hvImpl⟩, rfl⟩
    · exact ⟨.inr v, rfl⟩
  · rintro _ ⟨v | v, rfl⟩
    · exact ⟨⟨.inl v, inl_mem_disjSum.2 v.2⟩, rfl⟩
    · exact ⟨⟨.inr v, inr_mem_disjSum.2 (mem_univ v)⟩, rfl⟩

theorem inrInl_38 (D : Finset Q) (m₀ : ∀ p ∉ D, M) :
    a.MatrixTranslateIsSymmPhaseCases ((a.recGt v₀ c q).evalIffShift (inrInl_37 a v₀ c q D)) := by
  classical
  refine MatrixTranslateIsSymmPhaseCases.eqvInProof_13 ⟨a.V ⊕ Q, Sum.elim a.y q, .inl, id, fun _ => rfl, fun _ => rfl,
    Sum.rec (fun v x x' => x' (.inl v) = x v) fun p _ x' => ∀ hp : p ∉ D, x' (.inr p) = m₀ p hp, ?_⟩
    (fun x x' hx' hA => ?_) (fun x x₁ x₂ h₁ h₂ hA₁ hA₂ => ?_) fun x hx => ?_
  · rintro (v | p) x₁ x₂ x₁' x₂' h h'
    · exact congrArg₂ Eq (h' _ rfl) (h _ rfl)
    · exact congrArg (fun m : M => ∀ hp : p ∉ D, m = m₀ p hp) (h' _ rfl)
  · obtain rfl : (fun v => x' (.inl v)) = x := funext fun v => hA (.inl v)
    exact ⟨(ite_eq_left (ite_ne_right_iff.1 hx').1).symm, (inlIdentity_6 a v₀ c q x').ge⟩
  · funext o
    rcases o with v | p
    · exact (hA₁ (.inl v)).trans (hA₂ (.inl v)).symm
    · by_cases hp : p ∈ D
      · exact ((ite_ne_right_iff.1 h₁).1 p hp).trans <| Eq.trans
          (congrArg c ((hA₁ (.inl v₀)).trans (hA₂ (.inl v₀)).symm)) ((ite_ne_right_iff.1 h₂).1 p hp).symm
      · exact (hA₁ (.inr p) hp).trans (hA₂ (.inr p) hp).symm
  · refine ⟨Sum.rec x fun p => if hp : p ∈ D then c (x v₀) else m₀ p hp,
      ite_ne_right_iff.2 ⟨fun p hp => dite_eq_left hp, hx⟩, ?_⟩
    rintro (v | p)
    · exact rfl
    · exact fun hp => dite_eq_right hp

theorem inrInlNeZero (h0 : a.T ≠ 0) (D : Finset Q) : inrInl_37 a v₀ c q D ≠ 0 :=
  let ⟨x, _⟩ := Function.ne_iff.1 h0
  MatrixTranslateIsSymmPhaseCases.lamNeZero (inrInl_38 a v₀ c q D fun _ _ => c (x v₀)) h0

theorem inrInlUniv : a.MatrixTranslateIsSymmPhaseCases (a.recGt v₀ c q) := by
  have := inrInl_38 a v₀ c q univ fun p hp => absurd (mem_univ p) hp
  rwa [inrInlIdentity_4] at this

theorem inrInl_54 : ((a.recGt v₀ c q).evalIffShift (inrInl_37 a v₀ c q ∅)).MatrixTranslateIsSymmPhaseCases a :=
  MatrixTranslateIsSymmPhaseCases.finiteRangeBddAbove (a := (a.recGt v₀ c q).evalIffShift (inrInl_37 a v₀ c q ∅)) Sum.inl (fun _ => rfl) (fun _ _ => True)
    (fun _ x => x) (fun _ _ => ite_eq_left (by simp)) (fun _ _ _ => trivial) fun z _ => (inlIdentity_6 a v₀ c q z).le

def inrInl_39 (D : Finset Q) : ℝ := ((a.recGt v₀ c q).evalIffShift (inrInl_37 a v₀ c q D)).zMod_7 F

theorem inrInlIdentity_3 (h0 : a.T ≠ 0) : inrInl_39 F a v₀ c q ∅ = a.zMod_7 F :=
  let ⟨x, _⟩ := Function.ne_iff.1 h0
  le_antisymm (MatrixTranslateIsSymmPhaseCases.zModBound F (inrInl_54 a v₀ c q) (inrInlNeZero a v₀ c q h0 ∅))
    (MatrixTranslateIsSymmPhaseCases.zModBound F (inrInl_38 a v₀ c q ∅ fun _ _ => c (x v₀)) h0)

theorem inrInlIdentity_2 : inrInl_39 F a v₀ c q univ = (a.recGt v₀ c q).zMod_7 F := by
  rw [inrInl_39, inrInlIdentity_4]
  rfl

variable (c : ∀ v, a.X v → M)

def famBox_2 : ∀ v, (a.recGt v₀ (c v₀) q).X v → M := Sum.rec c fun _ m => m

theorem inrInlBound_11 (h0 : a.T ≠ 0) (S : Finset a.V) (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) (D : Finset Q) (p : Q) : inrInl_39 F a v₀ (c v₀) q (insert p D) ≤ inrInl_39 F a v₀ (c v₀) q D +
      ((Vleft fun v : disjSumInProof a v₀ (c v₀) q S (insert p D) => (a.recGt v₀ (c v₀) q).y v) -
        Vleft fun v : disjSumInProof a v₀ (c v₀) q S D => (a.recGt v₀ (c v₀) q).y v) * Real.log (Fintype.card M) := by
  classical
  have hv₀ : Sum.inl v₀ ∈ disjSumInProof a v₀ (c v₀) q S D := inl_mem_disjSum.2 h₀
  have hlab (z) (hz : inrInl_37 a v₀ (c v₀) q D z ≠ 0) :
      ∀ u ∈ disjSumInProof a v₀ (c v₀) q S D, famBox_2 a v₀ q c u (z u) = c v₀ (z (.inl v₀)) := by
    rintro (u | u) hu
    · exact hc _ (ite_ne_right_iff.1 hz).2 u (inl_mem_disjSum.1 hu) v₀ h₀
    · exact (ite_ne_right_iff.1 hz).1 u (inr_mem_disjSum.1 hu)
  have h1 := sSupBound_6 F.toTensorValuation (inrInlNeZero a v₀ (c v₀) q h0 D) (a.recGt v₀ (c v₀) q).y (a.recGt v₀ (c v₀) q).wt
    _ ⟨_, hv₀⟩ (famBox_2 a v₀ q c) (fun z hz u hu v hvImpl => (hlab z hz u hu).trans (hlab z hz v hvImpl).symm) (.inr p)
  have h2 := (polynomialGNonneg F.toTensorValuation (a.recGt v₀ (c v₀) q).y).sSupBound_2
    (T := rationalInProof (disjSumInProof a v₀ (c v₀) q S D) (.inr p) (famBox_2 a v₀ q c) (inrInl_37 a v₀ (c v₀) q D))
    (fun v x => (x, famBox_2 a v₀ q c v x)) (fun z => ?_) (inrInlNeZero a v₀ (c v₀) q h0 (insert p D))
    (ws := (a.recGt v₀ (c v₀) q).wt) (wt := fun v x => (a.recGt v₀ (c v₀) q).wt v x.1) fun _ _ => le_rfl
  · rw [vleftIdentity, vleftIdentity, ← disjSumEqInsert] at h1
    exact (add_le_add_left (h2.trans h1) a.finsuppStrictBound).trans_eq (add_right_comm ..)
  · rw [inrInlEqInr_2]
    by_cases hz : inrInl_37 a v₀ (c v₀) q D z = 0
    · simp only [rationalInProof, hz, ite_self]
    · exact if_congr ⟨fun h u hu => (hlab z hz u hu).trans h.symm, fun h => (h _ hv₀).symm⟩ rfl rfl

theorem vleftBound_5 (h0 : a.T ≠ 0) (S : Finset a.V) (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) : (a.recGt v₀ (c v₀) q).zMod_7 F ≤ a.zMod_7 F +
      (Vleft (Sum.elim (fun v : S => a.y v) q) - Vleft fun v : S => a.y v) * Real.log (Fintype.card M) := by
  have key (D : Finset Q) : inrInl_39 F a v₀ (c v₀) q D ≤ a.zMod_7 F +
      ((Vleft fun v : disjSumInProof a v₀ (c v₀) q S D => (a.recGt v₀ (c v₀) q).y v) - Vleft fun v : S => a.y v) *
        Real.log (Fintype.card M) := by
    induction D using Finset.induction_on with
    | empty => rw [inrInlIdentity_3 F a v₀ _ q h0, vleftIdentity_7, sub_self, zero_mul, add_zero]
    | insert p D _ ih => linarith [inrInlBound_11 F a v₀ q c h0 S hc h₀ D p]
  simpa only [inrInlIdentity_2, vleftIdentity_10] using key univ

section
variable {Γ : Type} [Group Γ] [MulAction Γ M] [MulAction.IsPretransitive Γ M] (ρ : ∀ v, Γ →* Equiv.Perm (a.X v))
  (h0 : a.T ≠ 0) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x) (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x)
  (hc : ∀ g x, c v₀ (ρ v₀ g x) = g • c v₀ x)
include h0 hT hw hc

theorem inrInlBound_7 (D : Finset Q) {p : Q} (hp : p ∉ D) : inrInl_39 F a v₀ (c v₀) q D +
    ((Vleft fun v : disjSumInProof a v₀ (c v₀) q univ (insert p D) => (a.recGt v₀ (c v₀) q).y v) -
      Vleft fun v : disjSumInProof a v₀ (c v₀) q univ D => (a.recGt v₀ (c v₀) q).y v) * Real.log (Fintype.card M) ≤
    inrInl_39 F a v₀ (c v₀) q (insert p D) := by
  classical
  have hoff : ∀ v ∉ disjSumInProof a v₀ (c v₀) q univ D, ∃ p' ∉ D, v = .inr p' := by
    rintro (v | v) hvImpl
    · exact absurd (inl_mem_disjSum.2 (mem_univ v)) hvImpl
    · exact ⟨v, fun h => hvImpl (inr_mem_disjSum.2 h), rfl⟩
  have hD := inrInlNeZero a v₀ (c v₀) q h0 D
  let ρ' : ∀ v, Γ →* Equiv.Perm ((a.recGt v₀ (c v₀) q).X v) := Sum.rec ρ fun _ => MulAction.toPermHom Γ M
  have h1 := vleftBound_8 F ρ' hD (fun g z => ?_) (wt := (a.recGt v₀ (c v₀) q).wt)
    (Sum.rec hw fun _ _ _ => rfl) (disjSumInProof a v₀ (c v₀) q univ D) (fun v hvImpl z m => ?_) (fun v hvImpl m => ?_)
    (inl_mem_disjSum.2 (mem_univ v₀)) (famBox_2 a v₀ q c) hc (a.recGt v₀ (c v₀) q).y (.inr p)
  · have h2 := (polynomialGNonneg F.toTensorValuation (a.recGt v₀ (c v₀) q).y).sSupBound_2 (X := fun v => (a.recGt v₀ (c v₀) q).X v × M)
      (S := rationalInProof {.inl v₀} (.inr p) (famBox_2 a v₀ q c) (inrInl_37 a v₀ (c v₀) q D))
      (T := inrInl_37 a v₀ (c v₀) q (insert p D))
      (Sum.rec (fun _ x => x.1) fun p' x => if p' = p then x.2 else x.1) (fun z => ?_)
      ((sumEqSingleMemUniv (singleton_nonempty _) (fun x _ v hvImpl v' hv' => by
        rw [mem_singleton.1 hvImpl, mem_singleton.1 hv']) _).lamNeZero hD)
      (ws := fun v x => (a.recGt v₀ (c v₀) q).wt v x.1) (wt := (a.recGt v₀ (c v₀) q).wt)
      (Sum.rec (fun _ _ => le_rfl) fun _ _ => le_rfl)
    · rw [← disjSumEqInsert] at h1
      exact (add_right_comm ..).trans_le (add_le_add_left (h1.trans h2) a.finsuppStrictBound)
    · rw [inrInlEqInr_2]
      refine if_congr ?_ (if_congr (forall₂_congr fun p' hp' => Eq.congr_left ?_) rfl rfl) rfl
      · exact (forall_congr' fun u => imp_congr_left mem_singleton).trans <| forall_eq.trans <|
          eq_comm.trans (Eq.congr_left (ite_eq_left rfl).symm)
      · exact (ite_eq_right (ne_of_mem_of_not_mem hp' hp)).symm
  · refine if_congr (forall₂_congr fun p' _ => ?_) (hT g _) rfl
    exact (Eq.congr_right (hc g _)).trans (smul_left_cancel_iff g)
  · obtain ⟨p', hp', rfl⟩ := hoff v hvImpl
    refine if_congr (forall₂_congr fun p'' hp'' => Eq.congr ?_ ?_) (congrArg a.T (funext fun v => ?_)) rfl
    · exact Function.update_of_ne (Sum.inr_injective.ne (ne_of_mem_of_not_mem hp'' hp')) ..
    · exact congrArg _ (Function.update_of_ne Sum.inl_ne_inr ..)
    · exact Function.update_of_ne Sum.inl_ne_inr ..
  · obtain ⟨p', -, rfl⟩ := hoff v hvImpl
    rfl

theorem vleftBound_6 : a.zMod_7 F + (Vleft (Sum.elim a.y q) - Vleft a.y) * Real.log (Fintype.card M) ≤
    (a.recGt v₀ (c v₀) q).zMod_7 F := by
  have e₀ : (Vleft fun v : (univ : Finset a.V) => a.y v) = Vleft a.y :=
    vleftIdentity_2 _ _ (by ext; simp)
  have e₁ : Vleft (Sum.elim (fun v : (univ : Finset a.V) => a.y v) q) = Vleft (Sum.elim a.y q) :=
    vleftIdentity_2 _ _ (by ext; simp)
  have key (D : Finset Q) : a.zMod_7 F +
      ((Vleft fun v : disjSumInProof a v₀ (c v₀) q univ D => (a.recGt v₀ (c v₀) q).y v) - Vleft a.y) *
        Real.log (Fintype.card M) ≤ inrInl_39 F a v₀ (c v₀) q D := by
    induction D using Finset.induction_on with
    | empty => rw [inrInlIdentity_3 F a v₀ _ q h0, vleftIdentity_7, e₀, sub_self, zero_mul, add_zero]
    | insert p D hp ih => linarith [inrInlBound_7 F a v₀ q c ρ h0 hT hw hc D hp]
  simpa only [inrInlIdentity_2, vleftIdentity_10, e₁] using key univ
end

end ArithmeticProofFramework.FlatRealization.IteNeRightIffFlatTheory
