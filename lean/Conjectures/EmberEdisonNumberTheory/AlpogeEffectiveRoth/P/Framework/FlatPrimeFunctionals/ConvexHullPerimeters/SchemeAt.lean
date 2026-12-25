module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.PolynomialLeLog

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.UnusedSectionVarsConvexHullTheory
set_option linter.unusedSectionVars false
variable {B Z W Z' W' V P : Type} {X X' : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)] {G : ℝ}

theorem famProdIdentityLe (ψ : FamNodeData P B G) {S : FamImpl B Z' W' V X'} {T : FamImpl B Z W V X} (e : Z' ≃ Z) (k : W' → W)
    (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v)) (hS : S ≠ 0) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  let U : FamImpl B Z' W' V X := fun z w => T (fun b => e (z b)) fun b => k (w b)
  have hU : U ≠ 0 := fun h0 => hS (by
    funext z w x
    exact (h z w x).trans (congrFun (congrFun (congrFun h0 z) w) _))
  have hres : S.MeasureSubgroupEquivCondition U := ⟨fun v a c => if c = g v a then 1 else 0, fun z w x => by
    rw [prodIdentity_8 (fun _ _ => 1) g, prod_const_one, one_mul, h]⟩
  have hstepImpl : U.MatrixTranslateIsSymmPhaseCases T := ⟨fun _ => e.symm, fun _ _ => k, fun _ _ _ => 1, fun z w x => by
    rw [sum_eq_single fun b => e (z b)]
    · simp [U]
    · intro z' _ hz
      refine ite_eq_right fun hallImpl => hz (funext fun b => ?_)
      rw [← hallImpl b, e.apply_symm_apply]
    · simp⟩
  exact (ψ.res y hres hS).trans (ψ.step y hstepImpl hU)

variable (D : NodePosSigmaData B)

abbrev OptionCarrier : Type := {a : D.A // D.optionInProof a = none} ⊕ D.J

def elimNode : OptionCarrier D → B := Sum.elim (fun a => D.node a) D.nodeDist

abbrev IdealIndRenameBindData (V : Type) : Type := (V ⊕ D.A ⊕ D.J ⊕ D.J) ⊕ D.J

def hparImpl : OptionCarrier D → IdealIndRenameBindData D V := Sum.elim (fun a => .inl (.inr (.inl a))) .inr

variable (FrameCondition TrdegOverCondition : Type) (Dc : D.J → Type)

@[reducible] def setoidMembership_2 (X : V → Type) : IdealIndRenameBindData D V → Type :=
  setoidMembership (setoidMembership X (setoidMembership (fun _ => FrameCondition) (setoidMembership Dc fun _ => TrdegOverCondition))) fun j => FrameCondition × Dc j × TrdegOverCondition

def schemeAt (T : FamImpl B Z W V X) : FamImpl B (Z × FrameCondition) W (IdealIndRenameBindData D V) (setoidMembership_2 D FrameCondition TrdegOverCondition Dc X) := fun z w x =>
  open Classical in
  if (∀ a, D.optionInProof a = none → x (.inl (.inr (.inl a))) = (z (D.node a)).2) ∧
      ∀ j, x (.inr j) = ((z (D.nodeDist j)).2, x (.inl (.inr (.inr (.inl j)))), x (.inl (.inr (.inr (.inr j))))) then
    T (fun b => (z b).1) w fun v => x (.inl (.inl v)) else 0

def topIdentity : D.J ⊕ D.J → Bool → IdealIndRenameBindData D V
  | .inl j, false => .inl (.inr (.inr (.inl j)))
  | .inl j, true => .inr j
  | .inr j, false => .inr j
  | .inr j, true => .inl (.inr (.inr (.inr j)))

def elimInl_9 : V ⊕ OptionCarrier D → IdealIndRenameBindData D V := Sum.elim (fun v => .inl (.inl v)) (hparImpl D)

variable [Fintype FrameCondition] [Nonempty FrameCondition] [Fintype TrdegOverCondition] [Nonempty TrdegOverCondition] [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)]

instance instSetoidMembership (p : IdealIndRenameBindData D V) : Fintype (setoidMembership_2 D FrameCondition TrdegOverCondition Dc X p) :=
  inferInstanceAs (Fintype (setoidMembership (setoidMembership X (setoidMembership (fun _ => FrameCondition) (setoidMembership Dc fun _ => TrdegOverCondition))) (fun j => FrameCondition × Dc j × TrdegOverCondition) p))

open Classical in
def famSetoidMembership_2 (T : FamImpl B Z W V X) : FamImpl B ((Z × FrameCondition) × Unit) (W × Unit) (IdealIndRenameBindData D V) fun _ =>
    (∀ p, setoidMembership X (fun _ : OptionCarrier D => FrameCondition) p) × ∀ e, setoidMembership Dc (fun _ : D.J => TrdegOverCondition) e :=
  ((T.famSetoidMembership (elimNode D) fun _ => (univ : Finset FrameCondition)).push (elimInl_9 D)).kroneckerMapEqTrace
    (FamImpl.famInProof_6 B (logIdentity (topIdentity D) (setoidMembership Dc fun _ => TrdegOverCondition)))

def zXConditionY : ∀ p : IdealIndRenameBindData D V, (∀ p, setoidMembership X (fun _ : OptionCarrier D => FrameCondition) p) × (∀ e, setoidMembership Dc (fun _ : D.J => TrdegOverCondition) e) →
    setoidMembership_2 D FrameCondition TrdegOverCondition Dc X p
  | .inl (.inl v), c => c.1 (.inl v)
  | .inl (.inr (.inl a)), c => if h : D.optionInProof a = none then c.1 (.inr (.inl ⟨a, h⟩)) else Classical.arbitrary FrameCondition
  | .inl (.inr (.inr (.inl j))), c => c.2 (.inl j)
  | .inl (.inr (.inr (.inr j))), c => c.2 (.inr j)
  | .inr j, c => (c.1 (.inr (.inr j)), c.2 (.inl j), c.2 (.inr j))

theorem schemeAtIdentity (T : FamImpl B Z W V X) (z w x) : famSetoidMembership_2 D FrameCondition TrdegOverCondition Dc T z w x =
    schemeAt D FrameCondition TrdegOverCondition Dc T (fun b => (z b).1) (fun b => (w b).1) fun p => zXConditionY D FrameCondition TrdegOverCondition Dc p (x p) := by
  classical
  have hcap : ∀ a (h : D.optionInProof a = none), zXConditionY D FrameCondition TrdegOverCondition Dc (X := X) (.inl (.inr (.inl a))) (x _) =
      (x (elimInl_9 D (.inr (.inl ⟨a, h⟩)))).1 (.inr (.inl ⟨a, h⟩)) := fun a h => dite_eq_left h
  simp only [famSetoidMembership_2, FamImpl.kroneckerMapEqTrace, ArithmeticProofFramework.tensorKroneckerProduct, FamImpl.push, ArithmeticProofFramework.push, FamImpl.famSetoidMembership, FamImpl.famInProof_6, logIdentity, schemeAt, mem_univ,
    implies_true, true_and, mul_ite, mul_one, mul_zero, ← ite_and]
  refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨fun a ha => (hcap a ha).trans (h2 (.inl ⟨a, ha⟩)), fun j => ?_⟩,
    fun ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩ rfl rfl
  · exact Prod.ext (h2 (.inr j)) (Prod.ext (h1 (.inl j)).symm (h1 (.inr j)))
  · rintro (j | j)
    · exact (congrArg (·.2.1) (h2 j)).symm
    · exact congrArg (·.2.2) (h2 j)
  · rintro (⟨a, ha⟩ | j)
    · exact (hcap a ha).symm.trans (h1 a ha)
    · exact congrArg (·.1) (h2 j)

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem nodeNeZero_3 {A : Type} {T : FamImpl B Z W V X} (h0 : T ≠ 0) (node : A → B) :
    T.famSetoidMembership node (fun _ => (univ : Finset FrameCondition)) ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  let l : FrameCondition := Classical.arbitrary FrameCondition
  let x' : ∀ p, setoidMembership X (fun _ : A => FrameCondition) p := fun p => match p with
    | .inl v => x v
    | .inr _ => l
  intro h
  have := congrFun (congrFun (congrFun h fun b => (z b, l)) w) x'
  simp only [FamImpl.famSetoidMembership, mem_univ, implies_true, x', and_self, ite_true] at this
  exact hx this

theorem pushNeZero_3 {V' : Type} [Fintype V'] [DecidableEq V'] {T : FamImpl B Z W V X} (h0 : T ≠ 0) (f : V → V') :
    T.push f ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact fun h => pushNeZero hw f (congrFun (congrFun h z) w)

theorem famNeZero_2 {T : FamImpl B Z W V X} (h0 : T ≠ 0) {S : (∀ v, X' v) → ℚ} (hS : S ≠ 0) :
    T.kroneckerMapEqTrace (FamImpl.famInProof_6 B S) ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact fun h => valueNeZero_9 hw hS (congrFun (congrFun h fun b => (z b, ())) fun b => (w b, ()))

theorem setoidMembershipGt : ∀ e, Nonempty (setoidMembership Dc (fun _ : D.J => TrdegOverCondition) e)
  | .inl j => inferInstanceAs (Nonempty (Dc j))
  | .inr _ => inferInstanceAs (Nonempty TrdegOverCondition)

open Classical in
theorem logIdentityTopIdentity : logIdentity (topIdentity D (V := V)) (setoidMembership Dc fun _ => TrdegOverCondition) ≠ 0 := fun h => by
  have := setoidMembershipGt D TrdegOverCondition Dc
  simpa [logIdentity] using congrFun h fun _ _ => Classical.arbitrary _

theorem frameConditionNeZero {T : FamImpl B Z W V X} (h0 : T ≠ 0) : famSetoidMembership_2 D FrameCondition TrdegOverCondition Dc T ≠ 0 := by
  classical
  exact famNeZero_2 (pushNeZero_3 (nodeNeZero_3 FrameCondition h0 _) _) (logIdentityTopIdentity D TrdegOverCondition Dc)

theorem schemeAtNeZero {T : FamImpl B Z W V X} (h0 : T ≠ 0) : schemeAt D FrameCondition TrdegOverCondition Dc T ≠ 0 := fun h =>
  frameConditionNeZero D FrameCondition TrdegOverCondition Dc h0 (by
    funext z w x
    rw [schemeAtIdentity, h]
    rfl)

theorem inlLeSchemeAt (hG : 0 < G) (ψ : FamNodeData P B G) {F : TensorValuation P} (hF : ψ.StrictDerivationCondition F id id) {T : FamImpl B Z W V X}
    (h0 : T ≠ 0) (π : IdealIndRenameBindData D V → P) :
    ψ.val T (fun v => π (.inl (.inl v))) +
      (∑ b, ψ.I b fun h : {h // elimNode D h = b} => π (hparImpl D h)) * Real.log (Fintype.card FrameCondition) +
      ∑ j, (F.d (π (.inl (.inr (.inr (.inl j))))) (π (.inr j)) * Real.log (Fintype.card (Dc j)) +
        F.d (π (.inr j)) (π (.inl (.inr (.inr (.inr j))))) * Real.log (Fintype.card TrdegOverCondition)) ≤
      ψ.val (schemeAt D FrameCondition TrdegOverCondition Dc T) π := by
  classical
  have := setoidMembershipGt D TrdegOverCondition Dc
  refine le_trans (le_of_eq ?_) (famProdIdentityLe ψ (Equiv.prodUnique _ Unit) Prod.fst (zXConditionY D FrameCondition TrdegOverCondition Dc)
    (schemeAtIdentity D FrameCondition TrdegOverCondition Dc T) (frameConditionNeZero D FrameCondition TrdegOverCondition Dc h0) π)
  have hw : FamImpl.famInProof_6 B (logIdentity (topIdentity D (V := V)) (setoidMembership Dc fun _ => TrdegOverCondition)) ≠ 0 := fun h =>
    logIdentityTopIdentity D TrdegOverCondition Dc (congrFun (congrFun h fun _ => ()) fun _ => ())
  have hπ : π ∘ elimInl_9 D = Sum.elim (fun v => π (.inl (.inl v))) fun h => π (hparImpl D h) := by
    funext p
    cases p <;> rfl
  have hF' := hF (logIdentity (topIdentity D (V := V)) (setoidMembership Dc fun _ => TrdegOverCondition)) π
  rw [Function.id_comp, F.logIdentity, Fintype.sum_sum_type, ← sum_add_distrib] at hF'
  rw [famSetoidMembership_2, ψ.mul π (pushNeZero_3 (nodeNeZero_3 FrameCondition h0 _) _) hw, ψ.push _ _ (nodeNeZero_3 FrameCondition h0 _), hπ,
    ψ.nodeIdentity hG h0 _ _ _ _ fun _ => univ_nonempty, hF', sum_mul]
  rfl

end ArithmeticProofFramework.FlatRealization.UnusedSectionVarsConvexHullTheory
