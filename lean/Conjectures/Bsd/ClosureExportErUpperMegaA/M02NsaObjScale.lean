import Conjectures.Bsd.ClosureExportErUpperMegaA.M01NsaBase

/-!
Transparent NSA objects, hyperreal ordered field, Growth relations, Scale,
coefficient subfields, and ScaleSeq constants (gS, pin, brisk, mist, QS, Q).
Adapted from OAI/NumberTheory/RankCircuits/{NSA,Trop/Defs,ScaleSeq,VF/Config}.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ErUpperMegaA.Growth

variable {K : Type*} [Field K] [LinearOrder K]

def Grow (g x y : K) : Prop := ∃ n : ℕ, |x| ≤ max 2 |g| ^ n * |y|
def Much (g x y : K) : Prop := ¬ Grow g y x
def AlmostLE (g x y : K) : Prop := Much g (max (x - y) 0) 1
def AlmostEq (g x y : K) : Prop := Much g (x - y) 1

def Grow2 (x y : K) : Prop := Grow 2 x y
def Much2 (x y : K) : Prop := Much 2 x y

end Conjectures.Bsd.ErUpperMegaA.Growth

namespace Conjectures.Bsd.ErUpperMegaA.NSA

universe u v w

open Filter Classical ShelfModel Growth

abbrev Obj.{i} := GermKit.U (Type i)
abbrev Obj.El (I : Obj.{u}) : Type u := GermKit.Carrier I
instance : CoeSort Obj.{u} (Type u) := ⟨Obj.El⟩

abbrev fixed (α : Type u) : Obj.{u} := GermKit.U.standard α
abbrev Hy (α : Type u) := (fixed α).El

def std {α : Type u} (x : α) : Hy α := GermKit.U.standard x
def germ (j : Stage) {α : Type u} (x : Sample → α) : Hy α :=
  (GermKit.imageEquiv α).symm (GermKit.g j x)

def hyEquivG (α : Type u) : Hy α ≃ GermKit.G α := GermKit.imageEquiv α

def hyVal {α : Type u} (x : Hy α) : Germ full α := (hyEquivG α x).1

lemma hyVal_injective {α : Type u} : Function.Injective (@hyVal α) :=
  fun _ _ h => (hyEquivG α).injective (Subtype.ext h)

def hyLift1 {α : Type u} {β : Type v} (f : α → β) (x : Hy α) : Hy β :=
  (hyEquivG β).symm (GermKit.G.map f (hyEquivG α x))

def hyLift2 {α : Type u} {β : Type v} {γ : Type w} (f : α → β → γ) (x : Hy α) (y : Hy β) : Hy γ :=
  (hyEquivG γ).symm (GermKit.G.map₂ f (hyEquivG α x) (hyEquivG β y))

lemma hyVal_lift1 {α : Type u} {β : Type v} (f : α → β) (x : Hy α) :
    hyVal (hyLift1 f x) = Germ.map f (hyVal x) := by
  change ((hyEquivG β) ((hyEquivG β).symm (GermKit.G.map f (hyEquivG α x)))).1 = _
  rw [(hyEquivG β).apply_symm_apply]; rfl

lemma hyVal_lift2 {α : Type u} {β : Type v} {γ : Type w} (f : α → β → γ) (x : Hy α) (y : Hy β) :
    hyVal (hyLift2 f x y) = Germ.map₂ f (hyVal x) (hyVal y) := by
  change ((hyEquivG γ) ((hyEquivG γ).symm (GermKit.G.map₂ f (hyEquivG α x) (hyEquivG β y)))).1 = _
  rw [(hyEquivG γ).apply_symm_apply]; rfl

lemma hyVal_std {α : Type u} (x : α) : hyVal (std x) = (x : Germ full α) := rfl

def hyAll1 {α : Type u} (p : α → Prop) (x : Hy α) : Prop :=
  Germ.map p (hyVal x) = (True : Germ full Prop)

def hyRel2 {α : Type u} {β : Type v} (r : α → β → Prop) (x : Hy α) (y : Hy β) : Prop :=
  Germ.map₂ r (hyVal x) (hyVal y) = (True : Germ full Prop)

abbrev HNat := Hy ℕ
abbrev HInt := Hy ℤ
abbrev HRat := Hy ℚ
abbrev HReal := Hy ℝ
abbrev HComplex := Hy ℂ

def objOfSeq (j : Stage) (α : Sample → Type u) : Obj.{u} :=
  (GermKit.imageEquiv (Type u)).symm (GermKit.g j α)

def repStage (I : Obj.{u}) : Stage := (GermKit.g_surj _ (GermKit.image I)).choose
def repSeq (I : Obj.{u}) : Sample → Type u :=
  (GermKit.g_surj _ (GermKit.image I)).choose_spec.choose

def Arr (A : Obj.{u}) (B : Obj.{v}) : Obj.{max u v} :=
  let j := (repStage A).joint (repStage B)
  let α := (GermKit.support_le (Stage.le_joint_left (repStage A) (repStage B))).choose
  let β := (GermKit.support_le (Stage.le_joint_right (repStage A) (repStage B))).choose
  objOfSeq j fun i => α i → β i

def ProdObj (A : Obj.{u}) (B : Obj.{v}) : Obj.{max u v} :=
  let j := (repStage A).joint (repStage B)
  let α := (GermKit.support_le (Stage.le_joint_left (repStage A) (repStage B))).choose
  let β := (GermKit.support_le (Stage.le_joint_right (repStage A) (repStage B))).choose
  objOfSeq j fun i => α i × β i

def HFin (d : HNat) : Obj.{0} :=
  let j := (GermKit.g_surj _ (hyEquivG ℕ d)).choose
  let x := (GermKit.g_surj _ (hyEquivG ℕ d)).choose_spec.choose
  objOfSeq j fun i => Fin (x i)

def HMatrix (I : Obj.{u}) (J : Obj.{v}) (R : Type w) : Obj.{max u v w} :=
  let j := (repStage I).joint (repStage J)
  let α := (GermKit.support_le (Stage.le_joint_left (repStage I) (repStage J))).choose
  let β := (GermKit.support_le (Stage.le_joint_right (repStage I) (repStage J))).choose
  objOfSeq j fun i => Matrix (α i) (β i) R

def HFinite (A : Obj.{u}) : Prop :=
  Germ.map (fun α : Type u => Finite α) (GermKit.image A).1 = (True : Germ full Prop)

def hcard (A : Obj.{u}) : HNat :=
  (hyEquivG ℕ).symm (GermKit.G.map Nat.card (GermKit.image A))

def hnatToReal (n : HNat) : HReal := hyLift1 (Nat.cast : ℕ → ℝ) n
def hintToReal (z : HInt) : HReal := hyLift1 (Int.cast : ℤ → ℝ) z
def hnatToInt (n : HNat) : HInt := hyLift1 (Nat.cast : ℕ → ℤ) n
def hlog (x : HReal) : HReal := hyLift1 Real.log x
def hexp (x : HReal) : HReal := hyLift1 Real.exp x
def hsqrt (x : HReal) : HReal := hyLift1 Real.sqrt x

private lemma hy_op3 {α : Type u} {a b c : Hy α} {f : α → α → α}
    (h : ∀ x y z, f (f x y) z = f x (f y z)) :
    hyLift2 f (hyLift2 f a b) c = hyLift2 f a (hyLift2 f b c) := by
  apply hyVal_injective
  rw [hyVal_lift2, hyVal_lift2, hyVal_lift2, hyVal_lift2]
  induction hyVal a using Germ.inductionOn with
  | _ x =>
    induction hyVal b using Germ.inductionOn with
    | _ y =>
      induction hyVal c using Germ.inductionOn with
      | _ z => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => h (x w) (y w) (z w))

private lemma hy_comm {α : Type u} {a b : Hy α} {f : α → α → α}
    (h : ∀ x y, f x y = f y x) :
    hyLift2 f a b = hyLift2 f b a := by
  apply hyVal_injective
  rw [hyVal_lift2, hyVal_lift2]
  induction hyVal a using Germ.inductionOn with
  | _ x =>
    induction hyVal b using Germ.inductionOn with
    | _ y => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => h (x w) (y w))

private lemma hy_std_l {α : Type u} {c : α} {a : Hy α} {f : α → α → α}
    (h : ∀ x, f c x = x) : hyLift2 f (std c) a = a := by
  apply hyVal_injective
  rw [hyVal_lift2, hyVal_std]
  induction hyVal a using Germ.inductionOn with
  | _ x => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => h (x w))

private lemma hy_std_r {α : Type u} {c : α} {a : Hy α} {f : α → α → α}
    (h : ∀ x, f x c = x) : hyLift2 f a (std c) = a := by
  apply hyVal_injective
  rw [hyVal_lift2, hyVal_std]
  induction hyVal a using Germ.inductionOn with
  | _ x => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => h (x w))

private lemma hy_zero_l {α : Type u} {c : α} {a : Hy α} {f : α → α → α}
    (h : ∀ x, f c x = c) : hyLift2 f (std c) a = std c := by
  apply hyVal_injective
  rw [hyVal_lift2, hyVal_std]
  induction hyVal a using Germ.inductionOn with
  | _ x => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => h (x w))

private lemma hy_zero_r {α : Type u} {c : α} {a : Hy α} {f : α → α → α}
    (h : ∀ x, f x c = c) : hyLift2 f a (std c) = std c := by
  apply hyVal_injective
  rw [hyVal_lift2, hyVal_std]
  induction hyVal a using Germ.inductionOn with
  | _ x => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => h (x w))

private lemma hy_distrib_l {α : Type u} {a b c : Hy α} {m add : α → α → α}
    (h : ∀ x y z, m x (add y z) = add (m x y) (m x z)) :
    hyLift2 m a (hyLift2 add b c) = hyLift2 add (hyLift2 m a b) (hyLift2 m a c) := by
  apply hyVal_injective
  rw [hyVal_lift2, hyVal_lift2, hyVal_lift2, hyVal_lift2, hyVal_lift2]
  induction hyVal a using Germ.inductionOn with
  | _ x =>
    induction hyVal b using Germ.inductionOn with
    | _ y =>
      induction hyVal c using Germ.inductionOn with
      | _ z => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => h (x w) (y w) (z w))

private lemma hy_distrib_r {α : Type u} {a b c : Hy α} {m add : α → α → α}
    (h : ∀ x y z, m (add x y) z = add (m x z) (m y z)) :
    hyLift2 m (hyLift2 add a b) c = hyLift2 add (hyLift2 m a c) (hyLift2 m b c) := by
  apply hyVal_injective
  rw [hyVal_lift2, hyVal_lift2, hyVal_lift2, hyVal_lift2, hyVal_lift2]
  induction hyVal a using Germ.inductionOn with
  | _ x =>
    induction hyVal b using Germ.inductionOn with
    | _ y =>
      induction hyVal c using Germ.inductionOn with
      | _ z => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => h (x w) (y w) (z w))

private lemma hy_inv_r {α : Type u} {c : α} {a : Hy α} {f : α → α → α} {inv : α → α}
    (h : ∀ x, f (inv x) x = c) : hyLift2 f (hyLift1 inv a) a = std c := by
  apply hyVal_injective
  rw [hyVal_lift2, hyVal_lift1, hyVal_std]
  induction hyVal a using Germ.inductionOn with
  | _ x => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => h (x w))

private lemma hy_1_eq_2 {α : Type u} {a : Hy α} {f : α → α} {g : α → α → α} {h1 : α → α}
    (h : ∀ x, f x = g (h1 x) x) : hyLift1 f a = hyLift2 g (hyLift1 h1 a) a := by
  apply hyVal_injective
  rw [hyVal_lift1, hyVal_lift2, hyVal_lift1]
  induction hyVal a using Germ.inductionOn with
  | _ x => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => h (x w))

private lemma hy_1_eq_c {α : Type u} {c : α} {a : Hy α} {f : α → α}
    (h : ∀ x, f x = c) : hyLift1 f a = std c := by
  apply hyVal_injective
  rw [hyVal_lift1, hyVal_std]
  induction hyVal a using Germ.inductionOn with
  | _ x => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => h (x w))

private lemma hy_1_eq_11 {α : Type u} {a : Hy α} {f g h1 : α → α}
    (h : ∀ x, f x = g (h1 x)) : hyLift1 f a = hyLift1 g (hyLift1 h1 a) := by
  apply hyVal_injective
  rw [hyVal_lift1, hyVal_lift1, hyVal_lift1]
  induction hyVal a using Germ.inductionOn with
  | _ x => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => h (x w))

private lemma hy_2_eq_21 {α : Type u} {a b : Hy α} {f g : α → α → α} {h1 : α → α}
    (h : ∀ x y, f x y = g x (h1 y)) : hyLift2 f a b = hyLift2 g a (hyLift1 h1 b) := by
  apply hyVal_injective
  rw [hyVal_lift2, hyVal_lift2, hyVal_lift1]
  induction hyVal a using Germ.inductionOn with
  | _ x =>
    induction hyVal b using Germ.inductionOn with
    | _ y => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => h (x w) (y w))

private lemma hy_std_ne {α : Type u} {a b : α} (h : a ≠ b) : std a ≠ std b := fun eq =>
  h (Germ.coe_eq.mp (congrArg hyVal eq)).exists.choose_spec

instance instFieldHReal : Field HReal where
  add := hyLift2 (· + ·)
  zero := std 0
  neg := hyLift1 Neg.neg
  sub := hyLift2 (· - ·)
  mul := hyLift2 (· * ·)
  one := std 1
  inv := hyLift1 Inv.inv
  div := hyLift2 (· / ·)
  nsmul := fun n a => hyLift1 (fun x : ℝ => n • x) a
  zsmul := fun n a => hyLift1 (fun x : ℝ => n • x) a
  npow := fun n a => hyLift1 (fun x : ℝ => x ^ n) a
  zpow := fun n a => hyLift1 (fun x : ℝ => x ^ n) a
  natCast := fun n => std (n : ℝ)
  intCast := fun z => std (z : ℝ)
  nnratCast := fun q => std (q : ℝ)
  ratCast := fun q => std (q : ℝ)
  nnqsmul := fun q a => hyLift1 (fun x : ℝ => q • x) a
  qsmul := fun q a => hyLift1 (fun x : ℝ => q • x) a; add_assoc := fun _ _ _ => hy_op3 add_assoc
  zero_add := fun _ => hy_std_l zero_add; add_zero := fun _ => hy_std_r add_zero
  nsmul_zero := fun _ => hy_1_eq_c zero_nsmul
  nsmul_succ := fun n _ => hy_1_eq_2 (fun x => by rw [add_smul, one_smul])
  sub_eq_add_neg := fun _ _ => hy_2_eq_21 sub_eq_add_neg
  zsmul_zero' := fun _ => hy_1_eq_c zero_zsmul
  zsmul_succ' := fun n _ => hy_1_eq_2 (SubNegMonoid.zsmul_succ' n)
  zsmul_neg' := fun n _ => hy_1_eq_11 (SubNegMonoid.zsmul_neg' n)
  neg_add_cancel := fun _ => hy_inv_r neg_add_cancel; add_comm := fun _ _ => hy_comm add_comm
  left_distrib := fun _ _ _ => hy_distrib_l left_distrib
  right_distrib := fun _ _ _ => hy_distrib_r right_distrib
  zero_mul := fun _ => hy_zero_l zero_mul
  mul_zero := fun _ => hy_zero_r mul_zero
  mul_assoc := fun _ _ _ => hy_op3 mul_assoc
  one_mul := fun _ => hy_std_l one_mul
  mul_one := fun _ => hy_std_r mul_one
  npow_zero := fun _ => hy_1_eq_c pow_zero
  npow_succ := fun n _ => hy_1_eq_2 (fun x => pow_succ x n)
  mul_comm := fun _ _ => hy_comm mul_comm
  natCast_zero := rfl
  natCast_succ := fun n => hyVal_injective (by
    change hyVal (std ((n + 1 : ℕ) : ℝ)) = hyVal (hyLift2 (· + ·) (std (n : ℝ)) (std (1 : ℝ)))
    rw [hyVal_lift2, hyVal_std, hyVal_std]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => Nat.cast_succ n))
  intCast_ofNat := fun n => by
    change std ((Int.ofNat n : ℤ) : ℝ) = std (n : ℝ)
    simp
  intCast_negSucc := fun n => hyVal_injective (by
    change hyVal (std ((Int.negSucc n : ℤ) : ℝ)) = hyVal (hyLift1 Neg.neg (std ((n + 1 : ℕ) : ℝ)))
    rw [hyVal_lift1, hyVal_std, hyVal_std]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => Int.cast_negSucc n))
  exists_pair_ne := ⟨std 0, std 1, hy_std_ne (by norm_num)⟩
  mul_inv_cancel := fun a ha => by
    apply hyVal_injective
    change hyVal (hyLift2 (· * ·) a (hyLift1 Inv.inv a)) = hyVal (std (1 : ℝ))
    rw [hyVal_lift2, hyVal_lift1, hyVal_std]
    induction h : hyVal a using Germ.inductionOn with
    | _ f =>
      have hne : ∀ᶠ w in full, f w ≠ 0 := by
        have hnot : ¬ (∀ᶠ w in full, f w = 0) :=
          fun he => ha (hyVal_injective (h.trans (Germ.coe_eq.mpr he)))
        exact (uf.mem_or_compl_mem {w | f w = 0}).resolve_left hnot
      exact Germ.coe_eq.mpr (hne.mono fun w hw => mul_inv_cancel₀ hw)
  inv_zero := hyVal_injective (by
    change hyVal (hyLift1 Inv.inv (std (0 : ℝ))) = hyVal (std (0 : ℝ))
    rw [hyVal_lift1, hyVal_std]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => inv_zero))
  div_eq_mul_inv := fun _ _ => hy_2_eq_21 div_eq_mul_inv
  zpow_zero' := fun _ => hy_1_eq_c zpow_zero
  zpow_succ' := fun n _ => hy_1_eq_2 (DivInvMonoid.zpow_succ' n)
  zpow_neg' := fun n _ => hy_1_eq_11 (DivInvMonoid.zpow_neg' n)
  nnratCast_def := fun q => hyVal_injective (by
    change hyVal (std (q : ℝ)) = hyVal (hyLift2 (· / ·) (std (q.num : ℝ)) (std (q.den : ℝ)))
    rw [hyVal_lift2, hyVal_std, hyVal_std]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => NNRat.cast_def q))
  ratCast_def := fun q => hyVal_injective (by
    change hyVal (std (q : ℝ)) = hyVal (hyLift2 (· / ·) (std (q.num : ℝ)) (std (q.den : ℝ)))
    rw [hyVal_lift2, hyVal_std, hyVal_std]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => Rat.cast_def q))
  nnqsmul_def := fun q a => by
    apply hyVal_injective
    change hyVal (hyLift1 (fun x : ℝ => q • x) a) = hyVal (hyLift2 (· * ·) (std (q : ℝ)) a)
    rw [hyVal_lift1, hyVal_lift2, hyVal_std]
    induction hyVal a using Germ.inductionOn with
    | _ f => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => NNRat.smul_def q (f w))
  qsmul_def := fun q a => by
    apply hyVal_injective
    change hyVal (hyLift1 (fun x : ℝ => q • x) a) = hyVal (hyLift2 (· * ·) (std (q : ℝ)) a)
    rw [hyVal_lift1, hyVal_lift2, hyVal_std]
    induction hyVal a using Germ.inductionOn with
    | _ f => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => Rat.smul_def q (f w))

instance instLinearOrderHReal : LinearOrder HReal := by
  letI : LinearOrder (Germ full ℝ) :=
    { (inferInstance : PartialOrder (Germ full ℝ)) with
      le_total := fun a b => by
        induction a using Germ.inductionOn with
        | _ f =>
          induction b using Germ.inductionOn with
          | _ g =>
            rcases uf.mem_or_compl_mem {w | f w ≤ g w} with h | h
            · exact Or.inl (Germ.coe_le.mpr h)
            · exact Or.inr (Germ.coe_le.mpr (show ∀ᶠ w in full, g w ≤ f w from
                Filter.mem_of_superset h (fun w hw => le_of_not_ge (by exact hw : ¬ f w ≤ g w))))
      toDecidableLE := Classical.decRel _
      min := fun a b => if a ≤ b then a else b
      max := fun a b => if a ≤ b then b else a
      min_def := fun _ _ => rfl
      max_def := fun _ _ => rfl }
  exact LinearOrder.lift' hyVal hyVal_injective

instance instIsStrictOrderedRingHReal : IsStrictOrderedRing HReal :=
  { zero_le_one := by
      change hyVal (std (0 : ℝ)) ≤ hyVal (std (1 : ℝ))
      exact Germ.coe_le.mpr (Eventually.of_forall fun _ => zero_le_one), add_le_add_left := fun a b hab c => by
      have hab' : hyVal a ≤ hyVal b := hab
      exact show hyVal (hyLift2 (· + ·) a c) ≤ hyVal (hyLift2 (· + ·) b c) from by
        rw [hyVal_lift2, hyVal_lift2]
        revert hab'
        induction hyVal a using Germ.inductionOn with
        | _ fa =>
          induction hyVal b using Germ.inductionOn with
          | _ fb =>
            induction hyVal c using Germ.inductionOn with
            | _ fc =>
              intro h
              exact Germ.coe_le.mpr ((Germ.coe_le.mp h).mono fun _ hw => by dsimp only; linarith)
    le_of_add_le_add_left := fun a b c hab => by
      have hab' : hyVal (hyLift2 (· + ·) a b) ≤ hyVal (hyLift2 (· + ·) a c) := hab
      rw [hyVal_lift2, hyVal_lift2] at hab'
      exact show hyVal b ≤ hyVal c from by
        revert hab'
        induction hyVal a using Germ.inductionOn with
        | _ fa =>
          induction hyVal b using Germ.inductionOn with
          | _ fb =>
            induction hyVal c using Germ.inductionOn with
            | _ fc =>
              intro h
              exact Germ.coe_le.mpr ((Germ.coe_le.mp h).mono fun _ hw => le_of_add_le_add_left hw)
    mul_lt_mul_of_pos_left := fun a ha b c hbc => by
      change hyVal (hyLift2 (· * ·) a b) < hyVal (hyLift2 (· * ·) a c)
      rw [hyVal_lift2, hyVal_lift2]
      induction h_a : hyVal a using Germ.inductionOn with
      | _ fa =>
        induction h_b : hyVal b using Germ.inductionOn with
        | _ fb =>
          induction h_c : hyVal c using Germ.inductionOn with
          | _ fc =>
            have hfa : ∀ᶠ w in full, 0 < fa w := by
              have hle : ∀ᶠ w in full, 0 ≤ fa w := Germ.coe_le.mp (h_a ▸ le_of_lt ha)
              have hne : ∀ᶠ w in full, fa w ≠ 0 := by
                have hnot : ¬ (∀ᶠ w in full, fa w = 0) :=
                  fun he => (ne_of_gt ha) (hyVal_injective (h_a.trans (Germ.coe_eq.mpr he)))
                exact (uf.mem_or_compl_mem {w | fa w = 0}).resolve_left hnot
              exact (hle.and hne).mono fun _ h => lt_of_le_of_ne h.1 h.2.symm
            have hbc' : ∀ᶠ w in full, fb w < fc w := by
              have hle : ∀ᶠ w in full, fb w ≤ fc w := Germ.coe_le.mp (h_b ▸ h_c ▸ le_of_lt hbc)
              have hne : ∀ᶠ w in full, fb w ≠ fc w := by
                have hnot : ¬ (∀ᶠ w in full, fb w = fc w) :=
                  fun he => (ne_of_lt hbc) (hyVal_injective (h_b.trans ((Germ.coe_eq.mpr he).trans h_c.symm)))
                exact (uf.mem_or_compl_mem {w | fb w = fc w}).resolve_left hnot
              exact (hle.and hne).mono fun _ h => lt_of_le_of_ne h.1 h.2
            have hle_m : (↑(fun w => fa w * fb w) : Germ full ℝ) ≤ ↑(fun w => fa w * fc w) :=
              Germ.coe_le.mpr ((hfa.and hbc').mono fun _ h => (mul_lt_mul_of_pos_left h.2 h.1).le)
            have hne_m : (↑(fun w => fa w * fb w) : Germ full ℝ) ≠ ↑(fun w => fa w * fc w) := by
              intro eq
              obtain ⟨w, ⟨hw1, hw2⟩, hw3⟩ := ((hfa.and hbc').and (Germ.coe_eq.mp eq)).exists
              exact (mul_lt_mul_of_pos_left hw2 hw1).ne hw3
            exact lt_of_le_of_ne hle_m hne_m
    mul_lt_mul_of_pos_right := fun a ha b c hbc => by
      change hyVal (hyLift2 (· * ·) b a) < hyVal (hyLift2 (· * ·) c a)
      rw [hyVal_lift2, hyVal_lift2]
      induction h_a : hyVal a using Germ.inductionOn with
      | _ fa =>
        induction h_b : hyVal b using Germ.inductionOn with
        | _ fb =>
          induction h_c : hyVal c using Germ.inductionOn with
          | _ fc =>
            have hfa : ∀ᶠ w in full, 0 < fa w := by
              have hle : ∀ᶠ w in full, 0 ≤ fa w := Germ.coe_le.mp (h_a ▸ le_of_lt ha)
              have hne : ∀ᶠ w in full, fa w ≠ 0 := by
                have hnot : ¬ (∀ᶠ w in full, fa w = 0) :=
                  fun he => (ne_of_gt ha) (hyVal_injective (h_a.trans (Germ.coe_eq.mpr he)))
                exact (uf.mem_or_compl_mem {w | fa w = 0}).resolve_left hnot
              exact (hle.and hne).mono fun _ h => lt_of_le_of_ne h.1 h.2.symm
            have hbc' : ∀ᶠ w in full, fb w < fc w := by
              have hle : ∀ᶠ w in full, fb w ≤ fc w := Germ.coe_le.mp (h_b ▸ h_c ▸ le_of_lt hbc)
              have hne : ∀ᶠ w in full, fb w ≠ fc w := by
                have hnot : ¬ (∀ᶠ w in full, fb w = fc w) :=
                  fun he => (ne_of_lt hbc) (hyVal_injective (h_b.trans ((Germ.coe_eq.mpr he).trans h_c.symm)))
                exact (uf.mem_or_compl_mem {w | fb w = fc w}).resolve_left hnot
              exact (hle.and hne).mono fun _ h => lt_of_le_of_ne h.1 h.2
            have hle_m : (↑(fun w => fb w * fa w) : Germ full ℝ) ≤ ↑(fun w => fc w * fa w) :=
              Germ.coe_le.mpr ((hfa.and hbc').mono fun _ h => (mul_lt_mul_of_pos_right h.2 h.1).le)
            have hne_m : (↑(fun w => fb w * fa w) : Germ full ℝ) ≠ ↑(fun w => fc w * fa w) := by
              intro eq
              obtain ⟨w, ⟨hw1, hw2⟩, hw3⟩ := ((hfa.and hbc').and (Germ.coe_eq.mp eq)).exists
              exact (mul_lt_mul_of_pos_right hw2 hw1).ne hw3
            exact lt_of_le_of_ne hle_m hne_m }

instance instCommSemiringHNat : CommSemiring HNat where
  add := hyLift2 (· + ·)
  zero := std 0
  mul := hyLift2 (· * ·)
  one := std 1
  nsmul := fun n a => hyLift1 (fun x : ℕ => n • x) a
  npow := fun n a => hyLift1 (fun x : ℕ => x ^ n) a
  natCast := std; add_assoc := fun _ _ _ => hy_op3 add_assoc
  zero_add := fun _ => hy_std_l zero_add; add_zero := fun _ => hy_std_r add_zero
  nsmul_zero := fun _ => hy_1_eq_c zero_nsmul
  nsmul_succ := fun n _ => hy_1_eq_2 (fun x => by rw [add_smul, one_smul]); add_comm := fun _ _ => hy_comm add_comm
  left_distrib := fun _ _ _ => hy_distrib_l left_distrib
  right_distrib := fun _ _ _ => hy_distrib_r right_distrib
  zero_mul := fun _ => hy_zero_l zero_mul
  mul_zero := fun _ => hy_zero_r mul_zero
  mul_assoc := fun _ _ _ => hy_op3 mul_assoc
  one_mul := fun _ => hy_std_l one_mul
  mul_one := fun _ => hy_std_r mul_one
  npow_zero := fun _ => hy_1_eq_c pow_zero
  npow_succ := fun n _ => hy_1_eq_2 (fun x => pow_succ x n)
  mul_comm := fun _ _ => hy_comm mul_comm
  natCast_zero := rfl
  natCast_succ := fun n => hyVal_injective (by
    change hyVal (std (n + 1)) = hyVal (hyLift2 (· + ·) (std n) (std 1))
    rw [hyVal_lift2, hyVal_std, hyVal_std]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => rfl))

instance instCommRingHInt : CommRing HInt where
  add := hyLift2 (· + ·)
  zero := std 0
  neg := hyLift1 Neg.neg
  sub := hyLift2 (· - ·)
  mul := hyLift2 (· * ·)
  one := std 1
  nsmul := fun n a => hyLift1 (fun x : ℤ => n • x) a
  zsmul := fun n a => hyLift1 (fun x : ℤ => n • x) a
  npow := fun n a => hyLift1 (fun x : ℤ => x ^ n) a
  natCast := fun n => std (n : ℤ)
  intCast := std; add_assoc := fun _ _ _ => hy_op3 add_assoc
  zero_add := fun _ => hy_std_l zero_add; add_zero := fun _ => hy_std_r add_zero
  nsmul_zero := fun _ => hy_1_eq_c zero_nsmul
  nsmul_succ := fun n _ => hy_1_eq_2 (fun x => by rw [add_smul, one_smul])
  sub_eq_add_neg := fun _ _ => hy_2_eq_21 sub_eq_add_neg
  zsmul_zero' := fun _ => hy_1_eq_c zero_zsmul
  zsmul_succ' := fun n _ => hy_1_eq_2 (SubNegMonoid.zsmul_succ' n)
  zsmul_neg' := fun n _ => hy_1_eq_11 (SubNegMonoid.zsmul_neg' n)
  neg_add_cancel := fun _ => hy_inv_r neg_add_cancel; add_comm := fun _ _ => hy_comm add_comm
  left_distrib := fun _ _ _ => hy_distrib_l left_distrib
  right_distrib := fun _ _ _ => hy_distrib_r right_distrib
  zero_mul := fun _ => hy_zero_l zero_mul
  mul_zero := fun _ => hy_zero_r mul_zero
  mul_assoc := fun _ _ _ => hy_op3 mul_assoc
  one_mul := fun _ => hy_std_l one_mul
  mul_one := fun _ => hy_std_r mul_one
  npow_zero := fun _ => hy_1_eq_c pow_zero
  npow_succ := fun n _ => hy_1_eq_2 (fun x => pow_succ x n)
  mul_comm := fun _ _ => hy_comm mul_comm
  natCast_zero := rfl
  natCast_succ := fun n => hyVal_injective (by
    change hyVal (std ((n + 1 : ℕ) : ℤ)) = hyVal (hyLift2 (· + ·) (std (n : ℤ)) (std (1 : ℤ)))
    rw [hyVal_lift2, hyVal_std, hyVal_std]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => by simp))
  intCast_ofNat := fun _ => rfl
  intCast_negSucc := fun n => hyVal_injective (by
    change hyVal (std (Int.negSucc n)) = hyVal (hyLift1 Neg.neg (std ((n + 1 : ℕ) : ℤ)))
    rw [hyVal_lift1, hyVal_std, hyVal_std]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => Int.negSucc_eq n))

def idx : HNat := germ Stage.first Sample.idx

def horizonN : HNat := hyLift1 (fun i : ℕ => max i (horizonCount i)) idx

def underN (δ b : HNat) (n : ℕ) : Prop :=
  hyRel2 (fun x y : ℕ => x ≤ y ^ n) b δ

class Testable (A : Obj.{0}) : Prop where
  finite : HFinite A
  card : ∃ n : ℕ, underN horizonN (hcard A) n

def horizonH : HReal := hnatToReal horizonN

def BelowHorizon (x : HReal) : Prop := Much x 1 horizonH

private lemma grow_trans {x y z : HReal} (h1 : Grow y x 1) (h2 : Grow z y 1) : Grow z x 1 := by
  obtain ⟨n₁, hn₁⟩ := h1
  obtain ⟨n₂, hn₂⟩ := h2
  rw [abs_one, mul_one] at hn₁ hn₂
  refine ⟨n₁ * (n₂ + 1), ?_⟩
  rw [abs_one, mul_one]
  have hz : (2 : HReal) ≤ max 2 |z| := le_max_left ..
  have hmy : max 2 |y| ≤ max 2 |z| ^ (n₂ + 1) := by
    refine max_le ?_ ?_
    · exact hz.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero n₂))
    · exact hn₂.trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ n₂))
  exact hn₁.trans ((pow_le_pow_left₀ (by positivity) hmy n₁).trans_eq (by rw [← pow_mul, mul_comm]))

def scaleSetoid : Setoid HReal where
  r x y := Grow y x 1 ∧ Grow x y 1
  iseqv := by
    constructor
    · intro x
      exact ⟨⟨1, by simp [pow_one]⟩, ⟨1, by simp [pow_one]⟩⟩
    · exact fun h => h.symm
    · intro x y z ⟨h1, k1⟩ ⟨h2, k2⟩
      exact ⟨grow_trans h1 h2, grow_trans k2 k1⟩

structure Scale where
  cls : Quotient scaleSetoid
  bound : BelowHorizon cls.out

private lemma hyVal_std_pow (x : ℝ) (n : ℕ) :
    hyVal ((std x : HReal) ^ n) = (((x ^ n : ℝ) : Germ full ℝ)) := by
  change hyVal (hyLift1 (fun t : ℝ => t ^ n) (std x)) = _
  rw [hyVal_lift1, hyVal_std]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => rfl)

private lemma hyVal_std_neg (x : ℝ) : hyVal (-(std x : HReal)) = (((-x : ℝ) : Germ full ℝ)) := by
  change hyVal (hyLift1 Neg.neg (std x)) = _
  rw [hyVal_lift1, hyVal_std]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => rfl)

private lemma hyVal_std_inv (x : ℝ) : hyVal ((std x : HReal)⁻¹) = (((x⁻¹ : ℝ) : Germ full ℝ)) := by
  change hyVal (hyLift1 Inv.inv (std x)) = _
  rw [hyVal_lift1, hyVal_std]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => rfl)

private lemma std_le_std {x y : ℝ} (h : x ≤ y) : (std x : HReal) ≤ std y :=
  Germ.coe_le.mpr (Eventually.of_forall fun _ => h)

private lemma std_abs (x : ℝ) : |(std x : HReal)| = std |x| := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg (show (std 0 : HReal) ≤ std x from std_le_std hx), abs_of_nonneg hx]
  · push Not at hx
    rw [abs_of_neg (lt_of_le_of_ne (std_le_std hx.le) (hy_std_ne hx.ne)), abs_of_neg hx]
    exact hyVal_injective (hyVal_std_neg x)

private lemma std_pow (x : ℝ) (n : ℕ) : (std x : HReal) ^ n = std (x ^ n) :=
  hyVal_injective (hyVal_std_pow x n)

private lemma std_inv (x : ℝ) : (std x : HReal)⁻¹ = std x⁻¹ :=
  hyVal_injective (hyVal_std_inv x)

namespace Scale

def v (G : Scale) : HReal :=
  if G.cls = Quotient.mk scaleSetoid 2 then 2 else max 2 |G.cls.out|

def Mod (G : Scale) (x : HReal) : Prop :=
  Grow G.v x 1 ∧ (x = 0 ∨ Grow G.v 1 x)

def Tiny (G : Scale) (x : HReal) : Prop :=
  Much G.v x 1

def le (G H : Scale) : Prop := Grow H.v G.v 1

def lt (G H : Scale) : Prop := Much G.v 1 H.v

def IsModField (G : Scale) (K : Subfield HReal) : Prop :=
  ∀ x ∈ K, G.Mod x

theorem mod_std (G : Scale) (x : ℝ) : G.Mod (std x) := by
  constructor
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |x| (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, ?_⟩
    have h2 : (2 : HReal) ≤ max 2 |G.v| := le_max_left ..
    have hq : |(std x : HReal)| ≤ (2 : HReal) ^ n := by
      rw [std_abs, show (2 : HReal) = std (2 : ℝ) from rfl, std_pow]
      exact std_le_std hn.le
    rw [abs_one, mul_one]
    exact hq.trans (pow_le_pow_left₀ (by positivity) h2 n)
  · by_cases h0 : x = 0
    · left; subst h0; rfl
    · right
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |x⁻¹| (by norm_num : (1 : ℝ) < 2)
      refine ⟨n, ?_⟩
      have h2 : (2 : HReal) ≤ max 2 |G.v| := le_max_left ..
      have hne : (std x : HReal) ≠ 0 := hy_std_ne h0
      have hinv : |(std x : HReal)|⁻¹ ≤ (2 : HReal) ^ n := by
        rw [← abs_inv, std_inv, std_abs, show (2 : HReal) = std (2 : ℝ) from rfl, std_pow]
        exact std_le_std hn.le
      have hpos : 0 < |(std x : HReal)| := abs_pos.mpr hne
      have hmul : (1 : HReal) ≤ (2 : HReal) ^ n * |(std x : HReal)| :=
        (inv_le_iff_one_le_mul₀ hpos).mp hinv
      rw [abs_one]
      exact hmul.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 n) hpos.le)

def stdRingHom : ℝ →+* HReal where
  toFun := std
  map_one' := rfl
  map_mul' a b := hyVal_injective (by
    change hyVal (std (a * b)) = hyVal (hyLift2 (· * ·) (std a) (std b))
    rw [hyVal_std, hyVal_lift2, hyVal_std, hyVal_std]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => rfl))
  map_zero' := rfl
  map_add' a b := hyVal_injective (by
    change hyVal (std (a + b)) = hyVal (hyLift2 (· + ·) (std a) (std b))
    rw [hyVal_std, hyVal_lift2, hyVal_std, hyVal_std]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => rfl))

def coefficientChoice (G : Scale) :
    {K : Subfield HReal // stdRingHom.fieldRange ≤ K ∧ Maximal G.IsModField K} :=
  Classical.indefiniteDescription _ <|
    zorn_le_nonempty₀ {K : Subfield HReal | G.IsModField K}
      (fun c h hc K hK => by
        have : Nonempty c := ⟨⟨K, hK⟩⟩
        refine ⟨⨆ x : c, x.val, ?_, fun x hx => le_iSup (ι := c) Subtype.val ⟨x, hx⟩⟩
        intro x hx
        obtain ⟨L, hL⟩ := (Subfield.mem_iSup_of_directed hc.directedOn.directed_val).mp hx
        exact h L.2 x hL)
      stdRingHom.fieldRange
      (by rintro _ ⟨x, rfl⟩; exact G.mod_std x)

def coefficient (G : Scale) : Subfield HReal := G.coefficientChoice.val

def R (G : Scale) : Type := ↥G.coefficient

instance (G : Scale) : Field G.R := inferInstanceAs (Field ↥G.coefficient)
instance (G : Scale) : LinearOrder G.R := inferInstanceAs (LinearOrder ↥G.coefficient)
instance (G : Scale) : IsStrictOrderedRing G.R := inferInstanceAs (IsStrictOrderedRing ↥G.coefficient)

def R.val {G : Scale} (x : G.R) : HReal := Subtype.val x
def ofReal (G : Scale) (x : ℝ) : G.R := ⟨std x, G.coefficientChoice.property.1 ⟨x, rfl⟩⟩

def res (G : Scale) (x : HReal) : G.R :=
  Classical.epsilon fun r : G.R => Grow G.v |r.val - x| 1

end Scale

def HasSt (x : HReal) (r : ℝ) : Prop :=
  (∀ a : ℝ, a < r → std a ≤ x) ∧ (∀ b : ℝ, r < b → x ≤ std b)

def Near (x : HReal) (r : ℝ) : Prop := HasSt x r

def NS (x : HReal) : Prop := ∃ r : ℝ, HasSt x r

def IsSign (s : ℝ) : Prop := s = 1 ∨ s = -1

lemma belowHorizon_two : BelowHorizon (Quotient.mk scaleSetoid 2).out := by
  intro hg
  have hq : Grow 2 (Quotient.mk scaleSetoid 2).out 1 :=
    (Quotient.exact (Quotient.out_eq (Quotient.mk scaleSetoid 2))).1
  have hbad : Grow 2 horizonH 1 := grow_trans hg hq
  obtain ⟨n, hn⟩ := hbad
  rw [abs_one, mul_one, show max (2 : HReal) |(2 : HReal)| = 2 by
    rw [abs_of_pos (by norm_num)]; exact max_self 2] at hn
  have hy_idx : hyVal (hnatToReal horizonN) =
      (↑(fun w : ShelfModel.World => ((max w.head.idx (horizonCount w.head.idx) : ℕ) : ℝ)) : Germ full ℝ) := by
    rw [hnatToReal, horizonN, idx, hyVal_lift1, hyVal_lift1]
    have hgerm : hyVal (germ Stage.first Sample.idx) =
        (↑(fun w : ShelfModel.World => w.head.idx) : Germ full ℕ) := by
      change ((hyEquivG ℕ) ((hyEquivG ℕ).symm (GermKit.g Stage.first Sample.idx))).1 = _
      rw [(hyEquivG ℕ).apply_symm_apply]; rfl
    rw [hgerm, Germ.map_coe, Germ.map_coe]
    rfl
  have hpos : (0 : HReal) ≤ horizonH := by
    change hyVal (std (0 : ℝ)) ≤ hyVal (hnatToReal horizonN)
    rw [hyVal_std, hy_idx]
    exact Germ.coe_le.mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)
  rw [abs_of_nonneg hpos, show (2 : HReal) = std (2 : ℝ) from rfl, std_pow] at hn
  have hbig : ∀ᶠ w in ShelfModel.full,
      ((max w.head.idx (horizonCount w.head.idx) : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
    have hle : hyVal (hnatToReal horizonN) ≤ hyVal (std ((2 : ℝ) ^ n)) := hn
    rw [hy_idx, hyVal_std] at hle
    exact Germ.coe_le.mp hle
  have hidx := ShelfModel.idx_ge (fun k => k + 2 ^ n + 1)
  obtain ⟨w, hw1, hw2⟩ := (hbig.and hidx).exists
  have hle : (w.head.idx : ℝ) ≤ (2 : ℝ) ^ n := by
    have hmax : (w.head.idx : ℝ) ≤ ((max w.head.idx (horizonCount w.head.idx) : ℕ) : ℝ) := by
      exact_mod_cast le_max_left w.head.idx (horizonCount w.head.idx)
    exact hmax.trans hw1
  have hgt : (2 : ℝ) ^ n < (w.head.idx : ℝ) := by
    have hlt : 2 ^ n < w.head.idx := by
      unfold ShelfModel.World.idx at hw2
      omega
    exact_mod_cast hlt
  exact not_lt_of_ge hle hgt

end Conjectures.Bsd.ErUpperMegaA.NSA

namespace Conjectures.Bsd.ErUpperMegaA.ScaleSeq

open Conjectures.Bsd.ErUpperMegaA.NSA Conjectures.Bsd.ErUpperMegaA.Growth

def Qbits (i : ℕ) : HNat := hyLift1 (fun m : ℕ => 2 ^ (m ^ (i + 1))) idx
def QN (i : ℕ) : HNat := hyLift1 (fun b : ℕ => 2 ^ b) (Qbits i)
def Q (i : ℕ) : HReal := hnatToReal (QN i)

def mkScale (x : HReal) : Scale :=
  open Classical in
  if h : BelowHorizon (Quotient.mk scaleSetoid x).out then
    ⟨Quotient.mk scaleSetoid x, h⟩
  else
    ⟨Quotient.mk scaleSetoid 2, belowHorizon_two⟩

def QS (i : ℕ) : Scale := mkScale (Q i)

def gS : Scale := QS 1000000
def pin : Scale := QS 30000000
def brisk : Scale := QS 10000000
def mist : Scale := QS 3300
def amplitude : HReal := Q 1100
def gR : Scale := QS 700000
def wickRatio : HReal := (Q 1000000)⁻¹

end Conjectures.Bsd.ErUpperMegaA.ScaleSeq
