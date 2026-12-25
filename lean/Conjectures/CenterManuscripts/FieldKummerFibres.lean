import Mathlib
import Conjectures.CenterManuscripts.FieldDivisionGeometry

/- Kummer fibres as quotients of the fixed subgroup. For an abstract
   additive coboundary d, the admissible representatives only need to be
   stable under translation by d. Choose a base representative separately
   in each fibre. Compare the arithmetic Kummer sequence, Poonen, Weak
   Mordell-Weil, §8 (3), as used by Taoyu Zhu, Arithmetic Inputs.
   Geometric divisibility follows from FieldDivisionGeometry, using
   the approved OpenAI rank circuits geometry theorem. -/

namespace ArithmeticFibre
noncomputable section
variable {G B A : Type} [AddCommGroup B] [AddCommGroup A]

lemma lift_difference {U : Type} {r : U → U → Prop} {V : Type} [AddCommGroup V]
    (d : B →+ V) (f : U → V) (S : AddSubgroup B)
    (rel : ∀ x y, r x y → ∃ b ∈ S, f x - f y = d b)
    {x y : U} (e : Quot.mk r x = Quot.mk r y) :
    ∃ b ∈ S, f x - f y = d b := by
  rw [Quot.eq] at e
  induction e with
  | rel a b h => exact rel a b h
  | refl a => exact ⟨0,S.zero_mem,by simp⟩
  | symm a b _ ih =>
    obtain ⟨t,ht,h⟩ := ih
    exact ⟨-t,S.neg_mem ht,by rw [map_neg,← h,neg_sub]⟩
  | trans a b c _ _ ih ik =>
    obtain ⟨t,ht,h⟩ := ih
    obtain ⟨s,hs,k⟩ := ik
    exact ⟨t+s,S.add_mem ht hs,by rw [map_add,← h,← k]; abel⟩

omit [AddCommGroup A] in
lemma quotient_table {X Y : Type} (f : A → X) (g : A → Y)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ a b, f a = f b ↔ g a = g b) : Nonempty (X ≃ Y) := by
  choose r hr using hf
  let q := g ∘ r
  have rule (a : A) : q (f a) = g a := (h _ _).mp (hr (f a))
  refine ⟨Equiv.ofBijective q ⟨?_,?_⟩⟩
  · intro x y e
    exact (hr x).symm.trans (((h _ _).mpr e).trans (hr y))
  · intro y
    obtain ⟨a,rfl⟩ := hg y
    exact ⟨_,rule a⟩

theorem abstract_fibres (m : ℕ) (i : A →+ B) (d : B →+ (G → B))
    (inj : Function.Injective i) (fix : ∀ t, d t = 0 ↔ ∃ a, i a = t)
    (div : ∀ t : B, ∃ u, m • u = t)
    (Z : (G → B) → Prop) (translate : ∀ z, Z z → ∀ t, Z (z + d t)) :
    let C := {z : G → B // Z z ∧ ∀ σ, m • z σ = 0}
    let S := Quot (fun z w : C => ∃ T : B, m • T = 0 ∧ ∀ σ, z.val σ - w.val σ = d T σ)
    let D := {z : G → B // Z z ∧ ∃ P : B, ∀ σ, m • z σ = d P σ}
    let X := Quot (fun z w : D => ∃ T : B, ∀ σ, z.val σ - w.val σ = d T σ)
    let H := (nsmulAddMonoidHom (α := A) m).range
    ∃ f : S → X, (∀ z : C, ∀ w : D, z.val = w.val → f (Quot.mk _ z) = Quot.mk _ w) ∧
      ∀ x : X, Nonempty ({s : S // f s = x} ≃ (A ⧸ H)) := by
  classical
  intro C S D X H
  let liftC (z : C) : D :=
    ⟨z.val,z.property.1,0,by rw [map_zero]; exact z.property.2⟩
  let f : S → X := Quot.lift (fun z => Quot.mk _ (liftC z)) (by
    rintro a b ⟨t,_,h⟩
    exact Quot.sound ⟨t,h⟩)
  refine ⟨f,fun z w e => congrArg (Quot.mk _) (show liftC z = w from Subtype.ext e),?_⟩
  have onto : Function.Surjective f := by
    intro x
    induction x using Quot.inductionOn with
    | h w =>
      obtain ⟨P,hP⟩ := w.property.2
      obtain ⟨t,rfl⟩ := div P
      have h : m • w.val = d (m • t) := funext hP
      let z : C := ⟨w.val + d (-t),translate _ w.property.1 _,by
        have e : m • (w.val + d (-t)) = 0 := by
          rw [smul_add,h,map_nsmul,map_neg,smul_neg,add_neg_cancel]
        exact fun σ => congrFun e σ⟩
      refine ⟨Quot.mk _ z,Quot.sound ⟨-t,?_⟩⟩
      exact fun σ => congrFun (show z.val - w.val = d (-t) by
        change w.val + d (-t) - w.val = _
        abel) σ
  intro x
  obtain ⟨s,rfl⟩ := onto x
  induction s using Quot.inductionOn with
  | h z =>
    have fixed (a : A) : d (i a) = 0 := (fix _).mpr ⟨a,rfl⟩
    choose T hT using fun a => div (i a)
    let move (a : A) : C := ⟨z.val + d (T a),translate _ z.property.1 _,by
      have h : m • z.val = 0 := funext z.property.2
      have e : m • (z.val + d (T a)) = 0 := by
        rw [smul_add,h,← map_nsmul,hT,fixed,zero_add]
      exact fun σ => congrFun e σ⟩
    let g (a : A) : {s : S // f s = f (Quot.mk _ z)} :=
      ⟨Quot.mk _ (move a),Quot.sound ⟨T a,fun σ => congrFun
        (show (move a).val - z.val = d (T a) from add_sub_cancel_left _ _) σ⟩⟩
    have surf : Function.Surjective g := by
      rintro ⟨s,hs⟩
      induction s using Quot.inductionOn with
      | h w =>
        change Quot.mk _ (liftC w) = Quot.mk _ (liftC z) at hs
        obtain ⟨t,_,e⟩ := lift_difference d (fun a : D => a.val) ⊤
          (by rintro a b ⟨t,h⟩; exact ⟨t,trivial,funext h⟩) hs
        change w.val - z.val = d t at e
        have hdt : d (m • t) = 0 := by
          rw [map_nsmul,← e,smul_sub,show m • w.val = 0 from funext w.property.2,
            show m • z.val = 0 from funext z.property.2,sub_zero]
        obtain ⟨a,ha⟩ := (fix _).mp hdt
        refine ⟨a,Subtype.ext (Quot.sound ⟨T a - t,?_,?_⟩)⟩
        · rw [smul_sub,hT,ha,sub_self]
        · exact fun σ => congrFun (show (move a).val - w.val = d (T a - t) by
            change z.val + d (T a) - w.val = _
            rw [map_sub,← e]
            abel) σ
    apply quotient_table g (QuotientAddGroup.mk (s := H)) surf QuotientAddGroup.mk_surjective
    intro a b
    rw [Subtype.ext_iff,QuotientAddGroup.eq]
    change Quot.mk _ (move a) = Quot.mk _ (move b) ↔ ∃ c : A, m • c = -a + b
    have diff : (move a).val - (move b).val = d (T a - T b) := by
      rw [map_sub]
      exact add_sub_add_left_eq_sub _ _ _
    constructor
    · intro e
      obtain ⟨t,ht,h⟩ := lift_difference d (fun z : C => z.val)
        (nsmulAddMonoidHom (α := B) m).ker
        (by rintro u v ⟨k,hk,he⟩; exact ⟨k,hk,funext he⟩) e
      change m • t = 0 at ht
      obtain ⟨c,hc⟩ := (fix (t - (T a - T b))).mp (by rw [map_sub,← h,diff,sub_self])
      refine ⟨c,inj ?_⟩
      rw [map_nsmul,hc,smul_sub,ht,smul_sub,hT,hT,map_add,map_neg]
      abel
    · rintro ⟨c,hc⟩
      refine Quot.sound ⟨(T a - T b) + i c,?_,?_⟩
      · rw [smul_add,smul_sub,hT,hT,← map_nsmul,hc,map_add,map_neg]
        abel
      · exact fun σ => congrFun (diff.trans (by rw [map_add,fixed,add_zero])) σ

end
end ArithmeticFibre

namespace ArithmeticFibre
open WeierstrassCurve
noncomputable section
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve K)

abbrev L (K : Type) [Field K] := AlgebraicClosure K
abbrev G (K : Type) [Field K] := L K ≃ₐ[K] L K
abbrev B := (E.toAffine.baseChange (L K)).Point
abbrev act (σ : G K) : B E →+ B E :=
  Affine.Point.map (W' := E.toAffine) σ.toAlgHom

def cob : B E →+ (G K → B E) where
  toFun t σ := act E σ t - t
  map_zero' := by ext σ; simp
  map_add' := by intro a b; ext σ; simp only [map_add,Pi.add_apply]; abel

def inc : E.toAffine.Point →+ B E :=
  Affine.Point.map (W' := E.toAffine) (Algebra.ofId K (L K))

lemma scalar_fix {x : L K} (h : ∀ σ : G K, σ x = x) :
    ∃ t : K, algebraMap K (L K) t = x := by
  apply IntermediateField.mem_bot.mp
  rw [← InfiniteGalois.fixedField_bot]
  exact fun σ => h σ

lemma descent (t : B E) : cob E t = 0 ↔ ∃ a, inc E a = t := by
  constructor
  · intro ht
    have h (σ : G K) : act E σ t = t := sub_eq_zero.mp (congrFun ht σ)
    cases t with
    | zero => exact ⟨0,rfl⟩
    | some x y e =>
      have hh (σ : G K) : σ x = x ∧ σ y = y := by
        have eq := h σ
        unfold act at eq
        rw [Affine.Point.map_some] at eq
        exact Affine.Point.some.inj eq
      obtain ⟨a,rfl⟩ := scalar_fix fun σ => (hh σ).1
      obtain ⟨b,rfl⟩ := scalar_fix fun σ => (hh σ).2
      have he := (E.toAffine.baseChange_nonsingular (Algebra.ofId K (L K)).injective a b).mp e
      exact ⟨Affine.Point.some a b he,rfl⟩
  · rintro ⟨a,rfl⟩
    funext σ
    apply sub_eq_zero.mpr
    exact Affine.Point.map_baseChange (W' := E.toAffine) σ.toAlgHom a

open Filter Topology

omit [NumberField K] in
lemma constant_coord (x : L K) (σ : G K) :
    ∀ᶠ τ : G K in 𝓝 σ, τ x = σ x := by
  have he : Continuous (fun τ : G K => σ⁻¹ * τ) := continuous_const.mul continuous_id
  have ho := (stabilizer_isOpen_of_isIntegral (K := K) x).preimage he
  have hm : σ ∈ (fun τ : G K => σ⁻¹ * τ) ⁻¹'
      (MulAction.stabilizer (G K) x : Set (G K)) := by
    rw [Set.mem_preimage,inv_mul_cancel]
    exact Subgroup.one_mem _
  filter_upwards [ho.mem_nhds hm] with τ ht
  change σ.symm (τ x) = x at ht
  exact σ.symm_apply_eq.mp ht

omit [NumberField K] in
lemma locally (t : B E) : IsLocallyConstant (cob E t) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  cases t with
  | zero => exact Eventually.of_forall fun τ => rfl
  | some x y h =>
    filter_upwards [constant_coord x σ,constant_coord y σ] with τ hx hy
    change act E τ _ - _ = act E σ _ - _
    apply congrArg (fun z => z - Affine.Point.some x y h)
    simp only [act,Affine.Point.map_some,Affine.Point.some.injEq]
    exact ⟨hx,hy⟩

omit [NumberField K] in
lemma cocycle (t : B E) (σ τ : G K) :
    cob E t (σ * τ) = cob E t σ + act E σ (cob E t τ) := by
  have co : act E (σ * τ) t = act E σ (act E τ t) := by
    unfold act
    rw [Affine.Point.map_map]
    rfl
  change act E (σ * τ) t - t = (act E σ t - t) + act E σ (act E τ t - t)
  rw [co,map_sub]
  abel

def soluble (z : G K → B E) (V : Type) [Field V] [Algebra K V] :=
  ∀ ι : L K →ₐ[K] AlgebraicClosure V, ∃ P : (E.toAffine.baseChange (AlgebraicClosure V)).Point,
    ∀ (τ : AlgebraicClosure V ≃ₐ[V] AlgebraicClosure V) (σ : G K),
      (∀ x, τ (ι x) = ι (σ x)) →
      Affine.Point.map (W' := E.toAffine) ι (z σ) =
        Affine.Point.map (W' := E.toAffine) τ.toAlgHom P - P

omit [NumberField K] in
lemma shift {z : G K → B E} (t : B E) {V : Type} [Field V] [Algebra K V]
    (h : soluble E z V) : soluble E (z + cob E t) V := by
  intro ι
  let m := Affine.Point.map (W' := E.toAffine) ι
  obtain ⟨p,hp⟩ := h ι
  refine ⟨p + m t,?_⟩
  intro τ σ he
  let g := Affine.Point.map (W' := E.toAffine) τ.toAlgHom
  have eq : g (m t) = m (act E σ t) := by
    cases t with
    | zero => rfl
    | some x y hx =>
      simp only [g,m,act,Affine.Point.map_some,Affine.Point.some.injEq]
      exact ⟨he x,he y⟩
  change m (z σ + (act E σ t - t)) = g (p + m t) - (p + m t)
  rw [map_add,map_sub,map_add,eq,show m (z σ) = g p - p from hp τ σ he]
  abel

end
end ArithmeticFibre

open ArithmeticFibre
theorem Conjectures.CenterManuscripts.FieldKummerFibres : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic], ∀ m : ℕ, 2 ≤ m → let L := AlgebraicClosure K; let G := L ≃ₐ[K] L; let B := (E.toAffine.baseChange L).Point; let act := fun σ : G => WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σ.toAlgHom; let lc := fun (z : G → B) (V : Type) [Field V] [Algebra K V] => ∀ ι : L →ₐ[K] AlgebraicClosure V, ∃ P : (E.toAffine.baseChange (AlgebraicClosure V)).Point, ∀ (τ : AlgebraicClosure V ≃ₐ[V] AlgebraicClosure V) (σ : G), (∀ x, τ (ι x) = ι (σ x)) → WeierstrassCurve.Affine.Point.map (W' := E.toAffine) ι (z σ) = WeierstrassCurve.Affine.Point.map (W' := E.toAffine) τ.toAlgHom P - P; let Z := fun z : G → B => IsLocallyConstant z ∧ (∀ σ τ, z (σ * τ) = z σ + act σ (z τ)) ∧ (∀ v : NumberField.InfinitePlace K, lc z v.Completion) ∧ ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K), lc z (v.adicCompletion K); let C := {z : G → B // Z z ∧ ∀ σ, m • z σ = 0}; let S := Quot (fun z w : C => ∃ T : B, m • T = 0 ∧ ∀ σ, z.val σ - w.val σ = act σ T - T); let D := {z : G → B // Z z ∧ ∃ P : B, ∀ σ, m • z σ = act σ P - P}; let X := Quot (fun z w : D => ∃ T : B, ∀ σ, z.val σ - w.val σ = act σ T - T); let H := (nsmulAddMonoidHom (α := E.toAffine.Point) m).range; ∃ f : S → X, (∀ z : C, ∀ w : D, z.val = w.val → f (Quot.mk _ z) = Quot.mk _ w) ∧ ∀ x : X, Nonempty ({s : S // f s = x} ≃ (E.toAffine.Point ⧸ H))) := by
  classical
  intro K _ _ E _ m hm L G B act lc Z C S D X H
  apply abstract_fibres m (inc E) (cob E) (WeierstrassCurve.Affine.Point.map_injective (W' := E.toAffine) (Algebra.ofId K L)) (descent E) _ Z
  · intro z hz t
    refine ⟨hz.1.add (locally E t),?_,fun v => shift E t (hz.2.2.1 v),
      fun v => shift E t (hz.2.2.2 v)⟩
    intro σ τ
    simp only [Pi.add_apply,hz.2.1 σ τ,map_add]
    rw [cocycle E t σ τ]
    exact add_add_add_comm _ _ _ _
  · intro P
    have h := Conjectures.CenterManuscripts.FieldDivisionGeometry K E m hm P
    have pos : Nat.card {Q : B // m • Q = P} ≠ 0 := by rw [h.2]; positivity
    exact nonempty_subtype.mp (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero pos)).1
