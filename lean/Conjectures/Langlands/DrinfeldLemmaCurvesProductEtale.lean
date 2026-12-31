import Conjectures.Langlands.DrinfeldLemmaCurvesProductEtale.Core
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace DrinfeldProduct

variable {K L M : Type} [Field K] [Field L] [Field M] {X Y : Scheme.{0}}
def Labels (f : Y ⟶ X) (x : sp K ⟶ X) := {y : sp K ⟶ Y // y ≫ f = x}

lemma labels_finite (f : Y ⟶ X) [IsFinite f] (x : sp K ⟶ X) :
    Finite (Labels f x) := by
  let W := pullback f x
  have : IsAffine W := isAffine_of_isAffineHom (pullback.snd f x)
  let C := Γ(W,⊤)
  let q := W.isoSpec.inv ≫ pullback.snd f x
  let r := Spec.preimage q
  let := r.hom.toAlgebra
  have : Module.Finite K C := (IsFinite.SpecMap_iff r).mp (by rw [Spec.map_preimage]; infer_instance)
  let v (u : Labels f x) := pullback.lift u.val (𝟙 _) (show u.val ≫ f = 𝟙 _ ≫ x by
    rw [Category.id_comp]; exact u.property)
  let g (u : Labels f x) := Spec.preimage (v u ≫ W.isoSpec.hom)
  have hg (u : Labels f x) : r ≫ g u = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage,Spec.map_preimage,Spec.map_id]
    simp [q,v]
  let enc (u : Labels f x) : C →ₐ[K] K := {
    toRingHom := (g u).hom
    commutes' a := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hg u)) a }
  apply Finite.of_injective enc
  intro u w h
  have e : g u = g w := by
    ext a
    exact DFunLike.congr_fun h a
  have e' : v u = v w := by
    apply (cancel_mono W.isoSpec.hom).mp
    exact (Spec.map_preimage _).symm.trans ((congrArg Spec.map e).trans (Spec.map_preimage _))
  exact Subtype.ext ((pullback.lift_fst ..).symm.trans
    ((congrArg (fun b => b ≫ pullback.fst f x) e').trans (pullback.lift_fst ..)))

def raiseLabel {f : Y ⟶ X} {x : sp K ⟶ X} (v : sp L ⟶ sp K) :
    Labels f x → Labels f (v ≫ x) :=
  fun y => ⟨v ≫ y.val,by rw [Category.assoc,y.property]⟩

lemma epi_field (v : sp L ⟶ sp K) : Epi v := by
  have : Surjective v := ⟨Function.surjective_to_subsingleton v⟩
  exact Flat.epi_of_flat_of_surjective v

lemma raise_inj (f : Y ⟶ X) (x : sp K ⟶ X) (v : sp L ⟶ sp K) :
    Function.Injective (raiseLabel (f := f) (x := x) v) := by
  have := epi_field v
  exact fun a b h => Subtype.ext ((cancel_epi v).mp (congrArg Subtype.val h))

def CompleteFiber (f : Y ⟶ X) (x : sp K ⟶ X) : Prop :=
  ∀ (L : Type) [Field L] [Finite L] (v : sp L ⟶ sp K),
    Function.Surjective (raiseLabel (f := f) (x := x) v)

lemma max_labels [Finite K] (f : Y ⟶ X) [IsFinite f] (x : sp K ⟶ X) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (v : sp L ⟶ sp K), CompleteFiber f (v ≫ x) := by
  classical
  let s := {d : ℕ | ∃ (L : Type) (_ : Field L) (_ : Finite L) (v : sp L ⟶ sp K),
    d = Nat.card (Labels f (v ≫ x))}
  have hn : s.Nonempty := ⟨_,K,inferInstance,inferInstance,𝟙 _,rfl⟩
  let Ω := AlgebraicClosure K
  let p := sm (algebraMap K Ω)
  have := labels_finite f (p ≫ x)
  have hb : BddAbove s := by
    refine ⟨Nat.card (Labels f (p ≫ x)),?_⟩
    rintro d ⟨L,hL,hF,v,rfl⟩
    obtain ⟨r,rfl⟩ := sm_surj v
    let := r.toAlgebra
    let e : L →ₐ[K] Ω := IsAlgClosed.lift
    let i := sm e.toRingHom
    have eq : i ≫ sm r = p := (sm_comp ..).trans ((sm_eq ..).mpr e.commutes)
    have eq' : i ≫ sm r ≫ x = p ≫ x := by rw [← Category.assoc,eq]
    rw [← eq']
    have := labels_finite f (i ≫ sm r ≫ x)
    exact Nat.card_le_card_of_injective _ (raise_inj _ _ i)
  obtain ⟨L,hL,hF,v,hv⟩ := Nat.sSup_mem hn hb
  refine ⟨L,hL,hF,v,?_⟩
  intro M _ _ u
  have := labels_finite f (v ≫ x)
  have := labels_finite f (u ≫ v ≫ x)
  apply ((raise_inj f (v ≫ x) u).bijective_of_nat_card_le _).2
  rw [← hv,← Category.assoc]
  exact le_csSup hb ⟨M,inferInstance,inferInstance,u ≫ v,rfl⟩

lemma CompleteFiber.up {f : Y ⟶ X} {x : sp K ⟶ X} (h : CompleteFiber f x) (u : sp L ⟶ sp K) :
    CompleteFiber f (u ≫ x) := by
  intro M _ _ v y
  obtain ⟨t,ht⟩ := h M (v ≫ u)
    ⟨y.val,by rw [Category.assoc];exact y.property⟩
  refine ⟨raiseLabel u t,Subtype.ext ?_⟩
  exact (Category.assoc v u t.val).symm.trans (congrArg Subtype.val ht)
end DrinfeldProduct

namespace DrinfeldProduct
variable {K L : Type} [Field K] [Field L] {X Y : Scheme.{0}}

def itr (F : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | n+1 => itr F n ≫ F

lemma itr_mul (F : X ⟶ X) (m n : ℕ) : itr F (m*n) = itr (itr F m) n := by
  have add (a b : ℕ) : itr F (a+b) = itr F a ≫ itr F b := by
    induction b with
    | zero => simp [itr]
    | succ b ih => rw [Nat.add_succ,itr,ih,itr,Category.assoc]
  induction n with
  | zero => simp [itr]
  | succ n ih => rw [Nat.mul_succ,add,ih]; rfl

lemma itr_cartesian {f : Y ⟶ X} {F : X ⟶ X} {T : Y ⟶ Y}
    (ht : IsPullback T f f F) (n : ℕ) :
    IsPullback (itr T n) f f (itr F n) := by
  induction n with
  | zero => exact IsPullback.of_id_fst
  | succ n ih => exact ih.paste_horiz ht

lemma itr_fix {F : X ⟶ X} (x : Y ⟶ X) (h : x ≫ F = x) (n : ℕ) : x ≫ itr F n = x := by
  induction n with
  | zero => simp [itr]
  | succ n ih => rw [itr,← Category.assoc,ih,h]

lemma period {f : Y ⟶ X} [IsFinite f] {F : X ⟶ X} {T : Y ⟶ Y}
    (sq : IsPullback T f f F) (x : sp K ⟶ X) (hx : x ≫ F = x) :
    ∃ n : ℕ, 0 < n ∧ ∀ y : Labels f x, y.val ≫ itr T n = y.val := by
  classical
  let g : Labels f x → Labels f x := fun y =>
    ⟨y.val ≫ T,by rw [Category.assoc,sq.w,← Category.assoc,y.property,hx]⟩
  have hi : Function.Injective g := by
    intro y z h
    exact Subtype.ext (sq.hom_ext (congrArg Subtype.val h) (y.property.trans z.property.symm))
  have := labels_finite f x
  let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi)
  have h (a : Labels f x) (n : ℕ) : a.val ≫ itr T n = ((e ^ n) a).val := by
    induction n with
    | zero => simp [itr]
    | succ n ih => rw [itr,← Category.assoc,ih,pow_succ']; rfl
  refine ⟨Nat.card (Equiv.Perm (Labels f x)),Nat.card_pos,fun a => ?_⟩
  rw [h,pow_card_eq_one']
  rfl

lemma grow [Fintype K] (n : ℕ) (hn : 0 < n) :
    ∃ (L : Type) (_ : Field L) (_ : Fintype L) (_ : sp L ⟶ sp K),
      Fintype.card L = Fintype.card K ^ n := by
  let p := ringChar K
  have : Fact (Nat.Prime p) := ⟨CharP.char_is_prime K p⟩
  have : NeZero n := ⟨hn.ne'⟩
  let L := FiniteField.Extension K p n
  let := Fintype.ofFinite L
  refine ⟨L,inferInstance,inferInstance,sm (algebraMap K L),?_⟩
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
  exact FiniteField.natCard_extension K p n

lemma complete_fixed [Fintype K] {f : Y ⟶ X} [IsFinite f] {F : X ⟶ X} {T : Y ⟶ Y}
    (sq : IsPullback T f f F) (x : sp K ⟶ X) (hx : x ≫ F = x) (hc : CompleteFiber f x) :
    ∃ (L : Type) (_ : Field L) (_ : Fintype L) (v : sp L ⟶ sp K)
      (n : ℕ), Fintype.card L = Fintype.card K ^ n ∧
      ∀ y : Labels f (v ≫ x), y.val ≫ itr T n = y.val := by
  obtain ⟨n,hn,he⟩ := period sq x hx
  obtain ⟨L,hL,hF,v,hv⟩ := grow (K := K) n hn
  refine ⟨L,hL,hF,v,n,hv,fun y => ?_⟩
  obtain ⟨a,rfl⟩ := hc L v y
  change (v ≫ a.val) ≫ itr T n = v ≫ a.val
  rw [Category.assoc,he]
end DrinfeldProduct

namespace DrinfeldProduct
variable {X U V : Scheme.{0}} {k K : Type} [Field k] [Field K]

def SmallMap {D : Scheme.{0}} (u : D ⟶ U) : Prop :=
  ∃ V : U.Opens, IsAffineOpen V ∧ Set.range u ⊆ V

def PowerMap (F : U ⟶ U) (q : ℕ) : Prop :=
  ∀ (A : Type) [CommRing A] (u : sp A ⟶ U), SmallMap u →
    ∀ v : A →+* A, (∀ a, v a = a ^ q) → sm v ≫ u = u ≫ F

lemma point_small (u : sp K ⟶ U) : SmallMap u := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (sp K))
  obtain ⟨V,hV,hx,_⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := u x) (by simp)
  refine ⟨V,hV,?_⟩
  rintro _ ⟨y,rfl⟩
  rw [Subsingleton.elim y x]
  exact hx

lemma powerMap_of_app (F : U ⟶ U) (q : ℕ) (hb : ∀ x : U, F.base x = x)
    (h : ∀ (V : U.Opens) (a : U.presheaf.obj (Opposite.op V)),
      (F.app V) a = (U.presheaf.map (Quiver.Hom.op (CategoryTheory.homOfLE (fun x hx => by
        change x ∈ V.1
        rw [← hb x]
        exact hx)))) (a ^ q)) : PowerMap F q := by
  intro A _ u hu v hv
  obtain ⟨V,hV,hvu⟩ := hu
  have le : V ≤ F ⁻¹ᵁ V := fun x hx => by change F.base x ∈ V; rw [hb]; exact hx
  let r := F.appLE V V le
  have hr (x : Γ(U,V)) : r x = x ^ q := by
    simp only [r,Scheme.Hom.appLE,CommRingCat.comp_apply,h]
    rw [← CommRingCat.comp_apply,← Functor.map_comp]
    change (U.presheaf.map (𝟙 (Opposite.op V))) (x ^ q) = x ^ q
    rw [U.presheaf.map_id]
    rfl
  have hs : Set.range u ⊆ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hvu
  obtain ⟨t,ht⟩ := sm_surj (B := A) (A := Γ(U,V)) (IsOpenImmersion.lift hV.fromSpec u hs)
  have e : sm t ≫ hV.fromSpec = u := by rw [ht,IsOpenImmersion.lift_fac]
  have a : sm v ≫ sm t = sm t ≫ Spec.map r := by
    change sm v ≫ sm t = sm t ≫ sm r.hom
    rw [sm_comp,sm_comp,sm_eq]
    intro x
    change v (t x) = t (r x)
    rw [hr,hv,map_pow]
  rw [← e,← Category.assoc,a,Category.assoc,
    show Spec.map r ≫ hV.fromSpec = hV.fromSpec ≫ F from
      IsAffineOpen.SpecMap_appLE_fromSpec F hV hV le,Category.assoc]

lemma powerMap_itr {F : U ⟶ U} {q : ℕ} (hp : PowerMap F q) (n : ℕ)
    {A : Type} [CommRing A] (u : sp A ⟶ U) (hu : SmallMap u)
    (v : A →+* A) (hv : ∀ a, v a = a ^ q) :
    sm (v ^ n) ≫ u = u ≫ itr F n := by
  induction n with
  | zero =>
    rw [pow_zero,itr,Category.comp_id]
    change Spec.map (𝟙 (CommRingCat.of A)) ≫ u = u
    rw [Spec.map_id,Category.id_comp]
  | succ n ih =>
    have e : v ^ (n+1) = (v ^ n).comp v := pow_succ _ _
    calc
      _ = (sm (v ^ n) ≫ sm v) ≫ u := by rw [sm_comp v (v ^ n),e]
      _ = _ := by rw [Category.assoc,hp _ u hu v hv,← Category.assoc,ih,Category.assoc]; rfl

lemma powerMap_large [Fintype k] (p : U ⟶ sp k) {F : U ⟶ U} (hp : PowerMap F (Fintype.card k)) (n : ℕ) :
    PowerMap (itr F n) (Fintype.card k ^ n) := by
  intro A _ u hu v hv
  obtain ⟨W,hW,hsub⟩ := hu
  let r := Spec.preimage (u ≫ p)
  let := r.hom.toAlgebra
  let a := (FiniteField.frobeniusAlgHom k A).toRingHom
  have eq (i : ℕ) (b : A) : (a ^ i) b = b ^ (Fintype.card k ^ i) := by
    induction i with
    | zero => simp
    | succ i hi =>
      rw [pow_succ']
      change ((a ^ i) b) ^ Fintype.card k = _
      rw [hi,pow_succ,pow_mul]
  have e : v = a ^ n := RingHom.ext fun b => (hv b).trans (eq n b).symm
  rw [e]
  exact powerMap_itr hp n u ⟨W,hW,hsub⟩ a (fun _ => rfl)

lemma fix_first [Fintype K] {F : U ⟶ U} (hp : PowerMap F (Fintype.card K))
    (u : sp K ⟶ U) : u ≫ F = u := by
  rw [← hp _ u (point_small u) (RingHom.id K) (fun x => (FiniteField.pow_card x).symm)]
  change Spec.map (𝟙 (CommRingCat.of K)) ≫ u = u
  rw [Spec.map_id,Category.id_comp]
end DrinfeldProduct

namespace DrinfeldProduct
variable {k K : Type} [Field k] [Field K] {X Y U V : Scheme.{0}}

lemma finite_source [Finite k] (r : sp K ⟶ sp k) [LocallyOfFiniteType r] : Finite K := by
  obtain ⟨g,rfl⟩ := sm_surj r
  have : IsFinite (sm g) := isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  let := g.toAlgebra
  have : Module.Finite k K := (IsFinite.SpecMap_iff (CommRingCat.ofHom g)).mp inferInstance
  exact Module.finite_of_finite k

lemma some_point [Finite k] (p : X ⟶ sp k) [LocallyOfFiniteType p] [Nonempty X] :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : sp K ⟶ X), True := by
  have := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨z,_,hz⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X)) isClosed_univ.isLocallyClosed
  have := isClosed_singleton_iff_isClosedImmersion.mp hz
  exact ⟨X.residueField z,inferInstance,finite_source (X.fromSpecResidueField z ≫ p),
    X.fromSpecResidueField z,trivial⟩

lemma field_card [Fintype k] [Fintype K] (r : sp K ⟶ sp k) :
    ∃ j : ℕ, 0 < j ∧ Fintype.card k ^ j = Fintype.card K := by
  let := (Spec.preimage r).hom.toAlgebra
  exact ⟨Module.finrank k K,Module.finrank_pos,Module.card_eq_pow_finrank.symm⟩

lemma iter_left {F : X ⟶ X} {G : U ⟶ U} (p : X ⟶ U)
    (h : F ≫ p = p ≫ G) (m : ℕ) : itr F m ≫ p = p ≫ itr G m := by
  induction m with
  | zero => simp [itr]
  | succ m ih => rw [itr,Category.assoc,h,← Category.assoc,ih,Category.assoc]; rfl

lemma prepare [Fintype k] (p : U ⟶ sp k) (q : V ⟶ sp k) [Nonempty U] [Nonempty V]
    [LocallyOfFiniteType p] [LocallyOfFiniteType q]
    (F : pullback p q ⟶ pullback p q) (G : U ⟶ U) (hp : PowerMap G (Fintype.card k))
    (h₁ : F ≫ pullback.fst p q = pullback.fst p q ≫ G)
    (h₂ : F ≫ pullback.snd p q = pullback.snd p q)
    (f : Y ⟶ pullback p q) [IsFinite f] (T : Y ⟶ Y) (hs : IsPullback T f f F) :
    ∃ (L : Type) (_ : Field L) (_ : Fintype L) (x : sp L ⟶ pullback p q)
      (m : ℕ), Fintype.card k ^ m = Fintype.card L ∧ CompleteFiber f x ∧
      ∀ y : Labels f x, y.val ≫ itr T m = y.val := by
  obtain ⟨E,hE,hEf,x,_⟩ := some_point (pullback.fst p q ≫ p)
  obtain ⟨K,hK,hKf,v,hc⟩ := max_labels f x
  let := Fintype.ofFinite K
  let a := v ≫ x
  obtain ⟨j,hj,he⟩ := field_card (a ≫ pullback.fst p q ≫ p)
  have h : PowerMap (itr G j) (Fintype.card K) := he ▸ powerMap_large p hp j
  have e : a ≫ itr F j = a := by
    apply pullback.hom_ext
    · rw [Category.assoc,iter_left _ h₁,← Category.assoc]
      exact fix_first h _
    · have aux (n : ℕ) : itr F n ≫ pullback.snd p q = pullback.snd p q := by
        induction n with
        | zero => simp [itr]
        | succ n ih => rw [itr,Category.assoc,h₂,ih]
      rw [Category.assoc,aux]
  obtain ⟨L,hL,hLf,w,n,hn,hfix⟩ := complete_fixed (itr_cartesian hs j) a e hc
  refine ⟨L,hL,hLf,w ≫ a,j*n,?_,hc.up w,?_⟩
  · rw [pow_mul,he,hn]
  · rw [itr_mul]; exact hfix
end DrinfeldProduct

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace DrinfeldProduct
variable {k L : Type} [Field k] [Field L] {W X Y Z : Scheme.{0}}

lemma same_at [PreconnectedSpace Z] (f : Y ⟶ X) [Etale f] [IsFinite f] (a b : Z ⟶ Y)
    (e : a ≫ f = b ≫ f) (r : W ⟶ Z) [Nonempty W] (h : r ≫ a = r ≫ b) : a = b := by
  let t := pullback.lift a b e
  have hcl : IsClopen (Set.range (pullback.diagonal f)) :=
    ⟨(pullback.diagonal f).isClosedEmbedding.isClosed_range,
      (pullback.diagonal f).isOpenEmbedding.isOpen_range⟩
  have g : (r ≫ a) ≫ pullback.diagonal f = r ≫ t := by
    apply pullback.hom_ext <;> simp [t,h]
  obtain ⟨w⟩ := (inferInstance : Nonempty W)
  have h₀ : (t ⁻¹' Set.range (pullback.diagonal f)).Nonempty :=
    ⟨r w, (r ≫ a) w,by rw [← Scheme.Hom.comp_apply,g];rfl⟩
  have sub : Set.range t ⊆ Set.range (pullback.diagonal f) := by
    rintro _ ⟨x,rfl⟩
    exact show x ∈ t ⁻¹' Set.range (pullback.diagonal f) by rw [(hcl.preimage t.continuous).eq_univ h₀];trivial
  have gl := IsOpenImmersion.lift_fac (pullback.diagonal f) t sub
  have eq (c : pullback f f ⟶ Y) (hc : pullback.diagonal f ≫ c = 𝟙 Y) :
      t ≫ c = IsOpenImmersion.lift (pullback.diagonal f) t sub := by
    exact (congrArg (fun u => u ≫ c) gl).symm.trans (by rw [Category.assoc,hc,Category.comp_id])
  exact (pullback.lift_fst a b e).symm.trans ((eq _ (pullback.diagonal_fst f)).trans
    ((eq _ (pullback.diagonal_snd f)).symm.trans (pullback.lift_snd a b e)))

lemma split_labels [Finite L] (f : Y ⟶ X) [IsFinite f] [Etale f]
    (π : Z ⟶ X) (x : sp L ⟶ X) (r : sp L ⟶ Z) (hr : r ≫ π = x)
    (hc : CompleteFiber f x)
    (h : ∀ y : Labels f x, ∃ t : Z ⟶ Y, t ≫ f = π ∧ r ≫ t = y.val)
    (o : sp L) :
    SplitAt (pullback.snd f π) (Nat.card (Labels f x)) (r o) := by
  classical
  let P := pullback.fst f π
  let Q := pullback.snd f π
  have := labels_finite f x
  let e := (Finite.equivFin (Labels f x)).symm
  choose t ht ht' using h
  let s (y : Labels f x) := pullback.lift (t y) (𝟙 _) ((ht y).trans (Category.id_comp π).symm)
  have hq (y : Labels f x) : s y ≫ Q = 𝟙 _ := pullback.lift_snd ..
  have hP (y : Labels f x) : s y ≫ P = t y := pullback.lift_fst ..
  have ho (y : Labels f x) := section_open Q (s y) (hq y)
  have hq' (y : Labels f x) (a : Z) : Q (s y a) = a := by rw [← Scheme.Hom.comp_apply,hq];rfl
  refine ⟨fun i => s (e i) (r o),fun i => hq' _ _,?_,?_,fun i => ?_⟩
  · intro i j hij
    let a := r ≫ s (e i)
    let b := r ≫ s (e j)
    have eq : a ≫ Q = b ≫ Q := by simp [a,b,hq]
    have hre : a o ∈ Set.range (s (e i)) := ⟨r o,rfl⟩
    have hrb : b o ∈ Set.range (s (e i)) := ⟨r o,hij⟩
    have gh : a = b := by
      let v := pullback.lift a b eq
      have hm : Mono (s (e i) ≫ Q) := by rw [hq]; infer_instance
      have hsub : Set.range v ⊆ Set.range (pullback.diagonal Q) := by
        rintro _ ⟨w,rfl⟩
        rw [Subsingleton.elim w o]
        exact branch_eq Q (s (e i)) a b eq hre hrb
      have hg := IsOpenImmersion.lift_fac (pullback.diagonal Q) v hsub
      have aux (c : pullback Q Q ⟶ pullback f π) (hc' : pullback.diagonal Q ≫ c = 𝟙 _) :
          v ≫ c = IsOpenImmersion.lift (pullback.diagonal Q) v hsub := by
        exact (congrArg (fun u => u ≫ c) hg).symm.trans (by rw [Category.assoc,hc',Category.comp_id])
      exact (pullback.lift_fst a b eq).symm.trans ((aux _ (pullback.diagonal_fst Q)).trans
        ((aux _ (pullback.diagonal_snd Q)).symm.trans (pullback.lift_snd a b eq)))
    apply e.injective
    apply Subtype.ext
    simpa only [a,b,Category.assoc,hP,ht'] using congrArg (fun u => u ≫ P) gh
  · intro w hw
    obtain ⟨u,hu,hu'⟩ := Scheme.Pullback.exists_preimage_pullback w o (show Q w = r o from hw)
    let B := pullback Q r
    let a := pullback.fst Q r
    let b := pullback.snd Q r
    have hf : IsFinite b := inferInstance
    have hj : JacobsonSpace B := LocallyOfFiniteType.jacobsonSpace b
    have huu : IsClosed {u} := by
      have : IsLocallyArtinian B := IsLocallyArtinian.of_locallyQuasiFinite b
      exact isClosed_discrete _
    let j := B.fromSpecResidueField u
    have : IsClosedImmersion j := isClosed_singleton_iff_isClosedImmersion.mp huu
    have : Finite (B.residueField u) := finite_source (j ≫ b)
    have he : (j ≫ a ≫ P) ≫ f = (j ≫ b) ≫ x := by
      rw [Category.assoc,Category.assoc,show P ≫ f = Q ≫ π from pullback.condition,
        ← Category.assoc a,show a ≫ Q = b ≫ r from pullback.condition,Category.assoc,hr,Category.assoc]
    obtain ⟨y,hy⟩ := hc (B.residueField u) (j ≫ b) ⟨_,he⟩
    obtain ⟨i,rfl⟩ := e.surjective y
    have he' : (j ≫ b) ≫ r ≫ s (e i) = j ≫ a := by
      apply pullback.hom_ext
      · change ((j ≫ b) ≫ r ≫ s (e i)) ≫ P = (j ≫ a) ≫ P
        rw [Category.assoc (j ≫ b),Category.assoc r,hP,ht',Category.assoc j a]
        exact congrArg Subtype.val hy
      · change ((j ≫ b) ≫ r ≫ s (e i)) ≫ Q = (j ≫ a) ≫ Q
        simp only [Category.assoc,hq,Category.comp_id,show a ≫ Q = b ≫ r from pullback.condition]
    obtain ⟨c⟩ := (inferInstance : Nonempty (Spec (B.residueField u)))
    refine ⟨i,?_⟩
    simpa only [j,Scheme.Hom.comp_apply,Scheme.fromSpecResidueField_apply,
      show a u = w from hu,show b u = o from hu'] using
      congrArg (fun v : Spec (B.residueField u) ⟶ pullback f π => v c) he'
  · exact ⟨Z,s (e i),ho _,by rw [hq];infer_instance,r o,rfl⟩
end DrinfeldProduct

namespace DrinfeldProduct
variable {k L : Type} [Field k] [Field L] {X Y Z U : Scheme.{0}}

lemma fields [Finite k] [Finite L] (r : sp L ⟶ sp k) : IsFinite r ∧ Etale r := by
  obtain ⟨t,rfl⟩ := sm_surj r
  let := t.toAlgebra
  have : Module.Finite k L := Module.Finite.of_finite
  have : Algebra.FormallyEtale k L := Algebra.FormallyEtale.of_isSeparable _ _
  have : Algebra.FinitePresentation k L := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale k L := {}
  exact ⟨(IsFinite.SpecMap_iff (CommRingCat.ofHom t)).mpr (inferInstanceAs (Module.Finite k L)),
    (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom t)).mpr (inferInstanceAs (Algebra.Etale k L))⟩

lemma piece (q : Z ⟶ sp L) [Smooth q] (b : sp L ⟶ Z) :
    ∃ (C : Scheme.{0}) (i : C ⟶ Z) (v : sp L ⟶ C),
      IsOpenImmersion i ∧ IsFinite i ∧ ConnectedSpace C ∧ v ≫ i = b := by
  obtain ⟨o⟩ := (inferInstance : Nonempty (sp L))
  let P : Z.Opens := ⟨irreducibleComponent (b o),(smooth_component q (b o)).2⟩
  have hf : IsClosedImmersion P.ι := IsClosedImmersion.of_isPreimmersion _
    (by rw [Scheme.Opens.range_ι];exact isClosed_irreducibleComponent)
  have hc : ConnectedSpace (P : Scheme) :=
    isConnected_iff_connectedSpace.mp (isIrreducible_irreducibleComponent.isConnected)
  have h : Set.range b ⊆ Set.range P.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x o]
    exact mem_irreducibleComponent
  exact ⟨_,P.ι,IsOpenImmersion.lift _ _ h,inferInstance,inferInstance,hc,IsOpenImmersion.lift_fac ..⟩

lemma pointed_axis [Finite L] [Finite k] (p : U ⟶ sp k) [Smooth p] [PreconnectedSpace U]
    (a : sp L ⟶ U) (r : sp L ⟶ sp k) (e : a ≫ p = r)
    (F : pullback p r ⟶ X) (x : sp L ⟶ X)
    (hx : pullback.lift a (𝟙 _) (e.trans (Category.id_comp _).symm) ≫ F = x)
    (f : Y ⟶ X) [Etale f] [IsFinite f] :
    ∃ (C : Scheme.{0}) (i : C ⟶ pullback p r) (v : sp L ⟶ C),
      ConnectedSpace C ∧ IsFinite (i ≫ pullback.fst p r) ∧ Etale (i ≫ pullback.fst p r) ∧
      Surjective (i ≫ pullback.fst p r) ∧ Smooth (i ≫ pullback.snd p r) ∧
      v ≫ i = pullback.lift a (𝟙 _) (e.trans (Category.id_comp _).symm) ∧
      ∀ y : Labels f x, ∃ g : C ⟶ Y, g ≫ f = i ≫ F ∧ v ≫ g = y.val := by
  have := (fields r).1
  have := (fields r).2
  have := labels_finite f x
  let t := pullback.lift a (𝟙 _) (e.trans (Category.id_comp _).symm)
  obtain ⟨o⟩ := (inferInstance : Nonempty (sp L))
  obtain ⟨D,j,b,hj,hj',hD,he⟩ := piece (pullback.snd p r) t
  obtain ⟨W,l,c,s,hl,hl',_,hc,hs⟩ := pointed_arm b o (j ≫ F) f
    (fun y : Labels f x => y.val)
    (fun y => by rw [← Category.assoc,he]; exact y.property.trans hx.symm)
  obtain ⟨C,u,v,hu,hu',hC,hv⟩ := piece (l ≫ j ≫ pullback.snd p r) c
  let i := u ≫ l ≫ j
  refine ⟨C,i,v,hC,?_,?_,?_,?_,?_,?_⟩
  · dsimp [i];infer_instance
  · dsimp [i];infer_instance
  · dsimp [i]; exact onto_of_point _ (v o)
  · simp only [i,Category.assoc]; infer_instance
  · dsimp [i]; rw [← Category.assoc,hv,← Category.assoc,hc,he]
  · intro y
    obtain ⟨h₁,h₂⟩ := hs y
    exact ⟨u ≫ s y, by simp only [i,Category.assoc,h₁], by rw [← Category.assoc,hv,h₂]⟩
end DrinfeldProduct

namespace DrinfeldProduct
variable {k L : Type} [Field k] [Field L] {C U : Scheme.{0}}

lemma chart (p : C ⟶ sp L) [Smooth p] [ConnectedSpace C] (v : sp L ⟶ C) (e : v ≫ p = 𝟙 _)
    (a : C ⟶ U) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra L A) (_ : IsDomain A)
      (_ : Algebra.FiniteType L A) (j : sp A ⟶ C) (b : A →ₐ[L] L),
      IsOpenImmersion j ∧ SmallMap (j ≫ a) ∧ j ≫ p = sm (algebraMap L A) ∧
      sm b.toRingHom ≫ j = v := by
  have := smooth_integral p
  obtain ⟨o⟩ := (inferInstance : Nonempty (sp L))
  obtain ⟨W,hW,hw,_⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := a (v o)) (by simp)
  obtain ⟨V,hV,hv,hsub⟩ := exists_isAffineOpen_mem_and_subset (U := a ⁻¹ᵁ W) (x := v o) hw
  let j := hV.fromSpec
  let A := Γ(C,V)
  have : Nonempty V := ⟨⟨v o,hv⟩⟩
  have : IsDomain A := inferInstanceAs (IsDomain Γ(C,V))
  obtain ⟨r,hr⟩ := sm_surj (B := A) (A := L) (j ≫ p)
  let := r.toAlgebra
  have : LocallyOfFiniteType (sm r) := by rw [hr];infer_instance
  have : Algebra.FiniteType L A :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := CommRingCat.ofHom r)).mp
      inferInstance
  have h : Set.range v ⊆ Set.range j := by
    rw [hV.range_fromSpec]
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x o]
    exact hv
  obtain ⟨b,hb⟩ := sm_surj (A := A) (B := L) (IsOpenImmersion.lift j v h)
  have hbj : sm b ≫ j = v := by rw [hb,IsOpenImmersion.lift_fac]
  have hbr : sm (b.comp r) = sm (RingHom.id L) := by
    rw [← sm_comp,hr,← Category.assoc,hbj,e]
    exact (Spec.map_id _).symm
  let b' : A →ₐ[L] L := { toRingHom := b, commutes' := (sm_eq ..).mp hbr }
  refine ⟨A,inferInstance,inferInstance,inferInstance,inferInstance,j,b',inferInstance,
    ⟨W,hW,?_⟩,hr.symm,hbj⟩
  rintro _ ⟨x,rfl⟩
  have hx : j x ∈ Set.range j := ⟨x,rfl⟩
  rw [hV.range_fromSpec] at hx
  exact hsub hx
end DrinfeldProduct

namespace DrinfeldProduct
open scoped TensorProduct
variable {A B L : Type} [CommRing A] [CommRing B] [Field L] [Algebra L A] [Algebra L B]

abbrev left (L A B : Type) [Field L] [CommRing A] [CommRing B] [Algebra L A] [Algebra L B] :
    sp (A ⊗[L] B) ⟶ sp A :=
  sm (Algebra.TensorProduct.includeLeft : A →ₐ[L] A ⊗[L] B).toRingHom

abbrev right (L A B : Type) [Field L] [CommRing A] [CommRing B] [Algebra L A] [Algebra L B] :
    sp (A ⊗[L] B) ⟶ sp B :=
  sm (Algebra.TensorProduct.includeRight : B →ₐ[L] A ⊗[L] B).toRingHom

abbrev st (L A : Type) [Field L] [CommRing A] [Algebra L A] := sm (algebraMap L A)

lemma tensor_sq (L A B : Type) [Field L] [CommRing A] [CommRing B] [Algebra L A] [Algebra L B] :
    IsPullback (left L A B) (right L A B) (st L A) (st L B) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct L A B)

lemma pt_st (a : A →ₐ[L] L) : sm a.toRingHom ≫ st L A = 𝟙 _ := by
  rw [sm_comp]
  have e : a.toRingHom.comp (algebraMap L A) = RingHom.id L := RingHom.ext a.commutes
  rw [e]; exact Spec.map_id _

lemma st_id : st L L = 𝟙 _ := Spec.map_id _

lemma section_pt (a : A →ₐ[L] L) (b : B →ₐ[L] L) :
    ∃ v : sp L ⟶ sp (A ⊗[L] B), v ≫ left L A B = sm a.toRingHom ∧
      v ≫ right L A B = sm b.toRingHom := by
  let sq := tensor_sq L A B
  let v := sq.lift (sm a.toRingHom) (sm b.toRingHom) ((pt_st a).trans (pt_st b).symm)
  exact ⟨v,by simp [v],by simp [v]⟩

lemma redR_left (b : B →ₐ[L] L) :
    sm (redR L (A := A) b).toRingHom ≫ left L A B = left L A L := by
  rw [sm_comp,sm_eq]
  intro x
  change redR L b (x ⊗ₜ[L] (1 : B)) = _
  simp [redR]

lemma redL_right (a : A →ₐ[L] L) :
    sm (redL L (B := B) a).toRingHom ≫ right L A B = right L L B := by
  rw [sm_comp,sm_eq]
  intro x
  change redL L a ((1 : A) ⊗ₜ[L] x) = _
  simp [redL]

lemma redR_right (b : B →ₐ[L] L) :
    sm (redR L (A := A) b).toRingHom ≫ right L A B = right L A L ≫ sm b.toRingHom := by
  rw [sm_comp,sm_comp,sm_eq]
  intro x
  change redR L b ((1 : A) ⊗ₜ[L] x) = (1 : A) ⊗ₜ[L] b x
  simp [redR]

lemma redL_left (a : A →ₐ[L] L) :
    sm (redL L (B := B) a).toRingHom ≫ left L A B = left L L B ≫ sm a.toRingHom := by
  rw [sm_comp,sm_comp,sm_eq]
  intro x
  change redL L a (x ⊗ₜ[L] (1 : B)) = a x ⊗ₜ[L] (1 : B)
  simp [redL]

lemma lr : left L A L ≫ st L A = right L A L := by
  simpa only [st_id,Category.comp_id] using (tensor_sq L A L).w
lemma rl : right L L B ≫ st L B = left L L B := by
  simpa only [st_id,Category.comp_id] using (tensor_sq L L B).w.symm

variable [Fintype L]
abbrev fr (L A : Type) [Field L] [Fintype L] [CommRing A] [Algebra L A] :=
  sm (FiniteField.frobeniusAlgHom L A).toRingHom

lemma frob_left :
    sm (FrobL L).toRingHom ≫ left L A B = left L A B ≫ fr L A := by
  rw [sm_comp,sm_comp,sm_eq]
  intro x
  change FrobL L (x ⊗ₜ[L] (1 : B)) = (x ^ Fintype.card L) ⊗ₜ[L] (1 : B)
  simp [FrobL]

lemma frob_right :
    sm (FrobL L).toRingHom ≫ right L A B = right L A B := by
  rw [sm_comp,sm_eq]
  intro x
  change FrobL L ((1 : A) ⊗ₜ[L] x) = (1 : A) ⊗ₜ[L] x
  simp [FrobL]

lemma fr_st : fr L A ≫ st L A = st L A := by
  rw [sm_comp,sm_eq]
  exact (FiniteField.frobeniusAlgHom L A).commutes

lemma redR_left_assoc (b : B →ₐ[L] L) {W : Scheme.{0}} (t : sp A ⟶ W) :
    sm (redR L (A := A) b).toRingHom ≫ left L A B ≫ t = left L A L ≫ t := by
  rw [← Category.assoc,redR_left]

lemma redL_right_assoc (a : A →ₐ[L] L) {W : Scheme.{0}} (t : sp B ⟶ W) :
    sm (redL L (B := B) a).toRingHom ≫ right L A B ≫ t = right L L B ≫ t := by
  rw [← Category.assoc,redL_right]

lemma redR_right_assoc (b : B →ₐ[L] L) {W : Scheme.{0}} (t : sp B ⟶ W) :
    sm (redR L (A := A) b).toRingHom ≫ right L A B ≫ t = right L A L ≫ sm b.toRingHom ≫ t := by
  rw [← Category.assoc,redR_right,Category.assoc]

lemma redL_left_assoc (a : A →ₐ[L] L) {W : Scheme.{0}} (t : sp A ⟶ W) :
    sm (redL L (B := B) a).toRingHom ≫ left L A B ≫ t = left L L B ≫ sm a.toRingHom ≫ t := by
  rw [← Category.assoc,redL_left,Category.assoc]

lemma lr_assoc {W : Scheme.{0}} (t : sp L ⟶ W) :
    left L A L ≫ st L A ≫ t = right L A L ≫ t := by
  rw [← Category.assoc,lr]

lemma rl_assoc {W : Scheme.{0}} (t : sp L ⟶ W) :
    right L L B ≫ st L B ≫ t = left L L B ≫ t := by
  rw [← Category.assoc,rl]

lemma frob_left_assoc {W : Scheme.{0}} (t : sp A ⟶ W) :
    sm (FrobL L).toRingHom ≫ left L A B ≫ t = left L A B ≫ fr L A ≫ t := by
  rw [← Category.assoc,frob_left,Category.assoc]

lemma frob_right_assoc {W : Scheme.{0}} (t : sp B ⟶ W) :
    sm (FrobL L).toRingHom ≫ right L A B ≫ t = right L A B ≫ t := by
  rw [← Category.assoc,frob_right]

lemma fr_st_assoc {W : Scheme.{0}} (t : sp L ⟶ W) :
    fr L A ≫ st L A ≫ t = st L A ≫ t := by
  rw [← Category.assoc,fr_st]

lemma pt_fr (a : A →ₐ[L] L) : sm a.toRingHom ≫ fr L A = sm a.toRingHom := by
  rw [sm_comp,sm_eq]
  intro x
  change a (x ^ Fintype.card L) = a x
  rw [map_pow,FiniteField.pow_card]
end DrinfeldProduct

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace DrinfeldProduct
variable {U V S C D Y : Scheme.{0}} {L : Type} [Field L]
    {A B : Type} [CommRing A] [CommRing B] [Algebra L A] [Algebra L B]

lemma open_product {R : Scheme.{0}} (p : U ⟶ S) (q : V ⟶ S)
    (a : C ⟶ U) (b : D ⟶ V) [IsOpenImmersion a] [IsOpenImmersion b]
    (r : R ⟶ S) [Etale r] (u : C ⟶ R) (v : D ⟶ R)
    (ha : u ≫ r = a ≫ p) (hb : v ≫ r = b ≫ q) :
    ∃ j : pullback u v ⟶ pullback p q, IsOpenImmersion j ∧
      j ≫ pullback.fst p q = pullback.fst u v ≫ a ∧
      j ≫ pullback.snd p q = pullback.snd u v ≫ b := by
  let i := pullback.map u v (u ≫ r) (v ≫ r) (𝟙 _) (𝟙 _) r
    (Category.id_comp _).symm (Category.id_comp _).symm
  let l := pullback.map (u ≫ r) (v ≫ r) p q a b (𝟙 _)
    ((Category.comp_id _).trans ha) ((Category.comp_id _).trans hb)
  have : IsOpenImmersion i := MorphismProperty.of_isPullback
    (pullback_map_diagonal_isPullback u v r) (inferInstanceAs (IsOpenImmersion (pullback.diagonal r)))
  refine ⟨i ≫ l,inferInstance,?_,?_⟩ <;> simp [i,l,pullback.map]

lemma rectangle (p : C ⟶ S) (q : D ⟶ S) (r : sp L ⟶ S) [Etale r]
    (a : sp A ⟶ C) (b : sp B ⟶ D) [IsOpenImmersion a] [IsOpenImmersion b]
    (ha : st L A ≫ r = a ≫ p) (hb : st L B ≫ r = b ≫ q) :
    ∃ j : sp (A ⊗[L] B) ⟶ pullback p q, IsOpenImmersion j ∧
      j ≫ pullback.fst p q = left L A B ≫ a ∧ j ≫ pullback.snd p q = right L A B ≫ b := by
  obtain ⟨i,hi,hi₁,hi₂⟩ := open_product p q a b r _ _ ha hb
  let e := (tensor_sq L A B).isoPullback
  refine ⟨e.hom ≫ i,inferInstance,?_,?_⟩
  · rw [Category.assoc,hi₁,← Category.assoc]
    exact congrArg (fun z => z ≫ a) (tensor_sq L A B).isoPullback_hom_fst
  · rw [Category.assoc,hi₂,← Category.assoc]
    exact congrArg (fun z => z ≫ b) (tensor_sq L A B).isoPullback_hom_snd

lemma cross_pt (e : A →ₐ[L] L) (b : B →ₐ[L] L) :
    ∃ v : sp L ⟶ sp (A ⊗[L] B), v ≫ left L A B = sm e.toRingHom ∧
      v ≫ right L A B = sm b.toRingHom ∧
      ∃ w : sp L ⟶ sp (A ⊗[L] L), w ≫ left L A L = sm e.toRingHom ∧
        w ≫ sm (redR L b).toRingHom = v := by
  obtain ⟨w,hw,hw'⟩ := section_pt e (AlgHom.id L L)
  have hh : w ≫ right L A L = 𝟙 _ := hw'.trans (Spec.map_id _)
  exact ⟨w ≫ sm (redR L b).toRingHom,
    by rw [Category.assoc,redR_left,hw],
    by rw [Category.assoc,redR_right,← Category.assoc,hh,Category.id_comp],w,hw,rfl⟩

end DrinfeldProduct
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace DrinfeldProduct
variable {k L M : Type} [Field k] [Fintype k] [Field L] [Finite L] [Field M]

lemma conjugate (r : sp L ⟶ sp k) (u v : sp M ⟶ sp L) (e : u ≫ r = v ≫ r) :
    ∃ (n : ℕ) (t : L →+* L), (∀ a, t a = a ^ (Fintype.card k ^ n)) ∧ u ≫ sm t = v := by
  obtain ⟨i,rfl⟩ := sm_surj r
  obtain ⟨j,rfl⟩ := sm_surj u
  obtain ⟨l,rfl⟩ := sm_surj v
  let := i.toAlgebra
  let := j.toAlgebra
  let := (j.comp i).toAlgebra
  have : IsScalarTower k L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [sm_comp,sm_comp,sm_eq] at e
  let g : L →ₐ[k] M := {toRingHom := l,commutes' := fun x => (e x).symm}
  let a : L →ₐ[k] L := g.restrictNormal L
  obtain ⟨n,hn⟩ := (FiniteField.bijective_frobeniusAlgHom_pow k L).2 a
  refine ⟨n.val,a.toRingHom,fun x => ?_,?_⟩
  · change a x = _
    rw [← hn,AlgHom.coe_pow,FiniteField.coe_frobeniusAlgHom,pow_iterate]
  · rw [sm_comp,sm_eq]
    exact fun x => g.restrictNormal_commutes L x

variable {C D U V Y : Scheme.{0}} {A : Type} [CommRing A]
lemma push_left (P : C ⟶ sp k) (Q : D ⟶ sp k) (j : sp A ⟶ C)
    [IsOpenImmersion j] (a : sp L ⟶ sp A) (b : sp L ⟶ D)
    (r : sp L ⟶ sp k) (er : a ≫ j ≫ P = r) (eb : b ≫ Q = r)
    (o : sp L) (z₀ : sp L ⟶ pullback P Q)
    (e₁ : z₀ ≫ pullback.fst P Q = a ≫ j) (e₂ : z₀ ≫ pullback.snd P Q = b)
    (p : U ⟶ sp k) (q : V ⟶ sp k) (c : C ⟶ U) (d : D ⟶ V)
    (π : pullback P Q ⟶ pullback p q)
    (h₁ : π ≫ pullback.fst p q = pullback.fst P Q ≫ c)
    (h₂ : π ≫ pullback.snd p q = pullback.snd P Q ≫ d)
    (f : Y ⟶ pullback p q) [Etale f]
    (F : pullback p q ⟶ pullback p q) (G : U ⟶ U)
    (hG : PowerMap G (Fintype.card k)) (hj : SmallMap (j ≫ c))
    (hP : F ≫ pullback.fst p q = pullback.fst p q ≫ G)
    (hQ : F ≫ pullback.snd p q = pullback.snd p q)
    (T : Y ⟶ Y) (hs : IsPullback T f f F) (N : ℕ)
    (h : SplitAt (pullback.snd f π) N (z₀ o))
    (m : sp M ⟶ pullback P Q) (u v : sp M ⟶ sp L)
    (hm₁ : m ≫ pullback.fst P Q = u ≫ a ≫ j) (hm₂ : m ≫ pullback.snd P Q = v ≫ b)
    (x : sp M) : SplitAt (pullback.snd f π) N (m x) := by
  have eq : u ≫ r = v ≫ r := by
    have eq' := congrArg (fun e => m ≫ e) (pullback.condition (f := P) (g := Q))
    change m ≫ _ ≫ P = m ≫ _ ≫ Q at eq'
    rw [← Category.assoc,hm₁,← Category.assoc m,hm₂] at eq'
    simpa only [Category.assoc,er,eb] using eq'
  obtain ⟨n,t,ht,hv⟩ := conjugate r u v eq
  let i := Spec.preimage (j ≫ P)
  let := i.hom.toAlgebra
  let R := j ≫ P
  let σ := (FiniteField.frobeniusAlgHom k A).toRingHom
  let s := sm (σ ^ n)
  have hσ : s ≫ R = R := by
    have eq₀ : R = st k A := (Spec.map_preimage _).symm
    have hh : sm σ ≫ R = R := by rw [eq₀];exact fr_st
    have aux (l : ℕ) : sm (σ ^ l) ≫ R = R := by
      induction l with
      | zero =>
        change Spec.map (𝟙 (CommRingCat.of A)) ≫ R = R
        rw [Spec.map_id,Category.id_comp]
      | succ l ih =>
        have he : σ ^ (l+1) = (σ ^ l).comp σ := pow_succ .. 
        rw [he,← sm_comp,Category.assoc,hh,ih]
    exact aux n
  have hsa : a ≫ s = sm t ≫ a := by
    obtain ⟨w,hw⟩ := sm_surj a
    change a ≫ sm (σ ^ n) = sm t ≫ a
    rw [← hw,sm_comp,sm_comp,sm_eq]
    intro y
    change w ((σ ^ n) y) = t (w y)
    rw [ht,RingHom.coe_pow]
    change w ((fun x : A => x ^ Fintype.card k)^[n] y) = _
    rw [pow_iterate,map_pow]
  let l := pullback.fst R Q
  let g := pullback.snd R Q
  let I := pullback.map R Q P Q j (𝟙 _) (𝟙 _) (Category.comp_id _)
    ((Category.comp_id Q).trans (Category.id_comp Q).symm)
  let J := pullback.lift (l ≫ s ≫ j) g (show (l ≫ s ≫ j) ≫ P = g ≫ Q by
    rw [Category.assoc,Category.assoc,show s ≫ j ≫ P = R from hσ];exact pullback.condition)
  have lI : I ≫ pullback.fst P Q = l ≫ j := pullback.lift_fst ..
  have gI : I ≫ pullback.snd P Q = g := (pullback.lift_snd ..).trans (Category.comp_id _)
  have lJ : J ≫ pullback.fst P Q = l ≫ s ≫ j := pullback.lift_fst ..
  have gJ : J ≫ pullback.snd P Q = g := pullback.lift_snd ..
  have hJ : J ≫ π = (I ≫ π) ≫ itr F n := by
    apply pullback.hom_ext
    · have haux : s ≫ j ≫ c = (j ≫ c) ≫ itr G n :=
        powerMap_itr hG n _ hj σ (fun _ => rfl)
      rw [Category.assoc,h₁,← Category.assoc,lJ,Category.assoc (I ≫ π),iter_left _ hP]
      rw [Category.assoc,Category.assoc,haux,← Category.assoc (I ≫ π),Category.assoc I,
        h₁,← Category.assoc I,lI]
      simp only [Category.assoc]
    · have aux (l : ℕ) : itr F l ≫ pullback.snd p q = pullback.snd p q := by
        induction l with
        | zero => simp [itr]
        | succ l ih => rw [itr,Category.assoc,hQ,ih]
      rw [Category.assoc,h₂,← Category.assoc,gJ,Category.assoc,aux,
        Category.assoc,h₂,← Category.assoc,gI]
  let w := pullback.lift (u ≫ a) (v ≫ b) (show (u ≫ a) ≫ R = (v ≫ b) ≫ Q by
    rw [Category.assoc,show a ≫ R = r from er,Category.assoc,eb,eq])
  have wl : w ≫ l = u ≫ a := pullback.lift_fst ..
  have wg : w ≫ g = v ≫ b := pullback.lift_snd ..
  have eqI : w ≫ I = m := by
    apply pullback.hom_ext
    · rw [Category.assoc,lI,← Category.assoc,wl,Category.assoc,hm₁]
    · rw [Category.assoc,gI,wg,hm₂]
  have eqJ : w ≫ J = v ≫ z₀ := by
    apply pullback.hom_ext
    · rw [Category.assoc,lJ,← Category.assoc,wl,Category.assoc,← Category.assoc a,hsa,
        ← Category.assoc,← Category.assoc,hv,Category.assoc,Category.assoc,e₁]
    · rw [Category.assoc,gJ,wg,Category.assoc,e₂]
  rw [← eqI,Scheme.Hom.comp_apply]
  apply backward (itr_cartesian hs n) π I J hJ
  rw [← Scheme.Hom.comp_apply,eqJ,Scheme.Hom.comp_apply,Subsingleton.elim (v x) o]
  exact h
end DrinfeldProduct

namespace DrinfeldProduct
variable {k L : Type} [Field k] [Fintype k] [Field L] [Finite L]
    {C D U V Y : Scheme.{0}} {A : Type} [CommRing A]

lemma all_twists [ConnectedSpace C] [ConnectedSpace D]
    (P : C ⟶ sp k) (Q : D ⟶ sp k) [Smooth P] [Smooth Q]
    (j : sp A ⟶ C) [IsOpenImmersion j] (a : sp L ⟶ sp A) (b : sp L ⟶ D)
    (r : sp L ⟶ sp k) (er : a ≫ j ≫ P = r) (eb : b ≫ Q = r)
    (o : sp L) (z₀ : sp L ⟶ pullback P Q)
    (e₁ : z₀ ≫ pullback.fst P Q = a ≫ j) (e₂ : z₀ ≫ pullback.snd P Q = b)
    (p : U ⟶ sp k) (q : V ⟶ sp k) (c : C ⟶ U) (d : D ⟶ V)
    (π : pullback P Q ⟶ pullback p q)
    (h₁ : π ≫ pullback.fst p q = pullback.fst P Q ≫ c)
    (h₂ : π ≫ pullback.snd p q = pullback.snd P Q ≫ d)
    (f : Y ⟶ pullback p q) [Etale f] [IsFinite f]
    (F : pullback p q ⟶ pullback p q) (G : U ⟶ U)
    (hG : PowerMap G (Fintype.card k)) (hj : SmallMap (j ≫ c))
    (hP : F ≫ pullback.fst p q = pullback.fst p q ≫ G)
    (hQ : F ≫ pullback.snd p q = pullback.snd p q)
    (T : Y ⟶ Y) (hs : IsPullback T f f F) (N : ℕ)
    (h : SplitAt (pullback.snd f π) N (z₀ o)) :
    ∃ ψ : pullback f π ≅ ∐ fun _ : Fin N => pullback P Q,
      ψ.hom ≫ Sigma.desc (fun _ : Fin N => 𝟙 _) = pullback.snd f π := by
  have cc {X : Scheme.{0}} (l : X ⟶ sp k) [Smooth l] (x : X) :
      connectedComponent x = irreducibleComponent x :=
    Set.Subset.antisymm ((smooth_component l x).connectedComponent_subset mem_irreducibleComponent)
      irreducibleComponent_subset_connectedComponent
  let l := pullback.fst P Q ≫ P
  let t := pullback.snd f π ≫ l
  apply split_global
  · intro w
    rw [cc t];exact isIrreducible_irreducibleComponent.2
  · intro w
    rw [cc t];exact (smooth_component t w).2
  · intro w
    rw [cc l];exact (smooth_component l w).2
  · have : IsFinite ((a ≫ j) ≫ P) := by rw [Category.assoc,er]; exact (fields _).1
    have : IsFinite (b ≫ Q) := by rw [eb]; exact (fields _).1
    intro H hH hn
    obtain ⟨_,⟨w,rfl⟩,hw⟩ := product_test P Q (a ≫ j) b H hH hn
    let B := pullback ((a ≫ j) ≫ P) (b ≫ Q)
    let m : B ⟶ pullback P Q := pullback.lift (pullback.fst ((a ≫ j) ≫ P) (b ≫ Q) ≫ a ≫ j)
      (pullback.snd ((a ≫ j) ≫ P) (b ≫ Q) ≫ b)
      (by rw [Category.assoc _ (a ≫ j) P,Category.assoc _ b Q];exact pullback.condition)
    let w' : sp (B.residueField w) ⟶ B := B.fromSpecResidueField w
    obtain ⟨x⟩ := (inferInstance : Nonempty (Spec (B.residueField w)))
    refine ⟨m w,?_,hw⟩
    have res := push_left (M := B.residueField w) P Q j a b r er eb o z₀ e₁ e₂ p q c d π h₁ h₂ f F G hG hj hP hQ T hs N h
      (w' ≫ m) (w' ≫ pullback.fst ((a ≫ j) ≫ P) (b ≫ Q)) (w' ≫ pullback.snd ((a ≫ j) ≫ P) (b ≫ Q))
      (by rw [Category.assoc w' m,show m ≫ pullback.fst P Q = _ from pullback.lift_fst ..,Category.assoc w' (pullback.fst ((a ≫ j) ≫ P) (b ≫ Q))])
      (by rw [Category.assoc w' m,show m ≫ pullback.snd P Q = _ from pullback.lift_snd ..,Category.assoc w' (pullback.snd ((a ≫ j) ≫ P) (b ≫ Q))]) x
    have ew : (w' ≫ m) x = m w := by
      change m (B.fromSpecResidueField w x) = m w
      rw [Scheme.fromSpecResidueField_apply]
    exact ew ▸ res
end DrinfeldProduct

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace DrinfeldProduct
variable {U V S C D Y : Scheme.{0}} {L : Type} [Field L] [Fintype L]
    {A B : Type} [CommRing A] [CommRing B] [Algebra L A] [Algebra L B]
    [IsDomain A] [IsDomain B] [Algebra.FiniteType L A] [Algebra.FiniteType L B]

set_option maxHeartbeats 1600000 in
lemma on_square (p : U ⟶ S) (q : V ⟶ S)
    (f : Y ⟶ pullback p q) [IsFinite f] [Etale f]
    (F : pullback p q ⟶ pullback p q) (G : U ⟶ U) (T : Y ⟶ Y)
    (hF : F ≫ pullback.fst p q = pullback.fst p q ≫ G)
    (hF' : F ≫ pullback.snd p q = pullback.snd p q)
    (hT : T ≫ f = f ≫ F)
    (u : sp A ⟶ U) (v : sp B ⟶ V) (hu : fr L A ≫ u = u ≫ G)
    (e : A →ₐ[L] L) (b : B →ₐ[L] L)
    (m : sp (A ⊗[L] B) ⟶ pullback p q)
    (hm₁ : m ≫ pullback.fst p q = left L A B ≫ u)
    (hm₂ : m ≫ pullback.snd p q = right L A B ≫ v)
    (x : sp L ⟶ pullback p q) (h₁ : sm e.toRingHom ≫ u = x ≫ pullback.fst p q)
    (h₂ : sm b.toRingHom ≫ v = x ≫ pullback.snd p q)
    (hc : CompleteFiber f x) (hp : ∀ y : Labels f x, y.val ≫ T = y.val)
    (ha : ∀ y : Labels f x, ∃ g : sp A ⟶ Y,
      g ≫ f ≫ pullback.fst p q = u ∧ g ≫ f ≫ pullback.snd p q = st L A ≫ x ≫ pullback.snd p q ∧
      sm e.toRingHom ≫ g = y.val)
    (hb : ∀ y : Labels f x, ∃ g : sp B ⟶ Y,
      g ≫ f ≫ pullback.fst p q = st L B ≫ x ≫ pullback.fst p q ∧ g ≫ f ≫ pullback.snd p q = v ∧
      sm b.toRingHom ≫ g = y.val)
    (o : sp L) :
    ∃ z : sp L ⟶ sp (A ⊗[L] B), z ≫ left L A B = sm e.toRingHom ∧
      z ≫ right L A B = sm b.toRingHom ∧
      SplitAt (pullback.snd f m) (Nat.card (Labels f x)) (z o) := by
  have hm : sm (FrobL L).toRingHom ≫ m = m ≫ F := by
    apply pullback.hom_ext
    · rw [Category.assoc,hm₁,frob_left_assoc,hu,Category.assoc,hF,← Category.assoc m,hm₁,
        Category.assoc]
    · rw [Category.assoc,hm₂,frob_right_assoc,Category.assoc,hF',hm₂]
  obtain ⟨z,hz,hz',w,hw,hw'⟩ := cross_pt e b
  have hx : z ≫ m = x := by
    apply pullback.hom_ext
    · rw [Category.assoc,hm₁,← Category.assoc,hz,h₁]
    · rw [Category.assoc,hm₂,← Category.assoc,hz',h₂]
  refine ⟨z,hz,hz',split_labels f m x z hx hc ?_ o⟩
  intro y
  obtain ⟨s,hs₁,hs₂,hs⟩ := ha y
  obtain ⟨t,ht₁,ht₂,ht⟩ := hb y
  have he : s ≫ T = fr L A ≫ s := by
    have : AlgebraicGeometry.IsIntegral (sp A) := (affine_isIntegral_iff (CommRingCat.of A)).mpr
      (inferInstanceAs (IsDomain A))
    refine same_at f _ _ ?_ (sm e.toRingHom) ?_
    · apply pullback.hom_ext
      · simp only [Category.assoc,hT,hF,hs₁,hu]
        rw [← Category.assoc f,← Category.assoc s,hs₁]
      · simp only [Category.assoc,hT,hF',hs₂,fr_st_assoc]
    · rw [← Category.assoc,hs,hp,← Category.assoc,pt_fr,hs]
  let α := left L A L ≫ s
  let β := right L L B ≫ t
  have hα : α ≫ f = sm (redR L b).toRingHom ≫ m := by
    apply pullback.hom_ext
    · simp only [α,Category.assoc,hs₁,hm₁,redR_left_assoc]
    · simp only [α,Category.assoc,hs₂,hm₂,redR_right_assoc,h₂,
        lr_assoc]
  have hβ : β ≫ f = sm (redL L e).toRingHom ≫ m := by
    apply pullback.hom_ext
    · simp only [β,Category.assoc,ht₁,hm₁,redL_left_assoc,h₁,
        rl_assoc]
    · simp only [β,Category.assoc,ht₂,hm₂,redL_right_assoc]
  have h₀ : sm (redL L e).toRingHom ≫ α = sm (redR L b).toRingHom ≫ β := by
    have hl : left L L L = right L L L := by
      simpa only [st_id,Category.comp_id] using (tensor_sq L L L).w
    simp only [α,β,redL_left_assoc,redR_right_assoc,hs,ht,hl]
  have hφ : α ≫ T = sm (FrobL L).toRingHom ≫ α := by
    simp only [α,Category.assoc,he,frob_left_assoc]
  obtain ⟨g,hg,hg',_,_⟩ := local_section L e b f m F T hT hm α β hα hβ h₀ hφ
  refine ⟨g,hg,?_⟩
  rw [← hw',Category.assoc,hg']
  change w ≫ left L A L ≫ s = _
  rw [← Category.assoc,hw,hs]
end DrinfeldProduct

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace DrinfeldProduct

variable {k L : Type} [Field k] [Fintype k] [Field L] [Fintype L]
    {U V C D Y : Scheme.{0}}

def Trivialized {X : Scheme.{0}} (p : U ⟶ sp k) (q : V ⟶ sp k)
    (f : Y ⟶ X) (w : pullback p q ⟶ X) : Prop :=
  ∃ (d : ℕ) (ψ : pullback f w ≅ ∐ fun _ : Fin d => pullback p q),
    ψ.hom ≫ Sigma.desc (fun _ : Fin d => 𝟙 _) = pullback.snd f w

set_option maxHeartbeats 1800000 in
lemma combine
    (p : U ⟶ sp k) (q : V ⟶ sp k) [Smooth p] [Smooth q]
    (f : Y ⟶ pullback p q) [IsFinite f] [Etale f]
    (F : pullback p q ⟶ pullback p q) (G : U ⟶ U) (T : Y ⟶ Y)
    (hF : F ≫ pullback.fst p q = pullback.fst p q ≫ G)
    (hF' : F ≫ pullback.snd p q = pullback.snd p q)
    (hG : PowerMap G (Fintype.card k)) (hs : IsPullback T f f F)
    (x : sp L ⟶ pullback p q) (n : ℕ) (hn : Fintype.card k ^ n = Fintype.card L)
    (hc : CompleteFiber f x) (hp : ∀ y : Labels f x, y.val ≫ itr T n = y.val)
    (r : sp L ⟶ sp k)
    (c : C ⟶ U) (d : D ⟶ V) [Etale c] [Etale d] [ConnectedSpace C] [ConnectedSpace D]
    (P : C ⟶ sp L) (Q : D ⟶ sp L) [Smooth P] [Smooth Q]
    (he : P ≫ r = c ≫ p) (he' : Q ≫ r = d ≫ q)
    (a : sp L ⟶ C) (b : sp L ⟶ D) (hP : a ≫ P = 𝟙 _) (hQ : b ≫ Q = 𝟙 _)
    (hu : a ≫ c = x ≫ pullback.fst p q) (hv : b ≫ d = x ≫ pullback.snd p q)
    (ha : ∀ y : Labels f x, ∃ g : C ⟶ Y, g ≫ f ≫ pullback.fst p q = c ∧
      g ≫ f ≫ pullback.snd p q = P ≫ x ≫ pullback.snd p q ∧ a ≫ g = y.val)
    (hb : ∀ y : Labels f x, ∃ g : D ⟶ Y, g ≫ f ≫ pullback.fst p q = Q ≫ x ≫ pullback.fst p q ∧
      g ≫ f ≫ pullback.snd p q = d ∧ b ≫ g = y.val)
    (π : pullback (c ≫ p) (d ≫ q) ⟶ pullback p q)
    (h₁ : π ≫ pullback.fst p q = pullback.fst (c ≫ p) (d ≫ q) ≫ c)
    (h₂ : π ≫ pullback.snd p q = pullback.snd (c ≫ p) (d ≫ q) ≫ d) :
    Trivialized (c ≫ p) (d ≫ q) f π := by
  obtain ⟨A,hA,iA,dA,tA,i,e,hi,hic,hiP,hei⟩ := chart P a hP c
  obtain ⟨B,hB,iB,dB,tB,j,w,hj,_,hjQ,hwj⟩ := chart Q b hQ d
  have := (fields r).2
  obtain ⟨l,hl,hl₁,hl₂⟩ := rectangle (c ≫ p) (d ≫ q) r i j
    (by rw [st,← hiP,Category.assoc,he]) (by rw [st,← hjQ,Category.assoc,he'])
  obtain ⟨o⟩ := (inferInstance : Nonempty (sp L))
  have hG' : PowerMap (itr G n) (Fintype.card L) := hn ▸ powerMap_large p hG n
  have hFₙ : itr F n ≫ pullback.snd p q = pullback.snd p q := by
    clear hG' hp hn
    induction n with
    | zero => simp [itr]
    | succ n ih => rw [itr,Category.assoc,hF',ih]
  have hA' (y : Labels f x) : ∃ g : sp A ⟶ Y, g ≫ f ≫ pullback.fst p q = i ≫ c ∧
      g ≫ f ≫ pullback.snd p q = st L A ≫ x ≫ pullback.snd p q ∧ sm e.toRingHom ≫ g = y.val := by
    obtain ⟨g,hg,hg',hg₀⟩ := ha y
    exact ⟨i ≫ g,by rw [Category.assoc,hg],
      by rw [Category.assoc,hg',← Category.assoc,hiP],by rw [← Category.assoc,hei,hg₀]⟩
  have hB' (y : Labels f x) : ∃ g : sp B ⟶ Y,
      g ≫ f ≫ pullback.fst p q = st L B ≫ x ≫ pullback.fst p q ∧
      g ≫ f ≫ pullback.snd p q = j ≫ d ∧ sm w.toRingHom ≫ g = y.val := by
    obtain ⟨g,hg,hg',hg₀⟩ := hb y
    exact ⟨j ≫ g,by rw [Category.assoc,hg,← Category.assoc,hjQ],
      by rw [Category.assoc,hg'],by rw [← Category.assoc,hwj,hg₀]⟩
  obtain ⟨z,hz,hz',hh⟩ := on_square p q f (itr F n) (itr G n) (itr T n) (iter_left _ hF n)
    hFₙ (itr_cartesian hs n).w (i ≫ c) (j ≫ d)
    (hG' _ _ hic _ (fun _ => rfl)) e w (l ≫ π)
    (by rw [Category.assoc,h₁,← Category.assoc,hl₁,Category.assoc])
    (by rw [Category.assoc,h₂,← Category.assoc,hl₂,Category.assoc]) x
    (by rw [← Category.assoc,hei,hu]) (by rw [← Category.assoc,hwj,hv]) hc hp hA' hB' o
  obtain ⟨g,hg⟩ := factor_square (IsPullback.of_hasPullback f (l ≫ π))
  have ho := split_open hg (z o) hh
  refine ⟨Nat.card (Labels f x),all_twists (c ≫ p) (d ≫ q) i (sm e.toRingHom) b r ?_ ?_
    o (z ≫ l) ?_ ?_ p q c d π h₁ h₂ f F G hG hic hF hF' T hs _ ho⟩
  · rw [← Category.assoc,hei,← he,← Category.assoc,hP,Category.id_comp]
  · rw [← he',← Category.assoc,hQ,Category.id_comp]
  · rw [Category.assoc,hl₁,← Category.assoc,hz]
  · rw [Category.assoc,hl₂,← Category.assoc,hz',hwj]
end DrinfeldProduct

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DrinfeldProduct
noncomputable section
namespace DrinfeldProduct

lemma conn {k : Type} [Field k] {U : Scheme.{0}} (p : U ⟶ sp k)
    (h : ∀ (L : Type) [Field L] [Algebra k L], ConnectedSpace (pullback p (st k L) : Scheme.{0})) :
    ConnectedSpace U := by
  have h' := h k
  have : IsIso (st k k) := by rw [st_id]; infer_instance
  exact (pullback.fst p (st k k)).surjective.connectedSpace (pullback.fst p (st k k)).continuous

end DrinfeldProduct

set_option maxHeartbeats 2400000 in
theorem Conjectures.Langlands.DrinfeldLemmaCurvesProductEtale : (∀ (k : Type) [Field k] [Fintype k]
  (U₁ U₂ : AlgebraicGeometry.Scheme.{0})
  (p₁ : U₁ ⟶ AlgebraicGeometry.Spec (CommRingCat.of k))
  (p₂ : U₂ ⟶ AlgebraicGeometry.Spec (CommRingCat.of k))
  [AlgebraicGeometry.SmoothOfRelativeDimension 1 p₁]
  [AlgebraicGeometry.SmoothOfRelativeDimension 1 p₂]
  [AlgebraicGeometry.IsSeparated p₁] [AlgebraicGeometry.IsSeparated p₂]
  [AlgebraicGeometry.QuasiCompact p₁] [AlgebraicGeometry.QuasiCompact p₂],
  (∀ (L : Type) [Field L] [Algebra k L],
    ConnectedSpace (CategoryTheory.Limits.pullback p₁ (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k L))) : AlgebraicGeometry.Scheme.{0})) →
  (∀ (L : Type) [Field L] [Algebra k L],
    ConnectedSpace (CategoryTheory.Limits.pullback p₂ (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k L))) : AlgebraicGeometry.Scheme.{0})) →
∀ (Frob₁ : U₁ ⟶ U₁) (hFp : CategoryTheory.CategoryStruct.comp Frob₁ p₁ = p₁) (hFb : ∀ x : U₁, Frob₁.base x = x),
  (∀ (V : U₁.Opens) (a : U₁.presheaf.obj (Opposite.op V)),
    (Frob₁.app V) a = (U₁.presheaf.map (Quiver.Hom.op (CategoryTheory.homOfLE (fun x hx => by
      change x ∈ V.1
      rw [← hFb x]
      exact hx)))) (a ^ Fintype.card k)) →
let S := AlgebraicGeometry.Spec (CommRingCat.of k)
let X := CategoryTheory.Limits.pullback p₁ p₂
let F₁ : X ⟶ X := CategoryTheory.Limits.pullback.map p₁ p₂ p₁ p₂ Frob₁ (CategoryTheory.CategoryStruct.id U₂) (CategoryTheory.CategoryStruct.id S)
  (by rw [CategoryTheory.Category.comp_id, hFp]) (by rw [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id])
∀ (Y : AlgebraicGeometry.Scheme.{0}) (f : Y ⟶ X)
  [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Etale f],
  (∃ φ : CategoryTheory.Iso (CategoryTheory.Limits.pullback f F₁) Y,
    CategoryTheory.CategoryStruct.comp φ.hom f = CategoryTheory.Limits.pullback.snd f F₁) →
  ∃ (Y₁ Y₂ : AlgebraicGeometry.Scheme.{0}) (f₁ : Y₁ ⟶ U₁) (f₂ : Y₂ ⟶ U₂)
    (_ : AlgebraicGeometry.IsFinite f₁) (_ : AlgebraicGeometry.Etale f₁) (_ : AlgebraicGeometry.Surjective f₁)
    (_ : AlgebraicGeometry.IsFinite f₂) (_ : AlgebraicGeometry.Etale f₂) (_ : AlgebraicGeometry.Surjective f₂)
    (d : ℕ),
    let Z := CategoryTheory.Limits.pullback (CategoryTheory.CategoryStruct.comp f₁ p₁) (CategoryTheory.CategoryStruct.comp f₂ p₂)
    let π : Z ⟶ X := CategoryTheory.Limits.pullback.map
      (CategoryTheory.CategoryStruct.comp f₁ p₁) (CategoryTheory.CategoryStruct.comp f₂ p₂) p₁ p₂ f₁ f₂ (CategoryTheory.CategoryStruct.id S)
      (by rw [CategoryTheory.Category.comp_id]) (by rw [CategoryTheory.Category.comp_id])
    let trivObj : AlgebraicGeometry.Scheme.{0} := CategoryTheory.Limits.colimit (CategoryTheory.Discrete.functor (fun _ : Fin d => Z))
    let trivMap : trivObj ⟶ Z := CategoryTheory.Limits.Sigma.desc (fun _ : Fin d => CategoryTheory.CategoryStruct.id Z)
    ∃ (ψ : CategoryTheory.Iso (CategoryTheory.Limits.pullback f π) trivObj),
      CategoryTheory.CategoryStruct.comp ψ.hom trivMap = CategoryTheory.Limits.pullback.snd f π) := by
  intro k _ _ U V p q _ _ _ _ _ _ hU hV G hGp hGb hGa
  let S := sp k
  let X := pullback p q
  let F : X ⟶ X := pullback.map p q p q G (𝟙 _) (𝟙 S)
    ((Category.comp_id p).trans hGp.symm) ((Category.comp_id q).trans (Category.id_comp q).symm)
  change ∀ (Y : Scheme.{0}) (f : Y ⟶ X) [IsFinite f] [Etale f], (∃ φ : pullback f F ≅ Y,
    φ.hom ≫ f = pullback.snd f F) → _
  intro Y f hf hef hφ
  obtain ⟨φ,hφ⟩ := hφ
  have hp : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  have hq : Smooth q := SmoothOfRelativeDimension.smooth 1 q
  have := conn p hU
  have := conn q hV
  have hG : PowerMap G (Fintype.card k) := powerMap_of_app G _ hGb hGa
  have hF : F ≫ pullback.fst p q = pullback.fst p q ≫ G := pullback.lift_fst ..
  have hF' : F ≫ pullback.snd p q = pullback.snd p q :=
    (pullback.lift_snd ..).trans (Category.comp_id _)
  obtain ⟨T,hs⟩ := lift_frob f F φ hφ
  obtain ⟨L,hL,ht,x,n,hn,hc,hfix⟩ := prepare p q F G hG hF hF' f T hs
  let u := x ≫ pullback.fst p q
  let v := x ≫ pullback.snd p q
  let r := u ≫ p
  have ev : v ≫ q = r := by
    simp only [r,v,u,Category.assoc,pullback.condition]
  let i : pullback p r ⟶ X := pullback.lift (pullback.fst p r) (pullback.snd p r ≫ v)
    (by rw [Category.assoc (pullback.snd p r),ev];exact pullback.condition)
  let j : pullback q r ⟶ X := pullback.lift (pullback.snd q r ≫ u) (pullback.fst q r)
    ((Category.assoc _ _ _).trans pullback.condition.symm)
  have hi : pullback.lift u (𝟙 _) (show u ≫ p = 𝟙 _ ≫ r from (Category.id_comp _).symm) ≫ i = x := by
    apply pullback.hom_ext <;> simp [i,u,v]
  have hj : pullback.lift v (𝟙 _) (ev.trans (Category.id_comp _).symm) ≫ j = x := by
    apply pullback.hom_ext <;> simp [j,u,v]
  obtain ⟨C,α,a,hC,hcf,hce,hcs,hP,ha,hA⟩ := pointed_axis p u r rfl i x hi f
  obtain ⟨D,β,b,hD,hdf,hde,hds,hQ,hb,hB⟩ := pointed_axis q v r ev j x hj f
  let c := α ≫ pullback.fst p r
  let d := β ≫ pullback.fst q r
  let P := α ≫ pullback.snd p r
  let Q := β ≫ pullback.snd q r
  let π := pullback.map (c ≫ p) (d ≫ q) p q c d (𝟙 S) (Category.comp_id _) (Category.comp_id _)
  have he : P ≫ r = c ≫ p := by simp only [P,c,Category.assoc,pullback.condition]
  have he' : Q ≫ r = d ≫ q := by simp only [Q,d,Category.assoc,pullback.condition]
  have ea : a ≫ P = 𝟙 _ := by rw [show P = α ≫ _ from rfl,← Category.assoc,ha];exact pullback.lift_snd ..
  have eb : b ≫ Q = 𝟙 _ := by rw [show Q = β ≫ _ from rfl,← Category.assoc,hb];exact pullback.lift_snd ..
  have eu : a ≫ c = u := by rw [show c = α ≫ _ from rfl,← Category.assoc,ha];exact pullback.lift_fst ..
  have ew : b ≫ d = v := by rw [show d = β ≫ _ from rfl,← Category.assoc,hb];exact pullback.lift_fst ..
  refine ⟨C,D,c,d,hcf,hce,hcs,hdf,hde,hds,?_⟩
  change Trivialized (c ≫ p) (d ≫ q) f π
  refine combine p q f F G T hF hF' hG hs x n hn hc hfix r c d P Q he he' a b ea eb eu ew
    ?_ ?_ π (pullback.lift_fst ..) (pullback.lift_snd ..)
  · intro y
    obtain ⟨g,hg,hg'⟩ := hA y
    refine ⟨g,?_,?_,hg'⟩
    · rw [← Category.assoc,hg,Category.assoc,show i ≫ pullback.fst p q = _ from pullback.lift_fst ..]
    · rw [← Category.assoc,hg,Category.assoc,show i ≫ pullback.snd p q = _ from pullback.lift_snd ..,
        ← Category.assoc]
  · intro y
    obtain ⟨g,hg,hg'⟩ := hB y
    refine ⟨g,?_,?_,hg'⟩
    · rw [← Category.assoc,hg,Category.assoc,show j ≫ pullback.fst p q = _ from pullback.lift_fst ..,
        ← Category.assoc]
    · rw [← Category.assoc,hg,Category.assoc,show j ≫ pullback.snd p q = _ from pullback.lift_snd ..]
