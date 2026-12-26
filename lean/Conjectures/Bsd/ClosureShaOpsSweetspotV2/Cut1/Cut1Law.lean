import Conjectures.Bsd.ClosureShaOpsSweetspotV2.Cut1.Cut1Shadow

/- Adapted from openai/math, OAI.NumberTheory.RankCircuits.NSA.Law
   at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2

universe u v w
open Filter Conjectures.Bsd.ShaAvArenaV2.NSA

theorem IsInternal.patch {A B : Obj.{0}} (p : IPred A) {x y z : A → B}
    (hx : IsInternal x) (hy : IsInternal y)
    (hl : ∀ i, Truth (ieval p i) → z i = x i)
    (hr : ∀ i, ¬ Truth (ieval p i) → z i = y i) : IsInternal z :=
  internalMap_iff.mp (InternalMap.patch p (internalMap_iff.mpr hx) (internalMap_iff.mpr hy) hl hr)

theorem Space.locality (S : Space) {I : Probe} (p : IPred I.obj)
    {x : I → S}
    (yes : ∀ r : Arr I.obj I.obj, (∀ i, Truth (ieval p (ieval r i))) →
      S.plot (fun i => x (ieval r i)))
    (no : ∀ r : Arr I.obj I.obj, (∀ i, ¬ Truth (ieval p (ieval r i))) →
      S.plot (fun i => x (ieval r i))) :
    S.plot x := by
  classical
  by_cases h : ∀ i, Truth (ieval p i)
  · simpa using yes (iid I) (fun _ => h _)
  by_cases g : ∀ i, ¬ Truth (ieval p i)
  · simpa using no (iid I) (fun _ => g _)
  obtain ⟨a, ha⟩ := not_forall.mp g
  have ha' := not_not.mp ha
  obtain ⟨b, hb⟩ := not_forall.mp h
  have hi : IsInternal (fun i : I => i) := ⟨iid I, funext fun _ => (iid_apply _).symm⟩
  have hy : IsInternal (fun i : I => if Truth (ieval p i) then i else a) :=
    IsInternal.patch p hi (isInternal_const I.obj a) (fun _ e => ite_eq_left e) (fun _ e => ite_eq_right e)
  have hn : IsInternal (fun i : I => if Truth (ieval p i) then b else i) :=
    IsInternal.patch p (isInternal_const I.obj b) hi (fun _ e => ite_eq_left e) (fun _ e => ite_eq_right e)
  obtain ⟨ry, ey⟩ := hy
  obtain ⟨rn, en⟩ := hn
  have ty (i : I) : Truth (ieval p (ieval ry i)) := by
    rw [← congrFun ey i]
    split <;> assumption
  have tn (i : I) : ¬Truth (ieval p (ieval rn i)) := by
    rw [← congrFun en i]
    split <;> assumption
  refine S.patch p (yes ry ty) (no rn tn) ?_ ?_
  · intro i e
    rw [← congrFun ey i, ite_eq_left e]
  · intro i e
    rw [← congrFun en i, ite_eq_right e]

export AllLegal (legal_all)

theorem Legal.plot {α : Sort u} {S : Space} [Law α S] {x : α} (h : Legal x)
    {I : Probe} : Plot (fun _ : I => x) := h I

section
variable {I : Probe} {α : I → Sort u} {S : Space} [∀ i, Law (α i) S]

theorem Plot.reindex {x : ∀ i, α i} (hx : Plot x) {J : Probe} (r : Arr J.obj I.obj) :
    Plot (fun j => x (r j)) := S.reindex hx r


theorem Plot.legal {x : ∀ i, α i} (hx : Plot x) (i : I) : Legal (x i) := by
  intro J
  have h := S.reindex hx (iconst J i)
  have eq : (fun j : J => Law.code (x (iconst J i j))) =
      fun _ => Law.code (x i) :=
    funext fun j => congrArg (fun k => Law.code (x k)) (iconst_apply ..)
  exact (congrArg S.plot eq).mp h

theorem plot_locality (p : IPred I.obj) {x : ∀ i, α i}
    (yes : ∀ r : Arr I.obj I.obj, (∀ i, r i ∈ p) → Plot (fun i => x (r i)))
    (no : ∀ r : Arr I.obj I.obj, (∀ i, r i ∉ p) → Plot (fun i => x (r i))) :
    Plot x :=
  S.locality p (x := fun i => Law.code (x i)) yes no

end

def trivialSpace (α : Type u) : Space where
  Carrier := α
  plot _ := True
  empty _ _ := trivial
  reindex _ _ := trivial
  patch := by intros; trivial

/-- Law declaring all families plots (use with care). -/
abbrev Law.trivial (α : Sort u) : Law α (trivialSpace Unit) := ⟨fun _ => ()⟩

instance (p : Prop) : Law p (trivialSpace Unit) := Law.trivial p
instance (p : Prop) : AllLegal p := ⟨fun _ _ => trivial⟩

theorem plot_proof {I : Probe} {p : I → Prop} (h : ∀ i, p i) : Plot h := trivial


abbrev Law.pull {α : Sort u} {β : Sort v} {S : Space}
    [Law β S] (f : α → β) : Law α S :=
  ⟨fun x => Law.code (f x)⟩

instance {α : Sort u} {S : Space} [Law α S] (p : α → Prop) :
    Law (Subtype p) S := Law.pull Subtype.val

instance {α : Sort u} {S : Space} [Law α S] [AllLegal α] (p : α → Prop) :
    AllLegal (Subtype p) := ⟨fun x => legal_all x.val⟩

instance {α : Sort u} {S : Space} [Law α S] :
    AllLegal {x : α // Legal x} := ⟨fun x => x.property⟩

def Space.prod (S : Space.{u}) (T : Space.{v}) : Space where
  Carrier := S × T
  plot x := S.plot (fun i => (x i).1) ∧ T.plot (fun i => (x i).2)
  empty h _ := ⟨S.empty h _,T.empty h _⟩
  reindex h r := ⟨S.reindex h.1 r,T.reindex h.2 r⟩
  patch := by
    intro I p x y z hx hy hl hr
    exact ⟨S.patch p hx.1 hy.1 (fun _ h => congrArg Prod.fst (hl _ h))
        (fun _ h => congrArg Prod.fst (hr _ h)),
      T.patch p hx.2 hy.2 (fun _ h => congrArg Prod.snd (hl _ h))
        (fun _ h => congrArg Prod.snd (hr _ h))⟩


instance {α : Type u} {β : Type v} {S : Space} {T : Space} [Law α S] [Law β T] :
    Law (α × β) (S.prod T) := ⟨fun x => (Law.code x.1, Law.code x.2)⟩


instance {α : Type u} {β : Type v} {S : Space} {T : Space}
    [Law α S] [Law β T] [AllLegal α] [AllLegal β] :
    AllLegal (α × β) :=
  ⟨fun x I => ⟨legal_all x.1 I,legal_all x.2 I⟩⟩

instance {α : Type u} {β : α → Type v} {S : Space} {T : Space}
    [Law α S] [∀ x, Law (β x) T] :
    Law (Sigma β) (S.prod T) := ⟨fun x => (Law.code x.1, Law.code x.2)⟩

instance {α : Type u} {β : α → Type v} {S : Space} {T : Space}
    [Law α S] [∀ x, Law (β x) T] [AllLegal α] [∀ x, AllLegal (β x)] :
    AllLegal (Sigma β) :=
  ⟨fun x I => ⟨legal_all x.1 I,legal_all x.2 I⟩⟩


/-- Relation space for encoding functions. A family is a plot if,
also after reindexing, *any* permitted outputs form a plot when
inputs do. -/
def Space.hom (S : Space.{u}) (T : Space.{v}) : Space where
  Carrier := S → T → Prop
  plot {I} f :=
    ∀ (J : Probe) (r : Arr J.obj I.obj) (x : J → S) (y : J → T),
      S.plot x → (∀ j, f (r j) (x j) (y j)) → T.plot y
  empty h _ _ r _ _ _ _ := T.empty (fun ⟨j⟩ => h ⟨r j⟩) _
  reindex h r J e x y hx hxy :=
    h J (icomp r e) x y hx (fun j => by rw [icomp_apply]; exact hxy j)
  patch := by
    intro I p f g h hf hg hl hr J r x y hx hxy
    apply T.locality (icomp p r)
    · intro e he
      refine hf J (icomp r e) _ _ (S.reindex hx e) fun j => ?_
      have hy : r (e j) ∈ p := by
        change Truth (ieval p (ieval r (ieval e j)))
        rw [← icomp_apply]
        exact he j
      rw [icomp_apply, ← hl _ hy]
      exact hxy _
    · intro e he
      refine hg J (icomp r e) _ _ (S.reindex hx e) fun j => ?_
      have hy : r (e j) ∉ p := by
        change ¬Truth (ieval p (ieval r (ieval e j)))
        rw [← icomp_apply]
        exact he j
      rw [icomp_apply, ← hr _ hy]
      exact hxy _


instance {α : Sort u} {β : α → Type v} {S : Space} {T : Space}
    [Law α S] [∀ x, Law (β x) T] :
    Law (∀ x, β x) (S.hom T) :=
  ⟨fun f a b => ∃ x, Law.code x = a ∧ Law.code (f x) = b⟩

section
variable {I : Probe} {α : I → Sort u} {β : ∀ i, α i → Type v}
variable {S : Space} {T : Space}
variable [∀ i, Law (α i) S] [∀ i x, Law (β i x) T]

theorem plot_fun {f : ∀ i x, β i x}
    (h : ∀ (J : Probe) (r : Arr J.obj I.obj) (x : ∀ j, α (r j)), Plot x →
      Plot (fun j => f (r j) (x j))) :
    Plot f := by
  intro J r a b ha hab
  change ∀ j, ∃ x, Law.code x = a j ∧ Law.code (f (r j) x) = b j at hab
  have hs : ∃ x : ∀ j, α (r j), (∀ j, Law.code (x j) = a j) ∧
      (∀ j, Law.code (f (r j) (x j)) = b j) := by
    -- Choice for Sort u
    choose x hx hy using hab
    exact ⟨x,hx,hy⟩
  obtain ⟨x,hx,hy⟩ := hs
  rw [← funext hx] at ha
  rw [← funext hy]
  exact h J r x ha


theorem Plot.app {f : ∀ i x, β i x} (hf : Plot f) {x : ∀ i, α i} (hx : Plot x) :
    Plot (fun i => f i (x i)) :=
  hf I (iid I) _ _ hx (by
    intro i
    rw [iid_apply]
    exact ⟨_,rfl,rfl⟩)

end

section
variable {α : Sort u} {β : α → Type v} {S : Space} {T : Space}
variable [Law α S] [∀ x, Law (β x) T]

theorem legal_fun {f : ∀ x, β x}
    (h : ∀ (I : Probe) (x : I → α), Plot x → Plot (fun i => f (x i))) :
    Legal f :=
  fun _ => plot_fun (fun J _ => h J)

theorem Legal.app {f : ∀ x, β x} (hf : Legal f) {x : α} (hx : Legal x) :
    Legal (f x) :=
  fun _ => Plot.app hf.plot hx.plot

theorem Legal.map {f : ∀ x, β x} (hf : Legal f) {I : Probe} {x : I → α} (hx : Plot x) :
    Plot (fun i => f (x i)) :=
  Plot.app hf.plot hx

end


/-- Law from a representation relation with a type with law. -/
abbrev Law.present {α : Sort u} {β : Sort v}
    {S : Space} [Law α S] (R : α → β → Prop) : Law β S.witness :=
  ⟨fun b w => ∃ a, Law.code a = w ∧ R a b⟩


theorem plot_present {I : Probe} {α : I → Sort u} {β : I → Sort v}
    {S : Space} [∀ i, Law (α i) S] (R : ∀ i, α i → β i → Prop) (b : ∀ i, β i) :
    @Plot I β _ (fun i => Law.present (R i)) b ↔
      ∃ a, Plot a ∧ ∀ i, R i (a i) (b i) := by
  constructor
  · rintro ⟨w,hw,h⟩
    change ∀ i, ∃ x, Law.code x = w i ∧ R i x (b i) at h
    choose a ha hab using h
    rw [← funext ha] at hw
    exact ⟨_,hw,hab⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨_,ha,fun i => ⟨a i,rfl,h i⟩⟩

theorem legal_present {α : Sort u} {β : Sort v} {S : Space} [Law α S]
    {R : α → β → Prop} {a b} (ha : Legal a) (h : R a b) :
    @Legal β _ (Law.present R) b :=
  fun _ => (plot_present (fun _ => R) _).mpr ⟨_,ha.plot,fun _ => h⟩


end Conjectures.Bsd.ShaInitialV2.W2
