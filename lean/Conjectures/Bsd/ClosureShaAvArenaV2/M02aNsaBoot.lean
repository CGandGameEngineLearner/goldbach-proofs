import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase

/-!
Verbatim pure-germ NSA core for Conjectures.Bsd.ClosureShaAvArenaV2:
  - OAI.NumberTheory.RankCircuits.NSA.Boot (Reidx, GermKit, Obj, fixed, Hy, std, Rep)
  - Pure-germ realizations (pure-germ, pure germ definitions only) of:
      Internal (Arr, ProdObj, Truth, IPred, IsHFinite, HFinite, hcard, HFin, hval)
      Algebra / Real / Analytic (HNat, HInt, HReal, std_strictMono, hlog, hexp, hsqrt, hnceil)
      StdPart (EmbedStd, HasSt, sts)
      HEquiv / HPerm
      HIdx / HMatrix

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvArenaV2.NSA

universe u v w
open Filter ShelfModel Growth

variable {j : Stage}

abbrev base (j : Stage) : Filter Sample := ↑(uf.map (trim j))

structure Reidx (j : Stage) where
  stage : Stage
  run : Sample → Sample
  le : j ≤ stage
  eqv : (run ∘ trim stage) =ᶠ[full] trim j

instance : CoeFun (Reidx j) (fun _ => Sample → Sample) := ⟨Reidx.run⟩

def Reidx.grow {k : Stage} (h : j ≤ k) : Reidx j :=
  ⟨k, (Stage.le_iff.mp h).choose, h, (Stage.le_iff.mp h).choose_spec⟩

def Reidx.comp (p : Reidx j) (q : Reidx p.stage) : Reidx j :=
  ⟨q.stage, fun i => p (q i), p.le.trans q.le,
   (p.eqv.and q.eqv).mono fun _ h => (congrArg p h.2).trans h.1⟩

theorem reindex_of_eventually {p : Sample → Prop} (h : ∀ᶠ i in base j, p i) :
    ∃ r : Reidx j, r.stage = j ∧ ∀ i, p (r i) := by
  classical
  obtain ⟨k, hk⟩ := h.exists
  change ∀ᶠ i in full, p (trim j i) at h
  refine ⟨⟨j, fun i => if p i then i else k, le_rfl,
    h.mono fun _ hi => if_pos hi⟩, rfl, fun i => ?_⟩
  change p (if p i then i else k)
  split <;> assumption

namespace GermKit

/-- Germs at bounded support. -/
def G (α : Type u) :=
  {d : Germ full α // ∃ (j : Stage) (x : Sample → α), (↑(x ∘ trim j) : Germ full α) = d}

def g (j : Stage) {α : Type u} (x : Sample → α) : G α :=
  ⟨↑(x ∘ trim j), j, x, rfl⟩

theorem geq {α : Type u} {x y : Sample → α} :
    g j x = g j y ↔ x =ᶠ[base j] y :=
  Subtype.val_injective.eq_iff.symm.trans Germ.coe_eq

theorem g_surj (α : Type u) (d : G α) : ∃ j x, g j x = d :=
  let ⟨_, _, h⟩ := d.property
  ⟨_, _, Subtype.ext h⟩

theorem g_reidx {α : Type u} (r : Reidx j) (x : Sample → α) :
    g r.stage (fun i => x (r i)) = g j x :=
  Subtype.ext (Germ.coe_eq.mpr (r.eqv.mono fun _ => congrArg x))

def support {α : Type u} (d : G α) := (g_surj _ d).choose

theorem support_le {α : Type u} {d : G α} (h : support d ≤ j) :
    ∃ x, g j x = d :=
  let ⟨x, e⟩ := (g_surj _ d).choose_spec
  ⟨_, (g_reidx (.grow h) x).trans e⟩

theorem pair_surj {α : Type u} {β : Type v} (a : G α) (b : G β) :
    ∃ j x y, g j x = a ∧ g j y = b :=
  let ⟨_, h⟩ := support_le (Stage.le_joint_left (support a) (support b))
  let ⟨_, h'⟩ := support_le (Stage.le_joint_right (support a) (support b))
  ⟨_, _, _, h, h'⟩

def G.map {α : Type u} {β : Type v} (f : α → β) (a : G α) : G β :=
  ⟨Germ.map f a.1, by obtain ⟨k, x, rfl⟩ := g_surj _ a; exact ⟨k, f ∘ x, rfl⟩⟩

def G.map₂ {α : Type u} {β : Type v} {γ : Type w} (f : α → β → γ)
    (a : G α) (b : G β) : G γ :=
  ⟨Germ.map₂ f a.1 b.1, by
    obtain ⟨k, x, y, rfl, rfl⟩ := pair_surj a b
    exact ⟨k, fun i => f (x i) (y i), rfl⟩⟩

theorem G.map_g {α : Type u} {β : Type v} (f : α → β) (j : Stage) (x : Sample → α) :
    G.map f (g j x) = g j (fun i => f (x i)) := rfl

theorem G.map₂_g {α : Type u} {β : Type v} {γ : Type w} (f : α → β → γ)
    (j : Stage) (x : Sample → α) (y : Sample → β) :
    G.map₂ f (g j x) (g j y) = g j (fun i => f (x i) (y i)) := rfl

/-- Dynamic-value type. -/
structure D where
  type : Type u
  val : type

theorem dyn_inj {α : Type u} : Function.Injective (D.mk α) :=
  fun _ _ h => eq_of_heq (D.mk.inj h).2

def tok (d : G D) : G (Type u) := G.map D.type d

def pay (j : Stage) {α : Sample → Type u} (x : ∀ i, α i) : G D := g j fun i => ⟨_, x i⟩

theorem pay_eq {α : Sample → Type u} {x y : ∀ i, α i} :
    pay j x = pay j y ↔ ∀ᶠ i in base j, x i = y i :=
  geq.trans ⟨fun h => h.mono fun _ h => dyn_inj h, fun h => h.mono fun _ => congrArg _⟩

theorem tok_pay (j : Stage) {α : Sample → Type u} (x : ∀ i, α i) :
    tok (pay j x) = g j α := rfl

theorem pay_reidx {α : Sample → Type u} (r : Reidx j) (x : ∀ i, α i) :
    pay r.stage (fun i => x (r i)) = pay j x := g_reidx r (fun i => D.mk _ (x i))

theorem exists_pay_here {α : Sample → Type u} {d : G D} (h : tok d = g j α)
    (hs : support d ≤ j) :
    ∃ r : Reidx j, r.stage = j ∧ ∃ x : ∀ i, α (r i), pay r.stage x = d := by
  obtain ⟨d, rfl⟩ := support_le hs
  have h' : (fun i => (d i).type) =ᶠ[base j] α := geq.mp h
  obtain ⟨r, hj, hr⟩ := reindex_of_eventually h'
  refine ⟨r, hj, fun i => cast (hr i) (d (r i)).val, Eq.trans ?_ (g_reidx r d)⟩
  apply geq.mpr
  apply Filter.Eventually.of_forall
  intro i
  exact (D.mk.injEq ..).mpr ⟨(hr i).symm, cast_heq ..⟩

theorem exists_pay {α : Sample → Type u} {d : G D} (h : tok d = g j α) :
    ∃ r : Reidx j, ∃ x : ∀ i, α (r i), pay r.stage x = d := by
  let p := Reidx.grow (Stage.le_joint_left j (support d))
  obtain ⟨r, _, x, e⟩ := exists_pay_here (h.trans (g_reidx p α).symm) (Stage.le_joint_right ..)
  exact ⟨p.comp r, x, e⟩

/-- Payloads with given type. -/
def Fiber (A : G (Type u)) := {d : G D // tok d = A}

instance (A : G (Type u)) : Small.{u} (Fiber A) := by
  obtain ⟨j, α, rfl⟩ := g_surj _ A
  let f : (Σ r : Reidx j, ∀ i, α (r i)) → Fiber (g j α) :=
    fun p => ⟨pay p.1.stage p.2, (tok_pay p.1.stage p.2).trans (g_reidx p.1 α)⟩
  apply small_of_surjective (f := f)
  rintro ⟨d, hd⟩
  obtain ⟨r, x, hx⟩ := exists_pay hd
  exact ⟨⟨r, x⟩, Subtype.ext hx⟩

def gc (α : Type u) (x : α) := g .first fun _ => x

theorem gc_inj (α : Type u) : Function.Injective (gc α) :=
  fun _ _ h => (geq.mp h).exists.choose_spec

def payC (α : Type u) (x : G α) : G D := G.map (D.mk α) x

theorem payC_tok (α : Type u) (x : G α) : tok (payC α x) = gc _ α := by
  obtain ⟨_, _, rfl⟩ := g_surj _ x; rfl

def payCEquiv (α : Type u) : G α ≃ Fiber (gc _ α) :=
  Equiv.ofBijective (fun x => ⟨payC α x, payC_tok α x⟩) (by
    constructor
    · intro x y h
      obtain ⟨_, x, y, rfl, rfl⟩ := pair_surj x y
      exact geq.mpr (pay_eq.mp (congrArg Subtype.val h))
    · rintro ⟨d, hd⟩
      obtain ⟨r, x, hx⟩ := exists_pay hd
      exact ⟨g r.stage x, Subtype.ext hx⟩)

/-- Isomorphic to G. -/
inductive U (α : Type u)
  | standard (x : α)
  | exotic (d : G α) (new : ∀ x, d ≠ gc α x)

def image {α : Type u} : U α → G α
  | .standard x => gc α x
  | .exotic x _ => x

theorem image_bijective (α : Type u) : Function.Bijective (@image α) := by
  constructor
  · rintro (x | ⟨x, hx⟩) (y | ⟨y, hy⟩) h
    · exact congrArg U.standard (gc_inj _ h)
    · exact (hy x h.symm).elim
    · exact (hx y h).elim
    · exact (U.exotic.injEq ..).mpr h
  · intro d
    by_cases h : ∃ x, d = gc α x
    · obtain ⟨x, rfl⟩ := h; exact ⟨.standard x, rfl⟩
    · exact ⟨.exotic d (fun x he => h ⟨x, he⟩), rfl⟩

def Carrier : U (Type u) → Type u
  | .standard α => U α
  | .exotic d _ => Shrink.{u} (Fiber d)

def fiberEquiv : (I : U (Type u)) → Carrier I ≃ Fiber (image I)
  | .standard α => (Equiv.ofBijective _ (image_bijective α)).trans (payCEquiv α)
  | .exotic d _ => (equivShrink (Fiber d)).symm

end GermKit

open GermKit

/-- Internal types. -/
abbrev Obj.{i} := Carrier (.standard (Type i))

/-- Elements of an internal type. -/
abbrev Obj.El (I : Obj.{u}) : Type u := Carrier I

instance : CoeSort Obj (Type u) := ⟨Obj.El⟩

/-- The internal type on α. -/
abbrev fixed (α : Type u) : Obj := U.standard α

/-- Hy α is our ultrapower of α. Thus Hy (Type u) is Obj. -/
abbrev Hy (α : Type u) := (fixed α).El

/-- Standard inclusion. -/
abbrev std {α : Type u} (x : α) : Hy α := U.standard x

namespace Obj

def token (I : Obj.{u}) : G (Type u) := image I

def store (I : Obj.{u}) : I ≃ Fiber I.token := fiberEquiv I

theorem token_injective : Function.Injective token := (image_bijective _).1

theorem token_surjective : Function.Surjective token := (image_bijective _).2

def ofToken (d : G (Type u)) : Obj.{u} := (Equiv.ofBijective token ⟨token_injective, token_surjective⟩).symm d

theorem token_ofToken (d : G (Type u)) : (ofToken d).token = d :=
  (Equiv.ofBijective token ⟨token_injective, token_surjective⟩).apply_symm_apply d

end Obj

def payload {I : Obj.{u}} (x : I) : G D := (I.store x).1

theorem tok_payload {I : Obj.{u}} (x : I) : tok (payload x) = I.token := (I.store x).2

theorem payload_inj {I : Obj.{u}} : Function.Injective (payload (I := I)) :=
  fun _ _ h => I.store.injective (Subtype.ext h)

def fromPayload (I : Obj.{u}) (d : G D) (h : tok d = I.token) : I :=
  I.store.symm ⟨d, h⟩

def germEquiv (α : Type u) : Hy α ≃ G α :=
  Equiv.ofBijective _ (image_bijective α)

theorem germEquiv_std {α : Type u} (x : α) : germEquiv α (std x) = gc α x := rfl

/-- Map from sequences to elements, for a constant type. -/
def germ (j : Stage) {α : Type u} (x : Sample → α) : Hy α :=
  (germEquiv α).symm (g j x)

theorem germ_eq {α : Type u} {x y : Sample → α} :
    germ j x = germ j y ↔ x =ᶠ[base j] y :=
  (germEquiv α).symm.injective.eq_iff.trans geq

theorem germ_const (j : Stage) {α : Type u} (x : α) :
    germ j (fun _ => x) = std x := (germEquiv α).symm_apply_apply (std x)

/-- Pure-germ lifting helpers on Hy. -/
def hyMap {α β : Type u} (f : α → β) (x : Hy α) : Hy β :=
  (germEquiv β).symm (G.map f (germEquiv α x))

def hyMap₂ {α β γ : Type u} (f : α → β → γ) (x : Hy α) (y : Hy β) : Hy γ :=
  (germEquiv γ).symm (G.map₂ f (germEquiv α x) (germEquiv β y))

theorem hyMap_std {α β : Type u} (f : α → β) (x : α) :
    hyMap f (std x) = std (f x) := by
  simp only [hyMap, germEquiv_std, gc, G.map_g]
  exact germ_const .first (f x)

theorem hyMap₂_std {α β γ : Type u} (f : α → β → γ) (x : α) (y : β) :
    hyMap₂ f (std x) (std y) = std (f x y) := by
  simp only [hyMap₂, germEquiv_std, gc, G.map₂_g]
  exact germ_const .first (f x y)

def hyPred {α : Type} (p : α → Prop) (x : Hy α) : Prop :=
  (germEquiv Prop (hyMap p x)).1 = (gc Prop True).1

def hyPred₂ {α β : Type} (p : α → β → Prop) (x : Hy α) (y : Hy β) : Prop :=
  (germEquiv Prop (hyMap₂ p x y)).1 = (gc Prop True).1

theorem hyMap_germ {α β : Type u} (f : α → β) (j : Stage) (x : Sample → α) :
    hyMap f (germ j x) = germ j (fun i => f (x i)) := by
  simp only [hyMap, germ, Equiv.apply_symm_apply, G.map_g]

theorem hyMap₂_germ {α β γ : Type u} (f : α → β → γ) (j : Stage) (x : Sample → α) (y : Sample → β) :
    hyMap₂ f (germ j x) (germ j y) = germ j (fun i => f (x i) (y i)) := by
  simp only [hyMap₂, germ, Equiv.apply_symm_apply, G.map₂_g]

theorem hyPred_iff {α : Type} (p : α → Prop) {j : Stage} {x : Sample → α} :
    hyPred p (germ j x) ↔ ∀ᶠ i in base j, p (x i) := by
  rw [hyPred, hyMap_germ, germ, Equiv.apply_symm_apply]
  change (↑((fun i => p (x i)) ∘ trim j) : Germ full Prop) = ↑((fun _ => True) ∘ trim Stage.first) ↔ _
  rw [Germ.coe_eq]
  change (∀ᶠ w in full, p (x (trim j w)) = True) ↔ ∀ᶠ w in full, p (x (trim j w))
  simp only [eq_iff_iff, iff_true]

theorem hyPred₂_iff {α β : Type} (p : α → β → Prop) {j : Stage} {x : Sample → α} {y : Sample → β} :
    hyPred₂ p (germ j x) (germ j y) ↔ ∀ᶠ i in base j, p (x i) (y i) := by
  rw [hyPred₂, hyMap₂_germ, germ, Equiv.apply_symm_apply]
  change (↑((fun i => p (x i) (y i)) ∘ trim j) : Germ full Prop) = ↑((fun _ => True) ∘ trim Stage.first) ↔ _
  rw [Germ.coe_eq]
  change (∀ᶠ w in full, p (x (trim j w)) (y (trim j w)) = True) ↔ ∀ᶠ w in full, p (x (trim j w)) (y (trim j w))
  simp only [eq_iff_iff, iff_true]

/-- Pair of germs at a common stage. -/
theorem hy_pair_germ {α β : Type u} (a : Hy α) (b : Hy β) :
    ∃ (j : Stage) (x : Sample → α) (y : Sample → β), germ j x = a ∧ germ j y = b := by
  obtain ⟨j, x, y, hx, hy⟩ := pair_surj (germEquiv α a) (germEquiv β b)
  exact ⟨j, x, y, (germEquiv α).symm_apply_eq.mpr hx, (germEquiv β).symm_apply_eq.mpr hy⟩

theorem hy_single_germ {α : Type u} (a : Hy α) :
    ∃ (j : Stage) (x : Sample → α), germ j x = a := by
  obtain ⟨j, x, hx⟩ := g_surj α (germEquiv α a)
  exact ⟨j, x, (germEquiv α).symm_apply_eq.mpr hx⟩

theorem hy_triple_germ {α β γ : Type u} (a : Hy α) (b : Hy β) (c : Hy γ) :
    ∃ (j : Stage) (x : Sample → α) (y : Sample → β) (z : Sample → γ),
      germ j x = a ∧ germ j y = b ∧ germ j z = c := by
  let ga := germEquiv α a; let gb := germEquiv β b; let gc' := germEquiv γ c
  let j := (support ga).joint ((support gb).joint (support gc'))
  obtain ⟨x, hx⟩ := support_le (d := ga) (j := j) (Stage.le_joint_left ..)
  obtain ⟨y, hy⟩ := support_le (d := gb) (j := j) ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))
  obtain ⟨z, hz⟩ := support_le (d := gc') (j := j) ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))
  exact ⟨j, x, y, z,
    (germEquiv α).symm_apply_eq.mpr hx,
    (germEquiv β).symm_apply_eq.mpr hy,
    (germEquiv γ).symm_apply_eq.mpr hz⟩

/-- Algebraic and order structure on Hy α (pure ultrafilter transfer). -/
instance {α : Type u} [Zero α] : Zero (Hy α) := ⟨std 0⟩
instance {α : Type u} [One α] : One (Hy α) := ⟨std 1⟩
instance {α : Type u} [Add α] : Add (Hy α) := ⟨hyMap₂ (· + ·)⟩
instance {α : Type u} [Neg α] : Neg (Hy α) := ⟨hyMap Neg.neg⟩
instance {α : Type u} [Sub α] : Sub (Hy α) := ⟨hyMap₂ (· - ·)⟩
instance {α : Type u} [Mul α] : Mul (Hy α) := ⟨hyMap₂ (· * ·)⟩
instance {α : Type u} [Inv α] : Inv (Hy α) := ⟨hyMap Inv.inv⟩
instance {α : Type u} [Div α] : Div (Hy α) := ⟨hyMap₂ (· / ·)⟩
instance {α : Type} [LE α] : LE (Hy α) := ⟨hyPred₂ (· ≤ ·)⟩
instance {α : Type} [LT α] : LT (Hy α) := ⟨hyPred₂ (· < ·)⟩
instance {α : Type u} [Max α] : Max (Hy α) := ⟨hyMap₂ max⟩
instance {α : Type u} [Min α] : Min (Hy α) := ⟨hyMap₂ min⟩

instance {α : Type u} [AddCommMonoid α] : AddCommMonoid (Hy α) :=
  { add_assoc := fun a b c => by
      obtain ⟨j, x, y, z, rfl, rfl, rfl⟩ := hy_triple_germ a b c
      change hyMap₂ (· + ·) (hyMap₂ (· + ·) (germ j x) (germ j y)) (germ j z) =
        hyMap₂ (· + ·) (germ j x) (hyMap₂ (· + ·) (germ j y) (germ j z))
      simp only [hyMap₂_germ, germ_eq]; exact Eventually.of_forall fun _ => add_assoc ..
    zero_add := fun a => by
      obtain ⟨j, x, rfl⟩ := hy_single_germ a
      change hyMap₂ (· + ·) (std 0) (germ j x) = germ j x
      rw [← germ_const j 0, hyMap₂_germ, germ_eq]; exact Eventually.of_forall fun _ => zero_add _, add_zero := fun a => by
      obtain ⟨j, x, rfl⟩ := hy_single_germ a
      change hyMap₂ (· + ·) (germ j x) (std 0) = germ j x
      rw [← germ_const j 0, hyMap₂_germ, germ_eq]; exact Eventually.of_forall fun _ => add_zero _
    nsmul := fun k a => hyMap (fun x => k • x) a
    nsmul_zero := fun a => by
      obtain ⟨j, x, rfl⟩ := hy_single_germ a
      change hyMap _ (germ j x) = std 0
      rw [← germ_const j 0, hyMap_germ, germ_eq]; exact Eventually.of_forall fun _ => zero_nsmul _
    nsmul_succ := fun k a => by
      obtain ⟨j, x, rfl⟩ := hy_single_germ a
      change hyMap _ (germ j x) = hyMap₂ (· + ·) (hyMap _ (germ j x)) (germ j x)
      simp only [hyMap_germ, hyMap₂_germ, germ_eq]
      exact Eventually.of_forall fun _ => AddMonoid.nsmul_succ k _, add_comm := fun a b => by
      obtain ⟨j, x, y, rfl, rfl⟩ := hy_pair_germ a b
      change hyMap₂ (· + ·) (germ j x) (germ j y) = hyMap₂ (· + ·) (germ j y) (germ j x)
      simp only [hyMap₂_germ, germ_eq]; exact Eventually.of_forall fun _ => add_comm .. }

instance {α : Type u} [AddCommGroup α] : AddCommGroup (Hy α) where
  neg_add_cancel a := by
    obtain ⟨j, x, rfl⟩ := hy_single_germ a
    change hyMap₂ (· + ·) (hyMap Neg.neg (germ j x)) (germ j x) = std 0
    rw [← germ_const j 0, hyMap_germ, hyMap₂_germ, germ_eq]
    exact Eventually.of_forall fun _ => neg_add_cancel _
  sub := (· - ·)
  sub_eq_add_neg a b := by
    obtain ⟨j, x, y, rfl, rfl⟩ := hy_pair_germ a b
    change hyMap₂ (· - ·) (germ j x) (germ j y) = hyMap₂ (· + ·) (germ j x) (hyMap Neg.neg (germ j y))
    simp only [hyMap_germ, hyMap₂_germ, germ_eq]; exact Eventually.of_forall fun _ => sub_eq_add_neg ..
  zsmul k a := hyMap (fun x => k • x) a
  zsmul_zero' a := by
    obtain ⟨j, x, rfl⟩ := hy_single_germ a
    change hyMap _ (germ j x) = std 0
    rw [← germ_const j 0, hyMap_germ, germ_eq]; exact Eventually.of_forall fun _ => zero_zsmul _
  zsmul_succ' k a := by
    obtain ⟨j, x, rfl⟩ := hy_single_germ a
    change hyMap _ (germ j x) = hyMap₂ (· + ·) (hyMap _ (germ j x)) (germ j x)
    simp only [hyMap_germ, hyMap₂_germ, germ_eq]
    exact Eventually.of_forall fun _ => SubNegMonoid.zsmul_succ' k _
  zsmul_neg' k a := by
    obtain ⟨j, x, rfl⟩ := hy_single_germ a
    change hyMap _ (germ j x) = hyMap Neg.neg (hyMap _ (germ j x))
    simp only [hyMap_germ, germ_eq]
    exact Eventually.of_forall fun _ => SubNegMonoid.zsmul_neg' k _

instance {α : Type u} [CommSemiring α] : CommSemiring (Hy α) where
  mul_assoc a b c := by
    obtain ⟨j, x, y, z, rfl, rfl, rfl⟩ := hy_triple_germ a b c
    change hyMap₂ (· * ·) (hyMap₂ (· * ·) (germ j x) (germ j y)) (germ j z) =
      hyMap₂ (· * ·) (germ j x) (hyMap₂ (· * ·) (germ j y) (germ j z))
    simp only [hyMap₂_germ, germ_eq]; exact Eventually.of_forall fun _ => mul_assoc ..
  one_mul a := by
    obtain ⟨j, x, rfl⟩ := hy_single_germ a
    change hyMap₂ (· * ·) (std 1) (germ j x) = germ j x
    rw [← germ_const j 1, hyMap₂_germ, germ_eq]; exact Eventually.of_forall fun _ => one_mul _
  mul_one a := by
    obtain ⟨j, x, rfl⟩ := hy_single_germ a
    change hyMap₂ (· * ·) (germ j x) (std 1) = germ j x
    rw [← germ_const j 1, hyMap₂_germ, germ_eq]; exact Eventually.of_forall fun _ => mul_one _
  zero_mul a := by
    obtain ⟨j, x, rfl⟩ := hy_single_germ a
    change hyMap₂ (· * ·) (std 0) (germ j x) = std 0
    rw [← germ_const j 0, hyMap₂_germ, germ_eq]; exact Eventually.of_forall fun _ => zero_mul _
  mul_zero a := by
    obtain ⟨j, x, rfl⟩ := hy_single_germ a
    change hyMap₂ (· * ·) (germ j x) (std 0) = std 0
    rw [← germ_const j 0, hyMap₂_germ, germ_eq]; exact Eventually.of_forall fun _ => mul_zero _
  left_distrib a b c := by
    obtain ⟨j, x, y, z, rfl, rfl, rfl⟩ := hy_triple_germ a b c
    change hyMap₂ (· * ·) (germ j x) (hyMap₂ (· + ·) (germ j y) (germ j z)) =
      hyMap₂ (· + ·) (hyMap₂ (· * ·) (germ j x) (germ j y)) (hyMap₂ (· * ·) (germ j x) (germ j z))
    simp only [hyMap₂_germ, germ_eq]; exact Eventually.of_forall fun _ => left_distrib ..
  right_distrib a b c := by
    obtain ⟨j, x, y, z, rfl, rfl, rfl⟩ := hy_triple_germ a b c
    change hyMap₂ (· * ·) (hyMap₂ (· + ·) (germ j x) (germ j y)) (germ j z) =
      hyMap₂ (· + ·) (hyMap₂ (· * ·) (germ j x) (germ j z)) (hyMap₂ (· * ·) (germ j y) (germ j z))
    simp only [hyMap₂_germ, germ_eq]; exact Eventually.of_forall fun _ => right_distrib ..
  mul_comm a b := by
    obtain ⟨j, x, y, rfl, rfl⟩ := hy_pair_germ a b
    change hyMap₂ (· * ·) (germ j x) (germ j y) = hyMap₂ (· * ·) (germ j y) (germ j x)
    simp only [hyMap₂_germ, germ_eq]; exact Eventually.of_forall fun _ => mul_comm ..
  natCast n := std (n : α)
  natCast_zero := by change std ((0 : ℕ) : α) = std 0; rw [Nat.cast_zero]
  natCast_succ n := by
    change std ((n + 1 : ℕ) : α) = hyMap₂ (· + ·) (std (n : α)) (std 1)
    rw [hyMap₂_std, Nat.cast_succ]
  npow k a := hyMap (fun x => x ^ k) a
  npow_zero a := by
    obtain ⟨j, x, rfl⟩ := hy_single_germ a
    change hyMap _ (germ j x) = std 1
    rw [← germ_const j 1, hyMap_germ, germ_eq]; exact Eventually.of_forall fun _ => pow_zero _
  npow_succ k a := by
    obtain ⟨j, x, rfl⟩ := hy_single_germ a
    change hyMap _ (germ j x) = hyMap₂ (· * ·) (hyMap _ (germ j x)) (germ j x)
    simp only [hyMap_germ, hyMap₂_germ, germ_eq]; exact Eventually.of_forall fun _ => pow_succ _ k

instance {α : Type u} [CommRing α] : CommRing (Hy α) where
  intCast k := std (k : α)
  intCast_ofNat n := by change std ((n : ℤ) : α) = std (n : α); rw [Int.cast_natCast]
  intCast_negSucc n := by
    change std ((Int.negSucc n) : α) = hyMap Neg.neg (std ((n + 1 : ℕ) : α))
    rw [hyMap_std, Int.cast_negSucc]

instance {α : Type u} [Field α] : Field (Hy α) where
  inv := Inv.inv
  div := Div.div
  div_eq_mul_inv a b := by
    obtain ⟨j, x, y, rfl, rfl⟩ := hy_pair_germ a b
    change hyMap₂ (· / ·) (germ j x) (germ j y) = hyMap₂ (· * ·) (germ j x) (hyMap Inv.inv (germ j y))
    simp only [hyMap_germ, hyMap₂_germ, germ_eq]; exact Eventually.of_forall fun _ => div_eq_mul_inv ..
  inv_zero := by
    change hyMap Inv.inv (std 0) = std 0; rw [hyMap_std, inv_zero]
  mul_inv_cancel a ha := by
    obtain ⟨j, x, rfl⟩ := hy_single_germ a
    have hne : ∀ᶠ i in base j, x i ≠ 0 := by
      have hnot : ¬ (x =ᶠ[base j] fun _ => (0 : α)) := fun h => ha (by
        change germ j x = std 0; rw [← germ_const j 0, germ_eq]; exact h)
      exact (Ultrafilter.eventually_or (f := uf.map (trim j))).mp
        (Eventually.of_forall fun i => eq_or_ne (x i) 0) |>.resolve_left hnot
    change hyMap₂ (· * ·) (germ j x) (hyMap Inv.inv (germ j x)) = std 1
    rw [← germ_const j 1, hyMap_germ, hyMap₂_germ, germ_eq]
    exact hne.mono fun i hi => mul_inv_cancel₀ hi
  exists_pair_ne := ⟨std 0, std 1, fun h => by
    have e : gc α 0 = gc α 1 := congrArg (germEquiv α) h
    exact zero_ne_one (gc_inj α e)⟩
  ratCast q := std (q : α)
  ratCast_def q := by
    change std ((q : α)) = hyMap₂ (· / ·) (std (q.num : α)) (std (q.den : α))
    rw [hyMap₂_std, Rat.cast_def]
  qsmul q a := hyMap (fun x => q • x) a
  qsmul_def q a := by
    obtain ⟨j, x, rfl⟩ := hy_single_germ a
    change hyMap (fun x => q • x) (germ j x) = hyMap₂ (· * ·) (std (q : α)) (germ j x)
    rw [← germ_const j (q : α), hyMap_germ, hyMap₂_germ, germ_eq]
    exact Eventually.of_forall fun _ => Rat.smul_def q _
  nnratCast q := std (q : α)
  nnratCast_def q := by
    change std ((q : α)) = hyMap₂ (· / ·) (std (q.num : α)) (std (q.den : α))
    rw [hyMap₂_std, NNRat.cast_def]
  nnqsmul q a := hyMap (fun x => q • x) a
  nnqsmul_def q a := by
    obtain ⟨j, x, rfl⟩ := hy_single_germ a
    change hyMap (fun x => q • x) (germ j x) = hyMap₂ (· * ·) (std (q : α)) (germ j x)
    rw [← germ_const j (q : α), hyMap_germ, hyMap₂_germ, germ_eq]
    exact Eventually.of_forall fun _ => NNRat.smul_def q _

instance {α : Type} [LinearOrder α] : LinearOrder (Hy α) where
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl a := by
    obtain ⟨j, x, rfl⟩ := hy_single_germ a
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => le_rfl)
  le_trans a b c hab hbc := by
    obtain ⟨j, x, y, z, rfl, rfl, rfl⟩ := hy_triple_germ a b c
    exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp hab |>.and
      ((hyPred₂_iff (· ≤ ·)).mp hbc)).mono fun _ h => le_trans h.1 h.2)
  le_antisymm a b hab hba := by
    obtain ⟨j, x, y, rfl, rfl⟩ := hy_pair_germ a b
    exact germ_eq.mpr (((hyPred₂_iff (· ≤ ·)).mp hab |>.and
      ((hyPred₂_iff (· ≤ ·)).mp hba)).mono fun _ h => le_antisymm h.1 h.2)
  le_total a b := by
    obtain ⟨j, x, y, rfl, rfl⟩ := hy_pair_germ a b
    exact (Ultrafilter.eventually_or (f := uf.map (trim j))).mp
      (Eventually.of_forall fun i => le_total (x i) (y i))
      |>.imp (hyPred₂_iff (· ≤ ·)).mpr (hyPred₂_iff (· ≤ ·)).mpr
  lt_iff_le_not_ge a b := by
    obtain ⟨j, x, y, rfl, rfl⟩ := hy_pair_germ a b
    change hyPred₂ (· < ·) (germ j x) (germ j y) ↔
      hyPred₂ (· ≤ ·) (germ j x) (germ j y) ∧ ¬ hyPred₂ (· ≤ ·) (germ j y) (germ j x)
    simp only [hyPred₂_iff]
    constructor
    · intro h
      exact ⟨h.mono fun _ hi => hi.le, fun hge =>
        ((h.and hge).mono fun _ ⟨hl, hg⟩ => not_le_of_gt hl hg).exists.elim fun _ => id⟩
    · rintro ⟨hle, hng⟩
      have hne : ∀ᶠ i in base j, y i ≠ x i :=
        (Ultrafilter.eventually_or (f := uf.map (trim j))).mp
          (Eventually.of_forall fun i => eq_or_ne (y i) (x i)) |>.resolve_left
          (fun h : ∀ᶠ i in base j, y i = x i => hng (h.mono fun _ hi => hi.le))
      exact (hle.and hne).mono fun _ ⟨hl, hn⟩ => lt_of_le_of_ne hl hn.symm
  max_def a b := by
    obtain ⟨j, x, y, rfl, rfl⟩ := hy_pair_germ a b
    classical
    by_cases h : germ j x ≤ germ j y
    · rw [if_pos h]
      change hyMap₂ max (germ j x) (germ j y) = germ j y
      rw [hyMap₂_germ, germ_eq]
      exact ((hyPred₂_iff (· ≤ ·)).mp h).mono fun _ hi => max_eq_right hi
    · rw [if_neg h]
      change hyMap₂ max (germ j x) (germ j y) = germ j x
      rw [hyMap₂_germ, germ_eq]
      have hgt : ∀ᶠ i in base j, y i < x i :=
        ((Ultrafilter.eventually_or (f := uf.map (trim j))).mp
          (Eventually.of_forall fun i => le_or_gt (x i) (y i))).resolve_left
          (fun hle => h ((hyPred₂_iff (· ≤ ·)).mpr hle))
      exact hgt.mono fun _ hi => max_eq_left hi.le
  min_def a b := by
    obtain ⟨j, x, y, rfl, rfl⟩ := hy_pair_germ a b
    classical
    by_cases h : germ j x ≤ germ j y
    · rw [if_pos h]
      change hyMap₂ min (germ j x) (germ j y) = germ j x
      rw [hyMap₂_germ, germ_eq]
      exact ((hyPred₂_iff (· ≤ ·)).mp h).mono fun _ hi => min_eq_left hi
    · rw [if_neg h]
      change hyMap₂ min (germ j x) (germ j y) = germ j y
      rw [hyMap₂_germ, germ_eq]
      have hgt : ∀ᶠ i in base j, y i < x i :=
        ((Ultrafilter.eventually_or (f := uf.map (trim j))).mp
          (Eventually.of_forall fun i => le_or_gt (x i) (y i))).resolve_left
          (fun hle => h ((hyPred₂_iff (· ≤ ·)).mpr hle))
      exact hgt.mono fun _ hi => min_eq_right hi.le
  toDecidableLE := Classical.decRel _

instance {α : Type} [Field α] [LinearOrder α] [IsStrictOrderedRing α] :
    IsStrictOrderedRing (Hy α) :=
  { add_le_add_left := fun a b hab c => by
      obtain ⟨j, x, y, z, rfl, rfl, rfl⟩ := hy_triple_germ a b c
      change hyPred₂ (· ≤ ·) (germ j x) (germ j y) at hab
      change hyPred₂ (· ≤ ·) (hyMap₂ (· + ·) (germ j x) (germ j z)) (hyMap₂ (· + ·) (germ j y) (germ j z))
      simp only [hyMap₂_germ, hyPred₂_iff] at hab ⊢
      exact hab.mono fun _ h => add_le_add_left h _
    le_of_add_le_add_left := fun a b c h => by
      obtain ⟨j, x, y, z, rfl, rfl, rfl⟩ := hy_triple_germ a b c
      change hyPred₂ (· ≤ ·) (hyMap₂ (· + ·) (germ j x) (germ j y)) (hyMap₂ (· + ·) (germ j x) (germ j z)) at h
      change hyPred₂ (· ≤ ·) (germ j y) (germ j z)
      simp only [hyMap₂_germ, hyPred₂_iff] at h ⊢
      exact h.mono fun _ hi => le_of_add_le_add_left hi
    zero_le_one := by
      change hyPred₂ (· ≤ ·) (std 0) (std 1)
      rw [← germ_const Stage.first (0 : α), ← germ_const Stage.first (1 : α)]
      exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => zero_le_one)
    mul_lt_mul_of_pos_left := fun a ha b c hbc => by
      obtain ⟨j, x, y, z, rfl, rfl, rfl⟩ := hy_triple_germ a b c
      have ha' : ∀ᶠ i in base j, 0 < x i := by
        change hyPred₂ (· < ·) (std 0) (germ j x) at ha
        rw [← germ_const j (0 : α)] at ha
        exact (hyPred₂_iff (· < ·)).mp ha
      change hyPred₂ (· < ·) (germ j y) (germ j z) at hbc
      change hyPred₂ (· < ·) (hyMap₂ (· * ·) (germ j x) (germ j y)) (hyMap₂ (· * ·) (germ j x) (germ j z))
      simp only [hyMap₂_germ, hyPred₂_iff] at hbc ⊢
      exact (ha'.and hbc).mono fun _ ⟨h1, h2⟩ => mul_lt_mul_of_pos_left h2 h1
    mul_lt_mul_of_pos_right := fun a ha b c hbc => by
      obtain ⟨j, x, y, z, rfl, rfl, rfl⟩ := hy_triple_germ a b c
      have ha' : ∀ᶠ i in base j, 0 < x i := by
        change hyPred₂ (· < ·) (std 0) (germ j x) at ha
        rw [← germ_const j (0 : α)] at ha
        exact (hyPred₂_iff (· < ·)).mp ha
      change hyPred₂ (· < ·) (germ j y) (germ j z) at hbc
      change hyPred₂ (· < ·) (hyMap₂ (· * ·) (germ j y) (germ j x)) (hyMap₂ (· * ·) (germ j z) (germ j x))
      simp only [hyMap₂_germ, hyPred₂_iff] at hbc ⊢
      exact (ha'.and hbc).mono fun _ ⟨h1, h2⟩ => mul_lt_mul_of_pos_right h2 h1
    exists_pair_ne := ⟨std 0, std 1, fun h => zero_ne_one (gc_inj α (congrArg (germEquiv α) h))⟩ }


end Conjectures.Bsd.ShaAvArenaV2.NSA
