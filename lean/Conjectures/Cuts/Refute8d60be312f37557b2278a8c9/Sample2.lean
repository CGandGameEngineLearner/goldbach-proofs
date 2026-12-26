import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Sample

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- C02.Stamp.Basic -/
noncomputable section FromC02StampBasic

noncomputable section

open ErhDzBsd.NumberTheory.Transcendence.Tensor (Plane)
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
open scoped Classical
open Conjectures.Bsd.BookModel.Layout

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Gen

variable {K : Type} [Field K] {C : Tariff K}
  {R A : Type}

lemma exists_ne_T {g : Gen K R} (h : g.T ≠ 0) : ∃ r x, g.T r x ≠ 0 := by
  contrapose! h
  ext; exact h _ _

lemma T_ne {g : Gen K R} {r x} (h : g.T r x ≠ 0) : g.T ≠ 0 :=
  fun e => h (congrArg (fun m => m r x) e)

lemma rows_T_ne_iff (g : Gen K R) {f : A → R} (hf : Function.Surjective f) :
    (g.rows f).T ≠ 0 ↔ g.T ≠ 0 := by
  constructor
  · intro h
    obtain ⟨a,x,h⟩ := exists_ne_T h
    exact T_ne (r := f a) (x := x) h
  · intro h
    obtain ⟨r,x,h⟩ := exists_ne_T h
    obtain ⟨a,rfl⟩ := hf r
    exact T_ne (r := a) (x := x) h

lemma prod_T_ne_iff (g : Gen K R) (h : Gen K A) :
    (g.prod h).T ≠ 0 ↔ g.T ≠ 0 ∧ h.T ≠ 0 := by
  constructor
  · intro p
    obtain ⟨⟨r,a⟩,⟨x,y⟩,p⟩ := exists_ne_T p
    obtain ⟨q,u⟩ := mul_ne_zero_iff.mp (show g.T r x * h.T a y ≠ 0 from p)
    exact ⟨T_ne q, T_ne u⟩
  · rintro ⟨p,q⟩
    obtain ⟨r,x,p⟩ := exists_ne_T p
    obtain ⟨a,y,q⟩ := exists_ne_T q
    exact T_ne (r := (r,a)) (x := (x,y)) (mul_ne_zero p q)

lemma wire_T_ne (K R : Type) [Field K] [Finite R] [Nonempty R] (p : Plane) :
    (wire K R p).T ≠ 0 := by
  let r := Classical.arbitrary R
  refine T_ne (r := r) (x := r) ?_
  simp [wire]

lemma Iso.ne_iff {g h : Gen K R} {e} (he : g.Iso h e) : g.T ≠ 0 ↔ h.T ≠ 0 := by
  constructor
  · intro p
    obtain ⟨r,x,p⟩ := exists_ne_T p
    rw [he.tensor] at p
    exact T_ne p
  · intro p
    obtain ⟨r,x,p⟩ := exists_ne_T p
    rw [he.symm.tensor] at p
    exact T_ne p

lemma iso_wire_prod [Finite R] [Finite A] {Z : Type} [Finite Z]
    (e : R × A ≃ Z) (p : Plane) :
    Iso (((wire K R p).prod (wire K A p)).rows e.symm) (wire K Z p) e := by
  refine ⟨?_, fun _ => add_zero 0, ?_⟩
  · intro q x y
    change R × A at x y
    change ((q = p → x.1 = y.1) ∧ (q = p → x.2 = y.2)) ↔ (q = p → e x = e y)
    rw [← forall_and, e.apply_eq_iff_eq, Prod.ext_iff]
  · intro r x
    change R × A at x
    change (if (e.symm r).1 = x.1 then (1 : K) else 0) *
      (if (e.symm r).2 = x.2 then 1 else 0) =
      (if r = e x then 1 else 0)
    simp [← Equiv.symm_apply_eq, Prod.ext_iff, ite_and]
    split_ifs <;> rfl

lemma iso_wire [Finite R] [Finite A] (e : R ≃ A) (p : Plane) :
    Iso ((wire K R p).rows e.symm) (wire K A p) e := by
  refine ⟨fun _ _ _ => forall_congr' fun _ => e.apply_eq_iff_eq.symm, fun _ => rfl, ?_⟩
  intro r x
  change R at x
  change (if e.symm r = x then (1 : K) else 0) = (if r = e x then 1 else 0)
  simp [Equiv.symm_apply_eq]

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Gen

namespace Conjectures.Bsd.BookModel.Stamp

variable {K : Type} {I : Type 1} {u : Ultrafilter I}
  {R A : I → Type} {g : ∀ i, Gen K (R i)} {h : ∀ i, Gen K (A i)}
  {τ : Type} {D : Decor τ} {L M : Layout τ}

lemma Caged.mono (hg : Caged u g) (p : ∀ᶠ i in u, (h i).supp ⊆ (g i).supp) : Caged u h :=
  let ⟨b,q⟩ := hg; ⟨b,p.mp (q.mono fun _ hi e x hx => hi x (e hx))⟩

lemma Caged.translate (hg : Caged u g) (v : Plane) :
    Caged u (fun i => (g i).move (· - v)) := by
  obtain ⟨b,hb⟩ := hg
  refine ⟨b + ‖v‖, hb.mono fun i hi x hx => ?_⟩
  change x ∈ ((g i).view.map _).supp at hx
  rw [View.supp_map] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  exact (norm_sub_le y v).trans (add_le_add_left (hi y hy) _)

lemma caged_const {X : Type} (g : Gen K X) : Caged u (fun _ => g) := by
  obtain ⟨b,hb⟩ := ((show g.supp.Finite from g.view.fin).image (‖·‖)).bddAbove
  exact ⟨b, Eventually.of_forall fun _ _ h => hb ⟨_,h,rfl⟩⟩

variable [Field K]

lemma caged_wire (K : Type) [Field K] (u : Ultrafilter I)
    (R : I → Type) [∀ i, Finite (R i)] (p : Plane) :
    Caged u (fun i => Gen.wire K (R i) p) :=
  ⟨‖p‖, Eventually.of_forall fun i _ h =>
    le_of_eq (congrArg _ (View.supp_atom p (R i) h))⟩

lemma caged_origin [∀ i, Finite (R i)] : Caged u (origin K R) := caged_wire ..

lemma caged_idCard (K : Type) [Field K] (u : Ultrafilter I) (D : Decor τ) (L) :
    Caged u (fun _ => D.idCard K L) := caged_const _

lemma live_origin [∀ i, Finite (R i)] [∀ i, Nonempty (R i)] : Live u (origin K R) :=
  Eventually.of_forall fun _ => Gen.wire_T_ne _ _ _

lemma live_idCard (K : Type) [Field K] (u : Ultrafilter I) (D : Decor τ) (L) :
    Live u (fun _ => D.idCard K L) :=
  Eventually.of_forall fun _ => Gen.wire_T_ne _ _ _

lemma Caged.prod (hg : Caged u g) (hh : Caged u h) :
    Caged u (fun i => (g i).prod (h i)) := by
  obtain ⟨a,ha⟩ := hg
  obtain ⟨b,hb⟩ := hh
  refine ⟨max a b, (ha.and hb).mono fun i hi p hp => ?_⟩
  rcases View.supp_prod (g i).view (h i).view hp with hg|hh
  · exact le_max_of_le_left (hi.1 p hg)
  · exact le_max_of_le_right (hi.2 p hh)

omit [Field K] in
lemma Caged.rows (hg : Caged u g) (f : ∀ i, A i → R i) :
    Caged u (fun i => (g i).rows (f i)) := hg

lemma Caged.joint [∀ i, Fintype (R i)] {y : ∀ i, Gen K (R i × D.Let L)}
    (hg : Caged u g) (hy : Caged u y) (J : ℝ) :
    Caged u (D.joint J g y) :=
  (hg.translate (J • D.dir)).prod hy

lemma live_prod_iff :
    Live u (fun i => (g i).prod (h i)) ↔ Live u g ∧ Live u h := by
  simp only [Live, Gen.prod_T_ne_iff, eventually_and]

variable {a : I → Card K D L} {b : I → Card K D M}

lemma Caged.mul (ha : Caged u a) (hb : Caged u b) :
    Caged u (fun i => D.prod (a i) (b i)) := ha.prod hb

lemma live_mul_iff :
    Live u (fun i => D.prod (a i) (b i)) ↔ Live u a ∧ Live u b := by
  rw [← live_prod_iff]
  exact eventually_congr (Eventually.of_forall fun i =>
    Gen.rows_T_ne_iff _ (pack L M D.alpha).symm.surjective)

lemma Live.mul (ha : Live u a) (hb : Live u b) :
    Live u (fun i => D.prod (a i) (b i)) := live_mul_iff.mpr ⟨ha,hb⟩

omit [Field K] in
lemma Caged.rename (ha : Caged u a) (e : Hom L M) :
    Caged u (fun i => D.rename e (a i)) := ha

lemma live_rename_iff (e : Hom L M) :
    Live u (fun i => D.rename e (a i)) ↔ Live u a := by
  exact eventually_congr (Eventually.of_forall fun i =>
    Gen.rows_T_ne_iff _ (e.relabel D.alpha).symm.surjective)

variable [CharZero K] {S : Setup K I} {s : Spec S}

instance Setup.full (S : Setup K I) (i : I) : (S.C i).Full := ⟨fun h => (S.na i h).elim⟩

lemma Spec.eventually_fst (s : Spec S) {p : I → Prop} :
    (∀ᶠ x : S.Pair in s.u, p (Sigma.fst x)) ↔ ∀ᶠ i in S.u, p i := by rw [← s.map]; rfl

lemma Spec.mkMoney_const (s : Spec S) (c : ℝ) :
    s.mkMoney (fun _ => c) = Money.cast s.u c := rfl

lemma coe_unbotD {α : Type*} {x : WithBot α} (h : x ≠ ⊥) (a : α) : ↑(x.unbotD a) = x := by
  cases x
  · contradiction
  · rfl

namespace Hand

variable (F : Hand s D) {a' : I → Card K D L}

lemma val_cash (ha : Caged S.u a) (la : Live S.u a) :
    F.val a = ↑(F.cash a) := (coe_unbotD ((F.ne_bot ha).mpr la) _).symm

lemma val_tax (L : Layout τ) :
    F.val (fun _ => D.idCard K L) = ↑(F.tax L) :=
  F.val_cash (caged_idCard ..) (live_idCard ..)

lemma cheaper_zero (ha : Caged S.u a) (ha' : Caged S.u a')
    (le : ∀ᶠ i in S.u, Gen.Cheaper (S.C i) (a i) (a' i) 0) : F.val a ≤ F.val a' := by
  simpa only [Spec.mkMoney_const, map_zero, WithBot.coe_zero, add_zero]
    using F.cheaper (c := fun _ => 0) ha ha' le

lemma val_congr (ha : Caged S.u a) (ha' : Caged S.u a')
    (eq : a =ᶠ[S.u] a') : F.val a = F.val a' :=
  le_antisymm
    (F.cheaper_zero ha ha' (eq.mono fun _ h => by rw [h]; exact .refl _))
    (F.cheaper_zero ha' ha (eq.mono fun _ h => by rw [h]; exact .refl _))

lemma val_iso [ScoreAPI] (ha : Caged S.u a) (ha' : Caged S.u a')
    (he : ∀ᶠ i in S.u, ∃ e, Gen.Iso (a i) (a' i) e) : F.val a = F.val a' :=
  le_antisymm
    (F.cheaper_zero ha ha' (he.mono fun _ e => e.choose_spec.cheaper))
    (F.cheaper_zero ha' ha (he.mono fun _ e => e.choose_spec.symm.cheaper))

end Hand

omit [CharZero K] in
lemma Decor.iso_idCard (D : Decor τ) (K : Type) [Field K] (L M) :
    Gen.Iso (D.prod (D.idCard K L) (D.idCard K M)) (D.idCard K _)
      (pack L M D.alpha) := by
  exact Gen.iso_wire_prod _ _

namespace Hand

variable [ScoreAPI] (F : Hand s D)

lemma tax_append (L M : Layout τ) :
    F.tax ((Layout.append L M)) = F.tax L + F.tax M := by
  apply WithBot.coe_injective
  rw [WithBot.coe_add, ← val_tax, ← val_tax, ← val_tax, ← F.prod
    (caged_idCard ..) (caged_idCard ..)]
  exact F.val_iso (caged_idCard ..) ((caged_idCard ..).mul (caged_idCard ..))
    (Eventually.of_forall fun _ => ⟨_, (D.iso_idCard ..).symm⟩)

lemma tax_rename (e : Hom L M) : F.tax L = F.tax M := by
  apply WithBot.coe_injective
  rw [← val_tax, ← val_tax, ← F.rename (caged_idCard ..) e]
  exact F.val_iso ((caged_idCard ..).rename e) (caged_idCard ..)
    (Eventually.of_forall fun _ => ⟨_, Gen.iso_wire (e.relabel D.alpha) 0⟩)

lemma tax_empty : F.tax Layout.empty = 0 := by
  have h := F.tax_rename (Hom.left Layout.empty)
  simpa only [F.tax_append, add_eq_right] using h

end Hand
end Conjectures.Bsd.BookModel.Stamp

end
end FromC02StampBasic

/- C02.Stamp.Raw -/
noncomputable section FromC02StampRaw

noncomputable section

open ErhDzBsd.NumberTheory.Transcendence.Tensor (Plane)
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
open scoped Classical
open Conjectures.Bsd.BookModel.Layout

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Gen

variable {K : Type} [Field K] {C : Tariff K}
  {R A : Type}

abbrev attach (z : Gen K Unit) (g : Gen K R) : Gen K R :=
  (z.prod g).rows (fun r => ((),r))

variable [Finite R]

abbrev socket {V : View Plane R} (hv : V.Separates) (g : Gen K R) :
    Gen K Unit where
  X := R × g.X
  view := V.prod g.view
  sep := hv.prod g.sep
  s := g.s ∘ Prod.snd
  hs := g.hs.comap _ (fun _ _ _ h => h.2)
  T := Matrix.of fun _ p => g.T p.1 p.2

lemma socket_ne_iff {V : View Plane R} (hv : V.Separates) (g : Gen K R) :
    (socket hv g).T ≠ 0 ↔ g.T ≠ 0 := by
  constructor
  · intro h
    obtain ⟨_, ⟨r,x⟩,p⟩ := exists_ne_T h
    exact T_ne (r := r) (x := x) p
  · intro h
    obtain ⟨r,x,p⟩ := exists_ne_T h
    exact T_ne (r := ()) (x := (r,x)) p

lemma Cheaper.socket_le [ScoreAPI] [C.Full] {g h : Gen K R} {c : ℝ}
    (p : Cheaper C g h c) (P : Price Site C) {V : View Plane R} (hv : V.Separates) :
    ask P (socket hv g) ≤ ask P (socket hv h) + ↑c := by
  let := Fintype.ofFinite R
  let z : Gen K R :=
    { X := R, view := V, sep := hv, s := 0, hs := .zero, T := 1 }
  have eq (a : Gen K R) : ask P (socket hv a) = pin P z a := by
    rw [pin_eq]
    refine ask_iso P (e := Equiv.refl (R × a.X))
      ⟨fun _ _ _ => Iff.rfl, fun i => (zero_add (a.s i.2)).symm, ?_⟩
    rintro _ ⟨r,x⟩
    change a.T r x = ∑ᶠ s, (1 : Matrix R R K) s r * a.T s x
    simp [finsum_eq_sum_of_fintype, Matrix.one_apply]
  rw [eq, eq]
  exact p P z

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Gen

namespace Conjectures.Bsd.BookModel.Stamp.Decor

variable {K : Type} [Field K] {τ : Type} (D : Decor τ) {L M : Layout τ}

lemma view_sep (L : Layout τ) : (D.view L).Separates :=
  fun _ _ h => funext fun i => h (D.site (L.tag i)) i rfl

abbrev asGen (g : Card K D L) := Gen.socket (D.view_sep L) g

abbrev blank (z : Gen K Unit) : Card K D Layout.empty :=
  z.rows (fun _ => ())

lemma view_pack (x y : D.Let L × D.Let M) (p : Plane) :
    (D.view ((Layout.append L M))).rel p (pack L M D.alpha x) (pack L M D.alpha y) ↔
      (D.view L).rel p x.1 y.1 ∧ (D.view M).rel p x.2 y.2 := by
  constructor
  · exact fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩
  · rintro ⟨h,k⟩ (i|i)
    · exact h i
    · exact k i

lemma view_relabel (e : Hom L M) (x y : D.Let L) (p : Plane) :
    (D.view M).rel p (e.relabel D.alpha x) (e.relabel D.alpha y) ↔
      (D.view L).rel p x y := by
  change (∀ j, p = D.site (M.tag j) → e.relabel D.alpha x j = e.relabel D.alpha y j) ↔
    (∀ i, p = D.site (L.tag i) → x i = y i)
  rw [e.e.symm.surjective.forall]
  simp only [Hom.relabel_apply, ← e.symm.tag_map, Hom.symm_e]
  refine forall_congr' fun j => imp_congr_right fun _ => ?_
  exact (cast_bijective _).injective.eq_iff

variable {C : Tariff K} (P : Price Site C)

lemma quote_eq (g : Card K D L) : D.quote P g = Gen.ask P (D.asGen g) := rfl

variable [ScoreAPI] [C.Full]

lemma quote_ne_bot (g : Card K D L) : D.quote P g ≠ ⊥ ↔ g.T ≠ 0 := by
  rw [quote_eq, Ne, Gen.ask_eq_bot]
  exact Gen.socket_ne_iff ..

lemma quote_le {g h : Card K D L} {c : ℝ} (p : Gen.Cheaper C g h c) :
    D.quote P g ≤ D.quote P h + ↑c :=
  p.socket_le P (D.view_sep L)

lemma quote_rename (e : Hom L M) (g : Card K D L) :
    D.quote P (D.rename e g) = D.quote P g := by
  rw [quote_eq, quote_eq]
  symm
  refine Gen.ask_iso P (e := (e.relabel D.alpha).prodCongr (Equiv.refl g.X))
    ⟨?_, fun _ => rfl, ?_⟩
  · intro p i j
    exact and_congr_left' (D.view_relabel e i.1 j.1 p).symm
  · rintro _ ⟨x,i⟩
    exact congrArg (fun y => g.T y i) ((e.relabel D.alpha).symm_apply_apply x).symm

lemma quote_prod (g : Card K D L) (h : Card K D M) :
    D.quote P (D.prod g h) = D.quote P g + D.quote P h := by
  rw [quote_eq, quote_eq, quote_eq, ← Gen.ask_prod]
  symm
  refine Gen.ask_iso P (e :=
      (Equiv.prodProdProdComm (D.Let L) g.X (D.Let M) h.X).trans
        ((pack L M D.alpha).prodCongr (Equiv.refl _)))
    ⟨?_, fun _ => rfl, ?_⟩
  · rintro p ⟨⟨x,i⟩,y,j⟩ ⟨⟨x',i'⟩,y',j'⟩
    exact and_and_and_comm.trans (and_congr_left' (D.view_pack (x,y) (x',y') p).symm)

  · intro _ _; rfl

lemma quote_blank (z : Gen K Unit) :
    D.quote P (D.blank z) = Gen.ask P z := by
  let e : D.Let Layout.empty × z.X ≃ z.X :=
    ⟨Prod.snd, fun i => (Classical.arbitrary _, i),
      fun _ => Prod.ext (Subsingleton.elim ..) rfl, fun _ => rfl⟩
  rw [quote_eq]
  refine Gen.ask_iso P (e := e) ⟨?_, fun _ => rfl, fun _ _ => rfl⟩
  intro p i j
  exact ⟨fun h => h.2, fun h => ⟨fun k => k.elim, h⟩⟩

end Conjectures.Bsd.BookModel.Stamp.Decor

namespace Conjectures.Bsd.BookModel.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

variable [ScoreAPI]

def Spec.raw (s : Spec S) (D : Decor τ) : Hand s D where
  val := s.ordinary D
  ne_bot := by
    intro L g _
    rw [ordinary, Money.bill_ne_bot]
    simp only [Decor.quote_ne_bot]
    exact s.eventually_fst (p := fun i => (g i).T ≠ 0)
  dominates _ := le_rfl
  empty _ := rfl
  prod := by
    intros
    simp only [ordinary, Decor.quote_prod, Money.bill_add]
  rename := by
    intros
    simp only [ordinary, Decor.quote_rename]
  cheaper := by
    intro L g h c _ _ p
    rw [ordinary, ordinary, mkMoney, ← Money.bill_coe, ← Money.bill_add]
    exact Money.bill_mono ((s.eventually_fst.mpr p).mono fun t ht => D.quote_le _ ht)

def Spec.ask (s : Spec S) (z : I → Gen K Unit) : WithBot (Money s.u) :=
  Money.bill s.u (fun t => Gen.ask t.2 (z t.1))

lemma Spec.ask_ne_bot (s : Spec S) {z : I → Gen K Unit} :
    s.ask z ≠ ⊥ ↔ Live S.u z := by
  rw [ask, Money.bill_ne_bot]
  simp only [Ne, Gen.ask_eq_bot]
  exact s.eventually_fst (p := fun i => (z i).T ≠ 0)

omit [ScoreAPI] [CharZero K] in
lemma Decor.attach_eq (D : Decor τ) (z : Gen K Unit) (g : Card K D L) :
    Gen.attach z g = D.rename (Hom.left L) (D.prod (D.blank z) g) := by
  rfl

variable (F : Hand s D) {z : I → Gen K Unit}

lemma Hand.val_blank (hz : Caged S.u z) :
    F.val (fun i => D.blank (z i)) = s.ask z := by
  rw [F.empty hz]
  simp only [Spec.ordinary, Spec.ask, Decor.quote_blank]

lemma Hand.val_attach {g : I → Card K D L} (hz : Caged S.u z) (hg : Caged S.u g) :
    F.val (fun i => Gen.attach (z i) (g i)) = s.ask z + F.val g := by
  simp only [D.attach_eq]
  have hz' : Caged S.u (fun i => D.blank (z i)) := hz
  rw [F.rename (hz'.mul hg), F.prod hz' hg, F.val_blank hz]

end Conjectures.Bsd.BookModel.Stamp

end
end FromC02StampRaw
