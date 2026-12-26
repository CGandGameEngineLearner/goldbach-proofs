import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Comparison
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Gates

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- C02.Stamp.Card -/
noncomputable section FromC02StampCard

noncomputable section

open ErhDzBsd.NumberTheory.Transcendence.Tensor (Plane)
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
open scoped Classical
open Conjectures.Bsd.BookModel.Layout

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Gen

variable {K : Type} [Field K] {R A : Type}

def contract (dir : Plane) (J : ℝ) [Fintype R] (x : Gen K R) (y : Gen K (R × A)) :
    Gen K A :=
  { ((x.move (· - J • dir)).prod y) with
    T := Matrix.of fun a p => ∑ r, x.T r p.1 * y.T (r, a) p.2 }

def pin [Finite A] {C : Tariff K} (P : Price Site C) (z g : Gen K A) : WithBot ℝ :=
  P.score ((z.view.prod g.view).map (cloud 1)) (fun p => z.s p.1 + g.s p.2)
    (fun p => ∑ᶠ a, z.T a p.1 * g.T a p.2)

def Mid [Finite A] (C : Tariff K) (g h k : Gen K A) (cost : ℝ) : Prop :=
  ∀ (P : Price Site C) (z : Gen K A),
    pin P z g + pin P z g ≤ pin P z h + pin P z k + ↑cost

def Cheaper [Finite A] (C : Tariff K) (g h : Gen K A) (cost : ℝ) : Prop :=
  ∀ (P : Price Site C) (z : Gen K A), pin P z g ≤ pin P z h + ↑cost

def Centered (g : Gen K R) : Prop := g.In ∅

structure PushMatrix (C : Tariff K) (g h : Gen K R) (b : ℝ)
    (M : Matrix h.X g.X K) : Prop where
  cost (y x) : C.scalar (M y x) ≤ ↑(b - h.s y + g.s x)
  acts (r y) : ∑ᶠ x, M y x * g.T r x = h.T r y

structure Pushes (C : Tariff K) (g h : Gen K R) (b : ℝ) : Prop where
  left : g.Centered
  right : h.Centered
  exists_matrix : ∃ M, PushMatrix C g h b M

structure Close (C : Tariff K) (g h : Gen K R) (b : ℝ) : Prop where
  fwd : Pushes C g h b
  rev : Pushes C h g b

structure Split (g : Gen K R) (sites : Finset Plane)
    (A B : Matrix R g.X K) : Prop where
  supp : g.supp ⊆ sites
  disjoint (p) (hp : p ∈ sites) (u v x y) :
    A u x ≠ 0 → B v y ≠ 0 → ¬ g.view.rel p x y
  total : g.T = A + B

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Gen

namespace Conjectures.Bsd.BookModel

def Layout.fold {τ : Type*} {E : Type*} (L : E → Layout τ) : List E → Layout τ
  | [] => empty
  | e :: l => (Layout.append (L e) (Layout.fold L l))

namespace Stamp

structure Decor (τ : Type) where
  alpha : τ → Type
  [finite : ∀ t, Fintype (alpha t)]
  [nonempty : ∀ t, Nonempty (alpha t)]
  site : τ → Plane
  dir : Plane
  unit : ‖dir‖ = 1

instance decorFinite {σ : Type} (D : Decor σ) (t) : Fintype (D.alpha t) := D.finite t
instance decorNonempty {σ : Type} (D : Decor σ) (t) : Nonempty (D.alpha t) := D.nonempty t

variable {τ : Type} {L M : Layout τ} {K : Type}

abbrev Decor.Let (D : Decor τ) (L : Layout τ) := L.Letters D.alpha

abbrev Card (K : Type) (D : Decor τ) (L : Layout τ) :=
  Gen K (D.Let L)

namespace Decor

variable (D : Decor τ)

def view (L : Layout τ) : View Plane (D.Let L) :=
  View.pi fun i => View.atom (D.site (L.tag i)) _

def spot (a : ℝ) : Plane := -(a • D.dir)

def rename (e : Hom L M) (g : Card K D L) : Card K D M :=
  g.rows (e.relabel D.alpha).symm

variable [Field K]

def quote {C : Tariff K} (P : Price Site C) (g : Card K D L) : WithBot ℝ :=
  P.score (((D.view L).prod g.view).map (cloud 1)) (g.s ∘ Prod.snd) g.tensor

def prod (g : Card K D L) (h : Card K D M) : Card K D ((Layout.append L M)) :=
  (g.prod h).rows (pack L M D.alpha).symm

def idCard (K : Type) [Field K] (L : Layout τ) : Card K D L :=
  Gen.wire K _ 0

def prodList {E : Type*} (leg : E → Layout τ) (g : ∀ e, Card K D (leg e)) :
    (l : List E) → Card K D (Layout.fold leg l)
  | [] => D.idCard K empty
  | e :: l => D.prod (g e) (prodList leg g l)

def mark (a : ℝ) (g : Card K D L) : Card K D L :=
  let X := Hom L L
  { g.prod ((Gen.wire K X 0).prod (Gen.wire K X (D.spot a))) with
    T := Matrix.of fun u p =>
      if p.2.1 = p.2.2 then (D.rename p.2.1 g).T u p.1 else 0 }

end Decor

def rent (a : ℝ) (L : Layout τ) : ℝ :=
  a * Real.log (Nat.card (Hom L L))

structure Setup (K : Type) [Field K] [CharZero K] (I : Type 1) where
  u : Ultrafilter I
  C : I → Tariff K
  na : ∀ i, ¬ (C i).arch
  rat (q : ℚ) (ε : ℝ) (h : 0 < ε) : ∀ᶠ i in u, (C i).scalar q ≤ ↑ε

variable [Field K] {I : Type 1} {R : I → Type}

def Caged (u : Ultrafilter I) (g : ∀ i, Gen K (R i)) : Prop :=
  ∃ B, ∀ᶠ i in u, ∀ p ∈ (g i).supp, ‖p‖ ≤ B

def Live (u : Ultrafilter I) (g : ∀ i, Gen K (R i)) : Prop :=
  ∀ᶠ i in u, (g i).T ≠ 0

variable [CharZero K]

def SeqClose (S : Setup K I) (g h : ∀ i, Gen K (R i)) (b : ℝ) : Prop :=
  ∀ c : ℝ, b < c → ∀ᶠ i in S.u, Gen.Close (S.C i) (g i) (h i) c

abbrev Setup.Pair (S : Setup K I) := Σ i, Price Site (S.C i)

structure Spec (S : Setup K I) where
  u : Ultrafilter S.Pair
  map : u.map Sigma.fst = S.u

end Stamp
end Conjectures.Bsd.BookModel

end
end FromC02StampCard

/- C02.Money -/
noncomputable section FromC02Money

noncomputable section
namespace Conjectures.Bsd.BookModel

open Filter Topology

variable {I : Type*} (U : Ultrafilter I)

private def small : Submodule ℝ (I → ℝ) :=
  { add_mem' := by
      intro _ _ hf hg
      change Tendsto _ _ _
      simpa only [zero_add] using! Tendsto.add hf hg
    carrier := {f | Tendsto f U (𝓝 0)}
    zero_mem' := tendsto_const_nhds
    smul_mem' := by
      intro c _ hf
      change Tendsto _ _ _
      simpa only [mul_zero] using! Tendsto.const_mul c hf }
section

def Money := (I → ℝ) ⧸ small U

namespace Money

abbrev addInst : AddCommGroup (Money U) :=
  inferInstanceAs (AddCommGroup ((I → ℝ) ⧸ small U))

instance : AddCommGroup (Money U) := addInst U

abbrev moduleInst : Module ℝ (Money U) :=
  inferInstanceAs (Module ℝ ((I → ℝ) ⧸ small U))

instance : Module ℝ (Money U) := moduleInst U

def mk : (I → ℝ) →ₗ[ℝ] Money U := (small U).mkQ

def cast : ℝ →ₗ[ℝ] Money U :=
  (mk U).comp ({ toFun := fun x _ => x, map_add' := by intros; rfl, map_smul' := by intros; rfl } : ℝ →ₗ[ℝ] (I → ℝ))

theorem mk_const (x : ℝ) : mk U (fun _ => x) = cast U x := rfl

theorem mk_surj : Function.Surjective (mk U) := (small U).mkQ_surjective

variable {U} {f g : I → ℝ}

theorem mk_eq :
    mk U f = mk U g ↔ Tendsto (fun i => f i - g i) U (𝓝 0) :=
  Submodule.Quotient.eq (small U)

theorem mk_zero :
    mk U f = 0 ↔ Tendsto f U (𝓝 0) := by
  rw [← map_zero (mk U), mk_eq]
  simp

theorem mk_congr (h : f =ᶠ[U] g) : mk U f = mk U g :=
  mk_eq.mpr (tendsto_const_nhds.congr' (h.mono fun _ hi => (sub_eq_zero.mpr hi).symm))

theorem mk_cast {r : ℝ} : mk U f = cast U r ↔ Tendsto f U (𝓝 r) := by
  rw [← mk_const, mk_eq]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa using h.add_const r
  · simpa using h.sub_const r

def gap (x y : Money U) : Prop :=
  ∃ f : I → ℝ, (∀ᶠ i in U, 0 ≤ f i) ∧ mk U f = y - x

instance : LE (Money U) where
  le := gap

theorem mk_mono (h : ∀ᶠ i in U, f i ≤ g i) : mk U f ≤ mk U g :=
  ⟨g-f, h.mono (fun _ hi => sub_nonneg.mpr hi), map_sub ..⟩

instance : LinearOrder (Money U) where
  toDecidableLE := Classical.decRel _
  le_refl x := by
    obtain ⟨_, rfl⟩ := mk_surj U x
    exact mk_mono (Eventually.of_forall fun _ => le_rfl)
  le_trans := by
    rintro _ _ _ ⟨a, h, e⟩ ⟨b, k, d⟩
    exact ⟨b+a, (k.and h).mono fun _ w => add_nonneg w.1 w.2,
      by rw [map_add, e, d, sub_add_sub_cancel]⟩
  le_total x y := by
    obtain ⟨_, rfl⟩ := mk_surj U x
    obtain ⟨_, rfl⟩ := mk_surj U y
    exact (Ultrafilter.eventually_or.mp (Eventually.of_forall fun _ => le_total ..)).imp
      mk_mono mk_mono
  le_antisymm := by
    rintro _ _ ⟨a, h, e⟩ ⟨b, k, d⟩
    have hab : mk U (a+b) = 0 := by rw [map_add, e, d, sub_add_sub_cancel, sub_self]
    exact sub_eq_zero.mp <| d.symm.trans <| mk_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (mk_zero.mp hab) k
        (h.mono fun _ hi => le_add_of_nonneg_left hi)

instance : IsOrderedAddMonoid (Money U) := by
  constructor <;> rintro _ _ ⟨a, h, e⟩ _ <;> exact ⟨a, h, by simp [e]⟩

instance : IsOrderedModule ℝ (Money U) :=
  .of_smul_nonneg (by
    rintro r hr _ ⟨a, h, e⟩
    exact ⟨r • a, h.mono fun _ hi => smul_nonneg hr hi, by rw [map_smul, e, sub_zero, sub_zero]⟩)

theorem cast_strictMono (U : Ultrafilter I) : StrictMono (cast U) := by
  intro r s h
  refine lt_of_le_of_ne (mk_mono (Eventually.of_forall fun _ => h.le)) ?_
  exact fun e => h.ne (tendsto_nhds_unique tendsto_const_nhds (mk_cast.mp e))

@[simp] theorem cast_lt {r s : ℝ} : cast U r < cast U s ↔ r < s := (cast_strictMono U).lt_iff_lt

@[simp] theorem cast_le {r s : ℝ} : cast U r ≤ cast U s ↔ r ≤ s := (cast_strictMono U).le_iff_le

@[simp] theorem cast_inj {r s : ℝ} : cast U r = cast U s ↔ r = s := (cast_strictMono U).injective.eq_iff

theorem eventually_mk_lt (h : mk U f < mk U g) : ∀ᶠ i in U, f i < g i := by
  simpa only [not_le] using Ultrafilter.eventually_not.mpr fun k => h.not_ge (mk_mono k)

theorem st_exists_between {x : Money U} {a b : ℝ} (ha : cast U a ≤ x) (hb : x ≤ cast U b) :
    ∃ r : ℝ, x = cast U r := by
  obtain ⟨f, rfl⟩ := mk_surj U x
  obtain ⟨a', ha'⟩ := exists_lt a
  obtain ⟨b', hb'⟩ := exists_gt b
  have l : ∀ᶠ i in U, a' < f i := eventually_mk_lt ((cast_strictMono U ha').trans_le ha)
  have u : ∀ᶠ i in U, f i < b' := eventually_mk_lt (hb.trans_lt (cast_strictMono U hb'))
  have mf : ∀ᶠ i in U, f i ∈ Set.Icc a' b' := (l.and u).mono fun _ h => ⟨h.1.le, h.2.le⟩
  obtain ⟨r, _, hr⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc (U.map f)
    (le_principal_iff.mpr mf)
  exact ⟨r, mk_cast.mpr hr⟩

theorem st_exists {x : Money U} {b : ℝ} (h : |x| ≤ cast U b) : ∃ r : ℝ, x = cast U r := by
  rw [abs_le, ← map_neg] at h
  exact st_exists_between h.1 h.2

theorem cast_pos {a : ℝ} : 0 < cast U a ↔ 0 < a := by rw [← cast_lt (U := U), map_zero]

theorem cast_nonneg {a : ℝ} : 0 ≤ cast U a ↔ 0 ≤ a := by rw [← cast_le (U := U), map_zero]

theorem exists_cast_pos_lt {x : Money U} (hx : 0 < x) :
    ∃ ε : ℝ, 0 < ε ∧ cast U ε < x := by
  rcases lt_or_ge (cast U 1) x with h|h
  · exact ⟨1, one_pos, h⟩
  obtain ⟨r, rfl⟩ := st_exists_between (a := 0) (by rw [map_zero]; exact hx.le) h
  obtain ⟨ε, hε, he⟩ := exists_between (cast_pos.mp hx)
  exact ⟨ε, hε, cast_strictMono U he⟩

theorem le_of_eps {x y : Money U} (h : ∀ ε : ℝ, 0 < ε → x ≤ y + cast U ε) : x ≤ y := by
  by_contra! k
  obtain ⟨_, he, hε⟩ := exists_cast_pos_lt (sub_pos.mpr k)
  exact (lt_sub_iff_add_lt'.mp hε).not_ge (h _ he)

theorem mk_le :
    mk U f ≤ mk U g ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, f i ≤ g i + ε := by
  constructor
  · intro h ε he
    have h' : mk U f < mk U (g + (fun _ => ε)) := by
      rw [map_add, mk_const]
      exact h.trans_lt (lt_add_of_pos_right _ (cast_pos.mpr he))
    exact (eventually_mk_lt h').mono fun _ h => h.le
  · intro h
    exact le_of_eps fun ε he => by rw [← mk_const, ← map_add]; exact mk_mono (h ε he)

instance : IsStrictOrderedModule ℝ (Money U) where
  toPosSMulStrictMono := PosSMulMono.toPosSMulStrictMono
  toSMulPosStrictMono := SMulPosMono.toSMulPosStrictMono

instance : Nontrivial (Money U) := ⟨0, _, (cast_pos.mpr one_pos).ne⟩

instance : DenselyOrdered (Money U) where
  dense x y h := by
    obtain ⟨_, he, hε⟩ := exists_cast_pos_lt (sub_pos.mpr h)
    exact ⟨_, lt_add_of_pos_right _ (cast_pos.mpr he), lt_sub_iff_add_lt'.mp hε⟩

theorem mk_add (f g : I → ℝ) :
    mk U (fun i => f i + g i) = mk U f + mk U g := map_add (mk U) f g

theorem mk_sub (f g : I → ℝ) :
    mk U (fun i => f i - g i) = mk U f - mk U g := map_sub (mk U) f g

theorem mk_mul (a : ℝ) (f : I → ℝ) :
    mk U (fun i => a * f i) = a • mk U f := map_smul (mk U) a f

open Classical in

def bill (U : Ultrafilter I) (p : I → WithBot ℝ) : WithBot (Money U) :=
  if ∀ᶠ i in U, p i = ⊥ then ⊥ else (mk U (fun i => (p i).unbotD 0))

variable {p q : I → WithBot ℝ}

theorem bill_eq_bot : bill U p = ⊥ ↔ ∀ᶠ i in U, p i = ⊥ := by
  unfold bill
  split <;> simp [*]

theorem bill_ne_bot : bill U p ≠ ⊥ ↔ ∀ᶠ i in U, p i ≠ ⊥ :=
  bill_eq_bot.not.trans Ultrafilter.eventually_not.symm

theorem bill_of_coe (h : ∀ᶠ i in U, p i = (f i : WithBot ℝ)) :
    bill U p = (mk U f : WithBot (Money U)) := by
  have k : ¬∀ᶠ i in U, p i = ⊥ :=
    Ultrafilter.eventually_not.mp (h.mono fun _ hi => by simp [hi])
  rw [bill, ite_eq_right k]
  exact congrArg _ (mk_congr (h.mono fun i hi => show (p i).unbotD 0 = f i by simp [hi]))

theorem bill_coe (U : Ultrafilter I) (f : I → ℝ) :
    bill U (fun i => (f i : WithBot ℝ)) = (mk U f : WithBot (Money U)) :=
  bill_of_coe (Eventually.of_forall fun _ => rfl)

theorem cases_bill (U : Ultrafilter I) (p : I → WithBot ℝ) :
    ((∀ᶠ i in U, p i = ⊥) ∧ bill U p = ⊥) ∨
    ∃ f : I → ℝ, (∀ᶠ i in U, p i = (f i : WithBot ℝ)) ∧ bill U p = (mk U f : WithBot (Money U)) := by
  by_cases h : bill U p = ⊥
  · exact .inl ⟨bill_eq_bot.mp h, h⟩
  · have k : ∀ᶠ i in U, p i = (((p i).unbotD 0 : ℝ) : WithBot ℝ) := (bill_ne_bot.mp h).mono (by
      intro i hi
      obtain ⟨_, he⟩ := WithBot.ne_bot_iff_exists.mp hi
      simp [← he])
    exact .inr ⟨_, k, bill_of_coe k⟩

theorem bill_le :
    bill U p ≤ bill U q ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, p i ≤ q i + ε := by
  rcases cases_bill U p with ⟨h,e⟩|⟨f,h,e⟩
  · rw [e]
    exact iff_of_true bot_le (fun _ _ => h.mono fun _ hi => by simp [hi])
  rcases cases_bill U q with ⟨k,d⟩|⟨g,k,d⟩
  · rw [e, d]
    refine iff_of_false (by simp) fun a => ?_
    obtain ⟨i, hi, ki, ai⟩ := (h.and (k.and (a _ one_pos))).exists
    simp [hi, ki] at ai
  rw [e, d, WithBot.coe_le_coe, mk_le]
  refine forall_congr' fun ε => imp_congr_right fun _ => eventually_congr ?_
  exact (h.and k).mono fun _ hik => by simp only [hik.1, hik.2, ← WithBot.coe_add, WithBot.coe_le_coe]

theorem bill_mono (h : ∀ᶠ i in U, p i ≤ q i) : bill U p ≤ bill U q :=
  bill_le.mpr fun _ he => h.mono fun _ hi =>
    hi.trans (le_add_of_nonneg_right (WithBot.coe_nonneg.mpr he.le))

theorem bill_congr (h : p =ᶠ[U] q) : bill U p = bill U q :=
  le_antisymm (bill_mono h.le) (bill_mono h.symm.le)

theorem bill_add (U : Ultrafilter I) (p q : I → WithBot ℝ) :
    bill U (fun i => p i + q i) = bill U p + bill U q := by
  rcases cases_bill U p with ⟨h,e⟩|⟨f,h,e⟩
  · rw [e, WithBot.bot_add, bill_eq_bot]
    exact h.mono fun _ hi => by simp [hi]
  rcases cases_bill U q with ⟨k,d⟩|⟨g,k,d⟩
  · rw [d, WithBot.add_bot, bill_eq_bot]
    exact k.mono fun _ ki => by simp [ki]
  rw [e, d, ← WithBot.coe_add, ← mk_add]
  exact bill_of_coe ((h.and k).mono fun _ hik => by simp [hik.1,hik.2])

end Money
end
end Conjectures.Bsd.BookModel

end
end FromC02Money

/- C02.MoneyLse -/
noncomputable section FromC02MoneyLse

noncomputable section
namespace Conjectures.Bsd.BookModel.Money

open Filter Topology
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (soft)

variable {I A : Type*} [Fintype A] {U : Ultrafilter I} {s : ℝ}

theorem bill_surj (U : Ultrafilter I) : Function.Surjective (bill U) := by
  rintro (_|x)
  · exact ⟨fun _ => ⊥, bill_eq_bot.mpr (Eventually.of_forall fun _ => rfl)⟩
  · obtain ⟨f, he⟩ := mk_surj U x
    exact ⟨_, (bill_coe U f).trans (congrArg _ he)⟩

def lse (s : ℝ) (p : A → WithBot (Money U)) : WithBot (Money U) :=
  bill U fun i => soft s fun a => (bill_surj U (p a)).choose i

private theorem mono0 (hs : 0 ≤ s) {p q : A → I → WithBot ℝ}
    (h : ∀ a, bill U (p a) ≤ bill U (q a)) :
    bill U (fun i => soft s fun a => p a i) ≤ bill U (fun i => soft s fun a => q a i) :=
  bill_le.mpr fun ε he => (eventually_all.mpr fun a => bill_le.mp (h a) ε he).mono fun _ hi => by
    rw [← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
    exact ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_mono hs hi

theorem lse_bill (hs : 0 ≤ s) (p : A → I → WithBot ℝ) :
    lse s (fun a => bill U (p a)) = bill U (fun i => soft s fun a => p a i) :=
  le_antisymm (mono0 hs fun _ => (bill_surj U _).choose_spec.le)
    (mono0 hs fun _ => (bill_surj U _).choose_spec.ge)

private theorem raise {t d : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : 0 ≤ d) (h : s ≤ t + d)
    (f : A → WithBot ℝ) :
    soft s f ≤ soft t f + ↑(d * Real.log (Fintype.card A)) := by
  have k := Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.soft_subadditive ht hd f (fun _ => 0)
  simp only [add_zero] at k
  refine (Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.soft_mono_width hs h f).trans (k.trans (add_le_add_right ?_ _))
  cases isEmpty_or_nonempty A
  · simp
  · simp [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_const]

theorem bill_soft {w : I → ℝ} (hw : ∀ᶠ i in U, 0 ≤ w i)
    (lim : Tendsto w U (𝓝 s)) (p : I → A → WithBot ℝ) :
    bill U (fun i => soft (w i) (p i)) = lse s (fun a => bill U (fun i => p i a)) := by
  have hs := ge_of_tendsto lim hw
  let err : I → ℝ := fun i => |w i - s| * Real.log (Fintype.card A)
  have e0 : bill U (fun i => (err i : WithBot ℝ)) = 0 := by
    rw [bill_coe, ← WithBot.coe_zero, WithBot.coe_eq_coe, mk_zero]
    simpa only [sub_self, abs_zero, zero_mul] using
      ((lim.sub_const s).abs.mul_const (Real.log (Fintype.card A)))
  have bound {p q : I → WithBot ℝ} (h : ∀ᶠ i in U, p i ≤ q i + err i) :
      bill U p ≤ bill U q := by
    simpa only [bill_add, e0, add_zero] using bill_mono h
  rw [lse_bill hs]
  exact le_antisymm
    (bound <| hw.mono fun _ hi => raise hi hs (abs_nonneg _) (by
      rw [← sub_le_iff_le_add']
      exact le_abs_self _) _)
    (bound <| hw.mono fun _ hi => raise hs hi (abs_nonneg _) (by
      rw [← sub_le_iff_le_add', abs_sub_comm]
      exact le_abs_self _) _)

omit [Fintype A] in
theorem joint_bill (p : A → WithBot (Money U)) :
    ∃ q : A → I → WithBot ℝ, p = fun a => bill U (q a) :=
  ⟨fun a => (bill_surj U (p a)).choose, funext fun a => (bill_surj U (p a)).choose_spec.symm⟩

theorem lse_mono (hs : 0 ≤ s) {p q : A → WithBot (Money U)}
    (h : ∀ a, p a ≤ q a) : lse s p ≤ lse s q := by
  obtain ⟨p,rfl⟩ := joint_bill p
  obtain ⟨q,rfl⟩ := joint_bill q
  rw [lse_bill hs, lse_bill hs]
  exact mono0 hs h

theorem lse_add_const (hs : 0 ≤ s) (p : A → WithBot (Money U)) (x : WithBot (Money U)) :
    lse s (fun a => p a + x) = lse s p + x := by
  obtain ⟨p,rfl⟩ := joint_bill p
  obtain ⟨x,rfl⟩ := bill_surj U x
  simp only [← bill_add, lse_bill hs, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]

theorem le_lse (hs : 0 ≤ s) (p : A → WithBot (Money U)) (a : A) : p a ≤ lse s p := by
  obtain ⟨p,rfl⟩ := joint_bill p
  rw [lse_bill hs]
  exact bill_mono (Eventually.of_forall fun i => ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.le_soft hs (fun b => p b i) a)

theorem lse_eq_bot (hs : 0 ≤ s) (p : A → WithBot (Money U)) :
    lse s p = ⊥ ↔ ∀ a, p a = ⊥ := by
  obtain ⟨p,rfl⟩ := joint_bill p
  simp only [lse_bill hs, bill_eq_bot, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_eq_bot, eventually_all]

theorem lse_const [Nonempty A] (hs : 0 ≤ s) (x : WithBot (Money U)) :
    lse s (fun _ : A => x) = x + ↑(cast U (s * Real.log (Fintype.card A))) := by
  obtain ⟨x,rfl⟩ := bill_surj U x
  rw [lse_bill hs (fun _ => x)]
  simp only [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_const, bill_add, bill_coe, mk_const]

theorem lse_le (hs : 0 ≤ s) {p : A → WithBot (Money U)} {x : WithBot (Money U)}
    (h : ∀ a, p a ≤ x) :
    lse s p ≤ x + ↑(cast U (s * Real.log (Fintype.card A))) := by
  cases isEmpty_or_nonempty A
  · rw [(lse_eq_bot hs p).mpr (fun a => isEmptyElim a)]
    exact bot_le
  · rw [← lse_const hs]
    exact lse_mono hs h

end Conjectures.Bsd.BookModel.Money

end
end FromC02MoneyLse

/- C02.Stamp.Hand -/
noncomputable section FromC02StampHand

noncomputable section

open ErhDzBsd.NumberTheory.Transcendence.Tensor (Plane)
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
open scoped Classical
open Conjectures.Bsd.BookModel.Layout

open scoped Topology

namespace Conjectures.Bsd.BookModel.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

def Spec.mkMoney (s : Spec S) (cost : I → ℝ) : Money s.u :=
  Money.mk s.u (fun t => cost t.1)

def Spec.ordinary (s : Spec S) (D : Decor τ) {L : Layout τ}
    (g : I → Card K D L) : WithBot (Money s.u) :=
  Money.bill s.u (fun t => D.quote t.2 (g t.1))

structure Hand (s : Spec S) (D : Decor τ) where
  val {L : Layout τ} (g : I → Card K D L) : WithBot (Money s.u)
  ne_bot {L : Layout τ} {g : I → Card K D L} : Caged S.u g → (val g ≠ ⊥ ↔ Live S.u g)
  dominates {L : Layout τ} {g : I → Card K D L} :
    Caged S.u g → s.ordinary D g ≤ val g
  empty {g : I → Card K D Layout.empty} :
    Caged S.u g → val g = s.ordinary D g
  prod {L M : Layout τ} {g : I → Card K D L} {h : I → Card K D M} :
    Caged S.u g → Caged S.u h →
    val (fun i => D.prod (g i) (h i)) = val g + val h
  rename {L M : Layout τ} {g : I → Card K D L} :
    Caged S.u g → ∀ e : Hom L M, val (fun i => D.rename e (g i)) = val g
  cheaper {L : Layout τ} {g h : I → Card K D L} {c : I → ℝ} :
    Caged S.u g → Caged S.u h →
    (∀ᶠ i in S.u, Gen.Cheaper (S.C i) (g i) (h i) (c i)) →
    val g ≤ val h + ↑(s.mkMoney c)

namespace Hand

def cash (h : Hand s D) (g : I → Card K D L) : Money s.u :=
  (h.val g).unbotD 0

def tax (h : Hand s D) (L : Layout τ) : Money s.u :=
  h.cash (fun _ => D.idCard K L)

def Direct (h : Hand s D) (J : ℝ) : Prop :=
  ∀ {L : Layout τ} {g : I → Card K D L}
    {A B : ∀ i, Matrix (D.Let L) (g i).X K} {sites : I → Finset Plane} {w : ℝ},
    Caged S.u g →
    (∀ᶠ i in S.u, 0 ∈ sites i ∧ D.spot J ∈ sites i ∧ (g i).Split (sites i) (A i) (B i)) →
    Tendsto (fun i => width (sites i)) S.u (𝓝 w) →
    h.val g = Money.lse w (fun b : Bool =>
      if b then h.val (fun i => (g i).set (A i)) else h.val (fun i => (g i).set (B i)))

end Hand

section Pairing

def origin (K : Type) [Field K] (R : I → Type) [∀ i, Finite (R i)] (i : I) : Gen K (R i) :=
  Gen.wire K _ 0

def Spec.rowPrice (s : Spec S) (J : ℝ) (R : I → Type) : Money s.u :=
  s.mkMoney (fun i => J * Real.log (Nat.card (R i)))

variable {R : I → Type} [∀ i, Fintype (R i)]

def Decor.joint (D : Decor τ) (J : ℝ) (x : ∀ i, Gen K (R i))
    (y : ∀ i, Gen K (R i × D.Let L)) : I → Card K D L :=
  fun i => Gen.contract D.dir J (x i) (y i)

def Hand.m (h : Hand s D) (J : ℝ) (x : ∀ i, Gen K (R i))
    (y : ∀ i, Gen K (R i × D.Let L)) : WithBot (Money s.u) :=
  h.val (D.joint J x y) + ↑(-h.tax L)

def Hand.q (h : Hand s D) (J : ℝ) (x : ∀ i, Gen K (R i))
    (y : ∀ i, Gen K (R i × D.Let L)) : WithBot (Money s.u) :=
  h.m J x y + ↑(-s.rowPrice J R)

end Pairing

def speed (L : Layout τ) (b : ℝ) : ℝ :=
  5000 * ((Nat.card L.idx : ℝ) + 1) * b^2

structure Ribbon (s : Spec S) (D : Decor τ) where
  hand : ℝ → Hand s D
  direct {J : ℝ} : 0 < J → (hand J).Direct J
  anti {J H : ℝ} : 0 < J → J ≤ H →
    ∀ {L : Layout τ} {g : I → Card K D L}, Caged S.u g →
      (hand H).val g ≤ (hand J).val g
  tax_eq (J H : ℝ) (L : Layout τ) : (hand J).tax L = (hand H).tax L
end Conjectures.Bsd.BookModel.Stamp

end
end FromC02StampHand

/- C02.Stamp.Pin -/
noncomputable section FromC02StampPin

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

def ask (P : Price Site C) (g : Gen K Unit) : WithBot ℝ :=
  P.score (g.view.map (cloud 1)) g.s (g.T ())

section
variable [ScoreAPI] [C.Full] (P : Price Site C)

lemma ask_eq_bot (g : Gen K Unit) :
    ask P g = ⊥ ↔ g.T = 0 := by
  rw [ask, P.score_eq_bot (g.sep.map _)]
  constructor
  · intro h
    ext ⟨⟩
    exact congrFun h _
  · intro h; rw [h]; rfl

lemma ask_congr {g h : Gen K Unit} {X : Type} (x : X → g.X) (y : X → h.X)
    (rel : ∀ p i j, g.view.rel p (x i) (x j) ↔ h.view.rel p (y i) (y j))
    (left : ∀ i, g.T () i ≠ 0 → i ∈ Set.range x)
    (right : ∀ i, h.T () i ≠ 0 → i ∈ Set.range y)
    (score : ∀ i, g.s (x i) = h.s (y i))
    (tensor : ∀ i, g.T () (x i) = h.T () (y i)) :
    ask P g = ask P h := by
  refine P.score_congr (g.sep.map _) (h.sep.map _) (g.hs.map _) (h.hs.map _) x y
    ?_ left right score tensor
  intro p i j
  exact forall_congr' fun a => forall_congr' fun _ => rel a i j

lemma ask_iso {g h : Gen K Unit} {e} (he : g.Iso h e) :
    ask P g = ask P h :=
  ask_congr P id e he.rel (fun i _ => ⟨i, rfl⟩) (fun i _ => e.surjective i) he.s (he.tensor ())

lemma ask_shift (g : Gen K Unit) (c : ℝ) :
    ask P (g.shift c) = ask P g + ↑c :=
  P.score_shift (g.sep.map _) (g.hs.map _) _ _

lemma ask_prod (g h : Gen K Unit) :
    ask P ((g.prod h).rows (fun _ => ((),()))) = ask P g + ask P h := by
  have H := P.score_tmul (g.sep.map (cloud 1)) (g.hs.map _) (h.sep.map (cloud 1))
    (h.hs.map _) (g.T ()) (h.T ())
  rw [← View.map_prod] at H
  exact H

lemma ask_translate (na : ¬ C.arch) (g : Gen K Unit) (e : Plane) :
    ask P (g.move (· + e)) = ask P g := by
  have h := P.score_transl na (g.sep.map (cloud 1)) (g.hs.map _) (g.T ()) (cloud 1 e)
  have eq : (· + cloud 1 e) ∘ cloud 1 = cloud 1 ∘ (· + e) := by
    funext x
    exact congrArg (WithLp.toLp 2) (Prod.ext (add_zero _) (smul_add (1 : ℝ) x e).symm)
  rw [View.map_map, eq, ← View.map_map] at h
  exact h

lemma ask_eq_hubPrice (g : Gen K Unit) (J : ℝ) :
    ask P g = P.hubPrice 1 g J := by
  refine P.score_congr (g.sep.map _)
    ((View.separates_atom ..).prod (g.sep.map _)) (g.hs.map _)
    ((g.hs.map _).comap Prod.snd (fun _ _ _ h => h.2))
    id (fun x => ((),x)) ?_ (fun i _ => ⟨i,rfl⟩) (fun i _ => ⟨i.2,rfl⟩)
    (fun _ => rfl) (fun _ => rfl)
  intro p i j
  exact ⟨fun h => ⟨fun _ => rfl, h⟩, fun h => h.2⟩

lemma Gets.ask_le [GetsAPI] {g h : Gen K Unit} {s : Finset Plane} {c : ℝ}
    (p : Gets C 1 s c g h) :
    ask P g ≤ ask P h + ↑c := by
  rw [ask_eq_hubPrice P _ 0, ask_eq_hubPrice P _ 0]
  exact p.hub P 0

end

abbrev traceProd (g h : Gen K R) : Gen K Unit :=
  { g.prod h with T := Matrix.of fun _ p => ∑ᶠ r, g.T r p.1 * h.T r p.2 }

section
variable [Finite R] (P : Price Site C)

lemma pin_eq (g h : Gen K R) :
    pin P g h = ask P (g.traceProd h) := rfl

variable [ScoreAPI] [C.Full]

lemma pin_iso {g h : Gen K R} {e} (he : g.Iso h e) (z : Gen K R) :
    pin P z g = pin P z h := by
  refine ask_iso P (g := z.traceProd g) (h := z.traceProd h)
    (e := (Equiv.refl z.X).prodCongr e) ⟨?_, ?_, ?_⟩
  · exact fun p i j => and_congr_right' (he.rel p i.2 j.2)
  · exact fun i => congrArg (z.s i.1 + ·) (he.s i.2)
  · intro r i
    exact finsum_congr (fun u => congrArg (z.T u i.1 * ·) (he.tensor u i.2))

lemma pin_comm (g h : Gen K R) : pin P g h = pin P h g := by
  rw [pin_eq, pin_eq]
  refine ask_iso P (e := Equiv.prodComm g.X h.X)
    ⟨fun _ _ _ => and_comm, fun i => add_comm (g.s i.1) (h.s i.2), fun _ i => ?_⟩
  exact finsum_congr (fun u => mul_comm (g.T u i.1) (h.T u i.2))

lemma pin_shift (z g : Gen K R) (c : ℝ) : pin P z (g.shift c) = pin P z g + ↑c := by
  rw [pin_eq, pin_eq, ← ask_shift]
  exact ask_iso P (e := Equiv.refl (z.X × g.X))
    ⟨fun _ _ _ => Iff.rfl, fun i => (add_assoc (z.s i.1) (g.s i.2) c).symm, fun _ _ => rfl⟩

lemma pin_translate (na : ¬ C.arch) (z g : Gen K R) (e : Plane) :
    pin P z (g.move (· + e)) = pin P (z.move (· - e)) g := by
  rw [pin_eq, pin_eq]
  refine Eq.trans ?_ (ask_translate P na _ e)
  refine ask_iso P (e := Equiv.refl (z.X × g.X))
    ⟨?_, fun _ => rfl, fun _ _ => rfl⟩
  have eq : z.view.prod (g.view.map (· + e)) =
      ((z.view.map (· - e)).prod g.view).map (· + e) := by
    rw [View.map_prod, View.map_map,
      show (· + e) ∘ (· - e) = id by funext x; exact sub_add_cancel .., View.map_id]
  intro p i j
  exact (congrArg (fun v => v.rel p i j) eq).to_iff

end

lemma traceProd_eq [Fintype R] (g h : Gen K R) :
    traceProd g h = (g.prod h).left
      (Matrix.of fun _ p => if p.1 = p.2 then 1 else 0) := by
  unfold traceProd left prod
  refine congrArg (fun T : Matrix Unit (g.X × h.X) K => {g.prod h with T}) ?_
  ext i p
  simp only [Matrix.mul_apply, Matrix.of_apply,
    finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  simp

lemma pin_left [Fintype R] [Fintype A] (P : Price Site C)
    (z : Gen K A) (M : Matrix A R K) (g : Gen K R) :
    pin P z (g.left M) = pin P (z.left M.transpose) g := by
  dsimp only [pin, left]
  refine congrArg (P.score _ _) ?_
  funext i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, finsum_eq_sum_of_fintype,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, mul_comm (z.T _ _) (M _ _)]

abbrev curryRight (z : Gen K (R × A)) (h : Gen K A) : Gen K R :=
  { z.prod h with T := Matrix.of fun r p => ∑ᶠ a, z.T (r,a) p.1 * h.T a p.2 }

lemma pin_prod [Finite R] [Finite A] [ScoreAPI] [C.Full]
    (P : Price Site C) (z : Gen K (R × A)) (g : Gen K R) (h : Gen K A) :
    pin P z (g.prod h) = pin P (z.curryRight h) g := by
  rw [pin_eq, pin_eq]
  refine ask_iso P (e :=
    ((Equiv.refl z.X).prodCongr (Equiv.prodComm g.X h.X)).trans
      (Equiv.prodAssoc ..).symm) ⟨?_, ?_, ?_⟩
  · exact fun _ _ _ => (and_congr_right' and_comm).trans and_assoc.symm
  · exact fun i => (congrArg (z.s i.1 + ·) (add_comm (g.s i.2.1) (h.s i.2.2))).trans
      (add_assoc ..).symm
  · let := Fintype.ofFinite R
    let := Fintype.ofFinite A
    rintro _ ⟨x,y,w⟩
    change (∑ᶠ p : R × A, z.T p x * (g.T p.1 y * h.T p.2 w)) =
      ∑ᶠ r, (∑ᶠ a, z.T (r,a) x * h.T a w) * g.T r y
    simp only [finsum_eq_sum_of_fintype, Fintype.sum_prod_type, Finset.sum_mul,
      mul_comm (g.T _ _) (h.T _ _), mul_assoc]

section
variable [Finite R] {g h k : Gen K R} {b c : ℝ}

lemma Gets.cheaper [ScoreAPI] [GetsAPI] [C.Full]
    {s : Finset Plane} (p : Gets C 1 s c g h) : Cheaper C g h c := by
  intro P z
  let := Fintype.ofFinite R
  let t := s ∪ z.finite_supp.toFinset
  have hz : z.In t := fun x hx => .inr (Finset.mem_union.mpr (.inr
    ((Set.Finite.mem_toFinset _).mpr hx)))
  have q := (Gets.refl hz).prod (p.weaken (Finset.subset_union_left (s₂ := _)))
  rw [zero_add] at q
  rw [pin_eq, pin_eq, traceProd_eq, traceProd_eq]
  exact (q.left _).ask_le P

lemma Cheaper.refl (g : Gen K R) : Cheaper C g g 0 := by intro P z; simp

lemma Cheaper.trans (p : Cheaper C g h b) (q : Cheaper C h k c) :
    Cheaper C g k (b+c) := by
  intro P z
  rw [add_comm b c, WithBot.coe_add, ← add_assoc]
  exact (p P z).trans (add_le_add_left (q P z) _)

lemma Cheaper.mono (p : Cheaper C g h b) (le : b ≤ c) : Cheaper C g h c :=
  fun P z => (p P z).trans (add_le_add_right (WithBot.coe_le_coe.mpr le) _)

end

lemma rows_eq_left [Fintype R] (g : Gen K R) (f : A → R) :
    g.rows f = g.left (Matrix.of fun a r => if f a = r then 1 else 0) := by
  unfold rows left
  refine congrArg (fun T : Matrix A g.X K => {g with T}) ?_
  ext
  simp [Matrix.mul_apply]

lemma Cheaper.left [Fintype R] [Finite A]
    {g h : Gen K R} {c : ℝ} (p : Cheaper C g h c) (M : Matrix A R K) :
    Cheaper C (g.left M) (h.left M) c := by
  let := Fintype.ofFinite A
  intro P z; rw [pin_left, pin_left]; exact p P _

lemma prod_swap (g : Gen K R) (h : Gen K A) :
    Iso (g.prod h) ((h.prod g).rows Prod.swap) (Equiv.prodComm ..) :=
  ⟨fun _ _ _ => and_comm, fun i => add_comm (g.s i.1) (h.s i.2),
    fun r i => mul_comm (g.T r.1 i.1) (h.T r.2 i.2)⟩

section
variable [Finite R] [Finite A] {g h : Gen K R} {b c : ℝ}

lemma Cheaper.rows (p : Cheaper C g h c) (f : A → R) :
    Cheaper C (g.rows f) (h.rows f) c := by
  let := Fintype.ofFinite R
  rw [rows_eq_left, rows_eq_left]
  exact p.left _

variable [ScoreAPI] [C.Full]

lemma Iso.cheaper {e} (he : g.Iso h e) : Cheaper C g h 0 := by
  intro P z; simp [pin_iso P he]

lemma Cheaper.prod_right (p : Cheaper C g h c) (a : Gen K A) :
    Cheaper C (g.prod a) (h.prod a) c := by
  intro P z; rw [pin_prod, pin_prod]; exact p P _

lemma Cheaper.prod_left (p : Cheaper C g h c) (a : Gen K A) :
    Cheaper C (a.prod g) (a.prod h) c := by
  intro P z; rw [pin_iso P (prod_swap a g), pin_iso P (prod_swap a h)]
  exact (p.prod_right a).rows _ P z

lemma Cheaper.prod (p : Cheaper C g h b)
    {g' h' : Gen K A} (q : Cheaper C g' h' c) :
    Cheaper C (g.prod g') (h.prod h') (b+c) :=
  (p.prod_right g').trans (q.prod_left h)

lemma Cheaper.translate (p : Cheaper C g h c) (na : ¬ C.arch) (e : Plane) :
    Cheaper C (g.move (· + e)) (h.move (· + e)) c := by
  intro P z
  rw [pin_translate P na, pin_translate P na]
  exact p P _

lemma Cheaper.shift (p : Cheaper C g h c) (a b : ℝ) :
    Cheaper C (g.shift a) (h.shift b) (c + a - b) := by
  intro P z
  rw [pin_shift, pin_shift, add_assoc, ← WithBot.coe_add, add_sub_cancel,
    WithBot.coe_add, ← add_assoc]
  exact add_le_add_left (p P z) _

end

lemma contract_eq_left [Fintype R] [Fintype A] (dir : Plane) (J : ℝ)
    (x : Gen K R) (y : Gen K (R × A)) :
    contract dir J x y = ((x.move (· - J • dir)).prod y).left
      (Matrix.of fun a p => if (p.1,a) = p.2 then 1 else 0) := by
  unfold contract left prod move
  refine congrArg
    (fun T : Matrix A (x.X × y.X) K => { (x.move (· - J • dir)).prod y with T }) ?_
  ext a i
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.sum_prod_type]
  simp

lemma Cheaper.contract [ScoreAPI] [C.Full] [Fintype R] [Finite A]
    {x x' : Gen K R} {y y' : Gen K (R × A)} {b c : ℝ}
    (p : Cheaper C x x' b) (q : Cheaper C y y' c)
    (na : ¬ C.arch) (dir : Plane) (J : ℝ) :
    Cheaper C (contract dir J x y) (contract dir J x' y') (b+c) := by
  let := Fintype.ofFinite A
  rw [contract_eq_left, contract_eq_left]
  simp only [sub_eq_add_neg]
  exact ((p.translate na _).prod q).left _

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Gen

end
end FromC02StampPin
