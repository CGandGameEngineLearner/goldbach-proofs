import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Press
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Sample2

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- C02.Stamp.Banner -/
noncomputable section FromC02StampBanner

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

abbrev banner (K : Type) [Field K] (R : Type) [Finite R]
    (s : Finset Plane) : Gen K Unit where
  X := R
  view := View.copies (insert 0 s) id
  sep := fun _ _ h => h 0 (Finset.mem_insert_self ..)
  s := 0
  hs := .zero
  T := Matrix.of fun _ _ => 1

lemma ask_banner [ScoreAPI] [WidthAPI] (na : ¬ C.arch)
    (P : Price Site C) (R : Type) [Finite R] [Nonempty R] (s : Finset Plane) :
    ask P (banner K R s) =
      ↑(width (insert 0 s) * Real.log (Nat.card R) : ℝ) := by
  let := Fintype.ofFinite R
  let := C.full_of_nonarch na
  change P.score ((View.copies (insert 0 s) (id : R → R)).map (cloud 1)) 0 (fun _ => 1) = _
  rw [View.map_copies, P.score_ghz ((Finset.insert_nonempty _ _).image _), width_cloud]
  simp [C.c_nonarch na, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_const, Nat.card_eq_fintype_card]

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Gen

namespace Conjectures.Bsd.BookModel.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

variable {R : I → Type} [∀ i, Finite (R i)]

omit [CharZero K] in
lemma caged_banner {u : Ultrafilter I} {t : I → Finset Plane} {b : ℝ}
    (hb : ∀ᶠ i in u, ∀ p ∈ t i, ‖p‖ ≤ b) :
    Caged u (fun i => Gen.banner K (R i) (t i)) := by
  refine ⟨max b 0, hb.mono fun i hi p hp => ?_⟩
  rcases Finset.mem_insert.mp (View.supp_copies (insert 0 (t i)) id hp) with rfl|h
  · simp
  · exact le_max_of_le_left (hi p h)

lemma Spec.ask_banner [ScoreAPI] [WidthAPI] [∀ i, Nonempty (R i)]
    (s : Spec S) (t : I → Finset Plane) :
    s.ask (fun i => Gen.banner K (R i) (t i)) =
      ↑(s.mkMoney fun i => width (insert 0 (t i)) * Real.log (Nat.card (R i))) :=
  Money.bill_of_coe (Eventually.of_forall fun _ => Gen.ask_banner (S.na _) ..)

end Conjectures.Bsd.BookModel.Stamp

end
end FromC02StampBanner

/- C02.Stamp.Ticket -/
noncomputable section FromC02StampTicket

noncomputable section

open ErhDzBsd.NumberTheory.Transcendence.Tensor (Plane)
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
open scoped Classical
open Conjectures.Bsd.BookModel.Layout

open scoped Topology

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Gen

def exposed {K : Type} [Field K] {C : Tariff K} (P : Price Site C)
    (dir : Plane) (J : ℝ) {R : Type} [Finite R] (x : Gen K R) : WithBot ℝ :=
  P.score (((View.atom 0 R).prod (x.view.map (· - J • dir))).map (cloud 1))
    (x.s ∘ Prod.snd) x.tensor

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Gen

namespace Conjectures.Bsd.BookModel.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

structure Ticket (D : Decor τ) (K : Type) (I : Type 1) where
  L : Layout τ
  R : Rows I
  H : ℝ
  x : ∀ i, Gen K (R i)
  y : ∀ i, Gen K (R i × D.Let L)

namespace Ticket

variable (t : Ticket D K I)

def card : I → Card K D t.L :=
  D.joint t.H t.x t.y

def base (i : I) {C : Tariff K} (P : Price Site C) : ℝ :=
  ((t.x i).exposed P D.dir t.H).unbotD 0

def baseCash (s : Spec S) : Money s.u :=
  Money.mk s.u (fun q => t.base q.1 q.2)

structure Valid (S : Setup K I) (b : ℝ) : Prop where
  pos : 0 < t.H
  caged : Caged S.u t.x
  live : Live S.u t.x
  close : SeqClose S t.y (origin K _) b

def adjusted (h : Hand s D) : ℝ :=
  Function.invFun (Money.cast s.u) <|
    h.cash t.card - t.baseCash s - h.tax t.L

section Mixed

variable (a : ℝ) (l : List (Ticket D K I))

def layout : Layout τ := Layout.fold Ticket.L l

def mixed (i : I) {C : Tariff K} (P : Price Site C) : ℝ :=
  (D.quote P (D.mark a (D.prodList Ticket.L (fun t => t.card i) l))).unbotD 0
    - rent a (layout l)
    - (l.map fun t => t.base i P).sum

def phi (s : Spec S) : ℝ := limUnder (s.u : Filter S.Pair) (fun q => mixed a l q.1 q.2)

end Mixed

end Ticket

structure Ride (D : Decor τ) (K : Type) (I : Type 1) where
  L : Layout τ
  R : Rows I
  x : ℝ → ∀ i, Gen K (R i)
  y : ∀ i, Gen K (R i × D.Let L)

namespace Ride

def ticket (r : Ride D K I) (J T : ℝ) : Ticket D K I :=
  ⟨r.L, r.R, T * J, r.x T, r.y⟩

structure Valid (r : Ride D K I) (S : Setup K I) (b : ℝ) : Prop where
  caged {t} : 0 < t → Caged S.u (r.x t)
  live {t} : 0 < t → Live S.u (r.x t)
  close : SeqClose S r.y (origin K _) b

end Ride

structure Clock where
  J : ℕ → ℝ
  T : ℕ → ℝ
  L : ℕ → ℕ → ℝ
  j_pos : ∀ j, 0 < J j
  t_pos : ∀ t, 0 < T t
  l_pos : ∀ t j, 0 < L t j
  tendsto_j : Tendsto J atTop atTop
  tendsto_t : Tendsto T atTop atTop
  tendsto_l : ∀ t, Tendsto (L t) atTop atTop

def Clock.horizon (c : Clock) (long : Bool) (t j : ℕ) : ℝ :=
  if long then c.L t j else c.T t

def Ticket.marked (a : ℝ) (l : List (Ticket D K I)) (i : I) :
    Card K D (Ticket.layout l) :=
  D.mark a (D.prodList Ticket.L (fun t => t.card i) l)

def Ticket.GoodList (S : Setup K I) (l : List (Ticket D K I)) : Prop :=
  ∀ t ∈ l, ∃ b, t.Valid S b

structure Ticket.Regular (S : Setup K I) (a : ℝ) (l : List (Ticket D K I)) : Prop where
  live : Live S.u (Ticket.marked a l)
  bounded : ∃ b : ℝ, ∀ᶠ i in S.u, ∀ P : Price Site (S.C i), |Ticket.mixed a l i P| ≤ b
  tendsto (s : Spec S) :
    Tendsto (fun q => Ticket.mixed a l q.1 q.2) (s.u : Filter S.Pair) (𝓝 (Ticket.phi a l s))

def TicketRegularity : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
    {τ : Type} {D : Decor τ} {a : ℝ} {l : List (Ticket D K I)},
    0 < a → Ticket.GoodList S l → Ticket.Regular S a l

end Conjectures.Bsd.BookModel.Stamp

end
end FromC02StampTicket

/- C02.Stamp.Center -/
noncomputable section FromC02StampCenter

noncomputable section

open ErhDzBsd.NumberTheory.Transcendence.Tensor (Plane)
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
open scoped Classical
open Conjectures.Bsd.BookModel.Layout

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Gen

variable {K R : Type} {g : Gen K R}

lemma Centered.view_eq (p : g.Centered) : g.view = View.atom 0 g.X := by
  have h (x y : g.X) {t : Plane} (ht : t ≠ 0) : g.view.rel t x y := by
    by_contra hn
    have := p (show t ∈ g.supp from ⟨x,y,hn⟩)
    simp [ht] at this
  apply View.ext
  intro t x y
  change _ ↔ (t = 0 → x = y)
  by_cases ht : t = 0
  · subst t
    refine ⟨fun h0 _ => g.sep fun u => ?_, fun he => ?_⟩
    · by_cases hu : u = 0
      · subst u; exact h0
      · exact h _ _ hu
    · rw [he rfl]
      exact g.view.refl ..
  · exact iff_of_true (h _ _ ht) (fun he => (ht he).elim)

variable [Field K] [Finite R] {C : Tariff K} {b : ℝ}

lemma wire_apply [DecidableEq R] (p : Plane) (r s : R) :
    (wire K R p).T r s = if r = s then 1 else 0 := by
  by_cases h : r = s <;> simp [wire, h]

lemma Pushes.cost_of_wire (p : Pushes C (wire K R 0) g b) (r : R) (x : g.X) :
    C.scalar (g.T r x) ≤ ↑(b - g.s x : ℝ) := by
  obtain ⟨M,hM⟩ := p.exists_matrix
  have act := hM.acts r x
  change (∑ᶠ s : R, M x s * (wire K R 0).T r s) = _ at act
  let := Fintype.ofFinite R
  simp [wire_apply, finsum_eq_sum_of_fintype] at act
  have wireSum : (∑ s : R, if r = s then M x s else 0) = M x r := by
    rw [Finset.sum_eq_single r]
    · exact if_pos rfl
    · exact fun s _ hs => if_neg (Ne.symm hs)
    · simp
  have value : M x r = g.T r x := wireSum.symm.trans act
  rw [← value]
  simpa only [wire, add_zero] using hM.cost x r

lemma Pushes.extract [DecidableEq R] (p : Pushes C g (wire K R 0) b) :
    ∃ M : Matrix R g.X K,
      (∀ r x, C.scalar (M r x) ≤ ↑(b + g.s x : ℝ)) ∧
      (∀ r s, ∑ᶠ x, M r x * g.T s x = if s = r then 1 else 0) := by
  obtain ⟨M,hM⟩ := p.exists_matrix
  refine ⟨M, fun r x => ?_, fun r s => (hM.acts s r).trans (wire_apply ..)⟩
  simpa only [wire, sub_zero] using hM.cost r x

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Gen

end
end FromC02StampCenter

/- C02.Stamp.Single -/
noncomputable section FromC02StampSingle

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

lemma Pushes.cheaper [ScoreAPI] [GetsAPI] [WidthAPI]
    [Finite R] {g h : Gen K R} {c : ℝ} (p : Pushes C h g c) (na : ¬ C.arch) :
    Cheaper C g h c :=
  let : C.Full := ⟨fun h => (na h).elim⟩
  (p.gets na).cheaper

lemma Pushes.contract_cheaper [ScoreAPI] [GetsAPI] [WidthAPI]
    [Fintype R] [Finite A] {y z : Gen K (R × A)} {c : ℝ}
    (p : Pushes C z y c) (na : ¬ C.arch) (dir : Plane) (J : ℝ) (x : Gen K R) :
    Cheaper C (contract dir J x y) (contract dir J x z) c := by
  let : C.Full := ⟨fun h => (na h).elim⟩
  simpa using (Cheaper.refl x).contract (p.cheaper na) na dir J

abbrev peel [Finite R] (dir : Plane) (J : ℝ) (x : Gen K R) : Gen K Unit :=
  socket (View.separates_atom 0 _) (x.move (· - J • dir))

lemma peel_ne_iff [Finite R] (dir : Plane) (J : ℝ) (x : Gen K R) :
    (peel dir J x).T ≠ 0 ↔ x.T ≠ 0 :=
  socket_ne_iff _ _

lemma exposed_eq [Finite R] (P : Price Site C) (dir : Plane) (J : ℝ) (x : Gen K R) :
    exposed P dir J x = ask P (peel dir J x) := rfl

lemma contract_wire [Fintype R] [Finite A] (dir : Plane) (J : ℝ) (x : Gen K R) :
    ∃ e, Iso (contract dir J x (wire K _ 0)) (attach (peel dir J x) (wire K A 0)) e := by
  let e : x.X × (R × A) ≃ (R × x.X) × A :=
    ⟨fun p => ((p.2.1,p.1),p.2.2), fun p => (p.1.2,p.1.1,p.2), fun _ => rfl, fun _ => rfl⟩
  refine ⟨e, ?_, fun _ => rfl, ?_⟩
  · rintro p ⟨i,r,a⟩ ⟨j,s,b⟩
    let h := (x.move (· - J • dir)).view.rel p i j
    change (h ∧ (p = 0 → (r,a) = (s,b))) ↔ (((p = 0 → r = s) ∧ h) ∧ (p = 0 → a = b))
    rw [Prod.mk.injEq, forall_and, ← and_assoc, @and_comm h]
  · rintro u ⟨i,r,a⟩
    change (∑ s : R, x.T s i * (wire K _ 0).T (s,u) (r,a)) =
      x.T r i * (wire K _ 0).T u a
    simp [wire_apply, ite_and]

lemma Pushes.contract_ne [Fintype R] [Finite A] [Nonempty A]
    {y : Gen K (R × A)} {c : ℝ} (p : Pushes C y (wire K _ 0) c)
    (dir : Plane) (J : ℝ) {x : Gen K R} (hx : x.T ≠ 0) :
    (contract dir J x y).T ≠ 0 := by
  obtain ⟨r,i,hri⟩ := exists_ne_T hx
  let a := Classical.arbitrary A
  obtain ⟨M, _, act⟩ := p.extract
  let := Fintype.ofFinite y.X
  simp only [finsum_eq_sum_of_fintype] at act
  intro h
  have row (j : y.X) : ∑ s, x.T s i * y.T (s,a) j = 0 :=
    congrArg (fun m => m a (i,j)) h
  have h0 : ∑ j, M (r,a) j * ∑ s, x.T s i * y.T (s,a) j = 0 := by simp [row]
  simp only [Finset.mul_sum] at h0
  rw [Finset.sum_comm] at h0
  simp_rw [mul_left_comm (M _ _) (x.T _ _), ← Finset.mul_sum, act] at h0
  simp [hri] at h0

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Gen

namespace Conjectures.Bsd.BookModel.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

lemma Ride.Valid.ticket {r : Ride D K I} {b J t : ℝ}
    (p : r.Valid S b) (hJ : 0 < J) (ht : 0 < t) :
    (r.ticket J t).Valid S b :=
  ⟨mul_pos ht hJ, p.caged ht, p.live ht, p.close⟩

section
variable {R : I → Type} {x : ∀ i, Gen K (R i)}

lemma SeqClose.caged {z : ∀ i, Gen K (R i)} {b : ℝ} (p : SeqClose S x z b) :
    Caged S.u x := by
  obtain ⟨c,hc⟩ := exists_gt b
  refine ⟨0, (p c hc).mono fun i hi v hv => ?_⟩
  have := hi.fwd.left hv
  simp at this
  simp [this]

variable [∀ i, Fintype (R i)]

omit [CharZero K] in
lemma Caged.peel {u : Ultrafilter I} (p : Caged u x) (dir : Plane) (J : ℝ) :
    Caged u (fun i => Gen.peel dir J (x i)) :=
  (caged_wire K u R 0).prod (p.translate (J • dir))

lemma Hand.val_origin_right [ScoreAPI] (F : Hand s D) (L : Layout τ) (hx : Caged S.u x) (J : ℝ) :
    F.val (D.joint J x (origin K (fun i => R i × D.Let L))) =
      s.ask (fun i => Gen.peel D.dir J (x i)) + ↑(F.tax L) := by
  rw [← F.val_tax, ← F.val_attach (hx.peel ..) (caged_idCard ..)]
  exact F.val_iso (hx.joint caged_origin _)
    ((hx.peel ..).prod (caged_idCard ..))
    (Eventually.of_forall fun i => Gen.contract_wire ..)

end

namespace Ticket

variable {t : Ticket D K I} {b : ℝ}

lemma Valid.card_caged (p : t.Valid S b) : Caged S.u t.card :=
  p.caged.joint p.close.caged _

lemma Valid.card_live (p : t.Valid S b) : Live S.u t.card := by
  obtain ⟨c,hc⟩ := exists_gt b
  exact ((p.close c hc).and p.live).mono fun _ hi => hi.1.fwd.contract_ne _ _ hi.2

def peel (t : Ticket D K I) : I → Gen K Unit :=
  fun i => Gen.peel D.dir t.H (t.x i)

lemma Valid.peel_caged (p : t.Valid S b) : Caged S.u t.peel := p.caged.peel ..

variable [ScoreAPI]

lemma Valid.ask_peel (p : t.Valid S b) (s : Spec S) :
    s.ask t.peel = ↑(t.baseCash s) :=
  Money.bill_of_coe ((s.eventually_fst.mpr p.live).mono fun _ hi =>
    (coe_unbotD (by rw [Ne, Gen.ask_eq_bot]; exact (Gen.peel_ne_iff ..).mpr hi) _).symm)

lemma Valid.val_origin (p : t.Valid S b) (F : Hand s D) :
    F.val (D.joint t.H t.x (origin K (fun i => t.R i × D.Let t.L))) =
      ↑(t.baseCash s) + ↑(F.tax t.L) := by
  rw [← p.ask_peel]
  exact F.val_origin_right _ p.caged _

variable [GetsAPI] [WidthAPI]

lemma Valid.bound (p : t.Valid S b) (F : Hand s D) :
    |F.cash t.card - t.baseCash s - F.tax t.L| ≤ Money.cast s.u b := by
  apply Money.le_of_eps
  intro ε hε
  rw [← map_add, sub_sub]
  have he := p.close (b+ε) (lt_add_of_pos_right _ hε)
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add', ← WithBot.coe_le_coe, WithBot.coe_add, WithBot.coe_add,
      ← p.val_origin F, ← F.val_cash p.card_caged p.card_live]
    exact F.cheaper (c := fun _ => b+ε) p.card_caged (p.caged.joint caged_origin _)
      (he.mono fun i hi => hi.rev.contract_cheaper (S.na i) _ _ _)
  · rw [sub_le_iff_le_add', ← WithBot.coe_le_coe, WithBot.coe_add, WithBot.coe_add,
      ← p.val_origin F, ← F.val_cash p.card_caged p.card_live]
    exact F.cheaper (c := fun _ => b+ε) (p.caged.joint caged_origin _) p.card_caged
      (he.mono fun i hi => hi.fwd.contract_cheaper (S.na i) _ _ _)

lemma Valid.cast_adjusted (p : t.Valid S b) (F : Hand s D) :
    Money.cast s.u (t.adjusted F) = F.cash t.card - t.baseCash s - F.tax t.L :=
  Function.invFun_eq (by obtain ⟨r,h⟩ := Money.st_exists (p.bound F); exact ⟨r,h.symm⟩)

lemma Valid.abs_adjusted (p : t.Valid S b) (F : Hand s D) :
    |t.adjusted F| ≤ b := by
  rw [abs_le, ← Money.cast_le (U := s.u), ← Money.cast_le (U := s.u)
    (r := t.adjusted F), map_neg, p.cast_adjusted, ← abs_le]
  exact p.bound F

lemma Valid.val (p : t.Valid S b) (F : Hand s D) :
    F.val t.card = ↑(Money.cast s.u (t.adjusted F) + t.baseCash s + F.tax t.L) := by
  rw [F.val_cash p.card_caged p.card_live, p.cast_adjusted]
  congr 1; abel

lemma Valid.q_eq (p : t.Valid S b) (F : Hand s D) :
    F.q t.H t.x t.y =
      F.q t.H t.x (origin K (fun i => t.R i × D.Let t.L))
        + ↑(Money.cast s.u (t.adjusted F)) := by
  unfold Hand.q Hand.m
  rw [← card, p.val, p.val_origin]
  simp only [← WithBot.coe_add]
  congr 1; abel

end Ticket
end Conjectures.Bsd.BookModel.Stamp

end
end FromC02StampSingle

/- C02.Stamp.Normalization -/
noncomputable section FromC02StampNormalization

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

lemma exposed_wire [ScoreAPI] [WidthAPI] (na : ¬ C.arch) (P : Price Site C)
    {dir : Plane} (unit : ‖dir‖ = 1) {J : ℝ} (hJ : 0 ≤ J)
    (R : Type) [Finite R] [Nonempty R] :
    exposed P dir J (wire K R 0) = ↑(J * Real.log (Nat.card R) : ℝ) := by
  let : C.Full := ⟨fun h => (na h).elim⟩
  let p := -(J • dir)
  have w : width (insert 0 ({p} : Finset Plane)) = J := by
    rw [width_pair, dist_zero_left, norm_neg, norm_smul, unit, mul_one,
      Real.norm_eq_abs, abs_of_nonneg hJ]
  rw [exposed_eq]
  refine Eq.trans ?_ ((ask_banner na P R {p}).trans (by rw [w]))
  refine ask_congr P (fun r => (r,r)) id ?_ ?_ (fun i _ => ⟨i,rfl⟩) (fun _ => rfl) ?_
  · intro q r s
    change ((q = 0 → r = s) ∧
      (∀ t : Plane, t - J • dir = q → t = 0 → r = s)) ↔
      (q ∈ insert 0 ({p} : Finset Plane) → r = s)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h,k⟩ (e|e)
      · exact h e
      · exact k 0 ((zero_sub _).trans e.symm) rfl
    · intro h
      refine ⟨fun e => h (.inl e), ?_⟩
      rintro t e rfl
      exact h (.inr (e.symm.trans (zero_sub _)))
  · rintro ⟨r,s⟩ h
    change R at s
    change (wire K R 0).T r s ≠ 0 at h
    simp [wire_apply] at h
    subst s
    exact ⟨r,rfl⟩
  · intro i
    change (wire K R 0).T i i = 1
    simp [wire_apply]

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Gen

namespace Conjectures.Bsd.BookModel.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

variable [ScoreAPI] [WidthAPI] {J : ℝ}

lemma Spec.ask_peel_origin (s : Spec S) (D : Decor τ) (hJ : 0 ≤ J)
    (R : I → Type) [∀ i, Finite (R i)] [∀ i, Nonempty (R i)] :
    s.ask (fun i => Gen.peel D.dir J (origin K R i)) = ↑(s.rowPrice J R) :=
  Money.bill_of_coe (Eventually.of_forall fun _ => Gen.exposed_wire (S.na _) _ D.unit hJ _)

lemma Hand.q_origin (F : Hand s D) (L) (hJ : 0 ≤ J)
    (R : I → Type) [∀ i, Fintype (R i)] [∀ i, Nonempty (R i)] :
    F.q J (origin K R) (origin K (fun i => R i × D.Let L)) = 0 := by
  rw [q, m, F.val_origin_right L caged_origin, s.ask_peel_origin D hJ]
  simp only [← WithBot.coe_add, add_neg_cancel_right, add_neg_cancel, WithBot.coe_zero]

end Conjectures.Bsd.BookModel.Stamp

end
end FromC02StampNormalization

/- C02.Print.Cut -/
noncomputable section FromC02PrintCut

noncomputable section
open ErhDzBsd.NumberTheory.Transcendence.Tensor (Plane)
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Gen

variable {K : Type} [Field K] {C : Tariff K} {R A : Type} [Fintype R] [Finite A]

abbrev kronecker (K R : Type) [Field K] : Gen K (R × R) :=
  { wire K Unit 0 with T := Matrix.of fun p _ => if p.1 = p.2 then 1 else 0 }

lemma kronecker_push : Pushes C (wire K _ 0) (kronecker K R) 0 := by
  refine ⟨in_wire (Finset.mem_insert_self ..), ?_, Matrix.of (fun _ p => if p.1 = p.2 then 1 else 0),
    ?_, ?_⟩
  · exact in_wire (K := K) (R := Unit) (a := 0) (s := ∅) (Finset.mem_insert_self ..)
  · rintro _ ⟨r,s⟩
    change C.scalar (if r = s then 1 else 0) ≤ ↑(0 - 0 + 0 : ℝ)
    split <;> simp
  · rintro ⟨u,v⟩ _
    change (∑ᶠ p : R × R, (if p.1 = p.2 then 1 else 0) * (wire K _ 0).T (u,v) p) =
      if u = v then 1 else 0
    simp [finsum_eq_sum_of_fintype, wire_apply]

variable [ScoreAPI] [GetsAPI] [WidthAPI]

lemma moved_cut (na : ¬ C.arch) (e : Plane) (a : ℝ) (x : Gen K R) :
    Cheaper C (x.move (· - a • e)) (attach (peel e a x) (wire K R 0)) 0 := by
  let : C.Full := ⟨fun h => (na h).elim⟩
  have h : Iso (x.move (· - a • e)) (contract e a x (kronecker K R))
      (Equiv.prodPUnit _).symm := by
    refine ⟨?_, fun i => (add_zero (x.s i)).symm, fun r i => ?_⟩
    · exact fun _ _ _ => ⟨fun h => ⟨h, fun _ => rfl⟩, fun h => h.1⟩
    · change x.T r i = ∑ s, x.T s i * (if s = r then 1 else 0)
      simp
  intro P z
  obtain ⟨_, k⟩ := contract_wire (A := R) e a x
  rw [pin_iso P h, ← pin_iso P k]
  exact kronecker_push.contract_cheaper na e a x P z

omit [ScoreAPI] [GetsAPI] [WidthAPI] [Finite A] in
lemma contract_move (e : Plane) (a b : ℝ) (x : Gen K R) (y : Gen K (R × A)) :
    Iso (contract e (a+b) x y)
      (contract e b (x.move (· - a • e)) y) (Equiv.refl _) := by
  refine ⟨fun p i j => and_congr_left' ?_, fun _ => rfl, fun _ _ => rfl⟩
  apply (congrArg (fun v => v.rel p i.1 j.1) (show x.view.map (· - (a+b) • e) =
    ((x.view.map (· - a • e)).map (· - b • e)) from ?_)).to_iff
  rw [View.map_map, add_smul]
  simp [sub_add_eq_sub_sub, Function.comp_def]

omit [ScoreAPI] [GetsAPI] [WidthAPI] [Finite A] in
lemma contract_attach (e : Plane) (b : ℝ) (z : Gen K Unit)
    (x : Gen K R) (y : Gen K (R × A)) :
    Iso (contract e b (attach z x) y)
      (attach (z.move (· - b • e)) (contract e b x y)) (Equiv.prodAssoc ..) := by
  refine ⟨?_, fun i => add_assoc (z.s i.1.1) (x.s i.1.2) (y.s i.2), ?_⟩
  · rintro p ⟨⟨h,i⟩,j⟩ ⟨⟨h',i'⟩,j'⟩
    refine Iff.trans (and_congr_left' ?_) and_assoc
    exact (congrArg (fun v => v.rel p (h,i) (h',i'))
      (View.map_prod z.view x.view (· - b • e))).to_iff
  · rintro u ⟨⟨h,i⟩,j⟩
    change (∑ r, z.T () h * x.T r i * y.T (r,u) j) = z.T () h * ∑ r, x.T r i * y.T (r,u) j
    simp [Finset.mul_sum, mul_assoc]

set_option maxHeartbeats 450000 in
theorem contract_cut (na : ¬ C.arch) (e : Plane) (a b : ℝ)
    (x : Gen K R) (y : Gen K (R × A)) :
    Cheaper C (contract e (a+b) x y)
      (attach ((peel e a x).move (· - b • e)) (contract e b (wire K R 0) y)) 0 := by
  let : C.Full := ⟨fun h => (na h).elim⟩
  intro P z
  have leftEq := pin_iso P (contract_move e a b x y) z
  have rightEq := pin_iso P (contract_attach e b (peel e a x) (wire K R 0) y) z
  rw [leftEq, ← rightEq]
  simpa only [add_zero] using (moved_cut na e a x).contract (.refl y) na e b P z

omit [GetsAPI] [WidthAPI] in
lemma pin_attach [C.Full] (P : Price Site C) (z : Gen K A) (w : Gen K Unit)
    (y : Gen K A) :
    pin P z (attach w y) = ask P w + pin P z y := by
  rw [pin_eq, pin_eq, ← ask_prod]
  let e : z.X × w.X × y.X ≃ w.X × z.X × y.X :=
    ⟨fun (i,j,k) => (j,i,k), fun (j,i,k) => (i,j,k), fun _ => rfl, fun _ => rfl⟩
  refine ask_iso P (e := e) ⟨?_, ?_, ?_⟩
  · exact fun _ _ _ => and_left_comm
  · exact fun i => add_left_comm (z.s i.1) (w.s i.2.1) (y.s i.2.2)
  · rintro _ ⟨i,j,k⟩
    change (∑ᶠ a, z.T a i * (w.T () j * y.T a k)) =
      w.T () j * ∑ᶠ a, z.T a i * y.T a k
    let := Fintype.ofFinite A
    simp [finsum_eq_sum_of_fintype, mul_left_comm (z.T _ _), Finset.mul_sum]

lemma pin_cut (na : ¬ C.arch) (P : Price Site C) (e : Plane) (a b : ℝ)
    (x : Gen K R) (y : Gen K (R × A)) (z : Gen K A) :
    pin P z (contract e (a+b) x y) ≤
      ask P (peel e a x) + pin P z (contract e b (wire K R 0) y) := by
  let : C.Full := ⟨fun h => (na h).elim⟩
  apply (contract_cut na e a b x y P z).trans
  rw [pin_attach]
  simp only [sub_eq_add_neg, ask_translate P na, WithBot.coe_zero, add_zero, le_refl]

lemma pin_bound [Nonempty R] (na : ¬ C.arch) (P : Price Site C)
    {e : Plane} (unit : ‖e‖ = 1) (x : Gen K R) (y : Gen K (R × A)) (z : Gen K A) :
    ∃ b : ℝ, ∀ J : ℝ, 0 ≤ J →
      pin P z (contract e J x y) ≤ ↑(b + J * Real.log (Nat.card R)) := by
  let o := wire K R 0
  have bdd (v : WithBot ℝ) : ∃ b : ℝ, v ≤ ↑b := by
    induction v
    · exact ⟨0, bot_le⟩
    · exact ⟨_, le_rfl⟩
  obtain ⟨b,hb⟩ := bdd (ask P (peel e 0 x) + pin P z (contract e 0 o y))
  refine ⟨b, fun J hJ => ?_⟩
  have p := pin_cut na P e 0 J x y z
  have q := pin_cut na P e J 0 o y z
  rw [zero_add] at p
  rw [add_zero, ← exposed_eq, exposed_wire na P unit hJ, add_comm] at q
  apply (p.trans (add_le_add_right q _)).trans
  rw [← add_assoc, WithBot.coe_add]
  exact add_le_add_left hb _

omit [ScoreAPI] [GetsAPI] [WidthAPI] in
lemma cheaper_slope (f : ℝ → ℝ) (m B : ℝ)
    (cv : ∀ x y a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
      f (a*x + b*y) ≤ a*f x + b*f y)
    (bd : ∀ x : ℝ, 0 ≤ x → f x ≤ B + x*m)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    f y ≤ f x + (y-x)*m := by
  by_contra! h
  have ndu : 0 < B + x*m - f x := by linarith [bd y (hx.trans hxy)]
  obtain ⟨b, hb, hb1, hb'⟩ : ∃ b, 0 < b ∧ b < 1 ∧
      b < (f y - (f x + (y-x)*m)) / (B + x*m - f x) := by
    simp_rw [← lt_min_iff]
    exact exists_between (lt_min zero_lt_one (div_pos (sub_pos.mpr h) ndu))
  let z := x + (y-x)/b
  have hz : 0 ≤ z := add_nonneg hx (div_nonneg (sub_nonneg.mpr hxy) hb.le)
  have hz' : (1-b)*x + b*z = y := by unfold z; field_simp; ring
  have p := cv x z _ _ (sub_nonneg.mpr hb1.le) hb.le (sub_add_cancel _ _)
  rw [hz'] at p
  linarith [(lt_div_iff₀ ndu).mp hb', mul_le_mul_of_nonneg_left (bd z hz) hb.le,
    congrArg (· * m) hz']

omit [GetsAPI] [WidthAPI] in
lemma cheaper_score (na : ¬ C.arch) (P : Price Site C)
    {X S : Type} [Finite X] {v : View S X} (sep : v.Separates)
    {s : X → ℝ} (hs : v.Score s) (T : X → K) (d : ℝ → S → Site)
    (aff : ∀ a b x y : ℝ, a+b = 1 → d (a*x + b*y) = a • d x + b • d y)
    (m B : ℝ) (bd : ∀ x : ℝ, 0 ≤ x → P.score (v.map (d x)) s T ≤ ↑(B + x*m))
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    P.score (v.map (d y)) s T ≤ P.score (v.map (d x)) s T + ↑((y-x)*m) := by
  let : C.Full := ⟨fun h => (na h).elim⟩
  by_cases h : T = 0
  · rw [(P.score_eq_bot (sep.map _)).mpr h]
    exact bot_le
  rw [← P.scoreReal_mk (sep.map _) s h, ← P.scoreReal_mk (sep.map _) s h,
    ← WithBot.coe_add, WithBot.coe_le_coe]
  refine cheaper_slope (fun x => P.scoreReal (v.map (d x)) s T) m B ?_ ?_ hx hxy
  · intro x y a b ha hb hab
    have := P.score_joint na sep hs hs (d x) (d y) T ha hb hab
    rw [← add_smul, hab, one_smul, ← aff a b _ _ hab] at this
    exact this
  · intro t ht
    rw [← WithBot.coe_le_coe, P.scoreReal_mk (sep.map _) s h]
    exact bd t ht

def locations (e : Plane) (J : ℝ) : Plane ⊕ Plane → Site :=
  Sum.elim (fun p => cloud 1 (p - J • e)) (cloud 1)

omit [ScoreAPI] [GetsAPI] [WidthAPI] in
lemma loc_aff (e : Plane) (a b x y : ℝ) (hab : a+b = 1) :
    locations e (a*x + b*y) = a • locations e x + b • locations e y := by
  funext p
  simp only [locations, Pi.add_apply, Pi.smul_apply]
  cases p with
  | inl p =>
      simp only [Sum.elim_inl, cloud, one_smul]
      refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
      · simp
      · simp [add_smul, mul_smul, smul_sub]
        rw [sub_add_sub_comm, ← add_smul, hab, one_smul]
  | inr p => rw [Sum.elim_inr, Sum.elim_inr, Sum.elim_inr, ← add_smul, hab, one_smul]

theorem separation_cheaper [Nonempty R] (na : ¬ C.arch) {e : Plane} (unit : ‖e‖ = 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (x : Gen K R) (y : Gen K (R × A)) :
    Cheaper C (contract e b x y) (contract e a x y)
      ((b-a) * Real.log (Nat.card R)) := by
  intro P z
  let g := z.traceProd (contract e 0 x y)
  let v : View (Plane ⊕ Plane) (z.X × x.X × y.X) :=
    (z.view.map .inr).prod ((x.view.map .inl).prod (y.view.map .inr))
  have eq (J) : pin P z (contract e J x y) =
      P.score (v.map (locations e J)) g.s (g.T ()) := by
    change P.score ((z.view.prod ((x.view.map (· - J • e)).prod y.view)).map (cloud 1))
      g.s (g.T ()) = _
    simp only [v, View.map_prod, View.map_map]
    rfl
  obtain ⟨B,hB⟩ := pin_bound na P unit x y z
  simp only [eq] at hB ⊢
  refine cheaper_score na P ?_ ?_ _ (locations e) (loc_aff e) _ _ hB ha hab
  · exact (z.sep.map _).prod ((x.sep.map _).prod (y.sep.map _))
  · exact (z.hs.map _).prod ((x.hs.map _).prod (y.hs.map _))

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Gen

end
end FromC02PrintCut

/- C02.Print.Bill -/
noncomputable section FromC02PrintBill

noncomputable section
namespace Conjectures.Bsd.BookModel.Print.Table
open Stamp Filter Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T PP Moment Layout
open scoped Classical Topology

variable {I : Type 1} {K τ : Type} [Field K] [CharZero K] {A B : Rows I} {L M : Layout τ}
    {S : Setup K I} {s : Spec S} {D : Decor τ}
    (T : Table S) (r : Ribbon s D) (J : ℝ)

section

def fee (x : T.X A) (y : T.Y D A L) : WithBot (Money s.u) :=
  (r.hand J).val (D.joint J (T.back x) (T.back y))

def bill (x : T.X A) (y : T.Y D A L) : WithBot (Money s.u) :=
  T.fee r J x y + ↑(-(r.hand J).tax L) + ↑(-s.rowPrice J A)

end

lemma le_eps {U : Ultrafilter I} {x y : WithBot (Money U)}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + ↑(Money.cast U ε)) : x ≤ y := by
  induction x
  · exact bot_le
  induction y
  · simpa using h 1 zero_lt_one
  · simpa only [WithBot.coe_le_coe] using
      Money.le_of_eps (by simpa only [← WithBot.coe_add, WithBot.coe_le_coe] using h)

variable [ScoreAPI] [GetsAPI]

lemma val_mono {x x' y y'} (hx : Near S.u x) (hx' : Near S.u x')
    (hy : Near S.u y) (hy' : Near S.u y')
    (h : T.deck A x ≤ T.deck A x') (k : T.deck (D.rows A L) y ≤ T.deck _ y') :
    (r.hand J).val (D.joint J x y) ≤ (r.hand J).val (D.joint J x' y') := by
  apply le_eps
  intro ε he
  refine (r.hand J).cheaper (c := fun _ => ε) (hx.caged.joint hy.caged J)
    (hx'.caged.joint hy'.caged J) ?_
  filter_upwards [(T.deck_le_iff hx hx').mp h _ (half_pos he),
    (T.deck_le_iff hy hy').mp k _ (half_pos he)]
  rintro i ⟨_, -, p⟩ ⟨_, -, q⟩
  exact (p.cheaper.contract q.cheaper (S.na i) D.dir J).mono (by linarith)

lemma fee_deck {x y} (hx : Near S.u x) (hy : Near S.u y) :
    T.fee r J (T.deck A x) (T.deck (D.rows A L) y) = (r.hand J).val (D.joint J x y) :=
  le_antisymm
    (T.val_mono r J (T.near_back _) hx (T.near_back _) hy
      (T.deck_back _).le (T.deck_back _).le)
    (T.val_mono r J hx (T.near_back _) hy (T.near_back _)
      (T.deck_back _).ge (T.deck_back _).ge)

lemma bill_deck {x y} (hx : Near S.u x) (hy : Near S.u y) :
    T.bill r J (T.deck A x) (T.deck (D.rows A L) y) = (r.hand J).q J x y := by
  rw [bill, T.fee_deck r J hx hy]
  rfl

lemma bill_mono {x x' : T.X A} {y y' : T.Y D A L}
    (h : x ≤ x') (k : y ≤ y') :
    T.bill r J x y ≤ T.bill r J x' y' := by
  refine add_le_add_left (add_le_add_left ?_ _) _
  refine T.val_mono r J (T.near_back x) (T.near_back x')
    (T.near_back y) (T.near_back y') ?_ ?_ <;> simpa [T.deck_back]

lemma bill_origin [WidthAPI] (hJ : 0 ≤ J) :
    T.bill r J (T.X A).o (T.Y D A L).o = 0 := by
  rw [← T.deck_wire, ← T.deck_wire, T.bill_deck r J .wire .wire]
  exact (r.hand J).q_origin L hJ _

lemma bill_rel (e : Hom L M) (x : T.X A) (y : T.Y D A L) :
    T.bill r J x (T.rel D e y) = T.bill r J x y := by
  obtain ⟨x,hx,rfl⟩ := T.repr x
  obtain ⟨y,hy,rfl⟩ := T.repr y
  rw [rel, ← T.deck_perm _ hy]
  unfold bill
  rw [T.fee_deck r J hx (hy.rows _), T.fee_deck r J hx hy, (r.hand J).tax_rename e,
    ← (r.hand J).rename (hx.caged.joint hy.caged J) e]
  rfl

omit [GetsAPI] in
lemma val_shift {x : Slip K A} {y : Slip K (D.rows A L)}
    (hx : Near S.u x) (hy : Near S.u y) (a b : ℝ) :
    (r.hand J).val (D.joint J (fun i => (x i).shift a) (fun i => (y i).shift b)) =
      (r.hand J).val (D.joint J x y) + ↑(Money.cast s.u (a+b)) := by
  have hx' := (hx.shift (fun _ => a)).caged
  have hy' := (hy.shift (fun _ => b)).caged
  have c := hx.caged.joint hy.caged J
  have c' := hx'.joint hy' J
  apply le_antisymm
  · refine (r.hand J).cheaper (c := fun _ => a+b) c' c
      (Eventually.of_forall fun i P z => ?_)
    have p : Gen.Cheaper (S.C i) ((x i).shift a) (x i) a :=
      fun P z => (Gen.pin_shift P z _ a).le
    exact p.contract (fun P z => (Gen.pin_shift P z _ b).le) (S.na i) _ _ P z
  · have q := (r.hand J).cheaper (c := fun _ => -(a+b)) c c'
    rw [s.mkMoney_const, map_neg] at q
    refine (add_le_add_left (q (Eventually.of_forall fun i => ?_)) _).trans ?_
    · rw [neg_add_rev, add_comm]
      exact Gen.Cheaper.contract
        (fun P z => by rw [Gen.pin_shift, add_assoc, ← WithBot.coe_add]; simp)
        (fun P z => by rw [Gen.pin_shift, add_assoc, ← WithBot.coe_add]; simp)
        (S.na i) _ _
    · rw [add_assoc, ← WithBot.coe_add, neg_add_cancel, WithBot.coe_zero, add_zero]

lemma bill_lift (x : T.X A) (y : T.Y D A L) (a b : ℝ) :
    T.bill r J ((T.X A).lift x a) ((T.Y D A L).lift y b) =
      T.bill r J x y + ↑(Money.cast s.u (a+b)) := by
  obtain ⟨x,hx,rfl⟩ := T.repr x
  obtain ⟨y,hy,rfl⟩ := T.repr y
  rw [← T.deck_shift hx, ← T.deck_shift hy]
  unfold bill
  rw [T.fee_deck r J (hx.shift _) (hy.shift _), T.fee_deck r J hx hy,
    val_shift r J hx hy]
  ac_rfl

lemma fee_adj (f : Mat A B) (x : T.X A) (y : T.Y D B L) :
    T.fee r J (T.act f x) y = T.fee r J x (T.actY D f.tr y) := by
  obtain ⟨x,hx,rfl⟩ := T.repr x
  obtain ⟨y,hy,rfl⟩ := T.repr y
  unfold actY act
  rw [T.push_deck _ hx, T.push_deck _ hy, T.fee_deck r J (hx.left _) hy,
    T.fee_deck r J hx (hy.left _)]
  refine (r.hand J).val_iso ((hx.left _).caged.joint hy.caged J)
    (hx.caged.joint (hy.left _).caged J) (Eventually.of_forall fun i =>
    ⟨.refl _, fun _ _ _ => Iff.rfl, fun _ => rfl, ?_⟩)
  rintro u ⟨j,k⟩
  change (∑ b : B i, (castMat K f i * (x i).T) b j * (y i).T (b,u) k) =
    ∑ a : A i, (x i).T a j * (castMat K
      ((Mat.prod f.tr (Mat.id (A := D.alphabet I L)))) i * (y i).T) (a,u) k
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, cast_apply, Mat.prod_apply]
  simp [apply_ite (fun q : ℚ => (q : K)), Matrix.one_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  erw [Matrix.mul_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cast_apply, mul_comm (↑(f i b a) : K), mul_assoc]

lemma fee_zero (x : T.X B) (y : T.Y D A L) :
    T.fee r J (T.act 0 x) y = ⊥ := by
  obtain ⟨x,hx,rfl⟩ := T.repr x
  obtain ⟨y,hy,rfl⟩ := T.repr y
  rw [act, cast_zero, T.push_deck _ hx, T.fee_deck r J (hx.left _) hy]
  by_contra h
  obtain ⟨i,p⟩ := ((r.hand J).ne_bot ((hx.left _).caged.joint hy.caged J) |>.mp h).exists
  apply p
  ext u z
  change (x i).X × (y i).X at z
  change (∑ a : A i, ((0 : Matrix (A i) (B i) K) * (x i).T) a z.1 * (y i).T (a,u) z.2) = 0
  simp

lemma fee_orth {x : T.X A} {y : T.Y D A L}
    (h : Scale.Orth (X := T.left τ) (Y := T.right D) x y) :
    T.fee r J x y = ⊥ := by
  obtain ⟨_, _, e, f, hef, ⟨x,rfl⟩, ⟨y,rfl⟩⟩ := h
  change T.fee r J (T.act e x) (T.actY D f y) = _
  rw [T.fee_adj, ← T.actY_comp, hef]
  exact (T.fee_adj r J 0 x y).symm.trans (T.fee_zero ..)

lemma fee_ten (x : T.X A) (y : T.Y D A L) (z : T.X B) (w : T.Y D B M) :
    T.fee r J (T.prod x z) (T.ten D y w) = T.fee r J x y + T.fee r J z w := by
  obtain ⟨x,hx,rfl⟩ := T.repr x
  obtain ⟨y,hy,rfl⟩ := T.repr y
  obtain ⟨z,hz,rfl⟩ := T.repr z
  obtain ⟨w,hw,rfl⟩ := T.repr w
  have l := hx.prod hz
  have r' := hy.prod hw
  have c := hx.caged.joint hy.caged J
  have d := hz.caged.joint hw.caged J
  rw [ten, ← T.deck_prod hx hz, ← T.deck_prod hy hw, ← T.deck_perm _ r',
    T.fee_deck r J l (r'.rows _), T.fee_deck r J hx hy, T.fee_deck r J hz hw,
    ← (r.hand J).prod c d]
  refine (r.hand J).val_iso (l.caged.joint (r'.rows _).caged J) (c.mul d)
    (Eventually.of_forall fun i => ⟨Equiv.prodProdProdComm .., ?_, ?_, ?_⟩)
  · rintro p ⟨⟨j,k⟩,a,b⟩ ⟨⟨j',k'⟩,a',b'⟩
    let e := ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.View.map_prod (x i).view (z i).view (· - J • D.dir)
    refine Iff.trans (and_congr_left'
      ((congrArg (fun v => v.rel p (j,k) (j',k')) e).to_iff)) ?_
    exact and_and_and_comm
  · rintro ⟨⟨j,k⟩,a,b⟩
    exact add_add_add_comm ((x i).s j) ((z i).s k) ((y i).s a) ((w i).s b)
  · rintro u ⟨⟨j,k⟩,a,b⟩
    let p := (pack L M D.alpha).symm u
    change (∑ c : A i × B i, ((x i).T c.1 j * (z i).T c.2 k) *
      ((y i).T (c.1,p.1) a * (w i).T (c.2,p.2) b)) =
      (∑ c, (x i).T c j * (y i).T (c,p.1) a) * ∑ c, (z i).T c k * (w i).T (c,p.2) b
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

lemma bill_ten (x : T.X A) (y : T.Y D A L) (z : T.X B) (w : T.Y D B M) :
    T.bill r J (T.prod x z) (T.ten D y w) = T.bill r J x y + T.bill r J z w := by
  have e : s.rowPrice J (A.prod B) = s.rowPrice J A + s.rowPrice J B := by
    unfold Spec.rowPrice Spec.mkMoney
    rw [← Money.mk_add]
    refine Money.mk_congr (Eventually.of_forall fun i => ?_)
    change J * Real.log (Nat.card (A i.1 × B i.1)) = _
    rw [Nat.card_prod, Nat.cast_mul, Real.log_mul, mul_add] <;>
      exact (Nat.cast_pos.mpr Nat.card_pos).ne'
  unfold bill
  rw [T.fee_ten, (r.hand J).tax_append, e]
  simp only [neg_add_rev, WithBot.coe_add]
  ac_rfl

lemma bill_pad (L : Layout τ) {x y} (hx : Near S.u x) (hy : Near S.u y) :
    T.bill r J (T.deck A x) (T.pad D L (T.deck A y)) = simpleQ s D A J x y := by
  rw [pad, ← T.deck_wire, ← T.deck_prod hy .wire, bill,
    T.fee_deck r J hx (hy.prod .wire)]
  let z i := Gen.traceProd ((x i).move (· - J • D.dir)) (y i)
  change _ = s.ask z + _
  have hz : Caged S.u z := (hx.caged.translate _).prod hy.caged
  have v := caged_idCard K S.u D L
  refine congrArg (· + _) ?_
  refine Eq.trans (congrArg (· + _) (Eq.trans ?_ ((r.hand J).val_attach hz v))) ?_
  · refine (r.hand J).val_iso (hx.caged.joint (hy.prod .wire).caged J) (hz.prod v)
      (Eventually.of_forall fun i => ⟨(Equiv.prodAssoc ..).symm,
      fun _ _ _ => and_assoc.symm, ?_, ?_⟩)
    · exact fun t => (add_assoc ((x i).s t.1) ((y i).s t.2.1) 0).symm
    · rintro u ⟨j,k,a⟩
      let b := (D.idCard K L).T u a
      change (∑ p, (x i).T p j * ((y i).T p k * b)) =
        (∑ᶠ p, (x i).T p j * (y i).T p k) * b
      simp only [finsum_eq_sum_of_fintype, Finset.sum_mul, mul_assoc]
  · rw [(r.hand J).val_tax, add_assoc, ← WithBot.coe_add]; simp

lemma bill_roll (A : Rows I) {v} (hv : Tendsto v S.u (𝓝 0)) :
    T.bill r J (T.X A).o (T.roll D A v) ≠ ⊥ := by
  rw [← T.deck_wire, roll, T.bill_pad r J _ .wire (.record hv _),
    simpleQ, WithBot.add_ne_bot]
  refine ⟨Money.bill_ne_bot.mpr (Eventually.of_forall ?_), WithBot.coe_ne_bot⟩
  rintro ⟨i,P⟩
  rw [Gen.pin_eq, Ne, Gen.ask_eq_bot]
  let a := Classical.arbitrary (A i)
  refine Gen.T_ne (r := ()) (x := (a,a)) ?_
  change (∑ᶠ b : A i, (Gen.wire K _ 0).T b a * (record K _ (v i) 0).T b a) ≠ 0
  simp [finsum_eq_sum_of_fintype, Gen.wire_apply, record_T]

omit [ScoreAPI] [GetsAPI] in
lemma row_add (s : Spec S) (J J' : ℝ) (A : Rows I) :
    s.rowPrice (J+J') A = s.rowPrice J A + s.rowPrice J' A := by
  simp only [Spec.rowPrice, Spec.mkMoney, add_mul, Money.mk_add]

variable [WidthAPI]

lemma bill_anti (x : T.X A) (y : T.Y D A L)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    T.bill r b x y ≤ T.bill r a x y := by
  have hx := (T.near_back x).caged
  have hy := (T.near_back y).caged
  have p : T.fee r b x y ≤ T.fee r a x y + ↑(s.rowPrice (b-a) A) :=
    (r.anti ha hab (hx.joint hy b)).trans
      ((r.hand a).cheaper (hx.joint hy b) (hx.joint hy a)
        (Eventually.of_forall fun i => Gen.separation_cheaper (S.na i) D.unit ha.le hab _ _))
  unfold bill
  rw [r.tax_eq b a]
  refine (add_le_add_left (add_le_add_left p _) _).trans (le_of_eq ?_)
  have e := row_add s (b-a) a A
  rw [sub_add_cancel] at e
  simp only [add_assoc, ← WithBot.coe_add, e]
  congr 2
  abel

lemma val_half {x : Slip K A} {y : Slip K (D.rows A L)}
    (hx : Caged S.u x) (hy : Caged S.u y) (hJ : 0 < J) :
    (r.hand (J+J)).m (J+J) x y ≤
      (r.hand J).m J x (origin K (D.rows A L)) + (r.hand J).m J (origin K A) y := by
  let z i := Gen.peel D.dir J (x i)
  let w i := (z i).move (· - J • D.dir)
  have hw : Caged S.u w := (hx.peel ..).translate _
  have eq : s.ask w = s.ask z :=
    Money.bill_congr (Eventually.of_forall fun t => by
      simp only [w, sub_eq_add_neg, Gen.ask_translate _ (S.na _)])
  have c := hx.joint hy (J+J)
  have d : Caged S.u (D.joint J (origin K A) y) := caged_origin.joint hy J
  have p : (r.hand (J+J)).val (D.joint (J+J) x y) ≤
      s.ask z + (r.hand J).val (D.joint J (origin K A) y) := by
    rw [← eq, ← (r.hand J).val_attach hw d]
    exact (r.anti hJ (by linarith) c).trans ((r.hand J).cheaper_zero c (hw.prod d)
      (Eventually.of_forall fun i => Gen.contract_cut (S.na i) _ _ _ _ _))
  unfold Hand.m
  rw [(r.hand J).val_origin_right L hx, r.tax_eq (J+J) J]
  rw [add_assoc (s.ask z), ← WithBot.coe_add, add_neg_cancel,
    WithBot.coe_zero, add_zero, ← add_assoc]
  exact add_le_add_left p _

lemma bill_half (x : T.X A) (y : T.Y D A L) (hJ : 0 < J) :
    T.bill r (J+J) x y ≤ T.bill r J x (T.Y D A L).o + T.bill r J (T.X A).o y := by
  obtain ⟨x,hx,rfl⟩ := T.repr x
  obtain ⟨y,hy,rfl⟩ := T.repr y
  rw [← T.deck_wire, ← T.deck_wire, T.bill_deck r _ hx hy, T.bill_deck r _ hx .wire,
    T.bill_deck r _ .wire hy]
  unfold Hand.q
  rw [row_add, neg_add_rev, WithBot.coe_add]
  exact (add_le_add_left (val_half r J hx.caged hy.caged hJ) _).trans_eq
    (add_add_add_comm ..)

end Conjectures.Bsd.BookModel.Print.Table

end
end FromC02PrintBill
