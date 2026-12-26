import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Scores
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Tariff2

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- HW.T.Score.Flux -/
noncomputable section FromHWTScoreFlux

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

variable {X Y S : Type}

def Flux (P : Price E C) (V W : View E X) (c : ℝ) : Prop :=
  ∀ ⦃Z : Type⦄ [Finite Z] (f : Z → X), Change P.book (V.comap f) (W.comap f) c

namespace Flux
variable {P : Price E C} {V W R S' : View E X} {c d : ℝ}

lemma refl (P : Price E C) (V : View E X) : Flux P V V 0 := fun _ _ _ => Change.refl _ _

lemma sup (h : Flux P V W c) (k : Flux P R S' d) :
    Flux P (V ⊔ R) (W ⊔ S') (c + d) := fun _ _ _ => (h _).sup (k _)

lemma sup_right (h : Flux P V W c) (R : View E X) : Flux P (V ⊔ R) (W ⊔ R) c := by
  simpa using h.sup (refl P R)

lemma sup_left (h : Flux P V W c) (R : View E X) : Flux P (R ⊔ V) (R ⊔ W) c := by
  simpa using (refl P R).sup h

lemma comap (h : Flux P V W c) (f : Y → X) : Flux P (V.comap f) (W.comap f) c :=
  fun _ _ g => h (f ∘ g)

lemma prod_right (h : Flux P V W c) (R : View E Y) : Flux P (V.prod R) (W.prod R) c :=
  (h.comap Prod.fst).sup_right (R.comap Prod.snd)

lemma prod_left (h : Flux P V W c) (R : View E Y) : Flux P (R.prod V) (R.prod W) c :=
  (h.comap Prod.snd).sup_left (R.comap Prod.fst)

lemma sum {I : Type} (u : Finset I) (V W : I → View E X) (r : I → ℝ)
    (h : ∀ i ∈ u, Flux P (V i) (W i) (r i)) :
    Flux P (u.sup V) (u.sup W) (∑ i ∈ u, r i) := by
  induction u using Finset.induction_on with
  | empty => simpa using refl P ⊥
  | insert i u hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hi]
    exact (h i (by simp)).sup (ih (fun j hj => h j (by simp [hj])))

lemma pow (h : Flux P V W c) (n : ℕ) : Flux P (V.pow n) (W.pow n) (n • c) := by
  have e (V : View E X) : V.pow n = Finset.univ.sup (fun i => V.comap (· i)) := by
    refine View.ext fun _ _ _ => ?_; simp [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.View.rel_finset_sup]
  rw [e, e]
  simpa using sum Finset.univ _ _ _ (fun (i : Fin n) _ => h.comap (fun x : Fin n → X => x i))

variable [Finite X]

lemma bound (h : Flux P V W c) (T) : P.book.vval W T ≤ P.book.vval V T + ↑c :=
  (h id).bound T

lemma score (h : Flux P V W c) {s} (hs : V.Score s) (T) :
    P.score W s T ≤ P.score V s T + ↑c := by
  obtain ⟨u, hu, hv⟩ := finite_cover W.fin
  have g := P.fold hu
  refine le_of_thin fun ε he => ?_
  filter_upwards [eventually_gt_atTop 0, marginal_light V g.nonneg he] with n hn l
  refine (P.sc_nsmul_le _ _ _ hn).trans ?_
  nth_rw 1 [← sum_cut V T]
  refine (P.sc_cover g ((W.supp_pow n).trans hv) _ _ (fun m => m.mono hs _)).trans
    (l.bound g.nonneg fun m => ?_)
  refine (add_le_add ((h.pow n).bound _) le_rfl).trans ?_
  rw [add_right_comm, nsmul_add, WithBot.coe_nsmul]
  exact add_le_add (P.cut_le hn hs m T) le_rfl

end Flux

namespace Price

variable (P : Price E C)

lemma flux_copy [Finite Y] (f : X → Y) (a b : E) :
    Flux P (View.copy a f) (View.copy b f) (dist a b * Real.log (Nat.card Y)) :=
  fun _ _ g => P.rules.change_copy a b (f ∘ g)

lemma flux_atom [Finite X] (a b : E) :
    Flux P (View.atom a X) (View.atom b X) (dist a b * Real.log (Nat.card X)) :=
  P.flux_copy id a b

lemma flux_drop [Finite Y] (f : X → Y) (a : E) :
    Flux P (View.copy a f) ⊥ (C.c * Real.log (Nat.card Y)) :=
  fun _ _ g => P.rules.drop_copy a (f ∘ g)

lemma flux_drop_many [Finite Y] (f : X → Y) (u : Finset E) :
    Flux P (View.copies u f) ⊥ (u.card * C.c * Real.log (Nat.card Y)) :=
  fun _ _ g => P.rules.drop_copies u (f ∘ g)

lemma flux_erase (hc : ¬ C.arch) (V : View E X) : Flux P V ⊥ 0 :=
  fun _ _ g => P.rules.ultra_drop hc (V.comap g)

lemma flux_ultra (hc : ¬ C.arch) {V W : View E X} (hw : W ≤ V) : Flux P V W 0 := by
  simpa [sup_eq_left.mpr hw] using (P.flux_erase hc V).sup_right W

variable [Finite X]

lemma flux_map (V : View S X) (f g : S → E) :
    Flux P (V.map f) (V.map g) (freight V f g) := by
  rw [map_signals V f, map_signals V g]
  exact Flux.sum _ _ _ _ (fun _ _ => P.flux_copy _ _ _)

lemma sc_move (V : View S X) {s} (hs : V.Score s) (f g : S → E) (T) :
    P.score (V.map g) s T ≤ P.score (V.map f) s T + ↑(freight V f g) :=
  (P.flux_map V f g).score (hs.map f) T

end Price

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma freight_fin (V : View S X) (f g : S → E) :
    (∑ᶠ a, dist (f a) (g a) * Real.log (Nat.card (Quotient (V.setoid a)))) = freight V f g := by
  refine finsum_eq_sum_of_support_subset _ fun a (ha : _ ≠ 0) => ?_
  simp only [Set.Finite.coe_toFinset]
  by_contra h
  have : Subsingleton (Quotient (V.setoid a)) := ⟨by
    rintro ⟨x⟩ ⟨y⟩
    exact Quotient.sound (V.rel_of_notMem h x y)⟩
  apply ha
  cases isEmpty_or_nonempty (Quotient (V.setoid a)) with
  | inl => simp
  | inr => simp

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

end
end FromHWTScoreFlux

/- HW.T.Score.Map -/
noncomputable section FromHWTScoreMap

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View soft scaleBot)
open Filter
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

variable {X S : Type}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma pow_map (V : View S X) (f : S → E) (n : ℕ) :
    (V.map f).pow n = (V.pow n).map f := by refine View.ext fun _ _ _ => ?_; simp; grind

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma Box.map {V : View S X} {B} (h : Box V B) (f : S → E) :
    Box (V.map f) B := by
  intro x hx
  refine h x fun a => ?_
  obtain ⟨y, hy, r⟩ := hx (f a)
  exact ⟨y, hy, r a rfl⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma sep_map {V : View S X} (hv : V.Separates) (f : S → E) :
    (V.map f).Separates := fun _ _ h => hv fun a => h (f a) a rfl

namespace Price

variable (P : Price E C) [Finite X]
variable {V : View S X} {s : X → ℝ} {T : X → K} {n : ℕ}

def lot (T : X → K) (s : X → ℝ) (f : S → E) (m : Marginal V n) :=
  P.book.vval ((V.pow n).map f) (m.cut T) + ↑(m.mark s)

lemma lot_le (hn : 0 < n) (hs : V.Score s) (f : S → E) (T : X → K) (m : Marginal V n) :
    P.lot T s f m ≤ n • P.score (V.map f) s T := by
  rw [lot, ← pow_map]
  exact P.sector hn (by rw [pow_map]; exact m.box.map f) (m.mono hs _)

lemma lot_soft {u : Finset E} {w : ℝ} (h : Fold P.book u w) {f : S → E}
    (hv : (V.map f).supp ⊆ u) (hn : 0 < n) (hs : V.Score s) (T : X → K) :
    n • P.score (V.map f) s T ≤ soft w (fun m : Marginal V n => P.lot T s f m) := by
  refine (P.sc_nsmul_le _ _ _ hn).trans ?_
  unfold lot
  simp_rw [← pow_map]
  nth_rw 1 [← sum_cut V]
  exact P.sc_cover h (((V.map f).supp_pow n).trans hv) _ _ (fun m => m.mono hs _)

lemma le_of_lot (hs : V.Score s) {f : S → E} {r}
    (h : ∀ n : ℕ, 0 < n → ∀ m : Marginal V n, P.lot T s f m ≤ n • r) :
    P.score (V.map f) s T ≤ r := by
  obtain ⟨u, hu, hv⟩ := finite_cover (V.map f).fin
  refine le_of_thin fun ε he => ?_
  filter_upwards [eventually_gt_atTop 0, marginal_light V (P.fold hu).nonneg he] with n hn l
  exact (P.lot_soft (P.fold hu) hv hn hs T).trans (l.bound (P.fold hu).nonneg (h n hn))

def mix (a b : ℝ) (x y : WithBot ℝ) := scaleBot a x + scaleBot b y

lemma mix_mono {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {x y u v}
    (hx : x ≤ u) (hy : y ≤ v) : mix a b x y ≤ mix a b u v := add_le_add (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_mono ha hx) (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_mono hb hy)

lemma mix_add (a b : ℝ) (x y u v) :
    mix a b (x + u) (y + v) = mix a b x y + mix a b u v := by
  simp only [mix, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_add]; ac_rfl

lemma mix_pair (a b x y : ℝ) : mix a b ↑x ↑y = ↑(a * x + b * y) := by
  rw [mix, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, WithBot.coe_add]

lemma mix_self {a b : ℝ} (hab : a + b = 1) (x) : mix a b x x = x := by
  cases x with
  | bot => simp [mix]
  | coe => rw [mix_pair, ← add_mul, hab, one_mul]

lemma mix_nsmul (a b : ℝ) (x y) (n : ℕ) :
    mix a b (n • x) (n • y) = n • mix a b x y := by
  induction n with
  | zero => simp [mix]
  | succ _ ih => rw [succ_nsmul, succ_nsmul, mix_add, ih, succ_nsmul]

lemma sc_interpolation {s t} (hs : V.Score s) (ht : V.Score t) (f g z : S → E)
    (T : X → K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ n (T' : (Fin n → X) → K), P.book.vval ((V.pow n).map z) T' ≤
      mix a b (P.book.vval ((V.pow n).map f) T') (P.book.vval ((V.pow n).map g) T')) :
    P.score (V.map z) (a • s + b • t) T ≤
      mix a b (P.score (V.map f) s T) (P.score (V.map g) t T) := by
  refine P.le_of_lot ((hs.smul a).plus (ht.smul b)) fun n hn m => ?_
  rw [← mix_nsmul]
  refine le_trans ?_ (mix_mono ha hb (P.lot_le hn hs f T m) (P.lot_le hn ht g T m))
  rw [lot, lot, lot, mix_add, mix_pair]
  refine add_le_add (h n _) (le_of_eq (congrArg _ ?_))
  simp [Marginal.mark, tsumScore, Finset.sum_add_distrib, Finset.mul_sum]

lemma real_interpolation (hv : V.Separates) {s t} (hs : V.Score s) (ht : V.Score t)
    (f g z : S → E) (T : X → K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ n (T' : (Fin n → X) → K), P.book.vval ((V.pow n).map z) T' ≤
      mix a b (P.book.vval ((V.pow n).map f) T') (P.book.vval ((V.pow n).map g) T')) :
    P.scoreReal (V.map z) (a • s + b • t) T ≤
      a * P.scoreReal (V.map f) s T + b * P.scoreReal (V.map g) t T := by
  by_cases hz : T = 0
  · simp [hz, P.scoreReal_zero]
  rw [← WithBot.coe_le_coe, ← mix_pair, P.coe_sc (sep_map hv _) _ hz,
    P.coe_sc (sep_map hv _) _ hz, P.coe_sc (sep_map hv _) _ hz]
  exact P.sc_interpolation hs ht f g z T ha hb h

lemma real_convex {V : View E X} (hv : V.Separates) {s t} (hs : V.Score s) (ht : V.Score t)
    (T : X → K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    P.scoreReal V (a • s + b • t) T ≤ a * P.scoreReal V s T + b * P.scoreReal V t T := by
  simpa using P.real_interpolation hv hs ht id id id T ha hb (by simp [mix_self hab])

end Price

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

end
end FromHWTScoreMap

/- HW.T.Score.Joint -/
noncomputable section FromHWTScoreJoint

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View logBot expBot)
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

namespace Tariff

lemma scalar_ultra (hc : ¬ C.arch) (x y : K) :
    C.scalar (x + y) ≤ max (C.scalar x) (C.scalar y) := by
  rcases le_max_iff.mp (C.ultra hc x y) with h | h
  · exact le_max_of_le_left (C.charge_mono (C.abv.nonneg _) h)
  · exact le_max_of_le_right (C.charge_mono (C.abv.nonneg _) h)

lemma abv_ultra (hc : ¬ C.arch) : IsNonarchimedean (fun x => expBot (C.scalar x)) := by
  intro x y
  rw [← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_strictMono.monotone.map_max]
  exact ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_strictMono.monotone (scalar_ultra hc x y)

def abvOfUltra (hc : ¬ C.arch) : AbsoluteValue K ℝ :=
  { add_le' x y := (abv_ultra hc x y).trans
      (max_le (le_add_of_nonneg_right (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_nonneg _))
        (le_add_of_nonneg_left (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_nonneg _)))
    toFun x := expBot (C.scalar x)
    map_mul' x y := by rw [scalar_mul, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_add]
    nonneg' _ := ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_nonneg _
    eq_zero' _ := by simp }
end Tariff

namespace Price

variable (P : Price E C)

def toERH (hc : ¬ C.arch) :
    ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.Price (width (E := E)) (Tariff.abvOfUltra hc) where
  val := P.val
  ultra := Tariff.abv_ultra hc
  val_eq_bot := P.val_eq_bot
  val_tmul := P.val_tmul
  val_smul L c T := by
    change _ = logBot (expBot (C.scalar c)) + _
    rw [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.logBot_expBot, P.val_smul]
  width_nonneg s _ := width_nonneg s
  width_singleton := width_singleton
  direct hs hL hT := by rw [P.direct hs hL hT, C.c_nonarch hc, add_zero]
  mono_kernel := by
    intro X Y _ _ L M T U f hf hi h
    let A : Matrix Y X K := Matrix.of (fun y x => f (x, y))
    have ha : IsLocal L M A := IsLocal.transpose hf
    have he : U = mv A T := by
      ext; rw [h, mv_apply]; exact Finset.sum_congr rfl fun _ _ => mul_comm ..
    rw [he]
    refine P.rules.mono_mv ha (C.feeOp_ultra hc fun y x => ?_) T
    apply ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_strictMono.le_iff_le.mp
    simpa using! hi (x, y)

variable {X S : Type} [Finite X]

lemma val_joint (hc : ¬ C.arch) (L : Layout S X) (f g : S → E) (T : X → K)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    P.book.val (L.map (a • f + b • g)) T ≤
      mix a b (P.book.val (L.map f) T) (P.book.val (L.map g) T) := by
  have : a = 1 - b := by linarith
  subst a
  by_cases hz : T = 0
  · rw [hz, P.rules.val_zero]; exact bot_le
  simp_rw [← P.rules.coe_real _ hz, mix_pair, WithBot.coe_le_coe]
  refine (P.toERH hc).real_between L T f g _ ⟨hb, by linarith⟩ fun i _ => ?_
  simp only [width_pair, Pi.add_apply, Pi.smul_apply, ← AffineMap.lineMap_apply_module,
    dist_left_lineMap, dist_lineMap_right]
  simp [abs_of_nonneg, ha, hb]

lemma vval_joint (hc : ¬ C.arch) (V : View S X) (f g : S → E) (T : X → K)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    P.book.vval (V.map (a • f + b • g)) T ≤
      mix a b (P.book.vval (V.map f) T) (P.book.vval (V.map g) T) := by
  simp_rw [P.rules.vval_map]
  exact P.val_joint hc V.layout f g (V.expand T) ha hb hab

lemma real_joint (hc : ¬ C.arch) {V : View S X} (hv : V.Separates)
    {s t} (hs : V.Score s) (ht : V.Score t)
    (f g : S → E) (T : X → K)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    P.scoreReal (V.map (a • f + b • g)) (a • s + b • t) T ≤
      a * P.scoreReal (V.map f) s T + b * P.scoreReal (V.map g) t T :=
  P.real_interpolation hv hs ht _ _ _ T ha hb (fun _ T' => P.vval_joint hc _ f g T' ha hb hab)

lemma sc_collapse {V : View S X} (hv : V.Separates) {s} (hs : V.Score s)
    (T : X → K) (f : S → E) (e : E) :
    P.score (V.map f) s T ≤ C.marks s T + ↑(freight V (fun _ => e) f) := by
  have eq : V.map (fun _ => e) = View.atom e X := by
    refine View.ext fun a x y => ?_
    by_cases h : a = e
    · subst a
      simp only [View.rel_map, forall_const, View.rel_atom]
      exact ⟨fun h => hv h, fun h => by rw [h]; exact fun _ => V.refl ..⟩
    · simp [h, Ne.symm h]
  simpa only [eq, P.sc_atom] using P.sc_move V hs (fun _ => e) f T

omit [FiniteDimensional ℝ E] in
private lemma constant_midpoint (g : E → ℝ) (hb : BddAbove (Set.range g))
    (h : ∀ x y, g ((2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • y) ≤ 2⁻¹ * g x + 2⁻¹ * g y) (x) :
    g x = ⨆ y, g y := by
  refine (le_ciSup hb x).antisymm ?_
  have hh : (⨆ y, g y) ≤ 2⁻¹ * g x + 2⁻¹ * (⨆ y, g y) := by
    refine ciSup_le fun y => ?_
    have hz := h x (y + y - x)
    rw [show (2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • (y + y - x) = y by module] at hz
    exact hz.trans (by gcongr; exact le_ciSup hb _)
  linarith

lemma sc_transl (hc : ¬ C.arch) {V : View E X} (hv : V.Separates)
    {s} (hs : V.Score s) (T : X → K) (e : E) :
    P.score (V.map (· + e)) s T = P.score V s T := by
  by_cases hz : T = 0
  · simp [hz, P.sc_zero]
  let g (x : E) := P.scoreReal (V.map (· + x)) s T
  suffices g e = g 0 by
    rw [← P.coe_sc (sep_map hv _) _ hz, ← P.coe_sc hv _ hz]
    congr 1; simpa only [g, show (· + (0 : E)) = id from funext add_zero, View.map_id] using this
  have hb : BddAbove (Set.range g) := by
    obtain ⟨b, he⟩ := WithBot.ne_bot_iff_exists.mp (mt (C.marks_eq_bot (s := s)).mp hz)
    refine ⟨b + freight V 0 id, Set.forall_mem_range.mpr fun x => ?_⟩
    rw [← WithBot.coe_le_coe, WithBot.coe_add, he]
    unfold g
    rw [P.coe_sc (sep_map hv _) _ hz]
    simpa [freight] using P.sc_collapse hv hs T (· + x) x
  have mid (x y : E) : g ((2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • y) ≤ 2⁻¹ * g x + 2⁻¹ * g y := by
    have h := P.real_joint hc hv hs hs (· + x) (· + y) T (a := 2⁻¹) (b := 2⁻¹)
      (by norm_num) (by norm_num) (by norm_num)
    rw [show (2 : ℝ)⁻¹ • (· + x) + (2 : ℝ)⁻¹ • (· + y) =
      (· + ((2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • y)) by ext; dsimp; module,
      show (2 : ℝ)⁻¹ • s + (2 : ℝ)⁻¹ • s = s by module] at h
    exact h
  exact (constant_midpoint g hb mid e).trans (constant_midpoint g hb mid 0).symm

end Price

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

end
end FromHWTScoreJoint

/- HW.T.Norm.Toll -/
noncomputable section FromHWTNormToll

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open scoped Classical

variable {K X Y X' Y' : Type} [Field K] [Finite X] [Finite Y]
variable [Finite X'] [Finite Y']

omit [Finite Y] [Finite Y'] in
lemma mv_reindex (e : X ≃ X') (g : Y → Y') (A : Matrix Y' X' K) (T : X' → K) :
    mv (A.submatrix g e) (T ∘ e) = mv A T ∘ g := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite X'
  ext
  rw [mv_apply, Function.comp_apply, mv_apply]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

namespace Tariff

variable (C : Tariff K)

lemma marks_reindex (e : X ≃ Y) (t : Y → ℝ) (T : Y → K) :
    C.marks (t ∘ e) (T ∘ e) = C.marks t T := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [marks_eq, marks_eq]; exact ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_equiv C.c e (fun y => C.scalar (T y) + ↑(t y))

lemma toll_reindex (e : X ≃ X') (g : Y ≃ Y') (s : X' → ℝ) (t : Y' → ℝ) (A : Matrix Y' X' K) :
    C.toll (s ∘ e) (t ∘ g) (A.submatrix g e) = C.toll s t A := by
  apply le_antisymm
  · refine (C.toll_le_iff ..).mpr fun T => ?_
    rw [show T = (T ∘ e.symm) ∘ e by ext; simp,
      mv_reindex, C.marks_reindex, C.marks_reindex]
    exact C.marks_mv ..
  · refine (C.toll_le_iff ..).mpr fun T => ?_
    rw [← C.marks_reindex g, ← mv_reindex e, ← C.marks_reindex e s T]
    exact C.marks_mv ..

lemma toll_mul {I : Type} [Fintype I] (s : X → ℝ) (u : I → ℝ) (t : Y → ℝ)
    (A : Matrix I X K) (B : Matrix Y I K) :
    C.toll s t (B * A) ≤ C.toll s u A + C.toll u t B :=
  (C.toll_le_iff ..).mpr fun T => by
    rw [mul_mv, ← add_assoc]
    exact (C.marks_mv u t B _).trans (add_le_add (C.marks_mv ..) le_rfl)

lemma toll_one [DecidableEq X] (s : X → ℝ) :
    C.toll s s (1 : Matrix X X K) ≤ 0 := (C.toll_le_iff ..).mpr (by simp)

lemma marks_project (s : X → ℝ) (B : Set X) (T) :
    C.marks s (B.indicator T) ≤ C.marks s T := by
  let := Fintype.ofFinite X
  rw [marks_eq, marks_eq]
  refine ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_mono C.c_nonneg fun x => ?_
  by_cases hx : x ∈ B <;> simp [hx]

lemma mass_project (B : Set X) (T) : C.mass (B.indicator T) ≤ C.mass T := by
  simpa [marks_zero_score] using C.marks_project 0 B T

lemma marks_level {s : X → ℝ} {T : X → K} {a} (h : ∀ x, T x ≠ 0 → s x = a) :
    C.marks s T = C.mass T + ↑a := by
  let := Fintype.ofFinite X
  rw [marks_eq, mass_eq, ← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  refine soft_congr fun x => ?_
  by_cases hx : T x = 0
  · simp [hx]
  · rw [h x hx]

end Tariff

def tpiMat {I : Type} [Fintype I] {A B : I → Type} (M : ∀ i, Matrix (B i) (A i) K) :
    Matrix (∀ i, B i) (∀ i, A i) K :=
  Matrix.of fun y x => ∏ i, M i (y i) (x i)

lemma Tariff.toll_pi {I : Type} [Fintype I] {A B : I → Type}
    [∀ i, Finite (A i)] [∀ i, Finite (B i)]
    (C : Tariff K) (s : ∀ i, A i → ℝ) (t : ∀ i, B i → ℝ) (M : ∀ i, Matrix (B i) (A i) K) :
    C.toll (fun x => ∑ i, s i (x i)) (fun y => ∑ i, t i (y i)) (tpiMat M) =
      ∑ i, C.toll (s i) (t i) (M i) := by
  rcases isEmpty_or_nonempty I with hem | ⟨⟨i⟩⟩
  · simp only [Fintype.sum_empty]
    apply le_antisymm
    · let := Fintype.ofFinite (∀ i, A i)
      let := Fintype.ofFinite (∀ i, B i)
      refine (C.toll_bound ..).trans ?_
      simp [marks_eq, tpiMat, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_const]
    · simpa [tpiMat] using C.entry_toll (fun _ => 0) (fun _ => 0) (tpiMat M) default default
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun i => C.toll (s i) (t i) (M i)) i,
    ← Tariff.toll_pi C (fun j : {j // j ≠ i} => s j) (fun j => t j) (fun j => M j),
    ← C.toll_kron, ← C.toll_reindex (Equiv.piSplitAt i A) (Equiv.piSplitAt i B)]
  congr 1
  · ext; exact Fintype.sum_eq_add_sum_subtype_ne _ _
  · ext; exact Fintype.sum_eq_add_sum_subtype_ne _ _
  · ext; exact Fintype.prod_eq_mul_prod_subtype_ne _ _
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)

variable {I : Type} [Fintype I] {A B : I → Type}

lemma IsLocal.pi {S : Type} {L : ∀ i, Layout S (A i)} {N : ∀ i, Layout S (B i)}
    {M : ∀ i, Matrix (B i) (A i) K} (h : ∀ i, IsLocal (L i) (N i) (M i)) :
    IsLocal (Layout.pi L) (Layout.pi N) (tpiMat M) := by
  simp only [IsLocal, tpiMat, Matrix.of_apply]
  exact Layout.pure_prod fun i _ =>
    (h i).raw.pull (M := (Layout.pi N).prod (Layout.pi L))
      (f := fun p => (p.1 i, p.2 i)) fun _ _ _ r => ⟨r.1 i, r.2 i⟩

lemma mv_pi [∀ i, Finite (A i)] (M : ∀ i, Matrix (B i) (A i) K) (T) :
    mv (tpiMat M) (tpi T) = tpi (fun i => mv (M i) (T i)) := by
  let : ∀ i, Fintype (A i) := fun i => Fintype.ofFinite _
  ext
  simp [tpiMat, mv_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

end
end FromHWTNormToll

/- HW.T.Score.Transfer -/
noncomputable section FromHWTScoreTransfer

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open scoped Classical

variable {K X Y : Type} [Field K] [Finite X] [Finite Y]

def maskMat (B : Set X) (D : Set Y) (A : Matrix Y X K) : Matrix Y X K :=
  Matrix.of fun y x => if x ∈ B ∧ y ∈ D then A y x else 0

omit [Finite Y] in
lemma mv_maskMat (B : Set X) (D : Set Y) (A : Matrix Y X K) (T) :
    mv (maskMat B D A) T = D.indicator (mv A (B.indicator T)) := by
  let := Fintype.ofFinite X
  ext y
  by_cases hy : y ∈ D
  · rw [Set.indicator_of_mem hy, mv_apply, mv_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ B <;> simp [maskMat, hx, hy]
  · simp [hy, mv_apply, maskMat]

lemma IsLocal.mask {S : Type} {L : Layout S X} {M : Layout S Y} {A : Matrix Y X K}
    (h : IsLocal L M A) {B D} (hB : Box L.view B) (hD : Box M.view D) :
    IsLocal L M (maskMat B D A) := by
  have hd : Box (M.prod L).view {p | p.2 ∈ B ∧ p.1 ∈ D} :=
    (hB.pull (W := (M.prod L).view) (f := Prod.snd) fun _ _ _ r => r.2).inter
      (hD.pull (f := Prod.fst) fun _ _ _ r => r.1)
  unfold IsLocal
  convert! h.raw.mul (box_pure hd) using 1
  ext; simp [maskMat, Set.indicator]

lemma Tariff.fee_mask (C : Tariff K) {s : X → ℝ} {t : Y → ℝ} {B D} {a b : ℝ}
    (hs : ∀ x ∈ B, s x = a) (ht : ∀ y ∈ D, t y = b) (A : Matrix Y X K) :
    C.feeOp (maskMat B D A) ≤ ↑(a - b) + C.toll s t A := by
  refine (C.feeOp_le ..).mpr fun T => ?_
  rw [mv_maskMat]
  have h := ((C.marks_project t D _).trans (C.marks_mv s t A (B.indicator T)))
  rw [C.marks_level (mono_indicator.mpr fun y hy _ => ht y hy),
    C.marks_level (mono_indicator.mpr fun x hx _ => hs x hx)] at h
  replace h := add_le_add_left h (↑(-b) : WithBot ℝ)
  rw [add_assoc, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero, add_zero, add_right_comm, add_assoc _ (↑a : WithBot ℝ), ← WithBot.coe_add, add_assoc] at h
  exact h.trans (add_le_add (C.mass_project ..) le_rfl)

namespace Price

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {C : Tariff K}
variable (P : Price E C)

def pass (V : View E X) (W : View E Y) (A : Matrix Y X K) (j : WithBot ℝ) : Prop :=
  ∀ {B D}, Box V B → Box W D → ∀ T,
    P.book.vval W (mv (maskMat B D A) T) ≤
      P.book.vval V T + j + C.feeOp (maskMat B D A)

lemma pass_local {L : Layout E X} {M : Layout E Y} {A : Matrix Y X K} (h : IsLocal L M A) :
    P.pass L.view M.view A 0 := by
  intro B D hB hD T
  rw [P.rules.vval_view, P.rules.vval_view, add_zero]
  exact P.rules.val_mv (h.mask hB hD) _

lemma sc_pass {V : View E X} {W : View E Y} {s : X → ℝ} {t : Y → ℝ}
    (hs : V.Score s) (ht : W.Score t) {A : Matrix Y X K} {j}
    (h : ∀ n, 0 < n → P.pass (V.pow n) (W.pow n) (tpiMat (fun _ => A)) (n • j))
    (T : X → K) :
    P.score W t (mv A T) ≤ P.score V s T + j + C.toll s t A := by
  obtain ⟨u, hu, hv⟩ := finite_cover W.fin
  have g := P.fold hu
  apply le_of_thin
  intro ε he
  filter_upwards [eventually_gt_atTop 0, marginal_light V g.nonneg (half_pos he),
    marginal_light W g.nonneg (half_pos he)] with n hn l k
  let F := tpiMat (fun _ : Fin n => A)
  have toll : C.toll (tsumScore s n) (tsumScore t n) F = n • C.toll s t A := by
    simpa using! C.toll_pi (fun _ : Fin n => s) (fun _ => t) (fun _ => A)
  rw [show (n : ℝ) * ε = n * (ε / 2) + n * (ε / 2) by ring, WithBot.coe_add, ← add_assoc,
    nsmul_add, nsmul_add, ← toll]
  refine (P.cut_soft g hv hn ht _).trans (k.bound g.nonneg fun m => ?_)
  have eq : tpow (mv A T) n = mv F (tpow T n) := (mv_pi _ _).symm
  rw [Marginal.cut, eq, ← sum_cut V T, mv_sum, ind_sum]
  refine (add_le_add (g.vbound ((W.supp_pow n).trans hv) _) le_rfl).trans ?_
  rw [← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  refine l.bound g.nonneg fun q => ?_
  have pass := h n hn q.box m.box (q.cut T)
  have ee : q.cell.indicator (q.cut T) = q.cut T := by
    ext x; by_cases e : x ∈ q.cell <;> simp [Marginal.cut, e]
  rw [mv_maskMat, ee] at pass
  have fee := C.fee_mask (fun x hx => Marginal.on (m := q) hs hx)
    (fun y hy => Marginal.on (m := m) ht hy) F
  refine (add_le_add (pass.trans (add_le_add le_rfl fee)) le_rfl).trans ?_
  rw [add_assoc, add_right_comm (↑(q.mark s - m.mark t) : WithBot ℝ),
    ← WithBot.coe_add, sub_add_cancel, ← add_assoc, add_right_comm _ (n • j)]
  exact add_le_add (add_le_add (P.cut_le hn hs q T) le_rfl) le_rfl

lemma sc_mv {L : Layout E X} {M : Layout E Y} {s : X → ℝ} {t : Y → ℝ}
    (hs : L.view.Score s) (ht : M.view.Score t) {A : Matrix Y X K}
    (h : IsLocal L M A) (T) :
    P.score M.view t (mv A T) ≤ P.score L.view s T + C.toll s t A := by
  rw [← add_zero (P.score L.view s T)]
  refine P.sc_pass hs ht (fun n _ => ?_) T
  rw [smul_zero]
  exact P.pass_local (IsLocal.pi (fun _ => h))

end Price

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

end
end FromHWTScoreTransfer

/- HW.T.Score.Symmetry -/
noncomputable section FromHWTScoreSymmetry

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View scaleBot)
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

namespace Price

variable (P : Price E C)
variable {X : Type} [Finite X]
variable {V : View E X} {s : X → ℝ}

lemma scaled_pull {C' : Tariff K} (Q : Price E C') {f : E → E} {r : ℝ} (hr : 0 < r)
    (h : ∀ {Y : Type} [Finite Y] (L : Layout E Y) (T),
      P.val (L.map f) T = scaleBot r (Q.val L T))
    (hs : V.Score s) (T : X → K) :
    P.score (V.map f) (r • s) T = scaleBot r (Q.score V s T) := by
  have bid (n) (m : Marginal V n) : P.lot T (r • s) f m = scaleBot r (Q.lot T s id m) := by
    rw [lot, P.rules.vval_map, lot, View.map_id, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_add, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe]
    refine congrArg₂ _ (h _ _) (congrArg _ ?_)
    simp [Marginal.mark, tsumScore, Finset.mul_sum]
  apply le_antisymm
  · refine P.le_of_lot (hs.smul r) fun n hn m => ?_
    rw [bid, nsmul_eq_scaleBot hn, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot, mul_comm, ← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot,
      ← nsmul_eq_scaleBot hn, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_le_scaleBot hr]
    simpa using Q.lot_le hn hs id T m
  · rw [← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_le_scaleBot (inv_pos.mpr hr), ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot,
      inv_mul_cancel₀ hr.ne', ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_one]
    nth_rw 1 [← V.map_id]
    refine Q.le_of_lot hs fun n hn m => ?_
    rw [← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_le_scaleBot hr, ← bid, nsmul_eq_scaleBot hn,
      ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot, mul_comm, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot, mul_inv_cancel_right₀ hr.ne',
      ← nsmul_eq_scaleBot hn]
    exact P.lot_le hn (hs.smul r) f T m

lemma sc_pull {C' : Tariff K} (Q : Price E C') {f : E → E}
    (h : ∀ {Y : Type} [Finite Y] (L : Layout E Y) (T), P.val (L.map f) T = Q.val L T)
    (hs : V.Score s) (T : X → K) :
    P.score (V.map f) s T = Q.score V s T := by
  simpa using P.scaled_pull Q (f := f) zero_lt_one (fun L T => by rw [h, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_one]) hs T

end Price

lemma ExactPrice.sc_hom (H : ExactPrice E K) {X : Type} [Finite X]
    {V : View E X} (hv : V.Separates) {s} (hs : V.Score s)
    (T : X → K) {a : ℝ} (ha : 0 ≤ a) :
    H.score (V.map (a • ·)) (a • s) T = scaleBot a (H.score V s T) := by
  rcases ha.eq_or_lt with rfl | h
  · by_cases hz : T = 0
    · simp [hz, H.sc_zero]
    have h := H.scaled_pull H.toPrice (r := 2) (by norm_num) (fun L T => H.hom L T (by norm_num))
      ((hs.map ((0 : ℝ) • ·)).smul 0) T
    rw [View.map_map,
      show ((2 : ℝ) • ·) ∘ (fun x : E => (0 : ℝ) • x) = (fun x => (0 : ℝ) • x) by ext; simp,
      smul_smul, mul_zero] at h
    rw [← H.coe_sc (sep_map hv _) _ hz, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, WithBot.coe_eq_coe] at h
    rw [← H.coe_sc (sep_map hv _) _ hz, ← H.coe_sc hv _ hz, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, WithBot.coe_eq_coe]
    linarith
  · exact H.scaled_pull H.toPrice h (fun L T => H.hom L T h) hs T

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

end
end FromHWTScoreSymmetry

/- HW.T.Score.Continuous -/
noncomputable section FromHWTScoreContinuous

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View soft)
open Filter Topology
open scoped Classical ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

namespace Price

variable {X : Type} [Finite X]
variable {V : View E X} {s : X → ℝ}

variable (C)

lemma continuous_scReal (hv : V.Separates) (hs : V.Score s) (T : X → K) :
    Continuous (fun P : Price E C => P.scoreReal V s T) := by
  by_cases hz : T = 0
  · simp [hz, scoreReal_zero, continuous_const]
  rcases isEmpty_or_nonempty (Price E C) with hem | ⟨⟨Q⟩⟩
  · rw [continuous_iff_continuousAt]; exact fun x => isEmptyElim x
  obtain ⟨u, hu, hvU⟩ := finite_cover V.fin
  have hw := (Q.fold hu).nonneg
  apply continuous_of_uniform_approx_of_continuous
  intro r hr
  obtain ⟨ε, he, le⟩ := Metric.mem_uniformity_dist.mp hr
  obtain ⟨n, hn, l⟩ := ((eventually_gt_atTop 0).and (marginal_light V hw (half_pos he))).exists
  let f (P : Price E C) := soft (C.pad u) (P.bid (V := V) (n := n) T s)
  have cf : Continuous f :=
    (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.continuous_soft hw).comp (continuous_pi fun _ =>
      (continuous_val C _ _).add continuous_const)
  have band (P : Price E C) : Band (↑(n * P.scoreReal V s T)) (f P) (n * (ε / 2)) := by
    rw [← nsmul_eq_mul, WithBot.coe_nsmul, P.coe_sc hv _ hz]
    exact P.bid_band (P.fold hu) hvU hn hs T l
  have exists_g (P) : ∃ y : ℝ, ↑y = f P :=
    WithBot.ne_bot_iff_exists.mp ((WithBot.bot_lt_coe _).trans_le (band P).le).ne'
  choose g eq using exists_g
  have cg : Continuous g := WithBot.isEmbedding_coe.continuous_iff.mpr
    (cf.congr (fun P => (eq P).symm))
  refine ⟨fun P => (n : ℝ)⁻¹ * g P, continuous_const.mul cg, fun P => le ?_⟩
  obtain ⟨a, b⟩ := band P
  rw [← eq, WithBot.coe_le_coe, ← le_inv_mul_iff₀ (by positivity)] at a
  rw [← eq, ← WithBot.coe_add, WithBot.coe_le_coe, ← mul_add,
    ← inv_mul_le_iff₀ (by positivity)] at b
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr a)]
  linarith

lemma bounded_sc (hv : V.Separates) (hs : V.Score s) (T : X → K) :
    Bounded (fun P : Price E C => P.scoreReal V s T) := by
  obtain ⟨b, hb⟩ := (isCompact_range (continuous_scReal C hv hs T).abs).bddAbove
  exact ⟨b, fun P => hb (Set.mem_range_self P)⟩

variable {C}

lemma cyl {f : Price E C → ℝ} (hf : Continuous f) : Cyl f := by
  let : MeasurableSpace (Price E C) := .comap coords inferInstance
  change Measurable f
  refine measurable_of_Iio fun a => ?_
  have openS := (isOpen_Iio (a := a)).preimage hf
  obtain ⟨U, hU, eU⟩ := isOpen_induced_iff.mp openS
  have sep (q : {q : ℚ // ↑q < a}) :
      ∃ B, MeasurableSet B ∧ f ⁻¹' Set.Iic (q.val : ℝ) ⊆ B ∧ B ⊆ f ⁻¹' Set.Iio a := by
    let D := f ⁻¹' Set.Iic (q.val : ℝ)
    have hD : IsCompact D := (isClosed_Iic.preimage hf).isCompact
    have pull (x : D) : coords x.val ∈ U := by
      change x.val ∈ coords ⁻¹' U
      rw [eU]
      exact lt_of_le_of_lt x.property q.property
    choose I u hu sub using (fun x : D => isOpen_pi_iff.mp hU _ (pull x))
    let B (x : D) := (coords : Price E C → _) ⁻¹' ((I x : Set _).pi (u x))
    have meas (x) : MeasurableSet (B x) :=
      ⟨_, MeasurableSet.pi (I x).countable_toSet (fun i hi => (hu x i hi).1.measurableSet), rfl⟩
    have op (x) : IsOpen (B x) :=
      isOpen_induced_iff.mpr ⟨_, isOpen_set_pi (I x).finite_toSet (fun i hi => (hu x i hi).1), rfl⟩
    obtain ⟨t, ht⟩ := hD.elim_finite_subcover B op
      (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, fun i hi => (hu ⟨x, hx⟩ i hi).2⟩)
    refine ⟨_, Finset.measurableSet_biUnion t (fun x _ => meas x), ht, ?_⟩
    rw [← eU]
    exact Set.iUnion₂_subset (fun x _ => Set.preimage_mono (sub x))
  choose B meas lower upper using sep
  have e : f ⁻¹' Set.Iio a = ⋃ q, B q := by
    refine Set.Subset.antisymm (fun x hx => ?_) (Set.iUnion_subset upper)
    obtain ⟨q, l, r⟩ := exists_rat_btwn (show f x < a from hx)
    exact Set.mem_iUnion.mpr ⟨⟨q, r⟩, lower ⟨q, r⟩ l.le⟩
  rw [e]
  exact MeasurableSet.iUnion meas

end Price

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

end
end FromHWTScoreContinuous

/- HW.T.Scored -/
noncomputable section FromHWTScored

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open scoped Classical

instance : ScoreAPI where
  scores := {
    score_eq_bot := fun P => fun hv => P.sc_eq_bot hv
    scoreReal_mk := fun P => fun hv => fun s => fun ht => P.coe_sc hv s ht
    score_const := fun P => fun _ => P.sc_const _
    score_const_layout := fun P => fun L => fun c => fun T => by
      rw [P.sc_const, P.rules.vval_view]; rfl
    score_atom := fun P => fun e => fun s => fun T => by rw [P.sc_atom, Tariff.marks]
    score_delta := fun P => fun _ => fun _ => fun T => fun x => fun h => by
      conv_lhs => rw [show T = Pi.single x (T x) by ext y; by_cases e : y = x <;> simp [e, h]]
      exact P.sc_single ..
    score_congr := fun P => fun hv => fun hw => fun _ => fun _ => P.sc_match_sep hv hw
    score_face := fun P => fun _ => fun hs => fun hw => fun nn => fun hf => P.sc_face hs hw nn hf
    score_box := fun P => fun _ => fun _ => fun T => fun h => P.sc_box h _ T
    score_tmul := fun P => fun _ => fun hs => fun _ => fun ht => P.sc_prod hs ht
    score_smul := fun P => fun _ => fun hs => P.sc_smul hs
    score_shift := fun P => fun _ => fun hs => fun c => fun T =>
      P.sc_shift (hs.add (.const c)) hs T (fun _ _ => rfl)
    score_le := fun P => fun _ => fun hs => fun ht => P.sc_shift_le hs ht
    score_direct := fun P => fun _ => fun hs => fun hu => fun hv => fun _ => fun hd =>
      P.sc_direct hu hv hs hd
    score_sum_le := fun P => fun _ => fun hs => fun hu => fun hv => P.sc_sum_le hu hv hs
    score_ghz := fun P => fun hu => fun s => fun T => by
      rename_i X _ _
      let := Fintype.ofFinite X
      exact P.ghz_score hu s T
    score_move := fun P => fun _ => fun hs => fun f => fun g => fun T => by
      rw [freight_fin]; exact P.sc_move _ hs f g T
    score_convex := fun P => fun hv => fun hs => fun ht => P.real_convex hv hs ht
    score_joint := fun P => fun hc => fun hv => fun hs => fun ht => P.real_joint hc hv hs ht
    score_transl := fun P => fun hc => fun hv => fun hs => P.sc_transl hc hv hs
    score_bound := fun hv => Price.bounded_sc _ hv
    score_mv := fun P => fun hs => fun ht => P.sc_mv hs ht
    score_expand := fun P => fun _ => fun hs => P.sc_expand hs }
  score_hom := fun H => fun hv => H.sc_hom hv

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

end
end FromHWTScored
