import Conjectures.Goldbach.DswStepGammaProgression.Cofactors
-- Row transport adapted from DswStepPerturbedSawinSum by @xiao-qiu-qiu 10423e4295.

section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit
open Fiber.Row Rank.Line Rank.Tate
namespace Stage
open Silent
open Raw.Canonical (Switch Tilt Near)

variable {p n m t : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable {S D H : Stage p B} {π τ : Perm (Option B)}

def vertical (S : Stage p B) : Switch S.coeff := Raw.Canonical.buildSwitch S.fits

def baseCol (S : Stage p B) (j : Option B) := Rank.Tate.extend (column S.frame.a 1 j)

structure Change (S : Stage p B) (t : ℕ) where
  f : Raw.Op p (Index B)
  u : Raw.Op p (Index B)
  fu : f*u = 1
  uf : u*f = 1
  tf : Tilt indexWeight indexWeight 0 f
  tu : Tilt indexWeight indexWeight 0 u
  small : Near f 1
  small_u : Near u 1
  legal : ∀ x, Cut.Live (usable t) (f x) ↔ Cut.Live (usable t) x
  col : 1 ≤ Fintype.card B → t ≤ Fintype.card B+1 → ∀ j x, Cut.Live (usable t) x →
    f (S.baseCol j x) = S.vertical.column S.chart t j (f x)

theorem change_exists (S : Stage p B) (t : ℕ) : Nonempty (Change S t) := by
  by_cases h : 1 ≤ Fintype.card B ∧ t ≤ Fintype.card B+1
  · obtain ⟨T⟩ := Raw.Canonical.Alternating.solve S.vertical S.chart S.nodes h.1 S.fits h.2
    exact ⟨⟨T.f,T.u,T.fu,T.uf,T.tf,T.tu,T.near,T.near_u,T.legal,fun _ _ => T.col⟩⟩
  exact ⟨⟨1,1,one_mul _,one_mul _,Tilt.one _ _,Tilt.one _ _,Near.refl _,Near.refl _,
    fun _ => Iff.rfl,fun hb ht => (h ⟨hb,ht⟩).elim⟩⟩

def change (S : Stage p B) (t : ℕ) : Change S t :=
  let T := (change_exists { S with β := 0 } t).some
  ⟨T.f,T.u,T.fu,T.uf,T.tf,T.tu,T.small,T.small_u,T.legal,T.col⟩

lemma Change.fu_apply (T : Change S t) (x : Float.quotient p B) : T.f (T.u x) = x := by
  rw [← ContinuousLinearMap.mul_apply,T.fu,one_apply_eq_self]

lemma Change.uf_apply (T : Change S t) (x : Float.quotient p B) : T.u (T.f x) = x := by
  rw [← ContinuousLinearMap.mul_apply,T.uf,one_apply_eq_self]

lemma Change.live (T : Change S t) {x : Float.quotient p B} (hx : Cut.Live (usable t) x) :
    Cut.Live (usable t) (T.f x) := (T.legal _).mpr hx

lemma Change.live_u (T : Change S t) {x : Float.quotient p B} (hx : Cut.Live (usable t) x) :
    Cut.Live (usable t) (T.u x) := (T.legal _).mp (by rwa [fu_apply])

lemma Change.reverse (T : Change S t) (hb : 1 ≤ Fintype.card B) (ht : t ≤ Fintype.card B+1)
    (j : Option B) {x : Float.quotient p B} (hx : Cut.Live (usable t) x) :
    T.u (S.vertical.column S.chart t j x) = S.baseCol j (T.u x) := by
  have he := T.col hb ht j (T.u x) (T.live_u hx)
  rw [fu_apply] at he
  rw [← he,uf_apply]

def through (S D : Stage p B) (t : ℕ) (A : Raw.Op p (Index B)) : Raw.Op p (Index B) :=
  (D.change t).u * A * (S.change t).f

lemma through_apply (S D : Stage p B) (t : ℕ) (A : Raw.Op p (Index B)) (x : Float.quotient p B) :
    S.through D t A x = (D.change t).u (A ((S.change t).f x)) := rfl

lemma through_comp (S D H : Stage p B) (t : ℕ) (A V : Raw.Op p (Index B)) :
    S.through H t (V.comp A) = (D.through H t V).comp (S.through D t A) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.comp_apply,through_apply,Change.fu_apply]

lemma through_trace (S : Stage p B) (t : ℕ) (A : Raw.Op p (Index B)) (ha : IsNuclear A)
    (hn : 1 ≤ n) : nuclearTrace (A^n) = nuclearTrace (S.through S t A ^ n) := by
  have he (k : ℕ) : S.through S t A ^ k = S.through S t (A^k) := by
    induction k with
    | zero => rw [pow_zero,pow_zero,through,mul_one,Change.uf]
    | succ k ih => rw [pow_succ,pow_succ,ih]; exact (through_comp S S S t A (A^k)).symm
  rw [he,through]
  have hh : IsNuclear ((S.change t).u * (A ^ n)) := (ha.pow hn).comp_left _
  have h' := (nuclearTrace_comp_comm hh (S.change t).f).symm
  change nuclearTrace ((S.change t).f * ((S.change t).u * A ^ n)) = _ at h'
  rw [← mul_assoc,Change.fu,one_mul] at h'
  exact h'

def raw (hp : 2 ≤ p) (S : Stage p B) (n : ℕ) (π : Perm (Option B)) (t : ℕ)
    (z : Option B → Fin (p^n)) :=
  Raw.Canonical.cycle π S.coeff t (Word.digit p z) n

variable (hp : 2 ≤ p) (S D : Stage p B)

def act (n : ℕ) (π : Perm (Option B)) (t : ℕ) (z : Option B → Fin (p^n)) :=
  S.through D t (S.vertical.reduce D.vertical S.chart D.chart t (S.raw hp n π t z))

variable {S D} {I : Finset (Option B)} {z : Option B → Fin (p^n)}

lemma act_live (n : ℕ) (π : Perm (Option B)) (t : ℕ) (z : Option B → Fin (p^n))
    (x : Float.quotient p B) : Cut.Live (usable t) (act hp S D n π t z x) :=
  (D.change t).live_u (D.vertical.projected D.chart t _)

lemma reduced_nuclear (h : Move S D n π) (hn : 0 < n) (t : ℕ) (z : Option B → Fin (p^n)) :
    IsNuclear (S.vertical.reduce D.vertical S.chart D.chart t (S.raw hp n π t z)) :=
  (((Raw.Canonical.cycle_active' h.1 (Word.digit p z) t hn).nuclear ∅).comp_right _).comp_left _

lemma act_nuclear (h : Move S D n π) (hn : 0 < n) (t : ℕ) (z : Option B → Fin (p^n)) :
    IsNuclear (act hp S D n π t z) :=
  ((reduced_nuclear hp h hn t z).comp_left _).comp_right _

theorem act_cost (h : Move S D n π) (hn : 0 < n) (t : ℕ) (z : Option B → Fin (p^n)) :
    Travel (Raw.Canonical.rate p) indexWeight (act hp S D n π t z) := by
  refine ((D.change t).tu.travel (S.vertical.reduce_travel D.vertical S.chart D.chart
    (Raw.Canonical.cycle_active' h.1 _ _ hn) ?_)).pre (Raw.Canonical.rate_pos p).le _
    (S.change t).tf.norm

  cases n with
  | zero => omega
  | succ n =>
    intro x y
    let f := Word.digit p z
    change ‖Raw.Canonical.cycle π S.coeff t f (n+1) ∅ (Raw.basis p x) y‖ ≤ _
    rw [Raw.Canonical.cycle,ContinuousLinearMap.comp_apply,Raw.close_val,Raw.Canonical.walk_succ,
      ContinuousLinearMap.comp_apply]
    have hn' : ‖Raw.Canonical.walk S.coeff t f n ∅‖ ≤ 1 :=
      Word.norm_compose_le _ (fun i => Raw.Canonical.norm_operator (Raw.evolve S.coeff i) t ∅ (f i)) _
    have hx : ‖Raw.Canonical.walk S.coeff t f n ∅ (Raw.basis p x)‖ ≤ 1 := by
      apply le_trans ((Raw.Canonical.walk S.coeff t f n ∅).le_opNorm _)
      rw [show ‖Raw.basis p x‖ = 1 from basis_norm (p:=p) x,mul_one]
      exact hn'
    refine (Raw.Canonical.op_bounds _ _ _ _ _ _).trans
      ((mul_le_of_le_one_right (Raw.Canonical.bound_nonneg _ _ _ _) hx).trans ?_)
    rw [Raw.Canonical.bound]
    split
    · exact le_rfl
    exact pow_nonneg (Raw.Canonical.rate_pos p).le _

lemma raw_branch (h : Move S D n π) (hz : Word.Layer (p^n) I (Grid.digits z)) :
    Raw.Canonical.Branch S.coeff D.coeff I.card π (p^n) (Grid.digits z) (raw hp S n π I.card z) :=
  Raw.Canonical.cycle_digits h.1 hz

theorem act_var (hb : 1 ≤ Fintype.card B) (h : Move S D n π) (hz : Word.Layer (p^n) I (Grid.digits z))
    (j : Option B) (x : Float.quotient p B) (hx : Cut.Live (usable I.card) x) :
    act hp S D n π I.card z (Rank.Tate.extend (column S.frame.a 1 j) x) =
      ((p^n:ℕ):ℂ_[p]) • Rank.Tate.extend (column D.frame.a 1 (π j)) (act hp S D n π I.card z x) +
        (Grid.digits z j:ℂ_[p]) • act hp S D n π I.card z x :=
  by
    have ht : I.card ≤ Fintype.card B+1 := by simpa using card_le_univ I
    have hh := raw_branch hp h hz
    have hv := (D.change I.card).reverse hb ht (π j)
      (D.vertical.projected D.chart I.card (S.raw hp n π I.card z ∅
        (S.vertical.lift S.chart I.card ((S.change I.card).f x))))
    change S.through D I.card _ (S.baseCol j x) =
      _ • D.baseCol (π j) (S.through D I.card _ x) + _ • S.through D I.card _ x
    rw [through_apply,through_apply,(S.change I.card).col hb ht _ x hx,
      S.vertical.reduce_column D.vertical S.chart D.chart hh,map_add,map_smul,map_smul,
      Raw.Canonical.Switch.reduce_val,hv]

theorem act_add (h : Move S D n π) (h' : Move D H m τ)
    (hz : Word.Layer (p^n) I (Grid.digits z)) {d : Option B → Fin (p^m)}
    (hd : Word.Layer (p^m) (Digits.send π I) (Grid.digits d)) :
    act hp S H (n+m) (τ*π) I.card (Digits.append p π z d) =
      (act hp D H m τ I.card d).comp (act hp S D n π I.card z) := by
  have hd' := raw_branch hp h' hd
  rw [Digits.send_card] at hd'
  rw [act,raw,Raw.Canonical.cycle_add h.1]
  refine (congrArg (S.through H I.card) (S.vertical.reduce_comp D.vertical S.chart D.chart H.vertical H.chart (raw_branch hp h hz) hd')).trans ?_
  exact through_comp S D H _ _ _

def turn (S D : Stage p B) (π : Perm (Option B)) (t : ℕ) (a : Option B → ℕ) :=
  S.through D t (S.vertical.turn D.vertical S.chart D.chart π t a)

lemma one_as_turn (t : ℕ) (z : Option B → Fin (p^1)) :
    act hp S D 1 π t z = S.turn D π t (Grid.digits z) := by
  have he : Word.digit p z 0 = Grid.digits z := by
    funext j
    have hi : (z j).val < p := (z j).isLt.trans_eq (pow_one _)
    rw [Word.digit,pow_zero,Nat.div_one,Nat.mod_eq_of_lt hi]
    rfl
  have hc : Raw.evolve S.coeff 0 = S.coeff := by funext i j; simp [Raw.evolve]
  unfold act raw Raw.Canonical.cycle Raw.Canonical.walk
  simp only [Word.compose,he,hc]
  rfl

variable {A : Type} [Fintype A] [DecidableEq A] (σ : Perm A)

def loop (S D : Stage p B) (n : ℕ) (π : Perm (Option B)) (t : ℕ) (z : Option B → Fin (p^n)) :=
  ∏ c : Cycles σ, nuclearTrace (act hp S D n π t z ^ Fintype.card (Rows σ c))

lemma loop_rows [NeZero n] (h : Move S S n π) (hz : Word.Layer (p^n) I (Grid.digits z)) :
    (∑ M : Cycles σ → Finset B, (∏ c, (-1:ℂ_[p]) ^ (M c).card) *
      ∑' x : A → Raw.Index B (Option B), ∏ i,
        matrixEntry (Word.rowOp π S.coeff I (M (cycleId σ i)) z hp) (x (σ i)) (x i)) =
      loop hp σ S S n π I.card z := by
  have hu := raw_branch hp h hz
  have ha := Raw.Canonical.cycle_active' h.1 (Word.digit p z) I.card (NeZero.pos n)
  refine (Loops.signed_traces σ (raw hp S n π I.card z) ha.nuclear hu.norm).trans ?_
  apply prod_congr rfl
  intro v _
  have hk := Fintype.card_pos_iff.mpr (cycle_nonempty σ v)
  exact (S.vertical.trace S.chart hu ha hk).trans
    (through_trace S _ _ (reduced_nuclear hp h (NeZero.pos n) _ _) hk)

theorem independent [NeZero n] [Nonempty A] (h : Move S S n π) :
    Grid.independent σ π n (fun _ => S.coeff) S.β =
      ∑ z : Option B → Fin (p^n), ∑ I : Fiber.ColumnLayer π (p^n) (Grid.digits z),
        Fiber.columnWeight π S.scalar I * loop hp σ S S n π I.val.card z := by
  rw [Word.independent_cycles σ π S.coeff S.β n hp]
  refine sum_congr rfl fun z _ => sum_congr rfl fun I _ => ?_
  exact congrArg (fun x => Fiber.columnWeight π S.scalar I * x) (loop_rows hp σ h I.property.2)


def adjustedLine (S : Stage p B) (t : ℕ) (j : Option (Option B)) :=
  (S.change t).u * S.vertical.line S.chart t j * (S.change (t+1)).f

lemma adjusted_apply (S : Stage p B) (t : ℕ) (j : Option (Option B)) (x : Float.quotient p B) :
    S.adjustedLine t j x =
    (S.change t).u (S.vertical.line S.chart t j ((S.change (t+1)).f x)) := rfl

lemma adjusted_tilt (S : Stage p B) (t : ℕ) (j : Option (Option B)) :
    Tilt indexWeight indexWeight 0 (S.adjustedLine t j) :=
  ((S.change t).tu.mul (S.vertical.line_tilt S.chart t j)).mul (S.change (t+1)).tf

lemma adjusted_live (S : Stage p B) (t : ℕ) (j : Option (Option B)) (x : Float.quotient p B) :
    Cut.Live (usable t) (S.adjustedLine t j x) :=
  (S.change t).live_u (S.vertical.line_live S.chart t j _)

lemma adjusted_comm (S : Stage p B) (t : ℕ) (j k : Option (Option B)) (x : Float.quotient p B) :
    S.adjustedLine t j (S.adjustedLine (t+1) k x) =
    S.adjustedLine t k (S.adjustedLine (t+1) j x) := by
  simp only [adjusted_apply,Change.fu_apply]
  rw [S.vertical.line_comm S.chart t j k]

lemma adjusted_var (S : Stage p B) (hb : 1 ≤ Fintype.card B) (ht : t+1 ≤ Fintype.card B+1)
    (j : Option (Option B)) (k : Option B) (x : Float.quotient p B)
    (hx : Cut.Live (usable (t+1)) x) :
    S.adjustedLine t j (S.baseCol k x) =
    S.baseCol k (S.adjustedLine t j x) + Raw.shiftBy p j k • S.adjustedLine t j x := by
  rw [adjusted_apply,adjusted_apply,(S.change (t+1)).col hb ht k x hx,
    S.vertical.line_var S.chart,map_add,map_smul,(S.change t).reverse hb (by omega) k
      (S.vertical.line_live S.chart _ _ _)]

lemma adjusted_near (S : Stage p B) (j : Option (Option B)) {x : Float.quotient p B}
    (hx : Cut.Live (usable (t+1)) x) (hn : ‖x‖ ≤ 1) :
    ‖S.adjustedLine t j x - S.line j x‖ ≤ Raw.Canonical.rate p := by
  let L := S.vertical.line S.chart t j
  have hl := (S.vertical.line_tilt S.chart t j).norm
  have he : Near (S.adjustedLine t j) L := by
    have hn' := (Near.refl L).comp (S.change (t+1)).small hl (S.change (t+1)).tf.norm
    have hc := (S.change t).small_u.comp hn' ContinuousLinearMap.norm_id_le
      ((S.vertical.line_tilt S.chart t j).after (S.change (t+1)).tf).norm
    have e : (1:Raw.Op p (Index B)).comp (L.comp (1:Raw.Op p (Index B))) = L := by ext1; rfl
    rw [e] at hc
    exact hc
  rw [← sub_add_sub_cancel _ (L x)]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (he.apply hn)
    (S.vertical.line_apply_near S.chart j hx hn))

variable {a : Option B → ℕ}

theorem turn_no_carry (h : Move S D 1 π) (ha : ∀ j, a j < p)
    (ht : Raw.permits p t a) (j : Option B) (hj : a j + 1 < p) (x : Float.quotient p B) :
    S.turn D π t (Raw.up a j) (S.adjustedLine t (some j) x) =
      S.turn D π t a (S.adjustedLine t none x) := by
  simp only [turn,through_apply,adjusted_apply,Change.fu_apply]
  rw [S.vertical.turn_no_carry D.vertical S.chart D.chart h.tick ha ht j hj]

theorem turn_carry_zero (h : Move S D 1 π) (ha : ∀ j, a j < p)
    (ht : Raw.permits p (t+1) a) (x : Float.quotient p B) :
    S.turn D π t a (S.adjustedLine t none x) =
      D.adjustedLine t none (S.turn D π (t+1) a x) := by
  simp only [turn,through_apply,adjusted_apply,Change.fu_apply]
  rw [S.vertical.turn_carry_zero D.vertical S.chart D.chart h.tick ha ht]

theorem turn_carry (h : Move S D 1 π) (ha : ∀ j, a j < p)
    (ht : Raw.permits p (t+1) a) (j : Option B) (hj : a j = p-1) (x : Float.quotient p B) :
    S.turn D π t (Raw.reset a j) (S.adjustedLine t (some j) x) =
      D.adjustedLine t (some (π j)) (S.turn D π (t+1) a x) := by
  simp only [turn,through_apply,adjusted_apply,Change.fu_apply]
  rw [S.vertical.turn_carry D.vertical S.chart D.chart h.tick ha ht j hj]

end Stage
end GpFruit
end

/- Seats -/
section
open Finset GammaDwork Equiv GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Stage
open Rank.Line Rank.Tate Rank.Lift Silent.Tate

variable {p t n : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]

def shelf (B : Type) [Fintype B] (t : ℕ) : Finset B :=
  (exists_subset_card_eq (s:=univ) (show min t (Fintype.card B) ≤ (univ : Finset B).card
    by rw [card_univ]; exact min_le_right _ _)).choose

lemma shelf_card (t : ℕ) (ht : t ≤ Fintype.card B) : (shelf B t).card = t :=
  (exists_subset_card_eq (s:=univ) (show min t (Fintype.card B) ≤ (univ : Finset B).card
    by rw [card_univ]; exact min_le_right _ _)).choose_spec.2.trans (min_eq_left ht)

def Seat (B : Type) [Fintype B] : ℕ → Type
  | 0 => Option B
  | t+1 => Generator (shelf B t) (t+1)

def Slot : ℕ → Type
  | 0 => Unit
  | _+1 => Empty

instance seat_fintype (t : ℕ) : Fintype (Seat B t) := by
  cases t <;> unfold Seat <;> infer_instance

instance slot_fintype (t : ℕ) : Fintype (Slot t) := by
  cases t <;> unfold Slot <;> infer_instance

def depth (B : Type) [Fintype B] : (t : ℕ) → Seat B t → ℕ
  | 0 => fun _ => 0
  | t+1 => generatorShift (shelf B t) (t+1)

variable (hb : 1 ≤ Fintype.card B)
variable (S D : Stage p B)

def panel (hb : 1 ≤ Fintype.card B) (S : Stage p B) (t : ℕ)
    (ht : t ≤ Fintype.card B+1) :
    Parametric p (Seat B t) (Slot t) (Option B) (Index B) := by
  cases t with
  | zero => exact zeroLayer S.frame.a S.nodes hb
  | succ t =>
    exact positive S.frame.a S.nodes (shelf B t) (t+1) hb ht (Nat.succ_pos _)
      (shelf_card _ (Nat.le_of_succ_le_succ ht))

variable {S D}
variable (ht : t ≤ Fintype.card B+1)

lemma panel_source :
    (panel hb S t ht).source = wordWeight (depth B t) := by
  cases t with
  | zero => funext x; change x.2.degree = 0 + x.2.degree; rw [zero_add]
  | succ => rfl

lemma panel_target : (panel hb S t ht).target = indexWeight := by cases t <;> rfl

lemma panel_valid : (panel hb S t ht).valid = usable t := by cases t <;> rfl

lemma panel_live (x : Float.quotient p B) :
    Rank.Lift.Live (panel hb S t ht) x ↔ Cut.Live (usable t) x := by cases t <;> rfl

lemma panel_col (j : Option B) :
    (panel hb S t ht).col j = Rank.Tate.extend (Rank.Line.column S.frame.a 1 j) := by cases t <;> rfl

abbrev Free (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] (t : ℕ) :=
  Coeffs p (Seat B t) (Option B)

abbrev Lifted (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] (t : ℕ) :=
  Operator p (Seat B t) (Option B)

def degrees (p : ℕ) [Fact p.Prime] (z : Option B → Fin (p^n)) (j : Option B) : ℂ_[p] :=
  (Grid.digits z j:ℂ_[p])

lemma degrees_bound (z : Option B → Fin (p^n)) (j : Option B) : ‖degrees p z j‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one _ _

lemma charge_le (p n : ℕ) [Fact p.Prime] [NeZero n] :
    ‖((p^n:ℕ) : ℂ_[p])‖ ≤ Raw.Canonical.rate p := by
  have h := IsUltrametricDist.norm_natCast_le_one ℂ_[p] p
  rw [Nat.cast_pow,norm_pow]
  exact (pow_le_pow_of_le_one (norm_nonneg _) h (NeZero.pos n)).trans
    (by rw [pow_one]; exact step_rate p)

variable (hp : 2 ≤ p) {π : Perm (Option B)}

def admissible (t : ℕ) (z : Option B → Fin (p^n)) : Prop :=
  ∃ I : Finset (Option B), I.card = t ∧ Word.Layer (p^n) I (Grid.digits z)

abbrev Board (hp : 2 ≤ p) (hb : 1 ≤ Fintype.card B) (S D : Stage p B) (π : Perm (Option B))
    (t : ℕ) (ht : t ≤ Fintype.card B+1) (z : Option B → Fin (p^n)) :=
  Lifting (panel hb S t ht) (panel hb D t ht) π ((p^n:ℕ):ℂ_[p]) (degrees p z)
    (Raw.Canonical.rate p) (act hp S D n π t z)

variable {z : Option B → Fin (p^n)}

theorem board_exists [NeZero n] (h : Move S D n π) (hz : admissible t z) :
    Nonempty (Board hp hb S D π t ht z) := by
  refine lift_live _ _ (Raw.Canonical.rate_pos p).le (Raw.Canonical.rate_lt_one p).le π (charge_le p n)
    (degrees_bound z) _ ?_ ?_ ?_
  · rw [panel_target]
    exact act_cost hp h (NeZero.pos n) _ _
  · intro x _
    exact (panel_live (S:=D) hb ht _).mpr (act_live _ _ _ _ _ _)
  intro j x hx
  rw [panel_col,panel_col]
  have hx' := (panel_live (S:=S) hb ht x).mp hx
  obtain ⟨I,rfl,hi⟩ := hz
  exact act_var hp hb h hi j x hx'

def board [NeZero n] (h : Move S D n π) (hz : admissible t z) : Board hp hb S D π t ht z :=
  Classical.choice (board_exists hb ht hp h hz)

lemma is_costed (V : Board hp hb S D π t ht z) :
    Travel (Raw.Canonical.rate p) (wordWeight (depth B t)) V.base := by
  rw [← panel_source (S:=D) hb ht]
  exact V.base_cost

lemma norm_base (V : Board hp hb S D π t ht z) : ‖V.base‖ ≤ 1 :=
  travel_norm V.base_cost (Raw.Canonical.rate_pos p).le (Raw.Canonical.rate_lt_one p).le

lemma norm_upper (V : Board hp hb S D π t ht z) : ‖V.upper‖ ≤ 1 :=
  travel_norm V.upper_cost (Raw.Canonical.rate_pos p).le (Raw.Canonical.rate_lt_one p).le

lemma on_return [NeZero n] (h : Move S S n π) (V : Board hp hb S S π t ht z)
    {k : ℕ} (hk : 1 ≤ k) :
    nuclearTrace (act hp S S n π t z ^ k) =
      nuclearTrace (V.base^k) - nuclearTrace (V.upper^k) :=
  (V.trace_on_rows (power_contract p n) (degrees_bound z)
    (act_nuclear hp h (NeZero.pos n) _ _)
    (fun x => (panel_live (S:=S) hb ht (act hp S S n π t z x)).mpr (act_live hp _ _ _ _ _)) hk).symm

variable {A : Type} [Fintype A] [DecidableEq A] (σ : Perm A)

theorem on_loops [NeZero n] (h : Move S S n π) (V : Board hp hb S S π t ht z) :
    loop hp σ S S n π t z =
      ∏ c : Silent.Cycles σ, (nuclearTrace (V.base^Fintype.card (Silent.Rows σ c)) -
        nuclearTrace (V.upper^Fintype.card (Silent.Rows σ c))) :=
  prod_congr rfl fun c _ => on_return hb ht hp h V (Fintype.card_pos_iff.mpr (Silent.cycle_nonempty σ c))

theorem positive_return [NeZero n] (h : Move S S n π)
    (ht' : t+1 ≤ Fintype.card B+1) (V : Board hp hb S S π (t+1) ht' z) :
    Grid.ratio σ π p n * loop hp σ S S n π (t+1) z =
      nuclearTrace (common σ π (power_contract p n).le (degrees_bound z) (fun _ => V.base)) := by
  have hz (k : ℕ) : nuclearTrace (V.upper^k) = 0 := by
    have he : V.upper^k = 0 := by
      apply ext_basis
      intro e
      exact Empty.elim e
    rw [he,nuclearTrace_zero]
  rw [on_loops hb ht' hp σ h V]
  simp only [hz,sub_zero]
  exact joint_trace σ π (fun _ => V.base) (fun _ => V.base_var)
    (fun _ => norm_base hb ht' hp V) (power_contract p n) (degrees_bound z)

theorem zero_return [NeZero n] (h : Move S S n π)
    (ht' : 0 ≤ Fintype.card B+1) (V : Board hp hb S S π 0 ht' z) :
    Grid.ratio σ π p n * loop hp σ S S n π 0 z =
      superTrace σ π (power_contract p n).le (degrees_bound z) V.base
        ((relation (none : Option B)).pad V.upper) := by
  rw [on_loops hb ht' hp σ h V]
  exact zero_ratio σ π none V.base_var V.upper_var
    (norm_base hb ht' hp V) (norm_upper hb ht' hp V) (degrees_bound z)

end GpFruit.Stage
end
end

/- FiberWedge -/
section
open Finset
noncomputable section
namespace GpFruit.Fiber.Koszul

abbrev Cube (B V : Type) := Finset B → V

variable {B R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

def coeff (B : Type) : Module.End R V →ₐ[R] Module.End R (Cube B V) where
  toFun f :=
    { toFun := fun x M => f (x M)
      map_add' := fun x y => funext fun M => map_add f (x M) (y M)
      map_smul' := fun c x => funext fun M => map_smul f c (x M) }
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

lemma coeff_apply (f : Module.End R V) (x : Cube B V) (M : Finset B) :
    coeff B f x M = f (x M) := rfl

section
variable {A : Type} [Ring A]

lemma square_sum (s : Finset B) (f : B → A) (sq : ∀ i, f i * f i = 0)
    (anti : ∀ i j, i ≠ j → f i * f j + f j * f i = 0) :
    (∑ i ∈ s, f i) * (∑ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ha : f i * (∑ j ∈ s, f j) + (∑ j ∈ s, f j) * f i = 0 := by
      rw [mul_sum,sum_mul,← sum_add_distrib]
      exact sum_eq_zero fun j hj => anti i j (by rintro rfl; exact hi hj)
    rw [sum_insert hi,add_mul,mul_add,mul_add,sq,ih,zero_add,add_zero,ha]

end

variable [LinearOrder B]

def parity (R : Type) [CommRing R] (i : B) (M : Finset B) : R :=
  (-1 : R) ^ (M.filter fun j => j < i).card

lemma parity_square (i : B) (M : Finset B) : parity R i M * parity R i M = 1 := by
  rw [parity,← mul_pow,neg_mul_neg,one_mul,one_pow]

lemma parity_insert (i j : B) {M : Finset B} (hj : j ∉ M) :
    parity R i (insert j M) = (if j < i then -1 else 1 : R) * parity R i M := by
  rw [parity,parity,filter_insert]
  split
  · rw [card_insert_of_notMem (fun h => hj (mem_filter.mp h).1),pow_succ']
  · rw [one_mul]

lemma parity_erase (i j : B) {M : Finset B} (hj : j ∈ M) :
    parity R i M = (if j < i then -1 else 1 : R) * parity R i (M.erase j) := by
  simpa only [insert_erase hj] using parity_insert (R := R) i j (notMem_erase j M)

variable (R V)

def cut (i : B) : Module.End R (Cube B V) where
  toFun x M := if i ∈ M then 0 else parity R i M • x (insert i M)
  map_add' x y := by funext M; by_cases h : i ∈ M <;> simp [h,smul_add]
  map_smul' c x := by funext M; by_cases h : i ∈ M <;> simp [h,smul_comm (parity R i M) c]

def put (i : B) : Module.End R (Cube B V) where
  toFun x M := if i ∈ M then parity R i M • x (M.erase i) else 0
  map_add' x y := by funext M; by_cases h : i ∈ M <;> simp [h,smul_add]
  map_smul' c x := by funext M; by_cases h : i ∈ M <;> simp [h,smul_comm (parity R i M) c]

variable {R V}

lemma cut_apply (i : B) (x : Cube B V) (M : Finset B) :
    cut R V i x M = if i ∈ M then 0 else parity R i M • x (insert i M) := rfl

lemma put_apply (i : B) (x : Cube B V) (M : Finset B) :
    put R V i x M = if i ∈ M then parity R i M • x (M.erase i) else 0 := rfl

lemma coeff_cut (f : Module.End R V) (i : B) :
    coeff B f * cut R V i = cut R V i * coeff B f := by
  apply LinearMap.ext
  intro x
  funext M
  simp only [mul_apply_eq_comp,cut_apply,coeff_apply]
  split <;> simp

lemma coeff_put (f : Module.End R V) (i : B) :
    coeff B f * put R V i = put R V i * coeff B f := by
  apply LinearMap.ext
  intro x
  funext M
  simp only [mul_apply_eq_comp,put_apply,coeff_apply]
  split <;> simp

variable (R V)

lemma cut_square (i : B) : cut R V i * cut R V i = 0 := by
  apply LinearMap.ext
  intro x
  funext M
  simp [mul_apply_eq_comp,cut_apply]

lemma cut_cut (i j : B) (hne : i ≠ j) :
    cut R V i * cut R V j + cut R V j * cut R V i = 0 := by
  apply LinearMap.ext
  intro x
  funext M
  simp only [LinearMap.add_apply,Pi.add_apply,mul_apply_eq_comp,cut_apply,
    LinearMap.zero_apply,Pi.zero_apply]
  by_cases hi : i ∈ M
  · simp [hi]
  by_cases hj : j ∈ M
  · simp [hj]
  simp only [mem_insert,hne,hne.symm,hi,hj,
    or_self,ite_false,insert_comm j i,smul_smul,← add_smul]
  rw [parity_insert j i hi,parity_insert i j hj]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [ite_eq_left h,ite_eq_right (not_lt_of_ge h.le)]
    ring_nf
    exact zero_smul _ _
  · rw [ite_eq_left h,ite_eq_right (not_lt_of_ge h.le)]
    ring_nf
    exact zero_smul _ _

lemma cut_put_same (i : B) :
    cut R V i * put R V i + put R V i * cut R V i = 1 := by
  apply LinearMap.ext
  intro x
  funext M
  simp only [LinearMap.add_apply,Pi.add_apply,mul_apply_eq_comp,cut_apply,put_apply,
    one_apply_eq_self]
  by_cases hi : i ∈ M
  · have h : parity R i M = parity R i (M.erase i) := by
      simpa using parity_erase (R := R) i i hi
    simp [hi,insert_erase hi,h,smul_smul,parity_square]
  · simp [hi,erase_insert hi,parity_insert i i hi,smul_smul,parity_square]

lemma cut_put_ne (i j : B) (hne : i ≠ j) :
    cut R V i * put R V j + put R V j * cut R V i = 0 := by
  apply LinearMap.ext
  intro x
  funext M
  simp only [LinearMap.add_apply,Pi.add_apply,mul_apply_eq_comp,cut_apply,put_apply,
    LinearMap.zero_apply,Pi.zero_apply]
  by_cases hi : i ∈ M
  · simp [hi,hne]
  by_cases hj : j ∈ M
  · simp only [hi,hj,mem_insert,mem_erase,hne.symm,and_false,
      or_true,ite_true,ite_false,erase_insert_of_ne hne,smul_smul,← add_smul]
    rw [parity_insert j i hi,parity_erase i j hj]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [ite_eq_left h,ite_eq_right (not_lt_of_ge h.le)]
      ring_nf
      exact zero_smul _ _
    · rw [ite_eq_left h,ite_eq_right (not_lt_of_ge h.le)]
      ring_nf
      exact zero_smul _ _
  · simp [hj,hne.symm]

variable [Fintype B]

def lower (a : B → R) := ∑ i, a i • cut R V i
def raise (a : B → R) := ∑ i, a i • put R V i

variable {R V}

lemma coeff_lower (f : Module.End R V) (a : B → R) :
    coeff B f * lower R V a = lower R V a * coeff B f := by
  simp only [lower,mul_sum,sum_mul,mul_smul_comm,smul_mul_assoc,coeff_cut]

lemma coeff_raise (f : Module.End R V) (a : B → R) :
    coeff B f * raise R V a = raise R V a * coeff B f := by
  simp only [raise,mul_sum,sum_mul,mul_smul_comm,smul_mul_assoc,coeff_put]

variable (V)

lemma lower_square (a : B → R) : lower R V a * lower R V a = 0 := by
  refine square_sum univ (fun i => a i • cut R V i) ?_ ?_
  · intro i
    rw [smul_mul_assoc,mul_smul_comm,cut_square,smul_zero,smul_zero]
  · intro i j hij
    rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,
      smul_comm (a j) (a i),← smul_add,← smul_add,cut_cut R V i j hij,smul_zero,smul_zero]

lemma lower_add (a b : B → R) : lower R V (a+b) = lower R V a + lower R V b := by
  simp only [lower,Pi.add_apply,add_smul,sum_add_distrib]

lemma lower_lower (a b : B → R) :
    lower R V a * lower R V b + lower R V b * lower R V a = 0 := by
  have h := lower_square V (a+b)
  rwa [lower_add,add_mul,mul_add,mul_add,lower_square,lower_square,zero_add,add_zero] at h

lemma lower_raise (a b : B → R) :
    lower R V a * raise R V b + raise R V b * lower R V a = (∑ i, b i * a i) • 1 := by
  rw [lower,mul_sum,sum_mul,← sum_add_distrib,Finset.sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [raise,mul_sum,sum_mul,← sum_add_distrib,sum_eq_single i]
  · rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,
      smul_comm (a i) (b i),← smul_add,← smul_add,cut_put_same,mul_smul]
  · intro j _ hji
    rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,
      smul_comm (a i) (b j),← smul_add,← smul_add,cut_put_ne R V i j hji.symm,
      smul_zero,smul_zero]
  · exact fun h => (h (mem_univ _)).elim

lemma raise_empty (a : B → R) (x : Cube B V) : raise R V a x ∅ = 0 := by
  simp [raise,LinearMap.sum_apply,Finset.sum_apply,put_apply]

omit [Fintype B] in
lemma lower_ne {x : Cube B V} (h : ∀ i, cut R V i x = 0) {M : Finset B} (hm : M ≠ ∅) :
    x M = 0 := by
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hm
  have he := congrFun (h i) (M.erase i)
  rw [cut_apply,ite_eq_right (notMem_erase _ _),insert_erase hi,Pi.zero_apply] at he
  have ht := congrArg (fun v : V => parity R i (M.erase i) • v) he
  simpa only [smul_smul,parity_square,one_smul,smul_zero] using ht

end GpFruit.Fiber.Koszul
end
end

/- Oriented -/
section
open Finset Equiv GammaDwork
open scoped Classical
noncomputable section
namespace GpFruit.Digits

open Fiber.Koszul
open Silent.Tate (twist koszul_twist)

variable {J R : Type} [LinearOrder J] [CommRing R]
variable {π τ : Perm J} {i j : J} {I : Finset J}

lemma send_insert (π : Perm J) (i : J) (I : Finset J) :
    send π (insert i I) = insert (π i) (send π I) := map_insert _ _ _

lemma send_erase (π : Perm J) (i : J) (I : Finset J) :
    send π (I.erase i) = (send π I).erase (π i) := by
  ext j
  obtain ⟨k,rfl⟩ := π.surjective j
  rw [mem_send,mem_erase,mem_erase,mem_send,π.injective.ne_iff]

lemma send_one (I : Finset J) : send 1 I = I :=
  (send_fixed _ _).mpr fun _ => Iff.rfl

lemma parity_product (R : Type) [CommRing R] (i : J) (I : Finset J) :
    parity R i I = ∏ j ∈ I, if j < i then (-1:R) else 1 := by
  rw [← prod_filter,prod_const,parity]

def inversion (R : Type) [CommRing R] (π : Perm J) (i j : J) : R :=
  if i < j ∧ π j < π i then -1 else 1

lemma inversion_product (R : Type) [CommRing R] (π : Perm J) (h : i ≠ j) :
    inversion R π i j * inversion R π j i =
      (if j < i then -1 else 1) * (if π j < π i then -1 else 1) := by
  rcases lt_or_gt_of_ne h with h₁|h₁ <;>
    rcases lt_or_gt_of_ne (π.injective.ne h) with h₂|h₂ <;>
    simp [inversion,h₁,h₂,not_lt.mpr h₁.le,not_lt.mpr h₂.le]

lemma twist_insert (R : Type) [CommRing R] (π : Perm J) (h : i ∉ I) :
    twist R π (insert i I) =
      parity R i I * parity R (π i) (send π I) * twist R π I := by
  change (∏ l ∈ insert i I, ∏ j ∈ insert i I, inversion R π l j) =
      _ * _ * (∏ l ∈ I, ∏ j ∈ I, inversion R π l j)
  have he : inversion R π i i = 1 := by simp [inversion]
  rw [prod_insert h,prod_insert h,he,one_mul]
  simp only [prod_insert h]
  rw [prod_mul_distrib,← mul_assoc,parity_product,parity_product,send,prod_map]
  congr 1
  rw [← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  exact inversion_product R π (by rintro rfl; exact h hj)

theorem twist_face (π : Perm J) (h : i ∉ I) :
    twist R π (insert i I) * parity R (π i) (send π I) =
      parity R i I * twist R π I := by
  rw [twist_insert R π h,mul_right_comm,mul_assoc (parity R i I),parity_square,mul_one]

theorem twist_mul (R : Type) [CommRing R] (τ π : Perm J) (I : Finset J) :
    twist R (τ*π) I = twist R π I * twist R τ (send π I) := by
  induction I using Finset.induction_on with
  | empty => simp [twist,send]
  | @insert j I hj ih =>
    rw [twist_insert R _ hj,ih,twist_insert R π hj,send_insert,
      twist_insert R τ (mt (mem_send π I j).mp hj),send_mul,Perm.mul_apply]
    symm
    calc _ = (parity R (π j) (send π I) * parity R (π j) (send π I)) *
        (parity R j I * parity R (τ (π j)) (send τ (send π I)) *
          (twist R π I * twist R τ (send π I))) := by ac_rfl
         _ = _ := by rw [parity_square,one_mul]

lemma twist_one (R : Type) [CommRing R] (I : Finset J) : twist R 1 I = 1 := by
  refine prod_eq_one fun i _ => prod_eq_one fun j _ => if_neg ?_
  exact fun h => (not_lt.mpr h.1.le) h.2

lemma twist_unit (R : Type) [CommRing R] (π : Perm J) (I : Finset J) :
    twist R π I * twist R π I = 1 := by
  unfold twist
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  rw [← prod_mul_distrib]
  refine prod_eq_one fun j _ => ?_
  split <;> simp

variable [Fintype J]

def ink (β : J → R) (π : Perm J) (I : Finset J) (a : J → ℕ) : R :=
  twist R π I * (∏ j ∈ Iᶜ, β j ^ a j)

lemma weight {Q : ℕ} {a : J → ℕ} (β : J → R) (I : Fiber.ColumnLayer π Q a) :
    Fiber.columnWeight π β I = (-1:R)^I.val.card * ink β π I.val a := by
  have h := koszul_twist (R:=R) π ⟨I.val,I.property.1⟩
  rw [Fiber.columnWeight,ink,← mul_assoc]
  exact congrArg (fun z => (-1:R)^I.val.card * z * (∏ j ∈ I.valᶜ, β j ^ a j)) h

variable {p n m : ℕ} [Fact p.Prime]

lemma norm_twist (π : Perm J) (I : Finset J) : ‖twist ℂ_[p] π I‖ = 1 := by
  have h := congrArg norm (twist_unit ℂ_[p] π I)
  rw [norm_mul,norm_one] at h
  nlinarith [norm_nonneg (twist ℂ_[p] π I)]

lemma norm_ink {β : J → ℂ_[p]} (hβ : ∀ j, ‖β j‖ ≤ 1) (π : Perm J)
    (I : Finset J) (a : J → ℕ) : ‖ink β π I a‖ ≤ 1 := by
  rw [ink,norm_mul,norm_twist,one_mul,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hβ _)

theorem ink_append (β : J → ℂ_[p]) (ht : ∀ j, β (π j) = β j ^ p^n)
    (τ : Perm J) (I : Finset J) (a : J → Fin (p^n)) (d : J → Fin (p^m)) :
    ink β (τ*π) I (Grid.digits (append p π a d)) =
      ink β π I (Grid.digits a) * ink β τ (send π I) (Grid.digits d) := by
  rw [ink,ink,ink,twist_mul,Digits.beta π a d β ht]
  ac_rfl

end GpFruit.Digits
end

open Finset Equiv GammaDwork
open scoped Classical
noncomputable section
namespace GpFruit.Digits

open Fiber.Koszul
open Silent.Tate (twist koszul_twist)

variable {J M R : Type} [LinearOrder J] [CommRing R]
variable {π τ : Perm J} {i j : J} {I : Finset J} {q : ℕ}

abbrev Darts (q : ℕ) (I : Finset J) :=
  {a : J → Fin q // Word.Layer q I (Grid.digits a)}

def spin (q : ℕ) (i : J) : Perm (J → Fin q) :=
  Equiv.piCongrRight (β₁:=fun _ => Fin q) (β₂:=fun _ => Fin q)
    (fun j => if j=i then finRotate q else Equiv.refl _)

lemma spin_apply (q : ℕ) (i : J) (a : J → Fin q) (j : J) :
    spin q i a j = if j=i then finRotate q (a j) else a j := by
  unfold spin
  by_cases h : j=i <;> simp [h]

def next (hi : i ∉ I) (q : ℕ) : Perm (Darts q I) :=
  (spin q i).subtypePerm (p:=fun a => Word.Layer q I (Grid.digits a)) (by
    intro a
    have h (j) (hj : j ∈ I) : Grid.digits (spin q i a) j = Grid.digits a j := by
      rw [Grid.digits,Grid.digits,spin_apply,if_neg (by rintro rfl; exact hi hj)]
    exact ⟨fun H j hj => (h j hj).symm.trans (H j hj),
      fun H j hj => (h j hj).trans (H j hj)⟩)

lemma next_val (hi : i ∉ I) (a : Darts q I) (j : J) :
    (next hi q a).val j = if j=i then finRotate q (a.val j) else a.val j :=
  spin_apply q i a.val j

lemma next_up (hi : i ∉ I) (a : Darts q I) (h : Grid.digits a.val i + 1 < q) :
    Grid.digits (next hi q a).val = Raw.up (Grid.digits a.val) i := by
  funext j
  rw [Raw.up,Grid.digits,next_val]
  by_cases he : j=i
  · subst j
    simp only [ite_true]
    have he (x : Fin q) (hx : x.val + 1 < q) : (finRotate q x).val = x.val + 1 := by
      cases q with
      | zero => omega
      | succ n =>
        cases x with
        | mk k hk =>
          change k + 1 < n + 1 at hx
          rw [finRotate_of_lt (Nat.lt_of_succ_lt_succ hx)]
    exact he _ h
  rw [if_neg he,if_neg he,add_zero]
  rfl

lemma next_reset (hi : i ∉ I) (a : Darts q I) (h : Grid.digits a.val i = q-1) :
    Grid.digits (next hi q a).val = Raw.reset (Grid.digits a.val) i := by
  funext j
  rw [Raw.reset,Grid.digits,next_val]
  by_cases he : j=i
  · subst j
    simp only [ite_true]
    have he (x : Fin q) (hx : x.val = q - 1) : (finRotate q x).val = 0 := by
      cases q with
      | zero => omega
      | succ n =>
        have he : x = Fin.last n := Fin.ext (by simpa using hx)
        rw [he,finRotate_last]
        rfl
    exact he _ h
  rw [if_neg he,if_neg he]
  rfl

def forget (i : J) (I : Finset J) (a : Darts q (insert i I)) : Darts q I :=
  ⟨a.val,fun j hj => a.property j (mem_insert_of_mem hj)⟩

lemma forget_max (a : Darts q (insert i I)) :
    Grid.digits (forget i I a).val i = q-1 := a.property i (mem_insert_self _ _)

def atMax (q : ℕ) (i : J) (I : Finset J) :
    Darts q (insert i I) ≃ {a : Darts q I // Grid.digits a.val i = q-1} where
  toFun a := ⟨forget i I a,forget_max a⟩
  invFun a := ⟨a.val.val,by
    intro j hj
    rcases mem_insert.mp hj with rfl|h
    · exact a.property
    exact a.val.property j h⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype J]

lemma excl (hi : i ∉ I) : Iᶜ = insert i (insert i I)ᶜ := by
  ext j
  by_cases h : j=i <;> simp [h,hi]

lemma ink_separate (β : J → R) (π : Perm J) (hi : i ∉ I) (a : J → ℕ) :
    ink β π I a = β i ^ a i * twist R π I * ∏ j ∈ (insert i I)ᶜ, β j ^ a j := by
  rw [ink,excl hi,prod_insert (by simp)]
  ac_rfl

lemma ink_up (β : J → R) (π : Perm J) (hi : i ∉ I) (a : J → ℕ) :
    ink β π I (Raw.up a i) = ink β π I a * β i := by
  have he : (∏ j ∈ (insert i I)ᶜ, β j ^ Raw.up a i j) = ∏ j ∈ (insert i I)ᶜ, β j ^ a j := by
    apply prod_congr rfl
    intro j hj
    rw [Raw.up,if_neg (fun h => mem_compl.mp hj (mem_insert.mpr (Or.inl h))),add_zero]
  rw [ink_separate β π hi,ink_separate β π hi,he,Raw.up,if_pos rfl,pow_succ]
  ac_rfl

lemma ink_reset (β : J → R) (π : Perm J) (hi : i ∉ I) (a : J → ℕ) :
    parity R i I * ink β π I (Raw.reset a i) =
      parity R (π i) (send π I) * ink β π (insert i I) a := by
  have he : (∏ j ∈ (insert i I)ᶜ, β j ^ Raw.reset a i j) = ∏ j ∈ (insert i I)ᶜ, β j ^ a j := by
    apply prod_congr rfl
    intro j hj
    rw [Raw.reset,if_neg (fun h => mem_compl.mp hj (mem_insert.mpr (Or.inl h)))]
  rw [ink_separate β π hi,he,Raw.reset,if_pos rfl,pow_zero,one_mul,ink,← mul_assoc,
    ← twist_face π hi]
  ac_rfl

lemma ink_max (β : J → R) (π : Perm J) (hi : i ∉ I) {a : J → ℕ} (ha : a i = q-1)
    (hq : 0 < q) :
    parity R i I * (ink β π I a * β i) =
      parity R (π i) (send π I) * (ink β π (insert i I) a * β i ^ q) := by
  rw [← mul_assoc _ (ink _ _ (insert i I) a),← ink_reset _ _ hi,
    ink_separate β π hi,ink_separate β π hi]
  have he : (∏ j ∈ (insert i I)ᶜ, β j ^ Raw.reset a i j) = ∏ j ∈ (insert i I)ᶜ, β j ^ a j := by
    apply prod_congr rfl
    intro j hj
    rw [Raw.reset,if_neg (fun h => mem_compl.mp hj (mem_insert.mpr (Or.inl h)))]
  have hh := congrArg (β i ^ ·) (show a i + 1 = q by omega)
  rw [pow_succ] at hh
  rw [he,Raw.reset,if_pos rfl,pow_zero,one_mul,← hh]
  ac_rfl

variable [AddCommGroup M] [Module R M]

def blend (β : J → R) (π : Perm J) (I : Finset J) (F : Darts q I → M) : M :=
  ∑ a, ink β π I (Grid.digits a.val) • F a

theorem carry (β : J → R) (π : Perm J) (hi : i ∉ I) (F G : Darts q I → M)
    (U V : Darts q (insert i I) → M)
    (hn : ∀ a : Darts q I, Grid.digits a.val i + 1 < q → F (next hi q a) = G a)
    (hc : ∀ a, F (next hi q (forget i I a)) = U a)
    (hz : ∀ a, G (forget i I a) = V a) :
    parity R i I • blend β π I (fun a => F a - β i • G a) =
      parity R (π i) (send π I) • blend β π (insert i I) (fun a => U a - β i ^ q • V a) := by
  let H (a : Darts q I) := ink β π I (Grid.digits (next hi q a).val) • F (next hi q a) -
    ink β π I (Grid.digits a.val) • β i • G a
  have he : blend β π I (fun a => F a - β i • G a) = ∑ a, H a := by
    simp only [blend,H,smul_sub,Finset.sum_sub_distrib]
    rw [Equiv.sum_comp (next hi q) (fun a => ink β π I (Grid.digits a.val) • F a)]
  have hsmall (a : Darts q I) (h : Grid.digits a.val i ≠ q-1) : H a = 0 := by
    have ht : Grid.digits a.val i < q := (a.val i).isLt
    have hl : Grid.digits a.val i + 1 < q := by omega
    dsimp only [H]
    rw [next_up hi a hl,hn a hl,ink_up β π hi,smul_smul,sub_self]
  rw [he,← Finset.sum_filter_of_ne (p:=fun a : Darts q I => Grid.digits a.val i = q-1)
    (fun a _ h => Classical.byContradiction fun h' => h (hsmall a h')),
    Finset.sum_subtype _ (p:=fun a : Darts q I => Grid.digits a.val i = q-1) (fun _ => by simp) H,blend,Finset.smul_sum,Finset.smul_sum]
  symm
  refine Fintype.sum_equiv (atMax q i I) _ _ fun a => ?_
  change _ = parity R i I • H (forget i I a)
  have hq : 0 < q := Nat.zero_lt_of_lt (a.val i).isLt
  have hr : Grid.digits a.val i = q-1 := forget_max a
  dsimp only [H]
  rw [next_reset hi _ (forget_max a),hc,hz]
  simp only [forget,smul_sub,smul_smul,ink_reset β π hi,ink_max β π hi hr hq]

end GpFruit.Digits
end
end

/- Mix -/
section
open Finset GammaDwork Equiv
open scoped Classical
noncomputable section
namespace GpFruit.Digits

variable {J M R : Type} [LinearOrder J] {q : ℕ}
variable {p n m : ℕ} [Fact p.Prime]

def stack (p : ℕ) [Fact p.Prime] (π : Perm J) (I : Finset J)
    (x : Darts (p^n) I) (y : Darts (p^m) (send π I)) : Darts (p^(n+m)) I :=
  ⟨append p π x.val y.val,(layer_append π _ _).mpr ⟨x.property,y.property⟩⟩

def doubles (p n m : ℕ) [Fact p.Prime] (π : Perm J) (I : Finset J) :
    Darts (p^n) I × Darts (p^m) (send π I) ≃ Darts (p^(n+m)) I where
  toFun w := stack p π I w.1 w.2
  invFun z :=
    let w := (split p n m π).symm z.val
    have he : Word.Layer (p^(n+m)) I (Grid.digits (append p π w.1 w.2)) := by
      have h : append p π w.1 w.2 = z.val := (split p n m π).apply_symm_apply _
      rw [h]
      exact z.property
    (⟨w.1,((layer_append π _ _).mp he).1⟩,⟨w.2,((layer_append π _ _).mp he).2⟩)
  left_inv w := by
    have h := (split p n m π).symm_apply_apply (w.1.val,w.2.val)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  right_inv z := Subtype.ext ((split p n m π).apply_symm_apply z.val)

variable [Fintype J]

lemma ink_stack {β β' : J → ℂ_[p]} {π : Perm J} (ht : ∀ j, β' (π j) = β j ^ p^n)
    (τ : Perm J) (I : Finset J) (a : Darts (p^n) I) (d : Darts (p^m) (send π I)) :
    ink β (τ*π) I (Grid.digits (stack p π I a d).val) =
      ink β π I (Grid.digits a.val) * ink β' τ (send π I) (Grid.digits d.val) := by
  have he : (send π I)ᶜ = send π Iᶜ := by
    ext j
    obtain ⟨i,rfl⟩ := π.surjective j
    rw [mem_compl,mem_send,mem_send,mem_compl]
  rw [ink,ink,ink,twist_mul,he,show send π Iᶜ = Iᶜ.map π.toEmbedding from rfl,prod_map]
  have hh : (∏ j ∈ Iᶜ, β j ^ Grid.digits (stack p π I a d).val j) =
      (∏ j ∈ Iᶜ, β j ^ Grid.digits a.val j) *
      (∏ j ∈ Iᶜ, β' (π j) ^ Grid.digits d.val (π j)) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    change β j ^ ((a.val j).val + p^n * (d.val (π j)).val) =
      β j ^ (a.val j).val * β' (π j) ^ (d.val (π j)).val
    rw [ht,pow_add,pow_mul]
  rw [hh]
  simp only [Equiv.coe_toEmbedding]
  ac_rfl

theorem blend_product [Ring R]
    [Module ℂ_[p] R] [IsScalarTower ℂ_[p] R R] [SMulCommClass ℂ_[p] R R]
    {β β' : J → ℂ_[p]} {π : Perm J} (ht : ∀ j, β' (π j) = β j ^ p^n)
    (τ : Perm J) (I : Finset J)
    (F : Darts (p^n) I → R) (G : Darts (p^m) (send π I) → R)
    (H : Darts (p^(n+m)) I → R)
    (he : ∀ a d, H (stack p π I a d) = G d * F a) :
    blend β (τ*π) I H = blend β' τ (send π I) G * blend β π I F := by
  unfold blend
  rw [← Equiv.sum_comp (doubles p n m π I)
    (fun x => ink β (τ*π) I (Grid.digits x.val) • H x),Fintype.sum_prod_type,
    Finset.sum_comm,Finset.sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change ink β (τ*π) I (Grid.digits (stack p π I a d).val) • H (stack p π I a d) = _
  rw [ink_stack ht,he,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm]

theorem flip [AddCommMonoid M] (π : Perm J) (q : ℕ)
    (F : Finset J → (J → Fin q) → M) :
    (∑ z : J → Fin q, ∑ I : Fiber.ColumnLayer π q (Grid.digits z), F I.val z) =
      ∑ I ∈ univ.filter (fun I : Finset J => send π I = I),
        ∑ a : Darts q I, F I a.val := by
  have hu (z : J → Fin q) : (∑ I : Fiber.ColumnLayer π q (Grid.digits z), F I.val z) =
      ∑ I : Finset J, if send π I = I ∧ Word.Layer q I (Grid.digits z) then F I z else 0 := by
    rw [← sum_filter]
    symm
    apply sum_subtype _ (p := fun I => (∀ j, π j ∈ I ↔ j ∈ I) ∧
      ∀ j ∈ I, Grid.digits z j = q-1) _ (fun I => F I z)
    intro I
    simp only [mem_filter,mem_univ,true_and,send_fixed,Word.Layer]
  simp_rw [hu]
  rw [Finset.sum_comm,sum_filter]
  refine sum_congr rfl fun I _ => ?_
  by_cases hi : send π I = I
  · simp only [hi,true_and,ite_true]
    rw [← sum_filter]
    apply sum_subtype _ (p:=fun a => Word.Layer q I (Grid.digits a)) _ (F I)
    intro a
    simp
  simp [hi]

theorem change_order [CommRing R] (π : Perm J) (q : ℕ) (β : J → R)
    (F : Finset J → (J → Fin q) → R) :
    (∑ z : J → Fin q, ∑ I : Fiber.ColumnLayer π q (Grid.digits z),
      Fiber.columnWeight π β I * F I.val z) =
      ∑ I ∈ univ.filter (fun I : Finset J => send π I = I),
        (-1:R)^I.card * blend β π I (fun a : Darts q I => F I a.val) := by
  simp_rw [weight]
  rw [flip π q (fun I z => (-1:R)^I.card * ink β π I (Grid.digits z) * F I z)]
  refine sum_congr rfl fun I _ => ?_
  rw [blend,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by rw [smul_eq_mul,mul_assoc]

theorem by_degree [AddCommMonoid M] (π : Perm J) (F : Finset J → M) :
    (∑ I ∈ univ.filter (fun I : Finset J => send π I = I), F I) =
    ∑ t ∈ range (Fintype.card J + 1),
      ∑ I ∈ univ.filter (fun I : Finset J => I.card = t ∧ send π I = I), F I := by
  simp only [sum_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro I _
  rw [sum_eq_single I.card]
  · simp
  · intro n _ hn
    rw [if_neg (fun h => hn h.1.symm)]
  intro h
  exact (h (mem_range.mpr (Nat.lt_succ_of_le (card_le_univ I)))).elim

end GpFruit.Digits
end

open Finset GammaDwork Equiv
open scoped Classical
noncomputable section
namespace GpFruit.Stage
open Digits Silent

variable {p n : ℕ} [Fact p.Prime] [NeZero n] {B A : Type}
variable [Fintype B] [DecidableEq B] [LinearOrder (Option B)] [Fintype A] [DecidableEq A]
variable (hp : 2 ≤ p) (σ : Perm A)
variable {π : Perm (Option B)} {S : Stage p B}

def paired (S : Stage p B) (n : ℕ) (π : Perm (Option B)) (t : ℕ) (z : Option B → Fin (p^n)) :=
  Grid.ratio σ π p n * loop hp σ S S n π t z

theorem circle [Nonempty A] (h : Move S S n π) :
    Grid.circle σ π n (fun _ => S.coeff) S.β =
      ∑ t ∈ range (Fintype.card (Option B)+1),
        ∑ I ∈ univ.filter (fun I : Finset (Option B) => I.card=t ∧ send π I=I),
          (-1:ℂ_[p])^t * blend S.scalar π I
            (fun a : Darts (p^n) I => paired hp σ S n π t a.val) := by
  rw [Grid.circle,independent hp σ h]
  have he : Grid.ratio σ π p n *
      (∑ z, ∑ I : Fiber.ColumnLayer π (p^n) (Grid.digits z),
        Fiber.columnWeight π S.scalar I * loop hp σ S S n π I.val.card z) =
      ∑ z, ∑ I : Fiber.ColumnLayer π (p^n) (Grid.digits z),
        Fiber.columnWeight π S.scalar I * paired hp σ S n π I.val.card z := by
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun z _ => sum_congr rfl fun I _ => mul_left_comm _ _ _
  rw [he]
  have hc := change_order π (p^n) S.scalar (fun I => paired hp σ S n π I.card)
  refine Eq.trans ?_ (hc.trans ?_)
  · congr! 6 <;> first | rfl | exact Subsingleton.elim _ _
  rw [by_degree]
  apply sum_congr rfl
  intro t _
  refine sum_congr ?_ ?_
  · ext I
    simp
  intro I hI
  rw [(mem_filter.mp hI).2.1]
  all_goals congr! 5 <;> first | rfl | exact Subsingleton.elim _ _

end GpFruit.Stage
end
end
