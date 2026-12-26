import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Blocks2

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- C02.PP.First -/
noncomputable section FromC02PPFirst

section
noncomputable section
namespace Conjectures.Bsd.BookModel.PP

open Obj

open Layout Filter
open scoped Topology

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}
variable {E : Env X} [E.Laws]

variable {p : Mat S A} {i : Mat B S} {J : ℝ}

def score (P : Obj E A L) (J : ℝ) :=
  J * (w (E.rank J) P.val - mass A)

lemma score_mono (hJ : 0 < J) {P Q : Obj E A L} (h : P ≤ Q) :
    score P J ≤ score Q J :=
  mul_le_mul_of_nonneg_left (sub_le_sub
    ((Env.Laws.isRank hJ).w_mono (P.valid.finite hJ) (Q.valid.finite hJ) h) le_rfl) hJ.le

lemma score_move (hJ : 0 < J) (e : Iso A B) (r : L.Hom M) (P : Obj E A L) :
    score (move e r P) J = score P J := by
  have k := P.valid.finite hJ
  rw [score, score, move_val, (Env.Laws.isRank hJ).w_rel (k.iso e),
    (Env.Laws.isRank hJ).w_iso k, e.mass_eq]

lemma score_grade (hJ : 0 < J) (g : Grade p i) (P : Obj E S L) :
    score P J = score (proj g.proj P) J + score (ker g P) J := by
  rw [score, (Env.Laws.isRank hJ).w_grade (P.valid.finite hJ) g, g.mass_eq, add_sub_add_comm, mul_add]
  rfl

lemma score_sum (hJ : 0 < J) (b : Bal A B) (P : Obj E A L) (Q : Obj E B L) :
    score (sum b P Q) J = score P J + score Q J := by
  rw [score_grade hJ (.std b), proj_sum, ker_sum]

lemma score_atom (hJ : 0 < J) {x : X A L} (hx : E.Gen x) :
    score (atom hx) J = mass A * E.T x J := by
  rw [score, atom_val, (Env.Laws.isRank hJ).w_atom (hx.fair.rank hJ),
    E.real_rank, Env.T]
  ring

lemma score_proj_atom (hJ : 0 < J) (g : Proj p) {x : X S L} (hx : E.Gen x) :
    score (proj g (atom hx)) J = mass A * E.T (X.push p x) J := by
  rw [score, proj_val, atom_val, (Env.Laws.isRank hJ).w_proj (hx.fair.rank hJ) g,
    E.real_rank, Env.T]
  ring

lemma score_lift (hJ : 0 < J) (P : Obj E A L) (t) :
    score (lift P t) J = Real.exp (t / J) * score P J +
      mass A * (J * (Real.exp (t / J) - 1)) := by
  rw [score, lift_val, (Env.Laws.isRank hJ).w_lift (P.valid.finite hJ), score]
  ring

lemma spot_anti {P : Obj E A L} (s : Spot P) (hJ : 0 < J) {J' : ℝ} (h : J ≤ J') :
    score P J' ≤ score P J := by
  obtain ⟨_, _, g, x, hx, rfl⟩ := s
  rw [score_proj_atom (hJ.trans_le h), score_proj_atom hJ]
  exact mul_le_mul_of_nonneg_left
    (Env.Laws.anti (hx.fair.push g.bal _) hJ h) (mass_pos A).le

lemma score_lim_atom {x : X A L} (hx : E.Gen x) :
    Tendsto (score (atom hx)) atTop (𝓝 (mass A * E.v x)) := by
  refine ((Env.Laws.lim hx).const_mul (mass A)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with J hJ
  exact (score_atom hJ hx).symm

lemma le_proj_sum (b : Bal A B) (P : Obj E (A.sum B) L) :
    P ≤ sum b (proj (.std b) P) (proj (.std₂ b) P) := by
  rw [le_val, sum_val, proj_val, proj_val]
  exact fun _ _ _ h => ⟨Form.im_mem _ h, Form.im_mem _ h⟩

lemma spot_lower {P : Obj E A L} (s : Spot P) :
    ∃ c : ℝ, ∀ J, 1 ≤ J → c ≤ score P J := by
  obtain ⟨B, b, x, hx, rfl⟩ := s.std
  let Q := proj (.std₂ b) (atom hx)
  refine ⟨mass (A.sum B) * E.v x - score Q 1, fun J h => ?_⟩
  have hJ := zero_lt_one.trans_le h
  rw [sub_le_iff_le_add]
  calc
    _ ≤ score (atom hx) J := le_of_tendsto (score_lim_atom hx)
      ((eventually_ge_atTop J).mono (fun _ => spot_anti (spot_atom hx) hJ))
    _ ≤ _ := score_mono hJ (le_proj_sum b (atom hx))
    _ ≤ _ := by
      rw [score_sum hJ]
      exact add_le_add le_rfl (spot_anti (spot_proj ..) zero_lt_one h)

lemma score_lim_spot {P : Obj E A L} (s : Spot P) :
    ∃ c : ℝ, Tendsto (score P) atTop (𝓝 c) := by
  let f := fun J => score P (max 1 J)
  have hf : Antitone f := fun _ _ h =>
    spot_anti s (zero_lt_one.trans_le (le_max_left ..)) (max_le_max le_rfl h)
  have hb : BddBelow (Set.range f) := by
    obtain ⟨c,h⟩ := spot_lower s
    exact ⟨c, Set.forall_mem_range.mpr fun _ => h _ (le_max_left ..)⟩
  refine ⟨_, (tendsto_atTop_ciInf hf hb).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with J hJ
  exact congrArg (score P) (max_eq_right hJ)

lemma score_lim_exists (P : Obj E A L) : ∃ c : ℝ, Tendsto (score P) atTop (𝓝 c) := by
  obtain ⟨_, b, Y, s, rfl⟩ := P.restrict
  obtain ⟨_, h⟩ := score_lim_spot s
  obtain ⟨_, k⟩ := score_lim_spot (s.project (.std b))
  refine ⟨_, (h.sub k).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with J hJ
  rw [score_grade hJ (.std b) Y, add_sub_cancel_left]

def firstVal (E : Env X) : Value E :=
  fun A _ P => limUnder atTop (score P) / mass A

lemma score_lim (P : Obj E A L) :
    Tendsto (score P) atTop (𝓝 (mass A * firstVal E P)) := by
  obtain ⟨c,h⟩ := score_lim_exists P
  rw [firstVal, mul_div_cancel₀ _ (mass_ne _), h.limUnder_eq]
  exact h

lemma score_div_lim (P : Obj E A L) :
    Tendsto (fun J => score P J / mass A) atTop (𝓝 (firstVal E P)) := by
  simpa [mass_ne A] using (score_lim P).div_const (mass A)

lemma first_atom {x : X A L} (hx : E.Gen x) : firstVal E (atom hx) = E.v x :=
  mul_left_cancel₀ (mass_ne A) (tendsto_nhds_unique (score_lim _) (score_lim_atom hx))

lemma first_proj_atom (h : Proj p) {x : X S L} (hx : E.Gen x) :
    firstVal E (proj h (atom hx)) = E.v (X.push p x) := by
  have k : Tendsto (E.T (X.push p x)) atTop (𝓝 (firstVal E (proj h (atom hx)))) := by
    refine (score_div_lim _).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with J hJ
    simp [score_proj_atom hJ, mass_ne A]
  exact k.limUnder_eq.symm

lemma first_sup {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) :
    firstVal E (atom hx ⊔ atom hy) = E.v (x ⊔ y) := by
  rw [← sup_via_sum, sum_atom, first_proj_atom, X.push_sum]
  simp [X.push_id]

lemma first_δ {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) (t) :
    δ (firstVal E) (atom hx) ((atom hy).lift (-t)) = E.rawCall x y t := by
  rw [δ, lift_atom, first_sup, first_atom]; rfl

lemma score_div_ten {P : Obj E A L} {Q : Obj E B M} (s : Spot P) (t : Spot Q) (hJ : 0 < J) :
    score (ten P Q) J / mass (A.prod B) =
      score P J / mass A + score Q J / mass B +
        (score P J / mass A) * (score Q J / mass B) * J⁻¹ := by
  obtain ⟨_, p, g, x, hx, rfl⟩ := s
  obtain ⟨_, q, k, y, hy, rfl⟩ := t
  rw [ten_proj_atom, score_proj_atom hJ, score_proj_atom hJ, score_proj_atom hJ, X.push_ten]
  simp only [mul_div_cancel_left₀ _ (mass_ne _), Env.T,
    Env.Laws.prod (hx.fair.push g.bal p) (hy.fair.push k.bal q) hJ, ENNReal.toReal_mul]
  field_simp
  ring

lemma first_ten {P : Obj E A L} {Q : Obj E B M} (s : Spot P) (t : Spot Q) :
    firstVal E (ten P Q) = firstVal E P + firstVal E Q := by
  have h := ((score_div_lim P).add (score_div_lim Q)).add
    (((score_div_lim P).mul (score_div_lim Q)).mul tendsto_inv_atTop_zero)
  rw [mul_zero, add_zero] at h
  exact tendsto_nhds_unique (score_div_lim _)
    (h.congr' ((eventually_gt_atTop 0).mono (fun _ hJ => (score_div_ten s t hJ).symm)))

lemma first_grade (g : Grade p i) (P : Obj E S L) :
    mass S * firstVal E P =
      mass A * firstVal E (proj g.proj P) + mass B * firstVal E (ker g P) :=
  tendsto_nhds_unique (score_lim _) (((score_lim _).add (score_lim _)).congr'
    ((eventually_gt_atTop 0).mono (fun _ h => (score_grade h g P).symm)))

lemma first_grade_tail (g : Grade p i) (P : Obj E S L) {y : X C M} (hy : E.Gen y) :
    mass S * firstVal E (ten P (atom hy)) =
      mass A * firstVal E (ten (proj g.proj P) (atom hy)) +
      mass B * firstVal E (ten (ker g P) (atom hy)) := by
  rw [proj_ten_atom, ker_ten_atom]
  apply mul_left_cancel₀ (mass_ne C)
  simpa only [mass_prod, mul_assoc, mul_add, mul_left_comm (mass C)]
    using first_grade (g.prod_right C) (ten P (atom hy))

lemma first_tail (P : Obj E A L) {y : X B M} (hy : E.Gen y) :
    firstVal E (ten P (atom hy)) = firstVal E P + E.v y := by
  obtain ⟨C, b, Y, s, rfl⟩ := P.restrict
  have h := first_grade_tail (.std b) Y hy
  rw [first_ten s (spot_atom _), first_ten (s.project _) (spot_atom _), first_atom,
    mul_add, first_grade (.std b) Y, mass_sum, add_mul, add_add_add_comm, ← mul_add,
    ← mul_add] at h
  exact mul_left_cancel₀ (mass_ne A) (add_left_cancel h.symm)

private lemma exp_lim (t : ℝ) : Tendsto (fun J => Real.exp (t / J)) atTop (𝓝 1) := by
  simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp (tendsto_const_nhds.div_atTop
    (a := t) tendsto_id)

private lemma lift_lim (t : ℝ) :
    Tendsto (fun J => J * (Real.exp (t / J) - 1)) atTop (𝓝 t) := by
  have lim := (exp_lim t).const_mul t
  rw [mul_one] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with J hJ
    rw [mul_comm J, ← div_le_iff₀ hJ]
    exact le_sub_iff_add_le.mpr (Real.add_one_le_exp _)
  · filter_upwards [eventually_gt_atTop 0] with J hJ
    rw [mul_comm J, ← le_div_iff₀ hJ, mul_div_right_comm]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(t / J))) (Real.exp_pos (t / J)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    rw [add_mul, neg_mul, one_mul] at h
    linarith only [h]

lemma regular_first (E : Env X) [E.Laws] : Regular (firstVal E) where
  mono h := (mul_le_mul_iff_right₀ (mass_pos _)).mp
    (le_of_tendsto_of_tendsto (score_lim _) (score_lim _)
      ((eventually_gt_atTop 0).mono (fun _ hJ => score_mono hJ h)))
  move_eq e r P := by
    refine tendsto_nhds_unique (score_div_lim _) ((score_div_lim P).congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with J hJ
    rw [score_move hJ, e.mass_eq]
  lift_eq {A _} P t := by
    have h := ((exp_lim t).mul (score_lim P)).add ((lift_lim t).const_mul (mass A))
    rw [one_mul, ← mul_add] at h
    exact mul_left_cancel₀ (mass_ne A) (tendsto_nhds_unique (score_lim _)
      (h.congr' ((eventually_gt_atTop 0).mono fun _ hJ => (score_lift hJ P t).symm)))
  grade := first_grade
  zero A L := by
    refine tendsto_nhds_unique (score_div_lim _) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with J hJ
    rw [← origin, score_atom hJ, Env.T, Env.Laws.origin hJ]
    simp
  atom_eq := first_atom
  tail := first_tail

end Conjectures.Bsd.BookModel.PP

end
end
end FromC02PPFirst

/- C02.PP.FinalVal -/
noncomputable section FromC02PPFinalVal

section
noncomputable section
namespace Conjectures.Bsd.BookModel.PP

open Obj Set

open Layout Filter
open scoped Topology

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}
variable {E : Env X} [E.Laws]

def orbit (E : Env X) [E.Laws] : Set (Value E) :=
  {v | ∃ A L, ∃ P : Obj E A L, v = spin P (firstVal E)}

def Reach (v : Value E) := v ∈ closure (orbit E)

lemma reach_spin_first (P : Obj E A L) : Reach (spin P (firstVal E)) :=
  subset_closure (s := orbit E) ⟨_, _, P, rfl⟩

lemma reach_first (E : Env X) [E.Laws] : Reach (firstVal E) := by
  rw [← (regular_first E).spin_atom (Env.Laws.gen_o (Rows.unit ι) .empty)]
  exact reach_spin_first _

namespace Reach

variable {v : Value E}

lemma elim_closed (h : Reach v) {R : Value E → Prop} (hc : IsClosed {w | R w})
    (k : ∀ ⦃A L⦄ (P : Obj E A L), R (spin P (firstVal E))) :
    R v :=
  (closure_minimal (s := orbit E)
    (by rintro _ ⟨_,_,P,rfl⟩; exact k P) hc) h

lemma spin_reach (h : Reach v) (P : Obj E A L) : Reach (spin P v) := by
  refine h.elim_closed (R := fun w => Reach (spin P w))
    (isClosed_closure.preimage (continuous_spin P)) ?_
  intro _ _ Q
  rw [(regular_first E).spin_spin]
  exact reach_spin_first _

lemma regular (h : Reach v) : Regular v :=
  h.elim_closed closed_regular fun _ _ P => (regular_first E).regular_spin P

lemma spin_first_spot {P : Obj E A L} {Q : Obj E B M} (s : Spot P) (t : Spot Q) :
    spin P (firstVal E) Q = firstVal E Q := by
  rw [spin_apply, first_ten s t, add_sub_cancel_left]

lemma spot_le (h : Reach v) {Q : Obj E B M} (t : Spot Q) :
    v Q ≤ firstVal E Q := by
  refine h.elim_closed (R := fun w => w Q ≤ firstVal E Q)
    (isClosed_le (continuous_value Q) continuous_const) ?_
  intro A L P
  obtain ⟨_, b, Y, s, rfl⟩ := P.restrict
  have k := (regular_first E).spin_ge (.std b) Y t
  rw [spin_first_spot s t, spin_first_spot (s.project _) t, mass_sum, add_mul] at k
  exact (mul_le_mul_iff_right₀ (mass_pos A)).mp (le_of_add_le_add_left k)

lemma δ_atom (h : Reach v) {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) :
    δ v (atom hx) (atom hy) ≤ δ (firstVal E) (atom hx) (atom hy) := by
  rw [δ, δ, h.regular.atom_eq, first_atom]
  exact sub_le_sub (h.spot_le (spot_sup ..)) le_rfl

end Reach

lemma reach_bound_δ (P : Obj E A L) :
    ∃ K : ℝ, ∀ ⦃v : Value E⦄, Reach v →
      mass A * δ v 0 P ≤ K ∧ mass A * δ v P 0 ≤ K := by
  refine generate (fun A P => ∃ K : ℝ, ∀ ⦃v : Value E⦄, Reach v →
    mass A * δ v 0 P ≤ K ∧ mass A * δ v P 0 ≤ K) ?_ ?_ P
  · intro A x hx
    rw [← origin]
    exact ⟨_, fun _ h =>
      ⟨le_max_of_le_left (mul_le_mul_of_nonneg_left (h.δ_atom ..) (mass_pos A).le),
       le_max_of_le_right (mul_le_mul_of_nonneg_left (h.δ_atom ..) (mass_pos A).le)⟩⟩
  · rintro A B b P ⟨K,hK⟩
    constructor
    · refine ⟨K, fun _ h => ?_⟩
      rw [← proj_zero (.std b)]
      exact ⟨(h.regular.δ_proj ..).trans (hK h).1, (h.regular.δ_proj ..).trans (hK h).2⟩
    · refine ⟨K, fun _ h => ?_⟩
      rw [← ker_zero (.std b)]
      exact ⟨(h.regular.δ_ker ..).trans (hK h).1, (h.regular.δ_ker ..).trans (hK h).2⟩

lemma reach_bounded (P : Obj E A L) :
    ∃ K : ℝ, ∀ ⦃v : Value E⦄, Reach v → v P ∈ Icc (-K) K := by
  obtain ⟨K,hK⟩ := reach_bound_δ P
  refine ⟨K / mass A, fun v h => ?_⟩
  have r := h.regular
  constructor
  · rw [neg_le, ← zero_sub, ← r.zero A L]
    exact (r.le_δ ..).trans ((le_div_iff₀' (mass_pos A)).mpr (hK h).2)
  · rw [← sub_zero (v P), ← r.zero A L]
    exact (r.le_δ ..).trans ((le_div_iff₀' (mass_pos A)).mpr (hK h).1)

lemma reach_compact (E : Env X) [E.Laws] : IsCompact (closure (orbit E)) := by
  let K {A L} (P : Obj E A L) := (reach_bounded P).choose
  have h : IsCompact {v : Value E | ∀ A L (P : Obj E A L), v P ∈ Icc (-K P) (K P)} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ =>
      isCompact_pi_infinite fun _ => isCompact_Icc
  exact h.of_isClosed_subset isClosed_closure fun _ hv _ _ P =>
    (reach_bounded P).choose_spec hv

structure Face (S : Set (Value E)) : Prop where
  reach : ∀ ⦃v⦄, v ∈ S → Reach v
  closed : IsClosed S
  ne : S.Nonempty
  stable : ∀ ⦃A L⦄ (P : Obj E A L) ⦃v⦄, v ∈ S → spin P v ∈ S

lemma Face.compact {S : Set (Value E)} (h : Face S) : IsCompact S :=
  (reach_compact E).of_isClosed_subset h.closed h.reach

lemma face_all (E : Env X) [E.Laws] : Face (closure (orbit E)) where
  reach _ h := h
  closed := isClosed_closure
  ne := ⟨_, reach_first E⟩
  stable _ _ P _ h := Reach.spin_reach h P

lemma minimal_face (E : Env X) [E.Laws] : ∃ S : Set (Value E), Minimal Face S := by
  refine (zorn_superset_nonempty {S | Face S} ?_ _ (face_all E)).imp (fun _ h => h.2)
  intro c hc chain hne
  have : Nonempty c := hne.to_subtype
  let sets := fun i : c => i.1
  have good (i : c) : Face (sets i) := hc i.2
  have d : Directed (· ⊇ ·) sets := by
    intro i j
    rcases chain.total i.2 j.2 with h|h
    · exact ⟨i, Subset.rfl, h⟩
    · exact ⟨j, h, Subset.rfl⟩
  refine ⟨⋂ i, sets i, ?_, fun s hs => iInter_subset sets ⟨s,hs⟩⟩
  exact
    { reach := fun _ h => (good (Classical.arbitrary c)).reach (mem_iInter.mp h _)
      closed := isClosed_iInter fun i => (good i).closed
      ne := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed sets d
        (fun i => (good i).ne) (fun i => (good i).compact) (fun i => (good i).closed)
      stable := fun _ _ P _ h =>
        mem_iInter.mpr fun i => (good i).stable P (mem_iInter.mp h i) }

private lemma both_eq {a b x y m : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : m ≤ x) (hy : m ≤ y) (h : a * x + b * y ≤ (a + b) * m) :
    x = m ∧ y = m := by
  rw [add_mul] at h
  have hx' := mul_le_mul_of_nonneg_left hx ha.le
  have hy' := mul_le_mul_of_nonneg_left hy hb.le
  constructor
  · refine le_antisymm ((mul_le_mul_iff_right₀ ha).mp ?_) hx
    exact le_of_add_le_add_right ((add_le_add le_rfl hy').trans h)
  · refine le_antisymm ((mul_le_mul_iff_right₀ hb).mp ?_) hy
    exact le_of_add_le_add_left ((add_le_add hx' le_rfl).trans h)

lemma Face.spin_min {K : Set (Value E)} (h : Face K) {v : Value E} (hv : v ∈ K)
    {Q : Obj E B M} (s : Spot Q) (m : ∀ w ∈ K, v Q ≤ w Q) (P : Obj E A L) :
    spin P v Q = v Q := by
  have r := (h.reach hv).regular
  refine generate (fun _ P => spin P v Q = v Q) ?_ ?_ P
  · intro _ _ hx
    rw [r.spin_atom]
  · intro A B b P e
    refine both_eq (mass_pos A) (mass_pos B)
      (m _ (h.stable _ hv)) (m _ (h.stable _ hv)) ?_
    rw [← mass_sum, ← e]
    exact r.spin_ge (.std b) P s

lemma minimal_unique {K : Set (Value E)} (h : Minimal Face K) : K.Subsingleton := by
  intro v hv w hw
  have k := h.1
  refine (k.reach hv).regular.unique (k.reach hw).regular ?_
  intro A L P s
  obtain ⟨u,hu,m⟩ := k.compact.exists_isMinOn k.ne (continuous_value P).continuousOn
  let H := K ∩ {v | v P = u P}
  have f : Face H :=
    { reach := fun _ hv => k.reach hv.1
      closed := k.closed.inter (isClosed_eq (continuous_value P) continuous_const)
      ne := ⟨u, hu, rfl⟩
      stable := by
        rintro _ _ Q v ⟨hv,e : v P = u P⟩
        exact ⟨k.stable Q hv, (k.spin_min hv s
          (fun _ hw => e.trans_le (m hw)) Q).trans e⟩ }
  have incl : K ⊆ H := h.2 f inter_subset_left
  exact Eq.trans (incl hv).2 (Eq.symm (incl hw).2)

def Fixed (v : Value E) : Prop :=
  ∀ ⦃A L⦄ (P : Obj E A L), spin P v = v

lemma fixed_exists (E : Env X) [E.Laws] : ∃ v : Value E, Reach v ∧ Fixed v := by
  obtain ⟨K,h⟩ := minimal_face E
  obtain ⟨v,hv⟩ := h.1.ne
  exact ⟨v, h.1.reach hv, fun _ _ P => minimal_unique h (h.1.stable P hv) hv⟩

def finalVal (E : Env X) [E.Laws] : Value E := (fixed_exists E).choose

lemma reach_final (E : Env X) [E.Laws] : Reach (finalVal E) :=
  (fixed_exists E).choose_spec.1

lemma fixed_final (E : Env X) [E.Laws] : Fixed (finalVal E) :=
  (fixed_exists E).choose_spec.2

lemma regular_final (E : Env X) [E.Laws] : Regular (finalVal E) :=
  (reach_final E).regular

lemma final_ten (P : Obj E A L) (Q : Obj E B M) :
    finalVal E (ten P Q) = finalVal E P + finalVal E Q :=
  sub_eq_iff_eq_add'.mp (congrArg (fun v : Value E => v Q) (fixed_final E P))

lemma final_δ_ten (P : Obj E A L) (Q Q' : Obj E B M) :
    δ (finalVal E) (ten P Q) (ten P Q') = δ (finalVal E) Q Q' := by
  rw [← δ_spin, fixed_final E P]

namespace Obj

variable {p : Mat S A} {i : Mat B S} {q : Mat T C} {j : Mat D T}

lemma move_mono (e : Iso A B) (r : L.Hom M) :
    Monotone (move (E := E) e r) :=
  fun _ _ h => Form.rel_mono _ (Form.im_mono _ h)

lemma gate_mono (g : A.Gate B) (r : L.Hom M) :
    Monotone (gate (E := E) g r) := move_mono (.gate g) r

lemma swap_spot {P : Obj E A L} {Q : Obj E C M} (s : Spot P) (t : Spot Q) :
    gate (.swap A C) (.swap L M) (ten P Q) = ten Q P := by
  obtain ⟨S, _, _, x, _, rfl⟩ := s
  obtain ⟨T, _, _, y, _, rfl⟩ := t
  rw [ten_proj_atom, ten_proj_atom]
  refine ext ?_
  rw [gate_val, proj_val, ← Form.im_comp, Mat.swap_natural, Form.im_comp, Form.rel_im,
    proj_val, atom_val, ← Iso.gate_hom, Form.im_iso_atom, Form.rel_atom, Iso.gate_hom, X.swap]
  rfl

def bothCut (g : Grade p i) (h : Grade q j) (Y : Obj E (S.prod T) N) :
    Obj E (B.prod D) N :=
  ker (h.prod_left B) (ker (g.prod_right T) Y)

omit [E.Laws] in
lemma bothCut_val (g : Grade p i) (h : Grade q j) (Y : Obj E (S.prod T) N) :
    (bothCut g h Y).val = Form.pre ((Mat.prod i j)) Y.val := by
  simp [bothCut, ← Form.pre_comp]

lemma swap_bothCut (g : Grade p i) (h : Grade q j) (Y : Obj E (S.prod T) L) (r : L.Hom M) :
    gate (.swap B D) r (bothCut g h Y) = bothCut h g (gate (.swap S T) r Y) := by
  refine ext ?_
  simp only [gate_val, bothCut_val, ← Iso.gate_hom, Form.im_iso_eq_pre, Form.rel_pre,
    ← Form.pre_comp]
  congr 1
  exact (Mat.swap_natural j i).symm

lemma ten_le_both (g : Grade p i) (h : Grade q j) (P : Obj E S L) (Q : Obj E T M) :
    ten (ker g P) (ker h Q) ≤ bothCut g h (ten P Q) := by
  rw [ten_ker]
  exact ker_mono _ (ker_ten_le g P Q)

lemma ker_val_eq (g : Grade p i) {P Q : Obj E S L} (h : P ≤ Q)
    (e : finalVal E P = finalVal E Q) :
    finalVal E (ker g P) = finalVal E (ker g Q) := by
  have r := regular_final E
  apply le_antisymm (r.mono (ker_mono g h))
  apply (mul_le_mul_iff_right₀ (mass_pos B)).mp
  have k := r.grade g Q
  rw [← e, r.grade g P] at k
  exact le_of_add_le_add_left ((add_le_add
    (mul_le_mul_of_nonneg_left (r.mono (proj_mono g.proj h)) (mass_pos A).le)
    le_rfl).trans k.ge)

lemma ker_ten_eq_val (g : Grade p i) (P : Obj E S L) {Q : Obj E T M} (t : Spot Q) :
    finalVal E (ten (ker g P) Q) = finalVal E (ker (g.prod_right T) (ten P Q)) := by
  have r := regular_final E
  have k := r.grade_right g T (ten P Q)
  rw [← proj_ten_spot g.proj _ t, final_ten, final_ten, mul_add, r.grade g P,
    g.mass_eq, add_mul, add_add_add_comm, ← mul_add, ← mul_add, ← final_ten (ker g P)] at k
  exact mul_left_cancel₀ (mass_ne B) (add_left_cancel k)

lemma ten_both_eq_val (g : Grade p i) (h : Grade q j) (P : Obj E S L) {Q : Obj E T M}
    (t : Spot Q) :
    finalVal E (ten (ker g P) (ker h Q)) = finalVal E (bothCut g h (ten P Q)) := by
  rw [ten_ker]
  exact ker_val_eq _ (ker_ten_le g P Q) (ker_ten_eq_val g P t)

lemma swap_bound (P : Obj E A L) (Q : Obj E B M) :
    ∃ R, gate (.swap A B) (.swap L M) (ten P Q) ≤ R ∧ ten Q P ≤ R ∧
      finalVal E (ten Q P) = finalVal E R := by
  obtain ⟨_, b, Y, s, rfl⟩ := P.restrict
  obtain ⟨_, c, Z, t, rfl⟩ := Q.restrict
  refine ⟨_, ?_, ten_le_both .., ten_both_eq_val _ _ _ s⟩
  refine (gate_mono _ _ (ten_le_both ..)).trans ?_
  rw [swap_bothCut, swap_spot s t]

end Obj
end Conjectures.Bsd.BookModel.PP

end
end
end FromC02PPFinalVal

/- C02.PP.Defect -/
noncomputable section FromC02PPDefect

section
noncomputable section
namespace Conjectures.Bsd.BookModel.PP

open Layout Filter
open scoped Topology

variable {ι : Type 1} {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}

namespace Form

lemma gate_cancel (g : A.Gate B) (P : Form X B L) :
    im (.gate g) (im (.gate g.symm) P) = P := by
  rw [← im_comp, ← Iso.gate_hom, ← Iso.gate_inv g, Iso.hom_inv, im_id]

lemma rel_injective (r : L.Hom M) : Function.Injective (rel (X := X) (A := A) r) := by
  refine Function.LeftInverse.injective (g := rel r.symm) fun P => ?_
  rw [← rel_trans, r.trans_symm, rel_id]

lemma gate_injective (g : A.Gate B) :
    Function.Injective (im (X := X) (L := L) (.gate g)) :=
  Function.LeftInverse.injective (g := im (.gate g.symm)) (gate_cancel g.symm)

lemma suffix_fixed (g : (B.prod Z).Gate (B.prod Z)) (P : Form X A L)
    (Q : Form X B M) (R : Form X Z N)
    (h : im (.gate g) (ten Q R) = ten Q R) :
    im (.gate (onSuffix A g)) (ten (ten P Q) R) = ten (ten P Q) R := by
  apply gate_injective (.assoc A B Z)
  apply rel_injective (.assoc L M N)
  rw [onSuffix, Mat.gate_trans, im_comp, gate_cancel, Mat.gate_trans, im_comp, rel_im,
    ten_assoc, Mat.gate_prod, Mat.gate_refl, ← ten_im, h]

end Form

lemma Word.suffix {F : (B.prod Z).Gate (B.prod Z) → Prop} {h g k}
    (w : Word F h g k)
    (F' : ((A.prod B).prod Z).Gate ((A.prod B).prod Z) → Prop)
    (e : ∀ f, F f → F' (onSuffix A f)) :
    Word F' (onSuffix A h) (onSuffix A g) k := by
  induction w with
  | free hf => exact .free (e _ hf)
  | letter => exact .letter
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

variable [Nonempty ι]

open Form

def wg (r : Rank X) (P Q : Form X A L) := w r (P ⊔ Q) - w r P

def err (r : Rank X) (P Q : Form X A L) (t : ℝ) :=
  wg r P (Q.lift (-t)) + wg r Q (P.lift (-t))

lemma err_symm (r : Rank X) (P Q : Form X A L) (t) :
    err r P Q t = err r Q P t := add_comm ..

lemma err_self (r : Rank X) (P : Form X A L) : err r P P 0 = 0 := by
  simp [err, lift_zero, wg]

namespace IsRank

variable {J : ℝ} {r : Rank X} (hr : IsRank X J r)
variable {P Q R : Form X A L}
include hr

lemma wg_nonneg (hp : Valid (FiniteTopic r) P) (hq : Valid (FiniteTopic r) Q) :
    0 ≤ wg r P Q :=
  sub_nonneg.mpr (hr.w_mono hp (hp.sup hq hr.kit) le_sup_left)

lemma wg_triangle (hp : Valid (FiniteTopic r) P) (hq : Valid (FiniteTopic r) Q)
    (hk : Valid (FiniteTopic r) R) :
    wg r P R ≤ wg r P Q + wg r Q R := by
  have a := hp.sup hq hr.kit
  have b := hq.sup hk hr.kit
  have h := hr.w_mono (hp.sup hk hr.kit) (a.sup b hr.kit) (sup_le_sup le_sup_left le_sup_right)
  have k := hr.w_mono hq (a.inf b hr.kit) (le_inf le_sup_right le_sup_left)
  unfold wg
  linarith only [hr.w_modular a b, h, k]

lemma wg_gate (hp : Valid (FiniteTopic r) P) (hq : Valid (FiniteTopic r) Q)
    (g : A.Gate B) :
    wg r (im (.gate g) P) (im (.gate g) Q) = wg r P Q := by
  rw [wg, ← im_sup, ← Iso.gate_hom, hr.w_iso (hp.sup hq hr.kit), hr.w_iso hp, wg]

lemma wg_lift (hJ : 0 < J) (hp : Valid (FiniteTopic r) P) (hq : Valid (FiniteTopic r) Q)
    {t} (ht : 0 ≤ t) :
    wg r (P.lift (-t)) (Q.lift (-t)) ≤ wg r P Q := by
  rw [wg, ← lift_sup, hr.w_lift (hp.sup hq hr.kit), hr.w_lift hp, ← mul_sub]
  exact mul_le_of_le_one_left (hr.wg_nonneg hp hq)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hJ.le))

lemma wg_shift_triangle (hJ : 0 < J) (hp : Valid (FiniteTopic r) P)
    (hq : Valid (FiniteTopic r) Q) (hk : Valid (FiniteTopic r) R)
    {s} (hs : 0 ≤ s) (t) :
    wg r P (R.lift (-(s+t))) ≤ wg r P (Q.lift (-s)) + wg r Q (R.lift (-t)) := by
  refine (hr.wg_triangle hp (hq.lift hr.kit (-s)) (hk.lift hr.kit _)).trans
    (add_le_add le_rfl ?_)
  rw [neg_add_rev, ← lift_lift]
  exact hr.wg_lift hJ hq (hk.lift hr.kit _) hs

lemma err_triangle (hJ : 0 < J) (hp : Valid (FiniteTopic r) P)
    (hq : Valid (FiniteTopic r) Q) (hk : Valid (FiniteTopic r) R)
    {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    err r P R (s+t) ≤ err r P Q s + err r Q R t := by
  have a := hr.wg_shift_triangle hJ hp hq hk hs t
  have b := hr.wg_shift_triangle hJ hk hq hp ht s
  rw [add_comm t] at b
  unfold err
  refine (add_le_add a b).trans_eq ?_
  ac_rfl

lemma err_gate (hp : Valid (FiniteTopic r) P) (hq : Valid (FiniteTopic r) Q)
    (g : A.Gate B) (t) :
    err r (im (.gate g) P) (im (.gate g) Q) t = err r P Q t := by
  rw [err, lift_im, lift_im, hr.wg_gate hp (hq.lift hr.kit _),
    hr.wg_gate hq (hp.lift hr.kit _), err]

lemma err_word (hJ : 0 < J) (hp : Valid (FiniteTopic r) P)
    {h g : A.Gate A} {k}
    (w : Word (fun f => im (.gate f) P = P) h g k)
    {t : ℝ} (ht : 0 ≤ t) :
    err r P (im (.gate g) P) (k*t) ≤ k * err r P (im (.gate h) P) t := by
  induction w with
  | free e => rw [e, Nat.cast_zero, zero_mul, zero_mul, err_self]
  | letter => simp
  | @symm f _ _ ih =>
    rw [← hr.err_gate hp (hp.gate f.symm) f, gate_cancel, err_symm]
    exact ih
  | @trans f g k l _ _ ih ih' =>
    rw [Nat.cast_add, add_comm (k : ℝ), add_mul, add_mul, Mat.gate_trans, im_comp]
    refine (hr.err_triangle hJ hp (hp.gate g) ((hp.gate f).gate g)
      (mul_nonneg (Nat.cast_nonneg _) ht) (mul_nonneg (Nat.cast_nonneg _) ht)).trans ?_
    rw [hr.err_gate hp (hp.gate f)]
    exact add_le_add ih' ih

variable {r' : Rank X} (hr' : IsRank X J r') (z : X Z N)
variable (hz : ∀ ⦃A L⦄ (x : X A L), r' (X.ten x z) = r x)
include hr' hz

lemma boost_wg (hp : Valid (FiniteTopic r) P) (hq : Valid (FiniteTopic r) Q) :
    wg r' (ten P (atom z)) (ten Q (atom z)) = wg r P Q := by
  rw [wg, ← sup_ten_atom, (hr.boost (hp.sup hq hr.kit) hr' z hz).2, (hr.boost hp hr' z hz).2, wg]

lemma boost_err (hp : Valid (FiniteTopic r) P) (hq : Valid (FiniteTopic r) Q) (t) :
    err r' (ten P (atom z)) (ten Q (atom z)) t = err r P Q t := by
  rw [err, ← lift_ten, ← lift_ten, hr.boost_wg hr' z hz hp (hq.lift hr.kit _),
    hr.boost_wg hr' z hz hq (hp.lift hr.kit _), err]

lemma err_word_boost (hJ : 0 < J) (hp : Valid (FiniteTopic r) P)
    {h g : A.Gate A} {k}
    (w : Word (fun f => im (.gate f) (ten P (atom z)) = ten P (atom z))
      (h.prod (.refl _)) (g.prod (.refl _)) k)
    {t : ℝ} (ht : 0 ≤ t) :
    err r P (im (.gate g) P) (k*t) ≤ k * err r P (im (.gate h) P) t := by
  have d := hr'.err_word hJ (hr.boost hp hr' z hz).1 w ht
  rw [Mat.gate_prod, Mat.gate_prod, Mat.gate_refl, ← im_ten_atom, ← im_ten_atom,
    hr.boost_err hr' z hz hp (hp.gate g), hr.boost_err hr' z hz hp (hp.gate h)] at d
  exact d

end IsRank

variable {E : Env X} [E.Laws]

def fee (v : Value E) (P Q : Obj E A L) (t : ℝ) :=
  δ v P (Q.lift (-t)) + δ v Q (P.lift (-t))

lemma wg_lim (P Q : Obj E A L) :
    Tendsto (fun J => J * wg (E.rank J) P.val Q.val / mass A)
      atTop (𝓝 (δ (firstVal E) P Q)) := by
  refine ((score_div_lim (P ⊔ Q)).sub (score_div_lim P)).congr' ?_
  filter_upwards with J
  rw [← sub_div, score, score, ← mul_sub, sub_sub_sub_cancel_right, Obj.sup_val, wg]

lemma err_lim (P Q : Obj E A L) (t) :
    Tendsto (fun J => J * err (E.rank J) P.val Q.val t / mass A)
      atTop (𝓝 (fee (firstVal E) P Q t)) := by
  refine ((wg_lim P (Q.lift (-t))).add (wg_lim Q (P.lift (-t)))).congr' ?_
  filter_upwards with J
  rw [← add_div, ← mul_add, Obj.lift_val, Obj.lift_val, err]

lemma fee_first (P : Obj E A L) {z : X Z N} (hz : E.Boost z)
    {h g : A.Gate A} {k}
    (w : Word (fun f => im (.gate f) (ten P.val (atom z)) = ten P.val (atom z))
      (h.prod (.refl _)) (g.prod (.refl _)) k)
    {t : ℝ} (ht : 0 ≤ t) :
    fee (firstVal E) P (P.iso (.gate g)) (k*t) ≤ k * fee (firstVal E) P (P.iso (.gate h)) t := by
  refine le_of_tendsto_of_tendsto (err_lim ..) ((err_lim ..).const_mul (k : ℝ)) ?_
  filter_upwards [eventually_gt_atTop 0] with J hJ
  obtain ⟨r,hr,e⟩ := hz hJ
  have d := (Env.Laws.isRank hJ).err_word_boost hr z e hJ (P.valid.finite hJ) w ht
  rw [← mul_div_assoc, mul_left_comm (k : ℝ) J]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left d hJ.le) (mass_pos A).le

lemma continuous_fee (P Q : Obj E A L) (t) :
    Continuous (fun v : Value E => fee v P Q t) :=
  (continuous_δ ..).add (continuous_δ ..)

lemma fee_spin (v : Value E) (R : Obj E C M) (P Q : Obj E A L) (t) :
    fee (spin R v) P Q t = fee v (R.ten P) (R.ten Q) t := by
  rw [fee, δ_spin, δ_spin, Obj.ten_lift, Obj.ten_lift, fee]

lemma ten_iso_gate (R : Obj E C M) (g : A.Gate B) (P : Obj E A L) :
    R.ten (P.iso (.gate g)) = (R.ten P).iso (.gate ((Rows.Gate.refl C).prod g)) := by
  refine Obj.ext ?_
  simp [Iso.gate_hom, Mat.gate_prod, ten_im]

lemma Reach.fee_word {v : Value E} (hv : Reach v)
    (P : Obj E A L) {z : X Z N} (hz : E.Boost z)
    {h g : A.Gate A} {k}
    (w : Word (fun f => im (.gate f) (ten P.val (atom z)) = ten P.val (atom z))
      (h.prod (.refl _)) (g.prod (.refl _)) k)
    {t : ℝ} (ht : 0 ≤ t) :
    fee v P (P.iso (.gate g)) (k*t) ≤ k * fee v P (P.iso (.gate h)) t := by
  refine hv.elim_closed (R := fun v => fee v P (P.iso (.gate g)) (k*t) ≤
    k * fee v P (P.iso (.gate h)) t)
    (isClosed_le (continuous_fee ..) (continuous_const.mul (continuous_fee ..))) ?_
  intro C M R
  rw [fee_spin, fee_spin, ten_iso_gate, ten_iso_gate]
  refine fee_first _ hz ?_ ht
  exact w.suffix _ (fun f hf => suffix_fixed f R.val P.val (atom z) hf)

lemma Reach.fee_sim {v : Value E} (hv : Reach v)
    (P : Obj E A L) {y : X B M} (hy : E.Gen y) {z : X Z N} (hz : E.Boost z)
    {h g : (A.prod B).Gate (A.prod B)} {k}
    (w : Simulation Z (fun f => X.push (.gate f) (X.ten y z) = X.ten y z) h g k)
    {t : ℝ} (ht : 0 ≤ t) :
    let Y := P.ten (.atom hy)
    fee v Y (Y.iso (.gate g)) (k*t) ≤ k * fee v Y (Y.iso (.gate h)) t := by
  refine hv.fee_word _ hz (Word.mono w ?_) ht
  rintro _ ⟨f,hf,rfl⟩
  refine suffix_fixed f P.val (atom y) (atom z) ?_
  rw [atom_ten_atom, ← Iso.gate_hom, im_iso_atom, Iso.gate_hom, hf]

end Conjectures.Bsd.BookModel.PP

end
end
end FromC02PPDefect

/- C02.PP.Metric -/
noncomputable section FromC02PPMetric

section
noncomputable section
namespace Conjectures.Bsd.BookModel.PP

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Obj Set MeasureTheory Filter
open scoped Topology

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}
variable {E : Env X} [E.Laws] {v : Value E}

namespace Reach

variable (h : Reach v)
include h

abbrev lat (h : Reach v) (A : Rows ι) (L : Layout τ) : ShiftLat (Obj E A L) where
  len P := v P
  rate := 1
  shift := Obj.lift
  len_mono := fun _ _ => h.regular.mono
  len_val P Q := (add_comm ..).trans (h.regular.modular P Q)
  rate_nonneg := zero_le_one
  shift_zero := lift_zero
  shift_shift := lift_lift
  len_zero := h.regular.zero _ _
  len_shift P s := (h.regular.lift_eq P s).trans (by rw [one_mul])
  shift_mono s _ _ := mono_lift s
  monotone_shift := lift_mono

lemma call_eq (P Q : Obj E A L) (t) :
    letI := h.lat A L
    call P Q t = δ v P (Q.lift (-t)) := by
  let := h.lat A L
  erw [call_left, gap_eq_sup, sup_comm]
  rfl

lemma fee_eq (P Q : Obj E A L) (t) :
    letI := h.lat A L
    fee v P Q t = call P Q t + call Q P t := by
  let := h.lat A L
  erw [h.call_eq, h.call_eq, fee]

lemma fee_nonneg (P Q : Obj E A L) (t) : 0 ≤ fee v P Q t := add_nonneg (h.regular.δ_nonneg ..) (h.regular.δ_nonneg ..)

lemma fee_anti (P Q : Obj E A L) : Antitone (fee v P Q) := by
  let := h.lat A L
  intro s t hs
  rw [h.fee_eq, h.fee_eq]
  exact add_le_add (antitone_call _ _ hs) (antitone_call _ _ hs)

lemma fee_triangle (P Q R : Obj E A L) (s t) :
    fee v P R (s+t) ≤ fee v P Q s + fee v Q R t := by
  let := h.lat A L
  rw [h.fee_eq, h.fee_eq, h.fee_eq]
  have a := call_triangle P Q R s t
  have b := call_triangle R Q P t s
  rw [add_comm t s] at b
  exact (add_le_add a b).trans_eq (by ac_rfl)

lemma fee_slope (P Q : Obj E A L) (s t) :
    |fee v P Q s - fee v P Q t| ≤ 2 * |s - t| := by
  let := h.lat A L
  rw [h.fee_eq, h.fee_eq, add_sub_add_comm]
  refine (abs_add_le ..).trans ((add_le_add (call_slope ..) (call_slope ..)).trans_eq ?_)
  change 1 * _ + 1 * _ = _
  rw [one_mul, two_mul]

omit h in
lemma fee_symm (v : Value E) (P Q : Obj E A L) : fee v P Q = fee v Q P :=
  funext fun _ => add_comm ..

variable {p : Mat S A} {i : Mat B S}

lemma fee_proj (g : Proj p) (P Q : Obj E S L) (t) :
    mass A * fee v (proj g P) (proj g Q) t ≤ mass S * fee v P Q t := by
  rw [fee, fee, mul_add, mul_add, ← proj_lift, ← proj_lift]
  exact add_le_add (h.regular.δ_proj ..) (h.regular.δ_proj ..)

lemma fee_ker (g : Grade p i) (P Q : Obj E S L) (t) :
    mass B * fee v (Obj.ker g P) (Obj.ker g Q) t ≤ mass S * fee v P Q t := by
  rw [fee, fee, mul_add, mul_add, ← ker_lift, ← ker_lift]
  exact add_le_add (h.regular.δ_ker ..) (h.regular.δ_ker ..)

lemma fee_atom_le {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) (t) :
    fee v (atom hx) (atom hy) t ≤ fee (firstVal E) (atom hx) (atom hy) t := by
  rw [fee, fee, lift_atom, lift_atom]
  exact add_le_add (h.δ_atom ..) (h.δ_atom ..)

omit h in
lemma fee_atom_first {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) (t) :
    fee (firstVal E) (atom hx) (atom hy) t = E.rawCall x y t + E.rawCall y x t := by
  rw [fee, first_δ, first_δ]

private lemma integrable_of_le {P Q : Obj E A L} {f : ℝ → ℝ}
    (hi : IntegrableOn f (Ioi 0)) (k : ∀ t, fee v P Q t ≤ f t) :
    IntegrableOn (fee v P Q) (Ioi 0) := by
  refine hi.mono' (h.fee_anti P Q).measurable.aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h.fee_nonneg ..)]
    exact k t

lemma integrable_atom {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) :
    IntegrableOn (fee v (atom hx) (atom hy)) (Ioi 0) :=
  h.integrable_of_le ((Env.Laws.tail hx hy).add (Env.Laws.tail hy hx))
    (fun _ => (h.fee_atom_le ..).trans_eq (fee_atom_first ..))

lemma integrable_zero (P : Obj E A L) :
    IntegrableOn (fee v P 0) (Ioi 0) := by
  refine generate (fun _ P => IntegrableOn (fee v P 0) (Ioi 0)) ?_ ?_ P
  · intro _ _ hx
    rw [← origin]
    exact h.integrable_atom ..
  · intro A B b Y hi
    have k := hi.const_mul (mass (A.sum B))
    constructor
    · rw [← proj_zero (.std b)]
      exact h.integrable_of_le (k.div_const (mass A))
        fun _ => (le_div_iff₀' (mass_pos A)).mpr (h.fee_proj ..)
    · rw [← ker_zero (.std b)]
      exact h.integrable_of_le (k.div_const (mass B))
        fun _ => (le_div_iff₀' (mass_pos B)).mpr (h.fee_ker ..)

omit h in
lemma integrable_scale {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0)) {k : ℝ} (hk : 0 < k) :
    IntegrableOn (fun t => f (k*t)) (Ioi 0) := by
  rwa [integrableOn_Ioi_comp_mul_left_iff _ _ hk, mul_zero]

lemma integrable (P Q : Obj E A L) : IntegrableOn (fee v P Q) (Ioi 0) := by
  have hi := (h.integrable_zero P).add (h.integrable_zero Q)
  rw [fee_symm v Q] at hi
  refine h.integrable_of_le (integrable_scale hi (show (0:ℝ) < 2⁻¹ by norm_num)) fun t => ?_
  have k := h.fee_triangle P 0 Q (2⁻¹*t) (2⁻¹*t)
  rw [show 2⁻¹*t + 2⁻¹*t = t by ring] at k
  exact k

lemma call_integrable (P Q : Obj E A L) :
    letI := h.lat A L
    IntegrableOn (call P Q) (Ioi 0) := by
  let := h.lat A L
  refine (h.integrable P Q).mono' (antitone_call _ _).measurable.aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (call_nonneg ..), h.fee_eq]
    exact le_add_of_nonneg_right (call_nonneg ..)

def cloud (h : Reach v) (A : Rows ι) (L : Layout τ) :
    letI := h.lat A L
    Cloud (Obj E A L) :=
  let := h.lat A L
  (Cloud.exists_cloud h.call_integrable).some

def Space (h : Reach v) (A : Rows ι) (L : Layout τ) : Type 1 :=
  let := h.lat A L
  (h.cloud A L).space

instance : BT (h.Space A L) :=
  let := h.lat A L
  (h.cloud A L).bt

def map (h : Reach v) (P : Obj E A L) : h.Space A L :=
  let := h.lat A L
  (h.cloud A L).f P

lemma denseRange : DenseRange (h.map (A := A) (L := L)) :=
  let := h.lat A L
  (h.cloud A L).dense

lemma map_zero : h.map (0 : Obj E A L) = 0 :=
  let := h.lat A L
  (h.cloud A L).zero

lemma map_sup (P Q : Obj E A L) : h.map (P ⊔ Q) = h.map P ⊔ h.map Q :=
  let := h.lat A L
  (h.cloud A L).sup ..

lemma map_inf (P Q : Obj E A L) : h.map (P ⊓ Q) = h.map P ⊓ h.map Q :=
  let := h.lat A L
  (h.cloud A L).inf ..

lemma map_mono {P Q : Obj E A L} (e : P ≤ Q) : h.map P ≤ h.map Q := by
  rw [← inf_eq_left, ← h.map_inf, inf_eq_left.mpr e]

lemma map_lift (P : Obj E A L) (t) : h.map (P.lift t) = shift (h.map P) t :=
  let := h.lat A L
  (h.cloud A L).lift ..

lemma len_map (P : Obj E A L) : len (h.map P) = v P :=
  let := h.lat A L
  (h.cloud A L).length ..

lemma rate_one : rate (h.Space A L) = 1 := by
  let P : Obj E A L := 0
  have e := len_shift (h.map P) 1
  rw [← h.map_lift, h.len_map, h.len_map, h.regular.lift_eq, mul_one] at e
  exact add_left_cancel e.symm

lemma call_map (P Q : Obj E A L) (t) :
    call (h.map P) (h.map Q) t = δ v P (Q.lift (-t)) := by
  rw [call_left, gap_eq_sup, sup_comm, ← h.map_lift, ← h.map_sup, h.len_map, h.len_map, δ]

lemma map_eq {P Q : Obj E A L} (hle : P ≤ Q) (e : v P = v Q) : h.map P = h.map Q :=
  Tight.eq_of_len (BT.tight _) (BT.tight _) (h.map_mono hle) (by rw [h.len_map, h.len_map, e])

def d (h : Reach v) (P Q : Obj E A L) : ℝ := dist (h.map P) (h.map Q)

lemma d_nonneg (P Q : Obj E A L) : 0 ≤ h.d P Q := dist_nonneg

lemma d_sq (P Q : Obj E A L) :
    h.d P Q ^ 2 = 2 * ∫ t in Ioi 0, fee v P Q t := by
  let := h.lat A L
  simp only [h.fee_eq]
  exact (h.cloud A L).sq ..

lemma d_eq_of_fee {w : Value E} (k : Reach w)
    {P Q : Obj E A L} {S T : Obj E B M}
    (e : ∀ t, fee v P Q t = fee w S T t) :
    h.d P Q = k.d S T := by
  apply (sq_eq_sq₀ (h.d_nonneg ..) (k.d_nonneg ..)).mp
  rw [h.d_sq, k.d_sq, funext e]

lemma d_move (e : Iso A B) (r : L.Hom M) (P Q : Obj E A L) :
    h.d (move e r P) (move e r Q) = h.d P Q :=
  h.d_eq_of_fee _ (fun t => by simp only [fee, ← move_lift, h.regular.δ_move])

lemma d_gate (g : A.Gate B) (r : L.Hom M) (P Q : Obj E A L) :
    h.d (Obj.gate g r P) (Obj.gate g r Q) = h.d P Q :=
  h.d_move ..

lemma d_iso (e : Iso A B) (P Q : Obj E A L) :
    h.d (iso e P) (iso e Q) = h.d P Q := by
  rw [← move_refl_right, ← move_refl_right, h.d_move]

lemma d_tail (P Q : Obj E A L) {y : X B M} (hy : E.Gen y) :
    h.d (ten P (atom hy)) (ten Q (atom hy)) = h.d P Q :=
  h.d_eq_of_fee _ (fun t => by rw [fee, ← lift_ten, ← lift_ten,
    h.regular.δ_tail, h.regular.δ_tail, fee])

lemma d_head {x : X A L} (hx : E.Gen x) (P Q : Obj E B M) :
    h.d (ten (atom hx) P) (ten (atom hx) Q) = h.d P Q := by
  rw [← swap_atom, ← swap_atom Q, h.d_gate, h.d_tail]

lemma d_spin (P : Obj E A L) (Q R : Obj E B M) :
    (h.spin_reach P).d Q R = h.d (ten P Q) (ten P R) :=
  d_eq_of_fee _ _ (fun _ => fee_spin ..)

lemma mass_d_sq (P Q : Obj E A L) :
    mass A * h.d P Q ^ 2 = 2 * ∫ t in Ioi 0, mass A * fee v P Q t := by
  rw [h.d_sq, integral_const_mul, mul_left_comm]

lemma mass_d_le {P Q : Obj E A L} {R S : Obj E B M}
    (k : ∀ t, mass A * fee v P Q t ≤ mass B * fee v R S t) :
    mass A * h.d P Q ^ 2 ≤ mass B * h.d R S ^ 2 := by
  rw [h.mass_d_sq, h.mass_d_sq]
  exact mul_le_mul_of_nonneg_left
    (integral_mono ((h.integrable ..).const_mul _) ((h.integrable ..).const_mul _) k)
    (by norm_num)

lemma d_proj (g : Proj p) (P Q : Obj E S L) :
    mass A * h.d (proj g P) (proj g Q) ^ 2 ≤ mass S * h.d P Q ^ 2 :=
  h.mass_d_le (h.fee_proj g P Q)

lemma d_ker (g : Grade p i) (P Q : Obj E S L) :
    mass B * h.d (Obj.ker g P) (Obj.ker g Q) ^ 2 ≤ mass S * h.d P Q ^ 2 :=
  h.mass_d_le (h.fee_ker g P Q)

lemma d_sum (b : Bal A B) (P P' : Obj E A L) (Q Q' : Obj E B L) :
    mass (A.sum B) * h.d (sum b P Q) (sum b P' Q') ^ 2 =
      mass A * h.d P P' ^ 2 + mass B * h.d Q Q' ^ 2 := by
  rw [h.mass_d_sq, h.mass_d_sq, h.mass_d_sq, ← mul_add, ← integral_add
    ((h.integrable ..).const_mul _) ((h.integrable ..).const_mul _)]
  congr 2
  funext t
  rw [fee, ← sum_lift, ← sum_lift, mul_add, h.regular.δ_sum, h.regular.δ_sum, add_add_add_comm, ← mul_add, ← mul_add]
  rfl

lemma d_le_scale (P Q R S : Obj E A L) {k : ℝ} (hk : 0 ≤ k)
    (e : ∀ t, 0 ≤ t → fee v P Q (k*t) ≤ k * fee v R S t) :
    h.d P Q ≤ k * h.d R S := by
  apply le_of_sq_le_sq _ (mul_nonneg hk (h.d_nonneg ..))
  rw [mul_pow, h.d_sq, h.d_sq, mul_left_comm (k ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases hk.eq_or_lt with k0|kpos
  · subst k
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul] at e ⊢
    exact setIntegral_nonpos measurableSet_Ioi
      fun _ ht => (h.fee_anti P Q (le_of_lt ht)).trans (e 0 le_rfl)
  · have d := setIntegral_mono_on (integrable_scale (h.integrable P Q) kpos)
      ((h.integrable R S).const_mul k) measurableSet_Ioi fun _ ht => e _ (le_of_lt ht)
    rw [integral_comp_mul_left_Ioi _ _ kpos, mul_zero, smul_eq_mul, inv_mul_le_iff₀ kpos,
      integral_const_mul, ← mul_assoc, ← sq] at d
    exact d

lemma d_sim (P : Obj E A L) {y : X B M} (hy : E.Gen y) {z : X Z N} (hz : E.Boost z)
    {f g : (A.prod B).Gate (A.prod B)} {k}
    (w : Simulation Z (fun a => X.push (.gate a) (X.ten y z) = X.ten y z) f g k) :
    let Y := ten P (atom hy)
    h.d Y (Y.gate g (.refl _)) ≤ k * h.d Y (Y.gate f (.refl _)) := by
  intro Y
  rw [Obj.gate, move_refl_right, Obj.gate, move_refl_right]
  exact h.d_le_scale _ _ _ _ (Nat.cast_nonneg k) (fun _ => h.fee_sim P hy hz w)

end Reach

namespace Target

abbrev Space (E : Env X) [E.Laws] (A : Rows ι) (L : Layout τ) :=
  (reach_final E).Space A L

abbrev put (P : Obj E A L) : Space E A L := (reach_final E).map P

lemma swap (P : Obj E A L) (Q : Obj E B M) :
    put (gate (.swap A B) (.swap L M) (ten P Q)) = put (ten Q P) := by
  obtain ⟨R,h,k,e⟩ := P.swap_bound Q
  exact ((reach_final E).map_eq h
    (by rw [(regular_final E).gate_eq, ← e, final_ten, final_ten, add_comm])).trans
    ((reach_final E).map_eq k e).symm

lemma d_ten (P : Obj E A L) (Q Q' : Obj E B M) :
    (reach_final E).d (ten P Q) (ten P Q') = (reach_final E).d Q Q' :=
  Reach.d_eq_of_fee _ _ fun t => by
    rw [← fee_spin, fixed_final E P]

lemma ten_d (P P' : Obj E A L) (Q : Obj E B M) :
    (reach_final E).d (ten P Q) (ten P' Q) = (reach_final E).d P P' := by
  rw [← (reach_final E).d_gate (.swap A B) (.swap L M)]
  exact (congrArg₂ dist (swap ..) (swap ..)).trans (d_ten Q P P')

end Target
end Conjectures.Bsd.BookModel.PP

end
end
end FromC02PPMetric
