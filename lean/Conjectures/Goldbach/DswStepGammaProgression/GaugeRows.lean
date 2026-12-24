import Conjectures.Goldbach.DswStepGammaProgression.GaugePath
import Conjectures.Goldbach.DswStepGammaProgression.GPPaint

/- Transport of the linear presentation to the corrected rows. -/
open Finset GammaDwork Equiv GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Stage
open Cut (Live)
open Rank.Line Rank.Tate
open Float (rawSpace quotient proj incl)
open Raw.Canonical.Gauge (pair Legal pair_x pair_y pair_hit pair_up pair_zero err)
variable {p t : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable {S D : Stage p B} {a : Option B → ℕ}

lemma Move.square_coeff (h : Move S D 2 1) :
    Raw.powerUp (Raw.powerUp S.coeff) = D.coeff := by
  funext i j
  have hh := h.1 i j
  have he : Option.map (1:Perm (Option B)) j = j := by cases j <;> rfl
  rw [he,Raw.evolve,sq,pow_mul] at hh
  exact hh.symm

lemma Move.square_scalar (h : Move S D 2 1) (i : Option B) :
    D.scalar i = S.scalar i ^ (p*p) := by
  rw [← sq];exact h.scalar i

def decode (D : Stage p B) (t : ℕ) : rawSpace p B →L[ℂ_[p]] quotient p B :=
  (D.change t).u.comp (D.vertical.project D.chart t)

def encode (D : Stage p B) (t : ℕ) : quotient p B →L[ℂ_[p]] rawSpace p B :=
  (D.vertical.lift D.chart t).comp (D.change t).f

lemma decode_live (D : Stage p B) (t : ℕ) (x : rawSpace p B) :
    Live (usable t) (D.decode t x) :=
  (D.change t).live_u (D.vertical.projected D.chart t x)

lemma encode_live (D : Stage p B) (t : ℕ) (x : quotient p B) :
    Live (Raw.valid t ∅) (D.encode t x) :=
  D.vertical.lifted D.chart t _

lemma decode_norm (D : Stage p B) (t : ℕ) : ‖D.decode t‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ (D.change t).tu.norm (norm_nonneg _) (D.vertical.norm_project D.chart t))

lemma encode_norm (D : Stage p B) (t : ℕ) : ‖D.encode t‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ (D.vertical.norm_lift D.chart t) (norm_nonneg _) (D.change t).tf.norm)

lemma decode_encode (D : Stage p B) {x : quotient p B} (hx : Live (usable t) x) :
    D.decode t (D.encode t x) = x := by
  rw [decode,encode,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    D.vertical.project_lift D.chart ((D.change t).live hx),Change.uf_apply]

lemma decode_line (D : Stage p B) (j : Option (Option B)) {x : rawSpace p B}
    (hx : Live (Raw.valid (t+1) ∅) x) :
    D.adjustedLine t j (D.decode (t+1) x) = D.decode t (Raw.along p (Raw.raiseX j) x) := by
  rw [adjusted_apply,decode,ContinuousLinearMap.comp_apply,Change.fu_apply,
    D.vertical.line_apply D.chart hx]
  rfl

lemma decode_col (D : Stage p B) (hb : 1 ≤ Fintype.card B) (ht : t ≤ Fintype.card B+1)
    (j : Option B) {x : rawSpace p B} (hx : Live (Raw.valid t ∅) x) :
    D.decode t (Raw.Canonical.Dx D.coeff j x) = D.baseCol j (D.decode t x) := by
  rw [decode,ContinuousLinearMap.comp_apply,← D.vertical.column_apply D.chart hx,
    (D.change t).reverse hb ht j (D.vertical.projected D.chart t _)]
  rfl

def route (S D : Stage p B) (t : ℕ) (a : Option B → ℕ) :=
  (D.decode t).comp ((pair S.coeff t ∅ a).comp (incl S.chart t))

lemma route_live (S D : Stage p B) (t : ℕ) (a : Option B → ℕ) (x : quotient p B) :
    Live (usable t) (route S D t a x) := D.decode_live t _

lemma route_norm (S D : Stage p B) (t : ℕ) (a : Option B → ℕ) : ‖route S D t a‖ ≤ 1 := by
  have hi : ‖incl S.chart t‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_one₀ (norm_extend _) (norm_nonneg _) (norm_extend _))
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ (D.decode_norm t) (norm_nonneg _) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_one₀ (Raw.Canonical.Gauge.bridge_bound _ _ _ _ _) (norm_nonneg _) hi)))

lemma pair_live (S : Stage p B) (t : ℕ) (M : Finset B) (a : Option B → ℕ) (x : rawSpace p B) :
    Live (Raw.valid t M) (pair S.coeff t M a x) := Raw.Canonical.Gauge.bridge_live _ _ _ _ _ _

lemma route_kill (h : Move S D 2 1) (ha : Legal p t a)
    (i : B) (x : rawSpace p B) (hx : Live (Raw.valid t (insert i ∅)) x) :
    D.decode t (pair S.coeff t ∅ a (Raw.Dy S.coeff i x)) = 0 := by
  have he := pair_y S.coeff ha (mem_insert_self i ∅) hx
  rw [h.square_coeff] at he
  have he' : pair S.coeff t ∅ a (Raw.Dy S.coeff i x) =
      Raw.Canonical.Dy D.coeff i (pair S.coeff t (insert i ∅) a x) := by
    convert he using 3
    ext k
    by_cases hk : k = i <;> simp [hk]
  rw [he',decode,ContinuousLinearMap.comp_apply,
    D.vertical.kill D.chart (S.pair_live _ _ _ _),map_zero]

lemma route_apply (h : Move S D 2 1) (ha : Legal p t a)
    {x : rawSpace p B} (hx : Live (Raw.valid t ∅) x) :
    route S D t a (proj S.chart t x) = D.decode t (pair S.coeff t ∅ a x) := by
  conv_rhs => rw [Float.resolution S.chart t x hx,map_add,map_add,map_sum,map_sum]
  have he (i : B) := route_kill h ha i _ (Float.hom_live (t:=t) S.chart (notMem_empty i) x)
  simp only [he,sum_const_zero,add_zero]
  rfl

lemma route_col (h : Move S D 2 1) (ha : Legal p t a)
    (hb : 1 ≤ Fintype.card B) (ht : t ≤ Fintype.card B+1) (j : Option B)
    (x : quotient p B) (hx : Live (usable t) x) :
    route S D t a (S.baseCol j x) =
      ((↑(p*p:ℕ)):ℂ_[p]) • D.baseCol j (route S D t a x) +
      (a j:ℂ_[p]) • route S D t a x := by
  have hi := Float.included S.chart t x
  have he := Float.project_dx S.chart hi j
  rw [Float.project_included S.chart x hx] at he
  rw [baseCol,← he,route_apply h ha (Float.dx_live S.coeff j _ hi),pair_x S.coeff ha j hi,
    h.square_coeff,map_add,map_smul,map_smul,D.decode_col hb ht j
      (S.pair_live _ _ _ _)]
  rfl


lemma route_up (h : Move S D 2 1) (ha : Legal p 0 a) (j : Option B)
    (hj : a j + 1 < p*p) (x : quotient p B) (hx : Live (usable 1) x) :
    route S D 0 (Raw.up a j) (S.line (some j) x) = route S D 0 a (S.line none x) := by
  have hu : Legal p 0 (Raw.up a j) := by
    apply Raw.Canonical.Gauge.legal_zero
    intro k
    by_cases he : k = j
    · simpa [Raw.up,he] using hj
    simpa [Raw.up,he] using ha.1 k
  have hi := Float.included S.chart 1 x
  rw [line_base S 0 _ _ hx,line_base S 0 none _ hx,route_apply h hu (Float.times_live _ _ hi),
    route_apply h ha (Float.times_live _ _ hi),Raw.raise_zero,pair_up _ _ _ hi]

lemma route_hit (h : Move S D 2 1) (ha : ∀ j, a j < p*p) (j : Option B)
    (hj : a j = p*p-1) (x : quotient p B) (hx : Live (usable 1) x) :
    route S D 0 (Raw.reset a j) (S.line (some j) x) =
    D.adjustedLine 0 (some j) (route S D 1 a x) := by
  have hu : Legal p 0 (Raw.reset a j) := by
    apply Raw.Canonical.Gauge.legal_zero
    intro k
    rw [Raw.reset]
    split
    · exact Nat.mul_pos (Fact.out : p.Prime).pos (Fact.out : p.Prime).pos
    exact ha k
  have hi := Float.included S.chart 1 x
  rw [line_base S 0 _ _ hx,route_apply h hu (Float.times_live _ _ hi),pair_hit _ hj hi]
  exact (D.decode_line _ (S.pair_live _ _ _ _)).symm

lemma route_zero (h : Move S D 2 1) (ha : ∀ j, a j < p*p) (j : Option B)
    (hj : a j = p*p-1) (x : quotient p B) (hx : Live (usable 1) x) :
    route S D 0 a (S.line none x) = D.adjustedLine 0 none (route S D 1 a x) := by
  have hi := Float.included S.chart 1 x
  rw [line_base S 0 _ _ hx,route_apply h (Raw.Canonical.Gauge.legal_zero ha)
    (Float.times_live _ _ hi),Raw.raise_zero,pair_zero _ hj hi]
  have he := D.decode_line none (S.pair_live 1 ∅ a (incl S.chart 1 x))
  rw [Raw.raise_zero] at he
  exact he.symm


open Rank.Lift Digits Silent.Tate
variable (hb : 1 ≤ Fintype.card B) (h : Move S D 2 1)
variable {I : Finset (Option B)}

abbrev RouteBoard (hb : 1 ≤ Fintype.card B) (S D : Stage p B) (t : ℕ)
    (ht : t ≤ Fintype.card B+1) (a : Option B → ℕ) :=
  Lifting (panel hb S t ht) (panel hb D t ht) 1 ((p*p:ℕ):ℂ_[p]) (fun j => (a j:ℂ_[p]))
    1 (route S D t a)

include h in
lemma route_exists (ht : t ≤ Fintype.card B+1) (ha : Legal p t a) :
    Nonempty (RouteBoard hb S D t ht a) := by
  refine lift_live _ _ zero_le_one le_rfl 1 (IsUltrametricDist.norm_natCast_le_one _ _)
    (fun _ => IsUltrametricDist.norm_natCast_le_one _ _) _ ?_ ?_ ?_
  · intro i j
    rw [one_pow]
    exact (Rank.Tate.term_norm _ _).trans (((route S D t a).le_opNorm _).trans
      (mul_le_one₀ (route_norm _ _ _ _) (norm_nonneg _) (Rank.Tate.basis_norm _).le))
  · intro x _
    exact (panel_live (S:=D) hb ht _).mpr (route_live _ _ _ _ _)
  intro j x hx
  rw [panel_col,panel_col]
  exact route_col h ha hb ht j x ((panel_live (S:=S) hb ht _).mp hx)

lemma dart_legal (a : Darts (p*p) I) :
    Legal p I.card (Grid.digits a.val) := by
  refine ⟨fun i => (a.val i).isLt,Word.Layer.bound (I:=I) ?_,Word.Layer.bound (I:=I) ?_⟩
  · exact fun j hj => (Raw.Canonical.Gauge.split_max (a.property j hj)).1
  exact fun j hj => (Raw.Canonical.Gauge.split_max (a.property j hj)).2

def pairBoard (hi : I.card = t) (a : Darts (p*p) I) :
    RouteBoard hb S D t (available hi) (Grid.digits a.val) :=
  Classical.choice (route_exists hb h (available hi) (hi ▸ dart_legal a))

lemma pairRead (hi : I.card = t) (a : Darts (p*p) I) (x : Free p B t) :
    read hb D t (available hi) ((pairBoard hb h hi a).base x) =
    route S D t (Grid.digits a.val) (read hb S t (available hi) x) :=
  (pairBoard hb h hi a).square x

lemma pairVar (hi : I.card = t) (a : Darts (p*p) I) :
    (Drift.cartier p 1 (p*p) (Grid.digits a.val)).affine (pairBoard hb h hi a).base :=
  (pairBoard hb h hi a).base_var

variable (A : Type) [Fintype A]
def spreadPair (hi : I.card = t) (a : Darts (p*p) I) : Maps p A B t t :=
  fanout A (Drift.cartier p 1 (p*p) (Grid.digits a.val)) (pairBoard hb h hi a).base

lemma spreadDown (hi : I.card = t) (a : Darts (p*p) I) :
    Down A (spreadPair hb h A hi a) := by
  cases t with
  | zero =>
    let f := Drift.cartier p 1 (p*p) (Grid.digits a.val)
    have hf : f.scale ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Fact.out : p.Prime).ne_zero (Fact.out : p.Prime).ne_zero)
    let V := pairBoard hb h hi a
    exact descend_cross A hf V.base_var V.upper_var V.chain
  | succ t => exact Down.positive _

variable [LinearOrder (Option B)]

def convertRows : Maps p A B 0 0 :=
  blend S.scalar 1 ∅ (spreadPair hb h A (I:=∅) rfl)

lemma convert_comm (σ : Perm A) (x : Sheet p A B 0) :
    permute A p B 0 σ (convertRows hb h A x) = convertRows hb h A (permute A p B 0 σ x) := by
  simp only [convertRows,blend,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    map_sum,map_smul]
  refine sum_congr rfl fun a _ => congrArg (_ • ·) ?_
  exact DFunLike.congr_fun (commute_permute σ (pairVar hb h rfl a) (spreadDown hb h A _ _)) x

end GpFruit.Stage

/- The bottom degree of the chain comparison. -/
namespace GpFruit.Drift
open Silent.Tate
variable {J : Type}
theorem idle_pair (p : ℕ) [Fact p.Prime] (π : Perm J) (i : J) (a : J → ℕ) :
    (cartier p π (p*p) (Raw.up a i)).comp (translate p (some i)) =
      (cartier p π (p*p) a).comp (translate p none) := by
  refine ext rfl rfl fun k => ?_
  simp only [comp,cartier,translate,offset,Perm.one_apply,one_mul,Raw.up,Raw.shiftBy,
    Option.some.injEq,reduceCtorEq,ite_false,Nat.cast_zero,neg_zero,Nat.cast_add]
  by_cases hk : k=i <;> simp [hk]

theorem zero_pair (p : ℕ) [Fact p.Prime] (π : Perm J) (a : J → ℕ) :
    (cartier p π (p*p) a).comp (translate p none) =
      (translate p none).comp (cartier p π (p*p) a) := by
  refine ext (mul_one _ |>.trans (one_mul _).symm) (mul_one _ |>.trans (one_mul _).symm)
    fun k => ?_
  simp only [comp,cartier,translate,offset,Perm.one_apply,one_mul,Raw.shiftBy,reduceCtorEq,ite_false,Nat.cast_zero,neg_zero,mul_zero,
    zero_add,add_zero]

theorem hit_pair (p : ℕ) [Fact p.Prime] (π : Perm J) (i : J) (a : J → ℕ) (h : a i = p*p-1) :
    (cartier p π (p*p) (Raw.reset a i)).comp (translate p (some i)) =
      (translate p (some (π i))).comp (cartier p π (p*p) a) := by
  refine ext (mul_one _ |>.trans (one_mul _).symm) (mul_one _ |>.trans (one_mul _).symm)
    fun k => ?_
  have hp := Nat.mul_pos (Fact.out : p.Prime).pos (Fact.out : p.Prime).pos
  simp only [comp,cartier,translate,offset,Perm.one_apply,one_mul,Raw.reset,Raw.shiftBy,
    Option.some.injEq,π.injective.eq_iff]
  by_cases hk : k=i
  · subst k
    simp [h,Nat.cast_sub hp]
    ring
  simp [hk]

end GpFruit.Drift

namespace GpFruit.Stage
open Digits Fiber.Koszul
variable {p : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable [LinearOrder (Option B)] {S D : Stage p B}
variable (hb : 1 ≤ Fintype.card B) (h : Move S D 2 1) (A : Type) [Fintype A]
variable {i : Option B} (hi : i ∉ (∅ : Finset (Option B)))



set_option maxHeartbeats 800000 in
theorem pair_idle (a : Darts (p*p) (∅:Finset (Option B))) (ha : Grid.digits a.val i + 1 < p*p) :
    (spreadPair hb h A (card_empty) (next hi (p*p) a)).comp (modelLane A hb S (show 0+1 ≤ Fintype.card B+1 by omega) (some i)) =
      (spreadPair hb h A (card_empty) a).comp (modelLane A hb S (show 0+1 ≤ Fintype.card B+1 by omega) none) := by
  unfold modelLane spreadPair
  rw [combine_boards (pairVar hb h (card_empty) (next hi (p*p) a)) (modelLane_var hb S (show 0+1 ≤ Fintype.card B+1 by omega) (some i))
      (spreadDown hb h A _ _),
    combine_boards (pairVar hb h (card_empty) a) (modelLane_var hb S (show 0+1 ≤ Fintype.card B+1 by omega) none)
      (spreadDown hb h A _ _)]
  refine Stage.compare A hb D (available (I:=(∅:Finset (Option B))) card_empty) ?_ ?_
  · rw [next_up hi a ha]
    exact Drift.idle_pair _ _ _ _
  intro x
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,pairRead,pairRead,step_read,step_read,next_up hi a ha]
  exact route_up h (dart_legal a) i ha _ (read_live hb S _ x)

set_option maxHeartbeats 800000 in
theorem pair_up (a : Darts (p*p) (larger i ∅)) :
    (spreadPair hb h A (card_empty) (next hi (p*p) (forget i ∅ a))).comp (modelLane A hb S (show 0+1 ≤ Fintype.card B+1 by omega) (some i)) =
      (lane A hb D (show 0+1 ≤ Fintype.card B+1 by omega) (some i)).comp (spreadPair hb h A ((larger_card hi).trans (congrArg Nat.succ card_empty)) a) := by
  unfold lane modelLane spreadPair
  rw [combine_boards (pairVar hb h (card_empty) (next hi (p*p) (forget i ∅ a)))
      (modelLane_var hb S (show 0+1 ≤ Fintype.card B+1 by omega) (some i)) (spreadDown hb h A _ _),
    combine_boards (lane_var hb D (show 0+1 ≤ Fintype.card B+1 by omega) (some i)) (pairVar hb h ((larger_card hi).trans (congrArg Nat.succ card_empty)) a)
      (Down.positive _)]
  refine Stage.compare A hb D (available (I:=(∅:Finset (Option B))) card_empty) ?_ ?_
  · rw [next_reset hi _ (forget_max a)]
    exact Drift.hit_pair _ _ _ _ (forget_max a)
  intro x
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,pairRead,step_read,correctedStep_read,pairRead,next_reset hi _ (forget_max a)]
  exact route_hit h (fun j => (a.val j).isLt) i (forget_max a) _ (read_live hb S _ x)

set_option maxHeartbeats 800000 in
theorem pair_stay (a : Darts (p*p) (larger i ∅)) :
    (spreadPair hb h A (card_empty) (forget i ∅ a)).comp (modelLane A hb S (show 0+1 ≤ Fintype.card B+1 by omega) none) =
      (lane A hb D (show 0+1 ≤ Fintype.card B+1 by omega) none).comp (spreadPair hb h A ((larger_card hi).trans (congrArg Nat.succ card_empty)) a) := by
  unfold lane modelLane spreadPair
  rw [combine_boards (pairVar hb h (card_empty) (forget i ∅ a)) (modelLane_var hb S (show 0+1 ≤ Fintype.card B+1 by omega) none)
      (spreadDown hb h A _ _),
    combine_boards (lane_var hb D (show 0+1 ≤ Fintype.card B+1 by omega) none) (pairVar hb h ((larger_card hi).trans (congrArg Nat.succ card_empty)) a)
      (Down.positive _)]
  refine Stage.compare A hb D (available (I:=(∅:Finset (Option B))) card_empty)
    (Drift.zero_pair p 1 _) ?_
  intro x
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,pairRead,step_read,correctedStep_read,pairRead]
  exact route_zero h (fun j => (a.val j).isLt) i (forget_max a) _ (read_live hb S _ x)

def convertOne (i : Option B) : Maps p A B 1 1 :=
  blend S.scalar 1 (larger i ∅)
    (spreadPair hb h A ((larger_card (notMem_empty i)).trans (congrArg Nat.succ card_empty)))

lemma convert_edge (i : Option B) (x : Sheet p A B 1) :
    convertRows hb h A (modelDiff A hb S 0 i x) =
      diff A hb D 0 i (convertOne hb h A i x) := by
  have ht : 0+1 ≤ Fintype.card B+1 := by omega
  have hi := notMem_empty i
  have ht' : (larger i ∅).card = 1 := (larger_card hi).trans (congrArg Nat.succ card_empty)
  have he := Digits.carry S.scalar 1 hi
    (fun a => spreadPair hb h A card_empty a (modelLane A hb S ht (some i) x))
    (fun a => spreadPair hb h A card_empty a (modelLane A hb S ht none x))
    (fun a => lane A hb D ht (some i) (spreadPair hb h A ht' a x))
    (fun a => lane A hb D ht none (spreadPair hb h A ht' a x))
    (fun a ha => DFunLike.congr_fun (pair_idle hb h A hi a ha) x)
    (fun a => DFunLike.congr_fun (pair_up hb h A hi a) x)
    (fun a => DFunLike.congr_fun (pair_stay hb h A hi a) x)
  rw [convertRows,convertOne,diff_apply A hb D ht,h.square_scalar,modelDiff_apply A hb S ht]
  simp only [send_one,parity,filter_empty,card_empty,pow_zero,one_smul,blend,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,map_sum,map_smul,
    map_sub,smul_sub,sum_sub_distrib,smul_sum] at he ⊢
  simp only [smul_smul] at he ⊢
  simpa only [mul_comm,mul_left_comm,mul_assoc] using he

variable {A} {d k : ℕ}

lemma convert_project (e : A ≃ Fin d ⊕ Fin k) (x : Sheet p A B 0) :
    project e p B 0 (convertRows hb h A x) =
    convertRows hb h A (project e p B 0 x) := by
  simp only [project,Nuclear.average_apply,acting_apply,convert_comm,map_smul,map_sum]


end GpFruit.Stage
end
