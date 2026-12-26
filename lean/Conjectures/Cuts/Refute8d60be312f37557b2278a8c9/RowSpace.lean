import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Blocks3
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Plates2

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- C02.PP.OnForms -/
noncomputable section FromC02PPOnForms

section
noncomputable section
namespace Conjectures.Bsd.BookModel.PP

open Mat Layout Filter

variable {ι : Type 1} {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}

namespace Mat

lemma gate_sum (g : A.Gate C) (h : B.Gate D) :
    gate (g.sum h) = (gate g).diag (gate h) := by
  apply ext_out
  · rw [diag_inl]
    apply Mat.ext; intro i; ext c a
    rw [comp_inl_apply, comp_gate_apply]
    rfl
  · rw [diag_inr]
    apply Mat.ext; intro i; ext c a
    rw [comp_inr_apply, comp_gate_apply]
    rfl

end Mat

namespace Iso

lemma gate_trans (g : A.Gate B) (h : B.Gate C) :
    gate (g.trans h) = (gate g).trans (gate h) := ext (Mat.gate_trans ..)

lemma gate_prod (g : A.Gate C) (h : B.Gate D) :
    gate (g.prod h) = (gate g).prod (gate h) := ext (Mat.gate_prod ..)

lemma gate_sum (g : A.Gate C) (h : B.Gate D) :
    gate (g.sum h) = (gate g).diag (gate h) := ext (Mat.gate_sum ..)

end Iso

variable {E : Env X}

namespace Obj
variable [Nonempty ι] [E.Laws]

lemma gate_trans (g : A.Gate B) (h : B.Gate C) (r : L.Hom M) (s : M.Hom N) (P : Obj E A L) :
    gate (g.trans h) (r.trans s) P = gate h s (gate g r P) := by
  simp only [gate, Iso.gate_trans, move_trans]

lemma gate_id (P : Obj E A L) : gate (.refl _) (.refl _) P = P := move_id P

lemma gate_prod (g : A.Gate C) (h : B.Gate D)
    {L' M' : Layout τ} (r : L.Hom L') (s : M.Hom M') (P : Obj E A L) (Q : Obj E B M) :
    gate (g.prod h) (r.append s) (ten P Q) = ten (gate g r P) (gate h s Q) := by
  simp only [gate, Iso.gate_prod, ten_move]

lemma left_unit (P : Obj E A L) :
    gate (fun _ => Equiv.punitProd _) (.left L) (ten (0 : Obj E (Rows.unit ι) .empty) P) = P := by
  rw [← origin, ← swap_atom, ← gate_trans]
  have e : (Hom.swap L empty).trans (.left L) = .right L := by
    apply Hom.ext; intro i
    rcases i with i|i
    · rfl
    · cases i
  rw [e]
  exact ten_unit P

omit [E.Laws] in
lemma iso_proj (e : Iso A C) (f : Iso B D) (b : Bal A B) (c : Bal C D)
    (P : Obj E (A.sum B) L) :
    iso e (proj (.std b) P) = proj (.std c) (iso (e.diag f) P) :=
  ext (by simp [← Form.im_comp, Iso.diag_hom])

omit [E.Laws] in
lemma iso_ker (e : Iso A C) (f : Iso B D) (b : Bal A B) (c : Bal C D)
    (P : Obj E (A.sum B) L) :
    iso f (ker (.std b) P) = ker (.std c) (iso (e.diag f) P) :=
  ext (by simp [Form.im_iso_eq_pre, ← Form.pre_comp, Iso.diag_inv])

lemma germ (u : Filter ι)
    (hu : ∀ {A B : Rows ι} (g h : A.Gate B), (∀ᶠ i in u, g i = h i) →
      ∀ x : X A L, X.push (.gate g) x = X.push (.gate h) x)
    (P : Obj E A L) :
    ∀ {B} (g h : A.Gate B), (∀ᶠ i in u, g i = h i) →
      iso (.gate g) P = iso (.gate h) P := by
  refine generate (fun A P => ∀ {B} (g h : A.Gate B), (∀ᶠ i in u, g i = h i) →
    iso (.gate g) P = iso (.gate h) P) ?_ ?_ P
  · intro _ x hx B g h k
    rw [iso_atom, iso_atom]
    exact ext (congrArg Form.atom (hu g h k x))
  · intro A B b P ih
    constructor
    · intro C g h k
      let c := (Iso.gate g).bal.symm.trans b
      let f := Iso.gate (Rows.Gate.refl B)
      rw [iso_proj _ f b c, iso_proj _ f b c]
      unfold f
      rw [← Iso.gate_sum, ← Iso.gate_sum, ih _ (h.sum _)]
      filter_upwards [k] with i hi
      simp [Rows.Gate.sum, hi]
    · intro D g h k
      let c := b.trans (Iso.gate g).bal
      let e := Iso.gate (Rows.Gate.refl A)
      rw [iso_ker e _ b c, iso_ker e _ b c]
      unfold e
      rw [← Iso.gate_sum, ← Iso.gate_sum, ih _ (Rows.Gate.sum _ h)]
      filter_upwards [k] with i hi
      simp [Rows.Gate.sum, hi]

lemma sum_mono (b : Bal A B) {P P' : Obj E A L} {Q Q' : Obj E B L}
    (hp : P ≤ P') (hq : Q ≤ Q') :
    sum b P Q ≤ sum b P' Q' := by
  rw [← sup_eq_right, ← sum_sup, sup_eq_right.mpr hp, sup_eq_right.mpr hq]

lemma ten_sum (b : Bal A B) (P : Obj E A L) (Q : Obj E B L) (T : Obj E C M) :
    iso (.prodAdd C A B) (ten T (sum b P Q)) =
      sum (Bal.rfl.prod b) (ten T P) (ten T Q) := by
  refine ext ?_
  rw [iso_val, ten_val, sum_val, sum_val, ten_val, ten_val, Form.sum,
    Form.ten_inf, Form.ten_pre, Form.ten_pre, Form.sum, Form.im_iso_eq_pre]
  refine Form.ext_mem fun m a => ?_
  rw [Form.mem_pre, Form.inf_eval, Form.inf_eval]
  rw [Submodule.mem_inf, Submodule.mem_inf]
  rw [Form.mem_pre, Form.mem_pre, Form.mem_pre, Form.mem_pre]
  simp [Iso.prodAdd]

end Obj

namespace Form

variable {P P' : Form X A L} {Q Q' : Form X B L} {R : Form X (A.sum B) L}

lemma split_join (lo : sum P Q ≤ R) (hi : R ≤ sum P' Q') :
    R ⊔ sum P Q' = sum (im fst R) Q' := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · exact fun _ m _ h => ⟨im_mem _ h, (hi m h).2⟩
    · have h := im_mono fst lo
      rw [im_fst_sum] at h
      exact fun _ m _ ha => ⟨h m ha.1, ha.2⟩
  · intro _ m a ha
    obtain ⟨b, hb, e⟩ := mem_im.mp ha.1
    rw [sup_eval, Submodule.mem_sup]
    refine ⟨b, hb, a-b, ?_, add_sub_cancel ..⟩
    rw [mem_sum, comp_sub, comp_sub, e, post_apply, sub_self]
    exact ⟨Submodule.zero_mem _, Submodule.sub_mem _ ha.2 (hi m hb).2⟩

lemma split_meet (lo : sum P Q ≤ R) (hi : R ≤ sum P' Q') :
    R ⊓ sum P Q' = sum P (pre inr R) := by
  have h := pre_mono inr hi
  rw [pre_inr_sum] at h
  refine ext_mem fun m a => ?_
  rw [inf_eval, Submodule.mem_inf, mem_sum, mem_sum, mem_pre]
  have e : (Mat.comp inl (Mat.comp fst a)) + (Mat.comp inr (Mat.comp snd a)) = a := pair_proj ..
  constructor
  · rintro ⟨ha,hp,-⟩
    have sub := (R m).sub_mem ha (lo m (inl_mem_sum.mpr hp))
    rw [sub_eq_iff_eq_add'.mpr e.symm] at sub
    exact ⟨hp, sub⟩
  · rintro ⟨hp,hq⟩
    refine ⟨?_, hp, h m hq⟩
    rw [← e]
    exact (R m).add_mem (lo m (inl_mem_sum.mpr hp)) hq

end Form

namespace Obj
variable [Nonempty ι] [E.Laws]

lemma splitting {b : Bal A B} {P P' : Obj E A L} {Q Q' : Obj E B L} {R : Obj E (A.sum B) L}
    (lo : sum b P Q ≤ R) (hi : R ≤ sum b P' Q') :
    R ⊔ sum b P Q' = sum b (proj (.std b) R) Q' ∧
    R ⊓ sum b P Q' = sum b P (ker (.std b) R) := by
  rw [le_val, sum_val] at lo hi
  exact ⟨ext (Form.split_join lo hi), ext (Form.split_meet lo hi)⟩

end Obj
end Conjectures.Bsd.BookModel.PP

end
end
end FromC02PPOnForms

/- C02.PP.Extension -/
noncomputable section FromC02PPExtension

section
noncomputable section
namespace Conjectures.Bsd.BookModel.PP

section
variable {α β γ : Type*} [MetricSpace β] [MetricSpace γ]

structure Fill (i : α → β) (f : α → γ) where
  val : β → γ
  continuous : Continuous val
  map (x) : val (i x) = f x

variable [CompleteSpace γ] {i : α → β}

def fill (hi : DenseRange i) (f : α → γ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ x y, dist (f x) (f y) ≤ K * dist (i x) (i y)) : Fill i f := by
  let := PseudoMetricSpace.induced i inferInstance
  have hui : Isometry i := Isometry.of_dist_eq (fun _ _ => rfl)
  have hl : LipschitzWith ⟨K,hK⟩ f := LipschitzWith.of_dist_le_mul h
  have he := (uniformContinuous_uniformly_extend hui.isUniformInducing hi
    hl.uniformContinuous).continuous
  exact ⟨_, he, fun x => IsDenseInducing.extend_eq _ hl.continuous x⟩

def fillSq (hi : DenseRange i) (f : α → γ) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (h : ∀ x y, a * dist (f x) (f y) ^ 2 ≤ b * dist (i x) (i y) ^ 2) : Fill i f :=
  fill hi f (Real.sqrt (b/a)) (Real.sqrt_nonneg _) fun x y => by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
    rw [mul_pow, Real.sq_sqrt (div_nonneg hb ha.le), div_mul_eq_mul_div, le_div_iff₀' ha]
    exact h x y

end

section
variable {α β γ δ A B C D : Type*}
variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
variable {f : α → A} {g : β → B} {h : γ → C} {k : δ → D}

lemma extend₂ (hf : DenseRange f) (hg : DenseRange g)
    {P : A → B → Prop} (hc : IsClosed {x : A × B | P x.1 x.2})
    (hp : ∀ a b, P (f a) (g b)) (x y) : P x y :=
  (hf.prodMap hg).induction_on
    (p := fun x => P x.1 x.2) (x,y) hc (fun _ => hp ..)

lemma extend₃ (hf : DenseRange f) (hg : DenseRange g) (hh : DenseRange h)
    {P : A → B → C → Prop} (hc : IsClosed {x : A × B × C | P x.1 x.2.1 x.2.2})
    (hp : ∀ a b c, P (f a) (g b) (h c)) (x y z) : P x y z :=
  (hf.prodMap (hg.prodMap hh)).induction_on
    (p := fun x => P x.1 x.2.1 x.2.2) (x,y,z) hc (fun _ => hp ..)

lemma extend₄ (hf : DenseRange f) (hg : DenseRange g) (hh : DenseRange h) (hk : DenseRange k)
    {P : A → B → C → D → Prop} (hc : IsClosed {x : A × B × C × D | P x.1 x.2.1 x.2.2.1 x.2.2.2})
    (hp : ∀ a b c d, P (f a) (g b) (h c) (k d)) (x y z w) : P x y z w :=
  (hf.prodMap (hg.prodMap (hh.prodMap hk))).induction_on
    (p := fun x => P x.1 x.2.1 x.2.2.1 x.2.2.2) (x,y,z,w) hc (fun _ => hp ..)

end

namespace Target
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Layout Obj

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}
variable {E : Env X} [E.Laws]

lemma densePut : DenseRange (put (E := E) (A := A) (L := L)) :=
  (reach_final E).denseRange

lemma extend₁ {p : Space E A L → Prop} (h : IsClosed {x | p x})
    (k : ∀ P, p (put P)) (x) : p x :=
  densePut.induction_on x h k

lemma dist_put (P Q : Obj E A L) :
    dist (put P) (put Q) = (reach_final E).d P Q := rfl
lemma put_zero : put (0 : Obj E A L) = 0 := (reach_final E).map_zero
lemma put_inf (P Q : Obj E A L) : put (P ⊓ Q) = put P ⊓ put Q :=
  (reach_final E).map_inf ..
lemma put_sup (P Q : Obj E A L) : put (P ⊔ Q) = put P ⊔ put Q :=
  (reach_final E).map_sup ..
lemma put_lift (P : Obj E A L) (t) : put (P.lift t) = shift (put P) t :=
  (reach_final E).map_lift ..
lemma put_len (P : Obj E A L) : len (put P) = finalVal E P := (reach_final E).len_map _
lemma put_mono {P Q : Obj E A L} (h : P ≤ Q) : put P ≤ put Q := (reach_final E).map_mono h

def motionFill (e : Iso A B) (r : L.Hom M) :
    Fill put (fun P : Obj E A L => put (P.move e r)) :=
  fill densePut _ 1 zero_le_one (fun _ _ => by
    rw [one_mul, dist_put, dist_put, Reach.d_move])

def motion (e : Iso A B) (r : L.Hom M) : Space E A L → Space E B M :=
  (motionFill e r).val

abbrev act (g : A.Gate B) (r : L.Hom M) : Space E A L → Space E B M :=
  motion (.gate g) r

lemma motion_put (e : Iso A B) (r : L.Hom M) (P : Obj E A L) :
    motion e r (put P) = put (P.move e r) :=
  (motionFill e r).map _

lemma act_put (g : A.Gate B) (r : L.Hom M) (P : Obj E A L) :
    act g r (put P) = put (P.gate g r) :=
  motion_put ..

def tensorFill :
    Fill (Prod.map put put) (fun x : Obj E A L × Obj E B M => put (x.1.ten x.2)) :=
  fill (densePut.prodMap densePut) _ 2 (by norm_num) fun ⟨P,Q⟩ ⟨R,S⟩ => by
    refine (dist_triangle _ (put (P.ten S)) _).trans ?_
    dsimp
    rw [dist_put, dist_put, d_ten, ten_d, Prod.dist_eq, two_mul]
    exact add_le_add (le_max_right ..) (le_max_left ..)

def tensor (x : Space E A L) (y : Space E B M) : Space E (A.prod B) ((Layout.append L M)) :=
  tensorFill.val (x, y)

lemma tensor_put (P : Obj E A L) (Q : Obj E B M) :
    tensor (put P) (put Q) = put (P.ten Q) :=
  tensorFill.map (P,Q)

def plusFill (b : Bal A B) :
    Fill (Prod.map put put) (fun x : Obj E A L × Obj E B L => put (x.1.sum b x.2)) :=
  fillSq (densePut.prodMap densePut) _ (mass (A.sum B)) (mass (A.sum B))
    (mass_pos _) (mass_pos _).le fun ⟨P,Q⟩ ⟨R,S⟩ => by
      dsimp
      rw [dist_put, Reach.d_sum, mass_sum, add_mul, Prod.dist_eq, ← dist_put, ← dist_put]
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ dist_nonneg (le_max_left ..) _) (mass_pos A).le)
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ dist_nonneg (le_max_right ..) _) (mass_pos B).le)

def plus (b : Bal A B) (x : Space E A L) (y : Space E B L) : Space E (A.sum B) L :=
  (plusFill b).val (x, y)

lemma plus_put (b : Bal A B) (P : Obj E A L) (Q : Obj E B L) :
    plus b (put P) (put Q) = put (P.sum b Q) :=
  (plusFill b).map (P,Q)

def leftFill (b : Bal A B) :
    Fill put (fun P : Obj E (A.sum B) L => put (P.proj (.std b))) :=
  fillSq densePut _ _ _ (mass_pos _) (mass_pos _).le fun _ _ => Reach.d_proj ..

def rightFill (b : Bal A B) :
    Fill put (fun P : Obj E (A.sum B) L => put (P.ker (.std b))) :=
  fillSq densePut _ _ _ (mass_pos _) (mass_pos _).le fun _ _ => Reach.d_ker ..

def left (b : Bal A B) : Space E (A.sum B) L → Space E A L := (leftFill b).val
def right (b : Bal A B) : Space E (A.sum B) L → Space E B L := (rightFill b).val

lemma left_put (b : Bal A B) (P : Obj E (A.sum B) L) :
    left b (put P) = put (P.proj (.std b)) := (leftFill b).map _
lemma right_put (b : Bal A B) (P : Obj E (A.sum B) L) :
    right b (put P) = put (P.ker (.std b)) := (rightFill b).map _

lemma continuous_motion (e : Iso A B) (r : L.Hom M) :
    Continuous (motion (E := E) e r) :=
  (motionFill e r).continuous

lemma continuous_act (g : A.Gate B) (r : L.Hom M) :
    Continuous (act (E := E) g r) :=
  continuous_motion ..

lemma continuous_left (b : Bal A B) :
    Continuous (left (E := E) (L := L) b) := (leftFill b).continuous

lemma continuous_right (b : Bal A B) :
    Continuous (right (E := E) (L := L) b) := (rightFill b).continuous

variable {α : Type*} [TopologicalSpace α]

lemma continuous_tensor {x : α → Space E A L} {y : α → Space E B M}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun a => tensor (x a) (y a)) :=
  tensorFill.continuous.comp (hx.prodMk hy)

lemma continuous_plus (b : Bal A B)
    {x : α → Space E A L} {y : α → Space E B L} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun a => plus b (x a) (y a)) :=
  (plusFill b).continuous.comp (hx.prodMk hy)

lemma motion_dist (e : Iso A B) (r : L.Hom M) :
    ∀ x y : Space E A L, dist (motion e r x) (motion e r y) = dist x y := by
  refine extend₂ densePut densePut (isClosed_eq ?_ ?_) ?_
  · exact ((continuous_motion ..).comp continuous_fst).dist
      ((continuous_motion ..).comp continuous_snd)
  · exact continuous_fst.dist continuous_snd
  · intro P Q
    rw [motion_put, motion_put, dist_put, dist_put, Reach.d_move]

lemma motion_isometry (e : Iso A B) (r : L.Hom M) :
    Isometry (motion (E := E) e r) :=
  Isometry.of_dist_eq (motion_dist e r)

lemma motion_inf (e : Iso A B) (r : L.Hom M) :
    ∀ x y : Space E A L, motion e r (x ⊓ y) = motion e r x ⊓ motion e r y := by
  refine extend₂ densePut densePut (isClosed_eq ?_ ?_) ?_
  · exact (continuous_motion ..).comp (continuous_fst.inf continuous_snd)
  · exact ((continuous_motion ..).comp continuous_fst).inf
      ((continuous_motion ..).comp continuous_snd)
  · intro P Q
    rw [← put_inf, motion_put, motion_put, motion_put, move_inf, put_inf]

lemma motion_sup (e : Iso A B) (r : L.Hom M) :
    ∀ x y : Space E A L, motion e r (x ⊔ y) = motion e r x ⊔ motion e r y := by
  refine extend₂ densePut densePut (isClosed_eq ?_ ?_) ?_
  · exact (continuous_motion ..).comp (continuous_fst.sup continuous_snd)
  · exact ((continuous_motion ..).comp continuous_fst).sup
      ((continuous_motion ..).comp continuous_snd)
  · intro P Q
    rw [← put_sup, motion_put, motion_put, motion_put, move_sup, put_sup]

lemma motion_shift (e : Iso A B) (r : L.Hom M) (x : Space E A L) (t) :
    motion e r (shift x t) = shift (motion e r x) t := by
  revert x
  refine extend₁ (isClosed_eq ?_ ?_) ?_
  · exact (continuous_motion ..).comp (continuous_id.shift continuous_const)
  · exact (continuous_motion ..).shift continuous_const
  · intro P
    rw [← put_lift, motion_put, motion_put, move_lift, put_lift]

lemma motion_zero (e : Iso A B) (r : L.Hom M) :
    motion e r (0 : Space E A L) = 0 := by
  rw [← put_zero, motion_put, move_zero, put_zero]

lemma act_id : ∀ x : Space E A L, act (.refl A) (.refl L) x = x := by
  refine extend₁ (isClosed_eq (continuous_act ..) continuous_id) ?_
  intro P
  rw [act_put, gate_id]

lemma act_trans (g : A.Gate B) (h : B.Gate C) (r : L.Hom M) (s : M.Hom N) :
    ∀ x : Space E A L, act (g.trans h) (r.trans s) x = act h s (act g r x) := by
  refine extend₁ (isClosed_eq (continuous_act ..)
    ((continuous_act ..).comp (continuous_act ..))) ?_
  intro P
  rw [act_put, act_put, act_put, gate_trans]

lemma tensor_zero : tensor (0 : Space E A L) (0 : Space E B M) = 0 := by
  rw [← put_zero, ← put_zero (A := B), tensor_put, ten_zero, put_zero]

lemma tensor_unit :
    ∀ x : Space E A L, act (.runit A) (.right L) (tensor x 0) = x := by
  refine extend₁ (isClosed_eq ((continuous_act ..).comp
    (continuous_tensor continuous_id continuous_const)) continuous_id) ?_
  intro P
  rw [← put_zero, tensor_put, act_put, ten_unit]

lemma tensor_swap :
    ∀ (x : Space E A L) (y : Space E B M),
      act (.swap A B) (.swap L M) (tensor x y) = tensor y x := by
  refine extend₂ densePut densePut (isClosed_eq
    ((continuous_act ..).comp (continuous_tensor continuous_fst continuous_snd))
    (continuous_tensor continuous_snd continuous_fst)) ?_
  intro P Q
  rw [tensor_put, tensor_put, act_put, swap]

lemma tensor_act (g : A.Gate C) (h : B.Gate D)
    {L' M' : Layout τ} (r : L.Hom L') (s : M.Hom M') :
    ∀ (x : Space E A L) (y : Space E B M),
      act (g.prod h) (r.append s) (tensor x y) = tensor (act g r x) (act h s y) := by
  refine extend₂ densePut densePut (isClosed_eq
    ((continuous_act ..).comp (continuous_tensor continuous_fst continuous_snd))
    (continuous_tensor ((continuous_act ..).comp continuous_fst)
      ((continuous_act ..).comp continuous_snd))) ?_
  intro P Q
  rw [tensor_put, act_put, act_put, act_put, tensor_put, gate_prod]

lemma tensor_assoc :
    ∀ (x : Space E A L) (y : Space E B M) (z : Space E C N),
      act (.assoc A B C) (.assoc L M N) (tensor (tensor x y) z) = tensor x (tensor y z) := by
  refine extend₃ densePut densePut densePut (isClosed_eq
    ((continuous_act ..).comp (continuous_tensor
      (continuous_tensor continuous_fst continuous_snd.fst) continuous_snd.snd))
    (continuous_tensor continuous_fst
      (continuous_tensor continuous_snd.fst continuous_snd.snd))) ?_
  intro P Q R
  rw [tensor_put, tensor_put, tensor_put, tensor_put, act_put, ten_assoc]

lemma tensor_dist :
    ∀ (x x' : Space E A L) (y : Space E B M),
      dist (tensor x y) (tensor x' y) = dist x x' := by
  refine extend₃ densePut densePut densePut (isClosed_eq
    ((continuous_tensor continuous_fst continuous_snd.snd).dist
      (continuous_tensor continuous_snd.fst continuous_snd.snd))
    (continuous_fst.dist continuous_snd.fst)) ?_
  intro P P' Q
  rw [tensor_put, tensor_put, dist_put, dist_put, ten_d]

lemma tensor_shift (x : Space E A L) (t) (y : Space E B M) :
    tensor (shift x t) y = shift (tensor x y) t := by
  revert x y
  refine extend₂ densePut densePut (isClosed_eq
    (continuous_tensor (continuous_fst.shift continuous_const) continuous_snd)
    ((continuous_tensor continuous_fst continuous_snd).shift continuous_const)) ?_
  intro P Q
  rw [← put_lift, tensor_put, tensor_put, lift_ten, put_lift]

lemma tensor_inf :
    ∀ (x : Space E A L) (y y' : Space E B M),
      tensor x (y ⊓ y') = tensor x y ⊓ tensor x y' := by
  refine extend₃ densePut densePut densePut (isClosed_eq
    (continuous_tensor continuous_fst (continuous_snd.fst.inf continuous_snd.snd))
    ((continuous_tensor continuous_fst continuous_snd.fst).inf
      (continuous_tensor continuous_fst continuous_snd.snd))) ?_
  intro P Q Q'
  rw [← put_inf, tensor_put, tensor_put, tensor_put, ten_inf, put_inf]

lemma act_inf (g : A.Gate B) (r : L.Hom M) (x y : Space E A L) :
    act g r (x ⊓ y) = act g r x ⊓ act g r y := motion_inf ..

lemma inf_tensor (x x' : Space E A L) (y : Space E B M) :
    tensor (x ⊓ x') y = tensor x y ⊓ tensor x' y := by
  rw [← tensor_swap y, tensor_inf, act_inf, tensor_swap, tensor_swap]

lemma tensor_sup :
    ∀ (x : Space E A L) (y y' : Space E B M),
      tensor x (y ⊔ y') = tensor x y ⊔ tensor x y' := by
  refine extend₃ densePut densePut densePut (isClosed_eq
    (continuous_tensor continuous_fst (continuous_snd.fst.sup continuous_snd.snd))
    ((continuous_tensor continuous_fst continuous_snd.fst).sup
      (continuous_tensor continuous_fst continuous_snd.snd))) ?_
  intro P Q Q'
  rw [← put_sup, tensor_put, tensor_put, tensor_put, ten_sup, put_sup]

lemma act_sup (g : A.Gate B) (r : L.Hom M) (x y : Space E A L) :
    act g r (x ⊔ y) = act g r x ⊔ act g r y := motion_sup ..

lemma sup_tensor (x x' : Space E A L) (y : Space E B M) :
    tensor (x ⊔ x') y = tensor x y ⊔ tensor x' y := by
  rw [← tensor_swap y, tensor_sup, act_sup, tensor_swap, tensor_swap]

lemma plus_zero (b : Bal A B) : plus b (0 : Space E A L) 0 = 0 := by
  rw [← put_zero, ← put_zero (A := B), plus_put, sum_zero, put_zero]

lemma plus_shift (b : Bal A B) (x : Space E A L) (y : Space E B L) (t) :
    plus b (shift x t) (shift y t) = shift (plus b x y) t := by
  revert x y
  refine extend₂ densePut densePut (isClosed_eq
    (continuous_plus b (continuous_fst.shift continuous_const)
      (continuous_snd.shift continuous_const))
    ((continuous_plus b continuous_fst continuous_snd).shift continuous_const)) ?_
  intro P Q
  rw [← put_lift, ← put_lift, plus_put, plus_put, sum_lift, put_lift]

lemma plus_len (b : Bal A B) :
    ∀ (x : Space E A L) (y : Space E B L),
      mass (A.sum B) * len (plus b x y) = mass A * len x + mass B * len y := by
  refine extend₂ densePut densePut (isClosed_eq
    (continuous_const.mul (continuous_plus b continuous_fst continuous_snd).len)
    ((continuous_const.mul continuous_fst.len).add (continuous_const.mul continuous_snd.len))) ?_
  intro P Q
  rw [plus_put, put_len, put_len, put_len, (regular_final E).sum_eq]

lemma plus_inf (b : Bal A B) :
    ∀ (x x' : Space E A L) (y y' : Space E B L),
      plus b (x ⊓ x') (y ⊓ y') = plus b x y ⊓ plus b x' y' := by
  refine extend₄ densePut densePut densePut densePut (isClosed_eq
    (continuous_plus b (continuous_fst.inf continuous_snd.fst)
      (continuous_snd.snd.fst.inf continuous_snd.snd.snd))
    ((continuous_plus b continuous_fst continuous_snd.snd.fst).inf
      (continuous_plus b continuous_snd.fst continuous_snd.snd.snd))) ?_
  intro P P' Q Q'
  rw [← put_inf, ← put_inf, plus_put, plus_put, plus_put, sum_inf, put_inf]

lemma plus_dist (b : Bal A B) :
    ∀ (x x' : Space E A L) (y y' : Space E B L),
      mass (A.sum B) * dist (plus b x y) (plus b x' y') ^ 2 =
        mass A * dist x x' ^ 2 + mass B * dist y y' ^ 2 := by
  refine extend₄ densePut densePut densePut densePut (isClosed_eq
    (continuous_const.mul (((continuous_plus b continuous_fst continuous_snd.snd.fst).dist
      (continuous_plus b continuous_snd.fst continuous_snd.snd.snd)).pow 2))
    ((continuous_const.mul ((continuous_fst.dist continuous_snd.fst).pow 2)).add
      (continuous_const.mul ((continuous_snd.snd.fst.dist continuous_snd.snd.snd).pow 2)))) ?_
  intro P P' Q Q'
  rw [plus_put, plus_put, dist_put, dist_put, dist_put, Reach.d_sum]

lemma tensor_plus (b : Bal A B) :
    ∀ (x : Space E A L) (y : Space E B L) (t : Space E C M),
      motion (.prodAdd C A B) (.refl _) (tensor t (plus b x y)) =
        plus (Bal.rfl.prod b) (tensor t x) (tensor t y) := by
  refine extend₃ densePut densePut densePut (isClosed_eq
    ((continuous_motion ..).comp (continuous_tensor continuous_snd.snd
      (continuous_plus b continuous_fst continuous_snd.fst)))
    (continuous_plus _ (continuous_tensor continuous_snd.snd continuous_fst)
      (continuous_tensor continuous_snd.snd continuous_snd.fst))) ?_
  intro P Q T
  rw [plus_put, tensor_put, tensor_put, tensor_put, plus_put, motion_put,
    move_refl_right, ten_sum]

lemma plus_mix (b : Bal A B)
    (x x' : Space E A L) (y y' : Space E B L) (u v : Space E C M) :
    mass (A.sum B) * dist (tensor u (plus b x y)) (tensor v (plus b x' y')) ^ 2 =
      mass A * dist (tensor u x) (tensor v x') ^ 2 +
      mass B * dist (tensor u y) (tensor v y') ^ 2 := by
  apply mul_left_cancel₀ (mass_ne C)
  rw [← motion_dist (.prodAdd C A B) (.refl _), tensor_plus, tensor_plus]
  simpa only [mass_sum, mass_prod, mul_add, mul_assoc, add_mul] using
    plus_dist (Bal.rfl.prod b) (tensor u x) (tensor v x') (tensor u y) (tensor v y')

lemma extend_interval {p : Space E A L → Prop} {lo hi : Obj E A L}
    (h : IsClosed {x | p x}) (le : lo ≤ hi)
    (k : ∀ P, lo ≤ P → P ≤ hi → p (put P))
    (x) (lower : put lo ≤ x) (upper : x ≤ put hi) : p x := by
  have a : ∀ y, p (y ⊓ put hi ⊔ put lo) := by
    refine extend₁ (h.preimage
      ((continuous_id.inf (continuous_const (y := put hi))).sup
        (continuous_const (y := put lo)))) ?_
    intro P
    rw [← put_inf, ← put_sup]
    exact k _ le_sup_right (sup_le inf_le_right le)
  simpa only [inf_eq_left.mpr upper, sup_eq_left.mpr lower] using a x

lemma put_anchor (t : ℝ) :
    put ((0 : Obj E A L).lift t) = anchor t := by rw [anchor, put_lift, put_zero]

lemma split (b : Bal A B) {s t : ℝ} (z : Space E (A.sum B) L)
    (h : InCap s t z) :
    z ⊔ plus b (anchor s) (anchor t) = plus b (left b z) (anchor t) ∧
    z ⊓ plus b (anchor s) (anchor t) = plus b (anchor s) (right b z) := by
  have st := len_mono (h.1.trans h.2)
  rw [anchor, anchor, len_shift, len_shift, (reach_final E).rate_one,
    one_mul, one_mul, add_le_add_iff_left] at st
  rw [InCap, ← put_anchor, ← put_anchor] at h
  obtain ⟨hl,hu⟩ := h
  revert z
  refine extend_interval ?_ (lift_mono 0 st) ?_
  · exact (isClosed_eq (continuous_id.sup continuous_const)
      (continuous_plus _ (continuous_left _) continuous_const)).inter
      (isClosed_eq (continuous_id.inf continuous_const)
        (continuous_plus _ continuous_const (continuous_right _)))
  · intro P hp hp'
    rw [← sum_zero b, ← sum_lift] at hp hp'
    rw [← put_anchor, ← put_anchor, left_put, right_put,
      plus_put, plus_put, plus_put, ← put_sup, ← put_inf]
    exact ⟨congrArg put (splitting hp hp').1, congrArg put (splitting hp hp').2⟩

end Target
end Conjectures.Bsd.BookModel.PP

end
end
end FromC02PPExtension

/- C02.PP.Auxiliary -/
noncomputable section FromC02PPAuxiliary

section
noncomputable section
namespace Conjectures.Bsd.BookModel.PP

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Obj Set MeasureTheory Filter
open scoped Topology

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}
variable {E : Env X} [E.Laws] {v : Value E}

def letter (E : Env X) [E.Laws] (x : X A L) : Obj E A L := by
  classical
  exact if h : E.Gen x then atom h else 0

lemma letter_eq {x : X A L} (hx : E.Gen x) : letter E x = atom hx := dite_eq_left hx

namespace Reach

variable (h : Reach v)

def auxD (h : Reach v) : ∀ ⦃A L⦄, X A L → X A L → ℝ :=
  fun _ _ x y => h.d (letter E x) (letter E y)

lemma auxD_atom {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) :
    h.auxD x y = h.d (atom hx) (atom hy) := by rw [auxD, letter_eq hx, letter_eq hy]

open Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT in
lemma cross_d (P Q R S : Obj E A L) :
    (h.d P S ^ 2 + h.d Q R ^ 2 - h.d P R ^ 2 - h.d Q S ^ 2) / 2 ≤
    h.d P Q * h.d R S :=
  cross_le (h.map P) (h.map Q) (h.map R) (h.map S)

lemma quad_d {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) :
    h.auxD (X.ten x x) (X.ten y y) ^ 2 + h.auxD (X.ten x y) (X.ten y x) ^ 2 ≤
    4 * h.auxD x y ^ 2 := by
  rw [h.auxD_atom (hx.ten hx) (hy.ten hy), h.auxD_atom (hx.ten hy) (hy.ten hx),
    h.auxD_atom hx hy, ← ten_atom hx hx, ← ten_atom hy hy, ← ten_atom hx hy, ← ten_atom hy hx]
  have k := h.cross_d (ten (atom hx) (atom hx)) (ten (atom hx) (atom hy))
    (ten (atom hy) (atom hx)) (ten (atom hy) (atom hy))
  rw [h.d_tail, h.d_tail, h.d_head, h.d_head] at k
  linarith only [k]

lemma rawHalf_eq {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) :
    E.rawHalf x y = (reach_first E).d (atom hx) (atom hy) ^ 2 / 2 := by
  rw [(reach_first E).d_sq, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp only [fee_atom_first, Env.rawHalf]

lemma d_triangle4 (P Q R S : Obj E A L) :
    h.d P Q ≤ h.d R S + (h.d P R + h.d Q S) := by
  unfold d
  linarith only [dist_triangle (h.map P) (h.map R) (h.map Q),
    dist_triangle (h.map R) (h.map S) (h.map Q), dist_comm (h.map Q) (h.map S)]

lemma spin_aux_bound (P : Obj E B M) {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) :
    h.d (atom hx) (atom hy) ≤ (h.spin_reach P).auxD x y + (h.d 0 P + h.d 0 P) := by
  rw [auxD_atom _ hx hy, h.d_spin]
  have k := h.d_triangle4 (ten (0 : Obj E B M) (atom hx)) (ten (0 : Obj E B M) (atom hy))
    (ten P (atom hx)) (ten P (atom hy))
  rw [h.d_tail, h.d_tail, ← origin, h.d_head] at k
  exact k

lemma orbit_aux (hv : v ∈ orbit E) : Aux E h.auxD := by
  refine ⟨fun _ _ => d_nonneg .., h.quad_d, ?_⟩
  obtain ⟨_, _, P, rfl⟩ := hv
  let h₀ := reach_first E
  refine ⟨h₀.d 0 P + h₀.d 0 P, add_nonneg (h₀.d_nonneg ..) (h₀.d_nonneg ..),
    fun _ _ _ _ hx hy => ?_⟩
  rw [rawHalf_eq hx hy]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (h₀.d_nonneg ..) (h₀.spin_aux_bound P hx hy) _) (by norm_num)

lemma fee_approx_seq (P Q : Obj E A L) (h : Reach v) :
    ∃ f : ℕ → Value E, (∀ n, f n ∈ orbit E) ∧
      ∀ t : ℚ, Tendsto (fun n => fee (f n) P Q t) atTop (𝓝 (fee v P Q t)) := by
  let g (w : Value E) (t : ℚ) := fee w P Q t
  have hg : Continuous g := continuous_pi (fun _ => continuous_fee ..)
  have k : g v ∈ closure (g '' orbit E) := image_closure_subset_closure_image hg ⟨_,h,rfl⟩
  obtain ⟨u,hu,ku⟩ := mem_closure_iff_seq_limit.mp k
  choose f hf eq using hu
  refine ⟨f, hf, fun t => tendsto_pi_nhds.mp (show Tendsto (fun n => g (f n)) atTop (𝓝 (g v))
    from ku.congr (fun n => (eq n).symm)) t⟩

include h

lemma tendsto_fee (P Q : Obj E A L) {f : ℕ → Value E} (hf : ∀ n, Reach (f n))
    (k : ∀ t : ℚ, Tendsto (fun n => fee (f n) P Q t) atTop (𝓝 (fee v P Q t))) (t : ℝ) :
    Tendsto (fun n => fee (f n) P Q t) atTop (𝓝 (fee v P Q t)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨q,qa,qb⟩ := exists_rat_btwn (show t - ε/8 < t by linarith)
  filter_upwards [Metric.tendsto_nhds.mp (k q) (ε/2) (by positivity)] with n hn
  have distq : |t - (q : ℝ)| < ε/8 := by rw [abs_of_pos (sub_pos.mpr qb)]; linarith
  rw [Real.dist_eq, abs_lt] at hn ⊢
  have a := abs_le.mp ((hf n).fee_slope P Q t q)
  have b := abs_le.mp (h.fee_slope P Q t q)
  constructor <;> linarith only [distq,a,b,hn]

lemma approx {x y : X A L} (hx : E.Gen x) (hy : E.Gen y)
    {r} (hr : h.d (atom hx) (atom hy) ^ 2 / 2 < r) :
    ∃ d, Aux E d ∧ d x y ^ 2 / 2 < r := by
  let P := atom hx
  let Q := atom hy
  obtain ⟨f,hf,k⟩ := fee_approx_seq P Q h
  have hf' : ∀ n, Reach (f n) := fun n => subset_closure (hf n)
  have lim : Tendsto (fun n => (hf' n).d P Q ^ 2) atTop (𝓝 (h.d P Q ^ 2)) := by
    simp only [d_sq]
    apply Tendsto.const_mul
    refine tendsto_integral_of_dominated_convergence (fee (firstVal E) P Q)
      (fun n => ((hf' n).integrable P Q).aestronglyMeasurable)
      ((reach_first E).integrable ..) ?_ (Eventually.of_forall (h.tendsto_fee P Q hf' k))
    exact fun n => Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg ((hf' n).fee_nonneg ..)]
      exact (hf' n).fee_atom_le ..
  obtain ⟨n,hn⟩ := ((lim.div_const 2).eventually (gt_mem_nhds hr)).exists
  exact ⟨(hf' n).auxD, (hf' n).orbit_aux (hf n), by rw [auxD_atom _ hx hy]; exact hn⟩

end Reach
end Conjectures.Bsd.BookModel.PP

end
end
end FromC02PPAuxiliary

/- C02.PP.Web -/
noncomputable section FromC02PPWeb

section
noncomputable section
namespace Conjectures.Bsd.BookModel.PP

namespace Target
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Layout Obj

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}
variable {E : Env X} [E.Laws]
open Conjectures.Bsd.SeedC03.HeckeWeil.G

abbrev web (E : Env X) [E.Laws] : Web (realm ι τ) where
  Pt a := Space E a.1 a.2
  act g := act g.1 g.2
  ten := tensor
  act_id := act_id
  act_seq _ _ x := act_trans _ _ _ _ x
  act_par _ _ x y := tensor_act _ _ _ _ x y
  act_swap := tensor_swap
  act_assoc := tensor_assoc
  act_unitor := tensor_unit
  act_zero _ := motion_zero ..
  dist_act _ := motion_dist _ _
  ten_zero _ _ := tensor_zero
  dist_ten_r := tensor_dist

instance : Lat (web E) where
  comparison a := inferInstanceAs
    (Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT.Space (Space E a.1 a.2))
  complete a := inferInstanceAs (CompleteSpace (Space E a.1 a.2))
  kit a := LatKit.of (Space E a.1 a.2)
  rate_one _ := (reach_final E).rate_one
  act_inf _ := act_inf _ _
  act_shift _ := motion_shift _ _
  inf_ten := inf_tensor
  sup_ten := sup_tensor
  shift_ten := tensor_shift

instance : AllTight (web E) where
  tight {a} x := BT.tight (X := Space E a.1 a.2) x

lemma average {x y z : ℝ}
    (h : mass (A.sum B) * z = mass A * x + mass B * y) :
    z = mass A / mass (A.sum B) * x + (1 - mass A / mass (A.sum B)) * y := by
  rw [one_sub_div (mass_ne _), show mass (A.sum B) - mass A = mass B by
    rw [mass_sum, add_sub_cancel_left]]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← h]
  exact (mul_div_cancel_left₀ _ (mass_ne _)).symm

def grading (E : Env X) [E.Laws] : Grading (web E) :=
  fun A B b _ =>
    { p := mass A / mass (A.sum B)
      pos := div_pos (mass_pos _) (mass_pos _)
      lt := (div_lt_one (mass_pos _)).mpr (by rw [mass_sum]; exact lt_add_of_pos_right _ (mass_pos _))
      stack := plus b
      proj := left b
      ker := right b
      proj_cont := continuous_left _
      ker_cont := continuous_right _
      stack_zero := plus_zero b
      stack_len := fun _ _ => average (plus_len b ..)
      stack_shift := plus_shift b
      stack_inf := plus_inf b
      join := fun h => (split b _ h).1
      meet := fun h => (split b _ h).2
      mix := fun x x' y y' _ u v => average (plus_mix b x x' y y' u v) }

def point (E : Env X) [E.Laws] : Realizer X (web E) :=
  fun _ _ x => put (letter E x)

lemma point_gen {x : X A L} (hx : E.Gen x) : point E x = put (atom hx) := by
  rw [point, letter_eq hx]

lemma shadow {P : Obj E A L} (s : Spot P) :
    Shadow E (point E) (grading E) (put P) := by
  obtain ⟨_,b,x,hx,rfl⟩ := s.std
  refine ⟨_,b,x,hx,?_⟩
  rw [point_gen hx]
  exact (left_put b ..).symm

lemma packed (P : Obj E A L) : Packed E (point E) (grading E) (put P) := by
  obtain ⟨_,b,Y,s,rfl⟩ := P.restrict
  refine ⟨_,b,put Y,(right_put b ..).symm,shadow s,?_⟩
  change Shadow E (point E) (grading E) (left b (put Y))
  rw [left_put]
  exact shadow (s.project _)

lemma graded (E : Env X) [E.Laws] : Graded E (point E) (grading E) where
  sum b _ _ hx hy := by
    rw [point_gen (hx.sum hy b), point_gen hx, point_gen hy, ← sum_atom _ hx hy]
    exact (plus_put b ..).symm
  dense A L :=
    (densePut (E := E) (A := A) (L := L)).mono
      (show Set.range put ⊆ {z : Space E A L | Packed E (point E) (grading E) z}
       from by rintro _ ⟨P,rfl⟩; exact packed P)

lemma actsThrough (E : Env X) [E.Laws] : ActsThrough X (web E) := by
  intro u L hu A B M g h e r
  change ∀ x : Space E A L, act g r x = act h r x
  refine extend₁ (isClosed_eq (continuous_act ..) (continuous_act ..)) ?_
  intro P
  rw [act_put, act_put]
  exact congrArg (fun Q => put (Obj.rel r Q)) (germ u hu P g h e)

lemma controlled (E : Env X) [E.Laws] : Controlled E (point E) := by
  intro A B Z L M N y z hy hz f g k w
  rw [point_gen hy]
  let d (a : (A.prod B).Gate (A.prod B)) (x : Space E A L) :=
    dist (tensor x (put (atom hy))) (act a (.refl _) (tensor x (put (atom hy))))
  have c a : Continuous (d a) :=
    (continuous_tensor continuous_id continuous_const).dist
      ((continuous_act ..).comp (continuous_tensor continuous_id continuous_const))
  change ∀ x, d g x ≤ (k : ℝ) * d f x
  refine extend₁ (isClosed_le (c _) (continuous_const.mul (c _))) ?_
  intro P
  simp only [d, tensor_put, act_put, dist_put]
  exact (reach_final E).d_sim P hy hz w

open Mark

lemma works (E : Env X) [E.Laws] [LooseData (web E)]
    (hw : LooseWindow (web E)) (hf : FuseMix (web E))
    (hs : ∀ (I : Slots) {A L} (x : I → X A L), (∀ j, E.Gen (x j)) →
      E.Gen (X.stack I x) ∧ point E (X.stack I x) = lstk I (fun j => point E (x j)))
    (hm : ∀ (I : Slots) {A L} (g : I.GLQ) {x : X (arrayRows I A) L}, E.Gen x →
      E.Gen (X.mix I g x) ∧ point E (X.mix I g x) = lmix I (A := row A L) g (point E x)) :
    Works E (point E) where
  window := hw
  fuseMix := hf
  actsThrough := actsThrough E
  origin A L := by rw [point_gen (Env.Laws.gen_o ..), origin, put_zero]
  mono hx hy h := by
    rw [point_gen hx, point_gen hy]
    exact put_mono (atom_mono hx hy h)
  lift hx t := by rw [point_gen (hx.lift t), point_gen hx, ← lift_atom, put_lift]
  ten hx hy := by
    rw [point_gen (hx.ten hy), point_gen hx, point_gen hy, ← ten_atom hx hy]
    exact (tensor_put ..).symm
  gate g r _ hx := by
    rw [point_gen ((hx.gate g).rel r), point_gen hx]
    exact ((act_put g r _).trans (congrArg put (move_atom (.gate g) r hx))).symm
  gen_stack I _ _ x hx := (hs I x hx).1
  stack I _ _ x hx := (hs I x hx).2
  gen_mix I _ _ g _ hx := (hm I g hx).1
  mix I _ _ g _ hx := (hm I g hx).2
  length hx := by
    rw [point_gen hx]
    exact (put_len _).trans ((regular_final E).atom_eq hx)
  gap hx hy t := by
    rw [point_gen hx, point_gen hy, ← first_δ hx hy]
    refine ((reach_final E).call_map (atom hx) (atom hy) t).trans_le ?_
    rw [lift_atom]
    exact (reach_final E).δ_atom ..
  approx hx hy _ hr := by
    rw [point_gen hx, point_gen hy] at hr
    exact (reach_final E).approx hx hy hr
  graded := ⟨grading E, graded E⟩
  controlled := controlled E

end Target
end Conjectures.Bsd.BookModel.PP

end
end
end FromC02PPWeb
