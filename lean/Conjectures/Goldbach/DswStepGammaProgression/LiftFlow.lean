import Conjectures.Goldbach.DswStepGammaProgression.Holes

noncomputable section
open Finset GammaDwork Equiv
open scoped Classical
namespace GpFruit.Stage
open Nuclear Nuclear.Cube Nuclear.Cube.Flat GammaProg GammaProg.Stairs GammaProg.Joint
open Interior Silent.Tate Digits
open Nuclear.Cube.Bridge (Letters heights measure)
variable {p t d l : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B]
variable (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (S : Stage p B)

variable {n m : ℕ} {S D H : Stage p B} {π τ : Perm (Option B)} {I : Finset (Option B)}

variable [LinearOrder (Option B)] (hp : 2 ≤ p) [NeZero n]

variable {A} (e : A ≃ Fin d ⊕ Fin l)

open Block
variable {φ : Sheet p A B 0 →L[ℂ_[p]] ℂ_[p]} {z : ℂ_[p]}

def bottomValue (S : Stage p B) (φ : Sheet p A B 0 →L[ℂ_[p]] ℂ_[p]) :
    Dual p (storey hb S e).W :=
  φ.comp ((Flat.get (origin (Option B))).comp ((storey hb S e).get 0))

lemma floor_walk (T : Tower p) (f : T.Walk) (x : Sp p T.W) :
    T.get 0 (T.down f x) = f 0 (T.get 1 x) := by
  rw [Tower.down,Tower.fold,sum_apply,map_sum,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · exact pull_push T.X 0 _
  intro i _ hi
  exact pull_push_other T.X hi _

lemma Direct.lower_vanish (hf : Direct e hb S φ) (x : Rank.Tate.Ball p (Room A B 1)) :
    φ (Flat.get (origin (Option B)) ((still e hb S).lower 0 x)) = 0 := by
  erw [Data.lower_apply (still e hb S) (origin (Option B)) x,map_sum]
  refine sum_eq_zero fun i _ => ?_
  erw [Data.edge_out _ _ _ (show i ∉ (origin (Option B)).val by simp [origin]),map_smul]
  apply smul_eq_zero.mpr
  right
  exact hf.2 i _

omit [LinearOrder (Option B)] in
lemma Direct.project_value (hf : Direct e hb S φ) (x : Sheet p A B 0) :
    φ (project e p B 0 x) = φ x := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply hf.1
  rw [map_sub,project_idem,sub_self]

lemma Direct.delta_value (hf : Direct e hb S φ)
    (x : Rank.Tate.Ball p (Room A B 1)) :
    φ (Flat.get (origin (Option B)) ((Deformed.family hb S e 0).lower 0 x)) =
      φ (Flat.get (origin (Option B)) (Deformed.delta hb S e 0 x)) := by
  have ha := Direct.lower_vanish hb e hf x
  let f := φ.comp (Flat.get (origin (Option B)))
  exact (show f ((Deformed.family hb S e 0).lower 0 x) = f (Deformed.delta hb S e 0 x) by
    erw [Deformed.delta,sub_apply,map_sub f]
    exact (congrArg (fun z => f ((Deformed.family hb S e 0).lower 0 x) - z) ha |>.trans (sub_zero _)).symm)

lemma Direct.bottom (hf : Direct e hb S φ) (hn : φ ≠ 0) :
    (Deformed.ladder hb S e).frame.TestAt (bottomValue hb e S φ) := by
  let T := storey hb S e
  let C := Deformed.ladder hb S e
  let o := origin (Option B)
  constructor
  · intro x
    change φ (Flat.get o (T.get 0 (T.diag C.R x))) = φ (Flat.get o (T.get 0 x))
    rw [T.get_diag]
    change φ (Flat.get o ((Deformed.family hb S e 0).fullProj 0 _)) = _
    erw [Data.project (Deformed.family hb S e 0) o]
    exact Direct.project_value hb e hf _
  · intro x
    change φ (Flat.get o (T.get 0 (T.diag T.signMap x))) = _
    rw [T.get_diag,Tower.signMap,smul_apply,pow_zero,one_smul,one_apply_eq_self]
    rfl
  · intro x
    change φ (Flat.get o (T.get 0 (T.down C.D x))) = φ (Flat.get o (T.get 0 (T.down C.A x)))
    rw [floor_walk,floor_walk]
    exact Direct.delta_value hb e hf _
  · obtain ⟨x,hx⟩ : ∃ x, φ x ≠ 0 := by
      by_contra! he
      exact hn (ContinuousLinearMap.ext he)
    refine ⟨T.join 0 (put o x),T.down_zero _ _,T.down_zero _ _,?_⟩
    change φ (Flat.get o (Block.pull T.X 0 (Block.push T.X 0 (put o x)))) ≠ 0
    erw [pull_push T.X 0,Flat.get_put o]
    exact hx

lemma flow_get (h : Steps S S n 1) (a : ℂ_[p]) (t : ℕ) (x : Sp p (storey hb S e).W) :
    (storey hb S e).get t ((flow hb hp e h).atPoint a x) =
      ((sOp hb hp e h.move t).atPoint a) ((storey hb S e).get t x) := by
  let T := storey hb S e
  let f : T.Top := fun t => (sOp hb hp e h.move t).atPoint a
  have he : (flow hb hp e h).atPoint a = T.diag f := by
    apply T.ext
    intro u y
    rw [T.diag_at]
    exact T.packed_eval (sOp hb hp e h.move) a u y
  rw [he,T.get_diag]

lemma bottom_flow (h : Steps S S n 1) (x : Rank.Tate.Ball p (Room A B 0)) :
    Flat.get (origin (Option B)) ((shelfOp A hb hp h.move 0).atPoint 1 x) =
    transfer A hp hb S S n 1 0 ∅ (Flat.get (origin (Option B)) x) := by
  have he := shelf_move A hb hp h 1 0
  rw [teichLift_one,one_pow,shrink_one] at he
  rw [he]
  have hh := (ride hp hb A S S n 1).move (origin (Option B)) x
  rw [origin_eq (facePerm _ _ _)] at hh
  exact hh

lemma bottom_eigen (h : Steps S S n 1)
    (he : ∀ x, φ (transfer A hp hb S S n 1 0 ∅ x) = z * φ x) :
    (flow hb hp e h).Eigen (bottomValue hb e S φ) z := by
  intro x
  change φ (Flat.get _ ((storey hb S e).get 0 ((flow hb hp e h).atPoint 1 x))) = _
  rw [flow_get]
  exact (congrArg φ (bottom_flow hb hp h ((storey hb S e).get 0 x))).trans (he _)

lemma main_estimate [LinearOrder A] {r s : ℕ} (e' : A ≃ Fin d ⊕ Fin (r-d))
    (hr : Fintype.card B + 1 ≤ r) (hd : d < Fintype.card B)
    (hc₀ : S.Past) (h : Steps S S n 1) (hf : Direct e' hb S φ) (hn : φ ≠ 0)
    (he : ∀ x, φ (transfer A hp hb S S n 1 0 ∅ x) = z * φ x) (hz : z ≠ 0)
    {R : ℝ} (hs : 1 ≤ R) (hq : (p:ℝ)^n = R^2)
    {Y : ℕ → Bar p → ℤ}
    (hc : Orbit.Controlled Y (Deformed.ladder hb S e').frame (flow hb hp e' h) n s R)
    (ι : ℂ_[p] ≃+* ℂ) : ‖ι z‖ ≤ R^s :=
  Orbit.amplify Y (NeZero.pos n) (flow_morph hb hp e' h) (flow_rule hb hp e' h)
    (Deformed.prepared hb S e' hc₀ hr hd) (Direct.bottom hb e' hf hn) (bottom_eigen hb hp e' h he) hz hs hq hc ι

end GpFruit.Stage
namespace GammaProg.Interior.Tower
open GpFruit.Nuclear GpFruit.Nuclear.Block Joint
variable {p : ℕ} [Fact p.Prime] (T : Tower p)

lemma whole (x : Sp p T.W) :
    (∑ t ∈ range (T.N+1), T.join t (T.get t x)) = x := by
  have hh : T.diag (fun _ => 1) = 1 := by
    apply T.ext
    intro t v
    rw [T.diag_at,one_apply_eq_self,one_apply_eq_self]
  have hh' := DFunLike.congr_fun hh x
  simp only [diag,fold,sum_apply,ContinuousLinearMap.comp_apply,one_apply_eq_self] at hh'
  exact hh'

lemma components (U : Endo p T.W) (h : IsNuclear U) :
    nuclearTrace U = ∑ i ∈ range (T.N+1), nuclearTrace (((T.get i).comp U).comp (T.join i)) := by
  let g (i) := (T.join i).comp ((T.get i).comp U)
  have hg (i) : IsNuclear (g i) := (h.comp_left _).comp_left _
  have he : ∑ i ∈ range (T.N+1), g i = U := by
    apply ContinuousLinearMap.ext
    intro x
    rw [sum_apply]
    exact T.whole (U x)
  exact (congrArg nuclearTrace he.symm).trans ((trace_sum _ g hg).trans
    (sum_congr rfl fun i _ => (nuclearTrace_comp_comm (h.comp_left (T.get i)) (T.join i)).symm))

lemma terms (U : Endo p T.W) (h : IsNuclear U) (P : T.Top) :
    nuclearTrace (T.sign * T.diag P * U) =
    ∑ i ∈ range (T.N+1), (-1:ℂ_[p])^i *
      nuclearTrace ((P i).comp (((T.get i).comp U).comp (T.join i))) := by
  rw [T.components (T.sign * T.diag P * U) (h.comp_left (T.sign * T.diag P))]
  apply sum_congr rfl
  intro i _
  rw [← nuclearTrace_smul]
  congr 1
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.comp_apply,mul_apply_eq_comp,sign,T.get_diag,signMap,smul_apply,
    one_apply_eq_self]
end GammaProg.Interior.Tower

end


noncomputable section
open Finset GammaDwork Equiv
open scoped Classical
namespace GpFruit.Stage
open Nuclear Nuclear.Cube Nuclear.Cube.Flat GammaProg GammaProg.Stairs GammaProg.Joint
open Interior Silent.Tate Digits
open Nuclear.Cube.Bridge (Letters heights measure)
variable {p t d l : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B]
variable (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (S : Stage p B)

variable {n m : ℕ} {S D H : Stage p B} {π τ : Perm (Option B)} {I : Finset (Option B)}

variable [LinearOrder (Option B)] (hp : 2 ≤ p) [NeZero n]

variable {A} (e : A ≃ Fin d ⊕ Fin l)

open Block
variable {j : ℕ} (h : Steps S S n 1) (a : Bar p)

lemma face_read (I : Face (Option B) t) (x : Sp p (storey hb S e).W) :
    Flat.get I ((storey hb S e).get t ((flow hb hp e h).atPoint (teichLift p a) x)) =
      transfer A hp hb (S.shrink a) (S.shrink (a^(p^n))) n 1 t I.val
        (Flat.get I ((storey hb S e).get t x)) := by
  rw [flow_get]
  let R := ride hp hb A (S.shrink a) (S.shrink (a^(p^n))) n 1
  have hf : facePerm R.π t I = I := by
    apply Subtype.ext
    ext i
    exact Digits.mem_send 1 I.val i
  have hm := R.move I ((storey hb S e).get t x)
  rw [hf] at hm
  erw [sOp,shelf_move A hb hp h a t]
  exact hm

omit [LinearOrder (Option B)] [NeZero n] in
include h in
lemma shifted_steps (hj : 1 ≤ j) :
    Steps (S.shrink a) (S.shrink (a^((p^n)^j))) (n*j) 1 := by
  have he := (h.repeat hj).shrink a
  rw [one_pow,pow_mul] at he
  exact he

lemma face_sample (I : Face (Option B) t) (x : Sp p (storey hb S e).W) (hj : 1 ≤ j) :
    Flat.get I ((storey hb S e).get t ((flow hb hp e h).sampled (p^n) (teichLift p a) j x)) =
      transfer A hp hb (S.shrink a) (S.shrink (a^((p^n)^j))) (n*j) 1 t I.val
        (Flat.get I ((storey hb S e).get t x)) := by
  induction j,hj using Nat.le_induction with
  | base =>
    rw [Family.sampled,Family.sampled,pow_zero,pow_one,mul_one,pow_one,Nat.mul_one]
    exact face_read hb hp e h a I x
  | succ j hj ih =>
    let _ : NeZero j := ⟨Nat.ne_of_gt hj⟩
    have hc := transfer_comp A hp hb (shifted_steps h a hj).move
      (h.shrink (a^((p^n)^j))).move I.property
    have hs : send (1 : Perm (Option B)) I.val = I.val := by
      ext i
      exact Digits.mem_send 1 I.val i
    rw [hs,one_mul,← pow_mul,← pow_succ] at hc
    rw [Family.sampled,mul_apply_eq_comp,← teichLift_pow,face_read]
    erw [ih,Nat.mul_succ,hc,← pow_mul a,← pow_succ]
    rfl

variable [NeZero j]
lemma sample_stage (g : Steps (S.shrink a) (S.shrink a) (n*j) 1) (ha : a^((p^n)^j) = a) (t : ℕ) :
    let T := storey hb S e
    ((T.get t).comp ((flow hb hp e h).sampled (p^n) (teichLift p a) j)).comp (T.join t) =
      (cube e hp hb g).fullOp t := by
  let T := storey hb S e
  let C := cube e hp hb g
  apply ContinuousLinearMap.ext
  intro x
  apply Flat.ext
  intro I
  have hm := C.move I x
  have hf : facePerm C.π t I = I := by
    apply Subtype.ext
    ext i
    exact Digits.mem_send 1 I.val i
  rw [hf] at hm
  have he := face_sample hb hp e h a I (T.join t x) (NeZero.pos j)
  rw [ha] at he
  have hy : (storey hb S e).get t (T.join t x) = x := pull_push T.X t _
  erw [hy] at he
  exact he.trans hm.symm

theorem flow_trace (g : Steps (S.shrink a) (S.shrink a) (n*j) 1) (ha : a^((p^n)^j) = a) :
    Interior.signed (Deformed.ladder hb S e).frame (flow hb hp e h) (p^n) j (teichLift p a) =
      (cube e hp hb g).alternating 1 := by
  let T := storey hb S e
  let C := cube e hp hb g
  let U := (flow hb hp e h).sampled (p^n) (teichLift p a) j
  have hn : IsNuclear U := Family.sampled_nuclear _ _ _ (NeZero.pos j)
  refine (T.terms U hn (Deformed.ladder hb S e).R).trans ?_
  refine sum_congr rfl fun i _ => congrArg ((-1:ℂ_[p])^i * ·) ?_
  have hh := C.trace_level i (le_refl 1)
  rw [pow_one] at hh
  refine Eq.trans ?_ hh
  have he := sample_stage hb hp e h a g ha i
  exact congrArg (fun M => nuclearTrace (((Deformed.ladder hb S e).R i).comp M)) he

end GpFruit.Stage
end


noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
open Joint Interior
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b] {α β : Fin m → Bar p}

theorem periodic_split (h : Regular b 1 α β) (hd : d ≤ n) :
    Orbit.PeriodicSum (signal b n d 1 α β) := by
  obtain ⟨g,hg,hs,hr,a,_,hv⟩ := h.polys (base p b) (base_card p b) n
  obtain ⟨hm,he⟩ := mem_mon_iff.mp hg
  have hi := Orbit.periodic (RingEquiv.refl _) (NeZero.pos b) hm a n d
  apply (hi.mult ((-1)^m * (-1)^d)).congr
  intro j hj
  simp only [signal_eq hs hd hr hv 1 hj,map_one,Units.val_one,one_pow,one_mul]

lemma rotate_trace {I A : Type} [Fintype A] {w : I → PosReal} {Q : ℕ}
    {F : Frame p w} {X : Family p w A} (h : F.Morph Q X.atPoint)
    (a : Bar p) (hj : 1 ≤ j) (ha : a^(Q^j) = a) :
    Interior.signed F X Q j (teichLift p (a^Q)) = Interior.signed F X Q j (teichLift p a) := by
  obtain _|k := j
  · omega
  let x := teichLift p a
  let M := X.atPoint x
  let P := F.G * F.R
  have hc : P * M = M * P := by
    apply ContinuousLinearMap.ext
    intro y
    simp only [P,M,x,mul_apply_eq_comp,h.sign,h.proj]
  have hx : (x^Q)^(Q^k) = x := by
    rw [← pow_mul,← pow_succ',show x = teichLift p a from rfl,← teichLift_pow,ha]
  have hv := Frame.sample_add X x Q 1 k
  have h1 : X.sampled Q x 1 = M := by
    rw [Family.sampled,Family.sampled,pow_zero,pow_one,mul_one]
  rw [Nat.add_comm,pow_one,h1] at hv
  rw [Interior.signed,Interior.signed,teichLift_pow]
  change nuclearTrace (P * X.sampled Q (x^Q) (k+1)) = nuclearTrace (P * X.sampled Q x (k+1))
  rw [hv,Family.sampled,hx,← mul_assoc,hc,mul_assoc,← mul_assoc P]
  exact nuclearTrace_comp_comm (X.at_nuc x) _

def ray (b n d : ℕ) [NeZero b] (α β : Fin m → Bar p) (j : ℕ) (a : Bar p) :=
  signal b n d 1 α (fun i => a * β i) j

lemma dilate (h : Regular b 1 α β) {a : Bar p} (ha : a ∈ Orbit.fieldSet p b j) (hz : a ≠ 0)
    [NeZero j] : Regular (b*j) 1 α (fun i => a * β i) := by
  have hf := h.power j
  rw [one_pow] at hf
  have he := (Orbit.field_mem (NeZero.pos b) (NeZero.pos j)).mp ha
  rw [← pow_mul] at he
  refine ⟨hf.distinct,hf.roots,fun i => ?_,fun i => mul_ne_zero hz (hf.units i)⟩
  rw [mul_pow,he,hf.values]

lemma ray_period (h : Regular b 1 α β) (hd : d ≤ n) {a : Bar p}
    (ha : a ∈ Orbit.fieldSet p b j) (hz : a ≠ 0) (hj : 1 ≤ j) :
    Orbit.PeriodicSum (fun i => ray b n d α β (j*i) a) := by
  let _ : NeZero j := ⟨Nat.ne_of_gt hj⟩
  apply (periodic_split (dilate h ha hz) hd).congr
  intro i hi
  let _ : NeZero i := ⟨Nat.ne_of_gt hi⟩
  rw [ray,signal_pos,signal_pos,one_pow,one_pow]
  congr 1
  simp [Nat.mul_assoc]

variable {x y : Fin (t+1) → Bar p}
variable [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))]
variable (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t)) (h : Regular b 1 x y)

omit [LinearOrder (Option (Fin t))] in
lemma straight : Stage.Steps (place h.distinct y 0) (place h.distinct y 0) b 1 := by
  have hh := place_cycle h.based
  rw [show rotate (1 : Perm (Fin (t+1))) = 1 by ext i; simp [rotate,permCongr_apply]] at hh
  exact hh

omit [LinearOrder (Positions n d)] in
lemma same_cube {r : ℕ} [NeZero r] {S T : Stage p (Fin t)} {π τ : Perm (Option (Fin t))}
    (g : Stage.Steps S S r π) (f : Stage.Steps T T r τ) (he : S = T) (htau : π = τ) :
    (Stage.cube (Equiv.refl (Positions n d)) hp ht g).alternating 1 =
      (Stage.cube (Equiv.refl (Positions n d)) hp ht f).alternating 1 := by
  subst T τ
  rfl

lemma straight_eq {r : ℕ} [NeZero r] (hr : Regular r 1 x y)
    (hd : d < t) (hn : d < n) :
    (Stage.cube (Equiv.refl (Positions n d)) hp ht (straight hr)).alternating 1 =
      (measured r n d 1 x y:ℂ_[p]) := by
  have hh := projected_cycle hp ht hn hr.based (restored p hd) 1
  refine (same_cube hp ht (straight hr) (place_cycle hr.based) rfl
    (by ext i; simp [rotate,permCongr_apply])).trans ?_
  rw [hr.projected hp hn]
  have hs : sign p (1 : Perm (Fin (t+1))) n = 1 := by simp [sign,Marked.twist]
  rw [hs,one_mul]
  simpa only [Nat.mul_one,one_pow] using hh

omit [LinearOrder (Option (Fin t))] [NeZero b] in
lemma shrink_place (a : Bar p) :
    (place h.distinct y 0).shrink a = place h.distinct (fun i => a * y i) 0 := by
  have he : (fun i => a*(place h.distinct y 0).β i) =
      (place h.distinct (fun i => a*y i) 0).β := by
    funext i
    simp [place,values]
  unfold Stage.shrink
  rw [he]
  rfl

abbrev wholeFrame (n d : ℕ) [LinearOrder (Positions n d)] :=
  (Stage.Deformed.ladder ht (place h.distinct y 0) (Equiv.refl (Positions n d))).frame

abbrev wholeFlow (n d : ℕ) [LinearOrder (Positions n d)] :=
  Stage.flow ht hp (Equiv.refl (Positions n d)) (straight h)

lemma realize_ray (hd : d < t) (hn : d < n) {a : Bar p} (hj : 1 ≤ j)
    (ha : a ∈ Orbit.fieldSet p b j) (hz : a ≠ 0) :
    Interior.signed (wholeFrame ht h n d) (wholeFlow hp ht h n d) (p^b) j (teichLift p a) =
      (ray b n d x y j a : ℂ_[p]) := by
  let _ : NeZero j := ⟨Nat.ne_of_gt hj⟩
  have hf := (Orbit.field_mem (NeZero.pos b) hj).mp ha
  have hg := Stage.shifted_steps (straight h) a hj
  rw [hf] at hg
  refine (Stage.flow_trace ht hp (Equiv.refl (Positions n d)) (straight h) a hg hf).trans ?_
  rw [ray,signal_pos,one_pow]
  have hw := dilate h ha hz
  exact (same_cube hp ht hg (straight hw) (shrink_place h a) rfl).trans (straight_eq hp ht hw hd hn)

open Function
include hp ht h in
lemma ray_tested (hd : d < t) (hn : d < n) (D : ℕ) :
    Orbit.Tested (ray b n d x y) b D := by
  refine ⟨?_,fun j hj a ha hz => ray_period h hn.le ha hz.1 hj⟩
  intro j hj a ha hz i
  have hh := (Orbit.field_period (NeZero.pos b) hj a).mp ha
  have hr (k : ℕ) : (Orbit.step b)^[k] a ∈ Orbit.fieldSet p b j :=
    (Orbit.field_period (NeZero.pos b) hj _).mpr (hh.apply_iterate k)
  have hs (k : ℕ) := ((Orbit.active_iter b D k a).mpr hz).1
  induction i with
  | zero => rfl
  | succ i ih =>
    refine Eq.trans ?_ ih
    apply Int.cast_injective (α:=ℂ_[p])
    rw [← realize_ray hp ht h hd hn hj (hr (i+1)) (hs _),
      ← realize_ray hp ht h hd hn hj (hr i) (hs _),iterate_succ_apply']
    exact rotate_trace (Stage.flow_morph ht hp (Equiv.refl (Positions n d)) (straight h)) _ hj
      ((Orbit.field_mem (NeZero.pos b) hj).mp (hr i))

def SparseRay (b n d s : ℕ) [NeZero b] (x y : Fin m → Bar p) (R : ℝ) :=
  ∃ (N H : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ j : ℕ, N ≤ j → 1 ≤ j →
    ∃ bad : Finset (Bar p), bad.card ≤ H ∧ ∀ a ∈ Orbit.fieldSet p b j,
      a ≠ 0 → a ∉ bad → |(ray b n d x y j a : ℝ)| ≤ M*(R^s)^j

lemma orbit_avoids {H D : ℕ} (hd : H.factorial ∣ D) (hj : 1 ≤ j)
    {a : Bar p} (ha : a ∈ Orbit.fieldSet p b j) (hz : Orbit.active b D a)
    (bad : Finset (Bar p)) (hb : bad.card ≤ H) :
    ∃ k, (Orbit.step b)^[k] a ∉ bad := by
  have hh := (Orbit.field_period (NeZero.pos b) hj a).mp ha
  let m := minimalPeriod (Orbit.step b) a
  have hm : 0 < m := hh.minimalPeriod_pos hj
  by_contra! hc
  have he : m ≤ bad.card := by
    let f : ℕ → Bar p := fun i => (Orbit.step b)^[i] a
    have hi : Set.InjOn f (range m : Set ℕ) :=
      iterate_injOn_Iio_minimalPeriod.mono (by intro i h;exact mem_range.mp h)
    have hs : (range m).image f ⊆ bad := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact hc i
    simpa only [card_image_of_injOn hi,card_range] using card_le_card hs
  have hv : IsPeriodicPt (Orbit.step b) D a :=
    isPeriodicPt_iff_minimalPeriod_dvd.mpr ((Nat.dvd_factorial hm (he.trans hb)).trans hd)
  rw [IsPeriodicPt,IsFixedPt,Orbit.step_iter] at hv
  exact hz.2 hv

lemma ray_controlled (hd : d < t) (hn : d < n) {R : ℝ} (hg : SparseRay b n d s x y R) :
    Orbit.Controlled (ray b n d x y) (wholeFrame ht h n d) (wholeFlow hp ht h n d) b s R := by
  obtain ⟨N,H,M,hm,hg⟩ := hg
  refine ⟨(N+1)*H.factorial,Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _),M,hm,?_⟩
  intro D hD hdv
  have hf := ray_tested hp ht h hd hn D
  refine ⟨hf,fun j hj _ a ha hz => realize_ray hp ht h hd hn hj ha hz.1,?_⟩
  intro j hj h a ha hz
  have hn' := Nat.le_of_dvd hj ((dvd_mul_right (N+1) H.factorial).trans (hdv.trans h))
  obtain ⟨bad,hh,hu⟩ := hg j (by omega) hj
  obtain ⟨k,hk⟩ := orbit_avoids ((dvd_mul_left H.factorial (N+1)).trans hdv) hj ha hz bad hh
  rw [← hf.invariant j hj a ha hz k]
  exact hu _ ((Orbit.field_period (NeZero.pos b) hj _).mpr
    (((Orbit.field_period (NeZero.pos b) hj a).mp ha).apply_iterate k))
      ((Orbit.active_iter b D k a).mpr hz).1 hk

variable {τ : Perm (Fin (t+1))} {D : ℕ} [NeZero D]
variable {r : Finset ℂ_[p]} {u v : ℂ_[p] → ℕ} {z : ℂ_[p]}
include hp ht in
theorem positive_weight (hr : Regular b τ x y)
    (hd : d < t) (hn : t+1 ≤ n) (hD : τ^D = 1)
    (hd₀ : PowerData (signal b n d τ x y) r u v) (hz : z ∈ r) (ha : 0 < u z)
    (hw : Limited p b (n-(t+1)) z)
    {R : ℝ} (hs : 1 ≤ R) (hq : (p:ℝ)^b = R^2)
    (hg : SparseRay (b*D) n d (n-(t+1)) x y (R^D))
    (ι : ℂ_[p] ≃+* ℂ) : ‖ι z‖ ≤ R^(n-(t+1)) := by
  obtain ⟨φ,hφ,hf,he⟩ := to_witness hp ht hr hd hn hD hd₀ hz ha hw
  have h' := hr.power D
  rw [hD] at h'
  have hq' : (p:ℝ)^(b*D) = (R^D)^2 := by rw [pow_mul,hq,← pow_mul,Nat.mul_comm 2 D,pow_mul]
  have hres := Stage.main_estimate ht hp (Equiv.refl (Positions n d))
    (r:=n) (by simpa) (by simpa) (prior_stage hr) (straight h') hf hφ he (pow_ne_zero D hw.ne)
    (one_le_pow₀ hs) hq' (ray_controlled hp ht h' hd (by omega) hg) ι
  rw [map_pow,norm_pow,← pow_mul R D,Nat.mul_comm D,pow_mul] at hres
  have h₀ := zero_le_one.trans hs
  exact le_of_pow_le_pow_left₀ (NeZero.ne D) (by positivity) hres

end GammaProg.Labels
end


noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
open Joint Interior
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b] {α β : Fin m → Bar p}

namespace Invert
variable {x y : Fin (t+1) → Bar p} {a : Bar p}
variable {I : Type} [Fintype I] {σ : Perm I}

def nodes (x : Fin (t+1) → Bar p) (i : Fin (t+1)) := (x i - x 0)⁻¹

def coeff (x y : Fin (t+1) → Bar p) (n : ℕ) (a : Bar p) (i : Fin (t+1)) :=
  if i = 0 then (a*y 0)⁻¹ else (-nodes x i)^n * y i / y 0

omit [NeZero b] in
lemma split (h : Regular b 1 x y) (ha : a^(p^b) = a) (hz : a ≠ 0) :
    Regular b 1 (nodes x) (coeff x y n a) := by
  have hx (i) : x i^(p^b) = x i := (h.roots i).symm
  have hy (i) : y i^(p^b) = y i := (h.values i).symm
  have hu (i) : nodes x i ^ (p^b) = nodes x i := by
    rw [nodes,inv_pow,sub_pow_char_pow,hx,hx]
  refine ⟨fun i j e => h.distinct (sub_left_inj.mp (inv_injective e)),
    fun i => (hu i).symm,fun i => ?_,fun i => ?_⟩
  · change coeff x y n a i = _
    rw [coeff]
    split
    · rw [inv_pow,mul_pow,ha,hy]
    rw [div_pow,mul_pow,hy,hy,← pow_mul,Nat.mul_comm n,pow_mul,← zero_sub (nodes x i),sub_pow_char_pow,zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),hu]
  rw [coeff]
  split
  · exact inv_ne_zero (mul_ne_zero hz (h.units 0))
  rename_i hi
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr
    (inv_ne_zero (sub_ne_zero.mpr (h.distinct.ne hi))))) (h.units i)) (h.units 0)

def turn (h : Regular b 1 x y) (u : Descent.V σ p b) : Descent.V σ p b :=
  ⟨fun i => (u.val i - x 0)⁻¹,fun i => by
    rw [inv_pow,sub_pow_char_pow,← h.roots,← u.property];rfl⟩

def undo (h : Regular b 1 x y) (u : Descent.V σ p b) : Descent.V σ p b :=
  ⟨fun i => (u.val i)⁻¹ + x 0,fun i => by
    rw [add_pow_char_pow,inv_pow,← h.roots,← u.property];rfl⟩

omit [NeZero b] in
lemma at_zero (h : Regular b 1 x y) (u : Descent.V σ p b) :
    (∏ i, ((turn h u).val i - nodes x 0)) = (∏ i, (u.val i - x 0))⁻¹ := by
  simp [turn,nodes,prod_inv_distrib]

omit [NeZero b] in
lemma away (h : Regular b 1 x y) (u : Descent.V σ p b)
    (hu : (∏ i, (u.val i - x 0)) ≠ 0) {j : Fin (t+1)} (hj : j ≠ 0) :
    (∏ i, ((turn h u).val i - nodes x j)) =
      (-nodes x j)^Fintype.card I * (∏ i, (u.val i - x j)) / (∏ i, (u.val i - x 0)) := by
  have hj' := sub_ne_zero.mpr (h.distinct.ne hj)
  have he (i : I) : (turn h u).val i - nodes x j =
      -nodes x j * (u.val i - x j) / (u.val i - x 0) := by
    have hi := (prod_ne_zero_iff.mp hu) i (mem_univ _)
    change (u.val i - x 0)⁻¹ - (x j - x 0)⁻¹ = -(x j - x 0)⁻¹ * _ / _
    field_simp
    ring
  simp_rw [he,prod_div_distrib,prod_mul_distrib,prod_const,card_univ]

lemma good (h : Regular b 1 x y) (hz : a ≠ 0) (u : Descent.V σ p b) :
    u ∈ Table.words σ b x (fun i => a*y i) ↔
    turn h u ∈ Table.words σ b (nodes x) (coeff x y (Fintype.card I) a) := by
  have hf (j : Fin (t+1)) (hj : j ≠ 0) (hu : (∏ i, (u.val i - x 0)) = a*y 0) :
      ((∏ i, ((turn h u).val i - nodes x j)) = coeff x y (Fintype.card I) a j) ↔
      (∏ i, (u.val i - x j)) = a*y j := by
    have hj' := inv_ne_zero (sub_ne_zero.mpr (h.distinct.ne hj))
    have hc : (-nodes x j)^Fintype.card I ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hj')
    have hy := h.units 0
    rw [away h u (hu.trans_ne (mul_ne_zero hz hy)) hj,hu,coeff,ite_eq_right hj]
    rw [div_eq_iff (mul_ne_zero hz hy)]
    have he (c : Bar p) : c * y j / y 0 * (a*y 0) = c * (a*y j) := by field_simp
    rw [he,mul_right_inj' hc]
  simp only [Table.words,Toric.Table.words,mem_filter,mem_univ,true_and]
  constructor
  · intro H j
    by_cases hj : j = 0
    · subst j
      rw [at_zero h u,H 0,coeff,ite_eq_left rfl]
    exact (hf j hj (H 0)).mpr (H j)
  intro H j
  have hu := H 0
  rw [at_zero h u,coeff,ite_eq_left rfl,inv_inj] at hu
  by_cases hj : j = 0
  · subst j;exact hu
  exact (hf j hj hu).mp (H j)

lemma count (h : Regular b 1 x y) (hz : a ≠ 0) (σ : Perm I) :
    (Table.words σ b x (fun i => a*y i)).card =
    (Table.words σ b (nodes x) (coeff x y (Fintype.card I) a)).card := by
  apply card_bij (fun u _ => turn h u)
  · exact fun u hu => (good h hz u).mp hu
  · intro u _ v _ he
    apply Subtype.ext
    funext i
    exact sub_left_inj.mp (inv_injective (congrArg (fun z : Descent.V σ p b => z.val i) he))
  intro u hu
  have he : turn h (undo h u) = u := by
    apply Subtype.ext
    funext i
    simp [turn,undo]
  exact ⟨undo h u,(good h hz _).mpr (he.symm ▸ hu),he⟩

lemma transport (h : Regular b 1 x y) (hz : a ≠ 0) (hd : d ≤ n) :
    measured b n d 1 x (fun i => a*y i) =
    measured b n d 1 (nodes x) (coeff x y n a) := by
  have hh : ordered b n d x (fun i => a*y i) = ordered b n d (nodes x) (coeff x y n a) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [count h hz, Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Nat.add_sub_of_le hd]
  rw [measured,measured,hh]

open GpFruit.Weak
abbrev ix (t : ℕ) := (finSuccEquiv t).symm

lemma estimate (h : Regular b 1 x y) (o : Rows n d) (ht : 2 ≤ t) (hn : t < n) (hd : d < t)
    (h9 : 9 ≤ p^b) (hq : 2*(t+1) ≤ p^b)
    (hr : regular n d 1 (p^b) (x ∘ ix t) (y ∘ ix t)) :
    |(measured b n d 1 x y:ℝ)| ≤ amplitude t o * Real.sqrt ((p^b:ℕ):ℝ) ^ (n-t-1) := by
  obtain ⟨g,hg,hs,hrg,c,_,hv⟩ := h.polys (base p b) (base_card p b) n
  obtain ⟨hm,he⟩ := mem_mon_iff.mp hg
  have hj (z : Bar p) : z ∈ (g.map (base p b)).roots ↔ ∃ j, x j = z := by
    rw [hrg,rootPoly_roots,bag,Multiset.mem_map]
    simp
  have hj' (z : Bar p) : z ∈ (g.map (base p b)).roots ↔ ∃ j, (x ∘ ix t) j = z := by
    rw [hj]
    exact ⟨fun ⟨i,hi⟩ => ⟨(ix t).symm i,by simpa using hi⟩,fun ⟨i,hi⟩ => ⟨ix t i,hi⟩⟩
  have hb := generic_bound (base p b) ht hn hd (by rwa [base_card]) (base_card p b)
    (by rwa [base_card]) hm he hs c (x ∘ ix t) (y ∘ ix t) hj'
    (fun i => congrFun hv.symm (ix t i)) 1 (h.distinct.comp (ix t).injective)
    (fun i => h.roots (ix t i)) (fun i => h.values (ix t i)) (fun i => h.units (ix t i)) o hr
  rw [base_card] at hb
  have hh : d ≤ n := by omega
  rw [← hv,measured_eq (base p b) (base_card p b) hh hs c 1 x hj,Int.cast_mul,Int.cast_mul,
    actual hh g c,abs_mul,abs_mul]
  simpa [Word.twist] using hb

lemma bypass (h : Regular b 1 x y) (o : Rows n d) (ht : 2 ≤ t) (hn : t < n) (hd : d < t)
    (h9 : 9 ≤ p^b) (hq : 2*(t+1) ≤ p^b)
    {H : Perm (Rows n d) → ℕ} (hH : threshold p n d t H) :
    ∃ bad : Finset (Bar p), bad.card ≤ ∑ σ, H σ ∧ ∀ a : Bar p, a^(p^b) = a → a ≠ 0 →
      a ∉ bad → |(measured b n d 1 x (fun i => a*y i):ℝ)| ≤
        amplitude t o * Real.sqrt ((p^b:ℕ):ℝ) ^ (n-t-1) := by
  have hr := split (n:=n) h (one_pow (p^b)) one_ne_zero
  let v (u : FExt p b 1) := (u.val*y 0)⁻¹
  have hi : Function.Injective v := fun u w he =>
    Subtype.ext (mul_right_cancel₀ (h.units 0) (inv_injective he))
  obtain ⟨s,hs,he⟩ := most (base_card p b) (nodes x ∘ ix t) (coeff x y n 1 ∘ ix t)
    1 rfl (hr.distinct.comp (ix t).injective) (fun i => hr.roots (ix t i))
    (fun i => hr.units (ix t i)) v hi (by simp [v]) hH
  refine ⟨s.image Subtype.val,card_image_le.trans hs,fun a ha hz hbad => ?_⟩
  let u : FExt p b 1 := ⟨a,(mem_fqSubfield_of_pos (NeZero.pos b) (le_refl 1)).mpr
    (by rwa [Nat.mul_one])⟩
  have hh := he u (fun hu => hz (congrArg Subtype.val hu)) (fun hu => hbad
    (mem_image.mpr ⟨u,hu,rfl⟩))
  have hh' : Toric.Table.extend none (coeff x y n 1 ∘ ix t) (v u) =
      coeff x y n a ∘ ix t := by
    funext i
    cases i <;> simp [Toric.Table.extend,ix,coeff,v,u]
  rw [hh'] at hh
  rw [transport h hz (by omega : d ≤ n)]
  exact estimate (split h ha hz) o ht hn hd h9 hq hh

theorem sparse (h : Regular b 1 x y) (ht : 2 ≤ t) (hn : t < n) (hd : d < t)
    {R : ℝ} (hs : 1 ≤ R) (hq : (p:ℝ)^b = R^2) :
    SparseRay b n d (n-(t+1)) x y R := by
  let o : Rows n d := Sum.inr ⟨0,by omega⟩
  let _ : Nonempty (Rows n d) := ⟨o⟩
  obtain ⟨H,hH⟩ := threshold_exists p n d t ht
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (9+2*(t+1)) (Fact.out : p.Prime).one_lt
  refine ⟨N,∑ σ, H σ,amplitude t o,amplitude_pos t o,fun j hj hj' => ?_⟩
  let _ : NeZero j := ⟨Nat.ne_of_gt hj'⟩
  have hp := hN.trans_le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (hj.trans (Nat.le_mul_of_pos_left j (NeZero.pos b))))
  have hr := h.power j
  rw [one_pow] at hr
  obtain ⟨bad,hb,hg⟩ := bypass hr o ht hn hd (by omega) (by omega) hH
  refine ⟨bad,hb,fun a ha hz hbad => ?_⟩
  have hv := (Orbit.field_mem (NeZero.pos b) hj').mp ha
  rw [← pow_mul] at hv
  have hh := hg a hv hz hbad
  have hr' : 0 ≤ R := zero_le_one.trans hs
  rw [Nat.cast_pow,pow_mul,hq,← pow_mul R 2,Nat.mul_comm 2 j,pow_mul,Real.sqrt_sq
    (pow_nonneg hr' j),← pow_mul R j,Nat.mul_comm j,pow_mul, Nat.sub_sub] at hh
  rw [ray,signal_pos,one_pow]
  exact hh

end Invert

variable {τ : Perm (Fin (t+1))} {D : ℕ} [NeZero D] {x y : Fin (t+1) → Bar p}
variable {r : Finset ℂ_[p]} {u v : ℂ_[p] → ℕ} {z : ℂ_[p]}
variable [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))]
theorem positive_sharp (hp : 2 ≤ p) (ht : 2 ≤ t) (hr : Regular b τ x y)
    (hd : d < t) (hn : t+1 ≤ n)
    (hd₀ : PowerData (signal b n d τ x y) r u v) (hz : z ∈ r) (ha : 0 < u z)
    (hw : Limited p b (n-(t+1)) z)
    {R : ℝ} (hs : 1 ≤ R) (hq : (p:ℝ)^b = R^2)
    (ι : ℂ_[p] ≃+* ℂ) : ‖ι z‖ ≤ R^(n-(t+1)) := by
  let D := orderOf τ
  let _ : NeZero D := ⟨(orderOf_pos τ).ne'⟩
  have hD : τ^D = 1 := pow_orderOf_eq_one τ
  have hr' := hr.power D
  rw [hD] at hr'
  have hq' : (p:ℝ)^(b*D) = (R^D)^2 := by rw [pow_mul,hq,← pow_mul,Nat.mul_comm 2 D,pow_mul]
  exact positive_weight hp (by simp;omega) hr hd hn hD hd₀ hz ha hw hs hq
    (Invert.sparse hr' ht hn hd (one_le_pow₀ hs) hq') ι

theorem positive_all (hp : 2 ≤ p) (ht : 2 ≤ t) (hr : Regular b τ x y)
    (hd : d < t) (hn : t+1 ≤ n)
    (hd₀ : PowerData (signal b n d τ x y) r u v) (hz : z ∈ r) (ha : 0 < u z)
    (ι : ℂ_[p] ≃+* ℂ) : ‖ι z‖ ≤ Real.sqrt (p^b:ℕ) ^ (n-(t+1)) := by
  have hg := hr.growth (by omega) (show d < t+1 by omega) (n-(t+1))
  rw [Nat.add_sub_of_le hn] at hg
  obtain ⟨σ,hσ⟩ := hd₀.some_low hz (.inl ha.ne') hg ι
  have he := (hd₀.mass_stable σ z).1
  simp only [massAt,ite_eq_left hz] at he
  have hm : σ z ∈ r := by
    by_contra h
    rw [ite_eq_right h] at he
    omega
  rw [ite_eq_left hm] at he
  have hs : 1 ≤ Real.sqrt (p^b:ℕ) := Real.one_le_sqrt.mpr
    (Nat.one_le_cast.mpr (pow_pos (Fact.out : p.Prime).pos _))
  have hq : (p:ℝ)^b = Real.sqrt (p^b:ℕ)^2 := by rw [Real.sq_sqrt (by positivity),Nat.cast_pow]
  have hf := positive_sharp hp ht hr hd hn hd₀ hm (he.symm ▸ ha) hσ hs hq (σ.symm.trans ι)
  simpa only [RingEquiv.trans_apply,RingEquiv.symm_apply_apply] using hf

end GammaProg.Labels
end
