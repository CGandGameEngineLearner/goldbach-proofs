import Conjectures.Goldbach.DswStepGammaProgression.Seeds

/- Compare -/
section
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

lemma Steps.shrink (h : Steps S D n π) (a : Bar p) :
    Steps (S.shrink a) (D.shrink (a^(p^n))) n π := by
  induction h generalizing a with
  | unit h =>
    refine Steps.unit ⟨h.1,fun i => ?_⟩
    simp only [Stage.shrink,h.2,mul_pow]
  | @join S D H π τ n m f g ih iu =>
    rw [pow_add,pow_mul]
    exact Steps.join (ih a) (iu _)

lemma read_shrink (a : Bar p) (ht : t ≤ Fintype.card B+1) :
    read hb (S.shrink a) t ht = read hb S t ht := by
  cases t <;> rfl

lemma lane_shrink (a : Bar p) (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) :
    lane A hb (S.shrink a) ht j = lane A hb S ht j := by
  apply Stage.compare A hb S (by omega) rfl
  intro x
  have h := correctedStep_read hb (S.shrink a) ht j x
  rw [read_shrink,read_shrink] at h
  rw [h,correctedStep_read]
  rfl

lemma diff_shrink [LinearOrder (Option B)] (a : Bar p) :
    diff A hb (S.shrink a) = Deformed.scaled A hb S (teichLift p a) := by
  funext t i
  by_cases ht : t+1 ≤ Fintype.card B+1
  · rw [diff,Deformed.scaled,dite_eq_left ht,dite_eq_left ht,lane_shrink,lane_shrink,shrink_scalar]
  rw [diff,Deformed.scaled,dite_eq_right ht,dite_eq_right ht]

variable [LinearOrder (Option B)] (e : A ≃ Fin d ⊕ Fin l)

lemma still_shrink (a : Bar p) :
    still e hb (S.shrink a) = Deformed.family hb S e (teichLift p a) := by
  simp only [still,Data.resting,Deformed.family,diff_shrink]

variable (hp : 2 ≤ p) [NeZero n]

lemma branch_shrink (h : Steps S D n π) (a : Bar p) (hi : I.card = t)
    (z : Darts (p^n) I) :
    branch A hp hb (h.shrink a).move hi z = branch A hp hb h.move hi z := by
  apply Stage.compare A hb D (available hi) rfl
  intro x
  have he := selected_read hp hb (h.shrink a).move (available hi) hi z x
  rw [read_shrink,read_shrink] at he
  rw [he,selected_read]
  rfl

def totalDigits {J : Type} [Fintype J] [LinearOrder J] {I : Finset J} {q : ℕ}
    (z : Darts q I) : ℕ := ∑ i ∈ Iᶜ, Grid.digits z.val i

lemma ink_shrink (a : Bar p) (π : Perm (Option B)) (z : Darts (p^n) I) :
    ink (S.shrink a).scalar π I (Grid.digits z.val) =
    teichLift p a ^ totalDigits z * ink S.scalar π I (Grid.digits z.val) := by
  simp only [ink,shrink_scalar,mul_pow,prod_mul_distrib,← prod_pow_eq_pow_sum,totalDigits]
  ac_rfl

def mark (h : Move S D n π) (hi : I.card = t) (z : Darts (p^n) I) : Maps p A B t t :=
  ink S.scalar π I (Grid.digits z.val) • branch A hp hb h hi z

theorem scaled_transfer (h : Steps S D n π) (a : Bar p) (hi : I.card = t) :
    transfer A hp hb (S.shrink a) (D.shrink (a^(p^n))) n π t I =
      ∑ z : Darts (p^n) I, teichLift p a ^ totalDigits z • mark A hb hp h.move hi z := by
  rw [transfer_eq A hp hb (h.shrink a).move hi]
  unfold blend
  refine Finset.sum_congr (by ext; simp) ?_
  intro z _
  rw [ink_shrink,branch_shrink A hb hp h,mark,smul_smul]
end Stage
end GpFruit
end
end

/- Marker -/
section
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

open GammaProg.Mahler

lemma digit_sum {J : Type} [Fintype J] [LinearOrder J] {I : Finset J} {q : ℕ}
    (hq : 1 ≤ q) (hi : I.card = t) (z : Darts q I) :
    (∑ i, Grid.digits z.val i) + t = totalDigits z + q*t := by
  have he : ∑ i ∈ I, Grid.digits z.val i = t*(q-1) := by
    calc
      _ = ∑ _i ∈ I, (q-1) := sum_congr rfl fun i hi => z.property i hi
      _ = t*(q-1) := by rw [sum_const,smul_eq_mul,hi]
  rw [← sum_add_sum_compl I (Grid.digits z.val),he,totalDigits,add_comm (t*(q-1)),
    Nat.add_assoc,mul_comm q t,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hq]

lemma branch_move (h : Move S S n 1) (hi : I.card = t) (z : Darts (p^n) I)
    (x : Sheet p A B t) :
    branch A hp hb h hi z (along p A B t x) =
      ((p^n:ℕ):ℂ_[p]) • trim p A B t (along p A B t (branch A hp hb h hi z x)) +
        (↑(∑ i, Grid.digits z.val i):ℂ_[p]) • branch A hp hb h hi z x := by
  let f := Drift.cartier p (1 : Perm (Option B)) (p^n) (Grid.digits z.val)
  let M := (selected hp hb h (available hi) hi z).base
  have he : Drift.allRows A f M (along p A B t x) =
      ((p^n:ℕ):ℂ_[p]) • along p A B t (Drift.allRows A f M x) +
      (↑(∑ i, Grid.digits z.val i):ℂ_[p]) • Drift.allRows A f M x := by
    have hv (i : Option B) := Drift.allRows_var A f M i x
    simp only [along,sum_apply,map_sum,hv]
    simp only [f,Drift.cartier,Perm.one_apply,
      Nat.cast_sum,sum_add_distrib,Finset.smul_sum,Finset.sum_smul]
  change trim p A B t (Drift.allRows A f M (along p A B t x)) =
    _ • trim p A B t (along p A B t (trim p A B t (Drift.allRows A f M x))) +
    _ • trim p A B t (Drift.allRows A f M x)
  rw [he,map_add,map_smul,map_smul,center_trim]

lemma branch_charge (h : Move S S n 1) (hi : I.card = t) (z : Darts (p^n) I)
    (x : Sheet p A B t) :
    branch A hp hb h hi z (charge A p B t x) =
    digit (charge A p B t) (p^n) (totalDigits z) (branch A hp hb h hi z x) := by
  have hd : Down A (branch A hp hb h hi z) :=
    descend_board (selected hp hb h (available hi) hi z)
  have hh := digit_sum (Nat.one_le_pow n p (Fact.out : p.Prime).pos) hi z
  rw [charge_val,map_add,hd.value,map_smul,branch_move,digit,add_apply,smul_apply,smul_apply,
    one_apply_eq_self,charge_val,smul_add,smul_smul,add_assoc,← add_smul,← Nat.cast_add,hh]
  simp only [Nat.cast_add,Nat.cast_mul,add_comm,add_assoc,add_left_comm,add_smul]

lemma mark_charge (h : Move S S n 1) (hi : I.card = t) (z : Darts (p^n) I)
    (x : Sheet p A B t) :
    mark A hb hp h hi z (charge A p B t x) =
    digit (charge A p B t) (p^n) (totalDigits z) (mark A hb hp h hi z x) := by
  rw [mark,smul_apply,smul_apply,map_smul,branch_charge]

lemma mark_norm (h : Move S S n 1) (hi : I.card = t) (z : Darts (p^n) I) :
    ‖mark A hb hp h hi z‖ ≤ 1 := by
  rw [mark,norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_ink (scalar_le S) _ _ _)).trans ?_
  exact fanout_bound _ (norm_base hb _ hp (selected hp hb h (available hi) hi z))
end Stage
end GpFruit
end
end

/- Bundle -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Joint.Family
open GammaProg.Mahler
variable {p Q : ℕ} [Fact p.Prime] {I K : Type} {w : I → PosReal} {J : K → Type}
    {v : ∀ k, J k → PosReal} {C : K → Type}
variable (F : ∀ k, Family p (v k) (C k)) (U : ∀ k, Arrow p (v k) w) (V : ∀ k, Arrow p w (v k))

def bundle : Family p w (Σ k, C k) where
  ex z := (F z.1).ex z.2
  op z := (U z.1).comp (((F z.1).op z.2).comp (V z.1))
  nu z := (((F z.1).nu z.2).comp_right (V z.1)).comp_left (U z.1)

lemma bundle_rule {D : Endo p w} {d : ∀ k, Endo p (v k)}
    (hn : ‖D‖ ≤ 1) (hu : ∀ k, ‖U k‖ ≤ 1) (hv : ∀ k, ‖V k‖ ≤ 1)
    (hf : ∀ k, (F k).Covariant Q (d k))
    (hd : ∀ k x, U k (d k x) = D (U k x))
    (he : ∀ k x, V k (D x) = d k (V k x)) : (bundle F U V).Covariant Q D := by
  refine ⟨hn,?_,?_⟩
  · rintro ⟨k,a⟩
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (one_bound (hu k) (norm_nonneg _) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (one_bound ((hf k).short a) (norm_nonneg _) (hv k))))
  rintro ⟨k,a⟩ x
  change U k ((F k).op a (V k (D x))) =
    digit D Q ((F k).ex a) (U k ((F k).op a (V k x)))
  rw [he,(hf k).rule]
  simp only [digit,add_apply,smul_apply,one_apply_eq_self,map_add,map_smul,hd]

variable [Fintype K] [∀ k, Fintype (C k)]

lemma bundle_eval (x : ℂ_[p]) (y : Sp p w) :
    (bundle F U V).atPoint x y = ∑ k, U k ((F k).atPoint x (V k y)) := by
  rw [atPoint,sum_apply,Fintype.sum_sigma]
  simp only [bundle,atPoint,smul_apply,ContinuousLinearMap.comp_apply,sum_apply,map_sum,map_smul]

lemma bundle_in (hi : ∀ k x, V k (U k x) = x)
    (ho : ∀ k l, k ≠ l → ∀ x, V k (U l x) = 0)
    (x : ℂ_[p]) (k : K) (y : Sp p (v k)) :
    (bundle F U V).atPoint x (U k y) = U k ((F k).atPoint x y) := by
  rw [bundle_eval,sum_eq_single_of_mem k (mem_univ _),hi]
  exact fun i _ hk => by rw [ho _ _ hk,map_zero,map_zero]

lemma bundle_out (hi : ∀ k x, V k (U k x) = x)
    (ho : ∀ k l, k ≠ l → ∀ x, V k (U l x) = 0)
    (x : ℂ_[p]) (k : K) (y : Sp p w) :
    V k ((bundle F U V).atPoint x y) = (F k).atPoint x (V k y) := by
  rw [bundle_eval,map_sum,sum_eq_single_of_mem k (mem_univ _),hi]
  exact fun i _ hk => ho _ _ hk.symm _

end GammaProg.Joint.Family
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

def marked (h : Move S S n 1) (I : Face (Option B) t) :
    Family p (massless A B t) (Darts (p^n) I.val) where
  ex := totalDigits
  op := mark A hb hp h I.property
  nu z := (branch_nuc A hp hb h I.property z).smul _

lemma marked_rule (h : Move S S n 1) (I : Face (Option B) t) :
    (marked A hb hp h I).Covariant (p^n) (charge A p B t) :=
  ⟨charge_norm p A B t,mark_norm A hb hp h I.property,mark_charge A hb hp h I.property⟩

abbrev Keys (p n : ℕ) (B : Type) [Fintype B] [LinearOrder (Option B)] (t : ℕ) :=
  Σ i : Face (Option B) t, Darts (p^n) i.val

def shelfOp (h : Move S S n 1) (t : ℕ) :
    Family p (flat (Room A B t)) (Keys p n B t) :=
  Family.bundle (marked A hb hp h) put get

lemma shelf_rule (h : Move S S n 1) (t : ℕ) :
    (shelfOp A hb hp h t).Covariant (p^n) (dCharge A p B t) := by
  refine Family.bundle_rule _ _ _ (across_small (M:=sCharge A p B t) (charge_norm _ _ _ _))
    ?_ ?_ (fun I => marked_rule A hb hp h I) ?_ ?_
  · intro i
    exact WeightedC0.norm_mkCLM_le _ _ zero_le_one (fun j =>
      by simp [Raw.basis,RH.Toric.pt_norm,WeightedC0.norm_single,PosReal.one_val])
  · intro i
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    apply (WeightedC0.norm_le_iff (norm_nonneg _)).mpr
    exact fun a => WeightedC0.term_le_norm x (i,a)
  · exact fun i x => (across_put (sCharge A p B t) i x).symm
  · exact fun i x => get_across (sCharge A p B t) i x

lemma shelf_move (h : Steps S S n 1) (a : Bar p) (t : ℕ) :
    (shelfOp A hb hp h.move t).atPoint (teichLift p a) =
      (ride hp hb A (S.shrink a) (S.shrink (a^(p^n))) n 1).whole t := by
  apply ContinuousLinearMap.ext
  intro x
  apply Flat.ext
  intro I
  have he := Family.bundle_out (marked A hb hp h.move (t:=t)) (w:=flat (Room A B t)) put get
    get_put (fun _ _ hi => get_other hi) (teichLift p a) I x
  refine he.trans ?_
  let R := ride hp hb A (S.shrink a) (S.shrink (a^(p^n))) n 1
  have hf : facePerm R.π t I = I := by
    apply Subtype.ext
    ext i
    exact Digits.mem_send 1 I.val i
  have hm := R.move I x
  rw [hf] at hm
  refine Eq.trans ?_ hm.symm
  change _ = transfer A hp hb (S.shrink a) (S.shrink (a^(p^n))) n 1 t I.val (get I x)
  rw [scaled_transfer A hb hp h a I.property]
  unfold Family.atPoint
  simp only [marked]
  congr 3
  all_goals exact Subsingleton.elim _ _
end Stage
end GpFruit
end
end

/- Shelves -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p Q : ℕ} [Fact p.Prime] {B I J : Type} {w : I → PosReal} {v : J → PosReal}

open GpFruit.Nuclear.Block


namespace Tower
variable (T : Tower p) {K : ℕ → Type} (F : ∀ i, Family p (T.X i).weight (K i))

abbrev Labels (N : ℕ) (K : ℕ → Type) := Σ i : Fin (N+1), K i.val

def packed : Family p T.W (Labels T.N K) :=
  Family.bundle (fun i : Fin (T.N+1) => F i.val) (fun i => T.join i.val) (fun i => T.get i.val)

lemma get_diag (f : T.Top) (t : ℕ) (x : Sp p T.W) :
    T.get t (T.diag f x) = f t (T.get t x) := by
  by_cases ht : t ≤ T.N
  · rw [diag,fold,sum_apply,map_sum,sum_eq_single_of_mem t (mem_range.mpr (by omega))]
    · exact pull_push T.X t (f t (T.get t x))
    intro i _ hi
    exact pull_push_other T.X hi (f i (T.get i x))
  exact (T.empty _ (by omega) _).trans (T.empty _ (by omega) _).symm

lemma packed_rule (d : T.Top) (hn : ∀ t, ‖d t‖ ≤ 1)
    (hd : ∀ t, (F t).Covariant Q (d t)) : (T.packed F).Covariant Q (T.diag d) :=
  Family.bundle_rule _ _ _ (T.fold_norm (a:=0) (b:=0) (f:=d) hn)
    (fun i => T.jnorm i.val) (fun i => T.gnorm i.val) (fun i => hd i.val)
    (fun i x => (T.diag_at d i.val x).symm) (fun i => T.get_diag d i.val)

variable [∀ t, Fintype (K t)]

lemma packed_eval (z : ℂ_[p]) (t : ℕ) (x : T.V t) :
    (T.packed F).atPoint z (T.join t x) = T.join t ((F t).atPoint z x) := by
  by_cases ht : t ≤ T.N
  · exact Family.bundle_in (fun i : Fin (T.N+1) => F i.val)
      (fun i => T.join i.val) (fun i => T.get i.val)
      (fun i => pull_push _ _) (fun _ _ h => pull_push_other _ (mt Fin.ext h.symm))
      z ⟨t,by omega⟩ x
  rw [T.empty _ (by omega) x,map_zero,map_zero,map_zero,map_zero]

end Tower

namespace Frame
open GammaProg.Word
def move (F : Frame p w) (a : ℂ_[p]) : Endo p w := F.D - a • F.A

structure Morph (F : Frame p w) (Q : ℕ) (X : ℂ_[p] → Endo p w) : Prop where
  edge : ∀ (a : Bar p) y, X (teichLift p a) (F.move (teichLift p a) y) =
    F.move (teichLift p a ^ Q) (X (teichLift p a) y)
  sign : ∀ (a : Bar p) y, X (teichLift p a) (F.G y) = F.G (X (teichLift p a) y)
  proj : ∀ (a : Bar p) y, X (teichLift p a) (F.R y) = F.R (X (teichLift p a) y)

end Frame
end GammaProg.Interior

namespace GammaProg.Interior.Tower.Ladder
open GammaProg.Joint GammaProg.Word
variable {p Q : ℕ} [Fact p.Prime] {T : Tower p} (L : T.Ladder) {K : ℕ → Type}
    (F : ∀ i, Family p (T.X i).weight (K i)) [∀ t, Fintype (K t)]

lemma floor_move (a : ℂ_[p]) (t : ℕ) (x : T.V (t+1)) :
    L.frame.move a (T.join (t+1) x) = T.join t (L.D t x - a • L.A t x) := by
  change (T.down L.D - a • T.down L.A) _ = _
  rw [sub_apply,smul_apply,T.down_at,T.down_at,map_sub,map_smul]

lemma morph
    (he : ∀ (a : Bar p) t (x : T.V (t+1)),
      (F t).atPoint (teichLift p a) (L.D t x - teichLift p a • L.A t x) =
      L.D t ((F (t+1)).atPoint (teichLift p a) x) -
        teichLift p a ^ Q • L.A t ((F (t+1)).atPoint (teichLift p a) x))
    (hr : ∀ (a : Bar p) t (x : T.V t), (F t).atPoint (teichLift p a) (L.R t x) =
      L.R t ((F t).atPoint (teichLift p a) x)) :
    L.frame.Morph Q (T.packed F).atPoint where
  edge a := by
    suffices ((T.packed F).atPoint (teichLift p a)).comp (L.frame.move (teichLift p a)) =
        (L.frame.move (teichLift p a ^ Q)).comp ((T.packed F).atPoint (teichLift p a)) from
      DFunLike.congr_fun this
    apply T.ext
    rintro (_|t) x
    · have hz (c : ℂ_[p]) (y : T.V 0) : L.frame.move c (T.join 0 y) = 0 := by
        change (T.down L.D - c • T.down L.A) _ = _
        rw [sub_apply,smul_apply,T.down_zero,T.down_zero,smul_zero,sub_zero]
      rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hz,map_zero,T.packed_eval,hz]
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,floor_move,T.packed_eval,
      T.packed_eval,floor_move,he]
  sign a := by
    suffices ((T.packed F).atPoint (teichLift p a)).comp T.sign =
        T.sign.comp ((T.packed F).atPoint (teichLift p a)) from DFunLike.congr_fun this
    apply T.ext
    intro t x
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,T.sign_at,map_smul,
      T.packed_eval,T.sign_at]
  proj a := by
    suffices ((T.packed F).atPoint (teichLift p a)).comp (T.diag L.R) =
        (T.diag L.R).comp ((T.packed F).atPoint (teichLift p a)) from DFunLike.congr_fun this
    apply T.ext
    intro t x
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,T.diag_at,T.packed_eval,
      T.packed_eval,T.diag_at,hr]
end Ladder
end Tower
end Interior
end GammaProg
end
end

/- Flow -/
section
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

abbrev sOp (h : Move S S n 1) (t : ℕ) :
    Family p ((storey hb S e).X t).weight (Keys p n B t) := shelfOp A hb hp h t

def flow (h : Steps S S n 1) := (storey hb S e).packed (sOp hb hp e h.move)

lemma flow_rule (h : Steps S S n 1) :
    (flow hb hp e h).Covariant (p^n) (Deformed.ladder hb S e).frame.Y :=
  (storey hb S e).packed_rule (sOp hb hp e h.move) (Deformed.ladder hb S e).Y (Deformed.ladder hb S e).ny
    (shelf_rule A hb hp h.move)

lemma shelf_proj (h : Steps S S n 1) (a : Bar p) (t : ℕ) (x : Rank.Tate.Ball p (Room A B t)) :
    (shelfOp A hb hp h.move t).atPoint (teichLift p a) ((Deformed.family hb S e 0).fullProj t x) =
    (Deformed.family hb S e 0).fullProj t ((shelfOp A hb hp h.move t).atPoint (teichLift p a) x) := by
  rw [shelf_move A hb hp h a]
  let R := ride hp hb A (S.shrink a) (S.shrink (a^(p^n))) n 1
  apply Flat.ext
  intro I
  obtain ⟨i,rfl⟩ := (facePerm R.π t).surjective I
  rw [R.move,Data.project,Data.project,R.move]
  exact (ride_chain e hp hb (h.shrink a)).project t _ i.property _ |>.symm

lemma shelf_edge (h : Steps S S n 1) (a : Bar p) (t : ℕ) (x : Rank.Tate.Ball p (Room A B (t+1))) :
    (shelfOp A hb hp h.move t).atPoint (teichLift p a)
      ((Deformed.family hb S e 0).lower t x - teichLift p a • Deformed.delta hb S e t x) =
    (Deformed.family hb S e 0).lower t ((shelfOp A hb hp h.move (t+1)).atPoint (teichLift p a) x) -
      teichLift p a ^ (p^n) • Deformed.delta hb S e t ((shelfOp A hb hp h.move (t+1)).atPoint (teichLift p a) x) := by
  rw [← Deformed.affine_body,← Deformed.affine_body,shelf_move A hb hp h a,shelf_move A hb hp h a,
    ← teichLift_pow,← still_shrink,← still_shrink]
  exact ((ride_chain e hp hb (h.shrink a)).full t x).symm

theorem flow_morph (h : Steps S S n 1) :
    (Deformed.ladder hb S e).frame.Morph (p^n) (flow hb hp e h).atPoint :=
  (Deformed.ladder hb S e).morph (sOp hb hp e h.move) (shelf_edge hb hp e h) (shelf_proj hb hp e h)
end Stage
end GpFruit
end
end

section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Interior
open Poles Joint Splice
variable {p : ℕ} [Fact p.Prime] {I J : Type} {w : I → PosReal} {v : J → PosReal}
namespace Close

lemma kron' {X Y : Endo p w} {A B : Endo p v} (x : Close X Y) (a : Close A B)
    (hx : ‖X‖ ≤ 1) (hb : ‖B‖ ≤ 1) : Close (kron X A) (kron Y B) := by
  have he : kron X A - kron Y B = kron X (A-B) + kron (X-Y) B := by
    apply by_pairs
    intro u t
    rw [sub_apply,add_apply,act,act,act,act,sub_apply,sub_apply,Frame.ps,Frame.qs]
    abel
  rw [Close,he]
  exact (Mahler.op_ultra _ _).trans (max_le
    ((Joint.bound _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans a))
    ((Joint.bound _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hb).trans x)))
end Close
namespace Frame

structure Related (F G : Frame p w) : Prop where
  a : Close F.A G.A
  g : Close F.G G.G
  h : Close F.h G.h
  out : Close F.P G.P

variable {F G : Frame p w} {L M : Frame p v}

lemma Related.tensor (f : F.Related G) (l : L.Related M) :
    (F.product L).Related (G.product M) where
  a := (f.a.kron' (Close.same (1:Endo p v)) F.na ContinuousLinearMap.norm_id_le).plus
    (f.g.kron' l.a F.ng M.na)
  g := f.g.kron' l.g F.ng M.ng
  h := (f.h.kron' (Close.same (1:Endo p v)) F.nh ContinuousLinearMap.norm_id_le).plus
    (f.out.kron' l.h F.np M.nh)
  out := f.out.kron' l.out F.np M.np

structure Prepared (F : Frame p w) : Prop where
  base : FiniteDimensional ℂ_[p] F.Base
  reference : ∃ G, G.Seeds ∧ F.Related G

theorem Prepared.prod (f : F.Prepared) (l : L.Prepared) : (F.product L).Prepared where
  base := F.product_base L f.base l.base
  reference := by
    obtain ⟨G,hg,fg⟩ := f.reference
    obtain ⟨M,hm,lm⟩ := l.reference
    exact ⟨G.product M,hg.prod hm,fg.tensor lm⟩

end Frame
namespace Tower.Ladder
variable {T : Tower p} {C L : T.Ladder}

lemma related (hd : ∀ t, Close (L.D t) (C.D t)) (ha : ∀ t, Close (L.A t) (C.A t))
    (hk : ∀ t, Close (L.k t) (C.k t)) : L.frame.Related C.frame where
  a := fold_close (T:=T) (a:=1) (b:=0) (f:=L.A) (g:=C.A) ha
  g := Close.same _
  h := by
    apply fold_close (T:=T) (a:=0) (b:=1) (f:=L.h) (g:=C.h)
    rintro (_|i)
    · exact hk 0
    rw [h,h]
    exact (hk _).comp ((Close.same _).sub ((hk i).comp (hd i) (L.nk _) (C.nd _)))
      (L.nk _) (short _ _ (C.nk _) (C.nd _))
  out := by
    apply fold_close (T:=T) (a:=0) (b:=0) (f:=L.P) (g:=C.P)
    rintro (_|i)
    · rw [P,P]
      exact (Close.same _).sub ((hd 0).comp (hk 0) (L.nd _) (C.nk _))
    exact Close.same _
end Tower.Ladder
end GammaProg.Interior
end
end


section
noncomputable section
open Finset GammaDwork Equiv
open scoped Classical
namespace GpFruit.Stage.Deformed
open Nuclear Nuclear.Cube Nuclear.Cube.Flat GammaProg GammaProg.Stairs GammaProg.Joint
open Interior Silent.Tate Digits
open Nuclear.Cube.Bridge (Letters heights measure)
variable {p t d l r : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B]
variable (hb : 1 ≤ Fintype.card B) (S : Stage p B)
variable [LinearOrder (Option B)] (e : A ≃ Fin d ⊕ Fin l)

lemma related : (ladder hb S e).frame.Related (Stage.ladder hb S e).frame :=
  Tower.Ladder.related (origin_close hb S e) (delta_close hb S e) (adjustment hb S e).near_back

def out : Sheet p A B 0 →L[ℂ_[p]] Sp p (storey hb S e).W :=
  (ladder hb S e).frame.Z.comp (((storey hb S e).join 0).comp (put (origin (Option B))))

lemma out_zero (x : Sheet p A B 0) (hx : project e p B 0 x = 0) : out hb S e x = 0 := by
  refine ((ladder hb S e).first (put (origin (Option B)) x)).trans ?_
  have hz : (ladder hb S e).R 0 (put (origin (Option B)) x) = 0 :=
    (Stage.family hb S e 0).project_origin x hx
  rw [hz,map_zero,map_zero]

lemma out_edge (i : Option B) (x : Sheet p A B 1) :
    out hb S e (diff A hb (S.shrink 0) 0 i x) = 0 := by
  rw [diff_shrink,teichLift_zero]
  obtain ⟨u,hu⟩ := (family hb S e 0).edge_origin i x
  change (ladder hb S e).frame.Z ((storey hb S e).join 0
    (put (origin (Option B)) ((family hb S e 0).D 0 i x))) = 0
  rw [← hu]
  exact (ladder hb S e).first_kill _

variable [LinearOrder A] (e' : A ≃ Fin d ⊕ Fin (r-d))

theorem finite_via (hs : S.Past) (hr : Fintype.card B + 1 ≤ r) {N : ℕ}
    (H : ∀ T : Stage p B, ∀ F : Sheet p A B 0 →L[ℂ_[p]] Sp p (storey hb S e').W,
      Witness e' hb T 0 F → Nuclear.Within F.toLinearMap.range N) :
    Nuclear.Within (ladder hb S e').frame.Base N := by
  have ha := Fintype.card_congr e'
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at ha
  letI : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨T,_,ht⟩ := hs
  have h : Move (T.shrink 0) (S.shrink 0) 2 1 := by
    refine ⟨ht.1,fun i => ?_⟩
    simp only [Stage.shrink,ht.2,zero_mul,zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  have hn : Nuclear.Within (out hb S e').toLinearMap.range N := by
    refine convert_rank hb h (out hb S e') ?_ (H (T.shrink 0) _ ?_)
    · intro x
      rw [← sub_eq_zero,← map_sub]
      apply out_zero
      rw [map_sub,project_trim,sub_self]
    have hz : (T.shrink 0).scalar = 0 := funext fun i => T.shrink_zero i
    rw [← hz]
    apply of_model_edges
    · intro x hx
      change out hb S e' (convertRows hb h A x) = 0
      apply out_zero
      rw [convert_project,hx,map_zero]
    intro i x
    change out hb S e' (convertRows hb h A (modelDiff A hb (T.shrink 0) 0 i x)) = 0
    rw [convert_edge]
    exact out_edge _ _ _ _ _
  apply hn.sub
  rintro _ ⟨x,rfl⟩
  let y : Rank.Tate.Ball p (Room A B 0) := (storey hb S e').get 0 x
  refine ⟨get (origin (Option B)) y,?_⟩
  change (ladder hb S e').frame.Z ((storey hb S e').join 0 (put _ (get _ y))) = _
  rw [Data.put_origin]
  exact (ladder hb S e').concentrated x

lemma prepared (hs : S.Past) (hr : Fintype.card B + 1 ≤ r) (hd : d < Fintype.card B) :
    (ladder hb S e').frame.Prepared where
  base := (finite_via hb S e' hs hr (fun _ _ hw => hw.at_zero hr hd)).1
  reference := ⟨_,sown hb S e' hr hd,related hb S e'⟩
end GpFruit.Stage.Deformed
end
end

section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg
open Poles Joint Poles.Window
variable {p Q : ℕ} [Fact p.Prime] {B I : Type} {w : I → PosReal}

namespace Available
lemma tighter {A : Joint.Endo p w} (h : ‖A‖ ≤ 1)
    (hf : FiniteDimensional ℂ_[p] A.toLinearMap.range) :
    Available fun F : Scene p => BoundedInv (Splice.gauge F.W A) (5/4) := by
  obtain ⟨l,hn,he⟩ := Roll.kill h hf
  obtain ⟨t,ht,b,_,_,_,hg⟩ := Affinoid.select l.toFinset
    (fun a ha => hn a (List.mem_toFinset.mp ha))
  have hp : ∀ᶠ r : ℝ in 𝓝 1, r^(2*l.length) < 5/4 :=
    ((continuousAt_id.pow (2*l.length)).tendsto).eventually (gt_mem_nhds (by norm_num))
  refine ⟨t,ht,?_⟩
  filter_upwards [hg,hp] with r hr hz
  rintro F rfl hs
  have fit (x) (hx : x ∈ l) : F.W.Fits x := by
    rcases hr F.W.large x (List.mem_toFinset.mpr hx) with h|⟨a,ha,hb⟩
    · exact .inl h
    obtain ⟨b,hh⟩ := hs.2 a.val a.property
    exact .inr ⟨b,ha,by rw [hh];exact hb⟩
  obtain ⟨V,hv,h₁,h₂⟩ := Roll.resolvent F.W h he hs.1 fit
  exact ⟨V,hv.trans hz.le,h₁,h₂⟩

end Available

end GammaProg
end
end
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p : ℕ} [Fact p.Prime] {I B : Type} {w : I → PosReal}
variable {W : Window p B} {U P : Joint.Endo p w}
structure ExactCut (W : Window p B) (U P : Joint.Endo p w)  : Prop extends Gate W U P where
  tight : Window.BoundedInv (gauge W (U.comp P)) (5/4)
lemma ExactCut.solve (g : ExactCut W U P) (x : Sp p (cross W.w w)) :
    ∃ y, up W P y = y ∧ gauge W U y = up W P x ∧ ‖y‖ ≤ 5/4 * ‖x‖ := by
  obtain ⟨V,hv,_,hr⟩ := g.tight
  let y := V (up W P x)
  have he : gauge W (U.comp P) y = up W P x := by
    rw [show y = V _ from rfl,← mul_apply_eq_comp,hr,one_apply_eq_self]
  have hs : up W P y = y := by
    have h := congrArg (up W P) he
    rw [g.project,Splice.gauge,sub_apply,one_apply_eq_self,map_sub,comp_lin,g.keep] at h
    rw [Splice.gauge,sub_apply,one_apply_eq_self] at he
    exact sub_left_injective (h.trans he.symm)
  refine ⟨y,hs,(g.exact hs).symm.trans he,?_⟩
  exact (V.le_of_opNorm_le hv _).trans
    (mul_le_mul_of_nonneg_left (stiff ((up_norm _).trans g.small) _) (by norm_num))
namespace Frame
variable {F : Frame p w}
theorem Stable.exact_cut (h : F.Stable P) (hf : FiniteDimensional ℂ_[p] P.toLinearMap.range) :
    Available fun f : Scene p => ExactCut f.W (F.A.comp F.h) P := by
  have hn : ‖(F.A.comp F.h).comp P‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (one_bound ((ContinuousLinearMap.opNorm_comp_le _ _).trans (one_bound F.na
        (norm_nonneg _) F.nh)) (norm_nonneg _) h.small)
  have he : FiniteDimensional ℂ_[p] ((F.A.comp F.h).comp P).toLinearMap.range := by
    change FiniteDimensional ℂ_[p] (((F.A.comp F.h).toLinearMap.comp P.toLinearMap).range)
    rw [LinearMap.range_comp];infer_instance
  exact (Available.tighter hn he).monotone fun _ hi => ⟨⟨h.small,h.idem,h.ha.comp h.hh,by
    obtain ⟨u,hu,he,hv⟩ := hi
    exact ⟨u,hu.trans (by norm_num),he,hv⟩⟩,hi⟩

end Frame
end GammaProg.Interior
end
end

section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p : ℕ} [Fact p.Prime] {I B : Type} {w : I → PosReal}
variable {W : Window p B} {U V P R : Endo p w}

def Approx (W : Window p B) (U P : Endo p w) (η : ℝ) : Prop :=
  ∀ x : Sp p (cross W.w w), ∃ y, ‖y‖ ≤ 2 * ‖x‖ ∧
    ‖up W P x - Splice.gauge W U y‖ ≤ η * ‖x‖

lemma lin_diff (U V : Endo p w) (x : Sp p (cross W.w w)) :
    lin W U x - lin W V x = lin W (U-V) x := by
  suffices lin W U - lin W V = lin W (U-V) from DFunLike.congr_fun this x
  apply by_pairs
  intro f z
  rw [sub_apply,lin_pair,lin_pair,lin_pair,sub_apply,Frame.qs]

lemma lin_small (hr : W.r ≤ 5/4) {η : ℝ} (hv : ‖V‖ ≤ η)
    {x y : Sp p (cross W.w w)} (hy : ‖y‖ ≤ 5/4 * ‖x‖) :
    ‖lin W V y‖ ≤ 5/4 * η * (5/4 * ‖x‖) := by
  have h : ‖lin W V‖ ≤ 5/4 * η := (Joint.bound _ _).trans
    (mul_le_mul (W.shift_bound.trans hr) hv (norm_nonneg _) (by norm_num))
  exact (ContinuousLinearMap.le_of_opNorm_le _ h _).trans
    (mul_le_mul_of_nonneg_left hy ((norm_nonneg _).trans h))

lemma ExactCut.improve {η : ℝ} (hη : 0 ≤ η) (h : ExactCut W V P)
    (hr : W.r ≤ 5/4) (hc : Close U V)
    (ht : ‖(U-V).comp P - R.comp ((U-V).comp P)‖ ≤ ((4/5)*η)/2)
    (ha : Approx W U R η) : Approx W U P ((4/5)*η) := by
  intro x
  obtain ⟨y,hp,he,hy⟩ := h.solve x
  let z := up W P x - Splice.gauge W U y
  have hz : z = lin W (U-V) y := by
    unfold z
    rw [← he,Splice.gauge,Splice.gauge,sub_apply,sub_apply,sub_sub_sub_cancel_left,lin_diff]
  have hz' : z = lin W ((U-V).comp P) y := by rw [hz,← lin_comp,hp]
  have hs : ‖z‖ ≤ 4/5 * ‖x‖ := by
    rw [hz]
    refine (lin_small hr (show ‖U-V‖ ≤ 1/2 from hc) hy).trans ?_
    linarith [norm_nonneg x]
  have hs' : ‖z - up W R z‖ ≤ 4/5 * η * ‖x‖ := by
    rw [hz',comp_lin,lin_diff]
    refine (lin_small hr ht hy).trans ?_
    nlinarith [mul_nonneg hη (norm_nonneg x)]
  obtain ⟨u,hu,he'⟩ := ha z
  refine ⟨y+u,(WeightedC0.norm_add_le_max _ _).trans (max_le ?_ ?_),?_⟩
  · linarith [norm_nonneg x]
  · linarith [norm_nonneg x]
  rw [map_add,← sub_sub]
  change ‖z - Splice.gauge W U u‖ ≤ _
  rw [← sub_add_sub_cancel z (up W R z)]
  apply (WeightedC0.norm_add_le_max _ _).trans
  refine max_le hs' (he'.trans ?_)
  rw [mul_right_comm (4/5),mul_comm _ η]
  exact mul_le_mul_of_nonneg_left hs hη

namespace Frame
variable {F G : Frame p w}

lemma Seeds.next_cut (h : G.Seeds) (A : Endo p w) (ha : IsNuclear A) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Finset I, G.Stable (truncProj t) ∧ ‖A - (truncProj t).comp A‖ ≤ ε := by
  let s := (Filter.eventually_cofinite.mp (ha.eventually (gt_mem_nhds hε))).toFinset
  obtain ⟨t,ht,hs⟩ := h.extend s
  refine ⟨t,hs,?_⟩
  apply norm_sub_truncProj_comp_le _ _ hε.le
  intro i hi
  by_contra hh
  exact hi (ht (by simpa [s] using not_lt.mpr (le_of_not_ge hh)))

lemma Related.approx (h : F.Related G) (hg : G.Seeds) (n : ℕ)
    {s : Finset I} (hs : G.Stable (truncProj s)) :
    Available fun f : Scene p => Approx f.W (F.A.comp F.h) (truncProj s) ((4/5)^n) := by
  induction n generalizing s with
  | zero =>
    refine ⟨∅,notMem_empty _,Eventually.of_forall fun r f _ _ x => ⟨0,by simp,?_⟩⟩
    rw [map_zero,sub_zero,pow_zero,one_mul]
    exact stiff_up hs.small _
  | succ n ih =>
    let U := F.A.comp F.h
    let V := G.A.comp G.h
    have hi : IsNuclear (truncProj (p:=p) (w:=w) s) :=
      IsNuclear.of_truncProj_comp s (1:Endo p w)
    obtain ⟨t,ht,hn⟩ := hg.next_cut _ (hi.comp_left (U-V))
      (by positivity : 0 < ((4/5)*((4/5:ℝ)^n))/2)
    have hw : ∀ᶠ r : ℝ in 𝓝 1, r ≤ 5/4 := eventually_le_nhds (by norm_num)
    have hp := hs.exact_cut (trunc_finite s)
    refine ((hp.joint (ih ht)).joint (Available.near hw)).monotone ?_
    intro f h'
    rw [pow_succ']
    exact h'.1.1.improve (by positivity) h'.2 (h.a.comp h.h F.na G.nh) hn h'.1.2

lemma Related.gates (h : F.Related G) (hg : G.Seeds) {s : Finset I}
    (hs : G.Stable (truncProj s)) {ε : ℝ} (hε : 0 < ε) :
    Available fun f : Scene p => Approx f.W (F.A.comp F.h) (truncProj s) ε := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (4/5:ℝ) < 1)
  refine (h.approx hg n hs).monotone ?_
  intro f ha x
  obtain ⟨y,hy,he⟩ := ha x
  exact ⟨y,hy,he.trans (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _))⟩

end Frame
end GammaProg.Interior
end
end

