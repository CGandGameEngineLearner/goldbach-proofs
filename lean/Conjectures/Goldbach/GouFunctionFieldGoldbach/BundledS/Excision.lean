import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPAffine
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPGenerators
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPDictionary
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Oriented

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Excision
section
/- Pins -/
section
/- A deleted split column has final digit Q−1. Its exponent carries are
   equivalent to positive affine carries. A local mark removes the cycles
   on which every exponent vanishes. -/

noncomputable section
open Finset GammaDwork GammaProg.RH GammaProg.RH.Toric
open Descent GpFruit.Silent GpFruit.Fiber
open scoped Classical
namespace GammaProg.Pins
variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
variable {p b Q : ℕ} [Fact p.Prime] [NeZero b] (σ : Equiv.Perm I)

def positive (Q : ℕ) (w : I → ℕ) : Prop :=
  ∃ e : I → ℕ, (∀ i, 0 < e i) ∧ ∀ i, w i + e i = Q * e (σ i)

theorem positive_shift (hQ : 1 ≤ Q) (w : I → ℕ) :
    positive σ Q w ↔ ∃ e : I → ℕ, ∀ i, w i + e i = Q * e (σ i) + (Q-1) := by
  constructor
  · rintro ⟨e,hp,he⟩
    refine ⟨fun i => e i - 1,fun i => ?_⟩
    dsimp only
    rw [Nat.mul_sub,Nat.mul_one]
    have := he i
    have := hp i
    have : Q ≤ Q * e (σ i) := Nat.le_mul_of_pos_right Q (hp _)
    omega
  · rintro ⟨e,he⟩
    refine ⟨fun i => e i + 1,fun _ => Nat.succ_pos _,fun i => ?_⟩
    simp only [Nat.mul_succ]
    have := he i
    omega

theorem positive_cycles (Q : ℕ) (w : I → ℕ) :
    positive σ Q w ↔ ∀ z, positive (cyclePerm σ z) Q (fun i => w i.val) := by
  constructor
  · rintro ⟨e,hp,he⟩ z
    exact ⟨fun i => e i.val,fun i => hp i.val,fun i => he i.val⟩
  intro h
  choose a hp he using h
  refine ⟨glue σ a,fun i => hp _ _,fun i => ?_⟩
  let z := cycleId σ i
  let j : Rows σ z := ⟨i,rfl⟩
  exact (he z j).trans (congrArg (Q * ·) (glue_on σ a z (cyclePerm σ z j)).symm)

def localWeight (Q : ℕ) (r : Bar p) (x : I → Bar p) : ℤ :=
  (if ∀ i, x i = r then -((Q:ℤ)^Fintype.card I) else 0) + 1

def pin (Q : ℕ) (r : Bar p) (x : I → Bar p) : ℤ :=
  ∏ z : Cycles σ, localWeight Q r (fun i : Rows σ z => x i.val)

def zeroPoint (p b : ℕ) [Fact p.Prime] : V σ p b :=
  ⟨fun _ => 0,fun _ => by simp only [zero_pow (pow_ne_zero b (Fact.out : p.Prime).ne_zero)]⟩

theorem vanishing (p b : ℕ) [Fact p.Prime] [NeZero b] :
    ∑ x : V σ p b, (localWeight (p^b) 0 x.val:ℂ_[p]) = 0 := by
  have he (x : V σ p b) : (∀ i, x.val i = 0) ↔ x = zeroPoint σ p b :=
    ⟨fun h => Subtype.ext (funext h),by rintro rfl; intro i; rfl⟩
  simp only [localWeight,he,Int.cast_add,Int.cast_ite,Int.cast_neg,Int.cast_pow,
    Int.cast_natCast,Int.cast_zero,Int.cast_one,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ]
  simp [card_V]

lemma free (w : I → ℕ) (hw : ¬ ∀ i, w i = 0) (x : V σ p b) :
    (localWeight (p^b) 0 x.val:ℂ_[p]) * ∏ i, teichLift p (x.val i) ^ w i =
      ∏ i, teichLift p (x.val i) ^ w i := by
  unfold localWeight
  split
  · rename_i hx
    obtain ⟨i,hi⟩ := not_forall.mp hw
    have he : ∏ i, teichLift p (x.val i) ^ w i = 0 :=
      prod_eq_zero (mem_univ i) (by simp only [hx,teichLift_zero,zero_pow hi])
    rw [he,mul_zero]
  · simp

theorem single [Nonempty I] (hc : reaches σ) (p b : ℕ) [Fact p.Prime] [NeZero b]
    (w : I → ℕ) :
    ∑ x : V σ p b, (localWeight (p^b) 0 x.val:ℂ_[p]) * ∏ i, teichLift p (x.val i) ^ w i =
      if positive σ (p^b) w then ((p^b:ℕ):ℂ_[p])^Fintype.card I - 1 else 0 := by
  by_cases hw : ∀ i, w i = 0
  · have hp : ¬positive σ (p^b) w := by
      rintro ⟨e,he,h⟩
      have h0 : e = fun _ => 0 := affine_solution_unique σ
        (one_lt_pow₀ (Fact.out : p.Prime).one_lt (NeZero.ne b)) h (by simp [hw])
      exact ((he (Classical.arbitrary I)).ne' (congrFun h0 _))
    simp only [hw,pow_zero,prod_const_one,mul_one,ite_eq_right hp,vanishing]
  rw [sum_congr (rfl : (univ : Finset (V σ p b)) = univ) (fun x _ => free σ w hw x)]
  by_cases hh : ∃ e : I → ℕ, ∀ i, w i + e i = p^b * e (σ i)
  · obtain ⟨e,he⟩ := hh
    have hp : ∀ i, 0 < e i := by
      intro i
      by_contra! hi
      have hz := zero_on_cycle σ hc he (Nat.eq_zero_of_le_zero hi)
      exact hw fun j => by simpa only [hz,add_zero,mul_zero] using he j
    have hne : ¬∀ i, e i = 0 := fun h =>
      (hp (Classical.arbitrary I)).ne' (h _)
    rw [affine_cycle_sum σ hc he,ite_eq_right hne,
      ite_eq_left (show positive σ (p^b) w from ⟨e,hp,he⟩)]
  have hn : ¬positive σ (p^b) w := fun ⟨e,_,he⟩ => hh ⟨e,he⟩
  rw [affine_cycle_zero σ hc hh,ite_eq_right hn]

lemma by_cycle (p b : ℕ) [Fact p.Prime] [NeZero b] (w : I → ℕ) :
    (∑ x : V σ p b, (pin σ (p^b) 0 x.val:ℂ_[p]) * ∏ i, teichLift p (x.val i) ^ w i) =
      ∏ z : Cycles σ, ∑ x : V (cyclePerm σ z) p b,
        (localWeight (p^b) 0 x.val:ℂ_[p]) * ∏ i : Rows σ z, teichLift p (x.val i) ^ w i.val := by
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (affineCycles σ) _ _ fun x => ?_
  rw [prod_mul_distrib,pin,Int.cast_prod]
  exact congrArg (_ * ·)
    (Fintype.prod_fiberwise (cycleId σ) (fun i => teichLift p (x.val i) ^ w i)).symm

theorem pinned_sum (p b : ℕ) [Fact p.Prime] [NeZero b] (w : I → ℕ) :
    (∑ x : V σ p b, (pin σ (p^b) 0 x.val:ℂ_[p]) * ∏ i, teichLift p (x.val i) ^ w i) =
      if positive σ (p^b) w then (Fintype.card (UnitsV σ p b) : ℂ_[p]) else 0 := by
  rw [by_cycle,positive_cycles]
  split
  · rename_i h
    rw [card_units,unitProduct,Nat.cast_prod]
    refine prod_congr rfl fun z _ => ?_
    let _ := cycle_nonempty σ z
    rw [single _ (cycle_reaches σ z) p b (fun i => w i.val),ite_eq_left (h z),
      Nat.cast_sub (one_le_pow₀ (one_le_pow₀ (Fact.out : p.Prime).one_lt.le)),
      Nat.cast_one]
    push_cast
    rfl
  rename_i h
  obtain ⟨z,hz⟩ := not_forall.mp h
  apply prod_eq_zero (mem_univ z)
  let _ := cycle_nonempty σ z
  rw [single _ (cycle_reaches σ z) p b (fun i => w i.val),ite_eq_right hz]
end Pins
end GammaProg
end
end

/- Layers -/
section
noncomputable section
open Finset GammaDwork GammaProg.RH GammaProg.RH.Toric
open Descent GpFruit.Silent GpFruit.Fiber
open scoped Classical
namespace GammaProg.Pins
variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
variable {p b Q : ℕ} [Fact p.Prime] [NeZero b] (σ : Equiv.Perm I)

open GpFruit.Grid
variable [DecidableEq J]

def restrict (a : Option J → B) : J → B := fun j => a (some j)

def lower (s : Finset (Option J)) := univ.filter (fun j : J => some j ∈ s)
def raise (s : Finset J) := insert none (s.image some)

lemma lower_raise (s : Finset J) : lower (raise s) = s := by
  ext j
  simp [lower,raise]

lemma raise_lower (s : Finset (Option J)) (h : none ∈ s) : raise (lower s) = s := by
  ext j
  cases j <;> simp [raise,lower,h]

omit [Fintype J] in
lemma card_raise (s : Finset J) : (raise s).card = s.card + 1 := by
  rw [raise,card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective J)]

abbrev HasLast (Q : ℕ) (a : Option J → ℕ) :=
  {s : ColumnLayer 1 Q a // none ∈ s.val}

def liftLast {a : Option J → ℕ} (ha : a none = Q - 1) :
    ColumnLayer 1 Q (restrict a) ≃ HasLast Q a where
  toFun s := ⟨⟨raise s.val,fun _ => Iff.rfl,by
    intro i hi
    rcases mem_insert.mp hi with rfl|h
    · exact ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact s.property.2 j hj⟩,mem_insert_self _ _⟩
  invFun s := ⟨lower s.val.val,fun _ => Iff.rfl,
    fun j hj => s.val.property.2 _ (mem_filter.mp hj).2⟩
  left_inv s := Subtype.ext (lower_raise s.val)
  right_inv s := Subtype.ext (Subtype.ext (raise_lower _ s.property))

variable {R : Type} [CommRing R]

lemma raise_prod (f : Option J → R) (s : Finset J) :
    (∏ j ∈ (raise s)ᶜ, f j) = ∏ j ∈ sᶜ, f (some j) := by
  have he : (raise s)ᶜ = (sᶜ.image some) := by
    ext i
    cases i <;> simp [raise]
  rw [he,prod_image (Option.some_injective J).injOn]

lemma weight_lift {a : Option J → ℕ} (ha : a none = Q - 1) (β : Option J → R)
    (u : ColumnLayer 1 Q (restrict a)) :
    columnWeight 1 β (liftLast ha u).val = -columnWeight 1 (restrict β) u := by
  rw [columnWeight,columnWeight,Equiv.Perm.subtypePerm_one,Equiv.Perm.subtypePerm_one]
  change (-1:R)^(raise u.val).card * _ * (∏ j ∈ (raise u.val)ᶜ, β j ^ a j) = _
  rw [card_raise,pow_succ,raise_prod (fun j => β j ^ a j)]
  simp only [restrict,map_one,Units.val_one,Int.cast_one]
  ring

def chooseLast (Q : ℕ) (β : Option J → R) (a : Option J → ℕ) : R :=
  ∑ u : ColumnLayer 1 Q a, if none ∈ u.val then columnWeight 1 β u else 0

theorem chooseLast_eq (Q : ℕ) (β : Option J → R) (a : Option J → ℕ) :
    chooseLast Q β a =
    if a none = Q-1 then -(∑ s : ColumnLayer 1 Q (restrict a), columnWeight 1 (restrict β) s)
    else 0 := by
  unfold chooseLast
  split
  · rename_i ha
    rw [← sum_filter,sum_subtype _ (p:=fun u : ColumnLayer 1 Q a => none ∈ u.val)
      (fun _ => by simp),← sum_neg_distrib]
    symm
    exact Fintype.sum_equiv (liftLast ha) _ _ fun u => (weight_lift ha β u).symm
  · rename_i ha
    exact sum_eq_zero fun u _ => ite_eq_right fun h => ha (u.property.2 _ h)

def graft (z : B) (f : J → B) : Option J → B
  | none => z
  | some i => f i

def optEquiv (J B : Type) : B × (J → B) ≃ (Option J → B) where
  toFun x := graft x.1 x.2
  invFun f := (f none,restrict f)
  left_inv _ := rfl
  right_inv f := by funext i; cases i <;> rfl

omit [Fintype J] [DecidableEq J] in
lemma split_diag (hQ : 1 ≤ Q) (w : I → Option J → ℕ) (z : Fin Q) (hz : z.val = Q-1)
    (a : J → Fin Q) :
    diagonal σ 1 w (graft z a) ↔
      positive σ Q (fun i => w i none) ∧ diagonal σ 1 (fun i => restrict (w i)) a := by
  rw [positive_shift σ hQ,← hz]
  constructor
  · rintro ⟨e,he⟩
    exact ⟨⟨fun i => e i none,fun i => he i none⟩,
      fun i => restrict (e i),fun i j => he i (some j)⟩
  rintro ⟨⟨x,hx⟩,y,hy⟩
  refine ⟨fun i => graft (x i) (y i),fun i j => ?_⟩
  cases j with
  | none => exact hx i
  | some j => exact hy i j

def cutTrace (Q : ℕ) (β : Option J → ℂ_[p]) (w : I → Option J → ℕ) :=
  ∑ a : Option J → Fin Q, if diagonal σ 1 w a then chooseLast Q β (digits a) else 0

theorem cutTrace_eq (hQ : 1 ≤ Q) (β : Option J → ℂ_[p]) (w : I → Option J → ℕ) :
    cutTrace σ Q β w = if positive σ Q (fun i => w i none) then
      -columnTrace σ 1 Q (restrict β) (fun i => restrict (w i)) else 0 := by
  unfold cutTrace
  let z : Fin Q := ⟨Q-1,by omega⟩
  rw [← Equiv.sum_comp (optEquiv J (Fin Q)),Fintype.sum_prod_type,
    sum_eq_single_of_mem z (mem_univ z)]
  · change (∑ a : J → Fin Q, if diagonal σ 1 w (graft z a) then
      chooseLast Q β (digits (graft z a)) else 0) = _
    have hh (a : J → Fin Q) := split_diag σ hQ w z rfl a
    have hv (a : J → Fin Q) : digits (graft z a) none = Q - 1 := rfl
    simp only [hh,chooseLast_eq,hv,ite_true]
    by_cases hh' : positive σ Q (fun i => w i none)
    · rw [ite_eq_left hh',columnTrace,← sum_neg_distrib]
      refine sum_congr rfl fun a _ => ?_
      by_cases hd : diagonal σ 1 (fun i => restrict (w i)) a
      · rw [ite_eq_left ⟨hh',hd⟩,ite_eq_left hd]
        rfl
      · rw [ite_eq_right (fun h => hd h.2),ite_eq_right hd,neg_zero]
    · simp [hh']
  intro y _ hy
  refine sum_eq_zero fun a _ => ?_
  have hny : digits ((optEquiv J (Fin Q)) (y,a)) none ≠ Q-1 := fun h => hy (Fin.ext h)
  rw [chooseLast_eq,ite_eq_right hny,ite_self]

open Fibre Table

def splitUnits (p b : ℕ) [Fact p.Prime] :
    UnitsV (Equiv.prodCongr σ (1 : Equiv.Perm J)) p b ≃ (J → UnitsV σ p b) where
  toFun x j := ⟨⟨fun i => x.val.val (i,j),fun i => x.val.property (i,j)⟩,
    fun i => x.property (i,j)⟩
  invFun y := ⟨⟨fun z => (y z.2).val.val z.1,fun z => (y z.2).val.property z.1⟩,
    fun z => (y z.2).property z.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

def idUnits (p b : ℕ) [Fact p.Prime] :
    UnitsV (1 : Equiv.Perm J) p b ≃ (J → OpenV (1 : Equiv.Perm Unit) p b) where
  toFun x j := ⟨⟨fun _ => x.val.val j,fun _ => x.val.property j⟩,by
    intro h
    exact x.property j (congrArg (fun v => v.val ()) h)⟩
  invFun y := ⟨⟨fun j => (y j).val.val (),fun j => (y j).val.property ()⟩,by
    intro j h
    exact (y j).property (Subtype.ext (funext (fun _ => h)))⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq J] in
lemma count_all [Nonempty I] {β : J → Bar p}
    (ht : invariant 1 (p^b) β) (hb : ∀ j, β j ≠ 0) :
    Fintype.card (UnitsV σ p b)^Fintype.card J =
    Fintype.card (Pts σ 1 b β) * (p^b-1)^Fintype.card J := by
  have h := unitProduct_fibres σ 1 ht hb
  rw [← card_units,← card_units,Fintype.card_congr (splitUnits σ p b),
    Fintype.card_congr (idUnits p b),Fintype.card_fun,Fintype.card_fun] at h
  have he := Fintype.card_subtype_compl (fun v : V (1 : Equiv.Perm Unit) p b => v = 0)
  rw [Fintype.card_subtype_eq,card_V,Fintype.card_unit,pow_one] at he
  exact h.trans (by rw [show Fintype.card (OpenV (1 : Equiv.Perm Unit) p b) = _ from he])

omit [DecidableEq J] in
theorem count_cut [Nonempty I] {β : Option J → Bar p}
    (ht : invariant 1 (p^b) β) (hb : ∀ j, β j ≠ 0) :
    Fintype.card (Pts σ 1 b β) * (p^b-1) =
    Fintype.card (UnitsV σ p b) * Fintype.card (Pts σ 1 b (restrict β)) := by
  have hq : 1 < p^b := one_lt_pow₀ (Fact.out : p.Prime).one_lt (NeZero.ne b)
  have hu := count_all σ ht hb
  have hl := count_all σ (β:=restrict β) (b:=b) (fun j => ht (some j)) (fun j => hb (some j))
  rw [Fintype.card_option,pow_succ',pow_succ',← mul_assoc,hl,← mul_assoc] at hu
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.sub_pos_of_lt hq) _) hu.symm

def blend (x : I → J → Bar p) (z : I → Bar p) : I → Option J → Bar p :=
  fun i => graft (z i) (x i)

omit [DecidableEq J] in
lemma xt_blend (x : I → J → Bar p) (z : I → Bar p) (w : I → Option J → ℕ) :
    xt (blend x z) w = (∏ i, teichLift p (z i) ^ w i none) *
      xt x (fun i => restrict (w i)) := by
  simp only [xt,Fintype.prod_option,blend,graft,prod_mul_distrib,restrict]

def cutSum (b : ℕ) [NeZero b] (β : Option J → Bar p) (w : I → Option J → ℕ) :=
  ∑ z : V σ p b, ∑ x : Pts σ 1 b (restrict β),
    (pin σ (p^b) 0 z.val:ℂ_[p]) * xt (blend x.val z.val) w

theorem cut_monomial [Nonempty I] {β : Option J → Bar p}
    (ht : invariant 1 (p^b) β) (hb : ∀ j, β j ≠ 0) (w : I → Option J → ℕ) :
    (Fintype.card (Pts σ 1 b β):ℂ_[p]) * ((p^b:ℕ) - 1:ℕ) *
      cutTrace σ (p^b) (fun j => teichLift p (β j)) w = -cutSum σ b β w := by
  have hq := one_lt_pow₀ (Fact.out : p.Prime).one_lt (NeZero.ne b)
  have h := column_sum σ 1 (β:=restrict β) (b:=b) (fun j => ht (some j))
    (fun j => hb (some j)) (fun i => restrict (w i))
  have he : cutSum σ b β w =
      (∑ z : V σ p b, (pin σ (p^b) 0 z.val:ℂ_[p]) *
        ∏ i, teichLift p (z.val i)^w i none) *
       ∑ x : Pts σ 1 b (restrict β), xt x.val (fun i => restrict (w i)) := by
    unfold cutSum
    rw [sum_mul]
    exact sum_congr rfl fun z _ => by simp only [xt_blend,mul_assoc,mul_sum]
  rw [he,pinned_sum,← Nat.cast_mul,count_cut σ ht hb,Nat.cast_mul,
    cutTrace_eq σ hq.le]
  simp only [xt,← h]
  split
  · rw [mul_neg,mul_assoc]
    rfl
  · rw [mul_zero,zero_mul,neg_zero]
end Pins
end GammaProg
end
end

/- Tally -/
section
noncomputable section
open Finset GammaDwork GammaProg.RH GammaProg.RH.Toric
open Descent GpFruit.Silent GpFruit.Fiber
open scoped Classical
namespace GammaProg.Pins
variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
variable {p b Q : ℕ} [Fact p.Prime] [NeZero b] (σ : Equiv.Perm I)

open Fibre Table GpFruit GpFruit.Grid GpFruit.Pivot GpFruit.LinearTheta
variable {a : ℕ} {α β : Fin (a+1) → Bar p}

def tail (α : Fin (a+1) → Bar p) := fun j : Fin a => α j.succ

def translateV (r : Bar p) (hr : r = r^(p^b)) : V σ p b ≃ V σ p b where
  toFun z := ⟨fun i => z.val i + r,fun i => by
    change z.val (σ i) + r = (z.val i + r)^(p^b)
    rw [move,add_pow_char_pow,← hr]⟩
  invFun u := ⟨fun i => u.val i - r,fun i => by
    change u.val (σ i) - r = (u.val i - r)^(p^b)
    rw [move,sub_pow_char_pow,← hr]⟩
  left_inv _ := Subtype.ext (funext fun _ => add_sub_cancel_right _ _)
  right_inv _ := Subtype.ext (funext fun _ => sub_add_cancel _ _)

omit [Fintype I] in
lemma line_eq (x : I → Option (Fin a) → Bar p) (l : Fin a) (i : I) :
    evalLine (fun _ => site α) x l i = Marked.matrix α l none +
      ∑ j, Marked.matrix α l (some j) * x i ((finSuccEquiv a) j) := by
  simp only [evalLine,site,Option.map_none,Option.map_some]
  rw [← Equiv.sum_comp (finSuccEquiv a) (fun j =>
    Marked.matrix α l (some ((finSuccEquiv a).symm j)) * x i j)]
  simp

omit [Fintype I] in
lemma vanish_iff (hi : Function.Injective α) (x : I → Fin a → Bar p) (z : I → Bar p) :
    vanishes (fun _ => site α) (blend x z) ↔
      ∀ i j, x i j = z i + α 0 - tail α j := by
  constructor
  · intro h i j
    have he := Marked.dual_sum hi (fun k => blend x z i ((finSuccEquiv a) k))
      (fun l => (line_eq _ _ _).symm.trans (h l i)) j.succ
    exact eq_sub_of_add_eq (by simpa [tail,blend,graft] using he)
  intro h l i
  have he (k : Fin (a+1)) : blend x z i ((finSuccEquiv a) k) = z i + α 0 - α k := by
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [blend,graft]
    · simpa [blend,graft,tail] using h i j
  rw [line_eq]
  simp only [he]
  exact affine_on (Marked.lines hi) _ l

variable {σ} (hα : invariant 1 (p^b) α)


lemma restricted (β : Fin (a+1) → Bar p) : restrict (values β) = tail β := by
  funext j
  simp [restrict,values,tail]

variable (σ)

lemma one_point (hp : 2 ≤ p) (hi : Function.Injective α) (ha : invariant 1 (p^b) α)
    (z : V σ p b) (x : Pts σ 1 b (restrict (values β))) :
    (∑ y : Fin a → V σ p b, block σ b (fun _ => site α) (blend x.val z.val) y) =
      if ∀ i j, x.val i j = z.val i + α 0 - tail α j
      then (scale I (Fin a) (p^b) : ℂ_[p]) else 0 := by
  have hr : rotate (1 : Equiv.Perm (Fin (a+1))) = 1 := by
    ext i
    simp [rotate,Equiv.permCongr_apply]
  have h : follows σ 1 (p^b) (fun _ => site α) := fun _ l j => by
    rw [← hr]
    exact site_turn hi ha l j
  let T := blend x.val z.val
  let w : Pts σ 1 b (fun j => ∏ i, T i j) := ⟨T,fun i j => by
    cases j with
    | none => exact z.property i
    | some j => exact x.property.move i j,fun j => rfl⟩
  obtain ⟨ι⟩ := PhasePath.cp_equiv p
  apply ι.injective
  simp only [← vanish_iff hi x.val z.val,map_sum,apply_ite ι,map_zero,map_natCast]
  refine Eq.trans ?_ (per_point σ 1 _ h w ι)
  refine sum_congr ?_ fun y _ => block_eq σ 1 hp h w y ι
  ext
  simp

lemma over_z (hp : 2 ≤ p) (hi : Function.Injective α) (ha : invariant 1 (p^b) α)
    (β : Fin (a+1) → Bar p) (z : V σ p b) :
    (∑ x : Pts σ 1 b (restrict (values β)), ∑ y : Fin a → V σ p b,
      block σ b (fun _ => site α) (blend x.val z.val) y) =
      if translateV σ (α 0) (ha 0) z ∈ Toric.Table.words σ b (tail α) (tail β)
      then (scale I (Fin a) (p^b) : ℂ_[p]) else 0 := by
  let u := translateV σ (α 0) (ha 0) z
  have ht : invariant 1 (p^b) (tail α) := fun j => ha j.succ
  simp only [one_point σ hp hi ha]
  rw [restricted]
  split
  · rename_i hu
    rw [sum_eq_single_of_mem (matrixOf σ 1 u hu ht) (mem_univ _)]
    · exact ite_eq_left (fun _ _ => rfl)
    intro x _ hx
    exact ite_eq_right fun h => hx (Subtype.ext (funext fun i => funext (h i)))
  rename_i hu
  refine sum_eq_zero fun x _ => ite_eq_right fun h => hu ?_
  change u ∈ Toric.Table.words σ b (tail α) (tail β)
  exact Marked.word_in σ fun j =>
    (prod_congr rfl fun i _ => (h i j).symm).trans (x.property.prod j)

omit [NeZero b] in
lemma shift_mark (ha : invariant 1 (p^b) α) (z : V σ p b) :
    pin σ (p^b) 0 z.val =
    pin σ (p^b) (α 0) (translateV σ (α 0) (ha 0) z).val := by
  unfold pin
  exact prod_congr rfl fun j _ => by simp [translateV,localWeight]

def tally (b : ℕ) [NeZero b] (α β : Fin (a+1) → Bar p) : ℤ :=
  ∑ u ∈ Toric.Table.words σ b (tail α) (tail β), pin σ (p^b) (α 0) u.val

lemma tally_eq (hp : 2 ≤ p) (hi : Function.Injective α) (ha : invariant 1 (p^b) α)
    (β : Fin (a+1) → Bar p) :
    (∑ z : V σ p b, ∑ x : Pts σ 1 b (restrict (values β)), ∑ y : Fin a → V σ p b,
      (pin σ (p^b) 0 z.val:ℂ_[p]) * block σ b (fun _ => site α) (blend x.val z.val) y) =
      (tally σ b α β:ℂ_[p]) * (scale I (Fin a) (p^b):ℂ_[p]) := by
  simp only [← mul_sum,over_z σ hp hi ha,tally,Int.cast_sum,sum_mul]
  have he (f : V σ p b → ℂ_[p]) :
      (∑ u ∈ Toric.Table.words σ b (tail α) (tail β), f u) =
        ∑ u : V σ p b, if u ∈ Toric.Table.words σ b (tail α) (tail β) then f u else 0 := by
    rw [← sum_filter]
    simp
  conv_rhs => rw [he,← Equiv.sum_comp (translateV σ (α 0) (ha 0))]
  refine sum_congr rfl fun z _ => ?_
  rw [shift_mark σ ha,mul_ite,mul_zero]

theorem series_tally (hp : 2 ≤ p) (hi : Function.Injective α) (ha : invariant 1 (p^b) α)
    (β : Fin (a+1) → Bar p) :
    HasSum (fun k : Terms b I (Fin a) (Option (Fin a)) =>
      coeff (fun _ => site α) k * cutSum σ b (values β) (colW p k) *
        affineSum (p:=p) σ b (affW p k))
      ((tally σ b α β:ℂ_[p]) * (scale I (Fin a) (p^b):ℂ_[p])) := by
  rw [← tally_eq σ hp hi ha]
  refine (hasSum_sum fun z _ => hasSum_sum fun x _ => hasSum_sum fun y _ =>
    (expansion_at σ (fun _ => site α) hp (blend x.val z.val) y).mul_left _).congr_fun
    fun k => ?_
  rw [affineSum_eq,cutSum]
  conv_lhs =>
    lhs
    rw [mul_sum]
  rw [sum_mul]
  refine sum_congr rfl fun z _ => ?_
  conv_lhs =>
    lhs
    rw [mul_sum]
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  exact sum_congr (by ext; simp) fun y _ => by ring
end Pins
end GammaProg
end
end

/- Cuts -/
section
-- Restricted trace adapted from DswStepPerturbedSawinSum/Traces and SingleRow
-- by @xiao-qiu-qiu, 10423e4295.

noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.RH.Toric
open scoped Classical
namespace GammaProg.Pins
open Descent Fibre Table GpFruit GpFruit.Silent GpFruit.Fiber
open GpFruit.Grid GpFruit.Word GpFruit.Pivot
variable {I B J : Type} [Fintype I] [Fintype B] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {p b a : ℕ} [Fact p.Prime] [NeZero b] (σ : Perm I)

def cutTerm (c : I → B → Option (Option J) → Bar p) (β : Option J → Bar p)
    (k : Terms b I B (Option J)) :=
  Grid.coeff c k * cutTrace σ (p^b) (fun j => teichLift p (β j)) (colW p k) *
    (∏ l, rowTrace σ p b (fun i => affW p k i l))

def cutIndependent (b : ℕ) [NeZero b] (c : I → B → Option (Option J) → Bar p)
    (β : Option J → Bar p) :=
  (∑' k : Terms b I B (Option J), cutTerm σ c β k) / (scale I B (p^b):ℂ_[p])

def cutCircle (b : ℕ) [NeZero b] (c : I → B → Option (Option J) → Bar p)
    (β : Option J → Bar p) :=
  Grid.ratio σ (1:Perm (Option J)) p b * cutIndependent σ b c β

lemma cut_term_eq [Nonempty I] {β : Option J → Bar p}
    (ht : Toric.Descent.invariant 1 (p^b) β) (hβ : ∀ j, β j ≠ 0)
    (c : I → B → Option (Option J) → Bar p) (k : Terms b I B (Option J)) :
    ((1:ℂ_[p]) - (p^b:ℕ)) * (Fintype.card (Pts σ 1 b β):ℂ_[p]) * cutTerm σ c β k =
      ySign I B σ ℂ_[p] *
        (Grid.coeff c k * cutSum σ b β (colW p k) * affineSum (p:=p) σ b (affW p k)) := by
  have he := cut_monomial σ ht hβ (colW p k)
  rw [Nat.cast_sub (pow_pos (Fact.out : p.Prime).pos b),Nat.cast_one] at he
  rw [cutTerm,all_rows σ (affW p k),← neg_eq_iff_eq_neg.mpr he,ySign,affineSum]
  ring

variable {α β : Fin (a+1) → Bar p}

omit [NeZero b] in
lemma fixed_values (hβ : Toric.Descent.invariant 1 (p^b) β) :
    Toric.Descent.invariant 1 (p^b) (values β) := fun _ => hβ _

theorem cut_words [Nonempty I] (hp : 2 ≤ p) (hi : Function.Injective α)
    (ha : Toric.Descent.invariant 1 (p^b) α) (ht : Toric.Descent.invariant 1 (p^b) β) (hβ : ∀ j, β j ≠ 0) :
    ((1:ℂ_[p]) - (p^b:ℕ)) * cutCircle σ b (fun _ => site α) (values β) =
      orientation σ (1:Perm (Option (Fin a))) ℂ_[p] *
        ySign I (Fin a) σ ℂ_[p] * (tally σ b α β:ℂ_[p]) := by
  have hq := scale_ne p b I (Fin a)
  have hd : Grid.ratio σ (1:Perm (Option (Fin a))) p b =
      orientation σ (1:Perm (Option (Fin a))) ℂ_[p] *
      Fintype.card (Pts σ 1 b (values β)) :=
    det_ratio σ 1 (fixed_values ht) (values_ne hβ)
  have hs := (series_tally σ hp hi ha β).mul_left (ySign I (Fin a) σ ℂ_[p])
  have hz := hs.congr_fun (fun k => cut_term_eq σ (fixed_values ht) (values_ne hβ)
    (fun _ => site α) k)
  have hx := hz.tsum_eq
  rw [tsum_mul_left] at hx
  rw [cutCircle,cutIndependent,hd]
  field_simp
  linear_combination orientation σ (1:Perm (Option (Fin a))) ℂ_[p] * hx

def cutWeight (q : ℕ) (β : Option J → Bar p) {d : Option J → ℕ}
    (s : ColumnLayer 1 q d) :=
  if none ∈ s.val then columnWeight 1 (fun j => teichLift p (β j)) s else 0

variable (c : I → B → Option (Option J) → Bar p) (v : Option J → Bar p)

theorem mask_layer (k : Terms b I B (Option J)) :
    (∑ z : Option J → Fin (p^b), ∑ s : ColumnLayer 1 (p^b) (digits z),
      cutWeight (p^b) v s * ∑ N : B → Mask σ, affineSign σ p N *
        GpFruit.Word.term σ 1 c (missing σ N) z k) =
      cutTerm σ c v k / (scale I B (p ^ b) : ℂ_[p]) := by
  rw [cutTerm,cutTrace,mul_sum,Finset.sum_mul,Finset.sum_div]
  refine sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_mul,GpFruit.Word.mask_sum]
  unfold chooseLast cutWeight
  split
  · ring
  · simp

variable [Nonempty I]

def cutSuper (b : ℕ) [NeZero b] (hp : 2 ≤ p) :=
  ∑ z : Option J → Fin (p ^ b), ∑ s : ColumnLayer 1 (p ^ b) (digits z),
    cutWeight (p^b) v s * ∑ N : B → Mask σ, affineSign σ p N *
      nuclearTrace (cycleOp σ 1 c s.val (missing σ N) z hp)

theorem cut_hasSum (hp : 2 ≤ p) :
    HasSum (fun k : Terms b I B (Option J) =>
      cutTerm σ c v k / (scale I B (p ^ b) : ℂ_[p]))
      (cutSuper σ c v b hp) := by
  unfold cutSuper
  refine (hasSum_sum fun z _ => hasSum_sum fun s _ => (hasSum_sum fun N _ =>
    (cycle_hasSum σ 1 c s.val (missing σ N) z hp s.property.2).mul_left
      (affineSign σ p N)).mul_left (cutWeight (p^b) v s)).congr_fun
    fun k => (mask_layer σ c v k).symm

theorem cut_rows (hp : 2 ≤ p) :
    cutIndependent σ b c v =
      ∑ z : Option J → Fin (p ^ b), ∑ s : ColumnLayer 1 (p ^ b) (digits z),
        cutWeight (p^b) v s *
        ∑ M : Cycles σ → Finset B, (∏ u, (-1 : ℂ_[p]) ^ (M u).card) *
          ∑' x : I → Raw.Index B (Option J), ∏ i,
            matrixEntry (rowOp 1 (c i) s.val (M (cycleId σ i)) z hp) (x (σ i)) (x i) := by
  have he := (cut_hasSum σ c v (b:=b) hp).tsum_eq
  rw [tsum_div_const] at he
  rw [cutIndependent,he,cutSuper]
  refine sum_congr rfl fun z _ => sum_congr rfl fun s _ => ?_
  refine congrArg (cutWeight (p^b) v s * ·) ?_
  symm
  refine Fintype.sum_equiv (byCycle σ B) _ _ fun M => ?_
  rw [sign_byCycle, missing_byCycle,
    ← (cycle_tensor σ 1 c s.val (fun i => M (cycleId σ i)) z hp).tsum_eq]

theorem cut_loop {S : Stage p J} (hp : 2 ≤ p) (h : Stage.Move S S b 1) :
    cutIndependent σ b (fun _ => S.coeff) S.β =
      ∑ z : Option J → Fin (p^b), ∑ s : ColumnLayer 1 (p^b) (digits z),
        cutWeight (p^b) S.β s * Stage.loop hp σ S S b 1 s.val.card z := by
  rw [cut_rows σ _ _ hp]
  refine sum_congr rfl fun z _ => sum_congr rfl fun s _ => ?_
  exact congrArg (fun x => cutWeight (p^b) S.β s * x) (Stage.loop_rows hp σ h s.property.2)
end Pins
end GammaProg
end
end

/- CutPowers -/
section
-- Restricted cycle formula adapted from DswStepPerturbedSawinSum/Transitions
-- and Images by @xiao-qiu-qiu, 10423e4295.

noncomputable section
open Finset Equiv GammaDwork GammaProg.RH.Toric
open scoped Classical
namespace GammaProg.Pins
open GpFruit GpFruit.Digits GpFruit.Stage GpFruit.Nuclear.Cube
variable {p t n k d : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B] [LinearOrder A]
variable {S : Stage p B} {π : Perm (Option B)} {I : Finset (Option B)}
variable (e : A ≃ Fin d ⊕ Fin k) (hp : 2 ≤ p) (hb : 1 ≤ Fintype.card B)

theorem paired_pos [NeZero n] (h : Move S S n π)
    (hi : I.card = t) (ht : 0 < t) (a : Darts (p^n) I) :
    Stage.mean e p (fun σ => paired hp σ S n π t a.val) =
      nuclearTrace ((project e p B t).comp (branch A hp hb h hi a)) := by
  rw [mean_branch]
  cases t with
  | zero => omega
  | succ t =>
    apply congrArg (Stage.mean e p)
    funext σ
    rw [trim_comp_succ]
    exact positive_return hb hp σ h _ (selected hp hb h _ hi a)

variable [LinearOrder (Option B)]

theorem mean_pos [NeZero n] (h : Move S S n π) (hi : I.card = t) (ht : 0 < t) :
    Stage.mean e p (fun σ => Digits.blend S.scalar π I
       (fun a : Darts (p^n) I => paired hp σ S n π t a.val)) =
      nuclearTrace ((project e p B t).comp (transfer A hp hb S S n π t I)) := by
  rw [transfer_eq A hp hb h hi,trace_blend S.scalar π I _ _ (branch_nuc A hp hb h hi),
    mean_blend e S.scalar π I (fun a : Darts (p^n) I => fun σ => paired hp σ S n π t a.val)]
  exact congrArg (Digits.blend S.scalar π I) (funext (paired_pos e hp hb h hi ht))

theorem cut_circle [NeZero n] [Nonempty A] (σ : Perm A) (h : Move S S n π) (hπ : π = 1) :
    cutCircle σ n (fun _ => S.coeff) S.β =
      ∑ I ∈ univ.filter (fun I : Finset (Option B) => send π I = I ∧ none ∈ I),
        (-1:ℂ_[p])^I.card * Digits.blend S.scalar π I
            (fun a : Darts (p^n) I => paired hp σ S n π I.card a.val) := by
  subst π
  rw [cutCircle,cut_loop σ hp h]
  let F (I : Finset (Option B)) (z : Option B → Fin (p^n)) :=
    if none ∈ I then paired hp σ S n 1 I.card z else 0
  refine Eq.trans ?_ ((change_order 1 (p^n) S.scalar F).trans ?_)
  · simp only [Finset.mul_sum]
    refine sum_congr (by ext; simp) fun z _ => sum_congr (by ext; simp) fun u _ => ?_
    by_cases hu : none ∈ u.val
    · simp only [cutWeight,F,hu,ite_true,paired]
      rw [mul_left_comm]
      congr! 5
    · simp [cutWeight,F,hu]
  conv_rhs => rw [← filter_filter,sum_filter]
  refine sum_congr (by ext; simp) fun I _ => ?_
  by_cases hv : none ∈ I
  · simp only [F,hv,ite_true]
  · simp [F,hv,Digits.blend]

def selectedSum {J : Type} [Fintype J] [LinearOrder J] {X : ℕ → Type}
    (C : Data p J X) (j : ℕ) (i : J) :=
  ∑ I ∈ univ.filter (fun I : Finset J => send (C.π^j) I = I ∧ i ∈ I),
    (-1:ℂ_[p])^I.card * nuclearTrace ((C.proj I.card).comp (C.iterate I.card I j))

theorem cut_powers [Nonempty A] [NeZero n] (s : Steps S S n π) (j : ℕ) [NeZero j]
    (hj : π^j = 1) :
    Stage.mean e p (fun σ => cutCircle σ (n*j) (fun _ => S.coeff) S.β) =
      selectedSum (cube e hp hb s) j none := by
  simp only [cut_circle hp _ (s.move.repeat j) hj]
  rw [mean_sum e _ (fun I σ => (-1:ℂ_[p])^I.card * Digits.blend S.scalar (π^j) I
    (fun a : Darts (p^(n*j)) I => paired hp σ S (n*j) (π^j) I.card a.val))]
  unfold selectedSum
  refine sum_congr (by ext; simp only [mem_filter]; rfl) fun I hI => ?_
  simp only [mem_filter] at hI
  have hi : 0 < I.card := card_pos.mpr ⟨none,hI.2.2⟩
  rw [iterate_cube e hp hb s (I:=I) rfl j (NeZero.pos j),
    mean_mul e _ (fun σ => Digits.blend S.scalar (π^j) I
       (fun a : Darts (p^(n*j)) I => paired hp σ S (n*j) (π^j) I.card a.val)),
    mean_pos e hp hb (s.move.repeat j) rfl hi]
  rfl
end Pins
end GammaProg
end
end

/- SplitMarks -/
section
noncomputable section
open Finset Equiv Polynomial GammaProg.RH.Toric GammaProg.RH
open scoped Classical
namespace GammaProg.Pins
open GpFruit.Silent
variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
variable {p b d n k m : ℕ} [Fact p.Prime] [NeZero b]

variable {σ : Perm I} {c : I → B}

omit [Fintype I] in
lemma quo_pow (σ : Perm I) (i : I) (l : ℕ) : cycleId σ ((σ^l) i) = cycleId σ i := by
  induction l with
  | zero => rfl
  | succ l ih => rw [pow_succ',Perm.mul_apply,cycleId_step,ih]

def labelEq (h : Word.Partition σ c) : Cycles σ ≃ B := by
  let f : Cycles σ → B := Quotient.lift c (by
    intro i j hij
    obtain ⟨l,rfl⟩ := Perm.SameCycle.exists_nat_pow_eq hij
    clear hij
    induction l with
    | zero => rfl
    | succ l ih => rw [pow_succ',Perm.mul_apply,h.step,ih])
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro u v he
    obtain ⟨i,rfl⟩ := Quotient.exists_rep u
    obtain ⟨j,rfl⟩ := Quotient.exists_rep v
    obtain ⟨l,rfl⟩ := h.reach i j he
    exact (quo_pow σ i l).symm
  · intro z
    obtain ⟨i,rfl⟩ := h.surj z
    exact ⟨cycleId σ i,rfl⟩

theorem pin_via (h : Word.Partition σ c) (z : Bar p) (Q : ℕ) (x : I → Bar p) :
    pin σ Q z x = ∏ j, (Word.localTerm c z Q x j + 1) := by
  unfold pin
  refine Fintype.prod_equiv (labelEq h) _ _ fun u => ?_
  have eq (i) : c i = labelEq h u ↔ cycleId σ i = u := by
    change (labelEq h) (cycleId σ i) = labelEq h u ↔ _
    exact (labelEq h).injective.eq_iff
  have hc : Fintype.card {i // c i = labelEq h u} = Fintype.card (Rows σ u) :=
    Fintype.card_congr (Equiv.subtypeEquivRight eq)
  have he : (∀ i, c i = labelEq h u → x i = z) ↔ (∀ i : Rows σ u, x i.val = z) := by
    simp only [eq,Rows,Subtype.forall]
  simp only [localWeight,Word.localTerm,hc,he]

variable (σ : Perm I) (τ : Perm J)

omit [Fintype I] [Fintype J] in
lemma sum_pow (l : ℕ) :
    (Equiv.sumCongr σ τ : Perm (I ⊕ J))^l = Equiv.sumCongr (σ^l) (τ^l) := by
  induction l with
  | zero => ext (i|j) <;> rfl
  | succ l ih =>
    rw [pow_succ',ih,pow_succ',pow_succ']
    ext (i|j) <;> rfl

def both := Sum.map (cycleId σ) (cycleId τ)

theorem both_part : Word.Partition (Equiv.sumCongr σ τ) (both σ τ) := by
  constructor
  · rintro (i|j)
    · obtain ⟨i,rfl⟩ := Quotient.exists_rep i
      exact ⟨Sum.inl i,rfl⟩
    obtain ⟨j,rfl⟩ := Quotient.exists_rep j
    exact ⟨Sum.inr j,rfl⟩
  · rintro (i|j)
    · exact congrArg Sum.inl (cycleId_step σ i)
    exact congrArg Sum.inr (cycleId_step τ j)
  · rintro (x|x) (y|y) h <;> simp only [both,Sum.map_inl,Sum.map_inr,Sum.inl.injEq,
      Sum.inr.injEq,reduceCtorEq] at h
    · obtain ⟨l,rfl⟩ := (Word.orbit_partition σ).reach x y h
      exact ⟨l,by rw [sum_pow]; rfl⟩
    obtain ⟨l,rfl⟩ := (Word.orbit_partition τ).reach x y h
    exact ⟨l,by rw [sum_pow]; rfl⟩

omit [Fintype B] in
lemma count_c {c : I → B} (j : B) :
    Fintype.card {i // c i = j} = ∑ i, if c i = j then 1 else 0 := by
  simp [Fintype.card_subtype, sum_boole]

lemma left_mark (z : Bar p) (Q : ℤ) (x : I → Bar p) (y : J → Bar p) (j : Cycles σ) :
    Word.localTerm (both σ τ) z Q (Sum.elim x y) (Sum.inl j) =
      Word.localTerm (cycleId σ) z Q x j := by
  simp only [Word.localTerm,count_c,Fintype.sum_sum_type]
  simp only [Sum.forall,both,Sum.map_inl,Sum.map_inr,Sum.inl.injEq,
    reduceCtorEq,ite_false,Sum.elim_inl,Sum.elim_inr,false_implies,implies_true,
    and_true,sum_const_zero,add_zero]
  congr! 7

lemma right_mark (z : Bar p) (Q : ℤ) (x : I → Bar p) (y : J → Bar p) (j : Cycles τ) :
    Word.localTerm (both σ τ) z Q (Sum.elim x y) (Sum.inr j) =
      Word.localTerm (cycleId τ) z Q y j := by
  simp only [Word.localTerm,count_c,Fintype.sum_sum_type]
  simp only [Sum.forall,both,Sum.map_inl,Sum.map_inr,Sum.inr.injEq,
    reduceCtorEq,ite_false,Sum.elim_inl,Sum.elim_inr,false_implies,implies_true,
    true_and,sum_const_zero,zero_add]
  congr! 7

theorem pin_split (z : Bar p) (Q : ℕ) (x : I → Bar p) (y : J → Bar p) :
    pin (Equiv.sumCongr σ τ) Q z (Sum.elim x y) = pin σ Q z x * pin τ Q z y := by
  rw [pin_via (both_part σ τ),Fintype.prod_sum_type,
    pin_via (Word.orbit_partition σ),pin_via (Word.orbit_partition τ)]
  simp only [left_mark,right_mark]
  rfl

theorem pin_mark (σ : Perm (Fin n)) (z : Bar p) (Q : ℕ) (x : Fin n → Bar p) :
    pin σ Q z x = Word.mark z Q σ x := by
  rw [pin_via (Word.orbit_partition σ),Word.mark_orbits]

open Word
variable {K : Type} [Field K] [Fintype K] (f : K →+* Bar p) (hq : Fintype.card K = p^b)

def total (b : ℕ) [NeZero b] (k d : ℕ) (α β : Fin (m+1) → Bar p) :=
  ∑ σ : Perm (Fin d), ∑ τ : Perm (Fin k),
    twist τ * tally (Equiv.sumCongr σ τ) b α β

lemma tally_pair {g : K[X]} (hg : Squarefree g) (a : K[X]) (r : K)
    (α β : Fin (m+1) → Bar p) (hr : f r = α 0)
    (hα : ∀ z, z ∈ (g.map f).roots ↔ ∃ j, tail α j = z)
    (hβ : ∀ j, tail β j = (-1:Bar p)^(d+k) * eval (tail α j) (a.map f))
    (σ : Perm (Fin d)) (τ : Perm (Fin k)) :
    tally (Equiv.sumCongr σ τ) b α β =
    ∑ u : Descent.V σ p b, ∑ v : Descent.V τ p b,
      mark (f r) (p^b:ℕ) σ u.val * mark (f r) (p^b:ℕ) τ v.val *
      point 1 a g ((polyOf f hq v).val * (polyOf f hq u).val) := by
  rw [tally,Toric.Table.words,sum_filter,← Equiv.sum_comp (joinEquiv p b σ τ),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have he := word_iff f hq rfl hg a (tail α) (tail β) hα hβ u v
  have hc : pin (Equiv.sumCongr σ τ) (p^b) (α 0) (joinEquiv p b σ τ (u,v)).val =
      mark (f r) (p^b:ℕ) σ u.val * mark (f r) (p^b:ℕ) τ v.val := by
    rw [hr,← pin_mark,← pin_mark]
    exact pin_split σ τ (α 0) (p^b) u.val v.val
  simp only [hc,point,one_mul,← he,mul_ite,mul_one,mul_zero]

include hq in
theorem total_twinned {g : K[X]} (hg : Squarefree g) (a : K[X]) (r : K)
    (α β : Fin (m+1) → Bar p) (hr : f r = α 0)
    (hα : ∀ z, z ∈ (g.map f).roots ↔ ∃ j, tail α j = z)
    (hβ : ∀ j, tail β j = (-1:Bar p)^(d+k) * eval (tail α j) (a.map f)) :
    total b k d α β = twinned f hq r (p^b:ℕ) k d (point 1 a g) := by
  simp only [total,tally_pair f hq hg a r α β hr hα hβ,twinned,Word.tally,tag,
    ite_true,Bool.false_eq_true,ite_false,one_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  conv_lhs =>
    arg 2
    ext σ
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun σ _ => sum_congr rfl fun u _ => by ring
end Pins
end GammaProg
end
end

/- Shifted -/
section
noncomputable section
open Finset Equiv Polynomial GammaProg.RH.Toric GammaProg.RH
open scoped Classical
namespace GammaProg.Pins
open GpFruit.Silent
variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
variable {p b d n k m : ℕ} [Fact p.Prime] [NeZero b]

open Word Labels GammaBezoutAux
variable {α β : Fin (m+1) → Bar p}
variable {K : Type} [Field K] [Fintype K] (f : K →+* Bar p) (hq : Fintype.card K = p^b)

def inverseVals (α : Fin (m+1) → Bar p) := fun j => (tail α j - α 0)⁻¹

def advanced (α β : Fin (m+1) → Bar p) (h : ℕ) :=
  fun j => (-inverseVals α j)^h * tail β j

omit [NeZero b] in
lemma regular_tail (h : Regular b 1 α β) : Regular b 1 (tail α) (tail β) :=
  ⟨fun _ _ he => Fin.succ_injective _ (h.distinct he),
   fun j => h.roots j.succ,fun j => h.values j.succ,fun j => h.units j.succ⟩

omit [NeZero b] in
lemma sub_ne (hi : Function.Injective α) (j : Fin m) : tail α j - α 0 ≠ 0 :=
  sub_ne_zero.mpr fun h => Fin.succ_ne_zero j (hi h)

omit [NeZero b] in
lemma inverse_regular (h : Regular b 1 α β) : Regular b 1 (tail α) (inverseVals α) := by
  refine ⟨(regular_tail h).distinct,(regular_tail h).roots,?_,
    fun j => inv_ne_zero (sub_ne h.distinct j)⟩
  intro j
  change (α j.succ - α 0)⁻¹ = ((α j.succ - α 0)⁻¹)^(p^b)
  rw [inv_pow,sub_pow_char_pow,← h.roots,← h.roots]
  rfl

omit [NeZero b] in
lemma advance_regular (h : Regular b 1 α β) (l : ℕ) :
    Regular b 1 (tail α) (advanced α β l) := by
  refine ⟨(regular_tail h).distinct,(regular_tail h).roots,?_,fun j =>
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr ((inverse_regular h).units j))) (h.units _)⟩
  intro j
  let F := iterateFrobenius (Bar p) p b
  change _ = F ((-inverseVals α j)^l * tail β j)
  rw [map_mul,map_pow,map_neg]
  have hu : F (inverseVals α j) = inverseVals α j := ((inverse_regular h).values j).symm
  have hv : F (tail β j) = tail β j := ((regular_tail h).values j).symm
  rw [hu,hv]
  rfl

include hq in
lemma setup (h : Regular b 1 α β) (n : ℕ) [DecidableEq K] :
    ∃ (g a R : K[X]) (r : K), Squarefree g ∧ f r = α 0 ∧
      (∀ z, z ∈ (g.map f).roots ↔ ∃ j, tail α j = z) ∧
      (∀ j, tail β j = (-1:Bar p)^n * eval (tail α j) (a.map f)) ∧
      g ∣ (X-C r)*R-1 ∧
      ∀ j, eval (tail α j) (R.map f) = inverseVals α j := by
  obtain ⟨r,hr⟩ := (fixed_bar f hq (α 0)).mp (h.roots 0).symm
  obtain ⟨g,_,hs,hg,a,_,ha⟩ := (regular_tail h).polys f hq n
  obtain ⟨R,hR⟩ := (inverse_regular h).interpolate f hq 0
  simp only [pow_zero,one_mul] at hR
  have hx (z) : z ∈ (g.map f).roots ↔ ∃ j, tail α j = z := by
    rw [hg,rootPoly_roots,bag,Multiset.mem_map]
    simp
  refine ⟨g,a,R,r,hs,hr,hx,fun j => congrFun ha.symm j,?_,hR⟩
  rw [dvd_iff_eval f hs (tail α) hx]
  intro j
  simp only [Polynomial.map_sub,Polynomial.map_mul,map_X,map_C,Polynomial.map_one,
    eval_sub,eval_mul,eval_X,eval_C,eval_one,hr,hR,inverseVals,mul_inv_cancel₀ (sub_ne h.distinct j),
    sub_self]

omit [Fintype K] in
lemma advance_target {a R : K[X]} (hβ : ∀ j, tail β j =
    (-1:Bar p)^n * eval (tail α j) (a.map f))
    (hR : ∀ j, eval (tail α j) (R.map f) = inverseVals α j)
    {u l : ℕ} (hu : u+l=n) :
    target f u (R^l*a) ∘ tail α = advanced α β l := by
  funext j
  simp only [Function.comp_apply,target,Polynomial.map_mul,Polynomial.map_pow,
    eval_mul,eval_pow,hR,advanced,hβ,← hu,pow_add,← neg_one_mul (inverseVals α j),mul_pow]
  have he : (-1:Bar p)^l * (-1:Bar p)^l = 1 := by
    rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  linear_combination -((-1:Bar p)^u * inverseVals α j^l * eval (tail α j) (a.map f)) * he

def band (b : ℕ) [NeZero b] (k d : ℕ) (α β : Fin (m+1) → Bar p) : ℤ :=
  ∑ i ∈ range (k+1), ((p^b:ℕ):ℤ)^i * ∑ j ∈ range (d+1), if j ≤ 1 then
    ((p^b:ℕ):ℤ)^j * measured b (k-i+(d-j)) (d-j) 1 (tail α) (advanced α β (i+j)) else 0

lemma parity (m : ℕ) {j d : ℕ} (hj : j ≤ d) :
    (-1:ℤ)^m * (-1:ℤ)^d * Word.coeff false j =
      if j ≤ 1 then twist (1:Perm (Fin m)) * (-1:ℤ)^(d-j) else 0 := by
  simp only [twist,Fintype.card_fin,map_one,Units.val_one,mul_one,Word.coeff,
    Bool.false_eq_true,ite_false]
  rcases j with _|_|j
  · simp
  · rw [show d = d-1+1 by omega,pow_succ (-1:ℤ) (d-1)]
    simp
  · simp

include hq in
lemma term_band {g a R : K[X]} (hs : Squarefree g)
    (hα : ∀ z, z ∈ (g.map f).roots ↔ ∃ j, tail α j = z)
    (hβ : ∀ j, tail β j = (-1:Bar p)^(d+k) * eval (tail α j) (a.map f))
    (hR : ∀ j, eval (tail α j) (R.map f) = inverseVals α j)
    {i j : ℕ} (hi : i ≤ k) (hj : j ≤ d) :
    (-1:ℤ)^m * (-1:ℤ)^d *
      (((p^b:ℕ):ℤ)^j * Word.coeff false j *
        signedClass (k-i+(d-j)) (d-j) g (R^(i+j)*a)) =
    if j ≤ 1 then ((p^b:ℕ):ℤ)^j *
      measured b (k-i+(d-j)) (d-j) 1 (tail α) (advanced α β (i+j)) else 0 := by
  rw [← advance_target f hβ hR (u:=k-i+(d-j)) (by omega),
    measured_eq f hq (Nat.le_add_left _ _) hs (R^(i+j)*a) 1 (tail α) hα,
    ← mul_assoc, mul_left_comm _ (((p^b:ℕ):ℤ)^j),parity m hj]
  split <;> ring

lemma total_band (h : Regular b 1 α β) (k d : ℕ) :
    (-1:ℤ)^m * (-1:ℤ)^d * total b k d α β =
      fac k * fac d * band b k d α β := by
  obtain ⟨g,a,R,r,hs,hr,hα,hβ,hg,hR⟩ := setup (base p b) (base_card p b) h (d+k)
  rw [total_twinned (base p b) (base_card p b) hs a r α β hr hα hβ,
    Word.shift _ _ _ _ _ _ hg, mul_left_comm,band]
  refine congrArg (fac k * fac d * ·) ?_
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_left_comm,mul_sum]
  exact congrArg (((p^b:ℕ):ℤ)^i * ·) (sum_congr rfl fun j hj =>
    term_band (base p b) (base_card p b) hs hα hβ hR (mem_range.mp hi |> Nat.le_of_lt_succ)
      (mem_range.mp hj |> Nat.le_of_lt_succ))

def lowered (b : ℕ) [NeZero b] (k d : ℕ) (α β : Fin (m+1) → Bar p)
    (i : ℕ) : ℤ :=
  ((p^b:ℕ):ℤ)^i * measured b (k-i+d) d 1 (tail α) (advanced α β i) +
    if d = 0 then 0 else
      ((p^b:ℕ):ℤ)^(i+1) * measured b (k-i+(d-1)) (d-1) 1 (tail α) (advanced α β (i+1))

lemma first_two (d : ℕ) (F : ℕ → ℤ) :
    (∑ j ∈ range (d+1), if j ≤ 1 then F j else 0) =
      F 0 + if d = 0 then 0 else F 1 := by
  cases d with
  | zero => simp
  | succ t =>
    rw [← sum_filter,show (range (t+1+1)).filter (fun j => j ≤ 1) = range 2 by
      ext j; simp; omega]
    simp [sum_range_succ]

lemma band_eq (b : ℕ) [NeZero b] (k d : ℕ) (α β : Fin (m+1) → Bar p) :
    band b k d α β = ∑ i ∈ range (k+1), lowered b k d α β i := by
  unfold band lowered
  refine sum_congr rfl fun i _ => ?_
  rw [first_two d (fun j => ((p^b:ℕ):ℤ)^j *
    measured b (k-i+(d-j)) (d-j) 1 (tail α) (advanced α β (i+j)))]
  simp only [pow_zero,one_mul,Nat.sub_zero,add_zero,mul_add,mul_ite,
    mul_zero,pow_succ,mul_assoc]
end Pins
end GammaProg
end
end

/- Excision -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH.Toric
open scoped Classical
namespace GammaProg.Pins
open GpFruit GpFruit.Silent GpFruit.Pivot GpFruit.Grid Labels
open GpFruit.Word.Slots (Rows perm char)
variable {p b j n d m : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (m+1))} {α β : Fin (m+1) → Bar p}

lemma split_orient (R : Type) [CommRing R] (m : ℕ)
    (hd : d ≤ n) (σ : Perm (Fin d)) (ρ : Perm (Fin (n-d))) :
    (-1:R)^Marked.parity m n d *
      (((Perm.sign σ:ℤ):R) *
       (orientation (Equiv.sumCongr σ ρ) (1:Perm (Option (Fin m))) R *
        ySign _ (Fin m) (Equiv.sumCongr σ ρ) R)) = (Word.twist ρ:R) := by
  have h := Marked.orient_rows (R:=R) hd σ ρ (1 : Perm (Fin (m+1)))
  simpa only [orientation,Marked.twist,Word.twist,map_one,Units.val_one,Int.cast_one,
    one_pow,mul_one,Fintype.card_fin,Fintype.card_option,Int.cast_mul,Int.cast_pow,
    Int.cast_neg] using h

def rawCut (b n d : ℕ) [NeZero b] (α β : Fin (m+1) → Bar p) :=
  (∑ σ : Perm (Fin d), ∑ ρ : Perm (Fin (n-d)), ((Perm.sign σ:ℤ):ℂ_[p]) *
    cutCircle (Equiv.sumCongr σ ρ) b (fun _ => site α) (values β)) /
    (Marked.multiple n d : ℂ_[p])

lemma mean_raw (hi : Function.Injective α) (β : Fin (m+1) → Bar p)
    (b n d : ℕ) [NeZero b] :
    Stage.mean (Equiv.refl (Positions n d)) p
      (fun σ => cutCircle σ b (fun _ => (place hi β 0).coeff) (place hi β 0).β) =
        rawCut b n d α β := by
  rw [place_site,place_values]
  change ((∑ g : Rows d (n-d), char ℂ_[p] g *
    cutCircle (perm (Equiv.refl _) g) b (fun _ => site α) (values β)) /
    (Fintype.card (Rows d (n-d)):ℂ_[p])) = _
  rw [order_eq,Fintype.sum_prod_type]
  rfl

theorem scaled_raw (hp : 2 ≤ p) (hd : d < n) (h : Regular b 1 α β) :
    (-1:ℂ_[p])^Marked.parity m n d * ((1:ℂ_[p]) - (p^b:ℕ)) *
      rawCut b n d α β = (total b (n-d) d α β:ℂ_[p]) / (Marked.multiple n d:ℂ_[p]) := by
  let _ : NeZero (n-d) := ⟨by omega⟩
  rw [rawCut,← mul_div_assoc]
  congr 1
  simp only [total,Int.cast_sum,Int.cast_mul,mul_sum]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun ρ _ => ?_
  rw [mul_assoc,mul_left_comm ((1:ℂ_[p]) - (p^b:ℕ)),
    cut_words _ hp h.distinct h.roots h.values h.units,
    ← mul_assoc ((Perm.sign σ:ℤ):ℂ_[p]),← mul_assoc,
    split_orient _ _ hd.le]

theorem raw_eq (hp : 2 ≤ p) (hd : d < n) (h : Regular b 1 α β) :
    ((p^b:ℕ) - (1:ℂ_[p])) * rawCut b n d α β = (band b (n-d) d α β:ℂ_[p]) := by
  have ht := congrArg (fun v : ℤ => (v:ℂ_[p])) (total_band h (n-d) d)
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] at ht
  have he : (Word.fac (n-d):ℂ_[p]) * Word.fac d = (Marked.multiple n d:ℂ_[p]) := by
    rw [Marked.multiple,Word.fac,Word.fac,Int.cast_mul,mul_comm]
  rw [he] at ht
  have hs := scaled_raw hp hd h
  have hh := Labels.cancel_parity p m hd
  rw [pow_succ] at hh
  calc
    _ = ((-1:ℂ_[p])^m * (-1:ℂ_[p])^d) *
        ((-1:ℂ_[p])^Marked.parity m n d * ((1:ℂ_[p]) - (p^b:ℕ)) *
        rawCut b n d α β) := by
      linear_combination -(((p^b:ℕ):ℂ_[p])-1) * rawCut b n d α β * hh
    _ = _ := by rw [hs,← mul_div_assoc,ht,mul_div_cancel_left₀ _ (Marked.multiple_ne p n d)]

variable [LinearOrder (Positions n d)] [LinearOrder (Option (Fin m))]

theorem excision [NeZero j] (hp : 2 ≤ p) (hm : 1 ≤ Fintype.card (Fin m))
    (hd : d < n) (h : Regular b τ α β) (ht : τ^j = 1) :
    ((p^(b*j):ℕ) - (1:ℂ_[p])) *
      selectedSum (Stage.cube (Equiv.refl (Positions n d)) hp hm (place_cycle h.based)) j none =
      (band (b*j) (n-d) d α β:ℂ_[p]) := by
  let _ : Nonempty (Positions n d) := ⟨Sum.inr ⟨0,by omega⟩⟩
  have hr : (rotate τ)^j = 1 := by
    rw [← rotate_pow,ht]
    ext i
    simp [rotate,permCongr_apply]
  have hs := h.power j
  rw [ht] at hs
  rw [← cut_powers (Equiv.refl (Positions n d)) hp hm (place_cycle h.based) j hr,
    ← raw_eq hp hd hs]
  congr 1
  convert mean_raw h.distinct β (b*j) n d using 1
  apply congrArg (Stage.mean (Equiv.refl (Positions n d)) p)
  funext σ
  congr! 1

omit [LinearOrder (Positions n d)] [LinearOrder (Option (Fin m))] in
lemma advanced_signal [NeZero j] (b k d i : ℕ) [NeZero b] (α β : Fin (m+1) → Bar p) :
    lowered (b*j) k d α β i =
      (((p^b:ℕ):ℤ)^i)^j * signal b (k-i+d) d 1 (tail α) (advanced α β i) j +
      if d = 0 then 0 else
        (((p^b:ℕ):ℤ)^(i+1))^j * signal b (k-i+(d-1)) (d-1) 1 (tail α)
          (advanced α β (i+1)) j := by
  have hl (i) : ((p^(b*j):ℕ):ℤ)^i = (((p^b:ℕ):ℤ)^i)^j := by
    rw [pow_mul,Nat.cast_pow (p^b),← pow_mul,← pow_mul,Nat.mul_comm j i]
  simp only [lowered,hl,signal_pos,one_pow]

omit [LinearOrder (Positions n d)] [LinearOrder (Option (Fin m))] in
lemma band_signal [NeZero j] (b k d : ℕ) [NeZero b] (α β : Fin (m+1) → Bar p) :
    band (b*j) k d α β =
      ∑ i ∈ range (k+1), ((((p^b:ℕ):ℤ)^i)^j *
        signal b (k-i+d) d 1 (tail α) (advanced α β i) j +
      if d = 0 then 0 else
        (((p^b:ℕ):ℤ)^(i+1))^j * signal b (k-i+(d-1)) (d-1) 1 (tail α)
          (advanced α β (i+1)) j) := by
  rw [band_eq]
  exact sum_congr rfl fun i _ => advanced_signal _ _ _ _ _ _
end Pins
end GammaProg
end
end

end
