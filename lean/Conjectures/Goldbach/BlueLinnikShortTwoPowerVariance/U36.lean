import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U35
import Conjectures.Goldbach.ErdosTuran1948DiscrepancyExponentialSumInequality
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger036 for the common LinnikFiveUnconditional environment.

/- DuneStages -/
section
namespace Linnik2.Cubes.Full.Half.Dune
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean
variable {d b k n N m j i q t s r h : ℕ}
variable {A B C D ε η δ R L ρ : ℝ} {p : Setting}
variable {𝒱 : Ultrafilter Sample} {U : Set FieldAt}
variable {V F G H Z W P₀ E J : FieldAt} {x : Sample}

/-- Products of at most n of the permitted inputs and their linear combinations. -/
inductive Stage (U : Set FieldAt) : ℕ → FieldAt → Prop
  | unit (j : ℕ) : Stage U j 1
  | plus {j : ℕ} {F G : FieldAt} (hF : Stage U j F) (hG : Stage U j G) :
      Stage U j (F+G)
  | scale {j : ℕ} {F : FieldAt} (a : ℝ) (hF : Stage U j F) : Stage U j (a • F)
  | lift {j : ℕ} {F : FieldAt} (hF : Stage U j F) : Stage U (j+1) F
  | next {j : ℕ} {F G : FieldAt} (hF : Stage U j F) (hG : G ∈ U) :
      Stage U (j+1) (F*G)

lemma Stage.atom (hG : G ∈ U) : Stage U 1 G := by
  simpa only [one_mul] using (unit 0).next hG

lemma Stage.sub {F G : FieldAt} (hF : Stage U j F) (hG : Stage U j G) :
    Stage U j (F-G) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hF.plus (hG.scale (-1))

lemma Stage.mul (hF : Stage U i F) (hG : Stage U j G) : Stage U (i+j) (F*G) := by
  induction hG with
  | unit n =>
    rw [mul_one]
    induction n with
    | zero => exact hF
    | succ _ ih => exact ih.lift
  | plus _ _ ih ih' =>
    rw [mul_add]
    exact ih.plus ih'
  | scale a _ ih =>
    rw [mul_smul_comm]
    exact ih.scale a
  | lift _ ih => exact ih.lift
  | next _ h ih =>
    rw [←mul_assoc]
    exact ih.next h

def FiniteSize (𝒱 : Ultrafilter Sample) (G : FieldAt) :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ x in 𝒱, ∀ u, |G x u| ≤ A

lemma Stage.bounded (hU : ∀ g ∈ U, FiniteSize 𝒱 g) (h : Stage U j F) :
    FiniteSize 𝒱 F := by
  induction h with
  | unit n =>
    exact ⟨1,le_rfl,Eventually.of_forall fun x y => abs_one.le⟩
  | plus _ _ ih ih' =>
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨B,hB,hb⟩ := ih'
    refine ⟨A+B,by linarith only [hA,hB],?_⟩
    filter_upwards [ha,hb] with x hx hy
    exact fun y => (abs_add_le ..).trans (add_le_add (hx y) (hy y))
  | scale a _ ih =>
    obtain ⟨A,hA,ha⟩ := ih
    refine ⟨max 1 (|a| * A),le_max_left ..,?_⟩
    filter_upwards [ha] with x hx y
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_left (hx y) (abs_nonneg _)).trans (le_max_right ..)
  | lift _ ih => exact ih
  | next _ hG ih =>
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨B,hB,hb⟩ := hU _ hG
    refine ⟨A*B,one_le_mul_of_one_le_of_one_le hA hB,?_⟩
    filter_upwards [ha,hb] with x hx hy y
    rw [Pi.mul_apply,Pi.mul_apply,abs_mul]
    exact mul_le_mul (hx y) (hy y) (abs_nonneg _) (zero_le_one.trans hA)

end
end Linnik2.Cubes.Full.Half.Dune

end

/- DuneSpan -/
section
namespace Linnik2.Cubes.Full.Half.Dune
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean
variable {d b k n N m j i q t s r h : ℕ}
variable {A B C D ε η δ R L ρ : ℝ} {p : Setting}
variable {𝒱 : Ultrafilter Sample} {U : Set FieldAt}
variable {V F G H Z W P₀ E J : FieldAt} {x : Sample}

variable {I : Type} [Fintype I] [DecidableEq I]

def panel (U : Set FieldAt) := {G | Stage U 1 G}

lemma Stage.flatten (h : Stage (panel U) j F) : Stage U j F := by
  induction h with
  | unit j => exact .unit _
  | plus _ _ ih ih' => exact ih.plus ih'
  | scale a _ ih => exact ih.scale a
  | lift _ ih => exact ih.lift
  | next _ h ih => exact ih.mul (j:=1) h

structure LinearProp (Q : FieldAt → Prop) : Prop where
  plus : ∀ F G, Q F → Q G → Q (F+G)
  scale : ∀ a : ℝ, ∀ F, Q F → Q (a • F)

lemma Stage.transfer {Q : FieldAt → Prop} (hq : LinearProp Q)
    (hF : Stage U j F) (hj : j ≤ Fintype.card I)
    (ht : ∀ S : Finset I, S.card ≤ j → ∀ g : I → FieldAt, (∀ i ∈ S, g i ∈ U) →
       Q (∏ i ∈ S, g i)) :
    Q F := by
  induction hF generalizing Q with
  | unit n => simpa only [prod_empty] using ht ∅ (by simp) (fun _ => 1) (by simp)
  | plus _ _ ih ih' => exact hq.plus _ _ (ih hq hj ht) (ih' hq hj ht)
  | scale a _ ih => exact hq.scale a _ (ih hq hj ht)
  | lift _ ih =>
    exact ih hq (Nat.le_of_succ_le hj)
      (fun S hS => ht S (Nat.le_succ_of_le hS))
  | @next n F G _ hg ih =>
    let R := fun X => Q (X*G)
    have hr : LinearProp R := by
      constructor
      · intro f g h₁ h₂
        unfold R; rw [add_mul]; exact hq.plus _ _ h₁ h₂
      · intro a f h
        unfold R; rw [smul_mul_assoc]; exact hq.scale a _ h
    refine ih hr (Nat.le_of_succ_le hj) ?_
    intro S hs g hu
    have hlt : S.card < Fintype.card I := lt_of_le_of_lt hs hj
    obtain ⟨i,hi⟩ := exists_mem_notMem_of_card_lt_card (s:=S) (t:=univ)
      (by simpa only [card_univ] using hlt)
    have ha : i ∉ S := hi.2
    have hh : ∀ j ∈ insert i S, update g i G j ∈ U := by
      intro j hj'
      rcases mem_insert.mp hj' with rfl|hj'
      · rwa [update_self]
      rw [update_of_ne (ne_of_mem_of_not_mem hj' ha)]
      exact hu j hj'
    have hp := ht (insert i S) (by rw [card_insert_of_notMem ha]; omega) _ hh
    rw [prod_insert ha,update_self,mul_comm] at hp
    have hu' : (∏ j ∈ S, update g i G j) = ∏ j ∈ S, g j :=
      prod_congr rfl fun j hj' => update_of_ne (ne_of_mem_of_not_mem hj' ha) ..
    rw [hu'] at hp
    exact hp

end
end Linnik2.Cubes.Full.Half.Dune

end

/- DuneForm -/
section
namespace Linnik2.Cubes.Full.Half.Dune
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean
variable {d b k n N m j i q t s r h : ℕ}
variable {A B C D ε η δ R L ρ : ℝ} {p : Setting}
variable {𝒱 : Ultrafilter Sample} {U : Set FieldAt}
variable {V F G H Z W P₀ E J : FieldAt} {x : Sample}

open Mesh
variable {I J₀ : Type} [Fintype I] [DecidableEq I] [Fintype J₀]
variable {X l a : ℕ} {f v : I → ZMod X → ℝ} {S : Finset I}

def woven (v f : I → ZMod X → ℝ) (S : Finset I) (x : ZMod X) (t : I → ZMod X) :=
  ∏ i ∈ S, v i x * f i (x+t i)

variable [NeZero (span d X)]

omit [Fintype I] in
lemma woven_slice (hv : ∀ i ∈ S, v i ∈ Cube (ZMod X) 1)
    (hf : ∀ i ∈ S, Built q d h k l (f i) 1) (t : I → ZMod X) (i : I) :
    ∃ χ ∈ Cube (ZMod X) 1, ∃ g, Built q d h k l g 1 ∧
      ∀ x y, woven v f S x (update t i (t i+y)) = χ x * g (x+y) := by
  have hu (A : Finset I) (ha : A ⊆ S) (x : ZMod X) : |woven v f A x t| ≤ 1 := by
    rw [woven,abs_prod]
    refine prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j hj => ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cube.mp (hv j (ha hj)) _)).trans
      (cube.mp (hf j (ha hj)).cap _)
  by_cases hi : i ∈ S
  · refine ⟨fun x => woven v f (S.erase i) x t * v i x,cube.mpr (fun x => ?_),
      _,Shoal.translate (hf i hi) le_rfl (t i),?_⟩
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hu _ (erase_subset _ _) x)).trans
        (cube.mp (hv i hi) _)
    intro x y
    rw [woven,←mul_prod_erase _ _ hi,mul_comm,mul_assoc]
    refine congrArg₂ (· * ·) (prod_congr rfl ?_) ?_
    · intro j hj
      simp only [update_of_ne (mem_erase.mp hj).1]
    rw [update_self,moveBy]
    simp only [add_right_comm x y,add_assoc]
  refine ⟨_,cube.mpr (hu S (Subset.refl S)),1,(Reef.panel_one q k h l).1,?_⟩
  intro x y
  rw [Pi.one_apply,mul_one]
  exact prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]

lemma woven_form (hv : ∀ i ∈ S, v i ∈ Cube (ZMod X) 1)
    (hi : ∀ i ∈ S, Invariant (wheel q.factorial) (v i))
    (hf : ∀ i ∈ S, Built q d h k l (f i) 1) :
    Form q d h k l (woven v f S) := by
  let u := fun (i : I) (x : ZMod X) (t : I → ZMod X) =>
    if i ∈ S then f i (x+t i) else 1
  refine ⟨⟨u,⟨?_,?_⟩,fun x => ∏ i ∈ S, v i x,cube.mpr ?_,?_,?_⟩,
    woven_slice hv hf⟩
  · intro i x y t s _ he
    dsimp only [u,id_eq] at he ⊢
    rw [he]
  · intro i x t
    unfold u
    split
    next hi' => exact cube.mp (hf i hi').cap _
    exact abs_one.le
  · intro x
    rw [abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i ht => cube.mp (hv i ht) _)
  · exact fun x y => prod_congr rfl fun i ht => hi i ht x y
  intro x t
  simp only [u,←prod_filter,show univ.filter (· ∈ S) = S by ext; simp,woven,prod_mul_distrib]


end
end Linnik2.Cubes.Full.Half.Dune

end

/- DuneSheet -/
section
namespace Linnik2.Cubes.Full.Half.Dune
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean
variable {d b k n N m j i q t s r h : ℕ}
variable {A B C D ε η δ R L ρ : ℝ} {p : Setting}
variable {𝒱 : Ultrafilter Sample} {U : Set FieldAt}
variable {V F G H Z W P₀ E J : FieldAt} {x : Sample}

open Mesh
variable {I J₀ : Type} [Fintype I] [DecidableEq I] [Fintype J₀]
variable {X l a : ℕ} {f v : I → ZMod X → ℝ} {S : Finset I}

variable [NeZero X]

lemma woven_eq [Nonempty J₀] (A : J₀ → ZMod X) (z : ZMod X → ℝ) :
    Mesh.read (fun _ => A) (score z (woven v f S)) 0 =
      pair z (∏ i ∈ S, (v i * shift A (f i))) := by
  simp only [Mesh.read,score,Model.pair,woven,Pi.zero_apply,zero_add]
  rw [expect_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [←mul_expect,sample_prod (fun i j => v i x * f i (x+A j))]
  simp only [Finset.prod_apply,Pi.mul_apply,shift_at,mul_expect]

def Raw (q d h k l s a : ℕ) (u : ZMod X → ℝ) :=
  ∃ v ∈ Cube (ZMod X) 1, Invariant (wheel q.factorial) v ∧
    ∃ f, Built q d h k l f 1 ∧ u = v * shift (ray _ s a) f

omit [NeZero X] in
lemma Raw.widen {u : ZMod X → ℝ} (hu : Raw q d h k l s a u) (hq : q ≤ n) :
    Raw n d h k l s a u := by
  obtain ⟨v,hv,hi,f,hf,rfl⟩ := hu
  exact ⟨v,hv,inv_widen (wheel_chain hq) hi,f,build_widen hf hq,rfl⟩

omit [NeZero X] in
lemma Raw.cube [NeZero (span d X)] [NeZero (span s X)] {u : ZMod X → ℝ} (hu : Raw q d h k l s a u) :
    u ∈ Cube (ZMod X) 1 := by
  obtain ⟨v,hv,_,f,hf,rfl⟩ := hu
  apply Model.cube.mpr
  intro x
  rw [Pi.mul_apply,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (Model.cube.mp hv x)).trans ?_
  rw [shift_at]
  apply (abs_expect_le _ _).trans
  exact expect_le univ_nonempty (fun j _ => Model.cube.mp hf.cap _)

lemma raw_price [NeZero (span d X)] [NeZero (span s X)] {z : ZMod X → ℝ}
    (hp : ∀ W : ZMod X → (I → ZMod X) → ℝ, Form q d h k l W →
      ∀ t, |Mesh.read (fun _ => ray _ s a) (score z W) t| ≤ ε)
    (g : I → ZMod X → ℝ) (hg : ∀ j ∈ S, Raw q d h k l s a (g j)) :
    |pair z (∏ i ∈ S, g i)| ≤ ε := by
  have ho : ∀ i, ∃ v ∈ Cube (ZMod X) 1, Invariant (wheel q.factorial) v ∧
      ∃ f, Built q d h k l f 1 ∧ (i ∈ S → g i = v * shift (ray _ s a) f) := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨v,hv,ht,f,hf,he⟩ := hg _ hi
      exact ⟨v,hv,ht,f,hf,fun _ => he⟩
    exact ⟨1,cube.mpr (fun _ => abs_one.le),fun _ _ => rfl,1,(Reef.panel_one q k h l).1,
      fun hu => False.elim (hi hu)⟩
  choose v hv hi f hf he using ho
  have hu := hp _ (woven_form (S:=S) (fun i _ => hv i) (fun i _ => hi i)
    (fun i _ => hf i)) 0
  rw [woven_eq] at hu
  rw [prod_congr rfl he]
  exact hu


end
end Linnik2.Cubes.Full.Half.Dune

end

/- DuneAtoms -/
section
namespace Linnik2.Cubes.Full.Half.Dune
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean
variable {d b k n N m j i q t s r h : ℕ}
variable {A B C D ε η δ R L ρ : ℝ} {p : Setting}
variable {𝒱 : Ultrafilter Sample} {U : Set FieldAt}
variable {V F G H Z W P₀ E J : FieldAt} {x : Sample}

open Mesh
variable {l a v : ℕ} {o : Run b (t+1) neutral η}
variable {I : Type} [Fintype I] [DecidableEq I] {S : Finset I}


def atoms (𝒱 : Ultrafilter Sample) (d h k l s a : ℕ) : Set FieldAt :=
  {F | ∃ q, ∀ᶠ x in 𝒱, Raw q d h k l s a (F x)}

lemma stretch (hv : (𝒱 : Filter Sample) ≤ o.models) (hd : 0 < d) :
    ∀ᶠ x : Sample in 𝒱, 0 < span d x.modulus := by
  apply Eventually.filter_mono hv
  apply o.sitewise (P:=fun n N [_] => 0 < span d (wheel n.factorial*N))
  filter_upwards with n
  filter_upwards [(dilation (wheel_pos (Nat.factorial_pos n))).eventually
    ((span_grows hd).eventually_ge_atTop 1)] with N hN
  exact hN

lemma atoms.size (hv : (𝒱 : Filter Sample) ≤ o.models) (hd : 0 < d) (hs : 0 < s)
    (hF : F ∈ atoms 𝒱 d h k l s a) : FiniteSize 𝒱 F := by
  obtain ⟨q,hq⟩ := hF
  refine ⟨1,le_rfl,?_⟩
  filter_upwards [hq,stretch hv hd,stretch hv hs] with x hx hy hz
  let : NeZero (span d x.modulus) := ⟨hy.ne'⟩
  let : NeZero (span s x.modulus) := ⟨hz.ne'⟩
  exact cube.mp hx.cube

lemma atoms.each {g : I → FieldAt} (hg : ∀ i ∈ S, g i ∈ atoms 𝒱 d h k l s a) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱, ∀ i ∈ S, Raw q d h k l s a (g i x) := by
  have he : ∀ i, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      i ∈ S → Raw q d h k l s a (g i x) := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨u,hu⟩ := hg i hi
      filter_upwards [eventually_ge_atTop u] with q hq
      filter_upwards [hu] with x hx _
      exact hx.widen hq
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ ht => False.elim (hi ht)
  exact (eventually_all.mpr he).mono fun _ hx => eventually_all.mpr hx

def fromStream (Y : Stream) : FieldAt := fun x => Y x.level x.period

def Gratis (𝒱 : Ultrafilter Sample) (Z F : FieldAt) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝒱, |pair (Z x) (F x)| ≤ ε

lemma Gratis.linear : LinearProp (Gratis 𝒱 Z) := by
  constructor
  · intro F G hf hg ε he
    filter_upwards [hf _ (half_pos he),hg _ (half_pos he)] with x hx hy
    simp only [Model.pair,Pi.add_apply,mul_add,expect_add_distrib] at hx hy ⊢
    exact (abs_add_le ..).trans ((add_le_add hx hy).trans_eq (add_halves ε))
  intro a F hf ε he
  have ht : 0 < 1+|a| := by positivity
  filter_upwards [hf _ (div_pos he ht)] with x hx
  rw [Pi.smul_apply,pair_right,abs_mul]
  rw [le_div_iff₀' ht] at hx
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (abs_nonneg _)).trans hx


end
end Linnik2.Cubes.Full.Half.Dune

end

/- DuneFree -/
section
namespace Linnik2.Cubes.Full.Half.Dune
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean
variable {d b k n N m j i q t s r h : ℕ}
variable {A B C D ε η δ R L ρ : ℝ} {p : Setting}
variable {𝒱 : Ultrafilter Sample} {U : Set FieldAt}
variable {V F G H Z W P₀ E J : FieldAt} {x : Sample}

open Mesh
variable {l a v : ℕ} {o : Run b (t+1) neutral η}
variable {I : Type} [Fintype I] [DecidableEq I] {S : Finset I}


lemma Gratis.word [Nonempty I] [NeZero l] (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hi : Serves I (p.narrow i)) (hd : 0 < d) (hh : 0 < h)
    (hk : 2*exponent (Vertex (Bool × Fin l)) < k) (hs : 0 < s) (ha : 0 < a)
    {g : I → FieldAt} (hg : ∀ j ∈ S, g j ∈ atoms 𝒱 d h k l s a) :
    Gratis 𝒱 (fromStream (p.narrow i)-liveWeight) (∏ j ∈ S, g j) := by
  intro ε he
  obtain ⟨q,hq,hu⟩ := ((Mesh.full hi hd hh hk he hs (fun _ => ha)).and
    (atoms.each hg)).exists
  let Q (n N : ℕ) [NeZero N] : Prop :=
    ∀ W : Dom n N → (I → Dom n N) → ℝ, Form q d h k l W →
      ∀ t, |Mesh.read (fun _ => ray _ s a)
        (score (p.narrow i n N - omegaW n.factorial) W) t| ≤ ε
  have ht := (o.sitewise (P:=Q) hq).filter_mono hv
  filter_upwards [ht,hu,stretch hv hd,stretch hv hs] with x hx hg h₁ h₂
  let : NeZero (span d x.modulus) := ⟨h₁.ne'⟩
  let : NeZero (span s x.modulus) := ⟨h₂.ne'⟩
  have hw : liveWeight x = omegaW x.level.factorial := funext fun y => wheelRaw_eq y
  simp only [Pi.sub_apply,hw,fromStream,Finset.prod_apply]
  exact raw_price hx (fun j => g j x) hg

theorem Gratis.stages [NeZero r] [NeZero l] (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hi : Serves (Fin r) (p.narrow i)) (hd : 0 < d) (hh : 0 < h)
    (hk : 2*exponent (Vertex (Bool × Fin l)) < k) (hs : 0 < s) (ha : 0 < a)
    (hf : Stage (atoms 𝒱 d h k l s a) r F) :
    Gratis 𝒱 (fromStream (p.narrow i)-liveWeight) F := by
  apply hf.transfer (I:=Fin r) Gratis.linear (Fintype.card_fin r).symm.le
  exact fun _ _ _ ht => Gratis.word hv hi hd hh hk hs ha ht

end
end Linnik2.Cubes.Full.Half.Dune

end

/- DuneGain -/
section
namespace Linnik2.Cubes.Full.Half.Dune
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean
variable {d b k n N m j i q t s r h : ℕ}
variable {A B C D ε η δ R L ρ : ℝ} {p : Setting}
variable {𝒱 : Ultrafilter Sample} {U : Set FieldAt}
variable {V F G H Z W P₀ E J : FieldAt} {x : Sample}

open Mesh

lemma add_top : Tendsto (fun j : ℕ => j+j) atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.le_add_right j j) tendsto_id

theorem gain (p : Setting) (A : ℝ) (hc : 5/4 < C) (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, rateCost p (j+j)*(3+2*A) ≤ wave j C^2*(ε/2) := by
  obtain ⟨h,hg⟩ := wave_rise hc
  have h₁ : 0 < exp (arcosh C) := exp_pos _
  have h₂ : (exp (arcosh C))⁻¹ < 1/2 := by
    rw [←one_div]; exact one_div_lt_one_div_of_lt (by norm_num) h
  have hl := ((Mesh.decay p (inv_pos.mpr h₁) h₂).comp add_top).mul_const (3+2*A)
  rw [zero_mul] at hl
  filter_upwards [hl.eventually (ge_mem_nhds (by positivity : 0 < ε/8))] with j hj
  simp only [Function.comp_apply,inv_pow,←div_eq_mul_inv,div_mul_eq_mul_div] at hj
  have hy := (div_le_iff₀ (by positivity)).mp hj
  have hu := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (hg j) 2) he.le
  rw [pow_add] at hy
  linarith only [hy,hu]

end
end Linnik2.Cubes.Full.Half.Dune

end

/- DuneError -/
section
namespace Linnik2.Cubes.Full.Half.Dune
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean
variable {d b k n N m j i q t s r h : ℕ}
variable {A B C D ε η δ R L ρ : ℝ} {p : Setting}
variable {𝒱 : Ultrafilter Sample} {U : Set FieldAt}
variable {V F G H Z W P₀ E J : FieldAt} {x : Sample}


lemma square3 (a b c : ℝ) : (a+b-c)^2 ≤ 3*a^2+3*b^2+3*c^2 := by
  linarith only [sq_nonneg (a-b),sq_nonneg (b+c),sq_nonneg (a+c)]

lemma step_error {a b c z : ℝ} (j : ℕ) (hb : |b| ≤ D) (hz : |z| ≤ 1) :
    (2*b*c-a-wave (j+2) z)^2 ≤
    12*D^2*(c-z)^2+12*(b-wave (j+1) z)^2+3*(a-wave j z)^2 := by
  have h₁ := mul_le_mul_of_nonneg_right (show b^2 ≤ D^2 by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2) (sq_nonneg (c-z))
  have h₂ := mul_le_mul_of_nonneg_right (show z^2 ≤ 1 by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hz 2)
      (sq_nonneg (b-wave (j+1) z))
  rw [wave_rec,show 2*b*c-a-(2*z*wave (j+1) z-wave j z) =
    2*b*(c-z)+2*z*(b-wave (j+1) z)-(a-wave j z) by ring]
  refine (square3 ..).trans ?_
  linarith only [h₁,h₂]

def trace (j : ℕ) (V : FieldAt) : FieldAt := fun x y => wave j (V x y)
def extend (F G H : FieldAt) : FieldAt := (2:ℝ) • (G*H) - F

@[simp] lemma extend_at (x : Sample) (y : x.Space) :
    extend F G H x y = 2*G x y*H x y-F x y := by
  simp only [extend,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,mul_assoc]

lemma cost_step (j : ℕ) (hw : ∀ u, 0 ≤ W x u)
    (hb : ∀ u, |G x u| ≤ D) (hz : ∀ u, |V x u| ≤ 1) :
    wsize (W x) (extend F G H x - trace (j+2) V x) ≤
      12*D^2*wsize (W x) (H x-V x) + 12*wsize (W x) (G x-trace (j+1) V x) +
        3*wsize (W x) (F x-trace j V x) := by
  simp only [wsize,mul_expect,←expect_add_distrib]
  apply expect_le_expect
  intro y _
  simp only [Pi.sub_apply,extend_at,trace]
  have h := mul_le_mul_of_nonneg_left
    (step_error (a:=F x y) (c:=H x y) j (hb y) (hz y)) (hw y)
  simp only [mul_add] at h
  exact h.trans_eq (by ring)


end
end Linnik2.Cubes.Full.Half.Dune

end

/- DunePath -/
section
namespace Linnik2.Cubes.Full.Half.Dune
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean
variable {d b k n N m j i q t s r h : ℕ}
variable {A B C D ε η δ R L ρ : ℝ} {p : Setting}
variable {𝒱 : Ultrafilter Sample} {U : Set FieldAt}
variable {V F G H Z W P₀ E J : FieldAt} {x : Sample}


def Dropped (J : FieldAt) (ε : ℝ) (x : Sample) :=
  (∀ u, 0 ≤ J x u) ∧ (𝔼 u, J x u) ≤ ε

structure Patch (𝒱 : Ultrafilter Sample) (U : Set FieldAt)
    (W V E : FieldAt) (C : ℝ) : Prop where
  wpos : ∀ᶠ x in 𝒱, ∀ u, 0 ≤ W x u
  unit : ∀ᶠ x in 𝒱, ∀ u, |V x u| ≤ 1
  size : ∀ g ∈ U, FiniteSize 𝒱 g
  reach : ∀ δ : ℝ, 0 < δ → ∃ H ∈ U, ∃ J : FieldAt, ∀ᶠ x in 𝒱,
    wsize (W x) (H x - V x) ≤ δ ∧ Dropped J δ x ∧
      ∀ u, J x u < E x u → C ≤ H x u

structure Track (j : ℕ) (W V E F G J : FieldAt) (C δ : ℝ) (x : Sample) : Prop where
  first : wsize (W x) (F x - trace j V x) ≤ δ
  last : wsize (W x) (G x - trace (j+1) V x) ≤ δ
  small : Dropped J δ x
  good : ∀ u, J x u < E x u → Ahead j C (F x u) (G x u)

lemma Patch.start (h : Patch 𝒱 U W V E C) (he : 0 < ε) :
    ∃ F G J : FieldAt, Stage U 0 F ∧ Stage U 1 G ∧
      ∀ᶠ x in 𝒱, Track 0 W V E F G J C ε x := by
  obtain ⟨G,hG,J,hj⟩ := h.reach ε he
  refine ⟨1,G,J,.unit _,.atom hG,?_⟩
  filter_upwards [hj] with x hx
  refine ⟨?_,?_,hx.2.1,?_⟩
  · simp [wsize,trace,he.le]
  · have ht : trace 1 V x = V x := funext fun _ => wave_one _
    rw [ht]
    exact hx.1
  intro u hu
  simpa only [Ahead,wave_zero,zero_add,wave_one,Pi.one_apply,sub_self,le_refl,
    true_and,sub_nonneg] using hx.2.2 u hu

lemma Dropped.plus {L : FieldAt} (hj : Dropped J δ x) (hl : Dropped L η x)
    (he : δ+η ≤ ε) : Dropped (J+L) ε x := by
  refine ⟨fun u => add_nonneg (hj.1 u) (hl.1 u),?_⟩
  simp only [Pi.add_apply,expect_add_distrib]
  exact (add_le_add hj.2 hl.2).trans he

lemma Track.progress {L : FieldAt} (hc : 1 ≤ C) (ht : Track j W V E F G J C (ε/30) x)
    (hl : Dropped L η x) (hh : ∀ u, L x u < E x u → C ≤ H x u)
    (hw : ∀ u, 0 ≤ W x u) (hv : ∀ u, |V x u| ≤ 1) (hb : ∀ u, |G x u| ≤ D)
    (hp : 0 < ε) (he : η ≤ ε/2)
    (hd : 12*D^2*wsize (W x) (H x-V x) ≤ ε/2) :
    Track (j+1) W V E G (extend F G H) (J+L) C ε x := by
  refine ⟨ht.last.trans (by linarith only [hp]),?_,ht.small.plus hl (by linarith only [hp,he]),?_⟩
  · apply (cost_step j hw hb hv).trans
    linarith only [hd,ht.last,ht.first]
  intro u hu
  have hq := ht.small.1 u
  have hr := hl.1 u
  simp only [Pi.add_apply] at hu
  rw [extend_at,mul_right_comm (2:ℝ) (G x u) (H x u)]
  exact (ht.good u (by linarith only [hu,hr])).step hc (hh u (by linarith only [hu,hq]))


end
end Linnik2.Cubes.Full.Half.Dune

end

/- DuneReach -/
section
namespace Linnik2.Cubes.Full.Half.Dune
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean
variable {d b k n N m j i q t s r h : ℕ}
variable {A B C D ε η δ R L ρ : ℝ} {p : Setting}
variable {𝒱 : Ultrafilter Sample} {U : Set FieldAt}
variable {V F G H Z W P₀ E J : FieldAt} {x : Sample}


theorem Patch.recur (h : Patch 𝒱 U W V E C) (hc : 1 ≤ C) (j : ℕ) (he : 0 < ε) :
    ∃ F G J : FieldAt, Stage U j F ∧ Stage U (j+1) G ∧
      ∀ᶠ x in 𝒱, Track j W V E F G J C ε x := by
  induction j generalizing ε with
  | zero => exact h.start he
  | succ j ih =>
    obtain ⟨F,G,J,hF,hG,hj⟩ := ih (by positivity : 0 < ε/30)
    obtain ⟨D,hD,hb⟩ := hG.bounded h.size
    have hd := zero_lt_one.trans_le hD
    let η := min (ε/2) ((ε/2)/(12*D^2))
    obtain ⟨H,hH,L,hl⟩ := h.reach η (by unfold η; positivity)
    have hz : Stage U (j+1+1) (extend F G H) :=
      ((hG.next hH).scale 2).sub hF.lift.lift
    refine ⟨G,_,J+L,hG,hz,?_⟩
    filter_upwards [hj,hl,hb,h.wpos,h.unit] with x hx hy hb hw hv
    refine hx.progress hc hy.2.1 hy.2.2 hw hv hb he (min_le_left ..) ?_
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (hy.1.trans (min_le_right ..))

theorem Patch.enter (h : Patch 𝒱 U W V E C) (hc : 1 ≤ C) (j : ℕ) (he : 0 < ε) :
    ∃ F J : FieldAt, Stage U j F ∧ ∀ᶠ x in 𝒱,
      wsize (W x) (F x - trace j V x) ≤ ε ∧ Dropped J ε x ∧
      ∀ u, J x u < E x u → wave j C ≤ F x u := by
  obtain ⟨F,G,J,hF,_,ht⟩ := h.recur hc j he
  refine ⟨F,J,hF,?_⟩
  filter_upwards [ht] with x hx
  exact ⟨hx.first,hx.small,fun u hu => sub_nonneg.mp (hx.good u hu).1⟩

lemma basic_cost {I : Type} [Fintype I] [Nonempty I] {w f g : I → ℝ}
    (hw : ∀ u, 0 ≤ w u) (hn : (𝔼 u, w u) ≤ A)
    (hg : ∀ u, |g u| ≤ 1) (hd : wsize w (f-g) ≤ 1) :
    wsize w f ≤ 2+2*A := by
  refine le_trans (b:=2*wsize w (f-g)+2*(𝔼 u, w u)) ?_ (by linarith only [hd,hn])
  simp only [wsize,mul_expect,←expect_add_distrib]
  apply expect_le_expect
  intro u _
  simp only [Pi.sub_apply]
  have ha : (g u)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hg u) 2
  have he : f u ^ 2 ≤ 2*(f u-g u)^2+2 := by
    linarith only [sq_nonneg (f u - 2*g u),ha]
  linarith only [mul_le_mul_of_nonneg_left he (hw u)]


end
end Linnik2.Cubes.Full.Half.Dune

end

/- DuneCost -/
section
namespace Linnik2.Cubes.Full.Half.Dune
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean
variable {d b k n N m j i q t s r h : ℕ}
variable {A B C D ε η δ R L ρ : ℝ} {p : Setting}
variable {𝒱 : Ultrafilter Sample} {U : Set FieldAt}
variable {V F G H Z W P₀ E J : FieldAt} {x : Sample}


def Backs (𝒱 : Ultrafilter Sample) (U : Set FieldAt)
    (W P₀ : FieldAt) (j : ℕ) (D : ℝ) :=
  ∀ F, Stage U j F → ∀ᶠ x in 𝒱, wsize (P₀ x) (F x) ≤ D * (wsize (W x) (F x) + 1)

lemma mass_step {I : Type} [Fintype I] [Nonempty I] {p e j f : I → ℝ}
    (hp : ∀ u, 0 ≤ p u) (he : ∀ u, e u ≤ p u) (hj : ∀ u, 0 ≤ j u)
    (hb : ∀ u, j u < e u → C ≤ f u) (hc : 0 ≤ C) :
    C^2*((𝔼 u, e u)-(𝔼 u, j u)) ≤ wsize p f := by
  rw [←expect_sub_distrib,mul_expect]
  refine expect_le_expect fun u _ => ?_
  by_cases h : j u < e u
  · rw [mul_comm]
    exact mul_le_mul ((sub_le_self _ (hj _)).trans (he u))
      (pow_le_pow_left₀ hc (hb u h) 2) (sq_nonneg _) (hp _)
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (sub_nonpos.mpr (le_of_not_gt h))) (mul_nonneg (hp _) (sq_nonneg _))

theorem Patch.cost (h : Patch 𝒱 U W V E C) (hc : 1 ≤ C)
    (hb : Backs 𝒱 U W P₀ j D) (hd : 0 ≤ D)
    (hw : ∀ᶠ x in 𝒱, (𝔼 u, W x u) ≤ A)
    (hp : ∀ᶠ x in 𝒱, ∀ u, 0 ≤ P₀ x u ∧ E x u ≤ P₀ x u)
    (he : 0 < ε) (hm : D*(3+2*A) ≤ wave j C^2*(ε/2)) :
    ∀ᶠ x in 𝒱, (𝔼 u, E x u) ≤ ε := by
  obtain ⟨F,J,hF,hj⟩ := h.enter hc j (lt_min one_pos (half_pos he))
  filter_upwards [hj,hb F hF,hw,hp,h.wpos,h.unit] with x hx hy hz hv h₀ h₁
  obtain ⟨ht,hJ,hq⟩ := hx
  have ha := basic_cost h₀ hz (fun u => wave_unit (h₁ u) j) (ht.trans (min_le_left ..))
  have h₃ := wave_pos hc j
  have ha' : wsize (W x) (F x)+1 ≤ 3+2*A := by linarith only [ha]
  have h₄ := mass_step (fun u => (hv u).1) (fun u => (hv u).2)
    hJ.1 hq (zero_le_one.trans h₃)
  have h₅ := h₄.trans (hy.trans ((mul_le_mul_of_nonneg_left ha' hd).trans hm))
  have h₆ := le_of_mul_le_mul_left h₅ (sq_pos_of_pos (zero_lt_one.trans_le h₃))
  have h₇ := hJ.2.trans (min_le_right ..)
  linarith only [h₆,h₇]

end
end Linnik2.Cubes.Full.Half.Dune

end

/- DuneLever -/
section
namespace Linnik2.Cubes.Full.Half.Dune
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean
variable {d b k n N m j i q t s r h : ℕ}
variable {A B C D ε η δ R L ρ : ℝ} {p : Setting}
variable {𝒱 : Ultrafilter Sample} {U : Set FieldAt}
variable {V F G H Z W P₀ E J : FieldAt} {x : Sample}

open Mesh

theorem Patch.lever (h : Patch 𝒱 U W V E C) (hc : 5/4 < C)
    (hb : ∀ᶠ j : ℕ in atTop, Backs 𝒱 U W P₀ j (rateCost p (j+j)))
    (hw : ∀ᶠ x in 𝒱, (𝔼 u, W x u) ≤ A)
    (hp : ∀ᶠ x in 𝒱, ∀ u, 0 ≤ P₀ x u ∧ E x u ≤ P₀ x u)
    (he : 0 < ε) :
    ∀ᶠ x in 𝒱, (𝔼 u, E x u) ≤ ε := by
  obtain ⟨j,hj,hu⟩ := (hb.and (gain p A hc he)).exists
  exact h.cost (by linarith only [hc]) hj (by unfold rateCost; positivity) hw hp he hu

def high (P₀ F : FieldAt) (B : ℝ) : FieldAt :=
  fun x u => if B ≤ F x u then P₀ x u else 0

def Approx (𝒱 : Ultrafilter Sample) (U : Set FieldAt) (W P₀ V F : FieldAt) :=
  ∀ δ : ℝ, 0 < δ → ∃ H ∈ U, ∀ᶠ x in 𝒱, wsize (W x) (H x-V x) ≤ δ ∧
    wsize (P₀ x) (H x-F x) ≤ δ

lemma Approx.patch (hf : Approx 𝒱 U W P₀ V F)
    (hw : ∀ᶠ x in 𝒱, ∀ u, 0 ≤ W x u)
    (hv : ∀ᶠ x in 𝒱, ∀ u, |V x u| ≤ 1)
    (hp : ∀ᶠ x in 𝒱, ∀ u, 0 ≤ P₀ x u)
    (hu : ∀ g ∈ U, FiniteSize 𝒱 g) (hc : C < B) :
    Patch 𝒱 U W V (high P₀ F B) C := by
  refine ⟨hw,hv,hu,fun δ hδ => ?_⟩
  have hy := sub_pos.mpr hc
  obtain ⟨H,hH,hj⟩ := hf _ (lt_min hδ (by positivity : 0 < δ*(B-C)^2))
  let J : FieldAt := fun x u => P₀ x u*(H x u-F x u)^2/(B-C)^2
  refine ⟨H,hH,J,?_⟩
  filter_upwards [hj,hp] with x hx hz
  have hh (u : x.Space) : 0 ≤ J x u := div_nonneg (mul_nonneg (hz u)
    (sq_nonneg _)) (sq_nonneg _)
  refine ⟨hx.1.trans (min_le_left ..),⟨hh,?_⟩,?_⟩
  · simp only [J,←expect_div]
    exact (div_le_iff₀ (by positivity)).mpr (hx.2.trans (min_le_right ..))
  intro u he
  unfold high at he
  split at he
  next hu' =>
    by_contra! hr
    have ha := pow_le_pow_left₀ hy.le
      (show B-C ≤ F x u-H x u by linarith only [hu',hr]) 2
    rw [sub_sq_comm (F x u)] at ha
    exact he.not_ge ((le_div_iff₀ (by positivity)).mpr
      (mul_le_mul_of_nonneg_left ha (hz u)))
  exact False.elim (he.not_ge (hh u))

end
end Linnik2.Cubes.Full.Half.Dune

end

/- DuneTariff -/
section
namespace Linnik2.Cubes.Full.Half.Dune
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean
variable {d b k n N m j i q t s r h : ℕ}
variable {A B C D ε η δ R L ρ : ℝ} {p : Setting}
variable {𝒱 : Ultrafilter Sample} {U : Set FieldAt}
variable {V F G H Z W P₀ E J : FieldAt} {x : Sample}

open Mesh
variable {l a v : ℕ} {o : Run b (t+1) neutral η}
variable {I : Type} [Fintype I] [DecidableEq I] {S : Finset I}


theorem shield (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hi : p.first ≤ i) (hc : 4.001 * (1.01 * (2:ℝ)^i) ≤ D) :
    ∀ᶠ x in 𝒱, ∀ u, primeField x u ≤ D * fromStream (p.narrow i) x u := by
  have ht : ∀ᶠ x in 𝒱, ∀ u, primeField x u ≤
      4.001 * (1.01 * (2:ℝ)^i) * fromStream (p.narrow i) x u :=
    (o.sitewise (P:=fun n N [_] => ∀ u,
      P (wheel n.factorial*N) u ≤ 4.001 * (1.01 * (2:ℝ)^i)*p.narrow i n N u)
        (Eventually.of_forall (tariff hi (by norm_num : (1:ℝ)<1.01)))).filter_mono hv
  filter_upwards [ht] with x hx u
  have h₀ : 0 ≤ primeField x u := (P_range u).1
  have h₁ := nonneg_of_mul_nonneg_right (h₀.trans (hx u))
    (by positivity : 0 < 4.001 * (1.01 * (2:ℝ)^i))
  exact (hx u).trans (mul_le_mul_of_nonneg_right hc h₁)

theorem Gratis.backs (h : Gratis 𝒱 (Z-W) (F*F)) (hd : 0 ≤ D)
    (hp : ∀ᶠ x in 𝒱, ∀ u, P₀ x u ≤ D*Z x u) :
    ∀ᶠ x in 𝒱, wsize (P₀ x) (F x) ≤ D * (wsize (W x) (F x) + 1) := by
  filter_upwards [h _ (by norm_num : (0:ℝ)<1),hp] with x hx hy
  have hz : wsize (Z x) (F x)-wsize (W x) (F x) ≤ 1 := by
    simpa only [Pi.sub_apply,Pi.mul_apply,Model.pair,sub_mul,expect_sub_distrib,
      wsize,sq] using le_of_abs_le hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp hz) hd)
  rw [wsize,wsize,mul_expect]
  refine expect_le_expect fun u _ => ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (hy u) (sq_nonneg _)


end
end Linnik2.Cubes.Full.Half.Dune

end

/- DuneBack -/
section
namespace Linnik2.Cubes.Full.Half.Dune
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean
variable {d b k n N m j i q t s r h : ℕ}
variable {A B C D ε η δ R L ρ : ℝ} {p : Setting}
variable {𝒱 : Ultrafilter Sample} {U : Set FieldAt}
variable {V F G H Z W P₀ E J : FieldAt} {x : Sample}

open Mesh
variable {l a v : ℕ} {o : Run b (t+1) neutral η}
variable {I : Type} [Fintype I] [DecidableEq I] {S : Finset I}


def pool (𝒱 : Ultrafilter Sample) (d h k l s a : ℕ) :=
  panel (atoms 𝒱 d h k l s a)

theorem backs [NeZero l] (p : Setting) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hd : 0 < d) (hh : 0 < h) (hk : 2*exponent (Vertex (Bool × Fin l)) < k)
    (hs : 0 < s) (ha : 0 < a) :
    ∀ᶠ j : ℕ in atTop,
      Backs 𝒱 (pool 𝒱 d h k l s a) liveWeight primeField j (rateCost p (j+j)) := by
  filter_upwards [add_top.eventually (choose_index p),add_top.eventually
    (eventually_ge_atTop 1)] with j hj hj'
  let : NeZero (j+j) := ⟨Nat.ne_of_gt hj'⟩
  obtain ⟨i,hi,hu,hp⟩ := hj
  intro F hF
  have h := Gratis.stages hv hu hd hh hk hs ha (hF.flatten.mul hF.flatten)
  exact h.backs (by unfold rateCost; positivity) (shield hv hi hp)

theorem tail_small [NeZero l] (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hd : 0 < d) (hh : 0 < h) (hk : 2*exponent (Vertex (Bool × Fin l)) < k)
    (hs : 0 < s) (ha : 0 < a)
    (hf : Approx 𝒱 (pool 𝒱 d h k l s a) liveWeight primeField V F)
    (hz : ∀ᶠ x in 𝒱, ∀ u, |V x u| ≤ 1)
    (hb : 5/4 < B) (he : 0 < ε) :
    ∀ᶠ x in 𝒱, (𝔼 u, high primeField F B x u) ≤ ε := by
  obtain ⟨C,hc,hC⟩ := exists_between hb
  obtain ⟨p⟩ := choose_setting
  have hp (x : Sample) (u : x.Space) : 0 ≤ primeField x u := (P_range u).1
  have hu (g : FieldAt) (hg : g ∈ pool 𝒱 d h k l s a) : FiniteSize 𝒱 g :=
    Stage.bounded (j:=1) (U:=atoms 𝒱 d h k l s a)
      (fun _ hb => atoms.size hv hd hs hb) hg
  have ht := hf.patch (Eventually.of_forall live_nn) hz (Eventually.of_forall hp) hu hC
  refine ht.lever hc (backs p hv hd hh hk hs ha)
    (A:=1) (Eventually.of_forall fun x => (live_mean x).le) ?_ he
  refine Eventually.of_forall fun x u => ⟨hp x u,?_⟩
  unfold high
  split
  · exact le_rfl
  exact hp x u

end
end Linnik2.Cubes.Full.Half.Dune

end

/- DuneCons -/
section
namespace Linnik2.Cubes.Full.Half.Dune
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean
variable {d b k n N m j i q t s r h : ℕ}
variable {A B C D ε η δ R L ρ : ℝ} {p : Setting}
variable {𝒱 : Ultrafilter Sample} {U : Set FieldAt}
variable {V F G H Z W P₀ E J : FieldAt} {x : Sample}

open Mesh
variable {l a v : ℕ} {o : Run b (t+1) neutral η}
variable {I : Type} [Fintype I] [DecidableEq I] {S : Finset I}

variable {X : ℕ} {f g z : ZMod X → ℝ}

lemma tail_term (hf : SignedTerm Unit d k n 1 f) (hg : SignedTerm (Fin j) d k n 1 g) :
    SignedTerm (Fin (j+1)) d k n 1 (f*g) := by
  obtain ⟨e,a,ha,ha',u,hu,χ,hχ,hχ',rfl⟩ := hf
  obtain ⟨r,b,hb,hb',v,hv,ψ,hψ,hψ',rfl⟩ := hg
  refine ⟨Fin.cons (e ()) r,Fin.cons (a ()) b,?_,?_,Fin.cons (u ()) v,?_,χ*ψ,
    (by simpa only [one_mul] using cube_mult hχ hψ),inv_times hχ' hψ',?_⟩
  · intro i l
    cases i using Fin.cases with
    | zero => exact ha () l
    | succ i => simpa using hb i l
  · intro i l
    cases i using Fin.cases with
    | zero => exact ha' () l
    | succ i => simpa using hb' i l
  · intro i x
    cases i using Fin.cases with
    | zero => exact hu () x
    | succ i => simpa using hv i x
  rw [mul_mul_mul_comm]
  congr 1
  funext x
  simp only [Pi.mul_apply,signedWeave,Fin.prod_univ_succ,Fintype.prod_unique,
    Fin.cons_zero,Fin.cons_succ]

lemma tail_sum (hf : SignedSum Unit d k n f A) (hg : SignedSum (Fin j) d k n g B) :
    SignedSum (Fin (j+1)) d k n (f*g) (A*B) := by
  induction hf with
  | plus _ _ a b => rw [add_mul,add_mul];exact a.plus b
  | scale s _ h => rw [smul_mul_assoc,mul_assoc (|s|)];exact h.scale _
  | mono hu =>
    rw [one_mul]
    induction hg with
    | mono hv => exact .mono (tail_term hu hv)
    | plus _ _ a b => rw [mul_add];exact a.plus b
    | scale s _ h => rw [mul_smul_comm];exact h.scale _

lemma tail_bound (hf : signedBound Unit d k n R f) (hg : signedBound (Fin j) d k n R g) :
    signedBound (Fin (j+1)) d k n (R*R) (f*g) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  exact ⟨_,tail_sum hA hB, mul_le_mul ha hb hB.nn (hA.nn.trans ha)⟩

end
end Linnik2.Cubes.Full.Half.Dune

end

/- FinchStart -/
section
namespace Linnik2.Finch
open Function Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {X Y Z I J A B L U E F : Type} {r s t q : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]


def mag (f : I → ℂ) := √(∑ i, ‖f i‖^2)

lemma grid (w : I → ℂ) (f : J → ℂ) (g : I → J → ℂ) (hq : 0 ≤ q)
    (h : (∑ i, ∑ j, ‖g i j‖^2) ≤ q^2) :
    ‖∑ i, ∑ j, w i * f j * g i j‖ ≤ mag w * mag f * q := by
  rw [←Fintype.sum_prod_type' (f := fun i j => w i * f j * g i j)]
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) hq)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  refine (sum_mul_sq_le_sq_mul_sq univ (fun ij : I × J => ‖w ij.1‖ * ‖f ij.2‖)
    (fun ij => ‖g ij.1 ij.2‖)).trans ?_
  simp only [Fintype.sum_prod_type,mul_pow,
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  rw [show (∑ i, ∑ j, ‖w i‖^2 * ‖f j‖^2) = (∑ i, ‖w i‖^2)*(∑ j, ‖f j‖^2) by
      rw [sum_mul]
      simp only [mul_sum] ]
  exact mul_le_mul_of_nonneg_left h (by positivity)

lemma average (u v : L → ℝ) (w : L → ℂ) (hr : 0 ≤ r)
    (h : ∀ j, ‖w j‖ ≤ u j * v j * r) :
    ‖𝔼 j, w j‖ ≤ √(𝔼 j, u j ^ 2) * √(𝔼 j, v j ^ 2) * r := by
  refine (RCLike.norm_expect_le (K := ℂ)).trans
    ((expect_le_expect fun j _ => h j).trans ?_)
  rw [←expect_mul]
  refine mul_le_mul_of_nonneg_right ?_ hr
  refine le_of_sq_le_sq ?_ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)]
  exact expect_mul_sq_le_sq_mul_sq _ _ _


end
end Linnik2.Finch

end

/- FinchForm -/
section
namespace Linnik2.Finch
open Function Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {X Y Z I J A B L U E F : Type} {r s t q : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]

variable [Fintype X] {V W : Set (X → ℂ)}
variable {C D : (X → ℂ) → (X → ℂ) → (X → ℂ) → ℂ}


def vol (w : X → ℂ) : ℝ := 𝔼 x, ‖w x‖^2

lemma vol_nn (w : X → ℂ) : 0 ≤ vol w := expect_nonneg fun _ _ => sq_nonneg _

def field (w : I → X → ℂ) := √(∑ i, vol (w i))

lemma field_nn (w : I → X → ℂ) : 0 ≤ field w := sqrt_nonneg _

lemma field_eq (w : I → X → ℂ) :
    field w = √(𝔼 x, mag (fun i => w i x)^2) := by
  simp only [field,vol,mag,sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),expect_sum_comm]

lemma field_sq (w : I → X → ℂ) :
    field w ^ 2 = ∑ i, vol (w i) := sq_sqrt (sum_nonneg fun _ _ => vol_nn _)

def Rated (V W : Set (X → ℂ)) (C : (X → ℂ) → (X → ℂ) → (X → ℂ) → ℂ) (r : ℝ) :=
  ∀ {I J : Type} [Fintype I] [Fintype J], ∀ f : I → X → ℂ, ∀ g : J → X → ℂ,
  (∀ i, f i ∈ V) → (∀ j, g j ∈ W) →
  ∀ h : I → J → X → ℂ, ∀ q : ℝ, 0 ≤ q →
    (∀ x, ∑ i, ∑ j, ‖h i j x‖^2 ≤ q^2) →
    ‖∑ i, ∑ j, C (f i) (g j) (h i j)‖ ≤ field f * field g * (r*q)

def root (f g h : X → ℂ) := 𝔼 x, f x * g x * h x

theorem start (V W : Set (X → ℂ)) : Rated V W root 1 := by
  intro I J _ _ f g _ _ h q hq hh
  simp only [root,one_mul,←expect_sum_comm]
  rw [field_eq, field_eq]
  exact average _ _ _ hq (fun x => grid _ _ (fun i j => h i j x) hq (hh x))

lemma Rated.plain (hc : Rated V W C r) (f g : X → ℂ) (hf : f ∈ V) (hg : g ∈ W) (h : X → ℂ)
    (hb : ∀ x, ‖h x‖ ≤ 1) :
    ‖C f g h‖ ≤ √(vol f) * √(vol g) * r := by
  have hq (x : X) : ∑ _ : Unit, ∑ _ : Unit, ‖h x‖^2 ≤ (1:ℝ)^2 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hb x) 2
  simpa [field] using hc (fun _ => f) (fun _ => g) (fun _ => hf) (fun _ => hg)
    (fun _ _ => h) (1:ℝ) zero_le_one hq


end
end Linnik2.Finch

end

/- FinchFamily -/
section
namespace Linnik2.Finch
open Function Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {X Y Z I J A B L U E F : Type} {r s t q : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]

variable [Fintype X] {V W : Set (X → ℂ)}
variable {C D : (X → ℂ) → (X → ℂ) → (X → ℂ) → ℂ}
variable {D₁ : L → A → (X → ℂ) → X → ℂ}
  {D₂ : L → B → (X → ℂ) → X → ℂ}
  {P : L → A → B → (X → ℂ) → X → ℂ}


structure Frame (V : Set (X → ℂ)) (D : L → A → (X → ℂ) → X → ℂ) (s : ℝ) : Prop where
  pos : 0 ≤ s
  closed : ∀ l a f, f ∈ V → D l a f ∈ V
  pass : ∀ f, f ∈ V → (𝔼 l, ∑ a, vol (D l a f)) ≤ s^2 * vol f

def Window (P : L → A → B → (X → ℂ) → X → ℂ) :=
  ∀ (l : L) (I : Type) [Fintype I] (g : I → X → ℂ) (R : ℝ),
  (∀ x, ∑ i, ‖g i x‖^2 ≤ R) →
  ∀ x, ∑ a, ∑ b, ∑ i, ‖P l a b (g i) x‖^2 ≤ R

def addIndex (D : L → A → (X → ℂ) → X → ℂ)
    (g : I → X → ℂ) (l : L) (u : A × I) := D l u.1 (g u.2)

lemma Frame.family (h : Frame V D₁ s) (f : I → X → ℂ) (hf : ∀ i, f i ∈ V) :
    √(𝔼 l, field (addIndex D₁ f l) ^ 2) ≤ s * field f := by
  apply le_of_sq_le_sq _ (mul_nonneg h.pos (field_nn _))
  rw [sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _),mul_pow,field_sq]
  simp only [field_sq,addIndex,Fintype.sum_prod_type,expect_sum_comm,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  simpa only [expect_sum_comm] using h.pass _ (hf i)

def addBoth (P : L → A → B → (X → ℂ) → X → ℂ) (g : I → J → X → ℂ) (l : L)
    (u : A × I) (v : B × J) := P l u.1 v.1 (g u.2 v.2)

omit [Fintype L] [Fintype X] in
lemma Window.family (h : Window P) (g : I → J → X → ℂ) (l : L)
    (hx : ∀ x, ∑ i, ∑ j, ‖g i j x‖^2 ≤ q^2) (x : X) :
    ∑ i, ∑ j, ‖addBoth P g l i j x‖^2 ≤ q^2 := by
  have ha := h l (I × J) (fun ij => g ij.1 ij.2) (q^2)
    (fun y => by rw [Fintype.sum_prod_type];exact hx y) x
  simp only [Fintype.sum_prod_type,addBoth] at ha ⊢
  refine le_trans (le_of_eq ?_) ha
  exact sum_congr rfl (fun _ _ => sum_comm)


end
end Linnik2.Finch

end

/- FinchLift -/
section
namespace Linnik2.Finch
open Function Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {X Y Z I J A B L U E F : Type} {r s t q : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]

variable [Fintype X] {V W : Set (X → ℂ)}
variable {C D : (X → ℂ) → (X → ℂ) → (X → ℂ) → ℂ}
variable {D₁ : L → A → (X → ℂ) → X → ℂ}
  {D₂ : L → B → (X → ℂ) → X → ℂ}
  {P : L → A → B → (X → ℂ) → X → ℂ}


def lift (D₁ : L → A → (X → ℂ) → X → ℂ)
    (D₂ : L → B → (X → ℂ) → X → ℂ)
    (P : L → A → B → (X → ℂ) → X → ℂ)
    (C : (X → ℂ) → (X → ℂ) → (X → ℂ) → ℂ)
    (f g h : X → ℂ) := 𝔼 l, ∑ a, ∑ b, C (D₁ l a f) (D₂ l b g) (P l a b h)

omit [Fintype L] [Fintype X] in
lemma combine_at (C : (X → ℂ) → (X → ℂ) → (X → ℂ) → ℂ) (f : I → X → ℂ)
    (g : J → X → ℂ) (h : I → J → X → ℂ) (l : L) :
    ∑ i, ∑ j, ∑ a, ∑ b, C (D₁ l a (f i)) (D₂ l b (g j)) (P l a b (h i j)) =
      ∑ u, ∑ v, C (addIndex D₁ f l u) (addIndex D₂ g l v) (addBoth P h l u v) := by
  simp only [Fintype.sum_prod_type,addIndex,addBoth]
  rw [sum_comm (s := (univ : Finset A)) (t := (univ : Finset I))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

theorem Rated.lift (hc : Rated V W C r) (hr : 0 ≤ r)
    (hu : Frame V D₁ s) (hv : Frame W D₂ t) (hp : Window P) :
    Rated V W (Finch.lift D₁ D₂ P C) (s*t*r) := by
  intro I J _ _ f g hf hg h q hq hx
  let y (l : L) := ∑ u, ∑ v, C (addIndex D₁ f l u) (addIndex D₂ g l v) (addBoth P h l u v)
  have he : ∑ i, ∑ j, Finch.lift D₁ D₂ P C (f i) (g j) (h i j) = 𝔼 l, y l := by
    simp only [Finch.lift,←expect_sum_comm]
    exact expect_congr rfl fun l _ => combine_at C f g h l
  have hy (l : L) : ‖y l‖ ≤ field (addIndex D₁ f l) * field (addIndex D₂ g l) * (r*q) :=
    hc (addIndex D₁ f l) (addIndex D₂ g l)
      (fun i => hu.closed l i.1 _ (hf i.2)) (fun j => hv.closed l j.1 _ (hg j.2))
      (addBoth P h l) q hq (hp.family h l hx)
  rw [he]
  refine (average (fun l => field (addIndex D₁ f l)) (fun l => field (addIndex D₂ g l))
    y (mul_nonneg hr hq) hy).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (hu.family f hf) (hv.family g hg)
    (sqrt_nonneg _) (mul_nonneg hu.pos (field_nn _))) (mul_nonneg hr hq)).trans ?_
  exact le_of_eq (by ring)


end
end Linnik2.Finch

end

/- FinchWindow -/
section
namespace Linnik2.Finch
open Function Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {X Y Z I J A B L U E F : Type} {r s t q : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]

variable [Fintype X] {V W : Set (X → ℂ)}
variable {C D : (X → ℂ) → (X → ℂ) → (X → ℂ) → ℂ}
variable {D₁ : L → A → (X → ℂ) → X → ℂ}
  {D₂ : L → B → (X → ℂ) → X → ℂ}
  {P : L → A → B → (X → ℂ) → X → ℂ}


def Slice (M : A → B → U → ℂ) :=
  ∀ v : U → ℂ, (∑ a, ∑ b, ‖∑ u, M a b u * v u‖^2) ≤ ∑ u, ‖v u‖^2

def taps (M : A → B → U → ℂ) (p : U → ℂ) (e : L → U → X → X)
    (l : L) (a : A) (b : B) (v : X → ℂ) (x : X) :=
  ∑ u, M a b u * (p u * v (e l u x))

omit [Fintype X] [Fintype L] in
theorem Slice.window {M : A → B → U → ℂ} (hm : Slice M)
    {p : U → ℂ} (hp : ∑ u, ‖p u‖^2 ≤ 1) (e : L → U → X → X) :
    Window (taps M p e) := by
  intro l D _ g R hg x
  have hr : 0 ≤ R := (sum_nonneg fun i _ => sq_nonneg ‖g i x‖).trans (hg x)
  have aux (i : D) := hm (fun u => p u * g i (e l u x))
  refine le_trans (b := ∑ i, ∑ u, ‖p u * g i (e l u x)‖^2) ?_ ?_
  · simp only [taps]
    rw [sum_comm (t := (univ : Finset B))]
    conv_lhs =>
      arg 2
      ext b
      rw [sum_comm]
    rw [sum_comm]
    exact sum_le_sum fun i _ => by rw [sum_comm]; exact aux i
  · rw [sum_comm]
    simp only [norm_mul,mul_pow,←mul_sum]
    refine le_trans (b := ∑ u, ‖p u‖^2 * R) (sum_le_sum fun u _ =>
      mul_le_mul_of_nonneg_left (hg _) (sq_nonneg _)) ?_
    rw [←sum_mul]
    exact mul_le_of_le_one_left hr hp


end
end Linnik2.Finch

end

/- FinchPower -/
section
namespace Linnik2.Finch
open Function Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {X Y Z I J A B L U E F : Type} {r s t q : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]

variable [Fintype X] {V W : Set (X → ℂ)}
variable {C D : (X → ℂ) → (X → ℂ) → (X → ℂ) → ℂ}
variable {D₁ : L → A → (X → ℂ) → X → ℂ}
  {D₂ : L → B → (X → ℂ) → X → ℂ}
  {P : L → A → B → (X → ℂ) → X → ℂ}


theorem Rated.sum (hc : Rated V W C r) (hd : Rated V W D s) :
    Rated V W (fun f g h => C f g h + D f g h) (r+s) := by
  intro I J _ _ f g hf hg h q hq hx
  simp only [sum_add_distrib]
  exact (norm_add_le _ _).trans ((add_le_add (hc f g hf hg h q hq hx)
    (hd f g hf hg h q hq hx)).trans_eq (by ring))

theorem Rated.scale (hc : Rated V W C r) (c : ℂ) :
    Rated V W (fun f g h => c * C f g h) (‖c‖*r) := by
  intro I J _ _ f g hf hg h q hq hx
  simp only [←mul_sum,norm_mul]
  exact (mul_le_mul_of_nonneg_left (hc f g hf hg h q hq hx)
    (norm_nonneg c)).trans_eq (by ring)

abbrev Stage (X : Type) := (X → ℂ) → (X → ℂ) → (X → ℂ) → ℂ

def Allows (V W : Set (X → ℂ)) (S : Stage X → Stage X) (s : ℝ) :=
  0 ≤ s ∧ ∀ C : Stage X, ∀ r, 0 ≤ r → Rated V W C r → Rated V W (S C) (s*r)

theorem Allows.powers {S : Stage X → Stage X} (h : Allows V W S s) (m : ℕ) :
    Rated V W (S^[m] root) (s^m) := by
  induction m with
  | zero => rw [pow_zero, iterate_zero_apply]; exact start V W
  | succ m ih =>
    rw [iterate_succ_apply',pow_succ']
    exact h.2 _ _ (pow_nonneg h.1 _) ih

theorem frame (hu : Frame V D₁ s) (hv : Frame W D₂ t) (hp : Window P) :
    Allows V W (lift D₁ D₂ P) (s*t) :=
  ⟨mul_nonneg hu.pos hv.pos,fun _ _ hr hc => hc.lift hr hu hv hp⟩

theorem nuclear (hu : Frame V D₁ s) (hv : Frame W D₂ t)
    {M : A → B → U → ℂ} (hm : Slice M)
    {p : U → ℂ} (hp : ∑ u, ‖p u‖^2 ≤ 1) (e : L → U → X → X)
    (f g : X → ℂ) (hf : f ∈ V) (hg : g ∈ W) (h : X → ℂ)
    (hb : ∀ x, ‖h x‖ ≤ 1) (m : ℕ) :
    ‖(lift D₁ D₂ (taps M p e))^[m] root f g h‖ ≤ √(vol f) * √(vol g) * (s*t)^m :=
  Rated.plain ((frame hu hv (hm.window hp e)).powers m) f g hf hg h hb


end
end Linnik2.Finch

end

/- FinchSpace -/
section
namespace Linnik2.Finch
open Function Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {X Y Z I J A B L U E F : Type} {r s t q : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]

open ZMod Cairn Mesa
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)}
variable {f g h w : ZMod N → ℂ} {K : ZMod N → ZMod N → ℂ}
variable {α : L → A → ZMod N → ℂ} {β : L → B → ZMod N → ℂ}
variable {M : A → B → U → ℂ} {p : U → ℂ} {e : L → U → ZMod N}

def sector (S : Set (ZMod N)) := {w | On S (w : ZMod N → ℂ)}

def Price (S : Set (ZMod N)) (α : L → A → ZMod N → ℂ) (s : ℝ) :=
  0 ≤ s ∧ ∀ x ∈ S, (𝔼 l, ∑ a, ‖α l a x‖^2) ≤ s^2

def diagonal (α : L → A → ZMod N → ℂ) (l : L) (a : A) (w : ZMod N → ℂ) := w * α l a

theorem Price.frame (ht : Price S α s) : Frame (sector S) (diagonal α) s := by
  refine ⟨ht.1,fun _ _ _ hw => On.mul hw _,?_⟩
  intro f hf
  change On S f at hf
  simp only [vol,diagonal,Pi.mul_apply,norm_mul,mul_pow]
  simp_rw [←expect_sum_comm]
  rw [expect_comm, mul_expect]
  refine expect_le_expect fun x _ => ?_
  by_cases hx : f x = 0
  · simp [hx]
  simp_rw [←mul_sum,←mul_expect]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (ht.2 x (hf x hx)) (sq_nonneg _)

lemma vol_scale (f : ZMod N → ℂ) :
    (N:ℝ) * vol f = energy f := by
  rw [vol,energy,expect_eq_sum_div_card,card_univ,ZMod.card,mul_div_cancel₀]
  exact Nat.cast_ne_zero.mpr (NeZero.ne N)

lemma fields {I : Type} [Fintype I] (w : I → ZMod N → ℂ) (j : Equiv.Perm (ZMod N)) :
    field (fun i => wave (w i) ∘ j) ≤ √N * field w := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (sqrt_nonneg _) (field_nn _))
  rw [field_sq,mul_pow,sq_sqrt (Nat.cast_nonneg _),field_sq,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [vol_scale]
  exact (Fintype.expect_equiv j _ (fun x => ‖wave (w i) x‖^2)
    (fun _ => rfl)).trans_le (wave_bound _)


end
end Linnik2.Finch

end

/- FinchRate -/
section
namespace Linnik2.Finch
open Function Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {X Y Z I J A B L U E F : Type} {r s t q : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]

open ZMod Cairn Mesa
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)}
variable {f g h w : ZMod N → ℂ} {K : ZMod N → ZMod N → ℂ}
variable {α : L → A → ZMod N → ℂ} {β : L → B → ZMod N → ℂ}
variable {M : A → B → U → ℂ} {p : U → ℂ} {e : L → U → ZMod N}


def tone (h : ZMod N → ℂ) (i : ZMod N) := 𝔼 x, h x * stdAddChar (i*x)
def pairOp (K : ZMod N → ZMod N → ℂ) (w f h : ZMod N → ℂ) :=
  hit (fun x y => K x y * tone h (x-y)) w f

lemma pair_one (w f h : ZMod N → ℂ) :
    pairOp 1 w f h = root (wave w) (wave f ∘ Equiv.neg _) h := by
  simp only [pairOp,hit,tone,Pi.one_apply,one_mul,expect_mul,root,comp_apply,Equiv.neg_apply]
  conv_rhs =>
    arg 2
    ext i
    rw [wave,wave,sum_mul,sum_mul]
    simp only [mul_sum,sum_mul]
  rw [expect_sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [expect_sum_comm]
  refine sum_congr rfl fun y _ => expect_congr rfl fun i _ => ?_
  rw [sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul,mul_neg]
  ring

def Admits (S T : Set (ZMod N)) (K : ZMod N → ZMod N → ℂ) (r : ℝ) :=
  Rated (sector S) (sector T) (pairOp K) (N * r)

theorem init (S T : Set (ZMod N)) : Admits S T 1 1 := by
  intro I J _ _ w f _ _ h q hq hx
  let w₁ := fun i => wave (w i) ∘ Equiv.refl _
  let f₁ := fun j => wave (f j) ∘ Equiv.neg _
  simp_rw [pair_one]
  refine (start Set.univ Set.univ w₁ f₁ (fun _ => trivial) (fun _ => trivial)
    h q hq hx).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (fields w (Equiv.refl _))
    (fields f (Equiv.neg _)) (field_nn f₁) (mul_nonneg (sqrt_nonneg _) (field_nn _)))
    (mul_nonneg zero_le_one hq)).trans ?_
  rw [mul_mul_mul_comm (√↑N) (field w),mul_self_sqrt (Nat.cast_nonneg _)]
  exact le_of_eq (by ring)

theorem Admits.bound (hK : Admits S T K r) (hh : ∀ x, ‖h x‖ ≤ 1) :
    Bound S T (fun x y => K x y * tone h (x-y)) r := by
  intro w f hw hf
  refine (Rated.plain hK w f hw hf h hh).trans_eq ?_
  have hs (w : ZMod N → ℂ) : ell w = √↑N * √(vol w) := by
    rw [ell,←vol_scale,sqrt_mul (Nat.cast_nonneg _)]
  rw [hs,hs]
  have hx := mul_self_sqrt (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  linear_combination -r * √(vol w) * √(vol f) * hx


end
end Linnik2.Finch

end

/- FinchMark -/
section
namespace Linnik2.Finch
open Function Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {X Y Z I J A B L U E F : Type} {r s t q : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]

open ZMod Cairn Mesa
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)}
variable {f g h w : ZMod N → ℂ} {K : ZMod N → ZMod N → ℂ}
variable {α : L → A → ZMod N → ℂ} {β : L → B → ZMod N → ℂ}
variable {M : A → B → U → ℂ} {p : U → ℂ} {e : L → U → ZMod N}


def move (e : L → U → ZMod N) (l : L) (u : U) (x : ZMod N) := x - e l u

def accent (M : A → B → U → ℂ) (p : U → ℂ) (e : L → U → ZMod N)
    (l : L) (a : A) (b : B) (t : ZMod N) :=
  ∑ u, M a b u * (p u * stdAddChar (t * e l u))

def symbol (α : L → A → ZMod N → ℂ) (β : L → B → ZMod N → ℂ)
    (M : A → B → U → ℂ) (p : U → ℂ) (e : L → U → ZMod N)
    (x y : ZMod N) := 𝔼 l, ∑ a, ∑ b, α l a x * β l b y * accent M p e l a b (x-y)

omit [Fintype L] [Fintype A] [Fintype B] in
lemma tone_tap (l : L) (a : A) (b : B) (h : ZMod N → ℂ) (t : ZMod N) :
    tone (taps M p (move e) l a b h) t = accent M p e l a b t * tone h t := by
  simp only [tone,accent,taps,move,sum_mul,expect_sum_comm,mul_expect]
  refine sum_congr rfl fun u _ => ?_
  refine Fintype.expect_equiv (Equiv.subRight (e l u)) _ _ fun x => ?_
  rw [Equiv.subRight_apply]
  have hj : stdAddChar (t*x) = stdAddChar (t*e l u) * stdAddChar (t*(x-e l u)) := by
    rw [←AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [hj]
  ring

lemma exchangeFour {A B I J : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    (F : A → B → I → J → ℂ) :
    (∑ a, ∑ b, ∑ i, ∑ j, F a b i j) = ∑ i, ∑ j, ∑ a, ∑ b, F a b i j := by
  simpa only [Fintype.sum_prod_type] using
    (sum_comm (s := (univ : Finset (A × B))) (t := (univ : Finset (I × J)))
      (f := fun x y => F x.1 x.2 y.1 y.2))

theorem emblem (α : L → A → ZMod N → ℂ) (β : L → B → ZMod N → ℂ)
    (M : A → B → U → ℂ) (p : U → ℂ) (e : L → U → ZMod N)
    (K : ZMod N → ZMod N → ℂ) :
    lift (diagonal α) (diagonal β) (taps M p (move e)) (pairOp K) =
      pairOp (symbol α β M p e * K) := by
  funext w f h
  simp only [lift,pairOp,hit,diagonal,Pi.mul_apply,tone_tap,symbol,expect_mul,←expect_sum_comm]
  refine expect_congr rfl fun l _ => ?_
  rw [exchangeFour]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [sum_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring


end
end Linnik2.Finch

end

/- FinchSeal -/
section
namespace Linnik2.Finch
open Function Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {X Y Z I J A B L U E F : Type} {r s t q : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]

open ZMod Cairn Mesa
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)}
variable {f g h w : ZMod N → ℂ} {K : ZMod N → ZMod N → ℂ}
variable {α : L → A → ZMod N → ℂ} {β : L → B → ZMod N → ℂ}
variable {M : A → B → U → ℂ} {p : U → ℂ} {e : L → U → ZMod N}

variable {Q D : ZMod N → ZMod N → ℂ}


def Seal (S T : Set (ZMod N)) (Q : ZMod N → ZMod N → ℂ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ {K t}, 0 ≤ t → Admits S T K t → Admits S T (Q*K) (r*t)

theorem atomic (ha : Price S α s) (hb : Price T β t) (hm : Slice M)
    (hp : ∑ u, ‖p u‖^2 ≤ 1) (e : L → U → ZMod N) :
    Seal S T (symbol α β M p e) (s*t) := by
  refine ⟨mul_nonneg ha.1 hb.1,?_⟩
  intro K z hz hk
  have hc : Rated (sector S) (sector T) (pairOp K) ((N:ℝ)*z) := hk
  have hd : Rated (sector S) (sector T)
      (lift (diagonal α) (diagonal β) (taps M p (move e)) (pairOp K)) (s*t*(N*z)) :=
    Rated.lift hc (mul_nonneg (Nat.cast_nonneg _) hz) ha.frame hb.frame (hm.window hp _)
  rw [emblem,mul_left_comm] at hd
  exact @hd

theorem unit (S T : Set (ZMod N)) : Seal S T 1 1 := by
  refine ⟨zero_le_one,?_⟩
  intro K t _ hk
  rw [one_mul,one_mul]
  exact hk

theorem Seal.times (hQ : Seal S T Q s) (hD : Seal S T D t) :
    Seal S T (Q*D) (s*t) := by
  refine ⟨mul_nonneg hQ.1 hD.1,?_⟩
  intro K u hu hk
  rw [mul_assoc,mul_assoc]
  exact hQ.2 (mul_nonneg hD.1 hu) (hD.2 hu hk)

theorem Seal.pow (hQ : Seal S T Q s) (m : ℕ) : Seal S T (Q^m) (s^m) := by
  induction m with
  | zero => rw [pow_zero,pow_zero];exact unit S T
  | succ m ih => rw [pow_succ,pow_succ];exact ih.times hQ

theorem Seal.bound (hQ : Seal S T Q s) (hh : ∀ x, ‖h x‖ ≤ 1) (m : ℕ) :
    Bound S T (fun x y => (Q x y)^m * tone h (x-y)) (s^m) := by
  have hc : Admits S T (Q^m) (s^m) := by
    rw [← mul_one (Q^m),← mul_one (s^m)]
    exact (hQ.pow m).2 zero_le_one (init _ _)
  exact hc.bound hh


end
end Linnik2.Finch

end

/- FinchAdd -/
section
namespace Linnik2.Finch
open Function Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {X Y Z I J A B L U E F : Type} {r s t q : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]

open ZMod Cairn Mesa
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)}
variable {f g h w : ZMod N → ℂ} {K : ZMod N → ZMod N → ℂ}
variable {α : L → A → ZMod N → ℂ} {β : L → B → ZMod N → ℂ}
variable {M : A → B → U → ℂ} {p : U → ℂ} {e : L → U → ZMod N}

variable {Q D : ZMod N → ZMod N → ℂ}


theorem Admits.add (hK : Admits S T K s) (hD : Admits S T D t) :
    Admits S T (K+D) (s+t) := by
  have he : pairOp (K+D) = fun w f h => pairOp K w f h + pairOp D w f h := by
    funext w f h
    simp only [pairOp,hit,Pi.add_apply,add_mul,sum_add_distrib]
  rw [Admits,he,mul_add]
  exact Rated.sum hK hD

theorem Admits.scale (hK : Admits S T K s) (c : ℂ) :
    Admits S T (c • K) (‖c‖ * s) := by
  have he : pairOp (c • K) = fun w f h => c * pairOp K w f h := by
    funext w f h
    simp only [pairOp,hit,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]
  rw [Admits,he,mul_left_comm]
  exact Rated.scale hK c

theorem Seal.add (hQ : Seal S T Q s) (hD : Seal S T D t) :
    Seal S T (Q+D) (s+t) := by
  refine ⟨add_nonneg hQ.1 hD.1,?_⟩
  intro K u hu hk
  rw [add_mul,add_mul]
  exact Admits.add (hQ.2 hu hk) (hD.2 hu hk)

theorem Seal.scale (hQ : Seal S T Q s) (c : ℂ) :
    Seal S T (c • Q) (‖c‖*s) := by
  refine ⟨mul_nonneg (norm_nonneg _) hQ.1,?_⟩
  intro K u hu hk
  rw [smul_mul_assoc,mul_assoc]
  exact Admits.scale (hQ.2 hu hk) c

theorem Seal.le (hQ : Seal S T Q s) (hst : s ≤ t) : Seal S T Q t := by
  refine ⟨hQ.1.trans hst,?_⟩
  intro K u hu hk I J _ _ f g hf hg h q hq hx
  apply (hQ.2 hu hk f g hf hg h q hq hx).trans
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hst hu) (Nat.cast_nonneg _)) hq)
    (mul_nonneg (field_nn _) (field_nn _))

theorem zero (S T : Set (ZMod N)) : Seal S T 0 0 := by
  simpa using (unit S T).scale 0

omit [Fintype I] in
theorem seal_sum (d : Finset I) (Q : I → ZMod N → ZMod N → ℂ) (s : I → ℝ)
    (h : ∀ i ∈ d, Seal S T (Q i) (s i)) :
    Seal S T (∑ i ∈ d, Q i) (∑ i ∈ d, s i) := by
  induction d using Finset.induction_on with
  | empty => simp [zero]
  | @insert i d hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih fun j hj => h _ (mem_insert_of_mem hj))


end
end Linnik2.Finch

end

/- RillCore -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}


def cofact (v : I → ℕ) (i : I) := ∏ j ∈ univ.erase i, v j
def code (s : I → Bool) (v : I → ℕ) : ℤ :=
  ∑ i, if s i then (cofact v i : ℤ) else -(cofact v i : ℤ)

lemma outside (i j : I) (h : i ≠ j) : v i ∣ cofact v j := by
  exact dvd_prod_of_mem _ (mem_erase.mpr ⟨h,mem_univ _⟩)

lemma survivor (hc : code s v = 0) (i : I) : v i ∣ cofact v i := by
  let w (j : I) : ℤ := if s j then (cofact v j : ℤ) else -(cofact v j : ℤ)
  have he : w i + ∑ j ∈ univ.erase i, w j = 0 :=
    (add_sum_erase _ w (mem_univ i)).trans hc
  have hd : (v i : ℤ) ∣ ∑ j ∈ univ.erase i, w j := by
    apply dvd_sum
    intro j hj
    have hx : (v i : ℤ) ∣ ↑(cofact v j) :=
      Int.natCast_dvd.mpr (outside i j (mem_erase.mp hj).1.symm)
    dsimp [w]
    split
    · exact hx
    exact dvd_neg.mpr hx
  rw [eq_neg_of_add_eq_zero_right he,dvd_neg] at hd
  exact Int.natCast_dvd.mp (by
    dsimp [w] at hd
    split at hd
    · exact hd
    exact dvd_neg.mp hd)

lemma lcm_square (hc : code s v = 0) (h : ∀ i, 0 < v i) :
    (univ.lcm v)^2 ∣ ∏ i, v i := by
  have hp : 0 < ∏ i, v i := prod_pos fun i _ => h i
  have hd : univ.lcm v ∣ ∏ i, v i := Finset.lcm_dvd fun i hi => dvd_prod_of_mem v hi
  obtain ⟨r,hr⟩ := hd
  have hg : 0 < univ.lcm v := by
    rw [hr] at hp
    exact Nat.pos_of_mul_pos_right hp
  have hl : univ.lcm v ∣ r := by
    apply Finset.lcm_dvd
    intro i hi
    have ha : univ.lcm v ∣ cofact v i := by
      apply Finset.lcm_dvd
      intro j _
      by_cases hj : j = i
      · subst j; exact survivor hc i
      exact outside j i hj
    obtain ⟨z,hz⟩ := ha
    refine ⟨z,Nat.eq_of_mul_eq_mul_left hg ?_⟩
    rw [← hr,mul_left_comm,← hz]
    exact (mul_prod_erase _ _ hi).symm
  rw [hr,sq]
  exact mul_dvd_mul_left _ hl


end
end Linnik2.Rill

end

/- RillSize -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}


def box (I : Type) [Fintype I] (M : ℕ) : Finset (I → ℕ) :=
  Fintype.piFinset fun _ => Icc 1 M

@[simp] lemma box_mem : v ∈ box I M ↔ ∀ i, 1 ≤ v i ∧ v i ≤ M := by
  simp [box,Fintype.mem_piFinset]

@[simp] lemma box_card (I : Type) [Fintype I] (M : ℕ) :
    (box I M).card = M ^ (Fintype.card I) := by
  simp [box,Fintype.card_piFinset,Nat.card_Icc]

lemma cash (hv : v ∈ box I M) (hc : code s v = 0) (hn : Fintype.card I = 2*k) :
    univ.lcm v ∈ Icc 1 (M^k) := by
  have he : 0 < ∏ i, v i := prod_pos fun i _ => (box_mem.mp hv i).1
  have hl := lcm_square hc fun i => (box_mem.mp hv i).1
  have hp : 0 < (univ.lcm v)^2 := Nat.pos_of_dvd_of_pos hl he
  refine mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h => ?_,?_⟩
  · simp [h] at hp
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
  exact (Nat.le_of_dvd he hl).trans (calc
    (∏ i, v i) ≤ ∏ _i : I, M := Finset.prod_le_prod fun i _ => (box_mem.mp hv i).2
    _ = (M^k)^2 := by rw [prod_const,card_univ,hn,mul_comm, pow_mul])

lemma egypt (hn : Fintype.card I = 2*k) (s : I → Bool)
    (hd : ∀ d ∈ Icc 1 (M^k), (d.divisors.card : ℝ) ≤ D) :
    (↑(((box I M).filter fun v => code s v = 0).card) : ℝ) ≤ (M:ℝ)^k * D^(2*k) := by
  let U := (box I M).filter fun v => code s v = 0
  have hm : Set.MapsTo (fun v : I → ℕ => univ.lcm v) U (Icc 1 (M^k) : Finset ℕ) :=
    fun v hv => cash (mem_filter.mp hv).1 (mem_filter.mp hv).2 hn
  have he := sum_fiberwise_of_maps_to hm (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [← he]
  refine le_trans (b := ∑ _d ∈ Icc 1 (M^k), D^(2*k)) (sum_le_sum ?_) ?_
  · intro d h
    let P := Fintype.piFinset (fun _ : I => d.divisors)
    have hj : (U.filter fun v => univ.lcm v = d) ⊆ P := by
      intro w hw
      have hw' := (mem_filter.mp hw).2
      apply Fintype.mem_piFinset.mpr
      intro i
      apply Nat.mem_divisors.mpr
      exact ⟨hw' ▸ Finset.dvd_lcm (f := w) (mem_univ i), Nat.ne_of_gt (mem_Icc.mp h).1⟩
    refine le_trans (Nat.cast_le.mpr (card_le_card hj)) ?_
    rw [show P = _ from rfl,Fintype.card_piFinset,prod_const,card_univ,hn,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (hd d h) _
  simp [Nat.card_Icc]

end
end Linnik2.Rill

end

/- RillCodes -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}


def cost (M q : ℕ) (s : I → Bool) : ℝ :=
  ∑ v ∈ box I M, if (q:ℤ) ∣ code s v then 1 else 0

lemma cost_nn (M q : ℕ) (s : I → Bool) : 0 ≤ cost M q s := by
  exact sum_nonneg fun _ _ => by split <;> norm_num

lemma code_bound (hv : v ∈ box I M) (s : I → Bool) :
    (code s v).natAbs ≤ Fintype.card I * M^(Fintype.card I) := by
  have hp : 0 < ∏ i, v i := prod_pos fun i _ => (box_mem.mp hv i).1
  have h : (∏ i, v i) ≤ M^(Fintype.card I) := by
    refine (Finset.prod_le_prod (s := univ) (g := fun _ => M) fun i _ =>
      (box_mem.mp hv i).2).trans_eq ?_
    rw [prod_const,card_univ]
  rw [←Int.ofNat_le,Int.natCast_natAbs,code]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  push_cast
  rw [←card_univ,← nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun i hi => ?_
  have hd : cofact v i ∣ ∏ i, v i :=
    dvd_of_mul_left_dvd (mul_prod_erase _ _ hi).dvd
  split <;> simp only [abs_neg,Nat.abs_cast] <;> exact_mod_cast (Nat.le_of_dvd hp hd).trans h

lemma switches (hn : Fintype.card I = 2*k) (s : I → Bool)
    (hd : ∀ d ∈ Icc 1 (M^k + (2*k)*M^(2*k)), (d.divisors.card : ℝ) ≤ D) (hD : 1 ≤ D)
    (v : I → ℕ) (hv : v ∈ box I M) (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, if (q:ℤ) ∣ code s v then (1:ℝ) else 0) ≤
      (if code s v = 0 then (Q:ℝ) else 0) + D := by
  by_cases h : code s v = 0
  · simpa [h,Nat.card_Icc] using (show 0 ≤ D from zero_le_one.trans hD)
  have hu := code_bound hv s
  rw [hn] at hu
  have hp := Int.natAbs_pos.mpr h
  simp only [ite_eq_right h,zero_add,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hd (code s v).natAbs
    (mem_Icc.mpr ⟨hp,hu.trans (Nat.le_add_left _ _)⟩))
  intro q hq
  exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp
    (by rw [Int.natCast_natAbs,dvd_abs]; exact (mem_filter.mp hq).2),hp.ne'⟩


end
end Linnik2.Rill

end

/- RillAverage -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}


theorem average (hn : Fintype.card I = 2*k) (s : I → Bool)
    (hd : ∀ d ∈ Icc 1 (M^k + (2*k)*M^(2*k)), (d.divisors.card : ℝ) ≤ D) (hD : 1 ≤ D)
    (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, cost M q s) ≤
      Q * ((M:ℝ)^k * D^(2*k)) + (M:ℝ)^(2*k)*D := by
  unfold cost
  rw [sum_comm]
  refine (sum_le_sum (fun v hv => switches hn s hd hD v hv Q)).trans ?_
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    box_card,hn,Nat.cast_pow,mul_comm _ (Q:ℝ)]
  have ha : ∀ d ∈ Icc 1 (M^k), (d.divisors.card : ℝ) ≤ D := by
    intro d h
    exact hd d (Icc_subset_Icc_right (Nat.le_add_right _ _) h)
  exact add_le_add (mul_le_mul_of_nonneg_left (egypt hn s ha) (Nat.cast_nonneg Q)) le_rfl


end
end Linnik2.Rill

end

/- GraphLaw -/
section
namespace Linnik2.Lift
open Finset
noncomputable section

open Real

structure Law (A : Type*) [Fintype A] where
  wt : A → ℝ
  nn : ∀ a, 0 ≤ wt a
  total : ∑ a, wt a = 1

namespace Law

variable {A B : Type*} [Fintype A] [Fintype B]

def H (p : Law A) : ℝ := -∑ a, p.wt a * log (p.wt a)

def push (p : Law A) (f : A → B) : Law B := by
  classical
  exact ⟨fun b => ∑ a, if f a = b then p.wt a else 0, fun b =>
    sum_nonneg fun a _ => by split <;> simp [p.nn], by
      rw [sum_comm]
      simpa using p.total⟩

theorem push_eval (p : Law A) (f : A → B) (g : B → ℝ) :
    ∑ b, (p.push f).wt b * g b = ∑ a, p.wt a * g (f a) := by
  classical
  simp only [push, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem self_le_push (p : Law A) (f : A → B) (a : A) :
    p.wt a ≤ (p.push f).wt (f a) := by
  classical
  unfold push
  dsimp
  convert single_le_sum (f := fun b => if f b = f a then p.wt b else 0)
    (fun b _ => by split <;> simp [p.nn]) (mem_univ a) using 1
  simp

theorem H_push (p : Law A) (f : A → B) :
    (p.push f).H = -∑ a, p.wt a * log ((p.push f).wt (f a)) := by
  exact congrArg Neg.neg (push_eval p f (fun b => log ((p.push f).wt b)))

theorem log_term (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 0 < x → 0 < y) :
    x * log y - x * log x ≤ y - x := by
  rcases hx.eq_or_lt with e|e
  · simp [← e, hy]
  have H := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (h e) e)) hx
  rw [log_div (h e).ne' e.ne', mul_sub, mul_sub, mul_one,
    mul_div_cancel₀ _ e.ne'] at H
  exact H

theorem gibbs (p : Law A) (q : A → ℝ) (hq : ∀ a, 0 ≤ q a)
    (hs : ∑ a, q a ≤ 1) (h : ∀ a, 0 < p.wt a → 0 < q a) :
    p.H ≤ -∑ a, p.wt a * log (q a) := by
  have ht := sum_le_sum (s := univ) (fun i _ => log_term _ _ (p.nn i) (hq i) (h i))
  rw [sum_sub_distrib, sum_sub_distrib, p.total] at ht
  unfold H
  linarith

end Law

end
end Linnik2.Lift

end

/- GraphSplit -/
section
namespace Linnik2.Lift
open Finset
noncomputable section

namespace Law
open Real

variable {A B D J : Type*} [Fintype A] [Fintype B] [Fintype D] [Fintype J]

theorem push_comp (p : Law A) (f : A → B) (u : B → D) (d : D) :
    ((p.push f).push u).wt d = (p.push (u ∘ f)).wt d := by
  classical
  have hz := p.push_eval f (fun b => if u b = d then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at hz
  simpa only [push, Function.comp_apply] using hz

def jointBound (p : Law B) (q : Law D) (u : B → J) (v : D → J) (bd : B × D) : ℝ := by
  classical
  exact if u bd.1 = v bd.2 then p.wt bd.1 / (p.push u).wt (v bd.2) * q.wt bd.2 else 0

theorem joint_nn (p : Law B) (q : Law D) (u : B → J) (v : D → J) (bd : B × D) :
    0 ≤ jointBound p q u v bd := by
  unfold jointBound
  split
  · exact mul_nonneg (div_nonneg (p.nn _) ((p.push u).nn _)) (q.nn _)
  · exact le_rfl

theorem joint_sum (p : Law B) (q : Law D) (u : B → J) (v : D → J) :
    ∑ bd, jointBound p q u v bd ≤ 1 := by
  classical
  rw [Fintype.sum_prod_type, sum_comm]
  refine le_trans ?_ q.total.le
  apply sum_le_sum
  intro d _
  let z := (p.push u).wt (v d)
  have hs : ∑ b, jointBound p q u v (b, d) = z / z * q.wt d := by
    change _ = ((∑ b, if u b = v d then p.wt b else 0) / z) * _
    rw [sum_div, sum_mul]
    apply sum_congr rfl
    intro b _
    simp [jointBound, ite_div, ite_mul, z]
  rw [hs]
  by_cases hz : z = 0
  · simpa [hz] using q.nn d
  · rw [div_self hz, one_mul]

theorem inj_sum_le (e : A → B) (hinj : Function.Injective e) (g : B → ℝ)
    (hg : ∀ b, 0 ≤ g b) : ∑ a, g (e a) ≤ ∑ b, g b := by
  classical
  rw [← sum_image hinj.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => hg b

end Law

end
end Linnik2.Lift

end

/- GraphProduct -/
section
namespace Linnik2.Lift
open Finset
noncomputable section

namespace Law
open Real
variable {I G : Type*} [Fintype I] [DecidableEq I] [Fintype G]

theorem independent_bound (p : Law (I → G)) :
    p.H ≤ ∑ i, (p.push fun a => a i).H := by
  let q := fun i => p.push (fun a => a i)
  let w := fun a : I → G => ∏ i, (q i).wt (a i)
  have hw (a : I → G) : 0 ≤ w a := prod_nonneg (fun i _ => (q i).nn _)
  have hs : ∑ a, w a ≤ 1 := by
    unfold w
    rw [← Fintype.prod_sum (κ := fun _ : I => G) (fun i j => (q i).wt j)]
    simp [Law.total]
  have hq (a : I → G) (ha : 0 < p.wt a) (i : I) : 0 < (q i).wt (a i) :=
    ha.trans_le (p.self_le_push (fun v => v i) a)
  have hp (a : I → G) (ha : 0 < p.wt a) : 0 < w a :=
    prod_pos fun i _ => hq a ha i
  have hterm (a : I → G) : p.wt a * log (w a) =
      ∑ i, p.wt a * log ((q i).wt (a i)) := by
    rw [← mul_sum]
    rcases (p.nn a).eq_or_lt with h|h
    · simp [← h]
    · exact congrArg (p.wt a * ·) (Real.log_prod (fun i _ => (hq a h i).ne'))
  refine (p.gibbs w hw hs hp).trans ?_
  simp only [hterm, H_push, sum_neg_distrib]
  rw [sum_comm]

def select (S : Finset I) (a : I → G) (i : S) : G := a i.1

theorem subset_bound (p : Law (I → G)) (S : Finset I) :
    (p.push (select S)).H ≤ ∑ i ∈ S, (p.push fun a => a i).H := by
  refine (independent_bound _).trans ?_
  rw [← sum_attach S]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  change ((p.push (select S)).push (fun a => a i)).H =
    (p.push fun a => a i.val).H
  unfold H
  simp only [push_comp, Function.comp_def, select]

end Law

end
end Linnik2.Lift

end

/- GraphInformation -/
section
namespace Linnik2.Lift
open Finset
noncomputable section

namespace Law
open Real

variable {A B D J : Type*} [Fintype A] [Fintype B] [Fintype D] [Fintype J]

theorem shared_entropy (p : Law A) (f : A → B) (g : A → D) (u : B → J) (v : D → J)
    (hinj : Function.Injective (fun x => (f x, g x)))
    (h : ∀ a, 0 < p.wt a → u (f a) = v (g a)) :
    p.H + (p.push (u ∘ f)).H ≤ (p.push f).H + (p.push g).H := by
  let W := jointBound (p.push f) (p.push g) u v
  let e := fun x => (f x, g x)
  have hW := joint_nn (p.push f) (p.push g) u v
  have hs : ∑ i, W (e i) ≤ 1 := (inj_sum_le e hinj W hW).trans (joint_sum _ _ _ _)
  have he (a : A) (ha : 0 < p.wt a) :
      W (e a) = (p.push f).wt (f a) / (p.push (u ∘ f)).wt ((u ∘ f) a) *
        (p.push g).wt (g a) := by
    simp only [W, e, jointBound, ite_true, ← h a ha, push_comp, Function.comp_apply]
  have hp (a : A) (ha : 0 < p.wt a) : 0 < W (e a) := by
    rw [he a ha]
    exact mul_pos (div_pos (ha.trans_le (self_le_push _ _ _))
      (ha.trans_le (self_le_push _ _ _))) (ha.trans_le (self_le_push _ _ _))
  have hG := p.gibbs (fun a => W (e a)) (fun _ => hW _) hs hp
  have hterm (a : A) : p.wt a * log (W (e a)) =
      p.wt a * log ((p.push f).wt (f a)) -
      p.wt a * log ((p.push (u ∘ f)).wt ((u ∘ f) a)) +
      p.wt a * log ((p.push g).wt (g a)) := by
    rcases (p.nn a).eq_or_lt with ha|ha
    · simp [← ha]
    rw [he a ha]
    have hf := (ha.trans_le (p.self_le_push f a)).ne'
    have hg := (ha.trans_le (p.self_le_push g a)).ne'
    have hu := (ha.trans_le (p.self_le_push (u ∘ f) a)).ne'
    rw [log_mul (div_ne_zero hf hu) hg, log_div hf hu, mul_add, mul_sub]
  simp only [hterm, sum_add_distrib, sum_sub_distrib] at hG
  rw [H_push, H_push p f, H_push p g]
  linarith

end Law

end
end Linnik2.Lift

end

/- GraphMask -/
section
namespace Linnik2.Lift
open Finset
noncomputable section

namespace Law
variable {I G : Type*} [Fintype I] [DecidableEq I] [Fintype G] [AddCommGroup G]

def correlation (p : Law (I → G)) : ℝ :=
  (∑ i, (p.push fun a => a i).H) - p.H

theorem mask_entropy (p : Law (I → G)) (hzero : ∀ a, 0 < p.wt a → ∑ i, a i = 0)
    (S : Finset I) :
    (p.push fun a => ∑ i ∈ S, a i).H ≤ p.correlation := by
  let u := fun a : S → G => ∑ i, a i
  let v := fun a : ↥(Sᶜ) → G => -∑ i, a i
  have hu : u ∘ select S = (fun a : I → G => ∑ i ∈ S, a i) := by
    funext a
    exact sum_attach S a
  have hv : v ∘ select Sᶜ = (fun a : I → G => -∑ i ∈ Sᶜ, a i) := by
    funext a
    exact congrArg Neg.neg (sum_attach Sᶜ a)
  have hi : Function.Injective (fun a : I → G => (select S a, select Sᶜ a)) := by
    intro a b e
    funext i
    by_cases h : i ∈ S
    · exact congrFun (congrArg Prod.fst e) ⟨i,h⟩
    · exact congrFun (congrArg Prod.snd e) ⟨i,mem_compl.mpr h⟩
  have h (a : I → G) (ha : 0 < p.wt a) : u (select S a) = v (select Sᶜ a) := by
    change (u ∘ select S) a = (v ∘ select Sᶜ) a
    rw [hu, hv, eq_neg_iff_add_eq_zero, sum_add_sum_compl, hzero a ha]
  have hb := p.shared_entropy _ _ u v hi h
  rw [hu] at hb
  have hc := hb.trans (add_le_add (p.subset_bound S) (p.subset_bound Sᶜ))
  rw [sum_add_sum_compl] at hc
  exact le_sub_iff_add_le.mpr (by rw [add_comm]; exact hc)

end Law

end
end Linnik2.Lift

end

/- GraphReturn -/
section
namespace Linnik2.Lift
open Finset
noncomputable section

namespace Law
open Real
variable {I G : Type*} [Fintype I] [DecidableEq I] [Fintype G] [AddCommGroup G]

def restricted (q : I → Law G) (a : I → G) : ℝ := by
  classical
  exact if ∑ i, a i = 0 then ∏ i, (q i).wt (a i) else 0

def prob (q : I → Law G) : ℝ := ∑ a, restricted q a

def bridge (q : I → Law G) (h : 0 < prob q) : Law (I → G) := by
  refine ⟨fun a => restricted q a / prob q, ?_, ?_⟩
  · intro a
    apply div_nonneg _ h.le
    unfold restricted
    split
    · exact prod_nonneg (fun i _ => (q i).nn _)
    · exact le_rfl
  · simpa only [← sum_div, prob] using div_self h.ne'

theorem bridge_zero (q : I → Law G) (h : 0 < prob q)
    (a : I → G) (ha : 0 < (bridge q h).wt a) : ∑ i, a i = 0 := by
  by_contra hn
  simp [bridge, restricted, hn] at ha

theorem bridge_wt (q : I → Law G) (h : 0 < prob q)
    (a : I → G) (ha : 0 < (bridge q h).wt a) :
    (bridge q h).wt a = (∏ i, (q i).wt (a i)) / prob q := by
  have hz := bridge_zero q h _ ha
  simp [bridge, restricted, hz]

theorem bridge_pos (q : I → Law G) (h : 0 < prob q)
    (a : I → G) (ha : 0 < (bridge q h).wt a) (i : I) : 0 < (q i).wt (a i) := by
  by_contra! hn
  have hz := hn.antisymm ((q i).nn _)
  rw [bridge_wt q h a ha, prod_eq_zero (mem_univ i) hz, zero_div] at ha
  exact lt_irrefl _ ha

theorem push_pos_back {A B : Type*} [Fintype A] [Fintype B] (p : Law A) (f : A → B)
    (b : B) (h : 0 < (p.push f).wt b) : ∃ a, f a = b ∧ 0 < p.wt a := by
  by_contra! hn
  apply h.not_ge
  unfold push
  dsimp
  apply sum_nonpos
  intro a _
  split
  · exact hn _ ‹_›
  · exact le_rfl

end Law

end
end Linnik2.Lift

end

/- GraphBudget -/
section
namespace Linnik2.Lift
open Finset
noncomputable section

namespace Law
open Real
variable {I G : Type*} [Fintype I] [DecidableEq I] [Fintype G] [AddCommGroup G]

theorem cost_coord (q : I → Law G) (h : 0 < prob q) (i : I) :
    ((bridge q h).push fun a => a i).H ≤
      -∑ a, (bridge q h).wt a * log ((q i).wt (a i)) := by
  let f := fun a : I → G => a i
  have sp (b : G) (hb : 0 < ((bridge q h).push f).wt b) : 0 < (q i).wt b := by
    obtain ⟨a,rfl,ha⟩ := push_pos_back (bridge q h) f b hb
    exact bridge_pos q h _ ha i
  have hG := gibbs ((bridge q h).push f) (q i).wt (q i).nn (q i).total.le sp
  rw [show (∑ b, ((bridge q h).push f).wt b * log ((q i).wt b)) =
    (∑ a, (bridge q h).wt a * log ((q i).wt (f a)))
      from push_eval _ _ (fun b => log ((q i).wt b))] at hG
  exact hG

theorem entropy_formula (q : I → Law G) (h : 0 < prob q) :
    (bridge q h).H =
    (∑ i, -∑ a, (bridge q h).wt a * log ((q i).wt (a i))) + log (prob q) := by
  let p := bridge q h
  have he (a : I → G) : p.wt a * log (p.wt a) =
      (∑ i, p.wt a * log ((q i).wt (a i))) - p.wt a * log (prob q) := by
    rw [← mul_sum, ← mul_sub]
    rcases (p.nn a).eq_or_lt with ha|ha
    · simp [← ha]
    apply congrArg (p.wt a * ·)
    have hp := bridge_pos q h a ha
    rw [show p.wt a = _ from bridge_wt q h a ha,
      log_div (prod_pos fun i _ => hp i).ne' h.ne', log_prod fun i _ => (hp i).ne']
  change p.H = (∑ i, -∑ a, p.wt a * log ((q i).wt (a i))) + log (prob q)
  simp only [H, he, sum_sub_distrib, ← sum_mul, p.total, one_mul, sum_neg_distrib]
  rw [sum_comm]
  ring

theorem correlation_le (q : I → Law G) (h : 0 < prob q) :
    (bridge q h).correlation ≤ -log (prob q) := by
  unfold correlation
  rw [entropy_formula]
  have he := sum_le_sum (s := univ) (fun i _ => cost_coord q h i)
  linarith

theorem bridge_entropy (q : I → Law G) (h : 0 < prob q) (S : Finset I) :
    ((bridge q h).push fun a => ∑ i ∈ S, a i).H ≤ -log (prob q) :=
  ((bridge q h).mask_entropy (bridge_zero q h) S).trans (correlation_le _ _)

end Law


end
end Linnik2.Lift

end

/- GraphFourier -/
section
namespace Linnik2.Lift
open Finset
noncomputable section

namespace Law
open ZMod
variable {I : Type*} {M : ℕ} [NeZero M]

def hat (p : Law (ZMod M)) (d : ZMod M) : ℂ :=
  ∑ x, (p.wt x : ℂ) * stdAddChar (d * x)

theorem trig_prod (a : I → ZMod M) (d : ZMod M) (S : Finset I) :
    ∏ i ∈ S, stdAddChar (d * a i) = stdAddChar (d * ∑ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S h ih => rw [prod_insert h, sum_insert h, ih, mul_add, AddChar.map_add_eq_mul]

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem diag (q : I → Law (ZMod M)) (a : I → ZMod M) :
    ∑ d, ∏ i, ((q i).wt (a i) * stdAddChar (d * a i)) =
    (M : ℂ) * restricted q a := by
  simp only [prod_mul_distrib, trig_prod, ← mul_sum]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar M), ZMod.card]
  by_cases h : ∑ i, a i = 0
  · simp [restricted, h, mul_comm]
  · simp [restricted, h]

theorem fourier_return (q : I → Law (ZMod M)) :
    ∑ d, ∏ i, (q i).hat d = (M : ℂ) * prob q := by
  unfold hat prob
  simp only [Fintype.prod_sum, Complex.ofReal_sum, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => diag _ _

theorem positive_return (q : Law (ZMod M)) (b : ZMod M → ℝ)
    (hb : ∀ d, q.hat d = (b d : ℂ)) (I : Type*) [Fintype I] [DecidableEq I] :
    ∑ d, b d ^ Fintype.card I = (M : ℝ) * prob (fun _ : I => q) := by
  apply Complex.ofReal_injective
  have eq := fourier_return (fun _ : I => q)
  simpa [hb] using eq

theorem rich_return (q : Law (ZMod M)) (b : ZMod M → ℝ)
    (he : ∀ d, q.hat d = (b d : ℂ)) (hb : ∀ d, 0 ≤ b d)
    (A : Finset (ZMod M)) {c : ℝ} (hc : 0 < c) (hA : ∀ d ∈ A, c ≤ b d)
    (I : Type*) [Fintype I] [DecidableEq I] :
    A.card * c ^ Fintype.card I ≤ (M : ℝ) * prob (fun _ : I => q) := by
  rw [← positive_return q b he I]
  calc
    _ = ∑ _ ∈ A, c ^ Fintype.card I := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ A, b d ^ Fintype.card I := sum_le_sum (fun d hd =>
      pow_le_pow_left₀ hc.le (hA d hd) _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun d _ _ => pow_nonneg (hb d) _)

end Law

end
end Linnik2.Lift

end

/- RillRow -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

def invfreq (q : ℕ) (v : I → ℕ) (s : I → Bool) : ZMod q :=
  ∑ i, if s i then (v i : ZMod q)⁻¹ else -(v i : ZMod q)⁻¹

lemma inv_zero (hv : ∀ i, (v i).Coprime q) (hz : invfreq q v s = 0) :
    (q:ℤ) ∣ code s v := by
  rw [←intCast_zmod_eq_zero_iff_dvd]
  suffices (code s v : ZMod q) = (∏ i, (v i : ZMod q)) * invfreq q v s from
    this.trans (by rw [hz,mul_zero])
  rw [code,Int.cast_sum,invfreq,mul_sum]
  apply sum_congr rfl
  intro i hi
  have he : (∏ j, (v j : ZMod q)) * (v i : ZMod q)⁻¹ = cofact v i := by
    rw [←mul_prod_erase _ _ hi,mul_right_comm,ZMod.coe_mul_inv_eq_one (v i) (hv i),
      one_mul,cofact,Nat.cast_prod]
  split <;> simp [he]

def turn (c : Bool) (w : ℂ) := if c then w else conj w

def word (M : ℕ) {q : ℕ} [NeZero q] (b : ℕ → ℂ) (x : ZMod q) :=
  ∑ j ∈ Icc 1 M, b j * stdAddChar (x*(j:ZMod q)⁻¹)

def ticket (v : I → ℕ) (s : I → Bool) (b : ℕ → ℂ) : ℂ :=
  ∏ i, turn (s i) (b (v i))

lemma word_factor [NeZero q] (v : I → ℕ) (s : I → Bool) (b : ℕ → ℂ) (x : ZMod q) :
    (∏ i, turn (s i) (b (v i) * stdAddChar (x*(v i:ZMod q)⁻¹))) =
      ticket v s b * stdAddChar (x * invfreq q v s) := by
  rw [ticket,invfreq,←Lift.Law.trig_prod,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  unfold turn
  split
  · rfl
  rw [map_mul,mul_neg,stdAddChar_apply,stdAddChar_apply,AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]


end
end Linnik2.Rill

end

/- RillPower -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

abbrev Lane (k : ℕ) := Fin k × Bool

lemma lanes (k : ℕ) : Fintype.card (Lane k) = 2*k := by
  simp [Lane,mul_comm]

lemma box_sum (f : I → ℕ → ℂ) :
    (∑ v ∈ box I M, ∏ i, f i (v i)) = ∏ i, ∑ j ∈ Icc 1 M, f i j :=
  sum_prod_piFinset (Icc 1 M) f

lemma expand [NeZero q] (M k : ℕ) (b : ℕ → ℂ) (x : ZMod q) :
    (↑(‖word M b x‖^(2*k)) : ℂ) =
    ∑ v ∈ box (Lane k) M, ticket v Prod.snd b * stdAddChar (x * invfreq q v Prod.snd) := by
  have ht : ∀ c : Bool, ∑ j ∈ Icc 1 M, turn c (b j * stdAddChar (x*(j:ZMod q)⁻¹)) =
      turn c (word M b x) := by
    intro c
    cases c <;> simp [turn,word]
  simp_rw [← word_factor]
  refine Eq.trans ?_ (box_sum (M := M) (fun i : Lane k => fun j =>
    turn i.2 (b j * stdAddChar (x*(j:ZMod q)⁻¹)))).symm
  simp only [ht]
  simp only [Fintype.prod_prod_type,Fintype.prod_bool,turn,Bool.false_eq_true,↓reduceIte,
    prod_const,card_univ,Fintype.card_fin,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    pow_mul,Complex.ofReal_pow]

lemma folded [NeZero q] (M k : ℕ) (b : ℕ → ℂ) :
    (↑(∑ x : ZMod q, ‖word M b x‖^(2*k)) : ℂ) =
    ∑ v ∈ box (Lane k) M, ticket v Prod.snd b *
        (if invfreq q v Prod.snd = 0 then (q:ℂ) else 0) := by
  rw [Complex.ofReal_sum]
  simp_rw [expand]
  rw [sum_comm]
  simp only [←mul_sum,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),ZMod.card,apply_ite Nat.cast,Nat.cast_zero]


end
end Linnik2.Rill

end

/- RillMoment -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

structure Small (M q : ℕ) (b : ℕ → ℂ) : Prop where
  size : ∀ i ∈ Icc 1 M, ‖b i‖ ≤ 1
  unit : ∀ i ∈ Icc 1 M, b i ≠ 0 → i.Coprime q

lemma Small.digit (hb : Small M q b) (s : I → Bool) (hv : v ∈ box I M) :
    ‖ticket v s b * (if invfreq q v s = 0 then (q:ℂ) else 0)‖ ≤
      (q:ℝ) * (if (q:ℤ) ∣ code s v then 1 else 0) := by
  have ht : ‖ticket v s b‖ ≤ 1 := by
    rw [ticket,norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
      simpa [turn,apply_ite norm] using hb.size (v i) (mem_Icc.mpr (box_mem.mp hv i))
  by_cases h : ticket v s b = 0
  · rw [h,zero_mul,norm_zero]
    split <;> simp
  have hy : ∀ i, (v i).Coprime q := by
    intro i
    apply hb.unit (v i) (mem_Icc.mpr (box_mem.mp hv i))
    intro he
    exact h (prod_eq_zero (mem_univ i) (by simp [turn,he]))
  by_cases hz : invfreq q v s = 0
  · simp only [hz,↓reduceIte,inv_zero hy hz,mul_one,norm_mul,Complex.norm_natCast]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) ht
  rw [ite_eq_right hz,mul_zero,norm_zero]
  split <;> simp

theorem Small.moment [NeZero q] (hb : Small M q b) (k : ℕ) :
    (∑ x : ZMod q, ‖word M b x‖^(2*k)) ≤ (q:ℝ) * cost M q (@Prod.snd (Fin k) Bool) := by
  calc
    _ = ‖(↑(∑ x : ZMod q, ‖word M b x‖^(2*k)) : ℂ)‖ := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    _ ≤ _ := by
      rw [folded,cost,mul_sum]
      exact (norm_sum_le _ _).trans (sum_le_sum fun _ hv => hb.digit Prod.snd hv)


end
end Linnik2.Rill

end

/- RillPoints -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

omit [Fintype I] in
lemma holder (u : Finset I) (f : I → ℝ) (hf : ∀ i ∈ u, 0 ≤ f i) (hk : 1 ≤ k) :
    (∑ i ∈ u, f i)^k ≤ (u.card:ℝ)^(k-1) * ∑ i ∈ u, (f i)^k := by
  have hr : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  simpa only [←Nat.cast_pred hk, Real.rpow_natCast] using
    Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg u hr hf

def unitsUp (M q : ℕ) := (Icc 1 M).filter (fun i => i.Coprime q)

def probe (t : ZMod q) (i : ℕ) := t * (i:ZMod q)⁻¹

lemma sampled (t : ZMod q) (ht : M < addOrderOf t) :
    Set.InjOn (probe t) (unitsUp M q) := by
  have step (i : ℕ) (hi : i ∈ unitsUp M q) : (i:ZMod q) * probe t i = t := by
    rw [probe,mul_left_comm,ZMod.coe_mul_inv_eq_one i (mem_filter.mp hi).2,mul_one]
  have strict (i j : ℕ) (hi : i ∈ unitsUp M q) (hj : j ∈ unitsUp M q) (h : i < j)
      (he : probe t i = probe t j) : False := by
    have hm : addOrderOf t ∣ j-i := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero,nsmul_eq_mul,Nat.cast_sub h.le,sub_mul,
        ←step i hi,he]
      rw [←mul_assoc,mul_comm (j:ZMod q),mul_assoc,step j hj,←he,step i hi]
      simp
    exact (not_le_of_gt ht) ((Nat.le_of_dvd (Nat.sub_pos_of_lt h) hm).trans
      ((Nat.sub_le _ _).trans (mem_Icc.mp (mem_filter.mp hj).1).2))
  intro i hi j hj he
  exact le_antisymm (le_of_not_gt fun h => strict j i hj hi h he.symm)
    (le_of_not_gt fun h => strict i j hi hj h he)


end
end Linnik2.Rill

end

/- RillBilinear -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {f : ℕ → ℂ}

def twist (M : ℕ) {q : ℕ} [NeZero q] (t : ZMod q) (f b : ℕ → ℂ) :=
  ∑ i ∈ unitsUp M q, f i * word M b (probe t i)

theorem weighted [NeZero q] (t : ZMod q) (ht : M < addOrderOf t)
    (hf : ∀ i ∈ Icc 1 M, ‖f i‖ ≤ 1) (hb : Small M q b) (hk : 0 < k) :
    ‖twist M t f b‖^(2*k) ≤ (M:ℝ)^(2*k-1) * (q * cost M q (@Prod.snd (Fin k) Bool)) := by
  let F := fun x : ZMod q => ‖word M b x‖
  have hu : (unitsUp M q).card ≤ M := by
    simpa [Nat.card_Icc] using card_le_card
      (show unitsUp M q ⊆ Icc 1 M from filter_subset _ _)
  have hh : ‖twist M t f b‖ ≤ ∑ i ∈ unitsUp M q, F (probe t i) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf i (mem_filter.mp hi).1)
  refine (pow_le_pow_left₀ (norm_nonneg _) hh _).trans ((holder _ _ (fun _ _ =>
    norm_nonneg _) (by omega : 1 ≤ 2*k)).trans ?_)
  apply mul_le_mul (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hu) _)
      _ (sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _) (by positivity)
  rw [← sum_image (f := fun x => F x ^ (2*k)) (sampled t ht)]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun x _ _ => pow_nonneg (norm_nonneg _) _)).trans (hb.moment k)


end
end Linnik2.Rill

end

/- RillScale -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

def mass (M q k : ℕ) := cost M q (@Prod.snd (Fin k) Bool)

structure Reservoir (M k : ℕ) (D : ℝ) : Prop where
  one : 1 ≤ D
  div : ∀ d ∈ Icc 1 (M^k+(2*k)*M^(2*k)), (d.divisors.card:ℝ) ≤ D

lemma Reservoir.pool (r : Reservoir M k D) (hk : 0 < k) :
    (∑ q ∈ Icc 1 (M^k), mass M q k) ≤ 2 * (M:ℝ)^(2*k) * D^(2*k) := by
  refine (average (lanes k) Prod.snd r.div r.one (M^k)).trans ?_
  rw [Nat.cast_pow,← mul_assoc,←pow_add,←two_mul k]
  rw [mul_assoc 2,two_mul ((M:ℝ)^(2*k)*D^(2*k))]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_self_pow₀ r.one
    (by omega : 2*k ≠ 0)) (by positivity))

lemma Reservoir.rescale (r : Reservoir M k D) (hk : 0 < k)
    {F : ℕ → ℝ} (hf : ∀ q ∈ Icc 1 (M^k), 0 ≤ F q)
    (hg : ∀ q ∈ Icc 1 (M^k), (F q)^(2*k) ≤ (M:ℝ)^(2*k-1) * (q * mass M q k)) :
    (∑ q ∈ Icc 1 (M^k), F q)^(2*k) ≤
      2 * D^(2*k) * (M:ℝ)^(2*k*(k+2)-1) := by
  refine (holder _ F hf (by omega : 1 ≤ 2*k)).trans ?_
  have he : (∑ q ∈ Icc 1 (M^k), F q^(2*k)) ≤
      M^(2*k-1) * ((M:ℝ)^k*(2 * (M:ℝ)^(2*k) * D^(2*k))) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (r.pool hk) (by positivity)) (by positivity))
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun q hq => (hg _ hq).trans ?_
    gcongr
    · exact cost_nn _ _ _
    exact_mod_cast (mem_Icc.mp hq).2
  apply (mul_le_mul_of_nonneg_left he (by positivity)).trans
  rw [Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_pow,←pow_mul]
  apply le_of_eq
  rw [show 2*k*(k+2)-1 = k*(2*k-1)+(2*k-1)+k+2*k by
    rw [Nat.mul_sub_left_distrib]
    have hi : k ≤ k*(2*k) := Nat.le_mul_of_pos_right k (by omega)
    ring_nf at hi ⊢
    omega]
  simp only [pow_add]
  ring


end
end Linnik2.Rill

end

/- RillSaving -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

def fee (M k q : ℕ) :=
  ((M:ℝ)^(2*k-1) * (q * mass M q k)) ^ (((2*k:ℕ):ℝ)⁻¹)

lemma fee_nn (M k q : ℕ) : 0 ≤ fee M k q :=
  rpow_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) (cost_nn _ _ _))) _

lemma fee_eq (M q : ℕ) (hk : 0 < k) :
    fee M k q ^ (2*k) = (M:ℝ)^(2*k-1) * (q * mass M q k) := by
  have h : 0 ≤ mass M q k := cost_nn _ _ _
  rw [fee,←Real.rpow_mul_natCast (by positivity),inv_mul_cancel₀ (by positivity),rpow_one]

lemma ticket_bound [NeZero q] (t : ZMod q) (ht : M < addOrderOf t)
    {f : ℕ → ℂ} (hf : ∀ i ∈ Icc 1 M, ‖f i‖ ≤ 1)
    (hb : Small M q b) (hk : 0 < k) :
    ‖twist M t f b‖ ≤ fee M k q := by
  apply le_of_pow_le_pow_left₀ (n := 2*k) (by omega) (fee_nn _ _ _)
  rw [fee_eq _ _ hk]
  exact weighted t ht hf hb hk

theorem Reservoir.total (r : Reservoir M k D) (hk : 0 < k) :
    (∑ q ∈ Icc 1 (M^k), fee M k q)^(2*k) ≤
      2 * D^(2*k) * (M:ℝ)^(2*k*(k+2)-1) :=
  r.rescale hk (fun _ _ => fee_nn _ _ _) fun _ _ => (fee_eq _ _ hk).le

theorem Reservoir.six (r : Reservoir M 6 D) :
    (∑ q ∈ Icc 1 (M^6), fee M 6 q) ≤ 2 * D * (M:ℝ)^(95/12:ℝ) := by
  have hp := r.one
  apply le_of_pow_le_pow_left₀ (n := 12) (by decide) (by positivity)
  refine (r.total (by decide)).trans ?_
  rw [mul_pow,mul_pow,←Real.rpow_mul_natCast (by positivity)]
  norm_num [show (95/12:ℝ)*12=95 by norm_num,Real.rpow_ofNat]
  gcongr
  norm_num


end
end Linnik2.Rill

end

/- RillTuran -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

def unitExp (x : ℝ) := Complex.exp (2*π*Complex.I*(x:ℂ))

def expCost (S : Finset ℕ) (f : ℕ → ℝ) (H : ℕ) :=
  (S.card:ℝ) / (H+1:ℝ) + ∑ h ∈ Icc 1 H, (1/(h:ℝ)) *
    ‖∑ v ∈ S, unitExp (h * f v)‖

def Turan (B : ℝ) : Prop := 1 ≤ B ∧
  ∀ (S : Finset ℕ) (f : ℕ → ℝ) (H : ℕ), 1 ≤ H → ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
    |((S.filter fun v => a ≤ Int.fract (f v)).card : ℝ) - (1-a) * S.card| ≤
      B * expCost S f H

lemma cost_pos (S : Finset ℕ) (f : ℕ → ℝ) (H : ℕ) : 0 ≤ expCost S f H := by
  unfold expCost
  positivity

theorem turan : ∃ B, Turan B := by
  obtain ⟨C,_,h⟩ := Conjectures.Goldbach.ErdosTuran1948DiscrepancyExponentialSumInequality
  refine ⟨max C 1,le_max_right _ _,?_⟩
  intro S f H hH a ha hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (cost_pos S f H))
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp [expCost]
  let e := S.equivFin.symm
  have he := h S.card H (card_pos.mpr hs) hH (fun i => f (e i).val) a 1 ha hu le_rfl
  have hp : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hc : ((univ.filter fun n : Fin S.card =>
      a ≤ Int.fract (f (e n).val) ∧ Int.fract (f (e n).val) < 1).card : ℝ) =
      (S.filter fun v => a ≤ Int.fract (f v)).card := by
    simp only [natCast_card_filter,Int.fract_lt_one,and_true]
    exact (Equiv.sum_comp e (fun i => if a ≤ Int.fract (f i.val) then (1:ℝ) else 0)).trans
      (sum_attach S (fun v => if a ≤ Int.fract (f v) then (1:ℝ) else 0))
  have hx (j : ℕ) : ∑ i : Fin S.card, unitExp (j * f (e i).val) =
      ∑ i ∈ S, unitExp (j * f i) :=
    (Equiv.sum_comp e (fun i => unitExp (j * f i.val))).trans (sum_attach S (fun v => unitExp (j * f v)))
  simp only [natCast_card_filter,Int.fract_lt_one,and_true] at he hc
  rw [hc] at he
  simp only [norm_div,Complex.norm_natCast] at he
  simp only [unitExp,Complex.ofReal_mul] at hx
  simp_rw [hx] at he
  rw [←div_le_div_iff_of_pos_right hp,←abs_of_pos hp,←abs_div]
  simp only [abs_of_pos hp,sub_div,mul_div_cancel_right₀ _ hp.ne',expCost,
    mul_div_assoc,add_div,sum_div,div_right_comm _ (H+1:ℝ),div_self hp.ne']
  simpa only [unitExp,Complex.ofReal_mul,sum_boole] using he


end
end Linnik2.Rill

end

/- RillStairs -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

def step (K j : ℕ) (x : ℝ) :=
  (if (j:ℝ)/K ≤ Int.fract x then 1 else 0) - (1-(j:ℝ)/K)

def saw (x : ℝ) := Int.fract x - 1/2

lemma edge (hk : 1 ≤ k) (x : ℝ) :
    (∑ j ∈ range k, if (j:ℝ)/k ≤ Int.fract x then (1:ℝ) else 0) =
    (⌊Int.fract x * k⌋₊:ℝ)+1 := by
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hs : 0 ≤ Int.fract x * k := mul_nonneg (Int.fract_nonneg _) hp.le
  have ht : ⌊Int.fract x * k⌋₊ < k := by
    rw [Nat.floor_lt hs]
    simpa using mul_lt_mul_of_pos_right (Int.fract_lt_one x) hp
  have he : (range k).filter (fun j : ℕ => (j:ℝ)/k ≤ Int.fract x) =
      range (⌊Int.fract x * k⌋₊+1) := by
    ext i
    rw [mem_filter,mem_range,mem_range,div_le_iff₀ hp,←Nat.le_floor_iff hs]
    omega
  rw [sum_boole,he,card_range,Nat.cast_add,Nat.cast_one]

lemma mean_edge (hk : 1 ≤ k) :
    (∑ j ∈ range k, (1-(j:ℝ)/k)) = ((k:ℝ)+1)/2 := by
  have he : (∑ j ∈ range k, (j:ℝ))*2 = (k:ℝ)*(k-1:ℝ) := by
    have hh := congrArg (Nat.cast : ℕ → ℝ) (Finset.sum_range_id_mul_two k)
    push_cast [Nat.cast_sub hk] at hh
    exact hh
  rw [sum_sub_distrib,←sum_div,sum_const,card_range,nsmul_eq_mul]
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  field_simp
  linarith

lemma stairs (hk : 1 ≤ k) (x : ℝ) :
    |(∑ j ∈ range k, step k j x) - k * saw x| ≤ 1 := by
  unfold saw step
  rw [sum_sub_distrib,edge hk,mean_edge hk]
  have hn : 0 ≤ Int.fract x * k := mul_nonneg (Int.fract_nonneg _) (Nat.cast_nonneg _)
  rw [abs_le]
  constructor <;> linarith [Nat.floor_le hn,Nat.lt_floor_add_one (Int.fract x * k)]


end
end Linnik2.Rill

end

/- RillTeeth -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

theorem Turan.sum_step (h : Turan B) (S : Finset ℕ) (f : ℕ → ℝ) (hH : 1 ≤ H)
    (j : ℕ) (hj : j ∈ range (H+1)) :
    |∑ v ∈ S, step (H+1) j (f v)| ≤ B * expCost S f H := by
  unfold step
  rw [sum_sub_distrib,sum_boole,sum_const,nsmul_eq_mul,mul_comm (S.card:ℝ)]
  apply h.2 _ _ _ hH _ (by positivity)
  rw [div_le_iff₀ (by positivity),one_mul]
  exact Nat.cast_le.mpr (mem_range.mp hj).le

theorem Turan.teeth (h : Turan B) (S : Finset ℕ) (f : ℕ → ℝ) (hH : 1 ≤ H) :
    |∑ v ∈ S, saw (f v)| ≤ (B+1) * expCost S f H := by
  let F := fun j v => step (H+1) j (f v)
  let A := ∑ j ∈ range (H+1), ∑ v ∈ S, F j v
  have ha : |A| ≤ ((H:ℝ)+1) * (B * expCost S f H) := by
    refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (h.sum_step S f hH))).trans_eq ?_
    simp
  have ht : |A-((H:ℝ)+1)*∑ v ∈ S, saw (f v)| ≤ (S.card:ℝ) := by
    have hz : ∀ v ∈ S, |(∑ j ∈ range (H+1), F j v) - ((H:ℝ)+1)*saw (f v)| ≤ 1 :=
      fun v _ => by simpa [F] using stairs (by omega : 1 ≤ H+1) (f v)
    rw [show A = ∑ v ∈ S, ∑ j ∈ range (H+1), F j v from sum_comm (f := F),mul_sum,
      ←sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hz).trans_eq (by simp))
  have hp : 0 < (H:ℝ)+1 := by positivity
  have hs : (S.card:ℝ) ≤ (H+1:ℝ)*expCost S f H := by
    rw [mul_comm,←div_le_iff₀ hp,expCost]
    exact le_add_of_nonneg_right (by positivity)
  apply le_of_mul_le_mul_left _ hp
  rw [←abs_of_pos hp,←abs_mul,abs_of_pos hp]
  exact le_trans (abs_le.mpr ⟨by linarith [(abs_le.mp ha).1,(abs_le.mp ht).2],
    by linarith [(abs_le.mp ha).2,(abs_le.mp ht).1]⟩) le_rfl


end
end Linnik2.Rill

end

/- RillLines -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

def grid (q : ℕ) [NeZero q] (t : ZMod q) (u v : ℕ) :=
  stdAddChar (probe t u * (v:ZMod q)⁻¹)

def batch (P S : Finset ℕ) (F : ℕ → ℕ → ℂ) :=
  ∑ u ∈ P, ‖∑ v ∈ S, F u v‖

theorem batch_bound [NeZero q] (t : ZMod q) (ht : M < addOrderOf t)
    (hP : P ⊆ unitsUp M q) (hS : S ⊆ unitsUp M q) :
    batch P S (grid q t) ≤ fee M 6 q := by
  let b := fun v : ℕ => if v ∈ S then (1:ℂ) else 0
  have hb : Small M q b := by
    refine ⟨fun i _ => ?_,fun i _ h => ?_⟩
    · unfold b
      split <;> simp
    · exact (mem_filter.mp (hS (show i ∈ S from by simpa [b] using h))).2
  have he (u : ℕ) : ∑ v ∈ S, grid q t u v = word M b (probe t u) := by
    have ha : S ⊆ Icc 1 M := hS.trans (filter_subset _ _)
    simp only [word,b,ite_mul,one_mul,zero_mul,←sum_filter,filter_mem_eq_inter,
      inter_eq_right.mpr ha,grid]
  let w u := word M b (probe t u)
  let z u := if u ∈ P then (‖w u‖:ℂ) / w u else 0
  have hz (u : ℕ) (_hu : u ∈ Icc 1 M) : ‖z u‖ ≤ 1 := by
    by_cases hu : u ∈ P
    · by_cases hx : w u = 0
      · simp [z,hu,hx]
      · simp [z,hu,div_self (norm_ne_zero_iff.mpr hx)]
    simp [z,hu]
  have hj : twist M t z b = (batch P S (grid q t) : ℂ) := by
    simp only [batch,he,Complex.ofReal_sum,twist]
    refine (sum_subset hP ?_).symm.trans (sum_congr rfl fun u hu => ?_)
    · exact fun u _ hu => by simp [z,hu]
    · change z u * w u = (↑‖w u‖ : ℂ)
      by_cases hw : w u = 0
      · simp [hw]
      simp [z,hu,hw]
  have hc := ticket_bound t ht hz hb (by decide : 0 < 6)
  rw [hj,Complex.norm_real,Real.norm_eq_abs] at hc
  exact (le_abs_self _).trans hc


end
end Linnik2.Rill

end

/- RillAbel -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {F W : ℕ → ℕ → ℂ}

lemma abel_point (hS : S ⊆ Icc V (2*V)) (F W : ℕ → ℕ → ℂ) (u : ℕ) :
    (∑ v ∈ S, F u v * W u v) = (∑ v ∈ S, F u v) * W u V +
      ∑ j ∈ Ico V (2*V), (∑ v ∈ S.filter (j < ·), F u v) * (W u (j+1) - W u j) := by
  simp only [sum_filter,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := Ico V (2*V)),←sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  have hs := mem_Icc.mp (hS hv)
  have he : (Ico V (2*V)).filter (· < v) = Ico V v := by
    ext x
    simp only [mem_filter,mem_Ico]
    omega
  rw [←sum_filter,he,←mul_sum,sum_Ico_sub _ hs.1]
  ring

lemma abel_cost (hS : S ⊆ Icc V (2*V)) (hr : 0 ≤ R)
    (hf : ∀ T ⊆ S, batch P T F ≤ B)
    (hw : ∀ u ∈ P, ‖W u V‖ ≤ 1)
    (hd : ∀ u ∈ P, ∀ j ∈ Ico V (2*V), ‖W u (j+1) - W u j‖ ≤ R) :
    batch P S (fun u v => F u v * W u v) ≤ B + V*(B*R) := by
  unfold batch
  simp_rw [abel_point hS]
  have he (u : ℕ) (hu : u ∈ P) :
      ‖(∑ v ∈ S, F u v) * W u V +
      ∑ j ∈ Ico V (2*V), (∑ v ∈ S.filter (j < ·), F u v) * (W u (j+1) - W u j)‖ ≤
      ‖∑ v ∈ S, F u v‖ +
      ∑ j ∈ Ico V (2*V), ‖∑ v ∈ S.filter (j < ·), F u v‖ * R := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hw u hu)
    refine sum_le_sum fun j hj => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hd u hu j hj) (norm_nonneg _)
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,sum_comm (t := Ico V (2*V))]
  refine add_le_add (hf S Subset.rfl) ((sum_le_sum (g := fun _ => B*R) fun j _ => ?_).trans_eq ?_)
  · rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right (hf _ (filter_subset _ _)) hr
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*V-V=V by omega]


end
end Linnik2.Rill

end

/- RillDrift -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

open Dwork.Tau.Mean.Geom

lemma unit_gap (x y : ℝ) : ‖unitExp x - unitExp y‖ ≤ 8*|x-y| := by
  change ‖expo x - expo y‖ ≤ _
  have he : expo x - expo y = expo y * (expo (x-y)-1) := by
    rw [mul_sub,←expo_add,add_sub_cancel,mul_one]
  rw [he,norm_mul,norm_expo,one_mul,norm_sub_rev]
  exact Skew.Prefix.one_distance (x-y)

lemma drip (hV : 1 ≤ V) (hr : 0 ≤ R) (hz : |Z| ≤ R*V) (j : ℕ) (hj : V ≤ j) :
    ‖unitExp (Z/(j+1:ℕ)) - unitExp (Z/j)‖ ≤ 8*R/V := by
  refine (unit_gap _ _).trans ?_
  have h : 0 < (V:ℝ) := Nat.cast_pos.mpr hV
  have hj' : (V:ℝ) ≤ j := Nat.cast_le.mpr hj
  have hp : 0 < (j:ℝ) := h.trans_le hj'
  push_cast
  rw [show Z/(j+1:ℝ)-Z/j = -Z/((j+1:ℝ)*j) by field_simp; ring,
    abs_div,abs_neg,abs_of_pos (by positivity : 0 < (j+1:ℝ)*j),←mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) h).mpr
  calc
    _ ≤ 8 * (R*V) * V := by gcongr
    _ = 8 * R * ((V:ℝ)*V) := by ring
    _ ≤ _ := by gcongr; linarith

def path {q : ℕ} [NeZero q] (t : ZMod q) (X : ℝ) (u v : ℕ) :=
  (((probe t u * (v:ZMod q)⁻¹).val:ℝ)/q) + X / u / v

lemma factor_path [NeZero q] (t : ZMod q) (X : ℝ) (h u v : ℕ) :
    unitExp (h * path t X u v) =
      grid q (h*t) u v * unitExp (h * X / u / v) := by
  let z := probe t u * (v:ZMod q)⁻¹
  have he : grid q (h*t) u v = stdAddChar (((h:ℤ)*z.val:ℤ) : ZMod q) := by
    simp [grid,z,probe,mul_assoc]
  rw [he,stdAddChar_coe,path,mul_add,show (h:ℝ)*(X/u/v)=h*X/u/v by ring]
  change expo _ = _*expo _
  rw [expo_add,expo]
  congr 2
  dsimp [z]
  push_cast
  ring


end
end Linnik2.Rill

end

/- RillLane -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

structure Place (M q U : ℕ) (P : Finset ℕ) : Prop where
  one : 1 ≤ U
  span : P ⊆ Icc U (2*U)
  ok : P ⊆ unitsUp M q

lemma Place.sub (h : Place M q U P) {E : Finset ℕ} (he : E ⊆ P) :
    Place M q U E := ⟨h.one,he.trans h.span,he.trans h.ok⟩

lemma Place.card (h : Place M q U P) : (P.card:ℝ) ≤ 2*(U:ℝ) := by
  have hj := card_le_card h.span
  rw [Nat.card_Icc] at hj
  have ha := h.one
  exact_mod_cast (by omega : P.card ≤ 2*U)

theorem Place.lane [NeZero q] (p : Place M q U P) (s : Place M q V S)
    (h : ℕ) (t : ZMod q) (ho : M < addOrderOf (h*t)) (hr : 0 ≤ R)
    (hx : h * |X| ≤ R * U * V) :
    batch P S (fun u v => unitExp (h * path t X u v)) ≤ (1+8*R) * fee M 6 q := by
  have hp : (0:ℝ) < V := Nat.cast_pos.mpr s.one
  simp_rw [factor_path]
  refine (abel_cost (F := grid q (h*t)) (W := fun u v => unitExp (h*X/u/v))
    s.span (show 0 ≤ 8*R/V by positivity) (fun E he => batch_bound _ ho p.ok
      (he.trans s.ok)) (fun u _ => (Dwork.Tau.Mean.Geom.norm_expo _).le) ?_).trans_eq ?_
  · intro u hu j hj
    have he := (mem_Icc.mp (p.span hu)).1
    have hu' : (0:ℝ) < u := Nat.cast_pos.mpr (p.one.trans he)
    apply drip s.one hr _ j (mem_Ico.mp hj).1
    rw [abs_div,abs_mul,abs_of_pos hu',Nat.abs_cast,div_le_iff₀ hu']
    refine hx.trans ?_
    rw [mul_right_comm]
    gcongr
  field_simp


end
end Linnik2.Rill

end

/- RillSeries -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

def largo (H : ℕ) := 1 + Real.log H

lemma largo_one (hH : 1 ≤ H) : 1 ≤ largo H :=
  le_add_of_nonneg_right (log_nonneg (by exact_mod_cast hH))

lemma charge (H : ℕ) : (∑ j ∈ Icc 1 H, 1 / (j:ℝ)) ≤ largo H := by
  have hh := harmonic_le_one_add_log H
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  simpa only [one_div,largo] using hh

theorem Place.exps [NeZero q] (p : Place M q U P) (s : Place M q V S)
    (t : ZMod q) (ho : ∀ h ∈ Icc 1 H, M < addOrderOf (h*t)) (hr : 0 ≤ R)
    (hx : H * |X| ≤ R * U * V) :
    (∑ u ∈ P, expCost S (path t X u) H) ≤
    4*U*V/(H+1:ℝ) + largo H * ((1+8*R) * fee M 6 q) := by
  unfold expCost
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_div_assoc,sum_comm]
  apply add_le_add
  · refine div_le_div_of_nonneg_right ((mul_le_mul p.card s.card (by positivity)
      (by positivity)).trans_eq ?_) (by positivity)
    ring
  have hf := fee_nn M 6 q
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (charge H) (by positivity :
    0 ≤ (1+8*R) * fee M 6 q))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [←mul_sum]
  refine mul_le_mul_of_nonneg_left (p.lane s _ t (ho i hi) hr ?_) (by positivity)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Icc.mp hi).2)
    (abs_nonneg _)).trans hx

theorem Place.error [NeZero q] (h : Turan B) (p : Place M q U P) (s : Place M q V S)
    (t : ZMod q) (ho : ∀ j ∈ Icc 1 H, M < addOrderOf (j*t)) (hr : 0 ≤ R)
    (hx : H * |X| ≤ R * U * V) (hH : 1 ≤ H) :
    (∑ u ∈ P, |∑ v ∈ S, saw (path t X u v)|) ≤
    (B+1) * (4*U*V/(H+1:ℝ) + largo H * ((1+8*R) * fee M 6 q)) := by
  have hb := h.1
  refine (sum_le_sum (fun u _ => h.teeth S (path t X u) hH)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (p.exps s t ho hr hx) (by linarith)


end
end Linnik2.Rill

end

/- RillRange -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

structure Range (M J₀ : ℕ) (L R : ℝ) : Prop where
  above : (M:ℝ)^8 ≤ L * J₀
  live : 0 < L
  long : 1 ≤ J₀
  size : 0 ≤ R

def tax (M J₀ : ℕ) (L R : ℝ) (q : ℕ) :=
  4 * L / q + largo J₀ * ((1+8*R)*fee M 6 q)

lemma Range.base (h : Range M J₀ L R) (q : ℕ) : 4*L/q ≤ tax M J₀ L R q := by
  have hp := h.size
  exact le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans (largo_one h.long))
    (mul_nonneg (by positivity) (fee_nn _ _ _)))

lemma Range.nonneg (h : Range M J₀ L R) (q : ℕ) : 0 ≤ tax M J₀ L R q :=
  le_trans (div_nonneg (mul_nonneg (by norm_num) h.live.le) (Nat.cast_nonneg _)) (h.base q)

lemma early {j : ℕ} [NeZero q] (ho : M * J₀ < addOrderOf t) (hj : j ∈ Icc 1 J₀) :
    M < addOrderOf (j*t) := by
  have hd : addOrderOf t ∣ addOrderOf (j*t) * j := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,mul_smul,nsmul_eq_mul j,addOrderOf_nsmul_eq_zero]
  have hp : 0 < addOrderOf (j*t) := addOrderOf_pos _
  by_contra! he
  exact (not_le_of_gt ho) ((Nat.le_of_dvd (mul_pos hp (mem_Icc.mp hj).1) hd).trans
    (Nat.mul_le_mul he (mem_Icc.mp hj).2))

lemma Place.width (p : Place M q U P) (hp : P.Nonempty) : U ≤ M := by
  obtain ⟨j,hj⟩ := hp
  exact (mem_Icc.mp (p.span hj)).1.trans (mem_Icc.mp (mem_filter.mp (p.ok hj)).1).2

lemma saw_small (x : ℝ) : |saw x| ≤ 1 := by
  rw [saw,abs_le]
  constructor <;> linarith [Int.fract_nonneg x,Int.fract_lt_one x]


end
end Linnik2.Rill

end

/- RillChoice -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

lemma Range.choose [NeZero q] (g : Range M J₀ L R)
    (hU : U ≤ M) (hV : V ≤ M) (hq : (M:ℝ)*M*q ≤ L*J₀) (hx : |X| * q ≤ R * L) :
    ∃ H : ℕ, H ≤ J₀ ∧ H * |X| ≤ R * U * V ∧ 4*U*V/(H+1:ℝ) ≤ 4*L/q := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hl := g.live
  let W := (U:ℝ) * V * q
  have hw : 0 ≤ W := by unfold W; positivity
  have ht : W ≤ L * J₀ := by
    refine le_trans ?_ hq
    unfold W
    gcongr
  let H := ⌊W/L⌋₊
  have hf : H * L ≤ W := (le_div_iff₀ hl).mp (Nat.floor_le (div_nonneg hw hl.le))
  refine ⟨H,Nat.cast_le (α:=ℝ) |>.mp ?_,?_,?_⟩
  · exact le_of_mul_le_mul_right (hf.trans (ht.trans_eq (mul_comm _ _))) hl
  · have ha : 0 ≤ (H:ℝ) := by positivity
    apply le_of_mul_le_mul_right _ (mul_pos hp hl)
    calc
      _ = (H*L) * (|X| * q) := by ring
      _ ≤ W * (R*L) := mul_le_mul hf hx (by positivity) hw
      _ = _ := by unfold W; ring
  rw [div_le_div_iff₀ (by positivity) hp]
  have hg : W ≤ (H+1:ℝ)*L := (div_le_iff₀ hl).mp (Nat.lt_floor_add_one _).le
  unfold W at hg
  linarith

lemma Place.crude (p : Place M q U P) (s : Place M q V S) (f : ℕ → ℕ → ℝ) :
    (∑ u ∈ P, |∑ v ∈ S, saw (f u v)|) ≤ 4*U*V := by
  calc
    _ ≤ ∑ _u ∈ P, ∑ _v ∈ S, (1:ℝ) := sum_le_sum fun u _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => saw_small _)
    _ = (P.card:ℝ)*S.card := by simp
    _ ≤ _ := (mul_le_mul p.card s.card (by positivity) (by positivity)).trans_eq (by ring)


end
end Linnik2.Rill

end

/- RillFrame -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

theorem Range.frame [NeZero q] (g : Range M J₀ L R)
    (p : Place M q U P) (s : Place M q V S) (b : Turan B)
    (ho : M * J₀ < addOrderOf t) (hq : (M:ℝ)*M*q ≤ L*J₀) (hx : |X| * q ≤ R * L) :
    |∑ u ∈ P, ∑ v ∈ S, saw (path t X u v)| ≤ (B+1)*tax M J₀ L R q := by
  have hb := b.1
  have hn : 0 ≤ (B+1)*tax M J₀ L R q := mul_nonneg (by linarith) (g.nonneg q)
  rcases P.eq_empty_or_nonempty with rfl|hp
  · simpa using hn
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simpa using hn
  obtain ⟨H,hH,hz,he⟩ := g.choose (p.width hp) (s.width hs) hq hx
  refine (abs_sum_le_sum_abs _ _).trans ?_
  by_cases h : H = 0
  · subst H
    simp only [Nat.cast_zero,zero_add,div_one] at he
    exact (p.crude s _).trans ((he.trans (g.base q)).trans
      (le_mul_of_one_le_left (g.nonneg q) (by linarith)))
  have hh : 1 ≤ H := Nat.pos_of_ne_zero h
  refine (p.error b s t (fun _ hj => early ho (Icc_subset_Icc_right hH hj))
    g.size hz hh).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  refine add_le_add he (mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (add_nonneg zero_le_one (mul_nonneg (by norm_num) g.size)) (fee_nn _ _ _)))
  exact add_le_add le_rfl (log_le_log (Nat.cast_pos.mpr hh) (Nat.cast_le.mpr hH))

lemma bins (k : ℕ) (hP : P ⊆ unitsUp M q) (hu : ∀ i ∈ P, i < 2^k)
    (f : ℕ → ℝ) (h : ∀ {T U}, T ⊆ P → Place M q U T → |∑ u ∈ T, f u| ≤ B) :
    |∑ u ∈ P, f u| ≤ k*B := by
  induction k generalizing P with
  | zero =>
    have he : P = ∅ := eq_empty_of_forall_notMem fun i hi =>
      (not_lt_of_ge (mem_Icc.mp (mem_filter.mp (hP hi)).1).1) (hu _ hi)
    simp [he]
  | succ k ih =>
    let A := P.filter (· < 2^k)
    let C := P.filter (fun u => ¬u < 2^k)
    have ha : A ⊆ P := filter_subset _ _
    have hc : C ⊆ P := filter_subset _ _
    have he : Place M q (2^k) C := by
      refine ⟨Nat.one_le_pow k 2 (by decide),fun i hi => ?_,hc.trans hP⟩
      exact mem_Icc.mpr ⟨le_of_not_gt (mem_filter.mp hi).2,
        (hu i (hc hi)).le.trans_eq (pow_succ' 2 k)⟩
    rw [← sum_filter_add_sum_filter_not P (fun u => u < 2^k),Nat.cast_succ,add_mul,one_mul]
    exact (abs_add_le _ _).trans (add_le_add (ih (ha.trans hP)
      (fun _ hv => (mem_filter.mp hv).2) (fun hj => h (hj.trans ha))) (h hc he))


end
end Linnik2.Rill

end

/- RillBlock -/
section
namespace Linnik2.Rill
open Finset Function Real Filter ZMod
open scoped Classical BigOperators Topology ComplexConjugate
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {M N k q d a : ℕ} {D B R T : ℝ}
variable {v : I → ℕ} {s : I → Bool}

variable {b : ℕ → ℂ}

variable {U V H A C : ℕ} {P S : Finset ℕ} {X Y Z L : ℝ}

variable {J₀ m n r : ℕ} {t : ZMod q}

def bill (M J₀ n : ℕ) (B L R : ℝ) (q : ℕ) :=
  n * ((n:ℝ) * ((B+1)*tax M J₀ L R q))

lemma tophat (hn : M < 2^n) (hP : P ⊆ unitsUp M q) (i : ℕ) (hi : i ∈ P) :
    i < 2^n := ((mem_Icc.mp (mem_filter.mp (hP hi)).1).2).trans_lt hn

theorem Range.full [NeZero q] (g : Range M J₀ L R)
    (hP : P ⊆ unitsUp M q) (hS : S ⊆ unitsUp M q) (b : Turan B)
    (ho : M * J₀ < addOrderOf t) (hq : (M:ℝ)*M*q ≤ L*J₀) (hx : |X| * q ≤ R * L) (hn : M < 2^n) :
    |∑ u ∈ P, ∑ v ∈ S, saw (path t X u v)| ≤ bill M J₀ n B L R q := by
  refine bins n hP (tophat hn hP) _ ?_
  intro P' U _ p
  rw [sum_comm]
  refine bins n hS (tophat hn hS) _ ?_
  intro S' V _ s
  rw [sum_comm]
  exact g.frame p s b ho hq hx

lemma sign_split {f w : ℕ → ℝ} (hw : ∀ i ∈ S, |w i| ≤ D) (hd : 0 ≤ D)
    (hp : ∀ E ⊆ S, |∑ i ∈ E, f i| ≤ B) :
    |∑ i ∈ S, w i * f i| ≤ D*(2*B) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ i ∈ S, D*|f i|) (sum_le_sum ?_) ?_
  · intro i hi
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hw i hi) (abs_nonneg _)
  rw [←mul_sum,two_mul]
  apply mul_le_mul_of_nonneg_left _ hd
  rw [← sum_filter_add_sum_filter_not S (fun i => 0 ≤ f i)]
  refine add_le_add (le_trans ?_ (hp _ (filter_subset (fun i => 0 ≤ f i) S)))
    (le_trans ?_ (hp _ (filter_subset (fun i => ¬0 ≤ f i) S)))
  · exact (le_of_eq (sum_congr rfl fun i hi => abs_of_nonneg (mem_filter.mp hi).2)).trans
      (le_abs_self _)
  · rw [← abs_neg (∑ i ∈ _, f i), ← sum_neg_distrib]
    exact (le_of_eq (sum_congr rfl fun i hi => abs_of_neg (not_le.mp (mem_filter.mp hi).2))).trans
      (le_abs_self _)


end
end Linnik2.Rill

end
