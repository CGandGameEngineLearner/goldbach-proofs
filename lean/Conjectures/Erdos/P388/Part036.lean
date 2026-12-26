import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Cost.Bonus
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Cost.StackBoundProof
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.PolyAction.Defs
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry
import Conjectures.Erdos.P388.Part033
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.LabelTensor
section FileLabelTensor
section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

variable {N O V R D A B I K : Type}

abbrev Probe (N O V R K : Type) := N → O → V → V → R → K

def couple [CommRing K] [Fintype O] (W : N → Matrix (O × O) (V × V) K)
    (S : N → Matrix R O K) : Probe N O V R K :=
  fun i o v w r => ∑ o', W i (o,o') (v,w) * S i r o'

abbrev Col (N D O : Type) := N × D × O
abbrev Base (A D V B : Type) := A × D × V × V × B
abbrev Leg (A D V B R : Type) := Base A D V B × R

def base {S : Type} (a l p t : S) (A D V B : Type) : Layout S (Base A D V B) :=
  (Layout.atom a A).prod ((Layout.atom l D).prod
    ((Layout.atom l V).prod ((Layout.atom p V).prod (.atom t B))))

def leg {S : Type} (a l p t : S) (A D V B R : Type) : Layout S (Leg A D V B R) :=
  (base a l p t A D V B).prod (.atom t R)

def shape (a l m p t : Plane) (I N D O A V B R : Type) :=
  Price.scene I (Col N D O) m (leg a l p t A D V B R)

lemma shape_supp {a l m p t : Plane} {s : Finset Plane}
    (ha : a ∈ s) (hl : l ∈ s) (hm : m ∈ s) (hp : p ∈ s) (ht : t ∈ s) :
    (shape a l m p t I N D O A V B R).supp ⊆ s := by
  refine Price.supp_scene _ _ hm ?_
  unfold leg base
  repeat' first
    | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
    | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
  all_goals assumption

def group [CommRing K] (mask : D → A) (out : D → B)
    (e : N → Matrix D D K) (z : Probe N O V R K) :
    Col N D O × Leg A D V B R → K
  | ((i,y,o),(a,x,v,w,b),r) =>
    if a = mask x ∧ b = out y then e i y x * z i o v w r else 0

lemma group_sub [CommRing K] (mask : D → A) (out : D → B)
    (e : N → Matrix D D K) (z z' : Probe N O V R K) :
    group mask out e (z-z') = group mask out e z - group mask out e z' := by
  funext ⟨⟨i,y,o⟩,⟨a,x,v,w,b⟩,r⟩
  simp only [group, Pi.sub_apply, mul_sub]
  split <;> simp

lemma couple_sub [CommRing K] [Fintype O] (W : N → Matrix (O × O) (V × V) K)
    (S S' : N → Matrix R O K) :
    couple W (S-S') = couple W S - couple W S' := by
  funext i o v w r
  simp [couple, mul_sub, Finset.sum_sub_distrib]

def carrier [Zero K] (mask : D → A) (out : D → B) (e : Matrix D D K) :
    StackBound.Shape A D D B Unit → K
  | ((a,x,y,b),_) => if a = mask x ∧ b = out y then e y x else 0

def reference (a l m p t : Plane) (A D B J U : Type) : ℝ :=
  StackBound.fee a l m t A D B + dist m t * log (Nat.card U) +
  Flat.width {l,m,p,t} * log (Nat.card J)

lemma carrier_lower [Field K] [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    [Fintype D] [Nonempty D] (H : PlanePrice (trivAV K)) {a l m t l' m' l₀ m₀ : Plane}
    (h : StackBound.Mirror a l m t l' m' l₀ m₀)
    {mask : D → A} {out : D → B} {e : Matrix D D K}
    (hm : StackBound.Balanced mask) (ho : StackBound.Balanced out)
    (he : StackBound.HasLeftInv e) :
    (↑(StackBound.fee a l m t A D B -
      2 * (StackBound.fee a l m t A D B - StackBound.fee a l₀ m₀ t A D B)) : WithBot ℝ) ≤
    H.val (StackBound.layout a l m t A D D B Unit) (carrier mask out e) := by
  have hc : StackBound.Copied (carrier mask out e) mask := by
    intro a x y b i
    simp only [carrier]
    split
    · exact fun _ => by tauto
    · simp
  have hb : StackBound.Block (carrier mask out e) mask out e (1 : Matrix Unit Unit K)
      (fun y _ => y) := by
    refine ⟨?_, hm, ho, rfl, he, ⟨1, ?_⟩⟩
    · rintro a x y ⟨⟩ b ⟨⟩; simp [carrier]
    · rw [one_mul]; ext ⟨⟩ ⟨⟩; simp
  simpa [StackBound.benchmark] using
    (StackBound.stackBound H a l m t _ _ hc).2 h hb

end Consecutive.Label
end
end
end FileLabelTensor

-- Runs.LabelSupply
section FileLabelSupply
section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

variable {N O V R D A B I K J U : Type}

def four {S : Type} (l m p t : S) (J : Type) : Layout S (J × J × J × J) :=
  (Layout.atom l J).prod ((Layout.atom m J).prod ((Layout.atom p J).prod (.atom t J)))

def diag4 (j : J) : J × J × J × J := (j,j,j,j)

def ghz (K J : Type) [AddCommMonoid K] [One K] [Fintype J] : J × J × J × J → K :=
  ∑ j, fun x => if x = diag4 j then 1 else 0

variable [Field K]

lemma four_support (l m p t : Plane) :
    (four l m p t J).supp ⊆ ({l,m,p,t} : Finset Plane) := by
  unfold four
  repeat' first
    | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
    | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
  all_goals simp

lemma cost_ghz (H : PlanePrice (trivAV K)) (l m p t : Plane)
    (J : Type) [Fintype J] [Nonempty J] :
    H.val (four l m p t J) (ghz K J) =
      ↑(Flat.width {l,m,p,t} * log (Nat.card J)) := by
  unfold ghz
  rw [H.val_label_soft (s := {l,m,p,t}) (by simp) (four_support ..),
      soft_const, zero_add, Nat.card_eq_fintype_card]
  intro a ha i j hij
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with e | e | e | e
  · exact hij.1 e
  · exact hij.2.1 e
  · exact hij.2.2.1 e
  · exact hij.2.2.2 e

lemma sum_ghz [Fintype J] (g : J × J × J × J → K) :
    ∑ x, ghz K J x * g x = ∑ j, g (diag4 j) := by
  simp only [ghz, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

structure Supply (J U V R K : Type) where
  left : J → V → K
  right : J → V → K
  rows : J → U → R → K

def Supply.eval [Fintype J] [Fintype U] (W : Supply J U V R K) (c : J → U → K)
    (v w : V) (r : R) : K :=
  ∑ j, ∑ u, c j u * W.left j v * W.right j w * W.rows j u r

def Supply.spans [Fintype J] [Fintype U] (W : Supply J U V R K) (z : Probe N O V R K) :=
  ∀ i o, ∃ c, ∀ v w r, z i o v w r = W.eval c v w r

variable [Fintype J] [Nonempty J] [Fintype U] [Nonempty U]
  [Finite A] [Nonempty A] [Finite D] [Nonempty D] [Finite B] [Nonempty B]
  [Finite I] [Finite N] [Finite O] [Finite V] [Finite R]

lemma upper_net (H : PlanePrice (trivAV K)) (a l m p t : Plane)
    (W : Supply J U V R K) (mask : D → A)
    (z : Price.Space I (Col N D O) (Leg A D V B R) → K)
    (c : Price.Tag I → Col N D O → D → B → J → U → K)
    (hz : ∀ i q a' x v w b r, z (i,q,(a',x,v,w,b),r) =
        if a' = mask x then W.eval (c i q x b) v w r else 0) :
    H.val (shape a l m p t I N D O A V B R) z ≤
      ↑(reference a l m p t A D B J U) := by
  let T₀ := Price.Tag I × Col N D O × J
  let h : StackBound.Shape A D T₀ B U → K :=
    fun ((a',x,(i,q,j),b),u) => if a' = mask x then c i q x b j u else 0
  have hc : StackBound.Copied h mask := by
    rintro a' x ⟨i,q,j⟩ b u
    simp [h]; tauto
  have up := (StackBound.stackBound H a l m t _ _ hc).1
  rw [reference, WithBot.coe_add, ← cost_ghz H]
  refine le_trans ?_ (add_le_add_left up _)
  rw [← H.val_tmul]
  refine H.val_le_of_pull_contract ((four l m p t J).prod (.atom t U))
    (fun ((i,q,(a',x,_,_,b),_),j,u) => (((a',x,(i,q,j.2.1),b),u),j))
    (fun ((_,_,(_,_,v,w,_),r),j,u) =>
       W.left j.1 v * W.right j.2.2.1 w * W.rows j.2.2.2 u r)
    ?_ ?_ (fun _ => trivAV_le_one _) ?_
  · rintro s y y' ⟨⟨hi,hq,⟨ha,hx,-,-,hb⟩,_⟩,hj,hu⟩
    exact ⟨⟨⟨ha,hx,fun e => Prod.ext (hi e) (Prod.ext (hq e) (hj.2.1 e)),hb⟩,hu⟩,hj⟩
  · refine Layout.Pure.mul (Layout.Pure.mul
      (Layout.At.pure (s := l) ?_) (Layout.At.pure (s := p) ?_))
      (Layout.At.pure (s := t) ?_)
    · intro y y' e
      exact congrArg₂ W.left (e.2.1.1 rfl) (e.1.2.2.1.2.2.1 rfl)
    · intro y y' e
      exact congrArg₂ W.right (e.2.1.2.2.1 rfl) (e.1.2.2.1.2.2.2.1 rfl)
    · intro y y' e
      exact congrArg₂ (fun g : R → K => g)
        (congrArg₂ W.rows (e.2.1.2.2.2 rfl) (e.2.2 rfl)) (e.1.2.2.2 rfl)
  · rintro ⟨i,q,⟨a',x,v,w,b⟩,r⟩
    rw [hz, Fintype.sum_prod_type]
    by_cases hax : a' = mask x
    · simp only [tmul_apply, h, hax, ite_true, Supply.eval]
      rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (_ × _ × _ × _)))]
      apply Finset.sum_congr rfl
      intro u _
      refine Eq.trans ?_ ((sum_ghz (fun j => c i q x b j.2.1 u *
        (W.left j.1 v * W.right j.2.2.1 w * W.rows j.2.2.2 u r))).symm.trans ?_)
      · simp [diag4, mul_assoc]
      · apply Finset.sum_congr rfl; intros; ring
    · simp [tmul_apply, h, hax]

omit [Nonempty J] [Nonempty U] [Finite V] [Finite R] in
lemma Supply.eval_scale (W : Supply J U V R K) (d : K) (c : J → U → K)
    (v w : V) (r : R) :
    W.eval (fun j u => d * c j u) v w r = d * W.eval c v w r := by
  simp [Supply.eval, Finset.mul_sum, mul_assoc]

omit [Nonempty J] [Nonempty U] [Finite N] [Finite O] [Finite V] [Finite R] in
lemma Supply.zero (W : Supply J U V R K) : W.spans (0 : Probe N O V R K) :=
  fun _ _ => ⟨0, fun _ _ _ => by simp [Supply.eval]⟩

lemma upper_family (H : PlanePrice (trivAV K)) (a l m p t : Plane)
    (W : Supply J U V R K) (mask : D → A) (out : D → B)
    (e : Price.Tag I → N → Matrix D D K) (z : Price.Tag I → Probe N O V R K)
    (hz : ∀ i, W.spans (z i)) :
    H.val (shape a l m p t I N D O A V B R)
      (fun x => group mask out (e x.1) (z x.1) x.2) ≤
      ↑(reference a l m p t A D B J U) := by
  unfold Supply.spans at hz
  choose c hc using hz
  apply upper_net H a l m p t W mask _
    (fun i (n,y,o) x b j u => (if b = out y then e i n y x else 0) * c i n o j u)
  rintro i ⟨n,y,o⟩ a' x v w b r
  simp only [group, W.eval_scale, hc]
  by_cases ha : a' = mask x <;> by_cases hb : b = out y <;> simp [ha,hb]

lemma upper_stack [DecidableEq I] (H : PlanePrice (trivAV K)) (a l m p t : Plane)
    (W : Supply J U V R K) (mask : D → A) (out : D → B)
    (e : I → N → Matrix D D K) (z : I → Probe N O V R K)
    (e₀ : N → Matrix D D K) (z₀ : Probe N O V R K)
    (S : Finset I) (hz : ∀ i ∈ S, W.spans (z i)) (hz₀ : W.spans z₀) :
    H.val (shape a l m p t I N D O A V B R)
      (Price.stack (fun i => group mask out (e i) (z i)) S (group mask out e₀ z₀)) ≤
      ↑(reference a l m p t A D B J U) := by
  let E : Price.Tag I → N → Matrix D D K
    | some (some i) => e i
    | _ => e₀
  let Z : Price.Tag I → Probe N O V R K
    | some (some i) => if i ∈ S then z i else 0
    | some none => z₀
    | none => 0
  have hZ : ∀ i, W.spans (Z i) := by
    rintro (_ | (_ | i))
    · exact W.zero
    · exact hz₀
    · simp only [Z]; split
      · exact hz i ‹_›
      · exact W.zero
  refine le_trans (le_of_eq (congrArg (H.val _) ?_))
    (upper_family H a l m p t W mask out E Z hZ)
  funext x
  rcases x with ⟨_ | (_ | i),⟨n,y,o⟩,⟨a',d,v,w,b⟩,r⟩
  · simp [Price.stack, E, Z, group]
  · rfl
  · by_cases hi : i ∈ S <;> simp [Price.stack, E, Z, group, hi]
end Consecutive.Label
end
end
end FileLabelSupply

-- Runs.LabelRead
section FileLabelRead
section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

variable {N O V R D A B I K J U : Type} [Field K]

structure Reader (N J U O V R K : Type) where
  evalL : N × J → V → K
  evalP : N × J → V → K
  evalT : N × J → U → R → K
  evalM : N → J → U → O → K

def Reader.good [Fintype O] [Fintype V] [Fintype R]
    (S : Reader N J U O V R K) (z : Probe N O V R K) :=
  ∀ n j u i k h u',
    (∑ o, ∑ v, ∑ w, ∑ r, z n o v w r *
      (S.evalM n j u o * S.evalL i v * S.evalP k w * S.evalT h u' r)) =
    if (i,(n,j),k,h) = diag4 (n,j) ∧ u = u' then 1 else 0

abbrev Decoded (N J A D B U : Type) :=
  ((N × J) × (N × J) × (N × J) × (N × J)) ×
      StackBound.Shape A D D B Unit × (U × U)

def readLayout (a l m p t : Plane) (N J A D B U : Type) :
    Layout Plane (Decoded N J A D B U) :=
  (four l m p t (N × J)).prod
    ((StackBound.layout a l m t A D D B Unit).prod (Layout.wire m t U))

def part (mask : D → A) (out : D → B) (e : N → Matrix D D K)
    (U : Type) (j : N × J) : Decoded N J A D B U → K :=
  tmul (fun y => if y = diag4 j then 1 else 0)
    (tmul (carrier mask out (e j.1)) (wire U K))

lemma read_supp (a l m p t : Plane) :
    (readLayout a l m p t N J A D B U).supp ⊆ ({a,l,m,p,t} : Finset Plane) := by
  unfold readLayout four StackBound.layout Layout.wire
  repeat' first
    | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
    | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
  all_goals simp

lemma read_blocks (a l m p t : Plane) (mask : D → A) (out : D → B) (e : N → Matrix D D K) :
    IsBlock {l,m,p,t} (readLayout a l m p t N J A D B U) (part mask out e U) := by
  intro s hs i j x y h hx hy
  have hx' : x.1 = diag4 i := by
    by_contra h'
    exact hx (by simp [part,h'])
  have hy' : y.1 = diag4 j := by
    by_contra h'
    exact hy (by simp [part,h'])
  have h' := h.1
  rw [hx',hy'] at h'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with h₀|h₀|h₀|h₀
  · exact h'.1 h₀
  · exact h'.2.1 h₀
  · exact h'.2.2.1 h₀
  · exact h'.2.2.2 h₀

variable [Fintype N] [Fintype J]

lemma read_value (mask : D → A) (out : D → B) (e : N → Matrix D D K)
    (n : N) (j : J) (i k h : N × J) (u u' : U)
    (w : StackBound.Shape A D D B Unit) :
    (∑ q, part mask out e U q) ((i,(n,j),k,h),w,u,u') =
      carrier mask out (e n) w *
      (if (i,(n,j),k,h) = diag4 (n,j) ∧ u = u' then 1 else 0) := by
  rw [Finset.sum_apply, Finset.sum_eq_single (n,j)]
  · unfold part
    simp only [tmul_apply, wire]
    by_cases h₁ : (i,(n,j),k,h) = diag4 (n,j) <;> by_cases h₂ : u = u' <;> simp [h₁,h₂]
  · intro q _ hq
    have h' : (i,(n,j),k,h) ≠ diag4 q := fun he =>
      hq (congrArg (fun u => u.2.1) he).symm
    simp [part,h']
  · simp

variable [Finite A] [Finite B] [Fintype D] [Fintype O] [Fintype R]
  [Fintype V] [Finite U] [Finite I]

lemma read_price (H : PlanePrice (trivAV K)) (a l m p t : Plane)
    {S : Reader N J U O V R K} {z : Probe N O V R K} (hs : S.good z)
    (mask : D → A) (out : D → B) (e : N → Matrix D D K)
    (Y : Price.Space I (Col N D O) (Leg A D V B R) → K)
    (tag : Price.Tag I) (hY : ∀ x, Y (tag,x) = group mask out e z x) :
    H.val (readLayout a l m p t N J A D B U)
      (∑ q, part mask out e U q) ≤ H.val (shape a l m p t I N D O A V B R) Y := by
  let aux := (Layout.atom m O).prod ((Layout.atom l V).prod
    ((Layout.atom p V).prod (.atom t R)))
  refine H.val_le_of_pull_contract aux
    (fun (((_,(n,_),_,_),((a',x,y,b),_),_),o,v,w,r) => (tag,(n,y,o),(a',x,v,w,b),r))
    (fun (((i,(n,j),k,h),_,u,u'),o,v,w,r) =>
      S.evalM n j u o * S.evalL i v * S.evalP k w * S.evalT h u' r)
    ?_ ?_ (fun _ => trivAV_le_one _) ?_
  · rintro s x y ⟨⟨⟨-,hn,-,-⟩,⟨⟨ha,hx,hy,hb⟩,-⟩,-⟩,ho,hv,hw,hr⟩
    exact ⟨fun _ => rfl, fun h => congrArg₂ (fun (i : N × J) (z : D × O) =>
       (i.1,z)) (hn h) (congrArg₂ Prod.mk (hy h) (ho h)), ⟨ha,hx,hv,hw,hb⟩,hr⟩
  · refine Layout.Pure.mul (Layout.Pure.mul (Layout.Pure.mul
      (Layout.At.pure (s := m) ?_) (Layout.At.pure (s := l) ?_))
      (Layout.At.pure (s := p) ?_)) (Layout.At.pure (s := t) ?_)
    · intro x y e
      exact congrArg₂ (fun (i : N × J) (u : U × O) => S.evalM i.1 i.2 u.1 u.2)
        (e.1.1.2.1 rfl) (congrArg₂ Prod.mk (e.1.2.2.1 rfl) (e.2.1 rfl))
    · intro x y e
      exact congrArg₂ S.evalL (e.1.1.1 rfl) (e.2.2.1 rfl)
    · intro x y e
      exact congrArg₂ S.evalP (e.1.1.2.2.1 rfl) (e.2.2.2.1 rfl)
    · intro x y e
      exact congrArg₂ (fun (h : N × J) (u : U × R) => S.evalT h u.1 u.2) (e.1.1.2.2.2 rfl)
        (congrArg₂ Prod.mk (e.1.2.2.2 rfl) (e.2.2.2.2 rfl))
  · rintro ⟨⟨i,⟨n,j⟩,k,h⟩,⟨⟨a',x,y,b⟩,_⟩,u,u'⟩
    rw [read_value, ← hs n j u i k h u']
    simp only [Fintype.sum_prod_type, hY, group, carrier]
    split
    · simp only [Finset.mul_sum, mul_assoc]
    · simp

variable [Nonempty J] [Nonempty N] [Nonempty U]

lemma lower_read (H : PlanePrice (trivAV K)) {a l m p t : Plane}
    (bonus : Bonus {a,l,m,p,t} {l,m,p,t})
    {S : Reader N J U O V R K} {z : Probe N O V R K} (hs : S.good z)
    (mask : D → A) (out : D → B) (e : N → Matrix D D K)
    (Y : Price.Space I (Col N D O) (Leg A D V B R) → K)
    (tag : Price.Tag I) (hY : ∀ x, Y (tag,x) = group mask out e z x)
    {loss : ℝ}
    (bound : ∀ i, ↑(StackBound.fee a l m t A D B - loss) ≤
      H.val (StackBound.layout a l m t A D D B Unit) (carrier mask out (e i))) :
    (↑(reference a l m p t A D B (N × J) U - loss) : WithBot ℝ) ≤
      H.val (shape a l m p t I N D O A V B R) Y := by
  refine le_trans ?_ (read_price H a l m p t hs mask out e Y tag hY)
  rw [reference, add_sub_right_comm, add_sub_right_comm
    (StackBound.fee ..), Nat.card_eq_fintype_card (α := N × J)]
  refine bonus H (read_supp ..) (read_blocks a l m p t mask out e) ?_
  intro i
  unfold readLayout part
  rw [H.val_tmul, H.val_delta, zero_add, H.val_tmul, H.val_wire,
      Flat.Cap.width_pair, WithBot.coe_add]
  exact add_le_add (bound i.1) le_rfl

lemma lower_selected [Nonempty A] [Nonempty B] [Nonempty D]
    (H : PlanePrice (trivAV K)) {a l m p t l' m' l₀ m₀ : Plane}
    (bonus : Bonus {a,l,m,p,t} {l,m,p,t})
    (mirror : StackBound.Mirror a l m t l' m' l₀ m₀)
    {S : Reader N J U O V R K} {z : Probe N O V R K} (hs : S.good z)
    (mask : D → A) (out : D → B) (e : N → Matrix D D K)
    (hm : StackBound.Balanced mask) (ho : StackBound.Balanced out)
    (he : ∀ i, StackBound.HasLeftInv (e i))
    (Y : Price.Space I (Col N D O) (Leg A D V B R) → K)
    (tag : Price.Tag I) (hY : ∀ x, Y (tag,x) = group mask out e z x) :
    (↑(reference a l m p t A D B (N × J) U -
      2 * (StackBound.fee a l m t A D B - StackBound.fee a l₀ m₀ t A D B)) : WithBot ℝ) ≤
      H.val (shape a l m p t I N D O A V B R) Y :=
  lower_read H bonus hs mask out e Y tag hY
    (fun i => carrier_lower H mirror hm ho (he i))

end Consecutive.Label
end
end
end FileLabelRead

-- Runs.LabelVandermonde
section FileLabelVandermonde
section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

variable {K σ : Type} [Field K] {q : ℕ}

def dual (c : Fin q → K) : Matrix (Fin q) (Fin q) K :=
  (Matrix.vandermonde c)⁻¹

lemma dual_left {c : Fin q → K} (hc : Function.Injective c) (i j : Fin q) :
    ∑ k, dual c i k * (c k) ^ j.val = if i = j then 1 else 0 := by
  have hu : IsUnit (Matrix.vandermonde c).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hc)
  rw [← Matrix.one_apply, ← Matrix.nonsing_inv_mul _ hu]
  rfl

lemma dual_right {c : Fin q → K} (hc : Function.Injective c) (i j : Fin q) :
    ∑ k, c i ^ k.val * dual c k j = if i = j then 1 else 0 := by
  have hu : IsUnit (Matrix.vandermonde c).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hc)
  rw [← Matrix.one_apply, ← Matrix.mul_nonsing_inv _ hu]
  rfl

def interpolant (c : Fin q → K) (z : Fin q → MvPolynomial σ K) (k : Fin q) :=
  ∑ i, z i * C (dual c i k)

lemma interpolate {c : Fin q → K} (hc : Function.Injective c)
    (z : Fin q → MvPolynomial σ K) (j : Fin q) :
    ∑ k, interpolant c z k * C (c k ^ j.val) = z j := by
  simp only [interpolant, Finset.sum_mul, mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ← map_sum, dual_left hc, apply_ite, map_one, map_zero,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

abbrev Box (a b : ℕ) := Fin a × Fin b

variable {a b : ℕ}

def encode (w : ℕ) (i : Box a b) : ℕ := i.1.val + w * i.2.val

def grid {K : Type} [CommSemiring K] (X Y : MvPolynomial σ K) (i : Box a b) :=
  X ^ i.1.val * Y ^ i.2.val

structure Triple {J V : Type} (w : V → MvPolynomial σ K) (d : J → V → K)
    (h : J → MvPolynomial σ K) [Fintype J] : Prop where
  expansion : ∀ v v' v'', w v * w v' * w v'' =
    ∑ j, h j * C (d j v * d j v' * d j v'')

lemma box_triple (X Y : MvPolynomial σ K)
    {c : Fin (3*a*(3*b)) → K} (hc : Function.Injective c) :
    Triple (grid (a := a) (b := b) X Y)
      (fun j i => c j ^ encode (3*a) i)
      (interpolant c (fun i => X ^ (i.val % (3*a)) * Y ^ (i.val / (3*a)))) := by
  constructor
  intro i k m
  let u := i.1.val + k.1.val + m.1.val
  let v := i.2.val + k.2.val + m.2.val
  have hu : u < 3*a := by unfold u; omega
  have hv : v < 3*b := by unfold v; omega
  have ha : 0 < 3*a := by omega
  have hw : u + 3*a*v < 3*a*(3*b) := calc
    _ < 3*a*(v+1) := by rw [Nat.mul_succ]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ hv
  let l : Fin (3*a*(3*b)) := ⟨_,hw⟩
  have henc : encode (3*a) i + encode (3*a) k + encode (3*a) m = l.val := by
    change _ = u + 3*a*v
    unfold encode u v
    ring
  simp only [← pow_add, henc]
  rw [interpolate hc]
  change _ = _ ^ ((u + 3*a*v) % (3*a)) * _ ^ ((u + 3*a*v) / (3*a))
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu, Nat.add_mul_div_left _ _ ha,
    Nat.div_eq_of_lt hu, zero_add]
  unfold grid u v
  simp only [pow_add]
  ring

end Consecutive.Label
end
end
end FileLabelVandermonde

-- Runs.LabelExpansion
section FileLabelExpansion
section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

variable {K σ V N J V' U R : Type} [Field K] [Fintype J]
  {w : V → MvPolynomial σ K} {d : J → V → K}
  {h : J → MvPolynomial σ K}

def extend [Fintype V] (e : V' → V → K) (w : V → MvPolynomial σ K) : V' → MvPolynomial σ K :=
  fun i => ∑ k, C (e i k) * w k

def evalExt [Fintype V] (e : V' → V → K) (d : J → V → K) : J → V' → K :=
  fun j i => ∑ k, e i k * d j k

theorem Triple.extend_basis [Fintype V] (hT : Triple w d h) (e : V' → V → K) :
    Triple (extend e w) (evalExt e d) h := by
  constructor
  intro v q r
  unfold extend evalExt
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
  have hx (a b c : K) (u v z : MvPolynomial σ K) :
      C a * u * (C b * v) * (C c * z) = C (a*b*c) * (u * v * z) := by
    rw [map_mul,map_mul]; ring
  simp only [hx, hT.expansion, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_mul]
  ring

def jetProbe {K : Type} [CommSemiring K] (k : ℕ) (x : N → σ → K) (w : V → MvPolynomial σ K)
    (r : N → R → MvPolynomial σ K) : Probe N (Mon σ k) V R K :=
  fun n o v v' i => coeff o.val (translate (x n) (w v * w v' * r n i))

def Represent [Fintype U] [Fintype V] (w : V → MvPolynomial σ K)
    (b : U → R → V → K) (r : N → R → MvPolynomial σ K) :=
  ∀ n, ∃ A : U → MvPolynomial σ K, ∀ i, r n i = ∑ u, A u * extend (b u) w i

def supply [Fintype V] (d : J → V → K) (b : U → R → V → K) : Supply J U V R K where
  left := d
  right := d
  rows := fun j u => evalExt (b u) d j

theorem Triple.expand_row [Fintype V] (hT : Triple w d h) (b : R → V → K)
    (v q : V) (i : R) :
    w v * w q * extend b w i =
    ∑ j, h j * C (d j v * d j q * evalExt b d j i) := by
  unfold extend evalExt
  simp only [Finset.mul_sum, map_sum]
  conv_lhs =>
    arg 2; ext k
    rw [mul_left_comm, hT.expansion, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simp only [map_mul]
  ring

theorem Triple.span [Fintype V] [Fintype U] (hT : Triple w d h)
    {b : U → R → V → K} {r : N → R → MvPolynomial σ K}
    (hr : Represent w b r) (k : ℕ) (x : N → σ → K) :
    (supply d b).spans (jetProbe k x w r) := by
  intro n o
  obtain ⟨A, hA⟩ := hr n
  refine ⟨fun j u => coeff o.val (translate (x n) (A u * h j)), ?_⟩
  intro v v' i
  unfold jetProbe
  rw [hA, Finset.mul_sum]
  have hx (u : U) : w v * w v' * (A u * extend (b u) w i) =
      ∑ j, A u * (h j * C (d j v * d j v' * evalExt (b u) d j i)) := by
    rw [mul_left_comm, hT.expand_row, Finset.mul_sum]
  simp only [hx]
  simp only [map_sum, coeff_sum_apply, Supply.eval, supply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro u _
  rw [← mul_assoc, map_mul, translate_C, mul_comm _ (C _), coeff_C_mul_apply]
  ring

end Consecutive.Label
end
end
end FileLabelExpansion

-- Runs.LabelJet
section FileLabelJet
section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

variable {K σ V N O R U : Type} [Field K] {k : ℕ}

def Agree (k : ℕ) (P Q : MvPolynomial σ K) :=
  ∀ o : Mon σ k, coeff o.val P = coeff o.val Q

lemma Agree.refl (P : MvPolynomial σ K) : Agree k P P := fun _ => rfl

lemma Agree.trans {P Q R : MvPolynomial σ K} (h : Agree k P Q) (g : Agree k Q R) :
    Agree k P R := fun i => (h i).trans (g i)

lemma Agree.mul {A B C D : MvPolynomial σ K} (h : Agree k A B) (g : Agree k C D) :
    Agree k (A * C) (B * D) := by
  intro i
  rw [coeff_mul_apply, coeff_mul_apply]
  apply Finset.sum_congr rfl
  rintro ⟨m,n⟩ hmn
  have he : m+n = i.val := Finset.mem_antidiagonal.mp hmn
  have hd := i.le
  rw [← he, map_add] at hd
  exact congrArg₂ (· * ·) (h ⟨m,(Nat.le_add_right ..).trans hd⟩)
    (g ⟨n,(Nat.le_add_left ..).trans hd⟩)

lemma Agree.sum [Fintype V] {P Q : V → MvPolynomial σ K}
    (h : ∀ i, Agree k (P i) (Q i)) : Agree k (∑ i, P i) (∑ i, Q i) := by
  intro o
  rw [coeff_sum_apply,coeff_sum_apply]
  exact Finset.sum_congr rfl fun i _ => h i o

def lin [Fintype V] (c : V → K) (P : V → MvPolynomial σ K) :=
  ∑ v, C (c v) * P v

lemma Agree.lin [Fintype V] {P Q : V → MvPolynomial σ K}
    (h : ∀ i, Agree k (P i) (Q i)) (c : V → K) :
    Agree k (lin c P) (lin c Q) :=
  Agree.sum (fun i => (Agree.refl _).mul (h i))

lemma translate_lin [Fintype V] (x : σ → K) (c : V → K) (P : V → MvPolynomial σ K) :
    translate x (lin c P) = lin c (fun i => translate x (P i)) := by
  simp [lin]

lemma lin_lin [Fintype V] [Fintype O] (c : V → K) (d : V → O → K)
    (P : O → MvPolynomial σ K) :
    lin (fun i => ∑ v, c v * d v i) P = lin c (fun v => lin (d v) P) := by
  simp only [lin, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [map_mul,mul_assoc]

section
variable [Finite σ]

def score (m : Mon σ k → K) (P : MvPolynomial σ K) :=
  ∑ o, coeff o.val P * m o

lemma Agree.score {P Q : MvPolynomial σ K} (h : Agree k P Q) (m : Mon σ k → K) :
    score m P = score m Q := by
  unfold Consecutive.Label.score
  exact Finset.sum_congr rfl (fun o _ => congrArg (· * m o) (h o))

lemma score_monomial (m : Mon σ k → K) (a : σ →₀ ℕ) (h : a.degree ≤ k) :
    score m (monomial a 1) = m ⟨a,h⟩ := by
  unfold score
  rw [Finset.sum_eq_single ⟨a,h⟩]
  · simp
  · intro i _ hi
    rw [coeff_monomial_apply, ite_eq_right, zero_mul]
    exact fun he => hi (Mon.ext he.symm)
  · simp

lemma score_lin [Fintype V] [Fintype R] (m : Mon σ k → K) (w : V → MvPolynomial σ K)
    (r : R → MvPolynomial σ K) (f g : V → K) (h : R → K) :
    ∑ o, ∑ v, ∑ w', ∑ i, coeff (o : Mon σ k).val (w v * w w' * r i) *
      (m o * f v * g w' * h i) =
    score m (lin f w * lin g w * lin h r) := by
  have hx (a b c : K) (u v z : MvPolynomial σ K) :
      C a * u * (C b * v) * (C c * z) = C (a*b*c) * (u * v * z) := by
    rw [map_mul,map_mul]; ring
  conv_rhs =>
    unfold score lin
    simp only [Finset.mul_sum, Finset.sum_mul, hx, coeff_sum_apply, coeff_C_mul_apply]
  apply Finset.sum_congr rfl
  intro o _
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext v; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro w' _
  apply Finset.sum_congr rfl
  intro v _
  ring

lemma score_triple [Fintype V] (m : Mon σ k → K)
    (P Q R : V → MvPolynomial σ K) (f g h : V → K) :
    score m (lin f P * lin g Q * lin h R) =
      ∑ i, ∑ j, ∑ l, score m (P i * Q j * R l) * (f i * g j * h l) := by
  have hx (a b c : K) (u v z : MvPolynomial σ K) :
      C a * u * (C b * v) * (C c * z) = C (a*b*c) * (u * v * z) := by
    rw [map_mul,map_mul]; ring
  conv_lhs =>
    unfold score lin
    simp only [Finset.sum_mul, hx, coeff_sum_apply, coeff_C_mul_apply, Finset.mul_sum]
  conv_rhs => simp only [score, Finset.sum_mul]
  conv_rhs =>
    arg 2; ext i; arg 2; ext j
    rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; ext i; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  ring

end

end Consecutive.Label
end
end
end FileLabelJet

-- Runs.LabelBasis
section FileLabelBasis
section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

variable {K σ V N R U : Type} [Field K] {q k : ℕ}

def atom (K : Type) [CommSemiring K] (i : σ →₀ ℕ) (n n' : N) : MvPolynomial σ K :=
  if n = n' then monomial i 1 else 0

def Select [Fintype V] (k : ℕ) (x : N → σ → K) (w : N → V → MvPolynomial σ K)
    (B : U → σ →₀ ℕ) :=
  ∀ n i, ∃ f : V → K, ∀ n',
    Agree k (translate (x n') (lin f (w n'))) (atom K (B i) n n')

structure Scheme (σ U : Type) (q k : ℕ) where
  pow : Fin q → σ →₀ ℕ
  rem : U → σ →₀ ℕ
  index : (σ →₀ ℕ) → ℕ
  tail : (σ →₀ ℕ) → U → Prop
  small : ∀ i j l u, (pow i + pow j + (pow l + rem u)).degree ≤ k
  count : ∀ i j l u, index (pow i + pow j + (pow l + rem u)) = i.val+j.val+l.val
  exact : ∀ i j l u v, tail (pow i + pow j + (pow l + rem u)) v ↔ v = u

namespace Scheme

variable (s : Scheme σ U q k)

def target (c : Fin q → K) (j : Fin q) (u : U) (o : Mon σ k) :=
  if s.tail o.val u then c j ^ s.index o.val else 0

def first (i : Fin q) := s.pow i

def last (i : Fin q × U) := s.pow i.1 + s.rem i.2

def weights (c : Fin q → K) (z : Fin q) (i : Fin q) : K := dual c i z

def read (c : Fin q → K) (L : N → Fin q → V → K) (T : N → Fin q × U → R → K) :
    Reader N (Fin q) U (Mon σ k) V R K where
  evalL := fun (n,j) v => ∑ i, weights c j i * L n i v
  evalP := fun (n,j) v => ∑ i, weights c j i * L n i v
  evalM := fun _ => s.target c
  evalT := fun (n,j) u r => ∑ i, weights c j i * T n (i,u) r

variable [Finite σ]

lemma score_atoms (c : Fin q → K) (j : Fin q) (u u' : U)
    (n₁ n₂ n₃ n : N) (i i' i'' : Fin q) :
    score (s.target c j u)
      (atom K (s.first i) n₁ n * atom K (s.first i') n₂ n *
        atom K (s.last (i'',u')) n₃ n) =
    if n₁ = n ∧ n₂ = n ∧ n₃ = n ∧ u = u'
      then c j ^ i.val * c j ^ i'.val * c j ^ i''.val else 0 := by
  by_cases hv : n₁ = n ∧ n₂ = n ∧ n₃ = n
  · rcases hv with ⟨rfl,rfl,rfl⟩
    simp only [atom,ite_true,first,last,monomial_mul_monomial,one_mul,score_monomial _ _ (s.small ..),
      target,s.count,s.exact, true_and,pow_add]
  · by_cases h₁ : n₁ = n <;> by_cases h₂ : n₂ = n <;> by_cases h₃ : n₃ = n <;>
      simp_all [atom,score]

lemma score_weights {c : Fin q → K} (hc : Function.Injective c) (j : Fin q) (u u' : U)
    (i h z : N × Fin q) (n : N) :
    score (s.target c j u)
      (lin (weights c i.2) (fun a => atom K (s.first a) i.1 n) *
        lin (weights c h.2) (fun a => atom K (s.first a) h.1 n) *
        lin (weights c z.2) (fun a => atom K (s.last (a,u')) z.1 n)) =
    if (i,(n,j),h,z) = diag4 (n,j) ∧ u = u' then 1 else 0 := by
  rw [score_triple]
  simp only [s.score_atoms, weights]
  by_cases e : i.1 = n ∧ h.1 = n ∧ z.1 = n ∧ u = u'
  · simp only [e,true_and,ite_true]
    have id : (∑ a, ∑ b, ∑ d, (c j ^ a.val * c j ^ b.val * c j ^ d.val) *
        (dual c a i.2 * dual c b h.2 * dual c d z.2)) =
        (∑ a, c j ^ a.val * dual c a i.2) * (∑ b, c j ^ b.val * dual c b h.2) *
          (∑ d, c j ^ d.val * dual c d z.2) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      conv_lhs => arg 2; ext w; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro d _
      ring
    rw [id, dual_right hc, dual_right hc, dual_right hc]
    rcases i with ⟨i,x⟩
    rcases h with ⟨h,y⟩
    rcases z with ⟨z,v⟩
    simp only at e
    rcases e with ⟨rfl,rfl,rfl,rfl⟩
    simp [diag4,mul_ite,ite_and,eq_comm]
    split_ifs <;> simp_all
  · have hne : ¬ ((i,(n,j),h,z) = diag4 (n,j) ∧ u = u') := by
      rintro ⟨h',hu⟩
      simp [diag4] at h'
      obtain ⟨rfl,rfl,rfl⟩ := h'
      exact e ⟨rfl,rfl,rfl,hu⟩
    simp [e,hne]

theorem reader_exists [Fintype V] [Fintype R] {c : Fin q → K}
    (hc : Function.Injective c) {x : N → σ → K}
    {w : V → MvPolynomial σ K} {r : N → R → MvPolynomial σ K}
    (hw : Select k x (fun _ => w) s.first)
    (hr : Select k x r s.last) :
    ∃ S : Reader N (Fin q) U (Mon σ k) V R K, S.good (jetProbe k x w r) := by
  unfold Select at hw hr
  choose L hL using hw
  choose T hT using hr
  refine ⟨s.read c L T, ?_⟩
  intro n j u i h z u'
  simp only [read, jetProbe, map_mul]
  rw [score_lin]
  simp only [lin_lin, ← translate_lin]
  have h1 := Agree.lin (fun a => hL i.1 a n) (weights c i.2)
  have h2 := Agree.lin (fun a => hL h.1 a n) (weights c h.2)
  have h3 := Agree.lin (fun a => hT z.1 (a,u') n) (weights c z.2)
  simp only [← translate_lin] at h1 h2 h3
  rw [((h1.mul h2).mul h3).score, s.score_weights hc]
  split <;> simp_all only

end Scheme
end Consecutive.Label
end
end
end FileLabelBasis

-- Runs.LabelRows
section FileLabelRows
section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

variable {K σ V N J V' U R τ Z : Type} [Field K]

abbrev Fibres (τ Z : Type) (a b l : ℕ) := τ × Fin a × Fin b × (Z → Fin l)

def rowIndex {a b l m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (u : τ) (i j : ℕ) (hi : i < a*m) (hj : j < b*n) (z : Z → Fin l) :
    Fibres τ Z a b l × Box m n :=
  ((u,⟨i/m,(Nat.div_lt_iff_lt_mul hm).mpr hi⟩,
    ⟨j/n,(Nat.div_lt_iff_lt_mul hn).mpr hj⟩,z),
    ⟨i % m,Nat.mod_lt _ hm⟩, ⟨j % n,Nat.mod_lt _ hn⟩)

def unitRows (idx : R → U × V) (u : U) (r : R) (v : V) : K :=
  if idx r = (u,v) then 1 else 0

lemma unit_repr [Fintype U] [Fintype V] (w : V → MvPolynomial σ K)
    (idx : R → U × V) (r : N → R → MvPolynomial σ K)
    (hr : ∀ n, ∃ A : U → MvPolynomial σ K, ∀ t, r n t = A (idx t).1 * w (idx t).2) :
    Represent w (unitRows idx) r := by
  intro n
  obtain ⟨A,hA⟩ := hr n
  refine ⟨A, fun t => ?_⟩
  rw [hA]
  unfold extend unitRows
  generalize idx t = p
  rcases p with ⟨a,b⟩
  rw [Finset.sum_eq_single a]
  · simp [apply_ite]
  · intro u _ hu; simp [Ne.symm hu]
  · simp

variable {a b l m n : ℕ}

theorem row_repr [Fintype τ] [Fintype Z] (hm : 0 < m) (hn : 0 < n)
    (X Y : MvPolynomial σ K) (z : Z → MvPolynomial σ K)
    (t : R → τ) (i j : R → ℕ) (hi : ∀ r, i r < a*m) (hj : ∀ r, j r < b*n)
    (z' : R → Z → Fin l)
    (h : N → τ → MvPolynomial σ K) :
    Represent (grid X Y)
      (unitRows (fun r => rowIndex hm hn (t r) (i r) (j r) (hi r) (hj r) (z' r)))
      (fun f r => h f (t r) * (X ^ i r * Y ^ j r * ∏ s, z s ^ (z' r s).val)) := by
  apply unit_repr
  intro f
  refine ⟨fun (q,i',j',u) => h f q *
    (X ^ (m*i'.val) * Y ^ (n*j'.val) * ∏ s, z s ^ (u s).val), ?_⟩
  intro r
  simp only [grid, rowIndex]
  have hx : X ^ (m * (i r / m)) * X ^ (i r % m) = X ^ i r := by
    rw [← pow_add, Nat.div_add_mod]
  have hy : Y ^ (n * (j r / n)) * Y ^ (j r % n) = Y ^ j r := by
    rw [← pow_add, Nat.div_add_mod]
  conv_lhs => rw [← hx, ← hy]
  ring

lemma Represent.rows [Fintype R] [Fintype U] [Fintype V]
    {w : V → MvPolynomial σ K} {b : U → R → V → K}
    {r : N → R → MvPolynomial σ K} (hr : Represent w b r)
    (G : V' → R → K) :
    Represent w (fun u t v => ∑ i, G t i * b u i v)
      (fun n t => ∑ i, C (G t i) * r n i) := by
  intro q
  obtain ⟨A,hA⟩ := hr q
  refine ⟨A, fun t => ?_⟩
  simp only [hA, extend, Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  ring

lemma Represent.basis [Fintype U] [Fintype V] [Fintype V']
    {w : V → MvPolynomial σ K} {b : U → R → V → K}
    {r : N → R → MvPolynomial σ K} (hr : Represent w b r)
    (w' : V' → MvPolynomial σ K) (G : V → V' → K) (hG : w = extend G w') :
    Represent w' (fun u t v' => ∑ v, b u t v * G v v') r := by
  subst w
  intro q
  obtain ⟨A,hA⟩ := hr q
  refine ⟨A, fun t => ?_⟩
  rw [hA]
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  simp only [extend, Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [map_mul, mul_assoc]

theorem fibres_card [Fintype τ] [Fintype Z] :
    Fintype.card (Fibres τ Z a b l) = Fintype.card τ * (a * (b * l ^ Fintype.card Z)) := by
  simp [Fibres]

end Consecutive.Label
end
end
end FileLabelRows
