import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Cost.RestoreDecoder
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Cost.UpperMatrix
import Conjectures.Erdos.P388.Part033
import Conjectures.Erdos.P388.Part034
import Conjectures.Erdos.P388.Part035
import Conjectures.Erdos.P388.Part036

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

-- Runs.RankRead
section FileRankRead
section
noncomputable section

namespace Consecutive.Rank

open OAI.NumberTheory.Transcendence MatrixApprox Tensor
open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.ABC.Cost.Restore
open Consecutive.Price Consecutive.Price.Placement Consecutive.Label
open scoped Kronecker Classical

abbrev Channels (n : ℕ) (X : Type) := Fin n → X

abbrev Block (n : ℕ) (G N X O α U δ H : Type) :=
  Raw G (Col N (Channels n X) O) (Channels n α) (Channels n X) U (Channels n δ) H

abbrev Read (n : ℕ) (G N X O α U δ H B : Type) :=
  Block n G N X O α U δ H × Channels n B × Channels n B

abbrev Readers (n : ℕ) (δ B V H F : Type) :=
  Channels n δ → Matrix (Channels n B × H) (Channels n V × H) F

variable {F I G N X O α U δ H B V : Type} {n : ℕ}
variable [Field F] [Fintype O]

def rawStack (on : Tag G → Bool) (pick : Tag G → N → I) (m : X → α) (l : X → δ)
    (R : I → Fin n → Matrix X X F) (W : I → Matrix (O × O) (U × U) F)
    (P : I → Matrix H O F) : Block n G N X O α U δ H → F
  | (t,(i,y,o),(a,x,u,v,e),r) =>
    if on t ∧ a = m ∘ x ∧ e = l ∘ y then
      (∏ j, R (pick t i) j (y j) (x j)) * couple W P (pick t i) o u v r
    else 0

def feedPacket (f : α → Matrix V B F) (a : Channels n α)
    (p : Channels n B) (v : Channels n V) : F :=
  piKronecker (f ∘ a) v p

def readPacket (D : Readers n δ B V H F) (e : Channels n δ) (r : H)
    (q : Channels n B) (v : Channels n V) (h : H) : F :=
  D e (q,r) (v,h)

variable [Fintype V] [Fintype H]

omit [Fintype O] in
lemma decode_column [DecidableEq B]
    {β : ℝ} (hβ : 0 ≤ β)
    {D : Matrix (Channels n B × H) (Channels n V × H) F} {π : Matrix B V F}
    {minus plus : Fin n → Matrix V B F}
    (hm : ∀ j, π * minus j = 1) (hp : ∀ j, π * plus j = 1)
    {P Q : Matrix H O F}
    (rob : Robust β D π plus P Q)
    (p q : Channels n B) (r : H) (o : O) :
    (∑ v, ∑ h, D (q,r) (v,h) * (piKronecker minus v p * P h o))
      - Q r o * wire (Channels n B) F (p,q) =
    ∑ v, ∑ h, D (q,r) (v,h) * (tail β minus plus v p * P h o) := by
  have he := congrArg (fun A => A (q,r) (p,o)) (decode_minus hβ hm hp rob)
  simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply] at he
  rw [he, add_comm, wire, eq_comm (a := p), mul_comm (Q r o)]
  simp

lemma decode_convolution [DecidableEq B]
    {β : ℝ} (hβ : 0 ≤ β)
    {D : Matrix (Channels n B × H) (Channels n V × H) F} {π : Matrix B V F}
    {minus plus : Fin n → Matrix V B F}
    (hm : ∀ j, π * minus j = 1) (hp : ∀ j, π * plus j = 1)
    {P Q : Matrix H O F}
    (rob : Robust β D π plus P Q)
    (p q : Channels n B) (r : H) (w : O → F) (c : F) :
    (∑ v, ∑ h, D (q,r) (v,h) * (piKronecker minus v p * (c * ∑ o, w o * P h o)))
      - (c * ∑ o, w o * Q r o) * wire (Channels n B) F (p,q) =
    ∑ v, ∑ h, ∑ o, (c * tail β minus plus v p * w o) * (D (q,r) (v,h) * P h o) := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  conv_lhs =>
    lhs
    arg 2
    ext h
    rw [Finset.sum_comm]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  conv_rhs =>
    arg 2
    ext v
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Channels n V))) (t := (Finset.univ : Finset O))]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_comm]
  have hh := congrArg (fun z => c * w o * z) (decode_column hβ hm hp rob p q r o)
  simp only [mul_sub, Finset.mul_sum] at hh
  refine Eq.trans ?_ (Eq.trans hh ?_)
  · refine congrArg₂ (· - ·)
      (Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun h _ => ?_))) ?_ <;> ring
  · refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun h _ => ?_
    ring

end Consecutive.Rank
end
end
end FileRankRead

-- Runs.RankRoute
section FileRankRoute
section
noncomputable section

namespace Consecutive.Rank

open OAI.NumberTheory.Transcendence MatrixApprox Tensor
open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.ABC.Cost.Restore
open Consecutive.Price Consecutive.Price.Placement Consecutive.Label
open scoped Classical

variable {F I G N X O α U δ H B V : Type} {n : ℕ}
variable [Field F] [Fintype O] [Fintype V] [Fintype H]

abbrev CutMat (n : ℕ) (I X O U B V F : Type) :=
  Matrix (Right n I X V (O × O)) (Left n X B (U × U)) F

def routed (on : Tag G → Bool) (pick : Tag G → N → I) (m : X → α) (l : X → δ)
    (P : I → Matrix H O F) (D : Readers n δ B V H F) (M : CutMat n I X O U B V F) :
    Read n G N X O α U δ H B → F
  | ((t,(i,y,o),(a,x,u,v,e),r),p,q) =>
    if on t ∧ a = m ∘ x ∧ e = l ∘ y then
      ∑ w, ∑ h, ∑ o', M (pick t i,y,w,o,o') (x,p,u,v) *
          (D e (q,r) (w,h) * P (pick t i) h o')
    else 0

variable {on : Tag G → Bool} {pick : Tag G → N → I} {m : X → α} {l : X → δ}
  {R : I → Fin n → Matrix X X F} {f : α → Matrix V B F}
  {g : I → Fin n → δ → Matrix V B F} {W : I → Matrix (O × O) (U × U) F}
  {P Q : I → Matrix H O F} {D : Readers n δ B V H F} {π : Matrix B V F} {β : ℝ}

theorem test_error [DecidableEq B] (hβ : 0 ≤ β)
    (hf : ∀ a, π * f a = 1) (hg : ∀ i j e, π * g i j e = 1)
    (hd : ∀ e i, Robust β (D e) π (fun j => g i j (e j)) (P i) (Q i)) :
    runTest (inlet (feedPacket f)) (outlet (readPacket D))
        (rawStack on pick m l R W P) -
        tmul (rawStack on pick m l R W Q) (wire (Channels n B) F) =
      routed on pick m l P D (cut β m l R f g W) := by
  funext ⟨⟨t,⟨i,y,o⟩,⟨a,x,u,v,e⟩,r⟩,p,q⟩
  simp only [Pi.sub_apply, runTest_apply, inlet, outlet, rawStack, routed, tmul_apply,
    feedPacket, readPacket]
  by_cases h : on t ∧ a = m ∘ x ∧ e = l ∘ y
  · simp only [ite_eq_left h]
    obtain ⟨-,rfl,rfl⟩ := h
    exact decode_convolution (minus := f ∘ m ∘ x) hβ
      (fun _ => hf _) (fun _ => hg ..) (hd (l ∘ y) (pick t i)) p q r
      (fun o' => W (pick t i) (o,o') (u,v)) (∏ j, R (pick t i) j (y j) (x j))
  · simp [h]

end Consecutive.Rank
end
end
end FileRankRoute

-- Runs.RankCheap
section FileRankCheap
section
noncomputable section

namespace Consecutive.Rank

open OAI.NumberTheory.Transcendence MatrixApprox Tensor
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost OAI.NumberTheory.ABC.Cost.Restore
open Consecutive.Price Consecutive.Price.Placement Consecutive.Label
open scoped Classical

variable {F I G N X O α U δ H B V : Type} {n : ℕ}
variable [Field F] [Fintype O] [Fintype V] [Fintype H] [Fintype I] [Fintype X]
    [Fintype B] [Fintype U] [Finite G] [Finite N] [Finite α] [Finite δ]

abbrev paid (p : Placement) (n : ℕ) (G N X O α U δ H B : Type) :=
  p.output G (Col N (Channels n X) O) (Channels n α) (Channels n X) U
    (Channels n δ) H (Channels n B)

theorem cheap_route (price : UpperPrice F) (s : Stage)
    (on : Tag G → Bool) (pick : Tag G → N → I) (m : X → α) (l : X → δ)
    (P : I → Matrix H O F) (D : Readers n δ B V H F)
    {M : CutMat n I X O U B V F} {t : ℝ} (h : LowRank (Real.exp t) M) :
    price.Cheap (paid s.first n G N X O α U δ H B)
      (routed on pick m l P D M) (s.a * t) := by
  have hc := price.matrix_of_rank_le s.M s.L h
  rw [dist_comm, s.dist_LM] at hc
  let Y := Read n G N X O α U δ H B
  let Z := Channels n V × H × O
  let add := Layout.atom s.M Z
  let aux := (paid s.first n G N X O α U δ H B).prod add
  let pull : Y × Z → Right n I X V (O × O) × Left n X B (U × U) :=
    fun ⟨⟨⟨t,⟨i,y,o⟩,⟨_,x,u,v,_⟩,_⟩,p,_⟩,w,_,o'⟩ =>
      ((pick t i,y,w,o,o'),x,p,u,v)
  let bleft : Y × Z → F :=
    fun ⟨⟨⟨_,_,⟨a,x,_,_,_⟩,_⟩,_⟩,_⟩ =>
      if a = m ∘ x then 1 else 0
  let bright : Y × Z → F :=
    fun ⟨⟨⟨t,⟨i,y,_⟩,⟨_,_,_,_,e⟩,r⟩,_,q⟩,w,h,o'⟩ =>
      if on t ∧ e = l ∘ y then D e (q,r) (w,h) * P (pick t i) h o' else 0
  have hl : aux.At s.L bleft := by
    rintro ⟨⟨⟨_,_,⟨a,x,_,_,_⟩,_⟩,_⟩,_⟩ ⟨⟨⟨_,_,⟨a',x',_,_,_⟩,_⟩,_⟩,_⟩
      ⟨⟨⟨_,_,⟨⟨ha,hx,_⟩,_⟩⟩,_⟩,_⟩
    obtain rfl : a = a' := ha rfl
    obtain rfl : x = x' := hx rfl
    rfl
  have hr : aux.At s.M bright := by
    rintro ⟨⟨⟨t,z,⟨_,_,_,_,e⟩,r⟩,_,q⟩,w⟩ ⟨⟨⟨t',z',⟨_,_,_,_,e'⟩,r'⟩,_,q'⟩,w'⟩
      ⟨⟨⟨ht,hz,⟨⟨_,_,_,_,he⟩,hr⟩⟩,_,hq⟩,hw⟩
    obtain rfl : t = t' := ht rfl
    obtain rfl : z = z' := hz rfl
    obtain rfl : e = e' := he rfl
    obtain rfl : r = r' := hr rfl
    obtain rfl : q = q' := hq rfl
    obtain rfl : w = w' := hw rfl
    rcases z with ⟨i,y,o⟩
    rcases w with ⟨v,h,o'⟩
    rfl
  refine hc.of_pull_contract add pull _ ?_ (hl.pure.mul hr.pure) ?_
  · rintro site ⟨⟨⟨t,z,⟨_,x,u,v,_⟩,_⟩,p,_⟩,w⟩ ⟨⟨⟨t',z',⟨_,x',u',v',_⟩,_⟩,p',_⟩,w'⟩
      ⟨⟨⟨ht,hz,⟨⟨_,hx,hu,hv,_⟩,_⟩⟩,hp,_⟩,hw⟩
    constructor
    · intro e
      obtain rfl : t = t' := ht e
      obtain rfl : z = z' := hz e
      obtain rfl : w = w' := hw e
      rcases z with ⟨i,y,o⟩
      rcases w with ⟨v,h,o'⟩
      rfl
    · intro e
      obtain rfl : x = x' := hx e
      obtain rfl : p = p' := hp e
      obtain rfl : u = u' := hu e
      obtain rfl : v = v' := hv e
      rcases z with ⟨i,y,o⟩
      rcases z' with ⟨i',y',o'⟩
      rcases w with ⟨v,h,j⟩
      rcases w' with ⟨v',h',j'⟩
      rfl
  · rintro ⟨⟨t,⟨i,y,o⟩,⟨a,x,u,v,e⟩,r⟩,p,q⟩
    simp only [Z,Fintype.sum_prod_type,routed,pull,bleft,bright]
    by_cases ht : on t <;> by_cases ha : a = m ∘ x <;> by_cases he : e = l ∘ y <;>
      simp [ht,ha,he]

end Consecutive.Rank
end
end
end FileRankCheap

-- Runs.RankFirst
section FileRankFirst
section
noncomputable section

namespace Consecutive.Rank

open OAI.NumberTheory.Transcendence MatrixApprox Tensor
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost OAI.NumberTheory.ABC.Cost.Restore
open Consecutive.Price Consecutive.Price.Placement Consecutive.Label
open Real (log)

variable {F I G N X O α U δ H B V : Type} {n : ℕ}
variable [Field F] [Fintype O] [Fintype V] [Fintype H] [Fintype I] [Fintype X]
    [Fintype B] [Fintype U] [Finite G] [Finite N] [Finite α] [Finite δ]
    [Nonempty X] [Nonempty B] [DecidableEq B]

variable {on : Tag G → Bool} {pick : Tag G → N → I} {m : X → α} {l : X → δ}
  {R : I → Fin n → Matrix X X F} {f : α → Matrix V B F}
  {g : I → Fin n → δ → Matrix V B F} {W : I → Matrix (O × O) (U × U) F}
  {P Q : I → Matrix H O F} {D : Readers n δ B V H F} {π : Matrix B V F}
  {β lam κ k Ns c : ℝ}

theorem cheap_first (price : UpperPrice F) (s : Stage) (x z : ℝ)
    (sc : Scale n β lam κ k) (hc : s.a * β * lam = 100*c)
    (hb : TagBound W n k Ns)
    (hs : HasSplit lam κ k
      (fun i j => Transport.discrepancy (f ∘ m) (g i j ∘ l) (R i j)))
    (hf : ∀ a, π * f a = 1) (hg : ∀ i j e, π * g i j e = 1)
    (hd : ∀ e i, Robust β (D e) π (fun j => g i j (e j)) (P i) (Q i)) :
    price.Cheap (paid s.first n G N X O α U δ H B)
      (runTest (inlet (feedPacket f)) (outlet (readPacket D))
        (rawStack on pick m l R W P) -
        tmul (rawStack on pick m l R W Q) (wire (Channels n B) F))
      (s.first.ref x (n * log (Nat.card X)) z (log Ns) (n * log (Nat.card B)) -
        25 * (c * (n*k))) := by
  rw [test_error sc.hβ hf hg hd]
  refine (cheap_route price s on pick m l P D (saved_cut sc hb hs)).mono ?_
  rw [s.first_ref,budget]
  exact le_of_eq (by linear_combination - (↑n*k/4)*hc)

end Consecutive.Rank
end
end
end FileRankFirst

-- Runs.RankSelect
section FileRankSelect
section
noncomputable section

namespace Consecutive.Rank

open OAI.NumberTheory.Transcendence MatrixApprox Tensor
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open Consecutive.Price Consecutive.Price.Placement Consecutive.Label
open scoped Classical

variable {F G N X O α U δ H B V : Type} {n : ℕ} [Field F] [Fintype O]

def coupled (m : X → α) (l : X → δ)
    (R : N → Fin n → Matrix X X F) (W : N → Matrix (O × O) (U × U) F)
    (P : N → Matrix H O F) :=
  group (fun x => m ∘ x) (fun y => l ∘ y)
    (fun i => piKronecker (R i)) (couple W P)

def isTarget (G : Type) : Tag G → Bool
  | some none => true
  | _ => false

def isGroup [DecidableEq G] (S : Finset G) : Tag G → Bool
  | some (some i) => decide (i ∈ S)
  | _ => false

def pickGroup [DecidableEq G] {S : Finset G} (hs : S.Nonempty) : Tag G → N → ↥S × N
  | some (some i), z =>
    if h : i ∈ S then (⟨i,h⟩,z) else (⟨hs.choose,hs.choose_spec⟩,z)
  | _, z => (⟨hs.choose,hs.choose_spec⟩,z)

def chosen {A : Type} (S : Finset G) (T : G → N → A) : ↥S × N → A :=
  fun i => T i.1.val i.2

lemma target_eq (m : X → α) (l : X → δ) (R : N → Fin n → Matrix X X F)
    (W : N → Matrix (O × O) (U × U) F) (P : N → Matrix H O F) :
    spike G (coupled m l R W P) =
      rawStack (isTarget G) (fun _ => id) m l R W P := by
  funext j
  rcases j with ⟨_ | (_ | i), ⟨k,y,o⟩, ⟨a,x,u,v,e⟩, r⟩ <;>
    simp [spike,rawStack,isTarget,coupled,group,piKronecker_apply]

lemma helper_eq [DecidableEq G] {S : Finset G} (hs : S.Nonempty)
    (m : X → α) (l : X → δ) (R : G → N → Fin n → Matrix X X F)
    (W : G → N → Matrix (O × O) (U × U) F) (P : G → N → Matrix H O F) :
    stack (fun i => coupled m l (R i) (W i) (P i)) S 0 =
      rawStack (isGroup S) (pickGroup hs) m l (chosen S R) (chosen S W) (chosen S P) := by
  funext j
  rcases j with ⟨_ | (_ | i), ⟨k,y,o⟩, ⟨a,x,u,v,e⟩, r⟩
  · simp [stack,rawStack,isGroup]
  · simp [stack,rawStack,isGroup]
  · by_cases hi : i ∈ S <;>
      simp [hi,stack,rawStack,isGroup,pickGroup,chosen,coupled,group,couple,piKronecker_apply]

variable {I : Type}

lemma raw_zero (on : Tag G → Bool) (pick : Tag G → N → I)
    (m : X → α) (l : X → δ) (R : I → Fin n → Matrix X X F)
    (W : I → Matrix (O × O) (U × U) F) :
    rawStack on pick m l R W (0 : I → Matrix H O F) = 0 := by
  funext ⟨t,⟨k,y,o⟩,⟨a,x,u,v,e⟩,r⟩
  simp [rawStack,couple]

lemma scale_raw (c : F) (on : Tag G → Bool) (pick : Tag G → N → I)
    (m : X → α) (l : X → δ) (R : I → Fin n → Matrix X X F)
    (W : I → Matrix (O × O) (U × U) F) (P : I → Matrix H O F) :
    c • rawStack on pick m l R W P = rawStack on pick m l R W (c • P) := by
  funext ⟨t,⟨k,y,o⟩,⟨a,x,u,v,e⟩,r⟩
  simp only [rawStack,couple,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul]
  split
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  · exact mul_zero _

open OAI.NumberTheory.ABC.Cost.Restore
open scoped Kronecker

omit [Fintype O] in
lemma scale_robust [Fintype H] [Fintype V] {β : ℝ}
    {D : Matrix (Channels n B × H) (Channels n V × H) F} {π : Matrix B V F}
    {plus : Fin n → Matrix V B F} {P Q : Matrix H O F}
    (rob : Robust β D π plus P Q) (c : F) : Robust β D π plus (c • P) (c • Q) := by
  intro g J hJ hg
  rw [Matrix.kronecker_smul, Matrix.mul_smul, rob _ _ hJ hg, Matrix.kronecker_smul]

end Consecutive.Rank
end
end
end FileRankSelect

-- Runs.RankTests
section FileRankTests
section
noncomputable section

namespace Consecutive.Rank

open OAI.NumberTheory.Transcendence MatrixApprox Tensor
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost OAI.NumberTheory.ABC.Cost.Restore
open Consecutive.Price Consecutive.Price.Placement Consecutive.Label
open Real (log)

variable {F G N X O α U δ H B V : Type} {n : ℕ}
variable [Field F] [Fintype O] [Fintype V] [Fintype H] [Fintype X] [Fintype B]
    [Fintype U] [Finite G] [Fintype N] [Finite α] [Finite δ]
    [Nonempty X] [Nonempty B] [DecidableEq B]
variable {m : X → α} {l : X → δ} {f : α → Matrix V B F}
    {D : Readers n δ B V H F} {π : Matrix B V F}
    {β lam κ k Ns c : ℝ}

theorem log_channels (n : ℕ) (A : Type) [Fintype A] :
    log (Nat.card (Channels n A)) = n * log (Nat.card A) := by
  simp only [Channels, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, Real.log_pow]

theorem test_target (price : UpperPrice F) (s : Stage) (x z : ℝ)
    {R : N → Fin n → Matrix X X F} {g : N → Fin n → δ → Matrix V B F}
    {W : N → Matrix (O × O) (U × U) F} {P : N → Matrix H O F}
    {Z : Block n G N X O α U δ H → F} {a : F}
    (hZ : Z = a • spike G (coupled m l R W P))
    (sc : Scale n β lam κ k) (hc : s.a * β * lam = 100*c)
    (hb : TagBound W n k Ns)
    (hs : HasSplit lam κ k
      (fun i j => Transport.discrepancy (f ∘ m) (g i j ∘ l) (R i j)))
    (hf : ∀ a, π * f a = 1) (hg : ∀ i j e, π * g i j e = 1)
    (hd : ∀ e i, Robust β (D e) π (fun j => g i j (e j)) (P i) (P i)) :
    price.Cheap (paid s.first n G N X O α U δ H B)
      (runTest (inlet (feedPacket f)) (outlet (readPacket D)) Z -
        tmul Z (wire (Channels n B) F))
      (s.first.ref x (log (Nat.card (Channels n X))) z (log Ns)
        (log (Nat.card (Channels n B))) - 25 * (c * (n*k))) := by
  rw [hZ,target_eq,scale_raw,log_channels,log_channels]
  exact cheap_first price s x z sc hc hb hs hf hg (fun e i => scale_robust (hd e i) a)

theorem test_helpers [DecidableEq G]
    (price : UpperPrice F) (s : Stage) (x z : ℝ)
    {R : G → N → Fin n → Matrix X X F} {g : G → N → Fin n → δ → Matrix V B F}
    {W : G → N → Matrix (O × O) (U × U) F} {P : G → N → Matrix H O F}
    {Y : Block n G N X O α U δ H → F} {a : F} {S : Finset G} (hne : S.Nonempty)
    (hY : Y = a • stack (fun i => coupled m l (R i) (W i) (P i)) S 0)
    (sc : Scale n β lam κ k) (hc : s.a * β * lam = 100*c)
    (hb : TagBound (chosen S W) n k Ns)
    (hs : HasSplit lam κ k
      (fun i j => Transport.discrepancy (f ∘ m)
        (chosen S g i j ∘ l) (chosen S R i j)))
    (hf : ∀ a, π * f a = 1) (hg : ∀ i v j e, π * g i v j e = 1)
    (hd : ∀ e i v, Robust β (D e) π (fun j => g i v j (e j)) (P i v) 0) :
    price.Cheap (paid s.first n G N X O α U δ H B)
      (runTest (inlet (feedPacket f)) (outlet (readPacket D)) Y)
      (s.first.ref x (log (Nat.card (Channels n X))) z (log Ns)
        (log (Nat.card (Channels n B))) - 25 * (c * (n*k))) := by
  rw [hY, helper_eq hne, scale_raw, log_channels, log_channels]
  have h := cheap_first (on := isGroup S) (pick := pickGroup hne)
    (P := a • chosen S P) (Q := 0) (D := D)
    price s x z sc hc hb hs hf (fun i j e => hg ..)
    (fun e i => by simpa [chosen] using scale_robust (hd e i.1.val i.2) a)
  rw [raw_zero] at h
  have hz : tmul (0 : Block n G N X O α U δ H → F) (wire (Channels n B) F) = 0 := by
    ext
    simp
  rwa [hz, sub_zero] at h

end Consecutive.Rank
end
end
end FileRankTests

-- Runs.RankCouple
section FileRankCouple
section
noncomputable section

namespace Consecutive.Rank

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction Finset
open Consecutive.Label

variable {σ K N V R : Type} [CommRing K] [Finite σ]

theorem couple_tags (J : ℕ) (w : V → MvPolynomial σ K) (x : N → σ → K)
    (r : N → R → MvPolynomial σ K) :
    couple (tags J w x) (fun i => Matrix.of fun z m => coeff m.val (translate (x i) (r i z))) =
      jetProbe J x w r := by
  classical
  funext i o u v z
  simp only [couple, tags, Matrix.of_apply, jetProbe, ite_mul, zero_mul,
    ← Finset.sum_filter]
  conv_rhs => rw [map_mul, coeff_mul_apply]
  refine Finset.sum_bij (fun m _ => (o.val - m.val, m.val)) ?_ ?_ ?_ ?_
  · intro m h
    exact mem_antidiagonal.mpr (tsub_add_cancel_of_le (mem_filter.mp h).2)
  · intro m _ m' _ h
    exact Mon.val_injective (congrArg Prod.snd h)
  · rintro ⟨a,b⟩ hp
    have he : a + b = o.val := mem_antidiagonal.mp hp
    have hb : b ≤ o.val := he ▸ le_add_self
    refine ⟨⟨b,(Finsupp.degree_mono hb).trans o.le⟩,
      mem_filter.mpr ⟨mem_univ _,hb⟩,?_⟩
    exact Prod.ext (by change o.val - b = a; rw [← he, add_tsub_cancel_right]) rfl
  · intros
    rfl

end Consecutive.Rank
end
end
end FileRankCouple

-- Runs.RankGlobal
section FileRankGlobal
section
noncomputable section

namespace Consecutive.Rank

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction Finset
open OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Cost
open Consecutive.Label
open scoped Classical Kronecker

variable {σ K N V V' : Type} [Field K] {w : V → MvPolynomial σ K}
variable {x : N → σ → K} {J : ℕ}

theorem product_extend [Fintype V] (e : V' → V → K)
    (i j : V') : Label.extend e w i * Label.extend e w j =
    ∑ b : V × V, C (e i b.1 * e j b.2) * (w b.1 * w b.2) := by
  simp only [Label.extend, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul]
  ring

theorem tags_extend [Fintype V] (e : V' → V → K) (i : N) :
    tags J (Label.extend e w) x i =
      tags J w x i * (Matrix.of (fun b i => e i b) ⊗ₖ Matrix.of (fun b j => e j b)) := by
  ext ⟨m,r⟩ ⟨a,b⟩
  by_cases h : r.val ≤ m.val
  · simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, tags, Matrix.of_apply,
      ite_eq_left h, product_extend, map_sum, coeff_sum_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_mul, translate_C, coeff_C_mul_apply, mul_comm]
  · simp [tags,h,Matrix.mul_apply]

variable [Fintype V] [Fintype V']

theorem bound_extend (e : V' → V → K) {r : ℝ} (h : LowRank r (vcat (tags J w x))) :
    LowRank r (vcat (tags J (Label.extend e w) x)) := by
  have he : vcat (tags J (Label.extend e w) x) =
      vcat (tags J w x) * (Matrix.of (fun b i => e i b) ⊗ₖ Matrix.of (fun b j => e j b)) := by
    ext ⟨i,y⟩ z
    simp only [vcat, Matrix.of_apply, tags_extend]
    rfl
  rw [he]
  exact h.mul_right _

omit [Fintype V'] in
theorem vars_extend {S : Finset σ} (e : V' → V → K) (h : ∀ v, (w v).vars ⊆ S)
    (i : V') : ((Label.extend e w) i).vars ⊆ S := by
  intro j hj
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp (vars_sum_subset univ
    (fun v => C (e i v) * w v) hj)
  exact h v (by simpa using vars_mul _ _ hv)

omit [Fintype V'] in
theorem shared_bound {D : Type} [Fintype D] (p : D → MvPolynomial σ K)
    (index : V × V → D)
    (h : ∀ a b, w a * w b = p (index (a,b))) :
    LowRank (Fintype.card D) (vcat (tags J w x)) := by
  let M : Matrix (N × Mon σ J × Mon σ J) D K := .of fun r d =>
    if r.2.2.val ≤ r.2.1.val then
      coeff (r.2.1.val - r.2.2.val) (translate (x r.1) (p d))
    else 0
  have he : vcat (tags J w x) = M.submatrix id index := by
    ext ⟨i,m,r⟩ ⟨a,b⟩
    simp only [vcat, tags, M, Matrix.submatrix_apply, id_eq, Matrix.of_apply,h]
  rw [he]
  exact (LowRank.width M).submatrix _ _

variable {a b : ℕ}

omit [Fintype V] [Fintype V'] in
theorem grid_bound (X Y : MvPolynomial σ K) :
    LowRank (↑(2*a-1) * (↑(2*b-1) : ℝ))
      (vcat (tags J (grid (a := a) (b := b) X Y) x)) := by
  let index : Box a b × Box a b → Box (2*a-1) (2*b-1) :=
    fun ⟨i,j⟩ => (⟨i.1.val+j.1.val,by omega⟩,⟨i.2.val+j.2.val,by omega⟩)
  rw [show (↑(2*a-1) * (↑(2*b-1) : ℝ)) =
    Fintype.card (Box (2*a-1) (2*b-1)) by simp [Box]]
  refine shared_bound (grid X Y) index ?_
  intro i j
  simp only [grid,index,pow_add]
  ring

omit [Fintype V] [Fintype V'] in
theorem vars_grid {X Y : MvPolynomial σ K} {S : Finset σ}
    (hX : X.vars ⊆ S) (hY : Y.vars ⊆ S) (i : Box a b) :
    (grid X Y i).vars ⊆ S :=
  (vars_mul ..).trans (union_subset ((vars_pow ..).trans hX) ((vars_pow ..).trans hY))

end Consecutive.Rank
end
end
end FileRankGlobal

-- Runs.RankTagBounds
section FileRankTagBounds
section
noncomputable section

namespace Consecutive.Rank

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction Finset
open OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Cost
open Consecutive.Label
open Fintype (card)
open Real (exp)

variable {σ K N V V' : Type} [Field K] [Fintype V] [Fintype V'] [Finite σ] [Fintype N]
variable {n J d a b : ℕ} {B Ns : ℝ}

omit [Finite σ] in
theorem TagBound.extend {w : V → MvPolynomial σ K} {x : N → σ → K}
    (hb : TagBound (tags J w x) n B Ns) (e : V' → V → K) :
    TagBound (tags J (Label.extend e w) x) n B Ns := by
  obtain ⟨hp,hw,v,hv,hc,hi⟩ := hb
  refine ⟨hp, bound_extend e hw, v,hv,hc, fun i => ?_⟩
  rw [tags_extend]
  exact (hi i).mul_right _

omit [Fintype V] [Fintype V'] in
theorem tag_grid {X Y : MvPolynomial σ K} {S : Finset σ}
    (x : N → σ → K) (hX : X.vars ⊆ S) (hY : Y.vars ⊆ S)
    (hS : S.card ≤ d) (hp : 0 < Ns)
    (h₁ : 4*(a:ℝ)*b ≤ 576*Ns)
    (h₂ : (card N:ℝ)*(J+1:ℝ)^d ≤ exp (102*(n*B)) * (576*Ns)) :
    TagBound (tags J (grid (a := a) (b := b) X Y) x) n B Ns := by
  refine ⟨hp, (grid_bound X Y).mono ?_,(J+1:ℝ)^d, by positivity,h₂,
    fun i => (local_bound J x (vars_grid hX hY) i).mono ?_⟩
  · have left : ((2*a-1:ℕ):ℝ) ≤ 2*(a:ℝ) := by exact_mod_cast Nat.sub_le _ _
    have right : ((2*b-1:ℕ):ℝ) ≤ 2*(b:ℝ) := by exact_mod_cast Nat.sub_le _ _
    exact (mul_le_mul left right (by positivity) (by positivity)).trans
      ((le_of_eq (by ring)).trans h₁)
  · exact pow_le_pow_right₀ (by simp) hS

structure Dimensions (N : Type) [Fintype N] (n J a b d : ℕ) (B Ns : ℝ) : Prop where
  pos : 0 < Ns
  total : 4*(a:ℝ)*b ≤ 576*Ns
  single : (card N:ℝ)*(J+1:ℝ)^d ≤ exp (102*(n*B)) * (576*Ns)

omit [Fintype V] [Fintype V'] in
theorem Dimensions.tags {X Y : MvPolynomial σ K} {S : Finset σ}
    (hd : Dimensions N n J a b d B Ns) (x : N → σ → K)
    (hX : X.vars ⊆ S) (hY : Y.vars ⊆ S) (hS : S.card ≤ d) :
    TagBound (Rank.tags J (grid (a := a) (b := b) X Y) x) n B Ns :=
  tag_grid x hX hY hS hd.pos hd.total hd.single

omit [Fintype V] [Fintype V'] [Finite σ] in
theorem pair_dims {k l j : ℕ} {w : ℝ} (hw : 0 < w)
    (hN : (card N:ℝ) ≤ exp (102*(n*B))*w) (hkl : (k:ℝ)*l = w)
    (hJ : J + 1 ≤ 2 * (j+1)) :
    Dimensions N n J (k*(j+1)) (l*(j+1)) 2 B (w * (j/12+1:ℕ)^2) := by
  have hj : (j:ℝ) + 1 ≤ 12 * (↑(j/12+1:ℕ) : ℝ) := by
    exact_mod_cast (show j+1 ≤ 12 * (j/12+1) by omega)
  have hJ' : (J:ℝ) + 1 ≤ 24 * (↑(j/12+1:ℕ) : ℝ) := by
    exact_mod_cast (show J+1 ≤ 24 * (j/12+1) by omega)
  constructor
  · positivity
  · rw [Nat.cast_mul, Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ 4*(k*(12*(↑(j/12+1:ℕ):ℝ)))*(l*(12*(↑(j/12+1:ℕ):ℝ))) := by gcongr
      _ = _ := by rw [← hkl]; ring
  · exact (mul_le_mul hN (pow_le_pow_left₀ (by positivity) hJ' 2)
      (by positivity) (by positivity)).trans (le_of_eq (by ring))

omit [Fintype V] [Fintype V'] [Finite σ] in
theorem fixed_dims {k j : ℕ} (hk : 0 < k)
    (hN : (card N:ℝ) ≤ exp (102*(n*B))*k) (hJ : J + 1 ≤ 2 * (j+1)) :
    Dimensions N n J (k*(j+1)) 1 1 B ((k:ℝ) * (j/6+1:ℕ)) := by
  have hj : (j:ℝ) + 1 ≤ 6 * (↑(j/6+1:ℕ) : ℝ) := by
    exact_mod_cast (show j+1 ≤ 6 * (j/6+1) by omega)
  have hJ' : (J:ℝ) + 1 ≤ 12 * (↑(j/6+1:ℕ) : ℝ) := by
    exact_mod_cast (show J+1 ≤ 12 * (j/6+1) by omega)
  have hc : (0:ℝ) ≤ (k:ℝ) * (↑(j/6+1:ℕ) : ℝ) := by positivity
  constructor
  · positivity
  · rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    linarith only [hc, mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg k)]
  · rw [pow_one]
    refine (mul_le_mul hN hJ' (by positivity) (by positivity)).trans ?_
    linarith only [mul_nonneg (Real.exp_pos (102*(n*B))).le hc]

end Consecutive.Rank
end
end
end FileRankTagBounds

-- Runs.RankPad
section FileRankPad
section
noncomputable section

namespace Consecutive.Rank

open OAI.NumberTheory.Transcendence MatrixApprox Tensor PolyAction
open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.ABC.Cost.Restore
open Consecutive.Price Consecutive.Price.Placement Consecutive.Label
open MvPolynomial
open scoped Classical Kronecker

variable {N O V R K σ : Type} [Field K]
variable {J n : ℕ} {B Ns : ℝ}

def keepOrders {K : Type} [Zero K] (d : O → Prop) (W : N → Matrix (O × O) (V × V) K) :
    N → Matrix (O × O) (V × V) K :=
  fun i => Matrix.of fun p q => if d p.1 then W i p q else 0

def keepColumns {K : Type} [Zero K] (d : O → Prop) (P : Matrix R O K) : Matrix R O K :=
  Matrix.of fun h o => if d o then P h o else 0

def padded {K : Type} [Zero K] (j : ℕ) (P : Probe N (Mon σ J) V R K) : Probe N (Mon σ J) V R K :=
  fun i o v w h => if o.val.degree ≤ j then P i o v w h else 0

variable [Fintype O] [Fintype V] [Fintype N]

theorem TagBound.keep {W : N → Matrix (O × O) (V × V) K}
    (h : TagBound W n B Ns) (d : O → Prop) :
    TagBound (keepOrders d W) n B Ns := by
  obtain ⟨hp,hw,v,hv,hc,hi⟩ := h
  refine ⟨hp,?_,v,hv,hc,fun i => ?_⟩
  · let a : N × O × O → K := fun p => if d p.2.1 then 1 else 0
    have he : vcat (keepOrders d W) = Matrix.diagonal a * vcat W := by
      ext ⟨i,o,t⟩ z
      by_cases hx : d o <;> simp [vcat,a,keepOrders,hx]
    rw [he]
    exact hw.mul_left _
  · let a : O × O → K := fun p => if d p.1 then 1 else 0
    have he : keepOrders d W i = Matrix.diagonal a * W i := by
      ext ⟨o,t⟩ z
      by_cases hx : d o <;> simp [a,keepOrders,hx]
    rw [he]
    exact (hi i).mul_left _

omit [Fintype N] [Fintype V] in
theorem keep_couple {K : Type} [CommRing K] (d : O → Prop) (W : N → Matrix (O × O) (V × V) K)
    (P : N → Matrix R O K) :
    couple (keepOrders d W) P =
      fun i o v w r => if d o then couple W P i o v w r else 0 := by
  funext i o v w r
  by_cases h : d o <;> simp [h,couple,keepOrders]

omit [Fintype N] [Fintype V] [Fintype O] in
theorem padded_tags [Finite σ] (j J : ℕ) (w : V → MvPolynomial σ K) (x : N → σ → K)
    (r : N → R → MvPolynomial σ K) :
    couple (keepOrders (fun m => m.val.degree ≤ j) (tags J w x))
      (fun i => Matrix.of fun z m => coeff m.val (translate (x i) (r i z))) =
      padded j (jetProbe J x w r) := by
  rw [keep_couple, couple_tags]
  funext i o v v' h
  by_cases ho : o.val.degree ≤ j <;> simp [padded,ho]

omit [Fintype N] [Fintype V] [Fintype O] in
theorem padded_tags_columns [Finite σ] (j J : ℕ) (w : V → MvPolynomial σ K)
    (x : N → σ → K) (r : N → R → MvPolynomial σ K) :
    couple (keepOrders (fun m => m.val.degree ≤ j) (tags J w x))
      (fun i => keepColumns (fun m => m.val.degree ≤ j)
        (Matrix.of fun z m => coeff m.val (translate (x i) (r i z)))) =
      padded j (jetProbe J x w r) := by
  rw [← padded_tags,keep_couple,keep_couple]
  funext i o v v' h
  by_cases hm : o.val.degree ≤ j
  · rw [ite_eq_left hm,ite_eq_left hm]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h' : m.val ≤ o.val
    · simp [keepColumns,(Finsupp.degree_mono h').trans hm]
    · simp [tags,h']
  · simp [hm]

omit [Fintype N] [Fintype V] [Fintype O] in
theorem keep_robust {b W : Type} [Fintype W] [Fintype R] {β : ℝ}
    {D : Matrix (Channels n b × R) (Channels n W × R) K} {π : Matrix b W K}
    {plus : Fin n → Matrix W b K} {P Q : Matrix R O K}
    (rob : Robust β D π plus P Q) (d : O → Prop) :
    Robust β D π plus (keepColumns d P) (keepColumns d Q) := by
  intro g A hA hg
  ext r p
  by_cases he : d p.2
  · simpa only [Matrix.mul_apply, Matrix.kroneckerMap_apply, keepColumns,
      Matrix.of_apply, ite_eq_left he] using
        congrArg (fun M => M r p) (rob g A hA hg)
  · simp [Matrix.mul_apply,Matrix.kroneckerMap_apply,keepColumns,he]

end Consecutive.Rank
end
end
end FileRankPad

-- Runs.RankTagImage
section FileRankTagImage
section
noncomputable section

namespace Consecutive.Rank

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Cost
open Consecutive.Label
open Fintype (card)
open Real (exp)
open scoped Classical

variable {σ K F N V V' I G : Type} [CommRing K] [Field F]
variable {n J d a b : ℕ} {B Ns : ℝ}

theorem map_tags {F : Type} [CommRing F] (φ : K →+* F) (w : V → MvPolynomial σ K)
    (x : I → σ → K) (J : ℕ) :
    (fun i => (tags J w x i).map φ) =
      tags J (fun v => MvPolynomial.map φ (w v)) (fun i => φ ∘ x i) := by
  funext i
  ext p q
  simp only [tags,Matrix.map_apply,Matrix.of_apply]
  split
  · rw [← coeff_map_apply,map_translate,map_mul]
  · exact map_zero φ

theorem map_grid (φ : K →+* F) (X Y : MvPolynomial σ K) :
    (fun v : Box a b => MvPolynomial.map φ (grid X Y v)) =
      grid (MvPolynomial.map φ X) (MvPolynomial.map φ Y) := by
  funext v
  simp [grid]

theorem map_keep {F : Type} [CommRing F] {O : Type} (φ : K →+* F) (h : O → Prop)
    (W : I → Matrix (O × O) (V × V) K) :
    (fun i => (keepOrders h W i).map φ) = keepOrders h (fun i => (W i).map φ) := by
  funext i
  ext p q
  by_cases hd : h p.1 <;> simp [keepOrders,hd]

section

variable [Fintype N] [Finite σ] [Fintype V]

theorem Dimensions.map {X Y : MvPolynomial σ K} {U : Finset σ}
    (hd : Dimensions N n J a b d B Ns) (φ : K →+* F) (x : N → σ → K)
    (hX : X.vars ⊆ U) (hY : Y.vars ⊆ U) (hU : U.card ≤ d) :
    TagBound (fun i => (Rank.tags J (grid (a := a) (b := b) X Y) x i).map φ) n B Ns := by
  rw [map_tags,map_grid]
  exact hd.tags _ ((vars_map ..).trans hX) ((vars_map ..).trans hY) hU

theorem Dimensions.basis {X Y : MvPolynomial σ F} {U : Finset σ}
    (hd : Dimensions N n J a b d B Ns) (x : N → σ → F)
    (hX : X.vars ⊆ U) (hY : Y.vars ⊆ U) (hU : U.card ≤ d)
    (e : V → Box a b → F) :
    TagBound (Rank.tags J (Label.extend e (grid X Y)) x) n B Ns :=
  (hd.tags x hX hY hU).extend e

omit [Fintype V] [Finite σ] in
theorem count_target (hB : 0 ≤ B) (n : ℕ) :
    (card N : ℝ) ≤ exp (102*(n*B)) * card N :=
  le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity))

omit [Fintype V] [Finite σ] in
theorem count_chosen {S : Finset G} (hB : 0 ≤ B)
    (hS : (S.card : ℝ) ≤ exp (101*(n*B))) :
    (card (↥S × N) : ℝ) ≤ exp (102*(n*B)) * card N := by
  rw [Fintype.card_prod,Fintype.card_coe,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (hS.trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))))
    (by positivity)

theorem chosen_basis {X Y : MvPolynomial σ F} {U : Finset σ}
    {S : Finset G} (hd : Dimensions (↥S × N) n J a b d B Ns) (x : G → N → σ → F)
    (hX : X.vars ⊆ U) (hY : Y.vars ⊆ U) (hU : U.card ≤ d)
    (e : V → Box a b → F) :
    TagBound (chosen S (fun i => tags J (Label.extend e (grid X Y)) (x i))) n B Ns :=
  hd.basis (chosen S x) hX hY hU e

theorem target_basis {X Y : MvPolynomial σ F} {U : Finset σ}
    (hd : Dimensions N n J a b d B Ns) (x : N → σ → F)
    (hX : X.vars ⊆ U) (hY : Y.vars ⊆ U) (hU : U.card ≤ d)
    (e : V → Box a b → F) (j : ℕ) :
    TagBound (keepOrders (fun o => o.val.degree ≤ j)
      (tags J (Label.extend e (grid X Y)) x)) n B Ns :=
  (hd.basis x hX hY hU e).keep _

end

end Consecutive.Rank
end
end
end FileRankTagImage

-- Runs.RankGrid
section FileRankGrid
section
noncomputable section

namespace Consecutive.Rank

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open Consecutive.Label
open Fintype (card)
open Real (exp)

variable {σ K N V V' : Type} [Field K] {n J a b d : ℕ} {B Ns : ℝ}

structure Family (w : V → MvPolynomial σ K) (a b d : ℕ) where
  X : MvPolynomial σ K
  Y : MvPolynomial σ K
  active : Finset σ
  hx : X.vars ⊆ active
  hy : Y.vars ⊆ active
  dim : active.card ≤ d
  e : V → Box a b → K
  eq : w = Label.extend e (grid X Y)

variable {w : V → MvPolynomial σ K}

def Family.extended {X Y : MvPolynomial σ K} {S : Finset σ}
    (hx : X.vars ⊆ S) (hy : Y.vars ⊆ S) (h : S.card ≤ d)
    (e : V → Box a b → K) :
    Family (Label.extend e (grid X Y)) a b d :=
  ⟨X,Y,S,hx,hy,h,e,rfl⟩

def Family.powers {X Y : MvPolynomial σ K} {S : Finset σ}
    (hx : X.vars ⊆ S) (hy : Y.vars ⊆ S) (h : S.card ≤ d) :
    Family (grid (a := a) (b := b) X Y) a b d := by
  refine ⟨X,Y,S,hx,hy,h,(fun i k => if k = i then 1 else 0),?_⟩
  funext v
  simp [Label.extend,apply_ite]

def Family.one {X : MvPolynomial σ K} {S : Finset σ} (hx : X.vars ⊆ S)
    (h : S.card ≤ 1) (e : V → Fin a → K)
    (eqn : ∀ i, w i = ∑ t, C (e i t) * X ^ t.val) : Family w a 1 1 := by
  refine ⟨X,C 0,S,hx,by simp,h,(fun i t => e i t.1),?_⟩
  funext i
  rw [eqn]
  simp [Label.extend,grid,Fintype.sum_prod_type]

def Family.change [Fintype V] (W : Family w a b d) (f : V' → V → K) :
    Family (Label.extend f w) a b d := by
  refine ⟨W.X,W.Y,W.active,W.hx,W.hy,W.dim,
    (fun i t => ∑ j, f i j * W.e j t),?_⟩
  funext i
  have eqn (j : V) : w j = ∑ k, C (W.e j k) * grid W.X W.Y k := congrFun W.eq j
  unfold Label.extend
  simp only [eqn,Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,mul_assoc]

def Family.map {L : Type} [Field L] (W : Family w a b d) (φ : K →+* L) :
    Family (fun v => MvPolynomial.map φ (w v)) a b d := by
  refine ⟨MvPolynomial.map φ W.X,MvPolynomial.map φ W.Y, W.active,
    (vars_map ..).trans W.hx,(vars_map ..).trans W.hy,W.dim,fun v t => φ (W.e v t),?_⟩
  funext i
  rw [congrFun W.eq i]
  simp [Label.extend,grid]

theorem Family.bound [Fintype N] [Fintype V] [Finite σ] (W : Family w a b d)
    (hd : Dimensions N n J a b d B Ns) (x : N → σ → K) :
    TagBound (tags J w x) n B Ns := by
  rw [W.eq]
  exact hd.basis x W.hx W.hy W.dim W.e

def Uniform (N : Type) [Fintype N] (n J a b d : ℕ) (B Ns : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I], (card I : ℝ) ≤ exp (102*(n*B))*card N →
    Dimensions I n J a b d B Ns

variable [Fintype N]

theorem Uniform.pair {k l j : ℕ} [Nonempty N] (h : k*l = card N)
    (hJ : J+1 ≤ 2*(j+1)) :
    Uniform N n J (k*(j+1)) (l*(j+1)) 2 B ((card N:ℝ)*(j/12+1:ℕ)^2) :=
  fun _ _ hc => pair_dims (by exact_mod_cast Fintype.card_pos) hc
    (by exact_mod_cast h) hJ

theorem Uniform.fixed {j : ℕ} [Nonempty N] (hJ : J+1 ≤ 2*(j+1)) :
    Uniform N n J (card N*(j+1)) 1 1 B ((card N:ℝ)*(j/6+1:ℕ)) :=
  fun _ _ hc => fixed_dims Fintype.card_pos hc hJ

end Consecutive.Rank
end
end
end FileRankGrid
