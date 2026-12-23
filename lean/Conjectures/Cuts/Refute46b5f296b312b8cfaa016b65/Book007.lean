import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book003
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book005
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Option
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Raw

variable {K S I : Type} [Field K] [Fintype S]

abbrev Local (A B : Raw K S) := (s : S) → B.leg s → A.leg s → K

def applyLocal (A : Raw K S) {B : Raw K S} (L : Local A B) (x : ∀ s, B.leg s) : K :=
  ∑ i : A.term, ∏ s, ∑ y : A.leg s, L s (x s) y * A.factor i s y

theorem applyLocal_add (A B C : Raw K S) (L : Local (A + B) C) (x : ∀ s, C.leg s) :
    (A + B).applyLocal L x =
      A.applyLocal (fun s u y => L s u (.inl y)) x +
      B.applyLocal (fun s u y => L s u (.inr y)) x := by
  change (∑ i : A.term ⊕ B.term, ∏ s, ∑ y : A.leg s ⊕ B.leg s,
    L s (x s) y * (A + B).factor i s y) = _
  simp only [Fintype.sum_sum_type]
  change
    (∑ i, ∏ s, ((∑ y, L s (x s) (.inl y) * A.factor i s y) +
      ∑ y : B.leg s, L s (x s) (.inr y) * 0)) +
    (∑ i, ∏ s, ((∑ y : A.leg s, L s (x s) (.inl y) * 0) +
      ∑ y, L s (x s) (.inr y) * B.factor i s y)) = _
  simp only [mul_zero, Finset.sum_const_zero, zero_add, add_zero, applyLocal]

private theorem sum_maps (A : I → Raw K S) (B : Raw K S) (s : Finset I) :
    ∃ C : Raw K S, Tensor.ofRaw C = ∑ i ∈ s, Tensor.ofRaw (A i) ∧
    (∀ L : Local C B, ∃ M : ∀ i, Local (A i) B,
      ∀ x, C.applyLocal L x = ∑ i ∈ s, (A i).applyLocal (M i) x) ∧
    (∀ M : ∀ i, Local (A i) B, ∃ L : Local C B,
      ∀ x, C.applyLocal L x = ∑ i ∈ s, (A i).applyLocal (M i) x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e (L : Local 0 B) (x : ∀ s, B.leg s) : (0 : Raw K S).applyLocal L x = 0 :=
      Finset.sum_eq_zero fun i _ => Empty.elim i
    exact ⟨0, rfl, fun L => ⟨fun _ _ _ _ => 0, e L⟩, fun _ => ⟨fun _ _ _ => 0, e _⟩⟩
  | @insert i s hi ih =>
    obtain ⟨C, he, hl, hr⟩ := ih
    refine ⟨A i + C, by rw [Finset.sum_insert hi, Tensor.ofRaw_add, he], ?_, ?_⟩
    · intro L
      obtain ⟨M, hM⟩ := hl fun s u y => L s u (.inr y)
      refine ⟨Function.update M i (fun s u y => L s u (.inl y)), fun x => ?_⟩
      rw [applyLocal_add, hM, Finset.sum_insert hi, Function.update_self]
      refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    · intro M
      obtain ⟨L, hL⟩ := hr M
      refine ⟨fun s u => Sum.elim (M i s u) (L s u), fun x => ?_⟩
      rw [applyLocal_add, Finset.sum_insert hi]
      exact congrArg _ (hL x)

theorem restriction_sum_iff (A : I → Raw K S) (B : Raw K S) (s : Finset I) :
    Tensor.ofRaw B ≤ ∑ i ∈ s, Tensor.ofRaw (A i) ↔
      ∃ M : ∀ i, Local (A i) B, ∀ x, B.coeff x = ∑ i ∈ s, (A i).applyLocal (M i) x := by
  obtain ⟨C, he, hl, hr⟩ := sum_maps A B s
  rw [← he, Tensor.ofRaw_le]
  constructor
  · rintro ⟨L, hL⟩
    obtain ⟨M, hM⟩ := hl L
    exact ⟨M, fun x => (hL x).trans (hM x)⟩
  · rintro ⟨M, hM⟩
    obtain ⟨L, hL⟩ := hr M
    exact ⟨L, fun x => (hM x).trans (hL x).symm⟩

end OAI.LinearAlgebra.MatrixExponent.Spectral.Raw
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S E X Y : Type} [Field K] [Fintype S]

private theorem signals_relabel [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (f : S → X → X) (g : S → Y → Y) (e : X ≃ Y) (h : ∀ v x, e (f v x) = g v (e x)) :
    signals K f = signals K g := by
  apply ofRaw_eq
  refine Raw.relabel e (fun _ => e) (fun i v x => ?_)
  change (if x = f v i then (1 : K) else 0) = if e x = g v (e i) then 1 else 0
  simp only [← h, e.injective.eq_iff]

private def separate (E : Type) : (Option E → Bool) ≃ Fin 2 × (E → Bool) where
  toFun x := (finTwoEquiv.symm (x none), fun e => x (some e))
  invFun x e := e.elim (finTwoEquiv x.1) x.2
  left_inv x := by funext e; cases e <;> simp
  right_inv x := by simp

variable [DecidableEq S]

def mask (D : E → S × S) (v : S) (x : E → Bool) (e : E) :=
  if (D e).1 = v ∨ (D e).2 = v then x e else false

theorem signals_prod [Fintype E] [DecidableEq E] (D : E → S × S) :
    signals K (mask D) =
      ∏ e, wire K (D e).1 (D e).2 2 := by
  classical
  refine Fintype.induction_empty_option
    (P := fun T => ∀ [DecidableEq T] (D : T → S × S),
      signals K (mask D) = ∏ e, wire K (D e).1 (D e).2 2)
    ?_ ?_ ?_ E D
  · intro A B _ e ih _ F
    let := Fintype.ofEquiv B e.symm
    rw [← e.prod_comp (fun j => wire K (F j).1 (F j).2 2)]
    refine (signals_relabel _ _ (e.symm.arrowCongr (Equiv.refl Bool)) ?_).trans
      (ih (fun i => F (e i)))
    intro v x
    rfl
  · intro _ F
    rw [Finset.prod_of_isEmpty]
    apply ofRaw_eq
    let e := Equiv.ofUnique (PEmpty → Bool) Unit
    refine Raw.relabel e (fun _ => e) (fun i v x => ?_)
    change (if x = mask F v i then (1 : K) else 0) = 1
    rw [ite_eq_left (Subsingleton.elim _ _)]
  · intro A _ ih _ F
    rw [Fintype.prod_option, ← ih (fun i => F (some i)),
      ← signals_wire, ← signals_mul]
    apply signals_relabel _ _ (separate A)
    intro v x
    apply Prod.ext
    · change finTwoEquiv.symm (mask F v x none) = Raw.port _ v (finTwoEquiv.symm (x none))
      simp only [mask, Raw.port, Finset.mem_insert, Finset.mem_singleton,
        eq_comm (a := v)]
      split <;> rfl
    · rfl

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

open Classical

variable {K S E I : Type} [Field K] [Fintype S] [DecidableEq S] [Fintype E]

private def expose (D : E → S × S) (v : S) (x y : E → Bool) (e : E) : Bool :=
  if (D e).1 = v then x e else if (D e).2 = v then y e else false

private def graph (K : Type) [Field K] (D : E → S × S) : Raw K S :=
  ⟨fun _ => E → Bool, E → Bool, fun i s x => if x = mask D s i then 1 else 0⟩

private theorem graph_coeff (D : E → S × S) (hd : ∀ e, (D e).1 ≠ (D e).2)
    (x y : E → Bool) :
    (graph K D).coeff (fun v => expose D v x y) = if x = y then 1 else 0 := by
  change (∑ i : E → Bool, ∏ v, if expose D v x y = mask D v i then (1 : K) else 0) = _
  rw [Fintype.sum_eq_single x]
  · by_cases h : x = y
    · subst y
      rw [ite_eq_left rfl]
      apply Finset.prod_eq_one
      intro v _
      apply ite_eq_left
      funext e
      by_cases ha : (D e).1 = v <;> simp [mask, expose, ha]
    · rw [ite_eq_right h]
      obtain ⟨e, he⟩ := Function.ne_iff.mp h
      apply Finset.prod_eq_zero (Finset.mem_univ (D e).2)
      apply ite_eq_right
      intro eq
      exact he (by simpa [expose, mask, hd e] using (congrFun eq e).symm)
  · intro i hi
    obtain ⟨e, he⟩ := Function.ne_iff.mp hi
    apply Finset.prod_eq_zero (Finset.mem_univ (D e).1)
    apply ite_eq_right
    intro eq
    exact he (by simpa [expose, mask] using (congrFun eq e).symm)

variable {J : I → Type} [Fintype I] [∀ i, Fintype (J i)]

private theorem packet_of_graph (D : E → S × S) (hd : ∀ e, (D e).1 ≠ (D e).2)
    (W : (i : I) → J i → S × S)
    (h : ofRaw (graph K D) ≤ ∑ i, ofRaw (graph K (W i))) :
    Packet K D W := by
  obtain ⟨L, hL⟩ := (Raw.restriction_sum_iff (fun i => graph K (W i)) (graph K D) Finset.univ).mp h
  change (i : I) → S → (E → Bool) → (J i → Bool) → K at L
  refine ⟨fun i v x y u => L i v (expose D v x y) (mask (W i) v u), ?_, ?_⟩
  · intro i v x y u x' y' u' hx hy hu
    apply congrArg₂ (L i v)
    · funext e
      unfold expose
      split
      · exact hx _ ‹_›
      split
      · exact hy _ ‹_›
      · rfl
    · funext e
      unfold mask
      split
      · exact hu _ ‹_›
      · rfl
  · intro x y
    refine (graph_coeff D hd x y).symm.trans ((hL _).trans ?_)
    change (∑ i, ∑ u : J i → Bool, ∏ v, ∑ z, L i v (expose D v x y) z *
      if z = mask (W i) v u then 1 else 0) = _
    simp [mul_ite]

theorem packet_of_restriction (D : E → S × S) (hd : ∀ e, (D e).1 ≠ (D e).2)
    (W : (i : I) → J i → S × S)
    (h : (∏ e, wire K (D e).1 (D e).2 2) ≤ ∑ i, ∏ e, wire K (W i e).1 (W i e).2 2) :
    Packet K D W := by
  apply packet_of_graph D hd W
  have eq {A : Type} [Fintype A] (P : A → S × S) :
      ofRaw (graph K P) = ∏ e, wire K (P e).1 (P e).2 2 := signals_prod P
  simpa only [eq] using h

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Packet

open Classical Finset

variable {K S E X Y : Type} [Field K] [Fintype S] [Fintype E] [Fintype X] [Fintype Y]

private def fill (b : E → S) (v : S) (x : {e // b e = v} → Bool) (e : E) :=
  if h : b e = v then x ⟨e, h⟩ else false

private theorem contract (b : E → S) (f : S → (E → Bool) → K)
    (loc : ∀ v x y, (∀ e, b e = v → x e = y e) → f v x = f v y) :
    (∏ v, ∑ z, f v (fill b v z)) = ∑ z, ∏ v, f v z := by
  let e : (E → Bool) ≃ (∀ v, {j // b j = v} → Bool) :=
    ((Equiv.sigmaFiberEquiv b).symm.arrowCongr (Equiv.refl _)).trans
      (Equiv.piCurry fun v (_ : {j // b j = v}) => Bool)
  rw [Fintype.prod_sum, ← e.sum_comp]
  apply sum_congr rfl
  intro z _
  exact prod_congr rfl fun v _ => loc _ _ _ (fun i hi => by rw [fill, dite_eq_left hi]; rfl)

def Rule.series {a b c : E → S} {W : X → S × S} {U : Y → S × S}
    (hf : Rule K (fun e => (a e, b e)) (fun _ : Unit => W))
    (hg : Rule K (fun e => (b e, c e)) (fun _ : Unit => U)) :
    Rule K (fun e => (a e, c e)) (fun _ : Unit => Sum.elim W U) := by
  obtain ⟨f, lf, sf⟩ := hf
  obtain ⟨g, lg, sg⟩ := hg
  let L (x y : E → Bool) (u : X ⊕ Y → Bool) (v : S) (z : E → Bool) :=
    f () v x z (u ∘ Sum.inl) * g () v z y (u ∘ Sum.inr)
  have loc x y u v z z' (hz : ∀ e, b e = v → z e = z' e) : L x y u v z = L x y u v z' :=
    congrArg₂ (· * ·)
      (lf _ _ _ _ _ _ _ _ (fun _ _ => rfl) hz (fun _ _ => rfl))
      (lg _ _ _ _ _ _ _ _ hz (fun _ _ => rfl) (fun _ _ => rfl))
  refine ⟨fun _ v x y u => ∑ z, L x y u v (fill b v z), ?_, ?_⟩
  · intro _ v x y u x' y' u' hx hy hu
    refine sum_congr rfl fun z _ => congrArg₂ (· * ·) ?_ ?_
    · exact lf _ _ _ _ _ _ _ _ hx (fun _ _ => rfl) (fun e h => hu (.inl e) h)
    · exact lg _ _ _ _ _ _ _ _ (fun _ _ => rfl) hy (fun e h => hu (.inr e) h)
  · intro x y
    simp only [Fintype.sum_unique] at sf sg ⊢
    simp_rw [contract b _ (loc x y _)]
    rw [sum_comm]
    have expand (z : E → Bool) :
        (∑ u, ∏ v, L x y u v z) =
          (if x = z then (1 : K) else 0) * (if z = y then 1 else 0) := by
      rw [sf x z, sg z y, sum_mul_sum,
        ← (Equiv.sumArrowEquivProdArrow X Y Bool).symm.sum_comp, Fintype.sum_prod_type]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro w _
      rw [← prod_mul_distrib]
      rfl
    calc
      _ = ∑ z, (if x = z then (1 : K) else 0) * (if z = y then 1 else 0) := by simp
      _ = _ := by
        apply sum_congr rfl
        intro z _
        exact (expand z).symm.trans (sum_congr (by ext; simp) (fun _ _ => rfl))

def Rule.path (K : Type) [Field K] (D : ℕ → E → S) (n : ℕ) :
    Rule K (fun e => (D 0 e, D n e))
      (fun _ : Unit => fun q : Fin n × E => (D q.1.val q.2, D (q.1.val + 1) q.2)) := by
  let left (x : E → Bool) (u : Fin n × E → Bool) : Fin (n + 1) → E → Bool :=
    Fin.cons x (Function.curry u)
  let right (y : E → Bool) (u : Fin n × E → Bool) : Fin (n + 1) → E → Bool :=
    Fin.snoc (Function.curry u) y
  let ok v x y u := ∀ (i : Fin (n + 1)) e, D i.val e = v → left x u i e = right y u i e
  refine ⟨fun _ v x y u => if ok v x y u then 1 else 0, ?_, ?_⟩
  · intro _ v x y u x' y' u' hx hy hu
    have hl (i : Fin (n + 1)) e (he : D i.val e = v) : left x u i e = left x' u' i e := by
      induction i using Fin.cases with
      | zero => exact hx e he
      | succ i => simpa [left] using hu (i, e) (.inr he)
    have hr (i : Fin (n + 1)) e (he : D i.val e = v) : right y u i e = right y' u' i e := by
      induction i using Fin.lastCases with
      | last => simpa [right] using hy e he
      | cast i => simpa [right] using hu (i, e) (.inl he)
    have he : ok v x y u ↔ ok v x' y' u' :=
      ⟨fun h i e hi => (hl i e hi).symm.trans ((h i e hi).trans (hr i e hi)),
       fun h i e hi => (hl i e hi).trans ((h i e hi).trans (hr i e hi).symm)⟩
    simp only [he]
  · intro x y
    let z (p : Fin n × E) := x p.2
    have unique (u : Fin n × E → Bool) (hu : ∀ v, ok v x y u) : x = y ∧ u = z := by
      have eq (i : Fin (n + 1)) e : left x u i e = right y u i e := hu _ i e rfl
      have same (i : Fin (n + 1)) e : left x u i e = x e := by
        induction i using Fin.induction with
        | zero => rfl
        | succ i ih => simpa [left, right] using (eq i.castSucc e).symm.trans ih
      constructor
      · funext e
        simpa [right] using ((same (Fin.last n) e).symm.trans (eq (Fin.last n) e))
      · funext ⟨i, e⟩
        simpa [left, z] using same i.succ e
    have zero (u : Fin n × E → Bool) (hu : ¬(x = y ∧ u = z)) :
        (∏ v, if ok v x y u then (1 : K) else 0) = 0 := by
      obtain ⟨v, hv⟩ := not_forall.mp (fun h => hu (unique u h))
      exact prod_eq_zero (mem_univ v) (ite_eq_right hv)
    simp only [Fintype.sum_unique]
    rw [sum_eq_single z]
    rotate_left
    · exact fun u _ hu => zero u (fun h => hu h.2)
    · simp
    by_cases he : x = y
    · subst y
      have hl (i : Fin (n + 1)) e : left x z i e = x e := by
        induction i using Fin.cases <;> simp [left, z]
      have hr (i : Fin (n + 1)) e : right x z i e = x e := by
        induction i using Fin.lastCases <;> simp [right, z]
      simp [ok, hl, hr]
    · rw [ite_eq_right he, zero z (fun h => he h.1)]

theorem series {a b c : E → S} {W : X → S × S} {U : Y → S × S}
    (hf : Packet K (fun e => (a e, b e)) (fun _ : Unit => W))
    (hg : Packet K (fun e => (b e, c e)) (fun _ : Unit => U)) :
    Packet K (fun e => (a e, c e)) (fun _ : Unit => Sum.elim W U) :=
  (Rule.series hf.rule hg.rule).packet

theorem path (K : Type) [Field K] (D : ℕ → E → S) (n : ℕ) :
    Packet K (fun e => (D 0 e, D n e))
      (fun _ : Unit => fun q : Fin n × E => (D q.1.val q.2, D (q.1.val + 1) q.2)) :=
  (Rule.path K D n).packet

end OAI.LinearAlgebra.MatrixExponent.Spectral.Packet
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Packet

open Classical

variable {K S U E Z I : Type} {J : I → Type} [Field K]

def together (D : E → S × S) (L : Z → U × U) : E ⊕ Z → (S ⊕ U) × (S ⊕ U)
  | .inl e => (.inl (D e).1, .inl (D e).2)
  | .inr e => (.inr (L e).1, .inr (L e).2)

variable [Fintype Z]

def checkAt (K : Type) [Field K] (l : Z → U) (v : U) (x u : Z → Bool) : K :=
  if ∀ e, l e = v → x e = u e then 1 else 0

private theorem check_congr {l : Z → U} {v : U} {x y u w : Z → Bool}
    (hx : ∀ e, l e = v → x e = y e) (hu : ∀ e, l e = v → u e = w e) :
    checkAt K l v x u = checkAt K l v y w := by
  have he : (∀ e, l e = v → x e = u e) ↔ (∀ e, l e = v → y e = w e) := by
    constructor <;> intro h e hv
    · rw [← hx e hv, ← hu e hv, h e hv]
    · rw [hx e hv, hu e hv, h e hv]
  simp only [checkAt, he]

variable [Fintype U]

private theorem check_prod (l : Z → U) (x u : Z → Bool) :
    (∏ v, checkAt K l v x u) = if x = u then 1 else 0 := by
  by_cases h : x = u
  · simp [checkAt, h]
  obtain ⟨e, he⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h]
  exact Finset.prod_eq_zero (Finset.mem_univ (l e)) (ite_eq_right (fun h => he (h e rfl)))

variable [Fintype S] [Fintype E] [Fintype I] [∀ i, Fintype (J i)]
  {D : E → S × S} {W : (i : I) → J i → S × S}

def Rule.reindex (h : Rule K D W) (e : Z ≃ E) : Rule K (D ∘ e) W := by
  let f := h.entry
  have hl := h.local'
  have hi := h.eval
  refine ⟨fun i v x y u => f i v (x ∘ e.symm) (y ∘ e.symm) u, ?_, ?_⟩
  · intro i v x y u x' y' u' hx hy hu
    exact hl i v _ _ _ _ _ _ (fun j hj => hx _ (by simpa using hj))
      (fun j hj => hy _ (by simpa using hj)) hu
  · intro x y
    have he : x ∘ e.symm = y ∘ e.symm ↔ x = y :=
      (e.arrowCongr (Equiv.refl Bool)).injective.eq_iff
    simpa only [he] using hi (x ∘ e.symm) (y ∘ e.symm)

theorem reindex (h : Packet K D W) (e : Z ≃ E) : Packet K (D ∘ e) W :=
  (h.rule.reindex e).packet

def Rule.keep (h : Rule K D W) (L : Z → U × U) :
    Rule K (together D L) (fun i => together (W i) L) := by
  let f := h.entry
  have hl := h.local'
  have hi := h.eval
  let g (i : I) (v : S ⊕ U) (x y : E ⊕ Z → Bool) (u : J i ⊕ Z → Bool) :=
    Sum.elim (fun s => f i s (x ∘ Sum.inl) (y ∘ Sum.inl) (u ∘ Sum.inl))
      (fun s => checkAt K (fun e => (L e).1) s (x ∘ Sum.inr) (u ∘ Sum.inr) *
        checkAt K (fun e => (L e).2) s (y ∘ Sum.inr) (u ∘ Sum.inr)) v
  refine ⟨g, ?_, ?_⟩
  · intro i v x y u x' y' u' hx hy hu
    cases v with
    | inl s =>
      exact hl i s _ _ _ _ _ _ (fun e he => hx (.inl e) (congrArg Sum.inl he))
        (fun e he => hy (.inl e) (congrArg Sum.inl he))
        (fun e he => hu (.inl e) (he.imp (congrArg Sum.inl) (congrArg Sum.inl)))
    | inr s =>
      apply congrArg₂ (· * ·)
      · exact check_congr (fun e he => hx (.inr e) (congrArg Sum.inr he))
          (fun e he => hu (.inr e) (.inl (congrArg Sum.inr he)))
      · exact check_congr (fun e he => hy (.inr e) (congrArg Sum.inr he))
          (fun e he => hu (.inr e) (.inr (congrArg Sum.inr he)))
  · intro x y
    have he : x = y ↔ x ∘ Sum.inl = y ∘ Sum.inl ∧ x ∘ Sum.inr = y ∘ Sum.inr :=
      (Equiv.sumArrowEquivProdArrow E Z Bool).injective.eq_iff.symm.trans Prod.ext_iff
    have delta : (if x = y then (1 : K) else 0) =
        (if x ∘ Sum.inl = y ∘ Sum.inl then 1 else 0) *
        (if x ∘ Sum.inr = y ∘ Sum.inr then 1 else 0) := by
      simp only [he, ite_and, ite_mul, one_mul, zero_mul]
    rw [delta, hi, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    let : DecidableEq (J i ⊕ Z) := Classical.decEq _
    rw [← (Equiv.sumArrowEquivProdArrow (J i) Z Bool).symm.sum_comp, Fintype.sum_prod_type,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    simp only [Fintype.prod_sum_type, g, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib,
      check_prod]
    change _ = ∑ w : Z → Bool, (∏ s, f i s (x ∘ Sum.inl) (y ∘ Sum.inl) u) *
      ((if x ∘ Sum.inr = w then 1 else 0) * (if y ∘ Sum.inr = w then 1 else 0))
    simp only [f, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem keep (h : Packet K D W) (L : Z → U × U) :
    Packet K (together D L) (fun i => together (W i) L) :=
  (h.rule.keep L).packet

def Rule.supplies_equiv {C : I → Type} [∀ i, Fintype (C i)]
    (h : Rule K D W) (e : ∀ i, C i ≃ J i) :
    Rule K D (fun i => W i ∘ e i) := by
  let f := h.entry
  have loc := h.local'
  have eval := h.eval
  refine ⟨fun i v x y z => f i v x y (z ∘ (e i).symm), ?_, ?_⟩
  · intro i v x y z x' y' z' hx hy hz
    exact loc i v _ _ _ _ _ _ hx hy (fun b hb => hz ((e i).symm b) (by simpa using hb))
  · intro x y
    rw [eval]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ((e i).arrowCongr (Equiv.refl Bool)).sum_comp]
    rfl

theorem supplies_equiv {C : I → Type} [∀ i, Fintype (C i)]
    (h : Packet K D W) (e : ∀ i, C i ≃ J i) :
    Packet K D (fun i => W i ∘ e i) :=
  (h.rule.supplies_equiv e).packet

end OAI.LinearAlgebra.MatrixExponent.Spectral.Packet
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Packet

open Classical

variable {K : Type} [Field K]

def Rule.place {S U E I : Type} {J : I → Type}
    [Fintype S] [Fintype U] [Fintype E] [Fintype I] [∀ i, Fintype (J i)]
    {D : E → S × S} {W : (i : I) → J i → S × S}
    (h : Rule K D W) (g : S → U) :
    Rule K (fun e => (g (D e).1, g (D e).2)) (fun i e => (g (W i e).1, g (W i e).2)) := by
  obtain ⟨f, hloc, hid⟩ := h
  refine ⟨fun i v x y u => ∏ w ∈ Finset.univ.filter (fun w => g w = v), f i w x y u, ?_, ?_⟩
  · intro i v x y u x' y' u' hx hy hu
    apply Finset.prod_congr rfl
    intro w hw
    have he := (Finset.mem_filter.mp hw).2
    exact hloc i w _ _ _ _ _ _
      (fun e h => hx e ((congrArg g h).trans he))
      (fun e h => hy e ((congrArg g h).trans he))
      (fun e h => hu e (h.imp (fun h => (congrArg g h).trans he) (fun h => (congrArg g h).trans he)))
  · intro x y
    rw [hid x y]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro u _
    exact (Finset.prod_fiberwise Finset.univ g (fun v => f i v x y u)).symm

theorem place {S U E I : Type} {J : I → Type}
    [Fintype S] [Fintype U] [Fintype E] [Fintype I] [∀ i, Fintype (J i)]
    {D : E → S × S} {W : (i : I) → J i → S × S}
    (h : Packet K D W) (g : S → U) :
    Packet K (fun e => (g (D e).1, g (D e).2)) (fun i e => (g (W i e).1, g (W i e).2)) :=
  (h.rule.place g).packet

variable {A : Type} {S E I : A → Type} {J : (a : A) → I a → Type}

def parallelDemand (D : (a : A) → E a → S a × S a) (e : Sigma E) : Sigma S × Sigma S :=
  (⟨e.1, (D e.1 e.2).1⟩, ⟨e.1, (D e.1 e.2).2⟩)

def parallelSupply (W : (a : A) → (i : I a) → J a i → S a × S a)
    (i : ∀ a, I a) (e : Sigma (fun a => J a (i a))) : Sigma S × Sigma S :=
  parallelDemand (fun a => W a (i a)) e

private def parts (E : A → Type) : (Sigma E → Bool) ≃ ((a : A) → E a → Bool) where
  toFun x a e := x ⟨a, e⟩
  invFun x e := x e.1 e.2
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype A] [DecidableEq A] [∀ a, Fintype (S a)] [∀ a, Fintype (E a)]
  [∀ a, Fintype (I a)] [∀ a i, Fintype (J a i)]

def Rule.parallel {D : (a : A) → E a → S a × S a}
    {W : (a : A) → (i : I a) → J a i → S a × S a}
    (h : ∀ a, Rule K (D a) (W a)) : Rule K (parallelDemand D) (parallelSupply W) := by
  let f a := (h a).entry
  have hloc a := (h a).local'
  have hid a := (h a).eval
  refine ⟨fun i v x y u =>
    f v.1 (i v.1) v.2 (parts E x v.1) (parts E y v.1) (parts _ u v.1), ?_, ?_⟩
  · rintro i ⟨a, v⟩ x y u x' y' u' hx hy hu
    apply hloc
    · intro e he
      exact hx ⟨a, e⟩ (congrArg (Sigma.mk a) he)
    · intro e he
      exact hy ⟨a, e⟩ (congrArg (Sigma.mk a) he)
    · intro e he
      exact hu ⟨a, e⟩ (he.imp (congrArg (Sigma.mk a)) (congrArg (Sigma.mk a)))
  · intro x y
    have delta : (if x = y then (1 : K) else 0) =
        ∏ a, if parts E x a = parts E y a then 1 else 0 := by
      by_cases he : x = y
      · simp [he]
      · rw [ite_eq_right he]
        obtain ⟨a, ha⟩ := Function.ne_iff.mp ((parts E).injective.ne he)
        exact (Finset.prod_eq_zero (Finset.mem_univ a) (ite_eq_right ha)).symm
    rw [delta]
    simp_rw [hid]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.prod_sum, ← (parts (fun a => J a (i a))).sum_comp]
    refine Finset.sum_congr (by ext; simp) ?_
    intro u _
    rw [Fintype.prod_sigma]

theorem parallel {D : (a : A) → E a → S a × S a}
    {W : (a : A) → (i : I a) → J a i → S a × S a}
    (h : ∀ a, Packet K (D a) (W a)) : Packet K (parallelDemand D) (parallelSupply W) :=
  (Rule.parallel (fun a => (h a).rule)).packet

end OAI.LinearAlgebra.MatrixExponent.Spectral.Packet
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Packet
open scoped Classical

variable {F S A B I : Type} [Field F] [Fintype S] [Fintype A] [Fintype B] [Fintype I]
  {J : I → Type} [∀ i, Fintype (J i)] {D : A → S × S} {W : (i : I) → J i → S × S}

def Rule.select (h : Rule F D W) (e : B ↪ A) : Rule F (fun a => D (e a)) W := by
  let fill (x : B → Bool) (a : A) := if ha : ∃ b, e b = a then x ha.choose else false
  have read (x : B → Bool) (b : B) : fill x (e b) = x b := by
    have hh : ∃ c, e c = e b := ⟨b, rfl⟩
    simp only [fill, dite_eq_left hh, e.injective hh.choose_spec]
  have inj : Function.Injective fill := by
    intro x y eq
    funext b
    simpa only [read] using congrFun eq (e b)
  have same (x y : B → Bool) (a : A) (hx : ∀ b, e b = a → x b = y b) :
      fill x a = fill y a := by
    unfold fill
    split
    · rename_i ha
      exact hx _ ha.choose_spec
    · rfl
  obtain ⟨f, loc, eval⟩ := h
  refine ⟨fun i v x y => f i v (fill x) (fill y), ?_, ?_⟩
  · intro i v x y u x' y' u' hx hy hu
    exact loc i v _ _ _ _ _ _
      (fun a ha => same _ _ _ (fun b hb => hx b (by simp only [hb, ha])))
      (fun a ha => same _ _ _ (fun b hb => hy b (by simp only [hb, ha]))) hu
  · intro x y
    simpa only [inj.eq_iff] using eval (fill x) (fill y)

def Rule.parallel_one {S E J : A → Type} [∀ a, Fintype (S a)]
    [∀ a, Fintype (E a)] [∀ a, Fintype (J a)]
    {D : (a : A) → E a → S a × S a} {W : (a : A) → J a → S a × S a}
    (h : ∀ a, Rule F (D a) (fun _ : Unit => W a)) :
    Rule F (parallelDemand D) (fun _ : Unit => parallelDemand W) := by
  obtain ⟨f, loc, eval⟩ := Rule.parallel h
  refine ⟨fun _ => f default, fun _ => loc default, fun x y => ?_⟩
  simpa only [Fintype.sum_unique] using eval x y

def Rule.reverse (h : Rule F D W) : Rule F (fun a => ((D a).2, (D a).1)) W := by
  obtain ⟨f, loc, eval⟩ := h
  exact ⟨fun i v x y => f i v y x,
    fun i v _ _ _ _ _ _ hx hy hu => loc i v _ _ _ _ _ _ hy hx hu,
    fun x y => by simpa only [eq_comm (a := y)] using eval y x⟩

def Rule.join_outputs {a b : A × Bool → S} {W : B → S × S}
    (h : Rule F (fun e => (a e, b e)) (fun _ : Unit => W)) :
    Rule F (fun e => (a (e, false), a (e, true)))
      (fun _ : Unit => Sum.elim W (fun e => (b (e, false), b (e, true)))) := by
  obtain ⟨f, loc, eval⟩ := h
  let pair (x y : A → Bool) (q : A × Bool) := if q.2 then y q.1 else x q.1
  have eq (x y z : A → Bool) : pair x y = z ∘ Prod.fst ↔ x = z ∧ y = z := by
    refine ⟨fun he => ⟨funext fun e => congrFun he (e, false), funext fun e => congrFun he (e, true)⟩, ?_⟩
    rintro ⟨rfl, rfl⟩
    funext ⟨e, t⟩
    cases t <;> rfl
  refine ⟨fun _ v x y z => f () v (pair x y) (fun e => z (.inr e.1)) (z ∘ Sum.inl), ?_, ?_⟩
  · intro _ v x y z x' y' z' hx hy hz
    apply loc
    · rintro ⟨e, _|_⟩ he
      · exact hx _ he
      · exact hy _ he
    · rintro ⟨e, _|_⟩ he
      · exact hz (.inr e) (.inl he)
      · exact hz (.inr e) (.inr he)
    · exact fun e he => hz (.inl e) he
  · intro x y
    simp only [Fintype.sum_unique]
    trans ∑ z : B ⊕ A → Bool, ∏ v, f () v (pair x y) (fun e => z (.inr e.1)) (z ∘ Sum.inl)
    swap
    · exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
    rw [← (Equiv.sumArrowEquivProdArrow B A Bool).symm.sum_comp,
      Fintype.sum_prod_type, Finset.sum_comm]
    change _ = ∑ z : A → Bool, ∑ u : B → Bool, ∏ v, f () v (pair x y) (z ∘ Prod.fst) u
    simp only [Fintype.sum_unique] at eval
    simp_rw [← eval, eq, ite_and]
    simp [eq_comm]

def Rule.supply_equiv {C : Type} [Fintype C] {W : B → S × S}
    (h : Rule F D (fun _ : Unit => W)) (e : C ≃ B) :
    Rule F D (fun _ : Unit => W ∘ e) :=
  h.supplies_equiv (fun _ => e)

def Rule.bundle {W : B → S × S} (h : Rule F D (fun _ : Unit => W)) (b : ℕ) :
    Rule F (fun a : A × Fin b => D a.1) (fun _ : Unit => fun z : B × Fin b => W z.1) := by
  let read (C : Type) (x : C × Fin b → Bool) (i : Fin b) (j : C) := x (j, i)
  refine ⟨fun _ v x y u => ∏ i : Fin b, h.entry () v (read _ x i) (read _ y i) (read _ u i),
    ?_, ?_⟩
  · intro _ v x y u x' y' u' hx hy hu
    apply Finset.prod_congr rfl
    exact fun i _ => h.local' _ _ _ _ _ _ _ _
      (fun t ht => hx (t, i) ht) (fun t ht => hy (t, i) ht) (fun t ht => hu (t, i) ht)
  · intro x y
    let e : (B × Fin b → Bool) ≃ (Fin b → B → Bool) :=
      ((Equiv.prodComm _ _).arrowCongr (.refl _)).trans (Equiv.curry _ _ _)
    have delta : (if x = y then (1 : F) else 0) =
        ∏ i, if read _ x i = read _ y i then (1 : F) else 0 := by
      by_cases he : x = y
      · simp [he]
      · rw [ite_eq_right he]
        obtain ⟨⟨t, i⟩, hi⟩ := Function.ne_iff.mp he
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (fun he => hi (congrFun he t)))
    simp only [Fintype.sum_unique]
    rw [delta]
    simp_rw [h.eval, Fintype.sum_unique]
    rw [Fintype.prod_sum, ← e.sum_comp]
    refine Finset.sum_congr (by ext; simp) (fun z _ => ?_)
    rw [Finset.prod_comm]
    rfl

theorem select (h : Packet F D W) (e : B ↪ A) : Packet F (fun a => D (e a)) W :=
  (Rule.select h.rule e).packet

theorem parallel_one {S E J : A → Type} [∀ a, Fintype (S a)]
    [∀ a, Fintype (E a)] [∀ a, Fintype (J a)]
    {D : (a : A) → E a → S a × S a} {W : (a : A) → J a → S a × S a}
    (h : ∀ a, Packet F (D a) (fun _ : Unit => W a)) :
    Packet F (parallelDemand D) (fun _ : Unit => parallelDemand W) :=
  (Rule.parallel_one (fun i => (h i).rule)).packet

theorem reverse (h : Packet F D W) : Packet F (fun a => ((D a).2, (D a).1)) W :=
  (Rule.reverse h.rule).packet

theorem join_outputs {a b : A × Bool → S} {W : B → S × S}
    (h : Packet F (fun e => (a e, b e)) (fun _ : Unit => W)) :
    Packet F (fun e => (a (e, false), a (e, true)))
      (fun _ : Unit => Sum.elim W (fun e => (b (e, false), b (e, true)))) :=
  (Rule.join_outputs h.rule).packet

theorem supply_equiv {C : Type} [Fintype C] {W : B → S × S}
    (h : Packet F D (fun _ : Unit => W)) (e : C ≃ B) :
    Packet F D (fun _ : Unit => W ∘ e) :=
  (Rule.supply_equiv h.rule e).packet

theorem bundle {W : B → S × S} (h : Packet F D (fun _ : Unit => W)) (b : ℕ) :
    Packet F (fun a : A × Fin b => D a.1) (fun _ : Unit => fun z : B × Fin b => W z.1) :=
  (Rule.bundle h.rule b).packet

end OAI.LinearAlgebra.MatrixExponent.Spectral.Packet
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Packet
open Classical Finset

variable {K S E X Y : Type} [Field K] [Fintype S] [Fintype E] [Fintype X] [Fintype Y]

def Rule.partition (G : E → Prop) [DecidablePred G]
    (D : E → S × S) {W : X → S × S} {U : Y → S × S}
    (hf : Rule K (fun e : {i // G i} => D e.1) (fun _ : Unit => W))
    (hg : Rule K (fun e : {i // ¬ G i} => D e.1) (fun _ : Unit => U)) :
    Rule K D (fun _ : Unit => Sum.elim W U) := by
  obtain ⟨f, lf, sf⟩ := hf
  obtain ⟨g, lg, sg⟩ := hg
  let lo (x : E → Bool) (i : {i // G i}) := x i
  let hi (x : E → Bool) (i : {i // ¬G i}) := x i
  refine ⟨fun _ v x y u => f () v (lo x) (lo y) (u ∘ Sum.inl) *
    g () v (hi x) (hi y) (u ∘ Sum.inr), ?_, ?_⟩
  · intro _ v x y u x' y' u' hx hy hu
    refine congrArg₂ (· * ·) ?_ ?_
    · exact lf _ _ _ _ _ _ _ _ (fun e h => hx e.1 h) (fun e h => hy e.1 h) (fun e h => hu (.inl e) h)
    · exact lg _ _ _ _ _ _ _ _ (fun e h => hx e.1 h) (fun e h => hy e.1 h) (fun e h => hu (.inr e) h)
  · intro x y
    have eq : x = y ↔ lo x = lo y ∧ hi x = hi y := by
      refine ⟨fun h => ⟨congrArg lo h, congrArg hi h⟩, ?_⟩
      rintro ⟨hl, hr⟩
      funext e
      by_cases he : G e
      · exact congrFun hl ⟨e, he⟩
      · exact congrFun hr ⟨e, he⟩
    have delta : (if x = y then (1 : K) else 0) =
        (if lo x = lo y then (1 : K) else 0) * (if hi x = hi y then (1 : K) else 0) := by
      simp only [eq, ite_and, ite_mul, one_mul, zero_mul]
    simp only [Fintype.sum_unique] at sf sg ⊢
    rw [delta, sf, sg, sum_mul_sum]
    let H (z : X ⊕ Y → Bool) := ∏ v, f () v (lo x) (lo y) (z ∘ Sum.inl) *
      g () v (hi x) (hi y) (z ∘ Sum.inr)
    trans ∑ z, H z
    swap
    · exact sum_congr (by ext; simp) (fun _ _ => rfl)
    rw [← (Equiv.sumArrowEquivProdArrow X Y Bool).symm.sum_comp, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro w _
    rw [← prod_mul_distrib]
    rfl

theorem partition (G : E → Prop) [DecidablePred G]
    (D : E → S × S) {W : X → S × S} {U : Y → S × S}
    (hf : Packet K (fun e : {i // G i} => D e.1) (fun _ : Unit => W))
    (hg : Packet K (fun e : {i // ¬ G i} => D e.1) (fun _ : Unit => U)) :
    Packet K D (fun _ : Unit => Sum.elim W U) :=
  (Rule.partition G D hf.rule hg.rule).packet

end OAI.LinearAlgebra.MatrixExponent.Spectral.Packet
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Packet
open scoped Classical

variable {F S E I : Type} [Field F] [Fintype S] [Fintype E] [Fintype I]
  {J : I → Type} [∀ i, Fintype (J i)] {D : E → S × S} {W : (i : I) → J i → S × S}

theorem orient (h : Packet F D W) (t : E → Bool) :
    Packet F (fun e => if t e then (D e).swap else D e) W := by
  obtain ⟨f, loc, eval⟩ := h
  let p (x y : E → Bool) (e : E) := if t e then y e else x e
  have eq (x y : E → Bool) : p x y = p y x ↔ x = y := by
    refine ⟨fun he => funext fun e => ?_, fun he => by rw [he]⟩
    have := congrFun he e
    cases ht : t e
    · simpa only [p, ht, Bool.false_eq_true, ite_false] using this
    · simpa only [p, ht, ite_true] using this.symm
  refine ⟨fun i v x y => f i v (p x y) (p y x), ?_, fun x y => ?_⟩
  · intro i v x y u x' y' u' hx hy hu
    refine loc i v _ _ _ _ _ _ ?_ ?_ hu
    · intro e he
      cases ht : t e
      · simpa [p, ht] using hx e (by simp [ht, he])
      · simpa [p, ht] using hy e (by simp [ht, he])
    · intro e he
      cases ht : t e
      · simpa [p, ht] using hy e (by simp [ht, he])
      · simpa [p, ht] using hx e (by simp [ht, he])
  · simpa only [eq] using eval (p x y) (p y x)

end OAI.LinearAlgebra.MatrixExponent.Spectral.Packet
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S J U : Type} [Field K] [Fintype S] [Nonempty S] [Fintype J]
  (X : S → Type) [∀ s, Fintype (X s)] (T : (∀ s, X s) → K)

theorem span_le (V : J → (∀ s, X s) → K) (a : J → K) (h : ∀ x, T x = ∑ j, a j * V j x) :
    ofRaw (Raw.ofTable X T) ≤ ∑ j, ofRaw (Raw.ofTable X (V j)) := by
  classical
  let A j := Raw.ofTable X (V j)
  let w j s := if s = Classical.arbitrary S then a j else 1
  let M j (s : S) (x y : X s) := if y = x then w j s else 0
  refine (Raw.restriction_sum_iff A (Raw.ofTable X T) Finset.univ).mpr ⟨M, fun x => ?_⟩
  change (∀ s, X s) at x
  rw [Raw.coeff_ofTable, h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Raw.coeff_ofTable X (V j) x]
  change a j * (∑ i : (A j).term, ∏ s, (A j).factor i s (x s)) =
    ∑ i : (A j).term, ∏ s, ∑ y : X s, M j s (x s) y * (A j).factor i s y
  simp only [M, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.prod_mul_distrib, Finset.mul_sum]
  simp [w]

variable [DecidableEq S] [Fintype U] [DecidableEq U]

theorem separated_le (B : S → Prop) [DecidablePred B] (L R : J → (∀ s, X s) → K)
    (h : ∀ x, T x = ∑ j, L j x * R j x)
    (hL : ∀ j x y, (∀ s, B s → x s = y s) → L j x = L j y)
    (hR : ∀ j x y, (∀ s, ¬ B s → x s = y s) → R j x = R j y) (m o : U) :
    place (fun s => if B s then m else o) (ofRaw (Raw.ofTable X T)) ≤
      wire K m o (Fintype.card J) := by
  classical
  let f s := decide (B s)
  let g (b : Bool) := if b then m else o
  let A := Raw.ofTable X T
  by_cases hx : Nonempty (∀ s, X s)
  swap
  · have hz : ofRaw A = 0 := (ofRaw_eq_zero A).mpr (fun x => False.elim (hx ⟨x⟩))
    let _ : Nonempty U := ⟨m⟩
    rw [show ofRaw (Raw.ofTable X T) = 0 from hz, place_zero]
    exact zero_le _
  let fill (b : Bool) (x : (A.group f).leg b) (s : S) : X s :=
    if hs : f s = b then x ⟨s, hs⟩ else hx.some s
  let D : Raw K Bool :=
    ⟨(A.group f).leg, J, fun j b x => if b then L j (fill b x) else R j (fill b x)⟩
  have he : A.group f ≈ D := by
    refine Raw.equiv_coeff (fun _ => Equiv.refl _) fun x => ?_
    let v (s : S) : X s := x (f s) ⟨s, rfl⟩
    have hv (b : Bool) (s : S) (hs : f s = b) : v s = fill b (x b) s := by
      subst b
      unfold fill
      erw [dite_eq_left (show f s = f s from rfl)]
    rw [Raw.coeff_group]
    change A.coeff v = D.coeff x
    rw [show A.coeff v = T v from Raw.coeff_ofTable _ _ _, h]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = ∏ b : Bool, if b then L j (fill b (x b)) else R j (fill b (x b))
    rw [Fintype.prod_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact congrArg₂ (· * ·) (hL _ _ _ (fun s hs => hv _ _ (by simp [f, hs])))
      (hR _ _ _ (fun s hs => hv _ _ (by simp [f, hs])))
  have hd : place f (ofRaw A) ≤ wire K true false (Fintype.card J) := by
    rw [place_ofRaw, ofRaw_eq he, wire, show ({true, false} : Finset Bool) = Finset.univ by decide,
      shared_all]
    exact le_term_count D
  have hg := place_mono g hd
  rw [← place_comp, place_wire] at hg
  have e : g ∘ f = fun s => if B s then m else o := by ext s; simp [g, f]
  rw [e] at hg
  exact hg

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end
end

section
section

open scoped NNReal

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable (K : Type) [Field K]

def sixPair : Fin 8 → Fin 6 × Fin 6 :=
  ![(0, 2), (0, 4), (2, 4), (3, 5), (1, 2), (1, 5), (2, 5), (3, 4)]

def sixDemand : Tensor K (Fin 6) := wire K 0 1 2 * wire K 2 3 2

def sixSupply (i : Fin 8) : Tensor K (Fin 6) :=
  wire K (sixPair i).1 (sixPair i).2 2

private def edge (i : Fin 8) : Finset (Fin 6) := {(sixPair i).1, (sixPair i).2}

private theorem six_connected : (2 : Tensor K (Fin 6)) ≤ ∏ i, sixSupply K i := by
  let covered (U : Finset (Fin 8)) := shared K (U.biUnion edge) 2 ≤ ∏ i ∈ U, sixSupply K i
  have extend {U : Finset (Fin 8)} (h : covered U) (i : Fin 8) (s : Fin 6)
      (hi : i ∉ U) (hs : s ∈ edge i) (ht : s ∈ U.biUnion edge) : covered (insert i U) := by
    unfold covered
    rw [Finset.biUnion_insert, Finset.prod_insert hi]
    exact (shared_join K hs ht 2).trans (mul_le_mul_left _ _ _ h)
  have h0 : covered {0} := by simp [covered, edge, sixSupply, wire]
  have h1 := extend h0 1 0 (by decide) (by decide) (by decide)
  have h2 := extend h1 4 2 (by decide) (by decide) (by decide)
  have h3 := extend h2 5 1 (by decide) (by decide) (by decide)
  have h4 := extend h3 3 5 (by decide) (by decide) (by decide)
  unfold covered at h4
  rw [show ({3, 5, 4, 1, 0} : Finset (Fin 8)).biUnion edge = Finset.univ by decide,
    shared_all, Nat.cast_ofNat] at h4
  let : MulLeftMono (Tensor K (Fin 6)) := ⟨fun c a b h => mul_le_mul_left a b c h⟩
  exact h4.trans (Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
    (fun _ _ _ => one_le_wire K _ _ (by decide)))

private theorem six_gap (f : Tensor K (Fin 6) →+* ℝ) (hf : Monotone f) :
    ∃ i, f (sixDemand K) < f (sixSupply K i) ^ 4 := by
  by_contra! bad
  let d := dist f
  let l := (d 0 1 + d 2 3) / 4
  have edge_le (i : Fin 8) : d (sixPair i).1 (sixPair i).2 ≤ l := by
    have h := bad i
    simp only [sixDemand, sixSupply, f.map_mul, price_wire f hf _ _ (n := 2) (by decide),
      Nat.cast_ofNat, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)] at h
    have := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h
    unfold l d
    linarith
  have tri : ∀ a b c, d a c ≤ d a b + d b c := dist_triangle f hf
  have sym : ∀ a b, d a b = d b a := dist_comm f
  have ac : d 0 2 ≤ l := edge_le 0
  have am : d 0 4 ≤ l := edge_le 1
  have cm : d 2 4 ≤ l := edge_le 2
  have nd : d 5 3 ≤ l := (sym 5 3).le.trans (edge_le 3)
  have cb : d 2 1 ≤ l := (sym 2 1).le.trans (edge_le 4)
  have nb : d 5 1 ≤ l := (sym 5 1).le.trans (edge_le 5)
  have cn : d 2 5 ≤ l := edge_le 6
  have md : d 4 3 ≤ l := (sym 4 3).le.trans (edge_le 7)
  have ab : d 0 1 = 2 * l := by
    have : 4 * l = d 0 1 + d 2 3 := by unfold l; ring
    linarith [tri 0 2 1, tri 2 4 3]
  have cd : d 2 3 = 2 * l := by unfold l at ab ⊢; linarith
  have mid {a b c x} (hab : d a b = 2 * l) (h₁ : d a c ≤ l) (h₂ : d c b ≤ l)
      (h₃ : d a x ≤ l) (h₄ : d x b ≤ l) : d c x = 0 := by
    have h (z : Fin 6) (ha : d a z ≤ l) (hb : d z b ≤ l) :
        d a z = d a b / 2 ∧ d z b = d a b / 2 := by
      constructor <;> linarith [tri a z b]
    exact unique_midpoint f hf (h c h₁ h₂).1 (h c h₁ h₂).2 (h x h₃ h₄).1 (h x h₃ h₄).2
  have mn := mid cd cm md cn nd
  have mb : d 4 1 ≤ l := by linarith [tri 4 5 1]
  have h := mid ab ac cb am mb
  have hl : l = 0 := by linarith [tri 2 4 3]
  have hu (i : Fin 8) : f (sixSupply K i) = 1 := by
    have he := le_antisymm ((edge_le i).trans_eq hl) (dist_nonneg f hf _ _)
    unfold d at he
    rw [sixSupply, price_wire f hf _ _ (by decide), he, Real.rpow_zero]
  have := hf (six_connected K)
  simp only [map_ofNat, map_prod, hu, Finset.prod_const_one] at this
  norm_num at this

theorem six_site :
    ∃ (b C : ℕ) (H : Finset (Fin 8 → ℕ)), 0 < b ∧ (∀ h ∈ H, ∑ i, h i < 4 * b) ∧
      ∀ z : ℕ, 0 < z → sixDemand K ^ (b * z) ≤
        (C : Tensor K (Fin 6)) * ∑ h ∈ H, ∏ i, sixSupply K i ^ (h i * z) := by
  refine Spectrum.powered_gadget add_le_add_right mul_le_mul_left zero_le one_le exists_bound
    _ _ _ (by decide) (fun _ => one_le_wire K _ _ (by decide)) ?_ (six_connected K)
  intro g hg
  obtain ⟨i, hi⟩ := six_gap K (NNReal.toRealHom.comp g) (fun a b h => hg h)
  exact ⟨i, NNReal.coe_lt_coe.mp hi⟩

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

private theorem remove_factor {x y C : ℝ} (hy : 0 < y)
    (h : ∀ z : ℕ, 0 < z → x ^ z ≤ C * y ^ z) : x ≤ y := by
  by_contra! bad
  obtain ⟨z, hz⟩ := pow_unbounded_of_one_lt (max C 1) ((one_lt_div hy).mpr bad)
  have hz' : 0 < z := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, pow_zero] at hz
    exact not_lt_of_ge (le_max_right _ _) hz
  rw [div_pow] at hz
  exact not_lt_of_ge (h z hz') ((lt_div_iff₀ (pow_pos hy z)).mp ((le_max_left C 1).trans_lt hz))

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S]

private theorem placed_bound
    {b C : ℕ} {H : Finset (Fin 8 → ℕ)} (hbudget : ∀ h ∈ H, ∑ i, h i < 4 * b)
    (hcomp : ∀ z : ℕ, 0 < z → sixDemand K ^ (b * z) ≤
      (C : Tensor K (Fin 6)) * ∑ h ∈ H, ∏ i, sixSupply K i ^ (h i * z))
    (f : Tensor K S →+* ℝ) (hf : Monotone f) (p : Fin 6 → S) (m : ℝ) (hm : 0 ≤ m)
    (hs : ∀ i, dist f (p (sixPair i).1) (p (sixPair i).2) ≤ m) :
    (dist f (p 0) (p 1) + dist f (p 2) (p 3)) * b ≤ m * (4 * b - 1 : ℕ) := by
  classical
  let g : Tensor K (Fin 6) →* ℝ :=
    { toFun := fun X => f (place p X)
      map_one' := by rw [place_one, f.map_one]
      map_mul' := fun X Y => by rw [place_mul, f.map_mul] }
  have mono : Monotone g := hf.comp (place_mono p)
  have gz : g 0 = 0 := by change f (place p 0) = 0; rw [place_zero, f.map_zero]
  have pos (X) : 0 ≤ g X := gz ▸ mono (zero_le X)
  have sum_le (U : Finset (Fin 8 → ℕ)) (F : (Fin 8 → ℕ) → Tensor K (Fin 6)) :
      g (∑ h ∈ U, F h) ≤ ∑ h ∈ U, g (F h) := by
    induction U using Finset.induction_on with
    | empty => simp [gz]
    | insert h U hh ih =>
      rw [Finset.sum_insert hh, Finset.sum_insert hh]
      refine le_trans ?_ (add_le_add le_rfl ih)
      exact (hf (place_add_le p _ _)).trans_eq (f.map_add _ _)
  have gw (i j : Fin 6) : g (wire K i j 2) = (2 : ℝ) ^ dist f (p i) (p j) := by
    change f (place p _) = _
    rw [place_wire, price_wire f hf _ _ (by decide), Nat.cast_ofNat]
  let R := (2 : ℝ) ^ m
  have hr : 1 ≤ R := Real.one_le_rpow (by norm_num) hm
  have hwire (i) : g (sixSupply K i) ≤ R := by
    rw [sixSupply, gw]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hs i)
  have h : g (sixDemand K) ^ b ≤ R ^ (4 * b - 1) := by
    apply remove_factor (C := g C * H.card) (by positivity)
    intro z hz
    let F (h : Fin 8 → ℕ) := ∏ i, sixSupply K i ^ (h i * z)
    have term (h) (hh : h ∈ H) : g (F h) ≤ (R ^ (4 * b - 1)) ^ z := by
      unfold F
      rw [map_prod]
      simp only [map_pow]
      calc
        _ ≤ ∏ i, R ^ (h i * z) := Finset.prod_le_prod₀
          (fun i _ => pow_nonneg (pos _) _) (fun i _ => pow_le_pow_left₀ (pos _) (hwire i) _)
        _ = R ^ ((∑ i, h i) * z) := by rw [Finset.prod_pow_eq_pow_sum, Finset.sum_mul]
        _ ≤ _ := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ hr (Nat.mul_le_mul_right z (Nat.le_sub_one_of_lt (hbudget h hh)))
    rw [← pow_mul, ← map_pow, mul_assoc]
    refine (mono (hcomp z hz)).trans ?_
    rw [g.map_mul]
    apply mul_le_mul_of_nonneg_left _ (pos _)
    refine (sum_le H F).trans ?_
    simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul H (fun h => g (F h)) _ term
  rw [sixDemand, g.map_mul, gw, gw, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at h
  unfold R at h
  simp only [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)] at h
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h

private theorem squared_gap {a b c d x y δ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hδ : 0 ≤ δ)
    (hx' : 2 * x ≤ a + b + c + d) (hy' : 2 * y ≤ a + b + c + d)
    (hgap : x + y ≤ (4 - δ) * max (max a b) (max c d)) :
    x ^ 2 + y ^ 2 ≤ (2 - δ ^ 2 / 80) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  let m := max (max a b) (max c d)
  let u := a + b + c + d
  let v := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2
  let e := 2 * v - (x ^ 2 + y ^ 2)
  change x + y ≤ (4 - δ) * m at hgap
  change 2 * x ≤ u at hx'
  change 2 * y ≤ u at hy'
  have ham : a ≤ m := (le_max_left a b).trans (le_max_left _ _)
  have hbm : b ≤ m := (le_max_right a b).trans (le_max_left _ _)
  have hcm : c ≤ m := (le_max_left c d).trans (le_max_right _ _)
  have hdm : d ≤ m := (le_max_right c d).trans (le_max_right _ _)
  have hv : v ≤ 4 * m ^ 2 := by
    unfold v
    linarith only [pow_le_pow_left₀ ha ham 2, pow_le_pow_left₀ hb hbm 2,
      pow_le_pow_left₀ hc hcm 2, pow_le_pow_left₀ hd hdm 2]
  have dev : (4 * m - u) ^ 2 ≤ 4 * (4 * v - u ^ 2) := by
    have eqn : 4 * (4 * v - u ^ 2) = (4 * a - u) ^ 2 + (4 * b - u) ^ 2 + (4 * c - u) ^ 2 + (4 * d - u) ^ 2 := by
      unfold v u
      ring
    rw [eqn]
    have h (s t : ℝ) : (4 * max s t - u) ^ 2 ≤ (4 * s - u) ^ 2 + (4 * t - u) ^ 2 := by
      rcases le_total s t with h | h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)
    unfold m
    linarith only [h (max a b) (max c d), h a b, h c d]
  have loss : (4 * v - u ^ 2) + (u - x - y) ^ 2 ≤ 2 * e := by
    unfold e
    nlinarith only [mul_le_mul_of_nonneg_left hx' hx, mul_le_mul_of_nonneg_left hy' hy,
      mul_nonneg (show 0 ≤ u - x - y by linarith) (add_nonneg hx hy)]
  have hp := mul_nonneg hδ (ha.trans ham)
  have hs := pow_le_pow_left₀ hp (show δ * m ≤ 4 * m - x - y by linarith only [hgap]) 2
  have hh : (δ * m) ^ 2 ≤ 20 * e := by
    nlinarith only [hs, loss, dev, sq_nonneg (4 * m - u), sq_nonneg (u - x - y),
      sq_nonneg ((4 * m - u) - (u - x - y))]
  unfold e at hh
  change _ ≤ _ * v
  nlinarith only [hh, mul_le_mul_of_nonneg_left hv (sq_nonneg δ)]

theorem square (K : Type) [Field K] :
    ∃ κ : ℝ, 1 < κ ∧ κ < 2 ∧
      ∀ (S : Type) [Fintype S] [Nonempty S] [DecidableEq S]
        (f : Tensor K S →+* ℝ), Monotone f → ∀ a b c d : S,
        (dist f a c) ^ 2 + (dist f b d) ^ 2 ≤
          κ * ((dist f a b) ^ 2 + (dist f b c) ^ 2 + (dist f c d) ^ 2 + (dist f d a) ^ 2) := by
  obtain ⟨n, C, H, hn, hbudget, hcomp⟩ := six_site K
  let δ := (n : ℝ)⁻¹
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp : 0 < δ := inv_pos.mpr hn'
  have hle : δ ≤ 1 := (inv_le_one₀ hn').mpr (by exact_mod_cast hn)
  refine ⟨2 - δ ^ 2 / 80, by nlinarith, by nlinarith, ?_⟩
  intro S _ _ _ f hf a b c d
  let r := dist f
  have tri : ∀ a b c, r a c ≤ r a b + r b c := dist_triangle f hf
  have sym : ∀ a b, r a b = r b a := dist_comm f
  have nn : ∀ a b, 0 ≤ r a b := dist_nonneg f hf
  refine squared_gap (nn a b) (nn b c) (nn c d) (nn d a) (nn a c) (nn b d) hp.le ?_ ?_ ?_
  · linarith [tri a b c, tri c d a, sym a c]
  · linarith [tri b c d, tri d a b, sym b d]
  let m := max (max (r a b) (r b c)) (max (r c d) (r d a))
  have h₁ : r a b ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : r b c ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : r c d ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : r d a ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hm := (nn a b).trans h₁
  let p : Fin 6 → S := ![a, c, b, d, a, c]
  have hs (i : Fin 8) : r (p (sixPair i).1) (p (sixPair i).2) ≤ m := by
    fin_cases i
    · exact h₁
    · exact (dist_self f a).le.trans hm
    · exact (sym b a).le.trans h₁
    · exact (sym d c).le.trans h₃
    · exact (sym c b).le.trans h₂
    · exact (dist_self f c).le.trans hm
    · exact h₂
    · exact h₄
  have hh : (r a c + r b d) * n ≤ m * (4 * n - 1 : ℕ) :=
    placed_bound hbudget hcomp f hf p m hm hs
  rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hh
  apply (mul_le_mul_iff_left₀ hn').mp
  change (r a c + r b d) * n ≤ (4 - δ) * m * n
  refine hh.trans_eq ?_
  unfold δ
  field_simp

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable (K : Type) [Field K]

def cubeDemand (n : ℕ) : Tensor K (Cube n) :=
  ∏ x, wire K x (Cube.flip Finset.univ x) 2

def cubeSupply (n : ℕ) (i : Cube n × Fin n) : Tensor K (Cube n) :=
  wire K i.1 (Cube.flip {i.2} i.1) 2

private theorem cube_gap {κ : ℝ} (hk : 0 ≤ κ) (k L : ℕ)
    (hs : (L : ℝ) ^ 2 * (2 * κ) ^ k < ((2 : ℝ) ^ k) ^ 2)
    (f : Tensor K (Cube (2 ^ k)) →+* ℝ) (hf : Monotone f)
    (hq : ∀ a b c e, (dist f a c) ^ 2 + (dist f b e) ^ 2 ≤
      κ * ((dist f a b) ^ 2 + (dist f b c) ^ 2 + (dist f c e) ^ 2 + (dist f e a) ^ 2)) :
    ∃ i, f (cubeDemand K (2 ^ k) ^ L) < f (cubeSupply K (2 ^ k) i) ^ (2 ^ k * Fintype.card (Cube (2 ^ k))) := by
  let n := 2 ^ k
  let N := Fintype.card (Cube n)
  let D := ∑ x, dist f x (Cube.flip Finset.univ x)
  let w (i : Cube n × Fin n) := dist f i.1 (Cube.flip {i.2} i.1)
  have hN : (0 : ℝ) < N := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube n))
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by unfold n; positivity)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  have he (j) : w j ≤ w i := hi j (Finset.mem_univ _)
  have hw : 0 < w i := by
    by_contra! bad
    have hz (j : Cube n × Fin n) : dist f j.1 (Cube.flip {j.2} j.1) = 0 :=
      le_antisymm ((he j).trans bad) (dist_nonneg f hf _ _)
    have hp (j : Cube n × Fin n) : f (wire K j.1 (Cube.flip {j.2} j.1) 2) = 1 := by
      rw [price_wire f hf _ _ (by decide), hz, Real.rpow_zero]
    have h := hf (cube_connected K n)
    simp only [map_ofNat, map_prod, hp, Finset.prod_const_one] at h
    norm_num at h
  have hbound := Cube.energy_bound (dist f) hq hk (m := (w i) ^ 2)
    (fun x j => pow_le_pow_left₀ (dist_nonneg f hf _ _) (he (x, j)) _) k Finset.univ (by simp)
  have hcauchy : D ^ 2 ≤ N * Cube.energy (dist f) Finset.univ := by
    simpa [D, N, Cube.energy] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Cube n => (1 : ℝ)) (fun x => dist f x (Cube.flip Finset.univ x))
  have h : ((L : ℝ) * D) ^ 2 < ((n : ℝ) * N * w i) ^ 2 := calc
    _ ≤ (L : ℝ) ^ 2 * (N * ((2 * κ) ^ k * N * (w i) ^ 2)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (hcauchy.trans (mul_le_mul_of_nonneg_left hbound hN.le))
        (sq_nonneg _)
    _ = ((L : ℝ) ^ 2 * (2 * κ) ^ k) * ((N : ℝ) * w i) ^ 2 := by ring
    _ < ((2 : ℝ) ^ k) ^ 2 * ((N : ℝ) * w i) ^ 2 := mul_lt_mul_of_pos_right hs (by positivity)
    _ = _ := by unfold n; push_cast; ring
  have hl : (L : ℝ) * D < (n : ℝ) * N * w i := by
    by_contra! bad
    exact h.not_ge (pow_le_pow_left₀ (by positivity) bad _)
  refine ⟨i, ?_⟩
  simp only [cubeDemand, cubeSupply, map_pow, map_prod, price_wire f hf _ _ (n := 2) (by decide),
    Nat.cast_ofNat, ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  apply (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr
  rw [Nat.cast_mul]
  exact (mul_comm D _).trans_lt (hl.trans_eq (mul_comm _ _))

private theorem cube_dimension {κ : ℝ} (h1 : 1 < κ) (h2 : κ < 2) (L k₀ : ℕ) :
    ∃ k ≥ k₀, (L : ℝ) ^ 2 * (2 * κ) ^ k < ((2 : ℝ) ^ k) ^ 2 := by
  have hr : 1 < 4 / (2 * κ) := (one_lt_div (by positivity)).mpr (by linarith)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((L : ℝ) ^ 2) hr
  refine ⟨max j k₀, le_max_right _ _, ?_⟩
  have hg := hj.trans_le (pow_le_pow_right₀ hr.le (le_max_left j k₀))
  rw [div_pow, lt_div_iff₀ (by positivity)] at hg
  simpa only [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, Nat.mul_comm] using hg

theorem cube_site (L k₀ : ℕ) (hL : 0 < L) :
    ∃ n ≥ k₀, ∃ (b C : ℕ) (H : Finset (Cube n × Fin n → ℕ)), 0 < b ∧
      (∀ h ∈ H, L * ∑ i, h i < n * Fintype.card (Cube n) * b) ∧
      ∀ z : ℕ, 0 < z → cubeDemand K n ^ (b * z) ≤
        (C : Tensor K (Cube n)) * ∑ h ∈ H, ∏ i, cubeSupply K n i ^ (h i * z) := by
  obtain ⟨κ, h1, h2, hq⟩ := square K
  obtain ⟨k, hk, hs⟩ := cube_dimension h1 h2 L k₀
  let n := 2 ^ k
  have hn : 0 < n := by unfold n; positivity
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hsize : 0 < n * Fintype.card (Cube n) := Nat.mul_pos hn Fintype.card_pos
  obtain ⟨b, C, H, hb, hcost, hcomp⟩ := Spectrum.powered_gadget add_le_add_right mul_le_mul_left zero_le one_le exists_bound
    (cubeDemand K n ^ L) (cubeSupply K n) _ hsize
    (fun _ => one_le_wire K _ _ (by decide)) (by
      intro g hg
      let f := NNReal.toRealHom.comp g
      have hf : Monotone f := fun _ _ h => hg h
      obtain ⟨i, hi⟩ := cube_gap K (by linarith) k L hs f hf (hq _ f hf)
      exact ⟨i, NNReal.coe_lt_coe.mp hi⟩) (cube_connected K n)
  refine ⟨n, hk.trans (Nat.lt_two_pow_self (n := k)).le, L * b, C, H, Nat.mul_pos hL hb, ?_, ?_⟩
  · intro h hh
    exact (Nat.mul_lt_mul_of_pos_left (hcost h hh) hL).trans_eq (by ring)
  · intro z hz
    rw [Nat.mul_assoc, pow_mul]
    exact hcomp z hz

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable (K : Type) [Field K]

private theorem expand_profile {S I J : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype I] [Fintype J] (A : I → S × S) (hA : ∀ i, (A i).1 ≠ (A i).2)
    (B : J → S × S) (w C : ℕ) (H : Finset (J → ℕ)) (z : ℕ)
    (h : (∏ i, wire K (A i).1 (A i).2 2) ^ w ≤
      (C : Tensor K S) * ∑ q ∈ H, ∏ j, wire K (B j).1 (B j).2 2 ^ (q j * z)) :
    Packet K (fun e : I × Fin w => A e.1)
      (fun i : Fin C × ↥H => fun e : Σ j : J, Fin (i.2.1 j * z) => B e.1) := by
  classical
  apply packet_of_restriction _ (fun e => hA e.1)
  simp only [Fintype.prod_prod_type, Fintype.prod_sigma, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow, Fintype.sum_prod_type, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_coe_sort H (fun q => ∏ j, wire K (B j).1 (B j).2 2 ^ (q j * z))]
  exact h

def sixDemandPair : Fin 2 → Fin 6 × Fin 6 := ![(0, 1), (2, 3)]

theorem six_packets :
    ∃ (b C : ℕ) (H : Finset (Fin 8 → ℕ)), 0 < b ∧
      (∀ h ∈ H, ∑ i, h i < 4 * b) ∧ ∀ z : ℕ, 0 < z →
        Packet K (fun e : Fin 2 × Fin (b * z) => sixDemandPair e.1)
          (fun i : Fin C × ↥H => fun e : Σ j : Fin 8, Fin (i.2.1 j * z) => sixPair e.1) := by
  obtain ⟨b, C, H, hb, hcost, h⟩ := six_site K
  refine ⟨b, C, H, hb, hcost, fun z hz => ?_⟩
  apply expand_profile K sixDemandPair (by decide) sixPair
  rw [Fin.prod_univ_two]
  exact h z hz

theorem cube_packets (L k₀ : ℕ) (hL : 0 < L) :
    ∃ n ≥ k₀, ∃ (b C : ℕ) (H : Finset (Cube n × Fin n → ℕ)), 0 < b ∧
      (∀ h ∈ H, L * ∑ i, h i < n * Fintype.card (Cube n) * b) ∧ ∀ z : ℕ, 0 < z →
        Packet K (fun e : Cube n × Fin (b * z) => (e.1, Cube.flip Finset.univ e.1))
          (fun i : Fin C × ↥H => fun e : Σ j : Cube n × Fin n, Fin (i.2.1 j * z) =>
            (e.1.1, Cube.flip {e.1.2} e.1.1)) := by
  obtain ⟨n, hn, b, C, H, hb, hcost, h⟩ := cube_site K L (k₀ + 1) hL
  refine ⟨n, by omega, b, C, H, hb, hcost, fun z hz => ?_⟩
  have ha (x : Cube n) : x ≠ Cube.flip Finset.univ x := by
    intro he
    have := congrFun he (⟨0, by omega⟩ : Fin n)
    simp [Cube.flip] at this
  refine expand_profile K (fun x : Cube n => (x, Cube.flip Finset.univ x)) ha
    (fun i : Cube n × Fin n => (i.1, Cube.flip {i.2} i.1)) (b * z) C H z ?_
  exact h z hz

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral

variable {K L S : Type} [Field K] [Field L] [Fintype S]

namespace Raw

def map (A : Raw K S) (f : K →+* L) : Raw L S :=
  ⟨A.leg, A.term, fun i s x => f (A.factor i s x)⟩

@[simp] theorem coeff_map (A : Raw K S) (f : K →+* L) (x : ∀ s, A.leg s) :
    (A.map f).coeff x = f (A.coeff x) := by
  change (∑ i : A.term, ∏ s, f (A.factor i s (x s))) = _
  simp only [coeff, map_sum, map_prod]

theorem Restricts.map {A B : Raw K S} (h : A.Restricts B) (f : K →+* L) :
    (A.map f).Restricts (B.map f) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨fun s x y => f (P s x y), fun x => ?_⟩
  change ∀ s, B.leg s at x
  change (B.map f).coeff x = ∑ i : A.term, ∏ s, ∑ y, f (P s (x s) y) * f (A.factor i s y)
  rw [coeff_map, hP]
  simp only [map_sum, map_prod, map_mul]

end Raw

namespace Tensor

def map (f : K →+* L) : Tensor K S →+* Tensor L S where
  toFun := Quotient.map (fun A => A.map f) fun _ _ h => ⟨h.1.map f, h.2.map f⟩
  map_zero' := by
    refine ofRaw_eq (Raw.relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_)
    exact fun i => Empty.elim i
  map_one' := by
    refine ofRaw_eq (Raw.relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_)
    exact fun _ _ _ => map_one f
  map_mul' X Y := by
    refine Quotient.inductionOn₂ X Y fun A B => ?_
    refine ofRaw_eq (Raw.relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_)
    exact fun _ _ _ => map_mul f _ _
  map_add' X Y := by
    refine Quotient.inductionOn₂ X Y fun A B => ?_
    refine ofRaw_eq (Raw.relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_)
    rintro (i | i) s (x | x)
    · rfl
    · exact map_zero f
    · exact map_zero f
    · rfl

@[simp] theorem map_ofRaw (f : K →+* L) (A : Raw K S) :
    map f (ofRaw A) = ofRaw (A.map f) := rfl

theorem map_mono (f : K →+* L) : Monotone (map (S := S) f) :=
  fun X Y => Quotient.inductionOn₂ X Y fun _ _ h => Raw.Restricts.map h f

end Tensor
end OAI.LinearAlgebra.MatrixExponent.Spectral
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Raw

variable {K L S : Type} [Field K] [Field L] [Algebra K L] [Fintype S]

private theorem project_prod [DecidableEq S] {d : ℕ} (b : Module.Basis (Fin d) K L)
    (π : L →ₗ[K] K) (v : S → L) :
    π (∏ s, v s) = ∑ j : S → Fin d, (∏ s, b.repr (v s) (j s)) * π (∏ s, b (j s)) := by
  have e : (∏ s, v s) = ∏ s, ∑ i, b.repr (v s) i • b i :=
    Finset.prod_congr rfl fun s _ => (b.sum_repr _).symm
  rw [e, Fintype.prod_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Algebra.smul_def, Finset.prod_mul_distrib, ← map_prod]
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

private theorem repr_sum {d : ℕ} (b : Module.Basis (Fin d) K L) (j : Fin d)
    {X : Type} [Fintype X] (u : X → L) (v : X → K) :
    b.repr (∑ y, u y * algebraMap K L (v y)) j = ∑ y, b.repr (u y) j * v y := by
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_comm, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

open Classical in
theorem descend [Nonempty S] [Module.Finite K L] {A B : Raw K S}
    (h : (A.map (algebraMap K L)).Restricts (B.map (algebraMap K L))) :
    (diag K S (S → Fin (Module.finrank K L)) * A).Restricts B := by
  classical
  obtain ⟨P, hP⟩ := h
  change (s : S) → B.leg s → A.leg s → L at P
  obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  have hbase (c : K) : π (algebraMap K L c) = c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hπ, smul_eq_mul, mul_one]
  let b := Module.finBasis K L
  let J := S → Fin (Module.finrank K L)
  let w (j : J) (s : S) := if s = Classical.arbitrary S then π (∏ a, b (j a)) else 1
  let Q (s : S) (x : B.leg s) (z : J × A.leg s) :=
    b.repr (P s x z.2) (z.1 s) * w z.1 s
  have localSum (i : A.term) (j : J) (s : S) (x : B.leg s) :
      (∑ z : J × A.leg s, Q s x z * ((if z.1 = j then 1 else 0) * A.factor i s z.2)) =
      b.repr (∑ y, P s x y * algebraMap K L (A.factor i s y)) (j s) * w j s := by
    rw [repr_sum, Finset.sum_mul, Fintype.sum_prod_type, Finset.sum_comm]
    simp [Q, J, mul_ite, ite_mul, mul_right_comm]
  refine ⟨Q, fun x => ?_⟩
  have hh : algebraMap K L (B.coeff x) =
      ∑ i : A.term, ∏ s, ∑ y : A.leg s, P s (x s) y * algebraMap K L (A.factor i s y) :=
    (B.coeff_map _ x).symm.trans (hP x)
  rw [← hbase (B.coeff x), hh, map_sum]
  change _ = ∑ t : J × A.term, ∏ s, ∑ z : J × A.leg s, Q s (x s) z *
    ((if z.1 = t.1 then 1 else 0) * A.factor t.2 s z.2)
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [project_prod b π]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [localSum, Finset.prod_mul_distrib]
  simp [w]

end OAI.LinearAlgebra.MatrixExponent.Spectral.Raw
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Raw

variable {K L S : Type} [Field K] [Field L] [Algebra K L] [Fintype S]

theorem specialize {A B : Raw K S}
    (h : (A.map (algebraMap K L)).Restricts (B.map (algebraMap K L))) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : Module.Finite K E),
      (A.map (algebraMap K E)).Restricts (B.map (algebraMap K E)) := by
  classical
  obtain ⟨M, hM⟩ := h
  change (s : S) → B.leg s → A.leg s → L at M
  let R := MvPolynomial (Σ s, B.leg s × A.leg s) K
  let X (s : S) (x : B.leg s) (y : A.leg s) : R := MvPolynomial.X ⟨s, x, y⟩
  let f : R →ₐ[K] L := MvPolynomial.aeval (fun t => M t.1 t.2.1 t.2.2)
  obtain ⟨m, hm, hker⟩ := Ideal.exists_le_maximal (RingHom.ker f.toRingHom)
    (RingHom.ker_ne_top f.toRingHom)
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  let g := Ideal.Quotient.mkₐ K m
  refine ⟨R ⧸ m, inferInstance, inferInstance, finite_of_finite_type_of_isJacobsonRing K _,
    fun s x y => g (X s x y), fun x => ?_⟩
  let t : R := ∑ i : B.term, ∏ s, algebraMap K R (B.factor i s (x s))
  let d : R := ∑ i : A.term, ∏ s, ∑ y : A.leg s, X s (x s) y * algebraMap K R (A.factor i s y)
  have hf : f t = f d := by
    simp only [t, d, map_sum, map_prod, map_mul, AlgHom.commutes]
    simp only [f, X, R, MvPolynomial.aeval_X]
    exact hM x
  have hg : g t = g d := Ideal.Quotient.eq.mpr (hker (by
    change f (t - d) = 0
    rw [map_sub, hf, sub_self]))
  simp only [t, d, map_sum, map_prod, map_mul, AlgHom.commutes] at hg
  exact hg

end OAI.LinearAlgebra.MatrixExponent.Spectral.Raw
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
open scoped NNReal

variable {K S : Type} [Field K] [Fintype S]

theorem powers_le {A B : Tensor K S} (h : A ≤ B) (r : ℕ) : A ^ r ≤ B ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_succ']
    exact (mul_le_mul_left A B _ h).trans (by
      rw [mul_comm]
      exact mul_le_mul_left _ _ B ih)

variable [Nonempty S] {L : Type} [Field L] [Algebra K L]

private theorem finite_descent [Module.Finite K L] (A B : Tensor K S)
    (h : map (algebraMap K L) A ≤ map (algebraMap K L) B) :
    A ≤ ((Module.finrank K L ^ Fintype.card S : ℕ) : Tensor K S) * B := by
  classical
  revert h
  refine Quotient.inductionOn₂ A B fun a b hab => ?_
  have hd : ofRaw a ≤ ofRaw (Raw.diag K S (S → Fin (Module.finrank K L)) * b) :=
    Raw.descend hab
  rw [ofRaw_mul, diag_eq_natCast, Fintype.card_fun, Fintype.card_fin] at hd
  exact hd

theorem descent_powers (A B : Tensor K S)
    (h : map (algebraMap K L) A ≤ map (algebraMap K L) B) :
    ∃ C : ℕ, ∀ r : ℕ, A ^ r ≤ (C : Tensor K S) * B ^ r := by
  revert h
  refine Quotient.inductionOn₂ A B fun a b hab => ?_
  obtain ⟨E, _, _, _, hE⟩ := Raw.specialize (L := L) (A := b) (B := a) hab
  have he : map (algebraMap K E) (ofRaw a) ≤ map (algebraMap K E) (ofRaw b) := hE
  refine ⟨Module.finrank K E ^ Fintype.card S, fun r => finite_descent (L := E) (ofRaw a ^ r) (ofRaw b ^ r) ?_⟩
  rw [map_pow, map_pow]
  exact powers_le he r

theorem extend_field (L : Type) [Field L] [Algebra K L]
    (f : Tensor K S →+* ℝ≥0) (hf : Monotone f) :
    ∃ g : Tensor L S →+* ℝ≥0, Monotone g ∧ ∀ A, g (map (algebraMap K L) A) = f A := by
  apply Spectrum.extension add_le_add_right mul_le_mul_left zero_le one_le exists_bound
  intro A B h
  obtain ⟨C, hc⟩ := descent_powers A B h
  apply Spectrum.le_of_powers_le (C := C)
  intro r
  rw [← map_pow, ← map_pow, ← map_natCast f, ← map_mul f]
  exact hf (hc r)

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Raw

variable {K S T : Type} [Field K] [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

private theorem shared_on {U : Finset S} (hU : U.Nonempty) {n : ℕ} (i : Fin n) :
    (shared K U n).coeff (fun s => port U s i) = 1 := by
  change (∑ j : Fin n, ∏ s, if port U s i = port U s j then (1 : K) else 0) = 1
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hj
    obtain ⟨s, hs⟩ := hU
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [port, hs, hj.symm])

private theorem shared_support {U : Finset S} {n : ℕ} (x : S → Fin n)
    (h : (shared K U n).coeff x ≠ 0) : ∃ i, ∀ s, x s = port U s i := by
  change (∑ i : Fin n, ∏ s, if x s = port U s i then (1 : K) else 0) ≠ 0 at h
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i, fun s => by
    by_contra he
    exact hi (Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right he))⟩

theorem integral_move {O : Subring K} (A : Raw K T) (f g : T → S) (t : T) (h : ∀ u, u ≠ t → f u = g u) :
    Valued.Restricts O (A.group f * wire K (f t) (g t) (Fintype.card (A.leg t))) (A.group g) := by
  classical
  let e := Fintype.equivFin (A.leg t)
  let U : Finset S := {f t, g t}
  let W := shared K U (Fintype.card (A.leg t))
  let C := A.group f * W
  let ok (s : S) (x : (A.group g).leg s) (y : C.leg s) :=
    (∀ u (hf : f u = s) (hg : g u = s), y.1 ⟨u, hf⟩ = x ⟨u, hg⟩) ∧
    (∀ hf : f t = s, e (y.1 ⟨t, hf⟩) = y.2) ∧
    (∀ hg : g t = s, e (x ⟨t, hg⟩) = y.2)
  change Valued.Restricts O C (A.group g)
  refine (Valued.restricts_iff _ _).mpr ⟨fun s x y => if ok s x y then 1 else 0,
    fun s x y => by by_cases h : ok s x y <;> simp [h], fun x => ?_⟩
  let v (u : T) := x (g u) ⟨u, rfl⟩
  have hv u s (hg : g u = s) : x s ⟨u, hg⟩ = v u := by subst s; rfl
  let z := e (v t)
  let y₀ (s : S) : C.leg s := (fun u => v u, port U s z)
  have ho (s : S) : ok s (x s) (y₀ s) := by
    refine ⟨fun u hf hg => (hv u s hg).symm, ?_, ?_⟩
    · rintro rfl
      simp [y₀, port, U, z]
    · rintro rfl
      simp [y₀, port, U, z, v]
  rw [Fintype.sum_eq_single y₀]
  · simp only [ho, ↓reduceIte, Finset.prod_const_one, one_mul]
    change (A.group g).coeff x = (A.group f * W).coeff y₀
    rw [coeff_mul, coeff_group, coeff_group]
    change A.coeff v = A.coeff v * (shared K U _).coeff (fun s => port U s z)
    rw [shared_on (by simp [U]), mul_one]
  · intro y hy
    by_cases he : ∀ s, ok s (x s) (y s)
    swap
    · obtain ⟨s, hs⟩ := not_forall.mp he
      exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs)) _
    by_cases hw : W.coeff (fun s => (y s).2) = 0
    · simp only [C, coeff_mul, hw, mul_zero]
    obtain ⟨i, hi⟩ := shared_support (fun s => (y s).2) hw
    have hin (s : S) (hs : s ∈ U) : (y s).2 = i := (hi s).trans (ite_eq_left hs)
    have hiz : i = z := (hin (g t) (by simp [U])).symm.trans ((he (g t)).2.2 rfl).symm
    subst i
    exfalso
    apply hy
    funext s
    refine Prod.ext ?_ (hi s)
    funext u
    rcases u with ⟨u, hu⟩
    by_cases hut : u = t
    · subst u
      exact e.injective (((he s).2.1 hu).trans (hin s (by simp [U, hu])))
    · have hg : g u = s := (h u hut).symm.trans hu
      exact ((he s).1 u hu hg).trans (hv u s hg)

theorem move (A : Raw K T) (f g : T → S) (t : T) (h : ∀ u, u ≠ t → f u = g u) :
    (A.group f * wire K (f t) (g t) (Fintype.card (A.leg t))).Restricts (A.group g) :=
  (integral_move (O := ⊤) A f g t h).forget

end OAI.LinearAlgebra.MatrixExponent.Spectral.Raw
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S T : Type} [Field K] [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

omit [Fintype S] [DecidableEq S] in

theorem move_all {M : Type*} [CommMonoid M] [Preorder M]
    (V : (T → S) → M) (W : T → S → S → M)
    (hmul : ∀ a b c : M, a ≤ b → c * a ≤ c * b)
    (move : ∀ (f g : T → S) (t : T), (∀ u, u ≠ t → f u = g u) →
      V g ≤ V f * W t (f t) (g t)) (f g : T → S) :
    V g ≤ V f * ∏ t, W t (f t) (g t) := by
  let mix (U : Finset T) (t : T) := if t ∈ U then g t else f t
  have step (U : Finset T) : V (mix U) ≤ V f * ∏ t ∈ U, W t (f t) (g t) := by
    induction U using Finset.induction_on with
    | empty => simp [mix]
    | @insert t U ht ih =>
      have hm := move (mix U) (mix (insert t U)) t (by intro u hu; simp [mix, hu])
      have hfg : mix U t = f t := ite_eq_right ht
      have hgg : mix (insert t U) t = g t := ite_eq_left (Finset.mem_insert_self _ _)
      rw [hfg, hgg, mul_comm] at hm
      rw [Finset.prod_insert ht, mul_left_comm]
      exact hm.trans (hmul _ _ _ ih)
  simpa [mix] using step Finset.univ

theorem transport (A : Raw K T) (f g : T → S) :
    place g (ofRaw A) ≤ place f (ofRaw A) * ∏ t, wire K (f t) (g t) (Fintype.card (A.leg t)) :=
  move_all (fun f => place f (ofRaw A)) (fun t i j => wire K i j (Fintype.card (A.leg t)))
    mul_le_mul_left (Raw.move A) f g

variable [Nonempty T] (p : Tensor K S →+* ℝ) (hp : Monotone p)
include hp

theorem price_place_pos (f : T → S) {A : Tensor K T} (h : A ≠ 0) :
    0 < p (place f A) := by
  have e := hp (place_mono f (one_le A h))
  rw [place_one, map_one] at e
  exact zero_lt_one.trans_le e

omit [Nonempty T] [DecidableEq T] in

theorem log_transport (V : (T → S) → ℝ) (n : T → ℕ)
    (pos : ∀ f, 0 < V f) (dim : ∀ t, 0 < n t)
    (h : ∀ f g, V g ≤ V f * ∏ t, p (wire K (f t) (g t) (n t))) (f g : T → S) :
    |Real.log (V f) - Real.log (V g)| ≤ ∑ t, dist p (f t) (g t) * Real.log (n t) := by
  have bound (f g : T → S) :
      Real.log (V g) - Real.log (V f) ≤
        ∑ t, dist p (f t) (g t) * Real.log (n t) := by
    have hg := pos g
    have hf := pos f
    have hW (t : T) : 0 < p (wire K (f t) (g t) (n t)) := by
      rw [price_wire p hp _ _ (dim t)]
      exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (dim t)) _
    have he := Real.log_le_log hg (h f g)
    rw [Real.log_mul hf.ne' (Finset.prod_pos fun t _ => hW t).ne',
      Real.log_prod (fun t _ => (hW t).ne')] at he
    apply sub_le_iff_le_add'.mpr
    refine he.trans_eq (congrArg _ (Finset.sum_congr rfl fun t _ => ?_))
    rw [price_wire p hp _ _ (dim t), Real.log_rpow (Nat.cast_pos.mpr (dim t))]
  refine abs_sub_le_iff.mpr ⟨?_, bound f g⟩
  simpa only [dist_comm p (g _) (f _)] using bound g f

theorem price_transport (A : Raw K T) (h : ofRaw A ≠ 0) (f g : T → S) :
    |Real.log (p (place f (ofRaw A))) - Real.log (p (place g (ofRaw A)))| ≤
      ∑ t, dist p (f t) (g t) * Real.log (Fintype.card (A.leg t)) := by
  have dim (t : T) : 0 < Fintype.card (A.leg t) := by
    obtain ⟨x, _⟩ := not_forall.mp (fun he => h ((ofRaw_eq_zero A).mpr he))
    exact Fintype.card_pos_iff.mpr ⟨x t⟩
  refine log_transport p hp (fun v => p (place v (ofRaw A))) _ (fun v => price_place_pos p hp v h)
    dim ?_ f g
  intro v w
  have H := hp (transport A v w)
  rwa [p.map_mul, map_prod] at H

theorem price_place_eq (f g : T → S) (h : ∀ t, dist p (f t) (g t) = 0) (A : Tensor K T) :
    p (place f A) = p (place g A) := by
  refine Quotient.inductionOn A fun a => ?_
  change p (place f (ofRaw a)) = p (place g (ofRaw a))
  by_cases hz : ofRaw a = 0
  · simp only [hz, place_zero]
  have he := price_transport p hp a hz f g
  simp only [h, zero_mul, Finset.sum_const_zero, abs_nonpos_iff, sub_eq_zero] at he
  exact Real.log_injOn_pos (price_place_pos p hp f hz) (price_place_pos p hp g hz) he

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Prices

variable {T I : Type*} [CommSemiring T] [PartialOrder T]

def StableLE (M : T → ℝ) (a b : T) (c : ℝ) : Prop :=
  ∀ u, M (a * u) ≤ c * M (b * u)

def ProductBound (X : I → T) (p : I → ℝ) (M : T → ℝ) : Prop :=
  ∃ K : ℝ, ∀ w : List I, M (w.map X).prod ≤ K * (w.map p).prod

theorem discount (hmul : ∀ a b c : T, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : T, 0 ≤ a)
    {X : I → T} {p : I → ℝ} {M : T →+ ℝ} (hm : Monotone M) (hpos : 0 < M 1)
    (hbound : ∀ x, ∃ c ≥ 0, StableLE M x 1 c)
    (hb : ProductBound X p M) (i : I) {r : ℝ} (hi : 0 ≤ p i) (hr : p i < r) :
    ∃ N : T →+ ℝ, Monotone N ∧ 0 < N 1 ∧ ProductBound X p N ∧
      StableLE N (X i) 1 r ∧ ∀ a b c, StableLE M a b c → StableLE N a b c := by
  obtain ⟨K, hK⟩ := hb
  have hr0 := hi.trans_lt hr
  let q := p i / r
  have hq : Summable (fun n : ℕ => q ^ n) :=
    summable_geometric_of_lt_one (div_nonneg hi hr0.le) ((div_lt_one hr0).mpr hr)
  let t (u : T) (n : ℕ) := M (X i ^ n * u) / r ^ n
  have ht (u : T) (n : ℕ) : 0 ≤ t u n :=
    div_nonneg (by rw [← map_zero M]; exact hm (hzero _)) (pow_nonneg hr0.le n)
  have htest (w : List I) (n : ℕ) :
      t (w.map X).prod n ≤ q ^ n * (K * (w.map p).prod) := by
    have h := hK (List.replicate n i ++ w)
    simp only [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate] at h
    calc
      _ ≤ (K * (p i ^ n * (w.map p).prod)) / r ^ n :=
        div_le_div_of_nonneg_right h (pow_nonneg hr0.le n)
      _ = _ := by unfold q; rw [div_pow]; ring
  have hs (u : T) : Summable (t u) := by
    obtain ⟨m, hm, hu⟩ := hbound u
    refine Summable.of_nonneg_of_le (ht u) ?_ (hq.mul_right (K * m))
    intro n
    have h := hu (X i ^ n)
    rw [mul_comm u, one_mul] at h
    have hn := htest [] n
    simp only [List.map_nil, List.prod_nil, mul_one] at hn
    calc
      _ ≤ (m : ℝ) * M (X i ^ n) / r ^ n :=
        div_le_div_of_nonneg_right h (pow_nonneg hr0.le n)
      _ = t 1 n * m := by unfold t; rw [mul_one]; ring
      _ ≤ q ^ n * K * m := mul_le_mul_of_nonneg_right hn hm
      _ = _ := mul_assoc _ _ _
  let N : T →+ ℝ :=
    { toFun := fun u => ∑' n, t u n
      map_zero' := by simp [t]
      map_add' := fun u v => by
        rw [← (hs u).tsum_add (hs v)]
        exact tsum_congr (fun n => by simp only [t, mul_add, map_add, add_div]) }
  refine ⟨N, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v h
    refine Summable.tsum_le_tsum (fun n => ?_) (hs u) (hs v)
    exact div_le_div_of_nonneg_right (hm (hmul _ _ _ h)) (pow_nonneg hr0.le n)
  · have h := (hs 1).le_tsum 0 (fun n _ => ht 1 n)
    exact hpos.trans_le (by simpa [N, t] using h)
  · refine ⟨(∑' n : ℕ, q ^ n) * K, fun w => ?_⟩
    change (∑' n, t (w.map X).prod n) ≤ _
    rw [mul_assoc, ← tsum_mul_right]
    exact Summable.tsum_le_tsum (htest w) (hs _) (hq.mul_right _)
  · intro u
    rw [one_mul, mul_comm r, ← div_le_iff₀ hr0]
    change (∑' n, t (X i * u) n) / r ≤ ∑' n, t u n
    rw [← tsum_div_const, (hs u).tsum_eq_zero_add]
    have shift (n : ℕ) : t (X i * u) n / r = t u (n + 1) := by
      simp only [t, pow_succ, div_div, mul_assoc]
    simp only [shift]
    exact le_add_of_nonneg_left (ht u 0)
  · intro a b c h u
    change (∑' n, t (a * u) n) ≤ c * ∑' n, t (b * u) n
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n => ?_) (hs _) ((hs _).mul_left c)
    unfold t
    rw [mul_left_comm (X i ^ n) a, mul_left_comm (X i ^ n) b, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h _) (pow_nonneg hr0.le n)

end OAI.LinearAlgebra.MatrixExponent.Prices
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Prices

variable {S T : Type*} [CommSemiring S] [CommSemiring T]
    [PartialOrder S] [PartialOrder T] {pad : S → T}

theorem Padding.envelope (hp : Padding pad)
    (hadd : ∀ a b c : T, a ≤ b → a + c ≤ b + c)
    (hmul : ∀ a b c : T, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : T, 0 ≤ a) (hbound : ∀ a : T, ∃ (s : S) (n : ℕ), a ≤ pad s * n)
    (f : S →+* ℝ) (hf : Monotone f) :
    ∃ M : T →+ ℝ, M 1 = 1 ∧ Monotone M ∧
      (∀ s x, M (pad s * x) = f s * M x) ∧
      (∀ x r, M x ≤ r ↔ ∀ s, pad s ≤ x → f s ≤ r) := by
  let V (x : T) : Set ℝ := {r | ∃ s, pad s ≤ x ∧ f s = r}
  let M (x : T) := sSup (V x)
  have hn (x : T) : (V x).Nonempty :=
    ⟨f 0, 0, hp.zero.symm ▸ hzero x, rfl⟩
  have hb (n : ℕ) (s : S) (hs : pad s ≤ (n : T)) : f s ≤ n := by
    induction n generalizing s with
    | zero =>
      rw [Nat.cast_zero, ← hp.zero] at hs
      simpa using hf ((hp.le_iff _ _).mp hs)
    | succ n ih =>
      rw [Nat.cast_succ, ← hp.one] at hs
      obtain ⟨a, b, ha, h1, hab⟩ := hp.split hs
      have he := hf ((hp.le_iff _ _).mp h1)
      rw [map_one] at he
      rw [Nat.cast_succ]
      exact (hf hab).trans (by rw [map_add]; exact add_le_add (ih a ha) he)
  have hbd (x : T) : BddAbove (V x) := by
    obtain ⟨a, n, h⟩ := hbound x
    have ha : 0 ≤ f a := by
      rw [← map_zero f]
      exact hf ((hp.le_iff _ _).mp (hp.zero.symm ▸ hzero _))
    refine ⟨f a * n, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨b, hh, h'⟩ := hp.factor (hs.trans h)
    exact (hf h').trans (by rw [map_mul]; exact mul_le_mul_of_nonneg_left (hb n b hh) ha)
  have lo (x : T) (s : S) (hs : pad s ≤ x) : f s ≤ M x :=
    le_csSup (hbd x) ⟨s, hs, rfl⟩
  have hi (x : T) (r : ℝ) : M x ≤ r ↔ ∀ s, pad s ≤ x → f s ≤ r := by
    refine ⟨fun h s hs => (lo x s hs).trans h, fun h => csSup_le (hn x) ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact h s hs
  have mono : Monotone M := fun x y h => (hi x _).mpr fun s hs => lo y s (hs.trans h)
  have old (s : S) : M (pad s) = f s :=
    le_antisymm ((hi _ _).mpr fun a ha => hf ((hp.le_iff _ _).mp ha)) (lo _ s le_rfl)
  have zero : M 0 = 0 := by rw [← hp.zero, old, map_zero]
  have one : M 1 = 1 := by rw [← hp.one, old, map_one]
  have hsum (x y : T) : M (x + y) = M x + M y := by
    apply le_antisymm
    · refine (hi _ _).mpr fun s hs => ?_
      obtain ⟨a, b, ha, hb, h⟩ := hp.split hs
      exact (hf h).trans (by rw [map_add]; exact add_le_add (lo x a ha) (lo y b hb))
    · apply le_sub_iff_add_le.mp
      refine (hi x _).mpr fun a ha => ?_
      apply le_sub_comm.mp
      refine (hi y _).mpr fun b hb => ?_
      rw [le_sub_iff_add_le', ← map_add]
      apply lo
      refine (hp.pad_add_le _ _).trans ((hadd _ _ _ ha).trans ?_)
      simpa only [add_comm] using hadd _ _ x hb
  refine ⟨{ toFun := M, map_zero' := zero, map_add' := hsum }, one, mono, ?_, hi⟩
  intro s x
  change M (pad s * x) = f s * M x
  have hs : 0 ≤ f s := by rw [← old, ← zero]; exact mono (hzero _)
  apply le_antisymm
  · refine (hi _ _).mpr fun a ha => ?_
    obtain ⟨b, hb, hab⟩ := hp.factor ha
    exact (hf hab).trans (by rw [map_mul]; exact mul_le_mul_of_nonneg_left (lo x b hb) hs)
  · rcases hs.eq_or_lt with hz | hs
    · rw [← hz, zero_mul, ← zero]
      exact mono (hzero _)
    · rw [mul_comm, ← le_div_iff₀ hs]
      refine (hi x _).mpr fun b hb => ?_
      rw [le_div_iff₀ hs, mul_comm, ← map_mul]
      exact lo _ _ (by rw [hp.mul]; exact hmul _ _ _ hb)

end OAI.LinearAlgebra.MatrixExponent.Prices
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Prices

variable {S T I : Type*} [CommSemiring T] [PartialOrder T]

theorem character_of_products
    (hmul : ∀ a b c : T, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : T, 0 ≤ a)
    {X : I → T} {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (M : T →+ ℝ) (hm : Monotone M) (hm1 : 0 < M 1) (hb : ProductBound X p M)
    (hlower : ∀ x ≠ 0, ∃ c, StableLE M 1 x c)
    (hupper : ∀ x, ∃ c ≥ 0, StableLE M x 1 c) :
    ∃ g : T →+* ℝ, Monotone g ∧ (∀ i, g (X i) ≤ p i) ∧
      ∀ a b c, StableLE M a b c → g a ≤ c * g b := by
  classical
  let J := {t : T × T × ℝ // StableLE M t.1 t.2.1 t.2.2 ∨
    ∃ i, X i = t.1 ∧ 1 = t.2.1 ∧ p i < t.2.2}
  let A (j : J) := j.val.1
  let B (j : J) := j.val.2.1
  let C (j : J) := j.val.2.2
  have step (s : Finset J) :
      ∃ N : T →+ ℝ, Monotone N ∧ 0 < N 1 ∧ ProductBound X p N ∧
        (∀ a b c, StableLE M a b c → StableLE N a b c) ∧
        (∀ j ∈ s, StableLE N (A j) (B j) (C j)) := by
    induction s using Finset.induction with
    | empty => exact ⟨M, hm, hm1, hb, fun _ _ _ h => h, by simp⟩
    | @insert j s _ ih =>
      obtain ⟨N, hn, hn1, hN, keep, hs⟩ := ih
      rcases j.property with h | ⟨i, ha, hb, hc⟩
      · refine ⟨N, hn, hn1, hN, keep, fun l hl => ?_⟩
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact keep _ _ _ h
        · exact hs _ hl
      · obtain ⟨R, hr, hr1, hR, hj, preserve⟩ :=
          discount hmul hzero hn hn1 (fun x => by
            obtain ⟨c, hc, h⟩ := hupper x
            exact ⟨c, hc, keep _ _ _ h⟩) hN i (hp i) hc
        refine ⟨R, hr, hr1, hR, fun a b c h => preserve a b c (keep a b c h), fun l hl => ?_⟩
        rcases Finset.mem_insert.mp hl with hl | hl
        · subst l
          simpa only [A, B, C, ← ha, ← hb] using hj
        · exact preserve _ _ _ (hs l hl)
  let fixed : Set J := {j | StableLE M (A j) (B j) (C j)}
  have hl (x : T) (hx : x ≠ 0) : ∃ j ∈ fixed, A j = 1 ∧ B j = x := by
    obtain ⟨c, hc⟩ := hlower x hx
    exact ⟨⟨(1, x, c), Or.inl hc⟩, hc, rfl, rfl⟩
  have hu (x : T) : ∃ j ∈ fixed, A j = x ∧ B j = 1 := by
    obtain ⟨c, _, hc⟩ := hupper x
    exact ⟨⟨(x, 1, c), Or.inl hc⟩, hc, rfl, rfl⟩
  have norm (s : Finset J) : ∃ N : T →+ ℝ, N 1 = 1 ∧ Monotone N ∧
      ∀ j, j ∈ fixed ∨ j ∈ s → ∀ u, N (A j * u) ≤ C j * N (B j * u) := by
    obtain ⟨N, hn, hn1, _, keep, hs⟩ := step s
    let R : T →+ ℝ :=
      { toFun := fun x => N x / N 1
        map_zero' := by rw [map_zero, zero_div]
        map_add' := fun x y => by rw [map_add, add_div] }
    refine ⟨R, div_self hn1.ne', fun _ _ h => div_le_div_of_nonneg_right (hn h) hn1.le, ?_⟩
    intro j hj u
    change N (A j * u) / N 1 ≤ C j * (N (B j * u) / N 1)
    rw [← mul_div_assoc]
    have h := hj.elim (fun h => keep _ _ _ h) (hs j)
    exact div_le_div_of_nonneg_right (h u) hn1.le
  obtain ⟨g, hg, h⟩ := Spectrum.constrained_character hmul hzero A B C fixed hl hu norm
  refine ⟨g, hg, ?_, fun a b c hab => h ⟨(a, b, c), Or.inl hab⟩⟩
  intro i
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  have hl := h ⟨(X i, 1, r), Or.inr ⟨i, rfl, rfl, hr⟩⟩
  simpa only [A, B, C, map_one, mul_one] using hl

variable [CommSemiring S] [PartialOrder S] {pad : S → T}

theorem Padding.weighted_extension (hp : Padding pad)
    (hadd : ∀ a b c : T, a ≤ b → a + c ≤ b + c)
    (hmul : ∀ a b c : T, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : T, 0 ≤ a)
    (f : S →+* ℝ) (hf : Monotone f)
    (hunit : ∀ x ≠ 0, ∃ s, pad s ≤ x ∧ 0 < f s)
    (hbound : ∀ x, ∃ (s : S) (n : ℕ), x ≤ pad s * n)
    (X : I → T) (p : I → ℝ) :
    (∃ g : T →+* ℝ, Monotone g ∧ (∀ s, g (pad s) = f s) ∧ (∀ i, g (X i) ≤ p i)) ↔
      ∀ w : List I, ∀ s, pad s ≤ (w.map X).prod → f s ≤ (w.map p).prod := by
  constructor
  · rintro ⟨g, hg, he, hu⟩ w s h
    have hn (x : T) : 0 ≤ g x := by rw [← map_zero g]; exact hg (hzero _)
    have ht (w : List I) : g (w.map X).prod ≤ (w.map p).prod := by
      induction w with
      | nil => simp
      | cons i w ih =>
        simp only [List.map_cons, List.prod_cons, map_mul]
        exact mul_le_mul (hu i) ih (hn _) ((hn _).trans (hu i))
    rw [← he]
    exact (hg h).trans (ht w)
  · intro h
    obtain ⟨M, h1, hm, he, hu⟩ := hp.envelope hadd hmul hzero hbound f hf
    have hb : ProductBound X p M :=
      ⟨1, fun w => by rw [one_mul]; exact (hu _ _).mpr (h w)⟩
    have hn (i : I) : 0 ≤ p i := by
      simpa using h [i] 0 (by rw [hp.zero]; exact hzero _)
    have hlower (x : T) (hx : x ≠ 0) : ∃ c, StableLE M 1 x c := by
      obtain ⟨s, h, hs⟩ := hunit x hx
      refine ⟨(f s)⁻¹, fun u => ?_⟩
      rw [le_inv_mul_iff₀ hs, one_mul, ← he, mul_comm (pad s), mul_comm x]
      exact hm (hmul _ _ _ h)
    have hupper (x : T) : ∃ c ≥ 0, StableLE M x 1 c := by
      obtain ⟨s, n, h⟩ := hbound x
      have hs : 0 ≤ f s := by
        rw [← map_zero f]
        exact hf ((hp.le_iff _ _).mp (hp.zero.symm ▸ hzero _))
      refine ⟨f s * (n : ℝ), mul_nonneg hs (Nat.cast_nonneg _), fun u => ?_⟩
      rw [one_mul, mul_assoc, ← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul,
        ← he, ← mul_assoc, mul_comm x, mul_comm (pad s * n)]
      exact hm (hmul _ _ _ h)
    obtain ⟨g, hg, hb, hs⟩ :=
      character_of_products hmul hzero hn M hm (by rw [h1]; exact zero_lt_one) hb hlower hupper
    refine ⟨g, hg, ?_, hb⟩
    intro s
    apply le_antisymm
    · have hl := hs (pad s) 1 (f s) (fun u => by rw [one_mul, he])
      simpa using hl
    · rcases le_or_gt (f s) 0 with h | h
      · exact h.trans (by rw [← map_zero g]; exact hg (hzero _))
      · have hl := hs 1 (pad s) (f s)⁻¹ (fun u => by rw [one_mul, he, inv_mul_cancel_left₀ h.ne'])
        rwa [map_one, le_inv_mul_iff₀ h, mul_one] at hl

theorem Padding.extension (hp : Padding pad)
    (hadd : ∀ a b c : T, a ≤ b → a + c ≤ b + c)
    (hmul : ∀ a b c : T, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : T, 0 ≤ a) (hunit : ∀ a : T, a ≠ 0 → 1 ≤ a)
    (hbound : ∀ a : T, ∃ n : ℕ, a ≤ (n : T))
    (f : S →+* ℝ) (hf : Monotone f) (X : I → T) (p : I → ℝ) :
    (∃ g : T →+* ℝ, Monotone g ∧ (∀ s, g (pad s) = f s) ∧ (∀ i, g (X i) ≤ p i)) ↔
      ∀ w : List I, ∀ s, pad s ≤ (w.map X).prod → f s ≤ (w.map p).prod := by
  refine hp.weighted_extension hadd hmul hzero f hf ?_ ?_ X p
  · exact fun x hx => ⟨1, by rw [hp.one]; exact hunit x hx, by simp⟩
  · intro x
    obtain ⟨n, hn⟩ := hbound x
    exact ⟨1, n, by simpa only [hp.one, one_mul] using hn⟩

end OAI.LinearAlgebra.MatrixExponent.Prices
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices

variable {S T : Type*} [CommSemiring S] [CommSemiring T] [PartialOrder S] [PartialOrder T]

structure ExtensionData (pad : S → T) (f : S →+* ℝ) : Prop where
  padLaw : Padding pad
  mono : Monotone f
  add (a b c : T) : a ≤ b → a + c ≤ b + c
  mul (a b c : T) : a ≤ b → c * a ≤ c * b
  zero (a : T) : 0 ≤ a
  lower : ∀ x ≠ 0, ∃ s, pad s ≤ x ∧ 0 < f s
  upper : ∀ x, ∃ (s : S) (n : ℕ), x ≤ pad s * n

def assisted (pad : S → T) (f : S →+* ℝ) (A : T) : ℝ :=
  sSup {r | ∃ (m : ℕ) (B : S), 0 < m ∧ pad B ≤ A ^ m ∧ r = f B ^ (m : ℝ)⁻¹}

namespace ExtensionData
variable {pad : S → T} {f : S →+* ℝ} (H : ExtensionData pad f)
include H

theorem extension_iff {I : Type*} (X : I → T) (p : I → ℝ) :
    (∃ g : T →+* ℝ, Monotone g ∧ (∀ B, g (pad B) = f B) ∧ (∀ i, g (X i) ≤ p i)) ↔
      ∀ w : List I, ∀ B, pad B ≤ (w.map X).prod → f B ≤ (w.map p).prod :=
  H.padLaw.weighted_extension H.add H.mul H.zero f H.mono H.lower H.upper X p

theorem exists_extension :
    ∃ g : T →+* ℝ, Monotone g ∧ ∀ B, g (pad B) = f B := by
  obtain ⟨g, hg, he, _⟩ := (H.extension_iff (fun _ : Empty => 1) (fun _ => 1)).mpr
    (by
      intro w B h
      cases w with
      | nil =>
        change pad B ≤ 1 at h
        rw [← H.padLaw.one] at h
        simpa using H.mono ((H.padLaw.le_iff B 1).mp h)
      | cons i _ => exact i.elim)
  exact ⟨g, hg, he⟩

private theorem nonneg (A : S) : 0 ≤ f A := by
  rw [← map_zero f]
  exact H.mono ((H.padLaw.le_iff _ _).mp (H.padLaw.zero.symm ▸ H.zero _))

private theorem value_nonneg {g : T →+* ℝ} (hg : Monotone g) (B : T) :
    0 ≤ g B := by simpa using hg (H.zero B)

theorem assisted_minimum (A : T) :
    IsLeast {r | ∃ g : T →+* ℝ,
      Monotone g ∧ (∀ B, g (pad B) = f B) ∧ g A = r} (assisted pad f A) := by
  let V : Set ℝ := {r | ∃ (m : ℕ) (B : S), 0 < m ∧ pad B ≤ A ^ m ∧
    r = f B ^ (m : ℝ)⁻¹}
  have hv : 0 ∈ V :=
    ⟨1, 0, by decide, by rw [H.padLaw.zero]; exact H.zero _, by simp⟩
  have upper (g : T →+* ℝ) (hg : Monotone g) (he : ∀ B, g (pad B) = f B) :
      g A ∈ upperBounds V := by
    rintro _ ⟨m, B, hm, hB, rfl⟩
    rw [Real.rpow_inv_le_iff_of_pos (H.nonneg _) (H.value_nonneg hg _) (Nat.cast_pos.mpr hm),
      Real.rpow_natCast, ← map_pow, ← he]
    exact hg hB
  have lower (g : T →+* ℝ) (hg : Monotone g) (he : ∀ B, g (pad B) = f B) :
      assisted pad f A ≤ g A := csSup_le ⟨0, hv⟩ (upper g hg he)
  have hb : BddAbove V := by
    obtain ⟨g, hg, he⟩ := H.exists_extension
    exact ⟨g A, upper g hg he⟩
  have hp : 0 ≤ assisted pad f A := le_csSup hb hv
  have test (m : ℕ) (B : S) (h : pad B ≤ A ^ m) : f B ≤ assisted pad f A ^ m := by
    by_cases hm : m = 0
    · subst m
      rw [pow_zero, ← H.padLaw.one] at h
      simpa using H.mono ((H.padLaw.le_iff B 1).mp h)
    · have hm' := Nat.pos_of_ne_zero hm
      rw [← Real.rpow_natCast, ← Real.rpow_inv_le_iff_of_pos (H.nonneg _) hp
        (Nat.cast_pos.mpr hm')]
      exact le_csSup hb ⟨m, B, hm', h, rfl⟩
  obtain ⟨g, hg, he, hA⟩ := (H.extension_iff (fun _ : Unit => A) (fun _ => assisted pad f A)).mpr
    (by
      intro w B h
      have hm : pad B ≤ (List.replicate w.length A).prod := by simpa using h
      have hA := hm.trans_eq (List.prod_replicate w.length A)
      simpa [List.prod_replicate] using test w.length B hA)
  refine ⟨⟨g, hg, he, le_antisymm (hA ()) (lower g hg he)⟩, ?_⟩
  rintro _ ⟨g', hg', he', rfl⟩
  exact lower g' hg' he'

theorem assisted_extension_iff {I : Type*}
    (X : I → T) (p : I → ℝ) :
    (∃ g : T →+* ℝ, Monotone g ∧
      (∀ B, g (pad B) = f B) ∧ (∀ i, g (X i) ≤ p i)) ↔
      ∀ w : List I, assisted pad f (w.map X).prod ≤ (w.map p).prod := by
  constructor
  · rintro ⟨g, hg, he, hu⟩ w
    refine ((H.assisted_minimum _).2 ⟨g, hg, he, rfl⟩).trans ?_
    induction w with
    | nil => simp
    | cons i w ih =>
      simp only [List.map_cons, List.prod_cons]
      refine (g.map_mul _ _).trans_le ?_
      exact mul_le_mul (hu i) ih (H.value_nonneg hg _) ((H.value_nonneg hg _).trans (hu i))
  · intro h
    refine (H.extension_iff X p).mpr fun w B hB => ?_
    obtain ⟨g, hg, he, hA⟩ := (H.assisted_minimum (w.map X).prod).1
    exact ((he B).symm.trans_le (hg hB)).trans (hA.trans_le (h w))

theorem interpolate
    (g h : T →+* ℝ) (hg : Monotone g) (hh : Monotone h)
    (eg : ∀ B, g (pad B) = f B) (eh : ∀ B, h (pad B) = f B)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ k : T →+* ℝ, Monotone k ∧ (∀ B, k (pad B) = f B) ∧
      ∀ A, k A ≤ g A ^ t * h A ^ (1 - t) := by
  let p (A : T) := g A ^ t * h A ^ (1 - t)
  have ep (w : List (T)) : p w.prod = (w.map p).prod := by
    induction w with
    | nil => simp [p]
    | cons X w ih =>
      rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]
      unfold p
      rw [map_mul, map_mul, Real.mul_rpow (H.value_nonneg hg _) (H.value_nonneg hg _),
        Real.mul_rpow (H.value_nonneg hh _) (H.value_nonneg hh _)]
      exact mul_mul_mul_comm _ _ _ _
  apply (H.extension_iff id p).mpr
  intro w B hB
  rw [List.map_id] at hB
  rw [← ep]
  have hz := H.nonneg B
  have ht1 := sub_nonneg.mpr ht'
  have e : f B = f B ^ t * f B ^ (1 - t) := by
    rw [← Real.rpow_add_of_nonneg hz ht ht1, add_sub_cancel, Real.rpow_one]
  rw [e]
  exact mul_le_mul (Real.rpow_le_rpow hz ((eg B).symm.trans_le (hg hB)) ht)
    (Real.rpow_le_rpow hz ((eh B).symm.trans_le (hh hB)) ht1)
    (Real.rpow_nonneg hz _) (Real.rpow_nonneg (H.value_nonneg hg _) _)

end ExtensionData
end OAI.LinearAlgebra.MatrixExponent.Prices
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S U : Type} [Field K] [Fintype S] [Nonempty S] [Fintype U]

private theorem data (f : Tensor K S →+* ℝ) (hf : Monotone f) :
    Prices.ExtensionData (pad U) f := by
  refine ⟨padding U, hf, add_le_add_right, mul_le_mul_left, zero_le, ?_, ?_⟩
  · intro x hx
    exact ⟨1, by rw [(padding U).one]; exact one_le x hx, by simp⟩
  · intro x
    obtain ⟨n, hn⟩ := exists_bound x
    exact ⟨1, n, by rw [(padding U).one, one_mul]; exact hn⟩

theorem extension_iff {I : Type*} (f : Tensor K S →+* ℝ) (hf : Monotone f)
    (X : I → Tensor K (S ⊕ U)) (p : I → ℝ) :
    (∃ g : Tensor K (S ⊕ U) →+* ℝ, Monotone g ∧
      (∀ B, g (pad U B) = f B) ∧ (∀ i, g (X i) ≤ p i)) ↔
      ∀ w : List I, ∀ B, pad U B ≤ (w.map X).prod → f B ≤ (w.map p).prod :=
  (data (U := U) f hf).extension_iff X p

theorem exists_extension (f : Tensor K S →+* ℝ) (hf : Monotone f) :
    ∃ g : Tensor K (S ⊕ U) →+* ℝ, Monotone g ∧ ∀ B, g (pad U B) = f B :=
  (data (U := U) f hf).exists_extension

def assisted (f : Tensor K S →+* ℝ) (A : Tensor K (S ⊕ U)) : ℝ :=
  Prices.assisted (pad U) f A

theorem assisted_minimum (f : Tensor K S →+* ℝ) (hf : Monotone f) (A : Tensor K (S ⊕ U)) :
    IsLeast {r | ∃ g : Tensor K (S ⊕ U) →+* ℝ,
      Monotone g ∧ (∀ B, g (pad U B) = f B) ∧ g A = r} (assisted f A) :=
  (data (U := U) f hf).assisted_minimum A

theorem assisted_extension_iff {I : Type*} (f : Tensor K S →+* ℝ) (hf : Monotone f)
    (X : I → Tensor K (S ⊕ U)) (p : I → ℝ) :
    (∃ g : Tensor K (S ⊕ U) →+* ℝ, Monotone g ∧
      (∀ B, g (pad U B) = f B) ∧ (∀ i, g (X i) ≤ p i)) ↔
      ∀ w : List I, assisted f (w.map X).prod ≤ (w.map p).prod :=
  (data (U := U) f hf).assisted_extension_iff X p

theorem interpolate (f : Tensor K S →+* ℝ) (hf : Monotone f)
    (g h : Tensor K (S ⊕ U) →+* ℝ) (hg : Monotone g) (hh : Monotone h)
    (eg : ∀ B, g (pad U B) = f B) (eh : ∀ B, h (pad U B) = f B)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ k : Tensor K (S ⊕ U) →+* ℝ, Monotone k ∧ (∀ B, k (pad U B) = f B) ∧
      ∀ A, k A ≤ g A ^ t * h A ^ (1 - t) :=
  (data (U := U) f hf).interpolate g h hg hh eg eh ht ht'

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
open Set
open scoped NNReal

variable {K S : Type} [Field K] [Fintype S]

def values (d : ℝ) (f : Tensor K S →+* ℝ) (A : Tensor K S) : ℝ :=
  d * (Real.log (f A) / Real.log 2)

variable (K S) in
def ordinary (D : ℝ) : Set (Tensor K S → ℝ) :=
  {P | ∃ d ∈ Icc 0 D, ∃ f : Tensor K S →+* ℝ, Monotone f ∧ P = values d f}

variable [Nonempty S]

theorem value_one_le {f : Tensor K S →+* ℝ} (hf : Monotone f) {A : Tensor K S}
    (h : A ≠ 0) : 1 ≤ f A := by
  simpa using hf (one_le A h)

theorem values_nonneg {d : ℝ} (hd : 0 ≤ d) {f : Tensor K S →+* ℝ} (hf : Monotone f)
    (A : Tensor K S) : 0 ≤ values d f A := by
  by_cases h : A = 0
  · simp [values, h]
  exact mul_nonneg hd (div_nonneg (Real.log_nonneg (value_one_le hf h)) (Real.log_nonneg (by norm_num)))

theorem compact_ordinary (D : ℝ) : IsCompact (ordinary K S D) := by
  let T := Tensor K S
  let v (x : ℝ × (T → ℝ≥0)) (a : T) := x.1 * (Real.log (max 1 (x.2 a : ℝ)) / Real.log 2)
  have hv : Continuous v := by
    apply continuous_pi
    intro a
    have h : Continuous (fun x : ℝ × (T → ℝ≥0) => max 1 (x.2 a : ℝ)) := by fun_prop
    exact continuous_fst.mul ((h.log (fun x => (zero_lt_one.trans_le (le_max_left _ _)).ne')).div_const _)
  have ev (d : ℝ) (g : T → ℝ≥0) (f : T →+* ℝ) (hf : Monotone f) (he : ∀ A, ↑(g A) = f A) :
      v (d, g) = values d f := by
    funext A
    unfold v values
    rw [he]
    by_cases h : A = 0
    · simp [h]
    · rw [max_eq_right (value_one_le hf h)]
  have h : ordinary K S D = v '' (Icc 0 D ×ˢ Spectrum.points T) := by
    ext P
    constructor
    · rintro ⟨d, hd, f, hf, rfl⟩
      have hn (A : T) : 0 ≤ f A := by simpa using hf (zero_le A)
      let g : T →+* ℝ≥0 :=
        { toFun := fun A => ⟨f A, hn A⟩
          map_zero' := Subtype.ext (map_zero f)
          map_one' := Subtype.ext (map_one f)
          map_add' := fun a b => Subtype.ext (f.map_add a b)
          map_mul' := fun a b => Subtype.ext (f.map_mul a b) }
      exact ⟨(d, g), ⟨hd, g, hf, rfl⟩, ev d g f hf (fun _ => rfl)⟩
    · rintro ⟨⟨d, g⟩, ⟨hd, f, hf, he⟩, rfl⟩
      let f' := NNReal.toRealHom.comp f
      have hf' : Monotone f' := hf
      refine ⟨d, hd, f', hf', ev d g f' hf' ?_⟩
      intro A
      exact congrArg NNReal.toReal (congrFun he A).symm
  rw [h]
  exact (isCompact_Icc.prod (Spectrum.compact_points exists_bound)).image hv

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral

variable {K S T : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
variable {Y : Type*} [MetricSpace Y]

def Realized (x : S → Y) (P : Tensor K S → ℝ) (D : ℝ) : Prop :=
  (∀ a b, dist (x a) (x b) ≤ D) ∧
  ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U] (z : U → Y),
    (∀ i j, dist (Sum.elim x z i) (Sum.elim x z j) ≤ 2 * D) →
    ∃ Q ∈ Tensor.ordinary K (S ⊕ U) (2 * D * Fintype.card (S ⊕ U)),
      (∀ A, Q (Tensor.pad U A) = P A) ∧
      ∀ i j, Q (Tensor.wire K i j 2) = dist (Sum.elim x z i) (Sum.elim x z j)

theorem Realized.zero {x : S → Y} {P : Tensor K S → ℝ} {D : ℝ} (h : Realized x P D) :
    P 0 = 0 := by
  let i := Classical.arbitrary S
  have hD : 0 ≤ D := dist_nonneg.trans (h.1 i i)
  have hd (a b : S) : dist (x a) (x b) ≤ 2 * D := (h.1 a b).trans (by linarith)
  obtain ⟨_, ⟨d, _, f, _, rfl⟩, he, _⟩ := h.2 S x (fun j k => by cases j <;> cases k <;> exact hd _ _)
  rw [← he, (Tensor.padding S).zero]
  simp [Tensor.values]

variable (K Y) in
def SpectralSpace : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (x : S → Y),
    ∃ P : Tensor K S → ℝ, (∀ a b, P (Tensor.wire K a b 2) = dist (x a) (x b)) ∧
      ∀ D : ℝ, 0 < D → (∀ a b, dist (x a) (x b) ≤ D) → Realized x P D

variable (K) in
def Represents [Fintype T] [DecidableEq T] (P : Tensor K T → ℝ) (x : T → Y) : Prop :=
  (∀ a b, P (Tensor.wire K a b 2) = dist (x a) (x b)) ∧
    ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (z : S → T) (D : ℝ),
      0 < D → (∀ a b, dist (x (z a)) (x (z b)) ≤ D) →
        Realized (x ∘ z) (P ∘ Tensor.place z) D

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  (U : Type) [Fintype U] [DecidableEq U]

theorem pad_shared (V : Finset S) (n : ℕ) :
    pad U (shared K V n) = shared K (V.image Sum.inl) n := by
  rw [← place_inl, place_shared]

theorem pad_wire (a b : S) (n : ℕ) :
    pad U (wire K a b n) = wire K (.inl a) (.inl b) n := by
  simp [wire, pad_shared]

variable {U}

theorem dist_pad {f : Tensor K S →+* ℝ} {g : Tensor K (S ⊕ U) →+* ℝ}
    (h : ∀ B, g (pad U B) = f B) (a b : S) :
    dist g (.inl a) (.inl b) = dist f a b := by
  unfold dist
  rw [← pad_wire, h]

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S U : Type} [Field K] [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U]

def foldSites (a : U → S) : Tensor K (S ⊕ U) →+* Tensor K S :=
  group (Sum.elim id a) (fun s => ⟨.inl s, rfl⟩)

theorem foldSites_mono (a : U → S) : Monotone (foldSites (K := K) a) := group_mono _ _

theorem foldSites_wire (a : U → S) (x y : S ⊕ U) (n : ℕ) :
    foldSites a (wire K x y n) = wire K (Sum.elim id a x) (Sum.elim id a y) n :=
  group_wire _ _ x y n

theorem foldSites_pad [Nonempty S] (a : U → S) (B : Tensor K S) :
    foldSites a (pad U B) = B := group_pad _ _ (fun _ => rfl) B

def Between (f : Tensor K S →+* ℝ) (a x b : S) (t : ℝ) : Prop :=
  dist f a x = t * dist f a b ∧ dist f x b = (1 - t) * dist f a b

theorem between_of_le (f : Tensor K S →+* ℝ) (hf : Monotone f) {a x b : S} {t : ℝ}
    (ha : dist f a x ≤ t * dist f a b) (hb : dist f x b ≤ (1 - t) * dist f a b) :
    Between f a x b t := by
  have h := dist_triangle f hf a x b
  constructor <;> linarith

theorem geodesic [Nonempty S] (f : Tensor K S →+* ℝ) (hf : Monotone f)
    (a b : U → S) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ g : Tensor K (S ⊕ U) →+* ℝ, Monotone g ∧ (∀ B, g (pad U B) = f B) ∧
      (∀ i, Between g (.inl (a i)) (.inr i) (.inl (b i)) t) ∧
      (∀ X, g X ≤ f (foldSites a X) ^ (1 - t) * f (foldSites b X) ^ t) := by
  let v (c : U → S) := f.comp (foldSites c)
  have hv (c : U → S) : Monotone (v c) := hf.comp (foldSites_mono c)
  have he (c : U → S) (B : Tensor K S) : v c (pad U B) = f B :=
    congrArg f (foldSites_pad c B)
  obtain ⟨g, hg, eg, h⟩ := interpolate f hf (v b) (v a) (hv b) (hv a) (he b) (he a) ht ht'
  have hu (X : Tensor K (S ⊕ U)) : g X ≤ f (foldSites a X) ^ (1 - t) * f (foldSites b X) ^ t :=
    (h X).trans_eq (mul_comm _ _)
  refine ⟨g, hg, eg, ?_, hu⟩
  have hd (x y : S ⊕ U) : dist g x y ≤
      (1 - t) * dist f (Sum.elim id a x) (Sum.elim id a y) +
      t * dist f (Sum.elim id b x) (Sum.elim id b y) := by
    have hxy := hu (wire K x y 2)
    rw [foldSites_wire, foldSites_wire, price_wire g hg _ _ (by decide),
      price_wire f hf _ _ (by decide), price_wire f hf _ _ (by decide)] at hxy
    have hpos : 0 < (2 : ℝ) := by norm_num
    simp only [Nat.cast_ofNat, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos] at hxy
    have hd := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hxy
    simpa only [mul_comm] using hd
  intro i
  apply between_of_le g hg
  · simpa [dist_pad eg, dist_self] using hd (.inl (a i)) (.inr i)
  · simpa [dist_pad eg, dist_self] using hd (.inr i) (.inl (b i))

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior

structure Product (F : Type*) (X Y : Type) where
  left : X → F
  right : Y → F

def Product.apply {F : Type*} [Mul F] {X Y : Type} (p : Product F X Y) (x : X) (y : Y) :=
  p.left x * p.right y

def Private {F : Type*} [Field F] {X Y Z : Type} (M : Z → X → Y → F) (r : ℕ) : Prop :=
  ∃ (a : Z → Product F X Y) (b : Fin r → Product F X Y) (c : Z → Fin r → F),
    ∀ z x y, M z x y = (a z).apply x y + ∑ l, c z l * (b l).apply x y

def PrivateProducts (F : Type*) [Field F] (i j k r : ℕ) : Prop :=
  Private (fun (z : Pos i j) (x : Pos i k) (y : Pos k j) =>
    if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then (1 : F) else 0) r

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
end
