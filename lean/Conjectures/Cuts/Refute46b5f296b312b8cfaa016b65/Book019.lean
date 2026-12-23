import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book007
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book009
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book012
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S T U V : Type} [Field K]
  [Fintype S] [Fintype T] [Fintype U] [Fintype V]
  [DecidableEq S] [DecidableEq T] [DecidableEq U] [DecidableEq V]

private theorem place_prod {I : Type*} (f : S → T) (X : I → Tensor K S) (w : List I) :
    place f (w.map X).prod = (w.map (fun i => place f (X i))).prod := by
  induction w with
  | nil => exact place_one f
  | cons i w ih => rw [List.map_cons, List.prod_cons, place_mul, ih]; rfl

variable [Nonempty S]

theorem enlarge_base {I : Type*} (f : Tensor K (S ⊕ V) →+* ℝ) (hf : Monotone f)
    (X : I → Tensor K (S ⊕ U)) (p : I → ℝ)
    (ht : ∀ w : List I, ∀ B, pad U B ≤ (w.map X).prod → f (pad V B) ≤ (w.map p).prod) :
    ∃ g : Tensor K ((S ⊕ V) ⊕ U) →+* ℝ, Monotone g ∧
      (∀ B, g (pad U B) = f B) ∧ ∀ i, g (place (Sum.map Sum.inl id) (X i)) ≤ p i := by
  apply (extension_iff f hf (fun i => place (Sum.map Sum.inl id) (X i)) p).mpr
  intro w B hB
  rw [← place_prod] at hB
  obtain ⟨C, hC, hX⟩ := close_extra hB
  exact (hf hC).trans (ht w C hX)

theorem place_sum_inl (x : S → T) (z : U → T) (A : Tensor K S) :
    place (Sum.elim x z) (pad U A) = place x A := by
  rw [← place_inl, ← place_comp]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S T U V : Type} [Field K]
  [Fintype S] [Fintype T] [Fintype U] [Fintype V]
  [DecidableEq S] [DecidableEq T] [DecidableEq U] [DecidableEq V]
  [Nonempty S] [Nonempty T] [Nonempty V]

def Agree (P : Tensor K V → ℝ) (Q : Tensor K T → ℝ) (x : S → V) (y : S → T) : Prop :=
  ∀ A, P (place x A) = Q (place y A)

def gap (P : Tensor K S → ℝ) (a b : S) : ℝ := P (wire K a b 2)

def AtFraction (P : Tensor K S → ℝ) (a x b : S) (t : ℝ) : Prop :=
  gap P a x = t * gap P a b ∧ gap P x b = (1 - t) * gap P a b

omit [Nonempty S] [Nonempty T] [Nonempty V] in
theorem Agree.gap {P : Tensor K V → ℝ} {Q : Tensor K T → ℝ} {x : S → V} {y : S → T}
    (h : Agree P Q x y) (a b : S) : gap P (x a) (x b) = gap Q (y a) (y b) := by
  simpa only [Tensor.gap, place_wire] using h (wire K a b 2)

omit [Nonempty S] [Nonempty T] [Nonempty V] in
theorem Agree.comp {P : Tensor K V → ℝ} {Q : Tensor K T → ℝ} {x : S → V} {y : S → T}
    (h : Agree P Q x y) (e : U → S) : Agree P Q (x ∘ e) (y ∘ e) := by
  intro A
  rw [place_comp, place_comp, h]

structure Cap (P : Tensor K S → ℝ) : Prop where
  unit : P 1 = 0
  nonneg : ∀ A, 0 ≤ P A
  mono : Monotone P
  sub : ∀ A B, P (A * B) ≤ P A + P B

omit [DecidableEq S] in
theorem cap_ordinary {P : Tensor K S → ℝ} {D : ℝ} (h : P ∈ ordinary K S D) : Cap P := by
  obtain ⟨d, hd, f, hf, rfl⟩ := h
  have hi := values_nonneg hd.1 hf
  have hz : values d f 0 = 0 := by simp [values]
  refine ⟨by simp [values], hi, ?_, ?_⟩
  · intro A B h
    by_cases ha : A = 0
    · rw [ha, hz]
      exact hi B
    have hl := Real.log_le_log (zero_lt_one.trans_le (value_one_le hf ha)) (hf h)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl (Real.log_nonneg (by norm_num))) hd.1
  · intro A B
    by_cases ha : A = 0
    · rw [ha, zero_mul, hz, zero_add]; exact hi _
    by_cases hb : B = 0
    · rw [hb, mul_zero, hz, add_zero]; exact hi _
    unfold values
    rw [map_mul, Real.log_mul (zero_lt_one.trans_le (value_one_le hf ha)).ne'
      (zero_lt_one.trans_le (value_one_le hf hb)).ne', add_div, mul_add]

omit [Nonempty S] [Nonempty T] in
theorem Cap.place {P : Tensor K T → ℝ} (h : Cap P) (x : S → T) : Cap (P ∘ Tensor.place x) where
  unit := by rw [Function.comp_apply, place_one, h.unit]
  nonneg _ := h.nonneg _
  mono := h.mono.comp (place_mono x)
  sub A B := by simp only [Function.comp_apply, place_mul]; exact h.sub _ _

omit [DecidableEq S] [Nonempty S] in
theorem Cap.weighted {J : Type*} [Fintype J] {P : J → Tensor K S → ℝ}
    (h : ∀ j, Cap (P j)) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) :
    Cap (fun A => ∑ j, w j * P j A) where
  unit := by simp [(h _).unit]
  nonneg A := Finset.sum_nonneg fun j _ => mul_nonneg (hw j) ((h j).nonneg A)
  mono := fun _ _ hab => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ((h j).mono hab) (hw j)
  sub A B := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left ((h j).sub A B) (hw j)).trans_eq
      (mul_add _ _ _)

omit [DecidableEq S] in
private theorem values_le {d : ℝ} (hd : 0 < d) {f : Tensor K S →+* ℝ} (hf : Monotone f)
    (A : Tensor K S) {r : ℝ} (hr : 0 ≤ r) : values d f A ≤ r ↔ f A ≤ (2 : ℝ) ^ (r / d) := by
  by_cases h : A = 0
  · simp [values, h, hr, Real.rpow_nonneg]
  have hp := zero_lt_one.trans_le (value_one_le hf h)
  have ht : 0 < (2 : ℝ) := by norm_num
  rw [values, mul_comm d, ← le_div_iff₀ hd, div_le_iff₀ (Real.log_pos (by norm_num)),
    ← Real.log_rpow ht, Real.log_le_log_iff hp (Real.rpow_pos_of_pos ht _)]

theorem Cap.geodesic_le {D : ℝ} {P : Tensor K V → ℝ} (hP : P ∈ ordinary K V D)
    {Q : Tensor K (S ⊕ U) → ℝ} (hQ : Cap Q) (x : S → V) (p : U → V)
    (h : ∀ A, P (Tensor.place x A) ≤ Q (pad U A))
    (he : ∀ u, ∃ a b t, AtFraction P (x a) (p u) (x b) t ∧
      gap Q (.inl a) (.inr u) ≤ gap P (x a) (p u) ∧
      gap Q (.inr u) (.inl b) ≤ gap P (p u) (x b)) :
    ∀ A, P (Tensor.place (Sum.elim x p) A) ≤ Q A := by
  obtain ⟨d, hd, f, hf, rfl⟩ := hP
  rcases hd.1.eq_or_lt with rfl | hd
  · exact fun A => by simpa [values] using hQ.nonneg A
  let e := Sum.elim x id
  have es : Function.Surjective e := fun v => ⟨.inr v, rfl⟩
  let f' := f.comp (group e es)
  have hf' : Monotone f' := hf.comp (group_mono e es)
  let v (A : Tensor K (S ⊕ U)) := (2 : ℝ) ^ (Q A / d)
  have prod (w : List (Tensor K (S ⊕ U))) : v w.prod ≤ (w.map v).prod := by
    induction w with
    | nil => simp [v, hQ.unit]
    | cons A w ih =>
      rw [List.prod_cons, List.map_cons, List.prod_cons]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (show 0 ≤ v A by unfold v; positivity))
      unfold v
      rw [← Real.rpow_add (by norm_num), ← add_div]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_div_of_nonneg_right (hQ.sub _ _) hd.le)
  obtain ⟨k, hk, ek, hkp⟩ := enlarge_base f' hf' id v (fun w A ha => by
    rw [List.map_id] at ha
    change f (Tensor.place (Sum.elim x id) (pad V A)) ≤ _
    rw [place_sum_inl]
    exact ((values_le hd hf _ (hQ.nonneg _)).mp ((h A).trans (hQ.mono ha))).trans (prod w))
  let L : S ⊕ U → (S ⊕ V) ⊕ U := Sum.inl ∘ Sum.map id p
  let R : S ⊕ U → (S ⊕ V) ⊕ U := Sum.map Sum.inl id
  have left (A : Tensor K (S ⊕ U)) : k (Tensor.place L A) = f (Tensor.place (Sum.elim x p) A) := by
    rw [show L = Sum.inl ∘ Sum.map id p from rfl, place_comp, place_inl, ek]
    change f (Tensor.place e (Tensor.place (Sum.map id p) A)) = _
    rw [← place_comp, show e ∘ Sum.map id p = Sum.elim x p by funext i; cases i <;> rfl]
  have dl (i j) : dist k (L i) (L j) = dist f (Sum.elim x p i) (Sum.elim x p j) := by
    unfold dist
    rw [← place_wire L, left, place_wire]
  have right (A : Tensor K (S ⊕ U)) : values d k (Tensor.place R A) ≤ Q A :=
    (values_le hd hk _ (hQ.nonneg _)).mpr (hkp A)
  have dr (i j) : d * dist k (R i) (R j) ≤ gap Q i j := by
    have H := right (wire K i j 2)
    rw [place_wire] at H
    exact H
  have same : ∀ i, dist k (L i) (R i) = 0 := by
    rintro (s | u)
    · exact dist_self _ _
    obtain ⟨a, b, t, hp, hq, hq'⟩ := he u
    have key {z w u : ℝ} (h : d * z = u * (d * w)) : z = u * w := by
      rw [mul_left_comm u] at h
      exact mul_left_cancel₀ hd.ne' h
    have hm : Between f (x a) (p u) (x b) t := ⟨key hp.1, key hp.2⟩
    have hx : Between k (L (.inl a)) (L (.inr u)) (L (.inl b)) t := by
      simpa only [Between, dl, Sum.elim_inl, Sum.elim_inr] using hm
    have hy : Between k (L (.inl a)) (R (.inr u)) (L (.inl b)) t := by
      apply between_of_le k hk
      · rw [dl]
        have hh : d * _ ≤ d * dist f (x a) (p u) := (dr (.inl a) (.inr u)).trans hq
        exact (le_of_mul_le_mul_left hh hd).trans_eq hm.1
      · rw [dl]
        have hh : d * _ ≤ d * dist f (p u) (x b) := (dr (.inr u) (.inl b)).trans hq'
        exact (le_of_mul_le_mul_left hh hd).trans_eq hm.2
    have H := busemann k hk hx.1 hx.2 hy.1 hy.2
    rw [dist_self, dist_self, mul_zero, mul_zero, add_zero] at H
    exact le_antisymm H (dist_nonneg _ hk _ _)
  intro A
  unfold values
  rw [← left, price_place_eq k hk L R same]
  exact right A

private theorem determine_le {D E : ℝ} {P : Tensor K V → ℝ} {Q : Tensor K T → ℝ}
    (hP : P ∈ ordinary K V D) (hQ : Q ∈ ordinary K T E)
    {x : S → V} {y : S → T} (h : Agree P Q x y)
    (p : U → V) (q : U → T) (a b : U → S) (t : U → ℝ)
    (hp : ∀ i, AtFraction P (x (a i)) (p i) (x (b i)) (t i))
    (hq : ∀ i, AtFraction Q (y (a i)) (q i) (y (b i)) (t i))
    (A : Tensor K (S ⊕ U)) : P (place (Sum.elim x p) A) ≤ Q (place (Sum.elim y q) A) := by
  apply Cap.geodesic_le hP ((cap_ordinary hQ).place (Sum.elim y q)) x p
  · intro B
    rw [Function.comp_apply, place_sum_inl, h]
  · intro i
    refine ⟨a i, b i, t i, hp i, ?_, ?_⟩
    · rw [gap, Function.comp_apply, place_wire]
      exact ((hq i).1.trans ((congrArg _ (h.gap _ _).symm).trans (hp i).1.symm)).le
    · rw [gap, Function.comp_apply, place_wire]
      exact ((hq i).2.trans ((congrArg _ (h.gap _ _).symm).trans (hp i).2.symm)).le

theorem Agree.extend {D E : ℝ} {P : Tensor K V → ℝ} {Q : Tensor K T → ℝ}
    {x : S → V} {y : S → T} (h : Agree P Q x y)
    (hP : P ∈ ordinary K V D) (hQ : Q ∈ ordinary K T E)
    (p : U → V) (q : U → T) (a b : U → S) (t : U → ℝ)
    (hp : ∀ i, AtFraction P (x (a i)) (p i) (x (b i)) (t i))
    (hq : ∀ i, AtFraction Q (y (a i)) (q i) (y (b i)) (t i)) :
    Agree P Q (Sum.elim x p) (Sum.elim y q) := fun A =>
  le_antisymm (determine_le hP hQ h p q a b t hp hq A)
    (determine_le hQ hP (fun B => (h B).symm) q p a b t hq hp A)

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral Tensor

variable {K S T V : Type} [Field K] [Fintype T] [DecidableEq T]

def Fits (P : Tensor K T → ℝ) (e : Term S → T) : Term S → Prop
  | .mark _ => True
  | .seg u a b => Fits P e a ∧ Fits P e b ∧ AtFraction P (e a) (e (.seg u a b)) (e b) u

theorem closed_fits (e : Term S → T) (a : Term S) :
    IsClosed {P : Tensor K T → ℝ | Fits P e a} := by
  induction a with
  | mark => exact isClosed_univ
  | seg u a b ha hb =>
    have h (i j : T) : Continuous (fun P : Tensor K T → ℝ => gap P i j) :=
      continuous_apply (wire K i j 2)
    exact ha.inter (hb.inter ((isClosed_eq (h _ _) (continuous_const.mul (h _ _))).inter
      (isClosed_eq (h _ _) (continuous_const.mul (h _ _)))))

variable [Fintype V] [DecidableEq V] [Nonempty T] [Nonempty V]
variable {P : Tensor K T → ℝ} {Q : Tensor K V → ℝ} {D E : ℝ}
    {p : Term S → T} {q : Term S → V}

private def snoc {X Y : Type} (x : X → Y) (z : Y) : X ⊕ Unit → Y := Sum.elim x (fun _ => z)

private theorem append_term (hP : P ∈ ordinary K T D) (hQ : Q ∈ ordinary K V E)
    (a : Term S) (hp : Fits P p a) (hq : Fits Q q a) :
    ∀ {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (x : X → T) (y : X → V)
      (m : S → X), (∀ i, x (m i) = p (.mark i)) → (∀ i, y (m i) = q (.mark i)) →
      Agree P Q x y → Agree P Q (snoc x (p a)) (snoc y (q a)) := by
  induction a with
  | mark i =>
    intro X _ _ _ x y m hx hy h
    let e := snoc id (m i)
    have he : x ∘ e = snoc x (p (.mark i)) := by
      funext z; cases z
      · rfl
      · exact hx i
    have he' : y ∘ e = snoc y (q (.mark i)) := by
      funext z; cases z
      · rfl
      · exact hy i
    rw [← he, ← he']
    exact h.comp e
  | seg u a b ha hb =>
    intro X _ _ _ x y m hx hy h
    have ha' := ha hp.1 hq.1 x y m hx hy h
    have hb' := hb hp.2.1 hq.2.1 _ _ (Sum.inl ∘ m) hx hy ha'
    have hc := hb'.extend hP hQ (fun _ : Unit => p (.seg u a b)) (fun _ => q (.seg u a b))
      (fun _ => .inl (.inr ())) (fun _ => .inr ()) (fun _ => u.val)
      (fun _ => hp.2.2) (fun _ => hq.2.2)
    let e : X ⊕ Unit → ((X ⊕ Unit) ⊕ Unit) ⊕ Unit := Sum.map (Sum.inl ∘ Sum.inl) id
    have project {W : Type} (z : X → W) (a b c : W) :
        snoc (snoc (snoc z a) b) c ∘ e = snoc z c := by funext i; cases i <;> rfl
    have hc' := hc.comp e
    change Agree P Q (snoc (snoc (snoc x (p a)) (p b)) _ ∘ e)
      (snoc (snoc (snoc y (q a)) (q b)) _ ∘ e) at hc'
    rwa [project, project] at hc'

theorem terms_determine [Fintype S] [DecidableEq S] [Nonempty S]
    (hP : P ∈ ordinary K T D) (hQ : Q ∈ ordinary K V E) (a b : Term S)
    (hpa : Fits P p a) (hpb : Fits P p b) (hqa : Fits Q q a) (hqb : Fits Q q b)
    (h : Agree P Q (p ∘ Term.mark) (q ∘ Term.mark)) :
    gap P (p a) (p b) = gap Q (q a) (q b) := by
  have ha := append_term hP hQ a hpa hqa _ _ id (fun _ => rfl) (fun _ => rfl) h
  have hb := append_term hP hQ b hpb hqb _ _ Sum.inl (fun _ => rfl) (fun _ => rfl) ha
  exact hb.gap (.inl (.inr ())) (.inr ())

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral Set
open Tensor hiding dist_comm

private theorem finite_observations {X I J : Type*} [TopologicalSpace X] [Finite J]
    {s : Set X} (hs : IsCompact s) (f : I → X → ℝ) (g : J → X → ℝ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ j, Continuous (g j))
    (he : ∀ x ∈ s, ∀ y ∈ s, (∀ i, f i x = f i y) → ∀ j, g j x = g j y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Finset I, ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ s, ∀ y ∈ s,
      (∀ i ∈ t, |f i x - f i y| ≤ δ) → ∀ j, |g j x - g j y| ≤ ε := by
  classical
  let bad := s ×ˢ s ∩ {z : X × X | ∃ j, ε ≤ |g j z.1 - g j z.2|}
  have hc : IsCompact bad := by
    apply (hs.prod hs).inter_right
    rw [ofPred_exists]
    exact isClosed_iUnion_of_finite fun j => isClosed_le continuous_const
      (((hg j).comp continuous_fst).sub ((hg j).comp continuous_snd)).abs
  let U (i : I) := {z : X × X | f i z.1 ≠ f i z.2}
  have hu (i : I) : IsOpen (U i) :=
    isOpen_ne_fun ((hf i).comp continuous_fst) ((hf i).comp continuous_snd)
  have hcover : bad ⊆ ⋃ i, U i := by
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, j, h⟩
    apply mem_iUnion.mpr
    exact not_forall.mp fun hxy => hε.not_ge (by simpa [he x hx y hy hxy j] using h)
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover U hu hcover
  by_cases hn : bad.Nonempty
  swap
  · exact ⟨∅, 1, zero_lt_one, fun x hx y hy _ j =>
      le_of_not_gt fun h => hn ⟨(x, y), ⟨hx, hy⟩, j, h.le⟩⟩
  let d (z : X × X) := ∑ i ∈ t, |f i z.1 - f i z.2|
  have hd : Continuous d := continuous_finsetSum _ fun i _ =>
    (((hf i).comp continuous_fst).sub ((hf i).comp continuous_snd)).abs
  obtain ⟨z, hz, hmin⟩ := hc.exists_isMinOn hn hd.continuousOn
  obtain ⟨i, hi, hneq⟩ := mem_iUnion₂.mp (ht hz)
  have hd0 : 0 < d z := Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨i, hi, abs_pos.mpr (sub_ne_zero.mpr hneq)⟩
  let δ := d z / ((t.card : ℝ) + 1)
  have hδ : 0 < δ := div_pos hd0 (by positivity)
  refine ⟨t, δ, hδ, fun x hx y hy hxy j => le_of_not_gt fun h => ?_⟩
  have h₁ : d z ≤ d (x, y) := hmin ⟨⟨hx, hy⟩, j, h.le⟩
  have h₂ : d (x, y) ≤ (t.card : ℝ) * δ := by
    simpa [d, nsmul_eq_mul] using Finset.sum_le_sum hxy
  have e : δ * ((t.card : ℝ) + 1) = d z := div_mul_cancel₀ _ (by positivity)
  linarith

variable {K S T : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype T] [DecidableEq T] [Nonempty T]

private theorem finite_price_tests (w : Finset (Term S)) (e : Term S → T) (D : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ s : Finset (Tensor K S), ∃ δ : ℝ, 0 < δ ∧
      ∀ P ∈ ordinary K T D, ∀ Q ∈ ordinary K T D,
        (∀ a ∈ w, Fits P e a) → (∀ a ∈ w, Fits Q e a) →
        (∀ A ∈ s, |P (place (e ∘ Term.mark) A) - Q (place (e ∘ Term.mark) A)| ≤ δ) →
        ∀ a ∈ w, ∀ b ∈ w, |gap P (e a) (e b) ^ 2 - gap Q (e a) (e b) ^ 2| ≤ ε := by
  let s := ordinary K T D ∩ {P | ∀ a ∈ w, Fits P e a}
  have hs : IsCompact s := by
    apply (compact_ordinary _).inter_right
    simp only [ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun _ => closed_fits e a
  let f (A : Tensor K S) (P : Tensor K T → ℝ) := P (place (e ∘ Term.mark) A)
  let g (i : w × w) (P : Tensor K T → ℝ) := gap P (e i.1.val) (e i.2.val) ^ 2
  obtain ⟨q, δ, hδ, h⟩ := finite_observations hs f g
    (fun A => continuous_apply _) (fun i => (continuous_apply _).pow 2)
    (fun P hP Q hQ h (i : w × w) => congrArg (fun z : ℝ => z ^ 2)
      (terms_determine hP.1 hQ.1 _ _ (hP.2 _ i.1.2) (hP.2 _ i.2.2)
        (hQ.2 _ i.1.2) (hQ.2 _ i.2.2) h)) he
  exact ⟨q, δ, hδ, fun P hP Q hQ h₁ h₂ h₃ a ha b hb =>
    h P ⟨hP, h₁⟩ Q ⟨hQ, h₂⟩ h₃ (⟨a, ha⟩, ⟨b, hb⟩)⟩

open Classical in
def Term.subterms {G : Type} : Term G → Finset (Term G)
  | .mark i => {.mark i}
  | .seg u a b => insert (.seg u a b) (a.subterms ∪ b.subterms)

theorem Term.mem_subterms {G : Type} (a : Term G) : a ∈ a.subterms := by
  classical
  cases a <;> simp [subterms]

section Metric
variable {Y : Type*} [MetricSpace Y] (C : Comparison Y) (x : S → Y)

omit [Fintype S] [DecidableEq S] [Nonempty S] in
private theorem eval_bound {D : ℝ} (hD : 0 ≤ D) (z : Y) (hx : ∀ i, dist (x i) z ≤ D)
    (a : Term S) : dist (a.eval C x) z ≤ D := by
  induction a with
  | mark => exact hx _
  | seg u a b ha hb =>
    apply (sq_le_sq₀ dist_nonneg hD).mp
    have h := C.along u (a.eval C x) (b.eval C x) z
    have ht := sub_nonneg.mpr u.2.2
    have h₁ := mul_le_mul_of_nonneg_left ((sq_le_sq₀ dist_nonneg hD).mpr ha) ht
    have h₂ := mul_le_mul_of_nonneg_left ((sq_le_sq₀ dist_nonneg hD).mpr hb) u.2.1
    have h₃ := mul_nonneg (mul_nonneg u.2.1 ht) (sq_nonneg (dist (a.eval C x) (b.eval C x)))
    change dist (C.seg _ _ _) _ ^ 2 ≤ _
    linarith only [h, h₁, h₂, h₃]

omit [Fintype S] [DecidableEq S] [Nonempty S] [Nonempty T] in
private theorem fits_of_eval (P : Tensor K T → ℝ) (e : Term S → T) (z : T → Y)
    (hp : ∀ i j, gap P i j = dist (z i) (z j)) (a : Term S)
    (he : ∀ b ∈ a.subterms, z (e b) = b.eval C x) : Fits P e a := by
  classical
  induction a with
  | mark => trivial
  | seg u a b ha hb =>
    have ha' (s) (h : s ∈ a.subterms) := he s (by simp [Term.subterms, h])
    have hb' (s) (h : s ∈ b.subterms) := he s (by simp [Term.subterms, h])
    refine ⟨ha ha', hb hb', ?_⟩
    simp only [AtFraction, hp, he _ (Term.mem_subterms _), ha' _ a.mem_subterms,
      hb' _ b.mem_subterms, Term.eval]
    have H := C.along u (a.eval C x) (b.eval C x)
    refine ⟨H.start, ?_⟩
    rw [dist_comm, H.rev.start, dist_comm]
    rfl
end Metric

theorem finite_terms_tests (K : Type) [Field K] (w : Finset (Term S)) (D : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ s : Finset (Tensor K S), ∃ δ : ℝ, 0 < δ ∧
      ∀ {Y Z : Type} [MetricSpace Y] [MetricSpace Z] (C : Comparison Y) (C' : Comparison Z)
        {x : S → Y} {y : S → Z} {P Q : Tensor K S → ℝ},
        Realized x P D → Realized y Q D → (∀ A ∈ s, |P A - Q A| ≤ δ) →
        ∀ a ∈ w, ∀ b ∈ w, |dist (a.eval C x) (b.eval C x) ^ 2 - dist (a.eval C' y) (b.eval C' y) ^ 2| ≤ ε := by
  classical
  let i := Classical.arbitrary S
  let W := insert (.mark i) (w.biUnion Term.subterms)
  let _ : Nonempty ↥W := ⟨⟨.mark i, Finset.mem_insert_self _ _⟩⟩
  let e : Term S → S ⊕ ↥W
    | .mark s => .inl s
    | a@(.seg ..) => if h : a ∈ W then .inr ⟨a, h⟩ else .inl i
  have em : e ∘ Term.mark = Sum.inl := rfl
  let B := 2 * D * Fintype.card (S ⊕ ↥W)
  have lift {Y : Type} [MetricSpace Y] (C : Comparison Y) (x : S → Y)
      (P : Tensor K S → ℝ) (hx : Realized x P D) :
      ∃ Q ∈ ordinary K (S ⊕ ↥W) B, (∀ A, Q (pad ↥W A) = P A) ∧
        (∀ a ∈ w, Fits Q e a) ∧
        ∀ a ∈ w, ∀ b ∈ w, gap Q (e a) (e b) = dist (a.eval C x) (b.eval C x) := by
    let z (a : W) := a.val.eval C x
    have hD := dist_nonneg.trans (hx.1 i i)
    have hbound (j : S ⊕ ↥W) : dist (Sum.elim x z j) (x i) ≤ D := by
      cases j with
      | inl j => exact hx.1 j i
      | inr j => exact eval_bound C x hD (x i) (fun s => hx.1 s i) j.val
    have H (j k : S ⊕ ↥W) : dist (Sum.elim x z j) (Sum.elim x z k) ≤ 2 * D := by
      rw [two_mul]
      exact (dist_triangle_right _ _ _).trans (add_le_add (hbound j) (hbound k))
    obtain ⟨Q, hQ, he, hd⟩ := hx.2 _ z H
    have hv (a) (ha : a ∈ w) (b) (hb : b ∈ a.subterms) : Sum.elim x z (e b) = b.eval C x := by
      have h : b ∈ W := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, ha, hb⟩)
      cases b <;> simp [e, h, z, Term.eval]
    refine ⟨Q, hQ, he, fun a ha => fits_of_eval C x Q e _ hd a (hv a ha), ?_⟩
    intro a ha b hb
    rw [gap, hd, hv a ha a a.mem_subterms, hv b hb b b.mem_subterms]
  obtain ⟨s, δ, hδ, ht⟩ := finite_price_tests (K := K) w e B he
  refine ⟨s, δ, hδ, ?_⟩
  intro Y Z _ _ C C' x y P Q hx hy hxy a ha b hb
  obtain ⟨P', hP', eP, fP, dP⟩ := lift C x P hx
  obtain ⟨Q', hQ', eQ, fQ, dQ⟩ := lift C' y Q hy
  rw [← dP a ha b hb, ← dQ a ha b hb]
  refine ht P' hP' Q' hQ' fP fQ ?_ a ha b hb
  simpa only [em, place_inl, eP, eQ] using hxy

end OAI.LinearAlgebra.MatrixExponent.Routing
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral

def Passes {K S I : Type} [Field K] [Fintype S] [DecidableEq S] [DecidableEq I]
    (A : Finset (Tensor K S)) (B : Finset I) (c : I → I → Prop)
    (i j : I) (v : ℝ) (x : (S → I) → Tensor K S → ℝ) (ρ : ℝ)
    (P : Tensor K B → ℝ) : Prop :=
  (∀ a b : B, a.val = i → b.val = j → |v - P (Tensor.wire K a b 2)| ≤ ρ) ∧
  (∀ a b : B, c a.val b.val → P (Tensor.wire K a b 2) ≤ 1 + ρ) ∧
  ∀ z : S → B, ∀ u ∈ A, |x (Subtype.val ∘ z) u - P (Tensor.place z u)| ≤ ρ

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped BigOperators Classical
open Set

variable {G : Type}

private abbrev Distances (G : Type) := Term G → Term G → ℝ

private theorem closed_table : IsClosed {R : Distances G | Table R} := by
  simp only [Table, ofPred_and, ofPred_forall]
  refine (isClosed_iInter fun _ => isClosed_iInter fun _ => ?_).inter
    ((isClosed_iInter fun _ => ?_).inter
      ((isClosed_iInter fun _ => isClosed_iInter fun _ => ?_).inter
        ((isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_).inter
          (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
            isClosed_iInter fun _ => ?_))))
  all_goals first | exact isClosed_le (by fun_prop) (by fun_prop)
                  | exact isClosed_eq (by fun_prop) (by fun_prop)

private theorem closed_tests {E A B : Type} [Fintype E] [Fintype A] (p : E → A) (l : E → B) :
    IsClosed {R : Distances G | Tests R Term.seg p l} := by
  simp only [Tests, ofPred_forall]
  refine isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  simp only [joint, Fintype.expect_eq_sum_div_card]
  exact isClosed_le (by fun_prop) (by fun_prop)

private theorem compact_tests {X I : Type} [TopologicalSpace X] {S : Set X}
    (hs : IsCompact S) (f : I → X → ℝ) (hc : ∀ i, Continuous (f i))
    (hf : ∀ x ∈ S, ∃ i, 0 < f i x) :
    ∃ t : Finset I, ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, ∃ i ∈ t, δ < f i x := by
  let U (a : I × {t : ℝ // 0 < t}) := {x | a.2.val < f a.1 x}
  have ho (a) : IsOpen (U a) := isOpen_lt continuous_const (hc _)
  have hu : S ⊆ ⋃ a, U a := by
    intro x hx
    obtain ⟨i, hi⟩ := hf x hx
    exact mem_iUnion.mpr ⟨(i, ⟨f i x / 2, half_pos hi⟩), half_lt_self hi⟩
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover U ho hu
  let s := insert 1 (t.image fun a => a.2.val)
  have hn : s.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨t.image Prod.fst, s.min' hn, ?_, ?_⟩
  · have h := s.min'_mem hn
    rcases Finset.mem_insert.mp h with he | he
    · rw [he]; exact zero_lt_one
    · obtain ⟨a, _, he⟩ := Finset.mem_image.mp he
      exact he ▸ a.2.property
  · intro x hx
    obtain ⟨a, ha, he⟩ := mem_iUnion₂.mp (ht hx)
    have hm : a.2.val ∈ s := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)
    exact ⟨_, Finset.mem_image_of_mem _ ha, (s.min'_le _ hm).trans_lt he⟩

variable [Group G] {E A B E' A' B' : Type} [Fintype E] [Fintype A]
  [Fintype E'] [Fintype A']

def Rigid (K : Set G) (p : E → A) (l : E → B) (p' : E' → A') (l' : E' → B') : Prop :=
  ∀ (Y : Type) [MetricSpace Y] [CompleteSpace Y] [MulAction G Y] [IsIsometricSMul G Y],
    Comparison Y → Incidence Y p l → Incidence Y p' l' →
    ∀ x : Y, (∀ g ∈ K, dist x (g • x) ≤ 1) → ∀ g : G, dist x (g • x) ≤ 1200

abbrev Constraint (K : Set G) := K ⊕ (G × Term G × Term G)

def defect {K : Set G} (i : Constraint K) (R : Term G → Term G → ℝ) : ℝ :=
  match i with
  | .inl g => R (.mark 1) (.mark g.val) - 1
  | .inr (g, a, b) => |R (g • a) (g • b) - R a b|

variable [Nonempty E] [Nonempty A] [Nonempty E'] [Nonempty A']
  {K : Set G} {p : E → A} {l : E → B} {p' : E' → A'} {l' : E' → B'}

private theorem Rigid.exact (h : Rigid K p l p' l') {R : Distances G}
    (hr : Table R) (h₁ : Tests R Term.seg p l) (h₂ : Tests R Term.seg p' l')
    (hc : ∀ i : Constraint K, defect i R ≤ 0) (π : G) :
    R (.mark 1) (.mark π) ≤ 1200 ^ 2 := by
  have hg (g : G) (a b : Term G) : R (g • a) (g • b) = R a b :=
    sub_eq_zero.mp (abs_nonpos_iff.mp (hc (.inr (g, a, b))))
  obtain ⟨Y, _, _, _, _, C, f, hd, hs, he, hf⟩ := hr.realize hg
  let x := f (.mark 1)
  have hx (g : G) : dist x (g • x) ^ 2 = R (.mark 1) (.mark g) := by
    have heq : g • x = f (.mark g) := by
      rw [show x = f (.mark 1) from rfl, ← hf]
      change f (.mark (g * 1)) = _
      rw [mul_one]
    rw [heq]
    exact he _ _
  have hb : ∀ g ∈ K, dist x (g • x) ≤ 1 := by
    intro g hg
    have hh := hc (.inl ⟨g, hg⟩)
    change R (.mark 1) (.mark g) - 1 ≤ 0 at hh
    rw [← hx] at hh
    nlinarith
  rw [← hx]
  exact pow_le_pow_left₀ dist_nonneg
    (h Y C (h₁.dense C f hd hs he).incidence (h₂.dense C f hd hs he).incidence x hb π) 2

theorem Rigid.detect (h : Rigid K p l p' l') (π : G) (bound : Term G → Term G → ℝ) :
    ∃ t : Finset (Constraint K), ∃ δ : ℝ, 0 < δ ∧
    ∀ R : Term G → Term G → ℝ, R ≤ bound → Table R →
      Tests R Term.seg p l → Tests R Term.seg p' l' →
      (∀ i ∈ t, defect i R ≤ δ) → R (.mark 1) (.mark π) < 1200 ^ 2 + 1 := by
  let S := Icc 0 bound ∩ {R | Table R} ∩ {R | Tests R Term.seg p l} ∩
    {R | Tests R Term.seg p' l'} ∩ {R | 1200 ^ 2 + 1 ≤ R (.mark 1) (.mark π)}
  have hs : IsCompact S :=
    ((((isCompact_Icc.inter_right closed_table).inter_right (closed_tests p l)).inter_right
      (closed_tests p' l')).inter_right (isClosed_le (by fun_prop) (by fun_prop)))
  have hc (i : Constraint K) : Continuous (defect i) := by
    rcases i with g | ⟨g, a, b⟩ <;> unfold defect <;> fun_prop
  obtain ⟨t, δ, hδ, ht⟩ := compact_tests hs defect hc (by
    rintro R ⟨⟨⟨⟨_, hr⟩, h₁⟩, h₂⟩, bad⟩
    by_contra! hh
    exact (not_le_of_gt (lt_add_one _)) (bad.trans (h.exact hr h₁ h₂ hh π)))
  refine ⟨t, δ, hδ, ?_⟩
  intro R hb hr h₁ h₂ hd
  by_contra! bad
  obtain ⟨i, hi, he⟩ := ht R ⟨⟨⟨⟨⟨hr.1, hb⟩, hr⟩, h₁⟩, h₂⟩, bad⟩
  exact he.not_ge (hd i hi)

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped BigOperators
variable {G I E A B : Type}

structure Placement (G : Type) where
  Site : Type
  [space : MetricSpace Site]
  [complete : CompleteSpace Site]
  cmp : Comparison Site
  mark : G → Site

instance proofInstance019_1 : ProjectionType (@Placement.space) := @Placement.space
instance proofInstance019_2 : ProjectionType (@Placement.complete) := @Placement.complete

namespace Placement

def eval (X : Placement G) : Term G → X.Site := Term.eval X.cmp X.mark

def sq (X : Placement G) (u v : Term G) := dsq (X.eval u) (X.eval v)

variable [Fintype I]

def average (Z : I → Placement G) (u v : Term G) := 𝔼 i, (Z i).sq u v

private theorem rms_triangle (a b c : I → ℝ) (h₀ : ∀ i, 0 ≤ c i)
    (h : ∀ i, c i ≤ a i + b i) :
    Real.sqrt (𝔼 i, c i ^ 2) ≤ Real.sqrt (𝔼 i, a i ^ 2) + Real.sqrt (𝔼 i, b i ^ 2) := by
  let x := 𝔼 i, a i ^ 2
  let y := 𝔼 i, b i ^ 2
  have hx : 0 ≤ x := Finset.expect_nonneg fun _ _ => sq_nonneg _
  have hy : 0 ≤ y := Finset.expect_nonneg fun _ _ => sq_nonneg _
  have hxy : (𝔼 i, a i * b i) ≤ Real.sqrt x * Real.sqrt y := by
    rw [← Real.sqrt_mul hx]
    exact Real.le_sqrt_of_sq_le (Finset.expect_mul_sq_le_sq_mul_sq Finset.univ a b)
  have hh (i : I) : c i ^ 2 ≤ a i ^ 2 + b i ^ 2 + 2 * (a i * b i) := by
    linarith only [pow_le_pow_left₀ (h₀ i) (h i) 2]
  have he := Finset.expect_le_expect (s := Finset.univ) fun i _ => hh i
  simp only [Finset.expect_add_distrib, ← Finset.mul_expect] at he
  change Real.sqrt _ ≤ Real.sqrt x + Real.sqrt y
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  change _ ≤ x + y + 2 * (𝔼 i, a i * b i) at he
  linarith only [he, hxy, Real.sq_sqrt hx, Real.sq_sqrt hy]

theorem table (Z : I → Placement G) : Table (average Z) := by
  refine ⟨fun _ _ => Finset.expect_nonneg (fun _ _ => sq_nonneg _), ?_, ?_, ?_, ?_⟩
  · intro x
    simp [average, sq, dsq]
  · intro x y
    simp only [average, sq, dsq, dist_comm]
  · intro x y z
    exact rms_triangle _ _ _ (fun _ => dist_nonneg) (fun _ => dist_triangle _ _ _)
  · intro t x y z
    have h (i : I) : (Z i).sq (.seg t x y) z ≤
        (1 - t.val) * (Z i).sq x z + t.val * (Z i).sq y z - t.val * (1 - t.val) * (Z i).sq x y :=
      (Z i).cmp.along t _ _ _
    have he := Finset.expect_le_expect (s := Finset.univ) (fun i _ => h i)
    simpa only [average, Finset.expect_sub_distrib, Finset.expect_add_distrib,
      ← Finset.mul_expect] using he

variable [Fintype E] [Nonempty E] [Fintype A] [Nonempty A] {p : E → A} {l : E → B}

private theorem tests (X : Placement G) (h : Incidence X.Site p l) : Tests X.sq Term.seg p l := by
  intro x y b n t ht
  have hs (u : Fin (n + 1) → A) :
      X.eval (sampleMean Term.seg n (x ∘ u)) = sampleMean X.cmp.seg n ((X.eval ∘ x) ∘ u) :=
    sampleMean_map Term.seg X.cmp.seg X.eval (fun _ _ _ => rfl) n _
  simp only [joint, sq, hs, Function.comp_apply]
  exact h.tests X.cmp (X.eval ∘ x) (X.eval ∘ y) (X.eval b) n t ht

theorem average_tests (Z : I → Placement G) (h : ∀ i, Incidence (Z i).Site p l) :
    Tests (average Z) Term.seg p l := by
  intro x y b n t ht
  have he := Finset.expect_le_expect (s := Finset.univ)
    (fun i _ => (Z i).tests (h i) x y b n t ht)
  simp only [Finset.expect_add_distrib, ← Finset.mul_expect] at he
  have hj (u : Term G) :
      joint (average Z) (x ∘ p) (y ∘ l) u = 𝔼 i, joint (Z i).sq (x ∘ p) (y ∘ l) u := by
    unfold joint average
    simp only [← Finset.expect_add_distrib]
    exact Finset.expect_comm _ _ _
  simp only [hj, average]
  rw [Finset.expect_comm (Finset.univ : Finset (Fin (n + 1) → A)),
    Finset.expect_comm (Finset.univ : Finset E), Finset.expect_comm (Finset.univ : Finset A)]
  exact he

end Placement
end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped BigOperators Classical
variable {G I : Type} [Group G] [Fintype I] [Nonempty I]

omit [Nonempty I] in
private theorem expect_perm (π : Equiv.Perm I) (f : I → ℝ) :
    (𝔼 i, f (π i)) = 𝔼 i, f i :=
  Fintype.expect_equiv π _ _ (fun _ => rfl)

def badFraction (good : Set I) := 𝔼 i, if i ∈ good then 0 else (1 : ℝ)

private theorem expect_good (good : Set I) (π : Equiv.Perm I) (f : I → ℝ)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hb : badFraction good ≤ δ)
    (hall : ∀ i, f i ≤ M) (hgood : ∀ i ∈ good, π i ∈ good → f i ≤ δ) :
    (𝔼 i, f i) ≤ (1 + 2 * M) * δ := by
  let b := fun i => if i ∈ good then 0 else (1 : ℝ)
  have h (i : I) : f i ≤ δ + M * (b i + b (π i)) := by
    by_cases hi : i ∈ good
    · by_cases hj : π i ∈ good
      · simpa [b, hi, hj] using hgood i hi hj
      · simp only [b, ite_eq_left hi, ite_eq_right hj]
        linarith [hall i]
    · have hn : 0 ≤ b (π i) := by unfold b; split <;> norm_num
      rw [show b i = 1 from ite_eq_right hi]
      linarith [hall i, mul_nonneg hM hn]
  have he := Finset.expect_le_expect (s := Finset.univ) fun i _ => h i
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect,
    Finset.expect_add_distrib, expect_perm] at he
  change (𝔼 i, b i) ≤ δ at hb
  linarith only [he, mul_le_mul_of_nonneg_left hb hM]

variable {K : Set G}

def Constraint.shift (π : G → Equiv.Perm I) : Constraint K → Equiv.Perm I
  | .inl _ => Equiv.refl _
  | .inr (g, _, _) => π g

def Constraint.error (Z : I → Placement G) (π : G → Equiv.Perm I) (i : I) :
    Constraint K → ℝ
  | .inl g => (Z i).sq (.mark 1) (.mark g.val) - 1
  | .inr (g, x, y) => |(Z i).sq (g • x) (g • y) - (Z (π g i)).sq x y|

private theorem average_defect (Z : I → Placement G) (π : G → Equiv.Perm I) (c : Constraint K) :
    defect c (Placement.average Z) ≤ (𝔼 i, Constraint.error Z π i c) := by
  rcases c with g | ⟨g, x, y⟩
  · simp only [defect, Placement.average, Constraint.error,
      Finset.expect_sub_distrib, Fintype.expect_const, le_refl]
  · simp only [defect, Placement.average, Constraint.error]
    rw [← expect_perm (π g) (fun i => (Z i).sq x y), ← Finset.expect_sub_distrib]
    apply abs_le.mpr
    constructor
    · rw [← Finset.expect_neg_distrib]
      exact Finset.expect_le_expect (fun _ _ => neg_abs_le _)
    · exact Finset.expect_le_expect (fun _ _ => le_abs_self _)

private def cap (bound : Term G → Term G → ℝ) : Constraint K → ℝ
  | .inl g => bound (.mark 1) (.mark g.val)
  | .inr (g, x, y) => bound (g • x) (g • y) + bound x y

omit [Fintype I] [Nonempty I] in
private theorem error_le_cap (Z : I → Placement G) (π : G → Equiv.Perm I)
    (bound : Term G → Term G → ℝ) (h : ∀ i, (Z i).sq ≤ bound)
    (i : I) (c : Constraint K) : Constraint.error Z π i c ≤ cap bound c := by
  rcases c with g | ⟨g, x, y⟩
  · exact (sub_le_self _ zero_le_one).trans (h i _ _)
  · have h₁ : 0 ≤ (Z i).sq (g • x) (g • y) := sq_nonneg _
    have h₂ : 0 ≤ (Z (π g i)).sq x y := sq_nonneg _
    apply abs_le.mpr
    dsimp only [cap]
    constructor <;> linarith [h i (g • x) (g • y), h (π g i) x y]

variable {E A B E' A' B' : Type} [Fintype E] [Fintype A] [Fintype E'] [Fintype A']
  [Nonempty E] [Nonempty A] [Nonempty E'] [Nonempty A']
  {p : E → A} {l : E → B} {p' : E' → A'} {l' : E' → B'}

theorem Rigid.detect_local (h : Rigid K p l p' l') (g : G)
    (bound : Term G → Term G → ℝ) (pay : ℝ) :
    ∃ t : Finset (Constraint K), ∃ δ : ℝ, 0 < δ ∧
    ∀ (I : Type) [Fintype I] [Nonempty I] (Z : I → Placement G)
      (π : G → Equiv.Perm I) (good : Set I) (v : I → ℝ),
      (∀ i, Incidence (Z i).Site p l) → (∀ i, Incidence (Z i).Site p' l') →
      (∀ i, (Z i).sq ≤ bound) → (∀ i, v i ^ 2 ≤ pay) → badFraction good ≤ δ →
      (∀ c ∈ t, ∀ i ∈ good, Constraint.shift π c i ∈ good → Constraint.error Z π i c ≤ δ) →
      (∀ i ∈ good, v i ^ 2 ≤ (Z i).sq (.mark 1) (.mark g) + δ) →
      (𝔼 i, v i) ≤ 1201 := by
  obtain ⟨t, ε, hε, ht⟩ := h.detect g bound
  let M := |pay| + ∑ c ∈ t, |cap bound c|
  have hM : 0 ≤ M := by unfold M; positivity
  have hm (c) (hc : c ∈ t) : cap bound c ≤ M :=
    (le_abs_self _).trans ((Finset.single_le_sum (fun c _ => abs_nonneg (cap bound c)) hc).trans
      (le_add_of_nonneg_left (abs_nonneg _)))
  have hp : pay ≤ M := (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))
  let δ := min 1 ε / (1 + 2 * M)
  have hδ : 0 < δ := div_pos (lt_min zero_lt_one hε) (by positivity)
  have hd : (1 + 2 * M) * δ = min 1 ε := mul_div_cancel₀ _ (by positivity)
  refine ⟨t, δ, hδ, ?_⟩
  intro I _ _ Z π good v h₁ h₂ hb hv hg hc hv'
  have havg : Placement.average Z ≤ bound := fun x y =>
    Finset.expect_le Finset.univ_nonempty (fun i _ => hb i x y)
  have hctrl (c) (hc' : c ∈ t) : defect c (Placement.average Z) ≤ ε := by
    refine (average_defect Z π c).trans ((expect_good good (Constraint.shift π c) _
      hM hδ.le hg ?_ (hc c hc')).trans (hd.le.trans (min_le_right _ _)))
    intro i
    exact (error_le_cap Z π bound hb i c).trans (hm c hc')
  have H := ht _ havg (Placement.table Z) (Placement.average_tests Z h₁)
    (Placement.average_tests Z h₂) hctrl
  have L := expect_good good (Equiv.refl I)
    (fun i => v i ^ 2 - (Z i).sq (.mark 1) (.mark g)) hM hδ.le hg
    (fun i => (sub_le_self _ (sq_nonneg _)).trans ((hv i).trans hp))
    (fun i hi _ => sub_le_iff_le_add'.mpr (hv' i hi))
  rw [Finset.expect_sub_distrib, hd] at L
  have hs := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ v (fun _ => (1 : ℝ))
  simp only [one_pow, Fintype.expect_const, mul_one] at hs
  unfold Placement.average at H
  nlinarith [min_le_left (1 : ℝ) ε]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped BigOperators Classical
variable {G F : Type} {Y : Type*} [MetricSpace Y]

namespace Term

def support : Term G → Finset G
  | .mark g => {g}
  | .seg _ a b => support a ∪ support b

theorem eval_map (C : Comparison Y) (x : F → Y) (f : G → F) (a : Term G) :
    eval C x (map f a) = eval C (x ∘ f) a := by
  induction a <;> simp [eval, map, *]

theorem eval_congr (C : Comparison Y) (x y : G → Y) (a : Term G)
    (h : ∀ g ∈ a.support, x g = y g) : eval C x a = eval C y a := by
  induction a with
  | mark g => exact h g (Finset.mem_singleton_self _)
  | seg u a b ha hb =>
    exact congrArg₂ (C.seg u) (ha (fun g hg => h g (Finset.mem_union_left _ hg)))
      (hb (fun g hg => h g (Finset.mem_union_right _ hg)))

private def height (L : G → ℝ) : Term G → ℝ
  | .mark g => L g ^ 2
  | .seg t a b => (1 - t.val) * height L a + t.val * height L b

private theorem eval_bound (C : Comparison Y) (x : G → Y) (o : Y) (L : G → ℝ)
    (h : ∀ g, dist (x g) o ^ 2 ≤ L g ^ 2) (a : Term G) :
    dist (eval C x a) o ^ 2 ≤ height L a := by
  induction a with
  | mark => exact h _
  | seg t a b ha hb =>
    have h₁ := t.2.1
    have h₂ := sub_nonneg.mpr t.2.2
    exact ((C.along _ _ _ _).trans (sub_le_self _ (by positivity))).trans
      (add_le_add (mul_le_mul_of_nonneg_left ha h₂) (mul_le_mul_of_nonneg_left hb h₁))

end Term

variable [Group G] {K : Set G}

private def truncate (L : G → ℝ) (X : Placement G) (g : G) : X.Site :=
  if dist (X.mark g) (X.mark 1) ^ 2 ≤ L g ^ 2 then X.mark g else X.mark 1

private def bounded (L : G → ℝ) (X : Placement G) : Placement G :=
  { X with mark := truncate L X }

private theorem bounded_sq (L : G → ℝ) (X : Placement G) (a b : Term G) :
    (bounded L X).sq a b ≤ 2 * Term.height L a + 2 * Term.height L b := by
  have h (g : G) : dist (truncate L X g) (X.mark 1) ^ 2 ≤ L g ^ 2 := by
    unfold truncate
    split
    · assumption
    · simpa using sq_nonneg (L g)
  let f := Term.eval X.cmp (truncate L X)
  change dist (f a) (f b) ^ 2 ≤ _
  have ht := dist_sq_triangle (f a) (X.mark 1) (f b)
  rw [dist_comm (X.mark 1)] at ht
  dsimp only [f] at ht ⊢
  linarith only [ht, Term.eval_bound X.cmp _ _ _ h a, Term.eval_bound X.cmp _ _ _ h b]

private def words : Constraint K → Finset (Term G)
  | .inl g => {.mark g.val}
  | .inr (g, a, b) => {.mark g, a, b}

private def retract (S : Finset G) (hS : 1 ∈ S) (g : G) : S :=
  if h : g ∈ S then ⟨g, h⟩ else ⟨1, hS⟩

def Placement.on (X : Placement G) (S : Finset G) (g : G) (a b : Term S) :=
  let f := Term.eval X.cmp (fun j : S => X.mark (g * j.val))
  dsq (f a) (f b)

private theorem bounded_on (L : G → ℝ) (X : Placement G) (S : Finset G) (hS : 1 ∈ S)
    (g : G) (hg : ∀ j ∈ S, dist (X.mark (g * j)) (X.mark 1) ^ 2 ≤ L (g * j) ^ 2)
    (a b : Term G) (ha : a.support ⊆ S) (hb : b.support ⊆ S) :
    (bounded L X).sq (g • a) (g • b) =
      X.on S g (a.map (retract S hS)) (b.map (retract S hS)) := by
  have eq (w : Term G) (hw : w.support ⊆ S) :
      Term.eval X.cmp (truncate L X) (g • w) =
        Term.eval X.cmp (fun j : S => X.mark (g * j.val)) (w.map (retract S hS)) := by
    change Term.eval _ _ (Term.map _ w) = _
    rw [Term.eval_map, Term.eval_map]
    apply Term.eval_congr
    intro i hi
    simp only [Function.comp_apply, retract, dite_eq_left (hw hi), truncate, ite_eq_left (hg i (hw hi))]
  exact congrArg₂ dsq (eq a ha) (eq b hb)

variable {E A B E' A' B' : Type} [Fintype E] [Fintype A] [Fintype E'] [Fintype A']
  [Nonempty E] [Nonempty A] [Nonempty E'] [Nonempty A']
  {p : E → A} {l : E → B} {p' : E' → A'} {l' : E' → B'}

theorem Rigid.detect_sites (h : Rigid K p l p' l') (g : G) (L : G → ℝ) (pay : ℝ) :
    ∃ S : Finset G, 1 ∈ S ∧ g ∈ S ∧ ∃ U : Finset (Term S), ∃ δ : ℝ, 0 < δ ∧
    ∀ (I : Type) [Fintype I] [Nonempty I] (Z : I → Placement G)
      (π : G → Equiv.Perm I) (good : Set I) (v : I → ℝ),
      (∀ i, Incidence (Z i).Site p l) → (∀ i, Incidence (Z i).Site p' l') →
      (∀ i, v i ^ 2 ≤ pay) → badFraction good ≤ δ →
      (∀ i ∈ good, ∀ a ∈ S, ∀ b ∈ S, dist ((Z i).mark (a * b)) ((Z i).mark 1) ^ 2 ≤ L (a * b) ^ 2) →
      (∀ i ∈ good, ∀ a ∈ S, a ∈ K → dist ((Z i).mark 1) ((Z i).mark a) ^ 2 ≤ 1 + δ) →
      (∀ i ∈ good, ∀ a ∈ S, π a i ∈ good → ∀ u ∈ U, ∀ w ∈ U,
        |(Z i).on S a u w - (Z (π a i)).on S 1 u w| ≤ δ) →
      (∀ i ∈ good, v i ^ 2 ≤ dist ((Z i).mark 1) ((Z i).mark g) ^ 2 + δ) →
      (𝔼 i, v i) ≤ 1201 := by
  obtain ⟨t, δ, hδ, ht⟩ := h.detect_local g (fun u v => 2 * Term.height L u + 2 * Term.height L v) pay
  let F := t.biUnion words
  let S := insert 1 (insert g (F.biUnion Term.support))
  have hS : 1 ∈ S := by simp [S]
  have hg : g ∈ S := by simp [S]
  have hs {u : Term G} (hu : u ∈ F) : u.support ⊆ S := by
    intro x hx
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨u, hu, hx⟩))
  have hm {a : G} (ha : Term.mark a ∈ F) : a ∈ S := hs ha (Finset.mem_singleton_self _)
  let U := F.image (Term.map (retract S hS))
  refine ⟨S, hS, hg, U, δ, hδ, ?_⟩
  intro I _ _ Z π good v h₁ h₂ hv hgood hb hhop hterm hpay
  have he (i : I) (hi : i ∈ good) (a : G) (ha : a ∈ S) :
      (bounded L (Z i)).sq (.mark 1) (.mark a) =
        dist ((Z i).mark 1) ((Z i).mark a) ^ 2 := by
    have h' (j : G) (hj : j ∈ S) : truncate L (Z i) j = (Z i).mark j := by
      apply ite_eq_left
      simpa using hb i hi 1 hS j hj
    change dist (truncate L (Z i) 1) (truncate L (Z i) a) ^ 2 = _
    rw [h' 1 hS, h' a ha]
  refine ht I (fun i => bounded L (Z i)) π good v h₁ h₂
    (fun i a b => bounded_sq L (Z i) a b) hv hgood ?_ ?_
  · intro c hc i hi hi'
    have hc' : words c ⊆ F := fun _ hu => Finset.mem_biUnion.mpr ⟨c, hc, hu⟩
    rcases c with a | ⟨a, u, w⟩
    · have ha : a.val ∈ S := hm (hc' (by simp [words]))
      simp only [Constraint.error, he i hi a.val ha]
      linarith [hhop i hi a.val ha a.property]
    · have ha : a ∈ S := hm (hc' (by simp [words]))
      have hu : u ∈ F := hc' (by simp [words])
      have hw : w ∈ F := hc' (by simp [words])
      have hk := bounded_on L (Z (π a i)) S hS 1 (hb _ hi' 1 hS) u w (hs hu) (hs hw)
      simp only [one_smul] at hk
      rw [Constraint.error, bounded_on L (Z i) S hS a (hb _ hi a ha) u w (hs hu) (hs hw), hk]
      exact hterm i hi a ha hi' _ (Finset.mem_image_of_mem _ hu) _ (Finset.mem_image_of_mem _ hw)
  · intro i hi
    rw [he i hi g hg]
    exact hpay i hi

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped Classical Pointwise
variable {G P I : Type} [Group G]

def hops (K : P → Subgroup G) : Set G := ⋃ p, (K p : Set G)

private theorem factor (K : P → Subgroup G) (hg : iSup K = ⊤) (g : G) :
    ∃ (n : ℕ) (s : Finset G), (↑s : Set G) ⊆ hops K ∧ g ∈ s ^ n := by
  have h : g ∈ iSup K := by rw [hg]; trivial
  refine Subgroup.iSup_induction K (C := fun g => ∃ (n : ℕ) (s : Finset G),
    (↑s : Set G) ⊆ hops K ∧ g ∈ s ^ n) h ?_ ?_ ?_
  · intro p x hx
    refine ⟨1, {x}, ?_, by simp⟩
    simpa only [Finset.coe_singleton, Set.singleton_subset_iff, hops, Set.mem_iUnion] using
      (show ∃ p, x ∈ (K p : Set G) from ⟨p, hx⟩)
  · exact ⟨0, ∅, by simp, by simp⟩
  · intro x y hx hy
    obtain ⟨n, s, hs, hx⟩ := hx
    obtain ⟨m, t, ht, hy⟩ := hy
    refine ⟨n + m, s ∪ t, ?_, ?_⟩
    · rw [Finset.coe_union]
      exact Set.union_subset hs ht
    · rw [pow_add]
      exact Finset.mul_mem_mul (Finset.pow_subset_pow_left Finset.subset_union_left hx)
        (Finset.pow_subset_pow_left Finset.subset_union_right hy)

theorem finite_hops [Nonempty P] (K : P → Subgroup G) (hg : iSup K = ⊤) :
    ∃ len : G → ℕ, ∀ S : Finset G, ∃ (H : Finset G) (r : ℕ),
      1 ∈ H ∧ H⁻¹ = H ∧ (↑H : Set G) ⊆ hops K ∧
      (∀ g ∈ S, g ∈ hops K → g ∈ H) ∧ (∀ g ∈ S, g ∈ H ^ (len g) ∧ len g ≤ r) := by
  choose len t ht he using factor K hg
  refine ⟨len, ?_⟩
  intro S
  let F := insert 1 ((S.filter (· ∈ hops K)) ∪ S.biUnion t)
  let H := F ∪ F⁻¹
  have hF : (↑F : Set G) ⊆ hops K := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Set.mem_iUnion.mpr ⟨Classical.arbitrary P, Subgroup.one_mem _⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Finset.mem_filter.mp hx).2
    · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hx
      exact ht k hk
  refine ⟨H, S.sup len, by simp [H, F], ?_, ?_, ?_, ?_⟩
  · ext
    simp [H, or_comm]
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hF hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_inv.mp hx
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hF hy)
    exact Set.mem_iUnion.mpr ⟨p, (K p).inv_mem hp⟩
  · intro g hs hh
    simp [H, F, hs, hh]
  · intro g hs
    refine ⟨Finset.pow_subset_pow_left ?_ (he g), Finset.le_sup hs⟩
    intro a ha
    exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, hs, ha⟩)))

variable [MulAction G I]

def ball (H : Finset G) (r : ℕ) (i : I) : Finset I := (H ^ r).image (fun a => a⁻¹ • i)

def link (H : Finset G) (i j : I) : Prop := ∃ a ∈ H, a⁻¹ • i = j

theorem mem_ball {H : Finset G} {r : ℕ} (i : I) {a : G} (ha : a ∈ H ^ r) :
    a⁻¹ • i ∈ ball H r i := Finset.mem_image_of_mem _ ha

theorem ball_path {H : Finset G} (hH : 1 ∈ H) {r : ℕ} (i : I)
    {Q : I → ℕ → Prop} (h₀ : Q i 0)
    (hs : ∀ j ∈ ball H r i, ∀ k ∈ ball H r i, ∀ n, link H j k → Q j n → Q k (n + 1))
    {n : ℕ} (hn : n ≤ r) {a : G} (ha : a ∈ H ^ n) : Q (a⁻¹ • i) n := by
  induction n generalizing a with
  | zero =>
    have : a = 1 := Finset.mem_one.mp (by simpa using ha)
    simpa [this]
  | succ n ih =>
    have hm := mem_ball i (Finset.pow_subset_pow_right hH hn ha)
    rw [pow_succ, Finset.mem_mul] at ha
    obtain ⟨b, hb, c, hc, rfl⟩ := ha
    have hnr : n ≤ r := by omega
    exact hs _ (mem_ball i (Finset.pow_subset_pow_right hH hnr hb)) _ hm n
      ⟨c, hc, by rw [mul_inv_rev, mul_smul]⟩ (ih hnr hb)

theorem ball_dist {Y : Type*} [MetricSpace Y] {H : Finset G} (hH : 1 ∈ H)
    {r : ℕ} {i : I} (x : I → Y) (hs : ∀ j ∈ ball H r i, ∀ k ∈ ball H r i,
      link H j k → dist (x j) (x k) ≤ 2)
    {n : ℕ} (hn : n ≤ r) {a : G} (ha : a ∈ H ^ n) :
    dist (x (a⁻¹ • i)) (x i) ≤ 2 * n := by
  refine ball_path hH i (Q := fun j n => dist (x j) (x i) ≤ 2 * n) (by simp) ?_ hn ha
  intro j hj k hk m he hd
  have ht := dist_triangle (x k) (x j) (x i)
  rw [dist_comm (x k) (x j)] at ht
  push_cast
  linarith [hs j hj k hk he]

theorem center_mem_ball {H : Finset G} (hH : 1 ∈ H) (r : ℕ) (i : I) : i ∈ ball H r i := by
  simpa using mem_ball i (Finset.one_mem_pow (n := r) hH)

theorem ball_connected {H : Finset G} (hH : 1 ∈ H) (r : ℕ) (i : I) (x y : ball H r i) :
    Relation.EqvGen (fun j k : ball H r i => link H j.val k.val) x y := by
  let c : ball H r i := ⟨i, center_mem_ball hH r i⟩
  let l := fun j k : ball H r i => link H j.val k.val
  have hc (z : ball H r i) : Relation.EqvGen l c z := by
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp z.property
    have h : ∀ hm : a⁻¹ • i ∈ ball H r i, Relation.EqvGen l c ⟨a⁻¹ • i, hm⟩ := by
      refine ball_path hH i (Q := fun j _ => ∀ hj, Relation.EqvGen l c ⟨j, hj⟩) ?_ ?_ le_rfl ha
      · exact fun _ => .refl _
      · exact fun _ hj _ hk _ he h _ => .trans _ _ _ (h hj) (.rel _ _ he)
    simpa only [he, Subtype.eta] using h (mem_ball i ha)
  exact .trans _ _ _ (.symm _ _ (hc x)) (hc y)

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral
open scoped BigOperators Classical Pointwise

variable {k G J I E A B E' A' B' : Type} [Field k]
  [Fintype E] [Fintype A] [Fintype E'] [Fintype A']

def HasModels (k : Type) [Field k] (p : E → A) (l : E → B) (p' : E' → A') (l' : E' → B') : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (P : Tensor k S → ℝ),
    (P = 0 ∨ ∃ D, P ∈ Tensor.ordinary k S D) → ∃ X : Placement S,
      Represents k P X.mark ∧ Incidence X.Site p l ∧ Incidence X.Site p' l'

variable {p : E → A} {l : E → B} {p' : E' → A'} {l' : E' → B'}

private theorem HasModels.extend (h : HasModels k p l p' l') (N : Finset I)
    (i : N) (P : Tensor k N → ℝ) (hp : P = 0 ∨ ∃ D, P ∈ Tensor.ordinary k N D) :
    ∃ X : Placement I, Represents k P (X.mark ∘ Subtype.val) ∧
      Incidence X.Site p l ∧ Incidence X.Site p' l' := by
  have : Nonempty N := ⟨i⟩
  obtain ⟨X, hx, h₁, h₂⟩ := h N P hp
  let y := fun j => if hj : j ∈ N then X.mark ⟨j, hj⟩ else X.mark i
  have hy : y ∘ Subtype.val = X.mark := by ext j; simp [y, j.property]
  refine ⟨⟨X.Site, X.cmp, y⟩, ?_, h₁, h₂⟩
  change Represents k P (y ∘ Subtype.val)
  rwa [hy]

private theorem price_zero {T : Type} [Fintype T] {P : Tensor k T → ℝ}
    (hp : P = 0 ∨ ∃ D, P ∈ Tensor.ordinary k T D) : P 0 = 0 := by
  rcases hp with rfl | ⟨_, _, _, _, _, rfl⟩ <;> simp [Tensor.values]

variable [Group G]

private def markOrbit [MulAction G I] (i : I) (X : Placement I) : Placement G :=
  ⟨X.Site, X.cmp, fun g => X.mark (g⁻¹ • i)⟩

private theorem orbit_estimates [MulAction G I] {H S : Finset G} (hH : 1 ∈ H)
    {len : G → ℕ} {r : ℕ} (hl : ∀ a ∈ S * S, a ∈ H ^ (len a) ∧ len a ≤ r)
    (i : I) (X : Placement I)
    (hd : ∀ j ∈ ball H r i, ∀ u ∈ ball H r i, link H j u → dist (X.mark j) (X.mark u) ≤ 2)
    (a : G) (ha : a ∈ S) (b : G) (hb : b ∈ S) :
    (a * b)⁻¹ • i ∈ ball H r i ∧
      dist (X.mark ((a * b)⁻¹ • i)) (X.mark i) ≤ 2 * len (a * b) := by
  obtain ⟨h₁, h₂⟩ := hl _ (Finset.mul_mem_mul ha hb)
  exact ⟨mem_ball i (Finset.pow_subset_pow_right hH h₂ h₁),
    ball_dist hH X.mark hd h₂ h₁⟩

variable [Nonempty E] [Nonempty A] [Nonempty E'] [Nonempty A'] [Nonempty J]

theorem Rigid.finite_detection (K : J → Subgroup G) (hgen : iSup K = ⊤)
    (h : Rigid (hops K) p l p' l') (hm : HasModels k p l p' l') (g : G) :
    ∃ S H : Finset G, ∃ d r : ℕ, ∃ T : Finset (Tensor k S), ∃ ρ : ℝ,
      1 ∈ S ∧ 1 ∈ H ∧ H⁻¹ = H ∧ (↑H : Set G) ⊆ hops K ∧ 0 < d ∧ d ≤ r ∧ g ∈ H ^ d ∧ 0 ∉ T ∧ 0 < ρ ∧
      ∀ (I : Type) [Fintype I] [Nonempty I] [MulAction G I] (v : I → ℝ)
        (x : (S → I) → Tensor k S → ℝ) (good : Set I),
        (∀ i, |v i| ≤ d) → badFraction good ≤ ρ →
        (∀ i ∈ good, ∃ P : Tensor k (ball H r i) → ℝ,
          (P = 0 ∨ ∃ D, P ∈ Tensor.ordinary k (ball H r i) D) ∧
          Passes T (ball H r i) (link H) i (g⁻¹ • i) (v i) x ρ P) →
        (𝔼 i, v i) ≤ 1201 := by
  obtain ⟨len, hf⟩ := finite_hops K hgen
  let d := len g + 1
  obtain ⟨S, hS, hg, U, δ, hδ, hdet⟩ := h.detect_sites g (fun a => 2 * len a) ((d : ℝ) ^ 2)
  have : Nonempty S := ⟨⟨1, hS⟩⟩
  obtain ⟨H, r₀, hH, hinv, hK, hhop, hl₀⟩ := hf (S * S)
  let r := max r₀ d
  have hl (a : G) (ha : a ∈ S * S) : a ∈ H ^ (len a) ∧ len a ≤ r :=
    ⟨(hl₀ a ha).1, (hl₀ a ha).2.trans (le_max_left _ _)⟩
  have hsub (a : G) (ha : a ∈ S) : a ∈ S * S := by
    simpa using Finset.mul_mem_mul hS ha
  have hmem (a : G) (ha : a ∈ S * S) : a ∈ H ^ r :=
    Finset.pow_subset_pow_right hH (hl a ha).2 (hl a ha).1
  let D : ℝ := 4 * r + 1
  obtain ⟨T, η, hη, htest⟩ := finite_terms_tests k U D hδ
  let ρ := min (min 1 (η / 2)) (δ / (D + 3))
  have hD : 0 < D := by unfold D; positivity
  have hp : 0 < ρ := by unfold ρ; positivity
  have hρ : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hη' : 2 * ρ ≤ η := by
    have hh : ρ ≤ η / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hd : ρ * (D + 3) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hroute : g ∈ H ^ d := Finset.pow_subset_pow_right hH (Nat.le_succ _) (hl g (hsub g hg)).1
  refine ⟨S, H, d, r, T.erase 0, ρ, hS, hH, hinv, hK, Nat.succ_pos _, le_max_right _ _, hroute,
    Finset.notMem_erase _ _, hp, ?_⟩
  intro I _ _ _ v x good hv hbad hpass
  let N : I → Finset I := ball H r
  have hc (i : I) : i ∈ N i := center_mem_ball hH r i
  have hmemb (i : I) (a : G) (ha : a ∈ S) : a⁻¹ • i ∈ N i := mem_ball i (hmem a (hsub a ha))
  have hall (i : I) : ∃ P : Tensor k (N i) → ℝ,
      (P = 0 ∨ ∃ D, P ∈ Tensor.ordinary k (N i) D) ∧
      (i ∈ good → Passes (T.erase 0) (N i) (link H) i (g⁻¹ • i) (v i) x ρ P) := by
    by_cases hi : i ∈ good
    · obtain ⟨P, hP, he⟩ := hpass i hi
      exact ⟨P, hP, fun _ => he⟩
    · exact ⟨0, Or.inl rfl, fun hj => (hi hj).elim⟩
  choose P hP ht using hall
  choose X hX h₁ h₂ using fun i => hm.extend (N i) ⟨i, hc i⟩ (P i) (hP i)
  have hh (i : I) (hi : i ∈ good) (a : I) (ha : a ∈ N i) (b : I) (hb : b ∈ N i)
      (he : link H a b) : dist ((X i).mark a) ((X i).mark b) ≤ 1 + ρ := by
    have hh := (ht i hi).2.1 ⟨a, ha⟩ ⟨b, hb⟩ he
    rwa [(hX i).1] at hh
  have hdist (i : I) (hi : i ∈ good) (a : G) (ha : a ∈ S) (b : G) (hb : b ∈ S) :=
    orbit_estimates hH hl i (X i) (fun j hj u hu he => (hh i hi j hj u hu he).trans
      (show 1 + ρ ≤ 2 by linarith)) a ha b hb
  have hrad (i : I) (hi : i ∈ good) (a : G) (ha : a ∈ S) (b : G) (hb : b ∈ S) :
      dist ((X i).mark ((a * b)⁻¹ • i)) ((X i).mark i) ≤ 2 * (r : ℝ) :=
    (hdist i hi a ha b hb).2.trans (by gcongr; exact (hl _ (Finset.mul_mem_mul ha hb)).2)
  let Z := fun i => markOrbit (G := G) i (X i)
  let π := fun a : G => MulAction.toPerm (β := I) a⁻¹
  refine hdet I Z π good v h₁ h₂ ?_ (hbad.trans (by nlinarith)) ?_ ?_ ?_ ?_
  · intro i
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
  · intro i hi a ha b hb
    change dist ((X i).mark ((a * b)⁻¹ • i)) ((X i).mark ((1 : G)⁻¹ • i)) ^ 2 ≤ _
    rw [inv_one, one_smul]
    exact pow_le_pow_left₀ dist_nonneg (hdist i hi a ha b hb).2 2
  · intro i hi a ha hka
    have he := hh i hi _ (hc i) _ (hmemb i a ha) ⟨a, hhop a (hsub a ha) hka, rfl⟩
    change dist ((X i).mark ((1 : G)⁻¹ • i)) ((X i).mark (a⁻¹ • i)) ^ 2 ≤ _
    rw [inv_one, one_smul]
    nlinarith [pow_le_pow_left₀ dist_nonneg he 2]
  · intro i hi a ha hi' u hu w hw
    let z (i : I) (b : G) (hb : b ∈ S) (s : S) : N i :=
      ⟨(b * s.val)⁻¹ • i, mem_ball i (hmem _ (Finset.mul_mem_mul hb s.property))⟩
    have hz (i : I) (hi : i ∈ good) (b : G) (hb : b ∈ S) :
        Realized (fun s : S => (Z i).mark (b * s.val)) (P i ∘ Tensor.place (z i b hb)) D := by
      apply (hX i).2 S (z i b hb) D hD
      intro s t
      have hh := dist_triangle ((X i).mark ((b * s.val)⁻¹ • i)) ((X i).mark i)
        ((X i).mark ((b * t.val)⁻¹ • i))
      rw [dist_comm ((X i).mark i)] at hh
      change dist ((X i).mark ((b * s.val)⁻¹ • i)) ((X i).mark ((b * t.val)⁻¹ • i)) ≤ 4 * r + 1
      linarith [hrad i hi b hb s s.property, hrad i hi b hb t t.property]
    have heq : Subtype.val ∘ z i a ha = Subtype.val ∘ z (π a i) 1 hS := by
      ext s
      simp [z, π, mul_smul]
    refine htest _ _ (hz i hi a ha) (hz _ hi' 1 hS) ?_ u hu w hw
    intro A hA
    by_cases h0 : A = 0
    · simp [h0, Tensor.place_zero, price_zero (hP i), price_zero (hP (π a i)), hη.le]
    have htA := Finset.mem_erase.mpr ⟨h0, hA⟩
    have hL := (ht i hi).2.2 (z i a ha) A htA
    have hR := (ht _ hi').2.2 (z _ 1 hS) A htA
    rw [heq] at hL
    rw [abs_le] at hL hR ⊢
    simp only [Function.comp_apply]
    constructor <;> linarith
  · intro i hi
    have hval := (ht i hi).1 ⟨i, hc i⟩ ⟨_, hmemb i g hg⟩ rfl rfl
    rw [(hX i).1, abs_le] at hval
    have hd' := hrad i hi 1 hS g hg
    rw [one_mul, dist_comm] at hd'
    let d := dist ((X i).mark i) ((X i).mark (g⁻¹ • i))
    change -ρ ≤ v i - d ∧ v i - d ≤ ρ at hval
    have hd0 : 0 ≤ d := dist_nonneg
    have hv' : |v i| ≤ d + ρ := abs_le.mpr ⟨by linarith, by linarith⟩
    have hs := pow_le_pow_left₀ (abs_nonneg _) hv' 2
    rw [sq_abs] at hs
    have hprod : ρ * (2 * d + ρ) ≤ δ := (mul_le_mul_of_nonneg_left
      (show 2 * d + ρ ≤ D + 3 by unfold D d; linarith) hp.le).trans hd
    simp only [Z, markOrbit, inv_one, one_smul]
    change _ ≤ d ^ 2 + δ
    linarith

end OAI.LinearAlgebra.MatrixExponent.Routing
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Install

variable {b : ℕ}

def bucket (q z : ℕ) (x : Fin (2 ^ b) → Bool) (i : Fin (2 ^ b)) : Bool :=
  x i && decide (Control.histogram x true (some i) / 2 ^ q = z)

private abbrev rank (x : Fin (2 ^ b) → Bool) (i : Fin (2 ^ b)) := Control.histogram x true (some i)

private theorem rank_lt {x : Fin (2 ^ b) → Bool} {i : Fin (2 ^ b)} (hi : x i = true) :
    rank x i < (Finset.univ.filter fun j => x j).card := by
  simpa only [Control.rank, hi, Control.histogram_none] using Control.rank_lt x i

theorem bucket_card (q z : ℕ) (x : Fin (2 ^ b) → Bool) :
    (Finset.univ.filter fun i => bucket q z x i).card ≤ 2 ^ q := by
  rw [← Finset.card_range (2 ^ q)]
  apply Finset.card_le_card_of_injOn (fun i => rank x i % 2 ^ q)
  · exact fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos q))
  intro i hi j hj eq
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, bucket,
    Bool.and_eq_true, decide_eq_true_eq] at hi hj
  have he : rank x i = rank x j := by
    rw [← Nat.mod_add_div (rank x i) (2 ^ q), ← Nat.mod_add_div (rank x j) (2 ^ q)]
    exact congrArg₂ (fun r d => r + 2 ^ q * d) eq (hi.2.trans hj.2.symm)
  apply Control.rank_injective x
  exact Prod.ext (hi.1.trans hj.1.symm) (by simpa only [Control.rank, hi.1, hj.1] using he)

theorem buckets_card (c q : ℕ) (x : Fin (2 ^ b) → Bool) :
    (Finset.univ.filter fun z : Fin (2 ^ c) => ∃ i, bucket q z.val x i = true).card * 2 ^ q ≤
      (Finset.univ.filter fun i => x i).card + 2 ^ q := by
  let n := (Finset.univ.filter fun i => x i).card
  have hc : (Finset.univ.filter fun z : Fin (2 ^ c) => ∃ i, bucket q z.val x i = true).card ≤
      n / 2 ^ q + 1 := by
    rw [← Finset.card_range (n / 2 ^ q + 1)]
    refine Finset.card_le_card_of_injOn Fin.val ?_ Fin.val_injective.injOn
    intro z hz
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hz).2
    simp only [bucket, Bool.and_eq_true, decide_eq_true_eq] at hi
    apply Finset.mem_range.mpr
    rw [← hi.2]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (rank_lt hi.1).le)
  calc
    _ ≤ (n / 2 ^ q + 1) * 2 ^ q := Nat.mul_le_mul_right _ hc
    _ ≤ n + 2 ^ q := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

theorem mem_bucket {c q : ℕ} (h : b ≤ c + q) {x : Fin (2 ^ b) → Bool} {i : Fin (2 ^ b)}
    (hi : x i = true) : ∃! z : Fin (2 ^ c), bucket q z.val x i = true := by
  have hr : rank x i / 2 ^ q < 2 ^ c := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q)).mpr
    rw [← Nat.pow_add]
    calc
      rank x i < (Finset.univ.filter fun j => x j).card := rank_lt hi
      _ ≤ 2 ^ b := by simpa using Finset.card_le_univ (Finset.univ.filter fun j => x j)
      _ ≤ 2 ^ (c + q) := Nat.pow_le_pow_right (by decide) h
  refine ⟨⟨_, hr⟩, by simp [bucket, hi], fun z hz => ?_⟩
  simp only [bucket, Bool.and_eq_true, decide_eq_true_eq] at hz
  exact Fin.ext hz.2.symm

end OAI.LinearAlgebra.MatrixExponent.Install
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install
open Finset

private theorem choose_bound (n r : ℕ) (hr : 0 < r) :
    (n.choose r : ℝ) ≤ (3 * n / r : ℝ) ^ r := by
  have h : (r : ℝ) ^ r / r.factorial ≤ (3 : ℝ) ^ r := calc
    _ ≤ Real.exp (r : ℝ) := Real.pow_div_factorial_le_exp _ (by positivity) _
    _ = (Real.exp 1) ^ r := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ 3 ^ r := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le _
  calc
    _ ≤ (n : ℝ) ^ r / r.factorial := Nat.choose_le_pow_div r n
    _ = ((n : ℝ) / r) ^ r * ((r : ℝ) ^ r / r.factorial) := by
      rw [div_pow, div_mul_div_cancel₀ (by positivity)]
    _ ≤ ((n : ℝ) / r) ^ r * 3 ^ r := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [← mul_pow]; ring

private theorem failure_bound {n r : ℕ} (hr : 0 < r) (hn : 0 < n) (hs : r * 65536 ≤ n) :
    ((2 * (2 * n)).choose r : ℝ) * n.choose (4 * r) * (4 * r / n : ℝ) ^ (6 * r) ≤ (1 / 2 : ℝ) ^ r := by
  have h₁ := choose_bound (2 * (2 * n)) r hr
  have h₂ := choose_bound n (4 * r) (by omega)
  push_cast at h₁ h₂
  calc
    _ ≤ (3 * (2 * (2 * n)) / r : ℝ) ^ r * (3 * n / (4 * r) : ℝ) ^ (4 * r) * (4 * r / n : ℝ) ^ (6 * r) := by gcongr
    _ = (15552 * r / n : ℝ) ^ r := by
      rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
      congr 1
      field_simp
      ring
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have : (r : ℝ) * 65536 ≤ n := by exact_mod_cast hs
      linarith

private abbrev Raw (n : ℕ) := Candidate (2 * n) → Fin 6 → Fin n

private def trapped {n : ℕ} (S : Finset (Candidate (2 * n))) (T : Finset (Fin n)) : Finset (Raw n) :=
  Fintype.piFinset fun i => Fintype.piFinset fun _ => if i ∈ S then T else univ

private theorem trapped_count {n : ℕ} (hn : 0 < n) (S : Finset (Candidate (2 * n))) (T : Finset (Fin n)) :
    ((trapped S T).card : ℝ) =
      Fintype.card (Raw n) * (T.card / n : ℝ) ^ (6 * S.card) := by
  rw [trapped, Fintype.card_piFinset, Nat.cast_prod]
  calc
    _ = ∏ i : Candidate (2 * n), ((n : ℝ) ^ 6 * (if i ∈ S then (T.card / n : ℝ) ^ 6 else 1)) := by
      apply prod_congr rfl
      intro i _
      rw [Fintype.card_piFinset_const]
      by_cases h : i ∈ S
      · rw [ite_eq_left h, ite_eq_left h, Nat.cast_pow, ← mul_pow, mul_div_cancel₀ _ (by positivity)]
      · simp [h]
    _ = _ := by
      rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, prod_const, pow_mul]
      simp [Raw]

private def failures (n r : ℕ) : Finset (Raw n) :=
  ((univ.powersetCard r) ×ˢ (univ.powersetCard (4 * r))).biUnion fun st => trapped st.1 st.2

private theorem failures_count {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (hs : r * 65536 ≤ n) :
    ((failures n r).card : ℝ) ≤ Fintype.card (Raw n) * (1 / 2 : ℝ) ^ r := by
  let st := (univ : Finset (Candidate (2 * n))).powersetCard r ×ˢ
    (univ : Finset (Fin n)).powersetCard (4 * r)
  calc
    _ ≤ ∑ p ∈ st, ((trapped p.1 p.2).card : ℝ) := by
      rw [← Nat.cast_sum, Nat.cast_le]
      exact card_biUnion_le
    _ = st.card * (Fintype.card (Raw n) * (4 * r / n : ℝ) ^ (6 * r)) := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro p hp
      obtain ⟨h₁, h₂⟩ := mem_product.mp hp
      rw [trapped_count hn, (mem_powersetCard.mp h₁).2, (mem_powersetCard.mp h₂).2]
      push_cast
      rfl
    _ = Fintype.card (Raw n) * (((2 * (2 * n)).choose r : ℝ) * n.choose (4 * r) * (4 * r / n : ℝ) ^ (6 * r)) := by
      simp only [st, card_product, card_powersetCard, card_univ, Fintype.card_fin, Nat.cast_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (failure_bound hr hn hs) (by positivity)

private theorem half_sum (k : ℕ) :
    (∑ i ∈ range k, (1 / 2 : ℝ) ^ (i + 1)) = 1 - (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, pow_succ]; ring

private theorem raw_exists (n : ℕ) (hn : 0 < n) :
    ∃ g : Raw n, ∀ S : Finset (Candidate (2 * n)), S.card * 65536 ≤ n →
      4 * S.card ≤ (S.biUnion (fun i => univ.image (g i))).card := by
  let k := n / 65536
  let bad := (range k).biUnion fun i => failures n (i + 1)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hb : (bad.card : ℝ) < Fintype.card (Raw n) := calc
    _ ≤ ∑ i ∈ range k, ((failures n (i + 1)).card : ℝ) := by
      rw [← Nat.cast_sum, Nat.cast_le]
      exact card_biUnion_le
    _ ≤ ∑ i ∈ range k, Fintype.card (Raw n) * (1 / 2 : ℝ) ^ (i + 1) := by
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      exact failures_count hn (by omega) (by omega)
    _ = Fintype.card (Raw n) * (1 - (1 / 2 : ℝ) ^ k) := by rw [← mul_sum, half_sum]
    _ < _ := mul_lt_of_lt_one_right (by exact_mod_cast Fintype.card_pos (α := Raw n))
      (sub_lt_self _ (by positivity))
  obtain ⟨g, _, hg⟩ := exists_mem_notMem_of_card_lt_card
    (show bad.card < (univ : Finset (Raw n)).card from Nat.cast_lt.mp hb)
  refine ⟨g, fun S hS => ?_⟩
  by_contra! hlt
  obtain ⟨T, hT, hc⟩ := exists_superset_card_eq hlt.le
    (by simpa using (show 4 * S.card ≤ n by omega))
  apply hg
  refine mem_biUnion.mpr ⟨S.card - 1, mem_range.mpr (by omega), ?_⟩
  rw [show S.card - 1 + 1 = S.card by omega, failures]
  refine mem_biUnion.mpr ⟨(S, T), by simp [hc], ?_⟩
  refine Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mpr (fun j => ?_))
  by_cases hi : i ∈ S
  · simpa only [ite_eq_left hi] using hT (mem_biUnion.mpr ⟨i, hi, mem_image_of_mem _ (mem_univ j)⟩)
  · simp [hi]

private theorem split_links (n : ℕ) (hn : 0 < n) (f : Link (2 * n) → Fin n) :
    ∃ (e : Link (2 * n) → Fin (2 * n) × Fin 24) (old : Fin (2 * n) → Fin n),
      Function.Injective e ∧ ∀ x, old (e x).1 = f x := by
  classical
  let fiber := fun j => {x // f x = j}
  let block := fun j => Fin (Fintype.card (fiber j) / 24 + 1)
  have hl : (∑ j, Fintype.card (fiber j)) = 24 * n := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv f)]
    simp [Link, Candidate]
    omega
  have hb : Fintype.card (Sigma block) ≤ Fintype.card (Fin (2 * n)) := by
    have he : (∑ j, Fintype.card (fiber j) / 24) * 24 ≤ 24 * n := by
      rw [sum_mul, ← hl]
      exact sum_le_sum (fun j _ => Nat.div_mul_le_self _ _)
    simp only [Fintype.card_sigma, block, Fintype.card_fin, sum_add_distrib, sum_const,
      card_univ, nsmul_eq_mul, Nat.cast_id, mul_one]
    omega
  let enc := Classical.choice (Function.Embedding.nonempty_of_card_le hb)
  have : Nonempty (Sigma block) := ⟨⟨⟨0, hn⟩, ⟨0, by omega⟩⟩⟩
  obtain ⟨dec, hdec⟩ := enc.injective.hasLeftInverse
  have hsize (j) : Fintype.card (fiber j) ≤ Fintype.card (block j × Fin 24) := by
    simp only [block, Fintype.card_prod, Fintype.card_fin]
    omega
  let spot (j) := Classical.choice (Function.Embedding.nonempty_of_card_le (hsize j))
  let route (x : Sigma fiber) : Fin (2 * n) × Fin 24 :=
    (enc ⟨x.1, (spot x.1 x.2).1⟩, (spot x.1 x.2).2)
  have hi : Function.Injective route := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have he := enc.injective (congrArg Prod.fst h)
    have hij : i = j := congrArg Sigma.fst he
    subst j
    have hs := congrArg Prod.snd h
    have hxy : spot i x = spot i y :=
      Prod.ext (eq_of_heq (Sigma.mk.inj he).2) hs
    rw [(spot i).injective hxy]
  refine ⟨route ∘ (Equiv.sigmaFiberEquiv f).symm, fun j => (dec j).1,
    hi.comp (Equiv.sigmaFiberEquiv f).symm.injective, ?_⟩
  intro x
  exact congrArg Sigma.fst (hdec _)

theorem graph_exists (n : ℕ) (hn : 0 < n) :
    ∃ g : Graph (2 * n), Expands g ∧ ∀ j, degree g univ j ≤ 24 := by
  obtain ⟨f, hf⟩ := raw_exists n hn
  obtain ⟨e, old, he, hold⟩ := split_links n hn (Function.uncurry f)
  let g : Graph (2 * n) := fun i j => (e (i, j)).1
  refine ⟨g, ?_, fun j => ?_⟩
  · intro S hS
    have hS' : S.card * 65536 ≤ n := by linarith only [hS]
    refine (hf S hS').trans (card_le_card_of_surjOn old ?_)
    intro y hy
    obtain ⟨i, hi, hj⟩ := mem_biUnion.mp hy
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    exact ⟨g i k, mem_biUnion.mpr ⟨i, hi, mem_image_of_mem _ hk⟩, hold (i, k)⟩
  · unfold degree
    rw [← card_fin 24]
    apply card_le_card_of_injOn (fun x => (e x).2) (fun _ _ => mem_univ _)
    intro x hx y hy hxy
    exact he (Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) hxy)

end OAI.LinearAlgebra.MatrixExponent.Install
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install

variable {n : ℕ} {g : Graph n}

theorem depends_init (n : ℕ) : Depends (init (n := n)) 1 := by
  rintro ⟨i, k⟩
  refine ⟨{i}, by simp, fun x y h => ?_⟩
  cases k
  · exact h _ (by simp)
  · rfl

theorem depends_step (h : ∀ j, degree g Finset.univ j ≤ 24) : Depends (step g) 200 := by
  rintro ⟨i, r⟩
  let links (j : Fin n) : Finset (Link n) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun e => g e.1 e.2 = j)
  let neighbors (k : Fin 6) : Finset (Status n) :=
    (links (g i k)).image (fun e => (e.1, none))
  let U := Finset.univ.biUnion neighbors
  refine ⟨insert (i, r) (insert (i, none) U), ?_, fun x y he => ?_⟩
  · have hu : U.card ≤ 144 := calc
      U.card ≤ ∑ k, (neighbors k).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin 6, 24 := Finset.sum_le_sum (fun k _ => Finset.card_image_le.trans (h (g i k)))
      _ = _ := by simp
    have := Finset.card_insert_le (i, r) (insert (i, none) U)
    have := Finset.card_insert_le (i, none) U
    omega
  have hd (k : Fin 6) : degree g (active x) (g i k) = degree g (active y) (g i k) := by
    unfold degree
    apply congrArg Finset.card
    ext e
    simp only [Finset.mem_filter, Finset.mem_product, mem_active, Finset.mem_univ, and_true]
    by_cases hj : g e.1 e.2 = g i k
    · have hm : (e.1, none) ∈ U := Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_univ _, Finset.mem_image.mpr ⟨e, by simp [links, hj], rfl⟩⟩
      rw [he _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))]
    · simp only [hj, and_false]
  have hf : first g (active x) i = first g (active y) i := by simp only [first, hd]
  have ha := he (i, none) (by simp)
  have hb := he (i, r) (by simp)
  cases r <;> simp only [step, hf, ha, hb]

private def readLinks (x : Status n → Bool) (e : Link n) := x (e.1, some e.2)

private theorem depends_read (n : ℕ) : Depends (readLinks (n := n)) 1 :=
  fun e => ⟨{(e.1, some e.2)}, by simp, fun _ _ h => h _ (by simp)⟩

def assignCost := 100 * (1 + localCost 1 + localCost 200)

theorem assign_net (F : Type) [Field F] (h : ∀ j, degree g Finset.univ j ≤ 24) :
    BNet F (fun mask (e : Link n) => assign g mask e.1 e.2) (assignCost * n * (1 + rounds n)) := by
  let M := 14 * (1 + localCost 1 + localCost 200) * n
  have seed : BNet F (init (n := n)) M := by
    apply ((depends_init n).bnet F).mono
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, M]
    ring_nf
    omega
  have next : BNet F (step g) M := by
    apply ((depends_step h).bnet F).mono
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, M]
    ring_nf
    omega
  have last : BNet F (readLinks (n := n)) M := by
    apply ((depends_read n).bnet F).mono
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, M]
    ring_nf
    omega
  have run (r : ℕ) : BNet F (fun mask => (step g)^[r] (init mask)) (M + r * M) := by
    induction r with
    | zero => simpa using seed
    | succ r ih =>
      simpa only [Function.comp_def, Function.iterate_succ_apply', Nat.succ_mul, Nat.add_assoc] using
        ih.comp next
  apply ((run (rounds n)).comp last).mono
  unfold M assignCost
  ring_nf
  omega

end OAI.LinearAlgebra.MatrixExponent.Install
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install

def switchCost := 20 * (assignCost + localCost 48 + 1)

variable (F J : Type) [Field F] [Fintype J]

private theorem half_net (l : ℕ) (hl : 1 ≤ l) :
    ∃ f : Records (Fin (2 * 2 ^ l)) J → Records (Fin (2 ^ l)) J,
      BNet F f (switchCost * 2 ^ l * (1 + l + Fintype.card J)) ∧
      ∀ x, (marked x).card * 131072 ≤ 2 ^ l → Carries x (f x) := by
  have hex : ∃ g : Graph (2 ^ l), Expands g ∧ ∀ j, degree g Finset.univ j ≤ 24 := by
    cases l with
    | zero => omega
    | succ l =>
      rw [pow_succ']
      exact graph_exists (2 ^ l) (by positivity)
  obtain ⟨g, he, hd⟩ := hex
  have sig := (assign_net F hd).parallel (BNet.id F (Candidate (2 ^ l) × J))
  have sw := (depends_switch (J := J) g hd).bnet F
  refine ⟨switch g ∘ signal g, (sig.comp sw).mono ?_, switch_carries g (by positivity) he⟩
  simp only [rounds, Nat.clog_pow _ _ (by decide : 1 < 2), switchCost,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring_nf
  omega

theorem compact (h k : ℕ) (hh : 1 ≤ h) :
    ∃ f : Records (Fin (2 ^ (h + k))) J → Records (Fin (2 ^ h)) J,
      BNet F f ((switchCost + 1) * 2 ^ (h + k) * (1 + h + k + Fintype.card J)) ∧
      ∀ x, (marked x).card * 131072 ≤ 2 ^ h → Carries x (f x) := by
  induction k with
  | zero =>
    refine ⟨id, (BNet.id F _).mono ?_, fun _ _ => ⟨.refl _, fun _ _ => rfl⟩⟩
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.add_zero]
    ring_nf
    omega
  | succ k ih =>
    rw [← Nat.add_assoc h k, pow_succ']
    obtain ⟨f, hf, ef⟩ := half_net F J (h + k) (by omega)
    obtain ⟨g, hg, eg⟩ := ih
    refine ⟨_, (hf.comp hg).mono ?_, fun x hx => ?_⟩
    · ring_nf
      omega
    · have ht := ef x (hx.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right h k)))
      exact ht.trans (eg _ (by rwa [ht.card]))

end OAI.LinearAlgebra.MatrixExponent.Install
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install

variable {F I J K : Type} [Field F]

theorem Carries.prod [Fintype I] [Fintype K] {x : Records I J} {y : Records K J}
    (h : Carries x y) (f : (J → Bool) → F) :
    (∏ i ∈ marked y, f (payload y i)) = ∏ i ∈ marked x, f (payload x i) := by
  rw [← Finset.prod_coe_sort (marked y), ← Finset.prod_coe_sort (marked x)]
  symm
  exact Fintype.prod_equiv h.choose _ _ (fun i => congrArg f (funext (h.choose_spec i)).symm)

private def fill (dummy : J → Bool) (x : Records I J) (ij : I × J) : Bool :=
  if x (.inl ij.1) then x (.inr ij) else dummy ij.2

private theorem fill_depends (dummy : J → Bool) : Depends (fill (I := I) dummy) 2 := by
  classical
  intro ij
  refine ⟨{.inl ij.1, .inr ij}, by simp, fun x y h => ?_⟩
  simp only [fill, h (.inl ij.1) (by simp), h (.inr ij) (by simp)]

private theorem filled_prod [Fintype I] {f : (J → Bool) → F} {dummy : J → Bool}
    (he : f dummy = 1) (x : Records I J) :
    (∏ i, f (fun j => fill dummy x (i, j))) = ∏ i ∈ marked x, f (payload x i) := by
  rw [marked, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : x (.inl i) = true
  · simp [h, fill]; rfl
  · simp [h, fill, he]

def poolCost := switchCost + 2 + localCost 2

theorem pool [Fintype J] {h k m : ℕ} {f : (J → Bool) → F}
    (hh : 1 ≤ h) (hf : Weight F f m) (dummy : J → Bool) (he : f dummy = 1) :
    ∃ g : Records (Fin (2 ^ (h + k))) J → F,
      Weight F g (2 ^ h * m + poolCost * 2 ^ (h + k) * (1 + h + k + Fintype.card J)) ∧
      ∀ x, (marked x).card * 131072 ≤ 2 ^ h → g x = ∏ i ∈ marked x, f (payload x i) := by
  obtain ⟨c, hc, heq⟩ := compact F J h k hh
  have ht := (fill_depends (I := Fin (2 ^ h)) dummy).bnet F
  have hw := (hc.comp ht).weight (hf.prod h)
  refine ⟨_, hw.mono ?_, fun x hx => (filled_prod he (c x)).trans ((heq x hx).prod f)⟩
  have hk : 2 ^ h ≤ 2 ^ (h + k) := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Bus, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hu : 2 ^ h + 2 ^ h * Fintype.card J + localCost 2 * (2 ^ h * Fintype.card J) ≤
      (1 + localCost 2) * 2 ^ (h + k) * (1 + h + k + Fintype.card J) := by
    calc
      _ ≤ (1 + localCost 2) * 2 ^ h * (1 + Fintype.card J) := by ring_nf; omega
      _ ≤ _ := by gcongr; omega
  unfold poolCost
  grw [hu]
  exact le_of_eq (by ring)

end OAI.LinearAlgebra.MatrixExponent.Install
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install

abbrev Idx (s : ℕ) := Fin (2 ^ s)

variable {s r : ℕ}

def Aligned (o : Fin r) (idOf : (Fin r → Bool) → Idx s)
    (x : Records (Idx s) (Fin r)) : Prop :=
  (∀ i ∈ marked x, idOf (payload x i) ∈ marked x) ∧
    Set.InjOn (fun i => (idOf (payload x i), payload x i o)) (marked x)

def select (idOf : (Fin r → Bool) → Idx s) (q j : ℕ)
    (x : Records (Idx s) (Fin r)) : Records (Idx s) (Fin r) :=
  Sum.elim (fun i => x (.inl i) && bucket q j (x ∘ Sum.inl) (idOf (payload x i))) (x ∘ Sum.inr)

def batches (idOf : (Fin r → Bool) → Idx s) (q c : ℕ)
    (x : Records (Idx s) (Fin r)) : Records (Idx c) (Bus (Idx s) (Fin r)) :=
  Sum.elim (fun j => decide (∃ i, bucket q j.val (x ∘ Sum.inl) i = true))
    (fun z => select idOf q z.1.val x z.2)

end OAI.LinearAlgebra.MatrixExponent.Install
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install

variable {s r q c : ℕ} {idOf : (Fin r → Bool) → Idx s}
variable {x : Records (Idx s) (Fin r)} {o : Fin r}

private theorem mem_select {z : ℕ} {i : Idx s} : i ∈ marked (select idOf q z x) ↔
    i ∈ marked x ∧ bucket q z (x ∘ Sum.inl) (idOf (payload x i)) = true := by
  simp [select]

private theorem selected (hx : Aligned o idOf x) (q z : ℕ) :
    (marked (select idOf q z x)).card ≤ 2 * 2 ^ q ∧ Unambiguous (select idOf q z x) := by
  let f (i) := (idOf (payload x i), payload x i o)
  let S := Finset.univ.filter (fun i => bucket q z (x ∘ Sum.inl) i)
  have inj : Set.InjOn f (marked (select idOf q z x)) :=
    fun _ hi _ hj => hx.2 (mem_select.mp hi).1 (mem_select.mp hj).1
  constructor
  · calc
      _ ≤ (S ×ˢ (Finset.univ : Finset Bool)).card := by
        refine Finset.card_le_card_of_injOn f ?_ inj
        intro i hi
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_select.mp hi).2⟩, Finset.mem_univ _⟩
      _ = 2 * S.card := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (bucket_card q z _)
  · intro i hi j hj h
    apply inj hi hj
    exact congrArg (fun p => (idOf p, p o)) h

theorem divide {s r q c : ℕ} (o : Fin r) (idOf : (Fin r → Bool) → Idx s)
    (hf : ∀ p, idOf (flip o p) = idOf p) (hc : s ≤ c + q)
    (x : Records (Idx s) (Fin r)) (hx : Aligned o idOf x) :
    let y := batches idOf q c x
    (marked y).card * 2 ^ q ≤ (marked x).card + 2 ^ q ∧
    (∀ j ∈ marked y, (marked (payload y j)).card ≤ 2 * 2 ^ q ∧ Unambiguous (payload y j)) ∧
    ((∀ j ∈ marked y, Closed o (payload y j)) ↔ Closed o x) := by
  let y := batches idOf q c x
  have hy : marked y = Finset.univ.filter (fun z : Idx c => ∃ i, bucket q z.val (x ∘ Sum.inl) i = true) :=
    by ext; simp [y, batches]
  refine ⟨?_, fun j _ => selected hx q j.val, ?_, ?_⟩
  · rw [hy]
    exact buckets_card c q (x ∘ Sum.inl)
  · intro h i hi
    obtain ⟨z, hz, _⟩ := mem_bucket hc (x := x ∘ Sum.inl) (mem_marked.mp (hx.1 i hi))
    have hzy : z ∈ marked y := by
      rw [hy]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hz⟩
    have hh : Closed o (select idOf q z.val x) := h z hzy
    obtain ⟨j, hj, he⟩ := hh i (mem_select.mpr ⟨hi, hz⟩)
    exact ⟨j, (mem_select.mp hj).1, he⟩
  · intro h z _
    change Closed o (select idOf q z.val x)
    intro i hi
    obtain ⟨hi, hb⟩ := mem_select.mp hi
    obtain ⟨j, hj, he⟩ := h i hi
    exact ⟨j, mem_select.mpr ⟨hj, by rw [he, hf]; exact hb⟩, he⟩

end OAI.LinearAlgebra.MatrixExponent.Install
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install

structure Layer where

  l : ℕ

  u : ℕ

  o : ℕ

  c : ℕ

  d : ℕ

  r : ℕ
  orientation : Fin r
  l_pos : 1 ≤ l
  o_pos : 1 ≤ o
  fits : 1 + l + r ≤ u

namespace Layer

variable (p : Layer)

abbrev Footprint := Bus (Fin (2 ^ (p.l + p.d))) (Fin p.r)
abbrev Ports := Bus (Fin (2 ^ (p.o + p.c))) p.Footprint

def Valid (x : p.Ports → Bool) : Prop :=
  (marked x).card * 131072 ≤ 2 ^ p.o ∧ ∀ i ∈ marked x,
    (marked (payload x i)).card * 131072 ≤ 2 ^ p.l ∧ Unambiguous (payload x i)

open Classical in
noncomputable def close (F : Type) [Field F] (x : p.Ports → Bool) : F :=
  ∏ i ∈ marked x, if Closed p.orientation (payload x i) then 1 else 0

def work : ℕ :=
  2 ^ (p.o + p.c) * (1 + p.o + p.c + 2 ^ (p.l + p.d) * (1 + p.l + p.d + p.u))

def Open (F : Type) [Field F] (h v m : ℕ) : Prop :=
  ∃ (b : Wire) (e : p.Ports ≃ slots b) (f : Val (Tagged.inputs h (word v)) → Val b → F),
    Net F (Tagged.inputs h (word v)) b f m ∧
    (∀ x y, f x y ≠ 0 → p.Valid (bits b y ∘ e)) ∧
    ∀ x, Tagged.tag F h (word v) x () = ∑ y, f x y * p.close F (bits b y ∘ e)

end Layer

def OpenProtocol (F : Type) [Field F] : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ τ : ℝ, 0 < τ → ∃ Y : ℝ, 0 < Y ∧ ∃ J : ℕ,
    ∀ A : ℕ, J ≤ A → ∀ ζ : ℝ, 0 < ζ → ∀ᶠ h : ℕ in Filter.atTop,
      ∃ (p : Layer) (m : ℕ), (p.l : ℝ) ≤ τ * h ∧ Y * (h : ℝ) ^ A ≤ p.u ∧
        (2 : ℝ) ^ p.o * (2 : ℝ) ^ p.l * p.u ≤ C * (2 : ℝ) ^ h * (h : ℝ) ^ A ∧
        (m + p.work : ℕ) ≤ (2 : ℝ) ^ h * (h : ℝ) ^ A * (h : ℝ) ^ ζ ∧ p.Open F h (h ^ A) m

end OAI.LinearAlgebra.MatrixExponent.Install
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install

open Classical
variable {F : Type} [Field F] {m : ℕ}

private def cost := poolCost + switchCost + 1002

private theorem Layer.bill (p : Layer) (m : ℕ) :
    2 ^ p.o * ((switchCost + 1) * 2 ^ (p.l + p.d) * (1 + p.l + p.d + p.r) + (m + 1000 * 2 ^ p.l * p.u)) +
        poolCost * 2 ^ (p.o + p.c) * (1 + p.o + p.c + Fintype.card p.Footprint) ≤
      2 ^ p.o * m + cost * p.work := by
  have hr := p.fits
  have ho : 2 ^ p.o ≤ 2 ^ (p.o + p.c) := Nat.pow_le_pow_right (by decide) (by omega)
  have hl : 2 ^ p.l ≤ 2 ^ (p.l + p.d) := Nat.pow_le_pow_right (by decide) (by omega)
  have a : 2 ^ p.o * 2 ^ (p.l + p.d) * (1 + p.l + p.d + p.r) ≤ p.work := by
    unfold work
    rw [mul_assoc]
    apply Nat.mul_le_mul ho
    exact (Nat.mul_le_mul_left _ (show 1 + p.l + p.d + p.r ≤ 1 + p.l + p.d + p.u by omega)).trans
      (Nat.le_add_left ..)
  have b : 2 ^ p.o * 2 ^ p.l * p.u ≤ p.work := by
    unfold work
    rw [mul_assoc]
    apply Nat.mul_le_mul ho
    exact (Nat.mul_le_mul hl (Nat.le_add_left ..)).trans (Nat.le_add_left ..)
  have c : 2 ^ (p.o + p.c) * (1 + p.o + p.c + Fintype.card p.Footprint) ≤ p.work := by
    unfold work
    gcongr
    simp only [Footprint, Bus, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [← mul_one_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have h₁ := Nat.mul_le_mul_left (switchCost + 1) a
  have h₂ := Nat.mul_le_mul_left 1000 b
  have h₃ := Nat.mul_le_mul_left poolCost c
  unfold cost
  ring_nf at h₁ h₂ h₃ ⊢
  omega

private theorem Layer.install (p : Layer) (ht : Radix.Tag F p.l p.u m) :
    ∃ f : (p.Ports → Bool) → F, Weight F f (2 ^ p.o * m + cost * p.work) ∧
      ∀ x, p.Valid x → f x = p.close F x := by
  obtain ⟨s, hs, es⟩ := compact F (Fin p.r) p.l p.d p.l_pos
  obtain ⟨g, hg, eg⟩ := check_turns p.orientation (by simpa using p.fits) ht
  have verify (x : p.Footprint → Bool) (hx : (marked x).card * 131072 ≤ 2 ^ p.l)
      (hy : Unambiguous x) : (g ∘ s) x = if Closed p.orientation x then 1 else 0 := by
    have he := es x hx
    simp only [Function.comp_apply, eg _ (he.unambiguous hy), he.closed_iff]
  let dummy : p.Footprint → Bool := fun _ => false
  have hd : marked dummy = ∅ := by simp [marked, dummy]
  have he : (g ∘ s) dummy = 1 := by
    rw [verify dummy (by simp [hd]) (by simp [Unambiguous, hd])]
    simp [Closed, hd]
  obtain ⟨f, hf, ef⟩ := pool (k := p.c) p.o_pos (hs.weight hg) dummy he
  refine ⟨f, hf.mono ?_, fun x hx => ?_⟩
  · simpa only [Fintype.card_fin] using p.bill m
  · rw [ef x hx.1]
    exact Finset.prod_congr rfl fun i hi => verify _ (hx.2 i hi).1 (hx.2 i hi).2

private theorem Layer.contract (p : Layer) {h v s : ℕ} (ho : p.Open F h v m)
    (ht : Radix.Tag F p.l p.u s) :
    ∃ n ≤ (m + cost * p.work) + 2 ^ p.o * s, Radix.Tag F h v n := by
  obtain ⟨g, hg, he⟩ := p.install ht
  obtain ⟨b, e, f, hf, hv, hsum⟩ := ho
  obtain ⟨u, hu, hk⟩ := hg b e
  refine ⟨m + u, by omega, ?_⟩
  unfold Radix.Tag
  convert hf.comp hk using 1
  funext x _
  rw [hsum x]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : f x y = 0
  · simp only [hy, zero_mul]
  · rw [he _ (hv x y hy)]

theorem protocol_of_open (ho : OpenProtocol F) : Radix.Protocol F := by
  obtain ⟨C, hC, hh⟩ := ho
  refine ⟨C, hC, fun τ hτ => ?_⟩
  obtain ⟨Y, hY, J, hJ⟩ := hh τ hτ
  refine ⟨Y, hY, J, fun A hA ζ hζ => ?_⟩
  have grow := ((tendsto_rpow_atTop (half_pos hζ)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hJ A hA _ (half_pos hζ), grow.eventually_ge_atTop (cost + 1 : ℕ),
    Filter.eventually_gt_atTop 0] with h H hb hp
  obtain ⟨p, m, hl, hu, hL, hm, hg⟩ := H
  refine ⟨p.l, p.u, m + cost * p.work, 2 ^ p.o, p.l_pos, hl, hu, by simpa using hL, ?_,
    fun s ht => p.contract hg ht⟩
  calc
    (↑(m + cost * p.work) : ℝ) ≤ (↑(m + p.work) : ℝ) * (cost + 1 : ℕ) := by
      exact_mod_cast (show m + cost * p.work ≤ (m + p.work) * (cost + 1) by ring_nf; omega)
    _ ≤ ((2 : ℝ) ^ h * (h : ℝ) ^ A * (h : ℝ) ^ (ζ / 2)) * (h : ℝ) ^ (ζ / 2) :=
      mul_le_mul hm hb (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add (by positivity), add_halves]

end OAI.LinearAlgebra.MatrixExponent.Install
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install

structure Plan where
  layer : Layer

  g : ℕ

  t : ℕ

  q : ℕ
  partition : Idx g × Idx t ≃ Idx (layer.o + layer.c)
  enough : layer.l + layer.d ≤ t + q
  fits : q + 18 ≤ layer.l
  ids : slots (word (layer.l + layer.d)) → Fin layer.r
  disjoint : ∀ i, ids i ≠ layer.orientation

namespace Plan

variable (p : Plan)

abbrev width := p.layer.l + p.layer.d
abbrev Ports := Idx p.g × p.layer.Footprint

def block (x : p.Ports → Bool) (i : Idx p.g) (j : p.layer.Footprint) : Bool := x (i, j)

noncomputable def idOf (v : Fin p.layer.r → Bool) : Idx p.width :=
  Control.decode p.width (v ∘ p.ids)

def Valid (x : p.Ports → Bool) : Prop :=
  (∀ i, Aligned p.layer.orientation p.idOf (p.block x i)) ∧
  ((∑ i, (marked (p.block x i)).card) + 2 ^ p.g * 2 ^ p.q) * 131072 ≤ 2 ^ p.layer.o * 2 ^ p.q

open Classical in
noncomputable def close (F : Type) [Field F] (x : p.Ports → Bool) : F :=
  if ∀ i, Closed p.layer.orientation (p.block x i) then 1 else 0

def layout : Idx p.g × Bus (Idx p.t) p.layer.Footprint ≃ p.layer.Ports :=
  (Equiv.prodSumDistrib _ _ _).trans
    (p.partition.sumCongr ((Equiv.prodAssoc _ _ _).symm.trans
      (p.partition.prodCongr (.refl _))))

noncomputable def distribute (x : p.Ports → Bool) (j : p.layer.Ports) : Bool :=
  let z := p.layout.symm j
  batches p.idOf p.q p.t (p.block x z.1) z.2

end Plan
end OAI.LinearAlgebra.MatrixExponent.Install
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install.Plan

variable (p : Plan) (x : p.Ports → Bool)

private noncomputable abbrev split (i : Idx p.g) := batches p.idOf p.q p.t (p.block x i)

private theorem flags (i : Idx p.g) (j : Idx p.t) :
    p.distribute x (.inl (p.partition (i, j))) = p.split x i (.inl j) := by
  change p.distribute x (p.layout (i, .inl j)) = _
  simp only [distribute, Equiv.symm_apply_apply]

private theorem values (i : Idx p.g) (j : Idx p.t) :
    payload (p.distribute x) (p.partition (i, j)) = payload (p.split x i) j := by
  funext k
  change p.distribute x (p.layout (i, .inr (j, k))) = _
  simp only [distribute, Equiv.symm_apply_apply]
  rfl

private theorem in_partition (i : Idx p.g) (j : Idx p.t) :
    p.partition (i, j) ∈ marked (p.distribute x) ↔ j ∈ marked (p.split x i) := by
  rw [mem_marked, flags, mem_marked]

private theorem count_distributed :
    (marked (p.distribute x)).card = ∑ i, (marked (p.split x i)).card := by
  simp only [marked, Finset.card_filter]
  rw [← p.partition.sum_comp, Fintype.sum_prod_type]
  simp only [flags]

private theorem idOf_flip (y : Fin p.layer.r → Bool) :
    p.idOf (flip p.layer.orientation y) = p.idOf y := by
  unfold idOf
  apply congrArg
  funext j
  simp [flip, p.disjoint j]

theorem distributed (p : Plan) (F : Type) [Field F] (x : p.Ports → Bool) (h : p.Valid x) :
    p.layer.Valid (p.distribute x) ∧ p.layer.close F (p.distribute x) = p.close F x := by
  have hd (i : Idx p.g) := divide _ _ p.idOf_flip p.enough (p.block x i) (h.1 i)
  have hc : (marked (p.distribute x)).card * 2 ^ p.q ≤
      (∑ i, (marked (p.block x i)).card) + 2 ^ p.g * 2 ^ p.q := by
    rw [count_distributed, Finset.sum_mul]
    calc
      _ ≤ ∑ i, ((marked (p.block x i)).card + 2 ^ p.q) :=
        Finset.sum_le_sum fun i _ => (hd i).1
      _ = _ := by simp [Finset.sum_add_distrib]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos p.q)
    rw [Nat.mul_right_comm]
    exact (Nat.mul_le_mul_right 131072 hc).trans h.2
  · intro k hk
    obtain ⟨⟨i, j⟩, rfl⟩ := p.partition.surjective k
    rw [values]
    obtain ⟨hb, hu⟩ := (hd i).2.1 j ((p.in_partition x i j).mp hk)
    refine ⟨(Nat.mul_le_mul_right _ hb).trans ?_, hu⟩
    calc
      2 * 2 ^ p.q * 131072 = 2 ^ (p.q + 18) := by rw [pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) p.fits
  · have iffClosed : (∀ k ∈ marked (p.distribute x),
        Closed p.layer.orientation (payload (p.distribute x) k)) ↔
        ∀ i, Closed p.layer.orientation (p.block x i) := by
      constructor
      · intro H i
        apply (hd i).2.2.mp
        intro j hj
        have hm := H _ ((p.in_partition x i j).mpr hj)
        rw [values] at hm
        exact hm
      · intro H k hk
        obtain ⟨⟨i, j⟩, rfl⟩ := p.partition.surjective k
        rw [values]
        exact (hd i).2.2.mpr (H i) j ((p.in_partition x i j).mp hk)
    classical
    rw [Layer.close, Finset.prod_boole, close]
    congr 1
    exact propext iffClosed

end OAI.LinearAlgebra.MatrixExponent.Install.Plan
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Routing.Algorithm
open Coloring

inductive Code (w : ℕ) : Type → Type → Type 1
  | id {A} : Code w A A
  | fst {A D} : Code w (A × D) A
  | snd {A D} : Code w (A × D) D
  | comp {A D E} : Code w A D → Code w D E → Code w A E
  | pair {A D E} : Code w A D → Code w A E → Code w A (D × E)
  | select {A} : Code w (Bool × A × A) A
  | tab {A D} {h} : h ≤ w → (B h → Code w A D) → Code w A (B h → D)
  | atPosition {A} {h} : h ≤ w → B h → Code w (B h → A) A
  | read {A} {h} : h ≤ w → Code w ((B h → A) × B h) A
  | bit {A} : Bool → Code w A Bool
  | lit {A} {h} : h ≤ w → B h → Code w A (B h)
  | gate : Bool → Bool → Bool → Bool → Code w (Bool × Bool) Bool
  | lt {h} : h ≤ w → Code w (B h × B h) Bool
  | eq {h} : h ≤ w → Code w (B h × B h) Bool
  | add {h} : h ≤ w → Code w (B h × B h) (B h)
  | resize {h k} : h ≤ w → k ≤ w → Code w (B h) (B k)
  | odd {h} : h ≤ w → Code w (B h) Bool
  | halve {h} : h ≤ w → Code w (B h) (B h)

namespace Code
variable {w h : ℕ} {A D : Type}

def tabulate (hh : h ≤ w) (f : B h → Code w A D) : Code w A (B h → D) :=
  let a := Vector.ofFn f
  tab hh (fun i => a[i.val])

def eval : {A D : Type} → Code w A D → A → D
  | _, _, .id, x => x
  | _, _, .fst, x => x.1
  | _, _, .snd, x => x.2
  | _, _, .comp f g, x => g.eval (f.eval x)
  | _, _, .pair f g, x => (f.eval x, g.eval x)
  | _, _, .select, x => if x.1 then x.2.1 else x.2.2
  | _, _, .tab _ f, x =>
    let a := Vector.ofFn (fun i => (f i).eval x)
    fun i => a[i.val]
  | _, _, .atPosition _ i, x => x i
  | _, _, .read _, x => x.1 x.2
  | _, _, .bit b, _ => b
  | _, _, .lit _ i, _ => i
  | _, _, .gate a b c d, x => if x.1 then (if x.2 then d else c) else (if x.2 then b else a)
  | _, _, .lt _, x => decide (x.1 < x.2)
  | _, _, .eq _, x => decide (x.1 = x.2)
  | _, _, .add _, x => x.1 + x.2
  | _, _, .resize _ _, x => Fin.ofNat _ x.val
  | _, _, .odd _, x => decide (x.val % 2 = 1)
  | _, _, .halve _, x => ⟨x.val / 2, (Nat.div_le_self ..).trans_lt x.isLt⟩

def charge (header slot : ℕ) : {A D : Type} → Code w A D → ℕ
  | _, _, .comp f g => header + charge header slot f + charge header slot g
  | _, _, .pair f g => header + charge header slot f + charge header slot g
  | _, _, .tab _ f => header + ∑ i, (slot + charge header slot (f i))
  | _, _, _ => header

def advice (c : Code w A D) := charge 8 1 c

def scratch (c : Code w A D) := charge 8 1 c

def time (c : Code w A D) := charge 16 4 c

end Code
end OAI.LinearAlgebra.MatrixExponent.Routing.Algorithm
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transport
open Coloring
open scoped Classical
variable {F : Type} {h p w n : ℕ}

structure PaddedSystem (F : Type) (h p w n : ℕ) where
  selector : Format
  config : Format
  dispatch : ((Perm h).pair selector).obj → (Controls h p config).obj
  group : Port h p → ℕ
  kernel : config.obj → (Fin w → Bool) → (Fin w → Bool) → Channels p n → F

abbrev PaddedPins (A : Format) (p w n : ℕ) :=
  A.pins ⊕ Fin w ⊕ Fin w ⊕ (B p × Fin n)

namespace PaddedSystem
variable (S : PaddedSystem F h p w n)

def localWeight (x : PaddedPins S.config p w n → Bool) : F :=
  S.kernel (S.config.code.symm (x ∘ Sum.inl)) (fun i => x (.inr (.inl i)))
    (fun i => x (.inr (.inr (.inl i)))) (fun i => x (.inr (.inr (.inr i))))

variable [Field F]

def value (v : (Controls h p S.config).obj) (x y : Site h → Fin w → Bool)
    (c : Site h → Channels p n) : F :=
  ∏ i, S.kernel (v i).1 (x i) (y i) (c i)

def Correct (C : ℕ) : Prop :=
  ∀ (σ : Equiv.Perm (B h)) (x y : Site h → Fin w → Bool),
    (∀ t c, let v := S.dispatch (σ, t)
      S.value v x y c ≠ 0 → Valid S.group (commands v) ∧
        (Enabled (commands v)).card * n ≤ C * 2 ^ h * w) ∧
    (if ∀ i, x i = y (Routing.inflate h σ i) then (1 : F) else 0) =
      ∑ t : S.selector.pins → Bool, ∑ c : Site h → Channels p n,
        let v := S.dispatch (σ, S.selector.code.symm t)
        S.value v x y c * (if Joins (commands v) c then 1 else 0)

end PaddedSystem

end OAI.LinearAlgebra.MatrixExponent.Transport
end
end

section

namespace OAI.LinearAlgebra.TensorSpectrum

def rankExponentSet (R : ℕ → ℕ) : Set ℝ :=
  {q | ∃ d : ℕ, 2 ≤ d ∧ q = Real.log (R d : ℝ) / Real.log (d : ℝ)}

noncomputable def rankExponent (R : ℕ → ℕ) : ℝ := sInf (rankExponentSet R)

theorem rankExponentSet_nonempty (R : ℕ → ℕ) : (rankExponentSet R).Nonempty :=
  ⟨_, 2, le_rfl, rfl⟩

theorem two_le_logRank {R : ℕ → ℕ} (hR : ∀ d, d ^ 2 ≤ R d)
    {d : ℕ} (hd : 2 ≤ d) :
    (2 : ℝ) ≤ Real.log (R d : ℝ) / Real.log (d : ℝ) := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := lt_trans zero_lt_one hd1
  have hbound : (d : ℝ) ^ 2 ≤ R d := by exact_mod_cast hR d
  have hlog := Real.log_le_log (pow_pos hd0 2) hbound
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos hd1)).mpr (by simpa using hlog)

theorem rankExponentSet_bddBelow {R : ℕ → ℕ} (hR : ∀ d, d ^ 2 ≤ R d) :
    BddBelow (rankExponentSet R) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  exact two_le_logRank hR hd

theorem two_le_rankExponent {R : ℕ → ℕ} (hR : ∀ d, d ^ 2 ≤ R d) :
    2 ≤ rankExponent R := by
  apply le_csInf (rankExponentSet_nonempty R)
  rintro _ ⟨d, hd, rfl⟩
  exact two_le_logRank hR hd

theorem rankExponent_le_logRank {R : ℕ → ℕ} (hR : ∀ d, d ^ 2 ≤ R d)
    {d : ℕ} (hd : 2 ≤ d) :
    rankExponent R ≤ Real.log (R d : ℝ) / Real.log (d : ℝ) :=
  csInf_le (rankExponentSet_bddBelow hR) ⟨d, hd, rfl⟩

theorem rankExponent_le_three {R : ℕ → ℕ} (hR : ∀ d, d ^ 2 ≤ R d)
    (hupper : ∀ d, R d ≤ d ^ 3) : rankExponent R ≤ 3 := by
  have hlow : (0 : ℝ) < R 2 := by
    have h := hR 2
    exact_mod_cast (show 0 < R 2 by omega)
  have hbound : (R 2 : ℝ) ≤ (2 : ℝ) ^ 3 := by exact_mod_cast hupper 2
  have hlog := Real.log_le_log hlow hbound
  rw [Real.log_pow] at hlog
  have hquot : Real.log (R 2 : ℝ) / Real.log 2 ≤ (3 : ℝ) :=
    (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
      (by simpa using hlog)
  exact (rankExponent_le_logRank hR (d := 2) le_rfl).trans hquot

theorem rpow_rankExponent_le_rank {R : ℕ → ℕ} (hR : ∀ d, d ^ 2 ≤ R d)
    {d : ℕ} (hd : 2 ≤ d) :
    (d : ℝ) ^ rankExponent R ≤ R d := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := lt_trans zero_lt_one hd1
  have hbound : (d : ℝ) ^ 2 ≤ R d := by exact_mod_cast hR d
  have hRpos : (0 : ℝ) < R d := (pow_pos hd0 2).trans_le hbound
  apply (Real.rpow_le_iff_le_log hd0 hRpos).mpr
  exact (le_div_iff₀ (Real.log_pos hd1)).mp (rankExponent_le_logRank hR hd)

theorem exists_rank_lt_rpow {R : ℕ → ℕ} (_hR : ∀ d, d ^ 2 ≤ R d)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : ℕ, 2 ≤ u ∧ (R u : ℝ) < (u : ℝ) ^ (rankExponent R + δ) := by
  obtain ⟨q, hq, hlt⟩ := exists_lt_of_csInf_lt (rankExponentSet_nonempty R)
    (show sInf (rankExponentSet R) < rankExponent R + δ by
      change rankExponent R < rankExponent R + δ
      linarith)
  obtain ⟨u, hu, rfl⟩ := hq
  have hu1 : (1 : ℝ) < u := by exact_mod_cast (show 1 < u by omega)
  have hu0 : (0 : ℝ) < u := lt_trans zero_lt_one hu1
  refine ⟨u, hu, Real.lt_rpow_of_log_lt hu0 ?_⟩
  exact (div_lt_iff₀ (Real.log_pos hu1)).mp hlt

end OAI.LinearAlgebra.TensorSpectrum
end
