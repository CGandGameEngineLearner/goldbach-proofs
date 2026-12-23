import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book027
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices

open Spectral

structure Atlas (K : Type) (X : Type*) [Field K] [PseudoMetricSpace X] where
  price {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (v : S → X) : Tensor K S → ℝ
  valid {S : Type} [Fintype S] [DecidableEq S] [Nontrivial S] (v : S → X) :
    ∃ D, price v ∈ Tensor.ordinary K S D
  wire {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (v : S → X) (i j : S) :
    price v (Tensor.wire K i j 2) = dist (v i) (v j)
  place {S T : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype T] [DecidableEq T] [Nonempty T] (v : T → X) (f : S → T) :
    price (v ∘ f) = price v ∘ Tensor.place f

namespace Atlas
variable {K S T : Type} [Field K] [Fintype S] [DecidableEq S]

theorem sum_nontrivial (S T : Type) [Nonempty S] [Nonempty T] : Nontrivial (S ⊕ T) :=
  ⟨.inl (Classical.arbitrary S), .inr (Classical.arbitrary T), by simp⟩

section Pseudo
variable {X : Type*} [PseudoMetricSpace X] (A : Atlas K X)

theorem bounded [Nontrivial S] (x : S → X) {E : ℝ}
    (he : ∀ i j, dist (x i) (x j) ≤ E) :
    A.price x ∈ Tensor.ordinary K S (E * Fintype.card S) := by
  obtain ⟨D, hD⟩ := A.valid x
  have h := Tensor.ordinary_restrict hD id (fun i j => (A.wire x i j).le.trans (he i j))
  simpa only [Function.comp_def, Tensor.place_id] using h

theorem congr [Nonempty S] (x y : S → X) (h : ∀ i, dist (x i) (y i) = 0) :
    A.price x = A.price y := by
  let _ := sum_nontrivial S S
  let z := Sum.elim x y
  obtain ⟨D, d, hd, f, hf, he⟩ := A.valid z
  change A.price (z ∘ Sum.inl) = A.price (z ∘ Sum.inr)
  rw [A.place, A.place, he]
  funext B
  change Tensor.values d f (Tensor.place Sum.inl B) = Tensor.values d f (Tensor.place Sum.inr B)
  by_cases hz : d = 0
  · simp [Tensor.values, hz]
  have hh (i : S) : Tensor.dist f (.inl i) (.inr i) = 0 := by
    have e := (A.wire z (.inl i) (.inr i)).trans (h i)
    rw [he] at e
    exact (mul_eq_zero.mp e).resolve_left hz
  rw [Tensor.values, Tensor.values, Tensor.price_place_eq f hf Sum.inl Sum.inr hh]

def pullback {Y : Type*} [PseudoMetricSpace Y] (f : Y → X)
    (h : ∀ a b, dist (f a) (f b) = dist a b) : Atlas K Y where
  price v := A.price (f ∘ v)
  valid v := A.valid (f ∘ v)
  wire v i j := (A.wire (f ∘ v) i j).trans (h _ _)
  place v g := A.place (f ∘ v) g

end Pseudo

variable {X : Type*} [MetricSpace X] (A : Atlas K X) [Nonempty S]

theorem realized (x : S → X) {D : ℝ} (hd : ∀ i j, dist (x i) (x j) ≤ D) :
    Routing.Realized x (A.price x) D := by
  refine ⟨hd, fun U _ _ _ y hy => ?_⟩
  let _ := sum_nontrivial S U
  let z := Sum.elim x y
  refine ⟨A.price z, A.bounded z hy, fun B => ?_, A.wire z⟩
  rw [← Tensor.place_inl]
  exact congrFun (A.place z Sum.inl).symm B

include A in
theorem space : Routing.SpectralSpace K X :=
  fun _ _ _ _ x => ⟨A.price x, A.wire x, fun _ _ h => A.realized x h⟩

theorem represents (x : S → X) : Routing.Represents K (A.price x) x := by
  refine ⟨A.wire x, fun _ _ _ _ z _ _ h => ?_⟩
  rw [← A.place]
  exact A.realized _ h

end Atlas
end OAI.LinearAlgebra.MatrixExponent.Prices
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Atlas

open Spectral Filter Topology
variable {K : Type} {X I : Type*} [Field K] [PseudoMetricSpace X]

theorem of_limit (l : Ultrafilter I)
    (P : ∀ {S : Type} [Fintype S] [DecidableEq S] [Nonempty S], (S → X) → I → Tensor K S → ℝ)
    (hv : ∀ {S : Type} [Fintype S] [DecidableEq S] [Nontrivial S] (x : S → X),
      ∃ D, ∀ᶠ i in (l : Filter I), P x i ∈ Tensor.ordinary K S D)
    (hw : ∀ {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (x : S → X) (a b : S),
      Tendsto (fun i => P x i (Tensor.wire K a b 2)) (l : Filter I) (𝓝 (dist (x a) (x b))))
    (hc : ∀ {S T : Type} [Fintype S] [DecidableEq S] [Nonempty S]
      [Fintype T] [DecidableEq T] [Nonempty T] (x : T → X) (y : S → T) (i : I),
      P (x ∘ y) i = P x i ∘ Tensor.place y) :
    ∃ A : Atlas K X, ∀ {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (x : S → X),
      Tendsto (P x) (l : Filter I) (𝓝 (A.price x)) := by
  have lim {S : Type} [Fintype S] [DecidableEq S] [Nontrivial S] (x : S → X) :
      ∃ D, ∃ Q ∈ Tensor.ordinary K S D, Tendsto (P x) (l : Filter I) (𝓝 Q) := by
    obtain ⟨D, hD⟩ := hv x
    exact ⟨D, (Tensor.compact_ordinary _).ultrafilter_le_nhds' (l.map (P x)) (Filter.mem_map.mpr hD)⟩
  have existsQ {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (x : S → X) :
      ∃ Q, Tendsto (P x) (l : Filter I) (𝓝 Q) := by
    let _ := sum_nontrivial S S
    let z := Sum.elim x x
    obtain ⟨_, Q, _, hQ⟩ := lim z
    refine ⟨Q ∘ Tensor.place Sum.inl, tendsto_pi_nhds.mpr fun B => ?_⟩
    exact (tendsto_pi_nhds.mp hQ (Tensor.place Sum.inl B)).congr'
      (Eventually.of_forall fun i => congrFun (hc z Sum.inl i).symm B)
  let A : Atlas K X :=
    { price := fun x => (existsQ x).choose
      valid := fun x => by
        obtain ⟨D, Q, hQ, h⟩ := lim x
        exact ⟨D, tendsto_nhds_unique h (existsQ x).choose_spec ▸ hQ⟩
      wire := fun x a b => tendsto_nhds_unique
        (tendsto_pi_nhds.mp (existsQ x).choose_spec _) (hw x a b)
      place := fun x y => by
        funext B
        apply tendsto_nhds_unique (tendsto_pi_nhds.mp (existsQ (x ∘ y)).choose_spec B)
        exact (tendsto_pi_nhds.mp (existsQ x).choose_spec (Tensor.place y B)).congr'
          (Eventually.of_forall fun i => congrFun (hc x y i).symm B) }
  exact ⟨A, fun x => (existsQ x).choose_spec⟩

end OAI.LinearAlgebra.MatrixExponent.Prices.Atlas
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Atlas
open Spectral Filter Topology
variable {K : Type} [Field K] {X I : Type*} [PseudoMetricSpace X]

theorem scaled_limit (l : Ultrafilter I) (Y : I → Type*) [∀ i, PseudoMetricSpace (Y i)]
    (A : ∀ i, Atlas K (Y i)) (w : ∀ i, X → Y i) (s : I → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hdist : ∀ a b, Tendsto (fun i => s i * dist (w i a) (w i b)) (l : Filter I)
      (𝓝 (dist a b))) :
    ∃ B : Atlas K X, ∀ {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
      (x : S → X) (U : Tensor K S),
      Tendsto (fun i => s i * (A i).price (fun s => w i (x s)) U)
        (l : Filter I) (𝓝 (B.price x U)) := by
  let P {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (x : S → X) (i : I)
      (U : Tensor K S) := s i * (A i).price (fun s => w i (x s)) U
  obtain ⟨B, hB⟩ := Atlas.of_limit l P (by
    intro S _ _ _ x
    obtain ⟨m, hm⟩ := (Set.finite_range (fun u : S × S => dist (x u.1) (x u.2))).bddAbove
    have h : ∀ᶠ i in (l : Filter I), ∀ a b, s i * dist (w i (x a)) (w i (x b)) ≤ m + 1 := by
      refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
      exact (hdist _ _).eventually_le_const ((hm ⟨(a, b), rfl⟩).trans_lt (lt_add_one _))
    refine ⟨(m + 1) * Fintype.card S, h.mono fun i hi => ?_⟩
    obtain ⟨_, d, hd, f, hf, he⟩ := (A i).valid (fun s => w i (x s))
    have hv : P x i ∈ Tensor.ordinary K S (s i * d) :=
      ⟨_, ⟨mul_nonneg (hs i) hd.1, le_rfl⟩, f, hf, funext fun U => by
        simp only [P, he, Tensor.values, mul_assoc]⟩
    have hw (a b) : P x i (Tensor.wire K a b 2) ≤ m + 1 := by
      unfold P
      rw [(A i).wire]
      exact hi _ _
    simpa only [Function.comp_def, Tensor.place_id] using Tensor.ordinary_restrict hv id hw) (by
    intro S _ _ _ x a b
    simp only [P, Atlas.wire]
    exact hdist _ _) (by
    intro S T _ _ _ _ _ _ x y i
    funext U
    exact congrArg (s i * ·) (congrFun ((A i).place (fun s => w i (x s)) y) U))
  exact ⟨B, fun x U => tendsto_pi_nhds.mp (hB x) U⟩

end OAI.LinearAlgebra.MatrixExponent.Prices.Atlas
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices
open Spectral Filter Topology

structure Rescale (I : Type*) where
  Y : I → Type
  [metric : ∀ i, MetricSpace (Y i)]
  o : ∀ i, Y i
  d : I → ℝ
  hn : ∀ i, 0 ≤ d i
  l : Ultrafilter I

instance proofInstance055_1 : ProjectionType (@Rescale.metric) := @Rescale.metric

namespace Rescale
variable {I : Type*} (R : Rescale I)

def Site := {x : ∀ i, R.Y i // ∃ M : ℝ, ∀ᶠ i in (R.l : Filter I), R.d i * dist (x i) (R.o i) ≤ M}

private theorem lim (x y : R.Site) :
    ∃ v : ℝ, Tendsto (fun i => R.d i * dist (x.val i) (y.val i)) (R.l : Filter I) (𝓝 v) := by
  obtain ⟨a, ha⟩ := x.property
  obtain ⟨b, hb⟩ := y.property
  let f := fun i => R.d i * dist (x.val i) (y.val i)
  have h : ∀ᶠ i in (R.l : Filter I), f i ∈ Set.Icc 0 (a + b) := by
    filter_upwards [ha, hb] with i hx hy
    refine ⟨mul_nonneg (R.hn i) dist_nonneg, ?_⟩
    exact (mul_le_mul_of_nonneg_left (dist_triangle_right _ _ (R.o i)) (R.hn i)).trans
      ((mul_add _ _ _).trans_le (add_le_add hx hy))
  obtain ⟨v, _, hv⟩ := isCompact_Icc.ultrafilter_le_nhds' (R.l.map f) (Filter.mem_map.mpr h)
  exact ⟨v, hv⟩

instance : PseudoMetricSpace R.Site where
  dist x y := (R.lim x y).choose
  dist_self x := tendsto_nhds_unique (R.lim x x).choose_spec (by simp)
  dist_comm x y := tendsto_nhds_unique (R.lim x y).choose_spec
    ((R.lim y x).choose_spec.congr' (Eventually.of_forall (fun i => by rw [dist_comm])))
  dist_triangle x y z := le_of_tendsto_of_tendsto' (R.lim x z).choose_spec
    ((R.lim x y).choose_spec.add (R.lim y z).choose_spec)
    (fun i => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (R.hn i))

theorem distance (x y : R.Site) :
    Tendsto (fun i => R.d i * dist (x.val i) (y.val i)) (R.l : Filter I) (𝓝 (dist x y)) :=
  (R.lim x y).choose_spec

variable (C : ∀ i, Routing.Comparison (R.Y i))

def seg (t : Routing.Fraction) (x y : R.Site) : R.Site := by
  refine ⟨fun i => (C i).seg t (x.val i) (y.val i), ?_⟩
  obtain ⟨a, ha⟩ := x.property
  refine ⟨(dist x y + 1) + a, ?_⟩
  filter_upwards [ha, (R.distance x y).eventually_lt_const
    (lt_add_one (dist x y))] with i hx hxy
  let m := (C i).seg t (x.val i) (y.val i)
  have h : dist m (x.val i) ≤ dist (x.val i) (y.val i) := by
    rw [dist_comm, ((C i).along t _ _).start]
    exact mul_le_of_le_one_left dist_nonneg t.2.2
  calc
    R.d i * dist m (R.o i) ≤ R.d i * (dist m (x.val i) + dist (x.val i) (R.o i)) :=
      mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (R.hn i)
    _ ≤ _ := by rw [mul_add]; exact add_le_add ((mul_le_mul_of_nonneg_left h (R.hn i)).trans hxy.le) hx

theorem along (t : Routing.Fraction) (x y : R.Site) : Routing.Along t x y (R.seg C t x y) := by
  intro z
  apply le_of_tendsto_of_tendsto' ((R.distance _ _).pow 2)
    ((((R.distance x z).pow 2).const_mul _ |>.add (((R.distance y z).pow 2).const_mul _)).sub
      (((R.distance x y).pow 2).const_mul _))
  intro i
  change (R.d i * dist ((C i).seg t _ _) _) ^ 2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left ((C i).along t (x.val i) (y.val i) (z.val i))
    (sq_nonneg (R.d i))]

variable {K : Type} [Field K]

theorem atlas (A : ∀ i, Atlas K (R.Y i)) :
    ∃ B : Atlas K R.Site, ∀ {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
      (x : S → R.Site) (U : Tensor K S),
      Tendsto (fun i => R.d i * (A i).price (fun s => (x s).val i) U)
        (R.l : Filter I) (𝓝 (B.price x U)) := by
  exact Atlas.scaled_limit R.l R.Y A (fun i (x : R.Site) => x.val i) R.d R.hn R.distance

end Rescale
end OAI.LinearAlgebra.MatrixExponent.Prices
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Atlas
open Filter Topology
variable {K X Y : Type} [Field K] [PseudoMetricSpace X] [MetricSpace Y]

theorem dense (A : Atlas K X) (f : X → Y) (hf : Isometry f) (hd : DenseRange f) :
    ∃ B : Atlas K Y, ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (x : S → X),
      B.price (f ∘ x) = A.price x := by
  have appr (y : Y) : ∃ t : ℕ → X, Tendsto (fun n => f (t n)) atTop (𝓝 y) := by
    obtain ⟨x, hx, he⟩ := mem_closure_iff_seq_limit.mp (hd y)
    choose t ht using hx
    exact ⟨t, by simpa only [ht] using he⟩
  choose t ht using appr
  let e := Sum.elim f id
  let _ : PseudoMetricSpace (X ⊕ Y) := PseudoMetricSpace.induced e inferInstance
  let w (n : ℕ) := Sum.elim id (fun y => t y n)
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hw (x : X ⊕ Y) : Tendsto (fun n => f (w n x)) (l : Filter ℕ) (𝓝 (e x)) := by
    cases x with
    | inl x => exact tendsto_const_nhds
    | inr y => exact (ht y).mono_left (Ultrafilter.of_le _)
  obtain ⟨B, hB⟩ := scaled_limit l (fun _ => X) (fun _ => A) w (fun _ => 1)
    (fun _ => zero_le_one) (fun a b => by
      change Tendsto _ _ (𝓝 (dist (e a) (e b)))
      simpa only [one_mul, hf.dist_eq] using (hw a).dist (hw b))
  refine ⟨B.pullback Sum.inr (fun _ _ => rfl), fun _ _ _ _ x => ?_⟩
  change B.price (Sum.inr ∘ f ∘ x) = _
  rw [B.congr (Sum.inr ∘ f ∘ x) (Sum.inl ∘ x) fun i => dist_self (f (x i))]
  funext T
  exact tendsto_nhds_unique (hB (Sum.inl ∘ x) T) (by simp [w])

end OAI.LinearAlgebra.MatrixExponent.Prices.Atlas
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Atlas
open Spectral

variable {K S U : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype U] [DecidableEq U] [Nonempty U] {X J : Type*} [PseudoMetricSpace X] [Fintype J]

def Submean (A : Atlas K X) (w : J → ℝ) (x : S → X) (y : J → S → X) : Prop :=
  ∀ B, A.price x B ≤ ∑ j, w j * A.price (y j) B

namespace Submean
variable {A : Atlas K X} {w : J → ℝ} {x : S → X} {y : J → S → X}

theorem reindex (h : A.Submean w x y) (e : U → S) :
    A.Submean w (x ∘ e) (fun j => y j ∘ e) := by
  intro B
  simp only [A.place, Function.comp_apply]
  exact h (Tensor.place e B)

theorem wire (h : A.Submean w x y) (a b : S) :
    dist (x a) (x b) ≤ ∑ j, w j * dist (y j a) (y j b) := by
  simpa only [A.wire] using h (Tensor.wire K a b 2)

theorem extend (h : A.Submean w x y) (hw : ∀ j, 0 ≤ w j)
    (p : U → X) (q : J → U → X)
    (he : ∀ u, ∃ a b : S, ∃ t : ℝ,
      dist (x a) (p u) = t * dist (x a) (x b) ∧
      dist (p u) (x b) = (1 - t) * dist (x a) (x b) ∧
      (∑ j, w j * dist (y j a) (q j u)) ≤ dist (x a) (p u) ∧
      (∑ j, w j * dist (q j u) (y j b)) ≤ dist (p u) (x b)) :
    A.Submean w (Sum.elim x p) (fun j => Sum.elim (y j) (q j)) := by
  let _ := sum_nontrivial S U
  let z := Sum.elim x p
  let v j := Sum.elim (y j) (q j)
  obtain ⟨D, hP⟩ := A.valid z
  let Q (B : Tensor K (S ⊕ U)) := ∑ j, w j * A.price (v j) B
  have hc : Tensor.Cap Q := Tensor.Cap.weighted (fun j =>
    Tensor.cap_ordinary (A.valid (v j)).choose_spec) w hw
  have init (y : S → X) (p : U → X) (B : Tensor K S) :
      A.price (Sum.elim y p) (Tensor.pad U B) = A.price y B := by
    rw [← Tensor.place_inl]
    change (A.price (Sum.elim y p) ∘ Tensor.place Sum.inl) B = _
    rw [← A.place]
    rfl
  have hl (B : Tensor K S) : A.price z (Tensor.place Sum.inl B) ≤ Q (Tensor.pad U B) := by
    simp only [Q, v, z, Tensor.place_inl, init]
    exact h B
  have hh := Tensor.Cap.geodesic_le hP hc Sum.inl Sum.inr hl (fun u => by
    obtain ⟨a, b, t, h₁, h₂, h₃, h₄⟩ := he u
    refine ⟨a, b, t, ?_, ?_, ?_⟩
    · simpa only [Tensor.AtFraction, Tensor.gap, A.wire, z, Sum.elim_inl, Sum.elim_inr]
        using And.intro h₁ h₂
    · simpa only [Tensor.gap, Q, A.wire, z, v, Sum.elim_inl, Sum.elim_inr] using h₃
    · simpa only [Tensor.gap, Q, A.wire, z, v, Sum.elim_inl, Sum.elim_inr] using h₄)
  have id' : Sum.elim Sum.inl Sum.inr = (id : S ⊕ U → S ⊕ U) := by funext i; cases i <;> rfl
  intro B
  simpa only [id', Tensor.place_id] using hh B

end Submean
end OAI.LinearAlgebra.MatrixExponent.Prices.Atlas
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Atlas
open Spectral

variable {K : Type} [Field K] {X : Type*} [PseudoMetricSpace X] (A : Atlas K X)
    {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]

theorem chord {x y z : S → X} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h₁ : ∀ i, dist (x i) (z i) = t * dist (x i) (y i))
    (h₂ : ∀ i, dist (z i) (y i) = (1 - t) * dist (x i) (y i)) (T : Tensor K S) :
    A.price z T ≤ (1 - t) * A.price x T + t * A.price y T := by
  let w : Fin 2 → ℝ := ![1 - t, t]
  let v := Sum.elim x y
  let q : Fin 2 → S → X := ![x, y]
  have h : A.Submean w v (fun _ => v) := by
    intro T
    simp [Fin.sum_univ_two, w, sub_mul]
  have h' := h.extend (fun j => by fin_cases j <;> simp [w, ht, ht']) z q (fun i => by
    refine ⟨.inl i, .inr i, t, h₁ i, h₂ i, ?_, ?_⟩ <;> simp [Fin.sum_univ_two, w, q, v, h₁, h₂])
  have he := h'.reindex (Sum.inr : S → (S ⊕ S) ⊕ S) T
  simpa [Fin.sum_univ_two, w, q, Function.comp_def] using he

theorem move_cost (T : Raw K S) (x y : S → X) :
    |A.price x (Tensor.ofRaw T) - A.price y (Tensor.ofRaw T)| ≤
      ∑ i, dist (x i) (y i) * (Real.log (Fintype.card (T.leg i)) / Real.log 2) := by
  let _ := sum_nontrivial S S
  let z := Sum.elim x y
  obtain ⟨D, d, hd, f, hf, he⟩ := A.valid z
  change |A.price (z ∘ Sum.inl) _ - A.price (z ∘ Sum.inr) _| ≤ _
  rw [A.place, A.place, he]
  have hw (i : S) : d * Tensor.dist f (.inl i) (.inr i) = dist (x i) (y i) := by
    have h := A.wire z (.inl i) (.inr i)
    rw [he] at h
    exact h
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hT : Tensor.ofRaw T = 0
  · simp only [hT, Function.comp_apply, Tensor.place_zero, sub_self, abs_zero]
    positivity
  have h := Tensor.price_transport f hf T hT Sum.inl Sum.inr
  have h' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hd.1) hl.le
  simp only [Finset.mul_sum, ← mul_assoc, hw, Finset.sum_div, mul_div_assoc] at h'
  simp only [Function.comp_apply, Tensor.values, ← mul_sub, ← sub_div, abs_mul, abs_of_nonneg hd.1,
    abs_div, abs_of_pos hl]
  exact h'

theorem label_move (x y : S → X) : |A.price x 2 - A.price y 2| ≤ ∑ i, dist (x i) (y i) := by
  have h := A.move_cost (Raw.shared K Finset.univ 2) x y
  have hd (i : S) : Fintype.card ((Raw.shared K Finset.univ 2).leg i) = 2 := Fintype.card_fin _
  rw [show Tensor.ofRaw (Raw.shared K Finset.univ 2) = 2 from Tensor.shared_all K 2] at h
  simpa [hd, (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'] using h

theorem nonnegative (x : S → X) (T : Tensor K S) : 0 ≤ A.price x T := by
  let _ := sum_nontrivial S S
  let v := Sum.elim x x
  obtain ⟨D, d, hd, f, hf, he⟩ := A.valid v
  change 0 ≤ A.price (v ∘ Sum.inl) T
  rw [A.place, he]
  exact Tensor.values_nonneg hd.1 hf _

theorem collapsed (x : S → X) (h : ∀ i j, dist (x i) (x j) = 0) (T : Tensor K S) :
    A.price x T = 0 := by
  let _ := sum_nontrivial S S
  let v := Sum.elim x x
  have hv (i j : S ⊕ S) : dist (v i) (v j) ≤ 0 := by
    cases i <;> cases j <;> exact (h _ _).le
  obtain ⟨d, hd, f, _, he⟩ := A.bounded v hv
  change A.price (v ∘ Sum.inl) T = 0
  rw [A.place, he, show d = 0 by simpa using hd]
  simp [Tensor.values]

end OAI.LinearAlgebra.MatrixExponent.Prices.Atlas
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.TermModel
open Spectral Filter Topology

variable {K S Y : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
    [MetricSpace Y] {f : Tensor K S →+* ℝ}

theorem approximate (hf : Monotone f) (d : ℝ) (p : Term S → Y) (hd : DenseRange p)
    (he : ∀ (M : TermModel f) (a b), M.Valid a → M.Valid b →
      dist (p a) (p b) = d * Tensor.dist M.g (M.point a) (M.point b)) :
    ∃ (I : Type) (l : Ultrafilter I) (m : I → TermModel f)
      (z : (i : I) → S ⊕ Y → (m i).Site),
      (∀ i a, z i (.inl a) = (m i).point (.mark a)) ∧
      ∀ a b, Tendsto (fun i => d * Tensor.dist (m i).g (z i a) (z i b)) (l : Filter I)
        (𝓝 (dist (Sum.elim (p ∘ Term.mark) id a) (Sum.elim (p ∘ Term.mark) id b))) := by
  classical
  have dense (y : Y) : ∃ t : ℕ → Term S, Tendsto (fun n => p (t n)) atTop (𝓝 y) := by
    obtain ⟨x, hx, he⟩ := mem_closure_iff_seq_limit.mp (hd y)
    choose t ht using hx
    exact ⟨t, by simpa only [ht] using he⟩
  choose t ht using dense
  let I := ℕ × Finset Y
  let l := Ultrafilter.of (atTop : Filter I)
  have hl : (l : Filter I) ≤ atTop := Ultrafilter.of_le _
  have hn : Tendsto (fun i : I => i.1) (l : Filter I) atTop :=
    tendsto_atTop.mpr fun n => hl (eventually_atTop.mpr ⟨(n, ∅), fun _ hi => hi.1⟩)
  let A (i : I) := i.2.image (fun y => t y i.1)
  choose m hm using fun i => exists_model hf (A i)
  let w (i : I) := Sum.elim Term.mark (fun y => t y i.1)
  have valid (a : S ⊕ Y) : ∀ᶠ i in (l : Filter I), (m i).Valid (w i a) := by
    cases a with
    | inl s => exact Eventually.of_forall (fun i => trivial)
    | inr y =>
      apply hl
      refine eventually_atTop.mpr ⟨(0, {y}), fun i hi => ?_⟩
      exact hm i _ (Finset.mem_image.mpr ⟨y, hi.2 (Finset.mem_singleton_self _), rfl⟩)
  have lim (a : S ⊕ Y) : Tendsto (fun i => p (w i a)) (l : Filter I)
      (𝓝 (Sum.elim (p ∘ Term.mark) id a)) := by
    cases a with
    | inl s => exact tendsto_const_nhds
    | inr y => exact (ht y).comp hn
  refine ⟨I, l, m, fun i a => (m i).point (w i a), fun _ _ => rfl, fun a b => ?_⟩
  apply ((lim a).dist (lim b)).congr'
  filter_upwards [valid a, valid b] with i ha hb
  exact he (m i) _ _ ha hb

end OAI.LinearAlgebra.MatrixExponent.Routing.TermModel
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral Filter Topology

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]

variable (K S) in
omit [Nonempty S] in
theorem realize_zero :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompleteSpace Y) (x : S → Y),
      Comparison Y ∧ SpectralSpace K Y ∧ Represents K (0 : Tensor K S → ℝ) x := by
  have eq0 (a b : Unit) : dist a b = 0 := dist_eq_zero.mpr (Subsingleton.elim _ _)
  have H (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (y : T → Unit)
      (D : ℝ) (hD : 0 < D) : Realized y (0 : Tensor K T → ℝ) D := by
    refine ⟨fun i j => (eq0 _ _).le.trans hD.le, ?_⟩
    intro U _ _ _ z _
    let _ := Prices.Atlas.sum_nontrivial T U
    exact ⟨0, Tensor.zero_ordinary (by positivity), fun _ => rfl, fun _ _ => (eq0 _ _).symm⟩
  refine ⟨Unit, inferInstance, inferInstance, fun _ => (), ?_, ?_, ?_⟩
  · intro a b t _ _
    exact ⟨(), by simp, by simp⟩
  · intro T _ _ _ x
    exact ⟨0, fun _ _ => (eq0 _ _).symm, fun D hD _ => H T x D hD⟩
  · exact ⟨fun _ _ => (eq0 _ _).symm, fun T _ _ _ _ D hD _ => H T _ D hD⟩

theorem realize_atlas (hc : SpectralComparison K) {D : ℝ} {P : Tensor K S → ℝ}
    (hp : P ∈ Tensor.ordinary K S D) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompleteSpace Y) (x : S → Y),
      Comparison Y ∧ ∃ A : Prices.Atlas K Y, A.price x = P := by
  classical
  obtain ⟨d, ⟨hd, _⟩, f, hf, rfl⟩ := hp
  obtain ⟨Y, _, _, p, C, hp, he⟩ := TermModel.complete hc hf d hd
  obtain ⟨I, l, M, z, hz, hdist⟩ := TermModel.approximate hf d p hp he
  let x := p ∘ Term.mark
  let π := Sum.elim x id
  let _ : PseudoMetricSpace (S ⊕ Y) := PseudoMetricSpace.induced π inferInstance
  let Q {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] (a : T → S ⊕ Y) (i : I) :=
    Tensor.values d (M i).g ∘ Tensor.place (z i ∘ a)
  obtain ⟨A, hl⟩ := Prices.Atlas.of_limit l Q (by
    intro T _ _ _ a
    refine ⟨d * Fintype.card T, Eventually.of_forall fun i => ?_⟩
    have hm : Tensor.values d (M i).g ∈ Tensor.ordinary K (M i).Site d :=
      ⟨d, ⟨hd, le_rfl⟩, (M i).g, (M i).mono, rfl⟩
    refine Tensor.ordinary_restrict hm _ fun j k => ?_
    exact (mul_le_mul_of_nonneg_left (Tensor.dist_le_one _ (M i).mono _ _) hd).trans_eq (mul_one d)) (by
    intro T _ _ _ a j k
    simp only [Q, Function.comp_apply, Tensor.place_wire]
    exact hdist _ _) (by
    intro T U _ _ _ _ _ _ a b i
    funext B
    simp only [Q, Function.comp_apply, ← Tensor.place_comp, Function.comp_assoc])
  refine ⟨Y, inferInstance, inferInstance, x, C, A.pullback Sum.inr (fun _ _ => rfl), ?_⟩
  change A.price (Sum.inr ∘ x) = _
  have eq : A.price (Sum.inr ∘ x) = A.price Sum.inl :=
    A.congr _ _ fun i => dist_self (x i)
  rw [eq]
  apply tendsto_nhds_unique (hl Sum.inl)
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)
  funext B
  have e : z i ∘ Sum.inl = (M i).point ∘ Term.mark := funext (hz i)
  simp only [Q, Function.comp_apply, e, Tensor.values, (M i).initial]

theorem realize (hc : SpectralComparison K) {D : ℝ} {P : Tensor K S → ℝ}
    (hp : P ∈ Tensor.ordinary K S D) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompleteSpace Y) (x : S → Y),
      Comparison Y ∧ SpectralSpace K Y ∧ Represents K P x := by
  obtain ⟨Y, _, _, x, C, A, rfl⟩ := realize_atlas hc hp
  exact ⟨Y, inferInstance, inferInstance, x, C, A.space, A.represents x⟩

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Atlas

open Routing
open scoped Classical
variable {G K : Type} [Group G] [Field K] [PseudoMetricSpace G]

def Invariant (A : Atlas K G) : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (x : S → G) (g : G),
    A.price (fun i => g * x i) = A.price x

structure Model (A : Atlas K G) (s : Finset G) where
  Site : Type
  [metric : MetricSpace Site]
  cmp : Comparison Site
  B : Atlas K Site
  mark : G → Site
  prices : ∀ {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (x : S → G),
    (∀ i, x i ∈ s) → B.price (mark ∘ x) = A.price x

instance proofInstance055_2 : ProjectionType (@Model.metric) := @Model.metric

theorem exists_model (A : Atlas K G) (s : Finset G) : Nonempty (Model A s) := by
  let T := ↥s ⊕ Bool
  have : Nontrivial T := ⟨Sum.inr false, Sum.inr true, fun e => Bool.false_ne_true (Sum.inr.inj e)⟩
  let z : T → G := Sum.elim Subtype.val (fun _ => 1)
  let y (g : G) : T := if h : g ∈ s then .inl ⟨g, h⟩ else .inr false
  obtain ⟨_, h⟩ := A.valid z
  obtain ⟨Y, _, _, p, C, B, hB⟩ := realize_atlas (spectralComparison K) h
  refine ⟨{ Site := Y, cmp := C, B := B, mark := p ∘ y, prices := ?_ }⟩
  intro S _ _ _ x hx
  rw [Function.comp_assoc, B.place, hB, ← A.place]
  have he : z ∘ y ∘ x = x := by funext i; simp [y, z, hx i]
  rw [he]

namespace Model
variable {A : Atlas K G} {s t : Finset G} (M : Model A s)

def sq (a b : Term G) := dsq (a.eval M.cmp M.mark) (b.eval M.cmp M.mark)

omit [Group G] in
theorem marked {x y : G} (hx : x ∈ s) (hy : y ∈ s) :
    dist (M.mark x) (M.mark y) = dist x y := by
  have h := M.prices ![x, y] (by intro i; fin_cases i <;> assumption)
  simpa only [Atlas.wire, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    using congrFun h (Spectral.Tensor.wire K 0 1 2)

private theorem coord {Y Z S : Type} [MetricSpace Y] [MetricSpace Z]
    [Fintype S] [DecidableEq S] [Nonempty S] {x : S → Y} {y : S → Z} (C : Comparison Y)
    (D : Comparison Z) (P : Atlas K Y) (Q : Atlas K Z)
    (he : P.price x = Q.price y) (a b : Term S) :
    dsq (a.eval C x) (b.eval C x) = dsq (a.eval D y) (b.eval D y) := by
  obtain ⟨B, hB⟩ := (Set.finite_range (fun i : S × S => dist (x i.1) (x i.2))).bddAbove
  have hx i j := hB ⟨(i, j), rfl⟩
  have hy (i j : S) : dist (y i) (y j) ≤ B := by rw [← Q.wire y, ← he, P.wire]; exact hx i j
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_
  obtain ⟨_, δ, hδ, h⟩ := finite_terms_tests K {a, b} B hε
  exact h C D (P.realized _ hx) (Q.realized _ hy) (by simp [he, hδ.le]) a (by simp) b (by simp)

def names (a b : Term G) : Finset G := insert 1 (a.support ∪ b.support)

theorem invariant (N : Model A t) (H : A.Invariant) (g : G) (a b : Term G)
    (hs : names a b ⊆ s) (ht : ∀ i ∈ names a b, g * i ∈ t) :
    M.sq a b = N.sq (g • a) (g • b) := by
  let W := names a b
  let _ : Nonempty ↥W := ⟨⟨1, Finset.mem_insert_self _ _⟩⟩
  let lift (i : G) : W := if h : i ∈ W then ⟨i, h⟩ else Classical.arbitrary _
  let x (i : W) := i.val
  let y (i : W) := g * i.val
  have he : M.B.price (M.mark ∘ x) = N.B.price (N.mark ∘ y) := by
    rw [M.prices _ (fun i => hs i.property), N.prices _ (fun i => ht _ i.property)]
    exact (H _ x g).symm
  have ev (u : Term G) (h : u.support ⊆ W) :
      (u.map lift).eval M.cmp (M.mark ∘ x) = u.eval M.cmp M.mark ∧
      (u.map lift).eval N.cmp (N.mark ∘ y) = (g • u).eval N.cmp N.mark := by
    change _ ∧ _ = (u.map (g * ·)).eval _ _
    simp only [Term.eval_map]
    constructor <;> apply Term.eval_congr <;> intro i hi <;> simp [lift, x, y, h hi]
  obtain ⟨ha, ha'⟩ := ev a (fun _ hi => Finset.mem_insert_of_mem (Finset.mem_union_left _ hi))
  obtain ⟨hb, hb'⟩ := ev b (fun _ hi => Finset.mem_insert_of_mem (Finset.mem_union_right _ hi))
  have h := coord M.cmp N.cmp M.B N.B he (a.map lift) (b.map lift)
  rwa [ha, hb, ha', hb'] at h

end Model
end OAI.LinearAlgebra.MatrixExponent.Prices.Atlas
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Atlas

open Routing Filter Topology
open scoped Classical
variable {G F : Type} [Group G] [Field F] [PseudoMetricSpace G] {A : Atlas F G}

private theorem table (M : ∀ s, Model A s) (H : A.Invariant) :
    ∃ R : Term G → Term G → ℝ, Routing.Table R ∧ (∀ (g : G) a b, R (g • a) (g • b) = R a b) ∧
      ∀ a b, ∀ᶠ s : Finset G in atTop, R a b = (M s).sq a b := by
  let R (a b) := (M (Model.names a b)).sq a b
  have inv (g : G) (a b) : ∀ᶠ s : Finset G in atTop, R a b = (M s).sq (g • a) (g • b) := by
    filter_upwards [eventually_ge_atTop ((Model.names a b).image (g * ·))] with s hs
    exact Model.invariant _ _ H g a b le_rfl fun i hi => hs (Finset.mem_image_of_mem _ hi)
  have he (a b) : ∀ᶠ s : Finset G in atTop, R a b = (M s).sq a b := by simpa using inv 1 a b
  refine ⟨R, ⟨fun _ _ => sq_nonneg _, fun a => ?_, fun a b => ?_, fun a b c => ?_,
    fun t a b c => ?_⟩, fun g a b => ?_, he⟩
  · simp [R, Model.sq, dsq]
  · obtain ⟨s, hs, ht⟩ := ((he a b).and (he b a)).exists
    rw [hs, ht]
    simp only [Model.sq, dsq, dist_comm]
  · obtain ⟨s, h₁, h₂, h₃⟩ := ((he a c).and ((he a b).and (he b c))).exists
    simp only [h₁, h₂, h₃, Model.sq, dsq, Real.sqrt_sq dist_nonneg]
    exact dist_triangle _ _ _
  · obtain ⟨s, h₁, h₂, h₃, h₄⟩ :=
      ((he (.seg t a b) c).and ((he a c).and ((he b c).and (he a b)))).exists
    rw [h₁, h₂, h₃, h₄]
    exact (M s).cmp.along t _ _ _
  · obtain ⟨s, h₁, h₂⟩ := ((he (g • a) (g • b)).and (inv g a b)).exists
    exact h₁.trans h₂.symm

theorem action_hull (A : Atlas F G) (hd : ∀ i j : G, dist i j ≤ 1) (hinv : A.Invariant) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompleteSpace Y) (_ : MulAction G Y)
      (_ : IsIsometricSMul G Y) (C : Comparison Y) (B : Atlas F Y) (o : Y),
        DenseRange (Term.eval C (fun g : G => g • o)) ∧
        (∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (x : S → G),
          B.price (fun i => x i • o) = A.price x) ∧ ∀ x y : Y, dist x y ≤ 2 := by
  let M := fun s => Classical.choice (A.exists_model s)
  obtain ⟨R, hR, hg, he⟩ := table M hinv
  obtain ⟨Y, _, _, _, _, C, f, hf, hseg, hr, hact⟩ := hR.realize hg
  let _ : PseudoMetricSpace (Term G) := PseudoMetricSpace.induced f inferInstance
  let l := Ultrafilter.of (atTop : Filter (Finset G))
  have hl : (l : Filter (Finset G)) ≤ atTop := Ultrafilter.of_le _
  let u (s : Finset G) := Term.eval (M s).cmp (M s).mark
  obtain ⟨B, hB⟩ := scaled_limit l (fun s => (M s).Site) (fun s => (M s).B) u
    (fun _ => 1) (fun _ => zero_le_one) (fun a b => by
      apply tendsto_const_nhds.congr'
      filter_upwards [hl (he a b)] with s hs
      rw [one_mul]
      exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((hr a b).trans hs))
  obtain ⟨D, hD⟩ := B.dense f (Isometry.of_dist_eq fun _ _ => rfl) hf
  let o := f (.mark 1)
  have ho (i : G) : i • o = f (.mark i) := by
    rw [← hact]
    change f (.mark (i * 1)) = _
    rw [mul_one]
  have eval : Term.eval C (fun g : G => g • o) = f := by
    funext a
    induction a with
    | mark i => exact ho i
    | seg t a b ha hb => rw [Term.eval, ha, hb, hseg]
  have hp (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (x : S → G) :
      D.price (fun i => x i • o) = A.price x := by
    simp only [ho]
    change D.price (f ∘ Term.mark ∘ x) = _
    rw [hD]
    funext T
    refine tendsto_nhds_unique (hB (Term.mark ∘ x) T) ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [hl (eventually_ge_atTop (Finset.univ.image x))] with s hs
    rw [one_mul]
    exact congrFun ((M s).prices x (fun i => hs (Finset.mem_image_of_mem x (Finset.mem_univ i)))).symm T
  refine ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, C, D, o, eval.symm ▸ hf, hp, ?_⟩
  have near (a : Term G) : dist (f a) o ^ 2 ≤ 1 := by
    induction a with
    | mark g =>
      have h := congrFun (hp _ ![g, 1]) (Spectral.Tensor.wire F 0 1 2)
      simp only [Atlas.wire, Matrix.cons_val_zero, Matrix.cons_val_one, ho] at h
      have hg : dist (f (.mark g)) o ≤ 1 := h.le.trans (hd g 1)
      simpa using pow_le_pow_left₀ dist_nonneg hg 2
    | seg t a b ha hb =>
      rw [hseg]
      have ht := t.2.1
      have ht' := sub_nonneg.mpr t.2.2
      refine ((C.along t (f a) (f b) o).trans (sub_le_self _ (by positivity))).trans ?_
      linarith only [mul_le_mul_of_nonneg_left ha ht', mul_le_mul_of_nonneg_left hb ht]
  have radius (x : Y) : dist x o ≤ 1 := by
    refine hf.induction_on (p := fun y => dist y o ≤ 1) x (isClosed_le (by fun_prop) continuous_const) ?_
    exact fun a => (sq_le_sq₀ dist_nonneg zero_le_one).mp (by simpa using near a)
  exact fun x y => by linarith only [dist_triangle_right x y o, radius x, radius y]

end OAI.LinearAlgebra.MatrixExponent.Prices.Atlas
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Sphere Spectral Filter Finset
open scoped Topology

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]
  {Y : Type*} [MetricSpace Y] {x : A → Y} {P : Tensor F A → ℝ}

omit [DecidableEq A] in
private theorem unit_objective (z : A → F) (n : ℕ) (e : A → ℕ) :
    Budget.value (spherePrice P z) (fun _ => 1) n e = objective P z n e := by
  simp [Budget.value, objective]

theorem saturation_of_controlled (h : Controlled F Y) : Saturation F Y := by
  intro A _ _ _ x o ho z hz
  obtain ⟨P, hP, htest⟩ := h x o ho z hz
  let D := ∑ i, dist o (x i) ^ 2
  have hD : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  let R := 4 * (D + 1) / entropy ^ 2
  have hR : 0 < R := div_pos (by positivity) (sq_pos_of_pos entropy_pos)
  obtain ⟨C, hc⟩ := htest R hR
  have transport (e : A → ℕ) : spherePrice P z e ≤ ∑ i, dist o (x i) * (1 * width (e i)) := by
    simpa using hP.spherePrice_le z e o
  choose e he using Budget.maximizer transport le_rfl zero_lt_one (fun _ => le_rfl)
    z (hP.spherePrice_nonneg _ _) (fun _ ht => hP.spherePrice_zero ht)
  simp only [unit_objective] at he
  let w (n : ℕ) i := width (e n i) / n
  let B (n : ℕ) := objective P z n (e n)
  have hb (n : ℕ) (hn : 0 < n) (i : A) : w n i ≤ 2 * (D + 1) ∧ (e n i : ℝ) ≤ R * (n : ℝ) ^ 2 := by
    have hh := Budget.bounds transport le_rfl zero_lt_one (fun _ => le_rfl) n hn (e n)
      (by rw [unit_objective]; exact (he n hn).1) i
    simpa only [one_mul] using hh
  have hlim : (∀ i, Tendsto (fun n => w n i) atTop (𝓝 (dist o (x i)))) ∧
      Tendsto (fun n => B n / n) atTop (𝓝 (D / 2)) := by
    apply optimizer_limits (C := C) (by positivity : 0 ≤ 2 * (D + 1))
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact (he n hn).1
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact fun i => ⟨div_nonneg (width_nonneg _) (by positivity), (hb n hn i).1⟩
    · filter_upwards [eventually_gt_atTop 0, hc] with n hn htest
      obtain ⟨_, hne, hm⟩ := he n hn
      obtain ⟨δ, hδ, hδ', hδ''⟩ := htest (e n) hm (fun i => (hb n hn i).2) hne
      refine ⟨δ, hδ, hδ', fun i g hg => ?_⟩
      rw [mul_assoc, ← width]
      unfold w
      rw [div_mul_eq_mul_div]
      exact hδ'' i g hg
    · filter_upwards with n
      simpa only [unit_objective, one_mul] using Budget.squares transport n (e n)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      unfold w B
      have hi := Budget.increment (μ := fun _ => 1) (p := spherePrice P z) (e n) n hn
      simp only [unit_objective, one_mul] at hi
      rw [hi]
      gcongr
      exact (he (n + 1) (by omega)).2.2 _
  refine ⟨P, hP, e, hlim.1, ?_⟩
  have hs : Tendsto (fun n => ∑ i, (w n i) ^ 2) atTop (𝓝 D) :=
    tendsto_finsetSum _ (fun i _ => (hlim.1 i).pow 2)
  have ht := hlim.2.add (hs.div_const 2)
  rw [add_halves] at ht
  apply ht.congr'
  filter_upwards with n
  unfold w B
  have hi := Budget.normalize (μ := fun _ => 1) (p := spherePrice P z) n (e n)
  simp only [unit_objective, one_mul] at hi
  rw [hi, sub_add_cancel]

end OAI.LinearAlgebra.MatrixExponent.Routing
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion
open Routing Set
variable {X G : Type*} [MetricSpace X] [Group G] [MulAction G X]

def displacement (H : Subgroup G) (x : X) : ℝ := ⨆ g : H, dist x ((g : G) • x)

def fixed (H : Subgroup G) : Set X := {x | ∀ g ∈ H, g • x = x}

variable {H : Subgroup G} {x : X}

theorem displacement_le {r : ℝ} (h : ∀ g ∈ H, dist x (g • x) ≤ r) :
    displacement H x ≤ r := ciSup_le fun g => h g g.property

theorem le_displacement {M : ℝ} (h : ∀ g ∈ H, dist x (g • x) ≤ M) {g : G} (hg : g ∈ H) :
    dist x (g • x) ≤ displacement H x := by
  have hb : BddAbove (range fun g : H => dist x ((g : G) • x)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact h i i.property
  exact le_ciSup hb ⟨g, hg⟩

theorem displacement_eq {g : G} (hg : g ∈ H) (h : ∀ a ∈ H, dist x (a • x) ≤ dist x (g • x)) :
    displacement H x = dist x (g • x) :=
  le_antisymm (displacement_le h) (le_displacement h hg)

theorem displacement_fixed (h : x ∈ fixed H) : displacement H x = 0 := by
  unfold displacement
  have hz (g : H) : dist x ((g : G) • x) = 0 := by rw [h _ g.property, dist_self]
  simp only [hz, ciSup_const]

variable [CompleteSpace X] [IsIsometricSMul G X] (C : Comparison X)

private theorem nearby (C : Comparison X) {M : ℝ} (h : ∀ g ∈ H, dist x (g • x) ≤ M) :
    ∃ y ∈ fixed H, dist x y ≤ displacement H x := by
  have h₀ := dist_nonneg.trans (le_displacement h H.one_mem)
  obtain ⟨y, hy, hd⟩ := C.orbit H x (displacement H x ^ 2)
    (fun _ hg => pow_le_pow_left₀ dist_nonneg (le_displacement h hg) 2)
  exact ⟨y, hy, (sq_le_sq₀ dist_nonneg h₀).mp (by linarith [sq_nonneg (dist x y)])⟩

private theorem project (C : Comparison X) (H : Subgroup G)
    (x : X) (hn : (fixed H : Set X).Nonempty) :
    ∃ y ∈ fixed H, ∀ z ∈ fixed H, dist x y ^ 2 + dist y z ^ 2 ≤ dist x z ^ 2 := by
  have closed : IsClosed (fixed H : Set X) := by
    unfold fixed
    simp only [ofPred_forall]
    exact isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_eq
      (isometry_smul X g).continuous continuous_id
  let Y := ↥(fixed H : Set X)
  have : CompleteSpace Y := closed.completeSpace_coe
  let F (_ : Unit) (z : Y) := dist x z.val ^ 2
  obtain ⟨z, hz⟩ := hn
  obtain ⟨o, a, ha, ho⟩ := Routing.minimize F (fun _ => by unfold F; fun_prop)
    (fun _ _ => sq_nonneg _) ⟨dist x z ^ 2, ⟨z, hz⟩, fun _ => le_rfl⟩ (by
      intro p q t ht hu
      let u : Fraction := ⟨t, ht, hu⟩
      let m := C.seg u p.val q.val
      have hm := C.along u p.val q.val
      have stable : m ∈ fixed H := by
        intro g hg
        apply Along.unique _ hm
        intro v
        have hd (a b : X) : dist a (g⁻¹ • b) = dist (g • a) b := by
          rw [← dist_smul g, smul_inv_smul]
        simpa only [hd, p.property g hg, q.property g hg] using hm (g⁻¹ • v)
      refine ⟨⟨m, stable⟩, fun _ => ?_⟩
      change dist x m ^ 2 ≤ (1 - t) * dist x p.val ^ 2 + t * dist x q.val ^ 2 -
        t * (1 - t) * dist p.val q.val ^ 2
      simpa only [dist_comm _ x] using hm x)
  exact ⟨o.val, o.property, fun y hy =>
    (add_le_add_left (ha ()) _).trans (ho ⟨y, hy⟩ (dist x y ^ 2) fun _ => le_rfl)⟩

theorem motion_scale (C : Comparison X) (H : ℝ → Subgroup G)
    (hm : AntitoneOn H (Ioi 0)) {M : ℝ} (hM : ∀ x y : X, dist x y ≤ M)
    (hs : ∀ x : X, RationalSecants (fun r => displacement (H r) x))
    (o : X) (hmoved : ∃ a : ℝ, 0 < a ∧ o ∉ fixed (H a))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ b, 0 < b ∧ displacement (H b) o < ε) :
    ∃ (r : ℝ) (A : X) (k : ℝ), 0 < r ∧ 0 < k ∧ A ∈ fixed (H r) ∧
      (∀ φ : X → X, Isometry φ → φ o = o → MapsTo φ (fixed (H r)) (fixed (H r)) → φ A = A) ∧
      Kink (fun s => displacement (H s) A) r k := by
  have bound (x : X) (r : ℝ) : ∀ g ∈ H r, dist x (g • x) ≤ M := fun _ _ => hM _ _
  have ne (r : ℝ) : (fixed (H r) : Set X).Nonempty := by
    obtain ⟨x, hx, _⟩ := nearby C (bound o r)
    exact ⟨x, hx⟩
  choose A hA hproj using fun r => project C (H r) o (ne r)
  let f (r : ℝ) := dist o (A r)
  have hmin (r : ℝ) (y : X) (hy : y ∈ fixed (H r)) : f r ≤ dist o y :=
    (sq_le_sq₀ dist_nonneg dist_nonneg).mp
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (hproj r y hy))
  have sub {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : (fixed (H s) : Set X) ⊆ fixed (H t) :=
    fun _ hx g hg => hx g (hm hs (hs.trans_le hst) hst hg)
  have anti {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : f t ≤ f s :=
    hmin t (A s) (sub hs hst (hA s))
  obtain ⟨a, ha, hn⟩ := hmoved
  have hfa : 0 < f a := dist_pos.mpr (fun he => hn (he.symm ▸ hA a))
  obtain ⟨b, hb, hb'⟩ := hsmall _ hfa
  obtain ⟨z, hz, hz'⟩ := nearby C (bound o b)
  have hf := ((hmin b z hz).trans hz').trans_lt hb'
  have hab : a < b := lt_of_not_ge fun h => hf.not_ge (anti hb h)
  obtain ⟨r, hr, k, hk, he⟩ := first_displacement ha hab hf
    (fun t _ => hs (A t))
    (fun t _ x hx y hy hxy => displacement_le fun g hg =>
      le_displacement (bound _ x) (hm hx hy hxy hg))
    (fun t ht x htx => displacement_fixed (sub (ha.trans_le ht.1) htx (hA t)))
    (fun t _ => displacement_le (bound _ (a / 2))) (by
      intro s hs t _ hst
      obtain ⟨y, hy, he⟩ := nearby C (bound (A t) s)
      refine ⟨anti (ha.trans_le hs.1) hst, ?_⟩
      exact sub_le_iff_le_add'.mpr ((hmin s y hy).trans
        ((dist_triangle o (A t) y).trans (add_le_add le_rfl he))))
  refine ⟨r, A r, k, ha.trans hr.1, hk, hA r, ?_, he⟩
  intro φ hi hφ hm
  have hd := hproj r (φ (A r)) (hm (hA r))
  rw [show dist o (φ (A r)) = dist o (A r) by rw [← hφ, hi.dist_eq, hφ]] at hd
  exact (dist_eq_zero.mp (by nlinarith : dist (A r) (φ (A r)) = 0)).symm

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion

open Filter
open scoped Topology

variable {R : ℝ → ℝ} {r k : ℝ}

theorem Kink.slope (h : Kink R r k) {v z : ℕ → ℝ} {w : ℝ}
    (hv : ∀ n, 0 < v n) (hv0 : Tendsto v atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 w)) :
    Tendsto (fun n => R (r + v n * z n) / v n) atTop (𝓝 (k * max (-w) 0)) := by
  have hu : Tendsto (fun n => k * max (-z n) 0) atTop (𝓝 (k * max (-w) 0)) :=
    (hz.neg.max tendsto_const_nhds).const_mul k
  have ht : Tendsto (fun n => v n * z n) atTop (𝓝 0) := by simpa using hv0.mul hz
  let M := |w| + 1
  have hM : 0 < M := by unfold M; positivity
  have he : Tendsto (fun n => R (r + v n * z n) / v n - k * max (-z n) 0) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, H⟩ := h (ε / M) (div_pos hε hM)
    filter_upwards [ht.abs.eventually_lt_const (by simpa using hδ),
      hz.abs.eventually_lt_const (show |w| < M by unfold M; linarith)] with n hn hn'
    have hd := H _ hn
    have e : max (-(v n * z n)) 0 = v n * max (-z n) 0 := by
      rw [mul_max_of_nonneg _ _ (hv n).le, mul_neg, mul_zero]
    have a : R (r + v n * z n) / v n - k * max (-z n) 0 =
        (R (r + v n * z n) - k * max (-(v n * z n)) 0) / v n := by
      rw [e, sub_div, mul_left_comm k, mul_div_cancel_left₀ _ (hv n).ne']
    rw [Real.dist_eq, sub_zero, a, abs_div, abs_of_pos (hv n), div_lt_iff₀ (hv n)]
    refine hd.trans_lt ?_
    rw [abs_mul, abs_of_pos (hv n), mul_comm (v n), ← mul_assoc]
    apply mul_lt_mul_of_pos_right _ (hv n)
    exact (mul_lt_mul_of_pos_left hn' (div_pos hε hM)).trans_eq (div_mul_cancel₀ _ hM.ne')
  simpa only [zero_add, sub_add_cancel] using he.add hu

theorem Kink.zoom (h : Kink R r k) (hk : 0 < k) :
    ∃ e t : ℕ → ℚ, (∀ n, 0 < e n) ∧ Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => (t n : ℝ)) atTop (𝓝 r) ∧ ∀ u : ℚ,
        Tendsto (fun n => (2 / (k * e n)) * R ↑(t n + e n * u)) atTop
          (𝓝 (2 * max (1 - (u : ℝ)) 0)) := by
  obtain ⟨e, _, he, he'⟩ := Real.exists_seq_rat_strictAnti_tendsto 0
  choose t hl hu using fun n => exists_rat_btwn (show r - e n < r - e n + (e n : ℝ) ^ 2
    from lt_add_of_pos_right _ (sq_pos_of_pos (he n)))
  let s (n : ℕ) := ((t n : ℝ) - (r - e n)) / e n
  have hs : Tendsto s atTop (𝓝 0) := by
    refine squeeze_zero (fun n => div_nonneg (sub_nonneg.mpr (hl n).le) (he n).le) ?_ he'
    intro n
    exact (div_le_iff₀ (he n)).mpr (by linarith [hu n])
  have heq (n : ℕ) : (t n : ℝ) = r + e n * (s n - 1) := by
    have h' : s n * e n = (t n : ℝ) - (r - e n) := div_mul_cancel₀ _ (he n).ne'
    linarith
  have ht : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 r) := by
    simp only [heq]
    simpa using (he'.mul (hs.sub_const 1)).const_add r
  refine ⟨e, t, fun n => by exact_mod_cast he n, he', ht, fun u => ?_⟩
  have H := (h.slope he he' ((hs.sub_const 1).add_const (u : ℝ))).const_mul (2 / k)
  have ea (n : ℕ) : 2 / (k * e n) * R ↑(t n + e n * u) =
      (2 / k) * (R (r + ↑(e n) * (s n - 1 + (u : ℝ))) / e n) := by
    rw [Rat.cast_add, Rat.cast_mul, heq, mul_add, add_assoc]
    ring
  have ek : (2 / k) * (k * max (-(0 - 1 + (u : ℝ))) 0) = 2 * max (1 - (u : ℝ)) 0 := by
    rw [show -(0 - 1 + (u : ℝ)) = 1 - (u : ℝ) by ring, ← mul_assoc, div_mul_cancel₀ _ hk.ne']
  simp only [ea]
  rwa [ek] at H

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion
open Filter
open scoped Topology

theorem zoom_leaf {R : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    {e t : ℕ → ℚ} {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (he : ∀ n, 0 < e n)
    (he0 : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0))
    (ht : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 r))
    (hlim : ∀ u : ℚ, Tendsto (fun n => f n * R ↑(t n + e n * u)) atTop
      (𝓝 (2 * max (1 - (u : ℝ)) 0)))
    (u : ℚ) (d : ℕ → ℝ)
    (hd : ∀ᶠ n in atTop, 0 ≤ d n ∧ d n ≤ R ↑(t n + e n * u) ∧
      ∀ s : ℚ, 0 < s → s < t n + e n * u →
        3 * R ↑(t n + e n * u) ≤ 2 * R ↑(t n + e n * u + s) + R ↑(t n + e n * u - s) + d n) :
    Tendsto (fun n => f n * d n) atTop (𝓝 (2 * max (1 - (u : ℝ)) 0)) := by
  have hu : ∀ᶠ n in atTop, f n * d n ≤ f n * R ↑(t n + e n * u) :=
    hd.mono fun n hn => mul_le_mul_of_nonneg_left hn.2.1 (hf n)
  rcases le_or_gt 1 u with hge | hlt
  · have h : (1 : ℝ) ≤ u := by exact_mod_cast hge
    have hl := hlim u
    rw [max_eq_right (sub_nonpos.mpr h), mul_zero] at hl ⊢
    exact squeeze_zero' (hd.mono fun n hn => mul_nonneg (hf n) hn.1) hu hl
  let v := 2 * u - 1
  let w (a : ℚ) (n : ℕ) := f n * R ↑(t n + e n * a)
  have hlow : Tendsto (fun n => 3 * w u n - 2 * w 1 n - w v n) atTop
      (𝓝 (2 * max (1 - (u : ℝ)) 0)) := by
    have h := (((hlim u).const_mul 3).sub ((hlim 1).const_mul 2)).sub (hlim v)
    have hv : (v : ℝ) = 2 * u - 1 := by simp [v]
    have hh : (u : ℝ) < 1 := by exact_mod_cast hlt
    convert h using 1
    rw [hv, Rat.cast_one, sub_self, max_self, max_eq_left (by linarith : 0 ≤ 1 - (u : ℝ)),
      max_eq_left (by linarith : 0 ≤ 1 - (2 * (u : ℝ) - 1))]
    congr 1
    ring
  have hrad : Tendsto (fun n => ((t n + e n * v : ℚ) : ℝ)) atTop (𝓝 r) := by
    simpa only [Rat.cast_add, Rat.cast_mul, zero_mul, add_zero] using ht.add (he0.mul_const (v : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow (hlim u) ?_ hu
  filter_upwards [hd, hrad.eventually_const_lt hr] with n hn hv
  let s := e n * (1 - u)
  have h₁ : t n + e n * u + s = t n + e n * 1 := by unfold s; ring
  have h₂ : t n + e n * u - s = t n + e n * v := by unfold s v; ring
  have hpos : 0 < t n + e n * v := by exact_mod_cast hv
  have h := hn.2.2 s (mul_pos (he n) (sub_pos.mpr hlt)) (sub_pos.mp (h₂.symm ▸ hpos))
  rw [h₁, h₂] at h
  unfold w
  linarith only [mul_le_mul_of_nonneg_left h (hf n)]

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0

open Filter
open scoped Topology

def disk (E : Type*) [Field E] : AddSubgroup (K0 E) where
  carrier := {z | 0 < val E z}
  zero_mem' := (by simp); add_mem' := (val E).map_lt_add
  neg_mem' {z} h := by simpa using h

abbrev G (E : Type*) [Field E] := Multiplicative (disk E)

variable {E : Type*} [Field E]

def idx (g : G E) : K0 E := (Multiplicative.toAdd g : disk E).val

def shift (z : K0 E) : G E := if h : 0 < val E z then Multiplicative.ofAdd ⟨z, h⟩ else 1

theorem idx_pos (g : G E) : 0 < val E (idx g) := (Multiplicative.toAdd g).property

@[simp] theorem idx_one : idx (1 : G E) = 0 := rfl
@[simp] theorem idx_mul (g h : G E) : idx (g * h) = idx g + idx h := rfl
@[simp] theorem idx_inv (g : G E) : idx g⁻¹ = -idx g := rfl

theorem idx_injective : Function.Injective (idx (E := E)) := by
  intro a b h
  exact Multiplicative.toAdd.injective (Subtype.ext h)

@[simp] theorem idx_shift {z : K0 E} (h : 0 < val E z) : idx (shift z) = z := by
  rw [shift, dite_eq_left h]
  rfl

@[simp] theorem shift_idx (g : G E) : shift (idx g) = g :=
  idx_injective (idx_shift (idx_pos g))

@[simp] theorem shift_zero : shift (0 : K0 E) = 1 := shift_idx 1

theorem shift_add {x y : K0 E} (hx : 0 < val E x) (hy : 0 < val E y) :
    shift (x + y) = shift x * shift y := by
  apply idx_injective
  simp [idx_shift ((val E).map_lt_add hx hy), hx, hy]

def level (E : Type*) [Field E] (r : ℝ) : Subgroup (G E) where
  carrier := {g | ∃ q : ℚ, r ≤ q ∧ ↑q ≤ val E (idx g)}
  one_mem' := by
    obtain ⟨q, hq⟩ := exists_rat_gt r
    exact ⟨q, hq.le, by simp⟩
  inv_mem' := by
    rintro g ⟨q, hq, hm⟩
    exact ⟨q, hq, by simpa using hm⟩
  mul_mem' := by
    rintro a b ⟨p, hp, ha⟩ ⟨q, hq, hb⟩
    refine ⟨min p q, by rw [Rat.cast_min]; exact le_min hp hq, ?_⟩
    exact (val E).map_le_add ((WithTop.coe_le_coe.mpr (min_le_left _ _)).trans ha)
      ((WithTop.coe_le_coe.mpr (min_le_right _ _)).trans hb)

theorem level_anti : Antitone (level E) := by
  rintro s t h g ⟨q, hq, hg⟩
  exact ⟨q, h.trans hq, hg⟩

theorem mem_level (q : ℚ) (g : G E) : g ∈ level E q ↔ ↑q ≤ val E (idx g) := by
  constructor
  · rintro ⟨r, hr, h⟩
    exact (WithTop.coe_le_coe.mpr (Rat.cast_le.mp hr)).trans h
  · exact fun h => ⟨q, le_rfl, h⟩

def zoom (e t₀ : ℚ) (he : 0 < e) (z : K0 E) : K0 E := t t₀ * dilate e he z

theorem val_zoom (e t₀ : ℚ) (he : 0 < e) {z : K0 E} {s : ℚ} (hz : val E z = ↑s) :
    val E (zoom e t₀ he z) = ↑(t₀ + e * s) := by
  simp [zoom, val_dilate, hz]

theorem zoom_pos {r : ℝ} (hr : 0 < r) {e t₀ : ℕ → ℚ} (he : ∀ n, 0 < e n)
    (he0 : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0))
    (ht : Tendsto (fun n => (t₀ n : ℝ)) atTop (𝓝 r)) (z : K0 E) :
    ∀ᶠ n in atTop, 0 < val E (zoom (e n) (t₀ n) (he n) z) := by
  by_cases h : z = 0
  · simp [zoom, h]
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp ((val E).ne_top_iff.mpr h)
  have H : Tendsto (fun n => ((t₀ n + e n * s : ℚ) : ℝ)) atTop (𝓝 r) := by
    simpa only [Rat.cast_add, Rat.cast_mul, zero_mul, add_zero] using ht.add (he0.mul_const (s : ℝ))
  filter_upwards [H.eventually_const_lt hr] with n hn
  rw [val_zoom _ _ _ hs.symm]
  exact_mod_cast hn

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0

variable {E X : Type*} [Field E] [MetricSpace X] [MulAction (G E) X]

def cost (A : X) (z : K0 E) : ℝ := dist A (shift z • A)
def profile (E : Type*) [Field E] [MulAction (G E) X] (A : X) (q : ℝ) : ℝ :=
  displacement (level E q) A

structure RadialStars (E X : Type*) [Field E] [MetricSpace X] [MulAction (G E) X] : Prop where
  secant : ∀ (A : X) (a b c : ℚ), 0 < a → a < b → b < c → ∀ w : K0 E, 0 ≤ val E w →
    ∃ u : K0 E, 0 ≤ val E u ∧
      ((c : ℝ) - a) * cost A (t b * w) ≤ ((c : ℝ) - b) * cost A (t a * u) + ((b : ℝ) - a) * cost A (t c * u)
  branch : ∀ (A : X) (q s : ℚ), 0 < s → s < q → ∀ w v : K0 E, 0 ≤ val E w → val E v = 0 →
    ∃ u : K0 E, 0 ≤ val E u ∧ 3 * cost A (t q * w) ≤ cost A (t (q + s) * u) +
      cost A (t q * (v + t s * u)) + cost A (t (q - s) * u)

theorem scaled_le (q : ℚ) {z : K0 E} (hz : 0 ≤ val E z) :
    ↑q ≤ val E (t q * z) := by
  rw [AddValuation.map_mul, val_t]
  exact le_add_of_nonneg_right hz

theorem scaled_pos {q : ℚ} (hq : 0 < q) {z : K0 E} (hz : 0 ≤ val E z) :
    0 < val E (t q * z) :=
  (WithTop.coe_pos.mpr hq).trans_le (scaled_le q hz)

theorem unscale (q : ℚ) (z : K0 E) : t q * (t (-q) * z) = z := by
  rw [← mul_assoc, ← t_add, add_neg_cancel, t_zero, one_mul]

theorem le_unscale {q : ℚ} {z : K0 E} (hz : ↑q ≤ val E z) :
    0 ≤ val E (t (-q) * z) := by
  rw [AddValuation.map_mul, val_t]
  have h := add_le_add_right hz ((-q : ℚ) : WithTop ℚ)
  rw [← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero] at h
  exact h

theorem profile_le {A : X} {q : ℚ} {L : ℝ}
    (h : ∀ u : K0 E, 0 ≤ val E u → cost A (t q * u) ≤ L) : profile E A q ≤ L := by
  apply displacement_le
  intro g hg
  have h' := h _ (le_unscale ((mem_level q g).mp hg))
  simpa only [unscale, cost, shift_idx] using h'

theorem cost_le {A : X} {q : ℚ} (hq : 0 < q) {z : K0 E} (hz : ↑q ≤ val E z)
    {M : ℝ} (hM : ∀ x y : X, dist x y ≤ M) : cost A z ≤ profile E A q := by
  apply le_displacement (fun _ _ => hM _ _)
  rw [mem_level, idx_shift ((WithTop.coe_pos.mpr hq).trans_le hz)]
  exact hz

theorem RadialStars.secants (h : RadialStars E X) {M : ℝ}
    (hM : ∀ x y : X, dist x y ≤ M) (A : X) : RationalSecants (profile E A) := by
  intro a b c ha hab hbc
  have h₁ : (a : ℝ) < b := Rat.cast_lt.mpr hab
  have h₂ : (b : ℝ) < c := Rat.cast_lt.mpr hbc
  rw [mul_comm, ← le_div_iff₀ (sub_pos.mpr (h₁.trans h₂))]
  apply profile_le
  intro w hw
  obtain ⟨u, hu, hs⟩ := h.secant A a b c ha hab hbc w hw
  rw [le_div_iff₀ (sub_pos.mpr (h₁.trans h₂)), mul_comm]
  exact hs.trans (add_le_add
    (mul_le_mul_of_nonneg_left (cost_le ha (scaled_le a hu) hM) (sub_nonneg.mpr h₂.le))
    (mul_le_mul_of_nonneg_left (cost_le (ha.trans (hab.trans hbc)) (scaled_le c hu) hM)
      (sub_nonneg.mpr h₁.le)))

variable [IsIsometricSMul (G E) X]

theorem cost_add (A : X) {a b : K0 E} (ha : 0 < val E a) (hb : 0 < val E b) :
    cost A (a + b) ≤ cost A a + cost A b := by
  unfold cost
  rw [shift_add ha hb, mul_smul]
  simpa only [dist_smul] using dist_triangle A (shift a • A) (shift a • shift b • A)

theorem RadialStars.star (h : RadialStars E X) {M : ℝ} (hM : ∀ x y : X, dist x y ≤ M)
    (A : X) {q s : ℚ} (hs : 0 < s) (hsq : s < q) {z : K0 E} (hz : val E z = ↑q) :
    3 * profile E A q ≤ 2 * profile E A ↑(q + s) + profile E A ↑(q - s) + cost A z := by
  have hq := hs.trans hsq
  let v := t (-q) * z
  have hv : val E v = 0 := by
    unfold v
    rw [AddValuation.map_mul, val_t, hz, ← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]
  rw [mul_comm 3, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
  apply profile_le
  intro w hw
  obtain ⟨u, hu, h'⟩ := h.branch A q s hs hsq w v hw hv
  have heq : t q * (v + t s * u) = z + t (q + s) * u := by
    rw [mul_add, t_add, mul_assoc, show t q * v = z from unscale q z]
  rw [heq] at h'
  have he := cost_add A (hz.symm ▸ WithTop.coe_pos.mpr hq) (scaled_pos (add_pos hq hs) hu)
  have hi := cost_le (A := A) (add_pos hq hs) (scaled_le (q + s) hu) hM
  have ho := cost_le (A := A) (sub_pos.mpr hsq) (scaled_le (q - s) hu) hM
  linarith only [h', he, hi, ho]

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0

variable {F : Type} [Field F] {E : Type*} [Field E]

structure Branches (E : Type*) [Field E] where
  pos : Four (K0 E)
  integral : ∀ i, 0 ≤ val E (pos i)
  separate : ∀ i j, i ≠ j → val E (pos i - pos j) = 0

instance [Infinite E] : Nonempty (Branches E) := by
  let e := Infinite.natEmbedding E
  refine ⟨fun i => C (e i.val), fun i => ?_, fun i j h => ?_⟩
  · by_cases h : e i.val = 0 <;> simp [h]
  · rw [← map_sub, val_C (sub_ne_zero.mpr (e.injective.ne (Fin.val_injective.ne h)))]

namespace Branches

variable (B : Branches E) (H : MotionTree F E)

def pts (z : K0 E) : Four (K0 E) := fun i => if i = 3 then z else B.pos i

def rate (z : K0 E) (l : Four ℚ) := H.rate (B.pts z) l

theorem rate_nonneg (z : K0 E) (l : Four ℚ) (hl : ∀ i, l i ≤ 1) :
    0 ≤ B.rate H z l := H.nonneg _ _ hl

theorem bound {z : K0 E} (h : 0 ≤ val E z) {l : ℚ} (hl : 0 ≤ l) (hl' : l ≤ 1) :
    B.rate H z (fun _ => l) ≤ 6 * (l : ℝ) := by
  have hi (i) : 0 ≤ val E (B.pts z i) := by unfold pts; split <;> first | exact h | exact B.integral _
  have hb (i j) : diskGap (B.pts z i) (B.pts z j) l l ≤ 2 * l := by
    have he := gap_bound hl hl zero_le_one
      ((le_min (hi i) (hi j)).trans ((val E).map_sub _ _))
    linarith
  refine (H.path _ _ (fun _ => hl') 0 1 2 3 (by decide)).trans ?_
  exact_mod_cast (show diskGap (B.pts z 0) (B.pts z 1) l l +
    diskGap (B.pts z 1) (B.pts z 2) l l + diskGap (B.pts z 2) (B.pts z 3) l l ≤ 6 * l by
    linarith only [hb 0 1, hb 1 2, hb 2 3])

def generic (l : ℚ) := sSup {r | ∃ z, 0 ≤ val E z ∧ B.rate H z (fun _ => l) = r}

theorem generic_le {l : ℚ} {D : ℝ} (h : ∀ z, 0 ≤ val E z → B.rate H z (fun _ => l) ≤ D) :
    B.generic H l ≤ D :=
  csSup_le ⟨_, 0, by simp, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩; exact h z hz)

theorem le_generic {l : ℚ} (hl : 0 ≤ l) (hl' : l ≤ 1) {z : K0 E} (hz : 0 ≤ val E z) :
    B.rate H z (fun _ => l) ≤ B.generic H l :=
  le_csSup ⟨_, by rintro _ ⟨z, hz, rfl⟩; exact B.bound H hz hl hl'⟩ ⟨z, hz, rfl⟩

def X (l : ℚ) := B.generic H l / (2 * (l : ℝ))

theorem generic_eq {l : ℚ} (hl : 0 < l) : B.generic H l = 2 * (l : ℝ) * B.X H l := by
  unfold X
  rw [mul_div_cancel₀ _ (by positivity)]

private theorem radial {l L : ℚ} (hl : 0 < l) (h : l ≤ L) (hL : L ≤ 1)
    {z : K0 E} (hz : 0 ≤ val E z) :
    B.rate H z (fun _ => l) ≤ (l : ℝ) / L * B.rate H z (fun _ => L) := by
  have hp := hl.trans_le h
  have hch := H.chord (B.pts z) (B.pts z) (B.pts z) (fun _ => 0) (fun _ => L) (fun _ => l)
    (fun _ => zero_le_one) (fun _ => hL) (fun _ => h.trans hL) (l / L) (by positivity)
    ((div_le_one hp).mpr h) (fun i => by
      rw [gap_same _ hl.le zero_le_one, gap_same _ hp.le zero_le_one, sub_zero, sub_zero,
        div_mul_cancel₀ _ hp.ne']) (fun i => by
      rw [gap_same _ h (h.trans hL), gap_same _ hp.le zero_le_one, sub_zero, sub_mul, one_mul,
        div_mul_cancel₀ _ hp.ne'])
  have hzero : H.rate (B.pts z) (fun _ => 0) = 0 := le_antisymm
    (by simpa [rate] using B.bound H hz (l := 0) le_rfl zero_le_one) (H.nonneg _ _ fun _ => zero_le_one)
  simpa only [hzero, mul_zero, zero_add, Rat.cast_div, rate] using hch

theorem monotone_X : MonotoneOn (B.X H) (Set.Ioc 0 1) := by
  intro l hl L hL h
  have hbound : B.generic H l ≤ (l : ℝ) / L * B.generic H L := by
    refine B.generic_le H fun z hz => (B.radial H hl.1 h hL.2 hz).trans ?_
    exact mul_le_mul_of_nonneg_left (B.le_generic H hL.1.le hL.2 hz)
      (div_nonneg (Rat.cast_nonneg.mpr hl.1.le) (Rat.cast_nonneg.mpr hL.1.le))
  rw [B.generic_eq H hl.1, B.generic_eq H hL.1] at hbound
  have hpos : (0 : ℝ) < L := by exact_mod_cast hL.1
  have he : (l : ℝ) / L * (2 * L * B.X H L) = 2 * l * B.X H L := by field_simp
  rw [he] at hbound
  exact le_of_mul_le_mul_left hbound (mul_pos (by norm_num) (Rat.cast_pos.mpr hl.1))

theorem star {n : ℕ} (a b : K0 E) (c : Fin n → K0 E)
    (hc : ∀ j, 0 ≤ val E (c j)) (hd : ∀ i j, i ≠ j → val E (c i - c j) = 0)
    (r : Option (Fin n) → ℚ) (hr : ∀ j, 0 < r j)
    (l : Four ℚ) (k : Option (Fin n) → Four ℚ)
    (hl : ∀ i, l i ≤ 1) (hk : ∀ j i, k j i ≤ 1)
    (harmonic : ∀ i, ∑ j, (k j i - l i) / r j = 0) (v : K0 E) (hv : 0 ≤ val E v) :
    ∃ u : Option (Fin n) → K0 E, (∀ j, 0 ≤ val E (u j)) ∧
      0 ≤ ∑ j, (B.rate H (a + b * armEnd c r (u j) j) (k j) - B.rate H (a + b * v) l) / (r j : ℝ) := by
  let w : Four (K0 E) := fun i => if i = 3 then b else 0
  have he (u : K0 E) : diskAffine (B.pts a) w u = B.pts (a + b * u) := by
    funext i
    by_cases hi : i = 3 <;> simp [hi, diskAffine, pts, w]
  simpa only [he, rate] using H.star (B.pts a) w c hc hd r hr l k hl hk harmonic v hv

theorem ray {a : K0 E} {r t₁ t₂ : ℚ} (h₁ : 0 < t₁) (h₂ : 0 < t₂)
    (l k m : Four ℚ) (hl : ∀ i, l i ≤ 1) (hk : ∀ i, k i ≤ 1) (hm : ∀ i, m i ≤ 1)
    (harmonic : ∀ i, (k i - l i) * t₂ + (m i - l i) * t₁ = 0)
    {v : K0 E} (hv : 0 ≤ val E v) :
    ∃ u w : K0 E, 0 ≤ val E u ∧ 0 ≤ val E w ∧
      ((t₁ : ℝ) + t₂) * B.rate H (a + t r * v) l ≤
        t₂ * B.rate H (a + t (r + t₁) * u) k + t₁ * B.rate H (a + t (r - t₂) * w) m := by
  let s : Option (Fin 1) → ℚ := fun j => j.elim t₂ (fun _ => t₁)
  let d : Option (Fin 1) → Four ℚ := fun j => j.elim m (fun _ => k)
  have he i : ∑ j, (d j i - l i) / s j = 0 := by
    simp only [Fintype.sum_option, Fin.sum_univ_one, s, d, Option.elim_none, Option.elim_some]
    field_simp
    linarith only [harmonic i]
  obtain ⟨u, hu, hw⟩ := B.star H a (t r) (fun _ : Fin 1 => 0) (by simp)
    (fun i j h => (h (Subsingleton.elim _ _)).elim) s (by rintro (_|j) <;> assumption) l d hl
    (by rintro (_|j) <;> assumption) he v hv
  refine ⟨u (some 0), u none, hu _, hu _, ?_⟩
  simp only [Fintype.sum_option, Fin.sum_univ_one, s, d, Option.elim_none, Option.elim_some, armEnd,
    zero_add, ← mul_assoc, ← t_add, ← sub_eq_add_neg] at hw
  have h₁' : (0 : ℝ) < t₁ := Rat.cast_pos.mpr h₁
  have h₂' : (0 : ℝ) < t₂ := Rat.cast_pos.mpr h₂
  field_simp at hw
  linarith only [hw]

end Branches
end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0.Branches

open Spectral
variable {F : Type} [Field F] {E : Type*} [Field E] (B : Branches E) (H : MotionTree F E)

def depth (j : Fin 4) (l r : ℚ) : Four ℚ :=
  fun i => if i = j ∨ i = 3 then l + r / 2 else l - r / 2

theorem depth_le (j : Fin 4) {l r : ℚ} (hu : l ≤ 1 / 2) (h : r ∈ Set.Icc 0 (2 * l)) :
    ∀ i, depth j l r i ≤ 1 := by
  intro i
  unfold depth
  split <;> linarith [h.1, h.2]

theorem merged (j : Fin 4) (hj : j ≠ 3) {l : ℚ} (hl : l ∈ Set.Ioc 0 (1 / 2))
    (u : K0 E) (hu : 0 ≤ val E u) :
    B.rate H (B.pos j + t (2 * l) * u) (depth j l (2 * l)) ≤ 2 * (l : ℝ) := by
  obtain ⟨a, b, ha, hb, ha', hb', he⟩ :
      ∃ a b : Fin 4, a ≠ j ∧ b ≠ j ∧ a ≠ 3 ∧ b ≠ 3 ∧ ({a, b, j, 3} : Finset (Fin 4)) = Finset.univ := by
    fin_cases j
    · exact ⟨1, 2, by decide⟩
    · exact ⟨0, 2, by decide⟩
    · exact ⟨0, 1, by decide⟩
    · exact (hj rfl).elim
  let z := B.pos j + t (2 * l) * u
  have hL : 2 * l ≤ 1 := by linarith [hl.2]
  have hpos : 0 ≤ 2 * l := by linarith [hl.1]
  have hab : diskGap (B.pos a) (B.pos b) 0 0 = 0 := by
    rw [gap_of_le le_rfl ((le_min (B.integral a) (B.integral b)).trans ((val E).map_sub _ _))
      zero_le_one, sub_self]
  have hbj : diskGap (B.pos b) (B.pos j) 0 (2 * l) = 2 * l := by
    rw [gap_of_le hpos (by simp [B.separate b j hb]) zero_le_one, sub_zero]
  have hjz : diskGap (B.pos j) z (2 * l) (2 * l) = 0 := by
    rw [gap_symm, gap_of_le le_rfl (by simpa [z] using scaled_le (2 * l) hu) hL, sub_self]
  have hp := H.path (B.pts z) (depth j l (2 * l)) (depth_le j hl.2 ⟨hpos, le_rfl⟩) a b j 3 he
  simpa [pts, depth, ha, hb, ha', hb', hj, ← two_mul, hab, hbj, hjz, rate] using hp

private theorem displacement (i j : Fin 4) (hij : i ≠ j) {r : ℚ} (hr : 0 < r) :
    val E (B.pos i - (B.pos j + t r)) = 0 := by
  rw [show B.pos i - (B.pos j + t r) = (B.pos i - B.pos j) + (-t r) by ring]
  have h : val E (B.pos i - B.pos j) < val E (-t r) := by
    rw [B.separate i j hij, AddValuation.map_neg, val_t]
    exact WithTop.coe_pos.mpr hr
  rw [AddValuation.map_add_of_distinct_val _ h.ne, min_eq_left h.le, B.separate i j hij]

theorem collision_point {l h : ℚ} (hl : l ∈ Set.Ioc 0 (1 / 2)) (hh : h ∈ Set.Ioc 0 (2 * l)) :
    ∃ z : K0 E, val E (B.pos 0 - z) = 0 ∧ val E (B.pos 1 - z) = 0 ∧ val E (B.pos 2 - z) = ↑(2 * l - h) ∧
      B.rate H z (depth 2 l (2 * l - h)) ≤ 2 * (l : ℝ) + h * (B.X H l - 1) := by
  let r := 2 * l - h
  have hr : 0 ≤ r := sub_nonneg.mpr hh.2
  have hu : r ≤ 2 * l := sub_le_self _ hh.1.le
  let k := depth 2 l r
  have hk : ∀ i, k i ≤ 1 := depth_le _ hl.2 ⟨hr, hu⟩
  have hl' : l ≤ 1 := by linarith [hl.2]
  change ∃ z, _ ∧ _ ∧ val E (B.pos 2 - z) = ↑r ∧ B.rate H z k ≤ _
  rcases hr.eq_or_lt with he | he
  · have hk₀ : k = fun _ => l := by ext; simp [k, depth, ← he]
    refine ⟨B.pos 3, B.separate _ _ (by decide), B.separate _ _ (by decide), by simp [← he, B.separate 2 3 (by decide)], ?_⟩
    rw [hk₀, show h = 2 * l by unfold r at he; linarith]
    have H' := B.le_generic H hl.1.le hl' (B.integral 3)
    rw [B.generic_eq H hl.1] at H'
    push_cast
    linarith only [H']
  · refine ⟨B.pos 2 + t r, B.displacement 0 2 (by decide) he, B.displacement 1 2 (by decide) he, by simp, ?_⟩
    obtain ⟨u, w, hu', hw, e⟩ := B.ray H (a := B.pos 2) (r := r) hh.1 he k (depth 2 l (2 * l))
      (fun _ => l) hk (depth_le _ hl.2 ⟨by linarith [hl.1], le_rfl⟩) (fun _ => hl')
      (fun i => by unfold k depth; split <;> unfold r <;> ring) (v := 1) (by simp)
    rw [show r + h = 2 * l by unfold r; ring, sub_self, t_zero, one_mul, mul_one] at e
    have h₁ := B.merged H 2 (by decide) hl u hu'
    have h₂ := B.le_generic H hl.1.le hl' ((le_min (B.integral 2) hw).trans ((val E).map_add _ _))
    rw [B.generic_eq H hl.1] at h₂
    have hi := e.trans (add_le_add (mul_le_mul_of_nonneg_left h₁ (Rat.cast_nonneg.mpr hr))
      (mul_le_mul_of_nonneg_left h₂ (Rat.cast_nonneg.mpr hh.1.le)))
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 * l by exact_mod_cast (show 0 < 2 * l by linarith [hl.1]))
    rw [show (r : ℝ) = 2 * l - h by simp [r]] at hi
    linarith only [hi]

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0.Branches
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0.Branches

variable {F : Type} [Field F] {E : Type*} [Field E] (B : Branches E) (H : MotionTree F E)

def outer (l r : ℚ) : Four ℚ := fun i => if i = 3 then l - 2 * r else l

def Y (l : ℚ) := B.rate H 0 (outer l l) / (2 * (l : ℝ))

theorem outer_le {l r : ℚ} (hl : l ≤ 1) (hr : 0 ≤ r) : ∀ i, outer l r i ≤ 1 := by
  intro i
  unfold outer
  split <;> linarith

theorem outer_bound {l : ℚ} (hl : l ∈ Set.Ioc 0 1) :
    B.rate H 0 (outer l l) ≤ 6 * (l : ℝ) := by
  have hh (i j : Fin 4) : diskGap (B.pos i) (B.pos j) l l ≤ 2 * l := by
    have e := gap_bound hl.1.le hl.1.le zero_le_one
      ((le_min (B.integral i) (B.integral j)).trans ((val E).map_sub _ _))
    linarith
  have h : diskGap (B.pos 2) 0 l (-l) ≤ 2 * l := by
    have hv : ((-l : ℚ) : WithTop ℚ) ≤ val E (B.pos 2 - 0) := by
      rw [sub_zero]
      exact (WithTop.coe_le_coe.mpr (neg_nonpos.mpr hl.1.le)).trans (B.integral _)
    have := gap_bound (by linarith [hl.1] : -l ≤ l) le_rfl (by linarith [hl.1]) hv
    linarith
  have hp := H.path (B.pts 0) (outer l l) (outer_le hl.2 hl.1.le) 0 1 2 3 (by decide)
  change B.rate H 0 (outer l l) ≤
    (diskGap (B.pos 0) (B.pos 1) l l + diskGap (B.pos 1) (B.pos 2) l l +
      diskGap (B.pos 2) 0 l (l - 2 * l) : ℚ) at hp
  rw [show l - 2 * l = -l by ring] at hp
  exact hp.trans (by exact_mod_cast (show _ ≤ 6 * l by linarith only [hh 0 1, hh 1 2, h]))

theorem outer_merge {l : ℚ} (hl : l ∈ Set.Ioc 0 1) (u : K0 E) (hu : 0 ≤ val E u) :
    B.rate H (t (-l) * u) (outer l l) ≤ B.rate H 0 (outer l l) := by
  apply H.same _ _ _ (outer_le hl.2 hl.1.le)
  intro i
  by_cases hi : i = 3
  · simpa only [pts, outer, ite_eq_left hi, sub_zero, show l - 2 * l = -l by ring] using scaled_le (-l) hu
  · simp [pts, hi]

private theorem outer_radial {l L : ℚ} (hl : 0 < l) (h : l < L) (hL : L ≤ 1) :
    B.rate H 0 (outer l l) ≤ (l : ℝ) / L * B.rate H (t (-l)) (outer L l) := by
  have hp := hl.trans h
  have hl' := h.le.trans hL
  have h₁ (i : Fin 4) : diskGap (B.pts 0 i) (B.pts 0 i) 0 (outer l l i) = l := by
    by_cases hi : i = 3
    · rw [outer, ite_eq_left hi, gap_symm, gap_same _ (by linarith) (by linarith)]
      ring
    · rw [outer, ite_eq_right hi, gap_same _ hl.le zero_le_one, sub_zero]
  have hv : val E (0 - t (-l)) = ↑(-l) := by rw [zero_sub, AddValuation.map_neg, val_t]
  have h₂ (i : Fin 4) : diskGap (B.pts 0 i) (B.pts (t (-l)) i) 0 (outer L l i) = L := by
    by_cases hi : i = 3
    · simp only [pts, outer, ite_eq_left hi]
      rw [gap_branch (by linarith) (by linarith) hv]
      ring
    · simp only [pts, outer, ite_eq_right hi, gap_same _ hp.le zero_le_one, sub_zero]
  have h₃ (i : Fin 4) :
      diskGap (B.pts 0 i) (B.pts (t (-l)) i) (outer l l i) (outer L l i) = L - l := by
    by_cases hi : i = 3
    · simp only [pts, outer, ite_eq_left hi]
      rw [gap_branch (by linarith) (by linarith) hv]
      ring
    · simp only [pts, outer, ite_eq_right hi, gap_same _ h.le hl']
  have hch := H.chord (B.pts 0) (B.pts (t (-l))) (B.pts 0) (fun _ => 0) (outer L l) (outer l l)
    (fun _ => zero_le_one) (outer_le hL hl.le) (outer_le hl' hl.le) (l / L)
    (by positivity) ((div_le_one hp).mpr h.le)
    (fun i => by rw [h₁, h₂, div_mul_cancel₀ _ hp.ne'])
    (fun i => by rw [h₃, h₂, sub_mul, one_mul, div_mul_cancel₀ _ hp.ne'])
  have he : H.rate (B.pts 0) (fun _ => 0) = 0 := le_antisymm
    (by simpa [rate] using B.bound H (z := 0) (by simp) (l := 0) le_rfl zero_le_one)
    (H.nonneg _ _ fun _ => zero_le_one)
  simpa only [he, mul_zero, zero_add, Rat.cast_div, rate] using hch

theorem negative_limit {L : ℚ} (hL : L ∈ Set.Ioc 0 1) (δ : ℝ) (hd : 0 < δ) :
    ∃ r : ℚ, 0 < r ∧ ∀ l ∈ Set.Ioc 0 r, B.Y H l ≤ B.X H L + δ := by
  have hpos : (0 : ℝ) < L := Rat.cast_pos.mpr hL.1
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (lt_min hpos (by positivity : (0 : ℝ) < L * δ / 3))
  refine ⟨r, Rat.cast_pos.mp hr, fun l hl => ?_⟩
  have he := (Rat.cast_le.mpr hl.2 : (l : ℝ) ≤ r).trans_lt hr'
  have h : l < L := Rat.cast_lt.mp (he.trans_le (min_le_left _ _))
  have hs : (l : ℝ) < L * δ / 3 := he.trans_le (min_le_right _ _)
  have hp : (0 : ℝ) < l := Rat.cast_pos.mpr hl.1
  obtain ⟨u, v, hu, hv, hb⟩ := B.ray H (a := 0) (r := -l) hl.1 (sub_pos.mpr h)
    (outer L l) (fun _ => L) (outer L L) (outer_le hL.2 hl.1.le) (fun _ => hL.2)
    (outer_le hL.2 hL.1.le) (fun i => by unfold outer; split <;> ring) (v := 1) (by simp)
  simp only [zero_add, mul_one, neg_add_cancel, t_zero, one_mul, show -l - (L - l) = -L by ring,
    Rat.cast_sub, add_sub_cancel] at hb
  have hi := B.le_generic H hL.1.le hL.2 hu
  have hj := (B.outer_merge H hL v hv).trans (B.outer_bound H hL)
  have hx : 0 ≤ B.generic H L := (B.rate_nonneg H _ _ (fun _ => hL.2)).trans hi
  have hu' := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr (Rat.cast_le.mpr h.le : (l : ℝ) ≤ L))
  have hv' := mul_le_mul_of_nonneg_left hj hp.le
  have hm : B.rate H (t (-l)) (outer L l) ≤ B.generic H L + 6 * l := by
    refine le_of_mul_le_mul_left ?_ hpos
    linarith only [hb, hu', hv', mul_nonneg hp.le hx]
  have hb' := (B.outer_radial H hl.1 h hL.2).trans
    (mul_le_mul_of_nonneg_left hm (div_nonneg hp.le hpos.le))
  rw [B.generic_eq H hL.1] at hb'
  unfold Y
  rw [div_le_iff₀ (by positivity)]
  refine hb'.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  linarith only [mul_le_mul_of_nonneg_left hs.le hp.le]

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0.Branches
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0

variable {F : Type} [Field F] {E : Type*} [Field E]

namespace Branches

variable (B : Branches E) (H : MotionTree F E)

private def lengths (l : ℚ) : Option (Fin 4) → ℚ
  | none => l
  | some j => if j = 3 then l else 2 * l

private def depths (l : ℚ) : Option (Fin 4) → Four ℚ
  | none => outer l l
  | some j => if j = 3 then fun _ => 3 * l / 2 else depth j l (2 * l)

private theorem weights {l : ℚ} (hl : 0 < l) (i : Fin 4) :
    ∑ j, (depths l j i - l) / lengths l j = 0 := by
  rw [Fintype.sum_option, Fin.sum_univ_four]
  fin_cases i <;> simp [depths, lengths, depth, outer] <;> field_simp <;> ring

private theorem scalar_star {l a b c d e f : ℝ} (hl : 0 < l)
    (h : 0 ≤ (b - a) / l + ((c - a) / (2 * l) + (d - a) / (2 * l) + (e - a) / (2 * l) + (f - a) / l)) :
    7 * a ≤ 2 * b + c + d + e + 2 * f := by
  field_simp at h
  linarith only [h]

theorem five_arms {l : ℚ} (hl : l ∈ Set.Ioc 0 (1 / 2)) :
    7 * B.X H l ≤ 3 + 2 * B.Y H l + 3 * B.X H (3 * l / 2) := by
  have hl' : l ∈ Set.Ioc 0 1 := ⟨hl.1, by linarith [hl.2]⟩
  have hL : 3 * l / 2 ∈ Set.Ioc 0 1 := ⟨by linarith [hl.1], by linarith [hl.2]⟩
  have hp : (0 : ℝ) < l := Rat.cast_pos.mpr hl.1
  have hr : ∀ j, 0 < lengths l j := by
    rintro (_|j)
    · exact hl.1
    · simp only [lengths]
      split <;> linarith [hl.1]
  have hk : ∀ j i, depths l j i ≤ 1 := by
    rintro (_|j) i
    · exact outer_le hl'.2 hl.1.le _
    · simp only [depths]
      split
      · exact hL.2
      · exact depth_le _ hl.2 ⟨by linarith [hl.1], le_rfl⟩ _
  have h : B.generic H l ≤ (2 * B.rate H 0 (outer l l) + 6 * l + 2 * B.generic H (3 * l / 2)) / 7 := by
    apply B.generic_le H
    intro v hv
    obtain ⟨u, hu, he⟩ := B.star H 0 1 B.pos B.integral B.separate (lengths l) hr
      (fun _ => l) (depths l) (fun _ => hl'.2) hk (weights hl.1) v hv
    simp only [Fintype.sum_option, Fin.sum_univ_four, one_mul, zero_add,
      armEnd, lengths, depths, Fin.reduceEq, ↓reduceIte, Rat.cast_mul, Rat.cast_ofNat] at he
    have h₀ := B.merged H 0 (by decide) hl _ (hu (some 0))
    have h₁ := B.merged H 1 (by decide) hl _ (hu (some 1))
    have h₂ := B.merged H 2 (by decide) hl _ (hu (some 2))
    have h₃ := B.le_generic H hL.1.le hL.2
      ((le_min (B.integral 3) (scaled_pos hl.1 (hu (some 3))).le).trans ((val E).map_add _ _))
    have h₄ := B.outer_merge H hl' _ (hu none)
    linarith only [scalar_star hp he, h₀, h₁, h₂, h₃, h₄]
  rw [B.generic_eq H hl.1, B.generic_eq H hL.1,
    show B.rate H 0 (outer l l) = 2 * (l : ℝ) * B.Y H l by unfold Y; rw [mul_div_cancel₀ _ (by positivity)]] at h
  push_cast at h
  exact le_of_mul_le_mul_left (by linarith only [h]) hp

theorem small_X {ε : ℝ} (hε : 0 < ε) :
    ∃ l ∈ Set.Ioc 0 (1 / 2 : ℚ), B.X H l ≤ 3 / 2 + ε := by
  by_contra! lower
  let S := B.X H '' Set.Ioc 0 (1 / 2 : ℚ)
  have hs : S.Nonempty := ⟨_, 1 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩
  have hb : 3 / 2 + ε ∈ lowerBounds S := by
    rintro _ ⟨l, hl, rfl⟩
    exact (lower l hl).le
  have he := le_csInf hs hb
  obtain ⟨_, ⟨t, ht, rfl⟩, hsmall⟩ := exists_lt_of_csInf_lt hs
    (show sInf S < sInf S + ε / 4 by linarith)
  have ht' : t ∈ Set.Ioc 0 (1 : ℚ) := ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨r, hr, hr'⟩ := B.negative_limit H ht' (ε / 4) (by positivity)
  let l := min (t / 3) r
  have hl : 0 < l := lt_min (by linarith [ht.1]) hr
  have hu : l ≤ t / 3 := min_le_left _ _
  have hlt : l ∈ Set.Ioc 0 (1 / 2 : ℚ) := ⟨hl, by linarith [ht.2]⟩
  have hi : sInf S ≤ B.X H l := csInf_le ⟨_, hb⟩ ⟨l, hlt, rfl⟩
  have hy := hr' l ⟨hl, min_le_right _ _⟩
  have hx := B.monotone_X H (show 3 * l / 2 ∈ Set.Ioc 0 (1 : ℚ) by constructor <;> linarith [ht.2]) ht'
    (show 3 * l / 2 ≤ t by linarith)
  linarith only [B.five_arms H hlt, hy, hx, hi, he, hsmall, hε]

end Branches

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0

open Filter
open scoped Topology

structure Dilation where
  e : ℕ → ℚ
  origin : ℕ → ℚ
  r : ℝ
  factor : ℕ → ℝ
  pos : ∀ n, 0 < e n
  pos_r : 0 < r
  pos_factor : ∀ n, 0 < factor n
  he : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0)
  ht : Tendsto (fun n => (origin n : ℝ)) atTop (𝓝 r)

variable {E X : Type*} [Field E]

def Dilation.index (D : Dilation) (n : ℕ) (z : K0 E) : K0 E :=
  zoom (D.e n) (D.origin n) (D.pos n) z

@[simp] theorem Dilation.index_sub (D : Dilation) (n : ℕ) (z w : K0 E) :
    D.index n (z - w) = D.index n z - D.index n w := by simp [index, zoom, mul_sub]

theorem Dilation.positive (D : Dilation) (z : K0 E) :
    ∀ᶠ n in atTop, 0 < val E (D.index n z) := zoom_pos D.pos_r D.pos D.he D.ht z

variable [MetricSpace X] [MulAction (G E) X] [IsIsometricSMul (G E) X]

def Dilation.point (D : Dilation) (A : X) (n : ℕ) (z : K0 E) : X := shift (D.index n z) • A

theorem RadialStars.leaves [CompleteSpace X] (h : RadialStars E X) (C : Routing.Comparison X)
    {M : ℝ} (hM : ∀ x y : X, dist x y ≤ M) (o : X)
    (hm : ∃ a : ℝ, 0 < a ∧ o ∉ fixed (level E a))
    (hs : ∀ ε : ℝ, 0 < ε → ∃ b, 0 < b ∧ profile E o b < ε) :
    ∃ (A : X) (D : Dilation),
      (∀ φ : X → X, Isometry φ → φ o = o →
        Set.MapsTo φ (fixed (level E D.r)) (fixed (level E D.r)) → φ A = A) ∧
      ∀ z w : K0 E, Tendsto (fun n => D.factor n * dist (D.point A n z) (D.point A n w))
        atTop (𝓝 (diskDist (leaf z) (leaf w) : ℝ)) := by
  obtain ⟨r, A, k, hr, hk, _, hfix, hh⟩ :=
    motion_scale C (level E) (level_anti.antitoneOn _) hM (h.secants hM) o hm hs
  obtain ⟨e, t₀, he, he0, ht, hlim⟩ := hh.zoom hk
  let D : Dilation := ⟨e, t₀, r, fun n => 2 / (k * e n), he, hr,
    fun n => div_pos (by norm_num) (mul_pos hk (Rat.cast_pos.mpr (he n))), he0, ht⟩
  refine ⟨A, D, hfix, fun z w => ?_⟩
  by_cases hz : z = w
  · subst w
    simp
  obtain ⟨s, hv⟩ := WithTop.ne_top_iff_exists.mp ((val E).ne_top_iff.mpr (sub_ne_zero.mpr hz))
  rw [leaf_dist hv.symm, Rat.cast_mul, Rat.cast_max, Rat.cast_sub, Rat.cast_zero,
    Rat.cast_one, Rat.cast_ofNat]
  refine zoom_leaf (R := profile E A) hr (fun n => (D.pos_factor n).le) he he0 ht hlim s _ ?_
  filter_upwards [D.positive z, D.positive w, D.positive (z - w)] with n hn hm hd
  have hval : val E (D.index n (z - w)) = ↑(t₀ n + e n * s) := val_zoom _ _ _ hv.symm
  have hq : 0 < t₀ n + e n * s := WithTop.coe_pos.mp (hval ▸ hd)
  have hshift : shift (D.index n z) = shift (D.index n w) * shift (D.index n (z - w)) := by
    rw [← shift_add hm hd, D.index_sub, add_sub_cancel]
  unfold Dilation.point
  rw [hshift, mul_smul, dist_smul, dist_comm]
  exact ⟨dist_nonneg, cost_le hq hval.ge hM, fun _ ha hb => h.star hM A ha hb hval⟩

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion

open Spectral Finset
open scoped Classical

abbrev Out (s : ℕ) := Fin s × Fin s
abbrev Leg (s j : ℕ) := Fin s × Fin j

variable {s j r p : ℕ}

def entry (F : Type) [Field F] (e : Out s) (x y : Leg s j) : F :=
  if (x.1, y.1) = e ∧ x.2 = y.2 then 1 else 0

def short (F : Type) [Field F] (u v : Out s → Fin p → Leg s j → F) (e : Out s) (x y : Leg s j) :=
  ∑ t, u e t x * v e t y

def Decodes (F : Type) [Field F] (s j r p : ℕ) : Prop :=
  ∃ (u v : Out s → Fin p → Leg s j → F) (c : Out s → Fin r → F)
    (b : Fin r → Leg s j → Leg s j → F),
    ∀ e x y, entry F e x y = short F u v e x y + ∑ t, c e t * b t x y

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion

def SparseApprox (F : Type) [Field F] : Prop :=
  ∀ n : ℕ, ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ C ∧ ∀ s j r b : ℕ,
    r ≤ 2 ^ b → s * s ≤ 2 ^ b → Rectangle.RankLE F s s j r →
    ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ C * (2 : ℝ) ^ (((n : ℝ) + 1 - c) * b) ∧
      Decodes F (s ^ (n + 1)) (j ^ (n + 1)) t (2 ^ (2 * b))

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion
open Finset Classical

variable {F : Type} [Field F] {s j r m : ℕ}

private theorem padded (hr : r ≤ 2 ^ m) (hs : s * s ≤ 2 ^ m) (h : Rectangle.RankLE F s s j r) :
    ∃ (M : Matrix (Bits m) (Bits m) F) (row : Out s → Bits m)
      (u v : Bits m → Leg s j → F), ∀ e x y,
      entry F e x y = ∑ t, M (row e) t * (u t x * v t y) := by
  obtain ⟨a, b, c, h⟩ := h
  let row : Out s ↪ Bits m := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Out, Bits] using hs))
  let col : Fin r ↪ Bits m := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Bits] using hr))
  let pad (z : Fin r → F) := Function.extend col z (fun _ => 0)
  let M := Function.extend row (fun e => pad (fun t => c t e)) (fun _ _ => 0)
  refine ⟨M, row, fun t x => pad (fun i => a i x) t, fun t y => pad (fun i => b i y.swap) t,
    fun e x y => ?_⟩
  unfold M
  rw [row.injective.extend_apply]
  let f (t : Bits m) := pad (fun i => c i e) t *
    (pad (fun i => a i x) t * pad (fun i => b i y.swap) t)
  change entry F e x y = ∑ t, f t
  calc
    _ = ∑ i, a i x * b i y.swap * c i e := by
      rw [h]
      simp [entry, Prod.ext_iff, and_assoc, and_comm]
    _ = ∑ t ∈ univ.image col, f t := by
      rw [sum_image col.injective.injOn]
      simp only [f, pad, col.injective.extend_apply, mul_comm]
    _ = _ := by
      apply sum_subset (subset_univ _)
      intro t _ ht
      have hn : ¬ ∃ i, col i = t := by simpa using ht
      simp [f, pad, Function.extend, hn]

private def digit (s k : ℕ) : Fin (s ^ k) ≃ (Fin k → Fin s) :=
  Fintype.equivOfCardEq (by simp)

private def split {k : ℕ} (x : Leg (s ^ k) (j ^ k)) (i : Fin k) : Leg s j :=
  (digit s k x.1 i, digit j k x.2 i)

private theorem entry_prod {k : ℕ} (e : Out (s ^ k)) (x y : Leg (s ^ k) (j ^ k)) :
    entry F e x y = ∏ i, entry F (split e i) (split x i) (split y i) := by
  unfold entry
  by_cases h : (x.1, y.1) = e ∧ x.2 = y.2
  · obtain ⟨rfl, he⟩ := h
    simp [split, he]
  · rw [ite_eq_right h]
    have hn : ∃ i, ¬ (((split x i).1, (split y i).1) = split e i ∧
        (split x i).2 = (split y i).2) := by
      by_contra! h'
      apply h
      refine ⟨Prod.ext ?_ ?_, (digit j k).injective (funext fun i => (h' i).2)⟩
      · exact (digit s k).injective (funext fun i => congrArg Prod.fst (h' i).1)
      · exact (digit s k).injective (funext fun i => congrArg Prod.snd (h' i).1)
    obtain ⟨i, hi⟩ := hn
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

theorem padded_power (n : ℕ) (hr : r ≤ 2 ^ m) (hs : s * s ≤ 2 ^ m)
    (h : Rectangle.RankLE F s s j r) :
    ∃ (M : Matrix (Bits m) (Bits m) F) (row : Out (s ^ (n + 1)) → Registers n m)
      (u v : Registers n m → Leg (s ^ (n + 1)) (j ^ (n + 1)) → F), ∀ e x y,
      entry F e x y = ∑ t, (matPower (fun _ : Fin (n + 1) => M)) (row e) t * (u t x * v t y) := by
  obtain ⟨M, row, u, v, he⟩ := padded hr hs h
  refine ⟨M, fun e i => row (split e i), fun t x => ∏ i, u (t i) (split x i),
    fun t y => ∏ i, v (t i) (split y i), fun e x y => ?_⟩
  rw [entry_prod]
  simp only [he, Fintype.prod_sum, prod_mul_distrib, matPower]

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion

open Spectral Finset
open scoped Classical

variable {F : Type} [Field F] {s j r p : ℕ}

abbrev Both (s j : ℕ) := Out s × Fin j

private def left (x : Both s j) : Leg s j := (x.1.1, x.2)
private def right (x : Both s j) : Leg s j := (x.1.2, x.2)

private def oneSide (A : Out s → Leg s j → Leg s j → F) (x : Fin 4 → Both s j) :=
  if (x 0).1 = (x 1).1 then A (x 0).1 (left (x 2)) (right (x 3)) else 0

def label (F : Type) [Field F] (i : Fin 4) (n : ℕ) : Tensor F (Fin 4) :=
  Tensor.shared F {i, 0, 1} n

private theorem oneSide_lower [NeZero s] [NeZero j] :
    label F 2 s * label F 3 s * (Tensor.wire (S := Fin 4) F) 2 3 j ≤
      Tensor.array (oneSide (s := s) (j := j) (entry F)) := by
  let a := Raw.port (n := s) ({2, 0, 1} : Finset (Fin 4))
  let b := Raw.port (n := s) ({3, 0, 1} : Finset (Fin 4))
  let c := Raw.port (n := j) ({2, 3} : Finset (Fin 4))
  let g (i : Fin 4) (t : Both s j) : Both s j := ((a i t.1.1, b i t.1.2), c i t.2)
  have hg : Tensor.signals F g = label F 2 s * label F 3 s * (Tensor.wire (S := Fin 4) F) 2 3 j := by
    rw [show Tensor.signals F g = _ from
      Tensor.signals_mul (fun i (t : Out s) => (a i t.1, b i t.2)) c, Tensor.signals_mul a b]
    rfl
  rw [← hg]
  let P := Raw.ofTable (fun _ : Fin 4 => Both s j) (oneSide (entry F))
  let v (i : Fin 4) (t : Both s j) : F := if t = g i t then 1 else 0
  let L (i : Fin 4) (x y : Both s j) := if y = x then v i x else 0
  refine ⟨L, fun x => ?_⟩
  change Fin 4 → Both s j at x
  change (∑ t : Both s j, ∏ i, if x i = g i t then (1 : F) else 0) =
    ∑ t : P.term, ∏ i, ∑ y : Both s j, (if y = x i then v i (x i) else 0) * P.factor t i y
  have hv (t : P.term) (i : Fin 4) :
      (∑ y : Both s j, (if y = x i then v i (x i) else 0) * P.factor t i y) =
        v i (x i) * P.factor t i (x i) := by
    rw [Fintype.sum_eq_single (x i)]
    · simp
    · intro y h; simp [h]
  simp only [hv, prod_mul_distrib, ← mul_sum]
  rw [show (∑ t : P.term, ∏ i, P.factor t i (x i)) = _ from Raw.coeff_ofTable _ _ x]
  rw [Fintype.sum_eq_single ((x 0).1, (x 2).2)]
  · simp [oneSide, entry, left, right, v, g, a, b, c, Raw.port, Fin.prod_univ_four, Prod.ext_iff]
    grind
  · intro t ht
    by_cases he : x 0 = g 0 t
    · apply prod_eq_zero (mem_univ 2)
      refine ite_eq_right fun h => ht (Prod.ext ?_ ?_)
      · simpa [g, a, b, Raw.port] using (congrArg Prod.fst he).symm
      · simpa [g, c, Raw.port] using (congrArg Prod.snd h).symm
    · exact prod_eq_zero (mem_univ 0) (ite_eq_right he)

private theorem short_le (u v : Out s → Fin p → Leg s j → F) :
    Tensor.array (oneSide (short F u v)) ≤ ((s * s : ℕ) : Tensor F (Fin 4)) * (Tensor.wire (S := Fin 4) F) 2 3 p := by
  let g (i : Fin 4) (y : Both s p) : Both s p := (y.1, Raw.port {2, 3} i y.2)
  have hg : Tensor.signals F g = ((s * s : ℕ) : Tensor F (Fin 4)) * (Tensor.wire (S := Fin 4) F) 2 3 p := by
    rw [show Tensor.signals F g = _ from
      Tensor.signals_mul (fun (_ : Fin 4) (e : Out s) => e) (Raw.port (n := p) {2, 3})]
    change Tensor.ofRaw (Raw.diag F (Fin 4) (Out s)) * _ = _
    rw [Tensor.diag_eq_natCast, Fintype.card_prod, Fintype.card_fin]
    rfl
  rw [← hg]
  let M (i : Fin 4) (x : Both s j) (y : Both s p) : F :=
    ![if x.1 = y.1 then 1 else 0, if x.1 = y.1 then 1 else 0,
      u y.1 y.2 (left x), v y.1 y.2 (right x)] i
  refine ⟨M, fun x => ?_⟩
  change Fin 4 → Both s j at x
  rw [Raw.coeff_ofTable]
  change oneSide _ _ = ∑ t : Both s p, ∏ i, ∑ y : Both s p,
    M i (x i) y * if y = g i t then 1 else 0
  have delta (i) (t : Both s p) :
      (∑ y : Both s p, M i (x i) y * if y = g i t then 1 else 0) = M i (x i) (g i t) := by
    rw [Fintype.sum_eq_single (g i t)]
    · simp
    · intro y hy; simp [hy]
  simp_rw [delta, Fin.prod_univ_four]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single (x 0).1]
  · by_cases h : (x 1).1 = (x 0).1
    · simp [oneSide, short, g, Raw.port, M, h]
    · simp [oneSide, g, M, h, Ne.symm h]
  · intro e he
    simp [g, M, Ne.symm he]

theorem Decodes.one_side (h : Decodes F s j r p) (hs : 0 < s) (hj : 0 < j) :
    label F 2 s * label F 3 s * (Tensor.wire (S := Fin 4) F) 2 3 j ≤
      ((s * s : ℕ) : Tensor F (Fin 4)) * (Tensor.wire (S := Fin 4) F) 2 3 p +
        (Tensor.wire (S := Fin 4) F) 0 2 r * (Tensor.wire (S := Fin 4) F) 0 1 (s * s * j) * (Tensor.wire (S := Fin 4) F) 2 3 (s * s * j) := by
  have : NeZero s := ⟨hs.ne'⟩
  have : NeZero j := ⟨hj.ne'⟩
  obtain ⟨u, v, c, b, he⟩ := h
  let L t (x : Fin 4 → Both s j) := if (x 0).1 = (x 1).1 then c (x 0).1 t else 0
  let R t (x : Fin 4 → Both s j) := b t (left (x 2)) (right (x 3))
  let err x := ∑ t, L t x * R t x
  let g (i : Fin 4) : Fin 4 := if i.val < 2 then 0 else 2
  let E := Raw.ofTable (fun _ => Both s j) err
  have hcut : Tensor.place g (Tensor.ofRaw E) ≤ (Tensor.wire (S := Fin 4) F) 0 2 r := by
    have h := Tensor.separated_le (fun _ => Both s j) err (fun i => i.val < 2) L R
      (fun _ => rfl) (fun t x y h => by unfold L; rw [h 0 (by decide), h 1 (by decide)])
      (fun t x y h => by unfold R; rw [h 2 (by decide), h 3 (by decide)]) (0 : Fin 4) 2
    rwa [Fintype.card_fin] at h
  have hg := Tensor.transport E g id
  rw [Tensor.place_id, Fin.prod_univ_four] at hg
  have hc (i : Fin 4) : Fintype.card (E.leg i) = s * s * j := by change Fintype.card (Both s j) = _; simp
  simp [hc, show g 0 = 0 from rfl, show g 1 = 0 from rfl, show g 2 = 2 from rfl, show g 3 = 2 from rfl,
    Tensor.wire_self F _ (by positivity : 0 < s * s * j)] at hg
  have herr : Tensor.array err ≤ (Tensor.wire (S := Fin 4) F) 0 2 r * (Tensor.wire (S := Fin 4) F) 0 1 (s * s * j) * (Tensor.wire (S := Fin 4) F) 2 3 (s * s * j) := by
    rw [mul_assoc]
    apply hg.trans
    rw [mul_comm (Tensor.place _ _), mul_comm ((Tensor.wire (S := Fin 4) F) 0 2 r)]
    exact Tensor.mul_le_mul_left _ _ _ hcut
  refine oneSide_lower.trans ?_
  rw [show oneSide (entry F) = fun x => oneSide (short F u v) x + err x by
    funext x
    by_cases h : (x 0).1 = (x 1).1 <;> simp [oneSide, L, R, err, h, he]]
  refine (Tensor.array_sum _ _).trans ((Tensor.add_le_add_right _ _ _ (short_le u v)).trans ?_)
  rw [add_comm _ (Tensor.array err), add_comm _ ((Tensor.wire (S := Fin 4) F) 0 2 r * (Tensor.wire (S := Fin 4) F) 0 1 (s * s * j) * (Tensor.wire (S := Fin 4) F) 2 3 (s * s * j))]
  exact Tensor.add_le_add_right _ _ _ herr

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion

open Spectral
variable {F : Type} [Field F] {a h ε δ : ℝ}

private theorem label_rate (f : Tensor F (Fin 4) →+* ℝ) (hf : Monotone f) (i : Fin 4)
    {n : ℕ} (hn : 0 < n) :
    f (label F i n) = (n : ℝ) ^ Tensor.values 1 f (label F i 2) := by
  have hm : Monotone (label F i) := fun _ _ h => Tensor.shared_mono F {i, 0, 1} (by simp) h
  have hu (s : ℕ) (hs : 0 < s) : 1 ≤ f (label F i s) ∧ f (label F i s) ≤ (s : ℝ) := by
    constructor
    · simpa [label, Tensor.shared_one] using hf (hm hs)
    · have he := Tensor.shared_subset F (Finset.subset_univ ({i, 0, 1} : Finset (Fin 4))) s
      rw [Tensor.shared_all] at he
      simpa [label] using hf he
  obtain ⟨p, _, _, he⟩ := TensorSpectrum.exists_power_of_monotone_multiplicative (fun n => f (label F i n))
    (fun _ _ _ _ => (congrArg f (Tensor.shared_mul F _ _ _)).trans (f.map_mul _ _))
    (fun _ _ _ h => hf (hm h)) hu
  have hp : Tensor.values 1 f (label F i 2) = p := by
    rw [Tensor.values, one_mul, he 2 (by decide), Nat.cast_ofNat, Real.log_rpow (by norm_num),
      mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  rw [hp, he n hn]

private theorem logs {L R E : ℝ} (hl : 0 < L) (hr : 0 < R) (he : 0 < E) (h : L ≤ R + E) :
    Real.log L ≤ Real.log 2 + Real.log R ∨ Real.log L ≤ Real.log 2 + Real.log E := by
  rcases le_total E R with h' | h'
  · left
    rw [← Real.log_mul (by norm_num) hr.ne']
    exact Real.log_le_log hl (by linarith)
  · right
    rw [← Real.log_mul (by norm_num) he.ne']
    exact Real.log_le_log hl (by linarith)

private theorem finite_cost {s j r p : ℕ} (hs : 0 < s) (hj : 0 < j) (hr : 0 < r) (hp : 0 < p)
    (H : Decodes F s j r p) {D : ℝ} {P : Tensor F (Fin 4) → ℝ}
    (hP : P ∈ Tensor.ordinary F (Fin 4) D) (ha : P ((Tensor.wire (S := Fin 4) F) 0 2 2) = a)
    (hh : P ((Tensor.wire (S := Fin 4) F) 0 1 2) = h) (hh' : P ((Tensor.wire (S := Fin 4) F) 2 3 2) = h) :
    let L := (P (label F 2 2) + P (label F 3 2)) * Real.log s + h * Real.log j
    L ≤ P 2 * (Real.log 2 + 2 * Real.log s) + h * Real.log p ∨
      L ≤ P 2 * Real.log 2 + a * Real.log r + 2 * h * (2 * Real.log s + Real.log j) := by
  obtain ⟨d, hd, f, hf, rfl⟩ := hP
  have ht := hf (H.one_side hs hj)
  rw [f.map_add, f.map_mul, f.map_mul, f.map_mul, f.map_mul, f.map_mul, map_natCast f] at ht
  simp only [label_rate f hf _ hs, Tensor.price_wire f hf _ _ hj,
    Tensor.price_wire f hf _ _ hp, Tensor.price_wire f hf _ _ hr,
    Tensor.price_wire f hf _ _ (by positivity : 0 < s * s * j), Nat.cast_mul] at ht
  have he := logs (by positivity) (by positivity) (by positivity) ht
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow] at he
  have htwo : Tensor.values d f 2 = d := by
    rw [Tensor.values, map_ofNat, div_self (Real.log_pos (by norm_num)).ne', mul_one]
  change d * Tensor.dist f 0 2 = a at ha
  change d * Tensor.dist f 0 1 = h at hh
  change d * Tensor.dist f 2 3 = h at hh'
  have hm (i : Fin 4) : d * Tensor.values 1 f (label F i 2) = Tensor.values d f (label F i 2) := by
    simp [Tensor.values]
  dsimp only
  rw [htwo]
  rcases he with he | he
  all_goals
    have he' := mul_le_mul_of_nonneg_left he hd.1
    simp only [mul_add, ← mul_assoc, hm, ha, hh, hh'] at he'
  · exact .inl (by linarith only [he'])
  · exact .inr (by linarith only [he'])

theorem one_rate
    (H : ∀ n : ℕ, ∃ s j r p : ℕ, n ≤ s ∧ 0 < r ∧ 0 < p ∧ (s : ℝ) ^ (1 / 2 - ε) * p ≤ j ∧
      (r : ℝ) ≤ (s : ℝ) ^ (2 - δ) ∧ j ≤ s ^ 3 ∧ Decodes F s j r p)
    {D : ℝ} {P : Tensor F (Fin 4) → ℝ} (hP : P ∈ Tensor.ordinary F (Fin 4) D)
    (ha : P ((Tensor.wire (S := Fin 4) F) 0 2 2) = a) (hh : P ((Tensor.wire (S := Fin 4) F) 0 1 2) = h) (hh' : P ((Tensor.wire (S := Fin 4) F) 2 3 2) = h)
    (ha' : 0 ≤ a) (hh₀ : 0 ≤ h) (hgap : 7 * h < a * δ)
    (hlo : 2 * a ≤ P (label F 2 2) + P (label F 3 2)) :
    P (label F 2 2) + P (label F 3 2) + (1 / 2 - ε) * h ≤ 2 * P 2 := by
  by_contra! bad
  let L := P (label F 2 2) + P (label F 3 2) + (1 / 2 - ε) * h - 2 * P 2
  have h₁ : 0 < L := sub_pos.mpr bad
  have h₂ := sub_pos.mpr hgap
  let B := P 2 * Real.log 2
  let M := max (B / L) (B / (a * δ - 7 * h))
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp M)
  obtain ⟨s, j, r, p, hs, hr, hp, hj, hr', hc, hd⟩ := H n
  have hm := hn.trans_le (Nat.cast_le.mpr hs : (n : ℝ) ≤ s)
  have hs' := (Real.exp_pos M).trans hm
  have he : 0 < (s : ℝ) ^ (1 / 2 - ε) * p := by positivity
  have hj' := he.trans_le hj
  have hl := (Real.lt_log_iff_exp_lt hs').mpr hm
  have hL := (div_lt_iff₀ h₁).mp ((le_max_left _ _).trans_lt hl)
  have hR := (div_lt_iff₀ h₂).mp ((le_max_right _ _).trans_lt hl)
  rcases finite_cost (Nat.cast_pos.mp hs') (Nat.cast_pos.mp hj') hr hp hd hP ha hh hh' with h | h
  · have hv := Real.log_le_log he hj
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hs'] at hv
    unfold L B at hL
    linarith only [h, hL, mul_le_mul_of_nonneg_left hv hh₀]
  · have ht := Real.log_le_log (Nat.cast_pos.mpr hr) hr'
    have hu := Real.log_le_log hj' (show (j : ℝ) ≤ (s : ℝ) ^ 3 by exact_mod_cast hc)
    rw [Real.log_pow, Nat.cast_ofNat] at hu
    rw [Real.log_rpow hs'] at ht
    unfold B at hR
    linarith only [h, hR, mul_le_mul_of_nonneg_left hu hh₀, mul_le_mul_of_nonneg_left ht ha',
      mul_le_mul_of_nonneg_right hlo (show 0 ≤ Real.log (s : ℝ) by positivity)]

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end
end
