import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part01Base
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part02HorizontalLocal
import Mathlib.Data.Fin.VecNotation

/- Jet -/
section
noncomputable section
open Finset Filter
open scoped Topology

namespace MaxFive
namespace Jet

section Algebra
variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {f g D G : E → ℝ} {z : E}

theorem unique (hf : Jet f z D) (hg : Jet f z G) : D = G := by
  funext u
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t, ht, h₁, h₂⟩ := (hp.and ((hf u).and (hg u))).exists
  exact mul_left_cancel₀ ht.ne' (add_left_cancel (h₁.symm.trans h₂))

theorem const (c : ℝ) : Jet (fun _ : E => c) z (fun _ => 0) :=
  fun _ => Eventually.of_forall fun _ => by simp

theorem lin (l : Form E) : Jet (fun x => l x) z (fun u => l u) :=
  fun _ => Eventually.of_forall fun _ => by simp

theorem add (hf : Jet f z D) (hg : Jet g z G) :
    Jet (fun x => f x + g x) z (fun u => D u + G u) := by
  intro u
  filter_upwards [hf u, hg u] with t h₁ h₂
  rw [h₁, h₂, mul_add]
  abel

theorem neg (hf : Jet f z D) : Jet (fun x => -f x) z (fun u => -D u) := by
  intro u
  filter_upwards [hf u] with t h
  rw [h, mul_neg]
  abel

theorem sub (hf : Jet f z D) (hg : Jet g z G) :
    Jet (fun x => f x - g x) z (fun u => D u - G u) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : Jet f z D) (a : ℝ) : Jet (fun x => a * f x) z (fun u => a * D u) := by
  intro u
  filter_upwards [hf u] with t h
  rw [h, mul_add, mul_left_comm a t]

theorem sum {ι : Type} (S : Finset ι) (F H : ι → E → ℝ)
    (h : ∀ i ∈ S, Jet (F i) z (H i)) :
    Jet (fun x => ∑ i ∈ S, F i x) z (fun u => ∑ i ∈ S, H i u) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (const (z := z) 0)
  | @insert a S ha ih =>
    simp only [sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem comp {F : Type} [AddCommGroup F] [Module ℝ F] {y : F} (L : F →ₗ[ℝ] E)
    (hf : Jet f (L y) D) : Jet (fun x => f (L x)) y (fun u => D (L u)) := by
  intro u
  simpa only [map_add, map_smul] using hf (L u)

theorem comp_neg (hf : Jet f (-z) D) : Jet (fun x => f (-x)) z (fun u => D (-u)) := by
  intro u
  filter_upwards [hf (-u)] with t h
  rwa [neg_add, ← smul_neg]

theorem zero_of_hom (h : ∀ {t : ℝ}, 0 ≤ t → ∀ u, f (t • u) = t * f u) :
    Jet f 0 f := by
  have h₀ : f 0 = 0 := by simpa using h (le_refl (0 : ℝ)) 0
  intro u
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  rw [zero_add, h₀, zero_add, h (le_of_lt (show 0 < t from ht))]

theorem tendsto (hf : Jet f z D) (u : E) :
    Tendsto (fun t : ℝ => f (z + t • u)) (𝓝[>] 0) (𝓝 (f z)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h : Tendsto (fun t : ℝ => f z + t * D u) (𝓝[>] 0) (𝓝 (f z)) := by
    simpa using (tendsto_const_nhds (x := f z)).add
      (ht.mul (tendsto_const_nhds (x := D u)))
  exact h.congr' ((hf u).mono fun _ ht' => ht'.symm)

theorem max_left (hf : Jet f z D) (hg : Jet g z G) (h : g z < f z) :
    Jet (fun x => max (f x) (g x)) z D := by
  intro u
  filter_upwards [hf u, (hg.tendsto u).eventually_lt (hf.tendsto u) h] with t ht hlt
  rw [max_eq_left hlt.le, max_eq_left h.le, ht]

theorem max_right (hf : Jet f z D) (hg : Jet g z G) (h : f z < g z) :
    Jet (fun x => max (f x) (g x)) z G := by
  intro u
  filter_upwards [hg u, (hf.tendsto u).eventually_lt (hg.tendsto u) h] with t ht hlt
  rw [max_eq_right hlt.le, max_eq_right h.le, ht]

theorem max_eq (hf : Jet f z D) (hg : Jet g z G) (h : f z = g z) :
    Jet (fun x => max (f x) (g x)) z (fun u => max (D u) (G u)) := by
  intro u
  filter_upwards [hf u, hg u, eventually_mem_nhdsWithin] with t h₁ h₂ ht
  rw [h₁, h₂, h, max_self, max_add_add_left, mul_max_of_nonneg _ _ (le_of_lt (show 0 < t from ht))]

theorem rel_of_pos (hf : Jet f z D) (h : 0 < f z) :
    Jet (fun x => rel (f x)) z D :=
  (const 0).max_right hf h

theorem rel_of_neg (hf : Jet f z D) (h : f z < 0) :
    Jet (fun x => rel (f x)) z (fun _ => 0) :=
  (const 0).max_left hf h

theorem rel_of_zero (hf : Jet f z D) (h : f z = 0) :
    Jet (fun x => rel (f x)) z (fun u => rel (D u)) :=
  (const 0).max_eq hf h.symm

theorem abs_of_pos (hf : Jet f z D) (h : 0 < f z) :
    Jet (fun x => |f x|) z D := by
  intro u
  filter_upwards [hf u, (hf.tendsto u).eventually_const_lt h] with t ht hlt
  rw [abs_of_nonneg hlt.le, abs_of_nonneg h.le, ht]

theorem abs_of_neg (hf : Jet f z D) (h : f z < 0) :
    Jet (fun x => |f x|) z (fun u => -D u) := by
  intro u
  filter_upwards [hf.neg u, (hf.tendsto u).eventually_lt_const h] with t ht hlt
  rw [abs_of_nonpos hlt.le, abs_of_nonpos h.le]
  exact ht

theorem abs_of_zero (hf : Jet f z D) (h : f z = 0) :
    Jet (fun x => |f x|) z (fun u => |D u|) := by
  intro u
  filter_upwards [hf u, eventually_mem_nhdsWithin] with t ht hp
  rw [ht, h, zero_add, abs_mul, abs_of_nonneg (le_of_lt (show 0 < t from hp)), abs_zero, zero_add]

end Algebra

theorem congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g D : E → ℝ} {z : E} (hf : Jet f z D) (h : f =ᶠ[𝓝 z] g) : Jet g z D := by
  intro u
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto (fun t : ℝ => z + t • u) (𝓝[>] 0) (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).add (ht.smul (tendsto_const_nhds (x := u)))
  filter_upwards [hf u, hr.eventually h] with t ht hfg
  rw [← hfg, ← h.eq_of_nhds, ht]

end Jet

namespace Shallow
variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {f D G : E → ℝ} {z : E}

theorem jet_zero (hf : Shallow f) : Jet f 0 f :=
  Jet.zero_of_hom hf.hom

theorem jet (hf : Shallow f) (z : E) : ∃ D, Jet f z D ∧ Shallow D := by
  induction hf with
  | lin p => exact ⟨_, Jet.lin p, lin p⟩
  | ridge p =>
    rcases lt_trichotomy (p z) 0 with h | h | h
    · exact ⟨_, (Jet.lin p).abs_of_neg h, (lin p).neg⟩
    · exact ⟨_, (Jet.lin p).abs_of_zero h, ridge p⟩
    · exact ⟨_, (Jet.lin p).abs_of_pos h, lin p⟩
  | add _ _ ih ig =>
    obtain ⟨_, hj, hs⟩ := ih
    obtain ⟨_, hk, ht⟩ := ig
    exact ⟨_, hj.add hk, hs.add ht⟩
  | mul a _ ih =>
    obtain ⟨_, hj, hs⟩ := ih
    exact ⟨_, hj.mul a, hs.mul a⟩

theorem of_jet (hf : Shallow f) (h : Jet f z D) : Shallow D := by
  obtain ⟨_, hj, hs⟩ := hf.jet z
  exact hj.unique h ▸ hs

theorem jet_odd_eq (hf : Shallow f) (hd : Jet f z D) (hg : Jet f (-z) G) :
    ∃ l : Form E, ∀ u, D u - G (-u) = l u := by
  obtain ⟨l, hl⟩ := hf.odd
  have h : Jet (fun x => f x - f (-x)) z (fun u => l u) := by
    rw [show (fun x => f x - f (-x)) = (fun x => l x) from funext hl]
    exact Jet.lin l
  exact ⟨l, congrFun ((hd.sub hg.comp_neg).unique h)⟩

theorem jet_sub (hf : Shallow f) (hd : Jet f z D) (hg : Jet f (-z) G) :
    ∃ l : Form E, ∀ u, D u - G u = l u := by
  obtain ⟨l, hl⟩ := hf.jet_odd_eq hd hg
  obtain ⟨m, hm⟩ := (hf.of_jet hg).odd
  exact ⟨l - m, fun u => by rw [LinearMap.sub_apply, ← hl, ← hm]; ring⟩

end Shallow
end MaxFive
end
end

/- JetPair -/
section
noncomputable section
open Finset Filter
open scoped Topology

namespace MaxFive

section General
variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- At a general point of W, each exceptional form either does not vanish
or vanishes identically along W. This includes the case W = 0. -/
structure GeneralPoint (W : Submodule ℝ E) (S : Finset (Form E)) (z : E) : Prop where
  mem : z ∈ W
  regular : ∀ l ∈ S, l z = 0 → ∀ w ∈ W, l w = 0

namespace GeneralPoint
variable {W : Submodule ℝ E} {S T : Finset (Form E)} {z w : E}

theorem mono (hz : GeneralPoint W S z) (h : T ⊆ S) : GeneralPoint W T z :=
  ⟨hz.mem, fun l hl => hz.regular l (h hl)⟩

theorem neg (hz : GeneralPoint W S z) : GeneralPoint W S (-z) :=
  ⟨W.neg_mem hz.mem, fun l hl h => hz.regular l hl (by simpa using h)⟩

theorem line (S : Finset (Form E)) (z : E) : GeneralPoint (ℝ ∙ z) S z := by
  refine ⟨Submodule.mem_span_singleton_self _, fun l _ h w hw => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [map_smul, h, smul_zero]

theorem eventually_add_smul (hz : GeneralPoint W S z) (hw : w ∈ W) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, GeneralPoint W S (w + t • z) := by
  have ha : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ l ∈ S,
      l (w + t • z) = 0 → ∀ y ∈ W, l y = 0 := by
    refine (eventually_all_finset S).mpr fun l hl => ?_
    by_cases h : l w = 0
    · filter_upwards [eventually_mem_nhdsWithin] with t ht
      intro he
      rw [map_add, h, zero_add, map_smul, smul_eq_mul] at he
      exact hz.regular l hl ((mul_eq_zero.mp he).resolve_left (show 0 < t from ht).ne')
    · filter_upwards [((Jet.lin (z := w) l).tendsto z).eventually_ne h] with t ht
      exact fun he => (ht he).elim
  exact ha.mono fun t ht => ⟨W.add_mem hw (W.smul_mem t hz.mem), ht⟩

theorem exists_for (W : Submodule ℝ E) (S : Finset (Form E)) :
    ∃ z, GeneralPoint W S z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, W.zero_mem, fun _ hl => (notMem_empty _ hl).elim⟩
  | @insert a S _ ih =>
    obtain ⟨z, hz⟩ := ih
    by_cases h : ∀ w ∈ W, a w = 0
    · refine ⟨z, hz.mem, fun l hl => ?_⟩
      rcases mem_insert.mp hl with rfl | hl
      · exact fun _ => h
      · exact hz.regular l hl
    · push Not at h
      obtain ⟨w, hw, hn⟩ := h
      obtain ⟨t, ht, he⟩ := ((hz.eventually_add_smul hw).and
        (((Jet.lin (z := w) a).tendsto z).eventually_ne hn)).exists
      refine ⟨_, ht.mem, fun l hl => ?_⟩
      rcases mem_insert.mp hl with rfl | hl
      · exact fun eq => (he eq).elim
      · exact ht.regular l hl

end GeneralPoint
end General

theorem GeneralPoint.exists_in {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Submodule ℝ E} (S : Finset (Form E)) {w : E} (hw : w ∈ W)
    {U : Set E} (hU : U ∈ 𝓝[↑W] w) : ∃ z ∈ U, GeneralPoint W S z := by
  obtain ⟨z, hz⟩ := GeneralPoint.exists_for W S
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto (fun t : ℝ => w + t • z) (𝓝[>] 0) (𝓝[↑W] w) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun t =>
      W.add_mem hw (W.smul_mem t hz.mem)⟩
    simpa using (tendsto_const_nhds (x := w)).add (ht.smul (tendsto_const_nhds (x := z)))
  obtain ⟨t, h, h'⟩ := ((hr.eventually hU).and (hz.eventually_add_smul hw)).exists
  exact ⟨_, h, h'⟩

section Pair
variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- K is common to every general point of W. P is the odd part of f. -/
structure JetCore (f : E → ℝ) (W : Submodule ℝ E) (K : E → ℝ) (P : Form E) : Prop where
  shallow : Shallow K
  even : ∀ u, K (-u) = K u
  invariant : ∀ u w, w ∈ W → K (u + w) = K u
  odd : ∀ u, f u - f (-u) = 2 * P u

/-- The same even term appears at both points. Only Q changes sign. -/
structure PairJet (f : E → ℝ) (z : E) (K : E → ℝ) (P Q : Form E) : Prop where
  pos : Jet f z (fun u => K u + P u + Q u)
  neg : Jet f (-z) (fun u => K u + P u - Q u)
  pos_value : f z = P z + Q z
  neg_value : f (-z) = -P z + Q z

structure RegularPair (f : E → ℝ) (W : Submodule ℝ E) (z : E)
    (K : E → ℝ) (P Q : Form E) : Prop extends PairJet f z K P Q where
  pos_zero : f z = 0 → ∀ w ∈ W, P w + Q w = 0
  neg_zero : f (-z) = 0 → ∀ w ∈ W, P w - Q w = 0

variable {f g K H : E → ℝ} {W : Submodule ℝ E} {P Q R L : Form E} {z : E}

namespace JetCore

theorem on_subspace (hc : JetCore f W K P) {w : E} (hw : w ∈ W) : K w = 0 := by
  simpa [hc.shallow.at_zero] using hc.invariant 0 w hw

theorem of_even (hc : JetCore f W K P) (he : ∀ u, f (-u) = f u) : P = 0 := by
  ext u
  have h := hc.odd u
  rw [he] at h
  rw [LinearMap.zero_apply]
  linarith

theorem add (hc : JetCore f W K P) (hd : JetCore g W H R) :
    JetCore (fun x => f x + g x) W (fun u => K u + H u) (P + R) := by
  refine ⟨hc.shallow.add hd.shallow, fun u => ?_, fun u w hw => ?_, fun u => ?_⟩
  · rw [hc.even, hd.even]
  · rw [hc.invariant u w hw, hd.invariant u w hw]
  · rw [LinearMap.add_apply]
    linarith [hc.odd u, hd.odd u]

theorem mul (hc : JetCore f W K P) (a : ℝ) :
    JetCore (fun x => a * f x) W (fun u => a * K u) (a • P) := by
  refine ⟨hc.shallow.mul a, fun u => ?_, fun u w hw => ?_, fun u => ?_⟩
  · rw [hc.even]
  · rw [hc.invariant u w hw]
  · rw [LinearMap.smul_apply, smul_eq_mul, ← mul_sub, hc.odd]
    ring

end JetCore

namespace PairJet

theorem add (hf : PairJet f z K P Q) (hg : PairJet g z H R L) :
    PairJet (fun x => f x + g x) z (fun u => K u + H u) (P + R) (Q + L) := by
  constructor
  · convert hf.pos.add hg.pos using 1
    funext u
    simp only [LinearMap.add_apply]
    ring
  · convert hf.neg.add hg.neg using 1
    funext u
    simp only [LinearMap.add_apply]
    ring
  · rw [hf.pos_value, hg.pos_value, LinearMap.add_apply, LinearMap.add_apply]
    ring
  · rw [hf.neg_value, hg.neg_value, LinearMap.add_apply, LinearMap.add_apply]
    ring

theorem mul (hf : PairJet f z K P Q) (a : ℝ) :
    PairJet (fun x => a * f x) z (fun u => a * K u) (a • P) (a • Q) := by
  constructor
  · simpa only [LinearMap.smul_apply, smul_eq_mul, mul_add] using hf.pos.mul a
  · simpa only [LinearMap.smul_apply, smul_eq_mul, mul_add, mul_sub] using hf.neg.mul a
  · rw [hf.pos_value]
    simp only [LinearMap.smul_apply, smul_eq_mul, mul_add]
  · rw [hf.neg_value]
    simp only [LinearMap.smul_apply, smul_eq_mul, mul_add, mul_neg]

theorem lin (l : Form E) : PairJet (fun x => l x) z (fun _ => 0) l 0 := by
  constructor
  · simpa using Jet.lin (z := z) l
  · simpa using Jet.lin (z := -z) l
  · simp
  · simp

theorem ridge_zero (h : P z = 0) :
    PairJet (fun x => |P x|) z (fun u => |P u|) 0 0 := by
  constructor
  · simpa using (Jet.lin (z := z) P).abs_of_zero h
  · simpa using (Jet.lin (z := -z) P).abs_of_zero (by simp [h])
  · simp [h]
  · simp [h]

theorem ridge_pos (h : 0 < P z) :
    PairJet (fun x => |P x|) z (fun _ => 0) 0 P := by
  constructor
  · simpa using (Jet.lin (z := z) P).abs_of_pos h
  · simpa using (Jet.lin (z := -z) P).abs_of_neg (by simpa using h)
  · simp [abs_of_nonneg h.le]
  · simp [abs_of_nonneg h.le]

theorem ridge_neg (h : P z < 0) :
    PairJet (fun x => |P x|) z (fun _ => 0) 0 (-P) := by
  constructor
  · simpa using (Jet.lin (z := z) P).abs_of_neg h
  · simpa using (Jet.lin (z := -z) P).abs_of_pos (by simpa using h)
  · simp [abs_of_nonpos h.le]
  · simp [abs_of_nonpos h.le]

end PairJet

namespace Shallow

/-- Only finitely many Q can occur. Keeping this finite list allows us
to remove all accidental zeros of the local linear parts. -/
theorem pair_cover (hf : Shallow f) (W : Submodule ℝ E) :
    ∃ (K : E → ℝ) (P : Form E) (S T : Finset (Form E)), JetCore f W K P ∧
      ∀ z, GeneralPoint W S z → ∃ Q ∈ T, PairJet f z K P Q := by
  classical
  induction hf with
  | lin l =>
    refine ⟨fun _ => 0, l, ∅, {0}, ⟨zero, fun _ => rfl, fun _ _ _ => rfl, ?_⟩,
      fun _ _ => ⟨0, mem_singleton_self _, PairJet.lin l⟩⟩
    intro u
    rw [map_neg]
    ring
  | ridge l =>
    by_cases h : ∀ w ∈ W, l w = 0
    · refine ⟨fun u => |l u|, 0, ∅, {0}, ⟨ridge l, fun _ => by simp, ?_, fun _ => by simp⟩,
        fun z hz => ⟨0, mem_singleton_self _, PairJet.ridge_zero (h z hz.mem)⟩⟩
      intro u w hw
      rw [map_add, h w hw, add_zero]
    · refine ⟨fun _ => 0, 0, {l}, {l, -l},
        ⟨zero, fun _ => rfl, fun _ _ _ => rfl, fun _ => by simp⟩, fun z hz => ?_⟩
      have hn : l z ≠ 0 := fun he => h (hz.regular l (mem_singleton_self _) he)
      rcases hn.lt_or_gt with hn | hn
      · exact ⟨-l, by simp, PairJet.ridge_neg hn⟩
      · exact ⟨l, by simp, PairJet.ridge_pos hn⟩
  | add _ _ ih ig =>
    obtain ⟨K, P, S, T, hc, hd⟩ := ih
    obtain ⟨H, R, A, B, he, hg⟩ := ig
    refine ⟨_, _, S ∪ A, (T ×ˢ B).image (fun p => p.1 + p.2), hc.add he, fun z hz => ?_⟩
    obtain ⟨Q, hQ, hq⟩ := hd z (hz.mono subset_union_left)
    obtain ⟨L, hL, hl⟩ := hg z (hz.mono subset_union_right)
    exact ⟨Q + L, mem_image.mpr ⟨(Q, L), mem_product.mpr ⟨hQ, hL⟩, rfl⟩, hq.add hl⟩
  | mul a _ ih =>
    obtain ⟨K, P, S, T, hc, hd⟩ := ih
    refine ⟨_, _, S, T.image (fun q => a • q), hc.mul a, fun z hz => ?_⟩
    obtain ⟨Q, hQ, hq⟩ := hd z hz
    exact ⟨_, mem_image_of_mem _ hQ, hq.mul a⟩

theorem generic_pair (hf : Shallow f) (W : Submodule ℝ E) :
    ∃ (K : E → ℝ) (P : Form E) (S : Finset (Form E)), JetCore f W K P ∧
      ∀ z, GeneralPoint W S z → ∃ Q, RegularPair f W z K P Q := by
  classical
  obtain ⟨K, P, S, T, hc, hd⟩ := hf.pair_cover W
  refine ⟨K, P, S ∪ (T.image (fun q => P + q) ∪ T.image (fun q => P - q)), hc,
    fun z hz => ?_⟩
  obtain ⟨Q, hQ, hq⟩ := hd z (hz.mono subset_union_left)
  refine ⟨Q, hq, fun h w hw => ?_, fun h w hw => ?_⟩
  · have hm := mem_union_right S (mem_union_left (T.image (fun q => P - q))
      (mem_image_of_mem (fun q => P + q) hQ))
    exact hz.regular (P + Q) hm (hq.pos_value.symm.trans h) w hw
  · have hm := mem_union_right S (mem_union_right (T.image (fun q => P + q))
      (mem_image_of_mem (fun q => P - q) hQ))
    apply hz.regular (P - Q) hm _ w hw
    rw [LinearMap.sub_apply]
    linarith [hq.neg_value]

theorem jet_pair (hf : Shallow f) (z : E) :
    ∃ (K : E → ℝ) (P Q : Form E), JetCore f (ℝ ∙ z) K P ∧ RegularPair f (ℝ ∙ z) z K P Q := by
  obtain ⟨K, P, S, hc, hd⟩ := hf.generic_pair (ℝ ∙ z)
  obtain ⟨Q, hq⟩ := hd z (GeneralPoint.line S z)
  exact ⟨K, P, Q, hc, hq⟩

theorem generic_pair_family {ι : Type} [Fintype ι] {F : ι → E → ℝ}
    (hf : ∀ i, Shallow (F i)) (W : Submodule ℝ E) :
    ∃ (K : ι → E → ℝ) (P : ι → Form E) (S : Finset (Form E)), ∀ i,
      JetCore (F i) W (K i) (P i) ∧
      ∀ z, GeneralPoint W S z → ∃ Q, RegularPair (F i) W z (K i) (P i) Q := by
  classical
  choose K P S h using fun i => (hf i).generic_pair W
  refine ⟨K, P, univ.biUnion S, fun i => ⟨(h i).1, fun z hz => (h i).2 z (hz.mono ?_)⟩⟩
  exact fun l hl => mem_biUnion.mpr ⟨i, mem_univ i, hl⟩

end Shallow
end Pair
end MaxFive
end
end

/- JetPeak -/
section
noncomputable section
open Finset Filter
open scoped Topology

namespace MaxFive

section FinitePeak
variable {ι : Type} [Fintype ι] [Nonempty ι]

def fullPeak (x : ι → ℝ) := univ.sup' univ_nonempty x

def winners (z : ι → ℝ) := univ.filter (fun i => z i = fullPeak z)

lemma mem_winners {z : ι → ℝ} {i : ι} : i ∈ winners z ↔ z i = fullPeak z := by
  simp [winners]

lemma fullPeak_ge (x : ι → ℝ) (i : ι) : x i ≤ fullPeak x := le_sup' x (mem_univ i)

lemma fullPeak_eq {x : ι → ℝ} {i : ι} (h : ∀ j, x j ≤ x i) : fullPeak x = x i :=
  le_antisymm (sup'_le _ _ fun j _ => h j) (fullPeak_ge x i)

lemma winners_nonempty (z : ι → ℝ) : (winners z).Nonempty := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty z
  exact ⟨i, mem_winners.mpr hi.symm⟩

def peakJet (z u : ι → ℝ) := (winners z).sup' (winners_nonempty z) u

lemma peakJet_ge {z : ι → ℝ} {i : ι} (h : z i = fullPeak z) (u : ι → ℝ) :
    u i ≤ peakJet z u := le_sup' u (mem_winners.mpr h)

lemma peakJet_le {z u : ι → ℝ} {r : ℝ} (h : ∀ i, z i = fullPeak z → u i ≤ r) :
    peakJet z u ≤ r := sup'_le _ _ fun i hi => h i (mem_winners.mp hi)

lemma peakJet_at (z u : ι → ℝ) : ∃ i, z i = fullPeak z ∧ peakJet z u = u i := by
  obtain ⟨i, hi, h⟩ := exists_mem_eq_sup' (winners_nonempty z) u
  exact ⟨i, mem_winners.mp hi, h⟩

lemma peakJet_hom (z u : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    peakJet z (t • u) = t * peakJet z u := by
  obtain ⟨i, hi, h⟩ := peakJet_at z u
  apply le_antisymm (peakJet_le fun j hj => mul_le_mul_of_nonneg_left (peakJet_ge hj u) ht)
  rw [h]
  exact peakJet_ge hi (t • u)

/-- A strict gap at the base point persists locally. -/
theorem winners_near (z : ι → ℝ) : ∀ᶠ x in 𝓝 z, winners x ⊆ winners z := by
  obtain ⟨i, hi⟩ := winners_nonempty z
  have h : ∀ᶠ x in 𝓝 z, ∀ j, j ∈ winners x → j ∈ winners z := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j ∈ winners z
    · exact Eventually.of_forall fun _ _ => hj
    have hlt : z j < z i := by
      rw [mem_winners.mp hi]
      exact lt_of_le_of_ne (fullPeak_ge z j) (fun he => hj (mem_winners.mpr he))
    filter_upwards [((continuous_apply j).continuousAt (x := z)).eventually_lt
      ((continuous_apply i).continuousAt (x := z)) hlt] with x hx
    intro hw
    exact (hx.not_ge ((fullPeak_ge x i).trans_eq (mem_winners.mp hw).symm)).elim
  exact h.mono fun _ hx _ hj => hx _ hj

theorem fullPeak_local (z : ι → ℝ) :
    ∀ᶠ x in 𝓝 z, fullPeak x = fullPeak z + peakJet z (x - z) := by
  filter_upwards [winners_near z] with x hx
  obtain ⟨i, hi⟩ := winners_nonempty x
  apply le_antisymm
  · have h := peakJet_ge (mem_winners.mp (hx hi)) (x - z)
    rw [Pi.sub_apply, mem_winners.mp (hx hi), mem_winners.mp hi] at h
    linarith
  · obtain ⟨j, hj, h⟩ := peakJet_at z (x - z)
    rw [h, Pi.sub_apply, hj]
    linarith [fullPeak_ge x j]

theorem Jet.full_peak (z : ι → ℝ) : Jet fullPeak z (peakJet z) := by
  intro u
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto (fun t : ℝ => z + t • u) (𝓝[>] 0) (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).add (ht.smul (tendsto_const_nhds (x := u)))
  filter_upwards [hr.eventually (fullPeak_local z), eventually_mem_nhdsWithin] with t h hp
  rw [h, add_sub_cancel_left, peakJet_hom z u (le_of_lt (show 0 < t from hp))]

variable {z : ι → ℝ} {i j k : ι}

theorem peakJet_one (hlt : ∀ l, l ≠ i → z l < z i) :
    peakJet z = (fun u => u i) := by
  have hi : z i = fullPeak z := (fullPeak_eq fun l => by
    by_cases h : l = i
    · rw [h]
    · exact (hlt l h).le).symm
  funext u
  refine le_antisymm (peakJet_le fun l hl => ?_) (peakJet_ge hi u)
  by_cases h : l = i
  · rw [h]
  · exact ((hlt l h).ne (hl.trans hi.symm)).elim

theorem peakJet_two (he : z i = z j) (hlt : ∀ l, l ≠ i → l ≠ j → z l < z i) :
    peakJet z = (fun u => max (u i) (u j)) := by
  have hi : z i = fullPeak z := (fullPeak_eq fun l => by
    by_cases h : l = i
    · rw [h]
    by_cases h' : l = j
    · rw [h', he]
    exact (hlt l h h').le).symm
  funext u
  refine le_antisymm (peakJet_le fun l hl => ?_)
    (max_le (peakJet_ge hi u) (peakJet_ge (he.symm.trans hi) u))
  by_cases h : l = i
  · rw [h]; exact le_max_left _ _
  by_cases h' : l = j
  · rw [h']; exact le_max_right _ _
  exact ((hlt l h h').ne (hl.trans hi.symm)).elim

theorem peakJet_three (he : z i = z j) (he' : z i = z k)
    (hlt : ∀ l, l ≠ i → l ≠ j → l ≠ k → z l < z i) :
    peakJet z = (fun u => max (max (u i) (u j)) (u k)) := by
  have hi : z i = fullPeak z := (fullPeak_eq fun l => by
    by_cases h : l = i
    · rw [h]
    by_cases h' : l = j
    · rw [h', he]
    by_cases h'' : l = k
    · rw [h'', he']
    exact (hlt l h h' h'').le).symm
  funext u
  refine le_antisymm (peakJet_le fun l hl => ?_)
    (max_le (max_le (peakJet_ge hi u) (peakJet_ge (he.symm.trans hi) u))
      (peakJet_ge (he'.symm.trans hi) u))
  by_cases h : l = i
  · rw [h]; exact (le_max_left _ _).trans (le_max_left _ _)
  by_cases h' : l = j
  · rw [h']; exact (le_max_right _ _).trans (le_max_left _ _)
  by_cases h'' : l = k
  · rw [h'']; exact le_max_right _ _
  exact ((hlt l h h' h'').ne (hl.trans hi.symm)).elim

end FinitePeak

theorem Jet.peak5 (z : X) : Jet peak5 z (peakJet z) := Jet.full_peak z

theorem Jet.peak5_one {z : X} {i : Fin 5} (hlt : ∀ l, l ≠ i → z l < z i) :
    Jet MaxFive.peak5 z (fun u => u i) := by
  rw [← peakJet_one hlt]
  exact Jet.peak5 z

theorem Jet.peak5_two {z : X} {i j : Fin 5} (he : z i = z j)
    (hlt : ∀ l, l ≠ i → l ≠ j → z l < z i) :
    Jet MaxFive.peak5 z (fun u => max (u i) (u j)) := by
  rw [← peakJet_two he hlt]
  exact Jet.peak5 z

theorem Jet.peak5_three {z : X} {i j k : Fin 5} (he : z i = z j) (he' : z i = z k)
    (hlt : ∀ l, l ≠ i → l ≠ j → l ≠ k → z l < z i) :
    Jet MaxFive.peak5 z (fun u => max (max (u i) (u j)) (u k)) := by
  rw [← peakJet_three he he' hlt]
  exact Jet.peak5 z

section Translation
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable {f D : E → ℝ} {z w : E} {c : ℝ}

theorem Jet.shift (hf : Jet f z D) (h : ∀ x, f (x + w) = f x + c) :
    Jet f (z + w) D := by
  intro u
  filter_upwards [hf u] with t ht
  rw [add_right_comm z w, h, h z, ht, add_right_comm]

theorem Jet.germ_comp (hf : Jet f z D) (L : F →ₗ[ℝ] E) :
    Jet (fun y => f (z + L y)) 0 (fun v => D (L v)) := by
  intro v
  simpa only [map_zero, add_zero, zero_add, map_smul] using hf (L v)

theorem Jet.shift_dir (hf : Jet f z D) (h : ∀ x t, f (x + t • w) = f x + t * c)
    (u : E) (s : ℝ) : D (u + s • w) = D u + s * c := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t, ht, h₁, h₂⟩ := (hp.and ((hf (u + s • w)).and (hf u))).exists
  rw [smul_add, smul_smul, ← add_assoc, h, h₂] at h₁
  apply mul_left_cancel₀ ht.ne'
  linarith

end Translation

theorem Invariant.jet {f D : X → ℝ} {z : X} (h : Invariant f) (hf : Jet f z D) :
    Invariant D := by
  intro u s
  simpa using hf.shift_dir (w := unit5) (c := 0) (by simpa [Invariant] using h) u s

theorem Jet.peak5_shift (z : X) (t : ℝ) :
    Jet MaxFive.peak5 (z + t • unit5) (peakJet z) :=
  (Jet.peak5 z).shift (fun x => MaxFive.peak5_shift x t)

theorem peakJet_shift (z : X) (t : ℝ) : peakJet (z + t • unit5) = peakJet z :=
  (Jet.peak5 _).unique (Jet.peak5_shift z t)

theorem peakJet_dir_shift (z u : X) (t : ℝ) :
    peakJet z (u + t • unit5) = peakJet z u + t := by
  simpa using (Jet.peak5 z).shift_dir (w := unit5) (c := 1)
    (fun x r => by rw [peak5_shift, mul_one]) u t

def e5 (i : Fin 5) : X := Pi.single i 1

lemma e5_same (i : Fin 5) : e5 i i = 1 := by simp [e5]

lemma e5_other {i j : Fin 5} (h : j ≠ i) : e5 i j = 0 := by simp [e5, h]

def drop5 (i : Fin 5) : X →ₗ[ℝ] (Fin 4 → ℝ) :=
  LinearMap.pi fun j => LinearMap.proj (i.succAbove j)

def insert5 (i : Fin 5) : (Fin 4 → ℝ) →ₗ[ℝ] X where
  toFun x := i.insertNth (α := fun _ => ℝ) 0 x
  map_add' x y := by
    ext j
    rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩ <;> simp
  map_smul' a x := by
    ext j
    rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩ <;> simp

lemma drop5_apply (i : Fin 5) (x : X) (j : Fin 4) :
    drop5 i x j = x (i.succAbove j) := rfl

lemma insert5_same (i : Fin 5) (x : Fin 4 → ℝ) : insert5 i x i = 0 :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) i 0 x

lemma insert5_other (i : Fin 5) (x : Fin 4 → ℝ) (j : Fin 4) :
    insert5 i x (i.succAbove j) = x j :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i 0 x j

lemma drop5_insert5 (i : Fin 5) (x : Fin 4 → ℝ) : drop5 i (insert5 i x) = x :=
  funext (insert5_other i x)

lemma insert5_drop5 (i : Fin 5) (x : X) : insert5 i (drop5 i x) = x - x i • e5 i := by
  ext j
  rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
  · simp [insert5_same, e5_same]
  · simp [insert5_other, drop5_apply, e5_other (i.succAbove_ne k)]

lemma drop5_e (i : Fin 5) : drop5 i (e5 i) = 0 :=
  funext fun j => e5_other (i.succAbove_ne j)

lemma drop5_unit (i : Fin 5) : drop5 i unit5 = (fun _ => 1) := rfl

lemma insert5_unit (i : Fin 5) : insert5 i (fun _ => 1) = unit5 - e5 i := by
  rw [← drop5_unit i, insert5_drop5, show unit5 i = 1 from rfl, one_smul]

theorem peak5_e (i : Fin 5) : peak5 (e5 i) = 1 := by
  rw [← e5_same i]
  apply peak5_eq
  intro j
  by_cases h : j = i
  · rw [h]
  rw [e5_other h, e5_same]
  exact zero_le_one

theorem peak5_neg_e (i : Fin 5) : peak5 (-e5 i) = 0 := by
  have h : (-e5 i) (i.succAbove 0) = 0 := by simp [e5_other (i.succAbove_ne 0)]
  refine (peak5_eq (i := i.succAbove 0) ?_).trans h
  intro j
  rw [h, Pi.neg_apply]
  by_cases he : j = i
  · rw [he, e5_same]; norm_num
  rw [e5_other he, neg_zero]

theorem Jet.peak5_e (i : Fin 5) : Jet MaxFive.peak5 (e5 i) (fun u => u i) :=
  Jet.peak5_one (fun _ h => by rw [e5_other h, e5_same]; exact zero_lt_one)

theorem peakJet_neg_e (i : Fin 5) : peakJet (-e5 i) = (fun u => fullPeak (drop5 i u)) := by
  have he : fullPeak (-e5 i) = 0 := peak5_neg_e i
  funext u
  refine le_antisymm (peakJet_le fun j hj => ?_) (sup'_le _ _ fun k _ => ?_)
  · rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
    · rw [he, Pi.neg_apply, e5_same] at hj
      norm_num at hj
    · exact fullPeak_ge (drop5 i u) k
  · exact peakJet_ge (i := i.succAbove k) (by rw [he, Pi.neg_apply,
      e5_other (i.succAbove_ne k), neg_zero]) u

theorem Jet.peak5_neg_e (i : Fin 5) :
    Jet MaxFive.peak5 (-e5 i) (fun u => fullPeak (drop5 i u)) := by
  rw [← peakJet_neg_e]
  exact Jet.peak5 _

theorem Jet.peak5_e_shift (i : Fin 5) (t : ℝ) :
    Jet MaxFive.peak5 (e5 i + t • unit5) (fun u => u i) :=
  (Jet.peak5_e i).shift fun x => MaxFive.peak5_shift x t

theorem Jet.peak5_neg_e_shift (i : Fin 5) (t : ℝ) :
    Jet MaxFive.peak5 (-e5 i + t • unit5) (fun u => fullPeak (drop5 i u)) :=
  (Jet.peak5_neg_e i).shift fun x => MaxFive.peak5_shift x t

theorem Jet.peak5_e_insert (i : Fin 5) :
    Jet (fun x => MaxFive.peak5 (e5 i + insert5 i x)) 0 (fun _ => 0) := by
  simpa only [insert5_same] using (Jet.peak5_e i).germ_comp (insert5 i)

theorem Jet.peak5_neg_e_insert (i : Fin 5) :
    Jet (fun x => MaxFive.peak5 (-e5 i + insert5 i x)) 0 fullPeak := by
  simpa only [drop5_insert5] using (Jet.peak5_neg_e i).germ_comp (insert5 i)

end MaxFive
end
end

/- JetPeakGerm -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive
section Germ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g D G : E → ℝ} {z : E}

theorem Jet.le_of_local (hf : Jet f z D) (hg : Jet g z G)
    (he : f z = g z) (h : ∀ᶠ x in 𝓝 z, f x ≤ g x) (u : E) : D u ≤ G u := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto (fun t : ℝ => z + t • u) (𝓝[>] 0) (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).add (ht.smul (tendsto_const_nhds (x := u)))
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t, h₀, h₁, h₂, h₃⟩ := (hp.and ((hf u).and ((hg u).and (hr.eventually h)))).exists
  rw [h₁, h₂, he] at h₃
  exact le_of_mul_le_mul_left (le_of_add_le_add_left h₃) h₀

theorem Jet.of_local (h : ∀ᶠ x in 𝓝 z, f x = f z + D (x - z))
    (hom : ∀ {t : ℝ}, 0 ≤ t → ∀ u, D (t • u) = t * D u) : Jet f z D := by
  intro u
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto (fun t : ℝ => z + t • u) (𝓝[>] 0) (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).add (ht.smul (tendsto_const_nhds (x := u)))
  filter_upwards [hr.eventually h, eventually_mem_nhdsWithin] with t he hp
  rw [he, add_sub_cancel_left, hom (le_of_lt (show 0 < t from hp))]

variable [FiniteDimensional ℝ E]

/-- For a finite sum of ridges the raywise formula is uniform near the base point. -/
theorem Shallow.jet_local (hf : Shallow f) (hd : Jet f z D) :
    ∀ᶠ x in 𝓝 z, f x = f z + D (x - z) := by
  induction hf generalizing D with
  | lin l =>
    rw [hd.unique (Jet.lin l)]
    exact Eventually.of_forall fun x => by simp
  | ridge l =>
    have hc := l.continuous_of_finiteDimensional.continuousAt (x := z)
    rcases lt_trichotomy (l z) 0 with h | h | h
    · rw [hd.unique ((Jet.lin l).abs_of_neg h)]
      filter_upwards [hc.eventually (eventually_lt_nhds h)] with x hx
      rw [abs_of_nonpos hx.le, abs_of_nonpos h.le, map_sub]
      ring
    · rw [hd.unique ((Jet.lin l).abs_of_zero h)]
      exact Eventually.of_forall fun x => by simp [h]
    · rw [hd.unique ((Jet.lin l).abs_of_pos h)]
      filter_upwards [hc.eventually (eventually_gt_nhds h)] with x hx
      rw [abs_of_nonneg hx.le, abs_of_nonneg h.le, map_sub]
      ring
  | add ha hb ih ig =>
    obtain ⟨_, hj, _⟩ := ha.jet z
    obtain ⟨_, hk, _⟩ := hb.jet z
    rw [hd.unique (hj.add hk)]
    filter_upwards [ih hj, ig hk] with x hx hy
    rw [hx, hy]
    ring
  | mul a ha ih =>
    obtain ⟨_, hj, _⟩ := ha.jet z
    rw [hd.unique (hj.mul a)]
    filter_upwards [ih hj] with x hx
    rw [hx, mul_add]

theorem Shallow.jet_local_zero (hf : Shallow f) (hd : Jet f z D) :
    ∀ᶠ u in 𝓝 (0 : E), f (z + u) = f z + D u := by
  have hr : Tendsto (fun u : E => z + u) (𝓝 0) (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).add (tendsto_id (x := 𝓝 (0 : E)))
  filter_upwards [hr.eventually (hf.jet_local hd)] with u hu
  rwa [add_sub_cancel_left] at hu

theorem Shallow.jet_local_iff (hf : Shallow f) (hg : Shallow g) (hd : Jet f z D)
    (hh : Jet g z G) : (f =ᶠ[𝓝 z] g) ↔ f z = g z ∧ D = G := by
  constructor
  · exact fun h => ⟨h.eq_of_nhds, (hd.congr h).unique hh⟩
  rintro ⟨h, rfl⟩
  filter_upwards [hf.jet_local hd, hg.jet_local hh] with x hx hy
  rw [hx, hy, h]

variable {W : Submodule ℝ E} {K : E → ℝ} {P Q : Form E}

theorem PairJet.local_pos (hp : PairJet f z K P Q) (hf : Shallow f)
    (hc : JetCore f W K P) (hz : z ∈ W) :
    ∀ᶠ x in 𝓝 z, f x = K x + P x + Q x := by
  filter_upwards [hf.jet_local hp.pos] with x hx
  rw [hx, hp.pos_value, map_sub, map_sub, sub_eq_add_neg, hc.invariant x (-z) (W.neg_mem hz)]
  ring

theorem PairJet.local_neg (hp : PairJet f z K P Q) (hf : Shallow f)
    (hc : JetCore f W K P) (hz : z ∈ W) :
    ∀ᶠ x in 𝓝 (-z), f x = K x + P x - Q x := by
  filter_upwards [hf.jet_local hp.neg] with x hx
  rw [hx, hp.neg_value, map_sub, map_sub, sub_neg_eq_add, hc.invariant x z hz, map_neg, map_neg]
  ring

end Germ

section Unique
variable {E : Type} [AddCommGroup E] [Module ℝ E] {f K H : E → ℝ}
variable {W V : Submodule ℝ E} {P Q R L : Form E} {z : E}

theorem JetCore.odd_unique (hc : JetCore f W K P) (hd : JetCore f V H R) : P = R := by
  ext u
  linarith [hc.odd u, hd.odd u]

theorem PairJet.unique (hp : PairJet f z K P Q) (hq : PairJet f z H R L)
    (hc : JetCore f W K P) (hd : JetCore f V H R) : K = H ∧ P = R ∧ Q = L := by
  have he (u : E) : K u + P u + Q u = H u + R u + L u :=
    congrFun (hp.pos.unique hq.pos) u
  have ho := hc.odd_unique hd
  have hk : K = H := by
    funext u
    have h := he (-u)
    rw [hc.even, hd.even, map_neg, map_neg, map_neg, map_neg] at h
    linarith [he u]
  refine ⟨hk, ho, ?_⟩
  ext u
  have h := he u
  rw [hk, ho] at h
  exact add_left_cancel h

end Unique
end MaxFive
end
end

/- HorizontalGerm -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.Horizontal

variable {α β r k ℓ : ℝ} {E : Plane → ℝ}

theorem seam_large (ha : -1 < α-β) (hb : α-β < 1)
    (hk : 0 < k) (hE : Shallow E) (h : Fits α β r k ℓ E)
    (u : Plane) (hu : 0 < u 0) :
    ∀ᶠ R : ℝ in atTop, E (R • axis + u) = u 1 + u 2 := by
  let d := (u 1 + u 2) / u 0
  let s := fun R : ℝ => (R + u 1) / u 0
  have ht : Tendsto s atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b*u 0-u 1)] with R hR
    exact (le_div_iff₀ hu).mpr (by linarith only [hR])
  filter_upwards [ht.eventually (seam_of_diff ha hb hk hE h d)] with R hR
  have he : R • axis + u = u 0 • ![1,s R,d-s R] := by
    funext i
    fin_cases i
    · simp [axis]
    · simp [axis,s]
      field_simp
    · simp [axis,s,d]
      field_simp
      ring
  rw [he, hE.hom hu.le, hR]
  exact mul_div_cancel₀ _ hu.ne'

/-- Exact linear growth of a shallow function along a translated ray. -/
theorem jet_large {F : Type} [AddCommGroup F] [Module ℝ F]
    {f D : F → ℝ} {z : F} (hf : Shallow f) (hj : Jet f z D) (u : F) :
    ∀ᶠ R : ℝ in atTop, f (R • z + u) = R * f z + D u := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
      tendsto_inv_atTop_nhdsGT_zero.eventually (hj u)] with R hR hu
  have he : R • z + u = R • (z + R⁻¹ • u) := by
    rw [smul_add,smul_inv_smul₀ hR.ne']
  rw [he,hf.hom hR.le,hu,mul_add,mul_inv_cancel_left₀ hR.ne']

theorem seam_zero_of_diff (ha : -1 < α-β) (hb : α-β < 1)
    (hk : 0 < k) (hE : Shallow E) (h : Fits α β r k ℓ E) : E axis = 0 := by
  obtain ⟨D,hj,_⟩ := hE.jet axis
  have hu : 0 < origin 0 := by norm_num [origin]
  obtain ⟨b,hb'⟩ := eventually_atTop.1 ((seam_large ha hb hk hE h origin hu).and
    (jet_large hE hj origin))
  obtain ⟨h₁,h₂⟩ := hb' b le_rfl
  obtain ⟨h₃,h₄⟩ := hb' (b+1) (by linarith)
  linarith only [h₁,h₂,h₃,h₄]

def mirror : Plane →ₗ[ℝ] Plane := LinearMap.pi fun i => ![-coord 0,coord 1,coord 2] i

theorem mirror_axis : mirror axis = axis := by
  funext i
  fin_cases i
  · change -(0:ℝ) = 0
    simp
  · rfl
  · rfl

private theorem mirror_fits (h : Fits α β r k ℓ E) (he : ∀ x, E (-x) = E x) :
    Fits (-α) (-β) r k ℓ (fun x => E (mirror x)) := by
  intro s t
  have hm : mirror ![1,s,t] = -(![1,-s,-t] : Plane) := by
    funext i
    fin_cases i
    · rfl
    · exact (neg_neg s).symm
    · exact (neg_neg t).symm
  change value (-α) (-β) r s t = ℓ + psi (E (mirror ![1,s,t])) k
  rw [hm,he,← h]
  simp [value]

theorem seam_jet_of_diff (ha : -1 < α-β) (hb : α-β < 1)
    (hk : 0 < k) (hE : Shallow E) (h : Fits α β r k ℓ E) (he : ∀ x, E (-x) = E x) :
    Jet E axis (fun x => x 1 + x 2) := by
  have hz := seam_zero_of_diff ha hb hk hE h
  obtain ⟨D,hj,hD⟩ := hE.jet axis
  have htail (u : Plane) (hu : u 0 ≠ 0) :
      ∀ᶠ R : ℝ in atTop, E (R • axis + u) = u 1 + u 2 := by
    rcases lt_or_gt_of_ne hu with hn | hp
    · have hu₀ : 0 < mirror u 0 := neg_pos.mpr hn
      have hm := seam_large (by linarith : -1 < -α - -β) (by linarith) hk
        (hE.comp mirror) (mirror_fits h he) (mirror u) hu₀
      have hmu : mirror (mirror u) = u := by
        funext i
        fin_cases i
        · exact neg_neg (u 0)
        · rfl
        · rfl
      filter_upwards [hm] with R hR
      rw [map_add,map_smul,mirror_axis,hmu] at hR
      exact hR
    · exact seam_large ha hb hk hE h u hp
  have hd (u : Plane) (hu : u 0 ≠ 0) : D u = u 1 + u 2 := by
    obtain ⟨R,h₁,h₂⟩ := ((jet_large hE hj u).and (htail u hu)).exists
    rwa [h₂,hz,mul_zero,zero_add,eq_comm] at h₁
  have hall : D = (fun x => x 1 + x 2) := by
    funext u
    by_cases hu : u 0 = 0
    · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      have hr : Tendsto (fun t : ℝ => u + t • origin) (𝓝[>] 0) (𝓝 u) := by
        simpa using (tendsto_const_nhds (x := u)).add (ht.smul (tendsto_const_nhds (x := origin)))
      have hc : IsClosed {x : Plane | D x = x 1 + x 2} :=
        isClosed_eq hD.cont ((continuous_apply 1).add (continuous_apply 2))
      apply hc.mem_of_tendsto hr
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      exact hd _ (by simp [origin,hu,(show 0 < t from ht).ne'])
    exact hd u hu
  exact hall ▸ hj

theorem seam_jet (ha : 0 ≤ α) (hb : 0 ≤ β) (ha' : α < 1) (hb' : β < 1)
    (hk : 0 < k) (hE : Shallow E) (h : Fits α β r k ℓ E) (he : ∀ x, E (-x) = E x) :
    Jet E axis (fun x => x 1 + x 2) :=
  seam_jet_of_diff (by linarith) (by linarith) hk hE h he

theorem seam_local_of_diff (ha : -1 < α-β) (hb : α-β < 1)
    (hk : 0 < k) (hE : Shallow E) (h : Fits α β r k ℓ E) (he : ∀ x, E (-x) = E x) :
    ∀ᶠ x in 𝓝 axis, E x = x 1 + x 2 := by
  have hj := seam_jet_of_diff ha hb hk hE h he
  have hz := seam_zero_of_diff ha hb hk hE h
  filter_upwards [hE.jet_local hj] with x hx
  rw [hx,hz]
  simp [axis]

theorem seam_local (ha : 0 ≤ α) (hb : 0 ≤ β) (ha' : α < 1) (hb' : β < 1)
    (hk : 0 < k) (hE : Shallow E) (h : Fits α β r k ℓ E) (he : ∀ x, E (-x) = E x) :
    ∀ᶠ x in 𝓝 axis, E x = x 1 + x 2 :=
  seam_local_of_diff (by linarith) (by linarith) hk hE h he

end MaxFive.Horizontal
end
end

/- ClipChartSlice -/
section
noncomputable section
namespace MaxFive.ClipChart

variable {o : OddData} {m : Single}

def plane (C : Chart o) (r : ℝ) : Horizontal.Plane →ₗ[ℝ] X :=
  C.xLin 0 (Horizontal.coord 0) (Horizontal.coord 1) (Horizontal.coord 2)
    (r • Horizontal.coord 0)

lemma plane_apply (C : Chart o) (r : ℝ) (y : Horizontal.Plane) :
    plane C r y = C.x 0 (y 0) (y 1) (y 2) (r * y 0) := rfl

def point (C : Chart o) := C.x 0 0 1 (-1) 0

lemma plane_axis (C : Chart o) (r : ℝ) : plane C r Horizontal.axis = point C := by
  change C.x 0 0 1 (-1) (r * 0) = _
  rw [mul_zero]
  rfl

def slice (C : Chart o) (g : Gate) (r : ℝ) (y : Horizontal.Plane) := g.E (plane C r y)

lemma slice_one (C : Chart o) (g : Gate) (r s t : ℝ) :
    slice C g r ![1,s,t] = g.E (C.x 0 1 s t r) := by
  change g.E (C.x 0 1 s t (r * 1)) = _
  rw [mul_one]

lemma fitsU (C : Chart m.oddData) (U : Axis C m.u m.v) :
    Horizontal.Fits C.α C.β U.r (atSlope C m.u U.r)
      (m.center C.D + U.r * m.center C.Z) (slice C m.u U.r) := by
  intro s t
  have hv : m.v.half (C.x 0 1 s t U.r) = 0 := by
    rw [C.halfV,one_mul]
    exact U.cross
  have h := m.odd_u _ hv
  rw [C.peak_x,C.peak_neg_x,C.center_x,C.halfU] at h
  simp only [neg_zero,zero_add,mul_zero,one_mul] at h
  rw [slice_one]
  exact h

lemma fitsV (C : Chart m.oddData) (V : Axis C m.v m.u) :
    Horizontal.Fits C.α C.β V.r (atSlope C m.v V.r)
      (m.center C.D + V.r * m.center C.Z) (slice C m.v V.r) := by
  intro s t
  have hu : m.u.half (C.x 0 1 s t V.r) = 0 := by
    rw [C.halfU,one_mul]
    exact V.cross
  have h := m.odd_v _ hu
  rw [C.peak_x,C.peak_neg_x,C.center_x,C.halfV] at h
  simp only [neg_zero,zero_add,mul_zero,one_mul] at h
  rw [slice_one]
  exact h

lemma Axis.data {C : Chart o} {g f : Gate} {ℓ : ℝ} (A : Axis C g f) (reg : C.α < 1)
    (fit : Horizontal.Fits C.α C.β A.r (atSlope C g A.r) ℓ (slice C g A.r)) :
    atSlope C g A.r = 2 ∧ ℓ = 0 ∧ g.E (point C) = 0 ∧
      Jet (slice C g A.r) Horizontal.axis (fun x => x 1 + x 2) := by
  have sh : Shallow (slice C g A.r) := g.E_shallow.comp (plane C A.r)
  have he (x : Horizontal.Plane) : slice C g A.r (-x) = slice C g A.r x := by
    rw [slice,slice,map_neg,g.E_even]
  have hb := C.beta_le_alpha.trans_lt reg
  obtain ⟨hk,hl⟩ := Horizontal.saturated C.alpha_nonneg C.beta_nonneg reg hb A.pos sh fit
  refine ⟨hk,hl,?_,Horizontal.seam_jet C.alpha_nonneg C.beta_nonneg reg hb A.pos sh fit he⟩
  have h := Horizontal.seam_zero_of_diff (by linarith only [C.beta_le_alpha])
    (by linarith only [C.beta_nonneg,reg]) A.pos sh fit
  rw [slice,plane_axis] at h
  exact h

def OneInput.normalized (a : OneInput m) : OneHorizontal m where
  C := a.C
  reg := a.reg
  r := a.U.r
  k := m.v.half a.C.Z
  hk := a.pos
  hu c δ s t z := by
    have h := (a.U.data a.reg (fitsU a.C a.U)).1
    rw [atSlope,a.flat,mul_zero,add_zero] at h
    rw [a.C.halfU,h,a.flat]
    ring
  hv c δ s t z := by
    have h := a.U.cross
    unfold atSlope at h
    rw [a.C.halfV]
    linear_combination δ * h
  hc c δ s t z := by
    have h := (a.U.data a.reg (fitsU a.C a.U)).2.1
    rw [a.C.center_x]
    linear_combination δ * h

end MaxFive.ClipChart
end
end

/- Seam -/
section
noncomputable section
namespace MaxFive

/-- Local data on a strict diagonal where two independent axes meet. -/
structure Seam (m : Single) where
  p : X
  w : Form X
  F : X → ℝ
  G : X → ℝ
  jetU : Jet m.u.E p F
  jetV : Jet m.v.E p G
  EU : m.u.E p = 0
  EV : m.v.E p = 0
  hu : m.u.half p = 0
  hv : m.v.half p = 0
  free : ∀ a b c : ℝ, ∃ x : X, m.u.half x = a ∧ m.v.half x = b ∧ w x = c
  axisU : ∀ x, m.v.half x = 0 → F x = w x
  axisV : ∀ x, m.u.half x = 0 → G x = w x
  pos : ∃ P : Form X, Jet peak5 p (fun x => P x + rel (w x + m.u.half x + m.v.half x))
  neg : ∃ Q : Form X, Jet peak5 (-p) (fun x => Q x + rel (w x - m.u.half x - m.v.half x))

end MaxFive
end
end

/- ClipChartSeam -/
section
noncomputable section
namespace MaxFive.ClipChart

variable {o : OddData} {m : Single}

def entry (C : Chart o) (i : Fin 5) : Form X := LinearMap.proj (C.π i)

def width (C : Chart o) : Form X :=
  (1/2 : ℝ) • ((entry C 0 - entry C 1) + (entry C 2 - entry C 3))

lemma width_x (C : Chart o) (c δ s t z : ℝ) : width C (C.x c δ s t z) = s+t := by
  simp only [width,entry,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.proj_apply,smul_eq_mul,C.x0,C.x1,C.x2,C.x3]
  ring

lemma Axis.deriv {C : Chart o} {g f : Gate} {F : X → ℝ} (A : Axis C g f)
    (hf : ∀ c δ s t z, f.half (C.x c δ s t z) = δ*f.half C.D + z*f.half C.Z)
    (hF : Jet g.E (point C) F)
    (hs : Jet (slice C g A.r) Horizontal.axis (fun x => x 1 + x 2))
    (x : X) (hx : f.half x = 0) : F x = width C x := by
  have hc := Jet.comp (y := Horizontal.axis) (plane C A.r)
    (show Jet g.E (plane C A.r Horizontal.axis) F by rw [plane_axis]; exact hF)
  obtain ⟨c,δ,s,t,z,rfl⟩ := C.x_surjective x
  have hz : z = A.r*δ := by
    apply mul_right_cancel₀ A.nz
    have e := A.cross
    unfold atSlope at e
    rw [hf] at hx
    linear_combination hx - δ * e
  have shift : C.x c δ s t z = plane C A.r ![δ,s,t] + c • unit5 := by
    change C.x c δ s t z = C.x 0 δ s t (A.r * δ) + c • unit5
    rw [hz,C.x_expand,C.x_expand,zero_smul]
    abel
  rw [width_x,shift,g.E_inv.jet hF]
  exact congrFun (hc.unique hs) ![δ,s,t]

lemma free (C : Chart m.oddData) (a b c : ℝ) :
    ∃ x : X, m.u.half x = a ∧ m.v.half x = b ∧ width C x = c := by
  obtain ⟨δ,z,h,k⟩ := C.DZ_values (2*a) (2*b)
  refine ⟨C.x 0 δ c 0 z,?_,?_,by rw [width_x,add_zero]⟩
  · change (1/2 : ℝ) * m.oddData.u (C.x 0 δ c 0 z) = a
    rw [C.u_x,h]
    ring
  · change (1/2 : ℝ) * m.oddData.v (C.x 0 δ c 0 z) = b
    rw [C.v_x,k]
    ring

lemma BothInput.sum (a : BothInput m) (c δ s t z : ℝ) :
    m.u.half (a.C.x c δ s t z) + m.v.half (a.C.x c δ s t z) = 2*δ := by
  have hu := (a.U.data a.reg (fitsU a.C a.U)).1
  have hv := (a.V.data a.reg (fitsV a.C a.V)).1
  have eu := a.U.cross
  have ev := a.V.cross
  have hne : a.U.r ≠ a.V.r := by
    intro h
    rw [h,ev] at hu
    norm_num at hu
  unfold atSlope at hu hv eu ev
  have hz : m.u.half a.C.Z + m.v.half a.C.Z = 0 := by
    apply (mul_eq_zero.mp (show (a.U.r-a.V.r)*(m.u.half a.C.Z + m.v.half a.C.Z) = 0 by
      linear_combination hu + eu - hv - ev)).resolve_left (sub_ne_zero.mpr hne)
  rw [a.C.halfU,a.C.halfV]
  linear_combination δ * hu + δ * eu + (z-δ*a.U.r) * hz

end MaxFive.ClipChart
end
end

/- ClipChartPoint -/
section
noncomputable section
namespace MaxFive.ClipChart

variable {o : OddData} {m : Single}

lemma places (C : Chart o) (i : Fin 5) :
    i = C.π 0 ∨ i = C.π 1 ∨ i = C.π 2 ∨ i = C.π 3 ∨ i = C.π 4 := by
  obtain ⟨k,rfl⟩ := C.π.surjective i
  fin_cases k <;> simp

lemma double {p : X} {i j : Fin 5} (he : p i = p j)
    (hlt : ∀ k, k ≠ i → k ≠ j → p k < p i) :
    peak5 p = p i ∧ p i = p j ∧ Jet peak5 p (fun x => max (x i) (x j)) := by
  refine ⟨peak5_eq ?_,he,Jet.peak5_two he hlt⟩
  intro k
  by_cases h : k = i
  · rw [h]
  by_cases e : k = j
  · rw [e,he]
  exact (hlt k h e).le

lemma high (C : Chart o) (reg : C.α < 1) :
    peak5 (point C) = point C (C.π 3) ∧ point C (C.π 3) = point C (C.π 0) ∧
    Jet peak5 (point C) (fun x => max (x (C.π 3)) (x (C.π 0))) := by
  apply double (by norm_num [point,C.x0,C.x3])
  intro k h₃ h₀
  rcases places C k with e|rfl|rfl|e|rfl
  · exact (h₀ e).elim
  · norm_num [point,C.x1,C.x3]
  · norm_num [point,C.x2,C.x3]
  · exact (h₃ e).elim
  · norm_num [point,C.x4,C.x3]
    linarith only [reg,C.beta_nonneg]

lemma low (C : Chart o) :
    peak5 (-point C) = (-point C) (C.π 1) ∧ (-point C) (C.π 1) = (-point C) (C.π 2) ∧
    Jet peak5 (-point C) (fun x => max (x (C.π 1)) (x (C.π 2))) := by
  apply double (by norm_num [point,C.x1,C.x2])
  intro k h₁ h₂
  rcases places C k with rfl|e|e|rfl|rfl
  · norm_num [point,C.x0,C.x1]
  · exact (h₁ e).elim
  · exact (h₂ e).elim
  · norm_num [point,C.x3,C.x1]
  · norm_num [point,C.x4,C.x1]
    linarith only [C.beta_le_alpha]

lemma ties (C : Chart o) (reg : C.α < 1) (i j : Fin 5) (hne : i ≠ j)
    (he : point C i = point C j) :
    point C i = peak5 (point C) ∨ (-point C) i = peak5 (-point C) := by
  obtain ⟨h,h',_⟩ := high C reg
  obtain ⟨l,l',_⟩ := low C
  have aux (k : Fin 5) (hk : k ≠ C.π 4) :
      point C k = peak5 (point C) ∨ (-point C) k = peak5 (-point C) := by
    rcases places C k with rfl|rfl|rfl|rfl|e
    · exact Or.inl (h.trans h').symm
    · exact Or.inr l.symm
    · exact Or.inr (l.trans l').symm
    · exact Or.inl h.symm
    · exact (hk e).elim
  by_cases hi : i = C.π 4
  · have hj := aux j (fun e => hne (hi.trans e.symm))
    simpa only [Pi.neg_apply,← he] using hj
  exact aux i hi

lemma max_diff (a b : ℝ) : a + rel (b-a) = max a b := by
  rw [rel,← max_add_add_left,add_zero,add_sub_cancel]

lemma BothInput.pos (a : BothInput m) :
    ∃ P : Form X, Jet peak5 (point a.C)
      (fun x => P x + rel (width a.C x + m.u.half x + m.v.half x)) := by
  refine ⟨entry a.C 3,?_⟩
  have h : (fun x => entry a.C 3 x + rel (width a.C x + m.u.half x + m.v.half x)) =
      (fun x : X => max (x (a.C.π 3)) (x (a.C.π 0))) := by
    funext x
    change x (a.C.π 3) + _ = _
    rw [← max_diff]
    obtain ⟨c,δ,s,t,z,rfl⟩ := a.C.x_surjective x
    rw [width_x,add_assoc (s+t),a.sum,a.C.x0,a.C.x3]
    congr 2
    ring
  rw [h]
  exact (high a.C a.reg).2.2

lemma BothInput.neg (a : BothInput m) :
    ∃ Q : Form X, Jet peak5 (-point a.C)
      (fun x => Q x + rel (width a.C x - m.u.half x - m.v.half x)) := by
  refine ⟨entry a.C 1,?_⟩
  have h : (fun x => entry a.C 1 x + rel (width a.C x - m.u.half x - m.v.half x)) =
      (fun x : X => max (x (a.C.π 1)) (x (a.C.π 2))) := by
    funext x
    change x (a.C.π 1) + _ = _
    rw [← max_diff]
    obtain ⟨c,δ,s,t,z,rfl⟩ := a.C.x_surjective x
    rw [width_x,sub_sub,a.sum,a.C.x1,a.C.x2]
    congr 2
    ring
  rw [h]
  exact (low a.C).2.2

end MaxFive.ClipChart
end
end

/- ClipChartSplit -/
section
noncomputable section
namespace MaxFive

theorem ClipChart.BothInput.seam {m : Single} (a : BothInput m) :
    ∃ S : Seam m, S.p = point a.C := by
  obtain ⟨F,hF,_⟩ := m.u.E_shallow.jet (point a.C)
  obtain ⟨G,hG,_⟩ := m.v.E_shallow.jet (point a.C)
  obtain ⟨_,_,u,ju⟩ := a.U.data a.reg (fitsU a.C a.U)
  obtain ⟨_,_,v,jv⟩ := a.V.data a.reg (fitsV a.C a.V)
  have k := (kernel m _).mp (a.C.x_kernel 0 1 (-1))
  exact ⟨⟨point a.C,width a.C,F,G,hF,hG,u,v,k.1,k.2,free a.C,
    a.U.deriv a.C.halfV hF ju,a.V.deriv a.C.halfU hG jv,a.pos,a.neg⟩,rfl⟩

theorem chart_split {m : Single} (C : Chart m.oddData) (reg : C.α < 1) :
    (∃ n : Single, Nonempty (OneHorizontal n)) ∨
    (∃ n : Single, ∃ S : Seam n, ∀ i j : Fin 5, i ≠ j → S.p i = S.p j →
      S.p i = peak5 S.p ∨ (-S.p) i = peak5 (-S.p)) := by
  rcases ClipChart.orient C reg with ⟨n,⟨a⟩⟩|⟨n,⟨a⟩⟩
  · exact Or.inl ⟨n,⟨a.normalized⟩⟩
  · obtain ⟨S,h⟩ := a.seam
    refine Or.inr ⟨n,S,?_⟩
    rw [h]
    exact ClipChart.ties a.C a.reg

end MaxFive
end
end

/- SeamEndChoice -/
section
noncomputable section
open Finset Filter
open scoped Topology
namespace MaxFive.Seam

lemma gate_both_zero {a : Gate} {x : X} (hx : a.g x = 0) (hn : a.g (-x) = 0) :
    a.half x = 0 := by
  rw [a.half_eq, hx, hn, sub_zero, mul_zero, zero_div]

private lemma line_sign (f : X → ℝ) (hf : Continuous f) {x y : X}
    (h : ∀ t : ℝ, f (x + t • (y - x)) ≠ 0) : 0 < f x ↔ 0 < f y := by
  let g := fun t : ℝ => f (x + t • (y - x))
  have hc : Continuous g := hf.comp (by fun_prop)
  have h0 : g 0 = f x := by simp [g]
  have h1 : g 1 = f y := by simp [g]
  rw [← h0, ← h1]
  constructor
  · intro hp
    by_contra! hn
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num)
      hc.continuousOn (show (0:ℝ) ∈ Set.Icc (g 1) (g 0) from ⟨hn,hp.le⟩)
    exact h t ht
  · intro hp
    by_contra! hn
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
      hc.continuousOn (show (0:ℝ) ∈ Set.Icc (g 0) (g 1) from ⟨hn,hp.le⟩)
    exact h t ht

private def choice_balance (a b : Gate) (x : X) : ℝ :=
  a.E x * (a.s * a.half x) - b.E x * (b.s * b.half x)

private lemma balance_cont (a b : Gate) : Continuous (choice_balance a b) :=
  (a.E_shallow.cont.mul (continuous_const.mul a.half.continuous_of_finiteDimensional)).sub
    (b.E_shallow.cont.mul (continuous_const.mul b.half.continuous_of_finiteDimensional))

private lemma balance_cross {a b : Gate} {x : X}
    (hu : a.half x ≠ 0) (hv : b.half x ≠ 0)
    (hp : a.g x = 0 ∨ b.g x = 0) (hn : a.g (-x) = 0 ∨ b.g (-x) = 0) :
    |choice_balance a b x| = (a.s * a.half x)^2 + (b.s * b.half x)^2 := by
  have hnneg := add_nonneg (sq_nonneg (a.s * a.half x)) (sq_nonneg (b.s * b.half x))
  rcases hp with ha|hb <;> rcases hn with hc|hd
  · exact (hu (gate_both_zero ha hc)).elim
  · rw [a.g_eq] at ha
    rw [b.g_neg_eq] at hd
    rw [choice_balance, eq_neg_of_add_eq_zero_left ha, sub_eq_zero.mp hd]
    rw [show -(a.s * a.half x) * (a.s * a.half x) - b.s * b.half x * (b.s * b.half x)
      = -((a.s * a.half x)^2 + (b.s * b.half x)^2) by ring, abs_neg, abs_of_nonneg hnneg]
  · rw [b.g_eq] at hb
    rw [a.g_neg_eq] at hc
    rw [choice_balance, eq_neg_of_add_eq_zero_left hb, sub_eq_zero.mp hc]
    rw [show a.s * a.half x * (a.s * a.half x) - -(b.s * b.half x) * (b.s * b.half x)
      = (a.s * a.half x)^2 + (b.s * b.half x)^2 by ring, abs_of_nonneg hnneg]
  · exact (hv (gate_both_zero hb hd)).elim

/-- An odd continuous scalar cannot pick one of the two antipodal assignments
on a plane carrying two independent coordinates. -/
theorem impossible_choice {a b : Gate} {l : Form X}
    (free : ∀ u v : ℝ, ∃ x, l x = 0 ∧ a.half x = u ∧ b.half x = v)
    (dense : ∀ x, l x = 0 → ∀ P : X → Prop, (∀ᶠ y in 𝓝 x, P y) →
      ∃ y, P y ∧ a.half y ≠ 0 ∧ b.half y ≠ 0 ∧
        (a.g y = 0 ∨ b.g y = 0) ∧ (a.g (-y) = 0 ∨ b.g (-y) = 0)) : False := by
  have ha : a.s ≠ 0 := by rcases a.sign with h|h <;> rw [h] <;> norm_num
  have hb : b.s ≠ 0 := by rcases b.sign with h|h <;> rw [h] <;> norm_num
  have nonzero (x : X) (hx : l x = 0) (h : a.half x ≠ 0 ∨ b.half x ≠ 0) :
      choice_balance a b x ≠ 0 := by
    let q := fun y : X => (a.s * a.half y)^2 + (b.s * b.half y)^2
    have hq : Continuous q :=
      ((continuous_const.mul a.half.continuous_of_finiteDimensional).pow 2).add
        ((continuous_const.mul b.half.continuous_of_finiteDimensional).pow 2)
    have hp : 0 < q x := by
      rcases h with h|h
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero ha h)) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero hb h))
    intro he
    have ht : |choice_balance a b x| < q x := by rw [he, abs_zero]; exact hp
    obtain ⟨y, hy, hu, hv, h₁, h₂⟩ := dense x hx (fun z => |choice_balance a b z| < q z)
      ((balance_cont a b).abs.continuousAt.eventually_lt hq.continuousAt ht)
    exact hy.ne (balance_cross hu hv h₁ h₂)
  obtain ⟨x, hx, xu, xv⟩ := free 1 1
  obtain ⟨y, hy, yu, yv⟩ := free 1 (-1)
  have one : 0 < choice_balance a b x ↔ 0 < choice_balance a b y := by
    apply line_sign _ (balance_cont a b)
    intro t
    apply nonzero
    · simp [map_add, map_smul, map_sub, hx, hy]
    · exact Or.inl (by simp [map_add, map_smul, map_sub, xu, yu])
  have two : 0 < choice_balance a b y ↔ 0 < choice_balance a b (-x) := by
    apply line_sign _ (balance_cont a b)
    intro t
    apply nonzero
    · simp [map_add, map_smul, map_sub, hx, hy]
    · exact Or.inr (by simp [map_add, map_smul, map_sub, xv, yv])
  have hodd : choice_balance a b (-x) = -choice_balance a b x := by
    rw [choice_balance, choice_balance, map_neg, map_neg, a.E_even, b.E_even]
    ring
  have hsign := one.trans two
  rw [hodd] at hsign
  rcases lt_or_gt_of_ne (nonzero x hx (Or.inl (by rw [xu]; norm_num))) with h|h
  · exact h.not_ge (hsign.mpr (neg_pos.mpr h)).le
  · exact h.not_ge (neg_pos.mp (hsign.mp h)).le

end MaxFive.Seam
end
end

/- SeamEndGeometry -/
section
noncomputable section
open Finset Filter
open scoped Topology
namespace MaxFive.Seam

def SinglePeak (x : X) := ∃ i, ∀ j, j ≠ i → x j < x i

theorem SinglePeak.near {x : X} (h : SinglePeak x) : ∀ᶠ y in 𝓝 x, SinglePeak y := by
  obtain ⟨i, hi⟩ := h
  have he : ∀ᶠ y in 𝓝 x, ∀ j, j ≠ i → y j < y i := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ hn => (hn hj).elim
    filter_upwards [((continuous_apply j).continuousAt (x := x)).eventually_lt
      ((continuous_apply i).continuousAt (x := x)) (hi j hj)] with y hy
    exact fun _ => hy
  exact he.mono fun _ hy => ⟨i,hy⟩

private lemma single_of_inj {x : X} (h : Function.Injective x) : SinglePeak x := by
  obtain ⟨i,hi⟩ := peak5_at x
  exact ⟨i,fun j hj => lt_of_le_of_ne ((peak5_ge x j).trans_eq hi) (h.ne hj)⟩

private def delta (i j : Fin 5) : Form X := (LinearMap.proj i : Form X) - (LinearMap.proj j : Form X)

private lemma delta_ne {i j : Fin 5} (h : i ≠ j) : delta i j ≠ 0 := by
  intro hz
  have he : e5 i i - e5 i j = 0 := DFunLike.congr_fun hz (e5 i)
  rw [e5_same, e5_other h.symm, sub_zero] at he
  exact one_ne_zero he

private def NoCoord (l : Form X) : Prop :=
  ∀ i j : Fin 5, i ≠ j → LinearMap.ker l ≠ LinearMap.ker (delta i j)

private lemma generic_peaks {l : Form X} (hl : l ≠ 0) (hc : NoCoord l)
    {x : X} (hx : l x = 0) {P : X → Prop} (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∃ y, l y = 0 ∧ (∀ᶠ z in 𝓝 y, P z) ∧ SinglePeak y ∧ SinglePeak (-y) := by
  classical
  let S := (univ.filter (fun ij : Fin 5 × Fin 5 => ij.1 ≠ ij.2)).image
    (fun ij => delta ij.1 ij.2)
  have hs : ∀ n ∈ S, n ≠ 0 ∧ LinearMap.ker l ≠ LinearMap.ker n := by
    intro n hn
    obtain ⟨⟨i,j⟩,hf,rfl⟩ := mem_image.mp hn
    have hij : i ≠ j := (mem_filter.mp hf).2
    exact ⟨delta_ne hij, hc i j hij⟩
  obtain ⟨y,hy,hpy,hne⟩ := Shallow.avoid_ridges S l hl hs hx hp
  have hinj : Function.Injective y := by
    intro i j he
    by_contra hn
    have hm : delta i j ∈ S :=
      mem_image.mpr ⟨(i,j), mem_filter.mpr ⟨mem_univ _,hn⟩,rfl⟩
    exact hne _ hm (sub_eq_zero.mpr he)
  refine ⟨y,hy,hpy,single_of_inj hinj,single_of_inj ?_⟩
  intro i j he
  exact hinj (neg_injective he)

private lemma two_peaks {l : Form X} (hl : l ≠ 0) :
    ∃ x, l x = 0 ∧ SinglePeak x ∧ SinglePeak (-x) := by
  by_cases hc : NoCoord l
  · obtain ⟨x,hx,_,hp,hn⟩ := generic_peaks hl hc (map_zero l)
      (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
    exact ⟨x,hx,hp,hn⟩
  unfold NoCoord at hc
  push Not at hc
  obtain ⟨i,j,_,hij⟩ := hc
  have h : ∀ i j : Fin 5, ∃ k t : Fin 5,
      k ≠ t ∧ i ≠ k ∧ j ≠ k ∧ i ≠ t ∧ j ≠ t := by decide
  obtain ⟨k,t,hkt,hik,hjk,hit,hjt⟩ := h i j
  have peak (a b : Fin 5) (hab : a ≠ b) : SinglePeak (e5 a - e5 b) := by
    refine ⟨a,fun c hca => ?_⟩
    rw [Pi.sub_apply, Pi.sub_apply, e5_other hca, e5_same, e5_other hab]
    by_cases hcb : c = b
    · rw [hcb,e5_same]
      norm_num
    · rw [e5_other hcb]
      norm_num
  refine ⟨e5 k - e5 t, ?_,peak k t hkt, by rw [neg_sub]; exact peak t k hkt.symm⟩
  rw [← LinearMap.mem_ker, hij, LinearMap.mem_ker]
  change (e5 k - e5 t) i - (e5 k - e5 t) j = 0
  rw [Pi.sub_apply,Pi.sub_apply,e5_other hik,e5_other hjk,e5_other hit,e5_other hjt]
  norm_num

theorem two_peaks_axes {l u v : Form X} (hl : l ≠ 0)
    (h : ∃ a, l a = 0 ∧ u a ≠ 0 ∧ v a ≠ 0)
    {x : X} (hx : l x = 0) {P : X → Prop} (hp : ∀ᶠ y in 𝓝 x, P y)
    (hx₁ : SinglePeak x) (hx₂ : SinglePeak (-x)) :
    ∃ y, l y = 0 ∧ P y ∧ u y ≠ 0 ∧ v y ≠ 0 ∧ SinglePeak y ∧ SinglePeak (-y) := by
  classical
  obtain ⟨a,ha,hu,hv⟩ := h
  have hs : ∀ n ∈ ({u,v} : Finset (Form X)), n ≠ 0 ∧ LinearMap.ker l ≠ LinearMap.ker n := by
    intro n hn
    have hne : n a ≠ 0 := by
      simp only [mem_insert, mem_singleton] at hn
      rcases hn with rfl|rfl
      · exact hu
      · exact hv
    refine ⟨fun he => hne (DFunLike.congr_fun he a), fun he => hne ?_⟩
    rw [← LinearMap.mem_ker, ← he, LinearMap.mem_ker, ha]
  have hn : ∀ᶠ z in 𝓝 x, SinglePeak (-z) :=
    continuous_neg.continuousAt.eventually hx₂.near
  obtain ⟨y,hy,hpy,hne⟩ := Shallow.avoid_ridges _ l hl hs hx (hp.and (hx₁.near.and hn))
  exact ⟨y,hy,hpy.self_of_nhds.1,hne _ (by simp),hne _ (by simp),hpy.self_of_nhds.2⟩

theorem mixed_peaks {l u v : Form X} (hl : l ≠ 0)
    (h : ∃ a, l a = 0 ∧ u a ≠ 0 ∧ v a ≠ 0) :
    ∃ y, l y = 0 ∧ u y ≠ 0 ∧ v y ≠ 0 ∧ SinglePeak y ∧ SinglePeak (-y) := by
  obtain ⟨x,hx,hp,hn⟩ := two_peaks hl
  obtain ⟨y,hy,_,hr⟩ := two_peaks_axes hl h hx (P := fun _ => True)
    (Eventually.of_forall fun _ => trivial) hp hn
  exact ⟨y,hy,hr⟩

private lemma tie_direction {z : X} {i j : Fin 5} (hi : z i = peak5 z)
    (hj : z j = peak5 z) {P L : Form X}
    (hd : Jet peak5 z (fun u => P u + rel (L u))) {x : X} (hx : L x = 0) :
    x i = x j := by
  have h := (Jet.peak5 z).unique hd
  have same (k : Fin 5) (hk : z k = peak5 z) : x k = P x := by
    have h₁ := peakJet_ge hk x
    have h₂ := peakJet_ge hk (-x)
    simp only [h,Pi.neg_apply,map_neg,hx,neg_zero,rel,max_self,add_zero] at h₁ h₂
    exact le_antisymm h₁ (neg_le_neg_iff.mp h₂)
  exact (same i hi).trans (same j hj).symm

variable {m : Single} (s : Seam m)

def ridgeP : Form X := s.w + m.u.half + m.v.half
def ridgeQ : Form X := s.w - m.u.half - m.v.half
def ridgeT : Form X := s.w - m.u.half + m.v.half

theorem ridgeP_free (u v : ℝ) :
    ∃ x, s.ridgeP x = 0 ∧ m.u.half x = u ∧ m.v.half x = v := by
  obtain ⟨x,h₁,h₂,h₃⟩ := s.free u v (-u-v)
  exact ⟨x,by simp only [ridgeP,LinearMap.add_apply,h₁,h₂,h₃]; ring,h₁,h₂⟩

theorem ridgeQ_free (u v : ℝ) :
    ∃ x, s.ridgeQ x = 0 ∧ m.u.half x = u ∧ m.v.half x = v := by
  obtain ⟨x,h₁,h₂,h₃⟩ := s.free u v (u+v)
  exact ⟨x,by simp only [ridgeQ,LinearMap.sub_apply,h₁,h₂,h₃]; ring,h₁,h₂⟩

theorem ridgeT_free (u v : ℝ) :
    ∃ x, s.ridgeT x = 0 ∧ m.u.half x = u ∧ m.v.half x = v := by
  obtain ⟨x,h₁,h₂,h₃⟩ := s.free u v (u-v)
  exact ⟨x,by simp only [ridgeT,LinearMap.add_apply,LinearMap.sub_apply,h₁,h₂,h₃]; ring,h₁,h₂⟩

theorem ridges_transverse :
    ∃ d, s.ridgeP d = 1 ∧ s.ridgeQ d = 1 ∧ s.ridgeT d = 1 := by
  obtain ⟨d,hu,hv,hw⟩ := s.free 0 0 1
  exact ⟨d,by simp [ridgeP,ridgeQ,ridgeT,hu,hv,hw]⟩

private lemma w_at_base : s.w s.p = 0 := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t,ht,hx⟩ := (hp.and (s.jetU s.p)).exists
  rw [show s.p + t • s.p = (1+t) • s.p by rw [add_smul, one_smul],
    m.u.E_shallow.hom (by linarith : 0 ≤ 1+t), s.EU, s.axisU s.p s.hv,
    mul_zero, zero_add] at hx
  exact (mul_eq_zero.mp hx.symm).resolve_left ht.ne'

private lemma no_coord_T
    (hties : ∀ i j : Fin 5, i ≠ j → s.p i = s.p j →
      s.p i = peak5 s.p ∨ (-s.p) i = peak5 (-s.p)) : NoCoord s.ridgeT := by
  intro i j hne he
  have heq (x : X) : s.ridgeT x = 0 ↔ x i = x j := by
    rw [← LinearMap.mem_ker, he, LinearMap.mem_ker]
    exact sub_eq_zero
  have hp : s.p i = s.p j := (heq s.p).mp (by simp [ridgeT,s.hu,s.hv,s.w_at_base])
  rcases hties i j hne hp with hi|hi
  · obtain ⟨P,hP⟩ := s.pos
    obtain ⟨x,hx,hu,hv⟩ := s.ridgeP_free 1 0
    have ht := (heq x).mpr (tie_direction hi (hp.symm.trans hi) (P := P) (L := s.ridgeP) hP hx)
    simp only [ridgeP,ridgeT,LinearMap.add_apply,LinearMap.sub_apply,hu,hv] at hx ht
    linarith
  · obtain ⟨Q,hQ⟩ := s.neg
    obtain ⟨x,hx,hu,hv⟩ := s.ridgeQ_free 0 1
    have hj : (-s.p) j = peak5 (-s.p) := by rw [← hi, Pi.neg_apply,Pi.neg_apply,hp]
    have ht := (heq x).mpr (tie_direction hi hj (P := Q) (L := s.ridgeQ) hQ hx)
    simp only [ridgeQ,ridgeT,LinearMap.add_apply,LinearMap.sub_apply,hu,hv] at hx ht
    linarith

theorem ridgeT_dense
    (hties : ∀ i j : Fin 5, i ≠ j → s.p i = s.p j →
      s.p i = peak5 s.p ∨ (-s.p) i = peak5 (-s.p))
    {x : X} (hx : s.ridgeT x = 0) {P : X → Prop} (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∃ y, s.ridgeT y = 0 ∧ P y ∧ m.u.half y ≠ 0 ∧ m.v.half y ≠ 0 ∧
      SinglePeak y ∧ SinglePeak (-y) := by
  obtain ⟨d,_,_,hd⟩ := s.ridges_transverse
  have ht : s.ridgeT ≠ 0 := fun he => one_ne_zero (hd.symm.trans (DFunLike.congr_fun he d))
  obtain ⟨a,ha,hu,hv⟩ := s.ridgeT_free 1 1
  obtain ⟨y,hy,hyp,h₁,h₂⟩ := generic_peaks ht (s.no_coord_T hties) hx hp
  exact two_peaks_axes ht ⟨a,ha,hu.trans_ne one_ne_zero,hv.trans_ne one_ne_zero⟩ hy hyp h₁ h₂

end MaxFive.Seam
end
end

/- FourCore -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive
namespace Four

section Kinks
variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- A symmetric increment in one fixed direction. -/
def kink (f : E → ℝ) (z u : E) (t : ℝ) :=
  f (z + t • u) + f (z + (-t) • u) - 2 * f z

private lemma tendAffine (a b : ℝ) :
    Tendsto (fun t : ℝ => a + t * b) (𝓝[>] 0) (𝓝 a) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds (x := a)).add (ht.mul (tendsto_const_nhds (x := b)))

private lemma avoidRoot (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, a + c * b ≠ 0 := by
  by_cases ha : a = 0
  · filter_upwards [eventually_mem_nhdsWithin] with c hc
    rw [ha, zero_add]
    exact mul_ne_zero (show 0 < c from hc).ne' (h.resolve_left (not_not.mpr ha))
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · exact ((tendAffine a b).eventually_lt_const hneg).mono fun _ hlt => hlt.ne
  · exact ((tendAffine a b).eventually_const_lt hpos).mono fun _ hlt => hlt.ne'

private lemma absKink (a b : ℝ) (h : a ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, |a + t * b| + |a + (-t) * b| - 2 * |a| = 0 := by
  rcases lt_or_gt_of_ne h with hneg | hpos
  · filter_upwards [(tendAffine a b).eventually_lt_const hneg,
      (tendAffine a (-b)).eventually_lt_const hneg] with t h₁ h₂
    rw [neg_mul, ← mul_neg, abs_of_neg h₁, abs_of_neg h₂, abs_of_neg hneg]
    ring
  · filter_upwards [(tendAffine a b).eventually_const_lt hpos,
      (tendAffine a (-b)).eventually_const_lt hpos] with t h₁ h₂
    rw [neg_mul, ← mul_neg, abs_of_pos h₁, abs_of_pos h₂, abs_of_pos hpos]
    ring

/-- At two nearby generic points of a common plane the same ridges contribute.
The two successive scales avoid a choice of a minimal ridge presentation. -/
theorem kink_exchange {f : E → ℝ} (hf : Shallow f) (x z u : E) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝[>] 0,
      kink f (x + c • z) u t = kink f (z + c • x) u t := by
  induction hf with
  | lin l =>
    exact Eventually.of_forall fun c => Eventually.of_forall fun t => by
      simp only [kink, map_add, map_smul, smul_eq_mul]
      ring
  | ridge l =>
    by_cases h : l x = 0 ∧ l z = 0
    · exact Eventually.of_forall fun c => Eventually.of_forall fun t => by
        simp only [kink, map_add, map_smul, smul_eq_mul, h.1, h.2]
    have h' : l x ≠ 0 ∨ l z ≠ 0 := not_and_or.mp h
    filter_upwards [avoidRoot _ _ h', avoidRoot _ _ h'.symm] with c h₁ h₂
    filter_upwards [absKink _ (l u) h₁, absKink _ (l u) h₂] with t h₃ h₄
    simpa only [kink, map_add, map_smul, smul_eq_mul] using h₃.trans h₄.symm
  | add _ _ ih ig =>
    filter_upwards [ih, ig] with c h₁ h₂
    filter_upwards [h₁,h₂] with t h₃ h₄
    unfold kink at *
    linarith only [h₃, h₄]
  | mul a _ ih =>
    filter_upwards [ih] with c h₁
    filter_upwards [h₁] with t h₂
    unfold kink at *
    linear_combination a * h₂

end Kinks

abbrev Space := Fin 4 → ℝ

def top (x : Space) := max (x 0) (x 1)
def bot (x : Space) := max (x 2) (x 3)
def peak (x : Space) := max (top x) (bot x)
def fstSum (x : Space) := x 0 + x 1
def sndSum (x : Space) := x 2 + x 3
def coord (i : Fin 4) : Form Space := LinearMap.proj i
def gap : Form Space :=
  (coord 0 + coord 1) - (coord 2 + coord 3)

theorem gap_eq (x : Space) : gap x = fstSum x - sndSum x := rfl

def base : Space := ![1, 1, 0, 0]
def side : Space := ![0, 0, 1, -1]
def skew : Space := ![1, -1, 0, 0]

private theorem min_active {U V : Space → ℝ}
    (h : ∀ x, peak x = min (U x) (V x))
    (hu : ∀ x, 0 < gap x → fstSum x ≤ U x - U (-x))
    (x : Space) (ht : 0 < gap x) (hd : peak x - peak (-x) < fstSum x) :
    V x = peak x := by
  have hn : peak (-x) ≤ U (-x) := (h _).trans_le (min_le_left _ _)
  have hx : peak x < U x := by linarith [hu x ht]
  rcases le_total (U x) (V x) with he | he
  · exact (hx.ne ((h x).trans (min_eq_left he))).elim
  · exact ((h x).trans (min_eq_right he)).symm

private theorem min_near_base {U V : Space → ℝ}
    (h : ∀ x, peak x = min (U x) (V x))
    (hu : ∀ x, 0 < gap x → fstSum x ≤ U x - U (-x))
    {c t : ℝ} (hc : 0 < c) (hc' : c < 1 / 4)
    (ht : -1 / 4 < t) (ht' : t < 1 / 4) :
    V (base + c • side + t • skew) = max (1 + t) (1 - t) := by
  let x := base + c • side + t • skew
  have ha : fstSum x = 2 := by
    simp [x, fstSum, base, side, skew]
    ring
  have hb : sndSum x = 0 := by simp [x, sndSum, base, side, skew]
  have hm : peak x = max (1 + t) (1 - t) := by
    simp [x, peak, top, bot, base, side, skew, sub_eq_add_neg]
    left
    constructor <;> linarith
  have hn : c ≤ peak (-x) := by
    have hx := (le_max_right ((-x) 2) ((-x) 3)).trans (le_max_right (top (-x)) (bot (-x)))
    simpa [x, peak, base, side, skew] using hx
  have hd : peak x - peak (-x) < fstSum x := by
    rw [hm, ha, sub_lt_iff_lt_add, max_lt_iff]
    constructor <;> linarith
  exact (min_active h hu x (by rw [gap_eq, ha, hb]; norm_num) hd).trans hm

private theorem min_near_side {U V : Space → ℝ}
    (h : ∀ x, peak x = min (U x) (V x))
    (hu : ∀ x, 0 < gap x → fstSum x ≤ U x - U (-x))
    {c t : ℝ} (hc : 0 < c) (hc' : c < 1 / 4)
    (ht : -1 / 4 < t) (ht' : t < 1 / 4) :
    V (side + c • base + t • skew) = 1 := by
  let x := side + c • base + t • skew
  have ha : fstSum x = 2 * c := by
    simp [x, fstSum, base, side, skew]
    ring
  have hb : sndSum x = 0 := by simp [x, sndSum, base, side, skew]
  have hm : peak x = 1 := by
    have ht₁ : top x ≤ 1 := by
      simp [x, top, base, side, skew, max_le_iff]
      constructor <;> linarith
    have ht₂ : bot x = 1 := by norm_num [x, bot, base, side, skew]
    exact (max_eq_right (ht₂.symm ▸ ht₁ : top x ≤ bot x)).trans ht₂
  have hn : 1 ≤ peak (-x) := by
    have hx := (le_max_right ((-x) 2) ((-x) 3)).trans (le_max_right (top (-x)) (bot (-x)))
    simpa [x, peak, base, side, skew] using hx
  exact (min_active h hu x (by rw [gap_eq, ha, hb]; linarith) (by linarith)).trans hm

/-- A fold at a tie in the first pair cannot disappear on the same plane. -/
theorem min_impossible {U V : Space → ℝ} (hv : Shallow V)
    (h : ∀ x, peak x = min (U x) (V x))
    (hu : ∀ x, 0 < gap x → fstSum x ≤ U x - U (-x)) : False := by
  have small : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c ∧ c < 1 / 4 :=
    (show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c from eventually_mem_nhdsWithin).and
      ((eventually_lt_nhds (show (0:ℝ) < 1 / 4 by norm_num)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨c, ⟨hc,hc'⟩, hh⟩ := (small.and (kink_exchange hv base side skew)).exists
  obtain ⟨t, ⟨ht,ht'⟩, he⟩ := (small.and hh).exists
  have ub := fun s (hs : -1 / 4 < s) (hs' : s < 1 / 4) => min_near_base h hu hc hc' hs hs'
  have us := fun s (hs : -1 / 4 < s) (hs' : s < 1 / 4) => min_near_side h hu hc hc' hs hs'
  have ub₀ : V (base + c • side) = 1 := by simpa using ub 0 (by norm_num) (by norm_num)
  have us₀ : V (side + c • base) = 1 := by simpa using us 0 (by norm_num) (by norm_num)
  unfold kink at he
  rw [ub₀, us₀, ub t (by linarith) ht', ub (-t) (by linarith) (by linarith),
      us t (by linarith) ht', us (-t) (by linarith) (by linarith),
      max_eq_left (show 1 - t ≤ 1 + t by linarith),
      max_eq_right (show 1 + -t ≤ 1 - -t by linarith)] at he
  linarith

end Four
end MaxFive
end
end

/- SeamEndFold -/
section
noncomputable section
open Finset Filter
open scoped Topology
namespace MaxFive.Seam

open Four

private theorem nested {P : X → Prop} {z : X}
    (hp : ∀ᶠ y in 𝓝 z, P y) (x d : X) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝[>] 0,
      P (z + c • x + t • d) ∧ P (z + c • x + (-t) • d) ∧ P (z + c • x) := by
  have ray (a b : X) : Tendsto (fun t : ℝ => a + t • b) (𝓝[>] 0) (𝓝 a) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := a)).add (ht.smul (tendsto_const_nhds (x := b)))
  filter_upwards [(ray z x).eventually hp.eventually_nhds] with c hc
  filter_upwards [(ray _ d).eventually hc, (ray _ (-d)).eventually hc] with t ha hb
  exact ⟨ha,by rw [neg_smul, ← smul_neg]; exact hb,hc.self_of_nhds⟩

theorem transfer_kink {f D : X → ℝ} {p : X} (hf : Shallow f) (hd : Jet f p D)
    (x d : X) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝[>] 0,
      kink f (x + c • p) d t = kink D (c • x) d t := by
  filter_upwards [kink_exchange hf x p d, nested (hf.jet_local hd) x d] with c hc he
  filter_upwards [hc,he] with t ht h
  rw [ht, kink, kink, h.1, h.2.1, h.2.2, add_sub_cancel_left]
  rw [add_assoc p, add_sub_cancel_left, add_assoc p, add_sub_cancel_left]
  ring

theorem linear_kink (l : Form X) (x d : X) (t : ℝ) :
    kink (fun y => l y) x d t = 0 := by
  simp only [kink,map_add,map_smul,smul_eq_mul]
  ring

private theorem peak_kink {x : X} (hp : SinglePeak x) (p d : X) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝[>] 0,
      kink peak5 (x + c • p) d t = 0 := by
  obtain ⟨i,hi⟩ := hp
  have near : ∀ᶠ y in 𝓝 x, peak5 y = fullPeak x + (y - x) i := by
    filter_upwards [fullPeak_local x] with y hy
    rw [peakJet_one hi] at hy
    exact hy
  filter_upwards [nested near p d] with c hc
  filter_upwards [hc] with t ht
  rw [kink, ht.1, ht.2.1, ht.2.2]
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem rel_kink_nonneg {f : X → ℝ} {x d : X} {t : ℝ}
    (h : kink f x d t = 0) : 0 ≤ kink (fun y => rel (f y)) x d t := by
  simp only [kink] at *
  rcases le_total (f x) 0 with hx|hx
  · rw [rel_of_nonpos hx]
    linarith only [rel_nonneg (f (x + t • d)), rel_nonneg (f (x + (-t) • d))]
  · rw [rel_of_nonneg hx]
    linarith only [h,le_rel (f (x + t • d)), le_rel (f (x + (-t) • d))]

theorem hinge_kink {l : Form X} {x d : X} (hx : l x = 0) (hd : l d = 1)
    (c : ℝ) {t : ℝ} (ht : 0 < t) :
    kink (fun y => rel (l y)) (c • x) d t = t := by
  simp only [kink,map_add,map_smul,smul_eq_mul,hx,hd,mul_zero,mul_one,zero_add]
  rw [rel_of_nonneg ht.le, rel_of_nonpos (neg_nonpos.mpr ht.le), rel_of_nonpos le_rfl]
  ring

private theorem gate_kink {a : Gate} {p : X} {l : Form X}
    (h : Jet a.g p (fun y => l y)) (x d : X) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 ≤ kink (fun y => rel (a.g y)) (x + c • p) d t ∧
      (a.g x ≠ 0 → kink (fun y => rel (a.g y)) (x + c • p) d t = 0) := by
  have hgate : ∀ᶠ y in 𝓝 x, (a.g x < 0 → rel (a.g y) = 0) ∧
      (0 < a.g x → rel (a.g y) = a.g y) := by
    rcases lt_trichotomy (a.g x) 0 with hn|hz|hp
    · filter_upwards [a.sh.cont.continuousAt.eventually (eventually_lt_nhds hn)] with y hy
      exact ⟨fun _ => rel_of_nonpos hy.le,fun hh => (hn.not_ge hh.le).elim⟩
    · exact Eventually.of_forall fun _ =>
        ⟨fun h => (h.ne hz).elim,fun h => (h.ne hz.symm).elim⟩
    · filter_upwards [a.sh.cont.continuousAt.eventually (eventually_gt_nhds hp)] with y hy
      exact ⟨fun hh => (hp.not_ge hh.le).elim,fun _ => rel_of_nonneg hy.le⟩
  filter_upwards [transfer_kink a.sh h x d, nested hgate p d] with c hc hg
  filter_upwards [hc,hg] with t ht ha
  rw [linear_kink] at ht
  refine ⟨rel_kink_nonneg ht,fun hn => ?_⟩
  rcases lt_or_gt_of_ne hn with h₁|h₁
  · rw [kink,ha.1.1 h₁,ha.2.1.1 h₁,ha.2.2.1 h₁]
    ring
  · rw [kink,ha.1.2 h₁,ha.2.1.2 h₁,ha.2.2.2 h₁]
    exact ht

/-- At a point with a unique winner, the transported shallow fold must be
cancelled by outer gates. A gate can contribute only when its input is zero. -/
theorem fold_at {m : Single} {p : X} {D : X → ℝ} {L K : Form X}
    (hD : Jet m.R p D) (hu : Jet m.u.g p (fun y => L y))
    (hv : Jet m.v.g p (fun y => K y)) {x : X} (hp : SinglePeak x) (d : X) :
    ∃ c t U V : ℝ, 0 < t ∧ 0 ≤ U ∧ 0 ≤ V ∧
      (m.u.g x ≠ 0 → U = 0) ∧ (m.v.g x ≠ 0 → V = 0) ∧
      kink D (c • x) d t + m.u.s * U + m.v.s * V = 0 := by
  obtain ⟨c,hc,hr,ha,hb⟩ := ((peak_kink hp p d).and
    ((transfer_kink m.sh hD x d).and ((gate_kink (a := m.u) hu x d).and
      (gate_kink (a := m.v) hv x d)))).exists
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t,ht,hk,hd,⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ :=
    (ht.and (hc.and (hr.and (ha.and hb)))).exists
  refine ⟨c,t,_,_,ht,h₁,h₃,h₂,h₄,?_⟩
  rw [← hd]
  simp only [kink,m.eq,Gate.val] at hk ⊢
  linarith only [hk]

end MaxFive.Seam
end
end

/- SeamEndSwap -/
section
noncomputable section
namespace MaxFive

theorem Seam.through_swap {m : Single} (s : Seam m)
    (hties : ∀ i j : Fin 5, i ≠ j → s.p i = s.p j →
      s.p i = peak5 s.p ∨ (-s.p) i = peak5 (-s.p))
    (h : ∀ x, s.G x = s.w x + m.u.half x ∧ s.F x = s.w x - m.v.half x) :
    ∃ n : Single, ∃ t : Seam n,
      (∀ i j : Fin 5, i ≠ j → t.p i = t.p j →
        t.p i = peak5 t.p ∨ (-t.p) i = peak5 (-t.p)) ∧
      (∀ x, t.F x = t.w x + n.v.half x ∧ t.G x = t.w x - n.u.half x) := by
  let n : Single := ⟨m.R,m.sh,m.v,m.u,fun x => by rw [m.eq x]; ring⟩
  obtain ⟨P,hP⟩ := s.pos
  obtain ⟨Q,hQ⟩ := s.neg
  have hp : Jet peak5 s.p (fun x => P x + rel (s.w x + m.v.half x + m.u.half x)) := by
    convert hP using 1
    funext x
    rw [add_right_comm (s.w x)]
  have hq : Jet peak5 (-s.p) (fun x => Q x + rel (s.w x - m.v.half x - m.u.half x)) := by
    convert hQ using 1
    funext x
    rw [sub_right_comm (s.w x)]
  let t : Seam n := ⟨s.p,s.w,s.G,s.F,s.jetV,s.jetU,s.EV,s.EU,s.hv,s.hu,
    fun a b c => by
      obtain ⟨x,hb,ha,hc⟩ := s.free b a c
      exact ⟨x,ha,hb,hc⟩,
    s.axisV,s.axisU,⟨P,hp⟩,⟨Q,hq⟩⟩
  exact ⟨n,t,hties,h⟩

end MaxFive
end
end

/- SeamEnd -/
section
noncomputable section
open Finset Filter
open scoped Topology
namespace MaxFive.Seam

open Four

variable {m : Single} (s : Seam m)

private lemma gate_linear {a : Gate} {p : X} {F : X → ℝ} {L : Form X}
    (h : Jet a.E p F) (hL : ∀ y, L y = F y + a.s * a.half y) :
    Jet a.g p (fun y => L y) := by
  convert h.add ((Jet.lin a.half).mul a.s) using 1
  · exact funext a.g_eq
  · exact funext hL

private theorem fold_conditions
    (h : ∀ y, s.F y = s.w y + m.v.half y ∧ s.G y = s.w y - m.u.half y)
    {x : X} (hx : SinglePeak x) :
    (m.u.s = m.v.s → s.ridgeT x = 0 → m.u.g x = 0 ∨ m.v.g x = 0) ∧
    (m.u.s = -1 → m.v.s = 1 → s.ridgeP x = 0 → m.u.g x = 0) ∧
    (m.u.s = 1 → m.v.s = -1 → s.ridgeQ x = 0 → m.v.g x = 0) := by
  let L : Form X := s.w + m.v.half + m.u.s • m.u.half
  let K : Form X := s.w - m.u.half + m.v.s • m.v.half
  have hu : Jet m.u.g s.p (fun y => L y) :=
    gate_linear s.jetU (fun y => by rw [(h y).1]; rfl)
  have hv : Jet m.v.g s.p (fun y => K y) :=
    gate_linear s.jetV (fun y => by rw [(h y).2]; rfl)
  have h₁ : m.u.g s.p = 0 := by rw [m.u.g_eq, s.EU,s.hu,mul_zero,add_zero]
  have h₂ : m.v.g s.p = 0 := by rw [m.v.g_eq, s.EV,s.hv,mul_zero,add_zero]
  obtain ⟨P,hP⟩ := s.pos
  have hD : Jet m.R s.p (fun y =>
      P y + rel (s.ridgeP y) - m.u.s * rel (L y) - m.v.s * rel (K y)) := by
    apply ((hP.sub ((hu.rel_of_zero h₁).mul m.u.s)).sub ((hv.rel_of_zero h₂).mul m.v.s)).congr
    exact Eventually.of_forall fun y => by simp only [m.eq, Gate.val]; ring
  obtain ⟨d,dp,dq,dt⟩ := s.ridges_transverse
  obtain ⟨c,t,U,V,ht,hU,hV,zU,zV,hk⟩ := fold_at (m := m) hD hu hv hx d
  let J := fun l : Form X => kink (fun y => rel (l y)) (c • x) d t
  have hj : J s.ridgeP - m.u.s * J L - m.v.s * J K + m.u.s * U + m.v.s * V = 0 := by
    have hp := linear_kink P (c • x) d t
    simp only [J,kink] at hp hk ⊢
    linarith only [hk,hp]
  have jp (l : Form X) (hz : l x = 0) (hd : l d = 1) : 0 < J l :=
    ht.trans_eq (hinge_kink hz hd c ht).symm
  have jn (l : Form X) : 0 ≤ J l := rel_kink_nonneg (linear_kink l _ _ _)
  have lpos (hp0 : m.u.s = 1) : L = s.ridgeP := by
    apply LinearMap.ext
    intro y
    simp only [L,ridgeP,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hp0]
    ring
  have lneg (hn0 : m.u.s = -1) : L = s.ridgeT := by
    apply LinearMap.ext
    intro y
    simp only [L,ridgeT,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      smul_eq_mul,hn0]
    ring
  have kpos (hp0 : m.v.s = 1) : K = s.ridgeT := by simp [K,ridgeT,hp0]
  have kneg (hn0 : m.v.s = -1) : K = s.ridgeQ := by
    apply LinearMap.ext
    intro y
    simp only [K,ridgeQ,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      smul_eq_mul,hn0]
    ring
  refine ⟨?_,?_,?_⟩
  · intro hs hz
    by_contra! hn
    rw [zU hn.1,zV hn.2] at hj
    have hp := jp _ hz dt
    rcases m.u.sign with hsu|hsu
    · have hsv := hs.symm.trans hsu
      rw [lpos hsu,kpos hsv,hsu,hsv] at hj
      linarith only [hj,hp]
    · have hsv := hs.symm.trans hsu
      rw [lneg hsu,kneg hsv,hsu,hsv] at hj
      linarith only [hj,hp,jn s.ridgeP,jn s.ridgeQ]
  · intro hsu hsv hz
    by_contra hn
    rw [zU hn,lneg hsu,kpos hsv,hsu,hsv] at hj
    linarith only [hj,hV,jp _ hz dp]
  · intro hsu hsv hz
    by_contra hn
    rw [zV hn,lpos hsu,kneg hsv,hsu,hsv] at hj
    linarith only [hj,hU,jp _ hz dq]

private theorem one_negative {a b : Gate} {l : Form X}
    (hd : ∃ d, l d = 1)
    (hf : ∀ u v : ℝ, ∃ x, l x = 0 ∧ a.half x = u ∧ b.half x = v)
    (hg : ∀ x, SinglePeak x → l x = 0 → a.g x = 0) : False := by
  obtain ⟨d,hd⟩ := hd
  have hl : l ≠ 0 := fun he => one_ne_zero (hd.symm.trans (DFunLike.congr_fun he d))
  obtain ⟨z,hz,hu,hv⟩ := hf 1 1
  obtain ⟨y,hy,hyu,_,hp,hn⟩ := mixed_peaks (u := a.half) (v := b.half) hl
    ⟨z,hz,hu.trans_ne one_ne_zero,hv.trans_ne one_ne_zero⟩
  exact hyu (gate_both_zero (hg y hp hy) (hg (-y) hn (by rw [map_neg,hy,neg_zero])))

private theorem direct_impossible
    (hties : ∀ i j : Fin 5, i ≠ j → s.p i = s.p j →
      s.p i = peak5 s.p ∨ (-s.p) i = peak5 (-s.p))
    (h : ∀ x, s.F x = s.w x + m.v.half x ∧ s.G x = s.w x - m.u.half x) : False := by
  have same (hs : m.u.s = m.v.s) : False := by
    apply impossible_choice (a := m.u) (b := m.v) s.ridgeT_free
    intro x hx P hp
    obtain ⟨y,hy,hpy,hu,hv,h₁,h₂⟩ := s.ridgeT_dense hties hx hp
    exact ⟨y,hpy,hu,hv,(s.fold_conditions h h₁).1 hs hy,
      (s.fold_conditions h h₂).1 hs (by rw [map_neg,hy,neg_zero])⟩
  obtain ⟨d,dp,dq,_⟩ := s.ridges_transverse
  rcases m.u.sign with hu|hu <;> rcases m.v.sign with hv|hv
  · exact same (hu.trans hv.symm)
  · apply one_negative (a := m.v) (b := m.u) (l := s.ridgeQ) ⟨d,dq⟩
    · intro u v
      obtain ⟨x,hx,hu',hv'⟩ := s.ridgeQ_free v u
      exact ⟨x,hx,hv',hu'⟩
    · exact fun _ hx => (s.fold_conditions h hx).2.2 hu hv
  · exact one_negative (a := m.u) (b := m.v) ⟨d,dp⟩ s.ridgeP_free
      (fun _ hx => (s.fold_conditions h hx).2.1 hu hv)
  · exact same (hu.trans hv.symm)

/-- The extra fold forced at the seam cannot be cancelled on its entire plane.
Both orientations and all four output sign choices are included. -/
theorem end_impossible
    (hties : ∀ i j : Fin 5, i ≠ j → s.p i = s.p j →
      s.p i = peak5 s.p ∨ (-s.p) i = peak5 (-s.p))
    (h : (∀ x, s.F x = s.w x + m.v.half x ∧ s.G x = s.w x - m.u.half x) ∨
         (∀ x, s.G x = s.w x + m.u.half x ∧ s.F x = s.w x - m.v.half x)) : False := by
  rcases h with h|h
  · exact s.direct_impossible hties h
  · obtain ⟨n,t,ht,hr⟩ := s.through_swap hties h
    exact t.direct_impossible ht hr

end MaxFive.Seam
end
end

/- SeamEquations -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive

private theorem seam_axes (u v : Form X)
    (h : ∃ y, u y = 1 ∧ v y = 0)
    (L : Form X) (hu : ∀ x, u x = 0 → L x = 0)
    (hv : ∀ x, v x = 0 → L x = 0) (x : X) : L x = 0 := by
  obtain ⟨y,hy,hv'⟩ := h
  have e := hu (x - (u x) • y) (by simp [hy])
  simpa [hv y hv'] using e

namespace Seam
variable {m : Single} (s : Seam m)

theorem shF : Shallow s.F := m.u.E_shallow.of_jet s.jetU
theorem shG : Shallow s.G := m.v.E_shallow.of_jet s.jetV

theorem balance (x : X) :
    psi (s.F x) (m.u.half x) + psi (s.G x) (m.v.half x) =
    psi (s.w x) (m.u.half x + m.v.half x) := by
  obtain ⟨P,hP⟩ := s.pos
  obtain ⟨Q,hQ⟩ := s.neg
  let L : Form X := P + Q - m.center + s.w
  have h (z : X) :
      psi (s.F z) (m.u.half z) + psi (s.G z) (m.v.half z) =
      L z + psi (s.w z) (m.u.half z + m.v.half z) := by
    have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
    obtain ⟨t,ht,hp,hq,hf,hg⟩ :=
      (ht.and ((hP z).and ((hQ.comp_neg z).and ((s.jetU z).and (s.jetV z))))).exists
    dsimp only at hp hq
    have eq := m.odd_eq (s.p + t • z)
    rw [hp,hq,hf,hg,s.EU,s.EV,zero_add,zero_add,map_add,map_smul,smul_eq_mul,
      map_add,s.hu,zero_add,map_smul,smul_eq_mul,map_add,s.hv,zero_add,map_smul,smul_eq_mul,
      psi_mul_of_nonneg ht.le,psi_mul_of_nonneg ht.le] at eq
    have ez := m.odd_eq s.p
    simp only [s.hu,s.hv,psi_zero_right,add_zero] at ez
    simp only [map_neg] at eq
    rw [show s.w z + m.u.half z + m.v.half z =
      (m.u.half z + m.v.half z) + s.w z by ring,
      show -s.w z - -m.u.half z - -m.v.half z =
      (m.u.half z + m.v.half z) - s.w z by ring] at eq
    have hc := rel_odd (m.u.half z + m.v.half z) (s.w z)
    rw [psi_comm] at hc
    apply mul_left_cancel₀ ht.ne'
    simp only [L, LinearMap.add_apply, LinearMap.sub_apply]
    linear_combination -eq + ez + t * hc
  have hl : L x = 0 := by
    obtain ⟨y,hy,hv,_⟩ := s.free 1 0 0
    refine seam_axes m.u.half m.v.half ⟨y,hy,hv⟩ L ?_ ?_ x
    · intro z hz
      have e := h z
      rw [hz,psi_zero_right,zero_add,zero_add,s.axisV z hz] at e
      linarith only [e]
    · intro z hz
      have e := h z
      rw [hz,psi_zero_right,add_zero,add_zero,s.axisU z hz] at e
      linarith only [e]
  simpa only [hl,zero_add] using h x

private theorem gate_jets (a : Gate) {p : X} {F : X → ℝ}
    (hj : Jet a.E p F) (he : a.E p = 0) (hu : a.half p = 0) :
    Jet a.val p (fun x => a.s * rel (F x + a.s * a.half x)) ∧
    Jet (fun x => a.val (-x)) p (fun x => a.s * rel (F x - a.s * a.half x)) := by
  constructor
  · rw [show a.val = fun z => a.s * rel (a.E z + a.s * a.half z) from
      funext fun z => by rw [Gate.val,a.g_eq z]]
    exact ((hj.add ((Jet.lin a.half).mul a.s)).rel_of_zero (by simp [he,hu])).mul a.s
  · rw [show (fun x => a.val (-x)) = fun z => a.s * rel (a.E z - a.s * a.half z) from
      funext fun z => by rw [Gate.val,a.g_neg_eq z]]
    exact ((hj.sub ((Jet.lin a.half).mul a.s)).rel_of_zero (by simp [he,hu])).mul a.s

theorem signed_shallow :
    Shallow (fun x => m.u.s * rel (s.F x + m.u.s * m.u.half x) +
      m.v.s * rel (s.G x + m.v.s * m.v.half x)) ∧
    Shallow (fun x => m.u.s * rel (s.F x - m.u.s * m.u.half x) +
      m.v.s * rel (s.G x - m.v.s * m.v.half x)) := by
  obtain ⟨hu,hu'⟩ := gate_jets m.u s.jetU s.EU s.hu
  obtain ⟨hv,hv'⟩ := gate_jets m.v s.jetV s.EV s.hv
  have he : (fun x => m.u.val x + m.v.val x) = fun x => peak5 x - m.R x := by
    funext z
    rw [m.eq z]
    ring
  have he' : (fun x => m.u.val (-x) + m.v.val (-x)) =
      fun x => peak5 (-x) - m.R (-x) := congrArg (fun f : X → ℝ => fun z => f (-z)) he
  obtain ⟨P,hP⟩ := s.pos
  obtain ⟨Q,hQ⟩ := s.neg
  obtain ⟨U,hU,hshU⟩ := m.sh.jet s.p
  obtain ⟨V,hV,hshV⟩ := m.sh.jet (-s.p)
  have hp := hu.add hv
  have hn := hu'.add hv'
  rw [he] at hp
  rw [he'] at hn
  constructor
  · rw [hp.unique (hP.sub hU)]
    exact ((Shallow.lin P).add (Shallow.hinge (s.w + m.u.half + m.v.half))).sub hshU
  · rw [hn.unique (hQ.comp_neg.sub hV.comp_neg)]
    exact (((Shallow.lin Q).add
      (Shallow.hinge (s.w - m.u.half - m.v.half))).sub hshV).neg_input

end Seam
end MaxFive
end
end

/- SeamLaws -/
section
noncomputable section

namespace MaxFive

/-- Linear parts and even remainders of the two tangential derivatives. -/
structure SeamLaws where
  u : Form X
  v : Form X
  w : Form X
  s : ℝ
  t : ℝ
  c : ℝ
  d : ℝ
  W : X → ℝ
  Z : X → ℝ
  signS : s = 1 ∨ s = -1
  signT : t = 1 ∨ t = -1
  free : ∀ a b e : ℝ, ∃ x, u x = a ∧ v x = b ∧ w x = e
  shW : Shallow W
  shZ : Shallow Z
  evW : ∀ x, W (-x) = W x
  evZ : ∀ x, Z (-x) = Z x
  vanW : ∀ x, v x = 0 → W x = 0
  vanZ : ∀ x, u x = 0 → Z x = 0
  balance : ∀ x, psi (w x + c * v x + W x) (u x) +
    psi (w x + d * u x + Z x) (v x) = psi (w x) (u x + v x)
  pos : ∀ x, s * psi (W x) (w x + c * v x + s * u x) +
    t * psi (Z x) (w x + d * u x + t * v x) = 0
  neg : ∀ x, s * psi (W x) (w x + c * v x - s * u x) +
    t * psi (Z x) (w x + d * u x - t * v x) = 0

def SeamLaws.swap (A : SeamLaws) : SeamLaws where
  u := A.v
  v := A.u
  w := A.w
  s := A.t
  t := A.s
  c := A.d
  d := A.c
  W := A.Z
  Z := A.W
  signS := A.signT
  signT := A.signS
  free a b e := by
    obtain ⟨x,hb,ha,he⟩ := A.free b a e
    exact ⟨x,ha,hb,he⟩
  shW := A.shZ
  shZ := A.shW
  evW := A.evZ
  evZ := A.evW
  vanW := A.vanZ
  vanZ := A.vanW
  balance x := by rw [add_comm (A.v x), add_comm, A.balance]
  pos x := by rw [add_comm, A.pos]
  neg x := by rw [add_comm, A.neg]

namespace Seam

private theorem split_axis {F : X → ℝ} (hf : Shallow F) (w v : Form X)
    (h : ∀ x, v x = 0 → F x = w x) (hv : ∃ y, v y = 1) :
    ∃ (c : ℝ) (W : X → ℝ), Shallow W ∧ (∀ x, W (-x) = W x) ∧
      (∀ x, v x = 0 → W x = 0) ∧ (∀ x, F x = w x + c * v x + W x) := by
  obtain ⟨y, hy⟩ := hv
  obtain ⟨L,hL⟩ := hf.odd
  let c := L y / 2 - w y
  let W := fun x => F x - (w x + c * v x)
  refine ⟨c,W,hf.sub ((Shallow.lin w).add ((Shallow.lin v).mul c)),?_,?_,?_⟩
  · intro x
    let z := x - v x • y
    have hz : v z = 0 := by simp [z,hy]
    have he := hL z
    rw [h z hz, h (-z) (by simp [hz]), map_neg] at he
    simp only [z,map_sub,map_smul,smul_eq_mul] at he
    simp only [W,c,map_neg]
    linear_combination -hL x + he
  · intro x hx
    simp [W,h x hx,hx]
  · intro x
    dsimp only [W]
    ring

private theorem seam_cancel_axis (u v w : Form X)
    (hfree : ∀ a b e : ℝ, ∃ x, u x = a ∧ v x = b ∧ w x = e)
    {s t c d α β : ℝ} {F G W Z : X → ℝ}
    (hF : ∀ x, F x = w x + c * v x + W x)
    (hG : ∀ x, G x = w x + d * u x + Z x)
    (heW : ∀ x, W (-x) = W x) (heZ : ∀ x, Z (-x) = Z x)
    (hvW : ∀ x, v x = 0 → W x = 0) (hvZ : ∀ x, u x = 0 → Z x = 0)
    (h : Shallow (fun x => s * rel (F x + α * u x) + t * rel (G x + β * v x))) :
    ∀ x, s * psi (W x) (w x + c * v x + α * u x) +
      t * psi (Z x) (w x + d * u x + β * v x) = 0 := by
  obtain ⟨K,hK⟩ := h.odd
  let L := K - s • (w + c • v + α • u) - t • (w + d • u + β • v)
  have hl (x : X) : s * psi (W x) (w x + c * v x + α * u x) +
      t * psi (Z x) (w x + d * u x + β * v x) = L x := by
    have e := hK x
    simp only [hF,hG,heW,heZ,map_neg] at e
    have eu := rel_odd (W x) (w x + c * v x + α * u x)
    have ev := rel_odd (Z x) (w x + d * u x + β * v x)
    rw [show w x + c * v x + W x + α * u x = W x + (w x + c * v x + α * u x) by ring,
        show -w x + c * -v x + W x + α * -u x = W x - (w x + c * v x + α * u x) by ring,
        show w x + d * u x + Z x + β * v x = Z x + (w x + d * u x + β * v x) by ring,
        show -w x + d * -u x + Z x + β * -v x = Z x - (w x + d * u x + β * v x) by ring] at e
    simp only [L,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    linear_combination e - s * eu - t * ev
  have h0 (x : X) (hu : u x = 0) (hv : v x = 0) : L x = 0 := by
    simp [← hl, hvW x hv, hvZ x hu]
  have hu (x : X) (hx : u x = 0) : L x = 0 := by
    obtain ⟨y,hyu,hyv,hyw⟩ := hfree 0 0 (w x + c * v x)
    have hxy : u (x-y) = 0 := by simp [hx,hyu]
    have e := hl (x-y)
    rw [hvZ _ hxy, hxy, map_sub, map_sub, hyw, hyv,
      show w x - (w x + c * v x) + c * (v x - 0) + α * 0 = 0 by ring,
      psi_zero_right,psi_zero_left,map_sub,h0 y hyu hyv] at e
    linarith only [e]
  have hv (x : X) (hx : v x = 0) : L x = 0 := by
    obtain ⟨y,hyu,hyv,hyw⟩ := hfree 0 0 (w x + d * u x)
    have hxy : v (x-y) = 0 := by simp [hx,hyv]
    have e := hl (x-y)
    rw [hvW _ hxy, hxy, psi_zero_left, map_sub, map_sub, hyw, hyu,
      show w x - (w x + d * u x) + d * (u x - 0) + β * 0 = 0 by ring,
      psi_zero_right,map_sub,h0 y hyu hyv] at e
    linarith only [e]
  intro x
  obtain ⟨y,hyu,hyv,_⟩ := hfree (u x) 0 0
  have e := hu (x-y) (by simp [hyu])
  rw [map_sub,hv y hyv,sub_zero] at e
  exact (hl x).trans e

variable {m : Single} (s : Seam m)

theorem laws :
    ∃ A : SeamLaws, A.u = m.u.half ∧ A.v = m.v.half ∧ A.w = s.w ∧
      (∀ x, s.F x = s.w x + A.c * m.v.half x + A.W x) ∧
      (∀ x, s.G x = s.w x + A.d * m.u.half x + A.Z x) := by
  obtain ⟨y,hu,hv,_⟩ := s.free 1 1 0
  obtain ⟨c,W,hsW,heW,hvW,hF⟩ := split_axis s.shF s.w m.v.half s.axisU ⟨y,hv⟩
  obtain ⟨d,Z,hsZ,heZ,hvZ,hG⟩ := split_axis s.shG s.w m.u.half s.axisV ⟨y,hu⟩
  have hp := seam_cancel_axis m.u.half m.v.half s.w s.free hF hG heW heZ hvW hvZ
    s.signed_shallow.1
  have hn : Shallow (fun x => m.u.s * rel (s.F x + (-m.u.s) * m.u.half x) +
      m.v.s * rel (s.G x + (-m.v.s) * m.v.half x)) := by
    simpa only [neg_mul,sub_eq_add_neg] using s.signed_shallow.2
  have hq := seam_cancel_axis m.u.half m.v.half s.w s.free hF hG heW heZ hvW hvZ hn
  simp only [neg_mul,← sub_eq_add_neg] at hq
  refine ⟨⟨m.u.half,m.v.half,s.w,m.u.s,m.v.s,c,d,W,Z,m.u.sign,m.v.sign,s.free,
    hsW,hsZ,heW,heZ,hvW,hvZ,?_,hp,hq⟩,rfl,rfl,rfl,hF,hG⟩
  intro x
  rw [← hF, ← hG, s.balance]

end Seam
end MaxFive
end
end

