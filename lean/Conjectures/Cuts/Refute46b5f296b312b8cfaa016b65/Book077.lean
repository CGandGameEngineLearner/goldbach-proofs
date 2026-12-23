import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book072
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book073
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Transforms

universe v
open scoped Classical
variable {F : Type} [Field F] {x y : Wire} {X Y Z : Snapshot.{v} F x y}
  {u w m n : ℕ} {L M : Finset (Table F)}

theorem comp_union (f : Transforms F u L X Y m) (g : Transforms F w M Y Z n) :
    Transforms F (max u w) (↑(L ∪ M) : Set (Table F)) X Z (m + n) := by
  classical
  exact (f.widen (Nat.le_max_left _ _) (fun t ht => Finset.mem_union_left _ ht)).comp
    (g.widen (Nat.le_max_right _ _) (fun t ht => Finset.mem_union_right _ ht))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Transforms
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

open Filter

theorem LocalLaw.with_padding {k : Type} [Field k] {ℓ : ℕ}
    (law : LocalLaw k (ℓ + 1)) (g : ℕ) (hg : 0 < g) :
    ∃ C : ℕ, ∀ᶠ D : ℕ in atTop,
      ∃ (A : ℕ) (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra k L),
        ∀ᶠ T : ℕ in atTop, ∃ r u : ℕ, 0 < r ∧ r * D ^ 2 ≤ 2 * T ∧ 0 < u ∧ T ≤ u * D ^ (2 * C + 1) ∧
          ∀ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra L K),
            A * (1 + 2 * T) ^ A ≤ Fintype.card K →
            ∀ (x y : Wire) (h R : ℕ) (W : ℝ) (P : Input K x y h D T R g W),
              LocalExpansion P u (202 * (2 * C)) (Nat.clog 2 D) ℓ (2 * A) := by
  obtain ⟨C, hC⟩ := law.arbitrary g hg
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (400 * (g + 1))] with D hD scope
  obtain ⟨A, L, _, _, _, hT⟩ := hD
  refine ⟨A, L, inferInstance, inferInstance, inferInstance, ?_⟩
  have twice : Tendsto (fun T : ℕ => 2 * T) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop N] with T ht
    omega
  filter_upwards [twice.eventually hT] with T h
  obtain ⟨r, u, hr, hr', hu, hlo, run⟩ := h
  refine ⟨r, u, hr, hr', hu, (show T ≤ 2 * T by omega).trans hlo, ?_⟩
  intro K _ _ _ field x y h R W P
  exact LocalExpansion.of_packetize P hr scope hr'
    (run K inferInstance inferInstance inferInstance field x y h (101 * W)
      (P.packetize r hr scope hr'))

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {Q : Layer F x y} {D T V t : ℕ} {L θ : ℝ}
  (i : Q.State)

private theorem local_size (v : ((Q.graph i)).V) :
    Fintype.card (((Q.template.scheme)).LocalPin (Prod.fst (Q.data i)) (((Template.Presents.pres (Q.presents i))).vertex v)) = ((Q.graph i)).arity v := by
  rw [← Fintype.card_congr (((Template.Presents.pres (Q.presents i))).pin v)]
  simp only [Diagram.Port, Fintype.card_sum, card_slots, Diagram.arity]

private theorem active (v : ((Q.graph i)).V) :
    Terminal.Active (Q.template.scheme) (Prod.fst (Q.data i)) (((Template.Presents.pres (Q.presents i))).vertex v) ↔ 0 < ((Q.graph i)).arity v := by
  rw [Terminal.Active, ← Fintype.card_pos_iff, local_size]

private theorem live :
    Fintype.card (Terminal.Live (Q.template.scheme) (Prod.fst (Q.data i))) = Fintype.card {v : ((Q.graph i)).V // 0 < ((Q.graph i)).arity v} := by
  let f : {v : ((Q.graph i)).V // 0 < ((Q.graph i)).arity v} → Terminal.Live (Q.template.scheme) (Prod.fst (Q.data i)) :=
    fun v => ⟨((Template.Presents.pres (Q.presents i))).vertex v.val, (active i v.val).mpr v.property⟩
  symm
  refine Fintype.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · exact fun _ _ he => Subtype.ext (((Template.Presents.pres (Q.presents i))).vertex.injective (Subtype.mk.inj he))
  · rintro ⟨v, ⟨j⟩⟩
    obtain ⟨w, hw⟩ := ((Template.Presents.pres (Q.presents i))).cover (((Q.template.scheme)).port (Prod.fst (Q.data i)) v j)
    change ((Template.Presents.pres (Q.presents i))).vertex w = v at hw
    subst v
    exact ⟨⟨w, (active i w).mp ⟨j⟩⟩, rfl⟩

theorem Neutral.terminal (h : Q.Neutral) : Terminal.Neutral (Q.template.scheme) (Prod.fst (Q.data i)) := by
  intro v hn t
  by_cases hv : v ∈ Set.range ((Template.Presents.pres (Q.presents i))).vertex
  · obtain ⟨w, rfl⟩ := hv
    rw [((Template.Presents.pres (Q.presents i))).sample]
    exact h i w (Nat.eq_zero_of_not_pos (mt (active i w).mpr hn)) _
  · exact ((Template.Presents.pres (Q.presents i))).vacant v hv t

theorem Ready.live_bound (h : Q.Ready D T L θ) :
    (Fintype.card (Terminal.Live (Q.template.scheme) (Prod.fst (Q.data i))) : ℝ) * (θ * T) ≤ L := by
  rw [live]
  let f := (Q.board i).charge
  have nonneg (v : ((Q.graph i)).V) : 0 ≤ f v := (by positivity : (0 : ℝ) ≤ ((Q.graph i)).arity v) |>.trans ((Q.board i).cover v)
  let s := Finset.univ.filter (fun v : ((Q.graph i)).V => 0 < ((Q.graph i)).arity v)
  have he : Fintype.card {v : ((Q.graph i)).V // 0 < ((Q.graph i)).arity v} = s.card := Fintype.card_subtype _
  rw [he, ← nsmul_eq_mul, ← Finset.sum_const]
  calc
    _ ≤ ∑ v ∈ s, f v := by
      refine Finset.sum_le_sum fun v hv => ?_
      have hp := (Finset.mem_filter.mp hv).2
      have hg := (Nat.cast_pos.mpr hp).trans_le ((Q.board i).cover v)
      exact ((h.2.2 i).2.2.2 v).2.resolve_left hg.ne'
    _ ≤ ∑ v, f v := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => nonneg v)
    _ ≤ _ := (h.2.2 i).2.1

private theorem Ready.span_bound (h : Q.Ready D T L θ) (w : ((Q.template.scheme)).Span) : ((Q.template.scheme)).width (Prod.fst (Q.data i)) w ≤ D * T := by
  rcases w with ⟨v, j⟩
  by_cases hw : 0 < ((Q.template.scheme)).width (Prod.fst (Q.data i)) (v, j)
  swap
  · exact (Nat.eq_zero_of_not_pos hw).le.trans (Nat.zero_le _)
  obtain ⟨a, ha⟩ := ((Template.Presents.pres (Q.presents i))).cover ⟨(v, j), ⟨0, hw⟩⟩
  change ((Template.Presents.pres (Q.presents i))).vertex a = v at ha
  subst v
  have hcard := local_size i a
  simp only [Scheme.LocalPin, Fintype.card_sigma, Fintype.card_fin] at hcard
  apply le_trans (b := ((Q.graph i)).arity a)
  · rw [← hcard]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  · have hp := ((Q.board i).cover a).trans ((h.2.2 i).2.2.2 a).1
    have ht : (((Q.graph i)).arity a : ℝ) ≤ (D : ℝ) * T := hp.trans (div_le_self (by positivity) (by norm_num))
    exact_mod_cast ht

theorem Ready.terminal (h : Q.Ready D T L θ) (hθ : 0 < θ) (hT : 0 < T) (ht : D * T ≤ 2 ^ t)
    (cap : 2 ^ Q.template.scheme.m + ⌊L / (θ * T)⌋₊*2 ^ (Q.template.scheme.e + t) ≤ V)
    (i : Q.State) : Terminal.Fits (Q.template.scheme) (Q.data i).1 V t ∧ Terminal.Neutral (Q.template.scheme) (Q.data i).1 := by
  refine ⟨⟨fun w => (h.span_bound i w).trans ht, ?_⟩, h.2.1.terminal i⟩
  have hc := Nat.le_floor ((le_div_iff₀ (by positivity : 0 < θ * (T : ℝ))).mpr (h.live_bound i))
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _).trans cap

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent
open Assembly Finset
open scoped Classical

namespace Assembly.Transforms
universe v
variable {F : Type} [Field F] {x y : Wire}

theorem sequence (X : ℕ → Snapshot.{v} F x y) (keys : ℕ → Finset (Table F))
    (cost : ℕ → ℕ) {cap n : ℕ} (hn : 0 < n)
    (step : ∀ i < n, Transforms F cap (keys i) (X i) (X (i + 1)) (cost i)) :
    Transforms F cap (↑((range n).biUnion keys) : Set (Table F))
      (X 0) (X n) (∑ i ∈ range n, cost i) := by
  classical
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ, range_add_one, biUnion_insert]
    have last := (step n (by omega)).widen le_rfl
      (show (↑(keys n) : Set (Table F)) ⊆ ↑(keys n ∪ (range n).biUnion keys) from
        fun t ht => mem_union_left _ ht)
    by_cases hz : n = 0
    · subst n
      simpa using last
    · have first := (ih (Nat.pos_of_ne_zero hz) (fun i hi => step i (by omega))).widen le_rfl
        (show (↑((range n).biUnion keys) : Set (Table F)) ⊆ ↑(keys n ∪ (range n).biUnion keys) from
          fun t ht => mem_union_right _ ht)
      exact first.comp last

end Assembly.Transforms

namespace Rounds
variable {F : Type} [Field F] {x y : Wire}

theorem Layer.install_sequence {k : Val x → Val y → F} {d cap j m : ℕ}
    (P : ℕ → Layer F (copies x d) (copies y d))
    (keys : ℕ → Finset (Table F)) (endKeys : Finset (Table F))
    (cost : ℕ → ℕ) (hj : 0 < j) (hu : 3 ≤ cap)
    (i : (P 0).State) (scalar : F)
    (exactPower : (fun a b => scalar * ((P 0).graph i).eval a b) = power k d)
    (step : ∀ l < j, Transforms F cap (keys l) (P l).snapshot (P (l + 1)).snapshot (cost l))
    (finish : Finishes F cap endKeys (P j).snapshot m) :
    ∃ I : Installation k d, I.u = cap ∧
      I.labels = (range j).biUnion keys ∪ endKeys ∧
      I.labels.card ≤ (∑ l ∈ range j, (keys l).card) + endKeys.card ∧
      I.cost ≤ 140 * ((P 0).snapshot.port.width + d * (wd x + wd y)) +
        (∑ l ∈ range j, cost l) + m + 1 := by
  classical
  let L := (range j).biUnion keys ∪ endKeys
  have run := (Transforms.sequence (fun l => (P l).snapshot) keys cost hj step).widen le_rfl
    (show (↑((range j).biUnion keys) : Set (Table F)) ⊆ ↑L from fun t ht => mem_union_left _ ht)
  have stop := finish.widen (v := cap) (T := (↑L : Set (Table F))) le_rfl
    (fun t ht => mem_union_right _ ht)
  obtain ⟨I, hL, hU, hcost⟩ := (P 0).installation (P j) i scalar exactPower hu run stop
  refine ⟨I, hU, hL, ?_, hcost⟩
  rw [hL]
  exact (card_union_le _ _).trans (Nat.add_le_add_right card_biUnion_le _)

end Rounds
end OAI.LinearAlgebra.MatrixExponent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer

open Assembly Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire}

private theorem choose_rounds {cap j : ℕ} (P : Layer F x y)
    (good : ℕ → Layer F x y → Prop) (start : good 0 P)
    (cost limit : ℕ → ℕ)
    (next : ∀ i < j, ∀ Q : Layer F x y, good i Q →
      ∃ (R : Layer F x y) (L : Finset (Table F)), good (i + 1) R ∧ L.card ≤ limit i ∧
        Transforms F cap L Q.snapshot R.snapshot (cost i)) :
    ∃ (R : ℕ → Layer F x y) (keys : ℕ → Finset (Table F)), R 0 = P ∧
      (∀ i ≤ j, good i (R i)) ∧
      ∀ i < j, (keys i).card ≤ limit i ∧
        Transforms F cap (keys i) (R i).snapshot (R (i + 1)).snapshot (cost i) := by
  induction j with
  | zero =>
    exact ⟨fun _ => P, fun _ => ∅, rfl, fun i hi => (Nat.eq_zero_of_le_zero hi) ▸ start,
      fun i hi => by omega⟩
  | succ j ih =>
    obtain ⟨R, keys, hzero, hgood, hstep⟩ := ih (fun i hi => next i (Nat.lt_succ_of_lt hi))
    obtain ⟨Q, L, hQ, hL, step⟩ := next j (Nat.lt_succ_self _) (R j) (hgood j le_rfl)
    refine ⟨Function.update R (j + 1) Q, Function.update keys j L, ?_, ?_, ?_⟩
    · simpa using hzero
    · intro i hi
      by_cases he : i = j + 1
      · subst i
        simpa using hQ
      · rw [Function.update_of_ne he]
        exact hgood i (by omega)
    · intro i hi
      by_cases he : i = j
      · subst i
        simpa [Function.update_of_ne (show j ≠ j + 1 by omega)] using And.intro hL step
      · rw [Function.update_of_ne he, Function.update_of_ne (show i ≠ j + 1 by omega),
          Function.update_of_ne (show i + 1 ≠ j + 1 by omega)]
        exact hstep i (by omega)

theorem install_rounds {a b : Wire} {k : Val a → Val b → F} {d cap j : ℕ}
    (P : Layer F (copies a d) (copies b d)) (good : ℕ → Layer F (copies a d) (copies b d) → Prop)
    (start : good 0 P) (hj : 0 < j) (hcap : 3 ≤ cap)
    (state : P.State) (z : F)
    (exactPower : (fun x y => z * (P.graph state).eval x y) = power k d)
    (cost limit : ℕ → ℕ)
    (next : ∀ i < j, ∀ Q : Layer F (copies a d) (copies b d), good i Q →
      ∃ (R : Layer F (copies a d) (copies b d)) (L : Finset (Table F)),
        good (i + 1) R ∧ L.card ≤ limit i ∧ Transforms F cap L Q.snapshot R.snapshot (cost i))
    (endCost endLimit : ℕ)
    (terminal : ∀ Q : Layer F (copies a d) (copies b d), good j Q →
      ∃ L : Finset (Table F), L.card ≤ endLimit ∧ Finishes F cap L Q.snapshot endCost) :
    ∃ I : Installation k d, I.u = cap ∧
      I.labels.card ≤ (∑ i ∈ range j, limit i) + endLimit ∧
      I.cost ≤ 140 * (P.snapshot.port.width + d * (wd a + wd b)) +
        (∑ i ∈ range j, cost i) + endCost + 1 := by
  classical
  obtain ⟨R, keys, hzero, hgood, hstep⟩ := choose_rounds P good start cost limit next
  obtain ⟨L, hL, finish⟩ := terminal (R j) (hgood j le_rfl)
  have hin : ∃ state : (R 0).State, (fun x y => z * ((R 0).graph state).eval x y) = power k d := by
    rw [hzero]
    exact ⟨state, exactPower⟩
  obtain ⟨i, hi⟩ := hin
  obtain ⟨I, hu, _, hk, hc⟩ := Layer.install_sequence R keys L cost hj hcap i z hi
    (fun l hl => (hstep l hl).2) finish
  refine ⟨I, hu, hk.trans (Nat.add_le_add ?_ hL), ?_⟩
  · exact sum_le_sum (fun l hl => (hstep l (mem_range.mp hl)).1)
  · simpa only [hzero] using hc

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

open Filter
variable {δ : ℝ} {p : Design δ} {R : ℕ}

def Levels.expense (v : Levels p R) (h : ℝ) (m e q : ℕ) : ℝ :=
  ((p.overhead ^ v.j * v.allocation m : ℕ) : ℝ) *
    ((2 : ℝ) ^ (q * v.group) + h ^ R / (2 : ℝ) ^ v.remaining) +
    v.finalBudget m + (v.batch * e : ℕ)

theorem Levels.expense_le {v : Levels p R} {n T₀ m e q : ℕ} {a b ξ : ℝ}
    (ha : 0 ≤ a) (ok : v.Suits n T₀ a b ξ) :
    let h : ℝ := Nat.clog 2 n
    v.expense h m e q ≤ ((2 : ℝ) ^ (2 * p.groupRate * q) + 1) * v.work m e h a (p.groupRate * q) := by
  let h : ℝ := Nat.clog 2 n
  let A : ℝ := (2 : ℝ) ^ (2 * p.groupRate * q) + 1
  have hpos : 0 < h := zero_lt_one.trans ok.2.1
  have hh : 1 ≤ h := ok.2.1.le
  have hA : 1 ≤ A := le_add_of_nonneg_left (by positivity : 0 ≤ (2 : ℝ) ^ (2 * p.groupRate * q))
  have hheight : h ≤ (2 : ℝ) ^ v.height := ok.2.2.1
  have hgroup : (2 : ℝ) ^ v.group ≤ 2 ^ (2 * p.groupRate) * h ^ (p.groupRate * a) := by
    rcases ok with ⟨_, _, _, _, _, _, _, _, _, _, _, hg, _⟩
    exact hg
  have long : h ^ R / (2 : ℝ) ^ v.remaining ≤ 1 := by
    apply (div_le_one (by positivity)).2
    unfold Levels.remaining
    rw [mul_comm R, pow_mul]
    exact pow_le_pow_left₀ hpos.le hheight _
  have short : (2 : ℝ) ^ (q * v.group) ≤ (2 : ℝ) ^ (2 * p.groupRate * q) * h ^ ((p.groupRate * q : ℕ) * a) := calc
    _ = ((2 : ℝ) ^ v.group) ^ q := by rw [mul_comm, pow_mul]
    _ ≤ ((2 : ℝ) ^ (2 * p.groupRate) * h ^ (p.groupRate * a)) ^ q :=
      pow_le_pow_left₀ (by positivity) hgroup _
    _ = _ := by
      rw [mul_pow, ← pow_mul, ← Real.rpow_mul_natCast hpos.le]
      congr 1
      push_cast
      ring_nf
  have scale : 1 ≤ h ^ ((p.groupRate * q : ℕ) * a) := Real.one_le_rpow hh (by positivity)
  have controls : (2 : ℝ) ^ (q * v.group) + h ^ R / (2 : ℝ) ^ v.remaining ≤ A * h ^ ((p.groupRate * q : ℕ) * a) := by
    unfold A
    rw [add_mul, one_mul]
    exact add_le_add short (long.trans scale)
  let N : ℝ := ((p.overhead ^ v.j * v.allocation m : ℕ) : ℝ)
  have hctrl :
      N * ((2 : ℝ) ^ (q * v.group) + h ^ R / (2 : ℝ) ^ v.remaining) ≤
        A * (N * h ^ ((p.groupRate * q : ℕ) * a)) :=
    (mul_le_mul_of_nonneg_left controls (by unfold N; positivity)).trans_eq (by ring)
  change N * _ + v.finalBudget m + (v.batch * e : ℕ) ≤
    A * (N * h ^ ((p.groupRate * q : ℕ) * a) + v.finalBudget m + (v.batch * e : ℕ))
  have hfinal : 0 ≤ v.finalBudget m := by unfold Levels.finalBudget; positivity
  calc
    _ ≤ A * (N * h ^ ((p.groupRate * q : ℕ) * a)) + A * v.finalBudget m + A * (v.batch * e : ℕ) := add_le_add (add_le_add hctrl (le_mul_of_one_le_left hfinal hA))
        (le_mul_of_one_le_left (by positivity) hA)
    _ = _ := by ring

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

open Filter

theorem dictionary_dominates (C s : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (Nat.clog 2 n) ^ s ≤ Shaving.dictionary n := by
  let S := C + s + 1
  have hS := Shaving.tendsto_height.eventually_ge_atTop ((2 : ℕ) ^ S : ℝ)
  filter_upwards [hS] with n hn
  let h := Nat.clog 2 n
  let t := Nat.clog 2 h
  have hh : h ≤ 2 ^ t := Nat.le_pow_clog (by decide : 1 < 2) _
  have ht : S ≤ t := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (show (2 : ℕ) ^ S ≤ h by exact_mod_cast hn).trans hh
  have hC : C ≤ (2 : ℕ) ^ t := by
    exact (show C ≤ S by unfold S; omega).trans (ht.trans Nat.lt_two_pow_self.le)
  calc
    _ ≤ (2 : ℕ) ^ t * ((2 : ℕ) ^ t) ^ s := Nat.mul_le_mul hC (Nat.pow_le_pow_left hh _)
    _ = (2 : ℕ) ^ (t * (s + 1)) := by rw [pow_mul, pow_succ']
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      change t * (s + 1) ≤ t ^ 2
      rw [pow_two]
      exact Nat.mul_le_mul_left _ (by unfold S at ht; omega)

variable {δ : ℝ} {p : Design δ} {R T₀ : ℕ}
theorem Levels.installed_of_expense {a b ξ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (C : ℝ) (r q B s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : Levels p R) (m : ℕ),
      v.Suits n T₀ a b ξ →
      ∀ (K : Type) [Field K] (x y : Wire) (k : Val x → Val y → K),
      let h : ℝ := Nat.clog 2 n
      let σ := a * δ / 12
      ∀ I : Installation k v.batch,
        I.labels.card ≤ B * (Nat.clog 2 n) ^ s →
        (I.cost : ℝ) ≤ |C| *(Real.log h) ^ r * h ^ σ * v.expense h m (wd x + wd y) q →
        (I.u : ℝ) ≤ |C| *(Real.log h) ^ r * h ^ σ * (p.D * (v.finalWidth : ℝ)) →
        v.Installed n m (p.groupRate * q) a k := by
  let A : ℝ := (2 : ℝ) ^ (2 * p.groupRate * q) + 1
  let σ := a * δ / 12
  have hσ : 0 < σ := by unfold σ; positivity
  have ht := Shaving.tendsto_height
  filter_upwards [dictionary_dominates B s,
    ht.eventually (Shaving.polylog_le (|C| *A) r hσ),
    ht.eventually (Shaving.polylog_le |C| r hσ)] with n hd hc hu v m hv K _ x y k
  dsimp only
  intro I hb hcost harity
  let h : ℝ := Nat.clog 2 n
  let e := wd x + wd y
  have hh : 1 < h := hv.2.1
  have hpos : 0 < h := zero_lt_one.trans hh
  have hlog := (Real.log_pos hh).le
  have hwork : 0 ≤ v.work m e h a (p.groupRate * q) := by
    unfold Levels.work Levels.finalBudget
    positivity
  have hw : 0 ≤ (p.D : ℝ) * v.finalWidth := by positivity
  have he := v.expense_le (q:=q) (m:=m) (e:=e) ha.le hv
  change v.expense h m e q ≤ A * _ at he
  have hsc : h ^ σ * h ^ σ = h ^ (a * δ / 6) := by
    rw [← Real.rpow_add hpos]
    congr 1
    unfold σ
    ring
  refine ⟨I, hb.trans hd, ?_, ?_⟩
  · calc
      _ ≤ _ := hcost
      _ ≤ |C| *(Real.log h) ^ r * h ^ σ * (A * v.work m e h a (p.groupRate * q)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = ((|C| *A) * (Real.log h) ^ r) * h ^ σ * v.work m e h a (p.groupRate * q) := by ring
      _ ≤ h ^ σ * h ^ σ * v.work m e h a (p.groupRate * q) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hwork
      _ = _ := by rw [hsc]
  · calc
      _ ≤ _ := harity
      _ ≤ h ^ σ * h ^ σ * (p.D * (v.finalWidth : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by positivity)) hw
      _ = _ := by rw [hsc]

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

open Filter
variable {δ : ℝ} {p : Design δ} {R n T₀ : ℕ} {a b ξ : ℝ} {v : Levels p R}

theorem Levels.Suits.rounds_pow (ok : v.Suits n T₀ a b ξ) (ha : a ≤ 1) :
    2 ^ v.j ≤ (Nat.clog 2 n) ^ 2 := by
  let h : ℝ := Nat.clog 2 n
  have hh : 1 ≤ h := ok.2.1.le
  have hD : 1 ≤ (p.D : ℝ) := by have := p.large; exact_mod_cast (show 1 ≤ p.D by omega)
  obtain ⟨_, _, _, _, _, _, _, _, hw, _, _, _, _⟩ := ok
  have hj : (2 : ℝ) ^ v.j ≤ h ^ 2 := calc
    _ ≤ (2 : ℝ) ^ (p.gain * v.j) := pow_le_pow_right₀ (by norm_num)
      (Nat.le_mul_of_pos_left _ p.gain_pos)
    _ ≤ (p.D : ℝ) * (2 : ℝ) ^ (p.gain * v.j) := le_mul_of_one_le_left (by positivity) hD
    _ ≤ h ^ (2 * a) := hw
    _ ≤ h ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hh (by linarith)
    _ = _ := Real.rpow_two h
  unfold h at hj
  exact_mod_cast hj

theorem Levels.Suits.rounds_log (ok : v.Suits n T₀ a b ξ) (ha : a ≤ 1) :
    (v.j : ℝ) ≤ 2 / (Real.log 2) * Real.log (Nat.clog 2 n) := by
  have hp : (2 : ℝ) ^ v.j ≤ (Nat.clog 2 n : ℝ) ^ 2 := by exact_mod_cast ok.rounds_pow ha
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hl
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
  exact hl

theorem Levels.installed_of_round_budget (ha : 0 < a) (ha' : a ≤ 1) (hδ : 0 < δ)
    (C : ℝ) (r q B s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : Levels p R) (m : ℕ),
      v.Suits n T₀ a b ξ →
      ∀ (K : Type) [Field K] (x y : Wire) (k : Val x → Val y → K),
      let h : ℝ := Nat.clog 2 n
      let σ := a * δ / 12
      ∀ I : Installation k v.batch,
        I.labels.card ≤ (v.j + 1) * (B * (Nat.clog 2 n) ^ s) →
        (I.cost : ℝ) ≤ (v.j + 2) * (|C| * (Real.log h) ^ r * h ^ σ * v.expense h m (wd x + wd y) q) →
        (I.u : ℝ) ≤ (v.j + 2) * (|C| * (Real.log h) ^ r * h ^ σ * (p.D * (v.finalWidth : ℝ))) →
        v.Installed n m (p.groupRate * q) a k := by
  let J : ℝ := 2 / (Real.log 2) + 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hJ : 0 ≤ J := by unfold J; positivity
  have h := (Real.tendsto_log_atTop.comp Shaving.tendsto_height).eventually_ge_atTop 1
  filter_upwards [h, Levels.installed_of_expense (p:=p) (R:=R) (T₀:=T₀)
    (b:=b) (ξ:=ξ) ha hδ (J*|C|) (r + 1) q B (s + 2)] with n hn go v m ok K _ x y k
  dsimp only
  intro I keys size arity
  let h : ℝ := Nat.clog 2 n
  let σ := a * δ / 12
  have hh : 0 < h := zero_lt_one.trans ok.2.1
  change 1 ≤ Real.log h at hn
  have hlogh : 0 ≤ Real.log h := zero_le_one.trans hn
  have hs : (v.j : ℝ) + 2 ≤ J * Real.log h := by
    have ht := ok.rounds_log ha'
    have htwo := mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 2)
    unfold J
    rw [add_mul]
    exact add_le_add ht (by simpa only [mul_one] using htwo)
  have hcard : (v.j + 1) * (B * (Nat.clog 2 n) ^ s) ≤ B * (Nat.clog 2 n) ^ (s + 2) := calc
    _ ≤ (Nat.clog 2 n) ^ 2 * (B * (Nat.clog 2 n) ^ s) := Nat.mul_le_mul_right _
      (Nat.lt_two_pow_self.trans_le (ok.rounds_pow ha'))
    _ = _ := by rw [pow_add]; ring
  refine go v m ok K x y k I (keys.trans hcard) ?_ ?_
  · have hexp : 0 ≤ v.expense h m (wd x + wd y) q := by
      unfold Levels.expense Levels.finalBudget
      positivity
    calc
      _ ≤ _ := size
      _ ≤ J * Real.log h * (|C| * (Real.log h) ^ r * h ^ σ * v.expense h m (wd x + wd y) q) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      _ = _ := by rw [abs_of_nonneg (mul_nonneg hJ (abs_nonneg C)), pow_succ]; ring
  · calc
      _ ≤ _ := arity
      _ ≤ J * Real.log h * (|C| * (Real.log h) ^ r * h ^ σ * (p.D * (v.finalWidth : ℝ))) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      _ = _ := by rw [abs_of_nonneg (mul_nonneg hJ (abs_nonneg C)), pow_succ]; ring

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

variable {δ : ℝ} {p : Design δ} {R : ℕ} (v : Levels p R)

theorem Levels.host_budget {m addr blocks : ℕ}
    (remain : v.remaining ≤ blocks)
    (seats : 2 ^ (addr + blocks) ≤ p.overhead ^ v.j * v.allocation m) :
    (2 : ℝ) ^ addr ≤ ((p.overhead ^ v.j * v.allocation m : ℕ) : ℝ) / (2 : ℝ) ^ v.remaining := by
  apply (le_div_iff₀ (by positivity)).mpr
  rw [← pow_add]
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.add_le_add_left remain addr)).trans seats

theorem Levels.phase_expense {h W : ℝ} {m e q addr blocks long short ext cost : ℕ}
    (hh : 0 ≤ h) (hW : 0 ≤ W) (remain : v.remaining ≤ blocks)
    (seats : 2 ^ (addr + blocks) ≤ p.overhead ^ v.j * v.allocation m)
    (size : cost ≤ 2 ^ addr * long + 2 ^ (addr + blocks) * short + v.batch * e * ext)
    (hc₁ : (long : ℝ) ≤ W * h ^ R) (hc₂ : (short : ℝ) ≤ W * (2 : ℝ) ^ (q * v.group))
    (hc₃ : (ext : ℝ) ≤ W) :
    (cost : ℝ) ≤ W * v.expense h m e q := by
  let N : ℝ := ((p.overhead ^ v.j * v.allocation m : ℕ) : ℝ)
  have ht : 0 ≤ h ^ R := by positivity
  have a : (2 : ℝ) ^ addr * (long : ℝ) ≤ W * (N * (h ^ R / (2 : ℝ) ^ v.remaining)) := calc
    _ ≤ (N / (2 : ℝ) ^ v.remaining) * (W * h ^ R) :=
      mul_le_mul (v.host_budget remain seats) hc₁ (by positivity) (by positivity)
    _ = _ := by ring
  have b : (2 : ℝ) ^ (addr + blocks) * (short : ℝ) ≤ W * (N * (2 : ℝ) ^ (q * v.group)) := calc
    _ ≤ N * (W * (2 : ℝ) ^ (q * v.group)) :=
      mul_le_mul (by dsimp only [N]; exact_mod_cast seats) hc₂ (by positivity) (by positivity)
    _ = _ := by ring
  have c : ((v.batch * e : ℕ) : ℝ) * (ext : ℝ) ≤ W * ((v.batch * e : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_left hc₃ (by positivity)).trans_eq (mul_comm _ _)
  have hfin : 0 ≤ v.finalBudget m := by unfold Levels.finalBudget; positivity
  calc
    _ ≤ (2 : ℝ) ^ addr * (long : ℝ) + (2 : ℝ) ^ (addr + blocks) * (short : ℝ) + ((v.batch * e : ℕ) : ℝ) * (ext : ℝ) := by
      exact_mod_cast size
    _ ≤ W * (N * (h ^ R / (2 : ℝ) ^ v.remaining)) + W * (N * (2 : ℝ) ^ (q * v.group)) +
        W * ((v.batch * e : ℕ) : ℝ) := add_le_add (add_le_add a b) c
    _ ≤ W * v.expense h m e q := by
      change _ ≤ W * (N * ((2 : ℝ) ^ (q * v.group) + h ^ R / (2 : ℝ) ^ v.remaining) +
        v.finalBudget m + ((v.batch * e : ℕ) : ℝ))
      nlinarith only [mul_nonneg hW hfin]

theorem Levels.terminal_expense {h W : ℝ} {m e q cost : ℕ}
    (hh : 0 ≤ h) (hW : 0 ≤ W)
    (size : (cost : ℝ) ≤ W * (v.finalBudget m + (v.batch * e : ℕ))) :
    (cost : ℝ) ≤ W * v.expense h m e q := by
  apply size.trans
  apply mul_le_mul_of_nonneg_left _ hW
  unfold Levels.expense
  have hp : 0 ≤ ((p.overhead ^ v.j * v.allocation m : ℕ) : ℝ) *
      ((2 : ℝ) ^ (q * v.group) + h ^ R / (2 : ℝ) ^ v.remaining) := by positivity
  linarith only [hp]

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer

open Assembly Finset

variable {F : Type} [Field F] {x y : Wire}

theorem install_with_bounds {k : Val x → Val y → F} {d cap j labelLimit : ℕ}
    (P : Layer F (copies x d) (copies y d))
    (good : ℕ → Layer F (copies x d) (copies y d) → Prop)
    (start : good 0 P) (hj : 0 < j) (hcap : 3 ≤ cap)
    (state : P.State) (z : F)
    (exactPower : (fun a b => z * (P.graph state).eval a b) = power k d)
    (budget : ℝ) (hb : 0 ≤ budget)
    (startCost : ((140 * (P.snapshot.port.width + d * (wd x + wd y)) + 1 : ℕ) : ℝ) ≤ budget)
    (next : ∀ i < j, ∀ Q : Layer F (copies x d) (copies y d), good i Q →
      ∃ (R : Layer F (copies x d) (copies y d)) (L : Finset (Table F)) (u m : ℕ),
        good (i + 1) R ∧ L.card ≤ labelLimit ∧ u ≤ cap ∧ (m : ℝ) ≤ budget ∧
        Transforms F u L Q.snapshot R.snapshot m)
    (terminal : ∀ Q : Layer F (copies x d) (copies y d), good j Q →
      ∃ (L : Finset (Table F)) (u m : ℕ),
        L.card ≤ labelLimit ∧ u ≤ cap ∧ (m : ℝ) ≤ budget ∧ Finishes F u L Q.snapshot m) :
    ∃ I : Installation k d, I.u = cap ∧ I.labels.card ≤ (j + 1) * labelLimit ∧
      (I.cost : ℝ) ≤ (j + 2) * budget := by
  let w := ⌊budget⌋₊
  have next' i (hi : i < j) Q (hQ : good i Q) :
      ∃ (R : Layer F (copies x d) (copies y d)) (L : Finset (Table F)),
        good (i + 1) R ∧ L.card ≤ labelLimit ∧ Transforms F cap L Q.snapshot R.snapshot w := by
    obtain ⟨R, L, u, m, hr, hl, hu, hm, ht⟩ := next i hi Q hQ
    exact ⟨R, L, hr, hl, (ht.mono (Nat.le_floor hm)).widen hu Set.Subset.rfl⟩
  have terminal' Q (hQ : good j Q) :
      ∃ L : Finset (Table F), L.card ≤ labelLimit ∧ Finishes F cap L Q.snapshot w := by
    obtain ⟨L, u, m, hl, hu, hm, ht⟩ := terminal Q hQ
    obtain ⟨f, hf, he⟩ := ht.widen hu Set.Subset.rfl
    exact ⟨L, hl, f, hf.mono (Nat.le_floor hm), he⟩
  obtain ⟨I, hi, hl, hcost⟩ := install_rounds P good start hj hcap state z exactPower
    (fun _ => w) (fun _ => labelLimit) next' w labelLimit terminal'
  simp only [sum_const, card_range, nsmul_eq_mul] at hl hcost
  change I.labels.card ≤ j * labelLimit + labelLimit at hl
  change I.cost ≤ _ + j * w + w + 1 at hcost
  refine ⟨I, hi, hl.trans_eq (by rw [add_mul, one_mul]), ?_⟩
  have hf : (w : ℝ) ≤ budget := Nat.floor_le hb
  have hprod := mul_le_mul_of_nonneg_left hf (show (0 : ℝ) ≤ j by positivity)
  have hc : (I.cost : ℝ) ≤ (140 : ℝ) * (P.snapshot.port.width + d * (wd x + wd y)) +
      (j : ℝ) * w + w + 1 := by exact_mod_cast hcost
  push_cast at startCost
  nlinarith only [hc, startCost, hf, hprod]

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent
open Assembly

variable {F : Type} [Field F] {x y : Wire}

abbrev Rounds.Board.sweep {h : ℕ} (B : Rounds.Board F x y h) : Rounds.Board F x y h :=
  { B with diagram := B.diagram.sweep }

namespace Assembly.Template.Presents
variable {D : Template F} {r : D.format.obj} {B : Rounds.Board F x y D.scheme.h} (p : D.Presents r B)

def sweep : D.sweep.Presents r B.sweep where
  pres := p.pres.sweep
  host := p.host
  vertex := p.vertex
  directed t := by
    change D.scheme.direction r.1 (p.pres.sweepSeats.ends t).1 = t.isRight
    rw [p.pres.sweep_end]
    exact p.directed t
  live := p.live
  closed := p.closed
  reciprocal := p.reciprocal
  edge := p.edge
  core := p.core
  load := p.load

abbrev singleton {t : ℕ} (bound : ∀ v, B.diagram.arity v ≤ 2 ^ t) : Rounds.Layer F x y where
  template := D.sweep
  volume := 2 ^ D.scheme.m + wd x + wd y
  height := D.scheme.h + t
  State := PUnit.{2}
  board _ := B.sweep
  data _ := r
  presents _ := p.sweep
  fits _ := p.fits bound

end Assembly.Template.Presents
end OAI.LinearAlgebra.MatrixExponent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly Coloring Contraction
open scoped Classical

variable {F : Type} [Field F] {a b : Wire} (Q : Layer F a b) (W : Prices F)
  (V t w : ℕ)

def finishCost (c : ℕ) :=
  4 * (Q.template.format.width + 2 * ((Q.template.scheme)).format.width) + c + 4 * ((Q.encoding.payload)).width +
    Terminal.price W ((Q.template.scheme)) V t Q.volume Q.height (((Q.template.scheme)).d + 1) w ((Q.template.scheme)).spanRows

theorem finish {u c : ℕ} {K : Set (Table F)}
    (hu : 3 ≤ u) (hm : 1 ≤ ((Q.template.scheme)).m)
    (ht : 2 ^ (((Q.template.scheme)).d + 1) * ((max (Terminal.height ((Q.template.scheme)) t) Q.height + 1) * (2 ^ ((Q.template.scheme)).m + 2 ^ ((Q.template.scheme)).m)) < 2 ^ W.w)
    (size : Terminal.Dictionary.arity ((Q.template.scheme)) t ≤ u) (label : Terminal.Dictionary.label ((Q.template.scheme)) t ∈ K)
    (ok : ∀ i, Terminal.Fits ((Q.template.scheme)) (Q.data i).1 V t ∧ Terminal.Neutral ((Q.template.scheme)) (Q.data i).1)
    (hw : Terminal.height ((Q.template.scheme)) t < w) (hk : Q.height < w)
    (generate : Map F u K ((Q.template.scheme)).format (Terminal.instruction Q.template.scheme V t (Q.template.scheme.d + 1) w Q.template.scheme.spanRows) (Terminal.orders ((Q.template.scheme)) V t w) c) :
    Finishes F u K Q.snapshot (Q.finishCost W V t w c) := by
  have read : Circuit F Q.template.format ((Q.template.scheme)).format Prod.fst
      (Q.template.format.width + 2 * ((Q.template.scheme)).format.width) := Circuit.project Sum.inl (fun _ _ => rfl)
  have start := ((Map.circuit (L := K) hu read).comp generate).par
    (Map.circuit (L := K) hu (Circuit.id F (Q.encoding.payload)))
  have stop := Terminal.evaluate ((Q.template.scheme)) V t Q.volume Q.height (((Q.template.scheme)).d + 1) w ((Q.template.scheme)).spanRows W hu hm ht size label
  let f (z : Q.encoding.port.obj) :=
    Terminal.value ((Q.template.scheme)) V t Q.volume Q.height (((Q.template.scheme)).d + 1) w ((Q.template.scheme)).spanRows
      (Terminal.orders ((Q.template.scheme)) V t w z.1.1) z.2
  have go : Kernel F u K Q.encoding.port (.wire .unit) (fun z _ => f z) (Q.finishCost W V t w c) :=
    start.then_kernel stop
  refine Q.encoding.finishes go fun i x => ?_
  exact Terminal.value_orders (ok i).1 (Q.fits i) (Q.presents i).pres.proper (Q.presents i).reciprocal
    (ok i).2 hw hk x

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly Coloring Contraction

theorem terminal : ∃ K : ℕ, ∀ (F : Type) [Field F] (x y : Wire) (Q : Layer F x y)
    (W : Prices F) (V t : ℕ),
    let i := Terminal.Rates.Size.mk F Q.template.scheme W V t Q.volume Q.height
    1 ≤ i.S.m → 2 ^ i.p * (i.w * (2 ^ i.S.m + 2 ^ i.S.m)) < 2 ^ W.w →
    (∀ j, Terminal.Fits i.S (Q.data j).1 V t ∧ Terminal.Neutral i.S (Q.data j).1) →
    ∀ (u : ℕ) (L : Set (Table F)), 3 ≤ u → Terminal.arity i.S t i.w ≤ u →
      (↑(Terminal.labels i.S t i.w) : Set (Table F)) ⊆ L →
      Finishes F u L Q.snapshot (4 * Q.snapshot.port.width + i.bound K) := by
  classical
  obtain ⟨K, hK⟩ := Terminal.Rates.terminal
  refine ⟨K, ?_⟩
  intro F _ x y Q W V t i hm hw ok u L hu ha hl
  have room : i.S.m ≤ W.w := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    refine (Nat.le_add_right _ (2 ^ i.S.m)).trans ?_
    exact ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))).trans hw.le
  have size : Terminal.Dictionary.arity i.S t ≤ u := by unfold Terminal.arity at ha; omega
  have label : Terminal.Dictionary.label i.S t ∈ L := hl (by simp [Terminal.labels])
  have build := Terminal.generate i hm room hu ha hl
  obtain ⟨f, hf, he⟩ := Q.finish W V t i.w hu hm hw size label ok
    (Nat.lt_succ_of_le (le_max_left ..)) (Nat.lt_succ_of_le (le_max_right ..)) build
  refine ⟨f, hf.mono ?_, he⟩
  have b : 8 * i.S.format.width + Terminal.orderCost i + i.price ≤ i.bound K := hK i
  change 4 * (Q.template.format.width + 2 * i.S.format.width) + Terminal.orderCost i+
    4 * Q.encoding.payload.width + i.price ≤ 4 * (Q.template.format.pair Q.encoding.payload).width + i.bound K
  rw [Format.width_pair Q.template.format Q.encoding.payload]
  omega

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Packing Finset Rounds
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {a b : Wire}
  {N r s u : ℕ} (X : Data A N r s u a b)

structure Feasible (Y : A.Data a b u) (N r s : ℕ) : Prop where
  allocation : Nonempty (Y.G.Restore N r s)
  core : ∀ v, (Y.G.C v).card ≤ 3
  loopless : ∀ i, Y.G.src i ≠ Y.G.dst i

abbrev Feasible.data {Y : A.Data a b u} (ok : Feasible Y N r s) : Data A N r s u a b :=
  ⟨Y.T, Y.a, Y.b, Y.L, Y.G, Y.Z, Y.raw, Y.q, Classical.choice ok.allocation, ok.core, ok.loopless⟩

abbrev Data.board := Restore.board X.q X.e

namespace Data

theorem charge_le (hB : ∀ t, (X.old.arity (.inr t) : ℝ) ≤ X.L.charge t)
    (hc : ∀ i, (u : ℝ) ≤ X.G.parallelBits i) (hf : ∀ i, (u : ℝ) ≤ X.L.charge i) (z : X.Space) :
    X.board.charge z ≤ X.e.charge z :=
  amount_le _ _ ((X.e.board X.border X.q.tether hB).cover z) (X.e.floor _ le_rfl hc hf z)

theorem ready {p : Rounds.Plan} (X : Data A p.full p.slots p.slots u a b)
    (hp : p.Fits) {T : ℕ} {L : ℝ} (hL : 0 ≤ L) (ht : T ≤ u * p.M)
    (hB : ∀ t, (X.old.arity (.inr t) : ℝ) ≤ X.L.charge t)
    (hc : ∀ i, (u : ℝ) ≤ X.G.parallelBits i) (hf : ∀ i, (u : ℝ) ≤ X.L.charge i)
    (bound : X.G.Bounded 3 p.full T)
    (hw : (X.G.X : ℝ) ≤ (p.ρ * p.A * (1 + (p.d : ℝ)) ^ 2 + p.loss * ((p.A + 1) / Real.sqrt p.D)) * L)
    (hZ : X.L.Z ≤ p.A / Real.sqrt p.D * L)
    (hsq : (∑ i, X.L.charge i ^ 2) ≤ (p.A : ℝ) * L * T)
    (hmax : ∀ i, X.L.charge i ≤ (p.A : ℝ) * p.D * T) :
    X.board.Ready 5 p.D (2 ^ p.p * T) (L / (2 : ℝ) ^ p.v) p.floor := by
  obtain ⟨mass, sq, mx⟩ := Rounds.Plan.restored hp X.e hL bound hw hZ hsq hmax
  have he := X.charge_le hB hc hf
  refine ⟨fun v => (Tether.adj_degree _ _ X.core v).trans (by decide : 4 ≤ 5), ?_, ?_, ?_⟩
  · exact (sum_le_sum fun z _ => he z).trans mass
  · refine le_trans ?_ sq
    exact sum_le_sum fun z _ => pow_le_pow_left₀ ((Nat.cast_nonneg _).trans (X.board.cover z)) (he z) 2
  · intro z
    refine ⟨(he z).trans (mx z), ?_⟩
    change amount u _ = 0 ∨ _ ≤ amount u _
    unfold amount
    split
    · exact .inl rfl
    · exact .inr ((p.floor_le T u ht).trans (le_max_right _ _))

end Data

variable {I : Type 1} (xs : I → Data A N r s u a b) (t : ℕ)
    (cap : ∀ i v, (xs i).board.diagram.arity v ≤ 2 ^ t)

abbrev rawLayer : Layer F a b where
  template := (result A N r s u)
  volume := 2 ^ ((result A N r s u)).scheme.m + wd a + wd b
  height := D.scheme.h + t
  State := I
  board i := (xs i).board
  data i := (xs i).frame
  presents i := (xs i).pres
  fits i := (xs i).pres.fits (cap i)

private abbrev swept (Z : Layer F a b) : Layer F a b :=
  { Z with
    template := Z.template.sweep
    board := fun i => (Z.board i).sweep
    presents := fun i => (Z.presents i).sweep }

abbrev layer := swept (rawLayer xs t cap)

theorem ready {g T : ℕ} {L θ : ℝ} (hr : ∀ i, (xs i).board.Ready 5 g T L θ) :
    (layer xs t cap).Ready g T L θ ∧ (layer xs t cap).Loopless := by
  refine ⟨⟨rfl, ?_, hr⟩, ?_⟩
  · intro i v hv z
    exact (xs i).board.diagram.sweep_neutral v hv z
  · intro i e
    exact (xs i).e.route_loopless (xs i).border (xs i).q.tether (xs i).loopless e

private theorem sweep_stage (Z : Layer F a b) {w : ℕ} {K : Set (Table F)} (hw : 3 ≤ w)
    (hfit : 2 * Z.template.scheme.ℓ ≤ w) (ok : Z.encoding.sweepTable ∈ K) :
    Transforms F w K Z.snapshot (swept Z).snapshot Z.encoding.sweepCost :=
  Z.encoding.sweep_stage hw hfit ok

theorem withdraw {w : ℕ} {K : Set (Table F)} (hw : 3 ≤ w) (hfit : 2 * (script A.scheme).width ≤ w)
    (ok : (rawLayer xs t cap).encoding.sweepTable ∈ K) :
    Transforms F w K (rawLayer xs t cap).snapshot (layer xs t cap).snapshot
      (rawLayer xs t cap).encoding.sweepCost :=
  sweep_stage (rawLayer xs t cap) hw hfit ok

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {D : Template F} (A : Attachment D) (N r s : ℕ)

abbrev lineBits := A.k + (1 + A.e)
abbrev Line := B A.k × B A.e

def code {a b l : ℕ} (h : a + b ≤ l) : B a × B b ↪ B l :=
  (Match.rowIndex a b).symm.toEmbedding.trans (Fin.castLEEmb (Nat.pow_le_pow_right (by decide) h))

def fromLine : Line A ↪ B (lineBits A) := code (by unfold lineBits; omega)

def toLine (x : B A.ℓ) (i : Line A) : B (bits r s (Tether.width N r s)) × B (lineBits A) :=
  (destination A N r s x i.1, code (a := 0) (b := 1 + A.e) (by unfold lineBits; omega)
    (0, Chain.Frame.pair A.e ((A.decode x).direction i.1 i.2, i.2)))

def lineSize (x : B A.ℓ) (i : Line A) :=
  if (A.decode x).peer i.1 i.2 = none then (A.decode x).width i.1 i.2 else 0

def line (t : ((A.scheme)).Span) : Line A := (t.1.2.2, t.2)

def text (raw : A.format.obj) (t : ((A.scheme)).Span) : B A.ℓ := raw.2 t.1.1 t.1.2.1

omit [Field F] in
theorem size_eq (raw : A.format.obj) (t : ((A.scheme)).Span) :
    lineSize A (text A raw t) (line A t) = ((A.scheme)).borderLen (A.rows raw) t := by
  unfold Scheme.borderLen Scheme.peer
  simp only [Option.map_eq_none_iff]
  rfl

abbrev oldRow := ((A.scheme)).row (l := lineBits A) (show A.k + A.e ≤ A.k + (1 + A.e) by omega)

def newRow (u : ℕ) (raw : A.format.obj) :=
  (result A N r s u).scheme.row (l := lineBits A) (show 0 + (1 + A.e) ≤ A.k + (1 + A.e) by omega) ∘
    shift A N r s u raw

theorem unpack (u : ℕ) (raw : A.format.obj) (t : ((A.scheme)).Span) :
    let tag := toLine A N r s (text A raw t) (line A t)
    Match.rowIndex D.scheme.m (bits r s (Tether.width N r s)) (shift A N r s u raw t).1.1 = (t.1.1, tag.1) ∧
      Match.rowIndex D.scheme.h (lineBits A) (oldRow A t) = (t.1.2.1, fromLine A (line A t)) ∧
      Match.rowIndex D.scheme.h (lineBits A) (newRow A N r s u raw t) = (t.1.2.1, tag.2) :=
  ⟨(Match.rowIndex _ _).apply_symm_apply _, (Match.rowIndex _ _).apply_symm_apply _,
    (Match.rowIndex _ _).apply_symm_apply _⟩

def header (w : ℕ) (x : B A.ℓ) (k : B D.scheme.h) (t : Bool) (i : Line A) :
    (SpanPlan.header w (bits r s (Tether.width N r s)) (D.scheme.h + lineBits A)).obj :=
  (if t then 0 else (toLine A N r s x i).1, Fin.ofNat _ (lineSize A x i),
    (Match.rowIndex _ _).symm (k, fromLine A i))

def program (w : ℕ) : SpanProgram ((A.scheme)) (bits r s (Tether.width N r s)) w (lineBits A) := fun x k =>
  (fun q => if h : ∃ i, 0 < lineSize A x i ∧ fromLine A i = q then header A N r s w x k false h.choose
    else (0, 0, 0),
   fun p q => if h : ∃ i, 0 < lineSize A x i ∧ toLine A N r s x i = (p, q) then header A N r s w x k true h.choose
    else (0, 0, 0))

namespace Data
variable {A N r s} {a b : Wire} {u : ℕ} (X : Data A N r s u a b)

theorem shift_inj {t t' : ((A.scheme)).Span} (ht : 0 < ((A.scheme)).borderLen (A.rows X.raw) t) (ht' : 0 < ((A.scheme)).borderLen (A.rows X.raw) t')
    (eq : shift A N r s u X.raw t = shift A N r s u X.raw t') : t = t' := by
  have zero (t : ((A.scheme)).Span) (ht : 0 < ((A.scheme)).borderLen (A.rows X.raw) t) :
      ∃ j, (X.p.boundary j).val.1 = t ∧ (X.p.boundary j).val.2.val = 0 := by
    unfold Scheme.borderLen at ht
    split at ht
    · rename_i ha
      obtain ⟨j, hj⟩ := X.p.boundary.surjective ⟨⟨t, ⟨0, ht⟩⟩, ha⟩
      exact ⟨j, by rw [hj], by rw [hj]⟩
    · contradiction
  obtain ⟨i, rfl, hi⟩ := zero t ht
  obtain ⟨j, rfl, hj⟩ := zero t' ht'
  have ha := X.boundary_shift i
  have hb := X.boundary_shift j
  have es := ha.1.trans (eq.trans hb.1.symm)
  have en := ha.2.1.trans (hi.trans (hj.symm.trans hb.2.1.symm))
  have hw := (Fin.heq_ext_iff (congrArg (((Template.scheme (result A N r s u))).width X.frame.1) es)).mpr en
  rw [X.pres.pres.boundary.injective (Subtype.ext (Sigma.ext es hw))]

theorem target_inj (v : B D.scheme.m) (k : B D.scheme.h) {i j : Line A}
    (hi : 0 < lineSize A (X.raw.2 v k) i) (hj : 0 < lineSize A (X.raw.2 v k) j)
    (he : toLine A N r s (X.raw.2 v k) i = toLine A N r s (X.raw.2 v k) j) : i = j := by
  let t (x : Line A) : ((A.scheme)).Span := ((v, k, x.1), x.2)
  have pos (x : Line A) (h : 0 < lineSize A (X.raw.2 v k) x) : 0 < ((A.scheme)).borderLen (A.rows X.raw) (t x) :=
    h.trans_eq (size_eq A X.raw (t x))
  obtain ⟨ha, hb⟩ := Prod.mk.inj he
  have eq : shift A N r s u X.raw (t i) = shift A N r s u X.raw (t j) := by
    have hp := (code (show 0 + (1 + A.e) ≤ lineBits A by unfold lineBits; omega)).injective hb
    have hk := congrArg Prod.snd hp
    exact Prod.ext (Prod.ext (congrArg (combine v) ha) rfl) hk
  exact congrArg (line A) (X.shift_inj (pos i hi) (pos j hj) eq)

end Data
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} (X : Data A N r s u a b) (w : ℕ)

theorem outbound (t : ((A.scheme)).Span) (ht : 0 < ((A.scheme)).borderLen (A.rows X.raw) t) :
    ((program A N r s w)).send (A.rows X.raw) t.1.1 (oldRow A t) = header A N r s w (text A X.raw t) t.1.2.1 false (line A t) := by
  have h := (unpack A N r s u X.raw t).2.1
  let q := Match.rowIndex D.scheme.h (lineBits A) (oldRow A t)
  change ((program A N r s w) (X.raw.2 t.1.1 q.1) q.1).1 q.2 = _
  unfold q
  rw [h]
  let l := text A X.raw t
  let i := line A t
  have he : ∃ j, 0 < lineSize A l j ∧ fromLine A j = fromLine A i :=
    ⟨i, by rwa [size_eq], rfl⟩
  have eq : he.choose = i := (fromLine A).injective he.choose_spec.2
  exact (dite_eq_left he).trans (congrArg (header A N r s w l t.1.2.1 false) eq)

theorem inbound (t : ((A.scheme)).Span) (ht : 0 < ((A.scheme)).borderLen (A.rows X.raw) t) :
    ((program A N r s w)).take (A.rows X.raw) ((shift A N r s u X.raw) t).1.1 (newRow A N r s u X.raw t) =
      header A N r s w (text A X.raw t) t.1.2.1 true (line A t) := by
  obtain ⟨hp, _, hq⟩ := unpack A N r s u X.raw t
  let p := Match.rowIndex D.scheme.m (bits r s (Tether.width N r s)) ((shift A N r s u X.raw) t).1.1
  let q := Match.rowIndex D.scheme.h (lineBits A) (newRow A N r s u X.raw t)
  change ((program A N r s w) (X.raw.2 p.1 q.1) q.1).2 p.2 q.2 = _
  unfold p q
  rw [hp, hq]
  let l := text A X.raw t
  let i := line A t
  have pos : 0 < lineSize A l i := ht.trans_eq (size_eq A X.raw t).symm
  have he : ∃ j, 0 < lineSize A l j ∧ toLine A N r s l j = toLine A N r s l i := ⟨i, pos, rfl⟩
  have eq : he.choose = i := X.target_inj t.1.1 t.1.2.1 he.choose_spec.1 pos he.choose_spec.2
  exact (dite_eq_left he).trans (congrArg (header A N r s w l t.1.2.1 true) eq)

theorem out_used (v : B D.scheme.m) (i : B (D.scheme.h + (lineBits A))) (h : 0 < (((program A N r s w)).send (A.rows X.raw) v i).2.1.val) :
    ∃ t, 0 < ((A.scheme)).borderLen (A.rows X.raw) t ∧ t.1.1 = v ∧ oldRow A t = i := by
  let q := Match.rowIndex D.scheme.h (lineBits A) i
  let l := X.raw.2 v q.1
  have hp : ∃ j, 0 < lineSize A l j ∧ fromLine A j = q.2 := by
    by_contra he
    have hz : ((program A N r s w)).send (A.rows X.raw) v i = (0, 0, 0) := dite_eq_right he
    rw [hz] at h
    exact Nat.lt_irrefl 0 h
  obtain ⟨j, hj, he⟩ := hp
  let t : ((A.scheme)).Span := ((v, q.1, j.1), j.2)
  refine ⟨t, hj.trans_eq (size_eq A X.raw t), rfl, (Match.rowIndex _ _).injective ?_⟩
  exact ((unpack A N r s u X.raw t).2.1).trans (Prod.ext rfl he)

theorem in_used (v : B (D.scheme.m + (bits r s (Tether.width N r s)))) (i : B (D.scheme.h + (lineBits A))) (h : 0 < (((program A N r s w)).take (A.rows X.raw) v i).2.1.val) :
    ∃ t, 0 < ((A.scheme)).borderLen (A.rows X.raw) t ∧ ((shift A N r s u X.raw) t).1.1 = v ∧ newRow A N r s u X.raw t = i := by
  let p := Match.rowIndex D.scheme.m (bits r s (Tether.width N r s)) v
  let q := Match.rowIndex D.scheme.h (lineBits A) i
  let l := X.raw.2 p.1 q.1
  have hp : ∃ j, 0 < lineSize A l j ∧ toLine A N r s l j = (p.2, q.2) := by
    by_contra he
    have hz : ((program A N r s w)).take (A.rows X.raw) v i = (0, 0, 0) := dite_eq_right he
    rw [hz] at h
    exact Nat.lt_irrefl 0 h
  obtain ⟨j, hj, he⟩ := hp
  let t : ((A.scheme)).Span := ((p.1, q.1, j.1), j.2)
  obtain ⟨ha, _, hb⟩ := unpack A N r s u X.raw t
  obtain ⟨ha', hb'⟩ := Prod.mk.inj he
  exact ⟨t, hj.trans_eq (size_eq A X.raw t),
    (Match.rowIndex _ _).injective (ha.trans (Prod.ext rfl ha')),
    (Match.rowIndex _ _).injective (hb.trans (Prod.ext rfl hb'))⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} {A : Attachment D} {N r s u : ℕ}
  {a b : Wire} (X : Data A N r s u a b)

theorem certifies {V k w : ℕ} (fit : ((A.scheme)).Fits (A.rows X.raw) V k) (hw : k < w) :
    SpanPlan.Spec X.p X.pres.pres (Match.rowIndex D.scheme.m (bits r s (Tether.width N r s))) (shift A N r s u X.raw)
      (fun _ => 0) (oldRow A) (newRow A N r s u X.raw)
      ((program A N r s w).send (A.rows X.raw)) ((program A N r s w).take (A.rows X.raw)) := by
  have width (t : ((A.scheme)).Span) (b : Bool) :
      (header A N r s w (text A X.raw t) t.1.2.1 b (line A t)).2.1.val = ((A.scheme)).borderLen (A.rows X.raw) t := by
    change lineSize A (text A X.raw t) (line A t) % 2 ^ w = _
    rw [size_eq, Nat.mod_eq_of_lt]
    exact (((A.scheme)).border_le _ _).trans_lt ((fit.2 _).trans_lt (Nat.pow_lt_pow_right (by decide) hw))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, X.out_used _, X.in_used _⟩
  · intro t _
    exact congrArg Prod.fst (unpack A N r s u X.raw t).1
  · intro i
    obtain ⟨ht, hi, _⟩ := X.boundary_shift i
    exact ⟨ht, hi.trans (zero_add _).symm⟩
  · intro t t' _ _ _ he
    exact (((A.scheme)).row_less _ _ _).mpr he
  · intro t t' _ _ _ he
    left
    exact (((Template.scheme (result A N r s u))).row_less (show 0 + (1 + A.e) ≤ A.k + (1 + A.e) by omega) _ _).mp he
  · intro t ht
    rw [X.outbound _ _ ht]
    exact ⟨(congrArg Prod.snd (unpack A N r s u X.raw t).1).symm, width _ false, rfl⟩
  · intro t ht
    rw [X.inbound _ _ ht]
    exact ⟨rfl, width _ true, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {D : Template F} (A : Attachment D) (N r s w : ℕ)

abbrev Commands := Payload.Script (D.scheme.m) ((D.scheme.m) + (bits r s (Tether.width N r s))) (bits r s (Tether.width N r s)) w ((D.scheme.h) + lineBits A)

def commands (raw : A.format.obj) : (Commands A N r s w).obj :=
  (program A N r s w).commands (A.rows raw)

def commandSize := SpanProgram.size A.scheme (bits r s (Tether.width N r s)) w (lineBits A)

def commandCost (u v c : ℕ) :=
  20 * A.format.width + (cost A N r s u v c +
    (4 * (A.format.width + 2 * A.scheme.format.width) + SpanProgram.cost A.scheme (bits r s (Tether.width N r s)) w (lineBits A)))

private theorem rows_net :
    Circuit F A.format A.scheme.format A.rows (A.format.width + 2 * A.scheme.format.width) := by
  let tap : A.scheme.format.pins → A.format.pins
    | (i, .inl j) => .inl (.inl (i, .inl j))
    | (i, .inr j) => .inr (i, j)
  exact Circuit.project tap (by rintro _ ⟨i, j|j⟩ <;> rfl)

variable {A N r s w} {u : ℕ} {a b : Wire}

theorem joint :
    ∃ gate : Table F, ∀ {t v c : ℕ} {L : Set (Table F)}, 3 ≤ t → gate ∈ L →
      (program A N r s w).gate ∈ L → gateWidth A N r s ≤ t → commandSize A N r s w ≤ t →
      Access F t L ((D.scheme.m) + D.scheme.d) v c → 2 ^ (D.scheme.h) * (Letters A).width ≤ v →
      Computes F t L A.format ((result A N r s u).format.pair (Commands A N r s w))
        (fun X : Data A N r s u a b => X.raw) (fun X => (X.frame, commands A N r s w X.raw))
        (fun _ => 1) (commandCost A N r s w u v c) := by
  obtain ⟨gate, hg⟩ := control (A := A) (N := N) (r := r) (s := s) (a := a) (b := b) (u := u)
  refine ⟨gate, ?_⟩
  intro t v c L ht ha hb hf hk hw hr
  have step := hg ht ha hf hw hr
  have part := (Map.circuit (L := L) ht (rows_net A)).comp
    ((program A N r s w).action ht hk hb)
  have cmd := Computes.of_map (x := fun X : Data A N r s u a b => X.raw)
    (y := fun X => commands A N r s w X.raw) part (fun _ => rfl)
  have k := Computes.pair ht step cmd
  simp only [one_mul] at k
  exact k

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Packing

variable {F : Type} [Field F] {D : Template F} (A : Attachment D) (N r s : ℕ)

def maskWidth (j : ℕ) := 2 ^ radius j * (2 ^ radius j + 2 ^ j * 2)

theorem mask_eq (j : ℕ) : (Preview j).width = maskWidth j := by
  simp only [Preview, Equalities, Group.Flags, Format.width_pair, Format.width_vec]
  rw [Format.width_bit, maskWidth]; ring

theorem hint_eq (i j : ℕ) : (Hint i j).width = 2 + i + j := by
  simp only [Hint, Format.width_pair, Format.width_addr]
  rw [Format.width_bit]; omega

omit [Field F] in
theorem letters_eq : (Letters A).width = 2 ^ radius (D.scheme.d) * (A.ℓ) := by
  rw [Letters, Window.Walks, Format.width_vec, Format.width_addr]

omit [Field F] in
theorem query_eq : (Query A N r s).width = (D.scheme.h) + (bits r s (Tether.width N r s)) + 1 + maskWidth (D.scheme.d) + 2 ^ radius (D.scheme.d) * (A.ℓ) := by
  rw [Query, Question, Format.width_pair, Format.width_pair, Format.width_pair, Format.width_pair,
    Format.width_addr, Format.width_addr, Format.width_bit, mask_eq, letters_eq]
  omega

omit [Field F] in
theorem reply_eq : (Reply A N r s).width = (((script A.scheme))).width + 1 + 8 * (2 + (D.scheme.d) + (bits r s (Tether.width N r s))) := by
  rw [Reply, Output, Format.width_pair, Format.width_pair Format.bit (.vec 3 _),
    Format.width_addr, Format.width_bit, Format.width_vec, hint_eq]
  omega

omit [Field F] in
private theorem source_eq :
    (Source A).width = 2 ^ (D.scheme.m) * (1 + 2 ^ (D.scheme.d) * (2 * (D.scheme.m) + 2) + 2 ^ (D.scheme.h) * (A.ℓ)) := by
  simp only [Source, Raw, Neighborhood.Rows, Group.Flags, Scheme.format, Format.width_pair,
    Format.width_vec, Format.width_addr]
  rw [Format.width_bit]; ring

omit [Field F] in
private theorem gathered_eq :
    (Gathered A).width = 2 ^ (D.scheme.m) * (1 + maskWidth (D.scheme.d) + 2 ^ (D.scheme.d) * (D.scheme.m) + 2 ^ (D.scheme.h) * (Letters A).width) := by
  unfold Gathered
  rw [Format.width_pair, Format.width_pair, Format.width_vec, Format.width_bit, Format.width_vec, mask_eq,
    Fmt.width_rows]
  ring

omit [Field F] in
private theorem prepare_eq :
    (ReadyQueries A N r s).width = 2 ^ (D.scheme.m) * (2 ^ (D.scheme.d) * (D.scheme.m)) + 2 ^ ((D.scheme.m) + (bits r s (Tether.width N r s))) * 2 ^ (D.scheme.h) * (Query A N r s).width := by
  rw [ReadyQueries, Queries, Neighborhood.Rows, Format.width_pair, Format.width_vec, Format.width_vec,
    Format.width_addr, Format.width_vec, Format.width_vec, mul_assoc]

omit [Field F] in
private theorem answer_eq :
    (RawReply A N r s).width = 2 ^ (D.scheme.m) * (2 ^ (D.scheme.d) * (D.scheme.m)) + 2 ^ ((D.scheme.m) + (bits r s (Tether.width N r s))) * 2 ^ (D.scheme.h) * (Reply A N r s).width := by
  rw [RawReply, Replies, Neighborhood.Rows, Format.width_pair, Format.width_vec, Format.width_vec,
    Format.width_addr, Format.width_vec, Format.width_vec, mul_assoc]

def hostWork (M₀ D₀ z : ℕ) :=
  28 * (2 ^ D₀ * (M₀ + 2) + 2) + 8 * (1 + 2 ^ D₀ * (2 * M₀ + 2)) + 4 + 4 * (100 + (M₀ + 2 ^ radius D₀)) ^ 60 +
    4 * (1 + maskWidth D₀ + 39 * (2 ^ D₀ * M₀)) + 4 * Install.localCost (2 ^ D₀ + (2 + D₀ + z)) * 2 ^ z * (8 * (M₀ + z + 2) + 2)

def blockWork :=
  28 * (D.scheme.ℓ + D.count + (A.ℓ)) + 16 * (A.ℓ) + 4 * (Letters A).width +
    2 ^ (bits r s (Tether.width N r s)) * (1 + 137 * (Query A N r s).width + 5 * (Reply A N r s).width +
      8 * Install.localCost (2 ^ (D.scheme.d) + (2 + (D.scheme.d) + (bits r s (Tether.width N r s)))) * (((script A.scheme))).width)

theorem command_price (u w v c : ℕ) :
    commandCost A N r s w u v c = 2 ^ (D.scheme.m) * hostWork (D.scheme.m) (D.scheme.d) (bits r s (Tether.width N r s)) + 2 ^ ((D.scheme.m) + (D.scheme.h)) * blockWork A N r s +
      3 * Window.readCost (D.scheme.m) (D.scheme.d) v c + SpanProgram.cost A.scheme (bits r s (Tether.width N r s)) w (lineBits A) := by
  have hu := (result A N r s u).width
  change _ = 2 ^ ((D.scheme.m) + (bits r s (Tether.width N r s))) * (8 * ((D.scheme.m) + (bits r s (Tether.width N r s)) + 2) + 2 + 2 ^ (D.scheme.h) * ((((script A.scheme))).width + (((script A.scheme))).width)) at hu
  have hm : (Neighborhood.Rows (D.scheme.m) (D.scheme.d)).width = 2 ^ (D.scheme.m) * (2 ^ (D.scheme.d) * (D.scheme.m)) := by
    rw [Neighborhood.Rows, Format.width_vec, Format.width_vec, Format.width_addr]
  have hs : A.scheme.format.width = 2 ^ (D.scheme.m) * (2 ^ (D.scheme.d) * (D.scheme.m) + 2 ^ (D.scheme.h) * (A.ℓ)) := by
    rw [Scheme.format, Fmt.width_rows, Format.width_addr]
  unfold commandCost cost queryCost hostWork blockWork
  rw [source_eq, gathered_eq, prepare_eq, answer_eq, A.width, D.width, hu, hm, hs, readsBound, hint_eq,
    Format.width_vec, Format.width_bit]
  generalize (100 + ((D.scheme.m) + 2 ^ radius (D.scheme.d))) ^ 60 = M
  simp only [pow_add]
  ring

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Packing Rounds.Contraction

def hostRate (m d l W v : ℕ) :=
  hostWork m d l + 3 * (4000 * (1 + W) * 2 ^ d * (1 + v) +
    4 * 2 ^ d * (100 + (m + d + 3 * m + 1)) ^ 200 + 1100 * 2 ^ d * (m + d + 1) + 1000 * 2 ^ d * m) +
    4 * 2 ^ d * m + 136 * 2 ^ l * (m + l + l) + 4 * 2 ^ l * (8 * (m + l + 2) + 2)

variable {F : Type} [Field F] {D : Template F} (A : Attachment D) (N r s : ℕ)

def stageCost (u w : ℕ) (a b : Wire) (k t : ℕ) (W : Prices F) :=
  let v := 2 ^ (D.scheme.h) * (Letters A).width
  commandCost A N r s w u v (W.fee ((D.scheme.m) + D.scheme.d) v) +
    W.shipment (result A N r s u).format.width (D.scheme.m) (Attachment.volume a b (D.scheme.m)) k ((D.scheme.m) + (bits r s (Tether.width N r s))) (Attachment.volume a b ((D.scheme.m) + (bits r s (Tether.width N r s)))) ((D.scheme.h) + t) (bits r s (Tether.width N r s)) w ((D.scheme.h) + lineBits A)

def blockRate (w W : ℕ) :=
  blockWork A N r s +
    3 * ((4000 * (1 + W) + 2100) * 2 ^ (D.scheme.d) + 1000) * (Letters A).width +
    (1 + 4 * A.ℓ + 137 * (A.ℓ + (D.scheme.h)) + 13 * (1 + 2 ^ (bits r s (Tether.width N r s))) * 2 ^ (lineBits A) * ((bits r s (Tether.width N r s)) + w + ((D.scheme.h) + (lineBits A)))) +
    4 * (1 + 2 ^ (bits r s (Tether.width N r s))) * (2 ^ ((lineBits A) + (bits r s (Tether.width N r s))) * (100 + (2 * ((D.scheme.h) + (lineBits A)) + (bits r s (Tether.width N r s)) + w)) ^ 140 + 35 * (w + 2 ^ (bits r s (Tether.width N r s)) * w + 2 ^ (lineBits A) * ((bits r s (Tether.width N r s)) + 3 * w))) +
    8 * 2 ^ (bits r s (Tether.width N r s)) * (script A.scheme).width

theorem price (u w : ℕ) (W : Prices F) :
    let v := 2 ^ (D.scheme.h) * (Letters A).width
    commandCost A N r s w u v (W.fee ((D.scheme.m) + (D.scheme.d)) v) + 4 * (result A N r s u).format.width ≤
      2 ^ (D.scheme.m) * hostRate (D.scheme.m) (D.scheme.d) (bits r s (Tether.width N r s)) W.W (W.w ^ W.power) + 2 ^ ((D.scheme.m) + (D.scheme.h)) * blockRate A N r s w W.W := by
  dsimp only
  have he := (result A N r s u).width
  change _ = 2 ^ ((D.scheme.m) + (bits r s (Tether.width N r s))) * (8 * ((D.scheme.m) + (bits r s (Tether.width N r s)) + 2) + 2 + 2 ^ (D.scheme.h) * ((script A.scheme).width + (script A.scheme).width)) at he
  rw [command_price, SpanProgram.price, SpanPlan.emit_price, he]
  unfold hostRate blockRate Window.readCost gatherCost Prices.fee
  simp only [pow_add]
  generalize (100 + ((D.scheme.m) + (D.scheme.d) + 3 * (D.scheme.m) + 1)) ^ 200 = C
  generalize (100 + (2 * ((D.scheme.h) + (lineBits A)) + (bits r s (Tether.width N r s)) + w)) ^ 140 = R
  have pad : 140 * (2 ^ (D.scheme.m) + 2 ^ (D.scheme.m) * 2 ^ (bits r s (Tether.width N r s))) * (w + 2 ^ (bits r s (Tether.width N r s)) * w) ≤ 2 ^ (D.scheme.h) * (140 * (2 ^ (D.scheme.m) + 2 ^ (D.scheme.m) * 2 ^ (bits r s (Tether.width N r s))) * (w + 2 ^ (bits r s (Tether.width N r s)) * w)) :=
    Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  ring_nf at pad ⊢
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Packing Rounds.Contraction

structure Measure where
  F : Type
  [field : Field F]
  D : Template F
  A : Attachment D
  N : ℕ
  r : ℕ
  s : ℕ
  c : Prices F
  w : ℕ
  fst : ℕ
  snd : ℕ

instance proofInstance077_1 : ProjectionType (@Measure.field) := @Measure.field

namespace Measure
open BatchDescent.Phase

variable (i : Measure)
abbrev m := i.D.scheme.m
abbrev d := i.D.scheme.d
abbrev h := i.D.scheme.h
abbrev n := lineBits i.A
abbrev l := bits i.r i.s (Tether.width i.N i.r i.s)

def outer := 1000 + i.c.W + i.fst + (i.h + i.snd) + i.l + i.w + (i.h + i.n)
def short := i.outer + (i.A.ℓ + i.D.scheme.ℓ + i.D.count) +
  2 ^ i.d + 2 ^ i.n + 2 ^ i.l + Install.localCost (2 ^ i.d + (2 + i.d + i.l))
def long := i.short + i.m + (i.m + i.l) + i.c.w + i.c.w ^ i.c.power

theorem two : 2 ≤ i.outer := by unfold outer; omega
theorem small : i.outer ≤ i.short := by
  unfold short
  have h₁ := Nat.zero_le (2 ^ i.d)
  have h₂ := Nat.zero_le (2 ^ i.l)
  have h₃ := Nat.zero_le (2 ^ i.n)
  omega
theorem large : i.short ≤ i.long := by
  unfold long
  have := Nat.zero_le (i.c.w ^ i.c.power)
  omega
theorem short_two : 2 ≤ i.short := i.two.trans i.small
theorem long_two : 2 ≤ i.long := i.short_two.trans i.large

abbrev Fast (f : Measure → ℕ) := Poly short f
abbrev Slow (f : Measure → ℕ) := Poly long f

variable {f : Measure → ℕ}

theorem Fast.slow (h : Fast f) : Slow f := h.grow large
theorem constant (c : ℕ) : Fast (fun _ => c) := Poly.const short_two c
theorem small_num (h : ∀ i, f i ≤ i.outer) : Fast f := Poly.of_le short_two (fun i => (h i).trans i.small)
theorem priceW : Fast (fun i => i.c.W) := small_num fun i => by unfold outer; omega
theorem codeBits : Fast w := small_num fun i => by unfold outer; omega
theorem height : Fast h := small_num fun i => by unfold outer; omega
theorem names : Fast n := small_num fun i => by unfold outer; omega
theorem seats : Fast (fun i => i.A.k) := names.mono fun i => by unfold n lineBits; omega
theorem spans : Fast (fun i => i.A.e) := names.mono fun i => by unfold n lineBits; omega
theorem hardware : Fast l := small_num fun i => by unfold outer; omega

private theorem terms : 0 ≤ 2 ^ i.d ∧ 0 ≤ 2 ^ i.n ∧ 0 ≤ 2 ^ i.l := ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
theorem branches : Fast (fun i => 2 ^ i.d) := Poly.of_le short_two fun i => by unfold short; have := i.terms; omega
theorem degree : Fast d := branches.of_exp
theorem lines : Fast (fun i => 2 ^ i.n) := Poly.of_le short_two fun i => by unfold short; have := i.terms; omega
theorem copies : Fast (fun i => 2 ^ i.l) := Poly.of_le short_two fun i => by unfold short; have := i.terms; omega
theorem control : Fast (fun i => Install.localCost (2 ^ i.d + (2 + i.d + i.l))) :=
  Poly.of_le short_two fun _ => Nat.le_add_left ..
theorem labels : Fast (fun i => i.A.ℓ + i.D.scheme.ℓ + i.D.count) :=
  Poly.of_le short_two fun i => by unfold short; have := i.terms; omega
theorem label : Fast (fun i => i.A.ℓ) := labels.mono fun i => by omega
theorem hosts : Slow m := Poly.of_le long_two fun i => by unfold long; have := Nat.zero_le (i.c.w ^ i.c.power); omega
theorem padding : Slow (fun i => i.c.w ^ i.c.power) := Poly.of_le long_two fun _ => Nat.le_add_left ..

end Measure
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Measure
open BatchDescent.Phase
open Coloring

private theorem circle : Fast (fun i => 2 ^ radius i.d) := by
  have h := (Poly.exp_add (g := fun _ => 1) branches (constant 2)).pow 2
  simpa only [radius, pow_mul] using h

private theorem mask : Fast (fun i => maskWidth i.d) := circle.mul (circle.add (branches.mul (constant 2)))

theorem script_size : Fast (fun i => (script i.A.scheme).width) := by
  have w : Fast (fun i => 2 ^ (1 + i.A.e)) := lines.mono fun i =>
    Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)
  have h := (constant 1).add ((label.add seats).add (w.mul
    ((constant 1).add ((constant 1).add ((constant 3).add ((constant 1).add spans))))))
  exact h.mono (fun i => (script_width _).le)

private theorem question : Fast (fun i => (Query i.A i.N i.r i.s).width) :=
  ((((height.add hardware).add (constant 1)).add mask).add (circle.mul label)).mono (fun _ => (query_eq ..).le)

private theorem reply : Fast (fun i => (Reply i.A i.N i.r i.s).width) :=
  ((script_size.add (constant 1)).add ((constant 8).mul (((constant 2).add degree).add hardware))).mono
    (fun _ => (reply_eq ..).le)

private theorem letters : Fast (fun i => (Letters i.A).width) :=
  (circle.mul label).mono fun _ => (letters_eq ..).le

private theorem coordinates : Fast (fun i => i.l + i.w + (i.h + i.n)) := (hardware.add codeBits).add (height.add names)

theorem gates : Fast (fun i => gateWidth i.A i.N i.r i.s + commandSize i.A i.N i.r i.s i.w +
    2 * (script i.A.scheme).width) := by
  have q := (label.add height).add ((((constant 1).add copies).mul lines).mul coordinates)
  have mount : Fast (fun i => commandSize i.A i.N i.r i.s i.w) :=
    q.mono fun _ => (SpanProgram.size_eq ..).le
  exact ((question.add reply).add mount).add ((constant 2).mul script_size)

private theorem work : Fast (fun i => blockWork i.A i.N i.r i.s) := by
  have lp : Fast (fun i => i.D.scheme.ℓ + i.D.count + i.A.ℓ) := labels.mono fun _ => by omega
  have x := (((constant 28).mul lp).add ((constant 16).mul label)).add ((constant 4).mul letters)
  have y := ((constant 1).add ((constant 137).mul question)).add ((constant 5).mul reply)
  exact x.add (copies.mul (y.add (((constant 8).mul control).mul script_size)))

theorem blocks : Fast (fun i => blockRate i.A i.N i.r i.s i.w i.c.W) := by
  have C := constant
  have x := (((C 4000).mul ((C 1).add priceW)).add (C 2100)).mul branches
  have x := ((C 3).mul (x.add (C 1000))).mul letters
  have per := ((C 1).add ((C 4).mul label)).add ((C 137).mul (label.add height))
  have y := per.add ((((C 13).mul ((C 1).add copies)).mul lines).mul coordinates)
  have pow := ((C 100).add ((((C 2).mul (height.add names)).add hardware).add codeBits)).pow 140
  have body := (codeBits.add (copies.mul codeBits)).add (lines.mul (hardware.add ((C 3).mul codeBits)))
  have t := ((C 4).mul ((C 1).add copies)).mul (((lines.exp_add copies).mul pow).add ((C 35).mul body))
  exact (((work.add x).add y).add t).add (((C 8).mul copies).mul script_size)

private theorem skeleton : Slow (fun i => hostWork i.m i.d i.l) := by
  have C n := (constant n).slow
  have D := branches.slow
  have a := (C 28).mul ((D.mul (hosts.add (C 2))).add (C 2))
  have b := (C 8).mul ((C 1).add (D.mul (((C 2).mul hosts).add (C 2))))
  have c := (C 4).mul (((C 100).add (hosts.add circle.slow)).pow 60)
  have d := (C 4).mul (((C 1).add mask.slow).add ((C 39).mul (D.mul hosts)))
  have e := (((C 4).mul control.slow).mul copies.slow).mul
    (((C 8).mul ((hosts.add hardware.slow).add (C 2))).add (C 2))
  exact ((((a.add b).add (C 4)).add c).add d).add e

theorem addresses : Slow (fun i => hostRate i.m i.d i.l i.c.W (i.c.w ^ i.c.power)) := by
  have C n := (constant n).slow
  have D := branches.slow
  have M := hosts.add degree.slow
  have a := (((C 4000).mul ((C 1).add priceW.slow)).mul D).mul ((C 1).add padding)
  have b := ((C 4).mul D).mul (((C 100).add ((M.add ((C 3).mul hosts)).add (C 1))).pow 200)
  have c := ((C 1100).mul D).mul (M.add (C 1))
  have t := (C 3).mul (((a.add b).add c).add (((C 1000).mul D).mul hosts))
  have size := hosts.add hardware.slow
  have s := ((C 136).mul copies.slow).mul (size.add hardware.slow)
  have tail := ((C 4).mul copies.slow).mul (((C 8).mul (size.add (C 2))).add (C 2))
  exact (((skeleton.add t).add (((C 4).mul D).mul hosts)).add s).add tail

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Measure
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Measure
open BatchDescent.Phase Rounds.Contraction

variable (i : Measure)

private def host (j : ℕ) :=
  hostRate i.m i.d i.l i.c.W (i.c.w ^ i.c.power) + (1 + 2 ^ i.l) * 2 ^ i.l * i.long ^ j + (1 + 2 ^ i.l) * i.outer ^ j

private def block (j : ℕ) :=
  blockRate i.A i.N i.r i.s i.w i.c.W + (1 + 2 ^ i.l) * 2 ^ i.l * 2 ^ i.n * i.outer ^ j

private theorem certificate : ∃ j, ∀ (i : Measure) u a b,
    stageCost i.A i.N i.r i.s u i.w a b i.fst i.snd i.c ≤
      2 ^ i.m * i.host j + 2 ^ (i.m + i.h) * i.block j + (wd a + wd b) * (2 * i.outer ^ j) := by
  obtain ⟨j, hj⟩ := Prices.shipment_bound
  refine ⟨j, fun i u a b => ?_⟩
  let n := (result i.A i.N i.r i.s u).format.width
  let B := Attachment.volume a b
  let S := i.outer
  let T := S + i.m + (i.m + i.l) + i.c.w + i.c.w ^ i.c.power
  have he := hj i.F i.c n i.m (B i.m) i.fst (i.m + i.l) (B (i.m + i.l)) (i.h + i.snd) i.l i.w (i.h + i.n)
  let N := (2 ^ i.m + 2 ^ (i.m + i.l)) * 2 ^ i.l
  have h : i.c.shipment n i.m (B i.m) i.fst (i.m + i.l) (B (i.m + i.l)) (i.h + i.snd) i.l i.w (i.h + i.n) ≤
      4 * n + N * (i.long ^ j + 2 ^ (i.h + i.n) * S ^ j) + (B i.m + B (i.m + i.l)) * S ^ j := by
    refine he.trans ?_
    change 4 * n + N * (T ^ j + 2 ^ (i.h + i.n) * S ^ j) + (B i.m + B (i.m + i.l)) * S ^ j ≤ _
    have : T ≤ i.long := by unfold T S long; gcongr; exact i.small
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.pow_le_pow_left this _) _)) _) _
  have cost := price i.A i.N i.r i.s u i.w i.c
  unfold stageCost
  dsimp only
  refine (Nat.add_le_add_left h _).trans ?_
  rw [← add_assoc, ← add_assoc]
  refine (Nat.add_le_add_right (Nat.add_le_add_right cost _) _).trans_eq ?_
  unfold N B S host block Attachment.volume
  simp only [pow_add]
  ring

private theorem bounds (j : ℕ) : Slow (fun i => i.host j) ∧ Fast (fun i => i.block j) := by
  have n := (constant 1).add copies
  have m := n.mul copies
  have f : Fast outer := Poly.of_le short_two small
  have s : Slow long := Poly.of_le long_two fun _ => le_rfl
  have hh : Slow (fun i => i.host j) := by
    have hn : Slow _ := Fast.slow n
    have hm : Slow _ := Fast.slow m
    exact (addresses.add (hm.mul (s.pow j))).add (hn.mul (f.slow.pow j))
  exact ⟨hh, blocks.add ((m.mul lines).mul (f.pow j))⟩

theorem bound : ∃ K : ℕ, ∀ (i : Measure) (u : ℕ) (a b : Wire),
    gateWidth i.A i.N i.r i.s + commandSize i.A i.N i.r i.s i.w + 2 * (script i.A.scheme).width ≤ i.short ^ K ∧
    stageCost i.A i.N i.r i.s u i.w a b i.fst i.snd i.c ≤
      2 ^ i.m * i.long ^ K + 2 ^ (i.m + i.h) * i.short ^ K + (wd a + wd b) * i.outer ^ K := by
  obtain ⟨j, hj⟩ := certificate
  obtain ⟨f, hf⟩ := gates.bound
  obtain ⟨t, ht⟩ := (bounds j).1.bound
  obtain ⟨s, hs⟩ := (bounds j).2.bound
  refine ⟨f + t + s + j + 1, fun i u a b => ?_⟩
  have hl := i.long_two
  have hb := i.short_two
  have he := i.two
  refine ⟨(hf i).trans (Nat.pow_le_pow_right (by omega) (by omega)), (hj i u a b).trans ?_⟩
  gcongr
  · exact (ht i).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · exact (hs i).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · calc
      _ ≤ i.outer ^ (j + 1) := by rw [pow_succ']; gcongr
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Measure
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring Packing Rounds.Contraction

variable {F : Type} [Field F] {D : Template F} (A : Attachment D)
  (N r s u w : ℕ) (a b : Wire) (k t : ℕ)

abbrev channels (_ : Attachment D) (N r s : ℕ) (a b : Wire) (k t : ℕ) :=
  let p := bits r s (Tether.width N r s)
  PeerLayout.S D.scheme.m (Attachment.volume a b D.scheme.m) k
    (D.scheme.m + p) (Attachment.volume a b (D.scheme.m + p)) (D.scheme.h + t) (2 ^ p)

theorem Data.moves (X : Data A N r s u a b) (hk : k < w) (ht : (D.scheme.h) + t < w)
    (hx : A.scheme.Fits (A.rows X.raw) ((Attachment.volume a b) (D.scheme.m)) k)
    (hy : ((result A N r s u)).scheme.Fits X.frame.1 ((Attachment.volume a b) ((D.scheme.m) + (bits r s (Tether.width N r s)))) ((D.scheme.h) + t)) (i : Val a) (j : Val b) (v : (Attachment.payload a b ((D.scheme.h) + t) ((D.scheme.m) + (bits r s (Tether.width N r s)))).obj) :
    (channels A N r s a b k t).Carries (Payload.Script.decode le_rfl (commands A N r s w X.raw))
        (A.scheme.store _ hx (X.p.exterior i j)) v ↔
      ((result A N r s u)).scheme.store _ hy (X.pres.pres.exterior i j) = v := by
  have e := (X.certifies hx hk).supplies hx hy hk ht
  simp only [Equiv.symm_apply_apply] at e
  exact e.carries i j v

variable {A N r s u w a b k t}
private theorem Data.fitted (X : Data A N r s u a b) (hi : ∀ z, X.board.diagram.arity z ≤ 2 ^ t) :
    ((result A N r s u)).scheme.Fits X.frame.1 ((Attachment.volume a b) ((D.scheme.m) + (bits r s (Tether.width N r s)))) ((D.scheme.h) + t) := X.pres.fits hi

private theorem issue {J : Type 1} (xs : J → Data A N r s u a b)
    (src : J → (Attachment.payload a b k (D.scheme.m)).obj)
    (dst : J → (Attachment.payload a b ((D.scheme.h) + t) ((D.scheme.m) + (bits r s (Tether.width N r s)))).obj)
    (hok : ∀ z v, (channels A N r s a b k t).Carries
      (Payload.Script.decode le_rfl (commands A N r s w (xs z).raw)) (src z) v ↔ dst z = v)
    (W : Prices F) (hm : 1 ≤ (D.scheme.m)) (hd : (D.scheme.m) + D.scheme.d ≤ W.w)
    (hc : 2 ^ (bits r s (Tether.width N r s)) * ((max k ((D.scheme.h) + t) + 1) * (2 ^ (D.scheme.m) + 2 ^ ((D.scheme.m) + (bits r s (Tether.width N r s))))) < 2 ^ W.w) :
    ∃ gate : Table F, ∀ {U : ℕ} {K : Set (Table F)}, 3 ≤ U →
      gate ∈ K → (program A N r s w).gate ∈ K → gateWidth A N r s ≤ U → commandSize A N r s w ≤ U →
      Computes F U K (A.format.pair (Attachment.payload a b k (D.scheme.m)))
        (((result A N r s u)).format.pair (Attachment.payload a b ((D.scheme.h) + t) ((D.scheme.m) + (bits r s (Tether.width N r s))))) (fun z => ((xs z).raw, src z))
        (fun z => ((xs z).frame, dst z)) (fun _ => 1) (stageCost A N r s u w a b k t W) := by
  obtain ⟨gate, hg⟩ := joint (A := A) (N := N) (r := r) (s := s) (u := u) (w := w) (a := a) (b := b)
  refine ⟨gate, ?_⟩
  intro U K hu h₁ h₂ hw hw'
  have ha := W.access (L := K) hu (hm.trans (Nat.le_add_right ..)) hd (2 ^ (D.scheme.h) * (Letters A).width)
  have ctrl := (hg hu h₁ h₂ hw hw' ha le_rfl).restrict xs
  have done := W.ship (X := A.format) (Y := ((result A N r s u)).format)
    (y := fun i : J => (xs i).frame) (cmd := fun i : J => commands A N r s w (xs i).raw)
    (f := src) (g := dst) (V := (Attachment.volume a b) (D.scheme.m)) (V' := (Attachment.volume a b) ((D.scheme.m) + (bits r s (Tether.width N r s)))) hu hm (hm.trans (Nat.le_add_right ..)) hc ctrl hok
  exact done

variable (P : A.Data a b u → Prop)
abbrev Input (k : ℕ) := {X : A.Data a b u // P X ∧ X.Fits k}

variable (R : ∀ X : Input P k, Feasible X.val N r s)
  (cap : ∀ (i : Input P k) (v : (R i).data.board.diagram.V), (R i).data.board.diagram.arity v ≤ 2 ^ t)
abbrev unmerged : Rounds.Layer F a b := rawLayer (A := A) (u := u) (fun i : Input P k => Feasible.data (R i)) t cap

theorem stage (W : Prices F) (hm : 1 ≤ (D.scheme.m)) (hd : (D.scheme.m) + D.scheme.d ≤ W.w)
    (hc : 2 ^ (bits r s (Tether.width N r s)) * ((max k ((D.scheme.h) + t) + 1) * (2 ^ (D.scheme.m) + 2 ^ ((D.scheme.m) + (bits r s (Tether.width N r s))))) < 2 ^ W.w)
    (hk : k < w) (ht : (D.scheme.h) + t < w) :
    ∃ gate : Table F, ∀ {U : ℕ} {K : Set (Table F)}, 3 ≤ U →
      gate ∈ K → (program A N r s w).gate ∈ K → gateWidth A N r s ≤ U → commandSize A N r s w ≤ U →
      Transforms F U K (A.frame a b u k P) (unmerged P R cap).snapshot (stageCost A N r s u w a b k t W) := by
  let J := Input P k × Val a × Val b
  let X (z : J) := (R z.1).data
  have hx (z : J) : A.scheme.Fits (A.rows (X z).raw) ((Attachment.volume a b) (D.scheme.m)) k := z.1.property.2
  have hy (z : J) : ((result A N r s u)).scheme.Fits (X z).frame.1 ((Attachment.volume a b) ((D.scheme.m) + (bits r s (Tether.width N r s)))) ((D.scheme.h) + t) := (X z).fitted (cap z.1)
  let src (z : J) := A.scheme.store _ (hx z) ((X z).p.exterior z.2.1 z.2.2)
  let dst (z : J) := ((result A N r s u)).scheme.store _ (hy z) ((X z).pres.pres.exterior z.2.1 z.2.2)
  have hok (z : J) (v : (Attachment.payload a b ((D.scheme.h) + t) ((D.scheme.m) + (bits r s (Tether.width N r s)))).obj) :
      ((channels A N r s a b k t)).Carries (Payload.Script.decode le_rfl (commands A N r s w (X z).raw)) (src z) v ↔ dst z = v :=
    Data.moves A N r s u w a b k t (X z) hk ht (hx z) (hy z) z.2.1 z.2.2 v
  obtain ⟨gate, hg⟩ := issue X src dst hok W hm hd hc
  refine ⟨gate, fun hu h₁ h₂ hw hw' => ?_⟩
  have run := hg hu h₁ h₂ hw hw'
  exact Transforms.deterministic (X := A.frame a b u k P) (Y := (unmerged P R cap).snapshot) id
    (fun i => (R i).data.route.eval.symm) run

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
open Filter

variable {δ : ℝ} {p : Design δ} {M n T₀ : ℕ} {a b ξ : ℝ} (v : Levels p M)

def box (c : ℕ) := 2 ^ (c * (v.j + 1))
def span := 100 + v.stack + p.growth * v.j + v.blocks + v.height

theorem box_mono {s t : ℕ} (h : s ≤ t) : v.box s ≤ v.box t :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h)

theorem box_add (s t : ℕ) : v.box (s + t) = v.box s * v.box t := by
  simp only [box, add_mul, pow_add]

theorem box_mul (s t : ℕ) : v.box (s * t) = v.box s ^ t := by
  unfold box
  rw [mul_right_comm, pow_mul]

theorem le_box (s : ℕ) : s ≤ v.box s :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (by omega)))

theorem group_eq : 2 ^ v.group = v.box p.groupRate := rfl

variable {v}

theorem Suits.box_le (hs : v.Suits n T₀ a b ξ) (c : ℕ) (ha : 4 * a * c ≤ 1) :
    v.box c ≤ Nat.clog 2 n := by
  obtain ⟨hj, hh, _, _, _, _, _, _, ht, _⟩ := hs
  let h : ℝ := Nat.clog 2 n
  have hD : (1 : ℝ) ≤ p.D := by exact_mod_cast (show 1 ≤ p.D by have := p.large; omega)
  have hx : (2 : ℝ) ^ v.j ≤ h ^ (2 * a) :=
    (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ p.gain_pos)).trans
      ((le_mul_of_one_le_left (by positivity) hD).trans ht)
  have he : c * (v.j + 1) ≤ v.j * (2 * c) := by
    calc
      _ ≤ c * (2 * v.j) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have ht' : (2 : ℝ) ^ (c * (v.j + 1)) ≤ h := calc
    _ ≤ (2 ^ v.j : ℝ) ^ (2 * c) := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) he
    _ ≤ (h ^ (2 * a)) ^ (2 * c) := pow_le_pow_left₀ (by positivity) hx _
    _ = h ^ (4 * a * c) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ h)]; push_cast; ring_nf
    _ ≤ h := (Real.rpow_le_rpow_of_exponent_le hh.le ha).trans_eq (Real.rpow_one _)
  unfold h at ht'
  unfold box
  exact_mod_cast ht'

theorem eventually_rounds (p : Design δ) (M : ℕ) (ha : 0 < a) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : Levels p M) (T₀ : ℕ) (b ξ : ℝ), v.Suits n T₀ a b ξ → j ≤ v.j := by
  filter_upwards [((tendsto_rpow_atTop ha).comp Shaving.tendsto_height).eventually_ge_atTop
    ((2 : ℝ) ^ (p.gain * j))] with n hn v T₀ b ξ hs
  obtain ⟨_, _, _, _, _, _, _, hx, _⟩ := hs
  have he := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (hn.trans hx)
  exact Nat.le_of_mul_le_mul_left he p.gain_pos

private theorem Suits.linear (hs : v.Suits n T₀ a b ξ) (hb : b ≤ 1)
    {k : ℕ} (hak : 1 ≤ a * k) : v.stack ≤ 1 + p.gain * v.j * k ∧ v.height ≤ 1 + p.gain * v.j * k := by
  obtain ⟨_, hh, _, he, _, ht, _, hg, _⟩ := hs
  let h : ℝ := Nat.clog 2 n
  have hx : h ≤ (2 : ℝ) ^ (p.gain * v.j * k) := calc
    h ≤ h ^ (a * k) := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hh.le hak
    _ = (h ^ a) ^ k := by rw [Real.rpow_mul (by linarith : 0 ≤ h), Real.rpow_natCast]
    _ ≤ ((2 : ℝ) ^ (p.gain * v.j)) ^ k := pow_le_pow_left₀ (by positivity) hg _
    _ = _ := (pow_mul ..).symm
  have hp : 2 * h ≤ (2 : ℝ) ^ (1 + p.gain * v.j * k) := by rw [pow_add, pow_one]; gcongr
  have hq : h ^ b ≤ h := (Real.rpow_le_rpow_of_exponent_le hh.le hb).trans_eq (Real.rpow_one _)
  have ht' := ht.trans ((mul_le_mul_of_nonneg_left hq (by norm_num)).trans hp)
  exact ⟨(pow_le_pow_iff_right₀ (by norm_num)).mp ht', (pow_le_pow_iff_right₀ (by norm_num)).mp (he.trans hp)⟩

theorem Suits.span_square (hs : v.Suits n T₀ a b ξ) (hb : b ≤ 1)
    {k : ℕ} (hak : 1 ≤ a * k) :
    v.span ≤ (100 + 2 * (1 + p.gain * k) + p.growth + M * (1 + p.gain * k) + 2 * p.steps * p.groupRate) * v.j ^ 2 := by
  let c := 1 + p.gain * k
  have hv := hs.1
  have h₂ : v.j ≤ v.j ^ 2 := Nat.le_self_pow (by decide) _
  have h₁ : 1 ≤ v.j ^ 2 := hv.trans_le h₂
  obtain ⟨ht, hh⟩ := hs.linear hb hak
  have he : 1 + p.gain * v.j * k ≤ c * v.j ^ 2 := by
    rw [show p.gain * v.j * k = p.gain * k * v.j by ring, show c = 1 + p.gain * k from rfl, add_mul, one_mul]
    exact Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂)
  have hg : p.steps * v.j * v.group ≤ p.steps * p.groupRate * 2 * v.j ^ 2 := by
    unfold group
    calc
      _ ≤ p.steps * v.j * (p.groupRate * (2 * v.j)) := by gcongr; omega
      _ = _ := by ring
  unfold span blocks remaining
  calc
    _ ≤ 100 * v.j ^ 2 + c * v.j ^ 2 + p.growth * v.j ^ 2 + (M * (c * v.j ^ 2) + p.steps * p.groupRate * 2 * v.j ^ 2) + c * v.j ^ 2 := by
      have hstack := ht.trans he
      have hheight := hh.trans he
      have hcst : 100 ≤ 100 * v.j ^ 2 := Nat.le_mul_of_pos_right _ h₁
      gcongr
    _ = _ := by unfold c; ring

theorem eventually_span (p : Design δ) (M : ℕ) (ha : 0 < a) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : Levels p M) (T₀ : ℕ) (b ξ : ℝ), b ≤ 1 →
      v.Suits n T₀ a b ξ → A * v.span ≤ 2 ^ v.j := by
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / a)
  have hak : 1 ≤ a * k := by rw [mul_comm]; exact (div_le_iff₀ ha).mp hk
  let c := 1 + p.gain * k
  let f := A * (100 + 2 * c + p.growth + M * c + 2 * p.steps * p.groupRate)
  have he : ∀ᶠ j : ℕ in atTop, f * j ^ 2 ≤ 2 ^ j := by
    have hx := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 2
      (by norm_num : (1 : ℝ) < 2)).const_mul_left (f : ℝ)
    filter_upwards [hx.eventuallyLE] with j hj
    have he : (f : ℝ) * (j : ℝ) ^ 2 ≤ (2 : ℝ) ^ j := (le_abs_self _).trans (by simpa using hj)
    exact_mod_cast he
  obtain ⟨j, hj⟩ := eventually_atTop.mp he
  filter_upwards [eventually_rounds p M ha j] with n hn v T₀ b ξ hb hs
  refine le_trans ?_ (hj _ (hn v T₀ b ξ hs))
  unfold f
  rw [mul_assoc]
  exact Nat.mul_le_mul_left A (hs.span_square hb hak)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
open Filter

variable {δ : ℝ} {p : Design δ} {M : ℕ} (v : Levels p M)

def width (i : ℕ) := p.width (2 ^ v.stack) i
def budget (m i : ℕ) := p.budget (8 * (v.allocation m : ℝ) * 2 ^ v.stack) i

theorem width_eq (i : ℕ) : v.width i = 2 ^ (v.stack + p.growth * i) := by
  simp only [width, Design.width, pow_add, mul_comm]

theorem budget_zero (m : ℕ) : v.budget m 0 = 256 * (m : ℝ) * v.batch * (v.stack + 1) := by
  simp only [budget, Design.budget, allocation, batch, mul_zero, pow_zero, div_one, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one, Nat.cast_add]
  ring

theorem budget_final (m : ℕ) : v.budget m v.j = 8 * v.finalBudget m := by
  unfold budget Design.budget finalBudget
  ring

theorem rounds_le_group : v.j ≤ v.group := by
  have := p.overhead_large
  exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by unfold Design.groupRate; omega))

theorem overhead_le_group : p.overhead ≤ v.group :=
  (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_right _ (by omega))

structure Fits (n A C : ℕ) : Prop where
  positive : 0 < v.j
  span : (A + 4) * v.span ≤ 2 ^ v.j
  group : 2 ^ v.group ≤ Nat.clog 2 n
  small : v.box C ≤ Nat.clog 2 n
  height : Nat.clog 2 n ≤ 2 ^ v.height

theorem eventually_fits (p : Design δ) (M A C : ℕ) {a : ℝ} (ha : 0 < a)
    (hsize : 4 * a * (p.groupRate + C : ℕ) ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : Levels p M) (T₀ : ℕ) (b ξ : ℝ), b ≤ 1 →
      v.Suits n T₀ a b ξ → v.Fits n A C := by
  filter_upwards [eventually_span p M ha (A + 4)] with n hn v T₀ b ξ hb hv
  have h := hv.box_le _ hsize
  refine ⟨hv.1, hn v T₀ b ξ hb hv, (v.box_mono (Nat.le_add_right ..)).trans h,
    (v.box_mono (Nat.le_add_left ..)).trans h, ?_⟩
  exact_mod_cast hv.2.2.1

variable {v} {n A C m i : ℕ} (h : v.Fits n A C)

include h in
theorem Fits.four_span : 4 * v.span ≤ 2 ^ v.group :=
  ((Nat.mul_le_mul_right _ (Nat.le_add_left 4 A)).trans h.span).trans
    (Nat.pow_le_pow_right (by decide) v.rounds_le_group)

include h in
theorem Fits.alphabet {t : ℕ} (ht : t ≤ (Nat.clog 2 n) ^ A) : Nat.clog 2 t ≤ 2 ^ v.group := by
  have hx : Nat.clog 2 t ≤ v.height * A := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    rw [pow_mul]
    exact ht.trans (Nat.pow_le_pow_left h.height _)
  have hh : v.height ≤ v.span := Nat.le_add_left ..
  rw [mul_comm] at hx
  exact ((hx.trans (Nat.mul_le_mul (Nat.le_add_right ..) hh)).trans h.span).trans
    (Nat.pow_le_pow_right (by decide) v.rounds_le_group)

include h in
theorem Fits.one_le_budget (hm : n ≤ m) (hi : i ≤ v.j) : 1 ≤ v.budget m i := by
  have hk : p.gain * i ≤ v.group :=
    Nat.mul_le_mul (by unfold Design.groupRate; omega) (hi.trans (Nat.le_succ _))
  have hn : Nat.clog 2 n ≤ n := (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
  have hb : m ≤ v.allocation m := by
    unfold allocation
    exact ((Nat.le_mul_of_pos_left _ (by decide : 0 < 32)).trans
      (Nat.le_mul_of_pos_right _ (by omega))).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hx : 2 ^ (p.gain * i) ≤ v.allocation m :=
    (((Nat.pow_le_pow_right (by decide) hk).trans h.group).trans hn).trans (hm.trans hb)
  rw [budget, Design.budget, le_div_iff₀ (by positivity), one_mul]
  exact le_trans (by exact_mod_cast hx : (2 : ℝ) ^ (p.gain * i) ≤ v.allocation m)
    ((le_mul_of_one_le_left (by positivity) (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))))

theorem slack (hi : i ≤ v.j) {N : ℕ} (hN : N ≤ p.overhead ^ (i + 1) * v.allocation m) :
    (N : ℝ) * (v.width i : ℝ) ≤ v.budget m i * (2 : ℝ) ^ v.group := by
  have hh : p.overhead ^ (i + 1) * 2 ^ ((p.gain + p.growth) * i) ≤ 2 ^ v.group := by
    refine le_trans ?_ v.room
    have := p.overhead_large
    gcongr
  have he : N * v.width i * 2 ^ (p.gain * i) ≤ 8 * v.allocation m * 2 ^ v.stack * 2 ^ v.group := calc
    _ ≤ (p.overhead ^ (i + 1) * v.allocation m) * v.width i * 2 ^ (p.gain * i) := by gcongr
    _ = v.allocation m * 2 ^ v.stack * (p.overhead ^ (i + 1) * 2 ^ ((p.gain + p.growth) * i)) := by
      rw [width_eq, add_mul, pow_add 2, pow_add 2]
      ring
    _ ≤ _ := by gcongr; exact Nat.le_mul_of_pos_left _ (by decide)
  rw [budget, Design.budget, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact_mod_cast he

include h in
theorem Fits.address (hm : m ≤ n ^ 2) (hi : i ≤ v.j) {w : ℕ}
    (hw : 2 ^ w ≤ p.overhead ^ (i + 1) * v.allocation m) : w ≤ 4 * Nat.clog 2 n := by
  let l := Nat.clog 2 n
  have hm' : m ≤ 2 ^ (l * 2) := by rw [pow_mul]; exact hm.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) _)
  have ho : p.overhead ^ (i + 1) ≤ 2 ^ v.group := by
    refine le_trans ?_ ((Nat.le_mul_of_pos_right _ (by positivity)).trans v.room)
    exact Nat.pow_le_pow_right (by have := p.overhead_large; omega) (Nat.succ_le_succ hi)
  have hv : 5 + v.stack + v.blocks ≤ l := by
    have hx : 4 * (100 + v.stack + p.growth * v.j + v.blocks + v.height) ≤ l := h.four_span.trans h.group
    omega
  have hr : v.group ≤ l := Nat.lt_two_pow_self.le.trans h.group
  have he : 2 ^ w ≤ (2 : ℕ) ^ (4 * l) := calc
    _ ≤ _ := hw
    _ ≤ 2 ^ v.group * (2 ^ 5 * 2 ^ (l * 2) * 2 ^ v.stack * 2 ^ v.blocks) :=
      Nat.mul_le_mul ho (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm') Nat.lt_two_pow_self))
    _ ≤ _ := by
      simp only [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.pow_le_pow_iff_right (by decide)).mp he

end OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Levels.Suits

variable {δ a b ξ : ℝ} {p : Design δ} {M n m T₀ : ℕ} {v : Levels p M}
  (ok : v.Suits n T₀ a b ξ)
include ok

theorem width_window {i : ℕ} (hi : i ≤ v.j) :
    T₀ ≤ v.width i ∧ v.width i ≤ (Nat.clog 2 n) ^ 4 := by
  obtain ⟨_, _, _, _, _, _, lo, _, _, _, up, _⟩ := ok
  rw [v.width_eq]
  refine ⟨lo.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)), le_trans ?_ up⟩
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _)

theorem input_size (nm : n ≤ m) (upper : (m : ℝ) ≤ (n : ℝ) ^ (11 / 10 : ℝ)) : 0 < m ∧ m ≤ n ^ 2 := by
  have hn : 0 < n := by
    have hw := ok.2.1
    by_contra h
    rw [show n = 0 by omega] at hw
    norm_num at hw
  have le : (m : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := calc
    _ ≤ _ := upper
    _ ≤ (n : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
    _ = _ := Real.rpow_two _
  exact ⟨hn.trans_le nm, by exact_mod_cast le⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Levels.Suits
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

variable {δ : ℝ} {p : Design δ} {R n T₀ : ℕ} {a b ξ : ℝ} {v : Levels p R}

theorem Levels.box_le_group_power {E q : ℕ} (he : E ≤ q * p.groupRate) :
    v.box E ≤ 2 ^ (q * v.group) := by
  unfold Levels.box Levels.group
  rw [← mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ he)

theorem Levels.Suits.group_power_le_width (ok : v.Suits n T₀ a b ξ)
    {q : ℕ} (hq : (p.groupRate * q : ℕ) * a ≤ b) :
    (2 : ℝ) ^ (q * v.group) ≤ (2 : ℝ) ^ (2 * p.groupRate * q) * (v.finalWidth : ℝ) := by
  let h : ℝ := Nat.clog 2 n
  have hh : 1 ≤ h := ok.2.1.le
  have hpos : 0 < h := zero_lt_one.trans_le hh
  obtain ⟨_, _, _, _, ht, _, _, _, _, _, _, hg, _⟩ := ok
  have hp : h ^ ((p.groupRate * q : ℕ) * a) ≤ v.finalWidth := calc
    _ ≤ h ^ b := Real.rpow_le_rpow_of_exponent_le hh hq
    _ ≤ (2 : ℝ) ^ v.stack := ht
    _ ≤ (v.finalWidth : ℝ) := by
      unfold Levels.finalWidth
      push_cast
      exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_right ..)
  calc
    _ = ((2 : ℝ) ^ v.group) ^ q := by rw [mul_comm q, pow_mul]
    _ ≤ ((2 : ℝ) ^ (2 * p.groupRate) * h ^ (p.groupRate * a)) ^ q := pow_le_pow_left₀ (by positivity) hg _
    _ = (2 : ℝ) ^ (2 * p.groupRate * q) * h ^ ((p.groupRate * q : ℕ) * a) := by
      rw [mul_pow, ← pow_mul, ← Real.rpow_mul_natCast hpos.le, Nat.cast_mul]
      rw [mul_right_comm (p.groupRate : ℝ)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

theorem power_with_routing {x W h τ σ : ℝ} {e : ℕ}
    (hx : 1 ≤ x) (hW : 0 ≤ W) (hh : 1 ≤ h) (hτ : 0 ≤ τ)
    (hprice : W ≤ h ^ τ) (hσ : (e : ℝ) * τ ≤ σ) :
    (x + W) ^ e ≤ (2 * x) ^ e * h ^ σ := by
  have hpos : 0 < h := zero_lt_one.trans_le hh
  have hpow : 1 ≤ h ^ τ := Real.one_le_rpow hh hτ
  have xx : x + W ≤ 2 * x * h ^ τ := by
    have h₁ : x ≤ x * h ^ τ := le_mul_of_one_le_right (zero_le_one.trans hx) hpow
    have h₂ : W ≤ x * h ^ τ := hprice.trans (le_mul_of_one_le_left (by positivity) hx)
    linarith only [h₁, h₂]
  calc
    _ ≤ (2 * x * h ^ τ) ^ e := pow_le_pow_left₀ (by linarith) xx _
    _ = (2 * x) ^ e * h ^ (τ * (e : ℝ)) := by rw [mul_pow, Real.rpow_mul_natCast hpos.le]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le hh (by simpa only [mul_comm] using hσ)

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Levels

open Assembly Filter

variable {δ : ℝ} {p : Design δ} {M T₀ : ℕ} {a b ξ : ℝ}

theorem installed_trace (ha : 0 < a) (ha' : a ≤ 1) (hδ : 0 < δ)
    (C : ℝ) (hC : 1 ≤ C) (r q B s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : Levels p M) (m : ℕ), v.Suits n T₀ a b ξ →
      ∀ (F : Type) [Field F] (x y : Wire) (k : Val x → Val y → F),
      let h : ℝ := Nat.clog 2 n
      let W := C * (Real.log h) ^ r * h ^ (a * δ / 12)
      let budget := W * v.expense h m (wd x + wd y) q
      let cap := W * (p.D * (v.finalWidth : ℝ))
      let menu := B * (Nat.clog 2 n) ^ s
      ∀ (P : Layer F (copies x v.batch) (copies y v.batch))
        (good : ℕ → Layer F (copies x v.batch) (copies y v.batch) → Prop)
        (i : P.State) (z : F),
        good 0 P →
        (fun a b => z * (P.graph i).eval a b) = power k v.batch →
        ((140 * (P.snapshot.port.width + v.batch * (wd x + wd y)) + 1 : ℕ) : ℝ) ≤ budget →
        (∀ j < v.j, ∀ Q, good j Q →
          ∃ (R : Layer F (copies x v.batch) (copies y v.batch)) (L : Finset (Table F)) (u t : ℕ),
            good (j + 1) R ∧ L.card ≤ menu ∧ (u : ℝ) ≤ cap ∧ (t : ℝ) ≤ budget ∧
              Transforms F u L Q.snapshot R.snapshot t) →
        (∀ Q, good v.j Q →
          ∃ (L : Finset (Table F)) (u t : ℕ), L.card ≤ menu ∧ (u : ℝ) ≤ cap ∧ (t : ℝ) ≤ budget ∧
            Finishes F u L Q.snapshot t) →
        v.Installed n m (p.groupRate * q) a k := by
  have hl := (Real.tendsto_log_atTop.comp Shaving.tendsto_height).eventually_ge_atTop 1
  filter_upwards [hl, Levels.installed_of_round_budget (p:=p) (R:=M) (T₀:=T₀) (b:=b)
    (ξ:=ξ) ha ha' hδ C r q B s] with n hlog bound v m ok F _ x y k
  dsimp only
  intro P good i z h₀ exactPower initial next final
  let h : ℝ := Nat.clog 2 n
  let W := C * (Real.log h) ^ r * h ^ (a * δ / 12)
  let budget := W * v.expense h m (wd x + wd y) q
  let cap := W * (p.D * (v.finalWidth : ℝ))
  let menu := B * (Nat.clog 2 n) ^ s
  have hh : 1 ≤ h := ok.2.1.le
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hlog)) (Real.one_le_rpow hh (by positivity))
  have hD : (3 : ℝ) ≤ p.D := by exact_mod_cast (show 3 ≤ p.D by have := p.large; omega)
  have hwidth : (1 : ℝ) ≤ v.finalWidth := by
    exact_mod_cast (show 1 ≤ v.finalWidth by unfold Levels.finalWidth; exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hcap : (3 : ℝ) ≤ cap := hD.trans
    ((le_mul_of_one_le_right (by positivity) hwidth).trans (le_mul_of_one_le_left (by positivity) hW))
  have hpos : 0 ≤ cap := (by norm_num : (0 : ℝ) ≤ 3).trans hcap
  have hbudget : 0 ≤ budget := by unfold budget W Levels.expense Levels.finalBudget; positivity
  have next' j (hj : j < v.j) Q (hq₀ : good j Q) :
      ∃ (R : Layer F (copies x v.batch) (copies y v.batch)) (L : Finset (Table F)) (u t : ℕ),
        good (j + 1) R ∧ L.card ≤ menu ∧ u ≤ ⌊cap⌋₊ ∧ (t : ℝ) ≤ budget ∧
          Transforms F u L Q.snapshot R.snapshot t := by
    obtain ⟨R, L, u, t, hR, hL, hu, ht, hnet⟩ := next j hj Q hq₀
    exact ⟨R, L, u, t, hR, hL, Nat.le_floor hu, ht, hnet⟩
  have final' Q (hq₀ : good v.j Q) :
      ∃ (L : Finset (Table F)) (u t : ℕ), L.card ≤ menu ∧ u ≤ ⌊cap⌋₊ ∧ (t : ℝ) ≤ budget ∧
        Finishes F u L Q.snapshot t := by
    obtain ⟨L, u, t, hL, hu, ht, hnet⟩ := final Q hq₀
    exact ⟨L, u, t, hL, Nat.le_floor hu, ht, hnet⟩
  obtain ⟨I, hu, hL, hs⟩ := P.install_with_bounds good h₀ ok.1
    (Nat.le_floor (by simpa using hcap)) i z exactPower budget hbudget initial next' final'
  refine bound v m ok F x y k I hL ?_ ?_
  · simpa only [abs_of_nonneg (zero_le_one.trans hC)] using hs
  · have hc : (I.u : ℝ) ≤ cap := by rw [hu]; exact Nat.floor_le hpos
    have hsum : (1 : ℝ) ≤ (v.j : ℝ) + 2 := by
      have := Nat.cast_nonneg (α := ℝ) v.j
      linarith
    have hle : (I.u : ℝ) ≤ (v.j + 2) * cap :=
      hc.trans (le_mul_of_one_le_left hpos hsum)
    simpa only [abs_of_nonneg (zero_le_one.trans hC)] using hle

end OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
open Filter

variable {δ : ℝ}

theorem eventual_span_log (p : Design δ) (M extra : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ᶠ n : ℕ in atTop, ∀ (v : Levels p M) (T₀ : ℕ) (b ξ : ℝ),
      b ≤ 1 → v.Suits n T₀ a b ξ →
      ((v.span + extra : ℕ) : ℝ) ≤ J * (Real.log (Nat.clog 2 n)) ^ 2 := by
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / a)
  have hak : 1 ≤ a * k := by rw [mul_comm]; exact (div_le_iff₀ ha).mp hk
  let c : ℕ := 100 + 2 * (1 + p.gain * k) + p.growth + M * (1 + p.gain * k) + 2 * p.steps * p.groupRate
  let d : ℝ := 2 / Real.log 2
  let J : ℝ := (c : ℝ) * d ^ 2 + extra
  have hJ : 0 ≤ J := by unfold J; positivity
  have hl := (Real.tendsto_log_atTop.comp Shaving.tendsto_height).eventually_ge_atTop 1
  refine ⟨J, hJ, ?_⟩
  filter_upwards [hl] with n hn v T₀ b ξ hb ok
  let h : ℝ := Nat.clog 2 n
  change 1 ≤ Real.log h at hn
  have logs : 0 ≤ Real.log h := zero_le_one.trans hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hj : (v.j : ℝ) ≤ d * Real.log h := ok.rounds_log ha'
  have ha1 : 1 ≤ (Real.log h) ^ 2 := one_le_pow₀ hn
  have hs : (v.span : ℝ) ≤ (c : ℝ) * (v.j : ℝ) ^ 2 := by
    have := ok.span_square hb hak
    change v.span ≤ c * v.j ^ 2 at this
    exact_mod_cast this
  push_cast
  calc
    _ ≤ (c : ℝ) * (v.j : ℝ) ^ 2 + extra := add_le_add hs le_rfl
    _ ≤ (c : ℝ) * (d * Real.log h) ^ 2 + (extra : ℝ) * (Real.log h) ^ 2 := add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hj _) (by positivity))
        (le_mul_of_one_le_right (by positivity) ha1)
    _ = _ := by unfold J; ring

end OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
end
end

section
open OAI.LinearAlgebra.MatrixExponent OAI.LinearAlgebra.TensorSpectrum

noncomputable section

open scoped BigOperators
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Upper
namespace CoefficientTensor

def dotXCoeff (n : ℕ) : Tensor Coeff Unit (Fin n) (Fin n) :=
  fun _ y z => if y = z then 1 else 0

def dotYCoeff (n : ℕ) : Tensor Coeff (Fin n) Unit (Fin n) :=
  fun x _ z => if x = z then 1 else 0

def dotZCoeff (n : ℕ) : Tensor Coeff (Fin n) (Fin n) Unit :=
  fun x y _ => if x = y then 1 else 0

theorem dotX_restricts_of_le {m n : ℕ} (h : m ≤ n) :
    Restricts (dotXCoeff n) (dotXCoeff m) := by
  have hp := Restricts.pullback (dotXCoeff n) id (Fin.castLE h) (Fin.castLE h)
  have heq : Tensor.pullback id (Fin.castLE h) (Fin.castLE h) (dotXCoeff n) =
      dotXCoeff m := by
    funext x y z
    simp [Tensor.pullback, dotXCoeff, Fin.ext_iff]
  rwa [heq] at hp

theorem dotY_restricts_of_le {m n : ℕ} (h : m ≤ n) :
    Restricts (dotYCoeff n) (dotYCoeff m) := by
  have hp := Restricts.pullback (dotYCoeff n) (Fin.castLE h) id (Fin.castLE h)
  have heq : Tensor.pullback (Fin.castLE h) id (Fin.castLE h) (dotYCoeff n) =
      dotYCoeff m := by
    funext x y z
    simp [Tensor.pullback, dotYCoeff, Fin.ext_iff]
  rwa [heq] at hp

theorem dotZ_restricts_of_le {m n : ℕ} (h : m ≤ n) :
    Restricts (dotZCoeff n) (dotZCoeff m) := by
  have hp := Restricts.pullback (dotZCoeff n) (Fin.castLE h) (Fin.castLE h) id
  have heq : Tensor.pullback (Fin.castLE h) (Fin.castLE h) id (dotZCoeff n) =
      dotZCoeff m := by
    funext x y z
    simp [Tensor.pullback, dotZCoeff, Fin.ext_iff]
  rwa [heq] at hp

theorem dotX_rankAtMost (n : ℕ) : Tensor.RankAtMost (dotXCoeff n) n := by
  refine ⟨fun _ _ => 1, fun i y => if i = y then 1 else 0,
    fun i z => if i = z then 1 else 0, ?_⟩
  funext x y z
  simp [dotXCoeff, Tensor.rankOne, mul_ite, eq_comm]

theorem dotY_rankAtMost (n : ℕ) : Tensor.RankAtMost (dotYCoeff n) n := by
  refine ⟨fun i x => if i = x then 1 else 0, fun _ _ => 1,
    fun i z => if i = z then 1 else 0, ?_⟩
  funext x y z
  simp [dotYCoeff, Tensor.rankOne, mul_ite, eq_comm]

theorem dotZ_rankAtMost (n : ℕ) : Tensor.RankAtMost (dotZCoeff n) n := by
  refine ⟨fun i x => if i = x then 1 else 0,
    fun i y => if i = y then 1 else 0, fun _ _ => 1, ?_⟩
  funext x y z
  simp [dotZCoeff, Tensor.rankOne, mul_ite, eq_comm]

def dotUnitProduct : (Unit × Unit) ≃ Unit where
  toFun _ := ()
  invFun _ := ((), ())
  left_inv x := by rcases x with ⟨⟨⟩, ⟨⟩⟩; rfl
  right_inv x := by cases x; rfl

theorem dotX_product_pullback (m n : ℕ) :
    Tensor.pullback dotUnitProduct
      (finProdFinEquiv : Fin m × Fin n ≃ Fin (m * n)) finProdFinEquiv
      (dotXCoeff (m * n)) = Tensor.product (dotXCoeff m) (dotXCoeff n) := by
  funext x y z
  rcases y with ⟨y₁, y₂⟩
  rcases z with ⟨z₁, z₂⟩
  by_cases h₁ : y₁ = z₁ <;> by_cases h₂ : y₂ = z₂ <;>
    simp [Tensor.pullback, dotXCoeff, Tensor.product, Prod.mk.injEq, h₁, h₂]

theorem dotY_product_pullback (m n : ℕ) :
    Tensor.pullback (finProdFinEquiv : Fin m × Fin n ≃ Fin (m * n))
      dotUnitProduct finProdFinEquiv (dotYCoeff (m * n)) =
      Tensor.product (dotYCoeff m) (dotYCoeff n) := by
  funext x y z
  rcases x with ⟨x₁, x₂⟩
  rcases z with ⟨z₁, z₂⟩
  by_cases h₁ : x₁ = z₁ <;> by_cases h₂ : x₂ = z₂ <;>
    simp [Tensor.pullback, dotYCoeff, Tensor.product, Prod.mk.injEq, h₁, h₂]

theorem dotZ_product_pullback (m n : ℕ) :
    Tensor.pullback (finProdFinEquiv : Fin m × Fin n ≃ Fin (m * n))
      finProdFinEquiv dotUnitProduct (dotZCoeff (m * n)) =
      Tensor.product (dotZCoeff m) (dotZCoeff n) := by
  funext x y z
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  by_cases h₁ : x₁ = y₁ <;> by_cases h₂ : x₂ = y₂ <;>
    simp [Tensor.pullback, dotZCoeff, Tensor.product, Prod.mk.injEq, h₁, h₂]

def dotTripleX (n : ℕ) : ((Unit × Fin n) × Fin n) ≃ (Fin n × Fin n) where
  toFun x := (x.1.2, x.2)
  invFun x := (((), x.1), x.2)
  left_inv x := by rcases x with ⟨⟨⟨⟩, i⟩, j⟩; rfl
  right_inv x := by cases x; rfl

def dotTripleY (n : ℕ) : ((Fin n × Unit) × Fin n) ≃ (Fin n × Fin n) where
  toFun y := (y.2, y.1.1)
  invFun y := ((y.2, ()), y.1)
  left_inv y := by rcases y with ⟨⟨i, ⟨⟩⟩, j⟩; rfl
  right_inv y := by cases y; rfl

def dotTripleZ (n : ℕ) : ((Fin n × Fin n) × Unit) ≃ (Fin n × Fin n) where
  toFun z := z.1
  invFun z := (z, ())
  left_inv z := by rcases z with ⟨⟨i, j⟩, ⟨⟩⟩; rfl
  right_inv z := rfl

theorem dotTriple_pullback (n : ℕ) :
    Tensor.pullback (dotTripleX n) (dotTripleY n) (dotTripleZ n)
      (Upper.matrixTensor n n n) =
      Tensor.product (Tensor.product (dotXCoeff n) (dotYCoeff n)) (dotZCoeff n) := by
  funext x y z
  by_cases hx : x.1.2 = z.1.2 <;>
    by_cases hy : y.1.1 = z.1.1 <;>
    by_cases hz : x.2 = y.2 <;>
    simp [Tensor.pullback, Upper.matrixTensor, Tensor.matrixCoefficients, Tensor.product,
      dotTripleX, dotTripleY, dotTripleZ, dotXCoeff, dotYCoeff, dotZCoeff,
      hx, hy, hz, eq_comm]

end CoefficientTensor

namespace TensorClass

noncomputable def dotX (n : ℕ) : TensorClass := ofTensor (CoefficientTensor.dotXCoeff n)
noncomputable def dotY (n : ℕ) : TensorClass := ofTensor (CoefficientTensor.dotYCoeff n)
noncomputable def dotZ (n : ℕ) : TensorClass := ofTensor (CoefficientTensor.dotZCoeff n)

theorem dotX_mono {m n : ℕ} (h : m ≤ n) : dotX m ≤ dotX n :=
  ofTensor_le (CoefficientTensor.dotX_restricts_of_le h)

theorem dotY_mono {m n : ℕ} (h : m ≤ n) : dotY m ≤ dotY n :=
  ofTensor_le (CoefficientTensor.dotY_restricts_of_le h)

theorem dotZ_mono {m n : ℕ} (h : m ≤ n) : dotZ m ≤ dotZ n :=
  ofTensor_le (CoefficientTensor.dotZ_restricts_of_le h)

theorem rank_dotX_le (n : ℕ) : rank (dotX n) ≤ n := by
  rw [dotX, rank_ofTensor]
  exact (CoefficientTensor.rank_le_iff _ _).mpr (CoefficientTensor.dotX_rankAtMost n)

theorem rank_dotY_le (n : ℕ) : rank (dotY n) ≤ n := by
  rw [dotY, rank_ofTensor]
  exact (CoefficientTensor.rank_le_iff _ _).mpr (CoefficientTensor.dotY_rankAtMost n)

theorem rank_dotZ_le (n : ℕ) : rank (dotZ n) ≤ n := by
  rw [dotZ, rank_ofTensor]
  exact (CoefficientTensor.rank_le_iff _ _).mpr (CoefficientTensor.dotZ_rankAtMost n)

theorem dotX_mul (m n : ℕ) : dotX m * dotX n = dotX (m * n) := by
  unfold dotX
  rw [ofTensor_mul, ← CoefficientTensor.dotX_product_pullback]
  exact ofTensor_pullback_equiv _ _ _ _

theorem dotY_mul (m n : ℕ) : dotY m * dotY n = dotY (m * n) := by
  unfold dotY
  rw [ofTensor_mul, ← CoefficientTensor.dotY_product_pullback]
  exact ofTensor_pullback_equiv _ _ _ _

theorem dotZ_mul (m n : ℕ) : dotZ m * dotZ n = dotZ (m * n) := by
  unfold dotZ
  rw [ofTensor_mul, ← CoefficientTensor.dotZ_product_pullback]
  exact ofTensor_pullback_equiv _ _ _ _

@[simp] theorem dotX_one : dotX 1 = 1 := by
  let u : Unit ≃ PUnit := Equiv.ofUnique _ _
  let e : Fin 1 ≃ PUnit := Equiv.ofUnique _ _
  have heq : Tensor.pullback u e e unitTensor = CoefficientTensor.dotXCoeff 1 := by
    funext x y z
    simp [Tensor.pullback, unitTensor, CoefficientTensor.dotXCoeff, Subsingleton.elim y z]
  change ofTensor (CoefficientTensor.dotXCoeff 1) = ofTensor unitTensor
  rw [← heq]
  exact ofTensor_pullback_equiv _ u e e

@[simp] theorem dotY_one : dotY 1 = 1 := by
  let u : Unit ≃ PUnit := Equiv.ofUnique _ _
  let e : Fin 1 ≃ PUnit := Equiv.ofUnique _ _
  have heq : Tensor.pullback e u e unitTensor = CoefficientTensor.dotYCoeff 1 := by
    funext x y z
    simp [Tensor.pullback, unitTensor, CoefficientTensor.dotYCoeff, Subsingleton.elim x z]
  change ofTensor (CoefficientTensor.dotYCoeff 1) = ofTensor unitTensor
  rw [← heq]
  exact ofTensor_pullback_equiv _ e u e

@[simp] theorem dotZ_one : dotZ 1 = 1 := by
  let u : Unit ≃ PUnit := Equiv.ofUnique _ _
  let e : Fin 1 ≃ PUnit := Equiv.ofUnique _ _
  have heq : Tensor.pullback e e u unitTensor = CoefficientTensor.dotZCoeff 1 := by
    funext x y z
    simp [Tensor.pullback, unitTensor, CoefficientTensor.dotZCoeff, Subsingleton.elim x y]
  change ofTensor (CoefficientTensor.dotZCoeff 1) = ofTensor unitTensor
  rw [← heq]
  exact ofTensor_pullback_equiv _ e e u

theorem one_le_dotX {n : ℕ} (hn : 0 < n) : 1 ≤ dotX n := by
  simpa only [dotX_one] using dotX_mono (Nat.succ_le_iff.mpr hn)

theorem one_le_dotY {n : ℕ} (hn : 0 < n) : 1 ≤ dotY n := by
  simpa only [dotY_one] using dotY_mono (Nat.succ_le_iff.mpr hn)

theorem one_le_dotZ {n : ℕ} (hn : 0 < n) : 1 ≤ dotZ n := by
  simpa only [dotZ_one] using dotZ_mono (Nat.succ_le_iff.mpr hn)

theorem dotX_mul_dotY_mul_dotZ (n : ℕ) : dotX n * dotY n * dotZ n = square n := by
  unfold dotX dotY dotZ square
  rw [ofTensor_mul, ofTensor_mul, ← CoefficientTensor.dotTriple_pullback]
  exact ofTensor_pullback_equiv _ _ _ _

namespace Character

theorem dotX_le (f : Character) (n : ℕ) : f (dotX n) ≤ n :=
  (f.le_rank _).trans (Nat.cast_le.mpr (rank_dotX_le n))

theorem dotY_le (f : Character) (n : ℕ) : f (dotY n) ≤ n :=
  (f.le_rank _).trans (Nat.cast_le.mpr (rank_dotY_le n))

theorem dotZ_le (f : Character) (n : ℕ) : f (dotZ n) ≤ n :=
  (f.le_rank _).trans (Nat.cast_le.mpr (rank_dotZ_le n))

theorem one_le_dotX (f : Character) {n : ℕ} (hn : 0 < n) : 1 ≤ f (dotX n) := by
  simpa only [map_one] using f.monotone' (TensorClass.one_le_dotX hn)

theorem one_le_dotY (f : Character) {n : ℕ} (hn : 0 < n) : 1 ≤ f (dotY n) := by
  simpa only [map_one] using f.monotone' (TensorClass.one_le_dotY hn)

theorem one_le_dotZ (f : Character) {n : ℕ} (hn : 0 < n) : 1 ≤ f (dotZ n) := by
  simpa only [map_one] using f.monotone' (TensorClass.one_le_dotZ hn)

noncomputable def dotXValue (f : Character) (n : ℕ) : ℝ := f (dotX n)
noncomputable def dotYValue (f : Character) (n : ℕ) : ℝ := f (dotY n)
noncomputable def dotZValue (f : Character) (n : ℕ) : ℝ := f (dotZ n)

theorem dotXValue_nonneg (f : Character) (n : ℕ) : 0 ≤ f.dotXValue n :=
  (f (dotX n)).coe_nonneg

theorem dotYValue_nonneg (f : Character) (n : ℕ) : 0 ≤ f.dotYValue n :=
  (f (dotY n)).coe_nonneg

theorem dotZValue_nonneg (f : Character) (n : ℕ) : 0 ≤ f.dotZValue n :=
  (f (dotZ n)).coe_nonneg

theorem dotXValue_le (f : Character) (n : ℕ) : f.dotXValue n ≤ n := by
  exact_mod_cast f.dotX_le n

theorem dotYValue_le (f : Character) (n : ℕ) : f.dotYValue n ≤ n := by
  exact_mod_cast f.dotY_le n

theorem dotZValue_le (f : Character) (n : ℕ) : f.dotZValue n ≤ n := by
  exact_mod_cast f.dotZ_le n

theorem one_le_dotXValue (f : Character) {n : ℕ} (hn : 0 < n) : 1 ≤ f.dotXValue n := by
  exact_mod_cast f.one_le_dotX hn

theorem one_le_dotYValue (f : Character) {n : ℕ} (hn : 0 < n) : 1 ≤ f.dotYValue n := by
  exact_mod_cast f.one_le_dotY hn

theorem one_le_dotZValue (f : Character) {n : ℕ} (hn : 0 < n) : 1 ≤ f.dotZValue n := by
  exact_mod_cast f.one_le_dotZ hn

theorem dotXValue_mono (f : Character) : Monotone f.dotXValue := by
  intro m n h
  exact_mod_cast f.monotone' (TensorClass.dotX_mono h)

theorem dotYValue_mono (f : Character) : Monotone f.dotYValue := by
  intro m n h
  exact_mod_cast f.monotone' (TensorClass.dotY_mono h)

theorem dotZValue_mono (f : Character) : Monotone f.dotZValue := by
  intro m n h
  exact_mod_cast f.monotone' (TensorClass.dotZ_mono h)

theorem dotXValue_mul (f : Character) (m n : ℕ) :
    f.dotXValue (m * n) = f.dotXValue m * f.dotXValue n := by
  simp only [dotXValue, ← dotX_mul, map_mul, NNReal.coe_mul]

theorem dotYValue_mul (f : Character) (m n : ℕ) :
    f.dotYValue (m * n) = f.dotYValue m * f.dotYValue n := by
  simp only [dotYValue, ← dotY_mul, map_mul, NNReal.coe_mul]

theorem dotZValue_mul (f : Character) (m n : ℕ) :
    f.dotZValue (m * n) = f.dotZValue m * f.dotZValue n := by
  simp only [dotZValue, ← dotZ_mul, map_mul, NNReal.coe_mul]

@[simp] theorem dotXValue_one (f : Character) : f.dotXValue 1 = 1 := by
  simp [dotXValue]

@[simp] theorem dotYValue_one (f : Character) : f.dotYValue 1 = 1 := by
  simp [dotYValue]

@[simp] theorem dotZValue_one (f : Character) : f.dotZValue 1 = 1 := by
  simp [dotZValue]

theorem dotValues_product (f : Character) (n : ℕ) :
    f.dotXValue n * f.dotYValue n * f.dotZValue n = f (square n) := by
  simp only [dotXValue, dotYValue, dotZValue, ← NNReal.coe_mul, ← map_mul,
    dotX_mul_dotY_mul_dotZ]

end Character

end TensorClass
end OAI.LinearAlgebra.MatrixExponent.Upper
end
end
