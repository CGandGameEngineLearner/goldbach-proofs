import Mathlib
import Conjectures.Bsd.ClosureShaOpsExactSupportsV2
import Conjectures.Bsd.ShaOpsP653CompactExact.Tape
import Conjectures.Bsd.ShaOpsP653CompactExact.Grid
import Conjectures.Bsd.ShaOpsP653CompactExact.Push

/- Adapted from OpenAI, openai/math, Apache-2.0,
25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/ShaFiniteness/Ops/{MeterLimit}.lean.
Modifications for explicit exact supports, declared theories, typed
interfaces and a truncation bound in place of the scoring representation. -/
noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1
open AR ShaOpsExactSupportsV2 Filter Topology Set MeasureTheory
open AR.CutTheory AR.LawTheory

open Conjectures.Bsd.ShaAvArenaV2
variable [FlagTheory.{1}]
lemma cut_gateAct {X : Type 1} [Flags X] (ρ : GateAction (Obj X)) (g : Gate)
    (x : X) (t : ℝ) : cut (gateAct ρ g x) t = ρ g (cut x t) :=
  (ρ g).toPush.cut_push x t

namespace CutMatch
variable {ι : Type*} {l : Filter ι} [l.NeBot] {X : ι → Type 1} {Y : Type 1}
  [∀ i, Flags (X i)] [Flags Y] (M : CutMatch l X Y)

lemma le {A a B b} (h : M.Rel A a) (k : M.Rel B b) (u : ∀ i, A i ≤ B i) : a ≤ b :=
  inf_eq_left.mp (eq_of_len_eq inf_le_left <|
    tendsto_nhds_unique ((M.trace (M.inf h k)).congr
      (fun i => congrArg len (inf_eq_left.mpr (u i)))) (M.trace h))

lemma eq {A a B b} (h : M.Rel A a) (k : M.Rel B b) (u : ∀ i, A i = B i) : a = b :=
  le_antisymm (M.le h k (fun i => (u i).le)) (M.le k h (fun i => (u i).ge))

lemma exists_common_law (x : ∀ i, X i) (r : ∀ i, rate (X i) = rate Y)
    (μ : Measure ℝ) (k : ∀ i, displ 0 (x i) = μ)
    (h : ∀ t, ∃ a, M.Rel (fun i => cut (x i) t) a) :
    ∃ y, M.Lim x y ∧ (∀ t, M.Rel (fun i => cut (x i) t) (cut y t)) ∧ displ 0 y = μ := by
  choose A hA using h
  have anti : Antitone A :=
    fun _ _ h => M.le (hA _) (hA _) fun _ => antitone_cut _ h
  let ⟨i⟩ := Filter.nonempty_of_neBot l
  have tr (t : ℝ) : len (A t) = len (cut (x i) t) :=
    tendsto_nhds_unique (M.trace (hA t)) (tendsto_const_nhds.congr fun j => by
      rw [← tail_displ, ← tail_displ, k, k])
  have fil : IsFil A := by
    refine ⟨anti, fun t => ?_, ?_⟩
    · refine tendsto_iff_dist_tendsto_zero.mpr
        ((tendsto_iff_dist_tendsto_zero.mp ((isFil_cut (x i)).left t)).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [dist_comm, dist_comm (A s), dist_rank_of_le (antitone_cut _ hs),
        dist_rank_of_le (anti hs), tr, tr]
    · have e : tailLen A = tailLen (cut (x i)) :=
        funext fun _ => by simp only [tailLen, tr, total_obj, r]
      rw [e]
      exact (isFil_cut _).tail
  obtain ⟨y, rfl⟩ := exists_cut (X := Y) A fil
  have law : displ 0 y = μ := by
    rw [← k i]
    apply Measure.ext_of_Ici
    intro t
    have e := congrArg ENNReal.ofReal
      (((tail_displ y t).trans (tr t)).trans (tail_displ _ _).symm)
    rwa [ofReal_measureReal, ofReal_measureReal] at e
  exact ⟨y, M.lim_of_common_law hA (fun j => (k j).trans law.symm), hA, law⟩

lemma exists_meter (m : ∀ i, Meter (X i)) (ρ : GateAction (Obj Y))
    (r : ∀ i, rate (X i) = rate Y)
    (motion : ∀ g {A a}, M.Rel A a → M.Rel (fun i => (m i).action g (A i)) (ρ g a))
    (levels : ∀ v t, ∃ a, M.Rel (fun i => cut ((m i).dial v) t) a) :
    ∃ b : Meter Y, b.action = ρ ∧ ∀ v t, M.Rel (fun i => cut ((m i).dial v) t) (cut (b.dial v) t) := by
  choose y lim cuts law using fun v =>
    M.exists_common_law (fun i => (m i).dial v) r _
      (fun i => ((m i).dial_law v).trans (by rw [r])) (levels v)
  have gate (g : Gate) (v w : Vec)
      (h : ∀ i, (m i).act g ((m i).dial v) = (m i).dial w) :
      gateAct ρ g (y v) = y w := by
    apply cut_ext
    intro t
    rw [cut_gateAct]
    exact M.eq (motion g (cuts v t)) (cuts w t)
      fun i => (cut_gateAct ..).symm.trans (congrArg (fun x => cut x t) (h i))
  refine ⟨{
    action := ρ
    dial := y
    dial_zero := ?_
    dial_dist_sq := ?_
    dial_law := law
    pos S T g h := gate g _ _ fun i => (m i).pos S T g h
    neg S T g h := gate g _ _ fun i => (m i).neg S T g h
  }, rfl, cuts⟩
  · exact cut_ext fun t => M.eq (cuts 0 t) (M.step_zero.match_cut t)
      fun i => by rw [(m i).dial_zero]
  · intro v w
    exact tendsto_nhds_unique (((lim v).tendsto_dist (lim w)).pow 2)
      (tendsto_const_nhds.congr fun i => by rw [(m i).dial_dist_sq, r])


end CutMatch
end Conjectures.Bsd.ShaAvImpossibleV1
end


/-
Adapted from OpenAI, openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaFiniteness
Apache-2.0 https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/LICENSE
Sources in that directory
  Ops/States.lean
  Ops/Model.lean
  Flags/Restrict.lean
  Tape/Cuts.lean
Changes for p653
Use the fixed state lattice and prove the gate-stability and closure properties
directly. Derive height submodularity from the empty history optimization.
-/

noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Filter Topology Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1 Conjectures.Bsd.ShaAvImpossibleV1.AR

end Conjectures.Bsd.ShaAvImpossibleV1

open Filter Topology Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1 Conjectures.Bsd.ShaAvImpossibleV1.AR

section
variable {L : Type*} [RankLat L] [TapeTheory]
lemma CompleteSublattice.embed (S : CompleteSublattice L) :
    Embed 1 ((↑) : S → L) where
  nonneg := zero_le_one
  top := rfl
  mono _ _ := id
  len_eq _ := (one_mul _).symm
  inf _ _ := rfl

lemma CompleteSublattice.isClosedFixed (A : CompleteSublattice L) : IsClosed (A : Set L) :=
  IsComplete.isClosed (completeSpace_coe_iff_isComplete.mp (RankLat.complete (L := A)))
end

namespace Conjectures.Bsd.ShaAvImpossibleV1
section
variable {X : Type*} [Flags X] [TapeTheory]
variable {S : CompleteSublattice (Obj X)} [FTh S]

def Lives.restrict {x : X} (hx : Lives S x) : F S :=
  assemble _ (fun t => (⟨cut x t, hx t⟩ : S))

lemma Lives.cut_restrict {x : X} (hx : Lives S x) (t : ℝ) :
    cut hx.restrict t = (⟨cut x t, hx t⟩ : S) := by
  unfold Lives.restrict
  rw [cut_assemble]
  exact ⟨(isFil_cut x).anti, fun t => tendsto_subtype_rng.mpr ((isFil_cut x).left t),
    (isFil_cut x).tail⟩

abbrev pushSub (y : F S) : X := push ((↑) : S → Obj X) y

lemma cut_pushSub (y : F S) (t : ℝ) : cut (pushSub y) t = Subtype.val (cut y t : S) :=
  S.embed.toPush.cut_push (X := F S) y t
end
namespace Tape
variable {D : Script} {S : Square D} (t : Tape S) [Fact t.Valid]

variable {X Y : t.Cut}
lemma ht_submodular (h : t.Small X) (k : t.Small Y) :
    t.ht (X ⊓ Y) + t.ht (X ⊔ Y) ≤ t.ht X + t.ht Y := by
  have q : t.deg [] X + t.deg [] Y ≤ t.deg [] (X ⊓ Y) + t.deg [] (X ⊔ Y) :=
    (t.valid.delay_good []).super h k
  simpa only [deg_nil, ← neg_add, neg_le_neg_iff] using q

variable {t}
theorem Cheap.inf (h : t.Cheap X) (k : t.Cheap Y) : t.Cheap (X ⊓ Y) := by
  have s := h.small.inf k.small
  exact ⟨s, le_antisymm (by
    linarith [t.ht_submodular h.small k.small,h.ht,k.ht,(h.small.sup k.small).ht_nonneg]) s.ht_nonneg⟩

theorem Cheap.sup (h : t.Cheap X) (k : t.Cheap Y) : t.Cheap (X ⊔ Y) := by
  have s := h.small.sup k.small
  exact ⟨s, le_antisymm (by
    linarith [t.ht_submodular h.small k.small,h.ht,k.ht,(h.inf k).ht]) s.ht_nonneg⟩
variable (t)

theorem basis_cheap : IsBasisLattice {X | t.Cheap X} where
  supClosed _ h _ k := Cheap.sup h k
  infClosed _ h _ k := Cheap.inf h k
  bot_mem := t.valid.cheap_bot
  top_mem := t.valid.cheap_top

theorem isClosed_ht_le (r : ℝ) : IsClosed {X | t.Small X ∧ t.ht X ≤ r} := by
  have H : IsClosed {X | t.Small X ∧ -r ≤ t.deg [] X} :=
    (t.valid.delay_good []).closed.preimage (f := fun X => (X,-r)) (by fun_prop)
  simpa only [deg_nil,neg_le_neg_iff] using H

theorem isClosed_cheap : IsClosed {X | t.Cheap X} :=
  (show {X | t.Cheap X} = {X | t.Small X ∧ t.ht X ≤ 0} from Set.ext fun _ =>
    ⟨fun h => ⟨h.1,h.2.le⟩,fun h => ⟨h.1,h.2.antisymm h.1.ht_nonneg⟩⟩) ▸ t.isClosed_ht_le 0
end Tape
end Conjectures.Bsd.ShaAvImpossibleV1

namespace Conjectures.Bsd.ShaInitialV2.Fixed.FoldedSqFixed
variable {D : Script} [TapeTheory] (S : FoldedSqFixed D)
lemma basis_nice : IsBasisLattice {X | S.Nice X} where
  supClosed _ h _ k := Nice.sup h k
  infClosed _ h _ k := Nice.inf h k
  top_mem := S.nice_top
  bot_mem := S.nice_bot

lemma mem_states {X} : X ∈ S.states ↔ X ∈ closure {X | S.Nice X} := by
  constructor
  · intro h
    refine S.states_le (L := S.basis_nice.complete)
      (fun _ h => S.basis_nice.subset_complete h) (fun g Y k => ?_) h
    exact Set.MapsTo.closure (fun _ h => Nice.motion h g)
      (S.tape.motion g).toPush.continuous k
  · exact fun h => closure_minimal (s := {Y | S.Nice Y}) (fun _ h => Nice.mem_states h) S.states.isClosedFixed h

lemma good (X : S.states) : S.Good X :=
  closure_minimal (s := {Y | S.Nice Y}) (fun _ h => h.good) S.tie.closed
    ((S.mem_states).mp X.property)

lemma inv (X : S.states) : S.tape.Sp X :=
  closure_minimal (s := {Y | S.Nice Y}) (fun _ h => h.inv) S.tape.isClosed_sp
    ((S.mem_states).mp X.property)

lemma adm (X : S.states) : S.tape.Adm X := S.tie.adm (S.good X)

lemma nice_iff (X : S.states) : S.Nice X ↔ S.tape.Small X :=
  ⟨fun h => h.small, fun h => ⟨⟨S.good X, h⟩, S.inv X⟩⟩

def fin : Set S.states := {X | S.Nice X}

lemma basis_fin : IsBasisLattice S.fin := S.basis_nice.restrict S.states

lemma dense_fin : Dense S.fin :=
  Subtype.dense_iff.mpr (by
    intro _ hx
    refine closure_mono ?_ (S.mem_states.mp hx)
    exact fun X (h : S.Nice X) => ⟨⟨X, h.mem_states⟩, h, rfl⟩)
@[simp] lemma cheap_bot : S.Cheap ⊥ := S.tape_valid.cheap_bot
@[simp] lemma cheap_top : S.Cheap ⊤ := S.tape_valid.cheap_top

namespace Cheap
variable {S} {X Y : S.states}

lemma raw (h : S.Cheap X) : S.tape.Cheap X := h

lemma nice (h : S.Cheap X) : S.Nice X := (S.nice_iff X).mpr h.raw.small

lemma inf (h : S.Cheap X) (k : S.Cheap Y) : S.Cheap (X ⊓ Y) :=
  h.raw.inf k

lemma sup (h : S.Cheap X) (k : S.Cheap Y) : S.Cheap (X ⊔ Y) :=
  h.raw.sup k

end Cheap
lemma basis_cheap : IsBasisLattice {X | S.Cheap X} :=
  S.tape.basis_cheap.restrict _

lemma isClosed_cheap : IsClosed {X | S.Cheap X} :=
  S.tape.isClosed_cheap.preimage continuous_subtype_val

def cheapLattice : CompleteSublattice S.states :=
  S.basis_cheap.complete.copy {X | S.Cheap X} S.isClosed_cheap.closure_eq.symm

lemma mem_cheapLattice {X} : X ∈ S.cheapLattice ↔ S.Cheap X := Iff.rfl

variable [FlagTheory.{1}]
def rawFlag (x : S.State) : F S.tape.Cut := push (Subtype.val : S.states → _) x

lemma cut_rawFlag (x : S.State) (t) :
    cut (S.rawFlag x) t = (cut x t : S.states).val :=
  S.states.embed.toPush.cut_push ..
variable (x y : S.State)

lemma rate_raw : rate (F S.tape.Cut) = 1 :=
  (CutTheory.total_obj (X := F S.tape.Cut)).symm.trans S.tape_valid.total_cut

lemma isometry_rawFlag : Isometry S.rawFlag := S.states.embed.isometry_push

lemma len_rawFlag : len (S.rawFlag x) = len x :=
  (S.states.embed.toGrade.len_push x).trans (one_mul _)

lemma pair_rawFlag : pair (S.rawFlag x) (S.rawFlag y) = pair x y :=
  (S.states.embed.pair_push x y).trans (one_mul _)

lemma rawFlag_le_rawFlag : S.rawFlag x ≤ S.rawFlag y ↔ x ≤ y := by
  simp only [le_iff_cut, cut_rawFlag]
  rfl

lemma rawFlag_indic (X : S.states) : S.rawFlag (indic X) = indic (X : S.tape.Cut) :=
  S.states.embed.toPush.push_ind _

lemma rawFlag_zero : S.rawFlag 0 = 0 := S.states.embed.toPush.push_zero

lemma rawFlag_shift (a) : S.rawFlag (shift x a) = shift (S.rawFlag x) a :=
  S.states.embed.toPush.push_shift ..
end Conjectures.Bsd.ShaInitialV2.Fixed.FoldedSqFixed
namespace Conjectures.Bsd.ShaAvImpossibleV1

end Conjectures.Bsd.ShaAvImpossibleV1
end


/-
Adapted from OpenAI, openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaFiniteness
Apache-2.0 https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/LICENSE
Sources in that directory
  Ops/Moves.lean
  Ops/Price.lean
Changes for p653
Prove the grid history identities for the p653 rounds, whose definition
uses a reversed list of indices instead of the upstream rush.
-/

noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Filter Topology Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1 Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaOpsExactSupportsV2

namespace Levels
variable {K : Type} [Field K] (g : Levels) {p : Nat.Primes} {L M : Type*}
variable (f : VPlace K p → Fin g.n → L)

def step (v : VPlace K p) (i : Fin g.n) : Move K L where
  v := ⟨p, v⟩
  d := g.jump i
  nonneg := (g.jump_pos i).le
  X := f v i

@[simp] lemma step_v (v i) : (g.step f v i).v = ⟨p, v⟩ := rfl
@[simp] lemma step_d (v i) : (g.step f v i).d = g.jump i := rfl
@[simp] lemma step_X (v i) : (g.step f v i).X = f v i := rfl

variable [NumberField K]

def burst (i : Fin g.n) : History K L :=
  Finset.univ.toList.map fun v => g.step f v i

lemma mem_burst {m i} : m ∈ g.burst f i ↔ ∃ v, m = g.step f v i := by
  simp [burst, eq_comm]

def rush (j : Fin (g.n + 1)) : History K L :=
  (((List.ofFn (g.burst f)).take j.val).reverse).flatten

@[simp] lemma rush_zero : g.rush f 0 = [] := by simp [rush]

lemma rush_succ (i : Fin g.n) :
    g.rush f i.succ = g.burst f i ++ g.rush f i.castSucc := by
  simp [rush, List.take_succ_eq_append_getElem
    (show i.val < (List.ofFn (g.burst f)).length from by simp)]

def rounds : History K L := g.rush f (.last _)

lemma rounds_eq : g.rounds f = (List.ofFn (g.burst f)).reverse.flatten := by
  rw [rounds, rush, List.take_of_length_le (by simp)]

lemma mem_rounds {m} : m ∈ g.rounds f ↔ ∃ v i, m = g.step f v i := by
  rw [rounds_eq]
  rw [exists_comm]
  simp [mem_burst]

lemma burst_subset (i) : g.burst f i ⊆ g.rounds f := by
  intro m hm
  obtain ⟨v,rfl⟩ := (g.mem_burst f).mp hm
  exact (g.mem_rounds f).mpr ⟨v, i, rfl⟩

lemma rush_subset (j) : g.rush f j ⊆ g.rounds f := by
  rw [rounds_eq]
  exact ((List.take_sublist ..).reverse.flatten).subset

@[simp] lemma on_rounds (P : L → Prop) :
    (g.rounds f).On P ↔ ∀ v i, P (f v i) := by
  constructor
  · intro h v i
    exact h _ ((g.mem_rounds f).mpr ⟨v, i, rfl⟩)
  · intro h m hm
    obtain ⟨v, i, rfl⟩ := (g.mem_rounds f).mp hm
    exact h v i

lemma rounds_at : (g.rounds f).At (fun w => w.1 = p) := by
  intro m hm
  obtain ⟨v, i, rfl⟩ := (g.mem_rounds f).mp hm
  rfl

lemma instCut_rounds (a : L → M) :
    (g.rounds f).instCut a = g.rounds (fun v i => a (f v i)) := by
  rw [rounds_eq, rounds_eq]
  simp only [History.instCut, List.map_flatten, List.map_reverse, List.map_ofFn, burst,
    Function.comp_def, List.map_map]
  rfl

lemma sum_rounds {A : Type*} [AddCommMonoid A] (a : Move K L → A) :
    ((g.rounds f).map a).sum = ∑ v, ∑ i, a (g.step f v i) := by
  rw [rounds_eq, Finset.sum_comm]
  simp only [List.map_flatten, List.sum_flatten, List.map_reverse, List.map_ofFn, List.sum_reverse,
    List.sum_ofFn, burst, Function.comp_apply, List.map_map, Finset.sum_map_toList]

lemma cost_rounds : (g.rounds f).cost = g.hi - g.lo := by
  simp only [History.cost, sum_rounds, Move.cost, step_d, step_v, ← Finset.mul_sum, sum_jump,
    ← Finset.sum_mul, sum_VPlaceWeight, one_mul]

lemma burst_split (i) (v : VPlace K p) :
    ∃ A B : History K L,
      g.burst f i = A ++ g.step f v i :: B ∧
      A.At (· ≠ ⟨p, v⟩) ∧ B.At (· ≠ ⟨p, v⟩) := by
  let h := fun w => g.step f w i
  have skips (l : List (VPlace K p)) (hl : v ∉ l) :
      History.At (· ≠ ⟨p, v⟩) (l.map h) := by
    intro m hm
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
    simpa [h] using show w ≠ v from fun e => hl (e ▸ hw)
  obtain ⟨l, r, e⟩ := List.append_of_mem (show v ∈ Finset.univ.toList by simp)
  have nd := Finset.nodup_toList (Finset.univ : Finset (VPlace K p))
  rw [e, List.nodup_append, List.nodup_cons] at nd
  refine ⟨l.map h, r.map h, ?_,
    skips _ (fun hl => nd.2.2 v hl v List.mem_cons_self rfl), skips _ nd.2.1.1⟩
  rw [burst, e, List.map_append, List.map_cons]

variable {X : Type 1} [Flags X] (Q : VPlace K p → X)

def moves : History K (Obj X) := g.rounds (fun v => g.sample (Q v))

@[simp] lemma on_moves (P : Obj X → Prop) :
    (g.moves Q).On P ↔ ∀ v (i : Fin g.n), P (cut (Q v) (g i.succ)) := g.on_rounds _ P

lemma moves_at : (g.moves Q).At (fun w => w.1 = p) := g.rounds_at _

lemma instCut_moves (a : Obj X → M) :
    (g.moves Q).instCut a = g.rounds (fun v i => a (cut (Q v) (g i.succ))) :=
  g.instCut_rounds _ a

lemma cost_moves : (g.moves Q).cost = g.hi - g.lo := g.cost_rounds _
end Levels

theorem levelsRounds_eq {K : Type} [Field K] [NumberField K] {L : Type*}
    {p : Nat.Primes} (g : Levels) (f : VPlace K p → Fin g.n → L) :
    levelsRounds g f = g.rounds f := by
  rw [levelsRounds, g.rounds_eq, List.ofFn_eq_map, List.map_reverse]
  rfl

end Conjectures.Bsd.ShaAvImpossibleV1
namespace Conjectures.Bsd.ShaInitialV2.Fixed.FoldedSqFixed
open Filter Topology Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1 Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaOpsExactSupportsV2
variable {D : Script} [TapeTheory] [FlagTheory.{1}] (S : FoldedSqFixed D)
    {p : Nat.Primes} (g : Levels) (Q : VPlace D.K p → S.State)

abbrev charges := Conjectures.Bsd.ShaOpsExactSupportsV2.charges S g Q

theorem charges_moves :
    S.charges g Q = (g.moves Q).instCut (Subtype.val : S.states → _) := by
  unfold charges Conjectures.Bsd.ShaOpsExactSupportsV2.charges
  rw [levelsRounds_eq]
  rfl

@[simp]
lemma on_charges (P : S.tape.Cut → Prop) :
    (S.charges g Q).On P ↔ ∀ v (i : Fin g.n), P (cut (Q v) (g i.succ) : S.states).val := by
  rw [charges_moves, History.on_instCut]
  exact g.on_moves Q (fun x => P (x : S.states).val)

lemma charges_eq :
    S.charges g Q = g.rounds fun v i => (cut (Q v) (g i.succ) : S.states).val :=
  (S.charges_moves g Q).trans (g.instCut_moves Q (Subtype.val : S.states → _))

lemma charges_at : (S.charges g Q).At (fun v => v.1 = p) := by
  rw [charges_moves, History.at_instCut]
  exact g.moves_at Q

lemma cost_charges : (S.charges g Q).cost = g.hi - g.lo := by
  rw [charges_moves, History.cost_instCut, Levels.cost_moves]

lemma stored_charges (hp : Unram D.K p) : Stored S (S.charges g Q) where
  active := (S.charges_at g Q).imp fun v hv => by rw [hv]; exact hp
  on_states := (S.on_charges ..).mpr fun _ _ => Subtype.property _
end Conjectures.Bsd.ShaInitialV2.Fixed.FoldedSqFixed
namespace Conjectures.Bsd.ShaAvImpossibleV1

end Conjectures.Bsd.ShaAvImpossibleV1
end


/-
Adapted from OpenAI, openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaFiniteness
Apache-2.0 https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/LICENSE
Sources in that directory
  Ops/Price.lean
  Ops/HN.lean
  Ops/BasicTheory.lean
  Tape/Price.lean
Changes for p653
Identify the chosen flag in quoteFlag by its cuts. Work with the p653 price
on every unramified prime. The supplied unramified proof determines each
occurrence of the actual price in the construction.
-/

noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1
open Filter Topology Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1 Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaOpsExactSupportsV2

namespace Delay
open CutTheory
variable {X : Type*} [Flags X]

structure AtPrice (D : Delay (Obj X)) (x : X) : Prop extends D.Good where
  capped : Capped x
  cut_eq (t : ℝ) : cut x t = D.leader (-t)
  deg_bot : D.deg ⊥ = 0

variable {D : Delay (Obj X)} {x : X} {W : Obj X}

variable [CutTheory X]
lemma Good.atPrice (h : D.Good) (z : D.deg ⊥ = 0)
    {a b : ℝ} (ha : D.Opt a ⊥) (hb : D.Opt b ⊤) :
    D.AtPrice (assemble X fun t => D.leader (-t)) := by
  have low (t) (ht : t ≤ -b) : D.leader (-t) = ⊤ :=
    top_unique ((le_leader hb).trans (h.mono (le_neg.mpr ht)))
  have high (t) (ht : -a < t) : D.leader (-t) = ⊥ :=
    bot_unique (h.opt_mono (h.opt_leader _) ha (neg_lt.mp ht))
  have H : IsFil (fun t => D.leader (-t)) := by
    refine isFil_bounded _ (fun _ _ e => h.mono (neg_le_neg e)) (fun t => ?_) _ _ low high
    have e : Set.Iic t = insert t (Set.Iio t) := by
      ext; simp only [Set.mem_Iic, Set.mem_insert_iff, Set.mem_Iio, le_iff_eq_or_lt]
    rw [e, continuousWithinAt_insert_self]
    exact (h.right _).comp tendsto_neg_nhdsLT
  refine ⟨h, ⟨-b,-a,?_⟩, congrFun (cut_assemble H), z⟩
  rw [anchor_le_iff, le_anchor_iff, cut_assemble H]
  exact ⟨low _ le_rfl, high⟩
end Delay

namespace Tape
variable [TapeTheory] [FlagTheory.{1}] {D : Script} {S : Square D} (t : Tape S)

abbrev price (B : t.Hist) := tapePrice t B

variable [Fact t.Valid]
lemma atPrice (B : t.Hist) : (t.delay B).AtPrice (t.price B) :=
  (t.valid.delay_good B).atPrice (X := F t.Cut) (a := 0) (b := B.cost) (t.deg_bot B) (t.opt_bot B) (t.opt_top B)

lemma cut_price (B s) : cut (t.price B) s = t.hn B (-s) :=
  (t.atPrice B).cut_eq s
end Tape
end Conjectures.Bsd.ShaAvImpossibleV1

open Filter Topology Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1 Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaOpsExactSupportsV2 Conjectures.Bsd.ShaInitialV2.Fixed

namespace Conjectures.Bsd.ShaOpsExactSupportsV2.Stored

variable {D : Script} [TapeTheory] {S : FoldedSqFixed D} {B : S.tape.Hist}
lemma good (h : Stored S B) : B.On S.Good :=
  h.on_states.imp fun X hx => S.good ⟨X,hx⟩

lemma inv (h : Stored S B) : B.On S.tape.Sp :=
  h.on_states.imp fun X hx => S.inv ⟨X,hx⟩

lemma nice_hn (h : Stored S B) (w) : S.Nice (S.tape.hn B w) :=
  ⟨⟨S.tie.good_hn h.active h.good _, ((S.tape_valid.delay_good B).opt_leader w).1⟩,
    S.tape_valid.sp_hn h.inv w⟩

lemma lives [FlagTheory.{1}] (h : Stored S B) :
    Lives S.states (S.tape.price B) := by
  intro t
  rw [S.tape.cut_price]
  exact (h.nice_hn _).mem_states

lemma raw_quoteFlag [FlagTheory.{1}] (h : Stored S B) :
    S.rawFlag (quoteFlag S B) = S.tape.price B := by
  have he : ∃ y : S.State, ∀ t, (cut y t).val = cut (tapePrice S.tape B) t :=
    ⟨h.lives.restrict, fun t => congrArg Subtype.val (h.lives.cut_restrict t)⟩
  rw [quoteFlag, dite_eq_left he]
  exact cut_ext fun t => (S.cut_rawFlag _ t).trans (he.choose_spec t)
end Conjectures.Bsd.ShaOpsExactSupportsV2.Stored

namespace Conjectures.Bsd.ShaInitialV2.Fixed.FoldedSqFixed

variable {D : Script} [TapeTheory] [FlagTheory.{1}] (S : FoldedSqFixed D)
  {p : Nat.Primes}

lemma raw_gridPrice (g : Levels) (Q : VPlace D.K p → S.State) (hp : Unram D.K p) :
    S.rawFlag (gridPrice S g Q) = shift (S.tape.price (S.charges g Q)) g.hi := by
  rw [← (S.stored_charges g Q hp).raw_quoteFlag]
  exact S.states.embed.toPush.push_shift ..

variable [BasicPriceTheoryExact]

open Classical in
def priceP (Q : VPlace D.K p → S.State) : S.State :=
  if h : Unram D.K p then (BasicPriceTheoryExact.has S h).choose Q else 0

variable (hp : Unram D.K p)
include hp

lemma priceP_eq : S.priceP = (BasicPriceTheoryExact.has S hp).choose := by
  funext Q
  rw [priceP, dite_eq_left hp]

lemma pricing : PricingExact S p S.priceP := by
  rw [S.priceP_eq hp]
  exact (BasicPriceTheoryExact.has S hp).choose_spec

lemma price_zero : S.priceP (p := p) 0 = 0 := (S.pricing hp).zero

lemma price_mono : Monotone (S.priceP (p := p)) :=
  fun _ _ => (S.pricing hp).law.mono (fun _ => trivial) (fun _ => trivial)

variable (Q R : VPlace D.K p → S.State)

lemma price_act (k) : S.priceP (fun v => gateAct S.motion k (Q v)) =
    gateAct S.motion k (S.priceP Q) :=
  (S.pricing hp).act Q k

lemma len_price : len (S.priceP Q) = ∑ v, VPlaceWeight v * len (Q v) :=
  (S.pricing hp).law.trace (fun _ => trivial)

lemma price_shift (r : VPlace D.K p → ℝ) :
    S.priceP (fun v => shift (Q v) (r v)) = shift (S.priceP Q) (∑ v, VPlaceWeight v * r v) :=
  (S.pricing hp).law.cash (fun _ => trivial) r

lemma dist_price_le : dist (S.priceP Q) (S.priceP R) ≤ ∑ v, VPlaceWeight v * dist (Q v) (R v) :=
  (S.pricing hp).law.dist_le (fun _ => trivial) (fun _ => trivial)

lemma size_price_le : size (S.priceP Q) ≤ ∑ v, VPlaceWeight v * size (Q v) := by
  simpa [S.price_zero hp, dist_origin] using S.dist_price_le hp Q 0

lemma size_price_const_le (x : S.State) : size (S.priceP (p := p) fun _ => x) ≤ size x :=
  (S.size_price_le hp _).trans_eq (by rw [← Finset.sum_mul, sum_VPlaceWeight, one_mul])

lemma continuous_price : Continuous (S.priceP (p := p)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  exact squeeze_zero (fun _ => dist_nonneg) (fun y => S.dist_price_le hp y x)
    (by
      have hh : Continuous (fun y : VPlace D.K p → S.State => ∑ v, VPlaceWeight v * dist (y v) (x v)) := by fun_prop
      simpa using hh.tendsto x)

variable {Q} {g : Levels} (h : ∀ v, SupportsExact g (Q v))
include h

lemma price_grid : S.priceP Q = gridPrice S g Q := (S.pricing hp).grid h

lemma raw_price :
    S.rawFlag (S.priceP Q) = shift (S.tape.price (S.charges g Q)) g.hi := by
  rw [S.price_grid hp h]
  exact S.raw_gridPrice _ _ hp

lemma cut_price' (t) :
    (cut (S.priceP Q) t : S.states).val = S.tape.hn (S.charges g Q) (g.hi - t) := by
  rw [← S.cut_rawFlag, S.raw_price hp h, cut_shift, S.tape.cut_price, neg_sub]

lemma nice_cut_price (t) : S.Nice (cut (S.priceP Q) t : S.states).val := by
  rw [S.cut_price' hp h]
  exact (S.stored_charges g Q hp).nice_hn _
lemma le_deg_charges (X : S.states) :
    (∑ v, VPlaceWeight v * pair (Q v) (ind X)) - S.tape.ht X ≤
      S.tape.deg (S.charges g Q) X + g.hi * len X := by
  simpa only [S.tape.deg_nil, neg_add_eq_sub, List.append_nil] using
    (S.pricing hp).gain h [] X
end Conjectures.Bsd.ShaInitialV2.Fixed.FoldedSqFixed
namespace Conjectures.Bsd.ShaInitialV2.Fixed.ModelFixed
variable {D : Script} [TapeTheory] [FlagTheory.{1}] [PriceTheoryExact]
    (S : ModelFixed D) {p : Nat.Primes}

lemma priceP_exact (hp : Unram D.K p) :
    S.toFoldedSqFixed.priceP = ModelFixedExact.exactPrice S hp :=
  S.toFoldedSqFixed.priceP_eq hp

end Conjectures.Bsd.ShaInitialV2.Fixed.ModelFixed
namespace Conjectures.Bsd.ShaAvImpossibleV1

end Conjectures.Bsd.ShaAvImpossibleV1
end

/- Adapted from OpenAI, openai/math, Apache-2.0,
25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/ShaFiniteness/Ops/{Relimit}.lean.
Modifications for explicit exact supports, declared theories, typed
interfaces and a truncation bound in place of the scoring representation. -/
noncomputable section
namespace Conjectures.Bsd.ShaAvImpossibleV1
open AR ShaOpsExactSupportsV2 Filter Topology Set MeasureTheory
open AR.CutTheory AR.LawTheory
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsExactSupportsV2.ModelFixedExact

variable [TapeTheory] [FlagTheory.{1}] {D : Script} {p : Nat.Primes}
end Conjectures.Bsd.ShaAvImpossibleV1
namespace Conjectures.Bsd.ShaInitialV2.Fixed.FoldedSqFixed
open Conjectures.Bsd.ShaAvImpossibleV1 Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaOpsExactSupportsV2 Filter Topology
variable [TapeTheory] [FlagTheory.{1}] {D : Script} {p : Nat.Primes}
variable [BasicPriceTheoryExact] (S : FoldedSqFixed D) (hp : Unram D.K p)
include hp

lemma price_const_anchor (a : ℝ) : S.priceP (p := p) (fun _ => anchor a) = anchor a := by
  have h := S.price_shift hp 0 (fun _ => a)
  rw [S.price_zero hp, ← Finset.sum_mul, sum_VPlaceWeight, one_mul] at h
  exact h

lemma cap_price {a b} {x : VPlace D.K p → S.State}
    (h : ∀ v, InCap a b (x v)) : InCap a b (S.priceP x) :=
  ⟨(S.price_const_anchor hp a).symm.trans_le (S.price_mono hp (fun v => (h v).1)),
    (S.price_mono hp (fun v => (h v).2)).trans_eq (S.price_const_anchor hp b)⟩


lemma dist_price_lt {ε : ℝ} {x y : VPlace D.K p → S.State}
    (h : ∀ v, dist (x v) (y v) < ε) : dist (S.priceP x) (S.priceP y) < ε := by
  have ne : (Finset.univ : Finset (VPlace D.K p)).Nonempty := by
    by_contra he
    have q : ∑ v : VPlace D.K p, VPlaceWeight v = 1 := sum_VPlaceWeight
    rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty] at q
    exact zero_ne_one q
  apply (S.dist_price_le hp x y).trans_lt
  calc
    _ < ∑ v : VPlace D.K p, VPlaceWeight v * ε :=
      Finset.sum_lt_sum_of_nonempty ne
        fun v _ => mul_lt_mul_of_pos_left (h v) (VPlaceWeight_pos v)
    _ = ε := by rw [← Finset.sum_mul, sum_VPlaceWeight, one_mul]

end Conjectures.Bsd.ShaInitialV2.Fixed.FoldedSqFixed

namespace Conjectures.Bsd.ShaAvImpossibleV1
open AR ShaOpsExactSupportsV2 Filter Topology Set MeasureTheory
open AR.CutTheory AR.LawTheory
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsExactSupportsV2.ModelFixedExact
variable [TapeTheory] [FlagTheory.{1}] {D : Script} {p : Nat.Primes}

lemma lawEvalExact {X : Type 1} [Flags X] (m : Meter X) (z : Chamber) :
    displ 0 (m.eval z) = displ 0 (m.dial z.vec) := by
  apply Measure.ext_of_Ici
  intro t
  have e := congrArg ENNReal.ofReal
    (((tail_displ (m.eval z) t).trans (by
      rw [Meter.eval, Meter.act, cut_gateAct, (m.action z.gate).len_eq])).trans
      (tail_displ (m.dial z.vec) t).symm)
  rwa [ofReal_measureReal, ofReal_measureReal] at e
variable [PriceTheoryExact]
namespace Ops

/-- Single-bin compactness data for a sequence of models.
The filter will be a free ultrafilter. -/
structure Relimit (l : Filter ℕ) (S : ℕ → ModelFixed D) (T : FoldedSqFixed D) where
  m : CutMatch l (fun n => (S n).State) T.State
  move (g : Gate) {A a} :
    m.Rel A a → m.Rel (fun n => (S n).motion g (A n)) (T.motion g a)
  cheap (A) :
    (∀ n, (S n).Cheap (A n)) → ∃ a, m.Rel A a ∧ T.Cheap a
  /-- Match the greatest optimizers at delays regular in the output. -/
  optimizer {p : Nat.Primes} (hp : Unram D.K p) (g : Levels)
      (x : (n : ℕ) → VPlace D.K p → (S n).State) (y : VPlace D.K p → T.State)
      (hx : ∀ n v, SupportsExact g (x n v)) (hy : ∀ v, SupportsExact g (y v))
      (match_levels : ∀ v (i : Fin g.n), m.Rel
        (fun n => cut (x n v) (g i.succ)) (cut (y v) (g i.succ)))
      (free : ∀ n v (i : Fin g.n), (S n).Cheap (cut (x n v) (g i.succ)))
      (t : ℝ) (ht : ContinuousAt (cut (T.priceP y)) t) :
    m.Rel (fun n => cut ((S n).priceP (x n)) t) (cut (T.priceP y) t)

namespace Relimit

variable {l : Filter ℕ} [l.NeBot] {S : ℕ → ModelFixed D} {T : FoldedSqFixed D} (r : Relimit l S T)

lemma exists_meter :
    ∃ b : Meter T.State, b.action = T.motion ∧ (∀ v t, T.Cheap (cut (b.dial v) t)) ∧
      ∀ z t, r.m.Rel (fun n => cut ((S n).meter.eval z) t) (cut (b.eval z) t) := by
  choose A hA hC using fun v t => r.cheap _ fun n => (S n).cheap_dial v t
  obtain ⟨b,e,h⟩ := r.m.exists_meter (fun n => (S n).meter) T.motion
    (fun n => (S n).rate_state.trans T.rate_state.symm)
    (fun g _ _ k => by simp only [ModelFixed.action]; exact r.move g k)
    (fun v t => ⟨_, hA v t⟩)
  refine ⟨b,e,fun v t => ?_, fun z t => ?_⟩
  · rw [r.m.eq (h v t) (hA v t) (fun _ => rfl)]
    exact hC v t
  · simp only [Meter.eval, Meter.act, cut_gateAct, ModelFixed.action, e]
    exact r.move _ (h _ _)

variable (hp : Unram D.K p)
include hp

omit [l.NeBot] in
lemma lim_price
    (x : (n : ℕ) → VPlace D.K p → (S n).State) (y : VPlace D.K p → T.State)
    (h : ∀ v t, r.m.Rel (fun n => cut (x n v) t) (cut (y v) t))
    (cheap : ∀ n v t, (S n).Cheap (cut (x n v) t))
    (law : ∀ n v, displ 0 (x n v) = displ 0 (y v)) :
    r.m.Lim (fun n => (S n).priceP (x n)) (T.priceP y) := by
  apply r.m.lim_of_approx
  intro ε he
  obtain ⟨i, hi⟩ := (eventually_all.mpr (fun v =>
    (Levels.tendsto_err (y v)).eventually (gt_mem_nhds he))).exists
  let g := Levels.approx i
  refine ⟨fun n => (S n).priceP (fun v => g.round (x n v)),
    T.priceP (fun v => g.round (y v)), ?_, fun n => ?_, ?_⟩
  · exact r.m.lim_of_cap (fun n => (S n).rate_state) T.rate_state
      (fun n => (S n).cap_price hp (fun _ => (g.supports_round _).cap))
      (T.cap_price hp (fun _ => (g.supports_round _).cap))
      (r.optimizer hp g _ _ (fun _ _ => g.supports_round _) (fun _ => g.supports_round _)
        (fun _ _ => by simp only [g.cut_round]; exact h _ _)
        (fun _ _ _ => by rw [g.cut_round]; exact cheap ..))

  · exact (S n).dist_price_lt hp fun v => (g.le_err (law n v)).trans_lt (hi v)
  · exact T.dist_price_lt hp fun v => (g.le_err (x := y v) (y := y v) rfl).trans_lt (hi v)

include r in
lemma compact {M : Menu} (menu : M ≤ T.menu)
    (fees : ∀ b : Fee D, b.Valid M → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in l, T.fee b ≤ (S n).fee b + ε) :
    ∃ t : RequestedFixed D M, Nonempty (Transfer l (fun n => exactSite (S n) hp M) (exactSite t.val hp M)) := by
  obtain ⟨b,a,c,h⟩ := r.exists_meter
  have ce (z : Chamber) (t : ℝ) : T.Cheap (cut (b.eval z) t) := by
    obtain ⟨u, hu, k⟩ := r.cheap _ fun n => (S n).cheap_eval z t
    rwa [r.m.eq (h z t) hu (fun _ => rfl)]
  let out : ModelFixed D := ⟨T,b,a,c,ce⟩
  refine ⟨⟨out, menu⟩, ⟨{
    budget := ?_
    Rel := r.m.Lim
    atom := ?_
    zero := r.m.lim_zero
    shift := CutMatch.Lim.shift
    dil := CutMatch.Lim.dil
    sup := CutMatch.Lim.sup
    inf := CutMatch.Lim.inf
    trace := CutMatch.Lim.trace
    size_limit := CutMatch.Lim.tendsto_size
  }⟩⟩
  · intro f ε he
    change ∀ᶠ n in l, out.budget M f ≤ (S n).budget M f + ε
    by_cases w : f.Valid M

    · simp only [ModelFixed.budget, ite_eq_left w]
      exact fees f w ε he
    · simp only [ModelFixed.budget, ite_eq_right w, zero_add]
      exact .of_forall fun _ => he.le
  · intro z
    change r.m.Lim (fun n => exactPrice (S n) hp (fun v => (S n).meter.eval (z v)))
      (exactPrice out hp (fun v => b.eval (z v)))
    simp only [← ModelFixed.priceP_exact]
    exact r.lim_price hp (fun n v => (S n).meter.eval (z v)) (fun v => b.eval (z v))
      (fun v => h (z v)) (fun n v => (S n).cheap_eval (z v))
      (fun n v => by rw [lawEvalExact, lawEvalExact, Meter.dial_law, Meter.dial_law,
        (S n).rate_state,T.rate_state])

end Relimit
end Ops
end Conjectures.Bsd.ShaAvImpossibleV1
end
