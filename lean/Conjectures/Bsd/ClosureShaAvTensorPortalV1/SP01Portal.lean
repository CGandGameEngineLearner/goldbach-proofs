import Conjectures.Bsd.ClosureShaAvTensorPortalV1.T02Tensor
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Algebra.Ring.Real


section










section
noncomputable section

open Filter Topology
namespace Conjectures.Bsd.ShaAvStagePortalV1.SF

structure ScoreScale (I : Type) where
  ultra : Ultrafilter ℕ
  round : I → ℕ
  row : ℕ → Finset I
  mem_row {i n} : i ∈ row n ↔ round i = n
  wt : I → ℝ
  pos (i) : 0 < wt i

namespace ScoreScale

variable {I : Type} (s : ScoreScale I)

def Free : Prop := (s.ultra : Filter ℕ) ≤ atTop

theorem nonneg (i) : 0 ≤ s.wt i := (s.pos i).le


def total (x : I → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ s.row n, s.wt i * x i

def Reads (x : I → ℝ) (a : ℝ) : Prop :=
  Tendsto (s.total x) s.ultra (𝓝 a)

def Bound (x : I → ℝ) : Prop :=
  ∃ C, ∀ᶠ n in s.ultra, |s.total x n| ≤ C

def score (x : I → ℝ) : ℝ :=
  limUnder s.ultra (s.total x)


def filter : Filter I where
  sets := {u | ∀ᶠ n in s.ultra, ∀ i ∈ s.row n, i ∈ u}
  univ_sets := Eventually.of_forall fun _ _ _ => Set.mem_univ _
  sets_of_superset h h' := Eventually.mono h fun _ a i hi => h' (a i hi)
  inter_sets h k := Eventually.mono (Eventually.and h k) fun _ a i hi => ⟨a.1 i hi, a.2 i hi⟩

theorem eventually {p : I → Prop} : (∀ᶠ i in s.filter, p i) ↔
    (∀ᶠ n in s.ultra, ∀ i ∈ s.row n, p i) := Iff.rfl

theorem tendsto_round : Tendsto s.round s.filter s.ultra := by
  intro t ht
  change ∀ᶠ i in s.filter, s.round i ∈ t
  exact s.eventually.mpr (Eventually.mono ht fun n hn i hi => (s.mem_row.mp hi).symm ▸ hn)

variable {x y z : I → ℝ} {a b : ℝ}

theorem total_mono (n : ℕ) (h : ∀ i ∈ s.row n, x i ≤ y i) :
    s.total x n ≤ s.total y n :=
  Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (s.nonneg i)

theorem total_eventually_mono (h : ∀ᶠ i in s.filter, x i ≤ y i) :
    ∀ᶠ n in s.ultra, s.total x n ≤ s.total y n :=
  (s.eventually.mp h).mono (s.total_mono)

theorem total_zero (n) : s.total (fun _ => 0) n = 0 := by simp [total]

theorem total_add (x y : I → ℝ) (n) :
    s.total (fun i => x i + y i) n = s.total x n + s.total y n := by
  simp [total, mul_add, Finset.sum_add_distrib]

theorem total_neg (x : I → ℝ) (n) :
    s.total (fun i => - x i) n = - s.total x n := by
  simp [total]

theorem total_sub (x y : I → ℝ) (n) :
    s.total (fun i => x i - y i) n = s.total x n - s.total y n := by
  simp [sub_eq_add_neg, total_add, total_neg]

theorem total_const_mul (r : ℝ) (x : I → ℝ) (n) :
    s.total (fun i => r * x i) n = r * s.total x n := by
  simp only [total, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem total_nonneg (n : ℕ) (h : ∀ i ∈ s.row n, 0 ≤ x i) :
    0 ≤ s.total x n := (s.total_zero n).symm.le.trans (s.total_mono n h)

theorem reads_zero : s.Reads (fun _ => 0) 0 :=
  tendsto_const_nhds.congr fun n => (s.total_zero n).symm

variable {s}

theorem Reads.tendsto (h : s.Reads x a) : Tendsto (s.total x) s.ultra (𝓝 a) := h

theorem Reads.unique (h : s.Reads x a) (k : s.Reads x b) : a = b :=
  tendsto_nhds_unique h k

theorem Reads.score (h : s.Reads x a) : s.score x = a :=
  h.tendsto.limUnder_eq

theorem Reads.le' (hx : s.Reads x a) (hy : s.Reads y b)
    (h : ∀ᶠ i in s.filter, x i ≤ y i) : a ≤ b :=
  le_of_tendsto_of_tendsto hx hy (s.total_eventually_mono h)

theorem Reads.le (hx : s.Reads x a) (hy : s.Reads y b)
    (h : ∀ i, x i ≤ y i) : a ≤ b := hx.le' hy (Eventually.of_forall h)

theorem Reads.nonneg (hx : s.Reads x a) (h : ∀ i, 0 ≤ x i) : 0 ≤ a :=
  s.reads_zero.le hx h

theorem Reads.congr' (hx : s.Reads x a) (h : ∀ᶠ i in s.filter, x i = y i) :
    s.Reads y a := by
  refine hx.tendsto.congr' ?_
  filter_upwards [s.eventually.mp h] with n hn
  exact Finset.sum_congr rfl fun i hi => congrArg _ (hn i hi)

theorem Reads.congr (hx : s.Reads x a) (h : ∀ i, x i = y i) : s.Reads y a :=
  hx.congr' (Eventually.of_forall h)

theorem Reads.add (hx : s.Reads x a) (hy : s.Reads y b) :
    s.Reads (fun i => x i + y i) (a + b) :=
  (hx.tendsto.add hy.tendsto).congr fun n => (s.total_add x y n).symm

theorem Reads.neg (hx : s.Reads x a) : s.Reads (fun i => - x i) (-a) :=
  hx.tendsto.neg.congr fun n => (s.total_neg x n).symm

theorem Reads.sub (hx : s.Reads x a) (hy : s.Reads y b) :
    s.Reads (fun i => x i - y i) (a - b) :=
  (hx.tendsto.sub hy.tendsto).congr fun n => (s.total_sub x y n).symm

theorem Reads.const_mul (hx : s.Reads x a) (r : ℝ) :
    s.Reads (fun i => r * x i) (r * a) :=
  (hx.tendsto.const_mul r).congr fun n => (s.total_const_mul r x n).symm

theorem Reads.mul_const (hx : s.Reads x a) (r : ℝ) :
    s.Reads (fun i => x i * r) (a * r) := by
  simp_rw [mul_comm _ r]
  exact hx.const_mul r

theorem Reads.sum {κ : Type*} {u : κ → I → ℝ} {c : κ → ℝ} {t : Finset κ}
    (h : ∀ j ∈ t, s.Reads (u j) (c j)) :
    s.Reads (fun i => ∑ j ∈ t, u j i) (∑ j ∈ t, c j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using s.reads_zero
  | insert j t hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem Reads.bound (hx : s.Reads x a) : s.Bound x :=
  ⟨|a| + 1, hx.tendsto.abs.eventually (ge_mem_nhds (lt_add_one _))⟩

theorem Bound.reads (hx : s.Bound x) : s.Reads x (s.score x) := by
  obtain ⟨M, hM⟩ := hx
  have h : ((s.ultra.map (s.total x)) : Filter ℝ) ≤ 𝓟 (Set.Icc (-M) M) :=
    le_principal_iff.mpr (without_expected_type hM.mono fun _ => abs_le.mp)
  obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds _ h
  change s.Reads x a at ha
  rwa [ha.score]

theorem bound_zero (s : ScoreScale I) : s.Bound (fun _ => 0) := s.reads_zero.bound

theorem Bound.add (hx : s.Bound x) (hy : s.Bound y) : s.Bound (fun i => x i + y i) :=
  (hx.reads.add hy.reads).bound

theorem Bound.neg (hx : s.Bound x) : s.Bound (fun i => - x i) := hx.reads.neg.bound

theorem Bound.sub (hx : s.Bound x) (hy : s.Bound y) : s.Bound (fun i => x i - y i) :=
  (hx.reads.sub hy.reads).bound

theorem Bound.const_mul (hx : s.Bound x) (r : ℝ) : s.Bound (fun i => r * x i) :=
  (hx.reads.const_mul r).bound

theorem Bound.mul_const (hx : s.Bound x) (r : ℝ) : s.Bound (fun i => x i * r) :=
  (hx.reads.mul_const r).bound

theorem Bound.sum {κ : Type*} {u : κ → I → ℝ} {t : Finset κ}
    (h : ∀ j ∈ t, s.Bound (u j)) :
    s.Bound (fun i => ∑ j ∈ t, u j i) :=
  (Reads.sum (fun j hj => (h j hj).reads)).bound

theorem Bound.congr' (hx : s.Bound x) (h : ∀ᶠ i in s.filter, x i = y i) :
    s.Bound y := (hx.reads.congr' h).bound

theorem Bound.congr (hx : s.Bound x) (h : ∀ i, x i = y i) :
    s.Bound y := (hx.reads.congr h).bound

theorem Bound.between' (hx : s.Bound x) (hz : s.Bound z)
    (h : ∀ᶠ i in s.filter, x i ≤ y i) (k : ∀ᶠ i in s.filter, y i ≤ z i) :
    s.Bound y := by
  obtain ⟨M,hM⟩ := hx
  obtain ⟨N,hN⟩ := hz
  refine ⟨max M N, ?_⟩
  filter_upwards [hM, hN, s.total_eventually_mono h, s.total_eventually_mono k]
    with i h1 h2 h3 h4
  exact abs_le.mpr ⟨(abs_le.mp (h1.trans (le_max_left M N))).1.trans h3,
    h4.trans (abs_le.mp (h2.trans (le_max_right M N))).2⟩

theorem Bound.between (hx : s.Bound x) (hz : s.Bound z)
    (h : ∀ i, x i ≤ y i) (k : ∀ i, y i ≤ z i) :
    s.Bound y := hx.between' hz (Eventually.of_forall h) (Eventually.of_forall k)

theorem Bound.mono (hx : s.Bound x) (h : ∀ i, 0 ≤ y i) (k : ∀ i, y i ≤ x i) :
    s.Bound y := s.bound_zero.between hx h k


def seq (u : Ultrafilter ℕ) : ScoreScale ℕ where
  ultra := u
  round := id
  row n := {n}
  mem_row := Finset.mem_singleton
  wt _ := 1
  pos _ := one_pos

theorem total_seq (u) (v : ℕ → ℝ) (n) : (seq u).total v n = v n := by
  simp [total, seq]

theorem reads_seq {u} {v : ℕ → ℝ} :
    (seq u).Reads v a ↔ Tendsto v u (𝓝 a) := by
  unfold Reads
  rw [show _ = v from funext (total_seq u v)]
  rfl

theorem filter_seq (u) : (seq u).filter = u := by
  ext
  simp [← eventually_mem_set, eventually, seq]


def single : ScoreScale Unit where
  ultra := pure 0
  round _ := 0
  row n := if 0 = n then {()} else ∅
  mem_row := by intro _ _; split <;> simp_all
  wt _ := 1
  pos _ := one_pos

theorem reads_single' (v : Unit → ℝ) : single.Reads v (v ()) := by
  change Tendsto _ (pure 0) _
  have : single.total v 0 = v () := by simp [total, single]
  rw [← this, tendsto_pure_left]
  exact pure_le_nhds _

theorem reads_single {v : Unit → ℝ} : single.Reads v a ↔ v () = a :=
  ⟨(reads_single' v).unique, fun h => h ▸ reads_single' v⟩

theorem bound_single (v : Unit → ℝ) : single.Bound v := (reads_single' v).bound

theorem score_single (v : Unit → ℝ) : single.score v = v () := (reads_single' v).score

end ScoreScale
end Conjectures.Bsd.ShaAvStagePortalV1.SF
end
end
end


section



























section
noncomputable section

open Conjectures.Bsd.ShaAvTensorV1.AR
namespace Conjectures.Bsd.ShaAvStagePortalV1.SF

structure Stage where
  Mark : (α : Type 1) → [AddCommGroup α] → Type 2
  adm {α : Type 1} [AddCommGroup α] (X : Mark α) : AddSubgroup α → Prop
  wt {α : Type 1} [AddCommGroup α] (X : Mark α) : AddSubgroup α → ℝ
  wire {α β : Type 1} [AddCommGroup α] [AddCommGroup β] (X : Mark α) (Y : Mark β) :
    AddSubgroup (α →+ β)

  mp {α β : Type 1} [AddCommGroup α] [AddCommGroup β] (X : Mark α) (Y : Mark β) : Mark (α × β)
  mPi {ι : Type} [Finite ι] {α : ι → Type 1} [∀ i, AddCommGroup (α i)]
    (X : ∀ i, Mark (α i)) : Mark (∀ i, α i)
  ms {α : Type 1} [AddCommGroup α] (X : Mark α) (U : AddSubgroup α) :
    adm X U → Mark U
  mq {α : Type 1} [AddCommGroup α] (X : Mark α) (U : AddSubgroup α) :
    adm X U → Mark (α ⧸ U)
  mt {α β : Type 1} [AddCommGroup α] [AddCommGroup β] (X : Mark α) : (α ≃+ β) → Mark β

  adm_bot {α : Type 1} [AddCommGroup α] (X : Mark α) : adm X ⊥
  adm_top {α : Type 1} [AddCommGroup α] (X : Mark α) : adm X ⊤
  adm_inf {α : Type 1} [AddCommGroup α] (X : Mark α) {U V} :
    adm X U → adm X V → adm X (U ⊓ V)
  adm_sup {α : Type 1} [AddCommGroup α] (X : Mark α) {U V} :
    adm X U → adm X V → adm X (U ⊔ V)
  wt_bot {α : Type 1} [AddCommGroup α] (X : Mark α) : wt X ⊥ = 0
  wt_mono {α : Type 1} [AddCommGroup α] (X : Mark α) {U V} :
    adm X U → adm X V → U ≤ V → wt X U ≤ wt X V
  wt_val {α : Type 1} [AddCommGroup α] (X : Mark α) {U V} :
    adm X U → adm X V → wt X (U ⊓ V) + wt X (U ⊔ V) = wt X U + wt X V

  adm_map {α β : Type 1} [AddCommGroup α] [AddCommGroup β] {X : Mark α} {Y : Mark β}
    {f : α →+ β} {U} : f ∈ wire X Y → adm X U → adm Y (U.map f)
  adm_comap {α β : Type 1} [AddCommGroup α] [AddCommGroup β] {X : Mark α} {Y : Mark β}
    {f : α →+ β} {V} : f ∈ wire X Y → adm Y V → adm X (V.comap f)
  wt_map {α β : Type 1} [AddCommGroup α] [AddCommGroup β] {X : Mark α} {Y : Mark β}
    {f : α →+ β} {U} : f ∈ wire X Y → adm X U →
      wt Y (U.map f) + wt X (U ⊓ f.ker) = wt X U

  wid {α : Type 1} [AddCommGroup α] (X : Mark α) : AddMonoidHom.id α ∈ wire X X
  wcomp {α β γ : Type 1} [AddCommGroup α] [AddCommGroup β] [AddCommGroup γ]
    {X : Mark α} {Y : Mark β} {Z : Mark γ} {f : β →+ γ} {g : α →+ β} :
    f ∈ wire Y Z → g ∈ wire X Y → f.comp g ∈ wire X Z
  wpair {α β γ : Type 1} [AddCommGroup α] [AddCommGroup β] [AddCommGroup γ]
    {X : Mark α} {Y : Mark β} {Z : Mark γ} {f : α →+ β} {g : α →+ γ} :
    f ∈ wire X Y → g ∈ wire X Z → f.prod g ∈ wire X (mp Y Z)
  wfst {α β : Type 1} [AddCommGroup α] [AddCommGroup β] (X : Mark α) (Y : Mark β) :
    AddMonoidHom.fst α β ∈ wire (mp X Y) X
  wsnd {α β : Type 1} [AddCommGroup α] [AddCommGroup β] (X : Mark α) (Y : Mark β) :
    AddMonoidHom.snd α β ∈ wire (mp X Y) Y
  weval {ι : Type} [Finite ι] {α : ι → Type 1} [∀ i, AddCommGroup (α i)]
    (X : ∀ i, Mark (α i)) (i : ι) :
    Pi.evalAddMonoidHom α i ∈ wire (mPi X) (X i)
  wincl {α : Type 1} [AddCommGroup α] (X : Mark α)
    (U : AddSubgroup α) (h : adm X U) : U.subtype ∈ wire (ms X U h) X
  wproj {α : Type 1} [AddCommGroup α] (X : Mark α)
    (U : AddSubgroup α) (h : adm X U) :
    QuotientAddGroup.mk' U ∈ wire X (mq X U h)
  wtrans {α β : Type 1} [AddCommGroup α] [AddCommGroup β] (X : Mark α) (e : α ≃+ β) :
    e.toAddMonoidHom ∈ wire X (mt X e)

namespace Stage

structure Obj (C : Stage) where
  α : Type 1
  [group : AddCommGroup α]
  mark : C.Mark α

instance {C : Stage} (X : C.Obj) : AddCommGroup X.α := X.group

variable {C : Stage}

instance : CoeSort C.Obj (Type 1) := ⟨Obj.α⟩


abbrev pi (C : Stage) {ι : Type} [Finite ι] (X : ι → C.Obj) : C.Obj :=
  ⟨∀ i, X i, C.mPi fun i => (X i).mark⟩

namespace Obj

abbrev prod (X Y : C.Obj) : C.Obj := ⟨X × Y, C.mp X.mark Y.mark⟩



abbrev transport (X : C.Obj) {β : Type 1} [AddCommGroup β] (e : X ≃+ β) : C.Obj :=
  ⟨β, C.mt X.mark e⟩

structure Cut (X : C.Obj) where
  sg : AddSubgroup X
  adm : C.adm X.mark sg

variable {X Y Z : C.Obj}

namespace Cut

theorem sg_injective : Function.Injective (sg : X.Cut → _) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl


instance : Membership X X.Cut := ⟨fun U x => x ∈ U.sg⟩

theorem ext {U V : X.Cut} (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V :=
  sg_injective (SetLike.ext h)

theorem mem_sg {U : X.Cut} {x : X} : x ∈ U.sg ↔ x ∈ U := Iff.rfl


theorem zero_mem (U : X.Cut) : (0:X) ∈ U := U.sg.zero_mem
theorem add_mem (U : X.Cut) {x y : X} (hx : x ∈ U) (hy : y ∈ U) : x + y ∈ U :=
  U.sg.add_mem hx hy
theorem neg_mem (U : X.Cut) {x : X} (hx : x ∈ U) : -x ∈ U := U.sg.neg_mem hx
theorem sub_mem (U : X.Cut) {x y : X} (hx : x ∈ U) (hy : y ∈ U) : x - y ∈ U :=
  U.sg.sub_mem hx hy

instance : PartialOrder X.Cut where
  __ := PartialOrder.lift sg sg_injective
  le U V := ∀ ⦃x : X⦄, x ∈ U → x ∈ V

instance : ValLat X.Cut where
  inf U V := ⟨_, C.adm_inf _ U.adm V.adm⟩
  sup U V := ⟨_, C.adm_sup _ U.adm V.adm⟩
  inf_le_left U V := inf_le_left (a := U.sg) (b := V.sg)
  inf_le_right U V := inf_le_right (a := U.sg) (b := V.sg)
  le_inf _ _ _ h k := show _ ≤ (_ : AddSubgroup X) ⊓ _ from le_inf h k
  le_sup_left U V := le_sup_left (a := U.sg) (b := V.sg)
  le_sup_right U V := le_sup_right (a := U.sg) (b := V.sg)
  sup_le _ _ _ h k := show (_ : AddSubgroup X) ⊔ _ ≤ _ from sup_le h k
  len U := C.wt X.mark U.sg
  len_mono := fun {U V} => C.wt_mono _ U.adm V.adm
  len_val U V := C.wt_val _ U.adm V.adm

instance : BoundedOrder X.Cut where
  bot := ⟨_, C.adm_bot _⟩
  top := ⟨_, C.adm_top _⟩
  bot_le U := bot_le (a := U.sg)
  le_top U := le_top (a := U.sg)

theorem le_def {U V : X.Cut} : U ≤ V ↔ ∀ ⦃x : X⦄, x ∈ U → x ∈ V := Iff.rfl
theorem sg_le_sg {U V : X.Cut} : U.sg ≤ V.sg ↔ U ≤ V := Iff.rfl

theorem mem_of_le {U V : X.Cut} (h : U ≤ V) {x : X} (hx : x ∈ U) : x ∈ V := h hx

theorem mem_inf {U V : X.Cut} {x : X} :
    x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl
theorem mem_sup {U V : X.Cut} {x : X} :
    x ∈ U ⊔ V ↔ ∃ y ∈ U, ∃ z ∈ V, y + z = x := AddSubgroup.mem_sup
theorem mem_bot {x : X} : x ∈ (⊥ : X.Cut) ↔ x = 0 := Iff.rfl
theorem mem_top {x : X} : x ∈ (⊤ : X.Cut) := trivial

theorem len_bot : len (⊥ : X.Cut) = 0 := C.wt_bot _
theorem len_nonneg (U : X.Cut) : 0 ≤ len U := (len_bot (X := X)) ▸ len_mono bot_le

abbrev sub (U : X.Cut) : C.Obj := ⟨U.sg, C.ms _ _ U.adm⟩
abbrev quot (U : X.Cut) : C.Obj := ⟨X ⧸ U.sg, C.mq _ _ U.adm⟩


end Cut

def vol (X : C.Obj) : ℝ := len (⊤ : X.Cut)
theorem len_top (X : C.Obj) : len (⊤ : X.Cut) = X.vol := rfl
theorem vol_nonneg (X : C.Obj) : 0 ≤ X.vol := Cut.len_nonneg _
theorem Cut.len_le_vol (U : X.Cut) : len U ≤ X.vol := len_mono le_top

end Obj


class Strict (C : Stage) : Prop where
  cuts (X : C.Obj) : Conjectures.Bsd.ShaAvTensorV1.AR.Strict X.Cut

instance {C : Stage} [Strict C] (X : C.Obj) : Conjectures.Bsd.ShaAvTensorV1.AR.Strict X.Cut := Strict.cuts X

instance [C.Strict] (X : C.Obj) : MetricSpace X.Cut := rankMetric _


class Full (C : Stage) : Prop extends C.Strict where
  complete (X : C.Obj) : CompleteSpace X.Cut

instance [C.Full] (X : C.Obj) : RankLat X.Cut :=
  letI := Full.complete X
  RankLat.of X.Cut Obj.Cut.len_bot fun _ _ => rfl

theorem total_cut [C.Full] (X : C.Obj) : total X.Cut = X.vol := rfl


end Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage
end
end
end


section




section
noncomputable section

open Conjectures.Bsd.ShaAvTensorV1.AR
namespace Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj

variable {C : Stage} {X Y Z : C.Obj}


def IsCut (X : C.Obj) (P : X → Prop) : Prop := ∃ U : X.Cut, ∀ x, x ∈ U ↔ P x

theorem Cut.isCut (U : X.Cut) : X.IsCut (· ∈ U) := ⟨U, fun _ => .rfl⟩

namespace IsCut

variable {P Q : X → Prop}

theorem congr (h : X.IsCut P) (hp : ∀ x, P x ↔ Q x) : X.IsCut Q :=
  let ⟨U,h⟩ := h; ⟨U,fun x => (h x).trans (hp x)⟩

def cut (h : X.IsCut P) : X.Cut :=
  let s := h.choose.sg
  have he : {x | P x} = (s : Set X) := Set.ext fun x => (h.choose_spec x).symm
  ⟨s.copy _ he, (s.copy_eq _ he).symm ▸ h.choose.adm⟩

theorem mem_cut (h : X.IsCut P) {x : X} : x ∈ h.cut ↔ P x := Iff.rfl

theorem and (h : X.IsCut P) (k : X.IsCut Q) : X.IsCut (fun x => P x ∧ Q x) :=
  ⟨h.cut ⊓ k.cut, fun _ => .rfl⟩

theorem trivial : X.IsCut (fun _ => True) := ⟨⊤, fun _ => .rfl⟩

theorem zero : X.IsCut (fun x => x = 0) := ⟨⊥, fun _ => .rfl⟩

theorem all {ι : Type*} [Finite ι] {P : ι → X → Prop} (h : ∀ i, X.IsCut (P i)) :
    X.IsCut (fun x => ∀ i, P i x) := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, X.IsCut (fun x => ∀ i ∈ s, P i x) by simpa using this .univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using trivial (X := X)
  | insert i _ hi ih => simpa using (h i).and ih

theorem adm {U : AddSubgroup X} (h : X.IsCut (· ∈ U)) : C.adm X.mark U := by
  have e : U = h.cut.sg := SetLike.ext fun _ => Iff.rfl
  exact e.symm ▸ h.cut.adm

theorem ex {P : X → Y → Prop} (h : ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Y)).IsCut fun x => P x.1 x.2) :
    X.IsCut (fun x => ∃ y, P x y) := by
  refine ⟨⟨_, C.adm_map (C.wfst _ _) h.cut.adm⟩, fun x => ?_⟩
  refine AddSubgroup.mem_map.trans ?_
  constructor
  · rintro ⟨⟨x',y⟩,hxy,rfl⟩
    exact ⟨y,hxy⟩
  · rintro ⟨y,hxy⟩
    exact ⟨(x,y),hxy,rfl⟩


theorem wire {f : Y →+ X} (h : X.IsCut P) (hf : f ∈ C.wire Y.mark X.mark) :
    Y.IsCut (fun y => P (f y)) := ⟨⟨_, C.adm_comap hf h.cut.adm⟩, fun _ => .rfl⟩

end IsCut

def IsHom (X Y : C.Obj) (f : X → Y) : Prop := ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Y)).IsCut fun p => f p.1 = p.2

structure Hom (X Y : C.Obj) where
  toFun : X → Y
  ok : IsHom X Y toFun



namespace IsHom

variable {f f' : X → Y}

theorem graph (hf : IsHom X Y f) : ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Y)).IsCut (fun p => f p.1 = p.2) := hf

theorem wire {f : X →+ Y} (hf : f ∈ C.wire X.mark Y.mark) : IsHom X Y f :=
  (IsCut.zero.wire ((C.wire _ _).sub_mem (C.wcomp hf (C.wfst _ Y.mark)) (C.wsnd _ _))).congr
    fun _ => sub_eq_zero

theorem prod {g : X → Z} (hf : IsHom X Y f) (hg : IsHom X Z g) :
    IsHom X ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod Y Z)) (fun x => (f x, g x)) :=
  ((hf.graph.wire (C.wpair (C.wfst _ _) (C.wcomp (C.wfst _ _) (C.wsnd _ _)))).and
    (hg.graph.wire (C.wpair (C.wfst _ _) (C.wcomp (C.wsnd _ _) (C.wsnd _ _))))).congr
      fun _ => by symm; exact Prod.ext_iff


theorem comp {g : Y → Z} (hg : IsHom Y Z g) (hf : IsHom X Y f) :
    IsHom X Z (fun x => g (f x)) := by
  have p : ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Z)).IsCut (fun p => ∃ y, f p.1 = y ∧ g y = p.2) :=
    IsCut.ex
      (without_expected_type (hf.graph.wire (Y := (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Z)) Y)) (C.wpair (C.wcomp (C.wfst _ _) (C.wfst _ _)) (C.wsnd _ _))).and
       (hg.graph.wire (C.wpair (C.wsnd _ _) (C.wcomp (C.wsnd _ _) (C.wfst _ _)))))
  exact p.congr fun _ => by simp

theorem id (X : C.Obj) : IsHom X X (fun x => x) := wire (C.wid _)
theorem fst (X Y : C.Obj) : IsHom ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Y)) X Prod.fst := without_expected_type wire (X := (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Y)) (Y := X) (C.wfst _ _)
theorem snd (X Y : C.Obj) : IsHom ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Y)) Y Prod.snd := without_expected_type wire (X := (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Y)) (Y := Y) (C.wsnd _ _)

theorem zero : IsHom X Y (fun _ => 0) := wire (C.wire _ _).zero_mem
theorem add (hf : IsHom X Y f) (hf' : IsHom X Y f') :
    IsHom X Y (fun x => f x + f' x) :=
  (wire ((C.wire _ _).add_mem (C.wfst _ _) (C.wsnd _ _))).comp (hf.prod hf')
theorem neg (hf : IsHom X Y f) : IsHom X Y (fun x => -f x) :=
  (wire ((C.wire _ _).neg_mem (C.wid _))).comp hf

theorem sub (hf : IsHom X Y f) (hf' : IsHom X Y f') :
    IsHom X Y (fun x => f x - f' x) := by
  simpa only [sub_eq_add_neg] using hf.add hf'.neg

end IsHom

theorem IsCut.comp {P : Y → Prop} {f : X → Y} (h : Y.IsCut P) (hf : IsHom X Y f) :
    X.IsCut (fun x => P (f x)) := by
  have p : X.IsCut (fun x => ∃ y, f x = y ∧ P y) :=
    IsCut.ex (hf.graph.and (without_expected_type h.wire (Y := (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Y)) (f := AddMonoidHom.snd X Y) (C.wsnd _ _)))
  exact p.congr fun _ => by simp

theorem IsHom.eq {f g : X → Y} (hf : IsHom X Y f) (hg : IsHom X Y g) :
    X.IsCut (fun x => f x = g x) :=
  hf.graph.comp ((IsHom.id _).prod hg)

theorem IsCut.image {P : X → Prop} {f : X → Y} (h : X.IsCut P) (hf : IsHom X Y f) :
    Y.IsCut (fun y => ∃ x, P x ∧ f x = y) :=
  IsCut.ex ((h.comp (IsHom.snd Y X)).and ((hf.comp (IsHom.snd _ _)).eq (IsHom.fst _ _)))

namespace Hom

instance : FunLike ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) X Y := ⟨toFun, by rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl⟩

theorem ext {f g : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

theorem isHom (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) : IsHom X Y f := f.ok


def graph (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) : ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Y)).Cut := f.isHom.graph.cut

theorem mem_graph {f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)} {p : ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Y))} :
    p ∈ f.graph ↔ f p.1 = p.2 := .rfl

theorem graph_mem (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (x : X) : (x, f x) ∈ f.graph := rfl

instance : AddMonoidHomClass ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) X Y where
  map_zero f := mem_graph.mp f.graph.zero_mem
  map_add f x y := mem_graph.mp (f.graph.add_mem (f.graph_mem x) (f.graph_mem y))

def toAdd (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) : X →+ Y := f
theorem toAdd_apply (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (x : X) : f.toAdd x = f x := rfl

instance : Zero ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) := ⟨⟨_, IsHom.zero⟩⟩
instance : Add ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) := ⟨fun f g => ⟨_, f.ok.add g.ok⟩⟩
instance : Neg ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) := ⟨fun f => ⟨_, f.ok.neg⟩⟩
instance : Sub ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) := ⟨fun f g => ⟨_, f.ok.sub g.ok⟩⟩

theorem zero_apply (x : X) : (0 : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) x = 0 := rfl
theorem add_apply (f g : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (x : X) : (f + g) x = f x + g x := rfl
theorem neg_apply (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (x : X) : (-f) x = -(f x) := rfl
theorem sub_apply (f g : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (x : X) : (f - g) x = f x - g x := rfl

instance : AddCommGroup ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) :=
  { add_assoc := fun f g h => ext fun x => add_assoc (f x) (g x) (h x), zero_add := fun f => ext fun x => zero_add (f x), add_zero := fun f => ext fun x => add_zero (f x), add_comm := fun f g => ext fun x => add_comm (f x) (g x), neg_add_cancel := fun f => ext fun x => neg_add_cancel (f x), sub_eq_add_neg := fun f g => ext fun x => sub_eq_add_neg (f x) (g x), nsmul := nsmulRec, zsmul := zsmulRec }

theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (⟨⟨fun g : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y) => g x, rfl⟩, fun _ _ => rfl⟩ : ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) →+ Y) f s

def comp (g : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom Y Z)) (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Z) := ⟨_, g.ok.comp f.ok⟩

theorem comp_apply (g : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom Y Z)) (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (x : X) :
    g.comp f x = g (f x) := rfl


def map (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (U : X.Cut) : Y.Cut :=
  ⟨U.sg.map f.toAdd, (U.isCut.image f.isHom).adm⟩

theorem mem_map {f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)} {U : X.Cut} {y : Y} :
    y ∈ f.map U ↔ ∃ x ∈ U, f x = y := AddSubgroup.mem_map

theorem map_mem (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) {U : X.Cut} {x : X} (h : x ∈ U) :
    f x ∈ f.map U := mem_map.mpr ⟨x,h,rfl⟩

def comap (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (V : Y.Cut) : X.Cut :=
  ⟨V.sg.comap f.toAdd, (V.isCut.comp f.isHom).adm⟩

theorem mem_comap {f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)} {V : Y.Cut} {x : X} :
    x ∈ f.comap V ↔ f x ∈ V := .rfl

def ker (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) : X.Cut := f.comap ⊥
def range (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) : Y.Cut := f.map ⊤

theorem mem_ker {f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)} {x : X} : x ∈ f.ker ↔ f x = 0 := .rfl

theorem mem_range {f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)} {y : Y} :
    y ∈ f.range ↔ ∃ x, f x = y := by rw [range, mem_map]; simp [Cut.mem_top]

theorem range_mem (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (x : X) : f x ∈ f.range := mem_range.mpr ⟨_,rfl⟩

theorem map_top (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) : f.map ⊤ = f.range := rfl
theorem comap_bot (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) : f.comap ⊥ = f.ker := rfl

theorem map_le {f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)} {U : X.Cut} {V : Y.Cut} :
    f.map U ≤ V ↔ ∀ ⦃x : X⦄, x ∈ U → f x ∈ V := by
  constructor
  · exact fun h _ hx => h (f.map_mem hx)
  · intro h y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact h hx

theorem gc (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) : GaloisConnection f.map f.comap := fun _ _ => map_le

theorem map_mono (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) : Monotone f.map := f.gc.monotone_l
theorem comap_mono (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) : Monotone f.comap := f.gc.monotone_u

end Hom


def id (X : C.Obj) : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X X) := ⟨_, IsHom.id X⟩
theorem id_apply (x : X) : X.id x = x := rfl

def fst (X Y : C.Obj) : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Y)) X) := ⟨_, IsHom.fst X Y⟩
def snd (X Y : C.Obj) : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Y)) Y) := ⟨_, IsHom.snd X Y⟩
def Hom.prod (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (g : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Z)) : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod Y Z)) := ⟨_, f.ok.prod g.ok⟩

def inl (X Y : C.Obj) : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Y)) := X.id.prod 0
def inr (X Y : C.Obj) : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom Y (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Y)) := Hom.prod 0 Y.id

theorem fst_apply (p : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Y)) : fst X Y p = p.1 := rfl
theorem snd_apply (p : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Y)) : snd X Y p = p.2 := rfl
theorem Hom.prod_apply (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (g : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Z)) (x : X) :
    f.prod g x = (f x, g x) := rfl
theorem inl_apply (x : X) : inl X Y x = (x,0) := rfl
theorem inr_apply (y : Y) : inr X Y y = (0,y) := rfl

def Hom.prodMap {Z' : C.Obj} (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (g : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom Z Z')) :
    (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Z) (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod Y Z')) :=
  (f.comp (fst ..)).prod (g.comp (snd ..))

theorem Hom.prodMap_apply {Z' : C.Obj} (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (g : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom Z Z')) (p : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Z)) :
    f.prodMap g p = (f p.1, g p.2) := rfl

def Cut.prod (U : X.Cut) (V : Y.Cut) : ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Y)).Cut :=
  (X.fst Y).comap U ⊓ (X.snd Y).comap V

theorem Cut.mem_prod {U : X.Cut} {V : Y.Cut} {p : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Y)} :
    p ∈ U.prod V ↔ p.1 ∈ U ∧ p.2 ∈ V := .rfl

namespace Hom


def graphOn (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (U : X.Cut) : ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Y)).Cut :=
  (X.fst Y).comap U ⊓ f.graph

theorem mem_graphOn {f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)} {U : X.Cut} {p : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Y)} :
    p ∈ f.graphOn U ↔ p.1 ∈ U ∧ f p.1 = p.2 := .rfl

theorem fst_map_graphOn (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (U : X.Cut) :
    (X.fst Y).map (f.graphOn U) = U := by
  apply le_antisymm
  · exact map_le.mpr fun _ h => (mem_graphOn.mp h).1
  · intro x hx
    exact mem_map.mpr ⟨(x, f x), mem_graphOn.mpr ⟨hx,rfl⟩, rfl⟩

theorem snd_map_graphOn (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (U : X.Cut) :
    (X.snd Y).map (f.graphOn U) = f.map U := by
  apply le_antisymm
  · rw [map_le]
    intro p hp
    exact mem_map.mpr ⟨_, (mem_graphOn.mp hp).1, (mem_graphOn.mp hp).2⟩
  · exact map_le.mpr fun x hx =>
      mem_map.mpr ⟨(x, f x), mem_graphOn.mpr ⟨hx,rfl⟩, rfl⟩

private theorem rank_wire (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (h : f.toAdd ∈ C.wire X.mark Y.mark) (U : X.Cut) :
    len (f.map U) + len (U ⊓ f.ker) = len U := C.wt_map h U.adm

theorem len_graphOn (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (U : X.Cut) :
    len (f.graphOn U) = len U := by
  have e : f.graphOn U ⊓ (X.fst Y).ker = ⊥ := by
    apply le_bot_iff.mp
    rintro ⟨x,y⟩ h
    rw [Cut.mem_inf, mem_graphOn, mem_ker, fst_apply] at h
    rcases h with ⟨⟨_, hy⟩, hx⟩
    exact Cut.mem_bot.mpr (Prod.ext hx (hy.symm.trans (by rw [hx]; exact map_zero f)))
  rw [← rank_wire (X.fst Y) (C.wfst ..), e, Cut.len_bot, add_zero, fst_map_graphOn]


theorem rank (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (U : X.Cut) :
    len (f.map U) + len (U ⊓ f.ker) = len U := by
  have e : f.graphOn U ⊓ (X.snd Y).ker = f.graphOn (U ⊓ f.ker) := by
    apply Cut.ext; intro p
    simp only [Cut.mem_inf, mem_graphOn, mem_ker, snd_apply]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,b.trans c⟩,b⟩,
      fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b⟩,b.symm.trans c⟩⟩
  simpa only [e, len_graphOn, snd_map_graphOn] using
    rank_wire (X.snd Y) (C.wsnd ..) (f.graphOn U)

theorem len_map (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (U : X.Cut) :
    len (f.map U) = gap U f.ker := (eq_sub_iff_add_eq.mpr (f.rank U))

end Hom

end Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj
end
end
end


section




section
noncomputable section

open Conjectures.Bsd.ShaAvTensorV1.AR
namespace Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj

variable {C : Stage} {X Y Z : C.Obj}

namespace Hom

variable {f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)} {U : X.Cut} {V : Y.Cut}

theorem comp_id (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) : f.comp X.id = f := rfl
theorem id_comp (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) : Y.id.comp f = f := rfl
theorem assoc {W : C.Obj} (h : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom Z W)) (g : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom Y Z)) (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

theorem id_map (U : X.Cut) : X.id.map U = U := by apply Cut.ext; intro x; simp [mem_map, id_apply]
theorem id_comap (U : X.Cut) : X.id.comap U = U := rfl

theorem comp_comap (g : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom Y Z)) (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (V : Z.Cut) :
    (g.comp f).comap V = f.comap (g.comap V) := rfl

theorem comp_map (g : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom Y Z)) (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (U : X.Cut) :
    (g.comp f).map U = g.map (f.map U) := by
  apply eq_of_forall_ge_iff; intro V; rw [gc, comp_comap, gc, gc]

theorem map_bot (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) : f.map ⊥ = ⊥ := f.gc.l_bot
theorem comap_top (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) : f.comap ⊤ = ⊤ := f.gc.u_top


theorem map_sup (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (U W : X.Cut) : f.map (U ⊔ W) = f.map U ⊔ f.map W :=
  f.gc.l_sup
theorem comap_inf (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (V W : Y.Cut) :
    f.comap (V ⊓ W) = f.comap V ⊓ f.comap W := rfl

theorem map_inf_comap (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (U : X.Cut) (V : Y.Cut) :
    f.map (U ⊓ f.comap V) = f.map U ⊓ V := by
  apply Cut.ext; intro y
  simp only [mem_map, Cut.mem_inf, mem_comap]
  exact ⟨by rintro ⟨x,⟨a,b⟩,rfl⟩; exact ⟨⟨_,a,rfl⟩,b⟩,
    by rintro ⟨⟨x,a,rfl⟩,b⟩; exact ⟨x,⟨a,b⟩,rfl⟩⟩

theorem map_comap (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (V : Y.Cut) :
    f.map (f.comap V) = f.range ⊓ V := by rw [range]; simpa [top_inf_eq] using f.map_inf_comap ⊤ V

theorem comap_sup_map (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (V : Y.Cut) (U : X.Cut) :
    f.comap (V ⊔ f.map U) = f.comap V ⊔ U := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y,hy,_,⟨z,hz,rfl⟩,e⟩ := Cut.mem_sup.mp (mem_comap.mp hx)
    refine Cut.mem_sup.mpr ⟨x-z,?_,z,hz,sub_add_cancel _ _⟩
    rwa [mem_comap, map_sub, ← e, toAdd_apply, add_sub_cancel_right]
  · exact sup_le (f.comap_mono le_sup_left) ((f.gc _ _).mp le_sup_right)

theorem comap_map (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (U : X.Cut) :
    f.comap (f.map U) = f.ker ⊔ U := by rw [ker]; simpa [Cut.mem_bot] using f.comap_sup_map ⊥ U

theorem gap_map (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (U : X.Cut) (V : Y.Cut) :
    gap (f.map U) V = gap U (f.comap V) := by
  have h : f.ker ≤ f.comap V := f.comap_mono bot_le
  rw [gap, ← map_inf_comap, len_map, len_map, gap, gap, inf_assoc, inf_eq_right.mpr h,
      sub_sub_sub_cancel_right]
  rfl

theorem ker_eq_bot : f.ker = ⊥ ↔ Function.Injective f := by
  constructor
  · intro e x y hxy
    rw [← sub_eq_zero, ← Cut.mem_bot, ← e, mem_ker, map_sub, hxy, sub_self]
  · intro hf
    apply le_bot_iff.mp
    intro x hx
    exact Cut.mem_bot.mpr (hf ((mem_ker.mp hx).trans (map_zero f).symm))

theorem range_eq_top : f.range = ⊤ ↔ Function.Surjective f := by
  rw [← top_le_iff, Cut.le_def]
  simp [mem_range, Cut.mem_top, Function.Surjective]

theorem len_map_of_injective (h : Function.Injective f) (U : X.Cut) :
    len (f.map U) = len U := by simp [len_map, ker_eq_bot.mpr h, gap, Cut.len_bot]

theorem comap_map_of_injective (h : Function.Injective f) (U : X.Cut) :
    f.comap (f.map U) = U := by rw [comap_map, ker_eq_bot.mpr h, bot_sup_eq]


theorem map_comap_of_surjective (h : Function.Surjective f) (V : Y.Cut) :
    f.map (f.comap V) = V := by rw [map_comap, range_eq_top.mpr h, top_inf_eq]

theorem vol_eq (h : Function.Bijective f) : X.vol = Y.vol := by
  have := (len_map_of_injective h.1 ⊤).symm
  rwa [show f.map ⊤ = f.range from rfl, range_eq_top.mpr h.2] at this

end Hom

theorem IsHom.of_comp_injective {f : X → Y} (g : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom Y Z))
    (h : Function.Injective g) (hf : IsHom X Z (fun x => g (f x))) : IsHom X Y f :=
  ((hf.comp (fst ..)).eq (g.isHom.comp (snd ..))).congr fun _ => h.eq_iff

theorem IsHom.of_comp_surjective {g : Y → Z} (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y))
    (h : Function.Surjective f) (hg : IsHom X Z (fun x => g (f x))) : IsHom Y Z g := by
  have p : ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod Y Z)).IsCut (fun y => ∃ x, f x = y.1 ∧ g (f x) = y.2) :=
    IsCut.ex
      (((f.isHom.comp (snd ..)).eq ((fst ..).comp (fst ..))).and
        ((hg.comp (snd ..)).eq ((snd ..).comp (fst ..))))
  exact p.congr fun ⟨y,z⟩ => by
    obtain ⟨x,rfl⟩ := h y
    exact ⟨fun ⟨_,e₁,e₂⟩ => (congrArg g e₁).symm.trans e₂, fun h => ⟨x,rfl,h⟩⟩

structure Iso (X Y : C.Obj) extends hom : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y) where
  bijective : Function.Bijective hom



namespace Iso

instance : FunLike ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso X Y)) X Y := ⟨fun e => e.hom, by
  rintro ⟨_,_⟩ ⟨_,_⟩ h
  cases DFunLike.coe_injective (F := (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) h
  rfl⟩
instance : AddMonoidHomClass ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso X Y)) X Y where
  map_zero e := map_zero e.hom
  map_add e := map_add e.hom

theorem ext {e f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso X Y)} (h : ∀ x, e x = f x) : e = f := DFunLike.ext _ _ h

theorem hom_apply (e : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso X Y)) (x : X) : e.hom x = e x := rfl

def toEquiv (e : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso X Y)) : X ≃+ Y :=
  AddEquiv.ofBijective e.hom.toAdd e.bijective

def refl (X : C.Obj) : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso X X) := ⟨X.id, Function.bijective_id⟩
def trans (e : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso X Y)) (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso Y Z)) : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso X Z) :=
  ⟨f.hom.comp e.hom, f.bijective.comp e.bijective⟩


theorem injective (e : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso X Y)) : Function.Injective e := e.bijective.1
theorem surjective (e : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso X Y)) : Function.Surjective e := e.bijective.2

def symm (e : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso X Y)) : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso Y X) :=
  ⟨⟨e.toEquiv.symm, IsHom.of_comp_injective e.hom e.injective (by
    show IsHom Y Y (fun y => e.toEquiv (e.toEquiv.symm y))
    simpa using IsHom.id Y)⟩,
   e.toEquiv.symm.bijective⟩

theorem refl_apply (x : X) : refl X x = x := rfl
theorem trans_apply (e : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso X Y)) (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso Y Z)) (x : X) :
    e.trans f x = f (e x) := rfl
theorem symm_apply_apply (e : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso X Y)) (x : X) :
    e.symm (e x) = x := e.toEquiv.symm_apply_apply _
theorem apply_symm_apply (e : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso X Y)) (y : Y) :
    e (e.symm y) = y := e.toEquiv.apply_symm_apply _

theorem vol_eq (e : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso X Y)) : X.vol = Y.vol := Hom.vol_eq e.bijective

end Iso

def transportIso (X : C.Obj) {β : Type 1} [AddCommGroup β] (e : X ≃+ β) :
    (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso X (X.transport e)) :=
  ⟨⟨_, IsHom.wire (C.wtrans _ e)⟩, e.bijective⟩


section prod

theorem inl_injective : Function.Injective (inl X Y) :=
  fun _ _ h => congrArg Prod.fst h
theorem inr_injective : Function.Injective (inr X Y) :=
  fun _ _ h => congrArg Prod.snd h

variable (U : X.Cut) (V : Y.Cut)

theorem fst_map_prod : (fst X Y).map (U.prod V) = U := by
  apply le_antisymm (Hom.map_le.mpr fun _ h => (Cut.mem_prod.mp h).1)
  intro x hx
  exact Hom.mem_map.mpr ⟨(x,0), ⟨hx,V.zero_mem⟩, rfl⟩

theorem snd_map_prod : (snd X Y).map (U.prod V) = V := by
  apply le_antisymm (Hom.map_le.mpr fun _ h => (Cut.mem_prod.mp h).2)
  intro x hx
  exact Hom.mem_map.mpr ⟨(0,x), ⟨U.zero_mem,hx⟩, rfl⟩

theorem Cut.len_prod : len (U.prod V) = len U + len V := by
  have e : U.prod V ⊓ (fst X Y).ker = (inr X Y).map V := by
    apply Cut.ext; rintro ⟨x,y⟩
    rw [Cut.mem_inf, Cut.mem_prod, Hom.mem_ker, Hom.mem_map]
    change (x ∈ U ∧ y ∈ V) ∧ x = 0 ↔ ∃ z ∈ V, (0,z) = (x,y)
    constructor
    · rintro ⟨⟨_,h⟩,rfl⟩; exact ⟨_,h,rfl⟩
    · rintro ⟨_,h,e⟩; cases e; exact ⟨⟨U.zero_mem,h⟩,rfl⟩
  rw [← (fst X Y).rank, fst_map_prod, e, Hom.len_map_of_injective inr_injective]

theorem Cut.prod_top_top : (⊤ : X.Cut).prod (⊤ : Y.Cut) = ⊤ := by
  apply Cut.ext; intro p; exact ⟨fun _ => Cut.mem_top, fun _ => ⟨Cut.mem_top, Cut.mem_top⟩⟩
theorem vol_prod (X Y : C.Obj) : ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Y)).vol = X.vol + Y.vol := by
  simpa [Cut.prod_top_top, vol] using Cut.len_prod (⊤ : X.Cut) (⊤ : Y.Cut)

end prod
end Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj

namespace Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage


class Bounded (C : Stage) : Prop where
  skeleton : ∃ (ι : Type 1) (Y : ι → C.Obj), ∀ X, ∃ i, Nonempty ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso X (Y i)))

end Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage
end
end
end


section




section
noncomputable section

open Conjectures.Bsd.ShaAvTensorV1.AR
namespace Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj

variable {C : Stage} {X Y Z : C.Obj}

namespace Cut
variable (U : X.Cut)

def incl : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom U.sub X) := ⟨_, IsHom.wire (C.wincl _ _ U.adm)⟩

theorem incl_apply (x : U.sub) : U.incl x = x.1 := rfl

theorem incl_mk (x : X) (hx : x ∈ U) : U.incl ⟨x,hx⟩ = x := rfl

theorem incl_mem (x : U.sub) : U.incl x ∈ U := x.2

theorem incl_injective : Function.Injective U.incl := Subtype.val_injective

theorem range_incl : U.incl.range = U := by
  apply Cut.ext; intro x
  rw [Hom.mem_range]
  exact ⟨by rintro ⟨y,rfl⟩; exact y.2, fun h => ⟨⟨x,h⟩,rfl⟩⟩

theorem ker_incl : U.incl.ker = ⊥ := Hom.ker_eq_bot.mpr U.incl_injective

theorem len_incl_map (V : U.sub.Cut) : len (U.incl.map V) = len V :=
  Hom.len_map_of_injective U.incl_injective V

theorem vol_sub : U.sub.vol = len U := by
  have := (U.len_incl_map ⊤).symm
  rwa [show U.incl.map ⊤ = U.incl.range from rfl, range_incl] at this

def proj : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X U.quot) := ⟨_, IsHom.wire (C.wproj _ _ U.adm)⟩

theorem proj_surjective : Function.Surjective U.proj :=
  QuotientAddGroup.mk'_surjective _

theorem proj_eq_zero (x : X) : U.proj x = 0 ↔ x ∈ U :=
  QuotientAddGroup.eq_zero_iff _


theorem proj_eq_proj (x y : X) : U.proj x = U.proj y ↔ x-y ∈ U := by
  rw [← sub_eq_zero, ← map_sub, proj_eq_zero]

theorem ker_proj : U.proj.ker = U := ext fun _ => U.proj_eq_zero _

theorem range_proj : U.proj.range = ⊤ :=
  Hom.range_eq_top.mpr U.proj_surjective

theorem len_proj_map (V : X.Cut) : len (U.proj.map V) = gap V U := by
  rw [Hom.len_map, ker_proj]

theorem vol_quot : U.quot.vol = X.vol - len U := by
  have := U.len_proj_map ⊤
  rw [show U.proj.map ⊤ = U.proj.range from rfl, range_proj, gap, top_inf_eq] at this
  exact this

end Cut

namespace Hom

def restrict (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (V : Y.Cut) (h : f.range ≤ V) : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X V.sub) :=
  ⟨fun x => ⟨f x, h (f.range_mem x)⟩, IsHom.of_comp_injective V.incl V.incl_injective f.ok⟩

theorem incl_restrict (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (V : Y.Cut) (h : f.range ≤ V) (x : X) :
    V.incl (f.restrict V h x) = f x := rfl

def descend (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (U : X.Cut) (h : U ≤ f.ker) : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom U.quot Y) :=
  ⟨QuotientAddGroup.lift U.sg f.toAdd h,
    IsHom.of_comp_surjective U.proj U.proj_surjective f.ok⟩

theorem descend_proj (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (U : X.Cut) (h : U ≤ f.ker) (x : X) :
    f.descend U h (U.proj x) = f x := rfl

variable (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (U : X.Cut) (V : Y.Cut)

def subMap (h : f.map U ≤ V) : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom U.sub V.sub) :=
  (f.comp U.incl).restrict V (by rwa [range, comp_map, map_top, Cut.range_incl])

theorem incl_subMap (h : f.map U ≤ V) (x : U.sub) :
    V.incl (f.subMap U V h x) = f (U.incl x) := rfl

def quotMap (h : f.map U ≤ V) : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom U.quot V.quot) :=
  (V.proj.comp f).descend U (fun _ hx => mem_ker.mpr ((V.proj_eq_zero _).mpr (h (f.map_mem hx))))

theorem quotMap_proj (h : f.map U ≤ V) (x : X) :
    f.quotMap U V h (U.proj x) = V.proj (f x) := rfl

end Hom

namespace Cut

variable (D N : X.Cut)



abbrev interval : C.Obj := (D.proj.map N).sub

theorem vol_interval : (D.interval N).vol = gap N D := by
  rw [interval, vol_sub, len_proj_map]

def cls : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom N.sub (D.interval N)) := D.proj.subMap N _ le_rfl

theorem incl_cls (x : N.sub) :
    (D.proj.map N).incl (D.cls N x) = D.proj (N.incl x) := rfl


theorem cls_surjective : Function.Surjective (D.cls N) := by
  intro y
  obtain ⟨x,hx,e⟩ := Hom.mem_map.mp ((D.proj.map N).incl_mem y)
  exact ⟨⟨x,hx⟩, (D.proj.map N).incl_injective e⟩

theorem cls_eq_zero (x : N.sub) : D.cls N x = 0 ↔ N.incl x ∈ D := by
  rw [← (D.proj.map N).incl_injective.eq_iff, map_zero, incl_cls, proj_eq_zero]

end Cut

namespace Hom

variable (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (D N : X.Cut) (E M : Y.Cut)

def intervalMap (hd : f.map D ≤ E) (hn : f.map N ≤ M) :
    Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom (D.interval N) (E.interval M) :=
  (f.quotMap D E hd).subMap _ _ (by
    rw [map_le]
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    rw [quotMap_proj]
    exact E.proj.map_mem (hn (f.map_mem hx)))

theorem intervalMap_cls (hd : f.map D ≤ E) (hn : f.map N ≤ M) (x : N.sub) :
    f.intervalMap D N E M hd hn (D.cls N x) = E.cls M (f.subMap N M hn x) := rfl

end Hom
end Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj
end
end
end


section




section
noncomputable section

open Conjectures.Bsd.ShaAvTensorV1.AR
namespace Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj

variable {C : Stage} {X Y Z : C.Obj}
variable {ι : Type} [Finite ι] {A : ι → C.Obj}

def eval (A : ι → C.Obj) (i : ι) : Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom (C.pi A) (A i) :=
  ⟨_, IsHom.wire (C.weval _ i)⟩

theorem eval_apply (i : ι) (x : C.pi A) : eval A i x = x i := rfl

theorem IsHom.pi {f : X → C.pi A} (h : ∀ i, IsHom X (A i) (fun x => f x i)) :
    IsHom X (C.pi A) f := by
  have q : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X (C.pi A)).IsCut (fun p => ∀ i, f p.1 i = p.2 i) :=
    IsCut.all fun i => ((h i).comp (fst ..)).eq ((eval A i).isHom.comp (snd ..))
  exact q.congr fun _ => funext_iff.symm

def Hom.pi (f : ∀ i, Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X (A i)) : Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X (C.pi A) :=
  ⟨fun x i => f i x, IsHom.pi (fun i => (f i).isHom)⟩

theorem Hom.pi_apply (f : ∀ i, Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X (A i)) (x : X) (i : ι) :
    Hom.pi f x i = f i x := rfl

def Hom.piMap {B : ι → C.Obj} (f : ∀ i, Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom (A i) (B i)) :
    Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom (C.pi A) (C.pi B) :=
  Hom.pi fun i => (f i).comp (eval A i)


theorem Hom.piMap_apply {B : ι → C.Obj} (f : ∀ i, Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom (A i) (B i))
    (x : C.pi A) (i : ι) : Hom.piMap f x i = f i (x i) := rfl

section
variable [DecidableEq ι]

def single (A : ι → C.Obj) (i : ι) : Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom (A i) (C.pi A) :=
  ⟨Pi.single (M := fun i => A i) i, IsHom.pi (by
    intro j
    by_cases h : j = i
    · subst j; simpa using IsHom.id (A i)
    · simpa [Pi.single_eq_of_ne h] using IsHom.zero (X := A i) (Y := A j))⟩

theorem single_apply_same (i : ι) (x : A i) :
    single A i x i = x := Pi.single_eq_same (M := fun i => A i) i x

theorem single_apply_of_ne {i j : ι} (h : j ≠ i) (x : A i) :
    single A i x j = 0 := Pi.single_eq_of_ne (M := fun i => A i) h x

end

namespace Cut

def pi (U : ∀ i, (A i).Cut) : (C.pi A).Cut :=
  (IsCut.all fun i => (U i).isCut.comp (eval A i).isHom).cut

theorem mem_pi {U : ∀ i, (A i).Cut} {x : C.pi A} :
    x ∈ pi U ↔ ∀ i, x i ∈ U i := .rfl

theorem pi_top : pi (fun i => (⊤ : (A i).Cut)) = ⊤ := by
  apply Cut.ext; intro x; exact ⟨fun _ => Cut.mem_top, fun _ _ => Cut.mem_top⟩
theorem pi_bot : pi (fun i => (⊥ : (A i).Cut)) = ⊥ := by
  apply Cut.ext; intro x; rw [mem_pi, Cut.mem_bot]
  exact ⟨fun h => funext fun i => Cut.mem_bot.mp (h i), fun h i => Cut.mem_bot.mpr (congrFun h i)⟩


theorem eval_map_pi (U : ∀ i, (A i).Cut) (i : ι) :
    (eval A i).map (pi U) = U i := by
  classical
  apply le_antisymm (Hom.map_le.mpr fun _ h => mem_pi.mp h i)
  intro x hx
  refine Hom.mem_map.mpr ⟨single A i x, mem_pi.mpr ?_, single_apply_same i x⟩
  intro j
  rcases eq_or_ne j i with rfl | h
  · rwa [single_apply_same]
  · rw [single_apply_of_ne h]; exact (U j).zero_mem

end Cut


end Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj

namespace Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj

variable {C : Stage} {ι : Type} [Fintype ι] {A : ι → C.Obj}

theorem Cut.len_pi (U : ∀ i, (A i).Cut) :
    len (pi U) = ∑ i, len (U i) := by
  classical
  suffices ∀ s : Finset ι, len (pi fun i => if i ∈ s then U i else ⊥) = ∑ i ∈ s, len (U i) by
    simpa using this .univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [pi_bot, Cut.len_bot]
  | insert i s hi ih =>
    rw [← (eval A i).rank, eval_map_pi, ite_eq_left (Finset.mem_insert_self ..),
        Finset.sum_insert hi, ← ih]
    congr 2
    apply Cut.ext; intro x
    simp only [mem_inf, mem_pi, Hom.mem_ker, eval_apply]
    constructor
    · rintro ⟨h,e⟩ j
      rcases eq_or_ne j i with rfl | hj
      · exact e.symm ▸ Cut.zero_mem (if j ∈ s then U j else ⊥)
      · simpa [hj] using h j

    · intro h
      have e : x i = 0 := Cut.mem_bot.mp (by
        have hi' := h i; simp only [hi, ite_false] at hi'; exact hi')
      refine ⟨fun j => ?_, e⟩
      rcases eq_or_ne j i with rfl | hj
      · change x j ∈ if j ∈ insert j s then U j else ⊥
        rw [e, if_pos (Finset.mem_insert_self ..)]; exact Cut.zero_mem _
      · simpa [hj] using h j

theorem vol_pi (A : ι → C.Obj) : (C.pi A).vol = ∑ i, (A i).vol := by
  simpa [vol, Cut.pi_top] using Cut.len_pi (fun i => (⊤ : (A i).Cut))

theorem sum_single [DecidableEq ι] (x : C.pi A) :
    ∑ i, single A i (x i) = x := by
  funext i
  change eval A i (∑ j, single A j (x j)) = x i
  rw [map_sum, Finset.sum_eq_single i]
  · exact single_apply_same i (x i)
  · intro j _ h; exact single_apply_of_ne (Ne.symm h) (x j)
  · simp

end Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj
end
end
end


section
























































end
