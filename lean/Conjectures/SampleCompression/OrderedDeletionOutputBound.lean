import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

section
namespace OrderedTrace
open Finset Real
noncomputable section
variable {A B V : Type*} [DecidableEq B] {s : Finset A} {f : A → B}

def cell (s : Finset A) (f : A → B) (a : A) := s.filter (fun z => f z = f a)

@[simp] lemma mem_cell {x a : A} : x ∈ cell s f a ↔ x ∈ s ∧ f x = f a := mem_filter

lemma cell_pos {a : A} (ha : a ∈ s) (f : A → B) : 0 < (cell s f a).card :=
  card_pos.mpr ⟨a,mem_cell.mpr ⟨ha,rfl⟩⟩

lemma cell_same {a b : A} (eq : f a = f b) : cell s f a = cell s f b := by
  simp only [cell,eq]

private lemma disjoint_mass (s : Finset A) (f : A → B) (T : Finset V) (E : A → Finset V)
    (sub : ∀ a ∈ s, E a ⊆ T)
    (sep : ∀ a ∈ s, ∀ b ∈ s, ∀ v ∈ E a, v ∈ E b → f a = f b) :
    ∑ a ∈ s, ((E a).card : ℝ)/(cell s f a).card ≤ (T.card : ℝ) := by
  classical
  have one (v : V) : ∑ a ∈ s, (if v ∈ E a then 1/((cell s f a).card : ℝ) else 0) ≤ 1 := by
    rw [← sum_filter]
    let I := s.filter (fun a => v ∈ E a)
    change ∑ a ∈ I, _ ≤ _
    rcases I.eq_empty_or_nonempty with e|⟨a,ha⟩
    · simp [e]
    have mono : I ⊆ cell s f a := by
      intro z hz
      obtain ⟨hs,hv⟩ := mem_filter.mp hz
      obtain ⟨hs',hv'⟩ := mem_filter.mp ha
      exact mem_cell.mpr ⟨hs,sep z hs a hs' v hv hv'⟩
    have pos : 0 < ((cell s f a).card : ℝ) := Nat.cast_pos.mpr (cell_pos (mem_filter.mp ha).1 f)
    calc
      _ = ∑ _z ∈ I, (1/((cell s f a).card : ℝ)) := by
        exact sum_congr rfl (fun z hz => by rw [cell_same (mem_cell.mp (mono hz)).2])
      _ = (I.card : ℝ)/(cell s f a).card := by rw [sum_const,nsmul_eq_mul,mul_one_div]
      _ ≤ 1 := (div_le_one pos).mpr (Nat.cast_le.mpr (card_le_card mono))
  have write (a) (ha : a ∈ s) :
      ((E a).card : ℝ)/(cell s f a).card =
      ∑ v ∈ T, if v ∈ E a then 1/((cell s f a).card : ℝ) else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub a ha),
      sum_const,nsmul_eq_mul,mul_one_div]
  rw [sum_congr rfl write,sum_comm]
  exact (sum_le_sum (fun v _ => one v)).trans (by simp)

def gain (m n : ℕ) : ℝ := log m-log n

lemma gain_nonneg {m n : ℕ} (pos : 0 < n) (le : n ≤ m) : 0 ≤ gain m n :=
  sub_nonneg.mpr (log_le_log (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr le))

private lemma compare_gain {m n t e : ℕ} (hm : 0 < m) (hn : 0 < n) (ht : 0 < t)
    (he : 0 < e) :
    gain m n - gain t e ≤ (m:ℝ)/t*((e:ℝ)/n)-1 := by
  have a : 0 < (m:ℝ) := by positivity
  have b : 0 < (n:ℝ) := by positivity
  have c : 0 < (t:ℝ) := by positivity
  have d : 0 < (e:ℝ) := by positivity
  apply le_trans _ (log_le_sub_one_of_pos (by positivity : 0 < (m:ℝ)/t*((e:ℝ)/n)))
  rw [log_mul (by positivity) (by positivity),log_div a.ne' c.ne',log_div d.ne' b.ne']
  unfold gain
  exact le_of_eq (by ring)

theorem information (s : Finset A) (f : A → B) (T : Finset V) (E : A → Finset V)
    (sub : ∀ a ∈ s, E a ⊆ T) (ne : ∀ a ∈ s, (E a).Nonempty)
    (sep : ∀ a ∈ s, ∀ b ∈ s, ∀ v ∈ E a, v ∈ E b → f a = f b) :
    ∑ a ∈ s, gain s.card (cell s f a).card ≤ ∑ a ∈ s, gain T.card (E a).card := by
  rcases s.eq_empty_or_nonempty with eq|has
  · simp [eq]
  have t : 0 < T.card := card_pos.mpr ((ne _ has.choose_spec).mono (sub _ has.choose_spec))
  have ht : 0 < (T.card : ℝ) := Nat.cast_pos.mpr t
  apply sub_nonpos.mp
  rw [← sum_sub_distrib]
  apply le_trans (sum_le_sum fun a ha => compare_gain (card_pos.mpr has)
    (cell_pos ha f) t (card_pos.mpr (ne a ha)))
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,sub_nonpos]
  exact (mul_le_mul_of_nonneg_left (disjoint_mass s f T E sub sep)
    (by positivity : 0 ≤ (s.card:ℝ)/T.card)).trans (le_of_eq (div_mul_cancel₀ _ ht.ne'))

end
end OrderedTrace
end

section
namespace OrderedTrace
open Finset Real
noncomputable section

structure Schedule (I V Y : Type*) where
  block : ℕ → I
  ask : ℕ → V → Y

namespace Schedule

variable {I V Y O : Type*} (D : Schedule I V Y)
variable {i n : ℕ} {a b : I → V} {j : I}

def answer (i : ℕ) (a : I → V) := D.ask i (a (D.block i))

def history (out : (I → V) → O) (i : ℕ) (a : I → V) : O × (Fin i → Y) :=
  (out a,fun m => D.answer m a)

lemma same_history {out : (I → V) → O} :
    D.history out i a = D.history out i b ↔
      out a = out b ∧ ∀ m < i, D.answer m a = D.answer m b := by
  simp only [history,Prod.mk.injEq,funext_iff]
  exact and_congr_right fun _ => ⟨fun eq m hm => eq ⟨m,hm⟩,fun eq x => eq _ x.isLt⟩

lemma succ_history {out : (I → V) → O} :
    D.history out (i+1) a = D.history out (i+1) b ↔
      D.history out i a = D.history out i b ∧ D.answer i a = D.answer i b := by
  rw [same_history,same_history]
  exact ⟨fun ⟨e,h⟩ => ⟨⟨e,fun m hm => h m (by omega)⟩,h i (by omega)⟩,
    fun ⟨⟨e,h⟩,eq⟩ => ⟨e,fun m hm => if e' : m = i then e' ▸ eq else h _ (by omega)⟩⟩

def readable (out : (I → V) → O) (bad : ℕ → (I → V) → Prop) (n : ℕ) : Prop :=
  ∀ i < n, ∀ a b, D.history out i a = D.history out i b →
    ¬bad i a → D.answer i a = D.answer i b

def complete (n : ℕ) : Prop :=
  ∀ j v z, (∀ i < n, D.block i = j → D.ask i v = D.ask i z) → v = z

variable [Fintype V]

def options (i : ℕ) (j : I) (v : V) : Finset V := by
  classical
  exact univ.filter (fun z => ∀ l < i, D.block l = j → D.ask l z = D.ask l v)

@[simp] lemma mem_options {v z : V} :
    z ∈ D.options i j v ↔ ∀ l < i, D.block l = j → D.ask l z = D.ask l v := by
  classical
  simp [options]

lemma self_mem (i : ℕ) (j : I) (v : V) : v ∈ D.options i j v :=
  D.mem_options.mpr fun _ _ _ => rfl

lemma opt_pos (i : ℕ) (j : I) (v : V) : 0 < (D.options i j v).card :=
  card_pos.mpr ⟨v,D.self_mem _ _ _⟩

lemma options_shrink (i : ℕ) (j : I) (v : V) :
    D.options (i+1) j v ⊆ D.options i j v := by
  intro a ha
  exact D.mem_options.mpr fun l hl hj => D.mem_options.mp ha l (by omega) hj

lemma unchanged {j : I} (ne : D.block i ≠ j) (v : V) :
    D.options (i+1) j v = D.options i j v := by
  apply Subset.antisymm (D.options_shrink _ _ _)
  intro a ha
  apply D.mem_options.mpr
  intro l hl hj
  have diff : l ≠ i := fun e => ne (e ▸ hj)
  exact D.mem_options.mp ha l (by omega) hj

lemma same_options {out : (I → V) → O}
    (eq : D.history out i a = D.history out i b) (j : I) :
    D.options i j (a j) = D.options i j (b j) := by
  have step (l) (hl : l < i) (hj : D.block l = j) : D.ask l (a j) = D.ask l (b j) := by
    rw [← hj]
    exact (D.same_history.mp eq).2 l hl
  ext v
  rw [mem_options,mem_options]
  exact ⟨fun h l hl hj => (h l hl hj).trans (step _ hl hj),
    fun h l hl hj => (h l hl hj).trans (step _ hl hj).symm⟩

lemma disjoint_answers {z : V}
    (ha : z ∈ D.options (i+1) (D.block i) (a (D.block i)))
    (hb : z ∈ D.options (i+1) (D.block i) (b (D.block i))) :
    D.answer i a = D.answer i b :=
  (D.mem_options.mp ha i (Nat.lt_succ_self _) rfl).symm.trans
    (D.mem_options.mp hb i (Nat.lt_succ_self _) rfl)

def localGain (i : ℕ) (v : V) :=
  gain (D.options i (D.block i) v).card (D.options (i+1) (D.block i) v).card

lemma local_nonneg (i : ℕ) (v : V) : 0 ≤ D.localGain i v :=
  gain_nonneg (D.opt_pos _ _ _) (card_le_card (D.options_shrink _ _ _))

lemma options_begin (j : I) (v : V) : D.options 0 j v = univ := by
  ext
  simp

lemma options_end (c : D.complete n) (j : I) (v : V) [DecidableEq V] :
    D.options n j v = {v} := by
  ext z
  rw [mem_options,mem_singleton]
  exact ⟨c j z v,fun h _ _ _ => by rw [h]⟩

end Schedule
end
end OrderedTrace
end

section
namespace OrderedTrace
open Finset Real
noncomputable section
variable {A B : Type*} [Fintype A] [DecidableEq B]

def weight (f : A → B) (a : A) : ℝ := log (cell univ f a).card

lemma partition_bound (g : A → B) (p q : A → ℝ)
    (localBound : ∀ a, ∑ z ∈ cell univ g a, p z ≤ ∑ z ∈ cell univ g a, q z) :
    ∑ a, p a ≤ ∑ a, q a := by
  have maps : ∀ i ∈ (univ : Finset A), g i ∈ univ.image g :=
    fun _ h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to maps p,← sum_fiberwise_of_maps_to maps q]
  apply sum_le_sum
  intro y hy
  obtain ⟨a,_,rfl⟩ := mem_image.mp hy
  exact localBound a

lemma common_cost (out : A → B) :
    ∑ a, (log (Fintype.card A) - weight out a) ≤
    ∑ _ : A, log (univ.image out).card := by
  have h := information univ out (univ.image out) (fun a => {out a})
    (fun _ ha => singleton_subset_iff.mpr (mem_image_of_mem out ha))
    (fun _ _ => singleton_nonempty _)
    (fun _ _ _ _ _ ha hb => (mem_singleton.mp ha).symm.trans (mem_singleton.mp hb))
  simpa only [gain,weight,card_univ,card_singleton,Nat.cast_one,log_one,sub_zero] using h

namespace Schedule

variable {I V Y O : Type*} [Fintype I] [DecidableEq I] [Fintype V]
  [DecidableEq O] [DecidableEq Y] (D : Schedule I V Y)
  {out : (I → V) → O} {bad : ℕ → (I → V) → Prop} {i n : ℕ}

lemma cell_update {a b : I → V} (eq : D.history out i b = D.history out i a) :
    cell (cell univ (D.history out i) a) (D.answer i) b =
      cell univ (D.history out (i+1)) b := by
  ext c
  simp only [mem_cell,mem_univ,true_and,succ_history,eq]

def loss (bad : ℕ → (I → V) → Prop) (i : ℕ) (a : I → V) : ℝ := by
  classical
  exact if bad i a then D.localGain i (a (D.block i)) else (0:ℝ)

omit [Fintype I] [DecidableEq I] [DecidableEq Y] in
lemma loss_nonneg (bad : ℕ → (I → V) → Prop) (i : ℕ) (a : I → V) : 0 ≤ D.loss bad i a := by
  unfold loss
  split
  · exact D.local_nonneg _ _
  exact le_rfl

lemma cost_cell (read : D.readable out bad n) (lt : i < n) (a : I → V) :
    ∑ z ∈ cell univ (D.history out i) a,
        (weight (D.history out i) z - weight (D.history out (i+1)) z) ≤
      ∑ z ∈ cell univ (D.history out i) a, D.loss bad i z := by
  classical
  let s := cell univ (D.history out i) a
  let j := D.block i
  let T := D.options i j (a j)
  let E := fun z : I → V => D.options (i+1) j (z j)
  have same (z) (hz : z ∈ s) : D.history out i z = D.history out i a := (mem_cell.mp hz).2
  by_cases all : ∀ z ∈ s, bad i z
  · have before (z) (hz : z ∈ s) : D.options i j (z j) = T := D.same_options (same z hz) j
    have data := information s (D.answer i) T E
      (fun z hz => (before z hz) ▸ D.options_shrink i j (z j))
      (fun z _ => ⟨z j,D.self_mem _ _ _⟩)
      (fun _ _ _ _ _ p q => D.disjoint_answers p q)
    refine le_trans (le_of_eq ?_) (le_trans data (le_of_eq ?_))
    · apply sum_congr rfl
      intro z hz
      unfold weight gain
      rw [D.cell_update (same z hz),cell_same (same z hz)]
    · apply sum_congr rfl
      intro z hz
      unfold loss localGain
      rw [ite_eq_left (all z hz)]
      change gain T.card (E z).card = gain (D.options i j (z j)).card _
      rw [before z hz]
  push Not at all
  obtain ⟨v,hv,hgood⟩ := all
  have deterministic (z) (hz : z ∈ s) : D.answer i z = D.answer i v :=
    (read i lt v z ((same v hv).trans (same z hz).symm) hgood).symm
  apply sum_le_sum
  intro z hz
  have keep : cell univ (D.history out (i+1)) z = cell univ (D.history out i) z := by
    ext x
    simp only [mem_cell,succ_history,mem_univ,true_and]
    exact ⟨And.left,fun eq => ⟨eq,(deterministic x (mem_cell.mpr
      ⟨mem_univ _,eq.trans (same z hz)⟩)).trans (deterministic z hz).symm⟩⟩
  rw [weight,weight,keep,sub_self]
  exact D.loss_nonneg _ _ _

lemma cost_step (read : D.readable out bad n) (lt : i < n) :
    (∑ z, weight (D.history out i) z) - ∑ z, weight (D.history out (i+1)) z ≤
      ∑ z, D.loss bad i z := by
  rw [← sum_sub_distrib]
  exact partition_bound (D.history out i) _ _ (D.cost_cell read lt)

lemma start (out : (I → V) → O) (a : I → V) :
    weight (D.history out 0) a = weight out a := by
  have eq : cell univ (D.history out 0) a = cell univ out a := by
    ext
    simp [same_history]
  rw [weight,weight,eq]

lemma finish (c : D.complete n) (out : (I → V) → O) (a : I → V) :
    weight (D.history out n) a = 0 := by
  classical
  have inj : Function.Injective (D.history out n) := by
    intro u v eq
    funext j
    apply c j
    intro i hi hj
    rw [← hj]
    exact (D.same_history.mp eq).2 i hi
  have eq : cell univ (D.history out n) a = {a} := by
    ext
    simp only [mem_cell,mem_univ,true_and,mem_singleton,inj.eq_iff]
  rw [weight,eq,card_singleton,Nat.cast_one,log_one]

theorem residual (read : D.readable out bad n) (c : D.complete n) :
    (∑ a, weight out a) ≤ ∑ i ∈ range n, ∑ a, D.loss bad i a := by
  have est := sum_le_sum (s := range n) fun i hi => D.cost_step read (mem_range.mp hi)
  rw [sum_range_sub' (fun j => ∑ a, weight (D.history out j) a)] at est
  simpa only [D.start,D.finish c,sum_const_zero,sub_zero] using est

end Schedule
end
end OrderedTrace
end

section
namespace OrderedTrace
open Finset Real
noncomputable section

variable {I V Y : Type*} [Fintype I] [DecidableEq I] [Fintype V]

theorem one_spot [DecidableEq V] (f : V → ℝ) (j l : I) (ne : j ≠ l) (v : V) :
    (Fintype.card V:ℝ) * (∑ a : I → V, if a l = v then f (a j) else 0) =
      ∑ a : I → V, f (a j) := by
  let s := fun z => ∑ a : I → V, if a l = z then f (a j) else 0
  have same (z : V) : s v = s z := by
    let fwd := fun i : I => if i = l then Equiv.swap v z else Equiv.refl V
    let e : (I → V) ≃ (I → V) := Equiv.piCongrRight fwd
    have value (a : I → V) (x : I) : e a x = fwd x (a x) := rfl
    unfold s
    rw [← Equiv.sum_comp e (fun a => if a l = v then f (a j) else 0)]
    apply sum_congr rfl
    intro a _
    rw [value,value]
    simp only [fwd,ite_eq_left rfl,ite_eq_right ne,Equiv.refl_apply,
      ← Equiv.eq_symm_apply,Equiv.symm_swap,Equiv.swap_apply_left]
  calc
    _ = ∑ _z : V, s v := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ = ∑ z : V, s z := sum_congr rfl fun z _ => same z
    _ = _ := by unfold s; rw [sum_comm]; simp

def damaged (W : ℕ → Finset (I × V)) (i : ℕ) (a : I → V) :=
  ∃ x ∈ W i, a x.1 = x.2

namespace Schedule
variable (D : Schedule I V Y) {W : ℕ → Finset (I × V)} {i n r : ℕ}

lemma damage_cost (ext : ∀ x ∈ W i, D.block i ≠ x.1) (size : (W i).card ≤ r) :
    (Fintype.card V : ℝ) * (∑ a, D.loss (damaged W) i a) ≤
    (r:ℝ) * ∑ a : I → V, D.localGain i (a (D.block i)) := by
  classical
  let g (x : I × V) (a : I → V) :=
    if a x.1 = x.2 then D.localGain i (a (D.block i)) else (0:ℝ)
  have pos (x) (a) : 0 ≤ g x a := by
    unfold g
    split
    · exact D.local_nonneg _ _
    exact le_rfl
  have bound (a : I → V) : D.loss (damaged W) i a ≤ ∑ x ∈ W i, g x a := by
    unfold loss
    split
    · rename_i occ
      obtain ⟨x,hx,hit⟩ := occ
      have step := single_le_sum (f := fun x => g x a) (fun x _ => pos x a) hx
      simpa only [g,ite_eq_left hit] using step
    exact sum_nonneg fun x _ => pos x a
  let total := ∑ a : I → V, D.localGain i (a (D.block i))
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun a _ => bound a))
    (Nat.cast_nonneg (Fintype.card V))).trans
  rw [sum_comm,mul_sum]
  calc
    _ = ∑ _x ∈ W i, total := sum_congr rfl fun x hx =>
      one_spot _ _ _ (ext x hx) _
    _ = ((W i).card : ℝ) * total := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size)
      (sum_nonneg fun _ _ => D.local_nonneg _ _)

omit [DecidableEq I] in
lemma single_gain (a : I → V) (i : ℕ) :
    D.localGain i (a (D.block i)) =
      ∑ j : I, (log (D.options i j (a j)).card - log (D.options (i+1) j (a j)).card) := by
  symm
  rw [sum_eq_single (D.block i)]
  · rfl
  · intro j _ ne
    rw [D.unchanged ne.symm,sub_self]
  simp

lemma all_gain (c : D.complete n) (a : I → V) :
    ∑ i ∈ range n, D.localGain i (a (D.block i)) = log (Fintype.card (I → V)) := by
  classical
  simp_rw [D.single_gain a]
  rw [sum_comm]
  have total (j : I) :
      ∑ i ∈ range n, (log (D.options i j (a j)).card - log (D.options (i+1) j (a j)).card) =
      log (Fintype.card V) := by
    rw [sum_range_sub' (fun i => log (D.options i j (a j)).card)]
    simp [D.options_begin,D.options_end c]
  simp_rw [total]
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Nat.cast_pow,Real.log_pow]

end Schedule
end
end OrderedTrace
end

section
namespace OrderedTrace.Schedule
open Finset Real
noncomputable section

variable {I V Y O : Type*} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
  [DecidableEq O] [DecidableEq Y] (D : Schedule I V Y)
  {out : (I → V) → O} {W : ℕ → Finset (I × V)} {n r : ℕ}

omit [Nonempty V] in
lemma residual_bound (c : D.complete n) (read : D.readable out (damaged W) n)
    (ext : ∀ i < n, ∀ x ∈ W i, D.block i ≠ x.1) (small : ∀ i < n, (W i).card ≤ r) :
    (Fintype.card V:ℝ)*(∑ a, weight out a) ≤
      (r:ℝ)*(Fintype.card (I → V):ℝ)*log (Fintype.card (I → V)) := by
  apply (mul_le_mul_of_nonneg_left (D.residual read c)
    (Nat.cast_nonneg (Fintype.card V))).trans
  rw [mul_sum]
  apply (sum_le_sum fun i hi => D.damage_cost (ext i (mem_range.mp hi))
    (small i (mem_range.mp hi))).trans
  rw [← mul_sum,sum_comm]
  simp_rw [D.all_gain c]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]

theorem outputs (c : D.complete n) (read : D.readable out (damaged W) n)
    (ext : ∀ i < n, ∀ x ∈ W i, D.block i ≠ x.1) (small : ∀ i < n, (W i).card ≤ r)
    (le : r ≤ Fintype.card V) :
    Fintype.card (I → V) ^ (Fintype.card V-r) ≤
      (univ.image out).card ^ Fintype.card V := by
  have h := common_cost out
  rw [sum_sub_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at h
  have res := D.residual_bound c read ext small
  have a : 0 < (Fintype.card (I → V) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have b : 0 < ((univ.image out).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (univ_nonempty.image _))
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow,Nat.cast_pow,← log_le_log_iff (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Nat.cast_sub le]
  apply le_of_mul_le_mul_left _ a
  have mul := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (Fintype.card V))
  linarith only [mul,res]

end
end OrderedTrace.Schedule
end

section
namespace OrderedTrace
open Finset
noncomputable section

variable {I O : Type*} {w n r : ℕ}

def slot (x z : Fin w) : Option ℕ :=
  if z = x then none else some (if z < x then x.val-1 else x.val)

@[simp] lemma gone {x z : Fin w} : slot x z = none ↔ z = x := by
  simp [slot]

def inspect (run : ℕ → I × Fin w) : Schedule I (Fin w) (Option ℕ) :=
  ⟨fun i => (run i).1,fun i => slot (run i).2⟩

def place (x : I × Fin w) (a : I → Fin w) := slot x.2 (a x.1)

def visits (run : ℕ → I × Fin w) (n : ℕ) :=
  ∀ x, ∃ i < n, run i = x

lemma complete_slots {run : ℕ → I × Fin w} (all : visits run n) :
    (inspect run).complete n := by
  intro j v z eq
  obtain ⟨i,hi,he⟩ := all (j,v)
  have h := eq i hi (by simp [inspect,he])
  have step : slot v v = slot v z := by simpa only [inspect,he] using h
  exact ((gone.mp (step.symm.trans (gone.mpr rfl)))).symm

def pointed (out : (I → Fin w) → O) (run : ℕ → I × Fin w)
    (keys : ℕ → Finset (I × Fin w)) (n : ℕ) :=
  ∀ i < n, ∀ a b, out a = out b →
    (∀ x ∈ keys i, place x a = place x b ∧ a x.1 ≠ x.2) →
      place (run i) a = place (run i) b

def earlier (run : ℕ → I × Fin w) (keys : ℕ → Finset (I × Fin w)) (n : ℕ) :=
  ∀ i < n, ∀ x ∈ keys i, ∃ l < i, run l = x

variable [DecidableEq I]

def outside (run : ℕ → I × Fin w) (keys : ℕ → Finset (I × Fin w)) (i : ℕ) :=
  (keys i).filter (fun x => (run i).1 ≠ x.1)

lemma readable_slots {out : (I → Fin w) → O} {run : ℕ → I × Fin w}
    {keys : ℕ → Finset (I × Fin w)} (past : earlier run keys n)
    (observe : pointed out run keys n) :
    (inspect run).readable out (damaged (outside run keys)) n := by
  intro i hi a b same safe
  obtain ⟨eq,answers⟩ := (inspect run).same_history.mp same
  have known (x) (hx : x ∈ keys i) : place x a = place x b := by
    obtain ⟨l,lt,rfl⟩ := past i hi x hx
    exact answers l lt
  by_cases e : ∃ x ∈ keys i, a x.1 = x.2
  · obtain ⟨x,hx,hole⟩ := e
    have eqj : (run i).1 = x.1 := by
      by_contra bad
      exact safe ⟨x,mem_filter.mpr ⟨hx,bad⟩,hole⟩
    have hole' : b x.1 = x.2 := gone.mp ((known x hx).symm.trans (gone.mpr hole))
    change slot (run i).2 (a (run i).1) = slot (run i).2 (b (run i).1)
    rw [eqj,hole,hole']
  exact observe i hi a b eq fun x hx => ⟨known x hx,fun h => e ⟨x,hx,h⟩⟩

theorem deletion_count [Fintype I] [DecidableEq O] {out : (I → Fin w) → O}
    {run : ℕ → I × Fin w} {keys : ℕ → Finset (I × Fin w)}
    (pos : 0 < w) (le : r ≤ w) (all : visits run n) (past : earlier run keys n)
    (observe : pointed out run keys n) (cap : ∀ i < n, (keys i).card ≤ r) :
    (w ^ Fintype.card I) ^ (w-r) ≤ (univ.image out).card ^ w := by
  have : Nonempty (Fin w) := ⟨⟨0,pos⟩⟩
  have h := (inspect run).outputs (complete_slots all) (readable_slots past observe)
    (fun _ _ _ hx => (mem_filter.mp hx).2)
    (fun i hi => (card_filter_le _ _).trans (cap i hi)) (by simpa using le)
  simpa only [Fintype.card_fun,Fintype.card_fin] using h

end
end OrderedTrace
end

theorem Conjectures.SampleCompression.OrderedDeletionOutputBound :
  (by
  classical
  exact ∀ (I O : Type) [Fintype I] [DecidableEq I] [DecidableEq O] (w n r : ℕ)
    (out : (I → Fin w) → O) (run : ℕ → I × Fin w) (keys : ℕ → Finset (I × Fin w)),
    let place := fun (x : I × Fin w) (a : I → Fin w) =>
      if a x.1 = x.2 then none else
        some (if a x.1 < x.2 then x.2.val-1 else x.2.val)
    0 < w → r ≤ w → (∀ x, ∃ i < n, run i = x) →
    (∀ i < n, ∀ x ∈ keys i, ∃ l < i, run l = x) →
    (∀ i < n, ∀ a b, out a = out b →
      (∀ x ∈ keys i, place x a = place x b ∧ a x.1 ≠ x.2) →
      place (run i) a = place (run i) b) →
    (∀ i < n, (keys i).card ≤ r) →
    (w ^ Fintype.card I) ^ (w-r) ≤ (Finset.univ.image out).card ^ w) := by
  classical
  intro I O _ _ _ w n r out run keys place pos le all past observe cap
  exact OrderedTrace.deletion_count (out:=out) (run:=run) (keys:=keys) pos le all past observe cap
