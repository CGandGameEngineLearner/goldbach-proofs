
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.SimpleRoots
import Mathlib.GroupTheory.Coxeter.Length


/-! Word length from simple reflections, deletion at a change of sign, and the
comparison with the length of a Mathlib Coxeter presentation. -/
noncomputable section
namespace LFInfra.RootTits.FiniteRootDatum
open RootPairing
variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (R : FiniteRootDatum ι X Y)
    (b : R.datum.Base)

def word (l : List ι) : (R.datum.weylGroup) := (l.map R.refl).prod

@[simp] theorem word_nil : R.word [] = 1 := rfl
@[simp] theorem word_cons (j : ι) (l : List ι) :
    R.word (j :: l) = R.refl j * R.word l := by simp [word]
@[simp] theorem word_append (l m : List ι) : R.word (l ++ m) = R.word l * R.word m := by
  simp [word]
@[simp] theorem word_singleton (i : ι) : R.word [i] = R.refl i := by simp

theorem word_reverse (l : List ι) : R.word l.reverse = (R.word l)⁻¹ := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have he := (mul_eq_one_iff_inv_eq.mp (R.refl_mul_self i))
    rw [List.reverse_cons, word_append, word_singleton, ih, word_cons, mul_inv_rev, he]

def Over (I : Set ι) (l : List ι) : Prop := ∀ i ∈ l, i ∈ I

variable {I : Set ι} {l m : List ι} {i : ι}

@[simp] theorem over_cons : Over I (i :: l) ↔ i ∈ I ∧ Over I l := by simp [Over]
@[simp] theorem over_append : Over I (l ++ m) ↔ Over I l ∧ Over I m := by
  simp [Over, or_imp, forall_and]

theorem mem_parabolic_iff {w : (R.datum.weylGroup)} :
    w ∈ R.parabolic I ↔ ∃ l : List ι, Over I l ∧ R.word l = w := by
  constructor
  · intro hw
    induction hw using Subgroup.closure_induction with
    | mem _ h =>
      obtain ⟨j, hj, rfl⟩ := h
      exact ⟨[j], by simp [Over, hj], R.word_singleton j⟩
    | one => exact ⟨[], by simp [Over], rfl⟩
    | mul _ _ _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨c, hc, rfl⟩ := hy
      exact ⟨_, over_append.mpr ⟨ha, hc⟩, R.word_append a c⟩
    | inv _ _ hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨a.reverse, by simpa [Over] using ha, R.word_reverse a⟩
  · rintro ⟨a, ha, rfl⟩
    induction a with
    | nil => exact (R.parabolic I).one_mem
    | cons j a ih =>
      rw [word_cons]
      exact mul_mem (R.refl_mem I (over_cons.mp ha).1) (ih (over_cons.mp ha).2)

theorem exists_word (w : (R.datum.weylGroup)) :
    ∃ n : ℕ, ∃ l : List ι, Over b.support l ∧ R.word l = w ∧ l.length = n := by
  have hw : w ∈ R.parabolic b.support := by rw [base_generates]; trivial
  obtain ⟨a, ha, he⟩ := R.mem_parabolic_iff.mp hw
  exact ⟨_, a, ha, he, rfl⟩

open scoped Classical in
/-- The minimum number of simple reflections in a word representing w. -/
def length (w : (R.datum.weylGroup)) : ℕ := Nat.find (R.exists_word b w)

theorem reduced_word (w : (R.datum.weylGroup)) :
    ∃ l, Over b.support l ∧ R.word l = w ∧ l.length = R.length b w := by
  classical
  exact Nat.find_spec (R.exists_word b w)

theorem length_le (hl : Over b.support l) : R.length b (R.word l) ≤ l.length := by
  classical
  exact Nat.find_min' (R.exists_word b (R.word l)) ⟨l, hl, rfl, rfl⟩

@[simp] theorem length_one : R.length b 1 = 0 :=
  Nat.eq_zero_of_le_zero (R.length_le b (l := []) (by simp [Over]))

theorem length_zero {w : (R.datum.weylGroup)} : R.length b w = 0 ↔ w = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ R.length_one b⟩
  obtain ⟨a, _, rfl, ha⟩ := R.reduced_word b w
  rw [List.length_eq_zero_iff.mp (ha.trans h), word_nil]

/-- Permutation action on the root indices. -/
abbrev act (w : (R.datum.weylGroup)) : Equiv.Perm ι := R.datum.weylGroupToPerm w

@[simp] theorem act_mul (u v : (R.datum.weylGroup)) (i : ι) :
    R.act (u * v) i = R.act u (R.act v i) := by
  rw [act, map_mul]
  rfl

@[simp] theorem act_one (i : ι) : R.act 1 i = i := by rw [act, map_one]; rfl

@[simp] theorem act_refl (i j : ι) : R.act (R.refl i) j = R.datum.reflectionPerm i j := rfl

theorem commute_refl (w : (R.datum.weylGroup)) (i : ι) : w * R.refl i = R.refl (R.act w i) * w := by
  obtain ⟨w, hw⟩ := w
  induction hw using weylGroup.induction generalizing i with
  | mem j =>
    change R.refl j * R.refl i = R.refl (R.datum.reflectionPerm j i) * R.refl j
    rw [refl_conj, mul_assoc _ (R.refl j) (R.refl j), refl_mul_self, mul_one]
  | one => change (1 : (R.datum.weylGroup)) * _ = R.refl (R.act 1 i) * 1; simp
  | mul x y hx hy ha hc =>
    let u : (R.datum.weylGroup) := ⟨x, hx⟩
    let v : (R.datum.weylGroup) := ⟨y, hy⟩
    change u * v * _ = R.refl (R.act (u * v) i) * (u * v)
    rw [mul_assoc, hc, ← mul_assoc, ha, act_mul, mul_assoc]

/-- Exchange for any positive root taken negative. All retained letters stay
in the original alphabet, even when it is smaller than the base. -/
theorem exchange (hI : I ⊆ b.support) (hl : Over I l)
    (hi : b.IsPos i) (hn : ¬b.IsPos (R.act (R.word l) i)) :
    ∃ m, Over I m ∧ R.word m = R.word l * R.refl i ∧ m.length + 1 = l.length := by
  induction l with
  | nil => simp [hi] at hn
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := over_cons.mp hl
    rw [word_cons, act_mul, act_refl] at hn
    by_cases hk : b.IsPos (R.act (R.word l) i)
    · have he : R.act (R.word l) i = j := by
        by_contra h
        exact hn (R.simple_preserves_pos b hk (hI hj) h)
      refine ⟨l, hl, ?_, rfl⟩
      rw [word_cons, mul_assoc, commute_refl, he, ← mul_assoc, refl_mul_self, one_mul]
    · obtain ⟨m, hm, he, hlen⟩ := ih hl hk
      exact ⟨j :: m, over_cons.mpr ⟨hj, hm⟩, by rw [word_cons, he, word_cons, mul_assoc],
        by simp [hlen]⟩

theorem act_neg (u : (R.datum.weylGroup)) (j : ι) :
    letI := R.datum.indexNeg
    R.act u (-j) = -(R.act u j) := by
  let := R.datum.indexNeg
  apply R.datum.root.injective
  have hn (k : ι) : R.datum.root (-k) = -R.datum.root k := R.datum.root_eq_neg_iff.mpr rfl
  rw [hn]
  unfold act
  rw [← weylGroup_apply_root, ← weylGroup_apply_root, hn, smul_neg]

theorem length_drop {w : (R.datum.weylGroup)} (hi : b.IsPos i) (hn : ¬b.IsPos (R.act w i)) :
    R.length b (w * R.refl i) < R.length b w := by
  obtain ⟨a, ha, rfl, he⟩ := R.reduced_word b w
  obtain ⟨m, hm, hw, hl⟩ := R.exchange b Set.Subset.rfl ha hi hn
  rw [← hw, ← he, ← hl]
  exact Nat.lt_succ_of_le (R.length_le b hm)

theorem length_rise {w : (R.datum.weylGroup)} (hi : i ∈ b.support) (hp : b.IsPos (R.act w i)) :
    R.length b (w * R.refl i) = R.length b w + 1 := by
  let := R.datum.indexNeg
  apply le_antisymm
  · obtain ⟨a, ha, rfl, he⟩ := R.reduced_word b w
    have h := R.length_le b (over_append.mpr ⟨ha, show Over _ [i] by simp [Over, hi]⟩)
    simpa [he] using h
  · have hn : ¬ b.IsPos (R.act (w * R.refl i) i) := by
      rw [act_mul, act_refl, show R.datum.reflectionPerm i i = -i from rfl,
        act_neg, Base.IsPos.neg_iff_not]
      exact not_not.mpr hp
    have h := R.length_drop b (b.isPos_of_mem_support hi) hn
    rw [mul_assoc, refl_mul_self, mul_one] at h
    exact h

/-- The intrinsic word length agrees with Mathlib's Coxeter length whenever
the presentation has precisely these simple generators. -/
theorem length_eq_coxeter {J : Type*} {M : CoxeterMatrix J} (cs : CoxeterSystem M (R.datum.weylGroup))
    (h : Set.range cs.simple = R.refl '' (↑b.support : Set ι)) (w : (R.datum.weylGroup)) :
    R.length b w = cs.length w := by
  apply le_antisymm
  · obtain ⟨l, hl, rfl⟩ := cs.exists_isReduced w
    rw [hl.eq]
    clear hl
    induction l with
    | nil => simp
    | cons j l ih =>
      have hmem : cs.simple j ∈ R.refl '' (↑b.support : Set ι) := by rw [← h]; exact Set.mem_range_self _
      obtain ⟨i, hi, he⟩ := hmem
      obtain ⟨m, hm, hmw, hml⟩ := R.reduced_word b (cs.wordProd l)
      rw [cs.wordProd_cons, ← he, ← hmw, ← word_cons]
      exact (R.length_le b (over_cons.mpr ⟨hi, hm⟩)).trans
        (Nat.succ_le_succ (hml.le.trans ih))
  · obtain ⟨l, hl, rfl, he⟩ := R.reduced_word b w
    rw [← he]
    clear he
    induction l with
    | nil => simp
    | cons i l ih =>
      obtain ⟨hi, hl⟩ := over_cons.mp hl
      have hmem : R.refl i ∈ Set.range cs.simple := by rw [h]; exact ⟨i, hi, rfl⟩
      obtain ⟨j, hj⟩ := hmem
      rw [word_cons, ← hj]
      refine (cs.length_mul_le _ _).trans ?_
      rw [cs.length_simple, add_comm]
      exact Nat.succ_le_succ (ih hl)

end LFInfra.RootTits.FiniteRootDatum
